module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Solver
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Common
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.StaticRing
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Assumptions.StaticRing

@[expose] public section

/-!
# [Shibata2018Uniform] §3.1 on the event model: rows 1, 6 and 8 of `static-ring` (12 Nov 2026)

Defect queue item 35 (audit item 2): rows 1 (`O(k log n)` bits, `O(n)` time) and 8 (time
`Θ(n)`) of uniform deployment on static rings were proved on the **atomic** engine only
(`Proofs.obligation_Shibata2018Uniform_static_ring_0`), while the variant records the source's
asynchrony: FIFO links, one atomic action at a time (`model_static_ring_fifo`,
`Assemble/UniformDeploymentAsync.lean`).  This file proves them over the event model.

**The algorithm** (`eSolver`) is the atomic `Solver.solver` read in the event engine, which is
[Shibata2018Uniform]'s Algorithm 1 (§3.1, "a native algorithm with `O(k log n)` agent memory",
with the base chosen by `Places.chooseBase` and the places of §3.1.1 for `n ≠ ck`): an agent
walks once around the ring recording the offsets of the token nodes (at most `k` offsets of
`⌈log₂ n⌉` bits), computes its place from them, walks there and halts.  It sends no message
and never reads the other agents, so in the event engine an agent's node and state after it
has been **served** `m` times are those of its solo trajectory after `m` activations
(`run_eq_solo_event`), whatever the schedule and the queues.  A round serves every agent, so
after `2n + 1` rounds every agent has halted on its place (`eSolver_timeBound`).

**The lower bound** (`time_lower_event`): two agents on adjacent nodes of a ring of `n` nodes,
scheduled alternately.  An agent not served when it is scheduled is behind the other agent in
the same queue; the other agent is served next and leaves that queue, so the first agent is
served at its next turn.  So every four events form a round, an agent is scheduled twice in a
round and moves at most two edges, and the exact goal puts the two agents `⌊n/2⌋` apart:
`n ≤ 4T + 3` for a time bound `T`.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.EventSolver

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeploymentAsync
open MobilityMatters.Assemble.UniformDeployment (UInstance InstanceOk UDAxes UDGoal View Move
  Deployed moveResult UniformSet Direction)
open MobilityMatters.Survey.UniformDeploymentGraphs.Solver
open MobilityMatters.Survey.UniformDeploymentGraphs.Places

/-! ## The program -/

/-- One action of `Solver.pstep`, reading only the token. -/
noncomputable def eStep (n k : ℕ) (s : SState n k) (tok : Bool) : SState n k × Move :=
  pstep n k s ⟨tok, 0, false⟩

/-- **The algorithm on the event engine**: the states of `Solver.solver`, one message (never
sent), move when `pstep` says `cw`. -/
noncomputable def eSolver : AAlgorithm where
  states n k := Fintype.card (SState n k)
  msgs _ _ := 1
  init n k := Fintype.equivFin _ (initS n k)
  halted n k s := decide (((Fintype.equivFin (SState n k)).symm s).1 = .done)
  step n k s v :=
    (Fintype.equivFin _ (eStep n k ((Fintype.equivFin (SState n k)).symm s) v.token).1, none,
      decide ((eStep n k ((Fintype.equivFin (SState n k)).symm s) v.token).2 = .cw))

theorem eSolver_halted (n k : ℕ) (s : SState n k) :
    eSolver.halted n k (Fintype.equivFin _ s) = decide (s.1 = .done) := by
  simp [eSolver]

theorem eSolver_step (n k : ℕ) (s : SState n k) (v : AView (Fin (eSolver.msgs n k))) :
    eSolver.step n k (Fintype.equivFin _ s) v =
      (Fintype.equivFin _ (eStep n k s v.token).1, none, decide ((eStep n k s v.token).2 = .cw)) := by
  simp [eSolver]

/-- A step either stays or moves clockwise, and a clockwise move never halts. -/
theorem eStep_move (n k : ℕ) (s : SState n k) (tok : Bool) :
    ((eStep n k s tok).2 = .stay ∨ (eStep n k s tok).2 = .cw) ∧
      ((eStep n k s tok).2 = .cw → (eStep n k s tok).1.1 ≠ .done) := by
  obtain ⟨ph, c, S⟩ := s
  cases ph <;> simp only [eStep, pstep] <;> (try split_ifs) <;> simp

/-- A halted agent stays halted where it is. -/
theorem eStep_done (n k : ℕ) (s : SState n k) (tok : Bool) (hs : s.1 = .done) :
    eStep n k s tok = (s, .stay) := by
  obtain ⟨ph, c, S⟩ := s
  simp only at hs; subst hs; rfl

/-! ## The agents are independent -/

section Run

variable (w : UInstance) (sch : ASchedule w.k)

/-- The number of events before `t` at which agent `i` is served. -/
noncomputable def svc (i : Fin w.k) (t : ℕ) : ℕ := by
  classical
  exact ((Finset.range t).filter fun u => ServedAt eSolver w sch u i).card

theorem svc_succ (i : Fin w.k) (t : ℕ) :
    svc w sch i (t + 1) = svc w sch i t + if ServedAt eSolver w sch t i then 1 else 0 := by
  classical
  unfold svc
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- The solo trajectory of agent `i` (the tokens on the homes). -/
noncomputable abbrev soloOf (i : Fin w.k) (m : ℕ) : ZMod w.n × SState w.n w.k :=
  solo .directed w.n w.k (Finset.univ.image w.start) (w.start i) m

/-- What an agent is after `m` services: at the node of its solo trajectory, in its state, and
not in transit once halted. -/
def SoloInv (c : Cfg eSolver w.n w.k) (i : Fin w.k) (m : ℕ) : Prop :=
  (c.loc i).node = (soloOf w i m).1 ∧ c.st i = Fintype.equivFin _ (soloOf w i m).2 ∧
    ∀ p, c.loc i = .toward p → (soloOf w i m).2.1 ≠ .done

/-- Another agent's event keeps an agent's state. -/
theorem event_st_ne (c : Cfg eSolver w.n w.k) (i j : Fin w.k) (hij : j ≠ i) :
    (event eSolver w.start c i).st j = c.st j := by
  unfold event
  cases c.loc i with
  | stays p =>
    simp only
    split_ifs
    · rfl
    · simp [actAt, Function.update_of_ne hij]
  | toward p =>
    simp only
    split_ifs
    · simp [actAt, arrive, Function.update_of_ne hij]
    · rfl

/-- **The action at the solo node**: an agent with the solo invariant acting at its node keeps
the invariant one service later. -/
theorem actAt_soloInv (c : Cfg eSolver w.n w.k) (i : Fin w.k) (m : ℕ)
    (_hn : (c.loc i).node = (soloOf w i m).1) (hs : c.st i = Fintype.equivFin _ (soloOf w i m).2) :
    SoloInv w (actAt eSolver w.start c i (soloOf w i m).1) i (m + 1) := by
  set q := soloOf w i m with hq
  have htok : (viewAt w.start c i q.1).token = decide (q.1 ∈ Finset.univ.image w.start) := by
    simp only [viewAt, tokenAt, Finset.mem_image, Finset.mem_univ, true_and]
  have hout : outAt eSolver w.start c i q.1 =
      (Fintype.equivFin _ (eStep w.n w.k q.2 (decide (q.1 ∈ Finset.univ.image w.start))).1, none,
        decide ((eStep w.n w.k q.2 (decide (q.1 ∈ Finset.univ.image w.start))).2 = .cw)) := by
    rw [outAt, hs, eSolver_step, htok]
  set e := eStep w.n w.k q.2 (decide (q.1 ∈ Finset.univ.image w.start)) with he
  have hsolo : soloOf w i (m + 1) =
      if q.2.1 = .done then q else (moveResult .directed none q.1 e.2, e.1) := by
    rw [soloOf, solo]; rfl
  have hgo : goesAt eSolver w.start c i q.1 = decide (e.2 = .cw) := by
    unfold goesAt
    rw [hout]
    simp only [eSolver_halted]
    by_cases hcw : e.2 = .cw
    · have := (eStep_move w.n w.k q.2 _).2 hcw
      rw [← he] at this
      simp [hcw, this]
    · simp [hcw]
  by_cases hd : q.2.1 = .done
  · have he' : e = (q.2, .stay) := eStep_done _ _ _ _ hd
    rw [if_pos hd] at hsolo
    unfold SoloInv
    rw [hsolo]
    refine ⟨?_, ?_, ?_⟩
    · simp [actAt, hgo, he', Where.node]
    · simp only [actAt, hout, he']; exact Function.update_self ..
    · intro p hp
      simp [actAt, hgo, he'] at hp
  · rw [if_neg hd] at hsolo
    unfold SoloInv
    rw [hsolo]
    rcases (eStep_move w.n w.k q.2 (decide (q.1 ∈ Finset.univ.image w.start))).1 with hm | hm <;>
      rw [← he] at hm
    · refine ⟨?_, ?_, ?_⟩
      · simp [actAt, hgo, hm, moveResult, Where.node]
      · simp only [actAt, hout]; exact Function.update_self ..
      · intro p hp
        simp [actAt, hgo, hm] at hp
    · refine ⟨?_, ?_, ?_⟩
      · simp [actAt, hgo, hm, moveResult, Where.node]
      · simp only [actAt, hout]; exact Function.update_self ..
      · intro _ _
        have := (eStep_move w.n w.k q.2 _).2 (by rw [← he]; exact hm)
        rw [← he] at this
        exact this

/-- **The agents are independent**: after `t` events, agent `i` is where its solo trajectory
is after as many services as it has had, in the same state. -/
theorem run_eq_solo_event (i : Fin w.k) : ∀ t,
    SoloInv w (runA eSolver w sch t) i (svc w sch i t)
  | 0 => by
    refine ⟨rfl, rfl, fun p _ => ?_⟩
    show (initS w.n w.k).1 ≠ .done
    simp [initS]
  | t + 1 => by
    have ih := run_eq_solo_event i t
    set c := runA eSolver w sch t with hc
    set m := svc w sch i t with hm
    obtain ⟨hn, hs, htr⟩ := ih
    show SoloInv w (event eSolver w.start c (sch t)) i (svc w sch i (t + 1))
    rw [svc_succ, ← hm]
    by_cases hsch : sch t = i
    · subst hsch
      unfold event
      cases hl : c.loc (sch t) with
      | stays p =>
        have hserv : ServedAt eSolver w sch t (sch t) := ⟨rfl, by rw [← hc]; simp [Served, hl]⟩
        rw [if_pos hserv]
        rw [hl] at hn
        simp only [Where.node] at hn
        subst hn
        simp only
        by_cases hh : eSolver.halted w.n w.k (c.st (sch t)) = true
        · rw [if_pos hh]
          rw [hs, eSolver_halted] at hh
          have hd : (soloOf w (sch t) m).2.1 = .done := by simpa using hh
          have hsolo : soloOf w (sch t) (m + 1) = soloOf w (sch t) m := by
            rw [soloOf, solo, if_pos hd]
          unfold SoloInv
          rw [hsolo]
          exact ⟨by rw [hl]; rfl, hs, htr⟩
        · rw [if_neg hh]
          exact actAt_soloInv w c (sch t) m (by rw [hl]; rfl) hs
      | toward p =>
        rw [hl] at hn
        simp only [Where.node] at hn
        subst hn
        simp only
        by_cases hh : (c.queue (soloOf w (sch t) m).1).head? = some (sch t)
        · have hserv : ServedAt eSolver w sch t (sch t) := ⟨rfl, by rw [← hc]; simp [Served, hl, hh]⟩
          rw [if_pos hserv, if_pos hh]
          exact actAt_soloInv w _ (sch t) m (by simp [arrive, Where.node]) (by simp only [arrive]; exact hs)
        · have hserv : ¬ ServedAt eSolver w sch t (sch t) := by
            rintro ⟨-, hS⟩; rw [← hc] at hS; simp [Served, hl] at hS; exact hh hS
          rw [if_neg hserv, if_neg hh, add_zero]
          exact ⟨by rw [hl]; rfl, hs, htr⟩
    · have hserv : ¬ ServedAt eSolver w sch t i := fun h => hsch h.1
      rw [if_neg hserv, add_zero]
      have hl := event_loc_ne eSolver w.start c (sch t) i (Ne.symm hsch)
      have hst := event_st_ne w c (sch t) i (Ne.symm hsch)
      exact ⟨by rw [hl]; exact hn, by rw [hst]; exact hs, fun p hp => htr p (by rw [← hl]; exact hp)⟩

end Run

/-! ## Correctness and time -/

/-- **After `2n + 1` services of every agent, the goal holds.** -/
theorem eSolver_done (ax : UDAxes) (hax : ax.goal = .exact) (w : UInstance) (hw : InstanceOk w)
    (sch : ASchedule w.k) (t : ℕ) (hcnt : ∀ i, 2 * w.n + 1 ≤ svc w sch i t) :
    ADone ax eSolver w (runA eSolver w sch t) := by
  obtain ⟨hn3, hk1, hkn, hinj⟩ := hw
  have : NeZero w.n := ⟨by omega⟩
  set H := Finset.univ.image w.start with hH
  have hHk : H.card = w.k := by
    rw [hH, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hfin : ∀ i, (runA eSolver w sch t).pos i = place H (chooseBase H) (w.start i) ∧
      (runA eSolver w sch t).loc i = .stays ((runA eSolver w sch t).pos i) ∧
      eSolver.halted w.n w.k ((runA eSolver w sch t).st i) = true := by
    intro i
    obtain ⟨hn, hs, htr⟩ := run_eq_solo_event w sch i t
    obtain ⟨h1, h2⟩ := solo_final Direction.directed (w.start i) (k := w.k) hHk.le _ (hcnt i)
    refine ⟨?_, ?_, ?_⟩
    · show ((runA eSolver w sch t).loc i).node = _
      rw [hn, soloOf, h1, home_add_dist (w.start i) (by omega)]
    · cases hl : (runA eSolver w sch t).loc i with
      | stays p => simp [AConf.pos, hl, Where.node]
      | toward p => exact absurd h2 (htr p hl)
    · rw [hs, eSolver_halted, soloOf, h2]; rfl
  refine ⟨fun i => (hfin i).2.1, ?_, fun i => (hfin i).2.2⟩
  have hpos : (runA eSolver w sch t).pos = fun i => place H (chooseBase H) (w.start i) :=
    funext fun i => (hfin i).1
  rw [hpos, hax]
  refine ⟨fun i j hij => hinj (place_injOn H (by omega) _ (Finset.mem_image_of_mem _
    (Finset.mem_univ i)) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hij), ?_⟩
  have himg : Finset.univ.image (fun i => place H (chooseBase H) (w.start i)) =
      H.image (place H (chooseBase H)) := by
    rw [hH, Finset.image_image]; rfl
  rw [himg, ← hHk]
  exact uniformSet_image_place H (by omega) (by omega) _

/-- **The time bound**: `2n + 1` rounds under every fair schedule. -/
theorem eSolver_timeBound (ax : UDAxes) (hax : ax.goal = .exact) (w : UInstance)
    (hw : InstanceOk w) : ATimeBound ax eSolver w (2 * w.n + 1) :=
  fun sch _ t hR => eSolver_done ax hax w hw sch t
    (fun i => served_count_of_rounds eSolver w sch _ t hR i)

theorem eSolver_solves (ax : UDAxes) (hax : ax.goal = .exact) (w : UInstance)
    (hw : InstanceOk w) : ASolves ax eSolver w :=
  solves_of_timeBound eSolver w ax hw (eSolver_timeBound ax hax w hw)

/-- **The memory**: at most `3 k log₂ n + 3` bits (the states of `Solver.solver`, one message). -/
theorem eSolver_bits_le (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    Nat.clog 2 (eSolver.states n k) + Nat.clog 2 (eSolver.msgs n k) ≤ 3 * (k * Nat.log2 n) + 3 := by
  have := solver_bits_le n k hn hk
  show Nat.clog 2 (solver.states n k) + Nat.clog 2 1 ≤ _
  simpa using this


/-! ## The time lower bound on the event engine -/

section Lower

/-- The number of events before `t` at which `i` is scheduled. -/
def cntS {k : ℕ} (sch : ASchedule k) (i : Fin k) : ℕ → ℕ
  | 0 => 0
  | t + 1 => cntS sch i t + if sch t = i then 1 else 0

/-- One event moves the scheduled agent at most one edge, and no other agent. -/
theorem event_pos (alg : AAlgorithm) {n k : ℕ} (home : Fin k → ZMod n) (c : Cfg alg n k)
    (j i : Fin k) :
    (event alg home c j).pos i = c.pos i ∨
      (j = i ∧ (event alg home c j).pos i = c.pos i + 1) := by
  by_cases hji : j = i
  · subst hji
    unfold event
    cases hl : c.loc j with
    | stays p =>
      simp only
      split_ifs with hh
      · exact Or.inl rfl
      · unfold actAt AConf.pos
        split_ifs <;> simp [hl, Where.node]
    | toward p =>
      simp only
      split_ifs with hh
      · unfold actAt AConf.pos
        split_ifs <;> simp [arrive, hl, Where.node]
      · exact Or.inl rfl
  · left
    unfold AConf.pos
    rw [event_loc_ne alg home c j i (Ne.symm hji)]

/-- **Displacement**: after `t` events an agent is at most as many edges from its home as it
has been scheduled. -/
theorem run_disp (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k) (i : Fin w.k) :
    ∀ t, ∃ d : ℕ, d ≤ cntS sch i t ∧ (runA alg w sch t).pos i = w.start i + (d : ZMod w.n)
  | 0 => ⟨0, le_rfl, by simp [runA, initA, AConf.pos, Where.node]⟩
  | t + 1 => by
    obtain ⟨d, hd, hp⟩ := run_disp alg w sch i t
    rcases event_pos alg w.start (runA alg w sch t) (sch t) i with h | ⟨hs, h⟩
    · refine ⟨d, ?_, ?_⟩
      · show d ≤ cntS sch i t + _; omega
      · show (event alg w.start (runA alg w sch t) (sch t)).pos i = _
        rw [h, hp]
    · refine ⟨d + 1, ?_, ?_⟩
      · show d + 1 ≤ cntS sch i t + _; rw [if_pos hs]; omega
      · show (event alg w.start (runA alg w sch t) (sch t)).pos i = _
        rw [h, hp]; push_cast; ring

/-- The instance of the lower bound: two agents on the adjacent nodes `0, 1` of a ring of
`N + 3` nodes. -/
abbrev wN (N : ℕ) : UInstance := ⟨N + 3, 2, fun i => ((i.val : ℕ) : ZMod (N + 3))⟩

theorem wN_ok (N : ℕ) : InstanceOk (wN N) := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro i j hij
  simp only [wN, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
  exact Fin.ext hij

/-- The alternating schedule of two agents. -/
def alt : ASchedule 2 := fun u => ⟨u % 2, Nat.mod_lt _ (by norm_num)⟩

theorem alt_eq_iff (u : ℕ) (i : Fin 2) : alt u = i ↔ u % 2 = i.val := by
  simp [alt, Fin.ext_iff]

theorem alt_fair : Fair alt := fun i t => ⟨2 * t + i.val, by omega, by
  rw [alt_eq_iff]; have := i.2; omega⟩

theorem cntS_alt (i : Fin 2) : ∀ t, cntS alt i t = (t + 1 - i.val) / 2
  | 0 => by have := i.2; simp [cntS]; omega
  | t + 1 => by
    have ih := cntS_alt i t
    have hi := i.2
    simp only [cntS, ih]
    by_cases h : t % 2 = i.val
    · rw [if_pos ((alt_eq_iff t i).2 h)]; omega
    · rw [if_neg (fun h' => h ((alt_eq_iff t i).1 h'))]; omega

theorem fin2_eq (i x y : Fin 2) (hx : x ≠ i) (hy : y ≠ i) : x = y := by
  rw [Ne, Fin.ext_iff] at hx hy; rw [Fin.ext_iff]; have := x.2; have := y.2; have := i.2; omega

/-- **Under the alternating schedule an agent is served at its first or its second turn**: if
it is behind the other agent in its queue, that agent is served next and leaves the queue. -/
theorem alt_served (alg : AAlgorithm) (N : ℕ) (a : ℕ) (i : Fin 2) (ha : a % 2 = i.val) :
    ServedAt alg (wN N) alt a i ∨ ServedAt alg (wN N) alt (a + 2) i := by
  by_cases hs : Served (runA alg (wN N) alt a) i
  · exact Or.inl ⟨(alt_eq_iff a i).2 ha, hs⟩
  right
  refine ⟨(alt_eq_iff (a + 2) i).2 (by omega), ?_⟩
  set c := runA alg (wN N) alt a with hc
  have hq := runA_queuesOk alg (wN N) alt a
  rw [← hc] at hq
  cases hl : c.loc i with
  | stays p => exact absurd (by simp [Served, hl]) hs
  | toward p =>
    have hnh : (c.queue p).head? ≠ some i := fun h => hs (by simp [Served, hl, h])
    have himem : i ∈ c.queue p := (hq.1 i p).1 hl
    obtain ⟨x, rest, hxr⟩ : ∃ x rest, c.queue p = x :: rest := by
      cases h : c.queue p with
      | nil => rw [h] at himem; cases himem
      | cons x rest => exact ⟨x, rest, rfl⟩
    have hxi : x ≠ i := fun h => hnh (by rw [hxr, h]; rfl)
    have hx : alt (a + 1) = x := by
      apply fin2_eq i
      · rw [Ne, alt_eq_iff]; omega
      · exact hxi
    -- the event at `a` does nothing
    have h1 : runA alg (wN N) alt (a + 1) = c := by
      show event alg (wN N).start c (alt a) = c
      rw [(alt_eq_iff a i).2 ha]
      unfold event
      rw [hl]
      simp only
      rw [if_neg hnh]
    have hhead : (c.queue p).head? = some x := by rw [hxr]; rfl
    have h2 : runA alg (wN N) alt (a + 2) = event alg (wN N).start c x := by
      show event alg (wN N).start (runA alg (wN N) alt (a + 1)) (alt (a + 1)) = _
      rw [h1, hx]
    obtain ⟨hloc, -⟩ := event_qIndex alg (wN N) c x i hxi p hq hl
    have hlt := event_qIndex_head alg (wN N) c x i hxi p hq hl hhead
    have hle : qIndex (c.queue p) i < 2 := by
      have h3 : (c.queue p).idxOf i < (c.queue p).length := List.idxOf_lt_length_of_mem himem
      have h4 := hq.2 p
      have h5 : (c.queue p).length ≤ 2 := by
        simpa using h4.length_le_card
      unfold qIndex; omega
    rw [h2]
    have hq2 := runA_queuesOk alg (wN N) alt (a + 2)
    rw [h2] at hq2
    have himem2 : i ∈ (event alg (wN N).start c x).queue p := (hq2.1 i p).1 hloc
    have h0 : qIndex ((event alg (wN N).start c x).queue p) i = 0 := by
      have : qIndex (c.queue p) i ≠ 0 := by
        unfold qIndex; rw [hxr, List.idxOf_cons_ne _ hxi]; omega
      omega
    simp only [Served, hloc]
    revert himem2 h0
    cases (event alg (wN N).start c x).queue p with
    | nil => intro h; cases h
    | cons y l =>
      intro _ h0
      by_cases hy : y = i
      · rw [hy]; rfl
      · exfalso; unfold qIndex at h0; rw [List.idxOf_cons_ne _ hy] at h0; omega

/-- Under the alternating schedule, `r` rounds have ended by event `4r`. -/
theorem alt_rounds (alg : AAlgorithm) (N : ℕ) : ∀ r, ERoundsBy alg (wN N) alt r (4 * r)
  | 0 => trivial
  | r + 1 => ⟨4 * r, by omega, alt_rounds alg N r, fun i => by
      have hi : i.val < 2 := i.2
      rcases alt_served alg N (4 * r + i.val) i (by omega) with h | h
      · exact ⟨_, by omega, by omega, h⟩
      · exact ⟨_, by omega, by omega, h⟩⟩

/-- **Ω(n) time on the event engine**: whatever the algorithm, two agents on adjacent nodes of
a ring of `n = N + 3` nodes, under the alternating schedule, are not deployed exactly before
`(n - 3)/4` rounds: a time bound `T` forces `n ≤ 4T + 3`. -/
theorem time_lower_event (ax : UDAxes) (hax : ax.goal = .exact) (alg : AAlgorithm) (N T : ℕ)
    (hT : ATimeBound ax alg (wN N) T) : N + 3 ≤ 4 * T + 3 := by
  have : NeZero (N + 3) := ⟨by omega⟩
  have hD := hT alt alt_fair (4 * T) (alt_rounds alg N T)
  have hDep := hD.2.1
  rw [hax] at hDep
  obtain ⟨hinj, hU⟩ := hDep
  set pos := (runA alg (wN N) alt (4 * T)).pos with hpos
  have hne : pos 0 ≠ pos 1 := fun h => absurd (hinj h) (by simp)
  have hf1 := hU.far (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    (Finset.mem_image_of_mem _ (Finset.mem_univ 1)) hne
  have hf2 := hU.far (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
    (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) (Ne.symm hne)
  obtain ⟨d0, hd0, hp0⟩ := run_disp alg (wN N) alt 0 (4 * T)
  obtain ⟨d1, hd1, hp1⟩ := run_disp alg (wN N) alt 1 (4 * T)
  rw [cntS_alt] at hd0 hd1
  simp only [Fin.val_zero, Fin.val_one] at hd0 hd1
  set δ : ℤ := 1 + d1 - d0 with hδ
  have hdiff : pos 1 - pos 0 = (δ : ZMod (N + 3)) := by
    rw [hpos, hp0, hp1, hδ]; simp only [wN, Fin.val_zero, Fin.val_one]; push_cast; ring
  have hdiff' : pos 0 - pos 1 = ((-δ : ℤ) : ZMod (N + 3)) := by
    rw [Int.cast_neg, ← hdiff]; ring
  simp only [wN] at hf1 hf2
  rcases le_or_gt 0 δ with h0 | h0
  · have := val_intCast_le (n := N + 3) δ h0
    rw [← hdiff] at this
    have := hf1.trans this
    omega
  · have := val_intCast_le (n := N + 3) (-δ) (by omega)
    rw [← hdiff'] at this
    have := hf2.trans this
    omega

/-- **Ω(n) time over the event model** of a variant with the exact goal, for every algorithm
(the `c = 4` of `NeedsOmegaTimeT`). -/
theorem needsOmegaTime_event (ax : UDAxes) (hax : ax.goal = .exact) (g : UDGoal) :
    NeedsOmegaTimeT (assemble ax g) (fun w => (assemble ax g).size w) := by
  classical
  intro alg _
  refine ⟨4, by norm_num, fun N => ⟨wN N, wN_ok N, trivial, by show N ≤ N + 3; omega, ?_⟩⟩
  by_cases hb : ∃ T, ATimeBound ax alg (wN N) T
  · right
    have hspec : ATimeBound ax alg (wN N) (aTime ax alg (wN N)) := by
      unfold aTime; rw [dif_pos hb]; exact Nat.find_spec hb
    have := time_lower_event ax hax alg N _ hspec
    show N + 3 ≤ 4 * (if InstanceOk (wN N) then aTime ax alg (wN N) else 0) + 4
    rw [if_pos (wN_ok N)]
    omega
  · exact Or.inl hb

end Lower

/-! ## The rows over the event model -/

/-- One admitted instance: one agent on a ring of three nodes. -/
def w₀ : UInstance := ⟨3, 1, fun _ => 0⟩

theorem w₀_ok : InstanceOk w₀ :=
  ⟨le_rfl, le_rfl, by decide, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩

/-- **[Shibata2018Uniform] §3.1 on the event model**: `O(k log n)` bits, `O(n)` rounds. -/
theorem eSolver_claimT (ax : UDAxes) (hax : ax.goal = .exact) (g : UDGoal) :
    ClaimT (assemble ax g) .finite .finite (.bigO fun w => w.k * Nat.log2 w.n)
      (.bigO fun w => w.n) := by
  classical
  refine ⟨eSolver, 0, ⟨w₀, w₀_ok, trivial⟩, trivial, ⟨3, fun w hw => ?_⟩,
    ⟨⟨2, fun w hw => ?_⟩, fun w hw => ⟨_, eSolver_timeBound ax hax w hw.1⟩⟩,
    fun w hw => eSolver_solves ax hax w hw.1⟩
  · have hw' : InstanceOk w := hw.1
    show (if InstanceOk w then
      Nat.clog 2 (eSolver.states w.n w.k) + Nat.clog 2 (eSolver.msgs w.n w.k) else 0) ≤ _
    rw [if_pos hw']
    exact eSolver_bits_le w.n w.k hw'.1 hw'.2.1
  · have hw' : InstanceOk w := hw.1
    show (if InstanceOk w then aTime ax eSolver w else 0) ≤ _
    rw [if_pos hw']
    have := aTime_le ax eSolver w (eSolver_timeBound ax hax w hw')
    show _ ≤ 2 * w.n + 2
    omega

/-- **Row 1** (`obligation_Shibata2018Uniform_static_ring_0`, 12 Nov 2026): memory `O(k log n)`,
time `O(n)`, over the generated **event model** of `static-ring`. -/
theorem row_static_ring_0_fifo :
    Claims.uniform_deployment_graphs.obligation_Shibata2018Uniform_static_ring_0
      Models.model_static_ring_fifo Models.model_static_ring_fifo_assumptions :=
  eSolver_claimT Models.axes_static_ring rfl Models.familyGoal

/-- **Row 6** (`obligation_lb_Shibata2018Uniform_static_ring_1`): `Ω(n)` time over the event
model; not vacuous (`eSolver_solves`). -/
theorem row_lb_static_ring_1_fifo :
    Claims.uniform_deployment_graphs.obligation_lb_Shibata2018Uniform_static_ring_1
      Models.model_static_ring_fifo Models.model_static_ring_fifo_assumptions :=
  needsOmegaTime_event Models.axes_static_ring rfl Models.familyGoal

/-- The witness of non-vacuity of row 6: `eSolver` solves every admitted instance. -/
theorem row_lb_static_ring_1_fifo_nonvacuous :
    ∃ u : Models.model_static_ring_fifo.Algo, ∀ w, Models.model_static_ring_fifo.admits u w →
      Models.model_static_ring_fifo.Solves u w :=
  ⟨eSolver, fun w hw => eSolver_solves Models.axes_static_ring rfl w hw⟩

/-- **Row 8** (`obligation_optimal_time_static_ring`): time `Θ(n)` over the event model. -/
theorem row_optimal_time_static_ring_fifo :
    Claims.uniform_deployment_graphs.obligation_optimal_time_static_ring
      Models.model_static_ring_fifo Models.model_static_ring_fifo_assumptions :=
  ⟨row_static_ring_0_fifo, row_lb_static_ring_1_fifo⟩

end MobilityMatters.Survey.UniformDeploymentGraphs.EventSolver

#print axioms MobilityMatters.Survey.UniformDeploymentGraphs.EventSolver.row_static_ring_0_fifo
#print axioms MobilityMatters.Survey.UniformDeploymentGraphs.EventSolver.row_optimal_time_static_ring_fifo
