module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Places

@[expose] public section

/-!
# A uniform deployment algorithm for static rings

An algorithm (`solver`) that solves uniform deployment on every static ring, directed or not,
under every fair asynchronous schedule, in at most `2n + 1` rounds, with `O(k log n)` bits of
memory -- the bounds the survey reports for [Shibata2018Uniform] (time `Θ(n)`, memory
`O(k log n)`).

The agent knows `n` (and `k`: the model gives both; the algorithm uses `k` only to bound its
memory). Its program:

1. **Tour** (`n` activations): walk once around the ring clockwise, recording the offsets
   (from the home) of the nodes with a token. At most `k` offsets, of `⌈log₂ n⌉` bits each.
2. **Choose** (one activation, back home): from the token set `S` relative to the home,
   compute the place `relTarget S` (`Places.lean`): a canonical base, the rank of the home
   from it, and the place `base + ⌊rank · n / k⌋`. Store the clockwise distance to it.
3. **Walk** clockwise that many edges, then **halt**.

The agents never look at each other (only at the tokens, which lie on the homes from the
start), so an agent's trajectory depends only on how many times it has been activated
(`run_eq_solo`), whatever the schedule; once `2n + 1` rounds have ended every agent has
halted on its place (`solo_final`). The places are pairwise distinct and evenly spread
(`Places.place_shift`, `Places.uniformSet_image_place`), even when the start is periodic.

The tours and the walks take at most `2n` moves per agent, so `O(kn)` moves in all; the model
has no move measure, and this is not formalised.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.Solver

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Places

/-! ## The program -/

/-- The phase of an agent. -/
inductive Phase where
  | tour
  | walk
  | done
  deriving DecidableEq

instance : Fintype Phase := ⟨{.tour, .walk, .done}, by intro x; cases x <;> simp⟩

/-- The recorded token offsets: at most `k` of them. -/
abbrev Seen (n k : ℕ) := {S : Finset (Fin n) // S.card ≤ k}

/-- The state of an agent: the phase, a counter, the recorded token offsets. -/
abbrev SState (n k : ℕ) := Phase × Fin (n + 1) × Seen n k

/-- Record an offset (never more than `k`). -/
def insertG {n k : ℕ} (S : Seen n k) (d : Fin n) : Seen n k :=
  if h : (insert d S.1).card ≤ k then ⟨insert d S.1, h⟩ else S

/-- The clockwise distance from the home to the agent's place, from the recorded offsets. -/
noncomputable def offset (n : ℕ) (S : Finset (Fin n)) : ℕ :=
  (relTarget (S.image fun d : Fin n => ((d.val : ℕ) : ZMod n))).val

/-- The initial state. -/
def initS (n k : ℕ) : SState n k := (.tour, 0, ⟨∅, by simp⟩)

/-- **The program**: one activation. -/
noncomputable def pstep (n k : ℕ) (s : SState n k) (v : View) : SState n k × Move :=
  match s with
  | (.tour, c, S) =>
    if h : c.val < n then
      ((.tour, ⟨c.val + 1, by omega⟩, if v.token then insertG S ⟨c.val, h⟩ else S), .cw)
    else ((.walk, ⟨min (offset n S.1) n, by omega⟩, S), .stay)
  | (.walk, c, S) =>
    if c.val = 0 then ((.done, c, S), .stay) else ((.walk, ⟨c.val - 1, by omega⟩, S), .cw)
  | (.done, c, S) => ((.done, c, S), .stay)

/-- **The algorithm**: the program, its states numbered. -/
noncomputable def solver : UAlgorithm where
  states n k := Fintype.card (SState n k)
  init n k := Fintype.equivFin _ (initS n k)
  halted n k s := decide (((Fintype.equivFin (SState n k)).symm s).1 = .done)
  step n k s v :=
    ((Fintype.equivFin _) (pstep n k ((Fintype.equivFin (SState n k)).symm s) v).1,
      (pstep n k ((Fintype.equivFin (SState n k)).symm s) v).2)

theorem pstep_token (n k : ℕ) (s : SState n k) (v : View) :
    pstep n k s v = pstep n k s ⟨v.token, 0, false⟩ := by
  obtain ⟨ph, c, S⟩ := s
  cases ph <;> rfl

theorem solver_halted (n k : ℕ) (s : SState n k) :
    solver.halted n k (Fintype.equivFin _ s) = decide (s.1 = .done) := by
  simp [solver]

theorem solver_step (n k : ℕ) (s : SState n k) (v : View) :
    solver.step n k (Fintype.equivFin _ s) v =
      (Fintype.equivFin _ (pstep n k s v).1, (pstep n k s v).2) := by
  simp [solver]

/-! ## One agent alone -/

/-- The trajectory of an agent with home `h`, after `m` activations, the tokens lying on `H`. -/
noncomputable def solo (dir : Direction) (n k : ℕ) (H : Finset (ZMod n)) (h : ZMod n) :
    ℕ → ZMod n × SState n k
  | 0 => (h, initS n k)
  | m + 1 =>
    if (solo dir n k H h m).2.1 = .done then solo dir n k H h m else
      ((moveResult dir none (solo dir n k H h m).1
          (pstep n k (solo dir n k H h m).2 ⟨decide ((solo dir n k H h m).1 ∈ H), 0, false⟩).2),
        (pstep n k (solo dir n k H h m).2 ⟨decide ((solo dir n k H h m).1 ∈ H), 0, false⟩).1)

/-- The number of activations of agent `i` before step `t`. -/
def cnt {k : ℕ} (sch : USchedule k) (i : Fin k) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s => sch s i = true).card

theorem cnt_succ {k : ℕ} (sch : USchedule k) (i : Fin k) (t : ℕ) :
    cnt sch i (t + 1) = cnt sch i t + if sch t i = true then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem cnt_mono {k : ℕ} (sch : USchedule k) (i : Fin k) {t t' : ℕ} (h : t ≤ t') :
    cnt sch i t ≤ cnt sch i t' := by
  unfold cnt
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
  exact ⟨by omega, hs.2⟩

/-- **The agents are independent**: on a static ring, an agent of `solver` is where its solo
trajectory is after as many activations as it has had. -/
theorem run_eq_solo (ax : UDAxes) (hst : ax.dynamics = .static) (w : UInstance)
    (sch : USchedule w.k) (adv : UAdversary solver w.n w.k) (hadv : AdvOk ax adv)
    (i : Fin w.k) : ∀ t,
      (run solver ax.direction w sch adv t).pos i =
        (solo ax.direction w.n w.k (Finset.univ.image w.start) (w.start i) (cnt sch i t)).1 ∧
      (run solver ax.direction w sch adv t).st i =
        Fintype.equivFin _
          (solo ax.direction w.n w.k (Finset.univ.image w.start) (w.start i) (cnt sch i t)).2
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hp, hs⟩ := run_eq_solo ax hst w sch adv hadv i t
    set c := run solver ax.direction w sch adv t with hc
    set q := solo ax.direction w.n w.k (Finset.univ.image w.start) (w.start i) (cnt sch i t)
      with hq
    have hnone : adv t c = none := hadv hst t c
    have htok : (viewOf w.start c i).token = decide (q.1 ∈ Finset.univ.image w.start) := by
      simp only [viewOf, hp, Finset.mem_image, Finset.mem_univ, true_and]
    have hstep : solver.step w.n w.k (c.st i) (viewOf w.start c i) =
        (Fintype.equivFin _ (pstep w.n w.k q.2 ⟨decide (q.1 ∈ Finset.univ.image w.start), 0,
          false⟩).1, (pstep w.n w.k q.2 ⟨decide (q.1 ∈ Finset.univ.image w.start), 0,
          false⟩).2) := by
      rw [hs, solver_step, pstep_token, htok]
    have hhalt : solver.halted w.n w.k (c.st i) = decide (q.2.1 = .done) := by
      rw [hs, solver_halted]
    show (c.next solver ax.direction w.n w.k w.start (sch t) (adv t c)).pos i = _ ∧
      (c.next solver ax.direction w.n w.k w.start (sch t) (adv t c)).st i = _
    simp only [Conf.next, hnone, hhalt, hstep, cnt_succ]
    by_cases hsch : sch t i = true
    · simp only [hsch, ite_true, Bool.true_and]
      rw [solo, ← hq]
      by_cases hd : q.2.1 = .done
      · simp [hd, hp, hs]; rfl
      · simp [hd, hp]; rfl
    · simp only [hsch, Bool.false_and, Bool.false_eq_true, ite_false, add_zero]
      exact ⟨hp, hs⟩

/-! ## The solo trajectory in closed form -/

section Closed

variable (dir : Direction) {n k : ℕ} [NeZero n] (H : Finset (ZMod n)) (h : ZMod n)

/-- The offsets of the token nodes among the first `m` nodes from the home. -/
def Srel (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun d : Fin n => d.val < m ∧ h + ((d.val : ℕ) : ZMod n) ∈ H

theorem Srel_card (m : ℕ) : (Srel H h m).card ≤ H.card := by
  apply Finset.card_le_card_of_injOn (fun d : Fin n => h + ((d.val : ℕ) : ZMod n))
  · intro d hd
    simp only [Srel, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hd
    exact hd.2
  · intro d _ d' _ hdd
    simp only [add_right_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt d.2,
      Nat.mod_eq_of_lt d'.2] at hdd
    exact Fin.ext hdd

theorem Srel_zero : Srel H h 0 = ∅ := by
  ext d; simp [Srel]

theorem Srel_succ_mem (m : ℕ) (hm : m < n) (hmem : h + (m : ZMod n) ∈ H) :
    insert ⟨m, hm⟩ (Srel H h m) = Srel H h (m + 1) := by
  ext d
  simp only [Srel, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨by simp, hmem⟩
    · exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases hdm : d.val = m
    · left; exact Fin.ext hdm
    · right; exact ⟨by omega, h2⟩

theorem Srel_succ_not_mem (m : ℕ) (hmem : h + (m : ZMod n) ∉ H) :
    Srel H h m = Srel H h (m + 1) := by
  ext d
  simp only [Srel, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hdm
    have : d.val = m := by omega
    rw [this] at h2; exact hmem h2

/-- The distance the agent walks after its tour. -/
noncomputable def walkLen : ℕ := offset n (Srel H h n)

theorem walkLen_lt : walkLen H h < n := ZMod.val_lt _

variable {H} (hHk : H.card ≤ k)

include hHk in
/-- **The tour**: after `m ≤ n` activations the agent is `m` nodes clockwise of its home and
has recorded the token offsets below `m`. -/
theorem solo_tour : ∀ m (hm : m ≤ n), solo dir n k H h m =
    (h + (m : ZMod n), (.tour, ⟨m, by omega⟩, ⟨Srel H h m, (Srel_card H h m).trans hHk⟩))
  | 0, _ => by
    simp only [solo, initS, Nat.cast_zero, add_zero, Prod.mk.injEq, true_and]
    refine ⟨rfl, Subtype.ext ?_⟩
    simp [Srel_zero]
  | m + 1, hm => by
    rw [solo, solo_tour m (by omega)]
    simp only [reduceCtorEq, ite_false, pstep, dif_pos (show m < n by omega)]
    simp only [Prod.mk.injEq, true_and]
    refine ⟨by simp [moveResult]; ring, ?_⟩
    by_cases hmem : h + (m : ZMod n) ∈ H
    · simp only [hmem, decide_true, ite_true, insertG]
      have hset := Srel_succ_mem H h m (by omega) hmem
      rw [dif_pos (by rw [hset]; exact (Srel_card H h (m + 1)).trans hHk)]
      exact Subtype.ext hset
    · simp only [hmem, decide_false, Bool.false_eq_true, ite_false]
      exact Subtype.ext (Srel_succ_not_mem H h m hmem)

include hHk in
/-- **The walk**: `j ≤ dist` activations after the tour, the agent is `j` nodes clockwise of
its home. -/
theorem solo_walk : ∀ j (hj : j ≤ walkLen H h), solo dir n k H h (n + 1 + j) =
    (h + (j : ZMod n), (.walk, ⟨walkLen H h - j, by have := walkLen_lt H h; omega⟩,
      ⟨Srel H h n, (Srel_card H h n).trans hHk⟩))
  | 0, _ => by
    show solo dir n k H h (n + 1) = _
    rw [solo, solo_tour dir h hHk n le_rfl]
    simp only [reduceCtorEq, ite_false, pstep, dif_neg (lt_irrefl n)]
    simp only [Prod.mk.injEq, Fin.mk.injEq, true_and, and_true]
    refine ⟨by simp [moveResult], ?_⟩
    rw [Nat.sub_zero]; exact Nat.min_eq_left (walkLen_lt H h).le
  | j + 1, hj => by
    rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by omega, solo, solo_walk j (by omega)]
    simp only [reduceCtorEq, ite_false, pstep]
    rw [if_neg (show walkLen H h - j ≠ 0 by omega)]
    simp only [Prod.mk.injEq, Fin.mk.injEq, true_and, and_true]
    exact ⟨by simp [moveResult]; ring, by omega⟩

include hHk in
theorem solo_done : solo dir n k H h (n + 2 + walkLen H h) =
    (h + (walkLen H h : ZMod n), (.done, ⟨0, by omega⟩,
      ⟨Srel H h n, (Srel_card H h n).trans hHk⟩)) := by
  rw [show n + 2 + walkLen H h = (n + 1 + walkLen H h) + 1 by omega, solo,
    solo_walk dir h hHk (walkLen H h) le_rfl]
  simp only [reduceCtorEq, ite_false, pstep, Nat.sub_self, ite_true]
  rfl

include hHk in
/-- **After `2n + 1` activations** the agent has halted, `dist` nodes clockwise of its home. -/
theorem solo_final (m : ℕ) (hm : 2 * n + 1 ≤ m) :
    (solo dir n k H h m).1 = h + (walkLen H h : ZMod n) ∧ (solo dir n k H h m).2.1 = .done := by
  have hd := walkLen_lt H h
  have hstable : ∀ j, solo dir n k H h (n + 2 + walkLen H h + j) =
      solo dir n k H h (n + 2 + walkLen H h) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← add_assoc, solo, ih, solo_done dir h hHk]
      simp
  have := hstable (m - (n + 2 + walkLen H h))
  rw [show n + 2 + walkLen H h + (m - (n + 2 + walkLen H h)) = m by omega, solo_done dir h hHk] at this
  rw [this]
  exact ⟨rfl, rfl⟩

/-- The recorded offsets, read as nodes, are the token set relative to the home. -/
theorem image_Srel : (Srel H h n).image (fun d : Fin n => ((d.val : ℕ) : ZMod n)) = rot h H := by
  ext y
  simp only [Finset.mem_image, Srel, Finset.mem_filter, Finset.mem_univ, true_and, rot]
  constructor
  · rintro ⟨d, ⟨-, hd⟩, rfl⟩
    exact ⟨_, hd, by ring⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨(x - h).val, ZMod.val_lt _⟩, ⟨ZMod.val_lt _, ?_⟩, ?_⟩
    · simp only [ZMod.natCast_zmod_val]; convert hx using 1; ring
    · exact ZMod.natCast_zmod_val _

/-- **The agent's place**: `dist` nodes clockwise of the home `h` is the place of `h`
computed from a fixed base of the token set. -/
theorem home_add_dist (hne : 0 < H.card) :
    h + (walkLen H h : ZMod n) = place H (chooseBase H) h := by
  rw [walkLen, offset, image_Srel, ZMod.natCast_zmod_val, relTarget]
  set c := chooseBase (rot h H) with hc
  have hbase : IsBase H (h + c) := isBase_of_rot (isBase_chooseBase (rot h H))
  have hcard : (rot h H).card = H.card :=
    Finset.card_image_of_injective _ (sub_left_injective)
  have hrank : rank (rot h H) c 0 = rank H (h + c) h := by
    unfold rank rot
    rw [Finset.filter_image, Finset.card_image_of_injective _ sub_left_injective]
    congr 1
    apply Finset.filter_congr
    intro x _
    rw [show x - h - c = x - (h + c) by ring, show (0 : ZMod n) - c = h - (h + c) by ring]
  have hshift := place_shift H hne (chooseBase H) (h + c - chooseBase H)
    (isBase_shift (isBase_chooseBase H) hbase) h
  rw [show chooseBase H + (h + c - chooseBase H) = h + c by ring] at hshift
  rw [hshift, place, place, hcard, hrank, ← add_assoc]

end Closed

/-! ## Rounds and activations -/

theorem cnt_ge_of_roundsBy {k : ℕ} (sch : USchedule k) :
    ∀ j t, RoundsBy sch j t → ∀ i, j ≤ cnt sch i t
  | 0, _, _, _ => Nat.zero_le _
  | j + 1, t, ⟨s, _, hR, hall⟩, i => by
    obtain ⟨u, hsu, hut, hu⟩ := hall i
    have h1 := cnt_ge_of_roundsBy sch j s hR i
    have h2 : cnt sch i s ≤ cnt sch i u := cnt_mono sch i hsu
    have h3 : cnt sch i (u + 1) = cnt sch i u + 1 := by rw [cnt_succ, if_pos hu]
    have h4 : cnt sch i (u + 1) ≤ cnt sch i t := cnt_mono sch i hut
    omega

theorem fair_of_schedOk (ax : UDAxes) {k : ℕ} (sch : USchedule k) (h : SchedOk ax sch) :
    ∀ i t, ∃ t' ≥ t, sch t' i = true := by
  cases hT : ax.timing <;> simp only [SchedOk, hT] at h
  · exact h
  · exact fun i t => ⟨t, le_rfl, h t i⟩

theorem exists_roundsBy {k : ℕ} (sch : USchedule k) (hf : ∀ i t, ∃ t' ≥ t, sch t' i = true) :
    ∀ j, ∃ t, RoundsBy sch j t
  | 0 => ⟨0, trivial⟩
  | j + 1 => by
    obtain ⟨s, hs⟩ := exists_roundsBy sch hf j
    choose u hu1 hu2 using fun i => hf i s
    refine ⟨s + Finset.univ.sup u + 1, s, by omega, hs, fun i => ⟨u i, hu1 i, ?_, hu2 i⟩⟩
    have := Finset.le_sup (f := u) (Finset.mem_univ i)
    omega

/-! ## Correctness -/

/-- An exact deployment is an almost uniform one. -/
theorem deployed_of_exact (g : GoalKind) {n k : ℕ} (pos : Fin k → ZMod n) (hk : 1 ≤ k)
    (h : Deployed .exact pos) : Deployed g pos := by
  cases g
  · exact h
  · exact ⟨⟨0, hk⟩, _, h.2, fun i _ => Finset.mem_image_of_mem pos (Finset.mem_univ i),
      fun i j _ _ hij => h.1 hij⟩

/-- **After `2n + 1` activations of every agent, the goal holds.** -/
theorem solver_done (ax : UDAxes) (hst : ax.dynamics = .static) (w : UInstance)
    (hw : InstanceOk w) (sch : USchedule w.k) (adv : UAdversary solver w.n w.k)
    (hadv : AdvOk ax adv) (t : ℕ) (hcnt : ∀ i, 2 * w.n + 1 ≤ cnt sch i t) :
    Done ax solver w (run solver ax.direction w sch adv t) := by
  obtain ⟨hn3, hk1, hkn, hinj⟩ := hw
  have : NeZero w.n := ⟨by omega⟩
  set H := Finset.univ.image w.start with hH
  have hHk : H.card = w.k := by
    rw [hH, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hfin : ∀ i, (run solver ax.direction w sch adv t).pos i =
      place H (chooseBase H) (w.start i) ∧
      solver.halted w.n w.k ((run solver ax.direction w sch adv t).st i) = true := by
    intro i
    obtain ⟨hp, hs⟩ := run_eq_solo ax hst w sch adv hadv i t
    obtain ⟨h1, h2⟩ := solo_final ax.direction (w.start i) (k := w.k) hHk.le _ (hcnt i)
    refine ⟨?_, ?_⟩
    · rw [hp, h1, home_add_dist (w.start i) (by omega)]
    · rw [hs, solver_halted, h2]; rfl
  refine ⟨?_, fun i => (hfin i).2⟩
  have hpos : (run solver ax.direction w sch adv t).pos =
      fun i => place H (chooseBase H) (w.start i) := funext fun i => (hfin i).1
  rw [hpos]
  apply deployed_of_exact _ _ hk1
  refine ⟨fun i j hij => hinj (place_injOn H (by omega) _ (Finset.mem_image_of_mem _
    (Finset.mem_univ i)) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hij), ?_⟩
  have himg : Finset.univ.image (fun i => place H (chooseBase H) (w.start i)) =
      H.image (place H (chooseBase H)) := by
    rw [hH, Finset.image_image]; rfl
  rw [himg, ← hHk]
  exact uniformSet_image_place H (by omega) (by omega) _

/-- **The time bound**: `2n + 1` rounds, on every static ring, under every fair schedule. -/
theorem solver_timeBound (ax : UDAxes) (hst : ax.dynamics = .static) (w : UInstance)
    (hw : InstanceOk w) : TimeBound ax solver w (2 * w.n + 1) :=
  fun sch adv _ hadv t hR =>
    solver_done ax hst w hw sch adv hadv t (cnt_ge_of_roundsBy sch _ t hR)

/-- **The algorithm solves uniform deployment on every static ring.** -/
theorem solver_solves (ax : UDAxes) (hst : ax.dynamics = .static) (w : UInstance)
    (hw : InstanceOk w) : USolves ax solver w := by
  refine ⟨hw, fun sch adv hsch hadv => ?_⟩
  obtain ⟨t, ht⟩ := exists_roundsBy sch (fair_of_schedOk ax sch hsch) (2 * w.n + 1)
  exact ⟨t, solver_timeBound ax hst w hw sch adv hsch hadv t ht⟩

theorem solver_instanceTime_le (ax : UDAxes) (hst : ax.dynamics = .static) (w : UInstance)
    (hw : InstanceOk w) : instanceTime ax solver w ≤ 2 * w.n + 1 := by
  classical
  have hex : ∃ T, TimeBound ax solver w T := ⟨_, solver_timeBound ax hst w hw⟩
  unfold instanceTime
  rw [dif_pos hex]
  exact Nat.find_min' hex (solver_timeBound ax hst w hw)

/-! ## Memory -/

/-- The recorded offsets from a function `Fin k → Option (Fin n)`. -/
noncomputable def ofFun {n k : ℕ} (f : Fin k → Option (Fin n)) : Seen n k :=
  ⟨Finset.univ.filter (fun d => ∃ j, f j = some d), by
    calc _ ≤ ((Finset.univ : Finset (Fin k)).image f).card := by
          apply Finset.card_le_card_of_injOn some
          · intro d hd
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hd
            obtain ⟨j, hj⟩ := hd
            simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
            exact ⟨j, hj⟩
          · intro a _ b _ h; exact Option.some_injective _ h
      _ ≤ k := by simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := f))⟩

theorem ofFun_surjective (n k : ℕ) : Function.Surjective (ofFun (n := n) (k := k)) := by
  rintro ⟨S, hS⟩
  refine ⟨fun j => if h : j.val < S.card then some (S.orderEmbOfFin rfl ⟨j.val, h⟩) else none,
    Subtype.ext ?_⟩
  ext d
  simp only [ofFun, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with h
    · rw [← Option.some_injective _ hj]; exact Finset.orderEmbOfFin_mem S rfl _
  · intro hd
    have : d ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hd
    obtain ⟨i, hi⟩ := this
    refine ⟨⟨i.val, lt_of_lt_of_le i.2 hS⟩, ?_⟩
    simp only [i.2, dif_pos]
    rw [← hi]

theorem card_seen_le (n k : ℕ) : Fintype.card (Seen n k) ≤ (n + 1) ^ k := by
  have := Fintype.card_le_of_surjective _ (ofFun_surjective n k)
  simpa [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using this

theorem card_phase : Fintype.card Phase = 3 := rfl

theorem card_state_le (n k : ℕ) : Fintype.card (SState n k) ≤ 3 * (n + 1) ^ (k + 1) := by
  simp only [SState, Fintype.card_prod, card_phase, Fintype.card_fin]
  have := card_seen_le n k
  calc 3 * ((n + 1) * Fintype.card (Seen n k)) ≤ 3 * ((n + 1) * (n + 1) ^ k) := by gcongr
    _ = 3 * (n + 1) ^ (k + 1) := by ring

/-- **The memory**: at most `3 k log₂ n + 3` bits, for `n ≥ 3` and `k ≥ 1`. -/
theorem solver_bits_le (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    Nat.clog 2 (solver.states n k) ≤ 3 * (k * Nat.log2 n) + 3 := by
  set L := Nat.log 2 n with hL
  have hL1 : 1 ≤ L := Nat.log_pos one_lt_two (by omega)
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hst : solver.states n k ≤ 2 ^ (2 + (L + 1) * (k + 1)) := by
    show Fintype.card (SState n k) ≤ _
    calc Fintype.card (SState n k) ≤ 3 * (n + 1) ^ (k + 1) := card_state_le n k
      _ ≤ 4 * (2 ^ (L + 1)) ^ (k + 1) := by
          gcongr
          · norm_num
          · omega
      _ = 2 ^ 2 * 2 ^ ((L + 1) * (k + 1)) := by rw [pow_mul]; norm_num
      _ = 2 ^ (2 + (L + 1) * (k + 1)) := (pow_add 2 2 _).symm
  have := Nat.clog_le_of_le_pow hst
  rw [Nat.log2_eq_log_two, ← hL]
  nlinarith

/-! ## The time lower bound -/

theorem val_intCast_le {n : ℕ} [NeZero n] (δ : ℤ) (h : 0 ≤ δ) : ((δ : ZMod n)).val ≤ δ.toNat := by
  have : (δ : ZMod n) = ((δ.toNat : ℕ) : ZMod n) := by
    rw [← Int.toNat_of_nonneg h]; simp
  rw [this, ZMod.val_natCast]; exact Nat.mod_le _ _

/-- The instance of the lower bound: three agents on the nodes `0, 1, 2` of a ring of `N + 3`
nodes. -/
abbrev lbInstance (N : ℕ) : UInstance := ⟨N + 3, 3, fun i => ((i.val : ℕ) : ZMod (N + 3))⟩

theorem lbInstance_ok (N : ℕ) : InstanceOk (lbInstance N) := by
  refine ⟨by simp [lbInstance], by simp [lbInstance], by simp [lbInstance], ?_⟩
  intro i j hij
  simp only [lbInstance, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
  exact Fin.ext hij

/-- **Ω(n) time**: whatever the algorithm and the goal, in a ring of `n = N + 3` nodes with
three agents starting on adjacent nodes, a time bound `T` forces `n ≤ 9 T + 9`: two agents
must end `⌊n/3⌋` apart, and an agent moves at most one edge per round. -/
theorem time_lower (ax : UDAxes) (alg : UAlgorithm) (N T : ℕ)
    (hT : TimeBound ax alg (lbInstance N) T) : N + 3 ≤ 9 * T + 9 := by
  have : NeZero (N + 3) := ⟨by omega⟩
  have hD := hT (syncSched 3) (noAdv alg (N + 3) 3) (syncSched_ok ax 3)
    (noAdv_ok ax alg (N + 3) 3) T (roundsBy_sync (by show 1 ≤ 3; norm_num) T)
  have hDep : Deployed ax.goal
      ((run alg ax.direction (lbInstance N) (syncSched 3) (noAdv alg (N + 3) 3) T).pos :
        Fin 3 → ZMod (N + 3)) := hD.1
  set pos : Fin 3 → ZMod (N + 3) :=
    (run alg ax.direction (lbInstance N) (syncSched 3) (noAdv alg (N + 3) 3) T).pos with hpos
  -- two agents, at distinct nodes of one uniform set
  obtain ⟨i, j, hij, U, hU, hi, hj, hne⟩ : ∃ i j : Fin 3, i ≠ j ∧ ∃ U, UniformSet (N + 3) 3 U ∧
      pos i ∈ U ∧ pos j ∈ U ∧ pos i ≠ pos j := by
    cases hg : ax.goal <;> rw [hg] at hDep
    · exact ⟨0, 1, by simp [Fin.ext_iff, lbInstance], _, hDep.2, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _),
        fun h => absurd (hDep.1 h) (by simp [Fin.ext_iff, lbInstance])⟩
    · obtain ⟨i₀, U, hU, hin, hinj⟩ := hDep
      have key : ∃ i j : Fin 3, i ≠ j ∧ i ≠ i₀ ∧ j ≠ i₀ := by
        fin_cases i₀
        · exact ⟨1, 2, by simp [Fin.ext_iff, lbInstance], by simp [Fin.ext_iff, lbInstance], by simp [Fin.ext_iff, lbInstance]⟩
        · exact ⟨0, 2, by simp [Fin.ext_iff, lbInstance], by simp [Fin.ext_iff, lbInstance], by simp [Fin.ext_iff, lbInstance]⟩
        · exact ⟨0, 1, by simp [Fin.ext_iff, lbInstance], by simp [Fin.ext_iff, lbInstance], by simp [Fin.ext_iff, lbInstance]⟩
      obtain ⟨i, j, hij, hi, hj⟩ := key
      exact ⟨i, j, hij, U, hU, hin i hi, hin j hj, fun h => hij (hinj i j hi hj h)⟩
  have hf1 := hU.far hi hj hne
  have hf2 := hU.far hj hi (Ne.symm hne)
  obtain ⟨zi, hzi, hpi⟩ := run_displacement alg ax.direction (lbInstance N) (syncSched 3)
    (noAdv alg (N + 3) 3) i T
  obtain ⟨zj, hzj, hpj⟩ := run_displacement alg ax.direction (lbInstance N) (syncSched 3)
    (noAdv alg (N + 3) 3) j T
  set δ : ℤ := (j.val : ℤ) - i.val + zj - zi with hδ
  have hdiff : pos j - pos i = (δ : ZMod (N + 3)) := by
    rw [hpos]
    erw [hpi, hpj]
    rw [hδ]; simp only [lbInstance, Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring
  have hdiff' : pos i - pos j = ((-δ : ℤ) : ZMod (N + 3)) := by
    rw [Int.cast_neg, ← hdiff]; ring
  rw [abs_le] at hzi hzj
  have hi3 := i.2
  have hj3 := j.2
  rcases le_or_gt 0 δ with h0 | h0
  · have := val_intCast_le (n := N + 3) δ h0
    rw [← hdiff] at this
    have : ((N + 3) / 3 : ℕ) ≤ δ.toNat := hf1.trans this
    omega
  · have := val_intCast_le (n := N + 3) (-δ) (by omega)
    rw [← hdiff'] at this
    have : ((N + 3) / 3 : ℕ) ≤ (-δ).toNat := hf2.trans this
    omega

end MobilityMatters.Survey.UniformDeploymentGraphs.Solver
