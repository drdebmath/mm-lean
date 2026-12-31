module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.BipartiteAlgo

@[expose] public section

/-!
# Collision-free exploration of bipartite graphs: the run until the handshake

Hub task 493 (split), lemma file of the family `collision-free-exploration`, for the row
`obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0` ([Das2025Collisionfree]
§2.3, Theorem 2.3, pp. 29-31). The algorithm `BipartiteAlgo.bipAlgo` and the placement contract
`PlaceOk` are in `Lemmas/BipartiteAlgo.lean`; this file shows that the mover reaches `u`, the
two agents meet no collision, and both sense presence in the same round on adjacent nodes, at
most `8 (n + 1) ^ 2` rounds after the later wake-up.

## How the run is analysed

* `sySolo`: the **solo run** of the mover, its own machine played against a waiter fixed on
  `y`; `sy_couple` shows it is the real run of the mover as long as the waiter has stayed on
  `y`.
* Far case (`d x ≥ 2`): `sy_probe`, `sy_walk_node`, `sy_arrive`, `sy_walk` follow the walk
  along the pebbled path (a probe of an unpebbled node costs two rounds, a node at most
  `2 n` rounds), until the mover senses the waiter on `u = path (d x - 1)`; near case
  (`d x = 1`): the mover is on `u` from the start. `sy_solo_facts`: the cycle starts by
  `wake_M + 2 n ^ 2`, and before it the solo mover is never on `y` and never next to `y` in
  two consecutive rounds followed by a round away (`SyIso`).
* `sy_block`, `sy_blocks`: the cycle of period `4 n + 2` (two rounds on `u`, `4 n` rounds on
  `m`, as long as nothing is sensed on `m`).
* `sy_wait`: the waiter stays on `y`, in `waitStep` with the presence bits of its last two
  views, until the round `τ = s + 2`, `s` the first cycle start at or after its wake-up.
* `sy_main`: in round `τ` the waiter leaves by port `0`; it visits `nbr y j` in the rounds
  `τ + 1 + 2 j` (back on `y` in between) while the mover waits on `m`, until the first `j`
  whose node is adjacent to `m` (one exists: `u`); then both sense presence in the same round,
  on adjacent nodes, and play the first dart letter. No collision: the mover is always at
  distance `≥ 1` from `y` and on `m` (distance `2`) during the out phase; the waiter is on `y`
  or a neighbour of `y` (distance `1`). Bound: `t ≤ lastWake + 2 n ^ 2 + 6 n + 3`.

| Source | Lean declaration | Status |
| --- | --- | --- |
| Das2025Collisionfree, Thm 2.3, phases 1-2 (mover walks to `u`, handshake), pp. 29-31 | `sync_phase` | PROVED (CONDITIONAL: the placement contract `PlaceOk`, proved to be met in `BipartiteAlgo.placement_exists`, task 503) |
| Same, the mover's walk and cycle | `sy_walk`, `sy_solo_facts`, `sy_block` | PROVED |
| Same, the waiter's trigger and visits | `sy_wait`, `sy_main` | PROVED |

The bound `8 (n + 1) ^ 2` is the brief's; the proof gives `2 n ^ 2 + 6 n + 3` after the later
wake-up (path walk `2 n` per path node, one cycle `4 n + 2`, the visits `2 deg y + 1`).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.BipartiteAlgo

open MobilityMatters.Assemble.CollisionFree

/-- The context of the run analysis: the instance, the mover `a`, the waiter `b`, and the
placement contract. -/
structure SyCtx where
  w : CFInstance
  hw : WellFormed ax w
  a : Fin w.k
  b : Fin w.k
  hab : a ≠ b
  d : Fin w.g.n → ℕ
  path : ℕ → Fin w.g.n
  hpl : PlaceOk w.g (pebbles bipAlgo w) (w.start a) (w.start b) d path

/-- Every agent index `i : Fin C.w.k` is one of the two agents of the context: `C.w.k = 2` by `C.hw`, so `i = C.a ∨ i = C.b`. -/
theorem sy_two (C : SyCtx) (i : Fin C.w.k) : i = C.a ∨ i = C.b := by
  have hk : C.w.k = 2 := C.hw.2.2.2.1.1
  by_cases hi : i = C.a
  · exact Or.inl hi
  · right
    apply Fin.ext
    have ha := C.a.isLt
    have hb := C.b.isLt
    have hii := i.isLt
    have hia : i.val ≠ C.a.val := fun h => hi (Fin.ext h)
    have habv : C.a.val ≠ C.b.val := fun h => C.hab (Fin.ext h)
    omega

/-- Two nodes are adjacent: a port of the first leads to the second. -/
def SyAdj (g : CFGraph) (v z : Fin g.n) : Prop := ∃ p, p < g.deg v ∧ g.nbr v p = z

/-- Adjacency is symmetric: if `hg : g.PortsOk` and `h : SyAdj g v z`, witnessed by a port `p < g.deg v` with `g.nbr v p = z`, then `SyAdj g z v`, witnessed by the back port `g.back v p`. -/
theorem sy_adj_symm (g : CFGraph) (hg : g.PortsOk) {v z : Fin g.n} (h : SyAdj g v z) :
    SyAdj g z v := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨g.back v p, (hg.1 v p hp).1, (hg.1 v p hp).2.1⟩

/-- The decidable presence form of adjacency: the boolean `decide (∃ p : Fin (g.deg v), decide (g.nbr v p = z) = true)` is `true` if and only if `SyAdj g v z`. -/
theorem sy_pres (g : CFGraph) (v z : Fin g.n) :
    decide (∃ p : Fin (g.deg v), decide (g.nbr v p = z) = true) = true ↔ SyAdj g v z := by
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, p.2, by simpa using hp⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨⟨p, hp⟩, by simpa using h⟩

/-- Under `hg : g.PortsOk`, `g.nbr v` is injective on `Fin (g.deg v)`, so `g.deg v ≤ g.n`. -/
theorem sy_deg_le (g : CFGraph) (hg : g.PortsOk) (v : Fin g.n) : g.deg v ≤ g.n := by
  have h := Fintype.card_le_of_injective (fun p : Fin (g.deg v) => g.nbr v p) (by
    intro p q h
    exact Fin.ext (hg.2.2 v p q p.2 q.2 h))
  simpa using h

/-- In the context `C`, a node `v` is adjacent to the waiter start `C.w.start C.b` if and only if `C.d v = 1`, by the placement contract `C.hpl` (`d_step`, `d_one` and `d_zero`). -/
theorem sy_adj_y (C : SyCtx) (v : Fin C.w.g.n) :
    SyAdj C.w.g v (C.w.start C.b) ↔ C.d v = 1 := by
  constructor
  · rintro ⟨p, hp, h⟩
    have h1 := C.hpl.d_step v p hp
    rw [h] at h1
    have h0 : C.d (C.w.start C.b) = 0 := (C.hpl.d_zero _).2 rfl
    omega
  · intro h
    exact C.hpl.d_one v h

/-- The symmetric form of `sy_adj_y`: the waiter start `C.w.start C.b` is adjacent to `v` if and only if `C.d v = 1`. -/
theorem sy_y_adj (C : SyCtx) (v : Fin C.w.g.n) :
    SyAdj C.w.g (C.w.start C.b) v ↔ C.d v = 1 := by
  rw [← sy_adj_y C v]
  exact ⟨sy_adj_symm _ C.hw.1, sy_adj_symm _ C.hw.1⟩

/-- If `1 ≤ C.d v` then `v ≠ C.w.start C.b`: the placement contract gives `C.d (C.w.start C.b) = 0`. -/
theorem sy_ne_y (C : SyCtx) (v : Fin C.w.g.n) (h : 1 ≤ C.d v) : v ≠ C.w.start C.b := by
  intro hv
  have := (C.hpl.d_zero v).2 hv
  omega

/-! ### The real run, one round at a time -/

/-- The memory of the machine of agent `i` at the start of round `r`. -/
noncomputable def syMem (w : CFInstance) (r : ℕ) (i : Fin w.k) : Mem :=
  (machine (word w.g.n) w.g.n (run ax bipAlgo w r i).hist).1

/-- The view of agent `i` in round `r` of the real run. -/
noncomputable def syView (w : CFInstance) (r : ℕ) (i : Fin w.k) : View :=
  viewAt ax bipAlgo w (pos ax bipAlgo w r) i (run ax bipAlgo w r i).entry

/-- One step of the real run: if `hwk : w.wake i ≤ r` (agent `i` is awake in round `r`) and the run state at round `r` is not stopped, then the run state at round `r + 1` is `applyAct` at the current position and entry, on the history with `syView w r i` appended, with the action given by the second component of `tr (word w.g.n) w.g.n (syMem w r i) (syView w r i)`. -/
theorem sy_real_act (w : CFInstance) (r : ℕ) (i : Fin w.k) (hwk : w.wake i ≤ r)
    (hs : (run ax bipAlgo w r i).stopped = false) :
    run ax bipAlgo w (r + 1) i =
      applyAct w.g (run ax bipAlgo w r i).pos (run ax bipAlgo w r i).entry
        ((run ax bipAlgo w r i).hist ++ [syView w r i])
        (tr (word w.g.n) w.g.n (syMem w r i) (syView w r i)).2 := by
  rw [run_succ_of_awake ax bipAlgo w r i hwk hs]
  congr 1
  show (machine (word w.g.n) w.g.n _).2 = _
  rw [machine_snoc]
  rfl

/-- `applyAct` leaves the history field unchanged: for any graph `g`, position `v`, entry `e`, history `h` and action `act`, `(applyAct g v e h act).hist = h`. -/
theorem sy_applyAct_hist (g : CFGraph) (v : Fin g.n) (e : Option ℕ) (h : List View)
    (act : CFAction) : (applyAct g v e h act).hist = h := by
  cases act <;> rfl

/-- If `hwk : w.wake i ≤ r` and the run state at round `r` is not stopped, the memory at the start of round `r + 1` is the first component of `tr (word w.g.n) w.g.n (syMem w r i) (syView w r i)`. -/
theorem sy_real_mem (w : CFInstance) (r : ℕ) (i : Fin w.k) (hwk : w.wake i ≤ r)
    (hs : (run ax bipAlgo w r i).stopped = false) :
    syMem w (r + 1) i = (tr (word w.g.n) w.g.n (syMem w r i) (syView w r i)).1 := by
  unfold syMem
  rw [sy_real_act w r i hwk hs, sy_applyAct_hist, machine_snoc]

/-- If `hwk : w.wake i ≤ r`, the run state at round `r` is not stopped, and the transition on `syMem w r i` and `syView w r i` is `(m', .stay)`, then in round `r + 1` the position and entry are unchanged, the state is not stopped, and the memory is `m'`. -/
theorem sy_real_stay (w : CFInstance) (r : ℕ) (i : Fin w.k) (hwk : w.wake i ≤ r)
    (hs : (run ax bipAlgo w r i).stopped = false) {m' : Mem}
    (h : tr (word w.g.n) w.g.n (syMem w r i) (syView w r i) = (m', .stay)) :
    pos ax bipAlgo w (r + 1) i = pos ax bipAlgo w r i ∧
      (run ax bipAlgo w (r + 1) i).stopped = false ∧
      (run ax bipAlgo w (r + 1) i).entry = (run ax bipAlgo w r i).entry ∧
      syMem w (r + 1) i = m' := by
  have hm := sy_real_mem w r i hwk hs
  have hr := sy_real_act w r i hwk hs
  rw [h] at hr hm
  refine ⟨?_, ?_, ?_, hm⟩
  · unfold pos; rw [hr]; rfl
  · rw [hr]; rfl
  · rw [hr]; rfl

/-- If `hwk : w.wake i ≤ r`, the run state at round `r` is not stopped, the transition on `syMem w r i` and `syView w r i` is `(m', .move p)`, and `hp : p < w.g.deg (pos ax bipAlgo w r i)`, then in round `r + 1` the position is `w.g.nbr (pos ax bipAlgo w r i) p`, the entry is `some (w.g.back (pos ax bipAlgo w r i) p)`, the state is not stopped, and the memory is `m'`. -/
theorem sy_real_move (w : CFInstance) (r : ℕ) (i : Fin w.k) (hwk : w.wake i ≤ r)
    (hs : (run ax bipAlgo w r i).stopped = false) {m' : Mem} {p : ℕ}
    (h : tr (word w.g.n) w.g.n (syMem w r i) (syView w r i) = (m', .move p))
    (hp : p < w.g.deg (pos ax bipAlgo w r i)) :
    pos ax bipAlgo w (r + 1) i = w.g.nbr (pos ax bipAlgo w r i) p ∧
      (run ax bipAlgo w (r + 1) i).stopped = false ∧
      (run ax bipAlgo w (r + 1) i).entry = some (w.g.back (pos ax bipAlgo w r i) p) ∧
      syMem w (r + 1) i = m' := by
  have hm := sy_real_mem w r i hwk hs
  have hr := sy_real_act w r i hwk hs
  rw [h] at hr hm
  have hp' : p < w.g.deg (run ax bipAlgo w r i).pos := hp
  refine ⟨?_, ?_, ?_, hm⟩
  · unfold pos; rw [hr]; simp only [applyAct, CFGraph.after, hp', ↓reduceIte]
  · rw [hr]; rfl
  · rw [hr]; simp only [applyAct, hp', ↓reduceIte]; rfl

theorem sy_view_peb (w : CFInstance) (r : ℕ) (i : Fin w.k) :
    (syView w r i).pebble = pebbles bipAlgo w (pos ax bipAlgo w r i) := rfl

theorem sy_view_entry (w : CFInstance) (r : ℕ) (i : Fin w.k) :
    (syView w r i).entry = (run ax bipAlgo w r i).entry := rfl

theorem sy_occ (C : SyCtx) (r : ℕ) (i j : Fin C.w.k) (hij : i ≠ j) :
    occOf (pos ax bipAlgo C.w r) i = fun u => decide (u = pos ax bipAlgo C.w r j) := by
  funext u
  unfold occOf
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨l, hl, hlu⟩
    rw [← hlu]
    rcases sy_two C l with h | h <;> rcases sy_two C i with h' | h' <;>
      rcases sy_two C j with h'' | h'' <;> simp_all
  · intro hu
    exact ⟨j, hij.symm, hu.symm⟩

theorem sy_view_pres (C : SyCtx) (r : ℕ) (i j : Fin C.w.k) (hij : i ≠ j) :
    (syView C.w r i).presence = true ↔
      SyAdj C.w.g (pos ax bipAlgo C.w r i) (pos ax bipAlgo C.w r j) := by
  show decide (∃ p : Fin (C.w.g.deg (pos ax bipAlgo C.w r i)),
    occOf (pos ax bipAlgo C.w r) i (C.w.g.nbr (pos ax bipAlgo C.w r i) p) = true) = true ↔ _
  rw [sy_occ C r i j hij]
  exact sy_pres _ _ _

/-! ### The solo run of the mover against a waiter fixed on its start node -/

/-- A state of the solo run: node, memory, stopped, entry port. -/
structure SySt (n : ℕ) where
  pos : Fin n
  mem : Mem
  stopped : Bool
  entry : Option ℕ

/-- The view of the mover in the solo run: the waiter sits on `y`. -/
noncomputable def sySview (C : SyCtx) (s : SySt C.w.g.n) : View :=
  viewCore .anonymous .presence C.w.g (pebbles bipAlgo C.w) s.pos
    (fun u => decide (u = C.w.start C.b)) s.entry

/-- One round of the solo run. -/
noncomputable def syStep (C : SyCtx) (s : SySt C.w.g.n) : SySt C.w.g.n :=
  if s.stopped then s else
    ⟨(applyAct C.w.g s.pos s.entry []
        (tr (word C.w.g.n) C.w.g.n s.mem (sySview C s)).2).pos,
      (tr (word C.w.g.n) C.w.g.n s.mem (sySview C s)).1,
      (applyAct C.w.g s.pos s.entry []
        (tr (word C.w.g.n) C.w.g.n s.mem (sySview C s)).2).stopped,
      (applyAct C.w.g s.pos s.entry []
        (tr (word C.w.g.n) C.w.g.n s.mem (sySview C s)).2).entry⟩

/-- The solo run of the mover. -/
noncomputable def sySolo (C : SyCtx) : ℕ → SySt C.w.g.n
  | 0 => ⟨C.w.start C.a, .init, false, none⟩
  | r + 1 => if r < C.w.wake C.a then sySolo C r else syStep C (sySolo C r)

theorem sy_sview_pres (C : SyCtx) (s : SySt C.w.g.n) :
    (sySview C s).presence = decide (C.d s.pos = 1) := by
  show decide (∃ p : Fin (C.w.g.deg s.pos), decide (C.w.g.nbr s.pos p = C.w.start C.b) = true) = _
  apply Bool.eq_iff_iff.mpr
  rw [sy_pres, decide_eq_true_iff]
  exact sy_adj_y C _

theorem sy_sview_peb (C : SyCtx) (s : SySt C.w.g.n) :
    (sySview C s).pebble = pebbles bipAlgo C.w s.pos := rfl

theorem sy_sview_entry (C : SyCtx) (s : SySt C.w.g.n) :
    (sySview C s).entry = s.entry := rfl

theorem sy_solo_asleep (C : SyCtx) : ∀ r, r ≤ C.w.wake C.a →
    sySolo C r = ⟨C.w.start C.a, .init, false, none⟩ := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    have h1 : r < C.w.wake C.a := by omega
    simp only [sySolo, h1, ↓reduceIte]
    exact ih (by omega)

theorem sy_solo_succ (C : SyCtx) (r : ℕ) (hwk : C.w.wake C.a ≤ r) :
    sySolo C (r + 1) = syStep C (sySolo C r) := by
  have h1 : ¬ r < C.w.wake C.a := by omega
  simp only [sySolo, h1, ↓reduceIte]

theorem sy_solo_stay (C : SyCtx) (r : ℕ) (hwk : C.w.wake C.a ≤ r)
    (hs : (sySolo C r).stopped = false) {m' : Mem}
    (h : tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r)) = (m', .stay)) :
    sySolo C (r + 1) = ⟨(sySolo C r).pos, m', false, (sySolo C r).entry⟩ := by
  rw [sy_solo_succ C r hwk]
  unfold syStep
  rw [hs, h]
  rfl

theorem sy_solo_move (C : SyCtx) (r : ℕ) (hwk : C.w.wake C.a ≤ r)
    (hs : (sySolo C r).stopped = false) {m' : Mem} {p : ℕ}
    (h : tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r)) = (m', .move p))
    (hp : p < C.w.g.deg (sySolo C r).pos) :
    sySolo C (r + 1) = ⟨C.w.g.nbr (sySolo C r).pos p, m', false,
      some (C.w.g.back (sySolo C r).pos p)⟩ := by
  rw [sy_solo_succ C r hwk]
  unfold syStep
  rw [hs, h]
  simp only [applyAct, CFGraph.after, hp, ↓reduceIte, Bool.false_eq_true]

/-- **Coupling**: while the waiter sits on `y`, the mover's real run is the solo run. -/
theorem sy_couple (C : SyCtx) : ∀ r,
    (∀ r', r' < r → pos ax bipAlgo C.w r' C.b = C.w.start C.b) →
    pos ax bipAlgo C.w r C.a = (sySolo C r).pos ∧
      (run ax bipAlgo C.w r C.a).stopped = (sySolo C r).stopped ∧
      (run ax bipAlgo C.w r C.a).entry = (sySolo C r).entry ∧
      syMem C.w r C.a = (sySolo C r).mem := by
  intro r
  induction r with
  | zero => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ r ih =>
    intro hW
    obtain ⟨hp, hs, he, hm⟩ := ih (fun r' h => hW r' (by omega))
    by_cases hr : r < C.w.wake C.a
    · have h1 := run_succ_of_asleep ax bipAlgo C.w r C.a hr
      have h2 : sySolo C (r + 1) = sySolo C r := by simp only [sySolo, hr, ↓reduceIte]
      rw [h2]
      unfold pos syMem
      rw [h1]
      exact ⟨hp, hs, he, hm⟩
    · have hwk : C.w.wake C.a ≤ r := by omega
      cases hst : (run ax bipAlgo C.w r C.a).stopped with
      | true =>
        have h1 := run_succ_of_stopped ax bipAlgo C.w r C.a hst
        have hs' : (sySolo C r).stopped = true := by rw [← hs, hst]
        have h2 : sySolo C (r + 1) = sySolo C r := by
          rw [sy_solo_succ C r hwk]; unfold syStep; simp only [hs', ↓reduceIte]
        rw [h2]
        unfold pos syMem
        rw [h1]
        exact ⟨hp, hs, he, hm⟩
      | false =>
        have hs' : (sySolo C r).stopped = false := by rw [← hs, hst]
        have hv : syView C.w r C.a = sySview C (sySolo C r) := by
          unfold syView viewAt sySview
          rw [sy_occ C r C.a C.b C.hab, hW r (by omega)]
          rw [hp, he]
          rfl
        have hr1 := sy_real_act C.w r C.a hwk hst
        have hm1 := sy_real_mem C.w r C.a hwk hst
        rw [hv, hm] at hr1 hm1
        rw [sy_solo_succ C r hwk]
        unfold syStep
        rw [hs']
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, hm1⟩
        · unfold pos; rw [hr1]
          rw [← hp, ← he]
          cases (tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r))).2 <;> rfl
        · rw [hr1]
          cases (tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r))).2 <;> rfl
        · rw [hr1]
          rw [← hp, ← he]
          cases (tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r))).2 <;> rfl


/-! ### The cycle on `u` and `m` -/

/-- The mover on `u`, about to stay one round and then leave for `m` by the port `q`. -/
def SyBlock (C : SyCtx) (r : ℕ) (u : Fin C.w.g.n) (q : ℕ) : Prop :=
  C.w.wake C.a ≤ r ∧ (sySolo C r).stopped = false ∧ (sySolo C r).pos = u ∧
    tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r)) = (.uStay q, .stay)

theorem sy_block (C : SyCtx) (r : ℕ) (u m : Fin C.w.g.n) (q : ℕ) (hm : C.d m = 2)
    (hq : q < C.w.g.deg u) (hqm : C.w.g.nbr u q = m) (hb : SyBlock C r u q) :
    (∀ c, c < 4 * C.w.g.n + 2 → (sySolo C (r + c)).pos = if c < 2 then u else m) ∧
      (sySolo C (r + 2)).mem = .mWait 0 ∧ (sySolo C (r + 2)).stopped = false ∧
      SyBlock C (r + (4 * C.w.g.n + 2)) u q := by
  obtain ⟨hwk, hs, hp, ht⟩ := hb
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  have hpo := C.hw.1.1 u q hq
  rw [hqm] at hpo
  have h1 := sy_solo_stay C r hwk hs ht
  have ht1 : tr (word C.w.g.n) C.w.g.n (sySolo C (r + 1)).mem
      (sySview C (sySolo C (r + 1))) = (.mWait 0, .move q) := by rw [h1]; rfl
  have h2 := sy_solo_move C (r + 1) (by omega) (by rw [h1]) ht1 (by rw [h1, hp]; exact hq)
  rw [h1] at h2
  simp only [hp, hqm] at h2
  have hpm : ∀ c : ℕ, (sySview C ⟨m, .mWait c, false, some (C.w.g.back u q)⟩).presence = false := by
    intro c
    rw [sy_sview_pres]
    simp [hm]
  have hloop : ∀ c, c < 4 * C.w.g.n →
      sySolo C (r + 2 + c) = ⟨m, .mWait c, false, some (C.w.g.back u q)⟩ := by
    intro c
    induction c with
    | zero => intro _; exact h2
    | succ c ih =>
      intro hc
      have hc' := ih (by omega)
      have ht2 : tr (word C.w.g.n) C.w.g.n (sySolo C (r + 2 + c)).mem
          (sySview C (sySolo C (r + 2 + c))) = (.mWait (c + 1), .stay) := by
        rw [hc']
        simp only [tr, hpm, Bool.false_eq_true, ↓reduceIte, show c + 1 < 4 * C.w.g.n by omega]
      have h3 := sy_solo_stay C (r + 2 + c) (by omega) (by rw [hc']) ht2
      rw [← Nat.add_assoc, h3, hc']
  have hlast := hloop (4 * C.w.g.n - 1) (by omega)
  have ht3 : tr (word C.w.g.n) C.w.g.n (sySolo C (r + 2 + (4 * C.w.g.n - 1))).mem
      (sySview C (sySolo C (r + 2 + (4 * C.w.g.n - 1)))) =
      (.uBack, .move (C.w.g.back u q)) := by
    rw [hlast]
    simp only [tr, hpm, Bool.false_eq_true, ↓reduceIte,
      show ¬ (4 * C.w.g.n - 1 + 1 < 4 * C.w.g.n) by omega]
    rfl
  have h4 := sy_solo_move C _ (by omega) (by rw [hlast]) ht3 (by rw [hlast]; exact hpo.1)
  rw [hlast] at h4
  simp only [hpo.2.1, hpo.2.2] at h4
  have he : r + 2 + (4 * C.w.g.n - 1) + 1 = r + (4 * C.w.g.n + 2) := by omega
  rw [he] at h4
  refine ⟨?_, by rw [h2], by rw [h2], by omega, by rw [h4], by rw [h4], by rw [h4]; rfl⟩
  intro c hc
  rcases Nat.lt_or_ge c 2 with h | h
  · simp only [h, ↓reduceIte]
    rcases Nat.lt_or_ge c 1 with h' | h'
    · rw [show c = 0 by omega]; exact hp
    · rw [show c = 1 by omega, h1]; exact hp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ c < 2 by omega)), show r + c = r + 2 + (c - 2) by omega, hloop (c - 2) (by omega)]

theorem sy_blocks (C : SyCtx) (r : ℕ) (u m : Fin C.w.g.n) (q : ℕ) (hm : C.d m = 2)
    (hq : q < C.w.g.deg u) (hqm : C.w.g.nbr u q = m) (hb : SyBlock C r u q) :
    ∀ k, SyBlock C (r + k * (4 * C.w.g.n + 2)) u q := by
  intro k
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    have := (sy_block C _ u m q hm hq hqm ih).2.2.2
    rwa [Nat.succ_mul, ← Nat.add_assoc]

/-! ### The walk of the mover along the pebbled path -/

/-- The port the mover entered a path node by. -/
def SyPred (C : SyCtx) (i : ℕ) (pred : Option ℕ) : Prop :=
  (i = 0 ∧ pred = none) ∨ ∃ e, pred = some e ∧ e < C.w.g.deg (C.path i) ∧ 1 ≤ i ∧
    C.w.g.nbr (C.path i) e = C.path (i - 1)

/-- Between rounds `r` and `r'` the solo mover stays off `y`, and never senses the waiter in
two consecutive rounds. -/
def SyIso (C : SyCtx) (r r' : ℕ) : Prop :=
  ∀ r'', r ≤ r'' → r'' < r' → 1 ≤ C.d (sySolo C r'').pos ∧
    (C.d (sySolo C r'').pos = 1 → C.d (sySolo C (r'' + 1)).pos ≠ 1)

theorem sy_iso_trans (C : SyCtx) {r r' r'' : ℕ} (h1 : SyIso C r r') (h2 : SyIso C r' r'') :
    SyIso C r r'' := by
  intro t ht1 ht2
  rcases Nat.lt_or_ge t r' with h | h
  · exact h1 t ht1 h
  · exact h2 t h ht2

theorem sy_path_d (C : SyCtx) (hD : 2 ≤ C.d (C.w.start C.a)) (i : ℕ)
    (hi : i < C.d (C.w.start C.a)) : C.d (C.path i) + i = C.d (C.w.start C.a) :=
  (C.hpl.far hD).2.1 i hi

theorem sy_path_peb (C : SyCtx) (hD : 2 ≤ C.d (C.w.start C.a)) (v : Fin C.w.g.n) :
    pebbles bipAlgo C.w v ≠ 0 ↔ ∃ i, i < C.d (C.w.start C.a) ∧ C.path i = v :=
  (C.hpl.far hD).2.2.2 v

/-- One probe from a path node: either the probed node is the next path node (arrival one
round later), or the mover is back two rounds later, the next probe port advanced. -/
theorem sy_probe (C : SyCtx) (hD : 2 ≤ C.d (C.w.start C.a)) (i : ℕ) (pred : Option ℕ)
    (q p r : ℕ) (hi : i + 2 ≤ C.d (C.w.start C.a)) (hpr : SyPred C i pred)
    (hq : q < C.w.g.deg (C.path i)) (hqn : C.w.g.nbr (C.path i) q = C.path (i + 1))
    (hpq : p ≤ q) (hwk : C.w.wake C.a ≤ r) (hs : (sySolo C r).stopped = false)
    (hp : (sySolo C r).pos = C.path i)
    (ht : tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r)) =
      nodeStep pred p) :
    (SyIso C r (r + 1) ∧ (sySolo C (r + 1)).stopped = false ∧
      (sySolo C (r + 1)).pos = C.path (i + 1) ∧ (sySolo C (r + 1)).mem = .probe pred q ∧
      (sySolo C (r + 1)).entry = some (C.w.g.back (C.path i) q)) ∨
    ∃ p', p < p' ∧ p' ≤ q ∧ SyIso C r (r + 2) ∧ (sySolo C (r + 2)).stopped = false ∧
      (sySolo C (r + 2)).pos = C.path i ∧
      tr (word C.w.g.n) C.w.g.n (sySolo C (r + 2)).mem (sySview C (sySolo C (r + 2))) =
        nodeStep pred p' := by
  have hg := C.hw.1
  set D := C.d (C.w.start C.a) with hDdef
  have hdi := sy_path_d C hD i (by omega)
  have hdi1 := sy_path_d C hD (i + 1) (by omega)
  have hpred0 : pred ≠ some (nextPort pred p) := by
    unfold nextPort
    split_ifs with h
    · rw [h]; simp
    · exact h
  have hq0 : nextPort pred p ≤ q := by
    unfold nextPort
    split_ifs with h
    · rcases hpr with ⟨_, h0⟩ | ⟨e, he, _, hi1, hen⟩
      · rw [h0] at h; exact absurd h (by simp)
      · rw [he] at h
        have hep : e = p := Option.some.inj h
        have hpq' : p ≠ q := by
          intro hpq'
          rw [hep, hpq', hqn] at hen
          have hdm := sy_path_d C hD (i - 1) (by omega)
          rw [← hen] at hdm
          omega
        omega
    · exact hpq
  set q0 := nextPort pred p with hq0def
  have hnode : nodeStep pred p = (.probe pred q0, .move q0) := rfl
  have hq0d : q0 < C.w.g.deg (sySolo C r).pos := by rw [hp]; omega
  have h1 := sy_solo_move C r hwk hs (ht.trans hnode) hq0d
  rw [hp] at h1
  have hdi' : 1 ≤ C.d (sySolo C r).pos ∧
      (C.d (sySolo C r).pos = 1 → C.d (sySolo C (r + 1)).pos ≠ 1) := by
    rw [hp]; constructor
    · omega
    · intro h; omega
  by_cases hqq : q0 = q
  · left
    rw [hqq, hqn] at h1
    refine ⟨?_, by rw [h1], by rw [h1], by rw [h1], by rw [h1]⟩
    intro t ht1 ht2
    rw [show t = r by omega]
    exact hdi'
  · right
    have hlt : q0 < q := by omega
    set v' := C.w.g.nbr (C.path i) q0 with hv'
    have hpo := hg.1 (C.path i) q0 (by omega)
    have hstep := C.hpl.d_step (C.path i) q0 (by omega)
    have hpeb : pebbles bipAlgo C.w v' = 0 := by
      by_contra hne
      obtain ⟨j, hj, hjv⟩ := (sy_path_peb C hD v').1 hne
      have hdj := sy_path_d C hD j hj
      rw [hjv] at hdj
      rw [← hv'] at hstep
      rcases hstep with h | h
      · -- j = i + 1
        have hji : j = i + 1 := by omega
        rw [hji, ← hqn] at hjv
        exact hqq (hg.2.2 _ _ _ (by omega) hq hjv.symm)
      · have hji : j + 1 = i := by omega
        rcases hpr with ⟨h0, _⟩ | ⟨e, he, heb, _, hen⟩
        · omega
        · rw [show i - 1 = j by omega, hjv] at hen
          have := hg.2.2 _ _ _ heb (by omega) hen
          exact hpred0 (by rw [he, this])
    have ht1 : tr (word C.w.g.n) C.w.g.n (sySolo C (r + 1)).mem
        (sySview C (sySolo C (r + 1))) = (.node pred (q0 + 1), .move (C.w.g.back (C.path i) q0)) := by
      rw [h1]
      simp only [tr, sy_sview_peb, hpeb, ne_eq, not_true_eq_false, ↓reduceIte, sy_sview_entry,
        Option.getD_some]
    have h2 := sy_solo_move C (r + 1) (by omega) (by rw [h1]) ht1 (by rw [h1]; exact hpo.1)
    rw [h1] at h2
    have e2 : C.w.g.nbr v' (C.w.g.back (C.path i) q0) = C.path i := hpo.2.1
    rw [e2] at h2
    have hd' : 1 ≤ C.d v' := by rw [hv']; rcases hstep with h | h <;> omega
    have hpq0 : p ≤ q0 := by rw [hq0def]; unfold nextPort; split_ifs <;> omega
    refine ⟨q0 + 1, by omega, by omega, ?_, by rw [h2],
      by rw [h2], by rw [h2]; rfl⟩
    intro t ht1 ht2
    rcases Nat.lt_or_ge t (r + 1) with h | h
    · rw [show t = r by omega]; exact hdi'
    · rw [show t = r + 1 by omega, h1, h2]
      refine ⟨hd', fun _ => ?_⟩
      show C.d (C.path i) ≠ 1
      omega


/-- The probes from one path node end with the arrival on the next path node. -/
theorem sy_walk_node (C : SyCtx) (hD : 2 ≤ C.d (C.w.start C.a)) (i : ℕ) (pred : Option ℕ)
    (q : ℕ) (hi : i + 2 ≤ C.d (C.w.start C.a)) (hpr : SyPred C i pred)
    (hq : q < C.w.g.deg (C.path i)) (hqn : C.w.g.nbr (C.path i) q = C.path (i + 1)) :
    ∀ g p r, q - p ≤ g → p ≤ q → C.w.wake C.a ≤ r → (sySolo C r).stopped = false →
      (sySolo C r).pos = C.path i →
      tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r)) = nodeStep pred p →
      ∃ r', r < r' ∧ r' ≤ r + 2 * (q - p) + 1 ∧ SyIso C r r' ∧
        (sySolo C r').stopped = false ∧ (sySolo C r').pos = C.path (i + 1) ∧
        (sySolo C r').mem = .probe pred q ∧
        (sySolo C r').entry = some (C.w.g.back (C.path i) q) := by
  intro g
  induction g with
  | zero =>
    intro p r hg hpq hwk hs hp ht
    rcases sy_probe C hD i pred q p r hi hpr hq hqn hpq hwk hs hp ht with
      ⟨h1, h2, h3, h4, h5⟩ | ⟨p', hp1, hp2, _⟩
    · exact ⟨r + 1, by omega, by omega, h1, h2, h3, h4, h5⟩
    · omega
  | succ g ih =>
    intro p r hg hpq hwk hs hp ht
    rcases sy_probe C hD i pred q p r hi hpr hq hqn hpq hwk hs hp ht with
      ⟨h1, h2, h3, h4, h5⟩ | ⟨p', hp1, hp2, hiso, hs', hp', ht'⟩
    · exact ⟨r + 1, by omega, by omega, h1, h2, h3, h4, h5⟩
    · obtain ⟨r', hr1, hr2, hiso', rest⟩ :=
        ih p' (r + 2) (by omega) hp2 (by omega) hs' hp' ht'
      exact ⟨r', by omega, by omega, sy_iso_trans C hiso hiso', rest⟩

/-- The arrival on a path node: on `u` the mover senses the waiter and starts its cycle;
on an earlier node it probes on. -/
theorem sy_arrive (C : SyCtx) (hD : 2 ≤ C.d (C.w.start C.a)) (i : ℕ) (pred : Option ℕ)
    (q r : ℕ) (hi : i + 2 ≤ C.d (C.w.start C.a))
    (_hq : q < C.w.g.deg (C.path i)) (_hqn : C.w.g.nbr (C.path i) q = C.path (i + 1))
    (hp : (sySolo C r).pos = C.path (i + 1)) (hm : (sySolo C r).mem = .probe pred q)
    (he : (sySolo C r).entry = some (C.w.g.back (C.path i) q)) :
    (i + 2 = C.d (C.w.start C.a) →
      tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r)) =
        (.uStay (C.w.g.back (C.path i) q), .stay)) ∧
    (i + 2 < C.d (C.w.start C.a) →
      tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r)) =
        nodeStep (some (C.w.g.back (C.path i) q)) 0) := by
  have hpeb : (sySview C (sySolo C r)).pebble ≠ 0 := by
    rw [sy_sview_peb, hp]
    exact (sy_path_peb C hD _).2 ⟨i + 1, by omega, rfl⟩
  have hdi1 := sy_path_d C hD (i + 1) (by omega)
  have hpres := sy_sview_pres C (sySolo C r)
  rw [hp] at hpres
  constructor
  · intro h
    have hp1 : (sySview C (sySolo C r)).presence = true := by
      rw [hpres]; simp; omega
    rw [hm]
    simp only [tr, hpeb, hp1, ne_eq, not_false_eq_true, ↓reduceIte, sy_sview_entry, he,
      Option.getD_some]
  · intro h
    have hp1 : (sySview C (sySolo C r)).presence = false := by
      rw [hpres]; simp; omega
    rw [hm]
    simp only [tr, hpeb, hp1, ne_eq, not_false_eq_true, ↓reduceIte, sy_sview_entry, he,
      Bool.false_eq_true]

/-- **The walk**: from a path node the mover reaches `u` and starts its cycle, within
`2 n` rounds per remaining path node, sensing the waiter in no two consecutive rounds. -/
theorem sy_walk (C : SyCtx) (hD : 2 ≤ C.d (C.w.start C.a)) :
    ∀ g i pred p r, C.d (C.w.start C.a) - 2 - i ≤ g → i + 2 ≤ C.d (C.w.start C.a) →
      SyPred C i pred →
      (∃ q, q < C.w.g.deg (C.path i) ∧ C.w.g.nbr (C.path i) q = C.path (i + 1) ∧ p ≤ q) →
      C.w.wake C.a ≤ r → (sySolo C r).stopped = false → (sySolo C r).pos = C.path i →
      tr (word C.w.g.n) C.w.g.n (sySolo C r).mem (sySview C (sySolo C r)) = nodeStep pred p →
      ∃ s0 qq, r ≤ s0 ∧ s0 + 2 * C.w.g.n * i ≤ r + 2 * C.w.g.n * (C.d (C.w.start C.a) - 1) ∧
        SyIso C r s0 ∧ qq < C.w.g.deg (C.path (C.d (C.w.start C.a) - 1)) ∧
        C.w.g.nbr (C.path (C.d (C.w.start C.a) - 1)) qq =
          C.path (C.d (C.w.start C.a) - 2) ∧
        SyBlock C s0 (C.path (C.d (C.w.start C.a) - 1)) qq := by
  have hg := C.hw.1
  intro g
  induction g with
  | zero =>
    intro i pred p r hgi hi hpr hqx hwk hs hp ht
    obtain ⟨q, hq, hqn, hpq⟩ := hqx
    obtain ⟨r', hr1, hr2, hiso, hs', hp', hm', he'⟩ :=
      sy_walk_node C hD i pred q hi hpr hq hqn (q - p) p r le_rfl hpq hwk hs hp ht
    have hiD : i + 2 = C.d (C.w.start C.a) := by omega
    have ht' := (sy_arrive C hD i pred q r' hi hq hqn hp' hm' he').1 hiD
    have hpo := hg.1 (C.path i) q hq
    rw [hqn] at hpo
    have e1 : C.d (C.w.start C.a) - 1 = i + 1 := by omega
    have e2 : C.d (C.w.start C.a) - 2 = i := by omega
    have hql : q < C.w.g.n := lt_of_lt_of_le hq (sy_deg_le _ hg _)
    refine ⟨r', C.w.g.back (C.path i) q, by omega, ?_, hiso, ?_, ?_,
      ⟨by omega, hs', ?_, ht'⟩⟩
    · rw [e1]
      have : r' ≤ r + 2 * C.w.g.n := by omega
      have h3 : 2 * C.w.g.n * (i + 1) = 2 * C.w.g.n * i + 2 * C.w.g.n := by ring
      omega
    · rw [e1]; exact hpo.1
    · rw [e1, e2]; exact hpo.2.1
    · rw [e1]; exact hp'
  | succ g ih =>
    intro i pred p r hgi hi hpr hqx hwk hs hp ht
    obtain ⟨q, hq, hqn, hpq⟩ := hqx
    obtain ⟨r', hr1, hr2, hiso, hs', hp', hm', he'⟩ :=
      sy_walk_node C hD i pred q hi hpr hq hqn (q - p) p r le_rfl hpq hwk hs hp ht
    have hpo := hg.1 (C.path i) q hq
    rw [hqn] at hpo
    have hql : q < C.w.g.n := lt_of_lt_of_le hq (sy_deg_le _ hg _)
    have hr' : r' ≤ r + 2 * C.w.g.n := by omega
    rcases Nat.lt_or_ge (i + 2) (C.d (C.w.start C.a)) with hlt | hge
    · have ht' := (sy_arrive C hD i pred q r' hi hq hqn hp' hm' he').2 hlt
      obtain ⟨q2, hq2, hq2n⟩ := (C.hpl.far hD).2.2.1 (i + 1) (by omega)
      have hpr' : SyPred C (i + 1) (some (C.w.g.back (C.path i) q)) :=
        Or.inr ⟨_, rfl, hpo.1, by omega, by simpa using hpo.2.1⟩
      obtain ⟨s0, qq, h1, h2, h3, h4, h5, h6⟩ :=
        ih (i + 1) _ 0 r' (by omega) (by omega) hpr' ⟨q2, hq2, hq2n, Nat.zero_le _⟩
          (by omega) hs' hp' ht'
      refine ⟨s0, qq, by omega, ?_, sy_iso_trans C hiso h3, h4, h5, h6⟩
      have h7 : 2 * C.w.g.n * (i + 1) = 2 * C.w.g.n * i + 2 * C.w.g.n := by ring
      omega
    · have hiD : i + 2 = C.d (C.w.start C.a) := by omega
      have ht' := (sy_arrive C hD i pred q r' hi hq hqn hp' hm' he').1 hiD
      have e1 : C.d (C.w.start C.a) - 1 = i + 1 := by omega
      have e2 : C.d (C.w.start C.a) - 2 = i := by omega
      refine ⟨r', C.w.g.back (C.path i) q, by omega, ?_, hiso, ?_, ?_,
        ⟨by omega, hs', ?_, ht'⟩⟩
      · rw [e1]
        have h3 : 2 * C.w.g.n * (i + 1) = 2 * C.w.g.n * i + 2 * C.w.g.n := by ring
        omega
      · rw [e1]; exact hpo.1
      · rw [e1, e2]; exact hpo.2.1
      · rw [e1]; exact hp'


/-- The mover's start node is not the waiter's. -/
theorem sy_dx_pos (C : SyCtx) : 1 ≤ C.d (C.w.start C.a) := by
  rcases Nat.eq_zero_or_pos (C.d (C.w.start C.a)) with h | h
  · have := (C.hpl.d_zero _).1 h
    exact absurd (C.hw.2.2.1 this) C.hab
  · exact h

/-- **The solo run**: the mover starts its cycle on `u` (next to `y`) and `m` (at distance 2)
within `2 n ^ 2` rounds of its wake-up, and before that it stays off `y` and never senses the
waiter in two consecutive rounds followed by a round without. -/
theorem sy_solo_facts (C : SyCtx) : ∃ s0 : ℕ, ∃ u m : Fin C.w.g.n, ∃ q : ℕ,
    C.w.wake C.a ≤ s0 ∧ s0 ≤ C.w.wake C.a + 2 * C.w.g.n ^ 2 ∧ C.d u = 1 ∧ C.d m = 2 ∧
    q < C.w.g.deg u ∧ C.w.g.nbr u q = m ∧ SyBlock C s0 u q ∧
    (∀ r, r ≤ s0 → 1 ≤ C.d (sySolo C r).pos) ∧
    (∀ r, r < s0 → ¬ (C.d (sySolo C r).pos = 1 ∧ C.d (sySolo C (r + 1)).pos = 1 ∧
      C.d (sySolo C (r + 2)).pos ≠ 1)) := by
  have hg := C.hw.1
  have hx1 := sy_dx_pos C
  have hini := sy_solo_asleep C
  rcases Nat.lt_or_ge (C.d (C.w.start C.a)) 2 with hlt | hD
  · -- near case
    have hd1 : C.d (C.w.start C.a) = 1 := by omega
    obtain ⟨hpx, hq, hm⟩ := C.hpl.near hd1
    set q := (if pebbles bipAlgo C.w (C.w.start C.a) = 2 then 1 else 0) with hqdef
    have hb : SyBlock C (C.w.wake C.a) (C.w.start C.a) q := by
      have h0 := hini (C.w.wake C.a) le_rfl
      refine ⟨le_rfl, by rw [h0], by rw [h0], ?_⟩
      have hpeb : (sySview C (sySolo C (C.w.wake C.a))).pebble ≠ 0 := by
        rw [sy_sview_peb, h0]; rcases hpx with h | h <;> simp [h]
      have hpres : (sySview C (sySolo C (C.w.wake C.a))).presence = true := by
        rw [sy_sview_pres, h0]; simp [hd1]
      rw [h0] at hpeb hpres ⊢
      have hpeb' : pebbles bipAlgo C.w (C.w.start C.a) ≠ 0 := hpeb
      simp only [tr, hpres, ↓reduceIte, sy_sview_peb]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpeb'), hqdef]
      congr 2
    have hbl := sy_block C _ _ _ q hm hq rfl hb
    have hx : ∀ r, r ≤ C.w.wake C.a + 1 → (sySolo C r).pos = C.w.start C.a := by
      intro r hr
      rcases Nat.lt_or_ge r (C.w.wake C.a + 1) with h | h
      · rw [hini r (by omega)]
      · rw [show r = C.w.wake C.a + 1 by omega, hbl.1 1 (by omega)]; rfl
    refine ⟨C.w.wake C.a, C.w.start C.a, _, q, le_rfl, by omega, hd1, hm, hq, rfl, hb, ?_, ?_⟩
    · intro r hr; rw [hx r (by omega)]; omega
    · intro r hr h
      apply h.2.2
      rw [hx (r + 2) (by omega)]
      exact hd1
  · -- far case
    have hf := C.hpl.far hD
    obtain ⟨q, hq, hqn⟩ := hf.2.2.1 0 (by omega)
    have h0 := hini (C.w.wake C.a) le_rfl
    have hx0 : (sySolo C (C.w.wake C.a)).pos = C.path 0 := by rw [h0, hf.1]
    have ht : tr (word C.w.g.n) C.w.g.n (sySolo C (C.w.wake C.a)).mem
        (sySview C (sySolo C (C.w.wake C.a))) = nodeStep none 0 := by
      have hpeb : (sySview C (sySolo C (C.w.wake C.a))).pebble ≠ 0 := by
        rw [sy_sview_peb, hx0]
        exact (sy_path_peb C hD _).2 ⟨0, by omega, rfl⟩
      have hpres : (sySview C (sySolo C (C.w.wake C.a))).presence = false := by
        rw [sy_sview_pres, h0]; simp; omega
      rw [h0] at hpeb hpres ⊢
      simp only [tr, hpeb, hpres, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨s0, qq, h1, h2, h3, h4, h5, h6⟩ :=
      sy_walk C hD (C.d (C.w.start C.a) - 2) 0 none 0 (C.w.wake C.a) (by omega) (by omega)
        (Or.inl ⟨rfl, rfl⟩) ⟨q, hq, hqn, Nat.zero_le _⟩ le_rfl (by rw [h0]) hx0 ht
    have hdu := sy_path_d C hD (C.d (C.w.start C.a) - 1) (by omega)
    have hdm := sy_path_d C hD (C.d (C.w.start C.a) - 2) (by omega)
    have hDn : C.d (C.w.start C.a) ≤ C.w.g.n := by
      have := Fintype.card_le_of_injective (fun i : Fin (C.d (C.w.start C.a)) => C.path i) (by
        intro i j h
        have hi := sy_path_d C hD i i.2
        have hj := sy_path_d C hD j j.2
        simp only at h
        rw [h] at hi
        exact Fin.ext (by omega))
      simpa using this
    have hiso0 : SyIso C 0 (C.w.wake C.a) := by
      intro t _ ht2
      rw [hini t (by omega), hini (t + 1) (by omega)]
      simp only
      omega
    have hiso := sy_iso_trans C hiso0 h3
    refine ⟨s0, _, _, qq, h1, ?_, by omega, by omega, h4, h5, h6, ?_, ?_⟩
    · have h7 : 2 * C.w.g.n * (C.d (C.w.start C.a) - 1) ≤ 2 * C.w.g.n * C.w.g.n :=
        Nat.mul_le_mul_left _ (by omega)
      have h8 : 2 * C.w.g.n ^ 2 = 2 * C.w.g.n * C.w.g.n := by ring
      omega
    · intro r hr
      rcases Nat.lt_or_ge r s0 with h | h
      · exact (hiso r (Nat.zero_le _) h).1
      · rw [show r = s0 by omega, h6.2.2.1]; omega
    · intro r hr h
      exact (hiso r (Nat.zero_le _) hr).2 h.1 h.2.1


/-! ### The waiter on its start node -/

/-- The waiter's last presence bit at the start of round `r` (false before its first view). -/
noncomputable def syB1 (C : SyCtx) (r : ℕ) : Bool :=
  decide (C.w.wake C.b < r ∧ C.d (sySolo C (r - 1)).pos = 1)

/-- The waiter's presence bit of two rounds before. -/
noncomputable def syB2 (C : SyCtx) (r : ℕ) : Bool :=
  decide (C.w.wake C.b + 1 < r ∧ C.d (sySolo C (r - 2)).pos = 1)

/-- The waiter is on `y`, active, and acts as `waitStep` with the bits of its last two views. -/
def SyWait (C : SyCtx) (r : ℕ) : Prop :=
  pos ax bipAlgo C.w r C.b = C.w.start C.b ∧ (run ax bipAlgo C.w r C.b).stopped = false ∧
    ∀ v : View, v.pebble = 0 →
      tr (word C.w.g.n) C.w.g.n (syMem C.w r C.b) v = waitStep (syB2 C r) (syB1 C r) v

/-- **The waiter stays on `y`** up to the round `τ`, provided the solo mover gives it no
trigger (presence, presence, absence) before `τ`. -/
theorem sy_wait (C : SyCtx) (τ : ℕ)
    (hτ : ∀ r, r < τ → C.w.wake C.b + 2 ≤ r → C.d (sySolo C (r - 2)).pos = 1 →
      C.d (sySolo C (r - 1)).pos = 1 → C.d (sySolo C r).pos = 1) :
    ∀ r, r ≤ τ → ∀ r', r' ≤ r → SyWait C r' := by
  intro r
  induction r with
  | zero =>
    intro _ r' hr'
    rw [show r' = 0 by omega]
    refine ⟨rfl, rfl, ?_⟩
    intro v hv
    have h1 : syB1 C 0 = false := by simp [syB1]
    have h2 : syB2 C 0 = false := by simp [syB2]
    rw [h1, h2]
    show tr (word C.w.g.n) C.w.g.n .init v = _
    simp only [tr, hv, ↓reduceIte]
  | succ r ih =>
    intro hr r' hr'
    rcases Nat.lt_or_ge r' (r + 1) with h | h
    · exact ih (by omega) r' (by omega)
    rw [show r' = r + 1 by omega]
    have hall := ih (by omega)
    obtain ⟨hp, hs, htr⟩ := hall r le_rfl
    rcases Nat.lt_or_ge r (C.w.wake C.b) with hw | hw
    · have h1 := run_succ_of_asleep ax bipAlgo C.w r C.b hw
      have e1 : syB1 C (r + 1) = syB1 C r := by
        simp only [syB1, show ¬ C.w.wake C.b < r + 1 by omega, show ¬ C.w.wake C.b < r by omega,
          false_and, decide_false]
      have e2 : syB2 C (r + 1) = syB2 C r := by
        simp only [syB2, show ¬ C.w.wake C.b + 1 < r + 1 by omega,
          show ¬ C.w.wake C.b + 1 < r by omega, false_and, decide_false]
      refine ⟨?_, ?_, ?_⟩
      · unfold pos; rw [h1]; exact hp
      · rw [h1]; exact hs
      · intro v hv
        rw [e1, e2, ← htr v hv]
        unfold syMem
        rw [h1]
    · have hpeb : (syView C.w r C.b).pebble = 0 := by
        rw [sy_view_peb, hp]; exact C.hpl.peb_y
      have hcp := sy_couple C r (fun r' h' => (hall r' (by omega)).1)
      have hpres : (syView C.w r C.b).presence = decide (C.d (sySolo C r).pos = 1) := by
        apply Bool.eq_iff_iff.mpr
        rw [sy_view_pres C r C.b C.a C.hab.symm, hp, hcp.1, decide_eq_true_iff]
        exact sy_y_adj C _
      have hnt : ¬ (syB2 C r = true ∧ syB1 C r = true ∧ (syView C.w r C.b).presence = false) := by
        rintro ⟨h2, h1, h0⟩
        simp only [syB2, syB1, decide_eq_true_eq] at h2 h1
        rw [hpres] at h0
        simp only [decide_eq_false_iff_not] at h0
        exact h0 (hτ r (by omega) (by omega) h2.2 h1.2)
      have ht : tr (word C.w.g.n) C.w.g.n (syMem C.w r C.b) (syView C.w r C.b) =
          (.wait (syB1 C r) (syView C.w r C.b).presence, .stay) := by
        rw [htr _ hpeb]
        unfold waitStep
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnt)]
      obtain ⟨h1, h2, _, h4⟩ := sy_real_stay C.w r C.b hw hs ht
      refine ⟨by rw [h1, hp], h2, ?_⟩
      intro v _
      rw [h4]
      have e2 : syB2 C (r + 1) = syB1 C r := by
        unfold syB2 syB1
        rw [show r + 1 - 2 = r - 1 by omega]
        apply decide_eq_decide.mpr
        constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩
      have e1 : syB1 C (r + 1) = (syView C.w r C.b).presence := by
        rw [hpres]
        unfold syB1
        rw [show r + 1 - 1 = r by omega]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨_, h'⟩; exact h'
        · intro h'; exact ⟨by omega, h'⟩
      rw [e1, e2]
      rfl


/-! ### The handshake -/

theorem sy_wake_le (w : CFInstance) (i : Fin w.k) : w.wake i ≤ lastWake w :=
  Finset.le_sup (f := w.wake) (Finset.mem_univ i)

/-- **The run until the handshake**, over the context. -/
theorem sy_main (C : SyCtx) :
    ∃ t, t ≤ lastWake C.w + 8 * (C.w.g.n + 1) ^ 2 ∧
      (∀ s, s ≤ t → ∀ i j : Fin C.w.k, i ≠ j →
        pos ax bipAlgo C.w s i ≠ pos ax bipAlgo C.w s j) ∧
      (∃ p, p < C.w.g.deg (pos ax bipAlgo C.w t C.a) ∧
        C.w.g.nbr (pos ax bipAlgo C.w t C.a) p = pos ax bipAlgo C.w t C.b) ∧
      ∀ i, Synced C.w t i := by
  classical
  have hg := C.hw.1
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  obtain ⟨s0, u, m, q, hs0w, hs0b, hdu, hdm, hq, hqm, hb, hS1, hS2⟩ := sy_solo_facts C
  have hL : 3 ≤ 4 * C.w.g.n + 2 := by omega
  have hblk := sy_blocks C s0 u m q hdm hq hqm hb
  have hposk : ∀ k c, c < 4 * C.w.g.n + 2 →
      (sySolo C (s0 + k * (4 * C.w.g.n + 2) + c)).pos = if c < 2 then u else m :=
    fun k c hc => (sy_block C _ u m q hdm hq hqm (hblk k)).1 c hc
  have hdec : ∀ r, s0 ≤ r → ∃ k c, c < 4 * C.w.g.n + 2 ∧
      r = s0 + k * (4 * C.w.g.n + 2) + c := by
    intro r hr
    refine ⟨(r - s0) / (4 * C.w.g.n + 2), (r - s0) % (4 * C.w.g.n + 2),
      Nat.mod_lt _ (by omega), ?_⟩
    have := Nat.div_add_mod' (r - s0) (4 * C.w.g.n + 2)
    omega
  have hmy : m ≠ C.w.start C.b := sy_ne_y C m (by omega)
  -- the solo mover stays off `y`
  have hS1all : ∀ r, 1 ≤ C.d (sySolo C r).pos := by
    intro r
    rcases Nat.lt_or_ge s0 r with h | h
    · obtain ⟨k, c, hc, rfl⟩ := hdec r (by omega)
      rw [hposk k c hc]
      split_ifs <;> omega
    · exact hS1 r h
  -- presence, presence, absence only at the start of a block
  have hF3 : ∀ r, s0 ≤ r → C.d (sySolo C r).pos = 1 → C.d (sySolo C (r + 1)).pos = 1 →
      C.d (sySolo C (r + 2)).pos ≠ 1 → ∃ k, r = s0 + k * (4 * C.w.g.n + 2) := by
    intro r hr h0 h1 h2
    obtain ⟨k, c, hc, rfl⟩ := hdec r hr
    rcases Nat.lt_or_ge c 1 with hc0 | hc0
    · exact ⟨k, by omega⟩
    · rcases Nat.lt_or_ge c 2 with hc1 | hc1
      · exfalso
        rw [show s0 + k * (4 * C.w.g.n + 2) + c + 1 = s0 + k * (4 * C.w.g.n + 2) + 2 by omega,
          hposk k 2 (by omega)] at h1
        simp only [show ¬ (2 < 2) by omega, ↓reduceIte] at h1
        omega
      · exfalso
        rw [hposk k c hc, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ c < 2 by omega))] at h0
        omega
  -- the first block start after the waiter's wake-up
  have hex : ∃ k, C.w.wake C.b ≤ s0 + k * (4 * C.w.g.n + 2) :=
    ⟨C.w.wake C.b, by nlinarith⟩
  set ks := Nat.find hex with hks
  set s := s0 + ks * (4 * C.w.g.n + 2) with hsdef
  have hsw : C.w.wake C.b ≤ s := Nat.find_spec hex
  have hsmin : ∀ k, C.w.wake C.b ≤ s0 + k * (4 * C.w.g.n + 2) → s ≤ s0 + k * (4 * C.w.g.n + 2) :=
    fun k hk => by
      have h1 : ks ≤ k := Nat.find_min' hex hk
      have := Nat.mul_le_mul_right (4 * C.w.g.n + 2) h1
      omega
  have hlw := sy_wake_le C.w C.a
  have hlwb := sy_wake_le C.w C.b
  have hsb : s ≤ lastWake C.w + 2 * C.w.g.n ^ 2 + (4 * C.w.g.n + 2) := by
    rcases Nat.eq_zero_or_pos ks with h0 | h0
    · rw [hsdef, h0]; omega
    · have hmin := Nat.find_min hex (show ks - 1 < ks by omega)
      have e : ks * (4 * C.w.g.n + 2) = (ks - 1) * (4 * C.w.g.n + 2) + (4 * C.w.g.n + 2) := by
        rw [← Nat.succ_mul]; congr 1; omega
      rw [hsdef, e]
      omega
  have hsu : (sySolo C s).pos = u := by
    have := hposk ks 0 (by omega); simpa using this
  have hsu1 : (sySolo C (s + 1)).pos = u := by
    have := hposk ks 1 (by omega); simpa using this
  have hsm : (sySolo C (s + 2)).pos = m := by
    have := hposk ks 2 (by omega); simpa using this
  have hsmem := (sy_block C _ u m q hdm hq hqm (hblk ks)).2
  -- the waiter stays on `y` up to the round `s + 2`
  have hτ : ∀ r, r < s + 2 → C.w.wake C.b + 2 ≤ r → C.d (sySolo C (r - 2)).pos = 1 →
      C.d (sySolo C (r - 1)).pos = 1 → C.d (sySolo C r).pos = 1 := by
    intro r hr hwr h2 h1
    by_contra h0
    rcases Nat.lt_or_ge (r - 2) s0 with hlt | hge
    · apply hS2 (r - 2) hlt
      refine ⟨h2, ?_, ?_⟩
      · rw [show r - 2 + 1 = r - 1 by omega]; exact h1
      · rw [show r - 2 + 2 = r by omega]; exact h0
    · obtain ⟨k, hk⟩ := hF3 (r - 2) hge h2 (by rw [show r - 2 + 1 = r - 1 by omega]; exact h1)
        (by rw [show r - 2 + 2 = r by omega]; exact h0)
      have := hsmin k (by omega)
      omega
  have hW := fun r (hr : r ≤ s + 2) => sy_wait C (s + 2) hτ (s + 2) le_rfl r hr
  have hcpl := fun r (hr : r ≤ s + 2) => sy_couple C r (fun r' h => (hW r' (by omega)).1)
  -- the waiter has a neighbour next to `m`
  obtain ⟨j0, hj0, hj0u⟩ := sy_adj_symm _ hg ((sy_adj_y C u).2 hdu)
  have hexj : ∃ j, j < C.w.g.deg (C.w.start C.b) ∧ SyAdj C.w.g (C.w.g.nbr (C.w.start C.b) j) m :=
    ⟨j0, hj0, by rw [hj0u]; exact ⟨q, hq, hqm⟩⟩
  set js := Nat.find hexj with hjs
  obtain ⟨hjsd, hjsa⟩ := Nat.find_spec hexj
  have hjmin : ∀ j, j < js → ¬ SyAdj C.w.g (C.w.g.nbr (C.w.start C.b) j) m := by
    intro j hj h
    exact Nat.find_min hexj hj ⟨by omega, h⟩
  have hdegy := sy_deg_le _ hg (C.w.start C.b)
  have hnbr1 : ∀ j, j < C.w.g.deg (C.w.start C.b) → C.d (C.w.g.nbr (C.w.start C.b) j) = 1 :=
    fun j hj => (sy_y_adj C _).1 ⟨j, hj, rfl⟩
  have hnoym : ¬ SyAdj C.w.g m (C.w.start C.b) := by rw [sy_adj_y]; omega
  -- round `s + 2`: the mover is on `m`, the waiter leaves `y`
  obtain ⟨hWp, hWs, hWt⟩ := hW (s + 2) le_rfl
  obtain ⟨hMp, hMs, _, hMm⟩ := hcpl (s + 2) le_rfl
  rw [hsm] at hMp
  rw [hsmem.2.1] at hMs
  rw [hsmem.1] at hMm
  have hwa : C.w.wake C.a ≤ s + 2 := by omega
  have hMpres : (syView C.w (s + 2) C.a).presence = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne, sy_view_pres C _ C.a C.b C.hab, hMp, hWp]
    exact hnoym
  have hWpres : (syView C.w (s + 2) C.b).presence = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne, sy_view_pres C _ C.b C.a C.hab.symm, hMp, hWp, sy_y_adj]
    omega
  have hB2 : syB2 C (s + 2) = true := by
    simp only [syB2, decide_eq_true_eq, show s + 2 - 2 = s by omega, hsu]
    exact ⟨by omega, hdu⟩
  have hB1 : syB1 C (s + 2) = true := by
    simp only [syB1, decide_eq_true_eq, show s + 2 - 1 = s + 1 by omega, hsu1]
    exact ⟨by omega, hdu⟩
  have hWtr : tr (word C.w.g.n) C.w.g.n (syMem C.w (s + 2) C.b) (syView C.w (s + 2) C.b) =
      (.out 0, .move 0) := by
    rw [hWt _ (by rw [sy_view_peb, hWp]; exact C.hpl.peb_y), hB1, hB2]
    simp only [waitStep, hWpres, and_self, ↓reduceIte]
  have hMtr : tr (word C.w.g.n) C.w.g.n (syMem C.w (s + 2) C.a) (syView C.w (s + 2) C.a) =
      (.mWait 1, .stay) := by
    rw [hMm]
    simp only [tr, hMpres, Bool.false_eq_true, ↓reduceIte, show 0 + 1 < 4 * C.w.g.n by omega]
  obtain ⟨hW1p, hW1s, hW1e, hW1m⟩ := sy_real_move C.w (s + 2) C.b (by omega) hWs hWtr
    (by rw [hWp]; omega)
  obtain ⟨hM1p, hM1s, _, hM1m⟩ := sy_real_stay C.w (s + 2) C.a hwa hMs hMtr
  rw [hWp] at hW1p hW1e
  rw [hMp] at hM1p
  -- the waiter visits the neighbours of `y` in port order
  have hout : ∀ j, j ≤ js →
      pos ax bipAlgo C.w (s + 3 + 2 * j) C.b = C.w.g.nbr (C.w.start C.b) j ∧
      (run ax bipAlgo C.w (s + 3 + 2 * j) C.b).stopped = false ∧
      (run ax bipAlgo C.w (s + 3 + 2 * j) C.b).entry =
        some (C.w.g.back (C.w.start C.b) j) ∧
      syMem C.w (s + 3 + 2 * j) C.b = .out j ∧
      pos ax bipAlgo C.w (s + 3 + 2 * j) C.a = m ∧
      (run ax bipAlgo C.w (s + 3 + 2 * j) C.a).stopped = false ∧
      syMem C.w (s + 3 + 2 * j) C.a = .mWait (2 * j + 1) ∧
      ∀ s', s + 2 < s' → s' ≤ s + 3 + 2 * j → pos ax bipAlgo C.w s' C.a = m ∧
        (pos ax bipAlgo C.w s' C.b = C.w.start C.b ∨
          C.d (pos ax bipAlgo C.w s' C.b) = 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨hW1p, hW1s, hW1e, hW1m, hM1p, hM1s, hM1m, ?_⟩
      intro s' h1 h2
      rw [show s' = s + 2 + 1 by omega]
      exact ⟨hM1p, Or.inr (by rw [hW1p]; exact hnbr1 0 (by omega))⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (by omega)
      have hjd : j < C.w.g.deg (C.w.start C.b) := by omega
      have hpo := hg.1 _ j hjd
      have hna := hjmin j (by omega)
      set r := s + 3 + 2 * j with hr
      -- round r: the waiter goes back, the mover waits
      have hWpr : (syView C.w r C.b).presence = false := by
        apply Bool.eq_false_iff.mpr
        rw [Ne, sy_view_pres C _ C.b C.a C.hab.symm, h1, h5]
        exact hna
      have hMpr : (syView C.w r C.a).presence = false := by
        apply Bool.eq_false_iff.mpr
        rw [Ne, sy_view_pres C _ C.a C.b C.hab, h1, h5]
        exact fun h => hna (sy_adj_symm _ hg h)
      have hWt1 : tr (word C.w.g.n) C.w.g.n (syMem C.w r C.b) (syView C.w r C.b) =
          (.back j, .move (C.w.g.back (C.w.start C.b) j)) := by
        rw [h4]
        simp only [tr, hWpr, Bool.false_eq_true, ↓reduceIte, sy_view_entry, h3, Option.getD_some]
      have hMt1 : tr (word C.w.g.n) C.w.g.n (syMem C.w r C.a) (syView C.w r C.a) =
          (.mWait (2 * j + 2), .stay) := by
        rw [h7]
        simp only [tr, hMpr, Bool.false_eq_true, ↓reduceIte,
          show 2 * j + 1 + 1 < 4 * C.w.g.n by omega]
      obtain ⟨g1, g2, _, g4⟩ := sy_real_move C.w r C.b (by omega) h2 hWt1
        (by rw [h1]; exact hpo.1)
      obtain ⟨k1, k2, _, k4⟩ := sy_real_stay C.w r C.a (by omega) h6 hMt1
      rw [h1, hpo.2.1] at g1
      rw [h5] at k1
      -- round r + 1: the waiter probes the next port, the mover waits
      have hMpr2 : (syView C.w (r + 1) C.a).presence = false := by
        apply Bool.eq_false_iff.mpr
        rw [Ne, sy_view_pres C _ C.a C.b C.hab, g1, k1]
        exact hnoym
      have hWt2 : tr (word C.w.g.n) C.w.g.n (syMem C.w (r + 1) C.b) (syView C.w (r + 1) C.b) =
          (.out (j + 1), .move (j + 1)) := by
        rw [g4]; rfl
      have hMt2 : tr (word C.w.g.n) C.w.g.n (syMem C.w (r + 1) C.a) (syView C.w (r + 1) C.a) =
          (.mWait (2 * (j + 1) + 1), .stay) := by
        rw [k4]
        simp only [tr, hMpr2, Bool.false_eq_true, ↓reduceIte,
          show 2 * j + 2 + 1 < 4 * C.w.g.n by omega]
        rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega]
      obtain ⟨f1, f2, f3, f4⟩ := sy_real_move C.w (r + 1) C.b (by omega) g2 hWt2
        (by rw [g1]; omega)
      obtain ⟨l1, l2, _, l4⟩ := sy_real_stay C.w (r + 1) C.a (by omega) k2 hMt2
      rw [g1] at f1 f3
      rw [k1] at l1
      have e : s + 3 + 2 * (j + 1) = r + 1 + 1 := by omega
      rw [e]
      refine ⟨f1, f2, f3, f4, l1, l2, l4, ?_⟩
      intro s' hs1 hs2
      rcases Nat.lt_or_ge r s' with hlt | hge
      · rcases Nat.lt_or_ge (r + 1) s' with hlt2 | hge2
        · rw [show s' = r + 1 + 1 by omega, f1, l1]
          exact ⟨rfl, Or.inr (hnbr1 _ (by omega))⟩
        · rw [show s' = r + 1 by omega, g1, k1]
          exact ⟨rfl, Or.inl rfl⟩
      · exact h8 s' hs1 hge
  obtain ⟨o1, o2, _, o4, o5, o6, o7, o8⟩ := hout js le_rfl
  have hadj : SyAdj C.w.g (C.w.g.nbr (C.w.start C.b) js) m := hjsa
  have hWpt : (syView C.w (s + 3 + 2 * js) C.b).presence = true := by
    rw [sy_view_pres C _ C.b C.a C.hab.symm, o1, o5]; exact hadj
  have hMpt : (syView C.w (s + 3 + 2 * js) C.a).presence = true := by
    rw [sy_view_pres C _ C.a C.b C.hab, o1, o5]; exact sy_adj_symm _ hg hadj
  refine ⟨s + 3 + 2 * js, ?_, ?_, ?_, ?_⟩
  · have h1 : (C.w.g.n + 1) ^ 2 = C.w.g.n ^ 2 + 2 * C.w.g.n + 1 := by ring
    omega
  · intro s' hs' i j hij
    have hne : pos ax bipAlgo C.w s' C.a ≠ pos ax bipAlgo C.w s' C.b := by
      rcases Nat.lt_or_ge (s + 2) s' with h | h
      · obtain ⟨ha, hb'⟩ := o8 s' h hs'
        rw [ha]
        rcases hb' with hb' | hb'
        · rw [hb']; exact hmy
        · intro h'; rw [← h'] at hb'; omega
      · rw [(hcpl s' h).1, (hW s' h).1]
        exact sy_ne_y C _ (hS1all s')
    rcases sy_two C i with hi | hi <;> rcases sy_two C j with hj | hj <;> subst hi hj
    · exact absurd rfl hij
    · exact hne
    · exact fun h => hne h.symm
    · exact absurd rfl hij
  · rw [o5, o1]
    exact sy_adj_symm _ hg hadj
  · intro i
    rcases sy_two C i with hi | hi <;> subst hi
    · refine ⟨by omega, o6, ?_⟩
      rw [machine_snoc]
      change tr (word C.w.g.n) C.w.g.n (syMem C.w _ C.a) (syView C.w _ C.a) = _
      rw [o7]
      simp only [tr, hMpt, ↓reduceIte]
      rfl
    · refine ⟨by omega, o2, ?_⟩
      rw [machine_snoc]
      change tr (word C.w.g.n) C.w.g.n (syMem C.w _ C.b) (syView C.w _ C.b) = _
      rw [o4]
      simp only [tr, hWpt, ↓reduceIte]
      rfl


/-- **Until the handshake** ([Das2025Collisionfree] §2.3 p. 30, adapted): with the pebbles
meeting the contract for the mover `a` and the waiter `b`, there is a round `t`, at most
`8 (n + 1) ^ 2` rounds after the later wake-up, such that the two agents never share a node up to
`t`, they are on adjacent nodes in round `t`, and both are synchronised in round `t`. -/
theorem sync_phase (w : CFInstance) (hw : WellFormed ax w) (a b : Fin w.k) (hab : a ≠ b)
    (d : Fin w.g.n → ℕ) (path : ℕ → Fin w.g.n)
    (hpl : PlaceOk w.g (pebbles bipAlgo w) (w.start a) (w.start b) d path) :
    ∃ t, t ≤ lastWake w + 8 * (w.g.n + 1) ^ 2 ∧
      (∀ s, s ≤ t → ∀ i j : Fin w.k, i ≠ j → pos ax bipAlgo w s i ≠ pos ax bipAlgo w s j) ∧
      (∃ p, p < w.g.deg (pos ax bipAlgo w t a) ∧
        w.g.nbr (pos ax bipAlgo w t a) p = pos ax bipAlgo w t b) ∧
      ∀ i, Synced w t i := by
  exact sy_main ⟨w, hw, a, b, hab, d, path, hpl⟩

end MobilityMatters.Survey.CollisionFreeExploration.BipartiteAlgo
