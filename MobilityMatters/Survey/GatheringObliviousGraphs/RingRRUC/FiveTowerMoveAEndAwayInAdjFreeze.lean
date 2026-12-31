module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, EndAway: InAdjFreeze

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_moveA_endAway_InAdjFreeze` → PROVED.

Proof (hub task 1547). The adversary only has to keep the configuration not gathered, in every
round, under any fixed round-robin order (here the identity order). The start is not gathered
(robots on `0` and on `1`). If a configuration is not gathered and robot `j` is activated, the
configuration after its one-hop move can be gathered only if every other robot stands on one node
`x` adjacent to the node of `j`, and `j` moves onto `x`: the occupied nodes are then exactly two
adjacent nodes, and `hadjStay` gives `j` a staying frame (view `{0,1}` or `{0,4}`, whichever way
`x` lies). In every other case any frame keeps the configuration not gathered. The frames are
chosen greedily (`iafCh`). The hypotheses `h3`, `h1`, `h2`, `hE1`, `hE2`, `hIs`, `hceIn` (and
the start shape beyond two robots on distinct nodes) are not needed; the brief's prefix order and
freeze describe one such run.

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (this case) | `fiveTower_moveA_endAway_InAdjFreeze` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! Finite facts on the ring of five nodes. -/

/-- On a ring of five nodes (`m = 5`), every node `p` differs from both of its neighbours `p + 1` and `p - 1`. Checked by `decide`. -/
theorem iaf_f_ne : ∀ m, m = 5 → ∀ p : ZMod m, p ≠ p + 1 ∧ p ≠ p - 1 := by
  rintro m rfl
  decide

/-- On a ring of five nodes, if `x` is neither `p` nor a neighbour of `p`, then none of the three one-hop destinations of a robot on `p` (stay, forward, backward, taken in the frame with `sign true`) equals `x`. Checked by `decide`. -/
theorem iaf_f_far : ∀ m, m = 5 → ∀ p x : ZMod m, x ≠ p → x ≠ p + 1 → x ≠ p - 1 →
    p + sign true * (Move.delta Move.stay : ZMod m) ≠ x ∧
    p + sign true * (Move.delta Move.fwd : ZMod m) ≠ x ∧
    p + sign true * (Move.delta Move.bwd : ZMod m) ≠ x := by
  rintro m rfl
  decide

/-- Frame translation on the ring of five nodes, frame `true`: node `p + z` (offset `z` from `p`) is `p` or `p + 1` exactly when the offset `z` is `0` or `1`. So the view of two adjacent nodes `p`, `p + 1` seen from `p` is the view `{0,1}`. Checked by `decide`. -/
theorem iaf_f_A : ∀ m, m = 5 → ∀ p z : ZMod m,
    (if (p + sign true * z = p ∨ p + sign true * z = p + 1) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 then 1 else 0 := by
  rintro m rfl
  decide

/-- Frame translation on the ring of five nodes, frame `false` (reversed orientation): node `p - z` is `p` or `p + 1` exactly when the offset `z` is `0` or `4`. So the occupied nodes `p`, `p + 1` seen from `p` give the view `{0,4}`. Checked by `decide`. -/
theorem iaf_f_B : ∀ m, m = 5 → ∀ p z : ZMod m,
    (if (p + sign false * z = p ∨ p + sign false * z = p + 1) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

/-- Frame translation on the ring of five nodes, frame `true`: node `p + z` is `p` or `p - 1` exactly when the offset `z` is `0` or `4`. So the occupied nodes `p`, `p - 1` seen from `p` give the view `{0,4}`. Checked by `decide`. -/
theorem iaf_f_C : ∀ m, m = 5 → ∀ p z : ZMod m,
    (if (p + sign true * z = p ∨ p + sign true * z = p - 1) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

theorem iaf_f_D : ∀ m, m = 5 → ∀ p z : ZMod m,
    (if (p + sign false * z = p ∨ p + sign false * z = p - 1) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 then 1 else 0 := by
  rintro m rfl
  decide

/-- **One step of the adversary**: from a configuration that is not gathered, the activated
robot has a frame after whose move the configuration is still not gathered. -/
theorem iaf_step (alg : RingProgram) {n : ℕ} (h5 : n = 5)
    (hadjStay : alg.move n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 4 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod n) (hc : ¬ Gathered c) (j : Fin alg.robots) :
    ∃ o, ¬ Gathered (Function.update c j (dest .none alg c o j)) := by
  classical
  by_cases hx : ∃ i i', i ≠ j ∧ i' ≠ j ∧ c i ≠ c i'
  · obtain ⟨i, i', hi, hi', hne⟩ := hx
    refine ⟨true, fun hg => hne ?_⟩
    have := hg i i'
    rwa [Function.update_of_ne hi, Function.update_of_ne hi'] at this
  · simp only [not_exists, not_and, not_not] at hx
    have hex : ∃ i, c i ≠ c j := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hc fun a b => (h a).trans (h b).symm
    obtain ⟨i, hij⟩ := hex
    have hi : i ≠ j := fun h => hij (by rw [h])
    have hP : ∀ y, (y = c j ∨ y = c i) ↔ ∃ l, c l = y := by
      intro y
      constructor
      · rintro (rfl | rfl)
        exacts [⟨j, rfl⟩, ⟨i, rfl⟩]
      · rintro ⟨l, rfl⟩
        by_cases hl : l = j
        · left
          rw [hl]
        · right
          exact hx l i hl hi
    suffices h : ∃ o, dest .none alg c o j ≠ c i by
      obtain ⟨o, ho⟩ := h
      refine ⟨o, fun hg => ho ?_⟩
      have := hg j i
      rwa [Function.update_self, Function.update_of_ne hi] at this
    obtain ⟨ne1, ne2⟩ := iaf_f_ne n h5 (c j)
    by_cases h1 : c i = c j + 1
    · rw [h1] at hP ⊢
      rcases hadjStay with hst | hst
      · exact ⟨true, by rw [tower5_stay_of alg c _ hP j _ rfl true _ (iaf_f_A n h5 (c j)) hst]; exact ne1⟩
      · exact ⟨false, by rw [tower5_stay_of alg c _ hP j _ rfl false _ (iaf_f_B n h5 (c j)) hst]; exact ne1⟩
    · by_cases h2 : c i = c j - 1
      · rw [h2] at hP ⊢
        rcases hadjStay with hst | hst
        · exact ⟨false, by rw [tower5_stay_of alg c _ hP j _ rfl false _ (iaf_f_D n h5 (c j)) hst]; exact ne2⟩
        · exact ⟨true, by rw [tower5_stay_of alg c _ hP j _ rfl true _ (iaf_f_C n h5 (c j)) hst]; exact ne2⟩
      · refine ⟨true, ?_⟩
        show c j + sign true * (alg.move n (view .none c (c j) true)).delta ≠ c i
        obtain ⟨e0, e1, e2⟩ := iaf_f_far n h5 (c j) (c i) hij h1 h2
        generalize alg.move n (view .none c (c j) true) = mv
        cases mv
        exacts [e0, e1, e2]

/-- The robot activated in round `t` (round robin in the order `π`). -/
def iafAct (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

/-- Round robin in the order `π`. -/
def iafSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {iafAct k hk π t}

theorem iafSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (iafSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [iafSched, iafAct, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [iafSched, iafAct, hj]

/-- The adversary's frame for robot `j` in configuration `c`: one keeping the configuration
not gathered, if there is one. -/
noncomputable def iafCh (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) : Bool :=
  haveI := Classical.propDecidable
    (∃ o, ¬ Gathered (Function.update c j (dest .none alg c o j)))
  if h : ∃ o, ¬ Gathered (Function.update c j (dest .none alg c o j)) then Classical.choose h
  else true

theorem iafCh_spec (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) (h : ∃ o, ¬ Gathered (Function.update c j (dest .none alg c o j))) :
    ¬ Gathered (Function.update c j (dest .none alg c (iafCh alg c j) j)) := by
  unfold iafCh
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · contradiction

/-- The positions of the adversary's run. -/
noncomputable def iafPos (alg : RingProgram) {n : ℕ} (s0 : Fin alg.robots → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) : ℕ → Fin alg.robots → ZMod n
  | 0 => s0
  | t + 1 => Function.update (iafPos alg s0 hk π t) (iafAct alg.robots hk π t)
      (dest .none alg (iafPos alg s0 hk π t)
        (iafCh alg (iafPos alg s0 hk π t) (iafAct alg.robots hk π t)) (iafAct alg.robots hk π t))

theorem iafPos_succ (alg : RingProgram) {n : ℕ} (s0 : Fin alg.robots → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (t : ℕ) :
    iafPos alg s0 hk π (t + 1) = Function.update (iafPos alg s0 hk π t) (iafAct alg.robots hk π t)
      (dest .none alg (iafPos alg s0 hk π t)
        (iafCh alg (iafPos alg s0 hk π t) (iafAct alg.robots hk π t)) (iafAct alg.robots hk π t)) :=
  rfl

/-- The adversary's run is an execution; if it is never gathered, it does not gather. -/
theorem iaf_run (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (hng : ∀ t, ¬ Gathered (iafPos alg (w.start alg.robots) hk π t)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  refine ⟨⟨iafPos alg (w.start alg.robots) hk π, iafSched alg.robots hk π,
    fun t j => iafCh alg (iafPos alg (w.start alg.robots) hk π t) j, rfl, ?_, ?_,
    iafSched_allows axes hs ho _ hk π⟩, not_gathers_of_forall hng⟩
  · intro t j hj
    simp only [iafSched, Set.mem_singleton_iff] at hj
    subst hj
    rw [hm, iafPos_succ, Function.update_self]
  · intro t j hj
    simp only [iafSched, Set.mem_singleton_iff] at hj
    rw [iafPos_succ, Function.update_of_ne hj]

theorem fiveTower_moveA_endAway_InAdjFreeze
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceIn : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd))
    (hadjStay : (alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 4 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  -- Only `hadjStay` is needed: the adversary keeps the configuration not gathered.
  have _unused := And.intro h3 (And.intro h1 (And.intro h2 (And.intro hE1
    (And.intro hE2 (And.intro hIs hceIn)))))
  obtain ⟨_, ⟨r, _, _, hr, _⟩, ⟨b1, hb1⟩, _⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have n01 : (0 : ZMod w.n) ≠ 1 := by
    rw [h5]
    decide
  refine iaf_run axes hm hs ho alg w hk (Equiv.refl _) (fun t => ?_)
  induction t with
  | zero =>
    intro hg
    exact n01 (hr.symm.trans ((hg r b1).trans hb1))
  | succ t ih =>
    rw [iafPos_succ]
    exact iafCh_spec alg _ _ (iaf_step alg h5 hadjStay _ ih _)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
