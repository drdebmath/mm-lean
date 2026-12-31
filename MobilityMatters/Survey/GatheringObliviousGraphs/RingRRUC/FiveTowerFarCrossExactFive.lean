module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
# Five-ring far crossing, small-tower case ExactFive

| Source | Lean name | Status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, p. 5 | `farCrossSmall_exactFive` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The three routes correspond to the second adjacent view staying, moving
forward, or moving backward in the frame where the first adjacent view stays. -/
def exactFive_order : Fin 3 → Fin 5 → Fin 5 :=
  ![![3, 0, 4, 2, 1], ![3, 0, 2, 1, 4], ![0, 2, 3, 4, 1]]

/-- The permutation of `Fin 5` given by `exactFive_order q`, packaged as an `Equiv.Perm` using that `exactFive_order q` is bijective. -/
noncomputable def exactFive_perm (q : Fin 3) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (exactFive_order q) (by
    apply Finite.injective_iff_bijective.mp
    fin_cases q <;> (show ∀ i j, _ → i = j) <;> decide +kernel)

/-- The length of the initial non-periodic prefix of route `q`: `0`, `2` or `6` for `q = 0`, `1` or `2`. -/
def exactFive_prefix (q : Fin 3) : ℕ := ![0, 2, 6] q

/-- The period of route `q` after its prefix: `20`, `10` or `10` for `q = 0`, `1` or `2`. -/
def exactFive_period (q : Fin 3) : ℕ := ![20, 10, 10] q

/-- The index into the length-`20` table for route `q` at time `t`: `t` itself while `t` is below `exactFive_prefix q`, and thereafter the prefix plus `(t - exactFive_prefix q) % exactFive_period q`. -/
def exactFive_index (q : Fin 3) (t : ℕ) : ℕ :=
  let a := exactFive_prefix q
  if t < a then t else a + (t - a) % exactFive_period q

/-- For every route `q` and time `t`, `exactFive_index q t` is strictly below `exactFive_prefix q + exactFive_period q`, so it is a valid index for the route's table segment. -/
theorem exactFive_index_bound (q : Fin 3) (t : ℕ) :
    exactFive_index q t < exactFive_prefix q + exactFive_period q := by
  fin_cases q
  · change (if t < 0 then t else 0 + (t - 0) % 20) < 20
    split_ifs <;> omega
  · change (if t < 2 then t else 2 + (t - 2) % 10) < 12
    split_ifs <;> omega
  · change (if t < 6 then t else 6 + (t - 6) % 10) < 16
    split_ifs <;> omega

/-- The phase of route `q` at time `t`, viewed as an element of `Fin 20` whose value is `exactFive_index q t`; the bound `exactFive_index_bound` and the fact that every prefix plus period is at most `20` make this well defined. -/
def exactFive_phase (q : Fin 3) (t : ℕ) : Fin 20 :=
  ⟨exactFive_index q t, lt_of_lt_of_le (exactFive_index_bound q t)
    (by revert q; decide)⟩

/-- Advancing time by one advances the phase in the same way as advancing from `exactFive_index q t` by one: `exactFive_phase q (t + 1)` equals `exactFive_phase q ((exactFive_phase q t).val + 1)`. -/
private theorem exactFive_phase_succ (q : Fin 3) (t : ℕ) :
    exactFive_phase q (t + 1) = exactFive_phase q ((exactFive_phase q t).val + 1) := by
  apply Fin.ext
  change exactFive_index q (t + 1) = exactFive_index q (exactFive_index q t + 1)
  fin_cases q
  · change (if (t + 1) < 0 then (t + 1) else 0 + ((t + 1) - 0) % 20) =
      (if ((if t < 0 then t else 0 + (t - 0) % 20) + 1) < 0 then ((if t < 0 then t else 0 + (t - 0) % 20) + 1) else 0 + (((if t < 0 then t else 0 + (t - 0) % 20) + 1) - 0) % 20)
    split_ifs <;> omega
  · change (if (t + 1) < 2 then (t + 1) else 2 + ((t + 1) - 2) % 10) =
      (if ((if t < 2 then t else 2 + (t - 2) % 10) + 1) < 2 then ((if t < 2 then t else 2 + (t - 2) % 10) + 1) else 2 + (((if t < 2 then t else 2 + (t - 2) % 10) + 1) - 2) % 10)
    split_ifs <;> omega
  · change (if (t + 1) < 6 then (t + 1) else 6 + ((t + 1) - 6) % 10) =
      (if ((if t < 6 then t else 6 + (t - 6) % 10) + 1) < 6 then ((if t < 6 then t else 6 + (t - 6) % 10) + 1) else 6 + (((if t < 6 then t else 6 + (t - 6) % 10) + 1) - 6) % 10)
    split_ifs <;> omega

/-- The residue of the phase of route `q` at time `t` modulo `5` is `t % 5`, so the phase determines the same round-robin slot as `t`. -/
private theorem exactFive_phase_slot (q : Fin 3) (t : ℕ) :
    (exactFive_phase q t).val % 5 = t % 5 := by
  change exactFive_index q t % 5 = t % 5
  fin_cases q
  · change (if t < 0 then t else 0 + (t - 0) % 20) % 5 = t % 5
    split_ifs <;> omega
  · change (if t < 2 then t else 2 + (t - 2) % 10) % 5 = t % 5
    split_ifs <;> omega
  · change (if t < 6 then t else 6 + (t - 6) % 10) % 5 = t % 5
    split_ifs <;> omega

/-- Positions of the labelled robots before each activation in the supplied
routes. Only indices below prefix plus period are used. -/
def exactFive_nodes : Fin 3 → Fin 20 → Fin 5 → ZMod 5 :=
  ![![![0, 0, 1, 3, 3],
       ![0, 0, 1, 2, 3],
       ![0, 0, 1, 2, 3],
       ![0, 0, 1, 2, 3],
       ![0, 0, 2, 2, 3],
       ![0, 4, 2, 2, 3],
       ![0, 4, 2, 2, 3],
       ![0, 4, 2, 2, 3],
       ![0, 4, 2, 2, 4],
       ![0, 4, 1, 2, 4],
       ![0, 4, 1, 2, 4],
       ![0, 4, 1, 2, 4],
       ![1, 4, 1, 2, 4],
       ![1, 4, 1, 2, 3],
       ![1, 4, 1, 2, 3],
       ![1, 4, 1, 2, 3],
       ![1, 4, 1, 3, 3],
       ![0, 4, 1, 3, 3],
       ![0, 4, 1, 3, 3],
       ![0, 4, 1, 3, 3]],
    ![![0, 0, 1, 3, 3],
       ![0, 0, 1, 2, 3],
       ![1, 0, 1, 2, 3],
       ![1, 0, 2, 2, 3],
       ![1, 0, 2, 2, 3],
       ![1, 0, 2, 2, 3],
       ![1, 0, 2, 1, 3],
       ![2, 0, 2, 1, 3],
       ![2, 0, 1, 1, 3],
       ![2, 0, 1, 1, 3],
       ![2, 0, 1, 1, 3],
       ![2, 0, 1, 2, 3],
       ![0, 0, 1, 3, 3],
       ![0, 0, 1, 3, 3],
       ![0, 0, 1, 3, 3],
       ![0, 0, 1, 3, 3],
       ![0, 0, 1, 3, 3],
       ![0, 0, 1, 3, 3],
       ![0, 0, 1, 3, 3],
       ![0, 0, 1, 3, 3]],
    ![![0, 0, 1, 3, 3],
       ![1, 0, 1, 3, 3],
       ![1, 0, 0, 3, 3],
       ![1, 0, 0, 4, 3],
       ![1, 0, 0, 4, 3],
       ![1, 4, 0, 4, 3],
       ![2, 4, 0, 4, 3],
       ![2, 4, 0, 4, 3],
       ![2, 4, 0, 3, 3],
       ![2, 4, 0, 3, 4],
       ![2, 3, 0, 3, 4],
       ![2, 3, 0, 3, 4],
       ![2, 3, 0, 3, 4],
       ![2, 3, 0, 4, 4],
       ![2, 3, 0, 4, 3],
       ![2, 4, 0, 4, 3],
       ![0, 0, 1, 3, 3],
       ![0, 0, 1, 3, 3],
       ![0, 0, 1, 3, 3],
       ![0, 0, 1, 3, 3]]]

/-- The base view (an element of `Fin 7`) for route `q` at phase `r`, before the `flip` adjustment made by `exactFive_pattern`. -/
def exactFive_baseView : Fin 3 → Fin 20 → Fin 7 :=
  ![![2, 4, 3, 6, 2, 4, 3, 6, 2, 4, 3, 6, 2, 4, 3, 6, 2, 4, 3, 6],
    ![2, 4, 6, 3, 3, 5, 6, 5, 3, 3, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 5, 4, 3, 5, 6, 5, 3, 3, 6, 5, 6, 3, 0, 0, 0, 0]]

/-- The base orientation (a `Bool`) for route `q` at phase `r`, before the adjustments made by `exactFive_orient`. -/
def exactFive_baseOrient : Fin 3 → Fin 20 → Bool :=
  ![![false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true],
    ![false, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    ![true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true]]

/-- The occupancy view for view code `v : Fin 7`, as a function of the offset `z : ZMod 5`: it returns `1` for exactly the offsets listed in the corresponding branch and `0` otherwise. -/
def exactFive_view : Fin 7 → ZMod 5 → ℕ :=
  ![fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0]

/-- The view code for route `q` at phase `r` under handedness `flip`: starting from `exactFive_baseView q r`, the codes `3` and `4` are swapped when `flip` is true, and the code is unchanged otherwise. -/
def exactFive_pattern (q : Fin 3) (flip : Bool) (r : Fin 20) : Fin 7 :=
  let v := exactFive_baseView q r
  if flip && v == 3 then 4 else if flip && v == 4 then 3 else v

def exactFive_orient (q : Fin 3) (flip isoBack : Bool) (r : Fin 20) : Bool :=
  let v := exactFive_baseView q r
  (exactFive_baseOrient q r != (flip && (v == 3 || v == 4))) != (isoBack && v == 2)

def exactFive_adj (q : Fin 3) (flip : Bool) : Move :=
  ![Move.stay, if flip then Move.bwd else Move.fwd, if flip then Move.fwd else Move.bwd] q

def exactFive_action (q : Fin 3) (flip isoBack : Bool) (v : Fin 7) : Move :=
  ![.fwd, .bwd, if isoBack then .bwd else .fwd,
    if flip then exactFive_adj q flip else .stay,
    if flip then .stay else exactFive_adj q flip, .bwd, .fwd] v

def exactFive_active (q : Fin 3) (r : Fin 20) : Fin 5 :=
  exactFive_order q ⟨r.val % 5, Nat.mod_lt _ (by decide)⟩

/-- Check only the specified finite routes, including the back edge of each
period. The other adjacent-view handedness reverses the frame at hole
neighbours, while the isolated view is invariant under frame reversal. -/
private theorem exactFive_check (q : Fin 3) (flip isoBack : Bool) :
    ∀ r : Fin 20, r.val < exactFive_prefix q + exactFive_period q →
    let c := exactFive_nodes q r
    let c' := exactFive_nodes q (exactFive_phase q (r.val + 1))
    let j := exactFive_active q r
    let o := exactFive_orient q flip isoBack r
    let v := exactFive_pattern q flip r
    (∀ z, (∃ l, c l = c j + sign o * z) ↔ exactFive_view v z = 1) ∧
    c' j = c j + sign o * (exactFive_action q flip isoBack v).delta ∧
    (∀ l, l ≠ j → c' l = c l) ∧
    (∃ l m, c l ≠ c m) := by
  fin_cases q <;> cases flip <;> cases isoBack <;> decide +kernel

private theorem exactFive_binary : ∀ v z, exactFive_view v z = 0 ∨ exactFive_view v z = 1 := by
  decide +kernel

private theorem exactFive_start (q : Fin 3) :
    exactFive_nodes q (exactFive_phase q 0) = ![0, 0, 1, 3, 3] := by
  fin_cases q <;> rfl

private theorem exactFive_labels {k : ℕ} (s : Fin k → ZMod 5)
    (hs : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3)
    (ha : count s 0 = 2) (hb : count s 1 = 1) (hc : count s 3 = 2) :
    ∃ label : Fin 5 ≃ Fin k, ∀ j, s (label j) = (![0, 0, 1, 3, 3] : Fin 5 → ZMod 5) j := by
  obtain ⟨a, a', haa', hA⟩ := Finset.card_eq_two.mp ha
  obtain ⟨b, hB⟩ := Finset.card_eq_one.mp hb
  obtain ⟨c, c', hcc', hC⟩ := Finset.card_eq_two.mp hc
  have hA' (j) : s j = 0 ↔ j = a ∨ j = a' := by
    simpa using Iff.of_eq (congrArg (fun S : Finset (Fin k) => j ∈ S) hA)
  have hB' (j) : s j = 1 ↔ j = b := by
    simpa using Iff.of_eq (congrArg (fun S : Finset (Fin k) => j ∈ S) hB)
  have hC' (j) : s j = 3 ↔ j = c ∨ j = c' := by
    simpa using Iff.of_eq (congrArg (fun S : Finset (Fin k) => j ∈ S) hC)
  let f : Fin 5 → Fin k := ![a, a', b, c, c']
  have hf (j : Fin 5) : s (f j) = (![0, 0, 1, 3, 3] : Fin 5 → ZMod 5) j := by
    fin_cases j
    exacts [(hA' a).2 (Or.inl rfl), (hA' a').2 (Or.inr rfl), (hB' b).2 rfl,
      (hC' c).2 (Or.inl rfl), (hC' c').2 (Or.inr rfl)]
  have hinj : Function.Injective f := by
    intro i j hij
    have hv := congrArg s hij
    rw [hf, hf] at hv
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (haa' hij).elim | exact (haa' hij.symm).elim |
      exact (hcc' hij).elim | exact (hcc' hij.symm).elim | exact (absurd hv (by decide))
  have hsurj : Function.Surjective f := by
    intro j
    rcases hs j with h | h | h
    · rcases (hA' j).1 h with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · obtain rfl := (hB' j).1 h
      exact ⟨2, rfl⟩
    · rcases (hC' j).1 h with rfl | rfl
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

theorem farCrossSmall_exactFive (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hadj : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (ha : (count (w.start alg.robots) 0) = 2)
    (hb : (count (w.start alg.robots) 1) = 1)
    (hcSmall : (count (w.start alg.robots) 3) = 2) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hnSize, start⟩
  change n = 5 at h5
  subst n
  obtain ⟨label, hlabel⟩ := exactFive_labels (start alg.robots) hn.1 ha hb hcSmall
  have hk : alg.robots = 5 := by
    simpa using (Fintype.card_congr label).symm
  have hkpos : 0 < alg.robots := by omega
  have hchoice : ∃ flip : Bool, alg.move 5 (exactFive_view (if flip then 4 else 3)) = .stay := by
    rcases hadj with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨flip, hstay⟩ := hchoice
  have hroute : ∃ q : Fin 3, alg.move 5 (exactFive_view (if flip then 3 else 4)) =
      exactFive_adj q flip := by
    cases flip
    · cases alg.move 5 (exactFive_view (if false then 3 else 4))
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · cases alg.move 5 (exactFive_view (if true then 3 else 4))
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
  obtain ⟨q, hroute⟩ := hroute
  have hiso : ∃ isoBack : Bool, alg.move 5 (exactFive_view 2) =
      (if isoBack then Move.bwd else Move.fwd) := by
    have h : alg.move 5 (exactFive_view 2) ≠ .stay := h3
    cases e : alg.move 5 (exactFive_view 2)
    · exact (h e).elim
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  obtain ⟨isoBack, hiso⟩ := hiso
  have hmove (v : Fin 7) : alg.move 5 (exactFive_view v) = exactFive_action q flip isoBack v := by
    cases flip <;> fin_cases v
    all_goals first | exact h1 | exact h2 | exact hiso | exact hstay | exact hroute | exact hF2 | exact hF3
  let π : Equiv.Perm (Fin alg.robots) := ((finCongr hk).trans (exactFive_perm q)).trans label
  let pos (t : ℕ) (j : Fin alg.robots) := exactFive_nodes q (exactFive_phase q t) (label.symm j)
  let orient (t : ℕ) (_ : Fin alg.robots) := exactFive_orient q flip isoBack (exactFive_phase q t)
  let active := cv_sched alg.robots hkpos π
  have hactive (t : ℕ) : active t = {label (exactFive_active q (exactFive_phase q t))} := by
    change ({label (exactFive_order q ((finCongr hk) ⟨t % alg.robots, Nat.mod_lt _ hkpos⟩))} :
      Set (Fin alg.robots)) = _
    unfold exactFive_active
    have hslot : (finCongr hk) ⟨t % alg.robots, Nat.mod_lt _ hkpos⟩ =
        ⟨(exactFive_phase q t).val % 5, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext
      change t % alg.robots = (exactFive_phase q t).val % 5
      rw [hk, exactFive_phase_slot]
    rw [hslot]
  have hcheck (t : ℕ) := exactFive_check q flip isoBack (exactFive_phase q t)
    (exactFive_index_bound q t)
  refine ⟨{ pos := pos, active := active, orient := orient, start := ?_,
            step_active := ?_, step_idle := ?_,
            sched := by rw [hs, ho]; exact cv_sched_ok alg.robots hkpos π },
    not_gathers_of_forall ?_⟩
  · funext j
    simpa [pos, exactFive_start] using (hlabel (label.symm j)).symm
  · intro t j hj
    change j ∈ active t at hj
    rw [hactive, Set.mem_singleton_iff] at hj
    subst j
    let r := exactFive_phase q t
    let a := exactFive_active q r
    let v := exactFive_pattern q flip r
    have hp : pos t (label a) = exactFive_nodes q r a := by simp [pos, r]
    have hv : view .none (pos t) (exactFive_nodes q r a) (orient t (label a)) =
        exactFive_view v := by
      refine (cv_view_of _ _ _ (fun z => exactFive_view v z = 1) (fun z => ?_)).trans ?_
      · rw [← (hcheck t).1 z]
        constructor
        · rintro ⟨l, hl⟩
          exact ⟨label.symm l, hl⟩
        · rintro ⟨l, hl⟩
          exact ⟨label l, by simpa [pos, r] using hl⟩
      · funext z
        rcases exactFive_binary v z with h | h <;> simp [h]
    rw [hm]
    unfold dest
    change pos (t + 1) (label a) = pos t (label a) + sign (orient t (label a)) *
      (alg.move 5 (view .none (pos t) (pos t (label a)) (orient t (label a)))).delta
    rw [hp, hv, hmove]
    simpa only [pos, orient, Equiv.symm_apply_apply, exactFive_phase_succ q t] using (hcheck t).2.1
  · intro t j hj
    change j ∉ active t at hj
    rw [hactive, Set.mem_singleton_iff] at hj
    have hj' : label.symm j ≠ exactFive_active q (exactFive_phase q t) := by
      intro h
      exact hj (by simpa using congrArg label h)
    simpa only [pos, exactFive_phase_succ q t] using (hcheck t).2.2.1 _ hj'
  · intro t hg
    obtain ⟨l, m, hlm⟩ := (hcheck t).2.2.2
    exact hlm (by simpa [pos] using hg (label l) (label m))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
