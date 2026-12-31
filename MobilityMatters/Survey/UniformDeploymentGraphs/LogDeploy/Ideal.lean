module

public import MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy.Defs

@[expose] public section

/-!
# `LogDeploy`: the ideal run, combinatorially

Pure lemmas about the ideal run defined in `LogDeploy/Defs.lean` (no execution, no queues):

* **Gaps** (`gap_pos`, `gap_le`, `add_gap_mem`, `not_mem_of_lt_gap`, `gap_eq_of_mem`,
  `gap_eq_n_iff`): `a ↦ a + gap A a` sends a node of `A` to the next node of `A`; it is
  injective on `A` (`gap_injOn`) and a single cycle (`closed_all`: a property of one node of `A`
  that the map preserves holds on all of `A`).
* **Active sets** (`act`, `finalLap`, `leaders`, `elimLap`): `act` is antitone, inside `H`,
  nonempty; before the last circuit at least one agent survives and at most half do
  (`card_act_succ`), so `2 ^ finalLap ≤ k` and `Σ_j |act j| ≤ 2 k`; the active circuits of an
  agent are exactly the circuits `≤ elimLap` (`mem_act_iff`).
* **The circuit fold** (`lapFold`): after a full circuit the record holds the agent's ID and
  decides exactly as `Identical` / `Survives` (`lapFold_own`, `lapFold_leader`, `lapFold_next`,
  `lapFold_follower`); every number in it stays `≤ n` (`lapFold_bounded`).  The proof is the
  invariant `FoldInv`.
* **Leaders and segments**: the leaders are evenly spaced (`card_leaders_mul_gap`) with equal
  segments (`card_leaders_mul_fol`); the inform walk (`tokCount_le_fol`, `tokCount_gap`); the
  decomposition of a follower home (`follower_decomp`); the message reaches the target
  (`add_stepsMsg`).
* **The final configuration** (`finalPos_injOn`, `uniformSet_finalPos`): the final nodes are
  distinct and evenly spread; their set is the set of places of `H` from one leader
  (`Places.uniformSet_image_place`).
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy

open MobilityMatters.Assemble.UniformDeployment (UniformSet)
open MobilityMatters.Survey.UniformDeploymentGraphs.Places (offs)

variable {n : ℕ} [NeZero n]

/-! ## Small facts about `ZMod n` -/

/-- Positivity of the ring size `n`, from the ambient `NeZero n` instance. -/
theorem n_pos' : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

omit [NeZero n] in
/-- A natural `d` strictly below `n` is represented by itself in `ZMod n`: its cast has
`ZMod.val` equal to `d` (no reduction modulo `n` occurs). -/
theorem natCast_val_lt {d : ℕ} (h : d < n) : ((d : ZMod n)).val = d := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

omit [NeZero n] in
/-- A natural `d` with `1 ≤ d < n` casts to a nonzero element of `ZMod n`: its value is
`d` by `natCast_val_lt`, hence not `0`. -/
theorem natCast_ne_zero_of_lt {d : ℕ} (h1 : 1 ≤ d) (h : d < n) : (d : ZMod n) ≠ 0 := by
  intro h0
  have := natCast_val_lt (n := n) h
  rw [h0, ZMod.val_zero] at this
  omega

/-- The forward representative of the difference `b - a` in `ZMod n` reaches `b` from `a`:
casting `(b - a).val` back to `ZMod n` recovers `b - a`, so `a` plus it is `b`. This
measures the clockwise distance from `a` to `b`. -/
theorem eq_add_val_sub (a b : ZMod n) : b = a + ((b - a).val : ZMod n) := by
  rw [ZMod.natCast_zmod_val]; ring

omit [NeZero n] in
/-- Casting naturals strictly below `n` into `ZMod n` is injective: equal casts have equal
`ZMod.val`s, which are `d` and `e` themselves by `natCast_val_lt`. -/
theorem natCast_inj_of_lt {d e : ℕ} (hd : d < n) (he : e < n) (h : (d : ZMod n) = e) :
    d = e := by
  have := congrArg ZMod.val h
  rwa [natCast_val_lt hd, natCast_val_lt he] at this

/-! ## Gaps -/

section Gap

variable {A : Finset (ZMod n)} {a : ZMod n} {d : ℕ}

omit [NeZero n] in
/-- The defining dichotomy for `gap A a`. Either some distance `d` with `1 ≤ d ≤ n` lands
`a + (d : ZMod n)` back in `A`, in which case `gap A a` is the least such `d` — hence
`1 ≤ gap A a ≤ n`, `a + (gap A a : ZMod n) ∈ A`, and no smaller positive distance lands
in `A` — or no such `d` exists, in which case `gap A a` is the fallback value `n`.
In particular the second case can occur only when `a ∉ A` (see `add_gap_mem`). -/
theorem gap_cases (A : Finset (ZMod n)) (a : ZMod n) :
    (1 ≤ gap A a ∧ gap A a ≤ n ∧ a + (gap A a : ZMod n) ∈ A ∧
      ∀ d, 1 ≤ d → d < gap A a → a + (d : ZMod n) ∉ A) ∨
    ((∀ d, 1 ≤ d → d ≤ n → a + (d : ZMod n) ∉ A) ∧ gap A a = n) := by
  unfold gap
  split_ifs with h
  · left
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
    exact ⟨h1, h2, h3, fun d hd1 hd hmem => Nat.find_min h hd ⟨hd1, by omega, hmem⟩⟩
  · right
    exact ⟨fun d h1 h2 hm => h ⟨d, h1, h2, hm⟩, rfl⟩

/-- The gap from `a` to the next node of `A` is at least `1`: in the first case of
`gap_cases` it is a least positive distance, and in the fallback case it is `n > 0`. -/
theorem gap_pos : 1 ≤ gap A a := by
  rcases gap_cases A a with ⟨h, -⟩ | ⟨-, h⟩
  · exact h
  · rw [h]; exact n_pos'

omit [NeZero n] in
/-- The gap from `a` to the next node of `A` is at most `n`: either it is a least distance
in `[1, n]` (first case of `gap_cases`), or it is the fallback value `n` itself. -/
theorem gap_le : gap A a ≤ n := by
  rcases gap_cases A a with ⟨-, h, -⟩ | ⟨-, h⟩
  · exact h
  · exact h.le

/-- Stepping from a node `a ∈ A` forward by its gap `gap A a` lands in `A`: the fallback
case `gap A a = n` would move by the whole ring back to `a`, contradicting that no
positive distance in `[1, n]` lands in `A`. So `a ↦ a + gap A a` maps `A` into itself. -/
theorem add_gap_mem (ha : a ∈ A) : a + (gap A a : ZMod n) ∈ A := by
  rcases gap_cases A a with ⟨-, -, h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd (by rw [ZMod.natCast_self, add_zero]; exact ha) (h n n_pos' le_rfl)

omit [NeZero n] in
/-- No positive distance `d` strictly below the gap lands in `A`: this is the minimality
part of `gap_cases` in the first case, and the absence of any such distance in the
fallback case, where `gap A a = n`. -/
theorem not_mem_of_lt_gap (hd1 : 1 ≤ d) (hd : d < gap A a) : a + (d : ZMod n) ∉ A := by
  rcases gap_cases A a with ⟨-, -, -, h⟩ | ⟨h, hg⟩
  · exact h d hd1 hd
  · exact h d hd1 (by omega)

omit [NeZero n] in
/-- Any positive distance `d` that lands back in `A` is at least the gap: otherwise
`not_mem_of_lt_gap` would rule out `a + (d : ZMod n) ∈ A`. Thus `gap A a` is a lower
bound for all hitting distances. -/
theorem gap_le_of_mem (hd1 : 1 ≤ d) (hmem : a + (d : ZMod n) ∈ A) : gap A a ≤ d := by
  by_contra h
  exact not_mem_of_lt_gap hd1 (by omega) hmem

/-- A positive distance `d` is the gap `gap A a` exactly when it is the least positive
distance landing in `A`: `gap_le_of_mem` gives `gap A a ≤ d`, and if the inequality were
strict, `add_gap_mem` would give a smaller hitting distance, contradicting minimality
`hmin`. The hypothesis `ha : a ∈ A` ensures the gap lands in `A`. -/
theorem gap_eq_of_mem (ha : a ∈ A) (hd1 : 1 ≤ d) (hmem : a + (d : ZMod n) ∈ A)
    (hmin : ∀ d', 1 ≤ d' → d' < d → a + (d' : ZMod n) ∉ A) : gap A a = d := by
  refine le_antisymm (gap_le_of_mem hd1 hmem) ?_
  by_contra h
  exact hmin _ gap_pos (by omega) (add_gap_mem ha)

/-- The gap is `n` exactly for a lone node. -/
theorem gap_eq_n_iff (ha : a ∈ A) : gap A a = n ↔ A = {a} := by
  constructor
  · intro hg
    ext b
    simp only [Finset.mem_singleton]
    refine ⟨fun hb => ?_, fun hb => hb ▸ ha⟩
    by_contra hne
    have hv : (b - a).val < n := ZMod.val_lt _
    have hv1 : 1 ≤ (b - a).val := by
      rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]; exact hne
    exact not_mem_of_lt_gap (A := A) (a := a) hv1 (by omega)
      (by rw [← eq_add_val_sub a b]; exact hb)
  · rintro rfl
    apply gap_eq_of_mem (Finset.mem_singleton_self a) n_pos'
    · simp
    · intro d' h1 h2 hm
      rw [Finset.mem_singleton, add_eq_left] at hm
      exact natCast_ne_zero_of_lt h1 h2 hm

/-- For the singleton `{a}`, the gap from `a` to the next node of the set is the whole ring `n`: no distance `1 ≤ d < n` returns to `a`, so `gap_eq_n_iff` gives `gap {a} a = n`. -/
theorem gap_singleton : gap ({a} : Finset (ZMod n)) a = n :=
  (gap_eq_n_iff (Finset.mem_singleton_self a)).2 rfl

/-- `a ↦ a + gap A a` is injective on `A`. -/
theorem gap_injOn {a b : ZMod n} (ha : a ∈ A) (hb : b ∈ A)
    (h : a + (gap A a : ZMod n) = b + (gap A b : ZMod n)) : a = b := by
  rcases lt_trichotomy (gap A a) (gap A b) with hlt | heq | hgt
  · exfalso
    have h1 := gap_pos (A := A) (a := a)
    apply not_mem_of_lt_gap (a := b) (A := A) (d := gap A b - gap A a) (by omega) (by omega)
    have : b + ((gap A b - gap A a : ℕ) : ZMod n) = a := by
      rw [Nat.cast_sub hlt.le]; linear_combination -h
    rw [this]; exact ha
  · rw [heq] at h; exact add_right_cancel h
  · exfalso
    have h1 := gap_pos (A := A) (a := b)
    apply not_mem_of_lt_gap (a := a) (A := A) (d := gap A a - gap A b) (by omega) (by omega)
    have : a + ((gap A a - gap A b : ℕ) : ZMod n) = b := by
      rw [Nat.cast_sub hgt.le]; linear_combination h
    rw [this]; exact hb

/-- **The next-node map is one cycle**: a property of one node of `A` that passes from each
node of `A` to the next one holds on all of `A`. -/
theorem closed_all {P : ZMod n → Prop} {x : ZMod n} (hx : x ∈ A) (hPx : P x)
    (hstep : ∀ a ∈ A, P a → P (a + (gap A a : ZMod n))) : ∀ y ∈ A, P y := by
  have key : ∀ e : ℕ, ∀ w ≤ e, x + (w : ZMod n) ∈ A → P (x + (w : ZMod n)) := by
    intro e
    induction e with
    | zero =>
      intro w hw _
      rw [Nat.le_zero.mp hw, Nat.cast_zero, add_zero]; exact hPx
    | succ e ih =>
      intro w hw hmem
      rcases Nat.lt_or_ge w (e + 1) with hlt | hge
      · exact ih w (by omega) hmem
      · obtain rfl : w = e + 1 := by omega
        set w₀ := Nat.findGreatest (fun w => x + (w : ZMod n) ∈ A) e with hw₀
        have hw₀e : w₀ ≤ e := Nat.findGreatest_le e
        have hw₀m : x + (w₀ : ZMod n) ∈ A :=
          Nat.findGreatest_spec (P := fun w => x + (w : ZMod n) ∈ A) (Nat.zero_le e)
            (by simpa using hx)
        have hgr : ∀ w', w₀ < w' → w' ≤ e → x + (w' : ZMod n) ∉ A :=
          fun w' h1 h2 => Nat.findGreatest_is_greatest h1 h2
        have hP0 := ih w₀ hw₀e hw₀m
        have hg : gap A (x + (w₀ : ZMod n)) = e + 1 - w₀ := by
          apply gap_eq_of_mem hw₀m (by omega)
          · rw [add_assoc, ← Nat.cast_add, show w₀ + (e + 1 - w₀) = e + 1 by omega]; exact hmem
          · intro d' h1 h2
            rw [add_assoc, ← Nat.cast_add]; exact hgr _ (by omega) (by omega)
        have := hstep _ hw₀m hP0
        rwa [hg, add_assoc, ← Nat.cast_add, show w₀ + (e + 1 - w₀) = e + 1 by omega] at this
  intro y hy
  have := key _ _ le_rfl (by rw [← eq_add_val_sub x y]; exact hy)
  rwa [← eq_add_val_sub x y] at this

end Gap

/-! ## The order of IDs -/

/-- `idLt x y` is `true` exactly when `x` precedes `y` in the lexicographic order on IDs `(distance, follower nodes)`, i.e. `toLex x < toLex y`. -/
theorem idLt_iff (x y : ℕ × ℕ) : idLt x y = true ↔ toLex x < toLex y := by
  simp [idLt, Prod.Lex.toLex_lt_toLex]

/-- `idLt x y` is `false` exactly when `x` does not precede `y` in the lexicographic order on IDs: `toLex y ≤ toLex x`, i.e. `y` is lexicographically at most `x`. -/
theorem idLt_false_iff (x y : ℕ × ℕ) : idLt x y = false ↔ toLex y ≤ toLex x := by
  rw [← not_lt, ← idLt_iff]; simp

/-! ## Survivors -/

section Survive

variable {H A : Finset (ZMod n)}

omit [NeZero n] in
/-- If `a ∈ A` survives, the next node `a + (gap A a : ZMod n)` does not: survival of the next node would require `idLt (ID H A a) (ID H A (a + gap A a)) = false` by its minimality clause applied to `a`, contradicting the second clause of `hs`, which says this `idLt` is `true`. -/
theorem survives_next_not {a : ZMod n} (ha : a ∈ A) (hs : Survives H A a) :
    ¬ Survives H A (a + (gap A a : ZMod n)) := by
  intro hs'
  have := hs'.1 a ha
  rw [hs.2] at this
  exact Bool.noConfusion this

/-- **At most half of the active nodes survive.** -/
theorem card_filter_survives (H A : Finset (ZMod n)) [DecidablePred (Survives H A)] :
    2 * (A.filter (Survives H A)).card ≤ A.card := by
  classical
  set S := A.filter (Survives H A) with hS
  have himg : (S.image fun a => a + (gap A a : ZMod n)).card = S.card :=
    Finset.card_image_of_injOn fun a ha b hb h =>
      gap_injOn (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 h
  have hdisj : Disjoint S (S.image fun a => a + (gap A a : ZMod n)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx'
    exact survives_next_not (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2
      (Finset.mem_filter.1 hx).2
  have hsub : S ∪ S.image (fun a => a + (gap A a : ZMod n)) ⊆ A := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_filter.1 hx).1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact add_gap_mem (Finset.mem_filter.1 ha).1
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, himg] at this
  omega

/-- **Some active node survives** when the IDs are not all equal. -/
theorem exists_survives (hA : A.Nonempty) (hI : ¬ Identical H A) : ∃ a ∈ A, Survives H A a := by
  obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image (fun a => toLex (ID H A a)) hA
  by_contra hno
  push Not at hno
  apply hI
  have hall : ∀ y ∈ A, ID H A y = ID H A a₀ := by
    apply closed_all (P := fun y => ID H A y = ID H A a₀) ha₀ rfl
    intro a ha hPa
    by_contra hne
    apply hno a ha
    refine ⟨fun b hb => ?_, ?_⟩
    · rw [idLt_false_iff, hPa]; exact hmin b hb
    · rw [idLt_iff, hPa]
      exact lt_of_le_of_ne (hmin _ (add_gap_mem ha)) (fun h => hne (toLex.injective h).symm)
  intro a ha b hb
  rw [hall a ha, hall b hb]

omit [NeZero n] in
/-- If `A` has at most one node, its IDs are vacuously identical: any two members `a, b ∈ A` must be equal by `Finset.card_le_one`, so `ID H A a = ID H A b`. -/
theorem identical_of_card_le_one (hA : A.card ≤ 1) : Identical H A := by
  intro a ha b hb
  rw [Finset.card_le_one.1 hA a ha b hb]

end Survive

/-! ## The active sets -/

section Act

variable {H : Finset (ZMod n)} {j j' : ℕ}

omit [NeZero n] in
/-- In circuit `0` every home is active: `act H 0 = H`, by the defining equation of `act`. -/
theorem act_zero (H : Finset (ZMod n)) : act H 0 = H := rfl

omit [NeZero n] in
/-- If the active nodes of circuit `j` all have the same ID (`Identical H (act H j)`), the next circuit keeps the same active set: `act H (j + 1) = act H j`, by the identical branch of the definition of `act`. -/
theorem act_succ_of_identical (hI : Identical H (act H j)) : act H (j + 1) = act H j := by
  rw [act, ite_eq_left hI]

open Classical in
omit [NeZero n] in
/-- If the active nodes of circuit `j` do not all have the same ID, the next circuit keeps exactly the survivors: `act H (j + 1)` is `act H j` filtered by `Survives H (act H j)`, by the non-identical branch of the definition of `act`. -/
theorem act_succ_of_not_identical (hI : ¬ Identical H (act H j)) :
    act H (j + 1) = (act H j).filter (Survives H (act H j)) := by
  rw [act, ite_eq_right hI]

omit [NeZero n] in
/-- The active set never grows from one circuit to the next: `act H (j + 1) ⊆ act H j`. In the identical case this is equality (`act_succ_of_identical`); otherwise it is a filter (`act_succ_of_not_identical`). -/
theorem act_succ_subset (H : Finset (ZMod n)) (j : ℕ) : act H (j + 1) ⊆ act H j := by
  classical
  by_cases hI : Identical H (act H j)
  · rw [act_succ_of_identical hI]
  · rw [act_succ_of_not_identical hI]; exact Finset.filter_subset _ _

omit [NeZero n] in
/-- `act H` is antitone in the circuit number: for `j ≤ j'`, `act H j' ⊆ act H j`, by induction on `j'` using `act_succ_subset` at each step. -/
theorem act_anti (H : Finset (ZMod n)) (h : j ≤ j') : act H j' ⊆ act H j := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ j' _ ih => exact (act_succ_subset H j').trans ih

omit [NeZero n] in
/-- Every circuit's active set is contained in the initial set of homes: `act H j ⊆ H`, by antitonicity (`act_anti`) with `0 ≤ j` and `act_zero`. -/
theorem act_subset (H : Finset (ZMod n)) (j : ℕ) : act H j ⊆ H :=
  act_anti H (Nat.zero_le j)

/-- If `H` is nonempty, then `act H j` is nonempty for every circuit `j`: circuit `0` is `H` itself, and a successor circuit either keeps the previous active set (identical IDs) or filters it by `Survives`, in which case `exists_survives` supplies a survivor. -/
theorem act_nonempty (hH : H.Nonempty) (j : ℕ) : (act H j).Nonempty := by
  classical
  induction j with
  | zero => exact hH
  | succ j ih =>
    by_cases hI : Identical H (act H j)
    · rw [act_succ_of_identical hI]; exact ih
    · rw [act_succ_of_not_identical hI]
      obtain ⟨a, ha, hs⟩ := exists_survives ih hI
      exact ⟨a, Finset.mem_filter.2 ⟨ha, hs⟩⟩

/-- If the active nodes of circuit `j` do not all have the same ID, the next circuit keeps exactly the survivors (`act_succ_of_not_identical`), so at most half remain: `2 * (act H (j + 1)).card ≤ (act H j).card`, by `card_filter_survives`. -/
theorem card_act_succ_of_not (hI : ¬ Identical H (act H j)) :
    2 * (act H (j + 1)).card ≤ (act H j).card := by
  classical
  rw [act_succ_of_not_identical hI]
  convert card_filter_survives H (act H j)

/-- If `H` is nonempty, some circuit has all its active nodes sharing one ID. Otherwise `card_act_succ_of_not` would halve the active set at every circuit, giving `2 ^ j * (act H j).card ≤ H.card` for all `j`, impossible at `j = H.card` since `act H H.card` is nonempty (`act_nonempty`) and `H.card < 2 ^ H.card`. -/
theorem exists_identical (hH : H.Nonempty) : ∃ j, Identical H (act H j) := by
  by_contra hno
  push Not at hno
  have hpow : ∀ j, 2 ^ j * (act H j).card ≤ H.card := by
    intro j
    induction j with
    | zero => simp [act_zero]
    | succ j ih =>
      have := card_act_succ_of_not (hno j)
      calc 2 ^ (j + 1) * (act H (j + 1)).card = 2 ^ j * (2 * (act H (j + 1)).card) := by ring
        _ ≤ 2 ^ j * (act H j).card := Nat.mul_le_mul_left _ this
        _ ≤ H.card := ih
  have h1 := hpow H.card
  have h2 : 1 ≤ (act H H.card).card := Finset.card_pos.2 (act_nonempty hH _)
  have h3 : H.card < 2 ^ H.card := Nat.lt_two_pow_self
  have : 2 ^ H.card * 1 ≤ 2 ^ H.card * (act H H.card).card := Nat.mul_le_mul_left _ h2
  omega

omit [NeZero n] in
/-- Assuming some circuit has identical IDs, `finalLap H` is the least such circuit: the active set at `finalLap H` is identical, and no circuit strictly before it is. This is `Nat.find_spec` and `Nat.find_min` for the defining `dite` of `finalLap`. -/
theorem finalLap_spec (hex : ∃ j, Identical H (act H j)) :
    Identical H (act H (finalLap H)) ∧ ∀ j < finalLap H, ¬ Identical H (act H j) := by
  classical
  unfold finalLap
  rw [dite_eq_left hex]
  exact ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

omit [NeZero n] in
/-- If no circuit has identical IDs, the defining `dite` of `finalLap` takes its fallback branch, so `finalLap H = 0`. -/
theorem finalLap_eq_zero (hex : ¬ ∃ j, Identical H (act H j)) : finalLap H = 0 := by
  unfold finalLap
  rw [dite_eq_right hex]

/-- If `H` is nonempty, the active set at the final lap is identical: `exists_identical` supplies a circuit with identical IDs, and `finalLap_spec` says `finalLap H` is one of them. -/
theorem identical_finalLap (hH : H.Nonempty) : Identical H (act H (finalLap H)) :=
  (finalLap_spec (exists_identical hH)).1

omit [NeZero n] in
/-- No circuit strictly before `finalLap H` has identical IDs: if such a circuit existed, `finalLap_spec` minimality rules this one out; if none exists at all, `finalLap H = 0` contradicts `j < finalLap H`. -/
theorem not_identical_of_lt (hj : j < finalLap H) : ¬ Identical H (act H j) := by
  by_cases hex : ∃ j, Identical H (act H j)
  · exact (finalLap_spec hex).2 j hj
  · rw [finalLap_eq_zero hex] at hj; omega

open Classical in
omit [NeZero n] in
/-- Before the final lap (`j < finalLap H`), the active nodes of circuit `j` are not all identical (`not_identical_of_lt`), so the next circuit keeps exactly the survivors: `act H (j + 1)` is `act H j` filtered by `Survives H (act H j)`. -/
theorem act_succ_of_lt (hj : j < finalLap H) :
    act H (j + 1) = (act H j).filter (Survives H (act H j)) :=
  act_succ_of_not_identical (not_identical_of_lt hj)

/-- **Halving**: before the last circuit, at most half of the active agents stay active. -/
theorem card_act_succ (_hH : H.Nonempty) (hj : j < finalLap H) :
    2 * (act H (j + 1)).card ≤ (act H j).card :=
  card_act_succ_of_not (not_identical_of_lt hj)

/-- Up to the final lap, the active set halves at each circuit (`card_act_succ_of_not` via `not_identical_of_lt`), so `2 ^ j * (act H j).card ≤ H.card` for every `j ≤ finalLap H`, by induction on `j` starting from `act H 0 = H`. -/
theorem pow_mul_card_act_le (hj : j ≤ finalLap H) : 2 ^ j * (act H j).card ≤ H.card := by
  induction j with
  | zero => simp [act_zero]
  | succ j ih =>
    have := card_act_succ_of_not (not_identical_of_lt (show j < finalLap H by omega))
    calc 2 ^ (j + 1) * (act H (j + 1)).card = 2 ^ j * (2 * (act H (j + 1)).card) := by ring
      _ ≤ 2 ^ j * (act H j).card := Nat.mul_le_mul_left _ this
      _ ≤ H.card := ih (by omega)

/-- **The number of circuits is logarithmic.** -/
theorem two_pow_finalLap_le (hH : H.Nonempty) : 2 ^ finalLap H ≤ H.card := by
  have h1 := pow_mul_card_act_le (H := H) le_rfl
  have h2 : 1 ≤ (act H (finalLap H)).card := Finset.card_pos.2 (act_nonempty hH _)
  have : 2 ^ finalLap H * 1 ≤ 2 ^ finalLap H * (act H (finalLap H)).card :=
    Nat.mul_le_mul_left _ h2
  omega

/-- **The circuits walk at most `2 k` circuits in all.** -/
theorem sum_card_act_le (_hH : H.Nonempty) :
    ∑ j ∈ Finset.range (finalLap H + 1), (act H j).card ≤ 2 * H.card := by
  have key : ∀ m ≤ finalLap H,
      ∑ j ∈ Finset.range (m + 1), (act H j).card + (act H m).card ≤ 2 * H.card := by
    intro m
    induction m with
    | zero => intro _; simp [act_zero]; omega
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := card_act_succ_of_not (not_identical_of_lt (show m < finalLap H by omega))
      rw [Finset.sum_range_succ]
      omega
  have := key _ le_rfl
  omega

omit [NeZero n] in
/-- `leaders H` is `act H (finalLap H)`, hence contained in the initial set of homes `H` by `act_subset`. -/
theorem leaders_subset : leaders H ⊆ H := act_subset H _

/-- `leaders H` is `act H (finalLap H)`, hence nonempty when `H` is nonempty, by `act_nonempty`. -/
theorem leaders_nonempty (hH : H.Nonempty) : (leaders H).Nonempty := act_nonempty hH _

/-- `leaders H` is `act H (finalLap H)`, whose IDs are all equal by `identical_finalLap` when `H` is nonempty. -/
theorem identical_leaders (hH : H.Nonempty) : Identical H (leaders H) := identical_finalLap hH

/-! ### The circuit in which an agent stops -/

omit [NeZero n] in
/-- Assuming `h` first drops out of the active set at some circuit `j + 1` with `j < finalLap H`, `elimLap H h` is the least such `j`: `h` is absent from `act H (elimLap H h + 1)`, `elimLap H h < finalLap H`, and `h` is present in `act H (j + 1)` for every `j < elimLap H h`. This is `Nat.find_spec` and `Nat.find_min` for the defining `dite` of `elimLap`. -/
theorem elimLap_spec {h : ZMod n} (hex : ∃ j, h ∉ act H (j + 1) ∧ j < finalLap H) :
    h ∉ act H (elimLap H h + 1) ∧ elimLap H h < finalLap H ∧
      ∀ j < elimLap H h, h ∈ act H (j + 1) := by
  unfold elimLap
  rw [dite_eq_left hex]
  refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj => ?_⟩
  have := Nat.find_min hex hj
  by_contra hm
  exact this ⟨hm, (Nat.lt_trans hj (Nat.find_spec hex).2)⟩

omit [NeZero n] in
/-- When `h` never drops out of the active set before the final lap — i.e. there is no circuit `j + 1` with `j < finalLap H` in which `h ∉ act H (j + 1)` — `elimLap H h` takes its fallback value `finalLap H`, the last circuit. -/
theorem elimLap_of_not {h : ZMod n} (hex : ¬ ∃ j, h ∉ act H (j + 1) ∧ j < finalLap H) :
    elimLap H h = finalLap H := by
  unfold elimLap
  rw [dite_eq_right hex]

omit [NeZero n] in
/-- The circuit in which `h` stops being active never exceeds the final lap: if `h` drops out early, `elimLap_spec` gives `elimLap H h < finalLap H`; otherwise `elimLap_of_not` gives equality. -/
theorem elimLap_le {h : ZMod n} : elimLap H h ≤ finalLap H := by
  by_cases hex : ∃ j, h ∉ act H (j + 1) ∧ j < finalLap H
  · exact (elimLap_spec hex).2.1.le
  · rw [elimLap_of_not hex]

omit [NeZero n] in
/-- **The active circuits of an agent** are the circuits up to `elimLap`. -/
theorem mem_act_iff {h : ZMod n} (hh : h ∈ H) (hj : j ≤ finalLap H) :
    h ∈ act H j ↔ j ≤ elimLap H h := by
  by_cases hex : ∃ j, h ∉ act H (j + 1) ∧ j < finalLap H
  · obtain ⟨hout, -, hin⟩ := elimLap_spec hex
    constructor
    · intro hm
      by_contra hlt
      exact hout (act_anti H (show elimLap H h + 1 ≤ j by omega) hm)
    · intro hle
      cases j with
      | zero => exact hh
      | succ j => exact hin j (by omega)
  · rw [elimLap_of_not hex]
    refine ⟨fun _ => hj, fun _ => ?_⟩
    cases j with
    | zero => exact hh
    | succ j =>
      by_contra hm
      exact hex ⟨j, hm, by omega⟩

omit [NeZero n] in
/-- A home `h ∈ H` that is not a leader stops being active strictly before the final lap: were `finalLap H ≤ elimLap H h`, `mem_act_iff` would put `h` in `act H (finalLap H)`, i.e. in `leaders H`, contradicting `hl`. -/
theorem elimLap_lt {h : ZMod n} (hh : h ∈ H) (hl : h ∉ leaders H) : elimLap H h < finalLap H := by
  have := mem_act_iff hh (le_refl (finalLap H))
  by_contra hle
  exact hl (this.2 (by omega))

omit [NeZero n] in
/-- A leader `h ∈ leaders H` stays active through the final lap (`mem_act_iff` gives `finalLap H ≤ elimLap H h`), and `elimLap_le` gives the reverse inequality, so `elimLap H h = finalLap H`. -/
theorem elimLap_leader {h : ZMod n} (hl : h ∈ leaders H) : elimLap H h = finalLap H :=
  le_antisymm elimLap_le ((mem_act_iff (leaders_subset hl) le_rfl).1 hl)

end Act

/-! ## Counting the homes met -/

section Tok

variable {H : Finset (ZMod n)} {a : ZMod n} {δ δ' r D : ℕ}

omit [NeZero n] in
/-- Casting naturals in `[1, n]` into `ZMod n` is injective: equal casts differ by a multiple of `n` (`ZMod.natCast_eq_natCast_iff'`), but two numbers in `[1, n]` congruent modulo `n` are equal (the boundary case `x = n` or `y = n` casts to `0`). The lower bound `1 ≤ x, y` excludes the identification of `0` with `n`. -/
theorem natCast_inj_Icc {x y : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (h : (x : ZMod n) = y) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rcases Nat.lt_or_ge x n with hx | hx <;> rcases Nat.lt_or_ge y n with hy | hy
  · rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  · rw [Nat.mod_eq_of_lt hx, show y = n by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt hy, show x = n by omega, Nat.mod_self] at h; omega
  · omega

omit [NeZero n] in
/-- `tokCount` filters the image in `ZMod n` of `[1, δ]`. -/
theorem tokCount_eq_image : tokCount H a δ =
    (((Finset.Icc 1 δ).image fun d : ℕ => (d : ZMod n)).filter fun x => a + x ∈ H).card := by
  unfold tokCount
  simp only [bind_pure_comp, Finset.fmap_def]
  congr
  exact Subsingleton.elim _ _

omit [NeZero n] in
/-- For `δ ≤ n` the image of `[1, δ]` has no repetition, and `tokCount` counts the distances
`d ∈ [1, δ]`. -/
theorem tokCount_eq_card (hδ : δ ≤ n) :
    tokCount H a δ = ((Finset.Icc 1 δ).filter fun d : ℕ => a + (d : ZMod n) ∈ H).card := by
  rw [tokCount_eq_image, Finset.filter_image, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx hy
  exact natCast_inj_Icc hx.1.1 (by omega) hy.1.1 (by omega) hxy

omit [NeZero n] in
/-- At distance `δ = 0` no positive distance has been walked, so `tokCount H a 0` counts no homes and is `0`. -/
theorem tokCount_zero (H : Finset (ZMod n)) (a : ZMod n) : tokCount H a 0 = 0 := by
  rw [tokCount_eq_card (Nat.zero_le n)]; simp

omit [NeZero n] in
/-- One more node walked (within one circuit: `δ + 1 ≤ n`). -/
theorem tokCount_succ (hδ : δ + 1 ≤ n) : tokCount H a (δ + 1) =
    tokCount H a δ + if a + ((δ + 1 : ℕ) : ZMod n) ∈ H then 1 else 0 := by
  rw [tokCount_eq_card hδ, tokCount_eq_card (by omega)]
  have hI : Finset.Icc 1 (δ + 1) = insert (δ + 1) (Finset.Icc 1 δ) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.filter_insert]
  by_cases hm : a + ((δ + 1 : ℕ) : ZMod n) ∈ H
  · simp only [hm, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
  · simp only [hm, ↓reduceIte, add_zero]

omit [NeZero n] in
/-- `tokCount H a δ`, the number of homes of `H` at distances `1, …, δ` from `a`, is monotone in `δ`: widening the window from `δ` to `δ' ≥ δ` only enlarges the set of distances counted. -/
theorem tokCount_mono (h : δ ≤ δ') : tokCount H a δ ≤ tokCount H a δ' := by
  rw [tokCount_eq_image, tokCount_eq_image]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.image_subset_image (Finset.Icc_subset_Icc le_rfl h)))

omit [NeZero n] in
/-- A discrete intermediate value: every rank `1 ≤ r ≤ tokCount H a D` is the rank of a home. -/
theorem exists_tokCount_eq (hD : D ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ tokCount H a D) :
    ∃ δ, 1 ≤ δ ∧ δ ≤ D ∧ a + (δ : ZMod n) ∈ H ∧ tokCount H a δ = r := by
  induction D with
  | zero => rw [tokCount_zero] at hr; omega
  | succ D ih =>
    by_cases hle : r ≤ tokCount H a D
    · obtain ⟨δ, h1, h2, h3, h4⟩ := ih (by omega) hle
      exact ⟨δ, h1, by omega, h3, h4⟩
    · rw [tokCount_succ hD] at hr
      by_cases hm : a + ((D + 1 : ℕ) : ZMod n) ∈ H
      · simp only [hm, ↓reduceIte] at hr
        refine ⟨D + 1, by omega, le_rfl, hm, ?_⟩
        rw [tokCount_succ hD]
        simp only [hm, ↓reduceIte]
        omega
      · simp only [hm, ↓reduceIte] at hr
        omega

omit [NeZero n] in
/-- Splitting off the starting node: `Places.winCount H a (δ + 1)` counts homes of `H` at offsets `0, …, δ` from `a`, so it is `1` (resp. `0`) for `a ∈ H` (resp. `a ∉ H`) plus `tokCount H a δ`, which counts the homes at distances `1, …, δ`. The hypothesis `δ + 1 ≤ n` keeps the window within one circuit, so no distance is counted twice. -/
theorem winCount_succ_eq (H : Finset (ZMod n)) (a : ZMod n) {δ : ℕ} (hδ : δ + 1 ≤ n) :
    Places.winCount H a (δ + 1) = (if a ∈ H then 1 else 0) + tokCount H a δ := by
  induction δ with
  | zero => rw [Nat.zero_add, Places.winCount_one, tokCount_zero, add_zero]
  | succ δ ih =>
    rw [Places.winCount_add H a (δ + 1) 1, ih (by omega), Places.winCount_one,
      tokCount_succ (δ := δ) (by omega)]
    ring

end Tok

/-! ## The circuit fold -/

section Fold

variable {H A : Finset (ZMod n)} {h : ZMod n}

omit [NeZero n] in
/-- One step of the circuit fold walks exactly one more edge: the `s` field (edges walked so far) increases by `1`, whatever the token (`tok`) and occupancy (`occ`) flags. -/
theorem lapStep_s (r : LapRec) (tok occ : Bool) : (lapStep n r tok occ).s = r.s + 1 := by
  unfold lapStep; split_ifs <;> rfl

omit [NeZero n] in
/-- After `s` steps of the circuit fold from `LapRec.fresh`, the `s` field of the record is exactly `s`: induction on `s` using `lapStep_s`. -/
theorem lapFold_s (s : ℕ) : (lapFold n H A h s).s = s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [lapFold, lapStep_s, ih]

/-- The numbers of the record stay below the number of edges walked. -/
def BInv (s : ℕ) (r : LapRec) : Prop :=
  r.s = s ∧ r.a ≤ s ∧ r.f + r.a ≤ s ∧ r.seg ≤ 2 ∧ r.own.1 ≤ s ∧ r.own.2 ≤ s ∧
    r.nxt.1 ≤ s ∧ r.nxt.2 ≤ s

omit [NeZero n] in
/-- One step of the circuit fold preserves the bound invariant `BInv`: from `BInv s r` (all recorded numbers `≤ s`, with `seg ≤ 2` and `f + a ≤ s`) one gets `BInv (s + 1) (lapStep n r tok occ)`, in every branch on `tok` and `occ`. -/
theorem bInv_step {s : ℕ} {r : LapRec} (hr : BInv s r) (tok occ : Bool) :
    BInv (s + 1) (lapStep n r tok occ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
  unfold lapStep
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

omit [NeZero n] in
/-- The circuit fold always satisfies the bound invariant `BInv`: it holds for the fresh record at `s = 0` and is preserved step by step by `bInv_step`. -/
theorem lapFold_bInv (s : ℕ) : BInv s (lapFold n H A h s) := by
  induction s with
  | zero => simp [BInv, lapFold, LapRec.fresh]
  | succ s ih => rw [lapFold]; exact bInv_step ih _ _

omit [NeZero n] in
/-- **The record of a circuit is bounded** by `n` (`seg` by `2`). -/
theorem lapFold_bounded {s : ℕ} (_hk : H.card ≤ n) (hs : s ≤ n) :
    (lapFold n H A h s).a ≤ n ∧ (lapFold n H A h s).f ≤ n ∧ (lapFold n H A h s).seg ≤ 2 ∧
      (lapFold n H A h s).own.1 ≤ n ∧ (lapFold n H A h s).own.2 ≤ n ∧
      (lapFold n H A h s).nxt.1 ≤ n ∧ (lapFold n H A h s).nxt.2 ≤ n := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8⟩ := lapFold_bInv (n := n) (H := H) (A := A) (h := h) s
  exact ⟨by omega, by omega, h4, by omega, by omega, by omega, by omega⟩

/-- **The invariant of the circuit fold** after `s` edges: `a` is the offset of the last active
node met (the home is active), `f` counts the homes after it, the closed segments are the IDs of
the active nodes at offsets `< a`. -/
structure FoldInv (H A : Finset (ZMod n)) (h : ZMod n) (s : ℕ) (r : LapRec) : Prop where
  hs : r.s = s
  ha : r.a ≤ s
  mem : h + (r.a : ZMod n) ∈ A
  none : ∀ d, r.a < d → d ≤ s → h + (d : ZMod n) ∉ A
  f : r.f = tokCount H (h + (r.a : ZMod n)) (s - r.a)
  seg : r.seg = if r.a = 0 then 0 else if r.a = gap A h then 1 else 2
  own : r.a ≠ 0 → r.own = ID H A h
  nxt : gap A h < r.a → r.nxt = ID H A (h + (gap A h : ZMod n))
  ident : r.ident = true ↔
    ∀ d < r.a, h + (d : ZMod n) ∈ A → ID H A (h + (d : ZMod n)) = ID H A h
  isMin : r.isMin = true ↔
    ∀ d < r.a, h + (d : ZMod n) ∈ A → idLt (ID H A (h + (d : ZMod n))) (ID H A h) = false

omit [NeZero n] in
/-- The invariant `FoldInv H A h 0 LapRec.fresh` holds at the start of a circuit, provided the home `h` is active (`hh : h ∈ A`). The fresh record has walked no edges and met no active node beyond the home, so each field of `FoldInv` is immediate: `a = 0`, `f = 0`, `seg = 0`, and `ident` and `isMin` are `true` vacuously. -/
theorem foldInv_zero (hh : h ∈ A) : FoldInv H A h 0 LapRec.fresh where
  hs := rfl
  ha := le_rfl
  mem := by simpa [LapRec.fresh] using hh
  none := fun d h1 h2 => by change 0 < d at h1; omega
  f := by simp [LapRec.fresh, tokCount_zero]
  seg := by simp [LapRec.fresh]
  own := fun h0 => (h0 rfl).elim
  nxt := fun h0 => by change gap A h < 0 at h0; omega
  ident := by simp [LapRec.fresh]
  isMin := by simp [LapRec.fresh]

omit [NeZero n] in
/-- Extending a property `Q` over the offsets seen so far. Given `hr : FoldInv H A h s r`, the statement `Q d` for every `d < r.a` with `h + (d : ZMod n) ∈ A`, together with `Q r.a`, is equivalent to `Q d` for every `d < s + 1` with `h + (d : ZMod n) ∈ A`: offsets strictly between `r.a` and `s + 1` are excluded by `hr.none`, and `r.a ≤ s` and `hr.mem` place `r.a` in the larger range. -/
theorem FoldInv.extend {s : ℕ} {r : LapRec} (hr : FoldInv H A h s r) (Q : ℕ → Prop) :
    ((∀ d < r.a, h + (d : ZMod n) ∈ A → Q d) ∧ Q r.a) ↔
      ∀ d < s + 1, h + (d : ZMod n) ∈ A → Q d := by
  constructor
  · rintro ⟨h1, h2⟩ d hd hm
    rcases lt_trichotomy d r.a with hlt | heq | hgt
    · exact h1 d hlt hm
    · rw [heq]; exact h2
    · exact absurd hm (hr.none d hgt (by omega))
  · intro H'
    exact ⟨fun d hd hm => H' d (by have := hr.ha; omega) hm, H' r.a (by have := hr.ha; omega) hr.mem⟩

/-- One step of the circuit fold preserves `FoldInv`. From `hr : FoldInv H A h s r`, with `hA : A ⊆ H`, `hh : h ∈ A` and `hsn : s + 1 ≤ n`, and with `htok` and `hocc` stating that `tok` and `occ` record whether the node at distance `s + 1` from `h` is in `H`, respectively in `H` but not in `A`, the record `lapStep n r tok occ` satisfies `FoldInv H A h (s + 1)`. -/
theorem foldInv_step (hA : A ⊆ H) (hh : h ∈ A) {s : ℕ} {r : LapRec} (hr : FoldInv H A h s r)
    (hsn : s + 1 ≤ n) {tok occ : Bool}
    (htok : tok = true ↔ h + ((s + 1 : ℕ) : ZMod n) ∈ H)
    (hocc : occ = true ↔ (h + ((s + 1 : ℕ) : ZMod n) ∈ H ∧ h + ((s + 1 : ℕ) : ZMod n) ∉ A)) :
    FoldInv H A h (s + 1) (lapStep n r tok occ) := by
  have hrs := hr.hs
  subst hrs
  have hra := hr.ha
  by_cases hvA : h + ((r.s + 1 : ℕ) : ZMod n) ∈ A
  · -- a segment closes
    have hc : r.s + 1 = n ∨ (tok = true ∧ occ = false) :=
      Or.inr ⟨htok.2 (hA hvA), Bool.eq_false_iff.2 fun ho => (hocc.1 ho).2 hvA⟩
    have hgapa : gap A (h + (r.a : ZMod n)) = r.s + 1 - r.a := by
      apply gap_eq_of_mem hr.mem (by omega)
      · rw [add_assoc, ← Nat.cast_add, show r.a + (r.s + 1 - r.a) = r.s + 1 by omega]; exact hvA
      · intro d' h1 h2
        rw [add_assoc, ← Nat.cast_add]; exact hr.none _ (by omega) (by omega)
    have hcur : ID H A (h + (r.a : ZMod n)) = (r.s + 1 - r.a, r.f) := by
      rw [ID, fol, hgapa, hr.f, show r.s + 1 - r.a - 1 = r.s - r.a by omega]
    have hgap0 : r.a = 0 → gap A h = r.s + 1 := fun h0 =>
      gap_eq_of_mem hh (by omega) hvA fun d' h1 h2 => hr.none d' (by omega) (by omega)
    have hgaple : r.a ≠ 0 → gap A h ≤ r.a := fun h0 => gap_le_of_mem (by omega) hr.mem
    have hseg := hr.seg
    have hX : (if r.seg = 0 then (r.s + 1 - r.a, r.f) else r.own) = ID H A h := by
      split_ifs with hs0
      · have h0 : r.a = 0 := by
          by_contra h0
          rw [ite_eq_right h0] at hseg
          split_ifs at hseg <;> omega
        rw [← hcur, h0, Nat.cast_zero, add_zero]
      · have h0 : r.a ≠ 0 := by
          intro h0; rw [ite_eq_left h0] at hseg; exact hs0 hseg
        exact hr.own h0
    unfold lapStep
    rw [ite_eq_left hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · omega
    · exact hvA
    · intro d h1 h2; omega
    · rw [Nat.sub_self, tokCount_zero]
    · rcases eq_or_ne r.a 0 with h0 | h0
      · rw [hseg, ite_eq_left h0, ite_eq_right (show r.s + 1 ≠ 0 by omega),
          ite_eq_left (hgap0 h0).symm]
        omega
      · have hle := hgaple h0
        rw [ite_eq_right (show r.s + 1 ≠ 0 by omega), ite_eq_right (show r.s + 1 ≠ gap A h by omega),
          hseg, ite_eq_right h0]
        split_ifs <;> rfl
    · intro _; exact hX
    · intro hlt
      rcases eq_or_ne r.a 0 with h0 | h0
      · have := hgap0 h0; omega
      · rcases eq_or_ne r.a (gap A h) with hg | hg
        · have hs1 : r.seg = 1 := by rw [hseg, ite_eq_right h0, ite_eq_left hg]
          rw [ite_eq_left hs1, ← hcur, hg]
        · have hs1 : r.seg ≠ 1 := by rw [hseg, ite_eq_right h0, ite_eq_right hg]; omega
          rw [ite_eq_right hs1]
          exact hr.nxt (lt_of_le_of_ne (hgaple h0) (Ne.symm hg))
    · rw [hX, ← hcur, Bool.and_eq_true, hr.ident, decide_eq_true_iff]
      exact hr.extend (fun d => ID H A (h + (d : ZMod n)) = ID H A h)
    · rw [hX, ← hcur, Bool.and_eq_true, hr.isMin, Bool.not_eq_true']
      exact hr.extend (fun d => idLt (ID H A (h + (d : ZMod n))) (ID H A h) = false)
  · -- no segment closes
    have hc : ¬ (r.s + 1 = n ∨ (tok = true ∧ occ = false)) := by
      rintro (h1 | ⟨h1, h2⟩)
      · apply hvA; rw [h1, ZMod.natCast_self, add_zero]; exact hh
      · apply hvA
        by_contra hnA
        have := hocc.2 ⟨htok.1 h1, hnA⟩
        rw [h2] at this; exact Bool.noConfusion this
    have hf : tokCount H (h + (r.a : ZMod n)) (r.s + 1 - r.a) =
        r.f + if h + ((r.s + 1 : ℕ) : ZMod n) ∈ H then 1 else 0 := by
      rw [show r.s + 1 - r.a = (r.s - r.a) + 1 by omega, tokCount_succ (by omega), ← hr.f, add_assoc,
        ← Nat.cast_add, show r.a + (r.s - r.a + 1) = r.s + 1 by omega]
    have hnone : ∀ d, r.a < d → d ≤ r.s + 1 → h + (d : ZMod n) ∉ A := by
      intro d h1 h2
      rcases Nat.lt_or_ge d (r.s + 1) with h3 | h3
      · exact hr.none d h1 (by omega)
      · obtain rfl : d = r.s + 1 := by omega
        exact hvA
    unfold lapStep
    rw [ite_eq_right hc]
    by_cases ht : tok = true
    · rw [ite_eq_left ht]
      refine ⟨rfl, Nat.le_succ_of_le hra, hr.mem, hnone, ?_, hr.seg, hr.own, hr.nxt, hr.ident, hr.isMin⟩
      dsimp only
      rw [hf, ite_eq_left (htok.1 ht)]
    · rw [ite_eq_right ht]
      refine ⟨rfl, Nat.le_succ_of_le hra, hr.mem, hnone, ?_, hr.seg, hr.own, hr.nxt, hr.ident, hr.isMin⟩
      dsimp only
      rw [hf, ite_eq_right (fun hm => ht (htok.2 hm)), add_zero]

/-- The fold `lapFold n H A h s` satisfies `FoldInv H A h s` for every `s ≤ n`, provided `hA : A ⊆ H` and `hh : h ∈ A`. This is induction on `s`: the base case is `foldInv_zero`, and the successor case is `foldInv_step`, using the defining equation of `lapFold`. -/
theorem foldInv_lapFold (hA : A ⊆ H) (hh : h ∈ A) :
    ∀ s ≤ n, FoldInv H A h s (lapFold n H A h s) := by
  intro s
  induction s with
  | zero => intro _; exact foldInv_zero hh
  | succ s ih =>
    intro hs
    rw [lapFold]
    exact foldInv_step hA hh (ih (by omega)) hs (by simp) (by simp)

/-- After a full circuit of `n` edges, the record `lapFold n H A h n` has `a = n`: the last active node met is at distance `n` from the home `h`, which is the home itself after the whole ring. This follows from `foldInv_lapFold` and its `none` field, using `hA : A ⊆ H` and `hh : h ∈ A`. -/
theorem lapFold_a (hA : A ⊆ H) (hh : h ∈ A) : (lapFold n H A h n).a = n := by
  have hr := foldInv_lapFold hA hh n le_rfl
  by_contra hne
  have := hr.none n (by have := hr.ha; omega) le_rfl
  rw [ZMod.natCast_self, add_zero] at this
  exact this hh

/-- A property `P` of nodes of `A` can be checked by offsets: `P b` for every `b ∈ A` is equivalent to `P (h + (d : ZMod n))` for every `d < n` with `h + (d : ZMod n) ∈ A`. Every `b ∈ A` is reached from `h` at the forward offset `(b - h).val`, and every such offset lands in `A` by hypothesis. -/
theorem forall_lt_n_iff {P : ZMod n → Prop} :
    (∀ d < n, h + (d : ZMod n) ∈ A → P (h + (d : ZMod n))) ↔ ∀ b ∈ A, P b := by
  constructor
  · intro H' b hb
    have := H' (b - h).val (ZMod.val_lt _) (by rw [← eq_add_val_sub h b]; exact hb)
    rwa [← eq_add_val_sub h b] at this
  · intro H' d _ hm
    exact H' _ hm

/-- After a full circuit the record holds the agent's own ID. -/
theorem lapFold_own (hA : A ⊆ H) (hh : h ∈ A) : (lapFold n H A h n).own = ID H A h :=
  (foldInv_lapFold hA hh n le_rfl).own (by rw [lapFold_a hA hh]; exact NeZero.ne n)

/-- After a full circuit, the record's `ident` flag is `true` exactly when `Identical H A`, i.e. all active nodes of `A` have the same `ID H A`. This is the `ident` field of `FoldInv` at `s = n` (via `foldInv_lapFold` and `lapFold_a`), reindexed over `A` by `forall_lt_n_iff`, using `hA : A ⊆ H` and `hh : h ∈ A`. -/
theorem lapFold_ident_iff (hA : A ⊆ H) (hh : h ∈ A) :
    (lapFold n H A h n).ident = true ↔ Identical H A := by
  rw [(foldInv_lapFold hA hh n le_rfl).ident, lapFold_a hA hh]
  rw [forall_lt_n_iff (P := fun b => ID H A b = ID H A h)]
  constructor
  · intro H' a ha b hb; rw [H' a ha, H' b hb]
  · intro hI b hb; exact hI b hb h hh

/-- After a full circuit, the record's `isMin` flag is `true` exactly when no active node of `A` has an `ID H A` strictly below `ID H A h` in the order `idLt`. This is the `isMin` field of `FoldInv` at `s = n` (via `foldInv_lapFold` and `lapFold_a`), reindexed over `A` by `forall_lt_n_iff`, using `hA : A ⊆ H` and `hh : h ∈ A`. -/
theorem lapFold_isMin_iff (hA : A ⊆ H) (hh : h ∈ A) :
    (lapFold n H A h n).isMin = true ↔ ∀ b ∈ A, idLt (ID H A b) (ID H A h) = false := by
  rw [(foldInv_lapFold hA hh n le_rfl).isMin, lapFold_a hA hh]
  exact forall_lt_n_iff (P := fun b => idLt (ID H A b) (ID H A h) = false)

/-- If `h ∈ A` and the IDs of `A` are not all identical (`¬ Identical H A`), then the gap from `h` to the next node of `A` is strictly below `n`: `gap A h = n` would force `A = {h}` by `gap_eq_n_iff`, whose single ID is trivially identical, contradicting `hI`. -/
theorem gap_lt_of_not_identical (hh : h ∈ A) (hI : ¬ Identical H A) : gap A h < n := by
  rcases lt_or_eq_of_le (gap_le (A := A) (a := h)) with hlt | heq
  · exact hlt
  · exfalso
    rw [gap_eq_n_iff hh] at heq
    exact hI (identical_of_card_le_one (by rw [heq, Finset.card_singleton]))

/-- After a full circuit, the record's `nxt` field is the ID of the next active node: `ID H A (h + (gap A h : ZMod n))`. This is the `nxt` field of `FoldInv` at `s = n`, applicable because `lapFold_a` gives `a = n` and `gap_lt_of_not_identical` gives `gap A h < n` from `hA : A ⊆ H`, `hh : h ∈ A` and `hI : ¬ Identical H A`. -/
theorem lapFold_nxt (hA : A ⊆ H) (hh : h ∈ A) (hI : ¬ Identical H A) :
    (lapFold n H A h n).nxt = ID H A (h + (gap A h : ZMod n)) :=
  (foldInv_lapFold hA hh n le_rfl).nxt (by rw [lapFold_a hA hh]; exact gap_lt_of_not_identical hh hI)

/-- **A circuit with identical IDs elects its active agents as leaders.** -/
theorem lapFold_leader (hA : A ⊆ H) (hh : h ∈ A) (hI : Identical H A) :
    decideLap (lapFold n H A h n) = .leader := by
  unfold decideLap
  rw [ite_eq_left ((lapFold_ident_iff hA hh).2 hI)]

/-- **A surviving agent goes on to the next circuit.** -/
theorem lapFold_next (hA : A ⊆ H) (hh : h ∈ A) (hI : ¬ Identical H A) (hS : Survives H A h) :
    decideLap (lapFold n H A h n) = .next := by
  unfold decideLap
  have hid : ¬ (lapFold n H A h n).ident = true := fun h' => hI ((lapFold_ident_iff hA hh).1 h')
  have hm : ((lapFold n H A h n).isMin && idLt (lapFold n H A h n).own (lapFold n H A h n).nxt)
      = true := by
    rw [Bool.and_eq_true, lapFold_isMin_iff hA hh, lapFold_own hA hh, lapFold_nxt hA hh hI]
    exact ⟨hS.1, hS.2⟩
  rw [ite_eq_right hid, ite_eq_left hm]

/-- **An agent that does not survive becomes a follower.** -/
theorem lapFold_follower (hA : A ⊆ H) (hh : h ∈ A) (hI : ¬ Identical H A)
    (hS : ¬ Survives H A h) : decideLap (lapFold n H A h n) = .follower := by
  unfold decideLap
  have hid : ¬ (lapFold n H A h n).ident = true := fun h' => hI ((lapFold_ident_iff hA hh).1 h')
  have hm : ¬ ((lapFold n H A h n).isMin && idLt (lapFold n H A h n).own (lapFold n H A h n).nxt)
      = true := by
    rw [Bool.and_eq_true, lapFold_isMin_iff hA hh, lapFold_own hA hh, lapFold_nxt hA hh hI]
    exact fun h' => hS ⟨h'.1, h'.2⟩
  rw [ite_eq_right hid, ite_eq_right hm]

end Fold

/-! ## Leaders and segments -/

section Leaders

variable {H : Finset (ZMod n)} {ℓ ℓ' ℓ₀ o : ZMod n} {δ : ℕ}

omit [NeZero n] in
/-- Membership of a leader gives nonemptiness of the home set: if `ℓ ∈ leaders H`, then `ℓ ∈ H` by `leaders_subset`, so `H` is nonempty, witnessed by `ℓ`. -/
theorem nonempty_of_mem_leaders (hℓ : ℓ ∈ leaders H) : H.Nonempty := ⟨ℓ, leaders_subset hℓ⟩

/-- All leaders have the same ID relative to the leader set: for `ℓ ∈ leaders H` and `ℓ' ∈ leaders H`, `ID H (leaders H) ℓ = ID H (leaders H) ℓ'`. This is `identical_leaders` applied with the nonemptiness supplied by `nonempty_of_mem_leaders`. -/
theorem ID_leaders_eq (hℓ : ℓ ∈ leaders H) (hℓ' : ℓ' ∈ leaders H) :
    ID H (leaders H) ℓ = ID H (leaders H) ℓ' :=
  identical_leaders (nonempty_of_mem_leaders hℓ) ℓ hℓ ℓ' hℓ'

/-- All leaders have the same gap. -/
theorem gap_leaders_eq (hℓ : ℓ ∈ leaders H) (hℓ' : ℓ' ∈ leaders H) :
    gap (leaders H) ℓ = gap (leaders H) ℓ' :=
  congrArg Prod.fst (ID_leaders_eq hℓ hℓ')

/-- All leaders have the same number of followers. -/
theorem fol_leaders_eq (hℓ : ℓ ∈ leaders H) (hℓ' : ℓ' ∈ leaders H) :
    fol H (leaders H) ℓ = fol H (leaders H) ℓ' :=
  congrArg Prod.snd (ID_leaders_eq hℓ hℓ')

theorem add_mul_gap_mem (hℓ : ℓ ∈ leaders H) (i : ℕ) :
    ℓ + ((i * gap (leaders H) ℓ : ℕ) : ZMod n) ∈ leaders H := by
  induction i with
  | zero => simpa using hℓ
  | succ i ih =>
    have := add_gap_mem ih
    rw [gap_leaders_eq ih hℓ, add_assoc, ← Nat.cast_add] at this
    rwa [add_mul, one_mul]

theorem gap_leaders_dvd (hℓ : ℓ ∈ leaders H) : gap (leaders H) ℓ ∣ n := by
  obtain ⟨g, hg⟩ : ∃ g, gap (leaders H) ℓ = g := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := hg ▸ gap_pos
  rw [hg]
  by_contra hnd
  have hr1 : 1 ≤ n % g := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hrg : n % g < g := Nat.mod_lt _ (by omega)
  have hx := add_mul_gap_mem hℓ (n / g)
  rw [hg] at hx
  have hgx : gap (leaders H) (ℓ + ((n / g * g : ℕ) : ZMod n)) = g :=
    (gap_leaders_eq hx hℓ).trans hg
  apply not_mem_of_lt_gap (A := leaders H) (a := ℓ + ((n / g * g : ℕ) : ZMod n)) hr1
    (by rw [hgx]; exact hrg)
  have hdm := Nat.div_add_mod n g
  rw [add_assoc, ← Nat.cast_add, show n / g * g + n % g = n by rw [mul_comm]; exact hdm,
    ZMod.natCast_self, add_zero]
  exact hℓ

/-- **The leaders are evenly spaced**: `ℓ, ℓ + g, ℓ + 2 g, …`. -/
theorem mem_leaders_iff (hℓ : ℓ ∈ leaders H) {y : ZMod n} :
    y ∈ leaders H ↔ ∃ i, i * gap (leaders H) ℓ < n ∧
      y = ℓ + ((i * gap (leaders H) ℓ : ℕ) : ZMod n) := by
  obtain ⟨g, hg⟩ : ∃ g, gap (leaders H) ℓ = g := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := hg ▸ gap_pos
  have hmem : ∀ i, ℓ + ((i * g : ℕ) : ZMod n) ∈ leaders H := fun i => hg ▸ add_mul_gap_mem hℓ i
  rw [hg]
  constructor
  · intro hy
    obtain ⟨e, he⟩ : ∃ e, (y - ℓ).val = e := ⟨_, rfl⟩
    have hen : e < n := he ▸ ZMod.val_lt _
    have hye : y = ℓ + (e : ZMod n) := by rw [← he]; exact eq_add_val_sub ℓ y
    have hdm := Nat.div_add_mod e g
    have hx := hmem (e / g)
    by_cases hr : e % g = 0
    · refine ⟨e / g, ?_, ?_⟩
      · rw [mul_comm]; omega
      · rw [hye, show e / g * g = e by rw [mul_comm]; omega]
    · exfalso
      have hgx : gap (leaders H) (ℓ + ((e / g * g : ℕ) : ZMod n)) = g :=
        (gap_leaders_eq hx hℓ).trans hg
      apply not_mem_of_lt_gap (A := leaders H) (a := ℓ + ((e / g * g : ℕ) : ZMod n))
        (d := e % g) (by omega) (by rw [hgx]; exact Nat.mod_lt _ (by omega))
      rw [add_assoc, ← Nat.cast_add, show e / g * g + e % g = e by rw [mul_comm]; exact hdm, ← hye]
      exact hy
  · rintro ⟨i, -, rfl⟩
    exact hmem i

theorem card_leaders_eq (hℓ : ℓ ∈ leaders H) : (leaders H).card = n / gap (leaders H) ℓ := by
  have hiff := fun y => mem_leaders_iff (H := H) hℓ (y := y)
  obtain ⟨g, hg⟩ : ∃ g, gap (leaders H) ℓ = g := ⟨_, rfl⟩
  have hg1 : 0 < g := hg ▸ gap_pos
  have hd : g ∣ n := hg ▸ gap_leaders_dvd hℓ
  have hlt : ∀ i, i < n / g ↔ i * g < n := fun i => by rw [Nat.lt_div_iff_mul_lt' hd, mul_comm]
  simp only [hg] at hiff
  have heq : leaders H = (Finset.range (n / g)).image fun i => ℓ + ((i * g : ℕ) : ZMod n) := by
    ext y
    rw [hiff, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_range.2 ((hlt i).2 hi), rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, (hlt i).1 (Finset.mem_range.1 hi), rfl⟩
  rw [hg, heq, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' := (hlt i).1 (by simpa using hi)
  have hj' := (hlt j).1 (by simpa using hj)
  have hij' : ℓ + ((i * g : ℕ) : ZMod n) = ℓ + ((j * g : ℕ) : ZMod n) := hij
  exact Nat.eq_of_mul_eq_mul_right hg1 (natCast_inj_of_lt hi' hj' (add_left_cancel hij'))

/-- **The leaders split the ring evenly**: `|L| · gap = n`. -/
theorem card_leaders_mul_gap (hℓ : ℓ ∈ leaders H) :
    (leaders H).card * gap (leaders H) ℓ = n := by
  rw [card_leaders_eq hℓ]
  exact Nat.div_mul_cancel (gap_leaders_dvd hℓ)

theorem winCount_gap {x : ZMod n} (hx : x ∈ leaders H) :
    Places.winCount H x (gap (leaders H) x) = fol H (leaders H) x + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, gap (leaders H) x = m + 1 :=
    ⟨gap (leaders H) x - 1, by have := gap_pos (A := leaders H) (a := x); omega⟩
  have hmn : m + 1 ≤ n := by rw [← hm]; exact gap_le
  unfold fol
  rw [hm, winCount_succ_eq H x hmn, Nat.add_sub_cancel, ite_eq_left (leaders_subset hx)]
  omega

/-- **The segments split the homes evenly**: `|L| · (followers + 1) = k`. -/
theorem card_leaders_mul_fol (hℓ : ℓ ∈ leaders H) :
    (leaders H).card * (fol H (leaders H) ℓ + 1) = H.card := by
  have hwin : ∀ i, Places.winCount H ℓ (i * gap (leaders H) ℓ) =
      i * (fol H (leaders H) ℓ + 1) := by
    intro i
    induction i with
    | zero => simp [Places.winCount]
    | succ i ih =>
      have hx := add_mul_gap_mem hℓ i
      rw [add_mul, one_mul, Places.winCount_add, ih]
      have := winCount_gap (H := H) hx
      rw [gap_leaders_eq hx hℓ, fol_leaders_eq hx hℓ] at this
      rw [this]
      ring
  have := hwin (leaders H).card
  rw [card_leaders_mul_gap hℓ, Places.winCount_full] at this
  exact this.symm

omit [NeZero n] in
/-- The inform walk meets at most the followers of the segment before the next base. -/
theorem tokCount_le_fol (_hℓ : ℓ ∈ leaders H) (hδ : δ < gap (leaders H) ℓ) :
    tokCount H ℓ δ ≤ fol H (leaders H) ℓ := by
  unfold fol
  exact tokCount_mono (by omega)

/-- The inform walk meets the next base as its `(followers + 1)`-th home. -/
theorem tokCount_gap (hℓ : ℓ ∈ leaders H) :
    tokCount H ℓ (gap (leaders H) ℓ) = fol H (leaders H) ℓ + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, gap (leaders H) ℓ = m + 1 :=
    ⟨gap (leaders H) ℓ - 1, by have := gap_pos (A := leaders H) (a := ℓ); omega⟩
  have hmn : m + 1 ≤ n := by rw [← hm]; exact gap_le
  have hmem := add_gap_mem hℓ
  rw [hm] at hmem
  unfold fol
  rw [hm, tokCount_succ hmn, Nat.add_sub_cancel, ite_eq_left (leaders_subset hmem)]

/-! ### The segment of a home -/

omit [NeZero n] in
theorem back_spec (hex : ∃ e, e < n ∧ o - (e : ZMod n) ∈ leaders H) :
    back H o < n ∧ o - (back H o : ZMod n) ∈ leaders H ∧
      ∀ e < back H o, o - (e : ZMod n) ∉ leaders H := by
  unfold back
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  exact ⟨h1, h2, fun e he hm => Nat.find_min hex he ⟨by omega, hm⟩⟩

theorem back_lt : back H o < n := by
  by_cases hex : ∃ e, e < n ∧ o - (e : ZMod n) ∈ leaders H
  · exact (back_spec hex).1
  · unfold back
    rw [dite_eq_right hex]
    exact n_pos'

theorem back_leader (hℓ : ℓ ∈ leaders H) : back H ℓ = 0 := by
  have hex : ∃ e, e < n ∧ ℓ - (e : ZMod n) ∈ leaders H := ⟨0, n_pos', by simpa using hℓ⟩
  by_contra hne
  exact (back_spec hex).2.2 0 (by omega) (by simpa using hℓ)

theorem leaderOf_leader (hℓ : ℓ ∈ leaders H) : leaderOf H ℓ = ℓ := by
  unfold leaderOf
  rw [back_leader hℓ, Nat.cast_zero, sub_zero]

omit [NeZero n] in
/-- **The homes of a segment**: at distance `δ ∈ [1, gap)` after the leader `ℓ`. -/
theorem leaderOf_of_lt (hℓ : ℓ ∈ leaders H) (_h1 : 1 ≤ δ) (hδ : δ < gap (leaders H) ℓ) :
    back H (ℓ + (δ : ZMod n)) = δ ∧ leaderOf H (ℓ + (δ : ZMod n)) = ℓ := by
  have hδn : δ < n := lt_of_lt_of_le hδ gap_le
  have hex : ∃ e, e < n ∧ ℓ + (δ : ZMod n) - (e : ZMod n) ∈ leaders H :=
    ⟨δ, hδn, by simpa using hℓ⟩
  obtain ⟨-, hb2, hb3⟩ := back_spec hex
  have hb : back H (ℓ + (δ : ZMod n)) = δ := by
    rcases lt_trichotomy (back H (ℓ + (δ : ZMod n))) δ with hlt | heq | hgt
    · exfalso
      have : ℓ + (δ : ZMod n) - (back H (ℓ + (δ : ZMod n)) : ZMod n) =
          ℓ + ((δ - back H (ℓ + (δ : ZMod n)) : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hlt.le]; ring
      rw [this] at hb2
      exact not_mem_of_lt_gap (by omega) (by omega) hb2
    · exact heq
    · exact (hb3 δ hgt (by simpa using hℓ)).elim
  refine ⟨hb, ?_⟩
  unfold leaderOf
  rw [hb]
  ring

/-- **The decomposition of a follower home**: its leader, then `back ∈ [1, gap)` edges. -/
theorem follower_decomp (ho : o ∈ H) (hno : o ∉ leaders H) :
    leaderOf H o ∈ leaders H ∧ 1 ≤ back H o ∧ back H o < gap (leaders H) (leaderOf H o) ∧
      leaderOf H o + (back H o : ZMod n) = o := by
  obtain ⟨ℓ', hℓ'⟩ := leaders_nonempty ⟨o, ho⟩
  have hex : ∃ e, e < n ∧ o - (e : ZMod n) ∈ leaders H :=
    ⟨(o - ℓ').val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val, sub_sub_cancel]; exact hℓ'⟩
  obtain ⟨-, hb2, hb3⟩ := back_spec hex
  have hL : leaderOf H o ∈ leaders H := hb2
  have hlo : leaderOf H o = o - (back H o : ZMod n) := rfl
  have hb0 : 1 ≤ back H o := by
    by_contra h0
    rw [show back H o = 0 by omega, Nat.cast_zero, sub_zero] at hb2
    exact hno hb2
  have hbg : back H o < gap (leaders H) (leaderOf H o) := by
    by_contra hge
    push Not at hge
    have hm := add_gap_mem hL
    apply hb3 (back H o - gap (leaders H) (leaderOf H o))
      (by have := gap_pos (A := leaders H) (a := leaderOf H o); omega)
    rw [Nat.cast_sub hge]
    convert hm using 1
    rw [hlo]
    ring
  exact ⟨hL, hb0, hbg, by rw [hlo]; ring⟩

/-! ### Messages and final nodes -/

theorem stepsMsg_lt {k t δ : ℕ} : stepsMsg n k t δ < n := Nat.mod_lt _ n_pos'

/-- **The message reaches the target**: `stepsMsg` edges from the home lead to the target. -/
theorem add_stepsMsg (_ho : o ∈ H) (_hno : o ∉ leaders H) :
    o + (stepsMsg n H.card (rankOf H o) (back H o) : ZMod n) = target H o := by
  have hb : back H o < n := back_lt
  unfold stepsMsg target
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
  unfold leaderOf
  ring

omit [NeZero n] in
theorem finalPos_leader (hℓ : ℓ ∈ leaders H) :
    finalPos H ℓ = ℓ + (gap (leaders H) ℓ : ZMod n) := by
  unfold finalPos
  rw [ite_eq_left hℓ]

omit [NeZero n] in
theorem finalPos_follower (hno : o ∉ leaders H) : finalPos H o = target H o := by
  unfold finalPos
  rw [ite_eq_right hno]

/-- Every place `ℓ₀ + ⌊m n / k⌋` (`m < k`) is the final node of some agent. -/
theorem offs_mem_image (hℓ₀ : ℓ₀ ∈ leaders H) {m : ℕ} (hm : m < H.card) :
    ℓ₀ + ((offs n H.card m : ℕ) : ZMod n) ∈ H.image (finalPos H) := by
  have hgn := card_leaders_mul_gap hℓ₀
  have hfk := card_leaders_mul_fol hℓ₀
  obtain ⟨b, hb⟩ : ∃ b, (leaders H).card = b := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, gap (leaders H) ℓ₀ = g := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, fol H (leaders H) ℓ₀ = f := ⟨_, rfl⟩
  rw [hb, hg] at hgn
  rw [hb, hf] at hfk
  have hkpos : 0 < H.card := by omega
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, zero_mul] at hfk; omega
    · exact h0
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hkey : (f + 1) * n = g * H.card := by
    have : (f + 1) * ((b' + 1) * g) = g * ((b' + 1) * (f + 1)) := by ring
    rw [hgn, hfk] at this
    exact this
  have hoffs : ∀ i r, offs n H.card (i * (f + 1) + r) = i * g + offs n H.card r := by
    intro i r
    unfold offs
    have : (i * (f + 1) + r) * n = r * n + H.card * (i * g) := by
      calc (i * (f + 1) + r) * n = i * ((f + 1) * n) + r * n := by ring
        _ = r * n + H.card * (i * g) := by rw [hkey]; ring
    rw [this, Nat.add_mul_div_left _ _ hkpos]
    ring
  have hL : ∀ i, ℓ₀ + ((i * g : ℕ) : ZMod n) ∈ leaders H := fun i => hg ▸ add_mul_gap_mem hℓ₀ i
  have hgL : ∀ i, gap (leaders H) (ℓ₀ + ((i * g : ℕ) : ZMod n)) = g :=
    fun i => (gap_leaders_eq (hL i) hℓ₀).trans hg
  have hfL : ∀ i, fol H (leaders H) (ℓ₀ + ((i * g : ℕ) : ZMod n)) = f :=
    fun i => (fol_leaders_eq (hL i) hℓ₀).trans hf
  have hdm := Nat.div_add_mod m (f + 1)
  obtain ⟨i, hi⟩ : ∃ i, m / (f + 1) = i := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, m % (f + 1) = r := ⟨_, rfl⟩
  rw [hi, hr] at hdm
  have hrf : r < f + 1 := hr ▸ Nat.mod_lt _ (by omega)
  have hm' : m = i * (f + 1) + r := by rw [← hdm]; ring
  have hib : i < b' + 1 := by
    by_contra hbi
    push Not at hbi
    have : (b' + 1) * (f + 1) ≤ i * (f + 1) := Nat.mul_le_mul_right _ hbi
    omega
  rw [hm', hoffs]
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · -- the place of a base: the final node of the leader before it
    subst hr0
    have h0 : offs n H.card 0 = 0 := by simp [offs]
    rw [h0, add_zero]
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      refine Finset.mem_image.2 ⟨ℓ₀ + ((b' * g : ℕ) : ZMod n), leaders_subset (hL _), ?_⟩
      rw [finalPos_leader (hL _), hgL, add_assoc, ← Nat.cast_add,
        show b' * g + g = n by rw [← hgn]; ring, ZMod.natCast_self, zero_mul, Nat.cast_zero]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      refine Finset.mem_image.2 ⟨ℓ₀ + ((i' * g : ℕ) : ZMod n), leaders_subset (hL _), ?_⟩
      rw [finalPos_leader (hL _), hgL, add_assoc, ← Nat.cast_add, add_mul, one_mul]
  · -- the place of a follower of rank `r` of the leader `ℓ₀ + i g`
    have hgn' : g ≤ n := by rw [← hg]; exact gap_le
    have hrf' : r ≤ tokCount H (ℓ₀ + ((i * g : ℕ) : ZMod n)) (g - 1) := by
      have := hfL i
      unfold fol at this
      rw [hgL] at this
      omega
    obtain ⟨δ, hδ1, hδg, hδH, hδr⟩ := exists_tokCount_eq (by omega) hr0 hrf'
    have hg1 : 1 ≤ g := by rw [← hg]; exact gap_pos
    have hδgap : δ < gap (leaders H) (ℓ₀ + ((i * g : ℕ) : ZMod n)) := by rw [hgL]; omega
    have hno : ℓ₀ + ((i * g : ℕ) : ZMod n) + (δ : ZMod n) ∉ leaders H :=
      not_mem_of_lt_gap hδ1 hδgap
    obtain ⟨hback, hlead⟩ := leaderOf_of_lt (hL i) hδ1 hδgap
    refine Finset.mem_image.2 ⟨_, hδH, ?_⟩
    rw [finalPos_follower hno]
    unfold target rankOf
    rw [hlead, hback, hδr, Nat.cast_add, add_assoc]

/-- **The final configuration is evenly spread**: it is the set of places of `H` from one
leader. -/
theorem uniformSet_finalPos (hH : H.Nonempty) (hk : H.card ≤ n) :
    UniformSet n H.card (H.image (finalPos H)) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := leaders_nonempty hH
  have hkpos : 0 < H.card := Finset.card_pos.2 hH
  have hU := Places.uniformSet_image_place H hkpos hk ℓ₀
  have hT : H.image (Places.place H ℓ₀) =
      (Finset.range H.card).image fun m => ℓ₀ + ((offs n H.card m : ℕ) : ZMod n) := by
    rw [← Places.image_rank H ℓ₀, Finset.image_image]
    rfl
  have hsub : ((Finset.range H.card).image fun m => ℓ₀ + ((offs n H.card m : ℕ) : ZMod n)) ⊆
      H.image (finalPos H) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    exact offs_mem_image hℓ₀ (Finset.mem_range.1 hm)
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [← hT, hU.1]; exact Finset.card_image_le)
  rw [← heq, ← hT]
  exact hU

/-- **The final nodes are distinct.** -/
theorem finalPos_injOn (hH : H.Nonempty) (hk : H.card ≤ n) : Set.InjOn (finalPos H) H :=
  Finset.card_image_iff.1 (uniformSet_finalPos hH hk).1

end Leaders

end MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy
