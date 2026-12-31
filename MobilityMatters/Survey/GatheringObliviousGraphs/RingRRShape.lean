module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCheck

@[expose] public section

/-!
# GATHERRING, part 4d: from the predicates of Table I to the shapes (12 Nov 2026)

The assembly starts from an arbitrary configuration and the task its predicates select; the
lemmas of parts 1–3 take witnesses (integer offsets).  This file builds them:

* every empty node lies in a hole (`empty_in_hole`): the maximal run of empty nodes around it;
* one hole gives one island (`island_of_oneHole`): the offsets from the first node after the hole.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRShape

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCyc
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRRule

/-! ## 1. Every empty node lies in a hole -/

theorem natCast_sub_cast {n : ℕ} (a b : ℕ) (h : b ≤ a) :
    ((a - b : ℕ) : ZMod n) = (a : ZMod n) - (b : ZMod n) := by
  rw [Nat.cast_sub h]

open Classical in
/-- **Every empty node lies in a hole** (when some node is occupied). -/
theorem empty_in_hole {n : ℕ} [NeZero n] (A : ZMod n → Prop) (z : ZMod n) (hz : A z) (y : ZMod n)
    (hy : ¬ A y) : ∃ x len, HoleA A x len ∧ ∃ m, m < len ∧ x + (m : ZMod n) = y := by
  have hzy : z ≠ y := fun h => hy (h ▸ hz)
  have hb : ∃ i : ℕ, 1 ≤ i ∧ A (y - i) := by
    refine ⟨(y - z).val, ?_, ?_⟩
    · by_contra h
      have : (y - z).val = 0 := by omega
      rw [ZMod.val_eq_zero] at this
      exact hzy (by linear_combination -this)
    · rw [ZMod.natCast_zmod_val]; simpa using hz
  have hf : ∃ j : ℕ, 1 ≤ j ∧ A (y + j) := by
    refine ⟨(z - y).val, ?_, ?_⟩
    · by_contra h
      have : (z - y).val = 0 := by omega
      rw [ZMod.val_eq_zero] at this
      exact hzy (by linear_combination this)
    · rw [ZMod.natCast_zmod_val]; simpa using hz
  set i := Nat.find hb with hi
  set j := Nat.find hf with hj
  have hi1 : 1 ≤ i ∧ A (y - i) := Nat.find_spec hb
  have hj1 : 1 ≤ j ∧ A (y + j) := Nat.find_spec hf
  have himin : ∀ u : ℕ, 1 ≤ u → u < i → ¬ A (y - u) := fun u h1 h2 hA =>
    Nat.find_min hb h2 ⟨h1, hA⟩
  have hjmin : ∀ u : ℕ, 1 ≤ u → u < j → ¬ A (y + u) := fun u h1 h2 hA =>
    Nat.find_min hf h2 ⟨h1, hA⟩
  -- the run from `y − i + 1` to `y + j − 1`
  have hempty : ∀ m : ℕ, m < i + j - 1 → ¬ A (y - i + 1 + (m : ZMod n)) := by
    intro m hm
    by_cases hmi : m + 1 < i
    · have := himin (i - 1 - m) (by omega) (by omega)
      convert this using 2
      rw [natCast_sub_cast _ _ (by omega), natCast_sub_cast _ _ (by omega)]; push_cast; ring
    · by_cases hme : m + 1 = i
      · convert hy using 2
        rw [show (m : ZMod n) = (i : ZMod n) - 1 by rw [← hme]; push_cast; ring]; ring
      · have := hjmin (m + 1 - i) (by omega) (by omega)
        convert this using 2
        rw [natCast_sub_cast _ _ (by omega)]; push_cast; ring
  refine ⟨y - i + 1, i + j - 1, ⟨by omega, ?_, ?_, ?_, hempty⟩, i - 1, by omega, ?_⟩
  · by_contra hlen
    push Not at hlen
    apply hempty (z - (y - i + 1)).val (lt_of_lt_of_le (ZMod.val_lt _) hlen)
    rw [ZMod.natCast_zmod_val]; simpa using hz
  · rw [show y - (i : ZMod n) + 1 - 1 = y - i by ring]; exact hi1.2
  · rw [show y - (i : ZMod n) + 1 + ((i + j - 1 : ℕ) : ZMod n) = y + j by
      rw [natCast_sub_cast _ _ (by omega)]; push_cast; ring]
    exact hj1.2
  · rw [natCast_sub_cast _ _ (by omega)]; push_cast; ring

/-! ## 2. One hole: one island -/

/-- **One hole gives one island**: with the offsets from the node after the hole, the occupied
nodes are exactly `[0, n − h − 1]`. -/
theorem island_of_oneHole {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (hk : 0 < k) (x : ZMod n)
    (h : ℕ) (hx : HoleA (OccC c) x h) (hu : ∀ y l, HoleA (OccC c) y l → y = x) :
    ∃ D : Fin k → ℤ, (∀ i, c i = (x + (h : ZMod n)) + (D i : ZMod n)) ∧
      RingRRIsland.IslI D 0 ((n : ℤ) - h - 1) := by
  have hhn : h < n := hx.2.1
  have h1 : 1 ≤ h := hx.1
  set b₀ := x + (h : ZMod n)
  -- the empty nodes are the hole
  have hin : ∀ y, ¬ OccC c y → ∃ m, m < h ∧ x + (m : ZMod n) = y := by
    intro y hy
    obtain ⟨x', l', hh, m, hm, hxy⟩ := empty_in_hole (OccC c) (c ⟨0, hk⟩) ⟨_, rfl⟩ y hy
    have := hu _ _ hh
    subst this
    rw [holeA_len_unique hh hx] at hm
    exact ⟨m, hm, hxy⟩
  have hval : ∀ v : ℕ, v < n → (∃ m, m < h ∧ x + (m : ZMod n) = b₀ + (v : ZMod n)) → n - h ≤ v := by
    rintro v hv ⟨m, hm, he⟩
    by_contra hlt
    have : ((m : ℕ) : ZMod n) = ((h + v : ℕ) : ZMod n) := by
      push_cast; linear_combination he
    have := congrArg ZMod.val this
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine ⟨fun i => ((c i - b₀).val : ℤ), fun i => ?_, ⟨fun i => ?_, fun d hd1 hd2 => ?_⟩⟩
  · push_cast; rw [ZMod.natCast_zmod_val]; ring
  · refine ⟨by positivity, ?_⟩
    by_contra hc
    push Not at hc
    have hv := ZMod.val_lt (c i - b₀)
    -- the node `c i` would be in the hole
    apply hx.2.2.2.2 ((c i - b₀).val + h - n) (by omega)
    refine ⟨i, ?_⟩
    rw [natCast_sub_cast _ _ (by omega)]; push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val]; simp only [b₀]; ring
  · have hocc : OccC c (b₀ + ((d.toNat : ℕ) : ZMod n)) := by
      by_contra hno
      have := hval d.toNat (by omega) (hin _ hno)
      omega
    obtain ⟨i, hi⟩ := hocc
    refine ⟨i, ?_⟩
    show (((c i - b₀).val : ℕ) : ℤ) = d
    rw [hi, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## 3. Two holes -/

theorem natCast_inj_lt' {n : ℕ} [NeZero n] {v w : ℕ} (hv : v < n) (hw : w < n)
    (h : (v : ZMod n) = (w : ZMod n)) : v = w := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at this

/-- **Two holes, in the window after the second one**: the first hole lies strictly inside. -/
theorem two_holes_shape {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (hk : 0 < k) (x₁ x₂ : ZMod n)
    (l₁ l₂ : ℕ) (h₁ : HoleA (OccC c) x₁ l₁) (h₂ : HoleA (OccC c) x₂ l₂) (hne : x₁ ≠ x₂)
    (hu : ∀ y l, HoleA (OccC c) y l → y = x₁ ∨ y = x₂) :
    1 ≤ (x₁ - (x₂ + (l₂ : ZMod n))).val ∧
      (x₁ - (x₂ + (l₂ : ZMod n))).val + l₁ + 1 ≤ n - l₂ ∧
      ∀ v : ℕ, v < n → (OccC c ((x₂ + (l₂ : ZMod n)) + (v : ZMod n)) ↔
        (v < n - l₂ ∧ ¬ ((x₁ - (x₂ + (l₂ : ZMod n))).val ≤ v ∧
          v < (x₁ - (x₂ + (l₂ : ZMod n))).val + l₁))) := by
  set b₀ := x₂ + (l₂ : ZMod n) with hb₀
  set p := (x₁ - b₀).val with hp
  have hl2 := h₂.2.1
  have hl1 := h₁.2.1
  have hpn : p < n := ZMod.val_lt _
  have hx1 : x₁ = b₀ + (p : ZMod n) := by rw [hp, ZMod.natCast_zmod_val]; ring
  have hb0 : OccC c b₀ := h₂.2.2.2.1
  -- the second hole, in the window
  have hA : ∀ v : ℕ, v < n → n - l₂ ≤ v → ¬ OccC c (b₀ + (v : ZMod n)) := by
    intro v hv hv2
    have := h₂.2.2.2.2 (v - (n - l₂)) (by omega)
    convert this using 2
    rw [natCast_sub_cast _ _ (by omega), natCast_sub_cast _ _ (by omega), ZMod.natCast_self, hb₀]
    ring
  have hp1 : 1 ≤ p := by
    by_contra h0
    have : p = 0 := by omega
    apply h₁.2.2.2.2 0 h₁.1
    rw [hx1, this]; simpa using hb0
  -- the first hole starts before the second
  have hpq : p ≤ n - l₂ - 1 := by
    by_contra hc
    push Not at hc
    by_cases he : p = n - l₂
    · apply hne
      rw [hx1, he, natCast_sub_cast _ _ (by omega), ZMod.natCast_self, hb₀]; ring
    · have hocc : OccC c (b₀ + ((p - 1 : ℕ) : ZMod n)) := by
        have := h₁.2.2.1
        rw [hx1] at this
        convert this using 2
        rw [natCast_sub_cast _ _ (by omega)]; ring
      exact hA (p - 1) (by omega) (by omega) hocc
  -- and ends before it
  have hend : p + l₁ + 1 ≤ n - l₂ := by
    by_contra hc
    push Not at hc
    have hq : OccC c (b₀ + ((n - l₂ - 1 : ℕ) : ZMod n)) := by
      have := h₂.2.2.1
      convert this using 2
      rw [natCast_sub_cast _ _ (by omega), natCast_sub_cast _ _ (by omega), ZMod.natCast_self, hb₀]
      push_cast; ring
    apply h₁.2.2.2.2 (n - l₂ - 1 - p) (by omega)
    rw [hx1, show b₀ + (p : ZMod n) + ((n - l₂ - 1 - p : ℕ) : ZMod n) =
      b₀ + ((n - l₂ - 1 : ℕ) : ZMod n) by
        rw [natCast_sub_cast (n - l₂ - 1) p (by omega)]; ring]
    exact hq
  refine ⟨hp1, hend, fun v hv => ⟨fun ho => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩⟩
  · by_contra h; exact hA v hv (by omega) ho
  · rintro ⟨h1, h2⟩
    apply h₁.2.2.2.2 (v - p) (by omega)
    rw [hx1, show b₀ + (p : ZMod n) + ((v - p : ℕ) : ZMod n) = b₀ + (v : ZMod n) by
      rw [natCast_sub_cast _ _ h1]; ring]
    exact ho
  · by_contra hno
    obtain ⟨y, l, hh, m, hm, hym⟩ := empty_in_hole (OccC c) (c ⟨0, hk⟩) ⟨_, rfl⟩ _ hno
    rcases hu y l hh with rfl | rfl
    · rw [holeA_len_unique hh h₁] at hm
      rw [hx1, show b₀ + (p : ZMod n) + (m : ZMod n) = b₀ + ((p + m : ℕ) : ZMod n) by push_cast; ring]
        at hym
      have := natCast_inj_lt' (by omega) hv (add_left_cancel hym)
      omega
    · rw [holeA_len_unique hh h₂] at hm
      rw [show y + (m : ZMod n) = b₀ + ((n - l₂ + m : ℕ) : ZMod n) by
        rw [hb₀, Nat.cast_add, natCast_sub_cast _ _ (by omega), ZMod.natCast_self]; ring] at hym
      have := natCast_inj_lt' (by omega) hv (add_left_cancel hym)
      omega

/-! ## 4. The witnesses -/

/-- **Holes of one node and of at least two nodes: the shape of task T4.** -/
theorem inv_of_twoHoles {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (hk : 0 < k)
    (h : TwoHolesA (OccC c) (fun l₁ l₂ => l₁ = 1 ∧ 2 ≤ l₂)) :
    ∃ g a b, RingRRContract.Inv c g a b := by
  obtain ⟨x₁, l₁, x₂, l₂, h₁, h₂, hne, ⟨rfl, hl2⟩, hu⟩ := h
  obtain ⟨hp1, hend, hocc⟩ := two_holes_shape c hk x₁ x₂ 1 l₂ h₁ h₂ hne hu
  set b₀ := x₂ + (l₂ : ZMod n)
  set p := (x₁ - b₀).val
  have hx1 : x₁ = b₀ + (p : ZMod n) := by simp only [p, ZMod.natCast_zmod_val]; ring
  refine ⟨x₁, p, (n : ℤ) - l₂ - 1 - p, fun i => ((c i - b₀).val : ℤ) - p, fun i => ?_,
    ⟨by omega, by omega, fun i => ?_, fun d hd => ?_⟩, by omega⟩
  · have e := ZMod.natCast_zmod_val (c i - b₀)
    rw [hx1, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, e]; ring
  · have hv := ZMod.val_lt (c i - b₀)
    have := (hocc _ hv).1 ⟨i, by rw [ZMod.natCast_zmod_val]; ring⟩
    unfold RingRRContract.InShape; omega
  · unfold RingRRContract.InShape at hd
    have hv : (d + p).toNat < n := by omega
    obtain ⟨i, hi⟩ := (hocc _ hv).2 ⟨by omega, by omega⟩
    refine ⟨i, ?_⟩
    show (((c i - b₀).val : ℕ) : ℤ) - p = d
    rw [hi, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hv]; omega

/-- **Two holes of one node**: the witness of `RingRRPair.TO`. -/
theorem to_of_twoOnes {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (hk : 0 < k)
    (h : TwoHolesA (OccC c) (fun l₁ l₂ => l₁ = 1 ∧ l₂ = 1)) :
    ∃ (b₀ : ZMod n) (D : Fin k → ℤ) (l r d : ℤ), (∀ j, c j = b₀ + (D j : ZMod n)) ∧
      RingRRPair.TO D l r d ∧ r - l + 2 = (n : ℤ) := by
  obtain ⟨x₁, l₁, x₂, l₂, h₁, h₂, hne, ⟨rfl, rfl⟩, hu⟩ := h
  obtain ⟨hp1, hend, hocc⟩ := two_holes_shape c hk x₁ x₂ 1 1 h₁ h₂ hne hu
  set b₀ := x₂ + ((1 : ℕ) : ZMod n)
  set p := (x₁ - b₀).val
  refine ⟨b₀, fun i => ((c i - b₀).val : ℤ), 0, (n : ℤ) - 2, p, fun i => ?_,
    ⟨by omega, by omega, fun i => ?_, fun x h1 h2 hx => ?_⟩, by ring⟩
  · push_cast; rw [ZMod.natCast_zmod_val]; ring
  · have hv := ZMod.val_lt (c i - b₀)
    have := (hocc _ hv).1 ⟨i, by rw [ZMod.natCast_zmod_val]; ring⟩
    omega
  · have hv : x.toNat < n := by omega
    obtain ⟨i, hi⟩ := (hocc _ hv).2 ⟨by omega, by omega⟩
    refine ⟨i, ?_⟩
    show (((c i - b₀).val : ℕ) : ℤ) = x
    rw [hi, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hv]; omega

/-- **The shape `p` (task T5)**: two nodes at distance two. -/
theorem inv_of_P {n k : ℕ} (hn : 5 ≤ n) (c : Fin k → ZMod n) (h : PA (OccC c)) :
    ∃ g, RingRRContract.Inv c g 1 1 := by
  obtain ⟨x, hx⟩ := h
  have hne : x - 1 ≠ x + 1 := by
    intro he
    have : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -he
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  classical
  refine ⟨x, fun i => if c i = x - 1 then -1 else 1, fun i => ?_, ⟨le_rfl, le_rfl, fun i => ?_,
    fun d hd => ?_⟩, by push_cast; omega⟩
  · have := (hx (c i)).1 ⟨i, rfl⟩
    show c i = x + ((if c i = x - 1 then (-1 : ℤ) else 1 : ℤ) : ZMod n)
    split_ifs with h
    · rw [h]; push_cast; ring
    · rcases this with h' | h'
      · exact absurd h' h
      · rw [h']; push_cast; ring
  · unfold RingRRContract.InShape; split_ifs <;> omega
  · unfold RingRRContract.InShape at hd
    have hd' : d = -1 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl
    · obtain ⟨i, hi⟩ := (hx (x - 1)).2 (Or.inl rfl)
      exact ⟨i, by rw [if_pos hi]⟩
    · obtain ⟨i, hi⟩ := (hx (x + 1)).2 (Or.inr rfl)
      exact ⟨i, by rw [if_neg (fun h => hne (h.symm.trans hi))]⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRShape
