module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourNear

@[expose] public section

/-!
# One colour and the proximity goal: shifted returns to a side, and the first end of a long strip

Hub task #7431 (continues #7423). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common
chirality only (p. 3), so the adversary chooses the three rotations.

All motions are in the round robin without a black hole. "Solver" means: the one-colour rule solves every
admitted instance of the proximity goal. `LoneStays`: a particle that sees no other particle stays, with or
without a boundary in view. The sides are `sd j`, `j : ZMod 6`; `Skew j k`: the sides `j`, `k` are not parallel.
Regions: `Strip j W` between side `j` and the opposite side at distance `W`; `Cut j W k m`, this strip with an
end at height `m` above side `k`; `Corner j k`, the corner of two sides (60 or 120 degrees).
`Long H`: `H` is unbounded and looks like a proper area up to any distance.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: half-planes, strips, strips with an end, and corners are `Long` | `oneColourReturn_regions` | PROVED. Hypotheses: `Skew j k`; `2 ≤ W` |
| not in the source: in a `Long` region new nodes are entered again and again, no configuration comes back at the same turn, and the group does not come back together to a bounded part | `oneColourReturn_new` | PROVED for all rotations. Hypotheses: solver; `Long H`; `Start s` in `H`. `LoneStays` only for the third item (together within 11 at each new node) |
| not in the source: the group is together within 11 at each new node, in every proper area, also at its sides and corners | `oneColourReturn_area` | PROVED for all rotations. Hypotheses: solver; `LoneStays`; `A.Proper`; `Start s` in `A` |
| not in the source: **the shift is the same at each return**: in a strip the group sweeps with a fixed step `E ≠ 0` along it | `oneColourReturn_strip` | PROVED for all rotations. Hypotheses: solver; `2 ≤ W`; `Start s` in the strip; `LoneStays`. Without `LoneStays`: this, or the group separates for ever |
| not in the source: in a long parallelogram the group moves so until somebody reads the end toward which `E` leads | `oneColourReturn_first_end` | PROVED. Hypotheses as before with `LoneStays`; both ends at distance at least `n`, which depends on the rule, the rotations, the start and `W` |
| not in the source: the motion at and after an end depends, up to a translation, only on the distance of the end modulo the step | `oneColourReturn_end_class` | PROVED for every one-colour rule and all rotations. Hypothesis: the group sweeps in the strip (`Sweep`), with a step along it |
| not in the source: after the end the group sweeps back with a fixed step, or the third outcome occurs at the end | `oneColourReturn_after_end` | PROVED for all rotations. Hypotheses: solver; `LoneStays`; `Skew j k`; `2 ≤ W`; `Start s` in the strip with its end |
| not in the source: an exclusion of the sweep, or of the third outcome at the end of a strip | - | NOT FORMALISED; open |
| not in the source: a bound on the step `E` that does not depend on `W`; returns by way of a side that is not parallel | - | NOT FORMALISED; open |
| not in the source: an exclusion of the third outcome at a side toward which the vector of the plane leads | - | NOT FORMALISED; open |

**No survey row is proved here.** If Corollary 2 holds, there is no solver, and the theorems with this
hypothesis are necessary conditions without an instance. They do not contradict each other, so they do not
prove Corollary 2.

## What this says about shifted returns

* A group that comes back to a side by way of the opposite side does so with one fixed shift `E`, from some
  time on (`Sweep`: the configuration comes back after `q` turns, moved by `E`).
* `E = 0`, where the group stays in boundedly many places of the strip, is excluded: a black hole far away in
  the strip is not found. This contains the class of `oneColourNear_back_and_forth_fails`.
* So the sweep is the only motion that is left between two parallel sides. It is not excluded: for equal
  rotations `OneColourMotions.sweeper` sweeps. An argument against it must use the rotations.
* In a strip the group of a solver whose lone particles stay does not separate for ever, although at one
  side alone the third outcome is open: the depth is bounded there, so the group must be together again and
  again at new nodes in finitely many configurations up to translation.

## The proofs

* `quad`: a parallelogram with sides of two given directions is a proper area. So all regions above are
  limits of proper areas (`long_of`); `sym` reduces the pairs of sides to three.
* `not_bounded`: if the group stays in a box, a black hole outside it is not found. `together`: an application of
  `OneColourMotions.motions_together`, the proof for every region that looks like a proper area, which used nothing of
  the half-plane. `OneColourMotions.together_new` is its special case at `H := Half a b`.
* `strip_recur`: together again and again in a strip, so by pigeonhole one configuration comes back up to a
  translation along the strip, at the same turn.
* `after_end`: together at late times means far from the end (`leaves`). One configuration `c` comes back
  there at any depth, up to translation. If `c` does not separate in the strip without an end, it sweeps there
  with some `F`. If `F` led to the end, the group would be there together again and again; so `F` leads
  away, and from a deep copy of `c` on nobody reads the end.

## What is left

The step `E` depends on `W`; nothing is proved about how. The theorems on the end are for a region with one
end; in a long parallelogram the group then goes to the other end, where the same questions come up for a
configuration that is not an initial one. No search was made for this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace OneColourReturn

open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourStarts OneColourNear OneColourMotions

/-! ## Two sides that are not parallel -/

/-- The sides `j` and `k` are not parallel. -/
def Skew (j k : ZMod 6) : Prop := k ≠ j ∧ k ≠ j + 3

/-- A symmetric property of two sides that does not depend on their signs has three cases. -/
theorem sym {P : ZMod 6 → ZMod 6 → Prop} (sw : ∀ j k, P j k → P k j) (ng : ∀ j k, P j k → P j (k + 3))
    (h1 : P 0 2) (h2 : P 0 1) (h3 : P 2 1) {j k : ZMod 6} (h : Skew j k) : P j k := by
  have cover : ∀ j k : ZMod 6, (k ≠ j ∧ k ≠ j + 3) → ∃ u v : ZMod 6,
      ((u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)) ∧
      (((j = u ∨ j = u + 3) ∧ (k = v ∨ k = v + 3)) ∨ ((k = u ∨ k = u + 3) ∧ (j = v ∨ j = v + 3))) := by decide
  obtain ⟨u, v, huv, hjk⟩ := cover j k h
  have h0 : P u v := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have a1 := ng _ _ h0
  have a2 := sw _ _ (ng _ _ (sw _ _ h0))
  have a3 := ng _ _ a2
  rcases hjk with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    first | assumption | exact sw _ _ (by assumption)

/-- A parallelogram with two sides on lines `x.2 = const` and two on lines `x.1 + x.2 = const`. -/
theorem para3 {y0 y1 s0 s1 : ℤ} (hy : y0 + 2 ≤ y1) (hs : s0 + 2 ≤ s1) :
    (⟨s0 - y1, s1 - y0, y0, y1, s0, s1⟩ : Area).Proper := by
  have key : ∀ (P : Node → Prop) [DecidablePred P] (x y z : Node),
      (⟨s0 - y1, s1 - y0, y0, y1, s0, s1⟩ : Area).Has x → (⟨s0 - y1, s1 - y0, y0, y1, s0, s1⟩ : Area).Has y →
      (⟨s0 - y1, s1 - y0, y0, y1, s0, s1⟩ : Area).Has z → P x → P y → P z → x ≠ y → x ≠ z → y ≠ z →
      SideOK ((⟨s0 - y1, s1 - y0, y0, y1, s0, s1⟩ : Area).nodes.filter P) := fun P _ x y z h1 h2 h3 k1 k2 k3 a b c =>
    Or.inr (Finset.two_lt_card_iff.2 ⟨x, y, z, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h1, k1⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 h2, k2⟩, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h3, k3⟩, a, b, c⟩)
  have c1 : SideOK ((⟨s0 - y1, s1 - y0, y0, y1, s0, s1⟩ : Area).nodes.filter fun v => v.1 = s0 - y1) := by
    refine Or.inl (Finset.card_eq_one.2 ⟨(s0 - y1, y1), ?_⟩)
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have c2 : SideOK ((⟨s0 - y1, s1 - y0, y0, y1, s0, s1⟩ : Area).nodes.filter fun v => v.1 = s1 - y0) := by
    refine Or.inl (Finset.card_eq_one.2 ⟨(s1 - y0, y0), ?_⟩)
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_singleton, Prod.mk.injEq]
    omega
  refine ⟨⟨by show s0 - y1 < s1 - y0; omega, by show y0 < y1; omega, by show s0 < s1; omega⟩, ⟨c1, c2⟩,
    ⟨key _ (s0 - y0, y0) (s0 - y0 + 1, y0) (s0 - y0 + 2, y0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      key _ (s0 - y1, y1) (s0 - y1 + 1, y1) (s0 - y1 + 2, y1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    key _ (s0 - y0, y0) (s0 - y0 - 1, y0 + 1) (s0 - y0 - 2, y0 + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    key _ (s1 - y0, y0) (s1 - y0 - 1, y0 + 1) (s1 - y0 - 2, y0 + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals first
    | exact rfl
    | (simp only [Area.Has]; omega)
    | (simp only [ne_eq, Prod.mk.injEq]; omega)

/-- **A parallelogram** between two lines parallel to side `j` and two parallel to side `k`. -/
theorem quad {j k : ZMod 6} (h : Skew j k) : ∀ m0 m1 n0 n1 : ℤ, m0 + 2 ≤ m1 → n0 + 2 ≤ n1 →
    ∃ A : Area, A.Proper ∧ ∀ x, A.Has x ↔ (m0 ≤ hgt j x ∧ hgt j x ≤ m1) ∧ n0 ≤ hgt k x ∧ hgt k x ≤ n1 := by
  refine sym (P := fun j k => ∀ m0 m1 n0 n1 : ℤ, m0 + 2 ≤ m1 → n0 + 2 ≤ n1 →
    ∃ A : Area, A.Proper ∧ ∀ x, A.Has x ↔ (m0 ≤ hgt j x ∧ hgt j x ≤ m1) ∧ n0 ≤ hgt k x ∧ hgt k x ≤ n1)
    ?_ ?_ ?_ ?_ ?_ h
  · intro j k h m0 m1 n0 n1 hm hn
    obtain ⟨A, hP, hA⟩ := h n0 n1 m0 m1 hn hm
    exact ⟨A, hP, fun x => (hA x).trans and_comm⟩
  · intro j k h m0 m1 n0 n1 hm hn
    obtain ⟨A, hP, hA⟩ := h m0 m1 (-n1) (-n0) hm (by omega)
    refine ⟨A, hP, fun x => (hA x).trans ?_⟩
    have := hgt_opp k x
    omega
  · intro m0 m1 n0 n1 hm hn
    refine ⟨_, para1 hm hn, fun x => ?_⟩
    show ((m0 ≤ x.1 ∧ x.1 ≤ m1) ∧ (n0 ≤ x.2 ∧ x.2 ≤ n1) ∧ m0 + n0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ m1 + n1) ↔
      (m0 ≤ 1 * x.1 + 0 * x.2 ∧ 1 * x.1 + 0 * x.2 ≤ m1) ∧ n0 ≤ 0 * x.1 + 1 * x.2 ∧ 0 * x.1 + 1 * x.2 ≤ n1
    omega
  · intro m0 m1 n0 n1 hm hn
    refine ⟨_, para2 hm hn, fun x => ?_⟩
    show ((m0 ≤ x.1 ∧ x.1 ≤ m1) ∧ (n0 - m1 ≤ x.2 ∧ x.2 ≤ n1 - m0) ∧ n0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ n1) ↔
      (m0 ≤ 1 * x.1 + 0 * x.2 ∧ 1 * x.1 + 0 * x.2 ≤ m1) ∧ n0 ≤ 1 * x.1 + 1 * x.2 ∧ 1 * x.1 + 1 * x.2 ≤ n1
    omega
  · intro m0 m1 n0 n1 hm hn
    refine ⟨_, para3 hm hn, fun x => ?_⟩
    show ((n0 - m1 ≤ x.1 ∧ x.1 ≤ n1 - m0) ∧ (m0 ≤ x.2 ∧ x.2 ≤ m1) ∧ n0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ n1) ↔
      (m0 ≤ 0 * x.1 + 1 * x.2 ∧ 0 * x.1 + 1 * x.2 ≤ m1) ∧ n0 ≤ 1 * x.1 + 1 * x.2 ∧ 1 * x.1 + 1 * x.2 ≤ n1
    omega

/-- A node with given heights above two sides that are not parallel. -/
theorem node {j k : ZMod 6} (h : Skew j k) : ∀ a b : ℤ, ∃ x, hgt j x = a ∧ hgt k x = b := by
  refine sym (P := fun j k => ∀ a b : ℤ, ∃ x, hgt j x = a ∧ hgt k x = b) ?_ ?_ ?_ ?_ ?_ h
  · intro j k h a b
    obtain ⟨x, h1, h2⟩ := h b a
    exact ⟨x, h2, h1⟩
  · intro j k h a b
    obtain ⟨x, h1, h2⟩ := h a (-b)
    exact ⟨x, h1, by rw [hgt_opp]; omega⟩
  · exact fun a b => ⟨(a, b), by show 1 * a + 0 * b = a; ring, by show 0 * a + 1 * b = b; ring⟩
  · exact fun a b => ⟨(a, b - a), by show 1 * a + 0 * (b - a) = a; ring,
      by show 1 * a + 1 * (b - a) = b; ring⟩
  · exact fun a b => ⟨(b - a, a), by show 0 * (b - a) + 1 * a = a; ring,
      by show 1 * (b - a) + 1 * a = b; ring⟩

/-- Bounded heights above two sides that are not parallel give a bounded node. -/
theorem box_of {j k : ZMod 6} (h : Skew j k) : ∀ (B : ℤ) (x : Node), -B ≤ hgt j x → hgt j x ≤ B →
    -B ≤ hgt k x → hgt k x ≤ B → Box (2 * B) x := by
  refine sym (P := fun j k => ∀ (B : ℤ) (x : Node), -B ≤ hgt j x → hgt j x ≤ B →
    -B ≤ hgt k x → hgt k x ≤ B → Box (2 * B) x) ?_ ?_ ?_ ?_ ?_ h
  · exact fun j k h B x a b c d => h B x c d a b
  · intro j k h B x a b c d
    rw [hgt_opp] at c d
    exact h B x a b (by omega) (by omega)
  · intro B x (a : -B ≤ 1 * x.1 + 0 * x.2) (b : 1 * x.1 + 0 * x.2 ≤ B) (c : -B ≤ 0 * x.1 + 1 * x.2)
      (d : 0 * x.1 + 1 * x.2 ≤ B)
    simp only [Box]; omega
  · intro B x (a : -B ≤ 1 * x.1 + 0 * x.2) (b : 1 * x.1 + 0 * x.2 ≤ B) (c : -B ≤ 1 * x.1 + 1 * x.2)
      (d : 1 * x.1 + 1 * x.2 ≤ B)
    simp only [Box]; omega
  · intro B x (a : -B ≤ 0 * x.1 + 1 * x.2) (b : 0 * x.1 + 1 * x.2 ≤ B) (c : -B ≤ 1 * x.1 + 1 * x.2)
      (d : 1 * x.1 + 1 * x.2 ≤ B)
    simp only [Box]; omega

theorem skew_opp {j k : ZMod 6} (h : Skew j k) : Skew j (k + 3) := by
  revert h; unfold Skew; revert j k; decide

/-- A translation `E ≠ 0` along side `j` leads to `k` or to `k + 3`. -/
theorem along_ne {j k : ZMod 6} (h : Skew j k) {E : Node} (h0 : E ≠ 0) (hj : hgt j E = 0) : hgt k E ≠ 0 := by
  intro hk
  have := box_of h 0 E (by omega) (by omega) (by omega) (by omega)
  apply h0
  simp only [Box] at this
  exact Prod.ext (by show E.1 = 0; omega) (by show E.2 = 0; omega)

/-! ## Regions that are limits of proper areas -/

/-- Around the origin, up to any distance, `H` looks like a proper area. -/
abbrev Like : (Node → Prop) → Prop := OneColourMotions.motionsLike

/-- The same, with areas that have a node at any distance: `H` is unbounded. -/
abbrev Long : (Node → Prop) → Prop := OneColourMotions.motionsLong

theorem Long.like {H : Node → Prop} (h : OneColourReturn.Long H) : OneColourReturn.Like H := OneColourMotions.motionsLong.like h

/-- The strip of width `W` between side `j` and the opposite side. -/
def Strip (j : ZMod 6) (W : ℤ) (x : Node) : Prop := -W ≤ hgt j x ∧ hgt j x ≤ 0

/-- The strip with an end: a line parallel to side `k` at height `m`. -/
def Cut (j : ZMod 6) (W : ℤ) (k : ZMod 6) (m : ℤ) (x : Node) : Prop := Strip j W x ∧ hgt k x ≤ m

/-- The corner between the sides `j` and `k`. -/
def Corner (j k : ZMod 6) (x : Node) : Prop := hgt j x ≤ 0 ∧ hgt k x ≤ 0

instance (j : ZMod 6) (W : ℤ) : DecidablePred (Strip j W) := fun _ => by unfold Strip; infer_instance
instance (j : ZMod 6) (W : ℤ) (k : ZMod 6) (m : ℤ) : DecidablePred (Cut j W k m) := fun _ => by
  unfold Cut; infer_instance
instance (j k : ZMod 6) : DecidablePred (Corner j k) := fun _ => by unfold Corner; infer_instance

theorem long_of {j k : ZMod 6} (h : Skew j k) {I J : ℤ → Prop} {H : Node → Prop}
    (hH : ∀ x, H x ↔ I (hgt j x) ∧ J (hgt k x))
    (hI : ∀ B : ℕ, ∃ m0 m1 : ℤ, m0 + 2 ≤ m1 ∧ ∀ y, -(B : ℤ) ≤ y → y ≤ B → (I y ↔ m0 ≤ y ∧ y ≤ m1))
    (hJ : ∀ B : ℕ, ∃ n0 n1 : ℤ, n0 + 2 ≤ n1 ∧ n0 ≤ -B ∧ ∀ y, -(B : ℤ) ≤ y → y ≤ B → (J y ↔ n0 ≤ y ∧ y ≤ n1)) :
    OneColourReturn.Long H := by
  intro L
  obtain ⟨m0, m1, hm, h1⟩ := hI (2 * L.toNat)
  obtain ⟨n0, n1, hn, hf, h2⟩ := hJ (2 * L.toNat)
  obtain ⟨A, hP, hA⟩ := quad h m0 m1 n0 n1 hm hn
  refine ⟨A, hP, fun x hx => ?_, ?_⟩
  · have b1 := ht_box (sd_side j) hx
    have b2 := ht_box (sd_side k) hx
    rw [hA, hH, h1 _ (by simp only [hgt]; omega) (by simp only [hgt]; omega),
      h2 _ (by simp only [hgt]; omega) (by simp only [hgt]; omega)]
  · obtain ⟨x, hx1, hx2⟩ := node h m0 n0
    refine ⟨x, (hA x).2 (by omega), fun hb => ?_⟩
    have b2 := ht_box (sd_side k) hb
    simp only [hgt] at hx2
    omega

theorem long_strip' {j : ZMod 6} {W : ℤ} (hW : 2 ≤ W) : OneColourReturn.Long (Strip j W) := by
  have hk : Skew j (j + 1) := by unfold Skew; revert j; decide
  refine long_of hk (I := fun y => -W ≤ y ∧ y ≤ 0) (J := fun _ => True) (fun x => (and_true _).symm.to_iff)
    (fun B => ⟨-W, 0, by omega, fun y _ _ => Iff.rfl⟩)
    (fun B => ⟨-B - 2, B, by omega, by omega, fun y _ _ => ⟨fun _ => by omega, fun _ => trivial⟩⟩)

theorem long_cut {j k : ZMod 6} (hk : Skew j k) {W : ℤ} (hW : 2 ≤ W) (m : ℤ) : OneColourReturn.Long (Cut j W k m) :=
  long_of hk (I := fun y => -W ≤ y ∧ y ≤ 0) (J := fun y => y ≤ m) (fun x => Iff.rfl)
    (fun B => ⟨-W, 0, by omega, fun y _ _ => Iff.rfl⟩)
    (fun B => ⟨min (-B) (m - 2), m, by omega, by omega, fun y _ _ => by omega⟩)

theorem long_corner {j k : ZMod 6} (hk : Skew j k) : OneColourReturn.Long (Corner j k) :=
  long_of hk (I := fun y => y ≤ 0) (J := fun y => y ≤ 0) (fun x => Iff.rfl)
    (fun B => ⟨-B - 2, 0, by omega, fun y _ _ => by omega⟩)
    (fun B => ⟨-B - 2, 0, by omega, by omega, fun y _ _ => by omega⟩)

theorem long_half (j : ZMod 6) : OneColourReturn.Long (HP j) := by
  have hk : Skew j (j + 1) := by unfold Skew; revert j; decide
  exact long_of hk (I := fun y => y ≤ 0) (J := fun _ => True) (fun x => (and_true _).symm.to_iff)
    (fun B => ⟨-B - 2, 0, by omega, fun y _ _ => by omega⟩)
    (fun B => ⟨-B - 2, B, by omega, by omega, fun y _ _ => ⟨fun _ => by omega, fun _ => trivial⟩⟩)

/-! ## A solver in such a region -/

section Solver
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
  {out : View 1 → Finset (List (ZMod 6))} {H : Node → Prop} [DecidablePred H] {s : Fin 3 → Node}

omit [DecidablePred H] in
theorem start_in (hh : ∀ i, H (s i)) (i : Fin 3) :
    H (con s i).head ∧ ∀ w, (con s i).tail = some w → H w := OneColourMotions.motions_start_in hh i

/-- **A bounded motion fails**: `side_bounded_fails` for every unbounded region. -/
theorem not_bounded (hL : OneColourReturn.Long H) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (h0 : Start s) (hh : ∀ i, H (s i)) (N : ℤ) : ¬ ∀ t i, Box N (rflow rule K H (con s) t i).head := by
  intro hN
  obtain ⟨A, hP, hA, h, hAh, hfar⟩ := hL (N + 4)
  have hne : ∀ t i, (rflow rule K H (con s) t i).head ≠ h := fun t i e =>
    hfar (e ▸ (hN t i).mono (by omega))
  obtain ⟨t, -, hg⟩ := solved_run (K := K) (hsol ⟨A, h, s⟩ ⟨hP, hAh,
    fun i => (hA _ ((hN 0 i).mono (by omega))).2 (hh i), fun i => hne 0 i, h0.distinct, h0.connected,
    h0.not_delta⟩) rr rr_fair
  have hr := run_region (rule := rule) (K := K) (H := H) (A := A) (b := h) (N := N) (c := con s) (T := t)
    (fun x hx => hA x (hx.mono (by omega))) (fun u _ i => hN u i) (fun u _ i => hne _ i) t le_rfl
  have h1 := box_of_inN2 (hg 0 (rflow rule K H (con s) t 0) (by
    show sq rule A K h rr (emb (con s)) t 0 = _
    rw [hr]; rfl))
  have h2 := hN t 0
  apply hfar
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega

theorem new_infinite' (hL : OneColourReturn.Long H) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (h0 : Start s) (hh : ∀ i, H (s i)) (T : ℕ) : ∃ t ≥ T, RNew rule K H (con s) t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, -, hn⟩ := start_box s
  refine not_bounded (K := K) hL hsol h0 hh (n + T) fun t => ?_
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    by_cases ht : t ≤ T
    · exact (rflow_box (con_val s) hn t i).mono (by exact_mod_cast by omega)
    · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      by_cases hi : i = tn r
      · subst hi
        have := hcon r (by omega)
        unfold RNew at this
        push Not at this
        obtain ⟨u, hu, j, hj⟩ := this
        rw [← hj]; exact ih u (by omega) j
      · rw [rflow_other hi]; exact ih r (by omega) i

/-- The translation of a solver is not zero. -/
theorem drift_ne (hL : OneColourReturn.Long H) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (h0 : Start s) (hh : ∀ i, H (s i)) {E : Node} (hE : RDrift rule K H (con s) E) : E ≠ 0 := by
  rintro rfl
  obtain ⟨m, q, hq, h⟩ := hE
  obtain ⟨n, -, hn⟩ := start_box s
  refine not_bounded (K := K) hL hsol h0 hh (n + (m + q : ℕ)) fun t => ?_
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    by_cases ht : t ≤ m + q
    · exact (rflow_box (con_val s) hn t i).mono (by exact_mod_cast by omega)
    · have := h (t - (m + q))
      rw [show m + q + (t - (m + q)) = t by omega, shift_zero] at this
      rw [this]
      exact ih _ (by omega) i

/-- **Together at each new node**: `OneColourMotions.motions_together` for every region that looks like proper
areas; a proper area itself is one. `OneColourMotions.together_new` is the special case at `H := Half a b`. -/
theorem together (hL : OneColourReturn.Like H) (hl : LoneStays rule) (hst : Start s) (hh : ∀ i, H (s i))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {t : ℕ}
    (hnew : RNew rule K H (con s) t) : Together 11 (rflow rule K H (con s) t) := OneColourMotions.motions_together hL hl hst hh hsol hnew

/-- **The group does not come back**: if it is together at a late time, then it is far from every bounded
part of the region. Otherwise one configuration would occur twice. -/
theorem leaves (hL : OneColourReturn.Long H) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (h0 : Start s) (hh : ∀ i, H (s i)) (R B : ℤ) :
    ∃ T, ∀ t ≥ T, Together R (rflow rule K H (con s) t) → ∀ i, ¬ Box B (rflow rule K H (con s) t i).head := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, -, hm⟩ := pigeon (c := fun k => rflow rule K H (con s) (3 * k)) (G := fun _ => 0)
    (S := {k | ∀ i, Box (R + B + 2) (rflow rule K H (con s) (3 * k) i).head}) (B := R + B + 2)
    (fun T => by
      obtain ⟨t, ht, h, i, hi⟩ := hcon (3 * T + 1)
      obtain ⟨k, h1, -, -, h3⟩ := thrice (con_val s) t h
      refine ⟨k, fun l => ?_, by omega⟩
      have a1 := h l i
      have a2 := h3 l
      simp only [Box, Prod.fst_sub, Prod.snd_sub] at *
      omega)
    (fun k i => rflow_val (con_val s) _ i) (fun k hk i => by rw [sub_zero]; exact hk i)
  obtain ⟨n, -, hmn, h⟩ := hm m
  rw [sub_zero] at h
  exact drift_ne (K := K) hL hsol h0 hh (drift_of_eq (fun x => by rw [add_zero]) hmn h) rfl

end Solver

/-! ## Periodic motions, with the turns -/

section Sweep
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}

/-- **A sweep with the fixed step `E`**: from the time `r` on, the configuration comes back after every `q`
turns, moved by `E`; and the same particle has its turn. -/
def Sweep (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop)
    [DecidablePred H] (c : Cf) (E : Node) : Prop :=
  ∃ r q, 3 ∣ r ∧ 3 ∣ q ∧ 0 < q ∧ ∀ n, rflow rule K H c (r + q + n) = shift E (rflow rule K H c (r + n))

variable {H : Node → Prop} [DecidablePred H] {c : Cf} {E : Node}

theorem Sweep.drift (h : Sweep rule K H c E) : RDrift rule K H c E :=
  let ⟨r, q, _, _, hq, h⟩ := h
  ⟨r, q, hq, h⟩

theorem sweep_of_eq (hE : ∀ x, H (x + E) ↔ H x) {a b : ℕ} (hab : a < b)
    (h : rflow rule K H c (3 * b) = shift E (rflow rule K H c (3 * a))) : Sweep rule K H c E := by
  refine ⟨3 * a, 3 * (b - a), ⟨a, rfl⟩, ⟨b - a, rfl⟩, by omega, fun n => ?_⟩
  rw [show 3 * a + 3 * (b - a) + n = 3 * b + n by omega, rflow_add, h, rflow_shift hE, ← rflow_add]

/-- If the step does not lead to a side, the height above it is bounded. -/
theorem below (hv : ∀ i, Val (c i)) (hE : RDrift rule K H c E) {k : ZMod 6} (hk : hgt k E ≤ 0) :
    ∃ B : ℤ, ∀ t i, hgt k (rflow rule K H c t i).head ≤ B := by
  obtain ⟨r, q, hq, h⟩ := hE
  obtain ⟨n, -, hn⟩ := start_box fun i => (c i).head
  refine ⟨2 * (n + (r + q : ℕ)), fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    by_cases ht' : t < r + q
    · have h1 := (ht_box (sd_side k) (rflow_box (rule := rule) (K := K) (H := H) hv hn t i)).2
      have h2 : (t : ℤ) ≤ (r + q : ℕ) := by exact_mod_cast ht'.le
      simp only [hgt]; omega
    · have h1 := h (t - (r + q))
      rw [show r + q + (t - (r + q)) = t by omega] at h1
      have h2 := ih (r + (t - (r + q))) (by omega) i
      rw [h1]
      simp only [hgt, ht_shift] at h2 hk ⊢; omega

/-- If the step leads to a side, there is a first time at which somebody is above a given height. -/
theorem first (hE : RDrift rule K H c E) {k : ZMod 6} (hk : 0 < hgt k E) (m : ℤ) :
    ∃ T, (∃ i, m < hgt k (rflow rule K H c T i).head) ∧
      ∀ t < T, ∀ i, hgt k (rflow rule K H c t i).head ≤ m := by
  classical
  obtain ⟨r, q, hq, hp⟩ := hE
  have hex : ∃ t, ∃ i, m < hgt k (rflow rule K H c t i).head := by
    have h3 := iter (x := fun t => hgt k (rflow rule K H c t 0).head) (r := r) (q := q) (e := hgt k E)
      (fun n => by simp only [hp, hgt, ht_shift])
    obtain ⟨l, hl⟩ : ∃ l : ℕ, m + 1 - hgt k (rflow rule K H c (r + 0) 0).head ≤ l := ⟨_, Int.self_le_toNat _⟩
    have h4 := h3 l 0
    refine ⟨r + l * q + 0, 0, ?_⟩
    have h6 : (l : ℤ) * 1 ≤ l * hgt k E := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  refine ⟨Nat.find hex, Nat.find_spec hex, fun t ht i => ?_⟩
  by_contra hc
  exact Nat.find_min hex ht ⟨i, not_le.1 hc⟩

end Sweep

/-! ## In a strip -/

section Strips
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
  {out : View 1 → Finset (List (ZMod 6))} {j k : ZMod 6} {W : ℤ} {s : Fin 3 → Node}

theorem strip_shift {E : Node} (hE : hgt j E = 0) (x : Node) : Strip j W (x + E) ↔ Strip j W x := by
  simp only [Strip, hgt, ht_add] at hE ⊢; rw [hE, add_zero]

/-- Together again and again in a strip: then a sweep along it. -/
theorem strip_recur {c : Cf} (hv : ∀ i, Val (c i))
    (hin : ∀ i, Strip j W (c i).head ∧ ∀ w, (c i).tail = some w → Strip j W w) {R : ℤ}
    (h : ∀ T, ∃ t ≥ T, Together R (rflow rule K (Strip j W) c t)) :
    ∃ E, hgt j E = 0 ∧ Sweep rule K (Strip j W) c E := by
  have hs := sd_side j
  obtain ⟨m, -, hm⟩ := pigeon (c := fun k => rflow rule K (Strip j W) c (3 * k))
    (G := fun k => foot (sd j).1 (sd j).2 (rflow rule K (Strip j W) c (3 * k) 0).head)
    (S := {k | Together (R + 6) (rflow rule K (Strip j W) c (3 * k))}) (B := R + 6 + W)
    (fun T => by
      obtain ⟨t, ht, h⟩ := h (3 * T + 1)
      obtain ⟨k, h1, -, h2, -⟩ := thrice hv t h
      exact ⟨k, h2, by omega⟩)
    (fun k i => rflow_val hv _ i) (fun k hk i => by
      have h1 := hk i 0
      have h3 := (rflow_in (rule := rule) (K := K) hin (3 * k) 0).1
      have h2 := foot_box hs h3.1 h3.2
      simp only [Box, Prod.fst_sub, Prod.snd_sub] at *
      omega)
  obtain ⟨n, -, hmn, h⟩ := hm m
  refine ⟨_, ?_, sweep_of_eq (strip_shift ?_) hmn h⟩ <;>
    simp only [hgt] <;> rw [ht_sub, ht_foot hs, ht_foot hs, sub_self]

theorem same_cut {m : ℤ} {u : Node} (h : hgt k u ≤ m - 2) : Same (Strip j W) (Cut j W k m) u := by
  intro d
  have h1 := ht_dir (sd_side k) d
  refine ⟨and_iff_left ?_, fun e => and_iff_left ?_⟩
  · simp only [hgt, ht_add] at h ⊢; omega
  · have h2 := ht_dir (sd_side k) e
    simp only [hgt, ht_add] at h ⊢; omega

theorem cut_agree {m : ℤ} {c : Cf} {T : ℕ}
    (h : ∀ t < T, ∀ i, hgt k (rflow rule K (Strip j W) c t i).head ≤ m - 2) :
    ∀ t ≤ T, rflow rule K (Cut j W k m) c t = rflow rule K (Strip j W) c t :=
  agree fun t ht i => same_cut (h t ht i)

/-- **The outcomes after an end of the strip.** -/
theorem after_end (hk : Skew j k) (hW : 2 ≤ W) (m : ℤ)
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (h0 : Start s) (hh : ∀ i, Cut j W k m (s i)) :
    (∃ F, hgt j F = 0 ∧ hgt k F < 0 ∧ Sweep rule K (Cut j W k m) (con s) F) ∨
    ∀ T : ℕ, ∃ r ≥ T, 3 ∣ r ∧ Together 17 (rflow rule K (Cut j W k m) (con s) r) ∧
      (∀ i, hgt k (rflow rule K (Cut j W k m) (con s) r i).head ≤ -T) ∧
      Apart (rflow rule K (Strip j W) (rflow rule K (Cut j W k m) (con s) r)) := by
  have hL := long_cut hk hW m
  have hv := con_val s
  have hin := fun t i => rflow_in (rule := rule) (K := K) (H := Cut j W k m) (OneColourReturn.start_in hh) t i
  have hs := sd_side j
  -- together at a late time only far from the end
  have far : ∀ (R : ℤ) (B : ℕ), ∃ T, ∀ t ≥ T, Together R (rflow rule K (Cut j W k m) (con s) t) →
      ∀ i, hgt k (rflow rule K (Cut j W k m) (con s) t i).head < -B := by
    intro R B
    obtain ⟨T, hT⟩ := leaves (K := K) hL hsol h0 hh R (2 * (B + W + m.natAbs))
    refine ⟨T, fun t ht h i => ?_⟩
    by_contra hc
    have h1 := (hin t i).1
    simp only [Cut, Strip] at h1
    exact hT t ht h i (box_of hk _ _ (by omega) (by omega) (by omega) (by omega))
  by_cases hb : ∀ T : ℕ, ∃ r ≥ T, 3 ∣ r ∧ Together 17 (rflow rule K (Cut j W k m) (con s) r) ∧
      (∀ i, hgt k (rflow rule K (Cut j W k m) (con s) r i).head ≤ -T) ∧
      Apart (rflow rule K (Strip j W) (rflow rule K (Cut j W k m) (con s) r))
  · exact Or.inr hb
  left
  push Not at hb
  obtain ⟨T0, hT0⟩ := hb
  -- one configuration comes back again and again, up to translations along the strip
  obtain ⟨a, ha, hab⟩ := pigeon (c := fun l => rflow rule K (Cut j W k m) (con s) (3 * l))
    (G := fun l => foot (sd j).1 (sd j).2 (rflow rule K (Cut j W k m) (con s) (3 * l) 0).head)
    (S := {l | T0 ≤ 3 * l ∧ Together 17 (rflow rule K (Cut j W k m) (con s) (3 * l))}) (B := 17 + W)
    (fun T => by
      obtain ⟨t, ht, hn⟩ := new_infinite' (K := K) hL hsol h0 hh (3 * T + T0 + 1)
      obtain ⟨l, h1, -, h2, -⟩ := thrice hv t (OneColourReturn.together hL.like hl h0 hh hsol hn)
      exact ⟨l, ⟨by omega, h2⟩, by omega⟩)
    (fun l i => rflow_val hv _ i) (fun l hl i => by
      have h1 := hl.2 i 0
      have h3 := (hin (3 * l) 0).1.1
      have h2 := foot_box hs h3.1 h3.2
      simp only [Box, Prod.fst_sub, Prod.snd_sub] at *
      omega)
  have hG : ∀ l l', hgt j (foot (sd j).1 (sd j).2 (rflow rule K (Cut j W k m) (con s) (3 * l) 0).head -
      foot (sd j).1 (sd j).2 (rflow rule K (Cut j W k m) (con s) (3 * l') 0).head) = 0 := fun l l' => by
    simp only [hgt]; rw [ht_sub, ht_foot hs, ht_foot hs, sub_self]
  obtain ⟨c, hc⟩ : ∃ c, c = rflow rule K (Cut j W k m) (con s) (3 * a) := ⟨_, rfl⟩
  have cv : ∀ i, Val (c i) := fun i => hc ▸ rflow_val hv _ i
  have cin : ∀ i, Strip j W (c i).head ∧ ∀ w, (c i).tail = some w → Strip j W w := fun i => by
    have := hin (3 * a) i
    rw [hc]; exact ⟨this.1.1, fun w hw => (this.2 w hw).1⟩
  -- a late copy of it, as deep as we like
  have copy : ∀ T : ℕ, ∃ l > T, ∃ V, hgt j V = 0 ∧ hgt k V ≤ -T ∧
      rflow rule K (Cut j W k m) (con s) (3 * l) = shift V c := by
    intro T
    obtain ⟨T1, h1⟩ := far 17 (T + (hgt k (c 0).head).natAbs)
    obtain ⟨l, hl, hTl, he⟩ := hab (T + T1)
    refine ⟨l, by omega, _, hG l a, ?_, by rw [hc]; exact he⟩
    have h2 := h1 (3 * l) (by omega) hl.2 0
    have he' : rflow rule K (Cut j W k m) (con s) (3 * l) = _ := he
    rw [he', ← hc] at h2
    rw [← hc]
    simp only [hgt, ht_shift] at h2 ⊢
    omega
  -- in the strip without an end it does not separate, so it sweeps
  have hna : ¬ Apart (rflow rule K (Strip j W) c) := by
    obtain ⟨l, hl, V, hV, hVk, he⟩ := copy (T0 + (hgt k (c 0).head).natAbs + 34)
    intro hA
    refine hT0 (3 * l) (by omega) ⟨l, rfl⟩ (by rw [he, together_shift, hc]; exact ha.2) (fun i => ?_) ?_
    · rw [he]
      have h1 := ht_box (sd_side k) (hc ▸ ha.2 i 0)
      rw [ht_sub] at h1
      simp only [hgt, ht_shift] at hVk ⊢
      omega
    · intro R
      obtain ⟨T, hT⟩ := hA R
      refine ⟨T, fun t ht => ?_⟩
      rw [he, rflow_shift (strip_shift hV), together_shift]
      exact hT t ht
  obtain ⟨R, hR⟩ : ∃ R, ∀ T, ∃ t ≥ T, Together R (rflow rule K (Strip j W) c t) := by
    unfold Apart at hna; push Not at hna; exact hna
  obtain ⟨F, hF, hsw⟩ := strip_recur cv cin hR
  by_cases hFk : hgt k F ≤ 0
  · -- it does not lead to the end: from a deep copy on, nobody reads the end
    obtain ⟨B, hB⟩ := below cv hsw.drift hFk
    obtain ⟨l, -, V, hV, hVk, he⟩ := copy (B.natAbs + m.natAbs + 2)
    have hag : ∀ t, rflow rule K (Cut j W k m) (shift V c) t = shift V (rflow rule K (Strip j W) c t) := by
      intro t
      rw [← rflow_shift (strip_shift hV)]
      refine cut_agree (T := t) (fun u _ i => ?_) t le_rfl
      rw [rflow_shift (strip_shift hV)]
      have := hB u i
      simp only [hgt, ht_shift] at this hVk ⊢
      omega
    obtain ⟨r, q, ⟨r1, rfl⟩, hq3, hq, h⟩ := hsw
    have hS : Sweep rule K (Cut j W k m) (con s) F := by
      refine ⟨3 * l + 3 * r1, q, by omega, hq3, hq, fun n => ?_⟩
      rw [show 3 * l + 3 * r1 + q + n = 3 * l + (3 * r1 + q + n) by ring,
        show 3 * l + 3 * r1 + n = 3 * l + (3 * r1 + n) by ring, rflow_add, rflow_add, he, hag, hag, h,
        shift_comm]
    have := along_ne hk (drift_ne hL hsol h0 hh hS.drift) hF
    exact ⟨F, hF, by omega, hS⟩
  · -- it leads to the end: then the group is there again and again, and together
    exfalso
    obtain ⟨R', hR'⟩ := drift_together cv hsw.drift
    obtain ⟨T, hT⟩ := far R' (m.natAbs + 2)
    obtain ⟨l, hl, V, hV, -, he⟩ := copy T
    obtain ⟨T1, ⟨i, hi⟩, hmin⟩ := first hsw.drift (not_le.1 hFk) (m - 2 - hgt k V)
    have hag : rflow rule K (Cut j W k m) (con s) (3 * l + T1) = shift V (rflow rule K (Strip j W) c T1) := by
      rw [rflow_add, he, ← rflow_shift (strip_shift hV)]
      refine cut_agree (fun u hu i => ?_) T1 le_rfl
      rw [rflow_shift (strip_shift hV)]
      have := hmin u hu i
      simp only [hgt, ht_shift] at this ⊢
      omega
    have h1 := hT (3 * l + T1) (by omega) (by rw [hag, together_shift]; exact hR' T1) i
    rw [hag] at h1
    simp only [hgt, ht_shift] at h1 hi
    omega

end Strips

end OneColourReturn

/-! ## The results -/

open OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **The regions**: a half-plane, a strip of width at least two, a strip with an end, and a corner of two
sides that are not parallel (60 or 120 degrees) are limits of proper areas and unbounded. The next theorem is
about all of them. -/
theorem oneColourReturn_regions (j k : ZMod 6) (hk : Skew j k) {W : ℤ} (hW : 2 ≤ W) (m : ℤ) :
    OneColourReturn.Long (HP j) ∧ OneColourReturn.Long (Strip j W) ∧ OneColourReturn.Long (Cut j W k m) ∧ OneColourReturn.Long (Corner j k) :=
  ⟨long_half j, long_strip' hW, long_cut hk hW m, long_corner hk⟩

open OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **A solver in an unbounded region** (`oneColourReturn_regions`), for all rotations and every start:
* somebody enters a new node again and again;
* no configuration comes back at a time when the same particle has its turn;
* if lone particles stay, the group is together within `11` whenever somebody enters a new node;
* for all `R` and `B`, from some time on, whenever the group is together within `R` it is outside the box
  `B`. So it does not come back to a corner together. -/
theorem oneColourReturn_new (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (K : Fin 3 → ZMod 6) {H : Node → Prop} [DecidablePred H] (hL : OneColourReturn.Long H) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, H (s i)) :
    (∀ T : ℕ, ∃ t ≥ T, RNew rule K H (con s) t) ∧
    (∀ a b : ℕ, a < b → rflow rule K H (con s) (3 * b) ≠ rflow rule K H (con s) (3 * a)) ∧
    (LoneStays rule → ∀ t, RNew rule K H (con s) t → Together 11 (rflow rule K H (con s) t)) ∧
    ∀ R B : ℤ, ∃ T, ∀ t ≥ T, Together R (rflow rule K H (con s) t) →
      ∀ i, ¬ Box B (rflow rule K H (con s) t i).head :=
  ⟨new_infinite' hL hsol h0 hh,
    fun _ _ hab h => drift_ne (K := K) hL hsol h0 hh
      (drift_of_eq (fun x => by rw [add_zero]) hab (by rw [shift_zero]; exact h)) rfl,
    fun hl _ hn => OneColourReturn.together hL.like hl h0 hh hsol hn, leaves hL hsol h0 hh⟩

open OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **In every proper area**, at the sides and in the corners: if a one-colour rule solves every admitted
instance and its lone particles stay, the group is together within `11` whenever somebody enters a new
node. All rotations, every start in the area. -/
theorem oneColourReturn_area (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) {A : Area} (hP : A.Proper) {s : Fin 3 → Node} (h0 : Start s)
    (hA : ∀ i, A.Has (s i)) {t : ℕ} (hn : RNew rule K A.Has (con s) t) :
    Together 11 (rflow rule K A.Has (con s) t) :=
  OneColourReturn.together (fun _ => ⟨A, hP, fun _ _ => Iff.rfl⟩) hl h0 hA hsol hn

open OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **The shift is the same at each return.** Let a one-colour rule solve every admitted instance. In the
strip of any width `W ≥ 2` between side `j` and the opposite side, for all rotations and every start:
* if lone particles stay, the group sweeps along the strip with a fixed step `E ≠ 0`: from some time on, its
  configuration comes back after every `q` turns, moved by `E`. So each visit to a side comes back after `q`
  turns at a place moved by `E`, and the group does not separate for ever;
* without this hypothesis, this holds or the group separates for ever.
`E` and `q` depend on the width and the start. -/
theorem oneColourReturn_strip (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (K : Fin 3 → ZMod 6) (j : ZMod 6) {W : ℤ} (hW : 2 ≤ W) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, Strip j W (s i)) :
    (LoneStays rule → ∃ E, E ≠ 0 ∧ hgt j E = 0 ∧ Sweep rule K (Strip j W) (con s) E) ∧
    (Apart (rflow rule K (Strip j W) (con s)) ∨
      ∃ E, E ≠ 0 ∧ hgt j E = 0 ∧ Sweep rule K (Strip j W) (con s) E) := by
  have hL := long_strip' (j := j) hW
  have key : ∀ R, (∀ T, ∃ t ≥ T, Together R (rflow rule K (Strip j W) (con s) t)) →
      ∃ E, E ≠ 0 ∧ hgt j E = 0 ∧ Sweep rule K (Strip j W) (con s) E := fun R h =>
    let ⟨E, h1, h2⟩ := strip_recur (con_val s) (OneColourReturn.start_in hh) h
    ⟨E, drift_ne hL hsol h0 hh h2.drift, h1, h2⟩
  refine ⟨fun hl => key 11 fun T => ?_, ?_⟩
  · obtain ⟨t, ht, hn⟩ := new_infinite' (K := K) hL hsol h0 hh T
    exact ⟨t, ht, OneColourReturn.together hL.like hl h0 hh hsol hn⟩
  · by_cases h : Apart (rflow rule K (Strip j W) (con s))
    · exact Or.inl h
    · unfold Apart at h; push Not at h
      obtain ⟨R, hR⟩ := h
      exact Or.inr (key R hR)

open OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **A long strip with two ends: the way to the first corner.** Hypotheses as in `oneColourReturn_strip`, with
lone particles that stay. There is `E ≠ 0` along the strip such that for every side `k` toward which `E`
leads and every `R`, in every parallelogram of width `W` whose two other sides are at distance at least some
`n` (`m` on side `k`, `m'` on the opposite side; they exist by `OneColourReturn.quad`):
* up to a time `T ≥ R` the group moves as in the strip, where it sweeps with the step `E`;
* before `T` nobody reads one of the two ends;
* at `T` somebody reads the end `k`, never the other one first. -/
theorem oneColourReturn_first_end (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) (j : ZMod 6) {W : ℤ} (hW : 2 ≤ W) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, Strip j W (s i)) :
    ∃ E, E ≠ 0 ∧ hgt j E = 0 ∧ Sweep rule K (Strip j W) (con s) E ∧ (∀ k, Skew j k → hgt k E ≠ 0) ∧
      ∀ k, 0 < hgt k E → ∀ R : ℕ, ∃ n : ℤ, ∀ m m', n ≤ m → n ≤ m' → ∀ A : Area,
        (∀ x, A.Has x ↔ Strip j W x ∧ -m' ≤ hgt k x ∧ hgt k x ≤ m) →
        ∃ T ≥ R, (∀ t ≤ T, rflow rule K A.Has (con s) t = rflow rule K (Strip j W) (con s) t) ∧
          (∀ t < T, ∀ i, -m' + 2 ≤ hgt k (rflow rule K A.Has (con s) t i).head ∧
            hgt k (rflow rule K A.Has (con s) t i).head ≤ m - 2) ∧
          ∃ i, m - 2 < hgt k (rflow rule K A.Has (con s) T i).head := by
  obtain ⟨E, hE0, hEj, hE⟩ := (oneColourReturn_strip rule out hsol K j hW h0 hh).1 hl
  refine ⟨E, hE0, hEj, hE, fun k hk => along_ne hk hE0 hEj, fun k hk R => ?_⟩
  have hv := con_val s
  obtain ⟨B, hB⟩ := below hv hE.drift (k := k + 3) (by rw [hgt_opp]; omega)
  obtain ⟨n1, -, hn1⟩ := start_box s
  refine ⟨B.natAbs + 2 * (n1 + R) + 2, fun m m' hm hm' A hA => ?_⟩
  obtain ⟨T, ⟨i, hi⟩, hmin⟩ := first hE.drift hk (m - 2)
  have low : ∀ t i, -m' + 2 ≤ hgt k (rflow rule K (Strip j W) (con s) t i).head := fun t i => by
    have h1 := hB t i
    rw [hgt_opp] at h1
    have h2 := (ht_box (sd_side k) (hn1 0)).1
    have h3 := (ht_box (sd_side k) (hn1 0)).2
    omega
  have hag := agree (rule := rule) (K := K) (H := Strip j W) (H' := A.Has) (c := con s) (T := T)
    fun t ht i d => by
      have a1 := low t i
      have a2 := hmin t ht i
      have b1 := ht_dir (sd_side k) d
      refine ⟨(hA _).trans (and_iff_left ?_), fun e => (hA _).trans (and_iff_left ?_)⟩
      · simp only [hgt, ht_add] at a1 a2 ⊢; omega
      · have b2 := ht_dir (sd_side k) e
        simp only [hgt, ht_add] at a1 a2 ⊢; omega
  refine ⟨T, ?_, hag, fun t ht i => by rw [hag t ht.le]; exact ⟨low t i, hmin t ht i⟩, i,
    by rw [hag T le_rfl]; exact hi⟩
  by_contra hc
  have h1 := (ht_box (sd_side k) (rflow_box (rule := rule) (K := K) (H := Strip j W) hv hn1 T i)).2
  simp only [hgt] at hi
  omega

open OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **What happens at the end depends only on its distance modulo the step.** For every one-colour rule, solver or
not: if the group sweeps in the strip with the step `E`, then there are times `r` and `q > 0` and a bound `n`
such that, for the ends at the heights `m` and `m + hgt k E` above side `k` (both at least `n`), the whole
motions from `r` on are the same, moved by `E` and by `q` turns, also after the group has read the end.
So, if `hgt k E ≠ 0`, for all far ends there are at most `|hgt k E|` different motions, up to translation and time. -/
theorem oneColourReturn_end_class (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (K : Fin 3 → ZMod 6) (j k : ZMod 6) {W : ℤ} {s : Fin 3 → Node} {E : Node} (hj : hgt j E = 0)
    (hE : Sweep rule K (Strip j W) (con s) E) :
    ∃ (r q : ℕ) (n : ℤ), 0 < q ∧ ∀ m, n ≤ m → n ≤ m + hgt k E → ∀ t,
      rflow rule K (Cut j W k (m + hgt k E)) (con s) (r + q + t) =
        shift E (rflow rule K (Cut j W k m) (con s) (r + t)) := by
  obtain ⟨r, q, ⟨r1, rfl⟩, ⟨q1, rfl⟩, hq, h⟩ := hE
  obtain ⟨n1, -, hn1⟩ := start_box s
  have ag : ∀ m, 2 * (n1 + (3 * r1 + 3 * q1 : ℕ)) + 2 ≤ m → ∀ t ≤ 3 * r1 + 3 * q1,
      rflow rule K (Cut j W k m) (con s) t = rflow rule K (Strip j W) (con s) t := fun m hm =>
    cut_agree fun t ht i => by
      have h1 := (ht_box (sd_side k)
        (rflow_box (rule := rule) (K := K) (H := Strip j W) (con_val s) hn1 t i)).2
      simp only [hgt]
      push_cast at hm
      omega
  refine ⟨3 * r1, 3 * q1, 2 * (n1 + (3 * r1 + 3 * q1 : ℕ)) + 2, hq, fun m hm hm' t => ?_⟩
  have hmove : ∀ x, Cut j W k (m + hgt k E) (x + E) ↔ Cut j W k m x := fun x => by
    simp only [Cut, strip_shift hj]
    simp only [hgt, ht_add]
    exact and_congr_right fun _ => by omega
  have h1 := h 0
  rw [add_zero, add_zero] at h1
  rw [show 3 * r1 + 3 * q1 + t = 3 * (r1 + q1) + t by ring, rflow_add, rflow_add _ r1,
    show 3 * (r1 + q1) = 3 * r1 + 3 * q1 by ring, ag _ hm' _ le_rfl, ag _ hm _ (by omega), h1, rflow_move hmove]

open OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **After the end.** Let a one-colour rule solve every admitted instance, and let its lone particles stay. In
the strip of width `W ≥ 2` with an end at height `m` above side `k`, for all rotations and every start:
* the group sweeps with a fixed step `F` along the strip, away from the end (so, if it came to the end
  before, it turns round and never comes back); or
* the third outcome occurs at this end: again and again the group is together, deeper and deeper in the
  strip, in a configuration from which it separates for ever in the strip without an end.
A group that stays near the end, or comes to it together again and again, is excluded. -/
theorem oneColourReturn_after_end (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) {j k : ZMod 6} (hk : Skew j k) {W : ℤ} (hW : 2 ≤ W) (m : ℤ) {s : Fin 3 → Node}
    (h0 : Start s) (hh : ∀ i, Cut j W k m (s i)) :
    (∃ F, hgt j F = 0 ∧ hgt k F < 0 ∧ Sweep rule K (Cut j W k m) (con s) F) ∨
    ∀ T : ℕ, ∃ r ≥ T, 3 ∣ r ∧ Together 17 (rflow rule K (Cut j W k m) (con s) r) ∧
      (∀ i, hgt k (rflow rule K (Cut j W k m) (con s) r i).head ≤ -T) ∧
      Apart (rflow rule K (Strip j W) (rflow rule K (Cut j W k m) (con s) r)) :=
  after_end hk hW m hsol hl h0 hh

end MobilityMatters.Survey.BlackHoleSearchAmoebots
