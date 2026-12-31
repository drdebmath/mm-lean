module

public import MobilityMatters.Survey.PatternSequences.Lights.Turns
public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricPlan
public import MobilityMatters.Survey.PatternSequences.Shared.DirectsimTrans

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S3: asymmetric starts with `α + μ + 6` colours

Hub task #6882, part of [Das2020Luminous] Theorem 17 (`model_lights_async`, #6844).  For a start of
symmetricity `q(Γ) = 1` one rule program, computed from the sequence, forms every feasible sequence
in every fair run of the ASYNC, non-rigid model with stale *Looks*, and it uses at most
`max (α(Γ)) (α(S)) + μ(S) + 6` colours, OFF counted.  This is the bound of `Theorem17Colours` for
these starts.  `Asymmetric.lean` (#6866) has the same result on the motion with `4 + 2 M m` colours.
**No survey row is proved here.**

**The rule is not the printed one.**  Algorithms 11-13 of the source (§IV-J, p. 90594-90595) are NOT
FORMALISED; their gaps are listed in `Asymmetric.lean`.  The pattern is signalled by the position of
one robot, as in design B of #6867, and repeated patterns by `μ(S)` colours.

## The rule (`Act`, `Main`)

`M = size3 S` is the largest size of a pattern, and at least 3.  For `q(Γ) = 1` there are `n ≥ 3`
robots (`three_le`), so `M ≤ n = α(Γ)`.
* **Colours**: `off`, `lead`; robot `0`: `init`, `form`, `done k` (`k < μ`); robot `1`: `one`,
  `away`; the signal robot: `up`, `down`; the others: `grp j`, `j ≤ M - 3`.  Together `M + μ + 6`.
* **Coordinates.**  Robot `0` has coordinate `0` and robot `1` has coordinate `1` (`co`, `pt`).  The
  *height* of a point is its real part, and its *lane* is its imaginary part after a shear, chosen
  so that different places of the signal robot are in different lanes.
* **Set-up.**  All robots OFF: the leader (`Leader`: the point at the centre, or the first view)
  takes `lead`.  If it stands on the centroid of the others it leaves that point, and then it is
  robot `0` (`init`).  The others take the colours of their ranks in the coordinates given by robot
  `0` and that centroid, the farthest first: robot `1`, the signal robot, the groups.  Nothing else
  happens while an OFF robot is seen.  The signal robot goes to height `0`, and `init`
  becomes `form`.
* **Round of pattern `i`.**  With `form` and the signal robot `up` at height `i`, the groups go to
  their places, all at the same time.  Then the signal robot crosses, at height `i`, to the lane of
  its own place and shows `down`; `form` becomes `done (occ i)`; it goes down to its place, and the
  pattern is formed.  Then it shows `up` and goes up its lane to the height of the next pattern, and
  `done` becomes `form`.
* **One-point pattern.**  All places are at robot `0`.  Robot `1` shows `away` and joins the others:
  formed.  The signal robot shows `up`, robot `1` leaves in any direction and shows `one` again.
* **Additional robots** (`n > M`) have the last group colour, whose place is one of the pattern.

**Why the state always tells the pattern** (`shows_iff`): in `form` the height does; in `done k` the
places of the groups and the lane give the pattern up to similarity, and `k` tells which of the
similar patterns it is.  **Stale *Looks*** (`Turns.lean`): in every state only one robot, or one set
of robots with fixed destinations, has something to do, and this stays true at every stop on the
way.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| Lemma 16, p. 90595, with the colours of eq. (1), p. 90595, read with `max (α(Γ)) (α(S))` | `asym_colours`, `asym_colours_engine` | PROVED for the rule `Act`, over `Feasible`, constant 6 |
| the same if only `size(S_i) ≤ n` is known: additional robots, occupied centre, one-point patterns | `colProg_solves`, `colProg_bound` | PROVED |
| `Theorem17Colours` for `q(Γ) > 1` | — | NOT STATED here (S4 to S7) |
| Algorithms 11-13, p. 90594-90595, as printed | — | NOT FORMALISED; `Act` takes their place |
| robots see colours but not their number, p. 90580, footnote 1 | `colProg_readsPairs` | PROVED |
| common chirality, p. 90579 | `Act.map` | PROVED |
| palette read from the sequence, p. 90578 | `colProg_c` (`M + μ(S) + 6` colours) | PROVED |
| for `q(Γ) = 1` a leader exists, also with an occupied centre | `exists_leader`, `Leader.unique` | PROVED |
| phase: from the start to the first signal | `setup_ends` | PROVED |
| phase: from the signal of pattern `i` to pattern `i` | `form_of_signal`, `Formed.sim` | PROVED |
| phase: from pattern `i` to the next signal | `signal_of_form` | PROVED |
| the places, lanes and occurrence numbers exist for every sequence | `exists_plan` | PROVED |

**Small cases.**  `n = 3` is included.  `n ≤ 2` does not occur with `q(Γ) = 1`: two points have
symmetricity `2`, and one robot admits no sequence (`three_le`).  The sequence of length `m = 1` is
excluded by the model (`SeqInstance.consecutive`).

**Simulation** (before the proof; *Look*, *Compute*, stops and arrival are separate events; four
kinds of schedules; occupied centres, additional robots, one-point patterns, repetitions): 1104
runs, no failure.  Three changed rules were caught: robots that act while an OFF robot is seen (24
failures), no test of the groups (only 1 failure), and colouring before the leader has stopped (the
run reaches a state in which the leader sees no OFF robot).

The order of the views in `Leader` is a well-order given by choice: a fixed function, the same for
all robots, but not an explicit formula.  `Das2015/LeaderClass.lean` has an explicit order; it is
not imported because of the import budget.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.AsymmetricColours

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps
open MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign (rel pgC_dirSim)
open MobilityMatters.Survey.PatternSequences.Lights.Turns (Null Harmless Quiet At Evt Later Heads
  Between arrived)

noncomputable section

open Classical

/-! ## Coordinates from two points -/

/-- The point with a given complex number. -/
def ofC (z : ℂ) : P := !₂[z.re, z.im]

theorem pgC_ofC (z : ℂ) : pgC (ofC z) = z := by
  apply Complex.ext <;> simp [pgC, ofC]

/-- `h` acts on complex numbers as `z ↦ t + k z`, `k ≠ 0`: a direct similarity. -/
def Sim (h : P → P) : Prop := ∃ k : ℂ, k ≠ 0 ∧ ∃ t : ℂ, ∀ x, pgC (h x) = t + k * pgC x

theorem sim_dirSim {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) : Sim (dirSim r θ b) :=
  ⟨_, mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _), pgC b, pgC_dirSim r θ b⟩

theorem Sim.dirSim {h : P → P} (hh : Sim h) : ∃ r > 0, ∃ (θ : ℝ) (b : P), h = dirSim r θ b := by
  obtain ⟨k, hk, t, H⟩ := hh
  refine ⟨‖k‖, norm_pos_iff.2 hk, k.arg, ofC t, funext fun x => pgC_injective ?_⟩
  rw [H, pgC_dirSim, pgC_ofC, Complex.norm_mul_exp_arg_mul_I]

/-- The coordinate of `x` when `a` has coordinate `0` and `b` has coordinate `1`. -/
def co (a b x : P) : ℂ := rel a x / rel a b

/-- The point with coordinate `z`. -/
def pt (a b : P) (z : ℂ) : P := ofC (pgC a + rel a b * z)

theorem rel_ne {a b : P} (h : a ≠ b) : rel a b ≠ 0 :=
  fun e => h (pgC_injective (sub_eq_zero.1 e)).symm

theorem rel_self (a : P) : rel a a = 0 := sub_self _

theorem co_pt {a b : P} (h : a ≠ b) (z : ℂ) : co a b (pt a b z) = z := by
  have := rel_ne h
  rw [co, pt, rel, pgC_ofC]; field_simp; ring

theorem pt_co {a b : P} (h : a ≠ b) (x : P) : pt a b (co a b x) = x := by
  have := rel_ne h
  apply pgC_injective
  rw [pt, pgC_ofC, co, mul_div_cancel₀ _ this, rel]; ring

theorem pt_inj {a b : P} (h : a ≠ b) {z z' : ℂ} (e : pt a b z = pt a b z') : z = z' := by
  rw [← co_pt h z, e, co_pt h]

theorem co_inj {a b : P} (h : a ≠ b) {x y : P} (e : co a b x = co a b y) : x = y := by
  rw [← pt_co h x, e, pt_co h]

theorem pt_zero (a b : P) : pt a b 0 = a := pgC_injective (by rw [pt, pgC_ofC]; ring)
theorem pt_one (a b : P) : pt a b 1 = b := pgC_injective (by rw [pt, pgC_ofC, rel]; ring)
theorem co_self (a b : P) : co a b a = 0 := by rw [co, rel_self, zero_div]

/-- Coordinates are affine on a segment. -/
theorem co_seg (a b : P) {x D q : P} (h : q ∈ segment ℝ x D) :
    ∃ s t : ℝ, s + t = 1 ∧ co a b q = s * co a b x + t * co a b D := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := h
  refine ⟨s, t, hst, ?_⟩
  have e : pgC (s • x + t • D) = s * pgC x + t * pgC D := by
    apply Complex.ext <;> simp [pgC]
  have h1 : (s : ℂ) + t = 1 := by exact_mod_cast hst
  simp only [co, rel, e]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  linear_combination (pgC a) * h1

section SimLemmas
variable {h : P → P} (hh : Sim h)
include hh

theorem Sim.inj : Function.Injective h := by
  obtain ⟨k, hk, t, H⟩ := hh
  intro x y e
  have := congrArg pgC e
  rw [H, H] at this
  exact pgC_injective (mul_left_cancel₀ hk (add_left_cancel this))

theorem Sim.rel : ∃ k : ℂ, k ≠ 0 ∧ ∀ a x, rel (h a) (h x) = k * rel a x := by
  obtain ⟨k, hk, t, H⟩ := hh
  exact ⟨k, hk, fun a x => by simp only [SymmetricDesign.rel, H]; ring⟩

theorem Sim.co (a b x : P) : co (h a) (h b) (h x) = co a b x := by
  obtain ⟨k, hk, H⟩ := hh.rel
  rw [AsymmetricColours.co, H, H, mul_div_mul_left _ _ hk, AsymmetricColours.co]

theorem Sim.pt (a b : P) (z : ℂ) : h (pt a b z) = pt (h a) (h b) z := by
  obtain ⟨k, hk, t, H⟩ := hh
  apply pgC_injective
  simp only [AsymmetricColours.pt, H, pgC_ofC, SymmetricDesign.rel]; ring

theorem Sim.centroid {V : Finset P} (hV : V.Nonempty) :
    centroid (V.image h) = h (centroid V) := by
  have hi := hh.inj
  obtain ⟨k, hk, t, H⟩ := hh
  have hn : (V.card : ℂ) ≠ 0 := by exact_mod_cast hV.card_pos.ne'
  apply pgC_injective
  rw [H, pgC_centroid, pgC_centroid, Finset.card_image_of_injective _ hi,
    Finset.sum_image fun x _ y _ e => hi e]
  simp only [H, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

end SimLemmas

theorem Sim.comp {h h' : P → P} (hh : Sim h) (hh' : Sim h') : Sim fun x => h (h' x) := by
  obtain ⟨k, hk, t, H⟩ := hh
  obtain ⟨k', hk', t', H'⟩ := hh'
  exact ⟨k * k', mul_ne_zero hk hk', t + k * t', fun x => by rw [H, H']; ring⟩

/-- The map that keeps the coordinates and changes the two reference points. -/
theorem sim_pt_co {e e' a b : P} (he : e ≠ e') (h : a ≠ b) : Sim fun x => pt a b (co e e' x) := by
  have h1 := rel_ne he
  have h2 := rel_ne h
  refine ⟨rel a b / rel e e', div_ne_zero h2 h1, pgC a - rel a b / rel e e' * pgC e, fun x => ?_⟩
  show pgC (pt a b (co e e' x)) = _
  rw [pt, pgC_ofC, co, show rel e x = pgC x - pgC e from rfl]; ring

theorem directSim_of_sim {V W : Finset P} {h : P → P} (hh : Sim h) (e : W = V.image h) :
    DirectSim V W := by
  obtain ⟨r, hr, θ, b, rfl⟩ := hh.dirSim
  exact ⟨r, hr, θ, b, e⟩

/-- Two sets with the same coordinates are directly similar. -/
theorem directSim_of_coords {Z : Finset ℂ} {V W : Finset P} {e e' a b : P} (he : e ≠ e')
    (h : a ≠ b) (hV : V = Z.image (pt e e')) (hW : W = Z.image (pt a b)) : DirectSim V W := by
  refine directSim_of_sim (sim_pt_co he h) ?_
  rw [hV, hW, Finset.image_image]
  exact Finset.image_congr fun z _ => by simp [co_pt he]

theorem directSim_of_card_one {V W : Finset P} (hV : V.card = 1) (hW : W.card = 1) :
    DirectSim V W := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hV
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hW
  refine directSim_of_sim (h := fun x => ofC (pgC b - pgC a + 1 * pgC x))
    ⟨1, one_ne_zero, pgC b - pgC a, fun x => pgC_ofC _⟩ ?_
  rw [Finset.image_singleton, Finset.singleton_inj]
  exact pgC_injective (by rw [pgC_ofC]; ring)

/-! ## The leader of an asymmetric set -/

/-- The set as `x` sees it: centre `0`, own point `1`. -/
def view (V : Finset P) (x : P) : Finset ℂ :=
  V.image fun y => rel (centroid V) y / rel (centroid V) x

/-- `x` is the **leader** of `V`: the point at the centre, or else the point with the first view, in
a fixed well-order of the finite sets of complex numbers. -/
def Leader (V : Finset P) (x : P) : Prop :=
  x ∈ V ∧ (centroid V ∈ V → x = centroid V) ∧
    (centroid V ∉ V → ∀ y ∈ V, ¬ WellOrderingRel (view V y) (view V x))

theorem Sim.view {h : P → P} (hh : Sim h) {V : Finset P} (hV : V.Nonempty) (x : P) :
    view (V.image h) (h x) = view V x := by
  obtain ⟨k, hk, H⟩ := hh.rel
  rw [AsymmetricColours.view, AsymmetricColours.view, hh.centroid hV, Finset.image_image]
  exact Finset.image_congr fun y _ => by
    simp only [Function.comp_apply, H, mul_div_mul_left _ _ hk]

theorem Leader.map {h : P → P} (hh : Sim h) {V : Finset P} {x : P} (H : Leader V x) :
    Leader (V.image h) (h x) := by
  obtain ⟨h1, h2, h3⟩ := H
  have hV : V.Nonempty := ⟨x, h1⟩
  refine ⟨Finset.mem_image_of_mem h h1, fun hc => ?_, fun hc y hy => ?_⟩
  · rw [hh.centroid hV] at hc ⊢
    rw [h2 (hh.inj.mem_finset_image.1 hc)]
  · obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    rw [hh.centroid hV, hh.inj.mem_finset_image] at hc
    rw [hh.view hV, hh.view hV]
    exact h3 hc y hy'

theorem exists_leader {V : Finset P} (hV : V.Nonempty) : ∃ x, Leader V x := by
  by_cases hc : centroid V ∈ V
  · exact ⟨_, hc, fun _ => rfl, fun h => absurd hc h⟩
  · have wf : WellFounded (WellOrderingRel (α := Finset ℂ)) :=
      WellOrderingRel.isWellOrder.wf
    obtain ⟨_, ⟨x, hx, rfl⟩, hm⟩ := wf.has_min
      (view V '' V) (hV.to_set.image _)
    exact ⟨x, hx, fun h => absurd h hc, fun _ y hy => hm _ ⟨y, hy, rfl⟩⟩

/-- With symmetricity `1` and a free centre, only the factor `1` maps the set into itself. -/
theorem factor_eq_one {V : Finset P} (hq : symQ V = 1) (hc : centroid V ∉ V) {u : ℂ}
    (hu : ∀ x ∈ V, ∃ y ∈ V, rel (centroid V) y = u * rel (centroid V) x) : u = 1 := by
  have h0 : ∀ x ∈ V, rel (centroid V) x ≠ 0 := fun x hx => rel_ne fun e => hc (e ▸ hx)
  obtain ⟨x0, hx0⟩ : V.Nonempty := Finset.card_pos.1 (by have := symQ_le_card V; omega)
  have hpow : ∀ j : ℕ, ∀ x ∈ V, ∃ y ∈ V, rel (centroid V) y = u ^ j * rel (centroid V) x := by
    intro j
    induction j with
    | zero => exact fun x hx => ⟨x, hx, by simp⟩
    | succ j ih =>
      intro x hx
      obtain ⟨y, hy, e⟩ := ih x hx
      obtain ⟨z, hz, e'⟩ := hu y hy
      exact ⟨z, hz, by rw [e', e]; ring⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy, e⟩ := hu x0 hx0
    exact h0 y hy (by rw [e, zero_mul])
  choose f hf hfe using fun j => hpow j x0 hx0
  have hfi : ∀ i j, f i = f j → u ^ i = u ^ j := fun i j e => by
    have := hfe i
    rw [e, hfe j] at this
    exact (mul_right_cancel₀ (h0 x0 hx0) this).symm
  have hfin : IsOfFinOrder u := by
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun j => (⟨f j, hf j⟩ : V)
    have e := hfi i j (congrArg Subtype.val e)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (Subtype.ext (by
        have := hfe i; rw [e, ← hfe j] at this
        exact (co_inj (a := centroid V) (b := x0) (fun h => hc (h ▸ hx0)) (by
          rw [co, co, this])).symm)) e.symm (by omega)
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨j - i, by omega, ?_⟩
    have h1 : u ^ i * u ^ (j - i) = u ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, ← e, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero _ hu0) h1
  by_contra hne
  set k := orderOf u with hk
  have hk0 : 0 < k := hfin.orderOf_pos
  have hk1 : k ≠ 1 := fun e => hne (orderOf_eq_one_iff.1 e)
  have hp : IsPrimitiveRoot u k := IsPrimitiveRoot.orderOf u
  have : NeZero k := ⟨hk0.ne'⟩
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one (pgZ_prim hk0.ne').pow_eq_one
  have hrot : IsRotSym V k := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun x hx => ?_) ?_
    · obtain ⟨y, hy, e⟩ := hpow i x hx
      have : rotAbout (centroid V) (2 * Real.pi / k) x = y := by
        apply pgC_injective
        rw [pgC_rot_one, ← hi]
        have e : pgC y - pgC (centroid V) = u ^ i * (pgC x - pgC (centroid V)) := e
        linear_combination -e
      rwa [this]
    · rw [Finset.card_image_of_injective]
      intro x y e
      have e := congrArg pgC e
      rw [pgC_rot_one, pgC_rot_one] at e
      have := mul_left_cancel₀ (pgZ_ne_zero k) (add_left_cancel e)
      exact pgC_injective (sub_left_injective this)
  have hcard : k ≤ V.card := by
    rw [← Finset.card_range k]
    exact Finset.card_le_card_of_injOn f (fun j _ => hf j) fun i hi j hj e =>
      hp.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) (hfi i j e)
  have := le_symQ hk0 hcard hc hrot
  omega

/-- **An asymmetric set has one leader.** -/
theorem Leader.unique {V : Finset P} (hq : symQ V = 1) {x y : P} (hx : Leader V x)
    (hy : Leader V y) : x = y := by
  by_cases hc : centroid V ∈ V
  · rw [hx.2.1 hc, hy.2.1 hc]
  have h0 : ∀ x ∈ V, rel (centroid V) x ≠ 0 := fun x hx => rel_ne fun e => hc (e ▸ hx)
  have e : view V x = view V y := by
    rcases trichotomous_of WellOrderingRel (view V x) (view V y) with h | h | h
    · exact absurd h (hy.2.2 hc x hx.1)
    · exact h
    · exact absurd h (hx.2.2 hc y hy.1)
  have hu := factor_eq_one hq hc (u := rel (centroid V) y / rel (centroid V) x) fun z hz => by
    have : rel (centroid V) z / rel (centroid V) x ∈ view V y := by
      rw [← e]; exact Finset.mem_image_of_mem _ hz
    obtain ⟨z', hz', h⟩ := Finset.mem_image.1 this
    refine ⟨z', hz', ?_⟩
    have h1 := h0 x hx.1
    have h2 := h0 y hy.1
    field_simp at h ⊢
    linear_combination h
  have := (div_eq_one_iff_eq (h0 x hx.1)).1 hu
  exact (pgC_injective (sub_left_injective this)).symm

/-! ## Ranks from two reference points -/

/-- The order of the coordinates: farthest from `0` first. -/
def key (z : ℂ) : ℝ ×ₗ (ℝ ×ₗ ℝ) := toLex (-Complex.normSq z, toLex (z.re, z.im))

theorem key_inj {z z' : ℂ} (h : key z = key z') : z = z' := by
  have h := congrArg Prod.snd (toLex.injective h)
  have h := toLex.injective h
  exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The rank of `x` in `O`, in the coordinates with `a` at `0` and `c` at `1`. -/
def ord (a c : P) (O : Finset P) (x : P) : ℕ :=
  (O.filter fun y => key (co a c y) < key (co a c x)).card

theorem Sim.ord {h : P → P} (hh : Sim h) (a c : P) (O : Finset P) (x : P) :
    ord (h a) (h c) (O.image h) (h x) = ord a c O x := by
  rw [AsymmetricColours.ord, Finset.filter_image, Finset.card_image_of_injective _ hh.inj]
  simp only [hh.co, AsymmetricColours.ord]

theorem ord_lt {a c : P} {O : Finset P} {x : P} (hx : x ∈ O) : ord a c O x < O.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, lt_irrefl _⟩)

theorem ord_inj {a c : P} (h : a ≠ c) {O : Finset P} {x y : P} (hx : x ∈ O) (hy : y ∈ O)
    (e : ord a c O x = ord a c O y) : x = y := by
  have mono : ∀ x ∈ O, ∀ y, key (co a c x) < key (co a c y) → ord a c O x < ord a c O y := by
    intro x hx y hxy
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨x, ?_, ?_⟩)
    · exact fun z hz => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2.trans hxy⟩
    · exact Finset.mem_filter.2 ⟨hx, hxy⟩
    · simp
  rcases lt_trichotomy (key (co a c x)) (key (co a c y)) with h' | h' | h'
  · exact absurd e (mono x hx y h').ne
  · exact co_inj h (key_inj h')
  · exact absurd e (mono y hy x h').ne'

theorem ord_surj {a c : P} (h : a ≠ c) {O : Finset P} {k : ℕ} (hk : k < O.card) :
    ∃ x ∈ O, ord a c O x = k := by
  have hs : O.image (ord a c O) = Finset.range O.card := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun x hx => Finset.mem_range.2 (ord_lt hx)) ?_
    rw [Finset.card_range, Finset.card_image_of_injOn fun x hx y hy e => ord_inj h hx hy e]
  have := Finset.mem_range.2 hk
  rw [← hs] at this
  exact Finset.mem_image.1 this

/-- The point of rank `0` is not at `a`. -/
theorem ord_zero_ne {a c : P} (h : a ≠ c) {O : Finset P} (hO : 2 ≤ O.card) {x : P}
    (e : ord a c O x = 0) : x ≠ a := by
  rintro rfl
  obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by omega : 1 < O.card) x
  have h1 := Finset.card_eq_zero.1 e
  have h2 : y ∈ O.filter fun y => key (co x c y) < key (co x c x) := by
    refine Finset.mem_filter.2 ⟨hy, Prod.Lex.toLex_lt_toLex.2 (.inl ?_)⟩
    have : co x c y ≠ 0 := fun h0 => hne (co_inj h (h0.trans (co_self x c).symm))
    simp only [co_self, map_zero, neg_zero, Left.neg_neg_iff]
    exact Complex.normSq_pos.2 this
  rw [h1] at h2
  exact absurd h2 (Finset.notMem_empty _)

/-! ## The colours and the plan -/

/-- The colours: eight service colours, `μ` numbers of an occurrence, `g + 1` groups. -/
inductive Col (g μ : ℕ) where
  /-- the colour at the start -/
  | off
  /-- the leader of the start, before it is robot `0` -/
  | lead
  /-- robot `0` during the set-up -/
  | init
  /-- robot `0`: the height of the signal robot names the pattern to form -/
  | form
  /-- robot `0`: the last pattern is occurrence `k` in its similarity class -/
  | done (k : Fin μ)
  /-- robot `1`, at rest -/
  | one
  /-- robot `1`, on its way to robot `0` or away from it (one-point patterns) -/
  | away
  /-- the signal robot, on its way to a signal -/
  | up
  /-- the signal robot, on its way to its place -/
  | down
  /-- the other robots -/
  | grp (j : Fin (g + 1))
  deriving DecidableEq

variable {g μ m n : ℕ}

/-- The colours as a sum of finite types. -/
def colEquiv (g μ : ℕ) : Col g μ ≃ Fin 8 ⊕ Fin μ ⊕ Fin (g + 1) where
  toFun
    | .off => .inl 0
    | .lead => .inl 1
    | .init => .inl 2
    | .form => .inl 3
    | .one => .inl 4
    | .away => .inl 5
    | .up => .inl 6
    | .down => .inl 7
    | .done k => .inr (.inl k)
    | .grp j => .inr (.inr j)
  invFun
    | .inl 0 => .off
    | .inl 1 => .lead
    | .inl 2 => .init
    | .inl 3 => .form
    | .inl 4 => .one
    | .inl 5 => .away
    | .inl 6 => .up
    | .inl 7 => .down
    | .inr (.inl k) => .done k
    | .inr (.inr j) => .grp j
  left_inv c := by cases c <;> rfl
  right_inv c := by
    rcases c with c | c | c
    · fin_cases c <;> rfl
    · rfl
    · rfl

instance (g μ : ℕ) : Fintype (Col g μ) := .ofEquiv _ (colEquiv g μ).symm

theorem card_col (g μ : ℕ) : Fintype.card (Col g μ) = g + 3 + μ + 6 := by
  rw [Fintype.card_congr (colEquiv g μ)]
  simp
  omega

/-- Which robot shows a colour: `1` robot `0`, `2` robot `1`, `3` the signal robot, `4` a group. -/
def kind : Col g μ → ℕ
  | .off => 0
  | .lead => 0
  | .init => 1
  | .form => 1
  | .done _ => 1
  | .one => 2
  | .away => 2
  | .up => 3
  | .down => 3
  | .grp _ => 4

/-- The **plan**: the places in the coordinates of the robots `0` and `1`, for every pattern. -/
structure Pl (m g μ : ℕ) where
  /-- the place of group `j` in pattern `i` -/
  tar : Fin m → Fin (g + 1) → ℂ
  /-- the place of the signal robot in pattern `i`; `0` for a one-point pattern -/
  lead : Fin m → ℂ
  /-- the number of pattern `i` among the patterns similar to it -/
  occ : Fin m → Fin μ
  /-- the slope of the lanes -/
  t : ℝ

/-- The pattern after `i`, cyclically. -/
def nxt (i : Fin m) : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩

namespace Pl
variable (p : Pl m g μ)

/-- The lane of a point; the lines of slope `t` are the lanes. -/
def lane (z : ℂ) : ℝ := z.im - p.t * z.re

/-- In the lane of the place `lead i`, at the height `j` that signals pattern `j`. -/
def abv (i j : Fin m) : ℂ := ⟨j.1, p.lane (p.lead i) + p.t * j.1⟩

theorem re_abv (i j : Fin m) : (p.abv i j).re = j.1 := rfl

theorem lane_abv (i j : Fin m) : p.lane (p.abv i j) = p.lane (p.lead i) := by
  simp [lane, abv]

end Pl

/-! ## The rule -/

/-- The state shows pattern `i`: the groups are at its places (`T i`), its occurrence number is `k`,
and the signal robot, at `u`, is in the lane of its place. -/
def Shows (p : Pl m g μ) (T : Fin m → Prop) (a b u : P) (k : Fin μ) (i : Fin m) : Prop :=
  T i ∧ p.occ i = k ∧ p.lane (co a b u) = p.lane (p.lead i)

/-- **The rule after the set-up.**  Robot `0` is at `a`, robot `1` at `b`, the signal robot at `u`,
with the first three colours; `T i` says that the groups are at their places of pattern `i`.
A robot at `x` with the fourth colour may take the colour `l'` and go to `D`. -/
def Main (p : Pl m g μ) (T : Fin m → Prop) (a b u : P) :
    Col g μ → Col g μ → Col g μ → Col g μ → P → Col g μ → P → Prop
  | .init, .one, .up, .up, _, l', D => l' = .up ∧ D = a
  | .init, .one, .up, .init, x, l', D => u = a ∧ l' = .form ∧ D = x
  | .form, .one, .up, .grp j, _, l', D =>
      ∃ i : Fin m, (co a b u).re = i.1 ∧ l' = .grp j ∧ D = pt a b (p.tar i j)
  | .form, .one, .up, .up, x, l', D => ∃ i : Fin m, (co a b u).re = i.1 ∧ T i ∧
      ((u ≠ pt a b (p.abv i i) ∧ l' = .up ∧ D = pt a b (p.abv i i)) ∨
        (u = pt a b (p.abv i i) ∧ l' = .down ∧ D = x))
  | .form, .one, .down, .form, x, l', D => ∃ i : Fin m, (co a b u).re = i.1 ∧ T i ∧
      u = pt a b (p.abv i i) ∧ l' = .done (p.occ i) ∧ D = x
  | .done k, .one, .down, .down, x, l', D => ∃ i, Shows p T a b u k i ∧
      ((u ≠ pt a b (p.lead i) ∧ l' = .down ∧ D = pt a b (p.lead i)) ∨
        (u = pt a b (p.lead i) ∧ p.lead i ≠ 0 ∧ l' = .up ∧ D = x))
  | .done k, .one, .down, .one, x, l', D => ∃ i, Shows p T a b u k i ∧
      u = pt a b (p.lead i) ∧ p.lead i = 0 ∧ l' = .away ∧ D = x
  | .done _, .away, .down, .away, _, l', D => b ≠ a ∧ l' = .away ∧ D = a
  | .done _, .away, .down, .down, x, l', D => b = a ∧ u = a ∧ l' = .up ∧ D = x
  | .done _, .away, .up, .away, x, l', D =>
      (b = a ∧ l' = .away ∧ D ≠ x) ∨ (b ≠ a ∧ l' = .one ∧ D = x)
  | .done k, .one, .up, .up, _, l', D => ∃ i, Shows p T a b u k i ∧
      u ≠ pt a b (p.abv i (nxt i)) ∧ l' = .up ∧ D = pt a b (p.abv i (nxt i))
  | .done k, .one, .up, .done _, x, l', D => ∃ i, Shows p T a b u k i ∧
      u = pt a b (p.abv i (nxt i)) ∧ l' = .form ∧ D = x
  | _, _, _, _, _, _, _ => False

/-- The colours of the set-up, by rank. -/
def role (k : ℕ) : Col g μ :=
  if k = 0 then .one else if k = 1 then .up else .grp ⟨min (k - 2) g, by omega⟩

/-- The points of the robots with a colour in `s`. -/
def At' (V : Finset (P × Col g μ)) (s : Col g μ → Prop) : Finset P :=
  (V.filter fun a => s a.2).image Prod.fst

theorem mem_At' {V : Finset (P × Col g μ)} {s : Col g μ → Prop} {q : P} :
    q ∈ At' V s ↔ ∃ c, (q, c) ∈ V ∧ s c := by
  simp [At']

/-- The groups that are seen are at their places of pattern `i`. -/
def Tar (p : Pl m g μ) (V : Finset (P × Col g μ)) (a b : P) (i : Fin m) : Prop :=
  ∀ q j, (q, Col.grp j) ∈ V → q = pt a b (p.tar i j)

/-- **The rule.**  `Act p V x l l' D`: a robot at `x` with colour `l` that sees the pairs `V` may
take the colour `l'` and go to `D`.  A robot without such an answer keeps its colour and stays. -/
inductive Act (p : Pl m g μ) (V : Finset (P × Col g μ)) (x : P) : Col g μ → Col g μ → P → Prop
  /-- all robots are OFF: the leader takes its colour -/
  | leader (h : ∀ a ∈ V, a.2 = .off) (hx : Leader (At' V (· = .off)) x) : Act p V x .off .lead x
  /-- the leader leaves the centroid of the others -/
  | leave (D : P) (hO : (At' V (· = .off)).Nonempty) (h : x = centroid (At' V (· = .off)))
      (hD : D ≠ x) : Act p V x .lead .lead D
  /-- the leader becomes robot `0` -/
  | zero (hO : (At' V (· = .off)).Nonempty) (h : x ≠ centroid (At' V (· = .off))) :
      Act p V x .lead .init x
  /-- the others take the colours of their ranks -/
  | paint (a : P) (ha : (a, .init) ∈ V) (hO : (At' V (· ≠ .init)).Nonempty) :
      Act p V x .off (role (ord a (centroid (At' V (· ≠ .init))) (At' V (· ≠ .init)) x)) x
  /-- the rule after the set-up -/
  | main (a b u : P) (fc oc lc l l' : Col g μ) (D : P) (hn : ∀ q, (q, .off) ∉ V)
      (h0 : (a, fc) ∈ V) (h1 : (b, oc) ∈ V) (h2 : (u, lc) ∈ V)
      (hk : kind fc = 1 ∧ kind oc = 2 ∧ kind lc = 3)
      (h : Main p (Tar p V a b) a b u fc oc lc l x l' D) : Act p V x l l' D

section Map
variable {h : P → P} (hh : Sim h)
include hh

/-- The pairs seen after the direct similarity `h`. -/
abbrev mapV (h : P → P) (V : Finset (P × Col g μ)) : Finset (P × Col g μ) :=
  V.image fun a => (h a.1, a.2)

theorem mem_mapV {V : Finset (P × Col g μ)} {q : P} {c : Col g μ} :
    (h q, c) ∈ mapV h V ↔ (q, c) ∈ V := by
  simp only [Finset.mem_image, Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨a, b, h1, h2, h3⟩ => hh.inj h2 ▸ h3 ▸ h1, fun h => ⟨q, c, h, rfl, rfl⟩⟩

omit hh in
theorem snd_mapV {V : Finset (P × Col g μ)} {q : P} {c : Col g μ} (H : (q, c) ∈ mapV h V) :
    ∃ y, q = h y ∧ (y, c) ∈ V := by
  simp only [Finset.mem_image, Prod.mk.injEq, Prod.exists] at H
  obtain ⟨a, b, h1, rfl, rfl⟩ := H
  exact ⟨a, rfl, h1⟩

omit hh in
theorem at'_map (V : Finset (P × Col g μ)) (s : Col g μ → Prop) :
    At' (mapV h V) s = (At' V s).image h := by
  ext q
  constructor
  · intro H
    obtain ⟨c, H, hc⟩ := mem_At'.1 H
    obtain ⟨y, rfl, hy⟩ := snd_mapV H
    exact Finset.mem_image_of_mem h (mem_At'.2 ⟨c, hy, hc⟩)
  · intro H
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 H
    obtain ⟨c, hy, hc⟩ := mem_At'.1 hy
    exact mem_At'.2 ⟨c, Finset.mem_image.2 ⟨(y, c), hy, rfl⟩, hc⟩

theorem tar_map (p : Pl m g μ) (V : Finset (P × Col g μ)) (a b : P) :
    Tar p (mapV h V) (h a) (h b) = Tar p V a b := by
  funext i
  refine propext ⟨fun H q j hq => ?_, fun H q j hq => ?_⟩
  · have := H (h q) j ((mem_mapV hh).2 hq)
    rw [← hh.pt] at this
    exact hh.inj this
  · obtain ⟨y, rfl, hy⟩ := snd_mapV hq
    rw [H y j hy, hh.pt]

theorem Main.map {p : Pl m g μ} {T : Fin m → Prop} {a b u x D : P} {fc oc lc l l' : Col g μ}
    (H : Main p T a b u fc oc lc l x l' D) :
    Main p T (h a) (h b) (h u) fc oc lc l (h x) l' (h D) := by
  revert H
  unfold Main
  split <;> intro H <;> first
    | exact H.elim
    | simpa only [Shows, hh.co, ← hh.pt, hh.inj.eq_iff, ne_eq] using H

/-- **The rule commutes with direct similarities**: robots with a common chirality can follow it. -/
theorem Act.map {p : Pl m g μ} {V : Finset (P × Col g μ)} {x D : P} {l l' : Col g μ}
    (H : Act p V x l l' D) : Act p (mapV h V) (h x) l l' (h D) := by
  cases H with
  | leader h1 h2 =>
    refine .leader (fun a ha => ?_) (by rw [at'_map]; exact h2.map hh)
    obtain ⟨y, -, hy⟩ := snd_mapV (q := a.1) (c := a.2) ha
    exact h1 (y, a.2) hy
  | leave _ hO h1 h2 =>
    exact .leave _ (by rw [at'_map]; exact hO.image h)
      (by rw [at'_map, hh.centroid hO, ← h1]) (hh.inj.ne h2)
  | zero hO h1 =>
    exact .zero (by rw [at'_map]; exact hO.image h)
      (by rw [at'_map, hh.centroid hO]; exact hh.inj.ne h1)
  | paint a ha hO =>
    have := Act.paint (p := p) (x := h x) (h a) ((mem_mapV hh).2 ha)
      (by rw [at'_map]; exact hO.image h)
    rwa [at'_map, hh.centroid hO, hh.ord] at this
  | main a b u fc oc lc _ _ _ hn h0 h1 h2 hk H =>
    refine .main (h a) (h b) (h u) fc oc lc _ _ _ (fun q hq => ?_) ((mem_mapV hh).2 h0)
      ((mem_mapV hh).2 h1) ((mem_mapV hh).2 h2) hk (by rw [tar_map hh]; exact H.map hh)
    obtain ⟨y, -, hy⟩ := snd_mapV hq
    exact hn _ hy

end Map

/-! ## The rule as a rule program -/

/-- The numbering of the colours. -/
def num (g μ : ℕ) : Col g μ ≃ Fin (Fintype.card (Col g μ)) := Fintype.equivFin _

/-- The pairs with named colours. -/
def named (V : Finset (P × Fin (Fintype.card (Col g μ)))) : Finset (P × Col g μ) :=
  V.image fun a => (a.1, (num g μ).symm a.2)

/-- The rule on numbered colours. -/
def colQ (p : Pl m g μ) (V : Finset (P × Fin (Fintype.card (Col g μ)))) (x : P)
    (l : Fin (Fintype.card (Col g μ))) : Set (Fin (Fintype.card (Col g μ)) × P) :=
  {o | Act p (named V) x ((num g μ).symm l) ((num g μ).symm o.1) o.2}

/-- **The rule program of a plan.**  It reads only the set of the occupied pairs. -/
def planProg (p : Pl m g μ) : RuleProg :=
  RuleProg.ofPairs (num g μ .off) (colQ p) fun r hr θ b V x l l' D hD => by
    have h := Act.map (sim_dirSim hr θ b) (show Act p (named V) x _ _ _ from hD)
    have e : mapV (dirSim r θ b) (named V) =
        named (V.image fun a => (dirSim r θ b a.1, a.2)) := by
      simp only [mapV, named, Finset.image_image, Function.comp_def]
    rw [e] at h
    exact h

/-- The program reads only the set of the occupied pairs. -/
theorem planProg_readsPairs (p : Pl m g μ) : (planProg p).ReadsPairs :=
  RuleProg.ofPairs_readsPairs _ _ _

/-- A configuration with named colours. -/
abbrev Cfg (n g μ : ℕ) := Fin n → P × Col g μ

/-- The pairs of a configuration. -/
def seen (D : Cfg n g μ) : Finset (P × Col g μ) := Finset.univ.image D

theorem mem_seen {D : Cfg n g μ} {a : P × Col g μ} : a ∈ seen D ↔ ∃ j, D j = a := by
  simp [seen]

/-- The same configuration with numbered colours. -/
def enc (D : Cfg n g μ) : Snap n (Fintype.card (Col g μ)) := fun j => ((D j).1, num g μ (D j).2)

/-- A configuration with numbered colours, with the names. -/
def dec (C : Snap n (Fintype.card (Col g μ))) : Cfg n g μ :=
  fun j => ((C j).1, (num g μ).symm (C j).2)

theorem enc_dec (C : Snap n (Fintype.card (Col g μ))) : enc (dec C) = C := by
  funext j; simp [enc, dec]

theorem dec_enc (D : Cfg n g μ) : dec (enc D) = D := by
  funext j; simp [enc, dec]

theorem enc_update (D : Cfg n g μ) (i : Fin n) (y : P) (l : Col g μ) :
    enc (Function.update D i (y, l)) = Function.update (enc D) i (y, num g μ l) := by
  funext j
  by_cases h : j = i
  · subst h; simp [enc]
  · simp [enc, h]

variable {p : Pl m g μ}

/-- The actions of robot `j` in the configuration `D`. -/
def Do (p : Pl m g μ) (D : Cfg n g μ) (j : Fin n) (l : Col g μ) (y : P) : Prop :=
  Act p (seen D) (D j).1 (D j).2 l y

/-- The answers of the program: the actions, or no change when there is no action. -/
theorem answer_iff (D : Cfg n g μ) (j : Fin n) (o) :
    o ∈ (planProg p).R (obs (enc D)) (enc D j).1 (enc D j).2 ↔
      (∃ l y, o = (num g μ l, y) ∧ Do p D j l y) ∨
        ((¬ ∃ l y, Do p D j l y) ∧ o = ((enc D j).2, (enc D j).1)) := by
  have hs : named (pairs (obs (enc D))) = seen D := by
    rw [pairs_obs]
    simp only [named, enc, seen, Finset.image_image, Function.comp_def, Equiv.symm_apply_apply]
  have key : ∀ l y, (num g μ l, y) ∈ colQ p (pairs (obs (enc D))) (enc D j).1 (enc D j).2 ↔
      Do p D j l y := fun l y => by
    show Act p (named (pairs (obs (enc D)))) (D j).1 ((num g μ).symm (num g μ (D j).2))
      ((num g μ).symm (num g μ l)) y ↔ _
    rw [hs, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  show o ∈ orStay (fun C => colQ p (pairs C)) (obs (enc D)) (enc D j).1 (enc D j).2 ↔ _
  by_cases hne : (colQ p (pairs (obs (enc D))) (enc D j).1 (enc D j).2).Nonempty
  · rw [orStay_of_nonempty hne]
    obtain ⟨⟨l0, y0⟩, h0⟩ := hne
    obtain ⟨l0, rfl⟩ := (num g μ).surjective l0
    obtain ⟨l, y⟩ := o
    obtain ⟨l, rfl⟩ := (num g μ).surjective l
    refine (key l y).trans ?_
    constructor
    · exact fun h => .inl ⟨l, y, rfl, h⟩
    · rintro (⟨l', y', e, h⟩ | ⟨h, -⟩)
      · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        rwa [(num g μ).injective e1]
      · exact absurd ⟨l0, y0, (key _ _).1 h0⟩ h
  · rw [orStay_of_empty hne]
    constructor
    · exact fun h => .inr ⟨fun ⟨l, y, h⟩ => hne ⟨_, (key l y).2 h⟩, h⟩
    · rintro (⟨l', y', e, h⟩ | ⟨-, h⟩)
      · exact absurd ⟨_, (key _ _).2 h⟩ hne
      · exact h

/-- Every action of robot `j` in `D` keeps its colour and its point. -/
def Stay (p : Pl m g μ) (D : Cfg n g μ) (j : Fin n) : Prop :=
  ∀ l y, Do p D j l y → l = (D j).2 ∧ y = (D j).1

theorem Stay.null {D : Cfg n g μ} {j : Fin n} (h : Stay p D j) :
    Null (planProg p).R (enc D) j := by
  intro o ho
  rcases (answer_iff D j o).1 ho with ⟨l, y, rfl, h'⟩ | ⟨-, h'⟩
  · obtain ⟨rfl, rfl⟩ := h l y h'; rfl
  · exact h'

/-! ## The run as a sequence of actions -/

section Seq
variable (G : ℕ → GS n (Fintype.card (Col g μ)))

/-- From `D` the run comes, now or later, to a configuration with `X`, with no old decision
pending. -/
def To (D : Cfg n g μ) (X : Cfg n g μ → Prop) : Prop :=
  ∀ t, At G t (enc D) → ∃ t' ≥ t, ∃ D', At G t' (enc D') ∧ X D'

variable {G} {D : Cfg n g μ} {X Y : Cfg n g μ → Prop}

theorem To.refl (h : X D) : To G D X := fun t ht => ⟨t, le_rfl, D, ht, h⟩

theorem To.trans (h : To G D X) (h' : ∀ D', X D' → To G D' Y) : To G D Y := fun t ht => by
  obtain ⟨t', h1, D', h2, h3⟩ := h t ht
  obtain ⟨t'', h4, h5⟩ := h' D' h3 t' h2
  exact ⟨t'', h1.trans h4, h5⟩

theorem To.next {D' : Cfg n g μ} (h : To G D (· = D')) (h' : To G D' Y) : To G D Y :=
  h.trans fun _ e => e ▸ h'

variable (hg : Run (planProg p).R G) (hf : Fair G)
include hg hf

/-- One robot changes its colour. -/
theorem to_still (r : Fin n) (l0 : Col g μ) (h : ∀ l y, Do p D r l y ↔ l = l0 ∧ y = (D r).1)
    (ho : ∀ j ≠ r, Stay p D j) : To G D (· = Function.update D r ((D r).1, l0)) := by
  have k := (Turns.later_still (C := enc D)
    (Y := (· = Function.update (enc D) r ((D r).1, num g μ l0)))
    hg hf r (num g μ l0) (fun o hO => ?_) (fun j hj => (ho j hj).null) (.refl rfl)).evt
  · intro t ht
    obtain ⟨t', h1, _, h2, rfl⟩ := k t ht
    exact ⟨t', h1, _, by rw [enc_update]; exact h2, rfl⟩
  · rcases (answer_iff D r o).1 hO with ⟨l, y, rfl, h'⟩ | ⟨h', -⟩
    · obtain ⟨rfl, rfl⟩ := (h l y).1 h'; rfl
    · exact absurd ⟨l0, _, (h _ _).2 ⟨rfl, rfl⟩⟩ h'

/-- One robot leaves its point for any other point. -/
theorem to_leave (r : Fin n) (l0 : Col g μ) (h : ∀ l y, Do p D r l y ↔ l = l0 ∧ y ≠ (D r).1)
    (ho : ∀ j ≠ r, Stay p D j) (ho' : ∀ q, ∀ j ≠ r, Stay p (Function.update D r (q, l0)) j) :
    To G D fun D' => ∃ y ≠ (D r).1, D' = Function.update D r (y, l0) := by
  have hO : ∀ l' y, (l', y) ∈ (planProg p).R (obs (enc D)) (enc D r).1 (enc D r).2 →
      l' = num g μ l0 ∧ y ≠ (D r).1 := fun l' y hl => by
    rcases (answer_iff D r _).1 hl with ⟨l, y, e, h'⟩ | ⟨h', -⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, h2⟩ := (h l _).1 h'; exact ⟨rfl, h2⟩
    · obtain ⟨y1, hy1⟩ := exists_ne (D r).1
      exact absurd ⟨l0, y1, (h _ _).2 ⟨rfl, hy1⟩⟩ h'
  have k := (Turns.later_turn (C := enc D)
    (Y := fun C => ∃ y ≠ (D r).1, C = Function.update (enc D) r (y, num g μ l0))
    hg hf r (fun j hj => (ho j hj).null) (.inr fun l y q hl j hj => ?_) fun l y y' hl hm => ?_).evt
  · intro t ht
    obtain ⟨t', h1, _, h2, y, hy, rfl⟩ := k t ht
    exact ⟨t', h1, _, by rw [enc_update]; exact h2, y, hy, rfl⟩
  · obtain ⟨rfl, -⟩ := hO l y hl
    have := (ho' q j hj).null
    rwa [enc_update] at this
  · obtain ⟨rfl, hy⟩ := hO l y hl
    refine .refl ⟨y', ?_, rfl⟩
    rintro rfl
    rcases hm.2 with e | e
    · exact hy e.symm
    · have e : (1 : ℝ) ≤ dist (D r).1 (D r).1 := e
      rw [dist_self] at e; linarith

/-- The robots of a set go to their points in `D'`, with their colours in `D'`. -/
theorem to_arrive (D' : Cfg n g μ) (A : Set (Fin n)) (hD : ∀ r ∉ A, D' r = D r)
    (H : ∀ E : Cfg n g μ, (∀ r ∉ A, E r = D r) → (∀ r ∈ A, E r = D r ∨
      ((E r).2 = (D' r).2 ∧ (E r).1 ∈ segment ℝ (D r).1 (D' r).1)) → E ≠ D' →
      (∀ r ∉ A, Stay p E r) ∧ ∀ r ∈ A, (∀ l y, Do p E r l y → l = (D' r).2 ∧ y = (D' r).1) ∧
        ((∃ l y, Do p E r l y) ∨ E r = D' r)) : To G D (· = D') := by
  have he : arrived (enc D) A (fun r => num g μ (D' r).2) (fun r => (D' r).1) = enc D' := by
    funext r
    by_cases h : r ∈ A
    · rw [Turns.arrived_of_mem h]; rfl
    · rw [Turns.arrived_of_notMem h]; simp only [enc, hD r h]
  have key : ∀ C', Between (enc D) A (fun r => num g μ (D' r).2) (fun r => (D' r).1) C' →
      C' ≠ enc D' → (∀ r ∉ A, Stay p (dec C') r) ∧ ∀ r ∈ A,
        (∀ l y, Do p (dec C') r l y → l = (D' r).2 ∧ y = (D' r).1) ∧
        ((∃ l y, Do p (dec C') r l y) ∨ dec C' r = D' r) := by
    intro C' hB hne
    refine H (dec C') (fun r hr => ?_) (fun r hr => ?_) fun e => hne (by rw [← e, enc_dec])
    · simp only [dec, hB.1 r hr, enc, Equiv.symm_apply_apply]
    · rcases hB.2 r hr with e | ⟨e1, e2⟩
      · left; simp only [dec, e, enc, Equiv.symm_apply_apply]
      · right; exact ⟨by simp only [dec, e1, Equiv.symm_apply_apply], e2⟩
  rintro t ⟨hq, hC⟩
  have hN : ∀ C', Between (enc D) A (fun r => num g μ (D' r).2) (fun r => (D' r).1) C' →
      C' ≠ arrived (enc D) A (fun r => num g μ (D' r).2) (fun r => (D' r).1) →
      ∀ j ∉ A, Null (planProg p).R C' j := by
    intro C' hB hne j hj
    have := ((key C' hB (he ▸ hne)).1 j hj).null
    rwa [enc_dec] at this
  have hA : ∀ C', Between (enc D) A (fun r => num g μ (D' r).2) (fun r => (D' r).1) C' →
      C' ≠ arrived (enc D) A (fun r => num g μ (D' r).2) (fun r => (D' r).1) →
      ∀ r ∈ A, Heads (planProg p).R C' r (num g μ (D' r).2) (D' r).1 := by
    intro C' hB hne r hr o ho
    obtain ⟨h1, h2⟩ := (key C' hB (he ▸ hne)).2 r hr
    have ho' := answer_iff (p := p) (dec C') r o
    rw [enc_dec] at ho'
    rcases ho'.1 ho with ⟨l, y, rfl, h'⟩ | ⟨h', rfl⟩
    · obtain ⟨rfl, rfl⟩ := h1 l y h'; exact ⟨rfl, .inl rfl⟩
    · rcases h2 with h2 | h2
      · exact absurd h2 h'
      · refine ⟨?_, .inl (congrArg Prod.fst h2)⟩
        show (C' r).2 = _
        rw [← h2]; simp [dec]
  obtain ⟨t', h1, h2, h3, -⟩ := Turns.arrive_all hg hf hq hC A _ _ hN hA
  exact ⟨t', h1, D', ⟨h2, h3.trans he⟩, rfl⟩

end Seq

/-! ## The states after the set-up -/

/-- The robots `0`, `1`, the signal robot, and the groups of the others.  The groups below `g` are
not empty; group `g` holds the additional robots. -/
structure Team (n g : ℕ) where
  /-- robot `0` -/
  r0 : Fin n
  /-- robot `1` -/
  r1 : Fin n
  /-- the signal robot -/
  r2 : Fin n
  h01 : r0 ≠ r1
  h02 : r0 ≠ r2
  h12 : r1 ≠ r2
  /-- the group of a robot -/
  γ : Fin n → Fin (g + 1)
  cover : ∀ j : Fin (g + 1), j.1 < g → ∃ r, (r ≠ r0 ∧ r ≠ r1 ∧ r ≠ r2) ∧ γ r = j

/-- `r` is a robot of a group. -/
def Team.Oth (tm : Team n g) (r : Fin n) : Prop := r ≠ tm.r0 ∧ r ≠ tm.r1 ∧ r ≠ tm.r2

theorem Team.cases (tm : Team n g) (r : Fin n) :
    r = tm.r0 ∨ r = tm.r1 ∨ r = tm.r2 ∨ tm.Oth r := by
  unfold Team.Oth; tauto

/-- Colours and points of the robots `0`, `1` and the signal robot, and the points of the others. -/
structure St (n g μ : ℕ) where
  /-- the colour of robot `0` -/
  fc : Col g μ
  /-- the point of robot `0` -/
  a : P
  /-- the colour of robot `1` -/
  oc : Col g μ
  /-- the point of robot `1` -/
  b : P
  /-- the colour of the signal robot -/
  lc : Col g μ
  /-- the point of the signal robot -/
  u : P
  /-- the points of the groups -/
  w : Fin n → P

/-- The configuration of a state. -/
def conf (tm : Team n g) (s : St n g μ) : Cfg n g μ := fun r =>
  if r = tm.r0 then (s.a, s.fc) else if r = tm.r1 then (s.b, s.oc) else
    if r = tm.r2 then (s.u, s.lc) else (s.w r, .grp (tm.γ r))

section States
variable (tm : Team n g) (s : St n g μ)

theorem conf0 : conf tm s tm.r0 = (s.a, s.fc) := ite_eq_left rfl
theorem conf1 : conf tm s tm.r1 = (s.b, s.oc) := by simp [conf, tm.h01.symm]
theorem conf2 : conf tm s tm.r2 = (s.u, s.lc) := by simp [conf, tm.h02.symm, tm.h12.symm]
theorem confO {r : Fin n} (h : tm.Oth r) : conf tm s r = (s.w r, .grp (tm.γ r)) := by
  simp [conf, h.1, h.2.1, h.2.2]

theorem conf_ext {D : Cfg n g μ} (h0 : D tm.r0 = (s.a, s.fc)) (h1 : D tm.r1 = (s.b, s.oc))
    (h2 : D tm.r2 = (s.u, s.lc)) (h3 : ∀ r, tm.Oth r → D r = (s.w r, .grp (tm.γ r))) :
    D = conf tm s := by
  funext r
  rcases tm.cases r with rfl | rfl | rfl | h
  · rw [h0, conf0]
  · rw [h1, conf1]
  · rw [h2, conf2]
  · rw [h3 r h, confO tm s h]

/-- The three colours are those of the robots `0`, `1` and of the signal robot. -/
def Ok (s : St n g μ) : Prop := kind s.fc = 1 ∧ kind s.oc = 2 ∧ kind s.lc = 3

/-- The groups are at their places of pattern `i`. -/
def TT (p : Pl m g μ) (tm : Team n g) (s : St n g μ) (i : Fin m) : Prop :=
  ∀ r, tm.Oth r → s.w r = pt s.a s.b (p.tar i (tm.γ r))

/-- The rule after the set-up, in the state `s`. -/
def MS (p : Pl m g μ) (tm : Team n g) (s : St n g μ) : Col g μ → P → Col g μ → P → Prop :=
  Main p (TT p tm s) s.a s.b s.u s.fc s.oc s.lc

/-- A robot at `x` with colour `l` has nothing to do in the state `s`. -/
def QS (p : Pl m g μ) (tm : Team n g) (s : St n g μ) (l : Col g μ) (x : P) : Prop :=
  ∀ l' D, MS p tm s l x l' D → l' = l ∧ D = x

variable {tm s} {p : Pl m g μ}

theorem kinds (hs : Ok s) {q : P} {c : Col g μ} (h : (q, c) ∈ seen (conf tm s)) :
    (kind c = 1 → q = s.a ∧ c = s.fc) ∧ (kind c = 2 → q = s.b ∧ c = s.oc) ∧
      (kind c = 3 → q = s.u ∧ c = s.lc) ∧ kind c ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨r, e⟩ := mem_seen.1 h
  rcases tm.cases r with rfl | rfl | rfl | h
  · rw [conf0] at e; cases e; simp [h1]
  · rw [conf1] at e; cases e; simp [h2]
  · rw [conf2] at e; cases e; simp [h3]
  · rw [confO tm s h] at e; cases e; simp [kind]

theorem tar_conf (hs : Ok s) : Tar p (seen (conf tm s)) s.a s.b = TT p tm s := by
  funext i
  refine propext ⟨fun H r hr => H _ _ (mem_seen.2 ⟨r, confO tm s hr⟩), fun H q j hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨r, e⟩ := mem_seen.1 hq
  rcases tm.cases r with rfl | rfl | rfl | h
  · rw [conf0] at e; rw [(Prod.mk.inj e).2] at h1; simp [kind] at h1
  · rw [conf1] at e; rw [(Prod.mk.inj e).2] at h2; simp [kind] at h2
  · rw [conf2] at e; rw [(Prod.mk.inj e).2] at h3; simp [kind] at h3
  · rw [confO tm s h] at e; cases e; exact H r h

/-- In a state after the set-up the rule is `Main`. -/
theorem do_conf (hs : Ok s) (r : Fin n) (l' : Col g μ) (D : P) :
    Do p (conf tm s) r l' D ↔ MS p tm s (conf tm s r).2 (conf tm s r).1 l' D := by
  have hown : ((conf tm s r).1, (conf tm s r).2) ∈ seen (conf tm s) := mem_seen.2 ⟨r, rfl⟩
  have m0 : (s.a, s.fc) ∈ seen (conf tm s) := mem_seen.2 ⟨_, conf0 tm s⟩
  have m1 : (s.b, s.oc) ∈ seen (conf tm s) := mem_seen.2 ⟨_, conf1 tm s⟩
  have m2 : (s.u, s.lc) ∈ seen (conf tm s) := mem_seen.2 ⟨_, conf2 tm s⟩
  unfold Do MS
  generalize (conf tm s r).2 = l at *
  generalize (conf tm s r).1 = x at *
  constructor
  · intro H
    cases H with
    | leader => exact absurd rfl (kinds hs hown).2.2.2
    | leave => exact absurd rfl (kinds hs hown).2.2.2
    | zero => exact absurd rfl (kinds hs hown).2.2.2
    | paint => exact absurd rfl (kinds hs hown).2.2.2
    | main a b u fc oc lc _ _ _ hn h0 h1 h2 hk H =>
      obtain ⟨rfl, rfl⟩ := (kinds hs h0).1 hk.1
      obtain ⟨rfl, rfl⟩ := (kinds hs h1).2.1 hk.2.1
      obtain ⟨rfl, rfl⟩ := (kinds hs h2).2.2.1 hk.2.2
      rwa [tar_conf hs] at H
  · intro H
    refine .main s.a s.b s.u s.fc s.oc s.lc _ _ _ (fun q hq => (kinds hs hq).2.2.2 rfl)
      m0 m1 m2 hs ?_
    rwa [tar_conf hs]

theorem stay_conf (hs : Ok s) {r : Fin n} (h : QS p tm s (conf tm s r).2 (conf tm s r).1) :
    Stay p (conf tm s) r := fun l y H => h l y ((do_conf hs r l y).1 H)

theorem stay0 (hs : Ok s) (h : QS p tm s s.fc s.a) : Stay p (conf tm s) tm.r0 :=
  stay_conf hs (by rw [conf0]; exact h)
theorem stay1 (hs : Ok s) (h : QS p tm s s.oc s.b) : Stay p (conf tm s) tm.r1 :=
  stay_conf hs (by rw [conf1]; exact h)
theorem stay2 (hs : Ok s) (h : QS p tm s s.lc s.u) : Stay p (conf tm s) tm.r2 :=
  stay_conf hs (by rw [conf2]; exact h)
theorem stayO (hs : Ok s) {r : Fin n} (hr : tm.Oth r)
    (h : QS p tm s (.grp (tm.γ r)) (s.w r)) : Stay p (conf tm s) r :=
  stay_conf hs (by rw [confO tm s hr]; exact h)

variable (tm s) in
theorem upd0 (y : P) (l : Col g μ) :
    Function.update (conf tm s) tm.r0 (y, l) = conf tm { s with a := y, fc := l } := by
  refine conf_ext tm _ (by simp) ?_ ?_ fun r hr => ?_
  · rw [Function.update_of_ne tm.h01.symm, conf1]
  · rw [Function.update_of_ne tm.h02.symm, conf2]
  · rw [Function.update_of_ne hr.1, confO tm s hr]

variable (tm s) in
theorem upd1 (y : P) (l : Col g μ) :
    Function.update (conf tm s) tm.r1 (y, l) = conf tm { s with b := y, oc := l } := by
  refine conf_ext tm _ ?_ (by simp) ?_ fun r hr => ?_
  · rw [Function.update_of_ne tm.h01, conf0]
  · rw [Function.update_of_ne tm.h12.symm, conf2]
  · rw [Function.update_of_ne hr.2.1, confO tm s hr]

variable (tm s) in
theorem upd2 (y : P) (l : Col g μ) :
    Function.update (conf tm s) tm.r2 (y, l) = conf tm { s with u := y, lc := l } := by
  refine conf_ext tm _ ?_ ?_ (by simp) fun r hr => ?_
  · rw [Function.update_of_ne tm.h02, conf0]
  · rw [Function.update_of_ne tm.h12, conf1]
  · rw [Function.update_of_ne hr.2.2, confO tm s hr]

variable {G : ℕ → GS n (Fintype.card (Col g μ))} (hg : Run (planProg p).R G) (hf : Fair G)
include hg hf

/-- Robot `0` changes its colour. -/
theorem still0 (hs : Ok s) (l0 : Col g μ)
    (h : ∀ l' D, MS p tm s s.fc s.a l' D ↔ l' = l0 ∧ D = s.a) (h1 : QS p tm s s.oc s.b)
    (h2 : QS p tm s s.lc s.u) (h3 : ∀ r, tm.Oth r → QS p tm s (.grp (tm.γ r)) (s.w r)) :
    To G (conf tm s) (· = conf tm { s with fc := l0 }) := by
  have := to_still (D := conf tm s) hg hf tm.r0 l0
    (fun l y => by rw [do_conf hs, conf0]; exact h l y) fun j hj => by
      rcases tm.cases j with rfl | rfl | rfl | hr
      · exact absurd rfl hj
      · exact stay1 hs h1
      · exact stay2 hs h2
      · exact stayO hs hr (h3 j hr)
  rwa [conf0, upd0] at this

/-- Robot `1` changes its colour. -/
theorem still1 (hs : Ok s) (l0 : Col g μ)
    (h : ∀ l' D, MS p tm s s.oc s.b l' D ↔ l' = l0 ∧ D = s.b) (h1 : QS p tm s s.fc s.a)
    (h2 : QS p tm s s.lc s.u) (h3 : ∀ r, tm.Oth r → QS p tm s (.grp (tm.γ r)) (s.w r)) :
    To G (conf tm s) (· = conf tm { s with oc := l0 }) := by
  have := to_still (D := conf tm s) hg hf tm.r1 l0
    (fun l y => by rw [do_conf hs, conf1]; exact h l y) fun j hj => by
      rcases tm.cases j with rfl | rfl | rfl | hr
      · exact stay0 hs h1
      · exact absurd rfl hj
      · exact stay2 hs h2
      · exact stayO hs hr (h3 j hr)
  rwa [conf1, upd1] at this

/-- The signal robot changes its colour. -/
theorem still2 (hs : Ok s) (l0 : Col g μ)
    (h : ∀ l' D, MS p tm s s.lc s.u l' D ↔ l' = l0 ∧ D = s.u) (h1 : QS p tm s s.fc s.a)
    (h2 : QS p tm s s.oc s.b) (h3 : ∀ r, tm.Oth r → QS p tm s (.grp (tm.γ r)) (s.w r)) :
    To G (conf tm s) (· = conf tm { s with lc := l0 }) := by
  have := to_still (D := conf tm s) hg hf tm.r2 l0
    (fun l y => by rw [do_conf hs, conf2]; exact h l y) fun j hj => by
      rcases tm.cases j with rfl | rfl | rfl | hr
      · exact stay0 hs h1
      · exact stay1 hs h2
      · exact absurd rfl hj
      · exact stayO hs hr (h3 j hr)
  rwa [conf2, upd2] at this

/-- The signal robot goes to `D`. -/
theorem walk2 (hs : Ok s) (D : P) (H : ∀ q ∈ segment ℝ s.u D, q ≠ D →
      (∀ l' y, MS p tm { s with u := q } s.lc q l' y ↔ l' = s.lc ∧ y = D) ∧
      QS p tm { s with u := q } s.fc s.a ∧ QS p tm { s with u := q } s.oc s.b ∧
      ∀ r, tm.Oth r → QS p tm { s with u := q } (.grp (tm.γ r)) (s.w r)) :
    To G (conf tm s) (· = conf tm { s with u := D }) := by
  refine to_arrive hg hf _ {tm.r2} (fun r hr => ?_) fun E h1 h2 hne => ?_
  · rw [← upd2, Function.update_of_ne hr]
  · have h2 := h2 tm.r2 rfl
    rw [conf2, conf2] at h2
    obtain ⟨q, hq, e⟩ : ∃ q ∈ segment ℝ s.u D, E tm.r2 = (q, s.lc) := by
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact ⟨s.u, left_mem_segment ℝ _ _, h2⟩
      · exact ⟨_, h3, Prod.ext rfl h2⟩
    have hE : E = conf tm { s with u := q } := by
      refine conf_ext tm _ ?_ ?_ e fun r hr => ?_
      · rw [h1 _ tm.h02, conf0]
      · rw [h1 _ tm.h12, conf1]
      · rw [h1 _ hr.2.2, confO tm s hr]
    have hqD : q ≠ D := by rintro rfl; exact hne hE
    have hs' : Ok { s with u := q } := hs
    obtain ⟨k1, k2, k3, k4⟩ := H q hq hqD
    subst hE
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases tm.cases r with rfl | rfl | rfl | h
      · exact stay0 hs' k2
      · exact stay1 hs' k3
      · exact absurd rfl hr
      · exact stayO hs' h (k4 r h)
    · rintro r rfl
      have k : ∀ l y, Do p (conf tm { s with u := q }) tm.r2 l y ↔ l = s.lc ∧ y = D :=
        fun l y => by rw [do_conf hs', conf2]; exact k1 l y
      rw [conf2]
      exact ⟨fun l y h => (k l y).1 h, .inl ⟨_, _, (k _ _).2 ⟨rfl, rfl⟩⟩⟩

/-- Robot `1` goes to `D`. -/
theorem walk1 (hs : Ok s) (D : P) (H : ∀ q ∈ segment ℝ s.b D, q ≠ D →
      (∀ l' y, MS p tm { s with b := q } s.oc q l' y ↔ l' = s.oc ∧ y = D) ∧
      QS p tm { s with b := q } s.fc s.a ∧ QS p tm { s with b := q } s.lc s.u ∧
      ∀ r, tm.Oth r → QS p tm { s with b := q } (.grp (tm.γ r)) (s.w r)) :
    To G (conf tm s) (· = conf tm { s with b := D }) := by
  refine to_arrive hg hf _ {tm.r1} (fun r hr => ?_) fun E h1 h2 hne => ?_
  · rw [← upd1, Function.update_of_ne hr]
  · have h2 := h2 tm.r1 rfl
    rw [conf1, conf1] at h2
    obtain ⟨q, hq, e⟩ : ∃ q ∈ segment ℝ s.b D, E tm.r1 = (q, s.oc) := by
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact ⟨s.b, left_mem_segment ℝ _ _, h2⟩
      · exact ⟨_, h3, Prod.ext rfl h2⟩
    have hE : E = conf tm { s with b := q } := by
      refine conf_ext tm _ ?_ e ?_ fun r hr => ?_
      · rw [h1 _ tm.h01, conf0]
      · rw [h1 _ tm.h12.symm, conf2]
      · rw [h1 _ hr.2.1, confO tm s hr]
    have hqD : q ≠ D := by rintro rfl; exact hne hE
    have hs' : Ok { s with b := q } := hs
    obtain ⟨k1, k2, k3, k4⟩ := H q hq hqD
    subst hE
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases tm.cases r with rfl | rfl | rfl | h
      · exact stay0 hs' k2
      · exact absurd rfl hr
      · exact stay2 hs' k3
      · exact stayO hs' h (k4 r h)
    · rintro r rfl
      have k : ∀ l y, Do p (conf tm { s with b := q }) tm.r1 l y ↔ l = s.oc ∧ y = D :=
        fun l y => by rw [do_conf hs', conf1]; exact k1 l y
      rw [conf1]
      exact ⟨fun l y h => (k l y).1 h, .inl ⟨_, _, (k _ _).2 ⟨rfl, rfl⟩⟩⟩

/-- The groups go to the points `w'`, all at the same time. -/
theorem walkO (hs : Ok s) (w' : Fin n → P) (H : ∀ w1 : Fin n → P,
      (∃ r, tm.Oth r ∧ w1 r ≠ w' r) →
      (∀ r, tm.Oth r → ∀ l' y, MS p tm { s with w := w1 } (.grp (tm.γ r)) (w1 r) l' y ↔
        l' = .grp (tm.γ r) ∧ y = w' r) ∧ QS p tm { s with w := w1 } s.fc s.a ∧
      QS p tm { s with w := w1 } s.oc s.b ∧ QS p tm { s with w := w1 } s.lc s.u) :
    To G (conf tm s) (· = conf tm { s with w := w' }) := by
  refine to_arrive hg hf _ {r | tm.Oth r} (fun r hr => ?_) fun E h1 h2 hne => ?_
  · rcases tm.cases r with rfl | rfl | rfl | h
    · rw [conf0, conf0]
    · rw [conf1, conf1]
    · rw [conf2, conf2]
    · exact absurd h hr
  · have hE : E = conf tm { s with w := fun r => (E r).1 } := by
      refine conf_ext tm _ ?_ ?_ ?_ fun r hr => ?_
      · rw [h1 _ fun h => h.1 rfl, conf0]
      · rw [h1 _ fun h => h.2.1 rfl, conf1]
      · rw [h1 _ fun h => h.2.2 rfl, conf2]
      · have h2 := h2 r hr
        rw [confO tm s hr, confO tm _ hr] at h2
        have e : (E r).2 = .grp (tm.γ r) := by
          rcases h2 with h2 | ⟨h2, -⟩
          · rw [h2]
          · exact h2
        exact Prod.ext rfl e
    generalize (fun r => (E r).1) = w1 at hE
    subst hE
    have hw : ∃ r, tm.Oth r ∧ w1 r ≠ w' r := by
      by_contra hc
      push Not at hc
      refine hne (conf_ext tm _ (conf0 ..) (conf1 ..) (conf2 ..) fun r hr => ?_)
      rw [confO tm _ hr]
      exact Prod.ext (hc r hr) rfl
    have hs' : Ok { s with w := w1 } := hs
    obtain ⟨k1, k2, k3, k4⟩ := H w1 hw
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rcases tm.cases r with rfl | rfl | rfl | h
      · exact stay0 hs' k2
      · exact stay1 hs' k3
      · exact stay2 hs' k4
      · exact absurd h hr
    · have k : ∀ l y, Do p (conf tm { s with w := w1 }) r l y ↔ l = .grp (tm.γ r) ∧ y = w' r :=
        fun l y => by rw [do_conf hs', confO tm _ hr]; exact k1 r hr l y
      rw [confO tm { s with w := w' } hr]
      exact ⟨fun l y h => (k l y).1 h, .inl ⟨_, _, (k _ _).2 ⟨rfl, rfl⟩⟩⟩

end States

/-! ## The round of one pattern -/

/-- The places of pattern `i`, with those of the robots `0` and `1`. -/
def Pl.marks (p : Pl m g μ) (i : Fin m) : Finset ℂ :=
  insert 0 (insert 1 (insert (p.lead i)
    ((Finset.univ.filter fun j : Fin (g + 1) => j.1 < g).image (p.tar i))))

/-- What the proofs need of a plan for the sequence `S`. -/
structure Good (p : Pl m g μ) (S : Fin m → Finset P) : Prop where
  /-- a pattern with two or more points is the set of its places -/
  many : ∀ i, p.lead i ≠ 0 → ∃ e e' : P, e ≠ e' ∧ S i = (p.marks i).image (pt e e')
  /-- for a pattern with at most one point all places are at robot `0` -/
  single : ∀ i, p.lead i = 0 → (S i).card ≤ 1 ∧ ∀ j, p.tar i j = 0
  tar_mem : ∀ i j, p.lead i ≠ 0 → p.tar i j ∈ p.marks i
  /-- different places of the signal robot are in different lanes -/
  lane_inj : ∀ i i', p.lane (p.lead i) = p.lane (p.lead i') → p.lead i = p.lead i'
  /-- the places and the occurrence number tell the pattern -/
  occ_inj : ∀ i i', (∀ j : Fin (g + 1), j.1 < g → p.tar i j = p.tar i' j) →
    p.lead i = p.lead i' → p.occ i = p.occ i' → i = i'

/-- In the state `D` pattern `i` is formed. -/
def Formed (p : Pl m g μ) (tm : Team n g) (i : Fin m) (D : Cfg n g μ) : Prop :=
  ∃ (a b : P) (w : Fin n → P),
    (p.lead i ≠ 0 ∧ a ≠ b ∧ (∀ r, tm.Oth r → w r = pt a b (p.tar i (tm.γ r))) ∧
      D = conf tm ⟨.done (p.occ i), a, .one, b, .down, pt a b (p.lead i), w⟩) ∨
    (p.lead i = 0 ∧ (∀ r, tm.Oth r → w r = a) ∧
      D = conf tm ⟨.done (p.occ i), a, .away, a, .down, a, w⟩)

/-- In the state `D` the signal robot signals pattern `i`. -/
def Signal (tm : Team n g) (i : Fin m) (D : Cfg n g μ) : Prop :=
  ∃ (a b u : P) (w : Fin n → P), a ≠ b ∧ (co a b u).re = i.1 ∧
    D = conf tm ⟨.form, a, .one, b, .up, u, w⟩

section Round
variable {p : Pl m g μ} {S : Fin m → Finset P} {tm : Team n g} (hp : Good p S)

theorem lane_seg {p : Pl m g μ} {a b x D q : P} (h : q ∈ segment ℝ x D) {v : ℝ}
    (h1 : p.lane (co a b x) = v) (h2 : p.lane (co a b D) = v) : p.lane (co a b q) = v := by
  obtain ⟨s, t, hst, e⟩ := co_seg a b h
  simp only [Pl.lane] at *
  rw [e]
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination s * h1 + t * h2 + v * hst

theorem re_seg {a b x D q : P} (h : q ∈ segment ℝ x D) {v : ℝ}
    (h1 : (co a b x).re = v) (h2 : (co a b D).re = v) : (co a b q).re = v := by
  obtain ⟨s, t, hst, e⟩ := co_seg a b h
  rw [e]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  linear_combination s * h1 + t * h2 + v * hst

include hp

/-- A state shows one pattern only. -/
theorem shows_iff {s : St n g μ} (hab : s.a ≠ s.b) {u : P} {k : Fin μ} {i : Fin m}
    (h : Shows p (TT p tm s) s.a s.b u k i) (i' : Fin m) :
    Shows p (TT p tm s) s.a s.b u k i' ↔ i' = i := by
  refine ⟨fun h' => ?_, fun e => e ▸ h⟩
  refine hp.occ_inj _ _ (fun j hj => ?_) (hp.lane_inj _ _ (h'.2.2.symm.trans h.2.2))
    (h'.2.1.trans h.2.1.symm)
  obtain ⟨r, hr, rfl⟩ := tm.cover j hj
  exact pt_inj hab ((h'.1 r hr).symm.trans (h.1 r hr))

variable {G : ℕ → GS n (Fintype.card (Col g μ))} (hg : Run (planProg p).R G) (hf : Fair G)
include hg hf

/-- **From the signal to the pattern.** -/
theorem form_of_signal (i : Fin m) {D : Cfg n g μ} (h : Signal tm i D) :
    To G D (Formed p tm i) := by
  obtain ⟨a, b, u, w, hab, hu, rfl⟩ := h
  have hre : ∀ i' : Fin m, ((i.1 : ℝ) = i'.1) ↔ i' = i := fun i' => by
    rw [Nat.cast_inj, eq_comm, Fin.val_inj]
  -- the groups go to their places
  set w' : Fin n → P := fun r => pt a b (p.tar i (tm.γ r)) with hw'
  have h1 := walkO (tm := tm) (s := ⟨.form, a, .one, b, .up, u, w⟩) hg hf ⟨rfl, rfl, rfl⟩ w' (by
    rintro w1 ⟨r, hr, hne⟩
    have hT : ¬ TT p tm ⟨.form, a, .one, b, .up, u, w1⟩ i := fun h => hne (h r hr)
    exact ⟨(by intro r hr l' y; simp [MS, Main, hu, hre, hw']),
        (by intro l' y; simp [MS, Main]), (by intro l' y; simp [MS, Main]),
      (by intro l' y; simp [MS, Main, hu, hre, hT])⟩)
  refine h1.next ?_
  have hT : ∀ fc oc lc u, TT p tm ⟨fc, a, oc, b, lc, u, w'⟩ i := fun _ _ _ _ r _ => rfl
  -- the signal robot crosses to the lane of its place
  have h2 := walk2 (tm := tm) (s := ⟨.form, a, .one, b, .up, u, w'⟩) hg hf ⟨rfl, rfl, rfl⟩
    (pt a b (p.abv i i)) (by
    intro q hq hne
    have hq' : (co a b q).re = i.1 := re_seg hq hu (by rw [co_pt hab]; rfl)
    exact ⟨(by intro l' y; simp [MS, Main, hq', hre, hT, hne]),
        (by intro l' y; simp [MS, Main]), (by intro l' y; simp [MS, Main]),
      (by intro r hr l' y; simp [MS, Main, hq', hre, hw'])⟩)
  refine h2.next ?_
  have hA : (co a b (pt a b (p.abv i i))).re = i.1 := by rw [co_pt hab]; rfl
  have h3 := still2 (tm := tm) (s := ⟨.form, a, .one, b, .up, pt a b (p.abv i i), w'⟩) hg hf
    ⟨rfl, rfl, rfl⟩ .down
        (by intro l' y; simp [MS, Main, hA, hre, hT])
        (by intro l' y; simp [MS, Main])
        (by intro l' y; simp [MS, Main])
        (by intro r hr l' y; simp [MS, Main, hA, hre, hw'])
  refine h3.next ?_
  have h4 := still0 (tm := tm) (s := ⟨.form, a, .one, b, .down, pt a b (p.abv i i), w'⟩) hg hf
    ⟨rfl, rfl, rfl⟩ (.done (p.occ i))
        (by intro l' y; simp [MS, Main, hA, hre, hT])
        (by intro l' y; simp [MS, Main])
        (by intro l' y; simp [MS, Main])
        (by intro r hr l' y; simp [MS, Main])
  refine h4.next ?_
  -- it goes down to its place
  have h5 := walk2 (tm := tm) (s := ⟨.done (p.occ i), a, .one, b, .down, pt a b (p.abv i i), w'⟩)
    hg hf ⟨rfl, rfl, rfl⟩ (pt a b (p.lead i)) (by
    intro q hq hne
    have hl : p.lane (co a b q) = p.lane (p.lead i) :=
      lane_seg hq (by rw [co_pt hab, p.lane_abv]) (by rw [co_pt hab])
    have hS := shows_iff hp (s := ⟨.done (p.occ i), a, .one, b, .down, q, w'⟩) (tm := tm) hab
      ⟨hT _ _ _ _, rfl, hl⟩
    exact ⟨(by intro l' y; simp [MS, Main, hS, hne]),
        (by intro l' y; simp [MS, Main]),
        (by intro l' y; simp [MS, Main, hS, hne]),
      (by intro r hr l' y; simp [MS, Main])⟩)
  refine h5.next ?_
  by_cases h0 : p.lead i = 0
  swap
  · exact .refl ⟨a, b, w', .inl ⟨h0, hab, fun _ _ => rfl, rfl⟩⟩
  -- a one-point pattern: robot `1` joins the others
  have hw0 : ∀ r, w' r = a := fun r => by rw [hw']; simp only [(hp.single i h0).2, pt_zero]
  have hS := shows_iff hp (s := ⟨.done (p.occ i), a, .one, b, .down, a, w'⟩)
    (tm := tm) hab (u := a) (k := p.occ i) (i := i)
    ⟨hT _ _ _ _, rfl, by rw [co_self, h0]⟩
  have h6 := still1 (tm := tm) (s := ⟨.done (p.occ i), a, .one, b, .down, a, w'⟩) hg hf
    ⟨rfl, rfl, rfl⟩ .away
        (by intro l' y; simp [MS, Main, hS, h0, pt_zero])
        (by intro l' y; simp [MS, Main])
        (by intro l' y; simp [MS, Main, hS, h0, pt_zero])
        (by intro r hr l' y; simp [MS, Main])
  have h7 := walk1 (tm := tm) (s := ⟨.done (p.occ i), a, .away, b, .down, a, w'⟩) hg hf
    ⟨rfl, rfl, rfl⟩ a (by
    intro q hq hne
    exact ⟨(by intro l' y; simp [MS, Main, hne]),
        (by intro l' y; simp [MS, Main]),
        (by intro l' y; simp [MS, Main, hne]),
      (by intro r hr l' y; simp [MS, Main])⟩)
  rw [h0, pt_zero]
  exact h6.next (h7.next (.refl ⟨a, a, w', .inr ⟨h0, fun r _ => hw0 r, rfl⟩⟩))

/-- **From the pattern to the next signal.** -/
theorem signal_of_form (i : Fin m) {D : Cfg n g μ} (h : Formed p tm i D) :
    To G D (Signal tm (nxt i)) := by
  -- the signal robot goes up to the height of the next pattern
  have rise : ∀ (a b : P) (w : Fin n → P), a ≠ b →
      (∀ r, tm.Oth r → w r = pt a b (p.tar i (tm.γ r))) →
      To G (conf tm ⟨.done (p.occ i), a, .one, b, .up, pt a b (p.lead i), w⟩)
        (Signal tm (nxt i)) := by
    intro a b w hab hw
    have hS : ∀ q, p.lane (co a b q) = p.lane (p.lead i) → ∀ i',
        Shows p (TT p tm ⟨.done (p.occ i), a, .one, b, .up, q, w⟩) a b q (p.occ i) i' ↔ i' = i :=
      fun q hq => shows_iff hp (s := ⟨.done (p.occ i), a, .one, b, .up, q, w⟩) hab ⟨hw, rfl, hq⟩
    have h1 := walk2 (tm := tm) (s := ⟨.done (p.occ i), a, .one, b, .up, pt a b (p.lead i), w⟩)
      hg hf ⟨rfl, rfl, rfl⟩ (pt a b (p.abv i (nxt i))) (by
      intro q hq hne
      have hS := hS q (lane_seg hq (by rw [co_pt hab]) (by rw [co_pt hab, p.lane_abv]))
      exact ⟨(by intro l' y; simp [MS, Main, hS, hne]),
        (by intro l' y; simp [MS, Main, hS, hne]),
        (by intro l' y; simp [MS, Main]),
        (by intro r hr l' y; simp [MS, Main])⟩)
    refine h1.next ?_
    have hS := hS (pt a b (p.abv i (nxt i))) (by rw [co_pt hab, p.lane_abv])
    have h2 := still0 (tm := tm)
      (s := ⟨.done (p.occ i), a, .one, b, .up, pt a b (p.abv i (nxt i)), w⟩) hg hf
      ⟨rfl, rfl, rfl⟩ .form
      (by intro l' y; simp [MS, Main, hS])
        (by intro l' y; simp [MS, Main])
        (by intro l' y; simp [MS, Main, hS])
      (by intro r hr l' y; simp [MS, Main])
    exact h2.next (.refl ⟨a, b, _, w, hab, by rw [co_pt hab]; rfl, rfl⟩)
  obtain ⟨a, b, w, ⟨h0, hab, hw, rfl⟩ | ⟨h0, hw, rfl⟩⟩ := h
  · have hS := shows_iff hp (s := ⟨.done (p.occ i), a, .one, b, .down, pt a b (p.lead i), w⟩)
      (tm := tm) hab (u := pt a b (p.lead i)) (k := p.occ i) (i := i)
      ⟨hw, rfl, by rw [co_pt hab]⟩
    have h1 := still2 (tm := tm) (s := ⟨.done (p.occ i), a, .one, b, .down, pt a b (p.lead i), w⟩)
      hg hf ⟨rfl, rfl, rfl⟩ .up
      (by intro l' y; simp [MS, Main, hS, h0])
        (by intro l' y; simp [MS, Main])
        (by intro l' y; simp [MS, Main, hS, h0])
      (by intro r hr l' y; simp [MS, Main])
    exact h1.next (rise a b w hab hw)
  · -- robot `1` leaves the common point
    have h1 := still2 (tm := tm) (s := ⟨.done (p.occ i), a, .away, a, .down, a, w⟩) hg hf
      ⟨rfl, rfl, rfl⟩ .up
      (by intro l' y; simp [MS, Main])
        (by intro l' y; simp [MS, Main])
        (by intro l' y; simp [MS, Main])
      (by intro r hr l' y; simp [MS, Main])
    refine h1.next ?_
    have hs : ∀ q, Ok (⟨.done (p.occ i), a, .away, q, .up, a, w⟩ : St n g μ) :=
      fun _ => ⟨rfl, rfl, rfl⟩
    have hq : ∀ q, ∀ j ≠ tm.r1,
        Stay p (conf tm ⟨.done (p.occ i), a, .away, q, .up, a, w⟩) j := by
      intro q j hj
      rcases tm.cases j with rfl | rfl | rfl | hr
      · exact stay0 (hs q) fun l' y => by simp [MS, Main]
      · exact absurd rfl hj
      · exact stay2 (hs q) fun l' y => by simp [MS, Main]
      · exact stayO (hs q) hr fun l' y => by simp [MS, Main]
    have h2 := to_leave (D := conf tm ⟨.done (p.occ i), a, .away, a, .up, a, w⟩) hg hf tm.r1 .away
      (fun l y => by rw [do_conf (hs a), conf1]; simp [MS, Main]) (hq a)
      (fun q j hj => by rw [upd1]; exact hq q j hj)
    refine h2.trans ?_
    rintro _ ⟨b', hb, rfl⟩
    rw [conf1] at hb
    have hb : b' ≠ a := hb
    rw [upd1]
    have h3 := still1 (tm := tm) (s := ⟨.done (p.occ i), a, .away, b', .up, a, w⟩) hg hf
      ⟨rfl, rfl, rfl⟩ .one
      (by intro l' y; simp [MS, Main, hb])
        (by intro l' y; simp [MS, Main])
        (by intro l' y; simp [MS, Main])
      (by intro r hr l' y; simp [MS, Main])
    refine h3.next ?_
    have := rise a b' w hb.symm fun r hr => by rw [hw r hr, (hp.single i h0).2, pt_zero]
    rwa [h0, pt_zero] at this

omit hg hf in
/-- When pattern `i` is formed, the occupied points are similar to `S i`. -/
theorem Formed.sim (hS : ∀ i, (S i).Nonempty) {i : Fin m} {D : Cfg n g μ}
    (h : Formed p tm i D) : DirectSim (S i) (points fun r => (D r).1) := by
  obtain ⟨a, b, w, ⟨h0, hab, hw, rfl⟩ | ⟨h0, hw, rfl⟩⟩ := h
  · obtain ⟨e, e', he, hSi⟩ := hp.many i h0
    refine directSim_of_coords he hab hSi ?_
    ext x
    simp only [points, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      rcases tm.cases r with rfl | rfl | rfl | hr
      · exact ⟨0, by simp [Pl.marks], by rw [conf0, pt_zero]⟩
      · exact ⟨1, by simp [Pl.marks], by rw [conf1, pt_one]⟩
      · exact ⟨p.lead i, by simp [Pl.marks], by rw [conf2]⟩
      · exact ⟨_, hp.tar_mem i (tm.γ r) h0, by rw [confO tm _ hr]; exact (hw r hr).symm⟩
    · rintro ⟨z, hz, rfl⟩
      simp only [Pl.marks, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hz
      rcases hz with rfl | rfl | rfl | ⟨j, hj, rfl⟩
      · exact ⟨tm.r0, by rw [conf0, pt_zero]⟩
      · exact ⟨tm.r1, by rw [conf1, pt_one]⟩
      · exact ⟨tm.r2, by rw [conf2]⟩
      · obtain ⟨r, hr, rfl⟩ := tm.cover j hj
        exact ⟨r, by rw [confO tm _ hr]; exact hw r hr⟩
  · refine directSim_of_card_one
      (le_antisymm (hp.single i h0).1 (hS i).card_pos) (Finset.card_eq_one.2 ⟨a, ?_⟩)
    refine Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_image.2 ⟨tm.r0, Finset.mem_univ _, by rw [conf0]⟩, fun x hx => ?_⟩
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx
    rcases tm.cases r with rfl | rfl | rfl | hr
    · rw [conf0]
    · rw [conf1]
    · rw [conf2]
    · rw [confO tm _ hr]; exact hw r hr

end Round

/-! ## The set-up -/

theorem role_ne (k : ℕ) : (role k : Col g μ) ≠ .off ∧ (role k : Col g μ) ≠ .lead ∧
    (role k : Col g μ) ≠ .init := by
  unfold role; split_ifs <;> simp

section Setup
variable {p : Pl m g μ} {G : ℕ → GS n (Fintype.card (Col g μ))}

/-- While an OFF robot is seen, a robot with a colour of the final roles has nothing to do. -/
theorem no_act {V : Finset (P × Col g μ)} {q : P} (hq : (q, Col.off) ∈ V) {x D : P}
    {c l : Col g μ} (h1 : c ≠ .off) (h2 : c ≠ .lead) : ¬ Act p V x c l D := by
  intro H
  cases H with
  | leader => exact h1 rfl
  | leave => exact h2 rfl
  | zero => exact h2 rfl
  | paint => exact h1 rfl
  | main _ _ _ _ _ _ _ _ _ hn => exact hn _ hq

/-- An OFF robot has nothing to do while a robot shows `lead`. -/
theorem no_act_off {V : Finset (P × Col g μ)} {x D y : P} {l : Col g μ}
    (h0 : (x, Col.off) ∈ V) (hy : (y, Col.lead) ∈ V) (hi : ∀ a, (a, Col.init) ∉ V) :
    ¬ Act p V x .off l D := by
  intro H
  cases H with
  | leader h => cases h _ hy
  | paint a ha => exact hi _ ha
  | main _ _ _ _ _ _ _ _ _ hn => exact hn _ h0

variable (hg : Run (planProg p).R G) (hf : Fair G)
include hg hf

/-- **The set-up**: from distinct points with symmetricity `1`, all robots OFF, the run comes to the
signal of the first pattern. -/
theorem setup_ends (hn : g + 3 ≤ n) (hm : 0 < m) {st : Config n} (hst : Function.Injective st)
    (hq : symQ (Finset.univ.image st) = 1) :
    To G (fun j => (st j, .off) : Cfg n g μ) fun D => ∃ tm : Team n g, Signal tm ⟨0, hm⟩ D := by
  set D0 : Cfg n g μ := fun j => (st j, .off) with hD0
  have hV : At' (seen D0) (· = .off) = Finset.univ.image st := by
    ext y; simp [mem_At', mem_seen, hD0]
  obtain ⟨x0, hx0⟩ := exists_leader (V := Finset.univ.image st) ⟨st ⟨0, by omega⟩, by simp⟩
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx0.1
  set O : Finset P := (Finset.univ.erase z).image st with hO
  have hOc : O.card = n - 1 := by
    rw [hO, Finset.card_image_of_injective _ hst, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hOne : O.Nonempty := Finset.card_pos.1 (by omega)
  have hmO : ∀ r ≠ z, st r ∈ O := fun r hr =>
    Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hr, Finset.mem_univ _⟩)
  -- the leader takes its colour
  have h1 := to_still (D := D0) hg hf z .lead (fun l y => by
      constructor
      · intro H
        have H : Act p (seen D0) (st z) .off l y := H
        cases H with
        | leader => exact ⟨rfl, rfl⟩
        | paint a ha => obtain ⟨j, hj⟩ := mem_seen.1 ha; cases hj
        | main _ _ _ _ _ _ _ _ _ hn => exact absurd (mem_seen.2 ⟨z, rfl⟩) (hn (st z))
      · rintro ⟨rfl, rfl⟩
        refine .leader (fun a ha => ?_) (by rw [hV]; exact hx0)
        obtain ⟨j, rfl⟩ := mem_seen.1 ha
        rfl)
    (fun j hj l y H => by
      have H : Act p (seen D0) (st j) .off l y := H
      cases H with
      | leader _ h => rw [hV] at h; exact absurd (hst (h.unique hq hx0)) hj
      | paint a ha => obtain ⟨j, hj⟩ := mem_seen.1 ha; cases hj
      | main _ _ _ _ _ _ _ _ _ hn => exact absurd (mem_seen.2 ⟨j, rfl⟩) (hn (st j)))
  refine h1.next ?_
  -- it stands off the centroid of the others
  have hOff : ∀ (x : P) (c : Col g μ), c ≠ .off →
      At' (seen (Function.update D0 z (x, c))) (· = .off) = O := by
    intro x c hc
    ext y
    simp only [mem_At', mem_seen, hO, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro ⟨_, ⟨j, hj⟩, rfl⟩
      by_cases e : j = z
      · subst e; rw [Function.update_self] at hj; exact absurd (congrArg Prod.snd hj) hc
      · rw [Function.update_of_ne e] at hj; exact ⟨j, e, congrArg Prod.fst hj⟩
    · rintro ⟨j, e, rfl⟩
      exact ⟨_, ⟨j, by rw [Function.update_of_ne e]⟩, rfl⟩
  have hself : ∀ (x : P) (c : Col g μ), (x, c) ∈ seen (Function.update D0 z (x, c)) :=
    fun x c => mem_seen.2 ⟨z, Function.update_self ..⟩
  have hother : ∀ (x : P) (c : Col g μ), ∀ j ≠ z,
      (st j, Col.off) ∈ seen (Function.update D0 z (x, c)) :=
    fun x c j hj => mem_seen.2 ⟨j, by rw [Function.update_of_ne hj]⟩
  have hstay : ∀ x, ∀ j ≠ z, Stay p (Function.update D0 z (x, .lead)) j := by
    intro x j hj l y H
    unfold Do at H
    rw [Function.update_of_ne hj] at H
    refine absurd H (no_act_off (hother x _ j hj) (hself x _) fun a ha => ?_)
    obtain ⟨k, hk⟩ := mem_seen.1 ha
    by_cases e : k = z
    · subst e; rw [Function.update_self] at hk; cases hk
    · rw [Function.update_of_ne e] at hk; cases hk
  have h2 : To G (Function.update D0 z ((D0 z).1, .lead)) fun D =>
      ∃ x ≠ centroid O, D = Function.update D0 z (x, .lead) := by
    by_cases hc : st z = centroid O
    swap
    · exact .refl ⟨st z, hc, rfl⟩
    have := to_leave (D := Function.update D0 z (st z, .lead)) hg hf z .lead (fun l y => by
        unfold Do
        rw [Function.update_self]
        constructor
        · intro H
          cases H with
          | leave _ _ _ h => exact ⟨rfl, h⟩
          | zero _ h => rw [hOff _ _ (by simp)] at h; exact absurd hc h
          | main _ _ _ _ _ _ _ _ _ hn =>
            obtain ⟨r, hr⟩ := hOne
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
            exact absurd (hother _ _ j (Finset.mem_erase.1 hj).1) (hn _)
        · rintro ⟨rfl, h⟩
          exact .leave _ (by rw [hOff _ _ (by simp)]; exact hOne)
            (by rw [hOff _ _ (by simp)]; exact hc) h)
      (hstay _) (fun q j hj => by rw [Function.update_idem]; exact hstay q j hj)
    refine this.trans ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Function.update_self] at hy
    rw [Function.update_idem]
    exact .refl ⟨y, fun e => hy (e.trans hc.symm), rfl⟩
  refine h2.trans ?_
  rintro _ ⟨x, hx, rfl⟩
  -- it becomes robot `0`
  have h3 := to_still (D := Function.update D0 z (x, .lead)) hg hf z .init (fun l y => by
      unfold Do
      rw [Function.update_self]
      constructor
      · intro H
        cases H with
        | leave _ _ h => rw [hOff _ _ (by simp)] at h; exact absurd h hx
        | zero => exact ⟨rfl, rfl⟩
        | main _ _ _ _ _ _ _ _ _ hn =>
          obtain ⟨r, hr⟩ := hOne
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
          exact absurd (hother _ _ j (Finset.mem_erase.1 hj).1) (hn _)
      · rintro ⟨rfl, rfl⟩
        exact .zero (by rw [hOff _ _ (by simp)]; exact hOne)
          (by rw [hOff _ _ (by simp)]; exact hx)) (hstay x)
  rw [Function.update_self, Function.update_idem] at h3
  refine h3.next ?_
  -- the others take the colours of their ranks
  set ρ : Fin n → ℕ := fun r => ord x (centroid O) O (st r) with hρ
  set D1 : Cfg n g μ := fun r => if r = z then (x, .init) else (st r, role (ρ r)) with hD1
  have hD1z : D1 z = (x, .init) := ite_eq_left rfl
  have hD1o : ∀ r ≠ z, D1 r = (st r, role (ρ r)) := fun r hr => ite_eq_right hr
  have h4 : To G (Function.update D0 z (x, .init)) (· = D1) := by
    refine to_arrive hg hf D1 {r | r ≠ z} (fun r hr => ?_) fun E e1 e2 hne => ?_
    · obtain rfl : r = z := not_not.1 hr
      rw [hD1z, Function.update_self]
    have eZ : E z = (x, .init) := by rw [e1 z fun h => h rfl, Function.update_self]
    have eO : ∀ r ≠ z, E r = (st r, .off) ∨ E r = D1 r := by
      intro r hr
      have := e2 r hr
      rw [Function.update_of_ne hr, hD1o r hr] at this
      rcases this with h | ⟨h, h'⟩
      · exact .inl h
      · have h' : (E r).1 ∈ segment ℝ (st r) (st r) := h'
        rw [segment_same] at h'
        exact .inr (by rw [hD1o r hr]; exact Prod.ext h' h)
    obtain ⟨k, hkz, hk⟩ : ∃ k, k ≠ z ∧ E k = (st k, .off) := by
      by_contra hc
      push Not at hc
      refine hne (funext fun r => ?_)
      by_cases hr : r = z
      · rw [hr, eZ, hD1z]
      · exact (eO r hr).resolve_left (hc r hr)
    have hoff : (st k, Col.off) ∈ seen E := mem_seen.2 ⟨k, hk⟩
    have hA : At' (seen E) (· ≠ .init) = O := by
      ext y
      simp only [mem_At', mem_seen, hO, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨c, ⟨j, hj⟩, hc⟩
        by_cases e : j = z
        · rw [e, eZ] at hj; exact absurd (congrArg Prod.snd hj).symm hc
        · refine ⟨j, e, ?_⟩
          rcases eO j e with h | h
          · rw [h] at hj; exact congrArg Prod.fst hj
          · rw [h, hD1o j e] at hj; exact congrArg Prod.fst hj
      · rintro ⟨j, e, rfl⟩
        rcases eO j e with h | h
        · exact ⟨_, ⟨j, h⟩, by simp⟩
        · exact ⟨_, ⟨j, h.trans (hD1o j e)⟩, (role_ne _).2.2⟩
    have hinit : ∀ a, (a, Col.init) ∈ seen E → a = x := by
      intro a ha
      obtain ⟨j, hj⟩ := mem_seen.1 ha
      by_cases e : j = z
      · rw [e, eZ] at hj; exact (congrArg Prod.fst hj).symm
      · rcases eO j e with h | h
        · rw [h] at hj; cases hj
        · rw [h, hD1o j e] at hj; exact absurd (congrArg Prod.snd hj) (role_ne _).2.2
    refine ⟨fun r hr l y H => ?_, fun r hr => ?_⟩
    · obtain rfl : r = z := not_not.1 hr
      unfold Do at H
      rw [eZ] at H
      exact absurd H (no_act hoff (by simp) (by simp))
    · have hr : r ≠ z := hr
      rcases eO r hr with h | h
      · have key : ∀ l y, Do p E r l y → l = role (ρ r) ∧ y = st r := by
          intro l y H
          unfold Do at H
          rw [h] at H
          cases H with
          | leader h => cases h _ (mem_seen.2 ⟨z, eZ⟩)
          | paint a ha => rw [hinit a ha, hA]; exact ⟨rfl, rfl⟩
          | main _ _ _ _ _ _ _ _ _ hn => exact absurd hoff (hn _)
        rw [hD1o r hr]
        refine ⟨key, .inl ⟨role (ρ r), st r, ?_⟩⟩
        have := Act.paint (p := p) (V := seen E) (x := st r) x (mem_seen.2 ⟨z, eZ⟩)
          (by rw [hA]; exact hOne)
        rw [hA] at this
        unfold Do
        rw [h]
        exact this
      · refine ⟨fun l y H => ?_, .inr h⟩
        unfold Do at H
        rw [h, hD1o r hr] at H
        exact absurd H (no_act hoff (role_ne _).1 (role_ne _).2.1)
  refine h4.next ?_
  -- the team
  have hsurj : ∀ k < n - 1, ∃ r, r ≠ z ∧ ρ r = k := by
    intro k hk
    obtain ⟨y, hy, e⟩ := ord_surj hx (O := O) (k := k) (by omega)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨r, (Finset.mem_erase.1 hr).1, e⟩
  have hinj : ∀ r ≠ z, ∀ r' ≠ z, ρ r = ρ r' → r = r' := fun r hr r' hr' e =>
    hst (ord_inj hx (hmO r hr) (hmO r' hr') e)
  obtain ⟨r1, h1z, h11⟩ := hsurj 0 (by omega)
  obtain ⟨r2, h2z, h22⟩ := hsurj 1 (by omega)
  let tm : Team n g :=
    { r0 := z, r1 := r1, r2 := r2, h01 := h1z.symm, h02 := h2z.symm
      h12 := fun e => by rw [e, h22] at h11; omega
      γ := fun r => ⟨min (ρ r - 2) g, by omega⟩
      cover := fun j hj => by
        obtain ⟨r, hr, e⟩ := hsurj (j.1 + 2) (by omega)
        refine ⟨r, ⟨hr, ?_, ?_⟩, Fin.ext ?_⟩
        · rintro rfl; omega
        · rintro rfl; omega
        · show min (ρ r - 2) g = j.1
          omega }
  have hconf : D1 = conf tm ⟨.init, x, .one, st r1, .up, st r2, st⟩ := by
    refine conf_ext tm _ hD1z ?_ ?_ fun r hr => ?_
    · show D1 r1 = _
      rw [hD1o r1 h1z, h11]; simp [role]
    · show D1 r2 = _
      rw [hD1o r2 h2z, h22]; simp [role]
    · obtain ⟨hr0, hr1, hr2⟩ : r ≠ z ∧ r ≠ r1 ∧ r ≠ r2 := hr
      have k0 : ρ r ≠ 0 := fun e => hr1 (hinj r hr0 r1 h1z (e.trans h11.symm))
      have k1 : ρ r ≠ 1 := fun e => hr2 (hinj r hr0 r2 h2z (e.trans h22.symm))
      rw [hD1o r hr0]
      simp only [role, k0, k1, ite_false]
      rfl
  have hab : x ≠ st r1 := (ord_zero_ne hx (by omega) h11).symm
  rw [hconf]
  -- the signal robot goes to the height of the first pattern
  have h5 := walk2 (tm := tm) (s := ⟨.init, x, .one, st r1, .up, st r2, st⟩) hg hf
    ⟨rfl, rfl, rfl⟩ x (by
      intro q _ hne
      exact ⟨(by intro l' y; simp [MS, Main]), (by intro l' y; simp [MS, Main, hne]),
        (by intro l' y; simp [MS, Main]), (by intro r hr l' y; simp [MS, Main])⟩)
  refine h5.next ?_
  have h6 := still0 (tm := tm) (s := ⟨.init, x, .one, st r1, .up, x, st⟩) hg hf
    ⟨rfl, rfl, rfl⟩ .form (by intro l' y; simp [MS, Main]) (by intro l' y; simp [MS, Main])
    (by intro l' y; simp [MS, Main]) (by intro r hr l' y; simp [MS, Main])
  exact h6.next (.refl ⟨tm, x, st r1, x, st, hab, by rw [co_self]; simp, rfl⟩)

end Setup

/-! ## Plans exist -/

section Plans

/-- Direct similarities compose (shared lemma `Shared.directSim_trans`, hub task #7049). -/
private theorem sim_trans {U V W : Finset P} (h : DirectSim U V) (h' : DirectSim V W) :
    DirectSim U W :=
  MobilityMatters.Survey.PatternSequences.Shared.directSim_trans h h'

/-- The number of the earlier patterns that are similar to pattern `i`. -/
def occN (S : Fin m → Finset P) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j => j < i ∧ DirectSim (S j) (S i)).card

theorem occN_lt (S : Fin m → Finset P) (i : Fin m) : occN S i < muS S := by
  refine lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩))
    (Finset.le_sup (f := fun i => (Finset.univ.filter fun j => DirectSim (S j) (S i)).card)
      (Finset.mem_univ i))
  · exact fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, directSim_refl _⟩
  · simp

theorem occN_inj (S : Fin m → Finset P) {i i' : Fin m} (h : DirectSim (S i) (S i'))
    (h' : DirectSim (S i') (S i)) (e : occN S i = occN S i') : i = i' := by
  have mono : ∀ i i' : Fin m, DirectSim (S i) (S i') → i < i' → occN S i < occN S i' := by
    intro i i' h hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩)
    · intro j hj
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.trans hlt, sim_trans h2 h⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, h⟩
    · simp
  rcases lt_trichotomy i i' with hl | hl | hl
  · exact absurd e (mono i i' h hl).ne
  · exact hl
  · exact absurd e (mono i' i h' hl).ne'

/-- The places of one pattern. -/
theorem exists_places {V : Finset P} (hc : V.card ≤ g + 3) :
    ∃ (l : ℂ) (t : Fin (g + 1) → ℂ),
      (l ≠ 0 → (∃ e e' : P, e ≠ e' ∧ V = (insert 0 (insert 1 (insert l
        ((Finset.univ.filter fun j : Fin (g + 1) => j.1 < g).image t)))).image (pt e e')) ∧
        ∀ j, t j ∈ insert 0 (insert 1 (insert l
          ((Finset.univ.filter fun j : Fin (g + 1) => j.1 < g).image t)))) ∧
      (l = 0 → V.card ≤ 1 ∧ ∀ j, t j = 0) := by
  by_cases h1 : V.card ≤ 1
  · exact ⟨0, fun _ => 0, fun h => absurd rfl h, fun _ => ⟨h1, fun _ => rfl⟩⟩
  obtain ⟨e, he, e', he', hne⟩ := Finset.one_lt_card.1 (not_le.1 h1)
  set Z : Finset ℂ := V.image (co e e') with hZ
  have hVZ : V = Z.image (pt e e') := by
    rw [hZ, Finset.image_image]
    ext x
    simp [pt_co hne]
  have hZc : Z.card ≤ g + 3 := Finset.card_image_le.trans hc
  have z0 : (0 : ℂ) ∈ Z := Finset.mem_image.2 ⟨e, he, co_self _ _⟩
  have z1 : (1 : ℂ) ∈ Z := Finset.mem_image.2 ⟨e', he', div_self (rel_ne hne)⟩
  suffices H : ∃ (l : ℂ) (t : Fin (g + 1) → ℂ), l ≠ 0 ∧ (∀ j, t j ∈ Z) ∧
      insert 0 (insert 1 (insert l
        ((Finset.univ.filter fun j : Fin (g + 1) => j.1 < g).image t))) = Z by
    obtain ⟨l, t, h2, h3, h4⟩ := H
    exact ⟨l, t, fun _ => ⟨⟨e, e', hne, by rw [h4]; exact hVZ⟩, by rw [h4]; exact h3⟩,
      fun h => absurd h h2⟩
  by_cases hz : ∃ z ∈ Z, z ≠ 0 ∧ z ≠ 1
  · obtain ⟨z, hz, hz0, hz1⟩ := hz
    set W := ((Z.erase 0).erase 1).erase z with hW
    have hWc : W.card ≤ g := by
      rw [hW, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem z0]
      · omega
      · exact Finset.mem_erase.2 ⟨one_ne_zero, z1⟩
      · exact Finset.mem_erase.2 ⟨hz1, Finset.mem_erase.2 ⟨hz0, hz⟩⟩
    have hWZ : ∀ y ∈ W, y ∈ Z := fun y hy =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
    let t : Fin (g + 1) → ℂ := fun j => if h : j.1 < W.card then W.equivFin.symm ⟨j, h⟩ else 0
    have ht : ∀ j, t j ∈ Z := by
      intro j
      by_cases h : j.1 < W.card
      · simp only [t, h, dite_true]; exact hWZ _ (W.equivFin.symm ⟨j, h⟩).2
      · simp only [t, h, dite_false]; exact z0
    refine ⟨z, t, hz0, ht, Finset.Subset.antisymm ?_ fun y hy => ?_⟩
    · simp only [Finset.insert_subset_iff, Finset.image_subset_iff]
      exact ⟨z0, z1, hz, fun j _ => ht j⟩
    · by_cases y0 : y = 0
      · simp [y0]
      by_cases y1 : y = 1
      · simp [y1]
      by_cases yz : y = z
      · simp [yz]
      have hyW : y ∈ W := by simp [hW, y0, y1, yz, hy]
      have hlt := (W.equivFin ⟨y, hyW⟩).isLt
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨⟨W.equivFin ⟨y, hyW⟩, by omega⟩, ?_, ?_⟩)))
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by show (W.equivFin ⟨y, hyW⟩).1 < g; omega⟩
      · simp only [t, hlt, dite_true, Fin.eta, Equiv.symm_apply_apply]
  · push Not at hz
    refine ⟨1, fun _ => 0, one_ne_zero, fun _ => z0, Finset.Subset.antisymm ?_ fun y hy => ?_⟩
    · simp only [Finset.insert_subset_iff, Finset.image_subset_iff]
      exact ⟨z0, z1, z1, fun j _ => z0⟩
    · by_cases y0 : y = 0
      · simp [y0]
      · simp [hz y hy y0]

/-- A slope for which different points of a finite family are in different lanes. -/
theorem exists_slope (l : Fin m → ℂ) :
    ∃ t : ℝ, ∀ i i', (l i).im - t * (l i).re = (l i').im - t * (l i').re → l i = l i' := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((Finset.univ : Finset (Fin m × Fin m)).image fun a =>
      ((l a.1).im - (l a.2).im) / ((l a.1).re - (l a.2).re))
  refine ⟨t, fun i i' h => ?_⟩
  by_cases hr : (l i).re - (l i').re = 0
  · have hr : (l i).re = (l i').re := sub_eq_zero.1 hr
    refine Complex.ext hr ?_
    rw [hr] at h
    linarith
  · refine absurd (Finset.mem_image.2 ⟨(i, i'), Finset.mem_univ _, ?_⟩) ht
    rw [div_eq_iff hr]
    linear_combination h

/-- **Every sequence of patterns with at most `g + 3` points has a good plan.** -/
theorem exists_plan (S : Fin m → Finset P) (hS : ∀ i, (S i).Nonempty)
    (hc : ∀ i, (S i).card ≤ g + 3) : ∃ p : Pl m g (muS S), Good p S := by
  choose l t h1 h2 using fun i => exists_places (g := g) (hc i)
  obtain ⟨s, hs⟩ := exists_slope l
  refine ⟨⟨t, l, fun i => ⟨occN S i, occN_lt S i⟩, s⟩, fun i h => (h1 i h).1, h2,
    fun i j h => (h1 i h).2 j, hs, fun i i' e1 e2 e3 => ?_⟩
  have e2 : l i = l i' := e2
  have key : ∀ i i', (∀ j : Fin (g + 1), j.1 < g → t i j = t i' j) → l i = l i' →
      DirectSim (S i) (S i') := by
    intro i i' e1 e2
    by_cases h0 : l i = 0
    · exact directSim_of_card_one (le_antisymm (h2 i h0).1 (hS i).card_pos)
        (le_antisymm (h2 i' (e2 ▸ h0)).1 (hS i').card_pos)
    · obtain ⟨⟨e, e', he, hV⟩, -⟩ := h1 i h0
      obtain ⟨⟨a, a', ha, hW⟩, -⟩ := h1 i' (e2 ▸ h0)
      have : (Finset.univ.filter fun j : Fin (g + 1) => j.1 < g).image (t i') =
          (Finset.univ.filter fun j : Fin (g + 1) => j.1 < g).image (t i) :=
        Finset.image_congr fun j hj => (e1 j (Finset.mem_filter.1 hj).2).symm
      rw [this, ← e2] at hW
      exact directSim_of_coords he ha hV hW
  exact occN_inj S (key i i' e1 e2) (key i' i (fun j hj => (e1 j hj).symm) e2.symm)
    (congrArg Fin.val e3)

end Plans

/-! ## The program and the result -/

/-- The number of robots with a place of their own: the largest size of a pattern, and at least
three. -/
def size3 (S : SeqData) : ℕ := max 3 (Finset.univ.sup fun i => (S.2 i).card)

theorem card_le_size3 (S : SeqData) (i : Fin S.1) : (S.2 i).card ≤ size3 S - 3 + 3 := by
  have h1 : (S.2 i).card ≤ size3 S :=
    (Finset.le_sup (f := fun i => (S.2 i).card) (Finset.mem_univ i)).trans (le_max_right _ _)
  have h2 : 3 ≤ size3 S := le_max_left _ _
  omega

/-- The plan that all robots use: a good one if there is one. -/
def planOf (S : SeqData) : Pl S.1 (size3 S - 3) (muS S.2) :=
  if h : ∃ p : Pl S.1 (size3 S - 3) (muS S.2), Good p S.2 then h.choose
  else ⟨fun _ _ => 0, fun _ => 0, fun i => ⟨occN S.2 i, occN_lt S.2 i⟩, 0⟩

theorem planOf_good (S : SeqData) (hS : ∀ i, (S.2 i).Nonempty) : Good (planOf S) S.2 := by
  have h := exists_plan S.2 hS (card_le_size3 S)
  simp only [planOf, h, dite_true]
  exact h.choose_spec

/-- **The rule program for asymmetric starts**, from the sequence alone. -/
def colProg (S : SeqData) : RuleProg := planProg (planOf S)

/-- The rule reads only the set of the occupied pairs, as the robots of the source do. -/
theorem colProg_readsPairs (S : SeqData) : (colProg S).ReadsPairs :=
  planProg_readsPairs _

/-- The palette: one colour for each robot of the largest pattern, `μ(S)` colours, and six more. -/
theorem colProg_c (S : SeqData) : (colProg S).c = size3 S + muS S.2 + 6 := by
  have h : 3 ≤ size3 S := le_max_left _ _
  refine (card_col _ _).trans ?_
  omega

/-- A start of symmetricity `1` that admits a sequence has at least three robots. -/
theorem three_le (w : SeqInstance n m) (hs : ∀ i, (w.seq i).card ≤ n)
    (hq : symQ (Finset.univ.image w.start) = 1) : 3 ≤ n := by
  by_contra hn
  have hcard : (Finset.univ.image w.start).card = n := by
    rw [Finset.card_image_of_injective _ w.startDistinct]; simp
  by_cases h2 : n = 2
  · obtain ⟨x, y, hxy, hV⟩ := Finset.card_eq_two.1 (hcard.trans h2)
    rw [hV] at hq hcard
    have hc : pgC (centroid {x, y}) = (pgC x + pgC y) / 2 := by
      rw [pgC_centroid, Finset.sum_pair hxy, hcard, h2]; push_cast; ring
    have hne : pgC x ≠ pgC y := fun e => hxy (pgC_injective e)
    have hcn : centroid {x, y} ∉ ({x, y} : Finset P) := by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · rw [h] at hc; exact hne (by linear_combination 2 * hc)
      · rw [Finset.mem_singleton.1 h] at hc; exact hne (by linear_combination -2 * hc)
    have hr : ∀ v, pgC (rotAbout (centroid {x, y}) (2 * Real.pi / (2 : ℕ)) v) =
        pgC x + pgC y - pgC v := by
      intro v
      have e : ((2 * Real.pi / (2 : ℕ) : ℝ) : ℂ) = Real.pi := by push_cast; ring
      rw [pgC_rotAbout, e, Complex.exp_pi_mul_I, hc]; ring
    have hrot : IsRotSym {x, y} 2 := by
      unfold IsRotSym
      rw [Finset.image_insert, Finset.image_singleton,
        show rotAbout (centroid {x, y}) (2 * Real.pi / (2 : ℕ)) x = y from
          pgC_injective (by rw [hr]; ring),
        show rotAbout (centroid {x, y}) (2 * Real.pi / (2 : ℕ)) y = x from
          pgC_injective (by rw [hr]; ring), Finset.pair_comm]
    have := le_symQ one_le_two (by omega) hcn hrot
    omega
  · have h1 : ∀ i, (w.seq i).card = 1 := fun i => by
      have := hs i
      have := (w.nonempty i).card_pos
      omega
    exact w.consecutive ⟨0, w.length⟩ (directSim_of_card_one (h1 _) (h1 _))

theorem size3_le (w : SeqInstance n m) (hs : ∀ i, (w.seq i).card ≤ n)
    (hq : symQ (Finset.univ.image w.start) = 1) : size3 w.data ≤ n :=
  max_le (three_le w hs hq) (Finset.sup_le fun i _ => hs i)

/-- **A good plan solves its sequence** from every asymmetric start with at least `g + 3` robots, in
every fair abstract run. -/
theorem solves_of_good {p : Pl m g μ} {S : Fin m → Finset P} (hp : Good p S)
    (hS : ∀ i, (S i).Nonempty) (hn : g + 3 ≤ n) (hm : 0 < m) {st : Config n}
    (hst : Function.Injective st) (hq : symQ (Finset.univ.image st) = 1)
    {G : ℕ → GS n (Fintype.card (Col g μ))} (hg : Run (planProg p).R G) (hf : Fair G)
    (h0 : G 0 = start st (num g μ .off)) : GoalSetDirect hm (fun t => (G t).pos) S := by
  have hstart : At G 0 (enc (fun j => (st j, .off) : Cfg n g μ)) := by
    constructor
    · intro j
      rw [h0]
      constructor <;> intros <;> simp_all [start]
    · rw [h0]; rfl
  obtain ⟨t0, -, D0, hD0, tm, hsig⟩ := setup_ends hg hf hn hm hst hq 0 hstart
  let ix : ℕ → Fin m := fun k => ⟨k % m, Nat.mod_lt k hm⟩
  let F : ℕ → ℕ → Prop := fun k t => ∃ D, At G t (enc D) ∧ Formed (p) tm (ix k) D
  have hfirst : ∃ t, F 0 t := by
    have e : (⟨0, hm⟩ : Fin m) = ix 0 := Fin.ext (Nat.zero_mod m).symm
    rw [e] at hsig
    obtain ⟨t, -, D, h1, h2⟩ := form_of_signal hp hg hf _ hsig t0 hD0
    exact ⟨t, D, h1, h2⟩
  have hnext : ∀ k t, F k t → ∃ t' > t, F (k + 1) t' := by
    rintro k t ⟨D, h1, h2⟩
    obtain ⟨t1, h4, D1, h5, h6⟩ := signal_of_form hp hg hf _ h2 t h1
    have e : nxt (ix k) = ix (k + 1) := Fin.ext (Nat.mod_add_mod k m 1)
    rw [e] at h6
    obtain ⟨t2, h7, D2, h8, h9⟩ := form_of_signal hp hg hf _ h6 t1 h5
    refine ⟨t2, lt_of_lt_of_le (lt_of_le_of_ne h4 ?_) h7, D2, h8, h9⟩
    rintro rfl
    have hD : D = D1 := by rw [← dec_enc D, ← dec_enc D1, ← h1.2, ← h5.2]
    obtain ⟨a, b, u, v, -, -, e1⟩ := h6
    have e2 := congrFun (hD.trans e1) tm.r0
    rw [conf0] at e2
    obtain ⟨a', b', w', ⟨-, -, -, e3⟩ | ⟨-, -, e3⟩⟩ := h2 <;>
    · rw [e3, conf0] at e2
      cases congrArg Prod.snd e2
  let τ : (k : ℕ) → {t // F k t} := fun k => Nat.rec ⟨hfirst.choose, hfirst.choose_spec⟩
    (fun k t => ⟨(hnext k t.1 t.2).choose, (hnext k t.1 t.2).choose_spec.2⟩) k
  refine ⟨fun k => (τ k).1, strictMono_nat_of_lt_succ fun k =>
    (hnext k (τ k).1 (τ k).2).choose_spec.1, fun k => ?_⟩
  obtain ⟨D, h1, h2⟩ := (τ k).2
  have e : (G (τ k).1).pos = fun r => (D r).1 :=
    funext fun r => congrArg Prod.fst (congrFun h1.2 r)
  show DirectSim (S (ix k)) (points (G (τ k).1).pos)
  rw [e]
  exact h2.sim hp hS

/-- **The sequence is formed from every asymmetric start**, for every team that is not smaller than
a pattern, in every fair abstract run: stale *Looks*, non-rigid moves, robots seen while moving. -/
theorem colProg_solves (w : SeqWorld) (hs : ∀ i, (w.2.2.seq i).card ≤ w.1)
    (hq : symQ (startSet w) = 1) :
    SolvesAbs (colProg w.2.2.data).R (colProg w.2.2.data).off w := by
  obtain ⟨n, m, w⟩ := w
  intro G hg hf h0
  have h3 : 3 ≤ size3 w.data := le_max_left _ _
  have hle : size3 w.data ≤ n := size3_le w hs hq
  exact solves_of_good (planOf_good w.data w.nonempty) w.nonempty
    (show size3 w.data - 3 + 3 ≤ n by omega) w.length w.startDistinct hq hg hf h0

/-- For the starts of symmetricity `1` the palette meets the bound of `Theorem17Colours`, with the
constant `6`. -/
theorem colProg_bound (w : SeqWorld) (hs : ∀ i, (w.2.2.seq i).card ≤ w.1)
    (hq : symQ (startSet w) = 1) : (colProg w.2.2.data).c ≤
      max (alpha (startSet w)) (alphaS w.2.2.seq) + muS w.2.2.seq + 6 := by
  have h1 : alpha (startSet w) = w.1 := by
    rw [alpha_of_symQ_one hq, startSet, Finset.card_image_of_injective _ w.2.2.startDistinct]
    simp
  have h2 : size3 w.2.2.data ≤ w.1 := size3_le w.2.2 hs hq
  have h3 : (colProg w.2.2.data).c = size3 w.2.2.data + muS w.2.2.seq + 6 := colProg_c _
  have h4 := le_max_left (alpha (startSet w)) (alphaS w.2.2.seq)
  omega

/-- **Asymmetric starts with few colours**: one rule program, computed from the sequence and reading
only the pairs (point, colour), forms every feasible sequence from every start of symmetricity `1`,
with at most `max (α(Γ)) (α(S)) + μ(S) + 6` colours, OFF counted. -/
theorem asym_colours : ∃ A : SeqData → RuleProg, (∀ S, (A S).ReadsPairs) ∧
    ∀ w, Feasible w → symQ (startSet w) = 1 →
      (A w.2.2.data).c ≤ max (alpha (startSet w)) (alphaS w.2.2.seq) + muS w.2.2.seq + 6 ∧
        SolvesAbs (A w.2.2.data).R (A w.2.2.data).off w :=
  ⟨colProg, colProg_readsPairs, fun w hw hq =>
    ⟨colProg_bound w hw.size hq, colProg_solves w hw.size hq⟩⟩

/-- The same in the event engine of `model_lights_async`: `Theorem17Colours` for the starts of
symmetricity `1`, with one protocol for all of them. -/
theorem asym_colours_engine : ∃ A : Protocol, ∀ w, Feasible w → symQ (startSet w) = 1 →
    (A w.2.2.data).1.c ≤ max (alpha (startSet w)) (alphaS w.2.2.seq) + muS w.2.2.seq + 6 ∧
      SeqSolves MobilityMatters.Assemble.Plane.Sequence.NonVacuity.axesLA
        MobilityMatters.Assemble.Plane.Sequence.NonVacuity.goalLA
        MobilityMatters.Assemble.Plane.Sequence.NonVacuity.partsLA .direct (A.on w) w :=
  ⟨fun S => progU (colProg S), fun w hw hq =>
    ⟨colProg_bound w hw.size hq, solves_of_rule (colProg w.2.2.data) w
      (colProg_solves w hw.size hq)⟩⟩

end

end MobilityMatters.Survey.PatternSequences.Lights.AsymmetricColours
