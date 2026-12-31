module

public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign
public import MobilityMatters.Survey.PatternSequences.Lights.Turns

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S5: symmetric starts, central sequences

Hub task #6868.  **Theorem 17 of [Das2020Luminous] (p. 90595) for `q(start) > 1` and central
sequences** (every `S_i` has a point at its centre; section IV-I, p. 90594), by design B of #6867
with one more class.  It is proved **from the phase statements of `SymmetricDesign.lean`**
(`Phases`, `PlansExist`), which are not proved here, and from `Ranks` (proved in `ClassRank.lean`).
So the result is conditional, and no survey row is proved here.

**The rule** (`CAns`, `cprog`).  As in the paper, one class becomes BLACK, goes to the centre and
is ignored afterwards.  The set-up colours the classes by their rank; the class of rank 2 is BLACK,
and the others get the colours of design B.  When nobody is `off`, a BLACK robot goes to the
centroid of the frame class.  The others wait until every BLACK robot they see is at the centre.
Then they follow the rule `Ans` of design B on `others V`, which is what they see without the BLACK
robots (`Γ⁻`), with a plan for the cores `S_i⁻`.

**Stale looks.**
* A *Look* taken before the last BLACK robot arrives, by a robot that is not BLACK, gives the
  decision "keep the colour, stay".  It is harmless whenever it is used (`all_fixed`: at the
  arrival of the last BLACK robot no pending decision changes anything).
* A BLACK robot always goes to the centroid of the frame class, and the frame never moves, so an
  old decision of a BLACK robot has the right destination.  Once all BLACK robots are at the centre
  they stay there, whatever is pending (`Inv.step`).

**When the removal changes the symmetricity or the SEC of the rest.**  The rest can have a larger
symmetricity than the start: a square with two opposite points inside it has `q = 2`, and without
those two points `q = 4`.
Design B reads `q` as the number of points with a frame colour, so this has no effect, and
it does not use the SEC.  `Inv` and `Fit.frame` prove that the frame class, and so the centre and
the sectors, are those of the start for ever.  In the source, a robot that takes the symmetricity
from the positions of `Γ⁻` would read 4 here; the text (p. 90594) does not discuss this.  This is a
remark, not a refutation.

**From all robots to the others** (`step_prS`).  After `all_fixed`, the robots that are not BLACK
make a fair run of design B among themselves.  A step of a BLACK robot is no step for them.  So
`Signal`, `Place`, `Finish` and `Identify`, which hold for every team, apply as they are.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| BLACK, p. 90594 | `black`, `crole` | DEFINED |
| the rule, in place of Algorithm 10 FIXCENTRAL and Algorithms 1 to 9 | `CAns`, `cprog` | DEFINED |
| the rule commutes with direct similarities (chirality only) | `CAns.mv` | PROVED |
| robots do not see multiplicity, p. 90580, footnote 1 | `cprog_readsPairs` | PROVED |
| the palette has `g + μ + 6` colours, `off` counted | `cprog_c` | PROVED |
| the set-up, in place of Lemma 3, for this rule | `all_painted`, `team_exists` | PROVED (from `Ranks`) |
| every nonzero number is in exactly one sector | `exists_sector`, `sector_unique` | PROVED (`2 ≤ q` for existence; `a, b < q` for uniqueness; proofs in `SymmetricPlan.lean`) |
| "within finite time Algorithm 10 moves one class to `c`", p. 90594 | `all_fixed` | PROVED (from `Ranks`) |
| "BLACK robots never move" after that, p. 90594 | `Inv.step` | PROVED (from `Ranks`) |
| "it is like they do not exist", p. 90594 | `step_prS`, `fair_prS` | PROVED (from `Ranks`) |
| `S_i⁻` around the centre is `S_i`, p. 90594 | `central_shows` | PROVED |
| a feasible central instance has at least 3 classes | `central_counts` | PROVED |
| one instance is solved | `solves_of_central` | PROVED (CONDITIONAL: `Ranks`, P1 to P4, a good plan) |
| Theorem 17, `q(start) > 1`, central sequences | `CentralTarget`; `centralTarget_of` | STATED ONLY; PROVED (CONDITIONAL: `Ranks`, `PlansExist`, `Phases`) |
| at most `α(start) + μ(S) + 3` colours, cf. eq. (1) | `CentralColours`; `centralColours_of` | STATED ONLY; PROVED (CONDITIONAL: `Ranks`, `PlansExist`, `Phases`) |
| Algorithm 10 with the printed Algorithms 1 to 9 | — | NOT FORMALISED (gaps of Algorithms 3 to 9: `SymmetricDesign.lean`) |
| mixed sequences (S6) | — | NOT STATED here |

The colour bound is the one of the non-central case: BLACK replaces the colour of one group.
`SetUps`, `Counts` and `Shows` of `SymmetricDesign.lean` are not assumed; the versions needed here
are proved in this file.

## Simulation (no part of the proof)

Look, Compute and Move as separate events, moves stopped anywhere after `δ`, all robots `off` at
the start; schedules synchronous, random, one slow robot, one slow BLACK robot; `q = 2, 3`; five
instances, one of them with a rest of larger symmetricity.  120 runs, no failure.  *Limit:* if the
others do not wait for the BLACK robots, the runs stop at the check that they wait, so the
simulation says nothing about whether that wait is needed.

Import closure: 60 of 60.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.Central

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps
open MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign
open MobilityMatters.Survey.PatternSequences.Lights.Turns (Null Harmless Heads Between arrived
  arrived_of_mem arrived_of_notMem harmless_step nonRigid_self arrive_all)

noncomputable section

open Classical

variable {g μ m n : ℕ}

/-! ### Colours: those of design B and BLACK -/

/-- The colour BLACK of the class that waits at the centre (p. 90594). -/
def black (g μ : ℕ) : Fin (Fintype.card (Col g μ) + 1) := Fin.last _

/-- A colour of design B in the larger palette. -/
def lit (l : Col g μ) : Fin (Fintype.card (Col g μ) + 1) := (code g μ l).castSucc

theorem lit_inj : Function.Injective (lit : Col g μ → _) :=
  fun _ _ h => (code g μ).injective (Fin.castSucc_injective _ h)

theorem lit_ne_black (l : Col g μ) : lit l ≠ black g μ := (Fin.castSucc_lt_last _).ne

theorem black_or_lit (a : Fin (Fintype.card (Col g μ) + 1)) : a = black g μ ∨ ∃ l, a = lit l := by
  induction a using Fin.lastCases with
  | last => exact .inl rfl
  | cast i => exact .inr ⟨(code g μ).symm i, by simp [lit]⟩

/-- What a robot sees in the larger palette. -/
abbrev SeenB (g μ : ℕ) := Finset (P × Fin (Fintype.card (Col g μ) + 1))

/-- What is left when the BLACK robots are ignored: `Γ⁻` (p. 90594). -/
def others (V : SeenB g μ) : Seen g μ :=
  V.preimage (fun a : P × Col g μ => (a.1, lit a.2)) fun _ _ _ _ h =>
    Prod.ext (Prod.mk.inj h).1 (lit_inj (Prod.mk.inj h).2)

theorem mem_others {V : SeenB g μ} {x : P} {l : Col g μ} : (x, l) ∈ others V ↔ (x, lit l) ∈ V :=
  Finset.mem_preimage

/-- The centre: the centroid of the frame class. -/
def mid (V : SeenB g μ) : P := centroid (framePts (others V))

/-- Nobody is `off`, and every BLACK robot is at the centre. -/
def Settled (V : SeenB g μ) : Prop :=
  (∀ a ∈ V, a.2 ≠ lit .off) ∧ ∀ a ∈ V, a.2 = black g μ → a.1 = mid V

/-- The colours of the classes: rank 2 is BLACK, the other ranks are as in design B. -/
def crole (g μ r : ℕ) : Fin (Fintype.card (Col g μ) + 1) :=
  if r = 2 then black g μ else lit (role g μ (if r < 2 then r else r - 1))

/-- **The rule for central sequences.** -/
inductive CAns (p : ℕ → Plan m g μ) (V : SeenB g μ) (x : P) :
    Fin (Fintype.card (Col g μ) + 1) → Fin (Fintype.card (Col g μ) + 1) → P → Prop
  /-- set-up: colours by the rank of the class -/
  | paint (h : (V.image Prod.fst).Nonempty) :
      CAns p V x (lit .off) (crole g μ (rank (V.image Prod.fst) x)) x
  /-- FIXCENTRAL: when nobody is `off`, a BLACK robot goes to the centre -/
  | fix (h : ∀ a ∈ V, a.2 ≠ lit .off) (hF : (framePts (others V)).Nonempty) :
      CAns p V x (black g μ) (black g μ) (mid V)
  /-- when all BLACK robots are at the centre, the others follow design B and ignore them -/
  | old {l l' : Col g μ} {D : P} (hl : l ≠ .off) (h : Settled V)
      (hF : (framePts (others V)).Nonempty)
      (h' : Ans (p (framePts (others V)).card) (others V) x l l' D) : CAns p V x (lit l) (lit l') D

theorem CAns.inv {p : ℕ → Plan m g μ} {V : SeenB g μ} {x D : P} {l l'} (h : CAns p V x l l' D) :
    (l = lit .off ∧ l' = crole g μ (rank (V.image Prod.fst) x) ∧ D = x) ∨
    (l = black g μ ∧ l' = black g μ ∧ D = mid V ∧ ∀ a ∈ V, a.2 ≠ lit .off) ∨
    ∃ k k', l = lit k ∧ l' = lit k' ∧ k ≠ .off ∧ Settled V ∧
      Ans (p (framePts (others V)).card) (others V) x k k' D := by
  cases h with
  | paint h => exact .inl ⟨rfl, rfl, rfl⟩
  | fix h hF => exact .inr (.inl ⟨rfl, rfl, rfl, h⟩)
  | old hl h hF h' => exact .inr (.inr ⟨_, _, rfl, rfl, hl, h, h'⟩)

/-! ### Equivariance -/

theorem centroid_dirSim {A : Finset P} (hA : A.Nonempty) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) :
    centroid (A.image (dirSim r θ b)) = dirSim r θ b (centroid A) := by
  have h := rel_centroid_dirSim hA hr θ b (centroid A)
  have h0 : rel (centroid A) (centroid A) = 0 := sub_self _
  rw [h0, mul_zero] at h
  exact (pgC_injective (sub_eq_zero.1 h)).symm

section Equi
variable {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) {V : SeenB g μ}

/-- The image of the seen pairs under a direct similarity; the colours stay. -/
def mvB (r θ : ℝ) (b : P) (V : SeenB g μ) : SeenB g μ := V.image fun a => (dirSim r θ b a.1, a.2)

theorem others_mvB : others (mvB r θ b V) = mv r θ b (others V) := by
  ext ⟨y, l⟩
  simp only [mem_others, mvB, mv, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, a, h, rfl, rfl⟩; exact ⟨x, l, h, rfl, rfl⟩
  · rintro ⟨x, a, h, rfl, rfl⟩; exact ⟨x, _, h, rfl, rfl⟩

theorem fst_mvB : (mvB r θ b V).image Prod.fst = (V.image Prod.fst).image (dirSim r θ b) := by
  simp only [mvB, Finset.image_image]; rfl

theorem off_mvB (h : ∀ a ∈ V, a.2 ≠ lit .off) : ∀ a ∈ mvB r θ b V, a.2 ≠ lit .off := by
  simpa only [mvB, Finset.forall_mem_image] using h

include hr

theorem mid_mvB (hF : (framePts (others V)).Nonempty) :
    mid (mvB r θ b V) = dirSim r θ b (mid V) := by
  rw [mid, others_mvB, framePts_mv, centroid_dirSim hF hr, mid]

/-- **Equivariance of the rule** under direct similarities. -/
theorem CAns.mv {p : ℕ → Plan m g μ} {x D : P} {l l'} (h : CAns p V x l l' D) :
    CAns p (mvB r θ b V) (dirSim r θ b x) l l' (dirSim r θ b D) := by
  cases h with
  | paint h =>
    have := CAns.paint (p := p) (V := mvB r θ b V) (x := dirSim r θ b x)
      (by rw [fst_mvB]; exact h.image _)
    rwa [fst_mvB, rank_dirSim _ hr] at this
  | fix h hF =>
    rw [← mid_mvB hr θ b hF]
    exact .fix (off_mvB θ b h) (by rw [others_mvB, framePts_mv]; exact hF.image _)
  | old hl h hF h' =>
    refine .old hl ⟨off_mvB θ b h.1, ?_⟩ (by rw [others_mvB, framePts_mv]; exact hF.image _) ?_
    · rw [mid_mvB hr θ b hF]
      simp only [mvB, Finset.forall_mem_image]
      intro a ha hb
      rw [h.2 a ha hb]
    · rw [others_mvB, framePts_mv, Finset.card_image_of_injective _ (dirSim_injective hr θ b)]
      exact h'.mv hr θ b
end Equi

/-! ### Sectors.  The first five lemmas are applications of those of
`SymmetricPlan.lean` (#6892). -/

private theorem exp_sector (q a : ℕ) : Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) =
    Complex.exp (((a * (2 * Real.pi / q) : ℝ) : ℂ) * Complex.I) := Cone.exp_sector q a

/-- Every nonzero number is in one of the `q` sectors. -/
private theorem exists_sector {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ≠ 0) :
    ∃ a < q, ∃ z ∈ Cone q, w = z * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) :=
  Cone.exists_sector hq hw

/-- The sector is unique. -/
private theorem sector_unique {q a b : ℕ} (ha : a < q) (hb : b < q) {z z' : ℂ} (hz : z ∈ Cone q)
    (hz' : z' ∈ Cone q)
    (h : z * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) =
      z' * Complex.exp (2 * Real.pi * (b : ℕ) / q * Complex.I)) : a = b :=
  Cone.sector_unique ha hb hz hz' h

private theorem one_mem_cone {q : ℕ} (hq : 0 < q) : (1 : ℂ) ∈ Cone q := Cone.one_mem hq

private theorem rel_rot (c x : P) (q j : ℕ) : rel c (rotAbout c (2 * Real.pi * j / q) x) =
    rel c x * Complex.exp (2 * Real.pi * (j : ℕ) / q * Complex.I) := Cone.rel_rot c x q j

/-- The rotation of an offset by `a` sectors. -/
abbrev ω (q a : ℕ) : ℂ := Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I)

private theorem ω_pow (q a : ℕ) : ω q a = pgZ q ^ a := by
  rw [ω, pgZ, ← Complex.exp_nat_mul]; congr 1; ring

private theorem ω_add (q a b : ℕ) : ω q (a + b) = ω q a * ω q b := by
  simp only [ω_pow, pow_add]

private theorem ω_self {q : ℕ} (hq : q ≠ 0) (a : ℕ) : ω q (a + q) = ω q a := by
  rw [ω_pow, ω_pow, pow_add, (pgZ_prim hq).pow_eq_one, mul_one]

private theorem ω_ne (q a : ℕ) : ω q a ≠ 0 := Complex.exp_ne_zero _

private theorem rel_inj {c x y : P} (h : rel c x = rel c y) : x = y :=
  pgC_injective (sub_left_injective h)

private theorem rel_self (c : P) : rel c c = 0 := sub_self _

private theorem rel_ne {c x : P} (h : x ≠ c) : rel c x ≠ 0 := fun h' =>
  h (rel_inj (h'.trans (rel_self c).symm))

/-- **A direct similarity from offsets**: `W` is the image of `V` if the offsets agree up to one
nonzero complex number. -/
theorem directSim_of_rel {V W : Finset P} {c d : P} {k : ℂ} (hk : k ≠ 0)
    (h1 : ∀ v ∈ V, ∃ w ∈ W, rel c w = k * rel d v) (h2 : ∀ w ∈ W, ∃ v ∈ V, rel c w = k * rel d v) :
    DirectSim V W := by
  let t : ℂ := pgC c - k * pgC d
  let b : P := !₂[t.re, t.im]
  have hb : pgC b = t := by apply Complex.ext <;> simp [pgC, b]
  have e : ∀ v, rel c (dirSim ‖k‖ k.arg b v) = k * rel d v := fun v => by
    rw [rel, pgC_dirSim, Complex.norm_mul_exp_arg_mul_I, hb, rel]; ring
  refine ⟨‖k‖, norm_pos_iff.2 hk, k.arg, b, ?_⟩
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨v, hv, h⟩ := h2 w hw
    exact ⟨v, hv, rel_inj ((e v).trans h.symm)⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, h⟩ := h1 v hv
    rwa [rel_inj ((e v).trans h.symm)]

/-! ### Classes of the start -/

section Classes
variable {V : Finset P}

theorem rel_of_mem_orbit {x y : P} (h : y ∈ orbit V x) :
    ∃ j < symQ V, rel (centroid V) y = rel (centroid V) x * ω (symQ V) j := by
  obtain ⟨j, hj, rfl⟩ := mem_orbit.1 h
  exact ⟨j, hj, rel_rot _ _ _ _⟩

theorem sum_orbit (hq : 1 < symQ V) {x : P} (hx : x ≠ centroid V) :
    centroid (orbit V x) = centroid V := by
  have hc := card_orbit hx
  refine centroid_eq_of_sum (by rw [hc]; omega) ?_
  have hz : ∑ j ∈ Finset.range (symQ V), pgZ (symQ V) ^ j = 0 :=
    (pgZ_prim (by omega)).geom_sum_eq_zero hq
  rw [hc, orbit, Finset.sum_image fun i hi j hj h =>
    rot_index_inj hx (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h]
  simp only [pgC_rot_j, Finset.sum_add_distrib, ← Finset.sum_mul, hz, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, zero_mul, add_zero]

theorem free_of_symQ (hq : 1 < symQ V) : centroid V ∉ V := fun h => by
  rw [symQ_of_centroid_mem h] at hq; omega

theorem nonempty_of_symQ (hq : 1 < symQ V) : V.Nonempty := by
  rcases V.eq_empty_or_nonempty with rfl | h
  · have := symQ_le_card (∅ : Finset P); simp at this; omega
  · exact h

/-- `size = α q` when the centre is free. -/
theorem card_eq_alpha_mul (hV : V.Nonempty) (hc : centroid V ∉ V) : V.card = alpha V * symQ V := by
  rw [Finset.card_eq_sum_card_image (orbit V) V, alpha, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun o ho => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ho
  rw [← card_orbit (V := V) (x := x) (fun h => hc (h ▸ hx))]
  congr 1
  ext y
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2 ▸ self_mem_orbit hV y, fun h => ⟨orbit_subset hV hx h, orbit_eq_of_mem hV h⟩⟩

/-- The points of rank 0: the frame class. -/
def frame0 (V : Finset P) : Finset P := V.filter fun x => rank V x = 0

theorem frame0_eq (hR : Ranks) (hq : 1 < symQ V) :
    ∃ x ∈ V, rank V x = 0 ∧ x ≠ centroid V ∧ frame0 V = orbit V x := by
  have hc := free_of_symQ hq
  have hV := nonempty_of_symQ hq
  obtain ⟨h1, -, h3⟩ := hR V hc
  obtain ⟨x, hx, h0⟩ := h3 0 (alpha_pos hV)
  refine ⟨x, hx, h0, fun h => hc (h ▸ hx), ?_⟩
  ext y
  rw [frame0, Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩; exact (h1 x hx y hy).1 (h0.trans h.symm)
  · intro hy
    have hy' := orbit_subset hV hx hy
    exact ⟨hy', ((h1 x hx y hy').2 hy).symm.trans h0⟩

theorem frame0_centroid (hR : Ranks) (hq : 1 < symQ V) :
    (frame0 V).Nonempty ∧ centroid (frame0 V) = centroid V ∧ (frame0 V).card = symQ V := by
  obtain ⟨x, hx, -, hne, h⟩ := frame0_eq hR hq
  rw [h]
  exact ⟨⟨x, self_mem_orbit ⟨x, hx⟩ x⟩, sum_orbit hq hne, card_orbit hne⟩

/-- The colour of design B of a class that is not BLACK. -/
def job0 (g μ r : ℕ) : Col g μ := role g μ (if r < 2 then r else r - 1)

theorem job0_eq_init {r : ℕ} (h2 : r ≠ 2) : job0 g μ r = .init ↔ r = 0 := by
  unfold job0 role
  constructor
  · intro h
    split_ifs at h <;> omega
  · rintro rfl; simp

theorem job0_ok (r : ℕ) : job0 g μ r = .init ∨ job0 g μ r = .up ∨ ∃ j, job0 g μ r = .grp j := by
  unfold job0 role
  generalize (if r < 2 then r else r - 1) = a
  split_ifs
  · exact .inl rfl
  · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inr (.inl rfl)

theorem job0_ne_off (r : ℕ) : job0 g μ r ≠ .off := by
  rcases job0_ok (g := g) (μ := μ) r with h | h | ⟨j, h⟩ <;> rw [h] <;> simp

theorem job0_frame {r : ℕ} (h2 : r ≠ 2) : (job0 g μ r).frame ↔ r = 0 := by
  rw [← job0_eq_init (g := g) (μ := μ) h2]
  rcases job0_ok (g := g) (μ := μ) r with h | h | ⟨j, h⟩ <;> rw [h] <;> simp [Col.frame]

theorem crole_two : crole g μ 2 = black g μ := by simp [crole]

theorem crole_of_ne {r : ℕ} (h2 : r ≠ 2) : crole g μ r = lit (job0 g μ r) := by
  simp [crole, h2, job0]

theorem crole_ne_off (r : ℕ) : crole g μ r ≠ lit .off := by
  by_cases h : r = 2
  · subst h; rw [crole_two]; exact (lit_ne_black _).symm
  · rw [crole_of_ne h]; exact fun h' => job0_ne_off r (lit_inj h')

/-- **The team of the robots that are not BLACK** (in place of Lemma 3): the start gives the centre,
the sectors, and in every sector a robot of the frame, of the leaders and of the first `u` groups. -/
theorem team_exists (hR : Ranks) (hq : 1 < symQ V) {n' : ℕ} (st : Fin n' → P)
    (hst : ∀ i, st i ∈ V ∧ rank V (st i) ≠ 2) (hsurj : ∀ x ∈ V, rank V x ≠ 2 → ∃ i, st i = x)
    {u : ℕ} (hu : u + 3 ≤ alpha V) :
    ∃ T : Team n' (symQ V) g μ u, T.c = centroid V ∧ (∀ i, T.job i = job0 g μ (rank V (st i))) ∧
      ∀ i, (∃ z ∈ Cone (symQ V), rel T.c (st i) = z * T.sec i) ∧
        (rank V (st i) = 0 → rel T.c (st i) = T.sec i) := by
  have hc := free_of_symQ hq
  have hV := nonempty_of_symQ hq
  obtain ⟨h1, -, h3⟩ := hR V hc
  obtain ⟨x0, hx0, h0, hne, -⟩ := frame0_eq hR hq
  set q := symQ V with hqd
  set c := centroid V with hcd
  have hb : rel c x0 ≠ 0 := rel_ne hne
  have hex : ∀ i, ∃ a < q, ∃ z ∈ Cone q, rel c (st i) = z * (rel c x0 * ω q a) := fun i => by
    have hi : rel c (st i) ≠ 0 := rel_ne fun h => hc (h ▸ (hst i).1)
    obtain ⟨a, ha, z, hz, h⟩ := exists_sector (q := q) hq (div_ne_zero hi hb)
    refine ⟨a, ha, z, hz, ?_⟩
    rw [div_eq_iff hb] at h
    rw [h]; ring
  choose a ha z hz hrel using hex
  have huniq : ∀ i b, b < q → ∀ z' ∈ Cone q, rel c (st i) = z' * (rel c x0 * ω q b) → a i = b := by
    intro i b hb' z' hz' h
    refine sector_unique (ha i) hb' (hz i) hz' (mul_right_cancel₀ hb ?_)
    rw [hrel i] at h
    linear_combination h
  refine ⟨{ c := c, sec := fun i => rel c x0 * ω q (a i), job := fun i => job0 g μ (rank V (st i)),
            job_ok := fun i => job0_ok _, base := rel c x0, base_ne := hb,
            sec_mem := fun i => ⟨a i, ha i, rfl⟩, cover := ?_ }, rfl, fun i => rfl, fun i =>
            ⟨⟨z i, hz i, hrel i⟩, fun h => ?_⟩⟩
  · intro l hl
    have hk : ∃ k < alpha V, k ≠ 2 ∧ job0 g μ k = l := by
      rcases hl with rfl | rfl | ⟨j, hj, rfl⟩
      · exact ⟨0, by omega, by omega, (job0_eq_init (by omega)).2 rfl⟩
      · exact ⟨1, by omega, by omega, by simp [job0, role]⟩
      · refine ⟨j.1 + 3, by omega, by omega, ?_⟩
        simp [job0, role]
    obtain ⟨k, hk, hk2, hkl⟩ := hk
    obtain ⟨x, hx, hxk⟩ := h3 k hk
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩; exact ⟨a i, ha i, rfl⟩
    · rintro ⟨b, hb', rfl⟩
      obtain ⟨i0, hi0⟩ := hsurj x hx (by omega)
      set y := rotAbout c (2 * Real.pi * (b + (q - a i0) : ℕ) / q) x with hy
      have hyo : y ∈ orbit V x := rot_mem_orbit hV _ x
      have hyV := orbit_subset hV hx hyo
      have hyk : rank V y = k := ((h1 x hx y hyV).2 hyo).symm.trans hxk
      obtain ⟨i, hi⟩ := hsurj y hyV (by omega)
      have hyr : rel c y = z i0 * (rel c x0 * ω q b) := by
        have e1 : ω q (b + (q - a i0)) * ω q (a i0) = ω q b := by
          rw [← ω_add, show b + (q - a i0) + a i0 = b + q by have := ha i0; omega,
            ω_self (by omega)]
        rw [hy, rel_rot, ← hi0, hrel i0]
        linear_combination (z i0 * rel c x0) * e1
      refine ⟨i, by rw [hi, hyk, hkl], ?_⟩
      rw [huniq i b hb' (z i0) (hz i0) (by rw [hi, hyr])]
  · obtain ⟨j, hj, e⟩ := rel_of_mem_orbit ((h1 x0 hx0 _ (hst i).1).1 (h0.trans h.symm))
    have e' : rel c (st i) = 1 * (rel c x0 * ω q j) := by rw [one_mul]; exact e
    show rel c (st i) = rel c x0 * ω q (a i)
    rw [huniq i j hj 1 (one_mem_cone (by omega)) e', e', one_mul]
end Classes

/-! ### Central patterns -/

theorem centroid_core {W : Finset P} (hW : Central W) (hne : (core W).Nonempty) :
    centroid (core W) = centroid W := by
  have hc : (core W).card + 1 = W.card := Finset.card_erase_add_one hW
  refine centroid_eq_of_sum hne.card_pos.ne' ?_
  have h1 : ∑ x ∈ core W, pgC x + pgC (centroid W) = ∑ x ∈ W, pgC x :=
    Finset.sum_erase_add _ _ hW
  have h2 : (W.card : ℂ) * pgC (centroid W) = ∑ x ∈ W, pgC x := by
    have : (W.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨_, hW⟩).ne'
    rw [pgC_centroid, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have h3 : (W.card : ℂ) = (core W).card + 1 := by exact_mod_cast hc.symm
  rw [h3] at h2
  linear_combination h1 - h2

theorem mem_iff_core {W : Finset P} (hW : Central W) (y : P) :
    y ∈ W ↔ y = centroid W ∨ y ∈ core W := by
  rw [core, Finset.mem_erase]
  constructor
  · intro h; by_cases e : y = centroid W
    · exact .inl e
    · exact .inr ⟨e, h⟩
  · rintro (rfl | h)
    · exact hW
    · exact h.2

/-- Two central patterns whose cores are similar are similar. -/
theorem directSim_of_core {W W' : Finset P} (hW : Central W) (hW' : Central W')
    (hne : (core W).Nonempty) (h : DirectSim (core W) (core W')) : DirectSim W W' := by
  obtain ⟨r, hr, θ, b, e⟩ := h
  refine ⟨r, hr, θ, b, ?_⟩
  have hc : centroid W' = dirSim r θ b (centroid W) := by
    rw [← centroid_core hW' (e ▸ hne.image _), e, centroid_dirSim hne hr, centroid_core hW hne]
  ext y
  rw [mem_iff_core hW', e, hc, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨_, hW, rfl⟩
    · exact ⟨x, (mem_iff_core hW x).2 (.inr hx), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_iff_core hW x).1 hx with rfl | hx
    · exact .inl rfl
    · exact .inr ⟨x, hx, rfl⟩

theorem muS_core {S : Fin m → Finset P} (h : ∀ i, Central (S i) ∧ (core (S i)).Nonempty) :
    muS (fun i => core (S i)) ≤ muS S := by
  refine Finset.sup_le fun i _ => le_trans (Finset.card_le_card fun j hj => ?_)
    (Finset.le_sup (f := fun i => (Finset.univ.filter fun j => DirectSim (S j) (S i)).card)
      (Finset.mem_univ i))
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, directSim_of_core (h j).1 (h i).1 (h j).2 hj.2⟩

/-- Two central patterns with one class each beside the centre are similar. -/
theorem directSim_of_one_class {W W' : Finset P} {q : ℕ} (hq : 2 ≤ q) (hW : Central W)
    (hW' : Central W') (h : (core W).card = q ∧ q ∣ symQ (core W))
    (h' : (core W').card = q ∧ q ∣ symQ (core W')) : DirectSim W W' := by
  have key : ∀ {U : Finset P}, (core U).card = q ∧ q ∣ symQ (core U) → Central U →
      (core U).Nonempty ∧ ∃ x, rel (centroid (core U)) x ≠ 0 ∧ ∀ y, y ∈ core U ↔
        ∃ j < q, rel (centroid (core U)) y = rel (centroid (core U)) x * ω q j := by
    intro U hU hc
    have hne : (core U).Nonempty := Finset.card_pos.1 (by omega)
    have hs : symQ (core U) = q := le_antisymm (hU.1 ▸ symQ_le_card _)
      (Nat.le_of_dvd (one_le_symQ hne) hU.2)
    obtain ⟨x, hx⟩ := hne
    have hxc : x ≠ centroid (core U) := fun h => free_of_symQ (V := core U) (by omega) (h ▸ hx)
    have ho : orbit (core U) x = core U := Finset.eq_of_subset_of_card_le
      (orbit_subset ⟨x, hx⟩ hx) (by rw [card_orbit hxc, hs, hU.1])
    refine ⟨⟨x, hx⟩, x, rel_ne hxc, fun y => ⟨fun hy => ?_, ?_⟩⟩
    · rw [← ho] at hy
      obtain ⟨j, hj, e⟩ := rel_of_mem_orbit hy
      rw [hs] at hj e
      exact ⟨j, hj, e⟩
    · rintro ⟨j, hj, e⟩
      have := rot_mem ⟨x, hx⟩ j hx
      rw [hs] at this
      rwa [rel_inj (e.trans (rel_rot _ _ _ _).symm)]
  obtain ⟨hne, x, hx, h1⟩ := key h hW
  obtain ⟨-, x', hx', h1'⟩ := key h' hW'
  refine directSim_of_core hW hW' hne (directSim_of_rel (c := centroid (core W'))
    (d := centroid (core W)) (div_ne_zero hx' hx) (fun v hv => ?_) fun w hw => ?_)
  · obtain ⟨j, hj, e⟩ := (h1 v).1 hv
    obtain ⟨w, hw⟩ : ∃ w, rel (centroid (core W')) w = rel (centroid (core W')) x' * ω q j :=
      ⟨_, rel_rot _ x' q j⟩
    refine ⟨w, (h1' w).2 ⟨j, hj, hw⟩, ?_⟩
    rw [hw, e]; field_simp
  · obtain ⟨j, hj, e⟩ := (h1' w).1 hw
    obtain ⟨v, hv⟩ : ∃ v, rel (centroid (core W)) v = rel (centroid (core W)) x * ω q j :=
      ⟨_, rel_rot _ x q j⟩
    refine ⟨v, (h1 v).2 ⟨j, hj, hv⟩, ?_⟩
    rw [hv, e]; field_simp

/-- **The counts of a central instance**: at least three classes, so that there are a frame class,
leaders and a BLACK class. -/
theorem central_counts {w : SeqWorld} (hw : Feasible w) (hq : 1 < symQ (startSet w))
    (hc : ∀ i, Central (w.2.2.seq i)) : 3 ≤ alpha (startSet w) ∧
      w.1 = alpha (startSet w) * symQ (startSet w) ∧ ∀ i, (core (w.2.2.seq i)).Nonempty ∧
        (core (w.2.2.seq i)).card < w.1 := by
  have hV := nonempty_of_symQ hq
  have hn : w.1 = alpha (startSet w) * symQ (startSet w) := by
    rw [← card_eq_alpha_mul hV (free_of_symQ hq), startSet,
      Finset.card_image_of_injective _ w.2.2.startDistinct, Finset.card_univ, Fintype.card_fin]
  have hcard : ∀ i, (core (w.2.2.seq i)).card + 1 = (w.2.2.seq i).card :=
    fun i => Finset.card_erase_add_one (hc i)
  have hne : ∀ i, (core (w.2.2.seq i)).Nonempty := fun i => by
    rw [← Finset.card_pos]
    by_contra h
    have := hw.point i (by have := hcard i; omega)
    omega
  have hdvd : ∀ i, symQ (startSet w) ∣ (core (w.2.2.seq i)).card := fun i => by
    have hf : centroid (core (w.2.2.seq i)) ∉ core (w.2.2.seq i) := by
      rw [centroid_core (hc i) (hne i)]; exact Finset.notMem_erase _ _
    rw [card_eq_alpha_mul (hne i) hf]
    exact (hw.sym i).mul_left _
  have hlt : ∀ i, (core (w.2.2.seq i)).card < w.1 := fun i => by
    have := hcard i; have := hw.size i; omega
  refine ⟨?_, hn, fun i => ⟨hne i, hlt i⟩⟩
  by_contra h3
  have hone : ∀ i, (core (w.2.2.seq i)).card = symQ (startSet w) := fun i => by
    obtain ⟨k, hk⟩ := hdvd i
    have h1 := hlt i
    have h2 := (hne i).card_pos
    have h4 : alpha (startSet w) * symQ (startSet w) ≤ 2 * symQ (startSet w) :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : symQ (startSet w) * k < symQ (startSet w) * 2 := by rw [← hk]; omega
    have h6 := lt_of_mul_lt_mul_left' h5
    have h7 : k ≠ 0 := by rintro rfl; omega
    rw [hk, show k = 1 by omega, mul_one]
  exact w.2.2.consecutive ⟨0, w.2.2.length⟩ (directSim_of_one_class hq (hc _) (hc _)
    ⟨hone _, hw.sym _⟩ ⟨hone _, hw.sym _⟩)

/-! ### The program -/

/-- **The protocol for central sequences**: design B on the robots that are not BLACK. -/
def cprog (p : ℕ → Plan m g μ) : RuleProg :=
  .ofPairs (lit .off) (fun V x l => {o | CAns p V x l o.1 o.2})
    fun _ hr θ b _ _ _ _ _ h => CAns.mv hr θ b h

/-- The rule does not use the marks for multiplicity (p. 90580, footnote 1). -/
theorem cprog_readsPairs (p : ℕ → Plan m g μ) : (cprog p).ReadsPairs :=
  RuleProg.ofPairs_readsPairs _ _ _

theorem cprog_c (p : ℕ → Plan m g μ) : (cprog p).c = g + μ + 6 :=
  congrArg (· + 1) (card_col (g := g) (μ := μ))

/-- The rule of `cprog`, with the palette written out. -/
def crule (p : ℕ → Plan m g μ) : Rule (Fintype.card (Col g μ) + 1) := (cprog p).R

/-- The answers of a program on pairs, on a configuration. -/
theorem mem_ofPairs {k c : ℕ} (off : Fin c) (Q : Finset (P × Fin c) → P → Fin c → Set (Fin c × P))
    (h) (cf : Snap k c) (x : P) (l : Fin c) (o : Fin c × P) :
    o ∈ (RuleProg.ofPairs off Q h).R (obs cf) x l ↔ o ∈ Q (Finset.univ.image cf) x l ∨
      (¬ (Q (Finset.univ.image cf) x l).Nonempty ∧ o = (l, x)) := by
  by_cases hne : (Q (Finset.univ.image cf) x l).Nonempty
  · rw [RuleProg.ofPairs_obs off Q h cf x l hne]
    exact ⟨.inl, fun h => h.elim id fun h => absurd hne h.1⟩
  · have e' : ¬ (Q (pairs (obs cf)) x l).Nonempty := by rw [pairs_obs]; exact hne
    have e : (RuleProg.ofPairs off Q h).R (obs cf) x l = {(l, x)} :=
      orStay_of_empty (R := fun C => Q (pairs C)) (C := obs cf) e'
    exact (Set.ext_iff.1 e o).trans ⟨fun h => .inr ⟨hne, Set.mem_singleton_iff.1 h⟩,
      fun h => h.elim (fun h => absurd ⟨o, h⟩ hne) fun h => Set.mem_singleton_iff.2 h.2⟩

/-- The colours of the frame class stay in it and its robots do not move; nobody turns `off`. -/
theorem Ans.keeps {p : Plan m g μ} {V : Seen g μ} {x D : P} {l l' : Col g μ} (h : Ans p V x l l' D)
    (hl : l ≠ .off) : l' ≠ .off ∧ (l'.frame ↔ l.frame) ∧ (l.frame → D = x) := by
  cases h with
  | cross hl' => cases l <;> simp_all [Col.frame, Col.leader]
  | _ => simp_all [Col.frame]

/-! ### Set-up and FIXCENTRAL in a run -/

section Dynamics
variable (st : Fin n → P)

/-- The start as a set. -/
abbrev base0 : Finset P := Finset.univ.image st

/-- The rank of the class of a robot at the start. -/
def rk (i : Fin n) : ℕ := rank (base0 st) (st i)

theorem st_mem (i : Fin n) : st i ∈ base0 st := Finset.mem_image_of_mem _ (Finset.mem_univ i)

variable {st} {p : ℕ → Plan m g μ} {h : ℕ → GS n (Fintype.card (Col g μ) + 1)}

/-- **Set-up.**  All robots take the colour of their class, nobody moves, and no old decision is
pending. -/
theorem all_painted (hg : Run (crule p) h) (hf : Fair h) (h0 : h 0 = start st (lit .off)) :
    ∃ t, Turns.Quiet (h t) ∧ cur (h t) = fun i => (st i, crole g μ (rk st i)) := by
  refine (arrive_all hg hf (t := 0) (C := fun i => (st i, lit .off))
    (by
      rw [h0]
      exact fun j => ⟨fun _ _ _ e => by simp [start] at e, fun _ e => by simp [start] at e⟩)
    (by rw [h0]; rfl) Set.univ (fun i => crole g μ (rk st i)) st
    (fun _ _ _ j hj => absurd (Set.mem_univ j) hj) ?_).elim ?_
  · intro C hC hne i _ o ho
    have hC' : ∀ i, (C i).1 = st i ∧ ((C i).2 = lit .off ∨ (C i).2 = crole g μ (rk st i)) := by
      intro i
      rcases hC.2 i (Set.mem_univ i) with e | ⟨e1, e2⟩
      · rw [e]; exact ⟨rfl, .inl rfl⟩
      · rw [segment_same] at e2; exact ⟨e2, .inr e1⟩
    have hfst : (Finset.univ.image C).image Prod.fst = base0 st := by
      rw [Finset.image_image]; exact Finset.image_congr fun i _ => (hC' i).1
    obtain ⟨j, hj⟩ : ∃ j, (C j).2 = lit .off := by
      by_contra hcon
      push Not at hcon
      exact hne (funext fun i => by
        rw [arrived_of_mem (Set.mem_univ i)]
        exact Prod.ext (hC' i).1 ((hC' i).2.resolve_left (hcon i)))
    have hoff : ¬ ∀ a ∈ Finset.univ.image C, a.2 ≠ lit .off := fun h =>
      h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hj
    rcases (mem_ofPairs _ _ _ C _ _ o).1 ho with ho | ⟨hno, rfl⟩
    · rcases CAns.inv ho with ⟨-, e2, e3⟩ | ⟨-, -, -, hs⟩ | ⟨-, -, -, -, -, hs, -⟩
      · rw [hfst, (hC' i).1] at e2
        exact ⟨e2, .inl (e3.trans (hC' i).1)⟩
      · exact absurd hs hoff
      · exact absurd hs.1 hoff
    · rcases (hC' i).2 with e | e
      · refine absurd ?_ hno
        rw [e]
        exact ⟨(_, _), CAns.paint (by rw [hfst]; exact ⟨_, st_mem st i⟩)⟩
      · exact ⟨e, .inl (hC' i).1⟩
  · rintro t ⟨-, h1, h2, -⟩
    exact ⟨t, h1, h2.trans (funext fun i => arrived_of_mem (Set.mem_univ i))⟩

/-- A configuration after the set-up: a robot of rank 2 is BLACK; another one has a colour of design B,
a frame colour iff its rank is 0, and then it is where it started. -/
def Fit (st : Fin n → P) (C : Snap n (Fintype.card (Col g μ) + 1)) : Prop := ∀ i,
  (rk st i = 2 ∧ (C i).2 = black g μ) ∨ (rk st i ≠ 2 ∧ ∃ l : Col g μ, (C i).2 = lit l ∧ l ≠ .off ∧
    (l.frame ↔ rk st i = 0) ∧ (rk st i = 0 → (C i).1 = st i))

theorem Fit.off {C : Snap n (Fintype.card (Col g μ) + 1)} (hC : Fit st C) :
    ∀ a ∈ Finset.univ.image C, a.2 ≠ lit .off := by
  simp only [Finset.forall_mem_image]
  intro i _ e
  rcases hC i with ⟨-, h⟩ | ⟨-, l, h, hl, -⟩
  · exact lit_ne_black _ (e.symm.trans h)
  · exact hl (lit_inj (h.symm.trans e))

theorem Fit.frame {C : Snap n (Fintype.card (Col g μ) + 1)} (hC : Fit st C) :
    framePts (others (Finset.univ.image C)) = frame0 (base0 st) := by
  ext x
  simp only [framePts, frame0, Finset.mem_image, Finset.mem_filter, Prod.exists,
    mem_others, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, l, ⟨⟨i, hi⟩, hl⟩, rfl⟩
    rcases hC i with ⟨-, h⟩ | ⟨-, l', h, -, h1, h2⟩
    · rw [hi] at h; exact absurd h (lit_ne_black _)
    · rw [hi] at h
      have h0 := h1.1 (lit_inj h ▸ hl)
      have e := h2 h0
      rw [hi] at e
      exact ⟨⟨i, e.symm⟩, by rw [show x = st i from e]; exact h0⟩
  · rintro ⟨⟨i, rfl⟩, h0⟩
    rcases hC i with ⟨h, -⟩ | ⟨-, l, h, -, h1, h2⟩
    · exact absurd (h0.symm.trans h) (by omega)
    · exact ⟨_, l, ⟨⟨i, Prod.ext (h2 h0) h⟩, h1.2 h0⟩, rfl⟩

variable (hR : Ranks) (hq : 1 < symQ (base0 st))
include hR hq

theorem Fit.mid {C : Snap n (Fintype.card (Col g μ) + 1)} (hC : Fit st C) :
    mid (Finset.univ.image C) = centroid (base0 st) := by
  rw [Central.mid, hC.frame, (frame0_centroid hR hq).2.1]

/-- With every BLACK robot at the centre, a configuration after the set-up is settled. -/
theorem Fit.settled {C : Snap n (Fintype.card (Col g μ) + 1)} (hC : Fit st C)
    (hb : ∀ i, rk st i = 2 → (C i).1 = centroid (base0 st)) : Settled (Finset.univ.image C) := by
  refine ⟨hC.off, ?_⟩
  simp only [Finset.forall_mem_image]
  intro i _ e
  rw [hC.mid hR hq]
  rcases hC i with ⟨h, -⟩ | ⟨-, l, h, -⟩
  · exact hb i h
  · exact absurd (h.symm.trans e) (lit_ne_black _)

/-- **FIXCENTRAL** (Algorithm 10, p. 90594).  All BLACK robots reach the centre.  The others have not
moved, they keep their colours, and no old decision is pending. -/
theorem all_fixed (hg : Run (crule p) h) (hf : Fair h) (h0 : h 0 = start st (lit .off)) :
    ∃ t, Turns.Quiet (h t) ∧ ∀ i,
      (rk st i = 2 → cur (h t) i = (centroid (base0 st), black g μ)) ∧
      (rk st i ≠ 2 → cur (h t) i = (st i, lit (job0 g μ (rk st i)))) := by
  obtain ⟨t0, q0, c0⟩ := all_painted hg hf h0
  have hfit : ∀ C, Between (fun i => (st i, crole g μ (rk st i))) {i | rk st i = 2}
      (fun _ => black g μ) (fun _ => centroid (base0 st)) C → Fit st C := by
    intro C hC i
    by_cases hi : rk st i = 2
    · refine .inl ⟨hi, ?_⟩
      rcases hC.2 i hi with e | ⟨e, -⟩
      · rw [e]; show crole g μ (rk st i) = _; rw [hi, crole_two]
      · exact e
    · rw [hC.1 i hi]
      exact .inr ⟨hi, _, crole_of_ne hi, job0_ne_off _, job0_frame hi, fun _ => rfl⟩
  have hset : ∀ C, Between (fun i => (st i, crole g μ (rk st i))) {i | rk st i = 2}
      (fun _ => black g μ) (fun _ => centroid (base0 st)) C → C ≠ arrived
      (fun i => (st i, crole g μ (rk st i))) {i | rk st i = 2}
      (fun _ => black g μ) (fun _ => centroid (base0 st)) → ¬ Settled (Finset.univ.image C) := by
    intro C hC hne hs
    refine hne (funext fun i => ?_)
    by_cases hi : rk st i = 2
    · rw [arrived_of_mem (show i ∈ {i | rk st i = 2} from hi)]
      have hb : (C i).2 = black g μ := (hfit C hC i).elim (·.2) fun h => absurd hi h.1
      refine Prod.ext ?_ hb
      rw [← (hfit C hC).mid hR hq]
      exact hs.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hb
    · rw [arrived_of_notMem (show i ∉ {i | rk st i = 2} from hi), hC.1 i hi]
  refine (arrive_all hg hf q0 c0 {i | rk st i = 2} (fun _ => black g μ)
    (fun _ => centroid (base0 st)) ?_ ?_).elim ?_
  · intro C hC hne j hj o ho
    rcases (mem_ofPairs _ _ _ C _ _ o).1 ho with ho | ⟨-, rfl⟩
    · rcases CAns.inv ho with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, -, -, -, hs, -⟩
      · exact absurd e ((hfit C hC).off _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      · rcases hfit C hC j with ⟨h, -⟩ | ⟨-, l, h, -⟩
        · exact absurd h hj
        · exact absurd (h.symm.trans e) (lit_ne_black _)
      · exact absurd hs (hset C hC hne)
    · rfl
  · intro C hC hne i hi o ho
    have hb : (C i).2 = black g μ := (hfit C hC i).elim (·.2) fun h => absurd hi h.1
    rcases (mem_ofPairs _ _ _ C _ _ o).1 ho with ho | ⟨hno, -⟩
    · rcases CAns.inv ho with ⟨e, -⟩ | ⟨-, e2, e3, -⟩ | ⟨k, -, e, -⟩
      · exact absurd (e.symm.trans hb) (lit_ne_black _)
      · exact ⟨e2, .inl (e3.trans ((hfit C hC).mid hR hq))⟩
      · exact absurd (e.symm.trans hb) (lit_ne_black _)
    · refine absurd ?_ hno
      rw [hb]
      exact ⟨(_, _), CAns.fix (hfit C hC).off
        (by rw [(hfit C hC).frame]; exact (frame0_centroid hR hq).1)⟩
  · rintro t ⟨-, h1, h2, -⟩
    exact ⟨t, h1, fun i => ⟨fun hi => (congrFun h2 i).trans (arrived_of_mem hi),
      fun hi => ((congrFun h2 i).trans (arrived_of_notMem hi)).trans (by rw [crole_of_ne hi])⟩⟩

/-- After FIXCENTRAL: a BLACK robot is at the centre and holds no decision that changes something; the
other robots keep colours of design B, also in their pending decisions, and the frame does not move. -/
def Inv (st : Fin n → P) (s : GS n (Fintype.card (Col g μ) + 1)) : Prop := ∀ i,
  (rk st i = 2 ∧ s.lt i = black g μ ∧ s.pos i = centroid (base0 st) ∧ Harmless s i) ∨
  (rk st i ≠ 2 ∧ (∃ l : Col g μ, s.lt i = lit l ∧ l ≠ .off ∧ (l.frame ↔ rk st i = 0) ∧
      (rk st i = 0 → s.pos i = st i)) ∧
    (∀ cf l y, s.ph i = .looked cf l y → ∃ k : Col g μ, l = lit k ∧ k ≠ .off ∧
      (k.frame ↔ rk st i = 0) ∧ (rk st i = 0 → y = st i)) ∧
    ∀ y, s.ph i = .moving y → rk st i = 0 → y = st i)

omit hR hq in
theorem Inv.fit {s : GS n (Fintype.card (Col g μ) + 1)} (hs : Inv st s) : Fit st (cur s) :=
  fun i => (hs i).imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩

theorem Inv.settled {s : GS n (Fintype.card (Col g μ) + 1)} (hs : Inv st s) :
    Settled (Finset.univ.image (cur s)) :=
  hs.fit.settled hR hq fun i hi => (hs i).elim (·.2.2.1) fun h => absurd hi h.1

/-- **BLACK robots stay at the centre for ever**, and no stale decision can change that. -/
theorem Inv.step {a b : GS n (Fintype.card (Col g μ) + 1)} (ha : Inv st a)
    (hs : Step (crule p) a b) : Inv st b := by
  intro i
  rcases ha i with ⟨h1, h2, h3, h4⟩ | ⟨h1, ⟨l, h2, h3, h4, h5⟩, h6, h7⟩
  · have hnull : Null (crule p) (cur a) i := by
      intro o ho
      rcases (mem_ofPairs _ _ _ (cur a) _ _ o).1 ho with ho | ⟨-, rfl⟩
      · rcases CAns.inv ho with ⟨e, -⟩ | ⟨-, e2, e3, -⟩ | ⟨k, -, e, -⟩
        · exact absurd (e.symm.trans h2) (lit_ne_black _)
        · exact Prod.ext (e2.trans h2.symm) ((e3.trans (ha.fit.mid hR hq)).trans h3.symm)
        · exact absurd (e.symm.trans h2) (lit_ne_black _)
      · rfl
    obtain ⟨k1, k2, k3⟩ := harmless_step hs h4 fun _ => .inl hnull
    exact .inl ⟨h1, k3.trans h2, k2.trans h3, k1⟩
  · refine .inr ⟨h1, ?_⟩
    cases hp : a.ph i with
    | idle =>
      obtain ⟨k1, k2, k3⟩ := hs.of_idle hp
      refine ⟨⟨l, k2.trans h2, h3, h4, fun h => k1.trans (h5 h)⟩, ?_, ?_⟩
      · intro cf l' y e
        rcases k3 with k3 | ⟨l1, y1, k3, D, hD, hm⟩
        · rw [k3] at e; cases e
        · rw [k3] at e; cases e
          rcases (mem_ofPairs _ _ _ (cur a) _ _ _).1 hD with hD | ⟨-, hD⟩
          · rcases CAns.inv hD with ⟨e, -⟩ | ⟨e, -⟩ | ⟨k, k', e, e', hk, -, hA⟩
            · exact absurd (lit_inj (h2.symm.trans e)) h3
            · exact absurd (h2.symm.trans e) (lit_ne_black _)
            · obtain rfl := lit_inj (h2.symm.trans e)
              obtain ⟨a1, a2, a3⟩ := Ans.keeps hA hk
              refine ⟨k', e', a1, a2.trans h4, fun h => ?_⟩
              have hD' : D = a.pos i := a3 (h4.2 h)
              rw [hD'] at hm
              exact (nonRigid_self hm).trans (h5 h)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hD
            exact ⟨l, h2, h3, h4, fun h => (nonRigid_self hm).trans (h5 h)⟩
      · intro y e
        rcases k3 with k3 | ⟨l1, y1, k3, -⟩ <;> rw [k3] at e <;> cases e
    | looked cf l1 y1 =>
      obtain ⟨k1, k2⟩ := hs.of_looked hp
      obtain ⟨k, e1, e2, e3, e4⟩ := h6 _ _ _ hp
      rcases k2 with ⟨k2, k3⟩ | ⟨k2, k3⟩
      · refine ⟨⟨l, k2.trans h2, h3, h4, fun h => k1.trans (h5 h)⟩, fun cf' l' y e => ?_,
          fun y e => ?_⟩
        · rw [k3] at e; cases e; exact ⟨k, e1, e2, e3, e4⟩
        · rw [k3] at e; cases e
      · refine ⟨⟨k, k2.trans e1, e2, e3, fun h => k1.trans (h5 h)⟩, fun cf' l' y e => ?_,
          fun y e => ?_⟩
        · rw [k3] at e; cases e
        · rw [k3] at e; cases e; exact e4
    | moving y1 =>
      obtain ⟨k1, k2⟩ := hs.of_moving hp
      have hy := h7 _ hp
      rcases k2 with ⟨k2, k3⟩ | ⟨k2, k3⟩
      · refine ⟨⟨l, k1.trans h2, h3, h4, fun h => ?_⟩, fun cf' l' y e => ?_, fun y e => ?_⟩
        · rw [h5 h, hy h, segment_same] at k3; exact k3
        · rw [k2] at e; cases e
        · rw [k2] at e; cases e; exact hy
      · refine ⟨⟨l, k1.trans h2, h3, h4, fun h => k3.trans (hy h)⟩, fun cf' l' y e => ?_,
          fun y e => ?_⟩ <;> rw [k2] at e <;> cases e

end Dynamics

/-! ### The robots that are not BLACK make a run of design B -/

section Projection
variable {n' : ℕ}

/-- The colour of design B. -/
def pr (a : Fin (Fintype.card (Col g μ) + 1)) : Fin (Fintype.card (Col g μ)) :=
  if h : a.1 < Fintype.card (Col g μ) then ⟨a.1, h⟩ else code g μ .off

theorem pr_lit (l : Col g μ) : pr (lit l) = code g μ l := by
  unfold pr
  rw [dite_eq_left (show (lit l).1 < _ from (code g μ l).2)]
  rfl

/-- The phase of a robot, with the configurations it saw restricted to the robots `E`. -/
def prPh (E : Fin n' → Fin n) :
    Ph n (Fintype.card (Col g μ) + 1) → Ph n' (Fintype.card (Col g μ))
  | .idle => .idle
  | .looked cf l y => .looked (fun j => ((cf (E j)).1, pr (cf (E j)).2)) (pr l) y
  | .moving y => .moving y

/-- The state of the robots `E`. -/
def prS (E : Fin n' → Fin n) (s : GS n (Fintype.card (Col g μ) + 1)) :
    GS n' (Fintype.card (Col g μ)) :=
  ⟨fun j => s.pos (E j), fun j => pr (s.lt (E j)), fun j => prPh E (s.ph (E j))⟩

/-- A step to an equal state. -/
theorem step_to {k c : ℕ} {R : Rule c} {a b b' : GS k c} (h : Step R a b') (e : b = b') :
    Step R a b := e ▸ h

theorem update_on {E : Fin n' → Fin n} (hE : Function.Injective E) {α β : Type} (F : α → β)
    (f : Fin n → α) (j : Fin n') (v : α) : (fun j' => F (Function.update f (E j) v (E j'))) =
      Function.update (fun j' => F (f (E j'))) j (F v) := by
  funext j'
  by_cases h : j' = j
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne (hE.ne h)]

theorem update_off {E : Fin n' → Fin n} {i : Fin n} (hi : ∀ j, E j ≠ i) {α β : Type} (F : α → β)
    (f : Fin n → α) (v : α) : (fun j' => F (Function.update f i v (E j'))) =
      fun j' => F (f (E j')) :=
  funext fun j' => by rw [Function.update_of_ne (hi j')]

variable {st : Fin n → P} {p : ℕ → Plan m g μ} {E : Fin n' → Fin n}
  (hE : Function.Injective E) (hE' : ∀ i, rk st i ≠ 2 ↔ ∃ j, E j = i)

include hE' in
/-- The robots `E` see of each other what the rule leaves when it ignores BLACK. -/
theorem seen_prS {s : GS n (Fintype.card (Col g μ) + 1)} (hs : Inv st s) :
    seen (Finset.univ.image (cur (prS E s))) = others (Finset.univ.image (cur s)) := by
  ext ⟨x, k⟩
  simp only [seen, mem_others, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨j, hj⟩
    rcases hs (E j) with ⟨h, -⟩ | ⟨-, ⟨l, h, -⟩, -⟩
    · exact absurd h ((hE' _).2 ⟨j, rfl⟩)
    · have h1 : (s.pos (E j), (code g μ).symm (pr (s.lt (E j)))) = (x, k) := hj
      rw [h, pr_lit, Equiv.symm_apply_apply] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact ⟨E j, Prod.ext rfl h⟩
  · rintro ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hi
    have h3 : rk st i ≠ 2 :=
      (hs i).elim (fun h => absurd (h2.symm.trans h.2.1) (lit_ne_black _)) (·.1)
    obtain ⟨j, rfl⟩ := (hE' i).1 h3
    refine ⟨j, Prod.ext h1 ?_⟩
    show (code g μ).symm (pr (s.lt (E j))) = k
    rw [h2, pr_lit, Equiv.symm_apply_apply]

variable (hR : Ranks) (hq : 1 < symQ (base0 st))
include hE' hR hq

theorem answer_prS {s : GS n (Fintype.card (Col g μ) + 1)} (hs : Inv st s) (j : Fin n')
    {l : Fin (Fintype.card (Col g μ) + 1)} {D : P}
    (h : (l, D) ∈ (crule p) (obs (cur s)) (s.pos (E j)) (s.lt (E j))) :
    (pr l, D) ∈ (prog p).R (obs (cur (prS E s))) (s.pos (E j)) (pr (s.lt (E j))) := by
  obtain ⟨-, ⟨k, hk, hk0, -⟩, -⟩ := (hs (E j)).resolve_left fun h => (hE' _).2 ⟨j, rfl⟩ h.1
  refine (mem_ofPairs _ _ _ (cur (prS E s)) _ _ _).2 ?_
  have hQ : ∀ o : Fin (Fintype.card (Col g μ)) × P,
      o ∈ rulePairs p (Finset.univ.image (cur (prS E s))) (s.pos (E j)) (pr (s.lt (E j))) ↔
      Ans (p (framePts (others (Finset.univ.image (cur s)))).card)
        (others (Finset.univ.image (cur s))) (s.pos (E j)) k ((code g μ).symm o.1) o.2 := by
    intro o
    rw [rulePairs, seen_prS hE' hs, hk, pr_lit, Equiv.symm_apply_apply]
    rfl
  rcases (mem_ofPairs _ _ _ (cur s) _ _ _).1 h with h | ⟨h, e⟩
  · rcases CAns.inv h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨k1, k2, e, e', -, -, hA⟩
    · exact absurd (lit_inj (hk.symm.trans e)) hk0
    · exact absurd (hk.symm.trans e) (lit_ne_black _)
    · obtain rfl := lit_inj (hk.symm.trans e)
      refine .inl ((hQ _).2 ?_)
      have e' : l = lit k2 := e'
      rw [e', pr_lit, Equiv.symm_apply_apply]
      exact hA
  · refine .inr ⟨?_, ?_⟩
    · rintro ⟨o, ho⟩
      refine h ⟨(lit ((code g μ).symm o.1), o.2), ?_⟩
      rw [hk]
      exact CAns.old hk0 (hs.settled hR hq)
        (by rw [hs.fit.frame]; exact (frame0_centroid hR hq).1) ((hQ o).1 ho)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl

include hE

/-- **One step of all robots is one step of design B, or no step, for those that are not BLACK.** -/
theorem step_prS {a b : GS n (Fintype.card (Col g μ) + 1)} (ha : Inv st a)
    (h : Step (crule p) a b) : Step (prog p).R (prS E a) (prS E b) := by
  have other : ∀ {i}, (¬ ∃ j, E j = i) → ∀ j, E j ≠ i := fun h j e => h ⟨j, e⟩
  cases h with
  | stay => exact .stay
  | look i l y h1 h2 =>
    by_cases hi : ∃ j, E j = i
    · obtain ⟨j, rfl⟩ := hi
      obtain ⟨D, hD, hm⟩ := h2
      have := Step.look (R := (prog p).R) (g := prS E a) j (pr l) y
        (show prPh E (a.ph (E j)) = _ by rw [h1]; rfl)
        ⟨D, answer_prS hE' hR hq ha j hD, hm⟩
      exact step_to this <| GS.ext' rfl rfl (update_on hE (prPh E) a.ph j _)
    · have e : prS E { a with ph := Function.update a.ph i (.looked (cur a) l y) } = prS E a :=
        GS.ext' rfl rfl (update_off (other hi) (prPh E) a.ph _)
      rw [e]; exact .stay
  | compute i cf l y h1 =>
    by_cases hi : ∃ j, E j = i
    · obtain ⟨j, rfl⟩ := hi
      have := Step.compute (R := (prog p).R) (g := prS E a) j _ (pr l) y
        (show prPh E (a.ph (E j)) = _ by rw [h1]; rfl)
      exact step_to this <| GS.ext' rfl (update_on hE pr a.lt j _) (update_on hE (prPh E) a.ph j _)
    · have e : prS E { a with lt := Function.update a.lt i l
                              ph := Function.update a.ph i (.moving y) } = prS E a :=
        GS.ext' rfl (update_off (other hi) pr a.lt _) (update_off (other hi) (prPh E) a.ph _)
      rw [e]; exact .stay
  | slide i y x h1 h2 =>
    by_cases hi : ∃ j, E j = i
    · obtain ⟨j, rfl⟩ := hi
      have := Step.slide (R := (prog p).R) (g := prS E a) j y x
        (show prPh E (a.ph (E j)) = _ by rw [h1]; rfl) h2
      exact step_to this <| GS.ext' (update_on hE id a.pos j _) rfl rfl
    · have e : prS E { a with pos := Function.update a.pos i x } = prS E a :=
        GS.ext' (update_off (other hi) id a.pos _) rfl rfl
      rw [e]; exact .stay
  | arrive i y h1 =>
    by_cases hi : ∃ j, E j = i
    · obtain ⟨j, rfl⟩ := hi
      have := Step.arrive (R := (prog p).R) (g := prS E a) j y
        (show prPh E (a.ph (E j)) = _ by rw [h1]; rfl)
      exact step_to this <| GS.ext' (update_on hE id a.pos j _) rfl (update_on hE (prPh E) a.ph j _)
    · have e : prS E { a with pos := Function.update a.pos i y
                              ph := Function.update a.ph i .idle } = prS E a :=
        GS.ext' (update_off (other hi) id a.pos _) rfl (update_off (other hi) (prPh E) a.ph _)
      rw [e]; exact .stay

end Projection

theorem fair_prS {n' : ℕ} (E : Fin n' → Fin n) {h : ℕ → GS n (Fintype.card (Col g μ) + 1)}
    (hf : Fair h) : Fair fun t => prS E (h t) := by
  intro j T
  obtain ⟨t, ht, ⟨y, h1⟩, h2⟩ := hf (E j) T
  exact ⟨t, ht, ⟨y, show prPh E _ = _ by rw [h1]; rfl⟩, show prPh E _ = _ by rw [h2]; rfl⟩

/-! ### Assembly -/

/-- From the painted state, the phases P1 to P4 of design B form all patterns, one after the other,
for ever. -/
theorem forms_forever {n' q : ℕ} (p : ℕ → Plan m g μ) (S : Fin m → Finset P) (hm : 0 < m)
    (hq : 2 ≤ q) (hp : (p q).Good q S) (T : Team n' q g μ (p q).used)
    (h1 : Signal p q S) (h2 : Place p q S) (h3 : Finish p q S) (h4 : Identify p q S)
    {h : ℕ → St n' g μ} (hR : Run (prog p).R h) (hF : Fair h) (h0 : Painted T (h 0)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ k, Formed T (p q) ⟨k % m, Nat.mod_lt k hm⟩ (h (τ k)) := by
  replace h1 := h1 hq hp
  replace h2 := h2 hq hp
  replace h3 := h3 hq hp
  replace h4 := h4 hq hp
  have hF' : ∀ i t, Signalled T (p q) i (h t) → ∃ t' > t, Formed T (p q) i (h t') := by
    intro i t ht
    obtain ⟨a, ha, h'⟩ := h2 _ T i h hR hF t ht
    obtain ⟨b, hb, h''⟩ := h3 _ T i h hR hF a h'
    exact ⟨b, lt_trans ha hb, h''⟩
  let I : ℕ → Fin m := fun k => ⟨k % m, Nat.mod_lt k hm⟩
  have hI : ∀ k, (p q).nxt (I k) = I (k + 1) := fun k => Fin.ext (Nat.mod_add_mod k m 1)
  have start' : ∃ t, Formed T (p q) (I 0) (h t) := by
    obtain ⟨b, -, hb⟩ := h1 _ T h hR hF 0 h0
    have e : (p q).first = I 0 := Fin.ext (Nat.zero_mod _).symm
    rw [e] at hb
    obtain ⟨d, -, hd⟩ := hF' _ b hb
    exact ⟨d, hd⟩
  have next : ∀ k t, Formed T (p q) (I k) (h t) → ∃ t' > t, Formed T (p q) (I (k + 1)) (h t') := by
    intro k t ht
    obtain ⟨a, ha, h'⟩ := h4 _ T _ h hR hF t ht
    rw [hI] at h'
    obtain ⟨b, hb, h''⟩ := hF' _ a h'
    exact ⟨b, lt_trans ha hb, h''⟩
  let τ : ∀ k, {t // Formed T (p q) (I k) (h t)} := fun k =>
    Nat.rec ⟨start'.choose, start'.choose_spec⟩
      (fun k t => ⟨(next k t.1 t.2).choose, (next k t.1 t.2).choose_spec.2⟩) k
  exact ⟨fun k => (τ k).1, strictMono_nat_of_lt_succ fun k => (next k _ (τ k).2).choose_spec.1,
    fun k => (τ k).2⟩

/-- **The core formed around the BLACK robots is the central pattern** (`S_i⁻` with its centre is
`S_i`, p. 90594). -/
theorem central_shows {n' q : ℕ} {pl : Plan m g μ} {S : Fin m → Finset P} (hq : 2 ≤ q)
    (hG : pl.Good q fun i => core (S i)) (i : Fin m) (hc : Central (S i))
    (T : Team n' q g μ pl.used) {E : Fin n' → Fin n} {s : GS n (Fintype.card (Col g μ) + 1)}
    (hF : Formed T pl i (prS E s)) (hb : ∀ k, (∃ j, E j = k) ∨ s.pos k = T.c)
    (hex : ∃ k, s.pos k = T.c) : DirectSim (S i) (points s.pos) := by
  obtain ⟨s0, hs0, hf⟩ := hG.forms i
  have hmem : ∀ a < q, ∀ z ∈ pl.marks i, ∃ y ∈ core (S i),
      rel (centroid (core (S i))) y = s0 * ω q a * z := fun a ha z hz => by
    have : s0 * ω q a * z ∈ (core (S i)).image (rel (centroid (core (S i)))) := by
      rw [hf]
      exact Finset.mem_image.2 ⟨(a, z), Finset.mk_mem_product (Finset.mem_range.2 ha) hz, rfl⟩
    exact Finset.mem_image.1 this
  have hne : (core (S i)).Nonempty := by
    obtain ⟨y, hy, -⟩ := hmem 0 (by omega) 1 (Finset.mem_insert_self _ _)
    exact ⟨y, hy⟩
  rw [centroid_core hc hne] at hf hmem
  -- every robot that is not BLACK is at a mark of its sector
  have hrob : ∀ j, ∃ z ∈ pl.marks i, rel T.c (s.pos (E j)) = z * T.sec j := by
    intro j
    obtain ⟨-, f1, f2, f3⟩ := hF j
    rcases T.job_ok j with h | h | ⟨k, h⟩
    · exact ⟨1, Finset.mem_insert_self _ _, by rw [one_mul]; exact (f1 h).2⟩
    · obtain ⟨-, z, rfl, hz⟩ := f2 h
      exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hz⟩
    · obtain ⟨-, z, rfl, hz⟩ := f3 k h
      exact ⟨_, hG.tar_marks i k, hz⟩
  -- every mark of every sector is occupied
  have hocc : ∀ a < q, ∀ z ∈ pl.marks i, ∃ j, rel T.c (s.pos (E j)) = z * (T.base * ω q a) := by
    intro a ha z hz
    have sec : ∀ l : Col g μ, (l = .init ∨ l = .up ∨ ∃ j : Fin g, j.1 < pl.used ∧ l = .grp j) →
        ∃ j, T.job j = l ∧ T.sec j = T.base * ω q a := fun l hl => by
      have : T.base * ω q a ∈ (Finset.univ.filter fun i => T.job i = l).image T.sec := by
        rw [T.cover l hl]; exact Finset.mem_image.2 ⟨a, Finset.mem_range.2 ha, rfl⟩
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 this
      exact ⟨j, (Finset.mem_filter.1 hj).2, e⟩
    simp only [Plan.marks, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hz
    rcases hz with rfl | rfl | ⟨k, hk, rfl⟩
    · obtain ⟨j, h, e⟩ := sec _ (.inl rfl)
      exact ⟨j, by rw [one_mul, ← e]; exact ((hF j).2.1 h).2⟩
    · obtain ⟨j, h, e⟩ := sec _ (.inr (.inl rfl))
      obtain ⟨-, z, rfl, hz⟩ := (hF j).2.2.1 h
      exact ⟨j, by rw [← e]; exact hz⟩
    · obtain ⟨j, h, e⟩ := sec _ (.inr (.inr ⟨k, hk, rfl⟩))
      obtain ⟨-, z, rfl, hz⟩ := (hF j).2.2.2 k h
      exact ⟨j, by rw [← e]; exact hz⟩
  refine directSim_of_rel (c := T.c) (d := centroid (S i)) (div_ne_zero T.base_ne hs0) ?_ ?_
  · intro v hv
    rcases (mem_iff_core hc v).1 hv with rfl | hv
    · obtain ⟨k, hk⟩ := hex
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k), by
        rw [hk, rel_self, rel_self, mul_zero]⟩
    · have := Finset.mem_image_of_mem (rel (centroid (S i))) hv
      rw [hf] at this
      obtain ⟨⟨a, z⟩, haz, e⟩ := Finset.mem_image.1 this
      obtain ⟨ha, hz⟩ := Finset.mem_product.1 haz
      obtain ⟨j, hj⟩ := hocc a (Finset.mem_range.1 ha) z hz
      have e' : s0 * ω q a * z = rel (centroid (S i)) v := e
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (E j)), ?_⟩
      rw [hj, ← e']; field_simp
  · intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    rcases hb k with ⟨j, rfl⟩ | hk
    · obtain ⟨z, hz, e⟩ := hrob j
      obtain ⟨a, ha, e'⟩ : ∃ a < q, T.sec j = T.base * ω q a := T.sec_mem j
      obtain ⟨y, hy, hy'⟩ := hmem a ha z hz
      refine ⟨y, (mem_iff_core hc y).2 (.inr hy), ?_⟩
      rw [e, e', hy']; field_simp
    · exact ⟨_, hc, by rw [hk, rel_self, rel_self, mul_zero]⟩

/-- **One central instance is solved**, from the phase statements P1 to P4 of design B. -/
theorem solves_of_central (hR : Ranks) (w : SeqWorld) (p : ℕ → Plan w.2.1 g μ)
    (hq : 1 < symQ (startSet w)) (hc : ∀ i, Central (w.2.2.seq i))
    (hu : (p (symQ (startSet w))).used + 3 ≤ alpha (startSet w))
    (hp : (p (symQ (startSet w))).Good (symQ (startSet w)) fun i => core (w.2.2.seq i))
    (h1 : Signal p (symQ (startSet w)) fun i => core (w.2.2.seq i))
    (h2 : Place p (symQ (startSet w)) fun i => core (w.2.2.seq i))
    (h3 : Finish p (symQ (startSet w)) fun i => core (w.2.2.seq i))
    (h4 : Identify p (symQ (startSet w)) fun i => core (w.2.2.seq i)) :
    SolvesAbs (cprog p).R (cprog p).off w := by
  intro h hRun hF h0
  replace hRun : Run (crule p) h := hRun
  let st := w.2.2.start
  have hq' : 1 < symQ (base0 st) := hq
  obtain ⟨t, q1, c1⟩ := all_fixed (st := st) hR hq' hRun hF h0
  let e := (Fintype.equivFin {i : Fin w.1 // rk st i ≠ 2}).symm
  let E : Fin (Fintype.card {i : Fin w.1 // rk st i ≠ 2}) → Fin w.1 := fun j => (e j).1
  have hE : Function.Injective E := Subtype.val_injective.comp e.injective
  have hE' : ∀ i, rk st i ≠ 2 ↔ ∃ j, E j = i := fun i =>
    ⟨fun hi => ⟨e.symm ⟨i, hi⟩, by simp [E]⟩, by rintro ⟨j, rfl⟩; exact (e j).2⟩
  have inv0 : Inv st (h t) := by
    intro i
    by_cases hi : rk st i = 2
    · obtain ⟨a, b⟩ := Prod.mk.inj ((c1 i).1 hi)
      exact .inl ⟨hi, b, a, q1 i⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj ((c1 i).2 hi)
      refine .inr ⟨hi, ⟨_, b, job0_ne_off _, job0_frame hi, fun _ => a⟩, fun cf l y hl => ?_,
        fun y hy _ => ((q1 i).2 y hy).trans a⟩
      obtain ⟨e1, e2⟩ := (q1 i).1 _ _ _ hl
      exact ⟨_, e1.trans b, job0_ne_off _, job0_frame hi, fun _ => e2.trans a⟩
  have inv : ∀ s, Inv st (h (t + s)) := fun s => by
    induction s with
    | zero => exact inv0
    | succ s ih => exact ih.step hR hq' (hRun (t + s))
  obtain ⟨T, T1, T2, T3⟩ := team_exists (g := g) (μ := μ) (V := base0 st) hR hq' (fun j => st (E j))
    (fun j => ⟨st_mem st _, (hE' _).2 ⟨j, rfl⟩⟩) (fun x hx hx2 => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, hj⟩ := (hE' i).1 hx2
      exact ⟨j, by rw [hj]⟩) hu
  have painted : Painted T (prS E (h (t + 0))) := by
    intro j
    have hj : rk st (E j) ≠ 2 := (hE' _).2 ⟨j, rfl⟩
    obtain ⟨a, b⟩ := Prod.mk.inj ((c1 (E j)).2 hj)
    have b' : (prS E (h (t + 0))).lt j = code g μ (T.job j) := by
      show pr ((h t).lt (E j)) = _
      rw [b, pr_lit, T2 j]; rfl
    have a' : (prS E (h (t + 0))).pos j = st (E j) := a
    refine ⟨?_, fun hl => ⟨by rw [b', hl], ?_⟩, fun hl => ⟨by rw [b', hl], ?_⟩,
      fun k hl => ⟨by rw [b', hl], ?_⟩⟩
    · unfold SymmetricDesign.Quiet
      show prPh E ((h t).ph (E j)) = _ ∨ (∃ cf, prPh E ((h t).ph (E j)) = .looked cf
        (pr ((h t).lt (E j))) ((h t).pos (E j))) ∨
        prPh E ((h t).ph (E j)) = .moving ((h t).pos (E j))
      cases hph : (h t).ph (E j) with
      | idle => exact .inl rfl
      | looked cf l y =>
        obtain ⟨rfl, rfl⟩ := (q1 (E j)).1 _ _ _ hph
        exact .inr (.inl ⟨_, rfl⟩)
      | moving y =>
        obtain rfl := (q1 (E j)).2 _ hph
        exact .inr (.inr rfl)
    · rw [a']
      exact (T3 j).2 ((job0_eq_init hj).1 ((T2 j).symm.trans hl))
    · rw [a']; exact (T3 j).1
    · rw [a']; exact (T3 j).1
  obtain ⟨τ, hτ, hform⟩ := forms_forever p _ w.2.2.length hq hp T h1 h2 h3 h4
    (h := fun s => prS E (h (t + s))) (fun s => step_prS hE hE' hR hq' (inv s) (hRun (t + s)))
    (fair_prS E (hF.shift t)) painted
  refine ⟨fun k => t + τ k, fun a b hab => Nat.add_lt_add_left (hτ hab) t, fun k => ?_⟩
  have hb : ∀ i, rk st i = 2 → (h (t + τ k)).pos i = T.c := fun i hi => by
    rw [T1]; exact (inv (τ k) i).elim (·.2.2.1) fun h => absurd hi h.1
  refine central_shows hq hp _ (hc _) T (hform k) (fun i => ?_) ?_
  · by_cases hi : rk st i = 2
    · exact .inr (hb i hi)
    · exact .inl ((hE' i).1 hi)
  · obtain ⟨x, hx, hx2⟩ := (hR (base0 st) (free_of_symQ hq')).2.2 2
      (by have : 3 ≤ alpha (base0 st) := le_trans (by omega) hu
          omega)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨i, hb i hx2⟩

/-- The target of S5 for Theorem 17: the protocol reads the sequence only. -/
def CentralTarget : Prop := ∃ A : SeqData → RuleProg, (∀ S, (A S).ReadsPairs) ∧ ∀ w : SeqWorld,
  Feasible w → 1 < symQ (startSet w) → (∀ i, Central (w.2.2.seq i)) →
    SolvesAbs (A w.2.2.data).R (A w.2.2.data).off w

/-- The target of S5 for the colour bound. -/
def CentralColours : Prop := ∀ w : SeqWorld, Feasible w → 1 < symQ (startSet w) →
  (∀ i, Central (w.2.2.seq i)) → ∃ A : RuleProg, A.ReadsPairs ∧
    A.c ≤ alpha (startSet w) + muS w.2.2.seq + 3 ∧ SolvesAbs A.R A.off w

/-- What a plan for the cores needs. -/
theorem core_ok {w : SeqWorld} (hw : Feasible w) (hq : 1 < symQ (startSet w))
    (hc : ∀ i, Central (w.2.2.seq i)) (i : Fin w.2.1) : (core (w.2.2.seq i)).Nonempty ∧
      centroid (core (w.2.2.seq i)) ∉ core (w.2.2.seq i) ∧
      symQ (startSet w) ∣ symQ (core (w.2.2.seq i)) ∧
      symQ (startSet w) ∣ (core (w.2.2.seq i)).card := by
  have hne := ((central_counts hw hq hc).2.2 i).1
  have hf : centroid (core (w.2.2.seq i)) ∉ core (w.2.2.seq i) := by
    rw [centroid_core (hc i) hne]; exact Finset.notMem_erase _ _
  exact ⟨hne, hf, hw.sym i, card_eq_alpha_mul hne hf ▸ (hw.sym i).mul_left _⟩

/-- **The colour bound for central sequences, from the pieces of design B.** -/
theorem centralColours_of (hR : Ranks) (hP : PlansExist) (hF : Phases) : CentralColours := by
  intro w hw hq hc
  obtain ⟨h3, hn, hd⟩ := central_counts hw hq hc
  obtain ⟨p, hu, hp⟩ := hP w.2.1 (alpha (startSet w) - 3) (muS w.2.2.seq) _
    (alpha (startSet w) - 3) (fun i => core (w.2.2.seq i)) w.2.2.length hq le_rfl
    (fun i => by
      obtain ⟨a, b, c, k, hk⟩ := core_ok hw hq hc i
      refine ⟨a, b, c, ?_⟩
      have h1 := (hd i).2
      rw [hk, hn, mul_comm (alpha _)] at h1
      have h2 := Nat.lt_of_mul_lt_mul_left h1
      rw [hk, mul_comm]
      exact Nat.mul_le_mul_right _ (by omega))
    (muS_core fun i => ⟨hc i, (hd i).1⟩)
  obtain ⟨a, b, c, d, -⟩ := hF _ _ _ (fun _ => p) (symQ (startSet w)) fun i => core (w.2.2.seq i)
  exact ⟨cprog fun _ => p, cprog_readsPairs _, by rw [cprog_c]; omega,
    solves_of_central hR w _ hq hc (by omega) hp a b c d⟩

/-- The sequence of the cores `S_i⁻`. -/
def coreData (S : SeqData) : SeqData := ⟨S.1, fun i => core (S.2 i)⟩

/-- **Theorem 17 for `q(start) > 1` and central sequences, from the pieces of design B.** -/
theorem centralTarget_of (hR : Ranks) (hP : PlansExist) (hF : Phases) : CentralTarget := by
  refine ⟨fun S => if h : Nonempty (Plan (coreData S).1
      (Finset.univ.sup fun i => ((coreData S).2 i).card) (muS (coreData S).2))
    then cprog (bestPlan (coreData S) h.some) else cprog (m := 1) (g := 0) (μ := 1)
      fun _ => ⟨one_pos, fun _ _ => 0, fun _ => 0, fun _ => 0, 0, fun _ => 0, 0⟩, ?_, ?_⟩
  · intro S; dsimp only; split_ifs <;> exact cprog_readsPairs _
  · intro w hw hq hc
    obtain ⟨h3, hn, hd⟩ := central_counts hw hq hc
    set M := Finset.univ.sup fun i => (core (w.2.2.seq i)).card with hM
    have hle : ∀ i, (core (w.2.2.seq i)).card ≤ M :=
      fun i => Finset.le_sup (f := fun i => (core (w.2.2.seq i)).card) (Finset.mem_univ i)
    have hex := hP w.2.1 M (muS fun i => core (w.2.2.seq i)) _
      (M / symQ (startSet w) - 2) (fun i => core (w.2.2.seq i))
      w.2.2.length hq ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
      (fun i => by
        obtain ⟨a, b, c, k, hk⟩ := core_ok hw hq hc i
        refine ⟨a, b, c, ?_⟩
        have h1 : k ≤ M / symQ (startSet w) := by
          rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← hk]; exact hle i
        rw [hk, mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)) le_rfl
    have hsup : M < w.1 := (Finset.sup_lt_iff (by
      rw [hn]; exact Nat.mul_pos (by omega) (by omega))).2 fun i _ => (hd i).2
    have hdiv : M / symQ (startSet w) < alpha (startSet w) :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn]; exact hsup)
    have hne : Nonempty (Plan (coreData w.2.2.data).1
        (Finset.univ.sup fun i => ((coreData w.2.2.data).2 i).card)
        (muS (coreData w.2.2.data).2)) := ⟨hex.choose⟩
    dsimp only
    rw [dite_eq_left hne]
    have hb : bestPlan (coreData w.2.2.data) hne.some (symQ (startSet w)) = hex.choose :=
      dite_eq_left hex
    obtain ⟨a, b, c, d, -⟩ := hF _ _ _ (bestPlan (coreData w.2.2.data) hne.some)
      (symQ (startSet w)) fun i => core (w.2.2.seq i)
    refine solves_of_central hR w _ hq hc ?_ ?_ a b c d
    · rw [hb, hex.choose_spec.1]; omega
    · rw [hb]; exact hex.choose_spec.2

end
end MobilityMatters.Survey.PatternSequences.Lights.Central
