module

public import MobilityMatters.Formalization.Bound.Gathering.FstaSsync
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Plane.CommonTargetContraction
public import MobilityMatters.Plane.FrameDist
public import MobilityMatters.Survey.Gathering.FcomSsyncTeraiElectRule
public import MobilityMatters.Survey.Gathering.FstaSsyncWitnesses

@[expose] public section

/-!
# gathering/fsta_ssync: [Otaka2026TwoState] Theorem 3 (subtask of hub task 917)
-/

namespace MobilityMatters.Survey.Gathering.FstaSsyncOtakaUpper

/-!
## The program

The statement is existential in the program, and the program used here is **not** Algorithms 1-3
of the source: it has the same coloured final phase (Algorithm 4) and the same excluded starts,
but another oblivious phase, which needs neither the diameter-preserving election of its
reference [27] nor its Adjustment-LDS. The robots know `δ = 1`, `d` and `e = ε / 2`. The set of
locations is `S`; a *form* is a pair, or a pair with its midpoint; `L` is its length.

Colour A:
* `ShC`: `S` is wide and of no other class, or a form with `1 ≤ L`: contract towards the centre of
  the smallest enclosing circle by a common factor in `[1/2, 3/4]` that creates no new midpoint
  relation;
* `El`: `S` is not a form and has diameter less than `d - e/2`: the election rule of hub task 712;
* `GF`: forms of the other lengths: the endpoints go to the midpoint;
* `Tn`: a pair with `L < e`: move outwards to distance `2d - e/2` from the other point;
* `NP`: one diametral pair of trigger length or twice it, and more locations: go to its nearer end;
* the trigger pair, `L ∈ [2d - e, 2d)`, or that pair with its midpoint: go to the midpoint, take
  colour B; a pair with `L ∈ [d - e/2, d)`: go to the other point, take colour B.
Colour B: stay.

| Source item | Lean declaration | Status |
|---|---|---|
| the oblivious phase (role of Lemmas 2-3, another algorithm) | `sh_end`, `reach` | PROVED |
| [Otaka2026TwoState] Lemma 4 (p.13), the coloured phase | `finish` | PROVED |
| the rule does not depend on the frame (chirality, common unit) | `R_im` | PROVED |
| [Otaka2026TwoState] Theorem 3 (p.14), scope `4d < δ` | `otaka_fsta_two_colours` | PROVED |

Algorithms 1-3 and Lemmas 1-3 of the source are not formalised here.
-/

/-- The plane. -/
abbrev P := Plane.P

/-- The forms (at most two locations, or two locations and their midpoint). -/
abbrev Form := FcomSsyncTeraiAlg2.Form

/-- The oblivious election rule of hub task 712. -/
noncomputable abbrev rule := FcomSsyncTeraiElectRule.rule

/-! ## Points of a line -/

/-- The point `x + t (y - x)`. -/
noncomputable def af (x y : P) (t : ℝ) : P := x + t • (y - x)

/-- The midpoint. -/
noncomputable def md (x y : P) : P := af x y (1 / 2)

theorem af_apply (x y : P) (t : ℝ) (i : Fin 2) : af x y t i = x i + t * (y i - x i) := by
  simp [af]

theorem af_zero (x y : P) : af x y 0 = x := by simp [af]

theorem af_one (x y : P) : af x y 1 = y := by simp [af]

theorem dist_af_af (x y : P) (s t : ℝ) : dist (af x y s) (af x y t) = |s - t| * dist x y := by
  rw [dist_eq_norm, show af x y s - af x y t = (s - t) • (y - x) by unfold af; module, norm_smul,
    Real.norm_eq_abs, dist_comm x y, dist_eq_norm]

theorem dist_af_left (x y : P) (t : ℝ) : dist (af x y t) x = |t| * dist x y := by
  have := dist_af_af x y t 0
  rwa [af_zero, sub_zero] at this

theorem dist_af_right (x y : P) (t : ℝ) : dist (af x y t) y = |t - 1| * dist x y := by
  have := dist_af_af x y t 1
  rwa [af_one] at this

theorem af_swap (x y : P) (t : ℝ) : af x y t = af y x (1 - t) := by unfold af; module

theorem md_comm (x y : P) : md x y = md y x := by unfold md af; module

theorem md_eq (x y : P) : md x y = midpoint ℝ x y := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]; unfold md af; module

theorem dist_md_left (x y : P) : dist (md x y) x = dist x y / 2 := by
  rw [md, dist_af_left, abs_of_pos (by norm_num)]; ring

theorem dist_md_right (x y : P) : dist (md x y) y = dist x y / 2 := by
  rw [md_comm, dist_md_left, dist_comm]

theorem md_ne_left {x y : P} (h : x ≠ y) : md x y ≠ x := by
  rw [← dist_pos, dist_md_left]; have := dist_pos.2 h; linarith

theorem md_ne_right {x y : P} (h : x ≠ y) : md x y ≠ y := by
  rw [← dist_pos, dist_md_right]; have := dist_pos.2 h; linarith

theorem md_self (x : P) : md x x = x := by unfold md af; module

/-- Squared distances in coordinates. -/
theorem dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- Stewart's identity. -/
theorem stewart (x a c : P) (s : ℝ) : dist x (af a c s) ^ 2 =
    (1 - s) * dist x a ^ 2 + s * dist x c ^ 2 - s * (1 - s) * dist a c ^ 2 := by
  simp only [dsq, af_apply]; ring

theorem dist_af_le (a b z : P) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (af a b t) z ≤ (1 - t) * dist a z + t * dist b z := by
  rw [dist_eq_norm, show af a b t - z = (1 - t) • (a - z) + t • (b - z) by unfold af; module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
    abs_of_nonneg (by linarith), dist_eq_norm, dist_eq_norm]

/-! ## Smallest enclosing circles -/

/-- `c`, `r` are the centre and the radius of a smallest circle enclosing `S`. -/
def Sec (S : Finset P) (c : P) (r : ℝ) : Prop :=
  (∀ x ∈ S, dist x c ≤ r) ∧ ∀ c' r', (∀ x ∈ S, dist x c' ≤ r') → r ≤ r'

theorem exists_sec (S : Finset P) (hS : S.Nonempty) : ∃ c r, Sec S c r := by
  classical
  set f : P → ℝ := fun c => S.sup' hS (fun p => dist p c) with hf
  have hcont : Continuous f :=
    Continuous.finset_sup'_apply hS (fun p _ => continuous_const.dist continuous_id)
  have hle : ∀ c, ∀ p ∈ S, dist p c ≤ f c := fun c p hp =>
    Finset.le_sup' (fun p => dist p c) hp
  have hlub : ∀ c r, (∀ p ∈ S, dist p c ≤ r) → f c ≤ r := fun c r h =>
    Finset.sup'_le hS _ (fun p hp => h p hp)
  obtain ⟨p₀, hp₀⟩ := id hS
  have hmem : p₀ ∈ Metric.closedBall p₀ (f p₀) :=
    Metric.mem_closedBall_self (le_trans dist_nonneg (hle p₀ p₀ hp₀))
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall p₀ (f p₀)).exists_isMinOn ⟨p₀, hmem⟩
    hcont.continuousOn
  refine ⟨c, f c, hle c, fun c' r' h' => ?_⟩
  have hfc' := hlub c' r' h'
  by_cases hb : c' ∈ Metric.closedBall p₀ (f p₀)
  · exact le_trans (isMinOn_iff.1 hc c' hb) hfc'
  · have hp0 : f c ≤ f p₀ := isMinOn_iff.1 hc p₀ hmem
    rw [Metric.mem_closedBall, not_le, dist_comm] at hb
    have := hle c' p₀ hp₀
    linarith

theorem Sec.nonneg {S : Finset P} {c : P} {r : ℝ} (h : Sec S c r) (hS : S.Nonempty) : 0 ≤ r := by
  obtain ⟨x, hx⟩ := hS
  exact dist_nonneg.trans (h.1 x hx)

theorem Sec.sq_le {S : Finset P} {c z : P} {r M : ℝ} (h : Sec S c r) (hS : S.Nonempty)
    (hz : ∀ x ∈ S, dist x z ^ 2 ≤ M) : r ^ 2 ≤ M := by
  obtain ⟨x, hx⟩ := id hS
  have hM : 0 ≤ M := (sq_nonneg _).trans (hz x hx)
  have := h.2 z (Real.sqrt M) (fun x hx => Real.le_sqrt_of_sq_le (hz x hx))
  calc r ^ 2 ≤ Real.sqrt M ^ 2 := pow_le_pow_left₀ (h.nonneg hS) this 2
    _ = M := Real.sq_sqrt hM

/-- If `S'` lies in the disc `(c, r)`, its smallest circle has its centre close to `c`. -/
theorem Sec.shift {S' : Finset P} {c c' : P} {r r' : ℝ} (h : Sec S' c' r') (hS : S'.Nonempty)
    (hin : ∀ x ∈ S', dist x c ≤ r) : dist c' c ^ 2 ≤ r ^ 2 - r' ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hr' := h.nonneg hS
  have hrr : r' ≤ r := h.2 c r hin
  have hq : 0 ≤ r ^ 2 - r' ^ 2 := by nlinarith
  set q := r ^ 2 - r' ^ 2 with hqdef
  set E := dist c' c ^ 2 with hE
  have hE0 : 0 < E := lt_of_le_of_lt hq hcon
  set s := (E - q) / (2 * E) with hs
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hsE : s * (2 * E) = E - q := by rw [hs]; field_simp
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by linarith)]; linarith
  have key := h.sq_le (z := af c' c s) (M := (1 - s) * r' ^ 2 + s * r ^ 2 - s * (1 - s) * E) hS
    (fun x hx => by
      rw [stewart]
      have h1 : dist x c' ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ dist_nonneg (h.1 x hx) 2
      have h2 : dist x c ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg (hin x hx) 2
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - s)
      have h4 := mul_le_mul_of_nonneg_left h2 hs0.le
      linarith)
  have h5 : 0 ≤ s * (q - (1 - s) * E) := by rw [hqdef]; linarith
  have h6 : q - (1 - s) * E < 0 := by nlinarith
  nlinarith

theorem Sec.unique {S : Finset P} {c c' : P} {r r' : ℝ} (h : Sec S c r) (h' : Sec S c' r')
    (hS : S.Nonempty) : c = c' ∧ r = r' := by
  have e : r = r' := le_antisymm (h.2 _ _ h'.1) (h'.2 _ _ h.1)
  subst e
  have := h.shift hS h'.1
  refine ⟨dist_eq_zero.1 ?_, rfl⟩
  have h2 : dist c c' ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact pow_eq_zero_iff two_ne_zero |>.1 h2

/-- Contracting the points towards the centre by factors at least `1/2` at most halves the
radius. -/
theorem Sec.half {S : Finset P} {c z : P} {r ρ : ℝ} (h : Sec S c r) (hS : S.Nonempty)
    (hc : ∀ x ∈ S, ∃ μ, 1 / 2 ≤ μ ∧ μ ≤ 1 ∧ dist (af c x μ) z ≤ ρ) : r ≤ 2 * ρ := by
  have hr := h.nonneg hS
  obtain ⟨x₀, hx₀⟩ := id hS
  have hρ : 0 ≤ ρ := by obtain ⟨μ, _, _, h'⟩ := hc x₀ hx₀; exact dist_nonneg.trans h'
  have key := h.sq_le (z := z) (M := r ^ 2 / 2 + 2 * ρ ^ 2) hS (fun x hx => by
    obtain ⟨μ, h1, h2, h3⟩ := hc x hx
    have h4 : dist (af c x μ) z ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg h3 2
    have h5 : dist x c ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg (h.1 x hx) 2
    have e : μ * dist x z ^ 2 = μ * (1 - μ) * dist x c ^ 2 - (1 - μ) * dist z c ^ 2 +
        dist (af c x μ) z ^ 2 := by
      simp only [dsq, af_apply]; ring
    have h6 : 0 ≤ (1 - μ) * dist z c ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h7 : μ * (1 - μ) * dist x c ^ 2 ≤ μ * (r ^ 2 / 2) := by
      have : (1 - μ) * dist x c ^ 2 ≤ r ^ 2 / 2 := by nlinarith [sq_nonneg (dist x c)]
      calc _ = μ * ((1 - μ) * dist x c ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by linarith)
    have h8 : ρ ^ 2 ≤ μ * (2 * ρ ^ 2) := by nlinarith [sq_nonneg ρ]
    have h9 : μ * dist x z ^ 2 ≤ μ * (r ^ 2 / 2 + 2 * ρ ^ 2) := by linarith
    exact le_of_mul_le_mul_left h9 (by linarith))
  by_contra hcon
  push Not at hcon
  nlinarith

/-! ## Classes of location sets -/

/-- `S` is `{a, c}` or `{a, md a c, c}`. -/
def Fm (S : Finset P) (a c : P) : Prop :=
  a ≠ c ∧ a ∈ S ∧ c ∈ S ∧ ∀ x ∈ S, x = a ∨ x = c ∨ x = md a c

/-- `S` is a form with at least two locations. -/
def IsF (S : Finset P) : Prop := ∃ a c, Fm S a c

theorem Fm.symm {S : Finset P} {a c : P} (h : Fm S a c) : Fm S c a :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun x hx => by
    rw [md_comm]; rcases h.2.2.2 x hx with h | h | h <;> simp [h]⟩

theorem Fm.dist_lt {S : Finset P} {a c x y : P} (h : Fm S a c) (hx : x ∈ S) (hy : y ∈ S) :
    (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨ dist x y ≤ dist a c / 2 := by
  have h0 := dist_pos.2 h.1
  have h1 := dist_md_left a c
  have h2 := dist_md_right a c
  have h1' := dist_comm (md a c) a
  have h2' := dist_comm (md a c) c
  rcases h.2.2.2 x hx with rfl | rfl | rfl <;> rcases h.2.2.2 y hy with rfl | rfl | rfl
  · right; right; rw [dist_self]; linarith
  · left; exact ⟨rfl, rfl⟩
  · right; right; linarith
  · right; left; exact ⟨rfl, rfl⟩
  · right; right; rw [dist_self]; linarith
  · right; right; linarith
  · right; right; linarith
  · right; right; linarith
  · right; right; rw [dist_self]; linarith

theorem Fm.dist_le {S : Finset P} {a c x y : P} (h : Fm S a c) (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ dist a c := by
  have h0 := dist_pos.2 h.1
  rcases h.dist_lt hx hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
  · exact le_rfl
  · rw [dist_comm]
  · linarith

theorem Fm.unique {S : Finset P} {a c a' c' : P} (h : Fm S a c) (h' : Fm S a' c') :
    (a' = a ∧ c' = c) ∨ (a' = c ∧ c' = a) := by
  have h0 := dist_pos.2 h.1
  have h1 := h'.dist_le h.2.1 h.2.2.1
  rcases h.dist_lt h'.2.1 h'.2.2.1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · linarith

theorem Fm.two_le {S : Finset P} {a c : P} (h : Fm S a c) : 2 ≤ S.card :=
  Finset.one_lt_card.2 ⟨a, h.2.1, c, h.2.2.1, h.1⟩

theorem form_isF {S : Finset P} (h : 2 ≤ S.card) (hF : Form S) : IsF S := by
  rcases hF with hF | ⟨a, b, hab, rfl⟩
  · obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.1 (le_antisymm hF h)
    refine ⟨a, c, hac, by simp, by simp, fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    tauto
  · refine ⟨a, b, hab, by simp, by simp, fun x hx => ?_⟩
    rw [md_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    tauto

theorem isF_form {S : Finset P} (hF : IsF S) : Form S := by
  classical
  obtain ⟨a, c, hac, ha, hc, h⟩ := hF
  by_cases hm : md a c ∈ S
  · refine Or.inr ⟨a, c, hac, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, ← md_eq]
    constructor
    · intro hx; have := h x hx; tauto
    · rintro (rfl | rfl | rfl) <;> assumption
  · left
    refine (Finset.card_le_card (t := {a, c}) fun x hx => ?_).trans Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h x hx with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hx) hm

/-- All distances of `S` are less than `h`. -/
def Small (S : Finset P) (h : ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y < h

/-- The trigger band `[2d - e, 2d)`. -/
def Bd (d e l : ℝ) : Prop := 2 * d - e ≤ l ∧ l < 2 * d

/-- `{p, q}` is the only diametral pair of `S` and no location is equidistant from `p` and `q`;
the diameter is in the band or in twice the band, and `S` has a third location. -/
def NP (d e : ℝ) (S : Finset P) (p q : P) : Prop :=
  p ∈ S ∧ q ∈ S ∧ 3 ≤ S.card ∧ (Bd d e (dist p q) ∨ Bd d e (dist p q / 2)) ∧
  (∀ x ∈ S, ∀ y ∈ S, (x = p ∧ y = q) ∨ (x = q ∧ y = p) ∨ dist x y < dist p q) ∧
  ∀ x ∈ S, dist x p ≠ dist x q

theorem NP.symm {d e : ℝ} {S : Finset P} {p q : P} (h : NP d e S p q) : NP d e S q p := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h2, h1, h3, by rwa [dist_comm q p], fun x hx y hy => ?_, fun x hx => (h6 x hx).symm⟩
  rw [dist_comm q p]
  have := h5 x hx y hy
  tauto

theorem NP.unique {d e : ℝ} {S : Finset P} {p q p' q' : P} (h : NP d e S p q)
    (h' : NP d e S p' q') : (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p) := by
  rcases h.2.2.2.2.1 p' h'.1 q' h'.2.1 with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · rcases h'.2.2.2.2.1 p h.1 q h.2.1 with h2 | h2 | h2
    · exact Or.inl ⟨h2.1.symm, h2.2.symm⟩
    · exact Or.inr ⟨h2.2.symm, h2.1.symm⟩
    · linarith

theorem NP.not_fm {d e : ℝ} {S : Finset P} {p q a c : P} (h : NP d e S p q) : ¬ Fm S a c := by
  classical
  intro hf
  have hm : md a c ∈ S := by
    by_contra hm
    have : S.card ≤ 2 := (Finset.card_le_card (t := {a, c}) fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hf.2.2.2 x hx with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hx) hm).trans Finset.card_le_two
    have := h.2.2.1
    omega
  have e1 : dist (md a c) a = dist (md a c) c := by rw [dist_md_left, dist_md_right]
  have h6 := h.2.2.2.2.2 _ hm
  rcases h.2.2.2.2.1 a hf.2.1 c hf.2.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h1
  · exact h6 e1
  · exact h6 e1.symm
  · have := hf.dist_le h.1 h.2.1
    linarith

/-! ## The contraction factor -/

open Classical in
/-- `u`, or its contraction towards `c`. -/
noncomputable def ct (c : P) (t : ℝ) (b : Bool) (u : P) : P := if b = true then af c u t else u

/-- A contraction factor in `[1/2, 3/4]` for which no partial contraction of `S` makes a new
midpoint relation. -/
def Gen (S : Finset P) (c : P) (t : ℝ) : Prop :=
  1 / 2 ≤ t ∧ t ≤ 3 / 4 ∧ ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, w ≠ md u v → ∀ b₁ b₂ b₃ : Bool,
    ct c t b₃ w ≠ md (ct c t b₁ u) (ct c t b₂ v)

/-- The common contraction factor. -/
noncomputable def lam (S : Finset P) (c : P) : ℝ := Classical.epsilon (Gen S c)

theorem gen_exists (S : Finset P) (c : P) : ∃ t, Gen S c t := by
  classical
  set bad : (P × P × P) × (Bool × Bool × Bool) → Set ℝ := fun z =>
    {t | z.1.2.2 ≠ md z.1.1 z.1.2.1 ∧
      ct c t z.2.2.2 z.1.2.2 = md (ct c t z.2.1 z.1.1) (ct c t z.2.2.1 z.1.2.1)} with hbad
  have hsub : ∀ z, (bad z).Subsingleton := by
    rintro ⟨⟨u, v, w⟩, b₁, b₂, b₃⟩ s ⟨hne, hs⟩ t ⟨-, ht⟩
    by_contra hst
    apply hne
    have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
    have hc : ∀ i : Fin 2, w i = md u v i := by
      intro i
      have h1 := congrArg (fun p : P => p i) hs
      have h2 := congrArg (fun p : P => p i) ht
      simp only [md, af_apply]
      cases b₁ <;> cases b₂ <;> cases b₃ <;>
        simp only [ct, md, af_apply, ite_true, ite_false, Bool.false_eq_true] at h1 h2 <;>
        first
        | linarith
        | (apply mul_left_cancel₀ hst'; linear_combination (1 - t) * h1 - (1 - s) * h2)
    ext i; exact hc i
  have hfin : (⋃ z ∈ ((S ×ˢ S ×ˢ S) ×ˢ (Finset.univ : Finset (Bool × Bool × Bool))), bad z).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) (fun z _ => (hsub z).finite)
  obtain ⟨t, ht, hnot⟩ := (Set.Icc_infinite (show (1 / 2 : ℝ) < 3 / 4 by norm_num)).exists_notMem_finite hfin
  refine ⟨t, ht.1, ht.2, fun u hu v hv w hw hne b₁ b₂ b₃ he => hnot ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨((u, v, w), b₁, b₂, b₃), by simp [hu, hv, hw], hne, he⟩

theorem lam_gen (S : Finset P) (c : P) : Gen S c (lam S c) := Classical.epsilon_spec (gen_exists S c)

/-! ## The rule, as a relation -/

/-- The sets on which the robots contract the configuration. -/
def ShC (d e : ℝ) (S : Finset P) : Prop :=
  2 ≤ S.card ∧ (∀ p q, ¬ NP d e S p q) ∧ ¬ Small S (d - e / 2) ∧ ∀ a c, Fm S a c → 1 ≤ dist a c

/-- **The rule** for a robot of colour A at `x ∈ S`: destination `y` and new colour `k`. -/
structure R (d e : ℝ) (S : Finset P) (x y : P) (k : Fin 2) : Prop where
  one : S.card ≤ 1 → y = x
  tiny : ∀ a c, Fm S a c → x = a → dist a c < e → md a c ∉ S →
    y = af c a ((2 * d - e / 2) / dist a c) ∧ k = 0
  oth : ∀ a c, Fm S a c → x = a → d - e / 2 ≤ dist a c → dist a c < d → md a c ∉ S → y = c ∧ k = 1
  band : ∀ a c, Fm S a c → x = a → Bd d e (dist a c) → y = md a c ∧ k = 1
  half : ∀ a c, Fm S a c → x = a → dist a c < 1 → (dist a c < e → md a c ∈ S) →
    (d - e / 2 ≤ dist a c → dist a c < d → md a c ∈ S) → ¬ Bd d e (dist a c) → y = md a c ∧ k = 0
  mids : ∀ a c, Fm S a c → x = md a c → dist a c < 1 → ¬ Bd d e (dist a c) → y = x ∧ k = 0
  near : ∀ p q, NP d e S p q → dist x p < dist x q → y = p ∧ k = 0
  elec : 2 ≤ S.card → ¬ IsF S → Small S (d - e / 2) → y = rule S x ∧ k = 0
  shr : ShC d e S → ∀ c r, Sec S c r → y = af c x (lam S c) ∧ k = 0

/-- The parameters: `4d < 1` and `0 < 2e < d`. -/
structure Par (d e : ℝ) : Prop where
  he : 0 < e
  hed : 2 * e < d
  hd : 4 * d < 1

theorem NP.not_small {d e : ℝ} (hP : Par d e) {S : Finset P} {p q : P} (h : NP d e S p q) :
    ¬ Small S (d - e / 2) := by
  intro hs
  have h1 := hs p h.1 q h.2.1
  obtain ⟨a, b, c⟩ := hP
  rcases h.2.2.2.1 with h2 | h2 <;> have := h2.1 <;> linarith

/-- The rule is defined on every configuration. -/
theorem R_exists {d e : ℝ} (hP : Par d e) (S : Finset P) (x : P) (hx : x ∈ S) :
    ∃ y k, R d e S x y k := by
  classical
  obtain ⟨he, hed, hd⟩ := id hP
  have hne : S.Nonempty := ⟨x, hx⟩
  by_cases h1 : S.card ≤ 1
  · have hf : ∀ {a c}, ¬ Fm S a c := fun h => by have := h.two_le; omega
    exact ⟨x, 0, fun _ => rfl, fun _ _ h => absurd h hf, fun _ _ h => absurd h hf,
      fun _ _ h => absurd h hf, fun _ _ h => absurd h hf, fun _ _ h => absurd h hf,
      fun _ _ h => by have := h.2.2.1; omega, fun h => by omega, fun h => by have := h.1; omega⟩
  by_cases hsh : ShC d e S
  · obtain ⟨c, r, hc⟩ := exists_sec S hne
    refine ⟨af c x (lam S c), 0, fun h => absurd h h1, fun a c h _ h' => ?_, fun a c h _ _ h' => ?_,
      fun a c h _ h' => ?_, fun a c h _ h' => ?_, fun a c h _ h' => ?_,
      fun p q h => absurd h (hsh.2.1 p q), fun _ _ h => absurd h hsh.2.2.1, fun _ c' r' h' => ?_⟩
    · have := hsh.2.2.2 a c h; linarith
    · have := hsh.2.2.2 a c h; linarith
    · have := hsh.2.2.2 a c h; have := h'.2; linarith
    · have := hsh.2.2.2 a c h; linarith
    · have := hsh.2.2.2 a c h; linarith
    · rw [(hc.unique h' hne).1]; exact ⟨rfl, rfl⟩
  by_cases hnp : ∃ p q, NP d e S p q
  · obtain ⟨p, q, hpq, hlt⟩ : ∃ p q, NP d e S p q ∧ dist x p < dist x q := by
      obtain ⟨p, q, hpq⟩ := hnp
      rcases lt_or_gt_of_ne (hpq.2.2.2.2.2 x hx) with h | h
      · exact ⟨p, q, hpq, h⟩
      · exact ⟨q, p, hpq.symm, h⟩
    have hf : ∀ {a c}, ¬ Fm S a c := hpq.not_fm
    refine ⟨p, 0, fun h => absurd h h1, fun _ _ h => absurd h hf, fun _ _ h => absurd h hf,
      fun _ _ h => absurd h hf, fun _ _ h => absurd h hf, fun _ _ h => absurd h hf,
      fun p' q' h h' => ?_, fun _ _ h => absurd h (hpq.not_small hP), fun h => absurd h hsh⟩
    rcases hpq.unique h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · linarith
  push Not at hnp
  by_cases hF : IsF S
  · obtain ⟨a, c, hac, hxa⟩ : ∃ a c, Fm S a c ∧ (x = a ∨ x = md a c) := by
      obtain ⟨a, c, h⟩ := hF
      rcases h.2.2.2 x hx with h' | h' | h'
      · exact ⟨a, c, h, Or.inl h'⟩
      · exact ⟨c, a, h.symm, Or.inl h'⟩
      · exact ⟨a, c, h, Or.inr h'⟩
    have hml := md_ne_left hac.1
    have hmr := md_ne_right hac.1
    rcases hxa with rfl | rfl
    · -- the unique parse with `x` as an endpoint
      have hu : ∀ a' c', Fm S a' c' → x = a' → c' = c := by
        rintro a' c' h rfl
        rcases hac.unique h with h | h
        · exact h.2
        · exact absurd h.1 hac.1
      have hm' : ∀ a' c', Fm S a' c' → x ≠ md a' c' := by
        intro a' c' h he
        rcases hac.unique h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hml he.symm
        · exact md_ne_right h.1 he.symm
      have mk : ∀ y k, (dist x c < e → md x c ∉ S →
          y = af c x ((2 * d - e / 2) / dist x c) ∧ k = 0) →
          (d - e / 2 ≤ dist x c → dist x c < d → md x c ∉ S → y = c ∧ k = 1) →
          (Bd d e (dist x c) → y = md x c ∧ k = 1) →
          (dist x c < 1 → (dist x c < e → md x c ∈ S) →
            (d - e / 2 ≤ dist x c → dist x c < d → md x c ∈ S) → ¬ Bd d e (dist x c) →
            y = md x c ∧ k = 0) → R d e S x y k := by
        intro y k g1 g2 g3 g4
        refine ⟨fun h => absurd h h1, ?_, ?_, ?_, ?_, fun a' c' h h' => absurd h' (hm' a' c' h),
          fun p q h => absurd h (hnp p q), fun _ h => absurd hF h, fun h => absurd h hsh⟩ <;>
        · rintro a' c' h rfl
          obtain rfl := hu _ _ h rfl
          assumption
      by_cases c1 : dist x c < e ∧ md x c ∉ S
      · exact ⟨_, _, mk _ 0 (fun _ _ => ⟨rfl, rfl⟩) (fun h => by linarith [c1.1])
          (fun h => by have := h.1; linarith [c1.1]) (fun _ h => absurd (h c1.1) c1.2)⟩
      by_cases c2 : d - e / 2 ≤ dist x c ∧ dist x c < d ∧ md x c ∉ S
      · exact ⟨_, _, mk c 1 (fun h => by linarith [c2.1]) (fun _ _ _ => ⟨rfl, rfl⟩)
          (fun h => by have := h.1; linarith [c2.2.1]) (fun _ _ h => absurd (h c2.1 c2.2.1) c2.2.2)⟩
      by_cases c3 : Bd d e (dist x c)
      · exact ⟨_, _, mk (md x c) 1 (fun h h' => absurd ⟨h, h'⟩ c1)
          (fun h h' h'' => absurd ⟨h, h', h''⟩ c2) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h => absurd c3 h)⟩
      · exact ⟨_, _, mk (md x c) 0 (fun h h' => absurd ⟨h, h'⟩ c1)
          (fun h h' h'' => absurd ⟨h, h', h''⟩ c2) (fun h => absurd h c3) (fun _ _ _ _ => ⟨rfl, rfl⟩)⟩
    · have hu : ∀ a' c', Fm S a' c' → md a c ≠ a' := by
        rintro a' c' h rfl
        rcases hac.unique h with h | h
        · exact hml h.1
        · exact hmr h.1
      exact ⟨md a c, 0, fun h => absurd h h1, fun _ _ h h' => absurd h' (hu _ _ h),
        fun _ _ h h' => absurd h' (hu _ _ h), fun _ _ h h' => absurd h' (hu _ _ h),
        fun _ _ h h' => absurd h' (hu _ _ h), fun _ _ _ _ _ _ => ⟨rfl, rfl⟩,
        fun p q h => absurd h (hnp p q), fun _ h => absurd hF h, fun h => absurd h hsh⟩
  · have hf : ∀ {a c}, ¬ Fm S a c := fun h => hF ⟨_, _, h⟩
    exact ⟨rule S x, 0, fun h => absurd h h1, fun _ _ h => absurd h hf, fun _ _ h => absurd h hf,
      fun _ _ h => absurd h hf, fun _ _ h => absurd h hf, fun _ _ h => absurd h hf,
      fun p q h => absurd h (hnp p q), fun _ _ _ => ⟨rfl, rfl⟩, fun h => absurd h hsh⟩

/-! ## Invariance under the frames -/

/-- A frame of unit scale is an isometry that keeps the points of the lines. -/
structure Iso (F : P → P) : Prop where
  d : ∀ x y, dist (F x) (F y) = dist x y
  a : ∀ x y t, af (F x) (F y) t = F (af x y t)
  s : Function.Surjective F

theorem Iso.inj {F : P → P} (h : Iso F) : Function.Injective F := fun x y e => by
  rw [← dist_eq_zero, ← h.d, e, dist_self]

theorem iso_loc (F : Plane.Frame) (hs : F.scale = 1) : Iso F.toLocal where
  d x y := by
    rw [MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal, hs, one_mul]
  a x y t := by
    ext i
    rw [af_apply, FcomSsyncTeraiElectRule.locI, FcomSsyncTeraiElectRule.locI,
      FcomSsyncTeraiElectRule.locI, af_apply, af_apply]; ring
  s y := ⟨F.toGlobal y, F.toLocal_toGlobal y⟩

open Classical in
theorem mem_im {F : P → P} (hF : Iso F) (S : Finset P) (x : P) : F x ∈ S.image F ↔ x ∈ S := hF.inj.mem_finset_image

theorem md_im {F : P → P} (hF : Iso F) (x y : P) : md (F x) (F y) = F (md x y) := hF.a x y _

open Classical in
theorem card_im {F : P → P} (hF : Iso F) (S : Finset P) : (S.image F).card = S.card := Finset.card_image_of_injective _ hF.inj

open Classical in
theorem fm_im {F : P → P} (hF : Iso F) (S : Finset P) (a c : P) : Fm (S.image F) (F a) (F c) ↔ Fm S a c := by
  unfold Fm
  simp only [mem_im hF, Finset.forall_mem_image, md_im hF, hF.inj.eq_iff, ne_eq]

open Classical in
theorem isF_im {F : P → P} (hF : Iso F) (S : Finset P) : IsF (S.image F) ↔ IsF S := by
  constructor
  · rintro ⟨a, c, h⟩
    obtain ⟨a, rfl⟩ := hF.s a
    obtain ⟨c, rfl⟩ := hF.s c
    exact ⟨a, c, (fm_im hF S a c).1 h⟩
  · rintro ⟨a, c, h⟩
    exact ⟨F a, F c, (fm_im hF S a c).2 h⟩

open Classical in
theorem small_im {F : P → P} (hF : Iso F) (S : Finset P) (h : ℝ) : Small (S.image F) h ↔ Small S h := by
  unfold Small
  simp only [Finset.forall_mem_image, hF.d]

open Classical in
theorem np_im {F : P → P} (hF : Iso F) (S : Finset P) (d e : ℝ) (p q : P) : NP d e (S.image F) (F p) (F q) ↔ NP d e S p q := by
  unfold NP
  simp only [mem_im hF, Finset.forall_mem_image, hF.inj.eq_iff, ne_eq, hF.d, card_im hF]

open Classical in
theorem shc_im {F : P → P} (hF : Iso F) (S : Finset P) (d e : ℝ) : ShC d e (S.image F) ↔ ShC d e S := by
  unfold ShC
  rw [card_im hF, small_im hF]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl ?_))
  · constructor
    · intro h p q hpq; exact h _ _ ((np_im hF S d e p q).2 hpq)
    · intro h p q hpq
      obtain ⟨p, rfl⟩ := hF.s p
      obtain ⟨q, rfl⟩ := hF.s q
      exact h _ _ ((np_im hF S d e p q).1 hpq)
  · constructor
    · intro h p q hpq; rw [← hF.d]; exact h _ _ ((fm_im hF S p q).2 hpq)
    · intro h p q hpq
      obtain ⟨p, rfl⟩ := hF.s p
      obtain ⟨q, rfl⟩ := hF.s q
      rw [hF.d]; exact h _ _ ((fm_im hF S p q).1 hpq)

open Classical in
theorem sec_im {F : P → P} (hF : Iso F) (S : Finset P) (c : P) (r : ℝ) (h : Sec S c r) : Sec (S.image F) (F c) r := by
  refine ⟨?_, fun c' r' h' => ?_⟩
  · simp only [Finset.forall_mem_image, hF.d]; exact h.1
  · obtain ⟨c', rfl⟩ := hF.s c'
    simp only [Finset.forall_mem_image, hF.d] at h'
    exact h.2 c' r' h'

theorem ct_im {F : P → P} (hF : Iso F) (c : P) (t : ℝ) (b : Bool) (u : P) : ct (F c) t b (F u) = F (ct c t b u) := by
  unfold ct; split_ifs
  · exact hF.a _ _ _
  · rfl

open Classical in
theorem lam_im {F : P → P} (hF : Iso F) (S : Finset P) (c : P) : lam (S.image F) (F c) = lam S c := by
  unfold lam
  congr 1
  funext t
  unfold Gen
  simp only [Finset.forall_mem_image, ct_im hF, md_im hF, hF.inj.eq_iff, ne_eq]

open Classical in
/-- **The rule does not depend on the frame.** -/
theorem R_im {F : P → P} (hF : Iso F) (S : Finset P) {d e : ℝ} (hr : ∀ x ∈ S, rule (S.image F) (F x) = F (rule S x)) {x y : P}
    (hx : x ∈ S) {k : Fin 2} (h : R d e (S.image F) (F x) (F y) k) : R d e S x y k where
  one h1 := hF.inj (h.one (by rwa [card_im hF]))
  tiny a c h1 h2 h3 h4 := by
    have := h.tiny (F a) (F c) ((fm_im hF S a c).2 h1) (by rw [h2]) (by rwa [hF.d])
      (by rwa [md_im hF, mem_im hF])
    rw [hF.d, hF.a] at this
    exact ⟨hF.inj this.1, this.2⟩
  oth a c h1 h2 h3 h4 h5 := by
    have := h.oth (F a) (F c) ((fm_im hF S a c).2 h1) (by rw [h2]) (by rwa [hF.d]) (by rwa [hF.d])
      (by rwa [md_im hF, mem_im hF])
    exact ⟨hF.inj this.1, this.2⟩
  band a c h1 h2 h3 := by
    have := h.band (F a) (F c) ((fm_im hF S a c).2 h1) (by rw [h2]) (by rwa [hF.d])
    rw [md_im hF] at this
    exact ⟨hF.inj this.1, this.2⟩
  half a c h1 h2 h3 h4 h5 h6 := by
    have := h.half (F a) (F c) ((fm_im hF S a c).2 h1) (by rw [h2]) (by rwa [hF.d])
      (by rwa [md_im hF, mem_im hF, hF.d]) (by rwa [md_im hF, mem_im hF, hF.d]) (by rwa [hF.d])
    rw [md_im hF] at this
    exact ⟨hF.inj this.1, this.2⟩
  mids a c h1 h2 h3 h4 := by
    have := h.mids (F a) (F c) ((fm_im hF S a c).2 h1) (by rw [h2, md_im hF]) (by rwa [hF.d])
      (by rwa [hF.d])
    exact ⟨hF.inj this.1, this.2⟩
  near p q h1 h2 := by
    have := h.near (F p) (F q) ((np_im hF S d e p q).2 h1) (by rwa [hF.d, hF.d])
    exact ⟨hF.inj this.1, this.2⟩
  elec h1 h2 h3 := by
    have := h.elec (by rwa [card_im hF]) (by rwa [isF_im hF]) (by rwa [small_im hF])
    rw [hr x hx] at this
    exact ⟨hF.inj this.1, this.2⟩
  shr h1 c r h2 := by
    have := h.shr ((shc_im hF S d e).2 h1) (F c) r (sec_im hF S c r h2)
    rw [lam_im hF, hF.a] at this
    exact ⟨hF.inj this.1, this.2⟩

/-! ## Runs: one stage -/

open Classical in
/-- The set of the locations. -/
noncomputable def im {k : ℕ} (p : Fin k → P) : Finset P := Finset.univ.image p

theorem mem_img {k : ℕ} {p : Fin k → P} {x : P} : x ∈ im p ↔ ∃ i, p i = x := by simp [im]

theorem self_mem {k : ℕ} (p : Fin k → P) (i : Fin k) : p i ∈ im p := mem_img.2 ⟨i, rfl⟩

/-- **A stage of a fair run**: if every change of the set of locations leaves the class or lowers
its index, and some location is always left and never entered, the run leaves the class. -/
theorem stage {k : ℕ} {pos : ℕ → Fin k → P} {act : ℕ → Set (Fin k)}
    (hfair : ∀ i t, ∃ t' ≥ t, i ∈ act t') (hid : ∀ t i, i ∉ act t → pos (t + 1) i = pos t i)
    (Pd : ℕ → Finset P → Prop) (Q : Finset P → Prop)
    (hland : ∀ t n, Pd n (im (pos t)) → im (pos (t + 1)) = im (pos t) ∨ Q (im (pos (t + 1))) ∨
      ∃ m < n, Pd m (im (pos (t + 1))))
    (hprog : ∀ n S, Pd n S → ∃ x ∈ S, ∀ t, im (pos t) = S → ∀ i ∈ act t, pos (t + 1) i ≠ x) :
    ∀ n t, Pd n (im (pos t)) → ∃ t', Q (im (pos t')) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t h
    by_cases hc : ∀ j, im (pos (t + j)) = im (pos t)
    · exfalso
      obtain ⟨x, hx, hx'⟩ := hprog n _ h
      have hdown : ∀ j i, pos (t + j) i = x → ∀ j' < j, i ∉ act (t + j') := by
        intro j
        induction j with
        | zero => intro i _ j' h; omega
        | succ j ihj =>
          intro i hi j' hj'
          have hna : i ∉ act (t + j) := fun ha => hx' (t + j) (hc j) i ha hi
          have he := hid _ _ hna
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h1 | rfl
          · exact ihj i (he.symm.trans hi) j' h1
          · exact hna
      choose τ hτ hτa using fun i => hfair i t
      have hxM : x ∈ im (pos (t + (Finset.univ.sup τ + 1))) := by rw [hc]; exact hx
      obtain ⟨i, hi⟩ := mem_img.1 hxM
      have h2 := Finset.le_sup (f := τ) (Finset.mem_univ i)
      have h3 := hτ i
      have h1 := hdown _ i hi (τ i - t) (by omega)
      rw [show t + (τ i - t) = τ i by omega] at h1
      exact h1 (hτa i)
    · push Not at hc
      obtain ⟨j, hj, hmin⟩ : ∃ j, im (pos (t + j)) ≠ im (pos t) ∧
          ∀ l < j, im (pos (t + l)) = im (pos t) :=
        ⟨Nat.find hc, Nat.find_spec hc, fun l hl => not_not.1 (Nat.find_min hc hl)⟩
      rcases j with _ | j
      · exact absurd rfl hj
      have hS := hmin j (by omega)
      rcases hland (t + j) n (by rw [hS]; exact h) with h1 | h1 | ⟨m, hm, h1⟩
      · exact absurd (h1.trans hS) hj
      · exact ⟨_, h1⟩
      · exact ih m hm _ h1

/-- One round of the robots of colour A. -/
def Rd (d e : ℝ) {k : ℕ} (p p' : Fin k → P) (A : Set (Fin k)) : Prop :=
  ∀ i, (i ∈ A → ∃ y κ τ, R d e (im p) (p i) y κ ∧ p' i = Plane.stopPoint (p i) y τ 1) ∧
    (i ∉ A → p' i = p i)

theorem stop_eq {x y : P} (τ : ℝ) (h : dist x y ≤ 1) : Plane.stopPoint x y τ 1 = y :=
  Plane.stopPoint_eq_target_of_dist_le one_pos h

/-! ## The classes after the contraction, and their rounds -/

/-- Goal of the oblivious phase: one location, or the trigger pair. -/
def Gl (d e : ℝ) (S : Finset P) : Prop :=
  S.card ≤ 1 ∨ ∃ a c, Fm S a c ∧ Bd d e (dist a c) ∧ md a c ∉ S

/-- A pair closer than `e`. -/
def Tn (e : ℝ) (S : Finset P) : Prop := ∃ a c, Fm S a c ∧ dist a c < e ∧ md a c ∉ S

/-- The condition under which the endpoints of a form go to the midpoint with colour A. -/
def HC (d e : ℝ) (S : Finset P) (a c : P) : Prop :=
  dist a c < 1 ∧ (dist a c < e → md a c ∈ S) ∧
    (d - e / 2 ≤ dist a c → dist a c < d → md a c ∈ S) ∧ ¬ Bd d e (dist a c)

/-- The halving forms, with their index. -/
def GF (d e : ℝ) (n : ℕ) (S : Finset P) : Prop :=
  ∃ a c, Fm S a c ∧ HC d e S a c ∧ ∃ j : ℕ, dist a c < 2 ^ j * e ∧
    ((md a c ∈ S ∧ n = 2 * j) ∨ (md a c ∉ S ∧ n = 2 * j + 1))

/-- The forms of twice the trigger length. -/
def G2 (d e : ℝ) (n : ℕ) (S : Finset P) : Prop :=
  ∃ a c, Fm S a c ∧ Bd d e (dist a c / 2) ∧ ((md a c ∈ S ∧ n = 0) ∨ (md a c ∉ S ∧ n = 1))

theorem HC.symm {d e : ℝ} {S : Finset P} {a c : P} (h : HC d e S a c) : HC d e S c a := by
  unfold HC; rw [dist_comm c a, md_comm c a]; exact h

theorem fm_pair {S : Finset P} {u v : P} (h : u ≠ v) (hu : u ∈ S) (hv : v ∈ S)
    (hS : ∀ x ∈ S, x = u ∨ x = v) : Fm S u v ∧ md u v ∉ S := by
  refine ⟨⟨h, hu, hv, fun x hx => ?_⟩, fun hm => ?_⟩
  · have := hS x hx; tauto
  · rcases hS _ hm with h' | h'
    · exact md_ne_left h h'
    · exact md_ne_right h h'

theorem fm_move {d e : ℝ} {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)} (hR : Rd d e p p' A)
    {a c : P} (h : Fm (im p) a c) (hc : HC d e (im p) a c) (i : Fin k) (hi : i ∈ A) :
    p' i = md a c := by
  obtain ⟨y, κ, τ, hy, he⟩ := (hR i).1 hi
  rw [he]
  have h1 := hc.1
  have h0 := dist_nonneg (x := a) (y := c)
  rcases h.2.2.2 _ (self_mem p i) with hp | hp | hp
  · rw [(hy.half a c h hp hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).1, hp]
    exact stop_eq τ (by rw [dist_comm, dist_md_left]; linarith)
  · have hs := hc.symm
    rw [(hy.half c a h.symm hp hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).1, hp, md_comm]
    exact stop_eq τ (by rw [dist_comm, dist_md_right]; linarith)
  · rw [(hy.mids a c h hp hc.1 hc.2.2.2).1, hp]
    exact stop_eq τ (by rw [dist_self]; norm_num)

theorem fm_land {k : ℕ} {p p' : Fin k → P} {a c : P} (h : Fm (im p) a c)
    (hm : ∀ i, p' i = p i ∨ p' i = md a c) : im p' = im p ∨ (im p').card ≤ 1 ∨
      (Fm (im p') a c ∧ md a c ∈ im p' ∧ md a c ∉ im p) ∨
      ∃ u, (u = a ∨ u = c) ∧ md a c ∈ im p' ∧ u ∈ im p' ∧ ∀ x ∈ im p', x = md a c ∨ x = u := by
  have hsub : ∀ x ∈ im p', x = a ∨ x = c ∨ x = md a c := by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_img.1 hx
    rcases hm i with h1 | h1
    · rw [h1]; exact h.2.2.2 _ (self_mem p i)
    · exact Or.inr (Or.inr h1)
  by_cases m1 : md a c ∈ im p'
  · by_cases a1 : a ∈ im p' <;> by_cases c1 : c ∈ im p'
    · by_cases m2 : md a c ∈ im p
      · left
        ext x
        constructor
        · intro hx
          rcases hsub x hx with rfl | rfl | rfl
          exacts [h.2.1, h.2.2.1, m2]
        · intro hx
          rcases h.2.2.2 x hx with rfl | rfl | rfl
          exacts [a1, c1, m1]
      · exact Or.inr (Or.inr (Or.inl ⟨⟨h.1, a1, c1, hsub⟩, m1, m2⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨a, Or.inl rfl, m1, a1, fun x hx => ?_⟩))
      rcases hsub x hx with h' | rfl | h'
      · exact Or.inr h'
      · exact absurd hx c1
      · exact Or.inl h'
    · refine Or.inr (Or.inr (Or.inr ⟨c, Or.inr rfl, m1, c1, fun x hx => ?_⟩))
      rcases hsub x hx with rfl | h' | h'
      · exact absurd hx a1
      · exact Or.inr h'
      · exact Or.inl h'
    · right; left
      refine Finset.card_le_one.2 fun x hx y hy => ?_
      have : ∀ x ∈ im p', x = md a c := fun x hx => by
        rcases hsub x hx with rfl | rfl | h'
        · exact absurd hx a1
        · exact absurd hx c1
        · exact h'
      rw [this x hx, this y hy]
  · left
    have : p' = p := funext fun i => (hm i).resolve_right fun h1 => m1 (h1 ▸ self_mem p' i)
    rw [this]

theorem gf_land {d e : ℝ} {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) {n : ℕ} (h : GF d e n (im p)) : im p' = im p ∨
      (Gl d e (im p') ∨ Tn e (im p')) ∨ ∃ m < n, GF d e m (im p') := by
  obtain ⟨a, c, hf, hc, j, hj, hn⟩ := h
  have hm : ∀ i, p' i = p i ∨ p' i = md a c := fun i => by
    by_cases hi : i ∈ A
    · exact Or.inr (fm_move hR hf hc i hi)
    · exact Or.inl ((hR i).2 hi)
  rcases fm_land hf hm with h | h | ⟨h1, h2, h3⟩ | ⟨u, hu, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
  · refine Or.inr (Or.inr ⟨2 * j, ?_, a, c, h1, ⟨hc.1, fun _ => h2, fun _ _ => h2, hc.2.2.2⟩, j, hj,
      Or.inl ⟨h2, rfl⟩⟩)
    rcases hn with hn | hn
    · exact absurd hn.1 h3
    · omega
  · have hd : dist (md a c) u = dist a c / 2 := by
      rcases hu with rfl | rfl
      · exact dist_md_left _ _
      · exact dist_md_right _ _
    have hne : md a c ≠ u := by
      rcases hu with rfl | rfl
      · exact md_ne_left hf.1
      · exact md_ne_right hf.1
    obtain ⟨g1, g2⟩ := fm_pair hne h1 h2 h3
    right
    by_cases c1 : dist a c / 2 < e
    · exact Or.inl (Or.inr ⟨_, _, g1, by rwa [hd], g2⟩)
    by_cases c2 : Bd d e (dist a c / 2)
    · exact Or.inl (Or.inl (Or.inr ⟨_, _, g1, by rwa [hd], g2⟩))
    right
    rcases j with _ | j
    · have := dist_pos.2 hf.1
      rw [pow_zero, one_mul] at hj; linarith
    refine ⟨2 * j + 1, by omega, _, _, g1, ⟨?_, ?_, ?_, ?_⟩, j, ?_, Or.inr ⟨g2, rfl⟩⟩
    · rw [hd]; linarith [hc.1, dist_pos.2 hf.1]
    · rw [hd]; exact fun h => absurd h c1
    · rw [hd]; exact fun h h' => absurd ⟨by linarith, by linarith⟩ hc.2.2.2
    · rwa [hd]
    · rw [hd]; rw [pow_succ] at hj; linarith

theorem G2.hc {d e : ℝ} (hP : Par d e) {S : Finset P} {a c : P} (h : Bd d e (dist a c / 2)) :
    HC d e S a c := by
  obtain ⟨h1, h2, h3⟩ := hP
  obtain ⟨h4, h5⟩ := h
  refine ⟨by linarith, fun h => ?_, fun _ h => ?_, fun h => ?_⟩
  · linarith
  · linarith
  · have := h.2; linarith

theorem g2_land {d e : ℝ} (hP : Par d e) {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) {n : ℕ} (h : G2 d e n (im p)) : im p' = im p ∨
      Gl d e (im p') ∨ ∃ m < n, G2 d e m (im p') := by
  obtain ⟨a, c, hf, hb, hn⟩ := h
  have hm : ∀ i, p' i = p i ∨ p' i = md a c := fun i => by
    by_cases hi : i ∈ A
    · exact Or.inr (fm_move hR hf (G2.hc hP hb) i hi)
    · exact Or.inl ((hR i).2 hi)
  rcases fm_land hf hm with h | h | ⟨h1, h2, h3⟩ | ⟨u, hu, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (Or.inl h))
  · refine Or.inr (Or.inr ⟨0, ?_, a, c, h1, hb, Or.inl ⟨h2, rfl⟩⟩)
    rcases hn with hn | hn
    · exact absurd hn.1 h3
    · omega
  · have hd : dist (md a c) u = dist a c / 2 := by
      rcases hu with rfl | rfl
      · exact dist_md_left _ _
      · exact dist_md_right _ _
    have hne : md a c ≠ u := by
      rcases hu with rfl | rfl
      · exact md_ne_left hf.1
      · exact md_ne_right hf.1
    obtain ⟨g1, g2⟩ := fm_pair hne h1 h2 h3
    exact Or.inr (Or.inl (Or.inr ⟨_, _, g1, by rwa [hd], g2⟩))

/-! ### The tiny pairs -/

theorem np_mk {d e : ℝ} {S : Finset P} {p q x₀ : P} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
    (hx : x₀ ∈ S) (hxp : x₀ ≠ p) (hxq : x₀ ≠ q)
    (hb : Bd d e (dist p q) ∨ Bd d e (dist p q / 2))
    (h1 : ∀ x ∈ S, x = p ∨ x = q ∨ (dist x p < dist p q ∧ dist x q < dist p q ∧
      dist x p ≠ dist x q ∧ ∀ y ∈ S, y ≠ p → y ≠ q → dist x y < dist p q)) : NP d e S p q := by
  have h0 := dist_pos.2 hne
  refine ⟨hp, hq, ?_, hb, fun x hx y hy => ?_, fun x hx => ?_⟩
  · exact Finset.two_lt_card.2 ⟨p, hp, q, hq, x₀, hx, hne, hxp.symm, hxq.symm⟩
  · by_cases xp : x = p <;> by_cases xq : x = q <;> by_cases yp : y = p <;> by_cases yq : y = q
    all_goals first
      | exact Or.inl ⟨xp, yq⟩
      | exact Or.inr (Or.inl ⟨xq, yp⟩)
      | (right; right; rw [xp, yp, dist_self]; exact h0)
      | (right; right; rw [xq, yq, dist_self]; exact h0)
      | (right; right; rw [xp, dist_comm]; exact (((h1 y hy).resolve_left yp).resolve_left yq).1)
      | (right; right; rw [xq, dist_comm]; exact (((h1 y hy).resolve_left yp).resolve_left yq).2.1)
      | (right; right; rw [yp]; exact (((h1 x hx).resolve_left xp).resolve_left xq).1)
      | (right; right; rw [yq]; exact (((h1 x hx).resolve_left xp).resolve_left xq).2.1)
      | exact Or.inr (Or.inr
          ((((h1 x hx).resolve_left xp).resolve_left xq).2.2.2 y hy yp yq))
  · rcases h1 x hx with rfl | rfl | h
    · rw [dist_self]; exact h0.ne
    · rw [dist_self, dist_comm]; exact h0.ne'
    · exact h.2.2.1

/-- One side of a tiny pair has started to move. -/
theorem tn_one {d e : ℝ} (hP : Par d e) {S : Finset P} {a c a' : P} (hac : a ≠ c)
    (hL : dist a c < e) (h1 : dist a' c = 2 * d - e / 2) (h2 : dist a a' = 2 * d - e / 2 - dist a c)
    (ha' : a' ∈ S) (hc : c ∈ S) (hS : ∀ x ∈ S, x = a ∨ x = a' ∨ x = c) :
    Gl d e S ∨ ∃ p q, NP d e S p q := by
  obtain ⟨g1, g2, g3⟩ := hP
  have h0 := dist_pos.2 hac
  have hne : a' ≠ c := by rw [← dist_pos, h1]; linarith
  have hb : Bd d e (dist a' c) := by rw [h1]; constructor <;> linarith
  by_cases ha : a ∈ S
  · right
    have haa : a ≠ a' := by rw [← dist_pos, h2]; linarith
    refine ⟨a', c, np_mk ha' hc hne ha haa hac (Or.inl hb) fun x hx => ?_⟩
    rcases hS x hx with rfl | h | h
    · refine Or.inr (Or.inr ⟨by linarith, by linarith, fun h => by linarith, fun y hy y1 y2 => ?_⟩)
      rcases hS y hy with rfl | h | h
      · rw [dist_self]; linarith
      · exact absurd h y1
      · exact absurd h y2
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · left; right
    obtain ⟨k1, k2⟩ := fm_pair hne ha' hc (fun x hx => by
      rcases hS x hx with rfl | h | h
      · exact absurd hx ha
      · exact Or.inl h
      · exact Or.inr h)
    exact ⟨a', c, k1, hb, k2⟩

theorem tn_move {d e : ℝ} (hP : Par d e) {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) {a c : P} (h : Fm (im p) a c) (hL : dist a c < e) (hm : md a c ∉ im p)
    (i : Fin k) (hi : i ∈ A) (hp : p i = a) : p' i = af c a ((2 * d - e / 2) / dist a c) := by
  obtain ⟨g1, g2, g3⟩ := hP
  obtain ⟨y, κ, τ, hy, he⟩ := (hR i).1 hi
  have h0 := dist_pos.2 h.1
  rw [he, (hy.tiny a c h hp hL hm).1, hp]
  refine stop_eq τ ?_
  have ht : 1 ≤ (2 * d - e / 2) / dist a c := by rw [le_div_iff₀ h0]; linarith
  rw [dist_comm, dist_af_right, abs_of_nonneg (by linarith), dist_comm c a, sub_mul,
    div_mul_cancel₀ _ h0.ne']
  linarith

theorem tn_land {d e : ℝ} (hP : Par d e) {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) (h : Tn e (im p)) : im p' = im p ∨
      Gl d e (im p') ∨ (∃ x y, NP d e (im p') x y) ∨ ∃ n, G2 d e n (im p') := by
  obtain ⟨a, c, hf, hL, hm⟩ := h
  have hL' : dist c a < e := by rwa [dist_comm]
  have hm' : md c a ∉ im p := by rwa [md_comm]
  have ma := tn_move hP hR hf hL hm
  have mc := tn_move hP hR hf.symm hL' hm'
  have hP' := hP
  obtain ⟨g1, g2, g3⟩ := hP'
  have h0 := dist_pos.2 hf.1
  rw [dist_comm c a] at mc
  set D := 2 * d - e / 2 with hD
  set t := D / dist a c with ht
  have htL : t * dist a c = D := div_mul_cancel₀ _ h0.ne'
  have ht1 : 1 < t := by rw [ht, lt_div_iff₀ h0]; linarith
  set a' := af c a t with ha'
  set c' := af a c t with hc'
  have e1 : dist a' c = D := by rw [ha', dist_af_left, abs_of_pos (by linarith), dist_comm c a, htL]
  have e2 : dist a a' = D - dist a c := by
    rw [ha', dist_comm, dist_af_right, abs_of_pos (by linarith), dist_comm c a, sub_mul, htL, one_mul]
  have e3 : dist c' a = D := by rw [hc', dist_af_left, abs_of_pos (by linarith), htL]
  have e4 : dist c c' = D - dist a c := by
    rw [hc', dist_comm, dist_af_right, abs_of_pos (by linarith), sub_mul, htL, one_mul]
  have e5 : dist a' c' = 2 * D - dist a c := by
    rw [ha', hc', af_swap c a, dist_af_af, show (1 - t - t) = -(2 * t - 1) by ring, abs_neg,
      abs_of_pos (by linarith), sub_mul, mul_assoc, htL, one_mul]
  have hall : ∀ i, (p i = a ∧ (p' i = a ∨ p' i = a')) ∨ (p i = c ∧ (p' i = c ∨ p' i = c')) := by
    intro i
    have : p i = a ∨ p i = c := by
      rcases hf.2.2.2 _ (self_mem p i) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ self_mem p i) hm
    by_cases hi : i ∈ A
    · rcases this with h | h
      · exact Or.inl ⟨h, Or.inr (ma i hi h)⟩
      · exact Or.inr ⟨h, Or.inr (mc i hi h)⟩
    · rw [(hR i).2 hi]
      rcases this with h | h
      · exact Or.inl ⟨h, Or.inl h⟩
      · exact Or.inr ⟨h, Or.inl h⟩
  have hsub : ∀ x ∈ im p', x = a ∨ x = a' ∨ x = c ∨ x = c' := by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_img.1 hx
    have := hall i; tauto
  have hA : a ∈ im p' ∨ a' ∈ im p' := by
    obtain ⟨i, hi⟩ := mem_img.1 hf.2.1
    rcases hall i with h | h
    · rcases h.2 with h | h
      · exact Or.inl (h ▸ self_mem p' i)
      · exact Or.inr (h ▸ self_mem p' i)
    · exact absurd (hi.symm.trans h.1) hf.1
  have hC : c ∈ im p' ∨ c' ∈ im p' := by
    obtain ⟨i, hi⟩ := mem_img.1 hf.2.2.1
    rcases hall i with h | h
    · exact absurd (h.1.symm.trans hi) hf.1
    · rcases h.2 with h | h
      · exact Or.inl (h ▸ self_mem p' i)
      · exact Or.inr (h ▸ self_mem p' i)
  by_cases ha1 : a' ∈ im p' <;> by_cases hc1 : c' ∈ im p'
  · right; right
    have hne : a' ≠ c' := by rw [← dist_pos, e5]; linarith
    have hb : Bd d e (dist a' c' / 2) := by rw [e5]; constructor <;> linarith
    have naa : a ≠ a' := by rw [← dist_pos, e2]; linarith
    have ncc : c ≠ c' := by rw [← dist_pos, e4]; linarith
    have nac : a ≠ c' := by rw [← dist_pos, dist_comm, e3]; linarith
    have nca : c ≠ a' := by rw [← dist_pos, dist_comm, e1]; linarith
    have e1' : dist c a' = D := by rw [dist_comm, e1]
    have e3' : dist a c' = D := by rw [dist_comm, e3]
    have hca : dist c a = dist a c := dist_comm _ _
    by_cases hi : ∃ x₀ ∈ im p', x₀ ≠ a' ∧ x₀ ≠ c'
    · left
      obtain ⟨x₀, hx₀, n1, n2⟩ := hi
      refine ⟨a', c', np_mk ha1 hc1 hne hx₀ n1 n2 (Or.inr hb) fun x hx => ?_⟩
      rw [e5]
      rcases hsub x hx with rfl | h | rfl | h
      · refine Or.inr (Or.inr ⟨by linarith, by linarith, fun h => by linarith, fun y hy y1 y2 => ?_⟩)
        rcases hsub y hy with rfl | h | rfl | h
        · rw [dist_self]; linarith
        · exact absurd h y1
        · linarith
        · exact absurd h y2
      · exact Or.inl h
      · refine Or.inr (Or.inr ⟨by linarith, by linarith, fun h => by linarith, fun y hy y1 y2 => ?_⟩)
        rcases hsub y hy with rfl | h | rfl | h
        · linarith
        · exact absurd h y1
        · rw [dist_self]; linarith
        · exact absurd h y2
      · exact Or.inr (Or.inl h)
    · right
      push Not at hi
      obtain ⟨k1, k2⟩ := fm_pair hne ha1 hc1 (fun x hx => by
        by_cases h : x = a'
        · exact Or.inl h
        · exact Or.inr (hi x hx h))
      exact ⟨1, a', c', k1, hb, Or.inr ⟨k2, rfl⟩⟩
  · have := tn_one hP hf.1 hL e1 e2 ha1 (hC.resolve_right hc1) (fun x hx => by
      rcases hsub x hx with h | h | h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd hx hc1)
    rcases this with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · have := tn_one hP hf.1.symm hL' e3 (by rw [dist_comm c a]; exact e4) hc1 (hA.resolve_right ha1)
      (fun x hx => by
        rcases hsub x hx with h | rfl | h | h
        · exact Or.inr (Or.inr h)
        · exact absurd hx ha1
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
    rcases this with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · left
    have : p' = p := funext fun i => by
      rcases hall i with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
      · rw [h, h']
      · exact absurd (h' ▸ self_mem p' i) ha1
      · rw [h, h']
      · exact absurd (h' ▸ self_mem p' i) hc1
    rw [this]

/-! ### The sets with one diametral pair -/

theorem np_move {d e : ℝ} (hP : Par d e) {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) {a c : P} (h : NP d e (im p) a c) (i : Fin k) (hi : i ∈ A) :
    (dist (p i) a < dist (p i) c → p' i = a) ∧ (dist (p i) c < dist (p i) a → p' i = c) := by
  obtain ⟨g1, g2, g3⟩ := hP
  obtain ⟨y, κ, τ, hy, he⟩ := (hR i).1 hi
  have hl : dist a c ≤ 1 := by
    rcases h.2.2.2.1 with h | h <;> have := h.2 <;> linarith
  have hle : ∀ x ∈ im p, ∀ y ∈ im p, dist x y ≤ dist a c := fun x hx y hy => by
    rcases h.2.2.2.2.1 x hx y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · exact le_rfl
    · rw [dist_comm]
    · exact h.le
  constructor
  · intro hlt
    rw [he, (hy.near a c h hlt).1]
    exact stop_eq τ ((hle _ (self_mem p i) _ h.1).trans hl)
  · intro hlt
    rw [he, (hy.near c a h.symm hlt).1]
    exact stop_eq τ ((hle _ (self_mem p i) _ h.2.1).trans hl)

theorem np_land {d e : ℝ} (hP : Par d e) {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) {a c : P} (h : NP d e (im p) a c) : im p' = im p ∨
      (Gl d e (im p') ∨ ∃ n, G2 d e n (im p')) ∨
      (NP d e (im p') a c ∧ (im p').card < (im p).card) := by
  have hmv := np_move hP hR h
  have hac : a ≠ c := by
    rintro rfl
    exact h.2.2.2.2.2 _ h.1 rfl
  have h0 := dist_pos.2 hac
  have hs : ∀ i, p' i = p i ∨ p' i = a ∨ p' i = c := fun i => by
    by_cases hi : i ∈ A
    · rcases lt_or_gt_of_ne (h.2.2.2.2.2 _ (self_mem p i)) with h1 | h1
      · exact Or.inr (Or.inl ((hmv i hi).1 h1))
      · exact Or.inr (Or.inr ((hmv i hi).2 h1))
    · exact Or.inl ((hR i).2 hi)
  have hsub : im p' ⊆ im p := fun x hx => by
    obtain ⟨i, rfl⟩ := mem_img.1 hx
    rcases hs i with h1 | h1 | h1 <;> rw [h1]
    exacts [self_mem p i, h.1, h.2.1]
  have ha : a ∈ im p' := by
    obtain ⟨i, hi⟩ := mem_img.1 h.1
    refine mem_img.2 ⟨i, ?_⟩
    by_cases hA : i ∈ A
    · exact (hmv i hA).1 (by rw [hi, dist_self]; exact h0)
    · rw [(hR i).2 hA, hi]
  have hc : c ∈ im p' := by
    obtain ⟨i, hi⟩ := mem_img.1 h.2.1
    refine mem_img.2 ⟨i, ?_⟩
    by_cases hA : i ∈ A
    · exact (hmv i hA).2 (by rw [hi, dist_self, dist_comm]; exact h0)
    · rw [(hR i).2 hA, hi]
  by_cases he : im p' = im p
  · exact Or.inl he
  right
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, he⟩)
  by_cases h3 : 3 ≤ (im p').card
  · right
    exact ⟨⟨ha, hc, h3, h.2.2.2.1, fun x hx y hy => h.2.2.2.2.1 x (hsub hx) y (hsub hy),
      fun x hx => h.2.2.2.2.2 x (hsub hx)⟩, hlt⟩
  · left
    obtain ⟨k1, k2⟩ := fm_pair hac ha hc (fun x hx => by
      by_contra hcon
      push Not at hcon
      exact h3 (Finset.two_lt_card.2 ⟨a, ha, c, hc, x, hx, hac, hcon.1.symm, hcon.2.symm⟩))
    rcases h.2.2.2.1 with hb | hb
    · exact Or.inl (Or.inr ⟨a, c, k1, hb, k2⟩)
    · exact Or.inr ⟨1, a, c, k1, hb, Or.inr ⟨k2, rfl⟩⟩

/-! ### The election -/

theorem cen_ball {S : Finset P} (hS : S.Nonempty) {z : P} {h : ℝ} (hz : ∀ y ∈ S, dist y z < h) :
    dist (FcomSsyncTeraiElectRule.cen S) z < h := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have h1 : ∑ y ∈ S, ((S.card : ℝ)⁻¹) • y ∈ Metric.ball z h :=
    (convex_ball z h).sum_mem (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn])
      (fun y hy => Metric.mem_ball.2 (hz y hy))
  have h2 : FcomSsyncTeraiElectRule.cen S = ∑ y ∈ S, ((S.card : ℝ)⁻¹) • y := by
    ext i
    rw [FcomSsyncTeraiElectRule.cen_apply]
    simp [div_eq_inv_mul, Finset.mul_sum]
  rw [h2]; exact Metric.mem_ball.1 h1

theorem rule_mem {S : Finset P} {x : P} (hx : x ∈ S) :
    rule S x ∈ S ∨ rule S x = FcomSsyncTeraiElectRule.cen S := by
  unfold rule FcomSsyncTeraiElectRule.rule
  split_ifs with h1 h2
  · exact Or.inr rfl
  · exact Or.inl (Finset.mem_of_mem_filter _ (FcomSsyncTeraiElectRule.target_mem h2 ⟨x, hx⟩))
  · exact Or.inl hx

theorem gf_of_small {d e : ℝ} (hP : Par d e) {S : Finset P} (hs : Small S (d - e / 2))
    (hF : IsF S) : Tn e S ∨ ∃ n, GF d e n S := by
  obtain ⟨g1, g2, g3⟩ := hP
  obtain ⟨a, c, hf⟩ := hF
  have hL := hs a hf.2.1 c hf.2.2.1
  by_cases h1 : dist a c < e ∧ md a c ∉ S
  · exact Or.inl ⟨a, c, hf, h1⟩
  right
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (dist a c / e) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ g1] at hj
  have hc : HC d e S a c := ⟨by linarith, fun h => by_contra fun h' => h1 ⟨h, h'⟩,
    fun h => by linarith, fun h => by have := h.1; linarith⟩
  by_cases hm : md a c ∈ S
  · exact ⟨_, a, c, hf, hc, j, hj, Or.inl ⟨hm, rfl⟩⟩
  · exact ⟨_, a, c, hf, hc, j, hj, Or.inr ⟨hm, rfl⟩⟩

/-- The election class. -/
def El (d e : ℝ) (n : ℕ) (S : Finset P) : Prop :=
  2 ≤ S.card ∧ ¬ IsF S ∧ Small S (d - e / 2) ∧ n = FcomSsyncTeraiElectRule.pot S

theorem el_move {d e : ℝ} (hP : Par d e) {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) {n : ℕ} (h : El d e n (im p)) (i : Fin k) (hi : i ∈ A) :
    p' i = rule (im p) (p i) := by
  obtain ⟨g1, g2, g3⟩ := hP
  obtain ⟨y, κ, τ, hy, he⟩ := (hR i).1 hi
  rw [he, (hy.elec h.1 h.2.1 h.2.2.1).1]
  refine stop_eq τ ?_
  have hi' := self_mem p i
  rcases rule_mem hi' with h1 | h1
  · linarith [h.2.2.1 _ hi' _ h1]
  · rw [h1, dist_comm]
    linarith [cen_ball ⟨_, hi'⟩ (fun y hy => h.2.2.1 y hy _ hi')]

theorem el_land {d e : ℝ} (hP : Par d e) {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) {n : ℕ} (h : El d e n (im p)) : im p' = im p ∨
      (Gl d e (im p') ∨ Tn e (im p') ∨ ∃ n, GF d e n (im p')) ∨ ∃ m < n, El d e m (im p') := by
  classical
  have hmv := el_move hP hR h
  have hF : ¬ Form (im p) := fun hF => h.2.1 (form_isF h.1 hF)
  have hsm : Small (im p') (d - e / 2) := by
    have hne : (im p).Nonempty := Finset.card_pos.1 (by have := h.1; omega)
    have h1 : ∀ x ∈ im p', x ∈ im p ∨ x = FcomSsyncTeraiElectRule.cen (im p) := by
      intro x hx
      obtain ⟨i, rfl⟩ := mem_img.1 hx
      by_cases hi : i ∈ A
      · rw [hmv i hi]; exact rule_mem (self_mem p i)
      · rw [(hR i).2 hi]; exact Or.inl (self_mem p i)
    have h2 : ∀ x ∈ im p', ∀ y ∈ im p, dist y x < d - e / 2 := by
      intro x hx y hy
      rcases h1 x hx with h' | rfl
      · exact h.2.2.1 y hy x h'
      · rw [dist_comm]; exact cen_ball hne (fun z hz => h.2.2.1 z hz y hy)
    intro x hx y hy
    rcases h1 x hx with h' | rfl
    · exact h2 y hy x h'
    · exact cen_ball hne (h2 y hy)
  by_cases he : im p' = im p
  · exact Or.inl he
  right
  by_cases hc : (im p').card ≤ 1
  · exact Or.inl (Or.inl (Or.inl hc))
  by_cases hF' : IsF (im p')
  · exact Or.inl (Or.inr (gf_of_small hP hsm hF'))
  right
  refine ⟨_, ?_, by omega, hF', hsm, rfl⟩
  rw [h.2.2.2]
  set A' := (Finset.univ.filter (fun i => i ∉ A)).image p with hA
  set B' := (Finset.univ.filter (fun i => i ∈ A)).image p with hB
  have hAB : A' ∪ B' = im p := by
    ext y
    simp only [hA, hB, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_img]
    constructor
    · rintro (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) <;> exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases h : i ∈ A
      · exact Or.inr ⟨i, h, rfl⟩
      · exact Or.inl ⟨i, h, rfl⟩
  have hS' : im p' = A' ∪ B'.image (rule (im p)) := by
    ext y
    simp only [hA, hB, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_img]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i ∈ A
      · exact Or.inr ⟨p i, ⟨i, h, rfl⟩, (hmv i h).symm⟩
      · exact Or.inl ⟨i, h, ((hR i).2 h).symm⟩
    · rintro (⟨i, h, rfl⟩ | ⟨_, ⟨i, h, rfl⟩, rfl⟩)
      · exact ⟨i, (hR i).2 h⟩
      · exact ⟨i, hmv i h⟩
  rw [hS'] at he ⊢
  exact FcomSsyncTeraiElectRule.pot_dec _ A' B' hF hAB he

/-! ## The contraction -/

theorem lt_one_of {d e : ℝ} (hP : Par d e) : 0 < d := by
  obtain ⟨g1, g2, g3⟩ := hP; linarith

/-- Every robot goes a part of its way to the centre. -/
theorem sh_move {d e : ℝ} {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) (h : ShC d e (im p)) {c : P} {r : ℝ} (hs : Sec (im p) c r) (i : Fin k) :
    ∃ μ, p' i = af c (p i) μ ∧ 1 / 2 ≤ μ ∧ μ ≤ 1 ∧ (i ∉ A → μ = 1) ∧
      (i ∈ A → μ = lam (im p) c ∨ 1 ≤ (1 - μ) * dist (p i) c) := by
  obtain ⟨l1, l2, -⟩ := lam_gen (im p) c
  by_cases hi : i ∈ A
  · obtain ⟨y, κ, τ, hy, he⟩ := (hR i).1 hi
    rw [(hy.shr h c r hs).1] at he
    rcases Plane.stopPoint_reaches_or_far (p i) (af c (p i) (lam (im p) c)) τ 1 with h1 | h1
    · exact ⟨_, he.trans h1, l1, by linarith, fun h => absurd hi h, fun _ => Or.inl rfl⟩
    · rw [← he] at h1
      obtain ⟨a, b, ha, hb, hab, hseg⟩ :=
        Plane.stopPoint_mem_segment (p i) (af c (p i) (lam (im p) c)) τ 1
      rw [← he] at hseg
      have hy' : p' i = af c (p i) (a + b * lam (im p) c) := by
        rw [← hseg]
        obtain rfl : a = 1 - b := by linarith
        unfold af; module
      have m1 : a + b * lam (im p) c ≤ 1 := by nlinarith
      refine ⟨_, hy', by nlinarith, m1, fun h => absurd hi h, fun _ => Or.inr ?_⟩
      rwa [hy', dist_comm, dist_af_right, abs_sub_comm, abs_of_nonneg (by linarith),
        dist_comm] at h1
  · exact ⟨1, by rw [(hR i).2 hi, af_one], by norm_num, le_rfl, fun _ => rfl, fun h => absurd h hi⟩

theorem mid3 {a c U V W : P} (hUV : U ≠ V) (hUW : U ≠ W) (hVW : V ≠ W)
    (hU : U = a ∨ U = c ∨ U = md a c) (hV : V = a ∨ V = c ∨ V = md a c)
    (hW : W = a ∨ W = c ∨ W = md a c) : W = md U V ∨ V = md U W ∨ U = md V W := by
  rcases hU with rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl <;>
    rcases hW with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hUV
    | exact absurd rfl hUW
    | exact absurd rfl hVW
    | exact Or.inl rfl
    | exact Or.inl (md_comm _ _)
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inl (md_comm _ _))
    | exact Or.inr (Or.inr rfl)
    | exact Or.inr (Or.inr (md_comm _ _))

/-- A contraction round makes no form shorter than `2d`. -/
theorem sh_land {d e : ℝ} (hP : Par d e) {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) (h : ShC d e (im p)) {a c : P} (hf : Fm (im p') a c) :
    2 * d ≤ dist a c := by
  classical
  by_contra hL
  push Not at hL
  obtain ⟨g1, g2, g3⟩ := hP
  have hne : (im p).Nonempty := Finset.card_pos.1 (by have := h.1; omega)
  obtain ⟨z, r, hs⟩ := exists_sec _ hne
  have hmv := sh_move hR h hs
  have hr : r ≤ 2 * (dist a c / 2) := by
    refine hs.half (z := md a c) hne fun x hx => ?_
    obtain ⟨i, rfl⟩ := mem_img.1 hx
    obtain ⟨μ, h1, h2, h3, -⟩ := hmv i
    refine ⟨μ, h2, h3, ?_⟩
    rw [← h1]
    rcases hf.2.2.2 _ (self_mem p' i) with h | h | h <;> rw [h]
    · rw [dist_comm, dist_md_left]
    · rw [dist_comm, dist_md_right]
    · rw [dist_self]; have := dist_nonneg (x := a) (y := c); linarith
  have hnF : ¬ IsF (im p) := by
    rintro ⟨u, v, huv⟩
    have h1 := h.2.2.2 u v huv
    have h2 := dist_triangle_right u v z
    have h3 := hs.1 u huv.2.1
    have h4 := hs.1 v huv.2.2.1
    linarith
  have h3 : 3 ≤ (im p).card := by
    by_contra h3
    exact hnF (form_isF h.1 (Or.inl (by omega)))
  obtain ⟨l1, l2, hgen⟩ := lam_gen (im p) z
  set t := lam (im p) z with ht
  have hg : ∀ x ∈ im p, ∃ y, y ∈ im p' ∧ ∃ b, y = ct z t b x := by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_img.1 hx
    refine ⟨p' i, self_mem p' i, ?_⟩
    obtain ⟨μ, h1, h2, h3, h4, h5⟩ := hmv i
    by_cases hi : i ∈ A
    · refine ⟨true, ?_⟩
      rcases h5 hi with h6 | h6
      · rw [h1, h6]; simp [ct]
      · have := hs.1 _ hx
        have h0 := dist_nonneg (x := p i) (y := z)
        nlinarith
    · refine ⟨false, ?_⟩
      rw [(hR i).2 hi]; simp [ct]
  choose! g hg1 hg2 using hg
  have hinj : ∀ x ∈ im p, ∀ y ∈ im p, x ≠ y → g x ≠ g y := by
    intro x hx y hy hxy he
    obtain ⟨b, hb⟩ := hg2 x hx
    obtain ⟨b', hb'⟩ := hg2 y hy
    refine hgen x hx x hx y hy (by rw [md_self]; exact hxy.symm) b b b' ?_
    rw [md_self, ← hb, ← hb', he]
  have hc3 : (im p').card ≤ 3 :=
    (Finset.card_le_card (t := {a, c, md a c}) fun x hx => by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hf.2.2.2 x hx).trans
      Finset.card_le_three
  have hle : (im p).card ≤ (im p').card :=
    Finset.card_le_card_of_injOn g (fun x hx => hg1 x hx) (fun x hx y hy hxy => by
      by_contra hne; exact hinj x hx y hy hne hxy)
  obtain ⟨u, v, w, huv, huw, hvw, hS⟩ := Finset.card_eq_three.1 (by omega : (im p).card = 3)
  have hu : u ∈ im p := by rw [hS]; simp
  have hv : v ∈ im p := by rw [hS]; simp
  have hw : w ∈ im p := by rw [hS]; simp
  have hm : ∀ x ∈ im p, x = u ∨ x = v ∨ x = w := fun x hx => by
    rw [hS] at hx; simpa using hx
  obtain ⟨b1, e1⟩ := hg2 u hu
  obtain ⟨b2, e2⟩ := hg2 v hv
  obtain ⟨b3, e3⟩ := hg2 w hw
  rcases mid3 (hinj u hu v hv huv) (hinj u hu w hw huw) (hinj v hv w hw hvw)
    (hf.2.2.2 _ (hg1 u hu)) (hf.2.2.2 _ (hg1 v hv)) (hf.2.2.2 _ (hg1 w hw)) with h6 | h6 | h6
  · refine hgen u hu v hv w hw (fun he => hnF ⟨u, v, huv, hu, hv, fun x hx => ?_⟩) b1 b2 b3
      (by rw [← e1, ← e2, ← e3, h6])
    rw [← he]; exact hm x hx
  · refine hgen u hu w hw v hv (fun he => hnF ⟨u, w, huw, hu, hw, fun x hx => ?_⟩) b1 b3 b2
      (by rw [← e1, ← e2, ← e3, h6])
    rw [← he]; have := hm x hx; tauto
  · refine hgen v hv w hw u hu (fun he => hnF ⟨v, w, hvw, hv, hw, fun x hx => ?_⟩) b2 b3 b1
      (by rw [← e1, ← e2, ← e3, h6])
    rw [← he]; have := hm x hx; tauto

/-- **The contraction ends.** The radii decrease to a limit; once a radius is close to the limit
the centres no longer drift, so every activated robot stays strictly inside the circle. -/
theorem sh_end {d e : ℝ} (hP : Par d e) {k : ℕ} {pos : ℕ → Fin k → P} {act : ℕ → Set (Fin k)}
    (hfair : ∀ i t, ∃ t' ≥ t, i ∈ act t') (hR : ∀ t, Rd d e (pos t) (pos (t + 1)) (act t))
    (h : ∀ t, ShC d e (im (pos t))) : False := by
  obtain ⟨g1, g2, g3⟩ := id hP
  have hne : ∀ t, (im (pos t)).Nonempty := fun t =>
    Finset.card_pos.1 (by have := (h t).1; omega)
  choose c r hs using fun t => exists_sec _ (hne t)
  choose μ hμ h12 h1 hna hact using fun t => sh_move (hR t) (h t) (hs t)
  set ρ := (d - e / 2) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hlow : ∀ t, ρ ≤ r t := by
    intro t
    have := (h t).2.2.1
    unfold Small at this
    push Not at this
    obtain ⟨x, hx, y, hy, hxy⟩ := this
    have h2 := dist_triangle_right x y (c t)
    have h3 := (hs t).1 x hx
    have h4 := (hs t).1 y hy
    rw [hρ]; linarith
  have hanti : Antitone r := antitone_nat_of_succ_le fun t => by
    refine (hs (t + 1)).2 (c t) (r t) fun x hx => ?_
    obtain ⟨i, rfl⟩ := mem_img.1 hx
    rw [hμ t i, dist_af_left, abs_of_nonneg (by linarith [h12 t i]), dist_comm (c t)]
    have h2 := (hs t).1 _ (self_mem (pos t) i)
    have h3 := dist_nonneg (x := pos t i) (y := c t)
    have h4 := h1 t i
    nlinarith
  have hbdd : BddBelow (Set.range r) := ⟨ρ, by rintro _ ⟨t, rfl⟩; exact hlow t⟩
  set L := ⨅ t, r t with hLdef
  have hL : ∀ t, L ≤ r t := fun t => ciInf_le hbdd t
  have hLρ : ρ ≤ L := le_ciInf hlow
  set η := ρ / 16 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set ζ := η ^ 2 / (2 * L + 1) with hζ
  have hζ0 : 0 < ζ := by rw [hζ]; exact div_pos (by positivity) (by linarith)
  have hζe : ζ * (2 * L + 1) = η ^ 2 := div_mul_cancel₀ _ (by linarith)
  have hη1 : η < 1 := by rw [hη, hρ]; linarith
  have hζη : ζ ≤ η := by nlinarith
  obtain ⟨T, hT⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right L hζ0)
  have hcen : ∀ t ≥ T, (∀ x ∈ im (pos t), dist x (c T) ≤ r T) → dist (c t) (c T) ≤ η := by
    intro t _ hin
    have h2 := (hs t).shift (hne t) hin
    have h3 := hL t
    have h4 := hL T
    by_contra hcon
    push Not at hcon
    have h5 : η ^ 2 < dist (c t) (c T) ^ 2 := by nlinarith
    have h6 : L ^ 2 ≤ r t ^ 2 := by nlinarith
    have h7 : r T ^ 2 ≤ (L + ζ) ^ 2 := by nlinarith
    have h8 : ζ * ζ ≤ ζ * 1 := mul_le_mul_of_nonneg_left (by linarith) hζ0.le
    nlinarith
  have hrT := hL T
  have hstep : ∀ t i z, dist (pos (t + 1) i) z ≤
      (1 - μ t i) * dist (c t) z + μ t i * dist (pos t i) z := by
    intro t i z
    rw [hμ t i]
    exact dist_af_le _ _ _ (by linarith [h12 t i]) (h1 t i)
  have hin : ∀ t ≥ T, ∀ x ∈ im (pos t), dist x (c T) ≤ r T := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact (hs T).1
    | succ t ht ih =>
      intro x hx
      obtain ⟨i, rfl⟩ := mem_img.1 hx
      have h2 := hstep t i (c T)
      have h3 := hcen t ht ih
      have h4 := ih _ (self_mem (pos t) i)
      have h5 := h12 t i
      have h6 := h1 t i
      have h7 : (1 - μ t i) * dist (c t) (c T) ≤ (1 - μ t i) * r T :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h8 : μ t i * dist (pos t i) (c T) ≤ μ t i * r T :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      linarith
  have hkeep : ∀ i, ∀ t ≥ T, ∀ j, dist (pos t i) (c T) ≤ r T - ρ / 8 →
      dist (pos (t + j) i) (c T) ≤ r T - ρ / 8 := by
    intro i t ht j h0
    induction j with
    | zero => exact h0
    | succ j ih =>
      have h2 := hstep (t + j) i (c T)
      have h3 := hcen (t + j) (by omega) (hin _ (by omega))
      have h5 := h12 (t + j) i
      have h6 := h1 (t + j) i
      have h7 : (1 - μ (t + j) i) * dist (c (t + j)) (c T) ≤ (1 - μ (t + j) i) * (r T - ρ / 8) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h8 : μ (t + j) i * dist (pos (t + j) i) (c T) ≤ μ (t + j) i * (r T - ρ / 8) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have h9 : dist (pos (t + j + 1) i) (c T) ≤ r T - ρ / 8 := by linarith
      exact h9
  have hdeep : ∀ i, ∀ t ≥ T, i ∈ act t → dist (pos (t + 1) i) (c T) ≤ r T - ρ / 8 := by
    intro i t ht hi
    have h2 := dist_triangle (pos (t + 1) i) (c t) (c T)
    have h3 := hcen t ht (hin t ht)
    have h4 : dist (pos (t + 1) i) (c t) = μ t i * dist (pos t i) (c t) := by
      rw [hμ t i, dist_af_left, abs_of_nonneg (by linarith [h12 t i]), dist_comm (c t)]
    have h5 := (hs t).1 _ (self_mem (pos t) i)
    have h6 := hanti ht
    have h0 := dist_nonneg (x := pos t i) (y := c t)
    rcases hact t i hi with h7 | h7
    · obtain ⟨l1, l2, -⟩ := lam_gen (im (pos t)) (c t)
      rw [← h7] at l1 l2
      have h8 : μ t i * dist (pos t i) (c t) ≤ 3 / 4 * r T := by nlinarith
      linarith
    · have : ρ < 1 := by rw [hρ]; linarith
      linarith
  choose τ hτ hτa using fun i => hfair i T
  set M := Finset.univ.sup τ + 1 with hM
  have hall : ∀ x ∈ im (pos M), dist x (c T) ≤ r T - ρ / 8 := by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_img.1 hx
    have h2 := Finset.le_sup (f := τ) (Finset.mem_univ i)
    have h3 := hkeep i (τ i + 1) (by have := hτ i; omega) (M - (τ i + 1))
      (hdeep i (τ i) (hτ i) (hτa i))
    rwa [show τ i + 1 + (M - (τ i + 1)) = M by omega] at h3
  have h2 := (hs M).2 _ _ hall
  have h3 := hL M
  linarith

/-! ## The oblivious phase -/

/-- Not an excluded configuration. -/
def Safe (d e : ℝ) (S : Finset P) : Prop :=
  (∀ a c, Fm S a c → d - e / 2 ≤ dist a c → dist a c < d → md a c ∈ S) ∧
    ∀ a c, Fm S a c → Bd d e (dist a c) → md a c ∉ S

/-- The configurations of the oblivious phase. -/
def Reg (d e : ℝ) (S : Finset P) : Prop :=
  Gl d e S ∨ ShC d e S ∨ (∃ n, El d e n S) ∨ (∃ n, GF d e n S) ∨ Tn e S ∨ ∃ a c, NP d e S a c

theorem gf_mk {d e : ℝ} (hP : Par d e) {S : Finset P} {a c : P} (hf : Fm S a c)
    (hc : HC d e S a c) : ∃ n, GF d e n S := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (dist a c / e) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hP.he] at hj
  by_cases hm : md a c ∈ S
  · exact ⟨_, a, c, hf, hc, j, hj, Or.inl ⟨hm, rfl⟩⟩
  · exact ⟨_, a, c, hf, hc, j, hj, Or.inr ⟨hm, rfl⟩⟩

theorem reg_of_safe {d e : ℝ} (hP : Par d e) {S : Finset P} (h : Safe d e S) : Reg d e S := by
  obtain ⟨g1, g2, g3⟩ := id hP
  by_cases h1 : S.card ≤ 1
  · exact Or.inl (Or.inl h1)
  by_cases h2 : ∃ a c, NP d e S a c
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
  have h2' : ∀ p q, ¬ NP d e S p q := fun p q h => h2 ⟨p, q, h⟩
  by_cases hF : IsF S
  · obtain ⟨a, c, hf⟩ := hF
    by_cases h3 : 1 ≤ dist a c
    · refine Or.inr (Or.inl ⟨by omega, h2', fun hs => ?_, fun a' c' hf' => ?_⟩)
      · have := hs a hf.2.1 c hf.2.2.1; linarith
      · rcases hf.unique hf' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h3
        · rwa [dist_comm]
    push Not at h3
    by_cases h4 : Bd d e (dist a c)
    · exact Or.inl (Or.inr ⟨a, c, hf, h4, h.2 a c hf h4⟩)
    by_cases h5 : dist a c < e ∧ md a c ∉ S
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, c, hf, h5⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (gf_mk hP hf
        ⟨h3, fun h => by_contra fun h' => h5 ⟨h, h'⟩, h.1 a c hf, h4⟩))))
  · by_cases h3 : Small S (d - e / 2)
    · exact Or.inr (Or.inr (Or.inl ⟨_, by omega, hF, h3, rfl⟩))
    · exact Or.inr (Or.inl ⟨by omega, h2', h3, fun a c hf => absurd ⟨a, c, hf⟩ hF⟩)

theorem reg_g2 {d e : ℝ} (hP : Par d e) {n : ℕ} {S : Finset P} (h : G2 d e n S) : Reg d e S := by
  obtain ⟨a, c, hf, hb, -⟩ := h
  exact Or.inr (Or.inr (Or.inr (Or.inl (gf_mk hP hf (G2.hc hP hb)))))

theorem reg_step {d e : ℝ} (hP : Par d e) {k : ℕ} {p p' : Fin k → P} {A : Set (Fin k)}
    (hR : Rd d e p p' A) (h : Reg d e (im p)) (hn : ¬ Gl d e (im p)) : Reg d e (im p') := by
  obtain ⟨g1, g2, g3⟩ := id hP
  have h' := h
  rcases h' with h1 | h1 | ⟨n, h1⟩ | ⟨n, h1⟩ | h1 | ⟨a, c, h1⟩
  · exact absurd h1 hn
  · refine reg_of_safe hP ⟨fun a c hf _ h3 => ?_, fun a c hf h3 => ?_⟩
    · have := sh_land hP hR h1 hf; linarith
    · have := sh_land hP hR h1 hf; have := h3.2; linarith
  · rcases el_land hP hR h1 with h2 | (h2 | h2 | h2) | ⟨m, -, h2⟩
    · rw [h2]; exact h
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
    · exact Or.inr (Or.inr (Or.inl ⟨m, h2⟩))
  · rcases gf_land hR h1 with h2 | (h2 | h2) | ⟨m, -, h2⟩
    · rw [h2]; exact h
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, h2⟩)))
  · rcases tn_land hP hR h1 with h2 | h2 | h2 | ⟨m, h2⟩
    · rw [h2]; exact h
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
    · exact reg_g2 hP h2
  · rcases np_land hP hR h1 with h2 | (h2 | ⟨m, h2⟩) | ⟨h2, -⟩
    · rw [h2]; exact h
    · exact Or.inl h2
    · exact reg_g2 hP h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, c, h2⟩))))

/-- In the oblivious phase the colour stays A. -/
theorem reg_col {d e : ℝ} {S : Finset P} (h : Reg d e S) (hn : ¬ Gl d e S) {x y : P} {κ : Fin 2}
    (hx : x ∈ S) (hy : R d e S x y κ) : κ = 0 := by
  rcases h with h1 | h1 | ⟨n, h1⟩ | ⟨n, a, c, hf, hc, -⟩ | ⟨a, c, hf, hL, hm⟩ | ⟨a, c, h1⟩
  · exact absurd h1 hn
  · obtain ⟨c, r, hs⟩ := exists_sec S ⟨x, hx⟩
    exact (hy.shr h1 c r hs).2
  · exact (hy.elec h1.1 h1.2.1 h1.2.2.1).2
  · rcases hf.2.2.2 x hx with hp | hp | hp
    · exact (hy.half a c hf hp hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).2
    · have hs := hc.symm
      exact (hy.half c a hf.symm hp hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).2
    · exact (hy.mids a c hf hp hc.1 hc.2.2.2).2
  · rcases hf.2.2.2 x hx with hp | hp | hp
    · exact (hy.tiny a c hf hp hL hm).2
    · exact (hy.tiny c a hf.symm hp (by rwa [dist_comm]) (by rwa [md_comm])).2
    · exact absurd (hp ▸ hx) hm
  · rcases lt_or_gt_of_ne (h1.2.2.2.2.2 x hx) with h2 | h2
    · exact (hy.near a c h1 h2).2
    · exact (hy.near c a h1.symm h2).2

/-- **A run of the program**, all moves in global coordinates: a robot of colour A (`0`) follows
`R`, a robot of colour B (`1`) stays. -/
def Run (d e : ℝ) {k : ℕ} (pos : ℕ → Fin k → P) (col : ℕ → Fin k → Fin 2)
    (act : ℕ → Set (Fin k)) : Prop :=
  ∀ t i, (i ∈ act t →
      (col t i = 0 → ∃ y τ, R d e (im (pos t)) (pos t i) y (col (t + 1) i) ∧
        pos (t + 1) i = Plane.stopPoint (pos t i) y τ 1) ∧
      (col t i = 1 → pos (t + 1) i = pos t i ∧ col (t + 1) i = 1)) ∧
    (i ∉ act t → pos (t + 1) i = pos t i ∧ col (t + 1) i = col t i)

/-- **The oblivious phase reaches its goal**, with all colours still A. -/
theorem reach {d e : ℝ} (hP : Par d e) {k : ℕ} {pos : ℕ → Fin k → P} {col : ℕ → Fin k → Fin 2}
    {act : ℕ → Set (Fin k)} (hfair : ∀ i t, ∃ t' ≥ t, i ∈ act t') (hrun : Run d e pos col act)
    (h0 : ∀ i, col 0 i = 0) (hsafe : Safe d e (im (pos 0))) :
    ∃ t, Gl d e (im (pos t)) ∧ ∀ i, col t i = 0 := by
  by_contra hcon
  have hrd : ∀ t, (∀ i, col t i = 0) → Rd d e (pos t) (pos (t + 1)) (act t) := fun t hc i =>
    ⟨fun hi => by
      obtain ⟨y, τ, h1, h2⟩ := ((hrun t i).1 hi).1 (hc i)
      exact ⟨y, _, τ, h1, h2⟩, fun hi => ((hrun t i).2 hi).1⟩
  have hinv : ∀ t, Reg d e (im (pos t)) ∧ ∀ i, col t i = 0 := by
    intro t
    induction t with
    | zero => exact ⟨reg_of_safe hP hsafe, h0⟩
    | succ t ih =>
      have hn : ¬ Gl d e (im (pos t)) := fun h => hcon ⟨t, h, ih.2⟩
      refine ⟨reg_step hP (hrd t ih.2) ih.1 hn, fun i => ?_⟩
      by_cases hi : i ∈ act t
      · obtain ⟨y, τ, h1, -⟩ := ((hrun t i).1 hi).1 (ih.2 i)
        exact reg_col ih.1 hn (self_mem _ i) h1
      · rw [((hrun t i).2 hi).2]; exact ih.2 i
  have hng : ∀ t, ¬ Gl d e (im (pos t)) := fun t h => hcon ⟨t, h, (hinv t).2⟩
  have hR := fun t => hrd t (hinv t).2
  have hid : ∀ t i, i ∉ act t → pos (t + 1) i = pos t i := fun t i hi => (hR t i).2 hi
  obtain ⟨g1, g2, g3⟩ := id hP
  have G2f : ∀ n t, ¬ G2 d e n (im (pos t)) := by
    intro n t h
    obtain ⟨t', h'⟩ := stage hfair hid (G2 d e) (Gl d e) (fun t n h => g2_land hP (hR t) h)
      (by
        rintro n S ⟨a, c, hf, hb, -⟩
        refine ⟨a, hf.2.1, fun t ht i hi => ?_⟩
        subst ht
        rw [fm_move (hR t) hf (G2.hc hP hb) i hi]
        exact md_ne_left hf.1) n t h
    exact hng t' h'
  have NPf : ∀ t, ¬ ∃ a c, NP d e (im (pos t)) a c := by
    intro t h
    obtain ⟨t', h'⟩ := stage hfair hid (fun n S => (∃ a c, NP d e S a c) ∧ n = S.card)
      (fun S => Gl d e S ∨ ∃ n, G2 d e n S)
      (by
        rintro t n ⟨⟨a, c, h⟩, rfl⟩
        rcases np_land hP (hR t) h with h1 | h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨_, h2, ⟨a, c, h1⟩, rfl⟩))
      (by
        rintro n S ⟨⟨a, c, h⟩, -⟩
        obtain ⟨x, hx, xa, xc⟩ : ∃ x ∈ S, x ≠ a ∧ x ≠ c := by
          classical
          by_contra hno
          push Not at hno
          have : S.card ≤ 2 := (Finset.card_le_card (t := {a, c}) fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases h : x = a
            · exact Or.inl h
            · exact Or.inr (hno x hx h)).trans Finset.card_le_two
          have := h.2.2.1
          omega
        refine ⟨x, hx, fun t ht i hi => ?_⟩
        subst ht
        rcases lt_or_gt_of_ne (h.2.2.2.2.2 _ (self_mem (pos t) i)) with h1 | h1
        · rw [(np_move hP (hR t) h i hi).1 h1]; exact xa.symm
        · rw [(np_move hP (hR t) h i hi).2 h1]; exact xc.symm) _ t ⟨h, rfl⟩
    rcases h' with h' | ⟨n, h'⟩
    · exact hng t' h'
    · exact G2f n t' h'
  have Tnf : ∀ t, ¬ Tn e (im (pos t)) := by
    intro t h
    obtain ⟨t', h'⟩ := stage hfair hid (fun _ S => Tn e S)
      (fun S => Gl d e S ∨ (∃ a c, NP d e S a c) ∨ ∃ n, G2 d e n S)
      (fun t n h => by
        rcases tn_land hP (hR t) h with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1))
      (by
        rintro n S ⟨a, c, hf, hL, hm⟩
        refine ⟨a, hf.2.1, fun t ht i hi => ?_⟩
        subst ht
        have h0 := dist_pos.2 hf.1
        have hD : 0 < 2 * d - e / 2 := by linarith
        rcases hf.2.2.2 _ (self_mem (pos t) i) with hp | hp | hp
        · rw [tn_move hP (hR t) hf hL hm i hi hp]
          intro he
          have h1 := dist_af_left c a ((2 * d - e / 2) / dist a c)
          rw [he, abs_of_pos (div_pos hD h0), dist_comm c a, div_mul_cancel₀ _ h0.ne'] at h1
          linarith
        · have h0' : 0 < dist c a := by rwa [dist_comm]
          rw [tn_move hP (hR t) hf.symm (by rwa [dist_comm]) (by rwa [md_comm]) i hi hp]
          intro he
          have h1 := dist_af_left a c ((2 * d - e / 2) / dist c a)
          rw [he, dist_self, abs_of_pos (div_pos hD h0'), dist_comm a c,
            div_mul_cancel₀ _ h0'.ne'] at h1
          linarith
        · exact absurd (hp ▸ self_mem (pos t) i) hm) 0 t h
    rcases h' with h' | h' | ⟨n, h'⟩
    · exact hng t' h'
    · exact NPf t' h'
    · exact G2f n t' h'
  have GFf : ∀ n t, ¬ GF d e n (im (pos t)) := by
    intro n t h
    obtain ⟨t', h'⟩ := stage hfair hid (GF d e) (fun S => Gl d e S ∨ Tn e S)
      (fun t n h => gf_land (hR t) h)
      (by
        rintro n S ⟨a, c, hf, hc, -⟩
        refine ⟨a, hf.2.1, fun t ht i hi => ?_⟩
        subst ht
        rw [fm_move (hR t) hf hc i hi]
        exact md_ne_left hf.1) n t h
    rcases h' with h' | h'
    · exact hng t' h'
    · exact Tnf t' h'
  have Elf : ∀ n t, ¬ El d e n (im (pos t)) := by
    intro n t h
    obtain ⟨t', h'⟩ := stage hfair hid (El d e)
      (fun S => Gl d e S ∨ Tn e S ∨ ∃ n, GF d e n S)
      (fun t n h => el_land hP (hR t) h)
      (by
        intro n S h
        obtain ⟨x, hx, h1, h2⟩ := FcomSsyncTeraiElectRule.progress S
          (fun hF => h.2.1 (form_isF h.1 hF))
        refine ⟨x, hx, fun t ht i hi => ?_⟩
        subst ht
        rw [el_move hP (hR t) h i hi]
        intro he
        have h3 := h2 _ (self_mem (pos t) i) he
        rw [h3] at he
        exact h1 he) n t h
    rcases h' with h' | h' | ⟨n, h'⟩
    · exact hng t' h'
    · exact Tnf t' h'
    · exact GFf n t' h'
  refine sh_end hP hfair hR fun t => ?_
  rcases (hinv t).1 with h1 | h1 | ⟨n, h1⟩ | ⟨n, h1⟩ | h1 | h1
  · exact absurd h1 (hng t)
  · exact h1
  · exact absurd h1 (Elf n t)
  · exact absurd h1 (GFf n t)
  · exact absurd h1 (Tnf t)
  · exact absurd h1 (NPf t)

/-! ## The coloured phase -/

theorem two_col (κ : Fin 2) : κ = 0 ∨ κ = 1 := by revert κ; decide

/-- From the trigger pair the robots gather at its midpoint; one location is kept. -/
theorem finish {d e : ℝ} (hP : Par d e) {k : ℕ} {pos : ℕ → Fin k → P} {col : ℕ → Fin k → Fin 2}
    {act : ℕ → Set (Fin k)} (hfair : ∀ i t, ∃ t' ≥ t, i ∈ act t') (hrun : Run d e pos col act)
    {t₀ : ℕ} (hg : Gl d e (im (pos t₀))) (h0 : ∀ i, col t₀ i = 0) :
    ∃ T q, ∀ t ≥ T, ∀ i, pos t i = q := by
  obtain ⟨g1, g2, g3⟩ := id hP
  rcases hg with hg | ⟨a, c, hf, hb, hm⟩
  · have hk : ∀ t ≥ t₀, pos t = pos t₀ := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t _ ih =>
        rw [← ih]
        funext i
        by_cases hi : i ∈ act t
        · rcases two_col (col t i) with hc | hc
          · obtain ⟨y, τ, h1, h2⟩ := ((hrun t i).1 hi).1 hc
            rw [h2, h1.one (by rw [ih]; exact hg)]
            exact stop_eq τ (by rw [dist_self]; norm_num)
          · exact (((hrun t i).1 hi).2 hc).1
        · exact ((hrun t i).2 hi).1
    rcases isEmpty_or_nonempty (Fin k) with he | ⟨⟨i₀⟩⟩
    · exact ⟨0, 0, fun t _ i => (he.false i).elim⟩
    · refine ⟨t₀, pos t₀ i₀, fun t ht i => ?_⟩
      rw [hk t ht]
      exact Finset.card_le_one.1 hg _ (self_mem _ i) _ (self_mem _ i₀)
  · have hL0 := dist_pos.2 hf.1
    obtain ⟨b1, b2⟩ := hb
    have hst : ∀ i, pos t₀ i = a ∨ pos t₀ i = c := fun i => by
      rcases hf.2.2.2 _ (self_mem (pos t₀) i) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ self_mem (pos t₀) i) hm
    -- one active robot of colour A
    have key : ∀ t, (∀ i, (col t i = 0 ∧ pos t i = pos t₀ i) ∨ (col t i = 1 ∧ pos t i = md a c)) →
        ∀ i ∈ act t, col t i = 0 → ∀ u v, Fm (im (pos t₀)) u v → md u v = md a c →
        dist u v = dist a c → pos t i = u → col (t + 1) i = 1 ∧ pos (t + 1) i = md a c := by
      intro t hJ i hi hc u v huv hmd hd hu
      obtain ⟨y, τ, h1, h2⟩ := ((hrun t i).1 hi).1 hc
      have hsub : ∀ x ∈ im (pos t), x = u ∨ x = v ∨ x = md u v := by
        intro x hx
        obtain ⟨j, rfl⟩ := mem_img.1 hx
        rcases hJ j with h | h
        · rw [h.2]; exact huv.2.2.2 _ (self_mem _ j)
        · rw [h.2, hmd]; exact Or.inr (Or.inr rfl)
      have hum : u ∈ im (pos t) := hu ▸ self_mem _ i
      by_cases hv : v ∈ im (pos t)
      · obtain ⟨h3, h4⟩ := h1.band u v ⟨huv.1, hum, hv, hsub⟩ hu (by rw [hd]; exact ⟨b1, b2⟩)
        refine ⟨h4, ?_⟩
        rw [h2, h3, hu, ← hmd]
        exact stop_eq τ (by rw [dist_comm, dist_md_left, hd]; linarith)
      · have hmm : md u v ∈ im (pos t) := by
          obtain ⟨j, hj⟩ := mem_img.1 huv.2.2.1
          rcases hJ j with h | h
          · exact absurd (hj ▸ h.2 ▸ self_mem (pos t) j) hv
          · rw [hmd, ← h.2]; exact self_mem _ j
        have hdm : dist u (md u v) = dist a c / 2 := by rw [dist_comm, dist_md_left, hd]
        obtain ⟨k1, k2⟩ := fm_pair (md_ne_left huv.1).symm hum hmm (fun x hx => by
          rcases hsub x hx with h | h | h
          · exact Or.inl h
          · exact absurd (h ▸ hx) hv
          · exact Or.inr h)
        obtain ⟨h3, h4⟩ := h1.oth u (md u v) k1 hu (by rw [hdm]; linarith) (by rw [hdm]; linarith) k2
        refine ⟨h4, ?_⟩
        rw [h2, h3, hu, ← hmd]
        exact stop_eq τ (by rw [hdm]; linarith)
    have hmove : ∀ t, (∀ i, (col t i = 0 ∧ pos t i = pos t₀ i) ∨
        (col t i = 1 ∧ pos t i = md a c)) → ∀ i ∈ act t, col (t + 1) i = 1 ∧ pos (t + 1) i = md a c := by
      intro t hJ i hi
      rcases hJ i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hst i with h | h
        · exact key t hJ i hi h1 a c hf rfl rfl (h2.trans h)
        · exact key t hJ i hi h1 c a hf.symm (md_comm _ _) (dist_comm _ _) (h2.trans h)
      · obtain ⟨h3, h4⟩ := ((hrun t i).1 hi).2 h1
        exact ⟨h4, h3.trans h2⟩
    have hJ : ∀ t ≥ t₀, ∀ i, (col t i = 0 ∧ pos t i = pos t₀ i) ∨
        (col t i = 1 ∧ pos t i = md a c) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun i => Or.inl ⟨h0 i, rfl⟩
      | succ t _ ih =>
        intro i
        by_cases hi : i ∈ act t
        · exact Or.inr (hmove t ih i hi)
        · rw [((hrun t i).2 hi).1, ((hrun t i).2 hi).2]; exact ih i
    have hB : ∀ i t, col t i = 1 → ∀ j, col (t + j) i = 1 := by
      intro i t h j
      induction j with
      | zero => exact h
      | succ j ih =>
        by_cases hi : i ∈ act (t + j)
        · exact (((hrun (t + j) i).1 hi).2 ih).2
        · exact (((hrun (t + j) i).2 hi).2).trans ih
    choose τ hτ hτa using fun i => hfair i t₀
    refine ⟨Finset.univ.sup τ + 1, md a c, fun t ht i => ?_⟩
    have h2 := Finset.le_sup (f := τ) (Finset.mem_univ i)
    have h4 := hτ i
    have h3 := hB i (τ i + 1) (hmove (τ i) (hJ _ (hτ i)) i (hτa i)).1 (t - (τ i + 1))
    rw [show τ i + 1 + (t - (τ i + 1)) = t by omega] at h3
    rcases hJ t (by omega) i with h | h
    · rw [h3] at h; exact absurd h.1 (by decide)
    · exact h.2

/-- **Every fair run from a start that is not excluded gathers.** -/
theorem run_gathers {d e : ℝ} (hP : Par d e) {k : ℕ} {pos : ℕ → Fin k → P}
    {col : ℕ → Fin k → Fin 2} {act : ℕ → Set (Fin k)} (hfair : ∀ i t, ∃ t' ≥ t, i ∈ act t')
    (hrun : Run d e pos col act) (h0 : ∀ i, col 0 i = 0) (hsafe : Safe d e (im (pos 0))) :
    ∃ T q, ∀ t ≥ T, ∀ i, pos t i = q := by
  obtain ⟨t, h1, h2⟩ := reach hP hfair hrun h0 hsafe
  exact finish hP hfair hrun h1 h2

/-! ## The program over the generated model -/

/-- The local rule: a choice of `R` in local coordinates. -/
noncomputable def loc (d e : ℝ) (S : Finset P) (x : P) : P × Fin 2 :=
  Classical.epsilon fun q => R d e S x q.1 q.2

/-- The output on a view: a robot of colour B stays, a robot of colour A follows `loc`. -/
noncomputable def out (d e : ℝ) (v : Plane.LightView .none (Fin 2) 0) :
    (ℕ → Bool) × Fin 2 × P :=
  open Classical in
  if v.ownLight = some 1 then (fun _ => false, 1, v.own)
  else (fun _ => false, (loc d e v.seen v.own).2, (loc d e v.seen v.own).1)

/-- **The program**: two colours, preset colour A. -/
noncomputable def program (d e : ℝ) :
    Assemble.Plane.PlaneUniformProgram Models.axes_fsta_ssync where
  c := 2
  init := fun _ => false
  initLight := (0 : Fin 2)
  compute := fun _ v => out d e v

/-- The program as an algorithm of the model. -/
noncomputable def algU (d e : ℝ) : Models.model_fsta_ssync.Algo :=
  ⟨program d e, Assemble.Plane.Compose.Parts.uniform_admissible Models.parts_fsta_ssync
    Models.axes_fsta_ssync Models.goal_fsta_ssync rfl _⟩

theorem run_eq (d e : ℝ) (k : ℕ) (hk : Assemble.Plane.TeamOk Models.goal_fsta_ssync.team k) :
    Assemble.Plane.Compose.uniformRun Models.axes_fsta_ssync Models.goal_fsta_ssync
      (Models.parts_fsta_ssync.readings Models.axes_fsta_ssync Models.goal_fsta_ssync)
      (Models.parts_fsta_ssync.admitsIdle Models.axes_fsta_ssync Models.goal_fsta_ssync rfl)
      (algU d e) () k = ⟨k, (program d e).run k,
        Assemble.Plane.Compose.Parts.uniform_admissible Models.parts_fsta_ssync
          Models.axes_fsta_ssync Models.goal_fsta_ssync rfl (program d e) k hk⟩ := by
  classical
  unfold Assemble.Plane.Compose.uniformRun
  exact dite_eq_left_of_eq_true (eq_true hk)

/-- The position of robot `i` at round `t`. -/
noncomputable def posR {d e : ℝ} {k : ℕ} {F : Multiset P}
    (r : Assemble.Plane.PlaneRun Models.axes_fsta_ssync (((program d e).run k).at F))
    (t : ℕ) (i : Fin k) : P := (r.conf t i).1.1

/-- The colour of robot `i` at round `t`. -/
noncomputable def colR {d e : ℝ} {k : ℕ} {F : Multiset P}
    (r : Assemble.Plane.PlaneRun Models.axes_fsta_ssync (((program d e).run k).at F))
    (t : ℕ) (i : Fin k) : Fin 2 := (r.conf t i).1.2

open Classical in
/-- The view of the engine: the colour of the robot and the set of local positions. -/
theorem out_actual (d e : ℝ) {k : ℕ} (adv : Plane.PlaneAdv k) (cfg : Fin k → P × Fin 2)
    (i : Fin k) :
    out d e (Assemble.Plane.reindexPlaneView (d := .none) (a := .own) (j := 0)
      (Plane.planeSnapshot.view .own
        ((Plane.planeLightSystem k .none .unlimited (.nonRigid 1) .own 2).look adv cfg i))) =
      if (cfg i).2 = 1 then (fun _ => false, 1, (adv.frames i).toLocal (cfg i).1)
      else (fun _ => false,
        (loc d e ((im fun j => (cfg j).1).image (adv.frames i).toLocal)
          ((adv.frames i).toLocal (cfg i).1)).2,
        (loc d e ((im fun j => (cfg j).1).image (adv.frames i).toLocal)
          ((adv.frames i).toLocal (cfg i).1)).1) := by
  have hseen : (Plane.visiblePositions .unlimited (adv.frames i) (fun j => (cfg j).1) i).toFinset =
      (im fun j => (cfg j).1).image (adv.frames i).toLocal := by
    ext y
    simp only [Plane.visiblePositions, Plane.visibleRobots, Multiset.mem_toFinset,
      Multiset.mem_cons, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, mem_img]
    constructor
    · rintro (rfl | ⟨j, -, rfl⟩)
      · exact ⟨_, ⟨i, rfl⟩, rfl⟩
      · exact ⟨_, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (by rw [hj])
      · exact Or.inr ⟨j, ⟨hj, trivial⟩, rfl⟩
  rw [← hseen]
  unfold out
  by_cases hc : (cfg i).2 = 1
  · rw [ite_eq_left hc]
    exact ite_eq_left (congrArg some hc)
  · rw [ite_eq_right hc]
    exact ite_eq_right (fun h => hc (Option.some.inj h))

/-- The move of an active robot, read in global coordinates. -/
theorem active_step {d e : ℝ} (hP : Par d e) {k : ℕ} (adv : Plane.PlaneAdv k)
    (cfg : Fin k → P × Fin 2) (i : Fin k) (hdet : (adv.frames i).R.det = 1)
    (hsc : (adv.frames i).scale = 1) (x' : P) (κ' : Fin 2)
    (hp : x' = Plane.stopPoint (cfg i).1 ((adv.frames i).toGlobal
      (out d e (Assemble.Plane.reindexPlaneView (d := .none) (a := .own) (j := 0)
        (Plane.planeSnapshot.view .own ((Plane.planeLightSystem k .none .unlimited (.nonRigid 1)
          .own 2).look adv cfg i)))).2.2) (adv.travel i) 1)
    (hc : κ' = (out d e (Assemble.Plane.reindexPlaneView (d := .none) (a := .own) (j := 0)
        (Plane.planeSnapshot.view .own ((Plane.planeLightSystem k .none .unlimited (.nonRigid 1)
          .own 2).look adv cfg i)))).2.1) :
    ((cfg i).2 = 0 → ∃ y τ, R d e (im fun j => (cfg j).1) (cfg i).1 y κ' ∧
      x' = Plane.stopPoint (cfg i).1 y τ 1) ∧
    ((cfg i).2 = 1 → x' = (cfg i).1 ∧ κ' = 1) := by
  classical
  rw [out_actual] at hp hc
  constructor
  · intro h0
    have h1 : ¬ (cfg i).2 = 1 := by rw [h0]; decide
    rw [ite_eq_right h1] at hp hc
    set G := adv.frames i with hG
    set S := im fun j => (cfg j).1 with hS
    have hx : (cfg i).1 ∈ S := self_mem (fun j => (cfg j).1) i
    refine ⟨_, _, ?_, hp⟩
    rw [hc]
    refine R_im (iso_loc G hsc) S (fun x hx => FcomSsyncTeraiElectRule.D_loc G hdet S x hx) hx ?_
    rw [G.toLocal_toGlobal]
    obtain ⟨y, κ, h⟩ := R_exists hP (S.image G.toLocal) (G.toLocal (cfg i).1)
      (Finset.mem_image_of_mem _ hx)
    exact Classical.epsilon_spec (p := fun q : P × Fin 2 =>
      R d e (S.image G.toLocal) (G.toLocal (cfg i).1) q.1 q.2) ⟨(y, κ), h⟩
  · intro h1
    rw [ite_eq_left h1] at hp hc
    refine ⟨?_, hc⟩
    rw [hp, Plane.Frame.toGlobal_toLocal]
    exact stop_eq _ (by rw [dist_self]; norm_num)

/-- **The engine's round is a round of `Run`.** -/
theorem run_run {d e : ℝ} (hP : Par d e) {k : ℕ} {F : Multiset P}
    (r : Assemble.Plane.PlaneRun Models.axes_fsta_ssync (((program d e).run k).at F))
    (hnf : Common.NoFaults r) (hdet : ∀ t i, ((r.adv t).frames i).R.det = 1)
    (hsc : ∀ t i, ((r.adv t).frames i).scale = 1) : Run d e (posR r) (colR r) r.sched := by
  classical
  intro t i
  have hst : r.conf (t + 1) i = Common.step _ _ (r.sched t) (r.adv t) (r.conf t) i := hnf t i
  constructor
  · intro hi
    have hp : posR r (t + 1) i = Plane.stopPoint (posR r t i) (((r.adv t).frames i).toGlobal
        (out d e (Assemble.Plane.reindexPlaneView (d := .none) (a := .own) (j := 0)
          (Plane.planeSnapshot.view .own
            ((Plane.planeLightSystem k .none .unlimited (.nonRigid 1) .own 2).look (r.adv t)
              (fun j => (r.conf t j).1) i)))).2.2) ((r.adv t).travel i) 1 := by
      show (r.conf (t + 1) i).1.1 = _
      rw [hst, Common.step_active_position _ _ _ _ _ hi]
      rfl
    have hc : colR r (t + 1) i = (out d e (Assemble.Plane.reindexPlaneView (d := .none) (a := .own)
        (j := 0) (Plane.planeSnapshot.view .own
          ((Plane.planeLightSystem k .none .unlimited (.nonRigid 1) .own 2).look (r.adv t)
            (fun j => (r.conf t j).1) i)))).2.1 := by
      show (r.conf (t + 1) i).1.2 = _
      rw [hst, Common.step_active_light _ _ _ _ _ hi]
      rfl
    exact active_step hP (r.adv t) (fun j => (r.conf t j).1) i (hdet t i) (hsc t i) _ _ hp hc
  · intro hi
    constructor
    · show (r.conf (t + 1) i).1.1 = (r.conf t i).1.1
      rw [hst, Common.step_inactive _ _ _ _ _ hi]
    · show (r.conf (t + 1) i).1.2 = (r.conf t i).1.2
      rw [hst, Common.step_inactive _ _ _ _ _ hi]

/-- The readings of the model are not the event branch. -/
theorem not_events : ¬ (Models.parts_fsta_ssync.readings Models.axes_fsta_ssync
    Models.goal_fsta_ssync).events := by
  intro h
  have h1 : Assemble.Plane.PlaneScheduler.ssync = Assemble.Plane.PlaneScheduler.async := h.1
  cases h1

/-- **The program gathers from every start that is not excluded.** -/
theorem algU_solves {d e : ℝ} (hP : Par d e) (w : Models.model_fsta_ssync.World)
    (hw : Safe d e (im w.1.2.start)) : Models.model_fsta_ssync.Solves (algU d e) w := by
  change (Assemble.Plane.Compose.modelOf Models.axes_fsta_ssync Models.goal_fsta_ssync
      (Models.parts_fsta_ssync.readings Models.axes_fsta_ssync Models.goal_fsta_ssync)).Solves
    (Assemble.Plane.Compose.uniformRun Models.axes_fsta_ssync Models.goal_fsta_ssync
      (Models.parts_fsta_ssync.readings Models.axes_fsta_ssync Models.goal_fsta_ssync)
      (Models.parts_fsta_ssync.admitsIdle Models.axes_fsta_ssync Models.goal_fsta_ssync rfl)
      (algU d e) () w.1.1) w
  rw [run_eq d e w.1.1 w.2.1]
  refine (Assemble.Plane.Compose.solves_iff_runs (goal := Models.goal_fsta_ssync) _ not_events _
    _).mpr ⟨rfl, fun h r hr => ?_⟩
  obtain ⟨h0, hs, hfr, hnf⟩ := hr
  refine (Assemble.Plane.Compose.Parts.gathering_goalRun_none (X := Models.parts_fsta_ssync)
    (goal := Models.goal_fsta_ssync) (g := Models.goal_fsta_ssync) r w.1.2.pattern rfl rfl).mpr ?_
  have hfr' : (∀ t i, ((r.adv t).frames i).similarity ∈ Common.Plane.chiralityFrames) ∧
      ∀ t i, ((r.adv t).frames i).scale = 1 := hfr
  have hA0 : ∀ i, colR r 0 i = 0 := by
    intro i
    show (r.conf 0 i).1.2 = (0 : Fin 2)
    rw [h0]
    rfl
  have hp0 : posR r 0 = w.1.2.start := by
    funext i
    show (r.conf 0 i).1.1 = _
    rw [h0]
    rfl
  have hw' : Safe d e (im (posR r 0)) := by rw [hp0]; exact hw
  exact run_gathers hP hs.2 (run_run hP r hnf
    (fun t i => Plane.mem_chiralityFrames_similarity.mp (hfr'.1 t i)) hfr'.2) hA0 hw'

/-- The starts of Theorem 3 are safe for the program with `e = ε / 2`. -/
theorem safe_start {d ε : ℝ} (h1 : 0 < ε) {k : ℕ} (s : Fin k → P)
    (hA : ¬ (∃ a b, a ≠ b ∧ Set.range s = {a, b} ∧ d - 2 * ε ≤ dist a b ∧ dist a b < d))
    (hB : ¬ (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Set.range s = {a, b, c} ∧
      2 * d - ε ≤ dist a c ∧ dist a c < 2 * d ∧ dist a b = dist b c)) :
    Safe d (ε / 2) (im s) := by
  have hr : ∀ x, x ∈ Set.range s ↔ x ∈ im s := fun x => by rw [mem_img]; rfl
  constructor
  · intro a c hf h2 h3
    by_contra hm
    refine hA ⟨a, c, hf.1, ?_, by linarith, h3⟩
    ext x
    rw [hr, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases hf.2.2.2 x hx with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hx) hm
    · rintro (rfl | rfl)
      exacts [hf.2.1, hf.2.2.1]
  · intro a c hf h2 hm
    refine hB ⟨a, md a c, c, (md_ne_left hf.1).symm, md_ne_right hf.1, hf.1, ?_, ?_, h2.2, ?_⟩
    · ext x
      rw [hr, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        have := hf.2.2.2 x hx
        tauto
      · rintro (rfl | rfl | rfl)
        exacts [hf.2.1, hm, hf.2.2.1]
    · have := h2.1; linarith
    · rw [dist_md_right, dist_comm, dist_md_left]

/-- **[Otaka2026TwoState] Theorem 3**: for every agreed `0 < ε < d` with `4d < δ` (the printed `d < 4δ` is a typo; user decision, 14 Dec 2026), two colours gather every start except the two excluded configurations. -/
theorem otaka_fsta_two_colours :
    Claims.gathering.obligation_Otaka2026TwoState_fsta_ssync_1_at_model := by
  rintro ⟨⟨d, ε⟩, h1, h2, h3⟩
  have h1' : 0 < ε := h1
  have h2' : ε < d := h2
  have h3' : 4 * d < 1 := h3
  have hP : Par d (ε / 2) := ⟨by linarith, by linarith, h3'⟩
  refine ⟨algU d (ε / 2), 0, ⟨FstaSsyncWitnesses.world3,
    ⟨Assemble.Plane.Compose.composeT_admits Models.parts_fsta_ssync rfl _ _, trivial⟩, ?_, ?_⟩,
    fun w _ => ?_, trivial, trivial,
    fun w hw => algU_solves hP w (safe_start h1' w.1.2.start hw.2.1 hw.2.2)⟩
  · rintro ⟨a, b, -, hr, -, -⟩
    exact FstaSsyncWitnesses.range_ne_pair a b hr
  · rintro ⟨a, b, c, -, -, hac, hr, -, h4, -⟩
    have hr' : Set.range FstaSsyncWitnesses.start3 = {a, b, c} := hr
    have h5 := FstaSsyncWitnesses.range_sep a c (hr' ▸ by simp) (hr' ▸ by simp) hac
    have h4' : dist a c < 2 * d := h4
    linarith
  · change (Assemble.Plane.Compose.modelOf Models.axes_fsta_ssync Models.goal_fsta_ssync
      (Models.parts_fsta_ssync.readings Models.axes_fsta_ssync Models.goal_fsta_ssync)).colours
      (Assemble.Plane.Compose.uniformRun Models.axes_fsta_ssync Models.goal_fsta_ssync
        (Models.parts_fsta_ssync.readings Models.axes_fsta_ssync Models.goal_fsta_ssync)
        (Models.parts_fsta_ssync.admitsIdle Models.axes_fsta_ssync Models.goal_fsta_ssync rfl)
        (algU d (ε / 2)) () w.1.1) ≤ 2
    rw [run_eq d (ε / 2) w.1.1 w.2.1]
    exact le_refl 2

end MobilityMatters.Survey.Gathering.FstaSsyncOtakaUpper
