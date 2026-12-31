module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Convex.Between
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineGather
public import MobilityMatters.Survey.Gathering.Shared.DupCyoExt

@[expose] public section

/-!
# Clean midpoint cycle: invariants and legal outcomes

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithm 5, pp. 23–24; Lemma 16, pp. 25–28 | `cyc_core_stop`, `cyc_init`, `cyc_outN`, `cyc_outG`, `cyc_outE` | PROVED |

Invariants of one clean midpoint cycle from `CleanTwoS` on two points `A ≠ B` (hub task #2013,
`event_line_cycle`). `CyC`: per-robot facts of every mode. `CyN`: the S-to-M phase (no E).
`CyG X`: an S robot at the endpoint `X` saw a single S point and turns E; all gather at `X`.
`CyE`: an M robot that saw only M turned E; E robots are stationary in the core, M robots head
to the unique E point or turn E. The core `segment (cyK1 A B) (cyK2 A B)` drops `min 1 (d / 2)`
at each end (`d = dist A B`): every midpoint move covers at least that.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-- The midpoint of the initial two points. -/
noncomputable def cyM (A B : P) : P := (2 : ℝ)⁻¹ • (A + B)

/-- The fraction of the segment that every midpoint move is certain to cover. -/
noncomputable def cyFrac (A B : P) : ℝ := min (dist A B)⁻¹ (2 : ℝ)⁻¹

/-- The end of the core on the side of `A`. -/
noncomputable def cyK1 (A B : P) : P := A + cyFrac A B • (B - A)

/-- The end of the core on the side of `B`. -/
noncomputable def cyK2 (A B : P) : P := B + cyFrac A B • (A - B)

/-- The core: where every completed midpoint move ends. -/
def CyCore (A B x : P) : Prop := x ∈ segment ℝ (cyK1 A B) (cyK2 A B)

/-- Per-robot facts that hold in every mode of the cycle. -/
structure CyC {n : ℕ} (A B : P) (g : NState n) (i : Fin n) : Prop where
  seg : g.pos i ∈ segment ℝ A B
  stopSeg : eventStop g i ∈ segment ℝ A B
  snap : ∀ τ cf r, g.ph i = .looked τ cf r → (cf i).1 = g.pos i
  sPos : g.lt i = cS → g.pos i = A ∨ g.pos i = B
  sMove : g.lt i = cS → ∀ y, g.ph i = .moving y → y = g.pos i
  eStat : g.lt i = cE → Stationary g i
  eLook : g.lt i = cE → ∀ τ cf r, g.ph i = .looked τ cf r → r.1 = cE

/-- The S-to-M phase: no E yet; S robots wait or hold a midpoint Look. -/
structure CyN {n : ℕ} (A B : P) (g : NState n) : Prop where
  noE : ∀ i, g.lt i ≠ cE
  sLook : ∀ i τ cf r, g.lt i = cS → g.ph i = .looked τ cf r →
    r = (cS, g.pos i) ∨ r = (cM, cyM A B)
  mStop : ∀ i, g.lt i = cM → CyCore A B (eventStop g i)
  mLook : ∀ i τ cf r, g.lt i = cM → g.ph i = .looked τ cf r →
    CyCore A B (g.pos i) ∧ (r = (cM, g.pos i) ∨ (r = (cE, g.pos i) ∧ ∀ j, g.lt j ≠ cS))
  ends : (∀ i, g.lt i = cS) → (∃ i, g.pos i = A) ∧ ∃ i, g.pos i = B

/-- Gathering at the endpoint `X`: S and E only at `X`, a robot turns or has turned E there. -/
structure CyG {n : ℕ} (A B X : P) (g : NState n) : Prop where
  endpt : X = A ∨ X = B
  sAt : ∀ i, g.lt i = cS → g.pos i = X
  eAt : ∀ i, g.lt i = cE → g.pos i = X
  sLook : ∀ i τ cf r, g.lt i = cS → g.ph i = .looked τ cf r →
    r = (cS, X) ∨ r = (cM, cyM A B) ∨ r = (cE, X)
  mLook : ∀ i τ cf r, g.lt i = cM → g.ph i = .looked τ cf r →
    r = (cM, g.pos i) ∨ r = (cM, X) ∨ (r = (cE, X) ∧ g.pos i = X)
  mark : ∃ j, g.lt j = cE ∨ (g.lt j = cS ∧ ∃ τ cf, g.ph j = .looked τ cf (cE, X))

/-- The M-to-E phase: no S, E robots in the core, M stops and destinations in the core. -/
structure CyE {n : ℕ} (A B : P) (g : NState n) : Prop where
  noS : ∀ i, g.lt i ≠ cS
  eCore : ∀ i, g.lt i = cE → CyCore A B (g.pos i)
  mStop : ∀ i, g.lt i = cM → CyCore A B (eventStop g i)
  mLook : ∀ i τ cf r, g.lt i = cM → g.ph i = .looked τ cf r →
    CyCore A B (g.pos i) ∧ CyCore A B r.2 ∧ (r.1 = cM ∨ (r.1 = cE ∧ r.2 = g.pos i))
  someE : ∃ j, g.lt j = cE

/-- Every idle Look of the event selects a legal outcome. -/
def CyLegal {n : ℕ} (g : NState n) (out : Fin n → Fin 3 × P) (e : Ev n P) : Prop :=
  ∀ i, e = .look i → g.ph i = .idle → ∃ b, Out4 (eventSupport g) (g.pos i) (g.lt i) b (out i)

/-! ## Helpers (prefix `cyo_`) -/

/-- A move towards a point `c` (copy of `Nakai.toward`, `NakaiTriangle.lean`). -/
theorem cyo_toward (p c : P) (τ : ℝ) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ stopPoint p c τ 1 = c + μ • (p - c) ∧
      (μ = 0 ∨ 1 ≤ (1 - μ) * ‖p - c‖) := by
  by_cases hpc : p = c
  · subst hpc
    refine ⟨0, le_rfl, zero_le_one, ?_, Or.inl rfl⟩
    unfold stopPoint
    split_ifs <;> simp
  have hseg := stopPoint_mem_segment p c τ 1
  rw [segment_eq_image'] at hseg
  obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := hseg
  refine ⟨1 - θ, by linarith, by linarith, ?_, ?_⟩
  · rw [← hθ]; module
  · rcases stopPoint_reaches_or_far p c τ 1 with h | h
    · left
      rw [← hθ] at h
      simp only at h
      have h' : (θ - 1) • (c - p) = 0 := by
        have : p + θ • (c - p) - c = (θ - 1) • (c - p) := by module
        rw [← this, h, sub_self]
      rcases smul_eq_zero.1 h' with h'' | h''
      · linarith
      · exact absurd (sub_eq_zero.1 h'').symm hpc
    · right
      rw [← hθ, dist_eq_norm] at h
      have : p - (p + θ • (c - p)) = -(θ • (c - p)) := by module
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0] at h
      rw [show 1 - (1 - θ) = θ by ring, norm_sub_rev]; exact h

theorem cyo_mu {d f μ : ℝ} (hd : 0 < d) (hf1 : f ≤ d⁻¹) (hf2 : f ≤ (2 : ℝ)⁻¹) (_h0 : 0 ≤ μ)
    (h : μ = 0 ∨ 1 ≤ (1 - μ) * (d / 2)) : μ ≤ 1 - 2 * f := by
  rcases h with h | h
  · rw [h]; linarith
  · have hinv : d * d⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
    have h2 := mul_le_mul_of_nonneg_left h (inv_pos.2 hd).le
    have e : d⁻¹ * ((1 - μ) * (d / 2)) = (1 - μ) / 2 * (d * d⁻¹) := by ring
    rw [e, hinv] at h2
    simp only [mul_one] at h2
    linarith

/-- A point `m + μ (X - m)` with `0 ≤ μ ≤ 1 - 2 cyFrac` (X an endpoint) is in the core. -/
theorem cyo_core_mem {A B : P} {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1 - 2 * cyFrac A B) :
    CyCore A B (cyM A B + μ • (A - cyM A B)) ∧ CyCore A B (cyM A B + μ • (B - cyM A B)) := by
  have hf : cyFrac A B ≤ (2 : ℝ)⁻¹ := min_le_right _ _
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ μ = θ * (1 - 2 * cyFrac A B) := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 1 - 2 * cyFrac A B by linarith) with hz | hz
    · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; exact le_antisymm (by linarith) h0⟩
    · refine ⟨μ / (1 - 2 * cyFrac A B), div_nonneg h0 hz.le, (div_le_one hz).2 h1, ?_⟩
      rw [div_mul_cancel₀ _ hz.ne']
  subst hθ
  unfold CyCore
  constructor
  · refine ⟨(1 + θ) / 2, (1 - θ) / 2, by linarith, by linarith, by ring, ?_⟩
    simp only [cyK1, cyK2, cyM]
    module
  · refine ⟨(1 - θ) / 2, (1 + θ) / 2, by linarith, by linarith, by ring, ?_⟩
    simp only [cyK1, cyK2, cyM]
    module

theorem cyo_stat_stop {n : ℕ} {g : NState n} {i : Fin n} (h : Stationary g i) :
    eventStop g i = g.pos i := by
  rcases hph : g.ph i with _ | ⟨τ, cf, r⟩ | y
  · exact elg_es_idle hph
  · simp only [Stationary, hph] at h
    rw [elg_es_looked hph, h.1, h.2, elg_stop_self]
  · simp only [Stationary, hph] at h
    rw [elg_es_moving hph, h]

theorem cyo_pos2 {n : ℕ} {A B : P} {g : NState n} (hpts : eventPoints g = {A, B}) (i : Fin n) :
    g.pos i = A ∨ g.pos i = B := by
  have h1 : g.pos i ∈ eventPoints g := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [hpts, Finset.mem_insert, Finset.mem_singleton] at h1
  exact h1

theorem cyo_init_C {n : ℕ} {A B : P} {g : NState n} (hpts : eventPoints g = {A, B})
    (hq : Quiet g cS) (i : Fin n) : CyC A B g i := by
  obtain ⟨hlt, hst, -⟩ := hq i
  have hAB2 : g.pos i = A ∨ g.pos i = B := cyo_pos2 hpts i
  have hseg : g.pos i ∈ segment ℝ A B := by
    rcases hAB2 with h1 | h1
    · rw [h1]; exact left_mem_segment ℝ A B
    · rw [h1]; exact right_mem_segment ℝ A B
  have hSE : cS ≠ cE := by decide
  refine ⟨hseg, ?_, ?_, fun _ => hAB2, ?_, ?_, ?_⟩
  · rw [cyo_stat_stop hst]; exact hseg
  · intro τ cf r hph
    simp only [Stationary, hph] at hst
    exact hst.1
  · intro _ y hph
    simp only [Stationary, hph] at hst
    exact hst
  · intro h1; exact absurd (hlt.symm.trans h1) hSE
  · intro h1; exact absurd (hlt.symm.trans h1) hSE

theorem cyo_fin3 : ∀ c : Fin 3, c = cS ∨ c = cM ∨ c = cE := by decide

theorem cyo_neq {s t : Finset (Fin 3)} (c : Fin 3) (hs : c ∈ s) (ht : c ∉ t) : ¬ s = t :=
  fun h => ht (by rw [← h]; exact hs)

theorem cyo_neq2 {s t : Finset (Fin 3)} (c : Fin 3) (hs : c ∉ s) (ht : c ∈ t) : ¬ s = t :=
  fun h => hs (by rw [h]; exact ht)

theorem cyo_col {n : ℕ} {A B : P} {g : NState n} (hC : ∀ i, CyC A B g i) :
    Col (pts (eventSupport g)) := by
  apply elg_col_seg (A := A) (B := B)
  intro z hz
  obtain ⟨k, rfl⟩ := (elg_mem_pts g z).1 hz
  exact (hC k).seg

theorem cyo_noE {n : ℕ} {g : NState n} (h : ¬ ∃ j, g.lt j = cE) :
    ∀ k, g.lt k = cS ∨ g.lt k = cM := fun k => by
  rcases cyo_fin3 (g.lt k) with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd ⟨k, h1⟩ h

theorem cyo_noS {n : ℕ} {g : NState n} (h : ¬ ∃ j, g.lt j = cS) :
    ∀ k, g.lt k = cM ∨ g.lt k = cE := fun k => by
  rcases cyo_fin3 (g.lt k) with h1 | h1 | h1
  · exact absurd ⟨k, h1⟩ h
  · exact Or.inl h1
  · exact Or.inr h1

theorem cyo_noM {n : ℕ} {g : NState n} (h : ¬ ∃ j, g.lt j = cM) :
    ∀ k, g.lt k = cS ∨ g.lt k = cE := fun k => by
  rcases cyo_fin3 (g.lt k) with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd ⟨k, h1⟩ h
  · exact Or.inr h1

theorem cyo_colset1 {n : ℕ} (g : NState n) (a : Fin 3) (ha : ∃ j, g.lt j = a)
    (hall : ∀ j, g.lt j = a) : colset (eventSupport g) = {a} := by
  ext c
  rw [elg_colset, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩; exact hall j
  · rintro rfl; exact ha

theorem cyo_colset2 {n : ℕ} (g : NState n) (a b : Fin 3) (ha : ∃ j, g.lt j = a)
    (hb : ∃ j, g.lt j = b) (hall : ∀ j, g.lt j = a ∨ g.lt j = b) :
    colset (eventSupport g) = {a, b} := by
  ext c
  rw [elg_colset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩; exact hall j
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

theorem cyo_colset3 {n : ℕ} (g : NState n) (hS : ∃ j, g.lt j = cS) (hM : ∃ j, g.lt j = cM)
    (hE : ∃ j, g.lt j = cE) : colset (eventSupport g) = {cS, cM, cE} := by
  ext c
  rw [elg_colset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩; exact cyo_fin3 (g.lt j)
  · rintro (rfl | rfl | rfl)
    · exact hS
    · exact hM
    · exact hE

theorem cyo_noM_cs {n : ℕ} {g : NState n} (hM : ¬ ∃ j, g.lt j = cM) (i : Fin n) :
    colset (eventSupport g) = {cS} ∨ colset (eventSupport g) = {cS, cE} ∨
      colset (eventSupport g) = {cE} := by
  have hlt := cyo_noM hM
  by_cases hS : ∃ j, g.lt j = cS
  · by_cases hE : ∃ j, g.lt j = cE
    · exact Or.inr (Or.inl (cyo_colset2 g cS cE hS hE hlt))
    · exact Or.inl (cyo_colset1 g cS hS fun k => (hlt k).resolve_right fun h1 => hE ⟨k, h1⟩)
  · exact Or.inr (Or.inr (cyo_colset1 g cE ⟨i, (hlt i).resolve_left fun h1 => hS ⟨i, h1⟩⟩
      fun k => (hlt k).resolve_left fun h1 => hS ⟨k, h1⟩))

/-! ### Segment ends (`cyo_ext` applies the shared `dup_cyo_ext`; the rest copy `eli_*` of `EventLineInner`) -/

theorem cyo_ext {A B p q : P} (hAB : A ≠ B) (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B)
    (h : A ∈ segment ℝ p q) : p = A ∨ q = A := dup_cyo_ext hAB hp hq h

theorem cyo_extB {A B p q : P} (hAB : A ≠ B) (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B)
    (h : B ∈ segment ℝ p q) : p = B ∨ q = B := by
  rw [segment_symm] at hp hq
  exact cyo_ext hAB.symm hp hq h

theorem cyo_ends {S : Sp} {A B : P} (hAB : A ≠ B) (hA : A ∈ pts S) (hB : B ∈ pts S)
    (hseg : ∀ z ∈ pts S, z ∈ segment ℝ A B) : ends S = {A, B} := by
  ext x
  simp only [ends, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hno⟩
    by_contra hne
    exact hno ⟨A, hA, B, hB, (⟨mem_segment_iff_wbtw.1 (hseg x hx),
      fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩ : Wbtw ℝ A x B ∧ x ≠ A ∧ x ≠ B)⟩
  · rintro (h | h)
    · rw [h]
      refine ⟨hA, ?_⟩
      rintro ⟨y, hy, z, hz, hs⟩
      rcases cyo_ext hAB (hseg y hy) (hseg z hz) (mem_segment_iff_wbtw.2 hs.1) with h1 | h1
      · exact hs.2.1 h1.symm
      · exact hs.2.2 h1.symm
    · rw [h]
      refine ⟨hB, ?_⟩
      rintro ⟨y, hy, z, hz, hs⟩
      rcases cyo_extB hAB (hseg y hy) (hseg z hz) (mem_segment_iff_wbtw.2 hs.1) with h1 | h1
      · exact hs.2.1 h1.symm
      · exact hs.2.2 h1.symm

theorem cyo_mid {S : Sp} {A B : P} (hAB : A ≠ B) (h : ends S = {A, B}) : mid S = cyM A B := by
  unfold mid cyM
  rw [h]
  simp [MobilityMatters.Variants.Gathering.ThreeColourWitness.centre, Finset.card_pair hAB,
    Finset.sum_pair hAB]

theorem cyo_hend {n : ℕ} {A B : P} {g : NState n} (hends : ends (eventSupport g) = {A, B})
    (hs : ∀ k, g.lt k = cS → g.pos k = A ∨ g.pos k = B) :
    ∀ y ∈ pts (eventSupport g), cS ∈ colsAt (eventSupport g) y → y ∈ ends (eventSupport g) := by
  intro y _ hy
  obtain ⟨k, hk, hkc⟩ := (elg_colsAt g y cS).1 hy
  rw [hends, Finset.mem_insert, Finset.mem_singleton, ← hk]
  exact hs k hkc

/-! ### Counting the points that show a colour -/

/-- S robots only at `A` or `B`: one S point, or both `A` and `B` show S. -/
theorem cyo_sfilt {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n}
    (hs : ∀ k, g.lt k = cS → g.pos k = A ∨ g.pos k = B) (i : Fin n) (hi : g.lt i = cS) :
    (num (eventSupport g) cS = 1 ∧ ∀ j, g.lt j = cS → g.pos j = g.pos i) ∨
    (num (eventSupport g) cS = 2 ∧ (∃ a, g.lt a = cS ∧ g.pos a = A) ∧
      (∃ b, g.lt b = cS ∧ g.pos b = B)) := by
  have hmem : ∀ y, y ∈ (pts (eventSupport g)).filter (fun x => cS ∈ colsAt (eventSupport g) x) ↔
      ∃ k, g.pos k = y ∧ g.lt k = cS := by
    intro y
    simp only [Finset.mem_filter, elg_mem_pts, elg_colsAt]
    constructor
    · exact fun h => h.2
    · rintro ⟨k, hk, hkc⟩; exact ⟨⟨k, hk⟩, k, hk, hkc⟩
  by_cases hall : ∀ j, g.lt j = cS → g.pos j = g.pos i
  · left
    refine ⟨?_, hall⟩
    have hf : (pts (eventSupport g)).filter (fun x => cS ∈ colsAt (eventSupport g) x) =
        {g.pos i} := by
      ext y
      rw [hmem, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk, hkc⟩; rw [← hk]; exact hall k hkc
      · intro hy; exact ⟨i, hy.symm, hi⟩
    unfold num; rw [hf]; exact Finset.card_singleton _
  · right
    obtain ⟨j, hj, hji⟩ : ∃ j, g.lt j = cS ∧ g.pos j ≠ g.pos i := by
      by_contra hc
      exact hall fun j hj => by_contra fun hne => hc ⟨j, hj, hne⟩
    have hf : (pts (eventSupport g)).filter (fun x => cS ∈ colsAt (eventSupport g) x) =
        {A, B} := by
      ext y
      rw [hmem, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk, hkc⟩; rw [← hk]; exact hs k hkc
      · intro hy
        rcases hs i hi with h1 | h1 <;> rcases hs j hj with h2 | h2
        · exact absurd (h2.trans h1.symm) hji
        · rcases hy with hy | hy
          · exact ⟨i, h1.trans hy.symm, hi⟩
          · exact ⟨j, h2.trans hy.symm, hj⟩
        · rcases hy with hy | hy
          · exact ⟨j, h2.trans hy.symm, hj⟩
          · exact ⟨i, h1.trans hy.symm, hi⟩
        · exact absurd (h2.trans h1.symm) hji
    obtain ⟨a, ha1, ha2⟩ := (hmem A).1 (by rw [hf]; exact Finset.mem_insert_self _ _)
    obtain ⟨b, hb1, hb2⟩ := (hmem B).1
      (by rw [hf]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact ⟨by unfold num; rw [hf]; exact Finset.card_pair hAB, ⟨a, ha2, ha1⟩, ⟨b, hb2, hb1⟩⟩

theorem cyo_numX {n : ℕ} {g : NState n} {X : P} (c : Fin 3) (hX : ∀ k, g.lt k = c → g.pos k = X)
    (j : Fin n) (hj : g.lt j = c) :
    (pts (eventSupport g)).filter (fun x => c ∈ colsAt (eventSupport g) x) = {X} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton, elg_colsAt, elg_mem_pts]
  constructor
  · rintro ⟨-, k, hk, hkc⟩; rw [← hk]; exact hX k hkc
  · intro hy; rw [hy]; exact ⟨⟨j, hX j hj⟩, j, hX j hj, hj⟩

theorem cyo_num1 {n : ℕ} {g : NState n} {X : P} (c : Fin 3) (hX : ∀ k, g.lt k = c → g.pos k = X)
    (j : Fin n) (hj : g.lt j = c) : num (eventSupport g) c = 1 := by
  unfold num; rw [cyo_numX c hX j hj]; exact Finset.card_singleton _

theorem cyo_pE1 {n : ℕ} {g : NState n} {X : P} (hX : ∀ k, g.lt k = cE → g.pos k = X)
    (j : Fin n) (hj : g.lt j = cE) : pE (eventSupport g) = X := by
  unfold pE; rw [cyo_numX cE hX j hj]
  exact MobilityMatters.Variants.Gathering.ThreeColourWitness.centre_singleton X

theorem cyo_E1 {n : ℕ} {g : NState n} (hn : num (eventSupport g) cE = 1) :
    ∃ p, pE (eventSupport g) = p ∧ ∀ j, g.lt j = cE → g.pos j = p := by
  unfold num at hn
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hn
  refine ⟨p, ?_, fun j hj => ?_⟩
  · unfold pE; rw [hp]
    exact MobilityMatters.Variants.Gathering.ThreeColourWitness.centre_singleton p
  · have h1 : g.pos j ∈ (pts (eventSupport g)).filter (fun x => cE ∈ colsAt (eventSupport g) x) :=
      Finset.mem_filter.2 ⟨(elg_mem_pts g _).2 ⟨j, rfl⟩, (elg_colsAt g (g.pos j) cE).2 ⟨j, rfl, hj⟩⟩
    rw [hp] at h1
    exact Finset.mem_singleton.1 h1

theorem cyo_seX {n : ℕ} {g : NState n} {X : P} (hS : ∀ k, g.lt k = cS → g.pos k = X)
    (hE : ∀ k, g.lt k = cE → g.pos k = X) (j : Fin n) (hj : g.lt j = cS) :
    ((pts (eventSupport g)).filter fun y =>
      cS ∈ colsAt (eventSupport g) y ∨ cE ∈ colsAt (eventSupport g) y).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨X, ?_⟩
  ext y
  simp only [Finset.mem_filter, elg_mem_pts, elg_colsAt, Finset.mem_singleton]
  constructor
  · rintro ⟨-, ⟨k, hk, hkc⟩ | ⟨k, hk, hkc⟩⟩
    · rw [← hk]; exact hS k hkc
    · rw [← hk]; exact hE k hkc
  · intro hy; rw [hy]; exact ⟨⟨j, hS j hj⟩, Or.inl ⟨j, hS j hj, hj⟩⟩

theorem cyo_ptsX {n : ℕ} {g : NState n} {X : P} (hall : ∀ k, g.pos k = X) (j : Fin n) :
    pts (eventSupport g) = {X} := by
  ext y
  rw [elg_mem_pts, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩; exact hall k
  · intro hy; exact ⟨j, (hall j).trans hy.symm⟩

theorem cyo_card1 {n : ℕ} {g : NState n} {X : P} (hall : ∀ k, g.pos k = X) (i : Fin n) :
    (pts (eventSupport g)).card = 1 := by
  rw [cyo_ptsX hall i]; exact Finset.card_singleton X

theorem cyo_allX {n : ℕ} {g : NState n} {X : P} (hS : ∀ k, g.lt k = cS → g.pos k = X)
    (hE : ∀ k, g.lt k = cE → g.pos k = X) (hM : ¬ ∃ j, g.lt j = cM) (k : Fin n) :
    g.pos k = X := by
  rcases cyo_fin3 (g.lt k) with h1 | h1 | h1
  · exact hS k h1
  · exact absurd ⟨k, h1⟩ hM
  · exact hE k h1

/-! ### The branches of `lumiN` met in the cycle -/

theorem cyo_lS {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cS})
    (hk : (pts S).card = 2) : lumiN S x o tb = (cM, mid S) := by
  have hk1 : ¬ (pts S).card = 1 := by omega
  unfold lumiN
  dsimp only
  simp only [eq_true h, hk1, eq_true hk, ↓reduceIte]

theorem cyo_lk1 {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (hk : (pts S).card = 1)
    (hcs : colset S = {cS} ∨ colset S = {cS, cE} ∨ colset S = {cE}) :
    lumiN S x o tb = (o, x) := by
  have hk2 : ¬ (pts S).card = 2 := by omega
  have hk3 : ¬ (pts S).card = 3 := by omega
  rcases hcs with h | h | h
  · unfold lumiN
    dsimp only
    simp only [eq_true h, eq_true hk, ↓reduceIte]
  · have hE : cE ∈ colset S := by rw [h]; simp
    have n1 : ¬ colset S = {cS} :=
      cyo_neq cE hE (by simp only [Finset.mem_singleton]; decide)
    have n2 : ¬ colset S = {cS, cM} :=
      cyo_neq cE hE (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide)
    unfold lumiN
    dsimp only
    simp only [n1, n2, ↓reduceIte]
    simp only [eq_true h, hk2, hk3, false_and, ↓reduceIte]
  · have hE : cE ∈ colset S := by rw [h]; simp
    have hSn : cS ∉ colset S := by rw [h]; simp only [Finset.mem_singleton]; decide
    have hMn : cM ∉ colset S := by rw [h]; simp only [Finset.mem_singleton]; decide
    have n1 : ¬ colset S = {cS} :=
      cyo_neq cE hE (by simp only [Finset.mem_singleton]; decide)
    have n2 : ¬ colset S = {cS, cM} :=
      cyo_neq cE hE (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide)
    have n3 : ¬ colset S = {cS, cE} := cyo_neq2 cS hSn (Finset.mem_insert_self _ _)
    have n4 : ¬ colset S = {cM} :=
      cyo_neq cE hE (by simp only [Finset.mem_singleton]; decide)
    have n5 : ¬ colset S = {cM, cE} := cyo_neq2 cM hMn (Finset.mem_insert_self _ _)
    unfold lumiN
    dsimp only
    simp only [n1, n2, n3, n4, n5, ↓reduceIte]
    simp only [eq_true h, eq_true hk, ↓reduceIte]

theorem cyo_nSM {S : Sp} (h : colset S = {cS, cM}) : ¬ colset S = {cS} := by
  have hM : cM ∈ colset S := by rw [h]; simp
  exact cyo_neq cM hM (by simp only [Finset.mem_singleton]; decide)

theorem cyo_lSM1S {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cS, cM})
    (hn : num S cS = 1) (ho : o = cS) : lumiN S x o tb = (cE, x) := by
  have n1 := cyo_nSM h
  unfold lumiN
  dsimp only
  simp only [n1, ↓reduceIte]
  simp only [eq_true h, eq_true hn, eq_true ho, ↓reduceIte]

theorem cyo_lSM1M {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cS, cM})
    (hn : num S cS = 1) (ho : o ≠ cS) : lumiN S x o tb = (o, x) := by
  have n1 := cyo_nSM h
  unfold lumiN
  dsimp only
  simp only [n1, ↓reduceIte]
  simp only [eq_true h, eq_true hn, ho, ↓reduceIte]

theorem cyo_lSM2S {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cS, cM})
    (hn : num S cS = 2) (hend : ∀ y ∈ pts S, cS ∈ colsAt S y → y ∈ ends S) (ho : o = cS) :
    lumiN S x o tb = (cM, mid S) := by
  have n1 := cyo_nSM h
  have hn1 : ¬ num S cS = 1 := by omega
  unfold lumiN
  dsimp only
  simp only [n1, ↓reduceIte]
  simp only [eq_true h, hn1, eq_true hn, eq_true hend, eq_true ho, and_self, ↓reduceIte]

theorem cyo_lSM2M {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cS, cM})
    (hn : num S cS = 2) (ho : o ≠ cS) : lumiN S x o tb = (o, x) := by
  have n1 := cyo_nSM h
  have hn1 : ¬ num S cS = 1 := by omega
  unfold lumiN
  dsimp only
  simp only [n1, ↓reduceIte]
  simp only [eq_true h, hn1, ho, and_false, ↓reduceIte]

theorem cyo_lM {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cM}) :
    lumiN S x o tb = (cE, x) := by
  have hM : cM ∈ colset S := by rw [h]; simp
  have hSn : cS ∉ colset S := by rw [h]; simp only [Finset.mem_singleton]; decide
  have n1 : ¬ colset S = {cS} := cyo_neq cM hM (by simp only [Finset.mem_singleton]; decide)
  have n2 : ¬ colset S = {cS, cM} := cyo_neq2 cS hSn (Finset.mem_insert_self _ _)
  have n3 : ¬ colset S = {cS, cE} := cyo_neq2 cS hSn (Finset.mem_insert_self _ _)
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, ↓reduceIte]
  simp only [eq_true h, ↓reduceIte]

theorem cyo_nME {S : Sp} (h : colset S = {cM, cE}) :
    ¬ colset S = {cS} ∧ ¬ colset S = {cS, cM} ∧ ¬ colset S = {cS, cE} ∧ ¬ colset S = {cM} := by
  have hM : cM ∈ colset S := by rw [h]; simp
  have hE : cE ∈ colset S := by rw [h]; simp
  exact ⟨cyo_neq cM hM (by simp only [Finset.mem_singleton]; decide),
    cyo_neq cE hE (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    cyo_neq cM hM (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    cyo_neq cE hE (by simp only [Finset.mem_singleton]; decide)⟩

theorem cyo_lME_far {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cM, cE})
    (hn : num S cE = 1) (hk : 2 ≤ (pts S).card) (hx : x ≠ pE S) :
    lumiN S x o tb = (o, pE S) := by
  obtain ⟨n1, n2, n3, n4⟩ := cyo_nME h
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, ↓reduceIte]
  simp only [eq_true h, eq_true hn, eq_true hk, and_self, hx, ne_eq, not_false_eq_true,
    ↓reduceIte]

theorem cyo_lME_at {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cM, cE})
    (hn : num S cE = 1) (hk : 2 ≤ (pts S).card) (hx : x = pE S) :
    lumiN S x o tb = (o, x) := by
  obtain ⟨n1, n2, n3, n4⟩ := cyo_nME h
  subst hx
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, ↓reduceIte]
  simp only [eq_true h, eq_true hn, eq_true hk, and_self, ne_eq, not_true_eq_false,
    ↓reduceIte]

theorem cyo_lME1M {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cM, cE})
    (hc : ¬ (num S cE = 1 ∧ 2 ≤ (pts S).card)) (ho : o = cM) : lumiN S x o tb = (cE, x) := by
  obtain ⟨n1, n2, n3, n4⟩ := cyo_nME h
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, ↓reduceIte]
  simp only [eq_true h, eq_false hc, eq_true ho, ↓reduceIte]

theorem cyo_lME1E {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cM, cE})
    (hc : ¬ (num S cE = 1 ∧ 2 ≤ (pts S).card)) (ho : o ≠ cM) : lumiN S x o tb = (o, x) := by
  obtain ⟨n1, n2, n3, n4⟩ := cyo_nME h
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, ↓reduceIte]
  simp only [eq_true h, eq_false hc, ho, ↓reduceIte]

theorem cyo_nSME {S : Sp} (h : colset S = {cS, cM, cE}) :
    ¬ colset S = {cS} ∧ ¬ colset S = {cS, cM} ∧ ¬ colset S = {cS, cE} ∧ ¬ colset S = {cM} ∧
      ¬ colset S = {cM, cE} ∧ ¬ colset S = {cE} := by
  have hS : cS ∈ colset S := by rw [h]; simp
  have hM : cM ∈ colset S := by rw [h]; simp
  have hE : cE ∈ colset S := by rw [h]; simp
  exact ⟨cyo_neq cM hM (by simp only [Finset.mem_singleton]; decide),
    cyo_neq cE hE (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    cyo_neq cM hM (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    cyo_neq cS hS (by simp only [Finset.mem_singleton]; decide),
    cyo_neq cS hS (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    cyo_neq cS hS (by simp only [Finset.mem_singleton]; decide)⟩

theorem cyo_lSMES {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cS, cM, cE})
    (hc : ((pts S).filter fun y => cS ∈ colsAt S y ∨ cE ∈ colsAt S y).card = 1) (ho : o = cS) :
    lumiN S x o tb = (cE, x) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cyo_nSME h
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, n5, n6, ↓reduceIte]
  simp only [eq_true hc, eq_true ho, and_self, ↓reduceIte]

theorem cyo_lSMEo {S : Sp} {x : P} {o : Fin 3} {tb : Bool} (h : colset S = {cS, cM, cE})
    (ho : o ≠ cS) : lumiN S x o tb = (o, x) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cyo_nSME h
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, n5, n6, ↓reduceIte]
  simp only [ho, and_false, false_and, ↓reduceIte]

/-- A midpoint move from either endpoint ends in the core. -/
theorem cyc_core_stop {A B : P} (hAB : A ≠ B) (τ : ℝ) :
    CyCore A B (stopPoint A (cyM A B) τ 1) ∧ CyCore A B (stopPoint B (cyM A B) τ 1) := by
  have hd : 0 < dist A B := dist_pos.2 hAB
  have hf1 : cyFrac A B ≤ (dist A B)⁻¹ := min_le_left _ _
  have hf2 : cyFrac A B ≤ (2 : ℝ)⁻¹ := min_le_right _ _
  have hAm : ‖A - cyM A B‖ = dist A B / 2 := by
    rw [show A - cyM A B = (2 : ℝ)⁻¹ • (A - B) by simp only [cyM]; module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← dist_eq_norm]
    ring
  have hBm : ‖B - cyM A B‖ = dist A B / 2 := by
    rw [show B - cyM A B = (2 : ℝ)⁻¹ • (B - A) by simp only [cyM]; module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← dist_eq_norm, dist_comm]
    ring
  obtain ⟨μ, h0, -, he, hor⟩ := cyo_toward A (cyM A B) τ
  obtain ⟨ν, h0', -, he', hor'⟩ := cyo_toward B (cyM A B) τ
  rw [hAm] at hor
  rw [hBm] at hor'
  rw [he, he']
  exact ⟨(cyo_core_mem h0 (cyo_mu hd hf1 hf2 h0 hor)).1,
    (cyo_core_mem h0' (cyo_mu hd hf1 hf2 h0' hor')).2⟩

/-- The start of a clean midpoint cycle is in the S-to-M phase. -/
theorem cyc_init {n : ℕ} {A B : P} (hAB : A ≠ B) (g : NState n)
    (hpts : eventPoints g = {A, B}) (hS : CleanTwoS g) :
    (∀ i, CyC A B g i) ∧ CyN A B g := by
  have _h := hAB
  obtain ⟨-, hq⟩ := hS
  have hSE : cS ≠ cE := by decide
  have hSM : cS ≠ cM := by decide
  refine ⟨cyo_init_C hpts hq, ?_⟩
  refine ⟨fun i h1 => hSE ((hq i).1.symm.trans h1), ?_, ?_, ?_, ?_⟩
  · intro i τ cf r _ hph
    left
    have hst := (hq i).2.1
    simp only [Stationary, hph] at hst
    exact Prod.ext_iff.2 ⟨(hq i).2.2 τ cf r hph, hst.2⟩
  · intro i h1
    exact absurd ((hq i).1.symm.trans h1) hSM
  · intro i τ cf r h1 _
    exact absurd ((hq i).1.symm.trans h1) hSM
  · intro _
    have hA : A ∈ eventPoints g := by rw [hpts]; exact Finset.mem_insert_self _ _
    have hB : B ∈ eventPoints g := by
      rw [hpts]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [eventPoints, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    exact ⟨hA, hB⟩

/-- Legal outcomes in the S-to-M phase. -/
theorem cyc_outN {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n}
    (hC : ∀ i, CyC A B g i) (hN : CyN A B g) (i : Fin n) (b : Bool) (r : Fin 3 × P)
    (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    (g.lt i = cS → r = (cM, cyM A B) ∨
      (r = (cE, g.pos i) ∧ ∀ j, g.lt j = cS → g.pos j = g.pos i)) ∧
    (g.lt i = cM → ((∃ j, g.lt j = cS) ∧ r = (cM, g.pos i)) ∨
      ((∀ j, g.lt j ≠ cS) ∧ r = (cE, g.pos i))) := by
  have hcol := cyo_col hC
  unfold Out4 at h
  simp only [hcol, ↓reduceIte] at h
  subst h
  have hseg : ∀ z ∈ pts (eventSupport g), z ∈ segment ℝ A B := fun z hz => by
    obtain ⟨k, rfl⟩ := (elg_mem_pts g z).1 hz
    exact (hC k).seg
  have hsP : ∀ k, g.lt k = cS → g.pos k = A ∨ g.pos k = B := fun k hk => (hC k).sPos hk
  have hlt : ∀ k, g.lt k = cS ∨ g.lt k = cM := cyo_noE fun ⟨j, hj⟩ => hN.noE j hj
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · by_cases hMx : ∃ j, g.lt j = cM
    · have hcs := cyo_colset2 g cS cM ⟨i, hi⟩ hMx hlt
      rcases cyo_sfilt hAB hsP i hi with ⟨hn, hall⟩ | ⟨hn, ⟨a, -, ha2⟩, ⟨b, -, hb2⟩⟩
      · exact Or.inr ⟨cyo_lSM1S hcs hn hi, hall⟩
      · have hends := cyo_ends hAB ((elg_mem_pts g A).2 ⟨a, ha2⟩)
          ((elg_mem_pts g B).2 ⟨b, hb2⟩) hseg
        left
        rw [cyo_lSM2S hcs hn (cyo_hend hends hsP) hi, cyo_mid hAB hends]
    · have hall : ∀ j, g.lt j = cS := fun j => (hlt j).resolve_right fun h1 => hMx ⟨j, h1⟩
      have hcs := cyo_colset1 g cS ⟨i, hi⟩ hall
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hN.ends hall
      have hpts : pts (eventSupport g) = {A, B} := by
        ext y
        rw [elg_mem_pts, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩; exact hsP k (hall k)
        · rintro (h1 | h1)
          · exact ⟨a, ha.trans h1.symm⟩
          · exact ⟨b, hb.trans h1.symm⟩
      have hk2 : (pts (eventSupport g)).card = 2 := by rw [hpts]; exact Finset.card_pair hAB
      have hends := cyo_ends hAB ((elg_mem_pts g A).2 ⟨a, ha⟩) ((elg_mem_pts g B).2 ⟨b, hb⟩) hseg
      left
      rw [cyo_lS hcs hk2, cyo_mid hAB hends]
  · have hio : g.lt i ≠ cS := by rw [hi]; decide
    by_cases hSx : ∃ j, g.lt j = cS
    · obtain ⟨j0, hj0⟩ := hSx
      have hcs := cyo_colset2 g cS cM ⟨j0, hj0⟩ ⟨i, hi⟩ hlt
      left
      refine ⟨⟨j0, hj0⟩, ?_⟩
      rcases cyo_sfilt hAB hsP j0 hj0 with ⟨hn, -⟩ | ⟨hn, -, -⟩
      · rw [cyo_lSM1M hcs hn hio, hi]
      · rw [cyo_lSM2M hcs hn hio, hi]
    · have hall : ∀ j, g.lt j ≠ cS := fun j h1 => hSx ⟨j, h1⟩
      have hallM : ∀ j, g.lt j = cM := fun j => (hlt j).resolve_left (hall j)
      right
      exact ⟨hall, cyo_lM (cyo_colset1 g cM ⟨i, hi⟩ hallM)⟩

/-- Legal outcomes while gathering at the endpoint `X`. -/
theorem cyc_outG {n : ℕ} {A B X : P} (hAB : A ≠ B) {g : NState n}
    (hC : ∀ i, CyC A B g i) (hG : CyG A B X g) (i : Fin n) (b : Bool) (r : Fin 3 × P)
    (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    (g.lt i = cS → r = (cE, X) ∨ (r = (cS, X) ∧ ∀ j, g.lt j ≠ cM ∧ g.pos j = X)) ∧
    (g.lt i = cM → (r = (cE, X) ∧ g.pos i = X) ∨ r = (cM, X) ∨
      (r = (cM, g.pos i) ∧ ∃ j, g.lt j = cS)) ∧
    (g.lt i = cE → r = (cE, X)) := by
  have _h := hAB
  have hcol := cyo_col hC
  unfold Out4 at h
  simp only [hcol, ↓reduceIte] at h
  subst h
  have hXS := hG.sAt
  have hXE := hG.eAt
  have hSE : (∃ j, g.lt j = cS) ∨ ∃ j, g.lt j = cE := by
    obtain ⟨j, hj | ⟨hj, -⟩⟩ := hG.mark
    · exact Or.inr ⟨j, hj⟩
    · exact Or.inl ⟨j, hj⟩
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
  · have hx : g.pos i = X := hXS i hi
    by_cases hMx : ∃ j, g.lt j = cM
    · by_cases hEx : ∃ j, g.lt j = cE
      · left
        rw [cyo_lSMES (cyo_colset3 g ⟨i, hi⟩ hMx hEx) (cyo_seX hXS hXE i hi) hi, hx]
      · left
        rw [cyo_lSM1S (cyo_colset2 g cS cM ⟨i, hi⟩ hMx (cyo_noE hEx)) (cyo_num1 cS hXS i hi) hi,
          hx]
    · have hall := cyo_allX hXS hXE hMx
      right
      refine ⟨?_, fun j => ⟨fun h1 => hMx ⟨j, h1⟩, hall j⟩⟩
      rw [cyo_lk1 (cyo_card1 hall i) (cyo_noM_cs hMx i), hi, hx]
  · have hio : g.lt i ≠ cS := by rw [hi]; decide
    by_cases hSx : ∃ j, g.lt j = cS
    · obtain ⟨j0, hj0⟩ := hSx
      right; right
      refine ⟨?_, ⟨j0, hj0⟩⟩
      by_cases hEx : ∃ j, g.lt j = cE
      · rw [cyo_lSMEo (cyo_colset3 g ⟨j0, hj0⟩ ⟨i, hi⟩ hEx) hio, hi]
      · rw [cyo_lSM1M (cyo_colset2 g cS cM ⟨j0, hj0⟩ ⟨i, hi⟩ (cyo_noE hEx))
          (cyo_num1 cS hXS j0 hj0) hio, hi]
    · obtain ⟨j1, hj1⟩ := hSE.resolve_left hSx
      have hcs := cyo_colset2 g cM cE ⟨i, hi⟩ ⟨j1, hj1⟩ (cyo_noS hSx)
      have hn : num (eventSupport g) cE = 1 := cyo_num1 cE hXE j1 hj1
      have hpE : pE (eventSupport g) = X := cyo_pE1 hXE j1 hj1
      by_cases hk : 2 ≤ (pts (eventSupport g)).card
      · right; left
        by_cases hxX : g.pos i = X
        · rw [cyo_lME_at hcs hn hk (hxX.trans hpE.symm), hi, hxX]
        · rw [cyo_lME_far hcs hn hk (fun h1 => hxX (h1.trans hpE)), hi, hpE]
      · left
        have hxX : g.pos i = X := Finset.card_le_one.1 (by omega) _
          ((elg_mem_pts g _).2 ⟨i, rfl⟩) _ ((elg_mem_pts g _).2 ⟨j1, hXE j1 hj1⟩)
        refine ⟨?_, hxX⟩
        rw [cyo_lME1M hcs (fun h1 => hk h1.2) hi, hxX]
  · have hx : g.pos i = X := hXE i hi
    have hioS : g.lt i ≠ cS := by rw [hi]; decide
    have hioM : g.lt i ≠ cM := by rw [hi]; decide
    by_cases hMx : ∃ j, g.lt j = cM
    · by_cases hSx : ∃ j, g.lt j = cS
      · rw [cyo_lSMEo (cyo_colset3 g hSx hMx ⟨i, hi⟩) hioS, hi, hx]
      · have hcs := cyo_colset2 g cM cE hMx ⟨i, hi⟩ (cyo_noS hSx)
        have hn : num (eventSupport g) cE = 1 := cyo_num1 cE hXE i hi
        have hpE : pE (eventSupport g) = X := cyo_pE1 hXE i hi
        by_cases hk : 2 ≤ (pts (eventSupport g)).card
        · rw [cyo_lME_at hcs hn hk (hx.trans hpE.symm), hi, hx]
        · rw [cyo_lME1E hcs (fun h1 => hk h1.2) hioM, hi, hx]
    · rw [cyo_lk1 (cyo_card1 (cyo_allX hXS hXE hMx) i) (cyo_noM_cs hMx i), hi, hx]

/-- Legal outcomes in the M-to-E phase, before every robot is E. -/
theorem cyc_outE {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n}
    (hC : ∀ i, CyC A B g i) (hE : CyE A B g) (hne : ∃ j, g.lt j ≠ cE) (i : Fin n)
    (b : Bool) (r : Fin 3 × P) (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    (g.lt i = cE → r = (cE, g.pos i)) ∧
    (g.lt i = cM → r = (cE, g.pos i) ∨
      (r.1 = cM ∧ CyCore A B r.2 ∧ (∀ j, g.lt j = cE → g.pos j = r.2) ∧
        ∃ j, g.pos j ≠ r.2)) := by
  have _h := hAB
  have hcol := cyo_col hC
  unfold Out4 at h
  simp only [hcol, ↓reduceIte] at h
  subst h
  obtain ⟨j1, hj1⟩ := hne
  have hlt : ∀ k, g.lt k = cM ∨ g.lt k = cE := cyo_noS fun ⟨j, hj⟩ => hE.noS j hj
  have hj1M : g.lt j1 = cM := (hlt j1).resolve_right hj1
  have hcs := cyo_colset2 g cM cE ⟨j1, hj1M⟩ hE.someE hlt
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have hioM : g.lt i ≠ cM := by rw [hi]; decide
    by_cases hc : num (eventSupport g) cE = 1 ∧ 2 ≤ (pts (eventSupport g)).card
    · obtain ⟨p, hpE, hEp⟩ := cyo_E1 hc.1
      rw [cyo_lME_at hcs hc.1 hc.2 ((hEp i hi).trans hpE.symm), hi]
    · rw [cyo_lME1E hcs hc hioM, hi]
  · by_cases hc : num (eventSupport g) cE = 1 ∧ 2 ≤ (pts (eventSupport g)).card
    · obtain ⟨p, hpE, hEp⟩ := cyo_E1 hc.1
      obtain ⟨j0, hj0⟩ := hE.someE
      have hcore : CyCore A B p := by rw [← hEp j0 hj0]; exact hE.eCore j0 hj0
      right
      by_cases hxp : g.pos i = p
      · rw [cyo_lME_at hcs hc.1 hc.2 (hxp.trans hpE.symm), hi]
        refine ⟨rfl, ?_, fun j hj => (hEp j hj).trans hxp.symm, ?_⟩
        · show CyCore A B (g.pos i)
          rw [hxp]; exact hcore
        · show ∃ j, g.pos j ≠ g.pos i
          obtain ⟨a, ha, b, hb, hab⟩ :=
            Finset.one_lt_card.1 (show 1 < (pts (eventSupport g)).card by omega)
          obtain ⟨ka, rfl⟩ := (elg_mem_pts g a).1 ha
          obtain ⟨kb, rfl⟩ := (elg_mem_pts g b).1 hb
          by_cases hka : g.pos ka = g.pos i
          · exact ⟨kb, fun h1 => hab (hka.trans h1.symm)⟩
          · exact ⟨ka, hka⟩
      · rw [cyo_lME_far hcs hc.1 hc.2 (fun h1 => hxp (h1.trans hpE)), hi, hpE]
        exact ⟨rfl, hcore, hEp, i, hxp⟩
    · left
      rw [cyo_lME1M hcs hc hi]

end MobilityMatters.Survey.Gathering.NakaiN
