module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CexStoppointSelf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Central procedure hands off (Lemma 5.3.6, first paragraph of the proof, p. 61)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-63. Subtask of hub #1230.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 61, time t1 | `central_exit` | PROVED |
| procedure Central: a free ray exists on `SEC/3` | `cex_exists_dir` | PROVED |
| `SED` unchanged when the centre robot moves inside the disk | `cex_sed_swap` | PROVED |

**Proof.** While no robot has changed position, every *Look* sees the start set (Central, not
Regular or Pre-regular), so Algorithm UCF runs procedure Central: the other robots are commanded to
stay, the robot at the centre to a point `D` of `SEC/3` on a ray with no other robot, and its
non-rigid stop (`delta = 1`) lies on the segment from the centre to `D`, off the centre. Fairness
(`pc_look_after`, `pc_arrives`) makes some position change; at the first change only the centre robot
has moved, to a point `y` of that segment. `SED` is unchanged (`cex_sed_swap`), so the centre is free
(not Central), and the mover is frozen or on an `EarlyRadial` leg towards `q = D`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-! ## Helpers -/

/-- A robot whose target is its own position stops at that position, for every stop parameter `τ` and `δ`. -/
theorem cex_stopPoint_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  exact MobilityMatters.Survey.UniformCircleFormation.Shared.stopPoint_self_shared p τ δ

/-- With rigid parameter `δ = 1`, a stop point towards a target `D ≠ p` is never the start `p`: the robot always moves at least a little. -/
theorem cex_stopPoint_ne {p D : P} (hD : D ≠ p) (τ : ℝ) : stopPoint p D τ 1 ≠ p := by
  unfold stopPoint
  split_ifs with h1 h2 h3
  · exact hD
  · intro h
    have h' : τ • (D - p) = 0 := by
      calc τ • (D - p) = (p + τ • (D - p)) - p := by abel
        _ = 0 := by rw [h, sub_self]
    rcases smul_eq_zero.1 h' with h0 | h0
    · have := h2.2
      rw [h0, zero_mul] at this
      linarith
    · exact hD (sub_eq_zero.1 h0)
  · intro h
    have h' : (1 / dist p D) • (D - p) = 0 := by
      calc (1 / dist p D) • (D - p) = (p + (1 / dist p D) • (D - p)) - p := by abel
        _ = 0 := by rw [h, sub_self]
    have hd : 0 < dist p D := lt_of_lt_of_le one_pos h3.2
    rcases smul_eq_zero.1 h' with h0 | h0
    · exact (one_div_pos.2 hd).ne' h0
    · exact hD (sub_eq_zero.1 h0)
  · exact hD

/-- A point `y` of the segment from `c` to `p` satisfies `y - c = s • (p - c)` for some `s` with `0 ≤ s ≤ 1`. -/
theorem cex_seg {c p y : P} (h : y ∈ segment ℝ c p) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ y - c = s • (p - c) := by
  obtain ⟨a, b, ha, hb, hab, hy⟩ := h
  refine ⟨b, hb, by linarith, ?_⟩
  obtain rfl : a = 1 - b := by linarith
  rw [← hy]
  module

/-- Two points different from `c` whose vectors from `c` lie on the same ray have the same argument about `c`. -/
theorem cex_arg_of_sameRay {c p q : P} (hp : p ≠ c) (hq : q ≠ c)
    (h : SameRay ℝ (p - c) (q - c)) : argAt c p = argAt c q := by
  obtain ⟨r, hr, hrq⟩ := h.exists_pos_left (sub_ne_zero.2 hp) (sub_ne_zero.2 hq)
  unfold argAt
  rw [← hrq]
  have hz : (⟨(r • (p - c)).ofLp 0, (r • (p - c)).ofLp 1⟩ : ℂ) =
      (r : ℂ) * ⟨(p - c).ofLp 0, (p - c).ofLp 1⟩ := by
    apply Complex.ext <;> simp
  rw [hz, Complex.arg_real_mul _ hr]

/-- A smallest enclosing disk with positive radius keeps its centre and radius when the point at
the centre is replaced by points inside the disk (the boundary points are kept). -/
theorem cex_sed_swap {S T : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) (hρ : 0 < ρ)
    (hT : ∀ x ∈ T, dist x c ≤ ρ) (hsub : ∀ x ∈ S, x ≠ c → x ∈ T) (hTne : T.Nonempty) :
    IsSED T c ρ := by
  refine ⟨hT, fun c' ρ' hcov => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨x0, hx0⟩ := hTne
  have hρ'0 : 0 ≤ ρ' := le_trans dist_nonneg (hcov x0 hx0)
  obtain ⟨K, hK⟩ : ∃ K, K = dist c c' + ρ - ρ' := ⟨_, rfl⟩
  have hKpos : 0 < K := by have := dist_nonneg (x := c) (y := c'); linarith
  obtain ⟨l, hl⟩ : ∃ l, l = ρ / (K + ρ) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact div_pos hρ (by linarith)
  have hl1 : l < 1 := by rw [hl]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hlK : l * K ≤ ρ := by
    rw [hl, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have key := h.2 (c + l • (c' - c)) ((1 - l) * ρ + l * ρ') (fun x hx => ?_)
  · nlinarith [mul_pos hl0 (sub_pos.2 hlt)]
  by_cases hxc : x = c
  · rw [hxc, dist_eq_norm, show c - (c + l • (c' - c)) = -(l • (c' - c)) by abel, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos hl0, ← dist_eq_norm, dist_comm]
    have : l * K = l * dist c c' + l * ρ - l * ρ' := by rw [hK]; ring
    nlinarith
  · have h1 := h.1 x hx
    have h2 := hcov x (hsub x hx hxc)
    have h1l : 0 < 1 - l := by linarith
    rw [dist_eq_norm, show x - (c + l • (c' - c)) = (1 - l) • (x - c) + l • (x - c') by module]
    calc ‖(1 - l) • (x - c) + l • (x - c')‖ ≤ ‖(1 - l) • (x - c)‖ + ‖l • (x - c')‖ :=
          norm_add_le _ _
      _ = (1 - l) * dist x c + l * dist x c' := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1l,
          abs_of_pos hl0, dist_eq_norm, dist_eq_norm]
      _ ≤ (1 - l) * ρ + l * ρ' := by nlinarith

/-- Finitely many robots leave a free ray from `c` at every distance. -/
theorem cex_exists_dir (S : Finset P) (c : P) {a : ℝ} (ha : 0 < a) :
    ∃ D : P, dist D c = a ∧ ∀ z ∈ S, z ≠ c → ¬ SameRay ℝ (D - c) (z - c) := by
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (S.image fun z : P => (z - c).ofLp 1 / (z - c).ofLp 0)
  obtain ⟨v, hv⟩ : ∃ v : P, v = !₂[1, s] := ⟨_, rfl⟩
  have hv0 : v.ofLp 0 = 1 := by rw [hv]; simp
  have hv1 : v.ofLp 1 = s := by rw [hv]; simp
  have hvne : v ≠ 0 := by
    intro h
    have := congrArg (fun w : P => w.ofLp 0) h
    simp only [hv0] at this
    simp at this
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hvne
  have hk : 0 < a / ‖v‖ := div_pos ha hn
  refine ⟨c + (a / ‖v‖) • v, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
      div_mul_cancel₀ _ hn.ne']
  · intro z hz hzc hray
    rw [add_sub_cancel_left] at hray
    obtain ⟨r, hr, hrz⟩ := hray.exists_pos_left (smul_ne_zero hk.ne' hvne) (sub_ne_zero.2 hzc)
    have h0 := congrArg (fun w : P => w.ofLp 0) hrz
    have h1 := congrArg (fun w : P => w.ofLp 1) hrz
    simp only [PiLp.smul_apply, smul_eq_mul, hv0, hv1, mul_one] at h0 h1
    apply hs
    refine Finset.mem_image.2 ⟨z, hz, ?_⟩
    simp only
    rw [← h0, ← h1]
    have : r * (a / ‖v‖) ≠ 0 := (mul_pos hr hk).ne'
    field_simp

/-- A free target of the robot at the centre: on `SEC/3`, on a ray of no other robot. -/
def cexGood (S : Finset P) (c : P) (ρ : ℝ) (D : P) : Prop :=
  dist D c = ρ / 3 ∧ ∀ z ∈ S, z ≠ c → ¬ SameRay ℝ (D - c) (z - c)

/-- Lemma 5.3.6, Central part (p. 61). From a frozen Central configuration that is not Regular or
Pre-regular, only the robot at the centre moves (procedure Central), radially towards a point of
`SEC/3` on a ray with no other robot. At the first time `t1` the configuration is not Central,
every robot is frozen or on a radial `EarlyRadial` leg. -/
theorem central_exit {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t0 : ℕ} (hz : FrozenAt r t0)
    (hc : IsCentral (cfgAt r t0)) (hreg : ¬ IsRegular (cfgAt r t0))
    (hpre : ¬ IsPreRegular (cfgAt r t0)) :
    ∃ t1, t0 ≤ t1 ∧ ¬ IsCentral (cfgAt r t1) ∧
      ∀ i, pcPend r t1 i = r.posAt t1 i ∨
        (EarlyRadial (cfgAt r t1) (r.posAt t1 i) (pcPend r t1 i) ∧
          SameRay ℝ (pcPend r t1 i - center (cfgAt r t1)) (r.posAt t1 i - center (cfgAt r t1))) := by
  classical
  have hne0 : (cfgAt r t0).Nonempty :=
    ⟨_, Finset.mem_image_of_mem (r.posAt t0) (Finset.mem_univ ⟨0, by omega⟩)⟩
  have hsed := isSED_center hne0
  obtain ⟨c, hcdef⟩ : ∃ c, center (cfgAt r t0) = c := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, radius (cfgAt r t0) = ρ := ⟨_, rfl⟩
  rw [hcdef, hρdef] at hsed
  have hρ : 0 < ρ := by
    rw [← hρdef]
    exact radius_pos (Finset.mem_image_of_mem (r.posAt t0) (Finset.mem_univ ⟨0, by omega⟩))
      (Finset.mem_image_of_mem (r.posAt t0) (Finset.mem_univ ⟨1, by omega⟩))
      (fun h => absurd (hI t0 h) (by simp [Fin.ext_iff]))
  have hc' : c ∈ cfgAt r t0 := by rw [← hcdef]; exact hc
  obtain ⟨m, -, hm⟩ := Finset.mem_image.1 hc'
  have hne_c : ∀ i, i ≠ m → r.posAt t0 i ≠ c := fun i hi h => hi (hI t0 (h.trans hm.symm))
  obtain ⟨D0, hD0d, hD0r⟩ := cex_exists_dir (cfgAt r t0) c (a := ρ / 3) (by positivity)
  -- Algorithm UCF on the start configuration: procedure Central
  have hstep : ∀ x, genStep W Fs Cr (cfgAt r t0) x = centralDest (cfgAt r t0) x := by
    intro x
    unfold genStep
    rw [ite_eq_right hreg, ite_eq_right hpre, ite_eq_left hc]
  have hgen_other : ∀ x, x ≠ c → genDest W Fs Cr (cfgAt r t0) x = {x} := by
    intro x hx
    rw [genDest, hstep, centralDest, ite_eq_right (by rw [hcdef]; exact hx), orStay,
      ite_eq_left (Set.singleton_nonempty x)]
  have hgen_c : ∀ D ∈ genDest W Fs Cr (cfgAt r t0) c, cexGood (cfgAt r t0) c ρ D := by
    have hcd : centralDest (cfgAt r t0) c = {y | OnSEC3 (cfgAt r t0) y ∧ ∀ z ∈ cfgAt r t0,
        z ≠ c → ¬ SameRay ℝ (y - center (cfgAt r t0)) (z - center (cfgAt r t0))} := by
      rw [centralDest, ite_eq_left hcdef.symm]
    have hnon : (centralDest (cfgAt r t0) c).Nonempty := by
      refine ⟨D0, ?_⟩
      rw [hcd]
      refine ⟨?_, ?_⟩
      · show dist D0 (center (cfgAt r t0)) = radius (cfgAt r t0) / 3
        rw [hcdef, hρdef]; exact hD0d
      · rw [hcdef]; exact hD0r
    intro D hD
    rw [genDest, hstep, orStay, ite_eq_left hnon, hcd] at hD
    obtain ⟨h1, h2⟩ := hD
    refine ⟨?_, ?_⟩
    · have : dist D (center (cfgAt r t0)) = radius (cfgAt r t0) / 3 := h1
      rwa [hcdef, hρdef] at this
    · rw [hcdef] at h2; exact h2
  have hcfg : ∀ t, r.posAt t = r.posAt t0 → cfgAt r t = cfgAt r t0 := by
    intro t h; unfold cfgAt; rw [h]
  -- one Look while the configuration is the start configuration
  have hlook : ∀ t k, r.posAt t = r.posAt t0 → (r.state t).phase k = .idle →
      r.ev t = .look k →
      r.posAt (t + 1) k = r.posAt t0 k ∧ (r.state (t + 1)).phase k ≠ .idle ∧
      (k ≠ m → pcPend r (t + 1) k = r.posAt t0 k) ∧
      (k = m → ∃ D, cexGood (cfgAt r t0) c ρ D ∧
        pcPend r (t + 1) k ∈ segment ℝ c D ∧ pcPend r (t + 1) k ≠ c) := by
    intro t k hpos hid hev
    obtain ⟨hp1, hph, D, hD, τ, hpend⟩ := pc_look hT r t k hid hev
    rw [hcfg t hpos, hpos] at hD
    rw [hpos] at hp1 hpend
    refine ⟨hp1, hph, fun hk => ?_, fun hk => ?_⟩
    · rw [hgen_other _ (hne_c k hk)] at hD
      rw [hpend, Set.mem_singleton_iff.1 hD, cex_stopPoint_self]
    · subst hk
      rw [hm] at hD hpend
      have hg := hgen_c D hD
      have hDc : D ≠ c := by
        intro h; have h1 := hg.1; rw [h, dist_self] at h1; linarith
      refine ⟨D, hg, ?_, ?_⟩
      · rw [hpend]; exact stopPoint_mem_segment _ _ _ _
      · rw [hpend]; exact cex_stopPoint_ne hDc τ
  -- the other robots stay
  have hrobot : ∀ t k, r.posAt t = r.posAt t0 → (k ≠ m → pcPend r t k = r.posAt t0 k) →
      k ≠ m → pcPend r (t + 1) k = r.posAt t0 k ∧ r.posAt (t + 1) k = r.posAt t0 k := by
    intro t k hpos hk0 hk
    by_cases he : r.ev t = .look k ∧ (r.state t).phase k = .idle
    · obtain ⟨hp1, -, h3, -⟩ := hlook t k hpos he.2 he.1
      exact ⟨h3 hk, hp1⟩
    · obtain ⟨h1, h2⟩ := pc_other r t k he
      rw [hk0 hk, hpos, segment_same] at h2
      exact ⟨h1.trans (hk0 hk), Set.mem_singleton_iff.1 h2⟩
  -- the robot at the centre keeps a radial pending move
  have hmover : ∀ t, r.posAt t = r.posAt t0 →
      (pcPend r t m = c ∨ ∃ D, cexGood (cfgAt r t0) c ρ D ∧
        pcPend r t m ∈ segment ℝ c D ∧ pcPend r t m ≠ c) →
      (pcPend r (t + 1) m = c ∨ ∃ D, cexGood (cfgAt r t0) c ρ D ∧
        pcPend r (t + 1) m ∈ segment ℝ c D ∧ pcPend r (t + 1) m ≠ c) := by
    intro t hpos hinv
    by_cases he : r.ev t = .look m ∧ (r.state t).phase m = .idle
    · exact Or.inr ((hlook t m hpos he.2 he.1).2.2.2 rfl)
    · rw [(pc_other r t m he).1]; exact hinv
  have hall : ∀ d, (∀ s, t0 ≤ s → s ≤ t0 + d → r.posAt s = r.posAt t0) →
      (∀ i, i ≠ m → pcPend r (t0 + d) i = r.posAt t0 i) ∧
      (pcPend r (t0 + d) m = c ∨ ∃ D, cexGood (cfgAt r t0) c ρ D ∧
        pcPend r (t0 + d) m ∈ segment ℝ c D ∧ pcPend r (t0 + d) m ≠ c) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hfz := (pc_frozen_iff r t0).1 hz
      refine ⟨fun i _ => by simpa using hfz i, Or.inl ?_⟩
      simpa [hm] using hfz m
    | succ d ih =>
      intro hconst
      obtain ⟨h1, h2⟩ := ih (fun s hs1 hs2 => hconst s hs1 (by omega))
      have hpos := hconst (t0 + d) (by omega) (by omega)
      rw [show t0 + (d + 1) = t0 + d + 1 by omega]
      exact ⟨fun i hi => (hrobot (t0 + d) i hpos (h1 i) hi).1, hmover (t0 + d) hpos h2⟩
  -- the robot at the centre eventually moves
  have hex : ∃ t, t0 ≤ t ∧ r.posAt t ≠ r.posAt t0 := by
    by_contra hno
    push Not at hno
    obtain ⟨L, hL, hev, hid⟩ := pc_look_after r hF m t0
    obtain ⟨-, hph, -, h4⟩ := hlook L m (hno L hL) hid hev
    obtain ⟨D, -, -, hne⟩ := h4 rfl
    obtain ⟨c', hc'', hpos⟩ := pc_arrives r hF L m hph
    rw [hno (c' + 1) (by omega), hm] at hpos
    exact hne hpos.symm
  obtain ⟨ht1, hne1⟩ := Nat.find_spec hex
  have hmin : ∀ s, t0 ≤ s → s < Nat.find hex → r.posAt s = r.posAt t0 := by
    intro s h1 h2
    by_contra h
    exact Nat.find_min hex h2 ⟨h1, h⟩
  have ht0lt : t0 ≠ Nat.find hex := fun h => hne1 (by rw [← h])
  obtain ⟨d, hd⟩ : ∃ d, Nat.find hex = t0 + d + 1 := ⟨Nat.find hex - t0 - 1, by omega⟩
  rw [hd] at hne1 hmin
  have hpos' : r.posAt (t0 + d) = r.posAt t0 := hmin (t0 + d) (by omega) (by omega)
  obtain ⟨hI1, hM1⟩ := hall d (fun s hs1 hs2 => hmin s hs1 (by omega))
  have hoth : ∀ k, k ≠ m →
      pcPend r (t0 + d + 1) k = r.posAt t0 k ∧ r.posAt (t0 + d + 1) k = r.posAt t0 k :=
    fun k hk => hrobot (t0 + d) k hpos' (hI1 k) hk
  have hy_ne : r.posAt (t0 + d + 1) m ≠ c := by
    intro h
    apply hne1
    funext k
    by_cases hk : k = m
    · rw [hk, h, hm]
    · exact (hoth k hk).2
  have hnl : ¬ (r.ev (t0 + d) = .look m ∧ (r.state (t0 + d)).phase m = .idle) := by
    intro he
    exact hy_ne ((hlook (t0 + d) m hpos' he.2 he.1).1.trans hm)
  obtain ⟨hpend1, hyseg⟩ := pc_other r (t0 + d) m hnl
  rw [hpos', hm] at hyseg
  obtain ⟨D, ⟨hDd, hDr⟩, hpD, hpc⟩ : ∃ D, cexGood (cfgAt r t0) c ρ D ∧
      pcPend r (t0 + d) m ∈ segment ℝ c D ∧ pcPend r (t0 + d) m ≠ c := by
    rcases hM1 with h | h
    · rw [h, segment_same] at hyseg
      exact absurd (Set.mem_singleton_iff.1 hyseg) hy_ne
    · exact h
  -- name the mover's position and pending end
  obtain ⟨y, hydef⟩ : ∃ y, r.posAt (t0 + d + 1) m = y := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p, pcPend r (t0 + d) m = p := ⟨_, rfl⟩
  rw [hydef] at hy_ne hyseg
  rw [hpdef] at hyseg hpD hpc hpend1
  have hDc : D ≠ c := by intro h; rw [h, dist_self] at hDd; linarith
  obtain ⟨s', hs'0, hs'1, hys⟩ := cex_seg hyseg
  obtain ⟨u, hu0, hu1, hpu⟩ := cex_seg hpD
  have hyc : y - c = (s' * u) • (D - c) := by rw [hys, hpu, smul_smul]
  have hDn : ‖D - c‖ = ρ / 3 := by rw [← dist_eq_norm]; exact hDd
  have hdy : dist y c = s' * u * (ρ / 3) := by
    rw [dist_eq_norm, hyc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs'0 hu0), hDn]
  have hsu : 0 < s' * u := by
    refine lt_of_le_of_ne (mul_nonneg hs'0 hu0) (fun h => hy_ne ?_)
    rw [← sub_eq_zero, hyc, ← h, zero_smul]
  have hupos : 0 < u := by
    rcases hu0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hsu; exact absurd hsu (lt_irrefl 0)
  -- the configuration after the first move
  have hymem : y ∈ cfgAt r (t0 + d + 1) := by
    rw [← hydef]; exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
  have hmem1 : ∀ z ∈ cfgAt r (t0 + d + 1), z = y ∨ (z ∈ cfgAt r t0 ∧ z ≠ c) := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    by_cases hi : i = m
    · left; rw [hi, hydef]
    · right
      rw [(hoth i hi).2]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hne_c i hi⟩
  have hsub : ∀ x ∈ cfgAt r t0, x ≠ c → x ∈ cfgAt r (t0 + d + 1) := by
    intro x hx hxc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have hi : i ≠ m := fun h => hxc (by rw [h, hm])
    rw [← (hoth i hi).2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hsed1 : IsSED (cfgAt r (t0 + d + 1)) c ρ := by
    refine cex_sed_swap hsed hρ (fun x hx => ?_) hsub ⟨y, hymem⟩
    rcases hmem1 x hx with h | ⟨h, -⟩
    · rw [h, hdy]
      have : s' * u ≤ 1 := by nlinarith
      nlinarith
    · exact hsed.1 x h
  obtain ⟨hc1, hr1⟩ := isSED_unique (isSED_center ⟨y, hymem⟩) hsed1
  refine ⟨t0 + d + 1, by omega, ?_, ?_⟩
  · unfold IsCentral
    rw [hc1]
    intro hcm
    rcases hmem1 c hcm with h | ⟨-, h⟩
    · exact hy_ne h.symm
    · exact h rfl
  intro i
  by_cases hi : i = m
  swap
  · left; rw [(hoth i hi).1, (hoth i hi).2]
  subst hi
  rw [hydef, hpend1]
  by_cases hpy : p = y
  · left; exact hpy
  right
  unfold EarlyRadial InInt3 OnSEC3
  rw [hc1, hr1]
  have hs'lt : s' < 1 := by
    rcases hs'1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hpy
      have : y - c = p - c := by rw [hys, h, one_smul]
      exact (sub_left_inj.1 this).symm
  have hslt : s' * u < 1 := by nlinarith
  refine ⟨⟨hy_ne, ?_, D, hDd, ?_, Or.inl ?_⟩, ?_⟩
  · rw [hdy]
    nlinarith
  · -- the pending end lies between the mover and its target
    obtain ⟨v, hv⟩ : ∃ v, D - c = v := ⟨_, rfl⟩
    have hy' : y = c + (s' * u) • v := by rw [← hv, ← hyc]; abel
    have hp' : p = c + u • v := by rw [← hv, ← hpu]; abel
    have hD' : D = c + v := by rw [← hv]; abel
    have h1s : 1 - s' * u ≠ 0 := by linarith
    refine ⟨(1 - u) / (1 - s' * u), (u - s' * u) / (1 - s' * u),
      div_nonneg (by linarith) (by linarith), div_nonneg (by nlinarith) (by linarith), ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq h1s]; ring
    · have e1 : (1 - u) / (1 - s' * u) + (u - s' * u) / (1 - s' * u) = 1 := by
        rw [← add_div, div_eq_one_iff_eq h1s]; ring
      have e2 : (1 - u) / (1 - s' * u) * (s' * u) + (u - s' * u) / (1 - s' * u) = u := by
        rw [div_mul_eq_mul_div, ← add_div, div_eq_iff h1s]; ring
      rw [hy', hD', hp']
      calc ((1 - u) / (1 - s' * u)) • (c + (s' * u) • v) + ((u - s' * u) / (1 - s' * u)) • (c + v)
          = ((1 - u) / (1 - s' * u) + (u - s' * u) / (1 - s' * u)) • c +
            ((1 - u) / (1 - s' * u) * (s' * u) + (u - s' * u) / (1 - s' * u)) • v := by module
        _ = c + u • v := by rw [e1, e2, one_smul]
  · -- the target is on the mover's own ray, which holds no other robot
    have hargyD : argAt c y = argAt c D := by
      refine cex_arg_of_sameRay hy_ne hDc ?_
      rw [hyc]; exact SameRay.sameRay_nonneg_smul_left _ hsu.le
    have hcw0 : cw c y D = 0 := by
      unfold cw; rw [hargyD, sub_self]; exact ucf_tm_nonneg le_rfl Real.two_pi_pos
    intro e he
    obtain ⟨hey, heS⟩ := Finset.mem_erase.1 he
    rcases hmem1 e heS with h | ⟨heS0, hec⟩
    · exact absurd h hey
    rw [hcw0]
    refine lt_of_le_of_ne (toIcoMod_mem_Ico Real.two_pi_pos 0 (argAt c y - argAt c e)).1
      (fun h0 => ?_)
    have harg := ucf_cw_eq_zero h0.symm
    exact hDr e heS0 hec (ucf_sameRay_of_arg (hargyD.symm.trans harg))
  · rw [hpu, hyc]
    exact Or.inr (Or.inr ⟨s' * u, u, hsu, hupos, by rw [smul_smul, smul_smul]; congr 1; ring⟩)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
