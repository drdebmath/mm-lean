module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCentralHalfCoRadialTurns

@[expose] public section

/-!
# ASYNC uniform circle formation: Co-radial continuation after the Half-disk exit

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 p. 19 (Regular sets lie on SEC) | `centralHalfExit_not_regular` | PROVED |
| Flocchini2017Uniform, Lemmas 5.3.5–5.3.6, pp. 59–63 | `centralHalf_handoff_coRadial` | PROVED (radial prefix and turn suffix from `AsyncCircleCentralHalfCoRadialTurns`) |

The antipodal SEC anchors force a Regular configuration outside the Half-disk
class to have the same centre as its circumscribed circle.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- If `S` contains two antipodal SEC anchors `a`, `b`, is not a Half-disk and is Regular, then every point of `S` lies on the SEC. The Regular centre must coincide with the SEC centre: otherwise the offset direction would put `S` in a closed half-plane through the SEC centre. -/
private theorem centralHalf_regular_onSEC_of_antipodal {S : Finset P} {a b : P}
    (ha : a ∈ S) (hb : b ∈ S) (hA : Antipodal S a b)
    (hH : ¬ IsHalfDisk S) (h : IsRegular S) : ∀ q ∈ S, OnSEC S q := by
  obtain ⟨o, ρ, φ, hρ, hpoly⟩ := h
  have hdist (x : P) (hx : x ∈ S) : dist x o = ρ := by
    rw [hpoly] at hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, polyVertex, WithLp.ofLp_add, Pi.add_apply,
      add_sub_cancel_left, Matrix.cons_val_zero, Matrix.cons_val_one]
    have htrig := Real.sin_sq_add_cos_sq (φ + 2 * Real.pi * j / S.card)
    conv_rhs => rw [← Real.sqrt_sq hρ.le]
    congr 1
    linear_combination ρ ^ 2 * htrig
  set c := center S
  set d := o - c
  obtain ⟨haSEC, hbSEC, hab⟩ := hA
  change dist a c = radius S at haSEC
  change dist b c = radius S at hbSEC
  change a - c = -(b - c) at hab
  have hsq (x : P) (hx : x ∈ S) :
      ρ ^ 2 = dist x c ^ 2 - 2 * dot d (x - c) + dot d d := by
    have he : c + (1 : ℝ) • d = o := by simp [d]
    have h1 := chg_dist_sq x c d 1
    rw [he, hdist x hx] at h1
    linarith
  have hadd : dot d (a - c) + dot d (b - c) = 0 := by
    rw [← chg_dot_add, hab, neg_add_cancel]
    simp [dot]
  have hsqA := hsq a ha
  have hsqB := hsq b hb
  rw [haSEC] at hsqA
  rw [hbSEC] at hsqB
  have hident : ρ ^ 2 = radius S ^ 2 + dot d d := by
    linarith only [hsqA, hsqB, hadd]
  have hsed := isSED_center (show S.Nonempty from ⟨a, ha⟩)
  have hside (x : P) (hx : x ∈ S) : dot d (x - c) ≤ 0 := by
    have hc := hsed.1 x hx
    have hs := hsq x hx
    have hle : dist x c ^ 2 ≤ radius S ^ 2 := by
      gcongr
    linarith only [hident, hle, hs]
  have hd : d = 0 := by
    by_contra hd
    let v : P := !₂[d.ofLp 1, -d.ofLp 0]
    have hv : v ≠ 0 := by
      intro he
      apply hd
      have h0 := congrArg (fun z : P => z.ofLp 0) he
      have h1 := congrArg (fun z : P => z.ofLp 1) he
      ext i
      fin_cases i
      · simpa [v] using h1
      · simpa [v] using h0
    apply hH
    refine ⟨v, hv, fun x hx => ?_⟩
    change cross v (x - c) ≤ 0
    have he (z : P) : cross v z = dot d z := by
      simp [v, cross, dot]
      ring
    rw [he]
    exact hside x hx
  have ho : o = c := sub_eq_zero.mp hd
  have he : ρ = radius S := by rw [← hdist a ha, ho, haSEC]
  intro q hq
  exact (show dist q c = radius S by rw [← ho, hdist q hq, he])

/-- A first Half-disk exit has a robot in `SED/3` and a positive radius, so it is not Regular. -/
theorem centralHalfExit_not_regular {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (u : ℕ)
    (hI : Function.Injective (r.posAt u)) (h : CentralHalfExit r path u) :
    ¬ IsRegular (cfgAt r u) := by
  have _hn := hn
  have _hI := hI
  intro hreg
  obtain ⟨hh, _, hR, ⟨k, hk⟩, _, _, a, b, s, hab, _⟩ := h
  have hmem (i : Fin n) : r.posAt u i ∈ cfgAt r u :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hsec := centralHalf_regular_onSEC_of_antipodal (hmem a) (hmem b) hab hh hreg _ (hmem k)
  change dist (r.posAt u k) (center (cfgAt r u)) ≤ radius (cfgAt r u) / 3 at hk
  change dist (r.posAt u k) (center (cfgAt r u)) = radius (cfgAt r u) at hsec
  linarith

/-- The Co-radial case of the continuation from the first Half-disk exit (Lemma 5.3.5 with the
one possible unstarted Half-disk turn on the former principal line). -/
theorem centralHalf_handoff_coRadial {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path)
    (start t : ℕ) (hst : start ≤ t)
    (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hstart : CentralHalfExit r path start) (hco : IsCoRadial (cfgAt r start)) :
    centralHalfSafe r path t ∨ ∃ u ≤ t, centralHalfEntry r path u := by
  rcases centralHalf_coRadial_radial_prefix hn r path laws start t hst hD hstart hco
      centralHalf_regular_onSEC_of_antipodal with hsafe | hentry | ⟨u, _, hut, hready⟩
  · exact Or.inl hsafe
  · exact Or.inr hentry
  · exact centralHalf_coRadial_turn_suffix hn r path laws u t hut hD hready
      centralHalf_regular_onSEC_of_antipodal

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

