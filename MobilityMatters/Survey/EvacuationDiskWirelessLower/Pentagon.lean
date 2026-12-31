module

public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Abstract
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# Inscribed regular pentagons and the finite core of Lemma 6 for three robots

Lemma file (hub task 586): the generic pentagon helpers of the row file
`Survey/Evacuation/Rows/DiskThreeWireless.lean` (hub task 433), moved here unchanged so that
the row file holds only the model-specific part.  Source: [Czyzowicz2014Evacuating] Lemma 6
(Appendix B p. 14) with `k = 3`, used for Theorem 7 p. 8.

| Source | Lean name | Status |
|---|---|---|
| diagonal of the regular pentagon inscribed in the unit circle, `2 sin (2π/5)` | `diag`, `diag_gt` | PROVED |
| `cos (2π q / 5) = -(1 + √5)/4`, `q ∈ {±2, ±3}` | `cos_two_pi_fifth` | PROVED |
| non-adjacent vertices of an inscribed pentagon of the `5N`-grid are a diagonal apart | `gridPt_pentagon` | PROVED |
| three of five pentagon vertices contain two non-adjacent ones | `three_of_five` | PROVED |
| [Czyzowicz2014Evacuating] Lemma 6, `k ≤ 3`, finite form: `T > 1 + x + diag` | `key_three` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.EvacuationDiskWirelessLower.Pentagon

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The diagonal of the regular pentagon inscribed in the unit circle, `2 sin (2π/5)`. -/
noncomputable def diag : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 2)

/-- `cos (2π q / 5) = -(1 + √5)/4` for `q ∈ {±2, ±3}`. -/
theorem cos_two_pi_fifth (q : ℤ) (hq : q = 2 ∨ q = -2 ∨ q = 3 ∨ q = -3) :
    Real.cos (2 * Real.pi * q / 5) = -((1 + Real.sqrt 5) / 4) := by
  have h1 : Real.cos (4 * Real.pi / 5) = -((1 + Real.sqrt 5) / 4) := by
    have : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_five]
  have h2 : Real.cos (6 * Real.pi / 5) = -((1 + Real.sqrt 5) / 4) := by
    have : 6 * Real.pi / 5 = Real.pi / 5 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_five]
  rcases hq with rfl | rfl | rfl | rfl
  · have : 2 * Real.pi * ((2 : ℤ) : ℝ) / 5 = 4 * Real.pi / 5 := by push_cast; ring
    rw [this, h1]
  · have : 2 * Real.pi * ((-2 : ℤ) : ℝ) / 5 = -(4 * Real.pi / 5) := by push_cast; ring
    rw [this, Real.cos_neg, h1]
  · have : 2 * Real.pi * ((3 : ℤ) : ℝ) / 5 = 6 * Real.pi / 5 := by push_cast; ring
    rw [this, h2]
  · have : 2 * Real.pi * ((-3 : ℤ) : ℝ) / 5 = -(6 * Real.pi / 5) := by push_cast; ring
    rw [this, Real.cos_neg, h2]

/-- Two indices of `range (5N)` with the same residue mod `N` whose quotients differ by
`2` or `3` are non-adjacent vertices of one inscribed regular pentagon: their distance is
the diagonal. -/
theorem gridPt_pentagon {N l₁ l₂ : ℕ} (hN : 0 < N) (hmod : l₁ % N = l₂ % N)
    (hq : ((l₁ / N : ℕ) : ℤ) - ((l₂ / N : ℕ) : ℤ) = 2 ∨
      ((l₁ / N : ℕ) : ℤ) - ((l₂ / N : ℕ) : ℤ) = -2 ∨
      ((l₁ / N : ℕ) : ℤ) - ((l₂ / N : ℕ) : ℤ) = 3 ∨
      ((l₁ / N : ℕ) : ℤ) - ((l₂ / N : ℕ) : ℤ) = -3) :
    dist (gridPt (5 * N) l₁) (gridPt (5 * N) l₂) = diag := by
  have hd₁ := Nat.div_add_mod l₁ N
  have hd₂ := Nat.div_add_mod l₂ N
  generalize l₁ / N = a at hq hd₁
  generalize l₂ / N = b at hq hd₂
  generalize hr : l₂ % N = r at hd₂ hmod
  rw [hmod] at hd₁
  set q : ℤ := (a : ℤ) - (b : ℤ) with hqdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiff : ((l₁ : ℝ) - l₂) = (q : ℝ) * N := by
    have e1 : (l₁ : ℝ) = N * (a : ℝ) + (r : ℝ) := by exact_mod_cast hd₁.symm
    have e2 : (l₂ : ℝ) = N * (b : ℝ) + (r : ℝ) := by exact_mod_cast hd₂.symm
    rw [e1, e2, hqdef]; push_cast; ring
  have hsq := dist_circlePoint_sq (2 * Real.pi * l₁ / ((5 * N : ℕ) : ℝ))
    (2 * Real.pi * l₂ / ((5 * N : ℕ) : ℝ))
  have harg : 2 * Real.pi * l₁ / ((5 * N : ℕ) : ℝ) - 2 * Real.pi * l₂ / ((5 * N : ℕ) : ℝ)
      = 2 * Real.pi * q / 5 := by
    push_cast
    have : 2 * Real.pi * l₁ / (5 * N) - 2 * Real.pi * l₂ / (5 * N)
        = 2 * Real.pi * ((l₁ : ℝ) - l₂) / (5 * N) := by ring
    rw [this, hdiff]; field_simp
  rw [harg, cos_two_pi_fifth q hq] at hsq
  have hd0 : 0 ≤ dist (gridPt (5 * N) l₁) (gridPt (5 * N) l₂) := dist_nonneg
  have h5 : dist (gridPt (5 * N) l₁) (gridPt (5 * N) l₂) ^ 2 = (5 + Real.sqrt 5) / 2 := by
    unfold gridPt; rw [hsq]; ring
  rw [diag, ← h5, Real.sqrt_sq hd0]

/-- Three distinct vertices of a pentagon contain two non-adjacent ones. -/
theorem three_of_five {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x ∈ ({a, b, c} : Finset ℕ), ∃ y ∈ ({a, b, c} : Finset ℕ),
      ((x : ℤ) - (y : ℤ) = 2 ∨ (x : ℤ) - (y : ℤ) = -2 ∨
        (x : ℤ) - (y : ℤ) = 3 ∨ (x : ℤ) - (y : ℤ) = -3) := by
  have h : ((a : ℤ) - b = 2 ∨ (a : ℤ) - b = -2 ∨ (a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) ∨
      ((a : ℤ) - c = 2 ∨ (a : ℤ) - c = -2 ∨ (a : ℤ) - c = 3 ∨ (a : ℤ) - c = -3) ∨
      ((b : ℤ) - c = 2 ∨ (b : ℤ) - c = -2 ∨ (b : ℤ) - c = 3 ∨ (b : ℤ) - c = -3) := by
    omega
  rcases h with h | h | h
  · exact ⟨a, by simp, b, by simp, h⟩
  · exact ⟨a, by simp, c, by simp, h⟩
  · exact ⟨b, by simp, c, by simp, h⟩

/-- **The finite core of Lemma 6 for three robots**: for `N ≥ 2` and
`0 ≤ x < (N-1)·2 sin(π/5N)`, the deadline exceeds `1 + x + √((5+√5)/2)`. -/
theorem key_three {k : ℕ} (hk : 0 < k) (hk3 : k ≤ 3) {run : E → Fin k → ℝ → E} {T : ℝ}
    (h : RunFamily k run T) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x)
    (hsmall : x < ((N : ℝ) - 1) * (2 * Real.sin (Real.pi / ((5 * N : ℕ) : ℝ)))) :
    1 + x + diag < T := by
  classical
  set M : ℕ := 5 * N with hMdef
  let pt : ℕ → E := gridPt M
  have hpt : ∀ l, pt l ∈ S1 := fun l => gridPt_mem M l
  -- first hits
  have hex : ∀ l, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run (pt l) i F = pt l) ∧
      ∀ i t, 0 ≤ t → run (pt l) i t = pt l → F ≤ t := fun l =>
    team_hit_spec hk (h.speed _ (hpt l)) (fun i => by
      obtain ⟨t, ht0, -, ht⟩ := h.solve _ (hpt l) i
      exact ⟨t, ht0, ht⟩)
  choose F hF0 hFhit hFmin using hex
  have hF1 : ∀ l, 1 ≤ F l := by
    intro l
    obtain ⟨i, hi⟩ := hFhit l
    exact one_le_of_hit (h.start _ (hpt l) i) (h.speed _ (hpt l) i) (hpt l) (hF0 l) hi
  -- agreement up to the earlier first hit
  have agree_first : ∀ l l', F l ≤ F l' → ∀ i,
      run (pt l) i (F l) = run (pt l') i (F l) := by
    intro l l' hle i
    apply agree_at_limit (h.speed _ (hpt l) i) (h.speed _ (hpt l') i)
      (by linarith [hF1 l])
    intro s hs0 hsF
    apply h.agree _ _ (hpt l) (hpt l') s hs0
    · intro j u hu0 hus hu
      have := hFmin l j u hu0 hu
      linarith
    · intro j u hu0 hus hu
      have := hFmin l' j u hu0 hu
      linarith
  -- the adversary step
  have adversary : ∀ l l', F l ≤ F l' → F l + dist (pt l) (pt l') ≤ T := by
    intro l l' hle
    obtain ⟨i, hi⟩ := hFhit l
    have hag := agree_first l l' hle i
    rw [hi] at hag
    obtain ⟨t, ht0, htT, ht⟩ := h.solve _ (hpt l') i
    have hFt : F l' ≤ t := hFmin l' i t ht0 ht
    have hsp := h.speed _ (hpt l') i (F l) t (hF0 l) (by linarith)
    rw [← hag, ht, one_mul] at hsp
    linarith
  have hNpos : 0 < N := by omega
  have hM2 : 2 ≤ M := by omega
  set d : ℝ := 2 * Real.sin (Real.pi / (M : ℝ)) with hd
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hdpos : 0 < d := by
    have : Real.pi / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hMpos]
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos) this
    rw [hd]; linarith
  -- the run of the exit found last
  obtain ⟨q, hqM, hqmax⟩ := Finset.exists_max_image (Finset.range M) F
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  let G := (Finset.range M).filter (fun l => F l ≤ 1 + x)
  let U := (Finset.range M).filter (fun l => ¬ F l ≤ 1 + x)
  have hGU : G.card + U.card = M := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  -- counting
  have hcount : (G.card : ℝ) * d ≤ (k : ℝ) * (x + d) := by
    by_cases hGe : G = ∅
    · rw [hGe, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg k) (by linarith)
    have hGne : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr hGe
    let toExit : ℕ → Exit := fun l => ⟨pt l, hpt l⟩
    let P : Finset Exit := G.image toExit
    have hinj : Set.InjOn toExit G := by
      intro a ha b hb hab
      by_contra hne
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hs := gridPt_sep hM2 ha' hb' hne
      have : pt a = pt b := congrArg Exit.pos hab
      change gridPt M a = gridPt M b at this
      rw [this, dist_self] at hs
      linarith
    have hPcard : P.card = G.card := Finset.card_image_of_injOn hinj
    have hb := counting_bound (by omega) (run (pt q)) (h.start _ (hpt q))
      (h.speed _ (hpt q)) P (hGne.image _) d hdpos
      (by
        intro e₁ he₁ e₂ he₂ hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
        have hab : a ≠ b := fun h' => hne (by rw [h'])
        exact gridPt_sep hM2 (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab)
      (1 + x) (by linarith)
      (by
        intro e he
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
        have hlM := (Finset.mem_filter.mp hl).1
        have hlx := (Finset.mem_filter.mp hl).2
        obtain ⟨i, hi⟩ := hFhit l
        have hag := agree_first l q (hqmax l hlM) i
        rw [hi] at hag
        exact ⟨i, F l, hF0 l, hlx, hag.symm⟩)
    rw [hPcard] at hb
    have : (1 + x) - 1 + d = x + d := by ring
    rw [this] at hb
    exact hb
  -- pigeonhole on the pentagons
  by_cases hU : 2 * N < U.card
  · obtain ⟨y, -, hy⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := U) (t := Finset.range N)
        (f := fun l => l % N) (n := 2)
        (by
          intro l _
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hNpos)))
        (by rw [Finset.card_range]; linarith)
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hy
    have hmemU : ∀ l ∈ U.filter (fun l => l % N = y), l < M ∧ 1 + x < F l ∧ l % N = y := by
      intro l hl
      have hl1 := (Finset.mem_filter.mp hl).1
      exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hl1).1,
        lt_of_not_ge (Finset.mem_filter.mp hl1).2, (Finset.mem_filter.mp hl).2⟩
    obtain ⟨haM, hax, hay⟩ := hmemU a ha
    obtain ⟨hbM, hbx, hby⟩ := hmemU b hb
    obtain ⟨hcM, hcx, hcy⟩ := hmemU c hc
    have hquot : ∀ l, l < M → l / N < 5 := fun l hl => by
      rw [Nat.div_lt_iff_lt_mul hNpos]; omega
    have hqinj : ∀ l l', l % N = y → l' % N = y → l ≠ l' → l / N ≠ l' / N := by
      intro l l' hl hl' hne heq
      apply hne
      rw [← Nat.div_add_mod l N, ← Nat.div_add_mod l' N, heq, hl, hl']
    obtain ⟨u, hu, v, hv, huv⟩ := three_of_five (hquot a haM) (hquot b hbM) (hquot c hcM)
      (hqinj a b hay hby hab) (hqinj a c hay hcy hac) (hqinj b c hby hcy hbc)
    -- recover the grid indices
    have hpick : ∀ z ∈ ({a / N, b / N, c / N} : Finset ℕ),
        ∃ l, l < M ∧ 1 + x < F l ∧ l % N = y ∧ l / N = z := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨a, haM, hax, hay, rfl⟩
      · exact ⟨b, hbM, hbx, hby, rfl⟩
      · exact ⟨c, hcM, hcx, hcy, rfl⟩
    obtain ⟨l₁, -, h₁x, h₁y, h₁q⟩ := hpick u hu
    obtain ⟨l₂, -, h₂x, h₂y, h₂q⟩ := hpick v hv
    have hpent : dist (gridPt M l₁) (gridPt M l₂) = diag := by
      apply gridPt_pentagon hNpos (by rw [h₁y, h₂y])
      rw [h₁q, h₂q]; exact huv
    rcases le_total (F l₁) (F l₂) with hle | hle
    · have := adversary l₁ l₂ hle
      change F l₁ + dist (gridPt M l₁) (gridPt M l₂) ≤ T at this
      rw [hpent] at this
      linarith
    · have := adversary l₂ l₁ hle
      change F l₂ + dist (gridPt M l₂) (gridPt M l₁) ≤ T at this
      rw [dist_comm, hpent] at this
      linarith
  · exfalso
    push Not at hU
    have hG : 3 * N ≤ G.card := by omega
    have hGr : (3 * (N : ℝ)) ≤ G.card := by exact_mod_cast hG
    have hkr : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    have h1 : 3 * (N : ℝ) * d ≤ 3 * (x + d) := by
      calc 3 * (N : ℝ) * d ≤ G.card * d := by nlinarith
        _ ≤ k * (x + d) := hcount
        _ ≤ 3 * (x + d) := by nlinarith
    have : ((N : ℝ) - 1) * d ≤ x := by nlinarith
    rw [hd, hMdef] at this
    linarith

/-- The diagonal exceeds `1.9021`. -/
theorem diag_gt : (19021 : ℝ) / 10000 < diag := by
  have h5 : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  apply Real.lt_sqrt_of_sq_lt
  linarith

end MobilityMatters.Survey.EvacuationDiskWirelessLower.Pentagon
