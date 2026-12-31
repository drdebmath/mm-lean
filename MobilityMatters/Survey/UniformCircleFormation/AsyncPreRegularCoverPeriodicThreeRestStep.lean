module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePolyEdges
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeCentreOrder
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourCentre

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 completions, edge indices of the n/3 class (2 | m)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.7 as used in Lemma 5.2.24 p. 50, for
n = 3m with m even (covers n ≡ 6 mod 12, where the paper's antipodal step does not apply).
Subtask of #1174 (`pt3_rest`, Lemma 5.2.26).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.7 / 5.2.24 p. 50 (class points 2j on marked edges 2(b+3j)+p) | `p3r_step` | PROVED |

Proof of `p3r_step` (`δ = 2π/m`, `N = n/2 = 3m/2` marked edges, marked normals `4π/n = 2δ/3`
apart). The centre `c` of the class `m`-gon is strictly inside every edge line (`p4c_int`). The
normal of the marked edge of class point `k` is within `δ/2` of its direction (`p4c_band`, the
neighbours `k ± 1` lie inside that edge line); this lifts its index to an integer `B k` with
`|θ + δ k - ψ₀ - (2δ/3) B k| ≤ δ/2`, so `2 (B k' - B k) ∈ [3 (k' - k) - 3, 3 (k' - k) + 3]`
(`hpw`) and `B (k + m) = B k + N` (`hwrap`). Hence `B (k + 2) - B k ∈ {2, 3, 4}`; the value 2 is
impossible: the class points `k, k+1, k+2` and the four points of the two sectors lie on marked
edges between theirs (`p3c_local`, Lemma 5.2.7 local form), and in each of the three cases some
marked edge would hold three of these seven points (distinct by their angles around `c`,
`p3r_ne`, `p3r_tri`). Telescoping over a turn (as in `p3c_count`) gives `B (k + 2) = B k + 3`,
hence `B (m + 2j) = B m + 3j`, and `b = B m mod N`.

Imports `AsyncPreRegularCoverPeriodicThreeCentreOrder` (`p3c_local`),
`AsyncPreRegularCoverPeriodicFourCentre` (`p4c_band`, `p4c_int`, coordinate helpers) and
`AsyncCirclePolyEdges` (`polyVertex_mod`), all PROVED. Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Two points seen from `c` at angles less than `π` apart are distinct. -/
theorem p3r_ne {c : P} {r r' t t' : ℝ} (hr : 0 < r) (hr' : 0 < r') (htt : t < t')
    (hπ : t' - t < Real.pi) :
    c + !₂[r * Real.cos t, r * Real.sin t] ≠ c + !₂[r' * Real.cos t', r' * Real.sin t'] := by
  intro h
  have h0 : (c + !₂[r * Real.cos t, r * Real.sin t]).ofLp 0 =
      (c + !₂[r' * Real.cos t', r' * Real.sin t']).ofLp 0 := by rw [h]
  have h1 : (c + !₂[r * Real.cos t, r * Real.sin t]).ofLp 1 =
      (c + !₂[r' * Real.cos t', r' * Real.sin t']).ofLp 1 := by rw [h]
  rw [(p4c_pt c r t).1, (p4c_pt c r' t').1] at h0
  rw [(p4c_pt c r t).2, (p4c_pt c r' t').2] at h1
  have hs : 0 < Real.sin (t' - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hπ
  have e : r * r' * Real.sin (t' - t) = 0 := by
    rw [Real.sin_sub]
    linear_combination (r' * Real.sin t') * h0 - (r' * Real.cos t') * h1
  exact (mul_pos (mul_pos hr hr') hs).ne' e

/-- Three points of `T` at increasing angles (within `π`) around `c` cannot share a marked edge. -/
theorem p3r_tri {T : Finset P} {o c u v w : P} {ρ φ ru rv rw tu tv tw : ℝ} {l : ℕ}
    (hpair : (T.filter fun z => z ∈ supEdge o ρ φ T.card l).card = 2)
    (hru : 0 < ru) (hrv : 0 < rv) (hrw : 0 < rw) (h1 : tu < tv) (h2 : tv < tw)
    (h3 : tw - tu < Real.pi)
    (hu : u = c + !₂[ru * Real.cos tu, ru * Real.sin tu])
    (hv : v = c + !₂[rv * Real.cos tv, rv * Real.sin tv])
    (hw : w = c + !₂[rw * Real.cos tw, rw * Real.sin tw])
    (huT : u ∈ T) (hvT : v ∈ T) (hwT : w ∈ T) (hue : u ∈ supEdge o ρ φ T.card l)
    (hve : v ∈ supEdge o ρ φ T.card l) (hwe : w ∈ supEdge o ρ φ T.card l) : False := by
  have huv : u ≠ v := by rw [hu, hv]; exact p3r_ne hru hrv h1 (by linarith)
  have huw : u ≠ w := by rw [hu, hw]; exact p3r_ne hru hrw (by linarith) h3
  have hvw : v ≠ w := by rw [hv, hw]; exact p3r_ne hrv hrw h2 (by linarith)
  rcases supUnique_two hpair (Finset.mem_filter.2 ⟨huT, hue⟩) (Finset.mem_filter.2 ⟨hvT, hve⟩)
    huv (Finset.mem_filter.2 ⟨hwT, hwe⟩) with h | h
  · exact huw h.symm
  · exact hvw h.symm

theorem p3r_step {T : Finset P} {c o : P} {R ρ φ θ : ℝ} {m p : ℕ} (hm : 6 ≤ m) (hm2 : 2 ∣ m)
    (hTc : T.card = 3 * m) (hR : 0 < R)
    (hV : ∀ k < m, polyVertex c R θ m k ∈ T)
    (hY : ∀ k < m, ∃ y ∈ T, ∃ y' ∈ T, ∃ r r' t t' : ℝ, 0 < r ∧ 0 < r' ∧
      θ + 2 * Real.pi * (k : ℝ) / (m : ℝ) < t ∧ t < t' ∧
      t' < θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ) ∧
      y = c + !₂[r * Real.cos t, r * Real.sin t] ∧
      y' = c + !₂[r' * Real.cos t', r' * Real.sin t'])
    (hsup : IsMarkedSupporting T o ρ φ p) :
    ∃ b : ℕ, ∀ j : ℕ, 2 * j < m →
      polyVertex c R θ m (2 * j) ∈ supEdge o ρ φ T.card (2 * (b + 3 * j) + p) := by
  obtain ⟨J, hJ⟩ := hm2
  have hρ : 0 < ρ := hsup.1
  have hm0 : 0 < m := by omega
  have hn6 : 6 ≤ T.card := by omega
  have hn0 : 0 < T.card := by omega
  have hJ3 : 3 ≤ J := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hcard : (T.card : ℝ) = 3 * m := by rw [hTc]; push_cast; ring
  have hjR : (m : ℝ) = 2 * J := by rw [hJ]; push_cast; ring
  have hmJ : (m : ℤ) = 2 * J := by rw [hJ]; push_cast; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 * Real.pi / m := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos Real.two_pi_pos hmR
  have hδm : δ * m = 2 * Real.pi := by rw [hδ]; exact div_mul_cancel₀ _ hmne
  have hδJ : δ * J = Real.pi := by
    have : δ * m = δ * (2 * J) := by rw [hjR]
    linear_combination hδm / 2 - this / 2
  have h2δ : 2 * δ < Real.pi := by
    nlinarith [Real.pi_pos, mul_nonneg hδ0.le (sub_nonneg.2 hm6)]
  have hδπ : δ < Real.pi := by linarith
  have hsδ : Real.sin δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ).ne'
  have hθk : ∀ k : ℕ, θ + 2 * Real.pi * (k : ℝ) / (m : ℝ) = θ + δ * k := by
    intro k; rw [hδ]; ring
  have hxv : ∀ k : ℕ, polyVertex c R θ m k =
      c + !₂[R * Real.cos (θ + δ * k), R * Real.sin (θ + δ * k)] := by
    intro k; rw [p4c_pv, hθk]
  have hang1 : ∀ k : ℕ, θ + δ * ((k + 1 : ℕ) : ℝ) = θ + δ * k + δ := by
    intro k; push_cast; ring
  have hangm : ∀ k : ℕ, 1 ≤ k → θ + δ * ((k - 1 : ℕ) : ℝ) = θ + δ * k - δ := by
    intro k hk; rw [Nat.cast_sub hk]; push_cast; ring
  have hangJ : ∀ k : ℕ, θ + δ * ((k + J : ℕ) : ℝ) = θ + δ * k + Real.pi := by
    intro k; push_cast; linear_combination hδJ
  have hVk : ∀ k : ℕ, polyVertex c R θ m k ∈ T := by
    intro k; rw [polyVertex_mod c R θ hm0 k]; exact hV _ (Nat.mod_lt _ hm0)
  have hcov : ∀ z ∈ T, ∃ a, z ∈ supEdge o ρ φ T.card (2 * a + p) :=
    fun z hz => supUnique_cover hn6 hsup hz
  have hle : ∀ z ∈ T, ∀ l, inner ℝ (z - o) (polyEdgesNormal φ T.card l) ≤
      ρ * Real.cos (Real.pi / T.card) := by
    intro z hz l
    obtain ⟨a, ha⟩ := hcov z hz
    exact supUnique_sv_le o φ hn0 hρ l (2 * a + p) ha
  have heq : ∀ z l, z ∈ supEdge o ρ φ T.card l →
      inner ℝ (z - o) (polyEdgesNormal φ T.card l) = ρ * Real.cos (Real.pi / T.card) :=
    fun z l hz => supUnique_sv_eq o ρ φ T.card l hz
  have hvin : ∀ k l : ℕ, inner ℝ (polyVertex c R θ m k - o) (polyEdgesNormal φ T.card l) =
      inner ℝ (c - o) (polyEdgesNormal φ T.card l) +
        R * Real.cos (θ + δ * k - (φ + Real.pi * (2 * l + 1) / T.card)) := by
    intro k l
    rw [p4c_in, p4c_in, hxv, (p4c_pt c R (θ + δ * k)).1, (p4c_pt c R (θ + δ * k)).2,
      (p4c_nrm φ T.card l).1, (p4c_nrm φ T.card l).2, Real.cos_sub]
    ring
  -- the centre `c` is strictly inside the polygon
  have hint : ∀ l : ℕ, inner ℝ (c - o) (polyEdgesNormal φ T.card l) <
      ρ * Real.cos (Real.pi / T.card) := by
    intro l
    have e0 := hle _ (hVk 0) l
    have e1 := hle _ (hVk (0 + J)) l
    have e2 := hle _ (hVk (0 + 1)) l
    have e3 := hle _ (hVk ((0 + 1) + J)) l
    rw [hvin] at e0 e1 e2 e3
    rw [hangJ] at e1 e3
    rw [hang1] at e2 e3
    exact p4c_int hR hsδ e0 e1 e2 e3
  -- marked edge of every class point
  have hA : ∀ k : ℕ, ∃ a : ℕ, polyVertex c R θ m k ∈ supEdge o ρ φ T.card (2 * a + p) :=
    fun k => hcov _ (hVk k)
  choose a0 ha0 using hA
  obtain ⟨b, hb, hbm⟩ : ∃ b : ℕ → ℕ,
      (∀ k, polyVertex c R θ m k ∈ supEdge o ρ φ T.card (2 * b k + p)) ∧
        ∀ k, b (k + m) = b k := by
    refine ⟨fun k => a0 (k % m), fun k => ?_, fun k => ?_⟩
    · show polyVertex c R θ m k ∈ supEdge o ρ φ T.card (2 * a0 (k % m) + p)
      rw [polyVertex_mod c R θ hm0 k]; exact ha0 _
    · show a0 ((k + m) % m) = a0 (k % m)
      rw [Nat.add_mod_right]
  obtain ⟨ψ0, hψ0⟩ : ∃ ψ : ℝ, ψ = φ + Real.pi * (2 * (p : ℝ) + 1) / (3 * m) := ⟨_, rfl⟩
  have hγ : ∀ a : ℕ, φ + Real.pi * (2 * ((2 * a + p : ℕ) : ℝ) + 1) / T.card =
      ψ0 + 2 * δ / 3 * a := by
    intro a; rw [hψ0, hδ, hcard]; push_cast; ring
  -- normal cone: lift the marked edge of class point `k` to an integer
  have hband : ∀ k : ℕ, ∃ qq : ℤ, 1 ≤ k →
      |θ + δ * k - ψ0 - 2 * δ / 3 * (((b k : ℤ) + 3 * J * qq : ℤ) : ℝ)| ≤ δ / 2 := by
    intro k
    by_cases hk : 1 ≤ k
    · have e0 := heq _ _ (hb k)
      have e1 := hle _ (hVk (k + 1)) (2 * b k + p)
      have e2 := hle _ (hVk (k - 1)) (2 * b k + p)
      rw [hvin, hγ] at e0 e1 e2
      rw [hang1] at e1
      rw [hangm k hk] at e2
      obtain ⟨qq, hqq⟩ := p4c_band hR hδ0 hδπ e0 e1 e2
      refine ⟨qq, fun _ => ?_⟩
      have e : θ + δ * k - (ψ0 + 2 * δ / 3 * b k) - qq * (2 * Real.pi) =
          θ + δ * k - ψ0 - 2 * δ / 3 * (((b k : ℤ) + 3 * J * qq : ℤ) : ℝ) := by
        push_cast; linear_combination (2 * (qq : ℝ)) * hδJ
      rw [← e]; exact hqq
    · exact ⟨0, fun h1 => absurd h1 hk⟩
  choose q hq using hband
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℤ, ∀ k, B k = (b k : ℤ) + 3 * J * q k := ⟨_, fun _ => rfl⟩
  have hq' : ∀ k, 1 ≤ k → |θ + δ * k - ψ0 - 2 * δ / 3 * (B k : ℝ)| ≤ δ / 2 :=
    fun k hk => by rw [hB]; exact hq k hk
  have hpw : ∀ k k' : ℕ, 1 ≤ k → 1 ≤ k' → 2 * (B k' - B k) ≤ 3 * ((k' : ℤ) - k) + 3 := by
    intro k k' hk hk'
    have a1 := abs_le.1 (hq' k hk)
    have a2 := abs_le.1 (hq' k' hk')
    have : 2 * ((B k' : ℝ) - B k) ≤ 3 * ((k' : ℝ) - k) + 3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_left hc hδ0]
    exact_mod_cast this
  have hwrap : ∀ k, 1 ≤ k → B (k + m) = B k + 3 * J := by
    intro k hk
    have e : B (k + m) - B k = 3 * J * (q (k + m) - q k) := by
      rw [hB, hB, hbm]; ring
    have u1 := hpw k (k + m) hk (by omega)
    have u2 := hpw (k + m) k (by omega) hk
    push_cast at u1 u2
    rw [hmJ] at u1 u2
    have hJ3' : (3 : ℤ) ≤ J := by exact_mod_cast hJ3
    rcases lt_trichotomy (q (k + m) - q k) 1 with hz | hz | hz
    · nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ J) (by omega : (0 : ℤ) ≤ -(q (k + m) - q k))]
    · rw [hz, mul_one] at e; linarith
    · nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ J) (by omega : (0 : ℤ) ≤ (q (k + m) - q k) - 2)]
  -- moving a marked edge index by a multiple of `N`
  have hmove : ∀ (u v : ℕ) (w : ℤ), (u : ℤ) = v + 3 * J * w →
      supEdge o ρ φ T.card (2 * u + p) = supEdge o ρ φ T.card (2 * v + p) := by
    intro u v w huv
    apply supUnique_edge_mod o ρ φ hn0
    exact (Nat.modEq_iff_dvd (n := T.card) (a := 2 * u + p) (b := 2 * v + p)).2
      ⟨-w, by rw [hTc, hJ]; push_cast; linear_combination (-2) * huv⟩
  have hlift : ∀ (k k' i : ℕ), B k' = B k + i →
      polyVertex c R θ m k' ∈ supEdge o ρ φ T.card (2 * (b k + i) + p) := by
    intro k k' i hi
    simp only [hB] at hi
    rw [hmove (b k + i) (b k') (q k' - q k) (by push_cast; linear_combination -hi)]
    exact hb k'
  -- two points of `T` in every sector, for every `k`
  have hYk : ∀ k : ℕ, ∃ y ∈ T, ∃ y' ∈ T, ∃ r r' t t' : ℝ, 0 < r ∧ 0 < r' ∧
      θ + δ * k < t ∧ t < t' ∧ t' < θ + δ * k + δ ∧
      y = c + !₂[r * Real.cos t, r * Real.sin t] ∧
      y' = c + !₂[r' * Real.cos t', r' * Real.sin t'] := by
    intro k
    obtain ⟨y, hy, y', hy', r, r', t, t', hr, hr', h1, h2, h3, rfl, rfl⟩ :=
      hY (k % m) (Nat.mod_lt _ hm0)
    rw [hθk] at h1 h3
    rw [hang1] at h3
    have hkc : (k : ℝ) = ((k % m : ℕ) : ℝ) + m * ((k / m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div k m).symm
    have es : δ * (k : ℝ) = δ * ((k % m : ℕ) : ℝ) + ((k / m : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hkc]; linear_combination ((k / m : ℕ) : ℝ) * hδm
    refine ⟨_, hy, _, hy', r, r', t + ((k / m : ℕ) : ℝ) * (2 * Real.pi),
      t' + ((k / m : ℕ) : ℝ) * (2 * Real.pi), hr, hr', by linarith, by linarith, by linarith,
      ?_, ?_⟩
    · rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    · rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  -- two sectors span at least three marked edges
  have h3 : ∀ k, 1 ≤ k → 3 ≤ B (k + 2) - B k := by
    intro k hk
    have u1 := hpw (k + 1) k (by omega) hk
    have u2 := hpw (k + 2) (k + 1) (by omega) (by omega)
    have u3 := hpw (k + 2) k (by omega) hk
    push_cast at u1 u2 u3
    by_contra hcon
    have hd2 : B (k + 2) = B k + ((2 : ℕ) : ℤ) := by push_cast; omega
    have hx1 : polyVertex c R θ m (k + 1) =
        c + !₂[R * Real.cos (θ + δ * k + δ), R * Real.sin (θ + δ * k + δ)] := by
      rw [hxv, hang1]
    have hx2 : polyVertex c R θ m (k + 2) =
        c + !₂[R * Real.cos (θ + δ * k + δ + δ), R * Real.sin (θ + δ * k + δ + δ)] := by
      rw [hxv, show θ + δ * ((k + 2 : ℕ) : ℝ) = θ + δ * k + δ + δ by push_cast; ring]
    have hx2e := hlift k (k + 2) 2 hd2
    obtain ⟨y1, hy1T, y2, hy2T, r1, r2, t1, t2, hr1, hr2, ht1, ht12, ht2, hy1e, hy2e⟩ := hYk k
    obtain ⟨z1, hz1T, z2, hz2T, s1, s2, u1', u2', hs1, hs2, hu1, hu12, hu2, hz1e, hz2e⟩ :=
      hYk (k + 1)
    rw [hang1] at hu1 hu2
    have hd : B (k + 1) = B k + ((0 : ℕ) : ℤ) ∨ B (k + 1) = B k + ((1 : ℕ) : ℤ) ∨
        B (k + 1) = B k + ((2 : ℕ) : ℤ) := by push_cast; omega
    rcases hd with hd1 | hd1 | hd1
    · -- `x_k`, a point of sector `k` and `x_{k+1}` on one marked edge
      have hx1e := hlift k (k + 1) 0 hd1
      obtain ⟨bb, hbb1, hbb2, hbbe⟩ := p3c_local hn6 hsup hint hR hR hr1 ht1 (by linarith)
        (by linarith) (hxv k) hx1 hy1e hy1T (hb k) hx1e (by omega) (by omega)
      obtain rfl : bb = b k + 0 := by omega
      exact p3r_tri (hsup.2.2 (b k + 0)).1 hR hr1 hR ht1 (by linarith) (by linarith) (hxv k) hy1e
        hx1 (hVk k) hy1T (hVk (k + 1)) (hb k) hbbe hx1e
    · have hx1e := hlift k (k + 1) 1 hd1
      have hw1 : y1 ∈ supEdge o ρ φ T.card (2 * (b k + 1) + p) ∨
          y2 ∈ supEdge o ρ φ T.card (2 * (b k + 1) + p) := by
        obtain ⟨bb, hbb1, hbb2, hbbe⟩ := p3c_local hn6 hsup hint hR hR hr1 ht1 (by linarith)
          (by linarith) (hxv k) hx1 hy1e hy1T (hb k) hx1e (by omega) (by omega)
        obtain ⟨cc, hcc1, hcc2, hcce⟩ := p3c_local hn6 hsup hint hR hR hr2 (by linarith)
          (by linarith) (by linarith) (hxv k) hx1 hy2e hy2T (hb k) hx1e (by omega) (by omega)
        rcases (show bb = b k ∨ bb = b k + 1 by omega) with h | h
        · rcases (show cc = b k ∨ cc = b k + 1 by omega) with h' | h'
          · exfalso
            rw [h] at hbbe
            rw [h'] at hcce
            exact p3r_tri (hsup.2.2 (b k)).1 hR hr1 hr2 ht1 ht12 (by linarith) (hxv k) hy1e hy2e
              (hVk k) hy1T hy2T (hb k) hbbe hcce
          · right; rw [← h']; exact hcce
        · left; rw [← h]; exact hbbe
      have hw2 : z1 ∈ supEdge o ρ φ T.card (2 * (b k + 1) + p) ∨
          z2 ∈ supEdge o ρ φ T.card (2 * (b k + 1) + p) := by
        obtain ⟨bb, hbb1, hbb2, hbbe⟩ := p3c_local hn6 hsup hint hR hR hs1 hu1 (by linarith)
          (by linarith) hx1 hx2 hz1e hz1T hx1e hx2e (by omega) (by omega)
        obtain ⟨cc, hcc1, hcc2, hcce⟩ := p3c_local hn6 hsup hint hR hR hs2 (by linarith)
          (by linarith) (by linarith) hx1 hx2 hz2e hz2T hx1e hx2e (by omega) (by omega)
        rcases (show bb = b k + 1 ∨ bb = b k + 2 by omega) with h | h
        · left; rw [← h]; exact hbbe
        · rcases (show cc = b k + 1 ∨ cc = b k + 2 by omega) with h' | h'
          · right; rw [← h']; exact hcce
          · exfalso
            rw [h] at hbbe
            rw [h'] at hcce
            exact p3r_tri (hsup.2.2 (b k + 2)).1 hs1 hs2 hR hu12 (by linarith) (by linarith) hz1e
              hz2e hx2 hz1T hz2T (hVk (k + 2)) hbbe hcce hx2e
      have hfin : ∀ (w w' : P) (rw rw' tw tw' : ℝ), 0 < rw → 0 < rw' → θ + δ * k < tw →
          tw < θ + δ * k + δ → θ + δ * k + δ < tw' → tw' < θ + δ * k + δ + δ →
          w = c + !₂[rw * Real.cos tw, rw * Real.sin tw] →
          w' = c + !₂[rw' * Real.cos tw', rw' * Real.sin tw'] → w ∈ T → w' ∈ T →
          w ∈ supEdge o ρ φ T.card (2 * (b k + 1) + p) →
          w' ∈ supEdge o ρ φ T.card (2 * (b k + 1) + p) → False := by
        intro w w' rw rw' tw tw' hrw hrw' a1 a2 a3 a4 hw hw' hwT hw'T hwe hw'e
        exact p3r_tri (hsup.2.2 (b k + 1)).1 hrw hR hrw' a2 a3 (by linarith) hw hx1 hw' hwT
          (hVk (k + 1)) hw'T hwe hx1e hw'e
      rcases hw1 with e | e <;> rcases hw2 with f | f
      · exact hfin _ _ r1 s1 t1 u1' hr1 hs1 ht1 (by linarith) hu1 (by linarith) hy1e hz1e hy1T
          hz1T e f
      · exact hfin _ _ r1 s2 t1 u2' hr1 hs2 ht1 (by linarith) (by linarith) hu2 hy1e hz2e hy1T
          hz2T e f
      · exact hfin _ _ r2 s1 t2 u1' hr2 hs1 (by linarith) ht2 hu1 (by linarith) hy2e hz1e hy2T
          hz1T e f
      · exact hfin _ _ r2 s2 t2 u2' hr2 hs2 (by linarith) ht2 (by linarith) hu2 hy2e hz2e hy2T
          hz2T e f
    · -- `x_{k+1}`, a point of sector `k+1` and `x_{k+2}` on one marked edge
      have hx1e := hlift k (k + 1) 2 hd1
      obtain ⟨bb, hbb1, hbb2, hbbe⟩ := p3c_local hn6 hsup hint hR hR hs1 hu1 (by linarith)
        (by linarith) hx1 hx2 hz1e hz1T hx1e hx2e (by omega) (by omega)
      obtain rfl : bb = b k + 2 := by omega
      exact p3r_tri (hsup.2.2 (b k + 2)).1 hR hs1 hR hu1 (by linarith) (by linarith) hx1 hz1e hx2
        (hVk (k + 1)) hz1T (hVk (k + 2)) hx1e hbbe hx2e
  -- telescoping over a turn (as in `p3c_count`)
  have hstep : ∀ k, 1 ≤ k → B (k + 2) = B k + 3 := by
    intro k hk
    have htel : ∀ t, (∑ i ∈ Finset.range t, (B (k + i + 2) - B (k + i))) =
        B (k + t) + B (k + t + 1) - B k - B (k + 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih]
        have e1 : B (k + (t + 1)) = B (k + t + 1) := by
          rw [show k + (t + 1) = k + t + 1 by omega]
        have e2 : B (k + (t + 1) + 1) = B (k + t + 2) := by
          rw [show k + (t + 1) + 1 = k + t + 2 by omega]
        rw [e1, e2]
        ring
    have hsum := htel m
    have hw0 := hwrap k hk
    have hw1 := hwrap (k + 1) (by omega)
    rw [show k + 1 + m = k + m + 1 by omega] at hw1
    rw [hw0, hw1] at hsum
    have hsum' : (∑ i ∈ Finset.range m, (B (k + i + 2) - B (k + i))) =
        ∑ _i ∈ Finset.range m, (3 : ℤ) := by
      rw [hsum, Finset.sum_const, Finset.card_range]
      simp only [nsmul_eq_mul]
      rw [hmJ]; ring
    have hle3 : ∀ i ∈ Finset.range m, (3 : ℤ) ≤ B (k + i + 2) - B (k + i) :=
      fun i _ => h3 (k + i) (by omega)
    have hall := (Finset.sum_eq_sum_iff_of_le hle3).1 hsum'.symm
    have h0 := hall 0 (Finset.mem_range.2 hm0)
    simp only [add_zero] at h0
    linarith
  have hiter : ∀ i : ℕ, B (m + 2 * i) = B m + 3 * i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show m + 2 * (i + 1) = m + 2 * i + 2 by ring, hstep (m + 2 * i) (by omega), ih]
      push_cast; ring
  have hj0 : (0 : ℤ) < 3 * J := by omega
  obtain ⟨bz, hbz⟩ : ∃ bz : ℤ, bz = B m % (3 * J) := ⟨_, rfl⟩
  have hbz0 : 0 ≤ bz := hbz ▸ Int.emod_nonneg _ hj0.ne'
  have hbzd : bz = B m - 3 * J * (B m / (3 * J)) := by rw [hbz, Int.emod_def]
  refine ⟨bz.toNat, fun i hi => ?_⟩
  have hx := hb (m + 2 * i)
  rw [polyVertex_mod c R θ hm0 (m + 2 * i),
    show (m + 2 * i) % m = 2 * i by rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt hi] at hx
  have e1 := hiter i
  have hBi := hB (m + 2 * i)
  rw [hmove (bz.toNat + 3 * i) (b (m + 2 * i)) (q (m + 2 * i) - B m / (3 * J))
    (by push_cast; rw [Int.toNat_of_nonneg hbz0]; linear_combination hbzd - e1 + hBi)]
  exact hx

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
