module

public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fPursuit
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskPriorityTwoLower

@[expose] public section

/-!
# Two face-to-face robots on the disk: an unvisited regular hexagon

Czyzowicz2020FaceToFace, Theorem 3.3, pp. 16–17 → `unvisited_hexagon` → PROVED.

Proof (grid form of the source's counting). Take `M = 6N` equally spaced boundary points
(`gridPt`), `d = 2 sin (π/6N)` their minimum separation. A robot of speed `1` starting at the
centre reaches at most `(cutoff - 1 + d)/d` of them by `cutoff`
(`LemmasDiskPriorityTwo.count_one`), so the two robots reach fewer than `N` of them once
`(N - 2) d > 2 (cutoff - 1)`, which holds for large `N` since `N d → π/3 > 2 (cutoff - 1)`
(`exists_grid_N`, from `sin x > x - x³/6`). The indices with residue `r` mod `N` are the six
vertices of a regular hexagon; by pigeonhole some residue class is never visited. Its vertices
are at least `1` apart, and each has three vertices (offsets `2, 3, 4`) at distance `≥ √3`
(`hex_geometry`, exact values of `cos (π k/3)`). No disk-confinement or exit instance is used.

| source | Lean | status |
|---|---|---|
| Thm 3.3, explored length `< π/3` leaves a hexagon unexplored | `unvisited_hexagon` | PROVED |
| hexagon geometry (sides `≥ 1`, three far vertices `≥ √3`) | `hex_geometry` | PROVED |
| `N d → π/3` | `exists_grid_N` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoF2f

open MobilityMatters.Search

/-- The cyclic geometry needed by the two-robot hexagon adversary. -/
def HexagonGeometry (v : Fin 6 → DiskPoint) : Prop :=
    (∀ a, DiskExit (v a)) ∧
    (∀ a b, a ≠ b → 1 ≤ dist (v a) (v b)) ∧
    (∀ a, ∃ far : Finset (Fin 6), far.card = 3 ∧ a ∉ far ∧
      ∀ b ∈ far, Real.sqrt 3 ≤ dist (v a) (v b))

/-- `cos (π m / 3)` depends only on `m mod 6`. -/
private theorem hex_cos_mod (m : ℕ) :
    Real.cos (Real.pi * (m : ℝ) / 3) = Real.cos (Real.pi * ((m % 6 : ℕ) : ℝ) / 3) := by
  have h : (m : ℝ) = ((m % 6 : ℕ) : ℝ) + 6 * ((m / 6 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div m 6).symm
  rw [h, show Real.pi * (((m % 6 : ℕ) : ℝ) + 6 * ((m / 6 : ℕ) : ℝ)) / 3 =
      Real.pi * ((m % 6 : ℕ) : ℝ) / 3 + ((m / 6 : ℕ) : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

/-- `cos (π k / 3) ≤ 1/2` for `0 < k < 6`. -/
private theorem hex_cos_le_half {k : ℕ} (hk : k < 6) (h0 : k ≠ 0) :
    Real.cos (Real.pi * (k : ℝ) / 3) ≤ 1 / 2 := by
  interval_cases k
  · omega
  · rw [show Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi / 3 by push_cast; ring,
      Real.cos_pi_div_three]
  · rw [show Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [show Real.pi * ((3 : ℕ) : ℝ) / 3 = Real.pi by push_cast; ring, Real.cos_pi]; norm_num
  · rw [show Real.pi * ((4 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  · rw [show Real.pi * ((5 : ℕ) : ℝ) / 3 = -(Real.pi / 3) + 2 * Real.pi by push_cast; ring,
      Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three]

/-- `cos (π k / 3) ≤ -1/2` for `2 ≤ k ≤ 4`. -/
private theorem hex_cos_far {k : ℕ} (h2 : 2 ≤ k) (h4 : k ≤ 4) :
    Real.cos (Real.pi * (k : ℝ) / 3) ≤ -1 / 2 := by
  interval_cases k
  · rw [show Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [show Real.pi * ((3 : ℕ) : ℝ) / 3 = Real.pi by push_cast; ring, Real.cos_pi]; norm_num
  · rw [show Real.pi * ((4 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; norm_num

/-- The vertices `r + N a` (`a < 6`) of the `6N`-grid form a regular hexagon: the squared
distance between vertices `a` and `b` is `2 - 2 cos (π ((a - b) mod 6) / 3)`. -/
private theorem hex_dist_sq {N : ℕ} (hN : 0 < N) (r : ℕ) (a b : Fin 6) :
    dist (EvacuationDisk.WirelessLower.gridPt (6 * N) (r + N * (a : ℕ)))
        (EvacuationDisk.WirelessLower.gridPt (6 * N) (r + N * (b : ℕ))) ^ 2 =
      2 - 2 * Real.cos (Real.pi * ((((a : ℕ) + 6 - (b : ℕ)) % 6 : ℕ) : ℝ) / 3) := by
  unfold EvacuationDisk.WirelessLower.gridPt
  rw [EvacuationDisk.dist_circlePoint_sq, ← hex_cos_mod]
  have hb : (b : ℕ) ≤ (a : ℕ) + 6 := by omega
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have harg : 2 * Real.pi * ((r + N * (a : ℕ) : ℕ) : ℝ) / ((6 * N : ℕ) : ℝ) -
      2 * Real.pi * ((r + N * (b : ℕ) : ℕ) : ℝ) / ((6 * N : ℕ) : ℝ) =
      Real.pi * ((((a : ℕ) + 6 - (b : ℕ) : ℕ)) : ℝ) / 3 - 2 * Real.pi := by
    push_cast [Nat.cast_sub hb]
    field_simp
    ring
  rw [harg, Real.cos_sub_two_pi]

/-- The far vertices of `a`: the three at cyclic offset `2, 3, 4`. -/
def hexFar (a : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter (fun b : Fin 6 =>
    2 ≤ ((a : ℕ) + 6 - (b : ℕ)) % 6 ∧ ((a : ℕ) + 6 - (b : ℕ)) % 6 ≤ 4)

/-- Every vertex of the hexagon has exactly three far vertices (cyclic offsets `2, 3, 4`); checked by `decide` over `Fin 6`. -/
private theorem hexFar_card (a : Fin 6) : (hexFar a).card = 3 := by
  revert a; decide

/-- For every `N > 0` and residue `r`, the six grid points `r + N a` (`a < 6`) of the `6N`-grid on the disk boundary satisfy `HexagonGeometry`: all lie on the boundary, any two distinct ones are at distance `≥ 1` (from `cos ≤ 1/2`), and each has three far vertices at distance `≥ √3` (from `cos ≤ -1/2`). -/
private theorem hex_geometry {N : ℕ} (hN : 0 < N) (r : ℕ) :
    HexagonGeometry (fun a : Fin 6 =>
      EvacuationDisk.WirelessLower.gridPt (6 * N) (r + N * (a : ℕ))) := by
  refine ⟨fun a => EvacuationDisk.WirelessLower.gridPt_mem _ _, ?_, ?_⟩
  · intro a b hab
    have hk0 : ((a : ℕ) + 6 - (b : ℕ)) % 6 ≠ 0 := by
      have : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
      omega
    have hc := hex_cos_le_half (Nat.mod_lt ((a : ℕ) + 6 - (b : ℕ)) (by norm_num)) hk0
    have hsq := hex_dist_sq hN r a b
    have hd := dist_nonneg (x := EvacuationDisk.WirelessLower.gridPt (6 * N) (r + N * (a : ℕ)))
      (y := EvacuationDisk.WirelessLower.gridPt (6 * N) (r + N * (b : ℕ)))
    simp only
    nlinarith
  · intro a
    refine ⟨hexFar a, hexFar_card a, ?_, ?_⟩
    · simp [hexFar]
    · intro b hb
      obtain ⟨h2, h4⟩ := (Finset.mem_filter.mp hb).2
      have hc := hex_cos_far h2 h4
      have hsq := hex_dist_sq hN r a b
      have hd := dist_nonneg (x := EvacuationDisk.WirelessLower.gridPt (6 * N) (r + N * (a : ℕ)))
        (y := EvacuationDisk.WirelessLower.gridPt (6 * N) (r + N * (b : ℕ)))
      simp only
      rw [← Real.sqrt_sq hd]
      exact Real.sqrt_le_sqrt (by linarith)

/-- For every `ε > 0` some `N ≥ 3` has `(N - 2) · 2 sin (π / 6N) > π/3 - ε`. -/
private theorem exists_grid_N {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 3 ≤ N ∧ Real.pi / 3 - ε <
      ((N : ℝ) - 2) * (2 * Real.sin (Real.pi / ((6 * N : ℕ) : ℝ))) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / ε)
  refine ⟨n + 3, by omega, ?_⟩
  have hcast : ((6 * (n + 3) : ℕ) : ℝ) = 6 * ((n + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  set N : ℝ := ((n + 3 : ℕ) : ℝ) with hNdef
  have hN3 : 3 ≤ N := by rw [hNdef]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hNn : 3 / ε < N := by rw [hNdef]; push_cast; linarith
  have hεN : 3 < ε * N := by
    rw [div_lt_iff₀ hε] at hNn; linarith
  have hN0 : 0 < N := by linarith
  set x : ℝ := Real.pi / (6 * N) with hxdef
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hx0 : 0 < x := div_pos Real.pi_pos (by linarith)
  have hNx : N * x = Real.pi / 6 := by rw [hxdef]; field_simp
  have hx5 : x ≤ 1 / 5 := by
    rw [hxdef, div_le_iff₀ (by linarith)]; nlinarith
  have h5x : 5 * x < ε := by
    have : 5 * x * N < ε * N := by nlinarith
    exact lt_of_mul_lt_mul_right this hN0.le
  have hsin := Real.sin_gt_sub_cube hx0
  have h1 : ((N : ℝ) - 2) * (2 * (x - x ^ 3 / 6)) < (N - 2) * (2 * Real.sin x) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have h2 : ((N : ℝ) - 2) * (2 * (x - x ^ 3 / 6)) =
      2 * (N * x) - 4 * x - (N * x) * x ^ 2 / 3 + 2 * x ^ 3 / 3 := by ring
  rw [hNx] at h2
  have h3 : Real.pi / 6 * x ^ 2 / 3 ≤ x := by nlinarith
  have h4 : 0 ≤ x ^ 3 := by positivity
  linarith

/-- Czyzowicz2020FaceToFace, Theorem 3.3: two speed-1 robots starting at the centre of the disk, with `1 ≤ cutoff < 1 + π/6`, leave some regular hexagon of boundary points (`HexagonGeometry`) entirely unvisited: no robot is at any vertex at any time `t ∈ [0, cutoff]`. -/
theorem unvisited_hexagon (run : Fin 2 → ℝ → DiskPoint) (cutoff : ℝ)
    (hcut : 1 ≤ cutoff) (hlt : cutoff < 1 + Real.pi / 6)
    (hstart : ∀ i, run i 0 = 0) (hspeed : ∀ i, SpeedBounded 1 (run i)) :
    ∃ v : Fin 6 → DiskPoint, HexagonGeometry v ∧
      ∀ a i t, 0 ≤ t → t ≤ cutoff → run i t ≠ v a := by
  classical
  obtain ⟨N, hN3, hNd⟩ := exists_grid_N (ε := Real.pi / 3 - 2 * (cutoff - 1)) (by linarith)
  have hN0 : 0 < N := by omega
  have hM : 2 ≤ 6 * N := by omega
  set d : ℝ := 2 * Real.sin (Real.pi / ((6 * N : ℕ) : ℝ)) with hd
  have hMpos : (0 : ℝ) < ((6 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 6 * N)
  have hdpos : 0 < d := by
    have hlt' : Real.pi / ((6 * N : ℕ) : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hMpos]
      have : (2 : ℝ) ≤ ((6 * N : ℕ) : ℝ) := by exact_mod_cast hM
      nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos) hlt'
    rw [hd]; linarith
  let L : Fin 2 → Finset ℕ := fun i => (Finset.range (6 * N)).filter (fun l =>
    ∃ t, 0 ≤ t ∧ t ≤ cutoff ∧ run i t = EvacuationDisk.WirelessLower.gridPt (6 * N) l)
  have hcount : ∀ i, ((L i).card : ℝ) * d ≤ cutoff - 1 + d := fun i =>
    LemmasDiskPriorityTwo.count_one (hstart i) (hspeed i) hM (L i)
      (fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1) hcut
      (fun l hl => (Finset.mem_filter.mp hl).2)
  let U : Finset ℕ := Finset.univ.biUnion L
  have hUcard : U.card ≤ (L 0).card + (L 1).card := by
    have := Finset.card_biUnion_le (s := Finset.univ) (t := L)
    rwa [Fin.sum_univ_two] at this
  have hUN : U.card < N := by
    have h1 : (U.card : ℝ) ≤ (L 0).card + (L 1).card := by exact_mod_cast hUcard
    have h2 : (U.card : ℝ) * d < (N : ℝ) * d := by
      have := hcount 0
      have := hcount 1
      have : (U.card : ℝ) * d ≤ ((L 0).card + (L 1).card) * d :=
        mul_le_mul_of_nonneg_right h1 hdpos.le
      nlinarith
    have : (U.card : ℝ) < N := lt_of_mul_lt_mul_right h2 hdpos.le
    exact_mod_cast this
  have himg : (U.image (fun l => l % N)).card < (Finset.range N).card := by
    rw [Finset.card_range]; exact lt_of_le_of_lt Finset.card_image_le hUN
  obtain ⟨r, hr, hrU⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
  have hrN : r < N := Finset.mem_range.mp hr
  refine ⟨fun a => EvacuationDisk.WirelessLower.gridPt (6 * N) (r + N * (a : ℕ)),
    hex_geometry hN0 r, ?_⟩
  intro a i t ht0 htc heq
  apply hrU
  have ha : N * (a : ℕ) ≤ N * 5 := Nat.mul_le_mul_left _ (by omega)
  have hl : r + N * (a : ℕ) < 6 * N := by omega
  have hmem : r + N * (a : ℕ) ∈ U :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, t, ht0, htc, heq⟩⟩
  refine Finset.mem_image.mpr ⟨_, hmem, ?_⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrN]

end MobilityMatters.Survey.Evacuation.DiskTwoF2f
