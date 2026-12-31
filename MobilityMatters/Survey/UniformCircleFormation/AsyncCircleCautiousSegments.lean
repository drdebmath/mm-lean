module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CautioussegPathcriticalLine
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CautioussegMemSegment

@[expose] public section

/-!
# Radial segments for cautious moves

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.2.1, pp. 33–34 | `cautious_command_segment` | PROVED |
| Flocchini2017Uniform, §4.2.1, pp. 33–34 | `cautious_look_track` | PROVED |
| Flocchini2017Uniform, Lemmas 5.3.3, 5.3.8–5.3.9 | `cautious_tracks_disjoint` | PROVED |

Every candidate of `cautiousDest` (the endpoint, the critical points on the ray and their
midpoints) lies on the line through the centre and the robot; the endpoint is itself a candidate
unless the robot is already there, so the selected nearest candidate lies on the segment to the
endpoint (`cautiousDest_segment_spec`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The endpoint of a cautious move: the foot on the radial ray when `dir` is true, the anti-foot when it is false. -/
def cautiousEndpoint (S : Finset P) (dir : Bool) (x : P) : P :=
  if dir then foot S x else antiFoot S x

/-- The initial track of robot `i`: the segment from `a i` to the cautious endpoint if `i` is a mover, and the single point `a i` otherwise. -/
def cautiousTrack {n : ℕ} (S : Finset P) (a : Fin n → P) (dir : Bool)
    (movers : Finset (Fin n)) (i : Fin n) : Set P :=
  segment ℝ (a i) (if i ∈ movers then cautiousEndpoint S dir (a i) else a i)

/-- Distance between two points of the line `c + t • v`: `|t - k| * ‖v‖`. -/
theorem cautiousSeg_dist_line (c v : P) (t k : ℝ) :
    dist (c + t • v) (c + k • v) = |t - k| * ‖v‖ :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.dist_line_smul_shared c v t k

/-- The cautious endpoint lies on the line through the centre of `S` and `x`. -/
theorem cautiousSeg_endpoint_line (S : Finset P) (dir : Bool) (x : P) :
    ∃ k : ℝ, cautiousEndpoint S dir x = center S + k • (x - center S) := by
  unfold cautiousEndpoint foot antiFoot
  cases dir
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

open Classical in
/-- If `e` lies on the line through the centre of `S` and `x`, every point of `insert e (pathCritical S C e x)` does too. -/
theorem cautiousSeg_pathCritical_line {S C : Finset P} {e x q : P}
    (he : ∃ k : ℝ, e = center S + k • (x - center S))
    (hq : q ∈ insert e (pathCritical S C e x)) :
    ∃ t : ℝ, q = center S + t • (x - center S) :=
  pathCritical_line_shared he hq

/-- On the line `c + k • v`, a point `c + t • v` strictly closer to `c + k • v` than `c + v` is, and no farther from `c + v` than `c + k • v` is, lies on the segment from `c + v` to `c + k • v`. -/
theorem cautiousSeg_mem_segment {c v : P} {t k : ℝ}
    (h1 : dist (c + t • v) (c + k • v) < dist (c + v) (c + k • v))
    (h2 : dist (c + v) (c + t • v) ≤ dist (c + v) (c + k • v)) :
    c + t • v ∈ segment ℝ (c + v) (c + k • v) :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.mem_segment_line_shared h1 h2

/-- The segment and selection facts of one cautious command, without annulus hypotheses. -/
theorem cautiousDest_segment_spec {S M C : Finset P} {dir : Bool} {x d : P}
    (hd : d ∈ cautiousDest S M C dir x) :
    d ∈ segment ℝ x (cautiousEndpoint S dir x) ∧
      (d ≠ x → x ∈ M ∧ (if dir then ∀ y ∈ M, dist x (center S) ≤ dist y (center S)
        else ∀ y ∈ M, dist y (center S) ≤ dist x (center S))) := by
  unfold cautiousDest at hd
  by_cases hxM : x ∈ M
  swap
  · rw [ite_eq_right hxM, Set.mem_singleton_iff] at hd
    subst hd
    exact ⟨left_mem_segment _ _ _, fun h => (h rfl).elim⟩
  rw [ite_eq_left hxM] at hd
  dsimp only at hd
  rw [show (if dir then foot S x else antiFoot S x) = cautiousEndpoint S dir x from rfl] at hd
  have hline := cautiousSeg_endpoint_line S dir x
  generalize cautiousEndpoint S dir x = e at hd hline ⊢
  by_cases hfar : (if dir then ∀ y ∈ M, dist x (center S) ≤ dist y (center S)
      else ∀ y ∈ M, dist y (center S) ≤ dist x (center S))
  swap
  · rw [ite_eq_right hfar, Set.mem_singleton_iff] at hd
    subst hd
    exact ⟨left_mem_segment _ _ _, fun h => (h rfl).elim⟩
  rw [ite_eq_left hfar] at hd
  refine ⟨?_, fun _ => ⟨hxM, hfar⟩⟩
  split_ifs at hd with hne
  · obtain ⟨hdc, hmin⟩ := hd
    obtain ⟨hdmem, hdlt⟩ := Finset.mem_filter.mp hdc
    have hxe : dist x e ≠ 0 := by
      intro h0; rw [h0] at hdlt; exact absurd hdlt (not_lt.mpr dist_nonneg)
    have hecand : e ∈ (insert e (pathCritical S C e x)).filter fun q => dist q e < dist x e :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by
        rw [dist_self]; exact lt_of_le_of_ne dist_nonneg (Ne.symm hxe)⟩
    have hle := hmin e hecand
    obtain ⟨t, rfl⟩ := cautiousSeg_pathCritical_line hline hdmem
    obtain ⟨k, rfl⟩ := hline
    have ex : x = center S + (x - center S) := by abel
    rw [ex] at hdlt hle ⊢
    simp only [add_sub_cancel_left] at hdlt hle ⊢
    exact cautiousSeg_mem_segment hdlt hle
  · rw [Set.mem_singleton_iff] at hd
    subst hd
    exact right_mem_segment _ _ _

/-- For `y` different from the centre of `S`, the distance from `y` to the point at radius `ρ` on its ray is `|dist y (center S) - ρ|`. -/
theorem cautiousSeg_dist_endpoint {S : Finset P} {y : P} {ρ : ℝ} (hy : y ≠ center S) :
    dist y (center S + (ρ / dist y (center S)) • (y - center S)) = |dist y (center S) - ρ| := by
  have hpos : 0 < dist y (center S) := dist_pos.mpr hy
  rw [dist_eq_norm, show y - (center S + (ρ / dist y (center S)) • (y - center S)) =
      (1 - ρ / dist y (center S)) • (y - center S) by module, norm_smul, Real.norm_eq_abs,
    ← dist_eq_norm, show (1 - ρ / dist y (center S)) = (dist y (center S) - ρ) / dist y (center S) by
      field_simp, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

/-- A nontrivial cautious command moves toward the prescribed endpoint from maximal remaining distance. -/
theorem cautious_command_segment {S M C : Finset P} {dir : Bool} {x d : P}
    (hr : 0 < radius S) (hx : x ≠ center S)
    (hinner : radius S / 3 ≤ dist x (center S))
    (houter : dist x (center S) ≤ radius S)
    (hd : d ∈ cautiousDest S M C dir x) :
    d ∈ segment ℝ x (cautiousEndpoint S dir x) ∧
      (d ≠ x → x ∈ M ∧
        ∀ y ∈ M, radius S / 3 ≤ dist y (center S) → dist y (center S) ≤ radius S →
          dist y (cautiousEndpoint S dir y) ≤ dist x (cautiousEndpoint S dir x)) := by
  obtain ⟨hseg, hsel⟩ := cautiousDest_segment_spec hd
  refine ⟨hseg, fun hne => ⟨(hsel hne).1, ?_⟩⟩
  have hfar := (hsel hne).2
  intro y hy hyi hyo
  have hyc : y ≠ center S := by
    intro h; rw [h, dist_self] at hyi; linarith
  cases dir
  · simp only [Bool.false_eq_true, ite_false] at hfar
    simp only [cautiousEndpoint, antiFoot, Bool.false_eq_true, ite_false]
    rw [cautiousSeg_dist_endpoint hyc, cautiousSeg_dist_endpoint hx,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith [hfar y hy]
  · simp only [ite_true] at hfar
    simp only [cautiousEndpoint, foot, ite_true]
    rw [cautiousSeg_dist_endpoint hyc, cautiousSeg_dist_endpoint hx,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith [hfar y hy]

/-- At a snapshot in a cautious prefix the fresh segment is inside the initial track. -/
theorem cautious_look_track {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {u s : ℕ} {dir : Bool} {movers : Finset (Fin n)}
    (hp : CautiousPrefix W Fs r u s dir movers)
    (hr : 0 < radius (cfgAt r u)) (hI : Function.Injective (r.posAt s))
    {i : Fin n} (hi : r.posAt s i ∈ cautiousTrack (cfgAt r u) (r.posAt u) dir movers i)
    {d : P} (hd : d ∈ genDest W Fs Cr (cfgAt r s) (r.posAt s i)) :
    segment ℝ (r.posAt s i) d ⊆ cautiousTrack (cfgAt r u) (r.posAt u) dir movers i := by
  have _hr := hr
  obtain ⟨hjob, -, -, hfeet, -⟩ := hp.2 s hp.1 le_rfl
  rw [genDest_eq_cautiousDest hjob] at hd
  have hconv := convex_segment (𝕜 := ℝ) (r.posAt u i)
    (if i ∈ movers then cautiousEndpoint (cfgAt r u) dir (r.posAt u i) else r.posAt u i)
  by_cases hmi : i ∈ movers
  · obtain ⟨hseg, -⟩ := cautiousDest_segment_spec hd
    have hE : cautiousEndpoint (cfgAt r s) dir (r.posAt s i) =
        (if i ∈ movers then cautiousEndpoint (cfgAt r u) dir (r.posAt u i) else r.posAt u i) := by
      rw [ite_eq_left hmi]
      obtain ⟨hf, ha⟩ := hfeet i hmi
      cases dir
      · simp only [cautiousEndpoint, Bool.false_eq_true, ite_false]; exact ha
      · simp only [cautiousEndpoint, ite_true]; exact hf
    rw [hE] at hseg
    have hdT : d ∈ cautiousTrack (cfgAt r u) (r.posAt u) dir movers i :=
      (hconv.segment_subset hi (right_mem_segment _ _ _)) hseg
    exact hconv.segment_subset hi hdT
  · have hnot : r.posAt s i ∉ movers.image (r.posAt s) := by
      intro h
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
      exact hmi (hI hji ▸ hj)
    have hdx : d = r.posAt s i := by
      unfold cautiousDest at hd
      rw [ite_eq_right hnot, Set.mem_singleton_iff] at hd
      exact hd
    subst hdx
    rw [segment_same]
    exact Set.singleton_subset_iff.mpr hi

/-- The positive radial tracks of distinct initial rays are disjoint. -/
theorem cautious_tracks_disjoint {n : ℕ} {S : Finset P} {a : Fin n → P}
    {dir : Bool} {movers : Finset (Fin n)}
    (hr : 0 < radius S)
    (hsep : ∀ i j, i ≠ j → ¬ SameRay ℝ (a i - center S) (a j - center S))
    (hcen : ∀ i, a i ≠ center S) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (cautiousTrack S a dir movers i) (cautiousTrack S a dir movers j) := by
  have hpos : ∀ l, ∀ p ∈ cautiousTrack S a dir movers l,
      ∃ α : ℝ, 0 < α ∧ p - center S = α • (a l - center S) := by
    intro l p hp
    have hd : 0 < dist (a l) (center S) := dist_pos.mpr (hcen l)
    obtain ⟨k, hk, hE⟩ : ∃ k : ℝ, 0 < k ∧
        (if l ∈ movers then cautiousEndpoint S dir (a l) else a l) =
          center S + k • (a l - center S) := by
      split_ifs
      · cases dir
        · exact ⟨radius S / 3 / dist (a l) (center S), by positivity, rfl⟩
        · exact ⟨radius S / dist (a l) (center S), by positivity, rfl⟩
      · exact ⟨1, one_pos, by rw [one_smul]; abel⟩
    unfold cautiousTrack at hp
    rw [hE] at hp
    obtain ⟨θ1, θ2, h1, h2, h12, rfl⟩ := hp
    refine ⟨θ1 + θ2 * k, ?_, ?_⟩
    · rcases h1.lt_or_eq with h1 | h1
      · positivity
      · have : θ2 = 1 := by linarith
        subst this; nlinarith
    · rw [show θ1 = 1 - θ2 by linarith]
      module
  rw [Set.disjoint_left]
  intro p hpi hpj
  obtain ⟨α, hα, hpα⟩ := hpos i p hpi
  obtain ⟨β, hβ, hpβ⟩ := hpos j p hpj
  exact hsep i j hij (Or.inr (Or.inr ⟨α, β, hα, hβ, by rw [← hpα, ← hpβ]⟩))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
