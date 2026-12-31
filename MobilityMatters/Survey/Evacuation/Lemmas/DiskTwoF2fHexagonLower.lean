module

public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fUnvisitedHexagon
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Techniques.Trajectories.LightCone
public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Hits
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# Two face-to-face robots on the disk: the hexagon adversary

Czyzowicz2020FaceToFace, Theorems 3.1 and 3.3, pp. 15–17 → `lower_of_unvisited_hexagon` →
PROVED. The theorem takes the geometric selection of Theorem 3.3 as its argument `hexagon`; that
hypothesis is proved as `unvisited_hexagon` (`Lemmas/DiskTwoF2fUnvisitedHexagon.lean`), and the
row `obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0` (`Rows/DiskTwoF2f.lean`) applies
`lower_of_unvisited_hexagon unvisited_hexagon`, so the row is unconditional.

| Source | Lean name | Status |
|---|---|---|
| Czyzowicz2020FaceToFace, Thm 3.1 (hexagon, two robots) with Claim 3.2, pp. 15–16 | `TwoRuns.hexagon_bound` | PROVED |
| Czyzowicz2020FaceToFace, Thm 3.3 (disk, `3 + π/6 + √3`), pp. 16–17 | `lower_of_unvisited_hexagon` | PROVED (its argument `hexagon` is `unvisited_hexagon`) |

**The runs.** For an algorithm of the generated model `model_disk_two_f2f` that solves every
admitted instance, the runs `run p` of the one-exit instances `oInst p` (`p` on the unit circle)
start at the centre, have unit speed, are face-to-face causal in the weakest reading
`Cone.F2FCausal` (implied by the generated `CommOk .f2f`), and let every robot visit the exit
by the absolute deadline `T` (audit #223, EF2) (`TwoRuns`, `two_f2f_runs`). `F p` is the first
time a robot is at `p` in the run of `p` (`team_hit_spec`); runs agree up to both first hits
(`Cone.agree_before`).

**The proof** (`TwoRuns.hexagon_bound`, for every cutoff `1 ≤ c < 1 + π/6`: `T ≥ c + 2 + √3`).
* A late reference exit: in a hexagon, the vertex of latest `F` has `F > c`, since six hits
  in `[1, c]` by two robots put two vertices (at distance `≥ 1`) on one path (`late_vertex`).
* The unvisited hexagon of the reference run (the argument `hexagon`): every vertex has
  `F > c`, by agreement until both first hits.
* Theorem 3.1 in the run of the vertex `w` of latest `F`, through the fifth hit time `t`: the
  two-robot pigeonhole gives `t > c + 2`; then either `t ≥ c + 1 + √3`, or `w` is far from the
  fifth vertex, or the far vertices of the fifth vertex are among the first four. In the last
  case the fifth finder has visited at most one of them, the later `v*` of two far vertices found
  by the other robot has `F v* > c + 1`, and the light cones of both discoveries
  (`Cone.cone_lemma`) do not reach the fifth finder before `t`: it moves as in the run of `v*`,
  which it has not visited, and needs `√3` more (Claim 3.2, via the cone instead of a meeting).
* `c → 1 + π/6`: the deadline is the constant `T`, its expectation is `T`.

**Model reading.** EF2 (absolute deadline), f2f default; SE-f2f-hop is immaterial with two
robots and one exit; no deviation of audit #223 binds this lower bound.
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoF2f

open MobilityMatters.Formalization MobilityMatters.Search

/-- The runs of the one-exit instances of two face-to-face robots, with deadline `T`. -/
structure TwoRuns (run : DiskPoint → Fin 2 → ℝ → DiskPoint) (T : ℝ) : Prop where
  start : ∀ p, DiskExit p → ∀ i, run p i 0 = 0
  speed : ∀ p, DiskExit p → ∀ i, SpeedBounded 1 (run p i)
  causal : ∀ p q, DiskExit p → DiskExit q →
    MobilityMatters.Survey.EvacuationRows.Cone.F2FCausal (run p) (run q) p q
  reach : ∀ p, DiskExit p → ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run p i t = p

/-- For every point `p`, there is a time `F` such that, if `p` is an exit, then `F ≥ 1`, some robot is at `p` at time `F` in the run of `p`, and no robot is at `p` earlier. The proof takes the earliest hit from `team_hit_spec`; `F ≥ 1` holds because exits lie on the unit circle and speed is at most `1`. For a non-exit the claim is vacuous. -/
theorem TwoRuns.first {run : DiskPoint → Fin 2 → ℝ → DiskPoint} {T : ℝ} (h : TwoRuns run T)
    (p : DiskPoint) :
    ∃ F : ℝ, DiskExit p → 1 ≤ F ∧ (∃ i, run p i F = p) ∧
      ∀ i t, 0 ≤ t → run p i t = p → F ≤ t := by
  by_cases hp : DiskExit p
  · obtain ⟨F, hF0, ⟨i, hi⟩, hmin⟩ :=
      MobilityMatters.Survey.EvacuationDisk.WirelessLower.team_hit_spec (by norm_num : 0 < 2)
        (h.speed p hp)
        (fun i => by obtain ⟨t, ht0, -, ht⟩ := h.reach p hp i; exact ⟨t, ht0, ht⟩)
    exact ⟨F, fun _ => ⟨MobilityMatters.Survey.EvacuationDisk.WirelessLower.one_le_of_hit
      (h.start p hp i) (h.speed p hp i) hp hF0 hi, ⟨i, hi⟩, hmin⟩⟩
  · exact ⟨0, fun h' => absurd h' hp⟩

/-- The first-discovery times. -/
noncomputable def TwoRuns.F {run : DiskPoint → Fin 2 → ℝ → DiskPoint} {T : ℝ}
    (h : TwoRuns run T) (p : DiskPoint) : ℝ :=
  (h.first p).choose

/-- Specification of the first-discovery time `h.F p` for an exit `p`: it is at least `1`, some robot is at `p` at that time in the run of `p`, and every visit of `p` by any robot at a time `t ≥ 0` happens at or after `h.F p`. -/
private theorem TwoRuns.F_spec {run : DiskPoint → Fin 2 → ℝ → DiskPoint} {T : ℝ} (h : TwoRuns run T)
    {p : DiskPoint} (hp : DiskExit p) :
    1 ≤ h.F p ∧ (∃ i, run p i (h.F p) = p) ∧ ∀ i t, 0 ≤ t → run p i t = p → h.F p ≤ t :=
  (h.first p).choose_spec hp

/-- **The runs agree up to both first discoveries.** -/
private theorem TwoRuns.agree {run : DiskPoint → Fin 2 → ℝ → DiskPoint} {T : ℝ} (h : TwoRuns run T)
    {p q : DiskPoint} (hp : DiskExit p) (hq : DiskExit q) (i : Fin 2) {t : ℝ} (ht0 : 0 ≤ t)
    (htp : t ≤ h.F p) (htq : t ≤ h.F q) : run p i t = run q i t := by
  have hp1 := (h.F_spec hp).1
  have hq1 := (h.F_spec hq).1
  exact MobilityMatters.Survey.EvacuationRows.Cone.agree_before (fun i => h.speed p hp i)
    (fun i => h.speed q hq i) (fun i => (h.start p hp i).trans (h.start q hq i).symm)
    (fun j t ht hv => (h.F_spec hp).2.2 j t ht hv) (fun j t ht hv => (h.F_spec hq).2.2 j t ht hv)
    (h.causal p q hp hq) (lt_min (by linarith) (by linarith)) i ht0 (le_min htp htq)

/-- The discovery of an earlier exit happens in a later run as well. -/
private theorem TwoRuns.hit_in {run : DiskPoint → Fin 2 → ℝ → DiskPoint} {T : ℝ} (h : TwoRuns run T)
    {p q : DiskPoint} (hp : DiskExit p) (hq : DiskExit q) (hle : h.F p ≤ h.F q) :
    ∃ i, run q i (h.F p) = p := by
  obtain ⟨hp1, ⟨i, hi⟩, -⟩ := h.F_spec hp
  exact ⟨i, (h.agree hp hq i (by linarith) le_rfl hle).symm.trans hi⟩

/-- In the run of `q`, up to `F q`, the exit `p` is visited only from `F p` on. -/
private theorem TwoRuns.visit_ge {run : DiskPoint → Fin 2 → ℝ → DiskPoint} {T : ℝ} (h : TwoRuns run T)
    {p q : DiskPoint} (hp : DiskExit p) (hq : DiskExit q) {i : Fin 2} {s : ℝ} (hs0 : 0 ≤ s)
    (hsq : s ≤ h.F q) (hv : run q i s = p) : h.F p ≤ s := by
  by_contra hlt
  push Not at hlt
  have := h.agree hp hq i hs0 hlt.le hsq
  exact absurd ((h.F_spec hp).2.2 i s hs0 (this.trans hv)) (not_le.mpr hlt)

/-- Two visits of points at distance `d` along a unit-speed path are `d` apart in time. -/
private theorem visit_sep {γ : ℝ → DiskPoint} (hγ : SpeedBounded 1 γ) {s u : ℝ} (hs : 0 ≤ s)
    (hsu : s ≤ u) {x y : DiskPoint} (hx : γ s = x) (hy : γ u = y) : dist x y ≤ u - s := by
  have := hγ s u hs hsu
  rw [hx, hy, one_mul] at this
  exact this

/-- Absolute-value form of `visit_sep`: if a path `γ` of speed at most `1` is at `x` at time `s ≥ 0` and at `y` at time `u ≥ 0` (in either order), then `dist x y ≤ |s - u|`. -/
private theorem visit_sep_abs {γ : ℝ → DiskPoint} (hγ : SpeedBounded 1 γ) {s u : ℝ} (hs : 0 ≤ s)
    (hu : 0 ≤ u) {x y : DiskPoint} (hx : γ s = x) (hy : γ u = y) : dist x y ≤ |s - u| := by
  have := MobilityMatters.Survey.EvacuationRows.Cone.lip_abs hγ hs hu
  rwa [hx, hy] at this

/-- Three times in `(c, t]`, pairwise at least `1` apart, give `t > c + 2`. -/
private theorem three_spread {c t x y z : ℝ} (hx : c < x) (hy : c < y) (hz : c < z) (hx' : x ≤ t)
    (hy' : y ≤ t) (hz' : z ≤ t) (hxy : 1 ≤ |x - y|) (hxz : 1 ≤ |x - z|) (hyz : 1 ≤ |y - z|) :
    c + 2 < t := by
  rcases le_abs'.mp hxy with h1 | h1 <;> rcases le_abs'.mp hxz with h2 | h2 <;>
    rcases le_abs'.mp hyz with h3 | h3 <;> linarith

/-- In `Fin 2`, two elements that both differ from `f` are equal. Used to say that two vertices not found by the fifth finder are found by the same other robot. -/
private theorem fin_two_eq {a b f : Fin 2} (ha : a ≠ f) (hb : b ≠ f) : a = b := by
  fin_cases a <;> fin_cases b <;> fin_cases f <;> simp_all

/-- **A late vertex**: in a hexagon, some vertex is first found after the cutoff `c < 2`. -/
private theorem TwoRuns.late_vertex {run : DiskPoint → Fin 2 → ℝ → DiskPoint} {T : ℝ}
    (h : TwoRuns run T) {v : Fin 6 → DiskPoint} (hv : HexagonGeometry v) {c : ℝ} (hc : c < 2) :
    ∃ a, c < h.F (v a) := by
  classical
  obtain ⟨a, -, hamax⟩ := Finset.exists_max_image Finset.univ (fun b => h.F (v b))
    ⟨0, Finset.mem_univ _⟩
  refine ⟨a, ?_⟩
  by_contra hle
  push Not at hle
  have hfd : ∀ b, ∃ i, run (v a) i (h.F (v b)) = v b := fun b =>
    h.hit_in (hv.1 b) (hv.1 a) (hamax b (Finset.mem_univ _))
  choose fd hfd using hfd
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt fd (by simp)
  have hx1 := (h.F_spec (hv.1 x)).1
  have hy1 := (h.F_spec (hv.1 y)).1
  have hxc := (hamax x (Finset.mem_univ _)).trans hle
  have hyc := (hamax y (Finset.mem_univ _)).trans hle
  have hd := hv.2.1 x y hxy
  have hs := visit_sep_abs (h.speed (v a) (hv.1 a) (fd x)) (by linarith : (0 : ℝ) ≤ h.F (v x))
    (by linarith : (0 : ℝ) ≤ h.F (v y)) (x := v x) (y := v y) (hfd x) (by rw [hfxy]; exact hfd y)
  have := le_trans hd hs
  rcases le_abs'.mp this with h1 | h1 <;> linarith

/-- **Theorem 3.1 of Czyzowicz2020FaceToFace in the disk** (with Claim 3.2 through the light
cone): for every cutoff `1 ≤ c < 1 + π/6`, an unvisited hexagon forces `T ≥ c + 2 + √3`. -/
private theorem TwoRuns.hexagon_bound {run : DiskPoint → Fin 2 → ℝ → DiskPoint} {T : ℝ}
    (h : TwoRuns run T)
    (hexagon : ∀ (run : Fin 2 → ℝ → DiskPoint) (cutoff : ℝ),
      1 ≤ cutoff → cutoff < 1 + Real.pi / 6 →
      (∀ i, run i 0 = 0) → (∀ i, SpeedBounded 1 (run i)) →
      ∃ v : Fin 6 → DiskPoint, HexagonGeometry v ∧
        ∀ a i t, 0 ≤ t → t ≤ cutoff → run i t ≠ v a)
    {c : ℝ} (hc1 : 1 ≤ c) (hc : c < 1 + Real.pi / 6) : c + 2 + Real.sqrt 3 ≤ T := by
  classical
  have hpi := Real.pi_lt_four
  have hc2 : c < 2 := by linarith
  -- a hexagon, and its latest vertex
  have hp0 : DiskExit (!₂[1, 0] : DiskPoint) := MobilityMatters.Assemble.Search.Compose.diskExit_one
  obtain ⟨v0, hv0, -⟩ := hexagon (run !₂[1, 0]) c hc1 hc (h.start _ hp0) (h.speed _ hp0)
  obtain ⟨a0, ha0⟩ := h.late_vertex hv0 hc2
  set u := v0 a0 with hu
  have huE : DiskExit u := hv0.1 a0
  -- the unvisited hexagon of the reference run
  obtain ⟨v, hv, hun⟩ := hexagon (run u) c hc1 hc (h.start _ huE) (h.speed _ huE)
  have hvE : ∀ a, DiskExit (v a) := hv.1
  have hlate : ∀ a, c < h.F (v a) := by
    intro a
    by_contra hle
    push Not at hle
    obtain ⟨i, hi⟩ := h.hit_in (hvE a) huE (by linarith)
    exact hun a i (h.F (v a)) (by linarith [(h.F_spec (hvE a)).1]) hle hi
  -- the sixth and the fifth vertex
  obtain ⟨a6, -, h6⟩ := Finset.exists_max_image Finset.univ (fun b => h.F (v b))
    ⟨0, Finset.mem_univ _⟩
  have hne5 : (Finset.univ.erase a6).Nonempty := by
    refine ⟨if a6 = 0 then 1 else 0, ?_⟩
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    split_ifs with h0
    · rw [h0]; decide
    · exact Ne.symm h0
  obtain ⟨a5, ha5, h5⟩ := Finset.exists_max_image (Finset.univ.erase a6)
    (fun b => h.F (v b)) hne5
  have ha56 : a5 ≠ a6 := Finset.ne_of_mem_erase ha5
  set w := v a6 with hw
  have hwE : DiskExit w := hvE a6
  set t := h.F (v a5) with ht
  have hle6 : ∀ b, h.F (v b) ≤ h.F w := fun b => h6 b (Finset.mem_univ _)
  have hle5 : ∀ b, b ≠ a6 → h.F (v b) ≤ t := fun b hb =>
    h5 b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩)
  have htw : t ≤ h.F w := hle6 a5
  -- the finders, in the run of `w`
  have hfd : ∀ b, ∃ i, run w i (h.F (v b)) = v b := fun b => h.hit_in (hvE b) hwE (hle6 b)
  choose fd hfd using hfd
  have hF1 : ∀ b, 1 ≤ h.F (v b) := fun b => (h.F_spec (hvE b)).1
  have hspW : ∀ i, SpeedBounded 1 (run w i) := h.speed w hwE
  -- the pigeonhole: `t > c + 2`
  have ht2 : c + 2 < t := by
    obtain ⟨r, -, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := Finset.univ.erase a6) (t := (Finset.univ : Finset (Fin 2))) (f := fd) (n := 2)
      (fun _ _ => Finset.mem_univ _) (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hr
    simp only [Finset.mem_filter, Finset.mem_erase] at hx hy hz
    have sep : ∀ b b', b ≠ b' → fd b = r → fd b' = r → 1 ≤ |h.F (v b) - h.F (v b')| := by
      intro b b' hbb' hb hb'
      refine le_trans (hv.2.1 b b' hbb') (visit_sep_abs (hspW r)
        (by linarith [hF1 b]) (by linarith [hF1 b']) ?_ ?_)
      · rw [← hb]; exact hfd b
      · rw [← hb']; exact hfd b'
    exact three_spread (hlate x) (hlate y) (hlate z) (hle5 x hx.1.1) (hle5 y hy.1.1)
      (hle5 z hz.1.1) (sep x y hxy hx.2 hy.2) (sep x z hxz hx.2 hz.2) (sep y z hyz hy.2 hz.2)
  -- the fifth finder and its trip to `w`
  set f := fd a5 with hf
  have hft : run w f t = v a5 := hfd a5
  have hd56 : 1 ≤ dist (v a5) w := hv.2.1 a5 a6 ha56
  have htrip : ∀ x : DiskPoint, ∀ s, t ≤ s → run w f s = x → dist (v a5) x ≤ s - t := by
    intro x s hts hs
    exact visit_sep (hspW f) (by linarith) hts hft hs
  obtain ⟨sw, hsw0, hswT, hsw⟩ := h.reach w hwE f
  have hswF : h.F w ≤ sw := (h.F_spec hwE).2.2 f sw hsw0 hsw
  have hT1 : t + dist (v a5) w ≤ T := by
    have := htrip w sw (by linarith) hsw
    linarith
  have hs3 := Real.sqrt_nonneg 3
  by_cases hA : c + 1 + Real.sqrt 3 ≤ t
  · linarith
  push Not at hA
  by_cases hB : Real.sqrt 3 ≤ dist (v a5) w
  · linarith
  push Not at hB
  -- the far vertices of the fifth vertex are among the first four
  obtain ⟨far, hcard, ha5far, hfar⟩ := hv.2.2 a5
  have h6far : a6 ∉ far := fun hm => absurd (hfar a6 hm) (not_le.mpr hB)
  have hfarle : ∀ b ∈ far, h.F (v b) ≤ t := fun b hb => hle5 b (fun he => h6far (he ▸ hb))
  -- the fifth finder visits at most one of them by `t`
  set Vis : Fin 6 → Prop := fun b => ∃ s, 0 ≤ s ∧ s ≤ t ∧ run w f s = v b with hVis
  have hvisF : ∀ b s, 0 ≤ s → s ≤ t → run w f s = v b → h.F (v b) ≤ s := fun b s hs0 hst hs =>
    h.visit_ge (hvE b) hwE hs0 (hst.trans htw) hs
  have hone : (far.filter Vis).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    simp only [Finset.mem_filter] at hx hy
    obtain ⟨hxf, sx, hsx0, hsxt, hsx⟩ := hx
    obtain ⟨hyf, sy, hsy0, hsyt, hsy⟩ := hy
    have hxF := (hlate x).trans_le (hvisF x sx hsx0 hsxt hsx)
    have hyF := (hlate y).trans_le (hvisF y sy hsy0 hsyt hsy)
    have key : ∀ b b' s s', b ∈ far → b' ∈ far → b ≠ b' → 0 ≤ s → s ≤ s' → s' ≤ t →
        c < s → run w f s = v b → run w f s' = v b' → False := by
      intro b b' s s' hb hb' hbb' hs0 hss' hs't hcs hs hs'
      have h1 := le_trans (hv.2.1 b b' hbb') (visit_sep (hspW f) hs0 hss' hs hs')
      have h2 := visit_sep (hspW f) (by linarith) hs't hs' hft
      have h3 := hfar b' hb'
      rw [dist_comm] at h3
      linarith
    rcases le_total sx sy with hle | hle
    · exact key x y sx sy hxf hyf hxy hsx0 hle hsyt hxF hsx hsy
    · exact key y x sy sx hyf hxf (Ne.symm hxy) hsy0 hle hsxt hyF hsy hsx
  have htwo : 1 < (far.filter (fun b => ¬ Vis b)).card := by
    have := Finset.card_filter_add_card_filter_not (s := far) (p := Vis)
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
  simp only [Finset.mem_filter] at hx hy
  -- they are found by the other robot
  have hother : ∀ b ∈ far, ¬ Vis b → fd b ≠ f := by
    intro b hb hnv hbf
    exact hnv ⟨h.F (v b), by linarith [hF1 b], hfarle b hb, by rw [← hbf]; exact hfd b⟩
  have hgg : fd x = fd y := fin_two_eq (hother x hx.1 hx.2) (hother y hy.1 hy.2)
  -- the later of the two, `v*`
  have main : ∀ x y, x ∈ far ∧ ¬ Vis x → y ∈ far ∧ ¬ Vis y → x ≠ y → fd x = fd y →
      h.F (v x) ≤ h.F (v y) → c + 2 + Real.sqrt 3 ≤ T := by
    intro x y hx hy hxy hgg hxyF
    have hyE := hvE y
    set ts := h.F (v y) with hts
    have hts1 : c + 1 < ts := by
      have := le_trans (hv.2.1 x y hxy) (visit_sep (hspW (fd x)) (by linarith [hF1 x]) hxyF
        (hfd x) (by rw [hgg]; exact hfd y))
      linarith [hlate x]
    have hyfar := hfar y hy.1
    -- the fifth finder moves alike in the runs of `w` and `v*` up to `t`
    have hagree : ∀ s, 0 ≤ s → s ≤ t → run w f s = run (v y) f s := by
      intro s hs0 hst
      by_contra hne
      have hcone := MobilityMatters.Survey.EvacuationRows.Cone.cone_lemma
        (γa := run w) (γb := run (v y)) (va := w) (vb := v y) (Fa := h.F w) (Fb := ts)
        (h.speed w hwE) (h.speed (v y) hyE)
        (fun i => (h.start w hwE i).trans (h.start (v y) hyE i).symm)
        (fun j s hs hv => (h.F_spec hwE).2.2 j s hs hv)
        (fun j s hs hv => (h.F_spec hyE).2.2 j s hs hv) (h.causal w (v y) hwE hyE) f hs0 hne
      have hback := visit_sep (hspW f) hs0 hst rfl hft
      rcases hcone with hc' | hc'
      · have := dist_triangle (v a5) (run w f s) w
        rw [dist_comm] at hback
        linarith
      · have := dist_triangle (v a5) (run w f s) (v y)
        rw [dist_comm] at hback
        linarith
    obtain ⟨sy, hsy0, hsyT, hsy⟩ := h.reach (v y) hyE f
    rcases le_or_gt sy t with hle | hlt
    · exact absurd ⟨sy, hsy0, hle, (hagree sy hsy0 hle).trans hsy⟩ hy.2
    · have hat : run (v y) f t = v a5 := (hagree t (by linarith) le_rfl).symm.trans hft
      have := visit_sep (h.speed (v y) hyE f) (by linarith) hlt.le hat hsy
      linarith
  rcases le_total (h.F (v x)) (h.F (v y)) with hle | hle
  · exact main x y hx hy hxy hgg hle
  · exact main y x hy hx (Ne.symm hxy) hgg.symm hle

open MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose in
/-- The instance of `disk_two_f2f` with the exit `p`. -/
noncomputable def oInst (p : DiskPoint) : SearchInstance :=
  { instanceOf .disk .one 2 with hidden := p, exits := {p} }

open MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose in
/-- For every exit `p` of the disk, the one-exit instance `oInst p` is well-formed (admitted) for `parts_disk_two_f2f`: the hidden point and the single exit are `p`, there is exactly one exit, and no robot is faulty. -/
private theorem oInst_wf {p : DiskPoint} (hp : DiskExit p) :
    WellFormed Models.parts_disk_two_f2f (oInst p) := by
  refine ⟨rfl, ?_, ⟨hp, rfl, rfl, Finset.mem_singleton_self _⟩, by simp [oInst, instanceOf],
    by simp [oInst, instanceOf], ?_,
    trivial, fun h => nomatch h⟩
  · show ({p} : Finset DiskPoint).card = 1; simp
  · show (∅ : Finset ℕ).card ≤ 0; simp

/-- Reindexing a team of `k = 2` robots by `Fin 2`. -/
private theorem two_runs_of {k : ℕ} (hk : k = 2) {run : DiskPoint → Fin k → ℝ → DiskPoint} {T : ℝ}
    (hstart : ∀ p, DiskExit p → ∀ i, run p i 0 = 0)
    (hspeed : ∀ p, DiskExit p → ∀ i, SpeedBounded 1 (run p i))
    (hcausal : ∀ p q, DiskExit p → DiskExit q →
      MobilityMatters.Survey.EvacuationRows.Cone.F2FCausal (run p) (run q) p q)
    (hreach : ∀ p, DiskExit p → ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run p i t = p) :
    ∃ run' : DiskPoint → Fin 2 → ℝ → DiskPoint, TwoRuns run' T := by
  subst hk
  exact ⟨run, hstart, hspeed, hcausal, hreach⟩

open MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose in
/-- Every algorithm of `disk_two_f2f` that solves every admitted instance gives face-to-face
runs (the runs of the instances `oInst p`) with deadline `A.T`. -/
private theorem two_f2f_runs (A : Models.model_disk_two_f2f.Algo)
    (hsol : ∀ w, Models.model_disk_two_f2f.admits A w → Models.model_disk_two_f2f.Solves A w) :
    ∃ run : DiskPoint → Fin 2 → ℝ → DiskPoint, TwoRuns run A.1.T := by
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := A.property
  refine two_runs_of (run := fun p => A.1.γ (oInst p) A.1.coins) hk ?_ ?_ ?_ ?_
  · intro p hp i
    exact hstart _ (oInst_wf hp) _ i
  · intro p hp i
    exact hspeed _ (oInst_wf hp) i
  · intro p q hp hq
    exact MobilityMatters.Survey.EvacuationRows.Cone.F2FCausal.of_sameRun fun i s hne =>
      hcomm _ _ (oInst_wf hp) (oInst_wf hq)
        (by show SameShape _ _; simp [SameShape, oInst]) A.1.coins i s hne
  · intro p hp i
    have hS : ∀ i : Fin A.1.k, i.val ∉ (oInst p).faulty → ∃ t, 0 ≤ t ∧ t ≤ A.1.T ∧
        ∃ e ∈ (oInst p).exits, A.1.γ (oInst p) A.1.coins i t = e :=
      hsol ⟨oInst p, oInst_wf hp⟩ hk.symm
    obtain ⟨t, ht0, htT, e, he, het⟩ := hS i (by simp [oInst, instanceOf])
    exact ⟨t, ht0, htT, het.trans (Finset.mem_singleton.mp he)⟩

/-- **Theorem 3.3 of Czyzowicz2020FaceToFace (disk, two face-to-face robots).** Assuming the geometric selection `hexagon` (for every cutoff `1 ≤ c < 1 + π/6` and every unit-speed pair of paths from the centre, some hexagon of the disk is unvisited up to `c`; proved as `unvisited_hexagon`), every algorithm of `model_disk_two_f2f` that solves all admitted instances has expected evacuation time at least `3 + π/6 + √3`, i.e. `RNeeds` holds for this value. The proof applies `TwoRuns.hexagon_bound` for cutoffs tending to `1 + π/6`. -/
theorem lower_of_unvisited_hexagon
    (hexagon : ∀ (run : Fin 2 → ℝ → DiskPoint) (cutoff : ℝ),
      1 ≤ cutoff → cutoff < 1 + Real.pi / 6 →
      (∀ i, run i 0 = 0) → (∀ i, SpeedBounded 1 (run i)) →
      ∃ v : Fin 6 → DiskPoint, HexagonGeometry v ∧
        ∀ a i t, 0 ≤ t → t ≤ cutoff → run i t ≠ v a) :
    RNeeds Models.model_disk_two_f2f (3 + Real.pi / 6 + Real.sqrt 3) := by
  intro A hsol ε hε
  refine ⟨⟨oInst !₂[1, 0], oInst_wf MobilityMatters.Assemble.Search.Compose.diskExit_one⟩, ?_⟩
  obtain ⟨run, hR⟩ := two_f2f_runs A hsol
  have hpi := Real.pi_pos
  have hδ0 : 0 < min ε (Real.pi / 6) := lt_min hε (by linarith)
  have hδε := min_le_left ε (Real.pi / 6)
  have hδπ := min_le_right ε (Real.pi / 6)
  have hT := hR.hexagon_bound hexagon (c := 1 + Real.pi / 6 - min ε (Real.pi / 6) / 2)
    (by linarith) (by linarith)
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [MobilityMatters.Assemble.Search.SearchDistribution.expect_const]
  linarith

end MobilityMatters.Survey.Evacuation.DiskTwoF2f
