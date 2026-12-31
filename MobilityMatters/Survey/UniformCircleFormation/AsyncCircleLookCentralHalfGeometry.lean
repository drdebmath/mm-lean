module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSub
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrMove
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrDistSq
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FtZeroOf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom

@[expose] public section

/-!
# ASYNC uniform circle formation: initial Half-disk geometry

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.4–5.3.6, pp. 59–63 | `centralHalf_start` | PROVED |
| §4.1 p. 19 (SED), engine support | `chg_sed_sub`, `chg_antipodal`, `chg_halfDisk_antipodal` | PROVED |
| event engine (progress keeps the Move) | `chg_step` | PROVED |

Proof notes. The robots other than `c` keep their `u0` positions, which are off the centre
(disjoint paths at `u0`), and `c` stands in `SED/3`; the points on `SEC` are kept, so the disk is
unchanged (`chg_sed_sub`, the argument of `ft_sed_sub` in `AsyncCircleFrameTargets`, copied with
`ft_move` and `ft_antipodal` to keep the import closure small). A Half-disk set has points of
`SEC` at both ends of its principal line (`chg_antipodal` with `s = ±1`), which are antipodal.
At the event `u1 - 1` the position of `c` changed, so it was a progress event of `c`
(`chg_step`): `c` keeps its *Move* to `y` and stands on `segment(centre, y)` away from the
centre; its residual path `segment(x c, y)` then misses the centre (`chg_seg_ne`). The direction
condition on `d` makes `c` co-radial with no other robot (`chg_ray_transfer`). If `c` has not
reached `y`, it stands strictly before `y` on `segment(centre, y)` with `|y - centre| ≤ ρ/3`, so it
is in the open disk `SED/3` (`InInt3`); if it has, its path is the singleton and `c` is in the
closed disk `SED/3` (`InSED3`, from `|y - centre| ≤ ρ/3`; also when `c` is idle).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The path laws of the pending-Central stub, packaged for the two phase contracts. -/
structure CentralHalfPathLaws {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (W : WalkerRule) (Fs : FinishRule)
    (Cr : CritRule) (path : ℕ → Fin n → Set P) : Prop where
  pos_mem : ∀ u i, r.posAt u i ∈ path u i
  idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i}
  frozen : ∀ u, FrozenAt r u ↔ ∀ i, path u i = {r.posAt u i}
  shrink : ∀ u i, ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle) →
    path (u + 1) i ⊆ path u i
  fresh : ∀ u i, (r.state u).phase i = .idle → r.ev u = .look i →
    r.posAt (u + 1) i = r.posAt u i ∧
      ∃ d ∈ genDest W Fs Cr (cfgAt r u) (r.posAt u i),
        path (u + 1) i ⊆ segment ℝ (r.posAt u i) d
  moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d
  looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
    path u i = segment ℝ (r.posAt u i)
      ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
        ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
          ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2)

/-- The next Look is safe for the current paths. -/
def centralHalfSafe {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (t : ℕ) : Prop :=
  ∀ i, (r.state t).phase i = .idle → r.ev t = .look i →
    ∀ j, j ≠ i → Disjoint (path (t + 1) i) (path t j)

/-- The inner-disk or matching entry of the pending-Central stub. -/
def centralHalfEntry {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (u : ℕ) : Prop :=
  (¬ IsRegular (cfgAt r u) ∧ ¬ IsPreRegular (cfgAt r u) ∧ ¬ IsCentral (cfgAt r u) ∧
    ¬ IsHalfDisk (cfgAt r u) ∧ ¬ IsCoRadial (cfgAt r u) ∧
    (∀ i, path u i = {r.posAt u i} ∨
      InInt3 (cfgAt r u) (r.posAt u i) ∧ path u i ⊆ {x | InSED3 (cfgAt r u) x}) ∧
    ∀ i j, i ≠ j → ∀ x ∈ path u i, ∀ y ∈ path u j,
      ¬ SameRay ℝ (x - center (cfgAt r u)) (y - center (cfgAt r u))) ∨
  (FrozenAt r u ∧ (IsRegular (cfgAt r u) ∨ IsPreRegular (cfgAt r u)))

/-- Half-disk start with antipodal SEC anchors and at most one nontrivial radial path.
That path is in SED/3, and its ray is private to its robot; its robot `c` stands in SED/3. -/
def CentralHalfStart {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (u : ℕ) : Prop :=
  let S := cfgAt r u
  let x := r.posAt u
  IsHalfDisk S ∧ ¬ IsCentral S ∧ 0 < radius S ∧
    (∃ a b, Antipodal S (x a) (x b)) ∧
    ∃ c, (∀ j, j ≠ c → path u j = {x j}) ∧
      ((path u c = {x c} ∧ InSED3 S (x c)) ∨
        (∀ q ∈ path u c, q ≠ center S ∧ InSED3 S q ∧
          SameRay ℝ (x c - center S) (q - center S)) ∧
        ¬ IsCoRadialPt S (x c) ∧ InInt3 S (x c))

/-- A Half-disk turn which has been chosen but has not yet left the old principal line.
Its target side has just one robot, within sixty degrees of the other principal ray. -/
def CentralHalfWaitingTurn (S : Finset P) (x : Fin n → P) (p : Fin n → Set P)
    (v : P) (s : Fin n) : Prop :=
  cross v (x s - center S) = 0 ∧ ClosestCoRadial S (x s) ∧
    p s ⊆ {q | InSED3 S q} ∧
    ∃ w : P, (w = v ∨ w = -v) ∧
      (∀ q ∈ p s, q ≠ x s →
        0 < cross w (q - center S) ∧ theta S (x s) q ≤ Real.pi / 3) ∧
      ∃ k, 0 < cross w (x k - center S) ∧
        (∀ j, 0 < cross w (x j - center S) → j = k) ∧
        theta S (antipode S (x s)) (x k) ≤ Real.pi / 3

/-- First exit from Half-disk, with the remaining paths described by Lemmas 5.3.4–5.3.5.
Only the possible unstarted turn, or a radial transfer on the old principal line towards `SEC/3`
by the robot closest on its ray (a case-A or case-B transfer still in flight, #1080 finding 6), can
be nontrivial from a co-radial position.
The anchor pair gives the old principal line even though the set is no longer Half-disk. -/
def CentralHalfExit {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (u : ℕ) : Prop :=
  let S := cfgAt r u
  let x := r.posAt u
  ¬ IsHalfDisk S ∧ ¬ IsCentral S ∧ 0 < radius S ∧
    (∃ k, InSED3 S (x k)) ∧
    (∀ i j, i ≠ j → ∀ q ∈ path u i, ∀ q' ∈ path u j,
      SameRay ℝ (q - center S) (q' - center S) →
        SameRay ℝ (x i - center S) (q - center S) ∧
        SameRay ℝ (x j - center S) (q' - center S)) ∧
    (∀ i q, q ∈ path u i → q ≠ center S) ∧
    ∃ a b s, Antipodal S (x a) (x b) ∧
      ∀ i, path u i = {x i} ∨
        (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path u i ⊆ {q | InSED3 S q}) ∨
        (i = s ∧ CentralHalfWaitingTurn S x (path u) (x a - center S) s) ∨
        (ClosestCoRadial S (x i) ∧ cross (x a - center S) (x i - center S) = 0 ∧
          ¬ InSED3 S (x i) ∧ path u i ⊆ segment ℝ (x i) (antiFoot S (x i)))

/-! ## Helpers (copies of `ft_*` from `AsyncCircleFrameTargets`, kept local for the closure; `chg_zero_of`
applies `Shared/FtZeroOf`) -/

/-- Squared distance from `x` to the point `c + t • d` along the direction `d` from `c`, expanded as the squared distance from `x` to `c`, corrected by the projection term `- 2 * t * dot d (x - c)`, plus `t ^ 2 * dot d d`. No hypotheses are needed. -/
theorem chg_dist_sq (x c d : P) (t : ℝ) :
    dist x (c + t • d) ^ 2 = dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d := by
  exact ucf_dist_sq_add_smul x c d t

/-- The dot product of a vector `d` with itself is nonnegative: `dot d d ≥ 0`. -/
theorem chg_dot_self_nonneg (d : P) : 0 ≤ dot d d := by
  unfold dot; nlinarith [mul_self_nonneg (d.ofLp 0), mul_self_nonneg (d.ofLp 1)]

/-- The squared distance from `x` to `c` is the dot product of the displacement `x - c` with itself. -/
theorem chg_dist_sq_dot (x c : P) : dist x c ^ 2 = dot (x - c) (x - c) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, dot, PiLp.sub_apply, Real.dist_eq, sq_abs]
  ring

/-- `cross` is additive in its second argument: `cross v (a + b) = cross v a + cross v b`. -/
theorem chg_cross_add (v a b : P) : cross v (a + b) = cross v a + cross v b := by
  simp only [cross, PiLp.add_apply]; ring

/-- `dot` is additive in its second argument: `dot v (a + b) = dot v a + dot v b`. -/
theorem chg_dot_add (v a b : P) : dot v (a + b) = dot v a + dot v b := by
  simp only [dot, PiLp.add_apply]; ring

/-- Moving the centre of a smallest enclosing disk towards every point on its circle is
impossible (copy of `ft_move`). -/
theorem chg_move {S : Finset P} {c d : P} {r : ℝ} (h : IsSED S c r)
    (hd : ∀ e ∈ S, dist e c = r → 0 < dot d (e - c)) : False := by
  exact ucf_move h hd

/-- A smallest enclosing disk is the smallest enclosing disk of the points on its circle
(copy of `ft_sed_sub`). -/
theorem chg_sed_sub {S E : Finset P} {c : P} {r : ℝ} (h : IsSED S c r) (hE : E ⊆ S)
    (hEall : ∀ x ∈ S, dist x c = r → x ∈ E) : IsSED E c r :=
  ucf_sed_sub h hE hEall

/-- If `w ≠ 0`, `cross w p = 0` and `dot w p = 0`, then `p = 0`: in the plane, a vector orthogonal to and parallel to a nonzero vector must be zero. -/
theorem chg_zero_of {w p : P} (hw : w ≠ 0) (hc : cross w p = 0) (hd : dot w p = 0) : p = 0 :=
  ucf_zero_of hw hc hd


/-- A closed half-plane through the centre containing the points of `S` on `SEC` has such points
at both ends of its boundary line (copy of `ft_antipodal`). -/
theorem chg_antipodal {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S) {w : P} (hw : w ≠ 0)
    (hE : ∀ e ∈ S, OnSEC S e → cross w (e - center S) ≤ 0) {s : ℝ} (hs : s ≠ 0) :
    ∃ e ∈ S, OnSEC S e ∧ cross w (e - center S) = 0 ∧ 0 < s * dot w (e - center S) := by
  classical
  by_contra hno
  push Not at hno
  set c := center S
  let d : ℝ → P := fun ε => !₂[w.ofLp 1, -w.ofLp 0] - (ε * s) • w
  have hdot : ∀ ε (e : P), dot (d ε) (e - c) = -cross w (e - c) - ε * (s * dot w (e - c)) := by
    intro ε e
    simp only [d, dot, cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    ring
  have hev : ∀ e ∈ S.filter (OnSEC S),
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < dot (d ε) (e - c) := by
    intro e he
    obtain ⟨heS, heo⟩ := Finset.mem_filter.1 he
    simp only [hdot]
    rcases lt_or_eq_of_le (hE e heS heo) with hlt | heq
    · have hc : Continuous fun ε : ℝ => -cross w (e - c) - ε * (s * dot w (e - c)) := by fun_prop
      have h0 : (0 : ℝ) < (fun ε : ℝ => -cross w (e - c) - ε * (s * dot w (e - c))) 0 := by
        simp; linarith
      exact nhdsWithin_le_nhds (continuousAt_const.eventually_lt hc.continuousAt h0)
    · have hle := hno e heS heo heq
      have hne : s * dot w (e - c) ≠ 0 := by
        intro h0
        have hd0 : dot w (e - c) = 0 := (mul_eq_zero.1 h0).resolve_left hs
        have h1 := chg_zero_of hw heq hd0
        have h2 : dist e c = radius S := heo
        rw [sub_eq_zero.1 h1, dist_self] at h2
        linarith
      have hlt : s * dot w (e - c) < 0 := lt_of_le_of_ne hle hne
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [heq]
      have : 0 < ε * -(s * dot w (e - c)) := mul_pos hε (by linarith)
      linarith
  have hall := (Filter.eventually_all_finset (S.filter (OnSEC S))).2 hev
  obtain ⟨ε, hε⟩ := hall.exists
  exact chg_move (isSED_center hS) (d := d ε) fun e he hd =>
    hε e (Finset.mem_filter.2 ⟨he, hd⟩)

/-- A Half-disk set with a positive radius has two antipodal points on `SEC` (the ends of its
principal line). -/
theorem chg_halfDisk_antipodal {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    (hH : IsHalfDisk S) : ∃ e1 ∈ S, ∃ e2 ∈ S, Antipodal S e1 e2 := by
  obtain ⟨v, hv0, hv⟩ := hH
  obtain ⟨e1, he1, ho1, hc1, hd1⟩ :=
    chg_antipodal hS hr hv0 (fun e he _ => hv e he) (s := 1) one_ne_zero
  obtain ⟨e2, he2, ho2, hc2, hd2⟩ :=
    chg_antipodal hS hr hv0 (fun e he _ => hv e he) (s := -1) (by norm_num)
  refine ⟨e1, he1, e2, he2, ho1, ho2, ?_⟩
  have ha : dot (e1 - center S) (e1 - center S) = radius S ^ 2 := by
    rw [← chg_dist_sq_dot, show dist e1 (center S) = radius S from ho1]
  have hb : dot (e2 - center S) (e2 - center S) = radius S ^ 2 := by
    rw [← chg_dist_sq_dot, show dist e2 (center S) = radius S from ho2]
  have hid : ∀ u : P, dot v v * dot u u = cross v u ^ 2 + dot v u ^ 2 := fun u => by
    simp only [dot, cross]; ring
  have h1 := hid (e1 - center S)
  rw [hc1, ha] at h1
  have h2 := hid (e2 - center S)
  rw [hc2, hb] at h2
  have hp : 0 < dot v (e1 - center S) := by linarith
  have hn : dot v (e2 - center S) < 0 := by linarith
  have hsum : dot v (e1 - center S) + dot v (e2 - center S) = 0 := by
    have hm : (dot v (e1 - center S) + dot v (e2 - center S)) *
        (dot v (e1 - center S) - dot v (e2 - center S)) = 0 := by
      linear_combination h2 - h1
    rcases mul_eq_zero.1 hm with h | h
    · exact h
    · linarith
  have hz := chg_zero_of hv0
    (show cross v ((e1 - center S) + (e2 - center S)) = 0 by
      rw [chg_cross_add, hc1, hc2]; ring)
    (show dot v ((e1 - center S) + (e2 - center S)) = 0 by
      rw [chg_dot_add]; exact hsum)
  exact eq_neg_of_add_eq_zero_left hz

/-- A point of a segment, as a multiple of the direction from its first end. -/
theorem chg_seg_param {o d x : P} (hx : x ∈ segment ℝ o d) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ x - o = a • (d - o) := by
  rw [segment_eq_image'] at hx
  obtain ⟨a, ⟨h0, h1⟩, rfl⟩ := hx
  exact ⟨a, h0, h1, by simp⟩

/-- Two points of `segment(o, d)`, the first away from `o`, are on one ray from `o`. -/
theorem chg_sameRay {o d x q : P} (hx : x ∈ segment ℝ o d) (hq : q ∈ segment ℝ o d)
    (hxo : x ≠ o) : SameRay ℝ (x - o) (q - o) := by
  obtain ⟨a, ha0, -, hxa⟩ := chg_seg_param hx
  obtain ⟨b, hb0, -, hqb⟩ := chg_seg_param hq
  have ha : 0 < a := by
    rcases eq_or_lt_of_le ha0 with h0 | h0
    · exfalso; apply hxo; rw [← sub_eq_zero, hxa, ← h0, zero_smul]
    · exact h0
  rw [hxa, hqb]
  rcases eq_or_lt_of_le hb0 with h0 | h0
  · rw [← h0, zero_smul]; exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨b, a, h0, ha, by rw [smul_smul, smul_smul, mul_comm]⟩)

/-- A ray through a point of `segment(o, d)` away from `o` is the ray through `d`. -/
theorem chg_ray_transfer {o d x v : P} (hx : x ∈ segment ℝ o d) (hxo : x ≠ o)
    (h : SameRay ℝ (x - o) v) (hv : v ≠ 0) : SameRay ℝ (d - o) v := by
  obtain ⟨a, ha0, -, hxa⟩ := chg_seg_param hx
  have hx0 : x - o ≠ 0 := sub_ne_zero.2 hxo
  have ha : 0 < a := by
    rcases eq_or_lt_of_le ha0 with h0 | h0
    · exfalso; apply hx0; rw [hxa, ← h0, zero_smul]
    · exact h0
  obtain ⟨r1, r2, h1, h2, he⟩ := h.exists_pos hx0 hv
  rw [hxa, smul_smul] at he
  exact Or.inr (Or.inr ⟨r1 * a, r2, mul_pos h1 ha, h2, he⟩)

/-- The residual segment from a point of `segment(o, y)` other than `o` misses `o`. -/
theorem chg_seg_ne {o x y q : P} (hx : x ∈ segment ℝ o y) (hxo : x ≠ o)
    (hq : q ∈ segment ℝ x y) : q ≠ o := by
  intro hqo
  rw [hqo] at hq
  obtain ⟨s, hs0, hs1, e1⟩ := chg_seg_param hx
  obtain ⟨t, ht0, -, e2⟩ := chg_seg_param hq
  have e3 : y - x = (1 - s) • (y - o) := by
    rw [sub_smul, one_smul, ← e1]; abel
  have e4 : (s + t * (1 - s)) • (y - o) = 0 := by
    rw [add_smul, mul_smul, ← e3, ← e1, ← e2]; abel
  rcases smul_eq_zero.1 e4 with h | h
  · have hs : 0 < s := by
      rcases eq_or_lt_of_le hs0 with h0 | h0
      · exfalso; apply hxo; rw [← sub_eq_zero, e1, ← h0, zero_smul]
      · exact h0
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 hs1)]
  · apply hxo; rw [← sub_eq_zero, e1, h, smul_zero]

/-- One event of the engine: a robot keeps its position, or ends its *Move*, or advances along
its *Move* to `y` and keeps it. -/
theorem chg_step {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (w : ℕ) (i : Fin n) :
    r.posAt (w + 1) i = r.posAt w i ∨ (r.state (w + 1)).phase i = .idle ∨
      ∃ y : P, (r.state (w + 1)).phase i = .moving y ∧
        r.posAt (w + 1) i ∈ segment ℝ (r.posAt w i) y := by
  have hs : r.state (w + 1) = (r.state w).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv w) (r.ev w) := rfl
  unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
  rw [hs]
  generalize r.ev w = e
  cases e with
  | idle => exact Or.inl rfl
  | look j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · exact Or.inl rfl
    · exact Or.inl rfl
  | compute j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · left
      delta Function.update
      dsimp only
      split
      · rename_i h
        subst h
        rfl
      · rfl
    · exact Or.inl rfl
  | progress j q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hj
      split
      · rename_i hon
        by_cases hij : i = j
        · subst hij
          refine Or.inr (Or.inr ⟨y, hj, ?_⟩)
          delta Function.update
          dsimp only
          split
          · exact hon
          · rename_i h
            exact absurd rfl h
        · left
          delta Function.update
          dsimp only
          split
          · rename_i h
            exact absurd h hij
          · rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  | arrive j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hj
      by_cases hij : i = j
      · subst hij
        exact Or.inr (Or.inl (Function.update_self _ _ _))
      · left
        delta Function.update
        dsimp only
        split
        · rename_i h
          exact absurd h hij
        · rfl
    · exact Or.inl rfl

/-- Extract the Half-disk geometry from the first step off the centre. -/
theorem centralHalf_start {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (pos_mem : ∀ u i, r.posAt u i ∈ path u i)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    (u0 u1 : ℕ) (h01 : u0 < u1)
    (hD : ∀ s ≤ u1, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (c : Fin n) (d : P) (hc0 : r.posAt u0 c = center (cfgAt r u0))
    (hd3 : OnSEC3 (cfgAt r u0) d)
    (hdray : ∀ z ∈ cfgAt r u0, z ≠ center (cfgAt r u0) →
      ¬ SameRay ℝ (d - center (cfgAt r u0)) (z - center (cfgAt r u0)))
    (hstill : ∀ s, u0 ≤ s → s ≤ u1 → ∀ j, j ≠ c →
      r.posAt s j = r.posAt u0 j ∧ path s j = {r.posAt u0 j})
    (hcstill : ∀ s, u0 ≤ s → s < u1 → r.posAt s c = center (cfgAt r u0))
    (hmove : r.posAt u1 c ≠ center (cfgAt r u0))
    (hpath : path u1 c ⊆ segment ℝ (center (cfgAt r u0)) d)
    (hhalf : IsHalfDisk (cfgAt r u1)) :
    CentralHalfStart r path u1 := by
  classical
  set o := center (cfgAt r u0) with ho
  set ρ := radius (cfgAt r u0) with hρ
  have hmem : ∀ t z, z ∈ cfgAt r t ↔ ∃ a, r.posAt t a = z := by
    intro t z; simp [cfgAt]
  have hw1 : u1 - 1 + 1 = u1 := by omega
  have hu0w : u0 ≤ u1 - 1 := by omega
  have hwlt : u1 - 1 < u1 := by omega
  -- the other robots stand away from the centre
  have hoth : ∀ j, j ≠ c → r.posAt u0 j ≠ o := by
    intro j hj h
    have h1 := pos_mem u0 c
    have h2 := pos_mem u0 j
    rw [hc0] at h1
    rw [h] at h2
    exact Set.disjoint_left.1 (hD u0 h01.le c j (Ne.symm hj)) h1 h2
  have hpos : ∀ j, j ≠ c → r.posAt u1 j = r.posAt u0 j :=
    fun j hj => (hstill u1 h01.le le_rfl j hj).1
  have hpth : ∀ j, j ≠ c → path u1 j = {r.posAt u0 j} :=
    fun j hj => (hstill u1 h01.le le_rfl j hj).2
  obtain ⟨j0, hj0⟩ : ∃ j : Fin n, j ≠ c := by
    by_cases h : c.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
  have hoS : o ∈ cfgAt r u0 := (hmem u0 o).2 ⟨c, hc0⟩
  have hjS : r.posAt u0 j0 ∈ cfgAt r u0 := (hmem u0 _).2 ⟨j0, rfl⟩
  have hρpos : 0 < ρ := radius_pos hjS hoS (hoth j0 hj0)
  have hSED0 : IsSED (cfgAt r u0) o ρ := isSED_center ⟨_, hoS⟩
  -- the robot `c` stays in `SED/3`
  have hd_dist : dist d o = ρ / 3 := hd3
  have hball : segment ℝ o d ⊆ Metric.closedBall o (ρ / 3) :=
    (convex_closedBall o (ρ / 3)).segment_subset (Metric.mem_closedBall_self (by linarith))
      (Metric.mem_closedBall.2 hd_dist.le)
  have hxc_seg : r.posAt u1 c ∈ segment ℝ o d := hpath (pos_mem u1 c)
  have hxc3 : dist (r.posAt u1 c) o ≤ ρ / 3 := Metric.mem_closedBall.1 (hball hxc_seg)
  -- the disk is unchanged
  have hcov : ∀ z ∈ cfgAt r u1, dist z o ≤ ρ := by
    intro z hz
    obtain ⟨a, rfl⟩ := (hmem u1 z).1 hz
    by_cases ha : a = c
    · rw [ha]; linarith
    · rw [hpos a ha]; exact hSED0.1 _ ((hmem u0 _).2 ⟨a, rfl⟩)
  have hSED : IsSED (cfgAt r u1) o ρ := by
    refine ⟨hcov, fun c' ρ' h' => ?_⟩
    have hE := chg_sed_sub hSED0 (Finset.filter_subset (fun z => dist z o = ρ) (cfgAt r u0))
      (fun z hz hd => Finset.mem_filter.2 ⟨hz, hd⟩)
    refine hE.2 c' ρ' fun z hz => h' z ?_
    obtain ⟨hzS, hzd⟩ := Finset.mem_filter.1 hz
    obtain ⟨a, rfl⟩ := (hmem u0 z).1 hzS
    have ha : a ≠ c := fun hac => by
      rw [hac, hc0, dist_self] at hzd; linarith
    rw [← hpos a ha]
    exact (hmem u1 _).2 ⟨a, rfl⟩
  have hSn : (cfgAt r u1).Nonempty := ⟨_, (hmem u1 _).2 ⟨c, rfl⟩⟩
  have hcr := isSED_unique (isSED_center hSn) hSED
  have hne : ∀ a, r.posAt u1 a ≠ o := by
    intro a
    by_cases ha : a = c
    · rw [ha]; exact hmove
    · rw [hpos a ha]; exact hoth a ha
  -- the event at `u1 - 1` moved `c`
  have hcw : r.posAt (u1 - 1) c = o := hcstill _ hu0w hwlt
  have hstep := chg_step r (u1 - 1) c
  rw [hw1, hcw] at hstep
  have hc3' : InSED3 (cfgAt r u1) (r.posAt u1 c) := by
    show dist (r.posAt u1 c) (center (cfgAt r u1)) ≤ radius (cfgAt r u1) / 3
    rw [hcr.1, hcr.2]; exact hxc3
  unfold CentralHalfStart
  dsimp only
  refine ⟨hhalf, ?_, ?_, ?_, c, fun j hj => ?_, ?_⟩
  · intro h
    unfold IsCentral at h
    rw [hcr.1] at h
    obtain ⟨a, ha⟩ := (hmem u1 _).1 h
    exact hne a ha
  · rw [hcr.2]; exact hρpos
  · obtain ⟨e1, he1, e2, he2, hA⟩ :=
      chg_halfDisk_antipodal hSn (by rw [hcr.2]; exact hρpos) hhalf
    obtain ⟨a, rfl⟩ := (hmem u1 e1).1 he1
    obtain ⟨b, rfl⟩ := (hmem u1 e2).1 he2
    exact ⟨a, b, hA⟩
  · rw [hpth j hj, hpos j hj]
  · rcases hstep with h | h | ⟨y, hy, hyseg⟩
    · exact absurd h hmove
    · exact Or.inl ⟨idle u1 c h, hc3'⟩
    · have hpc := moving u1 c y hy
      by_cases hxy : r.posAt u1 c = y
      · left
        refine ⟨?_, hc3'⟩
        rw [hpc, hxy, segment_same]
      right
      refine ⟨fun q hq => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hcr.1]
        rw [hpc] at hq
        exact chg_seg_ne hyseg hmove hq
      · show dist q (center (cfgAt r u1)) ≤ radius (cfgAt r u1) / 3
        rw [hcr.1, hcr.2]
        exact Metric.mem_closedBall.1 (hball (hpath hq))
      · rw [hcr.1]
        exact chg_sameRay hxc_seg (hpath hq) hmove
      · unfold IsCoRadialPt CoRadialWith
        rintro ⟨z, hz, hxz, hray⟩
        rw [hcr.1] at hray
        obtain ⟨a, rfl⟩ := (hmem u1 z).1 hz
        have ha : a ≠ c := fun h => hxz (by rw [h])
        rw [hpos a ha] at hray
        exact hdray _ ((hmem u0 _).2 ⟨a, rfl⟩) (hoth a ha)
          (chg_ray_transfer hxc_seg hmove hray (sub_ne_zero.2 (hoth a ha)))
      · show dist (r.posAt u1 c) (center (cfgAt r u1)) < radius (cfgAt r u1) / 3
        rw [hcr.1, hcr.2]
        have hyp : y ∈ path u1 c := by rw [hpc]; exact right_mem_segment ℝ _ _
        have hy3 : dist y o ≤ ρ / 3 := Metric.mem_closedBall.1 (hball (hpath hyp))
        obtain ⟨a, ha0, ha1, hxa⟩ := chg_seg_param hyseg
        have ha : a < 1 := by
          rcases eq_or_lt_of_le ha1 with h1 | h1
          · exfalso
            apply hxy
            rw [h1, one_smul] at hxa
            exact sub_left_injective hxa
          · exact h1
        rw [dist_eq_norm, hxa, norm_smul, Real.norm_of_nonneg ha0, ← dist_eq_norm]
        nlinarith [mul_le_mul_of_nonneg_left hy3 ha0, mul_pos (sub_pos.2 ha) hρpos]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
