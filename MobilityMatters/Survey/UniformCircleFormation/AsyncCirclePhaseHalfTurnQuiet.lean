module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInv
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfTurnStart

@[expose] public section


/-!
# Uniform circle formation in ASYNC: a perpetual Half-disk phase comes to rest (Lemma 5.3.6, p. 62)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-63. Subtask of hub #4939
(`half_turn_leaves`, AsyncCirclePhaseHalfTurnLeaves), which turns this liveness statement into the
exit from Half-disk with a static argument (some robot of a frozen non-Central Half-disk set is
commanded to move).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 62, progress of the lateral moves under a perpetual Half-disk phase | `half_turn_quiet` | PROVED |
| Lemma 5.3.6 p. 62, the #1080 invariant from `t3` on under a perpetual Half-disk phase | `hq_inv_all` | PROVED |
| Lemma 5.3.6 p. 62, the principal line stays fixed | `hq_C_start`, `hq_C_step` | PROVED |
| Lemma 5.3.6 p. 62, each principal ray keeps a robot off `SEC` (no case-B chord) | `HqN`, `hq_N_start`, `hq_N_step` | DEFINITION, PROVED |
| procedure Half-disk p. 36 under the invariant: stay, radial move or turn off the line | `hq_look_dest` | PROVED |
| Lemma 5.3.6 p. 62, potential of a robot (non-increasing, lowered by every effective Look) | `hqPot`, `hq_mono`, `hq_eff` | DEFINITION, PROVED |

Proof of the quiescence part. The principal line `w0` of `S(t3)` stays the principal line, since
its antipodal anchors on `SEC` never move. Each robot on `SEC` on the line shares its ray with a
robot not on `SEC` (`HqN`). This holds at `t3` because no principal ray is in case B, and it
persists. If the last such robot of a ray turned away, class 5 of the #1080 invariant would put a
robot strictly on the other side of the line, which contradicts Half-disk after the turn. So no
robot is ever told to move along a case-B chord, robots off the line never move onto it, and
robots on the line move only radially inwards or turn off it. The potential `hqPot` (off the line
0; on it `1 + ⌈dist - R/3⌉₊`) therefore never increases. An effective Look lowers it at the end of
the move: a turn ends off the line, and a radial move (non-rigid, `δ = 1`) ends on `SEC/3` or at
least one unit closer to the centre. Fairness (`pc_arrives`) makes the move end, so after the time
at which the total potential is minimal every Look commands staying.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The residual legs `halfPath r` satisfy the `CentralHalfPathLaws` fields (the proof of `halfPath_laws` of AsyncCirclePhaseHalfTurn, which applies this lemma: that file imports the consumer #4939, so the proof lives here). -/
theorem hq_path_laws {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) :
    CentralHalfPathLaws r W Fs Cr (halfPath r) where
  pos_mem u i := left_mem_segment ℝ _ _
  idle u i h := by
    have : pcPend r u i = r.posAt u i := by
      unfold pcPend pcPendS; rw [h]; rfl
    simp [halfPath, this]
  frozen u := by
    rw [pc_frozen_iff]
    apply forall_congr'
    intro i
    constructor
    · intro h; simp [halfPath, h]
    · intro h
      have hm : pcPend r u i ∈ halfPath r u i := right_mem_segment ℝ _ _
      rw [h] at hm
      exact hm
  shrink u i h := by
    obtain ⟨hp, hs⟩ := pc_other r u i h
    unfold halfPath
    rw [hp]
    exact (convex_segment _ _).segment_subset hs (right_mem_segment ℝ _ _)
  fresh u i hi hev := by
    obtain ⟨hpos, -, D, hD, τ, hpend⟩ := pc_look hT r u i hi hev
    refine ⟨hpos, D, hD, ?_⟩
    unfold halfPath
    rw [hpos, hpend]
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
      (stopPoint_mem_segment _ _ _ _)
  moving u i d h := by
    unfold halfPath pcPend pcPendS; rw [h]
  looked u i a cf h := by
    unfold halfPath pcPend pcPendS; rw [h]

/-- One event keeps the residual legs pairwise disjoint inside the Half-disk prefix: the fresh leg is safe (`centralHalf_inv_safe`), the other legs shrink (`pc_other`). `halfPath_disj_step` (AsyncCirclePhaseHalfTurn) applies this lemma. -/
theorem hq_disj_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) {start s : ℕ}
    (hinv : CentralHalfInv r (halfPath r) start s)
    (hD : ∀ i j, i ≠ j → Disjoint (halfPath r s i) (halfPath r s j)) :
    ∀ i j, i ≠ j → Disjoint (halfPath r (s + 1) i) (halfPath r (s + 1) j) := by
  have laws := hq_path_laws hT r
  have hsafe := centralHalf_inv_safe hn r (halfPath r) laws start s hD hinv
  have sub : ∀ k, ¬ (r.ev s = .look k ∧ (r.state s).phase k = .idle) →
      halfPath r (s + 1) k ⊆ halfPath r s k := fun k hk => laws.shrink s k hk
  intro i j hij
  by_cases hi : r.ev s = .look i ∧ (r.state s).phase i = .idle
  · have hj : ¬ (r.ev s = .look j ∧ (r.state s).phase j = .idle) := fun h =>
      hij (by simpa using hi.1.symm.trans h.1)
    exact Disjoint.mono_right (sub j hj) (hsafe i hi.2 hi.1 j (Ne.symm hij))
  · by_cases hj : r.ev s = .look j ∧ (r.state s).phase j = .idle
    · exact (Disjoint.mono_right (sub i hi) (hsafe j hj.2 hj.1 i hij)).symm
    · exact Disjoint.mono (sub i hi) (sub j hj) (hD i j hij)

/-- Step (1) of Lemma 5.3.6 p. 62 under a perpetual Half-disk phase: the #1080 invariant over the
residual legs, with disjoint legs, holds at every time from `t3` on. -/
theorem hq_inv_all {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t3 : ℕ}
    (hfill : HalfFilledAt r t3) (hstay : ∀ t, t3 ≤ t → IsHalfDisk (cfgAt r t)) :
    ∀ j, CentralHalfInv r (halfPath r) t3 (t3 + j) ∧
      ∀ i i', i ≠ i' → Disjoint (halfPath r (t3 + j) i) (halfPath r (t3 + j) i') := by
  have laws := hq_path_laws hT r
  intro j
  induction j with
  | zero => exact halfFilled_inv_start hn r (hI t3) hfill
  | succ j ih =>
    rw [← Nat.add_assoc]
    obtain ⟨hI1, hD1⟩ := ih
    have hD2 := hq_disj_step hn hT r hI1 hD1
    refine ⟨centralHalf_inv_step hn r (halfPath r) laws t3 (t3 + j) ?_ hI1
      (hstay _ (by omega)), hD2⟩
    intro u hu1 hu2
    rcases Nat.eq_or_lt_of_le hu1 with rfl | h
    · exact hD1
    · obtain rfl : u = t3 + j + 1 := by omega
      exact hD2

/-! ## Quiescence: a potential over the fixed principal line (Lemma 5.3.6 p. 62) -/

theorem hq_cross_swap (a b : P) : cross b a = - cross a b := by
  unfold cross; ring

/-- Parallelism is transitive through a nonzero vector. -/
theorem hq_par {a b c : P} (hb : b ≠ 0) (h1 : cross a b = 0) (h2 : cross b c = 0) :
    cross a c = 0 := by
  have h1' : cross b a = 0 := by rw [hq_cross_swap, h1, neg_zero]
  rw [cs1_line hb h1', ch4_cross_smul_left, h2, mul_zero]

/-- Two nonzero vectors `p` and `q` with `cross q p = 0` lie on the same line through the origin, so `p` is on the same ray as `q` or on the same ray as `-q`. -/
theorem hq_sr_or {p q : P} (hp : p ≠ 0) (hq : q ≠ 0) (h : cross q p = 0) :
    SameRay ℝ p q ∨ SameRay ℝ p (-q) := by
  have e := cs1_line hq h
  rcases lt_trichotomy (dot q p / dot q q) 0 with hl | hl | hl
  · right
    rw [e, show (dot q p / dot q q) • q = (-(dot q p / dot q q)) • (-q) by rw [neg_smul_neg]]
    exact SameRay.sameRay_pos_smul_left _ (by linarith)
  · exact absurd (by rw [e, hl, zero_smul]) hp
  · left
    rw [e]
    exact SameRay.sameRay_pos_smul_left _ hl

/-- A point `q` in the segment from `x` to `y` can be written relative to an arbitrary origin `o` as a convex combination of the displacement vectors `x - o` and `y - o`: there is `b` with `0 ≤ b` and `b ≤ 1` such that `q - o = (1 - b) • (x - o) + b • (y - o)`. -/
theorem hq_seg_param {x y q : P} (hq : q ∈ segment ℝ x y) (o : P) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ q - o = (1 - b) • (x - o) + b • (y - o) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  refine ⟨b, hb, by linarith, ?_⟩
  have ha' : a = 1 - b := by linarith
  subst ha'
  rw [smul_sub, smul_sub]
  have : o = (1 - b) • o + b • o := by rw [← add_smul, sub_add_cancel, one_smul]
  conv_lhs => rw [this]
  abel

/-- For `q` in the segment from `x` to `y` and a test vector `w`, if `x` lies on the line through `o` in direction `w` (that is, `cross w (x - o) = 0`), then the signed cross product at `q` is the same convex parameter `b` as in `hq_seg_param` times `cross w (y - o)`, with `0 ≤ b` and `b ≤ 1`; moreover `b = 0` forces `q = x`. -/
theorem hq_seg_cross {x y q o w : P} (hq : q ∈ segment ℝ x y) (hx : cross w (x - o) = 0) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ cross w (q - o) = b * cross w (y - o) ∧ (b = 0 → q = x) := by
  obtain ⟨b, hb0, hb1, he⟩ := hq_seg_param hq o
  refine ⟨b, hb0, hb1, ?_, fun h0 => ?_⟩
  · rw [he, chg_cross_add, ch4_cross_smul_right, ch4_cross_smul_right, hx]; ring
  · rw [h0, sub_zero, one_smul, zero_smul, add_zero] at he
    exact sub_left_injective he

/-- A segment from a point of the line to a point off it leaves the line at once. -/
theorem hq_off_of_seg {x y q o w : P} (hx : cross w (x - o) = 0) (hy : cross w (y - o) ≠ 0)
    (hq : q ∈ segment ℝ x y) (hqx : q ≠ x) : cross w (q - o) ≠ 0 := by
  obtain ⟨b, -, -, hc, hb⟩ := hq_seg_cross hq hx
  rw [hc]
  exact mul_ne_zero (fun h => hqx (hb h)) hy

/-- A segment from a point `x` on the line through `o` in direction `w` (`cross w (x - o) = 0`) to a point `y` strictly on the positive side (`0 < cross w (y - o)`) stays strictly on that positive side at every point `q` of the segment other than `x` itself. -/
theorem hq_pos_of_seg {x y q o w : P} (hx : cross w (x - o) = 0) (hy : 0 < cross w (y - o))
    (hq : q ∈ segment ℝ x y) (hqx : q ≠ x) : 0 < cross w (q - o) := by
  obtain ⟨b, hb0, -, hc, hb⟩ := hq_seg_cross hq hx
  rw [hc]
  exact mul_pos (lt_of_le_of_ne hb0 (fun h => hqx (hb h.symm))) hy

/-- A point of a radial segment towards `o + k (x - o)`, `0 < k ≤ 1`. -/
theorem hq_radial {o x q : P} {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hq : q ∈ segment ℝ x (o + k • (x - o))) :
    ∃ μ : ℝ, k ≤ μ ∧ μ ≤ 1 ∧ q - o = μ • (x - o) := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := rif_seg_ray hq
  refine ⟨a + b * k, by nlinarith, by nlinarith, he⟩

/-- If `q - o = μ • (x - o)` with `μ ≥ 0`, then the distance from `q` to `o` is `μ` times the distance from `x` to `o`. -/
theorem hq_dist_smul {o x q : P} {μ : ℝ} (hμ : 0 ≤ μ) (h : q - o = μ • (x - o)) :
    dist q o = μ * dist x o := by
  rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg hμ]

/-- If `q - o = μ • (x - o)` with `μ ≤ 1`, then the distance from `x` to `q` is `(1 - μ)` times the distance from `x` to `o`. -/
theorem hq_dist_smul' {o x q : P} {μ : ℝ} (hμ : μ ≤ 1) (h : q - o = μ • (x - o)) :
    dist x q = (1 - μ) * dist x o := by
  have : x - q = (1 - μ) • (x - o) := by
    rw [sub_smul, one_smul, ← h]; abel
  rw [dist_eq_norm, dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith)]

open Classical in
/-- The potential of a robot at `p`: off the principal line `w`, nothing; on it, one plus the
number of unit steps still possible before `SEC/3`. -/
noncomputable def hqPot (w o : P) (R : ℝ) (p : P) : ℕ :=
  if cross w (p - o) = 0 then 1 + ⌈dist p o - R / 3⌉₊ else 0

/-- A robot at `p` off the principal line, that is with `cross w (p - o) ≠ 0`, has `hqPot w o R p = 0`. -/
theorem hq_pot_off {w o p : P} {R : ℝ} (h : cross w (p - o) ≠ 0) : hqPot w o R p = 0 := by
  unfold hqPot; rw [ite_eq_right h]

/-- A robot at `p` on the principal line, that is with `cross w (p - o) = 0`, has `hqPot w o R p = 1 + ⌈dist p o - R / 3⌉₊`: one plus the number of unit steps still possible before `SEC/3`. -/
theorem hq_pot_on {w o p : P} {R : ℝ} (h : cross w (p - o) = 0) :
    hqPot w o R p = 1 + ⌈dist p o - R / 3⌉₊ := by
  unfold hqPot; rw [ite_eq_left h]

/-- The principal lines of `S` pass through every antipodal pair of `S`. -/
theorem hq_principal_anchor {S : Finset P} {v p q : P} (hv : IsPrincipalDir S v) (hp : p ∈ S)
    (hq : q ∈ S) (hpq : Antipodal S p q) : cross v (p - center S) = 0 := by
  have h1 := hv.2 p hp
  have h2 := hv.2 q hq
  have hneg : q - center S = -(p - center S) := by rw [hpq.2.2, neg_neg]
  rw [hneg, ch4_cross_neg_right] at h2
  linarith

/-- A sixty-degree turn from a point of the line `w` ends off the line. -/
theorem hq_turn_off {S : Finset P} {w x y : P} (hw : w ≠ 0) (hR : 0 < radius S)
    (hx : x ≠ center S) (hxl : cross w (x - center S) = 0) (hy : OnSEC3 S y)
    (hth : theta S x y = Real.pi / 3) : cross w (y - center S) ≠ 0 := by
  intro hyl
  have hy0 : y ≠ center S := by
    intro h; unfold OnSEC3 at hy; rw [h, dist_self] at hy; linarith
  rcases cs1_theta_line hw hx hy0 hxl hyl with ⟨-, h⟩ | ⟨-, h⟩
  · rw [hth] at h; linarith [Real.pi_pos]
  · rw [hth] at h; linarith [Real.pi_pos]

/-- The witness property of Lemma 5.3.6 p. 62: each robot on `SEC` on the principal line `w0`
shares its ray with a robot not on `SEC` (each principal ray keeps a robot that can still turn or
come in, so no case-B chord is ever commanded). -/
def HqN {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg)) (w0 : P)
    (s : ℕ) : Prop :=
  ∀ m, OnSEC (cfgAt r s) (r.posAt s m) → cross w0 (r.posAt s m - center (cfgAt r s)) = 0 →
    ∃ j, ¬ OnSEC (cfgAt r s) (r.posAt s j) ∧
      SameRay ℝ (r.posAt s j - center (cfgAt r s)) (r.posAt s m - center (cfgAt r s))

/-- After one event, robot `k` is still in its residual leg `halfPath r s k` from time `s`: `r.posAt (s + 1) k ∈ halfPath r s k`. -/
theorem hq_next_mem {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (s : ℕ) (k : Fin n) : r.posAt (s + 1) k ∈ halfPath r s k := by
  by_cases h : r.ev s = .look k ∧ (r.state s).phase k = .idle
  · rw [(centralHalf_step_engine r s).2.1 k k h.1]
    exact left_mem_segment ℝ _ _
  · exact (pc_other r s k h).2

/-- The anchors of the invariant lie on the fixed principal line `w0`. -/
theorem hq_anchor {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t3 s : ℕ} {w0 : P} (hinv : CentralHalfInv r (halfPath r) t3 s)
    (hC : ∀ v, IsPrincipalDir (cfgAt r s) v → cross v w0 = 0) :
    ∃ a b, Antipodal (cfgAt r s) (r.posAt s a) (r.posAt s b) ∧
      halfPath r s a = {r.posAt s a} ∧ halfPath r s b = {r.posAt s b} ∧
      cross (r.posAt s a - center (cfgAt r s)) w0 = 0 ∧ r.posAt s a - center (cfgAt r s) ≠ 0 := by
  obtain ⟨-, ⟨v, hv⟩, -, hR, -, -, -, -, a, b, hab, hpa, hpb, -⟩ := id hinv
  have hva := hq_principal_anchor hv (rif_mem r s a) (rif_mem r s b) hab
  have hxa0 : r.posAt s a - center (cfgAt r s) ≠ 0 := by
    intro h
    have := hab.1
    unfold OnSEC at this
    rw [dist_eq_norm, h, norm_zero] at this
    linarith
  refine ⟨a, b, hab, hpa, hpb, ?_, hxa0⟩
  have h1 : cross (r.posAt s a - center (cfgAt r s)) v = 0 := by
    rw [hq_cross_swap, hva, neg_zero]
  exact hq_par hv.1 h1 (hC v hv)

/-- Static facts at a time of the invariant with the principal line fixed to `w0` and the
witness property: robots on `SEC` on the line are frozen anchors, robots off the line have
residual legs off the line, and a robot on the line not on `SEC` is frozen, on a radial inward
leg, or on a turn leg that leaves the line (with the history facts of class 5). -/
theorem hq_view {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t3 s : ℕ} {w0 : P} (hw0 : w0 ≠ 0) (hI : Function.Injective (r.posAt s))
    (hinv : CentralHalfInv r (halfPath r) t3 s)
    (hC : ∀ v, IsPrincipalDir (cfgAt r s) v → cross v w0 = 0) (hN : HqN r w0 s) :
    (∀ k, OnSEC (cfgAt r s) (r.posAt s k) →
        cross w0 (r.posAt s k - center (cfgAt r s)) = 0 → halfPath r s k = {r.posAt s k}) ∧
      (∀ k, cross w0 (r.posAt s k - center (cfgAt r s)) ≠ 0 →
        ∀ q ∈ halfPath r s k, cross w0 (q - center (cfgAt r s)) ≠ 0) ∧
      (∀ k, cross w0 (r.posAt s k - center (cfgAt r s)) = 0 → ¬ OnSEC (cfgAt r s) (r.posAt s k) →
        halfPath r s k = {r.posAt s k} ∨
        (¬ InSED3 (cfgAt r s) (r.posAt s k) ∧
          halfPath r s k ⊆ segment ℝ (r.posAt s k) (antiFoot (cfgAt r s) (r.posAt s k))) ∨
        (∃ y, cross w0 (y - center (cfgAt r s)) ≠ 0 ∧ halfPath r s k ⊆ segment ℝ (r.posAt s k) y ∧
          ((∃ k', k' ≠ k ∧ SameRay ℝ (r.posAt s k' - center (cfgAt r s))
              (r.posAt s k - center (cfgAt r s)) ∧ ¬ OnSEC (cfgAt r s) (r.posAt s k')) ∨
            ∃ w, cross w w0 = 0 ∧ 0 < cross w (y - center (cfgAt r s)) ∧
              ∃ k', cross w (r.posAt s k' - center (cfgAt r s)) < 0))) := by
  obtain ⟨-, ⟨v, hv⟩, -, hR, -, -, -, hno, a, b, hab, hpa, hpb, hray, hcls⟩ := id hinv
  set S := cfgAt r s with hSdef
  set o := center S with hodef
  set x := r.posAt s with hxdef
  have hxo : ∀ k, x k ≠ o := fun k => hno k (x k) (left_mem_segment ℝ _ _)
  have hva := hq_principal_anchor hv (rif_mem r s a) (rif_mem r s b) hab
  have hxa0 : x a - o ≠ 0 := sub_ne_zero.2 (by
    intro h; have := hab.1; unfold OnSEC at this; rw [h, dist_self] at this; linarith)
  have hla' : cross (x a - o) w0 = 0 :=
    hq_par hv.1 (by rw [hq_cross_swap, hva, neg_zero]) (hC v hv)
  have hla : cross w0 (x a - o) = 0 := by rw [hq_cross_swap, hla', neg_zero]
  have hxb : x b - o = -(x a - o) := by rw [hab.2.2, neg_neg]
  have hlb : cross w0 (x b - o) = 0 := by rw [hxb, ch4_cross_neg_right, hla, neg_zero]
  have hsr : ∀ p : P, p ≠ 0 → cross w0 p = 0 →
      SameRay ℝ p (x a - o) ∨ SameRay ℝ p (x b - o) := by
    intro p hp hpl
    rw [hxb]
    exact hq_sr_or hp hxa0 (hq_par hw0 hla' hpl)
  -- no robot satisfies the case-B data
  have hnoB : ∀ k e, ¬ CentralHalfCaseB S x (halfPath r s) (x a - o) k e := by
    rintro k e ⟨heS, heO, hel, hkl, -, hmin⟩
    obtain ⟨m, rfl⟩ := rif_cfg r s heS
    have hle : cross w0 (x m - o) = 0 := hq_par hxa0 hla hel
    obtain ⟨j, hjS, hjr⟩ := hN m heO hle
    have hjk : j ≠ k := by
      rintro rfl
      obtain ⟨ρ, hρ, hρe⟩ := hjr.exists_pos_left (sub_ne_zero.2 (hxo j)) (sub_ne_zero.2 (hxo m))
      apply hkl
      have := hel
      rw [← hρe, ch4_cross_smul_right] at this
      exact (mul_eq_zero.1 this).resolve_left hρ.ne'
    have hje : x j ≠ x m := fun h => hjS (by
      have h' : r.posAt s j = r.posAt s m := h
      rw [h']; exact heO)
    obtain ⟨h1, -⟩ := hmin j hjk hje
    have h0 : theta S (x m) (x j) = 0 := cs1_theta_zero hjr.symm (hxo m) (hxo j)
    have hge : 0 ≤ theta S (x m) (x k) := EuclideanGeometry.angle_nonneg _ _ _
    have hz : theta S (x m) (x k) = 0 := by linarith
    unfold theta EuclideanGeometry.angle at hz
    obtain ⟨-, ρ, hρ, hρe⟩ := InnerProductGeometry.angle_eq_zero_iff.1 hz
    apply hkl
    rw [vsub_eq_sub, vsub_eq_sub] at hρe
    rw [hρe, ch4_cross_smul_right, hel, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro k hkS hkl
    have hc : ∀ c, (c = a ∨ c = b) → SameRay ℝ (x k - o) (x c - o) → halfPath r s k = {x k} := by
      intro c hc hkc
      have hcS : OnSEC S (x c) := by rcases hc with rfl | rfl; exacts [hab.1, hab.2.1]
      have heq : x k = x c := cs1_eq_of_sr hkc (by rw [hkS, hcS])
      have : k = c := hI heq
      subst this
      rcases hc with rfl | rfl; exacts [hpa, hpb]
    rcases hsr _ (sub_ne_zero.2 (hxo k)) hkl with h | h
    · exact hc a (Or.inl rfl) h
    · exact hc b (Or.inr rfl) h
  · intro k hk q hq hql
    have hq0 : q - o ≠ 0 := sub_ne_zero.2 (hno k q hq)
    have hc : ∀ c, cross w0 (x c - o) = 0 → halfPath r s c = {x c} →
        SameRay ℝ (q - o) (x c - o) → False := by
      intro c hcl hpc hqc
      have hkc : k ≠ c := by rintro rfl; exact hk hcl
      have hmem : x c ∈ halfPath r s c := by rw [hpc]; rfl
      rcases (hray k c hkc q hq (x c) hmem hqc).1 with h | ⟨e, he, -⟩
      · obtain ⟨ρ, hρ, hρe⟩ := h.exists_pos_left (sub_ne_zero.2 (hxo k)) hq0
        apply hk
        have := hql
        rw [← hρe, ch4_cross_smul_right] at this
        exact (mul_eq_zero.1 this).resolve_left hρ.ne'
      · exact hnoB k e he
    rcases hsr _ hq0 hql with h | h
    · exact hc a hla hpa h
    · exact hc b hlb hpb h
  · intro k hkl hkS
    have hcorad : IsCoRadialPt S (x k) := by
      have hc : ∀ c, OnSEC S (x c) → SameRay ℝ (x k - o) (x c - o) → IsCoRadialPt S (x k) :=
        fun c hcS h => ⟨x c, rif_mem r s c, fun he => hkS (he ▸ hcS), h⟩
      rcases hsr _ (sub_ne_zero.2 (hxo k)) hkl with h | h
      · exact hc a hab.1 h
      · exact hc b hab.2.1 h
    rcases hcls k with h1 | ⟨hnc, -, -⟩ | ⟨-, hin, hsub, -⟩ | ⟨e, he⟩ |
        ⟨-, -, -, -, y, hy3, hth, hsub, w, hw, hwy, hor2, -⟩
    · exact Or.inl h1
    · exact absurd hcorad hnc
    · exact Or.inr (Or.inl ⟨hin, hsub⟩)
    · exact absurd he (hnoB k e)
    · have hyl : cross w0 (y - o) ≠ 0 := hq_turn_off hw0 hR (hxo k) hkl hy3 hth
      have hww : cross w w0 = 0 := by
        rcases hw with rfl | rfl
        · exact hla'
        · rw [cs1_cross_neg, hla', neg_zero]
      refine Or.inr (Or.inr ⟨y, hyl, hsub, ?_⟩)
      rcases hor2 with h | ⟨k', hk'⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, hww, hwy, k', hk'⟩

/-- The potential of a robot never increases (one event). -/
theorem hq_mono {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t3 s : ℕ} {w0 : P} (hw0 : w0 ≠ 0) (hI : Function.Injective (r.posAt s))
    (hinv : CentralHalfInv r (halfPath r) t3 s)
    (hC : ∀ v, IsPrincipalDir (cfgAt r s) v → cross v w0 = 0) (hN : HqN r w0 s) (k : Fin n) :
    hqPot w0 (center (cfgAt r s)) (radius (cfgAt r s)) (r.posAt (s + 1) k) ≤
      hqPot w0 (center (cfgAt r s)) (radius (cfgAt r s)) (r.posAt s k) := by
  obtain ⟨V1, V2, V3⟩ := hq_view r hw0 hI hinv hC hN
  have hR : 0 < radius (cfgAt r s) := (id hinv).2.2.2.1
  have hp := hq_next_mem r s k
  set o := center (cfgAt r s)
  set R := radius (cfgAt r s)
  set x := r.posAt s
  set p := r.posAt (s + 1) k
  by_cases hl : cross w0 (x k - o) = 0
  · by_cases hS : OnSEC (cfgAt r s) (x k)
    · rw [V1 k hS hl] at hp; rw [Set.mem_singleton_iff.1 hp]
    · rcases V3 k hl hS with h1 | ⟨hin, hsub⟩ | ⟨y, hyl, hsub, -⟩
      · rw [h1] at hp; rw [Set.mem_singleton_iff.1 hp]
      · have hd : R / 3 < dist (x k) o := lt_of_not_ge hin
        have hdx : 0 < dist (x k) o := by linarith
        have h2 : p ∈ segment ℝ (x k) (o + (R / 3 / dist (x k) o) • (x k - o)) := hsub hp
        obtain ⟨μ, hμ0, hμ1, hμ⟩ :=
          hq_radial (by positivity) (by rw [div_le_one hdx]; linarith) h2
        have hμpos : 0 < μ := lt_of_lt_of_le (by positivity) hμ0
        have hpl : cross w0 (p - o) = 0 := by rw [hμ, ch4_cross_smul_right, hl, mul_zero]
        rw [hq_pot_on hpl, hq_pot_on hl, hq_dist_smul hμpos.le hμ]
        exact Nat.add_le_add_left (Nat.ceil_mono (by nlinarith)) 1
      · by_cases hpx : p = x k
        · rw [hpx]
        · rw [hq_pot_off (hq_off_of_seg hl hyl (hsub hp) hpx)]; exact Nat.zero_le _
  · rw [hq_pot_off (V2 k hl p hp)]; exact Nat.zero_le _

/-- The principal line stays the line `w0` (one event). -/
theorem hq_C_step {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t3 s : ℕ} {w0 : P} (hinv : CentralHalfInv r (halfPath r) t3 s)
    (hinv1 : CentralHalfInv r (halfPath r) t3 (s + 1))
    (hC : ∀ v, IsPrincipalDir (cfgAt r s) v → cross v w0 = 0) :
    ∀ v, IsPrincipalDir (cfgAt r (s + 1)) v → cross v w0 = 0 := by
  obtain ⟨a, b, hab, hpa, hpb, hla, hxa0⟩ := hq_anchor r hinv hC
  obtain ⟨-, -, -, -, hc0, hr0, -⟩ := id hinv
  obtain ⟨-, -, -, -, hc1, hr1, -⟩ := id hinv1
  have hc : center (cfgAt r (s + 1)) = center (cfgAt r s) := hc1.trans hc0.symm
  have hr : radius (cfgAt r (s + 1)) = radius (cfgAt r s) := hr1.trans hr0.symm
  have hfa : r.posAt (s + 1) a = r.posAt s a := by
    have := hq_next_mem r s a; rw [hpa] at this; exact this
  have hfb : r.posAt (s + 1) b = r.posAt s b := by
    have := hq_next_mem r s b; rw [hpb] at this; exact this
  have hab1 : Antipodal (cfgAt r (s + 1)) (r.posAt (s + 1) a) (r.posAt (s + 1) b) := by
    obtain ⟨h1, h2, h3⟩ := hab
    refine ⟨?_, ?_, ?_⟩
    · show dist _ _ = _; rw [hfa, hc, hr]; exact h1
    · show dist _ _ = _; rw [hfb, hc, hr]; exact h2
    · rw [hfa, hfb, hc]; exact h3
  intro v hv
  have h := hq_principal_anchor hv (rif_mem r (s + 1) a) (rif_mem r (s + 1) b) hab1
  rw [hfa, hc] at h
  exact hq_par hxa0 h hla

/-- At the initial time `t3`, under `CentralHalfInv r (halfPath r) t3 t3`, if `w0` is a principal direction of `cfgAt r t3`, then every principal direction `v` of `cfgAt r t3` is parallel to `w0`, in the sense that `cross v w0 = 0`. -/
theorem hq_C_start {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t3 : ℕ} {w0 : P} (hinv : CentralHalfInv r (halfPath r) t3 t3)
    (hw0P : IsPrincipalDir (cfgAt r t3) w0) :
    ∀ v, IsPrincipalDir (cfgAt r t3) v → cross v w0 = 0 := by
  obtain ⟨-, -, -, hR, -, -, -, -, a, b, hab, -⟩ := id hinv
  have hxa0 : r.posAt t3 a - center (cfgAt r t3) ≠ 0 := sub_ne_zero.2 (by
    intro h; have := hab.1; unfold OnSEC at this; rw [h, dist_self] at this; linarith)
  intro v hv
  have h1 := hq_principal_anchor hv (rif_mem r t3 a) (rif_mem r t3 b) hab
  have h2 := hq_principal_anchor hw0P (rif_mem r t3 a) (rif_mem r t3 b) hab
  exact hq_par hxa0 h1 (by rw [hq_cross_swap, h2, neg_zero])

/-- At the filled time `t3` each principal ray meets `SED/3` (no case B), which gives the
witness property. -/
theorem hq_N_start {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t3 : ℕ} {w0 : P} (hinv : CentralHalfInv r (halfPath r) t3 t3) (hfill : HalfFilledAt r t3)
    (hw0P : IsPrincipalDir (cfgAt r t3) w0) : HqN r w0 t3 := by
  obtain ⟨-, -, -, hnB, -⟩ := hfill
  obtain ⟨-, -, -, hR, -, -, -, hno, -⟩ := id hinv
  intro m hmS hml
  have hxm : r.posAt t3 m - center (cfgAt r t3) ≠ 0 :=
    sub_ne_zero.2 (hno m _ (left_mem_segment ℝ _ _))
  have hdm := cs1_dot_ne hw0P.1 hml hxm
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < σ * dot w0 (r.posAt t3 m - center (cfgAt r t3)) := by
    rcases lt_or_gt_of_ne hdm with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  by_contra hcon
  apply hnB w0 hw0P
  refine ⟨σ, hσ, fun z hz hzin => ?_⟩
  obtain ⟨hzS, hzl, hzσ⟩ := Finset.mem_filter.1 hz
  obtain ⟨j, rfl⟩ := rif_cfg r t3 hzS
  apply hcon
  refine ⟨j, fun hjS => ?_, cs1_sr hw0P.1 hzl hml (cs1_same_sign hzσ hσd)⟩
  unfold OnSEC at hjS; unfold InSED3 at hzin; linarith

/-- The witness property persists (one event): a robot on `SEC` on the line does not move, its
witness either stays on the ray strictly inside `SEC`, or turns away, in which case class 5 gives
another witness on the ray, or a robot strictly on the other side of the line, which contradicts
the Half-disk configuration after the event. -/
theorem hq_N_step {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t3 s : ℕ} {w0 : P} (hw0 : w0 ≠ 0) (hI : Function.Injective (r.posAt s))
    (hinv : CentralHalfInv r (halfPath r) t3 s)
    (hinv1 : CentralHalfInv r (halfPath r) t3 (s + 1))
    (hC : ∀ v, IsPrincipalDir (cfgAt r s) v → cross v w0 = 0)
    (hC1 : ∀ v, IsPrincipalDir (cfgAt r (s + 1)) v → cross v w0 = 0) (hN : HqN r w0 s) :
    HqN r w0 (s + 1) := by
  obtain ⟨V1, V2, V3⟩ := hq_view r hw0 hI hinv hC hN
  obtain ⟨-, -, -, hR, hc0, hr0, -, hno, -⟩ := id hinv
  obtain ⟨-, ⟨v', hv'⟩, -, -, hc1, hr1, -⟩ := id hinv1
  have hc : center (cfgAt r (s + 1)) = center (cfgAt r s) := hc1.trans hc0.symm
  have hr : radius (cfgAt r (s + 1)) = radius (cfgAt r s) := hr1.trans hr0.symm
  have hE := (centralHalf_step_engine r s).1
  have hv'2 := hv'.2
  rw [hc] at hv'2
  set o := center (cfgAt r s)
  set R := radius (cfgAt r s)
  set x := r.posAt s
  set x' := r.posAt (s + 1)
  have hxo : ∀ k, x k ≠ o := fun k => hno k (x k) (left_mem_segment ℝ _ _)
  have hle : ∀ k, dist (x k) o ≤ R := fun k =>
    (isSED_center ⟨_, rif_mem r s k⟩).1 _ (rif_mem r s k)
  -- a robot on the line strictly inside `SEC` on a radial leg stays on its ray inside `SEC`
  have hrad : ∀ k, cross w0 (x k - o) = 0 → ¬ InSED3 (cfgAt r s) (x k) →
      halfPath r s k ⊆ segment ℝ (x k) (antiFoot (cfgAt r s) (x k)) →
      ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ x' k - o = μ • (x k - o) := by
    intro k hl hin hsub
    have hd : R / 3 < dist (x k) o := lt_of_not_ge hin
    have hdx : 0 < dist (x k) o := by linarith
    have h2 : x' k ∈ segment ℝ (x k) (o + (R / 3 / dist (x k) o) • (x k - o)) :=
      hsub (hq_next_mem r s k)
    obtain ⟨μ, hμ0, hμ1, hμ⟩ := hq_radial (by positivity) (by rw [div_le_one hdx]; linarith) h2
    exact ⟨μ, lt_of_lt_of_le (by positivity) hμ0, hμ1, hμ⟩
  intro m hmS hml
  rw [hc] at hml
  have hmS' : dist (x' m) o = R := by
    have := hmS; unfold OnSEC at this; rwa [hc, hr] at this
  have hm : x' m = x m := by
    have hp := hq_next_mem r s m
    by_cases hl : cross w0 (x m - o) = 0
    · by_cases hS : OnSEC (cfgAt r s) (x m)
      · rw [V1 m hS hl] at hp; exact hp
      · rcases V3 m hl hS with h1 | ⟨hin, hsub⟩ | ⟨y, hyl, hsub, -⟩
        · rw [h1] at hp; exact hp
        · exfalso
          obtain ⟨μ, hμ0, hμ1, hμ⟩ := hrad m hl hin hsub
          have hlt : dist (x m) o < R := lt_of_le_of_ne (hle m) hS
          rw [hq_dist_smul hμ0.le hμ] at hmS'
          nlinarith [dist_nonneg (x := x m) (y := o)]
        · by_contra hne; exact hq_off_of_seg hl hyl (hsub hp) hne hml
    · exact absurd hml (V2 m hl _ hp)
  rw [hm] at hmS'
  have hml' : cross w0 (x m - o) = 0 := by rw [← hm]; exact hml
  obtain ⟨j, hjS, hjr⟩ := hN m hmS' hml'
  suffices h : ∃ j, dist (x' j) o < R ∧ SameRay ℝ (x' j - o) (x m - o) by
    obtain ⟨j, hj1, hj2⟩ := h
    refine ⟨j, fun h => absurd h (by unfold OnSEC; rw [hc, hr]; exact ne_of_lt hj1), ?_⟩
    rw [hc]
    have hm' : r.posAt (s + 1) m = x m := hm
    rw [hm']; exact hj2
  have hjd : dist (x j) o < R := lt_of_le_of_ne (hle j) hjS
  have hjl : cross w0 (x j - o) = 0 := by
    obtain ⟨ρ, hρ, hρe⟩ := hjr.exists_pos_left (sub_ne_zero.2 (hxo j)) (sub_ne_zero.2 (hxo m))
    have := hml'
    rw [← hρe, ch4_cross_smul_right] at this
    exact (mul_eq_zero.1 this).resolve_left hρ.ne'
  by_cases hmv : x' j = x j
  · exact ⟨j, by rw [hmv]; exact hjd, by rw [hmv]; exact hjr⟩
  have hp := hq_next_mem r s j
  rcases V3 j hjl hjS with h1 | ⟨hin, hsub⟩ | ⟨y, hyl, hsub, hor⟩
  · rw [h1] at hp; exact absurd hp hmv
  · obtain ⟨μ, hμ0, hμ1, hμ⟩ := hrad j hjl hin hsub
    refine ⟨j, ?_, ?_⟩
    · rw [hq_dist_smul hμ0.le hμ]; nlinarith [dist_nonneg (x := x j) (y := o)]
    · rw [hμ]; exact hjr.pos_smul_left hμ0
  · rcases hor with ⟨k', hk'j, hk'r, hk'S⟩ | ⟨w, hww, hwy, k', hk'⟩
    · have hk'm : x' k' = x k' := hE j k' (Ne.symm hk'j) hmv
      refine ⟨k', by rw [hk'm]; exact lt_of_le_of_ne (hle k') hk'S, ?_⟩
      rw [hk'm]
      exact hk'r.trans hjr (fun h => absurd h (sub_ne_zero.2 (hxo j)))
    · exfalso
      have hwj : cross w (x j - o) = 0 := hq_par hw0 hww hjl
      have hwp : 0 < cross w (x' j - o) := hq_pos_of_seg hwj hwy (hsub hp) hmv
      have hk'j : k' ≠ j := by rintro rfl; rw [hwj] at hk'; exact lt_irrefl _ hk'
      have hk'm : x' k' = x k' := hE j k' (Ne.symm hk'j) hmv
      have h1 := hv'2 (x' j) (rif_mem r (s + 1) j)
      have h2 := hv'2 (x' k') (rif_mem r (s + 1) k')
      rw [hk'm] at h2
      have hv'w : cross v' w = 0 :=
        hq_par hw0 (hC1 v' hv') (by rw [hq_cross_swap, hww, neg_zero])
      have hwe := cs1_line hv'.1 hv'w
      set l := dot v' w / dot v' v'
      have e1 : cross w (x' j - o) = l * cross v' (x' j - o) := by
        rw [hwe, ch4_cross_smul_left]
      have e2 : cross w (x k' - o) = l * cross v' (x k' - o) := by
        rw [hwe, ch4_cross_smul_left]
      rw [e1] at hwp
      rw [e2] at hk'
      rcases lt_trichotomy l 0 with hl | hl | hl
      · nlinarith
      · rw [hl, zero_mul] at hwp; exact lt_irrefl _ hwp
      · nlinarith

/-- Procedure Half-disk under the invariant with the witness property: a Look commands staying,
or the robot is on the line `w0` and is sent radially to `SEC/3` from outside `SED/3` (cases A and
B; a case-B mover is on the ray of its anchor, since the witness on that ray has angular distance
`0`), or it turns to a point off the line (cases A and C). -/
theorem hq_look_dest {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t3 s : ℕ} {w0 : P} (hw0 : w0 ≠ 0) (hI : Function.Injective (r.posAt s))
    (hinv : CentralHalfInv r (halfPath r) t3 s)
    (hC : ∀ v, IsPrincipalDir (cfgAt r s) v → cross v w0 = 0) (hN : HqN r w0 s)
    (i : Fin n) {D : P} (hD : D ∈ genDest W Fs Cr (cfgAt r s) (r.posAt s i)) :
    D = r.posAt s i ∨ (cross w0 (r.posAt s i - center (cfgAt r s)) = 0 ∧
      ((¬ InSED3 (cfgAt r s) (r.posAt s i) ∧ D = antiFoot (cfgAt r s) (r.posAt s i)) ∨
        cross w0 (D - center (cfgAt r s)) ≠ 0)) := by
  obtain ⟨-, hH, hnc, hR, -, -, ⟨k0, hk0⟩, hno, -⟩ := id hinv
  set S := cfgAt r s
  set o := center S
  set x := r.posAt s
  have hxo : ∀ k, x k ≠ o := fun k => hno k (x k) (left_mem_segment ℝ _ _)
  have hS5 : 5 ≤ S.card := by rw [rif_card r hI]; exact hn
  have hline : ∀ v, IsPrincipalDir S v → ∀ z : P, cross v (z - o) = 0 → cross w0 (z - o) = 0 :=
    fun v hv z hz => hq_par hv.1 (by rw [hq_cross_swap, hC v hv, neg_zero]) hz
  unfold genDest orStay at hD
  split_ifs at hD with hne
  swap
  · exact Or.inl hD
  unfold genStep at hD
  by_cases hReg : IsRegular S
  · rw [ite_eq_left hReg] at hD; exact Or.inl hD
  have hpre : ¬ IsPreRegular S := fun hP =>
    preRegular_not_inSED3 hS5 hP _ (rif_mem r s k0) hk0
  rw [ite_eq_right hReg, ite_eq_right hpre, ite_eq_right hnc, ite_eq_left hH] at hD
  obtain ⟨v, hv, hdv⟩ := hD
  unfold halfDiskMoves at hdv
  by_cases hA : HalfCaseA S v
  · rw [ite_eq_left hA] at hdv
    obtain ⟨σ, -, -, hcl, hif⟩ := hdv
    have hxl : cross w0 (x i - o) = 0 := hline v hv _ (Finset.mem_filter.1 hcl.1).2.1
    by_cases hin : InSED3 S (x i)
    · rw [ite_eq_left hin] at hif
      exact Or.inr ⟨hxl, Or.inr (hq_turn_off hw0 hR (hxo i) hxl hif.1 hif.2)⟩
    · rw [ite_eq_right hin] at hif
      exact Or.inr ⟨hxl, Or.inl ⟨hin, hif⟩⟩
  rw [ite_eq_right hA] at hdv
  by_cases hB : HalfCaseB S v
  · rw [ite_eq_left hB] at hdv
    obtain ⟨σ, -, hnoS, e, he, heS, hxe, hmin, -, rfl⟩ := hdv
    obtain ⟨heS', hel, heσ⟩ := Finset.mem_filter.1 he
    obtain ⟨m, rfl⟩ := rif_cfg r s heS'
    have hml := hline v hv _ hel
    obtain ⟨j, hjS, hjr⟩ := hN m heS hml
    have hje : x j ≠ x m := fun h => hjS (by
      have h' : r.posAt s j = r.posAt s m := h
      rw [h']; exact heS)
    have h1 := hmin (x j) (rif_mem r s j) hje
    have h0 : theta S (x m) (x j) = 0 := cs1_theta_zero hjr.symm (hxo m) (hxo j)
    have hge : 0 ≤ theta S (x m) (x i) := EuclideanGeometry.angle_nonneg _ _ _
    have hz : theta S (x m) (x i) = 0 := by linarith
    unfold theta EuclideanGeometry.angle at hz
    obtain ⟨-, ρ, hρ, hρe⟩ := InnerProductGeometry.angle_eq_zero_iff.1 hz
    rw [vsub_eq_sub, vsub_eq_sub] at hρe
    have hxl' : cross v (x i - o) = 0 := by rw [hρe, ch4_cross_smul_right, hel, mul_zero]
    have hxσ : 0 < σ * dot v (x i - o) := by
      rw [hρe, ch4_dot_smul_right]
      have := mul_pos hρ heσ
      linarith
    have hin : ¬ InSED3 S (x i) := hnoS (x i) (Finset.mem_filter.2 ⟨rif_mem r s i, hxl', hxσ⟩)
    refine Or.inr ⟨hline v hv _ hxl', Or.inl ⟨hin, ?_⟩⟩
    have hdm : 0 < dist (x m) o := dist_pos.2 (hxo m)
    have hdist : dist (x i) o = ρ * dist (x m) o := hq_dist_smul hρ.le hρe
    show o + (radius S / 3 / dist (x m) o) • (x m - o) =
      o + (radius S / 3 / dist (x i) o) • (x i - o)
    rw [hdist, hρe, smul_smul]
    congr 2
    field_simp
  rw [ite_eq_right hB] at hdv
  obtain ⟨σ, -, hcl, hy, -⟩ := hdv
  have hxl : cross w0 (x i - o) = 0 := hline v hv _ (Finset.mem_filter.1 hcl.1).2.1
  exact Or.inr ⟨hxl, Or.inr (hq_turn_off hw0 hR (hxo i) hxl hy.1 hy.2)⟩

/-- A Look that commands a move strictly lowers the potential of the robot at the end of that
move: a turn ends off the line, a radial move (non-rigid, `δ = 1`) ends on `SEC/3` or at least
one unit closer to the centre. -/
theorem hq_eff {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    {t3 s : ℕ} {w0 : P} (hw0 : w0 ≠ 0) (hI : Function.Injective (r.posAt s))
    (hinv : CentralHalfInv r (halfPath r) t3 s)
    (hC : ∀ v, IsPrincipalDir (cfgAt r s) v → cross v w0 = 0) (hN : HqN r w0 s)
    (i : Fin n) (hlook : r.ev s = .look i) (hidle : (r.state s).phase i = .idle)
    (hne : pcPend r (s + 1) i ≠ r.posAt s i) :
    hqPot w0 (center (cfgAt r s)) (radius (cfgAt r s)) (pcPend r (s + 1) i) <
      hqPot w0 (center (cfgAt r s)) (radius (cfgAt r s)) (r.posAt s i) := by
  obtain ⟨-, -, D, hD, τ, hpend⟩ := pc_look hT r s i hidle hlook
  obtain ⟨-, -, -, hR, -, -, -, hno, -⟩ := id hinv
  have hxo : r.posAt s i ≠ center (cfgAt r s) := hno i _ (left_mem_segment ℝ _ _)
  have hseg : pcPend r (s + 1) i ∈ segment ℝ (r.posAt s i) D := by
    rw [hpend]; exact stopPoint_mem_segment _ _ _ _
  have hcls := hq_look_dest hn r hw0 hI hinv hC hN i hD
  set o := center (cfgAt r s)
  set R := radius (cfgAt r s)
  set x := r.posAt s
  set d := pcPend r (s + 1) i
  rcases hcls with hDx | ⟨hxl, ⟨hin, hDa⟩ | hDl⟩
  · exfalso; apply hne; rw [hDx, segment_same] at hseg; exact hseg
  · rw [hq_pot_on hxl]
    have hd : R / 3 < dist (x i) o := lt_of_not_ge hin
    have hdx : 0 < dist (x i) o := by linarith
    have hseg' : d ∈ segment ℝ (x i) (o + (R / 3 / dist (x i) o) • (x i - o)) := by
      rw [hDa] at hseg; exact hseg
    obtain ⟨μ, hμ0, hμ1, hμ⟩ :=
      hq_radial (by positivity) (by rw [div_le_one hdx]; linarith) hseg'
    have hμpos : 0 < μ := lt_of_lt_of_le (by positivity) hμ0
    have hdl : cross w0 (d - o) = 0 := by rw [hμ, ch4_cross_smul_right, hxl, mul_zero]
    have hdd := hq_dist_smul hμpos.le hμ
    rw [hq_pot_on hdl]
    rcases stopPoint_reaches_or_far (x i) D τ 1 with hst | hfar
    · have hdD : d = D := hpend.trans hst
      have h3 : dist d o = R / 3 := by rw [hdD, hDa]; exact cs1_antiFoot_dist hR hxo
      rw [h3, sub_self, Nat.ceil_zero]
      have : 0 < ⌈dist (x i) o - R / 3⌉₊ := Nat.ceil_pos.2 (by linarith)
      omega
    · rw [← hpend, hq_dist_smul' hμ1 hμ] at hfar
      have hlow : R / 3 ≤ μ * dist (x i) o := by
        have := mul_le_mul_of_nonneg_right hμ0 hdx.le
        rwa [div_mul_cancel₀ _ hdx.ne'] at this
      have hb : 0 ≤ dist (x i) o - R / 3 - 1 := by nlinarith
      have hc1 : ⌈dist (x i) o - R / 3⌉₊ = ⌈dist (x i) o - R / 3 - 1⌉₊ + 1 := by
        rw [← Nat.ceil_add_one hb]; congr 1; ring
      have hc2 : ⌈dist d o - R / 3⌉₊ ≤ ⌈dist (x i) o - R / 3 - 1⌉₊ :=
        Nat.ceil_mono (by rw [hdd]; nlinarith)
      omega
  · have hdx : d ≠ x i := hne
    rw [hq_pot_on hxl, hq_pot_off (hq_off_of_seg hxl hDl hseg hdx)]
    omega
/-- Lemma 5.3.6 p. 62 (liveness): if the run stays Half-disk from a filled time `t3`, then from
some time on the configuration is not Central, has a robot in `SED/3`, and every *Look* of a
waiting robot commands staying. -/
theorem half_turn_quiet {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t3 : ℕ}
    (hfill : HalfFilledAt r t3) (hstay : ∀ t, t3 ≤ t → IsHalfDisk (cfgAt r t)) :
    ∃ T, t3 ≤ T ∧ ∀ u, T ≤ u →
      ¬ IsCentral (cfgAt r u) ∧ (∃ k, InSED3 (cfgAt r u) (r.posAt u k)) ∧
      ∀ i, r.ev u = .look i → (r.state u).phase i = .idle →
        pcPend r (u + 1) i = r.posAt u i := by
  classical
  -- `RulesOk` and `CritOk` are not needed: procedure Half-disk uses neither rule.
  have _ : RulesOk W Fs n ∧ CritOk W Fs Cr n := ⟨hR, hC⟩
  have hall := hq_inv_all hn hT r hI hfill hstay
  obtain ⟨w0, hw0P⟩ := hstay t3 le_rfl
  have hw0 : w0 ≠ 0 := hw0P.1
  have hCN : ∀ j, (∀ v, IsPrincipalDir (cfgAt r (t3 + j)) v → cross v w0 = 0) ∧
      HqN r w0 (t3 + j) := by
    intro j
    induction j with
    | zero => exact ⟨hq_C_start r (hall 0).1 hw0P, hq_N_start r (hall 0).1 hfill hw0P⟩
    | succ j ih =>
      have hC1 := hq_C_step r (hall j).1 (hall (j + 1)).1 ih.1
      exact ⟨hC1, hq_N_step r hw0 (hI _) (hall j).1 (hall (j + 1)).1 ih.1 hC1 ih.2⟩
  have hcr : ∀ j, center (cfgAt r (t3 + j)) = center (cfgAt r t3) ∧
      radius (cfgAt r (t3 + j)) = radius (cfgAt r t3) := by
    intro j
    obtain ⟨-, -, -, -, hc, hr, -⟩ := id (hall j).1
    exact ⟨hc, hr⟩
  set o := center (cfgAt r t3)
  set R := radius (cfgAt r t3)
  have hmono : ∀ k j, hqPot w0 o R (r.posAt (t3 + (j + 1)) k) ≤
      hqPot w0 o R (r.posAt (t3 + j) k) := by
    intro k j
    have h := hq_mono r hw0 (hI _) (hall j).1 (hCN j).1 (hCN j).2 k
    rw [(hcr j).1, (hcr j).2] at h
    exact h
  have hanti : ∀ k, Antitone (fun j => hqPot w0 o R (r.posAt (t3 + j) k)) :=
    fun k => antitone_nat_of_succ_le (hmono k)
  let Φ : ℕ → ℕ := fun j => ∑ k, hqPot w0 o R (r.posAt (t3 + j) k)
  have hΦ : Antitone Φ := fun a b hab => Finset.sum_le_sum fun k _ => hanti k hab
  have heff : ∀ j i, r.ev (t3 + j) = .look i → (r.state (t3 + j)).phase i = .idle →
      pcPend r (t3 + j + 1) i ≠ r.posAt (t3 + j) i → ∃ j', j ≤ j' ∧ Φ j' < Φ j := by
    intro j i hlook hidle hne
    have hlt := hq_eff hn hT r hw0 (hI _) (hall j).1 (hCN j).1 (hCN j).2 i hlook hidle hne
    rw [(hcr j).1, (hcr j).2] at hlt
    have hph := (pc_look hT r (t3 + j) i hidle hlook).2.1
    obtain ⟨c, hc1, hcpos⟩ := pc_arrives r hF (t3 + j) i hph
    refine ⟨c + 1 - t3, by omega, ?_⟩
    have hct : t3 + (c + 1 - t3) = c + 1 := by omega
    apply Finset.sum_lt_sum
    · intro k _; exact hanti k (by omega)
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      show hqPot w0 o R (r.posAt (t3 + (c + 1 - t3)) i) < hqPot w0 o R (r.posAt (t3 + j) i)
      rw [hct, hcpos]
      exact hlt
  have hex : ∃ m, ∃ j, Φ j = m := ⟨Φ 0, 0, rfl⟩
  obtain ⟨j0, hj0⟩ := Nat.find_spec hex
  have hmin : ∀ j, Φ j0 ≤ Φ j := fun j => hj0 ▸ Nat.find_min' hex ⟨j, rfl⟩
  refine ⟨t3 + j0, by omega, fun u hu => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, u = t3 + j := ⟨u - t3, by omega⟩
  obtain ⟨-, -, hnc, -, -, -, hk, -⟩ := id (hall j).1
  refine ⟨hnc, hk, fun i hlook hidle => ?_⟩
  by_contra hne
  obtain ⟨j', -, hlt⟩ := heff j i hlook hidle hne
  have h1 := hΦ (show j0 ≤ j by omega)
  have h2 := hmin j'
  omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
