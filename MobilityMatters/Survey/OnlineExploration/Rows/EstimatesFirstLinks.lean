module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesGrowth

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2 - 1/10000` at `ϑ = 2` on chains of levels whose links of depth `0` are announced as `[1, 2]`, and on nested rows with cuts that start below the upper ends beside them

Hub task #7548 (continues #7543, `EstimatesGrowth`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that the chains of levels, with the intervals of `EstimatesLower`, cannot prove it at `ϑ = 2`.

## Results

1. **Chains of levels at `ϑ = 2`** (`firstLinks_chains`).  Every depth, every `k ≥ 2`, links of depth `0` in `[1, 2]`, links of level `m + 1` in `[ω k^m, 2 ω k^m]` with any `ω ≥ 1`, **all** true weights:
   `EstimatesGrowth.growthRule` has ratio at most `2 - 1/10000`.  With `ω = 1` these are the graphs and intervals of `EstimatesLower.exists_gadget` and `gadget_instance` at `ϑ = 2`
   (`firstLinks_levels_sadj`: the same links, level by level; no isomorphism of the whole graphs is stated).  The strategy is the one of `EstimatesGrowth`; new are the plans that it finds.
2. **Cuts that start below the upper ends beside them** (`firstRule_nested`, `FirstLayout`).  Nested rows of any depth and any lengths, different parts side by side: a cut in `[ω, 2 ω]` needs `ω` to be only
   `38/25` of the *lower* ends of the outermost cuts beside it, that is `19/25` of their upper ends, a factor `25/19` below them.  `EstimatesGrowth` needs all of the upper ends.
   `firstSteep` is such a family for every depth.  At depth `0` the factor is `2` (`FirstLinks`): single links in `[ℓ i, 2 ℓ i]` beside cuts with one lower end `ω`, `ℓ i ≤ ω ≤ 38/25 ℓ i`.
3. **No family of trees of blocks proves row E2 at `ϑ = 2`** (`firstLinks_no_family`): a bound that instances of `FirstTree` force on every strategy is at most `2 - 1/10000`.  `FirstTree` contains nested rows of
   this file, trees of such blocks, and all trees of blocks of `EstimatesGrowth.growthRule_tree` (`firstLinks_tree_of_growth`).

## Offline: what a dear link is worth

A walk may leave out a dear link of depth `0` and cross a cut three times, so the sum of the cuts is no offline bound.  The bound here caps each link at the price of going round it.
* A link of depth `0` counts `min(c, ω)` (`firstLink`), as its ends are reached from outside only over links of weight `ω` or more (`firstLinks_link_off`).
* A cut counts `min(z, H)` (`firstCut`), where `H` is a lower bound for the links that lead into the row from outside.
`FirstLayout.off` proves both from `GrowthLayout.off`, applied to the weights in which the links of the cuts are capped at `H`.

**This bound replaces the first step of the brief, the exact offline optimum of a level.**  For one level it is a lower bound for all weights.  It is the exact optimum when the links of the cuts weigh `ω`, those of
depth `0` at least `ω`, and their number is even (`firstLinks_level_exact`): then the optimum is `(4 m + 1) ω`, while the sum of the cuts can be `(6 m + 1) ω`.  An exact formula for all weights is **not** proved, and not needed for results 1 to 3.

## Online: cut by cut

*One link of depth `0`, of weight `c`, and the next cut*, of capped weight `y`: the offline share, doubled, is `2 min(c, ω) + 2 y`, and `growthThru` asks for a gain of about `ω/100` below it.
* *Walk* over the link and the best link at its other port, of weight `m`.  This costs `c + m`, and gains unless `c` is almost `2 ω` and a link ahead at the first port is almost `ω` (`firstLinks_walk_gain`).
* *Otherwise* cross the cut **three times** (`firstLinks_zigzag`).  This leaves out this link and the next one of depth `0`, and costs at most `f + 4 ω` with `f ≤ 101/100 ω`, against `4 ω + 2 ℓ`.  The gain pays for the
  next cut as well.
* At the first node all links are seen, so the first cut costs its weight once.  This pays for the last cut, where three crossings are not possible.
*Round trips* go on two rails, over one port of every part and back over the other one, for `4 ω` per cut (`firstLinks_rails`).

*Rows of parts* (`firstLinks_onward`, `firstLinks_turn`).  The plans are those of `GrowthRow.onward` and `GrowthRow.turn`.  Their statements do not give the bounds with capped cuts, so the two inductions are done again with the
inequalities `firstLinks_skip` and `firstLinks_visit`: a crossing there and back costs at most `4 ω`, and this is `2 · 38/25 ω + 24/25 ω`.  That is where `38/25` comes from.

No numerical search was made; the constants come from linear inequalities.  They were not optimised.

## Status

| source | Lean | status |
|---|---|---|
| (none) a row of parts with capped cuts, online | `firstLinks_onward`, `firstLinks_turn`, `firstLinks_row` | PROVED (hypotheses: `GrowthRow`, that is the links and intervals of a row and plans for its parts; `FirstCap`) |
| (none) the same, offline | `FirstLayout.off` | PROVED (hypotheses: `FirstLayout`, the same for the parts, their bounds read only links inside them) |
| (none) one level with dear links of depth `0`, online | `firstLinks_level` | PROVED (hypotheses: `GrowthRow` with one `ω`, `FirstCap`, `FirstLinks`, parts are the two ports) |
| (none) the exact offline optimum of one level | `firstLinks_level_exact` | PROVED only for dear links: links of the cuts of weight `ω`, those of depth `0` at least `ω`, an even number of them (other hypotheses: `FirstLayout`, `FirstLinks`, lower ends `≥ 0`, weights in the intervals) |
| (none) the exact offline optimum of one level for all weights | none | NOT STATED |
| (none) both halves for nested rows | `FirstPart.main`, `FirstChain.plan` | PROVED (hypothesis: `FirstPart`; for the plan also lower ends `≥ 0`) |
| (none) ratio at most `2 - 1/10000` on nested rows | `firstRule_nested` | PROVED (hypothesis: `FirstNested`) |
| (none) the same on trees of blocks | `firstRule_tree` | PROVED (hypotheses: a layout `BranchTree` whose blocks are `FirstBlock`) |
| (none) no family of these instances proves row E2 at `ϑ = 2` | `firstLinks_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) item (1): chains of levels with links of depth `0` in `[1, 2]`; the instances exist, with `ϑ = 2` and at least `n + 2` nodes | `firstLinks_chains`, `firstLinks_levels_good` | PROVED (hypotheses: `k ≥ 2`, `ω ≥ 1`) |
| (none) item (2): a family of every depth with cuts at `19/25` of the upper ends beside them; the instances exist | `firstLinks_steep` | PROVED (no hypothesis) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Cuts that start lower than `19/25` of the upper ends beside them, above depth `0`.  The round trip fails there: at a capped cut the crossings there and back may cost `4 ω`, more than `2 H + 24/25 ω`.
* A level with dear links of depth `0` whose cuts have different lower ends, or that contains other parts beside cuts below `38/25 ℓ i`.
* Cuts in which the lower ends differ, cuts with missing links (ladders), and `s` or `t` inside a part.
* `ϑ > 2`.  For `ϑ < 2 - 1/10000` the bound says nothing new.  The best ratio on these instances.  Other graphs.  Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesGames
open MobilityMatters.Survey.OnlineExploration.EstimatesNested
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth

/-! ## Capped cuts -/

section Cap

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A W : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℕ → ℝ} {i : ℕ} {a a' b b' c : V} {w ν : Sym2 V → ℝ}
  {Kn : (Sym2 V → ℝ) → Prop} {U U' : Finset V} {C : (Sym2 V → ℝ) → ℝ} {H : ℝ}

/-- **The least weight of a link of cut `i`, capped at `H`**: what the cut is worth offline if the two ends of the row can be joined outside the row at the price `H`. -/
noncomputable def firstCut (H : ℝ) (p q : ℕ → V) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := min (growthCut p q i w) H

/-- The cap is not below the upper ends of a cut, or at least `38/25` of its lower end. -/
def FirstCap (hi : Sym2 V → ℝ) (N : ℕ) (p q : ℕ → V) (ω : ℕ → ℝ) (H : ℝ) : Prop :=
  ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → hi s(x, y) ≤ H ∨ 38 / 25 * ω i ≤ H

omit [DecidableEq V] in
theorem firstLinks_cut_spec (R : GrowthRow G B lo hi N S p q A W Z ω) (hC : FirstCap hi N p q ω H) (hi' : i < N) (hw : GrowthOk G B lo hi w) :
    (firstCut H p q i w = growthCut p q i w ∨ 38 / 25 * ω i ≤ firstCut H p q i w) ∧ ω i ≤ firstCut H p q i w ∧ firstCut H p q i w ≤ growthCut p q i w := by
  have o0 := R.pos i hi'
  have z0 : ω i ≤ growthCut p q i w := by
    rcases growthCut_cases (p := p) (q := q) (i := i) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) w with h1 | h1 | h1 | h1 <;> rw [h1] <;>
      exact (R.range hi' hw (by simp) (by simp)).1
  have z1 := growthCut_le p q (i := i) (Or.inl rfl) (Or.inl rfl) w
  have z2 := (hw _ _ (R.link hi' (Or.inl rfl) (Or.inl rfl))).2
  unfold firstCut
  rcases hC i hi' _ _ (Or.inl rfl) (Or.inl rfl) with h | h
  · rw [min_eq_left (z1.trans (z2.trans h))]
    exact ⟨Or.inl rfl, z0, le_rfl⟩
  · rcases min_cases (growthCut p q i w) H with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3]
    · exact ⟨Or.inl rfl, z0, le_rfl⟩
    · exact ⟨Or.inr h, by linarith, h4.le⟩

/-- `growth_skip` for a capped cut. -/
theorem firstLinks_skip {ω f h o z y : ℝ} (f2 : f ≤ 36 / 25 * ω) (h1 : ω ≤ h) (h2 : h ≤ 2 * ω) (o1 : ω ≤ o) (o2 : o ≤ 2 * ω)
    (hz : f ≤ z ∨ z = h ∨ z = o) (hz' : ω ≤ z) (hy : y = z ∨ 38 / 25 * ω ≤ y) :
    f + (35 / 100 * f + 35 / 100 * growthGuess ω f h + 3 / 10 * h) ≤ 2 * y + 24 / 25 * ω ∧
      f + (35 / 100 * f + 35 / 100 * growthGuess ω f h + 3 / 10 * h) + (o - growthGuess ω f h) ≤ 2 * y + 24 / 25 * ω := by
  rcases hy with rfl | hy
  · exact growth_skip f2 h1 h2 o1 o2 hz hz'
  · have e : 35 / 100 * ((296 / 100 * ω - 135 / 100 * f - 3 / 10 * h) / (35 / 100)) = 296 / 100 * ω - 135 / 100 * f - 3 / 10 * h := by ring
    unfold growthGuess
    generalize (296 / 100 * ω - 135 / 100 * f - 3 / 10 * h) / (35 / 100) = g at e
    rcases min_cases (2 * ω) g with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] <;> constructor <;> linarith

/-- `growth_visit` for a capped cut. -/
theorem firstLinks_visit {ω f h o z y : ℝ} (f1 : ω ≤ f) (f2 : f ≤ 2 * ω) (h1 : 36 / 25 * ω ≤ h) (h2 : h ≤ 2 * ω) (o1 : 36 / 25 * ω ≤ o) (o2 : o ≤ 2 * ω)
    (hz : f ≤ z ∨ z = h ∨ z = o) (hy : y = z ∨ 38 / 25 * ω ≤ y) : f + (35 / 100 * f + 35 / 100 * o + 3 / 10 * h) ≤ 2 * y + 24 / 25 * ω := by
  rcases hy with rfl | hy
  · exact growth_visit f1 f2 h1 h2 o1 o2 hz
  · linarith

/-! ### Rows with capped cuts, online -/

/-- **From end to end**, with every cut counted at most `H` (for `GrowthRow.onward` the cuts are not capped). -/
theorem firstLinks_onward (R : GrowthRow G B lo hi N S p q A W Z ω) (hC : FirstCap hi N p q ω H) : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' →
    GrowthPlan G B (GrowthOk G B lo hi) a (p N) ((Finset.Icc i N).biUnion S) fun w =>
      ∑ j ∈ Finset.Ico i N, (2 * Z j w + 2 * firstCut H p q j w - A j / 5000 - ω j / 100) + (2 * Z N w - A N / 5000)
  | 0, i, hd, a, a', h => by
    obtain rfl : i = N := by omega
    simpa using R.onward 0 i hd a a' h
  | d + 1, i, hd, a, a', h => by
    have hN : i < N := by omega
    have w0 := (R.run i hN.le).posW
    have o0 := R.pos i hN
    refine growth_look (R.mem hN.le h.left) fun ν => ?_
    obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
    by_cases hc : 49 * W i < 50 * ω i ∧ ν s(a, b) ≤ 201 / 200 * ω i
    · refine ((R.round hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
      refine growth_cross (R.link hN h.left hb.left) fun _ => ?_
      refine (firstLinks_onward R hC d (i + 1) (by omega) b b' hb).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, -⟩, -⟩ := hw
      rw [Finset.sum_eq_sum_Ico_succ_bot hN, hν s(a, b) (Sym2.mem_mk_left a b)]
      have z0 := (firstLinks_cut_spec R hC hN hw).2.1
      simp only [growthLoop]
      linarith [hc.1, hc.2]
    · refine ((R.walk hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν' => ?_) fun v hv => growth_cover hN S hv
      obtain ⟨e, e', he, hee⟩ := growth_pick p q (i + 1) a' ν'
      refine growth_cross (R.link hN h.right he.left) fun _ => ?_
      refine (firstLinks_onward R hC d (i + 1) (by omega) e e' he).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, hν'⟩, -⟩ := hw
      rw [Finset.sum_eq_sum_Ico_succ_bot hN]
      rw [← hν' _ (Sym2.mem_mk_left a' e), ← hν' _ (Sym2.mem_mk_left a' e')] at hee
      rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      have f1 := R.range hN hw h.right he.left
      have f2 := R.range hN hw h.left hb.left
      obtain ⟨s1, s2, -⟩ := firstLinks_cut_spec R hC hN hw
      have key : w s(a', e) ≤ 2 * firstCut H p q i w - ω i / 100 + 49 * W i / 5000 := by
        rcases s1 with s1 | s1
        · rw [s1] at s2 ⊢
          have hz : w s(a, b) ≤ growthCut p q i w ∨ w s(a', e) ≤ growthCut p q i w := by
            rcases growthCut_cases h hb w with h1 | h1 | h1 | h1
            · exact Or.inl h1.ge
            · exact Or.inl (h1 ▸ hbb)
            all_goals
              right; rw [h1]
              rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact le_rfl | exact hee
          by_cases h9 : 49 * W i < 50 * ω i
          · have h8 : 201 / 200 * ω i < w s(a, b) := by by_contra h; exact hc ⟨h9, not_lt.1 h⟩
            rcases hz with h1 | h1 <;> linarith
          · rcases hz with h1 | h1 <;> linarith
        · linarith
      simp only [growthThru]
      linarith

/-- **Forward and back**, with every cut counted at most `H` (for `GrowthRow.turn` the cuts are not capped).  The plans are those of `GrowthRow.turn`; at a capped cut the crossings there and back
cost at most `4 ω`, which is `2 · 38/25 ω + 24/25 ω`. -/
theorem firstLinks_turn (R : GrowthRow G B lo hi N S p q A W Z ω) (hC : FirstCap hi N p q ω H) : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' →
    ∀ (Kn : (Sym2 V → ℝ) → Prop) (ν : Sym2 V → ℝ), (∀ w, Kn w → GrowthOk G B lo hi w ∧ ∀ e, a ∈ e → w e = ν e) →
    ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB EC : ℝ), GrowthPast G B Kn a a' c U T EA EB EC →
    GrowthPlan G B Kn a c (U ∪ (Finset.Icc i N).biUnion S) fun w =>
      T w + ∑ j ∈ Finset.Ico i N, (growthThru (A j) (W j) (Z j) w + 2 * firstCut H p q j w + 24 / 25 * ω j) + growthThru (A N) (W N) (Z N) w
  | 0, i, hd, a, a', h, Kn, ν, hK, U, T, EA, EB, EC, P => by
    obtain rfl : i = N := by omega
    simpa using R.turn 0 i hd a a' h Kn ν hK U T EA EB EC P
  | d + 1, i, hd, a, a', h, Kn, ν, hK, U, T, EA, EB, EC, P => by
    have hN : i < N := by omega
    obtain ⟨RA, RB, RC, p1, p2, p3, hR⟩ := P.plan
    have h' : GrowthPair p q i a' a := h.symm.imp And.symm And.symm
    obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
    by_cases hc : ν s(a, b) ≤ 36 / 25 * ω i
    · refine growth_cross (R.link hN h.left hb.left) fun ν₂ => ?_
      refine (firstLinks_turn R hC d (i + 1) (by omega) b b' hb (fun w => Kn w ∧ ∀ e, b ∈ e → w e = ν₂ e) ν₂ (fun w hw => ⟨(hK w hw.1).1, hw.2⟩) (U ∪ S i)
        (fun w => T w + growthThru (A i) (W i) (Z i) w + 2 * firstCut H p q i w + 24 / 25 * ω i - w s(a, b))
        (ν s(a, b) + EB) (growthGuess (ω i) (ν s(a, b)) (ν₂ s(a', b)) + EA) (ν₂ s(a', b) + EC)
        ⟨_, _, _, R.via hN h hb.left (fun w hw => (hK w hw.1).1) (p2.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl),
          R.via hN h' hb.right (fun w hw => (hK w hw.1).1) (p1.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl),
          R.via hN h' hb.left (fun w hw => (hK w hw.1).1) (p3.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl), fun w hw => ?_⟩).mono (fun _ h => h) ?_ fun w _ => ?_
      · obtain ⟨hw, hν₂⟩ := hw
        obtain ⟨ho, hν⟩ := hK w hw
        obtain ⟨r1, r2, r3⟩ := hR w hw
        rw [← hν₂ _ (Sym2.mem_mk_right a' b), ← hν _ (Sym2.mem_mk_left a b)]
        rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
        rw [← hν _ (Sym2.mem_mk_left a b)] at hc
        have f1 := R.range hN ho h.left hb.left
        have f2 := R.range hN ho h.left hb.right
        have f3 := R.range hN ho h.right hb.left
        have f4 := R.range hN ho h.right hb.right
        have hz : (w s(a, b) ≤ growthCut p q i w ∨ growthCut p q i w = w s(a', b) ∨ growthCut p q i w = w s(a', b')) ∧ ω i ≤ growthCut p q i w := by
          rcases growthCut_cases h hb w with h1 | h1 | h1 | h1 <;> rw [h1]
          exacts [⟨Or.inl le_rfl, f1.1⟩, ⟨Or.inl hbb, f2.1⟩, ⟨Or.inr (Or.inl rfl), f3.1⟩, ⟨Or.inr (Or.inr rfl), f4.1⟩]
        obtain ⟨k1, k2⟩ := firstLinks_skip hc f3.1 f3.2 f4.1 f4.2 hz.1 hz.2 (firstLinks_cut_spec R hC hN ho).1
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
        · rcases growth_cover hN S hv with hv | hv
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
          · exact Finset.mem_union_right _ hv
      · rw [Finset.sum_eq_sum_Ico_succ_bot hN]; linarith
    · refine ((R.walk hN.le h).mono (fun w hw => (hK w hw).1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) fun v hv => ?_
      · obtain ⟨e, e', he, hee⟩ := growth_pick p q (i + 1) a' ν₁
        refine growth_cross (R.link hN h.right he.left) fun ν₂ => ?_
        have q1 : ∀ {x : V} {D}, GrowthPlan G B Kn x c U D → GrowthPlan G B (fun w => (Kn w ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ g, e ∈ g → w g = ν₂ g) x c U D :=
          fun h => h.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl
        refine (firstLinks_turn R hC d (i + 1) (by omega) e e' he _ ν₂ (fun w hw => ⟨(hK w hw.1.1).1, hw.2⟩) U
          (fun w => T w + 2 * firstCut H p q i w + 24 / 25 * ω i - w s(a', e))
          (ν₁ s(a', e) + EB) (ν s(a, e') + EA) (ν s(a, e) + EC)
          ⟨_, _, _, R.over hN h.right he.left (q1 p2), R.over hN h.left he.right (q1 p1), R.over hN h.left he.left (q1 p3), fun w hw => ?_⟩).mono (fun _ h => h) subset_rfl fun w _ => ?_
        · obtain ⟨⟨hw, hν₁⟩, hν₂⟩ := hw
          obtain ⟨ho, hν⟩ := hK w hw
          obtain ⟨r1, r2, r3⟩ := hR w hw
          rw [← hν₁ _ (Sym2.mem_mk_left a' e), ← hν _ (Sym2.mem_mk_left a e), ← hν _ (Sym2.mem_mk_left a e')]
          rw [← hν₁ _ (Sym2.mem_mk_left a' e), ← hν₁ _ (Sym2.mem_mk_left a' e')] at hee
          rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
          rw [← hν _ (Sym2.mem_mk_left a b)] at hc
          have f1 := R.range hN ho h.right he.left
          have f3 := R.range hN ho h.left he.left
          have f4 := R.range hN ho h.left he.right
          have hd : 36 / 25 * ω i ≤ w s(a, e) ∧ 36 / 25 * ω i ≤ w s(a, e') := by
            rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
          have hz : w s(a', e) ≤ growthCut p q i w ∨ growthCut p q i w = w s(a, e) ∨ growthCut p q i w = w s(a, e') := by
            rcases growthCut_cases h he w with h1 | h1 | h1 | h1 <;> rw [h1]
            exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl le_rfl, Or.inl hee]
          have k := firstLinks_visit f1.1 f1.2 hd.1 f3.2 hd.2 f4.2 hz (firstLinks_cut_spec R hC hN ho).1
          refine ⟨?_, ?_, ?_⟩ <;> linarith
        · rw [Finset.sum_eq_sum_Ico_succ_bot hN]; linarith
      · rcases Finset.mem_union.1 hv with hv | hv
        · exact Or.inr (Finset.mem_union_left _ hv)
        · exact (growth_cover hN S hv).imp id (Finset.mem_union_right _)

/-- The offline bound of a row with capped cuts. -/
noncomputable def firstLow (N : ℕ) (p q : ℕ → V) (H : ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), Z j w + ∑ j ∈ Finset.range N, firstCut H p q j w

/-- From the first node of a row to the last one. -/
theorem firstLinks_total (R : GrowthRow G B lo hi N S p q A W Z ω) (hC : FirstCap hi N p q ω H) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (growthThru (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) (firstLow N p q H Z)) := by
  refine (firstLinks_onward R hC N 0 (by omega) _ _ (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => le_of_eq ?_
  simp only [growthThru, growthAll, firstLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- A round trip through a row. -/
theorem firstLinks_circle (R : GrowthRow G B lo hi N S p q A W Z ω) (hC : FirstCap hi N p q ω H) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) (growthLoop (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) (firstLow N p q H Z)) := by
  have hB : p 0 ∈ B := R.mem (Nat.zero_le _) (Or.inl rfl)
  have st : ∀ Kn : (Sym2 V → ℝ) → Prop, GrowthPlan G B Kn (p 0) (p 0) ∅ fun _ => 0 := fun Kn => growth_stay hB (by simp) fun _ _ => le_rfl
  have st' : ∀ Kn : (Sym2 V → ℝ) → Prop, GrowthPlan G B Kn (q 0) (p 0) ∅ fun _ => 0 := fun Kn => by rw [← R.first]; exact st Kn
  refine growth_look hB fun ν => ?_
  refine (firstLinks_turn R hC N 0 (by omega) (p 0) (q 0) (Or.inl ⟨rfl, rfl⟩) _ ν (fun w hw => hw) ∅ (fun _ => 0) 0 0 0
    ⟨_, _, _, st _, st' _, st _, fun w _ => by norm_num⟩).mono (fun _ h => h) (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w hw => ?_
  have w0 : ∀ j ∈ Finset.range N, 0 ≤ 49 / 5000 * W j := fun j hj => by
    have := (R.run j (Finset.mem_range.1 hj).le).posW; positivity
  have w1 := (R.run N le_rfl).posW
  have w2 := Finset.sum_nonneg w0
  rw [← Finset.mul_sum] at w2
  simp only [growthThru, growthLoop, growthAll, firstLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  linarith

omit [DecidableEq V] in
/-- The cap for the row read from the other end. -/
theorem FirstCap.rev (hC : FirstCap hi N p q ω H) : FirstCap hi N (fun j => q (N - j)) (fun j => p (N - j)) (fun j => ω (N - 1 - j)) H := by
  intro i hi x y hx hy
  have e1 : N - i = N - 1 - i + 1 := by omega
  have e2 : N - (i + 1) = N - 1 - i := by omega
  simp only [e1, e2] at hx hy
  rw [Sym2.eq_swap]
  exact hC (N - 1 - i) (by omega) y x hy.symm hx.symm

omit [DecidableEq V] in
/-- The offline bound of the row read from the other end. -/
theorem firstLinks_low_rev : firstLow N (fun j => q (N - j)) (fun j => p (N - j)) H (fun j => Z (N - j)) = firstLow N p q H Z := by
  funext w
  rw [firstLow, firstLow, growth_sum_rev N fun j => Z j w, ← Finset.sum_range_reflect (fun j => firstCut H p q j w) N]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [firstCut, firstCut, growthCut_rev p q (Finset.mem_range.1 hj) w])

/-- **Plans from both ends make a part.**  `P` gives the plans from the first node of a row, for the row and for the row read from the other end. -/
theorem firstLinks_join (R : GrowthRow G B lo hi N S p q A W Z ω) {A' : ℝ} {Z' : (Sym2 V → ℝ) → ℝ} (hA : 0 ≤ A')
    (t : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (growthThru A' (∑ j ∈ Finset.range N, ω j) Z'))
    (l : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) (growthLoop A' (∑ j ∈ Finset.range N, ω j) Z'))
    (t' : GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) (growthThru A' (∑ j ∈ Finset.range N, ω j) Z'))
    (l' : GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) (growthLoop A' (∑ j ∈ Finset.range N, ω j) Z')) :
    GrowthRun G B lo hi (growthNodes N S) (p 0) (p N) A' (∑ j ∈ Finset.range N, ω j) Z' := by
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), (R.run i hi).memp⟩
  exact ⟨mem 0 (Nat.zero_le _), mem N le_rfl, hA, Finset.sum_nonneg fun j hj => (R.pos j (Finset.mem_range.1 hj)).le, t, t', l, l'⟩

theorem firstLinks_nodes_rev (N : ℕ) (S : ℕ → Finset V) : growthNodes N (fun j => S (N - j)) = growthNodes N S := by
  ext v; simp only [growthNodes, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨fun ⟨j, _, h⟩ => ⟨N - j, by omega, h⟩, fun ⟨j, hj, h⟩ => ⟨N - j, by omega, by rwa [Nat.sub_sub_self (by omega)]⟩⟩

theorem firstLinks_all_rev (N : ℕ) (A ω : ℕ → ℝ) : growthAll N (fun j => A (N - j)) (fun j => ω (N - 1 - j)) = growthAll N A ω := by
  rw [growthAll, growthAll, growth_sum_rev, Finset.sum_range_reflect ω N]

/-- **A row of parts with capped cuts is a part**, online. -/
theorem firstLinks_row (R : GrowthRow G B lo hi N S p q A W Z ω) (hC : FirstCap hi N p q ω H) :
    GrowthRun G B lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) (firstLow N p q H Z) := by
  have o0 : 0 ≤ ∑ j ∈ Finset.range N, ω j := Finset.sum_nonneg fun j hj => (R.pos j (Finset.mem_range.1 hj)).le
  have t := firstLinks_total R.rev hC.rev
  have c := firstLinks_circle R.rev hC.rev
  have e2 : ∑ j ∈ Finset.range N, ω (N - 1 - j) = ∑ j ∈ Finset.range N, ω j := Finset.sum_range_reflect ω N
  simp only [firstLinks_nodes_rev, e2, firstLinks_all_rev, firstLinks_low_rev, Nat.sub_zero, Nat.sub_self, ← R.first, ← R.last] at t c
  exact firstLinks_join R (add_nonneg (Finset.sum_nonneg fun j hj => (R.run j (by have := Finset.mem_range.1 hj; omega)).posA) o0) (firstLinks_total R hC) (firstLinks_circle R hC) t c

/-! ### Rows with capped cuts, offline -/

/-- **The layout of a row with cap `H'`**: `GrowthLayout`, where a cut may also have upper ends above `H'`, if `H'` is at least `38/25` of its lower end.  Then `heavy` asks of the
next level only that its cuts start at `38/25` of the lower ends beside them, that is at `19/25` of the upper ends. -/
structure FirstLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H ω : ℕ → ℝ) (H' : ℝ) : Prop where
  base : GrowthLayout G lo (fun e => min (hi e) H') N S p q H ω H'
  twice : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → hi s(x, y) ≤ 2 * ω i
  cap : FirstCap hi N p q ω H'

/-- `Z` reads only the links inside `S`. -/
def FirstLocal (S : Finset V) (Z : (Sym2 V → ℝ) → ℝ) : Prop := ∀ w w' : Sym2 V → ℝ, (∀ a ∈ S, ∀ b ∈ S, w s(a, b) = w' s(a, b)) → Z w = Z w'

omit [DecidableEq V] in
theorem firstLinks_cut_congr (H : ℝ) {w w' : Sym2 V → ℝ} (h : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → w s(x, y) = w' s(x, y)) :
    firstCut H p q i w = firstCut H p q i w' := by
  unfold firstCut growthCut
  rw [h _ _ (Or.inl rfl) (Or.inl rfl), h _ _ (Or.inl rfl) (Or.inr rfl), h _ _ (Or.inr rfl) (Or.inl rfl), h _ _ (Or.inr rfl) (Or.inr rfl)]

theorem firstLinks_low_local (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hZ : ∀ i ≤ N, FirstLocal (S i) (Z i)) : FirstLocal (growthNodes N S) (firstLow N p q H Z) := by
  intro w w' h
  have sub : ∀ {i v}, i ≤ N → v ∈ S i → v ∈ growthNodes N S := fun hi hv => growth_sub hi S hv
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun hi hx => sub hi (by
    rcases hx with rfl | rfl
    exacts [(hm _ hi).1, (hm _ hi).2])
  unfold firstLow
  refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
  · have hi : i ≤ N := by have := Finset.mem_range.1 hi; omega
    exact hZ i hi w w' fun a ha b hb => h a (sub hi ha) b (sub hi hb)
  · have hi := Finset.mem_range.1 hi
    exact firstLinks_cut_congr H fun x y hx hy => h x (port hi.le hx) y (port hi hy)

/-- **A row of parts with capped cuts is a part**, offline: cap the links of the cuts at `H'` and use `GrowthLayout.off`. -/
theorem FirstLayout.off {H ω : ℕ → ℝ} {H' : ℝ} (L : FirstLayout G lo hi N S p q H ω H') (hB : growthNodes N S ⊆ B) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (h : ∀ i ≤ N, GrowthOff G B lo hi (S i) (p i) (q i) (H i) (Z i)) (hZ : ∀ i ≤ N, FirstLocal (S i) (Z i)) :
    GrowthOff G B lo hi (growthNodes N S) (p 0) (p N) H' (firstLow N p q H' Z) := by
  classical
  intro w hw r u f hr hf hmin hu
  let P : Sym2 V → Prop := fun e => ∃ i < N, ∃ x y, (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) ∧ e = s(x, y)
  let cap : (Sym2 V → ℝ) → Sym2 V → ℝ := fun g e => if P e then min (g e) H' else g e
  have hP : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → P s(x, y) := fun hi hx hy => ⟨_, hi, _, _, hx, hy, rfl⟩
  have cap1 : ∀ (g : Sym2 V → ℝ) {e}, P e → cap g e = min (g e) H' := fun g e he => ite_eq_left he
  have cap0 : ∀ (g : Sym2 V → ℝ) {e}, ¬ P e → cap g e = g e := fun g e he => ite_eq_right he
  have cle : ∀ (g : Sym2 V → ℝ) e, cap g e ≤ g e := fun g e => by
    by_cases he : P e
    · rw [cap1 g he]; exact min_le_left _ _
    · rw [cap0 g he]
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi hx => by
    rcases hx with rfl | rfl
    exacts [(hm _ hi).1, (hm _ hi).2]
  have L1 : GrowthLayout G lo (cap hi) N S p q H ω H' := { L.base with
    cut := fun i hi x y hx hy => by rw [cap1 _ (hP hi hx hy)]; exact L.base.cut i hi x y hx hy }
  have ok : GrowthOk G B lo (cap hi) (cap w) := fun a b hab => by
    by_cases he : P s(a, b)
    · rw [cap1 _ he, cap1 _ he]
      refine ⟨le_min (hw a b hab).1 ?_, min_le_min_right _ (hw a b hab).2⟩
      obtain ⟨i, hi, x, y, hx, hy, e⟩ := he
      have k := hw a b hab
      rw [e] at k ⊢
      have := L.base.pos i hi
      rcases L.cap i hi x y hx hy with h1 | h1
      · exact k.1.trans (k.2.trans h1)
      · rw [(L.base.cut i hi x y hx hy).2.1]; linarith
    · rw [cap0 _ he, cap0 _ he]; exact hw a b hab
  have key := L1.off hB hm (fun i hi w' hw' => h i hi w' fun a b hab => ⟨(hw' a b hab).1, (hw' a b hab).2.trans (cle _ _)⟩) (cap w) ok r u f hr hf hmin fun v hv hne =>
    (hu v hv hne).imp id fun ⟨k1, k2⟩ => ⟨k1, by
      by_cases he : P s(u v, v)
      · rw [cap1 _ he]; exact le_min k2 le_rfl
      · rw [cap0 _ he]; exact k2⟩
  have md : ∀ a b c : ℝ, min (min a b) c = min (min a c) (min b c) := fun a b c => inf_inf_distrib_right a b c
  have e1 : growthLow N p q Z (cap w) = firstLow N p q H' Z w := by
    unfold growthLow firstLow
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
    · have hi : i ≤ N := by have := Finset.mem_range.1 hi; omega
      refine hZ i hi _ _ fun a ha b hb => cap0 _ ?_
      rintro ⟨j, hj, x, y, hx, hy, e⟩
      have hx := port hj.le hx
      have hy := port hj hy
      have same : ∀ {j}, j ≤ N → ∀ v ∈ S i, v ∈ S j → i = j := fun hj v h1 h2 => by
        by_contra hne; exact Finset.disjoint_left.1 (L.base.apart i hi _ hj hne) h1 h2
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := same hj.le _ ha hx; have := same hj _ hb hy; omega
      · have := same hj.le _ hb hx; have := same hj _ ha hy; omega
    · have hi := Finset.mem_range.1 hi
      unfold firstCut growthCut
      rw [cap1 _ (hP hi (Or.inl rfl) (Or.inl rfl)), cap1 _ (hP hi (Or.inl rfl) (Or.inr rfl)), cap1 _ (hP hi (Or.inr rfl) (Or.inl rfl)), cap1 _ (hP hi (Or.inr rfl) (Or.inr rfl)),
        ← md, ← md, ← md]
  rw [← e1]
  exact key.trans (Finset.sum_le_sum fun v _ => cle _ _)

end Cap

/-! ## The first level: single links beside cuts that start below their upper ends -/

section Level

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A W ℓ : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℝ} {i : ℕ} {a a' b b' c : V} {w ν : Sym2 V → ℝ}
  {Kn : (Sym2 V → ℝ) → Prop} {U U' : Finset V} {C : (Sym2 V → ℝ) → ℝ} {H : ℝ}

/-- **The links of depth `0` of a level**: every part but the two ends is one link, announced in `[ℓ i, 2 ℓ i]`, and all cuts start at the same `ω`, between `ℓ i` and `38/25 ℓ i`.
So a link of depth `0` may be dearer than the cuts beside it. -/
structure FirstLinks (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (p q : ℕ → V) (ℓ : ℕ → ℝ) (ω : ℝ) : Prop where
  two : 2 ≤ N
  link : ∀ i, 0 < i → i < N → G.Adj (p i) (q i) ∧ lo s(p i, q i) = ℓ i ∧ hi s(p i, q i) ≤ 2 * ℓ i ∧ ℓ i ≤ ω ∧ ω ≤ 38 / 25 * ℓ i

/-- **What a link of depth `0` is worth offline**: its weight, but at most `ω`, for a walk can leave it out and use links of the cuts instead. -/
noncomputable def firstLink (N : ℕ) (p q : ℕ → V) (ω : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := if 0 < i ∧ i < N then min (w s(p i, q i)) ω else 0

/-- The lower ends of the links of depth `0`. -/
noncomputable def firstEnd (N : ℕ) (ℓ : ℕ → ℝ) (i : ℕ) : ℝ := if 0 < i ∧ i < N then ℓ i else 0

omit [DecidableEq V] in
/-- Cross one link, then go on; both ends count as visited. -/
theorem firstLinks_step (hab : BranchLink G B a b) (h : ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => Kn w ∧ ∀ e, b ∈ e → w e = ν e) b c U fun w => C w - w s(a, b))
    (hU : ∀ v ∈ U', v = a ∨ v ∈ U) : GrowthPlan G B Kn a c U' C :=
  (growth_stay (U := {a}) (C := fun _ => 0) hab.2.1 (by simp) fun _ _ => le_rfl).seq (U₂ := U)
    (fun _ => growth_cross hab fun ν => (h ν).mono (fun _ h => ⟨h.1.1, h.2⟩) subset_rfl fun w _ => by simp) fun v hv => (hU v hv).imp Finset.mem_singleton.2 id

/-- **A single link is a part**, with numbers chosen for the price `w` one way and `2 w` there and back. -/
theorem firstLinks_link_run {x y : V} (hxy : BranchLink G B x y) {l : ℝ} (hl : 0 ≤ l) (h2 : hi s(x, y) ≤ 2 * l) :
    GrowthRun G B lo hi {x, y} x y 0 (3 * l) fun w => (w s(x, y) + 49 * (3 * l) / 5000) / 2 := by
  have go : ∀ {x y : V}, BranchLink G B x y → GrowthPlan G B (GrowthOk G B lo hi) x y {x, y} fun w => w s(x, y) := fun {x y} h =>
    firstLinks_step (U := {y}) h (fun _ => growth_stay h.2.2 (by simp) fun w _ => by simp) (by simp)
  have rd : ∀ {x y : V}, BranchLink G B x y → GrowthPlan G B (GrowthOk G B lo hi) x x {x, y} fun w => 2 * w s(x, y) := fun {x y} h =>
    firstLinks_step (U := {y}) h (fun _ => firstLinks_step (U := ∅) h.symm (fun _ => growth_stay h.2.1 (by simp) fun w _ => by
      rw [Sym2.eq_swap (a := y)]; linarith) (by simp)) (by simp)
  have e : ({y, x} : Finset V) = {x, y} := Finset.pair_comm y x
  have ub : ∀ w, GrowthOk G B lo hi w → w s(x, y) ≤ 2 * l := fun w hw => (hw x y hxy).2.trans h2
  have e2 : s(y, x) = s(x, y) := Sym2.eq_swap
  refine ⟨by simp, by simp, le_rfl, by linarith, (go hxy).mono (fun _ h => h) subset_rfl fun w hw => ?_, (e ▸ go hxy.symm).mono (fun _ h => h) subset_rfl fun w hw => ?_,
    (rd hxy).mono (fun _ h => h) subset_rfl fun w hw => ?_, (e ▸ rd hxy.symm).mono (fun _ h => h) subset_rfl fun w hw => ?_⟩
  all_goals
    have := ub w hw
    simp only [growthThru, growthLoop, e2]; linarith

/-! ### Through the level -/

/-- **One link of depth `0` of weight `c` and the next cut**, whose capped weight is `y`, over the link of weight `m` at the second port; `f` is the best link of the cut at the first port.
The walk gains, unless `c` is dear and `f` is cheap. -/
theorem firstLinks_walk_gain {ω l c f m z y : ℝ} (l1 : l ≤ ω) (l2 : ω ≤ 38 / 25 * l) (c1 : l ≤ c) (c2 : c ≤ 2 * l) (m1 : ω ≤ m) (m2 : m ≤ 2 * ω) (f1 : ω ≤ f)
    (hz : m ≤ z ∨ f ≤ z) (hy : y = z ∨ 38 / 25 * ω ≤ y) :
    c + m ≤ 2 * min c ω + 2 * y ∧ ((c ≤ 2 * ω - 51 / 5000 * ω ∨ 101 / 100 * ω ≤ f) → c + m ≤ 2 * min c ω + 2 * y - 51 / 5000 * ω) := by
  have key : c ≤ 2 * min c ω ∧ (c ≤ 2 * ω - 51 / 5000 * ω → c + 51 / 5000 * ω ≤ 2 * min c ω) := by
    rcases min_cases c ω with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · exact ⟨by linarith, fun _ => by linarith⟩
    · exact ⟨by linarith, fun _ => by linarith⟩
  have hy' : m ≤ 2 * y ∧ (101 / 100 * ω ≤ f → m + 51 / 5000 * ω ≤ 2 * y) := by
    rcases hy with rfl | hy
    · rcases hz with h | h
      · exact ⟨by linarith, fun _ => by linarith⟩
      · exact ⟨by linarith, fun _ => by linarith⟩
    · exact ⟨by linarith, fun _ => by linarith⟩
  refine ⟨by linarith [key.1, hy'.1], ?_⟩
  rintro (h | h)
  · linarith [key.2 h, hy'.1]
  · linarith [key.1, hy'.2 h]

omit [DecidableEq V] in
theorem firstLinks_pair_sub {i : ℕ} (h : GrowthPair p q i a a') {v : V} (hv : v = p i ∨ v = q i) : v = a ∨ v = a' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hv, hv.symm]

omit [DecidableEq V] in
/-- The two ports of a part between the ends are joined by a link of depth `0`. -/
theorem firstLinks_link_spec (R : GrowthRow G B lo hi N S p q A W Z fun _ => ω) (D : FirstLinks G lo hi N p q ℓ ω) (h0 : 0 < i) (hN : i < N) (h : GrowthPair p q i a a') :
    BranchLink G B a a' ∧ ∀ w, GrowthOk G B lo hi w → ℓ i ≤ w s(a, a') ∧ w s(a, a') ≤ 2 * ℓ i ∧ firstLink N p q ω i w = min (w s(a, a')) ω := by
  obtain ⟨d1, d2, d3, -, -⟩ := D.link i h0 hN
  have L : BranchLink G B (p i) (q i) := ⟨d1, R.mem hN.le (Or.inl rfl), R.mem hN.le (Or.inr rfl)⟩
  have e : s(a, a') = s(p i, q i) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, Sym2.eq_swap]
  refine ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [L, L.symm], fun w hw => ?_⟩
  rw [e]
  have := hw _ _ L
  exact ⟨d2 ▸ this.1, this.2.trans d3, ite_eq_left ⟨h0, hN⟩⟩

/-- **Walk**: over the link of depth `0`, then over the best link at its second port. -/
theorem firstLinks_walk (R : GrowthRow G B lo hi N S p q A W Z fun _ => ω) (D : FirstLinks G lo hi N p q ℓ ω) (hS : ∀ i ≤ N, ∀ v ∈ S i, v = p i ∨ v = q i)
    (h0 : 0 < i) (hN : i < N) (h : GrowthPair p q i a a') {F : (Sym2 V → ℝ) → ℝ} (hK : ∀ w, Kn w → GrowthOk G B lo hi w)
    (hF : ∀ w, Kn w → ∀ m, ω ≤ m → m ≤ 2 * ω → (m ≤ growthCut p q i w ∨ (w s(a, b) ≤ growthCut p q i w ∧ ω ≤ w s(a, b))) → w s(a, a') + m ≤ F w)
    (hb : GrowthPair p q (i + 1) b b') (hbb : ∀ w, Kn w → w s(a, b) ≤ w s(a, b'))
    (IH : ∀ e e', GrowthPair p q (i + 1) e e' → GrowthPlan G B (GrowthOk G B lo hi) e c U C) (hU : ∀ v ∈ U', v ∈ S i ∨ v ∈ U) :
    GrowthPlan G B Kn a c U' fun w => F w + C w := by
  have L := (firstLinks_link_spec R D h0 hN h).1
  refine firstLinks_step (U := insert a' U) L (fun ν => ?_) fun v hv => ?_
  · obtain ⟨e, e', he, hee⟩ := growth_pick p q (i + 1) a' ν
    refine firstLinks_step (U := U) (R.link hN h.right he.left) (fun _ => ?_) fun v hv => Finset.mem_insert.1 hv
    refine (IH e e' he).mono (fun w hw => hK w hw.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨hw, hν⟩, -⟩ := hw
    rw [← hν _ (Sym2.mem_mk_left a' e), ← hν _ (Sym2.mem_mk_left a' e')] at hee
    have f1 := R.range hN (hK w hw) h.right he.left
    have f2 := R.range hN (hK w hw) h.left hb.left
    have := hF w hw (w s(a', e)) f1.1 f1.2 (by
      rcases growthCut_cases h hb w with h1 | h1 | h1 | h1
      · exact Or.inr ⟨h1.ge, f2.1⟩
      · exact Or.inr ⟨h1 ▸ hbb w hw, f2.1⟩
      all_goals
        left; rw [h1]
        rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact le_rfl | exact hee)
    linarith
  · rcases hU v hv with hv | hv
    · exact (firstLinks_pair_sub h (hS i hN.le v hv)).imp id fun h => by rw [h]; exact Finset.mem_insert_self _ _
    · exact Or.inr (Finset.mem_insert_of_mem hv)

/-- At the last node. -/
theorem firstLinks_end {ω' : ℕ → ℝ} (R : GrowthRow G B lo hi N S p q A W Z ω') (hS : ∀ i ≤ N, ∀ v ∈ S i, v = p i ∨ v = q i) (hd : i = N) (h : GrowthPair p q i a a') (hc : ∀ w, Kn w → 0 ≤ C w) :
    GrowthPlan G B Kn a (p N) ((Finset.Icc i N).biUnion S) C := by
  subst hd
  obtain ⟨rfl, rfl⟩ := R.pair_last h
  refine growth_stay (R.mem le_rfl (Or.inl rfl)) (fun v hv => ?_) hc
  rw [Finset.Icc_self, Finset.singleton_biUnion] at hv
  exact (hS i le_rfl v hv).elim id fun h => h.trans R.last.symm

/-- **Through a level**, from the first visited port of part `i`.  The robot goes over the link of depth `0` (`firstLinks_walk`), unless it is dear and a link ahead is cheap: then it crosses the next cut **three
times** and leaves out this link and the next one.  It gains at every cut, but for the last one. -/
theorem firstLinks_zigzag (R : GrowthRow G B lo hi N S p q A W Z fun _ => ω) (hC : FirstCap hi N p q (fun _ => ω) H) (D : FirstLinks G lo hi N p q ℓ ω)
    (hS : ∀ i ≤ N, ∀ v ∈ S i, v = p i ∨ v = q i) : ∀ d i, i + d = N → 0 < i → ∀ a a', GrowthPair p q i a a' →
    GrowthPlan G B (GrowthOk G B lo hi) a (p N) ((Finset.Icc i N).biUnion S) fun w =>
      51 / 5000 * ω + ∑ j ∈ Finset.Ico i N, (2 * firstLink N p q ω j w + 2 * firstCut H p q j w - 51 / 5000 * ω)
  | 0, i, hd, h0, a, a', h => by
    obtain rfl : i = N := by omega
    have o0 : 0 < ω := R.pos 0 h0
    exact firstLinks_end R hS rfl h fun w _ => by rw [Finset.Ico_self, Finset.sum_empty]; linarith
  | 1, i, hd, h0, a, a', h => by
    have hN : i < N := by omega
    obtain ⟨-, -, -, l1, l2⟩ := D.link i h0 hN
    refine growth_look (R.mem hN.le h.left) fun ν => ?_
    obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
    refine (firstLinks_walk R D hS h0 hN h (F := fun w => 2 * firstLink N p q ω i w + 2 * firstCut H p q i w) (fun _ h => h.1) (fun w hw m m1 m2 hz => ?_) hb
      (fun w hw => by rw [hw.2 _ (Sym2.mem_mk_left a b), hw.2 _ (Sym2.mem_mk_left a b')]; exact hbb)
      (C := fun _ => 0) (fun e e' he => firstLinks_end R hS (by omega) he fun _ _ => le_rfl) fun v hv => growth_cover hN S hv).mono (fun _ h => h) subset_rfl fun w _ => ?_
    · obtain ⟨-, k⟩ := firstLinks_link_spec R D h0 hN h
      obtain ⟨c1, c2, c3⟩ := k w hw.1
      have s1 := (firstLinks_cut_spec R hC hN hw.1).1
      rw [c3]
      exact (firstLinks_walk_gain l1 l2 c1 c2 m1 m2 (R.range hN hw.1 h.left hb.left).1 (hz.imp id And.left) s1).1
    · obtain rfl : N = i + 1 := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hN, Finset.Ico_self, Finset.sum_empty]; linarith
  | d + 2, i, hd, h0, a, a', h => by
    have hN : i < N := by omega
    have hN' : i + 1 < N := by omega
    have o0 : 0 < ω := R.pos i hN
    obtain ⟨-, -, -, l1, l2⟩ := D.link i h0 hN
    obtain ⟨-, -, -, l3, l4⟩ := D.link (i + 1) (by omega) hN'
    obtain ⟨-, k⟩ := firstLinks_link_spec R D h0 hN h
    refine growth_look (R.mem hN.le h.left) fun ν => ?_
    obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
    by_cases hc : ν s(a, a') ≤ 2 * ω - 51 / 5000 * ω ∨ 101 / 100 * ω ≤ ν s(a, b)
    · refine (firstLinks_walk R D hS h0 hN h (F := fun w => 2 * firstLink N p q ω i w + 2 * firstCut H p q i w - 51 / 5000 * ω) (fun _ h => h.1) (fun w hw m m1 m2 hz => ?_) hb
        (fun w hw => by rw [hw.2 _ (Sym2.mem_mk_left a b), hw.2 _ (Sym2.mem_mk_left a b')]; exact hbb)
        (firstLinks_zigzag R hC D hS (d + 1) (i + 1) (by omega) (by omega)) fun v hv => growth_cover hN S hv).mono (fun _ h => h) subset_rfl fun w _ => ?_
      · obtain ⟨c1, c2, c3⟩ := k w hw.1
        have s1 := (firstLinks_cut_spec R hC hN hw.1).1
        rw [c3]
        rw [← hw.2 _ (Sym2.mem_mk_left a a'), ← hw.2 _ (Sym2.mem_mk_left a b)] at hc
        exact (firstLinks_walk_gain l1 l2 c1 c2 m1 m2 (R.range hN hw.1 h.left hb.left).1 (hz.imp id And.left) s1).2 hc
      · rw [Finset.sum_eq_sum_Ico_succ_bot hN]; linarith
    · -- the cut is crossed three times
      obtain ⟨-, k'⟩ := firstLinks_link_spec R D (Nat.succ_pos i) hN' hb
      have pe := (show GrowthPair p q (i + 1 + 1) (p (i + 1 + 1)) (q (i + 1 + 1)) from Or.inl ⟨rfl, rfl⟩)
      refine firstLinks_step (U := insert b (insert a' (insert b' ((Finset.Icc (i + 1 + 1) N).biUnion S)))) (R.link hN h.left hb.left) (fun _ => ?_) fun v hv => ?_
      · refine firstLinks_step (U := insert a' (insert b' ((Finset.Icc (i + 1 + 1) N).biUnion S))) (R.link hN h.right hb.left).symm (fun _ => ?_) fun v hv => Finset.mem_insert.1 hv
        refine firstLinks_step (U := insert b' ((Finset.Icc (i + 1 + 1) N).biUnion S)) (R.link hN h.right hb.right) (fun _ => ?_) fun v hv => Finset.mem_insert.1 hv
        refine firstLinks_step (U := (Finset.Icc (i + 1 + 1) N).biUnion S) (R.link hN' hb.right pe.left) (fun _ => ?_) fun v hv => Finset.mem_insert.1 hv
        refine (firstLinks_zigzag R hC D hS d (i + 1 + 1) (by omega) (by omega) _ _ pe).mono (fun _ h => h.1.1.1.1.1) subset_rfl fun w hw => ?_
        obtain ⟨⟨⟨⟨⟨hw, hν⟩, -⟩, -⟩, -⟩, -⟩ := hw
        rw [← hν _ (Sym2.mem_mk_left a a'), ← hν _ (Sym2.mem_mk_left a b)] at hc
        push Not at hc
        rw [Finset.sum_eq_sum_Ico_succ_bot hN, Finset.sum_eq_sum_Ico_succ_bot hN']
        obtain ⟨-, c2, c3⟩ := k w hw
        obtain ⟨c4, -, c5⟩ := k' w hw
        have g1 := R.range hN hw h.right hb.left
        have g2 := R.range hN hw h.right hb.right
        have g3 := R.range hN' hw hb.right pe.left
        have s1 := (firstLinks_cut_spec R hC hN hw).2.1
        have s2 := (firstLinks_cut_spec R hC hN' hw).2.1
        have m1 : min (w s(a, a')) ω = ω := min_eq_right (by linarith [hc.1])
        have m2 : ℓ (i + 1) ≤ min (w s(b, b')) ω := le_min c4 l3
        rw [c3, c5, m1, Sym2.eq_swap (a := b) (b := a')]
        linarith [hc.2]
      · rcases growth_cover hN S hv with hv | hv
        · exact (firstLinks_pair_sub h (hS i hN.le v hv)).imp id fun h => by simp [h]
        · rcases growth_cover hN' S hv with hv | hv
          · rcases firstLinks_pair_sub hb (hS (i + 1) (by omega) v hv) with h | h <;> simp [h]
          · exact Or.inr (by simp only [Finset.mem_insert]; exact Or.inr (Or.inr (Or.inr hv)))

/-- **On two rails**: to the last node over one port of every part, and back over the other one, for `4 ω` per cut. -/
theorem firstLinks_rails (R : GrowthRow G B lo hi N S p q A W Z fun _ => ω) (hS : ∀ i ≤ N, ∀ v ∈ S i, v = p i ∨ v = q i) : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' →
    GrowthPlan G B (GrowthOk G B lo hi) a a' ((Finset.Icc i N).biUnion S) fun _ => 4 * ω * d
  | 0, i, hd, a, a', h => by
    obtain rfl : i = N := by omega
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    refine growth_stay (R.mem le_rfl (Or.inl rfl)) (fun v hv => ?_) fun w _ => by simp
    rw [Finset.Icc_self, Finset.singleton_biUnion] at hv
    exact (hS i le_rfl v hv).elim id fun h => h.trans R.last.symm
  | d + 1, i, hd, a, a', h => by
    have hN : i < N := by omega
    have pe := (show GrowthPair p q (i + 1) (p (i + 1)) (q (i + 1)) from Or.inl ⟨rfl, rfl⟩)
    refine firstLinks_step (U := insert a' ((Finset.Icc (i + 1) N).biUnion S)) (R.link hN h.left pe.left) (fun _ => ?_) fun v hv => ?_
    · refine ((firstLinks_rails R hS d (i + 1) (by omega) _ _ pe).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := {a'}) (fun _ => ?_) fun v hv =>
        (Finset.mem_insert.1 hv).symm.imp id Finset.mem_singleton.2
      refine firstLinks_step (U := {a'}) (R.link hN h.right pe.right).symm (fun _ => growth_stay (R.mem hN.le h.right) (by simp) fun w hw => ?_) fun v hv => Or.inr hv
      have g1 := R.range hN hw.1.1.1 h.left pe.left
      have g2 := R.range hN hw.1.1.1 h.right pe.right
      rw [Sym2.eq_swap (a := q (i + 1))]
      push_cast
      linarith
    · rcases growth_cover hN S hv with hv | hv
      · exact (firstLinks_pair_sub h (hS i hN.le v hv)).imp id fun h => by simp [h]
      · exact Or.inr (Finset.mem_insert_of_mem hv)

/-! ### The level is a part -/

theorem firstLinks_sum_ge {κ : ℝ} {g : ℕ → ℝ} (hN : 1 ≤ N) (h0 : 0 ≤ g 0) (h1 : 0 ≤ g N) (h : ∀ i, 0 < i → i < N → κ ≤ g i) :
    (N - 1) * κ ≤ ∑ j ∈ Finset.range (N + 1), g j := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have := Finset.card_nsmul_le_sum (Finset.range m) (fun j => g (j + 1)) κ fun j hj => h _ (by omega) (by have := Finset.mem_range.1 hj; omega)
  rw [Finset.card_range, nsmul_eq_mul] at this
  push_cast
  linarith

omit [DecidableEq V] in
/-- At the first node all links of the first cut are seen. -/
theorem firstLinks_seen {ω' : ℕ → ℝ} (R : GrowthRow G B lo hi N S p q A W Z ω') (_ : 0 < N) (hb : GrowthPair p q 1 b b') (hbb : w s(p 0, b) ≤ w s(p 0, b')) : growthCut p q 0 w = w s(p 0, b) := by
  refine le_antisymm (growthCut_le p q (Or.inl rfl) hb.left w) ?_
  rcases growthCut_cases (Or.inl ⟨rfl, rfl⟩) hb w with h | h | h | h <;> rw [h]
  · exact hbb
  · rw [← R.first]
  · rw [← R.first]; exact hbb

omit [DecidableEq V] in
theorem firstLinks_end_facts (D : FirstLinks G lo hi N p q ℓ ω) (h0 : 0 < ω) : (∀ i, 0 ≤ firstEnd N ℓ i ∧ firstEnd N ℓ i ≤ ω) ∧ firstEnd N ℓ 0 = 0 ∧ firstEnd N ℓ N = 0 := by
  refine ⟨fun i => ?_, by simp [firstEnd], by simp [firstEnd]⟩
  unfold firstEnd
  split_ifs with h
  · obtain ⟨-, -, -, l1, l2⟩ := D.link i h.1 h.2
    exact ⟨by linarith, l1⟩
  · exact ⟨le_rfl, h0.le⟩

/-- **Through a level**, in the numbers of the parts. -/
theorem firstLinks_level_thru (R : GrowthRow G B lo hi N S p q A W Z fun _ => ω) (hC : FirstCap hi N p q (fun _ => ω) H) (D : FirstLinks G lo hi N p q ℓ ω)
    (hS : ∀ i ≤ N, ∀ v ∈ S i, v = p i ∨ v = q i) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S)
      (growthThru (growthAll N (firstEnd N ℓ) fun _ => ω) (∑ _j ∈ Finset.range N, ω) (firstLow N p q H (firstLink N p q ω))) := by
  have hN : 0 < N := by have := D.two; omega
  have o0 : 0 < ω := R.pos 0 hN
  refine growth_look (R.mem hN.le (Or.inl rfl)) fun ν => ?_
  obtain ⟨b, b', hb, hbb⟩ := growth_pick p q 1 (p 0) ν
  refine firstLinks_step (U := (Finset.Icc 1 N).biUnion S) (R.link hN (Or.inl rfl) hb.left) (fun _ => ?_) fun v hv => ?_
  · refine (firstLinks_zigzag R hC D hS (N - 1) 1 (by omega) one_pos b b' hb).mono (fun _ h => h.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨hw, hν⟩, -⟩ := hw
    rw [← hν _ (Sym2.mem_mk_left (p 0) b), ← hν _ (Sym2.mem_mk_left (p 0) b')] at hbb
    have z0 := firstLinks_seen R hN hb hbb
    have z1 := R.range hN hw (Or.inl rfl) hb.left
    obtain ⟨s1, s2, s3⟩ := firstLinks_cut_spec R hC hN hw
    have gain : w s(p 0, b) ≤ 2 * firstCut H p q 0 w - ω := by
      rcases s1 with s1 | s1
      · rw [s1, z0]; linarith
      · linarith
    obtain ⟨f1, f2, f3⟩ := firstLinks_end_facts D o0
    have t1 : ∑ j ∈ Finset.range (N + 1), firstEnd N ℓ j ≤ N * ω := by
      rw [Finset.sum_range_succ, f3, add_zero]
      simpa using Finset.sum_le_card_nsmul (Finset.range N) _ ω fun j _ => (f1 j).2
    have t2 : ∑ j ∈ Finset.range (N + 1), firstLink N p q ω j w = ∑ j ∈ Finset.Ico 1 N, firstLink N p q ω j w := by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]; simp [firstLink]
    have t3 : ∑ j ∈ Finset.range N, firstCut H p q j w = firstCut H p q 0 w + ∑ j ∈ Finset.Ico 1 N, firstCut H p q j w := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
    have t4 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
    simp only [growthThru, growthAll, firstLow, t2, t3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul, t4]
    linarith
  · rw [growth_nodes_Icc] at hv
    refine (growth_cover hN S hv).imp (fun hv => ?_) id
    exact (hS 0 hN.le v hv).elim id fun h => h.trans R.first.symm

/-- **There and back through a level**, on two rails. -/
theorem firstLinks_level_loop (R : GrowthRow G B lo hi N S p q A W Z fun _ => ω) (hC : FirstCap hi N p q (fun _ => ω) H) (D : FirstLinks G lo hi N p q ℓ ω)
    (hS : ∀ i ≤ N, ∀ v ∈ S i, v = p i ∨ v = q i) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S)
      (growthLoop (growthAll N (firstEnd N ℓ) fun _ => ω) (∑ _j ∈ Finset.range N, ω) (firstLow N p q H (firstLink N p q ω))) := by
  have two := D.two
  have hN : 0 < N := by omega
  have o0 : 0 < ω := R.pos 0 hN
  refine growth_look (R.mem hN.le (Or.inl rfl)) fun ν => ?_
  obtain ⟨b, b', hb, hbb⟩ := growth_pick p q 1 (p 0) ν
  refine firstLinks_step (U := (Finset.Icc 1 N).biUnion S) (R.link hN (Or.inl rfl) hb.left) (fun _ => ?_) fun v hv => ?_
  · refine ((firstLinks_rails R hS (N - 1) 1 (by omega) b b' hb).mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := ∅) (fun _ => ?_) fun v hv => Or.inl hv
    refine firstLinks_step (U := ∅) (R.link hN (Or.inl rfl) hb.right).symm (fun _ => growth_stay (R.mem hN.le (Or.inl rfl)) (by simp) fun w hw => ?_) (by simp)
    obtain ⟨⟨⟨⟨hw, hν⟩, -⟩, -⟩, -⟩ := hw
    rw [← hν _ (Sym2.mem_mk_left (p 0) b), ← hν _ (Sym2.mem_mk_left (p 0) b')] at hbb
    have z0 := firstLinks_seen R hN hb hbb
    have z1 := R.range hN hw (Or.inl rfl) hb.left
    have z2 := R.range hN hw (Or.inl rfl) hb.right
    obtain ⟨s1, s2, s3⟩ := firstLinks_cut_spec R hC hN hw
    have gain : w s(p 0, b) ≤ 2 * firstCut H p q 0 w - ω := by
      rcases s1 with s1 | s1
      · rw [s1, z0]; linarith
      · linarith
    obtain ⟨f1, f2, f3⟩ := firstLinks_end_facts D o0
    have t1 : ∑ j ∈ Finset.range (N + 1), firstEnd N ℓ j ≤ N * ω := by
      rw [Finset.sum_range_succ, f3, add_zero]
      simpa using Finset.sum_le_card_nsmul (Finset.range N) _ ω fun j _ => (f1 j).2
    have t2 : (N - 1) * (25 / 38 * ω) ≤ ∑ j ∈ Finset.range (N + 1), firstLink N p q ω j w := by
      refine firstLinks_sum_ge hN (by simp [firstLink]) (by simp [firstLink]) fun i i0 i1 => ?_
      obtain ⟨-, -, -, l1, l2⟩ := D.link i i0 i1
      obtain ⟨c1, -, c3⟩ := (firstLinks_link_spec R D i0 i1 (Or.inl ⟨rfl, rfl⟩)).2 w hw
      rw [c3]; exact le_min (by linarith) (by linarith)
    have t3 : ∑ j ∈ Finset.range N, firstCut H p q j w = firstCut H p q 0 w + ∑ j ∈ Finset.Ico 1 N, firstCut H p q j w := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
    have t4 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have t5 : (N - 1) * ω ≤ ∑ j ∈ Finset.Ico 1 N, firstCut H p q j w := by
      have := Finset.card_nsmul_le_sum (Finset.Ico 1 N) (fun j => firstCut H p q j w) ω fun j hj => (firstLinks_cut_spec R hC (Finset.mem_Ico.1 hj).2 hw).2.1
      rwa [Nat.card_Ico, nsmul_eq_mul, t4] at this
    have t7 : (2 : ℝ) ≤ N := by exact_mod_cast two
    have t6 : ω ≤ (N - 1) * ω := le_mul_of_one_le_left o0.le (by linarith)
    rw [Sym2.eq_swap (a := b')]
    simp only [growthLoop, growthAll, firstLow, t3, Finset.sum_const, Finset.card_range, nsmul_eq_mul, t4]
    linarith
  · rw [growth_nodes_Icc] at hv
    refine (growth_cover hN S hv).imp (fun hv => ?_) id
    exact (hS 0 hN.le v hv).elim id fun h => h.trans R.first.symm

omit [DecidableEq V] in
/-- The level read from the other end. -/
theorem FirstLinks.rev (D : FirstLinks G lo hi N p q ℓ ω) : FirstLinks G lo hi N (fun j => q (N - j)) (fun j => p (N - j)) (fun j => ℓ (N - j)) ω where
  two := D.two
  link i h0 h1 := by
    have := D.link (N - i) (by omega) (by omega)
    rw [Sym2.eq_swap]
    exact ⟨this.1.symm, this.2⟩

/-- **A level is a part**, online. -/
theorem firstLinks_level (R : GrowthRow G B lo hi N S p q A W Z fun _ => ω) (hC : FirstCap hi N p q (fun _ => ω) H) (D : FirstLinks G lo hi N p q ℓ ω)
    (hS : ∀ i ≤ N, ∀ v ∈ S i, v = p i ∨ v = q i) :
    GrowthRun G B lo hi (growthNodes N S) (p 0) (p N) (growthAll N (firstEnd N ℓ) fun _ => ω) (∑ _j ∈ Finset.range N, ω) (firstLow N p q H (firstLink N p q ω)) := by
  have two := D.two
  have o0 : 0 < ω := R.pos 0 (by omega)
  have hS' : ∀ i ≤ N, ∀ v ∈ S (N - i), v = q (N - i) ∨ v = p (N - i) := fun i _ v hv => (hS _ (Nat.sub_le _ _) v hv).symm
  have c1 : ∀ {i}, i ≤ N → ((0 < i ∧ i < N) ↔ (0 < N - i ∧ N - i < N)) := fun hi => by omega
  have t := firstLinks_level_thru R.rev hC.rev D.rev hS'
  have l := firstLinks_level_loop R.rev hC.rev D.rev hS'
  have e1 : growthAll N (firstEnd N fun j => ℓ (N - j)) (fun _ => ω) = growthAll N (firstEnd N ℓ) fun _ => ω := by
    rw [← firstLinks_all_rev N (firstEnd N ℓ)]
    unfold growthAll
    refine congrArg₂ _ (Finset.sum_congr rfl fun j hj => ?_) rfl
    have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
    simp only [firstEnd, c1 hj]
  have e2 : firstLow N (fun j => q (N - j)) (fun j => p (N - j)) H (firstLink N (fun j => q (N - j)) (fun j => p (N - j)) ω) = firstLow N p q H (firstLink N p q ω) := by
    rw [← firstLinks_low_rev (Z := firstLink N p q ω)]
    funext w
    unfold firstLow
    refine congrArg₂ _ (Finset.sum_congr rfl fun j hj => ?_) rfl
    have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
    simp only [firstLink, c1 hj, Sym2.eq_swap (a := p (N - j))]
  simp only [firstLinks_nodes_rev, e1, e2, Nat.sub_zero, Nat.sub_self, ← R.first, ← R.last] at t l
  exact firstLinks_join R (add_nonneg (Finset.sum_nonneg fun j _ => ((firstLinks_end_facts D o0).1 j).1) (Finset.sum_nonneg fun _ _ => o0.le)) (firstLinks_level_thru R hC D hS) (firstLinks_level_loop R hC D hS) t l

/-- The nodes of a level by position. -/
def firstPair (p q : ℕ → V) (i : ℕ) : Finset V := {p i, q i}

/-- What the links of depth `0` weigh at most against the outside of their part. -/
noncomputable def firstTop (N : ℕ) (ω : ℝ) (i : ℕ) : ℝ := if 0 < i ∧ i < N then ω else 0

/-- **A link of depth `0` is a part**, offline: from outside its ends are reached over links of weight at least `ω`. -/
theorem firstLinks_link_off (D : FirstLinks G lo hi N p q ℓ ω) (h1 : p 0 = q 0) (h2 : p N = q N) (i : ℕ) (hi' : i ≤ N) :
    GrowthOff G B lo hi (firstPair p q i) (p i) (q i) (firstTop N ω i) (firstLink N p q ω i) := by
  intro w hw r u f hr hf hmin hu
  by_cases h : 0 < i ∧ i < N
  · obtain ⟨d1, -⟩ := D.link i h.1 h.2
    have hne : p i ≠ q i := d1.ne
    have hm : ∀ {v}, v ∈ firstPair p q i ↔ v = p i ∨ v = q i := by simp [firstPair]
    simp only [firstTop, h, and_self, ite_true] at hu
    simp only [firstLink, h, and_self, ite_true]
    -- the other node of the link
    have key : ∀ v, v ∈ firstPair p q i → v ≠ f → s(f, v) = s(p i, q i) → min (w s(p i, q i)) ω ≤ w s(u v, v) := fun v hv hvf e => by
      rcases hu v hv hvf with ⟨k1, k2, -⟩ | ⟨-, k2⟩
      · have : u v = f := by
          have k3 := k2.ne
          rcases hm.1 k1 with h3 | h3 <;> rcases hm.1 hv with h4 | h4 <;> rcases hm.1 hf with h5 | h5 <;> simp_all
        rw [this, e]; exact min_le_left _ _
      · exact (min_le_right _ _).trans k2
    rcases hm.1 hf with rfl | rfl
    · rw [show (firstPair p q i).erase (p i) = {q i} from Finset.erase_insert (by simpa using hne), Finset.sum_singleton]
      exact key _ (hm.2 (Or.inr rfl)) hne.symm rfl
    · rw [show (firstPair p q i).erase (q i) = {p i} by rw [firstPair, Finset.pair_comm]; exact Finset.erase_insert (by simpa using hne.symm), Finset.sum_singleton]
      exact key _ (hm.2 (Or.inl rfl)) hne Sym2.eq_swap
  · have e : p i = q i := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact h1
      · obtain rfl : i = N := by omega
        exact h2
    simp only [firstPair, ← e, Finset.pair_eq_singleton, Finset.mem_singleton] at hf ⊢
    simp [firstLink, h, hf]

theorem firstLinks_link_local (N : ℕ) (p q : ℕ → V) (ω : ℝ) (i : ℕ) : FirstLocal (firstPair p q i) (firstLink N p q ω i) := fun w w' h => by
  unfold firstLink; rw [h (p i) (by simp [firstPair]) (q i) (by simp [firstPair])]

/-- **The row of a level**: its links of depth `0` are parts with the numbers of `firstLinks_link_run`. -/
theorem firstLinks_level_row {H' : ℝ} (L : FirstLayout G lo hi N (firstPair p q) p q (firstTop N ω) (fun _ => ω) H') (D : FirstLinks G lo hi N p q ℓ ω)
    (hB : growthNodes N (firstPair p q) ⊆ B) : ∃ A W Z, GrowthRow G B lo hi N (firstPair p q) p q A W Z fun _ => ω := by
  have hm : ∀ i ≤ N, p i ∈ B ∧ q i ∈ B := fun i hi => ⟨hB (growth_sub hi _ (by simp [firstPair])), hB (growth_sub hi _ (by simp [firstPair]))⟩
  have run : ∀ i, ∃ a w z, i ≤ N → GrowthRun G B lo hi (firstPair p q i) (p i) (q i) a w z := fun i => by
    by_cases h : 0 < i ∧ i < N
    · obtain ⟨d1, -, d3, d4, d5⟩ := D.link i h.1 h.2
      have := L.base.pos i h.2
      exact ⟨_, _, _, fun h' => firstLinks_link_run ⟨d1, hm i h'⟩ (l := ℓ i) (by linarith) d3⟩
    · refine ⟨0, 0, fun _ => 0, fun h' => ?_⟩
      have e : p i = q i := by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · exact L.base.first
        · obtain rfl : i = N := by omega
          exact L.base.last
      have := ((GrowthPart.node (G := G) (lo := lo) (hi := hi) (p i)).main (B := B) (by simpa using (hm i h').1)).1
      simpa [firstPair, ← e] using this
  choose A W Z hR using run
  exact ⟨A, W, Z, hR, fun i hi => (growth_sub hi _).trans hB, L.base.first, L.base.last, L.base.pos,
    fun i hi x y hx hy => ⟨(L.base.cut i hi x y hx hy).1, (L.base.cut i hi x y hx hy).2.1, L.twice i hi x y hx hy⟩⟩

end Level

/-! ## Nested rows with first levels and capped cuts -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}

/-- **Nested rows, second version.**  A part is a single node, a row of parts (`FirstLayout`: a cut starts at least at `38/25` of the lower ends, or at least at the upper ends, of the
outermost cuts beside it), or a *level*: a row of single links that may be dearer than the cuts beside them (`FirstLinks`).  The numbers are those of `GrowthPart`. -/
inductive FirstPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → ℝ → ((Sym2 V → ℝ) → ℝ) → Prop
  | node (v : V) : FirstPart G lo hi {v} v v 0 0 0 fun _ => 0
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A W H : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℕ → ℝ} {H' : ℝ}
      (L : FirstLayout G lo hi N S p q H ω H') (h : ∀ i, i ≤ N → FirstPart G lo hi (S i) (p i) (q i) (A i) (W i) (H i) (Z i)) :
      FirstPart G lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) H' (firstLow N p q H' Z)
  | level {N : ℕ} {p q : ℕ → V} {ℓ : ℕ → ℝ} {ω H' : ℝ} (L : FirstLayout G lo hi N (firstPair p q) p q (firstTop N ω) (fun _ => ω) H') (D : FirstLinks G lo hi N p q ℓ ω) :
      FirstPart G lo hi (growthNodes N (firstPair p q)) (p 0) (p N) (growthAll N (firstEnd N ℓ) fun _ => ω) (∑ _j ∈ Finset.range N, ω) H' (firstLow N p q H' (firstLink N p q ω))

omit [DecidableEq V] in
theorem firstLinks_low_le {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A A' W ω : ℕ → ℝ} {Z Z' : ℕ → (Sym2 V → ℝ) → ℝ} {H' : ℝ} {w : Sym2 V → ℝ}
    (R : GrowthRow G B lo hi N S p q A' W Z' ω) (hw : GrowthOk G B lo hi w) (h : ∀ i ≤ N, Z i w ≤ 2 * A i) : firstLow N p q H' Z w ≤ 2 * growthAll N A ω := by
  unfold firstLow growthAll
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j hj => h j (by have := Finset.mem_range.1 hj; omega)) (Finset.sum_le_sum fun j hj => ?_)
  exact (min_le_left _ _).trans ((growthCut_le p q (Or.inl rfl) (Or.inl rfl) w).trans (R.range (Finset.mem_range.1 hj) hw (Or.inl rfl) (Or.inl rfl)).2)

/-- **What holds for every part**: the plans, the offline bound, `Z ≤ 2 A`, and `Z` reads only links inside the part. -/
theorem FirstPart.main {S : Finset V} {p q : V} {A W H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : FirstPart G lo hi S p q A W H Z) : S ⊆ B →
    GrowthRun G B lo hi S p q A W Z ∧ GrowthOff G B lo hi S p q H Z ∧ (∀ w, GrowthOk G B lo hi w → Z w ≤ 2 * A) ∧ FirstLocal S Z := by
  induction h with
  | node v =>
    intro hB
    obtain ⟨h1, h2, h3⟩ := (GrowthPart.node (G := G) (lo := lo) (hi := hi) v).main hB
    exact ⟨h1, h2, h3, fun _ _ _ => rfl⟩
  | @row N S p q A W H Z ω H' L h ih =>
    intro hB
    have ih := fun i hi => ih i hi ((growth_sub hi S).trans hB)
    have R : GrowthRow G B lo hi N S p q A W Z ω := ⟨fun i hi => (ih i hi).1, fun i hi => (growth_sub hi S).trans hB, L.base.first, L.base.last, L.base.pos,
      fun i hi x y hx hy => ⟨(L.base.cut i hi x y hx hy).1, (L.base.cut i hi x y hx hy).2.1, L.twice i hi x y hx hy⟩⟩
    have hm := fun i hi => And.intro (ih i hi).1.memp (ih i hi).1.memq
    exact ⟨firstLinks_row R L.cap, L.off hB hm (fun i hi => (ih i hi).2.1) fun i hi => (ih i hi).2.2.2, fun w hw => firstLinks_low_le R hw fun i hi => (ih i hi).2.2.1 w hw,
      firstLinks_low_local hm fun i hi => (ih i hi).2.2.2⟩
  | @level N p q ℓ ω H' L D =>
    intro hB
    obtain ⟨A, W, Z, R⟩ := firstLinks_level_row L D hB
    have hm : ∀ i ≤ N, p i ∈ firstPair p q i ∧ q i ∈ firstPair p q i := fun i _ => by simp [firstPair]
    refine ⟨firstLinks_level R L.cap D fun i _ v hv => by simpa [firstPair] using hv, L.off hB hm (fun i hi => firstLinks_link_off D L.base.first L.base.last i hi) fun i _ => firstLinks_link_local N p q ω i,
      fun w hw => firstLinks_low_le R hw fun i hi => ?_, firstLinks_low_local hm fun i _ => firstLinks_link_local N p q ω i⟩
    by_cases h : 0 < i ∧ i < N
    · obtain ⟨-, c2, c3⟩ := (firstLinks_link_spec R D h.1 h.2 (Or.inl ⟨rfl, rfl⟩)).2 w hw
      rw [c3, firstEnd, ite_eq_left h]; exact (min_le_left _ _).trans c2
    · rw [firstLink, firstEnd, ite_eq_right h, ite_eq_right h]; simp

/-- **The nested rows of `EstimatesGrowth` are nested rows here.** -/
theorem firstLinks_of_growth {S : Finset V} {p q : V} {A W H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : GrowthPart G lo hi S p q A W H Z) : ∃ Z', FirstPart G lo hi S p q A W H Z' := by
  induction h with
  | node v => exact ⟨_, .node v⟩
  | @row N S p q A W H Z ω H' L h ih =>
    choose! Z' hZ using ih
    refine ⟨_, FirstPart.row (H := H) (ω := ω) ⟨{ L with cut := fun i hi x y hx hy => ?_ }, fun i hi x y hx hy => (L.cut i hi x y hx hy).2.2.1,
      fun i hi x y hx hy => Or.inl (L.cut i hi x y hx hy).2.2.2⟩ hZ⟩
    obtain ⟨c1, c2, c3, c4⟩ := L.cut i hi x y hx hy
    exact ⟨c1, c2, (min_le_left _ _).trans c3, min_le_right _ _⟩

/-- **Nested rows with nodes `S`** from `p` to `q`. -/
def FirstChain (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : Prop := ∃ A W H Z, FirstPart G lo hi S p q A W H Z

/-- No tour costs less than the offline bound of a part. -/
theorem firstLinks_tour_ge {S : Finset V} {p q : V} {H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (O : GrowthOff G S lo hi S p q H Z) (hp : p ∈ S) (h0 : ∀ a b, BranchLink G S a b → 0 ≤ lo s(a, b))
    {w : Sym2 V → ℝ} (hw : GrowthOk G S lo hi w) {P : List V} (hP : ModesTour G S p q P) : Z w ≤ walkWeight w P := by
  obtain ⟨l, rfl⟩ : ∃ l, P = p :: l := by
    match P, hP.head with
    | x :: l, h => exact ⟨l, by rw [Option.some.inj h]⟩
  have e : (p :: l).toFinset = S := by ext v; rw [List.mem_toFinset]; exact hP.mem v
  obtain ⟨r, u, h1, h2, h3, h4⟩ := growth_entries (G := G) (B := S) (fun a b hab => (h0 a b hab).trans (hw a b hab).1) p l hP.chain
  rw [e] at h1 h4
  refine (O w hw r u p h1 hp (fun v hv => h2 v ((hP.mem v).2 hv)) fun v hv hne => Or.inl ?_).trans h4
  obtain ⟨k1, k2, k3⟩ := h3 v ((hP.mem v).2 hv) hne
  exact ⟨(hP.mem _).1 k1, k2.1, k3⟩

/-- **A plan for nested rows**, from one end to the other. -/
theorem FirstChain.plan {S : Finset V} {p q : V} (h : FirstChain G lo hi S p q) (h0 : ∀ a b, BranchLink G S a b → 0 ≤ lo s(a, b)) :
    ∃ W, ModesPlan G (GrowthOk G S lo hi) S p q growthRatio W := by
  obtain ⟨A, W, H, Z, h⟩ := h
  obtain ⟨R, O, hZ, -⟩ := h.main subset_rfl
  obtain ⟨T, t1, t2⟩ := R.thru
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw P hP => ((t2 w).2.2 hw).trans ?_⟩
  have key := firstLinks_tour_ge O R.memp h0 hw hP
  have := hZ w hw
  have := R.posW
  unfold growthThru growthRatio
  linarith

/-! ### The offline optimum of a level -/

/-- **Offline, dear links of depth `0` are left out**: if all links of the cuts weigh `ω`, a walk that knows this crosses every second cut three times. -/
theorem firstLinks_zip {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A W : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℝ} {Kn : (Sym2 V → ℝ) → Prop}
    (R : GrowthRow G B lo hi N S p q A W Z fun _ => ω) (hS : ∀ i ≤ N, ∀ v ∈ S i, v = p i ∨ v = q i)
    (hK : ∀ w, Kn w → ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → w s(x, y) = ω) : ∀ m i, i + 2 * m = N → ∀ a a', GrowthPair p q i a a' →
    GrowthPlan G B Kn a (p N) ((Finset.Icc i N).biUnion S) fun _ => 4 * ω * m
  | 0, i, hd, a, a', h => firstLinks_end R hS (by omega) h fun w _ => by simp
  | m + 1, i, hd, a, a', h => by
    have hN : i < N := by omega
    have hN' : i + 1 < N := by omega
    have hb := (show GrowthPair p q (i + 1) (p (i + 1)) (q (i + 1)) from Or.inl ⟨rfl, rfl⟩)
    have pe := (show GrowthPair p q (i + 1 + 1) (p (i + 1 + 1)) (q (i + 1 + 1)) from Or.inl ⟨rfl, rfl⟩)
    refine firstLinks_step (U := insert (p (i + 1)) (insert a' (insert (q (i + 1)) ((Finset.Icc (i + 1 + 1) N).biUnion S)))) (R.link hN h.left hb.left) (fun _ => ?_) fun v hv => ?_
    · refine firstLinks_step (U := insert a' (insert (q (i + 1)) ((Finset.Icc (i + 1 + 1) N).biUnion S))) (R.link hN h.right hb.left).symm (fun _ => ?_) fun v hv => Finset.mem_insert.1 hv
      refine firstLinks_step (U := insert (q (i + 1)) ((Finset.Icc (i + 1 + 1) N).biUnion S)) (R.link hN h.right hb.right) (fun _ => ?_) fun v hv => Finset.mem_insert.1 hv
      refine firstLinks_step (U := (Finset.Icc (i + 1 + 1) N).biUnion S) (R.link hN' hb.right pe.left) (fun _ => ?_) fun v hv => Finset.mem_insert.1 hv
      refine (firstLinks_zip R hS hK m (i + 1 + 1) (by omega) _ _ pe).mono (fun _ h => h.1.1.1.1) subset_rfl fun w hw => ?_
      have k := hK w hw.1.1.1.1
      rw [Sym2.eq_swap (a := p (i + 1)) (b := a'), k i hN _ _ h.left hb.left, k i hN _ _ h.right hb.left, k i hN _ _ h.right hb.right, k (i + 1) hN' _ _ hb.right pe.left]
      push_cast; linarith
    · rcases growth_cover hN S hv with hv | hv
      · exact (firstLinks_pair_sub h (hS i hN.le v hv)).imp id fun h => by simp [h]
      · rcases growth_cover hN' S hv with hv | hv
        · rcases hS (i + 1) (by omega) v hv with h | h <;> simp [h]
        · exact Or.inr (by simp only [Finset.mem_insert]; exact Or.inr (Or.inr (Or.inr hv)))

/-- **The exact offline optimum of one level, when its links of depth `0` are dear**: with `2 m` such links, each of weight at least `ω`, and all links of the cuts of weight `ω`, the cheapest tour costs
`(4 m + 1) ω`.  This is the bound `firstLow` used here.  The sum of the cuts of `EstimatesGrowth` is `(2 m + 1) ω` plus all links of depth `0`, up to `(6 m + 1) ω`. -/
theorem firstLinks_level_exact {N m : ℕ} {p q : ℕ → V} {ℓ : ℕ → ℝ} {ω H' : ℝ} (L : FirstLayout G lo hi N (firstPair p q) p q (firstTop N ω) (fun _ => ω) H') (D : FirstLinks G lo hi N p q ℓ ω)
    (hN : N = 2 * m + 1) (h0 : ∀ a b, BranchLink G (growthNodes N (firstPair p q)) a b → 0 ≤ lo s(a, b)) {w : Sym2 V → ℝ} (hw : GrowthOk G (growthNodes N (firstPair p q)) lo hi w)
    (h1 : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → w s(x, y) = ω) (h2 : ∀ i, 0 < i → i < N → ω ≤ w s(p i, q i)) :
    firstLow N p q H' (firstLink N p q ω) w = (4 * m + 1) * ω ∧
      IsLeast {c | ∃ P, ModesTour G (growthNodes N (firstPair p q)) (p 0) (p N) P ∧ c = walkWeight w P} ((4 * m + 1) * ω) := by
  obtain ⟨A, W, Z, R⟩ := firstLinks_level_row L D subset_rfl
  have hS : ∀ i ≤ N, ∀ v ∈ firstPair p q i, v = p i ∨ v = q i := fun i _ v hv => by simpa [firstPair] using hv
  have n0 : 0 < N := by omega
  have e : firstLow N p q H' (firstLink N p q ω) w = (4 * m + 1) * ω := by
    have e1 : ∀ j ∈ Finset.range N, firstCut H' p q j w = ω := fun j hj => by
      have hj := Finset.mem_range.1 hj
      obtain ⟨-, k2, k3⟩ := firstLinks_cut_spec R L.cap hj hw
      have := growthCut_le p q (Or.inl rfl) (Or.inl rfl) w (i := j)
      rw [h1 j hj _ _ (Or.inl rfl) (Or.inl rfl)] at this
      exact le_antisymm (k3.trans this) k2
    have e2 : ∑ j ∈ Finset.range (N + 1), firstLink N p q ω j w = ∑ j ∈ Finset.Ico 1 N, firstLink N p q ω j w := by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot n0]; simp [firstLink]
    have e3 : ∀ j ∈ Finset.Ico 1 N, firstLink N p q ω j w = ω := fun j hj => by
      have hj := Finset.mem_Ico.1 hj
      rw [firstLink, ite_eq_left ⟨hj.1, hj.2⟩]; exact min_eq_right (h2 j hj.1 hj.2)
    rw [firstLow, e2, Finset.sum_congr rfl e3, Finset.sum_congr rfl e1, Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul, hN]
    push_cast [Nat.add_sub_cancel]; ring
  refine ⟨e, ?_, ?_⟩
  · -- the walk
    have pe := (show GrowthPair p q (0 + 1) (p (0 + 1)) (q (0 + 1)) from Or.inl ⟨rfl, rfl⟩)
    obtain ⟨T, -, hT⟩ : GrowthPlan G (growthNodes N (firstPair p q)) (fun w' => w' = w) (p 0) (p N) (growthNodes N (firstPair p q)) fun _ => (4 * m + 1) * ω := by
      refine firstLinks_step (U := (Finset.Icc 1 N).biUnion (firstPair p q)) (R.link n0 (Or.inl rfl) pe.left) (fun _ => ?_) fun v hv => ?_
      · refine (firstLinks_zip R hS (fun w' (hw' : w' = w) => hw' ▸ h1) m 1 (by omega) _ _ pe).mono (fun _ h => h.1) subset_rfl fun w' hw' => ?_
        rw [hw'.1, h1 0 n0 _ _ (Or.inl rfl) pe.left]; linarith
      · rw [growth_nodes_Icc] at hv
        refine (growth_cover n0 _ hv).imp (fun hv => ?_) id
        exact (hS 0 n0.le v hv).elim id fun h => h.trans R.first.symm
    obtain ⟨t1, t2, t3⟩ := hT w
    have low := firstLinks_tour_ge ((FirstPart.level L D).main subset_rfl).2.1 ((FirstPart.level L D).main subset_rfl).1.memp h0 hw (t1.tour t2)
    exact ⟨_, t1.tour t2, le_antisymm (e ▸ low) (t3 rfl)⟩
  · rintro _ ⟨P, hP, rfl⟩
    rw [← e]
    exact firstLinks_tour_ge ((FirstPart.level L D).main subset_rfl).2.1 ((FirstPart.level L D).main subset_rfl).1.memp h0 hw hP

end Nest

/-! ## The strategy -/

section Rule

variable {I : Instance}

/-- **The instances of this file**: the graph with its announced intervals consists of nested rows from `s` to `t`. -/
def FirstNested (K : Known) : Prop := FirstChain K.G K.lo K.hi Finset.univ K.s K.t

/-- A block that is a single link, or consists of nested rows from its entry `g` to its exit `e`. -/
def FirstBlock (K : Known) (B : Finset (Fin K.n)) (g e : Fin K.n) : Prop :=
  ((∃ a b, K.G.Adj a b ∧ B = {a, b}) ∨ B.card ≤ 1) ∨ FirstChain K.G K.lo K.hi B g e

theorem firstLinks_plan_block {K : Known} {B : Finset (Fin K.n)} {g e : Fin K.n} (h : FirstChain K.G K.lo K.hi B g e) :
    ∃ W, ModesPlan K.G (fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) B g e growthRatio W := by
  obtain ⟨W, hW⟩ := h.plan fun a b hab => (K.lo_pos _ hab.1).le
  exact ⟨W, hW.online, hW.tour, fun w hw => hW.cost w fun a b hab => hw _ hab.1⟩

theorem firstLinks_global {K : Known} (h : FirstNested K) : ∃ W, ModesGlobal K growthRatio W := by
  obtain ⟨W, hW⟩ := firstLinks_plan_block h
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨W, hW.online, fun w => (hM _).2 (hW.tour w), fun w hw P hP => hW.cost w hw P ((hM P).1 hP)⟩

theorem firstLinks_layout_plan {K : Known} {C : BranchLayout K.n} (hC : BranchTree K C) (h : ∀ j, FirstBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)) :
    ∃ W, ModesGlobal K growthRatio W := by
  have hβ := growthRatio_bounds.1
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  rcases h j with hs | hl
  · exact chords_small (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ.le fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  · exact firstLinks_plan_block hl

/-- **Nested rows with first levels and capped cuts, any number of nodes**: `growthRule` has ratio at most `2 - 1/10000`. -/
theorem firstRule_nested (h : FirstNested I.known) : ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (firstLinks_global h)).trans (min_le_right _ _)

/-- **Trees of blocks**, each a single link or nested rows from its entry to its exit: the same ratio. -/
theorem firstRule_tree {C : BranchLayout I.known.n} (hC : BranchTree I.known C) (h : ∀ j, FirstBlock I.known (C.block j) (C.gate j) (C.exit I.known.s I.known.t j)) :
    ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (firstLinks_layout_plan hC h)).trans (min_le_right _ _)

/-- **The instances of this file, all together**: nested rows, or a tree of blocks that are single links or nested rows. -/
def FirstTree (K : Known) : Prop :=
  FirstNested K ∨ ∃ C : BranchLayout K.n, BranchTree K C ∧ ∀ j, FirstBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)

/-- The trees of blocks of `EstimatesGrowth.growthRule_tree` are among them. -/
theorem firstLinks_tree_of_growth {K : Known} {C : BranchLayout K.n} (hC : BranchTree K C) (h : ∀ j, GrowthBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)) : FirstTree K :=
  Or.inr ⟨C, hC, fun j => (h j).imp id fun ⟨A, W, H, _, h⟩ => ⟨A, W, H, firstLinks_of_growth h⟩⟩

/-- **No family of trees of blocks proves row E2 at `ϑ = 2`**: a bound that some of these instances force on every strategy is at most `2 - 1/10000`. -/
theorem firstLinks_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, FirstTree I.known ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 10000 := by
  obtain ⟨I, h1, h2⟩ := h growthRule fun I => (growthRule_of_plan I).1
  exact h2.trans (h1.elim firstRule_nested fun ⟨_, hC, h⟩ => firstRule_tree hC h)

end Rule

/-! ## The instances exist -/

section Copy

variable {V V' : Type} [DecidableEq V] [DecidableEq V']

omit [DecidableEq V'] in
/-- A copy of a layout inside another graph. -/
theorem FirstLayout.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H ω : ℕ → ℝ} {H' : ℝ}
    (L : FirstLayout G lo hi N S p q H ω H') (hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (hf : ∀ x ∈ growthNodes N S, ∀ y ∈ growthNodes N S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) :
    FirstLayout G' lo' hi' N (fun i => (S i).map f) (fun i => f (p i)) (fun i => f (q i)) H ω H' := by
  have sub : ∀ {i x}, i ≤ N → x ∈ S i → x ∈ growthNodes N S := fun hi hx => growth_sub hi S hx
  have back : ∀ {i} {x : V'}, (x = f (p i) ∨ x = f (q i)) → ∃ x', x = f x' ∧ (x' = p i ∨ x' = q i) := fun hx => by rcases hx with rfl | rfl <;> exact ⟨_, rfl, by simp⟩
  have cut : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G'.Adj (f x) (f y) ∧ lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y) := fun i hi x y hx hy => by
    have mx : x ∈ S i := by rcases hx with rfl | rfl; exacts [(hp i hi.le).1, (hp i hi.le).2]
    have my : y ∈ S (i + 1) := by rcases hy with rfl | rfl; exacts [(hp _ hi).1, (hp _ hi).2]
    obtain ⟨k1, k2⟩ := hf x (sub hi.le mx) y (sub hi my)
    have c := (L.base.cut i hi x y hx hy).1
    exact ⟨k1.2 c, k2 c⟩
  refine ⟨⟨L.base.some, congrArg f L.base.first, congrArg f L.base.last, L.base.pos, ?_, ?_, ?_, L.base.heavy⟩, ?_, ?_⟩
  · intro i hi x y hx hy
    obtain ⟨x, rfl, kx⟩ := back hx
    obtain ⟨y, rfl, ky⟩ := back hy
    obtain ⟨c1, c2, c3⟩ := cut i hi x y kx ky
    simp only [c2, c3]
    exact ⟨c1, (L.base.cut i hi x y kx ky).2⟩
  · exact fun i hi j hj hij => (Finset.disjoint_map f).2 (L.base.apart i hi j hj hij)
  · intro i j hij hj x hx y hy hxy
    obtain ⟨x, mx, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, my, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨c1, c2, c3⟩ := L.base.only i j hij hj x mx y my ((hf x (sub (by omega) mx) y (sub hj my)).1.1 hxy)
    exact ⟨c1, c2.imp (congrArg f) (congrArg f), c3.imp (congrArg f) (congrArg f)⟩
  · intro i hi x y hx hy
    obtain ⟨x, rfl, kx⟩ := back hx
    obtain ⟨y, rfl, ky⟩ := back hy
    rw [(cut i hi x y kx ky).2.2]; exact L.twice i hi x y kx ky
  · intro i hi x y hx hy
    obtain ⟨x, rfl, kx⟩ := back hx
    obtain ⟨y, rfl, ky⟩ := back hy
    rw [(cut i hi x y kx ky).2.2]; exact L.cap i hi x y kx ky

theorem firstLinks_nodes_map (f : V ↪ V') (N : ℕ) (S : ℕ → Finset V) : (growthNodes N S).map f = growthNodes N fun i => (S i).map f := by
  ext v; simp only [growthNodes, Finset.mem_map, Finset.mem_biUnion]
  exact ⟨fun ⟨x, ⟨i, hi, hx⟩, hv⟩ => ⟨i, hi, x, hx, hv⟩, fun ⟨i, hi, x, hx, hv⟩ => ⟨x, ⟨i, hi, hx⟩, hv⟩⟩

/-- A copy of nested rows inside another graph. -/
theorem FirstPart.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {A W H : ℝ}
    {Z : (Sym2 V → ℝ) → ℝ} (h : FirstPart G lo hi S p q A W H Z) : (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → ∃ Z', FirstPart G' lo' hi' (S.map f) (f p) (f q) A W H Z' := by
  induction h with
  | node v => exact fun _ => ⟨_, by rw [Finset.map_singleton]; exact .node (f v)⟩
  | @row N S p q A W H Z ω H' L h ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by
      have := ((h i hi).main (B := S i) subset_rfl).1; exact ⟨this.memp, this.memq⟩
    choose! Z' hZ' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, FirstPart.row (p := fun i => f (p i)) (q := fun i => f (q i)) (L.copy f hp hf) hZ'⟩
  | @level N p q ℓ ω H' L D =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ firstPair p q i ∧ q i ∈ firstPair p q i := fun i _ => by simp [firstPair]
    have e : (fun i => (firstPair p q i).map f) = firstPair (fun i => f (p i)) fun i => f (q i) := by
      funext i; simp [firstPair, Finset.map_insert]
    have L' := L.copy f hp hf
    rw [firstLinks_nodes_map]
    rw [e] at L' ⊢
    refine ⟨_, FirstPart.level (p := fun i => f (p i)) (q := fun i => f (q i)) (ℓ := ℓ) L' ⟨D.two, fun i h0 h1 => ?_⟩⟩
    obtain ⟨d1, d2⟩ := D.link i h0 h1
    obtain ⟨k1, k2⟩ := hf _ (growth_sub h1.le _ (hp i h1.le).1) _ (growth_sub h1.le _ (hp i h1.le).2)
    rw [(k2 d1).1, (k2 d1).2]
    exact ⟨k1.2 d1, d2⟩

end Copy

/-- The box consists of nested rows with number `H`, and all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`. -/
def FirstGood (X : GrowthBox) (H : ℝ) : Prop :=
  (∃ A W Z, @FirstPart X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) A W H Z) ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

section Join

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- The ports by position in a row of boxes. -/
def firstDoor (X : Fin M → GrowthBox) (b : Bool) (i : ℕ) : GrowthSum X :=
  if i = 0 then Sum.inl false else if h : i - 1 < M then Sum.inr ⟨⟨i - 1, h⟩, (X _).port b⟩ else Sum.inl true

theorem firstLinks_door_zero (b : Bool) : firstDoor X b 0 = Sum.inl false := rfl

theorem firstLinks_door_box (b : Bool) (j : Fin M) : firstDoor X b (j + 1) = Sum.inr ⟨j, (X j).port b⟩ := by simp [firstDoor]

theorem firstLinks_door_last (b : Bool) : firstDoor X b (M + 1) = Sum.inl true := by simp [firstDoor]

theorem firstLinks_position {i : ℕ} (hi : i ≤ M + 1) : i = 0 ∨ i = M + 1 ∨ ∃ j : Fin M, i = j + 1 := by
  rcases Nat.eq_zero_or_pos i with h | h
  · exact Or.inl h
  · by_cases hm : i = M + 1
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ⟨⟨i - 1, by omega⟩, by simp; omega⟩)

theorem firstLinks_door_pos (b : Bool) {i : ℕ} (hi : i ≤ M + 1) : growthPos (firstDoor X b i) = i ∧ growthDoor (firstDoor X b i) := by
  rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
  · exact ⟨rfl, trivial⟩
  · rw [firstLinks_door_last]; exact ⟨rfl, trivial⟩
  · rw [firstLinks_door_box]; exact ⟨rfl, b, rfl⟩

theorem firstLinks_door_eq {u : GrowthSum X} (hu : growthDoor u) : u = firstDoor X false (growthPos u) ∨ u = firstDoor X true (growthPos u) := by
  rcases u with (_ | _) | ⟨j, x⟩
  · exact Or.inl rfl
  · exact Or.inl (firstLinks_door_last _).symm
  · obtain ⟨b, rfl⟩ : ∃ b, x = (X j).port b := hu
    cases b
    exacts [Or.inl (firstLinks_door_box _ j).symm, Or.inr (firstLinks_door_box _ j).symm]

/-- **A row of boxes has the layout of a row**, with cap `38/25 ω`. -/
theorem firstLinks_box_layout {H : ℕ → ℝ} {ω : ℝ} (h0 : 0 < ω) (hH : ∀ i ≤ M + 1, H i ≤ ω) {S : ℕ → Finset (GrowthSum X)} (hS : ∀ i ≤ M + 1, ∀ u, u ∈ S i ↔ growthPos u = i)
    {g : SimpleGraph (GrowthSum X)} {l u' : Sym2 (GrowthSum X) → ℝ} (adj : ∀ u v, g.Adj u v ↔ growthAdj X u v)
    (elo : ∀ u v, l s(u, v) = growthGlue (fun j => (X j).lo) ω u v) (ehi : ∀ u v, u' s(u, v) = growthGlue (fun j => (X j).hi) (2 * ω) u v) :
    FirstLayout g l u' (M + 1) S (firstDoor X false) (firstDoor X true) H (fun _ => ω) (38 / 25 * ω) := by
  have link : ∀ i < M + 1, ∀ x y, (x = firstDoor X false i ∨ x = firstDoor X true i) → (y = firstDoor X false (i + 1) ∨ y = firstDoor X true (i + 1)) →
      g.Adj x y ∧ l s(x, y) = ω ∧ u' s(x, y) = 2 * ω := fun i hi x y hx hy => by
    have px : growthPos x = i ∧ growthDoor x := by rcases hx with rfl | rfl <;> exact firstLinks_door_pos _ hi.le
    have py : growthPos y = i + 1 ∧ growthDoor y := by rcases hy with rfl | rfl <;> exact firstLinks_door_pos _ hi
    have ne : growthPos x ≠ growthPos y := by omega
    exact ⟨(adj _ _).2 (Or.inr ⟨px.2, py.2, Or.inl (by omega)⟩), (elo _ _).trans (growthGlue_out _ _ ne), (ehi _ _).trans (growthGlue_out _ _ ne)⟩
  refine ⟨⟨Nat.succ_pos _, rfl, by rw [firstLinks_door_last, firstLinks_door_last], fun _ _ => h0, fun i hi x y hx hy => ?_, fun i hi j hj hij => ?_, fun i j hij hj x hx y hy hxy => ?_,
    fun i hi => ⟨hH i hi.le, hH (i + 1) hi⟩⟩, fun i hi x y hx hy => (link i hi x y hx hy).2.2.le, fun _ _ _ _ _ _ => Or.inr le_rfl⟩
  · obtain ⟨c1, c2, c3⟩ := link i hi x y hx hy
    exact ⟨c1, c2, (min_le_left _ _).trans c3.le, min_le_right _ _⟩
  · refine Finset.disjoint_left.2 fun u h1 h2 => hij ?_
    exact ((hS _ hi _).1 h1).symm.trans ((hS _ hj _).1 h2)
  · have hx := (hS _ (by omega) _).1 hx
    have hy := (hS _ hj _).1 hy
    rcases (adj _ _).1 hxy with ⟨j', x', y', rfl, rfl, -⟩ | ⟨k1, k2, k3⟩
    · have : growthPos (X := X) (Sum.inr ⟨j', x'⟩) = growthPos (X := X) (Sum.inr ⟨j', y'⟩) := rfl
      omega
    · have k1 := firstLinks_door_eq k1
      have k2 := firstLinks_door_eq k2
      rw [hx] at k1; rw [hy] at k2
      exact ⟨by omega, k1, k2⟩

theorem firstLinks_box_nodes [Fintype (GrowthSum X)] [DecidableEq (GrowthSum X)] {S : ℕ → Finset (GrowthSum X)} (hS : ∀ i ≤ M + 1, ∀ u, u ∈ S i ↔ growthPos u = i) :
    growthNodes (M + 1) S = Finset.univ := by
  ext u
  have hu : growthPos u ≤ M + 1 := by rcases u with (_ | _) | ⟨j, x⟩ <;> simp only [growthPos] <;> omega
  simp only [growthNodes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
  exact ⟨growthPos u, by omega, (hS _ hu u).2 rfl⟩

theorem firstLinks_row_lo (ω : ℝ) (u v : GrowthSum X) : (growthRow X ω).lo s(u, v) = growthGlue (fun j => (X j).lo) ω u v := rfl

theorem firstLinks_row_hi (ω : ℝ) (u v : GrowthSum X) : (growthRow X ω).hi s(u, v) = growthGlue (fun j => (X j).hi) (2 * ω) u v := rfl

/-- The intervals of a row of boxes. -/
theorem firstLinks_row_range {ω : ℝ} (h0 : 0 < ω) (h : ∀ j a b, (X j).G.Adj a b → 0 < (X j).lo s(a, b) ∧ (X j).lo s(a, b) ≤ (X j).hi s(a, b) ∧ (X j).hi s(a, b) ≤ 2 * (X j).lo s(a, b))
    (u v : GrowthSum X) (huv : (growthRow X ω).G.Adj u v) : 0 < (growthRow X ω).lo s(u, v) ∧ (growthRow X ω).lo s(u, v) ≤ (growthRow X ω).hi s(u, v) ∧
      (growthRow X ω).hi s(u, v) ≤ 2 * (growthRow X ω).lo s(u, v) := by
  show 0 < growthGlue (fun j => (X j).lo) ω u v ∧ growthGlue (fun j => (X j).lo) ω u v ≤ growthGlue (fun j => (X j).hi) (2 * ω) u v ∧
    growthGlue (fun j => (X j).hi) (2 * ω) u v ≤ 2 * growthGlue (fun j => (X j).lo) ω u v
  rcases (show growthAdj X u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
  · rw [growthGlue_in, growthGlue_in]; exact h j x y hxy
  · have ne : growthPos u ≠ growthPos v := by omega
    rw [growthGlue_out _ _ ne, growthGlue_out _ _ ne]
    exact ⟨h0, by linarith, le_rfl⟩

/-- **A row of good boxes is good**, if its links start at the numbers `H j` of the boxes or above.  The number of the row is `38/25` of its lower end, not the upper end `2 ω`. -/
theorem firstLinks_row_good {H : Fin M → ℝ} (h : ∀ j, FirstGood (X j) (H j)) {ω : ℝ} (h0 : 0 < ω) (hH : ∀ j, H j ≤ ω) : FirstGood (growthRow X ω) (38 / 25 * ω) := by
  refine ⟨?_, firstLinks_row_range h0 fun j => (h j).2.1, fun h => by cases h⟩
  let fR : Fintype (GrowthSum X) := (growthRow X ω).fin
  let dR : DecidableEq (GrowthSum X) := (growthRow X ω).dec
  let g : SimpleGraph (GrowthSum X) := (growthRow X ω).G
  let l : Sym2 (GrowthSum X) → ℝ := (growthRow X ω).lo
  let u' : Sym2 (GrowthSum X) → ℝ := (growthRow X ω).hi
  let S : ℕ → Finset (GrowthSum X) := fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i
  have hS : ∀ i u, u ∈ S i ↔ growthPos u = i := fun i u => by simp [S]
  have parts : ∀ i, ∃ a w h z, i ≤ M + 1 → FirstPart g l u' (S i) (firstDoor X false i) (firstDoor X true i) a w h z ∧ h ≤ ω := fun i => by
    by_cases hi : i ≤ M + 1
    · rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩⟩
        have e : S 0 = {Sum.inl false} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
        rw [e]; exact .node _
      · refine ⟨0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩⟩
        have e : S (M + 1) = {Sum.inl true} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
        rw [e, firstLinks_door_last, firstLinks_door_last]; exact .node _
      · obtain ⟨⟨a, w, z, hP⟩, -, -⟩ := h j
        let fj := (X j).fin
        let dj := (X j).dec
        let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
        obtain ⟨z', hz'⟩ := hP.copy f (G' := g) (lo' := l) (hi' := u') fun x _ y _ => by
          refine ⟨⟨fun hh => ?_, fun hh => Or.inl ⟨j, x, y, rfl, rfl, hh⟩⟩, fun _ => ⟨(firstLinks_row_lo ω _ _).trans (growthGlue_in _ _ j x y), (firstLinks_row_hi ω _ _).trans (growthGlue_in _ _ j x y)⟩⟩
          rcases (show growthAdj X _ _ from hh) with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
          · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
            have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
            cases e1; cases e2; exact e3
          · have : growthPos (f x) = growthPos (f y) := rfl
            omega
        refine ⟨a, w, H j, z', fun _ => ⟨?_, hH j⟩⟩
        have e : S (j + 1) = Finset.univ.map f := by
          ext u
          simp only [hS, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · rcases u with (_ | _) | ⟨j', x⟩ <;> intro hu
            · exact absurd hu (by simp [growthPos])
            · exact absurd hu (by have := j.isLt; simp only [growthPos]; omega)
            · obtain rfl : j' = j := Fin.ext (by simpa [growthPos] using hu)
              exact ⟨x, rfl⟩
          · rintro ⟨x, rfl⟩; rfl
        rw [e, firstLinks_door_box, firstLinks_door_box]; exact hz'
    · exact ⟨0, 0, 0, fun _ => 0, fun h => absurd h hi⟩
  choose a w h' z hP using parts
  have := FirstPart.row (firstLinks_box_layout h0 (fun i hi => (hP i hi).2) (fun i _ => hS i) (g := g) (l := l) (u' := u')
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl) fun i hi => (hP i hi).1
  rw [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this
  exact ⟨_, _, _, this⟩

/-- **One link** between two ports, announced in `[ℓ, u]`. -/
def firstBox (ℓ u : ℝ) : GrowthBox where
  V := Bool
  fin := inferInstance
  dec := inferInstance
  G := ⊤
  lo _ := ℓ
  hi _ := u
  port := id

theorem firstLinks_box_range {ℓ u : ℝ} (h0 : 0 < ℓ) (h1 : ℓ ≤ u) (h2 : u ≤ 2 * ℓ) (a b : Bool) (_ : (firstBox ℓ u).G.Adj a b) :
    0 < (firstBox ℓ u).lo s(a, b) ∧ (firstBox ℓ u).lo s(a, b) ≤ (firstBox ℓ u).hi s(a, b) ∧ (firstBox ℓ u).hi s(a, b) ≤ 2 * (firstBox ℓ u).lo s(a, b) := ⟨h0, h1, h2⟩

theorem firstLinks_box_good {ℓ u : ℝ} (h0 : 0 < ℓ) (h1 : ℓ ≤ u) (h2 : u ≤ 2 * ℓ) : FirstGood (firstBox ℓ u) (38 / 25 * ℓ) := by
  refine ⟨?_, firstLinks_box_range h0 h1 h2, Bool.false_ne_true⟩
  let c : ℕ → Bool := fun i => decide (i = 1)
  have cut : ∀ i < 1, ∀ x y, (x = c i ∨ x = c i) → (y = c (i + 1) ∨ y = c (i + 1)) → (⊤ : SimpleGraph Bool).Adj x y := fun i hi x y hx hy => by
    obtain rfl : i = 0 := by omega
    obtain rfl : x = false := by simpa [c] using hx
    obtain rfl : y = true := by simpa [c] using hy
    simp
  have L : FirstLayout (⊤ : SimpleGraph Bool) (fun _ => ℓ) (fun _ => u) 1 (fun i => {c i}) c c (fun _ => 0) (fun _ => ℓ) (38 / 25 * ℓ) := by
    refine ⟨⟨Nat.one_pos, rfl, rfl, fun _ _ => h0, fun i hi x y hx hy => ⟨cut i hi x y hx hy, rfl, (min_le_left _ _).trans h2, min_le_right _ _⟩, fun i hi j hj hij => ?_, fun i j hij hj x hx y hy _ => ?_,
      fun _ _ => ⟨h0.le, h0.le⟩⟩, fun _ _ _ _ _ _ => h2, fun _ _ _ _ _ _ => Or.inr le_rfl⟩
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      · simp [c]
      · simp [c]
    · exact ⟨by omega, Or.inl (Finset.mem_singleton.1 hx), Or.inl (Finset.mem_singleton.1 hy)⟩
  have h := FirstPart.row (Z := fun _ _ => 0) (A := fun _ => 0) (W := fun _ => 0) L fun i _ => .node (c i)
  have e : growthNodes 1 (fun i => ({c i} : Finset Bool)) = Finset.univ := by decide
  rw [e] at h
  exact ⟨_, _, _, h⟩

/-- **A level of single links is good**, if its cuts start between `ℓ j` and `38/25 ℓ j`: below the upper ends of the links, `2 ℓ j`. -/
theorem firstLinks_level_good {M : ℕ} (hM : 0 < M) {ℓ u : Fin M → ℝ} (h0 : ∀ j, 0 < ℓ j ∧ ℓ j ≤ u j ∧ u j ≤ 2 * ℓ j) {ω : ℝ} (hω : ∀ j, ℓ j ≤ ω ∧ ω ≤ 38 / 25 * ℓ j) :
    FirstGood (growthRow (fun j => firstBox (ℓ j) (u j)) ω) (38 / 25 * ω) := by
  have o0 : 0 < ω := (h0 ⟨0, hM⟩).1.trans_le (hω ⟨0, hM⟩).1
  refine ⟨?_, firstLinks_row_range o0 fun j a b _ => h0 j, fun h => by cases h⟩
  let X : Fin M → GrowthBox := fun j => firstBox (ℓ j) (u j)
  let fR : Fintype (GrowthSum X) := (growthRow X ω).fin
  let dR : DecidableEq (GrowthSum X) := (growthRow X ω).dec
  have hS : ∀ i ≤ M + 1, ∀ v : GrowthSum X, v ∈ firstPair (firstDoor X false) (firstDoor X true) i ↔ growthPos v = i := fun i hi v => by
    simp only [firstPair, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> exact (firstLinks_door_pos _ hi).1
    · rintro rfl
      refine firstLinks_door_eq ?_
      rcases v with v | ⟨j, x⟩
      · trivial
      · exact ⟨x, rfl⟩
  have L := firstLinks_box_layout o0 (H := firstTop (M + 1) ω) (fun i _ => by unfold firstTop; split_ifs <;> linarith) hS (g := (growthRow X ω).G) (l := (growthRow X ω).lo) (u' := (growthRow X ω).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl
  have D : FirstLinks (growthRow X ω).G (growthRow X ω).lo (growthRow X ω).hi (M + 1) (firstDoor X false) (firstDoor X true) (fun i => if h : i - 1 < M then ℓ ⟨i - 1, h⟩ else 0) ω := by
    refine ⟨by omega, fun i hi hi' => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    rw [firstLinks_door_box, firstLinks_door_box]
    have e : (if h : (j : ℕ) + 1 - 1 < M then ℓ ⟨(j : ℕ) + 1 - 1, h⟩ else 0) = ℓ j := by simp
    rw [e]
    exact ⟨Or.inl ⟨j, false, true, rfl, rfl, by simp [X, firstBox]⟩, (firstLinks_row_lo ω _ _).trans (growthGlue_in _ _ j _ _), ((firstLinks_row_hi ω _ _).trans (growthGlue_in _ _ j _ _)).le.trans (h0 j).2.2, hω j⟩
  have := FirstPart.level L D
  rw [firstLinks_box_nodes hS, firstLinks_door_zero, firstLinks_door_last] at this
  exact ⟨_, _, _, this⟩

end Join

/-- **The chain of levels of depth `n`** with `k` components in every level, as `EstimatesLower` announces it at `ϑ = 2`: the links of depth `0` in `[1, 2]`, the links of level `m + 1` in
`[ω k ^ m, 2 ω k ^ m]`, where `ω ≥ 1` is the lower end of the first cuts. -/
noncomputable def firstLevels (k : ℕ) (ω : ℝ) : ℕ → GrowthBox
  | 0 => firstBox 1 2
  | n + 1 => growthRow (fun _ : Fin k => firstLevels k ω n) (ω * (k : ℝ) ^ n)

/-- The number `H` of a chain of levels. -/
noncomputable def firstNumber (k : ℕ) (ω : ℝ) : ℕ → ℝ
  | 0 => 38 / 25 * 1
  | n + 1 => 38 / 25 * (ω * (k : ℝ) ^ n)

/-- **Chains of levels of every depth are nested rows**, also with first cuts from `1` on beside links of depth `0` announced as `[1, 2]`. -/
theorem firstLinks_levels_good {k : ℕ} (hk : 2 ≤ k) {ω : ℝ} (hω : 1 ≤ ω) : ∀ n, FirstGood (firstLevels k ω n) (firstNumber k ω n)
  | 0 => firstLinks_box_good one_pos one_le_two (by norm_num)
  | 1 => by
    by_cases h : ω ≤ 38 / 25 * 1
    · have := firstLinks_level_good (M := k) (by omega) (ℓ := fun _ => 1) (u := fun _ => 2) (fun _ => ⟨one_pos, one_le_two, by norm_num⟩) (ω := ω * (k : ℝ) ^ 0) fun _ => by simpa using ⟨hω, by simpa using h⟩
      exact this
    · exact firstLinks_row_good (fun _ => firstLinks_levels_good hk hω 0) (by simp; linarith) fun _ => by simp only [firstNumber, pow_zero, mul_one] at h ⊢; linarith
  | n + 2 => by
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 : 0 < ω * (k : ℝ) ^ n := mul_pos (by linarith) (pow_pos (by linarith) n)
    have e : ω * (k : ℝ) ^ (n + 1) = ω * (k : ℝ) ^ n * k := by rw [pow_succ]; ring
    refine firstLinks_row_good (fun _ => firstLinks_levels_good hk hω (n + 1)) (by rw [e]; positivity) fun _ => ?_
    simp only [firstNumber]
    rw [e]; nlinarith

/-- **An instance of the model that is a given box**: the same graph and intervals, up to the names of the nodes, with `s` and `t` at the ports. -/
def FirstCopy (X : GrowthBox) (K : Known) : Prop :=
  ∃ e : X.V ≃ Fin K.n, (∀ a b, K.G.Adj (e a) (e b) ↔ X.G.Adj a b) ∧ (∀ a b, K.lo s(e a, e b) = X.lo s(a, b) ∧ K.hi s(e a, e b) = X.hi s(a, b)) ∧ K.s = e (X.port false) ∧ K.t = e (X.port true)

theorem FirstGood.chain {X : GrowthBox} {H : ℝ} (h : FirstGood X H) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b)
    (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) : FirstChain G lo hi Finset.univ (e (X.port false)) (e (X.port true)) := by
  obtain ⟨⟨A, W, Z, hP⟩, -, -⟩ := h
  let fX := X.fin
  let dX := X.dec
  obtain ⟨Z', hZ'⟩ := hP.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  exact ⟨A, W, H, Z', by simpa using hZ'⟩

/-- A copy of a good box is an instance of this file. -/
theorem FirstGood.nested {X : GrowthBox} {H : ℝ} (h : FirstGood X H) {K : Known} (hK : FirstCopy X K) : FirstNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold FirstNested
  rw [h3, h4]
  exact h.chain e h1 h2

/-- **Every good box is an instance of the model**, with `ϑ ≤ 2`, and `ϑ = 2` if some interval is `[ℓ, 2 ℓ]`. -/
theorem FirstGood.known {X : GrowthBox} {H : ℝ} (h : FirstGood X H) : ∃ K : Known, FirstCopy X K ∧ K.vartheta ≤ 2 ∧ ((∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) → K.vartheta = 2) := by
  obtain ⟨-, hX, hne⟩ := id h
  let fX := X.fin
  let e : X.V ≃ Fin (Fintype.card X.V) := Fintype.equivFin X.V
  let G' : SimpleGraph (Fin (Fintype.card X.V)) := X.G.comap e.symm
  let lo' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.lo (E.map e.symm)
  let hi' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.hi (E.map e.symm)
  have hG : ∀ a b, G'.Adj (e a) (e b) ↔ X.G.Adj a b := fun a b => by simp [G']
  have hl : ∀ a b, lo' s(e a, e b) = X.lo s(a, b) ∧ hi' s(e a, e b) = X.hi s(a, b) := fun a b => by simp [lo', hi']
  have hE : ∀ E ∈ G'.edgeSet, 0 < lo' E ∧ lo' E ≤ hi' E ∧ hi' E ≤ 2 * lo' E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b => exact hX (e.symm a) (e.symm b) hE
  obtain ⟨T, hT⟩ := (h.chain e hG hl).plan fun a b hab => (hE s(a, b) hab.1).1.le
  have hT := hT.tour fun _ => 0
  have hconn : G'.Connected := by
    have hr : ∀ v, G'.Reachable (e (X.port false)) v := fun v => by
      match hl' : T fun _ => 0, hT with
      | [], hT => simpa using hT.head
      | x :: l, hT =>
        obtain rfl : x = e (X.port false) := by simpa using hT.head
        exact EstimatesLower.reachable_of_chain l _ (hT.chain.imp fun _ _ h => h.1) v ((hT.mem v).2 (Finset.mem_univ v))
    have : Nonempty (Fin (Fintype.card X.V)) := ⟨e (X.port false)⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  let K : Known :=
    { n := Fintype.card X.V
      G := G'
      connected := hconn
      lo := lo'
      hi := hi'
      lo_pos := fun E h => (hE E h).1
      lo_le_hi := fun E h => (hE E h).2.1
      s := e (X.port false)
      t := e (X.port true)
      s_ne_t := fun h => hne (e.injective h) }
  have k2 : K.vartheta ≤ 2 := by
    have : Nontrivial (Fin K.n) := ⟨⟨K.s, K.t, K.s_ne_t⟩⟩
    obtain ⟨b, hb⟩ := K.connected.preconnected.exists_adj_of_nontrivial K.s
    have : Nonempty K.G.edgeSet := ⟨⟨s(K.s, b), hb⟩⟩
    exact ciSup_le fun E => (div_le_iff₀ (hE E.1 E.2).1).2 (hE E.1 E.2).2.2
  refine ⟨K, ⟨e, hG, hl, rfl, rfl⟩, k2, fun ⟨a, b, h1, h2⟩ => le_antisymm k2 ?_⟩
  have h3 : s(e a, e b) ∈ K.G.edgeSet := (hG a b).2 h1
  have h4 := hi_le_vartheta_mul K h3
  have h5 := (hE _ h3).1
  rw [show K.hi s(e a, e b) = 2 * K.lo s(e a, e b) from ((hl a b).2.trans h2).trans (congrArg _ (hl a b).1.symm)] at h4
  exact le_of_mul_le_mul_right h4 h5

/-- A chain of levels has an interval `[1, 2]`. -/
theorem firstLinks_levels_link {k : ℕ} (hk : 0 < k) (ω : ℝ) : ∀ n, ∃ a b, (firstLevels k ω n).G.Adj a b ∧ (firstLevels k ω n).hi s(a, b) = 2 * (firstLevels k ω n).lo s(a, b)
  | 0 => ⟨false, true, by simp [firstLevels, firstBox], by simp [firstLevels, firstBox]⟩
  | n + 1 => by
    obtain ⟨a, b, h1, h2⟩ := firstLinks_levels_link hk ω n
    refine ⟨Sum.inr ⟨⟨0, hk⟩, a⟩, Sum.inr ⟨⟨0, hk⟩, b⟩, Or.inl ⟨_, a, b, rfl, rfl, h1⟩, ?_⟩
    show growthGlue (X := fun _ : Fin k => firstLevels k ω n) (fun _ => (firstLevels k ω n).hi) (2 * (ω * (k : ℝ) ^ n)) (Sum.inr ⟨⟨0, hk⟩, a⟩) (Sum.inr ⟨⟨0, hk⟩, b⟩) =
      2 * growthGlue (X := fun _ : Fin k => firstLevels k ω n) (fun _ => (firstLevels k ω n).lo) (ω * (k : ℝ) ^ n) (Sum.inr ⟨⟨0, hk⟩, a⟩) (Sum.inr ⟨⟨0, hk⟩, b⟩)
    rw [growthGlue_in, growthGlue_in]; exact h2

theorem firstLinks_levels_card {k : ℕ} (hk : 0 < k) (ω : ℝ) : ∀ n, n + 2 ≤ Nat.card (firstLevels k ω n).V
  | 0 => by simp [firstLevels, firstBox]
  | n + 1 => by
    have ih := firstLinks_levels_card hk ω n
    let fX := (firstLevels k ω n).fin
    let f : Bool ⊕ (firstLevels k ω n).V → GrowthSum fun _ : Fin k => firstLevels k ω n := Sum.map id fun x => ⟨⟨0, hk⟩, x⟩
    have hf : Function.Injective f := Function.injective_id.sumMap fun a b h => by simpa using h
    have : Finite (firstLevels k ω n).V := Finite.of_fintype _
    have h := Nat.card_le_card_of_injective f hf
    rw [Nat.card_sum] at h
    have h2 : Nat.card Bool = 2 := by simp
    have h3 : Nat.card (GrowthSum fun _ : Fin k => firstLevels k ω n) = Nat.card (firstLevels k ω (n + 1)).V := rfl
    omega

/-- **Chains of levels at `ϑ = 2`, every depth `n`, every `k ≥ 2`, first cuts from `1` on, links of depth `0` in `[1, 2]`**: the instance exists, it has at least `n + 2` nodes and `ϑ = 2`, and for **all** true
weights the ratio of `growthRule` is at most `2 - 1/10000`. -/
theorem firstLinks_chains {k : ℕ} (hk : 2 ≤ k) {ω : ℝ} (hω : 1 ≤ ω) (n : ℕ) : (∃ K : Known, FirstCopy (firstLevels k ω n) K ∧ K.vartheta = 2 ∧ n + 2 ≤ K.n) ∧
    ∀ I : Instance, FirstCopy (firstLevels k ω n) I.known → ratio growthRule I ≤ 2 - 1 / 10000 := by
  refine ⟨?_, fun I hI => firstRule_nested ((firstLinks_levels_good hk hω n).nested hI)⟩
  obtain ⟨K, h1, -, h2⟩ := (firstLinks_levels_good hk hω n).known
  refine ⟨K, h1, h2 (firstLinks_levels_link (by omega) ω n), ?_⟩
  obtain ⟨e, -⟩ := h1
  have := firstLinks_levels_card (by omega : 0 < k) ω n
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **Item (2), an example that is not in `EstimatesGrowth`**: nested rows of every depth in which each cut starts at `19/25` of the upper ends of the cuts beside it.  Level `m + 1` has the interval
`[(38/25) ^ (m+1), 2 (38/25) ^ (m+1)]`, for any number `k` of components. -/
noncomputable def firstSteep (k : ℕ) : ℕ → GrowthBox
  | 0 => firstBox 1 2
  | n + 1 => growthRow (fun _ : Fin k => firstSteep k n) ((38 / 25 : ℝ) ^ (n + 1))

theorem firstLinks_steep_good (k : ℕ) : ∀ n, FirstGood (firstSteep k n) ((38 / 25 : ℝ) ^ (n + 1))
  | 0 => by simpa [firstSteep] using firstLinks_box_good one_pos one_le_two (by norm_num : (2 : ℝ) ≤ 2 * 1)
  | n + 1 => by
    have := firstLinks_row_good (fun _ : Fin k => firstLinks_steep_good k n) (pow_pos (by norm_num) (n + 1)) fun _ => le_rfl
    rw [pow_succ']; exact this

/-- For all true weights on these rows the ratio is at most `2 - 1/10000`, and the instances exist. -/
theorem firstLinks_steep (k n : ℕ) : (∃ K : Known, FirstCopy (firstSteep k n) K ∧ K.vartheta ≤ 2) ∧ ∀ I : Instance, FirstCopy (firstSteep k n) I.known → ratio growthRule I ≤ 2 - 1 / 10000 := by
  obtain ⟨K, h1, h2, -⟩ := (firstLinks_steep_good k n).known
  exact ⟨⟨K, h1, h2⟩, fun I hI => firstRule_nested ((firstLinks_steep_good k n).nested hI)⟩

/-- The links of every level of a chain are those of `EstimatesLower.SAdj`. -/
theorem firstLinks_levels_sadj {k : ℕ} (ω : ℝ) (n : ℕ) (u v : Bool ⊕ (Σ _ : Fin k, (firstLevels k ω n).V)) : (firstLevels k ω (n + 1)).G.Adj u v ↔
    EstimatesLower.SAdj (firstLevels k ω n).G.Adj (firstLevels k ω n).port (u.map id fun x => (x.1, x.2)) (v.map id fun x => (x.1, x.2)) :=
  growthRow_sadj (firstLevels k ω n) (ω * (k : ℝ) ^ n) u v

end MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks
