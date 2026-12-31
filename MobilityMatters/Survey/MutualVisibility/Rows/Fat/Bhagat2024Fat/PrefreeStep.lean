module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PrefreeSel

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): one step of a selected robot (PrefreeStep, #3721)

Two selectors on one line stand on opposite sides of the centre line and have different target sides
(`pair`, `pair_ka`); the clauses `KA`, `KB` are kept by one step.
The second pivot *Look* is our addition to [Bhagat2024Fat] §3.4 (p. 90 claims the property, that no
robot moves when an expansion starts, without a mechanism).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; two selectors) | `pair`, `pair_ka`, `pair_kb` | PROVED |
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; preservation) | `ka_step`, `kb_step` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeStep

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeSel

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {t₀ t : ℕ}

/-- Under the step context `H`, only the two pivots `x` and `y` can show a `pivFam` colour at any time `s ≤ t + 1`: for every such `s` and every robot `l` with `colAt r s l ∈ pivFam`, `l = x ∨ l = y`. -/
theorem cx_E (H : Cx inst r d x y t₀ t) : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = x ∨ l = y := by
  intro s hs l hl
  by_contra hn
  exact H.ent s hs l (by simpa using hn) (Finset.mem_union_right _ hl)

/-- A robot that has shown only `cOff`/`cMid` since `t₀`, up to `s ≥ t₀`, is in `Om` at `s` itself: `colAt r s u = cOff ∨ colAt r s u = cMid`. -/
theorem never_om {s : ℕ} (hs : t₀ ≤ s) {u : Fin k} (h : Never r t₀ s u) : Om r s u := h s hs le_rfl

/-- `Never` extends by one step: if `u` has shown only `cOff`/`cMid` since `t₀` up to `t` and is in `Om` at `t + 1`, then it has shown only `cOff`/`cMid` since `t₀` up to `t + 1`. -/
theorem never_succ {u : Fin k} (h : Never r t₀ t u) (h1 : Om r (t + 1) u) : Never r t₀ (t + 1) u := by
  intro s h2 h3
  rcases Nat.lt_or_ge s (t + 1) with g | g
  · exact h s h2 (by omega)
  · obtain rfl : s = t + 1 := by omega
    exact h1

/-- Forward use of `Never` at `t + 1`: under `H`, `Never r t₀ (t + 1) u` restricts to `Never r t₀ t u`, and `u` has not moved in the step, so `r.posAt (t + 1) u = r.posAt t u` (both positions equal the `t₀` position by `OffStill`). -/
theorem never_fw (H : Cx inst r d x y t₀ t) {u : Fin k} (h : Never r t₀ (t + 1) u) :
    Never r t₀ t u ∧ r.posAt (t + 1) u = r.posAt t u := by
  have h0 := never_of h
  have hS : OffStill r t₀ t := (H.W t H.ht (by omega)).2.2.2.2.2.2.2.2.1
  have hS1 : OffStill r t₀ (t + 1) := H.OS
  exact ⟨h0, (hS1 u h).trans (hS u h0).symm⟩

/-- A robot in `Om` at `t` (colour `cOff` or `cMid`) does not move in the step under `H`: `r.posAt (t + 1) l = r.posAt t l`. -/
theorem om_still (H : Cx inst r d x y t₀ t) {l : Fin k} (h : Om r t l) :
    r.posAt (t + 1) l = r.posAt t l := by
  rcases rob_step inst r d H.adm t l with h' | h' | ⟨-, c, z, -, -, h', -⟩ | ⟨-, z, hz, hs, -⟩
  · exact h'.1
  · exact h'.2.2.1
  · exact h'
  · rw [offmid_pending inst r d H.adm t l z h hz, segment_same] at hs
    exact Set.mem_singleton_iff.1 hs

/-- The pivot frame is unchanged in the step: if neither pivot shows an `expFam` colour at `t` (`PF r x y t`), then under `H` every pivot `p ∈ {x, y}` stays put, and hence the centre `cxAt r x y` and radius `radAt r x y` at `t + 1` equal those at `t`. -/
theorem frame (H : Cx inst r d x y t₀ t) (hX : PF r x y t) :
    (∀ p, (p = x ∨ p = y) → r.posAt (t + 1) p = r.posAt t p) ∧
      cxAt r x y (t + 1) = cxAt r x y t ∧ radAt r x y (t + 1) = radAt r x y t := by
  obtain ⟨-, ⟨hpx, hpy, -⟩, -⟩ := (H.A t H.ht (by omega)).2
  have hstat : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c ∈ statFam := by decide
  have hmx := nd_still inst r d H.adm t x (hstat _ hpx hX.1)
  have hmy := nd_still inst r d H.adm t y (hstat _ hpy hX.2)
  refine ⟨?_, by unfold cxAt; rw [hmx, hmy], by unfold radAt; rw [hmx, hmy]⟩
  rintro p (rfl | rfl) <;> assumption

/-- `Low` moves forward one step. If neither pivot is expanding at `t` (`PF r x y t`), `Low r x y t₀ t e` holds for the side `e` (every `cVertex` robot strictly on the `e` side of `cxAt r x y t` is at height at most `lpY r x t₀ + radAt r x y t - 4`), and no `cMv4` robot at `t` is strictly on the `e` side of the centre (`hn`), then `Low r x y t₀ (t + 1) e` holds, with `cxAt` and `radAt` unchanged by `frame`. -/
theorem low_fw (H : Cx inst r d x y t₀ t) (hX : PF r x y t) {e : ℝ} (hL : Low r x y t₀ t e)
    (hn : ∀ l, colAt r t l = cMv4 → ¬ 0 < e * (r.posAt t l 0 - cxAt r x y t)) :
    Low r x y t₀ (t + 1) e := by
  obtain ⟨-, hcx, hrad⟩ := frame H hX
  intro v hv hvs
  rw [hcx] at hvs; rw [hrad]
  have hEE := (H.W t H.ht (by omega)).1
  rcases rob_step inst r d H.adm t v with ⟨h1, h2, -⟩ | ⟨-, -, h1, h2, -⟩ | ⟨-, c, z, hh, h2, h1, -⟩ |
      ⟨-, z, hz, hs, h2, -⟩
  · rw [h1] at hvs ⊢; exact hL v (h2 ▸ hv) hvs
  · rw [h1] at hvs ⊢; exact hL v (h2 ▸ hv) hvs
  · rw [h1] at hvs ⊢
    obtain ⟨σ, -, O, hc, -⟩ := held_iff_looked hh
    have hc' : (bRule (flipX σ (r.posAt t v)) (colAt r t v) (flipO σ O)).1 = cVertex := by
      rw [← hv, h2]; exact hc.symm
    rcases vt_src _ _ _ hc' with h | h | h
    · exact hL v h hvs
    · exact absurd (hEE v h) (fun g => g.elim hX.1 hX.2)
    · exact absurd hvs (hn v h)
  · have hc := h2 ▸ hv
    have := nd_still inst r d H.adm t v (by rw [hc]; decide)
    rw [this] at hvs ⊢; exact hL v hc hvs

/-- `Low` moves backward one step. If neither pivot is expanding at `t` or at `t + 1` (`PF r x y t` and `PF r x y (t + 1)`), then `Low r x y t₀ (t + 1) e` implies `Low r x y t₀ t e`, using `frame` to identify `cxAt` and `radAt` at the two times. -/
theorem low_bw (H : Cx inst r d x y t₀ t) (hX : PF r x y t) (hX' : PF r x y (t + 1)) {e : ℝ}
    (hL : Low r x y t₀ (t + 1) e) : Low r x y t₀ t e := by
  obtain ⟨-, hcx, hrad⟩ := frame H hX
  intro v hv hvs
  have hp := nd_still inst r d H.adm t v (by rw [hv]; decide)
  have hEE := H.EE
  have hc : colAt r (t + 1) v = cVertex := by
    rcases nd_col_out inst r d H.adm t v with h | ⟨p, O, h⟩
    · rw [h, hv]
    · rw [hv] at h
      rcases nd_vertex_out p O with g | g <;> rw [g] at h
      · exact h
      · exact absurd (hEE v h) (fun g => g.elim hX'.1 hX'.2)
  have := hL v hc (by rw [hp, hcx]; exact hvs)
  rw [hp, hrad] at this; exact this

/-- `Bas` for the selector `l` at `Q` moves forward one step. If neither pivot is expanding at `t` or at `t + 1`, `Bas r x y t₀ t l Q` holds, and at `t + 1` the robot is at `Q` or strictly above it in the second coordinate (`hpo`), then `Bas r x y t₀ (t + 1) l Q` holds, transporting the clauses of `Bas` with `frame`, `never_fw` and `low_bw`. -/
theorem bas_fw (H : Cx inst r d x y t₀ t) (hX : PF r x y t) (hX' : PF r x y (t + 1)) {l : Fin k}
    {Q : P} (B : Bas r x y t₀ t l Q) (hpo : r.posAt (t + 1) l = Q ∨ Q 1 < r.posAt (t + 1) l 1) :
    Bas r x y t₀ (t + 1) l Q := by
  obtain ⟨-, hcx, hrad⟩ := frame H hX
  refine ⟨fun u hu hul => ?_, hpo, fun s hs hL => ?_, fun u hu hul huy s hs hL => ?_,
    fun u hu hul huy => ?_⟩
  · obtain ⟨h1, h2⟩ := never_fw H hu; rw [h2]; exact B.top u h1 hul
  · rw [hcx, hrad]; exact B.s0 s hs (low_bw H hX hX' hL)
  · obtain ⟨h1, h2⟩ := never_fw H hu
    rw [h2] at huy ⊢; rw [hcx, hrad]; exact B.s1 u h1 hul huy s hs (low_bw H hX hX' hL)
  · obtain ⟨h1, h2⟩ := never_fw H hu
    rw [h2] at huy ⊢; rw [hcx]; exact B.s2 u h1 hul huy

/-- The side condition `S3` for the selector `l` at `Q` with target side `e` moves forward one step: if neither pivot is expanding at `t`, then `S3 r x y t₀ t l Q e` implies `S3 r x y t₀ (t + 1) l Q e`, using `frame` for `cxAt` and `never_fw` for robots that never left `off`/`mid`. -/
theorem s3_fw (H : Cx inst r d x y t₀ t) (hX : PF r x y t) {l : Fin k} {Q : P} {e : ℝ}
    (h : S3 r x y t₀ t l Q e) : S3 r x y t₀ (t + 1) l Q e := by
  obtain ⟨-, hcx, -⟩ := frame H hX
  intro u hu hul huy
  obtain ⟨h1, h2⟩ := never_fw H hu
  rw [h2] at huy ⊢; rw [hcx]; exact h u h1 hul huy

/-- An acting robot is waiting: if `Act r t₀ t l` holds (in `Om` with a held `AlC` output, already showing `cAlign1`, `cAlign1o` or `cAlign2`, or in `Om` but not `Never` since `t₀`), then its colour at `t` is in `waitingCol`, i.e. one of `cOff`, `cMid`, `cAlign1`, `cAlign2` or `cAlign1o`. -/
theorem act_wait {l : Fin k} (h : Act r t₀ t l) : colAt r t l ∈ waitingCol := by
  rcases h with ⟨h, -⟩ | h | ⟨h, -⟩
  · exact om_wait h
  · exact al_wait h
  · exact om_wait h

/-- The `off`/`mid` colours are not alignment colours: if `c = cOff ∨ c = cMid`, then `¬ (AlC c ∨ c = cAlign2)`, where `AlC c` means `c = cAlign1 ∨ c = cAlign1o`. -/
theorem om_not_al {c : Col} (h : c = cOff ∨ c = cMid) : ¬ (AlC c ∨ c = cAlign2) := by
  unfold AlC; rcases h with rfl | rfl <;> decide

/-- A held output is given by the rule at `l`'s current position and colour. If `Held r t l c z`, then for some `σ : ℝ` and some observation `O`, `c` is the first component of `bRule (flipX σ (r.posAt t l)) (colAt r t l) O`. -/
theorem held_src {l : Fin k} {c : Col} {z : P} (hh : Held r t l c z) : ∃ σ : ℝ, ∃ O, 
    c = (bRule (flipX σ (r.posAt t l)) (colAt r t l) O).1 := by
  obtain ⟨σ, -, O, hc, -⟩ := held_iff_looked hh
  exact ⟨σ, _, hc⟩

/-- `Om` moves backward when the colour is unchanged. If `colAt r (t + 1) l = colAt r t l` and `l` is in `Om` at `t + 1` (its colour is `cOff` or `cMid`), then `l` is in `Om` at `t`. -/
theorem om_of {l : Fin k} (h : colAt r (t + 1) l = colAt r t l) (h1 : Om r (t + 1) l) : Om r t l := by
  unfold Om; rw [← h]; exact h1

/-- An acting robot at `t + 1` acted at `t`, or it just looked. Under `H`, if `Act r t₀ (t + 1) l`, then either `Act r t₀ t l`, or `l` made an idle *Look* at `t` (`SL r t l`), was in `Om` at `t`, and the fresh output of that look (`Fresh r t l c z`) has an alignment colour `AlC c`. -/
theorem act_back (H : Cx inst r d x y t₀ t) {l : Fin k} (h : Act r t₀ (t + 1) l) :
    Act r t₀ t l ∨ (SL r t l ∧ Om r t l ∧ ∃ c z, Fresh r t l c z ∧ AlC c) := by
  have hnn : Om r t l → Om r (t + 1) l → ¬ Never r t₀ (t + 1) l → ¬ Never r t₀ t l :=
    fun _ h2 h3 h4 => h3 (never_succ h4 h2)
  rcases rob_step inst r d H.adm t l with ⟨-, h2, h3, -⟩ | hL | ⟨-, c, z, hh, h2, -, -, -, h3⟩ |
      ⟨-, z, hz, hs, h2, -, -, -, h3⟩
  · left
    rcases h with ⟨h, c, z, g, hc⟩ | h | ⟨h, h'⟩
    · exact Or.inl ⟨om_of h2 h, c, z, (h3 c z).1 g, hc⟩
    · exact Or.inr (Or.inl (h2 ▸ h))
    · exact Or.inr (Or.inr ⟨om_of h2 h, hnn (om_of h2 h) h h'⟩)
  · obtain ⟨-, -, -, h2, h3, -⟩ := id hL
    rcases h with ⟨h, c, z, g, hc⟩ | h | ⟨h, h'⟩
    · exact Or.inr ⟨hL, om_of h2 h, c, z, (h3 c z).1 g, hc⟩
    · exact Or.inl (Or.inr (Or.inl (h2 ▸ h)))
    · exact Or.inl (Or.inr (Or.inr ⟨om_of h2 h, hnn (om_of h2 h) h h'⟩))
  · left
    have hw := act_wait h
    obtain ⟨σ, O, hc⟩ := held_src hh
    rw [h2, hc] at hw
    rcases wait_cases _ (src_wait _ _ _ hw) with g | g
    · rcases h with ⟨-, c', z', g', -⟩ | h | ⟨h, h'⟩
      · exact absurd g' (h3 c' z')
      · rw [h2] at h
        rcases h with h | h
        · exact Or.inl ⟨g, c, z, hh, h⟩
        · exact absurd (hc.symm.trans h) (out_om _ _ _ g)
      · exact Or.inr (Or.inr ⟨g, hnn g h h'⟩)
    · exact Or.inr (Or.inl g)
  · left
    rcases h with ⟨-, c', z', g', -⟩ | h | ⟨h, h'⟩
    · exact absurd g' (h3 c' z')
    · exact Or.inr (Or.inl (h2 ▸ h))
    · exact Or.inr (Or.inr ⟨om_of h2 h, hnn (om_of h2 h) h h'⟩)

/-- A `CD` point lies strictly on the `e` side of the centre `C`. If `CD C R Y e c z` (for `c = cMv3` or `cMv4` this gives `3 ≤ e * (z 0 - C)`; otherwise it gives `0 < e * (z 0 - C)` together with the band bounds), then `0 < e * (z 0 - C)`. -/
theorem cd_side {C R Y e : ℝ} {c : Col} {z : P} (h : CD C R Y e c z) : 0 < e * (z 0 - C) := by
  by_cases h3 : c = cMv3
  · linarith [h.2 (Or.inl h3)]
  by_cases h4 : c = cMv4
  · linarith [h.2 (Or.inr h4)]
  exact (h.1 h3 h4).1

/-- A dodger at `t + 1` dodged at `t`, or it just looked. Under `H`, if `Dodger r (t + 1) l`, then either `Dodger r t l`, or `l` made an idle *Look* at `t` (`SL r t l`), was in `Om` at `t`, and the fresh output of that look is `cMv1` (`Fresh r t l cMv1 z` for some `z`). -/
theorem dodger_new (H : Cx inst r d x y t₀ t) {l : Fin k} (h : Dodger r (t + 1) l) :
    Dodger r t l ∨ (SL r t l ∧ Om r t l ∧ ∃ z, Fresh r t l cMv1 z) := by
  by_cases h0 : Dodger r t l
  · exact Or.inl h0
  right
  rcases rob_step inst r d H.adm t l with ⟨-, h2, h3, -⟩ | hL | h' | ⟨h', -⟩
  · exfalso; apply h0
    rw [dodger_iff] at h ⊢
    rcases h with h | ⟨h, z, g⟩
    · exact Or.inl (h2 ▸ h)
    · exact Or.inr ⟨om_of h2 h, z, (h3 _ z).1 g⟩
  · obtain ⟨-, -, -, h2, h3, -⟩ := id hL
    rcases dodger_iff.1 h with h | ⟨h, z, g⟩
    · exact absurd (Or.inl (h2 ▸ h)) h0
    · exact ⟨hL, om_of h2 h, z, (h3 _ z).1 g⟩
  · rcases dodger_back inst r d H.adm t x y (cx_E H t (by omega)) l h with g | ⟨g, -⟩
    · exact absurd g h0
    · rw [h'.1] at g; cases g
  · rcases dodger_back inst r d H.adm t x y (cx_E H t (by omega)) l h with g | ⟨g, -⟩
    · exact absurd g h0
    · rcases h' with h' | ⟨q, h'⟩ <;> rw [h'] at g <;> cases g

/-- A dodger keeps its side. -/
theorem dodger_side (H : Cx inst r d x y t₀ t) (hB : Band r x y t₀ t) {l : Fin k}
    (h : Dodger r t l) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (r.posAt t l 0 - cxAt r x y t) ∧
      0 < e * (r.posAt (t + 1) l 0 - cxAt r x y t) := by
  obtain ⟨e, he, h1, h2, -⟩ := hB l h
  refine ⟨e, he, cd_side h1, ?_⟩
  rcases rob_step inst r d H.adm t l with h' | h' | ⟨-, c, z, -, -, h', -⟩ | ⟨-, z, hz, hs, -, -, -, hn, -⟩
  · rw [h'.1]; exact cd_side h1
  · rw [h'.2.2.1]; exact cd_side h1
  · rw [h']; exact cd_side h1
  · have hm : colAt r t l ∈ mvFam := by
      rcases dodger_iff.1 h with g | ⟨-, z', g⟩
      · exact g
      · exact absurd g (hn _ z')
    have g1 := cd_side h1
    have g2 := cd_side (h2 hm z hz)
    obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hs
    rw [hτ 0]
    have e1 : e * (r.posAt t l 0 + τ * (z 0 - r.posAt t l 0) - cxAt r x y t) =
      (1 - τ) * (e * (r.posAt t l 0 - cxAt r x y t)) + τ * (e * (z 0 - cxAt r x y t)) := by ring
    rw [e1]
    rcases τ1.lt_or_eq with g | g
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) g1) (mul_nonneg τ0 g2.le)
    · rw [g]; linarith

/-- Two signs pointing to the same side coincide. If `e` and `e'` are each `1` or `-1` and both `0 < e * a` and `0 < e' * a` hold, then `e = e'`. -/
theorem same_side {e e' a : ℝ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) (h : 0 < e * a)
    (h' : 0 < e' * a) : e = e' := by
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | rfl | (exfalso; linarith)

/-- A sign failing to point to the side of `a` is the opposite sign. If `e` and `e'` are each `1` or `-1`, `0 < e * a` holds but `¬ 0 < e' * a`, then `e' = -e`. -/
theorem opp_side {e e' a : ℝ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) (h : 0 < e * a)
    (h' : ¬ 0 < e' * a) : e' = -e := by
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
    first | (norm_num; done) | (exfalso; apply h'; linarith)

/-- The selection step against an earlier unplaced selector: they are on one line, on opposite
sides of the centre line. -/
theorem pair {l i : Fin k} (hne : l ≠ i) {Q : P} (hAl : Act r t₀ t l) (B : Bas r x y t₀ t l Q)
    (hNi : Never r t₀ t i) (hinv : Inv r t) {e : ℝ} {c : Col} {z : P}
    (S : SelF r x y t₀ t i e c z) :
    r.posAt t l = Q ∧ r.posAt t i 1 = Q 1 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      0 < s * (Q 0 - cxAt r x y t) ∧ 0 < -s * (r.posAt t i 0 - cxAt r x y t) ∧
      0 < e * (r.posAt t i 0 - cxAt r x y t) := by
  have h1 := B.top i hNi (Ne.symm hne)
  have h2 := S.top l (act_wait hAl)
  have h3 : r.posAt t l = Q := B.po.resolve_right (fun h => by linarith)
  have h4 : r.posAt t i 1 = Q 1 := le_antisymm h1 (by rw [← h3]; exact h2)
  have hx0 : Q 0 ≠ r.posAt t i 0 := by
    intro h
    have := sep_of_inv r t hinv l i hne
    rw [h3, al_ext h h4.symm, dist_self] at this; norm_num at this
  have g1 := B.s2 i hNi (Ne.symm hne) h4
  have g2 := S.s2 l hne (by rw [h3, h4])
  rw [h3] at g2
  refine ⟨h3, h4, ?_⟩
  have hi0 : r.posAt t i 0 - cxAt r x y t ≠ 0 := by
    intro h
    rcases g1 with g | ⟨g, -⟩
    · apply hx0; rw [g]; linarith
    · exact g (sub_eq_zero.1 h)
  obtain ⟨g3, g4, g5⟩ := g2.resolve_left hi0
  have g6 := (g1.resolve_left (fun h => g3 (by rw [h, sub_self]))).2
  obtain ⟨s, hs, hs1⟩ := al_side (sub_ne_zero.1 g3)
  have hs2 : ¬ 0 < s * (r.posAt t i 0 - cxAt r x y t) := by
    intro h
    have a1 := g4 s hs h hs1
    have a2 := g6 s hs hs1 h
    apply hx0
    rcases hs with rfl | rfl <;> linarith
  have hs3 : 0 < -s * (r.posAt t i 0 - cxAt r x y t) := by
    obtain ⟨s', hs', h'⟩ := al_side (sub_ne_zero.1 hi0)
    have := opp_side hs' hs h' hs2
    rw [this, neg_neg]; exact h'
  refine ⟨s, hs, hs1, hs3, ?_⟩
  rcases g5 with g5 | g5
  · exact g5
  · have := opp_side hs S.he hs1 g5
    rw [this]; exact hs3

/-- A `KA` selector and a selecting robot have different target sides. If `l ≠ i`, `l` acts at `t` with `Bas r x y t₀ t l Q` and `KA r x y t₀ t l Q e'`, `i` has shown only `off`/`mid` since `t₀` (`Never r t₀ t i`), `Inv r t` holds, and `i`'s selection has target side `e` (`SelF r x y t₀ t i e c z`), then `e' ≠ e`. -/
theorem pair_ka {l i : Fin k} (hne : l ≠ i) {Q : P} {e' : ℝ} (hAl : Act r t₀ t l)
    (B : Bas r x y t₀ t l Q) (K : KA r x y t₀ t l Q e')
    (hNi : Never r t₀ t i) (hinv : Inv r t) {e : ℝ} {c : Col} {z : P}
    (S : SelF r x y t₀ t i e c z) : e' ≠ e := by
  obtain ⟨h1, h2, s, hs, h3, h4, h5⟩ := pair hne hAl B hNi hinv S
  have hq : Q 0 ≠ cxAt r x y t := by intro h; rw [h, sub_self, mul_zero] at h3; exact lt_irrefl _ h3
  rintro rfl
  have a2 : e' = -s := same_side S.he (by rcases hs with rfl | rfl <;> norm_num) h5 h4
  rcases (K.s3 h1 i hNi (Ne.symm hne) h2).resolve_left hq with h | h
  · rw [a2] at h; linarith
  · exact h h5

/-- A `KB` selector cannot coexist with a selecting robot. If `l ≠ i`, `l` acts at `t` with `Bas r x y t₀ t l Q` and `KB r x y t₀ t l Q`, `i` has shown only `off`/`mid` since `t₀` (`Never r t₀ t i`), `Inv r t` holds, and `i` has a selection (`SelF r x y t₀ t i e c z`), then this is impossible. -/
theorem pair_kb {l i : Fin k} (hne : l ≠ i) {Q : P} (hAl : Act r t₀ t l)
    (B : Bas r x y t₀ t l Q) (K : KB r x y t₀ t l Q)
    (hNi : Never r t₀ t i) (hinv : Inv r t) {e : ℝ} {c : Col} {z : P}
    (S : SelF r x y t₀ t i e c z) : False := by
  obtain ⟨h1, h2, s, hs, h3, h4, h5⟩ := pair hne hAl B hNi hinv S
  have hq : Q 0 ≠ cxAt r x y t := by intro h; rw [h, sub_self, mul_zero] at h3; exact lt_irrefl _ h3
  obtain ⟨e', z', he', hs3, g1, g2⟩ := K.cen.resolve_left hq
  have : 0 < e' * (Q 0 - cxAt r x y t) := by
    rcases (hs3 i hNi (Ne.symm hne) h2).resolve_left hq with h | h
    · exact h
    · have := opp_side (by rcases hs with rfl | rfl <;> norm_num) he' h4 h
      rw [this, neg_neg]; exact h3
  rw [g2] at g1
  have e1 : e' * (cxAt r x y t - Q 0) = -(e' * (Q 0 - cxAt r x y t)) := by ring
  linarith

/-- **A robot selected for the alignment never left `off`/`mid`.** -/
theorem sel_never (ht : t₀ ≤ t) (hA : ArrInvW r x y t₀ t) {i : Fin k} (hom : Om r t i) {Q : P} {q : ℝ}
    (hK : Act r t₀ t i → KA r x y t₀ t i Q q ∨ KB r x y t₀ t i Q) {e : ℝ} {c : Col} {z : P}
    (S : SelF r x y t₀ t i e c z) : Never r t₀ t i := by
  by_contra hn
  have hR := r7 hA
  rcases hK (Or.inr (Or.inr ⟨hom, hn⟩)) with K | K
  · rcases K.st with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h, -⟩
    · exact hn h
    · exact om_not_al hom (Or.inl h)
    · exact om_not_al hom (Or.inr h)
    · exact S.s0 q K.he K.low ⟨by linarith, by linarith⟩
  · rcases K.st with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact hn h
    · exact om_not_al hom (Or.inl h)

/-- **A new dodger is not on the target side of an unplaced selector.** -/
theorem dodge_new (H : Cx inst r d x y t₀ t) {l i : Fin k} (hne : l ≠ i) {Q : P} {e : ℝ}
    (hAl : Act r t₀ t l) (B : Bas r x y t₀ t l Q) (K : KA r x y t₀ t l Q e) (hom : Om r t i)
    (hKi : Act r t₀ t i → ∃ Q' e', KA r x y t₀ t i Q' e' ∧ e' ≠ e) {z : P} (hf : Fresh r t i cMv1 z) :
    ¬ 0 < e * (r.posAt t i 0 - cxAt r x y t) := by
  have hA := H.A t H.ht (by omega)
  obtain ⟨-, htop, s, hs, h1, h2, -⟩ := mv1F hA H.inv (cx_E H t (by omega)) i hom z hf
  have hR := r7 hA
  intro h
  obtain rfl := same_side hs K.he h1 h
  by_cases hN : Never r t₀ t i
  · have g1 := B.top i hN (Ne.symm hne)
    have g2 := htop l (act_wait hAl)
    have g3 : r.posAt t l = Q := B.po.resolve_right (fun h => by linarith)
    exact B.s1 i hN (Ne.symm hne) (le_antisymm g1 (by rw [← g3]; exact g2)) s hs K.low ⟨h1, h2⟩
  · obtain ⟨Q', e', K', hne'⟩ := hKi (Or.inr (Or.inr ⟨hom, hN⟩))
    rcases K'.st with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h, -⟩
    · exact hN h
    · exact om_not_al hom (Or.inl h)
    · exact om_not_al hom (Or.inr h)
    · exact hne' (same_side K'.he hs (by linarith) h1)

/-- No expansion starts while a side has room. -/
theorem pf_fw (H : Cx inst r d x y t₀ t) (hX : PF r x y t) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hL : Low r x y t₀ t e) : PF r x y (t + 1) := by
  by_contra hn
  have hexp1 : colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam := by
    by_contra h; exact hn (not_or.1 h)
  obtain ⟨-, hh⟩ := nd_entry_high inst r d H.adm x y t₀ t H.ht (fun s a b => H.A s a (by omega))
    (fun s a b => H.W s a (by omega)) (cx_E H) hexp1 (fun h => h.elim hX.1 hX.2)
  obtain ⟨v, h1, h2, h3⟩ := hh e he
  linarith [hL v h1 h2]

end

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {t₀ t : ℕ}

/-- The output of an `align1`/`align1o` robot: `align2`, or it waits in place. -/
theorem held_al {l : Fin k} {c : Col} {z : P} (hh : Held r t l c z) (hal : AlC (colAt r t l)) :
    c = cAlign2 ∨ (c = colAt r t l ∧ z = r.posAt t l) := by
  obtain ⟨σ, hσ, O, hc, hz⟩ := held_iff_looked hh
  have hc' : c = (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ O)).1 := hc
  have hz' : z = flipX σ (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ O)).2 := hz
  rcases out_al (flipX σ (r.posAt t l)) (colAt r t l) hal (flipO σ O) with ⟨-, h⟩ | h
  · left; rw [hc', h]
  · right; rw [hc', hz', h]; exact ⟨rfl, Bridge.fb_flip_flip hσ _⟩

/-- The rule sends `align2` back to `off`. If `Held r t l c z` and `colAt r t l = cAlign2`, then the held output colour is `c = cOff`. -/
theorem held_al2 {l : Fin k} {c : Col} {z : P} (hh : Held r t l c z) (h2 : colAt r t l = cAlign2) :
    c = cOff := by
  obtain ⟨σ, O, hc⟩ := held_src hh
  rw [h2, out_al2] at hc; exact hc

/-- An acting robot's own *Compute* from `off`/`mid` that ends waiting and unlanded. -/
theorem comp_om {l : Fin k} {c : Col} {z : P} (hh : Held r t l c z) (hom : Om r t l)
    (h2 : colAt r (t + 1) l = c) (h3 : ∀ c z, ¬ Held r (t + 1) l c z) (h : Act r t₀ (t + 1) l) :
    AlC c ∨ (Om r (t + 1) l ∧ ¬ Never r t₀ (t + 1) l) := by
  rcases h with ⟨-, c', z', g, -⟩ | h | h
  · exact absurd g (h3 c' z')
  · rw [h2] at h
    refine Or.inl (h.resolve_right fun h => ?_)
    obtain ⟨σ, O, hc⟩ := held_src hh
    exact out_om _ _ O hom (hc.symm.trans h)
  · exact Or.inr h

/-- `align2` is not a first-stage alignment colour. If `c = cAlign2`, then `¬ AlC c` (an `AlC` colour is `cAlign1` or `cAlign1o`). -/
theorem al2_not_al {c : Col} (h : c = cAlign2) : ¬ AlC c := by rw [h]; unfold AlC; decide

/-- `KA` (and `Bas`) move forward one step. Under `H`, if neither pivot is expanding at `t` or at `t + 1` (`PF r x y t` and `PF r x y (t + 1)`), `l` acts at both times, `Bas r x y t₀ t l Q` and `KA r x y t₀ t l Q e` hold at `t`, and no other robot `d` is a dodger at `t + 1` strictly on the `e` side of the centre (`hnd`), then `Bas r x y t₀ (t + 1) l Q` and `KA r x y t₀ (t + 1) l Q e` hold at `t + 1`, with the same `Q` and `e`. -/
theorem ka_step (H : Cx inst r d x y t₀ t) {l : Fin k} {Q : P} {e : ℝ} (hX : PF r x y t)
    (hX' : PF r x y (t + 1)) (hAl : Act r t₀ t l) (hAl' : Act r t₀ (t + 1) l)
    (B : Bas r x y t₀ t l Q) (K : KA r x y t₀ t l Q e)
    (hnd : ∀ d, d ≠ l → Dodger r (t + 1) d → ¬ 0 < e * (r.posAt (t + 1) d 0 - cxAt r x y t)) :
    Bas r x y t₀ (t + 1) l Q ∧ KA r x y t₀ (t + 1) l Q e := by
  obtain ⟨-, hcx, hrad⟩ := frame H hX
  have hA := H.A t H.ht (by omega)
  have hE := cx_E H t (by omega)
  have hR := r7 hA
  have hlow : Low r x y t₀ (t + 1) e := low_fw H hX K.low fun u hu => by
    by_cases hul : u = l
    · subst hul; have := act_wait hAl; rw [hu] at this; exact absurd this (by decide)
    · exact K.nd u hul (Or.inl (by rw [hu]; decide))
  -- it is enough to give the position clause and the state
  have fin : (r.posAt (t + 1) l = Q → r.posAt t l = Q) →
      (r.posAt (t + 1) l = Q ∨ Q 1 < r.posAt (t + 1) l 1) →
      ((Om r (t + 1) l ∧ Never r t₀ (t + 1) l ∧ r.posAt (t + 1) l = Q ∧
        ∀ c z, Held r (t + 1) l c z → AlC c → LandOK Q (cxAt r x y t) e c z ∧ z 0 ≠ cxAt r x y t) ∨
      (AlC (colAt r (t + 1) l) ∧
        (∀ z, Mov r (t + 1) l z → LandOK Q (cxAt r x y t) e (colAt r (t + 1) l) z ∧
          z 0 ≠ cxAt r x y t) ∧
        ((∀ z, ¬ Mov r (t + 1) l z) → LandOK Q (cxAt r x y t) e (colAt r (t + 1) l)
          (r.posAt (t + 1) l) ∧ r.posAt (t + 1) l 0 ≠ cxAt r x y t) ∧
        ∀ c z, Held r (t + 1) l c z → c = cAlign2 →
          2 * (e * (z 0 - cxAt r x y t)) = radAt r x y t ∧ z 1 = r.posAt (t + 1) l 1) ∨
      (colAt r (t + 1) l = cAlign2 ∧ Q 1 < r.posAt (t + 1) l 1 ∧
        (∀ z, Mov r (t + 1) l z → 2 * (e * (z 0 - cxAt r x y t)) = radAt r x y t ∧ Q 1 < z 1) ∧
        ((∀ z, ¬ Mov r (t + 1) l z) →
          2 * (e * (r.posAt (t + 1) l 0 - cxAt r x y t)) = radAt r x y t)) ∨
      (Om r (t + 1) l ∧ ¬ Never r t₀ (t + 1) l ∧ Q 1 < r.posAt (t + 1) l 1 ∧
        2 * (e * (r.posAt (t + 1) l 0 - cxAt r x y t)) = radAt r x y t ∧
        ∀ c z, Held r (t + 1) l c z → ¬ AlC c)) →
      Bas r x y t₀ (t + 1) l Q ∧ KA r x y t₀ (t + 1) l Q e := by
    intro g1 g2 g3
    refine ⟨bas_fw H hX hX' B g2, K.he, hlow, by rw [hcx]; exact hnd,
      fun h => s3_fw H hX (K.s3 (g1 h)), ?_⟩
    rw [hcx, hrad]; exact g3
  rcases K.st with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4, s5⟩
  · -- pending selection
    have hheld : ∃ c z, Held r t l c z ∧ AlC c := by
      rcases hAl with ⟨-, h⟩ | h | ⟨-, h⟩
      · exact h
      · exact absurd h (om_not_al s1)
      · exact absurd s2 h
    obtain ⟨c0, z0, hh0, -⟩ := hheld
    rcases rob_step inst r d H.adm t l with ⟨h1, h2, h3, h4⟩ | hL | ⟨-, c, z, hh, h2, h1, h4, h5, h3⟩ |
        ⟨-, z, -, -, -, -, -, hn, -⟩
    · have hom' : Om r (t + 1) l := by unfold Om; rw [h2]; exact s1
      refine fin (fun _ => s3) (Or.inl (h1.trans s3)) (Or.inl ⟨hom', never_succ s2 hom',
        h1.trans s3, fun c z h => s4 c z ((h3 c z).1 h)⟩)
    · exact absurd hh0 (hL.2.2.2.2.2.2.2 c0 z0)
    · have hc : AlC c := by
        rcases comp_om hh s1 h2 h3 hAl' with h | ⟨h, h'⟩
        · exact h
        · exact absurd (never_succ s2 h) h'
      refine fin (fun _ => s3) (Or.inl (h1.trans s3)) (Or.inr (Or.inl ⟨by rw [h2]; exact hc,
        fun y hy => ?_, fun h => absurd ((h4 z).2 rfl) (h z), fun c z h => absurd h (h3 c z)⟩))
      rw [(h4 y).1 hy, h2]; exact s4 c z hh hc
    · exact absurd hh0 (hn c0 z0)
  · -- vertical stage
    have hup : ∀ z, LandOK Q (cxAt r x y t) e (colAt r t l) z → Q 1 < z 1 := fun z h => by
      linarith [h.1]
    rcases rob_step inst r d H.adm t l with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h1, h2, h3, h4, h5, -⟩ |
        ⟨-, c, z, hh, h2, h1, h4, h5, h3⟩ | ⟨-, z, hz, hs, h2, h4, h5, hn, h3⟩
    · refine fin (fun h => h1.symm.trans h) (by rw [h1]; exact B.po) (Or.inr (Or.inl ⟨by rw [h2]; exact s1,
        fun z h => by rw [h2]; exact s2 z ((h4 z).1 h),
        fun h => by rw [h2, h1]; exact s3 fun z g => h z ((h4 z).2 g),
        fun c z h => by rw [h1]; exact s4 c z ((h3 c z).1 h)⟩))
    · have g := s3 h5
      refine fin (fun h => h1.symm.trans h) (by rw [h1]; exact B.po) (Or.inr (Or.inl ⟨by rw [h2]; exact s1,
        fun z h => absurd h (h4 z), fun _ => by rw [h2, h1]; exact g, fun c z h hc => ?_⟩))
      subst hc
      obtain ⟨e', he', a1, a2, a3, -⟩ := alF hA hE l s1 K.he g.1 z ((h3 _ z).1 h)
      rw [h1, ← a3 g.2]; exact ⟨a1, a2⟩
    · have g := s3 h5
      have gu := hup _ g.1
      have hnQ : r.posAt (t + 1) l = Q → r.posAt t l = Q := fun h => h1.symm.trans h
      have hpo : r.posAt (t + 1) l = Q ∨ Q 1 < r.posAt (t + 1) l 1 := by rw [h1]; exact B.po
      rcases held_al hh s1 with hc | ⟨hc, hz⟩
      · obtain ⟨a1, a2⟩ := s4 c z hh hc
        refine fin hnQ hpo (Or.inr (Or.inr (Or.inl ⟨h2.trans hc, by rw [h1]; exact gu,
          fun y hy => ?_, fun h => absurd ((h4 z).2 rfl) (h z)⟩)))
        rw [(h4 y).1 hy, a2]; exact ⟨a1, gu⟩
      · refine fin hnQ hpo (Or.inr (Or.inl ⟨by rw [h2, hc]; exact s1, fun y hy => ?_,
          fun h => absurd ((h4 z).2 rfl) (h z), fun c z h => absurd h (h3 c z)⟩))
        rw [(h4 y).1 hy, h2, hc, hz]; exact g
    · have g := s2 z hz
      have gu := hup _ g.1
      obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hs
      have hor : r.posAt (t + 1) l = r.posAt t l ∨ Q 1 < r.posAt (t + 1) l 1 := by
        rcases τ0.lt_or_eq with g0 | g0
        · right
          have : Q 1 ≤ r.posAt t l 1 := by rcases B.po with h | h <;> [rw [h]; exact h.le]
          rw [hτ 1]; nlinarith
        · left; exact al_ext (by rw [hτ 0, ← g0]; ring) (by rw [hτ 1, ← g0]; ring)
      refine fin (fun h => ?_) (by
        rcases hor with h | h
        · rw [h]; exact B.po
        · exact Or.inr h) (Or.inr (Or.inl ⟨by rw [h2]; exact s1,
          fun y hy => by rw [h2, h4 y hy]; exact g, fun h => by rw [h2, h5 h]; exact g,
          fun c z h => absurd h (h3 c z)⟩))
      rcases hor with h' | h'
      · exact h'.symm.trans h
      · rw [h] at h'; exact absurd h' (lt_irrefl _)
  · -- horizontal stage
    rcases rob_step inst r d H.adm t l with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h1, h2, h3, h4, h5, -⟩ |
        ⟨-, c, z, hh, h2, h1, h4, h5, h3⟩ | ⟨-, z, hz, hs, h2, h4, h5, hn, h3⟩
    · refine fin (fun h => h1.symm.trans h) (by rw [h1]; exact B.po) (Or.inr (Or.inr (Or.inl
        ⟨h2.trans s1, by rw [h1]; exact s2, fun z h => s3 z ((h4 z).1 h),
          fun h => by rw [h1]; exact s4 fun z g => h z ((h4 z).2 g)⟩)))
    · refine fin (fun h => h1.symm.trans h) (by rw [h1]; exact B.po) (Or.inr (Or.inr (Or.inl
        ⟨h2.trans s1, by rw [h1]; exact s2, fun z h => absurd h (h4 z),
          fun _ => by rw [h1]; exact s4 h5⟩)))
    · have hc := held_al2 hh s1
      refine fin (fun h => h1.symm.trans h) (by rw [h1]; exact B.po) (Or.inr (Or.inr (Or.inr
        ⟨Or.inl (h2.trans hc), fun h => ?_, by rw [h1]; exact s2, by rw [h1]; exact s4 h5,
          fun c z h => absurd h (h3 c z)⟩)))
      have := h t H.ht (by omega)
      exact om_not_al this (Or.inr s1)
    · obtain ⟨g1, g2⟩ := s3 z hz
      obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hs
      have hu : Q 1 < r.posAt (t + 1) l 1 := by
        rw [hτ 1]
        rcases τ1.lt_or_eq with g0 | g0
        · nlinarith
        · rw [g0]; linarith
      refine fin (fun h => ?_) (Or.inr hu) (Or.inr (Or.inr (Or.inl ⟨h2.trans s1, hu,
        fun y hy => by rw [h4 y hy]; exact ⟨g1, g2⟩, fun h => by rw [h5 h]; exact g1⟩)))
      rw [h] at hu; exact absurd hu (lt_irrefl _)
  · -- landed
    have hp := om_still H s1
    have hnv : Om r (t + 1) l → ¬ Never r t₀ (t + 1) l := fun _ h => s2 (never_of h)
    have go : Om r (t + 1) l → (∀ c z, Held r (t + 1) l c z → ¬ AlC c) →
        Bas r x y t₀ (t + 1) l Q ∧ KA r x y t₀ (t + 1) l Q e := fun h1 h2 =>
      fin (fun h => hp.symm.trans h) (by rw [hp]; exact B.po) (Or.inr (Or.inr (Or.inr
        ⟨h1, hnv h1, by rw [hp]; exact s3, by rw [hp]; exact s4, h2⟩)))
    have tr : colAt r (t + 1) l = colAt r t l → Om r (t + 1) l := fun h => by
      unfold Om; rw [h]; exact s1
    rcases rob_step inst r d H.adm t l with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h1, h2, h3, -⟩ |
        ⟨-, c, z, hh, h2, h1, h4, h5, h3⟩ | ⟨-, z, hz, hs, h2, h4, h5, hn, h3⟩
    · exact go (tr h2) fun c z h => s5 c z ((h3 c z).1 h)
    · refine go (tr h2) fun c z h hc => ?_
      obtain ⟨σ, hσ, hc', -⟩ := (h3 c z).1 h
      have hc'' : c = (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 := hc'
      obtain ⟨hT, -, -, hsel⟩ := al_off _ _ _ s1 (by rw [← hc'']; rcases hc with rfl | rfl <;> decide)
      rcases hsel with ⟨-, g⟩ | ⟨hS, -⟩
      · rw [g] at hc''; dsimp only at hc''; rw [hc''] at hc; exact absurd hc (by unfold AlC; decide)
      · exact selR_s0 hA hE l hσ hT hS K.he K.low ⟨by linarith, by linarith⟩
    · rcases comp_om hh s1 h2 h3 hAl' with h | ⟨h, -⟩
      · exact absurd h (s5 c z hh)
      · exact go h fun c z h => absurd h (h3 c z)
    · exact go (tr h2) fun c z h => absurd h (h3 c z)

theorem fs_step (H : Cx inst r d x y t₀ t) (hX : PF r x y t)
    (nx : ∀ p, (p = x ∨ p = y) → colAt r t p = cFree → ∀ c z, Held r t p c z → c = cFree) {e : ℝ}
    (h : FS r x y t e) : FS r x y (t + 1) e := by
  obtain ⟨hps, hcx, -⟩ := frame H hX
  obtain ⟨p, hp, hc, hs⟩ := h
  refine ⟨p, hp, ?_, by rw [hps p hp, hcx]; exact hs⟩
  rcases rob_step inst r d H.adm t p with ⟨-, h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, c, z, hh, h, -⟩ |
      ⟨-, z, -, -, h, -⟩
  · rw [h, hc]
  · rw [h, hc]
  · rw [h]; exact nx p hp hc c z hh
  · rw [h, hc]

/-- A robot on the highest waiting line inside a half window with room contradicts a selector on the
centre line. -/
theorem kb_block (hA : ArrInvW r x y t₀ t) {l : Fin k} {Q : P}
    (hAl : Act r t₀ t l) (B : Bas r x y t₀ t l Q) (K : KB r x y t₀ t l Q)
    (h : (∀ w, colAt r t w ∉ waitingCol) ∨ ∃ (u : Fin k) (e : ℝ), Om r t u ∧ (e = 1 ∨ e = -1) ∧
      Low r x y t₀ t e ∧ 0 < e * (r.posAt t u 0 - cxAt r x y t) ∧
      e * (r.posAt t u 0 - cxAt r x y t) < radAt r x y t ∧
      ∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t u 1 ∧
        (r.posAt t w 1 = r.posAt t u 1 → Om r t w)) : False := by
  rcases h with h | ⟨u, e, hu, he, hL, h1, h2, h3⟩
  · exact h l (act_wait hAl)
  by_cases hul : u = l
  · subst hul
    rcases K.st with ⟨-, -, h, -⟩ | ⟨h, -⟩
    · rw [h] at h1 h2; exact B.s0 e he hL ⟨h1, h2⟩
    · exact om_not_al hu (Or.inl h)
  · have hN : Never r t₀ t u := by
      by_contra hn; exact K.uq u hul (Or.inr (Or.inr ⟨hu, hn⟩))
    have g1 := B.top u hN hul
    have g2 := (h3 l (act_wait hAl)).1
    have g3 : r.posAt t l = Q := B.po.resolve_right (fun h => by linarith)
    exact B.s1 u hN hul (le_antisymm g1 (by rw [← g3]; exact g2)) e he hL ⟨h1, h2⟩

theorem kb_step (H : Cx inst r d x y t₀ t) {l : Fin k} {Q : P} (hX : PF r x y t)
    (hX' : PF r x y (t + 1)) (hAl : Act r t₀ t l) (hAl' : Act r t₀ (t + 1) l)
    (B : Bas r x y t₀ t l Q) (K : KB r x y t₀ t l Q)
    (huq : ∀ d, d ≠ l → ¬ Act r t₀ (t + 1) d) :
    Bas r x y t₀ (t + 1) l Q ∧
      ((∃ e, KA r x y t₀ (t + 1) l Q e) ∨ KB r x y t₀ (t + 1) l Q) := by
  obtain ⟨-, hcx, hrad⟩ := frame H hX
  have hA := H.A t H.ht (by omega)
  have hE := cx_E H t (by omega)
  have hnx' : ∀ p, (p = x ∨ p = y) → colAt r (t + 1) p = cFree → ∀ c z, Held r (t + 1) p c z →
      c = cFree := by
    intro p hp hc c z hh
    rcases rob_step inst r d H.adm t p with ⟨-, h2, h3, -⟩ | ⟨-, -, -, h2, h3, -⟩ | ⟨-, _, _, -, -, -, -, -, h3⟩ |
        ⟨-, _, -, -, -, -, -, -, h3⟩
    · exact K.nx p hp (h2 ▸ hc) c z ((h3 c z).1 hh)
    · by_contra hne
      exact kb_block hA hAl B K (pivF hA (H.W t H.ht (by omega)) H.inv hE H.F p hp (h2 ▸ hc) c z
        ((h3 c z).1 hh) hne)
    · exact absurd hh (h3 c z)
    · exact absurd hh (h3 c z)
  have hfs : ∀ e, FS r x y t e → FS r x y (t + 1) e := fun e => fs_step H hX K.nx
  have fin : (r.posAt (t + 1) l = Q ∨ Q 1 < r.posAt (t + 1) l 1) →
      ((Om r (t + 1) l ∧ Never r t₀ (t + 1) l ∧ r.posAt (t + 1) l = Q ∧
        ∀ c z, Held r (t + 1) l c z → AlC c →
        ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e ∧ LandOK Q (cxAt r x y t) e c z) ∨
      (AlC (colAt r (t + 1) l) ∧
        (∀ z, Mov r (t + 1) l z → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e ∧
          LandOK Q (cxAt r x y t) e (colAt r (t + 1) l) z) ∧
        ((∀ z, ¬ Mov r (t + 1) l z) → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e ∧
          LandOK Q (cxAt r x y t) e (colAt r (t + 1) l) (r.posAt (t + 1) l)) ∧
        ∀ c z, Held r (t + 1) l c z → c = cAlign2 → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e ∧
          2 * (e * (z 0 - cxAt r x y t)) = radAt r x y t ∧ z 1 = r.posAt (t + 1) l 1)) →
      Bas r x y t₀ (t + 1) l Q ∧
        ((∃ e, KA r x y t₀ (t + 1) l Q e) ∨ KB r x y t₀ (t + 1) l Q) := by
    intro g2 g3
    refine ⟨bas_fw H hX hX' B g2, Or.inr ⟨huq, ?_, ?_, hnx', ?_⟩⟩
    · rw [hcx]
      rcases K.cen with h | ⟨e, z, he, h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, z, he, s3_fw H hX h, h'⟩
    · obtain ⟨e, he, h⟩ := K.fr; exact ⟨e, he, hfs e h⟩
    · rw [hcx, hrad]
      rcases g3 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
      · refine Or.inl ⟨a1, a2, a3, fun c z h1 h2 => ?_⟩
        obtain ⟨e, he, h, h'⟩ := a4 c z h1 h2; exact ⟨e, he, hfs e h, h'⟩
      · refine Or.inr ⟨a1, fun z h1 => ?_, fun h1 => ?_, fun c z h1 h2 => ?_⟩
        · obtain ⟨e, he, h, h'⟩ := a2 z h1; exact ⟨e, he, hfs e h, h'⟩
        · obtain ⟨e, he, h, h'⟩ := a3 h1; exact ⟨e, he, hfs e h, h'⟩
        · obtain ⟨e, he, h, h'⟩ := a4 c z h1 h2; exact ⟨e, he, hfs e h, h'⟩
  rcases K.st with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩
  · have hheld : ∃ c z, Held r t l c z ∧ AlC c := by
      rcases hAl with ⟨-, h⟩ | h | ⟨-, h⟩
      · exact h
      · exact absurd h (om_not_al s1)
      · exact absurd s2 h
    obtain ⟨c0, z0, hh0, -⟩ := hheld
    rcases rob_step inst r d H.adm t l with ⟨h1, h2, h3, h4⟩ | hL | ⟨-, c, z, hh, h2, h1, h4, h5, h3⟩ |
        ⟨-, z, -, -, -, -, -, hn, -⟩
    · have hom' : Om r (t + 1) l := by unfold Om; rw [h2]; exact s1
      exact fin (Or.inl (h1.trans s3)) (Or.inl ⟨hom', never_succ s2 hom',
        h1.trans s3, fun c z h => s4 c z ((h3 c z).1 h)⟩)
    · exact absurd hh0 (hL.2.2.2.2.2.2.2 c0 z0)
    · have hc : AlC c := by
        rcases comp_om hh s1 h2 h3 hAl' with h | ⟨h, h'⟩
        · exact h
        · exact absurd (never_succ s2 h) h'
      refine fin (Or.inl (h1.trans s3)) (Or.inr ⟨by rw [h2]; exact hc,
        fun y hy => ?_, fun h => absurd ((h4 z).2 rfl) (h z), fun c z h => absurd h (h3 c z)⟩)
      rw [(h4 y).1 hy, h2]; exact s4 c z hh hc
    · exact absurd hh0 (hn c0 z0)
  · rcases rob_step inst r d H.adm t l with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h1, h2, h3, h4, h5, -⟩ |
        ⟨-, c, z, hh, h2, h1, h4, h5, h3⟩ | ⟨-, z, hz, hs, h2, h4, h5, hn, h3⟩
    · exact fin (by rw [h1]; exact B.po) (Or.inr ⟨by rw [h2]; exact s1,
        fun z h => by rw [h2]; exact s2 z ((h4 z).1 h),
        fun h => by rw [h2, h1]; exact s3 fun z g => h z ((h4 z).2 g),
        fun c z h => by rw [h1]; exact s4 c z ((h3 c z).1 h)⟩)
    · obtain ⟨e, he, g1, g2⟩ := s3 h5
      refine fin (by rw [h1]; exact B.po) (Or.inr ⟨by rw [h2]; exact s1,
        fun z h => absurd h (h4 z), fun _ => by rw [h2, h1]; exact ⟨e, he, g1, g2⟩, fun c z h hc => ?_⟩)
      subst hc
      obtain ⟨e', he', a1, a2, a3, a4⟩ := alF hA hE l s1 he g2 z ((h3 _ z).1 h)
      refine ⟨e', he', ?_, a1, by rw [h1]; exact a2⟩
      by_cases h0 : r.posAt t l 0 = cxAt r x y t
      · exact a4 h0 g1
      · rw [a3 h0]; exact g1
    · obtain ⟨e, he, g1, g2⟩ := s3 h5
      have hpo : r.posAt (t + 1) l = Q ∨ Q 1 < r.posAt (t + 1) l 1 := by rw [h1]; exact B.po
      rcases held_al hh s1 with hc | ⟨hc, hz⟩
      · obtain ⟨e', he', b1, a1, a2⟩ := s4 c z hh hc
        obtain ⟨hnd, -, hL⟩ := fs_free H.F he' b1
        have gu : Q 1 < r.posAt t l 1 := by linarith [g2.1]
        refine ⟨bas_fw H hX hX' B hpo, Or.inl ⟨e', he', low_fw H hX hL fun u hu =>
          absurd (Or.inl (by rw [hu]; decide)) (hnd u), fun u _ hu => ?_, fun h => ?_, ?_⟩⟩
        · obtain ⟨p, hp, hcp, -⟩ := b1
          rcases dodger_new H hu with h | ⟨-, hom, z', hf⟩
          · exact absurd h (hnd u)
          · have := (mv1F hA H.inv hE u hom z' hf).1
            have h' : colAt r t p = cPivot := by rcases hp with rfl | rfl; exacts [this.1, this.2]
            rw [hcp] at h'; exact absurd h' (by decide)
        · rw [h1.symm.trans h] at gu; exact absurd gu (lt_irrefl _)
        · rw [hcx, hrad]
          refine Or.inr (Or.inr (Or.inl ⟨h2.trans hc, by rw [h1]; exact gu,
            fun y hy => ?_, fun h => absurd ((h4 z).2 rfl) (h z)⟩))
          rw [(h4 y).1 hy, a2]; exact ⟨a1, gu⟩
      · refine fin hpo (Or.inr ⟨by rw [h2, hc]; exact s1, fun y hy => ?_,
          fun h => absurd ((h4 z).2 rfl) (h z), fun c z h => absurd h (h3 c z)⟩)
        rw [(h4 y).1 hy, h2, hc, hz]; exact ⟨e, he, g1, g2⟩
    · obtain ⟨e, he, g1, g2⟩ := s2 z hz
      obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hs
      refine fin ?_ (Or.inr ⟨by rw [h2]; exact s1,
          fun y hy => by rw [h2, h4 y hy]; exact ⟨e, he, g1, g2⟩,
          fun h => by rw [h2, h5 h]; exact ⟨e, he, g1, g2⟩, fun c z h => absurd h (h3 c z)⟩)
      rcases τ0.lt_or_eq with g0 | g0
      · right
        have : Q 1 ≤ r.posAt t l 1 := by rcases B.po with h | h <;> [rw [h]; exact h.le]
        have := g2.1
        rw [hτ 1]; nlinarith
      · have : r.posAt (t + 1) l = r.posAt t l :=
          al_ext (by rw [hτ 0, ← g0]; ring) (by rw [hτ 1, ← g0]; ring)
        rw [this]; exact B.po

end

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeStep
