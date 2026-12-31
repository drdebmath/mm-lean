module

public import MobilityMatters.Theorems.GridTwoRobotsStripLine

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-!
# The strip lemma, part 2: the depth of a pair (Lemma 5, memoryless)

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting lemma file of the
chain to `GridTwoRobotsTheorem` (row `open_grid_fsync_stop_exploration_luminous_0`); imported by
`GridTwoRobotsStripNF`.  Proves no row itself.  Reachable (root import).

Lemma 5 of `proof/grid-two-robots.md` for the adversary of the strip, in a memoryless form.

* **The canonical witness** (`canonW`): for two robots at distance at most 1, the witness of
  `GridTwoRobotsCentre.lean` with the first robot's node as pivot, the direction to the other
  robot as axis (north for a tower) and no round since.  It describes the pair (`match_canonW`).
* **The frames** (`Fr`): Centre's frames `F` for the canonical witness, with the reference
  point `ρC` chosen so that, at a turn, the side of the new axis brings the **next pivot
  towards the nearer of the north and south walls** (or keeps its row).
* **The next pivot's row** (`NPR`): a function of the rows, the colours and the shape of the
  pair only (`np_match`: it is the row of the next pivot of any witness of the pair).
* **The invariant** (`Inv`): for a pair off the boundary (rows in `[1, N-2]`, distance at most
  1), a horizontal pair is in the band of depth `Hm`, and so is its next pivot.  It is kept by
  a round of the frames `Fr` (`inv_step`) and holds for a pair near a wall (`inv_entry`).
* **Column changes** (`cols_or_band`): in a round, the columns stay, or the pair was in the
  band, or the robots separate.
-/

namespace MobilityMatters.Theorems.GridTwoRobotsStripDepth

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal
open MobilityMatters.Theorems.GridTwoRobotsCentre
open MobilityMatters.Theorems.GridTwoRobotsStripLine

local notation "gdist" => GridTwoRobotsGlobal.dist
local notation "tZ" => GridTwoRobotsCentre.toZ

/-- The direction from `p` to an adjacent node `q` (north for a tower). -/
def dirTo (p q : ℕ × ℕ) : Dir :=
  if q.1 + 1 = p.1 ∧ q.2 = p.2 then 0 else if q.1 = p.1 ∧ q.2 = p.2 + 1 then 1
  else if q.1 = p.1 + 1 ∧ q.2 = p.2 then 2 else if q.1 = p.1 ∧ q.2 + 1 = p.2 then 3 else 0

/-- `dirTo p p = 0`: the direction from a node `p` to itself is the default value `0`, since none of the adjacency cases in `dirTo` applies when the two nodes coincide. -/
lemma dirTo_self (p : ℕ × ℕ) : dirTo p p = 0 := by
  unfold dirTo; split_ifs <;> first | rfl | omega

/-- `dirTo_spec` says that, for distinct nodes `p q` at `gdist` distance at most `1` (`h`), the node `q` lies one step from `p` in direction `dirTo p q`: `tZ q = ap (tZ p) 1 (dirTo p q)`, where `tZ` embeds a node in `ℤ × ℤ` and `ap` moves one unit along a direction. -/
lemma dirTo_spec (p q : ℕ × ℕ) (h : gdist p q ≤ 1) (hne : p ≠ q) :
    tZ q = ap (tZ p) 1 (dirTo p q) := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  unfold GridTwoRobotsGlobal.dist at h
  simp only [Ne, Prod.mk.injEq] at h hne
  unfold dirTo
  simp only
  split_ifs <;> simp [GridTwoRobotsCentre.toZ, ap, vec] <;> omega

/-- The vertical component of a direction is zero, or its horizontal one is. -/
lemma vec_cases (v : Dir) : ((vec v).1 = 0 ∧ ((vec v).2 = 1 ∨ (vec v).2 = -1)) ∨
    ((vec v).2 = 0 ∧ ((vec v).1 = 1 ∨ (vec v).1 = -1)) := by
  fin_cases v <;> simp [vec]

section Pair
variable (alg : GridAlgo) (i0 i1 : Fin alg.robots)

/-- The state of the pair on its canonical axis. -/
def sC (c : GConfig alg.colours alg.robots) : St alg.colours :=
  ((c i0).col, (c i1).col, if (c i0).pos = (c i1).pos then 1 else 2)

/-- The canonical axis: towards the second robot (north for a tower). -/
def vC (c : GConfig alg.colours alg.robots) : Dir := dirTo (c i0).pos (c i1).pos

/-- **The canonical witness** of a pair. -/
def canonW (c : GConfig alg.colours alg.robots) : Wit alg.colours :=
  ⟨tZ (c i0).pos, vC alg i0 i1 c, sC alg i0 i1 c, 0, 0⟩

/-- `rz_sC` evaluates `rz` on the state `sC alg i0 i1 c` of the pair: since `rz s = (s.2.2.val : ℤ) - 1` and `sC` puts `1` in that place when `(c i0).pos = (c i1).pos` and `2` otherwise, the result is `0` for a tower and `1` when the two positions differ. -/
lemma rz_sC (c : GConfig alg.colours alg.robots) :
    rz (sC alg i0 i1 c) = if (c i0).pos = (c i1).pos then 0 else 1 := by
  unfold sC rz; split_ifs <;> simp

/-- `match_canonW` says the canonical witness `canonW alg i0 i1 c` matches the pair in configuration `c` (`Match alg i0 i1 c (canonW alg i0 i1 c)`), provided the two robots are at `gdist` distance at most `1` (`h`); in the tower case both positions coincide, and otherwise `dirTo_spec` places the second robot one step along the canonical axis. -/
lemma match_canonW (c : GConfig alg.colours alg.robots)
    (h : gdist (c i0).pos (c i1).pos ≤ 1) : Match alg i0 i1 c (canonW alg i0 i1 c) := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · show tZ (c i0).pos = P0 alg.rule ⟨_, _, _, 0, 0⟩
    rw [P0_mk, ap_zero]
  · show tZ (c i1).pos = P1 alg.rule ⟨_, _, _, 0, 0⟩
    rw [P1_mk, rz_sC]
    by_cases he : (c i0).pos = (c i1).pos
    · rw [if_pos he, he]; simp [ap_zero]
    · rw [if_neg he, zero_add]
      exact dirTo_spec _ _ h he

/-- The vertical direction from the first robot to the second. -/
def vr (c : GConfig alg.colours alg.robots) : ℤ :=
  if (c i1).pos.1 + 1 = (c i0).pos.1 then -1 else if (c i1).pos.1 = (c i0).pos.1 + 1 then 1 else 0

/-- **The row of the next pivot** of a pair. -/
noncomputable def NPR (c : GConfig alg.colours alg.robots) : ℤ :=
  ((c i0).pos.1 : ℤ) + kap alg.rule (sC alg i0 i1 c) 0 * vr alg i0 i1 c

/-- `kap_tower0` says that in a tower state, i.e. `rz s = 0`, the pivot offset `kap alg.rule s 0` at offset `0` is `0`: with an event this is `kap_tower`, and without one `kap` is defined to be `0`. -/
lemma kap_tower0 (s : St alg.colours) (h : rz s = 0) : kap alg.rule s 0 = 0 := by
  by_cases hev : HasEv alg.rule s
  · exact kap_tower alg.rule s h hev 0
  · unfold kap; rw [dif_neg hev]

/-- `st_eq` recovers equality of states `s t : St alg.colours` from equality of each of the three components: the first colour (`h1`), the second colour (`h2`) and the third component as a `Fin` value (`h3`, compared through `Fin.ext`). -/
lemma st_eq (s t : St alg.colours) (h1 : s.1 = t.1) (h2 : s.2.1 = t.2.1)
    (h3 : s.2.2.val = t.2.2.val) : s = t := by
  obtain ⟨a, b, f⟩ := s; obtain ⟨a', b', f'⟩ := t
  simp only at h1 h2 h3
  subst h1 h2
  rw [Fin.ext h3]

/-- **The next pivot of the pair is that of any witness of it.** -/
lemma np_match (c : GConfig alg.colours alg.robots) (W : Wit alg.colours)
    (hM : Match alg i0 i1 c W) :
    (HasEv alg.rule (sC alg i0 i1 c) ↔ HasEv alg.rule (cur alg.rule W)) ∧
      (HasEv alg.rule (cur alg.rule W) →
        NPR alg i0 i1 c = (ap W.b (kap alg.rule (cur alg.rule W) (curx alg.rule W)) W.v).1) := by
  obtain ⟨hp0, hc0, hp1, hc1⟩ := hM
  set s := cur alg.rule W with hs
  set x := curx alg.rule W with hx
  have hp1' : tZ (c i1).pos = ap (tZ (c i0).pos) (rz s) W.v := by
    rw [hp1, hp0, P1_eq]
  have hr := rz_range s
  have hv := vec_cases W.v
  rcases hr with hr | hr | hr
  · -- the second robot behind the first: the reversed state
    have hne : (c i0).pos ≠ (c i1).pos := by
      intro he; rw [he, hr] at hp1'; exact ap_one_ne _ (dneg W.v) (by rw [ap_dneg]; simpa using hp1'.symm)
    have hsC : sC alg i0 i1 c = negS s := by
      apply st_eq
      · exact hc0
      · exact hc1
      · simp only [sC, negS, if_neg hne]
        have : s.2.2.val = 0 := by unfold rz at hr; omega
        simp [this]
    rw [hsC]
    refine ⟨hasEv_negS alg.rule s, fun hev => ?_⟩
    unfold NPR
    rw [hsC, show (0 : ℤ) = -0 by ring, kap_negS alg.rule s 0 hev, kap_lin alg.rule s x hev]
    rw [hr] at hp1'
    have e0 : tZ (c i0).pos = ap W.b x W.v := hp0
    unfold vr
    have hb1 : ((c i0).pos.1 : ℤ) = W.b.1 + x * (vec W.v).1 := by
      have := congrArg Prod.fst e0; simpa [GridTwoRobotsCentre.toZ, ap] using this
    have hr1 : ((c i1).pos.1 : ℤ) = (c i0).pos.1 + (-1) * (vec W.v).1 := by
      have := congrArg Prod.fst hp1'; simp [GridTwoRobotsCentre.toZ, ap] at this; linarith
    simp only [ap]
    rcases hv with ⟨h1, -⟩ | ⟨-, h1 | h1⟩ <;> rw [h1] at hb1 hr1 ⊢ <;>
      simp only [mul_one, mul_zero, mul_neg, neg_mul, one_mul, add_zero, neg_neg, neg_zero] at * <;>
      split_ifs <;> omega
  · -- a tower
    have he : (c i0).pos = (c i1).pos := by
      rw [hr, ap_zero] at hp1'; exact (toZ_inj hp1').symm
    have hsC : sC alg i0 i1 c = s := by
      apply st_eq
      · exact hc0
      · exact hc1
      · simp only [sC, if_pos he]
        unfold rz at hr; omega
    rw [hsC]
    refine ⟨Iff.rfl, fun hev => ?_⟩
    unfold NPR
    rw [hsC, kap_tower0 alg s hr, kap_tower alg.rule s hr hev x]
    have e0 : tZ (c i0).pos = ap W.b x W.v := hp0
    rw [← e0]; simp [GridTwoRobotsCentre.toZ]
  · -- the second robot ahead
    have hne : (c i0).pos ≠ (c i1).pos := by
      intro he; rw [he, hr] at hp1'; exact ap_one_ne _ W.v hp1'.symm
    have hsC : sC alg i0 i1 c = s := by
      apply st_eq
      · exact hc0
      · exact hc1
      · simp only [sC, if_neg hne]
        unfold rz at hr; omega
    rw [hsC]
    refine ⟨Iff.rfl, fun hev => ?_⟩
    unfold NPR
    rw [hsC, kap_lin alg.rule s x hev]
    rw [hr] at hp1'
    have e0 : tZ (c i0).pos = ap W.b x W.v := hp0
    unfold vr
    have hb1 : ((c i0).pos.1 : ℤ) = W.b.1 + x * (vec W.v).1 := by
      have := congrArg Prod.fst e0; simpa [GridTwoRobotsCentre.toZ, ap] using this
    have hr1 : ((c i1).pos.1 : ℤ) = (c i0).pos.1 + 1 * (vec W.v).1 := by
      have := congrArg Prod.fst hp1'; simp [GridTwoRobotsCentre.toZ, ap] at this; linarith
    simp only [ap]
    rcases hv with ⟨h1, -⟩ | ⟨-, h1 | h1⟩ <;> rw [h1] at hb1 hr1 ⊢ <;>
      simp only [mul_one, mul_zero, mul_neg, neg_mul, one_mul, add_zero, neg_neg, neg_zero] at * <;>
      split_ifs <;> omega

/-! ## The frames of the adversary -/

variable (N : ℕ) (K : ℤ)

/-- The reference point: the next pivot of a horizontal turn is sent towards the nearer of the
north and south walls. -/
noncomputable def ρC (c : GConfig alg.colours alg.robots) : ℤ × ℤ :=
  let P := pivotPt alg.rule (canonW alg i0 i1 c)
  if 2 * P.1 < (N : ℤ) then (P.1 - K, P.2) else (P.1 + K, P.2)

/-- **The frames of the adversary for a pair.** -/
noncomputable def Fr (c : GConfig alg.colours alg.robots) : Fin alg.robots → Dir → Dir :=
  F alg i0 (ρC alg i0 i1 N K c) K (canonW alg i0 i1 c)

/-- Rows off the boundary and distance at most 1. -/
def FreeR (c : GConfig alg.colours alg.robots) : Prop :=
  (1 ≤ (c i0).pos.1 ∧ (c i0).pos.1 + 2 ≤ N) ∧ (1 ≤ (c i1).pos.1 ∧ (c i1).pos.1 + 2 ≤ N) ∧
    gdist (c i0).pos (c i1).pos ≤ 1

/-- Columns off the boundary. -/
def ColOK (c : GConfig alg.colours alg.robots) : Prop :=
  ∀ i, 1 ≤ (c i).pos.2 ∧ (c i).pos.2 + 2 ≤ N

/-- A horizontal pair. -/
def Horiz (c : GConfig alg.colours alg.robots) : Prop :=
  (c i0).pos.1 = (c i1).pos.1 ∧ (c i0).pos.2 ≠ (c i1).pos.2

/-- A row within `h` of the north or south wall. -/
def Band (h : ℤ) (q : ℤ) : Prop := q ≤ h ∨ (N : ℤ) - 1 - h ≤ q

/-- **The invariant of the depth.** -/
def Inv (Hm : ℤ) (c : GConfig alg.colours alg.robots) : Prop :=
  FreeR alg i0 i1 N c → (Horiz alg i0 i1 c → Band N Hm ((c i0).pos.1 : ℤ)) ∧
    (HasEv alg.rule (sC alg i0 i1 c) → Band N Hm (NPR alg i0 i1 c))

variable (h01 : i0 ≠ i1) (hall : ∀ x, x = i0 ∨ x = i1)
include h01 hall

omit h01 hall in
/-- `offB_of` says that, if both robots are off the boundary in rows (`FreeR alg i0 i1 N c`, hypothesis `hf`) and every robot is off the boundary in columns (`ColOK alg N c`, hypothesis `hc`), then both positions are off the boundary in the `N × N` grid: `OffB N N (c i0).pos ∧ OffB N N (c i1).pos`, i.e. each coordinate lies in `[1, N - 2]`. -/
lemma offB_of (c : GConfig alg.colours alg.robots) (hf : FreeR alg i0 i1 N c)
    (hc : ColOK alg N c) : OffB N N (c i0).pos ∧ OffB N N (c i1).pos := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, -⟩ := hf
  have c0 := hc i0; have c1 := hc i1
  exact ⟨⟨a1, a2, c0.1, c0.2⟩, ⟨b1, b2, c1.1, c1.2⟩⟩

/-- The frames are admissible. -/
lemma fr_adm (c : GConfig alg.colours alg.robots) (hf : FreeR alg i0 i1 N c)
    (hc : ColOK alg N c) :
    ∀ i, Fr alg i0 i1 N K c i ∈ syms ∧ ∀ l, nbhdG N N c (c i).pos (Fr alg i0 i1 N K c i l) =
      canonG (nbhdG N N c (c i).pos) l := by
  obtain ⟨o0, o1⟩ := offB_of alg i0 i1 N c hf hc
  exact (sim_setup alg i0 i1 _ K h01 hall c _ (match_canonW alg i0 i1 c hf.2.2) o0 o1).1

omit h01 hall in
/-- `pivot_canon` computes the pivot of the canonical witness: `pivotPt alg.rule (canonW alg i0 i1 c)` equals `ap (tZ (c i0).pos) (pivotOf alg.rule (sC alg i0 i1 c) 0) (vC alg i0 i1 c)`, i.e. the pivot offset of the pair's state `sC alg i0 i1 c` at offset `0`, moved from the first robot's node along the canonical axis `vC alg i0 i1 c`. -/
lemma pivot_canon (c : GConfig alg.colours alg.robots) :
    pivotPt alg.rule (canonW alg i0 i1 c) =
      ap (tZ (c i0).pos) (pivotOf alg.rule (sC alg i0 i1 c) 0) (vC alg i0 i1 c) := by
  unfold pivotPt
  show ap (tZ (c i0).pos) (pivotOf alg.rule (relIter alg.rule 0 _) (0 + dsum alg.rule _ 0)) _ = _
  simp [relIter, dsum, canonW]

omit h01 hall in
/-- `vC_tower` says that for a tower, i.e. `(c i0).pos = (c i1).pos` (`he`), the canonical axis `vC alg i0 i1 c` is `0`, by `dirTo_self`. -/
lemma vC_tower (c : GConfig alg.colours alg.robots) (he : (c i0).pos = (c i1).pos) :
    vC alg i0 i1 c = 0 := by
  unfold vC; rw [he, dirTo_self]

/-- **One round keeps the invariant.** -/
theorem inv_step (Hm : ℤ) (hK : K = (Fintype.card (St alg.colours) : ℤ) + 1)
    (hN : 2 * Hm + 2 < (N : ℤ)) (c : GConfig alg.colours alg.robots)
    (hf : FreeR alg i0 i1 N c) (hc : ColOK alg N c) (hI : Inv alg i0 i1 N Hm c) :
    Inv alg i0 i1 N Hm (stepG alg N N (Fr alg i0 i1 N K c) c) := by
  intro hfy
  obtain ⟨o0, o1⟩ := offB_of alg i0 i1 N c hf hc
  have hM := match_canonW alg i0 i1 c hf.2.2
  obtain ⟨hIh, hIp⟩ := hI hf
  set W := canonW alg i0 i1 c with hW
  set ρ := ρC alg i0 i1 N K c with hρ
  set y := stepG alg N N (Fr alg i0 i1 N K c) c with hy
  have hcur : cur alg.rule W = sC alg i0 i1 c := rfl
  have hcurx : curx alg.rule W = 0 := by simp [curx, W, canonW, dsum]
  cases hst : stepW alg.rule ρ K W with
  | none =>
    have h2 : 2 ≤ gdist (y i0).pos (y i1).pos := sim_none alg i0 i1 ρ K h01 hall c W hM o0 o1 hst
    have := hfy.2.2
    omega
  | some W' =>
    have hMy : Match alg i0 i1 y W' := sim_some alg i0 i1 ρ K h01 hall c W hM o0 o1 W' hst
    have hMy' := hMy
    obtain ⟨hy0, -, hy1, -⟩ := hMy'
    unfold stepW at hst
    rw [hcur] at hst
    cases he : ev alg.rule (sC alg i0 i1 c) with
    | iso => rw [he] at hst; simp at hst
    | det s' d =>
      rw [he] at hst
      simp only [Option.some.injEq] at hst
      subst hst
      have hdet : isDet alg.rule (sC alg i0 i1 c) = true := by unfold isDet; rw [he]
      obtain ⟨hcur', hcurx'⟩ := cur_det alg.rule W (by rw [hcur]; exact he)
      rw [hcurx] at hcurx'
      refine ⟨fun hH => ?_, fun hev => ?_⟩
      · -- a horizontal pair stays in its row
        obtain ⟨hr, hcne⟩ := hH
        have hP0 : P0 alg.rule ⟨W.b, W.v, W.s0, W.x0, W.τ + 1⟩ = ap W.b d W.v := by
          unfold P0; rw [hcurx']; simp
        have hP1 : P1 alg.rule ⟨W.b, W.v, W.s0, W.x0, W.τ + 1⟩ = ap W.b (d + rz s') W.v := by
          rw [P1_eq, hcur', hP0, ap_ap]
        rw [hP0] at hy0; rw [hP1] at hy1
        have a0 := congrArg Prod.fst hy0; have b0 := congrArg Prod.snd hy0
        have a1 := congrArg Prod.fst hy1; have b1 := congrArg Prod.snd hy1
        simp only [GridTwoRobotsCentre.toZ, ap] at a0 b0 a1 b1
        have hv : (vec W.v).1 = 0 := by
          rcases vec_cases W.v with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact h1
          · exfalso; apply hcne; rw [h1] at b0 b1; simp at b0 b1; omega
        have hb : W.b = tZ (c i0).pos := rfl
        rw [hv, hb] at a0
        simp only [mul_zero, add_zero, GridTwoRobotsCentre.toZ] at a0
        rw [a0]
        apply hIh
        -- the pair before was horizontal too
        have hvt : W.v ≠ 0 := by intro h0; rw [h0] at hv; simp [vec] at hv
        have hne : (c i0).pos ≠ (c i1).pos := fun he' => hvt (vC_tower alg i0 i1 c he')
        have hd := dirTo_spec _ _ hf.2.2 hne
        change tZ (c i1).pos = ap (tZ (c i0).pos) 1 W.v at hd
        have e1 := congrArg Prod.fst hd; have e2 := congrArg Prod.snd hd
        simp only [GridTwoRobotsCentre.toZ, ap, hv] at e1 e2
        refine ⟨by omega, fun h2 => ?_⟩
        rcases vec_cases W.v with ⟨-, h3 | h3⟩ | ⟨-, h3 | h3⟩ <;>
          first | (rw [h3] at hv; norm_num at hv) | (rw [h3] at e2; omega)
      · -- the next pivot does not change
        obtain ⟨hiff, hk⟩ := kap_relStep alg.rule (sC alg i0 i1 c) hdet
        obtain ⟨hy1', hy2'⟩ := np_match alg i0 i1 y _ hMy
        rw [hy1', hcur'] at hev
        have hs' : s' = relStep alg.rule (sC alg i0 i1 c) := by unfold relStep; rw [he]
        have hd' : d = disp alg.rule (sC alg i0 i1 c) := by unfold disp; rw [he]
        have hev0 : HasEv alg.rule (sC alg i0 i1 c) := by rw [hs'] at hev; exact hiff.mp hev
        rw [hy2' (by rw [hcur']; exact hev), hcur', hcurx', hs', hd', zero_add]
        have := hk 0 hev0
        rw [zero_add] at this
        rw [this]
        obtain ⟨-, hc2⟩ := np_match alg i0 i1 c W hM
        have := hc2 (by rw [hcur]; exact hev0)
        rw [hcur, hcurx] at this
        rw [← this]
        exact hIp hev0
    | turn bb s' =>
      rw [he] at hst
      simp only [Option.some.injEq] at hst
      subst hst
      have hndet : isDet alg.rule (sC alg i0 i1 c) = false := by unfold isDet; rw [he]
      obtain ⟨hev0, hk0⟩ := kap_now alg.rule (sC alg i0 i1 c) hndet 0
      set P := pivotPt alg.rule W with hP
      have hProw : Band N Hm P.1 := by
        have hb := hIp hev0
        obtain ⟨-, hc2⟩ := np_match alg i0 i1 c W hM
        have := hc2 (by rw [hcur]; exact hev0)
        rw [hcur, hcurx, hk0] at this
        rw [this] at hb
        have e : P = ap W.b (pivotOf alg.rule (sC alg i0 i1 c) 0) W.v := by
          rw [hP]; unfold pivotPt; rw [hcur, hcurx]
        rw [e]; exact hb
      refine ⟨fun hH => ?_, fun hev => ?_⟩
      · -- a new horizontal pair is on the row of the pivot
        obtain ⟨hr, hcne⟩ := hH
        rw [P0_mk] at hy0; rw [P1_mk] at hy1
        have a0 := congrArg Prod.fst hy0; have b0 := congrArg Prod.snd hy0
        have b1 := congrArg Prod.snd hy1
        simp only [GridTwoRobotsCentre.toZ, ap] at a0 b0 b1
        have hv : (vec (newAx alg.rule ρ K W)).1 = 0 := by
          rcases vec_cases (newAx alg.rule ρ K W) with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact h1
          · exfalso; apply hcne; rw [h1] at b0 b1; simp at b0 b1; omega
        rw [hv] at a0; simp only [mul_zero, add_zero] at a0
        rw [a0]; exact hProw
      · -- the side of the new axis keeps the next pivot in the band
        obtain ⟨hy1', hy2'⟩ := np_match alg i0 i1 y _ hMy
        have hcurW : cur alg.rule ⟨P, newAx alg.rule ρ K W, s', if bb then 1 else 0, 0⟩ = s' := rfl
        have hcurxW : curx alg.rule ⟨P, newAx alg.rule ρ K W, s', if bb then 1 else 0, 0⟩ =
            if bb then 1 else 0 := by simp [curx, dsum]
        rw [hy1', hcurW] at hev
        rw [hy2' (by rw [hcurW]; exact hev), hcurW, hcurxW]
        have hx' : -1 ≤ (if bb then (1 : ℤ) else 0) ∧ (if bb then (1 : ℤ) else 0) ≤ 1 := by
          split <;> omega
        have hkb := kap_bound alg.rule s' _ hx'
        have hPbox : boxOK ρ K P := by
          rw [hρ]; unfold ρC boxOK
          simp only
          rw [← hW, ← hP]
          split <;> simp <;> omega
        have hnA : newAx alg.rule ρ K W =
            chooseAx alg.rule ρ K P s' (if bb then 1 else 0) (perp W.v) := by
          unfold newAx; rw [hcur, he]
        have hc := choose_ok alg.rule ρ K P hPbox s' (if bb then 1 else 0)
          ⟨by rw [hK]; omega, by rw [hK]; omega⟩ (perp W.v)
        rw [← hnA] at hc
        generalize ap P (kap alg.rule s' (if bb then 1 else 0)) (newAx alg.rule ρ K W) = Q at hc ⊢
        rw [hρ] at hc
        unfold ρC boxOK at hc
        simp only at hc
        rw [← hW, ← hP] at hc
        unfold Band at hProw ⊢
        split at hc <;> simp at hc <;> omega

/-- **A pair near a wall satisfies the invariant.** -/
lemma inv_entry (Hm h : ℤ) (hK : K = (Fintype.card (St alg.colours) : ℤ) + 1)
    (hh : h + K ≤ Hm) (c : GConfig alg.colours alg.robots)
    (hb : Band N h ((c i0).pos.1 : ℤ)) : Inv alg i0 i1 N Hm c := by
  intro hf
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · unfold Band at hb ⊢; omega
  · have hkb := kap_bound alg.rule (sC alg i0 i1 c) 0 ⟨by omega, by omega⟩
    unfold NPR vr
    unfold Band at hb ⊢
    split_ifs <;> simp <;> omega

/-- **Columns change only in the band, or at a separation.** -/
theorem cols_or_band (Hm : ℤ) (c : GConfig alg.colours alg.robots)
    (hf : FreeR alg i0 i1 N c) (hc : ColOK alg N c) (hI : Inv alg i0 i1 N Hm c) :
    (∀ i, (stepG alg N N (Fr alg i0 i1 N K c) c i).pos.2 = (c i).pos.2) ∨
      (∀ i, Band N (Hm + 1) ((c i).pos.1 : ℤ)) ∨
      2 ≤ gdist (stepG alg N N (Fr alg i0 i1 N K c) c i0).pos
        (stepG alg N N (Fr alg i0 i1 N K c) c i1).pos := by
  obtain ⟨o0, o1⟩ := offB_of alg i0 i1 N c hf hc
  have hM := match_canonW alg i0 i1 c hf.2.2
  obtain ⟨hIh, hIp⟩ := hI hf
  set W := canonW alg i0 i1 c with hW
  set ρ := ρC alg i0 i1 N K c with hρ
  have hcur : cur alg.rule W = sC alg i0 i1 c := rfl
  have hcurx : curx alg.rule W = 0 := by simp [curx, W, canonW, dsum]
  change (∀ i, (stepG alg N N (F alg i0 ρ K W) c i).pos.2 = (c i).pos.2) ∨
      (∀ i, Band N (Hm + 1) ((c i).pos.1 : ℤ)) ∨
      2 ≤ gdist (stepG alg N N (F alg i0 ρ K W) c i0).pos (stepG alg N N (F alg i0 ρ K W) c i1).pos
  cases hst : stepW alg.rule ρ K W with
  | none => exact Or.inr (Or.inr (sim_none alg i0 i1 ρ K h01 hall c W hM o0 o1 hst))
  | some W' =>
    have hMy := sim_some alg i0 i1 ρ K h01 hall c W hM o0 o1 W' hst
    obtain ⟨hy0, -, hy1, -⟩ := hMy
    have hd1 := hf.2.2
    unfold stepW at hst
    rw [hcur] at hst
    cases he : ev alg.rule (sC alg i0 i1 c) with
    | iso => rw [he] at hst; simp at hst
    | det s' d =>
      rw [he] at hst
      simp only [Option.some.injEq] at hst
      subst hst
      obtain ⟨hcur', hcurx'⟩ := cur_det alg.rule W (by rw [hcur]; exact he)
      rw [hcurx] at hcurx'
      have hP0 : P0 alg.rule ⟨W.b, W.v, W.s0, W.x0, W.τ + 1⟩ = ap W.b d W.v := by
        unfold P0; rw [hcurx']; simp
      have hP1 : P1 alg.rule ⟨W.b, W.v, W.s0, W.x0, W.τ + 1⟩ = ap W.b (d + rz s') W.v := by
        rw [P1_eq, hcur', hP0, ap_ap]
      rw [hP0] at hy0; rw [hP1] at hy1
      by_cases hv : (vec W.v).1 = 0
      · -- a horizontal pair: in the band
        right; left
        have hvt : W.v ≠ 0 := by intro h0; rw [h0] at hv; simp [vec] at hv
        have hne : (c i0).pos ≠ (c i1).pos := fun he' => hvt (vC_tower alg i0 i1 c he')
        have hd := dirTo_spec _ _ hd1 hne
        change tZ (c i1).pos = ap (tZ (c i0).pos) 1 W.v at hd
        have hrow : (c i0).pos.1 = (c i1).pos.1 := by
          have := congrArg Prod.fst hd; simp [GridTwoRobotsCentre.toZ, ap, hv] at this; omega
        have hH : Horiz alg i0 i1 c := by
          refine ⟨hrow, fun h2 => ?_⟩
          have e2 := congrArg Prod.snd hd
          simp only [GridTwoRobotsCentre.toZ, ap] at e2
          rcases vec_cases W.v with ⟨-, h3 | h3⟩ | ⟨-, h3 | h3⟩ <;>
            first | (rw [h3] at hv; norm_num at hv) | (rw [h3] at e2; omega)
        have hb := hIh hH
        intro i
        rcases hall i with h | h <;> rw [h] <;> unfold Band at hb ⊢
        · omega
        · rw [← hrow]; omega
      · -- a vertical pair or a tower: the columns stay
        left
        have hv2 : (vec W.v).2 = 0 := by
          rcases vec_cases W.v with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1 hv
          · exact h1
        have hc0 : tZ (c i0).pos = W.b := by simp [W, canonW]
        have hc1 : tZ (c i1).pos = ap W.b (rz (sC alg i0 i1 c)) W.v := by
          have := hM.2.2.1; rw [this, P1_eq]; unfold P0; rw [hcur, hcurx, ap_ap]; simp
        intro i
        rcases hall i with h | h <;> rw [h]
        · have e1 := congrArg Prod.snd hy0; have e2 := congrArg Prod.snd hc0
          simp [GridTwoRobotsCentre.toZ, ap, hv2] at e1 e2; omega
        · have e1 := congrArg Prod.snd hy1; have e2 := congrArg Prod.snd hc1
          have e3 := congrArg Prod.snd hc0
          simp [GridTwoRobotsCentre.toZ, ap, hv2] at e1 e2 e3; omega
    | turn bb s' =>
      right; left
      have hndet : isDet alg.rule (sC alg i0 i1 c) = false := by unfold isDet; rw [he]
      obtain ⟨hev0, hk0⟩ := kap_now alg.rule (sC alg i0 i1 c) hndet 0
      have hb := hIp hev0
      obtain ⟨-, hc2⟩ := np_match alg i0 i1 c W hM
      have hnp := hc2 (by rw [hcur]; exact hev0)
      rw [hcur, hcurx, hk0] at hnp
      rw [hnp] at hb
      have hpiv : pivotOf alg.rule (sC alg i0 i1 c) 0 = 0 ∨
          pivotOf alg.rule (sC alg i0 i1 c) 0 = rz (sC alg i0 i1 c) := by
        unfold pivotOf; split <;> simp
      have hc0 : tZ (c i0).pos = W.b := by simp [W, canonW]
      have hc1 : tZ (c i1).pos = ap W.b (rz (sC alg i0 i1 c)) W.v := by
        have := hM.2.2.1; rw [this, P1_eq]; unfold P0; rw [hcur, hcurx, ap_ap]; simp
      have hpr : (ap W.b (pivotOf alg.rule (sC alg i0 i1 c) 0) W.v).1 = ((c i0).pos.1 : ℤ) ∨
          (ap W.b (pivotOf alg.rule (sC alg i0 i1 c) 0) W.v).1 = ((c i1).pos.1 : ℤ) := by
        rcases hpiv with hp | hp <;> rw [hp]
        · left; rw [ap_zero, ← hc0]; rfl
        · right; rw [← hc1]; rfl
      have hd := hf.2.2
      unfold GridTwoRobotsGlobal.dist at hd
      intro i
      unfold Band at hb ⊢
      rcases hall i with h | h <;> rw [h] <;> rcases hpr with hp | hp <;> rw [hp] at hb <;> omega

end Pair

end MobilityMatters.Theorems.GridTwoRobotsStripDepth

#print axioms MobilityMatters.Theorems.GridTwoRobotsStripDepth.inv_step
#print axioms MobilityMatters.Theorems.GridTwoRobotsStripDepth.inv_entry
#print axioms MobilityMatters.Theorems.GridTwoRobotsStripDepth.cols_or_band
