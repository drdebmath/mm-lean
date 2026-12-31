module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesOneSidedMix

@[expose] public section

/-!
# Online exploration, variant `estimates`: runs of open cuts that begin or end at a door, at `ϑ = 2`: closed tours, and the offline bounds of a walk, for any length and any depth

Hub task #7605 (continues #7601, `EstimatesOneSidedMix`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

A cut is *open* if it is full, a pair or has three links (`ThreeOpen`).  A run of open cuts begins at a *door* if its first part has two ports and the run is entered at one fixed port of it.  This is what happens right behind a single link or an `into` cut;
`OneSidedMixLayout.before` and `after` exclude it.

## Results

**The closed-tour half of item (1)** (`doorRuns_tours`, `doorRuns_tours_mirror`): a run with a door at one end and a node at the other has round trips from both ends whose ratio is at most `oneSidedMixRatio = 2 - 1/(2 · 10^10)` against **every** closed offline tour that joins the ends.
The run may have any number of open cuts in any order, and its parts may be any `OneSidedMixGood` parts, so of any depth.  The constant depends on neither.  These are the fields `loop`, `pool`, `lr`, `pr` of `OneSidedMixPiece` for the run.

**The offline side of the walk half of item (1)** (`doorRuns_off`): for `N ≥ 2` open or `into` cuts, against the least-link bound `missLow`, a walk from the door to the node costs at least `missLow`; a closed tour that joins the ends at least `doorRunsJoin ≥ 0` more;
two closed tours, one from each end, at least `missLow - o` and at least `missLow + doorRunsJoin - 4 o`.  This has the form of the fields `off` and `low` of `OneSidedMixPiece`, with `κc = doorRunsJoin` and `κ = max (-o) (doorRunsJoin - 4 o)`.

**Not in this file.**
* The online side of the walk half of item (1): plans from the door to the node and back whose costs give the numbers `L`, `g` of `OneSidedMixInv`.  The walk half is in `EstimatesDoorWalks` (`doorWalks_run`, and `doorWalks_run_mirror` for the mirror image), but only for a run *behind a single link* of weight `o` before the door: that link gives the reserve that pays for the constants in `EstimatesDoorWalks`.  A run with no link before the door stays OPEN, as does the corresponding walk half for a run entered at a door behind an `into` cut.
* Item (2), runs with a door at both ends, and item (3), rows without `OneSidedMixLayout.before` and `after`.  Nothing is claimed about them, and no family that forces `2` is known.

## Why it works

*Offline* (`doorRuns_use`, `doorRuns_part`, `DoorRunsLayout.frame`).  `closed_row` asks for one port at both ends of a row.  So the row gets one more node before the door, with a single link of weight `o` to the door.  A closed tour of the run, with two passages of the new link, is a closed tour of
the longer row, and costs `2 o` more.  A round trip through the longer row may pay `2 o` times the ratio at the new cut, so nothing is lost (`doorRuns_against`).

*From the door* (`DoorRunsRow.circle`).  The robot walks through every part once.  If its way home begins at the port of entry, it walks through the part, goes on over the least link there, and will come home over the least link of the first port.  If the way home begins at the other port,
it uses one link twice: the least link at the port of entry if that costs at most `13/10 o`, else the least link at the other port.  At the node both states close.

*From the node* (`DoorRunsRow.reach`).  Now the last part has two ports, and one walk through it is enough only if the way home begins at the other port.  At a pair the next state is forced.  So the robot chooses the state at the last cut `j` that is no pair; there it may have to use two dear links,
which is `6/5 o` too much, and it has saved more than that at the first node.  If `j` is the first cut, the choice is free of charge there.

*Two closed tours, offline* (`doorRuns_split_ge`).  In the longer row the first cut has one link only.  If no cut is left out, each of the `N + 1` cuts costs `o` more than on a walk, and at most `N` parts fall apart.  If a cut is left out, at most `9/5 o` is saved there, and the parts on both sides of it
do not fall apart unless another cut is passed four times.  If the last cut is left out, there is only one such part; but then the first part cannot fall apart either.

## Program, not a Lean proof

Exact integers, minimax over all online strategies and all weights in `{ℓ, 2 ℓ}`, true offline optimum; cuts `9`, single links as parts `5`.  Worst ratios for a walk and for a closed tour.  One door, two or three open cuts: `1.313`, `1.115`.  Two doors, two open cuts (all 49 words of cuts and
parts): `1.185`, `1.103`; three open cuts (seven words): `1.258`, `1.117`; pairs only, up to five: `1.150`, `1.002`.  So for two doors the worst walk grows from two to three open cuts, `1.185` to `1.258`, and stays below the value `1.383` of the hub run `FFF` between two nodes (notes of #7605).  This is a computation on at most five cuts, with extreme weights and single links as parts only, not a proof.  Limits: extreme weights only, single links as parts.  Some longer words did not finish.  No theorem depends on the program.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) round trip from a door through a row, online | `DoorRunsRow.circle` | PROVED (hypotheses: `DoorRunsRow`, that is walks between the ports of every part both ways, a link at every port before a cut, cut payments `DoorRunsPay`; `p N = q N`) |
| (none) round trip to a last part with two ports, online | `DoorRunsRow.reach` | PROVED (hypotheses: `DoorRunsRow`; `p 0 = q 0`; all cuts `ThreeOpen`; cut `j` is no pair and all later cuts are pairs; cut `j` pays any two of its links, or for `j = 0` its two links) |
| (none) payments at the cuts against closed offline tours | `doorRuns_against` | PROVED (hypotheses: `MissFrame` with one weight `o`, ports inside the parts, `1999/1000 ≤ β`, `W i ≤ β X i`, `β C i`, `β D i + 9/8 o`, `K i ≤ 2 β` least links, and for `i ≠ 0` also `K i ≤ β` (one link from each port) `- 9/8 o`) |
| (none) one more node before a door, offline | `doorRuns_use`, `doorRuns_part`, `DoorRunsLayout.frame` | PROVED (hypotheses: `ClosedUse` and a number `n ≠ 0` of passages with the parity of the tour at the door; `ClosedPart`; `DoorRunsLayout` and ports inside the parts) |
| (none) item (1), closed tours from the door | `doorRuns_loop` | PROVED (hypotheses: `DoorRunsLayout`, which also allows `into` cuts; parts `OneSidedMixPiece` with `E = 9/8 o`) |
| (none) item (1), closed tours from the node | `doorRuns_pool` | PROVED (hypotheses: `DoorRunsLayout`; all cuts `ThreeOpen`; parts `OneSidedMixPiece` with `E = 9/8 o`) |
| (none) item (1), closed tours, both ends, and the mirror image | `doorRuns_tours`, `doorRuns_tours_mirror` | PROVED (hypotheses: `DoorRunsLayout`, that is `o > 0`, links in `[o, 2 (1 + 10^-10) o]`, disjoint parts, links only between neighbours at their ports, two ports at part `0`, one at part `N`; all cuts `ThreeOpen`; parts `i < N` `OneSidedMixGood`; part `N` a single node) |
| (none) two closed tours in a row that begins with a single link, offline | `doorRuns_split_ge` | PROVED (hypotheses: `MissFrame` with `N + 1 ≥ 3` cuts, one weight `o` and cap `9/5 o`; ports inside the parts; weights in their intervals; no link from `p 0` to `q 1`; `Z i ≤ X i`, `Z i ≤ C i`, `Z i - o ≤ D i`) |
| (none) the number `doorRunsJoin` is not negative | `doorRuns_join_nonneg` | PROVED (hypotheses: `-o ≤ κ i` for `i ≤ N`, `0 ≤ o`, `0 ≤ κ N`) |
| (none) item (1), offline bounds of the walk, of joined closed tours and of two closed tours | `doorRuns_off` | PROVED (hypotheses: `DoorRunsLayout`; `N ≥ 2`; `-o ≤ κ i`; parts `ClosedPart` with `Z i`, `Z i + max 0 (κ i)`, `Z i + κ i`) |
| (none) one cut on the way home, for payments known at this cut only | `DoorRunsWay.near`, `same`, `other`, `first`, `final`, `DoorRunsRow.way` | PROVED (hypotheses: `DoorRunsWay`, that is `DoorRunsRow` without `pay`; `i < N`; plans behind the cut; for `same` and `other` also `DoorRunsPays` at cut `i`; for `first` and `final` the links that are used, and their price) |
| (none) item (1), online plans and numbers of the walk, behind a single link | `EstimatesDoorWalks.doorWalks_run` | PROVED there |
| (none) item (1), numbers of the walk, without a link before the door | none | NOT STATED |
| (none) items (2) and (3) | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorRuns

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
open MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesMiddleParts
open MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesThreeRow
open MobilityMatters.Survey.OnlineExploration.EstimatesClosedTours
open MobilityMatters.Survey.OnlineExploration.EstimatesPortPlans
open MobilityMatters.Survey.OnlineExploration.EstimatesFullCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesRowLengths
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSided
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedNest
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedMix

/-! ## A round trip from a door -/

section Trip

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {W K : ℕ → (Sym2 V → ℝ) → ℝ} {o t θ H : ℝ} {i : ℕ} {a a' y y' e : V} {w : Sym2 V → ℝ}

/-- What the robot pays at a cut there and back, if `x` and `z` are the least links at the two ports before it: once each link, or twice one of them. -/
def DoorRunsPay (θ x z K : ℝ) : Prop := x + z ≤ K ∧ (x ≤ θ → 2 * x ≤ K) ∧ (θ < x → 2 * z ≤ K)

/-- **A row that may begin or end at a door**, online.  The first and the last part may have two ports.  `W i` is what a walk through part `i` costs, `K i` what cut `i` may cost there and back.  Every port before a cut has a link in it; nothing else is asked of the kinds of the cuts. -/
structure DoorRunsRow (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (W K : ℕ → (Sym2 V → ℝ) → ℝ) (θ : ℝ) : Prop where
  walk : ∀ i ≤ N, ∀ {a a'}, GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) (W i)
  mem : ∀ i ≤ N, ∀ x, (x = p i ∨ x = q i) → x ∈ B
  link : ∀ i < N, ∀ x, (x = p i ∨ x = q i) → ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y
  pay : ∀ i < N, ∀ w, GrowthOk G B lo hi w → ∀ {a a'}, GrowthPair p q i a a' → ∀ y y', (y = p (i + 1) ∨ y = q (i + 1)) → (y' = p (i + 1) ∨ y' = q (i + 1)) → G.Adj a y → G.Adj a' y' →
    (∀ v, (v = p (i + 1) ∨ v = q (i + 1)) → G.Adj a v → w s(a, y) ≤ w s(a, v)) → (∀ v, (v = p (i + 1) ∨ v = q (i + 1)) → G.Adj a' v → w s(a', y') ≤ w s(a', v)) →
    DoorRunsPay θ (w s(a, y)) (w s(a', y')) (K i w)

/-- The part of `DoorRunsRow` that does not speak of payments. -/
structure DoorRunsWay (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (W : ℕ → (Sym2 V → ℝ) → ℝ) : Prop where
  walk : ∀ i ≤ N, ∀ {a a'}, GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) (W i)
  mem : ∀ i ≤ N, ∀ x, (x = p i ∨ x = q i) → x ∈ B
  link : ∀ i < N, ∀ x, (x = p i ∨ x = q i) → ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y

/-- `K` covers what the robot pays at cut `i`, for the least links at both ports before it. -/
def DoorRunsPays (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (p q : ℕ → V) (K : (Sym2 V → ℝ) → ℝ) (θ : ℝ) (i : ℕ) : Prop :=
  ∀ w, GrowthOk G B lo hi w → ∀ {a a'}, GrowthPair p q i a a' → ∀ y y', (y = p (i + 1) ∨ y = q (i + 1)) → (y' = p (i + 1) ∨ y' = q (i + 1)) → G.Adj a y → G.Adj a' y' →
    (∀ v, (v = p (i + 1) ∨ v = q (i + 1)) → G.Adj a v → w s(a, y) ≤ w s(a, v)) → (∀ v, (v = p (i + 1) ∨ v = q (i + 1)) → G.Adj a' v → w s(a', y') ≤ w s(a', v)) →
    DoorRunsPay θ (w s(a, y)) (w s(a', y')) (K w)

theorem DoorRunsRow.way (R : DoorRunsRow G B lo hi N S p q W K θ) : DoorRunsWay G B lo hi N S p q W := ⟨R.walk, R.mem, R.link⟩

/-- What the parts and cuts from part `i` on cost there and back. -/
noncomputable def doorRunsRest (N : ℕ) (W K : ℕ → (Sym2 V → ℝ) → ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := ∑ j ∈ Finset.Ico i N, (W j w + K j w) + W N w

theorem doorRuns_rest_succ (hN : i < N) : doorRunsRest N W K i w = (W i w + K i w) + doorRunsRest N W K (i + 1) w := by
  unfold doorRunsRest; rw [Finset.sum_eq_sum_Ico_succ_bot hN]; ring

variable [DecidableEq V]

/-- **From the port `a` of part `i` to the end and home**, when the way home begins at the port `c` (`a` itself, or the other one). -/
def DoorRunsHome (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (W K : ℕ → (Sym2 V → ℝ) → ℝ) (e : V) (i : ℕ) (a c : V) : Prop :=
  ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ), GrowthPlan G B Kn c e U T →
    GrowthPlan G B Kn a e (U ∪ (Finset.Icc i N).biUnion S) fun w => T w + doorRunsRest N W K i w

section Way

variable (R : DoorRunsWay G B lo hi N S p q W)

include R

omit [DecidableEq V] in
theorem DoorRunsWay.near (hN : i < N) (h : a = p i ∨ a = q i) (ν : Sym2 V → ℝ) : ∃ y y', GrowthPair p q (i + 1) y y' ∧ BranchLink G B a y ∧ ∀ v, (v = p (i + 1) ∨ v = q (i + 1)) → G.Adj a v → ν s(a, y) ≤ ν s(a, v) := by
  obtain ⟨b, hb, hab⟩ := R.link i hN a h
  obtain ⟨y, y', h1, h2, h3⟩ := MissRow.near (G := G) hb hab ν
  refine ⟨y, y', h1, ⟨h2, R.mem i hN.le a h, R.mem _ hN y h1.left⟩, fun v hv hav => ?_⟩
  rcases miss_port h1 hv with rfl | rfl
  exacts [le_rfl, h3 hav]

omit R [DecidableEq V] in
/-- Home over one link. -/
theorem doorRuns_back {Kn : (Sym2 V → ℝ) → Prop} {U : Finset V} {T : (Sym2 V → ℝ) → ℝ} (h : BranchLink G B a y) (P : GrowthPlan G B Kn a e U T) : GrowthPlan G B Kn y e U fun w => w s(a, y) + T w := by
  refine growth_cross ⟨h.1.symm, h.2.2, h.2.1⟩ fun _ => P.mono (fun _ h => h.1) subset_rfl fun w _ => ?_
  rw [Sym2.eq_swap (a := y)]; linarith

/-- **One cut, when the way home begins at the port of entry**: the robot walks through the part, goes on over the least link there, and will come home over the least link at the port of entry. -/
theorem DoorRunsWay.same (hN : i < N) (P₀ : DoorRunsPays G B lo hi p q (K i) θ i) (F : ∀ {a a'}, GrowthPair p q (i + 1) a a' → DoorRunsHome G B lo hi N S W K e (i + 1) a a ∧ DoorRunsHome G B lo hi N S W K e (i + 1) a a')
    (h : GrowthPair p q i a a') : DoorRunsHome G B lo hi N S W K e i a a := by
  intro Kn hK U T P
  refine growth_look (R.mem i hN.le a h.left) fun ν => ?_
  obtain ⟨y, y', hy, lay, near⟩ := R.near hN h.left ν
  refine ((R.walk i hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
  obtain ⟨z, z', hz, laz, near'⟩ := R.near hN h.right ν₁
  refine growth_cross laz fun ν₂ => ?_
  have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, z ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
  have home := doorRuns_back lay (P.mono hm subset_rfl fun _ _ => le_rfl)
  have go : GrowthPlan G B (fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, z ∈ e → w e = ν₂ e) z e (U ∪ (Finset.Icc (i + 1) N).biUnion S)
      fun w => (w s(a, y) + T w) + doorRunsRest N W K (i + 1) w := by
    rcases miss_port hz hy.left with rfl | rfl
    · exact (F hz).1 _ (fun w hw => hK w (hm w hw)) U _ home
    · exact (F hz).2 _ (fun w hw => hK w (hm w hw)) U _ home
  refine go.mono (fun _ h => h) subset_rfl fun w hw => ?_
  obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
  have := (P₀ w (hK w hw) h y z hy.left hz.left lay.1 laz.1 (fun v hv hav => by rw [hν _ (Sym2.mem_mk_left a y), hν _ (Sym2.mem_mk_left a v)]; exact near v hv hav)
    fun v hv hav => by rw [hν₁ _ (Sym2.mem_mk_left a' z), hν₁ _ (Sym2.mem_mk_left a' v)]; exact near' v hv hav).1
  rw [doorRuns_rest_succ hN]; linarith

/-- **One cut, when the way home begins at the other port**: the robot uses one link twice.  If the least link at the port of entry is at most `θ`, this is the link, and the part is left for the way home; otherwise the robot walks through the part first. -/
theorem DoorRunsWay.other (hN : i < N) (P₀ : DoorRunsPays G B lo hi p q (K i) θ i) (F : ∀ {a a'}, GrowthPair p q (i + 1) a a' → DoorRunsHome G B lo hi N S W K e (i + 1) a a)
    (h : GrowthPair p q i a a') : DoorRunsHome G B lo hi N S W K e i a a' := by
  intro Kn hK U T P
  refine growth_look (R.mem i hN.le a h.left) fun ν => ?_
  obtain ⟨y, y', hy, lay, near⟩ := R.near hN h.left ν
  have pay : ∀ w, Kn w → (∀ e, a ∈ e → w e = ν e) → w s(a, y) ≤ θ → 2 * w s(a, y) ≤ K i w := fun w hw hν => by
    obtain ⟨z, z', hz, laz, near'⟩ := R.near hN h.right w
    exact (P₀ w (hK w hw) h y z hy.left hz.left lay.1 laz.1 (fun v hv hav => by rw [hν _ (Sym2.mem_mk_left a y), hν _ (Sym2.mem_mk_left a v)]; exact near v hv hav) near').2.1
  by_cases hx : ν s(a, y) ≤ θ
  · refine growth_cross lay fun ν₂ => ?_
    have home := doorRuns_back lay (((R.walk i hN.le h).mono (Kn' := fun w => (Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, y ∈ e → w e = ν₂ e) (fun w hw => hK w hw.1.1) subset_rfl fun _ _ => le_rfl).seq (U := U ∪ S i) (U₂ := U) (C := fun w => W i w + T w)
      (fun _ => P.mono (fun _ h => h.1.1.1) subset_rfl fun w _ => by linarith) fun v hv => (Finset.mem_union.1 hv).symm)
    refine (F hy _ (fun w hw => hK w hw.1.1) (U ∪ S i) _ home).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
    obtain ⟨⟨hw, hν⟩, -⟩ := hw
    have := pay w hw hν (by rw [hν _ (Sym2.mem_mk_left a y)]; exact hx)
    rw [doorRuns_rest_succ hN]; linarith
  · refine ((R.walk i hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    obtain ⟨z, z', hz, laz, near'⟩ := R.near hN h.right ν₁
    refine growth_cross laz fun ν₂ => ?_
    refine (F hz _ (fun w hw => hK w hw.1.1.1) U _ (doorRuns_back laz (P.mono (fun _ h => h.1.1.1) subset_rfl fun _ _ => le_rfl))).mono (fun _ h => h) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
    have := (P₀ w (hK w hw) h y z hy.left hz.left lay.1 laz.1 (fun v hv hav => by rw [hν _ (Sym2.mem_mk_left a y), hν _ (Sym2.mem_mk_left a v)]; exact near v hv hav)
      fun v hv hav => by rw [hν₁ _ (Sym2.mem_mk_left a' z), hν₁ _ (Sym2.mem_mk_left a' v)]; exact near' v hv hav).2.2 (by rw [hν _ (Sym2.mem_mk_left a y)]; exact not_le.1 hx)
    rw [doorRuns_rest_succ hN]; linarith

end Way

variable (R : DoorRunsRow G B lo hi N S p q W K θ)

include R

omit [DecidableEq V] in
theorem DoorRunsRow.near (hN : i < N) (h : a = p i ∨ a = q i) (ν : Sym2 V → ℝ) : ∃ y y', GrowthPair p q (i + 1) y y' ∧ BranchLink G B a y ∧ ∀ v, (v = p (i + 1) ∨ v = q (i + 1)) → G.Adj a v → ν s(a, y) ≤ ν s(a, v) :=
  R.way.near hN h ν

/-- **One cut, when the way home begins at the port of entry**: the robot walks through the part, goes on over the least link there, and will come home over the least link at the port of entry. -/
theorem DoorRunsRow.same (hN : i < N) (F : ∀ {a a'}, GrowthPair p q (i + 1) a a' → DoorRunsHome G B lo hi N S W K e (i + 1) a a ∧ DoorRunsHome G B lo hi N S W K e (i + 1) a a')
    (h : GrowthPair p q i a a') : DoorRunsHome G B lo hi N S W K e i a a :=
  R.way.same hN (R.pay i hN) F h

/-- **One cut, when the way home begins at the other port**: the robot uses one link twice.  If the least link at the port of entry is at most `θ`, this is the link, and the part is left for the way home; otherwise the robot walks through the part first. -/
theorem DoorRunsRow.other (hN : i < N) (F : ∀ {a a'}, GrowthPair p q (i + 1) a a' → DoorRunsHome G B lo hi N S W K e (i + 1) a a)
    (h : GrowthPair p q i a a') : DoorRunsHome G B lo hi N S W K e i a a' :=
  R.way.other hN (R.pay i hN) F h

theorem DoorRunsRow.turn (l : p N = q N) (e : V) : ∀ d i, i + d = N → ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K e i a a ∧ DoorRunsHome G B lo hi N S W K e i a a'
  | 0, i, hd, a, a', h => by
    obtain rfl : i = N := by omega
    obtain rfl : a = a' := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact l; exact l.symm]
    have : DoorRunsHome G B lo hi i S W K e i a a := fun Kn hK U T P =>
      (((R.walk i le_rfl h).mono hK subset_rfl fun _ _ => le_rfl).seq (U := U ∪ S i) (U₂ := U) (C := fun w => T w + W i w) (fun _ => P.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith)
        fun v hv => (Finset.mem_union.1 hv).symm).mono (fun _ h => h) (by simp) fun w _ => by simp [doorRunsRest]
    exact ⟨this, this⟩
  | d + 1, i, hd, a, a', h =>
    have F := fun {a a'} (h : GrowthPair p q (i + 1) a a') => DoorRunsRow.turn l e d (i + 1) (by omega) h
    ⟨R.same (by omega) F h, R.other (by omega) (fun h => (F h).1) h⟩

/-- **A round trip from a door through a row**, for any number of parts: every part is walked through once. -/
theorem DoorRunsRow.circle (l : p N = q N) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => ∑ j ∈ Finset.range (N + 1), W j w + ∑ j ∈ Finset.range N, K j w := by
  have st : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) ∅ fun _ => 0 := growth_stay (R.mem 0 (Nat.zero_le _) _ (Or.inl rfl)) (by simp) fun _ _ => le_rfl
  refine ((R.turn l (p 0) N 0 (by omega) (Or.inl ⟨rfl, rfl⟩)).1 _ (fun _ h => h) ∅ _ st).mono (fun _ h => h) (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => ?_
  simp only [doorRunsRest, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib]
  linarith

end Trip

/-! ## Against closed offline tours -/

section Against

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {H' o β : ℝ}
  {X C D : ℕ → (Sym2 V → ℝ) → ℝ} {W K : ℕ → ℝ} {w : Sym2 V → ℝ} {i : ℕ}

/-- **Round trips against closed offline tours, for any payments `K i` at the cuts**: `K i` is at most `β` times twice the least link and, behind a part with two ports, at most `β` times one link from each port, less `9/8 o`.
This is `oneSidedMix_against_aux` from `EstimatesOneSidedMix`; `oneSidedMix_against` is its case `K = oneSidedMixCut`, where the first cut is charged like the others, which is `6/5 o` too much for a pendant link. -/
theorem doorRuns_against (F : MissFrame G lo N S p q H (fun _ => o) k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (β1 : 1999 / 1000 ≤ β)
    (h : ∀ i ≤ N, W i ≤ β * X i w ∧ W i ≤ β * C i w ∧ W i ≤ β * D i w + 9 / 8 * o) (K1 : ∀ i < N, K i ≤ β * (2 * missCut G p q H' (fun _ => o) i w))
    (K2 : ∀ i < N, i ≠ 0 → K i ≤ β * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - 9 / 8 * o) :
    ∑ j ∈ Finset.range (N + 1), W j + ∑ j ∈ Finset.range N, K j ≤ β * closedRound G N p q H' (fun _ => o) X C D w :=
  oneSidedMix_against_aux F hm hw β1 h K1 K2

end Against

/-! ## A node before the door -/

section Before

variable {V : Type} {α : Type}

/-- `f` on the pairs of old nodes, `d` on the pairs with the new node `none`. -/
noncomputable def doorRunsUp (d : α) (f : Sym2 V → α) : Sym2 (Option V) → α := by
  classical exact fun e => if h : ∃ e', Sym2.map some e' = e then f h.choose else d

@[simp] theorem doorRuns_up_some (d : α) (f : Sym2 V → α) (x y : V) : doorRunsUp d f s(some x, some y) = f s(x, y) := by
  have h : ∃ e', Sym2.map some e' = s(some x, some y) := ⟨s(x, y), rfl⟩
  unfold doorRunsUp
  rw [dite_eq_left h]
  exact congrArg f (Sym2.map.injective (Option.some_injective V) h.choose_spec)

@[simp] theorem doorRuns_up_none (d : α) (f : Sym2 V → α) (x : Option V) : doorRunsUp d f s(none, x) = d := by
  unfold doorRunsUp
  refine dite_eq_right ?_
  rintro ⟨e, he⟩
  induction e with | _ a b => simp at he

@[simp] theorem doorRuns_up_none' (d : α) (f : Sym2 V → α) (x : Option V) : doorRunsUp d f s(x, none) = d := by rw [Sym2.eq_swap, doorRuns_up_none]

/-- The graph with a new node that has one link, to `c`. -/
def doorRunsGraph (G : SimpleGraph V) (c : V) : SimpleGraph (Option V) where
  Adj x y := (∃ a b, x = some a ∧ y = some b ∧ G.Adj a b) ∨ (x = none ∧ y = some c) ∨ (x = some c ∧ y = none)
  symm := ⟨fun x y h => by
    rcases h with ⟨a, b, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨b, a, h2, h1, h3.symm⟩, Or.inr (Or.inr ⟨h2, h1⟩), Or.inr (Or.inl ⟨h2, h1⟩)]⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨a, b, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, Option.some_inj] at h2; subst h2; exact G.loopless.irrefl _ h3
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2⟩

variable {G : SimpleGraph V} {c x y : V}

@[simp] theorem doorRuns_adj : (doorRunsGraph G c).Adj (some x) (some y) ↔ G.Adj x y := by simp [doorRunsGraph]
@[simp] theorem doorRuns_adj_none : (doorRunsGraph G c).Adj none (some y) ↔ y = c := by simp [doorRunsGraph]
@[simp] theorem doorRuns_adj_none' : (doorRunsGraph G c).Adj (some y) none ↔ y = c := by simp [doorRunsGraph]

/-- The parts, with the new node as the first one. -/
def doorRunsParts (S : ℕ → Finset V) : ℕ → Finset (Option V)
  | 0 => {none}
  | i + 1 => (S i).map Function.Embedding.some

/-- The ports, with the new node before them. -/
def doorRunsPort (p : ℕ → V) : ℕ → Option V
  | 0 => none
  | i + 1 => some (p i)

/-- The kinds of the cuts: the new cut is one link into the first part. -/
def doorRunsKind (k : ℕ → MissKind) : ℕ → MissKind
  | 0 => .into
  | i + 1 => k i

/-- The passages of a tour that also visits the new node, `n` times over its link. -/
noncomputable def doorRunsUse (c : V) (n : ℕ) (μ : Sym2 V → ℕ) : Sym2 (Option V) → ℕ := by
  classical exact fun e => if e = s(none, some c) then n else doorRunsUp 0 μ e

variable {μ : Sym2 V → ℕ} {n : ℕ} {T : Finset V} {w lo hi : Sym2 V → ℝ} {o : ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V}

@[simp] theorem doorRuns_use_some : doorRunsUse c n μ s(some x, some y) = μ s(x, y) := by simp [doorRunsUse]
@[simp] theorem doorRuns_use_door : doorRunsUse c n μ s(none, some c) = n := by simp [doorRunsUse]
theorem doorRuns_use_off (h : y ≠ c) : doorRunsUse c n μ s(none, some y) = 0 := by simp [doorRunsUse, h]
@[simp] theorem doorRuns_use_none : doorRunsUse c n μ s(none, none) = 0 := by simp [doorRunsUse]

variable [DecidableEq V]

theorem doorRuns_use_ite (y : V) : doorRunsUse c n μ s(none, some y) = if y = c then n else 0 := by
  split_ifs with h
  · subst h; simp
  · exact doorRuns_use_off h

theorem doorRuns_nodes : growthNodes (N + 1) (doorRunsParts S) = insert none ((growthNodes N S).map Function.Embedding.some) := by
  ext v
  rw [closed_nodes, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | zero => exact Or.inl (Finset.mem_singleton.1 h)
    | succ i =>
      obtain ⟨u, hu, e⟩ := Finset.mem_map.1 h
      exact Or.inr ⟨u, closed_nodes.2 ⟨i, by omega, hu⟩, e⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨0, Nat.zero_le _, by simp [doorRunsParts]⟩
    · obtain ⟨i, hi, h⟩ := closed_nodes.1 hu
      exact ⟨i + 1, by omega, Finset.mem_map_of_mem _ h⟩

theorem doorRuns_deg_none (hc : c ∈ T) : closedDeg (insert none (T.map Function.Embedding.some)) (doorRunsUse c n μ) none = n := by
  unfold closedDeg
  rw [Finset.sum_insert (by simp), Finset.sum_map]
  simp only [Function.Embedding.some_apply, doorRuns_use_none, doorRuns_use_ite]
  rw [Finset.sum_ite_eq' T c, ite_eq_left hc, zero_add]

theorem doorRuns_deg_some (x : V) : closedDeg (insert none (T.map Function.Embedding.some)) (doorRunsUse c n μ) (some x) = (if x = c then n else 0) + closedDeg T μ x := by
  unfold closedDeg
  rw [Finset.sum_insert (by simp), Finset.sum_map]
  simp only [Function.Embedding.some_apply, doorRuns_use_some]
  rw [Sym2.eq_swap, doorRuns_use_ite]

theorem doorRuns_cost (hc : c ∈ T) : closedCost (insert none (T.map Function.Embedding.some)) (doorRunsUse c n μ) (doorRunsUp o w) = closedCost T μ w + n * o := by
  have e : ∀ x : V, doorRunsUse c n μ s(some x, none) = if x = c then n else 0 := fun x => by rw [Sym2.eq_swap, doorRuns_use_ite]
  unfold closedCost
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [Finset.sum_insert (show none ∉ T.map Function.Embedding.some by simp), Finset.sum_map, Function.Embedding.some_apply, doorRuns_use_none, doorRuns_use_some, doorRuns_use_ite, e, doorRuns_up_none, doorRuns_up_none', doorRuns_up_some,
    Finset.sum_add_distrib]
  simp only [Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left hc]
  ring

/-- **A tour of the row and `n` passages of the new link are a tour of the longer row.** -/
theorem doorRuns_use {b : V} (hc : c ∈ T) (n0 : n ≠ 0) (U : ClosedUse G T c b μ) (e : c ≠ b → (Even n ↔ Even (closedDeg T μ c))) (e' : c = b → Even n) :
    ClosedUse (doorRunsGraph G c) (insert none (T.map Function.Embedding.some)) none (some b) (doorRunsUse c n μ) ∧
      (ClosedJoin T c b μ → ClosedJoin (insert none (T.map Function.Embedding.some)) none (some b) (doorRunsUse c n μ)) := by
  have down : ∀ A ⊆ insert none (T.map Function.Embedding.some), ClosedOff (doorRunsUse c n μ) (insert none (T.map Function.Embedding.some)) A →
      (∃ A' ⊆ T, (∀ v, v ∈ A' ↔ some v ∈ A) ∧ ClosedOff μ T A') ∧ (none ∈ A ↔ some c ∈ A) := fun A hA hO => by
    refine ⟨⟨T.filter fun v => some v ∈ A, Finset.filter_subset _ _, fun v => ?_, fun x hx y hy hn => ?_⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨by simpa using hA h, h⟩⟩
    · have := hO (some x) (Finset.mem_filter.1 hx).2 (some y) (by simpa using hy) fun h => hn (Finset.mem_filter.2 ⟨hy, h⟩)
      simpa using this
    · exact fun h => by_contra fun hn => n0 (by simpa using hO none h (some c) (by simpa using hc) hn)
    · refine fun h => by_contra fun hn => n0 ?_
      have := hO (some c) h none (by simp) hn
      rwa [Sym2.eq_swap, doorRuns_use_door] at this
  refine ⟨⟨fun x hx y hy h => ?_, fun v hv h1 h2 => ?_, fun A hA hne hO => ?_⟩, fun J A hA hO h => ?_⟩
  · cases x with
    | none =>
      cases y with
      | none => exact absurd doorRuns_use_none h
      | some y => exact doorRuns_adj_none.2 (by_contra fun hn => h (doorRuns_use_off hn))
    | some x =>
      cases y with
      | none => exact doorRuns_adj_none'.2 (by_contra fun hn => h (by rw [Sym2.eq_swap]; exact doorRuns_use_off hn))
      | some y => exact doorRuns_adj.2 (U.link x (by simpa using hx) y (by simpa using hy) (by simpa using h))
  · cases v with
    | none => exact absurd rfl h1
    | some v =>
      have hb : v ≠ b := fun h => h2 (h ▸ rfl)
      rw [doorRuns_deg_some]
      by_cases hvc : v = c
      · subst hvc
        rw [ite_eq_left rfl, Nat.even_add]
        exact e hb
      · rw [ite_eq_right hvc, zero_add]
        exact U.even v (by simpa using hv) hvc hb
  · obtain ⟨⟨A', a1, a2, a3⟩, a4⟩ := down A hA hO
    by_cases h0 : none ∈ A
    · exact Or.inl h0
    · obtain ⟨v, hv⟩ := hne
      cases v with
      | none => exact absurd hv h0
      | some v =>
        rcases U.cov A' a1 ⟨v, (a2 v).2 hv⟩ a3 with h | h
        exacts [Or.inl (a4.2 ((a2 c).1 h)), Or.inr ((a2 b).1 h)]
  · obtain ⟨⟨A', a1, a2, a3⟩, a4⟩ := down A hA hO
    exact (a2 b).1 (J A' a1 a3 ((a2 c).2 (a4.1 h)))

/-- The weights keep their intervals. -/
theorem doorRuns_ok (hw : GrowthOk G T lo hi w) : GrowthOk (doorRunsGraph G c) (insert none (T.map Function.Embedding.some)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := fun x y h => by
  obtain ⟨h1, h2, h3⟩ := h
  cases x with
  | none => simp
  | some x =>
    cases y with
    | none => simp
    | some y => simpa using hw x y ⟨doorRuns_adj.1 h1, by simpa using h2, by simpa using h3⟩

omit [DecidableEq V] in
/-- The weights of the old links. -/
def doorRunsDown (w : Sym2 (Option V) → α) : Sym2 V → α := fun e => w (Sym2.map some e)

omit [DecidableEq V] in
@[simp] theorem doorRuns_down (f : Sym2 V → α) (d : α) : doorRunsDown (doorRunsUp d f) = f := by
  funext e
  induction e with | _ a b => exact doorRuns_up_some d f a b

omit [DecidableEq V] in
/-- **A part stays a part in the longer row.** -/
theorem doorRuns_part {a b : V} {X C D : (Sym2 V → ℝ) → ℝ} (P : ClosedPart G lo hi T a b X C D) :
    ClosedPart (doorRunsGraph G c) (doorRunsUp o lo) (doorRunsUp o hi) (T.map Function.Embedding.some) (some a) (some b) (fun w => X (doorRunsDown w)) (fun w => C (doorRunsDown w)) (fun w => D (doorRunsDown w)) := by
  have ok : ∀ {w}, GrowthOk (doorRunsGraph G c) (T.map Function.Embedding.some) (doorRunsUp o lo) (doorRunsUp o hi) w → GrowthOk G T lo hi (doorRunsDown w) := fun {w} hw x y h => by
    have := hw (some x) (some y) ⟨doorRuns_adj.2 h.1, by simpa using h.2.1, by simpa using h.2.2⟩
    rwa [doorRuns_up_some, doorRuns_up_some] at this
  have mm : ∀ {x : V} {A : Finset V}, some x ∈ A.map Function.Embedding.some ↔ x ∈ A := by simp
  have deg : ∀ (μ : Sym2 (Option V) → ℕ) x, closedDeg (T.map Function.Embedding.some) μ (some x) = closedDeg T (doorRunsDown μ) x := fun μ x => by
    unfold closedDeg; rw [Finset.sum_map]; rfl
  have cost : ∀ (μ : Sym2 (Option V) → ℕ) w, closedCost (T.map Function.Embedding.some) μ w = closedCost T (doorRunsDown μ) (doorRunsDown w) := fun μ w => by
    unfold closedCost; simp only [Finset.sum_map]; rfl
  have off : ∀ {μ : Sym2 (Option V) → ℕ} {A}, ClosedOff (doorRunsDown μ) T A → ClosedOff μ (T.map Function.Embedding.some) (A.map Function.Embedding.some) := fun {μ A} h x hx y hy hn => by
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
    exact h x hx' y hy' fun h => hn (Finset.mem_map_of_mem _ h)
  have use : ∀ {μ : Sym2 (Option V) → ℕ}, ClosedUse (doorRunsGraph G c) (T.map Function.Embedding.some) (some a) (some b) μ → ClosedUse G T a b (doorRunsDown μ) := fun {μ} U =>
    ⟨fun x hx y hy h => doorRuns_adj.1 (U.link _ (mm.2 hx) _ (mm.2 hy) h), fun v hv h1 h2 => by rw [← deg]; exact U.even _ (mm.2 hv) (by simpa using h1) (by simpa using h2),
      fun A hA hne hO => (U.cov _ (Finset.map_subset_map.2 hA) (hne.map) (off hO)).imp mm.1 mm.1⟩
  refine ⟨mm.2 P.memp, mm.2 P.memq, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_⟩ <;> rw [cost] <;> rw [deg] at h
  · exact P.walk _ (ok hw) _ (use U) h
  · exact P.round _ (ok hw) _ (use U) h fun A hA hO hp => mm.1 (J _ (Finset.map_subset_map.2 hA) (off hO) (mm.2 hp))
  · exact P.split _ (ok hw) _ (use U) h

end Before

/-! ## Round trips from the door of a run -/

section Loop

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {i : ℕ} {a a' x y : V} {w : Sym2 V → ℝ}
  {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ}

/-- **The cuts of a run**: all links between neighbours have intervals inside `[o, 2 fullCutsBand o]`.  A cut has four links, a pair, three links, or all links end at one port behind it, in any order: then every port before a cut has a link. -/
structure DoorRunsCuts (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o : ℝ) (k : ℕ → MissKind) : Prop where
  pos : 0 < o
  cut : ∀ i < N, MissCut G p q i (k i)
  kind : ∀ i < N, ThreeOpen (k i) ∨ k i = .into
  low : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ lo s(x, y)
  high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o
  apart : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → Disjoint (S i) (S j)
  only : ∀ i j, i < j → j ≤ N → ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y → j = i + 1 ∧ (x = p i ∨ x = q i) ∧ (y = p j ∨ y = q j)

/-- **The layout of a run from a door to a node**: parts `0, …, N`; the first part has two ports, and the run is entered at `p 0` only; the last part has one port. -/
structure DoorRunsLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o : ℝ) (k : ℕ → MissKind) : Prop extends DoorRunsCuts G lo hi N S p q o k where
  door : p 0 ≠ q 0
  last : p N = q N

/-- **What a cut costs there and back**, if `x` and `z` are the least links at the two ports before it: both links, if one is at most `13/10 o` and the other is not; else twice the dearer one. -/
noncomputable def doorRunsCost (o x z : ℝ) : ℝ := if min x z ≤ 13 / 10 * o ∧ 13 / 10 * o < max x z then x + z else 2 * max x z

/-- The same for cut `i`. -/
noncomputable def doorRunsCut (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := doorRunsCost o (oneSidedMixPort G p q o i w (p i)) (oneSidedMixPort G p q o i w (q i))

theorem doorRuns_cost_symm (o x z : ℝ) : doorRunsCost o x z = doorRunsCost o z x := by unfold doorRunsCost; rw [min_comm, max_comm, add_comm]

theorem doorRuns_cost_pay (o x z : ℝ) : DoorRunsPay (13 / 10 * o) x z (doorRunsCost o x z) := by
  unfold DoorRunsPay doorRunsCost
  rcases le_total x z with h | h
  · rw [min_eq_left h, max_eq_right h]
    split_ifs with c
    · exact ⟨le_rfl, fun _ => by linarith, fun h' => by linarith [c.1]⟩
    · exact ⟨by linarith, fun _ => by linarith, fun _ => le_rfl⟩
  · rw [min_eq_right h, max_eq_left h]
    split_ifs with c
    · exact ⟨le_rfl, fun h' => by linarith [c.2], fun _ => by linarith⟩
    · exact ⟨by linarith, fun _ => le_rfl, fun _ => by linarith⟩

/-- The two bounds that `doorRuns_against` asks for. -/
theorem doorRuns_cost_le {x z m β : ℝ} (o0 : 0 < o) (β1 : 1999 / 1000 ≤ β) (hx : o ≤ x) (hz : o ≤ z) (hx' : x ≤ 201 / 100 * o) (hz' : z ≤ 201 / 100 * o) (hm : min (min x z) (9 / 5 * o) ≤ m) :
    doorRunsCost o x z ≤ β * (2 * m) ∧ doorRunsCost o x z ≤ β * (x + z) - 9 / 8 * o := by
  have b1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ x + z)
  have m0 : o ≤ m := le_trans (le_min (le_min hx hz) (by linarith)) hm
  have b2 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ 2 * m)
  unfold doorRunsCost
  rcases le_total x z with h | h
  · rw [min_eq_left h] at hm ⊢
    rw [max_eq_right h]
    rcases min_choice x (9 / 5 * o) with e | e <;> rw [e] at hm <;> split_ifs with c <;> (try rw [not_and_or, not_le, not_lt] at c) <;> (try rcases c with c | c) <;> constructor <;> linarith
  · rw [min_eq_right h] at hm ⊢
    rw [max_eq_left h]
    rcases min_choice z (9 / 5 * o) with e | e <;> rw [e] at hm <;> split_ifs with c <;> (try rw [not_and_or, not_le, not_lt] at c) <;> (try rcases c with c | c) <;> constructor <;> linarith

variable (X : DoorRunsCuts G lo hi N S p q o k)

include X

omit [DecidableEq V] in
theorem DoorRunsCuts.link (hN : i < N) (hx : x = p i ∨ x = q i) : ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y := by
  have c := X.cut i hN
  rcases X.kind i hN with (h | h | h) | h <;> rw [h] at c
  · exact ⟨_, Or.inl rfl, c _ _ hx (Or.inl rfl)⟩
  · obtain ⟨a, a', b, b', h1, h2, h3, h4, -⟩ := c
    rcases miss_port h1 hx with rfl | rfl
    exacts [⟨b, h2.left, h3⟩, ⟨b', h2.right, h4⟩]
  · obtain ⟨a, a', b, b', h1, h2, h3, -, h4, -⟩ := c
    rcases miss_port h1 hx with rfl | rfl
    exacts [⟨b, h2.left, h3⟩, ⟨b, h2.left, h4⟩]
  · obtain ⟨b, b', h1, h2⟩ := c
    exact ⟨b, h1.left, (h2 x hx).1⟩

/-- The links of a cut in the intervals. -/
theorem DoorRunsCuts.range (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hB : growthNodes N S ⊆ B) (hw : GrowthOk G B lo hi w) (hN : i < N) (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) (h : G.Adj x y) :
    o ≤ w s(x, y) ∧ w s(x, y) ≤ 201 / 100 * o := by
  have m1 : x ∈ B := hB (growth_sub hN.le S (by rcases hx with rfl | rfl; exacts [(hm i hN.le).1, (hm i hN.le).2]))
  have m2 : y ∈ B := hB (growth_sub hN S (by rcases hy with rfl | rfl; exacts [(hm _ hN).1, (hm _ hN).2]))
  have := hw x y ⟨h, m1, m2⟩
  have o0 := X.pos
  exact ⟨(X.low i hN x y hx hy h).trans this.1, (this.2.trans (X.high i hN x y hx hy h)).trans (by unfold fullCutsBand; linarith)⟩

omit [DecidableEq V] X in
theorem doorRuns_port_link (hy : y = p (i + 1) ∨ y = q (i + 1)) (h : G.Adj x y) : oneSidedMixPort G p q o i w x ≤ w s(x, y) := by
  rw [← missWeight_adj (m := 4 * o) (w := w) h]
  rcases hy with rfl | rfl
  exacts [min_le_left _ _, min_le_right _ _]

theorem DoorRunsCuts.port (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hB : growthNodes N S ⊆ B) (hw : GrowthOk G B lo hi w) (hN : i < N) (hx : x = p i ∨ x = q i) :
    (o ≤ oneSidedMixPort G p q o i w x ∧ oneSidedMixPort G p q o i w x ≤ 201 / 100 * o) ∧
      ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → (∀ v, (v = p (i + 1) ∨ v = q (i + 1)) → G.Adj x v → w s(x, y) ≤ w s(x, v)) → oneSidedMixPort G p q o i w x = w s(x, y) := by
  have o0 := X.pos
  obtain ⟨y, hy, hxy⟩ := X.link hN hx
  refine ⟨⟨oneSidedMix_port_ge (fun y hy h => (X.range hm hB hw hN hx hy h).1) (by linarith), (doorRuns_port_link hy hxy).trans (X.range hm hB hw hN hx hy hxy).2⟩, fun y hy h near => le_antisymm (doorRuns_port_link hy h) (oneSidedMix_port_ge near ?_)⟩
  linarith [(X.range hm hB hw hN hx hy h).2]

omit [DecidableEq V] X in
/-- What a cut counts offline: its least link, or at least `9/5 o`. -/
theorem doorRuns_miss (o0 : 0 < o) : min (min (oneSidedMixPort G p q o i w (p i)) (oneSidedMixPort G p q o i w (q i))) (9 / 5 * o) ≤ missCut G p q (9 / 5 * o) (fun _ => o) i w := by
  have key : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → min (min (oneSidedMixPort G p q o i w (p i)) (oneSidedMixPort G p q o i w (q i))) (9 / 5 * o) ≤ missWeight G (2 * o) w s(x, y) := fun x y hx hy => by
    by_cases h : G.Adj x y
    · rw [missWeight_adj h]
      refine (min_le_left _ _).trans (le_trans ?_ (doorRuns_port_link (o := o) hy h))
      rcases hx with rfl | rfl
      exacts [min_le_left _ _, min_le_right _ _]
    · rw [missWeight_not h]; exact (min_le_right _ _).trans (by linarith)
  unfold missCut firstCut growthCut mixedCap
  exact le_min (le_min (le_min (key _ _ (Or.inl rfl) (Or.inl rfl)) (key _ _ (Or.inl rfl) (Or.inr rfl))) (le_min (key _ _ (Or.inr rfl) (Or.inl rfl)) (key _ _ (Or.inr rfl) (Or.inr rfl))))
    (le_min (min_le_right _ _) ((min_le_right _ _).trans (by linarith)))

/-- The row for the online plan. -/
theorem DoorRunsCuts.row {W : ℕ → (Sym2 V → ℝ) → ℝ} (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hB : growthNodes N S ⊆ B) (hW : ∀ i ≤ N, ∀ {a a'}, GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) (W i)) :
    DoorRunsRow G B lo hi N S p q W (doorRunsCut G p q o) (13 / 10 * o) := by
  refine ⟨hW, fun i hi x hx => hB (growth_sub hi S (by rcases hx with rfl | rfl; exacts [(hm i hi).1, (hm i hi).2])), fun i hi x hx => X.link hi hx, fun i hi w hw a a' h y y' hy hy' h1 h2 n1 n2 => ?_⟩
  rw [← (X.port hm hB hw hi h.left).2 y hy h1 n1, ← (X.port hm hB hw hi h.right).2 y' hy' h2 n2]
  unfold doorRunsCut
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact doorRuns_cost_pay _ _ _
  · rw [doorRuns_cost_symm]; exact doorRuns_cost_pay _ _ _

end Loop

section LoopDoor

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {i : ℕ} {a a' x y : V} {w : Sym2 V → ℝ}
  {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ}

variable (X : DoorRunsLayout G lo hi N S p q o k)

include X

omit [DecidableEq V] in
/-- The longer row, with the new node before the door. -/
theorem DoorRunsLayout.frame (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) :
    MissFrame (doorRunsGraph G (p 0)) (doorRunsUp o lo) (N + 1) (doorRunsParts S) (doorRunsPort p) (doorRunsPort q) (fun _ => o) (fun _ => o) (doorRunsKind k) (9 / 5 * o) := by
  have o0 := X.pos
  have sm : ∀ {x : V} {i}, some x = doorRunsPort p (i + 1) ∨ some x = doorRunsPort q (i + 1) ↔ x = p i ∨ x = q i := fun {x i} => by simp [doorRunsPort]
  have adj : ∀ {x y}, (doorRunsGraph G (p 0)).Adj (some x) (some y) ↔ G.Adj x y := doorRuns_adj
  have pr : ∀ {i a a'}, GrowthPair p q i a a' → GrowthPair (doorRunsPort p) (doorRunsPort q) (i + 1) (some a) (some a') := fun h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  have old : ∀ {i} {x : Option V}, (x = doorRunsPort p (i + 1) ∨ x = doorRunsPort q (i + 1)) → ∃ u, x = some u ∧ (u = p i ∨ u = q i) := fun h => by
    rcases h with rfl | rfl
    exacts [⟨_, rfl, Or.inl rfl⟩, ⟨_, rfl, Or.inr rfl⟩]
  refine ⟨Nat.succ_pos N, rfl, congrArg some X.last, fun _ _ => o0, fun i hi => ?_, fun i hi x y hx hy h => ?_, fun i hi j hj hij => ?_, fun i j hij hj x hx y hy h => ?_, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => le_rfl⟩
  · cases i with
    | zero =>
      refine ⟨some (p 0), some (q 0), Or.inl ⟨rfl, rfl⟩, fun x hx => ?_⟩
      obtain rfl : x = none := by rcases hx with h | h <;> exact h
      exact ⟨doorRuns_adj_none.2 rfl, fun h => X.door (doorRuns_adj_none.1 h).symm⟩
    | succ i =>
      have c := X.cut i (by omega)
      show MissCut _ _ _ (i + 1) (k i)
      cases e : k i <;> rw [e] at c
      · intro x y hx hy
        obtain ⟨u, rfl, hu⟩ := old hx
        obtain ⟨v, rfl, hv⟩ := old hy
        exact adj.2 (c u v hu hv)
      · obtain ⟨a, a', b, b', h1, h2, h3⟩ := c
        exact ⟨_, _, _, _, pr h1, pr h2, by simpa only [adj] using h3⟩
      · obtain ⟨b, b', h1, h2⟩ := c
        refine ⟨_, _, pr h1, fun x hx => ?_⟩
        obtain ⟨u, rfl, hu⟩ := old hx
        simpa only [adj] using h2 u hu
      · obtain ⟨b, b', h1, h2⟩ := c
        refine ⟨_, _, pr h1, fun x hx => ?_⟩
        obtain ⟨u, rfl, hu⟩ := old hx
        simpa only [adj] using h2 u hu
      · obtain ⟨a, a', b, b', h1, h2, h3⟩ := c
        exact ⟨_, _, _, _, pr h1, pr h2, by simpa only [adj] using h3⟩
      · obtain ⟨a, a', b, b', h1, h2, h3⟩ := c
        exact ⟨_, _, _, _, pr h1, pr h2, by simpa only [adj] using h3⟩
  · cases i with
    | zero =>
      obtain rfl : x = none := by rcases hx with h | h <;> exact h
      simp
    | succ i =>
      obtain ⟨u, rfl, hu⟩ := old hx
      obtain ⟨v, rfl, hv⟩ := old hy
      rw [doorRuns_up_some]
      exact X.low i (by omega) u v hu hv (adj.1 h)
  · cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j => simp [doorRunsParts]
    | succ i =>
      cases j with
      | zero => simp [doorRunsParts]
      | succ j => exact (Finset.disjoint_map _).2 (X.apart i (by omega) j (by omega) (by omega))
  · cases j with
    | zero => omega
    | succ j =>
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
      cases i with
      | zero =>
        obtain rfl : x = none := Finset.mem_singleton.1 hx
        have hv' : v = p 0 := doorRuns_adj_none.1 h
        have : j = 0 := by_contra fun h0 => Finset.disjoint_left.1 (X.apart j (by omega) 0 (Nat.zero_le _) h0) hv (hv' ▸ (hm 0 (Nat.zero_le _)).1)
        subst this
        exact ⟨rfl, Or.inl rfl, Or.inl (congrArg some hv')⟩
      | succ i =>
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨h1, h2, h3⟩ := X.only i j (by omega) (by omega) u hu v hv (adj.1 h)
        exact ⟨by omega, sm.2 h2, sm.2 h3⟩

omit [DecidableEq V] X in
theorem doorRuns_missWeight {c : V} {m d : ℝ} (x y : V) : missWeight (doorRunsGraph G c) m (doorRunsUp d w) s(some x, some y) = missWeight G m w s(x, y) := by
  by_cases h : G.Adj x y
  · rw [missWeight_adj h, missWeight_adj (doorRuns_adj.2 h), doorRuns_up_some]
  · rw [missWeight_not h, missWeight_not (mt doorRuns_adj.1 h)]

/-- The numbers of the parts in the longer row. -/
def doorRunsNum (X : ℕ → (Sym2 V → ℝ) → ℝ) : ℕ → (Sym2 (Option V) → ℝ) → ℝ
  | 0 => fun _ => 0
  | i + 1 => fun w => X i (doorRunsDown w)

/-- **Round trips from the door of a run**, for any number of parts and any depth: a plan from `p 0` back to `p 0` that visits all nodes, and that has the ratio `oneSidedMixRatio < 2` against every closed offline tour. -/
theorem doorRuns_loop (P : ∀ i ≤ N, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) :
    ∃ T : (Sym2 V → ℝ) → ℝ, (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) T) ∧
      ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Even (closedDeg (growthNodes N S) μ (p 0)) → ClosedJoin (growthNodes N S) (p 0) (p N) μ → T w ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w := by
  have o0 := X.pos
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(P i hi).off.memp, (P i hi).off.memq⟩
  refine ⟨fun w => ∑ j ∈ Finset.range (N + 1), F j w + ∑ j ∈ Finset.range N, doorRunsCut G p q o j w, fun B hB => ?_, fun w hw μ U E J => ?_⟩
  · refine (X.row hm hB fun i hi {a a'} h => ?_).circle X.last
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(P i hi).thru B ((growth_sub hi S).trans hB), (P i hi).back B ((growth_sub hi S).trans hB)]
  · have F' := X.frame hm
    have m0 : p 0 ∈ growthNodes N S := growth_sub (Nat.zero_le N) S (hm 0 (Nat.zero_le _)).1
    have hm' : ∀ i ≤ N + 1, doorRunsPort p i ∈ doorRunsParts S i ∧ doorRunsPort q i ∈ doorRunsParts S i := fun i hi => by
      cases i with
      | zero => exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
      | succ i => exact ⟨Finset.mem_map_of_mem _ (hm i (by omega)).1, Finset.mem_map_of_mem _ (hm i (by omega)).2⟩
    have C := closed_row F' (hi := doorRunsUp o hi) (X := doorRunsNum Yh) (C := doorRunsNum fun i w => Yh i w + max 0 (κ i)) (D := doorRunsNum fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) fun i hi' => by
      cases i with
      | zero => exact closed_node _
      | succ i =>
        have Q := P i (by omega)
        have D : ∀ w, GrowthOk G (S i) lo hi w → ∀ μ, ClosedUse G (S i) (p i) (q i) μ → Even (closedDeg (S i) μ (p i)) → (F i w - 9 / 8 * o) / oneSidedMixRatio ≤ closedCost (S i) μ w := fun w hw μ U E => by
          rw [div_le_iff₀' (by linarith)]
          linarith [Q.split w hw μ U E]
        exact doorRuns_part ⟨Q.low.memp, Q.low.memq, Q.low.walk, Q.low.round, D⟩
    have hw' : GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := by rw [doorRuns_nodes]; exact doorRuns_ok hw
    obtain ⟨u1, u2⟩ := doorRuns_use (n := 2) m0 two_ne_zero U (fun _ => iff_of_true even_two E) fun _ => even_two
    have low := C.round _ hw' (doorRunsUse (p 0) 2 μ) (by rw [doorRuns_nodes]; exact u1) (by rw [doorRuns_nodes]; exact (doorRuns_deg_none m0).symm ▸ even_two) (by rw [doorRuns_nodes]; exact u2 J)
    rw [doorRuns_nodes, doorRuns_cost m0] at low
    have eq1 : ∀ i, oneSidedMixPort (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) o (i + 1) (doorRunsUp o w) (doorRunsPort p (i + 1)) = oneSidedMixPort G p q o i w (p i) := fun i => by
      simp only [oneSidedMixPort, doorRunsPort, doorRuns_missWeight]
    have eq2 : ∀ i, oneSidedMixPort (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) o (i + 1) (doorRunsUp o w) (doorRunsPort q (i + 1)) = oneSidedMixPort G p q o i w (q i) := fun i => by
      simp only [oneSidedMixPort, doorRunsPort, doorRuns_missWeight]
    have eq3 : ∀ i, missCut (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) (i + 1) (doorRunsUp o w) = missCut G p q (9 / 5 * o) (fun _ => o) i w := fun i => by
      simp only [missCut, firstCut, growthCut, mixedCap, doorRunsPort, doorRuns_missWeight]
    have cost := fun i (hi' : i < N) => by
      have a := (X.port hm subset_rfl hw hi' (Or.inl rfl)).1
      have b := (X.port hm subset_rfl hw hi' (Or.inr rfl)).1
      exact doorRuns_cost_le o0 β1 a.1 b.1 a.2 b.2 (doorRuns_miss (G := G) (p := p) (q := q) (i := i) (w := w) o0)
    have main := doorRuns_against (X := doorRunsNum Yh) (C := doorRunsNum fun i w => Yh i w + max 0 (κ i)) (D := doorRunsNum fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio)
      (W := fun i => doorRunsNum F i (doorRunsUp o w)) (K := fun i => if i = 0 then oneSidedMixRatio * (2 * o) else doorRunsCut G p q o (i - 1) w) F' hm' hw' β1 (fun i hi' => ?_) (fun i hi' => ?_) fun i hi' i0 => ?_
    · have e2 : (∑ j ∈ Finset.range (N + 1), if j = 0 then oneSidedMixRatio * (2 * o) else doorRunsCut G p q o (j - 1) w) = ∑ j ∈ Finset.range N, doorRunsCut G p q o j w + oneSidedMixRatio * (2 * o) := by
        rw [Finset.sum_range_succ']; simp
      rw [Finset.sum_range_succ', e2] at main
      simp only [doorRunsNum, doorRuns_down] at main
      have := mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ oneSidedMixRatio)
      push_cast at this
      unfold closedRound at *
      linarith
    · cases i with
      | zero => simp only [doorRunsNum]; refine ⟨?_, ?_, ?_⟩ <;> linarith
      | succ i =>
        simp only [doorRunsNum, doorRuns_down]
        have a := (P i (by omega)).walk w (port_row_sub (by omega) hw)
        have b := mul_nonneg (by linarith : 0 ≤ oneSidedMixRatio) (le_max_left 0 (κ i))
        refine ⟨a, by rw [mul_add]; linarith, ?_⟩
        rw [mul_div_cancel₀ _ (by linarith : oneSidedMixRatio ≠ 0)]; linarith
    · cases i with
      | zero =>
        have := closed_miss_ge F' hm' hw' (Nat.succ_pos N)
        simp only [ite_true]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      | succ i => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; rw [eq3]; exact (cost i (by omega)).1
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [eq1, eq2]; exact (cost i (by omega)).2

end LoopDoor

/-! ## A round trip from the node end to the door -/

section Pool

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {W K : ℕ → (Sym2 V → ℝ) → ℝ} {k : ℕ → MissKind} {o t θ H : ℝ} {i j : ℕ} {a a' b c e h y z : V} {w : Sym2 V → ℝ}
  [DecidableEq V]

/-- **Through the part first**, on over the link from `a'` to `z`, and home over the link from `c` to `h`. -/
theorem DoorRunsWay.first (R : DoorRunsWay G B lo hi N S p q W) (hN : i < N) (ha : GrowthPair p q i a a') (hz : z = p (i + 1) ∨ z = q (i + 1)) (hc : c = p (i + 1) ∨ c = q (i + 1)) (hh : h = p i ∨ h = q i) (h1 : G.Adj a' z) (h2 : G.Adj h c)
    (hK : ∀ w, GrowthOk G B lo hi w → w s(a', z) + w s(h, c) ≤ K i w) (F : DoorRunsHome G B lo hi N S W K e (i + 1) z c) : DoorRunsHome G B lo hi N S W K e i a h := by
  intro Kn hk U T P
  refine ((R.walk i hN.le ha).mono hk subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
  refine growth_cross ⟨h1, R.mem i hN.le _ ha.right, R.mem _ hN _ hz⟩ fun ν₂ => ?_
  refine (F _ (fun w hw => hk w hw.1.1) U _ (doorRuns_back ⟨h2, R.mem i hN.le _ hh, R.mem _ hN _ hc⟩ (P.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl))).mono (fun _ h => h) subset_rfl fun w hw => ?_
  have := hK w (hk w hw.1.1)
  rw [doorRuns_rest_succ hN]; linarith

/-- **Through the part last**: on over the link from `a` to `y`, home over the link from `c` to `a`, and then through the part. -/
theorem DoorRunsWay.final (R : DoorRunsWay G B lo hi N S p q W) (hN : i < N) (ha : GrowthPair p q i a a') (hy : y = p (i + 1) ∨ y = q (i + 1)) (hc : c = p (i + 1) ∨ c = q (i + 1)) (h1 : G.Adj a y) (h2 : G.Adj a c)
    (hK : ∀ w, GrowthOk G B lo hi w → w s(a, y) + w s(a, c) ≤ K i w) (F : DoorRunsHome G B lo hi N S W K e (i + 1) y c) : DoorRunsHome G B lo hi N S W K e i a a' := by
  intro Kn hk U T P
  have m := R.mem i hN.le _ ha.left
  refine growth_cross ⟨h1, m, R.mem _ hN _ hy⟩ fun ν₂ => ?_
  have home := doorRuns_back ⟨h2, m, R.mem _ hN _ hc⟩ (((R.walk i hN.le ha).mono (Kn' := fun w => Kn w ∧ ∀ e, y ∈ e → w e = ν₂ e) (fun w hw => hk w hw.1) subset_rfl fun _ _ => le_rfl).seq (U := U ∪ S i) (U₂ := U) (C := fun w => W i w + T w)
    (fun _ => P.mono (fun _ h => h.1.1) subset_rfl fun w _ => by linarith) fun v hv => (Finset.mem_union.1 hv).symm)
  refine (F _ (fun w hw => hk w hw.1) (U ∪ S i) _ home).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
  have := hK w (hk w hw.1)
  rw [doorRuns_rest_succ hN]; linarith

/-- **Through the part first**, on over the link from `a'` to `z`, and home over the link from `c` to `h`. -/
theorem DoorRunsRow.first (R : DoorRunsRow G B lo hi N S p q W K θ) (hN : i < N) (ha : GrowthPair p q i a a') (hz : z = p (i + 1) ∨ z = q (i + 1)) (hc : c = p (i + 1) ∨ c = q (i + 1)) (hh : h = p i ∨ h = q i) (h1 : G.Adj a' z) (h2 : G.Adj h c)
    (hK : ∀ w, GrowthOk G B lo hi w → w s(a', z) + w s(h, c) ≤ K i w) (F : DoorRunsHome G B lo hi N S W K e (i + 1) z c) : DoorRunsHome G B lo hi N S W K e i a h :=
  R.way.first hN ha hz hc hh h1 h2 hK F

/-- **Through the part last**: on over the link from `a` to `y`, home over the link from `c` to `a`, and then through the part. -/
theorem DoorRunsRow.final (R : DoorRunsRow G B lo hi N S p q W K θ) (hN : i < N) (ha : GrowthPair p q i a a') (hy : y = p (i + 1) ∨ y = q (i + 1)) (hc : c = p (i + 1) ∨ c = q (i + 1)) (h1 : G.Adj a y) (h2 : G.Adj a c)
    (hK : ∀ w, GrowthOk G B lo hi w → w s(a, y) + w s(a, c) ≤ K i w) (F : DoorRunsHome G B lo hi N S W K e (i + 1) y c) : DoorRunsHome G B lo hi N S W K e i a a' :=
  R.way.final hN ha hy hc h1 h2 hK F

/-- **Out to the last part and home**, when the last part has two ports.  Behind the last cut `j` that is no pair, the way of the robot is forced: at every second part the way home begins at the port of entry, and at the last part at the other port.  Cut `j` brings the robot
into the right one of the two states; for this it may have to use dear links (`big`). -/
theorem DoorRunsRow.reach (R : DoorRunsRow G B lo hi N S p q W K θ) (e0 : p 0 = q 0) (cut : ∀ i < N, MissCut G p q i (k i)) (kind : ∀ i < N, ThreeOpen (k i)) (hj : j < N) (hjk : k j ≠ .pair) (after : ∀ i, j < i → i < N → k i = .pair)
    (big : j ≠ 0 → ∀ w, GrowthOk G B lo hi w → ∀ u u' v v', (u = p j ∨ u = q j) → (u' = p j ∨ u' = q j) → (v = p (j + 1) ∨ v = q (j + 1)) → (v' = p (j + 1) ∨ v' = q (j + 1)) → G.Adj u v → G.Adj u' v' → w s(u, v) + w s(u', v') ≤ K j w)
    (zero : j = 0 → ∀ w, GrowthOk G B lo hi w → w s(p 0, p 1) + w s(p 0, q 1) ≤ K 0 w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => ∑ j ∈ Finset.range (N + 1), W j w + ∑ j ∈ Finset.range N, K j w := by
  let Same : ℕ → Prop := fun i => ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K (p 0) i a a
  let Other : ℕ → Prop := fun i => ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K (p 0) i a a'
  -- behind cut `j`
  have tail : ∀ d i, i + d = N → j < i → Same i ∨ Other i := by
    intro d
    induction d with
    | zero =>
      intro i hd _
      obtain rfl : i = N := by omega
      refine Or.inr fun {a a'} h Kn hK U T P => ?_
      exact (((R.walk i le_rfl h).mono hK subset_rfl fun _ _ => le_rfl).seq (U := U ∪ S i) (U₂ := U) (C := fun w => T w + W i w) (fun _ => P.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith)
        fun v hv => (Finset.mem_union.1 hv).symm).mono (fun _ h => h) (by simp) fun w _ => by simp [doorRunsRest]
    | succ d ih =>
      intro i hd hi'
      have hN : i < N := by omega
      rcases ih (i + 1) (by omega) (by omega) with F | F
      · exact Or.inr fun h => R.other hN F h
      · refine Or.inl fun {a a'} h => ?_
        have c := cut i hN
        rw [after i hi' hN] at c
        obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := c
        have step : ∀ {a a' b b'}, GrowthPair p q i a a' → GrowthPair p q (i + 1) b b' → G.Adj a b → G.Adj a' b' → ¬ G.Adj a b' → ¬ G.Adj a' b → DoorRunsHome G B lo hi N S W K (p 0) i a a := fun {a a' b b'} h h' h3 h4 h5 h6 =>
          R.first hN h h'.right h'.left h.left h4 h3 (fun w hw => by
            have := (R.pay i hN w hw h b b' h'.left h'.right h3 h4 (fun v hv hav => by rcases miss_port h' hv with rfl | rfl; exacts [le_rfl, absurd hav h5]) fun v hv hav => by
              rcases miss_port h' hv with rfl | rfl; exacts [absurd hav h6, le_rfl]).1
            linarith) (F (miss_swap h'))
        rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [step h h2 h3 h4 h5 h6, step h (miss_swap h2) h4 h3 h6 h5]
  have next := tail (N - (j + 1)) (j + 1) (by omega) (by omega)
  have start : ∀ P : DoorRunsHome G B lo hi N S W K (p 0) 0 (p 0) (p 0), GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => ∑ j ∈ Finset.range (N + 1), W j w + ∑ j ∈ Finset.range N, K j w := fun P => by
    have st : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) ∅ fun _ => 0 := growth_stay (R.mem 0 (Nat.zero_le _) _ (Or.inl rfl)) (by simp) fun _ _ => le_rfl
    refine (P _ (fun _ h => h) ∅ _ st).mono (fun _ h => h) (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => ?_
    simp only [doorRunsRest, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib]
    linarith
  -- three links of cut `j`
  have rich : ∃ u u' b b', GrowthPair p q j u u' ∧ GrowthPair p q (j + 1) b b' ∧ G.Adj u b ∧ G.Adj u b' ∧ G.Adj u' b := by
    have c := cut j hj
    rcases kind j hj with h | h | h
    · rw [h] at c
      exact ⟨_, _, _, _, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, c _ _ (Or.inl rfl) (Or.inl rfl), c _ _ (Or.inl rfl) (Or.inr rfl), c _ _ (Or.inr rfl) (Or.inl rfl)⟩
    · exact absurd h hjk
    · rw [h] at c
      obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, -⟩ := c
      exact ⟨u, u', b, b', h1, h2, h3, h4, h5⟩
  obtain ⟨u, u', b, b', h1, h2, h3, h4, h5⟩ := rich
  have p0 : GrowthPair p q 0 (p 0) (p 0) := Or.inl ⟨rfl, e0⟩
  by_cases j0 : j = 0
  · subst j0
    refine start ?_
    rcases next with F | F
    · exact R.other hj F p0
    · obtain ⟨rfl, rfl⟩ : u = p 0 ∧ u' = p 0 := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨rfl, e0.symm⟩, ⟨e0.symm, rfl⟩]
      refine R.first hj p0 h2.left h2.right (Or.inl rfl) h3 h4 (fun w hw => ?_) (F h2)
      have := zero rfl w hw
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [zero_add] at * <;> linarith
  · have big := big j0
    have both : Same j ∧ Other j := by
      rcases next with F | F
      · refine ⟨fun {a a'} h => ?_, fun h => R.other hj F h⟩
        have l : G.Adj a b ∧ G.Adj a' b := by rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨h3, h5⟩; exact ⟨h5, h3⟩]
        exact R.first hj h h2.left h2.left h.left l.2 l.1 (fun w hw => big w hw _ _ _ _ h.right h.left h2.left h2.left l.2 l.1) (F h2)
      · refine ⟨fun {a a'} h => ?_, fun {a a'} h => ?_⟩
        · rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact R.first hj h h2.left h2.right h.left h5 h4 (fun w hw => big w hw _ _ _ _ h.right h.left h2.left h2.right h5 h4) (F h2)
          · exact R.first hj h h2.right h2.left h.left h4 h5 (fun w hw => big w hw _ _ _ _ h.right h.left h2.right h2.left h4 h5) (F (miss_swap h2))
        · rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact R.final hj h h2.left h2.right h3 h4 (fun w hw => big w hw _ _ _ _ h.left h.left h2.left h2.right h3 h4) (F h2)
          · exact R.first hj h h2.left h2.right h.right h3 h4 (fun w hw => big w hw _ _ _ _ h.right h.right h2.left h2.right h3 h4) (F h2)
    have down : ∀ d i, i + d = j → Same i ∧ Other i := by
      intro d
      induction d with
      | zero => intro i hd; obtain rfl : i = j := by omega
                exact both
      | succ d ih =>
        intro i hd
        have F := ih (i + 1) (by omega)
        exact ⟨fun h => R.same (by omega) (fun h => ⟨F.1 h, F.2 h⟩) h, fun h => R.other (by omega) F.1 h⟩
    exact start ((down j 0 (by omega)).1 p0)

end Pool

section Back

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o H' : ℝ} {k : ℕ → MissKind} {H ω : ℕ → ℝ} {i j : ℕ} {a a' x y : V} {w : Sym2 V → ℝ}
  {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ}

/-- The reversed run, if every cut is open. -/
theorem DoorRunsCuts.rev (X : DoorRunsCuts G lo hi N S p q o k) (T : ∀ i < N, ThreeOpen (k i)) : DoorRunsCuts G lo hi N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j)) o (fun j => (k (N - 1 - j)).rev) := by
  have e : ∀ {i}, i < N → N - i = N - 1 - i + 1 ∧ N - (i + 1) = N - 1 - i ∧ N - 1 - i < N := fun hi => ⟨by omega, by omega, by omega⟩
  refine ⟨X.pos, fun i hi => miss_cut_rev hi (X.cut _ (e hi).2.2), fun i hi => Or.inl (threeOpen_rev (T _ (e hi).2.2)), fun i hi x y hx hy hxy => ?_, fun i hi x y hx hy hxy => ?_, fun i hi j hj hij => X.apart _ (by omega) _ (by omega) (by omega),
    fun i j hij hj x hx y hy hxy => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := e hi
    simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap]
    exact X.low _ e3 y x hy.symm hx.symm hxy.symm
  · obtain ⟨e1, e2, e3⟩ := e hi
    simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap]
    exact X.high _ e3 y x hy.symm hx.symm hxy.symm
  · obtain ⟨h1, h2, h3⟩ := X.only (N - j) (N - i) (by omega) (by omega) y hy x hx hxy.symm
    exact ⟨by omega, h3.symm, h2.symm⟩

/-- The frame of a row read from the other end. -/
theorem doorRuns_frame_rev (F : MissFrame G lo N S p q H ω k H') :
    MissFrame G lo N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j)) (fun j => H (N - j)) (fun j => ω (N - 1 - j)) (fun j => (k (N - 1 - j)).rev) H' := by
  have e : ∀ {i}, i < N → N - i = N - 1 - i + 1 ∧ N - (i + 1) = N - 1 - i ∧ N - 1 - i < N := fun hi => ⟨by omega, by omega, by omega⟩
  refine ⟨F.some, by simpa using F.last.symm, by simpa using F.first.symm, fun i hi => F.pos _ (e hi).2.2, fun i hi => miss_cut_rev hi (F.cut _ (e hi).2.2), fun i hi x y hx hy hxy => ?_, fun i hi j hj hij => F.apart _ (by omega) _ (by omega) (by omega),
    fun i j hij hj x hx y hy hxy => ?_, fun i hi => ?_, fun i hi => F.cap _ (e hi).2.2⟩
  · obtain ⟨e1, e2, e3⟩ := e hi
    simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap]
    exact F.low _ e3 y x hy.symm hx.symm hxy.symm
  · obtain ⟨h1, h2, h3⟩ := F.only (N - j) (N - i) (by omega) (by omega) y hy x hx hxy.symm
    exact ⟨by omega, h3.symm, h2.symm⟩
  · obtain ⟨e1, e2, e3⟩ := e hi
    rw [e1, e2]
    exact (F.heavy _ e3).symm

variable [DecidableEq V]

/-- What cut `i` costs there and back on the way to the door; `j` is the last cut that is no pair. -/
noncomputable def doorRunsFar (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (j i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  if i = j then (if j = 0 then w s(p 0, p 1) + w s(p 0, q 1) else 402 / 100 * o) else doorRunsCut G p q o i w

/-- **Round trips to the door of a run**, for any number of parts and any depth: a plan from the last node `p N` to all nodes and back, that has the ratio `oneSidedMixRatio < 2` against every closed offline tour.  Every cut has four links, a pair or three links, in any order. -/
theorem doorRuns_pool (X : DoorRunsLayout G lo hi N S p q o k) (T : ∀ i < N, ThreeOpen (k i))
    (P : ∀ i ≤ N, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) :
    ∃ T : (Sym2 V → ℝ) → ℝ, (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) T) ∧
      ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Even (closedDeg (growthNodes N S) μ (p 0)) → ClosedJoin (growthNodes N S) (p 0) (p N) μ → T w ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w := by
  have o0 := X.pos
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have N0 : 0 < N := Nat.pos_of_ne_zero fun h => X.door (h ▸ X.last)
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(P i hi).off.memp, (P i hi).off.memq⟩
  have Z := X.toDoorRunsCuts.rev T
  have hmr : ∀ i ≤ N, q (N - i) ∈ S (N - i) ∧ p (N - i) ∈ S (N - i) := fun i _ => (hm _ (Nat.sub_le _ _)).symm
  have nr := firstLinks_nodes_rev N S
  have kr : ∀ i < N, ThreeOpen (k (N - 1 - i)).rev := fun i hi => threeOpen_rev (T _ (by omega))
  have e0 : q (N - 0) = p (N - 0) := X.last.symm
  have np : (k (N - 1 - 0)).rev ≠ .pair := fun h => by
    have c := Z.cut 0 N0
    beta_reduce at c
    rw [h] at c
    obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := c
    obtain rfl : u = u' := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact e0; exact e0.symm]
    exact h5 h4
  obtain ⟨j, hj, hjk, after⟩ : ∃ j < N, (k (N - 1 - j)).rev ≠ .pair ∧ ∀ i, j < i → i < N → (k (N - 1 - i)).rev = .pair := by
    classical
    have hs : ((Finset.range N).filter fun i => (k (N - 1 - i)).rev ≠ .pair).Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 N0, np⟩⟩
    obtain ⟨j, h1, h2⟩ := Finset.exists_max_image _ id hs
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    refine ⟨j, Finset.mem_range.1 h3, h4, fun i hi hi' => by_contra fun hn => ?_⟩
    have := h2 i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi', hn⟩)
    simp only [id] at this
    omega
  set p' : ℕ → V := fun j => q (N - j) with hp'
  set q' : ℕ → V := fun j => p (N - j) with hq'
  refine ⟨fun w => ∑ i ∈ Finset.range (N + 1), F (N - i) w + ∑ i ∈ Finset.range N, doorRunsFar G p' q' o j i w, fun B hB => ?_, fun w hw μ U E J => ?_⟩
  · have hB' : growthNodes N (fun j => S (N - j)) ⊆ B := by rw [nr]; exact hB
    have base := Z.row (B := B) (W := fun i => F (N - i)) hmr hB' fun i hi {a a'} h => by
      have hs := (growth_sub (Nat.sub_le N i) S).trans hB
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(P _ (Nat.sub_le _ _)).back B hs, (P _ (Nat.sub_le _ _)).thru B hs]
    have row : DoorRunsRow G B lo hi N (fun j => S (N - j)) p' q' (fun i => F (N - i)) (doorRunsFar G p' q' o j) (13 / 10 * o) := by
      refine ⟨base.walk, base.mem, base.link, fun i hi w hw a a' h y y' hy hy' h1 h2 n1 n2 => ?_⟩
      unfold doorRunsFar
      by_cases c : i = j
      · subst c
        rw [ite_eq_left rfl]
        by_cases c0 : i = 0
        · subst c0
          rw [ite_eq_left rfl]
          obtain ⟨rfl, rfl⟩ : a = p' 0 ∧ a' = p' 0 := by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [⟨rfl, e0.symm⟩, ⟨e0.symm, rfl⟩]
          have all : ∀ v, (v = p' (0 + 1) ∨ v = q' (0 + 1)) → G.Adj (p' 0) v := fun v hv => by
            have c := Z.cut 0 hi
            rcases kr 0 hi with e | e | e <;> rw [e] at c
            · exact c _ _ (Or.inl rfl) hv
            · exact absurd e np
            · obtain ⟨u, u', b, b', g1, g2, g3, g4, -⟩ := c
              obtain rfl : u = p' 0 := by rcases g1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact e0.symm]
              rcases miss_port g2 hv with rfl | rfl
              exacts [g3, g4]
          have a1 := n1 _ (Or.inl rfl) (all _ (Or.inl rfl))
          have a2 := n1 _ (Or.inr rfl) (all _ (Or.inr rfl))
          have a3 := n2 _ (Or.inl rfl) (all _ (Or.inl rfl))
          have a4 := n2 _ (Or.inr rfl) (all _ (Or.inr rfl))
          simp only [zero_add] at a1 a2 a3 a4
          exact ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩
        · rw [ite_eq_right c0]
          have a1 := (Z.range hmr hB' hw hi h.left hy h1).2
          have a2 := (Z.range hmr hB' hw hi h.right hy' h2).2
          exact ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · rw [ite_eq_right c]
        exact base.pay i hi w hw h y y' hy hy' h1 h2 n1 n2
    have := row.reach e0 Z.cut kr hj hjk after (fun j0 w hw u u' v v' hu hu' hv hv' h1 h2 => by
      have a1 := (Z.range hmr hB' hw hj hu hv h1).2
      have a2 := (Z.range hmr hB' hw hj hu' hv' h2).2
      simp only [doorRunsFar, ite_true, ite_eq_right j0]; linarith) fun j0 w _ => by subst j0; simp [doorRunsFar]
    rw [nr] at this
    have e1 : p' 0 = p N := e0
    rwa [e1] at this
  · have F1 := X.frame hm
    have F' := doorRuns_frame_rev F1
    have m0 : p 0 ∈ growthNodes N S := growth_sub (Nat.zero_le N) S (hm 0 (Nat.zero_le _)).1
    have mN : p N ∈ growthNodes N S := growth_sub le_rfl S (hm N le_rfl).1
    have hm1 : ∀ i ≤ N + 1, doorRunsPort p i ∈ doorRunsParts S i ∧ doorRunsPort q i ∈ doorRunsParts S i := fun i hi => by
      cases i with
      | zero => exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
      | succ i => exact ⟨Finset.mem_map_of_mem _ (hm i (by omega)).1, Finset.mem_map_of_mem _ (hm i (by omega)).2⟩
    have hm' : ∀ i ≤ N + 1, doorRunsPort q (N + 1 - i) ∈ doorRunsParts S (N + 1 - i) ∧ doorRunsPort p (N + 1 - i) ∈ doorRunsParts S (N + 1 - i) := fun i _ => (hm1 _ (Nat.sub_le _ _)).symm
    have parts : ∀ i ≤ N + 1, ClosedPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsParts S i) (doorRunsPort q i) (doorRunsPort p i) (doorRunsNum Yh i) (doorRunsNum (fun i w => Yh i w + max 0 (κ i)) i)
        (doorRunsNum (fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) i) := fun i hi' => by
      cases i with
      | zero => exact closed_node _
      | succ i =>
        have Q := (P i (by omega)).flip
        have D : ∀ w, GrowthOk G (S i) lo hi w → ∀ μ, ClosedUse G (S i) (q i) (p i) μ → Even (closedDeg (S i) μ (q i)) → (F i w - 9 / 8 * o) / oneSidedMixRatio ≤ closedCost (S i) μ w := fun w hw μ U E => by
          rw [div_le_iff₀' (by linarith)]
          linarith [Q.split w hw μ U E]
        exact doorRuns_part ⟨Q.low.memp, Q.low.memq, Q.low.walk, Q.low.round, D⟩
    have C := closed_row F' (hi := doorRunsUp o hi) (X := fun i => doorRunsNum Yh (N + 1 - i)) (C := fun i => doorRunsNum (fun i w => Yh i w + max 0 (κ i)) (N + 1 - i))
      (D := fun i => doorRunsNum (fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) (N + 1 - i)) fun i _ => parts _ (Nat.sub_le _ _)
    have nr' := firstLinks_nodes_rev (N + 1) (doorRunsParts S)
    have hw1 : GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := by rw [doorRuns_nodes]; exact doorRuns_ok hw
    have hw' : GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) fun j => doorRunsParts S (N + 1 - j)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := by rw [nr']; exact hw1
    obtain ⟨u1, u2⟩ := doorRuns_use (n := 2) m0 two_ne_zero U (fun _ => iff_of_true even_two E) fun _ => even_two
    have t0 : none ∈ insert none ((growthNodes N S).map Function.Embedding.some) := Finset.mem_insert_self _ _
    have tN : some (p N) ∈ insert none ((growthNodes N S).map Function.Embedding.some) := Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ mN)
    have s0 : doorRunsPort q (N + 1 - 0) = some (p N) := congrArg some X.last.symm
    have s1 : doorRunsPort q (N + 1 - (N + 1)) = none := by rw [Nat.sub_self]; rfl
    have low := C.round _ hw' (doorRunsUse (p 0) 2 μ) (by rw [nr', doorRuns_nodes, s0, s1]; exact oneSidedNest_use_swap u1)
      (by rw [nr', doorRuns_nodes, s0]; exact (oneSidedNest_ports u1 t0 tN).1 ((doorRuns_deg_none m0).symm ▸ even_two)) (by rw [nr', doorRuns_nodes, s0, s1]; exact oneSidedNest_join_swap (u2 J) t0)
    rw [nr', doorRuns_nodes, doorRuns_cost m0] at low
    -- the cuts of the longer row
    have sh : ∀ {i}, i ≤ N → N + 1 - i = N - i + 1 := fun h => by omega
    have pp : ∀ {i}, i ≤ N → doorRunsPort q (N + 1 - i) = some (p' i) := fun h => by rw [sh h]; rfl
    have pq : ∀ {i}, i ≤ N → doorRunsPort p (N + 1 - i) = some (q' i) := fun h => by rw [sh h]; rfl
    have eq1 : ∀ i < N, ∀ x, oneSidedMixPort (doorRunsGraph G (p 0)) (fun j => doorRunsPort q (N + 1 - j)) (fun j => doorRunsPort p (N + 1 - j)) o i (doorRunsUp o w) (some x) = oneSidedMixPort G p' q' o i w x := fun i hi x => by
      simp only [oneSidedMixPort]; rw [pp (by omega : i + 1 ≤ N), pq (by omega : i + 1 ≤ N), doorRuns_missWeight, doorRuns_missWeight]
    have eq3 : ∀ i < N, missCut (doorRunsGraph G (p 0)) (fun j => doorRunsPort q (N + 1 - j)) (fun j => doorRunsPort p (N + 1 - j)) (9 / 5 * o) (fun _ => o) i (doorRunsUp o w) = missCut G p' q' (9 / 5 * o) (fun _ => o) i w := fun i hi => by
      simp only [missCut, firstCut, growthCut, mixedCap]
      rw [pp (by omega : i + 1 ≤ N), pq (by omega : i + 1 ≤ N), pp hi.le, pq hi.le]
      simp only [doorRuns_missWeight]
    have hwr : GrowthOk G (growthNodes N fun j => S (N - j)) lo hi w := by rw [nr]; exact hw
    have port := fun i (hi' : i < N) => And.intro (Z.port hmr subset_rfl hwr hi' (Or.inl rfl)).1 (Z.port hmr subset_rfl hwr hi' (Or.inr rfl)).1
    have miss := fun i => doorRuns_miss (G := G) (p := p') (q := q') (i := i) (w := w) o0
    have cost := fun i (hi' : i < N) => doorRuns_cost_le o0 β1 (port i hi').1.1 (port i hi').2.1 (port i hi').1.2 (port i hi').2.2 (miss i)
    let δ : ℕ → ℝ := fun i => (if i = 0 then (if j = 0 then 0 else 6 / 5 * o) else 0) - if i = j then (if j = 0 then 0 else 6 / 5 * o) else 0
    have δ0 : ∑ i ∈ Finset.range N, δ i = 0 := by
      simp only [δ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range, N0, hj, ite_true, sub_self]
    have main := doorRuns_against (X := fun i => doorRunsNum Yh (N + 1 - i)) (C := fun i => doorRunsNum (fun i w => Yh i w + max 0 (κ i)) (N + 1 - i))
      (D := fun i => doorRunsNum (fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) (N + 1 - i))
      (W := fun i => doorRunsNum F (N + 1 - i) (doorRunsUp o w)) (K := fun i => if i = N then oneSidedMixRatio * (2 * o) else doorRunsFar G p' q' o j i w + δ i) F' hm' hw' β1 (fun i hi' => ?_) (fun i hi' => ?_) fun i hi' i0 => ?_
    · have e1 : ∑ i ∈ Finset.range (N + 1 + 1), doorRunsNum F (N + 1 - i) (doorRunsUp o w) = ∑ i ∈ Finset.range (N + 1), F (N - i) w := by
        rw [Finset.sum_range_succ, Nat.sub_self]
        simp only [doorRunsNum, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [sh (by have := Finset.mem_range.1 hi; omega)]
        simp only [doorRuns_down]
      have e2 : (∑ i ∈ Finset.range (N + 1), if i = N then oneSidedMixRatio * (2 * o) else doorRunsFar G p' q' o j i w + δ i) = ∑ i ∈ Finset.range N, doorRunsFar G p' q' o j i w + oneSidedMixRatio * (2 * o) := by
        rw [Finset.sum_range_succ, ite_eq_left rfl, Finset.sum_congr rfl fun i hi => ite_eq_right (by have := Finset.mem_range.1 hi; omega), Finset.sum_add_distrib, δ0, add_zero]
      rw [e1, e2] at main
      have := mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ oneSidedMixRatio)
      push_cast at this
      unfold closedRound at *
      linarith
    · rcases Nat.lt_or_ge N i with c | c
      · obtain rfl : i = N + 1 := by omega
        rw [Nat.sub_self]
        simp only [doorRunsNum]; refine ⟨?_, ?_, ?_⟩ <;> linarith
      · rw [sh c]
        simp only [doorRunsNum, doorRuns_down]
        have a := (P (N - i) (Nat.sub_le _ _)).walk w (port_row_sub (Nat.sub_le _ _) hw)
        have b := mul_nonneg (by linarith : 0 ≤ oneSidedMixRatio) (le_max_left 0 (κ (N - i)))
        refine ⟨a, by rw [mul_add]; linarith, ?_⟩
        rw [mul_div_cancel₀ _ (by linarith : oneSidedMixRatio ≠ 0)]; linarith
    · by_cases c : i = N
      · have := closed_miss_ge F' hm' hw' hi'
        simp only [c, ite_true] at this ⊢
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      · have hN : i < N := by omega
        obtain ⟨⟨x1, x2⟩, z1, z2⟩ := port i hN
        obtain ⟨c1, c2⟩ := cost i hN
        have mi := miss i
        simp only [ite_eq_right c]
        rw [eq3 i hN]
        have b1 := mul_le_mul_of_nonneg_right β1 (by linarith [le_trans (le_min (le_min x1 z1) (by linarith : o ≤ 9 / 5 * o)) mi] : 0 ≤ 2 * missCut G p' q' (9 / 5 * o) (fun _ => o) i w)
        have m1 := le_trans (le_min (le_min x1 z1) (by linarith : o ≤ 9 / 5 * o)) mi
        by_cases i0 : i = 0
        · subst i0
          have eq : q' 0 = p' 0 := e0.symm
          rw [eq, min_self] at mi
          have ey : doorRunsCut G p' q' o 0 w = 2 * oneSidedMixPort G p' q' o 0 w (p' 0) := by unfold doorRunsCut doorRunsCost; rw [eq, min_self, max_self]; split_ifs <;> ring
          by_cases j0 : j = 0
          · simp only [doorRunsFar, δ, j0, ite_true]
            obtain ⟨y, hy, hxy⟩ := Z.link hN (Or.inl rfl)
            have full : ∀ v, (v = p' (0 + 1) ∨ v = q' (0 + 1)) → G.Adj (p' 0) v := fun v hv => by
              have c := Z.cut 0 hN
              rcases kr 0 hN with e | e | e <;> rw [e] at c
              · exact c _ _ (Or.inl rfl) hv
              · exact absurd e np
              · obtain ⟨u, u', b, b', g1, g2, g3, g4, -⟩ := c
                obtain rfl : u = p' 0 := by rcases g1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact e0.symm]
                rcases miss_port g2 hv with rfl | rfl
                exacts [g3, g4]
            have r1 := (Z.range hmr subset_rfl hwr hN (Or.inl rfl) (Or.inl rfl) (full _ (Or.inl rfl))).2
            have r2 := (Z.range hmr subset_rfl hwr hN (Or.inl rfl) (Or.inr rfl) (full _ (Or.inr rfl))).2
            have r3 : oneSidedMixPort G p' q' o 0 w (p' 0) = min (w s(p' 0, p' 1)) (w s(p' 0, q' 1)) := by
              unfold oneSidedMixPort; rw [missWeight_adj (full _ (Or.inl rfl)), missWeight_adj (full _ (Or.inr rfl))]
            simp only [zero_add] at r1 r2
            rcases min_choice (w s(p' 0, p' 1)) (w s(p' 0, q' 1)) with h | h <;> rw [h] at r3 <;> rcases min_choice (oneSidedMixPort G p' q' o 0 w (p' 0)) (9 / 5 * o) with h' | h' <;> rw [h'] at mi <;> linarith
          · simp only [doorRunsFar, δ, ite_eq_right j0, ite_eq_right (Ne.symm j0), ite_true, ey]
            rcases min_choice (oneSidedMixPort G p' q' o 0 w (p' 0)) (9 / 5 * o) with h' | h' <;> rw [h'] at mi <;> linarith
        · by_cases ij : i = j
          · subst ij
            simp only [doorRunsFar, δ, ite_eq_right i0, ite_true]; linarith
          · simp only [doorRunsFar, δ, ite_eq_right i0, ite_eq_right ij]
            unfold doorRunsCut; linarith
    · by_cases c : i = N
      · subst c
        have a1 : ∀ x : Option V, missWeight (doorRunsGraph G (p 0)) (4 * o) (doorRunsUp o w) s(x, none) = if x = some (p 0) then o else 4 * o := fun x => by
          split_ifs with h
          · subst h; rw [missWeight_adj (doorRuns_adj_none'.2 rfl), doorRuns_up_none']
          · refine missWeight_not fun h' => ?_
            cases x with
            | none => exact (doorRunsGraph G (p 0)).loopless.irrefl _ h'
            | some x => exact h (congrArg some (doorRuns_adj_none'.1 h'))
        have a2 : p' i = q 0 ∧ q' i = p 0 := ⟨congrArg q (Nat.sub_self i), congrArg p (Nat.sub_self i)⟩
        have a3 : some (q 0) ≠ some (p 0) := fun h => X.door (Option.some_injective _ h).symm
        simp only [ite_true, oneSidedMixPort]
        rw [pp le_rfl, pq le_rfl, Nat.sub_self, a2.1, a2.2]
        simp only [doorRunsPort, a1, ite_true, ite_eq_right a3, min_self]
        have := mul_le_mul_of_nonneg_right β1 o0.le
        linarith
      · have hN : i < N := by omega
        obtain ⟨⟨x1, x2⟩, z1, z2⟩ := port i hN
        obtain ⟨c1, c2⟩ := cost i hN
        simp only [ite_eq_right c]
        rw [pp hN.le, pq hN.le, eq1 i hN, eq1 i hN]
        have b1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ oneSidedMixPort G p' q' o i w (p' i) + oneSidedMixPort G p' q' o i w (q' i))
        by_cases ij : i = j
        · subst ij
          simp only [doorRunsFar, δ, ite_eq_right i0, ite_true]; linarith
        · simp only [doorRunsFar, δ, ite_eq_right i0, ite_eq_right ij]
          unfold doorRunsCut; linarith

end Back

section Tours

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind}

/-- **Closed tours of a run that begins at a door and ends at a node**: for any number of open cuts in any order, and parts of any depth, there are round trips from both ends that have the ratio `oneSidedMixRatio < 2` against every closed offline tour that joins the ends.
These are the fields `loop`, `pool`, `lr` and `pr` of `OneSidedMixPiece` for the run. -/
theorem doorRuns_tours (X : DoorRunsLayout G lo hi N S p q o k) (T : ∀ i < N, ThreeOpen (k i)) (P : ∀ i < N, OneSidedMixGood G lo hi (S i) (p i) (q i) o) (eN : S N = {p N}) :
    ∃ R R' : (Sym2 V → ℝ) → ℝ, (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) R) ∧ (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) R') ∧
      ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Even (closedDeg (growthNodes N S) μ (p 0)) → ClosedJoin (growthNodes N S) (p 0) (p N) μ →
        R w ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w ∧ R' w ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w := by
  have o0 := X.pos
  have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', i ≤ N → OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R' := fun i => by
    rcases lt_trichotomy i N with h | h | h
    · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', -, Q⟩ := P i h
      exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => Q⟩
    · subst h
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => by rw [← X.last, eN]; exact oneSidedMix_point _ o0.le⟩
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h' => absurd h' (by omega)⟩
  choose A Ah L g κ Y Yh F R R' W using all
  obtain ⟨T1, a1, a2⟩ := doorRuns_loop X W
  obtain ⟨T2, b1, b2⟩ := doorRuns_pool X T W
  exact ⟨T1, T2, a1, b1, fun w hw μ U E J => ⟨a2 w hw μ U E J, b2 w hw μ U E J⟩⟩

/-- **The mirror image**: the run begins at the node `p N` and ends at the door `p 0`. -/
theorem doorRuns_tours_mirror (X : DoorRunsLayout G lo hi N S p q o k) (T : ∀ i < N, ThreeOpen (k i)) (P : ∀ i < N, OneSidedMixGood G lo hi (S i) (p i) (q i) o) (eN : S N = {p N}) :
    ∃ R R' : (Sym2 V → ℝ) → ℝ, (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) R) ∧ (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) R') ∧
      ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p N) (p 0) μ → Even (closedDeg (growthNodes N S) μ (p N)) → ClosedJoin (growthNodes N S) (p N) (p 0) μ →
        R w ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w ∧ R' w ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w := by
  obtain ⟨R, R', h1, h2, h3⟩ := doorRuns_tours X T P eN
  have mN : p N ∈ growthNodes N S := growth_sub le_rfl S (by rw [eN]; exact Finset.mem_singleton_self _)
  have m0 : p 0 ∈ growthNodes N S := growth_sub (Nat.zero_le N) S (P 0 (Nat.pos_of_ne_zero fun h => X.door (h ▸ X.last))).mem.1
  exact ⟨R', R, h2, h1, fun w hw μ U E J => (h3 w hw μ (oneSidedNest_use_swap U) ((oneSidedNest_ports U mN m0).1 E) (oneSidedNest_join_swap J mN)).symm⟩

end Tours

/-! ## Offline: the numbers of a walk through a run with a door -/

section OffSplit

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {o : ℝ} {X C D Z : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ}

theorem doorRuns_state_zero : ∀ σ : ClosedCross, σ.fits false = true → ((σ.head ^^ ClosedCross.zero.tail) = false → (σ.headSolo && ClosedCross.zero.tailSolo) = false → oneSidedMixMore σ = true) ∧
    ((ClosedCross.zero.head ^^ σ.tail) = false → (ClosedCross.zero.headSolo && σ.tailSolo) = false → oneSidedMixMore σ = true) := by decide

/-- All but two terms are at most `1`. -/
theorem doorRuns_sum_two {f : ℕ → ℝ} (h : ∀ i < N, f i ≤ 1) {a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) : ∑ i ∈ Finset.range N, f i ≤ N - 2 + f a + f b := by
  have := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (show f i ≤ 1 + ((if i = a then f a - 1 else 0) + if i = b then f b - 1 else 0) by
    by_cases x : i = a
    · subst x; rw [ite_eq_left rfl, ite_eq_right hab]; linarith
    · by_cases y : i = b
      · subst y; rw [ite_eq_right x, ite_eq_left rfl]; linarith
      · rw [ite_eq_right x, ite_eq_right y]; linarith [h i (Finset.mem_range.1 hi')])
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, ha, hb, ite_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  linarith

theorem doorRuns_sum_pair {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) {a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) : f a + f b ≤ ∑ i ∈ Finset.range N, f i := by
  rw [← Finset.sum_pair hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro i hi'; rcases Finset.mem_insert.1 hi' with rfl | h' <;> simp_all) fun i _ _ => h i

/-- **Two closed tours, one from each end of a row that begins with a single link**: they cost at least the least-link bound for a walk.  `oneSidedMix_split_ge` is weaker by `o`: it does not use that the first cut has only one link. -/
theorem doorRuns_split_ge (F : MissFrame G lo (N + 1) S p q H (fun _ => o) k (9 / 5 * o)) (hm : ∀ i ≤ N + 1, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes (N + 1) S) lo hi w) (N2 : 2 ≤ N)
    (one : ¬ G.Adj (p 0) (q 1)) (h : ∀ i ≤ N + 1, Z i w ≤ X i w ∧ Z i w ≤ C i w ∧ Z i w - o ≤ D i w) :
    ∑ i ∈ Finset.range (N + 2), Z i w + (o + ∑ i ∈ Finset.range N, missCut G p q (9 / 5 * o) (fun _ => o) (i + 1) w) ≤ closedSplit G (N + 1) p q (9 / 5 * o) (fun _ => o) X C D w := by
  classical
  have o0 : 0 < o := F.pos 0 F.some
  have row : ∀ j l, (j = N + 1 ∨ l = 0) → ∑ i ∈ Finset.range (N + 2), Z i w + (o + ∑ i ∈ Finset.range N, missCut G p q (9 / 5 * o) (fun _ => o) (i + 1) w) ≤ closedRow G (N + 1) p q (9 / 5 * o) (fun _ => o) X C D false j l w := fun j l hjl => by
    obtain ⟨c, hc, e⟩ := closed_least_eq (b := false) (P := fun i => closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w)) (K := fun i => closedCut G p q false j (missCut G p q (9 / 5 * o) (fun _ => o) i w) w i) (N := N + 1)
    have hc := fun i => closed_mem.1 (hc i)
    -- the parts that fall apart
    let d : ℕ → ℝ := fun i => if p i = q i ∨ ((c i).head ^^ (c (i + 1)).tail) = true ∨ (((c i).headSolo && (c (i + 1)).tailSolo) = true ∧ ¬ i = l) then 0 else 1
    have d1 : ∀ i, d i ≤ 1 := fun i => by simp only [d]; split_ifs <;> norm_num
    have d0 : d 0 = 0 := ite_eq_left (Or.inl F.first)
    have part : ∀ i < N + 1, Z i w - o * d i ≤ closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w) (c i) (c (i + 1)) := fun i hi' => by
      obtain ⟨h1, h2, h3⟩ := h i hi'.le
      simp only [d]
      unfold closedPay
      by_cases u1 : p i = q i
      · rw [ite_eq_left (Or.inl u1), ite_eq_left u1]; linarith
      by_cases u2 : ((c i).head ^^ (c (i + 1)).tail) = true
      · rw [ite_eq_left (Or.inr (Or.inl u2)), ite_eq_right u1, ite_eq_left u2]; linarith
      by_cases u3 : ((c i).headSolo && (c (i + 1)).tailSolo) = true ∧ ¬ i = l
      · rw [ite_eq_left (Or.inr (Or.inr u3)), ite_eq_right u1, ite_eq_right u2, ite_eq_left u3]; linarith
      · rw [ite_eq_right (by tauto), ite_eq_right u1, ite_eq_right u2, ite_eq_right u3]; linarith
    have last : Z (N + 1) w ≤ closedPay (p (N + 1) = q (N + 1)) (N + 1 = l) (X (N + 1) w) (C (N + 1) w) (D (N + 1) w) (c (N + 1)) .zero := by
      unfold closedPay; rw [ite_eq_left F.last]; exact (h _ le_rfl).2.1
    -- what the cuts cost more than on a walk
    let x : ℕ → ℝ := fun i => (if oneSidedMixMore (c (i + 1)) = true then 2 else 0) + if i = 0 ∧ oneSidedMixFork (c 1) = true then 3 else 0
    have x0 : ∀ i, 0 ≤ x i := fun i => by simp only [x]; split_ifs <;> norm_num
    have xm : ∀ i, oneSidedMixMore (c (i + 1)) = true → 2 ≤ x i := fun i hi' => by simp only [x, hi']; split_ifs <;> norm_num
    let base : ℕ → ℝ := fun i => if i = 0 then o else missCut G p q (9 / 5 * o) (fun _ => o) i w
    have cut : ∀ i < N + 1, base i + o * (1 + x i) - (if i = j ∧ c (j + 1) = .zero then (if j = 0 then 2 * o else 14 / 5 * o) else 0) ≤ closedCut G p q false j (missCut G p q (9 / 5 * o) (fun _ => o) i w) w i (c (i + 1)) := fun i hi' => by
      have m1 : o ≤ missCut G p q (9 / 5 * o) (fun _ => o) i w := closed_miss_ge F hm hw hi'
      have m2 : missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ 9 / 5 * o := (min_le_right _ _).trans (min_le_left _ _)
      have b1 : base i ≤ missCut G p q (9 / 5 * o) (fun _ => o) i w := by simp only [base]; split_ifs <;> linarith
      have hf := hc (i + 1)
      by_cases z : i = j ∧ c (j + 1) = .zero
      · obtain ⟨rfl, z⟩ := z
        have xz : x i = 0 := by
          by_cases i0 : i = 0
          · subst i0; simp only [zero_add] at z; simp [x, z, oneSidedMixMore, oneSidedMixFork]
          · simp [x, z, oneSidedMixMore, i0]
        rw [ite_eq_left ⟨rfl, z⟩, xz, z]
        by_cases i0 : i = 0
        · simp only [closedCut, base, i0, ite_true]; linarith
        · simp only [closedCut, base, i0, ite_true, ite_false]; linarith
      rw [ite_eq_right z]
      cases u : c (i + 1) with
      | zero =>
        have ij : ¬ i = j := fun h => z ⟨h, h ▸ u⟩
        have xz : x i = 0 := by
          by_cases i0 : i = 0
          · subst i0; simp only [zero_add] at u; simp [x, u, oneSidedMixMore, oneSidedMixFork]
          · simp [x, u, oneSidedMixMore, i0]
        simp only [closedCut, ite_eq_right ij, xz]; linarith
      | one a b => rw [u] at hf; cases hf
      | more a b =>
        have xz : x i = 2 := by
          by_cases i0 : i = 0
          · subst i0; simp only [zero_add] at u; simp [x, u, oneSidedMixMore, oneSidedMixFork]
          · simp [x, u, oneSidedMixMore, i0]
        simp only [closedCut, xz, Bool.false_eq_true, ite_false]; linarith
      | two a b a' b' =>
        have l1 : missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ closedLink G p q (missCut G p q (9 / 5 * o) (fun _ => o) i w) w i a b := closed_link_ge (by linarith)
        have l2 : missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ closedLink G p q (missCut G p q (9 / 5 * o) (fun _ => o) i w) w i a' b' := closed_link_ge (by linarith)
        simp only [closedCut]
        by_cases v : i = 0 ∧ (b ^^ b') = true
        · obtain ⟨rfl, v⟩ := v
          have xz : x 0 = 3 := by simp only [zero_add] at u; simp [x, u, oneSidedMixMore, oneSidedMixFork, v]
          have far : ∀ a, closedLink G p q (missCut G p q (9 / 5 * o) (fun _ => o) 0 w) w 0 a true = 4 * missCut G p q (9 / 5 * o) (fun _ => o) 0 w := fun a => by
            refine missWeight_not ?_
            have : closedPort p q 0 a = p 0 := by cases a <;> [rfl; exact F.first.symm]
            rw [this]; exact one
          have bz : base 0 = o := ite_eq_left rfl
          rw [xz, bz]
          cases b <;> cases b' <;> simp only [far] at l1 l2 ⊢ <;> first | (simp at v; done) | linarith
        · have xz : x i = 0 := by
            by_cases i0 : i = 0
            · subst i0
              simp only [zero_add] at u
              have v' : (b ^^ b') = false := by simpa using fun h => v ⟨rfl, h⟩
              simp [x, u, oneSidedMixMore, oneSidedMixFork, v']
            · simp [x, u, oneSidedMixMore, i0]
          rw [xz]; linarith
    have s1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range (N + 1)) => part i (Finset.mem_range.1 hi')
    have s2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range (N + 1)) => cut i (Finset.mem_range.1 hi')
    have sb : ∑ i ∈ Finset.range (N + 1), base i = o + ∑ i ∈ Finset.range N, missCut G p q (9 / 5 * o) (fun _ => o) (i + 1) w := by
      rw [Finset.sum_range_succ', add_comm]; simp [base]
    have sd : ∑ i ∈ Finset.range (N + 1), d i = ∑ i ∈ Finset.range N, d (i + 1) := by rw [Finset.sum_range_succ', d0, add_zero]
    have sx : 0 ≤ ∑ i ∈ Finset.range (N + 1), x i := Finset.sum_nonneg fun i _ => x0 i
    -- the counting
    have count : ∑ i ∈ Finset.range N, d (i + 1) + (if j < N + 1 ∧ c (j + 1) = .zero then (if j = 0 then 2 else 14 / 5) else 0) ≤ N + 1 + ∑ i ∈ Finset.range (N + 1), x i := by
      have triv : ∑ i ∈ Finset.range N, d (i + 1) ≤ N := by
        simpa using Finset.sum_le_card_nsmul (Finset.range N) (fun i => d (i + 1)) 1 fun i _ => d1 _
      by_cases z : j < N + 1 ∧ c (j + 1) = .zero
      swap
      · rw [ite_eq_right z]; linarith
      rw [ite_eq_left z]
      obtain ⟨hj, z⟩ := z
      have l0 : l = 0 := by omega
      subst l0
      -- the parts beside the cut that is left out
      have behind : j < N → d (j + 1) ≤ x (j + 1) / 2 := fun hj' => by
        by_cases u : d (j + 1) = 0
        · rw [u]; linarith [x0 (j + 1)]
        · have u' : ¬ _ := fun h => u (ite_eq_left h)
          rw [z] at u'
          push Not at u'
          have := (doorRuns_state_zero _ (hc (j + 1 + 1))).2 (by simpa using u'.2.1) (by by_contra y; exact absurd (u'.2.2 (by simpa using y)) (by omega))
          linarith [xm (j + 1) this, d1 (j + 1)]
      have before : ∀ n, j = n + 1 → d (n + 1) ≤ x n / 2 := fun n hn => by
        subst hn
        by_cases u : d (n + 1) = 0
        · rw [u]; linarith [x0 n]
        · have u' : ¬ _ := fun h => u (ite_eq_left h)
          rw [z] at u'
          push Not at u'
          have := (doorRuns_state_zero _ (hc (n + 1))).1 (by simpa using u'.2.1) (by by_contra y; exact absurd (u'.2.2 (by simpa using y)) (by omega))
          linarith [xm n this, d1 (n + 1)]
      have start : d 1 ≤ (x 0 + x 1) / 2 := by
        by_cases u : d 1 = 0
        · rw [u]; linarith [x0 0, x0 1]
        · have u' : ¬ _ := fun h => u (ite_eq_left h)
          push Not at u'
          have a0 := x0 0
          have a1 := x0 1
          have a2 := d1 1
          rcases oneSidedMix_state' (c 1) (c (1 + 1)) (hc _) (hc _) (by simpa using u'.2.1) (by by_contra y; exact absurd (u'.2.2 (by simpa using y)) (by omega)) with y | y | y
          · have : 3 ≤ x 0 := by simp only [x, y]; split_ifs <;> norm_num at *
            linarith
          · linarith [xm 0 y]
          · linarith [xm 1 y]
      have two := fun {a b : ℕ} => doorRuns_sum_two (N := N) (f := fun i => d (i + 1)) (fun i _ => d1 _) (a := a) (b := b)
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · have := two (a := 0) (b := 1) (by omega) (by omega) (by omega)
        have := behind (by omega)
        have := d1 (1 + 1)
        have := doorRuns_sum_pair x0 (N := N + 1) (a := 0) (b := 1) (by omega) (by omega) (by omega)
        have := x0 0
        have := x0 1
        simp only [ite_true, zero_add] at *; linarith
      · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
        rw [ite_eq_right (by omega)]
        have b1 := before n rfl
        by_cases hn : n + 1 < N
        · have := two (a := n) (b := n + 1) (by omega) hn (by omega)
          have := behind hn
          have := doorRuns_sum_pair x0 (N := N + 1) (a := n) (b := n + 1 + 1) (by omega) (by omega) (by omega)
          have := x0 n
          have := x0 (n + 1 + 1)
          linarith
        · obtain rfl : N = n + 1 := by omega
          have := two (a := 0) (b := n) (by omega) (by omega) (by omega)
          have := doorRuns_sum_pair x0 (N := n + 1 + 1) (a := 0) (b := 1) (by omega) (by omega) (by omega)
          have := doorRuns_sum_pair x0 (N := n + 1 + 1) (a := 0) (b := n) (by omega) (by omega) (by omega)
          have := x0 0
          simp only [zero_add] at *; linarith
    have pen : ∑ i ∈ Finset.range (N + 1), (if i = j ∧ c (j + 1) = .zero then (if j = 0 then 2 * o else 14 / 5 * o) else 0) = o * if j < N + 1 ∧ c (j + 1) = .zero then (if j = 0 then 2 else 14 / 5) else 0 := by
      by_cases z : c (j + 1) = .zero
      · simp only [z, and_true, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs <;> ring
      · simp [z]
    have key := mul_le_mul_of_nonneg_left count o0.le
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sb, sd, pen, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
    push_cast at s2
    unfold closedRow
    rw [e, closedSum, Finset.sum_range_succ, Finset.sum_add_distrib]
    linarith
  exact le_min (Finset.le_inf' _ _ fun j _ => row j 0 (Or.inr rfl)) (Finset.le_inf' _ _ fun l _ => row (N + 1) l (Or.inl rfl))

end OffSplit

section Off

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {κ : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ}

/-- What closed tours that join the ends of a run cost more than a walk: `o` for each cut, less what the parts save on two closed tours. -/
noncomputable def doorRunsJoin (N : ℕ) (o : ℝ) (κ : ℕ → ℝ) : ℝ := N * o - ∑ i ∈ Finset.range (N + 1), max 0 (-κ i)

theorem doorRuns_join_nonneg (hκ : ∀ i ≤ N, -o ≤ κ i) (o0 : 0 ≤ o) (hN : 0 ≤ κ N) : 0 ≤ doorRunsJoin N o κ := by
  have := Finset.sum_le_card_nsmul (Finset.range N) (fun i => max 0 (-κ i)) o fun i hi' => max_le o0 (by linarith [hκ i (Finset.mem_range.1 hi').le])
  rw [Finset.card_range, nsmul_eq_mul] at this
  unfold doorRunsJoin
  rw [Finset.sum_range_succ, max_eq_left (by linarith : -κ N ≤ 0)]
  linarith

/-- **The offline numbers of a run from a door to a node**, for any number of cuts `N ≥ 2` and parts of any depth, against the least-link bound `missLow`.  A walk from `p 0` to `p N` costs at least `missLow`; a closed tour that joins the ends at least `doorRunsJoin ≥ 0` more;
two closed tours, one from each end, at most `o` less, and at most `4 o` less than `missLow + doorRunsJoin`. -/
theorem doorRuns_off (X : DoorRunsLayout G lo hi N S p q o k) (N2 : 2 ≤ N) (hκ : ∀ i ≤ N, -o ≤ κ i) (P : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Z i) (fun w => Z i w + max 0 (κ i)) (fun w => Z i w + κ i)) :
    ClosedPart G lo hi (growthNodes N S) (p 0) (p N) (missLow G N p q (9 / 5 * o) (fun _ => o) Z) (fun w => missLow G N p q (9 / 5 * o) (fun _ => o) Z w + doorRunsJoin N o κ)
      (fun w => missLow G N p q (9 / 5 * o) (fun _ => o) Z w + max (-o) (doorRunsJoin N o κ - 4 * o)) := by
  have o0 := X.pos
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(P i hi).memp, (P i hi).memq⟩
  have F := X.frame hm
  have m0 : p 0 ∈ growthNodes N S := growth_sub (Nat.zero_le N) S (hm 0 (Nat.zero_le _)).1
  have mN : p N ∈ growthNodes N S := growth_sub le_rfl S (hm N le_rfl).1
  have hm' : ∀ i ≤ N + 1, doorRunsPort p i ∈ doorRunsParts S i ∧ doorRunsPort q i ∈ doorRunsParts S i := fun i hi => by
    cases i with
    | zero => exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
    | succ i => exact ⟨Finset.mem_map_of_mem _ (hm i (by omega)).1, Finset.mem_map_of_mem _ (hm i (by omega)).2⟩
  have R := closed_row F (hi := doorRunsUp o hi) (X := doorRunsNum Z) (C := doorRunsNum fun i w => Z i w + max 0 (κ i)) (D := doorRunsNum fun i w => Z i w + κ i) fun i hi' => by
    cases i with
    | zero => exact closed_node _
    | succ i => exact doorRuns_part (P i (by omega))
  have ok : ∀ {w}, GrowthOk G (growthNodes N S) lo hi w → GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := fun hw => by rw [doorRuns_nodes]; exact doorRuns_ok hw
  have cuts : ∀ (w : Sym2 V → ℝ) i, missCut (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) (i + 1) (doorRunsUp o w) = missCut G p q (9 / 5 * o) (fun _ => o) i w := fun w i => by
    simp only [missCut, firstCut, growthCut, mixedCap, doorRunsPort, doorRuns_missWeight]
  have nums : ∀ (Y : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ), ∑ i ∈ Finset.range (N + 1 + 1), doorRunsNum Y i (doorRunsUp o w) = ∑ i ∈ Finset.range (N + 1), Y i w := fun Y w => by
    rw [Finset.sum_range_succ']; simp only [doorRunsNum, doorRuns_down, add_zero]
  have first : ∀ {w}, GrowthOk G (growthNodes N S) lo hi w → o ≤ missCut (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) 0 (doorRunsUp o w) := fun hw => closed_miss_ge F hm' (ok hw) (Nat.succ_pos N)
  have each : ∀ {w}, GrowthOk G (growthNodes N S) lo hi w → N * o ≤ ∑ i ∈ Finset.range N, missCut G p q (9 / 5 * o) (fun _ => o) i w := fun {w} hw => by
    simpa using Finset.card_nsmul_le_sum (Finset.range N) (fun i => missCut G p q (9 / 5 * o) (fun _ => o) i w) o fun i hi' => by
      rw [← cuts w i]; exact closed_miss_ge F hm' (ok hw) (by have := Finset.mem_range.1 hi'; omega)
  have round := fun {w} (hw : GrowthOk G (growthNodes N S) lo hi w) => closed_round_ge (X := doorRunsNum Z) (C := doorRunsNum fun i w => Z i w + max 0 (κ i)) (D := doorRunsNum fun i w => Z i w + κ i)
    (z := fun i => doorRunsNum (fun i w => Z i w - max 0 (-κ i)) i (doorRunsUp o w)) F hm' (ok hw) (fun i _ => by
      cases i with
      | zero => exact ⟨le_rfl, le_rfl, le_rfl⟩
      | succ i =>
        simp only [doorRunsNum]
        exact ⟨by linarith [le_max_left 0 (-κ i)], by linarith [le_max_left 0 (κ i), le_max_left 0 (-κ i)], by linarith [le_max_right 0 (-κ i)]⟩) (M := 2 * o) fun i _ => (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨m0, mN, fun w hw μ U ho => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩
  · have ne : p 0 ≠ p N := fun e => by
      rw [← e] at U
      exact (Nat.not_even_iff_odd.2 ho) (U.port m0)
    obtain ⟨u1, -⟩ := doorRuns_use (n := 1) m0 one_ne_zero U (fun _ => iff_of_false (by decide) (Nat.not_even_iff_odd.2 ho)) fun e => absurd e ne
    have low := R.walk _ (ok hw) (doorRunsUse (p 0) 1 μ) (by rw [doorRuns_nodes]; exact u1) (by rw [doorRuns_nodes]; exact (doorRuns_deg_none m0).symm ▸ odd_one)
    rw [doorRuns_nodes, doorRuns_cost m0] at low
    have a := (closed_ge_low (Z := doorRunsNum Z) (X := doorRunsNum Z) (C := doorRunsNum fun i w => Z i w + max 0 (κ i)) (D := doorRunsNum fun i w => Z i w + κ i) F hm' (ok hw) fun i hi' => by
      cases i with
      | zero => exact ⟨le_rfl, le_rfl, by simp only [doorRunsNum]; linarith⟩
      | succ i => simp only [doorRunsNum]; exact ⟨le_rfl, le_add_of_nonneg_right (le_max_left _ _), by linarith [hκ i (by omega)]⟩).1
    unfold missLow at a ⊢
    rw [nums, Finset.sum_range_succ' (fun i => missCut _ _ _ _ _ i _)] at a
    simp only [cuts] at a
    have := first hw
    push_cast at low
    linarith
  all_goals
    obtain ⟨u1, u2⟩ := doorRuns_use (n := 2) m0 two_ne_zero U (fun _ => iff_of_true even_two E) fun _ => even_two
    obtain ⟨r1, r2⟩ := round hw
    rw [nums, Finset.sum_range_succ' (fun i => missCut _ _ _ _ _ i _)] at r1 r2
    simp only [cuts, Finset.sum_sub_distrib] at r1 r2
    have f := first hw
    have g := each hw
  · have low := R.round _ (ok hw) (doorRunsUse (p 0) 2 μ) (by rw [doorRuns_nodes]; exact u1) (by rw [doorRuns_nodes]; exact (doorRuns_deg_none m0).symm ▸ even_two) (by rw [doorRuns_nodes]; exact u2 J)
    rw [doorRuns_nodes, doorRuns_cost m0] at low
    push_cast at low
    unfold missLow doorRunsJoin
    linarith
  · have low := R.split _ (ok hw) (doorRunsUse (p 0) 2 μ) (by rw [doorRuns_nodes]; exact u1) (by rw [doorRuns_nodes]; exact (doorRuns_deg_none m0).symm ▸ even_two)
    rw [doorRuns_nodes, doorRuns_cost m0] at low
    have s := doorRuns_split_ge (Z := doorRunsNum Z) (X := doorRunsNum Z) (C := doorRunsNum fun i w => Z i w + max 0 (κ i)) (D := doorRunsNum fun i w => Z i w + κ i) F hm' (ok hw) N2
      (fun h => X.door (doorRuns_adj_none.1 h).symm) fun i hi' => by
        cases i with
        | zero => exact ⟨le_rfl, le_rfl, by simp only [doorRunsNum]; linarith⟩
        | succ i => simp only [doorRunsNum]; exact ⟨le_rfl, le_add_of_nonneg_right (le_max_left _ _), by linarith [hκ i (by omega)]⟩
    rw [nums] at s
    simp only [cuts] at s
    push_cast at low
    unfold missLow doorRunsJoin
    rcases max_choice (-o) (N * o - ∑ i ∈ Finset.range (N + 1), max 0 (-κ i) - 4 * o) with e | e <;> rw [e] <;> linarith

end Off

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorRuns
