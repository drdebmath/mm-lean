module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorRuns

@[expose] public section

/-!
# Online exploration, variant `estimates`: a single link and a run of open cuts that begins at its door, at `ϑ = 2`, for any length and any depth

Hub task #7605 (continues #7601, `EstimatesOneSidedMix`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

A cut is *open* if it is full, a pair or has three links (`ThreeOpen`).  A run of open cuts begins at a *door* if its first part has two ports and the run is entered at one fixed port of it.  `EstimatesDoorRuns` has the round trips of such a run and its offline bounds; this file has the walks.

## Results

**A run behind a single link** (`doorWalks_run`, `doorWalks_run_mirror`, `doorWalks_good`).  A node `s`, a single link from `s` to a port of the first part (the door), and then `M ≥ 1` open cuts in any order up to a node: together this is a `OneSidedMixBlock` with the reserve `6/10^5 o`, that is, it has
the same numbers as a run between two nodes (`oneSidedMix_run`).  So it satisfies `OneSidedMixInv`, it has the ratio `oneSidedMixRatio = 2 - 1/(2 · 10^10)` for closed tours from both ends, and it can be a part of the next level.  The inner parts may be any `OneSidedMixGood` parts, so of any depth.
No constant depends on the length or on the depth.  The mirror image is a run from a node to a door, with the single link behind the door.

**Not reached.**
* A run that begins at a door *without* a link of weight `o` before it, as a block of its own.  This is needed behind an `into` cut whose two links come from the two ports of one part.  The link gives the reserve that pays for the constants `4 o` and `5 o` below; without it the numbers are **not** shown.
* A run with a door at both ends (item (2) of the task).
* `oneSidedMix_tree` and `oneSidedMix_levels` without the fields `before`, `after` of `OneSidedMixLayout` (item (3)).  Neither a proof nor a family that forces `2` is known.  This file does not change those theorems.

## Why it works

*Out, and back to `s`* (`doorWalks_circle`, `doorWalks_reach`).  The states are those of `EstimatesDoorRuns`: the way home begins at the port of entry or at the other one.  Against the least links a round trip pays `t - o` at each cut, `t = 2 (1 + 10^-10) o`, less a bonus at full cuts.  A full cut gives
its bonus only if there are ways home from both ports; one full cut brings the robot there, for `2 o` once.  From the node at the other end, the last cut that is no pair is used to choose the state.  So the whole row costs at most `4 o` more than one between two nodes (`doorWalks_round`).

*Walks, least links* (`doorWalks_light`).  From `s` the robot walks as in a run between two nodes: only the last part of a row must have one port for this (`ThreeRowCore`).  Towards `s` it may come to the wrong port of the first part (`doorWalks_back`).  If a part is *critical*, `t - o ≤ L + g`, then a walk
between fixed ports has `t - o` to spare; the first part that is not critical is left by a round trip, from either port.  If all parts are critical, the single link itself has `t - o` to spare.

*Walks, port costs* (`doorWalks_long`).  If the run is long, has few full cuts, and few of its parts do not fit, the bound for tours is used, as in `rowLengths_long`.  One port of the first part has no link before it; this changes the port costs by at most `2 o` (`doorWalks_arrive_le`, `doorWalks_return_le`).
On the way back the first part, the link and `s` are one last part with two ports (`doorWalks_rev`).  All this costs a constant, `5 o`, which a run with `1000` parts has gained.

*The numbers* (`doorWalks_numbers`): the same three cases as in `oneSidedMix_numbers`: short runs, long runs with many full cuts or many odd parts, and the other long runs.

*Closed tours* (`doorWalks_loop`, `doorWalks_pool`): the plans `DoorRunsRow.circle` and `DoorRunsRow.reach`.  Here `s` is a node of the graph, so `closed_row` applies to the row itself.

## Status

"Layout" is `DoorWalksLayout`: `o > 0`; at least two cuts; the ends have one port; cut `0` is `into` a door, the others `ThreeOpen`; links in `[o, 2 (1 + 10^-10) o]`; disjoint parts; links only between ports of neighbouring parts.

| Source | Lean | Status |
|---|---|---|
| (none) round trip to a last part with one port, against the least links, online | `doorWalks_circle` | PROVED (hypotheses: `ThreeRowCore` with one weight `o`, `t ≤ 201/100 o`; walks through part `N`; `N > 0`; `p N = q N`; cuts `0 < i < N` `ThreeOpen`; no bonus at cut `0`) |
| (none) round trip from a node to a last part with two ports, against the least links, online | `doorWalks_reach` | PROVED (hypotheses: `ThreeRowCore` with one weight `o`, `t ≤ 201/100 o`; walks through part `N`; `N > 0`; `p 0 = q 0`; all cuts `ThreeOpen`) |
| (none) both round trips of the row | `doorWalks_round` | PROVED (hypotheses: layout; parts `MixedRun` inside `B`; the bound `f` is at least the stated sum, which has `4 o`) |
| (none) one open cut backwards, both ways home | `doorWalks_two_step` | PROVED (hypotheses: `ThreeRowCore` with one weight `o`, `t ≤ 201/100 o`; `i < N`; `ThreeOpen (k i)`; `DoorWalksTwo` at `i + 1` with `C`) |
| (none) a full cut, when the way home begins at one port | `doorWalks_one_full` | PROVED (hypotheses: `ThreeRowCore` with one weight `o`, `t ≤ 201/100 o`; `i < N`; `k i = .full`; `C + 2 * o ≤ C'`; `DoorWalksTwo` at `i + 1` with `C`) |
| (none) the way home through one part, from both ports of the cut before it | `doorWalks_back_both` | PROVED (hypotheses: `0 < o`; `ThreeOpen (k i)`; `MissCut` at `i`; links of cut `i` in `[o, 2 * fullCutsBand * o]`; ports of part `i` in `B`; `S (i + 1) ⊆ B`; `MixedRun` at part `i + 1`; plans home from both ports of part `i`; `a` a port of part `i + 1`) |
| (none) the row reversed, first part, link and `s` as one last part | `doorWalks_rev` | PROVED (hypotheses: `ThreeRowCore` of length `M + 1` with one weight `o`, one weight `t`; inner cuts `0 < i < M + 1` `ThreeOpen`; `MixedRun` at the last part) |
| (none) the detour through the first two parts | `doorWalks_detour` | PROVED (hypotheses: layout `X`, `MixedRun` parts `P`, parts inside `B`; `0 ≤ g 0`; a bound `z` for the two parts and cut `0` as in the statement; `GrowthPair` at part `1`) |
| (none) port costs read from the node before the door | `doorWalks_arrive_le` | PROVED (hypotheses: layout `X`; ports in their parts; `GrowthOk`; `0 ≤ κ' i ≤ 99/100 * o`; inner port weights `≤ 2 * fullCutsBand * o`; cut `0` port weights `≤ 4 * o`) |
| (none) port costs read from the last node up to the door | `doorWalks_return_le` | PROVED (hypotheses: layout `X`; `N = M + 1`; ports in their parts; `GrowthOk`; `0 ≤ κ' i ≤ 99/100 * o`; reversed `z` agrees with `Y`; inner port weights `≤ 2 * fullCutsBand * o`) |
| (none) the way home to the node before the door | `doorWalks_back` | PROVED (hypotheses: layout; parts `MixedRun` inside `B`; `i < N`) |
| (none) least links against closed tours, offline | `doorWalks_off` | PROVED (hypotheses: layout; parts `FullCutsPart` with `H = o`; `κ' ≥ -9/5 o`; and `κ' = -9/5 o` or `κ' ≤ N o - Σ max 0 (-κ i) - 4 o`) |
| (none) the numbers with the least-link bound | `doorWalks_light` | PROVED (hypotheses: as for `doorWalks_off`; `0 ≤ g'`, `g'` at most the sum of the gains without the last part and without the first; `0 ≤ L'`, `L'` at least the stated sum, which has `4 o`) |
| (none) the numbers with the bound for tours | `doorWalks_long` | PROVED (hypotheses: layout; parts `FullCutsPart` with `H = o`; two ports at inner parts; sum of bonuses `≤ N/8000`, sum of losses `≤ N o/400`; `κ 0, κ N ≥ 0`; bounds for `g'`, `L'`, `κ'` with constants `5 o`, `4 o`, `4 o`) |
| (none) the numbers, any length | `doorWalks_numbers` | PROVED (hypotheses: layout; parts `FullCutsPart` for two bounds `Y`, `Yh`; inner parts `OneSidedMixInv` and with two ports; numbers `0` at the ends) |
| (none) closed tours from `s` and from the other end, any length | `doorWalks_loop`, `doorWalks_pool` | PROVED (hypotheses: layout; parts `OneSidedMixPiece` with `E = 9/8 o`; for the second `p 1 ≠ q 1`) |
| (none) item (1) for a run behind a single link, and the mirror image | `doorWalks_run`, `doorWalks_run_mirror` | PROVED (hypotheses: layout; inner parts `OneSidedMixGood` at weight `o`, with two ports; the ends are single nodes) |
| (none) the same as a part of the next level | `doorWalks_good` | PROVED (hypotheses: as for `doorWalks_run`; `9/5 o ≤ H'`) |
| (none) item (1) without the link before the door; items (2) and (3) | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorWalks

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
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorRuns

/-! ## Round trips that begin or end at a door, against the least links -/

section Loop

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {o t H C C' : ℝ} {k : ℕ → MissKind} {i : ℕ} {a a' e : V} {w : Sym2 V → ℝ}

/-- **From part `i` to the end and home to `e`, when the way home begins at one known port of the part**: at most `C` more than `fullCutsRest`. -/
def DoorWalksOne (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A g : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (o t : ℝ) (k : ℕ → MissKind) (H : ℝ) (e : V) (C : ℝ) (i : ℕ) : Prop :=
  ∀ a a', GrowthPair p q i a a' → ∀ c, (c = a ∨ c = a') → ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ), GrowthPlan G B Kn c e U T →
    GrowthPlan G B Kn a e (U ∪ (Finset.Icc i N).biUnion S) fun w => T w + C + fullCutsRest G N p q A g Z o t k H i w

/-- **The same when there are ways home from both ports**, counted by `fullCutsMean`: `FullCutsTwo` with `C` to spare. -/
def DoorWalksTwo (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A g : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (o t : ℝ) (k : ℕ → MissKind) (H : ℝ) (e : V) (C : ℝ) (i : ℕ) : Prop :=
  ∀ a a', GrowthPair p q i a a' → ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB : ℝ), FullCutsPast G B Kn a a' e U T EA EB →
    GrowthPlan G B Kn a e (U ∪ (Finset.Icc i N).biUnion S) fun w => T w + C + fullCutsRest G N p q A g Z o t k H i w

/-- What a walk through part `j` costs, with `C` more at the last part. -/
noncomputable def doorWalksPart (N : ℕ) (A g : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (C : ℝ) (j : ℕ) (w : Sym2 V → ℝ) : ℝ := 2 * Z j w - A j / 5000 - g j + if j = N then C else 0

/-- What cut `j` may cost there and back. -/
noncomputable def doorWalksCut (G : SimpleGraph V) (p q : ℕ → V) (o t : ℝ) (k : ℕ → MissKind) (H : ℝ) (j : ℕ) (w : Sym2 V → ℝ) : ℝ := 2 * missCut G p q H (fun _ => o) j w + (t - o) - fullCutsBonus (k j) * o

omit [DecidableEq V] in
theorem doorWalks_rest : doorRunsRest N (doorWalksPart N A g Z C) (doorWalksCut G p q o t k H) i w = C + fullCutsRest G N p q A g Z o t k H i w := by
  unfold doorRunsRest fullCutsRest
  have : ∑ j ∈ Finset.Ico i N, (doorWalksPart N A g Z C j w + doorWalksCut G p q o t k H j w) = ∑ j ∈ Finset.Ico i N, (2 * Z j w - A j / 5000 - g j + 2 * missCut G p q H (fun _ => o) j w + (t - o) - fullCutsBonus (k j) * o) :=
    Finset.sum_congr rfl fun j hj => by
      have := (Finset.mem_Ico.1 hj).2
      unfold doorWalksPart doorWalksCut
      rw [ite_eq_right this.ne]; ring
  rw [this]
  unfold doorWalksPart
  rw [ite_eq_left rfl]; ring

theorem doorWalks_one_iff : DoorWalksOne G B lo hi N S p q A g Z o t k H e C i ↔ ∀ {a a'}, GrowthPair p q i a a' →
    DoorRunsHome G B lo hi N S (doorWalksPart N A g Z C) (doorWalksCut G p q o t k H) e i a a ∧ DoorRunsHome G B lo hi N S (doorWalksPart N A g Z C) (doorWalksCut G p q o t k H) e i a a' := by
  constructor
  · intro F a a' h
    exact ⟨fun Kn hK U T P => (F a a' h a (Or.inl rfl) Kn hK U T P).mono (fun _ h => h) subset_rfl fun w _ => by rw [doorWalks_rest]; linarith,
      fun Kn hK U T P => (F a a' h a' (Or.inr rfl) Kn hK U T P).mono (fun _ h => h) subset_rfl fun w _ => by rw [doorWalks_rest]; linarith⟩
  · intro F a a' h c hc Kn hK U T P
    rcases hc with rfl | rfl
    · exact ((F h).1 Kn hK U T P).mono (fun _ h => h) subset_rfl fun w _ => by rw [doorWalks_rest]; linarith
    · exact ((F h).2 Kn hK U T P).mono (fun _ h => h) subset_rfl fun w _ => by rw [doorWalks_rest]; linarith

theorem DoorWalksOne.mono (F : DoorWalksOne G B lo hi N S p q A g Z o t k H e C i) (h : C ≤ C') : DoorWalksOne G B lo hi N S p q A g Z o t k H e C' i := fun a a' ha c hc Kn hK U T P =>
  (F a a' ha c hc Kn hK U T P).mono (fun _ h => h) subset_rfl fun w _ => by linarith

/-- With ways home from both ports the robot may use the cheaper one alone. -/
theorem DoorWalksOne.two (F : DoorWalksOne G B lo hi N S p q A g Z o t k H e C i) : DoorWalksTwo G B lo hi N S p q A g Z o t k H e C i := by
  intro a a' h Kn hK U T EA EB P
  obtain ⟨Q, p1, p2, hQ⟩ := P
  have m := fullCuts_mean_home EA EB
  rcases min_choice EA EB with h1 | h1 <;> rw [h1] at m
  · exact (F a a' h a (Or.inl rfl) Kn hK U _ p1).mono (fun _ h => h) subset_rfl fun w hw => by linarith [hQ w hw]
  · exact (F a a' h a' (Or.inr rfl) Kn hK U _ p2).mono (fun _ h => h) subset_rfl fun w hw => by linarith [hQ w hw]

variable (R : ThreeRowCore G B lo hi N S p q A L g Z (fun _ => o) (fun _ => t) k H)

include R

/-- **One open cut, with ways home from both ports.** -/
theorem doorWalks_two_step (up : t ≤ 201 / 100 * o) (hN : i < N) (hk : ThreeOpen (k i)) (F : DoorWalksTwo G B lo hi N S p q A g Z o t k H e C (i + 1)) : DoorWalksTwo G B lo hi N S p q A g Z o t k H e C i := by
  let g' : ℕ → ℝ := fun j => g j - if j = N then C else 0
  have rest : ∀ i ≤ N, ∀ w, fullCutsRest G N p q A g' Z o t k H i w = C + fullCutsRest G N p q A g Z o t k H i w := fun i hi' w => by
    unfold fullCutsRest
    have : ∑ j ∈ Finset.Ico i N, (2 * Z j w - A j / 5000 - g' j + 2 * missCut G p q H (fun _ => o) j w + (t - o) - fullCutsBonus (k j) * o) = ∑ j ∈ Finset.Ico i N, (2 * Z j w - A j / 5000 - g j + 2 * missCut G p q H (fun _ => o) j w + (t - o) - fullCutsBonus (k j) * o) :=
      Finset.sum_congr rfl fun j hj => by simp only [g', ite_eq_right (Finset.mem_Ico.1 hj).2.ne, sub_zero]
    rw [this]; simp only [g', ite_true]; ring
  have R' : ThreeRowCore G B lo hi N S p q A L g' Z (fun _ => o) (fun _ => t) k H :=
    ⟨fun j hj => by have := R.run j hj; simp only [g', ite_eq_right hj.ne, sub_zero]; exact this, R.mem, R.pos, R.up, R.cut, R.start, R.range, R.cap⟩
  have F' : FullCutsTwo G B lo hi N S p q A g' Z o t k H e (i + 1) := fun a a' h Kn hK U T EA EB P =>
    (F a a' h Kn hK U T EA EB P).mono (fun _ h => h) subset_rfl fun w _ => by rw [rest _ hN]; linarith
  have E : FullCutsTwo G B lo hi N S p q A g' Z o t k H e i := by
    by_cases c : k i = .full
    · exact fullCuts_core_all R' up hN c F'
    · exact fullCuts_core_some R' up hN hk (by cases h : k i <;> first | rfl | exact absurd h c) F'
  exact fun a a' h Kn hK U T EA EB P => (E a a' h Kn hK U T EA EB P).mono (fun _ h => h) subset_rfl fun w _ => by rw [rest _ hN.le]; linarith

omit [DecidableEq V] in
/-- Without a bonus, `doorWalksCut` covers the two least links, and twice one of them that the robot can choose. -/
theorem doorWalks_pays (up : t ≤ 201 / 100 * o) (hN : i < N) (hb : fullCutsBonus (k i) = 0) : DoorRunsPays G B lo hi p q (doorWalksCut G p q o t k H i) ((t + o) / 2) i := by
  intro w hw a a' h y y' hy hy' h1 h2 n1 n2
  have o0 : 0 < o := R.pos i hN
  have t0 : 2 * o ≤ t := (R.up i hN).1
  obtain ⟨x0, x1⟩ := R.lim hN hw h.left hy h1
  obtain ⟨z0, z1⟩ := R.lim hN hw h.right hy' h2
  have low := (miss_spec (ω := fun _ => o) (R.pos i hN) (R.cap i hN) (fun hx hy hxy => (R.lim hN hw hx hy hxy).1) h (b := p (i + 1)) (b' := q (i + 1)) (Or.inl ⟨rfl, rfl⟩)).2
  have low : 9 / 5 * o ≤ missCut G p q H (fun _ => o) i w ∨ w s(a, y) ≤ missCut G p q H (fun _ => o) i w ∨ w s(a', y') ≤ missCut G p q H (fun _ => o) i w := by
    rcases low with l | ⟨l, e⟩ | ⟨l, e⟩ | ⟨l, e⟩ | ⟨l, e⟩
    · exact Or.inl l
    · exact Or.inr (Or.inl (e ▸ n1 _ (Or.inl rfl) l))
    · exact Or.inr (Or.inl (e ▸ n1 _ (Or.inr rfl) l))
    · exact Or.inr (Or.inr (e ▸ n2 _ (Or.inl rfl) l))
    · exact Or.inr (Or.inr (e ▸ n2 _ (Or.inr rfl) l))
  unfold doorWalksCut DoorRunsPay
  rw [hb]
  rcases low with l | l | l <;> refine ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩

/-- **A full cut, when the way home begins at one port**: behind the cut there are ways home from both ports. -/
theorem doorWalks_one_full (up : t ≤ 201 / 100 * o) (hN : i < N) (hk : k i = .full) (hC : C + 2 * o ≤ C') (F : DoorWalksTwo G B lo hi N S p q A g Z o t k H e C (i + 1)) : DoorWalksOne G B lo hi N S p q A g Z o t k H e C' i := by
  intro a a' h c hc Kn hK U T P
  have o0 : 0 < o := R.pos i hN
  have full := R.cut i hN
  rw [hk] at full
  have hc' : c = p i ∨ c = q i := by rcases hc with rfl | rfl <;> [exact h.left; exact h.right]
  have home : ∀ {Kn' : (Sym2 V → ℝ) → Prop} (_ : ∀ w, Kn' w → Kn w) y, (y = p (i + 1) ∨ y = q (i + 1)) → GrowthPlan G B Kn' y e U fun w => t + T w := fun hm y hy =>
    (R.cross hN hc' hy (full _ _ hc' hy) (P.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => by
      linarith [(R.lim hN (hK w (hm w hw)) hc' hy (full _ _ hc' hy)).2]
  refine ((R.walk hN h).mono hK subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
  refine growth_cross (R.link hN h.right (Or.inl rfl) (full _ _ h.right (Or.inl rfl))) fun ν₂ => ?_
  refine (F (p (i + 1)) (q (i + 1)) (Or.inl ⟨rfl, rfl⟩) _ (fun w hw => hK w hw.1.1) U (fun w => T w + t) t t
    ⟨T, home (fun w hw => hw.1.1) _ (Or.inl rfl), home (fun w hw => hw.1.1) _ (Or.inr rfl), fun w _ => by linarith [(fullCuts_mean_le t t).1]⟩).mono (fun _ h => h) subset_rfl fun w hw => ?_
  have hw := hK w hw.1.1
  have l := (R.lim hN hw h.right (Or.inl rfl) (full _ _ h.right (Or.inl rfl))).2
  have m := (miss_spec (ω := fun _ => o) (R.pos i hN) (R.cap i hN) (fun hx hy hxy => (R.lim hN hw hx hy hxy).1) h (b := p (i + 1)) (b' := q (i + 1)) (Or.inl ⟨rfl, rfl⟩)).1
  rw [fullCuts_rest_succ hN, hk, fullCutsBonus]
  beta_reduce at l m ⊢
  linarith

variable (last : ∀ {a a'}, GrowthPair p q N a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S N) fun w => 2 * Z N w - A N / 5000 - g N)

include last

omit [DecidableEq V] in
theorem doorWalks_way (C0 : 0 ≤ C) : DoorRunsWay G B lo hi N S p q (doorWalksPart N A g Z C) := by
  refine ⟨fun i hi {a a'} h => ?_, R.mem, R.start⟩
  rcases hi.lt_or_eq with c | rfl
  · exact (R.walk c h).mono (fun _ h => h) subset_rfl fun w _ => by unfold doorWalksPart; rw [ite_eq_right c.ne]; linarith
  · exact (last h).mono (fun _ h => h) subset_rfl fun w _ => by unfold doorWalksPart; rw [ite_eq_left rfl]; linarith

/-- **One cut without a bonus, when the way home begins at one port.** -/
theorem doorWalks_one_step (up : t ≤ 201 / 100 * o) (C0 : 0 ≤ C) (hN : i < N) (hb : fullCutsBonus (k i) = 0) (F : DoorWalksOne G B lo hi N S p q A g Z o t k H e C (i + 1)) : DoorWalksOne G B lo hi N S p q A g Z o t k H e C i := by
  have W := doorWalks_way R last C0
  have P := doorWalks_pays R up hN hb
  have F' := fun {a a'} (h : GrowthPair p q (i + 1) a a') => doorWalks_one_iff.1 F h
  exact doorWalks_one_iff.2 fun h => ⟨W.same hN P F' h, W.other hN P (fun h => (F' h).1) h⟩

/-- **One open cut**: both statements together. -/
theorem doorWalks_step (up : t ≤ 201 / 100 * o) (C0 : 0 ≤ C) (hC : C + 2 * o ≤ C') (hN : i < N) (hk : ThreeOpen (k i))
    (F : DoorWalksOne G B lo hi N S p q A g Z o t k H e C' (i + 1) ∧ DoorWalksTwo G B lo hi N S p q A g Z o t k H e C (i + 1)) : DoorWalksOne G B lo hi N S p q A g Z o t k H e C' i ∧ DoorWalksTwo G B lo hi N S p q A g Z o t k H e C i := by
  have o0 : 0 < o := R.pos i hN
  refine ⟨?_, doorWalks_two_step R up hN hk F.2⟩
  by_cases c : k i = .full
  · exact doorWalks_one_full R up hN c hC F.2
  · exact doorWalks_one_step R last up (by linarith) hN (by cases h : k i <;> first | rfl | exact absurd h c) F.1

omit R in
/-- At the last part, when the way home begins at the other port. -/
theorem doorWalks_home (h : GrowthPair p q N a a') {Kn : (Sym2 V → ℝ) → Prop} (hK : ∀ w, Kn w → GrowthOk G B lo hi w) {U : Finset V} {T : (Sym2 V → ℝ) → ℝ} (P : GrowthPlan G B Kn a' e U T) :
    GrowthPlan G B Kn a e (U ∪ (Finset.Icc N N).biUnion S) fun w => T w + fullCutsRest G N p q A g Z o t k H N w :=
  (((last h).mono hK subset_rfl fun _ _ => le_rfl).seq (U := U ∪ S N) (U₂ := U) (C := fun w => T w + (2 * Z N w - A N / 5000 - g N)) (fun _ => P.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith)
    fun v hv => (Finset.mem_union.1 hv).symm).mono (fun _ h => h) (by simp) fun w _ => by simp [fullCutsRest]

omit R last in
theorem doorWalks_start {f : (Sym2 V → ℝ) → ℝ} (hB : p 0 ∈ B) (F : DoorWalksOne G B lo hi N S p q A g Z o t k H (p 0) C 0) (h : ∀ w, C + fullCutsRest G N p q A g Z o t k H 0 w ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) f := by
  have st : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) ∅ fun _ => 0 := growth_stay hB (by simp) fun _ _ => le_rfl
  exact (F _ _ (Or.inl ⟨rfl, rfl⟩) _ (Or.inl rfl) _ (fun _ h => h) ∅ _ st).mono (fun _ h => h) (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => by linarith [h w]

/-- **A round trip to a last part with one port**, against the least links: `2 o` more than between two nodes.  The first cut may be of any kind without a bonus, for example a single link. -/
theorem doorWalks_circle (up : t ≤ 201 / 100 * o) (N0 : 0 < N) (l : p N = q N) (kind : ∀ i, 0 < i → i < N → ThreeOpen (k i)) (k0 : fullCutsBonus (k 0) = 0) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * o + fullCutsRest G N p q A g Z o t k H 0 w := by
  have o0 : 0 < o := R.pos 0 N0
  have go : ∀ d i, i + d = N → 0 < i → DoorWalksOne G B lo hi N S p q A g Z o t k H (p 0) (2 * o) i ∧ DoorWalksTwo G B lo hi N S p q A g Z o t k H (p 0) 0 i := by
    intro d
    induction d with
    | zero =>
      intro i hd _
      obtain rfl : i = N := by omega
      have eq : ∀ {a a'}, GrowthPair p q i a a' → a = a' := fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact l; exact l.symm]
      refine ⟨fun a a' h c hc Kn hK U T P => ?_, fun a a' h Kn hK U T EA EB P => ?_⟩
      · obtain rfl := eq h
        obtain rfl : c = a := by rcases hc with h | h <;> exact h
        exact (doorWalks_home last h hK P).mono (fun _ h => h) subset_rfl fun w _ => by linarith
      · obtain rfl := eq h
        exact (doorWalks_home last h hK P.home).mono (fun _ h => h) subset_rfl fun w _ => by linarith
    | succ d ih => exact fun i hd hi' => doorWalks_step R last up le_rfl (by linarith) (by omega) (kind i hi' (by omega)) (ih (i + 1) (by omega) (by omega))
  exact doorWalks_start (R.mem 0 (Nat.zero_le _) _ (Or.inl rfl)) (doorWalks_one_step R last up (by linarith) N0 k0 (go (N - 1) 1 (by omega) one_pos).1) fun w => le_rfl

/-- **A round trip from a node to a last part with two ports**, against the least links: `4 o` more than between two nodes.  As in `DoorRunsRow.reach`, the last cut `j` that is no pair brings the robot into the right state; before it there are two ways home. -/
theorem doorWalks_reach (up : t ≤ 201 / 100 * o) (N0 : 0 < N) (e0 : p 0 = q 0) (kind : ∀ i < N, ThreeOpen (k i)) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 4 * o + fullCutsRest G N p q A g Z o t k H 0 w := by
  have o0 : 0 < o := R.pos 0 N0
  have np : k 0 ≠ .pair := fun h => by
    have c := R.cut 0 N0
    rw [h] at c
    obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := c
    obtain rfl : u = u' := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact e0; exact e0.symm]
    exact h5 h4
  obtain ⟨j, hj, hjk, after⟩ : ∃ j < N, k j ≠ .pair ∧ ∀ i, j < i → i < N → k i = .pair := by
    classical
    have hs : ((Finset.range N).filter fun i => k i ≠ .pair).Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 N0, np⟩⟩
    obtain ⟨j, h1, h2⟩ := Finset.exists_max_image _ id hs
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    refine ⟨j, Finset.mem_range.1 h3, h4, fun i hi hi' => by_contra fun hn => ?_⟩
    have := h2 i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi', hn⟩)
    simp only [id] at this
    omega
  let W := doorWalksPart N A g Z 0
  let K : ℕ → (Sym2 V → ℝ) → ℝ := fun i w => doorWalksCut G p q o t k H i w + if i = j then 2 * o else 0
  have way : DoorRunsWay G B lo hi N S p q W := doorWalks_way R last le_rfl
  let Same : ℕ → Prop := fun i => ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K (p 0) i a a
  let Other : ℕ → Prop := fun i => ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K (p 0) i a a'
  -- behind cut `j`
  have tail : ∀ d i, i + d = N → j < i → Same i ∨ Other i := by
    intro d
    induction d with
    | zero =>
      intro i hd _
      obtain rfl : i = N := by omega
      exact Or.inr fun {a a'} h Kn hK U T P => (doorWalks_home (o := o) (t := t) (k := k) (H := H) last h hK P).mono (fun _ h => h) subset_rfl fun w _ => by simp [doorRunsRest, fullCutsRest, W, doorWalksPart]
    | succ d ih =>
      intro i hd hi'
      have hN : i < N := by omega
      have pays : DoorRunsPays G B lo hi p q (K i) ((t + o) / 2) i := by
        have := doorWalks_pays R up hN (by rw [after i hi' hN]; rfl)
        have e : K i = doorWalksCut G p q o t k H i := by funext w; simp only [K, ite_eq_right hi'.ne', add_zero]
        rwa [e]
      rcases ih (i + 1) (by omega) (by omega) with F | F
      · exact Or.inr fun h => way.other hN pays F h
      · refine Or.inl fun {a a'} h => ?_
        have c := R.cut i hN
        rw [after i hi' hN] at c
        obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := c
        have step : ∀ {a a' b b'}, GrowthPair p q i a a' → GrowthPair p q (i + 1) b b' → G.Adj a b → G.Adj a' b' → ¬ G.Adj a b' → ¬ G.Adj a' b → DoorRunsHome G B lo hi N S W K (p 0) i a a := fun {a a' b b'} h h' h3 h4 h5 h6 =>
          way.first hN h h'.right h'.left h.left h4 h3 (fun w hw => by
            have := (pays w hw h b b' h'.left h'.right h3 h4 (fun v hv hav => by rcases miss_port h' hv with rfl | rfl; exacts [le_rfl, absurd hav h5]) fun v hv hav => by
              rcases miss_port h' hv with rfl | rfl; exacts [absurd hav h6, le_rfl]).1
            linarith) (F (miss_swap h'))
        rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [step h h2 h3 h4 h5 h6, step h (miss_swap h2) h4 h3 h6 h5]
  have next := tail (N - (j + 1)) (j + 1) (by omega) (by omega)
  -- any two links of cut `j` are paid
  have big : ∀ w, GrowthOk G B lo hi w → ∀ u u' v v', (u = p j ∨ u = q j) → (u' = p j ∨ u' = q j) → (v = p (j + 1) ∨ v = q (j + 1)) → (v' = p (j + 1) ∨ v' = q (j + 1)) → G.Adj u v → G.Adj u' v' → w s(u, v) + w s(u', v') ≤ K j w := fun w hw u u' v v' hu hu' hv hv' h1 h2 => by
    have a1 := (R.lim hj hw hu hv h1).2
    have a2 := (R.lim hj hw hu' hv' h2).2
    have m := (miss_spec (ω := fun _ => o) (R.pos j hj) (R.cap j hj) (fun hx hy hxy => (R.lim hj hw hx hy hxy).1) (Or.inl ⟨rfl, rfl⟩ : GrowthPair p q j _ _) (b := p (j + 1)) (b' := q (j + 1)) (Or.inl ⟨rfl, rfl⟩)).1
    have b : fullCutsBonus (k j) ≤ 1 / 20 := by cases k j <;> norm_num [fullCutsBonus]
    have b := mul_le_mul_of_nonneg_right b o0.le
    simp only [K, doorWalksCut, ite_true]
    beta_reduce at a1 a2 m ⊢
    linarith
  -- three links of cut `j`
  obtain ⟨u, u', b, b', h1, h2, h3, h4, h5⟩ : ∃ u u' b b', GrowthPair p q j u u' ∧ GrowthPair p q (j + 1) b b' ∧ G.Adj u b ∧ G.Adj u b' ∧ G.Adj u' b := by
    have c := R.cut j hj
    rcases kind j hj with h | h | h
    · rw [h] at c
      exact ⟨_, _, _, _, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, c _ _ (Or.inl rfl) (Or.inl rfl), c _ _ (Or.inl rfl) (Or.inr rfl), c _ _ (Or.inr rfl) (Or.inl rfl)⟩
    · exact absurd h hjk
    · rw [h] at c
      obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, -⟩ := c
      exact ⟨u, u', b, b', h1, h2, h3, h4, h5⟩
  have both : Same j ∧ Other j := by
    rcases next with F | F
    · refine ⟨fun {a a'} h => ?_, fun {a a'} h => ?_⟩
      · have l : G.Adj a b ∧ G.Adj a' b := by rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨h3, h5⟩; exact ⟨h5, h3⟩]
        exact way.first hj h h2.left h2.left h.left l.2 l.1 (fun w hw => big w hw _ _ _ _ h.right h.left h2.left h2.left l.2 l.1) (F h2)
      · have l : G.Adj a' b := by rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h5; exact h3]
        exact way.first hj h h2.left h2.left h.right l l (fun w hw => big w hw _ _ _ _ h.right h.right h2.left h2.left l l) (F h2)
    · refine ⟨fun {a a'} h => ?_, fun {a a'} h => ?_⟩
      · rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact way.first hj h h2.left h2.right h.left h5 h4 (fun w hw => big w hw _ _ _ _ h.right h.left h2.left h2.right h5 h4) (F h2)
        · exact way.first hj h h2.right h2.left h.left h4 h5 (fun w hw => big w hw _ _ _ _ h.right h.left h2.right h2.left h4 h5) (F (miss_swap h2))
      · rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact way.final hj h h2.left h2.right h3 h4 (fun w hw => big w hw _ _ _ _ h.left h.left h2.left h2.right h3 h4) (F h2)
        · exact way.first hj h h2.left h2.right h.right h3 h4 (fun w hw => big w hw _ _ _ _ h.right h.right h2.left h2.right h3 h4) (F h2)
  have rest : ∀ w, doorRunsRest N W K j w = 2 * o + fullCutsRest G N p q A g Z o t k H j w := fun w => by
    have e1 : doorRunsRest N W K (j + 1) w = doorRunsRest N W (doorWalksCut G p q o t k H) (j + 1) w := by
      unfold doorRunsRest
      refine congrArg (· + _) (Finset.sum_congr rfl fun i hi' => ?_)
      have := (Finset.mem_Ico.1 hi').1
      simp only [K, ite_eq_right (by omega : ¬ i = j), add_zero]
    have e2 := doorWalks_rest (G := G) (p := p) (q := q) (A := A) (g := g) (Z := Z) (o := o) (t := t) (k := k) (H := H) (C := 0) (w := w) (i := j) (N := N)
    rw [doorRuns_rest_succ hj] at e2 ⊢
    rw [e1]
    simp only [K, ite_true, W] at e2 ⊢
    linarith
  have F : DoorWalksOne G B lo hi N S p q A g Z o t k H (p 0) (2 * o) j := fun a a' h c hc Kn hK U T P => by
    rcases hc with rfl | rfl
    · exact (both.1 h Kn hK U T P).mono (fun _ h => h) subset_rfl fun w _ => by rw [rest]; linarith
    · exact (both.2 h Kn hK U T P).mono (fun _ h => h) subset_rfl fun w _ => by rw [rest]; linarith
  have down : ∀ d i, i + d = j → DoorWalksOne G B lo hi N S p q A g Z o t k H (p 0) (4 * o) i ∧ DoorWalksTwo G B lo hi N S p q A g Z o t k H (p 0) (2 * o) i := by
    intro d
    induction d with
    | zero => intro i hd; obtain rfl : i = j := by omega
              exact ⟨F.mono (by linarith), F.two⟩
    | succ d ih => exact fun i hd => doorWalks_step R last up (by linarith) (by linarith) (by omega) (kind i (by omega)) (ih (i + 1) (by omega))
  exact doorWalks_start (R.mem 0 (Nat.zero_le _) _ (Or.inl rfl)) (down j 0 (by omega)).1 fun w => le_rfl

end Loop

/-! ## A single link and a run of open cuts, with the least-link bound -/

section Light

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ} {k : ℕ → MissKind} {i : ℕ} {a a' x y : V} {w : Sym2 V → ℝ}

/-- **The layout of a single link and a run of open cuts**, between two nodes: part `0` is a node, all links of cut `0` end at one port of part `1` (the door), and the cuts `1, …, N - 1` are open. -/
structure DoorWalksLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o : ℝ) (k : ℕ → MissKind) : Prop extends DoorRunsCuts G lo hi N S p q o k where
  some : 2 ≤ N
  first : p 0 = q 0
  last : p N = q N
  door : k 0 = .into
  opened : ∀ i, 0 < i → i < N → ThreeOpen (k i)

/-- The upper end of the links. -/
theorem doorWalks_band (o0 : 0 < o) : 2 * o ≤ 2 * fullCutsBand * o ∧ 2 * fullCutsBand * o ≤ 201 / 100 * o := by
  unfold fullCutsBand; constructor <;> linarith

omit [DecidableEq V] in
theorem DoorWalksLayout.frame (X : DoorWalksLayout G lo hi N S p q o k) : MissFrame G lo N S p q (fun _ => o) (fun _ => o) k (9 / 5 * o) := by
  have := X.some
  exact ⟨by omega, X.first, X.last, fun _ _ => X.pos, X.cut, X.low, X.apart, X.only, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => le_rfl⟩

omit [DecidableEq V] in
/-- The row that the plans use, read from the node before the door. -/
theorem DoorWalksLayout.core (X : DoorWalksLayout G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B) :
    ThreeRowCore G B lo hi N S p q A L g Y (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o) := by
  obtain ⟨t0, t1⟩ := doorWalks_band X.pos
  have o0 := X.pos
  refine ⟨fun i hi => P i hi.le, fun i hi a h => hB i hi (by rcases h with rfl | rfl; exacts [(P i hi).memp, (P i hi).memq]), fun _ _ => X.pos, fun _ _ => ⟨t0, by linarith⟩, X.cut, fun i hi a h => X.link hi h,
    fun i hi x y hx hy h => ⟨X.low i hi x y hx hy h, X.high i hi x y hx hy h⟩, fun _ _ => le_rfl⟩

omit [DecidableEq V] in
theorem doorWalks_run_walk {S : Finset V} {p q : V} {A L g : ℝ} {Y : (Sym2 V → ℝ) → ℝ} (P : MixedRun G B lo hi S p q A (threeW g) L Y) :
    GrowthPlan G B (GrowthOk G B lo hi) p q S (fun w => 2 * Y w - A / 5000 - g) ∧ GrowthPlan G B (GrowthOk G B lo hi) q p S (fun w => 2 * Y w - A / 5000 - g) :=
  ⟨P.thru.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru], P.back.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]⟩

/-- **The budget of the way home from part `i`**: the least links twice, less what the parts `1, …, i` gain. -/
noncomputable def doorWalksBack (G : SimpleGraph V) (p q : ℕ → V) (A L g : ℕ → ℝ) (Y : ℕ → (Sym2 V → ℝ) → ℝ) (o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), (2 * Y j w - A j / 5000) + ∑ j ∈ Finset.range i, (2 * missCut G p q (9 / 5 * o) (fun _ => o) j w - o / 5000 - threeGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)))

omit [DecidableEq V] in
theorem doorWalks_back_succ : doorWalksBack G p q A L g Y o (i + 1) w =
    doorWalksBack G p q A L g Y o i w + (2 * Y (i + 1) w - A (i + 1) / 5000) + (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w - o / 5000 - threeGain o (2 * fullCutsBand * o) (L (i + 1)) (g (i + 1))) := by
  unfold doorWalksBack; simp only [Finset.sum_range_succ]; ring

theorem doorWalks_nodes_succ (S : ℕ → Finset V) : ∀ v ∈ growthNodes (i + 1) S, v ∈ S (i + 1) ∨ v ∈ growthNodes i S := fun v hv => by
  obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.1 hv
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hj) with h | rfl
  exacts [Or.inr (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 h, hv⟩), Or.inl hv]

/-- **Home over one open cut**, when there are ways home from both ports behind it: one step of `ThreeRowCore.onward`. -/
theorem doorWalks_back_both {U : Finset V} {e : V} {T : (Sym2 V → ℝ) → ℝ} (o0 : 0 < o) (T0 : ThreeOpen (k i)) (c : MissCut G p q i (k i))
    (low : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o) (hB : ∀ a, (a = p i ∨ a = q i) → a ∈ B) (hS : S (i + 1) ⊆ B)
    (P : MixedRun G B lo hi (S (i + 1)) (p (i + 1)) (q (i + 1)) (A (i + 1)) (threeW (g (i + 1))) (L (i + 1)) (Y (i + 1)))
    (F : ∀ a, (a = p i ∨ a = q i) → GrowthPlan G B (GrowthOk G B lo hi) a e U T) (ha : a = p (i + 1) ∨ a = q (i + 1)) :
    GrowthPlan G B (GrowthOk G B lo hi) a e (S (i + 1) ∪ U) fun w => T w + (2 * Y (i + 1) w - A (i + 1) / 5000) + (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w - o / 5000 - threeGain o (2 * fullCutsBand * o) (L (i + 1)) (g (i + 1))) := by
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  let p₁ : ℕ → V := fun j => p (i + j)
  let q₁ : ℕ → V := fun j => q (i + j)
  have cr : MissCut G (fun j => q₁ (1 - j)) (fun j => p₁ (1 - j)) 0 (k i).rev := miss_cut_rev (p := p₁) (q := q₁) one_pos c
  let R : ThreeRowCore G B lo hi 1 (fun j => if j = 0 then S (i + 1) else U) (fun j => q₁ (1 - j)) (fun j => p₁ (1 - j)) (fun j => if j = 0 then A (i + 1) else 0) (fun _ => L (i + 1)) (fun j => if j = 0 then g (i + 1) else 0)
      (fun j w => if j = 0 then Y (i + 1) w else T w / 2) (fun _ => o) (fun _ => 2 * fullCutsBand * o) (fun _ => (k i).rev) (9 / 5 * o) := by
    refine ⟨fun j hj => ?_, fun j hj a h => ?_, fun _ _ => o0, fun _ _ => ⟨t0, by linarith⟩, fun j hj => ?_, fun j hj a h => ?_, fun j hj x y hx hy h => ?_, fun _ _ => le_rfl⟩
    · obtain rfl : j = 0 := by omega
      exact ⟨P.memq, P.memp, P.posA, P.posW, P.posL, P.back, P.thru, P.pool, P.loop⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · exact hS (by rcases h with rfl | rfl; exacts [P.memq, P.memp])
      · exact hB a h.symm
    · obtain rfl : j = 0 := by omega
      exact cr
    · obtain rfl : j = 0 := by omega
      exact (closed_open_ends cr (threeOpen_rev T0)).1 a h
    · obtain rfl : j = 0 := by omega
      rw [Sym2.eq_swap]
      exact low y x hy.symm hx.symm h.symm
  have st : ThreeRowStop G B lo hi 1 (fun j => if j = 0 then S (i + 1) else U) (fun j => q₁ (1 - j)) (fun j => p₁ (1 - j)) (fun j => if j = 0 then A (i + 1) else 0) (fun j => if j = 0 then g (i + 1) else 0) (fun j w => if j = 0 then Y (i + 1) w else T w / 2) e :=
    fun a h => (F a h.symm).mono (fun _ h => h) subset_rfl fun w _ => by simp only [one_ne_zero, ite_false]; linarith
  have m : ∀ w, missCut G (fun j => q₁ (1 - j)) (fun j => p₁ (1 - j)) (9 / 5 * o) (fun _ => o) 0 w = missCut G p q (9 / 5 * o) (fun _ => o) i w := fun w => by
    rw [missCut, missCut, firstCut, firstCut, growthCut_rev p₁ q₁ one_pos]; rfl
  obtain ⟨a', h'⟩ : ∃ a', GrowthPair (fun j => q₁ (1 - j)) (fun j => p₁ (1 - j)) 0 a a' := by
    rcases ha with rfl | rfl
    exacts [⟨_, Or.inr ⟨rfl, rfl⟩⟩, ⟨_, Or.inl ⟨rfl, rfl⟩⟩]
  refine (R.onward st 1 0 rfl a a' h').mono (fun _ h => h) (fun v hv => ?_) fun w _ => ?_
  · rcases Finset.mem_union.1 hv with h | h
    exacts [Finset.mem_biUnion.2 ⟨0, by simp, h⟩, Finset.mem_biUnion.2 ⟨1, by simp, h⟩]
  · rw [threeRowOn_succ one_pos, m]
    simp only [threeRowOn, zero_add, Finset.Ico_self, Finset.sum_empty, one_ne_zero, ite_true, ite_false]
    linarith

variable (X : DoorWalksLayout G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B)

include X P hB

omit [DecidableEq V] in
/-- The single link: the door `h`, the other port `h'`, and what the link costs. -/
theorem doorWalks_door : ∃ h h', GrowthPair p q 1 h h' ∧ BranchLink G B (p 0) h ∧ ∀ w, GrowthOk G B lo hi w → w s(p 0, h) ≤ 2 * missCut G p q (9 / 5 * o) (fun _ => o) 0 w - o ∧
    2 * w s(p 0, h) ≤ 2 * missCut G p q (9 / 5 * o) (fun _ => o) 0 w + (2 * fullCutsBand * o - o) := by
  have o0 := X.pos
  have N2 := X.some
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := X.core P hB
  have c := X.cut 0 (by omega)
  rw [X.door] at c
  obtain ⟨h, h', h1, h2⟩ := c
  have adj := (h2 (p 0) (Or.inl rfl)).1
  refine ⟨h, h', h1, R.link (by omega) (Or.inl rfl) h1.left adj, fun w hw => ?_⟩
  obtain ⟨l1, l2⟩ := R.lim (by omega) hw (Or.inl rfl) h1.left adj
  have low := (miss_spec (ω := fun _ => o) (R.pos 0 (by omega)) (R.cap 0 (by omega)) (fun hx hy hxy => (R.lim (by omega) hw hx hy hxy).1) (Or.inl ⟨rfl, rfl⟩ : GrowthPair p q 0 _ _) h1).2
  rw [← X.first] at low
  rcases low with l | ⟨l, e⟩ | ⟨l, e⟩ | ⟨l, e⟩ | ⟨l, e⟩
  · constructor <;> linarith
  · rw [e]; constructor <;> linarith
  · exact absurd l (h2 _ (Or.inl rfl)).2
  · rw [e]; constructor <;> linarith
  · exact absurd l (h2 _ (Or.inl rfl)).2

/-- **Home to the node before the door**, by induction from the door.  As long as all parts are critical, `t - o ≤ L + g`, the robot uses a fixed port of each part and has `t - o` to spare, which is what the single link gains.  At the first part that is not critical it can come from both ports, and
what is spare pays for the round trip there.  From then on `doorWalks_back_both` applies. -/
theorem doorWalks_back (i : ℕ) (hi' : i < N) :
    (∃ h, (h = p (i + 1) ∨ h = q (i + 1)) ∧ GrowthPlan G B (GrowthOk G B lo hi) h (p 0) (growthNodes (i + 1) S) fun w => doorWalksBack G p q A L g Y o (i + 1) w - (2 * fullCutsBand * o - o)) ∨
      ∀ a, (a = p (i + 1) ∨ a = q (i + 1)) → GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes (i + 1) S) (doorWalksBack G p q A L g Y o (i + 1)) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := X.core P hB
  -- one more part, if a port `h` of it has a way home that leaves the part out
  have part : ∀ {i} (_ : i + 1 ≤ N) {h h' : V} {U : Finset V} {T : (Sym2 V → ℝ) → ℝ} (_ : GrowthPair p q (i + 1) h h') (_ : ∀ v ∈ growthNodes (i + 1) S, v ∈ S (i + 1) ∨ v ∈ U)
      (_ : GrowthPlan G B (GrowthOk G B lo hi) h (p 0) U T) (_ : ∀ w, GrowthOk G B lo hi w → T w + o ≤ doorWalksBack G p q A L g Y o i w + 2 * missCut G p q (9 / 5 * o) (fun _ => o) i w),
      (∃ h, (h = p (i + 1) ∨ h = q (i + 1)) ∧ GrowthPlan G B (GrowthOk G B lo hi) h (p 0) (growthNodes (i + 1) S) fun w => doorWalksBack G p q A L g Y o (i + 1) w - (2 * fullCutsBand * o - o)) ∨
        ∀ a, (a = p (i + 1) ∨ a = q (i + 1)) → GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes (i + 1) S) (doorWalksBack G p q A L g Y o (i + 1)) := by
    intro i hj h h' U T hp cov F hT
    have Q := P (i + 1) hj
    obtain ⟨w1, w2⟩ := doorWalks_run_walk Q
    have walk : GrowthPlan G B (GrowthOk G B lo hi) h' h (S (i + 1)) fun w => 2 * Y (i + 1) w - A (i + 1) / 5000 - g (i + 1) := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have round : GrowthPlan G B (GrowthOk G B lo hi) h h (S (i + 1)) fun w => 2 * Y (i + 1) w - A (i + 1) / 5000 + L (i + 1) := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Q.loop; exact Q.pool]
    have g0 : 0 ≤ g (i + 1) := by have := Q.posW; unfold threeW at this; linarith
    have L0 := Q.posL
    have m1 := le_max_left (g (i + 1) - (2 * fullCutsBand * o - 2 * o)) ((4 * o - 2 * fullCutsBand * o + g (i + 1) - 2 * L (i + 1)) / 3)
    by_cases c : 2 * fullCutsBand * o - o ≤ L (i + 1) + g (i + 1)
    · refine Or.inl ⟨h', hp.right, walk.seq (U₂ := U) (fun _ => F.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) cov⟩
      have := hT w hw.1
      rw [doorWalks_back_succ]
      have e : threeGain o (2 * fullCutsBand * o) (L (i + 1)) (g (i + 1)) = g (i + 1) - (2 * fullCutsBand * o - 2 * o) - o / 5000 := by unfold threeGain; rw [max_eq_left (by linarith)]
      rw [e]; linarith
    · have c := not_le.1 c
      have e : threeGain o (2 * fullCutsBand * o) (L (i + 1)) (g (i + 1)) + o / 5000 + L (i + 1) ≤ o := by
        unfold threeGain
        rcases max_choice (g (i + 1) - (2 * fullCutsBand * o - 2 * o)) ((4 * o - 2 * fullCutsBand * o + g (i + 1) - 2 * L (i + 1)) / 3) with e | e <;> rw [e] <;> linarith
      refine Or.inr fun a ha => ?_
      rcases miss_port hp ha with rfl | rfl
      · refine round.seq (U₂ := U) (fun _ => F.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) cov
        have := hT w hw.1
        rw [doorWalks_back_succ]; linarith
      · refine walk.seq (U₂ := U) (fun _ => F.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) cov
        have := hT w hw.1
        rw [doorWalks_back_succ]; linarith
  induction i with
  | zero =>
    obtain ⟨h, h', h1, l, pay⟩ := doorWalks_door X P hB
    have Q := P 0 (Nat.zero_le _)
    have g0 : 0 ≤ g 0 := by have := Q.posW; unfold threeW at this; linarith
    have node := (doorWalks_run_walk Q).1
    rw [← X.first] at node
    refine part hi' h1 (U := S 0) (T := fun w => w s(p 0, h) + (2 * Y 0 w - A 0 / 5000 - g 0)) (fun v hv => ?_) (doorRuns_back l node) (fun w hw => ?_)
    · exact (doorWalks_nodes_succ S v hv).imp id fun h => by simpa [growthNodes] using h
    · have := (pay w hw).1
      simp only [doorWalksBack, zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty]; linarith
  | succ i ih =>
    have low := fun x y hx hy h => R.range (i + 1) hi' x y hx hy h
    rcases ih (by omega) with ⟨h, hh, F⟩ | F
    · obtain ⟨y, hy, hhy⟩ := R.start (i + 1) hi' h hh
      obtain ⟨y', h1⟩ : ∃ y', GrowthPair p q (i + 1 + 1) y y' := by rcases hy with rfl | rfl; exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, rfl⟩⟩]
      refine part hi' h1 (doorWalks_nodes_succ S) (doorRuns_back (R.link hi' hh hy hhy) F) (fun w hw => ?_)
      have l := (R.lim hi' hw hh hy hhy).2
      have m := (miss_spec (ω := fun _ => o) (R.pos (i + 1) hi') (R.cap (i + 1) hi') (fun hx hy hxy => (R.lim hi' hw hx hy hxy).1) (Or.inl ⟨rfl, rfl⟩ : GrowthPair p q (i + 1) _ _) h1).1
      beta_reduce at l m ⊢
      linarith
    · refine Or.inr fun a ha => ?_
      refine (doorWalks_back_both (S := S) o0 (X.opened (i + 1) (Nat.succ_pos i) hi') (X.cut (i + 1) hi') low (fun a h => R.mem _ hi'.le a h) (hB _ hi') (P _ hi') F ha).mono (fun _ h => h) (fun v hv => Finset.mem_union.2 (doorWalks_nodes_succ S v hv)) fun w _ => ?_
      rw [doorWalks_back_succ (i := i + 1)]

omit X P hB in
omit [DecidableEq V] in
theorem doorWalks_cut_rev {H : ℝ} (hN : i < N) : missCut G (fun j => q (N - j)) (fun j => p (N - j)) H (fun _ => o) i w = missCut G p q H (fun _ => o) (N - 1 - i) w := by
  rw [missCut, missCut, firstCut, firstCut, growthCut_rev p q hN]; rfl

omit [DecidableEq V] X P hB in
/-- **The row read from its last node, up to the door**: the parts `M + 1, …, 2` keep their numbers, and part `1` is the last one; what the robot does there is counted by any function `z`. -/
theorem doorWalks_rev {M : ℕ} {t H : ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {z : (Sym2 V → ℝ) → ℝ} {E : Finset V} (R : ThreeRowCore G B lo hi (M + 1) S p q A L g Z (fun _ => o) (fun _ => t) k H) (T : ∀ i, 0 < i → i < M + 1 → ThreeOpen (k i))
    (Q : MixedRun G B lo hi (S (M + 1)) (p (M + 1)) (q (M + 1)) (A (M + 1)) (threeW (g (M + 1))) (L (M + 1)) (Z (M + 1))) :
    ThreeRowCore G B lo hi M (fun j => if j = M then E else S (M + 1 - j)) (fun j => q (M + 1 - j)) (fun j => p (M + 1 - j)) (fun j => if j = M then 0 else A (M + 1 - j)) (fun j => L (M + 1 - j)) (fun j => if j = M then 0 else g (M + 1 - j))
      (fun j w => if j = M then z w else Z (M + 1 - j) w) (fun _ => o) (fun _ => t) (fun j => (k (M - j)).rev) H := by
  have e : ∀ {i}, i < M → M + 1 - i = M - i + 1 ∧ M + 1 - (i + 1) = M - i ∧ M - i < M + 1 ∧ 0 < M - i := fun hi => ⟨by omega, by omega, by omega, by omega⟩
  have c : ∀ i, i < M → MissCut G (fun j => q (M + 1 - j)) (fun j => p (M + 1 - j)) i (k (M - i)).rev := fun i hi =>
    miss_cut_rev (by omega) (by rw [Nat.add_sub_cancel]; exact R.cut _ (e hi).2.2.1)
  refine ⟨fun i hj => ?_, fun i hj a h => R.mem _ (Nat.sub_le _ _) a h.symm, fun i hj => R.pos _ (e hj).2.2.1, fun i hj => R.up _ (e hj).2.2.1, c, fun i hj a h => (closed_open_ends (c i hj) (threeOpen_rev (T _ (e hj).2.2.2 (e hj).2.2.1))).1 a h, fun i hj x y hx hy h => ?_, fun i hj => R.cap _ (e hj).2.2.1⟩
  · simp only [ite_eq_right hj.ne]
    have : MixedRun G B lo hi (S (M + 1 - i)) (p (M + 1 - i)) (q (M + 1 - i)) (A (M + 1 - i)) (threeW (g (M + 1 - i))) (L (M + 1 - i)) (Z (M + 1 - i)) := by
      cases i with
      | zero => exact Q
      | succ i => exact R.run (M + 1 - (i + 1)) (by omega)
    exact ⟨this.memq, this.memp, this.posA, this.posW, this.posL, this.back, this.thru, this.pool, this.loop⟩
  · obtain ⟨e1, e2, e3, -⟩ := e hj
    simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap]
    exact R.range _ e3 y x hy.symm hx.symm h.symm

omit [DecidableEq V] X P hB in
/-- The nodes of that row. -/
theorem doorWalks_rev_nodes {M : ℕ} [DecidableEq V] : growthNodes (M + 1) S ⊆ growthNodes M fun j => if j = M then S 1 ∪ S 0 else S (M + 1 - j) := fun v hv => by
  obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.1 hv
  have hj := Finset.mem_range.1 hj
  by_cases c : j ≤ 1
  · refine growth_sub le_rfl _ ?_
    simp only [ite_true]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [Finset.mem_union_right _ hv, Finset.mem_union_left _ hv]
  · refine growth_sub (i := M + 1 - j) (by omega) _ ?_
    rw [ite_eq_right (by omega), show M + 1 - (M + 1 - j) = j by omega]; exact hv

/-- **At the door the robot turns off to the node behind it**: from both ports of part `1` to the other one. -/
theorem doorWalks_detour (h0 : 0 ≤ g 0) (z : (Sym2 V → ℝ) → ℝ) (hz : ∀ w, GrowthOk G B lo hi w → (2 * Y 0 w - A 0 / 5000) + (2 * Y 1 w - A 1 / 5000 - g 1) + 2 * missCut G p q (9 / 5 * o) (fun _ => o) 0 w + (2 * fullCutsBand * o - o) ≤ 2 * z w)
    (h : GrowthPair p q 1 a a') : GrowthPlan G B (GrowthOk G B lo hi) a a' (S 1 ∪ S 0) fun w => 2 * z w := by
  obtain ⟨h₁, h₁', h1, l, pay⟩ := doorWalks_door X P hB
  have N2 := X.some
  have node := (doorWalks_run_walk (P 0 (Nat.zero_le _))).1
  rw [← X.first] at node
  obtain ⟨w1, w2⟩ := doorWalks_run_walk (P 1 (by omega))
  have walk : ∀ {a a'}, GrowthPair p q 1 a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S 1) fun w => 2 * Y 1 w - A 1 / 5000 - g 1 := fun h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  -- to the node behind the door and back
  have off : GrowthPlan G B (GrowthOk G B lo hi) h₁ h₁ (S 0) fun w => 2 * w s(p 0, h₁) + (2 * Y 0 w - A 0 / 5000 - g 0) := by
    refine (doorRuns_back l (node.seq (c := h₁) (U := S 0) (U₂ := ∅) (C := fun w => (2 * Y 0 w - A 0 / 5000 - g 0) + w s(p 0, h₁)) (fun _ => ?_) fun v hv => Or.inl hv)).mono (fun _ h => h) subset_rfl fun w _ => by linarith
    exact growth_cross l fun _ => (growth_stay l.2.2 (by simp) fun w _ => by linarith)
  rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine off.seq (U₂ := S 1) (fun _ => (walk h).mono (fun _ h => h.1) subset_rfl fun w hw => ?_) fun v hv => (Finset.mem_union.1 hv).symm
    linarith [hz w hw.1, (pay w hw.1).2]
  · refine (walk h).seq (U₂ := S 0) (fun _ => off.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) fun v hv => Finset.mem_union.1 hv
    linarith [hz w hw.1, (pay w hw.1).2]

omit [DecidableEq V] X P hB in
/-- What the last node of the row costs. -/
theorem doorWalks_last_walk {S : ℕ → Finset V} (Q : MixedRun G B lo hi (S N) (p N) (q N) (A N) (threeW (g N)) (L N) (Y N)) : ∀ {a a'}, GrowthPair p q N a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S N) fun w => 2 * Y N w - A N / 5000 - g N := fun h => by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(doorWalks_run_walk Q).1, (doorWalks_run_walk Q).2]

/-- **The round trips of the whole row**, from both ends, against the least links: at most `4 o` more than `fullCuts_circle` has. -/
theorem doorWalks_round {f : (Sym2 V → ℝ) → ℝ} (hf : ∀ w, GrowthOk G B lo hi w → 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (N + 1), A j) / 5000 + (N * (2 * fullCutsBand * o - o) - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o) + 4 * o ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) f := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have N2 := X.some
  have R := X.core P hB
  have g0 : ∀ i ≤ N, 0 ≤ g i := fun i hi => by have := (P i hi).posW; unfold threeW at this; linarith
  have k0 : fullCutsBonus (k 0) = 0 := by rw [X.door]; rfl
  constructor
  · refine (doorWalks_circle R (doorWalks_last_walk (P N le_rfl)) t1 (by omega) X.last X.opened k0).mono (fun _ h => h) subset_rfl fun w hw => le_trans ?_ (hf w hw)
    have s : 0 ≤ ∑ j ∈ Finset.range (N + 1), g j := Finset.sum_nonneg fun j hj => g0 j (by have := Finset.mem_range.1 hj; omega)
    rw [Finset.sum_range_succ] at s
    simp only [fullCutsRest, missLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    let z : (Sym2 V → ℝ) → ℝ := fun w => ((2 * Y 0 w - A 0 / 5000) + (2 * Y 1 w - A 1 / 5000 - g 1) + 2 * missCut G p q (9 / 5 * o) (fun _ => o) 0 w + (2 * fullCutsBand * o - o)) / 2
    have R' := doorWalks_rev (E := S 1 ∪ S 0) (z := z) R X.opened (P _ le_rfl)
    have c := doorWalks_reach R' (fun {a a'} h => by
      have e1 : M + 1 - M = 1 := by omega
      have h' : GrowthPair p q 1 a a' := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [e1] at h1 h2
        exacts [Or.inr ⟨h1, h2⟩, Or.inl ⟨h1, h2⟩]
      simp only [ite_true]
      exact (doorWalks_detour X P hB (g0 0 (Nat.zero_le _)) z (fun w _ => by simp only [z]; linarith) h').mono (fun _ h => h) subset_rfl fun w _ => by linarith) t1 (by omega) X.last.symm
      fun i hi => threeOpen_rev (X.opened _ (by omega) (by omega))
    simp only [Nat.sub_zero, ← X.last] at c
    refine c.mono (fun _ h => h) doorWalks_rev_nodes fun w hw => ?_
    have E : fullCutsRest G M (fun j => q (M + 1 - j)) (fun j => p (M + 1 - j)) (fun j => if j = M then 0 else A (M + 1 - j)) (fun j => if j = M then 0 else g (M + 1 - j)) (fun j w => if j = M then z w else Y (M + 1 - j) w) o (2 * fullCutsBand * o)
        (fun j => (k (M - j)).rev) (9 / 5 * o) 0 w =
        ∑ j ∈ Finset.range M, (2 * Y (j + 1 + 1) w - A (j + 1 + 1) / 5000 - g (j + 1 + 1) + 2 * missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w + (2 * fullCutsBand * o - o) - fullCutsBonus (k (j + 1)) * o) + 2 * z w := by
      unfold fullCutsRest
      rw [← Finset.range_eq_Ico, ← Finset.sum_range_reflect (fun j => 2 * Y (j + 1 + 1) w - A (j + 1 + 1) / 5000 - g (j + 1 + 1) + 2 * missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w + (2 * fullCutsBand * o - o) - fullCutsBonus (k (j + 1)) * o)]
      simp only [ite_true, zero_div, sub_zero]
      refine congrArg (· + 2 * z w) (Finset.sum_congr rfl fun j hj => ?_)
      have hj := Finset.mem_range.1 hj
      rw [doorWalks_cut_rev (by omega : j < M + 1), fullCuts_bonus_rev]
      simp only [ite_eq_right hj.ne]
      rw [show M - 1 - j + 1 = M - j by omega, show M - j + 1 = M + 1 - j by omega, show M + 1 - 1 - j = M - j by omega]
    rw [E]
    refine le_trans ?_ (hf w hw)
    have s : 0 ≤ ∑ j ∈ Finset.range M, g (j + 1 + 1) := Finset.sum_nonneg fun j hj => g0 _ (by have := Finset.mem_range.1 hj; omega)
    have g1 := g0 1 (by omega)
    simp only [z, missLow, Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ' _ M, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, k0, zero_add]
    push_cast
    linarith

omit P hB in
/-- **The least links against closed tours**, with the gap `κ'`. -/
theorem doorWalks_off (h : ∀ i ≤ N, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) {κ' : ℝ} (k1 : -(9 / 5 * o) ≤ κ') (k2 : κ' = -(9 / 5 * o) ∨ κ' ≤ N * o - ∑ j ∈ Finset.range (N + 1), max 0 (-κ j) - 4 * o) :
    ClosedPart G lo hi (growthNodes N S) (p 0) (p N) (missLow G N p q (9 / 5 * o) (fun _ => o) Y) (fun w => missLow G N p q (9 / 5 * o) (fun _ => o) Y w + max 0 κ') (fun w => missLow G N p q (9 / 5 * o) (fun _ => o) Y w + κ') := by
  have F := X.frame
  have o0 := X.pos
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).off.memp, (h i hi).off.memq⟩
  have C := closed_row F fun i hi => (h i hi).off
  have low : ∀ w, GrowthOk G (growthNodes N S) lo hi w → missLow G N p q (9 / 5 * o) (fun _ => o) Y w ≤ closedWalk G N p q (9 / 5 * o) (fun _ => o) Y (fun i w => Y i w + max 0 (κ i)) (fun i w => Y i w + κ i) w ∧
      missLow G N p q (9 / 5 * o) (fun _ => o) Y w + max 0 κ' ≤ closedRound G N p q (9 / 5 * o) (fun _ => o) Y (fun i w => Y i w + max 0 (κ i)) (fun i w => Y i w + κ i) w ∧
      missLow G N p q (9 / 5 * o) (fun _ => o) Y w + κ' ≤ closedSplit G N p q (9 / 5 * o) (fun _ => o) Y (fun i w => Y i w + max 0 (κ i)) (fun i w => Y i w + κ i) w := fun w hw => by
    obtain ⟨a, b, c⟩ := closed_ge_low (Z := Y) (X := Y) (C := fun i w => Y i w + max 0 (κ i)) (D := fun i w => Y i w + κ i) F hm hw fun i hi =>
      ⟨le_rfl, le_add_of_nonneg_right (le_max_left _ _), by linarith [(h i hi).gap]⟩
    rcases k2 with e | k2
    · rw [e, max_eq_left (by linarith)]
      exact ⟨a, by linarith, by linarith⟩
    · obtain ⟨b', c'⟩ := closed_round_ge (z := fun i => Y i w - max 0 (-κ i)) (X := Y) (C := fun i w => Y i w + max 0 (κ i)) (D := fun i w => Y i w + κ i) F hm hw (fun i _ =>
        ⟨by linarith [le_max_left 0 (-κ i)], by linarith [le_max_left 0 (κ i), le_max_left 0 (-κ i)], by linarith [le_max_right 0 (-κ i)]⟩) (M := 2 * o) fun i _ => (min_le_right _ _).trans (min_le_right _ _)
      have s : N * o ≤ ∑ i ∈ Finset.range N, missCut G p q (9 / 5 * o) (fun _ => o) i w := by
        simpa using Finset.card_nsmul_le_sum (Finset.range N) (fun i => missCut G p q (9 / 5 * o) (fun _ => o) i w) o fun i hi' => closed_miss_ge F hm hw (Finset.mem_range.1 hi')
      simp only [Finset.sum_sub_distrib] at b' c'
      unfold missLow at *
      refine ⟨a, ?_, by linarith⟩
      rcases max_choice 0 κ' with e | e <;> rw [e] <;> linarith
  exact ⟨C.memp, C.memq, fun w hw μ U ho => (low w hw).1.trans (C.walk w hw μ U ho), fun w hw μ U he J => (low w hw).2.1.trans (C.round w hw μ U he J), fun w hw μ U he => (low w hw).2.2.trans (C.split w hw μ U he)⟩

omit P hB in
/-- **A single link and a run of open cuts, with the least-link bound**, for any number of cuts and any parts.  The gains are those of `rowLengths_light`; a round trip may cost `4 o` more. -/
theorem doorWalks_light (h : ∀ i ≤ N, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) {g' κ' L' : ℝ} (h0 : 0 ≤ g')
    (h1 : g' ≤ ∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j)) (h1' : g' ≤ ∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)))
    (L0 : 0 ≤ L') (h2 : N * (2 * fullCutsBand * o - o) + N * o / 50000000000 - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o + 4 * o ≤ L')
    (k1 : -(9 / 5 * o) ≤ κ') (k2 : κ' = -(9 / 5 * o) ∨ κ' ≤ N * o - ∑ j ∈ Finset.range (N + 1), max 0 (-κ j) - 4 * o) :
    FullCutsPart G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' (9 / 5 * o) (missLow G N p q (9 / 5 * o) (fun _ => o) Y) := by
  have o0 := X.pos
  have N2 := X.some
  have No : 0 ≤ N * o := by positivity
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).off.memp, (h i hi).off.memq⟩
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => growth_sub hi S (hm i hi).1
  have run := fun B (hB : growthNodes N S ⊆ B) i (hi' : i ≤ N) => (h i hi').run B ((growth_sub hi' S).trans hB)
  have sub := fun B (hB : growthNodes N S ⊆ B) i (hi' : i ≤ N) => (growth_sub hi' S).trans hB
  have g0 : ∀ i ≤ N, 0 ≤ g i := fun i hi => by have := (run _ subset_rfl i hi).posW; unfold threeW at this; linarith
  have sum0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), A j := Finset.sum_nonneg fun j hj => (run _ subset_rfl j (by have := Finset.mem_range.1 hj; omega)).posA
  simp only [rowLengthsGain, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h1'
  refine ⟨fun B hB => ⟨mem 0 (Nat.zero_le _), mem N le_rfl, by unfold fullCutsAll; linarith, by unfold threeW; linarith, L0, ?_, ?_, ?_, ?_⟩, doorWalks_off X h k1 k2, by linarith, k1, fun w hw => ?_⟩
  · have R := X.core (run B hB) (sub B hB)
    have st : ThreeRowStop G B lo hi N S p q A g Y (p N) := fun a ha => by
      have W := fun {a a'} (h : GrowthPair p q N a a') => doorWalks_last_walk (run B hB N le_rfl) h
      rcases ha with rfl | rfl
      · have := W (a := p N) (a' := q N) (Or.inl ⟨rfl, rfl⟩)
        rwa [← X.last] at this
      · exact W (Or.inr ⟨rfl, rfl⟩)
    refine (R.onward st N 0 (by omega) _ _ (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => ?_
    have := g0 N le_rfl
    rw [threeRow_thru]
    simp only [threeRowOn, fullCutsAll, missLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have bt := (doorWalks_band o0).1
    have go : GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p 0) (growthNodes (M + 1) S) (doorWalksBack G p q A L g Y o (M + 1)) := by
      rcases doorWalks_back X (run B hB) (sub B hB) M (Nat.lt_succ_self M) with ⟨v, hv, F⟩ | F
      · obtain rfl : v = p (M + 1) := by rcases hv with h | h <;> [exact h; exact h.trans X.last.symm]
        exact F.mono (fun _ h => h) subset_rfl fun w _ => by linarith
      · exact F _ (Or.inl rfl)
    refine go.mono (fun _ h => h) subset_rfl fun w _ => ?_
    rw [threeRow_thru]
    simp only [doorWalksBack, fullCutsAll, missLow, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  · exact (doorWalks_round X (run B hB) (sub B hB) (f := fun w => 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - fullCutsAll N A o / 5000 + L') fun w _ => by unfold fullCutsAll; linarith).1
  · exact (doorWalks_round X (run B hB) (sub B hB) (f := fun w => 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - fullCutsAll N A o / 5000 + L') fun w _ => by unfold fullCutsAll; linarith).2
  · have := fullCuts_low_two (H' := 9 / 5 * o) (o := o) h hw
    unfold fullCutsAll; linarith

/-! ### Long runs -/

omit X P hB [DecidableEq V] in
/-- If every link of the first cut counts `c` less, every later port costs `c` less. -/
theorem doorWalks_shift {κ z : ℕ → ℝ} {W : ℕ → Bool → Bool → ℝ} (c : ℝ) : ∀ n y, portCost κ z (fun i x y => if i = 0 then W i x y - c else W i x y) (n + 1) y = portCost κ z W (n + 1) y - c
  | 0, y => by
    simp only [portCost, portNext, ite_true]
    rw [← min_sub_sub_right]; congr 1 <;> ring
  | n + 1, y => by
    have a := doorWalks_shift (κ := κ) (z := z) (W := W) c n false
    have b := doorWalks_shift (κ := κ) (z := z) (W := W) c n true
    rw [port_cost_next false, port_cost_next (W := W) false, Bool.not_false, a, b]
    simp only [Nat.succ_ne_zero, ite_false, portNext]
    generalize portCost κ z W (n + 1) false = u
    generalize portCost κ z W (n + 1) true = v
    simp only [min_def]
    split_ifs <;> linarith

omit P hB in
/-- **The port costs against the bound for tours, read from the node before the door**, in the thinner graph.  One port of part `1` has no link before it, which costs at most `2 o`. -/
theorem doorWalks_arrive_le {κ' : ℕ → ℝ} (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w) (h2 : ∀ i ≤ N, 0 ≤ κ' i) (h3 : ∀ i ≤ N, κ' i ≤ 99 / 100 * o)
    (en : ∀ i, 0 < i → i < N → ∀ y, ∃ x, portWeight (fullCutsThin G N q k) p q o w i x y ≤ 2 * fullCutsBand * o) (e0 : ∀ x y, portWeight (fullCutsThin G N q k) p q o w 0 x y ≤ 4 * o) :
    portArrive (fullCutsThin G N q k) p q κ' Y o w N + Y N w ≤ portTour G N p q (9 / 5 * o) o Y κ' w + 40 * o * ∑ i ∈ Finset.range N, fullCutsBonus (k i) + 2 * o := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  obtain ⟨e, c, K, h1, hc, h4, h5, h6⟩ := fullCuts_thin_route (Z := Y) X.frame hm hw h2
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := X.some; omega⟩
  have key := port_route (κ := κ') (z := fun j => Y j w) (W := fun i x y => if i = 0 then portWeight (fullCutsThin G (n + 1) q k) p q o w i x y - 2 * o else portWeight (fullCutsThin G (n + 1) q k) p q o w i x y)
    (o := o) (t := 2 * fullCutsBand * o) (e := e) (c := fun i => if i = n + 1 then Y i w + κ' i else c i) (K := K) (N := n + 1)
    (fun i hi' => ⟨h2 i hi', by linarith [h3 i hi']⟩) (fun i hi' => by
      split_ifs
      · linarith [h2 i hi']
      · exact h1 i hi') (fun i hi' x y x' y' a b d => by
      split_ifs with u
      · rfl
      · exact hc i (by omega) x y x' y' a b d) (fun i hi' x y a => by
      have := h4 i hi' x y a
      split_ifs <;> linarith) h5 (fun i hi' y => by
      by_cases i0 : i = 0
      · subst i0
        exact ⟨false, by simp only [ite_true]; linarith [e0 false y]⟩
      · obtain ⟨x, hx⟩ := en i (Nat.pos_of_ne_zero i0) hi' y
        exact ⟨x, by simp only [ite_eq_right i0]; exact hx⟩) (n + 1) le_rfl
  have s : ∑ i ∈ Finset.range (n + 1), ((if i = n + 1 then Y i w + κ' i else c i) + K i) = ∑ i ∈ Finset.range (n + 1), (c i + K i) := Finset.sum_congr rfl fun i hi' => by
    have := Finset.mem_range.1 hi'
    rw [ite_eq_right (by omega)]
  beta_reduce at key
  rw [s] at key
  rw [h6]
  obtain ⟨y, hy⟩ : ∃ y, ∀ i x' y', n + 1 = i + 1 → e i = some (x', y') → y = y' := by
    rcases hh : e n with _ | ⟨a, b⟩
    · exact ⟨false, fun i _ _ h h' => by obtain rfl : n = i := by omega
                                         rw [hh] at h'; cases h'⟩
    · exact ⟨b, fun i _ _ h h' => by obtain rfl : n = i := by omega
                                     rw [hh] at h'; cases h'; rfl⟩
  have a1 := key y hy
  rw [doorWalks_shift] at a1
  have a2 := port_min_le (κ := κ') (z := fun j => Y j w) (W := portWeight (fullCutsThin G (n + 1) q k) p q o w) (n := n + 1) y
  have a3 := h1 (n + 1) le_rfl
  unfold portArrive
  linarith

omit P hB in
/-- **The same from the last node up to the door.** -/
theorem doorWalks_return_le {M : ℕ} {κ' : ℕ → ℝ} {z : ℕ → (Sym2 V → ℝ) → ℝ} (eN : N = M + 1) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w) (h2 : ∀ i ≤ N, 0 ≤ κ' i) (h3 : ∀ i ≤ N, κ' i ≤ 99 / 100 * o)
    (hz : ∀ i < M, z i w = Y (N - i) w) (en : ∀ i, 0 < i → i < N → ∀ x, ∃ y, portWeight (fullCutsThin G N q k) p q o w i x y ≤ 2 * fullCutsBand * o) :
    portArrive (fullCutsThin G N q k) (fun j => q (N - j)) (fun j => p (N - j)) (fun j => κ' (N - j)) z o w M + Y 1 w + Y 0 w + o ≤ portTour G N p q (9 / 5 * o) o Y κ' w + 40 * o * ∑ i ∈ Finset.range N, fullCutsBonus (k i) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have M0 : 0 < M := by have := X.some; omega
  obtain ⟨e, c, K, h1, hc, h4, h5, h6⟩ := fullCuts_thin_route (Z := Y) X.frame hm hw h2
  have key := port_route (κ := fun j => κ' (N - j)) (z := fun j => z j w) (W := portWeight (fullCutsThin G N q k) (fun j => q (N - j)) (fun j => p (N - j)) o w) (o := o) (t := 2 * fullCutsBand * o)
    (e := fun i => (e (N - 1 - i)).map fun a => (!a.2, !a.1)) (c := fun i => if i = M then z i w + κ' (N - i) else c (N - i)) (K := fun i => K (N - 1 - i)) (N := M)
    (fun i hi' => ⟨h2 _ (Nat.sub_le _ _), by linarith [h3 (N - i) (Nat.sub_le _ _)]⟩) (fun i hi' => by
      split_ifs with u
      · linarith [h2 (N - i) (Nat.sub_le _ _)]
      · rw [hz i (by omega)]; exact h1 _ (Nat.sub_le _ _)) (fun i hi' x y x' y' a b d => by
      split_ifs with u
      · rfl
      · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := Option.map_eq_some_iff.1 a
        obtain ⟨⟨b1, b2⟩, b3, b4⟩ := Option.map_eq_some_iff.1 b
        rw [hz _ (by omega)]
        obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 + i := ⟨N - 2 - i, by omega⟩
        rw [show j + 2 + i - 1 - i = j + 1 by omega] at a3
        rw [show j + 2 + i - 1 - (i + 1) = j by omega] at b3
        rw [show j + 2 + i - (i + 1) = j + 1 by omega]
        refine hc j (by omega) _ _ _ _ b3 a3 ?_
        simp only [Prod.mk.injEq] at a4 b4
        have := a4.2.trans (d.trans b4.1.symm)
        simpa using this.symm) (fun i hi' x y a => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := Option.map_eq_some_iff.1 a
      simp only [Prod.mk.injEq] at a4
      rw [port_weight_rev (by omega), ← a4.1, ← a4.2, Bool.not_not, Bool.not_not]
      exact h4 _ (by omega) _ _ a3) (fun i hi' a => h5 _ (by omega) (by simpa using a)) (fun i hi' y => by
      obtain ⟨x, hx⟩ := en (N - 1 - i) (by omega) (by omega) !y
      exact ⟨!x, by rw [port_weight_rev (by omega), Bool.not_not]; exact hx⟩) M le_rfl
  obtain ⟨y, hy⟩ : ∃ y, ∀ i x' y', M = i + 1 → (e (N - 1 - i)).map (fun a => (!a.2, !a.1)) = some (x', y') → y = y' := by
    rcases hh : e 1 with _ | ⟨a, b⟩
    · exact ⟨false, fun i _ _ h h' => by rw [show N - 1 - i = 1 by omega, hh] at h'; cases h'⟩
    · exact ⟨!a, fun i _ _ h h' => by rw [show N - 1 - i = 1 by omega, hh] at h'; cases h'; rfl⟩
  have a1 := key y hy
  have a2 := port_min_le (κ := fun j => κ' (N - j)) (z := fun j => z j w) (W := portWeight (fullCutsThin G N q k) (fun j => q (N - j)) (fun j => p (N - j)) o w) (n := M) y
  have a3 := h1 0 (Nat.zero_le _)
  have a4 := h1 1 (by omega)
  have K0 : o ≤ K 0 := by
    have fr := X.frame
    rcases he : e 0 with _ | ⟨x, y⟩
    · linarith [h5 0 (by omega) he]
    · have k0 : k 0 ≠ .full := by rw [X.door]; exact fun h => by cases h
      have := h4 0 (by omega) x y he
      rw [fullCuts_thin_weight fr hm (by omega) k0] at this
      exact (fullCuts_weight_ge fr hm hw (by omega) x y).trans this
  subst eN
  have s1 : ∑ i ∈ Finset.range M, ((if i = M then z i w + κ' (M + 1 - i) else c (M + 1 - i)) + K (M + 1 - 1 - i)) = ∑ i ∈ Finset.range M, (c (i + 1 + 1) + K (i + 1)) := by
    rw [← Finset.sum_range_reflect (fun i => c (i + 1 + 1) + K (i + 1)) M]
    refine Finset.sum_congr rfl fun i hi' => ?_
    have := Finset.mem_range.1 hi'
    rw [ite_eq_right this.ne, show M - 1 - i + 1 = M - i by omega, show M - i + 1 = M + 1 - i by omega, show M + 1 - 1 - i = M - i by omega]
  have s2 : ∑ i ∈ Finset.range (M + 1), (c i + K i) + c (M + 1) = ∑ i ∈ Finset.range M, (c (i + 1 + 1) + K (i + 1)) + (c 0 + K 0 + c 1) := by
    have a := Finset.sum_range_succ' c (M + 1)
    rw [Finset.sum_range_succ c (M + 1), Finset.sum_range_succ' (fun i => c (i + 1)) M] at a
    have b := Finset.sum_range_succ' K M
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [zero_add] at a
    linarith
  rw [s1] at a1
  rw [h6, s2]
  unfold portArrive
  linarith

omit P hB in
/-- **A long run behind a single link, some of whose parts do not fit.**  As `rowLengths_long`; the two ends cost a constant `5 o` more.  The robot leaves out one link of each full cut on the way through. -/
theorem doorWalks_long (h : ∀ i ≤ N, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i))
    (hd : ∀ i, 0 < i → i < N → p i ≠ q i) (hs : ∑ j ∈ Finset.range N, fullCutsBonus (k j) ≤ N / 8000) (hL : ∑ j ∈ Finset.range (N + 1), rowLengthsLoss N o L g κ j ≤ N * o / 400) (h0 : 0 ≤ κ 0) (hN : 0 ≤ κ N)
    {g' κ' L' : ℝ} (g0 : 0 ≤ g') (h1 : g' ≤ (149 / 10000 * N - 5) * o) (L0 : 0 ≤ L') (h2 : N * (2 * fullCutsBand * o - o) + N * o / 50000000000 + N * o / 200 + 4 * o ≤ L') (k0 : 0 ≤ κ') (k1 : κ' ≤ (4875 / 10000 * N - 4) * o) :
    FullCutsPart G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' (9 / 5 * o) (portTour G N p q (9 / 5 * o) o (rowLengthsLow N o L g κ Y) (portKap N o)) := by
  classical
  have F := X.frame
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have N2 := X.some
  have No : 0 ≤ N * o := by positivity
  have H0 : 0 ≤ 9 / 5 * o := by linarith
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).off.memp, (h i hi).off.memq⟩
  have hs' := mul_le_mul_of_nonneg_right hs o0.le
  have s0 : 0 ≤ (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o := mul_nonneg (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) o0.le
  have u0 : ∀ i, 0 ≤ portKap N o i ∧ portKap N o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
  have run := fun B (hB : growthNodes N S ⊆ B) i (hi' : i ≤ N) => (h i hi').run B ((growth_sub hi' S).trans hB)
  have sub := fun B (hB : growthNodes N S ⊆ B) i (hi' : i ≤ N) => (growth_sub hi' S).trans hB
  have R := fun B (hB : growthNodes N S ⊆ B) => X.core (run B hB) (sub B hB)
  have L1 : ∀ i ≤ N, 0 ≤ L i := fun i hi => (run _ subset_rfl i hi).posL
  have g1 : ∀ i ≤ N, 0 ≤ g i := fun i hi => by have := (run _ subset_rfl i hi).posW; unfold threeW at this; linarith
  -- the numbers with which the odd parts enter
  let s : ℕ → ℝ := fun i => if RowLengthsOdd N o L g κ i then 13 / 10 * o else 0
  let e : ℕ → ℝ := fun i => if RowLengthsOdd N o L g κ i then L i / 2 else 0
  let Lf : ℕ → ℝ := fun i => if RowLengthsOdd N o L g κ i then 0 else L i
  let gf : ℕ → ℝ := fun i => if RowLengthsOdd N o L g κ i then 0 else g i
  let Zf : ℕ → (Sym2 V → ℝ) → ℝ := fun i w => Y i w + e i
  let Zs : ℕ → (Sym2 V → ℝ) → ℝ := rowLengthsLow N o L g κ Y
  have eZ : ∀ i w, Zs i w = Y i w - s i := fun _ _ => rfl
  have num : ∀ i ≤ N, 0 ≤ s i ∧ 0 ≤ e i ∧ 0 ≤ Lf i ∧ 0 ≤ gf i ∧ gf i ≤ g i + 2 * e i ∧ L i ≤ 2 * e i + Lf i ∧ e i + s i = rowLengthsLoss N o L g κ i ∧ portKap N o i - s i ≤ κ i := fun i hi' => by
    have a1 := L1 i hi'
    have a2 := g1 i hi'
    have a3 := (h i hi').gap
    have a5 := (u0 i).2
    by_cases c : RowLengthsOdd N o L g κ i
    · simp only [s, e, Lf, gf, rowLengthsLoss, ite_eq_left c]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩ <;> linarith
    · simp only [s, e, Lf, gf, rowLengthsLoss, ite_eq_right c]
      refine ⟨le_rfl, le_rfl, a1, a2, by linarith, by linarith, by ring, ?_⟩
      unfold portKap; split_ifs with d
      · rw [sub_zero]; by_contra hk; exact c ⟨d, fun u => hk u.2⟩
      · have : i = 0 ∨ i = N := by omega
        rcases this with rfl | rfl <;> linarith
  have inner : ∀ i, 0 < i → i < N → Lf i + gf i ≤ 23 / 20 * o := fun i a b => by
    by_cases c : RowLengthsOdd N o L g κ i
    · simp only [Lf, gf, ite_eq_left c]; linarith
    · simp only [Lf, gf, ite_eq_right c]; by_contra hk; exact c ⟨⟨a, b⟩, fun u => hk u.1⟩
  have hi' : ∀ {j}, j ∈ Finset.range (N + 1) → j ≤ N := fun hj => by have := Finset.mem_range.1 hj; omega
  have sums0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), s j := Finset.sum_nonneg fun j hj => (num j (hi' hj)).1
  have sums1 : ∑ j ∈ Finset.range (N + 1), s j ≤ N * o / 400 := (Finset.sum_le_sum fun j hj => by obtain ⟨-, a, -, -, -, -, b, -⟩ := num j (hi' hj); linarith).trans hL
  have lowZ : ∀ w, missLow G N p q (9 / 5 * o) (fun _ => o) Zs w = missLow G N p q (9 / 5 * o) (fun _ => o) Y w - ∑ j ∈ Finset.range (N + 1), s j := fun w => by
    unfold missLow; simp only [eZ, Finset.sum_sub_distrib]; ring
  let T := fullCutsThin G N q k
  have back : ∀ B x y, BranchLink T B x y → BranchLink G B x y := fun B x y h => ⟨(fullCuts_thin_adj.1 h.1).1, h.2⟩
  have parts : ∀ B, growthNodes N S ⊆ B → ∀ i ≤ N, MixedRun T B lo hi (S i) (p i) (q i) (A i) (threeW (gf i)) (Lf i) (Zf i) := fun B hB i hi' => by
    have K := (h i hi').run (S i) subset_rfl
    obtain ⟨-, -, n1, n2, n3, n4, -, -⟩ := num i hi'
    have sub := (growth_sub hi' S).trans hB
    have hG : ∀ x y, BranchLink G (S i) x y → BranchLink T B x y := fun x y l => ⟨fullCuts_thin_adj.2 ⟨l.1, fullCuts_drop_inside F hm hi' l.2.1 l.2.2⟩, sub l.2.1, sub l.2.2⟩
    have ok : ∀ w, GrowthOk T B lo hi w → GrowthOk G (S i) lo hi w := fun w hw => fullCuts_ok_sub hG hw
    have w1 : ∀ w, growthThru (A i) (threeW (g i)) (Y i) w ≤ growthThru (A i) (threeW (gf i)) (Zf i) w := fun w => by
      rw [threeRow_thru, threeRow_thru]; simp only [Zf]; linarith
    have w2 : ∀ w, 2 * Y i w - A i / 5000 + L i ≤ 2 * Zf i w - A i / 5000 + Lf i := fun w => by simp only [Zf]; linarith
    exact ⟨K.memp, K.memq, K.posA, by unfold threeW; linarith, n1, (fullCuts_plan_sub K.thru hG sub ok).mono (fun _ h => h) subset_rfl fun w _ => w1 w, (fullCuts_plan_sub K.back hG sub ok).mono (fun _ h => h) subset_rfl fun w _ => w1 w,
      (fullCuts_plan_sub K.loop hG sub ok).mono (fun _ h => h) subset_rfl fun w _ => w2 w, (fullCuts_plan_sub K.pool hG sub ok).mono (fun _ h => h) subset_rfl fun w _ => w2 w⟩
  have open_ : ∀ i, 0 < i → i < N → ThreeOpen (fullCutsKind N k i) := fun i a b => by
    by_cases c : 0 < i ∧ i + 1 < N ∧ k i = .full
    · rw [fullCuts_kind_full c.2.2 ⟨c.1, c.2.1⟩]; exact Or.inr (Or.inr rfl)
    · rw [fullCuts_kind_same c]; exact X.opened i a b
  have poor : ∀ i, 0 < i → i + 1 < N → fullCutsKind N k i = .pair ∨ fullCutsKind N k i = .three := fun i a b => by
    by_cases c : k i = .full
    · exact Or.inr (fullCuts_kind_full c ⟨a, b⟩)
    · rw [fullCuts_kind_same fun d => c d.2.2]
      exact (X.opened i a (by omega)).resolve_left c
  have cutT : ∀ i < N, MissCut T p q i (fullCutsKind N k i) := fun i hi' => fullCuts_thin_cut F hm hd hi'
  have k00 : fullCutsKind N k 0 = .into := by rw [fullCuts_kind_same (by omega)]; exact X.door
  have rowT : ∀ B, growthNodes N S ⊆ B → ThreeRowCore T B lo hi N S p q A Lf gf Zf (fun _ => o) (fun _ => 2 * fullCutsBand * o) (fullCutsKind N k) (9 / 5 * o) := fun B hB => by
    refine ⟨fun i hi' => parts B hB i hi'.le, (R B hB).mem, (R B hB).pos, (R B hB).up, cutT, fun i hi' a ha => ?_, fun i hi' x y hx hy a => (R B hB).range i hi' x y hx hy (fullCuts_thin_adj.1 a).1, (R B hB).cap⟩
    have c := cutT i hi'
    by_cases i0 : i = 0
    · subst i0
      rw [k00] at c
      obtain ⟨b, b', c1, c2⟩ := c
      exact ⟨b, c1.left, (c2 a ha).1⟩
    · exact (closed_open_ends c (open_ i (Nat.pos_of_ne_zero i0) hi')).1 a ha
  have P : ∀ B, growthNodes N S ⊆ B → PortCore T B lo hi N S p q A Lf gf (portKap N o) Zf o (2 * fullCutsBand * o) (fullCutsKind N k) (9 / 5 * o) := fun B hB =>
    ⟨rowT B hB, t1, fun i _ => (u0 i).1, fun i a b => ⟨inner i a b, by unfold portKap; rw [ite_eq_left ⟨a, b⟩]⟩, poor⟩
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => growth_sub hi S (hm i hi).1
  -- the three offline comparisons
  have low : ∀ w, GrowthOk G (growthNodes N S) lo hi w → missLow G N p q (9 / 5 * o) (fun _ => o) Y w - ∑ j ∈ Finset.range (N + 1), s j ≤ portTour G N p q (9 / 5 * o) o Zs (portKap N o) w := fun w hw => by
    rw [← lowZ]
    exact (closed_ge_low (Z := Zs) (X := Zs) (C := fun i w => Zs i w + portKap N o i) (D := fun i w => Zs i w + portKap N o i) F hm hw fun i hi =>
      ⟨le_rfl, le_add_of_nonneg_right (u0 i).1, by linarith [(h i hi).posH, (u0 i).1]⟩).1
  have high : ∀ w, GrowthOk G (growthNodes N S) lo hi w → portTour G N p q (9 / 5 * o) o Zs (portKap N o) w ≤ missLow G N p q (9 / 5 * o) (fun _ => o) Y w + 51 / 100 * (N * o) := fun w hw => by
    have sumκ : ∑ i ∈ Finset.range (N + 1), portKap N o i ≤ 3 / 10 * (N * o) := by
      rw [Finset.sum_range_succ', show portKap N o 0 = 0 by simp [portKap], add_zero]
      have := Finset.sum_le_card_nsmul (Finset.range N) (fun i => portKap N o (i + 1)) (3 / 10 * o) fun i _ => (u0 _).2
      rw [Finset.card_range, nsmul_eq_mul] at this
      linarith
    have a := rowLengths_shift (G := G) (p := p) (q := q) (H' := (9 / 5 * o)) (ω := fun _ => o) (w := w) (X := Zs) (C := fun i w => Zs i w + portKap N o i) (D := fun i w => Zs i w + portKap N o i)
      (X' := Y) (C' := fun i w => Y i w + portKap N o i) (D' := fun i w => Y i w + portKap N o i) (a := fun _ => 0) (N := N) fun i hi => by
        have := (num i hi).1
        have := eZ i w
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    have b := fullCuts_core_walk_le (κ := portKap N o) (R _ subset_rfl) t1 (fun i _ => (u0 i).1) hw
    rw [Finset.sum_const_zero, add_zero] at a
    unfold portTour at b ⊢
    linarith
  have charge : ∀ w, portTour G N p q (9 / 5 * o) o Zf (portKap N o) w ≤ portTour G N p q (9 / 5 * o) o Zs (portKap N o) w + N * o / 400 := fun w => by
    refine (rowLengths_shift (a := rowLengthsLoss N o L g κ) fun i hi => ?_).trans (add_le_add_right hL _)
    obtain ⟨-, -, -, -, -, -, a, -⟩ := num i hi
    have := eZ i w
    simp only [Zf]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have ok : ∀ B w, growthNodes N S ⊆ B → GrowthOk G B lo hi w → GrowthOk G (growthNodes N S) lo hi w := fun B w hB hw a b h => hw a b ⟨h.1, hB h.2.1, hB h.2.2⟩
  have sum0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), A j := Finset.sum_nonneg fun j hj => (run _ subset_rfl j (hi' hj)).posA
  have sumg : 0 ≤ ∑ j ∈ Finset.range (N + 1), gf j := Finset.sum_nonneg fun j hj => (num j (hi' hj)).2.2.2.1
  have paid : ∀ A g : ℕ → ℝ, portPaid N A g 0 = (∑ j ∈ Finset.range (N + 1), A j) / 5000 + ∑ j ∈ Finset.range (N + 1), g j := fun A g => by
    unfold portPaid; rw [← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_div]
  have κ1 : ∀ i ≤ N, portKap N o i ≤ 99 / 100 * o := fun i _ => by linarith [(u0 i).2]
  have weight : ∀ B, growthNodes N S ⊆ B → ∀ w, GrowthOk T B lo hi w → ∀ i, 0 < i → i < N → (∀ x, ∃ y, portWeight T p q o w i x y ≤ 2 * fullCutsBand * o) ∧ ∀ y, ∃ x, portWeight T p q o w i x y ≤ 2 * fullCutsBand * o := fun B hB w hw i a b => by
    obtain ⟨c1, c2⟩ := closed_open_ends (cutT i b) (open_ i a b)
    refine ⟨fun x => ?_, fun y => ?_⟩
    · obtain ⟨v, hv, l⟩ := c1 _ (port_pair p q i x).left
      obtain ⟨y, rfl, -⟩ := closed_port hv
      exact ⟨y, ((P B hB).weight b hw x y).2 l⟩
    · obtain ⟨v, hv, l⟩ := c2 _ (port_pair p q (i + 1) y).left
      obtain ⟨x, rfl, -⟩ := closed_port hv
      exact ⟨x, ((P B hB).weight b hw x y).2 l⟩
  have heavy0 : ∀ B, growthNodes N S ⊆ B → ∀ w, GrowthOk T B lo hi w → ∀ x y, portWeight T p q o w 0 x y ≤ 4 * o := fun B hB w hw x y => by
    by_cases l : PortLink T p q 0 x y
    · linarith [((P B hB).weight F.some hw x y).2 l]
    · rw [port_weight_not l]
  refine ⟨fun B hB => ⟨mem 0 (Nat.zero_le _), mem N le_rfl, by unfold fullCutsAll; linarith, by unfold threeW; linarith, L0, ?_, ?_, ?_, ?_⟩, ?_, H0, by linarith, fun w hw => ?_⟩
  · have wT : ∀ w, GrowthOk G B lo hi w → GrowthOk T B lo hi w := fun w hw => fullCuts_ok_sub (back B) hw
    have st : ThreeRowStop T B lo hi N S p q A gf Zf (p N) := fun a ha => by
      have W := fun {a a'} (h : GrowthPair p q N a a') => doorWalks_last_walk (parts B hB N le_rfl) h
      rcases ha with rfl | rfl
      · have := W (a := p N) (a' := q N) (Or.inl ⟨rfl, rfl⟩)
        rwa [← X.last] at this
      · exact W (Or.inr ⟨rfl, rfl⟩)
    refine (fullCuts_plan_sub ((P B hB).through st F.some) (back B) subset_rfl wT).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := doorWalks_arrive_le X (Y := Zf) hm (ok B w hB hw) (fun i _ => (u0 i).1) κ1 (fun i a b y => weight B hB w (wT w hw) i a b |>.2 y) fun x y => heavy0 B hB w (wT w hw) x y
    have := charge w
    rw [threeRow_thru, paid]
    unfold fullCutsAll; linarith
  · have wT : ∀ w, GrowthOk G B lo hi w → GrowthOk T B lo hi w := fun w hw => fullCuts_ok_sub (back B) hw
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have M0 : 0 < M := by omega
    have XT : DoorWalksLayout T lo hi (M + 1) S p q o (fullCutsKind (M + 1) k) :=
      ⟨⟨o0, cutT, fun i hi' => (Nat.eq_zero_or_pos i).elim (fun e => Or.inr (by rw [e]; exact k00)) fun e => Or.inl (open_ i e hi'), fun i hi' x y hx hy a => X.low i hi' x y hx hy (fullCuts_thin_adj.1 a).1, fun i hi' x y hx hy a => X.high i hi' x y hx hy (fullCuts_thin_adj.1 a).1,
        X.apart, fun i j hij hj x hx y hy a => X.only i j hij hj x hx y hy (fullCuts_thin_adj.1 a).1⟩, X.some, X.first, X.last, k00, open_⟩
    let z : (Sym2 V → ℝ) → ℝ := fun w => (4 * o + (2 * Zf 0 w - A 0 / 5000) + (2 * Zf 1 w - A 1 / 5000 + 23 / 20 * o)) / 2
    have PR : PortCore T B lo hi M (fun j => if j = M then S 1 ∪ S 0 else S (M + 1 - j)) (fun j => q (M + 1 - j)) (fun j => p (M + 1 - j)) (fun j => if j = M then 0 else A (M + 1 - j)) (fun j => Lf (M + 1 - j)) (fun j => if j = M then 0 else gf (M + 1 - j))
        (fun j => portKap (M + 1) o (M + 1 - j)) (fun j w => if j = M then z w else Zf (M + 1 - j) w) o (2 * fullCutsBand * o) (fun j => (fullCutsKind (M + 1) k (M - j)).rev) (9 / 5 * o) := by
      refine ⟨doorWalks_rev (rowT B hB) open_ (parts B hB _ le_rfl), t1, fun i _ => (u0 _).1, fun i a b => ?_, fun i a b => ?_⟩
      · have := inner (M + 1 - i) (by omega) (by omega)
        simp only [ite_eq_right b.ne]
        exact ⟨this, by unfold portKap; rw [ite_eq_left (by omega)]⟩
      · rcases poor (M - i) (by omega) (by omega) with e | e <;> rw [e]
        exacts [Or.inl rfl, Or.inr rfl]
    -- from both ports of part `1` home
    have home : ThreeRowStop T B lo hi M (fun j => if j = M then S 1 ∪ S 0 else S (M + 1 - j)) (fun j => q (M + 1 - j)) (fun j => p (M + 1 - j)) (fun j => if j = M then 0 else A (M + 1 - j)) (fun j => if j = M then 0 else gf (M + 1 - j)) (fun j w => if j = M then z w else Zf (M + 1 - j) w) (p 0) := fun a ha => by
      have e1 : M + 1 - M = 1 := by omega
      simp only [e1] at ha
      simp only [ite_true]
      obtain ⟨d, d', hd', l, -⟩ := doorWalks_door XT (parts B hB) (sub B hB)
      have node := (doorWalks_run_walk (parts B hB 0 (Nat.zero_le _))).1
      rw [← X.first] at node
      have out := doorRuns_back l node
      have lk : ∀ w, GrowthOk T B lo hi w → w s(p 0, d) ≤ 2 * fullCutsBand * o := fun w hw => ((rowT B hB).lim (Nat.succ_pos M) hw (Or.inl rfl) hd'.left l.1).2
      have n0 := (num 0 (Nat.zero_le _)).2.2.2.1
      have n1 := (num 1 (by omega)).2.2.2.1
      have i1 := inner 1 one_pos (by omega)
      have Q1 := parts B hB 1 (by omega)
      rcases miss_port hd' ha.symm with rfl | rfl
      · have rd : GrowthPlan T B (GrowthOk T B lo hi) a a (S 1) fun w => 2 * Zf 1 w - A 1 / 5000 + Lf 1 := by
          rcases hd' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [exact Q1.loop; exact Q1.pool]
        refine rd.seq (U₂ := S 0) (fun _ => out.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) fun v hv => Finset.mem_union.1 hv
        have := lk w hw.1
        simp only [z]; linarith
      · have wk : GrowthPlan T B (GrowthOk T B lo hi) a d (S 1) fun w => 2 * Zf 1 w - A 1 / 5000 - gf 1 := by
          rcases hd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (doorWalks_run_walk Q1).2; exact (doorWalks_run_walk Q1).1]
        refine wk.seq (U₂ := S 0) (fun _ => out.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) fun v hv => Finset.mem_union.1 hv
        have := lk w hw.1
        simp only [z]; linarith
    have go := PR.through home M0
    simp only [Nat.sub_zero, ← X.last] at go
    refine (fullCuts_plan_sub go (back B) subset_rfl wT).mono (fun _ h => h) doorWalks_rev_nodes fun w hw => ?_
    have r := doorWalks_return_le X (Y := Zf) (z := fun j w => if j = M then z w else Zf (M + 1 - j) w) rfl hm (ok B w hB hw) (fun i _ => (u0 i).1) κ1 (fun i hi' => by simp only [ite_eq_right hi'.ne]) fun i a b y => (weight B hB w (wT w hw) i a b).1 y
    have ch := charge w
    have pd : portPaid M (fun j => if j = M then 0 else A (M + 1 - j)) (fun j => if j = M then 0 else gf (M + 1 - j)) 0 = (∑ j ∈ Finset.range M, A (j + 1 + 1)) / 5000 + ∑ j ∈ Finset.range M, gf (j + 1 + 1) := by
      unfold portPaid
      rw [← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_range_reflect (fun j => A (j + 1 + 1) / 5000 + gf (j + 1 + 1))]
      simp only [ite_true, zero_div, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      simp only [ite_eq_right hj.ne]
      rw [show M - 1 - j + 1 + 1 = M + 1 - j by omega]
    have sg : 0 ≤ ∑ j ∈ Finset.range M, gf (j + 1 + 1) := Finset.sum_nonneg fun j hj => (num _ (by have := Finset.mem_range.1 hj; omega)).2.2.2.1
    rw [threeRow_thru, pd]
    unfold fullCutsAll
    rw [Finset.sum_range_succ' A (M + 1), Finset.sum_range_succ' (fun j => A (j + 1)) M]
    simp only [ite_true, z, zero_add]
    push_cast at *
    linarith
  · refine (doorWalks_round X (run B hB) (sub B hB) (f := fun w => 2 * portTour G N p q (9 / 5 * o) o Zs (portKap N o) w - fullCutsAll N A o / 5000 + L') fun w hw => ?_).1
    have := low w (ok B w hB hw)
    unfold fullCutsAll; linarith
  · refine (doorWalks_round X (run B hB) (sub B hB) (f := fun w => 2 * portTour G N p q (9 / 5 * o) o Zs (portKap N o) w - fullCutsAll N A o / 5000 + L') fun w hw => ?_).2
    have := low w (ok B w hB hw)
    unfold fullCutsAll; linarith
  · have K : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Zs i) (fun w => Zs i w + portKap N o i) (fun w => Zs i w + portKap N o i) := fun i hi' => by
      have O := (h i hi').off
      obtain ⟨n1, -, -, -, -, -, -, n2⟩ := num i hi'
      exact ⟨O.memp, O.memq, fun w hw μ U he => le_trans (by linarith [eZ i w]) (O.walk w hw μ U he), fun w hw μ U he J => le_trans (by linarith [eZ i w, le_max_right 0 (κ i)]) (O.round w hw μ U he J),
        fun w hw μ U he => le_trans (by linarith [eZ i w]) (O.split w hw μ U he)⟩
    have C := closed_row F K
    have gap : ∀ w, GrowthOk G (growthNodes N S) lo hi w →
        portTour G N p q (9 / 5 * o) o Zs (portKap N o) w + κ' ≤ closedRound G N p q (9 / 5 * o) (fun _ => o) Zs (fun i w => Zs i w + portKap N o i) (fun i w => Zs i w + portKap N o i) w ∧
        portTour G N p q (9 / 5 * o) o Zs (portKap N o) w + κ' ≤ closedSplit G N p q (9 / 5 * o) (fun _ => o) Zs (fun i w => Zs i w + portKap N o i) (fun i w => Zs i w + portKap N o i) w := fun w hw => by
      obtain ⟨b, c⟩ := closed_round_ge (z := fun i => Zs i w) (X := Zs) (C := fun i w => Zs i w + portKap N o i) (D := fun i w => Zs i w + portKap N o i) F hm hw (fun i _ =>
        ⟨le_rfl, le_add_of_nonneg_right (u0 i).1, le_add_of_nonneg_right (u0 i).1⟩) (M := 2 * o) fun i _ => (min_le_right _ _).trans (min_le_right _ _)
      have s : N * o ≤ ∑ i ∈ Finset.range N, missCut G p q (9 / 5 * o) (fun _ => o) i w := by
        simpa using Finset.card_nsmul_le_sum (Finset.range N) (fun i => missCut G p q (9 / 5 * o) (fun _ => o) i w) o fun i hi' => closed_miss_ge F hm hw (Finset.mem_range.1 hi')
      have u := high w hw
      have v := lowZ w
      unfold missLow at u v
      constructor <;> linarith
    rw [max_eq_right k0]
    exact ⟨C.memp, C.memq, C.walk, fun w hw μ U he J => (gap w hw).1.trans (C.round w hw μ U he J), fun w hw μ U he => (gap w hw).2.trans (C.split w hw μ U he)⟩
  · have a := high w hw
    have b := fullCuts_low_two (H' := (9 / 5 * o)) (o := o) h hw
    unfold fullCutsAll; linarith

end Light
section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ} {k : ℕ → MissKind}

/-- **The numbers of a run of open cuts, for any number of parts.**  As `oneSidedMix_numbers`, but the run begins behind a single link. -/
theorem doorWalks_numbers (K : DoorWalksLayout G lo hi (M + 1) S p q o k)
    (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) (Q : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (Ah i) (L i) (g i) (κ i) o (Yh i))
    (mid : ∀ j < M, OneSidedMixInv o (L (j + 1)) (g (j + 1)) (κ (j + 1))) (ends : ∀ i, (i = 0 ∨ i = M + 1) → L i = 0 ∧ g i = 0 ∧ κ i = 0) (ne : ∀ i, 0 < i → i < M + 1 → p i ≠ q i) :
    ∃ L' g' κ' Y' Yh', FullCutsPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (fullCutsAll (M + 1) A o) L' g' κ' (9 / 5 * o) Y' ∧
      FullCutsPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (fullCutsAll (M + 1) Ah o) L' g' κ' (9 / 5 * o) Yh' ∧
      (0 ≤ L' ∧ 2 / 100000 * L' + (M * o + o) / 900000000 ≤ g' ∧ 3 / 100000 * (L' - max 0 κ' / 2) + 6 / 100000 * o + (M * o + o) / 900000000 ≤ g') ∧
      (∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → Y' w ≤ Yh' w + ∑ i ∈ Finset.range (M + 1 + 1), (Y i w - Yh i w) ∧ Yh' w ≤ ∑ i ∈ Finset.range (M + 1 + 1), Yh i w + 26 / 10 * (M * o + o)) ∧
      (0 ≤ κ' ∨ Yh' = missLow G (M + 1) p q (9 / 5 * o) (fun _ => o) Yh) := by
  have h0 : 0 < o := K.pos
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have Mo : 0 ≤ M * o := by positivity
  have up : 2 * fullCutsBand * o ≤ 201 / 100 * o := by unfold fullCutsBand; linarith
  have eN : ((M + 1 : ℕ) : ℝ) * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (M * o + o) := by unfold fullCutsBand; push_cast; ring
  have eN' : ((M + 1 : ℕ) : ℝ) * o = M * o + o := by push_cast; ring
  obtain ⟨z1, z2, z3⟩ := ends 0 (Or.inl rfl)
  obtain ⟨z4, z5, z6⟩ := ends (M + 1) (Or.inr rfl)
  have e0 := rowLengths_gain_zero h0
  set Γ : ℝ := ∑ j ∈ Finset.range M, rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)) with hΓ
  set D : ℝ := ∑ j ∈ Finset.range M, max 0 (-κ (j + 1)) with hD
  set E : ℝ := ∑ j ∈ Finset.range M, rowLengthsLoss (M + 1) o L g κ (j + 1) with hE
  have s1 : 1 / 2 * o + Γ ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) := by
    rw [Finset.sum_range_succ', z1, z2]; linarith
  have s2 : 1 / 2 * o + Γ ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)) := by
    rw [Finset.sum_range_succ, z4, z5]; linarith
  have s3 : ∑ j ∈ Finset.range (M + 1 + 1), max 0 (-κ j) = D := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', z3, z6]; simp [hD]
  have s4 : ∑ j ∈ Finset.range (M + 1 + 1), rowLengthsLoss (M + 1) o L g κ j = E := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp [hE, rowLengthsLoss, RowLengthsOdd]
  -- what the parts between the ends gain together
  have f1 : (2 / 100000 - 63 / 100000000000) * (M * o) + 1 / 1000000 * E ≤ Γ := by
    have := Finset.sum_le_sum (s := Finset.range M) (f := fun j => (2 / 100000 - 63 / 100000000000) * o + 1 / 1000000 * rowLengthsLoss (M + 1) o L g κ (j + 1)) fun j hj => by
      have J := mid j (Finset.mem_range.1 hj)
      show _ ≤ rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1))
      unfold rowLengthsLoss
      split_ifs with u
      · exact J.gain_odd h0 u.2
      · rw [mul_zero, add_zero]; exact J.gain h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have f2 : 17 / 1000000 * (M * o) + 15 / 1000000 * D ≤ Γ := by
    have := Finset.sum_le_sum (s := Finset.range M) (f := fun j => 17 / 1000000 * o + 15 / 1000000 * max 0 (-κ (j + 1))) fun j hj => (mid j (Finset.mem_range.1 hj)).gain_gap h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have E0 : 0 ≤ E := Finset.sum_nonneg fun j hj => by
    have := (mid j (Finset.mem_range.1 hj)).1
    unfold rowLengthsLoss; split_ifs <;> linarith
  have D0 : 0 ≤ D := Finset.sum_nonneg fun j _ => le_max_left _ _
  have cuts : ∀ w, ∑ j ∈ Finset.range (M + 1), missCut G p q (9 / 5 * o) (fun _ => o) j w ≤ 2 * (M * o + o) := fun w => by
    refine (Finset.sum_le_card_nsmul _ _ (2 * o) fun j _ => (min_le_right _ _).trans (min_le_right _ _)).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  by_contra hn
  -- the least-link bound; `b o` is what the full cuts save on a round trip
  have light : ∀ b : ℝ, 0 ≤ b → b ≤ ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) → 0 ≤ (1 + 1 / 4000000000) * (M * o + o) - b * o →
      2 / 100000 * ((1 + 1 / 4000000000) * (M * o + o) - b * o + 4 * o) + (M * o + o) / 900000000 ≤ 1 / 2 * o + Γ → False := fun b b0 hb l0 key => by
    have hb' := mul_le_mul_of_nonneg_right hb h0.le
    have b1 := mul_nonneg b0 h0.le
    have N := fun {A : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) =>
      doorWalks_light (g' := 1 / 2 * o + Γ) (κ' := max (-(9 / 5 * o)) (M * o + o - D - 4 * o)) (L' := (1 + 1 / 4000000000) * (M * o + o) - b * o + 4 * o) K P (by linarith) s1 s2 (by linarith)
        (by rw [eN, eN']; linarith) (le_max_left _ _) ((max_choice _ _).imp id fun e => by rw [e, s3, eN'])
    refine hn ⟨_, _, _, _, _, N P, N Q, ⟨by linarith, key, ?_⟩, fun w _ => ⟨?_, ?_⟩, Or.inr rfl⟩
    · linarith [le_max_right (-(9 / 5 * o)) (M * o + o - D - 4 * o), le_max_right 0 (max (-(9 / 5 * o)) (M * o + o - D - 4 * o))]
    · unfold missLow; rw [Finset.sum_sub_distrib]; linarith
    · unfold missLow; linarith [cuts w]
  by_cases hM : M < 1000
  · have : (M : ℝ) * o ≤ 1000 * o := mul_le_mul_of_nonneg_right (by exact_mod_cast hM.le) h0.le
    exact light 0 le_rfl (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) (by linarith) (by linarith)
  have big : 1000 * o ≤ M * o := mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hM) h0.le
  by_cases hs : ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) ≤ ((M + 1 : ℕ) : ℝ) / 8000
  swap
  · have e : ((M + 1 : ℕ) : ℝ) / 8000 * o = (M * o + o) / 8000 := by rw [← eN']; ring
    exact light _ (by positivity) (not_le.1 hs).le (by rw [e]; linarith) (by rw [e]; linarith)
  by_cases hl : E ≤ (M * o + o) / 400
  swap
  · have hl := not_le.1 hl
    exact light 0 le_rfl (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) (by linarith) (by linarith)
  -- a long run with few full cuts, in which few parts do not fit
  have N := fun {A : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) =>
    doorWalks_long (g' := 149 / 10000 * (M * o + o) - 5 * o) (κ' := 4875 / 10000 * (M * o + o) - 4 * o) (L' := (1 + 1 / 4000000000) * (M * o + o) + (M * o + o) / 200 + 4 * o)
      K P ne hs (by rw [s4, eN']; exact hl) z3.ge z6.ge (by linarith) (le_of_eq (by rw [← eN']; ring)) (by linarith) (by rw [eN, eN']; linarith) (by linarith) (le_of_eq (by rw [← eN']; ring))
  have κ0 : 0 ≤ 4875 / 10000 * (M * o + o) - 4 * o := by linarith
  refine hn ⟨_, _, _, _, _, N P, N Q, ⟨by linarith, by linarith, by rw [max_eq_right κ0]; linarith⟩, fun w hw => ⟨?_, ?_⟩, Or.inl κ0⟩
  · refine rowLengths_shift (a := fun i => Y i w - Yh i w) fun i _ => ?_
    simp only [rowLengthsLow]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have u0 : ∀ i, 0 ≤ portKap (M + 1) o i ∧ portKap (M + 1) o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
    have a := rowLengths_shift (G := G) (p := p) (q := q) (H' := 9 / 5 * o) (ω := fun _ => o) (w := w) (X := rowLengthsLow (M + 1) o L g κ Yh) (C := fun i w => rowLengthsLow (M + 1) o L g κ Yh i w + portKap (M + 1) o i)
      (D := fun i w => rowLengthsLow (M + 1) o L g κ Yh i w + portKap (M + 1) o i) (X' := Yh) (C' := fun i w => Yh i w + portKap (M + 1) o i) (D' := fun i w => Yh i w + portKap (M + 1) o i) (a := fun _ => 0) (N := M + 1) fun i _ => by
        classical
        have : (0 : ℝ) ≤ if RowLengthsOdd (M + 1) o L g κ i then 13 / 10 * o else 0 := by split_ifs <;> linarith
        simp only [rowLengthsLow]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    have b := fullCuts_core_walk_le (κ := portKap (M + 1) o) (K.core (B := growthNodes (M + 1) S) (fun i hi => (Q i hi).run _ (growth_sub hi S)) fun i hi => growth_sub hi S) up (fun i _ => (u0 i).1) hw
    have sumκ : ∑ i ∈ Finset.range (M + 1 + 1), portKap (M + 1) o i ≤ 3 / 10 * (M * o + o) := by
      rw [Finset.sum_range_succ', show portKap (M + 1) o 0 = 0 by simp [portKap], add_zero]
      have := Finset.sum_le_card_nsmul (Finset.range (M + 1)) (fun i => portKap (M + 1) o (i + 1)) (3 / 10 * o) fun i _ => (u0 _).2
      rw [Finset.card_range, nsmul_eq_mul] at this
      push_cast at this; linarith
    have c := cuts w
    rw [Finset.sum_const_zero, add_zero] at a
    rw [eN'] at b
    unfold portTour missLow at *
    linarith


/-- **Round trips from the node before the door**, against all closed offline tours: the plan of `DoorRunsRow.circle`. -/
theorem doorWalks_loop (X : DoorWalksLayout G lo hi N S p q o k)
    (P : ∀ i ≤ N, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) :
    ∃ T : (Sym2 V → ℝ) → ℝ, (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) T) ∧
      ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Even (closedDeg (growthNodes N S) μ (p 0)) → ClosedJoin (growthNodes N S) (p 0) (p N) μ → T w ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w := by
  have o0 := X.pos
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(P i hi).off.memp, (P i hi).off.memq⟩
  refine ⟨fun w => ∑ j ∈ Finset.range (N + 1), F j w + ∑ j ∈ Finset.range N, doorRunsCut G p q o j w, fun B hB => ?_, fun w hw μ U E J => ?_⟩
  · refine (X.row hm hB fun i hi {a a'} h => ?_).circle X.last
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(P i hi).thru B ((growth_sub hi S).trans hB), (P i hi).back B ((growth_sub hi S).trans hB)]
  · have C := closed_row X.frame (hi := hi) (X := Yh) (C := fun i w => Yh i w + max 0 (κ i)) (D := fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) fun i hi =>
      ⟨(P i hi).low.memp, (P i hi).low.memq, (P i hi).low.walk, (P i hi).low.round, fun w hw μ U E => by
        rw [div_le_iff₀' (by linarith)]
        linarith [(P i hi).split w hw μ U E]⟩
    have cost := fun i (hi' : i < N) => by
      have a := (X.port hm subset_rfl hw hi' (Or.inl rfl)).1
      have b := (X.port hm subset_rfl hw hi' (Or.inr rfl)).1
      exact doorRuns_cost_le o0 β1 a.1 b.1 a.2 b.2 (doorRuns_miss (G := G) (p := p) (q := q) (i := i) (w := w) o0)
    refine (doorRuns_against (X := Yh) (C := fun i w => Yh i w + max 0 (κ i)) (D := fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) (W := fun i => F i w) (K := fun i => doorRunsCut G p q o i w) X.frame hm hw β1 (fun i hi => ?_)
      (fun i hi => (cost i hi).1) fun i hi _ => (cost i hi).2).trans (mul_le_mul_of_nonneg_left (C.round w hw μ U E J) (by linarith))
    have a := (P i hi).walk w (port_row_sub hi hw)
    have b := mul_nonneg (by linarith : 0 ≤ oneSidedMixRatio) (le_max_left 0 (κ i))
    refine ⟨a, by rw [mul_add]; linarith, ?_⟩
    rw [mul_div_cancel₀ _ (by linarith : oneSidedMixRatio ≠ 0)]; linarith

omit [DecidableEq V] in
/-- The run without the link, read from its node: parts `M + 1, …, 1`. -/
theorem DoorWalksLayout.rest (X : DoorWalksLayout G lo hi (M + 1) S p q o k) :
    DoorRunsCuts G lo hi M (fun j => S (M + 1 - j)) (fun j => q (M + 1 - j)) (fun j => p (M + 1 - j)) o fun j => (k (M - j)).rev := by
  have F := doorRuns_frame_rev X.frame
  have e : ∀ {i}, i < M → M + 1 - i = M - i + 1 ∧ M + 1 - (i + 1) = M - i := fun hi => ⟨by omega, by omega⟩
  refine ⟨X.pos, fun i hi => F.cut i (by omega), fun i hi => Or.inl (threeOpen_rev (X.opened _ (by omega) (by omega))), fun i hi => F.low i (by omega), fun i hi x y hx hy h => ?_, fun i hi j hj => F.apart i (by omega) j (by omega), fun i j hij hj => F.only i j hij (by omega)⟩
  obtain ⟨e1, e2⟩ := e hi
  simp only [e1, e2] at hx hy
  rw [Sym2.eq_swap]
  exact X.high _ (by omega) y x hy.symm hx.symm h.symm

/-- **Round trips from the node at the other end**: the plan of `DoorRunsRow.reach` to part `1`, where the robot also walks over the single link and back. -/
theorem doorWalks_pool (X : DoorWalksLayout G lo hi (M + 1) S p q o k) (two : p 1 ≠ q 1)
    (P : ∀ i ≤ M + 1, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) :
    ∃ T : (Sym2 V → ℝ) → ℝ, (∀ B, growthNodes (M + 1) S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) T) ∧
      ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → ∀ μ, ClosedUse G (growthNodes (M + 1) S) (p 0) (p (M + 1)) μ → Even (closedDeg (growthNodes (M + 1) S) μ (p 0)) → ClosedJoin (growthNodes (M + 1) S) (p 0) (p (M + 1)) μ →
        T w ≤ oneSidedMixRatio * closedCost (growthNodes (M + 1) S) μ w := by
  have o0 := X.pos
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have M0 : 0 < M := by have := X.some; omega
  have hm : ∀ i ≤ M + 1, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(P i hi).off.memp, (P i hi).off.memq⟩
  have Z := X.rest
  have hmr : ∀ i ≤ M, q (M + 1 - i) ∈ S (M + 1 - i) ∧ p (M + 1 - i) ∈ S (M + 1 - i) := fun i _ => (hm _ (Nat.sub_le _ _)).symm
  have sr : growthNodes M (fun j => S (M + 1 - j)) ⊆ growthNodes (M + 1) S := fun v hv => by
    obtain ⟨j, -, hv⟩ := Finset.mem_biUnion.1 hv
    exact growth_sub (Nat.sub_le _ _) S hv
  have kr : ∀ i < M, ThreeOpen (k (M - i)).rev := fun i hi => threeOpen_rev (X.opened _ (by omega) (by omega))
  have e0 : q (M + 1 - 0) = p (M + 1 - 0) := X.last.symm
  have np : (k (M - 0)).rev ≠ .pair := fun h => by
    have c := Z.cut 0 M0
    beta_reduce at c
    rw [h] at c
    obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := c
    obtain rfl : u = u' := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact e0; exact e0.symm]
    exact h5 h4
  obtain ⟨j, hj, hjk, after⟩ : ∃ j < M, (k (M - j)).rev ≠ .pair ∧ ∀ i, j < i → i < M → (k (M - i)).rev = .pair := by
    classical
    have hs : ((Finset.range M).filter fun i => (k (M - i)).rev ≠ .pair).Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 M0, np⟩⟩
    obtain ⟨j, h1, h2⟩ := Finset.exists_max_image _ id hs
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    refine ⟨j, Finset.mem_range.1 h3, h4, fun i hi hi' => by_contra fun hn => ?_⟩
    have := h2 i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi', hn⟩)
    simp only [id] at this
    omega
  -- the single link
  obtain ⟨d, d', hd, link⟩ : ∃ b b', GrowthPair p q (0 + 1) b b' ∧ ∀ x, (x = p 0 ∨ x = q 0) → G.Adj x b ∧ ¬ G.Adj x b' := by
    have c := X.cut 0 (Nat.succ_pos M)
    rw [X.door] at c
    exact c
  have dd : d ≠ d' := by rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact two; exact two.symm]
  have near : ∀ B, growthNodes (M + 1) S ⊆ B → ∀ w, GrowthOk G B lo hi w → oneSidedMixPort G p q o 0 w (p 0) = w s(p 0, d) := fun B hB w hw =>
    (X.port hm hB hw (Nat.succ_pos M) (Or.inl rfl)).2 d hd.left (link _ (Or.inl rfl)).1 fun v hv h => by
      rcases miss_port hd hv with rfl | rfl
      exacts [le_rfl, absurd h (link _ (Or.inl rfl)).2]
  set p' : ℕ → V := fun j => q (M + 1 - j) with hp'
  set q' : ℕ → V := fun j => p (M + 1 - j) with hq'
  let F₁ : ℕ → (Sym2 V → ℝ) → ℝ := fun i w => if i = M then F 1 w + F 0 w + 2 * oneSidedMixPort G p q o 0 w (p 0) else F (M + 1 - i) w
  refine ⟨fun w => ∑ i ∈ Finset.range (M + 1), F₁ i w + ∑ i ∈ Finset.range M, doorRunsFar G p' q' o j i w, fun B hB => ?_, fun w hw μ U E J => ?_⟩
  · have hB' : growthNodes M (fun j => S (M + 1 - j)) ⊆ B := sr.trans hB
    have base := Z.row (B := B) (W := fun i => F (M + 1 - i)) hmr hB' fun i hi {a a'} h => by
      have hs := (growth_sub (Nat.sub_le (M + 1) i) S).trans hB
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(P _ (Nat.sub_le _ _)).back B hs, (P _ (Nat.sub_le _ _)).thru B hs]
    have s0 := (growth_sub (Nat.zero_le (M + 1)) S).trans hB
    have s1 := (growth_sub (by omega : 1 ≤ M + 1) S).trans hB
    have l : BranchLink G B (p 0) d := ⟨(link _ (Or.inl rfl)).1, s0 (hm 0 (Nat.zero_le _)).1, s1 (by rcases hd.left with rfl | rfl; exacts [(hm 1 (by omega)).1, (hm 1 (by omega)).2])⟩
    have node := (P 0 (Nat.zero_le _)).thru B s0
    rw [← X.first] at node
    have walk : ∀ {a a'}, GrowthPair p q 1 a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S 1) (F 1) := fun h => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(P 1 (by omega)).thru B s1, (P 1 (by omega)).back B s1]
    have off : GrowthPlan G B (GrowthOk G B lo hi) d d (S 0) fun w => 2 * w s(p 0, d) + F 0 w := by
      refine (doorRuns_back l (node.seq (c := d) (U := S 0) (U₂ := ∅) (C := fun w => F 0 w + w s(p 0, d)) (fun _ => ?_) fun v hv => Or.inl hv)).mono (fun _ h => h) subset_rfl fun w _ => by linarith
      exact growth_cross l fun _ => (growth_stay l.2.2 (by simp) fun w _ => by linarith)
    have turn : ∀ {a a'}, GrowthPair p q 1 a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S 1 ∪ S 0) fun w => F 1 w + F 0 w + 2 * oneSidedMixPort G p q o 0 w (p 0) := fun h => by
      rcases miss_pair_eq h hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine off.seq (U₂ := S 1) (fun _ => (walk h).mono (fun _ h => h.1) subset_rfl fun w hw => ?_) fun v hv => (Finset.mem_union.1 hv).symm
        have := near B hB w hw.1; linarith
      · refine (walk h).seq (U₂ := S 0) (fun _ => off.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) fun v hv => Finset.mem_union.1 hv
        have := near B hB w hw.1; linarith
    have row : DoorRunsRow G B lo hi M (fun j => if j = M then S 1 ∪ S 0 else S (M + 1 - j)) p' q' F₁ (doorRunsFar G p' q' o j) (13 / 10 * o) := by
      refine ⟨fun i hi {a a'} h => ?_, base.mem, base.link, fun i hi w hw a a' h y y' hy hy' h1 h2 n1 n2 => ?_⟩
      · by_cases c : i = M
        · subst c
          simp only [F₁, ite_true]
          have e1 : i + 1 - i = 1 := by omega
          exact turn (by simpa only [GrowthPair, p', q', e1] using h.symm)
        · simp only [F₁, ite_eq_right c]
          exact base.walk i hi h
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
    have e1 : p' 0 = p (M + 1) := e0
    rw [e1] at this
    exact this.mono (fun _ h => h) doorWalks_rev_nodes fun _ _ => le_rfl
  · have F' := doorRuns_frame_rev X.frame
    have hm' : ∀ i ≤ M + 1, q (M + 1 - i) ∈ S (M + 1 - i) ∧ p (M + 1 - i) ∈ S (M + 1 - i) := fun i _ => (hm _ (Nat.sub_le _ _)).symm
    have nr := firstLinks_nodes_rev (M + 1) S
    have hw' : GrowthOk G (growthNodes (M + 1) fun j => S (M + 1 - j)) lo hi w := by rw [nr]; exact hw
    have C := closed_row F' (hi := hi) (X := fun i => Yh (M + 1 - i)) (C := fun i w => Yh (M + 1 - i) w + max 0 (κ (M + 1 - i))) (D := fun i w => (F (M + 1 - i) w - 9 / 8 * o) / oneSidedMixRatio) fun i _ => by
      have Q := (P (M + 1 - i) (Nat.sub_le _ _)).flip
      exact ⟨Q.low.memp, Q.low.memq, Q.low.walk, Q.low.round, fun w hw μ U E => by
        rw [div_le_iff₀' (by linarith)]
        linarith [Q.split w hw μ U E]⟩
    have m0 : p 0 ∈ growthNodes (M + 1) S := growth_sub (Nat.zero_le _) S (hm 0 (Nat.zero_le _)).1
    have mN : p (M + 1) ∈ growthNodes (M + 1) S := growth_sub le_rfl S (hm _ le_rfl).1
    have z1 : q (M + 1 - (M + 1)) = p 0 := by rw [Nat.sub_self]; exact X.first.symm
    have low := C.round w hw' μ (by rw [nr, e0, z1]; exact oneSidedNest_use_swap U) (by rw [nr, e0]; exact (oneSidedNest_ports U m0 mN).1 E) (by rw [nr, e0, z1]; exact oneSidedNest_join_swap J m0)
    rw [nr] at low
    have hwr : GrowthOk G (growthNodes M fun j => S (M + 1 - j)) lo hi w := fun x y h => hw x y ⟨h.1, sr h.2.1, sr h.2.2⟩
    have port := fun i (hi' : i < M) => And.intro (Z.port hmr subset_rfl hwr hi' (Or.inl rfl)).1 (Z.port hmr subset_rfl hwr hi' (Or.inr rfl)).1
    have miss := fun i => doorRuns_miss (G := G) (p := p') (q := q') (i := i) (w := w) o0
    have cost := fun i (hi' : i < M) => doorRuns_cost_le o0 β1 (port i hi').1.1 (port i hi').2.1 (port i hi').1.2 (port i hi').2.2 (miss i)
    -- the single link, read from the other end
    obtain ⟨⟨x1, x2⟩, -⟩ := X.port hm subset_rfl hw (Nat.succ_pos M) (Or.inl rfl)
    set x₀ := oneSidedMixPort G p q o 0 w (p 0) with hx₀
    have ports : oneSidedMixPort G p' q' o M w (p' M) + oneSidedMixPort G p' q' o M w (q' M) = x₀ + 4 * o ∧ min (oneSidedMixPort G p' q' o M w (p' M)) (oneSidedMixPort G p' q' o M w (q' M)) = x₀ := by
      have n0 := near _ subset_rfl w hw
      have a2 : p' M = q 1 ∧ q' M = p 1 ∧ p' (M + 1) = p 0 ∧ q' (M + 1) = p 0 := ⟨congrArg q (by omega), congrArg p (by omega), z1, congrArg p (Nat.sub_self _)⟩
      have v1 : missWeight G (4 * o) w s(d, p 0) = x₀ := by rw [Sym2.eq_swap, missWeight_adj (link _ (Or.inl rfl)).1, hx₀, n0]
      have v2 : missWeight G (4 * o) w s(d', p 0) = 4 * o := missWeight_not fun h => (link _ (Or.inl rfl)).2 h.symm
      have x4 : x₀ ≤ 4 * o := by linarith
      unfold oneSidedMixPort
      rw [a2.1, a2.2.1, a2.2.2.1, a2.2.2.2, min_self, min_self]
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [zero_add] at h1 h2
        rw [← h1, ← h2, v1, v2]; exact ⟨by ring, min_eq_right x4⟩
      · simp only [zero_add] at h1 h2
        rw [← h1, ← h2, v1, v2]; exact ⟨rfl, min_eq_left x4⟩
    let δ : ℕ → ℝ := fun i => (if i = 0 then (if j = 0 then 0 else 6 / 5 * o) else 0) - if i = j then (if j = 0 then 0 else 6 / 5 * o) else 0
    have δ0 : ∑ i ∈ Finset.range M, δ i = 0 := by
      simp only [δ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range, M0, hj, ite_true, sub_self]
    have main := doorRuns_against (X := fun i => Yh (M + 1 - i)) (C := fun i w => Yh (M + 1 - i) w + max 0 (κ (M + 1 - i))) (D := fun i w => (F (M + 1 - i) w - 9 / 8 * o) / oneSidedMixRatio)
      (W := fun i => F (M + 1 - i) w) (K := fun i => if i = M then 2 * x₀ else doorRunsFar G p' q' o j i w + δ i) F' hm' hw' β1 (fun i hi' => ?_) (fun i hi' => ?_) fun i hi' i0 => ?_
    · have e1 : ∑ i ∈ Finset.range (M + 1 + 1), F (M + 1 - i) w + 2 * x₀ = ∑ i ∈ Finset.range (M + 1), F₁ i w := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (fun i => F₁ i w)]
        simp only [F₁, ite_true, Nat.sub_self]
        rw [show M + 1 - M = 1 by omega, Finset.sum_congr rfl fun i hi => (ite_eq_right (Finset.mem_range.1 hi).ne : (if i = M then F 1 w + F 0 w + 2 * oneSidedMixPort G p q o 0 w (p 0) else F (M + 1 - i) w) = _)]
        ring
      have e2 : (∑ i ∈ Finset.range (M + 1), if i = M then 2 * x₀ else doorRunsFar G p' q' o j i w + δ i) = ∑ i ∈ Finset.range M, doorRunsFar G p' q' o j i w + 2 * x₀ := by
        rw [Finset.sum_range_succ, ite_eq_left rfl, Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_range.1 hi).ne, Finset.sum_add_distrib, δ0, add_zero]
      rw [e2] at main
      have := mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ oneSidedMixRatio)
      linarith
    · have a := (P (M + 1 - i) (Nat.sub_le _ _)).walk w (port_row_sub (Nat.sub_le _ _) hw)
      have b := mul_nonneg (by linarith : 0 ≤ oneSidedMixRatio) (le_max_left 0 (κ (M + 1 - i)))
      refine ⟨a, by rw [mul_add]; linarith, ?_⟩
      rw [mul_div_cancel₀ _ (by linarith : oneSidedMixRatio ≠ 0)]; linarith
    · by_cases c : i = M
      · subst c
        have mi := miss i
        rw [ports.2] at mi
        simp only [ite_true]
        have m1 := le_trans (le_min x1 (by linarith : o ≤ 9 / 5 * o)) mi
        have b1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ 2 * missCut G p' q' (9 / 5 * o) (fun _ => o) i w)
        rcases min_choice x₀ (9 / 5 * o) with h' | h' <;> rw [h'] at mi <;> linarith
      · have hN : i < M := by omega
        obtain ⟨⟨y1, y2⟩, z1, z2⟩ := port i hN
        obtain ⟨c1, c2⟩ := cost i hN
        have mi := miss i
        simp only [ite_eq_right c]
        have b1 := mul_le_mul_of_nonneg_right β1 (by linarith [le_trans (le_min (le_min y1 z1) (by linarith : o ≤ 9 / 5 * o)) mi] : 0 ≤ 2 * missCut G p' q' (9 / 5 * o) (fun _ => o) i w)
        have m1 := le_trans (le_min (le_min y1 z1) (by linarith : o ≤ 9 / 5 * o)) mi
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
    · by_cases c : i = M
      · subst c
        simp only [ite_true]
        have b1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ x₀ + 4 * o)
        have := ports.1
        change _ ≤ _ * (oneSidedMixPort G p' q' o i w (p' i) + oneSidedMixPort G p' q' o i w (q' i)) - _
        rw [this]; linarith
      · have hN : i < M := by omega
        obtain ⟨⟨y1, y2⟩, z1, z2⟩ := port i hN
        obtain ⟨c1, c2⟩ := cost i hN
        simp only [ite_eq_right c]
        have b1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ oneSidedMixPort G p' q' o i w (p' i) + oneSidedMixPort G p' q' o i w (q' i))
        by_cases ij : i = j
        · subst ij
          simp only [doorRunsFar, δ, ite_eq_right i0, ite_true]; linarith
        · simp only [doorRunsFar, δ, ite_eq_right i0, ite_eq_right ij]
          unfold doorRunsCut; linarith

/-- **A single link and a run of open cuts between two nodes is a block**, for any number of open cuts in any order and parts of any depth: behind the link the run begins at a door.  The numbers are those of `oneSidedMix_run`. -/
theorem doorWalks_run (K : DoorWalksLayout G lo hi (M + 1) S p q o k)
    (P : ∀ i, 0 < i → i < M + 1 → OneSidedMixGood G lo hi (S i) (p i) (q i) o) (e0 : S 0 = {p 0}) (eN : S (M + 1) = {p (M + 1)}) (ne : ∀ i, 0 < i → i < M + 1 → p i ≠ q i) :
    OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
  have X := K.frame
  have o0 := K.pos
  have M1 : 1 ≤ M := by have := K.some; omega
  have Mo : 0 ≤ M * o := by positivity
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', i ≤ M + 1 → OneSidedMixInv o L g κ ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R' ∧ ((i = 0 ∨ i = M + 1) → L = 0 ∧ g = 0 ∧ κ = 0) := fun i => by
    have z : OneSidedMixInv o 0 0 0 := ⟨le_rfl, by norm_num, by norm_num, by linarith⟩
    by_cases h1 : i = 0
    · subst h1
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => ⟨z, by rw [← X.first, e0]; exact oneSidedMix_point _ o0.le, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    by_cases h2 : i = M + 1
    · subst h2
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => ⟨z, by rw [← X.last, eN]; exact oneSidedMix_point _ o0.le, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    by_cases h3 : i ≤ M + 1
    · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := P i (by omega) (by omega)
      exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I, Q, fun h => by omega⟩⟩
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h => absurd h h3⟩
  choose A Ah L g κ Y Yh F R R' W using all
  have PY := fun i (hi : i ≤ M + 1) => (W i hi).2.1.full o0.le (W i hi).1.2.2.2
  have PH := fun i (hi : i ≤ M + 1) => (W i hi).2.1.fullh o0.le (W i hi).1.2.2.2
  obtain ⟨L', g', κ', Y', Yh', FY, FH, ⟨n1, n2, n3⟩, cmp, alt⟩ := doorWalks_numbers K PY PH (fun j hj => (W (j + 1) (by omega)).1) (fun i hi => (W i (by omega)).2.2 hi) ne
  have k1 := FY.gap
  have m0 := le_max_left 0 κ'
  have m1 := le_max_right 0 κ'
  have hsum : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → 2 * Y' w - fullCutsAll (M + 1) A o / 5000 ≤ 2 * Yh' w - fullCutsAll (M + 1) Ah o / 5000 ∧
      2 * Y' w - (fullCutsAll (M + 1) A o + 5000 * ((M * o + o) / 1000000000)) / 5000 ≤ oneSidedMixRatio * Yh' w := fun w hw => by
    obtain ⟨c1, c2⟩ := cmp w hw
    have ok : ∀ i ∈ Finset.range (M + 1 + 1), GrowthOk G (S i) lo hi w := fun i hi => port_row_sub (by have := Finset.mem_range.1 hi; omega) hw
    have s1 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1 + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.1.gap w (ok i hi)
    have s2 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1 + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.1.one w (ok i hi)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at s1 s2 c1
    have e : ((M + 1 : ℕ) : ℝ) * o = M * o + o := by push_cast; ring
    unfold fullCutsAll
    rw [eβ, e] at *
    constructor <;> linarith
  obtain ⟨T, t1, t2⟩ := doorWalks_loop K fun i hi => (W i hi).2.1
  obtain ⟨T', t3, t4⟩ := doorWalks_pool K (ne 1 one_pos (by omega)) fun i hi => (W i hi).2.1
  refine ⟨fullCutsAll (M + 1) A o + 5000 * ((M * o + o) / 1000000000), fullCutsAll (M + 1) Ah o + 5000 * ((M * o + o) / 1000000000), L' + (M * o + o) / 1000000000, g' - (M * o + o) / 1000000000, max 0 κ', κ', Y', Yh',
    fun w => 2 * Y' w - fullCutsAll (M + 1) A o / 5000 - g', T, T', ⟨by linarith, by linarith, by linarith, m0, m1, ?_, k1⟩, fun B hB => ?_, FY.off, fun w hw => ?_, FH.off, ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => (hsum w hw).2,
    fun B hB => ?_, fun B hB => ?_, fun w hw => ?_, fun w hw μ U E => ?_, t1, t3, t2, t4⟩
  · rcases max_choice 0 κ' with e | e <;> rw [e] <;> linarith
  · have r := FY.run B hB
    have := r.posA
    refine ⟨r.memp, r.memq, by linarith, by unfold threeW; linarith, by linarith, r.thru.mono (fun _ h => h) subset_rfl fun w _ => ?_, r.back.mono (fun _ h => h) subset_rfl fun w _ => ?_, r.loop.mono (fun _ h => h) subset_rfl fun w _ => ?_,
      r.pool.mono (fun _ h => h) subset_rfl fun w _ => ?_⟩
    · rw [threeRow_thru, threeRow_thru]; linarith
    · rw [threeRow_thru, threeRow_thru]; linarith
    · linarith
    · linarith
  · linarith [FY.two w hw]
  · linarith [(FH.run _ subset_rfl).posA]
  · linarith [FH.two w hw]
  · linarith [(hsum w hw).1]
  · exact (FY.run B hB).thru.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]
  · exact (FY.run B hB).back.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]
  · linarith [(hsum w hw).2]
  · -- two closed tours, one from each end
    have key : Yh' w - o ≤ closedCost (growthNodes (M + 1) S) μ w := by
      rcases alt with a | a
      · linarith [FH.off.split w hw μ U E]
      · refine le_trans ?_ ((closed_row X fun i hi => (PH i hi).off).split w hw μ U E)
        rw [a]
        refine oneSidedMix_split_ge X (fun i hi => ⟨(PH i hi).off.memp, (PH i hi).off.memq⟩) hw (by omega) fun i hi => ⟨le_rfl, le_add_of_nonneg_right (le_max_left _ _), by linarith [(PH i hi).gap]⟩
    have := mul_le_mul_of_nonneg_left key (by rw [eβ]; norm_num : 0 ≤ oneSidedMixRatio)
    have := (hsum w hw).2
    rw [eβ] at *
    linarith

/-- **The mirror image**: the run begins at the node `p (M + 1)`, ends at a door, and the single link follows. -/
theorem doorWalks_run_mirror (K : DoorWalksLayout G lo hi (M + 1) S p q o k) (P : ∀ i, 0 < i → i < M + 1 → OneSidedMixGood G lo hi (S i) (p i) (q i) o) (e0 : S 0 = {p 0}) (eN : S (M + 1) = {p (M + 1)})
    (ne : ∀ i, 0 < i → i < M + 1 → p i ≠ q i) : OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p (M + 1)) (p 0) (6 / 100000 * o) :=
  (doorWalks_run K P e0 eN ne).flip

/-- **It is a part for the next level**, beside cuts that weigh at least `9/5 o`. -/
theorem doorWalks_good {H' : ℝ} (K : DoorWalksLayout G lo hi (M + 1) S p q o k) (P : ∀ i, 0 < i → i < M + 1 → OneSidedMixGood G lo hi (S i) (p i) (q i) o) (e0 : S 0 = {p 0}) (eN : S (M + 1) = {p (M + 1)})
    (ne : ∀ i, 0 < i → i < M + 1 → p i ≠ q i) (hH : 9 / 5 * o ≤ H') : OneSidedMixGood G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' :=
  (doorWalks_run K P e0 eN ne).good hH

end Run

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorWalks
