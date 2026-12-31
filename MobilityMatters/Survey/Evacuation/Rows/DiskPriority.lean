module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskPriority
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityLower
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityExploration

@[expose] public section

/-!
# Priority evacuation of the disk in the generated model (hub task 427)

[Czyzowicz2018Priority] considers a queen and `n` servants with wireless communication.
The robots have unit speed and start at the centre of the unit disk. One exit lies on the
boundary, and the goal is for the queen to reach it.

| Source | Lean name | Status |
|---|---|---|
| [Czyzowicz2018Priority] Theorem 1 (p. 6) | `obligation_Czyzowicz2018Priority_disk_priority_0` | PROVED |
| [Czyzowicz2018Priority] Theorem 5 (p. 13) | `obligation_lb_Czyzowicz2018Priority_disk_priority_0` | PROVED |

Audit #221 reads the survey's `σ` as the number of servants `n = k - 1`, where `k` is the
team size. The upper row prescribes the algorithm's team with `Bound.exact k`, and the lower
row counts the team of the instance with `M.team w`. Both use `k ≥ 5`. The queen's index is known
to the strategy and shared by instances of the same shape (EF1). The cost is the algorithm's
deadline `alg.T` (EF2), and the model reads no additional family-only field (EF3). The
`queen` goal requires only the queen's arrival.

The paper's proof of Theorem 1 takes an asymptotic limit for even `n` and treats odd `n` in
that limit (Claim 3, PDF pp. 10–13). The finite chain certificate behind
`Upper.priority_exploration` proves the row for every `k ≥ 5`, including odd servant counts.
`priority_claim_of_exploration` puts the instance's queen on robot `0`'s route. Each time a
robot first finds the exit, the queen can walk straight to it within the bound. The broadcast
is admissible because the relabelling agrees across instances of the same shape.

For Theorem 5, `deadline_ge` uses the runs on every possible exit with the queen fixed at
index `0`. The generated start, speed, wireless causality and queen goal give a
`Lower.QueenFamily`. Its bound follows from counting equally spaced exits and bounding
the angular window of unvisited exits. Concavity handles the early-queen case that the
paper treats informally in Lemma 7. The deadline is constant across instances admitted by
the same algorithm, so the instance in the premise already witnesses the lower row.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationRows.Split
open MobilityMatters.Survey.EvacuationRows.Broadcast
open MobilityMatters.Survey.Evacuation.RowsDiskPriority.Lower
open MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ## Upper bridge -/

section Upper
variable {k : ℕ}

/-- The exploration `X` with its robots relabelled by `σ`. -/
def relabel (X : Explore k) (σ : Equiv.Perm (Fin k)) : Explore k where
  D := X.D
  c := X.c
  base := fun i => X.base (σ i)
  convex := X.convex
  base_zero := fun i => X.base_zero (σ i)
  base_lip := fun i => X.base_lip (σ i)
  base_mem := fun i => X.base_mem (σ i)

/-- The relabelling that gives the queen of `w` the role of robot `0`. -/
noncomputable def queenPerm (hk : 0 < k) (w : SearchInstance) : Equiv.Perm (Fin k) :=
  if h : w.queen < k then Equiv.swap ⟨0, hk⟩ ⟨w.queen, h⟩ else 1

/-- The exploration of the instance `w`: robot `0`'s motion goes to the queen. -/
noncomputable def qX (X : Explore k) (hk : 0 < k) (w : SearchInstance) : Explore k :=
  relabel X (queenPerm hk w)

/-- **The queen-relabelled wireless broadcast** with the deadline `T`. -/
noncomputable def qWireless (X : Explore k) (hk : 0 < k) (T : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => (qX X hk w).wRun w.hidden i t
  T := T
  reports := fun w i t => if (qX X hk w).wRun w.hidden i t = w.hidden then some w.hidden else none

/-- The queen-relabelled exploration `qX X hk w` depends on `w` only through its queen index: if `w` and `w'` have the same shape (`SameShape w w'`, which in particular gives `w.queen = w'.queen`), then `queenPerm hk w = queenPerm hk w'` and hence `qX X hk w = qX X hk w'`. -/
theorem qX_sameShape (X : Explore k) (hk : 0 < k) {w w' : SearchInstance} (h : SameShape w w') :
    qX X hk w = qX X hk w' := by
  have hq : w.queen = w'.queen := h.2.2.2.2.2.2.1
  unfold qX queenPerm
  simp only [hq]

/-- Relabelling preserves hitting times: if robot `j` of `X` is at `x` at time `τ` (`X.base j τ = x`), then in `relabel X σ` the robot with index `σ.symm j` is at `x` at the same time `τ`, since `(relabel X σ).base i τ = X.base (σ i) τ`. -/
theorem relabel_hit (X : Explore k) (σ : Equiv.Perm (Fin k)) {j : Fin k} {τ : ℝ} {x : E}
    (h : X.base j τ = x) : (relabel X σ).base (σ.symm j) τ = x := by
  show X.base (σ (σ.symm j)) τ = x
  rw [Equiv.apply_symm_apply]; exact h

/-- The facts of a well-formed disk instance of the variant. -/
theorem wf_facts {w : SearchInstance} (hw : WellFormed Models.parts_disk_priority w) :
    w.exits = {w.hidden} ∧ w.start = 0 ∧ w.domain = unitDisk ∧ w.hidden ∈ S1 := by
  obtain ⟨-, hex, hdom, -, -, -⟩ := hw
  obtain ⟨hD, hdomeq, hstart, hmem⟩ := hdom
  have hcard : w.exits.card = 1 := hex
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have ha' : a = w.hidden := by
    rw [ha] at hmem
    exact (Finset.mem_singleton.mp hmem).symm
  exact ⟨ha'.symm ▸ ha, hstart, hdomeq, hD⟩

/-- If `X.c = 0`, `X.D = unitDisk`, and every point `x ∈ S1` is hit by some robot `j` of `X` at some time `τ ≥ 0` (`X.base j τ = x`), then for any instance `v`, the queen-relabelled exploration `qX X hk v` fits the disk-priority variant parts `Models.parts_disk_priority`. -/
theorem qX_fits (X : Explore k) (hk : 0 < k) (hc : X.c = 0) (hD : X.D = unitDisk)
    (hhit : ∀ x ∈ S1, ∃ τ : ℝ, 0 ≤ τ ∧ ∃ j : Fin k, X.base j τ = x) (v : SearchInstance) :
    (qX X hk v).FitsParts Models.parts_disk_priority := by
  intro w hw
  obtain ⟨-, hs, hdom, hS⟩ := wf_facts hw
  obtain ⟨τ, hτ, j, hj⟩ := hhit _ hS
  exact ⟨hs.trans hc.symm, hdom.trans hD.symm,
    hD ▸ Metric.sphere_subset_closedBall hS, τ, hτ, _, relabel_hit X _ hj⟩

/-- Under `1 ≤ k`, `X.c = 0`, `X.D = unitDisk`, and the hitting hypothesis that every `x ∈ S1` is reached by some robot of `X` at some time `τ ≥ 0`, the queen-relabelled wireless broadcast `qWireless X hk T` is admissible for `Models.parts_disk_priority`, for every deadline `T : ℝ`. -/
theorem qWireless_admissible (X : Explore k) (hk : 1 ≤ k) (hc : X.c = 0) (hD : X.D = unitDisk)
    (hhit : ∀ x ∈ S1, ∃ τ : ℝ, 0 ≤ τ ∧ ∃ j : Fin k, X.base j τ = x) (T : ℝ) :
    Admissible Models.parts_disk_priority (qWireless X hk T) := by
  have hadm : ∀ v, Admissible Models.parts_disk_priority ((qX X hk v).wireless T) := fun v =>
    (qX X hk v).wireless_admissible_parts (P := Models.parts_disk_priority) rfl rfl rfl hk T
      (qX_fits X hk hc hD hhit v) rfl Model.Algorithm.Deterministic.admitsCoinFree
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; exact (hadm w).2.1 w hw
  · intro w hw; exact (hadm w).2.2.1 w hw
  · intro w hw; exact (hadm w).2.2.2.1 w hw
  · intro w w' hw hw' hshape r i s hne
    have heq := qX_sameShape X hk hshape
    change (qX X hk w).wRun w.hidden i s ≠ (qX X hk w').wRun w'.hidden i s at hne
    have hne' : ((qX X hk w).wireless T).γ w r i s ≠ ((qX X hk w).wireless T).γ w' r i s := by
      change (qX X hk w).wRun w.hidden i s ≠ (qX X hk w).wRun w'.hidden i s
      intro hc; apply hne; rw [← heq]; exact hc
    obtain ⟨j, u, hu0, hus, hnews⟩ := (hadm w).2.2.2.2.1 w w' hw hw' hshape r i s hne'
    refine ⟨j, u, hu0, hus, ?_⟩
    rcases hnews with ⟨hl, s', h0, h1, h2⟩ | ⟨hl, s', h0, h1, h2⟩
    · exact Or.inl ⟨hl, s', h0, h1, h2⟩
    · refine Or.inr ⟨hl, s', h0, h1, ?_⟩
      change (qX X hk w).wRun w'.hidden j s' = w'.hidden at h2
      change (qX X hk w').wRun w'.hidden j s' = w'.hidden
      rw [← heq]; exact h2
  · intro w hw; exact (hadm w).2.2.2.2.2.1 w hw
  · exact Model.Algorithm.Deterministic.admitsCoinFree _ (fun _ _ _ _ _ => rfl)
  · intro _ i; rfl

/-- When the queen index `w.queen` is in range (`w.queen < k`), `queenPerm hk w` sends the queen's index `⟨w.queen, hq⟩` to `⟨0, hk⟩`: the permutation swaps robot `0` with the queen, so after relabelling the queen occupies role `0`. -/
theorem queenPerm_queen (hk : 0 < k) {w : SearchInstance} (hq : w.queen < k) :
    queenPerm hk w ⟨w.queen, hq⟩ = ⟨0, hk⟩ := by
  unfold queenPerm
  split_ifs
  exact Equiv.swap_apply_right _ _

/-- **The bridge of the upper row**: a disk exploration with a witness bound `B` for robot `0`
gives the queen-relabelled wireless broadcast of the row's form. -/
theorem priority_claim_of_exploration (hk : 1 ≤ k) (X : Explore k) (hc : X.c = 0)
    (hD : X.D = unitDisk) (B : ℝ)
    (hwit : ∀ x ∈ S1, ∃ τ : ℝ, 0 ≤ τ ∧ ∃ j : Fin k, X.base j τ = x ∧
      τ + dist (X.base ⟨0, hk⟩ τ) x ≤ B) :
    RClaimAt Models.model_disk_priority (Bound.exact k) Bound.finite Bound.finite
      (fun _ => True) (fun _ => B) := by
  have hhit : ∀ x ∈ S1, ∃ τ : ℝ, 0 ≤ τ ∧ ∃ j : Fin k, X.base j τ = x := by
    intro x hx
    obtain ⟨τ, hτ, j, hj, -⟩ := hwit x hx
    exact ⟨τ, hτ, j, hj⟩
  let A : Models.model_disk_priority.Algo :=
    ⟨qWireless X hk B, qWireless_admissible X hk hc hD hhit B⟩
  obtain ⟨w₀, hw₀⟩ := admits_instanceOf_one _ _ A .disk hk hk rfl (disk_ok_instanceOf _ _)
    trivial (fun h => nomatch h)
  refine ⟨A, fun _ => rfl, trivial, trivial, ⟨w₀, hw₀, trivial⟩, fun w hadm _ => ⟨?_, ?_⟩⟩
  · have hwk : w.1.k = k := hadm
    have hq : w.1.queen < k := hwk ▸ w.2.2.2.2.1
    obtain ⟨hex, -, -, hS⟩ := wf_facts w.2
    obtain ⟨τ, hτ, j, hj, hb⟩ := hwit _ hS
    have hj' := relabel_hit X (queenPerm hk w.1) hj
    have hi : τ + dist ((qX X hk w.1).base ⟨w.1.queen, hq⟩ τ) w.1.hidden ≤ B := by
      show τ + dist (X.base (queenPerm hk w.1 ⟨w.1.queen, hq⟩) τ) w.1.hidden ≤ B
      rw [queenPerm_queen hk hq]; exact hb
    obtain ⟨t, ht0, htT, ht⟩ := (qX X hk w.1).wRun_reach_one hτ hj' ⟨w.1.queen, hq⟩ hi
    show ∃ (i : Fin k) (t : ℝ), i.val = w.1.queen ∧ 0 ≤ t ∧ t ≤ B ∧
      ∃ e ∈ w.1.exits, (qX X hk w.1).wRun w.1.hidden i t = e
    exact ⟨⟨w.1.queen, hq⟩, t, rfl, ht0, htT, w.1.hidden,
      by rw [hex]; exact Finset.mem_singleton_self _, ht⟩
  · change (qWireless X hk B).dist.expect (fun _ => B) ≤ B
    rw [SearchDistribution.expect_const]

end Upper

/-! ## Lower bridge -/

/-- The instance of the variant with the team `k` and the exit `p`; the queen is robot `0`. -/
noncomputable def exitK (k : ℕ) (p : E) : SearchInstance :=
  { instanceOf .disk .one k with hidden := p, exits := {p} }

/-- The test instance `exitK k p` (team `k`, sole exit and hidden point `p`, queen at index `0`) is well-formed for `Models.parts_disk_priority` when `1 ≤ k` and `p ∈ S1`, i.e. `p` lies on the unit sphere, the boundary of the unit disk. -/
theorem exitK_wf {k : ℕ} (hk : 1 ≤ k) {p : E} (hp : p ∈ S1) :
    WellFormed Models.parts_disk_priority (exitK k p) :=
  ⟨hk, Finset.card_singleton p, ⟨hp, rfl, rfl, Finset.mem_singleton_self p⟩, hk, hk,
    by simp [exitK, instanceOf], trivial, fun h => nomatch h⟩

/-- Test instances with the same team `k` but different exits have the same shape: `exitK k p` and `exitK k q` differ only in their hidden point and exit set, neither of which affects `SameShape`. -/
theorem exitK_sameShape (k : ℕ) (p q : E) : SameShape (exitK k p) (exitK k q) := by
  simp [SameShape, exitK]

/-- **The bridge of the lower row**: every algorithm of the variant with a team `k ≥ 5` that
solves every admitted instance has a deadline of at least the bound of [Czyzowicz2018Priority]
Theorem 5, with `n = k - 1` servants. -/
theorem deadline_ge (A : Models.model_disk_priority.Algo)
    (hsol : ∀ w, Models.model_disk_priority.admits A w → Models.model_disk_priority.Solves A w)
    (hk : 5 ≤ A.val.k) :
    (1 : ℝ) + (((2 : ℝ) / ((A.val.k : ℝ) - (1 : ℝ))) *
      Real.arccos ((-((2 : ℝ) / ((A.val.k : ℝ) - (1 : ℝ)))))) +
      Real.sqrt (((1 : ℝ) - ((4 : ℝ) / (((A.val.k : ℝ) - (1 : ℝ)) ^ 2)))) ≤ A.val.T := by
  have hadm : Admissible Models.parts_disk_priority A.val := A.property
  obtain ⟨-, hstart, hspeed, -, hcomm, -, -, -⟩ := hadm
  have hk1 : 1 ≤ A.val.k := by omega
  let run : E → Fin A.val.k → ℝ → E := fun p => A.val.γ (exitK A.val.k p) A.val.coins
  refine queen_lower_bound hk (run := run) (q := ⟨0, by omega⟩) ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (exitK_wf hk1 hp) _ i
  · intro p hp i
    exact hspeed _ (exitK_wf hk1 hp) i
  · intro p q hp hq s hs0 hnp hnq i
    by_contra hne
    obtain ⟨j, u, hu0, hus, hfound⟩ :=
      CommOk.found_of_none rfl (hcomm _ _ (exitK_wf hk1 hp) (exitK_wf hk1 hq))
        (exitK_sameShape _ p q) A.val.coins i s hne
    rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
    · exact hnp j s' hs'0 (by linarith) hs'
    · exact hnq j s' hs'0 (by linarith) hs'
  · intro p hp
    have h := hsol ⟨exitK A.val.k p, exitK_wf hk1 hp⟩ rfl
    change ∃ (i : Fin A.val.k) (t : ℝ), i.val = 0 ∧ 0 ≤ t ∧ t ≤ A.val.T ∧
      ∃ e ∈ ({p} : Finset E), A.val.γ (exitK A.val.k p) A.val.coins i t = e at h
    obtain ⟨i, t, hi, ht0, htT, e, he, het⟩ := h
    have he' : e = p := Finset.mem_singleton.mp he
    have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi'] at het
    exact ⟨t, ht0, htT, het.trans he'⟩

/-- The lower-bound obligation of [Czyzowicz2018Priority] Theorem 5 for the generated model `Models.model_disk_priority` and its assumptions `Models.model_disk_priority_assumptions`: `Claims.evacuation.obligation_lb_Czyzowicz2018Priority_disk_priority_0` holds. It is proved from `deadline_ge`, which bounds the deadline `A.val.T` of any algorithm `A` solving every admitted instance from below in terms of its team size `A.val.k` (with `n = A.val.k - 1` servants). -/
theorem obligation_lb_Czyzowicz2018Priority_disk_priority_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2018Priority_disk_priority_0
      Models.model_disk_priority Models.model_disk_priority_assumptions := by
  intro A hsol w₀ hw₀ hD ε hε
  have hk : w₀.1.k = A.val.k := hw₀
  have hk5 : 5 ≤ A.val.k := by
    have h : ((w₀.1.k : ℕ) : ℝ) ≥ 5 := hD
    rw [hk] at h
    exact_mod_cast h
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hT := deadline_ge A hsol hk5
  change _ ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  beta_reduce
  have hteam : ((Models.model_disk_priority.team w₀ : ℕ) : ℝ) = (A.val.k : ℝ) := by
    change ((w₀.1.k : ℕ) : ℝ) = _
    rw [hk]
  rw [hteam]
  linarith

/-- The upper-bound obligation of [Czyzowicz2018Priority] Theorem 1 for the generated model `Models.model_disk_priority` and its assumptions `Models.model_disk_priority_assumptions`: `Claims.evacuation.obligation_Czyzowicz2018Priority_disk_priority_0` holds. For each team size `k ≥ 5` it is proved by taking the exploration `X` supplied by `priority_exploration` and applying the bridge `priority_claim_of_exploration`. -/
theorem obligation_Czyzowicz2018Priority_disk_priority_0 :
    Claims.evacuation.obligation_Czyzowicz2018Priority_disk_priority_0
      Models.model_disk_priority Models.model_disk_priority_assumptions := by
  intro k hk
  obtain ⟨X, hc, hD, hwit⟩ := priority_exploration k hk
  exact priority_claim_of_exploration (by omega) X hc hD _ hwit

end MobilityMatters.Survey.Evacuation.RowsDiskPriority
