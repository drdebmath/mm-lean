module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCancel
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoView
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EfamOccIffCommon

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay, inner robots step out: I' fwd, pair robots step away, isolated robot moves

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_esmoFwdAMove` → PROVED (this case of the corollary).
Proof piece of hub task #1397 (`fiveFour_endStayMiddleOut`, the 5-ring with one hole, endpoint view
`hole at -1` stays, inner view `hole at -2` steps back to its nearer endpoint), under no multiplicity
detection and round robin.  The other-orientation inner view moves to the nearer endpoint; the pair views step away from the partner and the isolated view moves.

**Status (hub #1474): PROVED** (as a case of Corollary III.1 under the case hypotheses of the stub;
standard axioms only; arbitrary multiplicities, every team `k ≥ 5`).

| source | Lean | status |
|---|---|---|
| Navarra2025Oblivious Cor. III.1 (pp. 5–6), this case | `fiveFour_esmoFwdAMove` | PROVED |

**The adversary.**  Only the views `E` (h0), `I` (h1), `P1` (hA1), `P2` (hA2) and `Vi` (hV) are
used (`I'`, h2, is not needed).  Write the start as `y + ε u` (hole `y`, `u ∈ {1,2,3,4}`, either
orientation `ε`).  The fixed cyclic order sorts the robots into blocks; round 0 follows a block plan
(`efam_B` when two robots stand at `u = 4`, `efam_Dp` when one stands at `4` and two at `3`, or the
mirror images), after which the configuration is the rotation shape `[3^p, 4, 1^q, 2, 4^r]`
(relative to its hole), in which every robot steps `+1` once per round (`efam_rot`), so the shape
recurs translated forever.  In every turn the configuration is four occupied nodes or the split
configuration `{0, 1, 3}` up to rotation; each block's move is one the rule is forced to make there
(`efam_planOK`, checked by `decide`), and a configuration with two occupied nodes is never gathered.
The block plans were found by exhaustive search (k ≤ 12) and are checked in Lean for every `k`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- A block plan of one round: per block (in the order of activation) its node and its
displacement in the plan's coordinates, and whether the block holds a single robot. -/
abbrev EfamPlan_FiveFourEsmoFwdAMove := List (ZMod 5 × ZMod 5 × Bool)

/-- The starting node, in the plan's coordinates, of block `β` in `pl`. If `β` is out of range, `pl.getD` supplies `(0, 0, false)`, so the result is `0`. -/
def efam_N (pl : EfamPlan_FiveFourEsmoFwdAMove) (β : ℕ) : ZMod 5 := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EfamOccIffCommon.common_N pl β
/-- The displacement, in the plan's coordinates, of block `β` in `pl`. If `β` is out of range, `pl.getD` supplies `(0, 0, false)`, so the result is `0`. -/
def efam_D (pl : EfamPlan_FiveFourEsmoFwdAMove) (β : ℕ) : ZMod 5 := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EfamOccIffCommon.common_D pl β
/-- Whether block `β` in `pl` holds a single robot. If `β` is out of range, `pl.getD` supplies `(0, 0, false)`, so the result is `false`. -/
def efam_S (pl : EfamPlan_FiveFourEsmoFwdAMove) (β : ℕ) : Bool := (pl.getD β (0, 0, false)).2.2

/-- The occupied nodes when the active robot is in block `β` (`f`: an earlier robot of the
block has already moved). -/
def efam_occ (pl : EfamPlan_FiveFourEsmoFwdAMove) (β : ℕ) (f : Bool) (u : ZMod 5) : Bool :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EfamOccIffCommon.common_occ pl β f u

/-- The two canonical shapes: four occupied nodes with the hole at `0`, and the split
configuration `{0, 1, 3}`. -/
def efam_S0 : Bool → ZMod 5 → Bool
  | true, u => u != 0
  | false, u => u == 0 || u == 1 || u == 3

/-- The moves the adversary can force in the canonical shapes. -/
def efam_CL : Bool → ZMod 5 → ZMod 5 → Bool
  | true, x, d => ((x == 1 || x == 4) && d == 0) || (x == 2 && d == -1) || (x == 3 && d == 1)
  | false, x, d => (x == 0 && d == -1) || (x == 1 && d == 1) || (x == 3 && (d == 1 || d == -1))

/-- Whether a robot at relative position `x` may be forced to move by displacement `δ` when the occupied nodes are given by `occ`. This means that for some shape `kind` and hole offset `h`, `occ u` agrees with `efam_S0 kind (u - h)` for every `u`, and `efam_CL kind (x - h) δ = true`, i.e. the displacement is one the adversary can force from `x - h` in that canonical shape. -/
abbrev efam_legal (occ : ZMod 5 → Bool) (x δ : ZMod 5) : Prop :=
  ∃ kind : Bool, ∃ h : ZMod 5, (∀ u : ZMod 5, occ u = efam_S0 kind (u - h)) ∧
    efam_CL kind (x - h) δ = true

/-- Whether every turn of the plan `pl` is legal. For every block index `β : Fin pl.length` and flag `f`, if `f = true` then block `β` is not single (`efam_S pl β = false`), and the plan's node and displacement `efam_N pl β` and `efam_D pl β` are `efam_legal` for the occupancy `efam_occ pl β f`. -/
abbrev efam_planOK (pl : EfamPlan_FiveFourEsmoFwdAMove) : Prop :=
  ∀ β : Fin pl.length, ∀ f : Bool, (f = true → efam_S pl β = false) →
    efam_legal (efam_occ pl β f) (efam_N pl β) (efam_D pl β)

/-- The rotation round: every robot steps `+1`. -/
def efam_rot : EfamPlan_FiveFourEsmoFwdAMove :=
  [(3, 1, false), (4, 1, true), (1, 1, false), (2, 1, true), (4, 1, false)]
/-- The rotation plan `efam_rot` with its final entry omitted: every listed block steps by `+1`, with the same starting nodes and single-robot flags as the corresponding entries of `efam_rot`. -/
def efam_rot' : EfamPlan_FiveFourEsmoFwdAMove :=
  [(3, 1, false), (4, 1, true), (1, 1, false), (2, 1, true)]
/-- The first round when at least two robots stand at node `4`. -/
def efam_B : EfamPlan_FiveFourEsmoFwdAMove :=
  [(3, 1, false), (4, -1, true), (1, 0, false), (2, -1, false), (4, 1, true), (4, -1, false)]
/-- The first-round plan `efam_B` with its final entry omitted: the listed blocks have the same starting nodes, displacements and single-robot flags as the corresponding entries of `efam_B`. -/
def efam_B' : EfamPlan_FiveFourEsmoFwdAMove :=
  [(3, 1, false), (4, -1, true), (1, 0, false), (2, -1, false), (4, 1, true)]
/-- The first round when one robot stands at node `4` and two at node `3`. -/
def efam_Dp : EfamPlan_FiveFourEsmoFwdAMove :=
  [(1, 0, false), (2, -1, false), (3, -1, true), (3, 1, false), (4, 1, true)]

/-- Cancelling the hole position `y` and the orientation sign `sign e` from an equation between two translated positions: `y + sign e * a = y + sign e * b` holds exactly when `a = b`. -/
private theorem efam_cancel (y : ZMod 5) (e : Bool) (a b : ZMod 5) :
    y + sign e * a = y + sign e * b ↔ a = b :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCancel.sign_add_mul_cancel y e a b

/-- With no multiplicity detection, the view of configuration `c` at position `p` under orientation `o` records, at each offset `z`, whether some robot of `c` is at `p + sign o * z` (as `1`) or not (as `0`). -/
private theorem efam_view {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) (o : Bool) :
    view .none c p o = fun z => if (∃ j, c j = p + sign o * z) then 1 else 0 :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoView.view_none_eq_ite c p o

/-- Given the five forced responses `h0`, `h1`, `hA1`, `hA2` and `hV` of `alg` on the canonical views, and a displacement `δ` allowed by `efam_CL kind x δ` from relative position `x` in shape `kind`, there is an orientation `o` such that applying `alg` to the view of shape `kind` seen from `x` under `o` moves by `δ`: `x + sign o * (alg.move 5 ...).delta = x + δ`. -/
private theorem efam_canon (alg : RingProgram)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (kind : Bool) (x δ : ZMod 5) (hL : efam_CL kind x δ = true) :
    ∃ o : Bool, x + sign o * (alg.move 5
      (fun z => if efam_S0 kind (x + sign o * z) = true then 1 else 0)).delta = x + δ := by
  cases kind
  · have hc : ∀ x δ : ZMod 5, efam_CL false x δ = true →
        (x = 0 ∧ δ = -1) ∨ (x = 1 ∧ δ = 1) ∨ (x = 3 ∧ δ = 1) ∨ (x = 3 ∧ δ = -1) := by
      decide
    have hv : ∀ o : Bool,
        (fun z : ZMod 5 => if efam_S0 false (3 + sign o * z) = true then 1 else 0) =
          (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
      intro o; funext z; revert o z; decide
    rcases hc x δ hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨true, ?_⟩
      have hw : (fun z : ZMod 5 => if efam_S0 false (0 + sign true * z) = true then 1 else 0) =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) := by
        funext z; revert z; decide
      rw [hw, hA1]; decide
    · refine ⟨true, ?_⟩
      have hw : (fun z : ZMod 5 => if efam_S0 false (1 + sign true * z) = true then 1 else 0) =
          (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
        funext z; revert z; decide
      rw [hw, hA2]; decide
    · cases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
      | stay => exact absurd hmv hV
      | fwd => exact ⟨true, by rw [hv, hmv]; decide⟩
      | bwd => exact ⟨false, by rw [hv, hmv]; decide⟩
    · cases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
      | stay => exact absurd hmv hV
      | fwd => exact ⟨false, by rw [hv, hmv]; decide⟩
      | bwd => exact ⟨true, by rw [hv, hmv]; decide⟩
  · have hc : ∀ x δ : ZMod 5, efam_CL true x δ = true →
        (x = 1 ∧ δ = 0) ∨ (x = 4 ∧ δ = 0) ∨ (x = 2 ∧ δ = -1) ∨ (x = 3 ∧ δ = 1) := by
      decide
    rcases hc x δ hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨true, ?_⟩
      have hw : (fun z : ZMod 5 => if efam_S0 true (1 + sign true * z) = true then 1 else 0) =
          (fun z => if z = -1 then 0 else 1) := by
        funext z; revert z; decide
      rw [hw, h0]; decide
    · refine ⟨false, ?_⟩
      have hw : (fun z : ZMod 5 => if efam_S0 true (4 + sign false * z) = true then 1 else 0) =
          (fun z => if z = -1 then 0 else 1) := by
        funext z; revert z; decide
      rw [hw, h0]; decide
    · refine ⟨true, ?_⟩
      have hw : (fun z : ZMod 5 => if efam_S0 true (2 + sign true * z) = true then 1 else 0) =
          (fun z => if z = -2 then 0 else 1) := by
        funext z; revert z; decide
      rw [hw, h1]; decide
    · refine ⟨false, ?_⟩
      have hw : (fun z : ZMod 5 => if efam_S0 true (3 + sign false * z) = true then 1 else 0) =
          (fun z => if z = -2 then 0 else 1) := by
        funext z; revert z; decide
      rw [hw, h1]; decide

/-- Given the five forced responses `h0`, `h1`, `hA1`, `hA2` and `hV`, a configuration `c` whose occupied nodes, relative to hole `y` and orientation `e`, are exactly those with `occ u = true` (`hocc`), and a robot `jr` at `c jr = y + sign e * x` (`hx`) for which `efam_legal occ x δ` holds (`hL`), there is an orientation `o` under which `jr` is sent by `dest .none alg c o jr` to `y + sign e * (x + δ)`. -/
private theorem efam_move (alg : RingProgram)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (c : Fin alg.robots → ZMod 5) (y : ZMod 5) (e : Bool) (occ : ZMod 5 → Bool)
    (hocc : ∀ u, (∃ j, c j = y + sign e * u) ↔ occ u = true) (jr : Fin alg.robots)
    (x δ : ZMod 5) (hx : c jr = y + sign e * x) (hL : efam_legal occ x δ) :
    ∃ o, dest .none alg c o jr = y + sign e * (x + δ) := by
  obtain ⟨kind, h, hS, hC⟩ := hL
  obtain ⟨o', ho'⟩ := efam_canon alg h0 h1 hA1 hA2 hV kind (x - h) δ hC
  have hsg : (sign (if e then o' else !o') : ZMod 5) = sign e * sign o' := by
    cases e <;> cases o' <;> decide
  refine ⟨if e then o' else !o', ?_⟩
  have hview : view .none c (c jr) (if e then o' else !o') =
      fun z => if efam_S0 kind (x - h + sign o' * z) = true then 1 else 0 := by
    rw [efam_view]
    funext z
    refine if_congr ?_ rfl rfl
    rw [hx, hsg, show y + sign e * x + sign e * sign o' * z = y + sign e * (x + sign o' * z) by
      ring, hocc, hS, show x + sign o' * z - h = x - h + sign o' * z by ring]
  have hd : sign o' * (alg.move 5
      (fun z => if efam_S0 kind (x - h + sign o' * z) = true then 1 else 0)).delta = δ :=
    add_left_cancel ho'
  unfold dest
  rw [hview, hx, hsg, mul_assoc, hd]
  ring

/-- If `efam_legal occ x δ` holds for some `x` and `δ`, then `occ` marks at least two distinct nodes `u` and `v` as occupied: `u ≠ v`, `occ u = true` and `occ v = true`. The unused displacement `δ` and position `x` matter only through the legality hypothesis `hL`. -/
private theorem efam_two (occ : ZMod 5 → Bool) (x δ : ZMod 5) (hL : efam_legal occ x δ) :
    ∃ u v, u ≠ v ∧ occ u = true ∧ occ v = true := by
  obtain ⟨kind, h, hS, -⟩ := hL
  have hb : ∀ kind : Bool, ∃ a b : ZMod 5, a ≠ b ∧ efam_S0 kind a = true ∧
      efam_S0 kind b = true := by decide
  obtain ⟨a, b, hab, ha, hb'⟩ := hb kind
  refine ⟨h + a, h + b, fun he => hab (add_left_cancel he), ?_, ?_⟩
  · rw [hS, add_sub_cancel_left]; exact ha
  · rw [hS, add_sub_cancel_left]; exact hb'

/-- The occupied nodes at the turn of slot `i`, from the blocks. -/
private theorem efam_occ_iff {k : ℕ} (pl : EfamPlan_FiveFourEsmoFwdAMove) (bl : Fin k → ℕ) (hmono : Monotone bl)
    (hlt : ∀ j, bl j < pl.length) (hsurj : ∀ β, β < pl.length → ∃ j, bl j = β)
    (i : Fin k) (u : ZMod 5) :
    (∃ j : Fin k, efam_N pl (bl j) + (if j.val < i.val then efam_D pl (bl j) else 0) = u) ↔
      efam_occ pl (bl i) (decide (∃ j : Fin k, j.val < i.val ∧ bl j = bl i)) u = true := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EfamOccIffCommon.common_occ_iff pl bl hmono hlt hsurj i u

/-- The positions of the slots at the turn `i` of round `r`. -/
def efam_cfg {k : ℕ} (Y : ℕ → ZMod 5) (E : ℕ → Bool) (PL : ℕ → EfamPlan_FiveFourEsmoFwdAMove)
    (BL : ℕ → Fin k → ℕ) (r i : ℕ) (j : Fin k) : ZMod 5 :=
  Y r + sign (E r) * (efam_N (PL r) (BL r j) + if j.val < i then efam_D (PL r) (BL r j) else 0)

private theorem efam_cfg_next {k : ℕ} (hk : 0 < k) (Y : ℕ → ZMod 5) (E : ℕ → Bool)
    (PL : ℕ → EfamPlan_FiveFourEsmoFwdAMove) (BL : ℕ → Fin k → ℕ)
    (hchain : ∀ r j, Y r + sign (E r) * (efam_N (PL r) (BL r j) + efam_D (PL r) (BL r j)) =
      Y (r + 1) + sign (E (r + 1)) * efam_N (PL (r + 1)) (BL (r + 1) j))
    (t : ℕ) (j : Fin k) :
    efam_cfg Y E PL BL ((t + 1) / k) ((t + 1) % k) j =
      if j.val = t % k then
        Y (t / k) + sign (E (t / k)) * (efam_N (PL (t / k)) (BL (t / k) j) +
          efam_D (PL (t / k)) (BL (t / k) j))
      else efam_cfg Y E PL BL (t / k) (t % k) j := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EfamOccIffCommon.common_cfg_next hk Y E PL BL hchain t j

/-- **A plan gives an execution**: round `r` follows the block plan `PL r` in the frame
`Y r + sign (E r) * ·`, the robots being activated in the fixed order `π`. -/
private theorem efam_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (Y : ℕ → ZMod 5) (E : ℕ → Bool) (PL : ℕ → EfamPlan_FiveFourEsmoFwdAMove) (BL : ℕ → Fin alg.robots → ℕ)
    (hstart : ∀ j, s alg.robots (π j) = Y 0 + sign (E 0) * efam_N (PL 0) (BL 0 j))
    (hchain : ∀ r j, Y r + sign (E r) * (efam_N (PL r) (BL r j) + efam_D (PL r) (BL r j)) =
      Y (r + 1) + sign (E (r + 1)) * efam_N (PL (r + 1)) (BL (r + 1) j))
    (hmono : ∀ r, Monotone (BL r)) (hlt : ∀ r j, BL r j < (PL r).length)
    (hsurj : ∀ r β, β < (PL r).length → ∃ j, BL r j = β)
    (hsingle : ∀ r i j, BL r i = BL r j → efam_S (PL r) (BL r i) = true → i = j)
    (hok : ∀ r, efam_planOK (PL r)) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  classical
  have hocc : ∀ r (i : Fin alg.robots) u,
      (∃ a, efam_cfg Y E PL BL r i (π.symm a) = Y r + sign (E r) * u) ↔
        efam_occ (PL r) (BL r i)
          (decide (∃ j : Fin alg.robots, j.val < i.val ∧ BL r j = BL r i)) u = true := by
    intro r i u
    rw [← efam_occ_iff (PL r) (BL r) (hmono r) (hlt r) (hsurj r) i u]
    constructor
    · rintro ⟨a, ha⟩
      unfold efam_cfg at ha
      exact ⟨π.symm a, (efam_cancel _ _ _ _).mp ha⟩
    · rintro ⟨j, hj⟩
      refine ⟨π j, ?_⟩
      unfold efam_cfg
      rw [Equiv.symm_apply_apply, hj]
  have hleg : ∀ r (i : Fin alg.robots), efam_legal (efam_occ (PL r) (BL r i)
      (decide (∃ j : Fin alg.robots, j.val < i.val ∧ BL r j = BL r i)))
      (efam_N (PL r) (BL r i)) (efam_D (PL r) (BL r i)) := by
    intro r i
    refine hok r ⟨BL r i, hlt r i⟩ _ ?_
    intro hf
    show efam_S (PL r) (BL r i) = false
    rw [decide_eq_true_eq] at hf
    obtain ⟨j, hji, hjb⟩ := hf
    cases hS : efam_S (PL r) (BL r i)
    · rfl
    · exfalso
      have := hsingle r j i hjb (by rw [hjb]; exact hS)
      rw [this] at hji
      exact lt_irrefl _ hji
  have hstep : ∀ r (i : Fin alg.robots), ∃ o, dest axes.multiplicity alg
      (fun a => efam_cfg Y E PL BL r i (π.symm a)) o (π i) =
      Y r + sign (E r) * (efam_N (PL r) (BL r i) + efam_D (PL r) (BL r i)) := by
    intro r i
    rw [hm]
    refine efam_move alg h0 h1 hA1 hA2 hV _ (Y r) (E r) _ (hocc r i) (π i) _ _ ?_ (hleg r i)
    simp [efam_cfg]
  choose O hO using hstep
  refine ⟨⟨fun t a => efam_cfg Y E PL BL (t / alg.robots) (t % alg.robots) (π.symm a),
    fun t => {π ⟨t % alg.robots, Nat.mod_lt t hk⟩},
    fun t _ => O (t / alg.robots) ⟨t % alg.robots, Nat.mod_lt t hk⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · funext a
    simp only [Nat.zero_div, Nat.zero_mod]
    unfold efam_cfg
    rw [ite_eq_right (Nat.not_lt_zero _), add_zero, ← hstart, Equiv.apply_symm_apply]
  · intro t a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    refine Eq.trans ?_ (hO (t / alg.robots) ⟨t % alg.robots, Nat.mod_lt t hk⟩).symm
    show efam_cfg Y E PL BL ((t + 1) / alg.robots) ((t + 1) % alg.robots)
      (π.symm (π ⟨t % alg.robots, Nat.mod_lt t hk⟩)) = _
    rw [Equiv.symm_apply_apply, efam_cfg_next hk Y E PL BL hchain t, ite_eq_left rfl]
  · intro t a ha
    rw [Set.mem_singleton_iff] at ha
    show efam_cfg Y E PL BL ((t + 1) / alg.robots) ((t + 1) % alg.robots) (π.symm a) =
      efam_cfg Y E PL BL (t / alg.robots) (t % alg.robots) (π.symm a)
    rw [efam_cfg_next hk Y E PL BL hchain t, ite_eq_right]
    intro hv
    exact ha ((π.apply_symm_apply a).symm.trans (congrArg π (Fin.ext hv)))
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
    · intro a t
      refine ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩
      · have : t ≤ alg.robots * t := Nat.le_mul_of_pos_left t hk
        omega
      · have hmod : (alg.robots * t + (π.symm a).val) % alg.robots = (π.symm a).val := by
          simp [Nat.mod_eq_of_lt (π.symm a).isLt]
        show a ∈ ({π ⟨_, _⟩} : Set _)
        rw [Set.mem_singleton_iff]
        conv_lhs => rw [← π.apply_symm_apply a]
        congr 1
        exact Fin.ext hmod.symm
    · show ({π ⟨t % alg.robots, _⟩} : Set _) = {π j}
      congr 2
      exact Fin.ext htj
  · apply not_gathers_of_forall
    intro t hg
    obtain ⟨u, v, huv, hu, hv⟩ :=
      efam_two _ _ _ (hleg (t / alg.robots) ⟨t % alg.robots, Nat.mod_lt t hk⟩)
    obtain ⟨a, ha⟩ := (hocc _ _ u).mpr hu
    obtain ⟨b, hb⟩ := (hocc _ _ v).mpr hv
    apply huv
    rw [← efam_cancel (Y (t / alg.robots)) (E (t / alg.robots)), ← ha, ← hb]
    exact hg a b

/-- **Assembly**: a first round `pl0` in the frame `y + sign e0 * ·`, then the rotation `pl1`
forever, in the frame moved by `c1` (and reflected when `f1 = false`). -/
private theorem efam_assemble (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hk : 0 < alg.robots) (y : ZMod 5) (e0 f1 : Bool) (c1 : ZMod 5) (pl0 pl1 : EfamPlan_FiveFourEsmoFwdAMove)
    (m : List ℕ) (rank : Fin alg.robots → ℕ)
    (hrlt : ∀ j, rank j < pl0.length)
    (hrsurj : ∀ β, β < pl0.length → ∃ j, rank j = β)
    (hrsingle : ∀ i j, rank i = rank j → efam_S pl0 (rank i) = true → i = j)
    (hrstart : ∀ j, s alg.robots j = y + sign e0 * efam_N pl0 (rank j))
    (hok0 : efam_planOK pl0) (hok1 : efam_planOK pl1)
    (hrot : ∀ β : Fin pl1.length, efam_D pl1 β = 1)
    (hmlt : ∀ β : Fin pl0.length, m.getD β 0 < pl1.length)
    (hmmono : ∀ β γ : Fin pl0.length, β ≤ γ → m.getD β 0 ≤ m.getD γ 0)
    (hmsurj : ∀ γ : Fin pl1.length, ∃ β : Fin pl0.length, m.getD β 0 = γ)
    (hmsingle : ∀ β γ : Fin pl0.length, m.getD β 0 = m.getD γ 0 →
      efam_S pl1 (m.getD β 0) = true → β = γ ∧ efam_S pl0 β = true)
    (hmchain : ∀ β : Fin pl0.length,
      efam_N pl0 β + efam_D pl0 β = c1 + sign f1 * efam_N pl1 (m.getD β 0)) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  obtain ⟨π, hπ⟩ := exists_perm_monotone_rank hk rank
  have hE1 : (sign (if f1 then e0 else !e0) : ZMod 5) = sign e0 * sign f1 := by
    cases e0 <;> cases f1 <;> decide
  refine efam_exec axes hm hs ho alg hn s h0 h1 hA1 hA2 hV hk π
    (fun r => if r = 0 then y else
      y + sign e0 * c1 + sign (if f1 then e0 else !e0) * ((r - 1 : ℕ) : ZMod 5))
    (fun r => if r = 0 then e0 else if f1 then e0 else !e0)
    (fun r => if r = 0 then pl0 else pl1)
    (fun r j => if r = 0 then rank (π j) else m.getD (rank (π j)) 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    simp only [↓reduceIte]
    exact hrstart (π j)
  · intro r j
    rcases r with _ | r
    · simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.sub_self, Nat.cast_zero, mul_zero,
        add_zero, zero_add]
      have hc := hmchain ⟨rank (π j), hrlt _⟩
      dsimp only at hc
      rw [hc, hE1]
      ring
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hr := hrot ⟨m.getD (rank (π j)) 0, hmlt ⟨rank (π j), hrlt _⟩⟩
      dsimp only at hr
      rw [hr]
      push_cast
      ring
  · intro r
    rcases r with _ | r
    · simp only [↓reduceIte]
      exact hπ
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      intro i j hij
      exact hmmono ⟨_, hrlt (π i)⟩ ⟨_, hrlt (π j)⟩ (Fin.mk_le_mk.mpr (hπ hij))
  · intro r j
    rcases r with _ | r
    · simp only [↓reduceIte]
      exact hrlt _
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact hmlt ⟨_, hrlt (π j)⟩
  · intro r β hβ
    rcases r with _ | r
    · simp only [↓reduceIte] at hβ ⊢
      obtain ⟨a, ha⟩ := hrsurj β hβ
      exact ⟨π.symm a, by rw [Equiv.apply_symm_apply, ha]⟩
    · simp only [Nat.add_one_ne_zero, ↓reduceIte] at hβ ⊢
      obtain ⟨γ, hγ⟩ := hmsurj ⟨β, hβ⟩
      obtain ⟨a, ha⟩ := hrsurj γ γ.isLt
      exact ⟨π.symm a, by rw [Equiv.apply_symm_apply, ha, hγ]⟩
  · intro r i j hij hS
    rcases r with _ | r
    · simp only [↓reduceIte] at hij hS
      exact π.injective (hrsingle _ _ hij hS)
    · simp only [Nat.add_one_ne_zero, ↓reduceIte] at hij hS
      obtain ⟨hb, hS0⟩ := hmsingle ⟨_, hrlt (π i)⟩ ⟨_, hrlt (π j)⟩ hij hS
      exact π.injective (hrsingle _ _ (Fin.mk.inj_iff.mp hb) hS0)
  · intro r
    rcases r with _ | r
    · simp only [↓reduceIte]
      exact hok0
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact hok1

private theorem efam_okB : efam_planOK efam_B := by decide
private theorem efam_okB' : efam_planOK efam_B' := by decide
private theorem efam_okD : efam_planOK efam_Dp := by decide
private theorem efam_okR : efam_planOK efam_rot := by decide
private theorem efam_okR' : efam_planOK efam_rot' := by decide

/-- Case: at least two robots at node `4` of the frame `y + sign e0 * ·`. -/
private theorem efam_caseB (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hk : 0 < alg.robots) (y : ZMod 5) (e0 : Bool) (u : Fin alg.robots → ZMod 5)
    (hu : ∀ j, s alg.robots j = y + sign e0 * u j) (hu0 : ∀ j, u j ≠ 0)
    (hcv : ∀ x, x ≠ 0 → ∃ j, u j = x) (j1 j2 : Fin alg.robots) (h12 : j1 ≠ j2)
    (hj1 : u j1 = 4) (hj2 : u j2 = 4) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  classical
  let rank : Fin alg.robots → ℕ := fun j =>
    if j = j1 then 1 else if j = j2 then 4 else if u j = 3 then 0 else if u j = 1 then 2 else
      if u j = 2 then 3 else 5
  have hfour : ∀ j, u j ≠ 1 → u j ≠ 2 → u j ≠ 3 → u j = 4 := by
    intro j a b c
    have d := hu0 j
    revert a b c d
    generalize u j = x
    revert x
    decide
  have hle : ∀ j, rank j ≤ 5 := by
    intro j; simp only [rank]; split_ifs <;> omega
  have hr1 : ∀ j, rank j = 1 → j = j1 := by
    intro j h
    by_contra hne
    simp only [rank, ite_eq_right hne] at h
    split_ifs at h <;> omega
  have hr4 : ∀ j, rank j = 4 → j = j2 := by
    intro j h
    by_contra hne
    simp only [rank] at h
    split_ifs at h <;> omega
  have hr5 : ∀ j, rank j = 5 → u j = 4 ∧ j ≠ j1 ∧ j ≠ j2 := by
    intro j h
    simp only [rank] at h
    split_ifs at h with ha hb hc hd he <;> first | omega | exact ⟨hfour j hd he hc, ha, hb⟩
  have hN : ∀ j, rank j ≠ 5 → efam_N efam_B (rank j) = u j := by
    intro j h
    simp only [rank] at h ⊢
    split_ifs at h ⊢ with ha hb hc hd he
    · rw [ha, hj1]; rfl
    · rw [hb, hj2]; rfl
    · rw [hc]; rfl
    · rw [hd]; rfl
    · rw [he]; rfl
    · exact absurd rfl h
  have hnot4 : ∀ j, u j ≠ 4 → j ≠ j1 ∧ j ≠ j2 := by
    intro j h
    exact ⟨fun he => h (he ▸ hj1), fun he => h (he ▸ hj2)⟩
  have hs0 : ∃ j, rank j = 0 := by
    obtain ⟨j, hj⟩ := hcv 3 (by decide)
    obtain ⟨n1, n2⟩ := hnot4 j (by rw [hj]; decide)
    exact ⟨j, by simp only [rank]; rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left hj]⟩
  have hs2 : ∃ j, rank j = 2 := by
    obtain ⟨j, hj⟩ := hcv 1 (by decide)
    obtain ⟨n1, n2⟩ := hnot4 j (by rw [hj]; decide)
    exact ⟨j, by simp only [rank]; rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right (by rw [hj]; decide),
      ite_eq_left hj]⟩
  have hs3 : ∃ j, rank j = 3 := by
    obtain ⟨j, hj⟩ := hcv 2 (by decide)
    obtain ⟨n1, n2⟩ := hnot4 j (by rw [hj]; decide)
    exact ⟨j, by simp only [rank]; rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right (by rw [hj]; decide),
      ite_eq_right (by rw [hj]; decide), ite_eq_left hj]⟩
  have hs1 : rank j1 = 1 := ite_eq_left rfl
  have hs4 : rank j2 = 4 := (ite_eq_right (Ne.symm h12)).trans (ite_eq_left rfl)
  have hsing : ∀ (pl : EfamPlan_FiveFourEsmoFwdAMove), (∀ β, β < pl.length → efam_S pl β = true → β = 1 ∨ β = 4) →
      ∀ i j, rank i = rank j → efam_S pl (rank i) = true → rank i < pl.length → i = j := by
    intro pl hpl i j hij hS hlt
    rcases hpl _ hlt hS with h | h
    · rw [hr1 i h, hr1 j (by rw [← hij]; exact h)]
    · rw [hr4 i h, hr4 j (by rw [← hij]; exact h)]
  by_cases h3 : ∃ j3, j3 ≠ j1 ∧ j3 ≠ j2 ∧ u j3 = 4
  · obtain ⟨j3, h31, h32, hj3⟩ := h3
    have hs5 : rank j3 = 5 := by
      simp only [rank]
      rw [ite_eq_right h31, ite_eq_right h32, ite_eq_right (by rw [hj3]; decide), ite_eq_right (by rw [hj3]; decide),
        ite_eq_right (by rw [hj3]; decide)]
    have hlt : ∀ j, rank j < efam_B.length := fun j => by
      have := hle j; show rank j < 6; omega
    refine efam_assemble axes hm hs ho alg hn s h0 h1 hA1 hA2 hV hk y e0 false 2 efam_B efam_rot
      [0, 1, 2, 2, 3, 4] rank hlt ?_ ?_ ?_ efam_okB efam_okR (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    · intro β hβ
      change β < 6 at hβ
      interval_cases β
      exacts [hs0, ⟨j1, hs1⟩, hs2, hs3, ⟨j2, hs4⟩, ⟨j3, hs5⟩]
    · intro i j hij hS
      exact hsing efam_B (by decide) i j hij hS (hlt i)
    · intro j
      rw [hu j]
      congr 2
      by_cases h5 : rank j = 5
      · rw [h5, (hr5 j h5).1]; rfl
      · exact (hN j h5).symm
  · have hle4 : ∀ j, rank j ≤ 4 := by
      intro j
      have := hle j
      by_contra hc
      obtain ⟨h4, n1, n2⟩ := hr5 j (by omega)
      exact h3 ⟨j, n1, n2, h4⟩
    have hlt : ∀ j, rank j < efam_B'.length := fun j => by
      have := hle4 j; show rank j < 5; omega
    refine efam_assemble axes hm hs ho alg hn s h0 h1 hA1 hA2 hV hk y e0 false 2 efam_B' efam_rot'
      [0, 1, 2, 2, 3] rank hlt ?_ ?_ ?_ efam_okB' efam_okR' (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    · intro β hβ
      change β < 5 at hβ
      interval_cases β
      exacts [hs0, ⟨j1, hs1⟩, hs2, hs3, ⟨j2, hs4⟩]
    · intro i j hij hS
      exact hsing efam_B' (by decide) i j hij hS (hlt i)
    · intro j
      rw [hu j]
      congr 2
      have h5 : rank j ≠ 5 := by have := hle4 j; omega
      have hBB : ∀ β, β < 5 → efam_N efam_B' β = efam_N efam_B β := by decide
      rw [hBB _ (hlt j), hN j h5]

/-- Case: one robot at node `4` and at least two at node `3` of the frame `y + sign e0 * ·`. -/
private theorem efam_caseD (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hk : 0 < alg.robots) (y : ZMod 5) (e0 : Bool) (u : Fin alg.robots → ZMod 5)
    (hu : ∀ j, s alg.robots j = y + sign e0 * u j) (hu0 : ∀ j, u j ≠ 0)
    (hcv : ∀ x, x ≠ 0 → ∃ j, u j = x) (j1 j2 : Fin alg.robots) (h12 : j1 ≠ j2)
    (hj1 : u j1 = 3) (hj2 : u j2 = 3) (huniq : ∀ i j, u i = 4 → u j = 4 → i = j) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  classical
  let rank : Fin alg.robots → ℕ := fun j =>
    if j = j1 then 2 else if u j = 1 then 0 else if u j = 2 then 1 else if u j = 3 then 3 else 4
  have hfour : ∀ j, u j ≠ 1 → u j ≠ 2 → u j ≠ 3 → u j = 4 := by
    intro j a b c
    have d := hu0 j
    revert a b c d
    generalize u j = x
    revert x
    decide
  have hlt : ∀ j, rank j < efam_Dp.length := by
    intro j; show rank j < 5; simp only [rank]; split_ifs <;> omega
  have hr2 : ∀ j, rank j = 2 → j = j1 := by
    intro j h
    by_contra hne
    simp only [rank, ite_eq_right hne] at h
    split_ifs at h <;> omega
  have hr4 : ∀ j, rank j = 4 → u j = 4 := by
    intro j h
    simp only [rank] at h
    split_ifs at h with ha hb hc hd <;> first | omega | exact hfour j hb hc hd
  have hN : ∀ j, efam_N efam_Dp (rank j) = u j := by
    intro j
    simp only [rank]
    split_ifs with ha hb hc hd
    · rw [ha, hj1]; rfl
    · rw [hb]; rfl
    · rw [hc]; rfl
    · rw [hd]; rfl
    · rw [hfour j hb hc hd]; rfl
  have hn1 : ∀ j, u j ≠ 3 → j ≠ j1 := fun j h he => h (he ▸ hj1)
  refine efam_assemble axes hm hs ho alg hn s h0 h1 hA1 hA2 hV hk y e0 true 3 efam_Dp efam_rot'
    [0, 0, 1, 2, 3] rank hlt ?_ ?_ ?_ efam_okD efam_okR' (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  · intro β hβ
    change β < 5 at hβ
    interval_cases β
    · obtain ⟨j, hj⟩ := hcv 1 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_right (hn1 j (by rw [hj]; decide)), ite_eq_left hj]⟩
    · obtain ⟨j, hj⟩ := hcv 2 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_right (hn1 j (by rw [hj]; decide)),
        ite_eq_right (by rw [hj]; decide), ite_eq_left hj]⟩
    · exact ⟨j1, ite_eq_left rfl⟩
    · exact ⟨j2, by simp only [rank]; rw [ite_eq_right (Ne.symm h12), ite_eq_right (by rw [hj2]; decide),
        ite_eq_right (by rw [hj2]; decide), ite_eq_left hj2]⟩
    · obtain ⟨j, hj⟩ := hcv 4 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_right (hn1 j (by rw [hj]; decide)),
        ite_eq_right (by rw [hj]; decide), ite_eq_right (by rw [hj]; decide), ite_eq_right (by rw [hj]; decide)]⟩
  · intro i j hij hS
    have hpl : ∀ β, β < efam_Dp.length → efam_S efam_Dp β = true → β = 2 ∨ β = 4 := by decide
    rcases hpl _ (hlt i) hS with h | h
    · rw [hr2 i h, hr2 j (by rw [← hij]; exact h)]
    · exact huniq i j (hr4 i h) (hr4 j (by rw [← hij]; exact h))
  · intro j
    rw [hu j, hN j]

/-- The other-orientation inner view moves to the nearer endpoint; the pair views step away from the partner and the isolated view moves. -/
theorem fiveFour_esmoFwdAMove (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) = .fwd)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  obtain ⟨y, hy, hcov⟩ := hc
  replace hy : ∀ j, s alg.robots j ≠ y := hy
  replace hcov : ∀ x, x ≠ y → ∃ j, s alg.robots j = x := hcov
  have hk0 : 0 < alg.robots := by omega
  let u : Bool → Fin alg.robots → ZMod 5 := fun e j => sign e * (s alg.robots j - y)
  have hu : ∀ e j, s alg.robots j = y + sign e * u e j := by
    intro e j
    simp only [u]
    rw [← mul_assoc, MobilityMatters.Assemble.ObliviousGraphGathering.sign_mul_self, one_mul]
    ring
  have hu0 : ∀ e j, u e j ≠ 0 := by
    intro e j h
    apply hy j
    rw [hu e j, h, mul_zero, add_zero]
  have hcv : ∀ e x, x ≠ 0 → ∃ j, u e j = x := by
    intro e x hx
    obtain ⟨j, hj⟩ := hcov (y + sign e * x) (by
      intro h
      apply hx
      have h' : sign e * x = 0 := by linear_combination h
      calc x = sign e * sign e * x := by rw [MobilityMatters.Assemble.ObliviousGraphGathering.sign_mul_self, one_mul]
        _ = sign e * (sign e * x) := mul_assoc _ _ _
        _ = 0 := by rw [h', mul_zero])
    refine ⟨j, ?_⟩
    simp only [u]
    rw [hj, add_sub_cancel_left, ← mul_assoc, MobilityMatters.Assemble.ObliviousGraphGathering.sign_mul_self, one_mul]
  have hmir : ∀ j, u false j = - u true j := by
    intro j
    simp only [u, sign, Bool.false_eq_true, ite_false, ite_true]
    ring
  by_cases hB : ∃ j1 j2, j1 ≠ j2 ∧ u true j1 = 4 ∧ u true j2 = 4
  · obtain ⟨j1, j2, h12, hj1, hj2⟩ := hB
    exact efam_caseB axes hm hs ho alg hn s h0 h1 hA1 hA2 hV hk0 y true (u true) (hu true)
      (hu0 true) (hcv true) j1 j2 h12 hj1 hj2
  by_cases hB' : ∃ j1 j2, j1 ≠ j2 ∧ u false j1 = 4 ∧ u false j2 = 4
  · obtain ⟨j1, j2, h12, hj1, hj2⟩ := hB'
    exact efam_caseB axes hm hs ho alg hn s h0 h1 hA1 hA2 hV hk0 y false (u false) (hu false)
      (hu0 false) (hcv false) j1 j2 h12 hj1 hj2
  by_cases hD : ∃ j1 j2, j1 ≠ j2 ∧ u true j1 = 3 ∧ u true j2 = 3
  · obtain ⟨j1, j2, h12, hj1, hj2⟩ := hD
    exact efam_caseD axes hm hs ho alg hn s h0 h1 hA1 hA2 hV hk0 y true (u true) (hu true)
      (hu0 true) (hcv true) j1 j2 h12 hj1 hj2
      (fun i j hi hj => by_contra fun hne => hB ⟨i, j, hne, hi, hj⟩)
  by_cases hD' : ∃ j1 j2, j1 ≠ j2 ∧ u false j1 = 3 ∧ u false j2 = 3
  · obtain ⟨j1, j2, h12, hj1, hj2⟩ := hD'
    exact efam_caseD axes hm hs ho alg hn s h0 h1 hA1 hA2 hV hk0 y false (u false) (hu false)
      (hu0 false) (hcv false) j1 j2 h12 hj1 hj2
      (fun i j hi hj => by_contra fun hne => hB' ⟨i, j, hne, hi, hj⟩)
  exfalso
  have hinj : Function.Injective (u true) := by
    intro i j hij
    by_contra hne
    have hv := hu0 true i
    have hcases : u true i = 1 ∨ u true i = 2 ∨ u true i = 3 ∨ u true i = 4 := by
      revert hv
      generalize u true i = x
      revert x
      decide
    rcases hcases with h | h | h | h
    · exact hB' ⟨i, j, hne, by rw [hmir, h]; decide, by rw [hmir, ← hij, h]; decide⟩
    · exact hD' ⟨i, j, hne, by rw [hmir, h]; decide, by rw [hmir, ← hij, h]; decide⟩
    · exact hD ⟨i, j, hne, h, by rw [← hij]; exact h⟩
    · exact hB ⟨i, j, hne, h, by rw [← hij]; exact h⟩
  have hsub : Finset.univ.image (u true) ⊆ Finset.univ.erase (0 : ZMod 5) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    exact Finset.mem_erase.mpr ⟨hu0 true j, Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hcard
  omega

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
