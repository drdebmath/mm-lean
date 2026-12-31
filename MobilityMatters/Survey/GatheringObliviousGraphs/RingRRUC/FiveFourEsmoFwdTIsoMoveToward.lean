module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCancel
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoView
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCanonCommon

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay, inner robots step out, pair only toward, isolated view moves

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_esmoFwdT_isoMoveToward` → PROVED.
Piece of hub task #1472 (`RingRRUC.fiveFour_esmoFwdT`, itself a piece of #1397
`fiveFour_endStayMiddleOut`).  Endpoints stay, inner robots step out, pair robots can only step onto the partner (`P1 = fwd`, `P2 = bwd`), and the isolated view `{0,2,3}` moves.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-!
**Status (hub #1516): PROVED** (as a case of Corollary III.1 under the case hypotheses of the stub;
standard axioms only; arbitrary multiplicities, every team `k ≥ 5`).  The header above keeps the
stub's wording.

| source | Lean | status |
|---|---|---|
| Navarra2025Oblivious Cor. III.1 (pp. 5–6), this case | `fiveFour_esmoFwdT_isoMoveToward` | PROVED |

**The adversary** chooses the cyclic order (the round-robin permutation is part of the execution)
and the orientations; it uses the views `E` (h0), `I` (h1), `Vi` (hV) and the pair views
`P1 = fwd`, `P2 = bwd` (hP1, hP2); `I'` (h2) is not needed.  The block-plan machinery is that of
`FiveFourEsmoFwdTIsoMoveFree.lean` (hub #1515), copied with the prefix `efto_`; the legal moves of
the split configuration `{0, 1, 3}` are now `0 ↦ +1`, `1 ↦ -1` (onto the partner) and `3 ↦ ±1`.
Write the start as `y + ε u` (hole `y`, `u ∈ {1,2,3,4}`, either orientation `ε`).  Round 0 follows
one of three block plans (`efto_P1`: one robot at `1` and at `4`, two at `2`; `efto_P2`: one at `1`,
two at `4`; `efto_P3`: two at `1` and two at `4`; with the mirror frame these cover every start with
`k ≥ 5`), after which the configuration is the rotation shape `[4, 1^p, 2, 4^q]` (relative to its
hole, `efto_R`), in which every robot steps `+1` once per round, so the shape recurs translated
forever.  In every turn the configuration is four occupied nodes or the split configuration; each
block's move is one the adversary can force there (`efto_planOK`, checked by `decide`), and no
configuration with two occupied nodes is gathered.  Found by an exhaustive search over block plans
(round 0 followed by a rotation) and checked against a brute-force game solver for `k = 5..7`.
-/

/-- A block plan of one round: per block (in the order of activation) its node and its
displacement in the plan's coordinates, and whether the block holds a single robot. -/
abbrev EftoPlan := List (ZMod 5 × ZMod 5 × Bool)

/-- The node of block `β` of the plan `pl`, in the plan's coordinates. If `β` is out of range, `pl.getD β (0, 0, false)` defaults to `(0, 0, false)`, so `efto_N pl β = 0`. -/
def efto_N (pl : EftoPlan) (β : ℕ) : ZMod 5 := (pl.getD β (0, 0, false)).1
/-- The displacement of block `β` of the plan `pl`, in the plan's coordinates. If `β` is out of range, `pl.getD β (0, 0, false)` defaults to `(0, 0, false)`, so `efto_D pl β = 0`. -/
def efto_D (pl : EftoPlan) (β : ℕ) : ZMod 5 := (pl.getD β (0, 0, false)).2.1
/-- Whether block `β` of the plan `pl` holds a single robot. If `β` is out of range, `pl.getD β (0, 0, false)` defaults to `(0, 0, false)`, so `efto_S pl β = false`. -/
def efto_S (pl : EftoPlan) (β : ℕ) : Bool := (pl.getD β (0, 0, false)).2.2

/-- The occupied nodes when the active robot is in block `β` (`f`: an earlier robot of the
block has already moved). -/
def efto_occ (pl : EftoPlan) (β : ℕ) (f : Bool) (u : ZMod 5) : Bool :=
  (List.range β).any (fun g => efto_N pl g + efto_D pl g == u) ||
    (f && efto_N pl β + efto_D pl β == u) || efto_N pl β == u ||
    (List.range pl.length).any (fun g => decide (β < g) && efto_N pl g == u)

/-- The two canonical shapes: four occupied nodes with the hole at `0`, and the split
configuration `{0, 1, 3}`. -/
def efto_S0 : Bool → ZMod 5 → Bool := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCanonCommon.S0

/-- The moves the adversary can force in the canonical shapes. -/
def efto_CL : Bool → ZMod 5 → ZMod 5 → Bool := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCanonCommon.CL

/-- A move `δ` from `x` is legal for the occupancy `occ` when some canonical shape `kind`, translated by `h`, describes `occ` exactly (`occ u = efto_S0 kind (u - h)` for every `u`) and the canonical forced-move table allows the move at the relative position `x - h`, i.e. `efto_CL kind (x - h) δ = true`. -/
abbrev efto_legal (occ : ZMod 5 → Bool) (x δ : ZMod 5) : Prop := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCanonCommon.legal occ x δ

/-- A plan `pl` is OK when every block `β : Fin pl.length` can be forced at every flag `f` compatible with it: if `f = true` (an earlier robot of the block has already moved), then `efto_S pl β = false`, the block is not a singleton. In that case the block's own move `(efto_N pl β, efto_D pl β)` is `efto_legal` for the occupancy `efto_occ pl β f`. -/
abbrev efto_planOK (pl : EftoPlan) : Prop :=
  ∀ β : Fin pl.length, ∀ f : Bool, (f = true → efto_S pl β = false) →
    efto_legal (efto_occ pl β f) (efto_N pl β) (efto_D pl β)

/-- Cancellation in the frame `y + sign e * ·`: for any `y`, orientation `e`, and `a b : ZMod 5`, `y + sign e * a = y + sign e * b` if and only if `a = b`. This is the shared `sign_add_mul_cancel` fact. -/
private theorem efto_cancel (y : ZMod 5) (e : Bool) (a b : ZMod 5) :
    y + sign e * a = y + sign e * b ↔ a = b :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCancel.sign_add_mul_cancel y e a b

/-- The view of a robot at node `p` with orientation `o` under no multiplicity detection, for the configuration `c : Fin k → ZMod 5`, is the occupancy indicator: at offset `z` it is `1` exactly when some robot `j` satisfies `c j = p + sign o * z`, and `0` otherwise. -/
private theorem efto_view {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) (o : Bool) :
    view .none c p o = fun z => if (∃ j, c j = p + sign o * z) then 1 else 0 :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoView.view_none_eq_ite c p o

/-- Given the program's answers on the four distinguished views (`h0` stay on the empty-left view, `h1` backward on the empty-`-2` view, `hP1` forward on the pair view `{0, 1, 3}`, `hP2` backward on the pair view `{0, 2, 4}`, and `hV` moving on the isolated view `{0, 2, 3}`), any canonical shape `kind` and any move `(x, δ)` allowed by `efto_CL kind x δ = true` can be realised: there is an orientation `o` such that the program, seeing the shape `efto_S0 kind` relative to `x` under orientation `o`, steps from `x` to `x + δ`. -/
private theorem efto_canon (alg : RingProgram)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (kind : Bool) (x δ : ZMod 5) (hL : efto_CL kind x δ = true) :
    ∃ o : Bool, x + sign o * (alg.move 5
      (fun z => if efto_S0 kind (x + sign o * z) = true then 1 else 0)).delta = x + δ := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCanonCommon.canon alg h0 h1 hP1 hP2 hV kind x δ hL

/-- A legal move is realisable by the program. Given the program's answers `h0`, `h1`, `hP1`, `hP2` and `hV` as in `efto_canon`, a configuration `c` in the frame `y + sign e * ·` whose occupancy is `occ` (via `hocc`), and robot `jr` at relative position `x` (`hx : c jr = y + sign e * x`) with `efto_legal occ x δ`, there is an orientation `o` for `jr` such that its destination under no multiplicity detection is `y + sign e * (x + δ)`. -/
private theorem efto_move (alg : RingProgram)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (c : Fin alg.robots → ZMod 5) (y : ZMod 5) (e : Bool) (occ : ZMod 5 → Bool)
    (hocc : ∀ u, (∃ j, c j = y + sign e * u) ↔ occ u = true) (jr : Fin alg.robots)
    (x δ : ZMod 5) (hx : c jr = y + sign e * x) (hL : efto_legal occ x δ) :
    ∃ o, dest .none alg c o jr = y + sign e * (x + δ) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCanonCommon.move alg h0 h1 hP1 hP2 hV c y e occ hocc jr x δ hx hL

/-- A legal move forces at least two distinct occupied nodes: if `efto_legal occ x δ`, then there are `u ≠ v` with `occ u = true` and `occ v = true`. In particular a configuration admitting a legal move is not gathered. -/
private theorem efto_two (occ : ZMod 5 → Bool) (x δ : ZMod 5) (hL : efto_legal occ x δ) :
    ∃ u v, u ≠ v ∧ occ u = true ∧ occ v = true := by
  obtain ⟨kind, h, hS, -⟩ := hL
  have hb : ∀ kind : Bool, ∃ a b : ZMod 5, a ≠ b ∧ efto_S0 kind a = true ∧
      efto_S0 kind b = true := by decide
  obtain ⟨a, b, hab, ha, hb'⟩ := hb kind
  refine ⟨h + a, h + b, fun he => hab (add_left_cancel he), ?_, ?_⟩
  · rw [hS, add_sub_cancel_left]; exact ha
  · rw [hS, add_sub_cancel_left]; exact hb'

/-- The occupied nodes at the turn of slot `i`, from the blocks. -/
private theorem efto_occ_iff {k : ℕ} (pl : EftoPlan) (bl : Fin k → ℕ) (hmono : Monotone bl)
    (hlt : ∀ j, bl j < pl.length) (hsurj : ∀ β, β < pl.length → ∃ j, bl j = β)
    (i : Fin k) (u : ZMod 5) :
    (∃ j : Fin k, efto_N pl (bl j) + (if j.val < i.val then efto_D pl (bl j) else 0) = u) ↔
      efto_occ pl (bl i) (decide (∃ j : Fin k, j.val < i.val ∧ bl j = bl i)) u = true := by
  simp only [efto_occ, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    rcases lt_trichotomy (bl j) (bl i) with h | h | h
    · have hji : j.val < i.val := by
        by_contra hc
        have := hmono (Fin.le_iff_val_le_val.mpr (not_lt.mp hc) : i ≤ j)
        omega
      rw [ite_eq_left hji] at hj
      exact Or.inl (Or.inl (Or.inl ⟨bl j, h, hj⟩))
    · by_cases hji : j.val < i.val
      · rw [ite_eq_left hji] at hj
        exact Or.inl (Or.inl (Or.inr ⟨⟨j, hji, h⟩, by rw [← h]; exact hj⟩))
      · rw [ite_eq_right hji, add_zero] at hj
        exact Or.inl (Or.inr (by rw [← h]; exact hj))
    · have hji : ¬ j.val < i.val := fun hc => by
        have := hmono (Fin.le_iff_val_le_val.mpr hc.le : j ≤ i)
        omega
      rw [ite_eq_right hji, add_zero] at hj
      exact Or.inr ⟨bl j, hlt j, h, hj⟩
  · rintro (((⟨g, hg, hu⟩ | ⟨⟨j, hji, hj⟩, hu⟩) | hu) | ⟨g, hgl, hg, hu⟩)
    · obtain ⟨j, rfl⟩ := hsurj g (by have := hlt i; omega)
      have hji : j.val < i.val := by
        by_contra hc
        have := hmono (Fin.le_iff_val_le_val.mpr (not_lt.mp hc) : i ≤ j)
        omega
      exact ⟨j, by rw [ite_eq_left hji]; exact hu⟩
    · exact ⟨j, by rw [ite_eq_left hji, hj]; exact hu⟩
    · exact ⟨i, by rw [ite_eq_right (lt_irrefl _), add_zero]; exact hu⟩
    · obtain ⟨j, rfl⟩ := hsurj g hgl
      have hji : ¬ j.val < i.val := fun hc => by
        have := hmono (Fin.le_iff_val_le_val.mpr hc.le : j ≤ i)
        omega
      exact ⟨j, by rw [ite_eq_right hji, add_zero]; exact hu⟩

/-- The positions of the slots at the turn `i` of round `r`. -/
def efto_cfg {k : ℕ} (Y : ℕ → ZMod 5) (E : ℕ → Bool) (PL : ℕ → EftoPlan)
    (BL : ℕ → Fin k → ℕ) (r i : ℕ) (j : Fin k) : ZMod 5 :=
  Y r + sign (E r) * (efto_N (PL r) (BL r j) + if j.val < i then efto_D (PL r) (BL r j) else 0)

/-- One step advances the configuration by one activation. Given the round-chain condition `hchain` (the end of round `r` is the start of round `r + 1`), at time `t + 1` robot `j` is at the displaced position `Y (t / k) + sign (E (t / k)) * (efto_N (PL (t / k)) (BL (t / k) j) + efto_D (PL (t / k)) (BL (t / k) j))` when `j.val = t % k` (the robot activated at time `t`), and otherwise its position is unchanged from time `t`, given by `efto_cfg Y E PL BL (t / k) (t % k) j`. Here `hk : 0 < k` makes the division and remainder by `k` meaningful. -/
private theorem efto_cfg_next {k : ℕ} (hk : 0 < k) (Y : ℕ → ZMod 5) (E : ℕ → Bool)
    (PL : ℕ → EftoPlan) (BL : ℕ → Fin k → ℕ)
    (hchain : ∀ r j, Y r + sign (E r) * (efto_N (PL r) (BL r j) + efto_D (PL r) (BL r j)) =
      Y (r + 1) + sign (E (r + 1)) * efto_N (PL (r + 1)) (BL (r + 1) j))
    (t : ℕ) (j : Fin k) :
    efto_cfg Y E PL BL ((t + 1) / k) ((t + 1) % k) j =
      if j.val = t % k then
        Y (t / k) + sign (E (t / k)) * (efto_N (PL (t / k)) (BL (t / k) j) +
          efto_D (PL (t / k)) (BL (t / k) j))
      else efto_cfg Y E PL BL (t / k) (t % k) j := by
  have hmk := Nat.mod_lt t hk
  have ht : t + 1 = (t % k + 1) + k * (t / k) := by
    have := Nat.mod_add_div t k
    omega
  by_cases hlast : t % k + 1 < k
  · have hd : (t + 1) / k = t / k := by
      rw [ht, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hlast, zero_add]
    have hmo : (t + 1) % k = t % k + 1 := by
      rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlast]
    rw [hd, hmo]
    unfold efto_cfg
    by_cases hjt : j.val = t % k
    · rw [ite_eq_left hjt, ite_eq_left (by omega : j.val < t % k + 1)]
    · rw [ite_eq_right hjt]
      by_cases hl : j.val < t % k
      · rw [ite_eq_left hl, ite_eq_left (by omega : j.val < t % k + 1)]
      · rw [ite_eq_right hl, ite_eq_right (by omega : ¬ j.val < t % k + 1)]
  · have heq : t % k + 1 = k := by omega
    have hd : (t + 1) / k = t / k + 1 := by
      rw [ht, heq, Nat.add_mul_div_left _ _ hk, Nat.div_self hk, add_comm]
    have hmo : (t + 1) % k = 0 := by
      rw [ht, heq, Nat.add_mul_mod_self_left, Nat.mod_self]
    rw [hd, hmo]
    unfold efto_cfg
    rw [ite_eq_right (Nat.not_lt_zero _), add_zero, ← hchain]
    by_cases hjt : j.val = t % k
    · rw [ite_eq_left hjt]
    · have := j.isLt
      rw [ite_eq_right hjt, ite_eq_left (by omega : j.val < t % k)]

/-- **A plan gives an execution**: round `r` follows the block plan `PL r` in the frame
`Y r + sign (E r) * ·`, the robots being activated in the fixed order `π`. -/
private theorem efto_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (Y : ℕ → ZMod 5) (E : ℕ → Bool) (PL : ℕ → EftoPlan) (BL : ℕ → Fin alg.robots → ℕ)
    (hstart : ∀ j, s alg.robots (π j) = Y 0 + sign (E 0) * efto_N (PL 0) (BL 0 j))
    (hchain : ∀ r j, Y r + sign (E r) * (efto_N (PL r) (BL r j) + efto_D (PL r) (BL r j)) =
      Y (r + 1) + sign (E (r + 1)) * efto_N (PL (r + 1)) (BL (r + 1) j))
    (hmono : ∀ r, Monotone (BL r)) (hlt : ∀ r j, BL r j < (PL r).length)
    (hsurj : ∀ r β, β < (PL r).length → ∃ j, BL r j = β)
    (hsingle : ∀ r i j, BL r i = BL r j → efto_S (PL r) (BL r i) = true → i = j)
    (hok : ∀ r, efto_planOK (PL r)) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  classical
  have hocc : ∀ r (i : Fin alg.robots) u,
      (∃ a, efto_cfg Y E PL BL r i (π.symm a) = Y r + sign (E r) * u) ↔
        efto_occ (PL r) (BL r i)
          (decide (∃ j : Fin alg.robots, j.val < i.val ∧ BL r j = BL r i)) u = true := by
    intro r i u
    rw [← efto_occ_iff (PL r) (BL r) (hmono r) (hlt r) (hsurj r) i u]
    constructor
    · rintro ⟨a, ha⟩
      unfold efto_cfg at ha
      exact ⟨π.symm a, (efto_cancel _ _ _ _).mp ha⟩
    · rintro ⟨j, hj⟩
      refine ⟨π j, ?_⟩
      unfold efto_cfg
      rw [Equiv.symm_apply_apply, hj]
  have hleg : ∀ r (i : Fin alg.robots), efto_legal (efto_occ (PL r) (BL r i)
      (decide (∃ j : Fin alg.robots, j.val < i.val ∧ BL r j = BL r i)))
      (efto_N (PL r) (BL r i)) (efto_D (PL r) (BL r i)) := by
    intro r i
    refine hok r ⟨BL r i, hlt r i⟩ _ ?_
    intro hf
    show efto_S (PL r) (BL r i) = false
    rw [decide_eq_true_eq] at hf
    obtain ⟨j, hji, hjb⟩ := hf
    cases hS : efto_S (PL r) (BL r i)
    · rfl
    · exfalso
      have := hsingle r j i hjb (by rw [hjb]; exact hS)
      rw [this] at hji
      exact lt_irrefl _ hji
  have hstep : ∀ r (i : Fin alg.robots), ∃ o, dest axes.multiplicity alg
      (fun a => efto_cfg Y E PL BL r i (π.symm a)) o (π i) =
      Y r + sign (E r) * (efto_N (PL r) (BL r i) + efto_D (PL r) (BL r i)) := by
    intro r i
    rw [hm]
    refine efto_move alg h0 h1 hP1 hP2 hV _ (Y r) (E r) _ (hocc r i) (π i) _ _ ?_ (hleg r i)
    simp [efto_cfg]
  choose O hO using hstep
  refine ⟨⟨fun t a => efto_cfg Y E PL BL (t / alg.robots) (t % alg.robots) (π.symm a),
    fun t => {π ⟨t % alg.robots, Nat.mod_lt t hk⟩},
    fun t _ => O (t / alg.robots) ⟨t % alg.robots, Nat.mod_lt t hk⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · funext a
    simp only [Nat.zero_div, Nat.zero_mod]
    unfold efto_cfg
    rw [ite_eq_right (Nat.not_lt_zero _), add_zero, ← hstart, Equiv.apply_symm_apply]
  · intro t a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    refine Eq.trans ?_ (hO (t / alg.robots) ⟨t % alg.robots, Nat.mod_lt t hk⟩).symm
    show efto_cfg Y E PL BL ((t + 1) / alg.robots) ((t + 1) % alg.robots)
      (π.symm (π ⟨t % alg.robots, Nat.mod_lt t hk⟩)) = _
    rw [Equiv.symm_apply_apply, efto_cfg_next hk Y E PL BL hchain t, ite_eq_left rfl]
  · intro t a ha
    rw [Set.mem_singleton_iff] at ha
    show efto_cfg Y E PL BL ((t + 1) / alg.robots) ((t + 1) % alg.robots) (π.symm a) =
      efto_cfg Y E PL BL (t / alg.robots) (t % alg.robots) (π.symm a)
    rw [efto_cfg_next hk Y E PL BL hchain t, ite_eq_right]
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
      efto_two _ _ _ (hleg (t / alg.robots) ⟨t % alg.robots, Nat.mod_lt t hk⟩)
    obtain ⟨a, ha⟩ := (hocc _ _ u).mpr hu
    obtain ⟨b, hb⟩ := (hocc _ _ v).mpr hv
    apply huv
    rw [← efto_cancel (Y (t / alg.robots)) (E (t / alg.robots)), ← ha, ← hb]
    exact hg a b

/-- **Assembly**: a first round `pl0` in the frame `y + sign e0 * ·`, then the rotation `pl1`
forever, in the frame moved by `c1` (and reflected when `f1 = false`). -/
private theorem efto_assemble (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hk : 0 < alg.robots) (y : ZMod 5) (e0 f1 : Bool) (c1 : ZMod 5) (pl0 pl1 : EftoPlan)
    (m : List ℕ) (rank : Fin alg.robots → ℕ)
    (hrlt : ∀ j, rank j < pl0.length)
    (hrsurj : ∀ β, β < pl0.length → ∃ j, rank j = β)
    (hrsingle : ∀ i j, rank i = rank j → efto_S pl0 (rank i) = true → i = j)
    (hrstart : ∀ j, s alg.robots j = y + sign e0 * efto_N pl0 (rank j))
    (hok0 : efto_planOK pl0) (hok1 : efto_planOK pl1)
    (hrot : ∀ β : Fin pl1.length, efto_D pl1 β = 1)
    (hmlt : ∀ β : Fin pl0.length, m.getD β 0 < pl1.length)
    (hmmono : ∀ β γ : Fin pl0.length, β ≤ γ → m.getD β 0 ≤ m.getD γ 0)
    (hmsurj : ∀ γ : Fin pl1.length, ∃ β : Fin pl0.length, m.getD β 0 = γ)
    (hmsingle : ∀ β γ : Fin pl0.length, m.getD β 0 = m.getD γ 0 →
      efto_S pl1 (m.getD β 0) = true → β = γ ∧ efto_S pl0 β = true)
    (hmchain : ∀ β : Fin pl0.length,
      efto_N pl0 β + efto_D pl0 β = c1 + sign f1 * efto_N pl1 (m.getD β 0)) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  obtain ⟨π, hπ⟩ := exists_perm_monotone_rank hk rank
  have hE1 : (sign (if f1 then e0 else !e0) : ZMod 5) = sign e0 * sign f1 := by
    cases e0 <;> cases f1 <;> decide
  refine efto_exec axes hm hs ho alg hn s h0 h1 hP1 hP2 hV hk π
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


/-! The three first rounds and the rotation. -/

/-- The rotation: every block steps `+1` (in the frame), the shape recurs translated. -/
def efto_R : EftoPlan := [(4, 1, true), (1, 1, false), (2, 1, true), (4, 1, false)]
/-- First round when nodes `1` and `4` hold one robot each and node `2` at least two. -/
def efto_P1 : EftoPlan :=
  [(1, 0, true), (3, 1, false), (4, -1, true), (2, -1, true), (2, -1, false)]
/-- First round when node `1` holds one robot and node `4` at least two. -/
def efto_P2 : EftoPlan :=
  [(1, 0, true), (4, 0, false), (3, 1, false), (4, -1, true), (2, -1, false)]
/-- First round when nodes `1` and `4` hold at least two robots each. -/
def efto_P3 : EftoPlan :=
  [(1, 0, true), (4, 0, false), (3, 1, false), (4, -1, true), (1, 0, false), (2, -1, false)]

/-- The rotation plan `efto_R` is a valid plan: `efto_planOK efto_R`, verified by `decide`. -/
private theorem efto_okR : efto_planOK efto_R := by decide
private theorem efto_okP1 : efto_planOK efto_P1 := by decide
private theorem efto_okP2 : efto_planOK efto_P2 := by decide
private theorem efto_okP3 : efto_planOK efto_P3 := by decide

private theorem efto_val2 : ∀ x : ZMod 5, x ≠ 0 → ¬ x = 1 → ¬ x = 3 → ¬ x = 4 → x = 2 := by decide

private theorem efto_ne_of {k : ℕ} {u : Fin k → ZMod 5} {i j : Fin k} {a b : ZMod 5}
    (hi : u i = a) (hj : u j = b) (hab : a ≠ b) : i ≠ j := fun h => hab (by rw [← hi, ← hj, h])

/-- Case 1: nodes `1` and `4` of the frame `y + sign e0 * ·` hold one robot each, node `2` at
least two. -/
private theorem efto_case1 (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hk : 0 < alg.robots) (y : ZMod 5) (e0 : Bool) (u : Fin alg.robots → ZMod 5)
    (hu : ∀ j, s alg.robots j = y + sign e0 * u j) (hu0 : ∀ j, u j ≠ 0)
    (hcv : ∀ x, x ≠ 0 → ∃ j, u j = x) (j2 j2' : Fin alg.robots) (h22 : j2 ≠ j2')
    (hj2 : u j2 = 2) (hj2' : u j2' = 2) (hu1 : ∀ i j, u i = 1 → u j = 1 → i = j)
    (hu4 : ∀ i j, u i = 4 → u j = 4 → i = j) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  classical
  let rank : Fin alg.robots → ℕ := fun j =>
    if u j = 1 then 0 else if u j = 3 then 1 else if u j = 4 then 2 else if j = j2 then 3 else 4
  have hlt : ∀ j, rank j < efto_P1.length := by
    intro j; show rank j < 5; simp only [rank]; split_ifs <;> omega
  have hN : ∀ j, efto_N efto_P1 (rank j) = u j := by
    intro j
    simp only [rank]
    split_ifs with ha hb hc hd
    · rw [ha]; rfl
    · rw [hb]; rfl
    · rw [hc]; rfl
    · rw [hd, hj2]; rfl
    · rw [efto_val2 (u j) (hu0 j) ha hb hc]; rfl
  refine efto_assemble axes hm hs ho alg hn s h0 h1 hP1 hP2 hV hk y e0 false 0 efto_P1 efto_R
    [0, 1, 2, 3, 3] rank hlt ?_ ?_ ?_ efto_okP1 efto_okR (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  · intro β hβ
    change β < 5 at hβ
    interval_cases β
    · obtain ⟨j, hj⟩ := hcv 1 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_left hj]⟩
    · obtain ⟨j, hj⟩ := hcv 3 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_right (by rw [hj]; decide), ite_eq_left hj]⟩
    · obtain ⟨j, hj⟩ := hcv 4 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_right (by rw [hj]; decide),
        ite_eq_right (by rw [hj]; decide), ite_eq_left hj]⟩
    · exact ⟨j2, by simp only [rank]; rw [ite_eq_right (by rw [hj2]; decide),
        ite_eq_right (by rw [hj2]; decide), ite_eq_right (by rw [hj2]; decide)]; rfl⟩
    · exact ⟨j2', by simp only [rank]; rw [ite_eq_right (by rw [hj2']; decide),
        ite_eq_right (by rw [hj2']; decide), ite_eq_right (by rw [hj2']; decide),
        ite_eq_right (Ne.symm h22)]⟩
  · intro i j hij hS
    have hpl : ∀ β, β < efto_P1.length → efto_S efto_P1 β = true → β = 0 ∨ β = 2 ∨ β = 3 := by
      decide
    have r0 : ∀ j, rank j = 0 → u j = 1 := by
      intro j h; simp only [rank] at h; split_ifs at h <;> first | omega | assumption
    have r2 : ∀ j, rank j = 2 → u j = 4 := by
      intro j h; simp only [rank] at h; split_ifs at h <;> first | omega | assumption
    have r3 : ∀ j, rank j = 3 → j = j2 := by
      intro j h; simp only [rank] at h; split_ifs at h <;> first | omega | assumption
    rcases hpl _ (hlt i) hS with h | h | h
    · exact hu1 i j (r0 i h) (r0 j (by rw [← hij]; exact h))
    · exact hu4 i j (r2 i h) (r2 j (by rw [← hij]; exact h))
    · rw [r3 i h, r3 j (by rw [← hij]; exact h)]
  · intro j
    rw [hu j, hN j]

/-- Case 2: node `1` of the frame holds one robot, node `4` at least two. -/
private theorem efto_case2 (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hk : 0 < alg.robots) (y : ZMod 5) (e0 : Bool) (u : Fin alg.robots → ZMod 5)
    (hu : ∀ j, s alg.robots j = y + sign e0 * u j) (hu0 : ∀ j, u j ≠ 0)
    (hcv : ∀ x, x ≠ 0 → ∃ j, u j = x) (j4 j4' : Fin alg.robots) (h44 : j4 ≠ j4')
    (hj4 : u j4 = 4) (hj4' : u j4' = 4) (hu1 : ∀ i j, u i = 1 → u j = 1 → i = j) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  classical
  let rank : Fin alg.robots → ℕ := fun j =>
    if u j = 1 then 0 else if j = j4 then 3 else if u j = 4 then 1 else if u j = 3 then 2 else 4
  have hlt : ∀ j, rank j < efto_P2.length := by
    intro j; show rank j < 5; simp only [rank]; split_ifs <;> omega
  have hN : ∀ j, efto_N efto_P2 (rank j) = u j := by
    intro j
    simp only [rank]
    split_ifs with ha hb hc hd
    · rw [ha]; rfl
    · rw [hb, hj4]; rfl
    · rw [hc]; rfl
    · rw [hd]; rfl
    · rw [efto_val2 (u j) (hu0 j) ha hd hc]; rfl
  refine efto_assemble axes hm hs ho alg hn s h0 h1 hP1 hP2 hV hk y e0 false 0 efto_P2 efto_R
    [0, 1, 1, 2, 3] rank hlt ?_ ?_ ?_ efto_okP2 efto_okR (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  · intro β hβ
    change β < 5 at hβ
    interval_cases β
    · obtain ⟨j, hj⟩ := hcv 1 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_left hj]⟩
    · exact ⟨j4', by simp only [rank]; rw [ite_eq_right (by rw [hj4']; decide),
        ite_eq_right (Ne.symm h44), ite_eq_left hj4']⟩
    · obtain ⟨j, hj⟩ := hcv 3 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_right (by rw [hj]; decide),
        ite_eq_right (efto_ne_of hj hj4 (by decide)), ite_eq_right (by rw [hj]; decide),
        ite_eq_left hj]⟩
    · exact ⟨j4, by simp only [rank]; rw [ite_eq_right (by rw [hj4]; decide)]; rfl⟩
    · obtain ⟨j, hj⟩ := hcv 2 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_right (by rw [hj]; decide),
        ite_eq_right (efto_ne_of hj hj4 (by decide)), ite_eq_right (by rw [hj]; decide),
        ite_eq_right (by rw [hj]; decide)]⟩
  · intro i j hij hS
    have hpl : ∀ β, β < efto_P2.length → efto_S efto_P2 β = true → β = 0 ∨ β = 3 := by
      decide
    have r0 : ∀ j, rank j = 0 → u j = 1 := by
      intro j h; simp only [rank] at h; split_ifs at h <;> first | omega | assumption
    have r3 : ∀ j, rank j = 3 → j = j4 := by
      intro j h; simp only [rank] at h; split_ifs at h <;> first | omega | assumption
    rcases hpl _ (hlt i) hS with h | h
    · exact hu1 i j (r0 i h) (r0 j (by rw [← hij]; exact h))
    · rw [r3 i h, r3 j (by rw [← hij]; exact h)]
  · intro j
    rw [hu j, hN j]

/-- Case 3: nodes `1` and `4` of the frame hold at least two robots each. -/
private theorem efto_case3 (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hk : 0 < alg.robots) (y : ZMod 5) (e0 : Bool) (u : Fin alg.robots → ZMod 5)
    (hu : ∀ j, s alg.robots j = y + sign e0 * u j) (hu0 : ∀ j, u j ≠ 0)
    (hcv : ∀ x, x ≠ 0 → ∃ j, u j = x) (j1 j1' : Fin alg.robots) (h11 : j1 ≠ j1')
    (hj1 : u j1 = 1) (hj1' : u j1' = 1) (j4 j4' : Fin alg.robots) (h44 : j4 ≠ j4')
    (hj4 : u j4 = 4) (hj4' : u j4' = 4) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  classical
  let rank : Fin alg.robots → ℕ := fun j =>
    if j = j1 then 0 else if j = j4 then 3 else if u j = 4 then 1 else if u j = 3 then 2 else
      if u j = 1 then 4 else 5
  have hlt : ∀ j, rank j < efto_P3.length := by
    intro j; show rank j < 6; simp only [rank]; split_ifs <;> omega
  have hN : ∀ j, efto_N efto_P3 (rank j) = u j := by
    intro j
    simp only [rank]
    split_ifs with ha hb hc hd he
    · rw [ha, hj1]; rfl
    · rw [hb, hj4]; rfl
    · rw [hc]; rfl
    · rw [hd]; rfl
    · rw [he]; rfl
    · rw [efto_val2 (u j) (hu0 j) he hd hc]; rfl
  have n41 : j4 ≠ j1 := efto_ne_of hj4 hj1 (by decide)
  refine efto_assemble axes hm hs ho alg hn s h0 h1 hP1 hP2 hV hk y e0 false 0 efto_P3 efto_R
    [0, 1, 1, 2, 3, 3] rank hlt ?_ ?_ ?_ efto_okP3 efto_okR (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  · intro β hβ
    change β < 6 at hβ
    interval_cases β
    · exact ⟨j1, by simp only [rank]; rfl⟩
    · exact ⟨j4', by simp only [rank]; rw [ite_eq_right (efto_ne_of hj4' hj1 (by decide)),
        ite_eq_right (Ne.symm h44), ite_eq_left hj4']⟩
    · obtain ⟨j, hj⟩ := hcv 3 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_right (efto_ne_of hj hj1 (by decide)),
        ite_eq_right (efto_ne_of hj hj4 (by decide)), ite_eq_right (by rw [hj]; decide),
        ite_eq_left hj]⟩
    · exact ⟨j4, by simp only [rank]; rw [ite_eq_right n41]; rfl⟩
    · exact ⟨j1', by simp only [rank]; rw [ite_eq_right (Ne.symm h11),
        ite_eq_right (efto_ne_of hj1' hj4 (by decide)), ite_eq_right (by rw [hj1']; decide),
        ite_eq_right (by rw [hj1']; decide), ite_eq_left hj1']⟩
    · obtain ⟨j, hj⟩ := hcv 2 (by decide)
      exact ⟨j, by simp only [rank]; rw [ite_eq_right (efto_ne_of hj hj1 (by decide)),
        ite_eq_right (efto_ne_of hj hj4 (by decide)), ite_eq_right (by rw [hj]; decide),
        ite_eq_right (by rw [hj]; decide), ite_eq_right (by rw [hj]; decide)]⟩
  · intro i j hij hS
    have hpl : ∀ β, β < efto_P3.length → efto_S efto_P3 β = true → β = 0 ∨ β = 3 := by
      decide
    have r0 : ∀ j, rank j = 0 → j = j1 := by
      intro j h; simp only [rank] at h; split_ifs at h <;> first | omega | assumption
    have r3 : ∀ j, rank j = 3 → j = j4 := by
      intro j h; simp only [rank] at h; split_ifs at h <;> first | omega | assumption
    rcases hpl _ (hlt i) hS with h | h
    · rw [r0 i h, r0 j (by rw [← hij]; exact h)]
    · rw [r3 i h, r3 j (by rw [← hij]; exact h)]
  · intro j
    rw [hu j, hN j]

/-- Node `4` of the frame holds at least two robots: case 3 or case 2. -/
private theorem efto_caseA (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hk : 0 < alg.robots) (y : ZMod 5) (e0 : Bool) (u : Fin alg.robots → ZMod 5)
    (hu : ∀ j, s alg.robots j = y + sign e0 * u j) (hu0 : ∀ j, u j ≠ 0)
    (hcv : ∀ x, x ≠ 0 → ∃ j, u j = x) (j4 j4' : Fin alg.robots) (h44 : j4 ≠ j4')
    (hj4 : u j4 = 4) (hj4' : u j4' = 4) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  by_cases hT : ∃ i i', i ≠ i' ∧ u i = 1 ∧ u i' = 1
  · obtain ⟨i, i', hii, hi, hi'⟩ := hT
    exact efto_case3 axes hm hs ho alg hn s h0 h1 hP1 hP2 hV hk y e0 u hu hu0 hcv i i' hii hi hi'
      j4 j4' h44 hj4 hj4'
  · exact efto_case2 axes hm hs ho alg hn s h0 h1 hP1 hP2 hV hk y e0 u hu hu0 hcv j4 j4' h44 hj4
      hj4' (fun i j hi hj => by_contra fun hne => hT ⟨i, j, hne, hi, hj⟩)

/-- Endpoints stay, inner robots step out, pair robots can only step onto the partner (`P1 = fwd`, `P2 = bwd`), and the isolated view `{0,2,3}` moves. -/
theorem fiveFour_esmoFwdT_isoMoveToward (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) = .fwd)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hP1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) :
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
      calc x = sign e * sign e * x := by
            rw [MobilityMatters.Assemble.ObliviousGraphGathering.sign_mul_self, one_mul]
        _ = sign e * (sign e * x) := mul_assoc _ _ _
        _ = 0 := by rw [h', mul_zero])
    refine ⟨j, ?_⟩
    simp only [u]
    rw [hj, add_sub_cancel_left, ← mul_assoc,
      MobilityMatters.Assemble.ObliviousGraphGathering.sign_mul_self, one_mul]
  have hmir : ∀ j, u false j = - u true j := by
    intro j
    simp only [u, sign, Bool.false_eq_true, ite_false, ite_true]
    ring
  have hmir' : ∀ j, u true j = - u false j := fun j => by rw [hmir, neg_neg]
  by_cases hB : ∃ j1 j2, j1 ≠ j2 ∧ u true j1 = 4 ∧ u true j2 = 4
  · obtain ⟨j1, j2, h12, hj1, hj2⟩ := hB
    exact efto_caseA axes hm hs ho alg hn s h0 h1 hP1 hP2 hV hk0 y true (u true) (hu true)
      (hu0 true) (hcv true) j1 j2 h12 hj1 hj2
  by_cases hB' : ∃ j1 j2, j1 ≠ j2 ∧ u false j1 = 4 ∧ u false j2 = 4
  · obtain ⟨j1, j2, h12, hj1, hj2⟩ := hB'
    exact efto_caseA axes hm hs ho alg hn s h0 h1 hP1 hP2 hV hk0 y false (u false) (hu false)
      (hu0 false) (hcv false) j1 j2 h12 hj1 hj2
  have hU4 : ∀ i j, u true i = 4 → u true j = 4 → i = j :=
    fun i j hi hj => by_contra fun hne => hB ⟨i, j, hne, hi, hj⟩
  have hU4' : ∀ i j, u false i = 4 → u false j = 4 → i = j :=
    fun i j hi hj => by_contra fun hne => hB' ⟨i, j, hne, hi, hj⟩
  have hU1 : ∀ i j, u true i = 1 → u true j = 1 → i = j :=
    fun i j hi hj => hU4' i j (by rw [hmir, hi]; decide) (by rw [hmir, hj]; decide)
  have hU1' : ∀ i j, u false i = 1 → u false j = 1 → i = j :=
    fun i j hi hj => hU4 i j (by rw [hmir', hi]; decide) (by rw [hmir', hj]; decide)
  by_cases hC : ∃ j1 j2, j1 ≠ j2 ∧ u true j1 = 2 ∧ u true j2 = 2
  · obtain ⟨j1, j2, h12, hj1, hj2⟩ := hC
    exact efto_case1 axes hm hs ho alg hn s h0 h1 hP1 hP2 hV hk0 y true (u true) (hu true)
      (hu0 true) (hcv true) j1 j2 h12 hj1 hj2 hU1 hU4
  by_cases hC' : ∃ j1 j2, j1 ≠ j2 ∧ u false j1 = 2 ∧ u false j2 = 2
  · obtain ⟨j1, j2, h12, hj1, hj2⟩ := hC'
    exact efto_case1 axes hm hs ho alg hn s h0 h1 hP1 hP2 hV hk0 y false (u false) (hu false)
      (hu0 false) (hcv false) j1 j2 h12 hj1 hj2 hU1' hU4'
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
    · exact hne (hU1 i j h (by rw [← hij]; exact h))
    · exact hC ⟨i, j, hne, h, by rw [← hij]; exact h⟩
    · exact hC' ⟨i, j, hne, by rw [hmir, h]; decide, by rw [hmir, ← hij, h]; decide⟩
    · exact hne (hU4 i j h (by rw [← hij]; exact h))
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
