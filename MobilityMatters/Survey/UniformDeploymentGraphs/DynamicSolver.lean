module

public import MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSelection
public import MobilityMatters.Survey.UniformDeploymentGraphs.Solver

@[expose] public section

/-!
# Almost uniform deployment on 1-interval connected rings

An algorithm (`dyn`) that solves **almost uniform deployment** on every synchronous
1-interval connected ring, with `O(k log n)` bits of memory and `O(n log k)` rounds: the
bounds of Theorem 4 of [Shibata2022Almost]. The structure is the paper's (a selection phase
of `3n` rounds forward, then a deployment phase by splitting into a forward and a backward
group, `⌈log₂ k⌉` times); the splitting is done differently, so that its correctness proof
does not need the equality `p₂ + q₂ + 1 = n` of the paper's Lemma 2, which fails for some
executions (`DynamicSelection.split_example`).

## The program

1. **Selection** (rounds `0 … 3n - 1`): try to move clockwise; count the successful moves `m`
   and record the offsets `d < n` (from the home) of the token nodes met (`Solver.Srel`).
   By `DynamicSelection.coalesce_after_three_n`, after `3n` rounds either every agent has made
   at least `n` moves (and knows the whole token set `H`, relative to its home), or all
   agents are on one node.
2. **Decision** (round `3n`, no move). If the agent sees `k` agents on its node `v` (all
   agents are there), its base is `v + 1` and its rank is `k` minus the number of tokens it
   met on the arc from its home to `v` (it walked that arc); otherwise (then every agent knows
   `H`) the base is `Places.chooseBase H` and the rank is the home's rank. Its destination is
   `base + ⌊rank · n / k⌋` = `Places.place H base home`, and its **candidate set** is the
   evenly spread set `U = {base + ⌊j n / k⌋ : j < k}`. Every agent computes the same `U`
   (`Places.place_shift` when the start is periodic), destinations are distinct and lie in `U`.
3. **Gathering** (rounds `3n + 1 … 6n`): move clockwise; halt on reaching the destination.
   After `3n` rounds the agents that have not reached their destination are on one node
   (`coalesce_after_three_n` again: each made fewer than `n` moves).
4. **Splitting** (`⌈log₂ k⌉` subphases of `n` rounds). The unsettled agents are on one node
   `x` and share a candidate set `C` containing their destinations. Sort `C` by clockwise
   distance from `x`; the agents whose destination is in the first half (`Places.rank`) walk
   clockwise, the others counter-clockwise, halting on their destination; both keep their half
   as the new `C`. The forward group needs only the arc up to the last forward destination,
   the backward group only the arc back to the first backward destination; these arcs do not
   overlap, so a missing edge blocks at most one of the two groups in each round and one group
   is settled within the subphase (`split_core`). The unsettled agents are again on one node,
   with half the candidates.
5. After the last subphase at most one agent is unsettled; every agent halts.

Halted agents stay where they are, at their destination, except possibly the last one, which
almost uniform deployment allows.

## Model notes

The model (`Assemble/UniformDeployment.lean`) gives the agents `n` and `k`; the algorithm uses
`k` to detect "all agents on one node" and to size the evenly spread set (Theorem 4's agents
know only `n` and learn `k` by counting tokens or agents; that information is available here
too, but using the model's `k` is simpler). Tokens lie on the homes from the start, as they do
in the paper's algorithm after round 0. Rounds are synchronous (the variant's `timing = sync`).
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Places
open MobilityMatters.Survey.UniformDeploymentGraphs.Solver (Seen Srel insertG Srel_card
  Srel_zero Srel_succ_mem Srel_succ_not_mem image_Srel card_seen_le cnt cnt_ge_of_roundsBy
  deployed_of_exact)
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSelection

/-! ## The program -/

/-- The phase of an agent. -/
inductive Ph where
  | sel
  | dep
  | done
  deriving DecidableEq

instance : Fintype Ph := ⟨{.sel, .dep, .done}, by intro x; cases x <;> simp⟩

instance : Fintype Move := ⟨{.stay, .cw, .ccw}, by intro x; cases x <;> simp⟩

/-- The number of splitting subphases, `⌈log₂ k⌉`. -/
def nSub (k : ℕ) : ℕ := Nat.clog 2 k

/-- The first round of the splitting. -/
def T2 (n : ℕ) : ℕ := 6 * n + 1

/-- The round in which every agent halts. -/
def Tend (n k : ℕ) : ℕ := T2 n + nSub k * n

/-- The size of the clock. -/
def Tb (n k : ℕ) : ℕ := Tend n k + 2

/-- **The state of an agent.** `τ` is the clock, `m` the number of clockwise moves in the
selection phase, `π` the position and `δ` the destination (offsets from the home, mod `n`),
`S` the recorded token offsets, `C` the candidate set (offsets from the home), `dir` the
direction of the current subphase (`true`: clockwise), `pend` the move tried in the last
activation (its success is read from the `blocked` bit in the next activation). -/
structure St (n k : ℕ) where
  ph : Ph
  τ : Fin (Tb n k)
  m : Fin (Tb n k)
  pp : Fin (n + 1)
  dst : Fin (n + 1)
  S : Seen n k
  C : Seen n k
  dir : Bool
  pend : Move
  deriving DecidableEq

/-- The fields of a state, as a tuple. -/
abbrev StProd (n k : ℕ) : Type :=
  Ph × Fin (Tb n k) × Fin (Tb n k) × Fin (n + 1) × Fin (n + 1) × Seen n k × Seen n k × Bool × Move

/-- States are tuples. -/
def St.equivProd (n k : ℕ) : St n k ≃ StProd n k where
  toFun s := (s.ph, s.τ, s.m, s.pp, s.dst, s.S, s.C, s.dir, s.pend)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n k : ℕ) : Fintype (St n k) := Fintype.ofEquiv _ (St.equivProd n k).symm

/-- A clock value. -/
def clampT (n k a : ℕ) : Fin (Tb n k) := ⟨min a (Tb n k - 1), by unfold Tb; omega⟩

/-- A residue mod `n`, stored below `n + 1`. -/
def fz (n a : ℕ) : Fin (n + 1) := ⟨min (a % n) n, by omega⟩

/-- A stored residue, read in `ZMod n`. -/
def zp {n : ℕ} (x : Fin (n + 1)) : ZMod n := (x.val : ZMod n)

/-- A recorded offset, read in `ZMod n`. -/
def zv {n : ℕ} (d : Fin n) : ZMod n := (d.val : ZMod n)

/-- An element of `ZMod n`, stored. -/
def ofZ (n : ℕ) (z : ZMod n) : Fin (n + 1) := fz n z.val

/-- A set of at most `k` offsets (the empty set if the set is too large; it never is). -/
def mkSeen {n k : ℕ} (X : Finset (Fin n)) : Seen n k :=
  if h : X.card ≤ k then ⟨X, h⟩ else ⟨∅, by simp⟩

/-- The number of recorded tokens at offsets at most `p`. -/
def jCount {n : ℕ} (S : Finset (Fin n)) (p : ℕ) : ℕ := (S.filter fun d => d.val ≤ p).card

/-- **The decision**: the base (relative to the home) and the rank. With `k` agents on the
node, the base is the next node and the rank is `k` minus the number of tokens met; otherwise
the base and the rank are read from the token set. -/
noncomputable def decision (n k : ℕ) (S : Finset (Fin n)) (π : Fin (n + 1)) (cntv : ℕ) :
    ZMod n × ℕ :=
  if cntv = k then (zp π + 1, k - jCount S π.val)
  else (chooseBase (S.image zv), rank (S.image zv) (chooseBase (S.image zv)) 0)

/-- The evenly spread set from the base `b`. -/
def Uset (n k : ℕ) (b : ZMod n) : Finset (ZMod n) :=
  (Finset.range k).image fun r => b + ((offs n k r : ℕ) : ZMod n)

/-- The move in direction `b` (`true`: clockwise). -/
def mvB (b : Bool) : Move := if b then .cw else .ccw

/-- The half of the candidates `X` (sorted by clockwise distance from `x`) on the side `fwd`. -/
def part {n : ℕ} (X : Finset (ZMod n)) (x : ZMod n) (fwd : Bool) : Finset (ZMod n) :=
  X.filter fun c => decide (rank X x c < (X.card + 1) / 2) = fwd

/-- **Absorb the last move**: if the agent tried to move and was not blocked, update its
position (and its count of clockwise moves). -/
def absorb {n k : ℕ} (s : St n k) (bl : Bool) : St n k :=
  if bl then s else
  match s.pend with
  | .stay => s
  | .cw => { s with m := clampT n k (s.m.val + 1), pp := fz n (s.pp.val + 1) }
  | .ccw => { s with pp := fz n (s.pp.val + n - 1) }

/-- The side of the agent in a subphase: `true` (clockwise) when its destination is in the
first half of the candidates, sorted by clockwise distance from its node. -/
def fwdOf {n k : ℕ} (s : St n k) : Bool :=
  decide (rank (s.C.1.image zv) (zp s.pp) (zp s.dst) < ((s.C.1.image zv).card + 1) / 2)

/-- The new candidate set: the agent's half. -/
def newC {n k : ℕ} (s : St n k) : Seen n k :=
  mkSeen (s.C.1.filter fun d =>
    decide (rank (s.C.1.image zv) (zp s.pp) (zv d) < ((s.C.1.image zv).card + 1) / 2) = fwdOf s)

/-- Record the token of the current node, if its offset is below `n`. -/
def recS {n k : ℕ} (s : St n k) (v : View) : Seen n k :=
  if h : v.token = true ∧ s.m.val < n then insertG s.S ⟨s.m.val, h.2⟩ else s.S

/-- **The program**, on the absorbed state. -/
noncomputable def act (n k : ℕ) (s : St n k) (v : View) : St n k × Move :=
  match s.ph with
  | .done => (s, .stay)
  | .sel =>
    if s.τ.val < 3 * n then
      ({ s with S := recS s v, τ := clampT n k (s.τ.val + 1), pend := .cw }, .cw)
    else
      ({ s with
          ph := .dep, S := recS s v, τ := clampT n k (s.τ.val + 1),
          dst := ofZ n ((decision n k (recS s v).1 s.pp v.agents).1 +
            ((offs n k (decision n k (recS s v).1 s.pp v.agents).2 : ℕ) : ZMod n)),
          C := mkSeen (Finset.univ.filter fun d : Fin n =>
            zv d ∈ Uset n k (decision n k (recS s v).1 s.pp v.agents).1),
          pend := .stay }, .stay)
  | .dep =>
    if s.pp = s.dst then ({ s with ph := .done, pend := .stay }, .stay)
    else if Tend n k ≤ s.τ.val then ({ s with ph := .done, pend := .stay }, .stay)
    else if s.τ.val < T2 n then ({ s with τ := clampT n k (s.τ.val + 1), pend := .cw }, .cw)
    else if (s.τ.val - T2 n) % n = 0 then
      ({ s with τ := clampT n k (s.τ.val + 1), dir := fwdOf s, C := newC s, pend := mvB (fwdOf s) },
        mvB (fwdOf s))
    else ({ s with τ := clampT n k (s.τ.val + 1), pend := mvB s.dir }, mvB s.dir)

/-- One activation: absorb the last move, then act. -/
noncomputable def pstep (n k : ℕ) (s : St n k) (v : View) : St n k × Move :=
  act n k (absorb s v.blocked) v

/-- The initial state; with a single agent, the agent halts at once. -/
def initSt (n k : ℕ) : St n k :=
  { ph := (if 2 ≤ k then .sel else .done), τ := clampT n k 0, m := clampT n k 0, pp := fz n 0,
    dst := fz n 0, S := ⟨∅, by simp⟩, C := ⟨∅, by simp⟩, dir := true, pend := .stay }

/-- **The algorithm**: the program, its states numbered. -/
noncomputable def dyn : UAlgorithm where
  states n k := Fintype.card (St n k)
  init n k := Fintype.equivFin _ (initSt n k)
  halted n k s := decide (((Fintype.equivFin (St n k)).symm s).ph = .done)
  step n k s v :=
    ((Fintype.equivFin _) (pstep n k ((Fintype.equivFin (St n k)).symm s) v).1,
      (pstep n k ((Fintype.equivFin (St n k)).symm s) v).2)

/-! ## Memory -/

/-- The number of states of `St n k`, expanded as a product of the cardinalities of its fields: `3` phases, two clocks in `Fin (Tb n k)`, two offsets in `Fin (n + 1)`, two `Seen n k` sets, a boolean and three moves. The count is used, via `Tb_le`, to bound the memory of `dyn`. -/
theorem card_St (n k : ℕ) : Fintype.card (St n k) =
    3 * (Tb n k * (Tb n k * ((n + 1) * ((n + 1) * (Fintype.card (Seen n k) *
      (Fintype.card (Seen n k) * (2 * 3))))))) := by
  rw [Fintype.card_congr (St.equivProd n k)]
  simp only [StProd, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rfl

/-- For `2 ≤ n` and `k ≤ n`, the clock size `Tb n k` is at most `(n + 1) ^ 3`. The hypothesis `k ≤ n` bounds `nSub k = ⌈log₂ k⌉` by `n`, and `Tb` is `Tend n k + 2` with `Tend n k = T2 n + nSub k * n` and `T2 n = 6 * n + 1`. -/
theorem Tb_le (n k : ℕ) (hn : 2 ≤ n) (hkn : k ≤ n) : Tb n k ≤ (n + 1) ^ 3 := by
  have hc : nSub k ≤ n := by
    unfold nSub
    exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le).trans hkn
  have : Tb n k ≤ 6 * n + 3 + n * n := by
    unfold Tb Tend T2
    nlinarith
  nlinarith

/-- **The memory**: at most `13 k log₂ n + 13` bits, for `n ≥ 3` and `1 ≤ k ≤ n`. -/
theorem dyn_bits_le (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.clog 2 (dyn.states n k) ≤ 13 * (k * Nat.log2 n) + 13 := by
  set L := Nat.log 2 n with hL
  have hL1 : 1 ≤ L := Nat.log_pos one_lt_two (by omega)
  have hlt : n + 1 ≤ 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hS := card_seen_le n k
  have hT := Tb_le n k (by omega) hkn
  have hst : dyn.states n k ≤ 2 ^ (5 + (L + 1) * (2 * k + 8)) := by
    show Fintype.card (St n k) ≤ _
    rw [card_St]
    calc 3 * (Tb n k * (Tb n k * ((n + 1) * ((n + 1) * (Fintype.card (Seen n k) *
          (Fintype.card (Seen n k) * (2 * 3)))))))
        ≤ 3 * ((n + 1) ^ 3 * ((n + 1) ^ 3 * ((n + 1) * ((n + 1) * ((n + 1) ^ k *
          ((n + 1) ^ k * (2 * 3))))))) := by gcongr
      _ = 18 * (n + 1) ^ (2 * k + 8) := by ring
      _ ≤ 2 ^ 5 * (2 ^ (L + 1)) ^ (2 * k + 8) := by gcongr; norm_num
      _ = 2 ^ (5 + (L + 1) * (2 * k + 8)) := by rw [← pow_mul, ← pow_add]
  have := Nat.clog_le_of_le_pow hst
  rw [Nat.log2_eq_log_two, ← hL]
  nlinarith


/-! ## Small facts about the stored values -/

section Values

variable {n k : ℕ}

/-- The stored value of `fz n a` is `a % n`, when `n` is positive. The definition clamps `a % n` by `min · n` only to fit in `Fin (n + 1)`; with `0 < n` the residue is already below `n`, so the clamp does nothing. -/
theorem fz_val (hn : 0 < n) (a : ℕ) : (fz n a).val = a % n := by
  have := Nat.mod_lt a hn
  simp only [fz]; omega

/-- For `0 < n`, the stored value of `fz n a` is below `n`: it is `a % n` by `fz_val`, and a remainder is below the positive modulus. -/
theorem fz_lt (hn : 0 < n) (a : ℕ) : (fz n a).val < n := by
  rw [fz_val hn]; exact Nat.mod_lt a hn

/-- Reading `fz n a` back with `zp` gives the class of `a` in `ZMod n`: the stored value is `a % n` by `fz_val`, and casting a remainder back is the same class as casting `a`. -/
theorem zp_fz (hn : 0 < n) (a : ℕ) : zp (fz n a) = (a : ZMod n) := by
  rw [zp, fz_val hn, ZMod.natCast_mod]

/-- `zp` is injective on stored values below `n`: if `x` and `y` in `Fin (n + 1)` both have value below `n` and `zp x = zp y`, then `x = y`. The hypotheses are needed because a stored value equal to `n` would also read as `0` in `ZMod n`. -/
theorem zp_inj {x y : Fin (n + 1)} (hx : x.val < n) (hy : y.val < n) (h : zp x = zp y) :
    x = y := by
  unfold zp at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  exact Fin.ext h

/-- The stored value of `ofZ n z` is below `n`, for `n` nonzero: `ofZ` is `fz n z.val`, and `fz_lt` applies since `NeZero n` gives `0 < n`. -/
theorem ofZ_lt [NeZero n] (z : ZMod n) : (ofZ n z).val < n :=
  fz_lt (Nat.pos_of_ne_zero (NeZero.ne n)) _

/-- `zp` and `ofZ` are inverse on `ZMod n`: `zp (ofZ n z) = z`. This follows from `zp_fz` and the fact that the class of `z.val` in `ZMod n` is `z` itself. -/
theorem zp_ofZ [NeZero n] (z : ZMod n) : zp (ofZ n z) = z := by
  rw [ofZ, zp_fz (Nat.pos_of_ne_zero (NeZero.ne n)), ZMod.natCast_zmod_val]

/-- When `a < Tb n k`, the stored value of `clampT n k a` is `a`: the clamp `min a (Tb n k - 1)` does not truncate `a` below the clock bound. -/
theorem clampT_val (a : ℕ) (h : a < Tb n k) : (clampT n k a).val = a := by
  simp only [clampT]; omega

/-- When `X.card ≤ k`, `mkSeen X` stores exactly `X`: the `if` in `mkSeen` takes the first branch and returns `⟨X, h⟩`, whose first component is `X`. -/
theorem mkSeen_val {X : Finset (Fin n)} (h : X.card ≤ k) : (mkSeen X : Seen n k).1 = X := by
  simp [mkSeen, h]

/-- `zv` is injective: distinct offsets `d : Fin n` have distinct values below `n`, hence distinct classes in `ZMod n`. This is what lets a recorded set of offsets be identified with its image in `ZMod n`. -/
theorem zv_injective : Function.Injective (zv (n := n)) := by
  intro a b h
  unfold zv at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h
  exact Fin.ext h

/-- Absorbing the last move never changes the phase: `absorb` leaves `ph` untouched whether the move was blocked (`bl = true`) or not, and in the unblocked case it only updates `m` and/or `pp` for a `.cw` or `.ccw` pending move. -/
theorem absorb_ph (s : St n k) (bl : Bool) : (absorb s bl).ph = s.ph := by
  unfold absorb; split_ifs <;> (try rfl); cases s.pend <;> rfl

/-- Absorbing the last move never changes the clock: `absorb` leaves `τ` untouched whether the move was blocked (`bl = true`) or not, and in the unblocked case it only updates `m` and/or `pp` for a `.cw` or `.ccw` pending move. -/
theorem absorb_τ (s : St n k) (bl : Bool) : (absorb s bl).τ = s.τ := by
  unfold absorb; split_ifs <;> (try rfl); cases s.pend <;> rfl

/-- Absorbing the last move never changes the destination: `absorb` leaves `dst` untouched whether the move was blocked (`bl = true`) or not, and in the unblocked case it only updates `m` and/or `pp` for a `.cw` or `.ccw` pending move. -/
theorem absorb_dst (s : St n k) (bl : Bool) : (absorb s bl).dst = s.dst := by
  unfold absorb; split_ifs <;> (try rfl); cases s.pend <;> rfl

/-- Absorbing the last move never changes the recorded token offsets: `absorb` leaves `S` untouched whether the move was blocked (`bl = true`) or not, and in the unblocked case it only updates `m` and/or `pp` for a `.cw` or `.ccw` pending move. -/
theorem absorb_S (s : St n k) (bl : Bool) : (absorb s bl).S = s.S := by
  unfold absorb; split_ifs <;> (try rfl); cases s.pend <;> rfl

/-- Absorbing the last move never changes the candidate set: `absorb` leaves `C` untouched whether the move was blocked (`bl = true`) or not, and in the unblocked case it only updates `m` and/or `pp` for a `.cw` or `.ccw` pending move. -/
theorem absorb_C (s : St n k) (bl : Bool) : (absorb s bl).C = s.C := by
  unfold absorb; split_ifs <;> (try rfl); cases s.pend <;> rfl

/-- Absorbing the last move never changes the subphase direction: `absorb` leaves `dir` untouched whether the move was blocked (`bl = true`) or not, and in the unblocked case it only updates `m` and/or `pp` for a `.cw` or `.ccw` pending move. -/
theorem absorb_dir (s : St n k) (bl : Bool) : (absorb s bl).dir = s.dir := by
  unfold absorb; split_ifs <;> (try rfl); cases s.pend <;> rfl

/-- If the pending move is `.stay`, absorbing it is the identity: `absorb` returns `s` unchanged for every value of the blocked flag `bl`, since there is no move to record. The hypothesis `h` identifies the pending move; the conclusion is equality of whole states, not just of individual fields. -/
theorem absorb_stay (s : St n k) (bl : Bool) (h : s.pend = .stay) : absorb s bl = s := by
  unfold absorb; split_ifs <;> (try rfl); rw [h]

/-- **Absorbing tracks the position**: if the stored position is `p` relative to `h` before
the move, it is the node reached after it. -/
theorem absorb_pos (hn : 3 ≤ n) (s : St n k) (miss : Option (ZMod n)) (h p : ZMod n)
    (hp : p = h + zp s.pp) :
    moveResult .undirected miss p s.pend = h + zp (absorb s
      (decide (s.pend ≠ .stay ∧ moveResult .undirected miss p s.pend = p))).pp := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro h1
    have := ZMod.val_one'' (n := n) (by omega)
    rw [h1, ZMod.val_zero] at this; exact absurd this (by norm_num)
  unfold absorb
  rcases hpend : s.pend with _ | _ | _
  · simp [moveResult, hp]
  · by_cases hm : miss = some p
    · simp [moveResult, hm, hp]
    · have hne : p + 1 ≠ p := by
        intro he; apply h1; have := congrArg (· - p) he; simpa using this
      simp only [moveResult, hm, ite_false, ne_eq, reduceCtorEq, not_false_eq_true, hne,
        and_false, decide_false, Bool.false_eq_true]
      rw [zp_fz hn0, Nat.cast_add, Nat.cast_one, ← zp, hp]; ring
  · by_cases hm : miss = some (p - 1)
    · simp [moveResult, hm, hp]
    · have hne : p - 1 ≠ p := by
        intro he; apply h1; have := congrArg (p - ·) he; simpa using this
      simp only [moveResult, hm, ite_false, ne_eq, reduceCtorEq, not_false_eq_true, hne,
        and_false, decide_false, Bool.false_eq_true, or_false]
      rw [zp_fz hn0, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, Nat.cast_one,
        ← zp, hp]; ring

/-- The clockwise moves are counted. -/
theorem absorb_m (hn : 3 ≤ n) (s : St n k) (miss : Option (ZMod n)) (p : ZMod n) (hpend : s.pend = .cw)
    (hm : s.m.val + 1 < Tb n k) :
    (absorb s (decide (s.pend ≠ .stay ∧ moveResult .undirected miss p s.pend = p))).m.val =
      s.m.val + if miss = some p then 0 else 1 := by
  unfold absorb
  by_cases hmiss : miss = some p
  · simp [hpend, moveResult, hmiss]
  · simp only [hpend, moveResult, hmiss, ite_false, ne_eq, reduceCtorEq, not_false_eq_true,
      true_and]
    have he : p + 1 ≠ p := by
      have : NeZero n := ⟨by omega⟩
      intro he
      have h1 : (1 : ZMod n) = 0 := by have := congrArg (· - p) he; simpa using this
      have := ZMod.val_one'' (n := n) (by omega)
      rw [h1, ZMod.val_zero] at this; exact absurd this (by norm_num)
    simp [he, clampT_val _ hm]

end Values

/-! ## Walks -/

section Walks

variable {n : ℕ}

/-- A synchronous walk in one direction. -/
def walkD (mv : Move) (edges : ℕ → Option (ZMod n)) (x : ZMod n) : ℕ → ZMod n
  | 0 => x
  | t + 1 => moveResult .undirected (edges t) (walkD mv edges x t) mv

/-- The imported clockwise `walk` agrees with the local one-direction walk `walkD .cw` at every time `t`: both start at `x` and apply `moveResult .undirected (edges t) · .cw` at each step, so they coincide by induction on `t`. -/
theorem walk_eq_walkD (edges : ℕ → Option (ZMod n)) (x : ZMod n) :
    ∀ t, walk edges x t = walkD .cw edges x t
  | 0 => rfl
  | t + 1 => by simp only [walk, walkD, walk_eq_walkD edges x t]

/-- The walk position is the start plus the number of successful moves: `walk edges x t = x + (progress edges x t : ZMod n)`. Each round advances by `1` exactly when `progress` increases (the missing edge is not the walker's current node), and by `0` otherwise. -/
theorem walk_eq_add (edges : ℕ → Option (ZMod n)) (x : ZMod n) :
    ∀ t, walk edges x t = x + (progress edges x t : ZMod n)
  | 0 => by simp [walk, progress]
  | t + 1 => by
    simp only [walk, progress, moveResult]
    rw [walk_eq_add edges x t]
    split_ifs <;> push_cast <;> ring

/-- The number of successful moves grows by at most one per round: `progress` either stays the same, when the missing edge is the walker's current node, or increases by one. Hence `progress edges x (t + 1) ≤ progress edges x t + 1`, with no hypothesis on the edge sequence. -/
theorem progress_succ_le (edges : ℕ → Option (ZMod n)) (x : ZMod n) (t : ℕ) :
    progress edges x (t + 1) ≤ progress edges x t + 1 := by
  simp only [progress]; split_ifs <;> omega

end Walks


/-! ## The run, one step at a time -/

section Run

variable (w : UInstance) (sch : USchedule w.k) (adv : UAdversary dyn w.n w.k)

/-- The configuration at time `t`. -/
noncomputable abbrev cf (t : ℕ) : Conf w.n w.k (Fin (dyn.states w.n w.k)) :=
  run dyn .undirected w sch adv t

/-- The decoded state of agent `i` at time `t`. -/
noncomputable def dec (t : ℕ) (i : Fin w.k) : St w.n w.k :=
  (Fintype.equivFin (St w.n w.k)).symm ((cf w sch adv t).st i)

/-- The state of agent `i` at time `t`, its last move absorbed. -/
noncomputable def E (t : ℕ) (i : Fin w.k) : St w.n w.k :=
  absorb (dec w sch adv t i) ((cf w sch adv t).blocked i)

/-- The missing edge of step `t`. -/
noncomputable def ed (t : ℕ) : Option (ZMod w.n) := adv t (cf w sch adv t)

/-- The view of agent `i` at time `t`. -/
noncomputable abbrev vw (t : ℕ) (i : Fin w.k) : View := viewOf w.start (cf w sch adv t) i

/-- At time `0`, agent `i` is in the initial state: `dec` decodes the initial configuration, which is `initSt w.n w.k` for every agent, independently of the schedule and the adversary. -/
theorem dec_zero (i : Fin w.k) : dec w sch adv 0 i = initSt w.n w.k := by
  simp [dec, cf, run, initConf, dyn]

/-- At time `0`, the absorbed state of agent `i` is also the initial state: by `dec_zero` the decoded state is `initSt`, whose pending move is `.stay`, so `absorb` leaves it unchanged via `absorb_stay`. -/
theorem E_zero (i : Fin w.k) : E w sch adv 0 i = initSt w.n w.k := by
  rw [E, dec_zero]; exact absorb_stay _ _ rfl

/-- Absorbing the last move does not change the phase at any time `t`: `E` is `dec` with the pending move absorbed, and `absorb` preserves `ph` by `absorb_ph`, whatever the blocked flag at time `t` is. -/
theorem E_ph (t : ℕ) (i : Fin w.k) : (E w sch adv t i).ph = (dec w sch adv t i).ph :=
  absorb_ph _ _

/-- `dyn.halted` on the state stored at time `t` for agent `i` is exactly the decision that the decoded state `dec w sch adv t i` is in the `done` phase. -/
theorem halted_eq (t : ℕ) (i : Fin w.k) :
    dyn.halted w.n w.k ((cf w sch adv t).st i) = decide ((dec w sch adv t i).ph = .done) := rfl

/-- A halted agent does not change. -/
theorem step_frozen (t : ℕ) (i : Fin w.k) (h : (dec w sch adv t i).ph = .done) :
    dec w sch adv (t + 1) i = dec w sch adv t i ∧
      (cf w sch adv (t + 1)).pos i = (cf w sch adv t).pos i ∧
      (cf w sch adv (t + 1)).blocked i = (cf w sch adv t).blocked i := by
  have hh : dyn.halted w.n w.k ((cf w sch adv t).st i) = true := by
    rw [halted_eq, h]; rfl
  simp only [dec, cf, run, Conf.next]
  simp only [cf] at hh
  simp [hh]

/-- **A live agent** acts on its absorbed state. -/
theorem step_live (t : ℕ) (i : Fin w.k) (hs : sch t i = true)
    (h : (dec w sch adv t i).ph ≠ .done) :
    dec w sch adv (t + 1) i = (act w.n w.k (E w sch adv t i) (vw w sch adv t i)).1 ∧
      (cf w sch adv (t + 1)).pos i = moveResult .undirected (ed w sch adv t)
        ((cf w sch adv t).pos i) (act w.n w.k (E w sch adv t i) (vw w sch adv t i)).2 ∧
      (cf w sch adv (t + 1)).blocked i =
        decide ((act w.n w.k (E w sch adv t i) (vw w sch adv t i)).2 ≠ .stay ∧
          moveResult .undirected (ed w sch adv t) ((cf w sch adv t).pos i)
            (act w.n w.k (E w sch adv t i) (vw w sch adv t i)).2 = (cf w sch adv t).pos i) := by
  have hh : dyn.halted w.n w.k ((cf w sch adv t).st i) = false := by
    rw [halted_eq]; simpa using h
  simp only [cf] at hh
  simp only [dec, E, ed, vw, cf, run, Conf.next, hs, hh, Bool.not_false, Bool.true_and,
    ite_true]
  refine ⟨?_, rfl, rfl⟩
  simp [dyn, pstep, viewOf]

/-- `act` records the move it makes. -/
theorem act_pend (n k : ℕ) (s : St n k) (v : View) (h : s.ph ≠ .done) :
    (act n k s v).1.pend = (act n k s v).2 := by
  unfold act
  rcases hph : s.ph with _ | _ | _
  · simp only; split_ifs <;> rfl
  · simp only; split_ifs <;> rfl
  · exact absurd hph h

/-- `act` does not change the position. -/
theorem act_pp (n k : ℕ) (s : St n k) (v : View) : (act n k s v).1.pp = s.pp := by
  unfold act
  rcases s.ph with _ | _ | _
  · simp only; split_ifs <;> rfl
  · simp only; split_ifs <;> rfl
  · rfl

/-- **The next absorbed state**, for a live agent. -/
theorem E_succ (t : ℕ) (i : Fin w.k) (hs : sch t i = true)
    (h : (dec w sch adv t i).ph ≠ .done) :
    E w sch adv (t + 1) i = absorb (act w.n w.k (E w sch adv t i) (vw w sch adv t i)).1
      (decide ((act w.n w.k (E w sch adv t i) (vw w sch adv t i)).1.pend ≠ .stay ∧
        moveResult .undirected (ed w sch adv t) ((cf w sch adv t).pos i)
          (act w.n w.k (E w sch adv t i) (vw w sch adv t i)).1.pend =
            (cf w sch adv t).pos i)) := by
  obtain ⟨h1, -, h3⟩ := step_live w sch adv t i hs h
  have hp := act_pend w.n w.k (E w sch adv t i) (vw w sch adv t i) (by rw [E_ph]; exact h)
  rw [E, h1, h3, hp]

/-- **The position is tracked**: a live agent's next node is its stored position. -/
theorem pos_succ (hn : 3 ≤ w.n) (t : ℕ) (i : Fin w.k) (hs : sch t i = true)
    (h : (dec w sch adv t i).ph ≠ .done)
    (hp : (cf w sch adv t).pos i = w.start i + zp (E w sch adv t i).pp) :
    (cf w sch adv (t + 1)).pos i = w.start i + zp (E w sch adv (t + 1) i).pp := by
  obtain ⟨-, h2, -⟩ := step_live w sch adv t i hs h
  have hpe := act_pend w.n w.k (E w sch adv t i) (vw w sch adv t i) (by rw [E_ph]; exact h)
  rw [E_succ w sch adv t i hs h, h2, ← hpe]
  apply absorb_pos hn
  rw [hp, act_pp]

/-- Absorbing the pending move preserves the bound `pp.val < n` when `0 < n`: a blocked move or a `stay` leaves `pp` unchanged, while a clockwise or counter-clockwise move goes through `fz`, which stores a residue below `n`. -/
theorem absorb_pp_lt {n k : ℕ} (hn : 0 < n) (s : St n k) (bl : Bool) (h : s.pp.val < n) :
    (absorb s bl).pp.val < n := by
  unfold absorb; split_ifs
  · exact h
  · rcases s.pend with _ | _ | _
    · exact h
    · exact fz_lt hn _
    · exact fz_lt hn _

end Run


/-! ## The selection phase -/

section SrelFacts

variable {n k : ℕ} [NeZero n] (H : Finset (ZMod n)) (h : ZMod n)

omit [NeZero n] in
/-- `Srel H h m` collects the offsets `d` below `m` with `h + d ∈ H`; enlarging the bound from `m` to `m'` can only add offsets. -/
theorem Srel_mono {m m' : ℕ} (hm : m ≤ m') : Srel H h m ⊆ Srel H h m' := by
  intro d hd
  simp only [Srel, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  exact ⟨by omega, hd.2⟩

omit [NeZero n] in
/-- Once the bound `m` reaches `n`, `Srel H h m` stabilises at `Srel H h n`: every offset `d : Fin n` already satisfies `d.val < n ≤ m`. -/
theorem Srel_of_ge {m : ℕ} (hm : n ≤ m) : Srel H h m = Srel H h n := by
  ext d
  simp only [Srel, Finset.mem_filter, Finset.mem_univ, true_and]
  have := d.2
  constructor <;> rintro ⟨-, h2⟩ <;> exact ⟨by omega, h2⟩

omit [NeZero n] in
/-- When inserting `d` keeps the underlying set within the capacity `k`, `insertG S d` has underlying set `insert d S.1` (otherwise `insertG` returns `S` unchanged). -/
theorem insertG_val {S : Seen n k} {d : Fin n} (hc : (insert d S.1).card ≤ k) :
    (insertG S d).1 = insert d S.1 := by
  simp [insertG, hc]

/-- **One recording step**: the recorded set becomes `Srel (p + 1)`. -/
theorem seen_step (hH : H.card ≤ k) (p : ℕ) (S : Seen n k) (h1 : Srel H h p ⊆ S.1)
    (h2 : S.1 ⊆ Srel H h (p + 1)) (tok : Bool) (htok : tok = true ↔ h + (p : ZMod n) ∈ H) :
    (if hh : tok = true ∧ p < n then insertG S ⟨p, hh.2⟩ else S).1 = Srel H h (p + 1) := by
  split_ifs with hh
  · have hset := Srel_succ_mem H h p hh.2 (htok.mp hh.1)
    have hsub : insert (⟨p, hh.2⟩ : Fin n) S.1 ⊆ Srel H h (p + 1) :=
      Finset.insert_subset_iff.mpr ⟨by rw [← hset]; exact Finset.mem_insert_self _ _, h2⟩
    rw [insertG_val ((Finset.card_le_card hsub).trans ((Srel_card H h _).trans hH))]
    apply Finset.Subset.antisymm hsub
    rw [← hset]; exact Finset.insert_subset_insert _ h1
  · apply Finset.Subset.antisymm h2
    rw [not_and_or] at hh
    rcases hh with hh | hh
    · have : h + (p : ZMod n) ∉ H := fun hm => hh (htok.mpr hm)
      rw [← Srel_succ_not_mem H h p this]; exact h1
    · rw [Srel_of_ge H h (show n ≤ p + 1 by omega), ← Srel_of_ge H h (show n ≤ p by omega)]
      exact h1

end SrelFacts

/-- The number of successful clockwise moves made in `t` rounds from `x` under `edges` is at most `t`, one move per round. -/
theorem progress_le {n : ℕ} (edges : ℕ → Option (ZMod n)) (x : ZMod n) :
    ∀ t, progress edges x t ≤ t
  | 0 => le_rfl
  | t + 1 => (progress_succ_le edges x t).trans (by have := progress_le edges x t; omega)

/-- In the selection phase before round `3 * n`, `act` records the current node's token via `recS`, advances the clock by one (clamped by `clampT`), sets the pending move to `.cw`, and returns the clockwise move; all other state fields are unchanged. -/
theorem act_sel {n k : ℕ} (s : St n k) (v : View) (hph : s.ph = .sel) (hτ : s.τ.val < 3 * n) :
    act n k s v = ({ s with S := recS s v, τ := clampT n k (s.τ.val + 1), pend := .cw }, .cw) := by
  unfold act; rw [hph]; simp only [hτ, ↓reduceIte]

section Selection

variable (w : UInstance) (sch : USchedule w.k) (adv : UAdversary dyn w.n w.k)

/-- The token set. -/
abbrev Hs : Finset (ZMod w.n) := Finset.univ.image w.start

/-- The token set `Hs w` is the image of all agents' starting nodes under `w.start`; under `InstanceOk` the starts are injective, so it has exactly `w.k` elements. -/
theorem Hs_card (hw : InstanceOk w) : (Hs w).card = w.k := by
  rw [Finset.card_image_of_injective _ hw.2.2.2, Finset.card_univ, Fintype.card_fin]

/-- Agent `i` sees a token in configuration `c` exactly when its current node `c.pos i` is one of the starting nodes in `Hs w`. -/
theorem token_iff (c : Conf w.n w.k (Fin (dyn.states w.n w.k))) (i : Fin w.k) :
    (viewOf w.start c i).token = true ↔ c.pos i ∈ Hs w := by
  simp [viewOf, Hs]

/-- The clock modulus `Tb n k` exceeds `6 * n + 2`: it is `Tend n k + 2`, and `Tend n k = T2 n + nSub k * n` with `T2 n = 6 * n + 1`. -/
theorem Tb_gt (n k : ℕ) : 6 * n + 2 < Tb n k := by unfold Tb Tend T2; omega

variable [NeZero w.n]

/-- **The selection phase**: at time `t ≤ 3n`, an agent is in the selection phase, its clock
reads `t`, it has made `progress` clockwise moves (those of the synchronous walk), and it has
recorded the token offsets below that number (and perhaps the next). -/
theorem sel_inv (hw : InstanceOk w) (hk2 : 2 ≤ w.k) (hsync : ∀ t i, sch t i = true) :
    ∀ t ≤ 3 * w.n, ∀ i, (dec w sch adv t i).ph = .sel ∧ (E w sch adv t i).τ.val = t ∧
      (E w sch adv t i).m.val = progress (ed w sch adv) (w.start i) t ∧
      (E w sch adv t i).pp.val < w.n ∧
      (cf w sch adv t).pos i = w.start i + zp (E w sch adv t i).pp ∧
      Srel (Hs w) (w.start i) (progress (ed w sch adv) (w.start i) t) ⊆ (E w sch adv t i).S.1 ∧
      (E w sch adv t i).S.1 ⊆ Srel (Hs w) (w.start i) (progress (ed w sch adv) (w.start i) t + 1) ∧
      (cf w sch adv t).pos i = walk (ed w sch adv) (w.start i) t := by
  have hn0 : 0 < w.n := by have := hw.1; omega
  have hn3 : 3 ≤ w.n := hw.1
  intro t
  induction t with
  | zero =>
    intro _ i
    rw [dec_zero, E_zero]
    simp only [initSt, hk2, ↓reduceIte, progress, walk]
    refine ⟨trivial, clampT_val _ (by have := Tb_gt w.n w.k; omega),
      clampT_val _ (by have := Tb_gt w.n w.k; omega), fz_lt hn0 _, ?_, ?_, ?_, rfl⟩
    · rw [zp_fz hn0]; simp [cf, run, initConf]
    · rw [Srel_zero]
    · exact Finset.empty_subset _
  | succ t ih =>
    intro ht i
    obtain ⟨hph, hτ, hm, hpl, hpos, hS1, hS2, hwalk⟩ := ih (by omega) i
    have hlive : (dec w sch adv t i).ph ≠ .done := by rw [hph]; decide
    have hEph : (E w sch adv t i).ph = .sel := by rw [E_ph]; exact hph
    have hact := act_sel _ (vw w sch adv t i) hEph (by omega)
    obtain ⟨h1, h2, -⟩ := step_live w sch adv t i (hsync t i) hlive
    have hE := E_succ w sch adv t i (hsync t i) hlive
    rw [hact] at h1 h2 hE
    simp only at h1 h2 hE
    have hpt := progress_le (ed w sch adv) (w.start i) t
    have hTb := Tb_gt w.n w.k
    refine ⟨by rw [h1]; exact hEph, ?_, ?_, ?_, pos_succ w sch adv hn3 t i (hsync t i) hlive hpos, ?_, ?_, ?_⟩
    · rw [hE, absorb_τ]; simp only; rw [hτ]; exact clampT_val _ (by omega)
    · rw [hE, absorb_m hn3 _ _ _ rfl (by simp only; omega)]
      simp only [progress, hm, ← hwalk]
    · rw [hE]; exact absorb_pp_lt hn0 _ _ hpl
    · have htok : (vw w sch adv t i).token = true ↔
          w.start i + (((E w sch adv t i).m.val : ℕ) : ZMod w.n) ∈ Hs w := by
        rw [token_iff, hpos, hm]
        have : zp (E w sch adv t i).pp =
            ((progress (ed w sch adv) (w.start i) t : ℕ) : ZMod w.n) := by
          rw [hwalk, walk_eq_add] at hpos
          exact (add_left_cancel hpos).symm
        rw [this]
      have hseen := seen_step (Hs w) (w.start i) ((Hs_card w hw).le) _ _ (hm ▸ hS1) (hm ▸ hS2)
        _ htok
      rw [hE, absorb_S]; simp only; rw [recS, hseen, hm]
      exact Srel_mono _ _ (progress_succ_le _ _ _)
    · have htok : (vw w sch adv t i).token = true ↔
          w.start i + (((E w sch adv t i).m.val : ℕ) : ZMod w.n) ∈ Hs w := by
        rw [token_iff, hpos, hm]
        have : zp (E w sch adv t i).pp =
            ((progress (ed w sch adv) (w.start i) t : ℕ) : ZMod w.n) := by
          rw [hwalk, walk_eq_add] at hpos
          exact (add_left_cancel hpos).symm
        rw [this]
      have hseen := seen_step (Hs w) (w.start i) ((Hs_card w hw).le) _ _ (hm ▸ hS1) (hm ▸ hS2)
        _ htok
      rw [hE, absorb_S]; simp only; rw [recS, hseen, hm]
      apply Srel_mono
      simp only [progress]; split_ifs <;> omega
    · rw [h2, hwalk]; rfl

end Selection


/-! ## The decision: destinations and the evenly spread set -/

section DecisionFacts

variable {n k : ℕ} [NeZero n]

/-- Clockwise from `v + 1`, `y` comes at or after `x` iff `y` lies on the arc from `x` to `v`. -/
theorem val_le_iff_next (v x y : ZMod n) :
    (x - (v + 1)).val ≤ (y - (v + 1)).val ↔ (y - x).val ≤ (v - x).val := by
  have ha' : (x - (v + 1)) = (((x - (v + 1)).val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val _).symm
  have hu' : (y - x) = (((y - x).val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val _).symm
  have hc' : (v - x) = (((v - x).val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val _).symm
  have hal := ZMod.val_lt (x - (v + 1))
  have hul := ZMod.val_lt (y - x)
  have hcl := ZMod.val_lt (v - x)
  have hsum : (((v - x).val + (x - (v + 1)).val + 1 : ℕ) : ZMod n) = 0 := by
    push_cast; rw [← ha', ← hc']; ring
  rw [ZMod.natCast_eq_zero_iff] at hsum
  have hca : (v - x).val + (x - (v + 1)).val + 1 = n := by
    obtain ⟨q, hq⟩ := hsum
    rcases q with _ | _ | q
    · omega
    · omega
    · nlinarith
  have hy : (y - (v + 1)).val = ((y - x).val + (x - (v + 1)).val) % n := by
    rw [show y - (v + 1) = (y - x) + (x - (v + 1)) by ring, ZMod.val_add]
  rw [hy]
  constructor
  · intro h
    by_contra hlt
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro h
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The rank from `v + 1` counts the nodes of `A` not on the arc from `x` to `v`. -/
theorem rank_next (A : Finset (ZMod n)) (v x : ZMod n) :
    rank A (v + 1) x = A.card - (A.filter fun y => (y - x).val ≤ (v - x).val).card := by
  have h := Finset.card_filter_add_card_filter_not (s := A)
    (fun y => (y - (v + 1)).val < (x - (v + 1)).val)
  have heq : A.filter (fun y => ¬ ((y - (v + 1)).val < (x - (v + 1)).val)) =
      A.filter (fun y => (y - x).val ≤ (v - x).val) :=
    Finset.filter_congr (fun y _ => by rw [not_lt, val_le_iff_next])
  unfold rank; rw [heq] at h; omega

omit [NeZero n] in
/-- Reading an offset `d` as an element of `ZMod n` via `zv` does not change its natural representative, since `d.val < n`. -/
theorem zv_val (d : Fin n) : (zv d).val = d.val := by
  rw [zv, ZMod.val_natCast, Nat.mod_eq_of_lt d.2]

/-- The tokens met on the arc from the home `h` to `h + (m mod n)`. -/
theorem jCount_Srel (H : Finset (ZMod n)) (h : ZMod n) (m : ℕ) :
    jCount (Srel H h (m + 1)) (m % n) = (H.filter fun y => (y - h).val ≤ m % n).card := by
  unfold jCount
  apply Finset.card_bij (fun d _ => h + zv d)
  · intro d hd
    simp only [Srel, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    refine ⟨hd.1.2, ?_⟩
    rw [add_sub_cancel_left, zv_val]; exact hd.2
  · intro a _ b _ hab
    exact zv_injective (add_left_cancel hab)
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨⟨(y - h).val, ZMod.val_lt _⟩, ?_, ?_⟩
    · simp only [Srel, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmn := Nat.mod_le m n
      refine ⟨⟨by omega, ?_⟩, hy.2⟩
      rw [ZMod.natCast_zmod_val]; convert hy.1 using 1; ring
    · simp only [zv, ZMod.natCast_zmod_val]; ring

omit [NeZero n] in
/-- The places from a base are the evenly spread set from it. -/
theorem image_place_eq (A : Finset (ZMod n)) (b : ZMod n) [NeZero n] :
    A.image (place A b) = Uset n A.card b := by
  rw [Uset, ← image_rank A b, Finset.image_image]; rfl

omit [NeZero n] in
/-- Shifting every element of the evenly spread set `Uset n k b` by `h` gives the evenly spread set from the shifted base `h + b`. -/
theorem Uset_shift (h b : ZMod n) : (Uset n k b).image (h + ·) = Uset n k (h + b) := by
  rw [Uset, Uset, Finset.image_image]
  congr 1; funext r; simp only [Function.comp]; ring

omit [NeZero n] in
theorem Uset_card_le (b : ZMod n) : (Uset n k b).card ≤ k :=
  Finset.card_image_le.trans (by simp)

/-- The offsets of a set of nodes. -/
theorem cset_spec (X : Finset (ZMod n)) (hX : X.card ≤ k) :
    (Finset.univ.filter fun d : Fin n => zv d ∈ X).card ≤ k ∧
      (Finset.univ.filter fun d : Fin n => zv d ∈ X).image zv = X := by
  have himg : (Finset.univ.filter fun d : Fin n => zv d ∈ X).image zv = X := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, rfl⟩; exact hd
    · intro hz
      exact ⟨⟨z.val, ZMod.val_lt z⟩, by simpa only [zv, ZMod.natCast_zmod_val] using hz,
        by simp only [zv, ZMod.natCast_zmod_val]⟩
  refine ⟨?_, himg⟩
  rw [← Finset.card_image_of_injective _ zv_injective, himg]; exact hX

/-- **The token case**: the place computed from the token set relative to the home. -/
theorem token_dest (H : Finset (ZMod n)) (hne : 0 < H.card) (h : ZMod n) :
    h + (chooseBase (rot h H) + ((offs n H.card (rank (rot h H) (chooseBase (rot h H)) 0) : ℕ) :
      ZMod n)) = place H (chooseBase H) h ∧
    ∀ x, place H (h + chooseBase (rot h H)) x = place H (chooseBase H) x := by
  set c := chooseBase (rot h H) with hc
  have hbase : IsBase H (h + c) := isBase_of_rot (isBase_chooseBase (rot h H))
  have hrank : rank (rot h H) c 0 = rank H (h + c) h := by
    unfold rank rot
    rw [Finset.filter_image, Finset.card_image_of_injective _ sub_left_injective]
    congr 1
    apply Finset.filter_congr
    intro x _
    rw [show x - h - c = x - (h + c) by ring, show (0 : ZMod n) - c = h - (h + c) by ring]
  have hshift : ∀ x, place H (chooseBase H) x = place H (h + c) x := by
    intro x
    have := place_shift H hne (chooseBase H) (h + c - chooseBase H)
      (isBase_shift (isBase_chooseBase H) hbase) x
    rwa [show chooseBase H + (h + c - chooseBase H) = h + c by ring] at this
  refine ⟨?_, fun x => (hshift x).symm⟩
  rw [hshift, place_eq, hrank, add_assoc]

end DecisionFacts


theorem act_decide {n k : ℕ} (s : St n k) (v : View) (hph : s.ph = .sel)
    (hτ : ¬ s.τ.val < 3 * n) :
    act n k s v = ({ s with
          ph := .dep, S := recS s v, τ := clampT n k (s.τ.val + 1),
          dst := ofZ n ((decision n k (recS s v).1 s.pp v.agents).1 +
            ((offs n k (decision n k (recS s v).1 s.pp v.agents).2 : ℕ) : ZMod n)),
          C := mkSeen (Finset.univ.filter fun d : Fin n =>
            zv d ∈ Uset n k (decision n k (recS s v).1 s.pp v.agents).1),
          pend := .stay }, .stay) := by
  unfold act; rw [hph]; simp only [hτ, ↓reduceIte]

section Decided

variable (w : UInstance) (sch : USchedule w.k) (adv : UAdversary dyn w.n w.k)

/-- The candidate set of agent `i` at time `t`, as nodes. -/
noncomputable def Cabs (t : ℕ) (i : Fin w.k) : Finset (ZMod w.n) :=
  ((E w sch adv t i).C.1.image zv).image (w.start i + ·)

theorem agents_eq_iff (c : Conf w.n w.k (Fin (dyn.states w.n w.k))) (i : Fin w.k) :
    (viewOf w.start c i).agents = w.k ↔ ∀ j, c.pos j = c.pos i := by
  simp only [viewOf]
  constructor
  · intro h j
    have h' : (Finset.univ.filter fun j => c.pos j = c.pos i).card =
        (Finset.univ : Finset (Fin w.k)).card := by rw [h, Finset.card_univ, Fintype.card_fin]
    exact Finset.card_filter_eq_iff.mp h' j (Finset.mem_univ _)
  · intro h
    rw [Finset.filter_true_of_mem (fun j _ => h j), Finset.card_univ, Fintype.card_fin]

/-- **The deployment-phase predicate** with destinations `D`: the agent has halted on its
destination, or it is in the deployment phase, with its clock at `t`, its position and its
destination tracked. -/
def DepOK (D : Fin w.k → ZMod w.n) (t : ℕ) (i : Fin w.k) : Prop :=
  ((dec w sch adv t i).ph = .done ∧ (cf w sch adv t).pos i = D i) ∨
  ((dec w sch adv t i).ph = .dep ∧ (E w sch adv t i).τ.val = t ∧
    (E w sch adv t i).pp.val < w.n ∧ (E w sch adv t i).dst.val < w.n ∧
    (cf w sch adv t).pos i = w.start i + zp (E w sch adv t i).pp ∧
    D i = w.start i + zp (E w sch adv t i).dst)

variable [NeZero w.n]

/-- **After the decision** (time `3n + 1`), there is a common base `B`: every agent's
destination is the place of its home from `B`, and its candidate set is the evenly spread set
of these places. -/
theorem decided (hw : InstanceOk w) (hk2 : 2 ≤ w.k) (hsync : ∀ t i, sch t i = true) :
    ∃ B : ZMod w.n, ∀ i, DepOK w sch adv (fun j => place (Hs w) B (w.start j)) (3 * w.n + 1) i ∧
      (cf w sch adv (3 * w.n + 1)).pos i = (cf w sch adv (3 * w.n)).pos i ∧
      Cabs w sch adv (3 * w.n + 1) i = (Hs w).image (place (Hs w) B) := by
  have hn0 : 0 < w.n := by have := hw.1; omega
  have hn3 : 3 ≤ w.n := hw.1
  have hHk := Hs_card w hw
  -- the facts of every agent after the decision step
  have post : ∀ i, (dec w sch adv (3 * w.n + 1) i).ph = .dep ∧
      (E w sch adv (3 * w.n + 1) i).τ.val = 3 * w.n + 1 ∧
      (E w sch adv (3 * w.n + 1) i).pp = (E w sch adv (3 * w.n) i).pp ∧
      (cf w sch adv (3 * w.n + 1)).pos i = (cf w sch adv (3 * w.n)).pos i ∧
      (E w sch adv (3 * w.n + 1) i).dst = ofZ w.n
        ((decision w.n w.k (recS (E w sch adv (3 * w.n) i) (vw w sch adv (3 * w.n) i)).1
          (E w sch adv (3 * w.n) i).pp (vw w sch adv (3 * w.n) i).agents).1 +
        ((offs w.n w.k (decision w.n w.k (recS (E w sch adv (3 * w.n) i)
          (vw w sch adv (3 * w.n) i)).1 (E w sch adv (3 * w.n) i).pp
          (vw w sch adv (3 * w.n) i).agents).2 : ℕ) : ZMod w.n)) ∧
      (E w sch adv (3 * w.n + 1) i).C = mkSeen (Finset.univ.filter fun d : Fin w.n =>
        zv d ∈ Uset w.n w.k (decision w.n w.k (recS (E w sch adv (3 * w.n) i)
          (vw w sch adv (3 * w.n) i)).1 (E w sch adv (3 * w.n) i).pp
          (vw w sch adv (3 * w.n) i).agents).1) := by
    intro i
    obtain ⟨hph, hτ, -⟩ := sel_inv w sch adv hw hk2 hsync (3 * w.n) le_rfl i
    have hlive : (dec w sch adv (3 * w.n) i).ph ≠ .done := by rw [hph]; decide
    have hEph : (E w sch adv (3 * w.n) i).ph = .sel := by rw [E_ph]; exact hph
    have hact := act_decide _ (vw w sch adv (3 * w.n) i) hEph (by omega)
    obtain ⟨h1, h2, -⟩ := step_live w sch adv _ i (hsync _ i) hlive
    have hE := E_succ w sch adv _ i (hsync _ i) hlive
    rw [hact] at h1 h2 hE
    simp only at h1 h2 hE
    rw [absorb_stay _ _ rfl] at hE
    refine ⟨by rw [h1], ?_, by rw [hE], by rw [h2]; rfl, by rw [hE], by rw [hE]⟩
    rw [hE]; simp only; rw [hτ]; exact clampT_val _ (by have := Tb_gt w.n w.k; omega)
  -- the recorded set, the position
  have hrec : ∀ i, (recS (E w sch adv (3 * w.n) i) (vw w sch adv (3 * w.n) i)).1 =
      Srel (Hs w) (w.start i) (progress (ed w sch adv) (w.start i) (3 * w.n) + 1) := by
    intro i
    obtain ⟨-, -, hm, -, hpos, hS1, hS2, hwalk⟩ := sel_inv w sch adv hw hk2 hsync _ le_rfl i
    have htok : (vw w sch adv (3 * w.n) i).token = true ↔
        w.start i + (((E w sch adv (3 * w.n) i).m.val : ℕ) : ZMod w.n) ∈ Hs w := by
      rw [token_iff, hpos, hm]
      have : zp (E w sch adv (3 * w.n) i).pp =
          ((progress (ed w sch adv) (w.start i) (3 * w.n) : ℕ) : ZMod w.n) := by
        rw [hwalk, walk_eq_add] at hpos
        exact (add_left_cancel hpos).symm
      rw [this]
    rw [recS, seen_step (Hs w) (w.start i) hHk.le _ _ (hm ▸ hS1) (hm ▸ hS2) _ htok, hm]
  have hzp : ∀ i, zp (E w sch adv (3 * w.n) i).pp =
      ((progress (ed w sch adv) (w.start i) (3 * w.n) : ℕ) : ZMod w.n) := by
    intro i
    obtain ⟨-, -, -, -, hpos, -, -, hwalk⟩ := sel_inv w sch adv hw hk2 hsync _ le_rfl i
    rw [hwalk, walk_eq_add] at hpos
    exact (add_left_cancel hpos).symm
  have hppv : ∀ i, (E w sch adv (3 * w.n) i).pp.val =
      progress (ed w sch adv) (w.start i) (3 * w.n) % w.n := by
    intro i
    obtain ⟨-, -, -, hpl, -⟩ := sel_inv w sch adv hw hk2 hsync _ le_rfl i
    have := congrArg ZMod.val (hzp i)
    rwa [zp, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hpl] at this
  have hpos3 : ∀ i, (cf w sch adv (3 * w.n)).pos i =
      w.start i + zp (E w sch adv (3 * w.n) i).pp := fun i =>
    (sel_inv w sch adv hw hk2 hsync _ le_rfl i).2.2.2.2.1
  -- the common part of the conclusion
  have common : ∀ (B : ZMod w.n) (i : Fin w.k),
      w.start i + zp (E w sch adv (3 * w.n + 1) i).dst = place (Hs w) B (w.start i) →
      Cabs w sch adv (3 * w.n + 1) i = (Hs w).image (place (Hs w) B) →
      DepOK w sch adv (fun j => place (Hs w) B (w.start j)) (3 * w.n + 1) i ∧
      (cf w sch adv (3 * w.n + 1)).pos i = (cf w sch adv (3 * w.n)).pos i ∧
      Cabs w sch adv (3 * w.n + 1) i = (Hs w).image (place (Hs w) B) := by
    intro B i hd hC
    obtain ⟨hph, hτ, hpp, hpos, hdst, -⟩ := post i
    obtain ⟨-, -, -, hpl, -⟩ := sel_inv w sch adv hw hk2 hsync _ le_rfl i
    refine ⟨Or.inr ⟨hph, hτ, hpp ▸ hpl, by rw [hdst]; exact ofZ_lt _, ?_, hd.symm⟩, hpos, hC⟩
    rw [hpos, hpos3, hpp]
  by_cases hall : ∀ a b, (cf w sch adv (3 * w.n)).pos a = (cf w sch adv (3 * w.n)).pos b
  · -- all agents on one node `v`: the base is `v + 1`
    set v := (cf w sch adv (3 * w.n)).pos ⟨0, by omega⟩ with hv
    refine ⟨v + 1, fun i => common _ i ?_ ?_⟩
    · obtain ⟨-, -, -, -, hdst, -⟩ := post i
      have hag : (vw w sch adv (3 * w.n) i).agents = w.k :=
        (agents_eq_iff w _ i).mpr (fun j => hall j i)
      rw [hdst, zp_ofZ, decision, ite_eq_left hag, hrec, hppv, jCount_Srel, place_eq, hHk]
      have hvi : v = w.start i + zp (E w sch adv (3 * w.n) i).pp := by rw [hv, hall, hpos3]
      have hr : rank (Hs w) (v + 1) (w.start i) = w.k -
          ((Hs w).filter fun y => (y - w.start i).val ≤
            progress (ed w sch adv) (w.start i) (3 * w.n) % w.n).card := by
        rw [rank_next, hHk, hvi, add_sub_cancel_left, zp, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by rw [hppv]; exact Nat.mod_lt _ hn0), hppv]
      rw [hr, hvi]; ring
    · obtain ⟨-, -, -, -, -, hC⟩ := post i
      have hag : (vw w sch adv (3 * w.n) i).agents = w.k :=
        (agents_eq_iff w _ i).mpr (fun j => hall j i)
      have hvi : v = w.start i + zp (E w sch adv (3 * w.n) i).pp := by rw [hv, hall, hpos3]
      obtain ⟨hcard, himg⟩ := cset_spec (k := w.k) (Uset w.n w.k (decision w.n w.k
        (recS (E w sch adv (3 * w.n) i) (vw w sch adv (3 * w.n) i)).1
        (E w sch adv (3 * w.n) i).pp (vw w sch adv (3 * w.n) i).agents).1) (Uset_card_le _)
      rw [Cabs, hC, mkSeen_val hcard, himg, Uset_shift, image_place_eq, hHk, decision,
        ite_eq_left hag, hvi, add_assoc]
  · -- otherwise every agent toured the ring: the base is read from the token set
    have hag : ∀ i, (vw w sch adv (3 * w.n) i).agents ≠ w.k := by
      intro i hi
      apply hall
      intro a b
      rw [(agents_eq_iff w _ i).mp hi a, (agents_eq_iff w _ i).mp hi b]
    have htour : ∀ i, w.n ≤ progress (ed w sch adv) (w.start i) (3 * w.n) := by
      intro i
      by_contra hlt
      apply hall
      intro a b
      have hwa := (sel_inv w sch adv hw hk2 hsync _ le_rfl a).2.2.2.2.2.2.2
      have hwb := (sel_inv w sch adv hw hk2 hsync _ le_rfl b).2.2.2.2.2.2.2
      rw [hwa, hwb, ← coalesce_after_three_n (by omega) _ (w.start i) (w.start a) (by omega),
        ← coalesce_after_three_n (by omega) _ (w.start i) (w.start b) (by omega)]
    have himgS : ∀ i, (recS (E w sch adv (3 * w.n) i) (vw w sch adv (3 * w.n) i)).1.image zv =
        rot (w.start i) (Hs w) := by
      intro i
      rw [hrec, Srel_of_ge _ _ (by have := htour i; omega)]
      exact image_Srel (w.start i)
    refine ⟨chooseBase (Hs w), fun i => common _ i ?_ ?_⟩
    · obtain ⟨-, -, -, -, hdst, -⟩ := post i
      rw [hdst, zp_ofZ, decision, ite_eq_right (hag i), himgS, ← hHk]
      exact (token_dest (Hs w) (by omega) (w.start i)).1
    · obtain ⟨-, -, -, -, -, hC⟩ := post i
      obtain ⟨hcard, himg⟩ := cset_spec (k := w.k) (Uset w.n w.k (decision w.n w.k
        (recS (E w sch adv (3 * w.n) i) (vw w sch adv (3 * w.n) i)).1
        (E w sch adv (3 * w.n) i).pp (vw w sch adv (3 * w.n) i).agents).1) (Uset_card_le _)
      rw [Cabs, hC, mkSeen_val hcard, himg, Uset_shift, decision, ite_eq_right (hag i), himgS,
        ← hHk, ← image_place_eq]
      exact Finset.image_congr (fun x _ => (token_dest (Hs w) (by omega) (w.start i)).2 x)

end Decided


/-! ## The splitting argument -/

section Split

variable {n : ℕ}

/-- Clockwise moves of a clockwise walker. -/
def pcw (edges : ℕ → Option (ZMod n)) (x : ZMod n) : ℕ → ℕ
  | 0 => 0
  | s + 1 => pcw edges x s + if edges s = some (walkD .cw edges x s) then 0 else 1

/-- Counter-clockwise moves of a counter-clockwise walker. -/
def qccw (edges : ℕ → Option (ZMod n)) (x : ZMod n) : ℕ → ℕ
  | 0 => 0
  | s + 1 => qccw edges x s + if edges s = some (walkD .ccw edges x s - 1) then 0 else 1

theorem walkD_cw_eq (edges : ℕ → Option (ZMod n)) (x : ZMod n) :
    ∀ s, walkD .cw edges x s = x + (pcw edges x s : ZMod n)
  | 0 => by simp [walkD, pcw]
  | s + 1 => by
    simp only [walkD, pcw, moveResult]
    rw [walkD_cw_eq edges x s]
    split_ifs <;> push_cast <;> ring

theorem walkD_ccw_eq (edges : ℕ → Option (ZMod n)) (x : ZMod n) :
    ∀ s, walkD .ccw edges x s = x - (qccw edges x s : ZMod n)
  | 0 => by simp [walkD, qccw]
  | s + 1 => by
    simp only [walkD, qccw, moveResult, reduceCtorEq, false_or]
    rw [walkD_ccw_eq edges x s]
    split_ifs <;> push_cast <;> ring

/-- **The splitting lemma.** From a node `x`, a walker goes clockwise and another one
counter-clockwise, in the same synchronous run, at most one edge missing in each round. The
first never reaches the node `x + of`, the second never reaches `x + ob`, during `n` rounds,
where `0 < of < ob < n`: impossible. In each round a missing edge blocks at most one of them
(they would have to face each other across it, `p + q + 1 ≡ 0 mod n`, but `p < of` and
`q < n - ob`), so together they make at least one move per round. -/
theorem split_core [NeZero n] (edges : ℕ → Option (ZMod n)) (x : ZMod n) (of ob : ℕ)
    (hfb : of < ob) (hb : ob < n)
    (hF : ∀ s ≤ n, walkD .cw edges x s ≠ x + (of : ZMod n))
    (hB : ∀ s ≤ n, walkD .ccw edges x s ≠ x + (ob : ZMod n)) : False := by
  have hf0 : 0 < of := by
    rcases Nat.eq_zero_or_pos of with h | h
    · exact absurd (by simp [walkD, h]) (hF 0 (Nat.zero_le _))
    · exact h
  have key : ∀ s ≤ n, pcw edges x s < of ∧ qccw edges x s < n - ob ∧
      s ≤ pcw edges x s + qccw edges x s := by
    intro s
    induction s with
    | zero => intro _; simp only [pcw, qccw]; omega
    | succ s ih =>
      intro hs
      obtain ⟨hp, hq, hpq⟩ := ih (by omega)
      have notboth : ¬ (edges s = some (walkD .cw edges x s) ∧
          edges s = some (walkD .ccw edges x s - 1)) := by
        rintro ⟨h1, h2⟩
        rw [h1, Option.some.injEq, walkD_cw_eq, walkD_ccw_eq] at h2
        have h3 : ((pcw edges x s + qccw edges x s + 1 : ℕ) : ZMod n) = 0 := by
          push_cast; linear_combination h2
        rw [ZMod.natCast_eq_zero_iff] at h3
        obtain ⟨c, hc⟩ := h3
        have : n ≤ n * c := by
          rcases c with _ | c
          · omega
          · exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hpne : pcw edges x (s + 1) ≠ of := fun h =>
        hF (s + 1) hs (by rw [walkD_cw_eq, h])
      have hqne : qccw edges x (s + 1) ≠ n - ob := fun h =>
        hB (s + 1) hs (by rw [walkD_ccw_eq, h, Nat.cast_sub hb.le, ZMod.natCast_self]; ring)
      have ep : pcw edges x (s + 1) = pcw edges x s +
          if edges s = some (walkD .cw edges x s) then 0 else 1 := rfl
      have eq : qccw edges x (s + 1) = qccw edges x s +
          if edges s = some (walkD .ccw edges x s - 1) then 0 else 1 := rfl
      by_cases c1 : edges s = some (walkD .cw edges x s) <;>
        by_cases c2 : edges s = some (walkD .ccw edges x s - 1)
      · exact absurd ⟨c1, c2⟩ notboth
      · rw [ite_eq_left c1] at ep; rw [ite_eq_right c2] at eq; omega
      · rw [ite_eq_right c1] at ep; rw [ite_eq_left c2] at eq; omega
      · rw [ite_eq_right c1] at ep; rw [ite_eq_right c2] at eq; omega
  obtain ⟨hp, hq, hpq⟩ := key n le_rfl
  omega

end Split

section Halves

variable {n : ℕ}

theorem mem_part_iff (X : Finset (ZMod n)) (x c : ZMod n) (b : Bool) :
    c ∈ part X x b ↔ c ∈ X ∧ decide (rank X x c < (X.card + 1) / 2) = b := by
  simp [part]

/-- **Halving**: each half has at most `⌈|X|/2⌉` candidates. -/
theorem part_card [NeZero n] (X : Finset (ZMod n)) (x : ZMod n) (b : Bool) :
    (part X x b).card ≤ (X.card + 1) / 2 := by
  cases b
  · have : (part X x false).card ≤ (Finset.range (X.card - (X.card + 1) / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun c => rank X x c - (X.card + 1) / 2)
      · intro c hc
        rw [Finset.mem_coe, mem_part_iff] at hc
        have := rank_lt_card (b := x) hc.1
        simp only [decide_eq_false_iff_not, not_lt] at hc
        simp only [Finset.coe_range, Set.mem_Iio]; omega
      · intro c hc c' hc' h
        rw [Finset.mem_coe, mem_part_iff] at hc hc'
        simp only [decide_eq_false_iff_not, not_lt] at hc hc'
        simp only at h
        exact rank_injOn X x hc.1 hc'.1 (by omega)
    rw [Finset.card_range] at this; omega
  · have : (part X x true).card ≤ (Finset.range ((X.card + 1) / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun c => rank X x c)
      · intro c hc
        rw [Finset.mem_coe, mem_part_iff] at hc
        simp only [decide_eq_true_eq] at hc
        simp only [Finset.coe_range, Set.mem_Iio]; exact hc.2
      · intro c hc c' hc' h
        rw [Finset.mem_coe, mem_part_iff] at hc hc'
        exact rank_injOn X x hc.1 hc'.1 h
    rwa [Finset.card_range] at this

/-- **The halves are separated**: the clockwise half comes first from `x`. -/
theorem part_order (X : Finset (ZMod n)) (x c c' : ZMod n) (hc : c ∈ part X x true)
    (hc' : c' ∈ part X x false) : (c - x).val < (c' - x).val := by
  rw [mem_part_iff] at hc hc'
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hc hc'
  by_contra hle
  rw [not_lt] at hle
  have : rank X x c' ≤ rank X x c := by
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, lt_of_lt_of_le hy.2 hle⟩
  omega

/-- Ranks do not depend on the frame. -/
theorem rank_shift (X : Finset (ZMod n)) (h x c : ZMod n) :
    rank (X.image (h + ·)) (h + x) (h + c) = rank X x c := by
  unfold rank
  rw [Finset.filter_image, Finset.card_image_of_injective _ (add_right_injective h)]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [add_sub_add_left_eq_sub]

theorem part_shift (X : Finset (ZMod n)) (h x : ZMod n) (b : Bool) :
    part (X.image (h + ·)) (h + x) b = (part X x b).image (h + ·) := by
  unfold part
  rw [Finset.filter_image, Finset.card_image_of_injective _ (add_right_injective h)]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [rank_shift]

end Halves


/-! ## The deployment phase, one step -/

section ActDep

variable {n k : ℕ} (s : St n k) (v : View) (hph : s.ph = .dep)
include hph

theorem act_dep_at (h : s.pp = s.dst) : act n k s v = ({ s with ph := .done, pend := .stay }, .stay) := by
  unfold act; rw [hph]; simp only [h, ↓reduceIte]

theorem act_dep_end (h : s.pp ≠ s.dst) (hτ : Tend n k ≤ s.τ.val) :
    act n k s v = ({ s with ph := .done, pend := .stay }, .stay) := by
  unfold act; rw [hph]; simp only [h, hτ, ↓reduceIte]

theorem act_dep_gather (h : s.pp ≠ s.dst) (hτ1 : ¬ Tend n k ≤ s.τ.val) (hτ2 : s.τ.val < T2 n) :
    act n k s v = ({ s with τ := clampT n k (s.τ.val + 1), pend := .cw }, .cw) := by
  unfold act; rw [hph]; simp only [h, hτ1, hτ2, ↓reduceIte]

theorem act_dep_start (h : s.pp ≠ s.dst) (hτ1 : ¬ Tend n k ≤ s.τ.val) (hτ2 : ¬ s.τ.val < T2 n)
    (hm : (s.τ.val - T2 n) % n = 0) :
    act n k s v = ({ s with
      τ := clampT n k (s.τ.val + 1), dir := fwdOf s, C := newC s, pend := mvB (fwdOf s) },
        mvB (fwdOf s)) := by
  unfold act; rw [hph]; simp only [h, hτ1, hτ2, hm, ↓reduceIte]

theorem act_dep_mid (h : s.pp ≠ s.dst) (hτ1 : ¬ Tend n k ≤ s.τ.val) (hτ2 : ¬ s.τ.val < T2 n)
    (hm : (s.τ.val - T2 n) % n ≠ 0) :
    act n k s v = ({ s with τ := clampT n k (s.τ.val + 1), pend := mvB s.dir }, mvB s.dir) := by
  unfold act; rw [hph]; simp only [h, hτ1, hτ2, hm, ↓reduceIte]

end ActDep

section Deploy

variable (w : UInstance) (sch : USchedule w.k) (adv : UAdversary dyn w.n w.k)

theorem Tend_lt_Tb (n k : ℕ) : Tend n k + 1 < Tb n k := by unfold Tb; omega

/-- A settled agent halts and stays on its destination. -/
theorem settled_step (hsync : ∀ t i, sch t i = true) (D : Fin w.k → ZMod w.n) (t : ℕ)
    (i : Fin w.k) (h : DepOK w sch adv D t i) (hD : (cf w sch adv t).pos i = D i) :
    DepOK w sch adv D (t + 1) i ∧ (cf w sch adv (t + 1)).pos i = D i ∧
      (dec w sch adv (t + 1) i).ph = .done := by
  rcases h with ⟨hph, -⟩ | ⟨hph, -, hpl, hdl, hpos, hdst⟩
  · obtain ⟨h1, h2, -⟩ := step_frozen w sch adv t i hph
    refine ⟨Or.inl ⟨by rw [h1]; exact hph, by rw [h2]; exact hD⟩, by rw [h2]; exact hD,
      by rw [h1]; exact hph⟩
  · have hEph : (E w sch adv t i).ph = .dep := by rw [E_ph]; exact hph
    have heq : (E w sch adv t i).pp = (E w sch adv t i).dst :=
      zp_inj hpl hdl (add_left_cancel (hpos.symm.trans (hD.trans hdst)))
    have hlive : (dec w sch adv t i).ph ≠ .done := by rw [hph]; decide
    obtain ⟨h1, h2, -⟩ := step_live w sch adv t i (hsync t i) hlive
    rw [act_dep_at _ _ hEph heq] at h1 h2
    have h2' : (cf w sch adv (t + 1)).pos i = (cf w sch adv t).pos i := by rw [h2]; rfl
    exact ⟨Or.inl ⟨by rw [h1], h2'.trans hD⟩, h2'.trans hD, by rw [h1]⟩

/-- An active agent (in the deployment phase, not on its destination). -/
theorem active_dep (D : Fin w.k → ZMod w.n) (t : ℕ) (i : Fin w.k) (h : DepOK w sch adv D t i)
    (hD : (cf w sch adv t).pos i ≠ D i) :
    (dec w sch adv t i).ph = .dep ∧ (E w sch adv t i).ph = .dep ∧
      (E w sch adv t i).pp ≠ (E w sch adv t i).dst ∧ (E w sch adv t i).τ.val = t := by
  rcases h with ⟨-, hpD⟩ | ⟨hph, hτ, -, -, hpos, hdst⟩
  · exact absurd hpD hD
  · refine ⟨hph, by rw [E_ph]; exact hph, fun he => hD ?_, hτ⟩
    rw [hpos, hdst, he]

/-- **An active step**: the agent moves as `act` says and stays in the deployment phase. -/
theorem active_step (hn3 : 3 ≤ w.n) (hsync : ∀ t i, sch t i = true) (D : Fin w.k → ZMod w.n)
    (t : ℕ) (i : Fin w.k) (h : DepOK w sch adv D t i) (hD : (cf w sch adv t).pos i ≠ D i)
    (ht : t < Tend w.n w.k) (s' : St w.n w.k) (mv : Move)
    (hact : act w.n w.k (E w sch adv t i) (vw w sch adv t i) = (s', mv))
    (hph' : s'.ph = .dep) (hτ' : s'.τ = clampT w.n w.k (t + 1))
    (hdst' : s'.dst = (E w sch adv t i).dst) :
    DepOK w sch adv D (t + 1) i ∧
      (cf w sch adv (t + 1)).pos i = moveResult .undirected (ed w sch adv t)
        ((cf w sch adv t).pos i) mv ∧
      (E w sch adv (t + 1) i).C = s'.C ∧ (E w sch adv (t + 1) i).dir = s'.dir := by
  have hn0 : 0 < w.n := by omega
  rcases h with ⟨-, hpD⟩ | ⟨hph, hτ, hpl, hdl, hpos, hdst⟩
  · exact absurd hpD hD
  have hlive : (dec w sch adv t i).ph ≠ .done := by rw [hph]; decide
  have hpp' : s'.pp = (E w sch adv t i).pp := by
    have := act_pp w.n w.k (E w sch adv t i) (vw w sch adv t i); rw [hact] at this; exact this
  obtain ⟨h1, h2, -⟩ := step_live w sch adv t i (hsync t i) hlive
  have hE := E_succ w sch adv t i (hsync t i) hlive
  have hps := pos_succ w sch adv hn3 t i (hsync t i) hlive hpos
  rw [hact] at h1 h2 hE
  refine ⟨Or.inr ⟨by rw [h1]; exact hph', ?_, ?_, ?_, hps, ?_⟩, h2, by rw [hE, absorb_C],
    by rw [hE, absorb_dir]⟩
  · rw [hE, absorb_τ, hτ']; exact clampT_val _ (by have := Tend_lt_Tb w.n w.k; omega)
  · rw [hE]; exact absorb_pp_lt hn0 _ _ (hpp' ▸ hpl)
  · rw [hE, absorb_dst, hdst']; exact hdl
  · rw [hE, absorb_dst, hdst']; exact hdst

/-! ## The gathering phase -/

/-- **Gathering**: during the `3n` rounds after the decision, an agent that has not reached
its destination walks clockwise. -/
theorem gather (hn3 : 3 ≤ w.n) (hsync : ∀ t i, sch t i = true) (D : Fin w.k → ZMod w.n)
    (hD0 : ∀ i, DepOK w sch adv D (3 * w.n + 1) i) :
    ∀ s ≤ 3 * w.n, ∀ i, DepOK w sch adv D (3 * w.n + 1 + s) i ∧
      ((cf w sch adv (3 * w.n + 1 + s)).pos i ≠ D i →
        (cf w sch adv (3 * w.n + 1 + s)).pos i =
          walk (fun u => ed w sch adv (3 * w.n + 1 + u)) ((cf w sch adv (3 * w.n + 1)).pos i) s ∧
        (∀ s' ≤ s, (cf w sch adv (3 * w.n + 1 + s')).pos i ≠ D i) ∧
        (E w sch adv (3 * w.n + 1 + s) i).C = (E w sch adv (3 * w.n + 1) i).C) := by
  intro s
  induction s with
  | zero =>
    intro _ i
    refine ⟨hD0 i, fun hne => ⟨rfl, fun s' hs' => ?_, rfl⟩⟩
    rw [show s' = 0 by omega]; exact hne
  | succ s ih =>
    intro hs i
    rw [show 3 * w.n + 1 + (s + 1) = 3 * w.n + 1 + s + 1 by ring]
    obtain ⟨hok, hwalk⟩ := ih (by omega) i
    by_cases hD : (cf w sch adv (3 * w.n + 1 + s)).pos i = D i
    · obtain ⟨h1, h2, -⟩ := settled_step w sch adv hsync D _ i hok hD
      exact ⟨h1, fun hne => absurd h2 hne⟩
    · obtain ⟨hw', hnever, hC⟩ := hwalk hD
      obtain ⟨-, hEph, hne, hτ⟩ := active_dep w sch adv D _ i hok hD
      have hT : Tend w.n w.k ≥ T2 w.n := by unfold Tend; omega
      have hact := act_dep_gather _ (vw w sch adv (3 * w.n + 1 + s) i) hEph hne
        (by unfold T2 at hT; omega) (by rw [hτ]; unfold T2; omega)
      obtain ⟨h1, h2, h3, -⟩ := active_step w sch adv hn3 hsync D _ i hok hD
        (by unfold T2 at hT; omega) _ _ hact hEph (by rw [hτ]) rfl
      refine ⟨h1, fun hne' => ⟨?_, fun s' hs' => ?_, ?_⟩⟩
      · rw [h2, hw']; rfl
      · rcases Nat.lt_or_ge s' (s + 1) with hlt | hge
        · exact hnever s' (by omega)
        · rw [show s' = s + 1 by omega]; exact hne'
      · rw [h3]; exact hC

end Deploy


/-- A walker that never reaches `y` has made fewer than `n` moves. -/
theorem progress_lt_of_avoid {n : ℕ} [NeZero n] (edges : ℕ → Option (ZMod n)) (x y : ZMod n)
    (L : ℕ) (h : ∀ s ≤ L, walk edges x s ≠ y) : progress edges x L < n := by
  have hxy : x ≠ y := h 0 (Nat.zero_le _)
  have ho : 0 < (y - x).val := by
    rcases Nat.eq_zero_or_pos (y - x).val with h0 | h0
    · rw [ZMod.val_eq_zero, sub_eq_zero] at h0; exact absurd h0.symm hxy
    · exact h0
  have key : ∀ s ≤ L, progress edges x s < (y - x).val := by
    intro s
    induction s with
    | zero => intro _; simpa [progress] using ho
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 := progress_succ_le edges x s
      have h3 : progress edges x (s + 1) ≠ (y - x).val := by
        intro he
        apply h (s + 1) hs
        rw [walk_eq_add, he, ZMod.natCast_zmod_val]; ring
      omega
  exact (key L le_rfl).trans (ZMod.val_lt _)

section Deploy2

variable (w : UInstance) (sch : USchedule w.k) (adv : UAdversary dyn w.n w.k) [NeZero w.n]

theorem T2_eq (n : ℕ) : T2 n = 3 * n + 1 + 3 * n := by unfold T2; ring

/-- **After gathering**, the agents that have not reached their destination are on one node. -/
theorem gather_end (hn3 : 3 ≤ w.n) (hsync : ∀ t i, sch t i = true) (D : Fin w.k → ZMod w.n)
    (hD0 : ∀ i, DepOK w sch adv D (3 * w.n + 1) i) :
    ∃ x, ∀ i, DepOK w sch adv D (T2 w.n) i ∧ ((cf w sch adv (T2 w.n)).pos i ≠ D i →
      (cf w sch adv (T2 w.n)).pos i = x ∧ (E w sch adv (T2 w.n) i).C = (E w sch adv (3 * w.n + 1) i).C) := by
  have G := gather w sch adv hn3 hsync D hD0
  rw [T2_eq]
  set e₁ : ℕ → Option (ZMod w.n) := fun u => ed w sch adv (3 * w.n + 1 + u) with he₁
  -- an active agent is on its walk, and has made fewer than `n` moves
  have act_walk : ∀ i, (cf w sch adv (3 * w.n + 1 + 3 * w.n)).pos i ≠ D i →
      (cf w sch adv (3 * w.n + 1 + 3 * w.n)).pos i =
        walk e₁ ((cf w sch adv (3 * w.n + 1)).pos i) (3 * w.n) ∧
      progress e₁ ((cf w sch adv (3 * w.n + 1)).pos i) (3 * w.n) < w.n := by
    intro i hi
    obtain ⟨hw', hnever, -⟩ := (G (3 * w.n) le_rfl i).2 hi
    refine ⟨hw', progress_lt_of_avoid _ _ (D i) _ fun s hs => ?_⟩
    have hns := hnever s hs
    rw [← ((G s (by omega) i).2 hns).1]; exact hns
  by_cases hex : ∃ i₀, (cf w sch adv (3 * w.n + 1 + 3 * w.n)).pos i₀ ≠ D i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨(cf w sch adv (3 * w.n + 1 + 3 * w.n)).pos i₀, fun i => ⟨(G _ le_rfl i).1, fun hi =>
      ⟨?_, ((G _ le_rfl i).2 hi).2.2⟩⟩⟩
    obtain ⟨hwi, hpi⟩ := act_walk i hi
    obtain ⟨hw0, -⟩ := act_walk i₀ hi₀
    rw [hwi, hw0]
    exact coalesce_after_three_n (by omega) _ _ _ hpi
  · push Not at hex
    exact ⟨0, fun i => ⟨(G _ le_rfl i).1, fun hi => absurd (hex i) hi⟩⟩

theorem Tsub_le (n k j : ℕ) (hj : j < nSub k) : T2 n + j * n + n ≤ Tend n k := by
  unfold Tend
  have : (j + 1) * n ≤ nSub k * n := Nat.mul_le_mul_right n (by omega)
  rw [add_mul, one_mul] at this; omega

omit [NeZero w.n] in
/-- The side of an agent, read from its frame. -/
theorem fwdOf_eq (t : ℕ) (i : Fin w.k) (x : ZMod w.n) (C : Finset (ZMod w.n)) (Di : ZMod w.n)
    (hC : Cabs w sch adv t i = C) (hx : w.start i + zp (E w sch adv t i).pp = x)
    (hD : w.start i + zp (E w sch adv t i).dst = Di) :
    fwdOf (E w sch adv t i) = decide (rank C x Di < (C.card + 1) / 2) := by
  rw [fwdOf, ← hC, ← hx, ← hD, Cabs, rank_shift,
    Finset.card_image_of_injective _ (add_right_injective _)]

omit [NeZero w.n] in
theorem newC_abs (t : ℕ) (i : Fin w.k) (x : ZMod w.n) (C : Finset (ZMod w.n))
    (hC : Cabs w sch adv t i = C) (hx : w.start i + zp (E w sch adv t i).pp = x) :
    ((newC (E w sch adv t i)).1.image zv).image (w.start i + ·) =
      part C x (fwdOf (E w sch adv t i)) := by
  have hcard : ((E w sch adv t i).C.1.filter fun d =>
      decide (rank ((E w sch adv t i).C.1.image zv) (zp (E w sch adv t i).pp) (zv d) <
        (((E w sch adv t i).C.1.image zv).card + 1) / 2) = fwdOf (E w sch adv t i)).card ≤ w.k :=
    (Finset.card_filter_le _ _).trans (E w sch adv t i).C.2
  have hfi : ((E w sch adv t i).C.1.filter fun d =>
      decide (rank ((E w sch adv t i).C.1.image zv) (zp (E w sch adv t i).pp) (zv d) <
        (((E w sch adv t i).C.1.image zv).card + 1) / 2) = fwdOf (E w sch adv t i)).image zv =
      part ((E w sch adv t i).C.1.image zv) (zp (E w sch adv t i).pp) (fwdOf (E w sch adv t i)) := by
    unfold part; rw [Finset.filter_image]
  rw [newC, mkSeen_val hcard, hfi, ← hC, ← hx, Cabs, part_shift]

/-- **One subphase**: if the active agents are on one node `x` with the candidate set `C`, after
`n` rounds they are again on one node, with half of `C`. -/
theorem subphase (hn3 : 3 ≤ w.n) (hsync : ∀ t i, sch t i = true) (D : Fin w.k → ZMod w.n)
    (j : ℕ) (hj : j < nSub w.k) (x : ZMod w.n) (C : Finset (ZMod w.n))
    (hin : ∀ i, DepOK w sch adv D (T2 w.n + j * w.n) i ∧
      ((cf w sch adv (T2 w.n + j * w.n)).pos i ≠ D i → (cf w sch adv (T2 w.n + j * w.n)).pos i = x ∧
        Cabs w sch adv (T2 w.n + j * w.n) i = C ∧ D i ∈ C)) :
    ∃ x' C', C'.card ≤ (C.card + 1) / 2 ∧ ∀ i, DepOK w sch adv D (T2 w.n + j * w.n + w.n) i ∧
      ((cf w sch adv (T2 w.n + j * w.n + w.n)).pos i ≠ D i →
        (cf w sch adv (T2 w.n + j * w.n + w.n)).pos i = x' ∧
        Cabs w sch adv (T2 w.n + j * w.n + w.n) i = C' ∧ D i ∈ C') := by
  set T := T2 w.n + j * w.n with hT
  set e' : ℕ → Option (ZMod w.n) := fun u => ed w sch adv (T + u) with he'
  set fw : Fin w.k → Bool := fun i => decide (rank C x (D i) < (C.card + 1) / 2) with hfw
  have hTe := Tsub_le w.n w.k j hj
  have inner : ∀ s ≤ w.n, ∀ i, DepOK w sch adv D (T + s) i ∧
      ((cf w sch adv (T + s)).pos i ≠ D i →
        (cf w sch adv (T + s)).pos i = walkD (mvB (fw i)) e' x s ∧
        (∀ s' ≤ s, (cf w sch adv (T + s')).pos i ≠ D i) ∧
        (0 < s → Cabs w sch adv (T + s) i = part C x (fw i) ∧
          (E w sch adv (T + s) i).dir = fw i)) := by
    intro s
    induction s with
    | zero =>
      intro _ i
      refine ⟨(hin i).1, fun hne => ⟨(hin i).2 hne |>.1, fun s' hs' => ?_, fun h => absurd h
        (lt_irrefl 0)⟩⟩
      rw [show s' = 0 by omega]; exact hne
    | succ s ih =>
      intro hs i
      rw [show T + (s + 1) = T + s + 1 by ring]
      obtain ⟨hok, hrest⟩ := ih (by omega) i
      by_cases hD : (cf w sch adv (T + s)).pos i = D i
      · obtain ⟨h1, h2, -⟩ := settled_step w sch adv hsync D _ i hok hD
        exact ⟨h1, fun hne => absurd h2 hne⟩
      obtain ⟨hwk, hnever, hCd⟩ := hrest hD
      obtain ⟨-, hEph, hne, hτ⟩ := active_dep w sch adv D _ i hok hD
      have hτ1 : ¬ Tend w.n w.k ≤ (E w sch adv (T + s) i).τ.val := by rw [hτ]; omega
      have hτ2 : ¬ (E w sch adv (T + s) i).τ.val < T2 w.n := by rw [hτ]; omega
      have hmod : ((E w sch adv (T + s) i).τ.val - T2 w.n) % w.n = s := by
        rw [hτ, hT, show T2 w.n + j * w.n + s - T2 w.n = s + w.n * j by ring_nf; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      -- the tracked position and destination of `i`
      have hdep : (cf w sch adv (T + s)).pos i = w.start i + zp (E w sch adv (T + s) i).pp ∧
          D i = w.start i + zp (E w sch adv (T + s) i).dst := by
        rcases hok with ⟨-, hpD⟩ | ⟨-, -, -, -, hpos, hdst⟩
        · exact absurd hpD hD
        · exact ⟨hpos, hdst⟩
      have hneverT : ∀ s' ≤ s + 1, s' ≤ s → (cf w sch adv (T + s')).pos i ≠ D i :=
        fun s' _ h => hnever s' h
      rcases Nat.eq_zero_or_pos s with hs0 | hs0
      · -- the first round: choose the side
        subst hs0
        have hact := act_dep_start _ (vw w sch adv (T + 0) i) hEph hne hτ1 hτ2 (by rw [hmod])
        obtain ⟨h1, h2, h3, h4⟩ := active_step w sch adv hn3 hsync D _ i hok hD (by omega) _ _
          hact hEph (by rw [hτ]) rfl
        have hx0 : (cf w sch adv (T + 0)).pos i = x := by simpa using ((hin i).2 (by simpa using hD)).1
        have hC0 : Cabs w sch adv (T + 0) i = C := by simpa using ((hin i).2 (by simpa using hD)).2.1
        have hfw : fwdOf (E w sch adv (T + 0) i) = fw i :=
          fwdOf_eq w sch adv _ i x C (D i) hC0 (hdep.1.symm.trans hx0) hdep.2.symm
        refine ⟨h1, fun hne' => ⟨?_, fun s' hs' => ?_, fun _ => ⟨?_, ?_⟩⟩⟩
        · rw [h2, hx0, hfw]; rfl
        · rcases Nat.lt_or_ge s' 1 with hlt | hge
          · rw [show s' = 0 by omega]; exact hD
          · rw [show s' = 0 + 1 by omega]; exact hne'
        · rw [Cabs, h3, ← hfw]
          exact newC_abs w sch adv _ i x C hC0 (hdep.1.symm.trans hx0)
        · rw [h4, hfw]
      · -- a later round: keep the side
        obtain ⟨hC, hdir⟩ := hCd hs0
        have hact := act_dep_mid _ (vw w sch adv (T + s) i) hEph hne hτ1 hτ2 (by rw [hmod]; omega)
        obtain ⟨h1, h2, h3, h4⟩ := active_step w sch adv hn3 hsync D _ i hok hD (by omega) _ _
          hact hEph (by rw [hτ]) rfl
        refine ⟨h1, fun hne' => ⟨?_, fun s' hs' => ?_, fun _ => ⟨?_, ?_⟩⟩⟩
        · rw [h2, hwk, hdir]; rfl
        · rcases Nat.lt_or_ge s' (s + 1) with hlt | hge
          · exact hnever s' (by omega)
          · rw [show s' = s + 1 by omega]; exact hne'
        · rw [Cabs, h3]; exact hC
        · rw [h4]; exact hdir
  -- two active agents are on the same side
  have same : ∀ i i', (cf w sch adv (T + w.n)).pos i ≠ D i →
      (cf w sch adv (T + w.n)).pos i' ≠ D i' → fw i = true → fw i' = false → False := by
    intro i i' hi hi' hfi hfi'
    obtain ⟨-, hnv, -⟩ := (inner w.n le_rfl i).2 hi
    obtain ⟨-, hnv', -⟩ := (inner w.n le_rfl i').2 hi'
    have hDi : D i ∈ C := ((hin i).2 (by simpa using hnv 0 (Nat.zero_le _))).2.2
    have hDi' : D i' ∈ C := ((hin i').2 (by simpa using hnv' 0 (Nat.zero_le _))).2.2
    have hord := part_order C x (D i) (D i') ((mem_part_iff _ _ _ _).mpr ⟨hDi, hfi⟩)
      ((mem_part_iff _ _ _ _).mpr ⟨hDi', hfi'⟩)
    apply split_core e' x _ _ hord (ZMod.val_lt _)
    · intro s hs
      have h1 := hnv s hs
      have h2 := ((inner s hs i).2 h1).1
      rw [hfi] at h2
      rw [ZMod.natCast_zmod_val, show x + (D i - x) = D i by ring]
      rw [show walkD .cw e' x s = walkD (mvB true) e' x s from rfl, ← h2]; exact h1
    · intro s hs
      have h1 := hnv' s hs
      have h2 := ((inner s hs i').2 h1).1
      rw [hfi'] at h2
      rw [ZMod.natCast_zmod_val, show x + (D i' - x) = D i' by ring]
      rw [show walkD .ccw e' x s = walkD (mvB false) e' x s from rfl, ← h2]; exact h1
  by_cases hex : ∃ i₀, (cf w sch adv (T + w.n)).pos i₀ ≠ D i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨walkD (mvB (fw i₀)) e' x w.n, part C x (fw i₀), part_card C x _, fun i =>
      ⟨(inner w.n le_rfl i).1, fun hi => ?_⟩⟩
    have hfeq : fw i = fw i₀ := by
      cases hf : fw i <;> cases hf0 : fw i₀
      · rfl
      · exact (same i₀ i hi₀ hi hf0 hf).elim
      · exact (same i i₀ hi hi₀ hf hf0).elim
      · rfl
    obtain ⟨hwk, hnv, hCd⟩ := (inner w.n le_rfl i).2 hi
    have hDi : D i ∈ C := ((hin i).2 (by simpa using hnv 0 (Nat.zero_le _))).2.2
    refine ⟨by rw [hwk, hfeq], by rw [(hCd (by omega)).1, hfeq], ?_⟩
    rw [← hfeq, mem_part_iff]; exact ⟨hDi, rfl⟩
  · push Not at hex
    exact ⟨x, part C x true, part_card C x _, fun i =>
      ⟨(inner w.n le_rfl i).1, fun hi => absurd (hex i) hi⟩⟩

end Deploy2


/-! ## All subphases, and the end -/

/-- The bound on the number of candidates after `j` subphases. -/
def csz (k : ℕ) : ℕ → ℕ
  | 0 => k
  | j + 1 => (csz k j + 1) / 2

theorem csz_final (k : ℕ) : csz k (nSub k) ≤ 1 :=
  halving_clog (csz k) k le_rfl (fun _ _ => le_rfl)

section Deploy3

variable (w : UInstance) (sch : USchedule w.k) (adv : UAdversary dyn w.n w.k) [NeZero w.n]

/-- **The subphases**: at the start of subphase `j`, the active agents are on one node, with
a common candidate set of at most `csz k j` nodes containing their destinations. -/
theorem phases (hn3 : 3 ≤ w.n) (hsync : ∀ t i, sch t i = true) (D : Fin w.k → ZMod w.n)
    (U : Finset (ZMod w.n)) (hU : U.card ≤ w.k) (hDU : ∀ i, D i ∈ U)
    (hD0 : ∀ i, DepOK w sch adv D (3 * w.n + 1) i) (hC0 : ∀ i, Cabs w sch adv (3 * w.n + 1) i = U) :
    ∀ j ≤ nSub w.k, ∃ x C, C.card ≤ csz w.k j ∧ ∀ i, DepOK w sch adv D (T2 w.n + j * w.n) i ∧
      ((cf w sch adv (T2 w.n + j * w.n)).pos i ≠ D i →
        (cf w sch adv (T2 w.n + j * w.n)).pos i = x ∧
        Cabs w sch adv (T2 w.n + j * w.n) i = C ∧ D i ∈ C) := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨x, hx⟩ := gather_end w sch adv hn3 hsync D hD0
    refine ⟨x, U, hU, fun i => ?_⟩
    simp only [zero_mul, add_zero]
    refine ⟨(hx i).1, fun hi => ⟨((hx i).2 hi).1, ?_, hDU i⟩⟩
    rw [← hC0 i, Cabs, Cabs, ((hx i).2 hi).2]
  | succ j ih =>
    intro hj
    obtain ⟨x, C, hC, hinv⟩ := ih (by omega)
    obtain ⟨x', C', hC', hinv'⟩ := subphase w sch adv hn3 hsync D j (by omega) x C hinv
    refine ⟨x', C', hC'.trans (Nat.div_le_div_right (by omega)), ?_⟩
    rw [show T2 w.n + (j + 1) * w.n = T2 w.n + j * w.n + w.n by ring]
    exact hinv'

/-- **The end**: one round after `Tend`, every agent has halted, all of them but at most one
on their destination. -/
theorem final (hn3 : 3 ≤ w.n) (hk : 1 ≤ w.k) (hsync : ∀ t i, sch t i = true)
    (D : Fin w.k → ZMod w.n) (hDinj : Function.Injective D)
    (U : Finset (ZMod w.n)) (hU : U.card ≤ w.k) (hDU : ∀ i, D i ∈ U)
    (hD0 : ∀ i, DepOK w sch adv D (3 * w.n + 1) i) (hC0 : ∀ i, Cabs w sch adv (3 * w.n + 1) i = U) :
    ∃ i₀ : Fin w.k, ∀ i, (dec w sch adv (Tend w.n w.k + 1) i).ph = .done ∧
      (i ≠ i₀ → (cf w sch adv (Tend w.n w.k + 1)).pos i = D i) := by
  obtain ⟨x, C, hC, hinv⟩ := phases w sch adv hn3 hsync D U hU hDU hD0 hC0 _ le_rfl
  have hC1 : C.card ≤ 1 := hC.trans (csz_final w.k)
  rw [show T2 w.n + nSub w.k * w.n = Tend w.n w.k from rfl] at hinv
  have uniq : ∀ i i', (cf w sch adv (Tend w.n w.k)).pos i ≠ D i →
      (cf w sch adv (Tend w.n w.k)).pos i' ≠ D i' → i = i' := by
    intro i i' hi hi'
    exact hDinj (Finset.card_le_one.mp hC1 _ ((hinv i).2 hi).2.2 _ ((hinv i').2 hi').2.2)
  have each : ∀ i, (dec w sch adv (Tend w.n w.k + 1) i).ph = .done ∧
      ((cf w sch adv (Tend w.n w.k)).pos i = D i →
        (cf w sch adv (Tend w.n w.k + 1)).pos i = D i) := by
    intro i
    by_cases hD : (cf w sch adv (Tend w.n w.k)).pos i = D i
    · obtain ⟨-, h2, h3⟩ := settled_step w sch adv hsync D _ i (hinv i).1 hD
      exact ⟨h3, fun _ => h2⟩
    · obtain ⟨hph, hEph, hne, hτ⟩ := active_dep w sch adv D _ i (hinv i).1 hD
      have hlive : (dec w sch adv (Tend w.n w.k) i).ph ≠ .done := by rw [hph]; decide
      obtain ⟨h1, -, -⟩ := step_live w sch adv _ i (hsync _ i) hlive
      rw [act_dep_end _ _ hEph hne (by rw [hτ])] at h1
      exact ⟨by rw [h1], fun h => absurd h hD⟩
  by_cases hex : ∃ i₀, (cf w sch adv (Tend w.n w.k)).pos i₀ ≠ D i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨i₀, fun i => ⟨(each i).1, fun hne => (each i).2 ?_⟩⟩
    by_contra hD
    exact hne (uniq i i₀ hD hi₀)
  · push Not at hex
    exact ⟨⟨0, hk⟩, fun i => ⟨(each i).1, fun _ => (each i).2 (hex i)⟩⟩

omit [NeZero w.n] in
/-- Once every agent has halted, nothing changes. -/
theorem frozen (t₀ : ℕ) (h : ∀ i, (dec w sch adv t₀ i).ph = .done) :
    ∀ t, t₀ ≤ t → ∀ i, (dec w sch adv t i).ph = .done ∧
      (cf w sch adv t).pos i = (cf w sch adv t₀).pos i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun i => ⟨h i, rfl⟩
  | succ t _ ih =>
    intro i
    obtain ⟨h1, h2, -⟩ := step_frozen w sch adv t i (ih i).1
    exact ⟨h1 ▸ (ih i).1, h2.trans (ih i).2⟩

end Deploy3

/-! ## Correctness and time -/

/-- The time after which the goal holds: `Tend + 1` for at least two agents, `0` for one. -/
def doneTime (n k : ℕ) : ℕ := if 2 ≤ k then Tend n k + 1 else 0

/-- **Correctness**: on every well-formed instance, under the synchronous schedule and every
adversary (at most one missing edge per round), the goal holds from round `doneTime n k` on. -/
theorem dyn_done (ax : UDAxes) (hsync : ax.timing = .sync) (hdir : ax.direction = .undirected)
    (hgoal : ax.goal = .almost) (w : UInstance) (hw : InstanceOk w) (sch : USchedule w.k)
    (adv : UAdversary dyn w.n w.k) (hsch : SchedOk ax sch) :
    ∀ t, doneTime w.n w.k ≤ t → Done ax dyn w (run dyn ax.direction w sch adv t) := by
  obtain ⟨hn3, hk1, hkn, hinj⟩ := hw
  have : NeZero w.n := ⟨by omega⟩
  have hs : ∀ t i, sch t i = true := by
    intro t i; unfold SchedOk at hsch; rw [hsync] at hsch; exact hsch t i
  have hHk := Hs_card w ⟨hn3, hk1, hkn, hinj⟩
  rw [hdir]
  intro t ht
  -- the placement and the uniform set
  have huni : ∀ B : ZMod w.n, UniformSet w.n w.k ((Hs w).image (place (Hs w) B)) := by
    intro B; have := uniformSet_image_place (Hs w) (by omega) (by omega) B; rwa [hHk] at this
  have hPinj : ∀ B : ZMod w.n, Function.Injective (fun j => place (Hs w) B (w.start j)) := by
    intro B a b hab
    exact hinj (place_injOn (Hs w) (by omega) B (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)) hab)
  have hdone : ∀ i, dyn.halted w.n w.k ((cf w sch adv t).st i) = true ↔
      (dec w sch adv t i).ph = .done := by
    intro i; rw [halted_eq]; simp
  by_cases hk2 : 2 ≤ w.k
  · rw [doneTime, ite_eq_left hk2] at ht
    obtain ⟨B, hB⟩ := decided w sch adv ⟨hn3, hk1, hkn, hinj⟩ hk2 hs
    obtain ⟨i₀, hfin⟩ := final w sch adv hn3 hk1 hs _ (hPinj B) _
      (Finset.card_image_le.trans hHk.le)
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (fun i => (hB i).1) (fun i => (hB i).2.2)
    have hfr := frozen w sch adv _ (fun i => (hfin i).1) t ht
    refine ⟨?_, fun i => (hdone i).mpr (hfr i).1⟩
    rw [hgoal]
    refine ⟨i₀, _, huni B, fun i hi => ?_, fun i j hi hj hij => ?_⟩
    · show (cf w sch adv t).pos i ∈ _
      rw [(hfr i).2, (hfin i).2 hi]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · have h1 : (cf w sch adv t).pos i = place (Hs w) B (w.start i) := by
        rw [(hfr i).2, (hfin i).2 hi]
      have h2 : (cf w sch adv t).pos j = place (Hs w) B (w.start j) := by
        rw [(hfr j).2, (hfin j).2 hj]
      exact hPinj B (h1.symm.trans (hij.trans h2))
  · -- one agent: it halts at once
    have hk : w.k = 1 := by omega
    have h0 : ∀ i, (dec w sch adv 0 i).ph = .done := by
      intro i; rw [dec_zero]; simp [initSt, hk2]
    have hfr := frozen w sch adv 0 h0 t (Nat.zero_le _)
    refine ⟨?_, fun i => (hdone i).mpr (hfr i).1⟩
    rw [hgoal]
    refine ⟨⟨0, by omega⟩, _, huni 0, fun i hi => absurd (Fin.ext (by omega)) hi,
      fun i j hi _ _ => absurd (Fin.ext (by omega)) hi⟩

/-- Under `RoundsBy`, at least that many steps have elapsed. -/
theorem le_of_roundsBy {k : ℕ} (hk : 1 ≤ k) (sch : USchedule k) (j t : ℕ)
    (h : RoundsBy sch j t) : j ≤ t := by
  have h1 := cnt_ge_of_roundsBy sch j t h ⟨0, hk⟩
  have h2 : cnt sch ⟨0, hk⟩ t ≤ t := by
    unfold cnt; exact (Finset.card_filter_le _ _).trans (by simp)
  omega

/-- **The time bound**: `doneTime n k` rounds. -/
theorem dyn_timeBound (ax : UDAxes) (hsync : ax.timing = .sync) (hdir : ax.direction = .undirected)
    (hgoal : ax.goal = .almost) (w : UInstance) (hw : InstanceOk w) :
    TimeBound ax dyn w (doneTime w.n w.k) :=
  fun sch adv hsch _ t hR =>
    dyn_done ax hsync hdir hgoal w hw sch adv hsch t (le_of_roundsBy hw.2.1 sch _ t hR)

/-- **The algorithm solves almost uniform deployment.** -/
theorem dyn_solves (ax : UDAxes) (hsync : ax.timing = .sync) (hdir : ax.direction = .undirected)
    (hgoal : ax.goal = .almost) (w : UInstance) (hw : InstanceOk w) : USolves ax dyn w :=
  ⟨hw, fun sch adv hsch _ => ⟨_, dyn_done ax hsync hdir hgoal w hw sch adv hsch _ le_rfl⟩⟩

theorem dyn_instanceTime_le (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (hgoal : ax.goal = .almost) (w : UInstance)
    (hw : InstanceOk w) : instanceTime ax dyn w ≤ doneTime w.n w.k := by
  classical
  have hex : ∃ T, TimeBound ax dyn w T := ⟨_, dyn_timeBound ax hsync hdir hgoal w hw⟩
  unfold instanceTime
  rw [dite_eq_left hex]
  exact Nat.find_min' hex (dyn_timeBound ax hsync hdir hgoal w hw)

/-- `doneTime n k ≤ 8 n log₂ k + 2`: the time is `O(n log k)`. -/
theorem doneTime_le (n k : ℕ) : doneTime n k ≤ 8 * (n * Nat.log2 k) + 2 := by
  unfold doneTime
  split_ifs with hk
  · have hL : 1 ≤ Nat.log 2 k := Nat.log_pos one_lt_two (by omega)
    have hc : nSub k ≤ Nat.log 2 k + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two k).le
    rw [Nat.log2_eq_log_two]
    unfold Tend T2
    have : nSub k * n ≤ (Nat.log 2 k + 1) * n := Nat.mul_le_mul_right n hc
    nlinarith
  · omega


/-! ## The claim over the assembled models -/

/-- **Theorem 4 of [Shibata2022Almost]**, over every assembled model with synchronous timing,
undirected rings and the almost uniform goal: `dyn`, with memory `O(k log n)` and time at most
`C f + C` whenever `n log₂ k = O(f)` on the instances. -/
theorem dyn_claim_assembled (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (hgoal : ax.goal = .almost) (g : UDGoal)
    (f : UInstance → ℕ) (hf : ∀ w, InstanceOk w → w.n * Nat.log2 w.k ≤ f w) :
    Claim (assemble ax g) .finite .finite (.bigO fun w => w.k * Nat.log2 w.n) (.bigO f) := by
  classical
  refine ⟨dyn, trivial, trivial, ⟨13, fun w => ?_⟩, ⟨⟨8, fun w => ?_⟩, fun w hw =>
    ⟨_, dyn_timeBound ax hsync hdir hgoal w hw⟩⟩, ⟨Solver.lbInstance 0, Solver.lbInstance_ok 0⟩,
    fun w hw => dyn_solves ax hsync hdir hgoal w hw⟩
  · show (if InstanceOk w then Nat.clog 2 (dyn.states w.n w.k) else 0) ≤ _
    split_ifs with hw
    · exact dyn_bits_le _ _ hw.1 hw.2.1 hw.2.2.1
    · omega
  · show (if InstanceOk w then instanceTime ax dyn w else 0) ≤ _
    split_ifs with hw
    · have h1 := dyn_instanceTime_le ax hsync hdir hgoal w hw
      have h2 := doneTime_le w.n w.k
      have h3 := hf w hw
      nlinarith
    · omega

theorem log2_le_self' (k : ℕ) : Nat.log2 k ≤ k := by
  rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 k

end MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver
