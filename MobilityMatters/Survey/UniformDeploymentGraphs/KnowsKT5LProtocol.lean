module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.DynamicRingAlmost
public import MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], selection phase: the learner protocol (hub task #3436 split)

Algorithm 3 of [Shibata2022Almost] (p. 13) on top of any gathered-phase protocol `G`
(`KnowsKT5Gathered.GProto`, Algorithms 4-6). Synchronous 1-interval connected ring with
chirality, strong multiplicity (`View.agents`), tokens on the homes, blocked bit.

* **Walk** (`ph = 0`): every round the agent absorbs its last clockwise move (`wAbs`: if not
  blocked, `m + 1`, and the token of the new node is counted in `cm` (mod `k`) and its offset
  `m + 1` appended to `L` while `L` has fewer than `k` entries), then
  - if it sees all `k` agents on its node, it stays and switches to the gathered phase:
    `gSt (τ + 1) m cm (G.init k cm m) 0 0 0` (rank = tokens met mod `k`);
  - else if it knows `n` (`knownN k L`, the `k`-th offset, its own home again) and `τ ≥ 3n`,
    it decides from its tour as `dyn` does (`decideOf`: base `chooseBase`, rank `rank`) and
    stays, done;
  - else it moves clockwise.
* **Gathered** (`ph = 1`): it absorbs its last move in `zc` / `zcc`; if `G.out` gives `n'` and
  `Tsw C n' ≤ τ + 1` it stays, done with `(n', (m + zc - zcc) mod n', m, rk)`; else it runs
  one step of `G`.
* **Done** (`ph = 2`): it stays. `lOut` reads `(n, δ, β, ρ)` off a done state.

States are `LSt` records encoded in `ℕ` (`Encodable`, `dec_enc`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithm 3 (own variant on top of `G`) | `lStepS`, `lAlg`, `lOut`, `Tsw` | DEFINED |
| encoding | `dec_enc`, `enc_injective`, `wSt_zero` | PROVED |
| token record: the `k`-th token is the home, the record is the token set | `tok_known`, `tok_unknown` | PROVED |
| distinct ranks (tokens met mod `k`) at a common node | `tok_rank_inj` | PROVED (via `arc_iff`: the rank is the number of homes on the arc `(home, x]`) |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Places
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSelection
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered

/-- **The state of an agent.** `ph`: `0` walk, `1` gathered (running `G`), `2` done. `τ`: the
round. `m`: clockwise moves made in the walk. `cm`: tokens met mod `k`. `L`: the offsets of the
first `k` tokens met after leaving the home. `pend`: the last move (`0` stay, `1` clockwise,
`2` counter-clockwise), absorbed in the next round with the blocked bit. `gs`: the state of
`G`. `rk`: the rank. `zc`, `zcc`: successful clockwise / counter-clockwise moves of `G`.
`on`, `oδ`, `oβ`, `oρ`: the read-out of a done agent. -/
structure LSt where
  ph : ℕ
  τ : ℕ
  m : ℕ
  cm : ℕ
  L : List ℕ
  pend : ℕ
  gs : ℕ
  rk : ℕ
  zc : ℕ
  zcc : ℕ
  on : ℕ
  oδ : ℕ
  oβ : ℕ
  oρ : ℕ

/-- States as tuples. -/
abbrev LTup : Type := ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The 14-tuple of a state (`L` stays a list), the shape that `Encodable` codes. -/
def LSt.toTup (s : LSt) : LTup :=
  (s.ph, s.τ, s.m, s.cm, s.L, s.pend, s.gs, s.rk, s.zc, s.zcc, s.on, s.oδ, s.oβ, s.oρ)

/-- The state of a tuple: `LSt.dec` applies it to the decoded tuple, and `dec_enc` shows that this recovers the state that was encoded. -/
def LSt.ofTup (p : LTup) : LSt :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- States encoded in `ℕ`. -/
def LSt.enc (s : LSt) : ℕ := Encodable.encode s.toTup

/-- Decode a code into a state: `LSt.ofTup` of the tuple that `Encodable.decode` returns, with the all-zero tuple (the state `lInit`) as the default. -/
def LSt.dec (a : ℕ) : LSt :=
  LSt.ofTup ((Encodable.decode (α := LTup) a).getD (0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0))

/-- **The code round-trips** (`LSt.dec s.enc = s`): the `ℕ` an agent carries in `Conf n k ℕ` is its `LSt`, so `lStepS` and `lOut` decode the stored state and read back the record they wrote (`KnowsKT5LSep`, `KnowsKT5LFinal`). -/
theorem dec_enc (s : LSt) : LSt.dec s.enc = s := by
  cases s
  simp only [LSt.dec, LSt.enc, Encodable.encodek, Option.getD_some, LSt.toTup, LSt.ofTup]

/-- Distinct states have distinct codes (`dec_enc` on both), so a state is recoverable from its code. -/
theorem enc_injective : Function.Injective LSt.enc := fun a b h => by
  rw [← dec_enc a, ← dec_enc b, h]

/-- The code of a move. -/
def mvCode : Move → ℕ
  | .stay => 0
  | .cw => 1
  | .ccw => 2

/-- The offsets `d ∈ [1, p]` (clockwise from `h`) whose node carries a token. -/
def tokOffs (n : ℕ) (H : Finset (ZMod n)) (h : ZMod n) (p : ℕ) : List ℕ :=
  ((List.range p).map (· + 1)).filter fun d => decide (h + (d : ZMod n) ∈ H)

/-- **The walk-phase state** at round `t` of an agent with home `h` that made `p` clockwise
moves in rounds `0 .. t - 2` (its move of round `t - 1` is pending). -/
def wSt (n k : ℕ) (H : Finset (ZMod n)) (h : ZMod n) (t p : ℕ) : LSt :=
  ⟨0, t, p, (tokOffs n H h p).length % k, (tokOffs n H h p).take k, if t = 0 then 0 else 1,
    0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The ring size learned from the recorded offsets: the `k`-th offset (`0`: not yet). -/
def knownN (k : ℕ) (L : List ℕ) : ℕ := if L.length = k then L.getLastD 0 else 0

/-- The recorded offsets as nodes relative to the home. -/
def Lset (n : ℕ) (L : List ℕ) : Finset (ZMod n) := (L.map fun d : ℕ => (d : ZMod n)).toFinset

/-- A done state with the read-out `(n, δ, β, ρ)`. -/
def doneSt (n δ β ρ : ℕ) : LSt := ⟨2, 0, 0, 0, [], 0, 0, 0, 0, 0, n, δ, β, ρ⟩

/-- **The decision after the tour** (as `DynamicSolver.decision` with `cntv ≠ k`): the base and
the rank from the token set relative to the home. -/
noncomputable def decideOf (n' : ℕ) (L : List ℕ) (m : ℕ) : LSt :=
  doneSt n' (m % n') (chooseBase (Lset n' L)).val (rank (Lset n' L) (chooseBase (Lset n' L)) 0)

/-- A gathered-phase state. -/
def gSt (τ m rk gs zc zcc pend : ℕ) : LSt := ⟨1, τ, m, 0, [], pend, gs, rk, zc, zcc, 0, 0, 0, 0⟩

/-- Absorb the pending clockwise move of the walk (and record the token of the new node). -/
def wAbs (k : ℕ) (s : LSt) (v : View) : LSt :=
  if s.pend = 1 ∧ v.blocked = false then
    { s with
        m := s.m + 1
        pend := 0
        cm := if v.token = true then (s.cm + 1) % k else s.cm
        L := if v.token = true ∧ s.L.length < k then s.L ++ [s.m + 1] else s.L }
  else { s with pend := 0 }

/-- The switch round (from `n`). -/
def Tsw (C n : ℕ) : ℕ := 3 * n + C * n ^ 2 + C + 2

/-- One step of `G` in the gathered phase, the last move absorbed in `zc`, `zcc`. -/
def gNext (G : GProto) (k : ℕ) (s : LSt) (zc zcc : ℕ) (v : View) : LSt × Move :=
  (gSt (s.τ + 1) s.m s.rk (G.step k s.gs v).1 zc zcc (mvCode (G.step k s.gs v).2),
    (G.step k s.gs v).2)

/-- **The program** (Algorithm 3 of [Shibata2022Almost] with `G` for Algorithms 4-6). -/
noncomputable def lStepS (G : GProto) (C k : ℕ) (s : LSt) (v : View) : LSt × Move :=
  match s.ph with
  | 0 =>
    if v.agents = k then
      (gSt (s.τ + 1) (wAbs k s v).m (wAbs k s v).cm
        (G.init k (wAbs k s v).cm (wAbs k s v).m) 0 0 0, .stay)
    else if knownN k (wAbs k s v).L ≠ 0 ∧ 3 * knownN k (wAbs k s v).L ≤ s.τ then
      (decideOf (knownN k (wAbs k s v).L) (wAbs k s v).L (wAbs k s v).m, .stay)
    else ({ wAbs k s v with τ := s.τ + 1, pend := 1 }, .cw)
  | 1 =>
    match G.out k s.gs with
    | some n' =>
      if Tsw C n' ≤ s.τ + 1 then
        (doneSt n' ((s.m + (if s.pend = 1 ∧ v.blocked = false then s.zc + 1 else s.zc) +
          (if s.pend = 2 ∧ v.blocked = false then s.zcc + 1 else s.zcc) * (n' - 1)) % n')
          s.m s.rk, .stay)
      else gNext G k s (if s.pend = 1 ∧ v.blocked = false then s.zc + 1 else s.zc)
        (if s.pend = 2 ∧ v.blocked = false then s.zcc + 1 else s.zcc) v
    | none => gNext G k s (if s.pend = 1 ∧ v.blocked = false then s.zc + 1 else s.zc)
        (if s.pend = 2 ∧ v.blocked = false then s.zcc + 1 else s.zcc) v
  | _ => (s, .stay)

/-- The initial state. -/
def lInit : LSt := ⟨0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- **The algorithm**: it never halts. -/
noncomputable def lAlg (G : GProto) (C : ℕ) : KAlgorithm :=
  ⟨fun _ => lInit.enc, fun _ _ => false,
    fun k s v => ((lStepS G C k (LSt.dec s) v).1.enc, (lStepS G C k (LSt.dec s) v).2)⟩

/-- **The read-out** `(n, δ, β, ρ)` of a done agent. -/
def lOut (_k s : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if (LSt.dec s).ph = 2 then
    some ((LSt.dec s).on, (LSt.dec s).oδ, (LSt.dec s).oβ, (LSt.dec s).oρ)
  else none

/-- The walk-phase state at round `0` before any move (`p = 0`) is the initial state `lInit`: no offset is recorded yet, hence `cm = 0` and `L = []`, and the round-`0` move is a stay. -/
theorem wSt_zero (n k : ℕ) (H : Finset (ZMod n)) (h : ZMod n) : wSt n k H h 0 0 = lInit := by
  simp [wSt, lInit, tokOffs]

/-- The synchronous run (the direction of `axes_dynamic_ring_almost` is `undirected`). -/
noncomputable abbrev rN (G : GProto) (C : ℕ) (w : UInstance) (sch : USchedule w.k)
    (adv : KAdversary w.n w.k) (t : ℕ) : Conf w.n w.k ℕ :=
  runN (lAlg G C) .undirected w sch adv t

/-- The missing edge of step `t` of the run. -/
noncomputable def edN (G : GProto) (C : ℕ) (w : UInstance) (sch : USchedule w.k)
    (adv : KAdversary w.n w.k) : ℕ → Option (ZMod w.n) :=
  fun t => adv t (rN G C w sch adv t)

/-- All agents on one node. -/
def Gath {n k : ℕ} (c : Conf n k ℕ) : Prop := ∀ i j, c.pos i = c.pos j

/-- The token set. -/
def HsN (w : UInstance) : Finset (ZMod w.n) := Finset.univ.image w.start

/-- The rank of agent `i` after `p` clockwise moves: tokens met mod `k`. -/
def rkOf (w : UInstance) (i : Fin w.k) (p : ℕ) : ℕ :=
  (tokOffs w.n (HsN w) (w.start i) p).length % w.k

/-! ### Helpers for the token record -/

/-- The record grows by one step: `tokOffs` at `p + 1` is `tokOffs` at `p`, with `p + 1` appended iff the node reached at distance `p + 1` (that is `h + (p + 1)`) carries a token. -/
theorem tokOffs_succ (n : ℕ) (H : Finset (ZMod n)) (h : ZMod n) (p : ℕ) :
    tokOffs n H h (p + 1) = tokOffs n H h p ++
      (if h + ((p + 1 : ℕ) : ZMod n) ∈ H then [p + 1] else []) := by
  unfold tokOffs
  rw [List.range_succ, List.map_append, List.filter_append]
  congr 1
  by_cases hm : h + ((p + 1 : ℕ) : ZMod n) ∈ H
  · simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, hm,
      decide_true, ite_true]
  · simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, hm,
      decide_false, ite_false, Bool.false_eq_true]

/-- The length form of `tokOffs_succ`: the number of recorded offsets grows by `1` exactly when the node reached at distance `p + 1` is a home. -/
theorem tokOffs_length_succ (n : ℕ) (H : Finset (ZMod n)) (h : ZMod n) (p : ℕ) :
    (tokOffs n H h (p + 1)).length =
      (tokOffs n H h p).length + if h + ((p + 1 : ℕ) : ZMod n) ∈ H then 1 else 0 := by
  rw [tokOffs_succ]
  split_ifs <;> simp

/-- A recorded offset: `d ∈ tokOffs n H h p` iff `1 ≤ d ≤ p` and the node `h + d` carries a token, so the offsets are the positions of the tokens on the arc `(h, h + p]`. -/
theorem mem_tokOffs (n : ℕ) (H : Finset (ZMod n)) (h : ZMod n) (p d : ℕ) :
    d ∈ tokOffs n H h p ↔ (1 ≤ d ∧ d ≤ p) ∧ h + (d : ZMod n) ∈ H := by
  unfold tokOffs
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hm⟩
    exact ⟨⟨by omega, by omega⟩, hm⟩
  · rintro ⟨⟨h1, h2⟩, hm⟩
    exact ⟨⟨d - 1, by omega, by omega⟩, hm⟩

/-- The record is a prefix of every later one: for each `j` there is a list `B` with `tokOffs` at `q + j` equal to `tokOffs` at `q` followed by `B`. -/
theorem tokOffs_prefix (n : ℕ) (H : Finset (ZMod n)) (h : ZMod n) (q : ℕ) :
    ∀ j, ∃ B, tokOffs n H h (q + j) = tokOffs n H h q ++ B
  | 0 => ⟨[], by simp⟩
  | j + 1 => by
    obtain ⟨B, hB⟩ := tokOffs_prefix n H h q j
    exact ⟨B ++ _, by rw [← add_assoc, tokOffs_succ, hB, List.append_assoc]⟩

/-- The tokens on the arc `(h, h + p]` (offsets `1 .. p`). -/
def cntArc (n : ℕ) (H : Finset (ZMod n)) (h : ZMod n) (p : ℕ) : ℕ :=
  (H.filter fun y => 1 ≤ (y - h).val ∧ (y - h).val ≤ p).card

/-- The arc count grows by one when the next node is a home, for an arc that does not wrap (`p + 1 < n`, and `n ≠ 0` through `[NeZero n]`). -/
theorem cntArc_succ {n : ℕ} [NeZero n] (H : Finset (ZMod n)) (h : ZMod n) (p : ℕ)
    (hp : p + 1 < n) :
    cntArc n H h (p + 1) = cntArc n H h p + if h + ((p + 1 : ℕ) : ZMod n) ∈ H then 1 else 0 := by
  have key : ∀ y : ZMod n,
      (if 1 ≤ (y - h).val ∧ (y - h).val ≤ p + 1 then 1 else 0) =
        (if 1 ≤ (y - h).val ∧ (y - h).val ≤ p then 1 else 0) +
          (if y = h + ((p + 1 : ℕ) : ZMod n) then 1 else 0) := by
    intro y
    have e : y = h + ((p + 1 : ℕ) : ZMod n) ↔ (y - h).val = p + 1 := by
      constructor
      · rintro rfl
        rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hp]
      · intro hv
        have : y - h = ((p + 1 : ℕ) : ZMod n) := by rw [← ZMod.natCast_zmod_val (y - h), hv]
        rw [← this]
        ring
    simp only [e]
    split_ifs <;> omega
  unfold cntArc
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_congr rfl (fun y _ => key y),
    Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- Within one lap (`p < n`, so `n ≠ 0`) the offsets and the tokens on the arc `(h, h + p]` are in bijection and the number of recorded offsets is `cntArc n H h p`. -/
theorem tokLen_small {n : ℕ} [NeZero n] (H : Finset (ZMod n)) (h : ZMod n) :
    ∀ p, p < n → (tokOffs n H h p).length = cntArc n H h p
  | 0, _ => by
    simp only [tokOffs, List.range_zero, List.map_nil, List.filter_nil, List.length_nil, cntArc]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _
    omega
  | p + 1, hp => by
    rw [tokOffs_length_succ, cntArc_succ H h p hp, tokLen_small H h p (by omega)]

/-- The arc `(h, h + p]` leaves the home out, so for a home `h` (`hh`) it holds fewer tokens than the whole token set: `cntArc n H h p < H.card`. -/
theorem cntArc_lt {n : ℕ} [NeZero n] (H : Finset (ZMod n)) (h : ZMod n) (hh : h ∈ H) (p : ℕ) :
    cntArc n H h p < H.card := by
  unfold cntArc
  have hsub : (H.filter fun y => 1 ≤ (y - h).val ∧ (y - h).val ≤ p) ⊆ H.erase h := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_erase]
    refine ⟨?_, hy.1⟩
    rintro rfl
    have := hy.2.1
    simp at this
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hh] at h2
  have : 1 ≤ H.card := Finset.card_pos.mpr ⟨h, hh⟩
  omega

/-- The full arc `(h, h + n - 1]` holds every token but the home: `cntArc n H h (n - 1) = H.card - 1` for a home `h` (`hh`). -/
theorem cntArc_full {n : ℕ} [NeZero n] (H : Finset (ZMod n)) (h : ZMod n) (hh : h ∈ H) :
    cntArc n H h (n - 1) = H.card - 1 := by
  unfold cntArc
  rw [← Finset.card_erase_of_mem hh]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase]
  have := ZMod.val_lt (y - h)
  constructor
  · rintro ⟨hy, h1, -⟩
    refine ⟨?_, hy⟩
    rintro rfl
    simp at h1
  · rintro ⟨hy, hyH⟩
    have : (y - h).val ≠ 0 := by rw [ne_eq, ZMod.val_eq_zero, sub_eq_zero]; exact hy
    exact ⟨hyH, by omega, by omega⟩

/-- The first lap closes: at `p = n` the offsets are those at `p = n - 1` with `n` appended, because the home `h` is a token (`hh`). -/
theorem tokOffs_n {n : ℕ} [NeZero n] (H : Finset (ZMod n)) (h : ZMod n) (hh : h ∈ H) :
    tokOffs n H h n = tokOffs n H h (n - 1) ++ [n] := by
  have hn : 1 ≤ n := NeZero.pos n
  have e := tokOffs_succ n H h (n - 1)
  rw [Nat.sub_add_cancel hn, ZMod.natCast_self, add_zero, if_pos hh] at e
  exact e

/-- One lap meets every token once: `(tokOffs n H h n).length = H.card` for a home `h` (`hh`). -/
theorem tokLen_n {n : ℕ} [NeZero n] (H : Finset (ZMod n)) (h : ZMod n) (hh : h ∈ H) :
    (tokOffs n H h n).length = H.card := by
  have hn : 1 ≤ n := NeZero.pos n
  rw [tokOffs_n H h hh, List.length_append, tokLen_small H h (n - 1) (by omega),
    cntArc_full H h hh]
  have : 1 ≤ H.card := Finset.card_pos.mpr ⟨h, hh⟩
  simp only [List.length_singleton]
  omega

/-- Each further lap adds the whole token set: the number of recorded offsets at `p + n` is the number at `p` plus `H.card` (`hh`: the home is a token). -/
theorem tokLen_add_n {n : ℕ} [NeZero n] (H : Finset (ZMod n)) (h : ZMod n) (hh : h ∈ H) :
    ∀ p, (tokOffs n H h (p + n)).length = (tokOffs n H h p).length + H.card
  | 0 => by
    rw [zero_add, tokLen_n H h hh]
    simp [tokOffs]
  | p + 1 => by
    have e := tokOffs_length_succ n H h (p + n)
    rw [show p + n + 1 = p + 1 + n by omega] at e
    have hc : ((p + 1 + n : ℕ) : ZMod n) = ((p + 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [hc] at e
    rw [e, tokLen_add_n H h hh p, tokOffs_length_succ n H h p]
    omega

/-- `q` laps add `q * H.card` offsets: the number at `r + q * n` is the number at `r` plus `q * H.card`. With `tokLen_small` it reduces the `mod k` rank of `tok_rank_inj` to the arc count `cntArc`. -/
theorem tokLen_mul {n : ℕ} [NeZero n] (H : Finset (ZMod n)) (h : ZMod n) (hh : h ∈ H) (r : ℕ) :
    ∀ q, (tokOffs n H h (r + q * n)).length = (tokOffs n H h r).length + q * H.card
  | 0 => by simp
  | q + 1 => by
    rw [show r + (q + 1) * n = r + q * n + n by ring, tokLen_add_n H h hh,
      tokLen_mul H h hh r q]
    ring

/-- `y` lies on the arc `(a, x]` iff it is clockwise-closer to `x` than `a`. -/
theorem arc_iff {n : ℕ} [NeZero n] (x y a : ZMod n) :
    (1 ≤ (y - a).val ∧ (y - a).val ≤ (x - a).val) ↔ (x - y).val < (x - a).val := by
  have e : x - a = (x - y) + (y - a) := by ring
  rw [e, ZMod.val_add]
  have hu := ZMod.val_lt (x - y)
  have hv := ZMod.val_lt (y - a)
  rcases Nat.lt_or_ge ((x - y).val + (y - a).val) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

/-- More tokens are closer to `x` than `b` than closer than `a`, when `a` is a token (`ha`) strictly closer to `x` than `b`: the `b`-filter contains the `a`-filter and `a`. The strict increase behind the distinct ranks of `tok_rank_inj`. -/
theorem card_closer_lt {n : ℕ} [NeZero n] (H : Finset (ZMod n)) (x a b : ZMod n) (ha : a ∈ H)
    (hlt : (x - a).val < (x - b).val) :
    (H.filter fun y => (x - y).val < (x - a).val).card <
      (H.filter fun y => (x - y).val < (x - b).val).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (fun y hy => ?_)).mpr ⟨a, ?_, ?_⟩
  · rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.trans hlt⟩
  · rw [Finset.mem_filter]
    exact ⟨ha, hlt⟩
  · rw [Finset.mem_filter]
    intro hc
    have := hc.2
    omega

/-- **The token record when the ring is toured** (`p ≥ n`): the learned size is `n` and the
recorded offsets are the token set relative to the home. -/
theorem tok_known {n k : ℕ} (H : Finset (ZMod n)) (h : ZMod n) (hn : 3 ≤ n) (hH : H.card = k)
    (hh : h ∈ H) (p : ℕ) (hp : n ≤ p) :
    knownN k ((tokOffs n H h p).take k) = n ∧ Lset n ((tokOffs n H h p).take k) = rot h H := by
  have : NeZero n := ⟨by omega⟩
  subst hH
  have hlen := tokLen_n H h hh
  obtain ⟨B, hB⟩ := tokOffs_prefix n H h n (p - n)
  rw [Nat.add_sub_cancel' hp] at hB
  have htake : (tokOffs n H h p).take H.card = tokOffs n H h n := by
    rw [hB, ← hlen, List.take_left]
  rw [htake]
  refine ⟨?_, ?_⟩
  · unfold knownN
    rw [if_pos hlen, tokOffs_n H h hh]
    simp
  · ext z
    simp only [Lset, rot, List.mem_toFinset, List.mem_map, Finset.mem_image, mem_tokOffs]
    constructor
    · rintro ⟨d, ⟨-, hd⟩, rfl⟩
      exact ⟨_, hd, by ring⟩
    · rintro ⟨y, hy, rfl⟩
      by_cases hv : (y - h).val = 0
      · rw [ZMod.val_eq_zero, sub_eq_zero] at hv
        subst hv
        exact ⟨n, ⟨⟨by omega, le_rfl⟩, by rwa [ZMod.natCast_self, add_zero]⟩,
          by rw [ZMod.natCast_self, sub_self]⟩
      · exact ⟨(y - h).val, ⟨⟨by omega, (ZMod.val_lt _).le⟩,
          by rw [ZMod.natCast_zmod_val]; simpa using hy⟩, ZMod.natCast_zmod_val _⟩

/-- **Before the tour** (`p < n`) nothing is learned. -/
theorem tok_unknown {n k : ℕ} (H : Finset (ZMod n)) (h : ZMod n) (hn : 3 ≤ n) (hH : H.card = k)
    (hh : h ∈ H) (p : ℕ) (hp : p < n) : knownN k ((tokOffs n H h p).take k) = 0 := by
  have : NeZero n := ⟨by omega⟩
  subst hH
  have hl := tokLen_small H h p hp
  have hlt := cntArc_lt H h hh p
  unfold knownN
  rw [if_neg (by rw [List.length_take]; omega)]

/-- **Distinct ranks**: agents with distinct homes that reach the same node `x` by clockwise
walks have met distinct numbers of tokens mod `k` (the homes on the arc from the home to `x`). -/
theorem tok_rank_inj {n k : ℕ} (hn : 3 ≤ n) (home : Fin k → ZMod n)
    (hinj : Function.Injective home) (x : ZMod n) (p : Fin k → ℕ)
    (hp : ∀ i, home i + (p i : ZMod n) = x) :
    Function.Injective fun i => (tokOffs n (Finset.univ.image home) (home i) (p i)).length % k := by
  have : NeZero n := ⟨by omega⟩
  set H := Finset.univ.image home with hHdef
  have hcard : H.card = k := by
    rw [hHdef, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ i, home i ∈ H := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hr : ∀ i, (tokOffs n H (home i) (p i)).length % k =
      cntArc n H (home i) (x - home i).val := by
    intro i
    have e := tokLen_mul H (home i) (hmem i) (p i % n) (p i / n)
    rw [Nat.mod_add_div' (p i) n, tokLen_small H (home i) _ (Nat.mod_lt _ (by omega))] at e
    have hv : (x - home i).val = p i % n := by
      rw [← hp i, add_sub_cancel_left, ZMod.val_natCast]
    have hlt := cntArc_lt H (home i) (hmem i) (p i % n)
    rw [e, hv, hcard, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hcard ▸ hlt)]
  have hS : ∀ a : ZMod n, cntArc n H a (x - a).val =
      (H.filter fun y => (x - y).val < (x - a).val).card := by
    intro a
    unfold cntArc
    rw [Finset.filter_congr fun y _ => arc_iff x y a]
  intro i j hij
  simp only at hij
  rw [hr i, hr j, hS, hS] at hij
  by_contra hne
  have hd : (x - home i).val ≠ (x - home j).val := fun he =>
    hne (hinj (sub_right_inj.mp (ZMod.val_injective n he)))
  rcases Nat.lt_or_gt_of_ne hd with hlt | hlt
  · have := card_closer_lt H x (home i) (home j) (hmem i) hlt
    omega
  · have := card_closer_lt H x (home j) (home i) (hmem j) hlt
    omega

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol
