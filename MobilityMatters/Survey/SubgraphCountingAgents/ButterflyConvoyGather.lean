module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyRule
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCounting

@[expose] public section

/-!
# The convoy: gather at the root (hub task #2427 split)

Rounds `5 .. 7 + 4(n-1)` of `convoyRule`: the walker follows `tourX` (`euler_tour`), every resident joins when the walker leaves its node upward, at the stop every agent stores `bval` (= `bflyPairs`) and the state `midS`, with bounded registers.

| source | Lean name | status |
|---|---|---|
| The convoy: gather at the root | `gather_phase` | PROVED |

Proof (hub task #2489): the closed form of the run. Step `s ≤ 2(n-1)` of the tour has a think
round `5 + 2s` and a move round `6 + 2s`. At both, the walker is at `(tourX s).1` (threshold
`lo = (tourX s).2`, counter `cnt = s`), an agent whose home was left upward before step `s`
(`leftB`) is a member (role `1`) at the walker's node, every other agent is a resident (role `0`)
at home, and `first = FF` (the first visit plus one once the tour has visited the home). In the
think round the walker's provider is the resident of its node (none at the root; `not_left_here`
from `euler_tour`), so the walker stores `pendCode (tourMv (tourX s))` (`provInfo_eq`,
`tourMv_code`, `think_rt`); a resident at the walker's node records `first` (`think_ne`). In the
move round walker and members move together and the resident joins on an up move (`move_rt`,
`move_ne`). At the stop all agents are at the root and store `bval = bflyPairs` (`stop_ok`).
Registers: every field is below `2^B` with `B = 4(2 log₂ n + 4)(D + 1)` (`code_lt`, `mask_lt`,
`pend_le`, `tourX_lo`, `FF_le`, `bfly_le`), so `size ≤ 512 B` (`enc_lt`).
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyGather

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyRule

/-! ## Generic facts -/

/-- If `f` vanishes on every element of the finite set `S` other than `a0`, then the supremum of `f` over `S` is `f a0` when `a0 ∈ S` and `0` otherwise. -/
theorem sup_single {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (a0 : ι)
    (h : ∀ a ∈ S, a ≠ a0 → f a = 0) : S.sup f = if a0 ∈ S then f a0 else 0 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    by_cases hae : a = a0
    · subst hae; simp [ha]
    · simp [h a ha hae]
  · split_ifs with h0
    · exact Finset.le_sup h0
    · exact Nat.zero_le _

/-- The supremum of `g` over the lights of the robots sharing the node of `i` (excluding `i`), as a multiset `tCoLights P L i`, equals the supremum of `g (L a)` over the filtered robots `a ≠ i` with `P a = P i`. -/
theorem sup_coLights {n k : ℕ} {α : Type*} (P : Fin k → Fin n) (L : Fin k → α) (i : Fin k)
    (g : α → ℕ) : ((tCoLights P L i).map g).sup =
      (Finset.univ.filter fun a => a ≠ i ∧ P a = P i).sup fun a => g (L a) := by
  rw [Finset.sup_def, tCoLights, Multiset.map_map]; rfl

/-- The sum of `g` over the multiset `tCoLights P L i` equals the sum of `g (L a)` over the robots `a ≠ i` with `P a = P i` (the other robots at the node of `i`). -/
theorem sum_coLights {n k : ℕ} {α : Type*} (P : Fin k → Fin n) (L : Fin k → α) (i : Fin k)
    (g : α → ℕ) : ((tCoLights P L i).map g).sum =
      ∑ a ∈ Finset.univ.filter (fun a => a ≠ i ∧ P a = P i), g (L a) := by
  rw [Finset.sum_eq_multiset_sum, tCoLights, Multiset.map_map]; rfl

/-- For `0 < D`, a light built by `mkC hD label s` whose state is at stage `5` is processed by `convoyRule` exactly as the tour step `tourStep D hD rev label others s` (stage-5 gather behaviour), for any `deg` and any co-located lights `others`. -/
theorem rule_mkC {D : ℕ} (hD : 0 < D) (deg : ℕ) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h5 : s.stage = 5) :
    convoyRule D deg rev (mkC hD label s) others = tourStep D hD rev label others s := by
  have hl : (mkC hD label s).label = label := rfl
  simp only [convoyRule, dif_pos hD, stOf_mkC, hl, h5]
  rw [if_neg (by omega)]
  simp [convoyStep, h5]

/-- Replacing the label of a light `l` by `x` leaves `l` unchanged when `l.label = x` already. -/
theorem relabel {D : ℕ} (l : TMem 1 D) (x : Option ℕ) (h : l.label = x) :
    { l with label := x } = l := by
  subst h; rfl

/-- The register of the light `mkC hD l x` is the encoding `enc x` of the state `x` (by definition). -/
theorem mkC_reg {D : ℕ} (hD : 0 < D) (l : Option ℕ) (x : CS) : (mkC hD l x).reg = enc x := rfl

/-- The code of a pending move is never `0`, for every `TMove` (`0` is reserved for "no pending move"). -/
theorem pendCode_ne (m : TMove) : pendCode m ≠ 0 := by
  cases m <;> simp [pendCode]

/-- Register bound: if each of the ten fields of the state `x` (`stage`, `code`, `mask`, `back`, `role`, `first`, `cnt`, `pend`, `lo`, `res`) is below `2 ^ B`, then its encoding `enc x` is below `2 ^ (512 * B)`, since `enc` is nine nested `Nat.pair`s. -/
theorem enc_lt {B : ℕ} (x : CS) (h1 : x.stage < 2 ^ B) (h2 : x.code < 2 ^ B)
    (h3 : x.mask < 2 ^ B) (h4 : x.back < 2 ^ B) (h5 : x.role < 2 ^ B) (h6 : x.first < 2 ^ B)
    (h7 : x.cnt < 2 ^ B) (h8 : x.pend < 2 ^ B) (h9 : x.lo < 2 ^ B) (h10 : x.res < 2 ^ B) :
    enc x < 2 ^ (512 * B) := by
  have up : ∀ {a m m' : ℕ}, a < 2 ^ m → m ≤ m' → a < 2 ^ m' :=
    fun ha hm => lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hm)
  have P : ∀ {a b m : ℕ}, a < 2 ^ B → b < 2 ^ m → B ≤ m → Nat.pair a b < 2 ^ (2 * m) :=
    fun ha hb hm => pair_lt_two_pow (up ha hm) hb
  unfold enc
  have q1 := P h9 h10 le_rfl
  have q2 := P h8 q1 (by omega)
  have q3 := P h7 q2 (by omega)
  have q4 := P h6 q3 (by omega)
  have q5 := P h5 q4 (by omega)
  have q6 := P h4 q5 (by omega)
  have q7 := P h3 q6 (by omega)
  have q8 := P h2 q7 (by omega)
  have q9 := P h1 q8 (by omega)
  exact up q9 (by omega)

/-! ## The closed form of the gather -/




open Classical in
/-- The home of `i` was left upward by the walker before step `s` (`i` is a member). -/
def leftB (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) (i : Fin k) : Prop :=
  ∃ s' < s, (tourX w e par hD rt s').1 = e i ∧
    ∃ q, tourMv w e par (tourX w e par hD rt s') = .up q

open Classical in
/-- The home of `i` was visited before step `s`. -/
def visB (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) (i : Fin k) : Prop := ∃ s' < s, (tourX w e par hD rt s').1 = e i

open Classical in
/-- The recorded first visit (plus one) before step `s`. -/
noncomputable def FF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) (i : Fin k) : ℕ :=
  if visB w e par hD rt s i then firstVisit w e par hD rt (e i) + 1 else 0

open Classical in
/-- The position at step `s`. -/
noncomputable def gpos (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) (i : Fin k) : Fin w.n :=
  if i = rt ∨ leftB w e par hD rt s i then (tourX w e par hD rt s).1 else e i

open Classical in
/-- The state at the think round (`mv = false`) or the move round (`mv = true`) of step `s`. -/
noncomputable def gst (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code : Fin k → ℕ) (s : ℕ) (mv : Bool) (i : Fin k) : CS :=
  if i = rt then
    ⟨5, code i, ∑ c ∈ childPorts w e par (e i), 2 ^ c, 0, 2, 0, s,
      if mv then pendCode (tourMv w e par (tourX w e par hD rt s)) else 0,
      (tourX w e par hD rt s).2, 0⟩
  else
    ⟨5, code i, ∑ c ∈ childPorts w e par (e i), 2 ^ c, 0,
      if leftB w e par hD rt s i then 1 else 0,
      FF w e par hD rt (if mv then s + 1 else s) i, 0, 0, 0, 0⟩

open Classical in
/-- The light at step `s`. -/
noncomputable def Lc (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code lab : Fin k → ℕ) (s : ℕ) (mv : Bool) (i : Fin k) : TMem 1 w.D :=
  mkC hD (some (lab i)) (gst w e par hD rt code s mv i)

open Classical in
/-- The register of the closed-form light `Lc` at tour step `s` in the think round (`mv = false`) or move round (`mv = true`) is the encoding `enc` of its state `gst`. This follows by definition of `Lc` as `mkC hD (some (lab i)) (gst ...)` and of the register of `mkC`. -/
theorem Lc_reg (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code lab : Fin k → ℕ) (s : ℕ) (mv : Bool) (i : Fin k) :
    (Lc w e par hD rt code lab s mv i).reg = enc (gst w e par hD rt code s mv i) := by
  unfold Lc; exact mkC_reg hD _ _

open Classical in
/-- The closed-form state of the walker `rt` at tour step `s`: stage `5`, its given `code`, the child-port mask of its home `e rt`, role `2`, counter `cnt = s`, pending code `pendCode (tourMv ...)` in the move round (`mv = true`) and `0` in the think round, threshold `lo` taken from `tourX`, and all other fields `0`. This is the `i = rt` branch of `gst`. -/
theorem gst_rt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code : Fin k → ℕ) (s : ℕ) (mv : Bool) :
    gst w e par hD rt code s mv rt =
      ⟨5, code rt, ∑ c ∈ childPorts w e par (e rt), 2 ^ c, 0, 2, 0, s,
        if mv then pendCode (tourMv w e par (tourX w e par hD rt s)) else 0,
        (tourX w e par hD rt s).2, 0⟩ := by
  unfold gst; rw [if_pos rfl]

open Classical in
/-- For a non-walker `i` (`hi : i ≠ rt`), the closed-form state at tour step `s`: stage `5`, its given `code`, the child-port mask of its home `e i`, role `1` if its home was left upward before step `s` (`leftB`) and `0` otherwise, first-visit record `FF` evaluated at `s + 1` in the move round and at `s` in the think round, and all remaining fields `0`. This is the non-`rt` branch of `gst`. -/
theorem gst_ne (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code : Fin k → ℕ) (s : ℕ) (mv : Bool) (i : Fin k) (hi : i ≠ rt) :
    gst w e par hD rt code s mv i =
      ⟨5, code i, ∑ c ∈ childPorts w e par (e i), 2 ^ c, 0,
        if leftB w e par hD rt s i then 1 else 0,
        FF w e par hD rt (if mv then s + 1 else s) i, 0, 0, 0, 0⟩ := by
  unfold gst; rw [if_neg hi]

open Classical in
/-- The walker `rt` is at the current tour position `(tourX w e par hD rt s).1` at step `s`, by the `i = rt` branch of `gpos`. -/
theorem gpos_rt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) : gpos w e par hD rt s rt = (tourX w e par hD rt s).1 := by
  unfold gpos; rw [if_pos (Or.inl rfl)]

open Classical in
/-- If the home of `i` was left upward before step `s` (`h : leftB ... s i`), then `i` is a convoy member and is at the current tour position `(tourX w e par hD rt s).1`, by the `leftB` branch of `gpos`. -/
theorem gpos_left (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) {s : ℕ} {i : Fin k} (h : leftB w e par hD rt s i) :
    gpos w e par hD rt s i = (tourX w e par hD rt s).1 := by
  unfold gpos; rw [if_pos (Or.inr h)]

open Classical in
/-- A non-walker `i` (`hi : i ≠ rt`) whose home has not been left upward before step `s` (`h : ¬ leftB ... s i`) is still a resident at its home `e i`, by the remaining branch of `gpos`. -/
theorem gpos_res (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) {s : ℕ} {i : Fin k} (hi : i ≠ rt) (h : ¬ leftB w e par hD rt s i) :
    gpos w e par hD rt s i = e i := by
  unfold gpos; rw [if_neg (by tauto)]

open Classical in
/-- The Euler tour starts at the root home `e rt` with threshold `lo = 0`: `tourX w e par hD rt 0 = (e rt, 0)`, by definition of `tourX` as iteration of `tourNext` from `(e rt, 0)`. -/
theorem tourX_zero (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) : tourX w e par hD rt 0 = (e rt, 0) := rfl

open Classical in
/-- One more tour step applies `tourNext` once: `tourX w e par hD rt (s + 1) = tourNext w e par hD (tourX w e par hD rt s)`, by the iterate definition of `tourX`. -/
theorem tourX_succ (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) :
    tourX w e par hD rt (s + 1) = tourNext w e par hD (tourX w e par hD rt s) := by
  unfold tourX; exact Function.iterate_succ_apply' _ _ _

open Classical in
/-- If the move at the current tour position is down along port `c` (`h : tourMv ... = .down c`), the next tour position is the neighbour reached through port `pt hD c` from the current node, with threshold reset to `0`. -/
theorem tourX_down (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) {s c : ℕ} (h : tourMv w e par (tourX w e par hD rt s) = .down c) :
    tourX w e par hD rt (s + 1) = (w.G.nbr (tourX w e par hD rt s).1 (pt hD c), 0) := by
  rw [tourX_succ]; unfold tourNext; rw [h]

open Classical in
/-- If the move at the current tour position is up along port `q` (`h : tourMv ... = .up q`), the next tour position is the neighbour reached through port `pt hD q` from the current node, with threshold set to the reverse port of that edge plus one. -/
theorem tourX_up (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) {s q : ℕ} (h : tourMv w e par (tourX w e par hD rt s) = .up q) :
    tourX w e par hD rt (s + 1) = (w.G.nbr (tourX w e par hD rt s).1 (pt hD q),
      (w.G.rev (tourX w e par hD rt s).1 (pt hD q)).val + 1) := by
  rw [tourX_succ]; unfold tourNext; rw [h]

open Classical in
/-- The threshold component `(tourX w e par hD rt s).2` of every tour position is at most `w.D`: it starts at `0` and `tourNext` either resets it to `0` (down move) or sets it to a reverse port, a `Fin w.D` value, plus one. -/
theorem tourX_lo (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) : (tourX w e par hD rt s).2 ≤ w.D := by
  induction s with
  | zero => simp [tourX_zero]
  | succ s ih =>
    rw [tourX_succ]; unfold tourNext
    split
    · exact Nat.zero_le _
    · exact (w.G.rev _ _).isLt
    · exact ih

open Classical in
/-- Every port `c` occurring in `childPorts w e par v` is a valid port of the instance, `c < w.D`: membership in `childPorts` comes from a child of `v` whose parent port is a `Fin w.D` value. -/
theorem childPorts_lt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) {v : Fin w.n} {c : ℕ} (hc : c ∈ childPorts w e par v) : c < w.D := by
  simp only [childPorts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hc
  obtain ⟨j, hj⟩ := hc
  rcases hpj : par j with _ | q
  · simp [hpj] at hj
  · simp only [hpj] at hj
    split_ifs at hj
    · rw [Finset.mem_singleton] at hj; rw [hj]; exact Fin.isLt _
    · simp at hj

open Classical in
/-- The child-port mask of `v` is below `2 ^ w.D`: every `c ∈ childPorts w e par v` satisfies `c < w.D` (`childPorts_lt`), so the sum `∑ c ∈ childPorts w e par v, 2 ^ c` is a geometric sum over distinct ports below `w.D`. -/
theorem mask_lt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (v : Fin w.n) : ∑ c ∈ childPorts w e par v, 2 ^ c < 2 ^ w.D :=
  Nat.geomSum_lt le_rfl (fun _ hc => childPorts_lt w e par hc)

open Classical in
/-- The pending-move code at any tour state `x` is at most `2 * w.D + 1`: `tourMv w e par x` is `.stop` (code `1`), `.down c` with `c ∈ childPorts w e par x.1` hence `c < w.D` (code `2 * c + 2`), or `.up q` with `q` a parent port of `x.1` hence `q < w.D` (code `2 * q + 3`). -/
theorem pend_le (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (x : Fin w.n × ℕ) : pendCode (tourMv w e par x) ≤ 2 * w.D + 1 := by
  unfold tourMv tourMove
  rcases hn : nextChild (childPorts w e par x.1) x.2 with _ | c
  · dsimp only
    rcases hp : parN w e par x.1 with _ | q
    · simp [pendCode]
    · dsimp only
      have : q < w.D := by
        rcases hq : par (e.symm x.1) with _ | a
        · simp [parN, hq] at hp
        · simp [parN, hq] at hp; rw [← hp]; exact a.isLt
      simp only [pendCode]; omega
  · dsimp only
    have := childPorts_lt w e par (nextChild_some hn).1
    simp only [pendCode]; omega

open Classical in
/-- Extending the horizon from `s` to `s + 1`: `leftB` at `s + 1` holds exactly when the home `e i` was already left upward before step `s`, or the tour is at `e i` at step `s` and the move there is `.up q` for some `q` — the new witness `s' = s` in the definition of `leftB`. -/
theorem leftB_succ (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) (i : Fin k) : leftB w e par hD rt (s + 1) i ↔
    leftB w e par hD rt s i ∨ ((tourX w e par hD rt s).1 = e i ∧
      ∃ q, tourMv w e par (tourX w e par hD rt s) = .up q) := by
  constructor
  · rintro ⟨s', hs', h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with h | rfl
    · exact .inl ⟨s', h, h1, h2⟩
    · exact .inr ⟨h1, h2⟩
  · rintro (⟨s', hs', h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨s', by omega, h1, h2⟩
    · exact ⟨s, by omega, h1, h2⟩

open Classical in
/-- Extending the horizon from `s` to `s + 1`: `visB` at `s + 1` holds exactly when the home `e i` was already visited before step `s`, or the tour is at `e i` at step `s` — the new witness `s' = s` in the definition of `visB`. -/
theorem visB_succ (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) (i : Fin k) : visB w e par hD rt (s + 1) i ↔
    visB w e par hD rt s i ∨ (tourX w e par hD rt s).1 = e i := by
  constructor
  · rintro ⟨s', hs', h1⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with h | rfl
    · exact .inl ⟨s', h, h1⟩
    · exact .inr h1
  · rintro (⟨s', hs', h1⟩ | h1)
    · exact ⟨s', by omega, h1⟩
    · exact ⟨s, by omega, h1⟩

open Classical in
/-- Leaving upward implies visiting: a `leftB` witness `s' < s` with `(tourX w e par hD rt s').1 = e i` is already a `visB` witness, dropping the `.up` condition on `tourMv`. -/
theorem leftB_vis (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) {s : ℕ} {i : Fin k} (h : leftB w e par hD rt s i) : visB w e par hD rt s i :=
  let ⟨s', hs, h1, _⟩ := h; ⟨s', hs, h1⟩

open Classical in
/-- No home was left upward before step `0`: `leftB` requires a witness `s' < 0`, which does not exist. -/
theorem leftB_zero (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (i : Fin k) : ¬ leftB w e par hD rt 0 i :=
  fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)

open Classical in
/-- No home was visited before step `0`: `visB` requires a witness `s' < 0`, which does not exist. -/
theorem visB_zero (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (i : Fin k) : ¬ visB w e par hD rt 0 i :=
  fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)

open Classical in
/-- The root `rt` (with `hrt : par rt = none`) is never left upward: a `leftB` witness would give a tour state at `e rt` with an `.up` move, which `mv_ne_up_of_root` excludes at the root. -/
theorem leftB_rt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (hrt : par rt = none) (s : ℕ) : ¬ leftB w e par hD rt s rt := by
  rintro ⟨s', -, h1, q, hq⟩
  exact mv_ne_up_of_root w e par _ (by rw [h1, parN_e, hrt]; rfl) q hq

open Classical in
/-- The home of `j` has not been left upward before step `s` when `h` says the tour is currently at `e j` and `hE4` says that no earlier visit to the current tour node made an `.up` move: any `leftB` witness `s' < s` would be such an earlier visit, contradicting `hE4`. -/
theorem not_left_here (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k)
    (hE4 : ∀ s s' q, s' < s → (tourX w e par hD rt s').1 = (tourX w e par hD rt s).1 →
      tourMv w e par (tourX w e par hD rt s') ≠ .up q)
    {s : ℕ} {j : Fin k} (h : (tourX w e par hD rt s).1 = e j) : ¬ leftB w e par hD rt s j := by
  rintro ⟨s', hs', h1, q, hq⟩
  exact hE4 s s' q hs' (h1.trans h.symm) hq

open Classical in
/-- If the tour is at `v` at step `s` (`hs`), then the first visit `firstVisit w e par hD rt v` is at most `s`: `hs` witnesses the existence used in the definition of `firstVisit`, and `Nat.find` is minimal among witnesses. -/
theorem firstVisit_le (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) {v : Fin w.n} {s : ℕ} (hs : (tourX w e par hD rt s).1 = v) :
    firstVisit w e par hD rt v ≤ s := by
  unfold firstVisit
  rw [dif_pos ⟨s, hs⟩]
  exact Nat.find_min' _ hs

open Classical in
/-- If the tour is at `v` at step `s` (`hs`) and at no earlier step (`hmin`), then `s` is the first visit: `firstVisit_le` gives `firstVisit … ≤ s`, and `hmin` excludes `firstVisit … < s` via the visit at `firstVisit`. -/
theorem firstVisit_eq (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) {v : Fin w.n} {s : ℕ} (hs : (tourX w e par hD rt s).1 = v)
    (hmin : ∀ s' < s, (tourX w e par hD rt s').1 ≠ v) : firstVisit w e par hD rt v = s := by
  apply le_antisymm (firstVisit_le w e par hD rt hs)
  by_contra hlt'
  have hlt : firstVisit w e par hD rt v < s := Nat.lt_of_not_le hlt'
  have hex : ∃ s, (tourX w e par hD rt s).1 = v := ⟨s, hs⟩
  have hspec : (tourX w e par hD rt (firstVisit w e par hD rt v)).1 = v := by
    unfold firstVisit; rw [dif_pos hex]; exact Nat.find_spec hex
  exact hmin _ hlt hspec

open Classical in
/-- The recorded first visit `FF` at `s + 1`: it becomes `s + 1` exactly when the tour first reaches `e i` at step `s` (the tour is at `e i` and `FF … s i = 0`, i.e. no visit before `s`); otherwise it keeps the value `FF … s i` (already recorded, or still `0`). -/
theorem FF_succ (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) (i : Fin k) : FF w e par hD rt (s + 1) i =
    if (tourX w e par hD rt s).1 = e i ∧ FF w e par hD rt s i = 0 then s + 1
    else FF w e par hD rt s i := by
  by_cases hv : visB w e par hD rt s i
  · have hv' : visB w e par hD rt (s + 1) i := (visB_succ w e par hD rt s i).2 (.inl hv)
    simp only [FF, if_pos hv, if_pos hv']
    simp
  · by_cases hx : (tourX w e par hD rt s).1 = e i
    · have hv' : visB w e par hD rt (s + 1) i := (visB_succ w e par hD rt s i).2 (.inr hx)
      have hfv : firstVisit w e par hD rt (e i) = s :=
        firstVisit_eq w e par hD rt hx (fun s' hs' h => hv ⟨s', hs', h⟩)
      simp only [FF, if_pos hv', if_neg hv, hfv, hx, and_self, if_true]
    · have hv' : ¬ visB w e par hD rt (s + 1) i :=
        fun h => ((visB_succ w e par hD rt s i).1 h).elim hv hx
      simp only [FF, if_neg hv', if_neg hv, hx, false_and, if_false]

open Classical in
theorem FF_le (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) {N : ℕ} (hvis : ∀ v, firstVisit w e par hD rt v ≤ N) (s : ℕ) (i : Fin k) :
    FF w e par hD rt s i ≤ N + 1 := by
  unfold FF; split_ifs
  · have := hvis (e i); omega
  · omega

/-! ## One round -/

open Classical in
theorem walkInfo_eq (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code lab : Fin k → ℕ) (s : ℕ) (mv : Bool) (i : Fin k) (hi : i ≠ rt) :
    walkInfo (tCoLights (gpos w e par hD rt s) (Lc w e par hD rt code lab s mv) i) =
      if gpos w e par hD rt s i = (tourX w e par hD rt s).1 then
        Nat.pair (if mv then pendCode (tourMv w e par (tourX w e par hD rt s)) else 0) s + 1
      else 0 := by
  unfold walkInfo
  rw [sup_coLights, sup_single _ _ rt]
  · have hrt' := gpos_rt w e par hD rt s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Lc, stOf_mkC, gst_rt, hrt',
      ↓reduceIte]
    by_cases h : gpos w e par hD rt s i = (tourX w e par hD rt s).1
    · rw [if_pos ⟨Ne.symm hi, h.symm⟩, if_pos h]
    · rw [if_neg (fun hh => h hh.2.symm), if_neg h]
  · intro a _ ha
    simp only [Lc, stOf_mkC, gst_ne w e par hD rt code s mv a ha]
    by_cases hl : leftB w e par hD rt s a <;> simp [hl]

open Classical in
theorem provInfo_eq (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k)
    (hE4 : ∀ s s' q, s' < s → (tourX w e par hD rt s').1 = (tourX w e par hD rt s).1 →
      tourMv w e par (tourX w e par hD rt s') ≠ .up q)
    (code lab : Fin k → ℕ) (s : ℕ) :
    provInfo 5 s (tCoLights (gpos w e par hD rt s) (Lc w e par hD rt code lab s false) rt) =
      if (tourX w e par hD rt s).1 = e rt then 0 else
        Nat.pair (∑ c ∈ childPorts w e par (e (e.symm (tourX w e par hD rt s).1)), 2 ^ c)
          (Nat.unpair (Nat.unpair (code (e.symm (tourX w e par hD rt s).1))).1).1 + 1 := by
  unfold provInfo
  rw [sup_coLights, sup_single _ _ (e.symm (tourX w e par hD rt s).1)]
  · by_cases hv : (tourX w e par hD rt s).1 = e rt
    · have hj : e.symm (tourX w e par hD rt s).1 = rt := by rw [hv, Equiv.symm_apply_apply]
      rw [if_pos hv, hj, if_neg (by simp)]
    · have hj : e (e.symm (tourX w e par hD rt s).1) = (tourX w e par hD rt s).1 :=
        e.apply_symm_apply _
      rw [if_neg hv]
      generalize e.symm (tourX w e par hD rt s).1 = j at hj ⊢
      have hjr : j ≠ rt := fun h => hv (by rw [← hj, h])
      have hnl : ¬ leftB w e par hD rt s j := not_left_here w e par hD rt hE4 hj.symm
      have hmem : j ∈ Finset.univ.filter
          (fun a => a ≠ rt ∧ gpos w e par hD rt s a = gpos w e par hD rt s rt) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hjr, by rw [gpos_res w e par hD rt hjr hnl, gpos_rt, hj]⟩
      rw [if_pos hmem]
      simp [Lc, stOf_mkC, gst_ne w e par hD rt code s false j hjr, isProv, hnl]
  · intro a ha hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    by_cases hl : leftB w e par hD rt s a
    · simp [Lc, stOf_mkC, gst_ne w e par hD rt code s false a ha.1, isProv, hl]
    · exfalso
      rw [gpos_res w e par hD rt ha.1 hl, gpos_rt] at ha
      exact hne (by rw [← ha.2, Equiv.symm_apply_apply])

open Classical in
theorem tourMv_code (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (lab : Fin k → ℕ) (side : Fin k → Bool) (x : Fin w.n × ℕ) :
    tourMove (maskSet (∑ c ∈ childPorts w e par (e (e.symm x.1)), 2 ^ c))
      (if (Nat.unpair (Nat.unpair (codeF w e lab par side (e.symm x.1))).1).1 = 0 then none
       else some ((Nat.unpair (Nat.unpair (codeF w e lab par side (e.symm x.1))).1).1 - 1))
      x.2 = tourMv w e par x := by
  unfold tourMv
  rw [maskSet_sum, Equiv.apply_symm_apply]
  congr 1
  simp only [codeF, Nat.unpair_pair, sideCode, parN]
  rcases par (e.symm x.1) with _ | q <;> simp

open Classical in
theorem gst_code (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code : Fin k → ℕ) (s : ℕ) (mv : Bool) (a : Fin k) :
    (gst w e par hD rt code s mv a).code = code a := by
  unfold gst; split_ifs <;> rfl

open Classical in
theorem nbrOfCode_codeF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (lab : Fin k → ℕ) (side : Fin k → Bool) (a : Fin k) :
    nbrOfCode (codeF w e lab par side a) = neighbourLabels w e lab a := by
  simp [nbrOfCode, codeF, Nat.unpair_pair, ButterflyDiscovery.decodeSet_nbrCode]

open Classical in
theorem think_rt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k)
    (hE4 : ∀ s s' q, s' < s → (tourX w e par hD rt s').1 = (tourX w e par hD rt s).1 →
      tourMv w e par (tourX w e par hD rt s') ≠ .up q)
    (lab : Fin k → ℕ) (side : Fin k → Bool) (s deg : ℕ) (rev : Fin w.D → Fin w.D) :
    convoyRule w.D deg rev (Lc w e par hD rt (codeF w e lab par side) lab s false rt)
        (tCoLights (gpos w e par hD rt s) (Lc w e par hD rt (codeF w e lab par side) lab s false)
          rt) =
      (Lc w e par hD rt (codeF w e lab par side) lab s true rt, .stay) := by
  have hP := provInfo_eq w e par hD rt hE4 (codeF w e lab par side) lab s
  generalize tCoLights (gpos w e par hD rt s)
    (Lc w e par hD rt (codeF w e lab par side) lab s false) rt = O at hP ⊢
  simp only [Lc, gst_rt]
  rw [rule_mkC hD _ _ _ _ _ rfl]
  simp only [tourStep, ↓reduceIte, Bool.false_eq_true, hP]
  rw [← tourMv_code w e par lab side (tourX w e par hD rt s)]
  by_cases hv : (tourX w e par hD rt s).1 = e rt
  · simp only [hv, ↓reduceIte, Equiv.symm_apply_apply]
  · simp [hv, Nat.unpair_pair]

open Classical in
theorem think_ne (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code lab : Fin k → ℕ) (s deg : ℕ) (rev : Fin w.D → Fin w.D) (i : Fin k)
    (hi : i ≠ rt) :
    convoyRule w.D deg rev (Lc w e par hD rt code lab s false i)
        (tCoLights (gpos w e par hD rt s) (Lc w e par hD rt code lab s false) i) =
      (Lc w e par hD rt code lab s true i, .stay) := by
  have hW := walkInfo_eq w e par hD rt code lab s false i hi
  have hF := FF_succ w e par hD rt s i
  generalize tCoLights (gpos w e par hD rt s) (Lc w e par hD rt code lab s false) i = O at hW ⊢
  simp only [Lc, gst_ne w e par hD rt code s false i hi, gst_ne w e par hD rt code s true i hi]
  rw [rule_mkC hD _ _ _ _ _ rfl]
  by_cases hl : leftB w e par hD rt s i
  · have hv := leftB_vis w e par hD rt hl
    have hF0 : FF w e par hD rt s i ≠ 0 := by simp [FF, hv]
    rw [gpos_left w e par hD rt hl] at hW
    simp [tourStep, hl, hW, hF, hF0]
  · rw [gpos_res w e par hD rt hi hl] at hW
    by_cases hx : e i = (tourX w e par hD rt s).1
    · by_cases h0 : FF w e par hD rt s i = 0
      · simp [tourStep, hl, hW, hF, hx, h0]
      · simp [tourStep, hl, hW, hF, hx, h0]
    · have hx' : (tourX w e par hD rt s).1 ≠ e i := Ne.symm hx
      simp [tourStep, hl, hW, hF, hx, hx']

open Classical in
theorem move_rt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code lab : Fin k → ℕ) (s deg : ℕ)
    (hs : tourMv w e par (tourX w e par hD rt s) ≠ .stop) :
    tStepTo w.G (gpos w e par hD rt s rt)
        (convoyRule w.D deg (w.G.rev (gpos w e par hD rt s rt))
          (Lc w e par hD rt code lab s true rt)
          (tCoLights (gpos w e par hD rt s) (Lc w e par hD rt code lab s true) rt)).2 =
      gpos w e par hD rt (s + 1) rt ∧
    (convoyRule w.D deg (w.G.rev (gpos w e par hD rt s rt)) (Lc w e par hD rt code lab s true rt)
        (tCoLights (gpos w e par hD rt s) (Lc w e par hD rt code lab s true) rt)).1 =
      Lc w e par hD rt code lab (s + 1) false rt := by
  generalize tCoLights (gpos w e par hD rt s) (Lc w e par hD rt code lab s true) rt = O
  simp only [gpos_rt, Lc, gst_rt]
  rw [rule_mkC hD _ _ _ _ _ rfl]
  rcases hm : tourMv w e par (tourX w e par hD rt s) with c | q | _
  · rw [tourX_down w e par hD rt hm]
    simp [tourStep, pendCode_ne, decMove_pendCode, tStepTo]
  · rw [tourX_up w e par hD rt hm]
    simp [tourStep, pendCode_ne, decMove_pendCode, tStepTo]
  · exact absurd hm hs

open Classical in
theorem move_ne (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code lab : Fin k → ℕ) (s deg : ℕ)
    (hs : tourMv w e par (tourX w e par hD rt s) ≠ .stop) (i : Fin k) (hi : i ≠ rt) :
    tStepTo w.G (gpos w e par hD rt s i)
        (convoyRule w.D deg (w.G.rev (gpos w e par hD rt s i))
          (Lc w e par hD rt code lab s true i)
          (tCoLights (gpos w e par hD rt s) (Lc w e par hD rt code lab s true) i)).2 =
      gpos w e par hD rt (s + 1) i ∧
    (convoyRule w.D deg (w.G.rev (gpos w e par hD rt s i)) (Lc w e par hD rt code lab s true i)
        (tCoLights (gpos w e par hD rt s) (Lc w e par hD rt code lab s true) i)).1 =
      Lc w e par hD rt code lab (s + 1) false i := by
  have hW := walkInfo_eq w e par hD rt code lab s true i hi
  have hL := leftB_succ w e par hD rt s i
  generalize tCoLights (gpos w e par hD rt s) (Lc w e par hD rt code lab s true) i = O at hW ⊢
  simp only [Lc, gst_ne w e par hD rt code s true i hi, gst_ne w e par hD rt code (s + 1) false i hi]
  rw [rule_mkC hD _ _ _ _ _ rfl]
  rcases hm : tourMv w e par (tourX w e par hD rt s) with c | q | _
  · simp only [hm] at hW hL
    have hL' : leftB w e par hD rt (s + 1) i ↔ leftB w e par hD rt s i := by simpa using hL
    have hX := tourX_down w e par hD rt hm
    by_cases hl : leftB w e par hD rt s i
    · have hl1 := hL'.2 hl
      rw [gpos_left w e par hD rt hl] at hW ⊢
      rw [gpos_left w e par hD rt hl1, hX]
      simp [tourStep, hl, hl1, hW, pendCode_ne, decMove_pendCode, tStepTo]
    · have hl1 : ¬ leftB w e par hD rt (s + 1) i := fun h => hl (hL'.1 h)
      rw [gpos_res w e par hD rt hi hl] at hW ⊢
      rw [gpos_res w e par hD rt hi hl1]
      by_cases hx : e i = (tourX w e par hD rt s).1
      · simp [tourStep, hl, hl1, hW, hx, pendCode_ne, decMove_pendCode, tStepTo]
      · simp [tourStep, hl, hl1, hW, hx, tStepTo]
  · simp only [hm] at hW hL
    have hX := tourX_up w e par hD rt hm
    by_cases hl : leftB w e par hD rt s i
    · have hl1 := hL.2 (.inl hl)
      rw [gpos_left w e par hD rt hl] at hW ⊢
      rw [gpos_left w e par hD rt hl1, hX]
      simp [tourStep, hl, hl1, hW, pendCode_ne, decMove_pendCode, tStepTo]
    · rw [gpos_res w e par hD rt hi hl] at hW ⊢
      by_cases hx : e i = (tourX w e par hD rt s).1
      · have hl1 : leftB w e par hD rt (s + 1) i := hL.2 (.inr ⟨hx.symm, q, rfl⟩)
        rw [gpos_left w e par hD rt hl1, hX]
        simp [tourStep, hl, hl1, hW, hx, pendCode_ne, decMove_pendCode, tStepTo]
      · have hl1 : ¬ leftB w e par hD rt (s + 1) i := by
          rw [hL]; rintro (h | ⟨h, -⟩)
          · exact hl h
          · exact hx h.symm
        rw [gpos_res w e par hD rt hi hl1]
        simp [tourStep, hl, hl1, hW, hx, tStepTo]
  · exact absurd hm hs

open Classical in
theorem stop_ok (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (hrt : par rt = none) (hpar : ∀ i, i ≠ rt → par i ≠ none)
    (lab : Fin k → ℕ) (side : Fin k → Bool) (N deg : ℕ) (rev : Fin w.D → Fin w.D)
    (hstop : tourMv w e par (tourX w e par hD rt N) = .stop)
    (hv : (tourX w e par hD rt N).1 = e rt)
    (hall : ∀ i, i ≠ rt → leftB w e par hD rt N i) (i : Fin k) :
    convoyRule w.D deg rev (Lc w e par hD rt (codeF w e lab par side) lab N true i)
        (tCoLights (gpos w e par hD rt N) (Lc w e par hD rt (codeF w e lab par side) lab N true)
          i) =
      (mkC hD (some (lab i)) (midS w e par hD rt (codeF w e lab par side) lab i), .stay) := by
  have hpos : ∀ a, gpos w e par hD rt N a = e rt := by
    intro a
    by_cases ha : a = rt
    · rw [ha, gpos_rt, hv]
    · rw [gpos_left w e par hD rt (hall a ha), hv]
  have hfil : (Finset.univ.filter fun a => a ≠ i ∧
      gpos w e par hD rt N a = gpos w e par hD rt N i) = Finset.univ.erase i := by
    ext a; simp [hpos]
  have hb : bval (codeF w e lab par side i) (tCoLights (gpos w e par hD rt N)
      (Lc w e par hD rt (codeF w e lab par side) lab N true) i) = bflyPairs w e lab i := by
    unfold bval
    rw [sum_coLights, hfil]
    unfold bflyPairs
    apply Finset.sum_congr rfl
    intro a _
    simp only [Lc, stOf_mkC, gst_code, nbrOfCode_codeF]
  by_cases hi : i = rt
  · subst hi
    generalize tCoLights (gpos w e par hD i N)
      (Lc w e par hD i (codeF w e lab par side) lab N true) i = O at hb ⊢
    simp only [Lc, gst_rt]
    rw [rule_mkC hD _ _ _ _ _ rfl]
    simp [tourStep, hstop, pendCode_ne, decMove_pendCode, hb, midS, hrt]
  · have hW := walkInfo_eq w e par hD rt (codeF w e lab par side) lab N true i hi
    have hl := hall i hi
    have hvis : visB w e par hD rt (N + 1) i :=
      (visB_succ w e par hD rt N i).2 (.inl (leftB_vis w e par hD rt hl))
    rw [gpos_left w e par hD rt hl] at hW
    generalize tCoLights (gpos w e par hD rt N)
      (Lc w e par hD rt (codeF w e lab par side) lab N true) i = O at hb hW ⊢
    simp only [Lc, gst_ne w e par hD rt (codeF w e lab par side) N true i hi]
    rw [rule_mkC hD _ _ _ _ _ rfl]
    simp [tourStep, hstop, pendCode_ne, decMove_pendCode, hb, hW, hl, midS, hpar i hi, FF, hvis]

open Classical in
theorem code_lt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (lab : Fin k → ℕ) (side : Fin k → Bool) (hlab : ∀ j, lab j < w.n + w.n ^ 2)
    (hinj : Function.Injective lab) (i : Fin k) :
    codeF w e lab par side i < 2 ^ (2 * (2 * ((2 * Nat.log2 w.n + 4) * (w.D + 1)))) := by
  have hW : labWidth (neighbourLabels w e lab i) ≤ 2 * Nat.log2 w.n + 4 := by
    unfold labWidth
    apply Nat.succ_le_succ
    apply Finset.sup_le
    intro x hx
    simp only [neighbourLabels, Finset.mem_image] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact ButterflyDiscovery.size_lab (hlab j)
  have hcard : (neighbourLabels w e lab i).card ≤ w.D :=
    TriangleCounting.labN_card w e lab hD (w.n + w.n ^ 2)
      (fun j => lt_trans (hlab j) Nat.lt_two_pow_self) hinj i
  unfold codeF
  generalize neighbourLabels w e lab i = s at hW hcard
  generalize hWdef : 2 * Nat.log2 w.n + 4 = W at hW ⊢
  have hW4 : 4 ≤ W := by omega
  have hup : ∀ {x m m' : ℕ}, x < 2 ^ m → m ≤ m' → x < 2 ^ m' :=
    fun hx hm => lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hm)
  have hWD : W ≤ W * (w.D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h4D : 4 * (w.D + 1) ≤ W * (w.D + 1) := Nat.mul_le_mul_right _ hW4
  have hpk : labWidth s * (s.card + 1) ≤ W * (w.D + 1) := Nat.mul_le_mul hW (by omega)
  have hpack : packLabels (labWidth s) s < 2 ^ (W * (w.D + 1)) :=
    hup (TriangleDiscovery.pack_lt (labWidth_pos s) s (fun x hx => lt_two_pow_labWidth hx)) hpk
  have hwid : labWidth s < 2 ^ (W * (w.D + 1)) :=
    hup (lt_of_le_of_lt hW Nat.lt_two_pow_self) hWD
  have hcode : nbrCode s < 2 ^ (2 * (W * (w.D + 1))) := by
    unfold nbrCode; exact pair_lt_two_pow hwid hpack
  exact pair_lt_two_pow
    (hup (ButterflyDiscovery.sideCode_lt (par i) (side i)) (by omega)) hcode

open Classical in
theorem bfly_le (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (hD : 0 < w.D) (lab : Fin k → ℕ) (hlab : ∀ j, lab j < w.n + w.n ^ 2)
    (hinj : Function.Injective lab) (i : Fin k) :
    bflyPairs w e lab i ≤ k * (w.D * w.D) := by
  have hc : (neighbourLabels w e lab i).card ≤ w.D :=
    TriangleCounting.labN_card w e lab hD (w.n + w.n ^ 2)
      (fun j => lt_trans (hlab j) Nat.lt_two_pow_self) hinj i
  unfold bflyPairs
  calc ∑ j ∈ Finset.univ.erase i,
        ((neighbourLabels w e lab i ∩ neighbourLabels w e lab j).card).choose 2
      ≤ ∑ j ∈ Finset.univ.erase i, w.D * w.D := by
        apply Finset.sum_le_sum
        intro j _
        have h1 : (neighbourLabels w e lab i ∩ neighbourLabels w e lab j).card ≤ w.D :=
          (Finset.card_le_card Finset.inter_subset_left).trans hc
        generalize (neighbourLabels w e lab i ∩ neighbourLabels w e lab j).card = m at h1
        rw [Nat.choose_two_right]
        calc m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ _
          _ ≤ w.D * w.D := Nat.mul_le_mul h1 (by omega)
    _ = (Finset.univ.erase i).card * (w.D * w.D) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k * (w.D * w.D) := by
        apply Nat.mul_le_mul_right
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega



/-- The gather phase of the convoy (hub task #4639). There is a constant `C` such that for every graph agent instance `w` with `2 ≤ w.n` and every `convoyRule` run `R` of `k` robots started at the homes `e i`, with a side tree `par`, `side` rooted at `rt` (`par rt = none`), if at round `5` every robot is at home with light `mkC hD (some (R.lab i)) (startS ...)`, then (1) at every round `t` from `5` to `7 + 4 (n-1)` each register has `Nat.size ≤ C (D log₂ n) + C`, and (2) at round `7 + 4 (n-1)` every robot is at the root node `e rt` with the light `mkC hD (some (R.lab i)) (midS ...)`, which stores the pair count `bflyPairs` (`bval`). The proof tracks the closed form of the run along the Euler tour (`tourX`) by induction on the tour step, with think and move rounds, with `C = 16384`. -/
theorem gather_phase : ∃ C : ℕ, ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun convoyRule w k)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (e : Fin k ≃ Fin w.n) (hD : 0 < w.D)
    (rt : Fin k), 2 ≤ w.n → (∀ i, R.pos 0 i = e i) → SideTree w e par side → par rt = none →
    (∀ i, R.pos 5 i = e i ∧
      R.lt 5 i = mkC hD (some (R.lab i)) (startS w e par (codeF w e R.lab par side) i)) →
    (∀ t, 5 ≤ t → t ≤ 7 + 4 * (w.n - 1) → ∀ i,
      Nat.size (R.lt t i).reg ≤ C * (w.D * Nat.log2 w.n) + C) ∧
    ∀ i, R.pos (7 + 4 * (w.n - 1)) i = e rt ∧
      R.lt (7 + 4 * (w.n - 1)) i =
        mkC hD (some (R.lab i)) (midS w e par hD rt (codeF w e R.lab par side) R.lab i) := by
  refine ⟨16384, ?_⟩
  intro w k R par side e hD rt hn he htree hrt h5
  obtain ⟨E1, E2, E3, E4, E5⟩ := euler_tour w e par side hD htree rt hrt
  have hpar : ∀ i, i ≠ rt → par i ≠ none := by
    intro i hi hp
    obtain ⟨r0, -, hu⟩ := htree.2
    exact hi ((hu i hp).trans (hu rt hrt).symm)
  have hall : ∀ i, i ≠ rt → leftB w e par hD rt (2 * (w.n - 1)) i := by
    intro i hi
    obtain ⟨s, hs, hx, q, hq⟩ := E5 i hi
    exact ⟨s, hs, hx, q, hq⟩
  have hvis : ∀ v, firstVisit w e par hD rt v ≤ 2 * (w.n - 1) := by
    intro v
    by_cases hv : v = e rt
    · subst hv; exact (firstVisit_le w e par hD rt (s := 0) rfl).trans (Nat.zero_le _)
    · have hi : e.symm v ≠ rt := fun h => hv (by rw [← h, Equiv.apply_symm_apply])
      obtain ⟨s, hs, hx, -⟩ := E5 _ hi
      rw [Equiv.apply_symm_apply] at hx
      exact (firstVisit_le w e par hD rt hx).trans hs.le
  have hstep : ∀ t (P : Fin k → Fin w.n) (L : Fin k → TMem 1 w.D), R.pos t = P → R.lt t = L →
      ∀ i, R.pos (t + 1) i = tStepTo w.G (P i) (convoyRule w.D (w.G.degree (P i))
          (w.G.rev (P i)) (L i) (tCoLights P L i)).2 ∧
        R.lt (t + 1) i = { (convoyRule w.D (w.G.degree (P i)) (w.G.rev (P i)) (L i)
          (tCoLights P L i)).1 with label := (L i).label } := by
    intro t P L hP hL i; subst hP hL; exact R.hstep t i
  have think : ∀ s, R.pos (5 + 2 * s) = gpos w e par hD rt s →
      R.lt (5 + 2 * s) = Lc w e par hD rt (codeF w e R.lab par side) R.lab s false →
      R.pos (6 + 2 * s) = gpos w e par hD rt s ∧
        R.lt (6 + 2 * s) = Lc w e par hD rt (codeF w e R.lab par side) R.lab s true := by
    intro s hP hL
    have H := hstep _ _ _ hP hL
    have hT : ∀ i, convoyRule w.D (w.G.degree (gpos w e par hD rt s i))
        (w.G.rev (gpos w e par hD rt s i))
        (Lc w e par hD rt (codeF w e R.lab par side) R.lab s false i)
        (tCoLights (gpos w e par hD rt s)
          (Lc w e par hD rt (codeF w e R.lab par side) R.lab s false) i) =
        (Lc w e par hD rt (codeF w e R.lab par side) R.lab s true i, .stay) := by
      intro i
      by_cases hi : i = rt
      · subst hi; exact think_rt w e par hD _ E4 R.lab side s _ _
      · exact think_ne w e par hD rt _ R.lab s _ _ i hi
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · rw [show 6 + 2 * s = 5 + 2 * s + 1 by ring, (H i).1, hT]; rfl
    · rw [show 6 + 2 * s = 5 + 2 * s + 1 by ring, (H i).2, hT]; exact relabel _ _ rfl
  have move : ∀ s, s < 2 * (w.n - 1) → R.pos (6 + 2 * s) = gpos w e par hD rt s →
      R.lt (6 + 2 * s) = Lc w e par hD rt (codeF w e R.lab par side) R.lab s true →
      R.pos (5 + 2 * (s + 1)) = gpos w e par hD rt (s + 1) ∧
        R.lt (5 + 2 * (s + 1)) = Lc w e par hD rt (codeF w e R.lab par side) R.lab (s + 1) false := by
    intro s hs hP hL
    have H := hstep _ _ _ hP hL
    have hm := E3 s hs
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · rw [show 5 + 2 * (s + 1) = 6 + 2 * s + 1 by ring, (H i).1]
      by_cases hi : i = rt
      · subst hi; exact (move_rt w e par hD i _ R.lab s _ hm).1
      · exact (move_ne w e par hD rt _ R.lab s _ hm i hi).1
    · rw [show 5 + 2 * (s + 1) = 6 + 2 * s + 1 by ring, (H i).2]
      by_cases hi : i = rt
      · subst hi; rw [(move_rt w e par hD i _ R.lab s _ hm).2]; exact relabel _ _ rfl
      · rw [(move_ne w e par hD rt _ R.lab s _ hm i hi).2]; exact relabel _ _ rfl
  have inv : ∀ s ≤ 2 * (w.n - 1), R.pos (5 + 2 * s) = gpos w e par hD rt s ∧
      R.lt (5 + 2 * s) = Lc w e par hD rt (codeF w e R.lab par side) R.lab s false := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · show R.pos 5 i = _
        rw [(h5 i).1]
        by_cases hi : i = rt
        · rw [hi, gpos_rt, tourX_zero]
        · rw [gpos_res w e par hD rt hi (leftB_zero w e par hD rt i)]
      · show R.lt 5 i = _
        rw [(h5 i).2]
        unfold Lc
        congr 1
        by_cases hi : i = rt
        · rw [hi, gst_rt]; simp [startS, hrt, tourX_zero]
        · rw [gst_ne w e par hD rt _ 0 false i hi]
          simp [startS, hpar i hi, leftB_zero, FF, visB_zero]
    | succ s ih =>
      intro hs
      obtain ⟨hP, hL⟩ := ih (by omega)
      obtain ⟨hP', hL'⟩ := think s hP hL
      exact move s (by omega) hP' hL'
  obtain ⟨hPN, hLN⟩ := inv _ le_rfl
  obtain ⟨hPN', hLN'⟩ := think _ hPN hLN
  have H := hstep _ _ _ hPN' hLN'
  have hfin : ∀ i, R.pos (7 + 4 * (w.n - 1)) i = e rt ∧ R.lt (7 + 4 * (w.n - 1)) i =
      mkC hD (some (R.lab i)) (midS w e par hD rt (codeF w e R.lab par side) R.lab i) := by
    intro i
    have hS := stop_ok w e par hD rt hrt hpar R.lab side (2 * (w.n - 1))
      (w.G.degree (gpos w e par hD rt (2 * (w.n - 1)) i))
      (w.G.rev (gpos w e par hD rt (2 * (w.n - 1)) i)) E2 E1 hall i
    rw [show 7 + 4 * (w.n - 1) = 6 + 2 * (2 * (w.n - 1)) + 1 by omega, (H i).1, (H i).2, hS]
    refine ⟨?_, relabel _ _ rfl⟩
    show gpos w e par hD rt (2 * (w.n - 1)) i = e rt
    by_cases hi : i = rt
    · rw [hi, gpos_rt, E1]
    · rw [gpos_left w e par hD rt (hall i hi), E1]
  refine ⟨?_, hfin⟩
  -- the register bound
  have hlog : 1 ≤ Nat.log2 w.n := by
    have h := (Nat.lt_log2_self (n := w.n))
    rcases Nat.eq_zero_or_pos (Nat.log2 w.n) with h0 | h0
    · rw [h0] at h; omega
    · exact h0
  have hlab : ∀ j, R.lab j < w.n + w.n ^ 2 := fun j => by
    calc R.lab j < k + k ^ 2 := R.hlabk j
      _ = w.n + w.n ^ 2 := by rw [R.hkn]
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (2 * ((2 * Nat.log2 w.n + 4) * (w.D + 1))) := ⟨_, rfl⟩
  have hX1 : w.D + 1 ≤ (2 * Nat.log2 w.n + 4) * (w.D + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hX2 : 2 * Nat.log2 w.n + 4 ≤ (2 * Nat.log2 w.n + 4) * (w.D + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have small : ∀ x, x ≤ B → x < 2 ^ B := fun x hx => lt_of_le_of_lt hx Nat.lt_two_pow_self
  have hup : ∀ {x m : ℕ}, x < 2 ^ m → m ≤ B → x < 2 ^ B :=
    fun hx hm => lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hm)
  have hnL : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  have hBig : ∀ x, x ≤ 2 * (w.n - 1) + 1 → x < 2 ^ B := by
    intro x hx
    have : x < 2 ^ (Nat.log2 w.n + 2) := by rw [pow_succ]; omega
    exact hup this (by omega)
  have hcodeB : ∀ j, codeF w e R.lab par side j < 2 ^ B := fun j => by
    rw [hB]; exact code_lt w e par hD R.lab side hlab R.hlab j
  have hfit : ∀ s ≤ 2 * (w.n - 1), ∀ (mv : Bool) j,
      enc (gst w e par hD rt (codeF w e R.lab par side) s mv j) < 2 ^ (512 * B) := by
    intro s hs mv j
    by_cases hj : j = rt
    · rw [hj, gst_rt]
      apply enc_lt
      all_goals dsimp only
      all_goals first
        | exact small _ (by omega)
        | exact hcodeB _
        | exact hup (mask_lt w e par _) (by omega)
        | exact hBig _ (by omega)
        | exact small _ ((tourX_lo w e par hD rt _).trans (by omega))
        | (split <;> first | exact small _ ((pend_le w e par _).trans (by omega)) | exact small _ (by omega))
    · rw [gst_ne w e par hD rt _ s mv j hj]
      apply enc_lt
      all_goals dsimp only
      all_goals first
        | exact small _ (by omega)
        | exact hcodeB _
        | exact hup (mask_lt w e par _) (by omega)
        | exact hBig _ (FF_le w e par hD rt hvis _ _)
        | (split <;> exact small _ (by omega))
  have hmid : ∀ j, enc (midS w e par hD rt (codeF w e R.lab par side) R.lab j) < 2 ^ (512 * B) := by
    intro j
    have hres : bflyPairs w e R.lab j < 2 ^ B := by
      have h1 := bfly_le w e hD R.lab hlab R.hlab j
      replace h1 : bflyPairs w e R.lab j ≤ w.n * (w.D * w.D) :=
        h1.trans (le_of_eq (by rw [R.hkn]))
      have h2 : w.n * (w.D * w.D) < 2 ^ (Nat.log2 w.n + 1 + (w.D + w.D)) := by
        rw [pow_add 2 (Nat.log2 w.n + 1) (w.D + w.D), pow_add 2 w.D w.D]
        exact Nat.mul_lt_mul'' hnL (Nat.mul_lt_mul'' Nat.lt_two_pow_self Nat.lt_two_pow_self)
      exact hup (lt_of_le_of_lt h1 h2) (by omega)
    unfold midS
    apply enc_lt
    all_goals dsimp only
    all_goals first
      | exact small _ (by omega)
      | exact hcodeB _
      | exact hup (mask_lt w e par _) (by omega)
      | exact hres
      | (split <;> first | exact small _ (by omega) | exact hBig _ (by have := hvis (e j); omega))
  have hfinal : ∀ x, x < 2 ^ (512 * B) →
      Nat.size x ≤ 16384 * (w.D * Nat.log2 w.n) + 16384 := by
    intro x hx
    have := Nat.size_le.mpr hx
    have hexp : (2 * Nat.log2 w.n + 4) * (w.D + 1) =
        2 * (w.D * Nat.log2 w.n) + 2 * Nat.log2 w.n + 4 * w.D + 4 := by ring
    have hDL : w.D ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_right _ hlog
    have hLD : Nat.log2 w.n ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_left _ hD
    omega
  intro t ht5 ht7 i
  apply hfinal
  by_cases htop : t = 7 + 4 * (w.n - 1)
  · rw [htop, (hfin i).2, mkC_reg]; exact hmid i
  · obtain ⟨s, hs | hs⟩ : ∃ s, t = 5 + 2 * s ∨ t = 6 + 2 * s := ⟨(t - 5) / 2, by omega⟩
    · have hsN : s ≤ 2 * (w.n - 1) := by omega
      rw [hs, (inv s hsN).2, Lc_reg]; exact hfit s hsN false i
    · have hsN : s ≤ 2 * (w.n - 1) := by omega
      rw [hs, (think s (inv s hsN).1 (inv s hsN).2).2, Lc_reg]; exact hfit s hsN true i


end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyGather
