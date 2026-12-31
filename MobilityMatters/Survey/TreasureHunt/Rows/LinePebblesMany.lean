module

public import MobilityMatters.Survey.TreasureHunt.LinePebblesModel
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Treasure hunt on the line with `k ≥ 4` pebbles: Theorem 7 of [Dobrev2026Pebbles] (hub task #6471)

| Source | Lean name | Status |
|---|---|---|
| [Dobrev2026Pebbles] Thm 7 (p. 268), `4 ≤ k ≤ 10`: `W/d = O(d^{1/(k-2)})` | `thm7Small_holds` | PROVED |
| [Dobrev2026Pebbles] Thm 7 (p. 268), `k ≥ 11`, `r = ⌊k/5⌋`: `W/d = O(10^r d^{1/4^r})` | `thm7Large_holds` | PROVED |
| both ranges, `LinePebbles.thm7` | `thm7_holds` | PROVED |
| the common bound, exponent `1/q` for every `q ≤ J 2^R`, `k = 2 + J + 2R` | `main_bound` | PROVED |

The statements are those of `Survey/TreasureHunt/LinePebblesModel.lean`: for each fixed `k`, one
finite controller, the starting supply exactly `k`, the cost the first arrival.

## The algorithm

The statement is an existence statement; the controller here is not the paper's `RecCounter`.
* **Named pebbles** (the flavours of §2.3, p. 257): a block of `k` cells is one place, and pebble
  `τ` always lies in cell `τ` of its block.
* **The window**: pebbles `0` and `1` at distance `s`, all others at pebble `0`. `s` is the only
  number stored between sweeps. One shift of the window costs `O(s)`.
* **Digits** (`SimpleCounter`, §3.1, p. 260): each of `J ∈ {2, 3}` pebbles runs from pebble `0` to
  pebble `1`, and between two steps the next lower digit makes a full run: distance `s ^ J`.
* **Leapfrog levels** (in place of the 5-pebble levels of `RecCounter`, §3.3): two pebbles `X`, `Y`
  start together. Move `X` by `e`, go back to `Y`, move `Y` by `e + 1`, go back to `X`, until they
  meet: distance `e (e + 1)`, still at `O(s)` per step, because on the way back only the window is
  moved, not a counter. So `k = 2 + J + 2R` pebbles make a sweep of length at least `s^(J 2^R)`.
* **Search** (§4, p. 268): sweeps right and left in turn, `s` doubled at each turn.

`J 2^R ≥ k - 2` for `4 ≤ k ≤ 10` and `J 2^R ≥ 4^⌊k/5⌋` for `k ≥ 11`.

## Deviations

* The proof route: the algorithm above replaces `RecCounter`, whose lemmas (Lemmas 3-6, Theorems 1
  and 2) are NOT STATED here. The theorem is the paper's, in the paper's model.
* The constant `C` depends on `k` ("for each fixed `k`", as in the model file), so the factor `10^r`
  is only used as `≥ 1`; its uniformity in `k` is NOT FORMALISED (nor is `r0Supply`).
-/

namespace MobilityMatters.Survey.TreasureHunt.Rows.LinePebblesMany

open MobilityMatters.Assemble.GraphAgents.FiniteStateAgent
open MobilityMatters.Survey.TreasureHunt.Models.LinePebbles

/-! ## 1. The program language and its machine -/

/-- Programs over named pebbles. `wh τ b p`: while (pebble `τ` lies in this block) `= b` do `p`. -/
inductive P
  | nil
  | mv (r : Bool)
  | put (τ : ℕ)
  | del (τ : ℕ)
  | seq (p q : P)
  | wh (τ : ℕ) (b : Bool) (p : P)

/-- The phase inside one instruction: on the way to the slot, or on the way back with the bit. -/
inductive Ph
  | out (i : ℕ)
  | bk (i : ℕ) (b : Bool)

/-- One instruction: go right `a` cells, write `w` there and step right, then `m + 1` moves in
direction `r`; continue with the stack `nx b`, `b` the bit read. -/
structure Ins where
  a : ℕ
  w : Option Bool
  m : ℕ
  r : Bool
  nx : Bool → List P

/-- The instruction of a stack of programs, for blocks of `k` cells. -/
def ins (k : ℕ) : List P → Ins
  | [] => ⟨0, none, 0, false, fun _ => []⟩
  | .nil :: K => ⟨0, none, 0, false, fun _ => K⟩
  | .mv true :: K => ⟨0, none, k - 2, true, fun _ => K⟩
  | .mv false :: K => ⟨0, none, k, false, fun _ => K⟩
  | .put τ :: K => ⟨τ, some true, τ, false, fun _ => K⟩
  | .del τ :: K => ⟨τ, some false, τ, false, fun _ => K⟩
  | .seq p q :: K => ⟨0, none, 0, false, fun _ => p :: q :: K⟩
  | .wh τ b p :: K => ⟨τ, none, τ, false, fun h => if h = b then p :: .wh τ b p :: K else K⟩

/-- The next control state. -/
def gnext (k : ℕ) (st : List P) (ph : Ph) (h : Bool) : List P × Ph :=
  match ph with
  | .out i => if i < (ins k st).a then (st, .out (i + 1)) else (st, .bk (ins k st).m h)
  | .bk 0 b => ((ins k st).nx b, .out 0)
  | .bk (i + 1) b => (st, .bk i b)

/-- The bit written. -/
def gwrite (k : ℕ) (st : List P) (ph : Ph) (h : Bool) : Bool :=
  match ph with
  | .out i => if i < (ins k st).a then h else (ins k st).w.getD h
  | .bk _ _ => h

/-- The direction of the move. -/
def gright (k : ℕ) (st : List P) (ph : Ph) : Bool :=
  match ph with
  | .out _ => true
  | .bk _ _ => (ins k st).r

/-- A configuration of the program machine. -/
structure GC where
  pos : ℤ
  st : List P
  ph : Ph
  tape : Finset ℤ

/-- `+1` or `-1`. -/
def sg (r : Bool) : ℤ := if r then 1 else -1

/-- Writing a bit with supply `k`. -/
def wr (k : ℕ) (T : Finset ℤ) (p : ℤ) (b : Bool) : Finset ℤ :=
  if b then (if T.card < k then insert p T else T) else T.erase p

/-- One move of the program machine. -/
def gstep (k : ℕ) (c : GC) : GC :=
  ⟨c.pos + sg (gright k c.st c.ph), (gnext k c.st c.ph (decide (c.pos ∈ c.tape))).1,
    (gnext k c.st c.ph (decide (c.pos ∈ c.tape))).2,
    wr k c.tape c.pos (gwrite k c.st c.ph (decide (c.pos ∈ c.tape)))⟩

/-! ## 2. The programs -/

/-- Walk in direction `r` until pebble `τ`. -/
def go (τ : ℕ) (r : Bool) : P := .wh τ false (.mv r)

/-- Carry the pebble `τ` of this block one block in direction `r`. -/
def carry (τ : ℕ) (r : Bool) : P := .seq (.del τ) (.seq (.mv r) (.put τ))

/-- From pebble `0`: move pebble `τ` (on the right) by one and come back. -/
def tok (τ : ℕ) (r : Bool) : P :=
  .seq (go τ true) (.seq (carry τ r) (.seq (.mv !r) (go 0 false)))

/-- Bring pebble `τ` of this block to pebble `0` (on the left). -/
def fetch (τ : ℕ) : P := .seq (.del τ) (.seq (go 0 false) (.put τ))

/-- `tok` for the pebbles `1..n` of the set `M`. -/
def shN : ℕ → Finset ℕ → Bool → P
  | 0, _, _ => .nil
  | n + 1, M, r => if n + 1 ∈ M then .seq (tok (n + 1) r) (shN n M r) else shN n M r

/-- Move pebble `0` and all pebbles of `M` by one block in direction `r`. -/
def shift (k : ℕ) (M : Finset ℕ) (r : Bool) : P := .seq (shN (k - 1) M r) (carry 0 r)

/-- Digit counters: with `j` digits (pebbles `2..j+1`), move `M` by `s ^ j`. -/
def travI (k : ℕ) : ℕ → Bool → Finset ℕ → P
  | 0, r, M => shift k M r
  | j + 1, r, M => .seq (.wh 1 false (.seq (go 0 false) (.seq (travI k j r M)
      (.seq (go (j + 2) true) (carry (j + 2) true))))) (fetch (j + 2))

/-- The pebbles `1..1+J+2i` of level `i`. -/
def own (J i : ℕ) : Finset ℕ := Finset.Icc 1 (1 + J + 2 * i)

/-- Leapfrog levels: level `i + 1` moves its two pebbles in turn by the distance `e` of level `i`,
until the gap between them has run through `0..e`; the total distance is `e (e + 1)`. -/
def trav (k J : ℕ) : ℕ → Bool → Finset ℕ → P
  | 0, r, S => travI k J r (own J 0 ∪ S)
  | i + 1, r, S => .seq (trav k J i r (insert (2 + J + 2 * i) S))
      (.wh (3 + J + 2 * i) false
        (.seq (.wh (3 + J + 2 * i) false (shift k (own J i) (!r)))
        (.seq (trav k J i r {3 + J + 2 * i})
        (.seq (shift k (insert (3 + J + 2 * i) (own J i)) r)
        (.seq (.wh (2 + J + 2 * i) false (shift k (own J i) (!r)))
          (trav k J i r (insert (2 + J + 2 * i) S)))))))

/-- Double the distance between the pebbles `0` and `1`, with the help of pebble `2`. -/
def dbl : P := .seq (.wh 1 false (.seq (carry 2 true) (.seq (go 1 true) (.seq (carry 1 true)
  (.seq (go 2 false) (carry 2 true)))))) (fetch 2)

/-- Put down the pebbles `0..n-1`. -/
def putN : ℕ → P
  | 0 => .nil
  | n + 1 => .seq (.put n) (putN n)

/-- One round: a sweep to the right, a sweep to the left, the size doubled after each. -/
def round (k J R : ℕ) : P := .seq (trav k J R true ∅) (.seq dbl (.seq (trav k J R false ∅) dbl))

/-- The search program. -/
def main (k J R : ℕ) : P := .seq (putN k) (.seq (tok 1 true) (.wh 0 true (round k J R)))

/-! ## 3. One instruction -/

/-- Writing back the bit that was read leaves the tape unchanged. -/
theorem wr_keep (k : ℕ) (T : Finset ℤ) (p : ℤ) : wr k T p (decide (p ∈ T)) = T := by
  unfold wr
  by_cases h : p ∈ T
  · simp [h]
  · simp [h]

/-- The way to the slot: `j ≤ a` moves to the right, nothing written. -/
theorem gstep_out {k : ℕ} (p : ℤ) (K : List P) (T : Finset ℤ) (j : ℕ) (hj : j ≤ (ins k K).a) :
    (gstep k)^[j] ⟨p, K, .out 0, T⟩ = ⟨p + j, K, .out j, T⟩ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h : j < (ins k K).a := by omega
    simp only [gstep, gnext, gwrite, gright, h, ite_true, wr_keep, sg]
    congr 1; push_cast; ring

/-- The way back: `m + 1` moves in the direction of the instruction, then the next stack. -/
theorem gstep_bk {k : ℕ} (K : List P) (T : Finset ℤ) (b : Bool) (m : ℕ) : ∀ p : ℤ,
    (gstep k)^[m + 1] ⟨p, K, .bk m b, T⟩ =
      ⟨p + sg (ins k K).r * (m + 1), (ins k K).nx b, .out 0, T⟩ := by
  induction m with
  | zero =>
    intro p
    simp [gstep, gnext, gwrite, gright, wr_keep]
  | succ m ih =>
    intro p
    rw [Function.iterate_succ_apply]
    simp only [gstep, gnext, gwrite, gright, wr_keep] at ih ⊢
    have := ih (p + sg (ins k K).r)
    rw [this]
    congr 1; push_cast; ring

/-- One instruction of the machine. -/
theorem gstep_ins {k : ℕ} (p : ℤ) (K : List P) (T : Finset ℤ) :
    (gstep k)^[(ins k K).a + (ins k K).m + 2] ⟨p, K, .out 0, T⟩ =
      ⟨p + (ins k K).a + 1 + sg (ins k K).r * ((ins k K).m + 1),
        (ins k K).nx (decide (p + (ins k K).a ∈ T)), .out 0,
        wr k T (p + (ins k K).a) ((ins k K).w.getD (decide (p + (ins k K).a ∈ T)))⟩ := by
  rw [show (ins k K).a + (ins k K).m + 2 = ((ins k K).m + 1) + 1 + (ins k K).a by ring,
    Function.iterate_add_apply, gstep_out p K T _ le_rfl, Function.iterate_add_apply]
  have : (gstep k)^[1] ⟨p + (ins k K).a, K, .out (ins k K).a, T⟩ =
      ⟨p + (ins k K).a + 1, K, .bk (ins k K).m (decide (p + (ins k K).a ∈ T)),
        wr k T (p + (ins k K).a) ((ins k K).w.getD (decide (p + (ins k K).a ∈ T)))⟩ := by
    simp [gstep, gnext, gwrite, gright, sg]
  rw [this, gstep_bk]

/-! ## 4. Named pebbles in blocks -/

/-- The tape of a placement of the pebbles: pebble `τ` in block `y` is the cell `k y + τ`. -/
def tp (k : ℕ) (T : ℕ → Option ℤ) : Finset ℤ :=
  (Finset.range k).biUnion fun τ => (T τ).elim ∅ fun y => {(k : ℤ) * y + τ}

/-- The cells of the tape are the slots of the placed pebbles. -/
theorem mem_tp {k : ℕ} {T : ℕ → Option ℤ} {v : ℤ} :
    v ∈ tp k T ↔ ∃ τ < k, ∃ y, T τ = some y ∧ v = k * y + τ := by
  unfold tp
  simp only [Finset.mem_biUnion, Finset.mem_range]
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  cases T τ <;> simp

/-- Different (block, pebble) pairs have different cells. -/
theorem slot_inj {k τ τ' : ℕ} (h : τ < k) (h' : τ' < k) {y y' : ℤ}
    (e : (k : ℤ) * y + τ = k * y' + τ') : y = y' ∧ τ = τ' := by
  have hy : y = y' := by
    rcases lt_trichotomy y y' with hl | he | hl
    · exfalso
      have h1 : (k : ℤ) * 1 ≤ k * (y' - y) := by
        apply mul_le_mul_of_nonneg_left <;> omega
      rw [mul_sub] at h1; omega
    · exact he
    · exfalso
      have h1 : (k : ℤ) * 1 ≤ k * (y - y') := by
        apply mul_le_mul_of_nonneg_left <;> omega
      rw [mul_sub] at h1; omega
  subst hy
  exact ⟨rfl, by omega⟩

/-- The slot of pebble `τ` in block `x` is marked iff pebble `τ` lies in block `x`. -/
theorem slot_mem {k τ : ℕ} (h : τ < k) {T : ℕ → Option ℤ} {x : ℤ} :
    (k : ℤ) * x + τ ∈ tp k T ↔ T τ = some x := by
  rw [mem_tp]
  constructor
  · rintro ⟨τ', h', y, hy, e⟩
    obtain ⟨rfl, rfl⟩ := slot_inj h h' e
    exact hy
  · intro hx; exact ⟨τ, h, x, hx, rfl⟩

/-- If a pebble is carried, fewer than `k` cells are marked, so the bag is not empty. -/
theorem tp_card_lt {k τ : ℕ} (h : τ < k) {T : ℕ → Option ℤ} (hT : T τ = none) :
    (tp k T).card < k := by
  have h1 : tp k T = ((Finset.range k).erase τ).biUnion
      fun τ => (T τ).elim ∅ fun y => {(k : ℤ) * y + τ} := by
    ext v
    simp only [tp, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, hv⟩
      refine ⟨a, ⟨?_, ha⟩, hv⟩
      rintro rfl
      simp [hT] at hv
    · rintro ⟨a, ⟨_, ha⟩, hv⟩; exact ⟨a, ha, hv⟩
  rw [h1]
  have h2 := Finset.card_biUnion_le_card_mul ((Finset.range k).erase τ)
    (fun τ => (T τ).elim ∅ fun y => {(k : ℤ) * y + τ}) 1 (fun a _ => by
      cases T a <;> simp)
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 h), Finset.card_range] at h2
  omega

/-- Marking the slot of a carried pebble `τ` places it. -/
theorem tp_put {k τ : ℕ} (h : τ < k) {T : ℕ → Option ℤ} (hT : T τ = none) (x : ℤ) :
    wr k (tp k T) (k * x + τ) true = tp k (Function.update T τ (some x)) := by
  simp only [wr, ite_true, tp_card_lt h hT]
  ext v
  simp only [Finset.mem_insert, mem_tp]
  constructor
  · rintro (rfl | ⟨a, ha, y, hy, rfl⟩)
    · exact ⟨τ, h, x, by simp, rfl⟩
    · refine ⟨a, ha, y, ?_, rfl⟩
      rw [Function.update_of_ne (by rintro rfl; simp [hT] at hy), hy]
  · rintro ⟨a, ha, y, hy, rfl⟩
    by_cases e : a = τ
    · subst e
      simp only [Function.update_self, Option.some.injEq] at hy
      subst hy; exact Or.inl rfl
    · rw [Function.update_of_ne e] at hy
      exact Or.inr ⟨a, ha, y, hy, rfl⟩

/-- Erasing the slot of a pebble `τ` of this block picks it up. -/
theorem tp_del {k τ : ℕ} (h : τ < k) {T : ℕ → Option ℤ} {x : ℤ} (hT : T τ = some x) :
    wr k (tp k T) (k * x + τ) false = tp k (Function.update T τ none) := by
  simp only [wr, Bool.false_eq_true, ite_false]
  ext v
  simp only [Finset.mem_erase, mem_tp]
  constructor
  · rintro ⟨hne, a, ha, y, hy, rfl⟩
    refine ⟨a, ha, y, ?_, rfl⟩
    rw [Function.update_of_ne, hy]
    rintro rfl
    rw [hT] at hy; simp only [Option.some.injEq] at hy; subst hy; exact hne rfl
  · rintro ⟨a, ha, y, hy, rfl⟩
    by_cases e : a = τ
    · subst e; simp at hy
    · rw [Function.update_of_ne e] at hy
      exact ⟨fun hh => e (slot_inj ha h hh).2, a, ha, y, hy, rfl⟩

/-- The machine configuration of a stack, a block and a placement. -/
def enc (k : ℕ) (K : List P) (c : ℤ × (ℕ → Option ℤ)) : GC := ⟨k * c.1, K, .out 0, tp k c.2⟩

/-- `Run k p c c' n`: the program `p` takes `c` to `c'` in at most `n` instructions, each of at most
`2 k + 2` moves, whatever follows it. -/
def Run (k : ℕ) (p : P) (c c' : ℤ × (ℕ → Option ℤ)) (n : ℕ) : Prop :=
  ∀ K, ∃ m ≤ (2 * k + 2) * n, (gstep k)^[m] (enc k (p :: K) c) = enc k K c'

/-! ## 5. The rules -/

variable {k : ℕ}

/-- Rewrite the final configuration of a run and enlarge its cost bound. -/
theorem Run.to {p : P} {c c1 c2 : ℤ × (ℕ → Option ℤ)} {n n' : ℕ} (h : Run k p c c1 n)
    (e : c1 = c2) (hn : n ≤ n') : Run k p c c2 n' := by
  subst e
  intro K
  obtain ⟨m, hm, h⟩ := h K
  exact ⟨m, hm.trans (Nat.mul_le_mul_left _ hn), h⟩

/-- Rewrite the first configuration of a run. -/
theorem Run.src {p : P} {c c1 c2 : ℤ × (ℕ → Option ℤ)} {n : ℕ} (h : Run k p c1 c2 n)
    (e : c1 = c) : Run k p c c2 n := e ▸ h

/-- A silent instruction: nothing changes but the stack. -/
theorem silent {K K' : List P} (c : ℤ × (ℕ → Option ℤ)) (ha : (ins k K).a < k)
    (hw : (ins k K).w = none) (hm : (ins k K).m = (ins k K).a) (hr : (ins k K).r = false)
    (hn : (ins k K).nx (decide ((k : ℤ) * c.1 + (ins k K).a ∈ tp k c.2)) = K') :
    ∃ m ≤ 2 * k + 2, (gstep k)^[m] (enc k K c) = enc k K' c := by
  refine ⟨_, ?_, (gstep_ins _ K _).trans ?_⟩
  · omega
  · rw [hw, hn, hm, hr]
    simp only [Option.getD_none, wr_keep, enc, sg]
    congr 1; simp

/-- The empty program. -/
theorem run_nil (hk : 2 ≤ k) (c : ℤ × (ℕ → Option ℤ)) : Run k .nil c c 1 := by
  intro K
  rw [mul_one]
  exact silent c (by simp only [ins]; omega) rfl rfl rfl rfl

/-- Sequential composition. -/
theorem run_seq (hk : 2 ≤ k) {p q : P} {a b c : ℤ × (ℕ → Option ℤ)} {n m : ℕ}
    (hp : Run k p a b n) (hq : Run k q b c m) : Run k (.seq p q) a c (n + m + 1) := by
  intro K
  obtain ⟨m0, h0, e0⟩ := silent (k := k) (K := .seq p q :: K) (K' := p :: q :: K) a
    (by simp only [ins]; omega) rfl rfl rfl rfl
  obtain ⟨m1, h1, e1⟩ := hp (q :: K)
  obtain ⟨m2, h2, e2⟩ := hq K
  refine ⟨m2 + (m1 + m0), by ring_nf at h0 h1 h2 ⊢; omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, e0, e1, e2]

/-- A loop whose test fails ends. -/
theorem run_wh_done {τ : ℕ} (hτ : τ < k) {b : Bool} {p : P} {c : ℤ × (ℕ → Option ℤ)}
    (h : decide (c.2 τ = some c.1) ≠ b) : Run k (.wh τ b p) c c 1 := by
  intro K
  rw [mul_one]
  refine silent c (by simpa only [ins] using hτ) rfl rfl rfl ?_
  simp only [ins, slot_mem hτ, h, ite_false]

/-- A loop whose test holds runs its body once and starts again. -/
theorem run_wh_step {τ : ℕ} (hτ : τ < k) {b : Bool} {p : P} {c c1 c2 : ℤ × (ℕ → Option ℤ)}
    {n m : ℕ} (h : decide (c.2 τ = some c.1) = b) (hp : Run k p c c1 n)
    (hw : Run k (.wh τ b p) c1 c2 m) : Run k (.wh τ b p) c c2 (n + m + 1) := by
  intro K
  obtain ⟨m0, h0, e0⟩ := silent (k := k) (K := .wh τ b p :: K) (K' := p :: .wh τ b p :: K) c
    (by simpa only [ins] using hτ) rfl rfl rfl (by simp only [ins, slot_mem hτ, h, ite_true])
  obtain ⟨m1, h1, e1⟩ := hp (.wh τ b p :: K)
  obtain ⟨m2, h2, e2⟩ := hw K
  refine ⟨m2 + (m1 + m0), by ring_nf at h0 h1 h2 ⊢; omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, e0, e1, e2]

/-- Move by one block. -/
theorem run_mv (hk : 2 ≤ k) (r : Bool) (x : ℤ) (T : ℕ → Option ℤ) :
    Run k (.mv r) (x, T) (x + sg r, T) 1 := by
  intro K
  cases r
  · refine ⟨_, ?_, (gstep_ins _ (.mv false :: K) _).trans ?_⟩
    · simp only [ins]; omega
    · simp only [ins, Option.getD_none, enc, sg]
      congr 1
      · push_cast; simp; ring
      · exact wr_keep _ _ _
  · refine ⟨_, ?_, (gstep_ins _ (.mv true :: K) _).trans ?_⟩
    · simp only [ins]; omega
    · simp only [ins, Option.getD_none, enc, sg]
      congr 1
      · push_cast [Nat.cast_sub hk]; simp; ring
      · exact wr_keep _ _ _

/-- Put down a carried pebble. -/
theorem run_put {τ : ℕ} (hτ : τ < k) {x : ℤ} {T : ℕ → Option ℤ} (hT : T τ = none) :
    Run k (.put τ) (x, T) (x, Function.update T τ (some x)) 1 := by
  intro K
  refine ⟨_, ?_, (gstep_ins _ (.put τ :: K) _).trans ?_⟩
  · simp only [ins]; omega
  · simp only [ins, Option.getD_some, enc, sg, tp_put hτ hT]
    congr 1; simp

/-- Pick up a pebble of this block. -/
theorem run_del {τ : ℕ} (hτ : τ < k) {x : ℤ} {T : ℕ → Option ℤ} (hT : T τ = some x) :
    Run k (.del τ) (x, T) (x, Function.update T τ none) 1 := by
  intro K
  refine ⟨_, ?_, (gstep_ins _ (.del τ :: K) _).trans ?_⟩
  · simp only [ins]; omega
  · simp only [ins, Option.getD_some, enc, sg, tp_del hτ hT]
    congr 1; simp

/-! ## 6. Small programs, all pebbles placed -/

/-- All pebbles placed. -/
def L (V : ℕ → ℤ) : ℕ → Option ℤ := fun τ => some (V τ)

/-- Picking up `τ` and putting it down at `x` changes only its position. -/
theorem L_upd (V : ℕ → ℤ) (τ : ℕ) (x : ℤ) :
    Function.update (Function.update (L V) τ none) τ (some x) = L (Function.update V τ x) := by
  funext a
  by_cases h : a = τ
  · subst h; simp [L]
  · simp [L, h]

/-- The opposite direction has the opposite sign. -/
theorem sg_not (r : Bool) : sg (!r) = -sg r := by cases r <;> simp [sg]

/-- Multiplication by a sign is injective. -/
theorem sg_mul_inj (r : Bool) {a b : ℤ} (h : sg r * a = sg r * b) : a = b := by
  cases r <;> simp [sg] at h <;> exact h

/-- Walking to a pebble at distance `c` in direction `r`. -/
theorem run_go (hk : 2 ≤ k) {τ : ℕ} (hτ : τ < k) (r : Bool) (V : ℕ → ℤ) (c : ℕ) : ∀ x : ℤ,
    V τ = x + sg r * c → Run k (go τ r) (x, L V) (V τ, L V) (2 * c + 1) := by
  induction c with
  | zero =>
    intro x h
    have hx : V τ = x := by simpa using h
    rw [hx]
    exact run_wh_done hτ (by simp [L, hx])
  | succ c ih =>
    intro x h
    refine (run_wh_step hτ ?_ (run_mv hk r x _) (ih (x + sg r) (by rw [h]; push_cast; ring))).to
      rfl (by omega)
    simp only [L, Option.some.injEq, decide_eq_false_iff_not, h]
    cases r <;> simp [sg] <;> omega

/-- Carrying a pebble of this block one block further. -/
theorem run_carry (hk : 2 ≤ k) {τ : ℕ} (hτ : τ < k) (r : Bool) {V : ℕ → ℤ} {x : ℤ}
    (h : V τ = x) : Run k (carry τ r) (x, L V)
      (x + sg r, L (Function.update V τ (x + sg r))) 5 :=
  (run_seq hk (run_del hτ (by simp [L, h]))
    (run_seq hk (run_mv hk r x _) (run_put hτ (by simp)))).to (by rw [L_upd]) (by omega)

/-- Bringing a pebble at distance `c` on the right to pebble `0`. -/
theorem run_fetch (hk : 2 ≤ k) {τ : ℕ} (hτ : τ < k) (h0 : τ ≠ 0) {V : ℕ → ℤ} (c : ℕ)
    (h : V τ = V 0 + c) : Run k (fetch τ) (V τ, L V)
      (V 0, L (Function.update V τ (V 0))) (2 * c + 5) := by
  have hg : ∀ (c : ℕ) (x : ℤ), V 0 = x + sg false * c →
      Run k (go 0 false) (x, Function.update (L V) τ none)
        (V 0, Function.update (L V) τ none) (2 * c + 1) := by
    intro c
    induction c with
    | zero =>
      intro x h
      have hx : V 0 = x := by simpa using h
      rw [hx]
      exact run_wh_done (by omega) (by simp [L, hx, h0.symm])
    | succ c ih =>
      intro x h
      refine (run_wh_step (by omega) ?_ (run_mv hk false x _)
        (ih (x + sg false) (by rw [h]; push_cast; ring))).to rfl (by omega)
      simp only [Function.update_of_ne h0.symm, L, Option.some.injEq, decide_eq_false_iff_not, h]
      simp [sg]; omega
  exact (run_seq hk (run_del hτ (by simp [L]))
    (run_seq hk (hg c (V τ) (by rw [h]; simp [sg])) (run_put hτ (by simp)))).to
      (by rw [L_upd]) (by omega)

/-- Moving a pebble at distance `c` on the right by one, from pebble `0` and back. -/
theorem run_tok (hk : 2 ≤ k) {τ : ℕ} (hτ : τ < k) (h0 : τ ≠ 0) (r : Bool) {V : ℕ → ℤ} (c : ℕ)
    (h : V τ = V 0 + c) : Run k (tok τ r) (V 0, L V)
      (V 0, L (Function.update V τ (V τ + sg r))) (4 * c + 11) := by
  have h4 := run_go hk (by omega : 0 < k) false (Function.update V τ (V τ + sg r)) c (V τ)
    (by rw [Function.update_of_ne h0.symm, h]; simp [sg])
  rw [Function.update_of_ne h0.symm] at h4
  refine (run_seq hk (run_go hk hτ true V c (V 0) (by rw [h]; simp [sg]))
    (run_seq hk (run_carry hk hτ r rfl) (run_seq hk (run_mv hk (!r) _ _) (h4.src ?_)))).to rfl
      (by omega)
  rw [sg_not]; congr 1; ring

/-- Move pebble `0` and the pebbles of `M` by `d`. -/
def mvd (M : Finset ℕ) (d : ℤ) (V : ℕ → ℤ) : ℕ → ℤ :=
  fun τ => if τ = 0 ∨ τ ∈ M then V τ + d else V τ

/-- `shN n` moves exactly the pebbles of `M` with index in `1..n`. -/
theorem run_shN (hk : 2 ≤ k) (M : Finset ℕ) (r : Bool) (s : ℕ) (n : ℕ) : ∀ V : ℕ → ℤ, n < k →
    (∀ τ ∈ M, τ ≤ n → V 0 ≤ V τ ∧ V τ ≤ V 0 + s) → Run k (shN n M r) (V 0, L V)
      (V 0, L (fun τ => if τ ∈ M ∧ 1 ≤ τ ∧ τ ≤ n then V τ + sg r else V τ))
      (n * (4 * s + 12) + 1) := by
  induction n with
  | zero =>
    intro V _ _
    refine (run_nil hk _).to ?_ (by omega)
    congr 2; funext τ
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro V hn hM
    unfold shN
    split
    · rename_i hm
      obtain ⟨h1, h2⟩ := hM _ hm le_rfl
      obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
      have h3 := run_tok hk hn (by omega) r (V := V) c (by omega)
      have h0 : Function.update V (n + 1) (V (n + 1) + sg r) 0 = V 0 :=
        Function.update_of_ne (by omega) _ _
      have h4 := ih (Function.update V (n + 1) (V (n + 1) + sg r)) (by omega) (fun τ ht hl => by
        rw [h0, Function.update_of_ne (by omega)]; exact hM τ ht (by omega))
      rw [h0] at h4
      refine (run_seq hk h3 h4).to ?_ ?_
      · congr 2; funext τ
        by_cases e : τ = n + 1
        · subst e; simp [hm]
        · rw [Function.update_of_ne e]
          have : (τ ∈ M ∧ 1 ≤ τ ∧ τ ≤ n) ↔ (τ ∈ M ∧ 1 ≤ τ ∧ τ ≤ n + 1) := by
            constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by omega⟩
          simp only [this]
      · have : c ≤ s := by omega
        rw [add_mul]; omega
    · rename_i hm
      refine (ih V (by omega) (fun τ ht hl => hM τ ht (by omega))).to ?_ (by rw [add_mul]; omega)
      congr 2; funext τ
      have : (τ ∈ M ∧ 1 ≤ τ ∧ τ ≤ n) ↔ (τ ∈ M ∧ 1 ≤ τ ∧ τ ≤ n + 1) := by
        constructor
        · rintro ⟨a, b, c⟩; exact ⟨a, b, by omega⟩
        · rintro ⟨a, b, c⟩
          refine ⟨a, b, ?_⟩
          have : τ ≠ n + 1 := by rintro rfl; exact hm a
          omega
      simp only [this]

/-- The unit of cost: one shift of the window of size `s` costs less than `U k s` instructions. -/
def U (k s : ℕ) : ℕ := (k + 1) * (4 * s + 12) + 20

/-- `p` takes the placement `V` to `V'`, with the agent at pebble `0` before and after. -/
def MR (k : ℕ) (p : P) (V V' : ℕ → ℤ) (n : ℕ) : Prop := Run k p (V 0, L V) (V' 0, L V') n

/-- Rewrite the final placement and enlarge the cost bound. -/
theorem MR.to {p : P} {V V1 V2 : ℕ → ℤ} {n n' : ℕ} (h : MR k p V V1 n) (e : V1 = V2)
    (hn : n ≤ n') : MR k p V V2 n' := by subst e; exact Run.to h rfl hn

/-- The pebbles of `M` lie between pebble `0` and `s` blocks to its right. -/
def Win (k s : ℕ) (M : Finset ℕ) (V : ℕ → ℤ) : Prop :=
  ∀ τ ∈ M, (1 ≤ τ ∧ τ < k) ∧ V 0 ≤ V τ ∧ V τ ≤ V 0 + s

/-- One shift moves pebble `0` and the pebbles of `M` by one, for less than `U k s`. -/
theorem run_shift (hk : 2 ≤ k) {M : Finset ℕ} (r : Bool) {s : ℕ} {V : ℕ → ℤ}
    (hM : Win k s M V) : MR k (shift k M r) V (mvd M (sg r) V) (U k s - 1) := by
  have h1 := run_shN hk M r s (k - 1) V (by omega) (fun τ ht _ => (hM τ ht).2)
  have h2 := run_carry hk (by omega : 0 < k) r
    (V := fun τ => if τ ∈ M ∧ 1 ≤ τ ∧ τ ≤ k - 1 then V τ + sg r else V τ) (x := V 0) (by simp)
  refine (run_seq hk h1 h2).to ?_ ?_
  · have : Function.update (fun τ => if τ ∈ M ∧ 1 ≤ τ ∧ τ ≤ k - 1 then V τ + sg r else V τ) 0
        (V 0 + sg r) = mvd M (sg r) V := by
      funext τ
      by_cases e : τ = 0
      · subst e; simp [mvd]
      · rw [Function.update_of_ne e]
        by_cases hm : τ ∈ M
        · have := (hM τ hm).1
          simp only [mvd, hm, or_true, ite_true]
          rw [ite_eq_left ⟨trivial, this.1, by omega⟩]
        · simp [mvd, hm, e]
    rw [this]; simp [mvd]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    unfold U
    simp only [Nat.add_sub_cancel, add_mul]; omega

/-- Two moves of the same set add up. -/
theorem mvd_mvd (M : Finset ℕ) (a b : ℤ) (V : ℕ → ℤ) : mvd M a (mvd M b V) = mvd M (b + a) V := by
  funext τ; unfold mvd; split <;> ring

/-- Moving by `0` changes nothing. -/
theorem mvd_zero (M : Finset ℕ) (V : ℕ → ℤ) : mvd M 0 V = V := by
  funext τ; simp [mvd]

/-- A common move keeps the pebbles inside the window. -/
theorem Win.mvd {s : ℕ} {M : Finset ℕ} {V : ℕ → ℤ} (h : Win k s M V) (d : ℤ) :
    Win k s M (mvd M d V) := by
  intro τ ht
  obtain ⟨h1, h2, h3⟩ := h τ ht
  refine ⟨h1, ?_, ?_⟩ <;> simp only [LinePebblesMany.mvd, ht, true_or, or_true, ite_true] <;> omega

/-- Shifting the window until it meets the resting pebble `Y` at distance `g`. -/
theorem run_until (hk : 2 ≤ k) {M : Finset ℕ} (r : Bool) {s Y : ℕ} (hY : Y < k) (h0 : Y ≠ 0)
    (hYM : Y ∉ M) (g : ℕ) : ∀ V : ℕ → ℤ, Win k s M V → V Y = V 0 + sg r * g →
    MR k (.wh Y false (shift k M r)) V (mvd M (sg r * g) V) (g * U k s + 1) := by
  induction g with
  | zero =>
    intro V _ h
    refine MR.to (V1 := V) (run_wh_done hY (by simp [L, h])) ?_ (by omega)
    simp [mvd_zero]
  | succ g ih =>
    intro V hM h
    have h2 := ih (mvd M (sg r) V) (hM.mvd _) (by
      simp only [mvd, h0, hYM, or_self, ite_false, true_or, ite_true, h]; push_cast; ring)
    refine MR.to (run_wh_step hY ?_ (run_shift hk r hM) h2) ?_ ?_
    · simp only [L, Option.some.injEq, decide_eq_false_iff_not, h]
      cases r <;> simp [sg] <;> omega
    · rw [mvd_mvd]; congr 1; push_cast; ring
    · have : 1 ≤ U k s := by unfold U; omega
      rw [add_mul]; omega

/-! ## 7. The digit counters -/

/-- The cost of `travI` with `j` digits. -/
def cI (k s : ℕ) : ℕ → ℕ
  | 0 => U k s
  | j + 1 => s * (cI k s j + U k s) + U k s

/-- `j` digit pebbles move `M` by exactly `s ^ j`, and are back at pebble `0` at the end. -/
theorem run_travI (hk : 2 ≤ k) {s : ℕ} (hs : 1 ≤ s) (r : Bool) {M : Finset ℕ} (h1 : 1 ∈ M)
    (j : ℕ) : ∀ V : ℕ → ℤ, (∀ i < j, i + 2 ∈ M ∧ V (i + 2) = V 0) → V 1 = V 0 + s → Win k s M V →
    MR k (travI k j r M) V (mvd M (sg r * (s ^ j : ℕ)) V) (cI k s j) := by
  induction j with
  | zero =>
    intro V _ _ hW
    exact (run_shift hk r hW).to (by simp) (by simp only [cI]; omega)
  | succ j ih =>
    intro V hC hV1 hW
    obtain ⟨hCM, hC0⟩ := hC j (by omega)
    have hCk : j + 2 < k := (hW _ hCM).1.2
    have h1k : 1 < k := (hW _ h1).1.2
    have hU : 4 * s + 20 ≤ U k s := by unfold U; rw [add_mul]; omega
    obtain ⟨d, hd⟩ : ∃ d : ℤ, d = sg r * (s ^ j : ℕ) := ⟨_, rfl⟩
    obtain ⟨W, hWdef⟩ : ∃ W : ℕ → ℕ → ℤ, W = fun (i : ℕ) τ => if τ = j + 2 then V 0 + d * i + i
        else if τ = 0 ∨ τ ∈ M then V τ + d * i else V τ := ⟨_, rfl⟩
    have hW0 : ∀ i, W i 0 = V 0 + d * i := fun i => by simp [hWdef]
    have hWC : ∀ i, W i (j + 2) = V 0 + d * i + i := fun i => by simp [hWdef]
    have hW1 : ∀ i, W i 1 = V 0 + d * i + s := fun i => by simp [hWdef, h1, hV1]; ring
    have hWM : ∀ i, ∀ τ ∈ M, τ ≠ j + 2 → W i τ = V τ + d * i := fun i τ ht hn => by
      simp [hWdef, ht, hn]
    have loop : ∀ n i : ℕ, i + n = s → Run k (.wh 1 false (.seq (go 0 false)
        (.seq (travI k j r M) (.seq (go (j + 2) true) (carry (j + 2) true)))))
        (V 0 + d * i + i, L (W i)) (V 0 + d * s + s, L (W s)) (n * (cI k s j + U k s) + 1) := by
      intro n
      induction n with
      | zero =>
        intro i hi
        obtain rfl : i = s := by omega
        exact (run_wh_done h1k (by simp [L, hW1])).to rfl (by omega)
      | succ n ihn =>
        intro i hi
        have a1 := run_go hk (by omega : 0 < k) false (W i) i (V 0 + d * i + i)
          (by rw [hW0]; simp [sg])
        have a2 := ih (W i) (fun i' hi' => ⟨(hC i' (by omega)).1, by
            rw [hWM i _ (hC i' (by omega)).1 (by omega), hW0, (hC i' (by omega)).2]⟩)
          (by rw [hW1, hW0]) (fun τ ht => by
            refine ⟨(hW τ ht).1, ?_⟩
            by_cases e : τ = j + 2
            · subst e; rw [hWC, hW0]; omega
            · rw [hWM i τ ht e, hW0]; have := (hW τ ht).2; omega)
        rw [← hd] at a2
        have e0 : mvd M d (W i) 0 = V 0 + d * i + d := by simp [mvd, hW0]
        have eC : mvd M d (W i) (j + 2) = V 0 + d * i + d + i := by simp [mvd, hWC, hCM]; ring
        have a3 := run_go hk hCk true (mvd M d (W i)) i (mvd M d (W i) 0)
          (by rw [e0, eC]; simp [sg])
        have a4 := run_carry hk hCk true (V := mvd M d (W i)) rfl
        have a5 := ihn (i + 1) (by omega)
        have e5 : Function.update (mvd M d (W i)) (j + 2) (mvd M d (W i) (j + 2) + sg true)
            = W (i + 1) := by
          funext τ
          by_cases e : τ = j + 2
          · subst e; rw [Function.update_self, hWC, eC]; simp [sg]; ring
          · rw [Function.update_of_ne e]
            by_cases hm : τ = 0 ∨ τ ∈ M
            · simp only [mvd, hWdef, hm, e, ite_true, ite_false]; push_cast; ring
            · simp only [mvd, hWdef, hm, e, ite_false]
        rw [e5] at a4
        have a4' := a4.to (c2 := (V 0 + d * ((i + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ), L (W (i + 1))))
          (by rw [eC]; congr 1; simp [sg]; ring) le_rfl
        refine (run_wh_step h1k ?_ (run_seq hk a1 (run_seq hk a2 (run_seq hk a3 a4'))) a5).to rfl ?_
        · simp [L, hW1]; omega
        · rw [add_mul]; omega
    have b1 := loop s 0 (by omega)
    have b2 := run_fetch hk hCk (by omega) (V := W s) s (by rw [hWC, hW0])
    have e6 : W 0 = V := by
      funext τ
      by_cases e : τ = j + 2
      · subst e; rw [hWC, hC0]; simp
      · simp [hWdef, e]
    have hds : d * s = sg r * (s ^ (j + 1) : ℕ) := by rw [hd]; push_cast; ring
    rw [e6] at b1
    refine MR.to (V1 := Function.update (W s) (j + 2) (W s 0)) ?_ ?_ (le_refl _)
    · refine ((run_seq hk b1 (b2.src ?_)).to ?_ ?_).src ?_
      · rw [hWC]
      · rw [Function.update_of_ne (by omega)]
      · simp only [cI]; omega
      · simp
    · funext τ
      rw [← hds]
      by_cases e : τ = j + 2
      · subst e; rw [Function.update_self, hW0]; simp [mvd, hCM, hC0]
      · rw [Function.update_of_ne e]; simp [hWdef, mvd, e]

/-- The digit counters cost `O(s)` per step. -/
theorem cI_le (k : ℕ) {s : ℕ} (hs : 1 ≤ s) (j : ℕ) :
    cI k s j ≤ (2 * j + 1) * U k s * s ^ j := by
  induction j with
  | zero => simp [cI]
  | succ j ih =>
    have h1 : 1 ≤ s ^ j := Nat.one_le_pow _ _ hs
    have h2 : s * (cI k s j + U k s) + U k s ≤
        s * ((2 * j + 1) * U k s * s ^ j + U k s * s ^ j) + U k s * (s * s ^ j) := by
      gcongr
      · exact Nat.le_mul_of_pos_right _ h1
      · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hs h1)
    refine h2.trans (le_of_eq ?_)
    rw [pow_succ]; ring

/-! ## 8. The leapfrog levels -/

/-- The distance of level `i`. -/
def eD (J s : ℕ) : ℕ → ℕ
  | 0 => s ^ J
  | i + 1 => eD J s i * (eD J s i + 1)

/-- The cost of level `i`. -/
def cD (k J s : ℕ) : ℕ → ℕ
  | 0 => cI k s J
  | i + 1 => cD k J s i + eD J s i * (2 * cD k J s i + (eD J s i + 3) * U k s) + 2

/-- Level `i` moves its own pebbles, pebble `0` and `S` by exactly `eD J s i`. -/
theorem run_trav (hk : 2 ≤ k) {J s : ℕ} (hs : 1 ≤ s) (r : Bool) (i : ℕ) :
    ∀ (S : Finset ℕ) (V : ℕ → ℤ), (∀ τ ∈ S, 1 + J + 2 * i < τ ∧ τ < k ∧ V τ = V 0) →
      1 + J + 2 * i < k → V 1 = V 0 + s → (∀ τ, 2 ≤ τ → τ ≤ 1 + J + 2 * i → V τ = V 0) →
      MR k (trav k J i r S) V (mvd (own J i ∪ S) (sg r * eD J s i) V) (cD k J s i) := by
  induction i with
  | zero =>
    intro S V hS hJ h1 h2
    refine run_travI hk hs r (by simp [own]) J V (fun i hi => ⟨?_, h2 _ (by omega) (by omega)⟩) h1 ?_
    · simp only [own, Finset.mem_union, Finset.mem_Icc]; omega
    · intro τ ht
      simp only [own, Finset.mem_union, Finset.mem_Icc] at ht
      rcases ht with ht | ht
      · refine ⟨by omega, ?_⟩
        by_cases e : τ = 1
        · subst e; omega
        · have := h2 τ (by omega) (by omega); omega
      · have := hS τ ht; omega
  | succ i ih =>
    intro S V hS hJ h1 h2
    obtain ⟨X, hX⟩ : ∃ X, X = 2 + J + 2 * i := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = 3 + J + 2 * i := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = eD J s i := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = cD k J s i := ⟨_, rfl⟩
    obtain ⟨O, hO⟩ : ∃ O, O = own J i := ⟨_, rfl⟩
    have hOm : ∀ τ, τ ∈ O ↔ 1 ≤ τ ∧ τ ≤ 1 + J + 2 * i := fun τ => by simp [hO, own]
    have hXV : V X = V 0 := h2 X (by omega) (by omega)
    have hYV : V Y = V 0 := h2 Y (by omega) (by omega)
    have hU : 20 ≤ U k s := by unfold U; omega
    -- the four facts about a placement in which the window is at pebble `0`
    let Can (W : ℕ → ℤ) : Prop := W 1 = W 0 + s ∧ ∀ τ, 2 ≤ τ → τ ≤ 1 + J + 2 * i → W τ = W 0
    have canWin : ∀ W, Can W → Win k s O W := by
      intro W hW τ ht
      rw [hOm] at ht
      refine ⟨by omega, ?_⟩
      by_cases e : τ = 1
      · subst e; have := hW.1; omega
      · have := hW.2 τ (by omega) (by omega); omega
    have canMvd : ∀ W M d, Can W → (∀ τ ∈ O, τ ∈ M) → Can (mvd M d W) := by
      intro W M d hW hM
      constructor
      · have := hM 1 ((hOm 1).2 (by omega))
        simp only [mvd, this, true_or, or_true, ite_true, hW.1]; ring
      · intro τ a b
        have := hM τ ((hOm τ).2 (by omega))
        simp only [mvd, this, true_or, or_true, ite_true, hW.2 τ a b]
    -- the placement at the head of the loop
    obtain ⟨W, hWdef⟩ : ∃ W : ℕ → ℕ → ℤ, W = fun (g : ℕ) τ =>
        if τ = 0 ∨ τ ∈ O ∨ τ = X ∨ τ ∈ S then V τ + sg r * (e * (g + 1))
        else if τ = Y then V τ + sg r * (e * g + g) else V τ := ⟨_, rfl⟩
    have hYS : Y ∉ S := fun h => by have := hS Y h; omega
    have hYO : Y ∉ O := fun h => by rw [hOm] at h; omega
    have hXO : X ∉ O := fun h => by rw [hOm] at h; omega
    have hXS : X ∉ S := fun h => by have := hS X h; omega
    have hXY : X ≠ Y := by omega
    have hX0 : X ≠ 0 := by omega
    have hY0 : Y ≠ 0 := by omega
    have hWa : ∀ g τ, (τ = 0 ∨ τ ∈ O ∨ τ = X ∨ τ ∈ S) → W g τ = V τ + sg r * (e * (g + 1)) :=
      fun g τ h => by simp only [hWdef, h, ite_true]
    have hW0 : ∀ g, W g 0 = V 0 + sg r * (e * (g + 1)) := fun g => hWa g 0 (Or.inl rfl)
    have hWY : ∀ g, W g Y = V 0 + sg r * (e * g + g) := fun g => by
      simp [hWdef, hY0, hYO, hXY.symm, hYS, hYV]
    have canW : ∀ g, Can (W g) := by
      intro g
      constructor
      · rw [hWa g 1 (Or.inr (Or.inl ((hOm 1).2 (by omega)))), hW0, h1]; ring
      · intro τ a b
        rw [hWa g τ (Or.inr (Or.inl ((hOm τ).2 (by omega)))), hW0, h2 τ a (by omega)]
    -- the drag of `X` and `S`
    have dragX : ∀ W', Can W' → W' X = W' 0 → (∀ τ ∈ S, W' τ = W' 0) →
        MR k (trav k J i r (insert X S)) W' (mvd (O ∪ insert X S) (sg r * e) W') c := by
      intro W' hW' hx hs'
      rw [hO, he, hc]
      refine ih (insert X S) W' (fun τ ht => ?_) (by omega) hW'.1 hW'.2
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact ⟨by omega, by omega, hx⟩
      · have := hS τ ht; exact ⟨by omega, by omega, hs' τ ht⟩
    have start := dragX V ⟨h1, fun τ a b => h2 τ a (by omega)⟩ hXV (fun τ ht => (hS τ ht).2.2)
    have eW0 : mvd (O ∪ insert X S) (sg r * e) V = W 0 := by
      funext τ
      simp only [mvd, hWdef, Finset.mem_union, Finset.mem_insert]
      split
      · push_cast; ring
      · split <;> simp
    rw [eW0] at start
    have loop : ∀ n g : ℕ, g + n = e → MR k (.wh Y false
        (.seq (.wh Y false (shift k O (!r))) (.seq (trav k J i r {Y})
        (.seq (shift k (insert Y O) r) (.seq (.wh X false (shift k O (!r)))
          (trav k J i r (insert X S))))))) (W g) (W e) (n * (2 * c + (e + 3) * U k s) + 1) := by
      intro n
      induction n with
      | zero =>
        intro g hg
        obtain rfl : g = e := by omega
        refine MR.to (V1 := W g) (run_wh_done (by omega) ?_) rfl (by omega)
        have h : (g : ℤ) * g + g = g * (g + 1) := by ring
        simp [L, hWY, hW0, h]
      | succ n ihn =>
        intro g hg
        -- back to `Y`
        have a1 := run_until hk (!r) (by omega : Y < k) hY0 hYO (e - g) (W g) (canWin _ (canW g))
          (by rw [hWY, hW0, sg_not]; push_cast [Nat.cast_sub (by omega : g ≤ e)]; ring)
        obtain ⟨V1, hV1⟩ : ∃ V1, V1 = mvd O (sg (!r) * ((e - g : ℕ) : ℤ)) (W g) := ⟨_, rfl⟩
        rw [← hV1] at a1
        have c1 : Can V1 := hV1 ▸ canMvd _ O _ (canW g) (fun _ h => h)
        have v10 : V1 0 = V 0 + sg r * (e * g + g) := by
          rw [hV1]; simp only [mvd, true_or, ite_true, hW0, sg_not]
          push_cast [Nat.cast_sub (by omega : g ≤ e)]; ring
        have v1n : ∀ τ, τ ≠ 0 → τ ∉ O → V1 τ = W g τ := fun τ a b => by
          rw [hV1]; simp [mvd, a, b]
        -- drag `Y`
        have a2 := ih {Y} V1 (fun τ ht => by
          rw [Finset.mem_singleton] at ht; subst ht
          exact ⟨by omega, by omega, by rw [v1n _ hY0 hYO, hWY, v10]⟩) (by omega) c1.1 c1.2
        rw [← hO, ← he, ← hc] at a2
        obtain ⟨V2, hV2⟩ : ∃ V2, V2 = mvd (O ∪ {Y}) (sg r * (e : ℤ)) V1 := ⟨_, rfl⟩
        rw [← hV2] at a2
        have c2 : Can V2 := hV2 ▸ canMvd _ _ _ c1 (fun _ h => Finset.mem_union_left _ h)
        have v2Y : V2 Y = V2 0 := by
          rw [hV2]; simp [mvd, v1n _ hY0 hYO, hWY, v10]
        -- one more step
        have a3 := run_shift hk (s := s) (M := insert Y O) (V := V2) r (fun τ ht => by
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact ⟨by omega, by omega⟩
          · exact canWin _ c2 τ ht)
        obtain ⟨V3, hV3⟩ : ∃ V3, V3 = mvd (insert Y O) (sg r) V2 := ⟨_, rfl⟩
        rw [← hV3] at a3
        have c3 : Can V3 := hV3 ▸ canMvd _ _ _ c2 (fun _ h => Finset.mem_insert_of_mem h)
        have v3a : ∀ τ, (τ = 0 ∨ τ ∈ O ∨ τ = Y) → V3 τ = V1 τ + sg r * (e + 1) := fun τ h => by
          have h1 : τ = 0 ∨ τ ∈ insert Y O := by
            rw [Finset.mem_insert]; tauto
          have h2 : τ = 0 ∨ τ ∈ O ∪ {Y} := by
            rw [Finset.mem_union, Finset.mem_singleton]; tauto
          rw [hV3, hV2]; simp only [mvd, h1, h2, ite_true]; ring
        have v3n : ∀ τ, τ ≠ 0 → τ ∉ O → τ ≠ Y → V3 τ = W g τ := fun τ a b d => by
          rw [hV3, hV2]; simp [mvd, a, b, d, v1n τ a b]
        have v30 : V3 0 = V 0 + sg r * (e * g + g + e + 1) := by
          rw [v3a 0 (Or.inl rfl), v10]; ring
        -- back to `X`
        have a4 := run_until hk (!r) (by omega : X < k) hX0 hXO (g + 1) V3 (canWin _ c3)
          (by rw [v3n X hX0 hXO hXY, hWa g X (by tauto), v30, hXV, sg_not]; push_cast; ring)
        obtain ⟨V4, hV4⟩ : ∃ V4, V4 = mvd O (sg (!r) * ((g + 1 : ℕ) : ℤ)) V3 := ⟨_, rfl⟩
        rw [← hV4] at a4
        have c4 : Can V4 := hV4 ▸ canMvd _ O _ c3 (fun _ h => h)
        have v40 : V4 0 = V 0 + sg r * (e * (g + 1)) := by
          rw [hV4]; simp only [mvd, true_or, ite_true, v30, sg_not]; push_cast; ring
        have v4n : ∀ τ, τ ≠ 0 → τ ∉ O → V4 τ = V3 τ := fun τ a b => by
          rw [hV4]; simp [mvd, a, b]
        have v4O : ∀ τ ∈ O, V4 τ = V τ + sg r * (e * (g + 1)) := fun τ h => by
          have h' : τ = 0 ∨ τ ∈ O := Or.inr h
          rw [hV4]; simp only [mvd, h', ite_true, v3a τ (by tauto)]
          rw [hV1]; simp only [mvd, h', ite_true, hWa g τ (by tauto), sg_not]
          push_cast [Nat.cast_sub (by omega : g ≤ e)]; ring
        have hS0 : ∀ τ ∈ S, τ ≠ 0 ∧ τ ∉ O ∧ τ ≠ Y := fun τ h => by
          refine ⟨?_, ?_, ?_⟩
          · have := hS τ h; omega
          · intro h'; rw [hOm] at h'; have := hS τ h; omega
          · rintro rfl; exact hYS h
        -- drag `X`
        have a5 := dragX V4 c4
          (by rw [v4n X hX0 hXO, v3n X hX0 hXO hXY, hWa g X (by tauto), v40, hXV])
          (fun τ h => by
            obtain ⟨x, y, z⟩ := hS0 τ h
            rw [v4n τ x y, v3n τ x y z, hWa g τ (by tauto), v40, (hS τ h).2.2])
        have eW : mvd (O ∪ insert X S) (sg r * e) V4 = W (g + 1) := by
          funext τ
          by_cases t0 : τ = 0
          · subst t0; rw [hW0]; simp only [mvd, true_or, ite_true, v40]; push_cast; ring
          by_cases tO : τ ∈ O
          · rw [hWa _ τ (by tauto)]
            simp only [mvd, Finset.mem_union, tO, true_or, or_true, ite_true, v4O τ tO]
            push_cast; ring
          by_cases tY : τ = Y
          · subst tY
            rw [hWY]
            simp only [mvd, Finset.mem_union, Finset.mem_insert, t0, tO, hXY.symm, hYS, or_self,
              ite_false]
            rw [v4n τ t0 tO, v3a τ (by tauto), v1n τ t0 tO, hWY]; push_cast; ring
          by_cases tX : τ = X ∨ τ ∈ S
          · rw [hWa _ τ (by tauto)]
            simp only [mvd, Finset.mem_union, Finset.mem_insert, tX, or_true, ite_true]
            rw [v4n τ t0 tO, v3n τ t0 tO tY, hWa _ τ (by tauto)]; push_cast; ring
          · simp only [mvd, Finset.mem_union, Finset.mem_insert, tX, t0, tO, or_self, ite_false]
            rw [v4n τ t0 tO, v3n τ t0 tO tY]
            simp only [hWdef, tX, t0, tO, tY, or_self, ite_false]
        rw [eW] at a5
        refine MR.to (run_wh_step (by omega) ?_ (run_seq hk a1 (run_seq hk a2 (run_seq hk a3
          (run_seq hk a4 a5)))) (ihn (g + 1) (by omega))) rfl ?_
        · simp only [L, hWY, hW0, Option.some.injEq, decide_eq_false_iff_not, add_right_inj]
          intro h
          have := sg_mul_inj r h
          have h' : (e : ℤ) * (g + 1) = e * g + e := by ring
          omega
        · obtain ⟨f, rfl⟩ : ∃ f, e = g + f := ⟨e - g, by omega⟩
          have : (g + f - g) * U k s + (g + 1) * U k s = (g + f + 1) * U k s := by
            rw [Nat.add_sub_cancel_left]; ring
          have h3 : (g + f + 3) * U k s = (g + f + 1) * U k s + 2 * U k s := by ring
          rw [add_mul n 1, h3]
          omega
    have fin := loop e 0 (by omega)
    refine MR.to (V1 := W e) ?_ ?_ ?_ (n := c + (e * (2 * c + (e + 3) * U k s) + 1) + 1)
    · have := run_seq hk start fin
      simp only [hO, hX, hY] at this
      exact this
    · funext τ
      have hm : (τ = 0 ∨ τ ∈ own J (i + 1) ∪ S) ↔ (τ = 0 ∨ τ ∈ O ∨ τ = X ∨ τ ∈ S) ∨ τ = Y := by
        rw [Finset.mem_union, hOm, own, Finset.mem_Icc]
        constructor
        · rintro (h | h | h)
          · tauto
          · by_cases a : τ = X
            · tauto
            by_cases b : τ = Y
            · tauto
            · left; right; left; omega
          · tauto
        · rintro ((h | h | h | h) | h)
          · tauto
          · right; left; omega
          · right; left; omega
          · tauto
          · right; left; omega
      by_cases ha : τ = 0 ∨ τ ∈ O ∨ τ = X ∨ τ ∈ S
      · rw [hWa _ _ ha]; simp only [mvd, hm, ha, true_or, ite_true, eD, ← he]; push_cast; ring
      by_cases hb : τ = Y
      · subst hb; rw [hWY]
        simp only [mvd, hm, or_true, ite_true, eD, ← he, hYV]; push_cast; ring
      · simp only [mvd, hm, ha, hb, or_self, ite_false, hWdef]
    · simp only [cD, ← he, ← hc]; omega

/-! ## 9. Doubling, start and one round -/

/-- `V` with the pebbles `1` and `2` at `a` and `b`. -/
def DD (V : ℕ → ℤ) (a b : ℤ) : ℕ → ℤ := fun τ => if τ = 1 then a else if τ = 2 then b else V τ

/-- Moving pebble `1`. -/
theorem DD_upd1 (V : ℕ → ℤ) (a b x : ℤ) : Function.update (DD V a b) 1 x = DD V x b := by
  funext τ
  by_cases h : τ = 1
  · subst h; simp [DD]
  · simp [DD, h]

/-- Moving pebble `2`. -/
theorem DD_upd2 (V : ℕ → ℤ) (a b x : ℤ) : Function.update (DD V a b) 2 x = DD V a x := by
  funext τ
  by_cases h : τ = 2
  · subst h; simp [DD]
  · simp [DD, h]

/-- The window at pebble `0` with size `s`: pebble `1` at distance `s`, all others at pebble `0`. -/
def St (k s : ℕ) (V : ℕ → ℤ) : Prop := V 1 = V 0 + s ∧ ∀ τ, 2 ≤ τ → τ < k → V τ = V 0

/-- Doubling the size of the window. -/
theorem run_dbl (hk : 3 ≤ k) {s : ℕ} {V : ℕ → ℤ} (h : St k s V) :
    ∃ V', MR k dbl V V' ((s + 1) * U k s) ∧ V' 0 = V 0 ∧ St k (2 * s) V' := by
  have hk2 : 2 ≤ k := by omega
  have hU : 4 * s + 24 ≤ U k s := by unfold U; rw [add_mul]; omega
  have loop : ∀ n j : ℕ, j + n = s → Run k (.wh 1 false (.seq (carry 2 true) (.seq (go 1 true)
      (.seq (carry 1 true) (.seq (go 2 false) (carry 2 true))))))
      (V 0 + 2 * j, L (DD V (V 0 + s + j) (V 0 + 2 * j)))
      (V 0 + 2 * s, L (DD V (V 0 + s + s) (V 0 + 2 * s))) (n * U k s + 1) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      obtain rfl : j = s := by omega
      refine (run_wh_done (by omega) ?_).to rfl (by omega)
      simp [L, DD]; ring
    | succ n ihn =>
      intro j hj
      have a1 := run_carry hk2 (by omega : 2 < k) true
        (V := DD V (V 0 + s + j) (V 0 + 2 * j)) (x := V 0 + 2 * j) (by simp [DD])
      rw [DD_upd2] at a1
      have a2 := run_go hk2 (by omega : 1 < k) true
        (DD V (V 0 + s + j) (V 0 + 2 * j + sg true)) n (V 0 + 2 * j + sg true)
        (by simp [DD, sg]; omega)
      have a3 := run_carry hk2 (by omega : 1 < k) true
        (V := DD V (V 0 + s + j) (V 0 + 2 * j + sg true)) rfl
      rw [DD_upd1] at a3
      have a4 := run_go hk2 (by omega : 2 < k) false
        (DD V (DD V (V 0 + s + j) (V 0 + 2 * j + sg true) 1 + sg true) (V 0 + 2 * j + sg true))
        (n + 1) (DD V (V 0 + s + j) (V 0 + 2 * j + sg true) 1 + sg true)
        (by simp [DD, sg]; omega)
      have a5 := run_carry hk2 (by omega : 2 < k) true
        (V := DD V (DD V (V 0 + s + j) (V 0 + 2 * j + sg true) 1 + sg true)
          (V 0 + 2 * j + sg true)) rfl
      rw [DD_upd2] at a5
      have a6 := ihn (j + 1) (by omega)
      refine (run_wh_step (by omega) ?_ (run_seq hk2 a1 (run_seq hk2 a2 (run_seq hk2 a3
        (run_seq hk2 a4 a5)))) (a6.src ?_)).to rfl ?_
      · simp [L, DD]; omega
      · have e1 : V 0 + 2 * (((j + 1 : ℕ)) : ℤ) = V 0 + 2 * j + 1 + 1 := by push_cast; ring
        have e2 : V 0 + s + (((j + 1 : ℕ)) : ℤ) = V 0 + s + j + 1 := by push_cast; ring
        rw [e1, e2]; simp [DD, sg]
      · rw [add_mul]; omega
  have b1 := loop s 0 (by omega)
  have b2 := run_fetch hk2 (by omega : 2 < k) (by omega)
    (V := DD V (V 0 + s + s) (V 0 + 2 * s)) (2 * s) (by simp [DD])
  rw [DD_upd2] at b2
  have e0 : DD V (V 0 + s + ((0 : ℕ) : ℤ)) (V 0 + 2 * ((0 : ℕ) : ℤ)) = V := by
    funext τ
    by_cases h1 : τ = 1
    · subst h1; simp [DD, h.1]
    by_cases h2 : τ = 2
    · subst h2; simp [DD, h.2 2 le_rfl (by omega)]
    · simp [DD, h1, h2]
  rw [e0] at b1
  refine ⟨DD V (V 0 + s + s) (V 0), ?_, by simp [DD], ?_, ?_⟩
  · refine ((run_seq hk2 b1 (b2.src ?_)).to ?_ ?_).src ?_
    · simp [DD]
    · simp [DD]
    · rw [add_mul]; omega
    · simp
  · simp [DD]; ring
  · intro τ h1 h2
    by_cases e : τ = 2
    · subst e; simp [DD]
    · have e1 : τ ≠ 1 := by omega
      simp [DD, e, e1, h.2 τ h1 h2]

/-- One sweep in direction `r`. -/
theorem run_sweep {J R s : ℕ} (hk : k = 2 + J + 2 * R) (hs : 1 ≤ s) (r : Bool)
    {V : ℕ → ℤ} (h : St k s V) :
    ∃ V', MR k (trav k J R r ∅) V V' (cD k J s R) ∧ V' 0 = V 0 + sg r * eD J s R ∧ St k s V' := by
  have h0 : mvd (own J R ∪ ∅) (sg r * eD J s R) V 0 = V 0 + sg r * eD J s R := by simp [mvd]
  have hm : ∀ τ, 1 ≤ τ → τ < k →
      mvd (own J R ∪ ∅) (sg r * eD J s R) V τ = V τ + sg r * eD J s R := fun τ a b => by
    have : τ ∈ own J R ∪ ∅ := by
      rw [Finset.union_empty, own, Finset.mem_Icc]; omega
    simp only [mvd, this, or_true, ite_true]
  refine ⟨_, run_trav (by omega) hs r R ∅ V (by simp) (by omega) h.1
    (fun τ a b => h.2 τ a (by omega)), h0, ?_, fun τ a b => ?_⟩
  · rw [h0, hm 1 le_rfl (by omega), h.1]; ring
  · rw [h0, hm τ (by omega) b, h.2 τ a b]

/-- The machine at the head of the main loop. -/
def Hd (k J R : ℕ) (V : ℕ → ℤ) : GC := enc k [.wh 0 true (round k J R)] (V 0, L V)

/-- The cost of a round, in instructions. -/
def cR (k J R s : ℕ) : ℕ :=
  cD k J s R + (s + 1) * U k s + (cD k J (2 * s) R + (2 * s + 1) * U k (2 * s)) + 4

/-- One round: the right turning point is reached at time `m1`, the end of the left sweep before
time `m2`, and the size is multiplied by `4`. -/
theorem round_step {J R s : ℕ} (hk : k = 2 + J + 2 * R) (hJ : 1 ≤ J) (hs : 1 ≤ s)
    {V : ℕ → ℤ} (h : St k s V) :
    ∃ m1 m2 V', ((gstep k)^[m1] (Hd k J R V)).pos = k * (V 0 + eD J s R) ∧ m1 ≤ m2 ∧
      m2 ≤ (2 * k + 2) * cR k J R s ∧ (gstep k)^[m2] (Hd k J R V) = Hd k J R V' ∧
      V' 0 = V 0 + eD J s R - eD J (2 * s) R ∧ St k (4 * s) V' := by
  obtain ⟨V1, r1, p1, s1⟩ := run_sweep hk hs true h
  obtain ⟨V2, r2, p2, s2⟩ := run_dbl (by omega) s1
  obtain ⟨V3, r3, p3, s3⟩ := run_sweep hk (by omega : 1 ≤ 2 * s) false s2
  obtain ⟨V4, r4, p4, s4⟩ := run_dbl (by omega) s3
  let W : P := .wh 0 true (round k J R)
  obtain ⟨n0, l0, e0⟩ := silent (k := k) (K := [W]) (K' := [round k J R, W]) (V 0, L V)
    (by simp only [ins, W]; omega) rfl rfl rfl
    (by simp only [ins, W, slot_mem (by omega : 0 < k)]; simp [L])
  obtain ⟨n1, l1, e1⟩ := silent (k := k) (K := [round k J R, W])
    (K' := [trav k J R true ∅, .seq dbl (.seq (trav k J R false ∅) dbl), W]) (V 0, L V)
    (by simp only [ins, round]; omega) rfl rfl rfl rfl
  obtain ⟨n2, l2, e2⟩ := r1 [.seq dbl (.seq (trav k J R false ∅) dbl), W]
  obtain ⟨n3, l3, e3⟩ := (run_seq (by omega) r2 (run_seq (by omega) r3 r4)) [W]
  refine ⟨n2 + (n1 + n0), n3 + (n2 + (n1 + n0)), V4, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, Hd, e0, e1, e2]
    simp only [enc, p1]; simp [sg]
  · calc n3 + (n2 + (n1 + n0)) ≤ _ := Nat.add_le_add l3 (Nat.add_le_add l2 (Nat.add_le_add l1 l0))
      _ = _ := by unfold cR; ring
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, Hd,
      e0, e1, e2, e3]; rfl
  · rw [p4, p3, p2, p1]; simp [sg]; ring
  · rw [show 4 * s = 2 * (2 * s) by ring]; exact s4

/-- Putting down the pebbles `0..n-1`. -/
theorem run_putN (hk : 2 ≤ k) (n : ℕ) : ∀ T : ℕ → Option ℤ, n ≤ k → (∀ τ < n, T τ = none) →
    Run k (putN n) (0, T) (0, fun τ => if τ < n then some 0 else T τ) (2 * n + 1) := by
  induction n with
  | zero => intro T _ _; exact (run_nil hk _).to (by simp) (by omega)
  | succ n ih =>
    intro T hn hT
    refine (run_seq hk (run_put (x := 0) (by omega : n < k) (hT n (by omega)))
      (ih _ (by omega) (fun τ h => ?_))).to ?_ (by omega)
    · rw [Function.update_of_ne (by omega)]; exact hT τ (by omega)
    · congr 1; funext τ
      by_cases e : τ = n
      · subst e; simp
      · rw [Function.update_of_ne e]
        simp only [(by omega : τ < n + 1 ↔ τ < n)]

/-- The start of the machine. -/
def G0 (p : P) : GC := ⟨0, [p], .out 0, ∅⟩

/-- The start: all pebbles at `0`, window size `1`. -/
theorem start_main {J R : ℕ} (hk : 2 ≤ k) :
    ∃ t0 V, (gstep k)^[t0] (G0 (main k J R)) = Hd k J R V ∧ St k 1 V ∧ V 0 = 0 := by
  let W : P := .wh 0 true (round k J R)
  have e0 : G0 (main k J R) = enc k [main k J R] (0, fun _ => none) := by
    have h : tp k (fun _ => none) = ∅ := by ext v; simp [mem_tp]
    simp [G0, enc, h]
  obtain ⟨n1, -, e1⟩ := silent (k := k) (K := [main k J R])
    (K' := [putN k, .seq (tok 1 true) W]) (0, fun _ => none)
    (by simp only [ins, main]; omega) rfl rfl rfl rfl
  obtain ⟨n2, -, e2⟩ := run_putN hk k (fun _ => none) le_rfl (fun _ _ => rfl)
    [.seq (tok 1 true) W]
  have e3 : enc k [.seq (tok 1 true) W] (0, fun τ => if τ < k then some 0 else none) =
      enc k [.seq (tok 1 true) W] (0, L (fun _ => 0)) := by
    simp only [enc]
    congr 1
    ext v
    simp only [mem_tp, L]
    refine exists_congr fun τ => and_congr_right fun h => ?_
    simp [h]
  obtain ⟨n4, -, e4⟩ := silent (k := k) (K := [.seq (tok 1 true) W])
    (K' := [tok 1 true, W]) (0, L (fun _ => 0)) (by simp only [ins]; omega) rfl rfl rfl rfl
  obtain ⟨n5, -, e5⟩ := run_tok hk (by omega : 1 < k) (by omega) true (V := fun _ => 0) 0
    (by simp) [W]
  refine ⟨n5 + (n4 + (n2 + n1)), Function.update (fun _ => 0) 1 1, ?_, ⟨by simp, ?_⟩, by simp⟩
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, e0,
      e1, e2, e3, e4, e5]
    simp [Hd, sg, W]
  · intro τ h _; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-! ## 10. Arithmetic of the distances and costs -/

/-- With `J` digits and `R` levels the distance is at least `s ^ (J 2 ^ R)`. -/
theorem eD_pow (J s : ℕ) (R : ℕ) : s ^ (J * 2 ^ R) ≤ eD J s R := by
  induction R with
  | zero => simp [eD]
  | succ R ih =>
    calc s ^ (J * 2 ^ (R + 1)) = s ^ (J * 2 ^ R) * s ^ (J * 2 ^ R) := by
          rw [← pow_add]; congr 1; ring
      _ ≤ eD J s R * (eD J s R + 1) := Nat.mul_le_mul ih (ih.trans (Nat.le_succ _))

/-- The distance is at least the size. -/
theorem eD_ge {J s : ℕ} (hJ : 1 ≤ J) (R : ℕ) : s ≤ eD J s R := by
  refine le_trans ?_ (eD_pow J s R)
  exact Nat.le_self_pow (Nat.mul_pos hJ (by positivity)).ne' s

/-- Doubling the size at least doubles the distance. -/
theorem eD_two_le {J s : ℕ} (hJ : 1 ≤ J) (R : ℕ) : 2 * eD J s R ≤ eD J (2 * s) R := by
  induction R with
  | zero =>
    simp only [eD, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
  | succ R ih =>
    simp only [eD]
    calc 2 * (eD J s R * (eD J s R + 1)) = 2 * eD J s R * (eD J s R + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

/-- The growth factor of `eD` when `s` doubles. -/
def BB (J : ℕ) : ℕ → ℕ
  | 0 => 2 ^ J
  | i + 1 => BB J i * BB J i

/-- The growth factor is positive. -/
theorem BB_pos (J R : ℕ) : 1 ≤ BB J R := by
  induction R with
  | zero => exact Nat.one_le_two_pow
  | succ R ih => exact Nat.mul_pos ih ih

/-- Doubling the size multiplies the distance by at most a constant. -/
theorem eD_le_BB (J s : ℕ) (R : ℕ) : eD J (2 * s) R ≤ BB J R * eD J s R := by
  induction R with
  | zero => simp [eD, BB, mul_pow]
  | succ R ih =>
    simp only [eD, BB]
    have := BB_pos J R
    calc _ ≤ (BB J R * eD J s R) * (BB J R * eD J s R + BB J R) := Nat.mul_le_mul ih (by omega)
      _ = _ := by ring

/-- The constant of `cD`. -/
def AA (J : ℕ) : ℕ → ℕ
  | 0 => 2 * J + 1
  | i + 1 => 2 * AA J i + 4

/-- All levels cost `O(U k s)` per step. -/
theorem cD_le (k : ℕ) {J s : ℕ} (hJ : 1 ≤ J) (hs : 1 ≤ s) (R : ℕ) :
    cD k J s R ≤ AA J R * (U k s * eD J s R) := by
  induction R with
  | zero => simp only [cD, eD, AA]; rw [← mul_assoc]; exact cI_le k hs J
  | succ R ih =>
    have he : 1 ≤ eD J s R := hs.trans (eD_ge hJ R)
    have hU : 2 ≤ U k s := by unfold U; omega
    simp only [cD, eD, AA]
    generalize cD k J s R = c at *
    generalize eD J s R = e at *
    generalize U k s = u at *
    generalize AA J R = a at *
    have h1 : 2 ≤ u * e := by nlinarith
    calc c + e * (2 * c + (e + 3) * u) + 2
        ≤ a * (u * e) + e * (2 * (a * (u * e)) + (e + 3) * u) + u * e := by gcongr
      _ ≤ (2 * a + 4) * (u * (e * (e + 1))) := by
        have : (2 * a + 4) * (u * (e * (e + 1))) = a * (u * e) +
          e * (2 * (a * (u * e)) + (e + 3) * u) + u * e + (a * (u * e) + 3 * (u * e * e)) := by ring
        omega

/-- The unit is `O(s)` for fixed `k`. -/
theorem U_le (k : ℕ) {s : ℕ} (hs : 1 ≤ s) : U k s ≤ 36 * (k + 1) * s := by
  unfold U
  calc (k + 1) * (4 * s + 12) + 20 ≤ (k + 1) * (4 * s + 12 * s) + 20 * ((k + 1) * s) := by
        have : 1 ≤ (k + 1) * s := Nat.mul_pos (by omega) hs
        gcongr
        · omega
        · omega
    _ = _ := by ring

/-- A round of size `s` costs `O(s eD J s R)`. -/
theorem cR_le (k : ℕ) {J : ℕ} (hJ : 1 ≤ J) (R : ℕ) :
    ∃ Q, ∀ s, 1 ≤ s → cR k J R s ≤ Q * (s * eD J s R) := by
  refine ⟨AA J R * (36 * (k + 1)) + 2 * (36 * (k + 1)) +
    (AA J R * (36 * (k + 1) * 2 * BB J R) + 3 * (36 * (k + 1) * 2)) + 4, fun s hs => ?_⟩
  have he := eD_ge (s := s) hJ R
  have h1 := cD_le k hJ hs R
  have h2 := cD_le k hJ (by omega : 1 ≤ 2 * s) R
  have h3 := U_le k hs
  have h4 := U_le k (by omega : 1 ≤ 2 * s)
  have h5 := eD_le_BB J s R
  unfold cR
  generalize eD J s R = e at *
  have h6 : 1 ≤ s * e := Nat.mul_pos hs (by omega)
  have g1 : cD k J s R ≤ AA J R * (36 * (k + 1) * s * e) := h1.trans (by gcongr)
  have g2 : (s + 1) * U k s ≤ (2 * e) * (36 * (k + 1) * s) := Nat.mul_le_mul (by omega) h3
  have g3 : cD k J (2 * s) R ≤ AA J R * (36 * (k + 1) * (2 * s) * (BB J R * e)) :=
    h2.trans (by gcongr)
  have g4 : (2 * s + 1) * U k (2 * s) ≤ (3 * e) * (36 * (k + 1) * (2 * s)) :=
    Nat.mul_le_mul (by omega) h4
  calc _ ≤ AA J R * (36 * (k + 1) * s * e) + (2 * e) * (36 * (k + 1) * s) +
        (AA J R * (36 * (k + 1) * (2 * s) * (BB J R * e)) + (3 * e) * (36 * (k + 1) * (2 * s))) +
        4 * (s * e) := by gcongr; omega
    _ = _ := by ring

/-! ## 11. The rounds reach every distance -/

/-- The start of round `n`: its size is `4 ^ n`, the agent is on the left at most half a sweep
from `0`, and the time so far is of the order of the round. -/
theorem rounds {J R : ℕ} (hk : k = 2 + J + 2 * R) (hJ : 1 ≤ J) :
    ∃ Q, ∀ n : ℕ, ∃ t V, (gstep k)^[t] (G0 (main k J R)) = Hd k J R V ∧ St k (4 ^ n) V ∧
      V 0 ≤ 0 ∧ 2 * (-V 0) ≤ eD J (4 ^ n) R ∧ t ≤ Q * (4 ^ n * eD J (4 ^ n) R) ∧
      (2 * k + 2) * cR k J R (4 ^ n) ≤ Q * (4 ^ n * eD J (4 ^ n) R) := by
  obtain ⟨Q, hQ⟩ := cR_le k hJ R
  obtain ⟨t0, V0, h0, hs0, hz⟩ := start_main (J := J) (R := R) (by omega : 2 ≤ k)
  have hc : ∀ n : ℕ, (2 * k + 2) * cR k J R (4 ^ n) ≤
      (t0 + (2 * k + 2) * Q) * (4 ^ n * eD J (4 ^ n) R) := fun n => by
    refine (Nat.mul_le_mul_left _ (hQ _ (Nat.one_le_pow _ _ (by omega)))).trans ?_
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  refine ⟨t0 + (2 * k + 2) * Q, fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨t0, V0, h0, by simpa using hs0, hz.le, by rw [hz]; simp, ?_, hc 0⟩
    have : 1 ≤ 4 ^ 0 * eD J (4 ^ 0) R := Nat.mul_pos (by simp) (eD_ge hJ R)
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ this)
  | succ n ih =>
    obtain ⟨t, V, h1, h2, h3, h4, h5, h6⟩ := ih
    obtain ⟨m1, m2, V', g1, g2, g3, g4, g5, g6⟩ :=
      round_step hk hJ (Nat.one_le_pow _ _ (by omega)) h2
    have k1 := eD_two_le (s := 4 ^ n) hJ R
    have k2 := eD_two_le (s := 2 * 4 ^ n) hJ R
    have k3 : 2 * (2 * 4 ^ n) = 4 ^ (n + 1) := by ring
    rw [k3] at k2
    refine ⟨m2 + t, V', by rw [Function.iterate_add_apply, h1, g4], ?_, by omega, by omega, ?_,
      hc (n + 1)⟩
    · rwa [show 4 ^ (n + 1) = 4 * 4 ^ n by ring]
    · have k4 : 4 ^ n * eD J (4 ^ n) R + 4 ^ n * eD J (4 ^ n) R ≤
          4 ^ (n + 1) * eD J (4 ^ (n + 1)) R := by
        rw [← mul_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)
      calc m2 + t ≤ _ := Nat.add_le_add (g3.trans h6) h5
        _ ≤ _ := by rw [← mul_add]; exact Nat.mul_le_mul_left _ k4

/-- A walk on the line meets every point between its start and a later position. -/
theorem ivt {f : ℕ → ℤ} (h0 : f 0 = 0) (h1 : ∀ t, f (t + 1) ≤ f t + 1) {z : ℤ} (hz : 0 ≤ z)
    (t : ℕ) (ht : z ≤ f t) : ∃ t' ≤ t, f t' = z := by
  induction t with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ t ih =>
    by_cases h : z ≤ f t
    · obtain ⟨t', a, b⟩ := ih h; exact ⟨t', by omega, b⟩
    · exact ⟨t + 1, le_rfl, by have := h1 t; omega⟩

/-- By the end of round `n` every cell within half its first sweep has been visited. -/
theorem reach {J R : ℕ} (hk : k = 2 + J + 2 * R) (hJ : 1 ≤ J) :
    ∃ Q, ∀ (n : ℕ) (z : ℤ), 2 * z.natAbs ≤ eD J (4 ^ n) R →
      ∃ t ≤ Q * (4 ^ n * eD J (4 ^ n) R), ((gstep k)^[t] (G0 (main k J R))).pos = z := by
  obtain ⟨Q, hQ⟩ := rounds hk hJ
  refine ⟨2 * Q, fun n z hz => ?_⟩
  obtain ⟨t, V, h1, h2, h3, h4, h5, h6⟩ := hQ n
  obtain ⟨m1, m2, V', g1, g2, g3, g4, g5, g6⟩ :=
    round_step hk hJ (Nat.one_le_pow _ _ (by omega)) h2
  have k1 := eD_two_le (s := 4 ^ n) hJ R
  have hstep : ∀ t, ((gstep k)^[t + 1] (G0 (main k J R))).pos ≤
      ((gstep k)^[t] (G0 (main k J R))).pos + 1 ∧
      -((gstep k)^[t + 1] (G0 (main k J R))).pos ≤
      -((gstep k)^[t] (G0 (main k J R))).pos + 1 := fun t => by
    rw [Function.iterate_succ_apply']
    generalize (gstep k)^[t] (G0 (main k J R)) = c
    simp only [gstep, sg]; split <;> omega
  have hT : m2 + t ≤ 2 * Q * (4 ^ n * eD J (4 ^ n) R) := by
    have := g3.trans h6
    rw [mul_assoc]; omega
  have hk1 : (1 : ℤ) ≤ k := by omega
  rcases le_or_gt 0 z with h | h
  · obtain ⟨t', a, b⟩ := ivt (f := fun t => ((gstep k)^[t] (G0 (main k J R))).pos) rfl
      (fun t => (hstep t).1) h (m1 + t) (by
        show z ≤ ((gstep k)^[m1 + t] (G0 (main k J R))).pos
        rw [Function.iterate_add_apply, h1, g1]
        have : z ≤ V 0 + eD J (4 ^ n) R := by omega
        nlinarith)
    exact ⟨t', by omega, b⟩
  · obtain ⟨t', a, b⟩ := ivt (f := fun t => -((gstep k)^[t] (G0 (main k J R))).pos) rfl
      (fun t => (hstep t).2) (by omega : 0 ≤ -z) (m2 + t) (by
        show -z ≤ -((gstep k)^[m2 + t] (G0 (main k J R))).pos
        rw [Function.iterate_add_apply, h1, g4]
        simp only [Hd, enc]
        have : V' 0 ≤ z := by omega
        nlinarith)
    exact ⟨t', by omega, neg_inj.1 b⟩

/-! ## 12. The machine is a finite-state agent -/

/-- The stacks met while `p` runs above `K`. -/
def Rs : P → List P → Set (List P)
  | .seq p q, K => {.seq p q :: K} ∪ Rs p (q :: K) ∪ Rs q K
  | .wh τ b p, K => {.wh τ b p :: K} ∪ Rs p (.wh τ b p :: K)
  | .nil, K => {.nil :: K}
  | .mv r, K => {.mv r :: K}
  | .put τ, K => {.put τ :: K}
  | .del τ, K => {.del τ :: K}

/-- The start stack is met. -/
theorem Rs_head (p : P) (K : List P) : p :: K ∈ Rs p K := by
  cases p <;> simp [Rs]

/-- Finitely many stacks are met. -/
theorem Rs_finite (p : P) : ∀ K, (Rs p K).Finite := by
  induction p with
  | seq p q ihp ihq => intro K; exact ((Set.finite_singleton _).union (ihp _)).union (ihq _)
  | wh τ b p ih => intro K; exact (Set.finite_singleton _).union (ih _)
  | _ => intro K; exact Set.finite_singleton _

/-- The stacks met are closed under the instructions, up to the end of the program. -/
theorem Rs_closed (p : P) : ∀ K, ∀ x ∈ Rs p K, ∀ b, (ins k x).nx b ∈ Rs p K ∨
    (ins k x).nx b = K := by
  induction p with
  | seq p q ihp ihq =>
    intro K x hx b
    rcases hx with (hx | hx) | hx
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact Or.inl (Or.inl (Or.inr (Rs_head p _)))
    · rcases ihp _ x hx b with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · rw [h]; exact Or.inl (Or.inr (Rs_head q _))
    · rcases ihq _ x hx b with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | wh τ b' p ih =>
    intro K x hx b
    rcases hx with hx | hx
    · rw [Set.mem_singleton_iff] at hx; subst hx
      simp only [ins]
      split
      · exact Or.inl (Or.inr (Rs_head p _))
      · exact Or.inr rfl
    · rcases ih _ x hx b with h | h
      · exact Or.inl (Or.inr h)
      · rw [h]; exact Or.inl (Or.inl rfl)
  | mv r =>
    intro K x hx b
    rw [Rs, Set.mem_singleton_iff] at hx; subst hx
    cases r <;> exact Or.inr rfl
  | _ =>
    intro K x hx b
    rw [Rs, Set.mem_singleton_iff] at hx; subst hx
    exact Or.inr rfl

/-- The control states met by the run of `p`. -/
def Qs (k : ℕ) (p : P) : Set (List P × Ph) :=
  {q | (q.1 ∈ Rs p [] ∨ q.1 = []) ∧ match q.2 with
    | .out i => i ≤ (ins k q.1).a
    | .bk i _ => i ≤ (ins k q.1).m}

/-- Finitely many control states are met. -/
theorem Qs_finite (k : ℕ) (p : P) : (Qs k p).Finite := by
  have h : (Rs p [] ∪ {[]}).Finite := (Rs_finite p []).union (Set.finite_singleton _)
  refine (h.biUnion (t := fun x => (fun i => (x, Ph.out i)) '' Set.Iic (ins k x).a ∪
    (fun y : ℕ × Bool => (x, Ph.bk y.1 y.2)) '' (Set.Iic (ins k x).m ×ˢ Set.univ))
    (fun x _ => ((Set.finite_Iic _).image _).union
      (((Set.finite_Iic _).prod Set.finite_univ).image _))).subset ?_
  rintro ⟨x, ph⟩ ⟨h1, h2⟩
  refine Set.mem_biUnion (x := x) h1 ?_
  cases ph with
  | out i => exact Or.inl ⟨i, h2, rfl⟩
  | bk i b => exact Or.inr ⟨(i, b), ⟨h2, trivial⟩, rfl⟩

/-- The control states met are closed under the transitions. -/
theorem Qs_closed (p : P) (q : List P × Ph) (hq : q ∈ Qs k p) (h : Bool) :
    gnext k q.1 q.2 h ∈ Qs k p := by
  obtain ⟨x, ph⟩ := q
  obtain ⟨h1, h2⟩ := hq
  cases ph with
  | out i =>
    simp only [gnext]
    split
    · rename_i hi; exact ⟨h1, hi⟩
    · exact ⟨h1, le_refl (ins k x).m⟩
  | bk i b =>
    cases i with
    | zero =>
      refine ⟨?_, Nat.zero_le _⟩
      rcases h1 with h1 | h1
      · exact Rs_closed p [] x h1 b
      · simp only at h1; subst h1; exact Or.inr rfl
    | succ i => exact ⟨h1, Nat.le_of_succ_le h2⟩

/-- The program machine as a finite-state agent with the same positions. -/
theorem exists_agent (k : ℕ) (p : P) : ∃ (K : ℕ) (A : FSAgent K), ∀ t,
    (frun A (some k) t).pos = ((gstep k)^[t] (G0 p)).pos := by
  classical
  have : Fintype (Qs k p) := (Qs_finite k p).fintype
  let e := Fintype.equivFin (Qs k p)
  have h0 : ([p], Ph.out 0) ∈ Qs k p := ⟨Or.inl (Rs_head p []), Nat.zero_le _⟩
  let A : FSAgent (Fintype.card (Qs k p)) :=
    ⟨e ⟨_, h0⟩, fun s h _ =>
      ⟨e ⟨_, Qs_closed p _ (e.symm s).2 h⟩, gwrite k (e.symm s).1.1 (e.symm s).1.2 h,
        gright k (e.symm s).1.1 (e.symm s).1.2, false⟩⟩
  refine ⟨_, A, fun t => ?_⟩
  suffices H : (frun A (some k) t).pos = ((gstep k)^[t] (G0 p)).pos ∧
      (e.symm (frun A (some k) t).state).1 =
        (((gstep k)^[t] (G0 p)).st, ((gstep k)^[t] (G0 p)).ph) ∧
      (frun A (some k) t).tape = ((gstep k)^[t] (G0 p)).tape ∧
      (frun A (some k) t).halted = false from H.1
  induction t with
  | zero => exact ⟨rfl, by simp [frun, finit, A, G0], rfl, rfl⟩
  | succ t ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    rw [Function.iterate_succ_apply']
    generalize (gstep k)^[t] (G0 p) = c at *
    have hs : frun A (some k) (t + 1) = fact A (some k) (frun A (some k) t) :=
      fstep_of_active A _ i4
    rw [hs]
    generalize frun A (some k) t = f at *
    obtain ⟨fp, fs, ft, fh⟩ := f
    simp only at i1 i2 i3 i4
    subst i1 i3
    refine ⟨?_, ?_, ?_, rfl⟩
    · simp only [fact, srcOut, A, i2, gstep, sg]
      cases gright k c.st c.ph <;> simp [sub_eq_add_neg]
    · simp only [fact, srcOut, A, Equiv.symm_apply_apply, i2, gstep]
    · simp only [fact, srcOut, A, i2, gstep, newTape, hasSupply, wr, decide_eq_true_eq]

/-! ## 13. Theorem 7 -/

/-- A visit at time `t` bounds the first-hit cost by `t`. -/
theorem hit_le {K : ℕ} {A : FSAgent K} {z : ℤ} {t : ℕ} (h : (frun A (some k) t).pos = z) :
    ∃ T ≤ t, hitCost A (some k) z = some T := by
  classical
  have hex : ∃ t, (frun A (some k) t).pos = z := ⟨t, h⟩
  obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.1 (hitCost_ne_none hex)
  refine ⟨T, ?_, hT⟩
  by_contra hlt
  exact ((firstHit_eq_some_iff _ _ _).1 hT).2 t (by omega) h

/-- **The common bound.** With `k = 2 + J + 2 R` pebbles one agent solves the problem with
`W ^ q ≤ C ^ q d ^ (q + 1)` for all large `d` and every `1 ≤ q ≤ J 2 ^ R`. -/
theorem main_bound {J R : ℕ} (hk : k = 2 + J + 2 * R) (hJ : 1 ≤ J) :
    ∃ (K : ℕ) (A : FSAgent K), Solves A (some k) ∧ ∃ C d₀ : ℕ, ∀ d ≥ d₀,
      ∃ T, worstHit A (some k) d = some T ∧
        ∀ q, 1 ≤ q → q ≤ J * 2 ^ R → T ^ q ≤ C ^ q * d ^ (q + 1) := by
  obtain ⟨Q, hQ⟩ := reach hk hJ
  obtain ⟨K, A, hA⟩ := exists_agent k (main k J R)
  have hex : ∀ d : ℕ, ∃ n : ℕ, 2 * d ≤ eD J (4 ^ n) R := fun d =>
    ⟨2 * d, ((Nat.lt_pow_self (by omega)).le).trans
      (eD_ge hJ R)⟩
  have hit : ∀ (n : ℕ) (z : ℤ), 2 * z.natAbs ≤ eD J (4 ^ n) R →
      ∃ T ≤ Q * (4 ^ n * eD J (4 ^ n) R), hitCost A (some k) z = some T := fun n z hz => by
    obtain ⟨t, ht, hp⟩ := hQ n z hz
    obtain ⟨T, hT, h⟩ := hit_le (A := A) (k := k) ((hA t).trans hp)
    exact ⟨T, hT.trans ht, h⟩
  refine ⟨K, A, fun z => ?_, 4 * (Q * (4 * (BB J R * BB J R))), eD J 1 R + 1, fun d hd => ?_⟩
  · obtain ⟨n, hn⟩ := hex z.natAbs
    obtain ⟨T, -, h⟩ := hit n z hn
    rw [h]; simp
  · classical
    obtain ⟨n, hn, hmin⟩ : ∃ n, 2 * d ≤ eD J (4 ^ n) R ∧ ∀ m < n, ¬ 2 * d ≤ eD J (4 ^ m) R :=
      ⟨Nat.find (hex d), Nat.find_spec (hex d), fun m hm => Nat.find_min (hex d) hm⟩
    obtain ⟨a, ha, ha'⟩ := hit n d (by simpa using hn)
    obtain ⟨b, hb, hb'⟩ := hit n (-(d : ℤ)) (by simpa using hn)
    refine ⟨max a b, by unfold worstHit; rw [ha', hb'], fun q hq1 hq2 => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      rcases n with _ | m
      · simp only [pow_zero] at hn; omega
      · exact ⟨m, rfl⟩
    have hm := hmin m (by omega)
    have hs : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by omega)
    have h1 := eD_pow J (4 ^ m) R
    have h2 : eD J (4 ^ (m + 1)) R ≤ BB J R * BB J R * eD J (4 ^ m) R := by
      rw [show 4 ^ (m + 1) = 2 * (2 * 4 ^ m) by ring, mul_assoc]
      exact (eD_le_BB _ _ _).trans (Nat.mul_le_mul_left _ (eD_le_BB _ _ _))
    have h3 : max a b ≤ Q * (4 ^ (m + 1) * eD J (4 ^ (m + 1)) R) := max_le ha hb
    generalize eD J (4 ^ (m + 1)) R = e' at *
    generalize eD J (4 ^ m) R = e at *
    have hp : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
    rw [hp] at h3
    generalize 4 ^ m = s at *
    generalize BB J R * BB J R = B at *
    have h4 : max a b ≤ Q * (4 * B) * (s * e) := by
      calc _ ≤ Q * (4 * s * (B * e)) := h3.trans (by gcongr)
        _ = _ := by ring
    have h5 : s ^ q ≤ e := (Nat.pow_le_pow_right hs hq2).trans h1
    have h6 : 2 ^ (q + 1) ≤ 4 ^ q := by
      rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc (max a b) ^ q ≤ (Q * (4 * B) * (s * e)) ^ q := Nat.pow_le_pow_left h4 q
      _ = (Q * (4 * B)) ^ q * (s ^ q * e ^ q) := by
          rw [mul_pow (Q * (4 * B)), mul_pow s]
      _ ≤ (Q * (4 * B)) ^ q * (e * e ^ q) := by gcongr
      _ = (Q * (4 * B)) ^ q * e ^ (q + 1) := by rw [pow_succ']
      _ ≤ (Q * (4 * B)) ^ q * (2 * d) ^ (q + 1) := by gcongr; omega
      _ = 2 ^ (q + 1) * ((Q * (4 * B)) ^ q * d ^ (q + 1)) := by rw [mul_pow]; ring
      _ ≤ 4 ^ q * ((Q * (4 * B)) ^ q * d ^ (q + 1)) := Nat.mul_le_mul_right _ h6
      _ = _ := by rw [mul_pow 4]; ring

/-- `k` pebbles as `2 + J + 2 R` with `J ∈ {2, 3}`. -/
theorem split_k {k : ℕ} (hk : 4 ≤ k) :
    k = 2 + (2 + k % 2) + 2 * ((k - 4) / 2) := by omega

/-- **Theorem 7, `4 ≤ k ≤ 10`.** -/
theorem thm7Small_holds (k : ℕ) (h4 : 4 ≤ k) (h10 : k ≤ 10) : thm7Small k := by
  obtain ⟨K, A, hA, C, d₀, h⟩ := main_bound (split_k h4) (by omega)
  refine ⟨K, A, hA, C, d₀, fun d hd => ?_⟩
  obtain ⟨T, hT, hq⟩ := h d hd
  refine ⟨T, hT, ?_⟩
  have := hq (k - 2) (by omega) (by interval_cases k <;> simp)
  rwa [show k - 2 + 1 = k - 1 by omega] at this

/-- **Theorem 7, `k ≥ 11`.** -/
theorem thm7Large_holds (k : ℕ) (h11 : 11 ≤ k) : thm7Large k := by
  obtain ⟨K, A, hA, C, d₀, h⟩ := main_bound (split_k (by omega : 4 ≤ k)) (by omega)
  refine ⟨K, A, hA, C, d₀, fun d hd => ?_⟩
  obtain ⟨T, hT, hq⟩ := h d hd
  refine ⟨T, hT, (hq (4 ^ (k / 5)) (Nat.one_le_pow _ _ (by omega)) ?_).trans ?_⟩
  · calc 4 ^ (k / 5) = 2 ^ (2 * (k / 5)) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (1 + (k - 4) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 2 * 2 ^ ((k - 4) / 2) := by rw [pow_add, pow_one]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · gcongr
    exact Nat.le_mul_of_pos_right _ (by positivity)

/-- **Theorem 7** ([Dobrev2026Pebbles] p. 268), for each fixed number `k ≥ 4` of pebbles. -/
theorem thm7_holds : thm7 := ⟨thm7Small_holds, thm7Large_holds⟩

end MobilityMatters.Survey.TreasureHunt.Rows.LinePebblesMany
