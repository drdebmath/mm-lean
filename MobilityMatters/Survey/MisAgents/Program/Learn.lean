module

public import MobilityMatters.Survey.MisAgents.Program.Defs

@[expose] public section

/-!
# The program `disperseMIS`: every undecided agent learns its ports (hub task 2007, piece P5)

Proof outline (hub task 2529).  From the round `T0 = 3 c0` of dispersion (`k = n`, so every node
has exactly one agent, its owner) every agent is settled; it is at home in the rounds of slots 0
and 1, and in slot 2 it is at home or one port away (`LearnAux.pi_le`).  Every undecided agent
follows the same schedule `LearnAux.sched (t / 3)` (`LearnAux.sch_eq`), and block `r` starts at
cycle `r (r + 1)` (`LearnAux.block_start`), so every pair `(j, ph)` with `j ≤ J` recurs within
`5 √c + J² + 3 J + 6` cycles after cycle `c` (`LearnAux.occur`).  Two labels below `k + k²`
differ at a bit below `2 size k + 1` (`LearnAux.diff_bit`).  In a cycle where the label bit
makes `a` probe and the owner `b` of the neighbour through the least unknown port `p` of `a` stay
home, `a` reads `b` and learns `p` or becomes decided (`LearnAux.meet`).  Ports are learned in
increasing order (`LearnAux.step`, `LearnAux.iter`); solving `c ≤ A + 5 Δ √c` gives
`c ≤ 2 A + 25 Δ²` (`LearnAux.le_of_le_sqrt`).
-/

namespace MobilityMatters.Survey.MisAgents.Program

open MobilityMatters.Survey.Dispersion.IDDFS (St nb rv mv)
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)

variable {n D k : ℕ}



/-! ## The record level -/

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The schedule part of a record. -/
def LearnAux.sch (s : MSt) : ℕ × ℕ × Bool := (s.rb, s.rj, s.ph)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- `tick` on the schedule part. -/
def LearnAux.tickT (x : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  if x.2.2 = true then (if x.2.1 < x.1 then (x.1, x.2.1 + 1, false) else (x.1 + 1, 0, false))
  else (x.1, x.2.1, true)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The schedule part of `tick s` is the abstract tick `tickT` of the schedule part of `s`: `sch` extracts `(rb, rj, ph)`, and `tick` only changes those three fields, so the two commute. No hypotheses are needed. -/
theorem LearnAux.sch_tick (s : MSt) : sch (tick s) = tickT (sch s) := by
  unfold tick tickT sch
  by_cases h : s.ph = true <;> by_cases h' : s.rj < s.rb <;> simp [h, h']

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- `tick` advances only the schedule fields `rb`, `rj` and `ph`, so the round-modulo-3 field `slot` of the record is unchanged. No hypotheses are needed. -/
@[simp] theorem LearnAux.tick_slot (s : MSt) : (tick s).slot = s.slot := by unfold tick; split_ifs <;> rfl
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- `tick` advances only the schedule fields `rb`, `rj` and `ph`, so the ID-DFS walker record `dd` is unchanged. No hypotheses are needed. -/
@[simp] theorem LearnAux.tick_dd (s : MSt) : (tick s).dd = s.dd := by unfold tick; split_ifs <;> rfl
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- `tick` advances only the schedule fields `rb`, `rj` and `ph`, so the colour `col` is unchanged. No hypotheses are needed. -/
@[simp] theorem LearnAux.tick_col (s : MSt) : (tick s).col = s.col := by unfold tick; split_ifs <;> rfl
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- `tick` advances only the schedule fields `rb`, `rj` and `ph`, so the probe flag `away` is unchanged. No hypotheses are needed. -/
@[simp] theorem LearnAux.tick_away (s : MSt) : (tick s).away = s.away := by unfold tick; split_ifs <;> rfl
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- `tick` advances only the schedule fields `rb`, `rj` and `ph`, so the known-ports bitmask `known` is unchanged. No hypotheses are needed. -/
@[simp] theorem LearnAux.tick_known (s : MSt) : (tick s).known = s.known := by unfold tick; split_ifs <;> rfl
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- `tick` advances only the schedule fields `rb`, `rj` and `ph`, so the last-probe port `ptr` is unchanged. No hypotheses are needed. -/
@[simp] theorem LearnAux.tick_ptr (s : MSt) : (tick s).ptr = s.ptr := by unfold tick; split_ifs <;> rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Reading an owner changes only `col`, `known` or `ok` of the record (and does nothing when there is no owner), so the round-modulo-3 field `slot` is unchanged for every label `x`, record `s` and optional owner `o`. No hypotheses are needed. -/
@[simp] theorem LearnAux.seeOwner_slot (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) :
    (seeOwner x s o).slot = s.slot := by
  cases o with
  | none => rfl
  | some m => obtain ⟨y, o⟩ := m; simp only [seeOwner]; split_ifs <;> rfl
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Reading an owner changes only `col`, `known` or `ok` of the record (and does nothing when there is no owner), so the ID-DFS walker record `dd` is unchanged for every label `x`, record `s` and optional owner `o`. No hypotheses are needed. -/
@[simp] theorem LearnAux.seeOwner_dd (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) :
    (seeOwner x s o).dd = s.dd := by
  cases o with
  | none => rfl
  | some m => obtain ⟨y, o⟩ := m; simp only [seeOwner]; split_ifs <;> rfl
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Reading an owner changes only `col`, `known` or `ok` of the record (and does nothing when there is no owner), so the schedule block `rb` is unchanged for every label `x`, record `s` and optional owner `o`. No hypotheses are needed. -/
@[simp] theorem LearnAux.seeOwner_rb (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) :
    (seeOwner x s o).rb = s.rb := by
  cases o with
  | none => rfl
  | some m => obtain ⟨y, o⟩ := m; simp only [seeOwner]; split_ifs <;> rfl
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Reading an owner changes only `col`, `known` or `ok` of the record (and does nothing when there is no owner), so the schedule bit `rj` inside the block is unchanged for every label `x`, record `s` and optional owner `o`. No hypotheses are needed. -/
@[simp] theorem LearnAux.seeOwner_rj (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) :
    (seeOwner x s o).rj = s.rj := by
  cases o with
  | none => rfl
  | some m => obtain ⟨y, o⟩ := m; simp only [seeOwner]; split_ifs <;> rfl
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Reading an owner changes only `col`, `known` or `ok` of the record (and does nothing when there is no owner), so the schedule phase `ph` is unchanged for every label `x`, record `s` and optional owner `o`. No hypotheses are needed. -/
@[simp] theorem LearnAux.seeOwner_ph (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) :
    (seeOwner x s o).ph = s.ph := by
  cases o with
  | none => rfl
  | some m => obtain ⟨y, o⟩ := m; simp only [seeOwner]; split_ifs <;> rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Reading an owner (`seeOwner`) never clears a known port: if `h` says bit `p` of `s.known` is set, then bit `p` of the `known` mask of `seeOwner x s o` is still set, for every label `x` and optional owner `o`. With no owner the record is unchanged; with an owner `seeOwner` only sets (bitwise-or) bits of `known`/`ok` or changes the colour, so a set bit stays set. No hypothesis on `o` is needed. -/
theorem LearnAux.seeOwner_known (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) {p : ℕ}
    (h : s.known.testBit p = true) : (seeOwner x s o).known.testBit p = true := by
  cases o with
  | none => exact h
  | some m =>
    obtain ⟨y, o⟩ := m; simp only [seeOwner]
    split_ifs <;> simp [Nat.testBit_or, h]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The three possible outcomes of `goOut deg arr x s`, the slot-1 step of a settled undecided agent at home. Either `allOk deg s` holds (every port below `deg` is `ok`) and `goOut` makes the agent black and stays; or `goOut` leaves the record and action unchanged (`.stay`) — this covers both a non-probing cycle and a probing cycle with no target port; or there is a target port `p` with `target deg s = some p`, `probes x s = true` (the cycle probes) and `allOk deg s = false`, and `goOut` leaves by `p`, marking `away`, remembering `back := arr p` and setting `ptr := p`. -/
theorem LearnAux.goOut_cases (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : MSt) :
    (goOut deg arr x s = ({ s with col := .black }, .stay) ∧ allOk deg s = true) ∨
    goOut deg arr x s = (s, .stay) ∨
    ∃ p, target deg s = some p ∧ probes x s = true ∧ allOk deg s = false ∧
      goOut deg arr x s = ({ s with away := true, back := arr p, ptr := p }, .leave p) := by
  unfold goOut
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1⟩
  · cases ht : target deg s with
    | none => exact Or.inr (Or.inl rfl)
    | some p => exact Or.inr (Or.inr ⟨p, rfl, h2, by simpa using h1, rfl⟩)
  · exact Or.inr (Or.inl rfl)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- `goOut` preserves the parts of the record it does not act on: the first component of `goOut deg arr x s` has the same `slot`, `dd` (ID-DFS walker) and `known` mask as `s`, and the same schedule part `sch` (i.e. the same `rb`, `rj`, `ph`). This follows by case-splitting with `goOut_cases`: in every outcome only `col`, or `away`/`back`/`ptr`, change. -/
theorem LearnAux.goOut_fst (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : MSt) :
    (goOut deg arr x s).1.slot = s.slot ∧ (goOut deg arr x s).1.dd = s.dd ∧
    (goOut deg arr x s).1.known = s.known ∧ sch (goOut deg arr x s).1 = sch s := by
  rcases goOut_cases deg arr x s with ⟨h, _⟩ | h | ⟨p, -, -, -, h⟩ <;> rw [h] <;> simp [sch]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The `slot` of the record returned by `goOut deg arr x s` is unchanged; the first conjunct of `goOut_fst`. -/
@[simp] theorem LearnAux.goOut_slot (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : MSt) :
    (goOut deg arr x s).1.slot = s.slot := (goOut_fst deg arr x s).1
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The `dd` (ID-DFS walker record) of the record returned by `goOut deg arr x s` is unchanged; the second conjunct of `goOut_fst`. -/
@[simp] theorem LearnAux.goOut_dd (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : MSt) :
    (goOut deg arr x s).1.dd = s.dd := (goOut_fst deg arr x s).2.1
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The `known` mask of the record returned by `goOut deg arr x s` is unchanged; the third conjunct of `goOut_fst`. -/
@[simp] theorem LearnAux.goOut_known (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : MSt) :
    (goOut deg arr x s).1.known = s.known := (goOut_fst deg arr x s).2.2.1
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The schedule part `sch` (the pair `(rb, rj, ph)`) of the record returned by `goOut deg arr x s` is unchanged; the last conjunct of `goOut_fst`. -/
theorem LearnAux.goOut_sch (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : MSt) :
    sch (goOut deg arr x s).1 = sch s := (goOut_fst deg arr x s).2.2.2

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- If the head of the filtered list `l.filter f` is `some p`, then `p` is a member of the original list `l`: filtering only removes elements. The hypothesis `h` is the only input; no condition on `f` or on `p` is needed. -/
theorem LearnAux.mem_of_head?_filter {l : List ℕ} {f : ℕ → Bool} {p : ℕ}
    (h : (l.filter f).head? = some p) : p ∈ l := by
  rw [List.head?_filter] at h; exact List.mem_of_find?_eq_some h

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- A port returned by `target deg s` is below `deg`. The hypothesis `h : target deg s = some p` says `p` comes from `firstClear` (the least port below `deg` whose `known` bit is clear) or, failing that, from `nextPending`, and both search only `List.range deg`; hence `p ∈ List.range deg`, i.e. `p < deg`. -/
theorem LearnAux.target_lt {deg : ℕ} {s : MSt} {p : ℕ} (h : target deg s = some p) : p < deg := by
  unfold target nextPending at h
  split at h
  · rename_i q hq; cases h; exact List.mem_range.mp (mem_of_head?_filter hq)
  · split at h
    · rename_i q _ hq; cases h; exact List.mem_range.mp (mem_of_head?_filter hq)
    · exact List.mem_range.mp (mem_of_head?_filter h)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- `firstClear deg m` returns `some p` when `p < deg`, bit `p` of `m` is clear (`hm`), and every `q < p` has bit `q` set (`hlt`): `p` is the least clear port below `deg`, which is exactly what `firstClear` picks as the head of the filtered `List.range deg`. -/
theorem LearnAux.firstClear_eq {deg m p : ℕ} (hp : p < deg) (hm : m.testBit p = false)
    (hlt : ∀ q < p, m.testBit q = true) : firstClear deg m = some p := by
  unfold firstClear; rw [List.head?_filter, List.find?_range_eq_some]
  exact ⟨by simp [hm], List.mem_range.mpr hp, fun j hj => by simp [hlt j hj]⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- If the co-located multiset `O` contains an agent that is settled (`a.2.dd.set = true`) and not away (`a.2.away = false`), then `owner O ≠ none`: `owner` returns `some` (a chosen such agent) exactly when such an agent exists, which is the hypothesis `h`. -/
theorem LearnAux.owner_ne_none {O : Multiset (ℕ × MSt)}
    (h : ∃ a ∈ O, a.2.dd.set = true ∧ a.2.away = false) : owner O ≠ none := by
  unfold owner; simp [h]

/-! ### The rule, slot by slot -/

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The walker's step in slot 0. -/
noncomputable def LearnAux.ddOut (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × MSt) (O : Multiset (ℕ × MSt)) :
    St × AgentAct ℕ :=
  IDDFS.rule deg arr (me.1, me.2.dd) (O.map (fun a => (a.1, a.2.dd)))

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The rule in slot 0 (`h : me.2.slot = 0`): the agent runs the ID-DFS walker's rule `ddOut deg arr me O` on the dispersion parts and adopts its action, while its own record keeps every field except `slot` (advanced to `1` via `nextSlot`) and `dd` (replaced by the walker's new record). All other fields, including the schedule, colour and port masks, are carried over unchanged. -/
theorem LearnAux.rule_s0 {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)}
    (h : me.2.slot = 0) : rule deg arr me O =
      ({ me.2 with slot := 1, dd := (ddOut deg arr me O).1 }, (ddOut deg arr me O).2) := by
  simp only [rule, h, nextSlot]; rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The rule in slot 1 (`h : me.2.slot = 1`): the slot advances to `2`, and the agent stays unless it is settled and undecided. If `dd.set = false` (not yet settled) or `col ≠ .undec` (already decided), the record is unchanged except for the slot and the action is `.stay`; otherwise `goOut deg arr me.1 { me.2 with slot := 2 }` decides whether to turn black or leave by a target port. No hypothesis on `deg`, `arr`, `me.1` or `O` is needed. -/
theorem LearnAux.rule_s1 {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)}
    (h : me.2.slot = 1) : rule deg arr me O =
      if me.2.dd.set = false then ({ me.2 with slot := 2 }, .stay)
      else if me.2.col ≠ .undec then ({ me.2 with slot := 2 }, .stay)
      else goOut deg arr me.1 { me.2 with slot := 2 } := by
  simp only [rule, h, nextSlot]; rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The rule in slot 2 (`h : me.2.slot = 2`): the slot wraps to `0`. If `dd.set = false` (unsettled), the schedule is advanced with `tick` and the agent stays; if `col ≠ .undec` (decided), the record is unchanged except for the slot and the agent stays. For a settled undecided agent, if `away` then it reads the owner with `seeOwner`, clears `away`, applies `tick`, and leaves by `me.2.back`; if at home, it applies `hear`, then `tick`, and stays. No hypothesis on `deg`, `arr`, `me.1` or `O` is needed. -/
theorem LearnAux.rule_s2 {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)}
    (h : me.2.slot = 2) : rule deg arr me O =
      if me.2.dd.set = false then (tick { me.2 with slot := 0 }, .stay)
      else if me.2.col ≠ .undec then ({ me.2 with slot := 0 }, .stay)
      else if me.2.away then
        (tick { seeOwner me.1 { me.2 with slot := 0 } (owner O) with away := false },
          .leave me.2.back)
      else (tick (hear deg me.1 { me.2 with slot := 0 } O), .stay) := by
  simp only [rule, h, nextSlot]; rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- A slot below `3` is one of `0`, `1` or `2`: the only hypothesis is `h : s.slot < 3`, and the conclusion is the disjunction of the three cases used to split the rule by slot. -/
theorem LearnAux.slot3 {s : MSt} (h : s.slot < 3) : s.slot = 0 ∨ s.slot = 1 ∨ s.slot = 2 := by omega


open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Every branch of `rule` advances the slot by one modulo `3`: with no hypotheses on `deg`, `arr`, `me` or `O`, the `slot` of the returned record equals `nextSlot me.2.slot = (me.2.slot + 1) % 3`. -/
theorem LearnAux.rule_slot {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)} : (rule deg arr me O).1.slot = nextSlot me.2.slot := by
  simp only [rule]; split_ifs <;> simp [hear]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The away invariant of a record. -/
def LearnAux.Inv (s : MSt) : Prop := s.away = true → s.slot = 2 ∧ s.dd.set = true ∧ s.col = .undec

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Preservation of the away invariant `Inv` (defined above: `away = true` implies `slot = 2`, `dd.set = true` and `col = .undec`). The hypotheses are `hs : me.2.slot < 3` (so the slot is `0`, `1` or `2`) and `h : Inv me.2`; the conclusion is `Inv (rule deg arr me O).1`, i.e. the returned record is away only in slot `2`, while settled and undecided. No hypothesis on `deg`, `arr`, `me.1` or `O` is needed. -/
theorem LearnAux.rule_inv {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)} (hs : me.2.slot < 3) (h : Inv me.2) : Inv (rule deg arr me O).1 := by
  intro ha
  rcases slot3 hs with h0 | h0 | h0
  · rw [rule_s0 h0] at ha ⊢; have := (h ha).1; omega
  · rw [rule_s1 h0] at ha ⊢
    split_ifs at ha ⊢ with h1 h2
    · have := (h ha).1; omega
    · have := (h ha).1; omega
    · rcases goOut_cases deg arr me.1 { me.2 with slot := 2 } with ⟨he, _⟩ | he | ⟨p, -, -, -, he⟩ <;>
        rw [he] at ha ⊢
      · have := (h ha).1; omega
      · have := (h ha).1; omega
      · simp only [ne_eq, Bool.not_eq_false, not_not] at h1 h2
        exact ⟨rfl, h1, h2⟩
  · rw [rule_s2 h0] at ha ⊢
    split_ifs at ha ⊢ with h1 h2 h3
    · have := (h (by simpa using ha)).2.1; simp_all
    · have := (h (by simpa using ha)).2.2; simp_all
    · simp at ha
    · simp [hear] at ha; simp_all

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Settledness is preserved by one step of `rule`: if `hs : me.2.slot < 3` and `hset : me.2.dd.set = true`, then `(rule deg arr me O).1.dd.set = true`. In slot `0` this is the walker's settledness preservation; in slots `1` and `2` the `dd` field is not changed. No hypothesis on `deg`, `arr`, `me.1` or `O` is needed. -/
theorem LearnAux.rule_set {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)} (hs : me.2.slot < 3) (hset : me.2.dd.set = true) :
    (rule deg arr me O).1.dd.set = true := by
  rcases slot3 hs with h0 | h0 | h0
  · rw [rule_s0 h0, ddOut, IDDFS.rule_settled (me := (me.1, me.2.dd)) hset]; exact hset
  · rw [rule_s1 h0]; split_ifs <;> simp [hset]
  · rw [rule_s2 h0]; split_ifs <;> simp [hset, hear]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- A decided agent keeps its colour: if `hs : me.2.slot < 3` and `hc : me.2.col ≠ .undec`, then `(rule deg arr me O).1.col = me.2.col`. The slot-`0` walker step does not touch `col`, and in slots `1` and `2` the decided branch is taken before any step that could change the colour. No hypothesis on `deg`, `arr`, `me.1` or `O` is needed. -/
theorem LearnAux.rule_col {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)} (hs : me.2.slot < 3) (hc : me.2.col ≠ .undec) :
    (rule deg arr me O).1.col = me.2.col := by
  rcases slot3 hs with h0 | h0 | h0
  · rw [rule_s0 h0]
  · rw [rule_s1 h0]; split_ifs <;> rfl
  · rw [rule_s2 h0]; split_ifs <;> first | rfl | simp

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Known ports are never forgotten: if `hs : me.2.slot < 3` and `hp : me.2.known.testBit p = true` for a port `p`, then the returned record still has bit `p` of `known` set. Slots `0` and `1` leave `known` unchanged, and in slot `2` both `seeOwner` and `hear` only add bits to `known`. No hypothesis on `deg`, `arr`, `me.1` or `O` is needed. -/
theorem LearnAux.rule_known {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)} (hs : me.2.slot < 3) {p : ℕ} (hp : me.2.known.testBit p = true) :
    (rule deg arr me O).1.known.testBit p = true := by
  rcases slot3 hs with h0 | h0 | h0
  · rw [rule_s0 h0]; exact hp
  · rw [rule_s1 h0]; split_ifs <;> simp [hp]
  · rw [rule_s2 h0]; split_ifs
    · simp [hp]
    · exact hp
    · simp only [tick_known]; exact seeOwner_known _ _ _ hp
    · simp [hear, Nat.testBit_or, hp]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The schedule `sch` (the triple `(rb, rj, ph)`) of an undecided agent advances only at the end of slot `2`: if `hs : me.2.slot < 3` and `hc : me.2.col = .undec`, then `sch (rule deg arr me O).1` equals `tickT (sch me.2)` when `me.2.slot = 2` and `sch me.2` otherwise. In slots `0` and `1` the schedule fields are untouched (including inside `goOut`), and in slot `2` the step applies `tick`, whose schedule part is `tickT`. No hypothesis on `deg`, `arr`, `me.1` or `O` is needed. -/
theorem LearnAux.rule_sch {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)} (hs : me.2.slot < 3) (hc : me.2.col = .undec) :
    sch (rule deg arr me O).1 = if me.2.slot = 2 then tickT (sch me.2) else sch me.2 := by
  rcases slot3 hs with h0 | h0 | h0
  · rw [show (if me.2.slot = 2 then tickT (sch me.2) else sch me.2) = sch me.2 from
      ite_eq_right (by omega), rule_s0 h0]; simp [sch]
  · rw [show (if me.2.slot = 2 then tickT (sch me.2) else sch me.2) = sch me.2 from
      ite_eq_right (by omega), rule_s1 h0]
    split_ifs
    · simp [sch]
    · simp [sch]
    · rw [goOut_sch]; simp [sch]
  · rw [ite_eq_left h0, rule_s2 h0]
    split_ifs <;> first | (rw [sch_tick]; simp [sch, hear]) | simp_all

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The action of a settled agent satisfying `Inv`. The hypotheses are `hs : me.2.slot < 3`, `hset : me.2.dd.set = true` and `h : Inv me.2`. If the agent is at home (`away = false`), it either stays with `away` still `false`, or leaves: then the returned record has `away = true`, the action is `.leave` by the returned `ptr`, `back = arr ptr`, and `ptr < deg` (the `goOut` target case in slot `1`). If the agent is away, then by `Inv` it is in slot `2`, and the step clears `away` and returns by `me.2.back`. No hypothesis on `deg`, `arr`, `me.1` or `O` beyond those is needed. -/
theorem LearnAux.rule_act {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)} (hs : me.2.slot < 3) (hset : me.2.dd.set = true) (h : Inv me.2) :
    (me.2.away = false →
      ((rule deg arr me O).1.away = false ∧ (rule deg arr me O).2 = .stay) ∨
      ((rule deg arr me O).1.away = true ∧
        (rule deg arr me O).2 = .leave (rule deg arr me O).1.ptr ∧
        (rule deg arr me O).1.back = arr (rule deg arr me O).1.ptr ∧
        (rule deg arr me O).1.ptr < deg)) ∧
    (me.2.away = true →
      (rule deg arr me O).1.away = false ∧ (rule deg arr me O).2 = .leave me.2.back) := by
  rcases slot3 hs with h0 | h0 | h0
  · rw [rule_s0 h0, ddOut, IDDFS.rule_settled (me := (me.1, me.2.dd)) hset]
    refine ⟨fun ha => Or.inl ⟨ha, rfl⟩, fun ha => ?_⟩
    have := (h ha).1; omega
  · rw [rule_s1 h0]
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · split_ifs with h1 h2
      · exact Or.inl ⟨ha, rfl⟩
      · exact Or.inl ⟨ha, rfl⟩
      · rcases goOut_cases deg arr me.1 { me.2 with slot := 2 } with
          ⟨he, _⟩ | he | ⟨p, hp, -, -, he⟩ <;> rw [he]
        · exact Or.inl ⟨ha, rfl⟩
        · exact Or.inl ⟨ha, rfl⟩
        · exact Or.inr ⟨rfl, rfl, rfl, target_lt hp⟩
    · have := (h ha).1; omega
  · rw [rule_s2 h0]
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · split_ifs with h1 h2 h3
      · exact Or.inl ⟨by simpa using ha, rfl⟩
      · exact Or.inl ⟨ha, rfl⟩
      · simp_all
      · exact Or.inl ⟨by simpa [hear] using ha, rfl⟩
    · have h4 := h ha
      split_ifs with h1 h2
      · simp_all
      · simp_all
      · exact ⟨by simp, rfl⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- A settled undecided agent in slot `1` that probes and has a least unknown port goes out by that port, unless it turns black first. The hypotheses are `h0 : me.2.slot = 1`, `hset : me.2.dd.set = true`, `hc : me.2.col = .undec`, `hpr : probes me.1 me.2 = true`, and `hfc : firstClear deg me.2.known = some p` (`p` is the least port below `deg` whose `known` bit is clear). Then either the returned record is decided (`col ≠ .undec`, the `allOk` case of `goOut`, which sets `col` to `.black`), or the returned record has `away = true`, `ptr = p` and `col = .undec` (the `goOut` step leaves by the target, which is `firstClear` when it is `some p`). -/
theorem LearnAux.rule_go {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)} (h0 : me.2.slot = 1) (hset : me.2.dd.set = true) (hc : me.2.col = .undec)
    (hpr : probes me.1 me.2 = true) {p : ℕ} (hfc : firstClear deg me.2.known = some p) :
    (rule deg arr me O).1.col ≠ .undec ∨
      ((rule deg arr me O).1.away = true ∧ (rule deg arr me O).1.ptr = p ∧
        (rule deg arr me O).1.col = .undec) := by
  rw [rule_s1 h0]
  have e1 : ¬ (me.2.dd.set = false) := by simp [hset]
  have e2 : ¬ (me.2.col ≠ .undec) := by simp [hc]
  rw [ite_eq_right e1, ite_eq_right e2]
  unfold goOut
  by_cases hok : allOk deg { me.2 with slot := 2 } = true
  · left; rw [ite_eq_left hok]; simp
  · right; rw [ite_eq_right hok]
    have hp' : probes me.1 { me.2 with slot := 2 } = true := hpr
    rw [ite_eq_left hp']
    have ht : target deg { me.2 with slot := 2 } = some p := by
      unfold target; rw [show ({ me.2 with slot := 2 } : MSt).known = me.2.known from rfl, hfc]
    rw [ht]; exact ⟨rfl, rfl, hc⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- An agent in slot `1` that is at home stays at home when it cannot leave: the hypotheses are `h0 : me.2.slot = 1`, `haw : me.2.away = false`, and `hpr`, saying either `me.2.col ≠ .undec` (decided, so the decided branch stays) or `probes me.1 me.2 = false` (so `goOut` does not leave). The conclusion is `(rule deg arr me O).1.away = false`. The unsettled branch also stays, with `away` unchanged. No hypothesis on `deg`, `arr`, `me.1` or `O` beyond those is needed. -/
theorem LearnAux.rule_stay {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)} (h0 : me.2.slot = 1) (haw : me.2.away = false)
    (hpr : me.2.col ≠ .undec ∨ probes me.1 me.2 = false) :
    (rule deg arr me O).1.away = false := by
  rw [rule_s1 h0]
  split_ifs with h1 h2
  · exact haw
  · exact haw
  · unfold goOut
    split_ifs with h3 h4
    · exact haw
    · exfalso
      rcases hpr with hpr | hpr
      · exact h2 hpr
      · exact absurd h4 (by simpa [probes] using hpr)
    · exact haw

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- A settled, undecided agent that is away in slot `2` reads the owner. The hypotheses are `h0 : me.2.slot = 2`, `hset : me.2.dd.set = true`, `hc : me.2.col = .undec`, `haw : me.2.away = true` and `ho : owner O ≠ none`. The conclusion is that the returned record is either decided (`col ≠ .undec`) or has bit `me.2.ptr` of `known` set. No hypothesis on `deg`, `arr` or `me.1` beyond those is needed. -/
theorem LearnAux.rule_see {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)} (h0 : me.2.slot = 2) (hset : me.2.dd.set = true) (hc : me.2.col = .undec)
    (haw : me.2.away = true) (ho : owner O ≠ none) :
    (rule deg arr me O).1.col ≠ .undec ∨ (rule deg arr me O).1.known.testBit me.2.ptr = true := by
  rw [rule_s2 h0]
  have e1 : ¬ (me.2.dd.set = false) := by simp [hset]
  have e2 : ¬ (me.2.col ≠ .undec) := by simp [hc]
  rw [ite_eq_right e1, ite_eq_right e2, ite_eq_left haw]
  simp only [tick_col, tick_known]
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp ho
  rw [hm]; obtain ⟨y, o⟩ := m
  simp only [seeOwner]
  split_ifs
  · left; simp
  · right; simp
  · right; simp


/-! ## The schedule -/

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The record of an undecided agent's schedule after `c` cycles. -/
def LearnAux.sched (c : ℕ) : MSt := tick^[c] {}

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- One more cycle advances the schedule part of `sched c` by one abstract tick: `sch (sched (c + 1)) = tickT (sch (sched c))` for every `c : ℕ`. This follows from `sch_tick` and the definition of `sched` as `tick^[c] {}`. -/
theorem LearnAux.sch_sched_succ (c : ℕ) : sch (sched (c + 1)) = tickT (sch (sched c)) := by
  rw [sched, Function.iterate_succ_apply', sch_tick]; rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Within block `r`, starting from the hypothesis `hA : sch (sched (r * (r + 1))) = (r, 0, false)`, every `j ≤ r` occurs at the two consecutive cycles `r * (r + 1) + 2 * j` (with `ph = false`) and `r * (r + 1) + 2 * j + 1` (with `ph = true`), both with `rb = r` and `rj = j`. -/
theorem LearnAux.block (r : ℕ) (hA : sch (sched (r * (r + 1))) = (r, 0, false)) :
    ∀ j, j ≤ r → sch (sched (r * (r + 1) + 2 * j)) = (r, j, false) ∧
      sch (sched (r * (r + 1) + 2 * j + 1)) = (r, j, true) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : sch (sched (r * (r + 1) + 2 * 0)) = (r, 0, false) := by simpa using hA
    refine ⟨h0, ?_⟩
    rw [sch_sched_succ]; simp [hA, tickT]
  | succ j ih =>
    intro hj
    have h := (ih (by omega)).2
    have e : r * (r + 1) + 2 * (j + 1) = r * (r + 1) + 2 * j + 1 + 1 := by ring
    have h2 : sch (sched (r * (r + 1) + 2 * (j + 1))) = (r, j + 1, false) := by
      rw [e, sch_sched_succ, h]; simp [tickT, show j < r by omega]
    exact ⟨h2, by rw [sch_sched_succ, h2]; simp [tickT]⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Block `r` starts at cycle `r * (r + 1)`: `sch (sched (r * (r + 1))) = (r, 0, false)` for every `r : ℕ`. The successor case follows from `block` applied at the last index of block `r` and one further tick. -/
theorem LearnAux.block_start : ∀ r, sch (sched (r * (r + 1))) = (r, 0, false)
  | 0 => rfl
  | r + 1 => by
    have h := (block r (block_start r) r le_rfl).2
    have e : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * r + 1 + 1 := by ring
    rw [e, sch_sched_succ, h]; simp [tickT]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- **The pair `(j, b)` recurs** within `5 √c + J² + 3 J + 6` cycles after cycle `c`. -/
theorem LearnAux.occur (c J j : ℕ) (hj : j ≤ J) (b : Bool) :
    ∃ c', c ≤ c' ∧ c' ≤ c + 5 * Nat.sqrt c + J ^ 2 + 3 * J + 6 ∧
      (sched c').rj = j ∧ (sched c').ph = b := by
  set m := Nat.sqrt c with hm
  have hc : c < (m + 1) * (m + 1) := Nat.lt_succ_sqrt c
  have hm2 : m ^ 2 ≤ c := Nat.sqrt_le' c
  obtain ⟨r, hjr, hmr, hr⟩ : ∃ r, j ≤ r ∧ m + 1 ≤ r ∧ (r = m + 1 ∨ r ≤ J) := by
    rcases le_total j (m + 1) with h | h
    · exact ⟨m + 1, h, le_rfl, Or.inl rfl⟩
    · exact ⟨j, le_rfl, h, Or.inr hj⟩
  have hB := block r (block_start r) j hjr
  have hrr : (m + 1) * (m + 1) ≤ r * (r + 1) := by nlinarith
  have hup : r * (r + 1) + 2 * j + 1 ≤ c + 5 * m + J ^ 2 + 3 * J + 6 := by
    rcases hr with hr | hr
    · subst hr; nlinarith
    · nlinarith
  cases b
  · refine ⟨r * (r + 1) + 2 * j, by omega, by omega, ?_⟩
    have := hB.1; simp only [sch, Prod.mk.injEq] at this; exact ⟨this.2.1, this.2.2⟩
  · refine ⟨r * (r + 1) + 2 * j + 1, by omega, by omega, ?_⟩
    have := hB.2; simp only [sch, Prod.mk.injEq] at this; exact ⟨this.2.1, this.2.2⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Two distinct numbers below `2 ^ s` differ at a bit below `s`. -/
theorem LearnAux.diff_bit {x y s : ℕ} (hxy : x ≠ y) (hx : x < 2 ^ s) (hy : y < 2 ^ s) :
    ∃ j, j < s ∧ x.testBit j ≠ y.testBit j := by
  by_contra h
  apply hxy; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < s
  · exact by_contra fun hne => h ⟨i, hi, hne⟩
  · have hs : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hs), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hs)]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- A label below `k + k ^ 2` is below `2 ^ (2 * Nat.size k + 1)`. The hypothesis `h : x < k + k ^ 2` is the only input; the bound is expressed through `Nat.size k`, so such a label has a differing bit below `2 * Nat.size k + 1` by `diff_bit`. -/
theorem LearnAux.lab_bound (k x : ℕ) (h : x < k + k ^ 2) : x < 2 ^ (2 * Nat.size k + 1) := by
  have hk := Nat.lt_size_self k
  have e : 2 ^ (2 * Nat.size k + 1) = 2 * (2 ^ Nat.size k) ^ 2 := by ring
  rw [e]
  have h1 : 1 ≤ 2 ^ Nat.size k := Nat.one_le_two_pow
  nlinarith

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Solving `c ≤ A + B * Nat.sqrt c` for `c`: under the hypothesis `h : c ≤ A + B * Nat.sqrt c`, one has `c ≤ 2 * A + B ^ 2`. No other hypothesis on `c`, `A` or `B` is needed. -/
theorem LearnAux.le_of_le_sqrt {c A B : ℕ} (h : c ≤ A + B * Nat.sqrt c) : c ≤ 2 * A + B ^ 2 := by
  have h1 := Nat.sqrt_le' c
  have h2 : 2 * B * Nat.sqrt c ≤ B ^ 2 + Nat.sqrt c ^ 2 := two_mul_le_add_sq _ _
  nlinarith

/-! ## The run -/


open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The record of agent `i` at round `t + 1` is the first component of one `rule` step from its record at round `t`, with degree `R.G.degree (R.pos t i)`, arrival array `rv R.G (R.pos t i)`, label `R.lab i` and co-located multiset `mobs R.lab (R.pos t) (R.rc t) i`. This is the second component of `R.hstep t i`; no extra hypothesis is needed. -/
theorem LearnAux.rc_succ (R : DRun n D k) (t : ℕ) (i : Fin k) : R.rc (t + 1) i =
    (rule (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (mobs R.lab (R.pos t) (R.rc t) i)).1 := (R.hstep t i).2

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The position of agent `i` at round `t + 1` is obtained by moving from `R.pos t i` along the action of the same `rule` step as in `rc_succ`, via `mv R.G (R.pos t i)`. This is the first component of `R.hstep t i`; no extra hypothesis is needed. -/
theorem LearnAux.pos_succ (R : DRun n D k) (t : ℕ) (i : Fin k) : R.pos (t + 1) i = mv R.G (R.pos t i)
    (rule (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (mobs R.lab (R.pos t) (R.rc t) i)).2 := (R.hstep t i).1

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- In every run `R`, the slot of agent `i` at round `t` is `t % 3`, for all `t` and `i`. The initial record has slot `0`, and each `rule` step advances the slot by `nextSlot`, i.e. by one modulo `3`. -/
theorem LearnAux.slot_eq (R : DRun n D k) : ∀ t i, (R.rc t i).slot = t % 3 := by
  intro t
  induction t with
  | zero => intro i; rw [R.hinit]
  | succ t ih =>
    intro i; rw [rc_succ, rule_slot]; simp only [ih, nextSlot]; try omega

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The slot of agent `i` at round `t` is below `3`, since it equals `t % 3` by `slot_eq`. No extra hypothesis is needed. -/
theorem LearnAux.slot_lt (R : DRun n D k) (t : ℕ) (i : Fin k) : (R.rc t i).slot < 3 := by
  rw [slot_eq]; exact Nat.mod_lt _ (by norm_num)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The away invariant `Inv` holds for every agent `i` at every round `t` of the run `R`: `away = true` implies `slot = 2`, `dd.set = true` and `col = .undec`. It holds initially and is preserved by `rule_inv` at each step. -/
theorem LearnAux.inv_all (R : DRun n D k) : ∀ t i, Inv (R.rc t i) := by
  intro t
  induction t with
  | zero => intro i h; rw [R.hinit] at h; exact absurd h (by decide)
  | succ t ih => intro i; rw [rc_succ]; exact rule_inv ((slot_lt R) t i) (ih i)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- A decided colour is stable over one round: if `h : (R.rc t i).col ≠ .undec`, then `(R.rc (t + 1) i).col = (R.rc t i).col`. This follows from `rc_succ` and `rule_col`. -/
theorem LearnAux.col_succ (R : DRun n D k) {t : ℕ} {i : Fin k} (h : (R.rc t i).col ≠ .undec) :
    (R.rc (t + 1) i).col = (R.rc t i).col := by
  rw [rc_succ]; exact rule_col ((slot_lt R) t i) h

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
theorem LearnAux.col_le (R : DRun n D k) {t t' : ℕ} (htt : t ≤ t') {i : Fin k} (h : (R.rc t i).col ≠ .undec) :
    (R.rc t' i).col ≠ .undec := by
  induction t', htt using Nat.le_induction with
  | base => exact h
  | succ t' _ ih => rw [(col_succ R) ih]; exact ih

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
theorem LearnAux.known_le (R : DRun n D k) {t t' : ℕ} (htt : t ≤ t') {i : Fin k} {p : ℕ}
    (h : (R.rc t i).known.testBit p = true) : (R.rc t' i).known.testBit p = true := by
  induction t', htt using Nat.le_induction with
  | base => exact h
  | succ t' _ ih => rw [rc_succ]; exact rule_known ((slot_lt R) t' i) ih

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
theorem LearnAux.sch_eq (R : DRun n D k) : ∀ t i, (R.rc t i).col = .undec → sch (R.rc t i) = sch (sched (t / 3)) := by
  intro t
  induction t with
  | zero => intro i _; rw [R.hinit]; rfl
  | succ t ih =>
    intro i hc
    have hc0 : (R.rc t i).col = .undec := by
      by_contra h'; exact h' (by rw [← (col_succ R) h']; exact hc)
    rw [rc_succ, rule_sch ((slot_lt R) t i) hc0, (slot_eq R), ih i hc0]
    by_cases h2 : t % 3 = 2
    · rw [ite_eq_left h2, show (t + 1) / 3 = t / 3 + 1 by omega, sch_sched_succ]
    · rw [ite_eq_right h2, show (t + 1) / 3 = t / 3 by omega]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
theorem LearnAux.set_le (R : DRun n D k) {T0 : ℕ} (h0 : ∀ a, (R.rc T0 a).dd.set = true) {t : ℕ} (ht : T0 ≤ t) (i : Fin k) :
    (R.rc t i).dd.set = true := by
  induction t, ht using Nat.le_induction with
  | base => exact h0 i
  | succ t _ ih => rw [rc_succ]; exact rule_set ((slot_lt R) t i) ih

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Where an agent is, from the round of dispersion on: at home, or one port away. -/
def LearnAux.PI (R : DRun n D k) (T0 t : ℕ) (i : Fin k) : Prop :=
  ((R.rc t i).away = false → R.pos t i = R.pos T0 i) ∧
  ((R.rc t i).away = true → R.pos t i = nb R.G (R.pos T0 i) (R.rc t i).ptr ∧
    (R.rc t i).back = rv R.G (R.pos T0 i) (R.rc t i).ptr ∧
    (R.rc t i).ptr < R.G.degree (R.pos T0 i))

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
theorem LearnAux.pi_le (R : DRun n D k) {T0 : ℕ} (hT : T0 % 3 = 0) (h0 : ∀ a, (R.rc T0 a).dd.set = true) {t : ℕ}
    (ht : T0 ≤ t) (i : Fin k) : (PI R) T0 t i := by
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨fun _ => rfl, fun ha => ?_⟩
    have := ((inv_all R) T0 i ha).1; rw [(slot_eq R)] at this; omega
  | succ t htT ih =>
    have A := rule_act (deg := R.G.degree (R.pos t i)) (arr := rv R.G (R.pos t i))
      (me := (R.lab i, R.rc t i)) (O := mobs R.lab (R.pos t) (R.rc t) i)
      ((slot_lt R) t i) ((set_le R) h0 htT i) ((inv_all R) t i)
    unfold PI
    rw [rc_succ, pos_succ]
    generalize rule (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (mobs R.lab (R.pos t) (R.rc t) i) = out at A ⊢
    cases hw : (R.rc t i).away
    · have hp := ih.1 hw
      rcases A.1 hw with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
      · refine ⟨fun _ => by rw [h2]; exact hp, fun h => by simp [h1] at h⟩
      · refine ⟨fun h => by simp [h1] at h, fun _ => ?_⟩
        rw [h2, h3, ← hp]; exact ⟨rfl, rfl, h4⟩
    · obtain ⟨hp, hb, hq⟩ := ih.2 hw
      obtain ⟨h1, h2⟩ := A.2 hw
      refine ⟨fun _ => ?_, fun h => by simp [h1] at h⟩
      rw [h2, hp, hb]; exact (IDDFS.nb_back R.G _ hq).1

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
theorem LearnAux.home (R : DRun n D k) {T0 : ℕ} (hT : T0 % 3 = 0) (h0 : ∀ a, (R.rc T0 a).dd.set = true) {t : ℕ}
    (ht : T0 ≤ t) (h2 : t % 3 ≠ 2) (i : Fin k) : R.pos t i = R.pos T0 i := by
  apply ((pi_le R) hT h0 ht i).1
  by_contra hw
  have := ((inv_all R) t i (by simpa using hw)).1; rw [(slot_eq R)] at this; omega

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- **The meeting**: in a cycle `c` whose schedule `(j, ph)` makes the agent `a` probe and the
owner `b` of the neighbour through the least unknown port `p` of `a` stay at home, `a` learns
`p` (or is decided). -/
theorem LearnAux.meet (R : DRun n D k) {T0 : ℕ} (hT : T0 % 3 = 0) (h0 : ∀ a, (R.rc T0 a).dd.set = true) {c : ℕ}
    (hc : T0 ≤ 3 * c) (a b : Fin k) {p j : ℕ} (hp : p < R.G.degree (R.pos T0 a))
    (hb : R.pos T0 b = nb R.G (R.pos T0 a) p)
    (hjd : (R.lab a).testBit j ≠ (R.lab b).testBit j)
    (hrj : (sched c).rj = j) (hph : (sched c).ph = !(R.lab a).testBit j)
    (hlt : ∀ q < p, (R.rc (3 * c) a).known.testBit q = true) :
    (R.rc (3 * c + 1 + 1 + 1) a).col ≠ .undec ∨
      (R.rc (3 * c + 1 + 1 + 1) a).known.testBit p = true := by
  have hab : b ≠ a := by
    intro h; subst h; exact R.hloop _ _ hp hb.symm
  set t1 := 3 * c + 1 with ht1
  have hT1 : T0 ≤ t1 := by omega
  by_cases hd : (R.rc t1 a).col = .undec
  swap
  · exact Or.inl ((col_le R) (by omega) hd)
  by_cases hk : (R.rc t1 a).known.testBit p = true
  · exact Or.inr ((known_le R) (by omega) hk)
  have hk' : (R.rc t1 a).known.testBit p = false := by simpa using hk
  have hlt1 : ∀ q < p, (R.rc t1 a).known.testBit q = true :=
    fun q hq => (known_le R) (by omega) (hlt q hq)
  have hpa : R.pos t1 a = R.pos T0 a := (home R) hT h0 hT1 (by omega) a
  have hpb : R.pos t1 b = R.pos T0 b := (home R) hT h0 hT1 (by omega) b
  have hsa := (sch_eq R) t1 a hd
  rw [show t1 / 3 = c by omega] at hsa
  simp only [sch, Prod.mk.injEq] at hsa
  have hsl : ∀ i, (R.rc t1 i).slot = 1 := fun i => by rw [(slot_eq R)]; omega
  -- `a` goes out through `p`
  have hfc : firstClear (R.G.degree (R.pos t1 a)) (R.rc t1 a).known = some p := by
    rw [hpa]; exact firstClear_eq hp hk' hlt1
  have hpr : probes (R.lab a) (R.rc t1 a) = true := by
    simp only [probes, hsa.2.1, hsa.2.2, hrj, hph]; cases (R.lab a).testBit j <;> rfl
  have G1 := rule_go (deg := R.G.degree (R.pos t1 a)) (arr := rv R.G (R.pos t1 a))
    (me := (R.lab a, R.rc t1 a)) (O := mobs R.lab (R.pos t1) (R.rc t1) a)
    (hsl a) ((set_le R) h0 hT1 a) hd hpr hfc
  rw [← rc_succ] at G1
  rcases G1 with G1 | ⟨haw, hptr, hcol⟩
  · exact Or.inl ((col_le R) (by omega) G1)
  -- `b` stays at home
  have hbaw : (R.rc (t1 + 1) b).away = false := by
    rw [rc_succ]
    have haw0 : (R.rc t1 b).away = false := by
      by_contra hw
      have := ((inv_all R) t1 b (by simpa using hw)).1; rw [hsl b] at this; omega
    apply rule_stay (hsl b) haw0
    by_cases hcb : (R.rc t1 b).col = .undec
    · right
      have hsb := (sch_eq R) t1 b hcb
      rw [show t1 / 3 = c by omega] at hsb
      simp only [sch, Prod.mk.injEq] at hsb
      simp only [probes, hsb.2.1, hsb.2.2, hrj, hph]
      revert hjd
      cases (R.lab a).testBit j <;> cases (R.lab b).testBit j <;> decide
    · exact Or.inl hcb
  have hT2 : T0 ≤ t1 + 1 := by omega
  have hpos2a : R.pos (t1 + 1) a = nb R.G (R.pos T0 a) p := by
    rw [← hptr]; exact (((pi_le R) hT h0 hT2 a).2 haw).1
  have hpos2b : R.pos (t1 + 1) b = R.pos (t1 + 1) a := by
    rw [hpos2a, ← hb]; exact ((pi_le R) hT h0 hT2 b).1 hbaw
  -- `a` reads the owner `b`
  have ho : owner (mobs R.lab (R.pos (t1 + 1)) (R.rc (t1 + 1)) a) ≠ none := by
    apply owner_ne_none
    refine ⟨(R.lab b, R.rc (t1 + 1) b), ?_, (set_le R) h0 hT2 b, hbaw⟩
    simp only [mobs, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨b, ⟨hab, hpos2b⟩, rfl⟩
  have hsl2 : (R.rc (t1 + 1) a).slot = 2 := by rw [(slot_eq R)]; omega
  have G2 := rule_see (deg := R.G.degree (R.pos (t1 + 1) a)) (arr := rv R.G (R.pos (t1 + 1) a))
    (me := (R.lab a, R.rc (t1 + 1) a)) hsl2 ((set_le R) h0 hT2 a) hcol haw ho
  rw [← rc_succ] at G2
  rw [hptr] at G2
  exact G2

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- Decided, or the ports below `m` known. -/
def LearnAux.KB (R : DRun n D k) (a : Fin k) (t m : ℕ) : Prop :=
  (R.rc t a).col ≠ .undec ∨ ∀ q < m, (R.rc t a).known.testBit q = true

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
theorem LearnAux.kb_le (R : DRun n D k) {a : Fin k} {t t' m : ℕ} (htt : t ≤ t') (h : (KB R) a t m) : (KB R) a t' m := by
  rcases h with h | h
  · exact Or.inl ((col_le R) htt h)
  · exact Or.inr fun q hq => (known_le R) htt (h q hq)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
/-- The cost of one port, in cycles. -/
def LearnAux.E (k : ℕ) : ℕ := (2 * Nat.size k) ^ 2 + 3 * (2 * Nat.size k) + 7

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
theorem LearnAux.step (R : DRun n D k) {T0 : ℕ} (hT : T0 % 3 = 0) (h0 : ∀ a, (R.rc T0 a).dd.set = true)
    (hsurj : ∀ v, ∃ b, R.pos T0 b = v) (a : Fin k) {c m : ℕ} (hc : T0 ≤ 3 * c)
    (hm : m < R.G.degree (R.pos T0 a)) (hK : (KB R) a (3 * c) m) :
    ∃ c', c ≤ c' ∧ c' ≤ c + 5 * Nat.sqrt c + E k ∧ (KB R) a (3 * c') (m + 1) := by
  unfold E
  rcases hK with hK | hK
  · exact ⟨c, le_rfl, by omega, Or.inl hK⟩
  by_cases hkm : (R.rc (3 * c) a).known.testBit m = true
  · refine ⟨c, le_rfl, by omega, Or.inr fun q hq => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
    · exact hK q hq
    · rw [hq]; exact hkm
  obtain ⟨b, hb⟩ := hsurj (nb R.G (R.pos T0 a) m)
  have hab : a ≠ b := by
    intro h; subst h; exact R.hloop _ _ hm hb.symm
  obtain ⟨j, hj, hjd⟩ := diff_bit (R.hlab.ne hab) (lab_bound k _ (R.hlabk a))
    (lab_bound k _ (R.hlabk b))
  obtain ⟨c', h1, h2, hrj, hph⟩ := occur c (2 * Nat.size k) j (by omega)
    (!(R.lab a).testBit j)
  have hc' : T0 ≤ 3 * c' := by omega
  have hlt : ∀ q < m, (R.rc (3 * c') a).known.testBit q = true :=
    fun q hq => (known_le R) (by omega) (hK q hq)
  have M := (meet R) hT h0 hc' a b hm hb hjd hrj hph hlt
  rw [show 3 * c' + 1 + 1 + 1 = 3 * (c' + 1) by ring] at M
  refine ⟨c' + 1, by omega, by omega, ?_⟩
  rcases M with M | M
  · exact Or.inl M
  · refine Or.inr fun q hq => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
    · exact (known_le R) (by omega) (hlt q hq)
    · rw [hq]; exact M

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion in
theorem LearnAux.iter (R : DRun n D k) {c0 : ℕ} (h0 : ∀ a, (R.rc (3 * c0) a).dd.set = true)
    (hsurj : ∀ v, ∃ b, R.pos (3 * c0) b = v) (a : Fin k) :
    ∀ m, m ≤ R.G.degree (R.pos (3 * c0) a) →
      ∃ c, c0 ≤ c ∧ c ≤ c0 + m * E k + 5 * m * Nat.sqrt c ∧ (KB R) a (3 * c) m := by
  intro m
  induction m with
  | zero => intro _; exact ⟨c0, le_rfl, by simp, Or.inr fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨c, hc0, hcb, hK⟩ := ih (by omega)
    obtain ⟨c', h1, h2, hK'⟩ := (step R) (by omega) h0 hsurj a (by omega) (by omega) hK
    have hs : Nat.sqrt c ≤ Nat.sqrt c' := Nat.sqrt_le_sqrt h1
    have hs' : 5 * m * Nat.sqrt c ≤ 5 * m * Nat.sqrt c' := Nat.mul_le_mul_left _ hs
    refine ⟨c', by omega, ?_, hK'⟩
    nlinarith




/-- **Every undecided agent learns every port** within `2 T0 + 100 (Δ + 1)² + 100 (Δ + 1) (size k + 2)²`
rounds, `Δ` the true maximum degree. -/
theorem DRun.learns (R : DRun n D k) (hkn : k = n) {T0 : ℕ} (h0 : R.Dispersed T0) :
    ∃ T1, T0 ≤ T1 ∧
      T1 ≤ 2 * T0 + 100 * (R.maxDeg + 1) ^ 2 + 100 * (R.maxDeg + 1) * (Nat.size k + 2) ^ 2 ∧
      R.AllKnown T1 := by
  obtain ⟨hT, hset, hinj⟩ := h0
  obtain ⟨c0, rfl⟩ : ∃ c0, T0 = 3 * c0 := ⟨T0 / 3, by omega⟩
  have hsurj : ∀ v, ∃ b, R.pos (3 * c0) b = v := by
    subst hkn
    exact Finite.surjective_of_injective (f := R.pos (3 * c0)) (fun a b h => hinj a b h)
  set Δ := R.maxDeg with hΔ
  set C := 2 * (c0 + Δ * LearnAux.E k) + (5 * Δ) ^ 2 with hC
  have hall : ∀ a, (LearnAux.KB R) a (3 * C) (R.G.degree (R.pos (3 * c0) a)) := by
    intro a
    have hd : R.G.degree (R.pos (3 * c0) a) ≤ Δ := Finset.le_sup (f := fun v => R.G.degree v)
      (Finset.mem_univ _)
    obtain ⟨c, -, hcb, hK⟩ := (LearnAux.iter R) hset hsurj a _ le_rfl
    have h1 : R.G.degree (R.pos (3 * c0) a) * LearnAux.E k ≤ Δ * LearnAux.E k := Nat.mul_le_mul_right _ hd
    have h2 : 5 * R.G.degree (R.pos (3 * c0) a) * Nat.sqrt c ≤ 5 * Δ * Nat.sqrt c :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    have h3 : c ≤ (c0 + Δ * LearnAux.E k) + 5 * Δ * Nat.sqrt c := by omega
    have h4 := LearnAux.le_of_le_sqrt h3
    exact (LearnAux.kb_le R) (by omega) hK
  refine ⟨3 * C, by nlinarith, ?_, ?_⟩
  · have hE : 6 * LearnAux.E k ≤ 100 * (Nat.size k + 2) ^ 2 := by unfold LearnAux.E; nlinarith
    have : 6 * (Δ * LearnAux.E k) ≤ 100 * (Δ + 1) * (Nat.size k + 2) ^ 2 := by nlinarith
    nlinarith
  · refine ⟨by omega, fun a ha p hp => ?_⟩
    rw [(LearnAux.home R) (by omega) hset (by nlinarith) (by omega) a] at hp
    rcases hall a with h | h
    · exact absurd ha h
    · exact h p hp

end MobilityMatters.Survey.MisAgents.Program
