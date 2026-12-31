module

public import MobilityMatters.Survey.MisAgents.Program.Defs

@[expose] public section

/-!
# The program `disperseMIS`: the greedy decision by label (hub task 2007, piece P6)
-/

namespace MobilityMatters.Survey.MisAgents.Program

open MobilityMatters.Survey.Dispersion.IDDFS (St nb rv mv)
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)

variable {n D k : ℕ}



/-- Bit `q` of the sum `∑ p ∈ S, 2 ^ p` is set exactly when `q ∈ S`: the powers of two are the distinct bit positions of the members of `S`. -/
theorem DecideAux.tb_sum (S : Finset ℕ) (q : ℕ) : (∑ p ∈ S, 2 ^ p).testBit q = true ↔ q ∈ S := by
  have h1 : ∑ p ∈ S, 2 ^ p = ((S.sort (· ≤ ·)).map (fun i => 2 ^ i)).sum := by
    rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq S (· ≤ ·), Multiset.map_coe,
      Multiset.sum_coe]
  rw [h1, ← Nat.mem_bitIndices, Nat.bitIndices_sum_map_two_pow (Finset.sortedLT_sort S)]
  simp

/-- Bit `q` of `maskOf deg P` is set exactly when `q < deg` and `P q` holds: `maskOf` is the bitmask of the ports below `deg` satisfying `P`. -/
theorem DecideAux.tb_mask {deg q : ℕ} {P : ℕ → Prop} :
    (maskOf deg P).testBit q = true ↔ q < deg ∧ P q := by
  unfold maskOf; rw [tb_sum]; simp

/-- Bit `q` of the bitwise-or `a ||| b` is set exactly when it is set in `a` or in `b`. -/
theorem DecideAux.tb_or {a b q : ℕ} : (a ||| b).testBit q = true ↔ a.testBit q = true ∨ b.testBit q = true := by
  simp [Nat.testBit_or]

/-- Bit `q` of `2 ^ p` is set exactly when `p = q`: the single bit of a power of two. -/
theorem DecideAux.tb_pow {p q : ℕ} : (2 ^ p).testBit q = true ↔ p = q := by
  simp [Nat.testBit_two_pow]

/-- `tick` advances only the probe schedule (`ph`, `rj`, `rb`); it leaves the ID-DFS walker record unchanged. -/
@[simp] theorem DecideAux.tick_dd (s : MSt) : (tick s).dd = s.dd := by unfold tick; split_ifs <;> rfl
/-- `tick` advances only the probe schedule (`ph`, `rj`, `rb`); it leaves the round modulo 3 unchanged. -/
@[simp] theorem DecideAux.tick_slot (s : MSt) : (tick s).slot = s.slot := by unfold tick; split_ifs <;> rfl
/-- `tick` advances only the probe schedule (`ph`, `rj`, `rb`); it leaves the colour unchanged. -/
@[simp] theorem DecideAux.tick_col (s : MSt) : (tick s).col = s.col := by unfold tick; split_ifs <;> rfl
/-- `tick` advances only the probe schedule (`ph`, `rj`, `rb`); it leaves the away flag unchanged. -/
@[simp] theorem DecideAux.tick_away (s : MSt) : (tick s).away = s.away := by unfold tick; split_ifs <;> rfl
/-- `tick` advances only the probe schedule (`ph`, `rj`, `rb`); it leaves the port of the last probe unchanged. -/
@[simp] theorem DecideAux.tick_ptr (s : MSt) : (tick s).ptr = s.ptr := by unfold tick; split_ifs <;> rfl
/-- `tick` advances only the probe schedule (`ph`, `rj`, `rb`); it leaves the port back unchanged. -/
@[simp] theorem DecideAux.tick_back (s : MSt) : (tick s).back = s.back := by unfold tick; split_ifs <;> rfl
/-- `tick` advances only the probe schedule (`ph`, `rj`, `rb`); it leaves the `known` port mask unchanged. -/
@[simp] theorem DecideAux.tick_known (s : MSt) : (tick s).known = s.known := by unfold tick; split_ifs <;> rfl
/-- `tick` advances only the probe schedule (`ph`, `rj`, `rb`); it leaves the `ok` port mask unchanged. -/
@[simp] theorem DecideAux.tick_ok (s : MSt) : (tick s).ok = s.ok := by unfold tick; split_ifs <;> rfl
/-- `tick` flips the phase `ph` in every case: `false` becomes `true`, and `true` becomes `false` (with `rj` or `rb` advancing alongside). -/
@[simp] theorem DecideAux.tick_ph (s : MSt) : (tick s).ph = !s.ph := by
  unfold tick; split_ifs with h1 h2 <;> simp [h1]
/-- When `s.ph = false`, `tick` only flips the phase to `true` and leaves the bit index `rj` unchanged; the hypothesis excludes the `ph = true` branches, where `rj` advances or resets. -/
theorem DecideAux.tick_rj (s : MSt) (h : s.ph = false) : (tick s).rj = s.rj := by
  unfold tick; simp [h]

/-- Reading an owner (`seeOwner`) never touches the ID-DFS walker record `dd`, whatever `o` is: with no owner the record is returned unchanged, and each owner case changes only `col`, `known` or `ok`. -/
@[simp] theorem DecideAux.see_dd (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) : (seeOwner x s o).dd = s.dd := by
  rcases o with _ | ⟨y, o⟩
  · rfl
  · simp only [seeOwner]; split_ifs <;> rfl
/-- Reading an owner (`seeOwner`) never changes the round modulo 3 `slot`, whatever `o` is: with no owner the record is returned unchanged, and each owner case changes only `col`, `known` or `ok`. -/
@[simp] theorem DecideAux.see_slot (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) : (seeOwner x s o).slot = s.slot := by
  rcases o with _ | ⟨y, o⟩
  · rfl
  · simp only [seeOwner]; split_ifs <;> rfl
/-- Reading an owner (`seeOwner`) never changes the `away` flag, whatever `o` is: with no owner the record is returned unchanged, and each owner case changes only `col`, `known` or `ok`. -/
@[simp] theorem DecideAux.see_away (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) : (seeOwner x s o).away = s.away := by
  rcases o with _ | ⟨y, o⟩
  · rfl
  · simp only [seeOwner]; split_ifs <;> rfl
/-- Reading an owner (`seeOwner`) never changes `ptr`, the port of the last probe, whatever `o` is: with no owner the record is returned unchanged, and each owner case changes only `col`, `known` or `ok`. -/
@[simp] theorem DecideAux.see_ptr (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) : (seeOwner x s o).ptr = s.ptr := by
  rcases o with _ | ⟨y, o⟩
  · rfl
  · simp only [seeOwner]; split_ifs <;> rfl
/-- Reading an owner (`seeOwner`) never changes the probe phase `ph`, whatever `o` is: with no owner the record is returned unchanged, and each owner case changes only `col`, `known` or `ok`. -/
@[simp] theorem DecideAux.see_ph (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) : (seeOwner x s o).ph = s.ph := by
  rcases o with _ | ⟨y, o⟩
  · rfl
  · simp only [seeOwner]; split_ifs <;> rfl
/-- Reading an owner (`seeOwner`) never changes the bit index `rj`, whatever `o` is: with no owner the record is returned unchanged, and each owner case changes only `col`, `known` or `ok`. -/
@[simp] theorem DecideAux.see_rj (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) : (seeOwner x s o).rj = s.rj := by
  rcases o with _ | ⟨y, o⟩
  · rfl
  · simp only [seeOwner]; split_ifs <;> rfl
/-- An `ok` bit is never cleared by reading an owner: if bit `q` of `s.ok` is already set, it stays set, since `seeOwner` only bitwise-ors `2 ^ s.ptr` into `ok` or leaves it unchanged. -/
theorem DecideAux.see_ok (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) {q : ℕ} (h : s.ok.testBit q = true) : (seeOwner x s o).ok.testBit q = true := by
  rcases o with _ | ⟨y, o⟩
  · exact h
  · simp only [seeOwner]; split_ifs <;> simp [Nat.testBit_or, h]
/-- A `known` bit is never cleared by reading an owner: if bit `q` of `s.known` is already set, it stays set, since `seeOwner` only bitwise-ors `2 ^ s.ptr` into `known` or leaves it unchanged. -/
theorem DecideAux.see_known (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) {q : ℕ} (h : s.known.testBit q = true) :
    (seeOwner x s o).known.testBit q = true := by
  rcases o with _ | ⟨y, o⟩
  · exact h
  · simp only [seeOwner]; split_ifs <;> simp [Nat.testBit_or, h]
/-- Starting undecided (`s.col = .undec`), reading an owner leaves the colour undecided, or makes it `.white` when the owner is black; it never makes the agent `.black`. -/
theorem DecideAux.see_col (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) (h : s.col = .undec) : (seeOwner x s o).col = .undec ∨ (seeOwner x s o).col = .white := by
  rcases o with _ | ⟨y, o⟩
  · exact Or.inl h
  · simp only [seeOwner]; split_ifs <;> simp [h]

/-- Reading a black owner (`o.col = .black`) makes the agent white: `seeOwner x s (some (y, o))` is `s` with only its colour replaced by `.white`, independently of the owner label `y` and of `o`. -/
theorem DecideAux.see_black {x y : ℕ} {s o : MSt} (ho : o.col = .black) :
    seeOwner x s (some (y, o)) = { s with col := .white } := by
  simp [seeOwner, ho]
/-- Reading a non-black owner whose label `y` is lower than the agent's label `x`, or who is white, makes the probed port `s.ptr` both known and `ok`: the only changes to `s` are setting bit `s.ptr` in `known` and in `ok`. The hypothesis `ho` rules out the black-owner branch and `h` selects the good-owner branch of `seeOwner`. -/
theorem DecideAux.see_good {x y : ℕ} {s o : MSt} (ho : o.col ≠ .black) (h : y < x ∨ o.col = .white) :
    seeOwner x s (some (y, o)) = { s with known := s.known ||| 2 ^ s.ptr, ok := s.ok ||| 2 ^ s.ptr } := by
  simp [seeOwner, ho, h]
/-- Reading a non-black owner that is neither of lower label nor white makes the probed port `s.ptr` known but not `ok`: the only change to `s` is setting bit `s.ptr` in `known`, and `ok` is left unchanged. The hypothesis `ho` rules out the black-owner branch and `h` excludes the good-owner branch of `seeOwner`. -/
theorem DecideAux.see_pend {x y : ℕ} {s o : MSt} (ho : o.col ≠ .black) (h : ¬ (y < x ∨ o.col = .white)) :
    seeOwner x s (some (y, o)) = { s with known := s.known ||| 2 ^ s.ptr } := by
  simp only [seeOwner, ho, h, ite_false]

/-- Any pair returned by `owner` as `some m` is a genuine witness from `O`: it occurs in `O`, its record is settled (`m.2.dd.set = true`) and it is not away (`m.2.away = false`). -/
theorem DecideAux.owner_some {O : Multiset (ℕ × MSt)} {m : ℕ × MSt} (h : owner O = some m) :
    m ∈ O ∧ m.2.dd.set = true ∧ m.2.away = false := by
  unfold owner at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  exact Classical.choose_spec hex

/-- If `O` contains a settled, non-away agent, then `owner` returns `some` of some such pair (the witness chosen from the existential hypothesis, not necessarily a particular given one). -/
theorem DecideAux.owner_ex {O : Multiset (ℕ × MSt)} (h : ∃ a ∈ O, a.2.dd.set = true ∧ a.2.away = false) :
    ∃ m, owner O = some m := ⟨Classical.choose h, by simp [owner, h]⟩

/-- Membership in `mobs lab pos rc i` — the multiset of `(lab a, rc a)` over the other agents `a ≠ i` co-located with `i` (`pos a = pos i`) — holds exactly when such an `a` exists with `(lab a, rc a) = m`. -/
theorem DecideAux.mem_mobs {lab : Fin k → ℕ} {pos : Fin k → Fin n} {rc : Fin k → MSt} {i : Fin k}
    {m : ℕ × MSt} : m ∈ mobs lab pos rc i ↔ ∃ a, a ≠ i ∧ pos a = pos i ∧ (lab a, rc a) = m := by
  simp [mobs, and_assoc]

/-- If every port `p < deg` has its bit set in `m`, there is no clear port below `deg`, so `firstClear deg m` returns `none`. -/
theorem DecideAux.firstClear_none {deg m : ℕ} (h : ∀ p, p < deg → m.testBit p = true) :
    firstClear deg m = none := by
  unfold firstClear
  rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
  intro p hp; simp [h p (List.mem_range.1 hp)]

/-- A port returned by `firstClear deg m` lies in `List.range deg`, hence is below `deg`. -/
theorem DecideAux.firstClear_lt {deg m p : ℕ} (h : firstClear deg m = some p) : p < deg := by
  unfold firstClear at h
  have := List.mem_of_head? h
  simp at this; exact this.1

/-- A port `p` returned by `nextPending deg s` is below `deg` and pending for `s`: its `known` bit is set and its `ok` bit is clear (the definition of `pending`). -/
theorem DecideAux.nextPending_spec {deg p : ℕ} {s : MSt} (h : nextPending deg s = some p) :
    p < deg ∧ pending s p = true := by
  unfold nextPending at h
  split at h
  · rename_i q hq
    obtain rfl := Option.some.inj h
    have := List.mem_of_head? hq
    simp at this; exact ⟨this.1, this.2.2⟩
  · have := List.mem_of_head? h
    simp at this; exact this

/-- If some port `q < deg` is pending for `s`, then `nextPending deg s` returns some port (the cyclic search after `s.ptr`, then from the start, must find a pending port). The returned port need not be `q` itself. -/
theorem DecideAux.nextPending_ex {deg q : ℕ} {s : MSt} (hq : q < deg) (h : pending s q = true) :
    ∃ p, nextPending deg s = some p := by
  unfold nextPending
  split
  · exact ⟨_, rfl⟩
  · rename_i hn
    cases hl : ((List.range deg).filter (pending s)).head? with
    | some p => exact ⟨p, rfl⟩
    | none =>
      rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at hl
      exact absurd h (by simpa using hl q (List.mem_range.2 hq))

/-- A port returned by `target deg s` — either the least unknown port from `firstClear`, or a pending port from `nextPending` — is below `deg`. -/
theorem DecideAux.target_lt {deg p : ℕ} {s : MSt} (h : target deg s = some p) : p < deg := by
  unfold target at h
  split at h
  · rename_i q hq; obtain rfl := Option.some.inj h; exact firstClear_lt hq
  · exact (nextPending_spec h).1

/-- `allOk deg s` is `true` exactly when every port `p < deg` has its `ok` bit set in `s`. -/
theorem DecideAux.allOk_iff {deg : ℕ} {s : MSt} : allOk deg s = true ↔ ∀ p, p < deg → s.ok.testBit p = true := by
  simp [allOk]

/-- The exhaustive cases for `goOut deg arr x s`: if every port is `ok`, the agent turns black and stays; otherwise, if it probes and a target port `p < deg` exists, it leaves by `p` with `away` set and `back`/`ptr` updated to `arr p`/`p`; in all remaining cases (not probing, or no target) it stays with its record unchanged. -/
theorem DecideAux.goOut_cases (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : MSt) :
    (allOk deg s = true ∧ goOut deg arr x s = ({ s with col := .black }, .stay)) ∨
    (goOut deg arr x s = (s, .stay)) ∨
    (∃ p, p < deg ∧ goOut deg arr x s = ({ s with away := true, back := arr p, ptr := p }, .leave p)) := by
  unfold goOut
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · split
    · rename_i p hp; exact Or.inr (Or.inr ⟨p, target_lt hp, rfl⟩)
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)


/-- In slot `0` the dispersion layer runs: the hypothesis `h : s.slot = 0` selects the first branch of `rule`, which advances `slot` to `nextSlot s.slot` and replaces `dd` and the action by those of `Dispersion.IDDFS.rule` applied to the dispersion projections `(x, s.dd)` and `(a.1, a.2.dd)`. Every other field of `s` is unchanged. -/
theorem DecideAux.rule_zero {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h : s.slot = 0) : rule deg arr (x, s) O =
    ({ s with slot := nextSlot s.slot, dd := (Dispersion.IDDFS.rule deg arr (x, s.dd) (O.map (fun a => (a.1, a.2.dd)))).1 },
      (Dispersion.IDDFS.rule deg arr (x, s.dd) (O.map (fun a => (a.1, a.2.dd)))).2) := by
  simp [rule, h]

/-- A settled agent in slot `0`: `h : s.slot = 0` gives `rule_zero`, and `hs : s.dd.set = true` makes the ID-DFS walker settled, so `Dispersion.IDDFS.rule_settled` flips its parity (`Dispersion.IDDFS.flip`) and the action is `.stay`. The only other change to `s` is advancing `slot` to `nextSlot s.slot`. -/
theorem DecideAux.rule_zero_set {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h : s.slot = 0) (hs : s.dd.set = true) : rule deg arr (x, s) O =
    ({ s with slot := nextSlot s.slot, dd := Dispersion.IDDFS.flip s.dd }, .stay) := by
  rw [rule_zero h, Dispersion.IDDFS.rule_settled hs]

/-- An unsettled agent outside slot `0`: `h : s.slot ≠ 0` and `hs : s.dd.set = false` select the unsettled branch of `rule`, which stays and advances `slot` to `nextSlot s.slot`. The record is additionally `tick`ed exactly when `s.slot = 2`, the end of the three-round cycle; in the other slots it is unchanged apart from `slot`. -/
theorem DecideAux.rule_unset {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h : s.slot ≠ 0) (hs : s.dd.set = false) : rule deg arr (x, s) O =
    (if s.slot = 2 then tick { s with slot := nextSlot s.slot }
      else { s with slot := nextSlot s.slot }, .stay) := by
  simp [rule, h, hs]

/-- A decided agent outside slot `0`: `h : s.slot ≠ 0`, `hs : s.dd.set = true` and `hc : s.col ≠ .undec` (so the colour is `.black` or `.white`) select the decided branch of `rule`, which only advances `slot` to `nextSlot s.slot` and stays. -/
theorem DecideAux.rule_dec {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h : s.slot ≠ 0) (hs : s.dd.set = true) (hc : s.col ≠ .undec) :
    rule deg arr (x, s) O = ({ s with slot := nextSlot s.slot }, .stay) := by
  simp [rule, h, hs, hc]

/-- A settled, undecided agent in slot `1`: `h : s.slot = 1`, `hs : s.dd.set = true` and `hc : s.col = .undec` select the `goOut` branch of `rule`, applied to the record with `slot` already advanced to `nextSlot s.slot`. Whether the agent turns black, leaves by a target port, or stays is then decided by `goOut_cases`. -/
theorem DecideAux.rule_one {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h : s.slot = 1) (hs : s.dd.set = true) (hc : s.col = .undec) :
    rule deg arr (x, s) O = goOut deg arr x { s with slot := nextSlot s.slot } := by
  simp [rule, h, hs, hc]

/-- An away, settled, undecided agent in neither slot `0` nor slot `1`: `h0 : s.slot ≠ 0`, `h1 : s.slot ≠ 1`, `hs : s.dd.set = true`, `hc : s.col = .undec` and `ha : s.away = true` select the away branch of `rule`. It reads the owner with `seeOwner x` applied to the slot-advanced record, clears `away`, `tick`s the schedule, and leaves by the remembered port `s.back`. -/
theorem DecideAux.rule_away {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h0 : s.slot ≠ 0) (h1 : s.slot ≠ 1) (hs : s.dd.set = true)
    (hc : s.col = .undec) (ha : s.away = true) : rule deg arr (x, s) O =
    (tick { seeOwner x { s with slot := nextSlot s.slot } (owner O) with away := false },
      .leave s.back) := by
  simp [rule, h0, h1, hs, hc, ha]

/-- A settled, undecided agent at home in neither slot `0` nor slot `1`: `h0 : s.slot ≠ 0`, `h1 : s.slot ≠ 1`, `hs : s.dd.set = true`, `hc : s.col = .undec` and `ha : s.away = false` select the final branch of `rule`. It listens to visitors with `hear deg x` applied to the slot-advanced record, `tick`s the schedule, and stays. -/
theorem DecideAux.rule_home {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h0 : s.slot ≠ 0) (h1 : s.slot ≠ 1) (hs : s.dd.set = true)
    (hc : s.col = .undec) (ha : s.away = false) : rule deg arr (x, s) O =
    (tick (hear deg x { s with slot := nextSlot s.slot } O), .stay) := by
  simp [rule, h0, h1, hs, hc, ha]

/-- The exhaustive case split for `rule`, in branch order: slot `0` (`rule_zero`); outside slot `0` with `dd` unset (`rule_unset`, ticked only at slot `2`); settled and decided (`rule_dec`); slot `1`, settled and undecided, split by `goOut_cases` into turning black when all ports are `ok`, staying, or leaving by a port `p < deg`; and finally, outside slots `0` and `1`, settled and undecided, split by `away` into returning by `s.back` (`rule_away`) or hearing visitors at home (`rule_home`). Every hypothesis in each disjunct is exactly the guard selecting that branch, so the eight disjuncts cover all possibilities. -/
theorem DecideAux.rule_cases {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} :
    (s.slot = 0 ∧ rule deg arr (x, s) O =
      ({ s with slot := nextSlot s.slot, dd := (Dispersion.IDDFS.rule deg arr (x, s.dd) (O.map (fun a => (a.1, a.2.dd)))).1 },
        (Dispersion.IDDFS.rule deg arr (x, s.dd) (O.map (fun a => (a.1, a.2.dd)))).2)) ∨
    (s.slot ≠ 0 ∧ s.dd.set = false ∧
      (rule deg arr (x, s) O = (tick { s with slot := nextSlot s.slot }, .stay) ∨
        rule deg arr (x, s) O = ({ s with slot := nextSlot s.slot }, .stay))) ∨
    (s.slot ≠ 0 ∧ s.dd.set = true ∧ s.col ≠ .undec ∧
      rule deg arr (x, s) O = ({ s with slot := nextSlot s.slot }, .stay)) ∨
    (s.slot = 1 ∧ s.dd.set = true ∧ s.col = .undec ∧ allOk deg { s with slot := nextSlot s.slot } = true ∧
      rule deg arr (x, s) O = ({ { s with slot := nextSlot s.slot } with col := .black }, .stay)) ∨
    (s.slot = 1 ∧ s.dd.set = true ∧ s.col = .undec ∧
      rule deg arr (x, s) O = ({ s with slot := nextSlot s.slot }, .stay)) ∨
    (s.slot = 1 ∧ s.dd.set = true ∧ s.col = .undec ∧ ∃ p, p < deg ∧
      rule deg arr (x, s) O = ({ { s with slot := nextSlot s.slot } with away := true, back := arr p, ptr := p }, .leave p)) ∨
    (s.slot ≠ 0 ∧ s.slot ≠ 1 ∧ s.dd.set = true ∧ s.col = .undec ∧ s.away = true ∧
      rule deg arr (x, s) O =
        (tick { seeOwner x { s with slot := nextSlot s.slot } (owner O) with away := false }, .leave s.back)) ∨
    (s.slot ≠ 0 ∧ s.slot ≠ 1 ∧ s.dd.set = true ∧ s.col = .undec ∧ s.away = false ∧
      rule deg arr (x, s) O = (tick (hear deg x { s with slot := nextSlot s.slot } O), .stay)) := by
  by_cases h0 : s.slot = 0
  · exact Or.inl ⟨h0, rule_zero h0⟩
  by_cases hs : s.dd.set = true
  swap
  · have hs' : s.dd.set = false := by simpa using hs
    refine Or.inr (Or.inl ⟨h0, hs', ?_⟩)
    rw [rule_unset h0 hs']; split_ifs <;> simp
  by_cases hc : s.col = .undec
  swap
  · exact Or.inr (Or.inr (Or.inl ⟨h0, hs, hc, rule_dec h0 hs hc⟩))
  by_cases h1 : s.slot = 1
  · rw [rule_one h1 hs hc]
    rcases goOut_cases deg arr x { s with slot := nextSlot s.slot } with ⟨ha, he⟩ | he | ⟨p, hp, he⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hs, hc, ha, he⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hs, hc, he⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hs, hc, p, hp, he⟩)))))
  rcases Bool.eq_false_or_eq_true s.away with ha | ha
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h0, h1, hs, hc, ha, rule_away h0 h1 hs hc ha⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h0, h1, hs, hc, ha, rule_home h0 h1 hs hc ha⟩))))))

/-- The output of `rule` always has `slot` advanced to `nextSlot s.slot`, whatever the branch: the slot is advanced before dispatching, and `tick`, `seeOwner` and `hear` all preserve it. -/
theorem DecideAux.r_slot {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} : (rule deg arr (x, s) O).1.slot = nextSlot s.slot := by
  rcases rule_cases (deg := deg) (arr := arr) (O := O) (x := x) (s := s) with
    ⟨h0, h⟩ | ⟨h0, hs, h | h⟩ | ⟨h0, hs, hc, h⟩ | ⟨h1, hs, hc, ha, h⟩ | ⟨h1, hs, hc, h⟩ |
    ⟨h1, hs, hc, p, hp, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ <;> rw [h] <;> simp [hear]

/-- Once settled, the walker record stays settled: under `hs0 : s.dd.set = true`, in slot `0` the ID-DFS rule preserves settledness (`Dispersion.IDDFS.rule_settled` / `flip`), and in every other branch `dd` is left unchanged. -/
theorem DecideAux.r_set {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (hs0 : s.dd.set = true) : (rule deg arr (x, s) O).1.dd.set = true := by
  rcases rule_cases (deg := deg) (arr := arr) (O := O) (x := x) (s := s) with
    ⟨h0, h⟩ | ⟨h0, hs, h | h⟩ | ⟨h0, hs, hc, h⟩ | ⟨h1, hs, hc, ha, h⟩ | ⟨h1, hs, hc, h⟩ |
    ⟨h1, hs, hc, p, hp, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ <;> rw [h] <;>
    simp [hear, hs0, Dispersion.IDDFS.rule_settled (me := (x, s.dd)) hs0, Dispersion.IDDFS.flip]

/-- Outside slot `0` (`h0' : s.slot ≠ 0`) the walker record is untouched by `rule`: every non-slot-`0` branch either leaves `s` unchanged apart from `slot` or applies only `tick`, `seeOwner` or `hear`, none of which modifies `dd`. -/
theorem DecideAux.r_dd {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h0' : s.slot ≠ 0) : (rule deg arr (x, s) O).1.dd = s.dd := by
  rcases rule_cases (deg := deg) (arr := arr) (O := O) (x := x) (s := s) with
    ⟨h0, h⟩ | ⟨h0, hs, h | h⟩ | ⟨h0, hs, hc, h⟩ | ⟨h1, hs, hc, ha, h⟩ | ⟨h1, hs, hc, h⟩ |
    ⟨h1, hs, hc, p, hp, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩
  · exact absurd h0 h0'
  all_goals (rw [h]; try simp [hear])

/-- While `dd` is unset (`hs0 : s.dd.set = false`), `rule` preserves `away`, `col`, `known` and `ok`: the unsettled branches only advance `slot` (and `tick` at slot `2`), and in slot `0` only `dd` and the action change. Only `slot` and possibly `dd` may differ from `s`. -/
theorem DecideAux.r_unset {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (hs0 : s.dd.set = false) : (rule deg arr (x, s) O).1.away = s.away ∧
    (rule deg arr (x, s) O).1.col = s.col ∧ (rule deg arr (x, s) O).1.known = s.known ∧
    (rule deg arr (x, s) O).1.ok = s.ok := by
  rcases rule_cases (deg := deg) (arr := arr) (O := O) (x := x) (s := s) with
    ⟨h0, h⟩ | ⟨h0, hs, h | h⟩ | ⟨h0, hs, hc, h⟩ | ⟨h1, hs, hc, ha, h⟩ | ⟨h1, hs, hc, h⟩ |
    ⟨h1, hs, hc, p, hp, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp
  all_goals simp [hs0] at hs

/-- An `ok` bit is never cleared by `rule`: if bit `q` of `s.ok` is set, it stays set in the record returned by `rule`, in every branch. The hypothesis `hq` is exactly that bit being set in the input; `tick`, `seeOwner` and `hear` only set further bits or leave `ok` unchanged. -/
theorem DecideAux.r_ok {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} {q : ℕ} (hq : s.ok.testBit q = true) : (rule deg arr (x, s) O).1.ok.testBit q = true := by
  rcases rule_cases (deg := deg) (arr := arr) (O := O) (x := x) (s := s) with
    ⟨h0, h⟩ | ⟨h0, hs, h | h⟩ | ⟨h0, hs, hc, h⟩ | ⟨h1, hs, hc, ha, h⟩ | ⟨h1, hs, hc, h⟩ |
    ⟨h1, hs, hc, p, hp, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ <;> rw [h]
  case inr.inr.inr.inr.inr.inr.inl => simp only [tick_ok]; exact see_ok _ _ _ hq
  all_goals simp [hear, Nat.testBit_or, hq]

/-- A `known` bit is never cleared by `rule`: if bit `q` of `s.known` is set, it stays set in the record returned by `rule`, in every branch. The hypothesis `hq` is exactly that bit being set in the input; `tick`, `seeOwner` and `hear` only set further bits or leave `known` unchanged. -/
theorem DecideAux.r_known {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} {q : ℕ} (hq : s.known.testBit q = true) :
    (rule deg arr (x, s) O).1.known.testBit q = true := by
  rcases rule_cases (deg := deg) (arr := arr) (O := O) (x := x) (s := s) with
    ⟨h0, h⟩ | ⟨h0, hs, h | h⟩ | ⟨h0, hs, hc, h⟩ | ⟨h1, hs, hc, ha, h⟩ | ⟨h1, hs, hc, h⟩ |
    ⟨h1, hs, hc, p, hp, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ <;> rw [h]
  case inr.inr.inr.inr.inr.inr.inl => simp only [tick_known]; exact see_known _ _ _ hq
  all_goals simp [hear, Nat.testBit_or, hq]

/-- A settled, already decided agent keeps its colour and stays: under `hs0 : s.dd.set = true` and `hc0 : s.col ≠ .undec`, `rule` returns a record with the same `col` as `s` and action `.stay`. The hypotheses select the settled branches, where `dd` stays settled and a decided colour is never revised. -/
theorem DecideAux.r_dec {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (hs0 : s.dd.set = true) (hc0 : s.col ≠ .undec) :
    (rule deg arr (x, s) O).1.col = s.col ∧ (rule deg arr (x, s) O).2 = .stay := by
  rcases rule_cases (deg := deg) (arr := arr) (O := O) (x := x) (s := s) with
    ⟨h0, h⟩ | ⟨h0, hs, h | h⟩ | ⟨h0, hs, hc, h⟩ | ⟨h1, hs, hc, ha, h⟩ | ⟨h1, hs, hc, h⟩ |
    ⟨h1, hs, hc, p, hp, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩
  · rw [h]; simp [Dispersion.IDDFS.rule_settled (me := (x, s.dd)) hs0]
  · simp [hs0] at hs
  · simp [hs0] at hs
  · rw [h]; simp
  all_goals exact absurd hc hc0

/-- If `rule` returns a record with `away = true`, then either the agent has just left: it was in slot `1` and the returned record is still `.undec`; or it was already away (`s.away = true`). No other branch of `rule` sets `away` to `true`. -/
theorem DecideAux.r_away {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (ha0 : (rule deg arr (x, s) O).1.away = true) :
    (s.slot = 1 ∧ (rule deg arr (x, s) O).1.col = .undec) ∨ s.away = true := by
  rcases rule_cases (deg := deg) (arr := arr) (O := O) (x := x) (s := s) with
    ⟨h0, h⟩ | ⟨h0, hs, h | h⟩ | ⟨h0, hs, hc, h⟩ | ⟨h1, hs, hc, ha, h⟩ | ⟨h1, hs, hc, h⟩ |
    ⟨h1, hs, hc, p, hp, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ <;> rw [h] at ha0 ⊢
  case inr.inr.inr.inr.inr.inl => exact Or.inl ⟨h1, hc⟩
  case inr.inr.inr.inr.inr.inr.inl => simp at ha0
  all_goals simp [hear] at ha0 ⊢; first | exact ha0 | simp [ha0]

/-- Outside slots `0` and `1` (`h0'`, `h1'`), a record returned by `rule` is never away. The hypotheses `hb` (an unsettled agent is not away) and `hd` (an away agent is undecided) rule out the unsettled-away and decided-away inputs that could otherwise carry `away` through; the remaining branches either preserve a non-away input or clear `away` on return. -/
theorem DecideAux.r_away2 {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h0' : s.slot ≠ 0) (h1' : s.slot ≠ 1) (hb : s.dd.set = false → s.away = false)
    (hd : s.away = true → s.col = .undec) : (rule deg arr (x, s) O).1.away = false := by
  rcases rule_cases (deg := deg) (arr := arr) (O := O) (x := x) (s := s) with
    ⟨h0, h⟩ | ⟨h0, hs, h | h⟩ | ⟨h0, hs, hc, h⟩ | ⟨h1, hs, hc, ha, h⟩ | ⟨h1, hs, hc, h⟩ |
    ⟨h1, hs, hc, p, hp, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩ | ⟨h0, h1, hs, hc, ha, h⟩
  · exact absurd h0 h0'
  · rw [h]; simpa using hb hs
  · rw [h]; simpa using hb hs
  · rw [h]; cases ha : s.away
    · rfl
    · exact absurd (hd ha) hc
  · exact absurd h1 h1'
  · exact absurd h1 h1'
  · exact absurd h1 h1'
  · rw [h]; simp
  · rw [h]; simp [hear, ha]

/-- In slot `1` (`h1`), for a settled undecided agent (`hs`, `hc`), `rule` preserves the probe schedule: the returned record has the same `ph` and `rj` as `s`. The slot-`1` decision only advances `slot` and either stays, turns black, or leaves, none of which touches `ph` or `rj`. -/
theorem DecideAux.r_ph1 {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h1 : s.slot = 1) (hs : s.dd.set = true) (hc : s.col = .undec) :
    (rule deg arr (x, s) O).1.ph = s.ph ∧ (rule deg arr (x, s) O).1.rj = s.rj := by
  rw [rule_one h1 hs hc]
  rcases goOut_cases deg arr x { s with slot := nextSlot s.slot } with ⟨_, he⟩ | he | ⟨p, _, he⟩ <;>
    rw [he] <;> simp

/-- Outside slots `0` and `1` (`h0`, `h1`), for a settled undecided agent (`hs`, `hc`), `rule` flips the probe phase (`ph` becomes `!s.ph`), via `tick` whether the agent returns or stays at home. When `s.ph = false`, `tick` also leaves `rj` unchanged; in the `ph = true` case `rj` may advance or reset. -/
theorem DecideAux.r_ph2 {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h0 : s.slot ≠ 0) (h1 : s.slot ≠ 1) (hs : s.dd.set = true) (hc : s.col = .undec) :
    (rule deg arr (x, s) O).1.ph = !s.ph ∧ (s.ph = false → (rule deg arr (x, s) O).1.rj = s.rj) := by
  cases ha : s.away
  · rw [rule_home h0 h1 hs hc ha]
    exact ⟨by simp [hear], fun hp => by rw [tick_rj _ (by simpa [hear] using hp)]; rfl⟩
  · rw [rule_away h0 h1 hs hc ha]
    exact ⟨by simp, fun hp => by rw [tick_rj _ (by simpa using hp)]; simp⟩

/-- In slot `1` (`h1`) for a settled agent (`hs`), `rule` either stays, with `away` unchanged, or leaves by a port `p < deg`, setting `away` to `true`, `ptr` to `p` and `back` to `arr p`. The decided case falls under the staying alternative; the leaving alternative is the `goOut` probe branch for an undecided agent. -/
theorem DecideAux.r_mv1 {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h1 : s.slot = 1) (hs : s.dd.set = true) :
    ((rule deg arr (x, s) O).2 = .stay ∧ (rule deg arr (x, s) O).1.away = s.away) ∨
    (∃ p, p < deg ∧ (rule deg arr (x, s) O).2 = .leave p ∧ (rule deg arr (x, s) O).1.away = true ∧
      (rule deg arr (x, s) O).1.ptr = p ∧ (rule deg arr (x, s) O).1.back = arr p) := by
  by_cases hc : s.col = .undec
  · rw [rule_one h1 hs hc]
    rcases goOut_cases deg arr x { s with slot := nextSlot s.slot } with ⟨_, he⟩ | he | ⟨p, hp, he⟩ <;>
      rw [he]
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨p, hp, rfl, rfl, rfl, rfl⟩
  · rw [rule_dec (by omega) hs hc]; exact Or.inl ⟨rfl, rfl⟩

/-- Outside slots `0` and `1` (`h0`, `h1`), for a settled agent (`hs`), `rule` sends an away agent back by `s.back` and a non-away agent stays. The hypothesis `hd` (an away agent is undecided) forces a decided agent to be non-away, so the decided case also stays. -/
theorem DecideAux.r_mv2 {deg : ℕ} {arr : ℕ → ℕ} {O : Multiset (ℕ × MSt)} {x : ℕ} {s : MSt} (h0 : s.slot ≠ 0) (h1 : s.slot ≠ 1) (hs : s.dd.set = true)
    (hd : s.away = true → s.col = .undec) :
    (s.away = true ∧ (rule deg arr (x, s) O).2 = .leave s.back) ∨
    (s.away = false ∧ (rule deg arr (x, s) O).2 = .stay) := by
  by_cases hc : s.col = .undec
  · cases ha : s.away
    · rw [rule_home h0 h1 hs hc ha]; exact Or.inr ⟨rfl, rfl⟩
    · rw [rule_away h0 h1 hs hc ha]; exact Or.inl ⟨rfl, rfl⟩
  · have ha : s.away = false := by
      cases ha : s.away
      · rfl
      · exact absurd (hd ha) hc
    rw [rule_dec h0 hs hc]; exact Or.inr ⟨ha, rfl⟩



/-- Successor step for the record of a `DRun`: the record of agent `i` at `t + 1` is the first component of `rule` applied at time `t`, with degree and reverse-port data of `R.G` at `R.pos t i`, label `R.lab i`, record `R.rc t i`, and co-located neighbours `mobs R.lab (R.pos t) (R.rc t) i`. This is the record half of `R.hstep t i`. -/
theorem DecideAux.rc_succ (R : DRun n D k) (t : ℕ) (i : Fin k) : R.rc (t + 1) i =
    (rule (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (mobs R.lab (R.pos t) (R.rc t) i)).1 := (R.hstep t i).2

/-- Successor step for the position of a `DRun`: the position of agent `i` at `t + 1` is `mv R.G` applied to `R.pos t i` and the action (second component) of `rule` applied at time `t`, with the same degree, reverse-port, label, record and neighbour arguments as in `rc_succ`. This is the position half of `R.hstep t i`. -/
theorem DecideAux.pos_succ (R : DRun n D k) (t : ℕ) (i : Fin k) : R.pos (t + 1) i = mv R.G (R.pos t i)
    (rule (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (mobs R.lab (R.pos t) (R.rc t) i)).2 := (R.hstep t i).1

/-- The local invariant: the slot, unsettled agents untouched, away only in slot 2 and only
undecided. -/
def DecideAux.LInv (R : DRun n D k) (t : ℕ) (i : Fin k) : Prop :=
  (R.rc t i).slot = t % 3 ∧
  ((R.rc t i).dd.set = false → (R.rc t i).away = false ∧ (R.rc t i).col = .undec ∧
      (R.rc t i).known = 0 ∧ (R.rc t i).ok = 0) ∧
  (t % 3 ≠ 2 → (R.rc t i).away = false) ∧
  ((R.rc t i).away = true → (R.rc t i).col = .undec)

/-- The local invariant of a `DRun` holds at every time `t` and for every agent `i`: the record's `slot` is `t % 3`; while `dd` is unset the agent is not away, undecided, and has `known = 0` and `ok = 0`; away can occur only when `t % 3 = 2`; and an away agent is undecided. The proof is by induction on `t`, using `rc_succ` and the `rule` facts `r_slot`, `r_unset`, `r_away` and `r_away2`. -/
theorem DecideAux.linv (R : DRun n D k) : ∀ t i, LInv R t i := by
  intro t
  induction t with
  | zero => intro i; simp [LInv, R.hinit]
  | succ t ih =>
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := ih i
    unfold LInv
    rw [rc_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [r_slot, h1, nextSlot]; omega
    · intro hf
      have hs : (R.rc t i).dd.set = false := by
        cases hs : (R.rc t i).dd.set
        · rfl
        · rw [r_set hs] at hf; exact hf
      obtain ⟨e1, e2, e3, e4⟩ := r_unset (deg := R.G.degree (R.pos t i)) (arr := rv R.G (R.pos t i))
        (O := mobs R.lab (R.pos t) (R.rc t) i) (x := R.lab i) hs
      obtain ⟨f1, f2, f3, f4⟩ := h2 hs
      exact ⟨e1.trans f1, e2.trans f2, e3.trans f3, e4.trans f4⟩
    · intro ht
      by_cases hm : t % 3 = 2
      · exact r_away2 (by omega) (by omega) (fun h => (h2 h).1) h4
      · cases ha : (rule (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
            (mobs R.lab (R.pos t) (R.rc t) i)).1.away
        · rfl
        · rcases r_away ha with ⟨hs1, _⟩ | ha'
          · omega
          · rw [h3 hm] at ha'; exact absurd ha' (by simp)
    · intro ha
      by_cases hm : t % 3 = 2
      · rw [r_away2 (by omega) (by omega) (fun h => (h2 h).1) h4] at ha; exact absurd ha (by simp)
      · rcases r_away ha with ⟨_, hc⟩ | ha'
        · exact hc
        · rw [h3 hm] at ha'; exact absurd ha' (by simp)

/-- The `slot` field of agent `i`'s record `R.rc t i` at round `t` is `t % 3`: the round modulo 3, read from the run invariant `linv R t i`. -/
theorem DecideAux.slot_eq (R : DRun n D k) (t : ℕ) (i : Fin k) : (R.rc t i).slot = t % 3 := (linv R t i).1

/-- Persistence of being settled in one step: if `(R.rc t i).dd.set = true` at round `t`, then it is still `true` at round `t + 1` for the same agent `i`. -/
theorem DecideAux.set_succ (R : DRun n D k) {t : ℕ} {i : Fin k} (h : (R.rc t i).dd.set = true) :
    (R.rc (t + 1) i).dd.set = true := by
  rw [rc_succ]; exact r_set h

/-- Persistence of being settled over any later round: if `(R.rc t i).dd.set = true` and `t ≤ t'`, then `(R.rc t' i).dd.set = true` for the same agent `i`. -/
theorem DecideAux.set_le (R : DRun n D k) {t : ℕ} {i : Fin k} (h : (R.rc t i).dd.set = true) {t' : ℕ} (ht : t ≤ t') :
    (R.rc t' i).dd.set = true := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact set_succ R ih

/-- The walker record `dd` is unchanged from round `t` to round `t + 1` whenever `t % 3 ≠ 0`, i.e. outside the decision phase at multiples of 3. -/
theorem DecideAux.dd_succ (R : DRun n D k) {t : ℕ} {i : Fin k} (h : t % 3 ≠ 0) : (R.rc (t + 1) i).dd = (R.rc t i).dd := by
  rw [rc_succ]; exact r_dd (by rw [slot_eq]; exact h)

/-- A decided agent is settled: if `(R.rc t i).col ≠ .undec`, then `(R.rc t i).dd.set = true` for agent `i` at round `t`. -/
theorem DecideAux.set_of_dec (R : DRun n D k) {t : ℕ} {i : Fin k} (hc : (R.rc t i).col ≠ .undec) :
    (R.rc t i).dd.set = true := by
  cases hs : (R.rc t i).dd.set
  · exact absurd ((linv R t i).2.1 hs).2.1 hc
  · rfl

/-- Once decided, an agent stays put for one step: if `(R.rc t i).col ≠ .undec`, then at round `t + 1` the colour is the same and `R.pos (t + 1) i = R.pos t i`. -/
theorem DecideAux.dec_succ (R : DRun n D k) {t : ℕ} {i : Fin k} (hc : (R.rc t i).col ≠ .undec) :
    (R.rc (t + 1) i).col = (R.rc t i).col ∧ R.pos (t + 1) i = R.pos t i := by
  obtain ⟨e1, e2⟩ := r_dec (deg := R.G.degree (R.pos t i)) (arr := rv R.G (R.pos t i))
    (O := mobs R.lab (R.pos t) (R.rc t) i) (x := R.lab i) (set_of_dec R hc) hc
  rw [rc_succ, pos_succ, e2]; exact ⟨e1, rfl⟩

/-- Once decided, an agent stays decided and in place over any later round: if `(R.rc t i).col ≠ .undec` and `t ≤ t'`, then `(R.rc t' i).col = (R.rc t i).col` and `R.pos t' i = R.pos t i`. -/
theorem DecideAux.dec_le (R : DRun n D k) {t : ℕ} {i : Fin k} (hc : (R.rc t i).col ≠ .undec) {t' : ℕ} (ht : t ≤ t') :
    (R.rc t' i).col = (R.rc t i).col ∧ R.pos t' i = R.pos t i := by
  induction t', ht using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ m _ ih =>
    have hm : (R.rc m i).col ≠ .undec := by rw [ih.1]; exact hc
    obtain ⟨a, b⟩ := dec_succ R hm
    exact ⟨a.trans ih.1, b.trans ih.2⟩

/-- Undecidedness propagates backwards: if `t ≤ t'` and `(R.rc t' i).col = .undec`, then `(R.rc t i).col = .undec` for the same agent `i`. -/
theorem DecideAux.und_of (R : DRun n D k) {t t' : ℕ} {i : Fin k} (ht : t ≤ t') (h : (R.rc t' i).col = .undec) :
    (R.rc t i).col = .undec := by
  by_contra hc
  have := (dec_le R hc ht).1
  rw [h] at this; exact hc this.symm

/-- The `ok` port mask is monotone: if bit `q` of `(R.rc t i).ok` is set and `t ≤ t'`, then bit `q` of `(R.rc t' i).ok` is still set for the same agent `i`. -/
theorem DecideAux.ok_le (R : DRun n D k) {t : ℕ} {i : Fin k} {q : ℕ} (h : (R.rc t i).ok.testBit q = true) {t' : ℕ}
    (ht : t ≤ t') : (R.rc t' i).ok.testBit q = true := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ m _ ih => rw [rc_succ]; exact r_ok ih

/-- The `known` port mask is monotone: if bit `q` of `(R.rc t i).known` is set and `t ≤ t'`, then bit `q` of `(R.rc t' i).known` is still set for the same agent `i`. -/
theorem DecideAux.known_le (R : DRun n D k) {t : ℕ} {i : Fin k} {q : ℕ} (h : (R.rc t i).known.testBit q = true) {t' : ℕ}
    (ht : t ≤ t') : (R.rc t' i).known.testBit q = true := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ m _ ih => rw [rc_succ]; exact r_known ih


/-- At a decision-phase round (`t % 3 = 0`) with `(R.rc t i).dd.set = true`, a settled agent does not move: `R.pos (t + 1) i = R.pos t i`. -/
theorem DecideAux.pz (R : DRun n D k) {t : ℕ} {i : Fin k} (hm : t % 3 = 0) (hs : (R.rc t i).dd.set = true) :
    R.pos (t + 1) i = R.pos t i := by
  rw [pos_succ, rule_zero_set (by rw [slot_eq]; exact hm) hs]; rfl

/-- At a round with `t % 3 = 1` and `(R.rc t i).dd.set = true`, the next step either keeps agent `i` in place with `away = false`, or sends it out along `ptr`: then `away = true`, `ptr < R.G.degree (R.pos t i)`, `R.pos (t + 1) i = nb R.G (R.pos t i) (R.rc (t + 1) i).ptr` and `back` is the reverse port `rv R.G (R.pos t i) (R.rc (t + 1) i).ptr`. -/
theorem DecideAux.p1 (R : DRun n D k) {t : ℕ} {i : Fin k} (hm : t % 3 = 1) (hs : (R.rc t i).dd.set = true) :
    ((R.rc (t + 1) i).away = false ∧ R.pos (t + 1) i = R.pos t i) ∨
    ((R.rc (t + 1) i).away = true ∧ (R.rc (t + 1) i).ptr < R.G.degree (R.pos t i) ∧
      R.pos (t + 1) i = nb R.G (R.pos t i) (R.rc (t + 1) i).ptr ∧
      (R.rc (t + 1) i).back = rv R.G (R.pos t i) (R.rc (t + 1) i).ptr) := by
  have ha0 : (R.rc t i).away = false := (linv R t i).2.2.1 (by omega)
  rw [rc_succ, pos_succ]
  rcases r_mv1 (deg := R.G.degree (R.pos t i)) (arr := rv R.G (R.pos t i))
    (O := mobs R.lab (R.pos t) (R.rc t) i) (x := R.lab i) (by rw [slot_eq]; exact hm) hs with
    ⟨e1, e2⟩ | ⟨p, hp, e1, e2, e3, e4⟩
  · left; rw [e1, e2, ha0]; exact ⟨rfl, rfl⟩
  · right; rw [e1, e2, e3, e4]; exact ⟨rfl, hp, rfl, rfl⟩

theorem DecideAux.p2 (R : DRun n D k) {t : ℕ} {i : Fin k} (hm : t % 3 = 2) (hs : (R.rc t i).dd.set = true) :
    ((R.rc t i).away = true ∧ R.pos (t + 1) i = nb R.G (R.pos t i) (R.rc t i).back) ∨
    ((R.rc t i).away = false ∧ R.pos (t + 1) i = R.pos t i) := by
  rw [pos_succ]
  rcases r_mv2 (deg := R.G.degree (R.pos t i)) (arr := rv R.G (R.pos t i))
    (O := mobs R.lab (R.pos t) (R.rc t) i) (x := R.lab i) (by rw [slot_eq]; omega)
    (by rw [slot_eq]; omega) hs (linv R t i).2.2.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; rw [e2]; exact ⟨e1, rfl⟩
  · right; rw [e2]; exact ⟨e1, rfl⟩

theorem DecideAux.p_one (R : DRun n D k) {t : ℕ} {i : Fin k} (hm : t % 3 = 1) (hs : (R.rc t i).dd.set = true) :
    R.pos (t + 2) i = R.pos t i := by
  have hs1 := set_succ R hs
  rcases p1 R hm hs with ⟨a1, b1⟩ | ⟨a1, c1, b1, d1⟩
  · rcases p2 R (t := t + 1) (by omega) hs1 with ⟨a2, _⟩ | ⟨_, b2⟩
    · rw [a1] at a2; exact absurd a2 (by simp)
    · rw [b2, b1]
  · rcases p2 R (t := t + 1) (by omega) hs1 with ⟨_, b2⟩ | ⟨a2, _⟩
    · rw [b2, d1, b1]; exact (Dispersion.IDDFS.nb_back R.G (R.pos t i) c1).1
    · rw [a1] at a2; exact absurd a2 (by simp)

theorem DecideAux.p3 (R : DRun n D k) {t : ℕ} {i : Fin k} (hm : t % 3 = 0) (hs : (R.rc t i).dd.set = true) :
    R.pos (t + 3) i = R.pos t i := by
  rw [show t + 3 = (t + 1) + 2 by omega, p_one R (by omega) (set_succ R hs), pz R hm hs]

theorem DecideAux.p3m (R : DRun n D k) {t : ℕ} {i : Fin k} (hm : t % 3 = 0) (hs : (R.rc t i).dd.set = true) :
    ∀ m, R.pos (t + 3 * m) i = R.pos t i := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show t + 3 * (m + 1) = (t + 3 * m) + 3 by ring,
      p3 R (by omega) (set_le R hs (by omega)), ih]


theorem DecideAux.home {R : DRun n D k} {T0 : ℕ} (h0 : R.Dispersed T0) {t : ℕ} {i : Fin k} (hm : t % 3 = 0)
    (hs : (R.rc t i).dd.set = true) : R.pos t i = R.pos T0 i := by
  obtain ⟨hT, hall, _⟩ := h0
  rcases le_total t T0 with h | h
  · have := p3m R hm hs ((T0 - t) / 3)
    rw [show t + 3 * ((T0 - t) / 3) = T0 by omega] at this
    exact this.symm
  · have := p3m R hT (hall i) ((t - T0) / 3)
    rwa [show T0 + 3 * ((t - T0) / 3) = t by omega] at this

theorem DecideAux.home1 {R : DRun n D k} {T0 : ℕ} (h0 : R.Dispersed T0) {t : ℕ} {i : Fin k} (hm : t % 3 = 1)
    (hs : (R.rc t i).dd.set = true) : R.pos t i = R.pos T0 i := by
  rw [← p_one R hm hs]
  exact home h0 (by omega) (set_le R hs (by omega))

/-- **Where a settled agent is**: at home, or (in slot 2, away) at the neighbour through `ptr`. -/
theorem DecideAux.posInv {R : DRun n D k} {T0 : ℕ} (h0 : R.Dispersed T0) {t : ℕ} {i : Fin k}
    (hs : (R.rc t i).dd.set = true) :
    ((R.rc t i).away = true → (R.rc t i).ptr < R.G.degree (R.pos T0 i) ∧
      R.pos t i = nb R.G (R.pos T0 i) (R.rc t i).ptr ∧
      (R.rc t i).back = rv R.G (R.pos T0 i) (R.rc t i).ptr) ∧
    ((R.rc t i).away = false → R.pos t i = R.pos T0 i) := by
  have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · have ha := (linv R t i).2.2.1 (by omega)
    refine ⟨fun h => by rw [ha] at h; exact absurd h (by simp), fun _ => home h0 hm hs⟩
  · have ha := (linv R t i).2.2.1 (by omega)
    refine ⟨fun h => by rw [ha] at h; exact absurd h (by simp), fun _ => home1 h0 hm hs⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have hsu : (R.rc u i).dd.set = true := by rw [← dd_succ R (by omega)]; exact hs
    have hu := home1 h0 (by omega) hsu
    rcases p1 R (by omega) hsu with ⟨a1, b1⟩ | ⟨a1, c1, b1, d1⟩
    · refine ⟨fun h => by rw [a1] at h; exact absurd h (by simp), fun _ => b1.trans hu⟩
    · rw [hu] at c1 b1 d1
      exact ⟨fun _ => ⟨c1, b1, d1⟩, fun h => by rw [a1] at h; exact absurd h (by simp)⟩


/-- The bits and colours of a settled agent tell the truth about its neighbours. -/
def DecideAux.MInv (R : DRun n D k) (T0 t : ℕ) : Prop := ∀ i, (R.rc t i).dd.set = true →
  (∀ q, q < R.G.degree (R.pos T0 i) → (R.rc t i).ok.testBit q = true →
    ∀ j, R.pos T0 j = nb R.G (R.pos T0 i) q → R.lab j < R.lab i ∨ (R.rc t j).col = .white) ∧
  (∀ q, q < R.G.degree (R.pos T0 i) → (R.rc t i).known.testBit q = true →
    ∀ j, R.pos T0 j = nb R.G (R.pos T0 i) q → R.lab j < R.lab i → (R.rc t i).ok.testBit q = true) ∧
  ((R.rc t i).col = .black → ∀ q, q < R.G.degree (R.pos T0 i) → (R.rc t i).ok.testBit q = true) ∧
  ((R.rc t i).col = .white → ∃ q, q < R.G.degree (R.pos T0 i) ∧
    ∃ j, R.pos T0 j = nb R.G (R.pos T0 i) q ∧ (R.rc t j).col = .black)

theorem DecideAux.wh_succ {R : DRun n D k} {t : ℕ} {j : Fin k} (h : (R.rc t j).col = .white) : (R.rc (t + 1) j).col = .white := by
  rw [(dec_succ R (by rw [h]; simp)).1, h]

theorem DecideAux.bl_succ {R : DRun n D k} {t : ℕ} {j : Fin k} (h : (R.rc t j).col = .black) : (R.rc (t + 1) j).col = .black := by
  rw [(dec_succ R (by rw [h]; simp)).1, h]

/-- The invariant carries over when the colour and the bits of the agent do not change. -/
theorem DecideAux.minv_same {R : DRun n D k} {T0 t : ℕ} {i : Fin k}
    (I : (∀ q, q < R.G.degree (R.pos T0 i) → (R.rc t i).ok.testBit q = true →
      ∀ j, R.pos T0 j = nb R.G (R.pos T0 i) q → R.lab j < R.lab i ∨ (R.rc t j).col = .white) ∧
    (∀ q, q < R.G.degree (R.pos T0 i) → (R.rc t i).known.testBit q = true →
      ∀ j, R.pos T0 j = nb R.G (R.pos T0 i) q → R.lab j < R.lab i → (R.rc t i).ok.testBit q = true) ∧
    ((R.rc t i).col = .black → ∀ q, q < R.G.degree (R.pos T0 i) → (R.rc t i).ok.testBit q = true) ∧
    ((R.rc t i).col = .white → ∃ q, q < R.G.degree (R.pos T0 i) ∧
      ∃ j, R.pos T0 j = nb R.G (R.pos T0 i) q ∧ (R.rc t j).col = .black))
    (ec : (R.rc (t + 1) i).col = (R.rc t i).col) (ek : (R.rc (t + 1) i).known = (R.rc t i).known)
    (eo : (R.rc (t + 1) i).ok = (R.rc t i).ok) :
    (∀ q, q < R.G.degree (R.pos T0 i) → (R.rc (t + 1) i).ok.testBit q = true →
      ∀ j, R.pos T0 j = nb R.G (R.pos T0 i) q → R.lab j < R.lab i ∨ (R.rc (t + 1) j).col = .white) ∧
    (∀ q, q < R.G.degree (R.pos T0 i) → (R.rc (t + 1) i).known.testBit q = true →
      ∀ j, R.pos T0 j = nb R.G (R.pos T0 i) q → R.lab j < R.lab i →
        (R.rc (t + 1) i).ok.testBit q = true) ∧
    ((R.rc (t + 1) i).col = .black → ∀ q, q < R.G.degree (R.pos T0 i) →
      (R.rc (t + 1) i).ok.testBit q = true) ∧
    ((R.rc (t + 1) i).col = .white → ∃ q, q < R.G.degree (R.pos T0 i) ∧
      ∃ j, R.pos T0 j = nb R.G (R.pos T0 i) q ∧ (R.rc (t + 1) j).col = .black) := by
  obtain ⟨I1, I2, I3, I4⟩ := I
  rw [ec, ek, eo]
  refine ⟨fun q hq hok j hj => (I1 q hq hok j hj).imp id wh_succ, I2, I3, fun hw => ?_⟩
  obtain ⟨q, hq, j, hj, hb⟩ := I4 hw
  exact ⟨q, hq, j, hj, bl_succ hb⟩

theorem DecideAux.minv {R : DRun n D k} {T0 : ℕ} (h0 : R.Dispersed T0) : ∀ t, MInv R T0 t := by
  have hinj : ∀ a b, R.pos T0 a = R.pos T0 b → a = b := h0.2.2
  intro t
  induction t with
  | zero => intro i hs; simp [R.hinit] at hs
  | succ t ih =>
    intro i hs'
    by_cases hs : (R.rc t i).dd.set = true
    swap
    · have hsf : (R.rc t i).dd.set = false := by simpa using hs
      obtain ⟨_, f2, f3, f4⟩ := (linv R t i).2.1 hsf
      obtain ⟨_, e2, e3, e4⟩ := r_unset (deg := R.G.degree (R.pos t i)) (arr := rv R.G (R.pos t i))
        (O := mobs R.lab (R.pos t) (R.rc t) i) (x := R.lab i) hsf
      rw [rc_succ, e2, e3, e4, f2, f3, f4]
      simp
    have I := ih i hs
    set O := mobs R.lab (R.pos t) (R.rc t) i with hO
    have hslot := slot_eq R t i
    rcases rule_cases (deg := R.G.degree (R.pos t i)) (arr := rv R.G (R.pos t i)) (O := O)
      (x := R.lab i) (s := R.rc t i) with
      ⟨h0', h⟩ | ⟨h0', hs0, h | h⟩ | ⟨h0', hs0, hc, h⟩ | ⟨h1, hs0, hc, ha, h⟩ | ⟨h1, hs0, hc, h⟩ |
      ⟨h1, hs0, hc, p, hp, h⟩ | ⟨h0', h1, hs0, hc, ha, h⟩ | ⟨h0', h1, hs0, hc, ha, h⟩
    · exact minv_same I (by rw [rc_succ, h]) (by rw [rc_succ, h]) (by rw [rc_succ, h])
    · rw [hs] at hs0; exact absurd hs0 (by simp)
    · rw [hs] at hs0; exact absurd hs0 (by simp)
    · exact minv_same I (by rw [rc_succ, h]) (by rw [rc_succ, h]) (by rw [rc_succ, h])
    · -- becomes black: every port is ok
      have hpos : R.pos t i = R.pos T0 i :=
        (posInv h0 hs).2 ((linv R t i).2.2.1 (by omega))
      obtain ⟨I1, I2, _, _⟩ := I
      have e : R.rc (t + 1) i = { { R.rc t i with slot := nextSlot (R.rc t i).slot } with col := .black } := by
        rw [rc_succ, h]
      rw [e]
      refine ⟨fun q hq hok j hj => (I1 q hq hok j hj).imp id wh_succ, I2, fun _ q hq => ?_,
        fun hw => absurd hw (by simp)⟩
      rw [allOk_iff, hpos] at ha
      exact ha q hq
    · exact minv_same I (by rw [rc_succ, h]) (by rw [rc_succ, h]) (by rw [rc_succ, h])
    · exact minv_same I (by rw [rc_succ, h]) (by rw [rc_succ, h]) (by rw [rc_succ, h])
    · -- away: reads the owner
      obtain ⟨I1, I2, I3, I4⟩ := I
      obtain ⟨hptr, hpos, _⟩ := (posInv h0 hs).1 ha
      have e : R.rc (t + 1) i = tick { seeOwner (R.lab i) { R.rc t i with slot := nextSlot (R.rc t i).slot }
          (owner O) with away := false } := by rw [rc_succ, h]
      rw [e]
      simp only [tick_col, tick_known, tick_ok]
      cases hOw : owner O with
      | none =>
        exact ⟨fun q hq hok j hj => (I1 q hq hok j hj).imp id wh_succ, I2, I3, fun hw => by
          obtain ⟨q, hq, j, hj, hb⟩ := I4 hw; exact ⟨q, hq, j, hj, bl_succ hb⟩⟩
      | some m =>
        obtain ⟨y, o⟩ := m
        obtain ⟨hmO, hos, hoa⟩ := owner_some hOw
        obtain ⟨a, _, hpa, hm⟩ := mem_mobs.1 hmO
        simp only [Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have hpa' : R.pos t a = R.pos T0 a := (posInv h0 hos).2 hoa
        have hja : ∀ j, R.pos T0 j = nb R.G (R.pos T0 i) (R.rc t i).ptr → j = a := by
          intro j hj; apply hinj; rw [hj, ← hpos, ← hpa, hpa']
        by_cases hb : (R.rc t a).col = .black
        · rw [see_black hb]
          refine ⟨fun q hq hok j hj => (I1 q hq hok j hj).imp id wh_succ, I2, fun hc => absurd hc (by simp),
            fun _ => ⟨(R.rc t i).ptr, hptr, a, ?_, bl_succ hb⟩⟩
          rw [← hpa', hpa, hpos]
        by_cases hg : R.lab a < R.lab i ∨ (R.rc t a).col = .white
        · rw [see_good hb hg]
          simp only
          refine ⟨fun q hq hok j hj => ?_, fun q hq hkn j hj hl => ?_, fun hc' => by rw [hc] at hc'; exact absurd hc' (by simp),
            fun hc' => by rw [hc] at hc'; exact absurd hc' (by simp)⟩
          · rcases tb_or.1 hok with hok | hok
            · exact (I1 q hq hok j hj).imp id wh_succ
            · rw [tb_pow] at hok; subst hok
              rw [hja j hj]; exact hg.imp id wh_succ
          · rcases tb_or.1 hkn with hkn | hkn
            · exact tb_or.2 (Or.inl (I2 q hq hkn j hj hl))
            · exact tb_or.2 (Or.inr hkn)
        · rw [see_pend hb hg]
          simp only
          refine ⟨fun q hq hok j hj => (I1 q hq hok j hj).imp id wh_succ, fun q hq hkn j hj hl => ?_,
            fun hc' => by rw [hc] at hc'; exact absurd hc' (by simp), fun hc' => by rw [hc] at hc'; exact absurd hc' (by simp)⟩
          rcases tb_or.1 hkn with hkn | hkn
          · exact I2 q hq hkn j hj hl
          · rw [tb_pow] at hkn; subst hkn
            rw [hja j hj] at hl; exact absurd (Or.inl hl) hg
    · -- at home: hears the visitors
      obtain ⟨I1, I2, _, _⟩ := I
      have hpos : R.pos t i = R.pos T0 i := (posInv h0 hs).2 ha
      have e : R.rc (t + 1) i = tick (hear (R.G.degree (R.pos t i)) (R.lab i)
          { R.rc t i with slot := nextSlot (R.rc t i).slot } O) := by rw [rc_succ, h]
      rw [e]
      simp only [tick_col, tick_known, tick_ok, hear]
      have hvis : ∀ m ∈ O, IsVisitor m → ∀ q, m.2.back = q →
          ∃ a, (R.lab a, R.rc t a) = m ∧ R.pos T0 a = nb R.G (R.pos T0 i) q := by
        intro m hm hv q hq
        obtain ⟨a, _, hpa, rfl⟩ := mem_mobs.1 hm
        obtain ⟨hsa, haa⟩ := hv
        obtain ⟨c1, c2, c3⟩ := (posInv h0 hsa).1 haa
        refine ⟨a, rfl, ?_⟩
        simp only at hq
        rw [← hq, ← hpos, ← hpa, c2, c3]
        exact ((Dispersion.IDDFS.nb_back R.G (R.pos T0 a) c1).1).symm
      refine ⟨fun q hq hok j hj => ?_, fun q hq hkn j hj hl => ?_, fun hc' => by rw [hc] at hc'; exact absurd hc' (by simp),
        fun hc' => by rw [hc] at hc'; exact absurd hc' (by simp)⟩
      · rcases tb_or.1 hok with hok | hok
        · exact (I1 q hq hok j hj).imp id wh_succ
        · obtain ⟨_, m, hm, hv, hb, hlt⟩ := tb_mask.1 hok
          obtain ⟨a, rfl, ha'⟩ := hvis m hm hv q hb
          rw [hinj j a (hj.trans ha'.symm)]; exact Or.inl hlt
      · rcases tb_or.1 hkn with hkn | hkn
        · exact tb_or.2 (Or.inl (I2 q hq hkn j hj hl))
        · obtain ⟨hqd, m, hm, hv, hb⟩ := tb_mask.1 hkn
          obtain ⟨a, rfl, ha'⟩ := hvis m hm hv q hb
          rw [hinj j a (hj.trans ha'.symm)] at hl
          exact tb_or.2 (Or.inr (tb_mask.2 ⟨hqd, _, hm, hv, hb, hl⟩))


/-- The measure: for an undecided agent, one more than the number of its ports not yet `ok`. -/
noncomputable def DecideAux.mu (R : DRun n D k) (T0 t : ℕ) (i : Fin k) : ℕ :=
  if (R.rc t i).col = .undec then
    ((Finset.range (R.G.degree (R.pos T0 i))).filter
      (fun q => (R.rc t i).ok.testBit q = false)).card + 1
  else 0

theorem DecideAux.mu_succ {R : DRun n D k} {T0 t : ℕ} {i : Fin k} : mu R T0 (t + 1) i ≤ mu R T0 t i := by
  unfold mu
  split_ifs with h1 h2
  · apply Nat.add_le_add_right
    apply Finset.card_le_card
    intro q
    simp only [Finset.mem_filter]
    rintro ⟨hq, hf⟩
    refine ⟨hq, ?_⟩
    cases hb : (R.rc t i).ok.testBit q
    · rfl
    · rw [ok_le R hb (Nat.le_succ t)] at hf; exact hf
  · exact absurd (und_of R (Nat.le_succ t) h1) h2
  all_goals simp

theorem DecideAux.mu_le {R : DRun n D k} {T0 t : ℕ} {i : Fin k} {t' : ℕ} (ht : t ≤ t') : mu R T0 t' i ≤ mu R T0 t i := by
  induction t', ht using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact mu_succ.trans ih

theorem DecideAux.mu_bound {R : DRun n D k} {T0 t : ℕ} {i : Fin k} : mu R T0 t i ≤ R.G.degree (R.pos T0 i) + 1 := by
  unfold mu
  split_ifs
  · have := (Finset.card_filter_le (Finset.range (R.G.degree (R.pos T0 i)))
      (fun q => (R.rc t i).ok.testBit q = false))
    rw [Finset.card_range] at this
    omega
  · omega

/-- Every neighbour with a higher label is decided. -/
def DecideAux.Hn (R : DRun n D k) (T0 s : ℕ) (i : Fin k) : Prop :=
  ∀ q, q < R.G.degree (R.pos T0 i) → ∀ j, R.pos T0 j = nb R.G (R.pos T0 i) q →
    R.lab i < R.lab j → (R.rc s j).col ≠ .undec

theorem DecideAux.hn_mono {R : DRun n D k} {T0 s s' : ℕ} {i : Fin k} (hn : Hn R T0 s i) (h : s ≤ s') : Hn R T0 s' i := by
  intro q hq j hj hl
  have := hn q hq j hj hl
  rw [(dec_le R this h).1]; exact this

theorem DecideAux.phc {R : DRun n D k} {s : ℕ} {i : Fin k} (hm : s % 3 = 0) (hs : (R.rc s i).dd.set = true)
    (hd : (R.rc (s + 1 + 1 + 1) i).col = .undec) :
    (R.rc (s + 1 + 1 + 1) i).ph = !(R.rc s i).ph ∧
      ((R.rc s i).ph = false → (R.rc (s + 1 + 1 + 1) i).rj = (R.rc s i).rj) := by
  have hu1 : (R.rc (s + 1) i).col = .undec := und_of R (by omega) hd
  have hu2 : (R.rc (s + 1 + 1) i).col = .undec := und_of R (by omega) hd
  have e1 : R.rc (s + 1) i = { R.rc s i with slot := nextSlot (R.rc s i).slot, dd := Dispersion.IDDFS.flip (R.rc s i).dd } := by
    rw [rc_succ, rule_zero_set (by rw [slot_eq]; exact hm) hs]
  have hs1 := set_succ R hs
  have hs2 := set_succ R hs1
  obtain ⟨a1, b1⟩ := r_ph1 (deg := R.G.degree (R.pos (s + 1) i)) (arr := rv R.G (R.pos (s + 1) i))
    (O := mobs R.lab (R.pos (s + 1)) (R.rc (s + 1)) i) (x := R.lab i)
    (by rw [slot_eq]; omega) hs1 hu1
  obtain ⟨a2, b2⟩ := r_ph2 (deg := R.G.degree (R.pos (s + 1 + 1) i))
    (arr := rv R.G (R.pos (s + 1 + 1) i))
    (O := mobs R.lab (R.pos (s + 1 + 1)) (R.rc (s + 1 + 1)) i) (x := R.lab i)
    (by rw [slot_eq]; omega) (by rw [slot_eq]; omega) hs2 hu2
  rw [← rc_succ] at a1 b1 a2 b2
  rw [a2, a1, e1]
  refine ⟨rfl, fun hp => ?_⟩
  rw [b2 (by rw [a1, e1]; exact hp), b1, e1]

/-- **A probing cycle makes progress**: once every port is known and every higher neighbour is
decided, a cycle in which the agent probes decides it or makes one more port `ok`. -/
theorem DecideAux.probe_cycle {R : DRun n D k} {T0 T1 : ℕ} (h0 : R.Dispersed T0) (h01 : T0 ≤ T1) (h1 : R.AllKnown T1)
    (hsurj : ∀ v, ∃ j, R.pos T0 j = v) {s : ℕ} {i : Fin k} (hm : s % 3 = 0) (hT : T1 ≤ s)
    (hn : Hn R T0 s i) (hu : (R.rc s i).col = .undec)
    (hpr : probes (R.lab i) (R.rc s i) = true) : mu R T0 (s + 1 + 1 + 1) i < mu R T0 s i := by
  have hinj : ∀ a b, R.pos T0 a = R.pos T0 b → a = b := h0.2.2
  have hpos0 : 0 < mu R T0 s i := by simp [mu, hu]
  by_cases hd : (R.rc (s + 1 + 1 + 1) i).col = .undec
  swap
  · have : mu R T0 (s + 1 + 1 + 1) i = 0 := by simp [mu, hd]
    omega
  have hu1 : (R.rc (s + 1) i).col = .undec := und_of R (by omega) hd
  have hu2 : (R.rc (s + 1 + 1) i).col = .undec := und_of R (by omega) hd
  have hset : ∀ t, T0 ≤ t → ∀ j, (R.rc t j).dd.set = true := fun t ht j => set_le R (h0.2.1 j) ht
  have hs0 := hset s (by omega) i
  have hhome : R.pos s i = R.pos T0 i := home h0 hm hs0
  have hall : ∀ q, q < R.G.degree (R.pos T0 i) → (R.rc s i).known.testBit q = true := by
    intro q hq
    have huT : (R.rc T1 i).col = .undec := und_of R hT hu
    have hpT : R.pos T1 i = R.pos T0 i := home h0 h1.1 (hset T1 h01 i)
    exact known_le R (h1.2 i huT q (by rw [hpT]; exact hq)) hT
  have e1 : R.rc (s + 1) i = { R.rc s i with slot := nextSlot (R.rc s i).slot, dd := Dispersion.IDDFS.flip (R.rc s i).dd } := by
    rw [rc_succ, rule_zero_set (by rw [slot_eq]; exact hm) hs0]
  have hp1 : R.pos (s + 1) i = R.pos T0 i := (pz R hm hs0).trans hhome
  have hsl1 : (R.rc (s + 1) i).slot = 1 := by rw [slot_eq]; omega
  have hs1set : (R.rc (s + 1) i).dd.set = true := hset (s + 1) (by omega) i
  set deg := R.G.degree (R.pos T0 i) with hdeg
  set s1 : MSt := { R.rc (s + 1) i with slot := nextSlot (R.rc (s + 1) i).slot } with hs1
  have f1 : s1.ok = (R.rc s i).ok ∧ s1.known = (R.rc s i).known ∧ s1.rj = (R.rc s i).rj ∧
      s1.ph = (R.rc s i).ph := by rw [hs1, e1]; exact ⟨rfl, rfl, rfl, rfl⟩
  have e2 : R.rc (s + 1 + 1) i = (goOut deg (rv R.G (R.pos T0 i)) (R.lab i) s1).1 ∧
      R.pos (s + 1 + 1) i = mv R.G (R.pos T0 i) (goOut deg (rv R.G (R.pos T0 i)) (R.lab i) s1).2 := by
    rw [rc_succ R (s + 1) i, pos_succ R (s + 1) i, rule_one hsl1 hs1set hu1, hp1]; exact ⟨rfl, rfl⟩
  have hnot : allOk deg s1 = false := by
    cases hb : allOk deg s1
    · rfl
    · exfalso
      have : (R.rc (s + 1 + 1) i).col = .black := by rw [e2.1]; unfold goOut; simp [hb]
      rw [this] at hu2; exact absurd hu2 (by simp)
  obtain ⟨q, hq, hqok⟩ : ∃ q, q < deg ∧ (R.rc s i).ok.testBit q = false := by
    by_contra hc
    push Not at hc
    have : allOk deg s1 = true := allOk_iff.2 (fun q hq => by
      rw [f1.1]; cases hb : (R.rc s i).ok.testBit q
      · exact absurd hb (hc q hq)
      · rfl)
    rw [hnot] at this; exact absurd this (by simp)
  have hpend : pending s1 q = true := by
    simp [pending, f1.1, f1.2.1, hall q hq, hqok]
  obtain ⟨p, hnp⟩ := nextPending_ex hq hpend
  obtain ⟨hp, hpp⟩ := nextPending_spec hnp
  have hpok : (R.rc s i).ok.testBit p = false := by
    simp [pending, f1.1] at hpp; exact hpp.2
  have htarget : target deg s1 = some p := by
    unfold target
    rw [firstClear_none (fun q hq => by rw [f1.2.1]; exact hall q hq)]
    exact hnp
  have hprobe : probes (R.lab i) s1 = true := by
    simp only [probes] at hpr ⊢; rw [f1.2.2.1, f1.2.2.2]; exact hpr
  have hgo : goOut deg (rv R.G (R.pos T0 i)) (R.lab i) s1 =
      ({ s1 with away := true, back := rv R.G (R.pos T0 i) p, ptr := p }, .leave p) := by
    unfold goOut; simp [hnot, hprobe, htarget]
  rw [hgo] at e2
  obtain ⟨e2, hp2⟩ := e2
  -- round s + 2: slot 2, away
  have hsl2 : (R.rc (s + 1 + 1) i).slot = 2 := by rw [slot_eq]; omega
  have ha2 : (R.rc (s + 1 + 1) i).away = true := by rw [e2]
  have hs2set : (R.rc (s + 1 + 1) i).dd.set = true := hset (s + 1 + 1) (by omega) i
  set O := mobs R.lab (R.pos (s + 1 + 1)) (R.rc (s + 1 + 1)) i with hO
  have e3 : R.rc (s + 1 + 1 + 1) i = tick { seeOwner (R.lab i)
      { R.rc (s + 1 + 1) i with slot := nextSlot (R.rc (s + 1 + 1) i).slot } (owner O) with away := false } := by
    rw [rc_succ R (s + 1 + 1) i, rule_away (by omega) (by omega) hs2set hu2 ha2]
  -- the neighbour
  obtain ⟨j, hj⟩ := hsurj (nb R.G (R.pos T0 i) p)
  have hji : j ≠ i := by
    rintro rfl; exact R.hloop _ p hp hj.symm
  have hlt : R.lab i < R.lab j := by
    rcases lt_trichotomy (R.lab j) (R.lab i) with h | h | h
    · have := ((minv h0 s) i hs0).2.1 p hp (hall p hp) j hj h
      rw [hpok] at this; exact absurd this (by simp)
    · exact absurd (R.hlab h) hji
    · exact h
  have hjd : (R.rc s j).col ≠ .undec := hn p hp j hj hlt
  have hjd2 : (R.rc (s + 1 + 1) j).col = (R.rc s j).col := (dec_le R hjd (by omega)).1
  have hjs : (R.rc (s + 1 + 1) j).dd.set = true := hset _ (by omega) j
  have hja : (R.rc (s + 1 + 1) j).away = false := by
    cases ha : (R.rc (s + 1 + 1) j).away
    · rfl
    · have := (linv R (s + 1 + 1) j).2.2.2 ha
      rw [hjd2] at this; exact absurd this hjd
  have hpj : R.pos (s + 1 + 1) j = R.pos T0 j := (posInv h0 hjs).2 hja
  have hpi : R.pos (s + 1 + 1) i = R.pos T0 j := by rw [hp2, hj]; rfl
  obtain ⟨m, hOw⟩ := owner_ex (O := O) ⟨(R.lab j, R.rc (s + 1 + 1) j),
    mem_mobs.2 ⟨j, hji, by rw [hpj, hpi], rfl⟩, hjs, hja⟩
  obtain ⟨hmO, hms, hma⟩ := owner_some hOw
  obtain ⟨a, _, hpa, rfl⟩ := mem_mobs.1 hmO
  have haj : a = j := hinj a j (by rw [← (posInv h0 hms).2 hma, hpa, hpi])
  subst haj
  rw [hOw] at e3
  have hc2 : (R.rc (s + 1 + 1) a).col ≠ .undec := by rw [hjd2]; exact hjd
  by_cases hb : (R.rc (s + 1 + 1) a).col = .black
  · exfalso
    have : (R.rc (s + 1 + 1 + 1) i).col = .white := by rw [e3, see_black hb, tick_col]
    rw [this] at hd; exact absurd hd (by simp)
  have hw : (R.rc (s + 1 + 1) a).col = .white := by
    revert hb hc2; cases (R.rc (s + 1 + 1) a).col <;> simp
  rw [see_good hb (Or.inr hw)] at e3
  have hok3 : (R.rc (s + 1 + 1 + 1) i).ok = (R.rc s i).ok ||| 2 ^ p := by
    rw [e3, tick_ok]; simp only [e2]; rw [f1.1]
  unfold mu
  simp only [hd, hu, ↓reduceIte, hok3]
  apply Nat.add_lt_add_right
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range, hpok]; exact ⟨hp, trivial⟩
    · simp [Finset.mem_filter, Nat.testBit_or, Nat.testBit_two_pow]
  · intro q
    simp only [Finset.mem_filter, Nat.testBit_or, Bool.or_eq_false_iff]
    exact fun h => ⟨h.1, h.2.1⟩

theorem DecideAux.pair {R : DRun n D k} {T0 T1 : ℕ} (h0 : R.Dispersed T0) (h01 : T0 ≤ T1) (h1 : R.AllKnown T1)
    (hsurj : ∀ v, ∃ j, R.pos T0 j = v) {s : ℕ} {i : Fin k} (hm : s % 3 = 0) (hT : T1 ≤ s)
    (hn : Hn R T0 s i) (hu : (R.rc s i).col = .undec) (hph : (R.rc s i).ph = false) :
    mu R T0 (s + 6) i < mu R T0 s i := by
  have hs0 : (R.rc s i).dd.set = true := set_le R (h0.2.1 i) (by omega)
  have hpos0 : 0 < mu R T0 s i := by simp [mu, hu]
  by_cases hb : probes (R.lab i) (R.rc s i) = true
  · have h3 := probe_cycle h0 h01 h1 hsurj hm hT hn hu hb
    have := mu_le (R := R) (T0 := T0) (i := i) (show s + 1 + 1 + 1 ≤ s + 6 by omega)
    omega
  · by_cases hd : (R.rc (s + 1 + 1 + 1) i).col = .undec
    · obtain ⟨a, b⟩ := phc hm hs0 hd
      have hpr : probes (R.lab i) (R.rc (s + 1 + 1 + 1) i) = true := by
        simp only [probes] at hb ⊢; rw [a, b hph]; rw [hph] at hb ⊢; simpa using hb
      have h3 := probe_cycle h0 h01 h1 hsurj (s := s + 1 + 1 + 1) (by omega) (by omega)
        (hn_mono hn (by omega)) hd hpr
      have h2 := mu_le (R := R) (T0 := T0) (i := i) (show s ≤ s + 1 + 1 + 1 by omega)
      rw [show s + 1 + 1 + 1 + 1 + 1 + 1 = s + 6 by omega] at h3
      omega
    · have h3 : mu R T0 (s + 1 + 1 + 1) i = 0 := by simp [mu, hd]
      have := mu_le (R := R) (T0 := T0) (i := i) (show s + 1 + 1 + 1 ≤ s + 6 by omega)
      omega

theorem DecideAux.iter {R : DRun n D k} {T0 T1 : ℕ} (h0 : R.Dispersed T0) (h01 : T0 ≤ T1) (h1 : R.AllKnown T1)
    (hsurj : ∀ v, ∃ j, R.pos T0 j = v) {i : Fin k} : ∀ m s, s % 3 = 0 → T1 ≤ s → Hn R T0 s i →
    ((R.rc s i).ph = false ∨ (R.rc s i).col ≠ .undec) → mu R T0 s i ≤ m →
    (R.rc (s + 6 * m) i).col ≠ .undec := by
  intro m
  induction m with
  | zero =>
    intro s _ _ _ _ hmu hu
    simp only [Nat.mul_zero, Nat.add_zero] at hu
    have : 0 < mu R T0 s i := by simp [mu, hu]
    omega
  | succ m ih =>
    intro s hm hT hn hor hmu
    by_cases hu : (R.rc s i).col = .undec
    · have hph : (R.rc s i).ph = false := hor.resolve_right (by simpa using hu)
      have hs0 : (R.rc s i).dd.set = true := set_le R (h0.2.1 i) (by omega)
      have hlt := pair h0 h01 h1 hsurj hm hT hn hu hph
      by_cases hu6 : (R.rc (s + 6) i).col = .undec
      · have hu3 : (R.rc (s + 1 + 1 + 1) i).col = .undec := und_of R (by omega) hu6
        obtain ⟨a1, _⟩ := phc hm hs0 hu3
        obtain ⟨a2, _⟩ := phc (s := s + 1 + 1 + 1) (by omega) (set_le R hs0 (by omega))
          (by rw [show s + 1 + 1 + 1 + 1 + 1 + 1 = s + 6 by omega]; exact hu6)
        have hph6 : (R.rc (s + 6) i).ph = false := by
          rw [show s + 6 = s + 1 + 1 + 1 + 1 + 1 + 1 by omega, a2, a1, hph]; rfl
        have := ih (s + 6) (by omega) (by omega) (hn_mono hn (by omega)) (Or.inl hph6) (by omega)
        rwa [show s + 6 + 6 * m = s + 6 * (m + 1) by ring] at this
      · intro hc
        have := (dec_le R hu6 (show s + 6 ≤ s + 6 * (m + 1) by omega)).1
        rw [hc] at this; exact hu6 this.symm
    · intro hc
      have := (dec_le R hu (show s ≤ s + 6 * (m + 1) by omega)).1
      rw [hc] at this; exact hu this.symm

/-- **An agent whose higher neighbours are decided decides within `2 deg + 3` cycles.** -/
theorem DecideAux.decides_by {R : DRun n D k} {T0 T1 : ℕ} (h0 : R.Dispersed T0) (h01 : T0 ≤ T1) (h1 : R.AllKnown T1)
    (hsurj : ∀ v, ∃ j, R.pos T0 j = v) {s : ℕ} {i : Fin k} (hm : s % 3 = 0) (hT : T1 ≤ s)
    (hn : Hn R T0 s i) :
    (R.rc (s + 3 * (2 * R.G.degree (R.pos T0 i) + 3)) i).col ≠ .undec := by
  have hfin : ∀ t, t ≤ s + 3 * (2 * R.G.degree (R.pos T0 i) + 3) → (R.rc t i).col ≠ .undec →
      (R.rc (s + 3 * (2 * R.G.degree (R.pos T0 i) + 3)) i).col ≠ .undec :=
    fun t ht hc => by rw [(dec_le R hc ht).1]; exact hc
  have hs0 : (R.rc s i).dd.set = true := set_le R (h0.2.1 i) (by omega)
  have hb := mu_bound (R := R) (T0 := T0) (t := s) (i := i)
  by_cases hu : (R.rc s i).col = .undec
  swap
  · exact hfin s (by omega) hu
  cases hph : (R.rc s i).ph
  · exact hfin _ (by omega) (iter h0 h01 h1 hsurj _ s hm hT hn (Or.inl hph) hb)
  · by_cases hu3 : (R.rc (s + 1 + 1 + 1) i).col = .undec
    · obtain ⟨a1, _⟩ := phc hm hs0 hu3
      have hph3 : (R.rc (s + 1 + 1 + 1) i).ph = false := by rw [a1, hph]; rfl
      have hb3 := mu_bound (R := R) (T0 := T0) (t := s + 1 + 1 + 1) (i := i)
      exact hfin _ (by omega) (iter h0 h01 h1 hsurj _ (s + 1 + 1 + 1) (by omega) (by omega)
        (hn_mono hn (by omega)) (Or.inl hph3) hb3)
    · exact hfin _ (by omega) hu3

/-- The weight of an agent: `2 deg + 3` cycles. -/
def DecideAux.eW (R : DRun n D k) (T0 : ℕ) (j : Fin k) : ℕ := 2 * R.G.degree (R.pos T0 j) + 3

/-- The agents with a higher label. -/
noncomputable def DecideAux.up (R : DRun n D k) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => R.lab i < R.lab j)

/-
**The decision phase.**
Proof plan (all invariants hold from round 0; the home of an agent is its node in the dispersed
round `T0`):

* `linv`: the slot of every agent is `t % 3`; unsettled agents are undecided with no bits; an
  agent is away only in slot 2, and then undecided.
* `posInv`: a settled agent is at home, except in slot 2 when away, where it is at the neighbour
  through `ptr` with `back` the port back (settled agents never move otherwise, `p3m`, `home`).
* `minv` (safety): an `ok` port leads to a lower label or a white agent; a known port towards a
  lower label is `ok`; a black agent has every port `ok`; a white agent has a black neighbour.
  Hence two black agents are never adjacent, and every white agent has a black neighbour.
* Liveness: after `T1` an undecided agent whose higher neighbours are decided loses one non-`ok`
  port, or decides, in every cycle in which it probes (`probe_cycle`); it probes in one of every two
  aligned cycles (`phc`, `pair`), so it decides within `2 deg + 3` cycles (`decides_by`).  An
  induction down the labels gives the bound `T1 + 3 ∑ (2 deg + 3) ≤ T1 + 12 (∑ deg + k) + 12`.
-/
theorem DecideAux.decides_aux {R : DRun n D k} (hkn : k = n) {T0 T1 : ℕ} (h0 : R.Dispersed T0)
    (h01 : T0 ≤ T1) (h1 : R.AllKnown T1) :
    ∃ T, T1 ≤ T ∧ T ≤ T1 + 12 * (∑ v, R.G.degree v + k) + 12 ∧ R.Final T := by
  have hinj : Function.Injective (R.pos T0) := fun a b h => h0.2.2 a b h
  have hbij : Function.Bijective (R.pos T0) := by
    subst hkn
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  have hsurj : ∀ v, ∃ j, R.pos T0 j = v := hbij.2
  have key : ∀ m i, (up R i).card = m →
      (R.rc (T1 + 3 * ∑ j ∈ up R i, eW R T0 j + 3 * eW R T0 i) i).col ≠ .undec := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hci
      have hn : Hn R T0 (T1 + 3 * ∑ j ∈ up R i, eW R T0 j) i := by
        intro q hq j hj hl
        have hsub : up R j ⊆ up R i := fun l hl' => by
          simp only [up, Finset.mem_filter, Finset.mem_univ, true_and] at hl' ⊢; omega
        have hjF : j ∈ up R i := by simp [up, hl]
        have hjF' : j ∉ up R j := by simp [up]
        have hlt : (up R j).card < m :=
          hci ▸ Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨j, hjF, hjF'⟩)
        have hdj := ih _ hlt j rfl
        have hle : ∑ l ∈ up R j, eW R T0 l + eW R T0 j ≤ ∑ l ∈ up R i, eW R T0 l := by
          rw [add_comm, ← Finset.sum_insert hjF']
          exact Finset.sum_le_sum_of_subset (Finset.insert_subset hjF hsub)
        intro hc
        have := (dec_le R hdj (show T1 + 3 * ∑ l ∈ up R j, eW R T0 l + 3 * eW R T0 j ≤
          T1 + 3 * ∑ l ∈ up R i, eW R T0 l by omega)).1
        rw [hc] at this; exact hdj this.symm
      have h13 := h1.1
      exact decides_by h0 h01 h1 hsurj (by omega) (by omega) hn
  set W := ∑ j, eW R T0 j with hW
  have hsum : W = 2 * (∑ v, R.G.degree v) + 3 * k := by
    simp only [hW, eW, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hbij.sum_comp (fun v => R.G.degree v)]; ring
  refine ⟨T1 + 3 * W, by omega, by omega, ?_⟩
  have hall : ∀ a, (R.rc (T1 + 3 * W) a).col ≠ .undec := by
    intro a
    have hd := key _ a rfl
    have hle : ∑ j ∈ up R a, eW R T0 j + eW R T0 a ≤ W := by
      have ha : a ∉ up R a := by simp [up]
      rw [add_comm, ← Finset.sum_insert ha]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    intro hc
    have := (dec_le R hd (show _ ≤ T1 + 3 * W by omega)).1
    rw [hc] at this; exact hd this.symm
  have hT3 : (T1 + 3 * W) % 3 = 0 := by have := h1.1; omega
  have hsetT : ∀ a, (R.rc (T1 + 3 * W) a).dd.set = true := fun a => set_le R (h0.2.1 a) (by omega)
  have hhT : ∀ a, R.pos (T1 + 3 * W) a = R.pos T0 a := fun a => home h0 hT3 (hsetT a)
  have M := minv h0 (T1 + 3 * W)
  unfold DRun.Final
  refine ⟨fun t ht a => ?_, hall, fun a b hab => ?_, fun a b _ hadj hba => ?_, fun a hw => ?_⟩
  · obtain ⟨x, y⟩ := dec_le R (hall a) ht; exact ⟨y, x⟩
  · rw [hhT, hhT] at hab; exact hinj hab
  · rw [hhT, hhT] at hadj
    obtain ⟨q, hq, hqb⟩ := Dispersion.IDDFS.padj_nb hadj
    intro hbb
    have h1a := (M a (hsetT a)).1 q hq ((M a (hsetT a)).2.2.1 hba q hq) b hqb.symm
    have hback := Dispersion.IDDFS.nb_back R.G (R.pos T0 a) hq
    rw [hqb] at hback
    have h1b := (M b (hsetT b)).1 _ hback.2 ((M b (hsetT b)).2.2.1 hbb _ hback.2) a hback.1.symm
    rw [hbb] at h1a; rw [hba] at h1b
    simp at h1a h1b
    omega
  · obtain ⟨q, hq, j, hj, hb⟩ := (M a (hsetT a)).2.2.2 hw
    refine ⟨j, ?_, hb⟩
    rw [hhT, hhT, hj]
    have hD : q < D := lt_of_lt_of_le hq (R.G.degree_le _)
    exact ⟨⟨q, hD⟩, hq, by simp [nb, hD]⟩



/-- **The agents decide a maximal independent set** within `12 (∑ deg + k) + 12` rounds after
every port is known. -/
theorem DRun.decides (R : DRun n D k) (hkn : k = n) {T0 T1 : ℕ} (h0 : R.Dispersed T0)
    (h01 : T0 ≤ T1) (h1 : R.AllKnown T1) :
    ∃ T, T1 ≤ T ∧ T ≤ T1 + 12 * (∑ v, R.G.degree v + k) + 12 ∧ R.Final T := by
  exact DecideAux.decides_aux hkn h0 h01 h1

end MobilityMatters.Survey.MisAgents.Program
