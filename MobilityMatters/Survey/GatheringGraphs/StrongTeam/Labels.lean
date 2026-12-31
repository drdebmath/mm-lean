module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Transformed labels and the guess of the number of Byzantine agents: [Bouchard2022Polynomial], Propositions 2.1 and 4.1

Hub task #7146. Two combinatorial facts used by Algorithm GATHER, the polynomial-time gathering of
strong teams (Theorem 4.1, p. 34; its statement is in `Survey/GatheringGraphs/StrongTeamRows.lean`).
This file has no agents, no graph and no run, and it proves no row of the survey.

**The transformed label** (p. 7). If `b₁ … b_c` is the binary representation of a label, the transformed
label is `10 b₁b₁ … b_cb_c 01 10 b₁b₁ … b_cb_c 01`, of length `4c + 8`.
* `labelCode l` is the binary representation, most significant bit first, and `c = Nat.log2 l + 1`.
* **Label `0`.** The engine admits label `0`. Its representation here is the single bit `0`, so `c = 1`
  and its transformed label is `10 00 01 10 00 01`; `Nat.size 0 = 0`, so the number of bits equals
  `Nat.size l` only for `l ≠ 0` (`length_labelCode_eq_size`). Every theorem below holds for it too. The first bit
  of every other label is `1`.
* Positions are counted from `1`, as in the paper. `DifferAt s t i` asks that position `i` exists in
  **both** lists, so a position beyond the end of the shorter transformed label never counts.

**The guess of `f`** (p. 28). An agent that counts `p` agents evaluates
`max {y | (5y + 1)(y + 1) + 1 ≤ p}`, here the computable function `guessFaults p`.
* **When no `y` fits**, that is for `p ≤ 1`, the paper's maximum is over the empty set and has no value.
  `guessFaults` returns `0` there. The case occurs in the paper's subroutines (`CHECK-GATHERING`, p. 28,
  evaluates the maximum at the number of agents of the node, which is `1` for a lone agent), so this
  is a convention of ours. Proposition 4.1 does not depend on it: its hypotheses give `p ≥ 2`.

**Status.**

| Source | Lean name | Status |
|---|---|---|
| transformed label, p. 7 | `transformedLabel` | DEFINED |
| `c` is the length of the binary representation, p. 7 | `length_labelCode`, `length_labelCode_eq_size` | PROVED; the second for `l ≠ 0` |
| its length `4c + 8`, p. 7 | `length_transformedLabel` | PROVED |
| Proposition 2.1, p. 7 | `transformedLabel_differ` | PROVED; hypothesis: `l < l'` (label `0` included) |
| Proposition 2.1 for two distinct labels in any order | `transformedLabel_differ_of_ne` | PROVED; hypothesis: `l ≠ l'` |
| `max {y : (5y+1)(y+1)+1 ≤ p}`, p. 28 | `guessFaults`, `isGreatest_guessFaults` | DEFINED; PROVED to be the maximum; hypothesis: `2 ≤ p` |
| Proposition 4.1, p. 28 | `guessFaults_bounds` | PROVED; hypotheses: `(5f+1)(f+1)+1 ≤ g`, `b ≤ f`, team `p = g + b` |

The paper's proofs of both propositions are correct as printed, the case `c < y` of Proposition 2.1
included: there the differing positions are among `2c + 3, …, 2c + 6`, all at most `4c + 8`.
-/

namespace MobilityMatters.Survey.GatheringGraphs.StrongTeam.Labels

/-! ## Binary representations -/

/-- The binary representation `b₁ … b_c` of a label, most significant bit first. Label `0` is the single
bit `0`. -/
def labelCode (l : ℕ) : List Bool :=
  (List.range (Nat.log2 l + 1)).reverse.map (Nat.testBit l)

/-- The number `c` of bits of a label; it is `1` for the labels `0` and `1`. -/
@[simp] theorem length_labelCode (l : ℕ) : (labelCode l).length = Nat.log2 l + 1 := by
  simp [labelCode]

/-- For a positive label the number of bits is `Nat.size`, the measure of `AdviceLabelMeasure`. -/
theorem length_labelCode_eq_size {l : ℕ} (hl : l ≠ 0) : (labelCode l).length = Nat.size l := by
  rw [length_labelCode]
  refine Nat.le_antisymm ?_ (Nat.size_le.2 Nat.lt_log2_self)
  exact Nat.lt_size.2 (Nat.log2_self_le hl)

/-- Bit `k + 1` of the representation is the binary digit of weight `2 ^ (c - 1 - k)`. -/
theorem labelCode_getElem? (l k : ℕ) (hk : k ≤ Nat.log2 l) :
    (labelCode l)[k]? = some (l.testBit (Nat.log2 l - k)) := by
  have h : k < (labelCode l).length := by rw [length_labelCode]; omega
  rw [List.getElem?_eq_getElem h]
  simp [labelCode]

/-- The representation of label `0` is the single bit `0`. -/
theorem labelCode_zero : labelCode 0 = [false] := by decide

/-- The first bit of a positive label is `1`. -/
theorem labelCode_head (l : ℕ) (hl : l ≠ 0) : (labelCode l)[0]? = some true := by
  rw [labelCode_getElem? l 0 (Nat.zero_le _), Nat.sub_zero, Nat.testBit_log2 hl]

/-- A larger label has at least as many bits. Private: the public copies of this fact lie in proof files
of other families, too large to import here. -/
private theorem log2_mono {l l' : ℕ} (h : l ≤ l') : Nat.log2 l ≤ Nat.log2 l' := by
  by_cases h0 : l = 0
  · subst h0; simp
  · exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le h0).trans h)

/-- Two labels with the same representation are equal. -/
theorem labelCode_injective : Function.Injective labelCode := by
  intro l l' h
  have hlen : Nat.log2 l = Nat.log2 l' := by
    have := congrArg List.length h
    simpa using this
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i ≤ Nat.log2 l
  · have h1 := labelCode_getElem? l (Nat.log2 l - i) (by omega)
    have h2 := labelCode_getElem? l' (Nat.log2 l' - i) (by omega)
    rw [show Nat.log2 l - (Nat.log2 l - i) = i by omega] at h1
    rw [show Nat.log2 l' - (Nat.log2 l' - i) = i by omega, ← hlen, ← h, h1] at h2
    exact Option.some.inj h2
  · have big : ∀ m : ℕ, Nat.log2 m < i → m.testBit i = false := fun m hm =>
      Nat.testBit_lt_two_pow
        (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by omega) hm))
    rw [big l (by omega), big l' (by omega)]

/-! ## The transformed label -/

/-- Every bit written twice: `b₁b₁ … b_cb_c`. -/
def doubleBits : List Bool → List Bool
  | [] => []
  | b :: bs => b :: b :: doubleBits bs

/-- One half of the transformed label: `10 b₁b₁ … b_cb_c 01`. -/
def halfCode (bs : List Bool) : List Bool :=
  true :: false :: (doubleBits bs ++ [false, true])

/-- The transformed label `10 b₁b₁ … b_cb_c 01 10 b₁b₁ … b_cb_c 01` of [Bouchard2022Polynomial], p. 7. -/
def transformedLabel (l : ℕ) : List Bool :=
  halfCode (labelCode l) ++ halfCode (labelCode l)

@[simp] theorem length_doubleBits (bs : List Bool) : (doubleBits bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [doubleBits, List.length_cons, ih]; omega

@[simp] theorem length_halfCode (bs : List Bool) : (halfCode bs).length = 2 * bs.length + 4 := by
  simp [halfCode]

/-- The transformed label of a label with `c` bits has length `4c + 8`. -/
theorem length_transformedLabel (l : ℕ) :
    (transformedLabel l).length = 4 * (labelCode l).length + 8 := by
  simp only [transformedLabel, List.length_append, length_halfCode]; omega

/-- The transformed label of label `0`. -/
theorem transformedLabel_zero : transformedLabel 0 =
    [true, false, false, false, false, true, true, false, false, false, false, true] := by
  decide

/-- Both copies of a bit in the doubled list. -/
theorem doubleBits_getElem? (bs : List Bool) (k : ℕ) :
    (doubleBits bs)[2 * k]? = bs[k]? ∧ (doubleBits bs)[2 * k + 1]? = bs[k]? := by
  induction bs generalizing k with
  | nil => simp [doubleBits]
  | cons b bs ih =>
    cases k with
    | zero => simp [doubleBits]
    | succ k => simpa [doubleBits, Nat.mul_succ] using ih k

/-- Both copies of bit `k + 1` in one half of the transformed label. -/
theorem halfCode_bit (bs : List Bool) (k : ℕ) (hk : k < bs.length) :
    (halfCode bs)[2 * k + 2]? = bs[k]? ∧ (halfCode bs)[2 * k + 3]? = bs[k]? := by
  have h := doubleBits_getElem? bs k
  constructor
  · simp only [halfCode, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [length_doubleBits]; omega), h.1]
  · simp only [halfCode, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [length_doubleBits]; omega), h.2]

/-- The two last bits `01` of one half of the transformed label. -/
theorem halfCode_end (bs : List Bool) :
    (halfCode bs)[2 * bs.length + 2]? = some false ∧
      (halfCode bs)[2 * bs.length + 3]? = some true := by
  constructor
  · simp only [halfCode, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [length_doubleBits])]
    simp
  · simp only [halfCode, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [length_doubleBits]; omega)]
    simp

/-- The first half of two equal halves. -/
theorem twice_left (h : List Bool) (i : ℕ) (hi : i < h.length) : (h ++ h)[i]? = h[i]? :=
  List.getElem?_append_left hi

/-- The second half of two equal halves. -/
theorem twice_right (h : List Bool) (i : ℕ) : (h ++ h)[h.length + i]? = h[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Position `i`, counted from `1`, exists in both lists and holds different bits there. -/
def DifferAt (s t : List Bool) (i : ℕ) : Prop :=
  1 ≤ i ∧ ∃ a b, s[i - 1]? = some a ∧ t[i - 1]? = some b ∧ a ≠ b

theorem DifferAt.symm {s t : List Bool} {i : ℕ} (h : DifferAt s t i) : DifferAt t s i := by
  obtain ⟨hi, a, b, ha, hb, hab⟩ := h
  exact ⟨hi, b, a, hb, ha, hab.symm⟩

/-- A position at which two lists differ lies within both of them. -/
theorem DifferAt.le_length {s t : List Bool} {i : ℕ} (h : DifferAt s t i) :
    i ≤ s.length ∧ i ≤ t.length := by
  obtain ⟨hi, a, b, ha, hb, -⟩ := h
  have h1 := (List.getElem?_eq_some_iff.1 ha).1
  have h2 := (List.getElem?_eq_some_iff.1 hb).1
  omega

/-- Two different bit strings of the same length differ at some index. -/
theorem exists_bit_ne {bs cs : List Bool} (hlen : bs.length = cs.length) (hne : bs ≠ cs) :
    ∃ k, k < bs.length ∧ ∃ a b, bs[k]? = some a ∧ cs[k]? = some b ∧ a ≠ b := by
  by_contra hcon
  apply hne
  apply List.ext_getElem hlen
  intro k h1 h2
  by_contra hk
  exact hcon ⟨k, h1, _, _, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, hk⟩

/-- Proposition 2.1 for bit strings: `bs` has length `c`, `cs` is another string that is not shorter. -/
theorem halfCode_twice_differ {bs cs : List Bool} (hlen : bs.length ≤ cs.length) (hne : bs ≠ cs) :
    ∃ i j, i ≤ 2 * bs.length + 4 ∧ 2 * bs.length + 4 < j ∧ j ≤ 4 * bs.length + 8 ∧
      DifferAt (halfCode bs ++ halfCode bs) (halfCode cs ++ halfCode cs) i ∧
      DifferAt (halfCode bs ++ halfCode bs) (halfCode cs ++ halfCode cs) j := by
  have hB := length_halfCode bs
  have hC := length_halfCode cs
  rcases Nat.eq_or_lt_of_le hlen with heq | hlt
  · -- equal lengths: the same differing bit in both halves
    obtain ⟨k, hk, a, b, ha, hb, hab⟩ := exists_bit_ne heq hne
    have h1 := (halfCode_bit bs k hk).1
    have h2 := (halfCode_bit cs k (heq ▸ hk)).1
    refine ⟨2 * k + 2 + 1, (2 * bs.length + 4) + (2 * k + 2) + 1, by omega, by omega, by omega,
      ⟨by omega, a, b, ?_, ?_, hab⟩, ⟨by omega, a, b, ?_, ?_, hab⟩⟩
    · rw [Nat.add_sub_cancel, twice_left _ _ (by omega), h1, ha]
    · rw [Nat.add_sub_cancel, twice_left _ _ (by omega), h2, hb]
    · rw [Nat.add_sub_cancel, ← hB, twice_right, h1, ha]
    · rw [Nat.add_sub_cancel, heq, ← hC, twice_right, h2, hb]
  · -- `cs` is longer: `01` against a doubled bit, then `10` against a doubled bit or `01`
    obtain ⟨e1, e2⟩ := halfCode_end bs
    obtain ⟨d1, d2⟩ := halfCode_bit cs bs.length hlt
    rw [List.getElem?_eq_getElem hlt] at d1 d2
    have first : ∃ i, i ≤ 2 * bs.length + 4 ∧
        DifferAt (halfCode bs ++ halfCode bs) (halfCode cs ++ halfCode cs) i := by
      cases hv : cs[bs.length] with
      | true =>
        refine ⟨2 * bs.length + 2 + 1, by omega, by omega, false, true, ?_, ?_, by decide⟩
        · rw [Nat.add_sub_cancel, twice_left _ _ (by omega), e1]
        · rw [Nat.add_sub_cancel, twice_left _ _ (by omega), d1, hv]
      | false =>
        refine ⟨2 * bs.length + 3 + 1, by omega, by omega, true, false, ?_, ?_, by decide⟩
        · rw [Nat.add_sub_cancel, twice_left _ _ (by omega), e2]
        · rw [Nat.add_sub_cancel, twice_left _ _ (by omega), d2, hv]
    have s1 : (halfCode bs ++ halfCode bs)[2 * bs.length + 4]? = some true := by
      have := twice_right (halfCode bs) 0
      rw [hB, Nat.add_zero] at this
      rw [this]; rfl
    have s2 : (halfCode bs ++ halfCode bs)[2 * bs.length + 5]? = some false := by
      have := twice_right (halfCode bs) 1
      rw [hB] at this
      rw [show 2 * bs.length + 5 = 2 * bs.length + 4 + 1 by omega, this]; rfl
    -- the longer label never has `10` at these two positions
    have hx : (halfCode cs)[2 * bs.length + 4]? = some false ∨
        (halfCode cs)[2 * bs.length + 5]? = some true := by
      by_cases hy : bs.length + 1 < cs.length
      · obtain ⟨q1, q2⟩ := halfCode_bit cs (bs.length + 1) hy
        rw [List.getElem?_eq_getElem hy] at q1 q2
        cases hv : cs[bs.length + 1] with
        | true => right; rw [hv] at q2; exact q2
        | false => left; rw [hv] at q1; exact q1
      · left
        have q := (halfCode_end cs).1
        rwa [show 2 * cs.length + 2 = 2 * bs.length + 4 by omega] at q
    obtain ⟨i, hi, hdi⟩ := first
    rcases hx with hx | hx
    · refine ⟨i, 2 * bs.length + 4 + 1, hi, by omega, by omega, hdi,
        by omega, true, false, ?_, ?_, by decide⟩
      · rw [Nat.add_sub_cancel, s1]
      · rw [Nat.add_sub_cancel, twice_left _ _ (by omega), hx]
    · refine ⟨i, 2 * bs.length + 5 + 1, hi, by omega, by omega, hdi,
        by omega, false, true, ?_, ?_, by decide⟩
      · rw [Nat.add_sub_cancel, s2]
      · rw [Nat.add_sub_cancel, twice_left _ _ (by omega), hx]

/-- **[Bouchard2022Polynomial], Proposition 2.1 (p. 7).** Let `l < l'` and let `c` be the number of bits of
`l`. The two transformed labels differ at a position `i ≤ 2c + 4` and at a position `j` with
`2c + 4 < j ≤ 4c + 8`; both positions exist in both transformed labels. Label `0` is included. -/
theorem transformedLabel_differ {l l' : ℕ} (h : l < l') :
    ∃ i j, i ≤ 2 * (labelCode l).length + 4 ∧
      2 * (labelCode l).length + 4 < j ∧ j ≤ 4 * (labelCode l).length + 8 ∧
      DifferAt (transformedLabel l) (transformedLabel l') i ∧
      DifferAt (transformedLabel l) (transformedLabel l') j := by
  refine halfCode_twice_differ ?_ (fun he => h.ne (labelCode_injective he))
  have := log2_mono h.le
  simpa using this

/-- Proposition 2.1 for two distinct labels in any order; `c` is the number of bits of the smaller one. -/
theorem transformedLabel_differ_of_ne {l l' : ℕ} (h : l ≠ l') :
    ∃ i j, i ≤ 2 * (labelCode (min l l')).length + 4 ∧
      2 * (labelCode (min l l')).length + 4 < j ∧ j ≤ 4 * (labelCode (min l l')).length + 8 ∧
      DifferAt (transformedLabel l) (transformedLabel l') i ∧
      DifferAt (transformedLabel l) (transformedLabel l') j := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · rw [Nat.min_eq_left h.le]
    exact transformedLabel_differ h
  · rw [Nat.min_eq_right h.le]
    obtain ⟨i, j, hi, hj, hj', di, dj⟩ := transformedLabel_differ h
    exact ⟨i, j, hi, hj, hj', di.symm, dj.symm⟩

/-! ## The guess of the number of Byzantine agents -/

/-- `max {y | (5y + 1)(y + 1) + 1 ≤ p}`, the number of Byzantine agents that an agent assumes when it
counts `p` agents ([Bouchard2022Polynomial], p. 28). It is `0` when no `y` fits, that is for `p ≤ 1`. -/
def guessFaults (p : ℕ) : ℕ :=
  Nat.findGreatest (fun y => (5 * y + 1) * (y + 1) + 1 ≤ p) p

/-- Some `y` fits exactly when `p ≥ 2`. -/
theorem exists_fits_iff (p : ℕ) : (∃ y, (5 * y + 1) * (y + 1) + 1 ≤ p) ↔ 2 ≤ p := by
  constructor
  · rintro ⟨y, hy⟩
    nlinarith [Nat.zero_le (y * y)]
  · intro h
    exact ⟨0, by simpa using h⟩

/-- What the function returns when no `y` fits. -/
theorem guessFaults_of_le_one {p : ℕ} (hp : p ≤ 1) : guessFaults p = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hp with rfl | rfl <;> decide

/-- Every `y` that fits is at most the guess. -/
theorem le_guessFaults {p y : ℕ} (h : (5 * y + 1) * (y + 1) + 1 ≤ p) : y ≤ guessFaults p :=
  Nat.le_findGreatest (by nlinarith [Nat.zero_le (y * y)]) h

/-- For `p ≥ 2` the guess itself fits. -/
theorem guessFaults_fits {p : ℕ} (hp : 2 ≤ p) :
    (5 * guessFaults p + 1) * (guessFaults p + 1) + 1 ≤ p :=
  Nat.findGreatest_spec (P := fun y => (5 * y + 1) * (y + 1) + 1 ≤ p) (Nat.zero_le p)
    (by simpa using hp)

/-- For `p ≥ 2` the guess is the maximum of the paper. -/
theorem isGreatest_guessFaults {p : ℕ} (hp : 2 ≤ p) :
    IsGreatest {y | (5 * y + 1) * (y + 1) + 1 ≤ p} (guessFaults p) :=
  ⟨guessFaults_fits hp, fun _ hy => le_guessFaults hy⟩

/-- An agent that counts more agents does not guess less. -/
theorem guessFaults_mono : Monotone guessFaults := by
  intro p q h
  by_cases hp : 2 ≤ p
  · exact le_guessFaults ((guessFaults_fits hp).trans h)
  · rw [guessFaults_of_le_one (by omega)]; exact Nat.zero_le _

/-- **[Bouchard2022Polynomial], Proposition 4.1 (p. 28).** A team of `p` agents has
`g ≥ (5f + 1)(f + 1) + 1` good agents and `b ≤ f` Byzantine agents. Then
`f ≤ max {y | (5y + 1)(y + 1) + 1 ≤ p} < g`. -/
theorem guessFaults_bounds {p g b f : ℕ} (hg : (5 * f + 1) * (f + 1) + 1 ≤ g) (hb : b ≤ f)
    (hp : p = g + b) : f ≤ guessFaults p ∧ guessFaults p < g := by
  have hf : 5 * f + 2 ≤ g := by nlinarith [Nat.zero_le (f * f)]
  refine ⟨le_guessFaults (by omega), ?_⟩
  have h := guessFaults_fits (p := p) (by omega)
  have : 5 * guessFaults p + 2 ≤ p := by
    nlinarith [Nat.zero_le (guessFaults p * guessFaults p)]
  omega

/-- The bound on the good agents of a strong team, written as in `StrongTeamRows.strongSize`. -/
theorem strong_bound_eq (f : ℕ) : (5 * f + 1) * (f + 1) + 1 = 5 * f ^ 2 + 6 * f + 2 := by ring

end MobilityMatters.Survey.GatheringGraphs.StrongTeam.Labels
