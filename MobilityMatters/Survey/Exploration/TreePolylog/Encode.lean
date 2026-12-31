module

public import MobilityMatters.Survey.Exploration.TreePolylog.Machine
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# The register: an injective packing of the state, and its size

The state of the machine is flattened to a list of numbers (`stCode`, injective), and the list
is packed into one number (`pack`, injective): the width `W` of a digit (one more than the bit
length of the sum of the list), the length `m`, and the list as the digits of a number in base
`2^W`.  Its size is `O(W·m)` (`size_pack_le`).  The register of the program is
`pack (stCode s)`; it is at least the level `k` of the outer frame (`k_le_pack`).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

/-! ## Flattening -/

/-- The Boolean b as a natural number: 1 when b is true and 0 when it is false. -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- The encoding b2n is injective: if b2n b = b2n b', then the Booleans b and b' are equal. -/
theorem b2n_inj {b b' : Bool} (h : b2n b = b2n b') : b = b' := by
  cases b <;> cases b' <;> simp_all [b2n]

/-- The control point, as three numbers. -/
def ctlT : Ctl → ℕ × ℕ × ℕ
  | .start p => (0, 0, p)
  | .arrive => (1, 0, 0)
  | .scan b i => (2, b2n b, i)
  | .wait b i => (3, b2n b, i)
  | .decide => (4, 0, 0)
  | .vawait => (5, 0, 0)
  | .descend => (6, 0, 0)
  | .retMove => (7, 0, 0)
  | .recDecide => (8, 0, 0)
  | .fin => (9, 0, 0)

/-- The encoding ctlT is injective: if ctlT c = ctlT c' as triples of natural numbers, then the control points c and c' are equal. The proof uses b2n_inj for the Boolean components of the scan and wait cases. -/
theorem ctlT_inj {c c' : Ctl} (h : ctlT c = ctlT c') : c = c' := by
  cases c <;> cases c' <;> simp_all [ctlT] <;> exact b2n_inj h.1

/-- The result, as two numbers. -/
def resT : Option ℕ → ℕ × ℕ
  | none => (0, 0)
  | some v => (1, v)

/-- The encoding resT is injective: if resT r = resT r' as pairs of natural numbers, then the results r and r' are equal. -/
theorem resT_inj {r r' : Option ℕ} (h : resT r = resT r') : r = r' := by
  cases r <;> cases r' <;> simp_all [resT]

/-- The header of a frame: sixteen numbers. -/
def frameHdr (g : Frame) : List ℕ :=
  [g.lvl, (ctlT g.ctl).1, (ctlT g.ctl).2.1, (ctlT g.ctl).2.2, g.d, g.N, g.a, g.h, g.S, g.F, g.fp,
    g.mx, g.mp, (resT g.res).1, (resT g.res).2, g.ent.length]

/-- The entries E flattened to a list of natural numbers: each pair (e.1, e.2) contributes its two components, in order, so entCode is E read as a single list of numbers. -/
def entCode (E : List (ℕ × ℕ)) : List ℕ := E.flatMap (fun e => [e.1, e.2])

/-- The frame g flattened to a list of natural numbers: its header frameHdr g followed by the encoding entCode g.ent of its entries. -/
def frameCode (g : Frame) : List ℕ := frameHdr g ++ entCode g.ent

/-- **The flattened state.** -/
def stCode (s : St) : List ℕ :=
  [s.1.k, s.1.i, b2n s.1.ok, b2n s.1.halted, s.2.length] ++ s.2.flatMap frameCode

/-- The encoding entCode E has twice as many numbers as E has entries, since each pair in E contributes exactly two components. -/
theorem entCode_length (E : List (ℕ × ℕ)) : (entCode E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [entCode] at ih ⊢; omega

/-- If two entry lists E and E' have the same length and their encodings followed by tails r and r' are equal as lists, then E = E' and r = r'. The equal-length hypothesis is needed because entCode does not record a boundary between its entries and a following tail on its own. -/
theorem entCode_append_inj : ∀ (E E' : List (ℕ × ℕ)) (r r' : List ℕ), E.length = E'.length →
    entCode E ++ r = entCode E' ++ r' → E = E' ∧ r = r' := by
  intro E
  induction E with
  | nil =>
    intro E' r r' hl h
    cases E' with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => simp at hl
  | cons e E ih =>
    intro E' r r' hl h
    cases E' with
    | nil => simp at hl
    | cons e' E' =>
      simp only [entCode, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨h4, h5⟩ := ih E' r r' (by simpa using hl) h3
      exact ⟨by rw [Prod.ext h1 h2, h4], h5⟩

/-- If frameCode g ++ r = frameCode g' ++ r', then the frames g and g' are equal and the tails r and r' are equal. The sixteen components of the header, decoded with ctlT_inj and resT_inj, determine g, and the equal entry count recorded in the header lets entCode_append_inj determine the entries and the tail. -/
theorem frameCode_append_inj (g g' : Frame) (r r' : List ℕ)
    (h : frameCode g ++ r = frameCode g' ++ r') : g = g' ∧ r = r' := by
  unfold frameCode at h
  rw [List.append_assoc, List.append_assoc] at h
  have hl : (frameHdr g).length = (frameHdr g').length := by simp [frameHdr]
  obtain ⟨hh, ht⟩ := List.append_inj h hl
  simp only [frameHdr, List.cons.injEq] at hh
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩ := hh
  obtain ⟨he, hr⟩ := entCode_append_inj _ _ _ _ h16 ht
  have hc : g.ctl = g'.ctl := ctlT_inj (Prod.ext h2 (Prod.ext h3 h4))
  have hres : g.res = g'.res := resT_inj (Prod.ext h14 h15)
  refine ⟨?_, hr⟩
  cases g; cases g'
  simp only at h1 h5 h6 h7 h8 h9 h10 h11 h12 h13 hc hres he
  subst h1 h5 h6 h7 h8 h9 h10 h11 h12 h13 hc hres he
  rfl

/-- If two frame lists L and L' have the same length and flattening each frame with frameCode gives the same list of numbers, then L = L'. The equal-length hypothesis is needed to align the first frames, after which frameCode_append_inj and induction on the tails do the rest. -/
theorem frames_inj : ∀ (L L' : List Frame), L.length = L'.length →
    L.flatMap frameCode = L'.flatMap frameCode → L = L' := by
  intro L
  induction L with
  | nil => intro L' hl _; cases L' with | nil => rfl | cons _ _ => simp at hl
  | cons g L ih =>
    intro L' hl h
    cases L' with
    | nil => simp at hl
    | cons g' L' =>
      simp only [List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := frameCode_append_inj g g' _ _ h
      rw [h1, ih L' (by simpa using hl) h2]

/-- stCode is injective: distinct states s and s' flatten to distinct lists of natural numbers. The outer frame is recovered from its five leading numbers, using b2n_inj for its two Booleans, and the frame stack from frames_inj. -/
theorem stCode_inj : Function.Injective stCode := by
  rintro ⟨o, L⟩ ⟨o', L'⟩ h
  simp only [stCode, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have ho : o = o' := by
    cases o; cases o'
    simp only at h1 h2 h3 h4
    rw [h1, h2, b2n_inj h3, b2n_inj h4]
  rw [ho, frames_inj L L' h5 h6]

/-! ## Packing -/

/-- The width of a digit. -/
def wd (l : List ℕ) : ℕ := Nat.size l.sum + 1

/-- **The packing of a list of numbers into one number.** -/
def pack (l : List ℕ) : ℕ := Nat.pair (Nat.pair (wd l) l.length) (Nat.ofDigits (2 ^ wd l) l)

/-- An element x of a list l of natural numbers is at most the sum l.sum of the whole list. -/
theorem le_sum_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum :=
  List.le_sum_of_mem hx

theorem digit_lt (l : List ℕ) : ∀ x ∈ l, x < 2 ^ wd l := by
  intro x hx
  have h1 := le_sum_of_mem hx
  have h2 := Nat.lt_size_self l.sum
  have h3 : 2 ^ Nat.size l.sum ≤ 2 ^ wd l := Nat.pow_le_pow_right (by norm_num) (by unfold wd; omega)
  omega

theorem ofDigits_inj (b : ℕ) (hb : 0 < b) : ∀ (l l' : List ℕ), l.length = l'.length →
    (∀ x ∈ l, x < b) → (∀ x ∈ l', x < b) → Nat.ofDigits b l = Nat.ofDigits b l' → l = l' := by
  intro l
  induction l with
  | nil => intro l' hl _ _ _; cases l' with | nil => rfl | cons _ _ => simp at hl
  | cons d l ih =>
    intro l' hl h1 h2 h
    cases l' with
    | nil => simp at hl
    | cons d' l' =>
      rw [Nat.ofDigits_cons, Nat.ofDigits_cons] at h
      have hd := h1 d List.mem_cons_self
      have hd' := h2 d' List.mem_cons_self
      have e1 : d = d' := by
        have := congrArg (· % b) h
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at this
        exact this
      have e2 : Nat.ofDigits b l = Nat.ofDigits b l' := by
        have := congrArg (· / b) h
        simp only [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt hd',
          zero_add] at this
        exact this
      rw [e1, ih l' (by simpa using hl) (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) e2]

theorem pack_inj : Function.Injective pack := by
  intro l l' h
  unfold pack at h
  rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at h
  obtain ⟨⟨hw, hl⟩, hd⟩ := h
  rw [← hw] at hd
  exact ofDigits_inj _ (by positivity) l l' hl (digit_lt l) (by rw [hw]; exact digit_lt l') hd

/-- The code of the state, as one number. -/
def regOf (s : St) : ℕ := pack (stCode s)

theorem regOf_inj : Function.Injective regOf := pack_inj.comp stCode_inj

/-- The register is at least the outer level. -/
theorem k_le_regOf (s : St) : s.1.k ≤ regOf s := by
  unfold regOf pack stCode
  refine le_trans ?_ (Nat.right_le_pair _ _)
  simp only [List.cons_append, Nat.ofDigits_cons]
  exact Nat.le_add_right _ _

theorem size_pair_le (a b : ℕ) : Nat.size (Nat.pair a b) ≤ 2 * Nat.size (a + b) + 2 := by
  rw [Nat.size_le]
  have h1 := Nat.pair_lt_max_add_one_sq a b
  have h2 : max a b + 1 ≤ 2 ^ (Nat.size (a + b) + 1) := by
    have := Nat.lt_size_self (a + b)
    have : max a b ≤ a + b := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    rw [pow_succ]; omega
  calc Nat.pair a b < (max a b + 1) ^ 2 := h1
    _ ≤ (2 ^ (Nat.size (a + b) + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 2 ^ (2 * Nat.size (a + b) + 2) := by rw [← pow_mul]; ring_nf

theorem size_add_le (a b : ℕ) : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ max (Nat.size a) (Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ max (Nat.size a) (Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ]; omega

theorem size_le_self (n : ℕ) : Nat.size n ≤ n := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

/-- **The size of the packing.** -/
theorem size_pack_le (l : List ℕ) :
    Nat.size (pack l) ≤ 2 * (wd l * l.length) + 4 * (wd l + l.length) + 8 := by
  unfold pack
  set W := wd l
  set m := l.length
  have hX : Nat.ofDigits (2 ^ W) l < 2 ^ (W * m) := by
    rw [pow_mul]
    exact Nat.ofDigits_lt_base_pow_length (Nat.one_lt_two_pow (by unfold W wd; omega)) (digit_lt l)
  have hXs : Nat.size (Nat.ofDigits (2 ^ W) l) ≤ W * m := Nat.size_le.2 hX
  have hP := size_pair_le W m
  have hPs : Nat.size (W + m) ≤ W + m := size_le_self _
  have h1 := size_pair_le (Nat.pair W m) (Nat.ofDigits (2 ^ W) l)
  have h2 := size_add_le (Nat.pair W m) (Nat.ofDigits (2 ^ W) l)
  have h3 : max (Nat.size (Nat.pair W m)) (Nat.size (Nat.ofDigits (2 ^ W) l)) ≤
      2 * (W + m) + 2 + W * m := by
    apply max_le <;> omega
  omega

/-- The width is small when the numbers are. -/
theorem wd_le (l : List ℕ) (M : ℕ) (hM : ∀ x ∈ l, x ≤ M) :
    wd l ≤ Nat.size l.length + Nat.size M + 1 := by
  unfold wd
  have hs : l.sum ≤ l.length * M := by
    have := List.sum_le_card_nsmul l M hM
    simpa using this
  have h1 : Nat.size l.sum ≤ Nat.size (l.length * M) := Nat.size_le_size hs
  have h2 : Nat.size (l.length * M) ≤ Nat.size l.length + Nat.size M := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
  omega

end MobilityMatters.Survey.Exploration.TreePolylog
