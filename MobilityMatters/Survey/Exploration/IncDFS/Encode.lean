module

public import MobilityMatters.Survey.Exploration.IncDFS.Machine
public import MobilityMatters.Survey.Exploration.TreePolylog.Encode

@[expose] public section

/-!
# The register of increasing DFS

`regD D S = pair (pair lim cur) (pair |stk| (the stack as digits in base D + 1))`: injective on
the states whose stack entries are `≤ D` (`regD_inj`), decoded by `decD`; its size is
`O(size lim + size cur + size |stk| + |stk| · size (D + 1))` (`size_regD_le`).
-/

namespace MobilityMatters.Survey.Exploration.IncDFS

open MobilityMatters.Survey.Exploration.TreePolylog

/-- The register. -/
def regD (D : ℕ) (S : DSt) : ℕ :=
  Nat.pair (Nat.pair S.lim S.cur) (Nat.pair S.stk.length (Nat.ofDigits (D + 1) S.stk))

/-- The stack entries are digits. -/
def GoodC (D : ℕ) (S : DSt) : Prop := ∀ e ∈ S.stk, e < D + 1

/-- `regD D` is injective on states whose stack entries are all `< D + 1` (`GoodC D`): equal
registers force equal `lim`, `cur`, stack length and base-`D + 1` stack digits, hence equal
states. Used to prove `decD_regD`. -/
theorem regD_inj (D : ℕ) {S S' : DSt} (h : GoodC D S) (h' : GoodC D S')
    (he : regD D S = regD D S') : S = S' := by
  obtain ⟨l, c, k⟩ := S
  obtain ⟨l', c', k'⟩ := S'
  unfold regD at he
  rw [Nat.pair_eq_pair, Nat.pair_eq_pair, Nat.pair_eq_pair] at he
  obtain ⟨⟨rfl, rfl⟩, hl, hd⟩ := he
  have := ofDigits_inj (D + 1) (by omega) k k' hl h h' hd
  subst this
  rfl

/-- The decoding. -/
noncomputable def decD (D : ℕ) (r : ℕ) : DSt := by
  classical
  exact if h : ∃ S, GoodC D S ∧ regD D S = r then Classical.choose h else ds0

/-- Decoding inverts the register: `decD D (regD D S) = S` for every `S` with `GoodC D S`. This
follows from `regD_inj`, since the chosen preimage must equal `S`. Used in `Engine.lean` to
recover the state from its register. -/
theorem decD_regD (D : ℕ) (S : DSt) (h : GoodC D S) : decD D (regD D S) = S := by
  classical
  have hex : ∃ S', GoodC D S' ∧ regD D S' = regD D S := ⟨S, h, rfl⟩
  unfold decD
  rw [dif_pos hex]
  exact regD_inj D (Classical.choose_spec hex).1 h (Classical.choose_spec hex).2

/-- The `lim` component of a state is at most its register `regD D S`, because `Nat.pair` dominates
its first argument. Used in `Upper.lean` to bound `lim` along a run by the register. -/
theorem lim_le_regD (D : ℕ) (S : DSt) : S.lim ≤ regD D S :=
  (Nat.left_le_pair _ _).trans (Nat.left_le_pair _ _)

/-- Bit size of a pairing: `Nat.size (Nat.pair a b) ≤ 2 * (Nat.size a + Nat.size b) + 4`, a sum form
of `size_pair_le` and `size_add_le`. Used in `size_regD_le` for the three nested pairs of the
register. -/
theorem size_pair_le' (a b : ℕ) : Nat.size (Nat.pair a b) ≤ 2 * (Nat.size a + Nat.size b) + 4 := by
  have h1 := size_pair_le a b
  have h2 := size_add_le a b
  have : max (Nat.size a) (Nat.size b) ≤ Nat.size a + Nat.size b := max_le (by omega) (by omega)
  omega

/-- If every entry of `l` is `< D + 1`, then `Nat.size (Nat.ofDigits (D + 1) l) ≤ l.length *
Nat.size (D + 1)`: each digit costs at most `Nat.size (D + 1)` bits. Used in `size_regD_le` for
the stack component. -/
theorem size_digits_le (D : ℕ) (l : List ℕ) (h : ∀ e ∈ l, e < D + 1) :
    Nat.size (Nat.ofDigits (D + 1) l) ≤ l.length * Nat.size (D + 1) := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    have h0 : Nat.ofDigits (0 + 1) l = 0 := by
      induction l with
      | nil => rfl
      | cons e l ih =>
        rw [Nat.ofDigits_cons, ih (fun e he => h e (List.mem_cons_of_mem _ he))]
        have := h e (List.mem_cons_self ..); omega
    rw [h0]; simp
  · rw [Nat.size_le]
    calc Nat.ofDigits (D + 1) l < (D + 1) ^ l.length :=
          Nat.ofDigits_lt_base_pow_length (by omega) h
      _ ≤ (2 ^ Nat.size (D + 1)) ^ l.length :=
          Nat.pow_le_pow_left (Nat.lt_size_self _).le _
      _ = 2 ^ (l.length * Nat.size (D + 1)) := by rw [← pow_mul, mul_comm]

/-- **The size of the register.** -/
theorem size_regD_le (D : ℕ) (S : DSt) (h : GoodC D S) :
    Nat.size (regD D S) ≤ 8 * (Nat.size S.lim + Nat.size S.cur + Nat.size S.stk.length +
      S.stk.length * Nat.size (D + 1)) + 30 := by
  unfold regD
  have h1 := size_pair_le' (Nat.pair S.lim S.cur) (Nat.pair S.stk.length (Nat.ofDigits (D + 1) S.stk))
  have h2 := size_pair_le' S.lim S.cur
  have h3 := size_pair_le' S.stk.length (Nat.ofDigits (D + 1) S.stk)
  have h4 := size_digits_le D S.stk h
  omega

end MobilityMatters.Survey.Exploration.IncDFS
