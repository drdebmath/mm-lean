module

public import MobilityMatters.Survey.Exploration.TreeLog.Run
public import MobilityMatters.Survey.Exploration.TreePolylog.Encode

@[expose] public section

/-!
# The register and its size

The state is flattened to `44` numbers (`lcode`, injective) and packed (`regL`).  Every state of
every run keeps its numbers below `capq q + N + Lc + 3`, `N` a bound of the degrees
(`bnd_step`); the level `q` never decreases (`q_mono`).  Hence the register has
`O(log q + log N)` bits (`size_regL_le`).
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.TreePolylog
open Function

attribute [local irreducible] vcode Lc

/-! ## The register -/

/-- The flattened state. -/
def lcode (S : LSt) : List ℕ :=
  [S.q, S.mode, S.pc, S.f.ph, S.f.c, S.f.r, S.f.k, S.f.b, S.f.m, S.f.ad, S.f.ap, S.f.sw] ++
    List.ofFn S.st

/-- The flattening `lcode` is injective: two states `S` and `S'` with `lcode S = lcode S'` are equal. The first twelve entries recover `S.q`, `S.mode`, `S.pc` and the fields `ph`, `c`, `r`, `k`, `b`, `m`, `ad`, `ap`, `sw` of `S.f`, and `List.ofFn` is injective on `S.st`. -/
theorem lcode_inj : Injective lcode := by
  rintro ⟨mo, q, pc, st, ⟨ph, c, r, k, b, m, ad, ap, sw⟩⟩
    ⟨mo', q', pc', st', ⟨ph', c', r', k', b', m', ad', ap', sw'⟩⟩ h
  have h2 : List.ofFn st = List.ofFn st' := by
    have := congrArg (List.drop 12) h
    simpa [lcode] using this
  have h1 := congrArg (List.take 12) h
  simp only [lcode, List.cons_append, List.take_succ_cons, List.take_zero, List.cons.injEq] at h1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, -⟩ := h1
  have hst : st = st' := List.ofFn_injective h2
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 hst
  rfl

/-- **The register.** -/
def regL (S : LSt) : ℕ := pack (lcode S)

/-- The register `regL` is injective: two states `S` and `S'` with `regL S = regL S'` are equal. This follows from `pack_inj` for `pack` and `lcode_inj` for `lcode`, since `regL S = pack (lcode S)`. -/
theorem regL_inj : Injective regL := fun _ _ h => lcode_inj (pack_inj h)

/-- For every state `S`, its level `S.q` is at most its register value `regL S`. Here `S.q` is the first entry of `lcode S`, and `pack` encodes the list `lcode S` as the second (right) argument of `Nat.pair`, with `S.q` as the lowest digit of the `Nat.ofDigits` encoding of that list, so `S.q` is bounded by the paired value. -/
theorem q_le_regL (S : LSt) : S.q ≤ regL S := by
  have hl : lcode S = S.q :: ([S.mode, S.pc, S.f.ph, S.f.c, S.f.r, S.f.k, S.f.b, S.f.m, S.f.ad, S.f.ap,
      S.f.sw] ++ List.ofFn S.st) := rfl
  generalize ([S.mode, S.pc, S.f.ph, S.f.c, S.f.r, S.f.k, S.f.b, S.f.m, S.f.ad, S.f.ap,
      S.f.sw] ++ List.ofFn S.st) = rest at hl
  unfold regL pack
  rw [hl]
  refine le_trans ?_ (Nat.right_le_pair _ _)
  rw [Nat.ofDigits_cons]
  exact Nat.le_add_right _ _

/-- For every state `S`, the flattened code `lcode S` has length `44`: the twelve header entries (`S.q`, `S.mode`, `S.pc` and the nine fields of `S.f`) followed by `List.ofFn S.st`, which has one entry for each of the `32` store positions. -/
theorem lcode_length (S : LSt) : (lcode S).length = 44 := by simp [lcode]

/-! ## The bounds of a state -/

/-- The bounds of a state (`N` bounds the degrees). -/
def Bnd (N : ℕ) (S : LSt) : Prop :=
  S.mode ≤ 3 ∧ S.pc ≤ Lc ∧ (∀ y, S.st y ≤ capq S.q + N) ∧ S.f.ph ≤ 3 ∧ S.f.c ≤ capq S.q ∧
    S.f.r ≤ N ∧ S.f.k ≤ capq S.q ∧ S.f.b ≤ 1 ∧ S.f.m ≤ capq S.q ∧ S.f.ad ≤ N ∧ S.f.ap ≤ N ∧
    S.f.sw ≤ 1

/-- If `h : Bnd N S`, then every entry `x` of `lcode S` satisfies `x ≤ capq S.q + N + Lc + 3`. The hypothesis `Bnd N S` bounds `S.mode` by `3`, `S.pc` by `Lc`, each `S.st y` by `capq S.q + N`, and the frame fields of `S.f` by `3`, `1`, `capq S.q` or `N` as in the definition of `Bnd`. -/
theorem lcode_le (N : ℕ) (S : LSt) (h : Bnd N S) : ∀ x ∈ lcode S, x ≤ capq S.q + N + Lc + 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  intro x hx
  simp only [lcode, List.cons_append, List.nil_append, List.mem_cons, List.mem_ofFn] at hx
  have hq : S.q ≤ capq S.q := by unfold capq; omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨y, rfl⟩
  all_goals first | omega | (have := h3 y; omega)

/-- The clamp is monotone: if `q ≤ q'`, then `capq q ≤ capq q'`. This is immediate from `capq q = 4 * q + 4`. -/
theorem capq_mono {q q' : ℕ} (h : q ≤ q') : capq q ≤ capq q' := by unfold capq; omega

/-- One step of `fstep` on `vcode` with answer `noAns` preserves a store bound `B`: if `capq q ≤ B` and `hst : ∀ y, st y ≤ B`, then for every `y`, the second component of `fstep vcode noAns q (pc, st)` at `y` is at most `B`. An `asgn` writes a value clamped by `capq q`, a `qry` writes `0`s under `noAns`, and the other instructions leave the store unchanged or unexecuted. -/
theorem fstep_st_le (q pc : ℕ) (st : Store) (B : ℕ) (hB : capq q ≤ B) (hst : ∀ y, st y ≤ B) :
    ∀ y, (fstep vcode noAns q (pc, st)).2 y ≤ B := by
  intro y
  unfold fstep
  cases h : vcode[pc]? with
  | none => exact hst y
  | some ins =>
    cases ins with
    | asgn x e =>
      simp only
      rw [update_apply]; split_ifs
      · exact (min_le_right _ _).trans hB
      · exact hst y
    | qry xd xp k b m =>
      simp only
      rw [update_apply, update_apply]; split_ifs
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact hst y
    | jz cd t => simp only; split_ifs <;> exact hst y
    | jmp t => exact hst y

/-- If `vcode[pc]? = some ins` for some instruction `ins`, then `pc < Lc`. Such a lookup succeeds only inside `vcode`, whose length is `Lc` by `vcode_length`. -/
theorem getElem?_lt {pc : ℕ} {ins : Ins} (h : vcode[pc]? = some ins) : pc < Lc := by
  rw [← vcode_length]
  by_contra hc
  rw [List.getElem?_eq_none_iff.2 (by omega)] at h
  exact absurd h (by simp)

/-- If `hpc : pc ≤ Lc`, then one step of `fstep` on `vcode` with answer `noAns` does not move the program counter past `Lc`: the first component of `fstep vcode noAns q (pc, st)` is at most `Lc`. For `pc < Lc` this is `fstep_pc_le`; for `pc = Lc` the lookup `vcode[pc]?` is `none`, so the pair `(pc, st)` is unchanged. -/
theorem fstep_pc_le' (q pc : ℕ) (st : Store) (hpc : pc ≤ Lc) :
    (fstep vcode noAns q (pc, st)).1 ≤ Lc := by
  rcases Nat.lt_or_ge pc Lc with h | h
  · exact fstep_pc_le _ _ _ _ h
  · have hn : vcode[pc]? = none := by rw [List.getElem?_eq_none_iff, vcode_length]; omega
    unfold fstep; simp only [hn]; exact hpc

/-- **Every step keeps the bounds.** -/
theorem bnd_step (N : ℕ) (hN : 1 ≤ N) (deg : ℕ) (hdeg : deg ≤ N) (rv : ℕ → ℕ)
    (hrv : ∀ p, rv p ≤ N) (S : LSt) (h : Bnd N S) : Bnd N (lstep deg rv S).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hdg : max deg 1 ≤ N := max_le hdeg hN
  have hdgp : 0 < max deg 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have m1 : (S.f.r + 1) % max deg 1 ≤ N := le_trans (Nat.mod_lt _ hdgp).le hdg
  have m2 : (S.f.r + max deg 1 - 1) % max deg 1 ≤ N := le_trans (Nat.mod_lt _ hdgp).le hdg
  have r1 := hrv ((S.f.r + 1) % max deg 1)
  have r2 := hrv ((S.f.r + max deg 1 - 1) % max deg 1)
  have fp := fstep_pc_le' S.q S.pc S.st h2
  have fs := fstep_st_le S.q S.pc S.st (capq S.q + N) (by omega) h3
  have hq1 : capq S.q ≤ capq (S.q + 1) := capq_mono (Nat.le_succ _)
  unfold lstep
  by_cases hm0 : S.mode = 0
  · rw [if_pos hm0]
    split_ifs
    all_goals (unfold Bnd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;>
      first | omega | (intro y; have := h3 y; omega))
  rw [if_neg hm0]
  by_cases hm1 : S.mode = 1
  · rw [if_pos hm1]
    unfold rstep
    by_cases hpc : S.pc < Lc
    · rw [if_pos hpc]
      cases hget : vcode[S.pc]? with
      | none =>
        unfold Bnd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;>
          first | omega | (intro y; have := fs y; omega)
      | some ins =>
        cases ins
        all_goals (unfold Bnd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;>
          (try unfold capq at *) <;>
          first | omega | (intro y; have := fs y; omega) | (intro y; have := h3 y; omega))
    · rw [if_neg hpc]
      split_ifs
      all_goals (unfold Bnd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;>
        (try unfold capq at *) <;> first | omega | (intro y; have := h3 y; omega))
  rw [if_neg hm1]
  by_cases hm2 : S.mode = 2
  · rw [if_pos hm2]
    unfold qstep
    dsimp only
    split_ifs
    all_goals first
      | (cases hget : vcode[S.pc]? with
          | none =>
            unfold Bnd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [f0] <;>
              (try unfold capq at *) <;> first | omega | (intro y; have := h3 y; omega)
          | some ins =>
            have hlt := getElem?_lt hget
            cases ins
            all_goals (unfold Bnd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              dsimp only [f0] <;> (try unfold capq at *) <;>
              first | omega | (intro y; have := h3 y; omega) |
                (intro y; have := h3 y; simp only [update_apply]; split_ifs <;> omega)))
      | (unfold Bnd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [f0] <;>
          (try unfold capq at *) <;>
          first | omega | (intro y; have := h3 y; omega) | (split_ifs <;> omega))
  rw [if_neg hm2]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **The level never decreases.** -/
theorem q_step (deg : ℕ) (rv : ℕ → ℕ) (S : LSt) : S.q ≤ (lstep deg rv S).2.q := by
  unfold lstep
  split_ifs
  · exact le_rfl
  · simp
  · unfold rstep
    split_ifs
    · cases vcode[S.pc]? with
      | none => exact le_rfl
      | some ins => cases ins <;> exact le_rfl
    · exact le_rfl
    · simp
  · unfold qstep
    simp only
    split_ifs
    all_goals first | exact le_rfl | (cases vcode[S.pc]? with
      | none => exact le_rfl
      | some ins => cases ins <;> exact le_rfl)
  · exact le_rfl

end MobilityMatters.Survey.Exploration.TreeLog
