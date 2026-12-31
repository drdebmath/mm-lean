module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# The abstract Retrace walk on a DFS tree is short (hub task 3615 split)

Labels `ℓ ∈ S` with a visit order `τ` and the records `par` (parent label `+ 1`, `0` at a root),
`pAt` (the port of the parent's node leading to `ℓ`), `last` (port `+ 1` of the latest child, `0`
if none) and `sib` (port `+ 1` at the parent of the previous sibling, `0` if none) form a
`RW.DfsTree`. `RW.Next` is one decision of `decideRet` (Alg. 6) on these records, on states
`(owner label, mode, carry)`: with `want := if mode = 1 then last else carry`, a move down to the
child at port `want - 1` (mode `1`) or, when `want = 0` and there is a parent, a move up to the
parent (mode `2`, carry `sib`). From the label of largest visit order the walk visits every child
list in decreasing visit order, entering each label at most once and leaving it upward at most once,
so it has at most `2 |S|` moves.

| source | Lean name | status |
|---|---|---|
| (definition) DFS tree records in visit order; one Retrace decision | `RW.DfsTree`, `RW.Next` | DEFINED |
| [Pattanayak2025OptimalAsync] Alg. 6 `Retrace`, Thm 2 p. 19 (hub task 3673) | `RW.walk_le` | PROVED |

Proof (task 3673). With `Desc v c` the reflexive-transitive closure of "parent of", the walk enters
the subtree of `c` only by a down move into `c` and leaves it only by an up move from `c`
(`RW.anc_down`, `RW.anc_up`). After an up move from `c` there is never a down move into `c`
(strong induction on `τ c`): the walk sits at the parent `p` in mode `2` with the carry of a child
of visit order `≤ τ c`, or inside the subtree of an earlier sibling, or outside the subtree of `p`
after an up move from `p` (ruled out by the induction hypothesis for `p`). Hence down moves are
injective in their target label and up moves in their source label, and `N ≤ 2 |S|`. The proof uses
only `(s 0).1 ∈ S` and clauses 2, 3 and 7 of `RW.DfsTree`; `hmax` and `hm` are not needed.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

/-- **DFS tree records in visit order** on the labels `S`. -/
def RW.DfsTree (S : Finset ℕ) (τ par pAt last sib : ℕ → ℕ) : Prop :=
  Set.InjOn τ S ∧
  (∀ ℓ ∈ S, 0 < par ℓ → par ℓ - 1 ∈ S ∧ τ (par ℓ - 1) < τ ℓ) ∧
  (∀ a ∈ S, ∀ b ∈ S, par a = par b → 0 < par a → pAt a = pAt b → a = b) ∧
  (∀ ℓ ∈ S, last ℓ = 0 → ∀ c ∈ S, par c ≠ ℓ + 1) ∧
  (∀ ℓ ∈ S, 0 < last ℓ → ∃ c ∈ S, par c = ℓ + 1 ∧ pAt c = last ℓ - 1 ∧
    ∀ c' ∈ S, par c' = ℓ + 1 → τ c' ≤ τ c) ∧
  (∀ ℓ ∈ S, 0 < par ℓ → sib ℓ = 0 → ∀ c ∈ S, par c = par ℓ → τ ℓ ≤ τ c) ∧
  (∀ ℓ ∈ S, 0 < par ℓ → 0 < sib ℓ → ∃ c ∈ S, par c = par ℓ ∧ pAt c = sib ℓ - 1 ∧ τ c < τ ℓ ∧
    ∀ c' ∈ S, par c' = par ℓ → τ c' < τ ℓ → τ c' ≤ τ c)

/-- **One Retrace decision** (`decideRet`, kinds `4`/`5`) on states `(owner label, mode, carry)`. -/
def RW.Next (S : Finset ℕ) (par pAt last sib : ℕ → ℕ) (s s' : ℕ × ℕ × ℕ) : Prop :=
  let want := if s.2.1 = 1 then last s.1 else s.2.2
  (0 < want ∧ s'.1 ∈ S ∧ par s'.1 = s.1 + 1 ∧ pAt s'.1 = want - 1 ∧ s'.2.1 = 1) ∨
    (want = 0 ∧ 0 < par s.1 ∧ s'.1 + 1 = par s.1 ∧ s'.2.1 = 2 ∧ s'.2.2 = sib s.1)

/-- `RW.UpRel par a b`: `b` is the parent label of `a` (helper for `RW.walk_le`). -/
abbrev RW.UpRel (par : ℕ → ℕ) (a b : ℕ) : Prop := 0 < par a ∧ b = par a - 1

/-- `RW.Next` with its `let` unfolded (helper). -/
theorem RW.next_cases {S : Finset ℕ} {par pAt last sib : ℕ → ℕ} {s s' : ℕ × ℕ × ℕ}
    (h : RW.Next S par pAt last sib s s') :
    (0 < (if s.2.1 = 1 then last s.1 else s.2.2) ∧ s'.1 ∈ S ∧ par s'.1 = s.1 + 1 ∧
      pAt s'.1 = (if s.2.1 = 1 then last s.1 else s.2.2) - 1 ∧ s'.2.1 = 1) ∨
    ((if s.2.1 = 1 then last s.1 else s.2.2) = 0 ∧ 0 < par s.1 ∧ s'.1 + 1 = par s.1 ∧
      s'.2.1 = 2 ∧ s'.2.2 = sib s.1) := h

/-- Ancestors (along `par`) of a label of `S` lie in `S` and are earlier in visit order. -/
theorem RW.anc_tau {S : Finset ℕ} {τ par : ℕ → ℕ}
    (hpar : ∀ ℓ ∈ S, 0 < par ℓ → par ℓ - 1 ∈ S ∧ τ (par ℓ - 1) < τ ℓ) {v c : ℕ} (hv : v ∈ S)
    (h : Relation.ReflTransGen (RW.UpRel par) v c) : c ∈ S ∧ τ c ≤ τ v := by
  induction h with
  | refl => exact ⟨hv, le_rfl⟩
  | tail _ hbc ih =>
    obtain ⟨hp, rfl⟩ := hbc
    obtain ⟨h1, h2⟩ := hpar _ ih.1 hp
    exact ⟨h1, by omega⟩

/-- The parent of `c` is not in the subtree of `c`. -/
theorem RW.not_anc_parent {S : Finset ℕ} {τ par : ℕ → ℕ}
    (hpar : ∀ ℓ ∈ S, 0 < par ℓ → par ℓ - 1 ∈ S ∧ τ (par ℓ - 1) < τ ℓ) {c : ℕ} (hc : c ∈ S)
    (hp : 0 < par c) (h : Relation.ReflTransGen (RW.UpRel par) (par c - 1) c) : False := by
  obtain ⟨h1, h2⟩ := hpar c hc hp
  have := (RW.anc_tau hpar h1 h).2
  omega

/-- Two labels are not parents of each other. -/
theorem RW.no_two_cycle {S : Finset ℕ} {τ par : ℕ → ℕ}
    (hpar : ∀ ℓ ∈ S, 0 < par ℓ → par ℓ - 1 ∈ S ∧ τ (par ℓ - 1) < τ ℓ) {a b : ℕ} (ha : a ∈ S)
    (hb : b ∈ S) (hab : par a = b + 1) (hba : par b = a + 1) : False := by
  have h1 := (hpar a ha (by omega)).2
  have h2 := (hpar b hb (by omega)).2
  rw [show par a - 1 = b by omega] at h1
  rw [show par b - 1 = a by omega] at h2
  omega

/-- A child of a label of the subtree of `c` is in the subtree of `c`. -/
theorem RW.anc_down {par : ℕ → ℕ} {v w c : ℕ} (hw : par w = v + 1)
    (h : Relation.ReflTransGen (RW.UpRel par) v c) : Relation.ReflTransGen (RW.UpRel par) w c :=
  Relation.ReflTransGen.head (show RW.UpRel par w v from ⟨by omega, by omega⟩) h

/-- The parent of a label `≠ c` of the subtree of `c` is in the subtree of `c`. -/
theorem RW.anc_up {par : ℕ → ℕ} {v c : ℕ} (hne : v ≠ c)
    (h : Relation.ReflTransGen (RW.UpRel par) v c) :
    Relation.ReflTransGen (RW.UpRel par) (par v - 1) c := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨m, ⟨-, rfl⟩, hm⟩
  · exact absurd h hne
  · exact hm

/-- The child at port `sib c - 1` of the parent of `c` is an earlier sibling of `c`. -/
theorem RW.prev_sib_lt {S : Finset ℕ} {τ par pAt sib : ℕ → ℕ}
    (huniq : ∀ a ∈ S, ∀ b ∈ S, par a = par b → 0 < par a → pAt a = pAt b → a = b)
    (hsib : ∀ ℓ ∈ S, 0 < par ℓ → 0 < sib ℓ → ∃ c ∈ S, par c = par ℓ ∧ pAt c = sib ℓ - 1 ∧
      τ c < τ ℓ ∧ ∀ c' ∈ S, par c' = par ℓ → τ c' < τ ℓ → τ c' ≤ τ c)
    {c w : ℕ} (hc : c ∈ S) (hp : 0 < par c) (hs : 0 < sib c) (hw : w ∈ S)
    (hpw : par w = par c) (hpa : pAt w = sib c - 1) : τ w < τ c := by
  obtain ⟨d, hd, hpd, hpad, hlt, -⟩ := hsib c hc hp hs
  obtain rfl : w = d := huniq w hw d hd (by omega) (by omega) (by omega)
  exact hlt

/-- **The Retrace walk is short**: a walk of `N` decisions from the label of largest visit order,
in mode `1`, has `N ≤ 2 |S|`. -/
theorem RW.walk_le {S : Finset ℕ} {τ par pAt last sib : ℕ → ℕ}
    (hT : RW.DfsTree S τ par pAt last sib) (s : ℕ → ℕ × ℕ × ℕ) (N : ℕ) (h0 : (s 0).1 ∈ S)
    (hmax : ∀ ℓ ∈ S, τ ℓ ≤ τ (s 0).1) (hm : (s 0).2.1 = 1)
    (hstep : ∀ j < N, RW.Next S par pAt last sib (s j) (s (j + 1))) : N ≤ 2 * S.card := by
  obtain ⟨-, hpar, huniq, -, -, -, hsib⟩ := hT
  -- every state's label lies in `S`
  have hS : ∀ j ≤ N, (s j).1 ∈ S := by
    intro j hj
    induction j with
    | zero => exact h0
    | succ j ih =>
      rcases RW.next_cases (hstep j (by omega)) with ⟨-, h1, -⟩ | ⟨-, hp, hu, -⟩
      · exact h1
      · have h2 := (hpar _ (ih (by omega)) hp).1
        rwa [show par (s j).1 - 1 = (s (j + 1)).1 by omega] at h2
  have hwant : ∀ x : ℕ × ℕ × ℕ, x.2.1 = 2 →
      (if x.2.1 = 1 then last x.1 else x.2.2) = x.2.2 := by
    intro x hx
    simp [hx]
  -- leaving the subtree of `c` is an up move from `c`
  have hexit : ∀ c a b, a ≤ b → b ≤ N →
      Relation.ReflTransGen (RW.UpRel par) (s a).1 c →
      ¬ Relation.ReflTransGen (RW.UpRel par) (s b).1 c →
      ∃ k, a ≤ k ∧ k < b ∧ (s k).1 = c ∧ 0 < par c ∧ (s (k + 1)).1 + 1 = par c := by
    intro c a b hab hbN ha hb
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact absurd ha hb
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'
        exact absurd ha hb
      by_cases hin : Relation.ReflTransGen (RW.UpRel par) (s b).1 c
      · rcases RW.next_cases (hstep b (by omega)) with ⟨-, -, hd, -⟩ | ⟨-, hp, hu, -⟩
        · exact absurd (RW.anc_down hd hin) hb
        · by_cases hbc : (s b).1 = c
          · subst hbc
            exact ⟨b, by omega, by omega, rfl, hp, hu⟩
          · have h2 := RW.anc_up hbc hin
            rw [show par (s b).1 - 1 = (s (b + 1)).1 by omega] at h2
            exact absurd h2 hb
      · obtain ⟨k, h1, h2, h3⟩ := ih (by omega) (by omega) hin
        exact ⟨k, h1, by omega, h3⟩
  -- entering the subtree of `c` is a down move into `c`
  have henter : ∀ c a b, a ≤ b → b ≤ N →
      ¬ Relation.ReflTransGen (RW.UpRel par) (s a).1 c →
      Relation.ReflTransGen (RW.UpRel par) (s b).1 c →
      ∃ k, a ≤ k ∧ k < b ∧ (s (k + 1)).1 = c ∧ par c = (s k).1 + 1 := by
    intro c a b hab hbN ha hb
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact absurd hb ha
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'
        exact absurd hb ha
      by_cases hin : Relation.ReflTransGen (RW.UpRel par) (s b).1 c
      · obtain ⟨k, h1, h2, h3⟩ := ih (by omega) (by omega) hin
        exact ⟨k, h1, by omega, h3⟩
      · rcases RW.next_cases (hstep b (by omega)) with ⟨-, -, hd, -⟩ | ⟨-, hp, hu, -⟩
        · by_cases hbc : (s (b + 1)).1 = c
          · subst hbc
            exact ⟨b, by omega, by omega, rfl, hd⟩
          · have h2 := RW.anc_up hbc hb
            rw [show par (s (b + 1)).1 - 1 = (s b).1 by omega] at h2
            exact absurd h2 hin
        · exact absurd (Relation.ReflTransGen.head
            (show RW.UpRel par (s b).1 (s (b + 1)).1 from ⟨hp, by omega⟩) hb) hin
  -- after an up move from `c`, the walk never moves down into `c`
  have hstar : ∀ n c, τ c < n → ∀ i j, i < j → j < N →
      (s i).1 = c → 0 < par c → (s (i + 1)).1 + 1 = par c →
      (s (j + 1)).1 = c → par c = (s j).1 + 1 → False := by
    intro n
    induction n with
    | zero =>
      intro c hc
      exact absurd hc (Nat.not_lt_zero _)
    | succ n ih =>
      intro c hcn i j hij hjN hic hpc hiu hjc hjd
      have hcS : c ∈ S := by
        rw [← hic]
        exact hS i (by omega)
      obtain ⟨p, hcp⟩ : ∃ p, par c = p + 1 := ⟨par c - 1, by omega⟩
      obtain ⟨hpS, hpτ⟩ := hpar c hcS hpc
      rw [show par c - 1 = p by omega] at hpS hpτ
      have ihp := ih p (by omega)
      have hmi : (s (i + 1)).2.1 = 2 ∧ (s (i + 1)).2.2 = sib c := by
        rcases RW.next_cases (hstep i (by omega)) with ⟨-, h1, hd, -⟩ | ⟨-, -, -, hm2, hcar⟩
        · exact (RW.no_two_cycle hpar h1 hcS (by omega) (by omega)).elim
        · rw [hic] at hcar
          exact ⟨hm2, hcar⟩
      have inv : ∀ j, i + 1 ≤ j → j ≤ N →
          ((s j).1 = p ∧ (s j).2.1 = 2 ∧
            ∃ c2 ∈ S, par c2 = p + 1 ∧ (s j).2.2 = sib c2 ∧ τ c2 ≤ τ c) ∨
          (∃ c1 ∈ S, par c1 = p + 1 ∧ τ c1 < τ c ∧
            Relation.ReflTransGen (RW.UpRel par) (s j).1 c1) ∨
          (¬ Relation.ReflTransGen (RW.UpRel par) (s j).1 p ∧
            ∃ i', i' < j ∧ (s i').1 = p ∧ 0 < par p ∧ (s (i' + 1)).1 + 1 = par p) := by
        intro j hj hjN'
        induction j with
        | zero => omega
        | succ j ihj =>
          rcases Nat.lt_or_ge j (i + 1) with hlt | hge
          · obtain rfl : j = i := by omega
            exact Or.inl ⟨by omega, hmi.1, c, hcS, hcp, hmi.2, le_rfl⟩
          · rcases RW.next_cases (hstep j (by omega)) with
              ⟨hw, hwS, hd, hpa, -⟩ | ⟨-, hp0, hu, hm2, hcar⟩
            · rcases ihj hge (by omega) with
                ⟨hjp, hjm, c2, hc2S, hc2p, hjcar, hc2τ⟩ | ⟨c1, hc1S, hc1p, hc1τ, hanc⟩ |
                ⟨hnot, i', hi'j, hi'p, hpp, hi'u⟩
              · rw [hwant _ hjm, hjcar] at hw hpa
                have hlt2 := RW.prev_sib_lt huniq hsib hc2S (by omega) hw hwS (by omega) hpa
                exact Or.inr (Or.inl ⟨_, hwS, by omega, by omega, Relation.ReflTransGen.refl⟩)
              · exact Or.inr (Or.inl ⟨c1, hc1S, hc1p, hc1τ, RW.anc_down hd hanc⟩)
              · by_cases hwp : Relation.ReflTransGen (RW.UpRel par) (s (j + 1)).1 p
                · rcases Relation.ReflTransGen.cases_head hwp with hwe | ⟨m, ⟨-, rfl⟩, hm'⟩
                  · exact (ihp i' j hi'j (by omega) hi'p hpp hi'u hwe
                      (by rw [← hwe]; exact hd)).elim
                  · rw [show par (s (j + 1)).1 - 1 = (s j).1 by omega] at hm'
                    exact (hnot hm').elim
                · exact Or.inr (Or.inr ⟨hwp, i', by omega, hi'p, hpp, hi'u⟩)
            · rcases ihj hge (by omega) with
                ⟨hjp, hjm, c2, hc2S, hc2p, hjcar, hc2τ⟩ | ⟨c1, hc1S, hc1p, hc1τ, hanc⟩ |
                ⟨hnot, i', hi'j, hi'p, hpp, hi'u⟩
              · rw [hjp] at hu hp0
                refine Or.inr (Or.inr ⟨fun h => ?_, j, by omega, hjp, hp0, hu⟩)
                exact RW.not_anc_parent hpar hpS hp0
                  (by rwa [show par p - 1 = (s (j + 1)).1 by omega])
              · by_cases hjc' : (s j).1 = c1
                · subst hjc'
                  exact Or.inl ⟨by omega, hm2, _, hc1S, hc1p, hcar, le_of_lt hc1τ⟩
                · refine Or.inr (Or.inl ⟨c1, hc1S, hc1p, hc1τ, ?_⟩)
                  have h3 := RW.anc_up hjc' hanc
                  rwa [show par (s j).1 - 1 = (s (j + 1)).1 by omega] at h3
              · refine Or.inr (Or.inr ⟨fun h => hnot ?_, i', by omega, hi'p, hpp, hi'u⟩)
                exact Relation.ReflTransGen.head
                  (show RW.UpRel par (s j).1 (s (j + 1)).1 from ⟨hp0, by omega⟩) h
      have hjp : (s j).1 = p := by omega
      rcases inv j (by omega) (by omega) with
        ⟨-, hjm, c2, hc2S, hc2p, hjcar, hc2τ⟩ | ⟨c1, hc1S, hc1p, -, hanc⟩ | ⟨hnot, -⟩
      · rcases RW.next_cases (hstep j hjN) with ⟨hw, -, -, hpa, -⟩ | ⟨-, -, hu, -⟩
        · rw [hwant _ hjm, hjcar] at hw hpa
          rw [hjc] at hpa
          have hlt2 := RW.prev_sib_lt huniq hsib hc2S (by omega) hw hcS (by omega) hpa
          omega
        · rw [hjc, hjp] at hu
          exact RW.no_two_cycle hpar hcS hpS hcp (by omega)
      · rw [hjp] at hanc
        exact RW.not_anc_parent hpar hc1S (by omega) (by rwa [show par c1 - 1 = p by omega])
      · exact hnot (by rw [hjp])
  -- each step is a down move or an up move
  have hcls : ∀ j < N, ((s (j + 1)).1 ∈ S ∧ par (s (j + 1)).1 = (s j).1 + 1) ∨
      (par (s (j + 1)).1 ≠ (s j).1 + 1 ∧ 0 < par (s j).1 ∧ (s (j + 1)).1 + 1 = par (s j).1) := by
    intro j hj
    rcases RW.next_cases (hstep j hj) with ⟨-, h1, hd, -⟩ | ⟨-, hp, hu, -⟩
    · exact Or.inl ⟨h1, hd⟩
    · refine Or.inr ⟨fun h => ?_, hp, hu⟩
      exact RW.no_two_cycle hpar (hS (j + 1) (by omega)) (hS j (by omega)) h (by omega)
  -- no label is entered twice
  have hdown : ∀ j1 j2, j1 < j2 → j2 < N → par (s (j1 + 1)).1 = (s j1).1 + 1 →
      par (s (j2 + 1)).1 = (s j2).1 + 1 → (s (j1 + 1)).1 = (s (j2 + 1)).1 → False := by
    intro j1 j2 h12 h2N h1 h2 e
    have hcS := hS (j1 + 1) (by omega)
    have hn : ¬ Relation.ReflTransGen (RW.UpRel par) (s j2).1 (s (j1 + 1)).1 := by
      intro h
      refine RW.not_anc_parent hpar hcS (by omega) ?_
      rwa [show par (s (j1 + 1)).1 - 1 = (s j2).1 by rw [e]; omega]
    obtain ⟨k, -, hk2, hkc, hkp, hku⟩ :=
      hexit (s (j1 + 1)).1 (j1 + 1) j2 (by omega) (by omega) Relation.ReflTransGen.refl hn
    exact hstar (τ (s (j1 + 1)).1 + 1) (s (j1 + 1)).1 (by omega) k j2 hk2 h2N hkc hkp hku
      e.symm (by rw [e]; exact h2)
  -- no label is left upward twice
  have hup : ∀ j1 j2, j1 < j2 → j2 < N → par (s (j1 + 1)).1 ≠ (s j1).1 + 1 →
      (s j1).1 = (s j2).1 → False := by
    intro j1 j2 h12 h2N h1 e
    rcases hcls j1 (by omega) with ⟨-, h1'⟩ | ⟨-, hp1, hu1⟩
    · exact h1 h1'
    have hcS := hS j1 (by omega)
    have hn : ¬ Relation.ReflTransGen (RW.UpRel par) (s (j1 + 1)).1 (s j1).1 := by
      intro h
      exact RW.not_anc_parent hpar hcS hp1
        (by rwa [show par (s j1).1 - 1 = (s (j1 + 1)).1 by omega])
    obtain ⟨k, hk1, hk2, hkc, hkd⟩ := henter (s j1).1 (j1 + 1) j2 (by omega) (by omega) hn
      (by rw [e])
    exact hstar (τ (s j1).1 + 1) (s j1).1 (by omega) j1 k (by omega) (by omega) rfl hp1 hu1
      hkc hkd
  -- counting
  have hsub : Finset.range N ⊆
      (Finset.range N).filter (fun j => par (s (j + 1)).1 = (s j).1 + 1) ∪
      (Finset.range N).filter (fun j => ¬ par (s (j + 1)).1 = (s j).1 + 1) := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : par (s (j + 1)).1 = (s j).1 + 1
    · exact Or.inl ⟨hj, h⟩
    · exact Or.inr ⟨hj, h⟩
  have hD : ((Finset.range N).filter (fun j => par (s (j + 1)).1 = (s j).1 + 1)).card ≤
      S.card := by
    refine Finset.card_le_card_of_injOn (fun j => (s (j + 1)).1) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_coe.2 (hS (j + 1) (by omega))
    · intro j1 hj1 j2 hj2 e
      have e' : (s (j1 + 1)).1 = (s (j2 + 1)).1 := e
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj1 hj2
      rcases Nat.lt_trichotomy j1 j2 with h | h | h
      · exact (hdown j1 j2 h hj2.1 hj1.2 hj2.2 e').elim
      · exact h
      · exact (hdown j2 j1 h hj1.1 hj2.2 hj1.2 e'.symm).elim
  have hU : ((Finset.range N).filter (fun j => ¬ par (s (j + 1)).1 = (s j).1 + 1)).card ≤
      S.card := by
    refine Finset.card_le_card_of_injOn (fun j => (s j).1) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_coe.2 (hS j (by omega))
    · intro j1 hj1 j2 hj2 e
      have e' : (s j1).1 = (s j2).1 := e
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj1 hj2
      rcases Nat.lt_trichotomy j1 j2 with h | h | h
      · exact (hup j1 j2 h hj2.1 hj1.2 e').elim
      · exact h
      · exact (hup j2 j1 h hj1.1 hj2.2 e'.symm).elim
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le
    ((Finset.range N).filter (fun j => par (s (j + 1)).1 = (s j).1 + 1))
    ((Finset.range N).filter (fun j => ¬ par (s (j + 1)).1 = (s j).1 + 1))
  rw [Finset.card_range] at hc1
  omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
