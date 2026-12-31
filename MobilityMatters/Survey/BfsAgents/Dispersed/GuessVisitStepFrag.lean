module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs

@[expose] public section

/-!
# bfs-agents / dispersed: the fragments of the phase start: roots and depths (GuessVisitStepFrag.lean, gvStep_frag) (subtask of hub task 3177)

[Chand2025Trees] Alg. 2-6, one phase of gvProg; definitions in GuessVisitStepDefs.lean and GuessVisitDefs.lean (stages S1-S6 in its docstring).

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gvStep_frag` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

open Classical in
/-- The parent of `i` along a relation `R` (some chosen `j` with `R i j`), `none` at a root. -/
noncomputable def gvFragNext {α : Type*} (R : α → α → Prop) (i : α) : Option α :=
  if h : ∃ j, R i j then some h.choose else none

/-- The root reached from `i` in at most `f` parent steps. -/
noncomputable def gvFragRt {α : Type*} (R : α → α → Prop) : ℕ → α → α
  | 0, i => i
  | f + 1, i => (gvFragNext R i).elim i (gvFragRt R f)

/-- The number of parent steps taken from `i` in at most `f` steps. -/
noncomputable def gvFragDd {α : Type*} (R : α → α → Prop) : ℕ → α → ℕ
  | 0, _ => 0
  | f + 1, i => (gvFragNext R i).elim 0 (fun j => gvFragDd R f j + 1)

/-- The chosen parent is a genuine `R`-successor: if `gvFragNext R i = some j` then `R i j`. -/
theorem gvFragNext_some {α : Type*} {R : α → α → Prop} {i j : α}
    (h : gvFragNext R i = some j) : R i j := by
  by_cases hx : ∃ j, R i j
  · rw [gvFragNext, dite_eq_left hx] at h
    obtain rfl := Option.some.inj h
    exact hx.choose_spec
  · rw [gvFragNext, dite_eq_right hx] at h
    exact absurd h (by simp)

/-- If `gvFragNext R i` returns `none`, then `i` has no `R`-successor, so `i` is a root of `R`. -/
theorem gvFragNext_none {α : Type*} {R : α → α → Prop} {i : α}
    (h : gvFragNext R i = none) : ¬∃ j, R i j := by
  intro hx
  rw [gvFragNext, dite_eq_left hx] at h
  exact absurd h (by simp)

/-- When every element has at most one `R`-successor (`hu`), any `R`-edge `R i j` determines the chosen parent: `gvFragNext R i = some j`. -/
theorem gvFragNext_eq {α : Type*} {R : α → α → Prop}
    (hu : ∀ i j j', R i j → R i j' → j = j') {i j : α} (h : R i j) :
    gvFragNext R i = some j := by
  cases hn : gvFragNext R i with
  | none => exact absurd ⟨j, h⟩ (gvFragNext_none hn)
  | some j' => rw [hu i j' j (gvFragNext_some hn) h]

/-- At a root (`i` has no `R`-successor), iterating the parent step any positive number `f + 1` of times leaves the root `i` fixed in `gvFragRt` and gives depth `0` in `gvFragDd`. -/
theorem gvFrag_root {α : Type*} {R : α → α → Prop} {i : α} (hx : ¬∃ j, R i j) (f : ℕ) :
    gvFragRt R (f + 1) i = i ∧ gvFragDd R (f + 1) i = 0 := by
  have hn : gvFragNext R i = none := by
    cases h : gvFragNext R i with
    | none => rfl
    | some j => exact absurd ⟨j, gvFragNext_some h⟩ hx
  simp [gvFragRt, gvFragDd, hn]

theorem gvFrag_step {α : Type*} {R : α → α → Prop} {i j : α} (hn : gvFragNext R i = some j)
    (f : ℕ) : gvFragRt R (f + 1) i = gvFragRt R f j ∧ gvFragDd R (f + 1) i = gvFragDd R f j + 1 := by
  simp [gvFragRt, gvFragDd, hn]

theorem gvFrag_top {α : Type*} {R : α → α → Prop} (dp : α → ℕ)
    (hd : ∀ i j, R i j → dp i = dp j + 1) :
    ∀ f i, dp i < f → (¬∃ j, R (gvFragRt R f i) j) ∧ gvFragDd R f i ≤ dp i := by
  intro f
  induction f with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ f ih =>
    intro i hi
    cases hn : gvFragNext R i with
    | none =>
      have hx := gvFragNext_none hn
      rw [(gvFrag_root hx f).1, (gvFrag_root hx f).2]
      exact ⟨hx, Nat.zero_le _⟩
    | some j =>
      have hr := gvFragNext_some hn
      have hij := hd i j hr
      obtain ⟨h1, h2⟩ := ih j (by omega)
      rw [(gvFrag_step hn f).1, (gvFrag_step hn f).2]
      exact ⟨h1, by omega⟩

theorem gvFrag_stable {α : Type*} {R : α → α → Prop} (dp : α → ℕ)
    (hd : ∀ i j, R i j → dp i = dp j + 1) :
    ∀ f i, dp i < f → gvFragRt R (f + 1) i = gvFragRt R f i ∧
      gvFragDd R (f + 1) i = gvFragDd R f i := by
  intro f
  induction f with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ f ih =>
    intro i hi
    cases hn : gvFragNext R i with
    | none =>
      have hx := gvFragNext_none hn
      rw [(gvFrag_root hx (f + 1)).1, (gvFrag_root hx (f + 1)).2, (gvFrag_root hx f).1,
        (gvFrag_root hx f).2]
      exact ⟨rfl, rfl⟩
    | some j =>
      have hij := hd i j (gvFragNext_some hn)
      obtain ⟨a, b⟩ := ih j (by omega)
      rw [(gvFrag_step hn (f + 1)).1, (gvFrag_step hn (f + 1)).2, (gvFrag_step hn f).1,
        (gvFrag_step hn f).2, a, b]
      exact ⟨rfl, rfl⟩

/-- A relation with a depth `< n` decreasing by one along it and at most one successor of each
element is a forest: following it `n` times gives a root and a depth for every element. -/
theorem gvFrag_forest {α : Type*} (R : α → α → Prop) (dp : α → ℕ) (n : ℕ)
    (hlt : ∀ i, dp i < n) (hd : ∀ i j, R i j → dp i = dp j + 1)
    (hu : ∀ i j j', R i j → R i j' → j = j') (i : α) :
    (¬∃ j, R (gvFragRt R n i) j) ∧ gvFragDd R n i < n ∧
      ((¬∃ j, R i j) → gvFragRt R n i = i ∧ gvFragDd R n i = 0) ∧
      ∀ j, R i j → gvFragRt R n i = gvFragRt R n j ∧ gvFragDd R n i = gvFragDd R n j + 1 := by
  obtain ⟨h1, h2⟩ := gvFrag_top dp hd n i (hlt i)
  have hi := hlt i
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨h1, by omega, fun hx => gvFrag_root hx m, fun j hj => ?_⟩
  have hij := hd i j hj
  obtain ⟨a, b⟩ := gvFrag_stable dp hd m j (by omega)
  rw [(gvFrag_step (gvFragNext_eq hu hj) m).1, (gvFrag_step (gvFragNext_eq hu hj) m).2, a, b]
  exact ⟨rfl, rfl⟩

/-- The fragments of the phase start: roots and depths. -/
theorem gvStep_frag (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph) :
    ∃ (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ), GvFrag w L B ph rt dd := by
  obtain ⟨hw, -, -, -, -, -, -, ⟨hg, dp, hdp⟩, -⟩ := hc
  have hinj : Function.Injective w.start := by
    obtain ⟨⟨-, -, -, -, hinit, -, -⟩, -⟩ := hw
    exact hinit
  have hu : ∀ i j j', GvPar w L B (ph * gvPhi B) i j → GvPar w L B (ph * gvPhi B) i j' →
      j = j' := by
    rintro i j j' ⟨p, hp, -, hpj⟩ ⟨p', hp', -, hpj'⟩
    have hpp : p = p' := Fin.ext (Option.some.inj (hp.symm.trans hp'))
    subst hpp
    exact hinj (hpj.symm.trans hpj')
  have hd : ∀ i j, GvPar w L B (ph * gvPhi B) i j → dp i = dp j + 1 := fun i j h => (hdp i).2 j h
  have hnone : ∀ k, (¬∃ j, GvPar w L B (ph * gvPhi B) k j) →
      (gvSt w L B (ph * gvPhi B) k).par = none := fun k hk =>
    ((hg k).2.2.2.2.2.2).resolve_right hk
  have hroot : ∀ k, (gvSt w L B (ph * gvPhi B) k).par = none →
      ¬∃ j, GvPar w L B (ph * gvPhi B) k j := by
    rintro k hk ⟨j, p, hp, -⟩
    rw [hk] at hp
    exact absurd hp (by simp)
  refine ⟨gvFragRt (GvPar w L B (ph * gvPhi B)) w.n,
    gvFragDd (GvPar w L B (ph * gvPhi B)) w.n, ?_⟩
  intro i
  obtain ⟨h1, h2, h3, h4⟩ :=
    gvFrag_forest (GvPar w L B (ph * gvPhi B)) dp w.n (fun i => (hdp i).1) hd hu i
  exact ⟨hnone _ h1, h2, fun h => h3 (hroot i h), h4⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
