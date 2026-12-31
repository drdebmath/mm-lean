module

public import MobilityMatters.Survey.Gathering.FcomSsyncTeraiAlg2
public import MobilityMatters.Survey.Gathering.FcomSsyncTeraiElectRule

@[expose] public section

/-!
# gathering/fcom_ssync: the lightless phase before Terai2023 Algorithm 2 (subtask of hub task 705)

[Terai2023Gathering] §4 p.13-14: step (1) of every algorithm of §4 makes a configuration in
which all robots are on the unique longest distance segment (onLDS) with `ElectOneLDS`
([14] of the paper; Lemma 8: chirality is needed in SSYNC), and p.21: with rigid moves the
robots then reach a form of Algorithm 2 (two locations, or the two endpoints and the midpoint)
"by moving robots to the nearest position among the endpoints and the midpoint".

Lean reading: a **lightless** rule `e` (own local position, set of all local positions ↦ local
destination; set-view, no multiplicity detection) such that every fair SSYNC run with rigid
moves and chirality frames (each frame of each round a rotation with any scale and origin,
`R.det = 1`) reaches a form (`FcomSsyncTeraiAlg2.Form`; one location is a form). The step
hypothesis is only required while the configuration is not a form: there the composed program
of hub task 705 runs `e` with colour A.

Proof (this file): the rule, its frame-invariant global destination `D` and a natural-number
potential `Φ` come from `FcomSsyncTeraiElectRule.exists_rule_potential`. Every round either keeps
the set of locations or decreases `Φ`, so from the round `T` where `Φ` is minimal the set of
locations is constant; the progress location `x` of that set is entered by no robot and left by
every robot activated there, so by fairness it empties, a contradiction.
-/

namespace MobilityMatters.Survey.Gathering.FcomSsyncTeraiElect

open MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.FcomSsyncTeraiAlg2

/-- **One SSYNC round of a lightless rule** `e`, rigid moves: the activated robots go to the
global point of `e` applied to their own local position and the set of all local positions. -/
noncomputable def eStep {k : ℕ} (e : P → Finset P → P) (act : Set (Fin k)) (fr : Fin k → Frame)
    (pos : Fin k → P) : Fin k → P :=
  open Classical in
  fun i => if i ∈ act then
      (fr i).toGlobal (e ((fr i).toLocal (pos i)) ((Finset.univ.image pos).image (fr i).toLocal))
    else pos i

/-- **[Terai2023Gathering] Lemma 8 and p.21 (ElectOneLDS, then the nearest of the endpoints and
the midpoint).** Some lightless rule brings every fair SSYNC run with rigid moves and common
chirality, from every configuration (robots may share points), to a form of Algorithm 2. -/
theorem exists_electRule : ∃ e : P → Finset P → P, ∀ (k : ℕ) (pos : ℕ → Fin k → P)
    (act : ℕ → Set (Fin k)) (fr : ℕ → Fin k → Frame),
    (∀ t, (act t).Nonempty) → (∀ i t, ∃ t' ≥ t, i ∈ act t') → (∀ t i, (fr t i).R.det = 1) →
    (∀ t, ¬ Form (Finset.univ.image (pos t)) → pos (t + 1) = eStep e (act t) (fr t) (pos t)) →
    ∃ t, Form (Finset.univ.image (pos t)) := by
  classical
  obtain ⟨e, D, Φ, hequiv, hprog, hpot⟩ := FcomSsyncTeraiElectRule.exists_rule_potential
  refine ⟨e, ?_⟩
  intro k pos act fr _hne hfair hdet hstep
  by_contra hnot
  simp only [not_exists] at hnot
  have hmem : ∀ t i, pos t i ∈ Finset.univ.image (pos t) := fun t i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hact : ∀ t i, i ∈ act t → pos (t + 1) i = D (Finset.univ.image (pos t)) (pos t i) := by
    intro t i h
    rw [hstep t (hnot t)]
    simp only [eStep, h, ite_true]
    exact hequiv (fr t i) (hdet t i) _ (pos t i) (hmem t i)
  have hidle : ∀ t i, i ∉ act t → pos (t + 1) i = pos t i := by
    intro t i h
    rw [hstep t (hnot t)]
    simp only [eStep, h, ite_false]
  -- one round: the set of locations stays, or the potential drops
  have hround : ∀ t, Finset.univ.image (pos (t + 1)) = Finset.univ.image (pos t) ∨
      Φ (Finset.univ.image (pos (t + 1))) < Φ (Finset.univ.image (pos t)) := by
    intro t
    set A := (Finset.univ.filter (fun i => i ∉ act t)).image (pos t) with hA
    set B := (Finset.univ.filter (fun i => i ∈ act t)).image (pos t) with hB
    have hAB : A ∪ B = Finset.univ.image (pos t) := by
      ext y
      simp only [hA, hB, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) <;> exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        by_cases h : i ∈ act t
        · exact Or.inr ⟨i, h, rfl⟩
        · exact Or.inl ⟨i, h, rfl⟩
    have hS' : Finset.univ.image (pos (t + 1)) = A ∪ B.image (D (Finset.univ.image (pos t))) := by
      ext y
      simp only [hA, hB, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases h : i ∈ act t
        · exact Or.inr ⟨pos t i, ⟨i, h, rfl⟩, (hact t i h).symm⟩
        · exact Or.inl ⟨i, h, (hidle t i h).symm⟩
      · rintro (⟨i, h, rfl⟩ | ⟨_, ⟨i, h, rfl⟩, rfl⟩)
        · exact ⟨i, hidle t i h⟩
        · exact ⟨i, hact t i h⟩
    by_cases heq : Finset.univ.image (pos (t + 1)) = Finset.univ.image (pos t)
    · exact Or.inl heq
    · right
      rw [hS'] at heq ⊢
      exact hpot _ A B (hnot t) hAB heq
  -- the potential reaches its minimum at some round `T`; from there on the set is constant
  have hex : ∃ n, ∃ t, Φ (Finset.univ.image (pos t)) = n := ⟨_, 0, rfl⟩
  obtain ⟨T, hTm⟩ := Nat.find_spec hex
  have hTmin : ∀ t, Φ (Finset.univ.image (pos T)) ≤ Φ (Finset.univ.image (pos t)) :=
    fun t => hTm ▸ Nat.find_min' hex ⟨t, rfl⟩
  have hconst : ∀ n, Finset.univ.image (pos (T + n)) = Finset.univ.image (pos T) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rcases hround (T + n) with h | h
      · rw [← add_assoc, h, ih]
      · rw [ih] at h
        exact absurd (hTmin (T + n + 1)) (not_le.mpr (by simpa [add_assoc] using h))
  -- a location that some robots must leave and that no robot enters
  obtain ⟨x, hxS, hx1, hx2⟩ := hprog _ (hnot T)
  have hback : ∀ j i, pos (T + j + 1) i = x → pos (T + j) i = x ∧ i ∉ act (T + j) := by
    intro j i h
    by_cases ha : i ∈ act (T + j)
    · exfalso
      rw [hact _ i ha, hconst j] at h
      have hy : pos (T + j) i ∈ Finset.univ.image (pos T) := hconst j ▸ hmem (T + j) i
      have := hx2 _ hy h
      rw [this] at h
      exact hx1 h
    · exact ⟨(hidle _ i ha) ▸ h, ha⟩
  have hdown : ∀ d j i, pos (T + j + d) i = x → pos (T + j) i = x := by
    intro d
    induction d with
    | zero => intro j i h; simpa using h
    | succ d ih =>
      intro j i h
      have h' : pos (T + (j + d) + 1) i = x := by
        have : T + (j + d) + 1 = T + j + (d + 1) := by omega
        rw [this]; exact h
      exact ih j i (by have := (hback (j + d) i h').1; rwa [← add_assoc] at this)
  choose τ hτT hτa using fun i => hfair i T
  set M := Finset.univ.sup τ + 1 with hM
  have hMT : T ≤ M := le_trans (hτT ⟨0, by
      rcases Finset.mem_image.mp hxS with ⟨i, -, -⟩; exact lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)
    (by have := Finset.le_sup (f := τ) (Finset.mem_univ ⟨0, by
      rcases Finset.mem_image.mp hxS with ⟨i, -, -⟩; exact lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)
        omega)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hMT
  have hxM : x ∈ Finset.univ.image (pos M) := by rw [hn, hconst n]; exact hxS
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hxM
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hτT i)
  have hle : τ i + 1 ≤ M := by
    have := Finset.le_sup (f := τ) (Finset.mem_univ i); omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have h1 : pos (T + (j + 1) + d) i = x := by
    have : T + (j + 1) + d = M := by omega
    rw [this]; exact hi
  have h2 := hdown d (j + 1) i h1
  have h3 := (hback j i (by rwa [← add_assoc] at h2)).2
  rw [← hj] at h3
  exact h3 (hτa i)


end MobilityMatters.Survey.Gathering.FcomSsyncTeraiElect
