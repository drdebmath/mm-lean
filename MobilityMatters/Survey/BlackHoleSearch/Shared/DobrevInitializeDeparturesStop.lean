module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Monotone.Basic

@[expose] public section

/-!
# Shared stabilisation step of the Dobrev et al. (2013) Lemma 14 departure pieces

Pure arithmetic used by `TokensLivelockDepIni`, `TokensLivelockDepScan` and `TokensLivelockDepR4`
(pieces of hub #3213): a non-increasing sequence of naturals is eventually constant, and a
finite family of such sequences is jointly constant from one time on.

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43), rank stabilisation step | `nat_eventually_const` | PROVED |
| Lemma 14 (p. 43), rank stabilisation for all agents at once | `eventually_const_all` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Shared.DobrevInitializeDeparturesStop

/-- A non-increasing sequence of natural numbers is eventually constant. -/
theorem nat_eventually_const (a : ℕ → ℕ) (T : ℕ) (h : ∀ t, T ≤ t → a (t+1) ≤ a t) :
    ∃ s, T ≤ s ∧ ∀ t, s ≤ t → a t = a s := by
  classical
  let b : ℕ → ℕ := fun n => a (T + n)
  have hb : Antitone b := antitone_nat_of_succ_le (fun n => h (T + n) (by omega))
  have hex : ∃ v, ∃ n, b n = v := ⟨b 0, 0, rfl⟩
  obtain ⟨n0, hn0⟩ := Nat.find_spec hex
  refine ⟨T + n0, by omega, fun t ht => ?_⟩
  have h1 : b (t - T) ≤ b n0 := hb (by omega)
  have h2 : Nat.find hex ≤ b (t - T) := Nat.find_min' hex ⟨_, rfl⟩
  have h3 : T + (t - T) = t := by omega
  have h4 : b (t - T) = b n0 := by omega
  simpa only [b, h3] using h4

/-- A finite family of sequences of naturals, each non-increasing from time `T` on, is jointly
constant from some time `S ≥ T` on. -/
theorem eventually_const_all {ι : Type*} [Fintype ι] (a : ℕ → ι → ℕ) (T : ℕ)
    (h : ∀ t, T ≤ t → ∀ i, a (t+1) i ≤ a t i) :
    ∃ S, T ≤ S ∧ ∀ t, S ≤ t → ∀ i, a t i = a S i := by
  classical
  choose s hs0 hs1 using fun i => nat_eventually_const (fun t => a t i) T (fun t ht => h t ht i)
  refine ⟨max T (Finset.univ.sup s), le_max_left _ _, fun t ht i => ?_⟩
  have hle : s i ≤ max T (Finset.univ.sup s) :=
    le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
  exact (hs1 i t (le_trans hle ht)).trans (hs1 i _ hle).symm

end MobilityMatters.Survey.BlackHoleSearch.Shared.DobrevInitializeDeparturesStop
