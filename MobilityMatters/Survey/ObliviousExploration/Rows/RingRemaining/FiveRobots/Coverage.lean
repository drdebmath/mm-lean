module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.CoverDefs
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.CoverStep5
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.CoverStepF1
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.CoverStepF2

@[expose] public section

/-!
# Five robots on rings of size coprime with 5: coverage

Part of hub task 1893 (part A of hub task 905, [Lamani2010Ring] arXiv 0910.0832v1, abstract p.1,
main theorem p.11).  Every sequence of atomic rounds (`Step`) of the five-robot program from a
tower-free start, on a ring of `n > 5` nodes with `gcd(n, 5) = 1`, that reaches a terminal
configuration has visited every node by then.

| Item | Lean | Status |
|---|---|---|
| coverage | `covers_of_terminal` | PROVED (for the library's own five-robot program, `Rules.lean`) |

Proof: the invariant (gap form, `Inv`, `CovInv`, `WinSound`) is kept by every round
(`cover_next`, from `Termination.phase*_step` and the step lemmas of CoverStep5/CoverStepF1/
CoverStepF2, hub tasks 1913-1915); at a terminal round every gap is clean (`covInv_terminal`,
CoverDefs, hub task 1912), so no node is left outside the visited set. Axioms (hub audit): only
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots

/-- The nodes visited in the rounds `0..t`. -/
def Vis {n : ℕ} (c : ℕ → Fin 5 → ZMod n) (t : ℕ) (y : ZMod n) : Prop := ∃ s ≤ t, ∃ i, c s i = y

open MobilityMatters.Assemble.GraphRobots in
/-- In a terminal configuration no reading is enabled. -/
theorem terminal_disabled {n : ℕ} (hn : 5 < n) (c : Fin 5 → ZMod n) (hT : Terminal n c)
    (i : Fin 5) (b : Bool) : enabled (reading n (view n c i b)) = false := by
  have h := hT i b
  by_contra hne
  have he : enabled (reading n (view n c i b)) = true := by simpa using hne
  have h1 : ringSign n b = 0 := by
    unfold moveOf rule at h
    simp only [he, ↓reduceIte] at h
    simpa using h
  have h2 : ((1 : ℕ) : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd one_pos hd; omega
  cases b
  · apply h2; simp only [ringSign] at h1; simpa using neg_eq_zero.mp h1
  · apply h2; simpa [ringSign] using h1

/-- A round of the abstract dynamics in gap form, with the window update. -/
theorem cover_next {n : ℕ} (hn : 5 < n) (hco : Nat.Coprime n 5) (σ : Equiv.Perm (Fin 5))
    (c : ℕ → Fin 5 → ZMod n) (hst : ∀ t, Step n (c t) (c (t + 1))) (t : ℕ) (p : ZMod n)
    (g lo hi : Fin 5 → ℕ) (hs : ∑ k, g k = n) (hI : Inv g) (hc : ∀ i, c t i = place n p g (σ i))
    (hp : LoHiPos lo hi) (hC : CovInv g lo hi) (hW : WinSound n (Vis c t) p g lo hi) :
    ∃ (p' : ZMod n) (g' lo' hi' : Fin 5 → ℕ), ∑ k, g' k = n ∧ Inv g' ∧
      (∀ i, c (t + 1) i = place n p' g' (σ i)) ∧ LoHiPos lo' hi' ∧ CovInv g' lo' hi' ∧
      WinSound n (Vis c (t + 1)) p' g' lo' hi' := by
  obtain ⟨m, hm, hc'⟩ := step_lift hn p g hs σ (c t) (c (t + 1)) hc (hst t)
  obtain ⟨g', hg', hI'⟩ : ∃ g' : Fin 5 → ℕ, (∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) ∧ Inv g' := by
    by_cases h0 : m = 0
    · exact ⟨g, fun k => by simp [h0], hI⟩
    · rcases hI with hI | ⟨hz, hadj⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI with hz | hz
        · obtain ⟨g', h1, h2, -⟩ := phase5_step hn hco g hs hz m hm h0; exact ⟨g', h1, h2⟩
        · obtain ⟨g', h1, h2, -⟩ := phase4_step hn hco g hs hz m hm h0; exact ⟨g', h1, h2⟩
      · obtain ⟨g', h1, h2, -⟩ := phase3_step hn hco g hs hz hadj m hm h0; exact ⟨g', h1, h2⟩
  have hplace : ∀ i, c (t + 1) i = place n (p + ((m 0 : ℤ) : ZMod n)) g' (σ i) := fun i => by
    rw [hc' i, hc i, place_shift p g g' m hg']
  have hmv : ∀ k, m k = -1 ∨ m k = 0 ∨ m k = 1 := fun k => by
    rcases hm k with h | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  refine ⟨p + ((m 0 : ℤ) : ZMod n), g', loStep m lo, hiStep m hi, gsum_eq g g' m hs hg', hI',
    hplace, fun k => ⟨le_max_right _ _, le_max_right _ _⟩, ?_, ?_⟩
  · rcases hC with hz | ⟨k, h | h | h | h | h | h⟩
    · exact covInv_step_free hn hco hs hp hm hg' hz
    · exact covInv_step_sh3 hn hco hs hp hm hg' h
    · exact covInv_step_f1 hn hco hs hp hm hg' h
    · exact covInv_step_f1m hn hco hs hp hm hg' h
    · exact covInv_step_f2 hn hco hs hp hm hg' h
    · exact covInv_step_f2m hn hco hs hp hm hg' h
    · exact covInv_step_g hn hco hs hp hm hg' h
  · refine winSound_step hn p g g' lo hi m hs hmv hg' hp (Vis c t) (Vis c (t + 1))
      (fun y ⟨s, hs', i, hi'⟩ => ⟨s, by omega, i, hi'⟩) (fun k => ⟨t + 1, le_rfl, σ.symm k, ?_⟩) hW
    rw [hplace]; simp

/-- **Coverage**: a sequence of atomic rounds from a tower-free start that is in a terminal
configuration at round `T` has visited every node in the rounds `0..T`. -/
theorem covers_of_terminal {n : ℕ} (hn : 5 < n) (hc : Nat.Coprime n 5)
    (c : ℕ → Fin 5 → ZMod n) (h0 : Function.Injective (c 0))
    (hs : ∀ t, Step n (c t) (c (t + 1))) (T : ℕ) (hT : Terminal n (c T)) :
    ∀ y : ZMod n, ∃ t ≤ T, ∃ i, c t i = y := by
  obtain ⟨p0, g0, σ, hsum0, hc0⟩ := exists_place hn (c 0)
  have hinj : Function.Injective (place n p0 g0) := by
    intro a b hab
    have := h0 (a₁ := σ.symm a) (a₂ := σ.symm b) (by simp [hc0, hab])
    simpa using this
  have hz0 := zeros_eq_zero_of_injective hn p0 g0 hsum0 hinj
  have inv : ∀ t, ∃ (p : ZMod n) (g lo hi : Fin 5 → ℕ), ∑ k, g k = n ∧ Inv g ∧
      (∀ i, c t i = place n p g (σ i)) ∧ LoHiPos lo hi ∧ CovInv g lo hi ∧
      WinSound n (Vis c t) p g lo hi := by
    intro t
    induction t with
    | zero =>
      refine ⟨p0, g0, fun _ => 1, fun _ => 1, hsum0, Or.inl (by omega), hc0,
        fun _ => ⟨le_rfl, le_rfl⟩, Or.inl hz0, ?_⟩
      exact winSound_start hn p0 g0 hsum0 _ fun k => ⟨0, le_rfl, σ.symm k, by rw [hc0]; simp⟩
    | succ t ih =>
      obtain ⟨p, g, lo, hi, hs', hI, hct, hp, hC, hW⟩ := ih
      exact cover_next hn hc σ c hs t p g lo hi hs' hI hct hp hC hW
  obtain ⟨p, g, lo, hi, hs', -, hct, hp, hC, hW⟩ := inv T
  have hdis : ∀ k, enabled (fwdReading g k) = false ∧ enabled (bwdReading g k) = false := by
    intro k
    obtain ⟨hf, hb⟩ := reading_view hn p g hs' σ (c T) hct (σ.symm k)
    rw [Equiv.apply_symm_apply] at hf hb
    exact ⟨hf ▸ terminal_disabled hn (c T) hT _ true, hb ▸ terminal_disabled hn (c T) hT _ false⟩
  have hcl := covInv_terminal hn hc hs' hp hC hdis
  intro y
  by_contra hy
  obtain ⟨k, j, hlo, hhi, -⟩ := hW y (fun ⟨s, hsT, i, hi'⟩ => hy ⟨s, hsT, i, hi'⟩)
  have := hcl k
  unfold Clean at this
  omega


end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots
