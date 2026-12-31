module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchSweep

@[expose] public section

/-!
# [Rauch2021Chirality] `V^one_33`: the period and the coverage

A period is four sweeps, each the previous one turned by a quarter turn: the sweep over the rows
from the corner `(0,0)` (`sweep`), then the sweep over the columns from `(a − 1, 0)`, then the
rows again from `(a − 1, b − 1)`, then the columns from `(0, b − 1)`.  The three later sweeps are
the first one on the turned grid (`iso1`, `iso2`, `iso3`; the abstract round commutes with the
isometries, `astep_map`).  So every abstract run from the corner configuration `Kc` is back at
`Kc` after `P a b = 2 (G a b + G b a)` rounds (`period`), and visits every node of the grid in
every period.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauch

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo Cell

/-! ## Runs and isometries -/

theorem isRun_map {rs : List Rule} {a b a' b' : ℕ} (T : Iso a b a' b') {π : ℕ → Multiset Ent}
    (h : IsRun rs a b π) : IsRun rs a' b' (fun t => (π t).map T.ent) :=
  fun t => astep_map T (h t)

theorem Iso.ent_injective {a b a' b' : ℕ} (T : Iso a b a' b') : Function.Injective T.ent := by
  rintro ⟨p, c⟩ ⟨p', c'⟩ h
  simp only [Iso.ent, Prod.mk.injEq] at h
  rw [T.hinj h.1, h.2]

theorem occ_map {a b a' b' : ℕ} (T : Iso a b a' b') (S : Multiset Ent) (q : ℤ × ℤ) :
    Occ (S.map T.ent) (T.τ q) ↔ Occ S q := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨⟨p, c'⟩, hp, he⟩ := Multiset.mem_map.1 hc
    simp only [Iso.ent, Prod.mk.injEq] at he
    rw [← T.hinj he.1]
    exact ⟨c', hp⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Multiset.mem_map.2 ⟨(q, c), hc, rfl⟩⟩

theorem pull {a b a' b' : ℕ} (T : Iso a b a' b') {S M : Multiset Ent}
    (h : S.map T.ent = M.map T.ent) : S = M :=
  Multiset.map_injective T.ent_injective h

theorem map3 (f : Ent → Ent) (e1 e2 e3 : Ent) :
    ({e1, e2, e3} : Multiset Ent).map f = {f e1, f e2, f e3} := by
  simp [Multiset.insert_eq_cons]

theorem ms_rev (e1 e2 e3 : Ent) : ({e1, e2, e3} : Multiset Ent) = {e3, e2, e1} := by
  rw [ms_swap12, ms_swap23, ms_swap12]

/-- The quarter turn from the grid `a × b` onto the grid `b × a` that sends the corner
`(a − 1, 0)` to `(0, 0)`. -/
def iso1 (a b : ℕ) : Iso a b b a where
  τ q := (q.2, (a : ℤ) - 1 - q.1)
  g := ⟨3, false⟩
  hdir q i := by
    obtain ⟨x, y⟩ := q
    fin_cases i <;> simp [dirs, perm] <;> ring
  hinj := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  hgrid q := by
    obtain ⟨x, y⟩ := q
    simp only [InG]; omega

/-- The half turn of the grid `a × b`. -/
def iso2 (a b : ℕ) : Iso a b a b where
  τ q := ((a : ℤ) - 1 - q.1, (b : ℤ) - 1 - q.2)
  g := ⟨2, false⟩
  hdir q i := by
    obtain ⟨x, y⟩ := q
    fin_cases i <;> simp [dirs, perm] <;> ring
  hinj := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  hgrid q := by
    obtain ⟨x, y⟩ := q
    simp only [InG]; omega

/-- The quarter turn from the grid `a × b` onto the grid `b × a` that sends the corner
`(0, b − 1)` to `(0, 0)`. -/
def iso3 (a b : ℕ) : Iso a b b a where
  τ q := ((b : ℤ) - 1 - q.2, q.1)
  g := ⟨1, false⟩
  hdir q i := by
    obtain ⟨x, y⟩ := q
    fin_cases i <;> simp [dirs, perm] <;> ring
  hinj := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  hgrid q := by
    obtain ⟨x, y⟩ := q
    simp only [InG]; omega

/-! ## The four sweeps -/

/-- The corner configuration of the corner `(a − 1, b − 1)`. -/
def K2 (a b : ℕ) : Multiset Ent :=
  {(((a : ℤ) - 1, (b : ℤ) - 3), cF), (((a : ℤ) - 1, (b : ℤ) - 2), cF), (((a : ℤ) - 1, (b : ℤ) - 1), cL)}
/-- The corner configuration of the corner `(0, b − 1)`. -/
def K3 (b : ℕ) : Multiset Ent :=
  {((2, (b : ℤ) - 1), cF), ((1, (b : ℤ) - 1), cF), ((0, (b : ℤ) - 1), cL)}

/-- The length of a period. -/
def P (a b : ℕ) : ℕ := 2 * (G a b + G b a)

/-- The period in closed form: `8 (a − 1)(b − 1) − 2[a = 3] − 2[b = 3]`
(`search/grid-rauch/VONE33.md` §6). -/
theorem P_eq {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    P a b + 2 * (if a = 3 then 1 else 0) + 2 * (if b = 3 then 1 else 0) = 8 * (a - 1) * (b - 1) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
  rcases a' with _ | a' <;> rcases b' with _ | b'
  · decide
  · simp only [P, G, T1, show b' + 1 + 3 ≠ 3 by omega, show 0 + 3 = 3 from rfl, if_true, if_false]
    rw [show 2 * (b' + 1 + 3) - 2 = 2 * b' + 6 by omega]
    rw [show b' + 1 + 3 - 1 = b' + 3 by omega, show b' + 1 + 3 - 3 = b' + 1 by omega]
    ring
  · simp only [P, G, T1, show a' + 1 + 3 ≠ 3 by omega, show 0 + 3 = 3 from rfl, if_true, if_false]
    rw [show 2 * (a' + 1 + 3) - 2 = 2 * a' + 6 by omega]
    rw [show a' + 1 + 3 - 1 = a' + 3 by omega, show a' + 1 + 3 - 3 = a' + 1 by omega]
    ring
  · simp only [P, G, T1, show a' + 1 + 3 ≠ 3 by omega, show b' + 1 + 3 ≠ 3 by omega, if_false]
    rw [show 2 * (a' + 1 + 3) - 2 = 2 * a' + 6 by omega,
      show 2 * (b' + 1 + 3) - 2 = 2 * b' + 6 by omega]
    rw [show a' + 1 + 3 - 1 = a' + 3 by omega, show a' + 1 + 3 - 3 = a' + 1 by omega,
      show b' + 1 + 3 - 1 = b' + 3 by omega, show b' + 1 + 3 - 3 = b' + 1 by omega]
    ring

section period
variable {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) (ha : 3 ≤ a) (hb : 3 ≤ b)
include hπ ha hb

theorem sweep2 {t : ℕ} (h0 : π t = Kend a) :
    π (t + G b a) = K2 a b ∧ ∀ q : ℤ × ℤ, InG a b q → (1 ≤ q.2 ∧ q.2 + 2 ≤ b) ∨ q = ((a : ℤ) - 1, 0) →
      ∃ k ≤ G b a, Occ (π (t + k)) q := by
  have hr := isRun_map (iso1 a b) hπ
  have h0' : (π t).map (iso1 a b).ent = Kc := by
    rw [h0, Kend, map3, ms_rev, Kc]
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [iso1, Iso.ent] <;> ring
  obtain ⟨hK, hC⟩ := sweep hr hb ha h0'
  refine ⟨pull (iso1 a b) (hK.trans ?_), ?_⟩
  · rw [Kend, K2, map3]
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [iso1, Iso.ent] <;> ring
  · rintro ⟨x, y⟩ hq hc
    obtain ⟨k, hk, hk'⟩ := hC ((iso1 a b).τ (x, y)) (by
      simp only [iso1, InG] at hq ⊢
      rcases hc with ⟨h1, h2⟩ | h
      · left; push_cast at h2 ⊢; omega
      · right; simp only [Prod.mk.injEq] at h ⊢; omega)
    exact ⟨k, hk, (occ_map (iso1 a b) _ _).1 hk'⟩

theorem sweep3 {t : ℕ} (h0 : π t = K2 a b) :
    π (t + G a b) = K3 b ∧ ∀ q : ℤ × ℤ, InG a b q → (1 ≤ q.1 ∧ q.1 + 2 ≤ a) ∨ q = ((a : ℤ) - 1, (b : ℤ) - 1) →
      ∃ k ≤ G a b, Occ (π (t + k)) q := by
  have hr := isRun_map (iso2 a b) hπ
  have h0' : (π t).map (iso2 a b).ent = Kc := by
    rw [h0, K2, map3, ms_rev, Kc]
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [iso2, Iso.ent] <;> ring
  obtain ⟨hK, hC⟩ := sweep hr ha hb h0'
  refine ⟨pull (iso2 a b) (hK.trans ?_), ?_⟩
  · rw [Kend, K3, map3]
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [iso2, Iso.ent] <;> ring
  · rintro ⟨x, y⟩ hq hc
    obtain ⟨k, hk, hk'⟩ := hC ((iso2 a b).τ (x, y)) (by
      simp only [iso2, InG] at hq ⊢
      rcases hc with ⟨h1, h2⟩ | h
      · left; push_cast at h2 ⊢; omega
      · right; simp only [Prod.mk.injEq] at h ⊢; omega)
    exact ⟨k, hk, (occ_map (iso2 a b) _ _).1 hk'⟩

theorem sweep4 {t : ℕ} (h0 : π t = K3 b) :
    π (t + G b a) = Kc ∧ ∀ q : ℤ × ℤ, InG a b q → (1 ≤ q.2 ∧ q.2 + 2 ≤ b) ∨ q = (0, (b : ℤ) - 1) →
      ∃ k ≤ G b a, Occ (π (t + k)) q := by
  have hr := isRun_map (iso3 a b) hπ
  have h0' : (π t).map (iso3 a b).ent = Kc := by
    rw [h0, K3, map3, ms_rev, Kc]
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [iso3, Iso.ent] <;> ring
  obtain ⟨hK, hC⟩ := sweep hr hb ha h0'
  refine ⟨pull (iso3 a b) (hK.trans ?_), ?_⟩
  · rw [Kend, Kc, map3, ms_rev]
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [iso3, Iso.ent] <;> ring
  · rintro ⟨x, y⟩ hq hc
    obtain ⟨k, hk, hk'⟩ := hC ((iso3 a b).τ (x, y)) (by
      simp only [iso3, InG] at hq ⊢
      rcases hc with ⟨h1, h2⟩ | h
      · left; push_cast at h2 ⊢; omega
      · right; simp only [Prod.mk.injEq] at h ⊢; omega)
    exact ⟨k, hk, (occ_map (iso3 a b) _ _).1 hk'⟩

/-- **The period**: from the corner configuration `Kc`, every abstract run is back at `Kc` after
`P a b` rounds, and every node of the grid is visited in between. -/
theorem period {t : ℕ} (h0 : π t = Kc) :
    π (t + P a b) = Kc ∧ ∀ q : ℤ × ℤ, InG a b q → ∃ k ≤ P a b, Occ (π (t + k)) q := by
  obtain ⟨h1, c1⟩ := sweep hπ ha hb h0
  obtain ⟨h2, c2⟩ := sweep2 hπ ha hb h1
  obtain ⟨h3, c3⟩ := sweep3 hπ ha hb h2
  obtain ⟨h4, c4⟩ := sweep4 hπ ha hb h3
  have hP : P a b = G a b + G b a + G a b + G b a := by unfold P; ring
  refine ⟨by rw [hP]; simpa only [add_assoc] using h4, ?_⟩
  rintro ⟨x, y⟩ hq
  have hq' := hq
  simp only [InG] at hq'
  rcases (show (1 ≤ x ∧ x + 2 ≤ a) ∨ (1 ≤ y ∧ y + 2 ≤ b) ∨ (x, y) = (0, 0) ∨
      (x, y) = ((a : ℤ) - 1, 0) ∨ (x, y) = ((a : ℤ) - 1, (b : ℤ) - 1) ∨
      (x, y) = (0, (b : ℤ) - 1) by simp only [Prod.mk.injEq]; omega) with h | h | h | h | h | h
  · obtain ⟨k, hk, hk'⟩ := c1 (x, y) (Or.inl ⟨h.1, h.2, hq'.2.2.1, hq'.2.2.2⟩)
    exact ⟨k, by rw [hP]; omega, hk'⟩
  · obtain ⟨k, hk, hk'⟩ := c2 (x, y) hq (Or.inl h)
    exact ⟨G a b + k, by rw [hP]; omega, by simpa only [add_assoc] using hk'⟩
  · obtain ⟨k, hk, hk'⟩ := c1 (x, y) (Or.inr h)
    exact ⟨k, by rw [hP]; omega, hk'⟩
  · obtain ⟨k, hk, hk'⟩ := c2 (x, y) hq (Or.inr h)
    exact ⟨G a b + k, by rw [hP]; omega, by simpa only [add_assoc] using hk'⟩
  · obtain ⟨k, hk, hk'⟩ := c3 (x, y) hq (Or.inr h)
    exact ⟨G a b + G b a + k, by rw [hP]; omega, by simpa only [add_assoc] using hk'⟩
  · obtain ⟨k, hk, hk'⟩ := c4 (x, y) hq (Or.inr h)
    exact ⟨G a b + G b a + G a b + k, by rw [hP]; omega, by simpa only [add_assoc] using hk'⟩

/-- **Perpetual exploration in the abstract**: from the corner configuration, every node is
visited after any round. -/
theorem visits_forever {t0 : ℕ} (h0 : π t0 = Kc) (q : ℤ × ℤ) (hq : InG a b q) (T : ℕ) :
    ∃ t ≥ T, Occ (π t) q := by
  have hper : ∀ n : ℕ, π (t0 + n * P a b) = Kc := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [show t0 + (n + 1) * P a b = t0 + n * P a b + P a b by ring]
      exact (period hπ ha hb ih).1
  have hP1 : 1 ≤ P a b := by unfold P G; omega
  obtain ⟨k, -, hk⟩ := (period hπ ha hb (hper T)).2 q hq
  refine ⟨t0 + T * P a b + k, ?_, hk⟩
  have : T ≤ T * P a b := Nat.le_mul_of_pos_right T hP1
  omega

end period

end MobilityMatters.Survey.ExplorationLuminous.GridRauch
