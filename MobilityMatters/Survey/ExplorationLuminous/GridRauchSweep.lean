module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchSteps

@[expose] public section

/-!
# [Rauch2021Chirality] `V^one_33`: one sweep

Every abstract run (`IsRun voneRules a b π`) from the corner configuration
`K = L(0,0) F(0,1) F(0,2)` reaches, after `G a b` rounds whatever the adversary does, the corner
configuration `F(a−3,0) F(a−2,0) L(a−1,0)` of the next corner (`sweep`), and visits every node of
the rows `1, …, a − 2` and the corner `(0,0)` on the way (`sweep_cover`).  Each line costs `2b`
rounds (`line`: travel, turn-around, travel back; then the landmark steps on).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauch

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo Cell

/-- An abstract run: every round is a step of the abstract relation. -/
def IsRun (rs : List Rule) (a b : ℕ) (π : ℕ → Multiset Ent) : Prop :=
  ∀ t, AStep rs a b (π t) (π (t + 1))

/-- The node `q` is occupied in the abstract configuration `S`. -/
def Occ (S : Multiset Ent) (q : ℤ × ℤ) : Prop := ∃ c, (q, c) ∈ S

/-- Two literal configurations are equal, entry by entry, up to `ring`. -/
macro "ms_eq" : tactic => `(tactic| (
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> (try dsimp only) <;>
      (try push_cast) <;> ring))

theorem occ1 {e1 e2 e3 : Ent} {q : ℤ × ℤ} (h : e1.1 = q) : Occ {e1, e2, e3} q :=
  ⟨e1.2, by rw [← h]; simp⟩
theorem occ2 {e1 e2 e3 : Ent} {q : ℤ × ℤ} (h : e2.1 = q) : Occ {e1, e2, e3} q :=
  ⟨e2.2, by rw [← h]; simp⟩
theorem occ3 {e1 e2 e3 : Ent} {q : ℤ × ℤ} (h : e3.1 = q) : Occ {e1, e2, e3} q :=
  ⟨e3.2, by rw [← h]; simp⟩

/-- The start of the line `x`: the landmark on `(x − 1, 0)`, the pair `F`, `L` going right. -/
def A (x : ℤ) (l : Col) : Multiset Ent := {((x - 1, 0), l), ((x, 1), cF), ((x, 2), cL)}
/-- The end of the line `x`: the pair back at the landmark. -/
def B (x : ℤ) (l : Col) : Multiset Ent := {((x - 1, 0), l), ((x, 0), cL), ((x, 1), cF)}
/-- The landmark `X` and the two `F`s on the wall. -/
def C (x : ℤ) : Multiset Ent := {((x - 1, 0), cX), ((x + 1, 0), cF), ((x, 0), cF)}
/-- The corner configuration of the corner `(0,0)`. -/
def Kc : Multiset Ent := {((0, 0), cL), ((0, 1), cF), ((0, 2), cF)}
/-- The corner configuration of the corner `(a − 1, 0)`. -/
def Kend (a : ℕ) : Multiset Ent :=
  {(((a : ℤ) - 3, 0), cF), (((a : ℤ) - 2, 0), cF), (((a : ℤ) - 1, 0), cL)}

section run
variable {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π)
include hπ

theorem run_next {t : ℕ} {S T : Multiset Ent} (h0 : π t = S)
    (hs : ∀ S', AStep V a b S S' → S' = T) : π (t + 1) = T := by
  have h := hπ t
  rw [h0] at h
  exact hs _ h

/-! ### One line -/

theorem travelR_iter {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) {t : ℕ}
    (h0 : π t = A x l) :
    ∀ k : ℕ, k + 3 ≤ b → π (t + k) = {((x - 1, 0), l), ((x, (k : ℤ) + 1), cF), ((x, (k : ℤ) + 2), cL)}
  | 0, _ => by rw [add_zero, h0, A]; ms_eq
  | k + 1, hk => by
    have ih := travelR_iter hl hx hx' h0 k (by omega)
    have h1 : π (t + k) = {((x - 1, 0), l), ((x, ((k : ℤ) + 2) - 1), cF), ((x, (k : ℤ) + 2), cL)} :=
      ih.trans (by ms_eq)
    rw [← add_assoc, run_next hπ h1 (fun S' h => travelR hl hx hx' (by omega) (by omega) h)]
    ms_eq

theorem turn {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b) {t : ℕ}
    (h0 : π t = {((x - 1, 0), l), ((x, (b : ℤ) - 2), cF), ((x, (b : ℤ) - 1), cL)}) :
    π (t + 3) = {((x - 1, 0), l), ((x, (b : ℤ) - 3), cL), ((x, (b : ℤ) - 2), cF)} := by
  have h1 := hπ t
  rw [h0] at h1
  have h2 : π (t + 2) = {((x - 1, 0), l), ((x, (b : ℤ) - 2), cF), ((x, (b : ℤ) - 1), cX)} := by
    rcases turnT1 hl hx hx' hb h1 with h | h
    · exact run_next hπ h (fun S' h => turnUp hl hx hx' hb h)
    · exact run_next hπ h (fun S' h => turnDown hl hx hx' hb h)
  exact run_next hπ h2 (fun S' h => turnT4 hl hx hx' hb h)

theorem travelL_iter {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b)
    {t : ℕ} (h0 : π t = {((x - 1, 0), l), ((x, (b : ℤ) - 3), cL), ((x, (b : ℤ) - 2), cF)}) :
    ∀ k : ℕ, k + 3 ≤ b →
      π (t + k) = {((x - 1, 0), l), ((x, (b : ℤ) - 3 - k), cL), ((x, (b : ℤ) - 2 - k), cF)}
  | 0, _ => by rw [add_zero, h0]; ms_eq
  | k + 1, hk => by
    have ih := travelL_iter hl hx hx' hb h0 k (by omega)
    have h1 : π (t + k) = {((x - 1, 0), l), ((x, (b : ℤ) - 3 - k), cL),
        ((x, ((b : ℤ) - 3 - k) + 1), cF)} := ih.trans (by ms_eq)
    rw [← add_assoc, run_next hπ h1 (fun S' h => travelL hl hx hx' (by omega) (by omega) h)]
    ms_eq

/-- **One line**: from `A x l`, the pair travels the line `x` and back in `2b − 3` rounds, and
every node of the line is visited. -/
theorem line {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b) {t : ℕ}
    (h0 : π t = A x l) :
    π (t + (2 * b - 3)) = B x l ∧
      ∀ y : ℤ, 0 ≤ y → y < b → ∃ k ≤ 2 * b - 3, Occ (π (t + k)) (x, y) := by
  have hR := travelR_iter hπ hl hx hx' h0
  have hT : π (t + (b - 3)) = {((x - 1, 0), l), ((x, (b : ℤ) - 2), cF), ((x, (b : ℤ) - 1), cL)} :=
    (hR (b - 3) (by omega)).trans (by
      apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> (try dsimp only) <;>
        (try push_cast [Nat.cast_sub (show 3 ≤ b by omega)]) <;> ring)
  have hU := turn hπ hl hx hx' hb hT
  have hL := travelL_iter hπ hl hx hx' hb hU (b - 3) (by omega)
  refine ⟨?_, ?_⟩
  · rw [show t + (2 * b - 3) = t + (b - 3) + 3 + (b - 3) by omega, hL, B]
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> (try dsimp only) <;>
      (try push_cast [Nat.cast_sub (show 3 ≤ b by omega)]) <;> ring
  · intro y hy0 hyb
    rcases (show y = 0 ∨ (1 ≤ y ∧ y + 2 ≤ b) ∨ y + 1 = b by omega) with hy | hy | hy
    · refine ⟨2 * b - 3, le_rfl, ?_⟩
      rw [show t + (2 * b - 3) = t + (b - 3) + 3 + (b - 3) by omega, hL]
      apply occ2
      ext <;> (try dsimp only) <;> push_cast [Nat.cast_sub (show 3 ≤ b by omega)] <;> omega
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = y - 1 := ⟨(y - 1).toNat, by omega⟩
      refine ⟨k, by omega, ?_⟩
      rw [hR k (by omega)]
      apply occ2
      ext <;> (try dsimp only) <;> omega
    · refine ⟨b - 3, by omega, ?_⟩
      rw [hT]
      apply occ3
      ext <;> (try dsimp only) <;> push_cast [Nat.cast_sub (show 3 ≤ b by omega)] <;> omega

/-! ### The lines of a sweep -/

theorem lines (ha : 4 ≤ a) (hb : 3 ≤ b) :
    ∀ n : ℕ, ∀ (s : ℕ) (x : ℤ), 2 ≤ x → x + 2 + n = a → π s = A x cL →
      π (s + (2 * b * n + (2 * b - 3))) = B ((a : ℤ) - 2) cL ∧
        ∀ q : ℤ × ℤ, x ≤ q.1 → q.1 + 2 ≤ a → 0 ≤ q.2 → q.2 < b →
          ∃ k ≤ 2 * b * n + (2 * b - 3), Occ (π (s + k)) q
  | 0, s, x, hx, hxa, h0 => by
    obtain ⟨hB, hC⟩ := line hπ (Or.inl rfl) (by omega) (by omega) hb h0
    refine ⟨?_, ?_⟩
    · rw [show s + (2 * b * 0 + (2 * b - 3)) = s + (2 * b - 3) by ring, hB]
      rw [show x = (a : ℤ) - 2 by push_cast at hxa; omega]
    · rintro ⟨q1, q2⟩ h1 h2 h3 h4
      obtain ⟨k, hk, hk'⟩ := hC q2 h3 h4
      refine ⟨k, by omega, ?_⟩
      have hq1 : q1 = x := by
        simp only at h1 h2
        have : x + 2 = a := by simpa using hxa
        omega
      rw [hq1]
      exact hk'
  | n + 1, s, x, hx, hxa, h0 => by
    push_cast at hxa
    obtain ⟨hB, hC⟩ := line hπ (Or.inl rfl) (by omega) (by omega) hb h0
    have h1 := run_next hπ (by rw [hB, B]) (fun S' h => stepU5 (by omega) (by omega) hb h)
    have h2 := run_next hπ h1 (fun S' h => stepU7 (by omega) (by omega) hb h)
    have h3 := run_next hπ h2 (fun S' h => stepU2 (by omega) (by omega) hb h)
    have hA : π (s + 2 * b) = A (x + 1) cL := by
      rw [show s + 2 * b = s + (2 * b - 3) + 1 + 1 + 1 by omega, h3, A]
    obtain ⟨hB', hC'⟩ := lines ha hb n (s + 2 * b) (x + 1) (by omega) (by push_cast; omega) hA
    refine ⟨?_, ?_⟩
    · rw [show s + (2 * b * (n + 1) + (2 * b - 3)) = s + 2 * b + (2 * b * n + (2 * b - 3)) by ring]
      exact hB'
    · rintro ⟨q1, q2⟩ h1 h2 h3 h4
      rcases (show q1 = x ∨ x + 1 ≤ q1 by omega) with hq | hq
      · obtain ⟨k, hk, hk'⟩ := hC q2 h3 h4
        refine ⟨k, le_trans hk (Nat.le_add_left _ _), ?_⟩
        rw [hq]; exact hk'
      · obtain ⟨k, hk, hk'⟩ := hC' (q1, q2) hq h2 h3 h4
        have e : 2 * b * (n + 1) = 2 * b * n + 2 * b := by ring
        refine ⟨2 * b + k, ?_, ?_⟩
        · rw [e]; generalize 2 * b * n = m at hk ⊢; omega
        · rw [← add_assoc]; exact hk'

/-! ### The corner and the first line -/

theorem corner {s : ℕ} {x : ℤ} (hx : 1 ≤ x) (hxa : x + 2 = a) (hb : 3 ≤ b) (h0 : π s = C x) :
    π (s + 3) = Kend a := by
  have h1 := run_next hπ (by rw [h0, C]) (fun S' h => cornerC1 hx hxa hb h)
  have h2 := run_next hπ h1 (fun S' h => cornerC2 hx hxa hb h)
  have h3 := run_next hπ h2 (fun S' h => cornerC4 hx hxa hb h)
  rw [h3, Kend]
  apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> (try dsimp only) <;> omega

/-- The rounds from the corner configuration to the end of the first line. -/
def T1 (b : ℕ) : ℕ := if b = 3 then 3 else 2 * b - 2

theorem firstLine (ha : 3 ≤ a) (hb : 3 ≤ b) {t : ℕ} (h0 : π t = Kc) :
    π (t + T1 b) = B 1 cX ∧
      ∀ q : ℤ × ℤ, (q.1 = 1 ∧ 0 ≤ q.2 ∧ q.2 < b) ∨ q = (0, 0) → ∃ k ≤ T1 b, Occ (π (t + k)) q := by
  rcases (show b = 3 ∨ 4 ≤ b by omega) with hb3 | hb4
  · have h1 := run_next hπ (by rw [h0, Kc]) (fun S' h => enter3a ha hb3 h)
    have h2 := run_next hπ h1 (fun S' h => enter3b ha hb3 h)
    have h3 := run_next hπ h2 (fun S' h => enter3c ha hb3 h)
    have hT : T1 b = 3 := by simp [T1, hb3]
    refine ⟨by rw [hT, show t + 3 = t + 1 + 1 + 1 by ring, h3, B], ?_⟩
    rintro ⟨q1, q2⟩ hq
    rw [hT]
    rcases hq with ⟨hq1, hq2, hq3⟩ | hq
    · simp only at hq1 hq2 hq3
      subst hb3
      rcases (show q2 = 0 ∨ q2 = 1 ∨ q2 = 2 by omega) with rfl | rfl | rfl
      · refine ⟨3, le_rfl, ?_⟩
        rw [show t + 3 = t + 1 + 1 + 1 by ring, h3]; apply occ2; simp [hq1]
      · refine ⟨1, by omega, ?_⟩
        rw [h1]; apply occ2; simp [hq1]
      · refine ⟨1, by omega, ?_⟩
        rw [h1]; apply occ3; simp [hq1]
    · refine ⟨0, by omega, ?_⟩
      rw [add_zero, h0, hq, Kc]; apply occ1; rfl
  · have h1 := run_next hπ (by rw [h0, Kc]) (fun S' h => enter4 ha hb4 h)
    have hL := line hπ (Or.inr rfl) le_rfl (by omega) hb (by rw [h1, A])
    have hT : T1 b = 1 + (2 * b - 3) := by simp only [T1, if_neg (show b ≠ 3 by omega)]; omega
    refine ⟨by rw [hT, ← add_assoc]; exact hL.1, ?_⟩
    rintro ⟨q1, q2⟩ hq
    rw [hT]
    rcases hq with ⟨hq1, hq2, hq3⟩ | hq
    · simp only at hq1 hq2 hq3
      obtain ⟨k, hk, hk'⟩ := hL.2 q2 hq2 hq3
      refine ⟨1 + k, by omega, ?_⟩
      rw [← add_assoc, hq1]; exact hk'
    · refine ⟨0, by omega, ?_⟩
      rw [add_zero, h0, hq, Kc]; apply occ1; rfl

/-! ### One sweep -/

/-- The length of a sweep over the rows (lines of length `b`). -/
def G (a b : ℕ) : ℕ := T1 b + 2 * b * (a - 3) + 4

/-- **One sweep**: from the corner configuration of `(0,0)` to the one of `(a − 1, 0)` in `G a b`
rounds, whatever the adversary does; every node of the rows `1, …, a − 2`, and the corner
`(0,0)`, is visited on the way. -/
theorem sweep (ha : 3 ≤ a) (hb : 3 ≤ b) {t : ℕ} (h0 : π t = Kc) :
    π (t + G a b) = Kend a ∧
      ∀ q : ℤ × ℤ, (1 ≤ q.1 ∧ q.1 + 2 ≤ a ∧ 0 ≤ q.2 ∧ q.2 < b) ∨ q = (0, 0) →
        ∃ k ≤ G a b, Occ (π (t + k)) q := by
  obtain ⟨hB1, hC1⟩ := firstLine hπ ha hb h0
  have hc1 := run_next hπ (by rw [hB1, B]) (fun S' h => stepU9 rfl ha hb h)
  rcases (show a = 3 ∨ 4 ≤ a by omega) with ha3 | ha4
  · have hK := corner hπ le_rfl (by push_cast; omega) hb (by rw [hc1, C])
    have hG : G a b = T1 b + 1 + 3 := by simp [G, ha3]
    refine ⟨by rw [hG, ← add_assoc, ← add_assoc]; exact hK, ?_⟩
    rintro ⟨q1, q2⟩ hq
    have : (q1 = 1 ∧ 0 ≤ q2 ∧ q2 < b) ∨ (q1, q2) = (0, 0) := by
      rcases hq with ⟨h1, h2, h3, h4⟩ | hq
      · left; push_cast at h2; exact ⟨by omega, h3, h4⟩
      · right; exact hq
    obtain ⟨k, hk, hk'⟩ := hC1 (q1, q2) this
    exact ⟨k, by rw [hG]; omega, hk'⟩
  · have hd := run_next hπ hc1 (fun S' h => stepU7 le_rfl (by push_cast; omega) hb h)
    have hA2 := run_next hπ hd (fun S' h => stepU2 le_rfl (by push_cast; omega) hb h)
    have hA2' : π (t + T1 b + 3) = A 2 cL := by
      rw [show t + T1 b + 3 = t + T1 b + 1 + 1 + 1 by ring, hA2, A]; ms_eq
    obtain ⟨hBl, hCl⟩ := lines hπ ha4 hb (a - 4) (t + T1 b + 3) 2 le_rfl
      (by push_cast [Nat.cast_sub ha4]; ring) hA2'
    have hc := run_next hπ (by rw [hBl, B]) (fun S' h => stepU5 (by omega) (by omega) hb h)
    have hK := corner hπ (x := (a : ℤ) - 2) (by omega) (by ring) hb (by rw [hc, C])
    have hG : G a b = T1 b + 3 + (2 * b * (a - 4) + (2 * b - 3)) + 1 + 3 := by
      simp only [G]
      have : a - 3 = (a - 4) + 1 := by omega
      rw [this]; ring_nf; omega
    refine ⟨by rw [hG]; simpa only [add_assoc] using hK, ?_⟩
    rintro ⟨q1, q2⟩ hq
    rcases hq with ⟨h1, h2, h3, h4⟩ | hq
    · rcases (show q1 = 1 ∨ 2 ≤ q1 by omega) with hq1 | hq1
      · obtain ⟨k, hk, hk'⟩ := hC1 (q1, q2) (Or.inl ⟨hq1, h3, h4⟩)
        exact ⟨k, by rw [hG]; omega, hk'⟩
      · obtain ⟨k, hk, hk'⟩ := hCl (q1, q2) hq1 h2 h3 h4
        refine ⟨T1 b + 3 + k, by rw [hG]; omega, ?_⟩
        simpa only [add_assoc] using hk'
    · obtain ⟨k, hk, hk'⟩ := hC1 (q1, q2) (Or.inr hq)
      exact ⟨k, by rw [hG]; omega, hk'⟩

end run

end MobilityMatters.Survey.ExplorationLuminous.GridRauch
