module

public import MobilityMatters.Papers.Nagahama2023Ring

@[expose] public section

/-!
# The impossibilities of [Nagahama2023Ring] with `φ = 2`

All the executions built here are **FSYNC** executions (`fsExec`), which are ASYNC executions;
so every impossibility holds under FSYNC, SSYNC and ASYNC.

| statement | Lean name |
|---|---|
| one robot sees nobody, its view is symmetric, and the scheduler makes it bounce between two nodes (§3: "one robot cannot achieve perpetual exploration clearly because the direction of its movement is decided by the scheduler") | `one_robot_confined`, `one_robot_not_perp`, `one_robot_not_term` |
| **Lemma 1** (p. 6) for two robots, on the line: robots in independent territories stay in them | `terr_invariant`, `isolated_pair` |
| **Lemma 2** (p. 6): two robots that do not see each other do not explore | `disc_fail`, `disc_fail_perp` |
| **Lemma 3** (p. 6): two robots of one colour do not explore perpetually (the symmetric scheduler; any start, every rule table over one colour, on `C_13`) | `mirror_step`, `lemma3_line`, `two_robots_one_colour_not_perp` |
| **Theorem 3** (p. 7): two robots do not explore and terminate, any number of colours, a start chosen per ring | `theorem3_line`, `two_robots_not_term` |

## Theorem 3 with a start chosen per ring

The paper's proof fixes the start and compares two rings.  In the survey's variants the
algorithm designates a start on **every** ring, so the start may depend on `n`; with `c` colours a
pair that sees itself has finitely many patterns up to translation (`pat5`: offsets
`0, ±1, ±2`, two colours), and each pattern fails on every ring larger than a bound
(`theorem3_line`, the paper's argument: the line run with every `← ∨ →` to `+1`, placed on the
ring, `fsRun_castAt`); the largest bound is a ring on which every start fails.  A start in which
the robots do not see each other fails by Lemma 1 on every ring of at least `13` nodes.
-/

namespace MobilityMatters.Papers.Nagahama2023Ring

open MobilityMatters.Papers.Ooshita2022Ring (Config occ Move Orient leftNode rightNode target
  mirrorAct zmod_one_ne_zero zmod_two_ne_zero)

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## One robot -/

section OneRobot

variable {Col : Type u} {A : Algo2 Col} {n : ℕ}

/-- The bounce policy: the scheduler sends the robot to `x + 1` from `x`, and back. -/
def bouncePol (x : ZMod n) : ℕ → Config (ZMod n) Col 1 → Fin 1 → ℤ :=
  fun _ c _ => if (c 0).1 = x then 1 else -1

lemma bouncePol_range (x : ZMod n) (t : ℕ) (c : Config (ZMod n) Col 1) (i : Fin 1) :
    bouncePol x t c i = 1 ∨ bouncePol x t c i = -1 := by
  unfold bouncePol; split_ifs <;> simp

/-- **One robot stays on two nodes**: under the bounce policy it is always on `x` or `x + 1`. -/
theorem one_robot_confined (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0)
    (hA : WellDefined2 A) (c₀ : Config (ZMod n) Col 1) (t : ℕ) :
    (fsRun A (bouncePol (c₀ 0).1) c₀ t 0).1 = (c₀ 0).1 ∨
      (fsRun A (bouncePol (c₀ 0).1) c₀ t 0).1 = (c₀ 0).1 + 1 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    set c := fsRun A (bouncePol (c₀ 0).1) c₀ t with hc
    show (newPos2 A c 0 (bouncePol (c₀ 0).1 t c 0)).1 = _ ∨ (newPos2 A c 0 _).1 = _
    have hiso : ∀ j : Fin 1, j ≠ 0 → (c j).1 ≠ (c 0).1 + 1 ∧ (c j).1 ≠ (c 0).1 - 1 ∧
        (c j).1 ≠ (c 0).1 + 2 ∧ (c j).1 ≠ (c 0).1 - 2 := by
      intro j hj; exact absurd (Subsingleton.elim j 0) hj
    rcases newPos2_isolated hA hiso h1 h2 (bouncePol (c₀ 0).1 t c 0) with h | h <;>
      rw [h] <;> rcases ih with ih | ih
    · left; exact ih
    · right; exact ih
    · right; simp [bouncePol, ih]
    · left
      have hne : (c 0).1 ≠ (c₀ 0).1 := by
        rw [ih]; intro h'; exact h1 (by linear_combination h')
      simp [bouncePol, hne, ih, h1]

/-- The node `x + 2` is never visited by the bouncing robot (`n ≥ 3`). -/
lemma one_robot_unvisited (hn : 3 ≤ n) (hA : WellDefined2 A) (c₀ : Config (ZMod n) Col 1)
    (t : ℕ) (i : Fin 1) : (fsRun A (bouncePol (c₀ 0).1) c₀ t i).1 ≠ (c₀ 0).1 + 2 := by
  have h1 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := zmod_two_ne_zero hn
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases one_robot_confined h1 h2 hA c₀ t with h | h <;> rw [h] <;> intro h'
  · exact h2 (by linear_combination -h')
  · exact h1 (by linear_combination -h')

/-- **One robot does not explore perpetually** (any colours, any start, `n ≥ 3`). -/
theorem one_robot_not_perp (hn : 3 ≤ n) (hA : WellDefined2 A) (c₀ : Config (ZMod n) Col 1) :
    ¬ SolvesA A c₀ ExploresPerpA := fun h =>
  not_perp_of_unvisited (e := fsExec A (bouncePol (c₀ 0).1) c₀ one_pos (bouncePol_range _))
    (fun t i => one_robot_unvisited hn hA c₀ t i)
    (h (fsExec A (bouncePol (c₀ 0).1) c₀ one_pos (bouncePol_range _)))

/-- **One robot does not explore** (hence does not explore and terminate). -/
theorem one_robot_not_term (hn : 3 ≤ n) (hA : WellDefined2 A) (c₀ : Config (ZMod n) Col 1) :
    ¬ SolvesA A c₀ ExploresTermA := fun h =>
  not_term_of_unvisited (e := fsExec A (bouncePol (c₀ 0).1) c₀ one_pos (bouncePol_range _))
    (fun t i => one_robot_unvisited hn hA c₀ t i)
    (h (fsExec A (bouncePol (c₀ 0).1) c₀ one_pos (bouncePol_range _)))

end OneRobot

/-! ## Runs of the line -/

section LineRuns

variable {Col : Type u} {A : Algo2 Col}

/-- A robot moves by at most one node per round. -/
lemma run_step {k : ℕ} (pol : ℕ → Config ℤ Col k → Fin k → ℤ) (P : Config ℤ Col k) (t : ℕ)
    (i : Fin k) : ((fsRun A pol P (t + 1) i).1 - (fsRun A pol P t i).1).natAbs ≤ 1 := by
  show ((newPos2 A (fsRun A pol P t) i _).1 - _).natAbs ≤ 1
  rcases newPos2_mem (A := A) (fsRun A pol P t) i (pol t (fsRun A pol P t) i) with h | h | h <;>
    rw [h] <;> omega

lemma run_bound {k : ℕ} (pol : ℕ → Config ℤ Col k → Fin k → ℤ) (P : Config ℤ Col k) (t : ℕ)
    (i : Fin k) : ((fsRun A pol P t i).1 - (P i).1).natAbs ≤ t := by
  induction t with
  | zero => simp [fsRun]
  | succ t ih => have := run_step (A := A) pol P t i; omega

/-- A configuration in which no robot is enabled is kept by the run. -/
lemma run_static {k : ℕ} (pol : ℕ → Config ℤ Col k → Fin k → ℤ) (P : Config ℤ Col k) {T : ℕ}
    (hT : NoEnabled2 A (fsRun A pol P T)) (w : ℕ) : fsRun A pol P (T + w) = fsRun A pol P T := by
  induction w with
  | zero => rfl
  | succ w ih =>
    show (fun i => newPos2 A (fsRun A pol P (T + w)) i _) = _
    funext i
    rw [ih, newPos2_none (hT i)]

lemma spread_two {c : Config ℤ Col 2} {W : ℕ} (h : ((c 1).1 - (c 0).1).natAbs ≤ W) :
    Spread W c := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- The policy that sends every `← ∨ →` to `+1`. -/
def allOne {k : ℕ} : ℕ → Config ℤ Col k → Fin k → ℤ := fun _ _ _ => 1

/-- **The territory policy** (Lemma 1): until `T` every `← ∨ →` goes to `+1`; from `T` on,
robot `i` is kept on `{b i, b i + τ i}`. -/
def terrPol (T : ℕ) (b τ : Fin 2 → ℤ) : ℕ → Config ℤ Col 2 → Fin 2 → ℤ :=
  fun t c i => if t < T then 1 else if (c i).1 = b i then τ i else -τ i

lemma terrPol_range (T : ℕ) {b τ : Fin 2 → ℤ} (hτ : ∀ i, τ i = 1 ∨ τ i = -1) (t : ℕ)
    (c : Config ℤ Col 2) (i : Fin 2) : terrPol T b τ t c i = 1 ∨ terrPol T b τ t c i = -1 := by
  unfold terrPol
  split_ifs
  · left; rfl
  · exact hτ i
  · rcases hτ i with h | h <;> rw [h] <;> simp

/-- The territory run agrees with the run of `allOne` up to `T`. -/
lemma terr_agree (T : ℕ) (b τ : Fin 2 → ℤ) (P : Config ℤ Col 2) :
    ∀ t ≤ T, fsRun A (terrPol T b τ) P t = fsRun A allOne P t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    show (fun i => newPos2 A (fsRun A (terrPol T b τ) P t) i _) =
      (fun i => newPos2 A (fsRun A allOne P t) i _)
    rw [ih (by omega)]
    funext i
    simp [terrPol, allOne, show t < T by omega]

/-- **Lemma 1** (p. 6) for two robots, on the line: from `T` on, two robots in independent
territories (at distance at least `φ + 1 = 3` whatever their places in the territories) stay in
their territories. -/
lemma terr_invariant (hA : WellDefined2 A) (T : ℕ) {b τ : Fin 2 → ℤ}
    (hτ : ∀ i, τ i = 1 ∨ τ i = -1) (P : Config ℤ Col 2)
    (hT : ∀ i, (fsRun A (terrPol T b τ) P T i).1 = b i)
    (hsep : ∀ δ₀ δ₁ : ℤ, (δ₀ = 0 ∨ δ₀ = τ 0) → (δ₁ = 0 ∨ δ₁ = τ 1) →
      3 ≤ (b 1 + δ₁ - (b 0 + δ₀)).natAbs) :
    ∀ w, ∀ i, (fsRun A (terrPol T b τ) P (T + w) i).1 = b i ∨
      (fsRun A (terrPol T b τ) P (T + w) i).1 = b i + τ i := by
  intro w
  induction w with
  | zero => intro i; left; exact hT i
  | succ w ih =>
    intro i
    set c := fsRun A (terrPol T b τ) P (T + w) with hc
    show (newPos2 A c i (terrPol T b τ (T + w) c i)).1 = _ ∨
      (newPos2 A c i (terrPol T b τ (T + w) c i)).1 = _
    have hiso : ∀ j, j ≠ i → (c j).1 ≠ (c i).1 + 1 ∧ (c j).1 ≠ (c i).1 - 1 ∧
        (c j).1 ≠ (c i).1 + 2 ∧ (c j).1 ≠ (c i).1 - 2 := by
      intro j hj
      have hd := hsep ((c 0).1 - b 0) ((c 1).1 - b 1)
        (by rcases ih 0 with h | h <;> [left; right] <;> omega)
        (by rcases ih 1 with h | h <;> [left; right] <;> omega)
      fin_cases i <;> fin_cases j <;> simp at hj ⊢ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    have hτi := hτ i
    rcases newPos2_isolated hA hiso (by norm_num) (by norm_num) (terrPol T b τ (T + w) c i)
      with h | h <;> rw [h]
    · exact ih i
    · simp only [terrPol, show ¬ (T + w < T) by omega, if_false]
      rcases ih i with h' | h'
      · rw [if_pos h']
        right
        rcases hτi with h1 | h1 <;> rw [h1] <;> simp [h'] <;> omega
      · have hne : (c i).1 ≠ b i := by rcases hτi with h1 | h1 <;> omega
        rw [if_neg hne]
        left
        rcases hτi with h1 | h1 <;> rw [h1] <;> simp [h'] <;> omega

/-- The direction away from the other robot. -/
def away (b : Fin 2 → ℤ) : Fin 2 → ℤ := fun i =>
  if b 0 < b 1 then (if i = 0 then -1 else 1) else (if i = 0 then 1 else -1)

lemma away_range (b : Fin 2 → ℤ) (i : Fin 2) : away b i = 1 ∨ away b i = -1 := by
  unfold away; split_ifs <;> simp

lemma away_sep {b : Fin 2 → ℤ} (h : 3 ≤ (b 1 - b 0).natAbs) (δ₀ δ₁ : ℤ)
    (h₀ : δ₀ = 0 ∨ δ₀ = away b 0) (h₁ : δ₁ = 0 ∨ δ₁ = away b 1) :
    3 ≤ (b 1 + δ₁ - (b 0 + δ₀)).natAbs := by
  unfold away at h₀ h₁
  by_cases hb : b 0 < b 1 <;> simp [hb] at h₀ h₁ <;> omega

end LineRuns

/-! ## Two robots cannot explore and terminate (Theorem 3) -/

section Theorem3

variable {Col : Type u} {A : Algo2 Col}

/-- A run of the line visits only the nodes of a finite set `S` with fewer than `n` elements:
on the ring of `n` nodes some node is never visited. -/
lemma castAt_unvisited_set {k n : ℕ} (S : Finset ℤ) (hS : S.card < n) (y : ZMod n)
    (L : ℕ → Config ℤ Col k) (h : ∀ t i, (L t i).1 ∈ S) :
    ∃ x : ZMod n, ∀ t i, (castAt n y (L t) i).1 ≠ x := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨x, hx⟩ : ∃ x : ZMod n, x ∉ S.image (fun z : ℤ => (z : ZMod n)) := by
    by_contra hall
    push Not at hall
    have h1 : (Finset.univ : Finset (ZMod n)) ⊆ S.image (fun z : ℤ => (z : ZMod n)) :=
      fun x _ => hall x
    have h2 := Finset.card_le_card h1
    rw [Finset.card_univ, ZMod.card] at h2
    have h3 := (Finset.card_image_le (s := S) (f := fun z : ℤ => (z : ZMod n)))
    omega
  refine ⟨x + y, fun t i hti => hx ?_⟩
  simp only [castAt] at hti
  exact Finset.mem_image.mpr ⟨_, h t i, add_right_cancel hti⟩

/-- The ring execution of a line run placed on the ring (`fsRun_castAt`). -/
def ringExec {n : ℕ} (A : Algo2 Col) (y : ZMod n) (pol : ℕ → Config ℤ Col 2 → Fin 2 → ℤ)
    (hpol : ∀ t c i, pol t c i = 1 ∨ pol t c i = -1) (P : Config ℤ Col 2) :
    AExec A (castAt n y P) :=
  fsExec A (fun t _ => pol t (fsRun A pol P t)) (castAt n y P) (by norm_num)
    (fun t _ i => hpol t _ i)

lemma ringExec_conf {n W : ℕ} (hn : W + 2 < n) (y : ZMod n)
    (pol : ℕ → Config ℤ Col 2 → Fin 2 → ℤ) (hpol : ∀ t c i, pol t c i = 1 ∨ pol t c i = -1)
    (P : Config ℤ Col 2) (hs : ∀ t, Spread W (fsRun A pol P t)) (t : ℕ) :
    (ringExec A y pol hpol P).conf t = castAt n y (fsRun A pol P t) :=
  fsRun_castAt hn y pol P hs t

/-- **Lemma 1 for two robots that do not see each other**, on the line: from robots at distance
`3 ≤ |e|`, the territory policy confines them to four nodes, at distance at most `|e| + 2`. -/
lemma isolated_pair (hA : WellDefined2 A) (P : Config ℤ Col 2) (b : Fin 2 → ℤ) (hb0 : b 0 = 0)
    (hbP : ∀ i, (P i).1 = b i) (he : 3 ≤ (b 1).natAbs) :
    (∀ t, Spread ((b 1).natAbs + 2) (fsRun A (terrPol 0 b (away b)) P t)) ∧
      ∀ t i, (fsRun A (terrPol 0 b (away b)) P t i).1 ∈
        ({0, away b 0, b 1, b 1 + away b 1} : Finset ℤ) := by
  have hb3 : 3 ≤ (b 1 - b 0).natAbs := by rw [hb0]; simpa using he
  have hinv := terr_invariant hA 0 (away_range b) P (fun i => hbP i) (away_sep hb3)
  have ha0 := away_range b 0
  have ha1 := away_range b 1
  refine ⟨fun t => spread_two ?_, fun t i => ?_⟩
  · have h0 := hinv t 0
    have h1 := hinv t 1
    simp only [Nat.zero_add] at h0 h1
    omega
  · have h := hinv t i
    simp only [Nat.zero_add] at h
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
      rcases h with h | h <;> rw [h] <;> simp [hb0]

/-- **Two robots that do not see each other do not explore** (Lemma 1, Lemma 2): on a ring of
more than `|e| + 4` nodes, the territory policy confines them to four nodes. -/
lemma disc_fail (hA : WellDefined2 A) {n : ℕ} (hn : 5 ≤ n) (y : ZMod n) (P : Config ℤ Col 2)
    (hP0 : (P 0).1 = 0) (he3 : 3 ≤ ((P 1).1).natAbs) (hen : ((P 1).1).natAbs + 4 < n) :
    ¬ SolvesA A (castAt n y P) ExploresTermA := by
  intro hsolve
  obtain ⟨hsp, hset⟩ := isolated_pair hA P (fun i => (P i).1) hP0 (fun _ => rfl) he3
  have hring := ringExec_conf (A := A) (n := n) (W := ((P 1).1).natAbs + 2) (by omega) y _
    (terrPol_range 0 (away_range _)) P hsp
  obtain ⟨x, hx⟩ := castAt_unvisited_set (k := 2) (n := n) _
    (lt_of_le_of_lt Finset.card_le_four (by omega)) y _ hset
  exact not_term_of_unvisited (fun t i => by rw [hring t]; exact hx t i) (hsolve _)

/-- Theorem 3, the robots lose sight of each other at `T`: Lemma 1 from `T` on. -/
lemma t3_disc (hA : WellDefined2 A) (P : Config ℤ Col 2) (T : ℕ)
    (hpre : ∀ t ≤ T, ((fsRun A allOne P t 1).1 - (fsRun A allOne P t 0).1).natAbs ≤ 4)
    (hbd : ∀ t ≤ T, ∀ i, ((fsRun A allOne P t i).1).natAbs ≤ T + 2)
    (hD : 3 ≤ ((fsRun A allOne P T 1).1 - (fsRun A allOne P T 0).1).natAbs) :
    ∃ N, ∀ n, N ≤ n → ∀ y : ZMod n, ¬ SolvesA A (castAt n y P) ExploresTermA := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ℤ, ∀ i, b i = (fsRun A allOne P T i).1 := ⟨_, fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = away b := ⟨_, rfl⟩
  have hτr : ∀ i, τ i = 1 ∨ τ i = -1 := by rw [hτ]; exact away_range b
  have hb3 : 3 ≤ (b 1 - b 0).natAbs := by rw [hb, hb]; exact hD
  have hD4 : (b 1 - b 0).natAbs ≤ 4 := by rw [hb, hb]; exact hpre T le_rfl
  have hsep : ∀ δ₀ δ₁ : ℤ, (δ₀ = 0 ∨ δ₀ = τ 0) → (δ₁ = 0 ∨ δ₁ = τ 1) →
      3 ≤ (b 1 + δ₁ - (b 0 + δ₀)).natAbs := by rw [hτ]; exact away_sep hb3
  have hag := terr_agree (A := A) T b τ P
  have hinv := terr_invariant hA T hτr P (fun i => by rw [hag T le_rfl, hb]) hsep
  have hτ0 := hτr 0
  have hτ1 := hτr 1
  have hspread : ∀ t, Spread 6 (fsRun A (terrPol T b τ) P t) := by
    intro t
    apply spread_two
    by_cases ht : t ≤ T
    · rw [hag t ht]; have := hpre t ht; omega
    · have h0 := hinv (t - T) 0
      have h1 := hinv (t - T) 1
      rw [Nat.add_sub_cancel' (by omega)] at h0 h1
      omega
  have hpos : ∀ t i, ((fsRun A (terrPol T b τ) P t i).1).natAbs ≤ T + 3 := by
    intro t i
    by_cases ht : t ≤ T
    · rw [hag t ht]; have := hbd t ht i; omega
    · have h0 := hinv (t - T) i
      rw [Nat.add_sub_cancel' (by omega)] at h0
      have h1 := hτr i
      have h2 := hbd T le_rfl i
      rw [← hb] at h2
      omega
  refine ⟨2 * (T + 3) + 3, fun n hn y hsolve => ?_⟩
  have hring := ringExec_conf (A := A) (n := n) (W := 6) (by omega) y (terrPol T b τ)
    (terrPol_range T hτr) P hspread
  obtain ⟨x, hx⟩ := castAt_unvisited (k := 2) (W' := T + 3) (n := n) (by omega) y _ hpos
  exact not_term_of_unvisited (fun t i => by rw [hring t]; exact hx t i) (hsolve _)

lemma allOne_range {k : ℕ} (t : ℕ) (c : Config ℤ Col k) (i : Fin k) :
    (allOne : ℕ → Config ℤ Col k → Fin k → ℤ) t c i = 1 ∨
      (allOne : ℕ → Config ℤ Col k → Fin k → ℤ) t c i = -1 := Or.inl rfl

/-- Theorem 3, the robots see each other until they terminate at `T`. -/
lemma t3_stop (P : Config ℤ Col 2) (T : ℕ)
    (hpre : ∀ t ≤ T, ((fsRun A allOne P t 1).1 - (fsRun A allOne P t 0).1).natAbs ≤ 2)
    (hbd : ∀ t ≤ T, ∀ i, ((fsRun A allOne P t i).1).natAbs ≤ T + 2)
    (hnoen : NoEnabled2 A (fsRun A allOne P T)) :
    ∃ N, ∀ n, N ≤ n → ∀ y : ZMod n, ¬ SolvesA A (castAt n y P) ExploresTermA := by
  have hstat := run_static (A := A) allOne P hnoen
  have hlate : ∀ t, T ≤ t → fsRun A allOne P t = fsRun A allOne P T := by
    intro t ht
    have := hstat (t - T)
    rwa [Nat.add_sub_cancel' ht] at this
  have hspread : ∀ t, Spread 2 (fsRun A allOne P t) := by
    intro t
    apply spread_two
    rcases Nat.lt_or_ge t T with h | h
    · exact hpre t h.le
    · rw [hlate t h]; exact hpre T le_rfl
  have hpos : ∀ t i, ((fsRun A allOne P t i).1).natAbs ≤ T + 2 := by
    intro t i
    rcases Nat.lt_or_ge t T with h | h
    · exact hbd t h.le i
    · rw [hlate t h]; exact hbd T le_rfl i
  refine ⟨2 * (T + 2) + 2, fun n hn y hsolve => ?_⟩
  have hring := ringExec_conf (A := A) (n := n) (W := 2) (by omega) y allOne allOne_range P
    hspread
  obtain ⟨x, hx⟩ := castAt_unvisited (k := 2) (W' := T + 2) (n := n) (by omega) y _ hpos
  exact not_term_of_unvisited (fun t i => by rw [hring t]; exact hx t i) (hsolve _)

/-- Theorem 3, the robots see each other and are enabled for ever: they never terminate. -/
lemma t3_forever (P : Config ℤ Col 2)
    (h : ∀ t, ((fsRun A allOne P t 1).1 - (fsRun A allOne P t 0).1).natAbs ≤ 2 ∧
      ¬ NoEnabled2 A (fsRun A allOne P t)) {n : ℕ} (hn : 5 ≤ n) (y : ZMod n) :
    ¬ SolvesA A (castAt n y P) ExploresTermA := by
  intro hsolve
  have hspread : ∀ t, Spread 2 (fsRun A allOne P t) := fun t => spread_two (h t).1
  have hring := ringExec_conf (A := A) (n := n) (W := 2) (by omega) y allOne allOne_range P
    hspread
  obtain ⟨-, t₀, ht₀⟩ := hsolve (ringExec A y allOne allOne_range P)
  have h1 := (ht₀ t₀ le_rfl).1
  rw [hring t₀, noEnabled2_castAt (W := 2) (by omega) y (hspread t₀)] at h1
  exact (h t₀).2 h1

/-- **Theorem 3** (p. 7) for a start that is a pattern of the line in which the two robots see
each other: for every well-defined algorithm, every large enough ring has an FSYNC execution
from the pattern that does not explore and terminate. -/
theorem theorem3_line (hA : WellDefined2 A) (P : Config ℤ Col 2)
    (hP : ∀ i, ((P i).1).natAbs ≤ 2) (hc : ((P 1).1 - (P 0).1).natAbs ≤ 2) :
    ∃ N, ∀ n, N ≤ n → ∀ y : ZMod n, ¬ SolvesA A (castAt n y P) ExploresTermA := by
  classical
  have hstep : ∀ t i, ((fsRun A allOne P (t + 1) i).1 - (fsRun A allOne P t i).1).natAbs ≤ 1 :=
    run_step allOne P
  by_cases hex : ∃ t, 2 < ((fsRun A allOne P t 1).1 - (fsRun A allOne P t 0).1).natAbs ∨
      NoEnabled2 A (fsRun A allOne P t)
  · have hmin : ∀ t < Nat.find hex,
        ((fsRun A allOne P t 1).1 - (fsRun A allOne P t 0).1).natAbs ≤ 2 ∧
          ¬ NoEnabled2 A (fsRun A allOne P t) := by
      intro t ht
      have := Nat.find_min hex ht
      push Not at this
      exact ⟨this.1, this.2⟩
    have hbd : ∀ t ≤ Nat.find hex, ∀ i,
        ((fsRun A allOne P t i).1).natAbs ≤ Nat.find hex + 2 := by
      intro t ht i
      have h1 := run_bound (A := A) allOne P t i
      have h2 := hP i
      omega
    by_cases hdisc : 2 < ((fsRun A allOne P (Nat.find hex) 1).1 -
        (fsRun A allOne P (Nat.find hex) 0).1).natAbs
    · have hT0 : Nat.find hex ≠ 0 := by
        intro h0
        rw [h0] at hdisc
        simp only [fsRun] at hdisc
        omega
      refine t3_disc hA P (Nat.find hex) (fun t ht => ?_) hbd (by omega)
      rcases Nat.lt_or_ge t (Nat.find hex) with h | h
      · have := (hmin t h).1; omega
      · obtain rfl : t = Nat.find hex := le_antisymm ht h
        obtain ⟨T', hT'⟩ : ∃ T', Nat.find hex = T' + 1 := ⟨Nat.find hex - 1, by omega⟩
        have h1 := (hmin T' (by omega)).1
        have h2 := hstep T' 0
        have h3 := hstep T' 1
        rw [hT']
        omega
    · have hnoen : NoEnabled2 A (fsRun A allOne P (Nat.find hex)) := by
        rcases Nat.find_spec hex with h | h
        · exact absurd h hdisc
        · exact h
      refine t3_stop P (Nat.find hex) (fun t ht => ?_) hbd hnoen
      rcases Nat.lt_or_ge t (Nat.find hex) with h | h
      · exact (hmin t h).1
      · obtain rfl : t = Nat.find hex := le_antisymm ht h
        omega
  · push Not at hex
    exact ⟨5, fun n hn y => t3_forever P (fun t => ⟨(hex t).1, (hex t).2⟩) hn y⟩

/-- The offset of the second robot of a pair that sees itself: `0, 1, -1, 2, -2`. -/
def offset5 : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

/-- The pattern of a pair of robots that see each other, on the line. -/
def pat5 {c : ℕ} (s : Fin c × Fin c × Fin 5) : Config ℤ (Fin c) 2 :=
  ![((0 : ℤ), s.1), (offset5 s.2.2, s.2.1)]

/-- **Two robots do not explore and terminate** (Theorem 3), for every well-defined rule table
over `c` colours and every choice of start `start n` per ring: some ring of at least five nodes
has an FSYNC (hence ASYNC) execution that is not a terminating exploration.

The proof is Theorem 3 for the finitely many patterns of a pair that sees itself
(`theorem3_line`) and Lemma 1 for a pair that does not (`disc_fail`). -/
theorem two_robots_not_term {c : ℕ} (A : Algo2 (Fin c)) (hA : WellDefined2 A)
    (start : ∀ n, Config (ZMod n) (Fin c) 2) :
    ∃ n, 5 ≤ n ∧ ¬ SolvesA A (start n) ExploresTermA := by
  classical
  have h3 : ∀ s : Fin c × Fin c × Fin 5, ∃ N : ℕ, ∀ n, N ≤ n → ∀ y : ZMod n,
      ¬ SolvesA A (castAt n y (pat5 s)) ExploresTermA := by
    rintro ⟨a, b, j⟩
    refine theorem3_line hA (pat5 (a, b, j)) (fun i => ?_) ?_
    · fin_cases i <;> fin_cases j <;> simp [pat5, offset5]
    · fin_cases j <;> simp [pat5, offset5]
  choose N hN using h3
  refine ⟨max 13 (Finset.univ.sup N), by omega, fun hsolve => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = max 13 (Finset.univ.sup N) := ⟨_, rfl⟩
  rw [← hn] at hsolve
  have hn13 : 13 ≤ n := by rw [hn]; exact le_max_left _ _
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ((start n 1).1 - (start n 0).1).val := ⟨_, rfl⟩
  have hvn : v < n := by rw [hv]; exact ZMod.val_lt _
  have hv' : (start n 1).1 - (start n 0).1 = (v : ZMod n) := by
    rw [hv, ZMod.natCast_zmod_val]
  have hlift : ∀ e : ℤ, ((e : ZMod n) = (v : ZMod n)) →
      start n = castAt n (start n 0).1 ![((0 : ℤ), (start n 0).2), (e, (start n 1).2)] := by
    intro e he
    funext i
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp [castAt]
    · refine Prod.ext ?_ (by simp [castAt])
      simp only [castAt, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.head_cons]
      rw [he, ← hv']; ring
  by_cases hconn : v ≤ 2 ∨ n - 2 ≤ v
  · obtain ⟨j, hj⟩ : ∃ j : Fin 5, ((offset5 j : ℤ) : ZMod n) = (v : ZMod n) := by
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = n - 1 ∨ v = n - 2 by omega) with
        h | h | h | h | h <;> rw [h]
      · exact ⟨0, by simp [offset5]⟩
      · exact ⟨1, by simp [offset5]⟩
      · exact ⟨3, by simp [offset5]⟩
      · refine ⟨2, ?_⟩
        simp only [offset5]
        push_cast [show 1 ≤ n by omega]
        simp
      · refine ⟨4, ?_⟩
        simp only [offset5]
        push_cast [show 2 ≤ n by omega]
        simp
    have hle : N ((start n 0).2, (start n 1).2, j) ≤ n := by
      rw [hn]
      exact le_trans (Finset.le_sup (f := N) (Finset.mem_univ _)) (le_max_right _ _)
    apply hN ((start n 0).2, (start n 1).2, j) n hle (start n 0).1
    rw [hlift _ hj] at hsolve
    exact hsolve
  · push Not at hconn
    by_cases hhalf : v ≤ n / 2
    · rw [hlift (v : ℤ) (by simp)] at hsolve
      exact disc_fail hA (by omega) _ _ rfl (by simp; omega) (by simp; omega) hsolve
    · rw [hlift ((v : ℤ) - n) (by simp)] at hsolve
      exact disc_fail hA (by omega) _ _ rfl (by simp; omega) (by simp; omega) hsolve

end Theorem3

/-! ## Two robots of one colour cannot explore perpetually (Lemma 3) -/

section Lemma3

variable {Col : Type u} {A : Algo2 Col}

/-- **Two robots that do not see each other do not explore perpetually** (Lemma 2). -/
lemma disc_fail_perp (hA : WellDefined2 A) {n : ℕ} (hn : 5 ≤ n) (y : ZMod n)
    (P : Config ℤ Col 2) (hP0 : (P 0).1 = 0) (he3 : 3 ≤ ((P 1).1).natAbs)
    (hen : ((P 1).1).natAbs + 4 < n) : ¬ SolvesA A (castAt n y P) ExploresPerpA := by
  intro hsolve
  obtain ⟨hsp, hset⟩ := isolated_pair hA P (fun i => (P i).1) hP0 (fun _ => rfl) he3
  have hring := ringExec_conf (A := A) (n := n) (W := ((P 1).1).natAbs + 2) (by omega) y _
    (terrPol_range 0 (away_range _)) P hsp
  obtain ⟨x, hx⟩ := castAt_unvisited_set (k := 2) (n := n) _
    (lt_of_le_of_lt Finset.card_le_four (by omega)) y _ hset
  exact not_perp_of_unvisited (fun t i => by rw [hring t]; exact hx t i) (hsolve _)

/-- Two robots of one colour, placed symmetrically about `σ / 2`: the configuration is invariant
under the reflection `y ↦ σ - y`. -/
lemma occ_refl (c : Config ℤ Col 2) {σ : ℤ} (hσ : (c 0).1 + (c 1).1 = σ)
    (hcol : (c 0).2 = (c 1).2) (y : ℤ) : occ c (σ - y) = occ c y := by
  simp only [occ, Fin.sum_univ_two]
  rw [hcol]
  have e0 : ((c 0).1 = σ - y) ↔ (c 1).1 = y := by constructor <;> intro <;> omega
  have e1 : ((c 1).1 = σ - y) ↔ (c 0).1 = y := by constructor <;> intro <;> omega
  simp only [e0, e1, hcol]
  exact add_comm _ _

/-- **The two robots have mirrored views** (proof of Lemma 3: "two robots have the same view"):
the forward view of robot `0` is the backward view of robot `1`. -/
lemma mirror_view (c : Config ℤ Col 2) {σ : ℤ} (hσ : (c 0).1 + (c 1).1 = σ)
    (hcol : (c 0).2 = (c 1).2) : view2 c 0 .fwd = view2 c 1 .bwd := by
  have h := occ_refl c hσ hcol
  simp only [view2, left2, right2, leftNode, rightNode]
  rw [← h ((c 0).1 - 2), ← h ((c 0).1 - 1), ← h (c 0).1, ← h ((c 0).1 + 1), ← h ((c 0).1 + 2),
    hcol]
  have e : σ - (c 0).1 = (c 1).1 := by omega
  congr 1 <;> congr 1 <;> omega

/-- **Mirrored moves**: when the scheduler resolves `← ∨ →` in opposite directions, the two
robots of one colour keep their axis of symmetry and their common colour. -/
lemma mirror_step (hA : WellDefined2 A) (c : Config ℤ Col 2) {σ : ℤ}
    (hσ : (c 0).1 + (c 1).1 = σ) (hcol : (c 0).2 = (c 1).2) (d : ℤ) (hd : d = 1 ∨ d = -1) :
    (newPos2 A c 0 d).1 + (newPos2 A c 1 (-d)).1 = σ ∧
      (newPos2 A c 0 d).2 = (newPos2 A c 1 (-d)).2 := by
  have hv := mirror_view c hσ hcol
  cases h : A (view2 c 0 .fwd) with
  | none =>
    rw [disabled_of hA (o := .fwd) h d, disabled_of hA (o := .bwd) (hv ▸ h) (-d)]
    exact ⟨hσ, hcol⟩
  | some a =>
    obtain ⟨col, mv⟩ := a
    rw [newPos2_of_rule hA h d, newPos2_of_rule hA (o := .bwd) (hv ▸ h) (-d)]
    refine ⟨?_, rfl⟩
    cases mv <;> simp only [target, leftNode, rightNode] <;> (try split_ifs) <;> omega

/-- The direction of robot `0` under the symmetric scheduler: `+1` while the robots see each
other; once they do not, away from the other robot at distance `3` or `4`, towards it at
distance `5` or `6` (Lemma 1). -/
def symDir (c : Config ℤ Col 2) : ℤ :=
  if ((c 1).1 - (c 0).1).natAbs ≤ 2 then 1
  else if ((c 1).1 - (c 0).1).natAbs ≤ 4 then (if (c 0).1 < (c 1).1 then -1 else 1)
  else (if (c 0).1 < (c 1).1 then 1 else -1)

/-- **The symmetric scheduler** of Lemma 3: robot `1` is sent in the direction opposite to
robot `0`. -/
def symPol : ℕ → Config ℤ Col 2 → Fin 2 → ℤ := fun _ c i => if i = 0 then symDir c else -symDir c

lemma symDir_range (c : Config ℤ Col 2) : symDir c = 1 ∨ symDir c = -1 := by
  unfold symDir; split_ifs <;> simp

lemma symPol_range (t : ℕ) (c : Config ℤ Col 2) (i : Fin 2) :
    symPol t c i = 1 ∨ symPol t c i = -1 := by
  unfold symPol
  rcases symDir_range c with h | h <;> split_ifs <;> simp [h]

/-- The invariant of the symmetric run: the axis, the common colour, and a distance of at most
six. -/
lemma sym_invariant (hA : WellDefined2 A) (P : Config ℤ Col 2) {σ : ℤ}
    (hσ : (P 0).1 + (P 1).1 = σ) (hcol : (P 0).2 = (P 1).2)
    (hd : ((P 1).1 - (P 0).1).natAbs ≤ 6) (t : ℕ) :
    (fsRun A symPol P t 0).1 + (fsRun A symPol P t 1).1 = σ ∧
      (fsRun A symPol P t 0).2 = (fsRun A symPol P t 1).2 ∧
      ((fsRun A symPol P t 1).1 - (fsRun A symPol P t 0).1).natAbs ≤ 6 := by
  induction t with
  | zero => exact ⟨hσ, hcol, hd⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set c := fsRun A symPol P t with hc
    have hδ := symDir_range c
    have hm := mirror_step hA c h1 h2 (symDir c) hδ
    show (newPos2 A c 0 (symPol t c 0)).1 + (newPos2 A c 1 (symPol t c 1)).1 = σ ∧
      (newPos2 A c 0 (symPol t c 0)).2 = (newPos2 A c 1 (symPol t c 1)).2 ∧
      ((newPos2 A c 1 (symPol t c 1)).1 - (newPos2 A c 0 (symPol t c 0)).1).natAbs ≤ 6
    simp only [symPol, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    refine ⟨hm.1, hm.2, ?_⟩
    have hsum := hm.1
    by_cases hnear : ((c 1).1 - (c 0).1).natAbs ≤ 2
    · rcases newPos2_mem (A := A) c 0 (symDir c) with h | h | h <;> omega
    · have hiso : ∀ j, j ≠ (0 : Fin 2) → (c j).1 ≠ (c 0).1 + 1 ∧ (c j).1 ≠ (c 0).1 - 1 ∧
          (c j).1 ≠ (c 0).1 + 2 ∧ (c j).1 ≠ (c 0).1 - 2 := by
        intro j hj
        obtain rfl : j = 1 := by fin_cases j <;> simp_all
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      have hp0 : (newPos2 A c 0 (symDir c)).1 = (c 0).1 ∨
          (newPos2 A c 0 (symDir c)).1 = (c 0).1 + symDir c := by
        rcases newPos2_isolated hA hiso (by norm_num) (by norm_num) (symDir c) with h | h
        · left; exact h
        · right; rw [h]; rcases hδ with h' | h' <;> rw [h'] <;> simp <;> ring
      have hdir : symDir c = if ((c 1).1 - (c 0).1).natAbs ≤ 4 then
          (if (c 0).1 < (c 1).1 then -1 else 1) else (if (c 0).1 < (c 1).1 then 1 else -1) := by
        unfold symDir; simp [hnear]
      split_ifs at hdir <;> omega

/-- **Lemma 3** (p. 6), on the line: two robots of one colour that see each other, run by the
symmetric scheduler, stay within four nodes of the origin; on a ring of at least `13` nodes
they leave a node unvisited. -/
theorem lemma3_line (hA : WellDefined2 A) (P : Config ℤ Col 2) (hP0 : (P 0).1 = 0)
    (he : ((P 1).1).natAbs ≤ 2) (hcol : (P 0).2 = (P 1).2) {n : ℕ} (hn : 13 ≤ n)
    (y : ZMod n) : ¬ SolvesA A (castAt n y P) ExploresPerpA := by
  intro hsolve
  have hinv := sym_invariant hA P (σ := (P 1).1) (by omega) hcol (by omega)
  have hspread : ∀ t, Spread 6 (fsRun A symPol P t) := fun t => spread_two (hinv t).2.2
  have hpos : ∀ t i, ((fsRun A symPol P t i).1).natAbs ≤ 4 := by
    intro t i
    obtain ⟨h1, -, h3⟩ := hinv t
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;> omega
  have hring := ringExec_conf (A := A) (n := n) (W := 6) (by omega) y symPol symPol_range P
    hspread
  obtain ⟨x, hx⟩ := castAt_unvisited (k := 2) (W' := 4) (n := n) (by omega) y _ hpos
  exact not_perp_of_unvisited (fun t i => by rw [hring t]; exact hx t i) (hsolve _)

/-- **Two robots of one colour do not explore perpetually** (Lemma 3; with one colour every
configuration of two robots is of this kind), for every well-defined rule table over at most one
colour and every start: the ring of thirteen nodes has an FSYNC (hence ASYNC) execution that
leaves a node unvisited. -/
theorem two_robots_one_colour_not_perp {c : ℕ} (hc : c ≤ 1) (A : Algo2 (Fin c))
    (hA : WellDefined2 A) (start : Config (ZMod 13) (Fin c) 2) :
    ¬ SolvesA A start ExploresPerpA := by
  intro hsolve
  have hcol : (start 0).2 = (start 1).2 := by
    have := (start 0).2.2; have := (start 1).2.2
    exact Fin.ext (by omega)
  obtain ⟨v, hv⟩ : ∃ v, v = ((start 1).1 - (start 0).1).val := ⟨_, rfl⟩
  have hvn : v < 13 := by rw [hv]; exact ZMod.val_lt _
  have hv' : (start 1).1 - (start 0).1 = (v : ZMod 13) := by
    rw [hv, ZMod.natCast_zmod_val]
  have hlift : ∀ e : ℤ, ((e : ZMod 13) = (v : ZMod 13)) →
      start = castAt 13 (start 0).1 ![((0 : ℤ), (start 0).2), (e, (start 1).2)] := by
    intro e he
    funext i
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp [castAt]
    · refine Prod.ext ?_ (by simp [castAt])
      simp only [castAt, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.head_cons]
      rw [he, ← hv']; ring
  have hcases : v ≤ 2 ∨ 11 ≤ v ∨ (3 ≤ v ∧ v ≤ 6) ∨ (7 ≤ v ∧ v ≤ 10) := by omega
  rcases hcases with h | h | h | h
  · rw [hlift (v : ℤ) (by simp)] at hsolve
    exact lemma3_line hA _ rfl (by simp; omega) hcol le_rfl _ hsolve
  · rw [hlift ((v : ℤ) - 13) (by simp <;> decide)] at hsolve
    exact lemma3_line hA _ rfl (by simp; omega) hcol le_rfl _ hsolve
  · rw [hlift (v : ℤ) (by simp)] at hsolve
    exact disc_fail_perp hA (by norm_num) _ _ rfl (by simp; omega) (by simp; omega) hsolve
  · rw [hlift ((v : ℤ) - 13) (by simp <;> decide)] at hsolve
    exact disc_fail_perp hA (by norm_num) _ _ rfl (by simp; omega) (by simp; omega) hsolve

end Lemma3

#print axioms one_robot_not_perp
#print axioms one_robot_not_term
#print axioms two_robots_not_term
#print axioms two_robots_one_colour_not_perp

end MobilityMatters.Papers.Nagahama2023Ring
