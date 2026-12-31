module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Hub task #2302 pieces: walks of a step function on `Fin n` with ports in `Fin M`, and the counting form of the random walk ([Aleliunas1979Random]). -/

namespace MobilityMatters.Survey.Rendezvous.Rows.UTSWalk

variable {n M : ℕ}

/-- The node a list of ports leads to, for the step function `st`. -/
def walk (st : Fin n → Fin M → Fin n) : Fin n → List (Fin M) → Fin n
  | u, [] => u
  | u, p :: ℓ => walk st (st u p) ℓ

/-- The walk from `u` along `ℓ` never visits `x` (at any prefix, the empty one included). -/
def Avoids (st : Fin n → Fin M → Fin n) (x u : Fin n) (ℓ : List (Fin M)) : Prop :=
  ∀ j ≤ ℓ.length, walk st u (ℓ.take j) ≠ x

instance (st : Fin n → Fin M → Fin n) (x u : Fin n) : DecidablePred (Avoids st x u) :=
  fun ℓ => by unfold Avoids; infer_instance

/-- The number of port sequences of length `T` whose walk from `u` avoids `x`. -/
def avoidCount (st : Fin n → Fin M → Fin n) (x u : Fin n) (T : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin T → Fin M => Avoids st x u (List.ofFn f))).card

/-- The truncated expected hitting time `∑_{j<t} P_u(τ_x > j)`. -/
def hitSum (st : Fin n → Fin M → Fin n) (x u : Fin n) (t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range t, (avoidCount st x u j : ℚ) / (M : ℚ) ^ j

/-- `st` is the simple random walk of `A` when its ports are uniform on `Fin M`. -/
def IsSRW (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] (st : Fin n → Fin M → Fin n) : Prop :=
  ∀ u w, A.degree u * (Finset.univ.filter (fun p : Fin M => st u p = w)).card =
    if A.Adj u w then M else 0

/-- A code of a port graph on `Fin n` with degrees at most `N`: the degrees and the ports. -/
abbrev Code (n N : ℕ) : Type := (Fin n → Fin (N + 1)) × (Fin n → Fin (N + 1) → Fin n)

/-- The step function of a code: port `p` read as `p mod deg`; a node of degree `0` stays. -/
def stCode {N : ℕ} (c : Code n N) : Fin n → Fin M → Fin n := fun u p =>
  if h : 0 < (c.1 u).val then c.2 u ⟨p.val % (c.1 u).val, (Nat.mod_lt _ h).trans (c.1 u).isLt⟩
  else u

/-- The code is the simple random walk of a connected simple graph. -/
def Good (M : ℕ) {N : ℕ} (c : Code n N) : Prop :=
  ∃ (A : SimpleGraph (Fin n)) (_ : DecidableRel A.Adj), A.Connected ∧ IsSRW A (stCode (M := M) c)

/-- No port sequence of any length `T` avoids `x` when starting at `x` itself: the empty prefix already visits `x`, so `avoidCount st x x T = 0`. -/
theorem avoidCount_self (st : Fin n → Fin M → Fin n) (x : Fin n) (T : ℕ) :
    avoidCount st x x T = 0 := by
  have hnone (f : Fin T → Fin M) : ¬ Avoids st x x (List.ofFn f) := by
    unfold Avoids
    intro h
    simpa [walk] using h 0 (Nat.zero_le _)
  simp [avoidCount, hnone]

private theorem utsAvoids_cons_iff (st : Fin n → Fin M → Fin n) (x u : Fin n)
    (p : Fin M) (ℓ : List (Fin M)) :
    Avoids st x u (p :: ℓ) ↔ u ≠ x ∧ Avoids st x (st u p) ℓ := by
  unfold Avoids
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [walk] using h 0 (Nat.zero_le _)
    · intro j hj
      simpa [List.take, walk] using h (j + 1) (Nat.succ_le_succ hj)
  · rintro ⟨hu, h⟩ j hj
    cases j with
    | zero => simpa [walk] using hu
    | succ j =>
        have hj' : j ≤ ℓ.length := by
          simpa only [List.length_cons, Nat.succ_le_succ_iff] using hj
        simpa [List.take, walk] using h j hj'

/-- First-step decomposition of `avoidCount`. If the start `u` differs from the target `x`, the sequences of length `T + 1` avoiding `x` from `u` are counted by choosing the first port `p` and then an avoiding sequence of length `T` from the node `st u p`. -/
theorem avoidCount_succ (st : Fin n → Fin M → Fin n) (x u : Fin n) (hu : u ≠ x) (T : ℕ) :
    avoidCount st x u (T + 1) = ∑ p : Fin M, avoidCount st x (st u p) T := by
  let tails (p : Fin M) : Finset (Fin T → Fin M) :=
    Finset.univ.filter fun f => Avoids st x (st u p) (List.ofFn f)
  let split (f : Fin (T + 1) → Fin M) : Σ _ : Fin M, Fin T → Fin M :=
    ⟨f 0, fun i => f i.succ⟩
  have hmem (f : Fin (T + 1) → Fin M) :
      f ∈ (Finset.univ.filter (fun g : Fin (T + 1) → Fin M =>
        Avoids st x u (List.ofFn g))) ↔ split f ∈ Finset.univ.sigma tails := by
    simp [split, tails, Finset.mem_sigma, List.ofFn_succ, utsAvoids_cons_iff, hu]
  change (Finset.univ.filter (fun f : Fin (T + 1) → Fin M =>
    Avoids st x u (List.ofFn f))).card = ∑ p : Fin M, (tails p).card
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun f _ => split f) (fun f hf => (hmem f).mp hf) ?_ ?_
  · intro f _ g _ hfg
    have hhead : f 0 = g 0 := congrArg Sigma.fst hfg
    have htail : (fun i : Fin T => f i.succ) = (fun i : Fin T => g i.succ) :=
      congrArg (fun b : Σ _ : Fin M, Fin T → Fin M => b.2) hfg
    funext i
    exact Fin.cases (motive := fun i => f i = g i) hhead (fun j => congrFun htail j) i
  · rintro ⟨p, f⟩ hf
    let g : Fin (T + 1) → Fin M := Fin.cons p f
    have hg : split g = ⟨p, f⟩ := by
      simp [split, g, Fin.cons_zero, Fin.cons_succ]
    refine ⟨g, (hmem g).mpr ?_, hg⟩
    rw [hg]
    exact hf

private theorem utsAvoidCount_le_total (st : Fin n → Fin M → Fin n) (x u : Fin n)
    (L : ℕ) : avoidCount st x u L ≤ M ^ L := by
  unfold avoidCount
  calc
    _ ≤ (Finset.univ : Finset (Fin L → Fin M)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = M ^ L := by simp

private theorem utsAvoidCount_block (st : Fin n → Fin M → Fin n) (x : Fin n)
    (S C B : ℕ) (h : ∀ v, C * avoidCount st x v S ≤ B) (T : ℕ) (u : Fin n) :
    C * avoidCount st x u (T + S) ≤ avoidCount st x u T * B := by
  induction T generalizing u with
  | zero =>
      rw [Nat.zero_add]
      by_cases hu : u = x
      · subst u
        simp [avoidCount_self]
      · have hempty : Avoids st x u [] := by
          unfold Avoids
          intro j hj
          simpa [walk] using hu
        have hzero : avoidCount st x u 0 = 1 := by
          simp [avoidCount, hempty]
        rw [hzero, one_mul]
        exact h u
  | succ T ih =>
      by_cases hu : u = x
      · subst u
        simp [avoidCount_self]
      · rw [Nat.succ_add, avoidCount_succ st x u hu (T + S),
          avoidCount_succ st x u hu T, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_le_sum (fun p _ => ih (st u p))

/-- Amplification of avoidance bounds. Assume that for every start node `u`, at most half of the length-`T` port sequences avoid `x` (`2 * avoidCount st x u T ≤ M ^ T`). Then for any length `L ≥ k * T` and any start `u`, `2 ^ k * avoidCount st x u L ≤ M ^ L`: the avoiding fraction decays at least like `2 ^ (-k)`. Proof by induction on `k`, splitting off a block of length `T`. -/
theorem amplify (st : Fin n → Fin M → Fin n) (x : Fin n) (T : ℕ)
    (h : ∀ u, 2 * avoidCount st x u T ≤ M ^ T) (k L : ℕ) (hL : k * T ≤ L) (u : Fin n) :
    2 ^ k * avoidCount st x u L ≤ M ^ L := by
  induction k generalizing L u with
  | zero =>
      simpa using utsAvoidCount_le_total st x u L
  | succ k ih =>
      have htotal : k * T + T ≤ L := by
        simpa only [Nat.succ_mul] using hL
      have hsum : T + (L - T) = L := by omega
      have hS : k * T ≤ L - T := by omega
      have htail (v : Fin n) : 2 ^ k * avoidCount st x v (L - T) ≤ M ^ (L - T) := by
        apply ih
        exact hS
      have hsplit := utsAvoidCount_block st x (L - T) (2 ^ k) (M ^ (L - T)) htail T u
      rw [hsum] at hsplit
      calc
        2 ^ (k + 1) * avoidCount st x u L =
            2 * (2 ^ k * avoidCount st x u L) := by
          rw [pow_succ]
          ac_rfl
        _ ≤ 2 * (avoidCount st x u T * M ^ (L - T)) :=
          Nat.mul_le_mul_left 2 hsplit
        _ = (2 * avoidCount st x u T) * M ^ (L - T) := by rw [Nat.mul_assoc]
        _ ≤ M ^ T * M ^ (L - T) := Nat.mul_le_mul_right _ (h u)
        _ = M ^ L := by rw [← pow_add, hsum]

end MobilityMatters.Survey.Rendezvous.Rows.UTSWalk
