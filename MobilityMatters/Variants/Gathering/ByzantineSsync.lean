module

public import MobilityMatters.Basic

@[expose] public section

/-!
# Variant `gathering/byzantine-ssync`

Survey: three robots with one Byzantine robot can neither gather nor converge in SSYNC
(`Agmon2006Fault`, Theorem 4.4, p. 73; SIAM J. Comput. 36(1)).

## The model (own, defined in this module)

* Robots `Fin n` in the plane `ℂ`, unlimited visibility, transparent, points, **oblivious**,
  deterministic. An algorithm `Algo` maps the *view* (the multiset of the other robots'
  positions in the robot's own frame, so multiplicities are seen) to a destination in the
  own frame.
* Frames: in each round the adversary chooses for every robot a frame `a ≠ 0` (local
  coordinates `a * (q - p)`, with the robot at the origin). Multiplication by `a ∈ ℂˣ` keeps
  orientation, so there is **common chirality**; no common orientation and no common unit.
* SSYNC: each round the adversary chooses a set of active robots; each correct robot is active
  infinitely often (fairness). A correct active robot moves a fraction `s ∈ [0,1]` along its
  displacement, with `s = 1` or a distance at least `δ > 0` (non-rigid moves). Inactive
  correct robots stay. Robots in `byz` move arbitrarily (Byzantine).
* Gathering: at some round all correct robots are at one point. Convergence: the distances
  between correct robots tend to 0. `Solves` demands gathering from every start, every
  `δ > 0`, every fair execution, every Byzantine set with at most `f` robots.

## Status

| paper statement | Lean name | status |
|---|---|---|
| Thm 4.4 (p. 73): no algorithm gathers in a (3,1)-Byzantine system, SSYNC | `no_gathering_three_one` | PROVED (own symmetry proof, not the paper's; see below) |
| Thm 4.4: nor converges | `no_convergence_three_one` | PROVED (same) |
| non-vacuity: a smaller value where some algorithm meets the goal | `single_robot_solves` | PROVED, but DEGENERATE (`n=1`); the non-degenerate case (`n=3, f=0`) is STATED ONLY |
| Thm 4.1 (non-hyperactive algorithms fail) | — | STATED ONLY (subsumed by the proof below, not formalised separately) |
| Lemma 4.2, Obs. 4.3 (3-diverging, premature stopping) | — | STATED ONLY (not needed by the proof below) |
| Impossibility also for ASYNC | — | STATED ONLY (needs ASYNC model) |
| Lemma 4.5 (FSYNC, hyperactive on the line) | — | STATED ONLY |
| Thms 5.3, 5.10 (FSYNC algorithms, `n ≥ 3f+1`) | — | STATED ONLY (other variant) |

## Proof used (differs from the paper's)

The adversary designates robot 2 Byzantine and keeps robots 0, 1 at distance `‖u‖ > 0`
forever, never needing a stop: it activates robots 0 and 1 alternately (so fairness holds).
When robot 0 is active, the Byzantine robot stands at `2 p₀ - p₁`, diametrically opposite
robot 1; robot 0's view is `{a u, -(a u)}`, the same in the frames `a = 1` and `a = -1`, so
its destination `g` is the same local vector, and the adversary picks the frame to make its
global displacement `±g`. The sign is chosen so that `‖u'‖ ≥ ‖u‖`. Likewise for robot 1.
In FSYNC this fails (both robots would be active at once), consistent with Theorem 5.3.
The model gives the adversary only the half-turn frame `a = -1` (a rotation), so the
result holds even with common chirality and with rigid moves.

Caveat: the paper's robots may also choose their moves from a richer view; here the view is
the multiset of relative positions in the own frame, which is the paper's model.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(a) proof of a generated row through a bridge** (as
`Variants/Gathering/NoMultiplicity.lean` is classed). Catalogue record
`gathering/byzantine-ssync/lower_bound/Agmon2006Fault` (declaration
`Claims.gathering.obligation_lb_Agmon2006Fault_byzantine_ssync_0`). Its user is
`Survey/Gathering/ByzantineBridge.lean`, which transports this module's symmetry adversary
(`stepPair`, `posAt`, `dist_lb`, ...) to the generated plane engine (`byzantine_ssync_question`); that
feeds `FaultContracts.byzantineSsyncScopedQuestion` and the discharge
`obligation_lb_Agmon2006Fault_byzantine_ssync_0_discharged` in `Survey/Gathering/Proofs.lean`.
`Survey/Gathering/Proofs.lean` also imports this module directly. The records
`gathering/crash/result/Agmon2006Fault` and `gathering/byzantine-fsync/result/Agmon2006Fault` are
other variants and are not addressed here.
-/

namespace MobilityMatters.Variants.Gathering.ByzantineSsync

open ComplexConjugate

/-- An oblivious algorithm: view (multiset of others' positions, own frame) to destination. -/
abbrev Algo := Multiset ℂ → ℂ

/-- The view of robot `i` in frame `a`. -/
def view {n : ℕ} (pos : Fin n → ℂ) (a : ℂ) (i : Fin n) : Multiset ℂ :=
  (Finset.univ.erase i).val.map fun j => a * (pos j - pos i)

/-- Displacement of robot `i` in the global frame when it uses frame `a`. -/
noncomputable def disp {n : ℕ} (A : Algo) (pos : Fin n → ℂ) (a : ℂ) (i : Fin n) : ℂ :=
  A (view pos a i) / a

/-- One SSYNC round: correct robots (not in `byz`) obey the algorithm, the adversary's
frames `fr` and the minimal distance `δ`; Byzantine robots are unconstrained. -/
def Step {n : ℕ} (A : Algo) (δ : ℝ) (byz : Finset (Fin n)) (pos pos' : Fin n → ℂ)
    (act : Finset (Fin n)) (fr : Fin n → ℂ) : Prop :=
  ∀ i, i ∉ byz →
    (i ∉ act → pos' i = pos i) ∧
    (i ∈ act → ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      pos' i = pos i + (s : ℂ) * disp A pos (fr i) i ∧
      (s = 1 ∨ δ ≤ s * ‖disp A pos (fr i) i‖))

/-- A fair SSYNC execution. -/
structure Exec {n : ℕ} (A : Algo) (δ : ℝ) (byz : Finset (Fin n)) where
  pos : ℕ → Fin n → ℂ
  act : ℕ → Finset (Fin n)
  fr : ℕ → Fin n → ℂ
  frame_ne : ∀ k i, fr k i ≠ 0
  step : ∀ k, Step A δ byz (pos k) (pos (k + 1)) (act k) (fr k)
  fair : ∀ i, i ∉ byz → ∀ k, ∃ m, k ≤ m ∧ i ∈ act m

/-- Gathering: at some round all correct robots are at one point. -/
def Gathers {n : ℕ} {A : Algo} {δ : ℝ} {byz : Finset (Fin n)} (E : Exec A δ byz) : Prop :=
  ∃ T, ∀ i j, i ∉ byz → j ∉ byz → E.pos T i = E.pos T j

/-- Convergence: the distances between correct robots tend to 0. -/
def Converges {n : ℕ} {A : Algo} {δ : ℝ} {byz : Finset (Fin n)} (E : Exec A δ byz) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T, ∀ t, T ≤ t → ∀ i j, i ∉ byz → j ∉ byz →
    ‖E.pos t i - E.pos t j‖ ≤ ε

/-- `A` gathers `n` robots with at most `f` Byzantine ones. -/
def Solves (n f : ℕ) (A : Algo) : Prop :=
  ∀ byz : Finset (Fin n), byz.card ≤ f → ∀ δ : ℝ, 0 < δ →
    ∀ E : Exec A δ byz, Gathers E

/-- `A` makes the correct robots converge. -/
def SolvesConv (n f : ℕ) (A : Algo) : Prop :=
  ∀ byz : Finset (Fin n), byz.card ≤ f → ∀ δ : ℝ, 0 < δ →
    ∀ E : Exec A δ byz, Converges E

/-! ### The adversary -/

/-- The sign of the frame used in round `k`. -/
noncomputable def sg (A : Algo) (k : ℕ) (s : ℂ × ℂ) : ℂ :=
  let u := s.2 - s.1
  let g := A {u, -u}
  if k % 2 = 0 then (if (u * conj g).re ≤ 0 then 1 else -1)
  else (if 0 ≤ (u * conj g).re then 1 else -1)

/-- The pair of correct positions after round `k`. -/
noncomputable def stepPair (A : Algo) (k : ℕ) (s : ℂ × ℂ) : ℂ × ℂ :=
  let u := s.2 - s.1
  let g := A {u, -u}
  if k % 2 = 0 then (s.1 + g / sg A k s, s.2) else (s.1, s.2 + g / sg A k s)

/-- The pair of correct positions in round `k`. -/
noncomputable def st (A : Algo) (p q : ℂ) : ℕ → ℂ × ℂ
  | 0 => (p, q)
  | k + 1 => stepPair A k (st A p q k)

/-- Position of the Byzantine robot in round `k`: opposite to the partner of the active
correct robot. -/
def byzPos (k : ℕ) (s : ℂ × ℂ) : ℂ :=
  if k % 2 = 0 then 2 * s.1 - s.2 else 2 * s.2 - s.1

noncomputable def posAt (A : Algo) (p q : ℂ) (k : ℕ) : Fin 3 → ℂ :=
  ![(st A p q k).1, (st A p q k).2, byzPos k (st A p q k)]

def actAt (k : ℕ) : Finset (Fin 3) := if k % 2 = 0 then {0, 2} else {1, 2}

lemma sg_sq (A : Algo) (k : ℕ) (s : ℂ × ℂ) : sg A k s = 1 ∨ sg A k s = -1 := by
  unfold sg
  dsimp only
  split_ifs <;> simp

lemma pair_swap (u : ℂ) : ({-u, u} : Multiset ℂ) = {u, -u} := Multiset.pair_comm _ _

/-- Robot sees `{a u, -(a u)}` for `a = ±1`: the same as for `a = 1`. -/
lemma pair_sg (a u : ℂ) (h : a = 1 ∨ a = -1) :
    ({a * u, -(a * u)} : Multiset ℂ) = {u, -u} := by
  rcases h with rfl | rfl
  · simp
  · simpa using pair_swap u

lemma disp_zero (A : Algo) (p q : ℂ) (k : ℕ) (hk : k % 2 = 0) :
    disp A (posAt A p q k) (sg A k (st A p q k)) 0 =
      A {(st A p q k).2 - (st A p q k).1, -((st A p q k).2 - (st A p q k).1)} /
        sg A k (st A p q k) := by
  have hv : view (posAt A p q k) (sg A k (st A p q k)) 0 =
      {sg A k (st A p q k) * ((st A p q k).2 - (st A p q k).1),
        -(sg A k (st A p q k) * ((st A p q k).2 - (st A p q k).1))} := by
    have h0 : (Finset.univ.erase (0 : Fin 3)).val = {1, 2} := by decide
    simp only [view, h0, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      posAt, byzPos, hk, ite_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    congr 2 <;> ring
  rw [disp, hv, pair_sg _ _ (sg_sq A k _)]

lemma disp_one (A : Algo) (p q : ℂ) (k : ℕ) (hk : ¬ k % 2 = 0) :
    disp A (posAt A p q k) (sg A k (st A p q k)) 1 =
      A {(st A p q k).2 - (st A p q k).1, -((st A p q k).2 - (st A p q k).1)} /
        sg A k (st A p q k) := by
  have hv : view (posAt A p q k) (sg A k (st A p q k)) 1 =
      {-(sg A k (st A p q k) * ((st A p q k).2 - (st A p q k).1)),
        sg A k (st A p q k) * ((st A p q k).2 - (st A p q k).1)} := by
    have h0 : (Finset.univ.erase (1 : Fin 3)).val = {0, 2} := by decide
    simp only [view, h0, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      posAt, byzPos, hk, ite_false]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    congr 2 <;> ring
  rw [disp, hv, Multiset.pair_comm, pair_sg _ _ (sg_sq A k _)]

/-- The adversary's execution for any positive `δ`. -/
noncomputable def advExec (A : Algo) (δ : ℝ) (p q : ℂ) : Exec A δ ({2} : Finset (Fin 3)) where
  pos := posAt A p q
  act := actAt
  fr := fun k _ => sg A k (st A p q k)
  frame_ne := by
    intro k i
    rcases sg_sq A k (st A p q k) with h | h <;> rw [h] <;> simp
  step := by
    intro k i hi
    have hi2 : i ≠ 2 := by simpa using hi
    have hpos : posAt A p q (k + 1) = ![(stepPair A k (st A p q k)).1,
        (stepPair A k (st A p q k)).2, byzPos (k + 1) (stepPair A k (st A p q k))] := rfl
    by_cases hk : k % 2 = 0
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
      · refine ⟨fun h => absurd (by simp [actAt, hk]) h, fun _ => ⟨1, by norm_num, le_rfl, ?_, Or.inl rfl⟩⟩
        beta_reduce
        rw [disp_zero A p q k hk, hpos]
        simp [posAt, stepPair, hk]
      · refine ⟨fun _ => ?_, fun h => absurd h (by simp [actAt, hk])⟩
        rw [hpos]
        simp [posAt, stepPair, hk]
      · exact absurd rfl hi2
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
      · refine ⟨fun _ => ?_, fun h => absurd h (by simp [actAt, hk])⟩
        rw [hpos]
        simp [posAt, stepPair, hk]
      · refine ⟨fun h => absurd (by simp [actAt, hk]) h, fun _ => ⟨1, by norm_num, le_rfl, ?_, Or.inl rfl⟩⟩
        beta_reduce
        rw [disp_one A p q k hk, hpos]
        simp [posAt, stepPair, hk]
      · exact absurd rfl hi2
  fair := by
    intro i hi k
    have hi2 : i ≠ 2 := by simpa using hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    · exact ⟨2 * k, by omega, by simp [actAt]⟩
    · exact ⟨2 * k + 1, by omega, by simp [actAt]⟩
    · exact absurd rfl hi2

lemma sg_even (A : Algo) (k : ℕ) (s : ℂ × ℂ) (hk : k % 2 = 0) :
    ((s.2 - s.1) * conj (A {s.2 - s.1, -(s.2 - s.1)} / sg A k s)).re ≤ 0 := by
  unfold sg
  simp only [hk, ite_true]
  split_ifs with h
  · rw [div_one]; exact h
  · simp only [div_neg, div_one, map_neg, mul_neg, Complex.neg_re]
    linarith [not_le.mp h]

lemma sg_odd (A : Algo) (k : ℕ) (s : ℂ × ℂ) (hk : ¬ k % 2 = 0) :
    0 ≤ ((s.2 - s.1) * conj (A {s.2 - s.1, -(s.2 - s.1)} / sg A k s)).re := by
  unfold sg
  simp only [hk, ite_false]
  split_ifs with h
  · rw [div_one]; exact h
  · simp only [div_neg, div_one, map_neg, mul_neg, Complex.neg_re]
    linarith [not_le.mp h]

/-- The distance between the correct robots never decreases. -/
lemma normSq_step (A : Algo) (k : ℕ) (s : ℂ × ℂ) :
    Complex.normSq (s.2 - s.1) ≤
      Complex.normSq ((stepPair A k s).2 - (stepPair A k s).1) := by
  have key : ∀ u d : ℂ, 0 ≤ (u * conj d).re → Complex.normSq u ≤ Complex.normSq (u + d) := by
    intro u d hd
    rw [Complex.normSq_add]
    nlinarith [Complex.normSq_nonneg d]
  by_cases hk : k % 2 = 0
  · have : (stepPair A k s).2 - (stepPair A k s).1 =
        (s.2 - s.1) + (-(A {s.2 - s.1, -(s.2 - s.1)} / sg A k s)) := by
      simp [stepPair, hk]; ring
    rw [this]
    apply key
    have := sg_even A k s hk
    simpa using this
  · have : (stepPair A k s).2 - (stepPair A k s).1 =
        (s.2 - s.1) + (A {s.2 - s.1, -(s.2 - s.1)} / sg A k s) := by
      simp [stepPair, hk]; ring
    rw [this]
    exact key _ _ (sg_odd A k s hk)

lemma st_mono (A : Algo) (p q : ℂ) (k : ℕ) :
    Complex.normSq (q - p) ≤ Complex.normSq ((st A p q k).2 - (st A p q k).1) := by
  induction k with
  | zero => simp [st]
  | succ k ih => exact ih.trans (normSq_step A k _)

lemma dist_lb (A : Algo) (p q : ℂ) (k : ℕ) :
    ‖q - p‖ ≤ ‖(st A p q k).2 - (st A p q k).1‖ := by
  have h := st_mono A p q k
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (q - p), norm_nonneg ((st A p q k).2 - (st A p q k).1)]

/-- **Theorem 4.4** (Agmon–Peleg): three robots, one Byzantine, SSYNC: no algorithm gathers. -/
theorem no_gathering_three_one (A : Algo) : ¬ Solves 3 1 A := by
  intro h
  have hE := h {2} (by simp) 1 one_pos (advExec A 1 0 1)
  obtain ⟨T, hT⟩ := hE
  have h01 := hT 0 1 (by simp) (by simp)
  have hlb := dist_lb A 0 1 T
  have : (advExec A 1 0 1).pos T 1 - (advExec A 1 0 1).pos T 0 = 0 := by
    rw [h01]; ring
  simp only [advExec, posAt] at this hlb
  simp at this
  rw [this] at hlb
  simp at hlb
  linarith

/-- **Theorem 4.4**: nor do they converge. -/
theorem no_convergence_three_one (A : Algo) : ¬ SolvesConv 3 1 A := by
  intro h
  have hE := h {2} (by simp) 1 one_pos (advExec A 1 0 1)
  obtain ⟨T, hT⟩ := hE (1 / 2) (by norm_num)
  have h01 := hT T le_rfl 1 0 (by simp) (by simp)
  have hlb := dist_lb A 0 1 T
  simp only [advExec, posAt] at h01
  simp at hlb h01
  linarith

/-- Non-vacuity (DEGENERATE): with a single robot every algorithm gathers. The
non-degenerate smaller case (`n = 3`, `f = 0`) is not formalised. -/
theorem single_robot_solves (f : ℕ) (A : Algo) : Solves 1 f A := by
  intro byz _ δ _ E
  exact ⟨0, fun i j _ _ => by rw [Subsingleton.elim i j]⟩

end MobilityMatters.Variants.Gathering.ByzantineSsync
