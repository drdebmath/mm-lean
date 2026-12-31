module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs

@[expose] public section

/-! Supplementary thin-grid case (GR4) of Bramas2026AsyncGrid §4.1: grids of width three (horizontal). -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-!
# Supplementary thin-grid case (GR4) of Bramas2026AsyncGrid §4.1: grids of width three (horizontal)

| Source | Lean name | Status |
|---|---|---|
| Supplement to Bramas2026AsyncGrid §2 p. 3 and §4.1 (GR4: the paper's grids have at least four lines and columns; the generated model also admits 3 × b) | `a1ThinWidth3Horizontal` | PROVED |
| own algorithm (not in the source): rule table | `w3Table`, `w3Rule` | definitions |
| one round of the model = one move of the abstract run | `w3_step_bridge` | PROVED |
| sweep, U-turns, period `8 (b - 1)`, coverage | `w3_up_cycle`, `w3_top`, `w3_dn_cycle`, `w3_bot`, `w3_period`, `w3_cycle` | PROVED |

The paper gives no algorithm for grids with a side of three, so this file gives its own,
for fair atomic rounds (GR-async: `Explores` quantifies over every fair round schedule) and
common chirality (oriented frames with arbitrary rotations), with visibility two and one colour.
The grid has columns `x ∈ {0, 1, 2}` and rows `y < b`. The formation is a line across the strip on
row `y` with a leader above its left end (`w3U0`, the designated start at `y = 0`). Four moves
(middle robot up, leader up, left robot up, right robot up) shift it by one row, so every row
is fully occupied once. At the far wall a four-move U-turn produces the half-turn of the
formation (`w3D0`), which sweeps back and turns again at the near wall into the start; the run is
periodic with period `8 (b - 1)`. In every configuration of the run exactly one robot is enabled,
in exactly one direction, toward a free node (`w3Good`), so the rule is well defined under every
rotation of the frames and fairness makes the run progress (`w3_iterate_reach`).

The rule table `w3Table` (21 rules, cells in the order of `A1W.ball2`, each rule applying in all
four rotations) consists of the exact windows of the moving robots. The four-move steps are
checked by `decide` on representative grids, one for each pair of clipped distances to the two
end walls (`w3Sim`: distance to the near wall clipped at 2, to the far wall at 5), and transferred
to every `b` by translation (`w3Good_shift`, `w3Nxt_shift`). The table, the bridge and the
assembly follow `A1Wide/Defs.lean` and `A1Wide.lean` with this table in place of A1's.
-/

open MobilityMatters.Assemble.GridEgo A1W.Spec in
/-- The rules of the strip algorithm (`R` robot, `E` empty node, `W` no node). -/
def w3Table : List (List A1W.Spec × (ℤ × ℤ)) := [
    ([E, R, E, E, W, R, R, R, W, W, W, W, W], (0, 1)),
    ([W, W, E, E, W, W, R, R, E, W, R, E, W], (0, 1)),
    ([R, W, E, R, W, W, R, E, R, W, W, W, W], (0, 1)),
    ([E, R, E, W, E, E, R, W, W, W, W, W, W], (0, 1)),
    ([W, R, E, E, W, R, R, R, W, E, E, E, W], (0, 1)),
    ([W, R, E, W, R, E, R, W, W, E, E, W, W], (0, 1)),
    ([W, W, R, R, W, W, R, E, E, W, E, E, W], (1, 0)),
    ([W, R, R, R, W, E, R, E, W, E, E, E, W], (1, 0)),
    ([E, W, E, E, W, W, R, R, E, W, R, E, W], (0, 1)),
    ([E, R, E, E, W, R, R, R, W, E, E, E, W], (0, 1)),
    ([W, W, E, E, W, W, R, R, E, W, R, E, E], (0, 1)),
    ([R, W, E, R, W, W, R, E, R, W, E, E, W], (0, 1)),
    ([E, R, E, W, E, E, R, W, W, E, E, W, W], (0, 1)),
    ([W, R, E, E, W, R, R, R, W, E, E, E, E], (0, 1)),
    ([W, R, E, W, R, E, R, W, W, E, E, W, E], (0, 1)),
    ([W, W, R, R, W, W, R, E, E, W, E, E, E], (1, 0)),
    ([W, R, R, R, W, E, R, E, W, E, E, E, E], (1, 0)),
    ([E, W, E, E, W, W, R, R, E, W, R, E, E], (0, 1)),
    ([E, R, E, E, W, R, R, R, W, E, E, E, E], (0, 1)),
    ([R, W, E, R, W, W, R, E, R, W, E, E, E], (0, 1)),
    ([E, R, E, W, E, E, R, W, W, E, E, W, E], (0, 1))]

open MobilityMatters.Assemble.GridEgo in
def w3Hit (w : ℤ × ℤ → A1W.Cell3) (u : ℤ × ℤ) : Bool :=
  w3Table.any fun R => (List.range 4).any fun r =>
    decide (qRot^[r] R.2 = u) && (R.1.zip A1W.ball2).all fun sc => sc.1.ok (w (qRot^[r] sc.2))

/-! ## The table read in the four rotations -/

open MobilityMatters.Assemble.GridEgo in
theorem w3Hit_congr (w w' : ℤ × ℤ → A1W.Cell3) (h : ∀ d, mNorm d ≤ 2 → w d = w' d)
    (u : ℤ × ℤ) : w3Hit w u = w3Hit w' u := by
  have key : ∀ (l : List (A1W.Spec × (ℤ × ℤ))), (∀ sc ∈ l, mNorm sc.2 ≤ 2) → ∀ r : ℕ,
      (l.all fun sc => sc.1.ok (w (qRot^[r] sc.2))) =
        (l.all fun sc => sc.1.ok (w' (qRot^[r] sc.2))) := by
    intro l hl r
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.all_cons]
      rw [h _ (by rw [A1W.mNorm_qRot_iter]; exact hl x (by simp)),
        ih (fun sc hs => hl sc (by simp [hs]))]
  simp only [w3Hit]
  congr 1; funext R; congr 1; funext r
  rw [key _ (fun sc hs => A1W.ball2_mNorm _ (List.of_mem_zip hs).2) r]

open MobilityMatters.Assemble.GridEgo in
theorem w3Hit_qRot (w : ℤ × ℤ → A1W.Cell3) (u : ℤ × ℤ) :
    w3Hit w (qRot u) = w3Hit (fun d => w (qRot d)) u := by
  simp only [w3Hit]
  congr 1; funext R
  have e : ∀ r : ℕ, (decide (qRot^[r] R.2 = u) &&
      (R.1.zip A1W.ball2).all fun sc => sc.1.ok (w (qRot (qRot^[r] sc.2)))) =
      (decide (qRot^[r + 1] R.2 = qRot u) &&
      (R.1.zip A1W.ball2).all fun sc => sc.1.ok (w (qRot^[r + 1] sc.2))) := by
    intro r
    simp only [Function.iterate_succ_apply', A1W.qRot_injective'.eq_iff]
  simp only [e]
  refine (A1W.any_shift (fun r => decide (qRot^[r] R.2 = qRot u) &&
    (R.1.zip A1W.ball2).all fun sc => sc.1.ok (w (qRot^[r] sc.2))) ?_).symm
  rw [show qRot^[4] = id from funext A1W.qRot_four]
  rfl

open MobilityMatters.Assemble.GridEgo in
theorem w3Hit_iter (t : ℕ) (w : ℤ × ℤ → A1W.Cell3) (u : ℤ × ℤ) :
    w3Hit w (qRot^[t] u) = w3Hit (fun d => w (qRot^[t] d)) u := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', w3Hit_qRot, ih]
    simp only [Function.iterate_succ_apply']

open MobilityMatters.Assemble.GridEgo in
def w3Hits (b : ℕ) (C : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  A1W.dirs4.filter fun u => w3Hit (A1W.win 3 b C p) u

open MobilityMatters.Assemble.GridEgo in
def w3Step1 (b : ℕ) (C : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℤ × ℤ :=
  match w3Hits b C p with
  | [u] => p + u
  | _ => p

open MobilityMatters.Assemble.GridEgo in
def w3Nxt (b : ℕ) (C : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := C.image (w3Step1 b C)

open MobilityMatters.Assemble.GridEgo in
abbrev w3Good (b : ℕ) (C : Finset (ℤ × ℤ)) : Prop :=
  C.card = 4 ∧ (∀ p ∈ C, A1W.inG 3 b p) ∧
    ∃ p ∈ C, (∃ u ∈ A1W.dirs4, w3Hits b C p = [u] ∧ A1W.inG 3 b (p + u) ∧ p + u ∉ C) ∧
      ∀ q ∈ C, q ≠ p → w3Hits b C q = []

open MobilityMatters.Assemble.GridEgo in
def w3Shift (y : ℤ) (B : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := B.image (· + (0, y))


/-! ## Translation along the strip -/

open MobilityMatters.Assemble.GridEgo in
theorem w3_mem_shift {y : ℤ} {B : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    z ∈ w3Shift y B ↔ z - (0, y) ∈ B := by
  simp only [w3Shift, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · intro h
    exact ⟨_, h, by simp⟩

open MobilityMatters.Assemble.GridEgo in
theorem w3_shift_shift (a c : ℤ) (B : Finset (ℤ × ℤ)) :
    w3Shift a (w3Shift c B) = w3Shift (c + a) B := by
  simp only [w3Shift, Finset.image_image]
  congr 1
  funext q
  simp only [Function.comp, add_assoc, Prod.mk_add_mk, add_zero]

open MobilityMatters.Assemble.GridEgo in
theorem w3_card_shift (y : ℤ) (B : Finset (ℤ × ℤ)) : (w3Shift y B).card = B.card :=
  Finset.card_image_of_injective _ (add_left_injective _)

open MobilityMatters.Assemble.GridEgo in
/-- Two windows of the strip at the same distances from the two end walls (clipped). -/
def w3Sim (b : ℕ) (y : ℤ) (b' : ℕ) (y' : ℤ) : Prop :=
  0 ≤ y ∧ 0 ≤ y' ∧ (y = y' ∨ (2 ≤ y ∧ 2 ≤ y')) ∧
    ((b : ℤ) - y = (b' : ℤ) - y' ∨ (5 ≤ (b : ℤ) - y ∧ 5 ≤ (b' : ℤ) - y'))

open MobilityMatters.Assemble.GridEgo in
theorem w3Sim_inG {b b' : ℕ} {y y' : ℤ} (h : w3Sim b y b' y') {q : ℤ × ℤ}
    (hq : 0 ≤ q.2 ∧ q.2 ≤ 2) {d : ℤ × ℤ} (hd : d ∈ A1W.ball2) :
    A1W.inG 3 b (q + (0, y) + d) ↔ A1W.inG 3 b' (q + (0, y') + d) := by
  obtain ⟨qx, qy⟩ := q
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at hq
  simp only [A1W.ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [A1W.inG, Prod.mk_add_mk] <;> omega

open MobilityMatters.Assemble.GridEgo in
theorem w3_mem_ball2_of_mNorm {d : ℤ × ℤ} (hd : mNorm d ≤ 2) : d ∈ A1W.ball2 := by
  obtain ⟨x, y⟩ := d
  simp only [mNorm] at hd
  have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hd; decide) | decide

open MobilityMatters.Assemble.GridEgo in
theorem w3_dirs4_ball2 {u : ℤ × ℤ} (hu : u ∈ A1W.dirs4) : u ∈ A1W.ball2 := by
  simp only [A1W.dirs4, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> decide

open MobilityMatters.Assemble.GridEgo in
theorem w3Hits_shift {b b' : ℕ} {y y' : ℤ} (h : w3Sim b y b' y') (B : Finset (ℤ × ℤ))
    {q : ℤ × ℤ} (hq : 0 ≤ q.2 ∧ q.2 ≤ 2) :
    w3Hits b (w3Shift y B) (q + (0, y)) = w3Hits b' (w3Shift y' B) (q + (0, y')) := by
  unfold w3Hits
  refine List.filter_congr (fun u _ => w3Hit_congr _ _ (fun d hd => ?_) u)
  have hd' := w3_mem_ball2_of_mNorm hd
  unfold A1W.win
  have e1 : q + (0, y) + d - (0, y) = q + d := by abel
  have e2 : q + (0, y') + d - (0, y') = q + d := by abel
  simp only [w3_mem_shift, e1, e2, w3Sim_inG h hq hd']

open MobilityMatters.Assemble.GridEgo in
theorem w3Good_shift {b b' : ℕ} {y y' : ℤ} (h : w3Sim b y b' y') {B : Finset (ℤ × ℤ)}
    (hB : ∀ q ∈ B, 0 ≤ q.2 ∧ q.2 ≤ 2) (hg : w3Good b' (w3Shift y' B)) :
    w3Good b (w3Shift y B) := by
  obtain ⟨hc, hin, p', hp', ⟨u, hu4, hh, hpu, hnot⟩, hoth⟩ := hg
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ A1W.ball2 := by decide
  have ez : ∀ z : ℤ × ℤ, z + ((0 : ℤ), (0 : ℤ)) = z := fun z => by ext <;> simp
  have hpt : ∀ q ∈ B, A1W.inG 3 b (q + (0, y)) ↔ A1W.inG 3 b' (q + (0, y')) := by
    intro q hq
    have := w3Sim_inG h (hB q hq) h0
    rwa [ez, ez] at this
  refine ⟨by rw [w3_card_shift, ← w3_card_shift y' B, hc], ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [hpt _ hq]
    exact hin _ (Finset.mem_image_of_mem _ hq)
  · obtain ⟨q, hqB, rfl⟩ := Finset.mem_image.mp hp'
    refine ⟨q + (0, y), Finset.mem_image_of_mem _ hqB, ⟨u, hu4, ?_, ?_, ?_⟩, ?_⟩
    · rw [w3Hits_shift h B (hB q hqB), hh]
    · rw [w3Sim_inG h (hB q hqB) (w3_dirs4_ball2 hu4)]
      exact hpu
    · intro hm
      apply hnot
      rw [w3_mem_shift] at hm ⊢
      have e1 : q + (0, y) + u - (0, y) = q + u := by abel
      have e2 : q + (0, y') + u - (0, y') = q + u := by abel
      rwa [e2, ← e1]
    · intro r hr hne
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
      rw [w3Hits_shift h B (hB _ hs)]
      apply hoth _ (Finset.mem_image_of_mem _ hs)
      intro heq
      apply hne
      have : s = q := by simpa using heq
      rw [this]

open MobilityMatters.Assemble.GridEgo in
theorem w3Nxt_shift {b b' : ℕ} {y y' : ℤ} (h : w3Sim b y b' y') {B : Finset (ℤ × ℤ)}
    (hB : ∀ q ∈ B, 0 ≤ q.2 ∧ q.2 ≤ 2) :
    w3Nxt b (w3Shift y B) = w3Shift (y - y') (w3Nxt b' (w3Shift y' B)) := by
  have key : ∀ q ∈ B, w3Step1 b (w3Shift y B) (q + (0, y)) =
      w3Step1 b' (w3Shift y' B) (q + (0, y')) + (0, y - y') := by
    intro q hq
    unfold w3Step1
    rw [w3Hits_shift h B (hB q hq)]
    generalize w3Hits b' (w3Shift y' B) (q + (0, y')) = L
    rcases L with _ | ⟨u, _ | ⟨v, L⟩⟩ <;> dsimp only <;> ext <;> simp; ring
  simp only [w3Nxt, w3Shift, Finset.image_image]
  apply Finset.image_congr
  intro q hq
  exact key q hq

/-! ## Runs and segments -/

open MobilityMatters.Assemble.GridEgo in
def w3Run (b : ℕ) (C : Finset (ℤ × ℤ)) (n : ℕ) : Finset (ℤ × ℤ) := (w3Nxt b)^[n] C

open MobilityMatters.Assemble.GridEgo in
def w3Reach (b : ℕ) (C : Finset (ℤ × ℤ)) (n : ℕ) (C' : Finset (ℤ × ℤ)) : Prop :=
  (∀ m < n, w3Good b (w3Run b C m)) ∧ w3Run b C n = C'

open MobilityMatters.Assemble.GridEgo in
theorem w3_run_add (b : ℕ) (C : Finset (ℤ × ℤ)) (n m : ℕ) :
    w3Run b C (n + m) = w3Run b (w3Run b C n) m := by
  simp only [w3Run]
  rw [add_comm, Function.iterate_add_apply]

open MobilityMatters.Assemble.GridEgo in
theorem w3Reach_trans {b : ℕ} {C C' C'' : Finset (ℤ × ℤ)} {n m : ℕ}
    (h1 : w3Reach b C n C') (h2 : w3Reach b C' m C'') : w3Reach b C (n + m) C'' := by
  refine ⟨fun k hk => ?_, by rw [w3_run_add, h1.2, h2.2]⟩
  by_cases hkn : k < n
  · exact h1.1 k hkn
  · have e : k = n + (k - n) := by omega
    rw [e, w3_run_add, h1.2]
    exact h2.1 _ (by omega)

open MobilityMatters.Assemble.GridEgo in
theorem w3Reach_zero (b : ℕ) (C : Finset (ℤ × ℤ)) : w3Reach b C 0 C :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

open MobilityMatters.Assemble.GridEgo in
theorem w3Reach_cast {b : ℕ} {C C' : Finset (ℤ × ℤ)} {n n' : ℕ} (h : w3Reach b C n C')
    (e : n = n') : w3Reach b C n' C' := e ▸ h

open MobilityMatters.Assemble.GridEgo in
/-- Four moves from a concrete window, checked on a representative grid. -/
abbrev w3Chk (b : ℕ) (y : ℤ) (B0 B1 B2 B3 B4 : Finset (ℤ × ℤ)) : Prop :=
  (w3Good b (w3Shift y B0) ∧ w3Nxt b (w3Shift y B0) = w3Shift y B1) ∧
  (w3Good b (w3Shift y B1) ∧ w3Nxt b (w3Shift y B1) = w3Shift y B2) ∧
  (w3Good b (w3Shift y B2) ∧ w3Nxt b (w3Shift y B2) = w3Shift y B3) ∧
  (w3Good b (w3Shift y B3) ∧ w3Nxt b (w3Shift y B3) = w3Shift y B4)

open MobilityMatters.Assemble.GridEgo in
/-- Rows of a window. -/
abbrev w3Rows (B : Finset (ℤ × ℤ)) : Prop := ∀ q ∈ B, 0 ≤ q.2 ∧ q.2 ≤ 2

open MobilityMatters.Assemble.GridEgo in
theorem w3_one {b b' : ℕ} {y y' : ℤ} (h : w3Sim b y b' y') {B B' : Finset (ℤ × ℤ)}
    (hB : w3Rows B) (hc : w3Good b' (w3Shift y' B) ∧ w3Nxt b' (w3Shift y' B) = w3Shift y' B') :
    w3Good b (w3Shift y B) ∧ w3Nxt b (w3Shift y B) = w3Shift y B' := by
  refine ⟨w3Good_shift h hB hc.1, ?_⟩
  rw [w3Nxt_shift h hB, hc.2, w3_shift_shift]
  congr 1
  ring

open MobilityMatters.Assemble.GridEgo in
theorem w3_seg {b b' : ℕ} {y y' : ℤ} {B0 B1 B2 B3 B4 : Finset (ℤ × ℤ)}
    (hc : w3Chk b' y' B0 B1 B2 B3 B4) (h : w3Sim b y b' y')
    (r0 : w3Rows B0) (r1 : w3Rows B1) (r2 : w3Rows B2) (r3 : w3Rows B3) :
    w3Reach b (w3Shift y B0) 4 (w3Shift y B4) := by
  obtain ⟨c0, c1, c2, c3⟩ := hc
  obtain ⟨g0, n0⟩ := w3_one h r0 c0
  obtain ⟨g1, n1⟩ := w3_one h r1 c1
  obtain ⟨g2, n2⟩ := w3_one h r2 c2
  obtain ⟨g3, n3⟩ := w3_one h r3 c3
  have e1 : w3Run b (w3Shift y B0) 1 = w3Shift y B1 := n0
  have e2 : w3Run b (w3Shift y B0) 2 = w3Shift y B2 := by
    rw [show 2 = 1 + 1 from rfl, w3_run_add, e1]; exact n1
  have e3 : w3Run b (w3Shift y B0) 3 = w3Shift y B3 := by
    rw [show 3 = 2 + 1 from rfl, w3_run_add, e2]; exact n2
  have e4 : w3Run b (w3Shift y B0) 4 = w3Shift y B4 := by
    rw [show 4 = 3 + 1 from rfl, w3_run_add, e3]; exact n3
  refine ⟨fun m hm => ?_, e4⟩
  interval_cases m
  · exact g0
  · rw [e1]; exact g1
  · rw [e2]; exact g2
  · rw [e3]; exact g3

/-! ## The formation and its four phases -/

open MobilityMatters.Assemble.GridEgo in
/-- Moving up: a line across the strip and a leader above its left end. -/
def w3U0 : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (0, 1)}
open MobilityMatters.Assemble.GridEgo in
def w3U1 : Finset (ℤ × ℤ) := {(0, 0), (1, 1), (2, 0), (0, 1)}
open MobilityMatters.Assemble.GridEgo in
def w3U2 : Finset (ℤ × ℤ) := {(0, 0), (1, 1), (2, 0), (0, 2)}
open MobilityMatters.Assemble.GridEgo in
def w3U3 : Finset (ℤ × ℤ) := {(0, 1), (1, 1), (2, 0), (0, 2)}
open MobilityMatters.Assemble.GridEgo in
def w3U4 : Finset (ℤ × ℤ) := {(0, 1), (1, 1), (2, 1), (0, 2)}
open MobilityMatters.Assemble.GridEgo in
/-- The U-turn at the far wall (window of the last three rows). -/
def w3T1 : Finset (ℤ × ℤ) := {(0, 1), (1, 2), (2, 1), (0, 2)}
open MobilityMatters.Assemble.GridEgo in
def w3T2 : Finset (ℤ × ℤ) := {(0, 1), (1, 2), (2, 2), (0, 2)}
open MobilityMatters.Assemble.GridEgo in
def w3T3 : Finset (ℤ × ℤ) := {(1, 1), (1, 2), (2, 2), (0, 2)}
open MobilityMatters.Assemble.GridEgo in
/-- Moving down: the half-turn of the upward formation. -/
def w3D0 : Finset (ℤ × ℤ) := {(2, 2), (1, 2), (0, 2), (2, 1)}
open MobilityMatters.Assemble.GridEgo in
def w3D1 : Finset (ℤ × ℤ) := {(2, 2), (1, 1), (0, 2), (2, 1)}
open MobilityMatters.Assemble.GridEgo in
def w3D2 : Finset (ℤ × ℤ) := {(2, 2), (1, 1), (0, 2), (2, 0)}
open MobilityMatters.Assemble.GridEgo in
def w3D3 : Finset (ℤ × ℤ) := {(2, 1), (1, 1), (0, 2), (2, 0)}
open MobilityMatters.Assemble.GridEgo in
def w3D4 : Finset (ℤ × ℤ) := {(2, 1), (1, 1), (0, 1), (2, 0)}
open MobilityMatters.Assemble.GridEgo in
/-- The U-turn at the near wall. -/
def w3S1 : Finset (ℤ × ℤ) := {(2, 1), (1, 0), (0, 1), (2, 0)}
open MobilityMatters.Assemble.GridEgo in
def w3S2 : Finset (ℤ × ℤ) := {(2, 1), (1, 0), (0, 0), (2, 0)}
open MobilityMatters.Assemble.GridEgo in
def w3S3 : Finset (ℤ × ℤ) := {(1, 1), (1, 0), (0, 0), (2, 0)}

open MobilityMatters.Assemble.GridEgo in
theorem w3_rows_U : w3Rows w3U0 ∧ w3Rows w3U1 ∧ w3Rows w3U2 ∧ w3Rows w3U3 ∧ w3Rows w3U4 ∧
    w3Rows w3T1 ∧ w3Rows w3T2 ∧ w3Rows w3T3 := by decide

open MobilityMatters.Assemble.GridEgo in
theorem w3_rows_D : w3Rows w3D0 ∧ w3Rows w3D1 ∧ w3Rows w3D2 ∧ w3Rows w3D3 ∧ w3Rows w3D4 ∧
    w3Rows w3S1 ∧ w3Rows w3S2 ∧ w3Rows w3S3 := by decide

open MobilityMatters.Assemble.GridEgo in
theorem w3_U4 : w3U4 = w3Shift 1 w3U0 := by decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_D4 : w3D4 = w3Shift (-1) w3D0 := by decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_U0 : w3Shift 0 w3U0 = w3U0 := by decide

/-! ### Representatives: concrete grids, one per pair of clipped wall distances -/

open MobilityMatters.Assemble.GridEgo in
theorem w3_up_0_3 : w3Chk 3 0 w3U0 w3U1 w3U2 w3U3 w3U4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_up_0_4 : w3Chk 4 0 w3U0 w3U1 w3U2 w3U3 w3U4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_up_0_5 : w3Chk 5 0 w3U0 w3U1 w3U2 w3U3 w3U4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_up_1_3 : w3Chk 4 1 w3U0 w3U1 w3U2 w3U3 w3U4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_up_1_4 : w3Chk 5 1 w3U0 w3U1 w3U2 w3U3 w3U4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_up_1_5 : w3Chk 6 1 w3U0 w3U1 w3U2 w3U3 w3U4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_up_2_3 : w3Chk 5 2 w3U0 w3U1 w3U2 w3U3 w3U4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_up_2_4 : w3Chk 6 2 w3U0 w3U1 w3U2 w3U3 w3U4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_up_2_5 : w3Chk 7 2 w3U0 w3U1 w3U2 w3U3 w3U4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

open MobilityMatters.Assemble.GridEgo in
theorem w3_top_0 : w3Chk 3 0 w3U4 w3T1 w3T2 w3T3 w3D0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_top_1 : w3Chk 4 1 w3U4 w3T1 w3T2 w3T3 w3D0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_top_2 : w3Chk 5 2 w3U4 w3T1 w3T2 w3T3 w3D0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_0_3 : w3Chk 3 0 w3D0 w3D1 w3D2 w3D3 w3D4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_0_4 : w3Chk 4 0 w3D0 w3D1 w3D2 w3D3 w3D4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_0_5 : w3Chk 5 0 w3D0 w3D1 w3D2 w3D3 w3D4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_1_3 : w3Chk 4 1 w3D0 w3D1 w3D2 w3D3 w3D4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_1_4 : w3Chk 5 1 w3D0 w3D1 w3D2 w3D3 w3D4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_1_5 : w3Chk 6 1 w3D0 w3D1 w3D2 w3D3 w3D4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_2_3 : w3Chk 5 2 w3D0 w3D1 w3D2 w3D3 w3D4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_2_4 : w3Chk 6 2 w3D0 w3D1 w3D2 w3D3 w3D4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_2_5 : w3Chk 7 2 w3D0 w3D1 w3D2 w3D3 w3D4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

open MobilityMatters.Assemble.GridEgo in
theorem w3_bot_3 : w3Chk 3 0 w3D4 w3S1 w3S2 w3S3 w3U0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_bot_4 : w3Chk 4 0 w3D4 w3S1 w3S2 w3S3 w3U0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
open MobilityMatters.Assemble.GridEgo in
theorem w3_bot_5 : w3Chk 5 0 w3D4 w3S1 w3S2 w3S3 w3U0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ### The phases on every strip -/

open MobilityMatters.Assemble.GridEgo in
theorem w3_up_cycle (b : ℕ) (y : ℤ) (hy : 0 ≤ y) (hyb : y + 3 ≤ (b : ℤ)) :
    w3Reach b (w3Shift y w3U0) 4 (w3Shift (y + 1) w3U0) := by
  obtain ⟨r0, r1, r2, r3, -⟩ := w3_rows_U
  have e : w3Shift (y + 1) w3U0 = w3Shift y w3U4 := by
    rw [w3_U4, w3_shift_shift, add_comm]
  rw [e]
  rcases (show y = 0 ∨ y = 1 ∨ 2 ≤ y by omega) with h1 | h1 | h1 <;>
  rcases (show (b : ℤ) - y = 3 ∨ (b : ℤ) - y = 4 ∨ 5 ≤ (b : ℤ) - y by omega) with h2 | h2 | h2
  · refine w3_seg w3_up_0_3 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_up_0_4 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_up_0_5 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_up_1_3 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_up_1_4 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_up_1_5 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_up_2_3 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_up_2_4 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_up_2_5 ?_ r0 r1 r2 r3; unfold w3Sim; omega

open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_cycle (b : ℕ) (y : ℤ) (hy : 0 ≤ y) (hyb : y + 3 ≤ (b : ℤ)) :
    w3Reach b (w3Shift y w3D0) 4 (w3Shift (y - 1) w3D0) := by
  obtain ⟨r0, r1, r2, r3, -⟩ := w3_rows_D
  have e : w3Shift (y - 1) w3D0 = w3Shift y w3D4 := by
    rw [w3_D4, w3_shift_shift]
    congr 1
    ring
  rw [e]
  rcases (show y = 0 ∨ y = 1 ∨ 2 ≤ y by omega) with h1 | h1 | h1 <;>
  rcases (show (b : ℤ) - y = 3 ∨ (b : ℤ) - y = 4 ∨ 5 ≤ (b : ℤ) - y by omega) with h2 | h2 | h2
  · refine w3_seg w3_dn_0_3 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_dn_0_4 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_dn_0_5 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_dn_1_3 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_dn_1_4 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_dn_1_5 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_dn_2_3 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_dn_2_4 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_dn_2_5 ?_ r0 r1 r2 r3; unfold w3Sim; omega

open MobilityMatters.Assemble.GridEgo in
theorem w3_top (b : ℕ) (hb : 3 ≤ b) :
    w3Reach b (w3Shift ((b : ℤ) - 2) w3U0) 4 (w3Shift ((b : ℤ) - 3) w3D0) := by
  obtain ⟨-, -, -, -, r0, r1, r2, r3⟩ := w3_rows_U
  have e : w3Shift ((b : ℤ) - 2) w3U0 = w3Shift ((b : ℤ) - 3) w3U4 := by
    rw [w3_U4, w3_shift_shift]
    congr 1
    ring
  rw [e]
  rcases (show (b : ℤ) - 3 = 0 ∨ (b : ℤ) - 3 = 1 ∨ 2 ≤ (b : ℤ) - 3 by omega) with h1 | h1 | h1
  · refine w3_seg w3_top_0 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_top_1 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_top_2 ?_ r0 r1 r2 r3; unfold w3Sim; omega

open MobilityMatters.Assemble.GridEgo in
theorem w3_bot (b : ℕ) (hb : 3 ≤ b) :
    w3Reach b (w3Shift (-1) w3D0) 4 w3U0 := by
  obtain ⟨-, -, -, -, r0, r1, r2, r3⟩ := w3_rows_D
  have e : w3Shift (-1) w3D0 = w3Shift 0 w3D4 := by
    rw [w3_D4, w3_shift_shift]
    rfl
  rw [e, ← w3_U0]
  rcases (show (b : ℤ) = 3 ∨ (b : ℤ) = 4 ∨ 5 ≤ (b : ℤ) by omega) with h2 | h2 | h2
  · refine w3_seg w3_bot_3 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_bot_4 ?_ r0 r1 r2 r3; unfold w3Sim; omega
  · refine w3_seg w3_bot_5 ?_ r0 r1 r2 r3; unfold w3Sim; omega

open MobilityMatters.Assemble.GridEgo in
theorem w3_up_sweep (b : ℕ) (k : ℕ) (hk : k + 2 ≤ b) :
    w3Reach b w3U0 (4 * k) (w3Shift (k : ℤ) w3U0) := by
  induction k with
  | zero => rw [Nat.cast_zero, w3_U0]; exact w3Reach_zero b _
  | succ k ih =>
    have h := w3Reach_trans (ih (by omega)) (w3_up_cycle b k (by positivity) (by omega))
    push_cast
    exact w3Reach_cast h (by ring)

open MobilityMatters.Assemble.GridEgo in
theorem w3_dn_sweep (b : ℕ) (k : ℕ) (hk : k + 2 ≤ b) :
    w3Reach b (w3Shift ((b : ℤ) - 3) w3D0) (4 * k) (w3Shift ((b : ℤ) - 3 - k) w3D0) := by
  induction k with
  | zero => simpa using w3Reach_zero b _
  | succ k ih =>
    have h := w3Reach_trans (ih (by omega))
      (w3_dn_cycle b ((b : ℤ) - 3 - k) (by omega) (by omega))
    have e : (b : ℤ) - 3 - k - 1 = (b : ℤ) - 3 - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h
    exact w3Reach_cast h (by ring)

open MobilityMatters.Assemble.GridEgo in
/-- The period of the run: up, U-turn, down, U-turn. -/
theorem w3_period (b : ℕ) (hb : 3 ≤ b) :
    w3Reach b w3U0 (8 * (b - 1)) w3U0 := by
  have h1 := w3_up_sweep b (b - 2) (by omega)
  have e1 : (((b - 2 : ℕ)) : ℤ) = (b : ℤ) - 2 := by push_cast [Nat.cast_sub (by omega : 2 ≤ b)]; ring
  rw [e1] at h1
  have h2 := w3Reach_trans h1 (w3_top b hb)
  have h3 := w3_dn_sweep b (b - 2) (by omega)
  have e3 : (b : ℤ) - 3 - (((b - 2 : ℕ)) : ℤ) = -1 := by
    push_cast [Nat.cast_sub (by omega : 2 ≤ b)]; ring
  rw [e3] at h3
  have h4 := w3Reach_trans (w3Reach_trans h2 h3) (w3_bot b hb)
  exact w3Reach_cast h4 (by omega)

open MobilityMatters.Assemble.GridEgo in
/-- **The abstract run of the strip algorithm.** Every configuration has a unique enabled
robot, and every node is occupied infinitely often. -/
theorem w3_cycle (b : ℕ) (hb : 3 ≤ b) :
    (∀ n, w3Good b (w3Run b w3U0 n)) ∧
      ∀ v : ℤ × ℤ, A1W.inG 3 b v → ∀ N, ∃ n ≥ N, v ∈ w3Run b w3U0 n := by
  obtain ⟨hgood, hret⟩ := w3_period b hb
  set P := 8 * (b - 1) with hP
  have hPpos : 0 < P := by omega
  have hrep : ∀ q, w3Run b w3U0 (P * q) = w3U0 := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, w3_run_add, ih, hret]
  have hmod : ∀ n, w3Run b w3U0 n = w3Run b w3U0 (n % P) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n P]
    rw [w3_run_add, hrep]
  refine ⟨fun n => by rw [hmod]; exact hgood _ (Nat.mod_lt _ hPpos), ?_⟩
  -- every node is occupied at some time of the first period
  have hcov : ∀ v : ℤ × ℤ, A1W.inG 3 b v → ∃ m, v ∈ w3Run b w3U0 m := by
    rintro ⟨x, y⟩ ⟨hx0, hx3, hy0, hyb⟩
    rcases (show y + 2 ≤ (b : ℤ) ∨ y + 1 = (b : ℤ) by omega) with hy | hy
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat, by omega⟩
      refine ⟨4 * k, ?_⟩
      rw [(w3_up_sweep b k (by omega)).2, w3_mem_shift]
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [w3U0, Prod.ext_iff]
    · refine ⟨4 * (b - 2) + 4, ?_⟩
      have h1 := w3_up_sweep b (b - 2) (by omega)
      have e1 : (((b - 2 : ℕ)) : ℤ) = (b : ℤ) - 2 := by
        push_cast [Nat.cast_sub (by omega : 2 ≤ b)]; ring
      rw [e1] at h1
      rw [(w3Reach_trans h1 (w3_top b hb)).2, w3_mem_shift]
      have ey : y - ((b : ℤ) - 3) = 2 := by omega
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [w3D0, Prod.ext_iff, ey]
  intro v hv N
  obtain ⟨m, hm⟩ := hcov v hv
  refine ⟨m + P * N, by nlinarith, ?_⟩
  rw [hmod, Nat.add_mul_mod_self_left, ← hmod]
  exact hm

/-! ## The rule and the bridge to the egocentric model -/

open MobilityMatters.Assemble.GridEgo Classical in
/-- **The strip rule**: the robot moves in the first local direction in which the table fires. -/
noncomputable def w3Rule : Rule 1 := fun v =>
  (0, match A1W.dirs4.find? (fun d => w3Hit (A1W.viewWin v) d) with
    | some d => .step d
    | none => .stay)

open MobilityMatters.Assemble.GridEgo Classical MobilityMatters.Common MobilityMatters.Graphs in
/-- When exactly one robot is enabled in the abstract run, in one direction toward a node of
the grid, one round of the egocentric system under oriented frames moves that robot one step
in that direction if it is active, and leaves every other robot in place. -/
theorem w3_step_bridge {b : ℕ}
    (c : Configuration (egoSystem 3 b 2 (Fin 1) 4) (Fin 1)) (A : Set (Fin 4))
    (adv : Fin 4 → GFrame) (hor : ∀ i, (adv i).Oriented)
    (k : Fin 4) (u : ℤ × ℤ)
    (hk : w3Hits b (Finset.univ.image fun j => gAx (c j).1.1) (gAx (c k).1.1) = [u])
    (hj : ∀ j, j ≠ k →
      w3Hits b (Finset.univ.image fun j => gAx (c j).1.1) (gAx (c j).1.1) = [])
    (hu : A1W.inG 3 b (gAx (c k).1.1 + u)) (j : Fin 4) :
    gAx (step (egoSystem 3 b 2 (Fin 1) 4)
        { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, w3Rule v) }
        A adv c j).1.1 =
      if j = k ∧ k ∈ A then gAx (c k).1.1 + u else gAx (c j).1.1 := by
  set C := Finset.univ.image fun j => gAx (c j).1.1 with hC
  have hrule : ∀ i (d : ℤ × ℤ),
      w3Hit (A1W.viewWin (egoView 3 b 2 adv (fun j => (c j).1) i)) ((adv i).fwd d) =
        w3Hit (A1W.win 3 b C (gAx (c i).1.1)) d := by
    intro i d
    have hf : ∀ v, (adv i).fwd v = qRot^[(adv i).turns.val] v := by
      intro v
      have h := hor i
      unfold GFrame.Oriented at h
      simp [GFrame.fwd, h]
    rw [hf, w3Hit_iter]
    apply w3Hit_congr
    intro e he
    rw [← hf]
    exact A1W.view_win adv (fun j => (c j).1) i e he
  have hfind : ∀ i, (A1W.dirs4.find? fun d =>
      w3Hit (A1W.viewWin (egoView 3 b 2 adv (fun j => (c j).1) i)) d) =
      if i = k then some ((adv i).fwd u) else none := by
    intro i
    have hb : ∀ d ∈ A1W.dirs4, (adv i).bwd d ∈ A1W.dirs4 := by
      intro d hd
      rw [A1W.mem_dirs4] at hd ⊢
      rw [← GFrame.mNorm_fwd (adv i), GFrame.fwd_bwd, hd]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      have hmem : ∀ v, v ∈ A1W.dirs4 →
          (w3Hit (A1W.win 3 b C (gAx (c i).1.1)) v = true ↔ v = u) := by
        intro v hv
        have := congrArg (v ∈ ·) hk
        simp only [w3Hits, List.mem_filter, List.mem_singleton, eq_iff_iff] at this
        rw [← this]; simp [hv]
      have hu4 : u ∈ A1W.dirs4 := by
        have : u ∈ w3Hits b C (gAx (c i).1.1) := by rw [hk]; simp
        exact (List.mem_filter.1 this).1
      apply A1W.find_unique
      · rw [A1W.mem_dirs4, GFrame.mNorm_fwd, ← A1W.mem_dirs4]; exact hu4
      · intro d hd
        rw [← GFrame.fwd_bwd (adv i) d, hrule, hmem _ (hb d hd)]
        constructor
        · rintro rfl; rfl
        · intro h; rw [(adv i).fwd_injective h]
    · rw [ite_eq_right hik]
      have hnil := hj i hik
      simp only [w3Hits, List.filter_eq_nil_iff] at hnil
      rw [List.find?_eq_none]
      intro d hd
      rw [← GFrame.fwd_bwd (adv i) d, hrule]
      simpa using hnil _ (hb d hd)
  by_cases hjA : j ∈ A
  · simp only [step, ite_eq_left hjA]
    show gAx ((egoSystem 3 b 2 (Fin 1) 4).move adv (fun j => (c j).1) j
      (w3Rule (egoView 3 b 2 adv (fun j => (c j).1) j)).2) = _
    simp only [w3Rule, hfind j]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hjA⟩]
      have hu1 : mNorm u = 1 := by
        have : u ∈ w3Hits b C (gAx (c j).1.1) := by rw [hk]; simp
        exact A1W.mem_dirs4.1 (List.mem_filter.1 this).1
      obtain ⟨w, hw⟩ := A1W.exists_node _ hu
      show gAx ((egoSystem 3 b 2 (Fin 1) 4).move adv (fun j => (c j).1) j
        (.step ((adv j).fwd u))) = _
      exact (congrArg gAx (A1W.ego_move_step' (φ := 2) (C := Fin 1) adv (fun j => (c j).1) j
        u w (by rw [hw]; abel) hu1)).trans hw
    · rw [ite_eq_right hjk, ite_eq_right (fun h => hjk h.1)]
      rfl
  · have hn : ¬ (j = k ∧ k ∈ A) := fun h => hjA (h.1 ▸ h.2)
    simp only [step, hjA, ite_false, hn]

/-! ## Fairness: progress of the unique enabled robot -/

open MobilityMatters.Assemble.GridEgo Classical in
theorem w3_iterate_reach {α ι : Type*} (X : ℕ → α) (σ : ℕ → Set ι)
    (hσ : ∀ r t, ∃ t' ≥ t, r ∈ σ t') (en : α → ι) (f : α → α)
    (hX : ∀ t, X (t + 1) = if en (X t) ∈ σ t then f (X t) else X t) :
    ∀ k T, ∃ t ≥ T, X t = f^[k] (X T) := by
  have one : ∀ t, ∃ t' ≥ t, X t' = f (X t) := by
    intro t
    obtain ⟨t1, ht1, hr⟩ := hσ (en (X t)) t
    have key : ∀ m s, s + m = t1 → t ≤ s → X s = X t → ∃ t' ≥ t, X t' = f (X t) := by
      intro m
      induction m with
      | zero =>
        intro s hs hts hX'
        refine ⟨s + 1, by omega, ?_⟩
        rw [hX s, hX', ite_eq_left (by rw [show s = t1 by omega]; exact hr)]
      | succ m ih =>
        intro s hs hts hX'
        by_cases ha : en (X s) ∈ σ s
        · exact ⟨s + 1, by omega, by rw [hX s, ite_eq_left ha, hX']⟩
        · exact ih (s + 1) (by omega) (by omega) (by rw [hX s, ite_eq_right ha, hX'])
    exact key (t1 - t) t (by omega) le_rfl rfl
  intro k
  induction k with
  | zero => intro T; exact ⟨T, le_rfl, rfl⟩
  | succ k ih =>
    intro T
    obtain ⟨t, ht, hXt⟩ := ih T
    obtain ⟨t', ht', hXt'⟩ := one t
    exact ⟨t', by omega, by rw [hXt', hXt, Function.iterate_succ_apply']⟩

/-! ## Indexed robots -/

open MobilityMatters.Assemble.GridEgo in
/-- The abstract move of the indexed robots. -/
def w3Move (b : ℕ) (P : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ :=
  fun j => w3Step1 b (Finset.univ.image P) (P j)

open MobilityMatters.Assemble.GridEgo in
theorem w3_image_iterate (b : ℕ) (P : Fin 4 → ℤ × ℤ) (n : ℕ) :
    Finset.univ.image ((w3Move b)^[n] P) = w3Run b (Finset.univ.image P) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', w3Run, Function.iterate_succ_apply', ← w3Run, ← ih]
    simp only [w3Nxt, Finset.image_image]
    rfl

open MobilityMatters.Assemble.GridEgo Classical in
/-- The enabled robot of an indexed configuration. -/
noncomputable def w3En (b : ℕ) (P : Fin 4 → ℤ × ℤ) : Fin 4 :=
  if h : ∃ k, w3Hits b (Finset.univ.image P) (P k) ≠ [] then Classical.choose h else 0

open MobilityMatters.Assemble.GridEgo in
theorem w3_injective_of_card {P : Fin 4 → ℤ × ℤ} (h : (Finset.univ.image P).card = 4) :
    Function.Injective P := by
  have h' : (Finset.univ.image P).card = (Finset.univ : Finset (Fin 4)).card := by
    rw [h]; rfl
  have := Finset.card_image_iff.mp h'
  intro i j hij
  exact this (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij

open MobilityMatters.Assemble.GridEgo in
theorem w3_good_indexed (b : ℕ) (P : Fin 4 → ℤ × ℤ) (hg : w3Good b (Finset.univ.image P)) :
    ∃ k u, w3Hits b (Finset.univ.image P) (P k) = [u] ∧
      A1W.inG 3 b (P k + u) ∧ (∀ j, j ≠ k → w3Hits b (Finset.univ.image P) (P j) = []) ∧
      w3En b P = k ∧ ∀ j, w3Move b P j = if j = k then P k + u else P j := by
  obtain ⟨hcard, -, p, hp, ⟨u, -, hu, hin, -⟩, hoth⟩ := hg
  have hinj := w3_injective_of_card hcard
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
  have hj : ∀ j, j ≠ k → w3Hits b (Finset.univ.image P) (P j) = [] := fun j hjk =>
    hoth (P j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (fun h => hjk (hinj h))
  refine ⟨k, u, hu, hin, hj, ?_, ?_⟩
  · have hex : ∃ k', w3Hits b (Finset.univ.image P) (P k') ≠ [] := ⟨k, by rw [hu]; simp⟩
    rw [w3En, dite_eq_left hex]
    by_contra hne
    exact Classical.choose_spec hex (hj _ hne)
  · intro j
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left rfl, w3Move, w3Step1, hu]
    · rw [ite_eq_right hjk, w3Move, w3Step1, hj j hjk]

open MobilityMatters.Assemble.GridEgo in
/-- The designated start: a line across row zero and a leader above its left end. -/
def w3Start (b : ℕ) (hb : 3 ≤ b) : Fin 4 → Fin 3 × Fin b :=
  ![(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩), (2, ⟨0, by omega⟩), (0, ⟨1, by omega⟩)]

open MobilityMatters.Assemble.GridEgo in
theorem w3Start_image (b : ℕ) (hb : 3 ≤ b) :
    (Finset.univ.image fun j => gAx (w3Start b hb j)) = w3U0 := by
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Fin.exists_fin_zero, w3U0, Finset.mem_insert, Finset.mem_singleton]
  simp [w3Start, gAx]
  obtain ⟨x, y⟩ := q
  simp only [Prod.mk.injEq]
  constructor
  · rintro (h | h | h | h | h) <;> omega
  · rintro (h | h | h | h) <;> omega

open MobilityMatters.Assemble.GridEgo MobilityMatters.Common in
/-- Four oblivious one-colour robots perpetually explore every 3 × b strip, b ≥ 3. -/
theorem w3_explores (b : ℕ) (hb : 3 ≤ b) :
    Explores (fun _ => 0) 0 (w3Start b hb) w3Rule := by
  classical
  intro e h0 hfair hor v T
  obtain ⟨hgood, hcov⟩ := w3_cycle b hb
  set P : ℕ → Fin 4 → ℤ × ℤ := fun t j => gAx (e.conf t j).1.1 with hPdef
  have hP0 : Finset.univ.image (P 0) = w3U0 := by
    rw [← w3Start_image b hb]
    simp only [hPdef, h0]
  have hstep : ∀ t m, P t = (w3Move b)^[m] (P 0) →
      P (t + 1) = if w3En b (P t) ∈ e.sched t then w3Move b (P t) else P t := by
    intro t m hm
    have hg : w3Good b (Finset.univ.image (P t)) := by
      rw [hm, w3_image_iterate, hP0]; exact hgood m
    obtain ⟨k, u, hu, hin, hj, hen, hmove⟩ := w3_good_indexed b (P t) hg
    have hb' := w3_step_bridge (e.conf t) (e.sched t) (e.adv t) (hor t) k u hu hj hin
    rw [hen]
    funext j
    have := hb' j
    rw [← e.step_eq t] at this
    change P (t + 1) j = _ at this
    rw [this]
    by_cases hk : k ∈ e.sched t
    · rw [ite_eq_left hk, hmove j]
      by_cases hjk : j = k
      · rw [ite_eq_left ⟨hjk, hk⟩, ite_eq_left hjk]
      · rw [ite_eq_right (fun h => hjk h.1), ite_eq_right hjk]
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.2)]
  have hinv : ∀ t, ∃ m, P t = (w3Move b)^[m] (P 0) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ t ih =>
      obtain ⟨m, hm⟩ := ih
      rw [hstep t m hm]
      split_ifs
      · exact ⟨m + 1, by rw [hm, Function.iterate_succ_apply']⟩
      · exact ⟨m, hm⟩
  have hX : ∀ t, P (t + 1) = if w3En b (P t) ∈ e.sched t then w3Move b (P t) else P t :=
    fun t => hstep t _ (hinv t).choose_spec
  obtain ⟨m, hm⟩ := hinv T
  have hvG : A1W.inG 3 b (gAx v) := by
    simp only [A1W.inG, gAx]
    have := v.1.isLt; have := v.2.isLt
    omega
  obtain ⟨n, hn, hvn⟩ := hcov _ hvG m
  obtain ⟨t, ht, hPt⟩ := w3_iterate_reach P e.sched hfair (w3En b) (w3Move b) hX (n - m) T
  have hPt' : P t = (w3Move b)^[n] (P 0) := by
    rw [hPt, hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hn]
  rw [← hP0, ← w3_image_iterate, ← hPt'] at hvn
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hvn
  exact ⟨t, ht, i, gAx_injective 3 b hi⟩

/-- Four oblivious one-colour robots perpetually explore a 3 × b grid (b ≥ 3). -/
theorem a1ThinWidth3Horizontal (b : ℕ) (hb : 3 ≤ b) :
    ∃ (start : Fin 4 → Fin 3 × Fin b) (rule : Rule 1),
      Explores (fun _ => 0) 0 start rule := by
  exact ⟨w3Start b hb, w3Rule, w3_explores b hb⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
