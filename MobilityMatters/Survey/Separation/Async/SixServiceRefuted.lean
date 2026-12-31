module

public import MobilityMatters.Survey.Separation.Async.SixService

@[expose] public section

/-!
# Sixth revision for `separation/async`: `P7_service` is false

Hub task 7104.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own sixth revision** (`Async/RevisedSix.lean`, task 7047),
never the printed one: nothing here says that the paper is wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, P7-b: on a grid that stays the colours are separated in time | `not_P7_service : ¬ P7_service` | REFUTED: the negation is PROVED, no hypothesis |
| ours, Theorem 2 for the sixth revision | `not_P7_main : ¬ P7_main` | REFUTED: the negation is PROVED, no hypothesis |
| one admitted (so fair) run from an idle start that is on the grid at every time and is at no time in the goal | `Service.Drift.bad_run` | PROVED, `n = 6`, three colours, `δ = 1/8` |
| ours: one round leads from a level state to one that is `3/2` lower, with the halves exchanged | `Service.Drift.round` | PROVED |
| ours: rounds that can be repeated give a run for ever | `Service.Drift.forever` | PROVED |
| the same for odd `n`, where one robot leads | | NOT STATED |
| `StartCommits6`, which the same run refutes by program (task 7103) | | NOT STATED here |

**This is stronger than a time bound**: the run is one and the same for all numbers of epochs, and the colours are never
separated.  So `P7_main` fails for this revision in both its parts (`not_P7_main` uses the time bound, `bad_run` gives the
other part).

## Who found it

Task 7103 found the run by program and used it against `StartCommits6`.  New here: all its places are grid places, so it
refutes the service phase too; and the proof in Lean.

## The run

Six robots, colours `2, 0, 1, 1, 0, 2` from left to right, spacing `1`; the robots `2` and `3` lead.  In folded units each
half has a leader at its base, a *near* follower of colour `0` (its row is `3/2` below `Ξ`) and a *far* one of colour `2`
(`7/2` below).  **A level state at the height `Z`**: all robots are at the height `Z`, the leaders less than `1/3` from their
bases but not on them; one far follower, `s`, has an old target `3/2` lower, the other one, `f`, is idle.  One round:

1. The row is level and not equidistant, so rule C leads the leaders home.  Now it is a service under `Ξ = Z`.
2. The leaders signal the near followers, which go to their rows, at `Z - 3/2`; the leaders go home.
3. The leader of `f` signals.  `f` looks; its target is its row, at `Z - 7/2`, with a stop at `Z - 3`.  It is pending.
4. `s` goes on to `Z - 7/10`.  No leader holds a signal for it, so the places are not sound.
5. Both leaders look and break: down and out.  Both are stopped at the height `Z - 3/2`.
6. `s` arrives at `Z - 3/2`, `f` passes this height, the leaders arrive.

All robots are at the height `Z - 3/2`, the leaders are off their bases, and `f` has an old target `3/2` lower: this is a
level state again, with `f` for `s`.  In two rounds every robot completes a cycle.  On a level state no parallel lines
separate the colours (`level_mixed`).

**The start**: the near followers are at `-3/2`, the far ones at `0`, and each leader is a little above the signal point for
its far follower, on the line on which it breaks (`startPt`).  Both leaders look and break, pass their signal points, the far
followers obey the signals that they see there, and all come to the height `-3/2` (`first_level`).

## Why the program fails

`Sound` speaks about places only.  An old target of a follower is not seen, and it makes sound places unsound later.  Then the
leaders break at a height of a follower that others are just reaching, and rule C, which has no memory, takes this for a new
row.  `Service.clean_serves` in `Async/SixService.lean` says that this cannot happen from a clean state, and
`Service.later_frame_serves` that it cannot happen if the start is no frame.

## Tests

The run was replayed for 60 periods on the literal rule (doubles, tolerance `10⁻⁷`) before the proof; the greatest distance of
a leader from its base was `0.3283`.  The start here is a little simpler than the one of task 7103.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace Service

/-! ## The six robots -/

namespace Drift

/-- The colours of the robots from left to right. -/
def C : Fin 6 → Fin 3 := ![2, 0, 1, 1, 0, 2]

/-- The equidistant abscissae. -/
def U : Fin 6 → ℝ := ![-(5 / 2), -(3 / 2), -(1 / 2), 1 / 2, 3 / 2, 5 / 2]

/-- The folded equidistant abscissae. -/
def cen : Fin 6 → ℝ := ![-(1 / 2), -(3 / 2), -(5 / 2), 5 / 2, 3 / 2, 1 / 2]

/-- The cells of the robots. -/
def ix : Fin 6 ≃ Fin 6 := (Equiv.swap 0 2).trans (Equiv.swap 3 5)

theorem cen_ix (j : Fin 6) : cen j = ((ix j : ℕ) : ℝ) - half 6 := by
  have : half 6 = 5 / 2 := by unfold half; norm_num
  rw [this]
  fin_cases j
  · show (-(1 / 2) : ℝ) = ((2 : ℕ) : ℝ) - 5 / 2; norm_num
  · show (-(3 / 2) : ℝ) = ((1 : ℕ) : ℝ) - 5 / 2; norm_num
  · show (-(5 / 2) : ℝ) = ((0 : ℕ) : ℝ) - 5 / 2; norm_num
  · show (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) - 5 / 2; norm_num
  · show (3 / 2 : ℝ) = ((4 : ℕ) : ℝ) - 5 / 2; norm_num
  · show (1 / 2 : ℝ) = ((3 : ℕ) : ℝ) - 5 / 2; norm_num

theorem not_odd : ¬ Odd 6 := by decide

theorem base_iff {b : ℝ} : Base 6 b ↔ b = 5 / 2 ∨ b = -(5 / 2) := by
  have : half 6 = 5 / 2 := by unfold half; norm_num
  rw [base_even not_odd, this]

/-- The leaders. -/
def IsLd (j : Fin 6) : Prop := j = 2 ∨ j = 3

instance : DecidablePred IsLd := fun j => inferInstanceAs (Decidable (j = 2 ∨ j = 3))

theorem base_cen {j : Fin 6} : Base 6 (cen j) ↔ IsLd j := by
  rw [base_iff]
  unfold IsLd
  fin_cases j
  · exact ⟨fun h => absurd h (by show ¬ ((-(1 / 2) : ℝ) = 5 / 2 ∨ (-(1 / 2) : ℝ) = -(5 / 2)); norm_num), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by show ¬ ((-(3 / 2) : ℝ) = 5 / 2 ∨ (-(3 / 2) : ℝ) = -(5 / 2)); norm_num), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => .inl rfl, fun _ => .inr rfl⟩
  · exact ⟨fun _ => .inr rfl, fun _ => .inl rfl⟩
  · exact ⟨fun h => absurd h (by show ¬ ((3 / 2 : ℝ) = 5 / 2 ∨ (3 / 2 : ℝ) = -(5 / 2)); norm_num), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by show ¬ ((1 / 2 : ℝ) = 5 / 2 ∨ (1 / 2 : ℝ) = -(5 / 2)); norm_num), fun h => absurd h (by decide)⟩

/-- **The places are a grid**, in folded units: followers on their columns, leaders less than `1/3` from their bases. -/
structure Cells (x : Fin 6 → ℝ × ℝ) : Prop where
  foll : ∀ j, ¬ IsLd j → (x j).1 = cen j
  lead : ∀ j, IsLd j → |(x j).1 - cen j| < 1 / 3

variable {x : Fin 6 → ℝ × ℝ}

theorem Cells.team (h : Cells x) : Team x C ix := by
  refine ⟨by norm_num, fun j => ?_, ⟨0, 1, by decide⟩, by decide⟩
  by_cases hj : IsLd j
  · refine .inl ⟨?_, ?_⟩
    · rw [← cen_ix]; exact base_cen.2 hj
    · rw [← cen_ix]; exact h.lead j hj
  · refine .inr ⟨?_, ?_⟩
    · rw [← cen_ix]; exact fun hb => hj (base_cen.1 hb)
    · rw [← cen_ix]; exact h.foll j hj

/-- The point of the plane for the folded place `z` of robot `j`. -/
def pl (j : Fin 6) (z : ℝ × ℝ) : P := pt (U j + (z.1 - cen j)) z.2

/-- The places in the plane. -/
def plc (x : Fin 6 → ℝ × ℝ) (j : Fin 6) : P := pl j (x j)

theorem fold_U (j : Fin 6) {o : ℝ} (ho : IsLd j ∧ |o| < 1 / 3 ∨ o = 0) : fold 6 (U j + o) = cen j + o := by
  have n6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  by_cases hj : IsLd j
  · have ho : |o| < 1 / 3 := ho.elim And.right fun e => by rw [e, abs_zero]; norm_num
    obtain ⟨h1, h2⟩ := abs_lt.1 ho
    rcases hj with rfl | rfl
    · show fold 6 (-(1 / 2) + o) = -(5 / 2) + o
      unfold fold
      rw [ite_eq_right not_odd, ite_eq_left (abs_le.2 ⟨by linarith, by linarith⟩), Real.sign_of_neg (by linarith), n6]; ring
    · show fold 6 (1 / 2 + o) = 5 / 2 + o
      unfold fold
      rw [ite_eq_right not_odd, ite_eq_left (abs_le.2 ⟨by linarith, by linarith⟩), Real.sign_of_pos (by linarith), n6]; ring
  · obtain rfl : o = 0 := ho.resolve_left fun h => hj h.1
    rw [add_zero, add_zero]
    have mid : ∀ {u σ : ℝ}, 1 < |u| → |u| < 3 → Real.sign u = σ → fold 6 u = σ * 3 - u := by
      intro u σ h1 h2 h3
      unfold fold
      rw [ite_eq_right not_odd, n6, ite_eq_right (not_le.2 h1), ite_eq_left (by linarith), h3]; ring
    have neg : ∀ {u : ℝ}, 1 < -u → -u < 3 → fold 6 u = -3 - u := by
      intro u h1 h2
      have : |u| = -u := abs_of_neg (by linarith)
      rw [mid (by rw [this]; exact h1) (by rw [this]; exact h2) (Real.sign_of_neg (by linarith))]; ring
    have pos : ∀ {u : ℝ}, 1 < u → u < 3 → fold 6 u = 3 - u := by
      intro u h1 h2
      have : |u| = u := abs_of_pos (by linarith)
      rw [mid (by rw [this]; exact h1) (by rw [this]; exact h2) (Real.sign_of_pos (by linarith))]; ring
    unfold IsLd at hj
    fin_cases j
    · show fold 6 (-(5 / 2)) = -(1 / 2); rw [neg] <;> norm_num
    · show fold 6 (-(3 / 2)) = -(3 / 2); rw [neg] <;> norm_num
    · exact absurd (.inl rfl) hj
    · exact absurd (.inr rfl) hj
    · show fold 6 (3 / 2) = 3 / 2; rw [pos] <;> norm_num
    · show fold 6 (5 / 2) = 1 / 2; rw [pos] <;> norm_num

theorem Cells.shape_eq (h : Cells x) : shape 6 1 0 (plc x) = x := by
  funext j
  refine Prod.ext ?_ ?_
  · show fold 6 ((pt (U j + ((x j).1 - cen j)) (x j).2 0 - 0) / 1) = (x j).1
    rw [pt_zero, sub_zero, div_one, fold_U]
    · ring
    · by_cases hj : IsLd j
      · exact .inl ⟨hj, h.lead j hj⟩
      · right; rw [h.foll j hj, sub_self]
  · show (pt (U j + ((x j).1 - cen j)) (x j).2 1 - 0) / 1 = (x j).2
    rw [pt_one, sub_zero, div_one]

theorem Cells.fcol (h : Cells x) (j : Fin 6) : FCol 6 (ix j) (fold 6 ((plc x j 0 - 0) / 1)) := by
  have e1 : fold 6 ((plc x j 0 - 0) / 1) = (x j).1 := congrArg Prod.fst (congrFun h.shape_eq j)
  rw [e1]
  exact (h.team.cell j).imp (fun ⟨a, b⟩ => ⟨a, wide_of_near b⟩) id

theorem Cells.framed (h : Cells x) : Framed 1 0 (plc x) (plc x) := ⟨one_pos, ix, fun j => ⟨h.fcol j, h.fcol j⟩⟩

theorem Cells.isGrid (h : Cells x) : IsGrid 6 1 0 (Finset.univ.image (plc x)) := by
  refine ⟨one_pos, fun i hi => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (ix.symm ⟨i, hi⟩)), ?_⟩⟩
  have e1 : fold 6 ((plc x (ix.symm ⟨i, hi⟩) 0 - 0) / 1) = (x (ix.symm ⟨i, hi⟩)).1 :=
    congrArg Prod.fst (congrFun h.shape_eq _)
  rw [e1]
  have := h.team.cell (ix.symm ⟨i, hi⟩)
  rwa [Equiv.apply_symm_apply] at this

/-! ## The world, and the states of a run -/

/-- The world with the start `X`. -/
abbrev team (X : Fin 6 → ℝ × ℝ) : ColouredWorld := ⟨6, 3, C, plc X⟩

theorem team_wf {X : Fin 6 → ℝ × ℝ} (h : Cells X) : (team X).WellFormed :=
  ⟨by show 0 < 6; norm_num, fun _ _ e => h.framed.inj (by norm_num) (congrArg (fun q : P => q 0) e), by
    show ∀ i, ∃ j, j ≠ i ∧ C j = C i; decide⟩

/-- The world of the run. -/
abbrev wd {X : Fin 6 → ℝ × ℝ} (h : Cells X) : SepWorld := ⟨team X, team_wf h⟩

/-- The states of the runs, for the least move `1/8`. -/
abbrev St := EState (colouredSystem (axesAt (1 / 8)) 6 3) (Fin 3)

/-- The program as an algorithm. -/
abbrev alg := progAlg (axesAt (1 / 8)) program 6 3 2

/-- The paths of the moves. -/
abbrev ways := colouredPaths (axesAt (1 / 8)) 6 3

/-- One event, with compass frames and a stop at the fraction `m.2`. -/
def go (s : St) (m : Ev 6 P × ℝ) : St := s.run alg ways (stopAdv m.2) m.1

/-- The phase of robot `j` with the pending target `t`. -/
def phaseD (j : Fin 6) : Option (ℝ × ℝ) → Phase (colouredSystem (axesAt (1 / 8)) 6 3)
  | none => .idle
  | some z => .moving (pl j z)

/-- The state with the places `x` and the pending targets `t`, in folded units. -/
def st (x : Fin 6 → ℝ × ℝ) (t : Fin 6 → Option (ℝ × ℝ)) : St :=
  ⟨fun j => ((plc x j, C j), C j), fun j => phaseD j (t j)⟩

/-- The places of a state are a grid. -/
def GridAt (s : St) : Prop := IsGrid 6 1 0 (Finset.univ.image fun i => (s.conf i).1.1)

/-- The events `l` lead from `s` to `s'`, and on the way (without the end) the places are a grid. -/
def Path : List (Ev 6 P × ℝ) → St → St → Prop
  | [], s, s' => s = s'
  | m :: l, s, s' => GridAt s ∧ Path l (go s m) s'

/-- During the events `l` from `s` robot `i` completes a cycle. -/
def Ends : List (Ev 6 P × ℝ) → St → Fin 6 → Prop
  | [], _, _ => False
  | m :: l, s, i => (m.1 = .arrive i ∧ ∃ y, s.phase i = .moving y) ∨ Ends l (go s m) i

theorem path_append : ∀ {l l' : List (Ev 6 P × ℝ)} {s s' s'' : St}, Path l s s' → Path l' s' s'' → Path (l ++ l') s s''
  | [], _, _, _, _, h, h' => by obtain rfl := h; exact h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, path_append h.2 h'⟩

theorem ends_left : ∀ {l l' : List (Ev 6 P × ℝ)} {s : St} {i : Fin 6}, Ends l s i → Ends (l ++ l') s i
  | [], _, _, _, h => h.elim
  | _ :: _, _, _, _, h => h.imp id ends_left

theorem ends_right : ∀ {l l' : List (Ev 6 P × ℝ)} {s s' : St} {i : Fin 6}, Path l s s' → Ends l' s' i → Ends (l ++ l') s i
  | [], _, _, _, _, h, h' => by obtain rfl := h; exact h'
  | _ :: _, _, _, _, _, h, h' => .inr (ends_right h.2 h')

/-- Some events lead from `s` to `s'` on the grid, and the robots of `L` complete a cycle. -/
def Seg (s s' : St) (L : Fin 6 → Prop) : Prop := ∃ l, Path l s s' ∧ ∀ i, L i → Ends l s i

theorem Seg.trans {s s' s'' : St} {L L' M : Fin 6 → Prop} (h : Seg s s' L) (h' : Seg s' s'' L')
    (hM : ∀ i, M i → L i ∨ L' i) : Seg s s'' M := by
  obtain ⟨l, a, b⟩ := h
  obtain ⟨l', a', b'⟩ := h'
  exact ⟨l ++ l', path_append a a', fun i hi => (hM i hi).elim (fun h => ends_left (b i h)) fun h => ends_right a (b' i h)⟩

theorem Seg.next {s s' s'' : St} {L L' : Fin 6 → Prop} (h : Seg s s' L) (h' : Seg s' s'' L') :
    Seg s s'' fun _ => False := h.trans h' fun _ h => h.elim

/-! ## Rounds for ever -/

/-- What is left of a round: the state, and events that lead on the grid to a state of `A`. -/
def Rest (A : St → Prop) : Type := { p : St × List (Ev 6 P × ℝ) // ∃ s', Path p.2 p.1 s' ∧ A s' }

/-- The next event, with the state after it. -/
theorem next_event {A : St → Prop} (round : ∀ s, A s → ∃ s', A s' ∧ Seg s s' fun _ => True) (X : Rest A) :
    ∃ (m : Ev 6 P × ℝ) (X' : Rest A), GridAt X.1.1 ∧ X'.1.1 = go X.1.1 m ∧
      (X.1.2 = m :: X'.1.2 ∨ (X.1.2 = [] ∧ ∀ i, Ends (m :: X'.1.2) X.1.1 i)) := by
  obtain ⟨⟨s, l⟩, s', hp, hA⟩ := X
  match l, hp with
  | m :: l, hp => exact ⟨m, ⟨(go s m, l), s', hp.2, hA⟩, hp.1, rfl, .inl rfl⟩
  | [], hp =>
    obtain rfl : s = s' := hp
    obtain ⟨s'', hA', l, hl, he⟩ := round s hA
    match l, hl, he with
    | [], _, he => exact (he 0 trivial).elim
    | m :: l, hl, he => exact ⟨m, ⟨(go s m, l), s'', hl.2, hA'⟩, hl.1, rfl, .inr ⟨rfl, fun i => he i trivial⟩⟩

/-- **Rounds that can be repeated give a run**: from a state from which events lead on the grid to `A`, there are events
for ever on the grid, every robot completes cycles for ever, and the states of `A` come again and again. -/
theorem forever {A : St → Prop} (round : ∀ s, A s → ∃ s', A s' ∧ Seg s s' fun _ => True) {s₀ s₁ : St}
    (h0 : Seg s₀ s₁ fun _ => False) (h1 : A s₁) : ∃ (m : ℕ → Ev 6 P × ℝ) (S : ℕ → St), S 0 = s₀ ∧
      (∀ t, S (t + 1) = go (S t) (m t)) ∧ (∀ t, GridAt (S t)) ∧
      (∀ i T, ∃ t ≥ T, (m t).1 = .arrive i ∧ ∃ y, (S t).phase i = .moving y) ∧ ∀ T, ∃ t ≥ T, A (S t) := by
  obtain ⟨l₀, hl₀, -⟩ := h0
  choose f g h2 h3 h4 using next_event round
  let X : ℕ → Rest A := fun t => Nat.rec ⟨(s₀, l₀), s₁, hl₀, h1⟩ (fun _ X => g X) t
  have hX : ∀ t, X (t + 1) = g (X t) := fun _ => rfl
  -- the rest of a round is used up
  have empty : ∀ k t, (X t).1.2.length = k → ∃ t' ≥ t, (X t').1.2 = [] := by
    intro k
    induction k with
    | zero => exact fun t h => ⟨t, le_rfl, List.length_eq_zero_iff.1 h⟩
    | succ k ih =>
      intro t h
      rcases h4 (X t) with a | ⟨a, -⟩
      · obtain ⟨t', b, c⟩ := ih (t + 1) (by rw [hX]; rw [a, List.length_cons] at h; omega)
        exact ⟨t', by omega, c⟩
      · rw [a] at h; exact absurd h (by simp)
  have ends : ∀ i (l : List (Ev 6 P × ℝ)) t, (X t).1.2 = l → Ends l (X t).1.1 i →
      ∃ t' ≥ t, (f (X t')).1 = .arrive i ∧ ∃ y, (X t').1.1.phase i = .moving y := by
    intro i l
    induction l with
    | nil => exact fun t _ h => h.elim
    | cons m l ih =>
      intro t e h
      rcases h4 (X t) with a | ⟨a, -⟩
      · rw [e] at a
        obtain ⟨a1, a2⟩ := List.cons.inj a
        rcases h with ⟨b, c⟩ | b
        · exact ⟨t, le_rfl, a1 ▸ b, c⟩
        · obtain ⟨t', c, d⟩ := ih (t + 1) (by rw [hX]; exact a2.symm) (by rw [hX, h3, ← a1]; exact b)
          exact ⟨t', by omega, d⟩
      · rw [e] at a; exact absurd a (by simp)
  refine ⟨fun t => f (X t), fun t => (X t).1.1, rfl, fun t => h3 (X t), fun t => h2 (X t), fun i T => ?_, fun T => ?_⟩
  · obtain ⟨t, ht, e⟩ := empty _ T rfl
    rcases h4 (X t) with a | ⟨-, a⟩
    · rw [e] at a; exact absurd a (by simp)
    · rcases a i with ⟨b, c⟩ | b
      · exact ⟨t, ht, b, c⟩
      · obtain ⟨t', c, d⟩ := ends i _ (t + 1) (by rw [hX]) (by rw [hX, h3]; exact b)
        exact ⟨t', by omega, d⟩
  · obtain ⟨t, ht, e⟩ := empty _ T rfl
    obtain ⟨s', hp, hA⟩ := (X t).2
    rw [e] at hp
    obtain rfl := hp
    exact ⟨t, ht, hA⟩

/-! ## The events in folded units -/

variable {t : Fin 6 → Option (ℝ × ℝ)} {i : Fin 6}

theorem Cells.gridAt (h : Cells x) (t : Fin 6 → Option (ℝ × ℝ)) : GridAt (st x t) := h.isGrid

/-- What robot `i` sees. -/
abbrev seen (x : Fin 6 → ℝ × ℝ) (i : Fin 6) : Seen 3 := othersOf (fun j => (plc x j, C j)) i

theorem pl_mix (j : Fin 6) (a b : ℝ × ℝ) (β : ℝ) : pl j (partWay a b β) = pl j a + β • (pl j b - pl j a) := by
  refine PiLp.ext fun k => ?_
  fin_cases k
  · show (pl j (partWay a b β)) 0 = (pl j a) 0 + β * ((pl j b) 0 - (pl j a) 0)
    unfold pl; rw [pt_zero, pt_zero, pt_zero]; unfold partWay; simp only; ring
  · show (pl j (partWay a b β)) 1 = (pl j a) 1 + β * ((pl j b) 1 - (pl j a) 1)
    unfold pl; rw [pt_one, pt_one, pt_one]; rfl

theorem dist_pl (j : Fin 6) (a b : ℝ × ℝ) : |b.2 - a.2| ≤ dist (pl j a) (pl j b) := by
  have := PiLp.dist_apply_le (p := 2) (pl j a) (pl j b) 1
  rw [Real.dist_eq] at this
  have e1 : (pl j a) 1 = a.2 := pt_one _ _
  have e2 : (pl j b) 1 = b.2 := pt_one _ _
  rw [e1, e2, abs_sub_comm] at this
  exact this

/-- *Look* and *Compute*; the move ends at the fraction `τ` of the way to the destination `z`. -/
theorem seg_look (h : Cells x) (hi : t i = none) {z : ℝ × ℝ} (hD : worldDest 1 (plc x i) (seen x i) = pl i z)
    (τ : ℝ) (hτ : τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * |z.2 - (x i).2|) :
    Seg (st x t) (st x (Function.update t i (some (partWay (x i) z τ)))) fun _ => False := by
  have hp : (st x t).phase i = .idle := by show phaseD i (t i) = _; rw [hi]; rfl
  have hl := program_look (1 / 8) (stopAdv τ) (fun j => (plc x j, C j)) i (stopAdv_ok (1 / 8) τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have hq : pl i (partWay (x i) z τ) = pl i z ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (plc x i) (pl i z) ∧
      pl i (partWay (x i) z τ) = plc x i + τ • (pl i z - plc x i) := by
    rcases hτ with rfl | ⟨a, b, c⟩
    · exact .inl ⟨by unfold partWay; simp, rfl⟩
    · exact .inr ⟨a, b, c.trans (mul_le_mul_of_nonneg_left (dist_pl i _ _) a), pl_mix i _ _ _⟩
  have e := run_look_compute (alg := alg) (paths := ways) (st x t) (stopAdv τ) (stopAdv τ) i hp
  have e1 : (go (st x t) (.look i, τ)).conf = (st x t).conf := by
    have := run_look (alg := alg) (paths := ways) (st x t) (stopAdv τ) i hp
    rw [show go (st x t) (.look i, τ) = _ from this]
  refine ⟨[(.look i, τ), (.compute i, τ)], ⟨h.gridAt t, ?_, ?_⟩, fun _ h => h.elim⟩
  · unfold GridAt; rw [e1]; exact h.gridAt t
  · show go (go (st x t) (.look i, τ)) (.compute i, τ) = _
    refine e.trans (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_)).symm
    · show phaseD i (Function.update t i (some _) i) = _
      rw [Function.update_self]
      refine congrArg Phase.moving ?_
      rw [← stop_eq hq, ← hD, ← hl]
      rfl
    · show phaseD j (Function.update t i (some _) j) = phaseD j (t j)
      rw [Function.update_of_ne hj]

/-- A moving robot ends its move. -/
theorem seg_arrive (h : Cells x) {z : ℝ × ℝ} (hi : t i = some z) :
    Seg (st x t) (st (Function.update x i z) (Function.update t i none)) (· = i) := by
  have hp : (st x t).phase i = .moving (pl i z) := by show phaseD i (t i) = _; rw [hi]; rfl
  have e := run_arrive (alg := alg) (paths := ways) (st x t) (stopAdv 1) i (pl i z) hp
  refine ⟨[(.arrive i, 1)], ⟨h.gridAt t, ?_⟩, fun j hj => by
    obtain rfl : j = i := hj
    exact .inl ⟨rfl, _, hp⟩⟩
  show go (st x t) (.arrive i, 1) = _
  refine e.trans (EState.ext' (update_ext ?_ fun j hj => ?_) (update_ext ?_ fun j hj => ?_)).symm
  · show ((plc (Function.update x i z) i, C i), C i) = _
    unfold plc; rw [Function.update_self]; rfl
  · show ((plc (Function.update x i z) j, C j), C j) = _
    unfold plc; rw [Function.update_of_ne hj]; rfl
  · show phaseD i (Function.update t i none i) = _
    rw [Function.update_self]; rfl
  · show phaseD j (Function.update t i none j) = phaseD j (t j)
    rw [Function.update_of_ne hj]

/-- A moving robot goes on, to the fraction `β` of the rest of its way. -/
theorem seg_progress (h : Cells x) {z : ℝ × ℝ} (hi : t i = some z) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Seg (st x t) (st (Function.update x i (partWay (x i) z β)) t) fun _ => False := by
  have hp : (st x t).phase i = .moving (pl i z) := by show phaseD i (t i) = _; rw [hi]; rfl
  have hq : ways.on ((st x t).conf i).1.1 (pl i z) (pl i (partWay (x i) z β)) := by
    show pl i (partWay (x i) z β) ∈ segment ℝ (pl i (x i)) (pl i z)
    rw [pl_mix]
    exact ⟨1 - β, β, by linarith, b0, by ring, by rw [smul_sub, sub_smul, one_smul]; abel⟩
  have e := run_progress (alg := alg) (paths := ways) (st x t) (stopAdv 1) i (pl i z) (pl i (partWay (x i) z β)) hp hq
  refine ⟨[(.progress i (pl i (partWay (x i) z β)), 1)], ⟨h.gridAt t, ?_⟩, fun _ h => h.elim⟩
  show go (st x t) (.progress i (pl i (partWay (x i) z β)), 1) = _
  refine e.trans (Eq.symm ?_)
  refine EState.ext' (s := st (Function.update x i (partWay (x i) z β)) t) ?_ rfl
  refine update_ext ?_ fun j hj => ?_
  · show ((plc (Function.update x i _) i, C i), C i) = _
    unfold plc; rw [Function.update_self]; rfl
  · show ((plc (Function.update x i _) j, C j), C j) = _
    unfold plc; rw [Function.update_of_ne hj]; rfl

/-- A complete cycle without a stop. -/
theorem seg_cycle (h : Cells x) (hi : t i = none) {z : ℝ × ℝ} (hD : worldDest 1 (plc x i) (seen x i) = pl i z) :
    Seg (st x t) (st (Function.update x i z) t) (· = i) := by
  have h1 := seg_look (t := t) h hi hD 1 (.inl rfl)
  have e1 : partWay (x i) z 1 = z := by unfold partWay; simp
  rw [e1] at h1
  have h2 := seg_arrive (t := Function.update t i (some z)) h (Function.update_self ..)
  rw [Function.update_idem, ← hi, Function.update_eq_self] at h2
  exact h1.trans h2 fun _ h => .inr h

/-! ## The destinations, in folded units -/

theorem Cells.inj (h : Cells x) : Function.Injective (plc x) := fun _ _ e =>
  h.framed.inj (by norm_num) (congrArg (fun q : P => q 0) e)

theorem Cells.view (h : Cells x) (i : Fin 6) : Two.ViewOf (plc x) C i (seen x i) := Two.viewOf h.inj (by decide) i

theorem Cells.spec (h : Cells x) (i : Fin 6) : Step 1 (plc x i) (seen x i) (worldDest 1 (plc x i) (seen x i)) :=
  worldDest_spec (.inl rfl) (scene_of_world (w := Drift.team x) (team_wf h) h.inj i)

/-- The grid rules send robot `i` to a point whose folded place is `s`, heights from the robot. -/
theorem dest_unit (h : Cells x) (hun : ¬ Two.Uneven 6 (plc x)) (i : Fin 6) : ∃ Q s,
    Sight (lower (x i).2 x) C i Q ∧ GridStep 1 6 (palette C) Q (x i).1 s ∧
      worldDest 1 (plc x i) (seen x i) = pl i (s.1, s.2 + (x i).2) := by
  have hB : ¬ Broken 6 1 0 (Finset.univ.image (plc x)) := by
    intro hB
    have h1 := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ 3)) (5 / 2) (base_iff.2 (.inl rfl)) (by
      have e1 : fold 6 ((plc x 3 0 - 0) / 1) = (x 3).1 := congrArg Prod.fst (congrFun h.shape_eq 3)
      rw [e1]; exact wide_of_near (h.lead 3 (.inr rfl)))).1
    have e1 : fold 6 ((plc x 3 0 - 0) / 1) = (x 3).1 := congrArg Prod.fst (congrFun h.shape_eq 3)
    rw [e1] at h1
    have h2 : |(x 3).1 - 5 / 2| < 1 / 3 := h.lead 3 (.inr rfl)
    rw [h1] at h2; norm_num at h2
  obtain ⟨Q, s, hQ, hs, eD, hc⟩ := step_units (w := wd h) (α := 1) (c := 0) (p := plc x)
    (by show 5 ≤ 6; norm_num) (by show ∃ i j, C i ≠ C j; exact ⟨0, 1, by decide⟩) h.framed h.fcol (h.view i) (.inl rfl) hun hB (h.spec i)
  have es : shape (wd h).1.n 1 0 (plc x) = x := h.shape_eq
  rw [es] at hQ hs
  refine ⟨Q, s, hQ, hs, ?_⟩
  generalize worldDest 1 (plc x i) (seen x i) = D at eD hc
  have eD : spot 6 1 0 (plc x i 1) D = s := eD
  have a1 : fold 6 ((D 0 - 0) / 1) = s.1 := congrArg Prod.fst eD
  have a2 : (D 1 - plc x i 1) / 1 = s.2 := congrArg Prod.snd eD
  have a3 := fold_sub (n := 6) (by norm_num) (ix i).isLt (h.fcol i) hc
  have a4 : fold 6 ((plc x i 0 - 0) / 1) = (x i).1 := congrArg Prod.fst (congrFun h.shape_eq i)
  have a5 : plc x i 0 = U i + ((x i).1 - cen i) := pt_zero _ _
  have a6 : plc x i 1 = (x i).2 := pt_one _ _
  rw [a1, a4, a5] at a3
  rw [a6] at a2
  exact eq_pt (by simp only at a3 ⊢; linarith) (by simp only at a2 ⊢; linarith)

/-- In a state in order whose robots all wait, the destination is that of the third revision. -/
theorem dest_order {Ξ : ℝ} (h : Cells x) (hO : InOrder C x x Ξ) (i : Fin 6) :
    ∃ t, UnitDest C x i t ∧ worldDest 1 (plc x i) (seen x i) = pl i t := by
  have hT := h.team
  have hun : ¬ Two.Uneven 6 (plc x) := by
    rintro ⟨hlev, hno⟩
    refine hno ⟨1, 0, equi_of_cells one_pos (by norm_num) h.fcol fun j => ?_⟩
    have e1 : fold 6 ((plc x j 0 - 0) / 1) = (x j).1 := congrArg Prod.fst (congrFun h.shape_eq j)
    rw [e1]
    have hlev' : ∀ a b, (x a).2 = (x b).2 := fun a b => by
      have := hlev a b
      rwa [show plc x a 1 = (x a).2 from pt_one _ _, show plc x b 1 = (x b).2 from pt_one _ _] at this
    rcases hT.foll_or j with hf | ⟨b, hl⟩
    · exact hT.abs_foll hf
    · exact (level_home hT (hO.1.imp And.left id) hlev' hl).trans (hT.lead_iff.1 hl).2
  obtain ⟨Q, s, hQ, hs, e⟩ := dest_unit h hun i
  exact ⟨_, ⟨Q, 1, s, .inl rfl, hQ, (look_same (team_shift hT _) (inOrder_shift _ hO) hQ (sub_self _)).1 hs, rfl⟩, e⟩

theorem pal : palette C = Finset.univ := by decide

theorem rk0 : rk (Finset.univ : Finset (Fin 3)) 0 = 1 := by unfold rk; decide
theorem rk1 : rk (Finset.univ : Finset (Fin 3)) 1 = 2 := by unfold rk; decide
theorem rk2 : rk (Finset.univ : Finset (Fin 3)) 2 = 3 := by unfold rk; decide

theorem row0 {Ξ : ℝ} {j : Fin 6} (h : C j = 0) : rowOf C Ξ j = Ξ - 3 / 2 := by
  unfold rowOf row; rw [pal, h, rk0]; push_cast; ring

theorem row2 {Ξ : ℝ} {j : Fin 6} (h : C j = 2) : rowOf C Ξ j = Ξ - 7 / 2 := by
  unfold rowOf row; rw [pal, h, rk2]; push_cast; ring

theorem Cells.foll_iff (h : Cells x) {j : Fin 6} : Foll 6 (x j).1 ↔ ¬ IsLd j := by
  rw [h.team.foll_iff, ← cen_ix, base_cen]

theorem Cells.leads (h : Cells x) {j : Fin 6} (hj : IsLd j) : Leads x (cen j) j :=
  h.team.lead_iff.2 ⟨base_cen.2 hj, cen_ix j⟩

/-- **Places of a service**: followers on `Ξ` or on their rows, leaders at `(b, Ξ)` or at the signal point for a follower,
the nearer ones being on their rows. -/
theorem order_of {Ξ : ℝ} (h : Cells x) (hf : ∀ j, ¬ IsLd j → (x j).2 = Ξ ∨ (x j).2 = rowOf C Ξ j)
    (hl : ∀ l, IsLd l → x l = (cen l, Ξ) ∨ ∃ g, ¬ IsLd g ∧ Own (cen l) (x g).1 ∧
      x l = signalFor C x (cen l) Ξ g ∧ Clear C x (cen l) Ξ g) : InOrder C x x Ξ := by
  have hT := h.team
  have key : ∀ b l, Leads x b l → IsLd l ∧ b = cen l := fun b l hb => by
    obtain ⟨a, c⟩ := hT.lead_iff.1 hb
    rw [← cen_ix] at c
    exact ⟨base_cen.1 (c ▸ a), c⟩
  refine ⟨.inl ⟨⟨⟨0, 1, h.foll_iff.2 (by decide), h.foll_iff.2 (by decide), by decide⟩, fun j hj => ⟨rfl, .inl ⟨rfl,
    hf j (h.foll_iff.1 hj)⟩⟩, fun b l hb => ?_⟩, fun b l hb => ?_⟩, fun b l hb _ hx => ?_⟩
  · obtain ⟨hld, rfl⟩ := key b l hb
    rcases hl l hld with e1 | ⟨g, hg, ho, e1, -⟩
    · obtain ⟨g, hg, ho, -⟩ := hT.served_ne hb.1 l
      exact ⟨g, hg, ho, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero, e1], by rw [onWay_zero, e1],
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨g, h.foll_iff.2 hg, ho, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by rw [onWay_one, e1],
        by rw [onWay_one, e1], fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨hld, rfl⟩ := key b l hb
    have : OrdAt C x (cen l) Ξ (x l) := by
      rcases hl l hld with e1 | ⟨g, hg, ho, e1, hc⟩
      · rw [e1]; exact ordAt_base hT hb.1
      · rw [e1, ← onWay_one (cen l) Ξ (signalFor C x (cen l) Ξ g)]
        exact ordAt_ray hT hb.1 (h.foll_iff.2 hg) ho zero_le_one le_rfl fun _ => hc
    exact ⟨this, this⟩
  · obtain ⟨hld, rfl⟩ := key b l hb
    rcases hl l hld with e1 | ⟨g, hg, ho, e1, -⟩
    · rw [e1]; exact row_card_le _ _
    · obtain ⟨-, -, -, -, -, a, -⟩ := hT.way_facts (col := C) (Ξ := Ξ) hb.1 (h.foll_iff.2 hg) ho zero_le_one le_rfl
      rw [onWay_one, ← e1] at a
      exact absurd (a hx) one_ne_zero

/-! ## Rule C -/

theorem U_mono : ∀ {i j : Fin 6}, i < j → U i + 1 ≤ U j := by
  have key : ∀ j : Fin 6, U j = (j : ℕ) - 5 / 2 := by
    intro j
    fin_cases j
    · show (-(5 / 2) : ℝ) = ((0 : ℕ) : ℝ) - 5 / 2; norm_num
    · show (-(3 / 2) : ℝ) = ((1 : ℕ) : ℝ) - 5 / 2; norm_num
    · show (-(1 / 2) : ℝ) = ((2 : ℕ) : ℝ) - 5 / 2; norm_num
    · show (1 / 2 : ℝ) = ((3 : ℕ) : ℝ) - 5 / 2; norm_num
    · show (3 / 2 : ℝ) = ((4 : ℕ) : ℝ) - 5 / 2; norm_num
    · show (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) - 5 / 2; norm_num
  intro i j hij
  rw [key, key]
  have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
  linarith

theorem U_eq (j : Fin 6) : U j = ((j : ℕ) : ℝ) - half 6 := by
  have : half 6 = 5 / 2 := by unfold half; norm_num
  rw [this]
  fin_cases j
  · show (-(5 / 2) : ℝ) = ((0 : ℕ) : ℝ) - 5 / 2; norm_num
  · show (-(3 / 2) : ℝ) = ((1 : ℕ) : ℝ) - 5 / 2; norm_num
  · show (-(1 / 2) : ℝ) = ((2 : ℕ) : ℝ) - 5 / 2; norm_num
  · show (1 / 2 : ℝ) = ((3 : ℕ) : ℝ) - 5 / 2; norm_num
  · show (3 / 2 : ℝ) = ((4 : ℕ) : ℝ) - 5 / 2; norm_num
  · show (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) - 5 / 2; norm_num

/-- **Rule C on a level row that is not equidistant** sends every robot to its column. -/
theorem dest_row {Z : ℝ} (h : Cells x) (hZ : ∀ j, (x j).2 = Z) (hne : ∃ j, (x j).1 ≠ cen j) (i : Fin 6) :
    worldDest 1 (plc x i) (seen x i) = pl i (cen i, Z) := by
  have near : ∀ j, |(x j).1 - cen j| < 1 / 3 := fun j => by
    by_cases hj : IsLd j
    · exact h.lead j hj
    · rw [h.foll j hj, sub_self, abs_zero]; norm_num
  have p0 : ∀ j, plc x j 0 = U j + ((x j).1 - cen j) := fun j => pt_zero _ _
  have p1 : ∀ j, plc x j 1 = Z := fun j => (pt_one _ _).trans (hZ j)
  have hF := h.framed.isFrame
  have hx := h.framed.inj (by norm_num)
  have hun : Two.Uneven 6 (plc x) := by
    refine ⟨fun a b => by rw [p1, p1], ?_⟩
    rintro ⟨α, c, he⟩
    obtain ⟨rfl, rfl⟩ := frame_same (n := 6) (by norm_num) hF (equi_frame (by norm_num) he)
    obtain ⟨j, hj⟩ := hne
    obtain ⟨q, hq, e⟩ := he.2 j j.isLt
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq
    rw [sub_zero, div_one, p0, ← U_eq] at e
    have a := abs_lt.1 (near j')
    rcases lt_trichotomy j' j with k | k | k
    · linarith [U_mono k]
    · subst k; exact hj (by linarith)
    · linarith [U_mono k]
  have hv := h.view i
  have hD := h.spec i
  generalize worldDest 1 (plc x i) (seen x i) = D at hD
  obtain ⟨L, R, k, hk⟩ := Two.OnRow.start (by norm_num) hx hun.1
  -- the robots are ordered as they are numbered
  have kid : ∀ j, k j = j := by
    have mono : StrictMono k := fun a b hab => (hk.lt_iff a b).1 (by
      rw [p0, p0]
      have := U_mono hab
      have a1 := abs_lt.1 (near a)
      have a2 := abs_lt.1 (near b)
      linarith)
    have : (StrictMono.orderIsoOfSurjective k mono k.surjective) = OrderIso.refl (Fin 6) := Subsingleton.elim _ _
    exact fun j => congrArg (fun g : Fin 6 ≃o Fin 6 => g j) this
  have eL : L = -(5 / 2) := by
    rw [← hk.left 0 (by rw [kid]; rfl), p0, h.foll 0 (by decide)]; show -(5 / 2 : ℝ) + _ = _; ring
  have eR : R = 5 / 2 := by
    rw [← hk.right 5 (by rw [kid]; rfl), p0, h.foll 5 (by decide)]; show (5 / 2 : ℝ) + _ = _; ring
  have pU : Two.place 6 L R (k i) = U i := by
    rw [kid, eL, eR, U_eq]; unfold Two.place half; push_cast; ring
  rcases rule_cases (by norm_num) hv ⟨0, 1, by decide⟩ hx hD with ⟨-, d1, a, ha, b, hb, hab, z, hz, hD0⟩ | ⟨hno, -⟩
  swap
  · exact absurd hun hno
  rw [hv.pos_eq] at ha hb hab hz
  obtain rfl := hk.spot (by norm_num) hab ha hb hz
  rw [pU] at hD0
  have d0 : D 0 = U i := by
    rcases hD0 with ⟨⟨q, hq, hle⟩, -⟩ | ⟨-, e⟩
    swap
    · exact e
    exfalso
    obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq
    simp only at hle
    rw [p0, p0] at hle
    have a1 := abs_lt.1 (near i)
    have a2 := abs_lt.1 (near j)
    rcases lt_or_gt_of_ne hj with k | k
    · have := U_mono k; nlinarith
    · have := U_mono k; nlinarith
  exact eq_pt (by rw [d0]; ring) (by rw [d1, p1])

/-! ## A break -/

/-- **A leader whose view is not sound goes down and out**, if the followers are not level and the lowest one is at the
height `W`, not above the leader. -/
theorem dest_break (h : Cells x) (hl : IsLd i) {W : ℝ} (hW : ∀ j, ¬ IsLd j → W ≤ (x j).2) (hW' : ∃ j, ¬ IsLd j ∧ (x j).2 = W)
    (hlow : W ≤ (x i).2) (hlev : ∃ j k, ¬ IsLd j ∧ ¬ IsLd k ∧ (x j).2 ≠ (x k).2)
    (hs : ∀ Γ : Fin 6 → Fin 3, (∀ j, ¬ IsLd j → Γ j = C j) →
      ¬ Sound 6 Finset.univ (Finset.univ.image fun j => (lower (x i).2 x j, Γ j))) :
    worldDest 1 (plc x i) (seen x i) = pl i (cen i + Real.sign (cen i) * (2 / 5), W - 15) := by
  have hun : ¬ Two.Uneven 6 (plc x) := fun hu => by
    obtain ⟨j, k, -, -, hjk⟩ := hlev
    have := hu.1 j k
    rw [show plc x j 1 = (x j).2 from pt_one _ _, show plc x k 1 = (x k).2 from pt_one _ _] at this
    exact hjk this
  obtain ⟨Q, s, hQ, hs', e⟩ := dest_unit h hun i
  have hT := team_shift h.team (x i).2
  have hL := h.leads hl
  have hT0 : tidy 6 Q = Q := tidy_eq (hT.sees_near hQ)
  have fne : ∀ {j}, ¬ IsLd j → j ≠ i := fun hj e' => hj (e' ▸ hl)
  have hcard : (palette C).card = 3 := by decide
  have c0 : cen i ≠ 0 := by rcases hl with rfl | rfl <;> · show (_ : ℝ) ≠ 0; simp [cen]
  rw [e]
  suffices hh : s = (cen i + Real.sign (cen i) * (2 / 5), W - (x i).2 - 15) by
    rw [hh]; exact congrArg (pl i) (Prod.ext rfl (by simp only; ring))
  rcases hs' with ⟨hin, -⟩ | ⟨-, b, hb, hw, ⟨⟨c, -, hc⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hmin⟩, hB⟩⟩
  · exact absurd hL.2 (hin _ hL.1)
  · exfalso
    refine hs (fun j => if j = i then c else C j) (fun j hj => ite_eq_right (fne hj)) ?_
    rw [pal] at hc
    convert hc using 1
    ext z
    rw [Finset.mem_image, Finset.mem_insert, hQ]
    constructor
    · rintro ⟨j, -, rfl⟩
      by_cases hj : j = i
      · left; rw [hj, ite_eq_left rfl]; exact Prod.ext (Prod.ext rfl (sub_self _)) rfl
      · right; exact ⟨j, hj, by rw [ite_eq_right hj]⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Finset.mem_univ i, by rw [ite_eq_left rfl]; exact Prod.ext (Prod.ext rfl (sub_self _)) rfl⟩
      · exact ⟨j, Finset.mem_univ j, by rw [ite_eq_right hj]⟩
  obtain rfl : b = cen i := h.team.lead_base (j := i) ⟨hb, hw⟩ hL
  rw [hT0] at hq hmin
  -- the least height
  have ew : w = W - (x i).2 := by
    obtain ⟨j, hj, hjW⟩ := hW'
    have h1 := hmin _ (hQ.mem (fne hj)) (h.foll_iff.2 hj)
    have h1 : w ≤ (x j).2 - (x i).2 := h1
    obtain ⟨k, -, rfl⟩ := (hQ q).1 hq
    have h2 : (x k).2 - (x i).2 = w := hqw
    have := hW k (h.foll_iff.1 hqf)
    linarith
  have hnear : |(x i).1 - cen i| < 1 / 3 := h.lead i hl
  rw [hcard] at hB
  rcases hB with ⟨⟨h1, -⟩, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, ⟨⟨-, -, h1⟩, -⟩ | ⟨-, rfl⟩⟩⟩
  · rw [h1] at hnear; norm_num at hnear
  · push_cast at h1; linarith
  · exfalso
    obtain ⟨j, k, hj, hk, hjk⟩ := hlev
    rw [hT0] at h1
    have h1 : (x j).2 - (x i).2 = (x k).2 - (x i).2 :=
      h1 _ (hQ.mem (fne hj)) _ (hQ.mem (fne hk)) (h.foll_iff.2 hj) (h.foll_iff.2 hk)
    exact hjk (by linarith)
  · refine Prod.ext ?_ ?_
    · show cen i + outward 1 (cen i) (x i).1 * (2 / 5) = _
      unfold outward; rw [ite_eq_right c0]
    · show w - 2 * ((3 : ℕ) : ℝ) - 3 - ((6 : ℕ) : ℝ) = W - (x i).2 - 15
      rw [ew]; push_cast; ring

/-! ## The states of the run

The two halves change their parts from round to round, so the robots have roles: `0`, `1` the leaders, `2`, `3` the near
followers (colour `0`) and `4`, `5` the far ones (colour `2`); even roles are in the half of leader `0`. -/

/-- The robot with a role; `σ` says which half has the even roles. -/
def rob : Bool → Fin 6 → Fin 6
  | true => ![3, 2, 4, 1, 5, 0]
  | false => ![2, 3, 1, 4, 0, 5]

/-- The role of a robot. -/
def role : Bool → Fin 6 → Fin 6
  | true => ![5, 3, 1, 0, 2, 4]
  | false => ![4, 2, 0, 1, 3, 5]

theorem role_rob (σ : Bool) (k : Fin 6) : role σ (rob σ k) = k := by revert σ k; decide
theorem rob_role (σ : Bool) (j : Fin 6) : rob σ (role σ j) = j := by revert σ j; decide

/-- The places: the leaders at `p` and `q`, the followers at the heights `h₂, …, h₅` of their roles. -/
def V (σ : Bool) (p q : ℝ × ℝ) (h₂ h₃ h₄ h₅ : ℝ) (j : Fin 6) : ℝ × ℝ :=
  (![p, q, (cen (rob σ 2), h₂), (cen (rob σ 3), h₃), (cen (rob σ 4), h₄), (cen (rob σ 5), h₅)] : Fin 6 → ℝ × ℝ) (role σ j)

/-- The pending targets of the leaders and of the far followers. -/
def T (σ : Bool) (t₀ t₁ t₄ t₅ : Option (ℝ × ℝ)) (j : Fin 6) : Option (ℝ × ℝ) :=
  (![t₀, t₁, none, none, t₄, t₅] : Fin 6 → Option (ℝ × ℝ)) (role σ j)

section values

variable {σ : Bool} {p q z : ℝ × ℝ} {h₂ h₃ h₄ h₅ h : ℝ} {t₀ t₁ t₄ t₅ s : Option (ℝ × ℝ)}

theorem V0 : V σ p q h₂ h₃ h₄ h₅ (rob σ 0) = p := by unfold V; rw [role_rob]; rfl
theorem V1 : V σ p q h₂ h₃ h₄ h₅ (rob σ 1) = q := by unfold V; rw [role_rob]; rfl
theorem V2 : V σ p q h₂ h₃ h₄ h₅ (rob σ 2) = (cen (rob σ 2), h₂) := by unfold V; rw [role_rob]; rfl
theorem V3 : V σ p q h₂ h₃ h₄ h₅ (rob σ 3) = (cen (rob σ 3), h₃) := by unfold V; rw [role_rob]; rfl
theorem V4 : V σ p q h₂ h₃ h₄ h₅ (rob σ 4) = (cen (rob σ 4), h₄) := by unfold V; rw [role_rob]; rfl
theorem V5 : V σ p q h₂ h₃ h₄ h₅ (rob σ 5) = (cen (rob σ 5), h₅) := by unfold V; rw [role_rob]; rfl

theorem upd {β : Type*} {f : Fin 6 → β} {v v' : Fin 6 → β} {k : Fin 6} {z : β} (hf : f = fun j => v (role σ j))
    (hv : v' = Function.update v k z) : Function.update f (rob σ k) z = fun j => v' (role σ j) := by
  subst hf hv
  funext j
  by_cases hj : j = rob σ k
  · subst hj; rw [Function.update_self, role_rob, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne fun e => hj (by rw [← e, rob_role])]

theorem vec {β : Type*} {a b c d e f z : β} : (![z, b, c, d, e, f] : Fin 6 → β) = Function.update ![a, b, c, d, e, f] 0 z ∧
    (![a, z, c, d, e, f] : Fin 6 → β) = Function.update ![a, b, c, d, e, f] 1 z ∧
    (![a, b, z, d, e, f] : Fin 6 → β) = Function.update ![a, b, c, d, e, f] 2 z ∧
    (![a, b, c, z, e, f] : Fin 6 → β) = Function.update ![a, b, c, d, e, f] 3 z ∧
    (![a, b, c, d, z, f] : Fin 6 → β) = Function.update ![a, b, c, d, e, f] 4 z ∧
    (![a, b, c, d, e, z] : Fin 6 → β) = Function.update ![a, b, c, d, e, f] 5 z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · funext j; fin_cases j <;> rfl

theorem U0 : Function.update (V σ p q h₂ h₃ h₄ h₅) (rob σ 0) z = V σ z q h₂ h₃ h₄ h₅ := upd rfl vec.1
theorem U1 : Function.update (V σ p q h₂ h₃ h₄ h₅) (rob σ 1) z = V σ p z h₂ h₃ h₄ h₅ := upd rfl vec.2.1
theorem U2 : Function.update (V σ p q h₂ h₃ h₄ h₅) (rob σ 2) (cen (rob σ 2), h) = V σ p q h h₃ h₄ h₅ := upd rfl vec.2.2.1
theorem U3 : Function.update (V σ p q h₂ h₃ h₄ h₅) (rob σ 3) (cen (rob σ 3), h) = V σ p q h₂ h h₄ h₅ := upd rfl vec.2.2.2.1
theorem U4 : Function.update (V σ p q h₂ h₃ h₄ h₅) (rob σ 4) (cen (rob σ 4), h) = V σ p q h₂ h₃ h h₅ := upd rfl vec.2.2.2.2.1
theorem U5 : Function.update (V σ p q h₂ h₃ h₄ h₅) (rob σ 5) (cen (rob σ 5), h) = V σ p q h₂ h₃ h₄ h := upd rfl vec.2.2.2.2.2

theorem T0 : T σ t₀ t₁ t₄ t₅ (rob σ 0) = t₀ := by unfold T; rw [role_rob]; rfl
theorem T1 : T σ t₀ t₁ t₄ t₅ (rob σ 1) = t₁ := by unfold T; rw [role_rob]; rfl
theorem T2 : T σ t₀ t₁ t₄ t₅ (rob σ 2) = none := by unfold T; rw [role_rob]; rfl
theorem T3 : T σ t₀ t₁ t₄ t₅ (rob σ 3) = none := by unfold T; rw [role_rob]; rfl
theorem T4 : T σ t₀ t₁ t₄ t₅ (rob σ 4) = t₄ := by unfold T; rw [role_rob]; rfl
theorem T5 : T σ t₀ t₁ t₄ t₅ (rob σ 5) = t₅ := by unfold T; rw [role_rob]; rfl

theorem W0 : Function.update (T σ t₀ t₁ t₄ t₅) (rob σ 0) s = T σ s t₁ t₄ t₅ := upd rfl vec.1
theorem W1 : Function.update (T σ t₀ t₁ t₄ t₅) (rob σ 1) s = T σ t₀ s t₄ t₅ := upd rfl vec.2.1
theorem W4 : Function.update (T σ t₀ t₁ t₄ t₅) (rob σ 4) s = T σ t₀ t₁ s t₅ := upd rfl vec.2.2.2.2.1
theorem W5 : Function.update (T σ t₀ t₁ t₄ t₅) (rob σ 5) s = T σ t₀ t₁ t₄ s := upd rfl vec.2.2.2.2.2

theorem V_swap : V σ p q h₂ h₃ h₄ h₅ = V (!σ) q p h₃ h₂ h₅ h₄ := by
  funext j; cases σ <;> fin_cases j <;> rfl

theorem T_swap : T σ t₀ t₁ t₄ t₅ = T (!σ) t₁ t₀ t₅ t₄ := by
  funext j; cases σ <;> fin_cases j <;> rfl

end values

theorem rob_flip : ∀ σ : Bool, rob (!σ) 0 = rob σ 1 ∧ rob (!σ) 1 = rob σ 0 ∧ rob (!σ) 2 = rob σ 3 ∧ rob (!σ) 3 = rob σ 2 ∧
    rob (!σ) 4 = rob σ 5 ∧ rob (!σ) 5 = rob σ 4 := by decide

theorem lead_rob : ∀ (σ : Bool) (j : Fin 6), IsLd j ↔ j = rob σ 0 ∨ j = rob σ 1 := by decide

theorem foll_rob : ∀ (σ : Bool) (j : Fin 6), ¬ IsLd j ↔ j = rob σ 2 ∨ j = rob σ 3 ∨ j = rob σ 4 ∨ j = rob σ 5 := by decide

theorem col_rob : ∀ σ : Bool, C (rob σ 2) = 0 ∧ C (rob σ 3) = 0 ∧ C (rob σ 4) = 2 ∧ C (rob σ 5) = 2 := by decide

/-- The base of leader `0` and the columns of the followers. -/
theorem cen_rob (σ : Bool) : (cen (rob σ 0) = 5 / 2 ∨ cen (rob σ 0) = -(5 / 2)) ∧ cen (rob σ 1) = -cen (rob σ 0) ∧
    cen (rob σ 2) = cen (rob σ 0) * (3 / 5) ∧ cen (rob σ 3) = -(cen (rob σ 0) * (3 / 5)) ∧
    cen (rob σ 4) = cen (rob σ 0) * (1 / 5) ∧ cen (rob σ 5) = -(cen (rob σ 0) * (1 / 5)) := by
  cases σ
  · show ((-(5 / 2) : ℝ) = 5 / 2 ∨ (-(5 / 2) : ℝ) = -(5 / 2)) ∧ (5 / 2 : ℝ) = -(-(5 / 2)) ∧ (-(3 / 2) : ℝ) = -(5 / 2) * (3 / 5) ∧
      (3 / 2 : ℝ) = -(-(5 / 2) * (3 / 5)) ∧ (-(1 / 2) : ℝ) = -(5 / 2) * (1 / 5) ∧ (1 / 2 : ℝ) = -(-(5 / 2) * (1 / 5))
    norm_num
  · show ((5 / 2 : ℝ) = 5 / 2 ∨ (5 / 2 : ℝ) = -(5 / 2)) ∧ (-(5 / 2) : ℝ) = -(5 / 2) ∧ (3 / 2 : ℝ) = 5 / 2 * (3 / 5) ∧
      (-(3 / 2) : ℝ) = -(5 / 2 * (3 / 5)) ∧ (1 / 2 : ℝ) = 5 / 2 * (1 / 5) ∧ (-(1 / 2) : ℝ) = -(5 / 2 * (1 / 5))
    norm_num

theorem cen_sq (σ : Bool) : cen (rob σ 0) * cen (rob σ 0) = 25 / 4 := by
  rcases (cen_rob σ).1 with h | h <;> rw [h] <;> norm_num

theorem cells_V {σ : Bool} {p q : ℝ × ℝ} {h₂ h₃ h₄ h₅ : ℝ} (hp : |p.1 - cen (rob σ 0)| < 1 / 3)
    (hq : |q.1 - cen (rob σ 1)| < 1 / 3) : Cells (V σ p q h₂ h₃ h₄ h₅) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rcases (foll_rob σ j).1 hj with rfl | rfl | rfl | rfl
    · rw [V2]
    · rw [V3]
    · rw [V4]
    · rw [V5]
  · rcases (lead_rob σ j).1 hj with rfl | rfl
    · rw [V0]; exact hp
    · rw [V1]; exact hq

/-! ### The signal points -/

/-- The signal point of leader `0` for its near follower. -/
def near (σ : Bool) (Z : ℝ) : ℝ × ℝ := sig 6 3 (cen (rob σ 0)) Z (cen (rob σ 2)) 1

/-- The signal point of leader `0` for its far follower. -/
def far (σ : Bool) (Z : ℝ) : ℝ × ℝ := sig 6 3 (cen (rob σ 0)) Z (cen (rob σ 4)) 3

/-- The depth of the signal point for the far follower. -/
def dep : ℝ := Real.sqrt 3 / 6

theorem dep_bounds : 28 / 100 < dep ∧ dep < 29 / 100 := by
  have h0 := Real.sqrt_nonneg 3
  have h1 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold dep
  constructor <;> nlinarith

theorem far_eq (σ : Bool) (Z : ℝ) : far σ Z = (cen (rob σ 0) * (14 / 15), Z - dep) := by
  obtain ⟨h, -, -, -, h4, -⟩ := cen_rob σ
  have ha : ang 6 3 (cen (rob σ 0)) (cen (rob σ 4)) 3 = Real.pi / 3 := by
    unfold ang
    have : |cen (rob σ 4) - cen (rob σ 0)| = 2 := by
      rw [h4]
      rcases h with h | h <;> rw [h]
      · rw [show (5 / 2 * (1 / 5) - 5 / 2 : ℝ) = -2 by norm_num, abs_neg, abs_of_pos two_pos]
      · rw [show (-(5 / 2) * (1 / 5) - -(5 / 2) : ℝ) = 2 by norm_num, abs_of_pos two_pos]
    rw [this]; push_cast; ring
  unfold far sig
  rw [ha, Real.cos_pi_div_three, Real.sin_pi_div_three]
  refine Prod.ext ?_ ?_
  · simp only
    rw [h4]
    rcases h with h | h <;> rw [h]
    · rw [Real.sign_of_neg (by norm_num)]; norm_num
    · rw [Real.sign_of_pos (by norm_num)]; norm_num
  · simp only; unfold dep; ring

theorem signal_near {σ : Bool} {x : Fin 6 → ℝ × ℝ} {Z : ℝ} (hx : (x (rob σ 2)).1 = cen (rob σ 2)) :
    signalFor C x (cen (rob σ 0)) Z (rob σ 2) = near σ Z := by
  unfold signalFor near; rw [hx, (col_rob σ).1, pal, rk0]; rfl

theorem signal_far {σ : Bool} {x : Fin 6 → ℝ × ℝ} {Z : ℝ} (hx : (x (rob σ 4)).1 = cen (rob σ 4)) :
    signalFor C x (cen (rob σ 0)) Z (rob σ 4) = far σ Z := by
  unfold signalFor far; rw [hx, (col_rob σ).2.2.1, pal, rk2]; rfl

/-- Followers of the half of leader `0`. -/
theorem own_even (σ : Bool) : Own (cen (rob σ 0)) (cen (rob σ 2)) ∧ Own (cen (rob σ 0)) (cen (rob σ 4)) ∧
    ¬ Own (cen (rob σ 0)) (cen (rob σ 3)) ∧ ¬ Own (cen (rob σ 0)) (cen (rob σ 5)) := by
  obtain ⟨-, -, h2, h3, h4, h5⟩ := cen_rob σ
  have := cen_sq σ
  unfold Own
  rw [h2, h3, h4, h5]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem dist_even (σ : Bool) : |cen (rob σ 2) - cen (rob σ 0)| = 1 ∧ |cen (rob σ 4) - cen (rob σ 0)| = 2 := by
  obtain ⟨h, -, h2, -, h4, -⟩ := cen_rob σ
  rw [h2, h4]
  rcases h with h | h <;> rw [h]
  · exact ⟨by rw [show (5 / 2 * (3 / 5) - 5 / 2 : ℝ) = -1 by norm_num, abs_neg, abs_one],
      by rw [show (5 / 2 * (1 / 5) - 5 / 2 : ℝ) = -2 by norm_num, abs_neg, abs_of_pos two_pos]⟩
  · exact ⟨by rw [show (-(5 / 2) * (3 / 5) - -(5 / 2) : ℝ) = 1 by norm_num, abs_one],
      by rw [show (-(5 / 2) * (1 / 5) - -(5 / 2) : ℝ) = 2 by norm_num, abs_of_pos two_pos]⟩

/-- Where leader `0` can be in a service whose near follower is at the height `h`. -/
def Adm (σ : Bool) (Z h : ℝ) (p : ℝ × ℝ) : Prop :=
  p = (cen (rob σ 0), Z) ∨ p = near σ Z ∨ (p = far σ Z ∧ h = Z - 3 / 2)

theorem near_near (σ : Bool) (Z : ℝ) : |(near σ Z).1 - cen (rob σ 0)| < 1 / 3 ∧ (near σ Z).1 ≠ cen (rob σ 0) := by
  have hc : Cells (V σ (cen (rob σ 0), Z) (cen (rob σ 1), Z) Z Z Z Z) :=
    cells_V (by simp) (by simp)
  have hf : Foll 6 (V σ (cen (rob σ 0), Z) (cen (rob σ 1), Z) Z Z Z Z (rob σ 2)).1 :=
    hc.foll_iff.2 ((foll_rob σ _).2 (.inl rfl))
  have hb := hc.leads ((lead_rob σ _).2 (.inl rfl))
  obtain ⟨a, -, -, -, -, c, -⟩ := hc.team.way_facts (col := C) (Ξ := Z) hb.1 hf (by rw [V2]; exact (own_even σ).1)
    zero_le_one le_rfl
  rw [onWay_one, signal_near (by rw [V2])] at a c
  exact ⟨a, fun h => one_ne_zero (c h)⟩

theorem Adm.near {σ : Bool} {Z h : ℝ} {p : ℝ × ℝ} (ha : Adm σ Z h p) : |p.1 - cen (rob σ 0)| < 1 / 3 := by
  rcases ha with rfl | rfl | ⟨rfl, -⟩
  · simp
  · exact (near_near σ Z).1
  · rw [far_eq]
    rcases (cen_rob σ).1 with h | h <;> rw [h]
    · show |(5 / 2 * (14 / 15) - 5 / 2 : ℝ)| < _
      rw [abs_lt]; constructor <;> norm_num
    · show |(-(5 / 2) * (14 / 15) - -(5 / 2) : ℝ)| < _
      rw [abs_lt]; constructor <;> norm_num

/-- **The places of the service in the run.** -/
theorem service {σ : Bool} {Z h₂ h₃ : ℝ} {p q : ℝ × ℝ} (h2 : h₂ = Z ∨ h₂ = Z - 3 / 2) (h3 : h₃ = Z ∨ h₃ = Z - 3 / 2)
    (hp : Adm σ Z h₂ p) (hq : Adm (!σ) Z h₃ q) : Cells (V σ p q h₂ h₃ Z Z) ∧
      InOrder C (V σ p q h₂ h₃ Z Z) (V σ p q h₂ h₃ Z Z) Z := by
  have half : ∀ {σ : Bool} {h₂ h₃ : ℝ} {p q : ℝ × ℝ}, Adm σ Z h₂ p → Cells (V σ p q h₂ h₃ Z Z) →
      V σ p q h₂ h₃ Z Z (rob σ 0) = (cen (rob σ 0), Z) ∨ ∃ g, ¬ IsLd g ∧ Own (cen (rob σ 0)) (V σ p q h₂ h₃ Z Z g).1 ∧
        V σ p q h₂ h₃ Z Z (rob σ 0) = signalFor C (V σ p q h₂ h₃ Z Z) (cen (rob σ 0)) Z g ∧
        Clear C (V σ p q h₂ h₃ Z Z) (cen (rob σ 0)) Z g := by
    intro σ h₂ h₃ p q ha hc
    obtain ⟨o2, o4, o3, o5⟩ := own_even σ
    obtain ⟨d2, d4⟩ := dist_even σ
    have clear : ∀ g, (g = rob σ 2 ∨ g = rob σ 4 ∧ h₂ = Z - 3 / 2) → Clear C (V σ p q h₂ h₃ Z Z) (cen (rob σ 0)) Z g := by
      intro g hg f hf ho hlt
      rcases (foll_rob σ f).1 (hc.foll_iff.1 hf) with rfl | rfl | rfl | rfl
      · rcases hg with rfl | ⟨-, e⟩
        · exact absurd hlt (lt_irrefl _)
        · rw [V2, e, row0 (col_rob σ).1]
      · rw [V3] at ho; exact absurd ho o3
      · rcases hg with rfl | ⟨rfl, -⟩
        · rw [V4, V2, d2, d4] at hlt; norm_num at hlt
        · exact absurd hlt (lt_irrefl _)
      · rw [V5] at ho; exact absurd ho o5
    rw [V0]
    rcases ha with e | e | ⟨e, e'⟩
    · exact .inl e
    · exact .inr ⟨rob σ 2, (foll_rob σ _).2 (.inl rfl), by rw [V2]; exact o2, by rw [signal_near (by rw [V2]), e],
        clear _ (.inl rfl)⟩
    · exact .inr ⟨rob σ 4, (foll_rob σ _).2 (.inr (.inr (.inl rfl))), by rw [V4]; exact o4,
        by rw [signal_far (by rw [V4]), e], clear _ (.inr ⟨rfl, e'⟩)⟩
  have hc : Cells (V σ p q h₂ h₃ Z Z) := cells_V hp.near (by have := hq.near; rwa [(rob_flip σ).1] at this)
  refine ⟨hc, order_of hc (fun j hj => ?_) fun l hl => ?_⟩
  · rcases (foll_rob σ j).1 hj with rfl | rfl | rfl | rfl
    · rw [V2, row0 (col_rob σ).1]; exact h2
    · rw [V3, row0 (col_rob σ).2.1]; exact h3
    · rw [V4]; exact .inl rfl
    · rw [V5]; exact .inl rfl
  · rcases (lead_rob σ l).1 hl with rfl | rfl
    · exact half hp hc
    · have := half (σ := !σ) (p := q) (q := p) (h₂ := h₃) (h₃ := h₂) hq (by rw [← V_swap]; exact hc)
      rwa [← V_swap, (rob_flip σ).1] at this

/-! ### The destinations in the service -/

section dest

variable {σ : Bool} {Z h₂ h₃ : ℝ} {p q : ℝ × ℝ}

theorem leads_0 {h₂ h₃ h₄ h₅ : ℝ} (hc : Cells (V σ p q h₂ h₃ h₄ h₅)) : Leads (V σ p q h₂ h₃ h₄ h₅) (cen (rob σ 0)) (rob σ 0) :=
  hc.leads ((lead_rob σ _).2 (.inl rfl))

/-- The followers of the half of leader `0` are the near and the far one. -/
theorem even_foll {h₂ h₃ h₄ h₅ : ℝ} (hc : Cells (V σ p q h₂ h₃ h₄ h₅)) {f : Fin 6} (hf : Foll 6 (V σ p q h₂ h₃ h₄ h₅ f).1)
    (ho : Own (cen (rob σ 0)) (V σ p q h₂ h₃ h₄ h₅ f).1) : f = rob σ 2 ∨ f = rob σ 4 := by
  obtain ⟨-, -, o3, o5⟩ := own_even σ
  rcases (foll_rob σ f).1 (hc.foll_iff.1 hf) with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · rw [V3] at ho; exact absurd ho o3
  · exact .inr rfl
  · rw [V5] at ho; exact absurd ho o5

/-- The far follower of leader `0` is still to be served. -/
theorem far_off (hc : Cells (V σ p q h₂ h₃ Z Z)) : OffRow C (V σ p q h₂ h₃ Z Z) Z (rob σ 4) :=
  ⟨hc.foll_iff.2 ((foll_rob σ _).2 (.inr (.inr (.inl rfl)))), by
    rw [V4, row2 (col_rob σ).2.2.1]; show Z ≠ Z - 7 / 2; intro h; linarith⟩

theorem serve_V (hO : InOrder C (V σ p q h₂ h₃ Z Z) (V σ p q h₂ h₃ Z Z) Z) (hc : Cells (V σ p q h₂ h₃ Z Z)) :
    Serve C (V σ p q h₂ h₃ Z Z) (V σ p q h₂ h₃ Z Z) Z := by
  rcases hO.1 with h | h
  · exact h.1
  · exfalso
    have hf := far_off hc
    have := (h.foll _ hf.1).2.1
    unfold gap at this
    rw [V4, row2 (col_rob σ).2.2.1] at this
    have e : Z - (Z - 7 / 2) = 7 / 2 := by ring
    rw [show ((cen (rob σ 4), Z) : ℝ × ℝ).2 = Z from rfl, e, abs_of_pos (by norm_num)] at this
    norm_num at this

/-- Leader `0` at `(b, Z)` goes to the signal point for its near follower. -/
theorem dest_first (h3 : h₃ = Z ∨ h₃ = Z - 3 / 2) (hq : Adm (!σ) Z h₃ q) :
    worldDest 1 (plc (V σ (cen (rob σ 0), Z) q Z h₃ Z Z) (rob σ 0)) (seen (V σ (cen (rob σ 0), Z) q Z h₃ Z Z) (rob σ 0)) =
      pl (rob σ 0) (near σ Z) := by
  obtain ⟨hc, hO⟩ := service (.inl rfl) h3 (.inl rfl) hq
  obtain ⟨t, hu, e⟩ := dest_order hc hO (rob σ 0)
  have hS := serve_V hO hc
  have hl := leads_0 hc
  have o2 : OffRow C (V σ (cen (rob σ 0), Z) q Z h₃ Z Z) Z (rob σ 2) :=
    ⟨hc.foll_iff.2 ((foll_rob σ _).2 (.inl rfl)), by rw [V2, row0 (col_rob σ).1]; show Z ≠ Z - 3 / 2; intro h; linarith⟩
  have w2 : Own (cen (rob σ 0)) (V σ (cen (rob σ 0), Z) q Z h₃ Z Z (rob σ 2)).1 := by rw [V2]; exact (own_even σ).1
  have base : ∀ f, Foll 6 (V σ (cen (rob σ 0), Z) q Z h₃ Z Z f).1 → Own (cen (rob σ 0)) (V σ (cen (rob σ 0), Z) q Z h₃ Z Z f).1 →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → V σ (cen (rob σ 0), Z) q Z h₃ Z Z (rob σ 0) = onWay (cen (rob σ 0)) Z
        (signalFor C (V σ (cen (rob σ 0), Z) q Z h₃ Z Z) (cen (rob σ 0)) Z f) s → s = 0 := by
    intro f hf ho s s0 s1 ex
    obtain ⟨-, -, -, -, -, a, -⟩ := hc.team.way_facts (col := C) (Ξ := Z) hl.1 hf ho s0 s1
    exact a (by rw [← ex, V0])
  rw [e]
  rcases serve_dest_lead hc.team hS ⟨_, o2⟩ hl hu with ⟨-, ⟨g, hg, ho, -, -, ex⟩ | hno⟩ |
    ⟨f, hf, ho, s, s0, s1, ex, ⟨rfl, hoff, hmin⟩ | ⟨-, hs, -⟩⟩
  · rw [← onWay_one (cen (rob σ 0)) Z (signalFor C _ _ Z g)] at ex
    exact absurd (base g hg ho 1 zero_le_one le_rfl ex) one_ne_zero
  · exact absurd w2 (hno _ o2)
  · rcases even_foll hc hf ho with rfl | rfl
    · rw [signal_near (by rw [V2])]
    · have := hmin (base _ hf ho s s0 s1 ex) _ o2 w2
      rw [V2, V4, (dist_even σ).1, (dist_even σ).2] at this
      norm_num at this
  · exact absurd (base f hf ho s s0 s1 ex) hs.ne'

/-- The near follower obeys. -/
theorem dest_near (h3 : h₃ = Z ∨ h₃ = Z - 3 / 2) (hq : Adm (!σ) Z h₃ q) :
    worldDest 1 (plc (V σ (near σ Z) q Z h₃ Z Z) (rob σ 2)) (seen (V σ (near σ Z) q Z h₃ Z Z) (rob σ 2)) =
      pl (rob σ 2) (cen (rob σ 2), Z - 3 / 2) := by
  obtain ⟨hc, hO⟩ := service (.inl rfl) h3 (.inr (.inl rfl)) hq
  obtain ⟨t, hu, e⟩ := dest_order hc hO (rob σ 2)
  have hf : Foll 6 (V σ (near σ Z) q Z h₃ Z Z (rob σ 2)).1 := hc.foll_iff.2 ((foll_rob σ _).2 (.inl rfl))
  have := (serve_dest_foll hc.team (serve_V hO hc) ⟨_, far_off hc⟩ hf hu).2 _ _ (leads_0 hc) ⟨hf, by
    rw [V2]; exact (own_even σ).1, by rw [V2, row0 (col_rob σ).1]; show Z - 3 / 2 < Z; linarith, by rw [V2],
    by rw [V0, signal_near (by rw [V2])]⟩
  rw [e, this, row0 (col_rob σ).1, V2]

/-- Leader `0` goes home from the signal point for its near follower. -/
theorem dest_home (h3 : h₃ = Z ∨ h₃ = Z - 3 / 2) (hq : Adm (!σ) Z h₃ q) :
    worldDest 1 (plc (V σ (near σ Z) q (Z - 3 / 2) h₃ Z Z) (rob σ 0)) (seen (V σ (near σ Z) q (Z - 3 / 2) h₃ Z Z) (rob σ 0)) =
      pl (rob σ 0) (cen (rob σ 0), Z) := by
  obtain ⟨hc, hO⟩ := service (.inr rfl) h3 (.inr (.inl rfl)) hq
  obtain ⟨t, hu, e⟩ := dest_order hc hO (rob σ 0)
  have hl := leads_0 hc
  have hf2 : Foll 6 (V σ (near σ Z) q (Z - 3 / 2) h₃ Z Z (rob σ 2)).1 := hc.foll_iff.2 ((foll_rob σ _).2 (.inl rfl))
  have w2 : Own (cen (rob σ 0)) (V σ (near σ Z) q (Z - 3 / 2) h₃ Z Z (rob σ 2)).1 := by rw [V2]; exact (own_even σ).1
  have w4 : Own (cen (rob σ 0)) (V σ (near σ Z) q (Z - 3 / 2) h₃ Z Z (rob σ 4)).1 := by rw [V4]; exact (own_even σ).2.1
  have at2 : V σ (near σ Z) q (Z - 3 / 2) h₃ Z Z (rob σ 0) = signalFor C (V σ (near σ Z) q (Z - 3 / 2) h₃ Z Z) (cen (rob σ 0)) Z (rob σ 2) := by
    rw [V0, signal_near (by rw [V2])]
  have r2 : (V σ (near σ Z) q (Z - 3 / 2) h₃ Z Z (rob σ 2)).2 = rowOf C Z (rob σ 2) := by rw [V2, row0 (col_rob σ).1]
  rw [e]
  rcases serve_dest_lead hc.team (serve_V hO hc) ⟨_, far_off hc⟩ hl hu with ⟨-, ⟨g, hg, ho, c1, -, ex⟩ | hno⟩ |
    ⟨f, hf, ho, s, s0, s1, ex, ⟨-, hoff, -⟩ | ⟨rfl, -, -⟩⟩
  · rw [ex, ← onWay_one (cen (rob σ 0)) Z (signalFor C _ _ Z g)] at at2
    obtain ⟨-, rfl⟩ := hc.team.signal_inj hl.1 hg ho hf2 w2 zero_le_one le_rfl at2
    exact absurd r2 c1.ne'
  · exact absurd w4 (hno _ (far_off hc))
  · rw [ex] at at2
    obtain ⟨-, rfl⟩ := hc.team.signal_inj hl.1 hf ho hf2 w2 s0 s1 at2
    exact absurd r2 hoff.2
  · rfl

/-- Leader `0` at `(b, Z)` goes to the signal point for its far follower when the near one is on its row. -/
theorem dest_second (h3 : h₃ = Z ∨ h₃ = Z - 3 / 2) (hq : Adm (!σ) Z h₃ q) :
    worldDest 1 (plc (V σ (cen (rob σ 0), Z) q (Z - 3 / 2) h₃ Z Z) (rob σ 0))
      (seen (V σ (cen (rob σ 0), Z) q (Z - 3 / 2) h₃ Z Z) (rob σ 0)) = pl (rob σ 0) (far σ Z) := by
  obtain ⟨hc, hO⟩ := service (.inr rfl) h3 (.inl rfl) hq
  obtain ⟨t, hu, e⟩ := dest_order hc hO (rob σ 0)
  have hl := leads_0 hc
  have w4 : Own (cen (rob σ 0)) (V σ (cen (rob σ 0), Z) q (Z - 3 / 2) h₃ Z Z (rob σ 4)).1 := by rw [V4]; exact (own_even σ).2.1
  have base : ∀ f, Foll 6 (V σ (cen (rob σ 0), Z) q (Z - 3 / 2) h₃ Z Z f).1 →
      Own (cen (rob σ 0)) (V σ (cen (rob σ 0), Z) q (Z - 3 / 2) h₃ Z Z f).1 →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → V σ (cen (rob σ 0), Z) q (Z - 3 / 2) h₃ Z Z (rob σ 0) = onWay (cen (rob σ 0)) Z
        (signalFor C (V σ (cen (rob σ 0), Z) q (Z - 3 / 2) h₃ Z Z) (cen (rob σ 0)) Z f) s → s = 0 := by
    intro f hf ho s s0 s1 ex
    obtain ⟨-, -, -, -, -, a, -⟩ := hc.team.way_facts (col := C) (Ξ := Z) hl.1 hf ho s0 s1
    exact a (by rw [← ex, V0])
  rw [e]
  rcases serve_dest_lead hc.team (serve_V hO hc) ⟨_, far_off hc⟩ hl hu with ⟨-, ⟨g, hg, ho, -, -, ex⟩ | hno⟩ |
    ⟨f, hf, ho, s, s0, s1, ex, ⟨rfl, hoff, -⟩ | ⟨-, hs, -⟩⟩
  · rw [← onWay_one (cen (rob σ 0)) Z (signalFor C _ _ Z g)] at ex
    exact absurd (base g hg ho 1 zero_le_one le_rfl ex) one_ne_zero
  · exact absurd w4 (hno _ (far_off hc))
  · rcases even_foll hc hf ho with rfl | rfl
    · exact absurd (by rw [V2, row0 (col_rob σ).1]) hoff.2
    · rw [signal_far (by rw [V4])]
  · exact absurd (base f hf ho s s0 s1 ex) hs.ne'

/-- The far follower obeys. -/
theorem dest_far (h3 : h₃ = Z ∨ h₃ = Z - 3 / 2) (hq : Adm (!σ) Z h₃ q) :
    worldDest 1 (plc (V σ (far σ Z) q (Z - 3 / 2) h₃ Z Z) (rob σ 4)) (seen (V σ (far σ Z) q (Z - 3 / 2) h₃ Z Z) (rob σ 4)) =
      pl (rob σ 4) (cen (rob σ 4), Z - 7 / 2) := by
  obtain ⟨hc, hO⟩ := service (.inr rfl) h3 (.inr (.inr ⟨rfl, rfl⟩)) hq
  obtain ⟨t, hu, e⟩ := dest_order hc hO (rob σ 4)
  have hf := (far_off hc).1
  have := (serve_dest_foll hc.team (serve_V hO hc) ⟨_, far_off hc⟩ hf hu).2 _ _ (leads_0 hc) ⟨hf, by
    rw [V4]; exact (own_even σ).2.1, by rw [V4, row2 (col_rob σ).2.2.1]; show Z - 7 / 2 < Z; linarith, by rw [V4],
    by rw [V0, signal_far (by rw [V4])]⟩
  rw [e, this, row2 (col_rob σ).2.2.1, V4]

end dest

/-! ### The breaks -/

section breaks

variable {σ : Bool} {Z h₄ h₅ : ℝ} {p q : ℝ × ℝ}

/-- **Places that are not sound** for any colour of a leader: the near followers are on their rows under `Z`, a far one is
at `Z`, and the other far one is on its way without a signal, or a leader is above `Z`. -/
theorem unsound (hc : Cells (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z))
    (hbad : (h₄ = Z - 7 / 10 ∧ p = (cen (rob σ 0), Z)) ∨ Z < p.2) (v : ℝ) (Γ : Fin 6 → Fin 3)
    (hΓ : ∀ j, ¬ IsLd j → Γ j = C j) :
    ¬ Sound 6 Finset.univ (Finset.univ.image fun j => (lower v (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z) j, Γ j)) := by
  set x := V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z with hx
  have mem : ∀ j, (lower v x j, Γ j) ∈ Finset.univ.image fun j => (lower v x j, Γ j) := fun j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have n2 : ¬ IsLd (rob σ 2) := (foll_rob σ _).2 (.inl rfl)
  have n4 : ¬ IsLd (rob σ 4) := (foll_rob σ _).2 (.inr (.inr (.inl rfl)))
  have n5 : ¬ IsLd (rob σ 5) := (foll_rob σ _).2 (.inr (.inr (.inr rfl)))
  have f2 : Foll 6 (lower v x (rob σ 2)).1 := hc.foll_iff.2 n2
  have f4 : Foll 6 (lower v x (rob σ 4)).1 := hc.foll_iff.2 n4
  have f5 : Foll 6 (lower v x (rob σ 5)).1 := hc.foll_iff.2 n5
  have g2 : Γ (rob σ 2) = 0 := (hΓ _ n2).trans (col_rob σ).1
  have g4 : Γ (rob σ 4) = 2 := (hΓ _ n4).trans (col_rob σ).2.2.1
  have g5 : Γ (rob σ 5) = 2 := (hΓ _ n5).trans (col_rob σ).2.2.2
  have y2 : (lower v x (rob σ 2)).2 = Z - 3 / 2 - v := by show (x (rob σ 2)).2 - v = _; rw [hx, V2]
  have y4 : (lower v x (rob σ 4)).2 = h₄ - v := by show (x (rob σ 4)).2 - v = _; rw [hx, V4]
  have y5 : (lower v x (rob σ 5)).2 = Z - v := by show (x (rob σ 5)).2 - v = _; rw [hx, V5]
  have r0 : ∀ Ξ, row Ξ (rk (Finset.univ : Finset (Fin 3)) 0) = Ξ - 3 / 2 := fun Ξ => by
    unfold row; rw [rk0]; push_cast; ring
  have r2 : ∀ Ξ, row Ξ (rk (Finset.univ : Finset (Fin 3)) 2) = Ξ - 7 / 2 := fun Ξ => by
    unfold row; rw [rk2]; push_cast; ring
  rintro ⟨-, Ξ, ⟨-, hfo, hle⟩ | ⟨hfo, -⟩⟩
  · -- a service: `Ξ` is the height of the far follower
    have a5 : Z - v ≤ Ξ := by
      rcases hfo _ (mem (rob σ 5)) f5 with (a | a) | ⟨-, -, -, ⟨-, a⟩, -⟩
      · have a : (lower v x (rob σ 5)).2 = Ξ := a
        linarith
      · have a : (lower v x (rob σ 5)).2 = row Ξ (rk Finset.univ (Γ (rob σ 5))) := a
        rw [g5, r2] at a; linarith
      · have a : (lower v x (rob σ 5)).2 < Ξ := a
        linarith
    have a2 : Ξ = Z - v := by
      rcases hfo _ (mem (rob σ 2)) f2 with (a | a) | ⟨-, -, -, ⟨a, -⟩, -⟩
      · have a : (lower v x (rob σ 2)).2 = Ξ := a
        linarith
      · have a : (lower v x (rob σ 2)).2 = row Ξ (rk Finset.univ (Γ (rob σ 2))) := a
        rw [g2, r0] at a; linarith
      · have a : row Ξ (rk Finset.univ (Γ (rob σ 2))) < (lower v x (rob σ 2)).2 := a
        rw [g2, r0] at a; linarith
    have hl := hc.leads ((lead_rob σ _).2 (.inl rfl) : IsLd (rob σ 0))
    rcases hbad with ⟨e4, ep⟩ | hp
    · rcases hfo _ (mem (rob σ 4)) f4 with (a | a) | ⟨b, hb, ho, -, l, hlm, hw, hs⟩
      · have a : (lower v x (rob σ 4)).2 = Ξ := a
        rw [y4, e4] at a; linarith
      · have a : (lower v x (rob σ 4)).2 = row Ξ (rk Finset.univ (Γ (rob σ 4))) := a
        rw [g4, r2, y4, e4] at a; linarith
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hlm
        have ho : Own b (x (rob σ 4)).1 := ho
        have ho' : Own (cen (rob σ 0)) (x (rob σ 4)).1 := by rw [hx, V4]; exact (own_even σ).2.1
        have hoc := hc.team.onCol (hc.foll_iff.2 n4)
        obtain rfl := own_unique hb hl.1 hoc ho ho'
        obtain rfl := hc.team.lead_one (j := j) ⟨hb, hw⟩ hl
        obtain ⟨s, a, d, -, -, hd, -, -, e'⟩ := sig_form (κ := 3) (k := 3) hb hoc ho' (hc.foll_iff.2 n4) (by norm_num) le_rfl
        have hs : lower v x (rob σ 0) = sig 6 (Finset.univ : Finset (Fin 3)).card (cen (rob σ 0)) Ξ (x (rob σ 4)).1
          (rk Finset.univ (Γ (rob σ 4))) := hs
        rw [g4, rk2, show (Finset.univ : Finset (Fin 3)).card = 3 by simp, e'] at hs
        have hs : (x (rob σ 0)).2 - v = Ξ - d := congrArg Prod.snd hs
        rw [hx, V0, ep] at hs
        have hs : Z - v = Ξ - d := hs
        linarith
    · have hr := hle _ hl.1 _ (mem (rob σ 0)) hl.2
      have e0 : (lower v x (rob σ 0)).2 = p.2 - v := by show (x (rob σ 0)).2 - v = _; rw [hx, V0]
      rcases hr with e1 | ⟨q', hqm, hqf, hqo, ⟨s, s0, s1, -, e2⟩, -⟩
      · have e1 : lower v x (rob σ 0) = (cen (rob σ 0), Ξ) := e1
        rw [e1] at e0
        have e0 : Ξ = p.2 - v := e0
        linarith
      · have e2 : (lower v x (rob σ 0)).2 - Ξ = s * ((sigOf 6 Finset.univ (cen (rob σ 0)) Ξ q').2 - Ξ) := e2
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hqm
        have hqf : Foll 6 (x j).1 := hqf
        obtain ⟨s', a, d, -, -, hd, -, -, e'⟩ := sig_form (κ := (Finset.univ : Finset (Fin 3)).card)
          (k := rk Finset.univ (Γ j)) hl.1 (hc.team.onCol hqf) hqo hqf (rk_pos (Finset.mem_univ _)) (rk_le _ _)
        have e3 : sigOf 6 Finset.univ (cen (rob σ 0)) Ξ (lower v x j, Γ j) = _ := e' Ξ
        rw [e3, e0] at e2
        simp only at e2
        nlinarith [mul_nonneg s0 hd.le]
  · -- a final phase: the followers of two colours are too far apart
    have a2 := abs_le.1 (hfo _ (mem (rob σ 2)) f2).1
    have a5 := abs_le.1 (hfo _ (mem (rob σ 5)) f5).1
    have e2 : off Finset.univ Ξ (lower v x (rob σ 2), Γ (rob σ 2)) = Z - 3 / 2 - v - (Ξ - 3 / 2) := by
      show (lower v x (rob σ 2)).2 - row Ξ (rk Finset.univ (Γ (rob σ 2))) = _; rw [y2, g2, r0]
    have e5 : off Finset.univ Ξ (lower v x (rob σ 5), Γ (rob σ 5)) = Z - v - (Ξ - 7 / 2) := by
      show (lower v x (rob σ 5)).2 - row Ξ (rk Finset.univ (Γ (rob σ 5))) = _; rw [y5, g5, r2]
    rw [e2] at a2
    rw [e5] at a5
    linarith [a2.1, a2.2, a5.1, a5.2]

/-- The point far below to which a leader breaks. -/
def deepPt (σ : Bool) (Z : ℝ) : ℝ × ℝ := (cen (rob σ 0) * (29 / 25), Z - 33 / 2)

/-- Both leaders break when the places are not sound. -/
theorem dest_out (hc : Cells (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z))
    (hbad : (h₄ = Z - 7 / 10 ∧ p = (cen (rob σ 0), Z)) ∨ Z < p.2) (h4 : Z - 3 / 2 ≤ h₄) (hp : Z - 3 / 2 ≤ p.2) (hq : Z - 3 / 2 ≤ q.2) :
    worldDest 1 (plc (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z) (rob σ 0)) (seen (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z) (rob σ 0)) =
        pl (rob σ 0) (deepPt σ Z) ∧
      worldDest 1 (plc (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z) (rob σ 1)) (seen (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z) (rob σ 1)) =
        pl (rob σ 1) (deepPt (!σ) Z) := by
  have low : ∀ j, ¬ IsLd j → Z - 3 / 2 ≤ (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z j).2 := by
    intro j hj
    rcases (foll_rob σ j).1 hj with rfl | rfl | rfl | rfl
    · rw [V2]
    · rw [V3]
    · rw [V4]; exact h4
    · rw [V5]; show Z - 3 / 2 ≤ Z; linarith
  have n2 : ¬ IsLd (rob σ 2) := (foll_rob σ _).2 (.inl rfl)
  have n5 : ¬ IsLd (rob σ 5) := (foll_rob σ _).2 (.inr (.inr (.inr rfl)))
  have at2 : ∃ j, ¬ IsLd j ∧ (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z j).2 = Z - 3 / 2 := ⟨_, n2, by rw [V2]⟩
  have lev : ∃ j k, ¬ IsLd j ∧ ¬ IsLd k ∧ (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z j).2 ≠ (V σ p q (Z - 3 / 2) (Z - 3 / 2) h₄ Z k).2 :=
    ⟨_, _, n2, n5, by rw [V2, V5]; show Z - 3 / 2 ≠ Z; intro h; linarith⟩
  have tgt : ∀ σ : Bool, ((cen (rob σ 0) + Real.sign (cen (rob σ 0)) * (2 / 5), Z - 3 / 2 - 15) : ℝ × ℝ) = deepPt σ Z := by
    intro σ
    unfold deepPt
    refine Prod.ext ?_ (by simp only; ring)
    simp only
    rcases (cen_rob σ).1 with h | h <;> rw [h]
    · rw [Real.sign_of_pos (by norm_num)]; norm_num
    · rw [Real.sign_of_neg (by norm_num)]; norm_num
  constructor
  · rw [dest_break hc ((lead_rob σ _).2 (.inl rfl)) low at2 (by rw [V0]; exact hp) lev (fun Γ hΓ => unsound hc hbad _ Γ hΓ), tgt]
  · rw [dest_break hc ((lead_rob σ _).2 (.inr rfl)) low at2 (by rw [V1]; exact hq) lev (fun Γ hΓ => unsound hc hbad _ Γ hΓ),
      ← (rob_flip σ).1, tgt]

end breaks

/-! ## The round -/

/-- **A level state of the run**: all robots at the height `Z`, both leaders off their base columns, and the far follower of
leader `0` still has a target `3/2` lower. -/
def Level (s : St) (σ : Bool) (Z : ℝ) : Prop := ∃ u v : ℝ, |u - cen (rob σ 0)| < 1 / 3 ∧ u ≠ cen (rob σ 0) ∧
  |v - cen (rob σ 1)| < 1 / 3 ∧ v ≠ cen (rob σ 1) ∧
  s = st (V σ (u, Z) (v, Z) Z Z Z Z) (T σ none none (some (cen (rob σ 4), Z - 3 / 2)) none)

theorem adm_flip {σ : Bool} {Z h : ℝ} : Adm σ Z h (cen (rob σ 0), Z) ∧ Adm σ Z h (near σ Z) := ⟨.inl rfl, .inr (.inl rfl)⟩

theorem mix2 (c h h' β : ℝ) : partWay (c, h) (c, h') β = (c, h + β * (h' - h)) := by
  unfold partWay; exact Prod.ext (by simp) rfl

/-- The place at which a break line from the signal point for the far follower has the height `Z - 3/2`. -/
def stopPt (σ : Bool) (Z : ℝ) : ℝ × ℝ := partWay (far σ Z) (deepPt σ Z) (1 - 15 / (33 / 2 - dep))

theorem rate_bounds : 92 / 100 < 15 / (33 / 2 - dep) ∧ 15 / (33 / 2 - dep) < 93 / 100 := by
  obtain ⟨h1, h2⟩ := dep_bounds
  have : 0 < 33 / 2 - dep := by linarith
  exact ⟨by rw [lt_div_iff₀ this]; linarith, by rw [div_lt_iff₀ this]; linarith⟩

theorem stop_eq2 (σ : Bool) (Z : ℝ) : (stopPt σ Z).2 = Z - 3 / 2 := by
  obtain ⟨h1, h2⟩ := dep_bounds
  have h3 : (33 / 2 - dep) ≠ 0 := by intro h; linarith
  unfold stopPt partWay deepPt
  rw [far_eq]
  have := div_mul_cancel₀ (15 : ℝ) h3
  simp only
  linear_combination this

theorem scaled (σ : Bool) {r : ℝ} (h1 : 13 / 15 < r) (h2 : r < 17 / 15) (h3 : r ≠ 1) :
    |cen (rob σ 0) * r - cen (rob σ 0)| < 1 / 3 ∧ cen (rob σ 0) * r ≠ cen (rob σ 0) := by
  have h4 : r - 1 ≠ 0 := sub_ne_zero.2 h3
  rcases (cen_rob σ).1 with h | h <;> rw [h]
  · exact ⟨by rw [abs_lt]; constructor <;> linarith, fun e => h4 (by linarith)⟩
  · exact ⟨by rw [abs_lt]; constructor <;> linarith, fun e => h4 (by linarith)⟩

theorem stop_near (σ : Bool) (Z : ℝ) : |(stopPt σ Z).1 - cen (rob σ 0)| < 1 / 3 ∧ (stopPt σ Z).1 ≠ cen (rob σ 0) := by
  obtain ⟨h1, h2⟩ := rate_bounds
  have e : (stopPt σ Z).1 = cen (rob σ 0) * (14 / 15 + (1 - 15 / (33 / 2 - dep)) * (29 / 25 - 14 / 15)) := by
    unfold stopPt partWay deepPt
    rw [far_eq]; simp only; ring
  rw [e]
  exact scaled σ (by nlinarith) (by nlinarith) (fun h => by nlinarith)

/-- **One round**: a level state comes back `3/2` lower, with the halves exchanged; all robots but one complete a cycle. -/
theorem round {s : St} {σ : Bool} {Z : ℝ} (h : Level s σ Z) :
    ∃ s', Level s' (!σ) (Z - 3 / 2) ∧ Seg s s' fun j => j ≠ rob σ 5 := by
  obtain ⟨u, v, hu, hu', hv, hv', rfl⟩ := h
  set b := cen (rob σ 0) with hb
  set b' := cen (rob σ 1) with hb'
  have bb : |(b, Z).1 - cen (rob σ 0)| < 1 / 3 := by simp [hb]
  have bb' : |(b', Z).1 - cen (rob σ 1)| < 1 / 3 := by simp [hb']
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := rob_flip σ
  have b0 : cen (rob (!σ) 0) = b' := by rw [f0]
  have b1 : cen (rob (!σ) 1) = b := by rw [f1]
  set X : Option (ℝ × ℝ) := some (cen (rob σ 4), Z - 3 / 2) with hX
  have L : ∀ (p q : ℝ × ℝ) , p.2 = Z → q.2 = Z → ∀ j, (V σ p q Z Z Z Z j).2 = Z := by
    intro p q hp hq j
    rw [← rob_role σ j]
    generalize role σ j = k
    fin_cases k
    · show (V σ p q Z Z Z Z (rob σ 0)).2 = Z; rw [V0]; exact hp
    · show (V σ p q Z Z Z Z (rob σ 1)).2 = Z; rw [V1]; exact hq
    · show (V σ p q Z Z Z Z (rob σ 2)).2 = Z; rw [V2]
    · show (V σ p q Z Z Z Z (rob σ 3)).2 = Z; rw [V3]
    · show (V σ p q Z Z Z Z (rob σ 4)).2 = Z; rw [V4]
    · show (V σ p q Z Z Z Z (rob σ 5)).2 = Z; rw [V5]
  -- rule C leads the leaders home
  have a1 := seg_cycle (t := T σ none none X none) (cells_V (h₂ := Z) (h₃ := Z) (h₄ := Z) (h₅ := Z) hu hv) (i := rob σ 0) T0
    (dest_row (x := V σ (u, Z) (v, Z) Z Z Z Z) (cells_V hu hv) (L _ _ rfl rfl) ⟨rob σ 0, by rw [V0]; exact hu'⟩ _)
  rw [U0] at a1
  have a2 := seg_cycle (t := T σ none none X none) (cells_V (h₂ := Z) (h₃ := Z) (h₄ := Z) (h₅ := Z) bb hv) (i := rob σ 1) T1
    (dest_row (x := V σ (b, Z) (v, Z) Z Z Z Z) (cells_V bb hv) (L _ _ rfl rfl) ⟨rob σ 1, by rw [V1]; exact hv'⟩ _)
  rw [U1] at a2
  -- the signals for the near followers
  have nn := (near_near σ Z).1
  have nn' : |(near (!σ) Z).1 - cen (rob σ 1)| < 1 / 3 := by have := (near_near (!σ) Z).1; rwa [f0] at this
  have B' : ∀ h, Adm (!σ) Z h (b', Z) := fun h => .inl (by rw [b0])
  have B : ∀ h, Adm (!!σ) Z h (b, Z) := fun h => by rw [Bool.not_not]; exact .inl rfl
  have N : ∀ h, Adm (!!σ) Z h (near σ Z) := fun h => by rw [Bool.not_not]; exact .inr (.inl rfl)
  have a3 := seg_cycle (t := T σ none none X none) (cells_V (h₂ := Z) (h₃ := Z) (h₄ := Z) (h₅ := Z) bb bb') (i := rob σ 0) T0
    (dest_first (.inl rfl) (B' _))
  rw [U0] at a3
  have d4 := dest_first (σ := !σ) (Z := Z) (h₃ := Z) (.inl rfl) (N Z)
  rw [b0, ← V_swap, f0] at d4
  have a4 := seg_cycle (t := T σ none none X none) (cells_V (h₂ := Z) (h₃ := Z) (h₄ := Z) (h₅ := Z) nn bb') (i := rob σ 1) T1 d4
  rw [U1] at a4
  -- the near followers go to their rows
  have a5 := seg_cycle (t := T σ none none X none) (cells_V (h₂ := Z) (h₃ := Z) (h₄ := Z) (h₅ := Z) nn nn') (i := rob σ 2) T2
    (dest_near (.inl rfl) (.inr (.inl rfl)))
  rw [U2] at a5
  have d6 := dest_near (σ := !σ) (Z := Z) (h₃ := Z - 3 / 2) (.inr rfl) (N _)
  rw [← V_swap, f2] at d6
  have a6 := seg_cycle (t := T σ none none X none) (cells_V (h₂ := Z - 3 / 2) (h₃ := Z) (h₄ := Z) (h₅ := Z) nn nn') (i := rob σ 3) T3 d6
  rw [U3] at a6
  -- the leaders go home
  have a7 := seg_cycle (t := T σ none none X none) (cells_V (h₂ := Z - 3 / 2) (h₃ := Z - 3 / 2) (h₄ := Z) (h₅ := Z) nn nn')
    (i := rob σ 0) T0 (dest_home (.inr rfl) (.inr (.inl rfl)))
  rw [U0] at a7
  have d8 := dest_home (σ := !σ) (Z := Z) (h₃ := Z - 3 / 2) (.inr rfl) (B _)
  rw [← V_swap, f0] at d8
  have a8 := seg_cycle (t := T σ none none X none) (cells_V (h₂ := Z - 3 / 2) (h₃ := Z - 3 / 2) (h₄ := Z) (h₅ := Z) bb nn')
    (i := rob σ 1) T1 d8
  rw [U1] at a8
  -- the signal for the far follower without a target
  have d9 := dest_second (σ := !σ) (Z := Z) (h₃ := Z - 3 / 2) (.inr rfl) (B _)
  rw [b0, ← V_swap, f0] at d9
  have a9 := seg_cycle (t := T σ none none X none) (cells_V (h₂ := Z - 3 / 2) (h₃ := Z - 3 / 2) (h₄ := Z) (h₅ := Z) bb bb')
    (i := rob σ 1) T1 d9
  rw [U1] at a9
  have ff : |(far (!σ) Z).1 - cen (rob σ 1)| < 1 / 3 := by
    have := Adm.near (σ := !σ) (h := Z - 3 / 2) (Z := Z) (.inr (.inr ⟨rfl, rfl⟩)); rwa [f0] at this
  -- it looks, with a stop `1/2` above its row
  have d10 := dest_far (σ := !σ) (Z := Z) (h₃ := Z - 3 / 2) (.inr rfl) (B _)
  rw [← V_swap, f4] at d10
  have a10 := seg_look (t := T σ none none X none) (cells_V (h₂ := Z - 3 / 2) (h₃ := Z - 3 / 2) (h₄ := Z) (h₅ := Z) bb ff)
    (i := rob σ 5) T5 d10 (6 / 7) (.inr ⟨by norm_num, by norm_num, by
      rw [V5]; simp only; rw [show Z - 7 / 2 - Z = -(7 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]; norm_num⟩)
  rw [V5, mix2, W5] at a10
  -- the old target makes the places unsound
  have a11 := seg_progress (t := T σ none none X (some (cen (rob σ 5), Z + 6 / 7 * (Z - 7 / 2 - Z))))
    (cells_V (h₂ := Z - 3 / 2) (h₃ := Z - 3 / 2) (h₄ := Z) (h₅ := Z) bb ff) (i := rob σ 4) T4 (β := 7 / 15) (by norm_num) (by norm_num)
  rw [V4, mix2, U4, show Z + 7 / 15 * (Z - 3 / 2 - Z) = Z - 7 / 10 by ring] at a11
  set Y : Option (ℝ × ℝ) := some (cen (rob σ 5), Z + 6 / 7 * (Z - 7 / 2 - Z)) with hY
  -- both leaders break, and are stopped at the height of the near followers
  have hc12 := cells_V (σ := σ) (p := (b, Z)) (q := far (!σ) Z) (h₂ := Z - 3 / 2) (h₃ := Z - 3 / 2) (h₄ := Z - 7 / 10) (h₅ := Z) bb ff
  obtain ⟨db1, db2⟩ := dep_bounds
  obtain ⟨rb1, rb2⟩ := rate_bounds
  have fy : (far (!σ) Z).2 = Z - dep := by rw [far_eq]
  obtain ⟨d12, d13⟩ := dest_out hc12 (.inl ⟨rfl, rfl⟩) (by linarith) (by show Z - 3 / 2 ≤ Z; linarith) (by rw [fy]; linarith)
  have a12 := seg_look (t := T σ none none X Y) hc12 (i := rob σ 0) T0 d12 (1 / 11) (.inr ⟨by norm_num, by norm_num, by
      rw [V0]; show 1 / 8 ≤ 1 / 11 * |Z - 33 / 2 - Z|
      rw [show Z - 33 / 2 - Z = -(33 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]; norm_num⟩)
  rw [V0, W0] at a12
  have e12 : partWay (b, Z) (deepPt σ Z) (1 / 11) = (b * (1 + 4 / 275), Z - 3 / 2) := by
    unfold partWay deepPt; exact Prod.ext (by simp only; rw [← hb]; ring) (by simp only; ring)
  rw [e12] at a12
  have a13 := seg_look (t := T σ (some (b * (1 + 4 / 275), Z - 3 / 2)) none X Y) hc12 (i := rob σ 1) T1 d13
    (1 - 15 / (33 / 2 - dep)) (.inr ⟨by linarith, by linarith, by
      rw [V1, fy]; show 1 / 8 ≤ _ * |Z - 33 / 2 - (Z - dep)|
      rw [show Z - 33 / 2 - (Z - dep) = -(33 / 2 - dep) by ring, abs_neg, abs_of_pos (by linarith), sub_mul,
        div_mul_cancel₀ _ (by intro h; linarith)]
      linarith⟩)
  rw [V1, W1] at a13
  change Seg _ (st _ (T σ _ (some (stopPt (!σ) Z)) X Y)) _ at a13
  -- the far followers come to the height of the near ones
  have a14 := seg_arrive (t := T σ (some (b * (1 + 4 / 275), Z - 3 / 2)) (some (stopPt (!σ) Z)) X Y) hc12 (i := rob σ 4) T4
  rw [U4, W4] at a14
  have a15 := seg_progress (t := T σ (some (b * (1 + 4 / 275), Z - 3 / 2)) (some (stopPt (!σ) Z)) none Y)
    (cells_V (h₂ := Z - 3 / 2) (h₃ := Z - 3 / 2) (h₄ := Z - 3 / 2) (h₅ := Z) bb ff) (i := rob σ 5) T5 (β := 1 / 2) (by norm_num) (by norm_num)
  rw [V5, mix2, U5, show Z + 1 / 2 * (Z + 6 / 7 * (Z - 7 / 2 - Z) - Z) = Z - 3 / 2 by ring] at a15
  -- the leaders arrive: a level row
  have s0 := scaled σ (r := 1 + 4 / 275) (by norm_num) (by norm_num) (by norm_num)
  have a16 := seg_arrive (t := T σ (some (b * (1 + 4 / 275), Z - 3 / 2)) (some (stopPt (!σ) Z)) none Y)
    (cells_V (h₂ := Z - 3 / 2) (h₃ := Z - 3 / 2) (h₄ := Z - 3 / 2) (h₅ := Z - 3 / 2) bb ff) (i := rob σ 0) T0
  rw [U0, W0] at a16
  have a17 := seg_arrive (t := T σ none (some (stopPt (!σ) Z)) none Y)
    (cells_V (h₂ := Z - 3 / 2) (h₃ := Z - 3 / 2) (h₄ := Z - 3 / 2) (h₅ := Z - 3 / 2) (p := (b * (1 + 4 / 275), Z - 3 / 2)) s0.1 ff)
    (i := rob σ 1) T1
  rw [U1, W1] at a17
  have sn := stop_near (!σ) Z
  have se : stopPt (!σ) Z = ((stopPt (!σ) Z).1, Z - 3 / 2) := Prod.ext rfl (stop_eq2 _ _)
  refine ⟨st (V σ (b * (1 + 4 / 275), Z - 3 / 2) (stopPt (!σ) Z) (Z - 3 / 2) (Z - 3 / 2) (Z - 3 / 2) (Z - 3 / 2)) (T σ none none none Y),
    ⟨(stopPt (!σ) Z).1, b * (1 + 4 / 275), sn.1, sn.2, by rw [f1]; exact s0.1, by rw [f1]; exact s0.2, ?_⟩, ?_⟩
  · rw [V_swap, T_swap, ← se, f4, hY, show Z + 6 / 7 * (Z - 7 / 2 - Z) = Z - 3 / 2 - 3 / 2 by ring]
  · have c1 := (a1.trans a2 (M := fun j => j = rob σ 0 ∨ j = rob σ 1) fun _ h => h)
    have c2 := (c1.trans a3 (M := fun j => j = rob σ 0 ∨ j = rob σ 1) fun _ h => .inl h).trans a4
      (M := fun j => j = rob σ 0 ∨ j = rob σ 1) fun _ h => .inl h
    have c3 := (c2.trans a5 (M := fun j => (j = rob σ 0 ∨ j = rob σ 1) ∨ j = rob σ 2) fun _ h => h).trans a6
      (M := fun j => ((j = rob σ 0 ∨ j = rob σ 1) ∨ j = rob σ 2) ∨ j = rob σ 3) fun _ h => h
    have c4 := (((c3.trans a7 fun _ h => .inl h).trans a8 fun _ h => .inl h).trans a9 fun _ h => .inl h).trans a10
      (M := fun j => ((j = rob σ 0 ∨ j = rob σ 1) ∨ j = rob σ 2) ∨ j = rob σ 3) fun _ h => .inl h
    have c5 := (((c4.trans a11 fun _ h => .inl h).trans a12 fun _ h => .inl h).trans a13 fun _ h => .inl h).trans a14
      (M := fun j => (((j = rob σ 0 ∨ j = rob σ 1) ∨ j = rob σ 2) ∨ j = rob σ 3) ∨ j = rob σ 4) fun _ h => h
    refine ((c5.trans a15 fun _ h => .inl h).trans a16 fun _ h => .inl h).trans a17 fun j hj => .inl ?_
    revert hj; revert j; clear * -; revert σ; decide

/-! ## The start -/

/-- The start of leader `0`: on the line from its signal point for the far follower to the point of the break, a little
above the signal point and above `Z`. -/
def startPt (σ : Bool) (Z : ℝ) : ℝ × ℝ := (cen (rob σ 0) * (2783 / 3000), Z + (33 / 80 - 41 / 40 * dep))

theorem start_near (σ : Bool) (Z : ℝ) : |(startPt σ Z).1 - cen (rob σ 0)| < 1 / 3 :=
  (scaled σ (r := 2783 / 3000) (by norm_num) (by norm_num) (by norm_num)).1

theorem start_stop (σ : Bool) (Z : ℝ) :
    partWay (startPt σ Z) (deepPt σ Z) (1 - 40 / 41 * (15 / (33 / 2 - dep))) = stopPt σ Z := by
  unfold stopPt partWay deepPt startPt
  rw [far_eq]
  exact Prod.ext (by simp only; ring) (by simp only; ring)

theorem start_far (σ : Bool) (Z : ℝ) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (startPt σ Z) (stopPt σ Z) β = far σ Z := by
  obtain ⟨h1, h2⟩ := rate_bounds
  have h3 : 0 < 41 / 40 - 15 / (33 / 2 - dep) := by linarith
  have h4 := div_mul_cancel₀ (1 / 40 : ℝ) h3.ne'
  refine ⟨1 / 40 / (41 / 40 - 15 / (33 / 2 - dep)), by positivity, by rw [div_le_one h3]; linarith, ?_⟩
  generalize 1 / 40 / (41 / 40 - 15 / (33 / 2 - dep)) = β at h4
  unfold stopPt partWay deepPt startPt
  rw [far_eq]
  generalize 15 / (33 / 2 - dep) = k at h4
  exact Prod.ext (by simp only; linear_combination cen (rob σ 0) * (17 / 75) * h4)
    (by simp only; linear_combination -(33 / 2 - dep) * h4)

/-- The start of the run: the near followers are `3/2` below the far ones. -/
def X₀ : Fin 6 → ℝ × ℝ := V true (startPt true 0) (startPt false 0) (0 - 3 / 2) (0 - 3 / 2) 0 0

theorem cells_start : Cells X₀ := cells_V (start_near true 0) (start_near false 0)

/-- From the start, where all robots wait, events on the grid lead to the first level state. -/
theorem first_level : ∃ s, Level s true (0 - 3 / 2) ∧ Seg (st X₀ fun _ => none) s fun _ => False := by
  have e0 : (fun _ => none : Fin 6 → Option (ℝ × ℝ)) = T true none none none none := by
    funext j; fin_cases j <;> rfl
  obtain ⟨db1, db2⟩ := dep_bounds
  obtain ⟨rb1, rb2⟩ := rate_bounds
  have hs : ∀ σ, (startPt σ 0).2 = 33 / 80 - 41 / 40 * dep := fun σ => zero_add _
  have n0 : |(startPt true 0).1 - cen (rob true 0)| < 1 / 3 := start_near true 0
  have n1 : |(startPt false 0).1 - cen (rob true 1)| < 1 / 3 := start_near false 0
  have f0 : |(far true 0).1 - cen (rob true 0)| < 1 / 3 := Adm.near (h := 0 - 3 / 2) (.inr (.inr ⟨rfl, rfl⟩))
  have f1 : |(far false 0).1 - cen (rob true 1)| < 1 / 3 := Adm.near (σ := false) (h := 0 - 3 / 2) (.inr (.inr ⟨rfl, rfl⟩))
  have g1 : ∀ σ, Adm σ 0 (0 - 3 / 2) (far σ 0) := fun σ => .inr (.inr ⟨rfl, rfl⟩)
  -- both leaders break
  obtain ⟨d1, d2⟩ := dest_out (σ := true) (Z := 0) (h₄ := 0) cells_start (.inr (by rw [hs]; linarith)) (by norm_num)
    (by rw [hs]; linarith) (by rw [hs]; linarith)
  have far_ok : ∀ σ : Bool, 1 - 40 / 41 * (15 / (33 / 2 - dep)) = 1 ∨ 0 ≤ 1 - 40 / 41 * (15 / (33 / 2 - dep)) ∧
      1 - 40 / 41 * (15 / (33 / 2 - dep)) < 1 ∧
        1 / 8 ≤ (1 - 40 / 41 * (15 / (33 / 2 - dep))) * |(deepPt σ 0).2 - (startPt σ 0).2| := by
    intro σ
    refine .inr ⟨by linarith, by linarith, ?_⟩
    rw [hs]
    show _ ≤ _ * |0 - 33 / 2 - (33 / 80 - 41 / 40 * dep)|
    rw [show 0 - 33 / 2 - (33 / 80 - 41 / 40 * dep) = -(41 / 40 * (33 / 2 - dep)) by ring, abs_neg, abs_of_pos (by linarith)]
    have := div_mul_cancel₀ (15 : ℝ) (show 33 / 2 - dep ≠ 0 by intro h; linarith)
    have e : (1 - 40 / 41 * (15 / (33 / 2 - dep))) * (41 / 40 * (33 / 2 - dep)) = 41 / 40 * (33 / 2 - dep) - 15 := by
      linear_combination -this
    rw [e]; linarith
  have a1 := seg_look (t := T true none none none none) cells_start (i := rob true 0) T0 d1 _ (by
    show _ ∨ _ ∧ _ ∧ 1 / 8 ≤ _ * |_ - (V _ _ _ _ _ _ _ (rob true 0)).2|; rw [V0]; exact far_ok true)
  rw [show X₀ (rob true 0) = startPt true 0 from V0, start_stop, W0] at a1
  have a2 := seg_look (t := T true (some (stopPt true 0)) none none none) cells_start (i := rob true 1) T1 d2 _ (by
    show _ ∨ _ ∧ _ ∧ 1 / 8 ≤ _ * |_ - (V _ _ _ _ _ _ _ (rob true 1)).2|; rw [V1]; exact far_ok false)
  rw [show X₀ (rob true 1) = startPt false 0 from V1, show deepPt (!true) 0 = deepPt false 0 from rfl, start_stop, W1] at a2
  -- they pass their signal points
  obtain ⟨β, b0, b1, e3⟩ := start_far true 0
  have a3 := seg_progress (t := T true (some (stopPt true 0)) (some (stopPt false 0)) none none) cells_start (i := rob true 0) T0 b0 b1
  rw [show X₀ (rob true 0) = startPt true 0 from V0, e3] at a3
  unfold X₀ at a3
  rw [U0] at a3
  obtain ⟨β', b0', b1', e4⟩ := start_far false 0
  have a4 := seg_progress (t := T true (some (stopPt true 0)) (some (stopPt false 0)) none none)
    (cells_V (σ := true) (h₂ := 0 - 3 / 2) (h₃ := 0 - 3 / 2) (h₄ := 0) (h₅ := 0) f0 n1) (i := rob true 1) T1 b0' b1'
  rw [V1, e4, U1] at a4
  -- the far followers obey
  have a5 := seg_look (t := T true (some (stopPt true 0)) (some (stopPt false 0)) none none)
    (cells_V (σ := true) (h₂ := 0 - 3 / 2) (h₃ := 0 - 3 / 2) (h₄ := 0) (h₅ := 0) f0 f1) (i := rob true 4) T4
    (dest_far (σ := true) (Z := 0) (.inr rfl) (g1 false)) (6 / 7) (.inr ⟨by norm_num, by norm_num, by
      rw [V4]; show 1 / 8 ≤ 6 / 7 * |(0 : ℝ) - 7 / 2 - 0|
      rw [show (0 : ℝ) - 7 / 2 - 0 = -(7 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]; norm_num⟩)
  rw [V4, mix2, W4] at a5
  have d6 := dest_far (σ := false) (Z := 0) (h₃ := 0 - 3 / 2) (.inr rfl) (g1 true)
  rw [V_swap] at d6
  have a6 := seg_look (t := T true (some (stopPt true 0)) (some (stopPt false 0)) (some (cen (rob true 4), 0 + 6 / 7 * (0 - 7 / 2 - 0))) none)
    (cells_V (σ := true) (h₂ := 0 - 3 / 2) (h₃ := 0 - 3 / 2) (h₄ := 0) (h₅ := 0) f0 f1) (i := rob true 5) T5 d6 (3 / 7)
    (.inr ⟨by norm_num, by norm_num, by
      rw [V5]; show 1 / 8 ≤ 3 / 7 * |(0 : ℝ) - 7 / 2 - 0|
      rw [show (0 : ℝ) - 7 / 2 - 0 = -(7 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]; norm_num⟩)
  rw [V5, show ((cen (rob false 4), 0 - 7 / 2) : ℝ × ℝ) = (cen (rob true 5), 0 - 7 / 2) from rfl, mix2, W5,
    show (0 : ℝ) + 3 / 7 * (0 - 7 / 2 - 0) = 0 - 3 / 2 by ring] at a6
  have a7 := seg_arrive (t := T true (some (stopPt true 0)) (some (stopPt false 0)) (some (cen (rob true 4), 0 + 6 / 7 * (0 - 7 / 2 - 0)))
    (some (cen (rob true 5), 0 + 3 / 7 * (0 - 7 / 2 - 0))))
    (cells_V (σ := true) (h₂ := 0 - 3 / 2) (h₃ := 0 - 3 / 2) (h₄ := 0) (h₅ := 0) f0 f1) (i := rob true 5) T5
  rw [U5, W5, show (0 : ℝ) + 3 / 7 * (0 - 7 / 2 - 0) = 0 - 3 / 2 by ring] at a7
  have a8 := seg_progress (t := T true (some (stopPt true 0)) (some (stopPt false 0)) (some (cen (rob true 4), 0 + 6 / 7 * (0 - 7 / 2 - 0))) none)
    (cells_V (σ := true) (h₂ := 0 - 3 / 2) (h₃ := 0 - 3 / 2) (h₄ := 0) (h₅ := 0 - 3 / 2) f0 f1) (i := rob true 4) T4 (β := 1 / 2)
    (by norm_num) (by norm_num)
  rw [V4, mix2, U4, show (0 : ℝ) + 1 / 2 * (0 + 6 / 7 * (0 - 7 / 2 - 0) - 0) = 0 - 3 / 2 by ring] at a8
  -- the leaders arrive
  have s0 := stop_near true 0
  have s1 : |(stopPt false 0).1 - cen (rob true 1)| < 1 / 3 ∧ (stopPt false 0).1 ≠ cen (rob true 1) := stop_near false 0
  have a9 := seg_arrive (t := T true (some (stopPt true 0)) (some (stopPt false 0)) (some (cen (rob true 4), 0 + 6 / 7 * (0 - 7 / 2 - 0))) none)
    (cells_V (σ := true) (h₂ := 0 - 3 / 2) (h₃ := 0 - 3 / 2) (h₄ := 0 - 3 / 2) (h₅ := 0 - 3 / 2) f0 f1) (i := rob true 0) T0
  rw [U0, W0] at a9
  have a10 := seg_arrive (t := T true none (some (stopPt false 0)) (some (cen (rob true 4), 0 + 6 / 7 * (0 - 7 / 2 - 0))) none)
    (cells_V (σ := true) (h₂ := 0 - 3 / 2) (h₃ := 0 - 3 / 2) (h₄ := 0 - 3 / 2) (h₅ := 0 - 3 / 2) s0.1 f1) (i := rob true 1) T1
  rw [U1, W1] at a10
  refine ⟨st (V true (stopPt true 0) (stopPt false 0) (0 - 3 / 2) (0 - 3 / 2) (0 - 3 / 2) (0 - 3 / 2))
      (T true none none (some (cen (rob true 4), 0 + 6 / 7 * (0 - 7 / 2 - 0))) none),
    ⟨(stopPt true 0).1, (stopPt false 0).1, s0.1, s0.2, s1.1, s1.2, ?_⟩, ?_⟩
  rotate_left
  · rw [e0]
    exact (((((((a1.next a2).next a3).next a4).next a5).next a6).next a7).next a8).next a9 |>.next a10
  · have p0 : stopPt true 0 = ((stopPt true 0).1, 0 - 3 / 2) := Prod.ext rfl (stop_eq2 _ _)
    have p1 : stopPt false 0 = ((stopPt false 0).1, 0 - 3 / 2) := Prod.ext rfl (stop_eq2 _ _)
    rw [← p0, ← p1, show (0 : ℝ) + 6 / 7 * (0 - 7 / 2 - 0) = 0 - 3 / 2 - 3 / 2 by ring]

/-! ## The run for ever -/

/-- On a level state the colours are not separated by any parallel lines. -/
theorem level_mixed {s : St} {σ : Bool} {Z : ℝ} (h : Level s σ Z) (a : Fin 2 → ℝ) :
    ¬ Survey.Separation.SeparatedAt C (Survey.Separation.ParallelLines a) fun i => (s.conf i).1.1 := by
  obtain ⟨u, v, hu, -, hv, -, rfl⟩ := h
  rintro ⟨_, R, hR, hdis, hmem⟩
  have hc : Cells (V σ (u, Z) (v, Z) Z Z Z Z) := cells_V hu hv
  have hZ : ∀ j, (V σ (u, Z) (v, Z) Z Z Z Z j).2 = Z := by
    intro j
    rw [← rob_role σ j]
    generalize role σ j = k
    fin_cases k
    · show (V σ (u, Z) (v, Z) Z Z Z Z (rob σ 0)).2 = Z; rw [V0]
    · show (V σ (u, Z) (v, Z) Z Z Z Z (rob σ 1)).2 = Z; rw [V1]
    · show (V σ (u, Z) (v, Z) Z Z Z Z (rob σ 2)).2 = Z; rw [V2]
    · show (V σ (u, Z) (v, Z) Z Z Z Z (rob σ 3)).2 = Z; rw [V3]
    · show (V σ (u, Z) (v, Z) Z Z Z Z (rob σ 4)).2 = Z; rw [V4]
    · show (V σ (u, Z) (v, Z) Z Z Z Z (rob σ 5)).2 = Z; rw [V5]
  have at_ : ∀ j, ¬ IsLd j → plc (V σ (u, Z) (v, Z) Z Z Z Z) j = pt (U j) Z := fun j hj => by
    unfold plc pl; rw [hZ, hc.foll j hj, sub_self, add_zero]
  obtain ⟨b₀, e0⟩ := hR 0
  obtain ⟨b₂, e2⟩ := hR 2
  have m0 : plc (V σ (u, Z) (v, Z) Z Z Z Z) 0 ∈ R 2 := hmem 0
  have m5 : plc (V σ (u, Z) (v, Z) Z Z Z Z) 5 ∈ R 2 := hmem 5
  have m1 : plc (V σ (u, Z) (v, Z) Z Z Z Z) 1 ∈ R 0 := hmem 1
  rw [at_ 0 (by decide), e2] at m0
  rw [at_ 5 (by decide), e2] at m5
  rw [at_ 1 (by decide), e0] at m1
  have k0 : a 0 * pt (U 0) Z 0 + a 1 * pt (U 0) Z 1 = b₂ := m0
  have k5 : a 0 * pt (U 5) Z 0 + a 1 * pt (U 5) Z 1 = b₂ := m5
  have k1 : a 0 * pt (U 1) Z 0 + a 1 * pt (U 1) Z 1 = b₀ := m1
  rw [pt_zero, pt_one] at k0 k5 k1
  have u0 : U 0 = -(5 / 2) := rfl
  have u5 : U 5 = 5 / 2 := rfl
  rw [u0] at k0
  rw [u5] at k5
  have a0 : a 0 = 0 := by linarith
  have hb : b₀ = b₂ := by rw [a0] at k1 k0; linarith
  exact Set.disjoint_left.1 (hdis (show (0 : Fin 3) ≠ 2 by decide)) (e0 ▸ m1) (by rw [e2, ← hb]; exact m1)

/-- **A fair run from an idle start that stays on the grid for ever and never separates the colours.** -/
theorem bad_run : ∃ r : SepERun (axesAt (1 / 8)) program (wd cells_start).1 (wd cells_start).junk,
    EAdmitted (axesAt (1 / 8)) (wd cells_start).1 r ∧
      (∀ t, IsGrid 6 1 0 (Finset.univ.image (r.posAt t))) ∧ ∀ T, ¬ asyncGoal.holdsFrom C r.posAt T := by
  obtain ⟨s₁, h1, h0⟩ := first_level
  have two : ∀ s, (∃ σ Z, Level s σ Z) → ∃ s', (∃ σ Z, Level s' σ Z) ∧ Seg s s' fun _ => True := by
    rintro s ⟨σ, Z, h⟩
    obtain ⟨s', h', a⟩ := round h
    obtain ⟨s'', h'', a'⟩ := round h'
    refine ⟨s'', ⟨_, _, h''⟩, a.trans a' fun j _ => ?_⟩
    revert j; clear * -; revert σ; decide
  obtain ⟨m, S, hS0, hS, hg, hf, hA⟩ := forever two h0 ⟨_, _, h1⟩
  let r : SepERun (axesAt (1 / 8)) program (wd cells_start).1 (wd cells_start).junk :=
    ⟨startConf (axesAt (1 / 8)) (wd cells_start).1, fun t => (m t).1, fun t => stopAdv (m t).2⟩
  have hst : ∀ t, r.state t = S t := by
    intro t
    induction t with
    | zero => rw [hS0]; rfl
    | succ t ih =>
      rw [hS, ← ih]; rfl
  have hpos : ∀ t, r.posAt t = fun i => ((S t).conf i).1.1 := fun t => by
    funext i; rw [← hst]; rfl
  refine ⟨r, ⟨rfl, fun i T => ?_, fun t => stopAdv_ok (1 / 8) (m t).2⟩, fun t => by rw [hpos]; exact hg t, ?_⟩
  · obtain ⟨t, ht, a, y, b⟩ := hf i T
    exact ⟨t, ht, a, y, by rw [hst]; exact b⟩
  · rintro T ⟨a, -, hstay, hsep⟩
    obtain ⟨t, ht, σ, Z, hL⟩ := hA T
    rw [← hstay t ht, hpos] at hsep
    exact level_mixed hL a hsep

end Drift

end Service


/-- **`P7_service` is false** for the sixth revision: a grid that stays does not lead to separated colours. -/
theorem not_P7_service : ¬ P7_service := by
  rintro ⟨C₀, h⟩
  obtain ⟨r, hr, hg, hno⟩ := Service.Drift.bad_run
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (C₀ * epochs (1 / 8) (Service.Drift.wd Service.Drift.cells_start).1) 0
  exact hno T (h (1 / 8) (by norm_num) (Service.Drift.wd Service.Drift.cells_start) (by show 5 ≤ 6; norm_num)
    (by show ∃ i j, Service.Drift.C i ≠ Service.Drift.C j; exact ⟨0, 1, by decide⟩) r hr 0 1 0 (fun t _ => hg t) T hT)

/-- **The sixth revision does not separate every world**, whatever the time. -/
theorem not_P7_main : ¬ P7_main := by
  rintro ⟨C₀, h⟩
  obtain ⟨r, hr, -, hno⟩ := Service.Drift.bad_run
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (C₀ * epochs (1 / 8) (Service.Drift.wd Service.Drift.cells_start).1) 0
  exact hno T ((h (1 / 8) (by norm_num) (Service.Drift.wd Service.Drift.cells_start)).2 r hr T hT)

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six
