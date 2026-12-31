module

public import MobilityMatters.Survey.PatternSequences.Lights.EventSteps
public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricPlan
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S4: symmetric starts, non-central sequences (design B)

Hub task #6867.  **Theorem 17 of [Das2020Luminous] (p. 90595) for `q(start) > 1` and non-central
sequences, by a different algorithm; Algorithms 1 to 9 (pp. 90585-90594) are NOT FORMALISED.**
This file has the rule, its equivariance and its colour count, the phase statements as `Prop`s, and
the proof that the result follows from them.  The phase statements are not proved here, so the result
is not proved yet.

**The rule** (`Ans`, `prog`).  The set-up colours the symmetricity classes by their `rank`; nobody
moves while a robot is `off`.  The first class, the *frame*, never moves: it gives the centre, `q`
sectors, and in every sector a complex coordinate with the frame point at 1.  The second class (and
every class that is left over) are the *leaders*; the others are *groups*, each with its own colour
for ever.  A `Plan` (`SymmetricPlan.lean`) gives the place of each group and of the leaders for every
pattern.  The leaders signal pattern `i` by standing at level `i` of a direction `dir`.  Then, in
turn: the leaders cross at that level to the lane of their next place and the groups go to their
places; the frame shows `done`; the leaders go down their lane, and the pattern is formed; the leaders
turn to `up` and go up the same lane to the level of the next pattern; the frame shows `form`.  Lanes
of different places are disjoint and levels are distinct, so a leader that is stopped on its way still
tells the pattern.  A sector is convex, so a stopped robot stays in its sector and its destination
does not change.

**Stale looks.**  The guard of a phase reads only robots that do not act in that phase, or a condition
that stays true until its last robot has acted (hence "or some leader is `up`" in `turn`).  At the end
of a phase every pending decision is "keep the colour, stay" (`Quiet`).

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| colours: in place of `Λ`, p. 90584 | `Col`, `card_col` | DEFINED, PROVED |
| the rule, in place of Algorithms 1 to 9, pp. 90585-90594 | `Ans`, `prog` | DEFINED |
| the rule commutes with direct similarities (chirality only) | `Ans.mv` | PROVED |
| robots do not see multiplicity, p. 90580, footnote 1 | `prog_readsPairs` | PROVED |
| the palette has `g + μ + 5` colours, `off` counted | `prog_c` | PROVED |
| P0, set-up, in place of Lemma 3 | `SetUp`, `SetUps` | STATED ONLY |
| P1, first signal (Lemma 4, start) | `Signal` | STATED ONLY |
| P2, all groups but the leaders in place, in place of Lemmas 8, 12, 15 | `Place` | STATED ONLY |
| P3, the leaders complete the pattern (Lemma 15, last case) | `Finish` | STATED ONLY |
| P4, identification of the next pattern (Lemma 4) | `Identify` | STATED ONLY |
| P5, the state at the end of P3 shows the pattern | `Shows` | STATED ONLY |
| P6, good plans exist (`SymmetricPlan.lean`) | `PlansExist` | STATED ONLY |
| P7, `α ≥ 2`, `n = α q`, and `q` divides `q(S_i)` and `size(S_i)` | `Counts` | STATED ONLY |
| ranks number the classes (`ClassRank.lean`) | `Ranks` | PROVED there (`ranks`) |
| one instance is solved, from P0 to P5 | `solves_of_phases` | PROVED (it assumes P0 to P5) |
| Theorem 17, p. 90595, `q(start) > 1`, no central pattern | `Target`; `target_of` | STATED ONLY; PROVED (CONDITIONAL: `Ranks`, P0 to P7) |
| at most `α(start) + μ(S) + 3` colours, cf. eq. (1) | `TargetColours`; `targetColours_of` | STATED ONLY; PROVED (CONDITIONAL: `Ranks`, P0 to P7) |

## Why not Algorithms 1 to 9

These points were found by reading the paper; they are arguments, not Lean refutations.
* *Coloring Property 6* (p. 90584) fails for the colouring `Λ*` of the paper: with `q = 2` and
  `S = ⟨{±1, ±2i}, {±1, ±3i}⟩` the two patterns without the GOLD class are equal, so a leader that
  stopped on its way cannot tell which pattern comes next.
* *Algorithms 8 and 9* (pp. 90593-90594) deadlock if `up_j > 0`: the first robot that turns WHITE-F
  becomes the reference circle itself, and the destination circle moves.  (Seen in a run of the printed
  lines too.)
* *Separation* (Algorithms 5 and 6, p. 90588) moves the smallest class inward when the smallest circle
  has two classes, which changes the reference circle, against p. 90585.
* *Rotation* (Algorithm 7, pp. 90589, 90593): a robot stopped on a straight move is inside its circle,
  so "in-rotation" fails; and no phase applies when only the leaders are left to rotate.
* *The signal `f(S_i)`* (p. 90584) depends on `S` only, but the start is arbitrary; if the start is
  wider than `f(S_0)`, the leaders move inward and are not on the smallest enclosing circle.

## Simulation (no part of the proof)

Look, Compute and Move as separate events, moves stopped anywhere after `δ`, schedules synchronous,
random and with one slow robot, `q = 2, 3, 4`.  From painted states: 135 runs, no failure.  From all
robots `off`, set-up included: 90 runs, no failure, and the painted colours and unmoved points were
checked in every run.  Rules changed on purpose fail: no waiting for `off` robots, no waiting in `turn`,
no test of the groups in `formDone`.  *Limit:* a weaker level test in `doneForm` (any level in place of
the next one) was not caught, so the runs say nothing about the need for that test.

Import closure: 58 of 60 (`EventSteps.lean` alone has 56).  Axioms: `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps

noncomputable section

open Classical

/-- The colours: `off`; the frame class shows `init`, `form` or `done k`; the leaders show `up` or
`down`; every other group `j` keeps its own colour. -/
inductive Col (g μ : ℕ) where
  | off | init | form | up | down
  | done (k : Fin μ)
  | grp (j : Fin g)
  deriving DecidableEq, Fintype

variable {g μ m n : ℕ}

/-- The colours of the frame class. -/
def Col.frame : Col g μ → Prop
  | .init | .form | .done _ => True
  | _ => False

/-- The colours of the leaders. -/
def Col.leader : Col g μ → Prop
  | .up | .down => True
  | _ => False

/-! ### What a robot sees -/

/-- What a robot sees: the set of the occupied pairs (point, colour). -/
abbrev Seen (g μ : ℕ) := Finset (P × Col g μ)

/-- The points of the frame class. -/
def framePts (V : Seen g μ) : Finset P := (V.filter fun a => a.2.frame).image Prod.fst

/-- `x` has the coordinate `z` in the sector of the point `k` of the frame class. -/
def Loc (V : Seen g μ) (x : P) (z : ℂ) (k : P) : Prop :=
  k ∈ framePts V ∧ z ∈ Cone (framePts V).card ∧
    rel (centroid (framePts V)) x = z * rel (centroid (framePts V)) k

/-- `x` has the coordinate `z` in its sector. -/
def Is (V : Seen g μ) (x : P) (z : ℂ) : Prop := ∃ k, Loc V x z k

/-- `D` is the point with coordinate `w` in the sector of `x`. -/
def Dest (V : Seen g μ) (x : P) (w : ℂ) (D : P) : Prop :=
  ∃ z k, Loc V x z k ∧ rel (centroid (framePts V)) D = w * rel (centroid (framePts V)) k

/-- Nobody is `off`, and the whole frame class shows `l`. -/
def FrameShows (V : Seen g μ) (l : Col g μ) : Prop :=
  (∀ a ∈ V, a.2 ≠ .off) ∧ ∀ a ∈ V, a.2.frame → a.2 = l

/-- All leaders show `l` at coordinate `w`. -/
def LeadersAt (V : Seen g μ) (l : Col g μ) (w : ℂ) : Prop :=
  ∀ a ∈ V, a.2.leader → a.2 = l ∧ Is V a.1 w

/-- Every group `j` that is present is at coordinate `t j`. -/
def GroupsAt (V : Seen g μ) (t : Fin g → ℂ) : Prop :=
  ∀ a ∈ V, ∀ j, a.2 = .grp j → Is V a.1 (t j)

/-- The first class is the frame, the second one leads, the next ones are the groups, and the
classes that are left join the leaders. -/
def role (g μ : ℕ) (r : ℕ) : Col g μ :=
  if r = 0 then .init else if h : 2 ≤ r ∧ r - 2 < g then .grp ⟨r - 2, h.2⟩ else .up

/-- **The rule**: robot at `x` with colour `l` may take the colour `l'` and go to `D`. -/
inductive Ans (p : Plan m g μ) (V : Seen g μ) (x : P) : Col g μ → Col g μ → P → Prop
  /-- set-up: colours by the rank of the class; nobody moves while a robot is `off` -/
  | paint (h : (V.image Prod.fst).Nonempty) : Ans p V x .off (role g μ (rank (V.image Prod.fst) x)) x
  /-- first signal -/
  | upInit {D : P} (h : FrameShows V .init) (hD : Dest V x (p.above p.first p.first) D) :
      Ans p V x .up .up D
  | initForm (h : ∀ a ∈ V, a.2 ≠ .off) (hL : LeadersAt V .up (p.above p.first p.first)) :
      Ans p V x .init .form x
  /-- formation: the leaders cross at the level of the pattern, the groups go to their places -/
  | cross {D : P} {l : Col g μ} (hl : l.leader) (h : FrameShows V .form) (i : Fin m) (z : ℂ)
      (hz : Is V x z) (hi : p.height z = p.lvl i) (hD : Dest V x (p.above i i) D) :
      Ans p V x l .down D
  | group {D : P} (j : Fin g) (h : FrameShows V .form) (i : Fin m)
      (hL : ∀ a ∈ V, a.2.leader → ∃ z, Is V a.1 z ∧ p.height z = p.lvl i)
      (hD : Dest V x (p.tar i j) D) : Ans p V x (.grp j) (.grp j) D
  | formDone (i : Fin m) (h : ∀ a ∈ V, a.2 ≠ .off) (hL : LeadersAt V .down (p.above i i))
      (hG : GroupsAt V (p.tar i)) : Ans p V x .form (.done (p.occ i)) x
  /-- the leaders go down their lane and complete the pattern -/
  | descend {D : P} (k : Fin μ) (h : FrameShows V (.done k)) (i : Fin m) (z : ℂ) (hz : Is V x z)
      (hi : p.lane z = p.lane (p.lead i)) (hne : z ≠ p.lead i) (hD : Dest V x (p.lead i) D) :
      Ans p V x .down .down D
  /-- identification of the next pattern -/
  | turn (k : Fin μ) (h : FrameShows V (.done k)) (i : Fin m) (hx : Is V x (p.lead i))
      (hL : LeadersAt V .down (p.lead i) ∨ ∃ a ∈ V, a.2 = .up) : Ans p V x .down .up x
  | upNext {D : P} (i : Fin m) (h : FrameShows V (.done (p.occ i))) (hG : GroupsAt V (p.tar i))
      (z : ℂ) (hz : Is V x z) (hi : p.lane z = p.lane (p.lead i))
      (hD : Dest V x (p.above i (p.nxt i)) D) : Ans p V x .up .up D
  | doneForm (i : Fin m) (h : ∀ a ∈ V, a.2 ≠ .off) (hG : GroupsAt V (p.tar i))
      (hL : LeadersAt V .up (p.above i (p.nxt i))) : Ans p V x (.done (p.occ i)) .form x

/-! ### Equivariance -/

section Equi
variable {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) (V : Seen g μ)

/-- The image of the seen pairs under a direct similarity; the colours stay. -/
def mv (r θ : ℝ) (b : P) (V : Seen g μ) : Seen g μ := V.image fun a => (dirSim r θ b a.1, a.2)

theorem forall_mv {Q : P × Col g μ → Prop} :
    (∀ a ∈ mv r θ b V, Q a) ↔ ∀ a ∈ V, Q (dirSim r θ b a.1, a.2) := by
  simp only [mv, Finset.forall_mem_image]

theorem framePts_mv : framePts (mv r θ b V) = (framePts V).image (dirSim r θ b) := by
  ext y
  simp only [framePts, mv, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨a, ha, rfl⟩, hf⟩, rfl⟩
    exact ⟨a.1, ⟨a, ⟨ha, hf⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ⟨ha, hf⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨a, ha, rfl⟩, hf⟩, rfl⟩

theorem fst_mv : (mv r θ b V).image Prod.fst = (V.image Prod.fst).image (dirSim r θ b) := by
  simp only [mv, Finset.image_image]; rfl

include hr
variable {V}

theorem rel_mv {K : Finset P} {x k : P} {w : ℂ} (hk : k ∈ K)
    (h : rel (centroid K) x = w * rel (centroid K) k) :
    rel (centroid (K.image (dirSim r θ b))) (dirSim r θ b x) =
      w * rel (centroid (K.image (dirSim r θ b))) (dirSim r θ b k) := by
  rw [rel_centroid_dirSim ⟨k, hk⟩ hr, rel_centroid_dirSim ⟨k, hk⟩ hr, h]; ring

theorem Loc.mv {x k : P} {z : ℂ} (h : Loc V x z k) :
    Loc (mv r θ b V) (dirSim r θ b x) z (dirSim r θ b k) := by
  obtain ⟨hk, hz, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [framePts_mv]; exact Finset.mem_image_of_mem _ hk
  · rwa [framePts_mv, Finset.card_image_of_injective _ (dirSim_injective hr θ b)]
  · rw [framePts_mv]; exact rel_mv hr θ b hk he

theorem Is.mv {x : P} {z : ℂ} : Is V x z → Is (mv r θ b V) (dirSim r θ b x) z :=
  fun ⟨_, h⟩ => ⟨_, h.mv hr θ b⟩

theorem Dest.mv {x D : P} {w : ℂ} :
    Dest V x w D → Dest (mv r θ b V) (dirSim r θ b x) w (dirSim r θ b D) := by
  rintro ⟨z, k, h, hD⟩
  refine ⟨z, _, h.mv hr θ b, ?_⟩
  rw [framePts_mv]; exact rel_mv hr θ b h.1 hD

omit hr in
theorem FrameShows.mv {l : Col g μ} (h : FrameShows V l) : FrameShows (mv r θ b V) l :=
  ⟨(forall_mv θ b V).2 h.1, (forall_mv θ b V).2 h.2⟩

theorem LeadersAt.mv {l : Col g μ} {w : ℂ} (h : LeadersAt V l w) : LeadersAt (mv r θ b V) l w :=
  (forall_mv θ b V).2 fun a ha hl => ⟨(h a ha hl).1, (h a ha hl).2.mv hr θ b⟩

theorem GroupsAt.mv {t : Fin g → ℂ} (h : GroupsAt V t) : GroupsAt (mv r θ b V) t :=
  (forall_mv θ b V).2 fun a ha j hj => (h a ha j hj).mv hr θ b

/-- **Equivariance of the rule** under direct similarities. -/
theorem Ans.mv {p : Plan m g μ} {x D : P} {l l' : Col g μ} (h : Ans p V x l l' D) :
    Ans p (mv r θ b V) (dirSim r θ b x) l l' (dirSim r θ b D) := by
  cases h with
  | paint h =>
    have := Ans.paint (p := p) (V := SymmetricDesign.mv r θ b V) (x := dirSim r θ b x)
      (by rw [fst_mv]; exact h.image _)
    rwa [fst_mv, rank_dirSim _ hr] at this
  | upInit h hD => exact .upInit (h.mv θ b) (hD.mv hr θ b)
  | initForm h hL => exact .initForm ((forall_mv θ b V).2 h) (hL.mv hr θ b)
  | cross hl h i z hz hi hD => exact .cross hl (h.mv θ b) i z (hz.mv hr θ b) hi (hD.mv hr θ b)
  | group j h i hL hD =>
    refine .group j (h.mv θ b) i ((forall_mv θ b V).2 fun a ha hl => ?_) (hD.mv hr θ b)
    obtain ⟨z, hz, hh⟩ := hL a ha hl
    exact ⟨z, hz.mv hr θ b, hh⟩
  | formDone i h hL hG => exact .formDone i ((forall_mv θ b V).2 h) (hL.mv hr θ b) (hG.mv hr θ b)
  | descend k h i z hz hi hne hD =>
    exact .descend k (h.mv θ b) i z (hz.mv hr θ b) hi hne (hD.mv hr θ b)
  | turn k h i hx hL =>
    refine .turn k (h.mv θ b) i (hx.mv hr θ b) (hL.imp (fun h => h.mv hr θ b) ?_)
    rintro ⟨a, ha, hu⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, hu⟩
  | upNext i h hG z hz hi hD =>
    exact .upNext i (h.mv θ b) (hG.mv hr θ b) z (hz.mv hr θ b) hi (hD.mv hr θ b)
  | doneForm i h hG hL => exact .doneForm i ((forall_mv θ b V).2 h) (hG.mv hr θ b) (hL.mv hr θ b)
end Equi

/-! ### The rule program.  The plan is chosen by the number of frame points, `q`. -/

/-- The colours as numbers, as `RuleProg` needs them. -/
def code (g μ : ℕ) : Col g μ ≃ Fin (Fintype.card (Col g μ)) := Fintype.equivFin _

/-- The seen pairs with the colours of `Col`. -/
def seen (V : Finset (P × Fin (Fintype.card (Col g μ)))) : Seen g μ :=
  V.image fun a => (a.1, (code g μ).symm a.2)

/-- The answers of the rule; the plan is that of the number of frame points. -/
def rulePairs (p : ℕ → Plan m g μ) (V : Finset (P × Fin (Fintype.card (Col g μ)))) (x : P)
    (l : Fin (Fintype.card (Col g μ))) : Set (Fin (Fintype.card (Col g μ)) × P) :=
  {o | Ans (p (framePts (seen V)).card) (seen V) x ((code g μ).symm l) ((code g μ).symm o.1) o.2}

/-- **The protocol of design B.** -/
def prog (p : ℕ → Plan m g μ) : RuleProg :=
  .ofPairs (code g μ .off) (rulePairs p) fun r hr θ b V x l l' D h => by
    have hs : seen (V.image fun a => (dirSim r θ b a.1, a.2)) = mv r θ b (seen V) := by
      simp only [seen, mv, Finset.image_image]; rfl
    show Ans _ _ _ _ _ _
    rw [hs, framePts_mv, Finset.card_image_of_injective _ (dirSim_injective hr θ b)]
    exact Ans.mv hr θ b h

/-- The rule does not use the marks for multiplicity (p. 90580, footnote 1). -/
theorem prog_readsPairs (p : ℕ → Plan m g μ) : (prog p).ReadsPairs :=
  RuleProg.ofPairs_readsPairs _ _ _

theorem card_col : Fintype.card (Col g μ) = g + μ + 5 := by
  let e : Col g μ ≃ (Fin 5 ⊕ Fin μ) ⊕ Fin g :=
    { toFun := fun
        | .off => .inl (.inl 0) | .init => .inl (.inl 1) | .form => .inl (.inl 2)
        | .up => .inl (.inl 3) | .down => .inl (.inl 4) | .done k => .inl (.inr k) | .grp j => .inr j
      invFun := fun
        | .inl (.inl 0) => .off | .inl (.inl 1) => .init | .inl (.inl 2) => .form
        | .inl (.inl 3) => .up | .inl (.inl 4) => .down | .inl (.inr k) => .done k | .inr j => .grp j
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by
        rintro ((i | k) | j)
        · fin_cases i <;> rfl
        · rfl
        · rfl }
  rw [Fintype.card_congr e]; simp; omega

theorem prog_c (p : ℕ → Plan m g μ) : (prog p).c = g + μ + 5 := card_col

/-! ### The states between the phases -/

/-- The fixed data of a run: the centre, for every robot the point of the frame class whose sector it
is in, and its colour after the set-up. -/
structure Team (n q g μ u : ℕ) where
  /-- the centre -/
  c : P
  /-- the offset of the frame point in whose sector the robot is -/
  sec : Fin n → ℂ
  /-- the colour after the set-up -/
  job : Fin n → Col g μ
  job_ok : ∀ i, job i = .init ∨ job i = .up ∨ ∃ j, job i = .grp j
  /-- the offset of one point of the frame class -/
  base : ℂ
  base_ne : base ≠ 0
  /-- there are `q` sectors, and every robot is in one of them -/
  sec_mem : ∀ i, ∃ a < q, sec i = base * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I)
  /-- the frame, the leaders and the first `u` groups are present in every sector -/
  cover : ∀ l : Col g μ, (l = .init ∨ l = .up ∨ ∃ j : Fin g, j.1 < u ∧ l = .grp j) →
    (Finset.univ.filter fun i => job i = l).image sec =
      (Finset.range q).image fun a : ℕ => base * Complex.exp (2 * Real.pi * a / q * Complex.I)

/-- The robot has no decision under way that changes something: a stale Look is harmless. -/
def Quiet {c : ℕ} (s : GS n c) (i : Fin n) : Prop :=
  s.ph i = .idle ∨ (∃ cf, s.ph i = .looked cf (s.lt i) (s.pos i)) ∨ s.ph i = .moving (s.pos i)

/-- The states of the abstract system with these colours. -/
abbrev St (n g μ : ℕ) := GS n (Fintype.card (Col g μ))

/-- Between two phases: every robot is quiet, the frame class shows `f` and stands at coordinate 1,
the leaders show `l` at a coordinate in `W`, group `j` is at a coordinate in `G j`. -/
def Rest {q u : ℕ} (T : Team n q g μ u) (f l : Col g μ) (W : Set ℂ) (G : Fin g → Set ℂ)
    (s : St n g μ) : Prop :=
  ∀ i, Quiet s i ∧
    (T.job i = .init → s.lt i = code g μ f ∧ rel T.c (s.pos i) = T.sec i) ∧
    (T.job i = .up → s.lt i = code g μ l ∧ ∃ z ∈ W, rel T.c (s.pos i) = z * T.sec i) ∧
    (∀ j, T.job i = .grp j → s.lt i = code g μ (.grp j) ∧
      ∃ z ∈ G j, rel T.c (s.pos i) = z * T.sec i)

section Phases
variable {q u : ℕ} (T : Team n q g μ u) (p : Plan m g μ)

/-- After the set-up. -/
def Painted : St n g μ → Prop := Rest T .init .up (Cone q) fun _ => Cone q
/-- Pattern `i` is signalled: the leaders are at level `i`, the groups are anywhere. -/
def Signalled (i : Fin m) : St n g μ → Prop :=
  Rest T .form .up {z | z ∈ Cone q ∧ p.height z = p.lvl i} fun _ => Cone q
/-- All groups but the leaders are in place for pattern `i`. -/
def Placed (i : Fin m) : St n g μ → Prop :=
  Rest T (.done (p.occ i)) .down {p.above i i} fun j => {p.tar i j}
/-- Pattern `i` is formed. -/
def Formed (i : Fin m) : St n g μ → Prop :=
  Rest T (.done (p.occ i)) .down {p.lead i} fun j => {p.tar i j}
end Phases

/-- In every fair run of the rule, a state in `A` is followed later by a state in `B`. -/
def Leads {c : ℕ} (R : Rule c) (A B : GS n c → Prop) : Prop :=
  ∀ h : ℕ → GS n c, Run R h → Fair h → ∀ t, A (h t) → ∃ t' > t, B (h t')

/-! ### The phase statements, one per piece -/

/-- P0, set-up (in place of Lemma 3). -/
def SetUp (p : ℕ → Plan m g μ) (w : SeqWorld) : Prop :=
  1 < symQ (startSet w) → ∀ u ≤ g, u + 2 ≤ alpha (startSet w) →
    ∃ T : Team w.1 (symQ (startSet w)) g μ u,
    Leads (prog p).R (fun s => s = start w.2.2.start (prog p).off) (Painted T)

variable (p : ℕ → Plan m g μ) (q : ℕ) (S : Fin m → Finset P)
/-- P1, first signal (Lemma 4, start). -/
def Signal : Prop := 2 ≤ q → (p q).Good q S → ∀ n (T : Team n q g μ (p q).used),
  Leads (prog p).R (Painted T) (Signalled T (p q) (p q).first)
/-- P2, formation of all groups but the leaders (in place of Lemmas 8, 12, 15). -/
def Place : Prop := 2 ≤ q → (p q).Good q S → ∀ n (T : Team n q g μ (p q).used) i,
  Leads (prog p).R (Signalled T (p q) i) (Placed T (p q) i)
/-- P3, the leaders complete the pattern (last case of Lemma 15). -/
def Finish : Prop := 2 ≤ q → (p q).Good q S → ∀ n (T : Team n q g μ (p q).used) i,
  Leads (prog p).R (Placed T (p q) i) (Formed T (p q) i)
/-- P4, identification of the next pattern (Lemma 4). -/
def Identify : Prop := 2 ≤ q → (p q).Good q S → ∀ n (T : Team n q g μ (p q).used) i,
  Leads (prog p).R (Formed T (p q) i) (Signalled T (p q) ((p q).nxt i))
/-- P5, a state in `Formed i` shows the pattern `S i`. -/
def Shows : Prop := 2 ≤ q → (p q).Good q S → ∀ n (T : Team n q g μ (p q).used) i (s : St n g μ),
  Formed T (p q) i s → DirectSim (S i) (points s.pos)

/-- **Assembly**: the phases give the sequence for ever. -/
theorem solves_of_phases (w : SeqWorld) (p : ℕ → Plan w.2.1 g μ)
    (hq : 1 < symQ (startSet w)) (hu : (p (symQ (startSet w))).used ≤ g)
    (hg : (p (symQ (startSet w))).used + 2 ≤ alpha (startSet w))
    (hp : (p (symQ (startSet w))).Good (symQ (startSet w)) w.2.2.seq) (h0 : SetUp p w)
    (h1 : Signal p (symQ (startSet w)) w.2.2.seq) (h2 : Place p (symQ (startSet w)) w.2.2.seq)
    (h3 : Finish p (symQ (startSet w)) w.2.2.seq) (h4 : Identify p (symQ (startSet w)) w.2.2.seq)
    (h5 : Shows p (symQ (startSet w)) w.2.2.seq) : SolvesAbs (prog p).R (prog p).off w := by
  intro h hR hF hs
  unfold SetUp at h0
  generalize symQ (startSet w) = q at *
  obtain ⟨T, h0⟩ := h0 hq _ hu hg
  replace h1 := h1 hq hp
  replace h2 := h2 hq hp
  replace h3 := h3 hq hp
  replace h4 := h4 hq hp
  replace h5 := h5 hq hp
  have hF' : ∀ i t, Signalled T (p q) i (h t) → ∃ t' > t, Formed T (p q) i (h t') := by
    intro i t ht
    obtain ⟨a, ha, h'⟩ := h2 _ T i h hR hF t ht
    obtain ⟨b, hb, h''⟩ := h3 _ T i h hR hF a h'
    exact ⟨b, lt_trans ha hb, h''⟩
  let I : ℕ → Fin w.2.1 := fun k => ⟨k % w.2.1, Nat.mod_lt k w.2.2.length⟩
  have hI : ∀ k, (p q).nxt (I k) = I (k + 1) := fun k => Fin.ext (Nat.mod_add_mod k w.2.1 1)
  have start' : ∃ t, Formed T (p q) (I 0) (h t) := by
    obtain ⟨a, -, ha⟩ := h0 h hR hF 0 hs
    obtain ⟨b, -, hb⟩ := h1 _ T h hR hF a ha
    have e : (p q).first = I 0 := Fin.ext (Nat.zero_mod _).symm
    rw [e] at hb
    obtain ⟨d, -, hd⟩ := hF' _ b hb
    exact ⟨d, hd⟩
  have next : ∀ k t, Formed T (p q) (I k) (h t) → ∃ t' > t, Formed T (p q) (I (k + 1)) (h t') := by
    intro k t ht
    obtain ⟨a, ha, h'⟩ := h4 _ T _ h hR hF t ht
    rw [hI] at h'
    obtain ⟨b, hb, h''⟩ := hF' _ a h'
    exact ⟨b, lt_trans ha hb, h''⟩
  let τ : ∀ k, {t // Formed T (p q) (I k) (h t)} := fun k =>
    Nat.rec ⟨start'.choose, start'.choose_spec⟩
      (fun k t => ⟨(next k t.1 t.2).choose, (next k t.1 t.2).choose_spec.2⟩) k
  exact ⟨fun k => (τ k).1, strictMono_nat_of_lt_succ fun k => (next k _ (τ k).2).choose_spec.1,
    fun k => h5 _ T _ _ (τ k).2⟩

/-- P7: the counts of a feasible instance with `q(Γ) > 1` and no central pattern. -/
def Counts : Prop := ∀ w : SeqWorld, Feasible w → 1 < symQ (startSet w) →
  (∀ i, ¬ Central (w.2.2.seq i)) → 2 ≤ alpha (startSet w) ∧
    w.1 = alpha (startSet w) * symQ (startSet w) ∧
    ∀ i, symQ (startSet w) ∣ symQ (w.2.2.seq i) ∧ symQ (startSet w) ∣ (w.2.2.seq i).card

/-- All phase statements. -/
def Phases : Prop := ∀ (m g μ : ℕ) (p : ℕ → Plan m g μ),
  (∀ q (S : Fin m → Finset P), Signal p q S ∧ Place p q S ∧ Finish p q S ∧ Identify p q S ∧
    Shows p q S)
/-- The set-up, for every instance.  `Ranks` is proved in `Lights/ClassRank.lean`; it is a hypothesis
here so that the proof of P0 need not import that file. -/
def SetUps : Prop := Ranks → ∀ (g μ : ℕ) (w : SeqWorld) (p : ℕ → Plan w.2.1 g μ), SetUp p w

/-- The target of S4 for Theorem 17: the protocol reads the sequence only. -/
def Target : Prop := ∃ A : SeqData → RuleProg, (∀ S, (A S).ReadsPairs) ∧ ∀ w : SeqWorld,
  Feasible w → 1 < symQ (startSet w) → (∀ i, ¬ Central (w.2.2.seq i)) →
    SolvesAbs (A w.2.2.data).R (A w.2.2.data).off w

/-- The target of S4 for the colour bound. -/
def TargetColours : Prop := ∀ w : SeqWorld, Feasible w → 1 < symQ (startSet w) →
  (∀ i, ¬ Central (w.2.2.seq i)) → ∃ A : RuleProg, A.ReadsPairs ∧
    A.c ≤ alpha (startSet w) + muS w.2.2.seq + 3 ∧ SolvesAbs A.R A.off w

/-- **The colour bound from the pieces.** -/
theorem targetColours_of (hR : Ranks) (hP : PlansExist) (hC : Counts) (h0 : SetUps) (hF : Phases) :
    TargetColours := by
  intro w hw hq hc
  obtain ⟨h2, hn, hd⟩ := hC w hw hq hc
  obtain ⟨p, hu, hp⟩ := hP w.2.1 (alpha (startSet w) - 2) (muS w.2.2.seq) _
    (alpha (startSet w) - 2) w.2.2.seq w.2.2.length hq le_rfl
    (fun i => ⟨w.2.2.nonempty i, hc i, (hd i).1, by
      rw [Nat.sub_add_cancel h2, ← hn]; exact hw.size i⟩) le_rfl
  obtain ⟨a, b, c, d, e⟩ := hF _ _ _ (fun _ => p) (symQ (startSet w)) w.2.2.seq
  refine ⟨prog fun _ => p, prog_readsPairs _, by rw [prog_c]; omega,
    solves_of_phases w _ hq (by omega) (by omega) hp (h0 hR _ _ w _) a b c d e⟩

/-- The plan for the sequence `S` and symmetricity `q`, if there is one. -/
def bestPlan (S : SeqData) (p₀ : Plan S.1 (Finset.univ.sup fun i => (S.2 i).card) (muS S.2))
    (q : ℕ) : Plan S.1 (Finset.univ.sup fun i => (S.2 i).card) (muS S.2) :=
  if h : ∃ p : Plan S.1 (Finset.univ.sup fun i => (S.2 i).card) (muS S.2),
      p.used = (Finset.univ.sup fun i => (S.2 i).card) / q - 2 ∧ p.Good q S.2 then h.choose else p₀

/-- **Theorem 17 for `q(start) > 1` and non-central sequences, from the pieces.** -/
theorem target_of (hR : Ranks) (hP : PlansExist) (hC : Counts) (h0 : SetUps) (hF : Phases) : Target := by
  refine ⟨fun S => if h : Nonempty (Plan S.1 (Finset.univ.sup fun i => (S.2 i).card) (muS S.2))
    then prog (bestPlan S h.some) else prog (m := 1) (g := 0) (μ := 1)
      fun _ => ⟨one_pos, fun _ _ => 0, fun _ => 0, fun _ => 0, 0, fun _ => 0, 0⟩, ?_, ?_⟩
  · intro S; dsimp only; split_ifs <;> exact prog_readsPairs _
  · intro w hw hq hc
    obtain ⟨h2, hn, hd⟩ := hC w hw hq hc
    have hle : ∀ i, (w.2.2.seq i).card ≤ Finset.univ.sup fun i => (w.2.2.seq i).card :=
      fun i => Finset.le_sup (f := fun i => (w.2.2.seq i).card) (Finset.mem_univ i)
    have hex := hP w.2.1 (Finset.univ.sup fun i => (w.2.2.seq i).card) (muS w.2.2.seq) _
      ((Finset.univ.sup fun i => (w.2.2.seq i).card) / symQ (startSet w) - 2) w.2.2.seq
      w.2.2.length hq ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
      (fun i => ⟨w.2.2.nonempty i, hc i, (hd i).1, by
        obtain ⟨k, hk⟩ := (hd i).2
        have h1 : k ≤ (Finset.univ.sup fun i => (w.2.2.seq i).card) / symQ (startSet w) := by
          rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← hk]; exact hle i
        rw [hk, mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)⟩) le_rfl
    have hsup : (Finset.univ.sup fun i => (w.2.2.seq i).card) ≤ w.1 :=
      Finset.sup_le fun i _ => hw.size i
    have hdiv : (Finset.univ.sup fun i => (w.2.2.seq i).card) / symQ (startSet w) ≤
        alpha (startSet w) := by
      apply Nat.div_le_of_le_mul
      rw [mul_comm, ← hn]; exact hsup
    have hne : Nonempty (Plan w.2.2.data.1 (Finset.univ.sup fun i => (w.2.2.data.2 i).card)
        (muS w.2.2.data.2)) := ⟨hex.choose⟩
    dsimp only
    rw [dite_eq_left hne]
    have hb : bestPlan w.2.2.data hne.some (symQ (startSet w)) = hex.choose := dite_eq_left hex
    obtain ⟨a, b, c, d, e⟩ := hF _ _ _ (bestPlan w.2.2.data hne.some) (symQ (startSet w)) w.2.2.seq
    refine solves_of_phases w _ hq ?_ ?_ ?_ (h0 hR _ _ w _) a b c d e
    · rw [hb, hex.choose_spec.1]; exact (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
    · rw [hb, hex.choose_spec.1]; omega
    · rw [hb]; exact hex.choose_spec.2

end

end MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign
