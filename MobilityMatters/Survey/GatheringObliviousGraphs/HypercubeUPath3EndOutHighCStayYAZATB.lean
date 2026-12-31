module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers09

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre stays, the centre moves towards the departed endpoint, the other endpoint moves along a or e, a robot of the triple then moves along e or b (towards another robot)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1616
(`path3_bad_endOut_high_cStay_yToward_zSide`, `HypercubeUPath3EndOutHighCStayYAZA.lean`), split by
the answer `T` of the rule at `y` (frame `1`) in the triple `flipR (flipR y a) e`, `y`,
`flipR (flipR y b) a` (pairwise distance 2, common neighbour `flipR y a`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, `Z` along a or e, `T` tSide | `path3_bad_endOut_high_cStay_yToward_zSide_tSide` | PROVED |

Proof (hub task #2649): one robot each on `x = flipR y a`, `z = flipR y b`, `y`, round-robin
order `x`, `z`, `y`; every word below is `y` with the listed coordinates flipped.
Rounds 0-2 (prefix): `x` leaves along `e` (`hE`), `z` moves along `a` (`hZ`), the robot at `y`
moves along `e` towards `x` (`hT`, frame swapping `e` and `b` if `t = b`): `{ae, ab, e}`, an L
with corner `x`, `y` next to it and `z` at distance 3 from `y`.
Rounds 3-5 (cycle): the corner `x` moves to `a` (`hY` by a frame), `z` moves to `b` (`hZ` by a
frame), giving the triple `{a, b, e}`, and the robot at `e` moves to `ae` towards `x` (`hT` by a
frame).  The result `{a, b, ae}` is the configuration after round 2 moved by the automorphism
`w ↦ s ⊕ π w` (`π` the swap of `a` and `e`), with the same robots in the same roles, so the run
repeats with period 3 up to automorphisms.  The robot at the far end of an L (the view `W`) is
never activated, and every round has two separated robots: never gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYAZATB

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A node of the hypercube of dimension `d`: a word `Fin d → Bool`, one bit per coordinate. -/
abbrev WordTB (d : ℕ) := Fin d → Bool
/-- A frame of a robot: a permutation of the `d` coordinates (`Equiv.Perm (Fin d)`), used as the argument `π` of `hframe`. -/
abbrev FrameTB (d : ℕ) := Equiv.Perm (Fin d)

/-- Flipping coordinate `i` of the word `p` with `flipR` negates the bit at `i`: `flipR p i i = !(p i)`. -/
private theorem flipAtTB {d : ℕ} (p : WordTB d) (i : Fin d) :
    flipR p i i = !(p i) := by
  cases h : p i <;> simp [flipR, h]

/-- Flipping coordinate `i` of `p` leaves every other coordinate `j ≠ i` (hypothesis `h`) unchanged: `flipR p i j = p j`. -/
private theorem flipOffTB {d : ℕ} (p : WordTB d) {i j : Fin d} (h : j ≠ i) :
    flipR p i j = p j := by
  cases hp : p j <;> simp [flipR, hp, h]

/-- Flipping the same coordinate `i` twice returns the word: `flipR (flipR p i) i = p`. -/
private theorem flipBackTB {d : ℕ} (p : WordTB d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext j
  by_cases h : j = i
  · subst j
    rw [flipAtTB, flipAtTB]
    cases p i <;> rfl
  · simp only [flipOffTB _ h]

/-- Flips of two coordinates `i` and `j` commute: `flipR (flipR p i) j = flipR (flipR p j) i`. -/
private theorem flipCommTB {d : ℕ} (p : WordTB d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  unfold flipR
  cases p l <;> cases decide (l = i) <;> cases decide (l = j) <;> rfl

/-- Two words `p` and `q` are separated when they differ in two distinct coordinates `i ≠ j`, so they are at distance at least 2 and not neighbours. -/
def separatedTB {d : ℕ} (p q : WordTB d) : Prop :=
  ∃ i j : Fin d, i ≠ j ∧ p i ≠ q i ∧ p j ≠ q j

/-- `separatedTB` is symmetric: from `h : separatedTB p q` the conclusion is `separatedTB q p`. -/
private theorem sepSymTB {d : ℕ} {p q : WordTB d} (h : separatedTB p q) :
    separatedTB q p := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, Ne.symm hi, Ne.symm hj⟩


/-- For distinct coordinates `i ≠ j` (hypothesis `h`), the word `p` and `flipR (flipR p i) j` (two flips away) are separated. -/
private theorem sepDoubleTB {d : ℕ} (p : WordTB d) {i j : Fin d} (h : i ≠ j) :
    separatedTB p (flipR (flipR p i) j) := by
  refine ⟨i, j, h, ?_, ?_⟩
  · rw [flipOffTB _ h, flipAtTB]
    cases p i <;> decide
  · rw [flipAtTB, flipOffTB _ (Ne.symm h)]
    cases p j <;> decide

/-- For distinct coordinates `i ≠ j` (hypothesis `h`), the two neighbours `flipR p i` and `flipR p j` of `p` are separated (distance 2, common neighbour `p`). -/
private theorem sepForkTB {d : ℕ} (p : WordTB d) {i j : Fin d} (h : i ≠ j) :
    separatedTB (flipR p i) (flipR p j) := by
  refine ⟨i, j, h, ?_, ?_⟩
  · rw [flipAtTB, flipOffTB _ h]
    cases p i <;> decide
  · rw [flipOffTB _ (Ne.symm h), flipAtTB]
    cases p j <;> decide


/-- For a frame `π`, `π.symm i = j` holds exactly when `i = π j`. -/
private theorem inverseEqTB {d : ℕ} (π : FrameTB d) (i j : Fin d) :
    π.symm i = j ↔ i = π j := by
  constructor
  · intro h
    simpa only [Equiv.apply_symm_apply] using congrArg π h
  · intro h
    simpa only [Equiv.symm_apply_apply] using congrArg π.symm h

/-- Applying the frame map `hframe s π` (shift `s`, permutation `π`) to `flipR p j` equals flipping the image coordinate `π j` of `hframe s π p`: `hframe s π (flipR p j) = flipR (hframe s π p) (π j)`. -/
private theorem frameFlipTB {d : ℕ} (s p : WordTB d) (π : FrameTB d) (j : Fin d) :
    hframe s π (flipR p j) = flipR (hframe s π p) (π j) := by
  funext i
  simp only [hframe, flipR, inverseEqTB]
  cases s i <;> cases p (π.symm i) <;> cases decide (i = π j) <;> rfl

/-- Composing frame maps: applying `hframe p f` and then `hframe (hframe s π p) (f.trans π)` to `z` gives the same word as applying `hframe s π` to `hframe p f z`. The shift of the outer map is `hframe s π p` and its permutation is the composite `f.trans π`. -/
private theorem frameCompTB {d : ℕ} (s p : WordTB d) (π f : FrameTB d) (z : WordTB d) :
    hframe (hframe s π p) (f.trans π) z = hframe s π (hframe p f z) := by
  funext i
  change xor (xor (s i) (p (π.symm i))) (z (f.symm (π.symm i))) =
    xor (s i) (xor (p (π.symm i)) (z (f.symm (π.symm i))))
  cases s i <;> cases p (π.symm i) <;> cases z (f.symm (π.symm i)) <;> rfl

/-- The shift word that sends `y` to `p` under the frame permutation `π`: coordinate `i` is `xor (p i) (y (π.symm i))`, so `hframe (shiftTB y p π) π y = p` (see `shiftAtTB`). -/
def shiftTB {d : ℕ} (y p : WordTB d) (π : FrameTB d) : WordTB d :=
  fun i => xor (p i) (y (π.symm i))

/-- The shift `shiftTB y p π` indeed sends `y` to `p` under the frame permutation `π`: `hframe (shiftTB y p π) π y = p`. -/
private theorem shiftAtTB {d : ℕ} (y p : WordTB d) (π : FrameTB d) :
    hframe (shiftTB y p π) π y = p := by
  funext i
  change xor (xor (p i) (y (π.symm i))) (y (π.symm i)) = p i
  cases p i <;> cases y (π.symm i) <;> rfl

/-- A destination given as the coordinate `i` in the frame `f` is, in the ambient coordinates, the neighbour `flipR p (f i)` of `p`: `hdest p f (some i) = flipR p (f i)`. -/
private theorem destFlipTB {d : ℕ} (p : WordTB d) (f : FrameTB d) (i : Fin d) :
    hdest p f (some i) = flipR p (f i) := by
  funext j
  simp only [hdest, hframe, unitW, flipR, inverseEqTB]

/-- The destination of a robot at `p`, with configuration `c` and frame `f`, under the rule `u`: the rule's answer to the `.none`-multiplicity view `hview .none c p f`, interpreted by `hdest p f`. -/
abbrev moveTB {d k : ℕ} (u : HRule) (c : Fin k → WordTB d)
    (p : WordTB d) (f : FrameTB d) : WordTB d :=
  hdest p f (u.move d (hview .none c p f))

/-- The `.none`-multiplicity view `hview .none · p f` at `p` depends on the configuration only through its occupancy: if hypothesis `h` says `c` and `c'` occupy exactly the same words (`∀ w, (∃ i, c i = w) ↔ ∃ i, c' i = w`), then their views at `p` under `f` are equal. -/
private theorem viewOccTB {d k l : ℕ} (c : Fin k → WordTB d) (c' : Fin l → WordTB d)
    (p : WordTB d) (f : FrameTB d)
    (h : ∀ w, (∃ i, c i = w) ↔ ∃ i, c' i = w) :
    hview .none c p f = hview .none c' p f := by
  funext z
  rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite]
  exact if_congr (h _) rfl rfl

/-- The destination `moveTB u · p f` depends on the configuration only through its occupancy: if hypothesis `h` says `c` and `c'` occupy exactly the same words, then `moveTB u c p f = moveTB u c' p f`. -/
private theorem moveOccTB {d k l : ℕ} (u : HRule)
    (c : Fin k → WordTB d) (c' : Fin l → WordTB d) (p : WordTB d) (f : FrameTB d)
    (h : ∀ w, (∃ i, c i = w) ↔ ∃ i, c' i = w) :
    moveTB u c p f = moveTB u c' p f := by
  unfold moveTB
  rw [viewOccTB c c' p f h]

/-- Moves commute with frames: applying the frame map `hframe s π` to every word of `c` and to `p`, and composing the frame `f` with `π` as `f.trans π`, sends the destination `moveTB u c p f` to `hframe s π (moveTB u c p f)`. -/
private theorem moveFrameTB {d k : ℕ} (u : HRule) (c : Fin k → WordTB d)
    (p : WordTB d) (f : FrameTB d) (s : WordTB d) (π : FrameTB d) :
    moveTB u (fun i => hframe s π (c i)) (hframe s π p) (f.trans π) =
      hframe s π (moveTB u c p f) := by
  have hv : hview .none (fun i => hframe s π (c i)) (hframe s π p) (f.trans π) =
      hview .none c p f := by
    funext z
    rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite, frameCompTB]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Helpers09.hframe_inj s π hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, congrArg (hframe s π) hi⟩
  unfold moveTB
  rw [hv]
  cases u.move d (hview .none c p f) with
  | none => rfl
  | some j => exact frameCompTB s p π f (unitW j)

/-- Occupancy of the three-word configuration `![p, q, r]`: a word `w` occurs in it exactly when `w` is one of `p`, `q` or `r`. -/
private theorem triOccTB {d : ℕ} (p q r w : WordTB d) :
    (∃ i : Fin 3, (![p, q, r] : Fin 3 → WordTB d) i = w) ↔
      p = w ∨ q = w ∨ r = w := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- A configuration `c` is good when some two of its words, `c i` and `c j`, are separated (`separatedTB`), i.e. they differ in two distinct coordinates. -/
def goodTB {d k : ℕ} (c : Fin k → WordTB d) : Prop :=
  ∃ i j, separatedTB (c i) (c j)

/-- A good configuration is not gathered: hypothesis `h : goodTB c` gives a separated pair, which differs at some coordinate, whereas `Gathered c` would force all words of `c` to agree at every coordinate. -/
private theorem goodApartTB {d k : ℕ} {c : Fin k → WordTB d} (h : goodTB c) :
    ¬ Gathered c := by
  rintro hg
  obtain ⟨i, j, hsep⟩ := h
  obtain ⟨a, _, _, ha, _⟩ := hsep
  exact ha (congrFun (hg i j) a)

/-- The active robot at round `t` in the three-robot round-robin order: the index `t % 3`, cycling through `0`, `1`, `2`. -/
def activeTB (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

def scheduleTB (t : ℕ) : Set (Fin 3) := {activeTB t}

private theorem scheduleOkTB :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order scheduleTB := by
  have hsingle (t : ℕ) : ∃ j : Fin 3, scheduleTB t = {j} :=
    ⟨activeTB t, rfl⟩
  have hnext (j : Fin 3) (t : ℕ) : ∃ s, t < s ∧ j ∈ scheduleTB s := by
    refine ⟨(t + 1) * 3 + j.val, by omega, ?_⟩
    change j ∈ ({activeTB ((t + 1) * 3 + j.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change j.val = ((t + 1) * 3 + j.val) % 3
    have hj := j.isLt
    omega
  have hfair (j : Fin 3) (t : ℕ) : ∃ s, t ≤ s ∧ j ∈ scheduleTB s := by
    obtain ⟨s, hs, hj⟩ := hnext j t
    exact ⟨s, Nat.le_of_lt hs, hj⟩
  have hrr : RoundRobin scheduleTB := by
    refine ⟨(1 : Equiv.Perm (Fin 3)), ?_⟩
    intro t
    first
    | rfl
    | intro j hj
      have he : activeTB t = j := by
        apply Fin.ext
        change t % 3 = j.val
        omega
      change ({activeTB t} : Set (Fin 3)) = {j}
      rw [he]
  simp only [Models.axes_hypercube_rr, Scheduler.allows]
  repeat'
    first
    | exact hrr
    | exact hsingle
    | exact hfair
    | exact hnext
    | exact fun t j => hfair j t
    | exact fun t j => hnext j t
    | exact fun t => ⟨activeTB t, rfl⟩
    | exact True.intro
    | apply And.intro

def stepTB {d : ℕ} (u : HRule) (c : Fin 3 → WordTB d)
    (i : Fin 3) (f : FrameTB d) : Fin 3 → WordTB d :=
  Function.update c i (moveTB u c (c i) f)

private theorem runBadTB {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (c : Fin 3 → WordTB d) (pos : ℕ → Fin 3 → WordTB d) (f : ℕ → FrameTB d)
    (h0 : pos 0 = c) (hs : ∀ t, pos (t + 1) = stepTB u (pos t) (activeTB t) (f t))
    (hg : ∀ t, ¬ Gathered (pos t)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  let ex : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u :=
    { pos := pos
      active := scheduleTB
      frame := fun t _ => f t
      start := h0
      step_active := by
        intro t j hj
        have he : j = activeTB t := hj
        subst j
        rw [hs, stepTB, Function.update_self]
        rfl
      step_idle := by
        intro t j hj
        have he : j ≠ activeTB t := hj
        rw [hs, stepTB]
        exact Function.update_of_ne he _ _
      sched := scheduleOkTB }
  intro hsolves
  exact not_gathers_of_forall hg (hsolves.2 ex)

private theorem stepTriTB {d : ℕ} (u : HRule) (p q r : WordTB d) (f : FrameTB d) :
    stepTB u ![p, q, r] 0 f = ![moveTB u ![p, q, r] p f, q, r] ∧
    stepTB u ![p, q, r] 1 f = ![p, moveTB u ![p, q, r] q f, r] ∧
    stepTB u ![p, q, r] 2 f = ![p, q, moveTB u ![p, q, r] r f] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

private theorem moveViaTriTB {d : ℕ} (u : HRule) (p q r m p' q' r' m' : WordTB d)
    (c' : Fin 3 → WordTB d) (s : WordTB d) (π : FrameTB d)
    (hp : hframe s π p = p') (hq : hframe s π q = q') (hr : hframe s π r = r')
    (hm : hframe s π m = m')
    (hc : ∀ w, (p' = w ∨ q' = w ∨ r' = w) ↔ ∃ i, c' i = w) :
    moveTB u c' m' ((1 : FrameTB d).trans π) = hframe s π (moveTB u ![p, q, r] m 1) := by
  have hf : (fun i => hframe s π ((![p, q, r] : Fin 3 → WordTB d) i)) = ![p', q', r'] := by
    funext i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  rw [← moveFrameTB u ![p, q, r] m 1 s π, hf, hm]
  exact moveOccTB u c' ![p', q', r'] m' _ (fun w => by rw [triOccTB]; exact (hc w).symm)

private theorem timedRunTB {d : ℕ} (hd : 1 ≤ d) (u : HRule) (c : Fin 3 → WordTB d)
    (P : ℕ → (Fin 3 → WordTB d) → Prop) (h0 : P 0 c)
    (hs : ∀ t c', P t c' → ∃ f, P (t + 1) (stepTB u c' (activeTB t) f))
    (hg : ∀ t c', P t c' → ¬ Gathered c') :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  classical
  have he (t : ℕ) (c' : Fin 3 → WordTB d) :
      ∃ f, P t c' → P (t + 1) (stepTB u c' (activeTB t) f) := by
    by_cases hp : P t c'
    · obtain ⟨f, hf⟩ := hs t c' hp
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun hh => (hp hh).elim⟩
  let f (t : ℕ) (c' : Fin 3 → WordTB d) := Classical.choose (he t c')
  let pos : ℕ → Fin 3 → WordTB d := fun n =>
    Nat.rec (motive := fun _ => Fin 3 → WordTB d) c
      (fun t c' => stepTB u c' (activeTB t) (f t c')) n
  refine runBadTB hd u c pos (fun t => f t (pos t)) rfl (fun _ => rfl) ?_
  have hp : ∀ t, P t (pos t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact Classical.choose_spec (he t (pos t)) ih
  exact fun t => hg t _ (hp t)

private theorem packTB {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : WordTB d) (a b : Fin d)
    (h : ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  refine ⟨3, by decide, ![flipR y a, flipR y b, y], ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, h⟩
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)


private theorem frameSepTB {d : ℕ} (s : WordTB d) (π : FrameTB d)
    {p q : WordTB d} (h : separatedTB p q) :
    separatedTB (hframe s π p) (hframe s π q) := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  refine ⟨π i, π j, fun he => hij (π.injective he), ?_, ?_⟩
  · intro he
    apply hi
    apply Helpers09.xor_cancel_left (s (π i))
    simpa only [hframe, Equiv.symm_apply_apply] using he
  · intro he
    apply hj
    apply Helpers09.xor_cancel_left (s (π j))
    simpa only [hframe, Equiv.symm_apply_apply] using he

private theorem stepFrameTB {d : ℕ} (u : HRule) (c : Fin 3 → WordTB d)
    (i : Fin 3) (f : FrameTB d) (s : WordTB d) (π : FrameTB d) :
    stepTB u (fun j => hframe s π (c j)) i (f.trans π) =
      fun j => hframe s π (stepTB u c i f j) := by
  unfold stepTB
  rw [moveFrameTB]
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

private theorem frameOneTB {d : ℕ} (w : WordTB d) :
    hframe (fun _ => false) (1 : FrameTB d) w = w := by
  funext i
  change xor false (w i) = w i
  cases w i <;> rfl

/-- A prefix of three rounds, then a cycle of three rounds up to an automorphism. -/
private theorem prefixCycleTB {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (c0 c1 c2 c3 c4 c5 : Fin 3 → WordTB d) (f0 f1 f2 f3 f4 f5 : FrameTB d)
    (s : WordTB d) (π : FrameTB d)
    (h0 : stepTB u c0 0 f0 = c1) (h1 : stepTB u c1 1 f1 = c2) (h2 : stepTB u c2 2 f2 = c3)
    (h3 : stepTB u c3 0 f3 = c4) (h4 : stepTB u c4 1 f4 = c5)
    (h5 : stepTB u c5 2 f5 = fun j => hframe s π (c3 j))
    (g0 : goodTB c0) (g1 : goodTB c1) (g2 : goodTB c2) (g3 : goodTB c3) (g4 : goodTB c4)
    (g5 : goodTB c5) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c0⟩ := by
  classical
  let cyc : Fin 3 → Fin 3 → WordTB d := ![c3, c4, c5]
  refine timedRunTB hd u c0 (fun t c => (t = 0 ∧ c = c0) ∨ (t = 1 ∧ c = c1) ∨ (t = 2 ∧ c = c2) ∨
    (3 ≤ t ∧ ∃ g : WordTB d × FrameTB d, c = fun j => hframe g.1 g.2 (cyc (activeTB t) j)))
    (Or.inl ⟨rfl, rfl⟩) ?_ ?_
  · rintro t c (⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨ht, g, rfl⟩)
    · rw [hc]
      exact ⟨f0, Or.inr (Or.inl ⟨rfl, h0⟩)⟩
    · rw [hc]
      exact ⟨f1, Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩))⟩
    · rw [hc]
      refine ⟨f2, Or.inr (Or.inr (Or.inr ⟨le_refl _, ((fun _ => false), 1), ?_⟩))⟩
      change stepTB u c2 2 f2 = fun j => hframe (fun _ => false) 1 (c3 j)
      rw [h2]
      funext j
      exact (frameOneTB (c3 j)).symm
    · have hm : t % 3 = (activeTB t).val := rfl
      generalize hk : activeTB t = k at hm ⊢
      fin_cases k
      · change t % 3 = 0 at hm
        have hn : activeTB (t + 1) = 1 := Fin.ext (by
          change (t + 1) % 3 = 1
          omega)
        refine ⟨f3.trans g.2, Or.inr (Or.inr (Or.inr ⟨by omega, g, ?_⟩))⟩
        rw [hn]
        change stepTB u (fun j => hframe g.1 g.2 (c3 j)) 0 (f3.trans g.2) =
          fun j => hframe g.1 g.2 (c4 j)
        rw [stepFrameTB, h3]
      · change t % 3 = 1 at hm
        have hn : activeTB (t + 1) = 2 := Fin.ext (by
          change (t + 1) % 3 = 2
          omega)
        refine ⟨f4.trans g.2, Or.inr (Or.inr (Or.inr ⟨by omega, g, ?_⟩))⟩
        rw [hn]
        change stepTB u (fun j => hframe g.1 g.2 (c4 j)) 1 (f4.trans g.2) =
          fun j => hframe g.1 g.2 (c5 j)
        rw [stepFrameTB, h4]
      · change t % 3 = 2 at hm
        have hn : activeTB (t + 1) = 0 := Fin.ext (by
          change (t + 1) % 3 = 0
          omega)
        refine ⟨f5.trans g.2, Or.inr (Or.inr (Or.inr ⟨by omega,
          (hframe g.1 g.2 s, π.trans g.2), ?_⟩))⟩
        rw [hn]
        change stepTB u (fun j => hframe g.1 g.2 (c5 j)) 2 (f5.trans g.2) =
          fun j => hframe (hframe g.1 g.2 s) (π.trans g.2) (c3 j)
        rw [stepFrameTB, h5]
        funext j
        exact (frameCompTB g.1 s g.2 π (c3 j)).symm
  · rintro t c (⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨ht, g, rfl⟩)
    · rw [hc]; exact goodApartTB g0
    · rw [hc]; exact goodApartTB g1
    · rw [hc]; exact goodApartTB g2
    · have hc : ∀ k, goodTB (cyc k) := by
        intro k
        fin_cases k
        · exact g3
        · exact g4
        · exact g5
      obtain ⟨i, j, hij⟩ := hc (activeTB t)
      exact goodApartTB ⟨i, j, frameSepTB g.1 g.2 hij⟩

/-- Round 0: `x` leaves along `e` (`hE`). -/
private theorem r0TB {d : ℕ} (u : HRule) (y : WordTB d) (a b e : Fin d)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e) :
    stepTB u ![flipR y a, flipR y b, y] 0 1 = ![flipR (flipR y a) e, flipR y b, y] := by
  have ho := moveOccTB u ![flipR y a, flipR y b, y] ![flipR y a, y, flipR y b] (flipR y a) 1
    (fun v => by simp only [triOccTB]; tauto)
  have hm : moveTB u ![flipR y a, flipR y b, y] (flipR y a) 1 = flipR (flipR y a) e := by
    rw [ho]
    change hdest (flipR y a) 1
      (u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1)) = _
    rw [hE, destFlipTB]
    rfl
  rw [(stepTriTB u _ _ _ 1).1, hm]

/-- Round 1: `z` moves along `a` (`hZ`, by a frame when `i = e`). -/
private theorem r1TB {d : ℕ} (u : HRule) (y : WordTB d) (a b e : Fin d)
    (hab : a ≠ b) (heb : e ≠ b)
    (i : Fin d) (hi : i = a ∨ i = e)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some i) :
    ∃ f, stepTB u ![flipR (flipR y a) e, flipR y b, y] 1 f =
      ![flipR (flipR y a) e, flipR (flipR y b) a, y] := by
  have hz0 : moveTB u ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1 = flipR (flipR y b) i := by
    change hdest (flipR y b) 1
      (u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1)) = _
    rw [hZ, destFlipTB]
    rfl
  rcases hi with hia | hie
  · refine ⟨1, ?_⟩
    have ho := moveOccTB u ![flipR (flipR y a) e, flipR y b, y]
      ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1
      (fun v => by simp only [triOccTB]; tauto)
    rw [(stepTriTB u _ _ _ 1).2.1, ho, hz0, hia]
  · let τ : FrameTB d := Equiv.swap a e
    have hτa : τ a = e := Equiv.swap_apply_left a e
    have hτe : τ e = a := Equiv.swap_apply_right a e
    have hτb : τ b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb)
    let s := shiftTB (flipR y b) (flipR y b) τ
    have hz : hframe s τ (flipR y b) = flipR y b := shiftAtTB _ _ τ
    have hy : hframe s τ y = y := by
      have h1 := frameFlipTB s (flipR y b) τ b
      rw [flipBackTB, hz, hτb, flipBackTB] at h1
      exact h1
    have hw : hframe s τ (flipR (flipR y a) e) = flipR (flipR y a) e := by
      rw [frameFlipTB, frameFlipTB, hy, hτa, hτe, flipCommTB y e a]
    have hm := moveViaTriTB u (flipR (flipR y a) e) y (flipR y b) (flipR y b)
      (flipR (flipR y a) e) y (flipR y b) (flipR y b)
      ![flipR (flipR y a) e, flipR y b, y] s τ hw hy hz hz
      (fun v => by rw [triOccTB]; tauto)
    rw [hz0, hie, frameFlipTB, hz, hτe] at hm
    refine ⟨(1 : FrameTB d).trans τ, ?_⟩
    rw [(stepTriTB u _ _ _ _).2.1, hm]

/-- Round 2: the robot at `y` in the triple moves along `e` towards `x` (`hT`, by the frame
swapping `e` and `b` when `t = b`). -/
private theorem r2TB {d : ℕ} (u : HRule) (y : WordTB d) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a)
    (t : Fin d) (ht : t = e ∨ t = b)
    (hT : u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1) = some t) :
    ∃ f, stepTB u ![flipR (flipR y a) e, flipR (flipR y b) a, y] 2 f =
      ![flipR (flipR y a) e, flipR (flipR y b) a, flipR y e] := by
  have hT0 : moveTB u ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1 = flipR y t := by
    change hdest y 1 (u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1)) = _
    rw [hT, destFlipTB]
    rfl
  rcases ht with hte | htb
  · refine ⟨1, ?_⟩
    have ho := moveOccTB u ![flipR (flipR y a) e, flipR (flipR y b) a, y]
      ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1
      (fun v => by simp only [triOccTB]; tauto)
    rw [(stepTriTB u _ _ _ 1).2.2, ho, hT0, hte]
  · let π : FrameTB d := Equiv.swap e b
    have hπa : π a = a := Equiv.swap_apply_of_ne_of_ne (Ne.symm hea) hab
    have hπe : π e = b := Equiv.swap_apply_left e b
    have hπb : π b = e := Equiv.swap_apply_right e b
    let s := shiftTB y y π
    have hy : hframe s π y = y := shiftAtTB _ _ π
    have hw : hframe s π (flipR (flipR y a) e) = flipR (flipR y b) a := by
      rw [frameFlipTB, frameFlipTB, hy, hπa, hπe]
      exact flipCommTB y a b
    have hr : hframe s π (flipR (flipR y b) a) = flipR (flipR y a) e := by
      rw [frameFlipTB, frameFlipTB, hy, hπb, hπa]
      exact flipCommTB y e a
    have hm := moveViaTriTB u (flipR (flipR y a) e) y (flipR (flipR y b) a) y
      (flipR (flipR y b) a) y (flipR (flipR y a) e) y
      ![flipR (flipR y a) e, flipR (flipR y b) a, y] s π hw hy hr hy
      (fun v => by rw [triOccTB]; tauto)
    rw [hT0, htb, frameFlipTB, hy, hπb] at hm
    refine ⟨(1 : FrameTB d).trans π, ?_⟩
    rw [(stepTriTB u _ _ _ _).2.2, hm]

/-- Round 3: in the L shape, the robot at `x` (the corner `q`) moves to `flipR y a` (`hY`). -/
private theorem r3TB {d : ℕ} (u : HRule) (y : WordTB d) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (j : Fin d) (hj : j = a ∨ j = e)
    (hY : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] y 1) = some j) :
    ∃ f, stepTB u ![flipR (flipR y a) e, flipR (flipR y b) a, flipR y e] 0 f =
      ![flipR y a, flipR (flipR y b) a, flipR y e] := by
  have hY0 : moveTB u ![flipR (flipR y a) e, y, flipR y b] y 1 = flipR y j := by
    change hdest y 1 (u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] y 1)) = _
    rw [hY, destFlipTB]
    rfl
  have hb0 : flipR (flipR (flipR y a) e) a = flipR y e := by
    rw [flipCommTB (flipR y a) e a, flipBackTB]
  rcases hj with hja | hje
  · let π : FrameTB d := (Equiv.swap e b).trans (Equiv.swap a e)
    have hπa : π a = e := by
      show Equiv.swap a e (Equiv.swap e b a) = e
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hea) hab, Equiv.swap_apply_left]
    have hπe : π e = b := by
      show Equiv.swap a e (Equiv.swap e b e) = b
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb)]
    have hπb : π b = a := by
      show Equiv.swap a e (Equiv.swap e b b) = a
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    let s := shiftTB y (flipR (flipR y a) e) π
    have hy : hframe s π y = flipR (flipR y a) e := shiftAtTB _ _ π
    have hb : hframe s π (flipR y b) = flipR y e := by
      rw [frameFlipTB, hy, hπb, hb0]
    have hw : hframe s π (flipR (flipR y a) e) = flipR (flipR y b) a := by
      rw [frameFlipTB, frameFlipTB, hy, hπa, hπe, flipBackTB]
      exact flipCommTB y a b
    have hm := moveViaTriTB u (flipR (flipR y a) e) y (flipR y b) y
      (flipR (flipR y b) a) (flipR (flipR y a) e) (flipR y e) (flipR (flipR y a) e)
      ![flipR (flipR y a) e, flipR (flipR y b) a, flipR y e] s π hw hy hb hy
      (fun v => by rw [triOccTB]; tauto)
    rw [hY0, hja, frameFlipTB, hy, hπa, flipBackTB] at hm
    refine ⟨(1 : FrameTB d).trans π, ?_⟩
    rw [(stepTriTB u _ _ _ _).1, hm]
  · let π : FrameTB d := Equiv.swap a b
    have hπa : π a = b := Equiv.swap_apply_left a b
    have hπb : π b = a := Equiv.swap_apply_right a b
    have hπe : π e = e := Equiv.swap_apply_of_ne_of_ne hea heb
    let s := shiftTB y (flipR (flipR y a) e) π
    have hy : hframe s π y = flipR (flipR y a) e := shiftAtTB _ _ π
    have hb : hframe s π (flipR y b) = flipR y e := by
      rw [frameFlipTB, hy, hπb, hb0]
    have hw : hframe s π (flipR (flipR y a) e) = flipR (flipR y b) a := by
      rw [frameFlipTB, frameFlipTB, hy, hπa, hπe, flipCommTB (flipR (flipR y a) e) b e,
        flipBackTB]
      exact flipCommTB y a b
    have hm := moveViaTriTB u (flipR (flipR y a) e) y (flipR y b) y
      (flipR (flipR y b) a) (flipR (flipR y a) e) (flipR y e) (flipR (flipR y a) e)
      ![flipR (flipR y a) e, flipR (flipR y b) a, flipR y e] s π hw hy hb hy
      (fun v => by rw [triOccTB]; tauto)
    rw [hY0, hje, frameFlipTB, hy, hπe, flipBackTB] at hm
    refine ⟨(1 : FrameTB d).trans π, ?_⟩
    rw [(stepTriTB u _ _ _ _).1, hm]

/-- Round 4: in the L shape, the robot at `z` (the end `p` next to the corner) moves to
`flipR y b` (`hZ`), making the triple `flipR y a`, `flipR y b`, `flipR y e`. -/
private theorem r4TB {d : ℕ} (u : HRule) (y : WordTB d) (a b e : Fin d)
    (hab : a ≠ b) (heb : e ≠ b)
    (i : Fin d) (hi : i = a ∨ i = e)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some i) :
    ∃ f, stepTB u ![flipR y a, flipR (flipR y b) a, flipR y e] 1 f =
      ![flipR y a, flipR y b, flipR y e] := by
  have hZ0 : moveTB u ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1 = flipR (flipR y b) i := by
    change hdest (flipR y b) 1
      (u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1)) = _
    rw [hZ, destFlipTB]
    rfl
  rcases hi with hia | hie
  · let π : FrameTB d := 1
    have hπa : π a = a := rfl
    have hπb : π b = b := rfl
    have hπe : π e = e := rfl
    let s := shiftTB y (flipR y a) π
    have hy : hframe s π y = flipR y a := shiftAtTB _ _ π
    have hb : hframe s π (flipR y b) = flipR (flipR y b) a := by
      rw [frameFlipTB, hy, hπb]
      exact flipCommTB y a b
    have hw : hframe s π (flipR (flipR y a) e) = flipR y e := by
      rw [frameFlipTB, frameFlipTB, hy, hπa, hπe, flipBackTB]
    have hm := moveViaTriTB u (flipR (flipR y a) e) y (flipR y b) (flipR y b)
      (flipR y e) (flipR y a) (flipR (flipR y b) a) (flipR (flipR y b) a)
      ![flipR y a, flipR (flipR y b) a, flipR y e] s π hw hy hb hb
      (fun v => by rw [triOccTB]; tauto)
    rw [hZ0, hia, frameFlipTB, hb, hπa, flipBackTB] at hm
    refine ⟨(1 : FrameTB d).trans π, ?_⟩
    rw [(stepTriTB u _ _ _ _).2.1, hm]
  · let π : FrameTB d := Equiv.swap a e
    have hπa : π a = e := Equiv.swap_apply_left a e
    have hπe : π e = a := Equiv.swap_apply_right a e
    have hπb : π b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb)
    let s := shiftTB y (flipR y a) π
    have hy : hframe s π y = flipR y a := shiftAtTB _ _ π
    have hb : hframe s π (flipR y b) = flipR (flipR y b) a := by
      rw [frameFlipTB, hy, hπb]
      exact flipCommTB y a b
    have hw : hframe s π (flipR (flipR y a) e) = flipR y e := by
      rw [frameFlipTB, frameFlipTB, hy, hπa, hπe, flipCommTB (flipR y a) e a, flipBackTB]
    have hm := moveViaTriTB u (flipR (flipR y a) e) y (flipR y b) (flipR y b)
      (flipR y e) (flipR y a) (flipR (flipR y b) a) (flipR (flipR y b) a)
      ![flipR y a, flipR (flipR y b) a, flipR y e] s π hw hy hb hb
      (fun v => by rw [triOccTB]; tauto)
    rw [hZ0, hie, frameFlipTB, hb, hπe, flipBackTB] at hm
    refine ⟨(1 : FrameTB d).trans π, ?_⟩
    rw [(stepTriTB u _ _ _ _).2.1, hm]

/-- Round 5: in the triple `flipR y a`, `flipR y b`, `flipR y e` the robot at `flipR y e` moves
along `a` towards `x` (`hT` by a frame). -/
private theorem r5TB {d : ℕ} (u : HRule) (y : WordTB d) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (t : Fin d) (ht : t = e ∨ t = b)
    (hT : u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1) = some t) :
    ∃ f, stepTB u ![flipR y a, flipR y b, flipR y e] 2 f =
      ![flipR y a, flipR y b, flipR (flipR y e) a] := by
  have hT0 : moveTB u ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1 = flipR y t := by
    change hdest y 1 (u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1)) = _
    rw [hT, destFlipTB]
    rfl
  rcases ht with hte | htb
  · let π : FrameTB d := Equiv.swap a e
    have hπa : π a = e := Equiv.swap_apply_left a e
    have hπe : π e = a := Equiv.swap_apply_right a e
    have hπb : π b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb)
    let s := shiftTB y (flipR y e) π
    have hy : hframe s π y = flipR y e := shiftAtTB _ _ π
    have hw : hframe s π (flipR (flipR y a) e) = flipR y a := by
      rw [frameFlipTB, frameFlipTB, hy, hπa, hπe, flipBackTB]
    have hr : hframe s π (flipR (flipR y b) a) = flipR y b := by
      rw [frameFlipTB, frameFlipTB, hy, hπb, hπa, flipCommTB (flipR y e) b e, flipBackTB]
    have hm := moveViaTriTB u (flipR (flipR y a) e) y (flipR (flipR y b) a) y
      (flipR y a) (flipR y e) (flipR y b) (flipR y e)
      ![flipR y a, flipR y b, flipR y e] s π hw hy hr hy
      (fun v => by rw [triOccTB]; tauto)
    rw [hT0, hte, frameFlipTB, hy, hπe] at hm
    refine ⟨(1 : FrameTB d).trans π, ?_⟩
    rw [(stepTriTB u _ _ _ _).2.2, hm]
  · let π : FrameTB d := (Equiv.swap e b).trans (Equiv.swap a e)
    have hπa : π a = e := by
      show Equiv.swap a e (Equiv.swap e b a) = e
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hea) hab, Equiv.swap_apply_left]
    have hπe : π e = b := by
      show Equiv.swap a e (Equiv.swap e b e) = b
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb)]
    have hπb : π b = a := by
      show Equiv.swap a e (Equiv.swap e b b) = a
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    let s := shiftTB y (flipR y e) π
    have hy : hframe s π y = flipR y e := shiftAtTB _ _ π
    have hw : hframe s π (flipR (flipR y a) e) = flipR y b := by
      rw [frameFlipTB, frameFlipTB, hy, hπa, hπe, flipBackTB]
    have hr : hframe s π (flipR (flipR y b) a) = flipR y a := by
      rw [frameFlipTB, frameFlipTB, hy, hπb, hπa, flipCommTB (flipR y e) a e, flipBackTB]
    have hm := moveViaTriTB u (flipR (flipR y a) e) y (flipR (flipR y b) a) y
      (flipR y b) (flipR y e) (flipR y a) (flipR y e)
      ![flipR y a, flipR y b, flipR y e] s π hw hy hr hy
      (fun v => by rw [triOccTB]; tauto)
    rw [hT0, htb, frameFlipTB, hy, hπb] at hm
    refine ⟨(1 : FrameTB d).trans π, ?_⟩
    rw [(stepTriTB u _ _ _ _).2.2, hm]

/-- After round 5 the configuration is the one after round 2 moved by the automorphism
`w ↦ s ⊕ π w`, `π` the swap of `a` and `e`, `flipR y e ↦ flipR (flipR y e) a`. -/
private theorem closeTB {d : ℕ} (y : WordTB d) (a b e : Fin d)
    (hab : a ≠ b) (heb : e ≠ b) :
    ∃ s : WordTB d, ∃ π : FrameTB d,
      (![flipR y a, flipR y b, flipR (flipR y e) a] : Fin 3 → WordTB d) =
        fun k => hframe s π
          ((![flipR (flipR y a) e, flipR (flipR y b) a, flipR y e] : Fin 3 → WordTB d) k) := by
  let π : FrameTB d := Equiv.swap a e
  have hπa : π a = e := Equiv.swap_apply_left a e
  have hπe : π e = a := Equiv.swap_apply_right a e
  have hπb : π b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb)
  let s := shiftTB (flipR y e) (flipR (flipR y e) a) π
  have hE : hframe s π (flipR y e) = flipR (flipR y e) a := shiftAtTB _ _ π
  have hy : hframe s π y = flipR y e := by
    have h := frameFlipTB s (flipR y e) π e
    rw [hE, hπe] at h
    simp only [flipBackTB] at h
    exact h
  refine ⟨s, π, ?_⟩
  funext k
  fin_cases k
  · change flipR y a = hframe s π (flipR (flipR y a) e)
    rw [frameFlipTB, frameFlipTB, hy, hπa, hπe, flipBackTB]
  · change flipR y b = hframe s π (flipR (flipR y b) a)
    rw [frameFlipTB, frameFlipTB, hy, hπb, hπa, flipCommTB (flipR y e) b e, flipBackTB]
  · exact hE.symm

set_option linter.unusedVariables false in
/-- `Z` along `a` or `e`; then in the triple `{flipR (flipR y a) e, y, flipR (flipR y b) a}` the robot at `y`: a robot of the triple then moves along e or b (towards another robot). -/
theorem path3_bad_endOut_high_cStay_yToward_zSide_tSide (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = none)
    (j : Fin d) (hj : j = a ∨ j = e) (hY : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] y 1) = some j)
    (i : Fin d) (hi : i = a ∨ i = e) (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some i)
    (t : Fin d) (ht : t = e ∨ t = b) (hT : u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1) = some t) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  apply packTB hd u y a b
  obtain ⟨f1, h1⟩ := r1TB u y a b e hab heb i hi hZ
  obtain ⟨f2, h2⟩ := r2TB u y a b e hab hea t ht hT
  obtain ⟨f3, h3⟩ := r3TB u y a b e hab hea heb j hj hY
  obtain ⟨f4, h4⟩ := r4TB u y a b e hab heb i hi hZ
  obtain ⟨f5, h5⟩ := r5TB u y a b e hab hea heb t ht hT
  obtain ⟨s, π, hc⟩ := closeTB y a b e hab heb
  have hwy : separatedTB (flipR (flipR y a) e) y := sepSymTB (sepDoubleTB y (Ne.symm hea))
  refine prefixCycleTB hd u _ _ _ _ _ _ 1 f1 f2 f3 f4 f5 s π (r0TB u y a b e hE) h1 h2 h3 h4
    (h5.trans hc) ⟨0, 1, sepForkTB y hab⟩ ⟨0, 2, hwy⟩ ⟨0, 2, hwy⟩ ?_
    ⟨0, 2, sepForkTB y (Ne.symm hea)⟩ ⟨0, 1, sepForkTB y hab⟩
  refine ⟨0, 1, ?_⟩
  change separatedTB (flipR (flipR y a) e) (flipR (flipR y b) a)
  rw [flipCommTB y b a]
  exact sepForkTB _ heb

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYAZATB
