module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers09

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre stays, the centre moves towards the departed endpoint, the other endpoint moves along a or e, a robot of the triple then moves to the common neighbour

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1616
(`path3_bad_endOut_high_cStay_yToward_zSide`, `HypercubeUPath3EndOutHighCStayYAZA.lean`), split by
the answer `T` of the rule at `y` (frame `1`) in the triple `flipR (flipR y a) e`, `y`,
`flipR (flipR y b) a` (pairwise distance 2, common neighbour `flipR y a`).

Proof (hub task #2648): one robot each on `x = flipR y a`, `z = flipR y b`, `y`, round-robin order
`x`, `z`, `y`. Round 0: `x` leaves along `e` (`hE`); round 1: `z` moves along `a` (`hZ`, frame
swapping `a` and `e` when `i = e`); round 2: the robot at `y` moves along `a` onto the common
neighbour `flipR y a` (`hT`, frame `1`). The result is the start moved by the automorphism
`w ↦ s ⊕ π w` with `π` the swap of `a` and `e` and `y ↦ flipR y a`: a cycle of period `3` up to
automorphisms, with three separated nodes in every round, never gathered.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, `Z` along a or e, `T` tCentre | `path3_bad_endOut_high_cStay_yToward_zSide_tCentre` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYAZATA

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A word in dimension `d`: a function assigning a Boolean to each coordinate `Fin d`. -/
abbrev WordTA (d : ℕ) := Fin d → Bool
/-- A frame permutation in dimension `d`: a permutation `Equiv.Perm (Fin d)` of the coordinates. -/
abbrev FrameTA (d : ℕ) := Equiv.Perm (Fin d)

/-- Flipping coordinate `i` in `p` changes the value at `i`: `flipR p i i` is the Boolean negation of `p i`. -/
private theorem flipAtTA {d : ℕ} (p : WordTA d) (i : Fin d) :
    flipR p i i = !(p i) := by
  cases h : p i <;> simp [flipR, h]

/-- If `j ≠ i`, flipping coordinate `i` in `p` leaves the value at `j` unchanged: `flipR p i j = p j`. -/
private theorem flipOffTA {d : ℕ} (p : WordTA d) {i j : Fin d} (h : j ≠ i) :
    flipR p i j = p j := by
  cases hp : p j <;> simp [flipR, hp, h]

/-- Flipping coordinate `i` twice restores `p`: `flipR (flipR p i) i = p`. -/
private theorem flipBackTA {d : ℕ} (p : WordTA d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext j
  by_cases h : j = i
  · subst j
    rw [flipAtTA, flipAtTA]
    cases p i <;> rfl
  · simp only [flipOffTA _ h]

/-- Flipping `i` and then `j` gives the same word as flipping `j` and then `i`. -/
private theorem flipCommTA {d : ℕ} (p : WordTA d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  unfold flipR
  cases p l <;> cases decide (l = i) <;> cases decide (l = j) <;> rfl

/-- The words `p` and `q` are separated if there are distinct coordinates `i` and `j` at which they differ: `p i ≠ q i` and `p j ≠ q j`. -/
def separatedTA {d : ℕ} (p q : WordTA d) : Prop :=
  ∃ i j : Fin d, i ≠ j ∧ p i ≠ q i ∧ p j ≠ q j

/-- Separation is symmetric: if `p` and `q` are separated, then `q` and `p` are separated. -/
private theorem sepSymTA {d : ℕ} {p q : WordTA d} (h : separatedTA p q) :
    separatedTA q p := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, Ne.symm hi, Ne.symm hj⟩


/-- If `i ≠ j`, then `p` is separated from the word obtained by flipping `i` and then `j`: the two words differ at both `i` and `j`. -/
private theorem sepDoubleTA {d : ℕ} (p : WordTA d) {i j : Fin d} (h : i ≠ j) :
    separatedTA p (flipR (flipR p i) j) := by
  refine ⟨i, j, h, ?_, ?_⟩
  · rw [flipOffTA _ h, flipAtTA]
    cases p i <;> decide
  · rw [flipAtTA, flipOffTA _ (Ne.symm h)]
    cases p j <;> decide

/-- If `i ≠ j`, then flipping `i` and flipping `j` in the same word `p` give separated words: they differ at both `i` and `j`. -/
private theorem sepForkTA {d : ℕ} (p : WordTA d) {i j : Fin d} (h : i ≠ j) :
    separatedTA (flipR p i) (flipR p j) := by
  refine ⟨i, j, h, ?_, ?_⟩
  · rw [flipAtTA, flipOffTA _ h]
    cases p i <;> decide
  · rw [flipOffTA _ (Ne.symm h), flipAtTA]
    cases p j <;> decide


/-- For a permutation `π`, `π.symm i = j` holds exactly when `i = π j`. -/
private theorem inverseEqTA {d : ℕ} (π : FrameTA d) (i j : Fin d) :
    π.symm i = j ↔ i = π j := by
  constructor
  · intro h
    simpa only [Equiv.apply_symm_apply] using congrArg π h
  · intro h
    simpa only [Equiv.symm_apply_apply] using congrArg π.symm h

/-- Flipping coordinate `j` in `p` and then taking the frame `hframe s π` of the result is the same as taking the frame first and flipping coordinate `π j` in it. -/
private theorem frameFlipTA {d : ℕ} (s p : WordTA d) (π : FrameTA d) (j : Fin d) :
    hframe s π (flipR p j) = flipR (hframe s π p) (π j) := by
  funext i
  simp only [hframe, flipR, inverseEqTA]
  cases s i <;> cases p (π.symm i) <;> cases decide (i = π j) <;> rfl

/-- Composing two frames: reframing `z` first by `p` under `f`, then by `s` under `π`, gives the same word as reframing `z` by the composed shift `hframe s π p` under the composed frame `f.trans π`. -/
private theorem frameCompTA {d : ℕ} (s p : WordTA d) (π f : FrameTA d) (z : WordTA d) :
    hframe (hframe s π p) (f.trans π) z = hframe s π (hframe p f z) := by
  funext i
  change xor (xor (s i) (p (π.symm i))) (z (f.symm (π.symm i))) =
    xor (s i) (xor (p (π.symm i)) (z (f.symm (π.symm i))))
  cases s i <;> cases p (π.symm i) <;> cases z (f.symm (π.symm i)) <;> rfl

/-- The shift word for the frame `π` that sends `y` to `p`: at coordinate `i` it is `p i` XOR `y (π.symm i)`, so that reframing `y` by `shiftTA y p π` under `π` recovers `p`. -/
def shiftTA {d : ℕ} (y p : WordTA d) (π : FrameTA d) : WordTA d :=
  fun i => xor (p i) (y (π.symm i))

/-- Reframing `y` by `shiftTA y p π` under the frame `π` gives exactly `p`. -/
private theorem shiftAtTA {d : ℕ} (y p : WordTA d) (π : FrameTA d) :
    hframe (shiftTA y p π) π y = p := by
  funext i
  change xor (xor (p i) (y (π.symm i))) (y (π.symm i)) = p i
  cases p i <;> cases y (π.symm i) <;> rfl

/-- A move to `some i` under the frame `f` sends the robot at `p` to the word obtained by flipping coordinate `f i` in `p`. -/
private theorem destFlipTA {d : ℕ} (p : WordTA d) (f : FrameTA d) (i : Fin d) :
    hdest p f (some i) = flipR p (f i) := by
  funext j
  simp only [hdest, hframe, unitW, flipR, inverseEqTA]

/-- The destination of a robot at `p` under the frame `f`, when the rule `u` is applied to the view `hview .none c p f` of the occupancy `c` (an indexing of `k` robots by `Fin k`) in dimension `d`. -/
abbrev moveTA {d k : ℕ} (u : HRule) (c : Fin k → WordTA d)
    (p : WordTA d) (f : FrameTA d) : WordTA d :=
  hdest p f (u.move d (hview .none c p f))

/-- The view `hview .none c p f` depends only on which words are occupied, not on how the robots are indexed: if `c` and `c'` (of any numbers `k` and `l` of robots) occupy the same set of words, as stated by `h`, then the views at `p` under `f` coincide. -/
private theorem viewOccTA {d k l : ℕ} (c : Fin k → WordTA d) (c' : Fin l → WordTA d)
    (p : WordTA d) (f : FrameTA d)
    (h : ∀ w, (∃ i, c i = w) ↔ ∃ i, c' i = w) :
    hview .none c p f = hview .none c' p f := by
  funext z
  rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite]
  exact if_congr (h _) rfl rfl

/-- Consequently the move of the robot at `p` under the frame `f` depends only on the set of occupied words: if `c` and `c'` occupy the same set of words, as stated by `h`, then `moveTA u c p f = moveTA u c' p f`. -/
private theorem moveOccTA {d k l : ℕ} (u : HRule)
    (c : Fin k → WordTA d) (c' : Fin l → WordTA d) (p : WordTA d) (f : FrameTA d)
    (h : ∀ w, (∃ i, c i = w) ↔ ∃ i, c' i = w) :
    moveTA u c p f = moveTA u c' p f := by
  unfold moveTA
  rw [viewOccTA c c' p f h]

/-- Equivariance of a move under a change of frame: if every robot of `c` and the robot at `p` are reframed by `s` under `π`, and the frame `f` is composed to `f.trans π`, then the destination is the reframing by `s` under `π` of the original destination `moveTA u c p f`. -/
private theorem moveFrameTA {d k : ℕ} (u : HRule) (c : Fin k → WordTA d)
    (p : WordTA d) (f : FrameTA d) (s : WordTA d) (π : FrameTA d) :
    moveTA u (fun i => hframe s π (c i)) (hframe s π p) (f.trans π) =
      hframe s π (moveTA u c p f) := by
  have hv : hview .none (fun i => hframe s π (c i)) (hframe s π p) (f.trans π) =
      hview .none c p f := by
    funext z
    rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite, frameCompTA]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Helpers09.hframe_inj s π hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, congrArg (hframe s π) hi⟩
  unfold moveTA
  rw [hv]
  cases u.move d (hview .none c p f) with
  | none => rfl
  | some j => exact frameCompTA s p π f (unitW j)

/-- Occupancy of the triple `![p, q, r]`: some index `i : Fin 3` has the `i`-th word equal to `w` exactly when `w` is one of `p`, `q` or `r`. -/
private theorem triOccTA {d : ℕ} (p q r w : WordTA d) :
    (∃ i : Fin 3, (![p, q, r] : Fin 3 → WordTA d) i = w) ↔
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

/-- An occupancy `c` is good if some two of its robots, at indices `i` and `j`, are separated: there are distinct coordinates at which their words differ. -/
def goodTA {d k : ℕ} (c : Fin k → WordTA d) : Prop :=
  ∃ i j, separatedTA (c i) (c j)

/-- A good occupancy `c` is not gathered: two separated robots cannot occupy the same word, since `Gathered c` would force their words to agree at every coordinate, contradicting `h`. -/
private theorem goodApartTA {d k : ℕ} {c : Fin k → WordTA d} (h : goodTA c) :
    ¬ Gathered c := by
  rintro hg
  obtain ⟨i, j, hsep⟩ := h
  obtain ⟨a, _, _, ha, _⟩ := hsep
  exact ha (congrFun (hg i j) a)

/-- The active robot at round `t` in the round-robin order on three robots: the index `t % 3`, as an element of `Fin 3`. -/
def activeTA (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

def scheduleTA (t : ℕ) : Set (Fin 3) := {activeTA t}

private theorem scheduleOkTA :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order scheduleTA := by
  have hsingle (t : ℕ) : ∃ j : Fin 3, scheduleTA t = {j} :=
    ⟨activeTA t, rfl⟩
  have hnext (j : Fin 3) (t : ℕ) : ∃ s, t < s ∧ j ∈ scheduleTA s := by
    refine ⟨(t + 1) * 3 + j.val, by omega, ?_⟩
    change j ∈ ({activeTA ((t + 1) * 3 + j.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change j.val = ((t + 1) * 3 + j.val) % 3
    have hj := j.isLt
    omega
  have hfair (j : Fin 3) (t : ℕ) : ∃ s, t ≤ s ∧ j ∈ scheduleTA s := by
    obtain ⟨s, hs, hj⟩ := hnext j t
    exact ⟨s, Nat.le_of_lt hs, hj⟩
  have hrr : RoundRobin scheduleTA := by
    refine ⟨(1 : Equiv.Perm (Fin 3)), ?_⟩
    intro t
    first
    | rfl
    | intro j hj
      have he : activeTA t = j := by
        apply Fin.ext
        change t % 3 = j.val
        omega
      change ({activeTA t} : Set (Fin 3)) = {j}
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
    | exact fun t => ⟨activeTA t, rfl⟩
    | exact True.intro
    | apply And.intro

def stepTA {d : ℕ} (u : HRule) (c : Fin 3 → WordTA d)
    (i : Fin 3) (f : FrameTA d) : Fin 3 → WordTA d :=
  Function.update c i (moveTA u c (c i) f)

private theorem runBadTA {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (c : Fin 3 → WordTA d) (pos : ℕ → Fin 3 → WordTA d) (f : ℕ → FrameTA d)
    (h0 : pos 0 = c) (hs : ∀ t, pos (t + 1) = stepTA u (pos t) (activeTA t) (f t))
    (hg : ∀ t, ¬ Gathered (pos t)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  let ex : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u :=
    { pos := pos
      active := scheduleTA
      frame := fun t _ => f t
      start := h0
      step_active := by
        intro t j hj
        have he : j = activeTA t := hj
        subst j
        rw [hs, stepTA, Function.update_self]
        rfl
      step_idle := by
        intro t j hj
        have he : j ≠ activeTA t := hj
        rw [hs, stepTA]
        exact Function.update_of_ne he _ _
      sched := scheduleOkTA }
  intro hsolves
  exact not_gathers_of_forall hg (hsolves.2 ex)

private theorem stepTriTA {d : ℕ} (u : HRule) (p q r : WordTA d) (f : FrameTA d) :
    stepTA u ![p, q, r] 0 f = ![moveTA u ![p, q, r] p f, q, r] ∧
    stepTA u ![p, q, r] 1 f = ![p, moveTA u ![p, q, r] q f, r] ∧
    stepTA u ![p, q, r] 2 f = ![p, q, moveTA u ![p, q, r] r f] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

private theorem moveViaTriTA {d : ℕ} (u : HRule) (p q r m p' q' r' m' : WordTA d)
    (c' : Fin 3 → WordTA d) (s : WordTA d) (π : FrameTA d)
    (hp : hframe s π p = p') (hq : hframe s π q = q') (hr : hframe s π r = r')
    (hm : hframe s π m = m')
    (hc : ∀ w, (p' = w ∨ q' = w ∨ r' = w) ↔ ∃ i, c' i = w) :
    moveTA u c' m' ((1 : FrameTA d).trans π) = hframe s π (moveTA u ![p, q, r] m 1) := by
  have hf : (fun i => hframe s π ((![p, q, r] : Fin 3 → WordTA d) i)) = ![p', q', r'] := by
    funext i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  rw [← moveFrameTA u ![p, q, r] m 1 s π, hf, hm]
  exact moveOccTA u c' ![p', q', r'] m' _ (fun w => by rw [triOccTA]; exact (hc w).symm)

private theorem timedRunTA {d : ℕ} (hd : 1 ≤ d) (u : HRule) (c : Fin 3 → WordTA d)
    (P : ℕ → (Fin 3 → WordTA d) → Prop) (h0 : P 0 c)
    (hs : ∀ t c', P t c' → ∃ f, P (t + 1) (stepTA u c' (activeTA t) f))
    (hg : ∀ t c', P t c' → ¬ Gathered c') :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  classical
  have he (t : ℕ) (c' : Fin 3 → WordTA d) :
      ∃ f, P t c' → P (t + 1) (stepTA u c' (activeTA t) f) := by
    by_cases hp : P t c'
    · obtain ⟨f, hf⟩ := hs t c' hp
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun hh => (hp hh).elim⟩
  let f (t : ℕ) (c' : Fin 3 → WordTA d) := Classical.choose (he t c')
  let pos : ℕ → Fin 3 → WordTA d := fun n =>
    Nat.rec (motive := fun _ => Fin 3 → WordTA d) c
      (fun t c' => stepTA u c' (activeTA t) (f t c')) n
  refine runBadTA hd u c pos (fun t => f t (pos t)) rfl (fun _ => rfl) ?_
  have hp : ∀ t, P t (pos t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact Classical.choose_spec (he t (pos t)) ih
  exact fun t => hg t _ (hp t)

private theorem packTA {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : WordTA d) (a b : Fin d)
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


private theorem frameSepTA {d : ℕ} (s : WordTA d) (π : FrameTA d)
    {p q : WordTA d} (h : separatedTA p q) :
    separatedTA (hframe s π p) (hframe s π q) := by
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

private theorem stepFrameTA {d : ℕ} (u : HRule) (c : Fin 3 → WordTA d)
    (i : Fin 3) (f : FrameTA d) (s : WordTA d) (π : FrameTA d) :
    stepTA u (fun j => hframe s π (c j)) i (f.trans π) =
      fun j => hframe s π (stepTA u c i f j) := by
  unfold stepTA
  rw [moveFrameTA]
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

def iterateFrameTA {d : ℕ} (s : WordTA d) (π : FrameTA d) :
    ℕ → WordTA d × FrameTA d
  | 0 => (fun _ => false, 1)
  | n + 1 =>
    let g := iterateFrameTA s π n
    (hframe g.1 g.2 s, π.trans g.2)

private theorem repeatThreeTA {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (c0 c1 c2 : Fin 3 → WordTA d) (f0 f1 f2 : FrameTA d) (s : WordTA d) (π : FrameTA d)
    (h0 : stepTA u c0 0 f0 = c1) (h1 : stepTA u c1 1 f1 = c2)
    (h2 : stepTA u c2 2 f2 = fun j => hframe s π (c0 j))
    (hg0 : goodTA c0) (hg1 : goodTA c1) (hg2 : goodTA c2) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c0⟩ := by
  let cs : Fin 3 → Fin 3 → WordTA d := ![c0, c1, c2]
  let fs : Fin 3 → FrameTA d := ![f0, f1, f2]
  let g := iterateFrameTA s π
  let pos (t : ℕ) (j : Fin 3) :=
    hframe (g (t / 3)).1 (g (t / 3)).2 (cs (activeTA t) j)
  let f (t : ℕ) := (fs (activeTA t)).trans (g (t / 3)).2
  refine runBadTA hd u c0 pos f ?_ ?_ ?_
  · funext j i
    change xor false (c0 j i) = c0 j i
    cases c0 j i <;> rfl
  · intro t
    dsimp only [pos, f]
    rw [stepFrameTA]
    have hm : t % 3 = (activeTA t).val := rfl
    generalize hi : activeTA t = i at hm ⊢
    fin_cases i
    · change t % 3 = 0 at hm
      have hn : activeTA (t + 1) = 1 := Fin.ext (by
        change (t + 1) % 3 = 1
        omega)
      have hq : (t + 1) / 3 = t / 3 := by omega
      rw [hn, hq]
      change (fun j => hframe (g (t / 3)).1 (g (t / 3)).2 (c1 j)) =
        fun j => hframe (g (t / 3)).1 (g (t / 3)).2 (stepTA u c0 0 f0 j)
      rw [h0]
    · change t % 3 = 1 at hm
      have hn : activeTA (t + 1) = 2 := Fin.ext (by
        change (t + 1) % 3 = 2
        omega)
      have hq : (t + 1) / 3 = t / 3 := by omega
      rw [hn, hq]
      change (fun j => hframe (g (t / 3)).1 (g (t / 3)).2 (c2 j)) =
        fun j => hframe (g (t / 3)).1 (g (t / 3)).2 (stepTA u c1 1 f1 j)
      rw [h1]
    · change t % 3 = 2 at hm
      have hn : activeTA (t + 1) = 0 := Fin.ext (by
        change (t + 1) % 3 = 0
        omega)
      have hq : (t + 1) / 3 = t / 3 + 1 := by omega
      rw [hn, hq]
      change (fun j => hframe (g (t / 3 + 1)).1 (g (t / 3 + 1)).2 (c0 j)) =
        fun j => hframe (g (t / 3)).1 (g (t / 3)).2 (stepTA u c2 2 f2 j)
      rw [h2]
      funext j
      exact frameCompTA (g (t / 3)).1 s (g (t / 3)).2 π (c0 j)
  · intro t hg
    have hc : ∀ i, goodTA (cs i) := by
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
      · exact hg2
    obtain ⟨i, j, hij⟩ := hc (activeTA t)
    exact goodApartTA ⟨i, j, frameSepTA (g (t / 3)).1 (g (t / 3)).2 hij⟩ hg


/-- The three rounds: `x` leaves along `e` (`hE`), `z` moves along `a` (`hZ`), the robot at `y`
moves along `a` onto the common neighbour (`hT`): the start moved by an automorphism. -/
private theorem tCentreTA {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : WordTA d) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (i : Fin d) (hi : i = a ∨ i = e)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some i)
    (hT : u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1) = some a) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ := by
  have hwy : separatedTA (flipR (flipR y a) e) y := sepSymTA (sepDoubleTA y (Ne.symm hea))
  -- round 0
  have hs0 : stepTA u ![flipR y a, flipR y b, y] 0 1 = ![flipR (flipR y a) e, flipR y b, y] := by
    have ho := moveOccTA u ![flipR y a, flipR y b, y] ![flipR y a, y, flipR y b] (flipR y a) 1
      (fun v => by simp only [triOccTA]; tauto)
    have hm : moveTA u ![flipR y a, flipR y b, y] (flipR y a) 1 = flipR (flipR y a) e := by
      rw [ho]
      change hdest (flipR y a) 1
        (u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1)) = _
      rw [hE, destFlipTA]
      rfl
    rw [(stepTriTA u _ _ _ 1).1, hm]
  -- round 1
  have hs1 : ∃ f, stepTA u ![flipR (flipR y a) e, flipR y b, y] 1 f =
      ![flipR (flipR y a) e, flipR (flipR y b) a, y] := by
    have hz0 : moveTA u ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1 = flipR (flipR y b) i := by
      change hdest (flipR y b) 1
        (u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1)) = _
      rw [hZ, destFlipTA]
      rfl
    rcases hi with hia | hie
    · refine ⟨1, ?_⟩
      have ho := moveOccTA u ![flipR (flipR y a) e, flipR y b, y]
        ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1
        (fun v => by simp only [triOccTA]; tauto)
      rw [(stepTriTA u _ _ _ 1).2.1, ho, hz0, hia]
    · let τ : FrameTA d := Equiv.swap a e
      have hτa : τ a = e := Equiv.swap_apply_left a e
      have hτe : τ e = a := Equiv.swap_apply_right a e
      have hτb : τ b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb)
      let s := shiftTA (flipR y b) (flipR y b) τ
      have hz : hframe s τ (flipR y b) = flipR y b := shiftAtTA _ _ τ
      have hy : hframe s τ y = y := by
        have h1 := frameFlipTA s (flipR y b) τ b
        rw [flipBackTA, hz, hτb, flipBackTA] at h1
        exact h1
      have hw : hframe s τ (flipR (flipR y a) e) = flipR (flipR y a) e := by
        rw [frameFlipTA, frameFlipTA, hy, hτa, hτe, flipCommTA y e a]
      have hm := moveViaTriTA u (flipR (flipR y a) e) y (flipR y b) (flipR y b)
        (flipR (flipR y a) e) y (flipR y b) (flipR y b)
        ![flipR (flipR y a) e, flipR y b, y] s τ hw hy hz hz
        (fun v => by rw [triOccTA]; tauto)
      rw [hz0, hie, frameFlipTA, hz, hτe] at hm
      refine ⟨(1 : FrameTA d).trans τ, ?_⟩
      rw [(stepTriTA u _ _ _ _).2.1, hm]
  obtain ⟨f1, hs1⟩ := hs1
  have hL : moveTA u ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1 = flipR y a := by
    change hdest y 1 (u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1)) = _
    rw [hT, destFlipTA]
    rfl
  have ho := moveOccTA u ![flipR (flipR y a) e, flipR (flipR y b) a, y]
    ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1
    (fun v => by simp only [triOccTA]; tauto)
  let π : FrameTA d := Equiv.swap a e
  have hπa : π a = e := Equiv.swap_apply_left a e
  let s := shiftTA y (flipR y a) π
  have hy : hframe s π y = flipR y a := shiftAtTA _ _ π
  have hπb : π b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb)
  have hs2 : stepTA u ![flipR (flipR y a) e, flipR (flipR y b) a, y] 2 1 =
      fun k => hframe s π ((![flipR y a, flipR y b, y] : Fin 3 → WordTA d) k) := by
    rw [(stepTriTA u _ _ _ 1).2.2, ho, hL]
    funext k
    fin_cases k
    · change flipR (flipR y a) e = hframe s π (flipR y a)
      rw [frameFlipTA, hy, hπa]
    · change flipR (flipR y b) a = hframe s π (flipR y b)
      rw [frameFlipTA, hy, hπb, flipCommTA]
    · exact hy.symm
  exact repeatThreeTA hd u _ _ _ 1 f1 1 s π hs0 hs1 hs2 ⟨0, 1, sepForkTA y hab⟩
    ⟨0, 2, hwy⟩ ⟨0, 2, hwy⟩

set_option linter.unusedVariables false in
/-- `Z` along `a` or `e`; then in the triple `{flipR (flipR y a) e, y, flipR (flipR y b) a}` the robot at `y`: a robot of the triple then moves to the common neighbour. -/
theorem path3_bad_endOut_high_cStay_yToward_zSide_tCentre (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = none)
    (j : Fin d) (hj : j = a ∨ j = e) (hY : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] y 1) = some j)
    (i : Fin d) (hi : i = a ∨ i = e) (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some i)
    (hT : u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1) = some a) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  exact packTA hd u y a b (tCentreTA hd u y a b e hab hea heb hE i hi hZ hT)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYAZATA
