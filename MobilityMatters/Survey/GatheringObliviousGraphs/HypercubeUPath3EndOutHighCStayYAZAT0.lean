module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers09

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre stays, the centre moves towards the departed endpoint, the other endpoint moves along a or e, the triple then stays

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1616
(`path3_bad_endOut_high_cStay_yToward_zSide`, `HypercubeUPath3EndOutHighCStayYAZA.lean`), split by
the answer `T` of the rule at `y` (frame `1`) in the triple `flipR (flipR y a) e`, `y`,
`flipR (flipR y b) a` (pairwise distance 2, common neighbour `flipR y a`).

Proof (hub task #2647): one robot each on `x`, `z`, `y`, round-robin order `x`, `z`, `y`. Round 0:
`x` leaves along `e` (`hE`); round 1: `z` moves along `a` (`hZ`, frame swapping `a` and `e` when
`i = e`); from then on the robot at `y` stays by `hT` (frame `1`), the robot at
`flipR (flipR y a) e` by `hT` through the frame swapping `a` and `e`, and the robot at
`flipR (flipR y b) a` through the frame swapping `a` and `b`: frozen on three nodes, never gathered.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, `Z` along a or e, `T` tStay | `path3_bad_endOut_high_cStay_yToward_zSide_tStay` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYAZAT0

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A node of the hypercube of dimension `d`, written as a word `Fin d → Bool` of `d` bits. -/
abbrev WordT0 (d : ℕ) := Fin d → Bool
/-- A local frame of a robot: a permutation of the `d` coordinates `Fin d`. -/
abbrev FrameT0 (d : ℕ) := Equiv.Perm (Fin d)

/-- For the word `p` and the coordinate `i`, `flipR p i` has at `i` the negated bit `!(p i)`. -/
private theorem flipAtT0 {d : ℕ} (p : WordT0 d) (i : Fin d) :
    flipR p i i = !(p i) := by
  cases h : p i <;> simp [flipR, h]

/-- For the word `p`, coordinates `i` and `j` with `h : j ≠ i`, `flipR p i` agrees with `p` at `j`. -/
private theorem flipOffT0 {d : ℕ} (p : WordT0 d) {i j : Fin d} (h : j ≠ i) :
    flipR p i j = p j := by
  cases hp : p j <;> simp [flipR, hp, h]

/-- Flipping the same coordinate `i` twice returns the word `p`: `flipR (flipR p i) i = p`. -/
private theorem flipBackT0 {d : ℕ} (p : WordT0 d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext j
  by_cases h : j = i
  · subst j
    rw [flipAtT0, flipAtT0]
    cases p i <;> rfl
  · simp only [flipOffT0 _ h]

/-- Flips of the coordinates `i` and `j` commute: `flipR (flipR p i) j = flipR (flipR p j) i`. -/
private theorem flipCommT0 {d : ℕ} (p : WordT0 d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  unfold flipR
  cases p l <;> cases decide (l = i) <;> cases decide (l = j) <;> rfl

/-- The words `p` and `q` are separated: there are two distinct coordinates `i` and `j` where `p` and `q` differ, so they are at distance at least 2. -/
def separatedT0 {d : ℕ} (p q : WordT0 d) : Prop :=
  ∃ i j : Fin d, i ≠ j ∧ p i ≠ q i ∧ p j ≠ q j

/-- `separatedT0` is symmetric: from `h : separatedT0 p q` we get `separatedT0 q p`. -/
private theorem sepSymT0 {d : ℕ} {p q : WordT0 d} (h : separatedT0 p q) :
    separatedT0 q p := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, Ne.symm hi, Ne.symm hj⟩


/-- For distinct coordinates `i` and `j` (`h : i ≠ j`), the word `p` is separated from `flipR (flipR p i) j`. -/
private theorem sepDoubleT0 {d : ℕ} (p : WordT0 d) {i j : Fin d} (h : i ≠ j) :
    separatedT0 p (flipR (flipR p i) j) := by
  refine ⟨i, j, h, ?_, ?_⟩
  · rw [flipOffT0 _ h, flipAtT0]
    cases p i <;> decide
  · rw [flipAtT0, flipOffT0 _ (Ne.symm h)]
    cases p j <;> decide

/-- For distinct coordinates `i` and `j` (`h : i ≠ j`), the words `flipR p i` and `flipR p j` are separated. -/
private theorem sepForkT0 {d : ℕ} (p : WordT0 d) {i j : Fin d} (h : i ≠ j) :
    separatedT0 (flipR p i) (flipR p j) := by
  refine ⟨i, j, h, ?_, ?_⟩
  · rw [flipAtT0, flipOffT0 _ h]
    cases p i <;> decide
  · rw [flipOffT0 _ (Ne.symm h), flipAtT0]
    cases p j <;> decide

/-- For the frame `π`, `π.symm i = j` holds exactly when `i = π j`. -/
private theorem inverseEqT0 {d : ℕ} (π : FrameT0 d) (i j : Fin d) :
    π.symm i = j ↔ i = π j := by
  constructor
  · intro h
    simpa only [Equiv.apply_symm_apply] using congrArg π h
  · intro h
    simpa only [Equiv.symm_apply_apply] using congrArg π.symm h

/-- Seen through the frame `π` with shift `s`, `hframe s π (flipR p j)` equals `flipR (hframe s π p) (π j)`: flipping the coordinate `j` of `p` flips the coordinate `π j` of the framed word. -/
private theorem frameFlipT0 {d : ℕ} (s p : WordT0 d) (π : FrameT0 d) (j : Fin d) :
    hframe s π (flipR p j) = flipR (hframe s π p) (π j) := by
  funext i
  simp only [hframe, flipR, inverseEqT0]
  cases s i <;> cases p (π.symm i) <;> cases decide (i = π j) <;> rfl

/-- Composing frames: framing `z` first through `p` and `f`, then through `hframe s π p` and `f.trans π`, gives the same word as framing `z` through `p` and `f` and then through `s` and `π`. The equality holds for all words `s`, `p`, `z` and frames `π`, `f`; there is no hypothesis. -/
private theorem frameCompT0 {d : ℕ} (s p : WordT0 d) (π f : FrameT0 d) (z : WordT0 d) :
    hframe (hframe s π p) (f.trans π) z = hframe s π (hframe p f z) := by
  funext i
  change xor (xor (s i) (p (π.symm i))) (z (f.symm (π.symm i))) =
    xor (s i) (xor (p (π.symm i)) (z (f.symm (π.symm i))))
  cases s i <;> cases p (π.symm i) <;> cases z (f.symm (π.symm i)) <;> rfl

/-- The shift by which `hframe (shiftT0 y p π) π y` recovers `p`: at each coordinate `i` it is `p i` xor `y (π.symm i)`, so framing `y` through it cancels the `y (π.symm i)` term. -/
def shiftT0 {d : ℕ} (y p : WordT0 d) (π : FrameT0 d) : WordT0 d :=
  fun i => xor (p i) (y (π.symm i))

/-- Framing `y` through the shift `shiftT0 y p π` and the frame `π` recovers `p`. -/
private theorem shiftAtT0 {d : ℕ} (y p : WordT0 d) (π : FrameT0 d) :
    hframe (shiftT0 y p π) π y = p := by
  funext i
  change xor (xor (p i) (y (π.symm i))) (y (π.symm i)) = p i
  cases p i <;> cases y (π.symm i) <;> rfl

/-- Moving from `p` through the frame `f` on the answer `some i` lands on `flipR p (f i)`: the frame reads coordinate `i` as the coordinate `f i` of `p`. -/
private theorem destFlipT0 {d : ℕ} (p : WordT0 d) (f : FrameT0 d) (i : Fin d) :
    hdest p f (some i) = flipR p (f i) := by
  funext j
  simp only [hdest, hframe, unitW, flipR, inverseEqT0]

/-- Where a robot at `p`, seeing the team `c` through the frame `f` with multiplicity `.none`, moves under the rule `u`: the answer `u.move d (hview .none c p f)` is interpreted from `p` through `f` by `hdest`. -/
abbrev moveT0 {d k : ℕ} (u : HRule) (c : Fin k → WordT0 d)
    (p : WordT0 d) (f : FrameT0 d) : WordT0 d :=
  hdest p f (u.move d (hview .none c p f))

/-- The view with multiplicity `.none` depends only on which words are occupied. If `h` says that every word `w` is in the range of `c` exactly when it is in the range of `c'`, then the views at `p` through `f` from `c` and from `c'` agree. -/
private theorem viewOccT0 {d k l : ℕ} (c : Fin k → WordT0 d) (c' : Fin l → WordT0 d)
    (p : WordT0 d) (f : FrameT0 d)
    (h : ∀ w, (∃ i, c i = w) ↔ ∃ i, c' i = w) :
    hview .none c p f = hview .none c' p f := by
  funext z
  rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite]
  exact if_congr (h _) rfl rfl

/-- The destination `moveT0 u c p f` depends only on which words are occupied. If `h` says that every word `w` is in the range of `c` exactly when it is in the range of `c'`, then the destinations from `c` and from `c'` agree. -/
private theorem moveOccT0 {d k l : ℕ} (u : HRule)
    (c : Fin k → WordT0 d) (c' : Fin l → WordT0 d) (p : WordT0 d) (f : FrameT0 d)
    (h : ∀ w, (∃ i, c i = w) ↔ ∃ i, c' i = w) :
    moveT0 u c p f = moveT0 u c' p f := by
  unfold moveT0
  rw [viewOccT0 c c' p f h]

/-- Reframing commutes with moving. Framing every word of the team `c` and the robot's word `p` through `s` and `π`, and composing the frame `f` with `π`, gives the framing through `s` and `π` of the destination `moveT0 u c p f`. -/
private theorem moveFrameT0 {d k : ℕ} (u : HRule) (c : Fin k → WordT0 d)
    (p : WordT0 d) (f : FrameT0 d) (s : WordT0 d) (π : FrameT0 d) :
    moveT0 u (fun i => hframe s π (c i)) (hframe s π p) (f.trans π) =
      hframe s π (moveT0 u c p f) := by
  have hv : hview .none (fun i => hframe s π (c i)) (hframe s π p) (f.trans π) =
      hview .none c p f := by
    funext z
    rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite, frameCompT0]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Helpers09.hframe_inj s π hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, congrArg (hframe s π) hi⟩
  unfold moveT0
  rw [hv]
  cases u.move d (hview .none c p f) with
  | none => rfl
  | some j => exact frameCompT0 s p π f (unitW j)

/-- Occupancy of the three-word team `![p, q, r]`: a word `w` occurs in the team exactly when `w` is `p`, `q` or `r`. -/
private theorem triOccT0 {d : ℕ} (p q r w : WordT0 d) :
    (∃ i : Fin 3, (![p, q, r] : Fin 3 → WordT0 d) i = w) ↔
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

/-- A team `c` is good when two of its robots occupy separated words, i.e. words differing in at least two coordinates. -/
def goodT0 {d k : ℕ} (c : Fin k → WordT0 d) : Prop :=
  ∃ i j, separatedT0 (c i) (c j)

/-- A good team `c` is not gathered: if `h : goodT0 c` gives indices `i` and `j` with `separatedT0 (c i) (c j)`, then `c i` and `c j` differ at some coordinate, so `c` cannot be `Gathered`. -/
private theorem goodApartT0 {d k : ℕ} {c : Fin k → WordT0 d} (h : goodT0 c) :
    ¬ Gathered c := by
  rintro hg
  obtain ⟨i, j, hsep⟩ := h
  obtain ⟨a, _, _, ha, _⟩ := hsep
  exact ha (congrFun (hg i j) a)

/-- The robot activated at round `t` in the round-robin order on `Fin 3`: the index `t % 3`, cycling `0`, `1`, `2`, `0`, …. -/
def activeT0 (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

def scheduleT0 (t : ℕ) : Set (Fin 3) := {activeT0 t}

private theorem scheduleOkT0 :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order scheduleT0 := by
  have hsingle (t : ℕ) : ∃ j : Fin 3, scheduleT0 t = {j} :=
    ⟨activeT0 t, rfl⟩
  have hnext (j : Fin 3) (t : ℕ) : ∃ s, t < s ∧ j ∈ scheduleT0 s := by
    refine ⟨(t + 1) * 3 + j.val, by omega, ?_⟩
    change j ∈ ({activeT0 ((t + 1) * 3 + j.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change j.val = ((t + 1) * 3 + j.val) % 3
    have hj := j.isLt
    omega
  have hfair (j : Fin 3) (t : ℕ) : ∃ s, t ≤ s ∧ j ∈ scheduleT0 s := by
    obtain ⟨s, hs, hj⟩ := hnext j t
    exact ⟨s, Nat.le_of_lt hs, hj⟩
  have hrr : RoundRobin scheduleT0 := by
    refine ⟨(1 : Equiv.Perm (Fin 3)), ?_⟩
    intro t
    first
    | rfl
    | intro j hj
      have he : activeT0 t = j := by
        apply Fin.ext
        change t % 3 = j.val
        omega
      change ({activeT0 t} : Set (Fin 3)) = {j}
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
    | exact fun t => ⟨activeT0 t, rfl⟩
    | exact True.intro
    | apply And.intro

def stepT0 {d : ℕ} (u : HRule) (c : Fin 3 → WordT0 d)
    (i : Fin 3) (f : FrameT0 d) : Fin 3 → WordT0 d :=
  Function.update c i (moveT0 u c (c i) f)

private theorem runBadT0 {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (c : Fin 3 → WordT0 d) (pos : ℕ → Fin 3 → WordT0 d) (f : ℕ → FrameT0 d)
    (h0 : pos 0 = c) (hs : ∀ t, pos (t + 1) = stepT0 u (pos t) (activeT0 t) (f t))
    (hg : ∀ t, ¬ Gathered (pos t)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  let ex : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u :=
    { pos := pos
      active := scheduleT0
      frame := fun t _ => f t
      start := h0
      step_active := by
        intro t j hj
        have he : j = activeT0 t := hj
        subst j
        rw [hs, stepT0, Function.update_self]
        rfl
      step_idle := by
        intro t j hj
        have he : j ≠ activeT0 t := hj
        rw [hs, stepT0]
        exact Function.update_of_ne he _ _
      sched := scheduleOkT0 }
  intro hsolves
  exact not_gathers_of_forall hg (hsolves.2 ex)

private theorem stepTriT0 {d : ℕ} (u : HRule) (p q r : WordT0 d) (f : FrameT0 d) :
    stepT0 u ![p, q, r] 0 f = ![moveT0 u ![p, q, r] p f, q, r] ∧
    stepT0 u ![p, q, r] 1 f = ![p, moveT0 u ![p, q, r] q f, r] ∧
    stepT0 u ![p, q, r] 2 f = ![p, q, moveT0 u ![p, q, r] r f] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

private theorem moveViaTriT0 {d : ℕ} (u : HRule) (p q r m p' q' r' m' : WordT0 d)
    (c' : Fin 3 → WordT0 d) (s : WordT0 d) (π : FrameT0 d)
    (hp : hframe s π p = p') (hq : hframe s π q = q') (hr : hframe s π r = r')
    (hm : hframe s π m = m')
    (hc : ∀ w, (p' = w ∨ q' = w ∨ r' = w) ↔ ∃ i, c' i = w) :
    moveT0 u c' m' ((1 : FrameT0 d).trans π) = hframe s π (moveT0 u ![p, q, r] m 1) := by
  have hf : (fun i => hframe s π ((![p, q, r] : Fin 3 → WordT0 d) i)) = ![p', q', r'] := by
    funext i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  rw [← moveFrameT0 u ![p, q, r] m 1 s π, hf, hm]
  exact moveOccT0 u c' ![p', q', r'] m' _ (fun w => by rw [triOccT0]; exact (hc w).symm)

private theorem timedRunT0 {d : ℕ} (hd : 1 ≤ d) (u : HRule) (c : Fin 3 → WordT0 d)
    (P : ℕ → (Fin 3 → WordT0 d) → Prop) (h0 : P 0 c)
    (hs : ∀ t c', P t c' → ∃ f, P (t + 1) (stepT0 u c' (activeT0 t) f))
    (hg : ∀ t c', P t c' → ¬ Gathered c') :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  classical
  have he (t : ℕ) (c' : Fin 3 → WordT0 d) :
      ∃ f, P t c' → P (t + 1) (stepT0 u c' (activeT0 t) f) := by
    by_cases hp : P t c'
    · obtain ⟨f, hf⟩ := hs t c' hp
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun hh => (hp hh).elim⟩
  let f (t : ℕ) (c' : Fin 3 → WordT0 d) := Classical.choose (he t c')
  let pos : ℕ → Fin 3 → WordT0 d := fun n =>
    Nat.rec (motive := fun _ => Fin 3 → WordT0 d) c
      (fun t c' => stepT0 u c' (activeT0 t) (f t c')) n
  refine runBadT0 hd u c pos (fun t => f t (pos t)) rfl (fun _ => rfl) ?_
  have hp : ∀ t, P t (pos t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact Classical.choose_spec (he t (pos t)) ih
  exact fun t => hg t _ (hp t)

private theorem frozenRunT0 {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (c0 c1 c2 : Fin 3 → WordT0 d) (f0 f1 : FrameT0 d)
    (h0 : stepT0 u c0 0 f0 = c1) (h1 : stepT0 u c1 1 f1 = c2)
    (h2 : ∀ i, ∃ f, stepT0 u c2 i f = c2)
    (hg0 : goodT0 c0) (hg1 : goodT0 c1) (hg2 : goodT0 c2) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c0⟩ := by
  refine timedRunT0 hd u c0
    (fun t c => (t = 0 ∧ c = c0) ∨ (t = 1 ∧ c = c1) ∨ (2 ≤ t ∧ c = c2))
    (Or.inl ⟨rfl, rfl⟩) ?_ ?_
  · intro t c hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ht, rfl⟩
    · exact ⟨f0, Or.inr (Or.inl ⟨rfl, h0⟩)⟩
    · exact ⟨f1, Or.inr (Or.inr ⟨le_refl _, h1⟩)⟩
    · obtain ⟨f, hf⟩ := h2 (activeT0 t)
      exact ⟨f, Or.inr (Or.inr ⟨by omega, hf⟩)⟩
  · intro t c hp
    rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact goodApartT0 hg0
    · exact goodApartT0 hg1
    · exact goodApartT0 hg2

private theorem packT0 {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : WordT0 d) (a b : Fin d)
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

/-- The three rounds: `x` leaves along `e` (`hE`), `z` moves along `a` (`hZ`, frame swapping `a`
and `e` when `i = e`); then every robot of the triple sees the view of `hT` up to a frame and
stays. -/
private theorem tStayT0 {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : WordT0 d) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (i : Fin d) (hi : i = a ∨ i = e)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some i)
    (hT : u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1) = none) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ := by
  have hwy : separatedT0 (flipR (flipR y a) e) y := sepSymT0 (sepDoubleT0 y (Ne.symm hea))
  -- round 0
  have hs0 : stepT0 u ![flipR y a, flipR y b, y] 0 1 = ![flipR (flipR y a) e, flipR y b, y] := by
    have ho := moveOccT0 u ![flipR y a, flipR y b, y] ![flipR y a, y, flipR y b] (flipR y a) 1
      (fun v => by simp only [triOccT0]; tauto)
    have hm : moveT0 u ![flipR y a, flipR y b, y] (flipR y a) 1 = flipR (flipR y a) e := by
      rw [ho]
      change hdest (flipR y a) 1
        (u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1)) = _
      rw [hE, destFlipT0]
      rfl
    rw [(stepTriT0 u _ _ _ 1).1, hm]
  -- round 1
  have hs1 : ∃ f, stepT0 u ![flipR (flipR y a) e, flipR y b, y] 1 f =
      ![flipR (flipR y a) e, flipR (flipR y b) a, y] := by
    have hz0 : moveT0 u ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1 = flipR (flipR y b) i := by
      change hdest (flipR y b) 1
        (u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1)) = _
      rw [hZ, destFlipT0]
      rfl
    rcases hi with hia | hie
    · refine ⟨1, ?_⟩
      have ho := moveOccT0 u ![flipR (flipR y a) e, flipR y b, y]
        ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1
        (fun v => by simp only [triOccT0]; tauto)
      rw [(stepTriT0 u _ _ _ 1).2.1, ho, hz0, hia]
    · let τ : FrameT0 d := Equiv.swap a e
      have hτa : τ a = e := Equiv.swap_apply_left a e
      have hτe : τ e = a := Equiv.swap_apply_right a e
      have hτb : τ b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb)
      let s := shiftT0 (flipR y b) (flipR y b) τ
      have hz : hframe s τ (flipR y b) = flipR y b := shiftAtT0 _ _ τ
      have hy : hframe s τ y = y := by
        have h1 := frameFlipT0 s (flipR y b) τ b
        rw [flipBackT0, hz, hτb, flipBackT0] at h1
        exact h1
      have hw : hframe s τ (flipR (flipR y a) e) = flipR (flipR y a) e := by
        rw [frameFlipT0, frameFlipT0, hy, hτa, hτe, flipCommT0 y e a]
      have hm := moveViaTriT0 u (flipR (flipR y a) e) y (flipR y b) (flipR y b)
        (flipR (flipR y a) e) y (flipR y b) (flipR y b)
        ![flipR (flipR y a) e, flipR y b, y] s τ hw hy hz hz
        (fun v => by rw [triOccT0]; tauto)
      rw [hz0, hie, frameFlipT0, hz, hτe] at hm
      refine ⟨(1 : FrameT0 d).trans τ, ?_⟩
      rw [(stepTriT0 u _ _ _ _).2.1, hm]
  obtain ⟨f1, hs1⟩ := hs1
  have hL : moveT0 u ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1 = y := by
    change hdest y 1 (u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1)) = y
    rw [hT]
    rfl
  refine frozenRunT0 hd u _ _ _ 1 f1 hs0 hs1 ?_ ⟨0, 1, sepForkT0 y hab⟩ ⟨0, 2, hwy⟩ ⟨0, 2, hwy⟩
  intro k
  fin_cases k
  · -- the robot at `x'`: frame `y ↦ x'`, swapping `a` and `e`
    let τ : FrameT0 d := Equiv.swap a e
    have hτa : τ a = e := Equiv.swap_apply_left a e
    have hτe : τ e = a := Equiv.swap_apply_right a e
    have hτb : τ b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb)
    let s := shiftT0 y (flipR (flipR y a) e) τ
    have hy : hframe s τ y = flipR (flipR y a) e := shiftAtT0 _ _ τ
    have hw : hframe s τ (flipR (flipR y a) e) = y := by
      rw [frameFlipT0, frameFlipT0, hy, hτa, hτe]
      funext l
      simp only [flipR]
      cases y l <;> cases decide (l = a) <;> cases decide (l = e) <;> rfl
    have hz : hframe s τ (flipR (flipR y b) a) = flipR (flipR y b) a := by
      rw [frameFlipT0, frameFlipT0, hy, hτb, hτa]
      funext l
      simp only [flipR]
      cases y l <;> cases decide (l = a) <;> cases decide (l = b) <;> cases decide (l = e) <;> rfl
    have hm := moveViaTriT0 u (flipR (flipR y a) e) y (flipR (flipR y b) a) y
      y (flipR (flipR y a) e) (flipR (flipR y b) a) (flipR (flipR y a) e)
      ![flipR (flipR y a) e, flipR (flipR y b) a, y] s τ hw hy hz hy
      (fun v => by rw [triOccT0]; tauto)
    rw [hL, hy] at hm
    refine ⟨(1 : FrameT0 d).trans τ, ?_⟩
    exact (stepTriT0 u _ _ _ _).1.trans (by rw [hm])
  · -- the robot at `z''`: frame `y ↦ z''`, swapping `a` and `b`
    let π : FrameT0 d := Equiv.swap a b
    have hπa : π a = b := Equiv.swap_apply_left a b
    have hπb : π b = a := Equiv.swap_apply_right a b
    have hπe : π e = e := Equiv.swap_apply_of_ne_of_ne hea heb
    let s := shiftT0 y (flipR (flipR y b) a) π
    have hy : hframe s π y = flipR (flipR y b) a := shiftAtT0 _ _ π
    have hw : hframe s π (flipR (flipR y a) e) = flipR (flipR y a) e := by
      rw [frameFlipT0, frameFlipT0, hy, hπa, hπe]
      funext l
      simp only [flipR]
      cases y l <;> cases decide (l = a) <;> cases decide (l = b) <;> cases decide (l = e) <;> rfl
    have hz : hframe s π (flipR (flipR y b) a) = y := by
      rw [frameFlipT0, frameFlipT0, hy, hπb, hπa]
      funext l
      simp only [flipR]
      cases y l <;> cases decide (l = a) <;> cases decide (l = b) <;> rfl
    have hm := moveViaTriT0 u (flipR (flipR y a) e) y (flipR (flipR y b) a) y
      (flipR (flipR y a) e) (flipR (flipR y b) a) y (flipR (flipR y b) a)
      ![flipR (flipR y a) e, flipR (flipR y b) a, y] s π hw hy hz hy
      (fun v => by rw [triOccT0]; try tauto)
    rw [hL, hy] at hm
    refine ⟨(1 : FrameT0 d).trans π, ?_⟩
    exact (stepTriT0 u _ _ _ _).2.1.trans (by rw [hm])
  · -- the robot at `y`: frame `1`
    have ho := moveOccT0 u ![flipR (flipR y a) e, flipR (flipR y b) a, y]
      ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1
      (fun v => by simp only [triOccT0]; tauto)
    refine ⟨1, ?_⟩
    exact (stepTriT0 u _ _ _ 1).2.2.trans (by rw [ho, hL])


set_option linter.unusedVariables false in
/-- `Z` along `a` or `e`; then in the triple `{flipR (flipR y a) e, y, flipR (flipR y b) a}` the robot at `y`: the triple then stays. -/
theorem path3_bad_endOut_high_cStay_yToward_zSide_tStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = none)
    (j : Fin d) (hj : j = a ∨ j = e) (hY : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] y 1) = some j)
    (i : Fin d) (hi : i = a ∨ i = e) (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some i)
    (hT : u.move d (hview .none ![flipR (flipR y a) e, y, flipR (flipR y b) a] y 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  exact packT0 hd u y a b (tStayT0 hd u y a b e hab hea heb hE i hi hZ hT)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYAZAT0
