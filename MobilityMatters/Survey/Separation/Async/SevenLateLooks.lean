module

public import MobilityMatters.Survey.Separation.Async.SevenFirstTargets

@[expose] public section

/-!
# Seventh revision for `separation/async`: `HighLooks` holds, so `FirstTargets` is the same as `LowLooks`

Hub task 7180.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, on p. 188 (last signals): before the first clean state and the first complete break, a follower above the start gets no target more than `1/2` above the start | `SevenFirstTargets.HighLooks` by `SevenLateLooks.highLooks` | PROVED, no hypothesis |
| the same bound for places and targets of all followers, up to the first complete break; clean states need not be excluded | `SevenLateLooks.top_run` | PROVED, no hypothesis on the run |
| `FirstTargets` | `SevenLateLooks.firstTargets_iff_low` | PROVED (CONDITIONAL: `SevenFirstTargets.LowLooks`); by the equivalence it cannot be spared, and it is false |
| `Span` | `SevenLateLooks.span_of_low` | PROVED (CONDITIONAL: `SevenFirstTargets.LowLooks`, `SevenSpan.TrueBreaks`); `LowLooks` and `Span` are false |
| one rising *Look* of a follower, even and odd `n` | `rise_last`, `rise_look`, `rise_look_odd` | PROVED |
| ours, the lower half: a *Look* when all followers are more than `3/10` below the start | `SevenFirstTargets.LowLooks` | REFUTED: `not_lowLooks` (`Async/SevenLowLooks.lean`, task 7190) |
| `PhiDrops`, `FewReturns` (both false), `StartLength`, `StartEnds`, `RowOver`, `OverClean` | | not used here |

Heights are in grid units, measured from the highest start; `d j` is the rank of the colour of the follower `j`, and a
follower *shows* the height plus the rank.

## Why

**No history of a leader is needed for the upper half.**  Every signal is replaced by "the follower goes down by any amount,
at any time" (`Looks`).  A follower rises only by a last signal: it reads some `Ξ` and a rank `k` for itself, and all other
followers show `Ξ` (`RiseOne`, `RiseTwo`, `RiseMid`).  So robots that show different heights block each other.

* **Leaders of one colour** (even `n`), rank `c` (`InvOne`).  Only `c` is read.  A follower of a higher rank that is on its way
  up blocks all others.  While one robot is above the start, the others of higher rank show at most `c + 1/4`; so its row is at
  most `1/4` above the start.  If all others have the rank `c`, all three would have to be nearest to a base of a leader, but
  only two are.
* **Leaders of two colours** (even `n`), rank `u` in the own half and `v` in the other (`InvTwo`).  All others show `Ξ`
  exactly, and one *Look* rises by at most `1/4`.  While `f` is above the start, the others show at most `max (u + 1/4) v`, and
  while it is more than `1/4` above, at most `min (u + 1/2) (v + 1/4)`, up to named exceptions (`Shows`).
* **Odd `n`** (`InvMid`).  Every colour has two robots and only one robot leads.  So some follower has the rank `1`, and beside
  every follower there is one of rank `1` or `2`; a robot above the start reads only the ranks `1` and `2`.  All others but
  one show at most `9/4`, and at most `3/2` once the robot is more than `1/4` above the start.

The bound `1/2` is reached in the abstract system, so this argument gives no better one for all `n`.

## What is left (a flat list)

1. `LowLooks`, signals.  A leader inside its base comes down to the followers only straight down, begun while no follower is
   more than `3/4` below it.  From then on it keeps its abscissa and serves one follower only.  To prove: the other followers of
   its half cannot all be sent down before that, although their targets may be old.  This needs invariants on what a leader has
   served, for **both** kinds of a pending leader (down, and out over its base column, where it can serve two followers under
   two different `Ξ`).  By hand I found no run; this is not a proof.
2. `LowLooks`, last signals: the `Ξ` that is read is not more than `1/20` below the start.

## Search: evidence, not a proof

* **The abstract system**, integer arithmetic on a lattice, all idle starts in a window: `n = 6`, heights in quarters, two and
  three colours, and in eighths, two colours: greatest target exactly `1/2`.  `n = 5`, quarters, two and three colours: at most
  `1/2`; four colours: `3/4`, but only in teams in which a colour has one robot.  The invariant for odd `n` was tested first.
* **`LowLooks`**, own C++ program with the literal rule, starts aimed at it (leaders on signal points, also for a wrong rank;
  one level or two), **doubles with tolerance `10⁻⁷`, not exact arithmetic**, values taken as different differ by at least
  `5·10⁻⁷`.  Runs of 100, 100 and 60 s, `n = 6` with two and three colours and `n = 5` with two, `5·10⁸` steps: deepest target
  `κ + 1/2` below the start (`κ + 4/5` allowed), and no state with all followers more than `3/10` below the start.  So the
  states that `LowLooks` speaks of were **not** reached, and the search says little about them.  Control: the sixth revision
  goes `17.0` below the start in 30 s.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenLateLooks

open SevenSpan (Look plc tgt)

/-! ## The abstract last signals

`p` and `g` are the heights of the places and of the targets of the followers above the highest start, `d` the ranks of
their colours.  A place moves between itself and its target (`Moves`); a *Look* lowers a target by any amount, or raises it
by a rule `R` (`Looks`). -/

section abstractCore

variable {ι : Type*} {p g p' g' d u v : ι → ℝ} {Φ : ι → Prop} {c X : ℝ}

/-- Every place moves towards its target, or stays. -/
def Moves (p g p' : ι → ℝ) : Prop := ∀ j, (p j ≤ p' j ∧ p' j ≤ g j) ∨ (g j ≤ p' j ∧ p' j ≤ p j)

/-- The robot `w` looks: its target gets lower than its place, or it rises by the rule `R`. -/
def Looks (R : (ι → ℝ) → ι → ℝ → Prop) (p g g' : ι → ℝ) (w : ι) : Prop :=
  (∀ j, j ≠ w → g' j = g j) ∧ (g' w ≤ p w ∨ p w < g' w ∧ R p w (g' w))

theorem Moves.le (h : Moves p g p') {j : ι} {K : ℝ} (h1 : p j ≤ K) (h2 : g j ≤ K) : p' j ≤ K := by
  rcases h j with h | h <;> linarith [h.1, h.2]

theorem Moves.add_le (h : Moves p g p') {j : ι} {a K : ℝ} (h1 : p j + a ≤ K) (h2 : g j + a ≤ K) : p' j + a ≤ K := by
  rcases h j with h | h <;> linarith [h.1, h.2]

theorem Moves.pend (h : Moves p g p') {j : ι} (h1 : p' j < g j) : p j < g j ∧ p j ≤ p' j := by
  rcases h j with h | h
  · exact ⟨by linarith [h.1], h.1⟩
  · exact absurd h1 (not_lt.2 h.1)

theorem Moves.down (h : Moves p g p') {j : ι} (h1 : g j ≤ p j) : p' j ≤ p j ∧ g j ≤ p' j := by
  rcases h j with h | h
  · exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · exact ⟨h.2, h.1⟩

theorem Moves.high (h : Moves p g p') {j : ι} {K : ℝ} (h1 : K < p' j ∨ K < g j) : K < p j ∨ K < g j := by
  by_contra hn
  rw [not_or, not_lt, not_lt] at hn
  rcases h1 with h1 | h1
  · exact absurd h1 (not_lt.2 (h.le hn.1 hn.2))
  · exact absurd h1 (not_lt.2 hn.2)

/-! ### Both leaders have one colour, of rank `c` -/

/-- A rise by a last signal when all leaders have the rank `c`: the followers of other ranks show `Ξ` exactly. -/
def RiseOne (d : ι → ℝ) (Φ : ι → Prop) (c : ℝ) (p : ι → ℝ) (w : ι) (τ : ℝ) : Prop :=
  ∃ Ξ, (Ξ - c - 1 / 4 ≤ p w ∧ p w ≤ Ξ - c + 1 / 4) ∧ τ ≤ Ξ - c + 1 / 4 ∧ (d w = c → Φ w) ∧
    ∀ j, j ≠ w → p j + d j = Ξ ∨ (d j = c ∧ Ξ - 1 / 4 ≤ p j + c ∧ p j + c ≤ Ξ + 1 / 4)

/-- The invariant for leaders of one colour. -/
structure InvOne (d : ι → ℝ) (Φ : ι → Prop) (c : ℝ) (p g : ι → ℝ) : Prop where
  mis : ∀ j i, i ≠ j → c + 1 ≤ d j → c ≤ d i → p j < g j → g i ≤ p i ∧ p i + d i ≤ p j + c + 1 / 2
  own : ∀ i j, j ≠ i → d i = c → c + 1 ≤ d j → p i < g i → p j + d j ≤ p i + c + 1 / 4
  low : ∀ f i, i ≠ f → d f ≤ c - 1 → p i ≤ 0 ∧ g i ≤ 0
  cap : ∀ f j, j ≠ f → c ≤ d f → c + 1 ≤ d j → (0 < p f ∨ 0 < g f) → p j + d j ≤ c + 1 / 4 ∧ g j + d j ≤ c + 1 / 4
  call : ∀ j, d j = c → (0 < p j ∨ 0 < g j) → Φ j
  two : ∀ f i j, i ≠ f → j ≠ f → i ≠ j → d f ≤ c - 1 → c + 1 ≤ d i → c + 1 ≤ d j → (0 < p f ∨ 0 < g f) →
    (p i + d i ≤ c + 1 / 4 ∧ g i + d i ≤ c + 1 / 4) ∨ (p j + d j ≤ c + 1 / 4 ∧ g j + d j ≤ c + 1 / 4)
  top : ∀ j, p j ≤ 1 / 2 ∧ g j ≤ 1 / 2

theorem InvOne.start (h0 : ∀ j, p j ≤ 0) : InvOne d Φ c p p where
  mis j _ _ _ _ h := absurd h (lt_irrefl _)
  own i _ _ _ _ h := absurd h (lt_irrefl _)
  low _ i _ _ := ⟨h0 i, h0 i⟩
  cap f _ _ _ _ h := absurd (h.elim id id) (not_lt.2 (h0 f))
  call j _ h := absurd (h.elim id id) (not_lt.2 (h0 j))
  two f _ _ _ _ _ _ _ _ h := absurd (h.elim id id) (not_lt.2 (h0 f))
  top j := ⟨by linarith [h0 j], by linarith [h0 j]⟩

theorem InvOne.moves (I : InvOne d Φ c p g) (M : Moves p g p') : InvOne d Φ c p' g where
  mis j i hij hj hi h := by
    obtain ⟨h1, h2⟩ := M.pend h
    obtain ⟨a, b⟩ := I.mis j i hij hj hi h1
    exact ⟨(M.down a).2, by linarith [(M.down a).1]⟩
  own i j hij hi hj h := by
    obtain ⟨h1, h2⟩ := M.pend h
    have a := I.own i j hij hi hj h1
    have : g j ≤ p j := by
      by_contra hn
      exact absurd h1 (not_lt.2 (I.mis j i hij.symm hj hi.ge (not_le.1 hn)).1)
    linarith [(M.down this).1]
  low f i h hf := by
    obtain ⟨a, b⟩ := I.low f i h hf
    exact ⟨M.le a b, b⟩
  cap f j h hf hj hh := by
    obtain ⟨a, b⟩ := I.cap f j h hf hj (M.high hh)
    exact ⟨M.add_le a b, b⟩
  call j hj hh := I.call j hj (M.high hh)
  two f i j h1 h2 h3 hf hi hj hh := by
    rcases I.two f i j h1 h2 h3 hf hi hj (M.high hh) with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨M.add_le a b, b⟩
    · exact .inr ⟨M.add_le a b, b⟩
  top j := ⟨M.le (I.top j).1 (I.top j).2, (I.top j).2⟩

theorem InvOne.lower (I : InvOne d Φ c p g) {w : ι} (h : ∀ j, j ≠ w → g' j = g j) (hw : g' w ≤ p w) :
    InvOne d Φ c p g' := by
  have hh : ∀ {j : ι}, (0 < p j ∨ 0 < g' j) → 0 < p j ∨ 0 < g j := fun {j} hj => by
    by_cases e : j = w
    · subst e; exact .inl (hj.elim id fun h => h.trans_le hw)
    · rwa [h j e] at hj
  have pe : ∀ {j : ι}, p j < g' j → j ≠ w ∧ p j < g j := fun {j} hj => by
    by_cases e : j = w
    · subst e; exact absurd hj (not_lt.2 hw)
    · exact ⟨e, by rwa [h j e] at hj⟩
  have le : ∀ {j : ι} {a K : ℝ}, p j + a ≤ K → g j + a ≤ K → g' j + a ≤ K := fun {j a K} h1 h2 => by
    by_cases e : j = w
    · subst e; linarith
    · rwa [h j e]
  have le0 : ∀ {j : ι} {K : ℝ}, p j ≤ K → g j ≤ K → g' j ≤ K := fun {j K} h1 h2 => by
    by_cases e : j = w
    · subst e; linarith
    · rwa [h j e]
  exact
  { mis := fun j i hij hj hi hp => by
      obtain ⟨a, b⟩ := I.mis j i hij hj hi (pe hp).2
      exact ⟨le0 le_rfl a, b⟩
    own := fun i j hij hi hj hp => I.own i j hij hi hj (pe hp).2
    low := fun f i hi hf => ⟨(I.low f i hi hf).1, le0 (I.low f i hi hf).1 (I.low f i hi hf).2⟩
    cap := fun f j hj hf hd hp => by
      obtain ⟨a, b⟩ := I.cap f j hj hf hd (hh hp)
      exact ⟨a, le a b⟩
    call := fun j hj hp => I.call j hj (hh hp)
    two := fun f i j h1 h2 h3 hf hi hj hp => by
      rcases I.two f i j h1 h2 h3 hf hi hj (hh hp) with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨a, le a b⟩
      · exact .inr ⟨a, le a b⟩
    top := fun j => ⟨(I.top j).1, le0 (I.top j).1 (I.top j).2⟩ }

theorem InvOne.rise (tri : ∀ j, d j = c ∨ c + 1 ≤ d j ∨ d j ≤ c - 1)
    (three : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Φ i → Φ j → Φ k → False)
    (four : ∀ f : ι, ∃ i j k, i ≠ f ∧ j ≠ f ∧ k ≠ f ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (I : InvOne d Φ c p g) {w : ι} (h : ∀ j, j ≠ w → g' j = g j) (hw : p w < g' w) (hR : RiseOne d Φ c p w (g' w)) :
    InvOne d Φ c p g' := by
  obtain ⟨Ξ, ⟨a1, a2⟩, a3, a4, a5⟩ := hR
  have ex : ∀ {j : ι}, j ≠ w → d j ≠ c → p j + d j = Ξ := fun {j} hj hd => (a5 j hj).resolve_right fun h => hd h.1
  have near : ∀ {j : ι}, j ≠ w → Ξ - 1 / 4 ≤ p j + d j ∧ p j + d j ≤ Ξ + 1 / 4 := fun {j} hj => by
    rcases a5 j hj with h | ⟨h, h1, h2⟩
    · constructor <;> linarith
    · rw [h]; exact ⟨h1, h2⟩
  have k1 : c ≤ d w → ∀ {j : ι}, j ≠ w → c + 1 ≤ d j → g j ≤ p j := fun hd {j} hj hj' => by
    by_contra hn
    have := (I.mis j w hj.symm hj' hd (not_le.1 hn)).2
    linarith [ex hj (by linarith)]
  have k2 : c + 1 ≤ d w → ∀ {i : ι}, i ≠ w → d i = c → g i ≤ p i := fun hd {i} hi hi' => by
    by_contra hn
    have := I.own i w hi.symm hi' hd (not_le.1 hn)
    have := (near hi).2
    linarith
  have fine : g' w ≤ 1 / 2 := by
    by_contra hn
    rw [not_le] at hn
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := four w
    have up : ∀ {i : ι}, i ≠ w → c ≤ d i := fun {i} hi => by
      by_contra hd
      have hd' : d i ≤ c - 1 := ((tri i).resolve_left fun h => hd h.ge).resolve_left fun h => hd (by linarith)
      linarith [ex hi (by linarith), (I.top i).1]
    have hp : 0 < p w := by linarith
    rcases tri w with hd | hd | hd
    · have all : ∀ {i : ι}, i ≠ w → Φ i := fun {i} hi => by
        rcases tri i with h | h | h
        · exact I.call i h (.inl (by linarith [(near hi).1]))
        · have := (I.cap w i hi hd.ge h (.inl hp)).1
          linarith [ex hi (by linarith)]
        · linarith [up hi]
      exact three i j k hij hik hjk (all hi) (all hj) (all hk)
    · have all : ∀ {i : ι}, i ≠ w → Φ i := fun {i} hi => by
        rcases tri i with h | h | h
        · exact I.call i h (.inl (by linarith [(near hi).1]))
        · have := (I.cap w i hi (by linarith) h (.inl hp)).1
          linarith [ex hi (by linarith)]
        · linarith [up hi]
      exact three i j k hij hik hjk (all hi) (all hj) (all hk)
    · have all : ∀ {i : ι}, i ≠ w → c + 1 ≤ d i := fun {i} hi => by
        rcases tri i with h | h | h
        · linarith [(near hi).1, (I.low w i hi hd).1]
        · exact h
        · linarith [up hi]
      have ei := ex hi (by linarith [all hi])
      have ej := ex hj (by linarith [all hj])
      rcases I.two w i j hi hj hij hd (all hi) (all hj) (.inl hp) with h | h <;> linarith [h.1]
  have hh : ∀ {j : ι}, j ≠ w → (0 < p j ∨ 0 < g' j) → 0 < p j ∨ 0 < g j := fun {j} hj h' => by rwa [h j hj] at h'
  refine ⟨fun j i hij hj hi hp => ?_, fun i j hij hi hj hp => ?_, fun f i hi hf => ?_, fun f j hj hf hd hp => ?_,
    fun j hj hp => ?_, fun f i j h1 h2 h3 hf hi hj hp => ?_, fun j => ⟨(I.top j).1, ?_⟩⟩
  · by_cases e : j = w
    · subst e
      rw [h i hij]
      refine ⟨?_, by linarith [(near hij).2]⟩
      rcases tri i with t | t | t
      · exact k2 hj hij t
      · exact k1 (by linarith) hij t
      · linarith
    · rw [h j e] at hp
      by_cases e' : i = w
      · subst e'; exact absurd hp (not_lt.2 (k1 hi e hj))
      · rw [h i e']; exact I.mis j i hij hj hi hp
  · by_cases e : i = w
    · subst e; linarith [ex hij (by linarith)]
    · rw [h i e] at hp; exact I.own i j hij hi hj hp
  · by_cases e : i = w
    · subst e
      refine ⟨(I.low f i hi hf).1, ?_⟩
      linarith [ex hi.symm (by linarith), (I.top f).1]
    · rw [h i e]; exact I.low f i hi hf
  · by_cases e : j = w
    · subst e
      exfalso
      have hp' := hh hj.symm hp
      have old := (I.cap f j hj hf hd hp').1
      have np : g f ≤ p f := by
        rcases tri f with t | t | t
        · exact k2 hd hj.symm t
        · exact k1 (by linarith) hj.symm t
        · linarith
      have : 0 < p f := hp'.elim id fun h => h.trans_le np
      linarith [(near hj.symm).2]
    · rw [h j e]
      by_cases e' : f = w
      · subst e'
        by_cases ho : 0 < p f ∨ 0 < g f
        · exact I.cap f j hj hf hd ho
        · rw [not_or, not_lt, not_lt] at ho
          have t := hp.resolve_left (not_lt.2 ho.1)
          have t1 := ex hj (by linarith)
          have t2 := k1 hf hj hd
          constructor <;> linarith [ho.1]
      · exact I.cap f j hj hf hd (hh e' hp)
  · by_cases e : j = w
    · subst e; exact a4 hj
    · exact I.call j hj (hh e hp)
  · by_cases e' : f = w
    · subst e'
      rw [h i h1, h j h2]
      by_cases ho : 0 < p f ∨ 0 < g f
      · exact I.two f i j h1 h2 h3 hf hi hj ho
      · rw [not_or, not_lt, not_lt] at ho
        have t := hp.resolve_left (not_lt.2 ho.1)
        have t1 := ex h1 (by linarith)
        have t2 := ex h2 (by linarith)
        rcases lt_or_ge (p i) (g i) with q | q
        · have := (I.mis i j h3.symm hi (by linarith) q).1
          right; constructor <;> linarith [ho.1]
        · left; constructor <;> linarith [ho.1]
    · have hp' := hh e' hp
      have ef := ex (j := f) e' (by linarith)
      have tf := (I.top f).1
      have old := I.two f i j h1 h2 h3 hf hi hj hp'
      by_cases e1 : i = w
      · subst e1
        rw [h j (Ne.symm h3)]
        have := k1 (by linarith) (Ne.symm h3) hj
        have t2 := ex (j := j) (Ne.symm h3) (by linarith)
        right; constructor <;> linarith
      · by_cases e2 : j = w
        · subst e2
          rw [h i h3]
          have := k1 (by linarith) h3 hi
          have t2 := ex (j := i) h3 (by linarith)
          left; constructor <;> linarith
        · rw [h i e1, h j e2]; exact old
  · by_cases e : j = w
    · subst e; exact fine
    · rw [h j e]; exact (I.top j).2

/-! ### The leaders have different colours -/

/-- A rise by a last signal when the leader of the own half has the rank `u w` and the other leader the rank `v w`: all
other followers show `Ξ` exactly; the robot goes up to its row, called by the own leader, or `1/4` above it, called by the
other one. -/
def RiseTwo (d u v : ι → ℝ) (Φ : ι → Prop) (p : ι → ℝ) (w : ι) (τ : ℝ) : Prop :=
  ∃ Ξ, (∀ j, j ≠ w → p j + d j = Ξ) ∧
    ((Ξ - u w - 1 / 4 ≤ p w ∧ τ ≤ Ξ - u w ∧ (d w = u w → Φ w)) ∨
      (Ξ - v w ≤ p w ∧ p w ≤ Ξ - v w + 1 / 4 ∧ τ ≤ Ξ - v w + 1 / 4 ∧ (d w = v w → Φ w)))

/-- Place and target of `j` do not show more than `X`. -/
def Cap (d p g : ι → ℝ) (X : ℝ) (j : ι) : Prop := p j + d j ≤ X ∧ g j + d j ≤ X

theorem Cap.mono {X Y : ℝ} {j : ι} (h : Cap d p g X j) (hX : X ≤ Y) : Cap d p g Y j := ⟨h.1.trans hX, h.2.trans hX⟩

theorem Cap.moves {j : ι} (h : Cap d p g X j) (M : Moves p g p') : Cap d p' g X j := ⟨M.add_le h.1 h.2, h.2⟩

/-- `j` rises as a robot that reads its own colour. -/
def Reads (d : ι → ℝ) (Φ : ι → Prop) (p g : ι → ℝ) (j : ι) : Prop := Φ j ∧ ∀ i, i ≠ j → Cap d p g (p j + d j + 1 / 2) i

/-- What the other followers show while `f` is high: at most `X`, up to the exceptions that a rise can make. -/
def Shows (d : ι → ℝ) (Φ : ι → Prop) (p g : ι → ℝ) (X : ℝ) (f : ι) : Prop :=
  (∀ j, j ≠ f → (¬ Φ j → Cap d p g X j) ∧ Cap d p g (X + 1 / 4) j) ∨
  (∃ j, j ≠ f ∧ ∀ l, l ≠ f → l ≠ j → Cap d p g X l) ∨
  ∃ j l, j ≠ f ∧ l ≠ f ∧ l ≠ j ∧ Cap d p g (d f - 1 / 4) j ∧ Cap d p g X l

theorem Shows.mono {Y : ℝ} {f : ι} (h : Shows d Φ p g X f) (hX : X ≤ Y) : Shows d Φ p g Y f := by
  rcases h with h | ⟨j, hj, h⟩ | ⟨j, l, h1, h2, h3, h4, h5⟩
  · exact .inl fun j hj => ⟨fun hn => ((h j hj).1 hn).mono hX, (h j hj).2.mono (by linarith)⟩
  · exact .inr (.inl ⟨j, hj, fun l h1 h2 => (h l h1 h2).mono hX⟩)
  · exact .inr (.inr ⟨j, l, h1, h2, h3, h4, h5.mono hX⟩)

theorem Shows.map {f : ι} (h : Shows d Φ p g X f) (H : ∀ {j Y}, Cap d p g Y j → Cap d p' g' Y j) :
    Shows d Φ p' g' X f := by
  rcases h with h | ⟨j, hj, h⟩ | ⟨j, l, h1, h2, h3, h4, h5⟩
  · exact .inl fun j hj => ⟨fun hn => H ((h j hj).1 hn), H (h j hj).2⟩
  · exact .inr (.inl ⟨j, hj, fun l h1 h2 => H (h l h1 h2)⟩)
  · exact .inr (.inr ⟨j, l, h1, h2, h3, H h4, H h5⟩)

theorem Shows.one {f : ι} (h : Shows d Φ p g X f)
    (three : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Φ i → Φ j → Φ k → False)
    (four : ∀ f : ι, ∃ i j k, i ≠ f ∧ j ≠ f ∧ k ≠ f ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) : ∃ l, l ≠ f ∧ Cap d p g X l := by
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := four f
  rcases h with h | ⟨a, ha, h⟩ | ⟨a, l, h1, h2, h3, h4, h5⟩
  · by_contra hn
    have all : ∀ {i : ι}, i ≠ f → Φ i := fun {i} hi => by
      by_contra hp; exact hn ⟨i, hi, (h i hi).1 hp⟩
    exact three i j k hij hik hjk (all hi) (all hj) (all hk)
  · by_cases e : i = a
    · exact ⟨j, hj, h j hj fun e' => hij (e.trans e'.symm)⟩
    · exact ⟨i, hi, h i hi e⟩
  · exact ⟨l, h2, h5⟩

/-- The invariant for leaders of two colours. -/
structure InvTwo (d u v : ι → ℝ) (Φ : ι → Prop) (p g : ι → ℝ) : Prop where
  step : ∀ j, g j ≤ p j + 1 / 4
  top : ∀ j, p j ≤ 1 / 2 ∧ g j ≤ 1 / 2
  pend : ∀ j, p j < g j → Reads d Φ p g j ∨ (∀ i, i ≠ j → Cap d p g (p j + d j - 1 / 2) i) ∨
    ∀ i, i ≠ j → g j + d j ≤ d i - 1 / 4
  pair : ∀ j l, j ≠ l → p j < g j → p l < g l → ¬ Reads d Φ p g j → ¬ Reads d Φ p g l →
    g j + d j + 1 / 2 ≤ p l + d l ∨ g l + d l + 1 / 2 ≤ p j + d j
  high : ∀ f, (0 < p f ∨ 0 < g f) → Shows d Φ p g (max (u f + 1 / 4) (v f)) f
  higher : ∀ f, (1 / 4 < p f ∨ 1 / 4 < g f) → Shows d Φ p g (min (u f + 1 / 2) (v f + 1 / 4)) f

theorem InvTwo.start (h0 : ∀ j, p j ≤ 0) : InvTwo d u v Φ p p where
  step j := by linarith
  top j := ⟨by linarith [h0 j], by linarith [h0 j]⟩
  pend j h := absurd h (lt_irrefl _)
  pair j _ _ h := absurd h (lt_irrefl _)
  high f h := absurd (h.elim id id) (not_lt.2 (h0 f))
  higher f h := absurd (h.elim id id) (not_lt.2 ((h0 f).trans (by norm_num)))

theorem Reads.moves {j : ι} (h : Reads d Φ p g j) (M : Moves p g p') (hj : p j ≤ p' j) : Reads d Φ p' g j :=
  ⟨h.1, fun i hi => ((h.2 i hi).moves M).mono (by linarith)⟩

theorem InvTwo.moves (I : InvTwo d u v Φ p g) (M : Moves p g p') : InvTwo d u v Φ p' g where
  step j := by
    rcases M j with h | h
    · linarith [I.step j, h.1]
    · linarith [h.1]
  top j := ⟨M.le (I.top j).1 (I.top j).2, (I.top j).2⟩
  pend j h := by
    obtain ⟨h1, h2⟩ := M.pend h
    rcases I.pend j h1 with h | h | h
    · exact .inl (h.moves M h2)
    · exact .inr (.inl fun i hi => ((h i hi).moves M).mono (by linarith))
    · exact .inr (.inr h)
  pair j l hjl h1 h2 h3 h4 := by
    obtain ⟨a1, a2⟩ := M.pend h1
    obtain ⟨b1, b2⟩ := M.pend h2
    rcases I.pair j l hjl a1 b1 (fun h => h3 (h.moves M a2)) (fun h => h4 (h.moves M b2)) with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  high f h := (I.high f (M.high h)).map fun h => h.moves M
  higher f h := (I.higher f (M.high h)).map fun h => h.moves M

theorem InvTwo.lower (I : InvTwo d u v Φ p g) {w : ι} (h : ∀ j, j ≠ w → g' j = g j) (hw : g' w ≤ p w) :
    InvTwo d u v Φ p g' := by
  have hh : ∀ {j : ι} {K : ℝ}, (K < p j ∨ K < g' j) → K < p j ∨ K < g j := fun {j K} hj => by
    by_cases e : j = w
    · subst e; exact .inl (hj.elim id fun h => h.trans_le hw)
    · rwa [h j e] at hj
  have pe : ∀ {j : ι}, p j < g' j → j ≠ w ∧ p j < g j := fun {j} hj => by
    by_cases e : j = w
    · subst e; exact absurd hj (not_lt.2 hw)
    · exact ⟨e, by rwa [h j e] at hj⟩
  have H : ∀ {j : ι} {Y : ℝ}, Cap d p g Y j → Cap d p g' Y j := fun {j Y} hc => by
    refine ⟨hc.1, ?_⟩
    by_cases e : j = w
    · subst e; linarith [hc.1]
    · rw [h j e]; exact hc.2
  have HR : ∀ {j : ι}, Reads d Φ p g j → Reads d Φ p g' j := fun hr => ⟨hr.1, fun i hi => H (hr.2 i hi)⟩
  refine ⟨fun j => ?_, fun j => ⟨(I.top j).1, ?_⟩, fun j hj => ?_, fun j l hjl h1 h2 h3 h4 => ?_,
    fun f hf => (I.high f (hh hf)).map H, fun f hf => (I.higher f (hh hf)).map H⟩
  · by_cases e : j = w
    · subst e; linarith
    · rw [h j e]; exact I.step j
  · by_cases e : j = w
    · subst e; linarith [(I.top j).1]
    · rw [h j e]; exact (I.top j).2
  · obtain ⟨e, hj'⟩ := pe hj
    rw [h j e]
    rcases I.pend j hj' with h | h | h
    · exact .inl (HR h)
    · exact .inr (.inl fun i hi => H (h i hi))
    · exact .inr (.inr h)
  · obtain ⟨e1, h1'⟩ := pe h1
    obtain ⟨e2, h2'⟩ := pe h2
    rw [h j e1, h l e2]
    exact I.pair j l hjl h1' h2' (fun h => h3 (HR h)) fun h => h4 (HR h)

/-- The three kinds of a rise: the robot reads its own colour, a lower rank, or a higher rank. -/
theorem rise_kinds (gu : ∀ j w, d j = u w ∨ u w + 1 ≤ d j ∨ d j ≤ u w - 1)
    (gv : ∀ j w, d j = v w ∨ v w + 1 ≤ d j ∨ d j ≤ v w - 1) {w : ι} {τ Ξ : ℝ} (hτ : p w < τ)
    (hR : (Ξ - u w - 1 / 4 ≤ p w ∧ τ ≤ Ξ - u w ∧ (d w = u w → Φ w)) ∨
      (Ξ - v w ≤ p w ∧ p w ≤ Ξ - v w + 1 / 4 ∧ τ ≤ Ξ - v w + 1 / 4 ∧ (d w = v w → Φ w))) :
    τ ≤ p w + 1 / 4 ∧ ((Φ w ∧ Ξ - 1 / 4 ≤ p w + d w ∧ p w + d w ≤ Ξ + 1 / 4 ∧ τ + d w ≤ Ξ + 1 / 4) ∨
      Ξ + 3 / 4 ≤ p w + d w ∨ τ + d w ≤ Ξ - 3 / 4) := by
  rcases hR with ⟨a, b, e⟩ | ⟨a, b, b', e⟩
  · refine ⟨by linarith, ?_⟩
    rcases gu w w with t | t | t
    · refine .inl ⟨e t, ?_, ?_, ?_⟩ <;> linarith
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (by linarith))
  · refine ⟨by linarith, ?_⟩
    rcases gv w w with t | t | t
    · refine .inl ⟨e t, ?_, ?_, ?_⟩ <;> linarith
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (by linarith))

theorem InvTwo.rise (gu : ∀ j w, d j = u w ∨ u w + 1 ≤ d j ∨ d j ≤ u w - 1)
    (gv : ∀ j w, d j = v w ∨ v w + 1 ≤ d j ∨ d j ≤ v w - 1) (uv : ∀ w, u w + 1 ≤ v w ∨ v w + 1 ≤ u w)
    (three : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Φ i → Φ j → Φ k → False)
    (four : ∀ f : ι, ∃ i j k, i ≠ f ∧ j ≠ f ∧ k ≠ f ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (I : InvTwo d u v Φ p g) {w : ι} (h : ∀ j, j ≠ w → g' j = g j) (hw : p w < g' w)
    (hR : RiseTwo d u v Φ p w (g' w)) : InvTwo d u v Φ p g' := by
  obtain ⟨Ξ, ex, hR⟩ := hR
  obtain ⟨st, K⟩ := rise_kinds gu gv hw hR
  -- two others than two given robots
  have more : ∀ a : ι, a ≠ w → ∃ l, l ≠ w ∧ l ≠ a := fun a _ => by
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := four w
    by_cases e : i = a
    · exact ⟨j, hj, fun e' => hij (e.trans e'.symm)⟩
    · exact ⟨i, hi, e⟩
  have more2 : ∀ a : ι, a ≠ w → ∃ l l', l ≠ w ∧ l ≠ a ∧ l' ≠ w ∧ l' ≠ a ∧ l ≠ l' := fun a _ => by
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := four w
    by_cases e : i = a
    · exact ⟨j, k, hj, fun e' => hij (e.trans e'.symm), hk, fun e' => hik (e.trans e'.symm), hjk⟩
    · by_cases e2 : j = a
      · exact ⟨i, k, hi, e, hk, fun e' => hjk (e2.trans e'.symm), hik⟩
      · exact ⟨i, j, hi, e, hj, e2, hij⟩
  -- a pending robot is no misreader of a lower rank
  have nt : ∀ {j : ι}, j ≠ w → ¬ ∀ i, i ≠ j → Cap d p g (p j + d j - 1 / 2) i := fun {j} hj hc => by
    obtain ⟨l, h1, h2⟩ := more j hj
    linarith [(hc l h2).1, ex j hj, ex l h1]
  have gx : ∀ {j : ι}, j ≠ w → g j + d j ≤ Ξ + 1 / 4 := fun {j} hj => by linarith [ex j hj, I.step j]
  have H : ∀ {j : ι} {Y : ℝ}, j ≠ w → Cap d p g Y j → Cap d p g' Y j := fun {j Y} hj hc => by
    refine ⟨hc.1, ?_⟩; rw [h j hj]; exact hc.2
  have HR : ∀ {j : ι}, j ≠ w → Reads d Φ p g j → Reads d Φ p g' j := fun {j} hj hr => by
    refine ⟨hr.1, fun i hi => ?_⟩
    by_cases e : i = w
    · subst e
      have old := (hr.2 i hi).1
      refine ⟨old, ?_⟩
      have := ex j hj
      rcases K with ⟨-, -, -, k⟩ | k | k <;> linarith
    · exact H e (hr.2 i hi)
  -- what the others show after a rise of a high robot
  have est : 0 < g' w → Shows d Φ p g Ξ w := fun hpos => by
    by_cases all : ∀ j, j ≠ w → p j < g j → Reads d Φ p g j
    · refine .inl fun j hj => ⟨fun hn => ⟨(ex j hj).le, ?_⟩, ⟨by linarith [ex j hj], gx hj⟩⟩
      have : g j ≤ p j := by
        by_contra hc; exact hn (all j hj (not_le.1 hc)).1
      linarith [ex j hj]
    · simp only [not_forall] at all
      obtain ⟨j, hj, hpj, hnr⟩ := all
      have t2 := (((I.pend j hpj).resolve_left hnr).resolve_left (nt hj)) w hj.symm
      obtain ⟨l, h1, h2⟩ := more j hj
      refine .inr (.inr ⟨j, l, hj, h1, h2, ⟨by linarith, t2⟩, (ex l h1).le, ?_⟩)
      have : g l ≤ p l := by
        by_contra hc
        rw [not_le] at hc
        by_cases hl : Reads d Φ p g l
        · have a := (hl.2 w h1.symm).1
          have := ex l h1
          have := ex j hj
          rcases K with ⟨-, -, -, k⟩ | k | k <;> linarith
        · rcases I.pair j l h2.symm hpj hc hnr hl with a | a <;> linarith [ex l h1, ex j hj]
      linarith [ex l h1]
  -- what they show after a rise of another robot
  have keep : ∀ {f : ι} {X : ℝ}, f ≠ w → (0 < p f ∨ 0 < g f) → Shows d Φ p g X f → Shows d Φ p g' X f := by
    intro f X hf hh hS
    have ef := ex f hf
    have pf : -(1 / 4) < p f := hh.elim (fun h => by linarith) fun h => by linarith [I.step f]
    have np : ∀ {i : ι}, i ≠ w → i ≠ f → ¬ Φ i → g i + d i ≤ Ξ := fun {i} hi hi' hn => by
      have : g i ≤ p i := by
        by_contra hc
        rw [not_le] at hc
        have := (((I.pend i hc).resolve_left fun h => hn h.1).resolve_left (nt hi)) f hi'.symm
        linarith [ex i hi]
      linarith [ex i hi]
    have others : Ξ ≤ X → p w + d w ≤ X + 1 / 4 → (¬ Φ w → p w + d w ≤ X ∧ g' w + d w ≤ X) → g' w + d w ≤ X + 1 / 4 →
        Shows d Φ p g' X f := fun h1 h2 h3 h4 => by
      refine .inl fun i hi => ?_
      by_cases e : i = w
      · subst e; exact ⟨h3, h2, h4⟩
      · have a := ex i e
        refine ⟨fun hn => H e ⟨by linarith, by linarith [np e hi hn]⟩, H e ⟨by linarith, by linarith [gx e]⟩⟩
    obtain ⟨l, l', b1, b2, b3, b4, b5⟩ := more2 f hf
    rcases hS with hS | ⟨j, hj, hS⟩ | ⟨j, i, h1, h2, h3, h4, h5⟩
    · have hwX := (hS w hf.symm).2.1
      rcases K with ⟨k0, k1, k2, k3⟩ | k | k
      · have : Ξ ≤ X := by
          by_cases q : Φ l
          · by_cases q' : Φ l'
            · exact (three w l l' b1.symm b3.symm b5 k0 q q').elim
            · linarith [((hS l' b4).1 q').1, ex l' b3]
          · linarith [((hS l b2).1 q).1, ex l b1]
        exact others this hwX (fun hn => absurd k0 hn) (by linarith)
      · refine .inr (.inl ⟨w, hf.symm, fun i hi hi' => H hi' ⟨?_, ?_⟩⟩)
        · linarith [ex i hi']
        · linarith [gx hi']
      · have a := (hS l b2).2.1
        have := ex l b1
        refine .inl fun i hi => ?_
        by_cases e : i = w
        · subst e
          exact ⟨fun hn => ⟨((hS i hi).1 hn).1, by linarith⟩, hwX, by linarith⟩
        · exact ⟨fun hn => H e ((hS i hi).1 hn), H e (hS i hi).2⟩
    · by_cases e : w = j
      · subst e
        exact .inr (.inl ⟨w, hj, fun i h1 h2 => H h2 (hS i h1 h2)⟩)
      · have hwX := (hS w hf.symm e).1
        have : Ξ ≤ X := by
          by_cases q : l = j
          · linarith [(hS l' b4 fun e' => b5 (q.trans e'.symm)).1, ex l' b3]
          · linarith [(hS l b2 q).1, ex l b1]
        rcases K with ⟨k0, k1, k2, k3⟩ | k | k
        · exact others this (by linarith) (fun hn => absurd k0 hn) (by linarith)
        · refine .inr (.inl ⟨w, hf.symm, fun i hi hi' => H hi' ⟨?_, ?_⟩⟩)
          · linarith [ex i hi']
          · linarith [gx hi']
        · refine .inr (.inl ⟨j, hj, fun i h1 h2 => ?_⟩)
          by_cases e' : i = w
          · subst e'; exact ⟨hwX, by linarith⟩
          · exact H e' (hS i h1 h2)
    · by_cases e : w = j
      · subst e
        have a := h4.1
        have : Ξ ≤ X := by linarith [h5.1, ex i h3]
        rcases K with ⟨k0, k1, k2, k3⟩ | k | k
        · exact others this (by linarith) (fun hn => absurd k0 hn) (by linarith)
        · linarith
        · exact others this (by linarith) (fun _ => ⟨by linarith, by linarith⟩) (by linarith)
      · linarith [h4.1, ex j (Ne.symm e)]
  have toG : ∀ {X : ℝ}, Shows d Φ p g X w → Shows d Φ p g' X w := fun {X} hS => by
    rcases hS with hS | ⟨j, hj, hS⟩ | ⟨j, i, h1, h2, h3, h4, h5⟩
    · exact .inl fun j hj => ⟨fun hn => H hj ((hS j hj).1 hn), H hj (hS j hj).2⟩
    · exact .inr (.inl ⟨j, hj, fun l h1 h2 => H h1 (hS l h1 h2)⟩)
    · exact .inr (.inr ⟨j, i, h1, h2, h3, H h1 h4, H h2 h5⟩)
  have bound : ∀ {X : ℝ}, Shows d Φ p g X w → Ξ ≤ X := fun hS => by
    obtain ⟨l, h1, h2⟩ := hS.one three four
    linarith [h2.1, ex l h1]
  have second : 1 / 4 < g' w → Shows d Φ p g (min (u w + 1 / 2) (v w + 1 / 4)) w := fun hq => by
    by_cases ho : 1 / 4 < p w
    · exact I.higher w (.inl ho)
    rw [not_lt] at ho
    have old := bound (I.high w (.inl (by linarith)))
    refine (est (by linarith)).mono (le_min ?_ ?_)
    · rcases hR with ⟨a, b, -⟩ | ⟨a, b, b', -⟩
      · linarith
      · rcases uv w with t | t
        · rw [max_eq_right (by linarith)] at old; linarith
        · linarith
    · rcases hR with ⟨a, b, -⟩ | ⟨a, b, b', -⟩
      · rcases uv w with t | t
        · linarith
        · rw [max_eq_left (by linarith)] at old; linarith
      · linarith
  refine ⟨fun j => ?_, fun j => ⟨(I.top j).1, ?_⟩, fun j hj => ?_, fun j l hjl h1 h2 h3 h4 => ?_, fun f hf => ?_,
    fun f hf => ?_⟩
  · by_cases e : j = w
    · subst e; exact st
    · rw [h j e]; exact I.step j
  · by_cases e : j = w
    · subst e
      by_contra hn
      rw [not_le] at hn
      have b := bound (I.higher j (.inl (by linarith)))
      have b1 := b.trans (min_le_left _ _)
      have b2 := b.trans (min_le_right _ _)
      rcases hR with ⟨-, a, -⟩ | ⟨-, -, a, -⟩ <;> linarith
    · rw [h j e]; exact (I.top j).2
  · by_cases e : j = w
    · subst e
      rcases K with ⟨k0, k1, k2, k3⟩ | k | k
      · exact .inl ⟨k0, fun i hi => H hi ⟨by linarith [ex i hi], by linarith [gx hi]⟩⟩
      · exact .inr (.inl fun i hi => H hi ⟨by linarith [ex i hi], by linarith [gx hi]⟩)
      · exact .inr (.inr fun i hi => by linarith [ex i hi, (I.top i).1])
    · rw [h j e] at hj ⊢
      rcases I.pend j hj with q | q | q
      · exact .inl (HR e q)
      · exact absurd q (nt e)
      · exact .inr (.inr q)
  · have side : ∀ {a : ι}, a ≠ w → p a < g a → ¬ Reads d Φ p g' w →
        g a + d a + 1 / 2 ≤ p w + d w ∨ g' w + d w + 1 / 2 ≤ p a + d a := fun {a} ha _ hn => by
      rcases K with ⟨k0, k1, k2, k3⟩ | k | k
      · exact absurd ⟨k0, fun i hi => H hi ⟨by linarith [ex i hi], by linarith [gx hi]⟩⟩ hn
      · exact .inl (by linarith [gx ha])
      · exact .inr (by linarith [ex a ha])
    by_cases e : j = w
    · subst e
      rw [h l hjl.symm] at h2 ⊢
      exact (side hjl.symm h2 h3).symm
    · rw [h j e] at h1 ⊢
      by_cases e' : l = w
      · subst e'; exact side e h1 h4
      · rw [h l e'] at h2 ⊢
        exact I.pair j l hjl h1 h2 (fun q => h3 (HR e q)) fun q => h4 (HR e' q)
  · by_cases e : f = w
    · subst e
      refine toG ?_
      by_cases ho : 0 < p f
      · exact I.high f (.inl ho)
      · rw [not_lt] at ho
        refine (est (hf.resolve_left (not_lt.2 ho))).mono ?_
        rcases hR with ⟨a, -, -⟩ | ⟨a, -, -, -⟩
        · exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right (by linarith)
    · rw [h f e] at hf
      exact keep e hf (I.high f hf)
  · by_cases e : f = w
    · subst e
      refine toG ?_
      by_cases ho : 1 / 4 < p f
      · exact I.higher f (.inl ho)
      · exact second (hf.resolve_left ho)
    · rw [h f e] at hf
      exact keep e (hf.imp (fun q => by linarith) fun q => by linarith) (I.higher f hf)

/-! ### One leader in the middle (odd `n`) -/

/-- A rise by a last signal with one leader in the middle, `D` the ranks: the robot reads the rank `k` for itself and goes up
at most to its row; the others show `Ξ`, except at most one of rank `k`, which is at most `1/4` below its row. -/
def RiseMid (D : ι → ℕ) (p : ι → ℝ) (w : ι) (τ : ℝ) : Prop :=
  ∃ (Ξ : ℝ) (k : ℕ), 1 ≤ k ∧ Ξ - k - 1 / 4 ≤ p w ∧ τ ≤ Ξ - k ∧
    (∀ j, j ≠ w → p j + D j = Ξ ∨ (D j = k ∧ Ξ - 1 / 4 ≤ p j + D j ∧ p j + D j ≤ Ξ)) ∧
    ∀ i j, i ≠ w → j ≠ w → i ≠ j → p i + D i = Ξ ∨ p j + D j = Ξ

/-- Of two other followers one shows at most `X`. -/
def AllButOne (D : ι → ℕ) (p g : ι → ℝ) (X : ℝ) (f : ι) : Prop :=
  ∀ i j, i ≠ f → j ≠ f → i ≠ j → Cap (fun j => (D j : ℝ)) p g X i ∨ Cap (fun j => (D j : ℝ)) p g X j

/-- The invariant for odd `n`. -/
structure InvMid (D : ι → ℕ) (p g : ι → ℝ) : Prop where
  step : ∀ j, g j ≤ p j + 1 / 4
  top : ∀ j, p j ≤ 1 / 2 ∧ g j ≤ 1 / 2
  pair : ∀ i j, i ≠ j → p i < g i → p j < g j → 3 / 2 < g i + D i → 3 / 2 < g j + D j →
    g i + D i + 1 / 2 ≤ p j + D j ∨ g j + D j + 1 / 2 ≤ p i + D i
  high : ∀ f, (0 < p f ∨ 0 < g f) → AllButOne D p g (9 / 4) f
  higher : ∀ f, (1 / 4 < p f ∨ 1 / 4 < g f) → AllButOne D p g (3 / 2) f

theorem AllButOne.map {D : ι → ℕ} {f : ι} (h : AllButOne D p g X f)
    (H : ∀ {j Y}, Cap (fun j => (D j : ℝ)) p g Y j → Cap (fun j => (D j : ℝ)) p' g' Y j) : AllButOne D p' g' X f :=
  fun i j hi hj hij => (h i j hi hj hij).imp H H

theorem InvMid.start {D : ι → ℕ} (h0 : ∀ j, p j ≤ 0) : InvMid D p p where
  step j := by linarith
  top j := ⟨by linarith [h0 j], by linarith [h0 j]⟩
  pair i _ _ h := absurd h (lt_irrefl _)
  high f h := absurd (h.elim id id) (not_lt.2 (h0 f))
  higher f h := absurd (h.elim id id) (not_lt.2 ((h0 f).trans (by norm_num)))

theorem InvMid.moves {D : ι → ℕ} (I : InvMid D p g) (M : Moves p g p') : InvMid D p' g where
  step j := by
    rcases M j with h | h
    · linarith [I.step j, h.1]
    · linarith [h.1]
  top j := ⟨M.le (I.top j).1 (I.top j).2, (I.top j).2⟩
  pair i j hij h1 h2 h3 h4 := by
    obtain ⟨a1, a2⟩ := M.pend h1
    obtain ⟨b1, b2⟩ := M.pend h2
    exact (I.pair i j hij a1 b1 h3 h4).imp (fun h => by linarith) fun h => by linarith
  high f h := (I.high f (M.high h)).map fun h => h.moves M
  higher f h := (I.higher f (M.high h)).map fun h => h.moves M

theorem InvMid.lower {D : ι → ℕ} (I : InvMid D p g) {w : ι} (h : ∀ j, j ≠ w → g' j = g j) (hw : g' w ≤ p w) :
    InvMid D p g' := by
  have hh : ∀ {j : ι} {K : ℝ}, (K < p j ∨ K < g' j) → K < p j ∨ K < g j := fun {j K} hj => by
    by_cases e : j = w
    · subst e; exact .inl (hj.elim id fun h => h.trans_le hw)
    · rwa [h j e] at hj
  have H : ∀ {j : ι} {Y : ℝ}, Cap (fun j => (D j : ℝ)) p g Y j → Cap (fun j => (D j : ℝ)) p g' Y j := fun {j Y} hc => by
    refine ⟨hc.1, ?_⟩
    have := hc.1
    by_cases e : j = w
    · subst e; simp only at this ⊢; linarith
    · rw [h j e]; exact hc.2
  refine ⟨fun j => ?_, fun j => ⟨(I.top j).1, ?_⟩, fun i j hij h1 h2 h3 h4 => ?_,
    fun f hf => (I.high f (hh hf)).map H, fun f hf => (I.higher f (hh hf)).map H⟩
  · by_cases e : j = w
    · subst e; linarith
    · rw [h j e]; exact I.step j
  · by_cases e : j = w
    · subst e; linarith [(I.top j).1]
    · rw [h j e]; exact (I.top j).2
  · by_cases e : i = w
    · subst e; exact absurd h1 (not_lt.2 hw)
    · by_cases e' : j = w
      · subst e'; exact absurd h2 (not_lt.2 hw)
      · rw [h i e] at h1 h3 ⊢
        rw [h j e'] at h2 h4 ⊢
        exact I.pair i j hij h1 h2 h3 h4

/-- **A rise for odd `n`.**  `one`: some follower has the first colour.  `low`: beside every follower there is one of the
first two colours.  Both hold because a colour has two robots and only one robot leads. -/
theorem InvMid.rise {D : ι → ℕ} (one : ∃ q, D q = 1) (low : ∀ f, ∃ j, j ≠ f ∧ D j ≤ 2)
    (four : ∀ f : ι, ∃ i j k, i ≠ f ∧ j ≠ f ∧ k ≠ f ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (I : InvMid D p g) {w : ι} (h : ∀ j, j ≠ w → g' j = g j) (hw : p w < g' w) (hR : RiseMid D p w (g' w)) :
    InvMid D p g' := by
  obtain ⟨Ξ, k, hk, a1, a2, a3, a4⟩ := hR
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have le : ∀ {j : ι}, j ≠ w → p j + D j ≤ Ξ := fun {j} hj => (a3 j hj).elim (fun h => h.le) fun h => h.2.2
  have ge : ∀ {j : ι}, j ≠ w → Ξ - 1 / 4 ≤ p j + D j := fun {j} hj => (a3 j hj).elim (fun h => by linarith) fun h => h.2.1
  have gl : ∀ {j : ι}, j ≠ w → g j + D j ≤ Ξ + 1 / 4 := fun {j} hj => by linarith [le hj, I.step j]
  have H : ∀ {j : ι} {Y : ℝ}, j ≠ w → Cap (fun j => (D j : ℝ)) p g Y j → Cap (fun j => (D j : ℝ)) p g' Y j :=
    fun {j Y} hj hc => by refine ⟨hc.1, ?_⟩; rw [h j hj]; exact hc.2
  -- the reading of a robot that all but one bound
  have bound : ∀ {X : ℝ}, AllButOne D p g X w → Ξ ≤ X := fun {X} hS => by
    obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := four w
    have key : ∀ {i j : ι}, i ≠ w → j ≠ w → i ≠ j → Cap (fun j => (D j : ℝ)) p g X i → Cap (fun j => (D j : ℝ)) p g X j →
        Ξ ≤ X := fun {i j} h1 h2 h3 c1 c2 => by
      rcases a4 i j h1 h2 h3 with q | q
      · rw [← q]; exact c1.1
      · rw [← q]; exact c2.1
    rcases hS i j hi hj hij with c1 | c1
    · rcases hS j l hj hl hjl with c2 | c2
      · exact key hi hj hij c1 c2
      · exact key hi hl hil c1 c2
    · rcases hS i l hi hl hil with c2 | c2
      · exact key hi hj hij c2 c1
      · exact key hj hl hjl c1 c2
  -- a robot that rises above the start reads one of the first two ranks
  have rank : 0 < g' w → k ≤ 2 := fun hp => by
    obtain ⟨j, hj, hj2⟩ := low w
    rcases a3 j hj with q | ⟨q, -⟩
    · by_contra hn
      have h3 : (3 : ℝ) ≤ k := by exact_mod_cast (not_le.1 hn)
      have h2 : (D j : ℝ) ≤ 2 := by exact_mod_cast hj2
      linarith [(I.top j).1]
    · omega
  have k2 : k = 1 ∨ (2 : ℝ) ≤ k := by
    rcases Nat.lt_or_ge k 2 with q | q
    · left; omega
    · right; exact_mod_cast q
  have fine : g' w ≤ 1 / 2 := by
    by_contra hn
    rw [not_le] at hn
    have b := bound (I.higher w (.inl (by linarith)))
    linarith
  -- a robot above `3/2` has read a rank below its own
  have kinds : 3 / 2 < g' w + D w → Ξ + 3 / 4 ≤ p w + D w := fun hq => by
    have hD : 2 ≤ D w := by
      by_contra hn
      have : (D w : ℝ) ≤ 1 := by exact_mod_cast (show D w ≤ 1 by omega)
      linarith
    have hkD : k < D w := by
      rcases k2 with q | q
      · omega
      · by_contra hn
        have hD' : (D w : ℝ) ≤ k := by exact_mod_cast (not_lt.1 hn)
        obtain ⟨q1, hq1⟩ := one
        have hne : q1 ≠ w := fun h => by rw [h] at hq1; omega
        have e : p q1 + D q1 = Ξ := (a3 q1 hne).resolve_right fun h' => by
          have : k = 1 := h'.1.symm.trans hq1
          rw [this] at q; norm_num at q
        have h1 : (D q1 : ℝ) = 1 := by exact_mod_cast hq1
        linarith [(I.top q1).1]
    have : (k : ℝ) + 1 ≤ D w := by exact_mod_cast hkD
    linarith
  have keep : ∀ {f : ι} {X : ℝ}, 3 / 2 ≤ X → f ≠ w → AllButOne D p g X f → AllButOne D p g' X f := by
    intro f X hX hf hS
    by_cases hc : g' w + D w ≤ X
    · intro i j hi hj hij
      have cw : Cap (fun j => (D j : ℝ)) p g' X w := ⟨by simp only; linarith, hc⟩
      by_cases e : i = w
      · subst e; exact .inl cw
      · by_cases e' : j = w
        · subst e'; exact .inr cw
        · exact (hS i j hi hj hij).imp (H e) (H e')
    · rw [not_le] at hc
      have q := kinds (by linarith)
      have big : ∀ {i : ι}, i ≠ w → Cap (fun j => (D j : ℝ)) p g X w → Cap (fun j => (D j : ℝ)) p g' X i := fun {i} hi hcw => by
        have := hcw.1
        simp only at this
        exact H hi ⟨by simp only; linarith [le hi], by simp only; linarith [gl hi]⟩
      intro i j hi hj hij
      by_cases e : i = w
      · subst e
        exact .inr ((hS i j hi hj hij).elim (big hij.symm) (H hij.symm))
      · by_cases e' : j = w
        · subst e'
          exact .inl ((hS i j hi hj hij).elim (H hij) (big hij))
        · exact (hS i j hi hj hij).imp (H e) (H e')
  have est : ∀ {X : ℝ}, 3 / 2 ≤ X → Ξ ≤ X → AllButOne D p g' X w := by
    intro X hX hΞ i j hi hj hij
    have c1 : ∀ {i : ι}, i ≠ w → g i + D i ≤ X → Cap (fun j => (D j : ℝ)) p g' X i := fun {i} hi hg =>
      H hi ⟨by simp only; linarith [le hi], hg⟩
    by_cases q1 : g i + D i ≤ X
    · exact .inl (c1 hi q1)
    by_cases q2 : g j + D j ≤ X
    · exact .inr (c1 hj q2)
    exfalso
    rw [not_le] at q1 q2
    rcases I.pair i j hij (by linarith [le hi]) (by linarith [le hj]) (by linarith) (by linarith) with q | q <;>
      linarith [le hi, le hj]
  have toG : ∀ {X : ℝ}, AllButOne D p g X w → AllButOne D p g' X w := fun hS i j hi hj hij =>
    (hS i j hi hj hij).imp (H hi) (H hj)
  refine ⟨fun j => ?_, fun j => ⟨(I.top j).1, ?_⟩, fun i j hij h1 h2 h3 h4 => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · by_cases e : j = w
    · subst e; linarith
    · rw [h j e]; exact I.step j
  · by_cases e : j = w
    · subst e; exact fine
    · rw [h j e]; exact (I.top j).2
  · by_cases e : i = w
    · subst e
      rw [h j hij.symm] at *
      exact .inr (by linarith [kinds h3, gl hij.symm])
    · by_cases e' : j = w
      · subst e'
        rw [h i hij] at *
        exact .inl (by linarith [kinds h4, gl hij])
      · rw [h i e] at *
        rw [h j e'] at *
        exact I.pair i j hij h1 h2 h3 h4
  · by_cases e : f = w
    · subst e
      by_cases ho : 0 < p f
      · exact toG (I.high f (.inl ho))
      · have hp := hf.resolve_left ho
        have : (k : ℝ) ≤ 2 := by exact_mod_cast rank hp
        exact est (by norm_num) (by linarith)
    · rw [h f e] at hf
      exact keep (by norm_num) e (I.high f hf)
  · by_cases e : f = w
    · subst e
      by_cases ho : 1 / 4 < p f
      · exact toG (I.higher f (.inl ho))
      · have hp := hf.resolve_left ho
        have b := bound (I.high f (.inl (by linarith)))
        refine est le_rfl ?_
        rcases k2 with q | q
        · rw [q] at a1; norm_num at a1; linarith
        · linarith
    · rw [h f e] at hf
      exact keep le_rfl e (I.higher f hf)

end abstractCore
/-! ## One rising *Look* of a follower, even `n` -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {z : ℝ × ℝ}

/-- Every base has a leader. -/
theorem leader_at (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) {b : ℝ} (hb : Base n b) : ∃ l, Leads x b l := by
  obtain ⟨j, hj, rfl⟩ := base_index (by omega) hb
  have h := hc (e.symm ⟨j, hj⟩)
  rw [Equiv.apply_symm_apply] at h
  exact ⟨_, hb, (h.resolve_right fun h' => h'.1 hb).2⟩

/-- **A rising *Look* of a follower is a last signal**, while the break is not complete: it reads the pattern of the final
phase with a colour `k` for the robot itself. -/
theorem rise_last (hi : Inner n (x i).1) (hL : Look col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hz : (x i).2 < z.2) :
    ∃ (Q : GridView m) (t : ℝ × ℝ) (k : Fin m) (Ξ : ℝ), Sight (lower (x i).2 x) col i Q ∧ z.2 ≤ (x i).2 + t.2 ∧ 0 < t.2 ∧
      (∀ b l, Leads x b l → Near (x l).1 b) ∧ k ∈ palette col ∧
      OnePattern n (palette col) (insert (((x i).1, 0), k) Q) Ξ ∧
      Reply n (palette col) (insert (((x i).1, 0), k) Q) (x i).1 k Ξ t := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  rw [ez] at hz
  have ht0 : 0 < t.2 := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos b0 (not_lt.1 h)
    linarith
  have hβ : β * t.2 ≤ t.2 := by nlinarith
  have stay : t = ((x i).1, 0) → False := fun h => by rw [h] at ht0; exact lt_irrefl _ ht0
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact (stay ht).elim
  · exact absurd hi hu
  · exfalso
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff hA).1 hW'
    refine hW ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b j hl => ⟨(h1 b j hl).1, ?_⟩, fun j hj => ?_⟩⟩
    · linarith [(h1 b j hl).2]
    · linarith [h2 j hj]
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hi hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact (stay ht).elim
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  have hli : ∀ {b l}, Leads x b l → l ≠ i := fun hl h => hi _ hl.1 (h ▸ hl.2)
  have hnear : ∀ {b l}, Leads x b l → Near (x l).1 b := fun hl =>
    (hS.1 _ hl.1 _ (hin _ (hQ.mem (hli hl))) hl.2).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l, hl, -, Ξ, k, -, hr, -, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, k, hk, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · rw [ht] at ht0; exact absurd ht0 (not_lt.2 hr)
  · exact (stay ht).elim
  · exact (stay ht).elim
  swap
  · exact (stay ht).elim
  exact ⟨Q, t, k, Ξ, hQ, by rw [ez]; linarith, ht0, fun _ _ => hnear, hk, hR.1, hRep⟩

/-- **One rising *Look* of a follower, even `n`**, while the break is not complete.  It is a last signal, read with a colour
`k` for the robot itself and some `Ξ`.  A leader of colour `k` calls it, and no other follower of colour `k` is nearer to that
leader's base.  Every other follower is on its row under `Ξ`, or it has the colour `k`, is at most `1/4` off, and is itself
nearest to the base of a leader of colour `k`. -/
theorem rise_look (ho : ¬ Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hi : Inner n (x i).1) (hL : Look col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hz : (x i).2 < z.2) :
    ∃ k ∈ palette col, ∃ Ξ : ℝ,
      (row Ξ (rk (palette col) k) - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ row Ξ (rk (palette col) k) + 1 / 4) ∧
      (∃ b l, Leads x b l ∧ col l = k ∧ (∀ g, Inner n (x g).1 → col g = k → |(x i).1 - b| ≤ |(x g).1 - b|) ∧
        ((Own b (x i).1 ∧ z.2 ≤ row Ξ (rk (palette col) k)) ∨
          (¬ Own b (x i).1 ∧ z.2 ≤ row Ξ (rk (palette col) k) + 1 / 4 ∧
            ((x i).2 < row Ξ (rk (palette col) k) → ∃ b' l', Leads x b' l' ∧ col l' = k ∧ Own b' (x i).1)))) ∧
      ∀ g, g ≠ i → Inner n (x g).1 → (x g).2 = row Ξ (rk (palette col) (col g)) ∨
        (col g = k ∧ (row Ξ (rk (palette col) k) - 1 / 4 ≤ (x g).2 ∧ (x g).2 ≤ row Ξ (rk (palette col) k) + 1 / 4) ∧
          ∃ b l, Leads x b l ∧ col l = k ∧ |(x g).1 - b| ≤ |(x i).1 - b|) := by
  obtain ⟨Q, t, k, Ξ, hQ, hzt, ht0, hnear, hk, ⟨⟨-, pat, -⟩, lone⟩, hRep⟩ := rise_last hi hL hW hz
  have stay : t = ((x i).1, 0) → False := fun h => by rw [h] at ht0; exact lt_irrefl _ ht0
  have hli : ∀ {b l}, Leads x b l → l ≠ i := fun hl h => hi _ hl.1 (h ▸ hl.2)
  have legit : Legit n (palette col) (insert (((x i).1, (0 : ℝ)), k) Q) Ξ := by
    by_contra hnl
    rcases hRep with ⟨-, ht⟩ | ⟨h, -⟩
    · exact stay ht
    · exact h ⟨ho, hnl⟩
  have self : (((x i).1, (0 : ℝ)), k) ∈ insert (((x i).1, (0 : ℝ)), k) Q := Finset.mem_insert_self _ _
  have other : ∀ {g : Fin n}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ insert (((x i).1, (0 : ℝ)), k) Q :=
    fun hg => Finset.mem_insert_of_mem (hQ.mem hg)
  obtain ⟨hown, hcall⟩ := pat _ self hi.foll
  have p1 := abs_le.1 hown
  change -(1 / 4) ≤ (0 : ℝ) - row Ξ (rk (palette col) k) ∧ (0 : ℝ) - row Ξ (rk (palette col) k) ≤ 1 / 4 at p1
  -- the nearest robot of colour `k`
  have closest : ∀ {b : ℝ}, Closest n (insert (((x i).1, (0 : ℝ)), k) Q) (((x i).1, (0 : ℝ)), k) b →
      ∀ g, Inner n (x g).1 → col g = k → |(x i).1 - b| ≤ |(x g).1 - b| := fun {b} hb g hg hgk => by
    by_cases hgi : g = i
    · rw [hgi]
    · exact hb _ (other hgi) hg.foll hgk
  have caller : ∀ {b : ℝ} {q : (ℝ × ℝ) × Fin m}, q ∈ insert (((x i).1, (0 : ℝ)), k) Q → Foll n q.1.1 →
      Calls n (palette col) (insert (((x i).1, (0 : ℝ)), k) Q) Ξ q b → ∃ l, Leads x b l ∧ col l = q.2 := by
    intro b q hq hf hC
    obtain ⟨l, hl⟩ := leader_at hn hc hC.1
    exact ⟨l, hl, legit q hq hf b hC _ (other (hli hl)) (hnear _ _ hl)⟩
  have down : (0 : ℝ) < row Ξ (rk (palette col) k) → ∃ b l, Leads x b l ∧ col l = k ∧
      (∀ g, Inner n (x g).1 → col g = k → |(x i).1 - b| ≤ |(x g).1 - b|) ∧ Own b (x i).1 := fun hpos => by
    have hne : off (palette col) Ξ (((x i).1, (0 : ℝ)), k) < 0 := by
      show (0 : ℝ) - row Ξ (rk (palette col) k) < 0; linarith
    obtain ⟨b, hC⟩ := hcall hne.ne
    obtain ⟨l, hl, hlk⟩ := caller self hi.foll hC
    exact ⟨b, l, hl, hlk, closest hC.2.1, (hC.2.2.resolve_right fun h => absurd h.1 (not_lt.2 hne.le)).2⟩
  have rowS : ∀ r : ℕ, row (Ξ + (x i).2) r = row Ξ r + (x i).2 := fun r => by unfold row; ring
  -- the other followers, if those of other colours are on their rows
  have rest : (∀ g, g ≠ i → Inner n (x g).1 → col g ≠ k →
      off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = 0) →
      ∀ g, g ≠ i → Inner n (x g).1 → (x g).2 = row (Ξ + (x i).2) (rk (palette col) (col g)) ∨
        (col g = k ∧ (row (Ξ + (x i).2) (rk (palette col) k) - 1 / 4 ≤ (x g).2 ∧
          (x g).2 ≤ row (Ξ + (x i).2) (rk (palette col) k) + 1 / 4) ∧
          ∃ b l, Leads x b l ∧ col l = k ∧ |(x g).1 - b| ≤ |(x i).1 - b|) := by
    intro hcol g hg hgi
    by_cases h0 : off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = 0
    · left
      change (x g).2 - (x i).2 - row Ξ (rk (palette col) (col g)) = 0 at h0
      rw [rowS]; linarith
    · right
      have hgk : col g = k := by
        by_contra h; exact h0 (hcol g hg hgi h)
      obtain ⟨h1, h2⟩ := pat _ (other hg) hgi.foll
      have h1' := abs_le.1 h1
      change -(1 / 4) ≤ (x g).2 - (x i).2 - row Ξ (rk (palette col) (col g)) ∧
        (x g).2 - (x i).2 - row Ξ (rk (palette col) (col g)) ≤ 1 / 4 at h1'
      rw [hgk] at h1'
      obtain ⟨b, hC⟩ := h2 h0
      obtain ⟨l, hl, hlk⟩ := caller (other hg) hgi.foll hC
      refine ⟨hgk, ⟨by rw [rowS]; linarith [h1'.1], by rw [rowS]; linarith [h1'.2]⟩, b, l, hl, hlk.trans hgk, ?_⟩
      exact hC.2.1 _ self hi.foll hgk.symm
  rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨hN, ⟨hSt, ⟨-, ht⟩ | ⟨hno, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
  · exact (stay ht).elim
  · exfalso
    rw [ht] at ht0
    simp only at ht0
    linarith [p1.1]
  · obtain ⟨⟨b, hN⟩, -⟩ := hN
    have hb := hN
    obtain ⟨hb1, hb2, l, hl, hl1, hl2, -⟩ := hN
    have hown' : ¬ Own b (x i).1 := fun h => hno ⟨b, hb, h⟩
    have wb : Wide b b := wide_of_near (by unfold Near; norm_num)
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact absurd (hl1 ▸ wb) (hi b hb1)
    obtain ⟨j, hj, rfl⟩ := (hQ l).1 hl
    have hjl : Leads x b j := ⟨hb1, by change (x j).1 = b at hl1; rw [hl1]; exact wb⟩
    refine ⟨k, hk, Ξ + (x i).2, ⟨by rw [rowS]; linarith [p1.2], by rw [rowS]; linarith [p1.1]⟩,
      ⟨b, j, hjl, hl2, closest hb2, .inr ⟨hown', ?_, fun h => ?_⟩⟩, rest fun g hg hgi hgk => ?_⟩
    · rw [rowS]
      have : t.2 = row Ξ (rk (palette col) k) + 1 / 4 := by rw [ht]
      linarith
    · rw [rowS] at h
      obtain ⟨b', l', h1, h2, -, h4⟩ := down (by linarith)
      exact ⟨b', l', h1, h2, h4⟩
    · have := hSt.2 _ (other hg) hgi.foll hgk
      exact sub_eq_zero.2 this
  · exact (stay ht).elim
  · have hpos : (0 : ℝ) < row Ξ (rk (palette col) k) := by rw [ht] at ht0; exact ht0
    obtain ⟨b, l, hl, hlk, h1, h2⟩ := down hpos
    refine ⟨k, hk, Ξ + (x i).2, ⟨by rw [rowS]; linarith [p1.2], by rw [rowS]; linarith [p1.1]⟩,
      ⟨b, l, hl, hlk, h1, .inl ⟨h2, ?_⟩⟩, rest fun g hg hgi hgk => ?_⟩
    · rw [rowS]
      have : t.2 = row Ξ (rk (palette col) k) := by rw [ht]
      linarith
    · by_contra h0
      refine hgk (lone _ (other hg) _ self hgi.foll hi.foll h0 ?_)
      show (0 : ℝ) - row Ξ (rk (palette col) k) ≠ 0
      linarith

/-- **One rising *Look* of a follower, odd `n`**, while the break is not complete: the robot reads a colour `k` for itself and
goes up at most to its row under `Ξ`.  Every other follower is on its row, or it has the colour `k`, is at most `1/4` below its
row and as far from the middle as the robot. -/
theorem rise_look_odd (ho : Odd n) (hi : Inner n (x i).1) (hL : Look col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hz : (x i).2 < z.2) :
    ∃ k ∈ palette col, ∃ Ξ : ℝ, row Ξ (rk (palette col) k) - 1 / 4 ≤ (x i).2 ∧ z.2 ≤ row Ξ (rk (palette col) k) ∧
      ∀ g, g ≠ i → Inner n (x g).1 → (x g).2 = row Ξ (rk (palette col) (col g)) ∨
        (col g = k ∧ (row Ξ (rk (palette col) k) - 1 / 4 ≤ (x g).2 ∧ (x g).2 ≤ row Ξ (rk (palette col) k)) ∧
          |(x g).1| = |(x i).1|) := by
  obtain ⟨Q, t, k, Ξ, hQ, hzt, ht0, -, hk, ⟨⟨-, pat, -⟩, lone⟩, hRep⟩ := rise_last hi hL hW hz
  have stay : t = ((x i).1, 0) → False := fun h => by rw [h] at ht0; exact lt_irrefl _ ht0
  have own0 : ∀ {b u : ℝ}, Base n b → Own b u := fun hb => by unfold Own; rw [(base_odd ho).1 hb, mul_zero]
  have self : (((x i).1, (0 : ℝ)), k) ∈ insert (((x i).1, (0 : ℝ)), k) Q := Finset.mem_insert_self _ _
  have other : ∀ {g : Fin n}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ insert (((x i).1, (0 : ℝ)), k) Q :=
    fun hg => Finset.mem_insert_of_mem (hQ.mem hg)
  obtain ⟨hown, hcall⟩ := pat _ self hi.foll
  have p1 := abs_le.1 hown
  change -(1 / 4) ≤ (0 : ℝ) - row Ξ (rk (palette col) k) ∧ (0 : ℝ) - row Ξ (rk (palette col) k) ≤ 1 / 4 at p1
  have rowS : ∀ r : ℕ, row (Ξ + (x i).2) r = row Ξ r + (x i).2 := fun r => by unfold row; ring
  have ht : t = ((x i).1, row Ξ (rk (palette col) k)) := by
    rcases hRep with ⟨h, -⟩ | ⟨-, ⟨hN, ⟨-, ⟨-, ht⟩ | ⟨hno, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
    · exact absurd ho h.1
    · exfalso
      rw [ht] at ht0
      simp only at ht0
      linarith [p1.1]
    · obtain ⟨⟨b, hN⟩, -⟩ := hN
      exact (hno ⟨b, hN, own0 hN.1⟩).elim
    · exact (stay ht).elim
    · exact ht
  have hpos : (0 : ℝ) < row Ξ (rk (palette col) k) := by rw [ht] at ht0; exact ht0
  have hne : off (palette col) Ξ (((x i).1, (0 : ℝ)), k) ≠ 0 := by
    show (0 : ℝ) - row Ξ (rk (palette col) k) ≠ 0; linarith
  refine ⟨k, hk, Ξ + (x i).2, by rw [rowS]; linarith [p1.1], ?_, fun g hg hgi => ?_⟩
  · rw [rowS]
    have : t.2 = row Ξ (rk (palette col) k) := by rw [ht]
    linarith
  by_cases h0 : off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = 0
  · left
    change (x g).2 - (x i).2 - row Ξ (rk (palette col) (col g)) = 0 at h0
    rw [rowS]; linarith
  · right
    have hgk : col g = k := lone _ (other hg) _ self hgi.foll hi.foll h0 hne
    obtain ⟨h1, h2⟩ := pat _ (other hg) hgi.foll
    obtain ⟨b, hC⟩ := h2 h0
    obtain ⟨b', hC'⟩ := hcall hne
    obtain rfl := (base_odd ho).1 hC.1
    obtain rfl := (base_odd ho).1 hC'.1
    have hlt := (hC.2.2.resolve_right fun h => h.2 (own0 hC.1)).1
    have h1' := (abs_le.1 h1).1
    change -(1 / 4) ≤ (x g).2 - (x i).2 - row Ξ (rk (palette col) (col g)) at h1'
    change (x g).2 - (x i).2 - row Ξ (rk (palette col) (col g)) < 0 at hlt
    rw [hgk] at h1' hlt
    have d1 : |(x g).1 - 0| ≤ |(x i).1 - 0| := hC.2.1 _ self hi.foll hgk.symm
    have d2 : |(x i).1 - 0| ≤ |(x g).1 - 0| := hC'.2.1 _ (other hg) hgi.foll hgk
    rw [sub_zero, sub_zero] at d1 d2
    exact ⟨hgk, ⟨by rw [rowS]; linarith, by rw [rowS]; linarith⟩, le_antisymm d1 d2⟩

end look

/-! ## The followers of a team, by columns -/

section team

variable {n m : ℕ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m}

/-- The folded column of robot `j`. -/
def slot (e : Fin n ≃ Fin n) (j : Fin n) : ℝ := ((e j : ℕ) : ℝ) - half n

/-- The followers: the robots whose column is no base. -/
abbrev Fo (e : Fin n ≃ Fin n) := {j : Fin n // ¬ Base n (slot e j)}

/-- The rank of the colour of a follower. -/
def rankOf (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (j : Fo e) : ℝ := (rk (palette col) (col j.1) : ℕ)

/-- The follower `j` is nearest to the base `b` among those of its colour, and the leader of `b` has this colour. -/
def Callee (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (j : Fo e) : Prop :=
  ∃ l, Base n (slot e l) ∧ col l = col j.1 ∧
    ∀ g : Fo e, col g.1 = col j.1 → |slot e j.1 - slot e l| ≤ |slot e g.1 - slot e l|

theorem slot_inj {i j : Fin n} (h : slot e i = slot e j) : i = j := by
  unfold slot at h
  have : ((e i : ℕ) : ℝ) = (e j : ℕ) := by linarith
  exact e.injective (Fin.ext (by exact_mod_cast this))

/-- The columns of the followers are strictly between the two bases, and none is the middle. -/
theorem slot_mem (_hn : 5 ≤ n) (ho : ¬ Odd n) (j : Fo e) : -half n < slot e j.1 ∧ slot e j.1 < half n ∧ slot e j.1 ≠ 0 := by
  have hj := j.2
  rw [base_even ho, not_or] at hj
  have h1 : ((e j.1 : ℕ) : ℝ) ≤ n - 1 := by
    have : (e j.1 : ℕ) + 1 ≤ n := (e j.1).isLt
    have : ((e j.1 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have h0 : (0 : ℝ) ≤ ((e j.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hs : slot e j.1 = ((e j.1 : ℕ) : ℝ) - half n := rfl
  refine ⟨lt_of_le_of_ne (by linarith) (Ne.symm hj.2), lt_of_le_of_ne (by linarith) hj.1, fun h => ho ?_⟩
  have : (2 : ℝ) * ((e j.1 : ℕ) : ℝ) + 1 = n := by linarith
  have : 2 * (e j.1 : ℕ) + 1 = n := by exact_mod_cast this
  exact ⟨_, this.symm⟩

theorem slot_dist (hn : 5 ≤ n) (ho : ¬ Odd n) {b : ℝ} (hb : Base n b) {i j : Fo e}
    (h : |slot e i.1 - b| = |slot e j.1 - b|) : i = j := by
  obtain ⟨i1, i2, -⟩ := slot_mem hn ho i
  obtain ⟨j1, j2, -⟩ := slot_mem hn ho j
  refine Subtype.ext (slot_inj (e := e) ?_)
  rcases (base_even ho).1 hb with rfl | rfl
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h; linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h; linarith

/-- At most two followers can be called. -/
theorem callee_three (hn : 5 ≤ n) (ho : ¬ Odd n) (i j k : Fo e) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : Callee e col i) (hj : Callee e col j) (hk : Callee e col k) : False := by
  have same : ∀ {i j : Fo e} {l l' : Fin n}, slot e l = slot e l' → Base n (slot e l) → col l = col i.1 → col l' = col j.1 →
      (∀ g : Fo e, col g.1 = col i.1 → |slot e i.1 - slot e l| ≤ |slot e g.1 - slot e l|) →
      (∀ g : Fo e, col g.1 = col j.1 → |slot e j.1 - slot e l'| ≤ |slot e g.1 - slot e l'|) → i = j := by
    intro i j l l' hs hb h1 h2 h3 h4
    obtain rfl := slot_inj hs
    have hc : col i.1 = col j.1 := h1.symm.trans h2
    exact slot_dist hn ho hb (le_antisymm (h3 j hc.symm) (h4 i hc))
  obtain ⟨a, a1, a2, a3⟩ := hi
  obtain ⟨b, b1, b2, b3⟩ := hj
  obtain ⟨c, c1, c2, c3⟩ := hk
  rcases (base_even ho).1 a1 with ha | ha <;> rcases (base_even ho).1 b1 with hb | hb <;>
    rcases (base_even ho).1 c1 with hc | hc
  all_goals first
    | exact hij (same (ha.trans hb.symm) a1 a2 b2 a3 b3)
    | exact hik (same (ha.trans hc.symm) a1 a2 c2 a3 c3)
    | exact hjk (same (hb.trans hc.symm) b1 b2 c2 b3 c3)

/-- Of four different followers three differ from `f`. -/
theorem pick {a b c d : Fo e} (hab : (e a.1 : ℕ) ≠ e b.1) (hac : (e a.1 : ℕ) ≠ e c.1) (had : (e a.1 : ℕ) ≠ e d.1)
    (hbc : (e b.1 : ℕ) ≠ e c.1) (hbd : (e b.1 : ℕ) ≠ e d.1) (hcd : (e c.1 : ℕ) ≠ e d.1) (f : Fo e) :
    ∃ i j k : Fo e, i ≠ f ∧ j ≠ f ∧ k ≠ f ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have ne : ∀ {i j : Fo e}, (e i.1 : ℕ) ≠ (e j.1 : ℕ) → i ≠ j := fun h h' => h (by rw [h'])
  have ab := ne (i := a) (j := b) hab
  have ac := ne (i := a) (j := c) hac
  have ad := ne (i := a) (j := d) had
  have bc := ne (i := b) (j := c) hbc
  have bd := ne (i := b) (j := d) hbd
  have cd := ne (i := c) (j := d) hcd
  by_cases h1 : a = f
  · subst h1; exact ⟨b, c, d, ab.symm, ac.symm, ad.symm, bc, bd, cd⟩
  by_cases h2 : b = f
  · subst h2; exact ⟨a, c, d, ab, bc.symm, bd.symm, ac, ad, cd⟩
  by_cases h3 : c = f
  · subst h3; exact ⟨a, b, d, ac, bc, cd.symm, ab, ad, bd⟩
  exact ⟨a, b, c, h1, h2, h3, ab, ac, bc⟩

/-- Beside every follower there are three others, even `n`. -/
theorem fo_four (hn : 5 ≤ n) (ho : ¬ Odd n) (f : Fo e) :
    ∃ i j k : Fo e, i ≠ f ∧ j ≠ f ∧ k ≠ f ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have hn6 : 6 ≤ n := by
    rcases Nat.lt_or_ge n 6 with h | h
    · exact absurd (show Odd n from ⟨2, by omega⟩) ho
    · exact h
  have hr : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have mk : ∀ a : ℕ, 1 ≤ a → a ≤ 4 → ∃ j : Fo e, (e j.1 : ℕ) = a := fun a h1 h4 => by
    have ha : a < n := by omega
    refine ⟨⟨e.symm ⟨a, ha⟩, ?_⟩, by rw [Equiv.apply_symm_apply]⟩
    unfold slot
    rw [Equiv.apply_symm_apply, base_even ho, not_or]
    have r1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
    have r4 : (a : ℝ) ≤ 4 := by exact_mod_cast h4
    constructor <;> intro h <;> simp only at h <;> linarith
  obtain ⟨a, ha⟩ := mk 1 (by omega) (by omega)
  obtain ⟨b, hb⟩ := mk 2 (by omega) (by omega)
  obtain ⟨c, hc⟩ := mk 3 (by omega) (by omega)
  obtain ⟨d, hd⟩ := mk 4 (by omega) (by omega)
  exact pick (a := a) (b := b) (c := c) (d := d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f

theorem nat_gap (a b : ℕ) : (a : ℝ) = b ∨ (b : ℝ) + 1 ≤ a ∨ (a : ℝ) ≤ b - 1 := by
  rcases lt_trichotomy a b with h | h | h
  · right; right
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    linarith
  · left; rw [h]
  · right; left; exact_mod_cast h

variable {x : Fin n → ℝ × ℝ} {i : Fin n} {z : ℝ × ℝ}

theorem fo_inner (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (j : Fo e) : Inner n (x j.1).1 ∧ (x j.1).1 = slot e j.1 :=
  ⟨inner_of_fcol hn j.2 (hc j.1), ((hc j.1).resolve_left fun h => j.2 h.1).2⟩

theorem inner_fo (hc : ∀ j, FCol n (e j) (x j).1) {j : Fin n} (h : Inner n (x j).1) : ¬ Base n (slot e j) := fun hb =>
  h _ hb ((hc j).resolve_right fun h' => h'.1 hb).2

theorem leads_slot (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) {b : ℝ} {l : Fin n} (h : Leads x b l) : b = slot e l := by
  obtain ⟨k, -, rfl, hk⟩ := fcol_of_wide hn h.1 h.2
  unfold slot
  rw [(hc l).index hn hk]

/-- A rising *Look*, if all leaders have one colour. -/
theorem rise_one (ho : ¬ Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (i : Fo e) (hL : Look col x i.1 z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hz : (x i.1).2 < z.2) {a : Fin m}
    (hall : ∀ l, Base n (slot e l) → col l = a) (B : ℝ) :
    RiseOne (rankOf e col) (Callee e col) (rk (palette col) a : ℕ) (fun j => (x j.1).2 - B) i (z.2 - B) := by
  obtain ⟨hi, ei⟩ := fo_inner hn hc i
  obtain ⟨k, hk, Ξ, hoff, ⟨b, l, hl, hlk, hcl, hmv⟩, hrest⟩ := rise_look ho hn hc hi hL hW hz
  obtain rfl := leads_slot hn hc hl
  obtain rfl : k = a := hlk.symm.trans (hall l hl.1)
  unfold row at hoff hmv hrest
  refine ⟨Ξ - 1 / 2 - B, ⟨by simp only; linarith [hoff.1], by simp only; linarith [hoff.2]⟩, ?_, fun hd => ?_, fun j hj => ?_⟩
  · rcases hmv with ⟨-, h⟩ | ⟨-, h, -⟩ <;> linarith
  · have hik : col i.1 = k := rk_inj (mem_palette col _) hk (by unfold rankOf at hd; exact_mod_cast hd)
    refine ⟨l, hl.1, hlk.trans hik.symm, fun g hg => ?_⟩
    have := hcl g.1 (fo_inner hn hc g).1 (hg.trans hik)
    rwa [ei, (fo_inner hn hc g).2] at this
  · rcases hrest j.1 (fun h => hj (Subtype.ext h)) (fo_inner hn hc j).1 with h | ⟨h1, h2, -⟩
    · left; unfold rankOf; simp only; linarith
    · right
      refine ⟨by unfold rankOf; rw [h1], ?_, ?_⟩ <;> simp only <;> linarith [h2.1, h2.2]

/-- The rank of the leader of the own half (`σ = 1`) or of the other half (`σ = -1`). -/
def halfRank (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (lp lm : Fin n) (σ : ℝ) (j : Fo e) : ℝ :=
  if 0 < σ * slot e j.1 then (rk (palette col) (col lp) : ℕ) else (rk (palette col) (col lm) : ℕ)

/-- A rising *Look*, if the leaders have different colours. -/
theorem rise_two (ho : ¬ Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (i : Fo e) (hL : Look col x i.1 z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hz : (x i.1).2 < z.2) {lp lm : Fin n} (hp : slot e lp = half n)
    (hm : slot e lm = -half n) (hne : col lp ≠ col lm) (B : ℝ) :
    RiseTwo (rankOf e col) (halfRank e col lp lm 1) (halfRank e col lp lm (-1)) (Callee e col) (fun j => (x j.1).2 - B) i
      (z.2 - B) := by
  obtain ⟨hi, ei⟩ := fo_inner hn hc i
  have hh : 0 < half n := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn
    unfold half; linarith
  obtain ⟨s1, s2, s0⟩ := slot_mem hn ho i
  have lead : ∀ {b : ℝ} {l : Fin n}, Leads x b l → b = slot e l ∧ (l = lp ∨ l = lm) := fun {b l} h => by
    have hb := leads_slot hn hc h
    refine ⟨hb, ?_⟩
    rcases (base_even ho).1 h.1 with h' | h'
    · exact .inl (slot_inj (e := e) (by rw [← hb, h', hp]))
    · exact .inr (slot_inj (e := e) (by rw [← hb, h', hm]))
  have uniq : ∀ {b b' : ℝ} {l l' : Fin n}, Leads x b l → Leads x b' l' → col l = col l' → l = l' := fun h h' hcc => by
    rcases (lead h).2 with rfl | rfl <;> rcases (lead h').2 with rfl | rfl
    · rfl
    · exact absurd hcc hne
    · exact absurd hcc.symm hne
    · rfl
  -- the own leader and the other one
  have ownR : ∀ {b : ℝ} {l : Fin n}, Leads x b l → Own b (x i.1).1 →
      halfRank e col lp lm 1 i = (rk (palette col) (col l) : ℕ) := fun {b l} h hO => by
    obtain ⟨rfl, h2⟩ := lead h
    unfold Own at hO
    rw [ei] at hO
    unfold halfRank
    rcases h2 with rfl | rfl
    · rw [hp] at hO
      rw [ite_eq_left (by rw [one_mul]; exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hO hh) (Ne.symm s0))]
    · rw [hm] at hO
      rw [ite_eq_right (by rw [one_mul]; intro h'; nlinarith)]
  have othR : ∀ {b : ℝ} {l : Fin n}, Leads x b l → ¬ Own b (x i.1).1 →
      halfRank e col lp lm (-1) i = (rk (palette col) (col l) : ℕ) := fun {b l} h hO => by
    obtain ⟨rfl, h2⟩ := lead h
    unfold Own at hO
    rw [ei, not_le] at hO
    unfold halfRank
    rcases h2 with rfl | rfl
    · rw [hp] at hO
      rw [ite_eq_left (by nlinarith)]
    · rw [hm] at hO
      rw [ite_eq_right (by intro h'; nlinarith)]
  obtain ⟨k, hk, Ξ, hoff, ⟨b, l, hl, hlk, hcl, hmv⟩, hrest⟩ := rise_look ho hn hc hi hL hW hz
  have hbs := (lead hl).1
  unfold row at hoff hmv hrest
  have call : rankOf e col i = (rk (palette col) k : ℕ) → Callee e col i := fun hd => by
    have hik : col i.1 = k := rk_inj (mem_palette col _) hk (by unfold rankOf at hd; exact_mod_cast hd)
    refine ⟨l, hbs ▸ hl.1, hlk.trans hik.symm, fun g hg => ?_⟩
    have := hcl g.1 (fo_inner hn hc g).1 (hg.trans hik)
    rwa [ei, (fo_inner hn hc g).2, hbs] at this
  refine ⟨Ξ - 1 / 2 - B, fun j hj => ?_, ?_⟩
  · rcases hrest j.1 (fun h => hj (Subtype.ext h)) (fo_inner hn hc j).1 with h | ⟨h1, -, b', l', h3, h4, h5⟩
    · unfold rankOf; simp only; linarith
    · exfalso
      obtain rfl := uniq hl h3 (hlk.trans h4.symm)
      have hbb : b' = b := (lead h3).1.trans hbs.symm
      subst hbb
      have h6 := hcl j.1 (fo_inner hn hc j).1 h1
      rw [ei, (fo_inner hn hc j).2] at h5 h6
      exact hj (slot_dist hn ho hl.1 (le_antisymm h5 h6))
  · rcases hmv with ⟨hO, h⟩ | ⟨hO, h, h'⟩
    · left
      rw [ownR hl hO, hlk]
      exact ⟨by simp only; linarith [hoff.1], by linarith, call⟩
    · right
      rw [othR hl hO, hlk]
      refine ⟨?_, by simp only; linarith [hoff.2], by linarith, call⟩
      by_contra hlt
      simp only [not_le] at hlt
      obtain ⟨b', l', h1, h2, h3⟩ := h' (by linarith)
      obtain rfl := uniq hl h1 (hlk.trans h2.symm)
      rw [(lead hl).1, ← (lead h1).1] at hO
      exact hO h3

/-! ### Odd `n` -/

/-- Beside every follower there are three others, odd `n`. -/
theorem fo_four_odd (hn : 5 ≤ n) (ho : Odd n) (f : Fo e) :
    ∃ i j k : Fo e, i ≠ f ∧ j ≠ f ∧ k ≠ f ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have mk : ∀ a : ℕ, a < n → 2 * a + 1 ≠ n → ∃ j : Fo e, (e j.1 : ℕ) = a := fun a ha h => by
    refine ⟨⟨e.symm ⟨a, ha⟩, ?_⟩, by rw [Equiv.apply_symm_apply]⟩
    unfold slot
    rw [Equiv.apply_symm_apply, base_odd ho]
    intro h'
    simp only at h'
    refine h ?_
    have : (2 : ℝ) * a + 1 = n := by linarith
    exact_mod_cast this
  obtain ⟨a, ha⟩ := mk 0 (by omega) (by omega)
  obtain ⟨b, hb⟩ := mk 1 (by omega) (by omega)
  obtain ⟨c, hc⟩ := mk (n - 2) (by omega) (by omega)
  obtain ⟨d, hd⟩ := mk (n - 1) (by omega) (by omega)
  exact pick (a := a) (b := b) (c := c) (d := d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f

/-- Every rank from `1` to the number of colours belongs to a colour. -/
theorem rank_onto (K : Finset (Fin m)) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ K.card) : ∃ c ∈ K, rk K c = k := by
  have h := Finset.surj_on_of_inj_on_of_card_le (s := K) (t := Finset.Icc 1 K.card) (fun c _ => rk K c)
    (fun c hc => Finset.mem_Icc.2 ⟨rk_pos hc, rk_le K c⟩) (fun a b ha hb h => rk_inj ha hb h) (by simp) k
    (Finset.mem_Icc.2 ⟨h1, h2⟩)
  obtain ⟨c, hc, e⟩ := h
  exact ⟨c, hc, e.symm⟩

/-- Only one robot leads, so of the two robots of a colour one is a follower; it is another one than `f`, or `f` has this
colour. -/
theorem colour_foll (ho : Odd n) (hm : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {c : Fin m} (hc : c ∈ palette col) (f : Fo e) :
    col f.1 = c ∨ ∃ j : Fo e, j ≠ f ∧ col j.1 = c := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨b, hb, hb'⟩ := hm a
  by_cases ha : Base n (slot e a)
  · have hnb : ¬ Base n (slot e b) := fun h =>
      hb (slot_inj (e := e) (((base_odd ho).1 h).trans ((base_odd ho).1 ha).symm))
    by_cases e' : (⟨b, hnb⟩ : Fo e) = f
    · left; rw [← e']; exact hb'
    · exact .inr ⟨⟨b, hnb⟩, e', hb'⟩
  · by_cases e' : (⟨a, ha⟩ : Fo e) = f
    · left; rw [← e']
    · exact .inr ⟨⟨a, ha⟩, e', rfl⟩

/-- The rank of a follower as a number. -/
def rankN (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (j : Fo e) : ℕ := rk (palette col) (col j.1)

theorem rank_one (hn : 5 ≤ n) (ho : Odd n) (hm : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : ∃ q : Fo e, rankN e col q = 1 := by
  have hcard : 1 ≤ (palette col).card := Finset.card_pos.2 ⟨_, mem_palette col ⟨0, by omega⟩⟩
  obtain ⟨c, hc, h⟩ := rank_onto (palette col) le_rfl hcard
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
  have : ∃ f : Fo e, True := by
    by_contra hno
    obtain ⟨b, hb, -⟩ := hm a
    have all : ∀ j, Base n (slot e j) := fun j => by
      by_contra hj; exact hno ⟨⟨j, hj⟩, trivial⟩
    exact hb (slot_inj (e := e) (((base_odd ho).1 (all b)).trans ((base_odd ho).1 (all a)).symm))
  obtain ⟨f, -⟩ := this
  rcases colour_foll ho hm hc f with h' | ⟨j, -, h'⟩
  · exact ⟨f, by unfold rankN; rw [h', h]⟩
  · exact ⟨j, by unfold rankN; rw [h', h]⟩

theorem rank_two (ho : Odd n) (hm : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h2 : ∃ i j, col i ≠ col j) (f : Fo e) :
    ∃ j : Fo e, j ≠ f ∧ rankN e col j ≤ 2 := by
  obtain ⟨i, j, hij⟩ := h2
  have hcard : 2 ≤ (palette col).card := Finset.one_lt_card.2 ⟨_, mem_palette col i, _, mem_palette col j, hij⟩
  obtain ⟨c, hc, h⟩ := rank_onto (palette col) le_rfl (by omega)
  obtain ⟨c', hc', h'⟩ := rank_onto (palette col) (by norm_num) hcard
  rcases colour_foll ho hm hc f with q | ⟨j, hj, q⟩
  · rcases colour_foll ho hm hc' f with q' | ⟨j, hj, q'⟩
    · exfalso
      have : c = c' := q.symm.trans q'
      rw [this, h'] at h
      omega
    · exact ⟨j, hj, by unfold rankN; rw [q', h']⟩
  · exact ⟨j, hj, by unfold rankN; rw [q, h]; omega⟩

/-- A rising *Look* for odd `n`. -/
theorem rise_mid (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (i : Fo e) (hL : Look col x i.1 z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hz : (x i.1).2 < z.2) (B : ℝ) :
    RiseMid (rankN e col) (fun j => (x j.1).2 - B) i (z.2 - B) := by
  obtain ⟨hi, ei⟩ := fo_inner hn hc i
  obtain ⟨k, hk, Ξ, h1, h2, h3⟩ := rise_look_odd ho hi hL hW hz
  unfold row at h1 h2 h3
  have out : ∀ j : Fo e, j ≠ i → ((x j.1).2 - B + (rankN e col j : ℝ) = Ξ - 1 / 2 - B ∨
      (rankN e col j = rk (palette col) k ∧ Ξ - 1 / 2 - B - 1 / 4 ≤ (x j.1).2 - B + (rankN e col j : ℝ) ∧
        (x j.1).2 - B + (rankN e col j : ℝ) ≤ Ξ - 1 / 2 - B) ∧ |slot e j.1| = |slot e i.1|) := fun j hj => by
    obtain ⟨hj1, hj2⟩ := fo_inner hn hc j
    rcases h3 j.1 (fun h => hj (Subtype.ext h)) hj1 with h | ⟨q1, q2, q3⟩
    · left; unfold rankN; linarith
    · right
      rw [hj2, ei] at q3
      unfold rankN
      rw [q1]
      exact ⟨⟨rfl, by linarith [q2.1], by linarith [q2.2]⟩, q3⟩
  refine ⟨Ξ - 1 / 2 - B, rk (palette col) k, rk_pos hk, by simp only; linarith, by linarith,
    fun j hj => (out j hj).imp id fun h => h.1, fun a b ha hb hab => ?_⟩
  by_contra hno
  rw [not_or] at hno
  have qa := ((out a ha).resolve_left hno.1).2
  have qb := ((out b hb).resolve_left hno.2).2
  have ne : ∀ {j j' : Fo e}, j ≠ j' → slot e j.1 ≠ slot e j'.1 := fun h h' => h (Subtype.ext (slot_inj (e := e) h'))
  rcases abs_eq_abs.1 qa with q | q
  · exact ne ha q
  · rcases abs_eq_abs.1 qb with q' | q'
    · exact ne hb q'
    · exact ne hab (q.trans q'.symm)

end team

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- The cells of a run stay. -/
theorem cells_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) :
    ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := by
  obtain ⟨-, e, he⟩ := id hF
  refine ⟨e, fun t => ?_⟩
  induction t with
  | zero => exact fun j => (he j).1
  | succ t ih =>
    have hFr := p2_frame δ hδ w r hr hn h2 α c 0 hF t (Nat.zero_le t)
    obtain ⟨-, e', he'⟩ := id hFr
    have : e' = e := Equiv.ext fun j => Fin.ext ((he' j).1.index hn (ih j))
    subst this
    exact SevenSpan.cells_succ hr hn hFr he'

/-- Any invariant of the abstract last signals holds in a run, up to the first complete break. -/
theorem last_induct (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {e : Fin w.1.n ≃ Fin w.1.n} {B : ℝ} {I : (Fo e → ℝ) → (Fo e → ℝ) → Prop}
    (h0 : I (fun j => (plc r α c 0 j.1).2 - B) fun j => (tgt r α c 0 j.1).2 - B)
    (hm : ∀ {p g p' : Fo e → ℝ}, I p g → Moves p g p' → I p' g)
    (hl : ∀ {p g g' : Fo e → ℝ} {i : Fo e}, I p g → (∀ j, j ≠ i → g' j = g j) → g' i ≤ p i → I p g')
    (hu : ∀ {t : ℕ} {g g' : Fo e → ℝ} {i : Fo e} {z : ℝ × ℝ}, ¬ SevenSpan.Complete r α c t →
      I (fun j => (plc r α c t j.1).2 - B) g → (∀ j, j ≠ i → g' j = g j) → Look w.1.col (plc r α c t) i.1 z →
      (plc r α c t i.1).2 < z.2 → g' i = z.2 - B → I (fun j => (plc r α c t j.1).2 - B) g') :
    ∀ t, (∀ s < t, ¬ SevenSpan.Complete r α c s) →
      I (fun j => (plc r α c t j.1).2 - B) fun j => (tgt r α c t j.1).2 - B := by
  intro t
  induction t with
  | zero => exact fun _ => h0
  | succ t ih =>
    intro hT
    have a := ih fun s hs => hT s (by omega)
    have hFr := p2_frame δ hδ w r hr hn h2 α c 0 hF t (Nat.zero_le t)
    rcases SevenSpan.run_units hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hK⟩
    · rw [hx, hy]; exact a
    · rw [hy]
      refine hm a fun j => ?_
      by_cases hji : j.1 = i
      · have : (plc r α c (t + 1) j.1).2 = (plc r α c t j.1).2 + β * ((tgt r α c t j.1).2 - (plc r α c t j.1).2) := by
          rw [hji, hx]; rfl
        simp only [this]
        rcases le_total (plc r α c t j.1).2 (tgt r α c t j.1).2 with h | h
        · left; constructor <;> nlinarith
        · right; constructor <;> nlinarith
      · simp only [hj j.1 hji]
        exact (le_total (plc r α c t j.1).2 (tgt r α c t j.1).2).imp (fun h => ⟨le_rfl, by linarith⟩)
          fun h => ⟨by linarith, le_rfl⟩
    · rw [hx]
      by_cases hb : Base w.1.n (slot e i)
      · have : (fun j : Fo e => (tgt r α c (t + 1) j.1).2 - B) = fun j => (tgt r α c t j.1).2 - B :=
          funext fun j => by rw [hy j.1 fun h => j.2 (h ▸ hb)]
        rw [this]; exact a
      · have hj : ∀ j : Fo e, j ≠ ⟨i, hb⟩ → (tgt r α c (t + 1) j.1).2 - B = (tgt r α c t j.1).2 - B :=
          fun j hj => by rw [hy j.1 fun h => hj (Subtype.ext h)]
        rcases le_or_gt (tgt r α c (t + 1) i).2 (plc r α c t i).2 with h | h
        · exact hl a hj (by simp only; linarith)
        · exact hu (hT t (by omega)) a hj hK h rfl

/-- **The upper bound**: up to the first complete break no follower and no target of a follower
is more than `1/2` above the start. -/
theorem top_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {hi : ℝ}
    (h0 : ∀ i, w.1.start i 1 ≤ hi) {T : ℕ} (hT : ∀ s < T, ¬ SevenSpan.Complete r α c s) (f : Fin w.1.n)
    (hf : Inner w.1.n (plc r α c T f).1) : r.posAt T f 1 ≤ hi + 1 / 2 * α ∧ aimAt r T f 1 ≤ hi + 1 / 2 * α := by
  have hα := hF.1
  obtain ⟨hFr0, h00⟩ := SevenFirstTargets.start_framed hr hn hF
  obtain ⟨B, rfl⟩ : ∃ B, hi = α * B := ⟨hi / α, (mul_div_cancel₀ _ hα.ne').symm⟩
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr0
  have s0 : ∀ j : Fo e, (plc r α c 0 j.1).2 - B ≤ 0 := fun j => by
    have := h0 j.1
    rw [← start_at hr, SevenFirstTargets.height_eq hα c w.1.n] at this
    exact sub_nonpos.2 (le_of_mul_le_mul_left this hα)
  have e0 : (fun j : Fo e => (tgt r α c 0 j.1).2 - B) = fun j => (plc r α c 0 j.1).2 - B := by
    unfold tgt plc; rw [h00]
  have main : ∀ j : Fo e, (plc r α c T j.1).2 - B ≤ 1 / 2 ∧ (tgt r α c T j.1).2 - B ≤ 1 / 2 := by
    by_cases ho : Odd w.1.n
    · refine (last_induct hδ hr hn h2 hFr0 (e := e) (B := B) (I := InvMid (rankN e w.1.col)) ?_
        (fun I M => I.moves M) (fun I h1 h2 => I.lower h1 h2) ?_ T hT).top
      · rw [e0]; exact InvMid.start s0
      · intro t g g' i z hW I hj hL hz hg
        have R := rise_mid ho hn (hc t) i hL hW hz B
        rw [← hg] at R
        exact I.rise (rank_one hn ho w.2.2.2) (rank_two ho w.2.2.2 h2) (fo_four_odd hn ho) hj (by rw [hg]; linarith) R
    obtain ⟨lp, hp⟩ := leader_at hn (hc 0) ((base_even ho).2 (.inl rfl))
    obtain ⟨lm, hm⟩ := leader_at hn (hc 0) ((base_even ho).2 (.inr rfl))
    have ep := (leads_slot hn (hc 0) hp).symm
    have em := (leads_slot hn (hc 0) hm).symm
    by_cases hcc : w.1.col lp = w.1.col lm
    · have hall : ∀ l, Base w.1.n (slot e l) → w.1.col l = w.1.col lp := fun l hb => by
        rcases (base_even ho).1 hb with h | h
        · rw [slot_inj (e := e) (h.trans ep.symm)]
        · rw [slot_inj (e := e) (h.trans em.symm), hcc]
      refine (last_induct hδ hr hn h2 hFr0 (e := e) (B := B)
        (I := InvOne (rankOf e w.1.col) (Callee e w.1.col) (rk (palette w.1.col) (w.1.col lp) : ℕ)) ?_
        (fun I M => I.moves M) (fun I h1 h2 => I.lower h1 h2) ?_ T hT).top
      · rw [e0]; exact InvOne.start s0
      · intro t g g' i z hW I hj hL hz hg
        have R := rise_one ho hn (hc t) i hL hW hz hall B
        rw [← hg] at R
        exact I.rise (fun j => nat_gap _ _) (callee_three hn ho) (fo_four hn ho) hj (by rw [hg]; linarith) R
    · have gap : ∀ σ : ℝ, ∀ j k : Fo e, rankOf e w.1.col j = halfRank e w.1.col lp lm σ k ∨
          halfRank e w.1.col lp lm σ k + 1 ≤ rankOf e w.1.col j ∨ rankOf e w.1.col j ≤ halfRank e w.1.col lp lm σ k - 1 :=
        fun σ j k => by unfold halfRank; split_ifs <;> exact nat_gap _ _
      have uv : ∀ k : Fo e, halfRank e w.1.col lp lm 1 k + 1 ≤ halfRank e w.1.col lp lm (-1) k ∨
          halfRank e w.1.col lp lm (-1) k + 1 ≤ halfRank e w.1.col lp lm 1 k := fun k => by
        have hne : (rk (palette w.1.col) (w.1.col lp) : ℕ) ≠ rk (palette w.1.col) (w.1.col lm) := fun h =>
          hcc (rk_inj (mem_palette _ _) (mem_palette _ _) h)
        have s := (slot_mem hn ho k).2.2
        have hne' : (rk (palette w.1.col) (w.1.col lp) : ℝ) ≠ rk (palette w.1.col) (w.1.col lm) := by exact_mod_cast hne
        have q := (nat_gap (rk (palette w.1.col) (w.1.col lp)) (rk (palette w.1.col) (w.1.col lm))).resolve_left hne'
        unfold halfRank
        rcases lt_or_gt_of_ne s with s | s
        · rw [ite_eq_right (by rw [one_mul]; linarith), ite_eq_left (by linarith)]
          exact q.imp id fun q => by linarith
        · rw [ite_eq_left (by rw [one_mul]; exact s), ite_eq_right (by linarith)]
          exact (q.imp id fun q => by linarith).symm
      refine (last_induct hδ hr hn h2 hFr0 (e := e) (B := B)
        (I := InvTwo (rankOf e w.1.col) (halfRank e w.1.col lp lm 1) (halfRank e w.1.col lp lm (-1)) (Callee e w.1.col)) ?_
        (fun I M => I.moves M) (fun I h1 h2 => I.lower h1 h2) ?_ T hT).top
      · rw [e0]; exact InvTwo.start s0
      · intro t g g' i z hW I hj hL hz hg
        have R := rise_two ho hn (hc t) i hL hW hz ep em hcc B
        rw [← hg] at R
        exact I.rise (gap 1) (gap (-1)) uv (callee_three hn ho) (fo_four hn ho) hj (by rw [hg]; linarith) R
  obtain ⟨m1, m2⟩ := main ⟨f, inner_fo (hc T) hf⟩
  have up : ∀ {q : ℝ}, q - B ≤ 1 / 2 → α * q ≤ α * B + 1 / 2 * α := fun {q} h => by
    rw [show α * B + 1 / 2 * α = α * (B + 1 / 2) by ring]; exact mul_le_mul_of_nonneg_left (by linarith) hα.le
  constructor
  · rw [SevenFirstTargets.height_eq hα c w.1.n]; exact up m1
  · rw [SevenFirstTargets.height_eq hα c w.1.n]; exact up m2

end runs

/-! ## The results -/

/-- **`HighLooks` holds**, for every number of robots. -/
theorem highLooks : SevenFirstTargets.HighLooks := by
  intro δ hδ w hn h2 r hr α c hF hi h0 t hE i hin _ _
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 (SevenFirstTargets.start_framed hr hn hF).1
  exact (top_run hδ hr hn h2 hF h0 (fun s hs => (hE s (by omega)).2) i
    (SevenSpan.inner_same hn (hc t) (hc (t + 1)) hin)).2

/-- `FirstTargets` is now the same as `LowLooks`. -/
theorem firstTargets_iff_low : SevenSpan.FirstTargets ↔ SevenFirstTargets.LowLooks := by
  rw [SevenFirstTargets.firstTargets_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, highLooks⟩⟩

/-- `Span` from `LowLooks` and `SevenSpan.TrueBreaks`. -/
theorem span_of_low (h : SevenFirstTargets.LowLooks) (hB : SevenSpan.TrueBreaks) : Span :=
  SevenFirstTargets.span_of_looks h highLooks hB

end SevenLateLooks

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
