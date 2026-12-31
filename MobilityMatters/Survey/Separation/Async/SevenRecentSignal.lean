module

public import MobilityMatters.Survey.Separation.Async.SevenSameHalf
public import MobilityMatters.Survey.Separation.Async.SevenRecentMover
public import MobilityMatters.Survey.Separation.Shared.DupHalfFour

@[expose] public section

/-!
# Seventh revision for `separation/async`: the leg of a signal that is not right, with its last signals.  Even `n ≥ 8`

Hub task 7308, which continues 7273 (`Async/SevenSameHalf.lean`) and 7274 (`Async/SevenTwoLifts.lean`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase
are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  The paper has no statement of this form; all statements
below are ours.  No survey row is booked.

**Item (1) of the task**: `SevenSameHalf.Shape` is joined with the last signals of the same half, with their readers and ranks.

| source | Lean (`SevenRecentSignal.`) | status |
|---|---|---|
| ours: a half has four followers or more, even `n ≥ 10` | `half_four` | PROVED |
| ours, item (1): under a wrong reading every other follower of the half obeyed a last signal; one of them under a foreign rank, or `n = 8` and the two others are the callers of the two leaders | `AllRead`, `allRead_of` | PROVED (CONDITIONAL: `Field`, `Lifted`) |
| ours, item (1): in a signal that is about to be taken back the called follower obeyed one, under a foreign rank or as a caller | `SelfRead`, `selfRead_of` | PROVED (CONDITIONAL: `Field`, `Raised`) |
| ours: a `Shape` is `Joined`, and has a last signal of its own half | `joined_of`, `Joined.last` | PROVED (CONDITIONAL: `Field`) |
| ours, item (1) in a run from a frame: a signal is right; or one of the 5 epochs before was not right or was let go; or its leg is `Joined`, with a last signal of the same half and a foreign rank in these epochs | `right_or_joined` | PROVED (CONDITIONAL: `Seen`, `Inside`) |
| ours, item (2) in part: under own ranks the `Joined` leg does not occur | `right_or_letGo` | PROVED (CONDITIONAL: `Seen`, `Inside`, no `Foreign` in the 5 epochs) |
| ours, item (2) in full, and item (3) | - | **NOT PROVED, NOT REFUTED** |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no
homecoming, every view of a leader a service or a final phase; `field_of` gives it from `Seen` (`SevenStartEnds.lean`) and `Inside`
(`SevenSeen.lean`) on the stretch, in an admitted run whose start has the frame `(α, c)`, with two colours or more.  That these two hold late is
not proved here.  "Own ranks": every last signal in question is an `OwnRank` (`SevenLateClear.lean`), the text of the open statement `LateOwn` on
this stretch.  "Right" is `RightSignal` (`SevenLateSignals.lean`).
`Foreign`, `LetGo` (`SevenEarlySignals.lean`): some last signal was read under a rank that is not the reader's own; some signal was not right or was let go.

**What the disjunction leaves open.**  In the case `LetGo` this file gives neither a `Shape` nor a last signal of the same half.  The last signal is there too, in the 8 epochs
before, with its reader: `SevenRecentCaller.right_or_caller`.  A `Shape` is not proved in this case.  The two files do not import each other, because
together their import closure is over the limit of 108 files.

## Why

In a `Lifted` leg every other follower of the half obeyed a last signal (`SevenSameHalf.shape_of`).  Under its own rank only the caller of one of the two leaders does so
(`SevenRecentMover.caller_of`), so there are at most two such readers.  A half has `n / 2 - 1` followers, one of them is the called one: for `n ≥ 10` three others
are left, and one of them read a foreign rank; for `n = 8` two are left.

What is open, and the search made before the proof with its control, are in the docstring of `Async/SevenRecentCaller.lean`.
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

namespace SevenRecentSignal

open SevenSpan (plc tgt)
open SevenNoSink (Moves)
open SevenSeenService
open SevenLateSignals (LeadReads RightSignal Reads half_three)
open SevenHeldSignals (Field field_of)
open SevenHeldService (foll_at abs_at half_or)
open SevenLateClear (OwnRank)
open SevenEarlySignals (LetGo Foreign)
open SevenSameHalf (LastMove Lifted Raised Shape half_right_or)
open SevenRecentMover (caller_of one_caller)

/-- Each half has four followers or more, even `n ≥ 10`. -/
theorem half_four {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} (h : Team x col e) (ho : ¬ Odd n)
    (hn : 10 ≤ n) (hb : Base n b) : 4 ≤ (halfOf x b).card := DupHalfFour.half_four_of h ho hn hb

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-! ## Who obeyed the last signal, and under which rank -/

/-- **The readers of a wrong reading**, for the half of `l` and the called follower `f`: every other follower of the half obeyed a last signal
between `s` and `t`; and one of these was read under a foreign rank, or `n = 8` and the two others are the caller of `l` and the caller of `l'`. -/
structure AllRead (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (s t : ℕ) : Prop where
  all : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → g ≠ f → ∃ v, s ≤ v ∧ v < t ∧ LastSignal r α c v g
  rank : (∃ v g, s ≤ v ∧ v < t ∧ g ≠ f ∧ Own b (plc r α c t g).1 ∧ LastSignal r α c v g ∧ ¬ OwnRank r α c v g) ∨
    (w.1.n = 8 ∧ ∃ g g', g ≠ g' ∧ g ≠ f ∧ g' ≠ f ∧ Own b (plc r α c t g).1 ∧ Own b (plc r α c t g').1 ∧
      Caller w.1.col (plc r α c t) b l g ∧ Caller w.1.col (plc r α c t) b' l' g')

/-- **The reader of a signal that is about to be taken back**: the called follower `f` itself obeyed a last signal between `s` and `a`, under a
foreign rank, or as the caller of `l` or of `l'`. -/
def SelfRead (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (s a t : ℕ) : Prop :=
  ∃ v, s ≤ v ∧ v < a ∧ LastSignal r α c v f ∧
    (¬ OwnRank r α c v f ∨ Caller w.1.col (plc r α c t) b l f ∨ Caller w.1.col (plc r α c t) b' l' f)

/-- In a wrong reading every other follower of the half obeyed a last signal since `s`, and `AllRead` says under which ranks. -/
theorem allRead_of
    (F : Field r α c e b b' l l' s T) {f : Fin w.1.n} {a t : ℕ} (h1 : s ≤ a) (h2 : a < t) (h3 : t ≤ T) {X Y : ℝ}
    (L : Lifted r α c b l f s a t X Y) : AllRead r α c b b' l l' f s t := by
  have D := F.duo
  have ht := F.team (h1.trans h2.le) h3
  have all : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → g ≠ f → ∃ v, s ≤ v ∧ v < t ∧ LastSignal r α c v g :=
    fun g g1 g2 g3 => by
      rcases L.other g g1 g2 g3 with ⟨u, u1, u2, hL, -⟩ | ⟨-, -, v, v1, v2, hL, -⟩
      · exact ⟨u, by omega, u2, hL⟩
      · exact ⟨v, v1, by omega, hL⟩
  refine ⟨all, ?_⟩
  by_cases hF : ∃ v g, s ≤ v ∧ v < t ∧ g ≠ f ∧ Own b (plc r α c t g).1 ∧ LastSignal r α c v g ∧ ¬ OwnRank r α c v g
  · exact .inl hF
  right
  push Not at hF
  -- all others are callers
  have cal : ∀ g ∈ (halfOf (plc r α c t) b).erase f, (g ≠ f ∧ Own b (plc r α c t g).1) ∧
      (Caller w.1.col (plc r α c t) b l g ∨ Caller w.1.col (plc r α c t) b' l' g) := fun g hg => by
    obtain ⟨g3, hg⟩ := Finset.mem_erase.1 hg
    obtain ⟨g1, g2⟩ := mem_half.1 hg
    obtain ⟨v, v1, v2, hL⟩ := all g g1 g2 g3
    exact ⟨⟨g3, g2⟩, caller_of F v1 (by omega) (h1.trans h2.le) h3 hL (hF v g v1 v2 g3 g2 hL)⟩
  have o := fun {f f'} => one_caller (f := f) (f' := f') ht D.even (D.lead t).1 (p := l)
  have o' := fun {f f'} => one_caller (f := f) (f' := f') ht D.even (D.lead' t).1 (p := l')
  have hcard := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := f)
  have n8 := F.n8
  have h8 : w.1.n = 8 := by
    by_contra hne
    have hn : 10 ≤ w.1.n := by
      have := D.even
      rw [Nat.odd_iff] at this
      omega
    have h4 := half_four ht D.even hn (D.lead t).1
    obtain ⟨g₁, m1, g₂, m2, g₃, m3, n1, n2, n3⟩ := Finset.two_lt_card.1 (show 2 < ((halfOf (plc r α c t) b).erase f).card by omega)
    rcases (cal _ m1).2 with c1 | c1 <;> rcases (cal _ m2).2 with c2 | c2 <;> rcases (cal _ m3).2 with c3 | c3 <;>
      first | exact n1 (o c1 c2) | exact n1 (o' c1 c2) | exact n2 (o c1 c3) | exact n2 (o' c1 c3) | exact n3 (o c2 c3) | exact n3 (o' c2 c3)
  have h3' := half_three ht D.even n8 (D.lead t).1
  obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c t) b).erase f).card by omega)
  obtain ⟨⟨a1, a2⟩, c1⟩ := cal g hg
  obtain ⟨⟨a1', a2'⟩, c2⟩ := cal g' hg'
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · exact absurd (o c1 c2) hne
  · exact ⟨h8, g, g', hne, a1, a1', a2, a2', c1, c2⟩
  · exact ⟨h8, g', g, hne.symm, a1', a1, a2', a2, c2, c1⟩
  · exact absurd (o' c1 c2) hne

/-- In a signal that is about to be taken back the called follower itself obeyed a last signal, and `SelfRead` says under which rank. -/
theorem selfRead_of
    (F : Field r α c e b b' l l' s T) {f : Fin w.1.n} {a t : ℕ} (h1 : s ≤ a) (h2 : a < t) (h3 : t ≤ T) {X : ℝ}
    (L : Raised r α c b l f s a t X) : SelfRead r α c b b' l l' f s a t := by
  obtain ⟨v, v1, v2, hL, -⟩ := L.last
  refine ⟨v, v1, v2, hL, ?_⟩
  by_cases hO : OwnRank r α c v f
  · exact .inr (caller_of F v1 (by omega) (h1.trans h2.le) h3 hL hO)
  · exact .inl hO

/-- **The leg of a signal that is not right, with its last signals**: `SevenSameHalf.Shape` together with the readers.  The leader `l` looks at the
time `a`, not again before `t`, and reads `X`.  The first signal of this leg that is read wrongly, or that `l` is about to take back, goes to `f₁` at the
time `t₁`.  Either it is read under `Y > X`, then `Lifted` and `AllRead`; or it is read under `X`, then `Raised` and `SelfRead`. -/
def Joined (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s a t : ℕ) : Prop :=
  r.Looks a l ∧ (∀ k, a < k → k < t → ¬ r.Looks k l) ∧ ∃ X, LeadReads w.1.col (plc r α c a) l X ∧ ∃ t₁ f₁ Y k, a < t₁ ∧ t₁ ≤ t ∧
    Foll w.1.n (plc r α c t₁ f₁).1 ∧ Own b (plc r α c t₁ f₁).1 ∧ Moves r α c t₁ f₁ ∧ (plc r α c t₁ l).1 ≠ b ∧
    Reads w.1.col (plc r α c t₁) b Y l f₁ k ∧
    ((Lifted r α c b l f₁ s a t₁ X Y ∧ AllRead r α c b b' l l' f₁ s t₁) ∨
      (Y = X ∧ Raised r α c b l f₁ s a t₁ X ∧ SelfRead r α c b b' l l' f₁ s a t₁))

/-- A `Shape` is `Joined`. -/
theorem joined_of (F : Field r α c e b b' l l' s T) {a t : ℕ} (h1 : s ≤ a) (h3 : t ≤ T) (S : Shape r α c b l s a t) :
    Joined r α c b b' l l' s a t := by
  obtain ⟨hl, nl, X, hX, t₁, f₁, Y, k, k1, k2, hf, ho, hM, off, Rd, hS⟩ := S
  exact ⟨hl, nl, X, hX, t₁, f₁, Y, k, k1, k2, hf, ho, hM, off, Rd,
    hS.imp (fun L => ⟨L, allRead_of F h1 k1 (by omega) L⟩) fun ⟨hY, L⟩ => ⟨hY, L, selfRead_of F h1 k1 (by omega) L⟩⟩

/-- **A `Joined` leg has a last signal of its own half**, between `s` and `t`. -/
theorem Joined.last (F : Field r α c e b b' l l' s T) {a t : ℕ} (h1 : s ≤ a) (h3 : t ≤ T) (S : Joined r α c b b' l l' s a t) :
    ∃ v g, s ≤ v ∧ v < t ∧ Own b (plc r α c v g).1 ∧ LastSignal r α c v g := by
  obtain ⟨-, -, X, -, t₁, f₁, Y, k, k1, k2, hf, ho, -, -, -, hS⟩ := S
  have back : ∀ {v g}, s ≤ v → v < t₁ → LastSignal r α c v g → Own b (plc r α c t₁ g).1 → Own b (plc r α c v g).1 := fun v1 v2 hL hg => by
    rwa [abs_at F v1 (by omega) (show s ≤ t₁ by omega) (by omega) hL.1] at hg
  rcases hS with ⟨L, A⟩ | ⟨-, -, v, v1, v2, hL, -⟩
  · obtain ⟨g, g', -, hg⟩ := L.two F (by omega) (by omega)
    obtain ⟨g0, g1, g2, -⟩ := hg g (.inl rfl)
    obtain ⟨v, v1, v2, hL⟩ := A.all g g1 g2 g0
    exact ⟨v, g, v1, by omega, back v1 v2 hL g2, hL⟩
  · exact ⟨v, f₁, v1, by omega, back v1 (by omega) hL ho, hL⟩

/-! ## In a run from a frame -/

section frame

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n) (hc : ∃ i j, w.1.col i ≠ w.1.col j)
  (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
  (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)

include hδ hr hn ho hc hF hS hI

/-- **Item (1), joined**: even `n ≥ 8`, any number of colours, under `Seen` and `Inside`.  In every span of five epochs that ends at the time `t` of
a signal, inside the stretch: the signal is right; or a signal of the span was not right or was let go; or the leg of the signal lies in the span and is
`Joined`, a last signal of the **same half** was obeyed in the span, and a last signal of the span was read under a foreign rank. -/
theorem right_or_joined {s' t : ℕ} (hs : s ≤ s') (E : r.EpochsBetween 5 s' t) (h3 : t < T) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (hM : Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l b' l', Leads (plc r α c t) b l ∧ Leads (plc r α c t) b' l' ∧ b ≠ b' ∧ Own b (plc r α c t f).1 ∧
      (RightSignal r α c b l t f ∨ LetGo r α c s' t ∨ ((∃ a, s' ≤ a ∧ a < t ∧ Joined r α c b b' l l' s' a t) ∧
        (∃ v g, s' ≤ v ∧ v < t ∧ Own b (plc r α c v g).1 ∧ LastSignal r α c v g) ∧ Foreign r α c s' t)) := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho hc hF hS hI
  have main : ∀ {b b' l l'}, Field r α c e b b' l l' s' T → Own b (plc r α c t f).1 →
      (RightSignal r α c b l t f ∨ LetGo r α c s' t ∨ ((∃ a, s' ≤ a ∧ a < t ∧ Joined r α c b b' l l' s' a t) ∧
        (∃ v g, s' ≤ v ∧ v < t ∧ Own b (plc r α c v g).1 ∧ LastSignal r α c v g) ∧ Foreign r α c s' t)) := fun F h => by
    rcases half_right_or F E le_rfl h3 hf h hM hoff with h | h | ⟨⟨a, a1, a2, S⟩, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have J := joined_of F a1 h3.le S
      exact .inr (.inr ⟨⟨a, a1, a2, J⟩, J.last F a1 h3.le, h⟩)
  have F' := F.mono hs le_rfl
  rcases half_or F' (t := t) (plc r α c t f).1 with h | h
  · exact ⟨b, l, b', l', F.duo.lead t, F.duo.lead' t, F.duo.ne, h, main F' h⟩
  · exact ⟨b', l', b, l, F.duo.lead' t, F.duo.lead t, F.duo.ne.symm, h, main F'.symm h⟩

/-- **Under own ranks a signal that is not right needs a signal of the last five epochs that was not right or was let go**: a `Joined` leg does not
occur then.  Nothing is asked of the signals before, and no window of right signals. -/
theorem right_or_letGo {s' t : ℕ} (hs : s ≤ s') (E : r.EpochsBetween 5 s' t) (h3 : t < T) (hN : ¬ Foreign r α c s' t) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (hM : Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    (∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f) ∨ LetGo r α c s' t := by
  obtain ⟨b, l, b', l', h1, -, -, h2, h | h | ⟨-, -, h⟩⟩ := right_or_joined hδ hr hn ho hc hF hS hI hs E h3 hf hM hoff
  · exact .inl ⟨b, l, h1, h2, h⟩
  · exact .inr h
  · exact absurd h hN

end frame

end runs

end SevenRecentSignal

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
