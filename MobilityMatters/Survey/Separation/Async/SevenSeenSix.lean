module

public import MobilityMatters.Survey.Separation.Async.SevenSeenOver

@[expose] public section

/-!
# Seventh revision for `separation/async`: `SevenSeen.InsideEnds` without a view of a service, `n = 6`

Hub task 7210.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189; the rule LAST SIGNAL and the final phase are on pp. 187-188.  **The program is our
own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right
or wrong.  No survey row is booked.

**`SevenSeen.InsideEnds` stays OPEN.**  Proved is its conclusion for `n = 6`, two followers in each half, and stretches in which
no leader sees a service (`NoService`), with `44 · size` epochs.  The proof is for all even `n ≥ 6`.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: the same for even `n ≥ 6`, so also `n = 6`, without a view of a service | `SevenSeenSix.over_of_noService_six` | PROVED (CONDITIONAL: `n ≥ 6`, `n` even, `NoService`, and the hypotheses `Seen`, `Inside` of `InsideEnds`) |
| ours: one `Ξ` for all places, targets and views after five epochs | `SevenSeenSix.one_xi_six` | PROVED (CONDITIONAL: `n ≥ 6`, `NoSignal`, `FinalViews`), for a `SevenMixed.Duo` |
| ours: in a view of a leader no move to the row of a wrong colour is pending | `SevenSeenSix.no_wrong` | PROVED (CONDITIONAL: `n ≥ 6`, `NoSignal` for one epoch before the *Look*, one final view), for a `Duo` |
| p. 188, LAST SIGNAL: at most two followers are off their rows, at most one is above | `SevenSeenSix.off_two`, `SevenSeenSix.above_one` | PROVED, one view of a leader |
| p. 188, LAST SIGNAL: two leaders that see the followers at the same places read one `Ξ` | `SevenSeenSix.views_same` | PROVED (CONDITIONAL: `n ≥ 6`), two views |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`, for all leaders: each *Look* of a leader is in a sound view or a homecoming (or the break is complete).
* `SevenSeen.Inside`, for all leaders: neither place nor target is outside the base.
* `SevenSeenInside.NoService`: no *Look* of a leader sees `InService`, whatever own colour it takes.

`NoSignal` and `FinalViews` are derived from these three in `over_of_noService_six`, after `size` epochs.

## Why

`SevenSeenInside.one_xi` (task 7196) needs three followers that are not extreme and stay; for `n = 6` there may be only two that
are not extreme (`Free`).  Such a follower moves only if it takes a wrong colour for its own, and whoever moves sees the other
free ones exactly on their rows.

1. **No wrong move is pending in a view** (`no_wrong`).  Take the last wrong *Look* that is still pending, of `j` at time `u`.
   A free `p ≠ j` was exact at time `u`, `3/4` or more from `j`, and in the view both are within `1/4` of their rows.  So `p`
   moved since, by an older wrong *Look*.  Two such robots besides `j` are impossible: the later one of them saw the other one
   exactly, and was itself `3/4` away.  So `p` and `j` are the only free ones, they differ by exactly `1/4` in the view, and `p`
   went a full `1/2`.  This happens only if `p` takes the colour of both leaders and is as close as any follower of this colour
   to **both** bases; so no follower has this colour, nobody is extreme, and there are four free followers.
2. **The free followers rest** from the second epoch on.  If they are all on their rows of one `Ξ`, every later *Look* reads it.
3. If not, no other follower can move, since it would have to see them all exactly.  So both leaders see the same places.
   Two readings `Ξ < Ξ'` of the same places are impossible (`views_same`): at least two of the four followers are exact for
   `Ξ'`, so both are above their rows for `Ξ`.  One reading is impossible too (`SevenSeenInside.not_both`).
4. **From one `Ξ` to `Over`**: `SevenSeenOver.Stage.ends`.  Its hypothesis `exact` asked for three exact followers besides the one
   that looks.  Task 7210 changed it (and `foll_go`) to one that is the caller of no leader; this is all that the proof needs.

## `SevenLowLooks.bad_run` and `SevenRowCross`

Both are runs with `n = 6` in which followers go to rows of wrong colours, and there not all views are good.  **With only good
views and no view of a service, a run cannot do the same for long**: by `no_wrong` no such move whose *Look* came
at least one epoch after the leaders reached their base columns is pending in a view of a leader (moves begun during that epoch
may still be pending; they end within one more), and after `44 · size` epochs the start is over.  This says
nothing about the first epochs of a stretch, where old targets are still pending, nor about stretches with a service.

## What is left for `InsideEnds` (a flat list)

1. Even `n ≥ 6`: stretches in which a leader sees a service, so `NoService` fails (`n ≥ 8`: task 7209; `n = 6`: no
   task yet).
2. Odd `n`: one leader on the middle column (task 7211); `SevenMixed.Duo` does not cover it.

## Search: evidence, not used by the proof

Own C++ program, **integer arithmetic, no tolerance**.  Followers with the reading rule, leaders on their base columns with free
heights (so more runs than the program has); starts: all places that some leader can see as a final phase, with all old targets
within `1/2`.  All 76 colourings up to reflection, heights on the lattices `1/4` and `1/8`: after at most three rounds one `Ξ` fits
all places and targets, and two followers rest exactly on it.  Control: without the leaders' views this fails for all 76 (lattice
`1/4`).  Not covered: finer heights, leaders off their base columns, services.  The constant `44` is not claimed to be the best one.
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

namespace SevenSeenSix

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (Read Moves ReadAt Key looks_same)
open SevenSeenInside (lev seenBy NoSignal FinalViews NoService read_any final_near final_off one_off not_both stuck same_row
  ne_lead many)

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n}

/-- `g` is a follower that is not extreme: it is not the closest one of the colour of a leader to the base of that leader. -/
def Free (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) : Prop :=
  Inner w.1.n (plc r α c 0 g).1 ∧ ¬ Key r α c b b' l l' g

/-- `g` still goes to the target that it got at time `u`. -/
def Pending (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (u t : ℕ) (g : Fin w.1.n) : Prop :=
  u < t ∧ Moves r α c u g ∧ ∀ v, u < v → v < t → ¬ Moves r α c v g

variable (D : Duo r α c e b b' l l')

include D

/-- Besides any robot there is a follower that is not extreme. -/
theorem free_ne (hn : 6 ≤ w.1.n) (i : Fin w.1.n) : ∃ p, p ≠ i ∧ Free r α c b b' l l' p := by
  obtain ⟨N, hN, hNK⟩ := many D
  obtain ⟨p, hp⟩ : (N.erase i).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.pred_card_le_card_erase (s := N) (a := i)
    omega
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hp
  exact ⟨p, h1, (hNK p).1 h2⟩

/-- Besides any three robots there is a follower. -/
theorem foll_ne (hn : 6 ≤ w.1.n) (i j k : Fin w.1.n) : ∃ p, p ≠ i ∧ p ≠ j ∧ p ≠ k ∧ Inner w.1.n (plc r α c 0 p).1 := by
  by_contra hcon
  push Not at hcon
  have hs : (Finset.univ : Finset (Fin w.1.n)) ⊆ {l, l', i, j, k} := fun p _ => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    obtain ⟨β, hb, hw⟩ := base_of_not_inner (hcon p h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    rcases D.third (t := 0) ⟨hb, hw⟩ with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact h.1 h'
    · exact h.2.1 h'
  have := (Finset.card_le_card hs).trans Finset.card_le_five
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- A pending move of `g` stays within `1/4` of the row of the colour that `g` took for its own. -/
theorem pending_way {u t : ℕ} {g : Fin w.1.n} {a : Fin w.1.m} {Ξ : ℝ} (hg : Inner w.1.n (plc r α c 0 g).1)
    (h : Pending r α c u t g) (R : ReadAt r α c b b' l l' u g Ξ a) :
    |(plc r α c t g).2 + rk (palette w.1.col) a + 1 / 2 - Ξ| ≤ 1 / 4 ∧
      |(tgt r α c t g).2 + rk (palette w.1.col) a + 1 / 2 - Ξ| ≤ 1 / 4 := by
  obtain ⟨j1, j2⟩ := SevenNoSink.after D h.2.1 h.1 h.2.2
  exact ⟨R.way hg j1, R.way hg j2⟩

omit D in
theorem Pending.earlier {u t t' : ℕ} {g : Fin w.1.n} (h : Pending r α c u t g) (h1 : u < t') (h2 : t' ≤ t) :
    Pending r α c u t' g := ⟨h1, h.2.1, fun v k1 k2 => h.2.2 v k1 (by omega)⟩

/-- A free follower that looks on is seen exactly on its row by every other follower that moves. -/
theorem free_exact {u : ℕ} {g p : Fin w.1.n} {a : Fin w.1.m} {Ξ : ℝ} (hg : Inner w.1.n (plc r α c 0 g).1)
    (hp : Free r α c b b' l l' p) (hne : p ≠ g) (R : ReadAt r α c b b' l l' u g Ξ a) : lev w.1.col (plc r α c u) p = Ξ :=
  R.exact hp.1 hne (ne_lead D hg).1 (ne_lead D hg).2 hp.2

omit D in
theorem rk_gap {g : Fin w.1.n} {a : Fin w.1.m} (ha : a ∈ palette w.1.col) (h : a ≠ w.1.col g) :
    1 ≤ |(rk (palette w.1.col) (w.1.col g) : ℝ) - rk (palette w.1.col) a| := by
  have hne : rk (palette w.1.col) (w.1.col g) ≠ rk (palette w.1.col) a := fun h' =>
    h (rk_eq_of_mem (mem_palette w.1.col g) ha h').symm
  have : (1 : ℤ) ≤ |(rk (palette w.1.col) (w.1.col g) : ℤ) - rk (palette w.1.col) a| := Int.one_le_abs (by
    intro h; exact hne (by exact_mod_cast sub_eq_zero.1 h))
  exact_mod_cast this

/-- **No pending move to the row of a wrong colour is seen in a final phase**, if the *Look* was after one epoch.

Take the last such *Look*, of robot `j` at time `u`.  A free `p ≠ j` was exact at time `u`.  It cannot rest since then, so it
has a pending move too, and that of an earlier wrong *Look*.  Two free robots besides `j` cannot both be like this.  So `j` is
free, `p` and `j` differ by exactly `1/4` in the view, and `p` went a full `1/2`.  Then no follower has the colour of the
leaders, nobody is extreme, and there is another free robot. -/
theorem no_wrong (hn : 6 ≤ w.1.n) {s s₁ T t : ℕ} (hB : NoSignal r α c s T) (E : r.Epoch s s₁) (ht : t ≤ T) {β₀ Ξ₀ : ℝ}
    {p₀ : Fin w.1.n} {a₀ : Fin w.1.m} (hp₀ : Leads (plc r α c t) β₀ p₀)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p₀ a₀) Ξ₀) :
    ∀ d u, u + d = t → s₁ ≤ u → ∀ j, Inner w.1.n (plc r α c 0 j).1 → Pending r α c u t j → ∀ Ξ a,
      ReadAt r α c b b' l l' u j Ξ a → a = w.1.col j := by
  have s1 := E.1
  have near₀ : ∀ g, Inner w.1.n (plc r α c 0 g).1 → |lev w.1.col (plc r α c t) g - Ξ₀| ≤ 1 / 4 := fun g hg =>
    final_near hF (D.inner t hg) fun e' => D.inner t hg β₀ hp₀.1 (e' ▸ hp₀.2)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro u hut h1 j hj hP Ξ a R
    by_contra hwr
    have hd := hP.1
    have kj := rk_gap (g := j) R.mem hwr
    have wj := abs_le.1 (pending_way D hj hP R).1
    have nj := abs_le.1 (near₀ j hj)
    -- every free `p ≠ j` has a pending move from an earlier wrong *Look*
    have old : ∀ p, Free r α c b b' l l' p → p ≠ j → ∃ v Ξ' a', s ≤ v ∧ v < u ∧ Pending r α c v t p ∧
        ReadAt r α c b b' l l' v p Ξ' a' ∧ a' ≠ w.1.col p := by
      intro p hp hpj
      have ex := free_exact D hj hp hpj R
      have np := abs_le.1 (near₀ p hp.1)
      rcases SevenNoSink.last_move (r := r) (α := α) (c := c) p (show s ≤ t by omega) with h | ⟨v, k1, k2, k3, k4⟩
      · exfalso
        obtain ⟨a₁, d₁, m1, m2, m3, hl, -⟩ := E.2 p
        have x1 := (stuck D hl (by omega : a₁ < t) fun v h3 h4 => h v (by omega) h4).1
        have x2 := (stuck D hl (by omega : a₁ < u) fun v h3 h4 => h v (by omega) (by omega)).1
        have x3 : lev w.1.col (plc r α c t) p = Ξ := by rw [← ex]; unfold lev; rw [x1, x2]
        rw [x3] at np
        unfold lev at nj
        rcases le_abs.1 kj with h | h <;> linarith [np.1, np.2, nj.1, nj.2, wj.1, wj.2]
      · obtain ⟨Ξ', a', R'⟩ := read_any D hB k1 (by omega) hp.1 k3
        have hw' : a' ≠ w.1.col p := fun h => by
          have := R'.false_colour hp.2
          rw [h, sub_self, abs_zero] at this
          linarith
        refine ⟨v, Ξ', a', k1, ?_, ⟨k2, k3, k4⟩, R', hw'⟩
        rcases Nat.lt_trichotomy v u with h | h | h
        · exact h
        · subst h; exact absurd (looks_same k3.1 hP.2.1.1) hpj
        · exact absurd (ih (t - v) (by omega) v (by omega) (by omega) p hp.1 ⟨k2, k3, k4⟩ Ξ' a' R') hw'
    -- there is only one such robot
    have one : ∀ p q, Free r α c b b' l l' p → Free r α c b b' l l' q → p ≠ j → q ≠ j → p = q := by
      have aux : ∀ p q, Free r α c b b' l l' p → Free r α c b b' l l' q → p ≠ j → q ≠ j → p ≠ q → ∀ v v' Ξ₁ Ξ₂ a₁ a₂,
          v < v' → v' < u → Pending r α c v t p → Pending r α c v' t q → ReadAt r α c b b' l l' v p Ξ₁ a₁ →
          ReadAt r α c b b' l l' v' q Ξ₂ a₂ → a₂ ≠ w.1.col q → False := by
        intro p q hp hq hpj hqj hpq v v' Ξ₁ Ξ₂ a₁ a₂ h2 h3 P1 P2 R1 R2 hw2
        have x1 := free_exact D hj hp hpj R
        have x2 := free_exact D hj hq hqj R
        have x3 := free_exact D hq.1 hp hpq R2
        have y1 := abs_le.1 (pending_way D hp.1 (P1.earlier (by omega : v < u) (by omega)) R1).1
        have y2 := abs_le.1 (pending_way D hp.1 (P1.earlier h2 (by omega)) R1).1
        have y3 := abs_le.1 (pending_way D hq.1 (P2.earlier h3 (by omega)) R2).1
        unfold lev at x1 x2 x3
        rcases le_abs.1 (rk_gap (g := q) R2.mem hw2) with h | h <;> linarith [y1.1, y1.2, y2.1, y2.2, y3.1, y3.2]
      intro p q hp hq hpj hqj
      by_contra hpq
      obtain ⟨v, Ξ₁, a₁, -, h2, P1, R1, w1⟩ := old p hp hpj
      obtain ⟨v', Ξ₂, a₂, -, h2', P2, R2, w2⟩ := old q hq hqj
      rcases Nat.lt_trichotomy v v' with h | h | h
      · exact aux p q hp hq hpj hqj hpq v v' Ξ₁ Ξ₂ a₁ a₂ h h2' P1 P2 R1 R2 w2
      · subst h; exact hpq (looks_same P1.2.1.1 P2.2.1.1)
      · exact aux q p hq hp hqj hpj (Ne.symm hpq) v' v Ξ₂ Ξ₁ a₂ a₁ h h2 P2 P1 R2 R1 w1
    obtain ⟨p, hpj, hp⟩ := free_ne D hn j
    obtain ⟨p', hpp, hp'⟩ := free_ne D hn p
    obtain rfl : p' = j := by
      by_contra h
      exact hpp (one p' p hp' hp h hpj)
    obtain ⟨v, Ξ₁, a₁, k1, k2, P1, R1, w1⟩ := old p hp hpj
    have x1 := free_exact D hj hp hpj R
    have y1 := abs_le.1 (pending_way D hp.1 (P1.earlier (by omega : v < u) (by omega)) R1).1
    have y2 := abs_le.1 (pending_way D hp.1 P1 R1).1
    have np := abs_le.1 (near₀ p hp.1)
    -- `p` went a full `1/2`
    have half : 1 / 2 ≤ |(tgt r α c (v + 1) p).2 - (plc r α c v p).2| := by
      have z1 := (SevenNoSink.after D P1.2.1 (by omega : v < u) fun k h3 h4 => P1.2.2 k h3 (by omega)).1
      have z2 := (SevenNoSink.after D P1.2.1 P1.1 P1.2.2).1
      refine le_trans ?_ (SevenNoSink.uIcc_diff z1 z2)
      rw [le_abs]
      unfold lev at x1 nj np
      rcases one_off D hp₀ hF hp.1 hj hp.2 hp'.2 hpj with h | h <;> unfold lev at h <;>
        rcases le_abs.1 kj with h' | h' <;>
        first
        | (left; linarith [y1.1, y1.2, y2.1, y2.2, wj.1, wj.2, nj.1, nj.2, np.1, np.2])
        | (right; linarith [y1.1, y1.2, y2.1, y2.2, wj.1, wj.2, nj.1, nj.2, np.1, np.2])
    obtain ⟨⟨c1, c2⟩, hcl⟩ := R1.full half
    -- so no follower has the colour of the leaders
    have none : ∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k ≠ a₁ := by
      intro k hk hka
      have hkp : k ≠ p := fun h => w1 (by rw [← hka, h])
      have C := SevenNoSink.cols D
      obtain ⟨g1, g2⟩ := hcl k hk (by rw [Function.update_of_ne hkp]; exact hka)
      have hs := C.sum p k hp.1 hk
      exact hkp (C.inj k p hk hp.1 (C.far k p hk hp.1 (by linarith)))
    obtain ⟨q, q1, q2, -, hq⟩ := foll_ne D hn p p' p'
    refine q1 (one q p ⟨hq, ?_⟩ hp q2 hpj)
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact none q hq (h.symm.trans c1)
    · exact none q hq (h.symm.trans c2)

/-! ## Two views of leaders -/

section views

variable {t : ℕ} {β₀ : ℝ} {p₀ : Fin w.1.n} {a : Fin w.1.m} {Ξ : ℝ} (hp : Leads (plc r α c t) β₀ p₀)
  (h : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p₀ a) Ξ)

include hp

theorem foll_view {g : Fin w.1.n} (hg : Inner w.1.n (plc r α c 0 g).1) : g ≠ p₀ :=
  fun e' => D.inner t hg β₀ hp.1 (e' ▸ hp.2)

include h

/-- The followers that are off their rows in a view of a leader have one colour. -/
theorem off_colour {g g' : Fin w.1.n} (hg : Inner w.1.n (plc r α c 0 g).1) (hg' : Inner w.1.n (plc r α c 0 g').1)
    (o : lev w.1.col (plc r α c t) g ≠ Ξ) (o' : lev w.1.col (plc r α c t) g' ≠ Ξ) : w.1.col g' = w.1.col g :=
  ((h.1 _ (SevenSeenInside.mem_seenBy (foll_view D hp hg)) (D.inner t hg).foll).2
    (by rw [SevenSeenInside.off_lev]; exact sub_ne_zero.2 o)).1 _ (SevenSeenInside.mem_seenBy (foll_view D hp hg'))
    (D.inner t hg').foll (by rw [SevenSeenInside.off_lev]; exact sub_ne_zero.2 o')

/-- Who is off its row is the closest one of its colour to a base, below its row in the own half and above it in the other. -/
theorem off_close {g : Fin w.1.n} (hg : Inner w.1.n (plc r α c 0 g).1) (o : lev w.1.col (plc r α c t) g ≠ Ξ) :
    ∃ β, (β = b ∨ β = b') ∧ (∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g →
      |(plc r α c 0 g).1 - β| ≤ |(plc r α c 0 k).1 - β|) ∧ (Ξ < lev w.1.col (plc r α c t) g → ¬ Own β (plc r α c 0 g).1) := by
  obtain ⟨β, q, hl, -, hcl, hs⟩ := final_off h (D.inner t hg) (foll_view D hp hg) o
  refine ⟨β, (D.third hl).imp And.left And.left, fun k hk e' => ?_, fun hlt => ?_⟩
  · have := hcl k (foll_view D hp hk) (D.inner t hk) e'
    rwa [D.column t hg, D.column t hk] at this
  · rcases hs with ⟨h1, -⟩ | ⟨-, h1⟩
    · linarith
    · rwa [D.column t hg] at h1

/-- **At most two followers are off their rows in a view of a leader.** -/
theorem off_two {x y z : Fin w.1.n} (hx : Inner w.1.n (plc r α c 0 x).1) (hy : Inner w.1.n (plc r α c 0 y).1)
    (hz : Inner w.1.n (plc r α c 0 z).1) (ox : lev w.1.col (plc r α c t) x ≠ Ξ) (oy : lev w.1.col (plc r α c t) y ≠ Ξ)
    (oz : lev w.1.col (plc r α c t) z ≠ Ξ) : x = y ∨ y = z ∨ x = z := by
  have C := SevenNoSink.cols D
  have one : ∀ {g g' β}, Inner w.1.n (plc r α c 0 g).1 → Inner w.1.n (plc r α c 0 g').1 →
      lev w.1.col (plc r α c t) g ≠ Ξ → lev w.1.col (plc r α c t) g' ≠ Ξ → (β = b ∨ β = b') →
      (∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g → |(plc r α c 0 g).1 - β| ≤ |(plc r α c 0 k).1 - β|) →
      (∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g' → |(plc r α c 0 g').1 - β| ≤ |(plc r α c 0 k).1 - β|) →
      g = g' := by
    intro g g' β hg hg' o o' hβ c1 c2
    have hc := off_colour D hp h hg hg' o o'
    have hd := le_antisymm (c1 g' hg' hc) (c2 g hg hc.symm)
    rcases hβ with rfl | rfl
    · exact C.inj g g' hg hg' (C.far g g' hg hg' hd)
    · exact C.inj g g' hg hg' (C.far' g g' hg hg' hd)
  obtain ⟨β₁, e1, c1, -⟩ := off_close D hp h hx ox
  obtain ⟨β₂, e2, c2, -⟩ := off_close D hp h hy oy
  obtain ⟨β₃, e3, c3, -⟩ := off_close D hp h hz oz
  by_cases h12 : β₁ = β₂
  · subst h12; exact .inl (one hx hy ox oy e1 c1 c2)
  by_cases h23 : β₂ = β₃
  · subst h23; exact .inr (.inl (one hy hz oy oz e2 c2 c3))
  by_cases h13 : β₁ = β₃
  · subst h13; exact .inr (.inr (one hx hz ox oz e1 c1 c3))
  exfalso
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> rcases e3 with rfl | rfl <;> simp_all

/-- **At most one follower is above its row in a view of a leader.** -/
theorem above_one {x y : Fin w.1.n} (hx : Inner w.1.n (plc r α c 0 x).1) (hy : Inner w.1.n (plc r α c 0 y).1)
    (ox : Ξ < lev w.1.col (plc r α c t) x) (oy : Ξ < lev w.1.col (plc r α c t) y) : x = y := by
  have C := SevenNoSink.cols D
  obtain ⟨β₁, e1, c1, s1⟩ := off_close D hp h hx ox.ne'
  obtain ⟨β₂, e2, c2, s2⟩ := off_close D hp h hy oy.ne'
  have s1 := s1 ox
  have s2 := s2 oy
  have hc := off_colour D hp h hx hy ox.ne' oy.ne'
  by_cases h12 : β₁ = β₂
  · subst h12
    have hd := le_antisymm (c1 y hy hc) (c2 x hx hc.symm)
    rcases e1 with rfl | rfl
    · exact C.inj x y hx hy (C.far x y hx hy hd)
    · exact C.inj x y hx hy (C.far' x y hx hy hd)
  exfalso
  have k1 := c1 y hy hc
  have hn : (5 : ℝ) ≤ w.1.n := by exact_mod_cast D.n5
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have bd : ∀ {g}, Inner w.1.n (plc r α c 0 g).1 → -half w.1.n ≤ (plc r α c 0 g).1 ∧ (plc r α c 0 g).1 ≤ half w.1.n := fun {g} hg => by
    have h1 : ((e g : ℕ) : ℝ) + 1 ≤ w.1.n := by exact_mod_cast (e g).isLt
    have h2 : (0 : ℝ) ≤ ((e g : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Settle.inner_at D.n5 (D.cells 0) hg]
    constructor <;> linarith
  obtain ⟨x1, x2⟩ := bd hx
  obtain ⟨y1, y2⟩ := bd hy
  have B1 : β₁ = half w.1.n ∨ β₁ = -half w.1.n := by
    rcases e1 with rfl | rfl
    · exact (base_even D.even).1 (D.lead 0).1
    · exact (base_even D.even).1 (D.lead' 0).1
  have B2 : β₂ = half w.1.n ∨ β₂ = -half w.1.n := by
    rcases e2 with rfl | rfl
    · exact (base_even D.even).1 (D.lead 0).1
    · exact (base_even D.even).1 (D.lead' 0).1
  have h0 : 0 < half w.1.n := by rw [hh]; linarith
  unfold Own at s1 s2
  rw [not_le] at s1 s2
  rcases B1 with rfl | rfl <;> rcases B2 with rfl | rfl
  · exact h12 rfl
  · have a1 : (plc r α c 0 x).1 < 0 := by by_contra h'; nlinarith [mul_nonneg (not_lt.1 h') h0.le]
    have a2 : 0 < (plc r α c 0 y).1 := by by_contra h'; nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h')) h0.le]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at k1
    linarith
  · have a1 : 0 < (plc r α c 0 x).1 := by by_contra h'; nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h')) h0.le]
    have a2 : (plc r α c 0 y).1 < 0 := by by_contra h'; nlinarith [mul_nonneg (not_lt.1 h') h0.le]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at k1
    linarith
  · exact h12 rfl

end views

/-- **Two leaders that see the followers at the same places read the same `Ξ`.** -/
theorem views_same (hn : 6 ≤ w.1.n) {t t' : ℕ} {β₁ β₂ Ξ₁ Ξ₂ : ℝ} {p₁ p₂ : Fin w.1.n} {a₁ a₂ : Fin w.1.m}
    (h1 : Leads (plc r α c t) β₁ p₁) (h2 : Leads (plc r α c t') β₂ p₂)
    (F1 : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p₁ a₁) Ξ₁)
    (F2 : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t') p₂ a₂) Ξ₂)
    (hs : ∀ g, Inner w.1.n (plc r α c 0 g).1 → plc r α c t' g = plc r α c t g) : Ξ₁ = Ξ₂ := by
  have key : ∀ {t t' : ℕ} {β₁ β₂ Ξ₁ Ξ₂ : ℝ} {p₁ p₂ : Fin w.1.n} {a₁ a₂ : Fin w.1.m}, Leads (plc r α c t) β₁ p₁ →
      Leads (plc r α c t') β₂ p₂ → InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p₁ a₁) Ξ₁ →
      InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t') p₂ a₂) Ξ₂ →
      (∀ g, Inner w.1.n (plc r α c 0 g).1 → plc r α c t' g = plc r α c t g) → ¬ Ξ₁ < Ξ₂ := by
    intro t t' β₁ β₂ Ξ₁ Ξ₂ p₁ p₂ a₁ a₂ h1 h2 F1 F2 hs hlt
    have lv : ∀ g, Inner w.1.n (plc r α c 0 g).1 → lev w.1.col (plc r α c t') g = lev w.1.col (plc r α c t) g := fun g hg => by
      unfold lev; rw [hs g hg]
    -- four followers
    obtain ⟨g₁, -, -, -, i1⟩ := foll_ne D hn l l l
    obtain ⟨g₂, n1, -, -, i2⟩ := foll_ne D hn g₁ g₁ g₁
    obtain ⟨g₃, n2, n3, -, i3⟩ := foll_ne D hn g₁ g₂ g₂
    obtain ⟨g₄, n4, n5, n6, i4⟩ := foll_ne D hn g₁ g₂ g₃
    have A : ∀ {x y}, Inner w.1.n (plc r α c 0 x).1 → Inner w.1.n (plc r α c 0 y).1 → x ≠ y →
        lev w.1.col (plc r α c t') x = Ξ₂ → lev w.1.col (plc r α c t') y ≠ Ξ₂ := fun hx hy hne ex ey =>
      hne (above_one D h1 F1 hx hy (by rw [← lv _ hx, ex]; exact hlt) (by rw [← lv _ hy, ey]; exact hlt))
    have O : ∀ {x y z}, Inner w.1.n (plc r α c 0 x).1 → Inner w.1.n (plc r α c 0 y).1 → Inner w.1.n (plc r α c 0 z).1 →
        x ≠ y → y ≠ z → x ≠ z → lev w.1.col (plc r α c t') x ≠ Ξ₂ → lev w.1.col (plc r α c t') y ≠ Ξ₂ →
        lev w.1.col (plc r α c t') z = Ξ₂ := fun hx hy hz xy yz xz ox oy => by
      by_contra oz
      rcases off_two D h2 F2 hx hy hz ox oy oz with h | h | h
      · exact xy h
      · exact yz h
      · exact xz h
    by_cases e1 : lev w.1.col (plc r α c t') g₁ = Ξ₂
    · exact A i1 i4 (Ne.symm n4) e1 (O i2 i3 i4 (Ne.symm n3) (Ne.symm n6) (Ne.symm n5) (A i1 i2 (Ne.symm n1) e1)
        (A i1 i3 (Ne.symm n2) e1))
    by_cases e2 : lev w.1.col (plc r α c t') g₂ = Ξ₂
    · exact A i2 i4 (Ne.symm n5) e2 (O i1 i3 i4 (Ne.symm n2) (Ne.symm n6) (Ne.symm n4) e1 (A i2 i3 (Ne.symm n3) e2))
    exact A i3 i4 (Ne.symm n6) (O i1 i2 i3 (Ne.symm n1) (Ne.symm n3) (Ne.symm n2) e1 e2)
      (O i1 i2 i4 (Ne.symm n1) (Ne.symm n5) (Ne.symm n4) e1 e2)
  rcases lt_trichotomy Ξ₁ Ξ₂ with h | h | h
  · exact absurd h (key h1 h2 F1 F2 hs)
  · exact h
  · exact absurd h (key h2 h1 F2 F1 fun g hg => (hs g hg).symm)

/-! ## One `Ξ` -/

/-- **One `Ξ`, even `n ≥ 6`**: a stretch in which no signal is obeyed and all leaders see a final phase, each for some own colour.
After five epochs one `Ξ` fits all places and targets of followers (within `1/4` of the row of the **true** colour) and all
views of leaders, and every follower that is not extreme rests exactly on its row. -/
theorem one_xi_six (hn : 6 ≤ w.1.n) {s s₁ s₂ s₃ s₄ s₅ T : ℕ} (hB : NoSignal r α c s T) (hV : FinalViews r α c s T)
    (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅) (hT : s₅ ≤ T) :
    ∃ Ξ, (∀ t, s₅ ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c t g).1 →
        |lev w.1.col (plc r α c t) g - Ξ| ≤ 1 / 4 ∧ |lev w.1.col (tgt r α c t) g - Ξ| ≤ 1 / 4) ∧
      (∀ t, s₅ ≤ t → t ≤ T → ∀ β p a Ξ', Leads (plc r α c t) β p →
        InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ' → Ξ' = Ξ) ∧
      ∀ g, Inner w.1.n (plc r α c 0 g).1 → ¬ Key r α c b b' l l' g → ∀ t, s₅ ≤ t → t ≤ T →
        tgt r α c t g = plc r α c t g ∧ lev w.1.col (plc r α c t) g = Ξ := by
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have e5 := E₅.1
  -- the view of `l` in the fourth epoch
  obtain ⟨t₀, d₀, h1, h2, h3, hl, -⟩ := E₄.2 l
  obtain ⟨a₀, Ξ₀, hF⟩ := hV t₀ (by omega) (by omega) b l (D.lead t₀) hl
  have near₀ : ∀ g, Inner w.1.n (plc r α c 0 g).1 → |lev w.1.col (plc r α c t₀) g - Ξ₀| ≤ 1 / 4 := fun g hg =>
    final_near hF (D.inner t₀ hg) (ne_lead D hg).1.symm
  have right : ∀ {u g Ξ a}, s₁ ≤ u → Inner w.1.n (plc r α c 0 g).1 → Pending r α c u t₀ g → ReadAt r α c b b' l l' u g Ξ a →
      a = w.1.col g := fun {u g Ξ a} h4 hg hP R =>
    no_wrong D hn hB E₁ (by omega) (D.lead t₀) hF (t₀ - u) u (by have := hP.1; omega) h4 g hg hP Ξ a R
  have wrong : ∀ {u g Ξ a}, Free r α c b b' l l' g → ReadAt r α c b b' l l' u g Ξ a → a ≠ w.1.col g := fun {u g Ξ a} hg R h => by
    have := R.false_colour hg.2
    rw [h, sub_self, abs_zero] at this
    linarith
  -- the free followers do not move from the second epoch to the view
  have calm : ∀ g, Free r α c b b' l l' g → ∀ u, s₁ ≤ u → u < t₀ → ¬ Moves r α c u g := by
    intro g hg
    rcases SevenNoSink.last_move (r := r) (α := α) (c := c) g (show s₁ ≤ t₀ by omega) with h | ⟨u, k1, k2, k3, k4⟩
    · exact h
    · obtain ⟨Ξ, a, R⟩ := read_any D hB (by omega) (by omega) hg.1 k3
      exact absurd (right k1 hg.1 ⟨k2, k3, k4⟩ R) (wrong hg R)
  have froz : ∀ g, Free r α c b b' l l' g → ∀ u, s₂ ≤ u → u ≤ t₀ → plc r α c u g = plc r α c t₀ g ∧
      tgt r α c u g = plc r α c t₀ g := by
    intro g hg u h4 h5
    obtain ⟨a, d, m1, m2, m3, hk, -⟩ := E₂.2 g
    have x1 := stuck D hk (by omega : a < u) fun v h6 h7 => calm g hg v (by omega) (by omega)
    have x2 := stuck D hk (by omega : a < t₀) fun v h6 h7 => calm g hg v (by omega) (by omega)
    exact ⟨x1.1.trans x2.1.symm, x1.2.trans x2.1.symm⟩
  -- one step of a follower
  have two : ∀ {p q}, Free r α c b b' l l' p → Free r α c b b' l l' q → p ≠ q →
      lev w.1.col (plc r α c t₀) p = Ξ₀ ∨ lev w.1.col (plc r α c t₀) q = Ξ₀ := fun hp hq hne =>
    one_off D (D.lead t₀) hF hp.1 hq.1 hp.2 hq.2 hne
  by_cases heq : ∀ p, Free r α c b b' l l' p → lev w.1.col (plc r α c t₀) p = Ξ₀
  · -- all free followers are exactly on their rows
    have inv : ∀ t, t₀ ≤ t → t ≤ T → (∀ g, Inner w.1.n (plc r α c 0 g).1 →
        |lev w.1.col (plc r α c t) g - Ξ₀| ≤ 1 / 4 ∧ |lev w.1.col (tgt r α c t) g - Ξ₀| ≤ 1 / 4) ∧
        ∀ g, Free r α c b b' l l' g → tgt r α c t g = plc r α c t g ∧ lev w.1.col (plc r α c t) g = Ξ₀ := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        refine fun _ => ⟨fun g hg => ⟨near₀ g hg, ?_⟩, fun g hg => ⟨(froz g hg t₀ (by omega) le_rfl).2, heq g hg⟩⟩
        rcases SevenNoSink.last_move (r := r) (α := α) (c := c) g (show s₂ ≤ t₀ by omega) with h | ⟨u, k1, k2, k3, k4⟩
        · obtain ⟨a, d, m1, m2, m3, hk, -⟩ := E₃.2 g
          obtain ⟨j1, j2⟩ := stuck D hk (by omega : a < t₀) fun v h6 h7 => h v (by omega) h7
          have : lev w.1.col (tgt r α c t₀) g = lev w.1.col (plc r α c t₀) g := by unfold lev; rw [j1, j2]
          rw [this]; exact near₀ g hg
        · obtain ⟨Ξ, a, R⟩ := read_any D hB (by omega) (by omega) hg k3
          obtain rfl := right (by omega) hg ⟨k2, k3, k4⟩ R
          obtain ⟨p, hpg, hp⟩ := free_ne D hn g
          have x1 := free_exact D hg hp hpg R
          have x2 : lev w.1.col (plc r α c u) p = Ξ₀ := by
            rw [← heq p hp]; unfold lev; rw [(froz p hp u k1 k2.le).1]
          obtain rfl : Ξ = Ξ₀ := x1.symm.trans x2
          exact (pending_way D hg ⟨k2, k3, k4⟩ R).2
      | succ t ht ih =>
        intro hT'
        obtain ⟨i1, i2⟩ := ih (by omega)
        have step : ∀ g, Inner w.1.n (plc r α c 0 g).1 → Moves r α c t g → ∃ a, ReadAt r α c b b' l l' t g Ξ₀ a ∧ a = w.1.col g := by
          intro g hg hm
          obtain ⟨Ξ, a, R⟩ := read_any D hB (by omega) (by omega) hg hm
          obtain ⟨p, hpg, hp⟩ := free_ne D hn g
          obtain rfl : Ξ = Ξ₀ := (free_exact D hg hp hpg R).symm.trans (i2 p hp).2
          exact ⟨a, R, rk_eq_of_mem R.mem (mem_palette w.1.col g) (same_row (R.way hg Set.left_mem_uIcc) (i1 g hg).1)⟩
        refine ⟨fun g hg => ?_, fun g hg => ?_⟩
        · obtain ⟨j1, j2⟩ := i1 g hg
          rcases D.one t g with ⟨β, b0, b1, x1, x2⟩ | hk
          · refine ⟨?_, by unfold lev; rw [x2]; exact j2⟩
            have x3 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [x1]; rfl
            unfold lev at j1 j2 ⊢
            rw [x3]
            obtain ⟨j1, j1'⟩ := abs_le.1 j1
            obtain ⟨j2, j2'⟩ := abs_le.1 j2
            rw [abs_le]
            constructor <;> nlinarith
          · have hk : r.Looks t g := hk.1
            rw [(D.look hk).2.1]
            refine ⟨j1, ?_⟩
            by_cases hm : Moves r α c t g
            · obtain ⟨a, R, rfl⟩ := step g hg hm
              exact R.way hg Set.right_mem_uIcc
            · have : tgt r α c (t + 1) g = plc r α c t g := by
                by_contra h'; exact hm ⟨hk, h'⟩
              unfold lev at j1 ⊢
              rw [this]; exact j1
        · obtain ⟨j1, j2⟩ := i2 g hg
          rcases D.one t g with ⟨β, b0, b1, x1, x2⟩ | hk
          · have x3 : plc r α c (t + 1) g = plc r α c t g := by rw [x1, j1, SevenSeenInside.way_rest]
            exact ⟨by rw [x2, x3, j1], by unfold lev at j2 ⊢; rw [x3]; exact j2⟩
          · have hk : r.Looks t g := hk.1
            have x3 := (D.look hk).2.1
            have : tgt r α c (t + 1) g = plc r α c t g := by
              by_contra h'
              obtain ⟨a, R, ha⟩ := step g hg.1 ⟨hk, h'⟩
              exact wrong hg R ha
            rw [this, x3]; exact ⟨rfl, j2⟩
    refine ⟨Ξ₀, fun t h4 h5 g hg => (inv t (by omega) h5).1 g (D.inner 0 hg), fun t h4 h5 β p a Ξ' hp h => ?_,
      fun g hg hk t h4 h5 => (inv t (by omega) h5).2 g ⟨hg, hk⟩⟩
    obtain ⟨p₁, -, hp₁⟩ := free_ne D hn l
    obtain ⟨p₂, hne, hp₂⟩ := free_ne D hn p₁
    rcases one_off D hp h hp₁.1 hp₂.1 hp₁.2 hp₂.2 (Ne.symm hne) with h' | h'
    · exact h'.symm.trans ((inv t (by omega) h5).2 p₁ hp₁).2
    · exact h'.symm.trans ((inv t (by omega) h5).2 p₂ hp₂).2
  · -- two free followers do not fit: nobody moves, and the two leaders contradict each other
    exfalso
    push Not at heq
    obtain ⟨p, hp, op⟩ := heq
    have oth : ∀ {q}, Free r α c b b' l l' q → q ≠ p → lev w.1.col (plc r α c t₀) q = Ξ₀ := fun hq hne =>
      (two hq hp hne).resolve_right op
    have none : ∀ {u g}, s₂ ≤ u → u < T → Inner w.1.n (plc r α c 0 g).1 → (∀ q, Free r α c b b' l l' q → plc r α c u q = plc r α c t₀ q) →
        (Free r α c b b' l l' g → t₀ ≤ u) → ¬ Moves r α c u g := by
      intro u g h4 h5 hg hq hu hm
      obtain ⟨Ξ, a, R⟩ := read_any D hB (by omega) h5 hg hm
      have ex : ∀ q, Free r α c b b' l l' q → q ≠ g → lev w.1.col (plc r α c t₀) q = Ξ := fun q hqf hne => by
        rw [← free_exact D hg hqf hne R]; unfold lev; rw [hq q hqf]
      by_cases hfg : Free r α c b b' l l' g
      · obtain ⟨q, hqg, hqf⟩ := free_ne D hn g
        have x1 := ex q hqf hqg
        have x2 := abs_le.1 (near₀ g hg)
        have x3 := abs_le.1 (near₀ q hqf.1)
        have x4 := abs_le.1 (R.way hg Set.left_mem_uIcc)
        rw [hq g hfg] at x4
        have x5 := two hfg hqf (Ne.symm hqg)
        unfold lev at x1 x2 x3 x5
        rcases le_abs.1 (R.false_colour hfg.2) with h | h <;> rcases x5 with x5 | x5 <;> linarith [x2.1, x2.2, x3.1, x3.2, x4.1, x4.2]
      · obtain ⟨q, hqp, hqf⟩ := free_ne D hn p
        have x1 := ex q hqf fun h => hfg (h ▸ hqf)
        have x2 := ex p hp fun h => hfg (h ▸ hp)
        exact op (x2.trans (x1.symm.trans (oth hqf hqp)))
    have rest₀ : ∀ g, Inner w.1.n (plc r α c 0 g).1 → tgt r α c t₀ g = plc r α c t₀ g := by
      intro g hg
      by_cases hfg : Free r α c b b' l l' g
      · exact (froz g hfg t₀ (by omega) le_rfl).2
      obtain ⟨a, d, m1, m2, m3, hk, -⟩ := E₃.2 g
      obtain ⟨j1, j2⟩ := stuck D hk (by omega : a < t₀) fun v h6 h7 =>
        none (by omega) (by omega) hg (fun q hq => (froz q hq v (by omega) h7.le).1) fun h => absurd h hfg
      rw [j1, j2]
    have still : ∀ t, t₀ ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c 0 g).1 → plc r α c t g = plc r α c t₀ g ∧
        tgt r α c t g = plc r α c t₀ g := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ g hg => ⟨rfl, rest₀ g hg⟩
      | succ t ht ih =>
        intro hT' g hg
        have i := ih (by omega)
        rcases D.one t g with ⟨β, b0, b1, x1, x2⟩ | hk
        · rw [x1, x2, (i g hg).1, (i g hg).2, SevenSeenInside.way_rest]; exact ⟨rfl, rfl⟩
        · have hk : r.Looks t g := hk.1
          have : tgt r α c (t + 1) g = plc r α c t g := by
            by_contra h'
            exact none (by omega) (by omega) hg (fun q hq => (i q hq.1).1) (fun _ => ht) ⟨hk, h'⟩
          rw [this, (D.look hk).2.1]; exact ⟨(i g hg).1, (i g hg).1⟩
    -- the view of `l'` in the fifth epoch
    obtain ⟨t₁, d₁, m1, m2, m3, hl', -⟩ := E₅.2 l'
    obtain ⟨a₁, Ξ₁, hF₁⟩ := hV t₁ (by omega) (by omega) b' l' (D.lead' t₁) hl'
    have same := fun g hg => (still t₁ (by omega) (by omega) g hg).1
    obtain rfl := views_same D hn (D.lead t₀) (D.lead' t₁) hF hF₁ same
    exact op (not_both D hF hF₁ hp.1 hp.2 (same p hp.1))

end runs

/-- **`SevenSeen.InsideEnds` for even `n ≥ 6` and stretches in which no leader sees a service**: `44 · size` epochs contain a
time at which the start is over.  The hypotheses after the epochs are those of `InsideEnds` and `NoService`.  New against
`SevenSeenOver.over_of_noService` is `n = 6`, two followers in each half. -/
theorem over_of_noService_six : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 6 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    NoService r α c s T → ∃ u ≤ T, Over r α c u := by
  refine ⟨44, fun δ hδ w hn ho h2 r hr α c hF s T hE ⟨hS, hI⟩ hN => ?_⟩
  obtain ⟨e, b, b', l, l', C⟩ := SevenSeenOver.calm_of hδ hr hn ho h2 hF hS hI hN
  have hs := SevenSeenOver.size_steps hδ hr (by omega) h2 (C.duo.stay 0).1 hF
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨v, E₁, E₂⟩ := epochs_add (SevenStartEnds.size δ w.1) (b := 43) (epochs_fewer hE (by omega))
  obtain ⟨v', E₂, E₃⟩ := epochs_add 5 (b := 38) E₂
  have h3 := epochs_le E₃
  have hv := epochs_le E₂
  have A := C.arrives hs E₁
  have A' := C.symm.arrives hs E₁
  have hB : NoSignal r α c v T := fun t h1 h2 g _ _ β p hp => by
    rcases C.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (A t h1 h2.le).1
    · exact (A' t h1 h2.le).1
  have hV : FinalViews r α c v T := fun t h1 h2 β p hp hl => by
    obtain ⟨a, -, Ξ, hI⟩ := C.view t ((epochs_le E₁).trans h1) h2 β p hp hl
    exact ⟨a, Ξ, hI⟩
  obtain ⟨t₁, F₁, t₂, F₂, t₃, F₃, t₄, F₄, t₅, F₅, h5⟩ := E₂
  have h5 : t₅ ≤ v' := h5
  obtain ⟨Ξ, hnear, hview, hrest⟩ := one_xi_six C.duo hn hB hV F₁ F₂ F₃ F₄ F₅ (h5.trans h3)
  exact (C.stage_of (Ξ := Ξ) (epochs_le E₁) hv A A' fun _ _ => ⟨fun t h1 h2 => hnear t (h5.trans h1) h2,
    fun t h1 h2 => hview t (h5.trans h1) h2, fun g hg hk t h1 h2 => hrest g hg hk t (h5.trans h1) h2⟩).ends E₃ le_rfl

end SevenSeenSix

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
