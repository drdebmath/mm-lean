module

public import MobilityMatters.Survey.Separation.Async.SevenColumnHeight

@[expose] public section

/-!
# Seventh revision for `separation/async`: the common height and views of the final phase (odd `n ≥ 7`)

Hub task 7243, continues task 7232.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

`SevenColumnHeight` proves the common height only while no robot *could* have a view of the final phase (`FinX`, in its hypothesis
`Open`).  Here one event is followed without this hypothesis, and `Open` is replaced by a weaker one.  Heights are in units of the
spacing; the right row of a follower under `Z` is `rowOf col Z f`.

**The answer for one event.**  From the invariant, with no complete break, one event gives no follower at distance 2 or more a target
more than `1/4` below its right row.  An obeyed signal gives none below the right row, whatever own colour the view is sound for.  Only
the last signal costs `1/4`, and this loss is reached at the ordinary end of a service.  So "not below the right row" does not hold
beyond the first last signal, and a loss of `1/4` is needed there.

A **last view** (`LastView`) is a view of the final phase while the leader is exactly on the middle column.  `Quiet` says: no complete
break, and no robot gets a **new** target by a look in a last view.  `Dropped`, `Quiet` and, in `first_last_view`, "no complete break at
time `t`" are **hypotheses about the run**, not proved.

| source | Lean | status |
|---|---|---|
| ours: with the leader off the middle column a view of the final phase is also one of a service | `SevenHeightFinal.sound_snd` | PROVED for odd `n ≥ 7` |
| ours: what a *Look* of the leader gives | `SevenHeightFinal.lead_event` | PROVED (no complete break, the leader has no last view) |
| ours, on p. 188, LAST SIGNAL: a reply in the final phase is at most `1/4` away, for every own colour | `SevenHeightFinal.reply_quarter` | PROVED for odd `n` |
| ours: what a *Look* of a follower gives: it stays, is called in a view of a service, or has a last view and moves by at most `1/4` | `SevenHeightFinal.foll_event` | PROVED (no complete break) |
| ours: one event keeps the invariant, or one robot got a new target in a last view | `SevenHeightFinal.evt_step` | PROVED (no complete break) |
| p. 188, LAST SIGNAL, in our program: the nearest follower of the leader's colour goes `1/4` below its row | `SevenHeightFinal.last_signal` | PROVED for odd `n ≥ 7`, from the end of a service |
| ours: the loss of `1/4` is reached by one literal event from a state with the invariant | `SevenHeightFinal.quarter_reached`; `seven_reached` (`n = 7`, distance 2) | PROVED for the stated states; that a run reaches them is seen in the search only |
| ours: `heights`, `count`, `far_call_fixes` of `SevenColumnHeight` with `Quiet` for `Open` | `SevenHeightFinal.heights`, `count`, `far_call_fixes` | PROVED for odd `n ≥ 7` (from `Dropped`, while `Quiet`) |
| ours: `Open` implies `Quiet` | `SevenHeightFinal.quiet_of_open` | PROVED |
| ours: one event after a quiet time the common height holds with a loss of at most `1/4` | `SevenHeightFinal.first_last_view` | PROVED for odd `n ≥ 7` (from `Dropped`, `Quiet` up to `t`, no complete break at `t`) |
| ours: the common height with a loss of `1/4` at all later times, while no break is complete | none | NOT STATED, open; no counterexample found |

## The proof

* **Leader off the middle column.**  In the final phase it can only be on its way home: then all followers in the view are on their rows
  and it is on a ray.  That is what a view of a service says, so all lemmas of `SevenColumnHeight` for the signals apply.
* **Leader on the middle column.**  No signal can be obeyed.  A follower moves only if it finds a reading.  For odd `n` all calls go
  down, so it is `0` to `1/4` below the row of the colour it takes for its own; it goes to this row or to `1/4` below it.
* A target below its place is thus at most `1/4` lower, and the place was not below the right row.

`serve_snd`, `lead_sees`, `lead_event`, `foll_event` and `evt_step` follow the proofs of `SevenColumnHeight` line by line where nothing
changes; they are stated again because the hypothesis there is about all robots at once and that file is not edited.

## The search that came first

Random walks with the literal rules in exact arithmetic (integer vectors over a cyclotomic basis; no tolerance): `n = 7` with two and
three colours, `n = 9` with two; about 14 CPU-minutes.  They are random, so not complete; a walk ends at a complete break.  They start from
idle level rows, from dropped rows with old targets, and from planted states in the middle of a service.

* **Reached from an idle level row**, `n = 7`, two colours: the ordinary service ends and the last signal of a follower at distance 2
  costs exactly `1/4`.  No walk lost more.  Before a last view with a new target the loss was `0`.
* **An early last view**, one directed run for `n = 63`, two colours, from a dropped row: homecoming with one near call pending, the called
  follower stops `5/4` below the others, and the leader gets a new target `1` below them.  For `n = 7` the state after such a homecoming was
  only planted.
* **Control**: with the clause for `3/4` removed from the break the wrong call of a follower at distance 2 is found, for two and for three
  colours (`n = 7`).  A first version without stops on the rays missed it; all cases above were run again with these stops.  The fault of task
  7160 is one for even `n`; the run for `n = 63` has its mechanism.

The theorems do not use the search.

## What is left (a flat list)

1. The height with a loss of `1/4` for ever, while no break is complete.  It needs an invariant for the time after the first last view.
2. In it, the leader on the middle column **below `Z`**, on its way to its row, with a target next to the middle still pending: when the
   view breaks, the leader goes out sideways at its height and passes one signal point.  By hand only the follower that spoils the view can
   be called there, and it is next to the middle.
3. In it, the first phase after an early last view: by hand there are then only two colours, and all but one follower are on one height.
4. `SevenColumnHeight.no_return` is not done here with `Quiet`: a leader on `(0, Z)` can have a last view without a new target.
5. Whether a follower can get a target above `Z`: `first_last_view` says at most `Z + 1/4`.  The search did not measure this; it saw targets
   up to `1/4` above all followers, and no follower above the dropped row.
6. Everything that `SevenColumnHeight` leaves open: no epochs are counted, `n = 5`, even `n`.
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

namespace SevenHeightFinal

open Settle (Cells same_lead inner_at inner_or lead_one lead_ex lead_iff)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd unit_event)
open SevenRow (offs_mid)
open SevenRowRest (leader_breaks image_places Dropped)
open SevenSideEnds (foll_of onCol_of own_zero team_near)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View foll_look view_lead)
open SevenColumnHeight
open Six.Service (InOrder)

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g : Fin n} {col : Fin n → Fin m} {Ξ ρ Z q : ℝ}

/-! ## Views of the final phase -/

/-- **The robot `i` has a view of the final phase while the leader is on its base column**: as a leader it sees places of the final
phase, with some own colour; as a follower its gate is open and it finds, with some own colour, a reading of the final phase. -/
def LastView (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  (∀ b l, Leads x b l → (x l).1 = b) ∧
    ((¬ Inner n (x i).1 ∧ ∃ v S Ξ, View col x i v S ∧ InFinal n (palette col) S Ξ) ∨
      (Inner n (x i).1 ∧ ∃ Q, Sight (lower (x i).2 x) col i Q ∧ Gate n (palette col) Q (x i).1 ∧
        ∃ c ∈ palette col, ∃ Ξ, Reading n (palette col) (insert (((x i).1, 0), c) (tidy n Q)) Ξ))

/-- Such a view is one of `SevenColumnHeight.FinX`. -/
theorem LastView.finX (h : LastView col x i) : FinX col x := by
  obtain ⟨h0, ⟨-, v, S, Ξ, hV, hF⟩ | ⟨hi, Q, hQ, hG, c, hc, Ξ, hR⟩⟩ := h
  · exact .inl ⟨i, v, S, Ξ, hV, hF⟩
  · exact .inr ⟨h0, i, Q, hi, hQ, hG, c, hc, Ξ, hR⟩

theorem home_of (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h0 : (x l).1 = 0) : ∀ b l, Leads x b l → (x l).1 = b :=
  fun b l' hl' => by
    obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one hn hc hl' hl]; exact h0

/-- Good followers and a leader on a ray, or on the base, are a sound view of a service. -/
theorem serve_snd (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l) {w : ℝ} {S : GridView m}
    (hV : View col x i w S) (near : Near (x l).1 0) {v : Option (Team' l)} (hv : ∀ f : Team' l, some f ≠ v → f.1 ≠ i)
    (hgood : ∀ q ∈ S, Foll n q.1.1 → Good (palette col) Ξ q ∨ Descends n (palette col) S Ξ q)
    (hr : ∀ b, Base n b → ∀ p ∈ S, Wide p.1.1 b → Reach n (palette col) S b Ξ p.1) :
    (geo ho hn col hle).Snd (fun f => (x f.1).2) (x l) v (Ξ + w) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨cl, hcl, -⟩ := hV.all l
  have inn : ∀ f : Team' l, Inner n (x f.1).1 := fun f => (inner_ne ho h5 hc hl).2 f.2
  have one : ∀ j, Wide (x j).1 0 → j = l := fun j hj => lead_one h5 hc ⟨hb, hj⟩ hl
  refine ⟨fun f => ?_, ?_⟩
  · obtain ⟨c, hcS, hcc⟩ := hV.all f.1
    have hk : 1 ≤ rk (palette col) c ∧ rk (palette col) c ≤ (palette col).card := ⟨rk_pos (hV.pal _ hcS), rk_le _ _⟩
    refine ⟨rk (palette col) c, hk, fun h => by rw [hcc (inn f) (hv f h)]; rfl, ?_⟩
    show (x f.1).2 = _ ∨ (x f.1).2 = _ ∨ _ < (x f.1).2 ∧ (x f.1).2 < _ ∧ _
    rcases hgood _ hcS (foll_of (inn f)) with (h | h) | ⟨b, hb', -, ⟨d1, d2⟩, l', hl', hw', h⟩
    · have h : (x f.1).2 - w = Ξ := h
      exact .inl (by linarith)
    · have h : (x f.1).2 - w = Ξ - ((rk (palette col) c : ℕ) + 1 / 2) := h
      exact .inr (.inl (by show _ = Ξ + w - _; linarith))
    · obtain rfl := (base_odd ho).1 hb'
      obtain ⟨j, hj, -⟩ := hV.back l' hl'
      rw [hj] at hw' h
      obtain rfl := one j hw'
      have d1 : Ξ - ((rk (palette col) c : ℕ) + 1 / 2) < (x f.1).2 - w := d1
      have d2 : (x f.1).2 - w < Ξ := d2
      refine .inr (.inr ⟨by show Ξ + w - _ < _; linarith, by linarith, (sig_iff ho hn col hle hc f (inn f) hk.1 hk.2).1 ?_⟩)
      have h : ((x j).1, (x j).2 - w) = sig n (palette col).card 0 Ξ (x f.1).1 (rk (palette col) c) := h
      rw [SevenSideEnds.sig_up, ← h]
      exact Prod.ext rfl (by simp)
  · rcases hr 0 hb _ hcl hl.2 with h0 | ⟨p, hp, hf, -, ⟨s, s0, s1, e1, e2⟩, hclear⟩
    · obtain ⟨f, -, -⟩ := (geo ho hn col hle).ex 1 (.inl rfl) 1 (.inl rfl)
      have a : (x l).1 = 0 := congrArg Prod.fst h0
      have a' : (x l).2 - w = Ξ := congrArg Prod.snd h0
      exact ⟨f, _, 0, (geo ho hn col hle).rank f, fun _ => rfl, ⟨le_rfl, zero_le_one⟩, ⟨by rw [a, zero_mul], by linarith⟩,
        fun h => absurd h (lt_irrefl _)⟩
    · obtain ⟨j, hpj, hcj⟩ := hV.back p hp
      have hj : Inner n (x j).1 := (inner_or h5 hc j).resolve_right (by
        rintro ⟨b, h⟩
        obtain rfl := (base_odd ho).1 h.1
        refine hf 0 hb ?_
        rw [hpj, one j h.2]; exact near)
      have hjl := (inner_ne ho h5 hc hl).1 hj
      have hk : 1 ≤ rk (palette col) p.2 ∧ rk (palette col) p.2 ≤ (palette col).card := ⟨rk_pos (hV.pal _ hp), rk_le _ _⟩
      have hsig : sigOf n (palette col) 0 Ξ p = sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) p.2) := by unfold sigOf; rw [hpj]
      rw [hsig] at e1 e2
      refine ⟨⟨j, hjl⟩, rk (palette col) p.2, s, hk, fun h => by rw [hcj hj (hv ⟨j, hjl⟩ h)]; rfl, ⟨s0, s1⟩,
        (ray_iff ho hn col hle hc ⟨j, hjl⟩ hj hk.1 hk.2).1 ?_, fun _ g hg hgv => ?_⟩
      · have e1 : (x l).1 - 0 = _ := e1
        have e2 : (x l).2 - w - Ξ = _ := e2
        rw [SevenSideEnds.sig_up]
        refine Prod.ext ?_ ?_
        · show (x l).1 = 0 + s * _; linarith
        · show (x l).2 = Ξ + w + s * (_ + w - (Ξ + w)); linarith
      · obtain ⟨c, hcS, hcc⟩ := hV.all g.1
        have hg : |place e g.1| < |place e j| := hg
        have h := hclear _ hcS (foll_of (inn g)) (own_zero _) (by
          rw [hpj, sub_zero, sub_zero, inner_at h5 hc hj]; show |(x g.1).1| < _; rw [inner_at h5 hc (inn g)]; exact hg)
        have h : (x g.1).2 - w = Ξ - ((rk (palette col) c : ℕ) + 1 / 2) := h
        rw [hcc (inn g) (hv g hgv)] at h
        show (x g.1).2 = Ξ + w - ((rk (palette col) (col g.1) : ℕ) + 1 / 2); linarith

/-- **What a sound view says**, if the leader is off the middle column or the view is not one of the final phase.  Off the middle
column a view of the final phase is also one of a service: all followers are on their rows and the leader is on a ray. -/
theorem sound_snd (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    {w : ℝ} {S : GridView m} (hV : View col x i w S) (hS : Sound n (palette col) S)
    (hF : (x l).1 = 0 → ¬ ∃ Ξ, InFinal n (palette col) S Ξ) {v : Option (Team' l)} (hv : ∀ f : Team' l, some f ≠ v → f.1 ≠ i) :
    Near (x l).1 0 ∧ ∃ Ξ, (geo ho hn col hle).Snd (fun f => (x f.1).2) (x l) v Ξ := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨hnear, Ξ, hs⟩ := hS
  obtain ⟨cl, hcl, -⟩ := hV.all l
  have near : Near (x l).1 0 := (hnear 0 hb _ hcl hl.2).1
  refine ⟨near, Ξ + w, ?_⟩
  rcases hs with ⟨-, hgood, hr⟩ | ⟨h1, h2⟩
  · exact serve_snd ho hn hle hc hl hV near hv hgood hr
  · have h0 : (x l).1 ≠ 0 := fun h => hF h ⟨Ξ, h1, h2⟩
    have key : ∀ b, Base n b → ∀ p ∈ S, Wide p.1.1 b → (∀ q ∈ S, Foll n q.1.1 → Right (palette col) Ξ q) ∧ Reach n (palette col) S b Ξ p.1 := by
      intro b hb' p hp hw
      obtain rfl := (base_odd ho).1 hb'
      obtain ⟨j, hj, -⟩ := hV.back p hp
      have hpl : p.1.1 = (x l).1 := by
        rw [hj] at hw ⊢
        rw [lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl]
      have h0 : p.1.1 ≠ 0 := by rw [hpl]; exact h0
      rcases h2 0 hb p hp hw with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, h' | ⟨-, h', -⟩⟩
      · exact absurd h h0
      · exact absurd (congrArg Prod.fst h) h0
      · exact absurd h h0
      · exact ⟨h, h'⟩
      · exact absurd h' h0
    exact serve_snd ho hn hle hc hl hV near hv (fun q hq hf => .inl (.inr ((key 0 hb _ hcl hl.2).1 q hq hf))) fun b hb p hp hw => (key b hb p hp hw).2

/-! ## The looks -/

/-- **The new target of the leader after a sound view**: on a ray, unless it is on the middle column with a view of the final phase. -/
theorem lead_sees (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hF : ¬ LastView col x l) {c : Fin m} (hcK : c ∈ palette col)
    (hS : Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then c else col j)))
    {σ q : ℝ} {Q : GridView m} {t : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 t) (hT : SevenOver.Toward q (x l) (y' l) t) :
    ∃ Ξ, (geo ho hn col hle).Sees (fun f => (x f.1).2) (x l) (y' l) Ξ := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ f : Team' l, Inner n (x f.1).1 := fun f => (inner_ne ho h5 hc hl).2 f.2
  have hli : ¬ Inner n (x l).1 := fun h => h 0 hb hl.2
  have hF' : (x l).1 = 0 → ∀ v S Ξ, View col x l v S → ¬ InFinal n (palette col) S Ξ := fun h0 v S Ξ hV hI =>
    hF ⟨home_of ho h5 hc hl h0, .inl ⟨hli, v, S, Ξ, hV, hI⟩⟩
  obtain ⟨hN, Ξ, hSn⟩ := sound_snd ho hn hle hc hl (view_lead x l hcK) hS (fun h0 ⟨Ξ, h⟩ => hF' h0 _ _ Ξ (view_lead x l hcK) h)
    (v := none) fun f _ => f.2
  have hV : ∀ f : Team' l, (x f.1).2 = Ξ ∨ (x f.1).2 = (geo ho hn col hle).ro Ξ f ∨ (geo ho hn col hle).ro Ξ f < (x f.1).2 ∧ (x f.1).2 < Ξ ∧
      (geo ho hn col hle).Ray (x l) Ξ f ((geo ho hn col hle).r f) 1 := fun f => by
    obtain ⟨k, -, h1, h⟩ := hSn.valid f
    obtain rfl := h1 (by simp)
    exact h
  have hfit : (geo ho hn col hle).Fit (fun f => (x f.1).2) (x l) Ξ := by
    obtain ⟨f, k, s, -, h1, hs, hr, h⟩ := hSn.ray
    obtain rfl := h1 (by simp)
    exact ⟨hV, f, s, hs, hr, fun h0 g hg => h h0 g hg (by simp)⟩
  have hI := (order_fit ho hn hle hc h2 htw hl hfit).2
  have hTm := team_near h5 ho hc h2 htw hl hN
  have inn' : ∀ f, Foll n (x f).1 → f ≠ l := fun f hf e' => hf 0 hb (by rw [e']; exact hN)
  obtain ⟨β, b0, b1, hz, -⟩ := hT
  have hI' := Six.Service.inOrder_shift (x l).2 hI
  have hTm' := Six.Service.team_shift hTm (x l).2
  have h0 : (lower (x l).2 x l).2 = 0 := sub_self _
  have hs' := (look_six (σ := σ) hTm' hI' hQ h0).1 hs
  have hO := Six.Service.inOrder_look (y' := Function.update (lower (x l).2 x) l (partWay (lower (x l).2 x l) t β)) hTm' hI' hQ h0 hs' rfl
    b0 b1 (Function.update_self ..) (fun j hj => Function.update_of_ne hj ..)
  -- a follower whose ray holds the place and the target
  have tail : ∀ f (hf : Foll n (x f).1) (u u' : ℝ), 0 ≤ u → u ≤ 1 → 0 ≤ u' → u' ≤ 1 →
      lower (x l).2 x l = onWay 0 (Ξ - (x l).2) (signalFor col (lower (x l).2 x) 0 (Ξ - (x l).2) f) u →
      Function.update (lower (x l).2 x) l (partWay (lower (x l).2 x l) t β) l =
        onWay 0 (Ξ - (x l).2) (signalFor col (lower (x l).2 x) 0 (Ξ - (x l).2) f) u' →
      (u < u' → (x f).2 ≠ rowOf col Ξ f) → (u' < u → (x f).2 = rowOf col Ξ f) →
      (0 < u ∨ 0 < u' → ∀ g : Team' l, |place e g.1| < |place e f| → (x g.1).2 = rowOf col Ξ g.1) →
      ∃ Ξ, (geo ho hn col hle).Sees (fun f => (x f.1).2) (x l) (y' l) Ξ := by
    intro f hf u u' u0 u1 u0' u1' ex ey hout hin clear
    have hfl := inn' f hf
    have rf := (geo ho hn col hle).rank ⟨f, hfl⟩
    rw [Six.Service.way_lower] at ex ey
    have ex := Six.Service.lower_inj (v := (x l).2) (z := x l) ex
    have ey : y' l = onWay 0 Ξ (signalFor col x 0 Ξ f) u' := by
      refine Six.Service.lower_inj (v := (x l).2) ?_
      rw [← ey, Function.update_self, hz]
      unfold partWay lower
      exact Prod.ext rfl (by simp only; ring)
    exact ⟨Ξ, hV, ⟨f, hfl⟩, u, u', ⟨u0, u1⟩, ⟨u0', u1'⟩, (ray_iff ho hn col hle hc ⟨f, hfl⟩ (inn ⟨f, hfl⟩) rf.1 rf.2).1 ex,
      (ray_iff ho hn col hle hc ⟨f, hfl⟩ (inn ⟨f, hfl⟩) rf.1 rf.2).1 ey, hout, hin, clear⟩
  have down : ∀ g, (lower (x l).2 x g).2 = rowOf col (Ξ - (x l).2) g → (x g).2 = rowOf col Ξ g := fun g h => by
    rw [rowOf_shift] at h
    have h : (x g).2 - (x l).2 = _ := h
    linarith
  rcases hO.1 with ⟨hSv, hOr⟩ | hFi
  · obtain ⟨f, hf, -, u, u', u0, u1, u0', u1', ex, ey, hout, hin⟩ := hSv.lead 0 l hl
    have hfl := inn' f hf
    refine tail f hf u u' u0 u1 u0' u1' ex ey (fun h h' => hout h ?_) (fun h => down f (hin h)) fun h g hg => ?_
    · rw [rowOf_shift, ← h']; rfl
    · have hC : Clear col (lower (x l).2 x) 0 (Ξ - (x l).2) f := by
        obtain ⟨o1, o2⟩ := hOr 0 l hl
        rcases h with h | h
        · exact o1 f hf (own_zero _) u h u1 ex
        · exact o2 f hf (own_zero _) u' h u1' ey
      refine down g.1 (hC g.1 (foll_of (inn g)) (own_zero _) ?_)
      rw [sub_zero, sub_zero]; show |(x g.1).1| < |(x f).1|
      rw [inner_at h5 hc (inn g), inner_at h5 hc (inn ⟨f, hfl⟩)]; exact hg
  · by_cases l0 : (x l).1 = 0
    · refine absurd (inFinal_of hFi hO.2) (hF' l0 (x l).2 (Finset.univ.image fun j => (lower (x l).2 x j, col j)) (Ξ - (x l).2)
        ⟨fun p hp => ?_, fun p hp => ?_, fun j => ?_⟩)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp; exact mem_palette col j
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp; exact ⟨j, rfl, fun _ _ => rfl⟩
      · exact ⟨col j, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, fun _ _ => rfl⟩
    · rcases hFi.lead 0 l hl with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨hall, ⟨f, hf, -, s, s', s0', hss, s1, ex, ey⟩ | ⟨-, h, -⟩⟩
      · exact absurd (congrArg Prod.fst h) l0
      · exact absurd (congrArg Prod.fst h) l0
      · exact absurd h l0
      · have hall' : ∀ g, Foll n (x g).1 → (x g).2 = rowOf col Ξ g := fun g hg => down g (hall g hg).1
        exact tail f hf s s' (s0'.trans hss) s1 s0' (hss.trans s1) ex ey (fun h => absurd h (not_lt.2 hss)) (fun _ => hall' f hf)
          fun _ g _ => hall' g.1 (foll_of (inn g))
      · exact absurd h l0

/-- **What a look of the leader gives**: a homecoming, a service, or a break, unless it has a last view. -/
theorem lead_event (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ LastView col x l)
    {σ q : ℝ} {Q : GridView m} {t : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 t) (hT : SevenOver.Toward q (x l) (y' l) t) :
    (∃ H, Home (fun f : Team' l => (x f.1).2) (x l) (y' l) H) ∨ (∃ Ξ, (geo ho hn col hle).Sees (fun f => (x f.1).2) (x l) (y' l) Ξ) ∨
      SevenColumnHeight.Breaks (fun f : Team' l => (x f.1).2) (x l) (y' l) ∧ ∀ Ξ, ¬ (geo ho hn col hle).Fit (fun f => (x f.1).2) (x l) Ξ := by
  have h5 : 5 ≤ n := by omega
  have hv := view_pts hQ
  by_cases hH : ∃ H, HomeAt n (Finset.univ.image x) H
  · left
    obtain ⟨H₀, hH₀⟩ := hH
    have hH₁ := (homeAt_iff (image_places x)).1 hH₀
    rcases hs with ⟨-, H, hh, ⟨hi, -⟩ | ⟨-, b, hb, -, rfl⟩⟩ | ⟨hno, -⟩
    · exact absurd hl.2 (hi 0 hl.1)
    · obtain rfl := (base_odd ho).1 hb
      obtain ⟨a1, a2, -⟩ := (homeAt_iff hv).1 hh
      obtain ⟨⟨a3, a4⟩, a5⟩ := a2 0 l hl
      rw [offs_mid] at a3 a4 a5
      obtain ⟨β, b0, b1, hz, -⟩ := hT
      refine ⟨H + (x l).2, fun f => a1 f.1 ((inner_ne ho h5 hc hl).2 f.2), a4, a5, ?_, ?_⟩ <;> rw [hz, part_snd]
      · exact mix_low b0 b1 (by linarith) le_rfl
      · exact mix_high b0 b1 le_rfl (by show H + (x l).2 ≤ _; linarith)
    · exact absurd ⟨H₀ + 0 - (x l).2, (homeAt_iff hv).2 (by rwa [sub_add_cancel])⟩ hno
  right
  by_cases hS : ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then a else col j))
  · obtain ⟨c, hcK, hS⟩ := hS
    exact .inl (lead_sees ho hn hle hc h2 htw hl hF hcK hS hQ hs hT)
  · refine .inr ⟨lead_breaks ho h5 hc hW hQ (leader_breaks ho hW hQ hs hl hH hS) hl hT, fun Ξ hfit => hS ⟨col l, mem_palette col l, ?_⟩⟩
    obtain ⟨hN, hI⟩ := order_fit ho hn hle hc h2 htw hl hfit
    have := Six.Service.inOrder_sound (team_near h5 ho hc h2 htw hl hN) hI
    have e1 : (fun j => (x j, if j = l then col l else col j)) = fun j => (x j, col j) := funext fun j => by
      split_ifs with h
      · rw [h]
      · rfl
    rwa [e1]

/-- **A reply in the final phase is at most `1/4` away**, for odd `n` and whatever the own colour `c` is: the follower is at most
`1/4` below the row of `c`, and it goes to this row or to `1/4` below it, or it stays. -/
theorem reply_quarter (ho : Odd n) {K : Finset (Fin m)} {Q : GridView m} {u : ℝ} {c : Fin m} {t : ℝ × ℝ} (hR : Reading n K Q Ξ)
    (hq : ((u, 0), c) ∈ Q) (hu : Foll n u) (h : Reply n K Q u c Ξ t) : |t.2| ≤ 1 / 4 := by
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -⟩ := hR
  obtain ⟨h1, h2⟩ := hP _ hq hu
  have e1 : off K Ξ ((u, 0), c) = 0 - row Ξ (rk K c) := rfl
  rw [e1] at h1 h2
  have h3 : 0 ≤ row Ξ (rk K c) := by
    by_contra hn
    push Not at hn
    obtain ⟨b, hb, -, ⟨a, -⟩ | ⟨-, a⟩⟩ := h2 (by linarith)
    · rw [e1] at a; linarith
    · obtain rfl := (base_odd ho).1 hb
      exact a (own_zero _)
  rw [abs_le] at h1 ⊢
  rcases h with ⟨⟨hno, -⟩, -⟩ | ⟨-, ⟨⟨⟨b, hN⟩, -⟩, ⟨-, ⟨-, rfl⟩ | ⟨hno, rfl⟩⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩⟩
  · exact absurd ho hno
  · constructor <;> simp only <;> linarith [h1.1, h1.2]
  · refine absurd ⟨b, hN, ?_⟩ hno
    obtain rfl := (base_odd ho).1 hN.1
    exact own_zero _
  · constructor <;> simp only <;> norm_num
  · constructor <;> simp only <;> linarith [h1.1, h1.2]

/-- **What a look of a follower gives**, with no hypothesis about its view: it stays, or it is called in a sound view of a service, or
it has a last view and gets a target at most `1/4` away. -/
theorem foll_event (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) {σ q : ℝ} (hq : 0 ≤ q) {Q : GridView m} {t : ℝ × ℝ} (i : Team' l)
    (hQ : Sight (lower (x i.1).2 x) col i.1 Q) (hs : GridStep σ n (palette col) Q (x i.1).1 t)
    (hT : SevenOver.Toward q (x i.1) (y' i.1) t) : (y' i.1).2 = (x i.1).2 ∨
      (∃ Ξ k Ξ', (geo ho hn col hle).Call (fun f => (x f.1).2) (fun f => (y' f.1).2) (x l) i Ξ k ∧
        (geo ho hn col hle).Snd (fun f => (x f.1).2) (x l) (some i) Ξ') ∨
      LastView col x i.1 ∧ |(y' i.1).2 - (x i.1).2| ≤ 1 / 4 := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ f : Team' l, Inner n (x f.1).1 := fun f => (inner_ne ho h5 hc hl).2 f.2
  have hi := inn i
  have hvi : ∀ f : Team' l, some f ≠ some i → f.1 ≠ i.1 := fun f h h' => h (congrArg some (Subtype.ext h'))
  by_cases l0 : (x l).1 = 0
  · have stay : t = ((x i.1).1, 0) → (y' i.1).2 = (x i.1).2 := fun e' => by
      rw [e'] at hT
      obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x i.1).2) hq (by rwa [sub_self]) le_rfl
      exact le_antisymm c3 c2
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, hh⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
    · obtain ⟨-, -, b, l', hl', hne⟩ := (homeAt_iff hv).1 hh
      obtain rfl := (base_odd ho).1 hl'.1
      rw [lead_one h5 hc hl' hl] at hne
      exact absurd l0 hne
    · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
    · rcases hs with ⟨hG, hs⟩ | ⟨-, hs⟩
      · rcases hs with ⟨⟨t', b, hb', q', hq', hN, Ξ, k, ⟨e1, k1, k2, -, hfo, -⟩, -⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c, hcK, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
        · exfalso
          obtain rfl := (base_odd ho).1 hb'
          have c3 := (SevenRow.sig_circle ho (onCol_of h5 hc hi) (foll_of hi) k1 k2 Ξ).2.2
          have e1 : q'.1 = sig n (palette col).card 0 Ξ (x i.1).1 k := e1
          rw [← e1] at c3
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq'
          obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
          have c3 : (snap n ((x j).1, (x j).2 - (x i.1).2)).1 ≠ 0 := c3
          have hN : Near (snap n ((x j).1, (x j).2 - (x i.1).2)).1 0 := hN
          unfold snap at c3 hN
          split_ifs at c3 hN with hh
          · refine c3 ?_
            show home n (x j).1 = 0
            unfold home; rw [ite_eq_left ho]
          · have hj := lead_one h5 hc (show Leads x 0 j from ⟨hb, wide_of_near hN⟩) hl
            rw [hj] at c3; exact c3 l0
        · exact .inl (stay ht)
        · refine .inr (.inr ⟨⟨home_of ho h5 hc hl l0, .inr ⟨hi, Q, hQ, hG, c, hcK, Ξ, hR⟩⟩, ?_⟩)
          have h4 := reply_quarter ho hR (Finset.mem_insert_self _ _) (foll_of hi) hRep
          obtain ⟨β, b0, b1, hz, -⟩ := hT
          have e1 : (y' i.1).2 - (x i.1).2 = β * t.2 := by rw [hz, part_snd]; ring
          rw [e1, abs_mul, abs_of_nonneg b0]
          nlinarith [abs_nonneg t.2]
        · exact .inl (stay ht)
      · exact .inl (stay hs)
    · exact absurd hi hi'
  · refine (foll_look hq ho h5 hc hl l0 hW hQ hs hT hi).imp id fun h => .inl ?_
    obtain ⟨⟨Ξ, k, hk, h1, ⟨-, h3, h4⟩, h6⟩, hL⟩ := h
    have hC : (geo ho hn col hle).Call (fun f => (x f.1).2) (fun f => (y' f.1).2) (x l) i Ξ k :=
      ⟨hk, (sig_iff ho hn col hle hc i hi hk.1 hk.2).1 h1, ⟨h3, h4⟩, fun g hg => h6 g.1 (fun h => hg (Subtype.ext h)) (inn g)⟩
    rcases hL with ⟨H, a1, a2, -⟩ | ⟨S, hV, hS⟩
    · exfalso
      obtain ⟨b1, b2, -, -⟩ := hC.sig.box hk.1 hk.2 zero_le_one le_rfl
      obtain ⟨⟨-, a4⟩, a5⟩ := a2 0 l hl
      have a3 := SevenRow.sig_circle ho (onCol_of h5 hc hi) (foll_of hi) hk.1 hk.2 Ξ
      rw [← h1] at a3
      have a6 : 0 ≤ offs 0 (x l).1 := by rw [offs_mid]; exact abs_nonneg _
      obtain ⟨g, hg⟩ : ∃ g : Team' l, g ≠ i := by
        obtain ⟨f, f1, -⟩ := (geo ho hn col hle).ex 1 (.inl rfl) 1 (.inl rfl)
        obtain ⟨g, g1, -⟩ := (geo ho hn col hle).ex (-1) (.inr rfl) 1 (.inl rfl)
        by_cases h : f = i
        · refine ⟨g, fun h' => ?_⟩
          rw [h, ← h', g1] at f1; norm_num at f1
        · exact ⟨f, h⟩
      have a7 := a1 g.1 (inn g)
      rcases hC.rest g hg with h | h
      · have h : (x g.1).2 = Ξ := h
        linarith [a3.2.1]
      · have h : (x g.1).2 = (geo ho hn col hle).ro Ξ g := h
        linarith [(geo ho hn col hle).ro_le (Z := Ξ) g]
    · obtain ⟨-, Ξ', hSn⟩ := sound_snd ho hn hle hc hl hV hS (fun h => absurd h l0) hvi
      exact ⟨Ξ, k, Ξ', hC, hSn⟩

/-! ## One event -/

/-- **One event from the invariant, with no hypothesis about views of the final phase.**  The invariant holds again, as in
`SevenColumnHeight.evt_step`; or the leader is on the middle column and one robot looked in a last view and got a new target, which is
at most `1/4` away if this robot is a follower.  All other places and targets are as before. -/
theorem evt_step (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q)
    (h : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l)) (hE : Evt col q x y x' y') :
    (∃ Z' ≤ Z, (geo ho hn col hle).Inv ρ Z' (hts l x') (hts l y') (x' l) (y' l) ∧
      ((geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l) → Z' = Z ∧
        (geo ho hn col hle).Two ρ Z (hts l x') (hts l y') (x' l) (y' l))) ∨
    (x' = x ∧ ∃ i, LastView col x i ∧ y i = x i ∧ y' i ≠ y i ∧ (∀ j, j ≠ i → y' j = y j) ∧
      (i ≠ l → |(y' i).2 - (x i).2| ≤ 1 / 4)) := by
  set G := geo ho hn col hle with hG
  have h5 : 5 ≤ n := by omega
  have same : ∀ {X' Y' p' q'}, G.Base ρ Z X' Y' p' q' → (G.One ρ Z (hts l x) (hts l y) (x l) (y l) → G.One ρ Z X' Y' p' q') →
      (G.Two ρ Z (hts l x) (hts l y) (x l) (y l) → G.Two ρ Z X' Y' p' q') →
      ∃ Z' ≤ Z, G.Inv ρ Z' X' Y' p' q' ∧ (G.Two ρ Z (hts l x) (hts l y) (x l) (y l) → Z' = Z ∧ G.Two ρ Z X' Y' p' q') := fun a b c =>
    ⟨Z, le_rfl, ⟨a, h.2.imp b c⟩, fun t => ⟨rfl, c t⟩⟩
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hs, hT⟩
  · exact .inl (same h.1 id id)
  · left
    by_cases hil : i = l
    · subst hil
      have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
      have hM : Mix (x i) (y' i) (x' i) β := ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩
      obtain ⟨a, b, c⟩ := h.go hM b0 b1
      rw [e1]
      exact same a b c
    · have e1 : x' l = x l := hne l (Ne.symm hil)
      have key : ∀ f : Team' l, hts l x' f ≤ hts l x f ∧ hts l y' f ≤ hts l x' f := fun f =>
        SevenColumnFixed.move_foll (h.1.yx f) b0 b1 hi hne
      obtain ⟨a, b, c⟩ := h.fall (fun f => (key f).1) fun f => (key f).2
      rw [e1]
      exact same a b c
  · by_cases hyy : y' i = y i
    · obtain rfl : y' = y := funext fun j => by
        by_cases hj : j = i
        · rw [hj]; exact hyy
        · exact hne j hj
      exact .inl (same h.1 id id)
    by_cases hil : i = l
    · subst hil
      by_cases hF : LastView col x' i
      · exact .inr ⟨rfl, i, hF, hy, hyy, hne, fun h => absurd rfl h⟩
      left
      have e1 : hts i y' = hts i y := funext fun f => by unfold hts; rw [hne f.1 f.2]
      rw [e1]
      rw [hy] at h same ⊢
      by_cases h2' : G.Two ρ Z (hts i x') (hts i y) (x' i) (x' i)
      · have now : ∀ {z}, G.Base ρ Z (hts i x') (hts i y) (x' i) z → G.Two ρ Z (hts i x') (hts i y) (x' i) z →
            ∃ Z' ≤ Z, G.Inv ρ Z' (hts i x') (hts i y) (x' i) z ∧ (G.Two ρ Z (hts i x') (hts i y) (x' i) (x' i) → Z' = Z ∧
              G.Two ρ Z (hts i x') (hts i y) (x' i) z) := fun a b => ⟨Z, le_rfl, ⟨a, .inr b⟩, fun _ => ⟨rfl, b⟩⟩
        rcases lead_event ho hn hle hc h2 htw hl hW hF hQ hs hT with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hB, hno⟩
        · refine absurd ?_ (h2'.no_home h.1 hH)
          intro hp
          by_contra hcon
          push Not at hcon
          refine hW ⟨(x' i).2, fun b l' hl' => ?_, fun f hf => hcon ⟨f, (inner_ne ho h5 hc hl).1 hf⟩⟩
          obtain rfl := (base_odd ho).1 hl'.1
          rw [lead_one h5 hc hl' hl, offs_mid]; exact ⟨hp, rfl⟩
        · obtain ⟨a, b⟩ := h2'.look h.1 hS
          exact now a b
        · obtain ⟨a, b, -⟩ := h2'.brk h.1 hB (hno Z)
          exact now a b
      · have h1 := h.2.resolve_right h2'
        rcases lead_event ho hn hle hc h2 htw hl hW hF hQ hs hT with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hB, -⟩
        · obtain ⟨a, b⟩ := h1.home h.1 hH
          exact ⟨Z, le_rfl, ⟨a, .inl b⟩, fun t => absurd t h2'⟩
        · obtain ⟨Z', hZ, a, b⟩ := h1.look h.1 hS
          exact ⟨Z', hZ, ⟨a, b⟩, fun t => absurd t h2'⟩
        · obtain ⟨a, b⟩ := h1.brk h.1 hB
          exact ⟨Z, le_rfl, ⟨a, .inl b⟩, fun t => absurd t h2'⟩
    · have hj : ∀ j : Team' l, j ≠ ⟨i, hil⟩ → hts l y' j = hts l y j := fun j hj => by
        unfold hts; rw [hne j.1 fun h => hj (Subtype.ext h)]
      rcases foll_event ho hn hle hc hl hW hq ⟨i, hil⟩ hQ hs hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩ | ⟨hF, h4⟩
      · left
        rw [hne l (Ne.symm hil)]
        have e1 : hts l y' = hts l y := funext fun j => by
          by_cases hji : j = ⟨i, hil⟩
          · rw [hji]; show (y' i).2 = (y i).2; rw [hk, hy]
          · exact hj j hji
        rw [e1]; exact same h.1 id id
      · left
        rw [hne l (Ne.symm hil)]
        by_cases h2' : G.Two ρ Z (hts l x') (hts l y) (x' l) (y l)
        · obtain ⟨a, b⟩ := h2'.call h.1 hj hC
          exact ⟨Z, le_rfl, ⟨a, .inr b⟩, fun _ => ⟨rfl, b⟩⟩
        · obtain ⟨Z', hZ, a, b⟩ := (h.2.resolve_right h2').call h.1 hj hC hS
          exact ⟨Z', hZ, ⟨a, .inl b⟩, fun t => absurd t h2'⟩
      · exact .inr ⟨rfl, i, hF, hy, hyy, hne, fun _ => h4⟩

/-- **In the first phase no follower at distance `3` or more gets a new target**, except by a last view. -/
theorem one_far (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hB : (geo ho hn col hle).Base ρ Z (hts l x) (hts l y) (x l) (y l))
    (h : (geo ho hn col hle).One ρ Z (hts l x) (hts l y) (x l) (y l)) (hE : Evt col q x y x' y') {g : Fin n} (hgl : g ≠ l)
    (hg : 3 ≤ |(geo ho hn col hle).u ⟨g, hgl⟩|) (hy : (y' g).2 ≠ (y g).2) : LastView col x g := by
  rcases hE with ⟨-, h4⟩ | ⟨-, -, -, -, -, -, h4⟩ | ⟨i, -, hyi, h4, Q, σ, s', hQ, hs, hT⟩
  · exact absurd (by rw [h4]) hy
  · exact absurd (by rw [h4]) hy
  · by_cases hgi : g = i
    · subst hgi
      rcases foll_event ho hn hle hc hl hW hq ⟨g, hgl⟩ hQ hs hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩ | ⟨hF, -⟩
      · exact absurd (by rw [hyi]; exact hk) hy
      · exact absurd hg (h.not_far hB hC hS)
      · exact hF
    · exact absurd (by rw [h4 g hgi]) hy

/-! ## The loss of `1/4` is reached -/

/-- A robot sees the frame, so it has exactly one destination. -/
theorem facts_of (hn : 5 ≤ n) (hc : Cells x e) {v : ℝ} {Q : GridView m} (hQ : Sight (lower v x) col i Q) :
    Facts n (palette col) Q (x i).1 := by
  have one : ∀ j j' k, FCol n k (x j).1 → FCol n k (x j').1 → j = j' := fun j j' k h h' => by
    exact e.injective (Fin.ext (((hc j).index hn h).trans ((hc j').index hn h').symm))
  refine ⟨hn, fun q hq => ?_, ⟨e i, (e i).isLt, hc i⟩, fun q hq q' hq' k h h' => ?_, fun k hk => ?_, fun q hq => ?_⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact ⟨e j, (e j).isLt, hc j⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨j', -, rfl⟩ := (hQ q').1 hq'
    rw [one j j' k h h']
  · have h := hc (e.symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at h
    by_cases hj : e.symm ⟨k, hk⟩ = i
    · rw [hj] at h; exact .inl h
    · exact .inr ⟨_, hQ.mem hj, h⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact mem_palette col j

/-- **The last signal, by the literal rule**: all followers are on their rows under `Ξ`, the leader is on `(0, Ξ)`, and `i` is a
nearest follower of its colour.  Whatever `i` sees, its destination is `1/4` below its row. -/
theorem last_signal (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hx : x l = (0, Ξ)) (hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f)
    (hi : i ≠ l) (hcol : col i = col l) (hnear : ∀ g, g ≠ l → col g = col l → |(x i).1| ≤ |(x g).1|)
    {σ : ℝ} {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    s = ((x i).1, -(1 / 4)) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ f, f ≠ l → Inner n (x f).1 := fun f hf => (inner_ne ho h5 hc hl).2 hf
  have hfit : (geo ho hn col hle).Fit (fun f => (x f.1).2) (x l) Ξ := by
    obtain ⟨f, -, -⟩ := (geo ho hn col hle).ex 1 (.inl rfl) 1 (.inl rfl)
    exact ⟨fun f => .inr (.inl (hr f.1 f.2)), f, 0, ⟨le_rfl, zero_le_one⟩, ⟨by rw [hx]; simp, by rw [hx]; simp⟩, fun h => absurd h (lt_irrefl _)⟩
  obtain ⟨hN, hI⟩ := order_fit ho hn hle hc h2 htw hl hfit
  have hTm := Six.Service.team_shift (team_near h5 ho hc h2 htw hl hN) (x i).2
  have hI' := Six.Service.inOrder_shift (x i).2 hI
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hs' := (Six.Service.look_same hTm hI' hQ h0).1 ((look_six (σ := σ) hTm hI' hQ h0).1 hs)
  have ne_l : ∀ f, Foll n (x f).1 → f ≠ l := fun f hf e' => hf 0 hb (by rw [e']; exact hN)
  have low : ∀ f, f ≠ l → (lower (x i).2 x f).2 = rowOf col (Ξ - (x i).2) f := fun f hf => by
    rw [rowOf_shift]; show (x f).2 - _ = _; rw [hr f hf]
  have hFi : Finish col (lower (x i).2 x) (lower (x i).2 x) (Ξ - (x i).2) := by
    rcases hI'.1 with ⟨hS, -⟩ | hF
    · exact serve_finish hS fun ⟨f, hf, h⟩ => h (low f (ne_l f hf))
    · exact hF
  rcases hs' with ⟨-, hs'⟩ | ⟨hno, -⟩
  swap
  · exact absurd (inn i hi) hno
  obtain ⟨-, hR⟩ := Six.Service.finish_foll_go hTm hFi hQ h0 (home_of (x := x) ho h5 hc hl (by rw [hx])) (foll_of (inn i hi)) hs'
  have mem : ∀ q ∈ insert (((x i).1, 0), col i) Q, ∃ j, q = (lower (x i).2 x j, col j) := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨i, by rw [← h0]; rfl⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact ⟨j, rfl⟩
  have lead : ∀ b, Base n b → ∀ j, Near (lower (x i).2 x j).1 b → j = l := fun b hb' j hj => by
    obtain rfl := (base_odd ho).1 hb'
    exact lead_one h5 hc (show Leads x 0 j from ⟨hb, wide_of_near hj⟩) hl
  have e0 : row (Ξ - (x i).2) (rk (palette col) (col i)) = 0 := by
    have := low i hi
    rw [h0] at this; exact this.symm
  have el : (lower (x i).2 x l).2 = Ξ - (x i).2 := by show (x l).2 - _ = _; rw [hx]
  have hNe : Needs n (palette col) (insert (((x i).1, 0), col i) Q) (Ξ - (x i).2) (x i).1 (col i) 0 := by
    refine ⟨hb, fun q hq hf hcq => ?_, _, Finset.mem_insert_of_mem (hQ.mem (Ne.symm hi)), ?_, hcol.symm, ?_⟩
    · obtain ⟨j, rfl⟩ := mem q hq
      rw [sub_zero, sub_zero]
      exact hnear j (ne_l j hf) (hcq.trans hcol)
    · show (x l).1 = 0; rw [hx]
    · rw [e0]; show (lower (x i).2 x l).2 ≠ 0
      rw [el, hr i hi]
      have : rowOf col Ξ i ≤ Ξ - 3 / 2 := row_le (rk_pos (mem_palette col i))
      intro h; linarith
  rcases hR with ⟨⟨hno, -⟩, -⟩ | ⟨-, ⟨-, ⟨-, ⟨-, rfl⟩ | ⟨hno, -⟩⟩ | ⟨hno, -⟩⟩ | ⟨hno, -⟩⟩
  · exact absurd ho hno
  · have e0 : row (Ξ - (x i).2) (rk (palette col) (col i)) = 0 := e0
    rw [e0, zero_sub]; rfl
  · exact absurd ⟨0, hNe, own_zero _⟩ hno
  · refine absurd ⟨fun b hb' q hq hj => ?_, fun q hq hf _ => ?_⟩ hno
    · obtain ⟨j, rfl⟩ := mem q hq
      obtain rfl := lead b hb' j hj
      obtain rfl := (base_odd ho).1 hb'
      exact ⟨by show (x j).1 = 0; rw [hx], .inl el⟩
    · obtain ⟨j, rfl⟩ := mem q hq
      exact low j (ne_l j hf)
  · refine absurd ⟨⟨0, hNe⟩, ?_⟩ hno
    rintro ⟨b, hb', q, hq, hj, hlt, -⟩
    obtain ⟨j, rfl⟩ := mem q hq
    obtain rfl := lead b hb' j hj
    have hlt : col j < col i := hlt
    rw [hcol] at hlt; exact lt_irrefl _ hlt

/-- **The loss of `1/4` is reached**, for all odd `n ≥ 7`: from the end of a service the invariant holds, and one literal event gives a
nearest follower of the leader's colour a target exactly `1/4` below its right row. -/
theorem quarter_reached (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hx : x l = (0, Ξ)) (hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f)
    (hi : i ≠ l) (hcol : col i = col l) (hnear : ∀ g, g ≠ l → col g = col l → |(x i).1| ≤ |(x g).1|) (q : ℝ) :
    (geo ho hn col hle).Inv Ξ Ξ (hts l x) (hts l x) (x l) (x l) ∧ (¬ ∃ h, WaitX x h) ∧
      ∃ y', Evt col q x x x y' ∧ y' i = ((x i).1, rowOf col Ξ i - 1 / 4) ∧ ∀ j, j ≠ i → y' j = x j := by
  have h5 : 5 ≤ n := by omega
  refine ⟨?_, ?_, ?_⟩
  · set G := geo ho hn col hle
    have hX : ∀ f, hts l x f = G.ro Ξ f := fun f => hr f.1 f.2
    obtain ⟨g, -, hg⟩ := G.ex 1 (.inl rfl) 3 (.inr (.inr rfl))
    have ray : G.Ray (x l) Ξ g (G.r g) 0 := ⟨by rw [hx]; simp, by rw [hx]; simp⟩
    refine ⟨⟨by linarith, le_rfl, fun _ => le_rfl, fun f => ?_, fun f _ => (hX f).ge, by rw [hx]; show Ξ ≤ _; linarith,
      by rw [hx]; show Ξ ≤ _; linarith⟩, .inr ⟨fun f _ => hX f, fun f _ => (hX f).le, .inl ⟨g, 0, 0, hg.ge, ⟨le_rfl, zero_le_one⟩,
        ⟨le_rfl, zero_le_one⟩, ray, ray, .inl le_rfl, fun f _ => (hX f).le, fun f _ _ => .inl (hX f).le⟩⟩⟩
    rw [hX f]; linarith [G.ro_le (Z := Ξ) f]
  · rintro ⟨h, hw, -⟩
    have := (hw 0 l hl).1
    rw [offs_mid, hx, abs_zero] at this
    norm_num at this
  · obtain ⟨Q, hQ⟩ := SevenColumnFirst.sight_ex x col i (x i).2
    obtain ⟨s, hs, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (facts_of h5 hc hQ)
    have es := last_signal ho hn hle hc h2 htw hl hx hr hi hcol hnear hQ hs
    refine ⟨Function.update x i ((x i).1, rowOf col Ξ i - 1 / 4), .inr (.inr ⟨i, rfl, rfl, fun j hj => Function.update_of_ne hj .., Q, 1, s,
      hQ, hs, 1, zero_le_one, le_rfl, ?_, .inl rfl⟩), Function.update_self .., fun j hj => Function.update_of_ne hj ..⟩
    rw [Function.update_self, es, ← hr i hi]
    unfold partWay
    exact Prod.ext (by simp) (by simp only; ring)

end grid

/-! ### Seven robots -/

/-- The colours of the columns `-3, ..., 3`. -/
def hue : Fin 7 → Fin 2 := ![1, 1, 0, 1, 0, 1, 1]

/-- The end of a service of seven robots under `0`. -/
def ended (j : Fin 7) : ℝ × ℝ := if j = 3 then (0, 0) else (((j : ℕ) : ℝ) - 3, rowOf hue 0 j)

/-- **The loss of `1/4` for a follower at distance `2`**, seven robots and two colours: the invariant holds, and one literal event gives
the follower in column `2` a target `1/4` below its right row. -/
theorem seven_reached (q : ℝ) : ∃ (ho : Odd 7) (hle : (((Equiv.refl (Fin 7)) 3 : ℕ) : ℝ) = half 7) (y' : Fin 7 → ℝ × ℝ),
    Cells ended (Equiv.refl _) ∧ Leads ended 0 3 ∧
      (geo ho le_rfl hue hle).Inv 0 0 (hts 3 ended) (hts 3 ended) (ended 3) (ended 3) ∧ (¬ ∃ h, WaitX ended h) ∧
      Evt hue q ended ended ended y' ∧ (ended 5).1 = 2 ∧ (y' 5).2 = rowOf hue 0 5 - 1 / 4 := by
  have ho : Odd 7 := by decide
  have h7 : half 7 = 3 := by unfold half; norm_num
  have hle : (((Equiv.refl (Fin 7)) 3 : ℕ) : ℝ) = half 7 := by rw [h7]; norm_num
  have e3 : ended 3 = (0, 0) := by unfold ended; rw [ite_eq_left rfl]
  have ej : ∀ j : Fin 7, j ≠ 3 → ended j = (((j : ℕ) : ℝ) - 3, rowOf hue 0 j) := fun j hj => by unfold ended; rw [ite_eq_right hj]
  have hw : Wide (ended 3).1 0 := by rw [e3]; unfold Wide; rw [ite_eq_left rfl]; norm_num
  have hc : Cells ended (Equiv.refl _) := fun j => by
    unfold FCol
    rw [h7]
    by_cases hj : j = 3
    · subst hj
      have e0 : (((Equiv.refl (Fin 7)) 3 : ℕ) : ℝ) - 3 = 0 := by norm_num
      exact .inl ⟨(base_odd ho).2 e0, by rw [e0]; exact hw⟩
    · refine .inr ⟨fun h => hj ?_, by rw [ej j hj]; rfl⟩
      have h := (base_odd ho).1 h
      have h : ((j : ℕ) : ℝ) = (3 : ℕ) := by push_cast; exact sub_eq_zero.1 h
      exact Fin.ext (by exact_mod_cast h)
  have hl : Leads ended 0 3 := ⟨(base_odd ho).2 rfl, hw⟩
  obtain ⟨h1, h2, y', h3, h4, -⟩ := quarter_reached (Ξ := 0) (i := 5) (col := hue) ho le_rfl hle hc ⟨0, 2, by decide⟩ (by decide) hl e3
    (fun f hf => by rw [ej f hf]) (by decide) (by decide) (fun g hg hcg => by
      rw [ej g hg, ej 5 (by decide)]
      fin_cases g
      · show |((5 : ℕ) : ℝ) - 3| ≤ |((0 : ℕ) : ℝ) - 3|; norm_num
      · show |((5 : ℕ) : ℝ) - 3| ≤ |((1 : ℕ) : ℝ) - 3|; norm_num
      · exact absurd hcg (by decide)
      · exact absurd rfl hg
      · exact absurd hcg (by decide)
      · exact le_rfl
      · show |((5 : ℕ) : ℝ) - 3| ≤ |((6 : ℕ) : ℝ) - 3|; norm_num) q
  refine ⟨ho, hle, y', hc, hl, h1, h2, h3, ?_, by rw [h4]⟩
  rw [ej 5 (by decide)]
  show ((5 : ℕ) : ℝ) - 3 = 2; norm_num

/-! ## Runs -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {s t a : ℕ}

/-- **From `s` to `t` no break is complete, and no robot gets a new target by a look in a last view.**  A target changes only by a
look of its robot.  Views of the final phase are allowed: while the leader is off the middle column, for robots that do not look, and for
looks after which the target is the same as before. -/
def Quiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s t : ℕ) : Prop :=
  ∀ u, s ≤ u → u < t → (¬ ∃ h, WaitX (placesAt r α c u) h) ∧
    ∀ i, aimsAt r α c (u + 1) i ≠ aimsAt r α c u i → ¬ LastView w.1.col (placesAt r α c u) i

theorem Quiet.sub (h : Quiet r α c s t) (ha : a ≤ t) : Quiet r α c s a := fun u h1 h2 => h u h1 (by omega)

/-- The hypothesis of `SevenColumnHeight` is stronger. -/
theorem quiet_of_open (h : Open r α c s t) : Quiet r α c s t := fun u h1 h2 =>
  ⟨(h u h1 h2).1, fun _ _ hL => (h u h1 h2).2 hL.finX⟩

/-- The data of a run after a dropped row: the cells, the leader and the invariant at all times. -/
theorem run_held (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) :
    ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (hle : ((e l : ℕ) : ℝ) = half w.1.n),
      (∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l ∧ Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t)
        (placesAt r α c (t + 1)) (aimsAt r α c (t + 1))) ∧
      (∀ t ≥ s, Quiet r α c s t → ∃ Z, (geo ho hn w.1.col hle).Inv ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t))
        (placesAt r α c t l) (aimsAt r α c t l)) := by
  obtain ⟨e, l, hle, h1, h3⟩ := SevenColumnHeight.run_held hδ hr ho hn h2 hFr hD
  refine ⟨e, l, hle, h1, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h3 s le_rfl fun u a b => absurd b (not_lt.2 a)
  | succ t ht ih =>
    intro hO
    obtain ⟨Z, hZ⟩ := ih (hO.sub (Nat.le_succ t))
    obtain ⟨hW, hF⟩ := hO t ht (Nat.lt_succ_self t)
    obtain ⟨hc, hl, hE⟩ := h1 t ht
    rcases evt_step ho hn hle hc h2 w.2.2.2 hl hW (div_pos hδ hFr.1).le hZ hE with ⟨Z', -, h, -⟩ | ⟨-, i, hL, -, hne, -⟩
    · exact ⟨Z', h⟩
    · exact absurd hL (hF i hne)

/-- **The heights, with the weaker hypothesis**: as `SevenColumnHeight.heights`. -/
theorem heights (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ht : s ≤ t) (hO : Quiet r α c s t) : ∃ Z, Under r α c ρ Z t := by
  obtain ⟨e, l, hle, h1, h3⟩ := run_held hδ hr ho hn h2 hFr hD
  obtain ⟨Z, h⟩ := h3 t ht hO
  exact ⟨Z, under_of ho hn hle (h1 t ht).1 (h1 t ht).2.1 h⟩

/-- **The count, with the weaker hypothesis**: at most two targets are below the right rows, both next to the middle column. -/
theorem count (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ht : s ≤ t) (hO : Quiet r α c s t) : ∃ Z, Under r α c ρ Z t ∧
      (∀ f, Inner w.1.n (placesAt r α c t f).1 → (aimsAt r α c t f).2 < rowOf w.1.col Z f → |(placesAt r α c t f).1| = 1) ∧
      (Finset.univ.filter fun f => Inner w.1.n (placesAt r α c t f).1 ∧ (aimsAt r α c t f).2 < rowOf w.1.col Z f).card ≤ 2 := by
  obtain ⟨e, l, hle, h1, h3⟩ := run_held hδ hr ho hn h2 hFr hD
  obtain ⟨Z, h⟩ := h3 t ht hO
  obtain ⟨hc, hl, -⟩ := h1 t ht
  have hU := under_of ho hn hle hc hl h
  have key : ∀ f, Inner w.1.n (placesAt r α c t f).1 → (aimsAt r α c t f).2 < rowOf w.1.col Z f → |(placesAt r α c t f).1| = 1 := fun f hf hlt =>
    le_antisymm (not_lt.1 fun h => absurd (hU.row f hf h) (not_le.2 hlt)) (SevenSideEnds.col_far ho (onCol_of (by omega) hc hf) (foll_of hf))
  refine ⟨Z, hU, key, ?_⟩
  refine (Finset.card_le_card_of_injOn (t := {(1 : ℝ), -1}) (fun f => (placesAt r α c t f).1) (fun f hf => ?_) fun f hf g hg hfg => ?_).trans
    Finset.card_le_two
  · obtain ⟨-, a, b⟩ := Finset.mem_filter.1 hf
    rcases (abs_eq zero_le_one).1 (key f a b) with h | h <;> simp [h]
  · exact SevenSideEnds.same_col (by omega) hc (Finset.mem_filter.1 hf).2.1 (Finset.mem_filter.1 hg).2.1 hfg

/-- **A call of a follower at distance at least `3` fixes the height, with the weaker hypothesis**: as `SevenColumnHeight.far_call_fixes`. -/
theorem far_call_fixes (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hO : Quiet r α c s (a + 1)) (hC : FarCall r α c ρ a) :
    ∃ Z, ∀ t ≥ a, Quiet r α c s t → FixedAt r α c ρ Z t := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  obtain ⟨e, l, hle, h1, h3⟩ := run_held hδ hr ho hn h2 hFr hD
  obtain ⟨Z, h⟩ := h3 a ha (hO.sub (Nat.le_succ a))
  have two : (geo ho hn w.1.col hle).Two ρ Z (hts l (placesAt r α c a)) (hts l (aimsAt r α c a)) (placesAt r α c a l) (aimsAt r α c a l) := by
    obtain ⟨hc, hl, hE⟩ := h1 a ha
    obtain ⟨hW, hF⟩ := hO a ha (Nat.lt_succ_self a)
    refine h.2.resolve_left fun h1 => ?_
    obtain ⟨g, hg, hg2, hg3⟩ := hC
    have hne := (inner_ne ho h5 hc hl).1 hg
    have hu : 3 ≤ |(geo ho hn w.1.col hle).u ⟨g, hne⟩| := by
      rw [col_dist ho hn w.1.col hle hc hg hne] at hg2
      rcases (geo ho hn w.1.col hle).cols ⟨g, hne⟩ with h | h | h <;> linarith
    rcases hg3 with hg3 | hg3
    · exact absurd (h1.1 ⟨g, hne⟩ hu) (not_le.2 hg3)
    · exact hF g (fun h => hg3 (by rw [h])) (one_far ho hn hle hc hl hW hq h.1 h1 hE hne hu hg3)
  have key : ∀ t ≥ a, Quiet r α c s t → (geo ho hn w.1.col hle).Inv ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t))
      (placesAt r α c t l) (aimsAt r α c t l) ∧
      (geo ho hn w.1.col hle).Two ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨h, two⟩
    | succ t ht ih =>
      intro hO'
      obtain ⟨i1, i2⟩ := ih (hO'.sub (Nat.le_succ t))
      obtain ⟨hc, hl, hE⟩ := h1 t (ha.trans ht)
      obtain ⟨hW, hF⟩ := hO' t (ha.trans ht) (Nat.lt_succ_self t)
      rcases evt_step ho hn hle hc h2 w.2.2.2 hl hW hq i1 hE with ⟨Z', -, a1, a2⟩ | ⟨-, i, hL, -, hne, -⟩
      · obtain ⟨rfl, a3⟩ := a2 i2
        exact ⟨a1, a3⟩
      · exact absurd hL (hF i hne)
  exact ⟨Z, fun t ht hO' => fixed_of ho hn hle (h1 t (ha.trans ht)).1 (h1 t (ha.trans ht)).2.1 (key t ht hO').1 (key t ht hO').2⟩

/-- **The height `Z` holds at time `t` with a loss `d`**: no follower is above `Z`, no target of a follower is above `Z + d`, and the
targets of the followers that are not next to the middle column are at most `d` below their right rows under `Z`. -/
structure Loss (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ Z d : ℝ) (t : ℕ) : Prop where
  low : ρ - 1 / 10 ≤ Z
  high : Z ≤ ρ
  foll : ∀ f, Inner w.1.n (placesAt r α c t f).1 → (placesAt r α c t f).2 ≤ Z ∧ (aimsAt r α c t f).2 ≤ Z + d
  row : ∀ f, Inner w.1.n (placesAt r α c t f).1 → 1 < |(placesAt r α c t f).1| → rowOf w.1.col Z f - d ≤ (aimsAt r α c t f).2

/-- **The first event after a quiet time, whatever the views are**: the common height holds with a loss of at most `1/4`.  In particular
the first new target by a last view, with a right or a wrong own colour, is at most `1/4` below the right row at distance `2` or more.
The loss is reached (`quarter_reached`). -/
theorem first_last_view (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ht : s ≤ t) (hO : Quiet r α c s t)
    (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) : ∃ Z, Loss r α c ρ Z (1 / 4) (t + 1) := by
  obtain ⟨e, l, hle, h1, h3⟩ := run_held hδ hr ho hn h2 hFr hD
  obtain ⟨Z, h⟩ := h3 t ht hO
  obtain ⟨hc, hl, hE⟩ := h1 t ht
  rcases evt_step ho hn hle hc h2 w.2.2.2 hl hW (div_pos hδ hFr.1).le h hE with ⟨Z', -, h', -⟩ | ⟨hx, i, -, hy, -, hj, h4⟩
  · have hU := under_of ho hn hle (h1 (t + 1) (by omega)).1 (h1 (t + 1) (by omega)).2.1 h'
    exact ⟨Z', hU.low, hU.high, fun f hf => ⟨(hU.foll f hf).2, by linarith [(hU.foll f hf).1, (hU.foll f hf).2]⟩,
      fun f hf hf1 => by linarith [hU.row f hf hf1]⟩
  · have hU := under_of ho hn hle hc hl h
    have near : ∀ f, Inner w.1.n (placesAt r α c t f).1 → |(aimsAt r α c (t + 1) f).2 - (aimsAt r α c t f).2| ≤ 1 / 4 := fun f hf => by
      by_cases hfi : f = i
      · subst hfi
        rw [hy]; exact h4 ((inner_ne ho (by omega) hc hl).1 hf)
      · rw [hj f hfi, sub_self, abs_zero]; norm_num
    refine ⟨Z, hU.low, hU.high, fun f hf => ?_, fun f hf hf1 => ?_⟩ <;> rw [hx] at hf
    · have := abs_le.1 (near f hf)
      rw [hx]; exact ⟨(hU.foll f hf).2, by linarith [(hU.foll f hf).1, (hU.foll f hf).2]⟩
    · rw [hx] at hf1
      have := abs_le.1 (near f hf)
      linarith [hU.row f hf hf1]

end SevenHeightFinal

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
