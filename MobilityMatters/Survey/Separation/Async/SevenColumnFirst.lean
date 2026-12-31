module

public import Mathlib.Analysis.Real.Pi.Bounds
public import MobilityMatters.Survey.Separation.Async.SevenColumnFixed
public import MobilityMatters.Survey.Separation.Async.SevenLateLooks

@[expose] public section

/-!
# Seventh revision for `separation/async`: from a stated state, a wrong target need not be next to the middle (odd `n`)

Hub task 7221.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey
row is booked.

The task asked for this count, item 1 of `Async/SevenColumnFixed.lean`: *in the first epoch after `Rest`, while old targets are
pending, at most two deep targets are wrong, both of followers next to the middle column*.  **The count is false as a
claim about states and events** (Lean); that a run from the dropped row reaches such a state in its first epoch is an argument by
hand.  A follower two columns from the middle can get a wrong target (Lean, from a stated state), and three wrong targets can
be pending at once (exact computation, not in Lean).  `ColumnFixed`, `ColumnEnds`
and the program are **not** refuted; only this route to them needs another count.

| source | Lean | status |
|---|---|---|
| ours: all followers but one on their rows, that one a little below the common height: no own colour of the leader makes the places sound | `SevenColumnFirst.not_sound` | PROVED |
| ours, rule B: then the literal rule sends the leader straight outwards | `SevenColumnFirst.breaks_out` | PROVED |
| ours, on p. 188 (signals): a follower obeys the signal it sees for any rank, whatever its own colour | `SevenColumnFirst.obeys_any` | PROVED |
| ours: four events of the literal rules give any follower the row of any smaller rank, all odd `n ≥ 5` | `SevenColumnFirst.wrong_call` | PROVED, from the state its hypotheses describe |
| ours, the count, second half ("next to the middle"): five robots, two colours, a wrong target two columns from the middle | `SevenColumnFirst.not_next_to_middle` | PROVED, for events from a stated state; that a run reaches this state is **not in Lean** (by hand, below) |
| ours, the count, first half ("at most two"): three wrong targets | | NOT STATED in Lean; exact computation, below |
| ours: `(sin 6τ - sin 3τ) / 3 > 1/10` for `τ = π/25` | `SevenColumnFirst.five_margin` | PROVED, the inequality only |
| ours, task 7208 | `SevenColumnFixed.ColumnFixed` | not used, still **OPEN** |

`Event` has the literal `GridStep`, the views and the shortened moves of `SevenOver.unit_event`.  `Dropped`, `Halted`, `Rest` and
fairness are statements about runs; the theorems here speak about states and events.

## The short run

`Ξ` is the common height.  An ordinary service has brought all followers but `2` to their rows; `2` has rank `2` and stands on `Ξ`
with an old target `Ξ - η`, `η` as small as we like.

1. The leader stops on the ray to `2`, at the depth of the signal point for rank `1`.
2. Follower `2` moves to its old target.  Now the places are not sound, and followers are more than `3/4` below the leader.
3. The leader looks and goes straight outwards.  It passes the signal point of `2` for rank `1` under the old `Ξ`.
4. Follower `2` looks and gets the target `Ξ - 3/2`.  Its own row is `Ξ - 5/2`.

By hand, not in Lean: the state before step 1 comes from an idle level row that is not yet a frame.  Rule C sends the middle robot to
the middle; as it passes `2/5` the others look, and rule W gives them the old targets; then it rests on its base (`Dropped`,
`Halted`), looks (`Rest`) and serves.  All this is less than one epoch, since follower `2` has not finished its old move.

## Three wrong targets at once (exact computation, not in Lean)

`n = 5`, four colours, ranks: `1` and `-1` have `3`, `2` has `4`, `-2` has `1`, the leader `2`.  Followers `1` and `-1` are called for
rank `4` as in task 7201; each time the common height falls by `(sin 36° - sin 27°)/3 = 0.0446`.  Both now have targets below
their rows, and `2` is called for rank `3`.  Before each of the three calls all sink by a further `0.001`.  At the end the common height is `-0.0922`, the targets are
`-4.501`, `-4.5466` and `-3.5922`, the own rows `-3.5922`, `-3.5922` and `-4.5922`, and the old target `-1/10` of `-2` is still pending.
The rules were transcribed by hand; all equalities were decided in the field `ℚ(cos(π/40))`.  After it the leader leaves for good.

## What seems to be true instead (conjecture, from a search with doubles and by hand; not proved)

* **At most two targets are below the follower's own right row, and both are next to the middle.**  A wrong target of a follower
  farther out is above its right row.
* For `n ≥ 7` a call of `±3` needs `±2` on their rows under one height.  They have no target below these rows, so they rest there and
  fix the height.
* For `n = 5` the height is free once all four followers have deep targets, and then a drift as in task 7191 is possible.  This needs a
  total fall of at least `0.10547`, with five colours, and the old targets allow `0.1` (`five_margin`).  So `n = 5` holds
  by less than `6/1000`, and its proof cannot avoid this number.

The search: least total fall of the common height, over stops at the special points only; doubles, tolerance `10⁻⁹`; places that may
belong to the final phase were skipped and counted.  All colourings for `n = 5` in a version with a stronger adversary, one colouring
each with two, three and four colours for `n = 7`; none of these was cut off.  Its controls succeed: it finds the two deep targets of task
7201 and the free height of task 7191.  `SevenPhi.bad_run` was not tried: it is a run for even `n`.  It is evidence, not a proof.

## What is left (a flat list)

1. The count above in its corrected form, in Lean, for all odd `n`.
2. `n ≥ 7`: the followers `±2` fix the height as soon as both are on their rows.
3. `n = 5`: the height does not get free, from `five_margin` and a proof that no cheaper way exists.
4. `ColumnFixed` after the first epoch.  With one resting follower high and the leader outside the disc of the signals
   `SevenColumnFixed.unsound_out` is enough; with fewer than two high followers one needs 2 or 3 to know that the height stays; with
   the leader on the middle column one needs a bound on its further services.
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

namespace SevenColumnFirst

open Settle (Cells inner_at inner_or lead_one lead_iff)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts Toward)
open SevenSideEnds (foll_of onCol_of same_col own_zero sig_same)
open SevenColumnFixed (View sound_facts Shown)

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {Ξ η σ : ℝ} {l i f g : Fin n} {col : Fin n → Fin m}
  {Q : GridView m}

/-! ## Signal points of one follower for two ranks -/

/-- The signal point for the smaller rank is farther out and higher; both are on the side of the follower. -/
theorem sig_less (ho : Odd n) {u : ℝ} (hu : OnCol n u) (hf : Foll n u) {κ k r : ℕ} (h1 : 1 ≤ k) (hkr : k < r) (hr : r ≤ κ) :
    ∃ s a d a' d' : ℝ, (s = 1 ∨ s = -1) ∧ 0 < a' ∧ a' < a ∧ a < 1 / 3 ∧ 0 < d ∧ d < d' ∧ d < 1 / 3 ∧
      ∀ Ξ, sig n κ 0 Ξ u k = (s * a, Ξ - d) ∧ sig n κ 0 Ξ u r = (s * a', Ξ - d') := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨i, s, hi, hin, hs, rfl⟩ := col_offset hb hu (own_zero _) hf
  obtain ⟨p, q⟩ := theta_mem hi hin h1 (hkr.le.trans hr)
  obtain ⟨p', q'⟩ := theta_mem hi hin (h1.trans hkr.le) hr
  have hlt : theta n κ i k < theta n κ i r := by
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hκ : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
    have : (k : ℝ) < r := by exact_mod_cast hkr
    unfold theta
    exact mul_lt_mul_of_pos_right (by linarith) (div_pos Real.pi_pos (mul_pos hn hκ))
  have c := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two p.le q'.le hlt
  have d := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) q'.le hlt
  have c' := Real.cos_pos_of_mem_Ioo (x := theta n κ i r) ⟨by linarith, q'⟩
  have d' := Real.sin_pos_of_pos_of_lt_pi p (by linarith [Real.pi_pos])
  have hsq := Real.sin_sq_add_cos_sq (theta n κ i k)
  exact ⟨s, Real.cos (theta n κ i k) / 3, Real.sin (theta n κ i k) / 3, Real.cos (theta n κ i r) / 3,
    Real.sin (theta n κ i r) / 3, hs, by linarith, by linarith, by nlinarith, by linarith, by linarith, by nlinarith,
    fun Ξ => ⟨by rw [sig_eval n κ 0 Ξ k hi hs, zero_add], by rw [sig_eval n κ 0 Ξ r hi hs, zero_add]⟩⟩

/-! ## Views -/

/-- What robot `i` sees, with the own colour `c`. -/
theorem view_insert (hQ : Sight (lower (x i).2 x) col i Q) {c : Fin m} (hc : c ∈ palette col) :
    View col x i (x i).2 (insert (((x i).1, (0 : ℝ)), c) Q) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun j => ?_⟩
  · rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hc
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact mem_palette col j
  · rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨i, by rw [sub_self], fun _ h => absurd rfl h⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact ⟨j, rfl, fun _ _ => rfl⟩
  · by_cases hj : j = i
    · subst hj
      exact ⟨c, Finset.mem_insert.2 (.inl (by rw [sub_self])), fun _ h => absurd rfl h⟩
    · exact ⟨col j, Finset.mem_insert.2 (.inr (hQ.mem hj)), fun _ _ => rfl⟩

/-- A follower is seen at its place in the tidy view. -/
theorem tidy_mem (ho : Odd n) (hQ : Sight (lower (x i).2 x) col i Q) (hg : Inner n (x g).1) (hgi : g ≠ i) :
    (((x g).1, (x g).2 - (x i).2), col g) ∈ tidy n Q := by
  refine Finset.mem_image.2 ⟨_, hQ.mem hgi, Prod.ext ?_ rfl⟩
  show snap n ((x g).1, (x g).2 - (x i).2) = _
  unfold snap
  refine ite_eq_right fun hh => ?_
  have := hh.1
  unfold home at this
  rw [ite_eq_left ho] at this
  exact hg 0 ((base_odd ho).2 rfl) this

/-- Everybody but the leader of an odd team is a follower. -/
theorem inner_of_ne (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h : g ≠ l) : Inner n (x g).1 := by
  refine (inner_or hn hc g).resolve_right ?_
  rintro ⟨b, hb⟩
  obtain rfl := (base_odd ho).1 hb.1
  exact h (lead_one hn hc hb hl)

/-! ## The leader breaks outwards -/

/-- All followers but `f` are on their rows under `Ξ`, `f` is a little below `Ξ`, and the leader is inside the disc of the
signals: **no own colour makes the places sound.** -/
theorem not_sound (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) (hfl : f ≠ l)
    (hf : Ξ - 1 / 10 ≤ (x f).2 ∧ (x f).2 < Ξ) (hg : ∀ g, g ≠ l → g ≠ f → (x g).2 = rowOf col Ξ g)
    (hy : Ξ - 1 / 3 ≤ (x l).2 ∧ (x l).2 ≤ Ξ) (hd : (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 < 1 / 9)
    {v : ℝ} {S : GridView m} (hV : View col x l v S) : ¬ Sound n (palette col) S := fun hS => by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => inner_of_ne ho hn hc hl h
  obtain ⟨-, Ξ', hdisc, h⟩ := sound_facts ho hn hc hl l0 hV hS
  have b1 : Ξ - 2 / 3 ≤ Ξ' := by nlinarith [sq_nonneg (x l).1]
  have rk1 : ∀ g, (1 : ℝ) ≤ (rk (palette col) (col g) : ℕ) := fun g => by exact_mod_cast rk_pos (mem_palette col g)
  have b2 : Ξ' ≤ Ξ + 1 / 3 := by nlinarith [sq_nonneg (x l).1]
  have off : (x f).2 ≠ row Ξ' (rk (palette col) (col f)) := fun h => by
    have h : (x f).2 = Ξ' - ((rk (palette col) (col f) : ℕ) + 1 / 2) := h
    linarith [rk1 f]
  rcases h with h | ⟨h, -⟩
  · obtain ⟨c, hs, h⟩ := h f (inn f hfl)
    rw [hs.2 hfl] at h
    exact off h
  -- the other followers
  have other : ∀ g, g ≠ l → g ≠ f → Ξ' = Ξ ∨ x l = sig n (palette col).card 0 Ξ' (x g).1 (rk (palette col) (col g)) := by
    intro g h1 h3
    obtain ⟨c, hs, h⟩ := h g (inn g h1)
    rw [hs.2 h1] at h
    have e1 : (x g).2 = Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2) := hg g h1 h3
    rcases h with h | h | ⟨-, -, h⟩
    · linarith [rk1 g]
    · have h : (x g).2 = Ξ' - ((rk (palette col) (col g) : ℕ) + 1 / 2) := h
      exact .inl (by linarith)
    · exact .inr h
  have key : Ξ' = Ξ := by
    have hcard : 1 < ((Finset.univ.erase l).erase f).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hfl, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    obtain ⟨a1, a2⟩ := Finset.mem_erase.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hb
    have a2 := (Finset.mem_erase.1 a2).1
    have b2 := (Finset.mem_erase.1 b2).1
    rcases other a a2 a1 with h | h1
    · exact h
    rcases other b b2 b1 with h | h3
    · exact h
    exact absurd (same_col hn hc (inn a a2) (inn b b2)
      (sig_same ho (onCol_of hn hc (inn a a2)) (foll_of (inn a a2)) (onCol_of hn hc (inn b b2)) (foll_of (inn b b2))
        (rk_pos (mem_palette col a)) (rk_le _ _) (rk_pos (mem_palette col b)) (rk_le _ _) (h1.symm.trans h3)).2.1) hab
  subst key
  obtain ⟨c, hs, h⟩ := h f (inn f hfl)
  rw [hs.2 hfl] at h
  rcases h with h | h | ⟨-, -, h⟩
  · linarith
  · exact off h
  · have := (SevenRow.sig_circle ho (onCol_of hn hc (inn f hfl)) (foll_of (inn f hfl)) (rk_pos (mem_palette col f)) (rk_le _ _) Ξ').1
    rw [← h] at this
    linarith

/-- **Then the leader breaks outwards at its height**: the literal rule gives the destination `1/2` from the middle. -/
theorem breaks_out (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) (hfl : f ≠ l)
    (hf : Ξ - 1 / 10 ≤ (x f).2 ∧ (x f).2 < Ξ) (hg : ∀ g, g ≠ l → g ≠ f → (x g).2 = rowOf col Ξ g)
    (hy : Ξ - 1 / 3 ≤ (x l).2 ∧ (x l).2 ≤ Ξ) (hd : (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 < 1 / 9)
    (hQ : Sight (lower (x l).2 x) col l Q) :
    GridStep σ n (palette col) Q (x l).1 (Real.sign (x l).1 / 2, 0) := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hv := view_pts hQ
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => inner_of_ne ho hn hc hl h
  have a3 : |(x l).1| < 1 / 3 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((x l).2 - Ξ)]) (by norm_num)
  -- a follower on its row
  obtain ⟨g, hgm⟩ : ((Finset.univ.erase l).erase f).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hfl, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨g1, g2⟩ := Finset.mem_erase.1 hgm
  have g2 := (Finset.mem_erase.1 g2).1
  have eg := hg g g2 g1
  have lg := rowOf_le col Ξ g
  refine .inr ⟨?_, .inr ⟨?_, .inr ⟨fun h => h 0 hb hl.2, 0, hb, hl.2, .inr ⟨?_, ?_⟩⟩⟩⟩
  · rintro ⟨H, h⟩
    have h := (homeAt_iff hv).1 h
    have h1 := h.1 f (inn f hfl)
    have h3 := h.1 g (inn g g2)
    linarith
  · rintro ⟨H, h⟩
    have h := (((waitAt_iff hv).1 h).1 0 l hl).1
    rw [SevenRow.offs_mid] at h
    linarith
  · rintro ⟨c, hcK, hS⟩
    exact not_sound ho hn hc hl l0 hfl hf hg hy hd (view_insert hQ hcK) hS
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => Inner n (x j).1) (fun j => (x j).2)
      ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, inn g g2⟩⟩
    have hj := (Finset.mem_filter.1 hj).2
    have hjl : j ≠ l := fun h => hj 0 hb (h ▸ hl.2)
    have low : (x j).2 ≤ (x g).2 := hmin g (Finset.mem_filter.2 ⟨Finset.mem_univ _, inn g g2⟩)
    refine ⟨(x j).2 - (x l).2, ⟨⟨_, tidy_mem ho hQ hj hjl, foll_of hj, rfl⟩, fun q hq hq' => ?_⟩, ?_⟩
    · obtain ⟨h1, h3⟩ := tidy_inner hn hq hq'
      obtain ⟨k, -, rfl⟩ := (hQ q).1 h1
      have := hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
      show _ ≤ (x k).2 - (x l).2
      linarith
    · have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
      unfold BreakAt
      rw [SevenRow.offs_mid]
      refine .inr ⟨by linarith, .inr ⟨by linarith, .inl ⟨⟨by linarith, by linarith⟩, ?_⟩⟩⟩
      unfold outward
      rw [ite_eq_left rfl, ite_eq_right l0, zero_add]

/-! ## The called follower obeys any rank -/

/-- **A follower obeys the signal it sees, whatever its own colour**: the leader is at the signal point of `f` for some rank `k`
under `Ξ`, `f` is below `Ξ` or on it and above the row of `k`, the nearer followers are on their rows, all others on their rows
or on `Ξ`, and one of them has not the colour of rank `k`.  Then the literal rule sends `f` to the row of rank `k`. -/
theorem obeys_any (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hfl : f ≠ l) {k : ℕ}
    (hk : 1 ≤ k ∧ k ≤ (palette col).card) (hs : x l = sig n (palette col).card 0 Ξ (x f).1 k)
    (hf : row Ξ k < (x f).2 ∧ (x f).2 ≤ Ξ)
    (hg : ∀ g, g ≠ l → g ≠ f → (x g).2 = rowOf col Ξ g ∨ (x g).2 = Ξ ∧ ¬ |(x g).1| < |(x f).1|)
    (h2 : ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ k) (hQ : Sight (lower (x f).2 x) col f Q) :
    GridStep σ n (palette col) Q (x f).1 ((x f).1, row Ξ k - (x f).2) := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hv := view_pts hQ
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => inner_of_ne ho hn hc hl h
  have fi := inn f hfl
  have onc := onCol_of hn hc fi
  obtain ⟨c1, c2, c3⟩ := SevenRow.sig_circle ho onc (foll_of fi) hk.1 hk.2 Ξ
  rw [← hs] at c1 c2 c3
  have a3 : |(x l).1| < 1 / 3 := abs_lt_of_sq_lt_sq (by nlinarith [mul_pos (sub_pos.2 c2) (sub_pos.2 c2)]) (by norm_num)
  have y1 : Ξ - 1 / 3 ≤ (x l).2 := by nlinarith [sq_nonneg (x l).1]
  have nl : Near (x l).1 0 := by unfold Near; rw [sub_zero]; exact a3
  obtain ⟨c, hcK, hck⟩ := SevenLateLooks.rank_onto (palette col) hk.1 hk.2
  obtain ⟨g₀, g1, g2, g3⟩ := h2
  -- the signal in the view of `f`
  have hsv : ((x l).1, (x l).2 - (x f).2) = sig n (palette col).card 0 (Ξ - (x f).2) (x f).1 k := by
    have h := SevenSideEnds.sig_up (n := n) (palette col).card (Ξ - (x f).2) (x f).1 (x f).2 k
    rw [sub_add_cancel, ← hs] at h
    have h1 : (x l).1 = (sig n (palette col).card 0 (Ξ - (x f).2) (x f).1 k).1 := by rw [h]
    have h3 : (x l).2 = (sig n (palette col).card 0 (Ξ - (x f).2) (x f).1 k).2 + (x f).2 := by rw [h]
    exact Prod.ext h1 (by show (x l).2 - (x f).2 = _; linarith)
  have rowv : ∀ r : ℕ, row (Ξ - (x f).2) r = row Ξ r - (x f).2 := fun r => by unfold row; ring
  refine .inr ⟨?_, .inr ⟨?_, .inl ⟨fi, .inl ⟨⟨c, hcK, fun _ => c, fun _ => hcK, ?_⟩, .inl ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩
  · rintro ⟨H, h⟩
    have h := (homeAt_iff hv).1 h
    have h1 := h.1 g₀ (inn g₀ g1)
    obtain ⟨⟨o1, o2⟩, h3⟩ := h.2.1 0 l hl
    rcases hg g₀ g1 g2 with h4 | ⟨h4, -⟩
    · have := rowOf_le col Ξ g₀
      linarith
    · linarith
  · rintro ⟨H, h⟩
    have h := (((waitAt_iff hv).1 h).1 0 l hl).1
    rw [SevenRow.offs_mid] at h
    linarith
  · -- the gate
    have mem : ∀ q, q ∈ Paint n (fun _ => c) (insert (((x f).1, (0 : ℝ)), c) Q) →
        q = (((x f).1, 0), c) ∨ q = (((x l).1, (x l).2 - (x f).2), c) ∨
          ∃ g, g ≠ l ∧ g ≠ f ∧ q = (((x g).1, (x g).2 - (x f).2), col g) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact .inl (Prod.ext rfl (by simp))
      · obtain ⟨j, hj, rfl⟩ := (hQ p).1 hp
        by_cases hjl : j = l
        · subst hjl
          exact .inr (.inl (Prod.ext rfl (ite_eq_right fun h => h 0 hb hl.2)))
        · exact .inr (.inr ⟨j, hjl, hj, Prod.ext rfl (ite_eq_left (inn j hjl))⟩)
    have mf : (((x f).1, (0 : ℝ)), c) ∈ Paint n (fun _ => c) (insert (((x f).1, (0 : ℝ)), c) Q) :=
      Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, Prod.ext rfl (by simp)⟩
    have ml : (((x l).1, (x l).2 - (x f).2), c) ∈ Paint n (fun _ => c) (insert (((x f).1, (0 : ℝ)), c) Q) :=
      Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hfl.symm), Prod.ext rfl (ite_eq_right fun h => h 0 hb hl.2)⟩
    have mg : (((x g₀).1, (x g₀).2 - (x f).2), col g₀) ∈ Paint n (fun _ => c) (insert (((x f).1, (0 : ℝ)), c) Q) :=
      Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem g2), Prod.ext rfl (ite_eq_left (inn g₀ g1))⟩
    have wide : ∀ b, Base n b → ∀ q ∈ Paint n (fun _ => c) (insert (((x f).1, (0 : ℝ)), c) Q), Wide q.1.1 b →
        b = 0 ∧ q = (((x l).1, (x l).2 - (x f).2), c) := by
      intro b hb' q hq hw
      obtain rfl := (base_odd ho).1 hb'
      rcases mem q hq with rfl | rfl | ⟨g, h1, -, rfl⟩
      · exact absurd hw (fi 0 hb)
      · exact ⟨rfl, rfl⟩
      · exact absurd hw (inn g h1 0 hb)
    refine ⟨fun b hb' q hq hw => ?_, Ξ - (x f).2, .inl ⟨⟨_, mf, _, mg, foll_of fi, foll_of (inn g₀ g1), ?_⟩, fun q hq hq' => ?_,
      fun b hb' q hq hw => ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ := wide b hb' q hq hw
      refine ⟨nl, ?_⟩
      unfold Outside
      rw [ite_eq_left rfl]
      exact not_le.2 a3
    · rintro rfl
      exact g3 hck
    · rcases mem q hq with rfl | rfl | ⟨g, h1, h3, rfl⟩
      · by_cases h : (x f).2 = Ξ
        · exact .inl (.inl (by show (0 : ℝ) = _; linarith))
        · refine .inr ⟨0, hb, own_zero _, ⟨?_, ?_⟩, _, ml, hl.2, ?_⟩
          · show row _ (rk _ c) < 0
            rw [hck, rowv]; linarith [hf.1]
          · show (0 : ℝ) < _
            exact sub_pos.2 (lt_of_le_of_ne hf.2 h)
          · show _ = sig n _ 0 _ (x f).1 (rk _ c)
            rw [hck]; exact hsv
      · exact absurd nl (hq' 0 hb)
      · rcases hg g h1 h3 with h | ⟨h, -⟩
        · refine .inl (.inr ?_)
          show (x g).2 - (x f).2 = row _ _
          rw [rowv, h]; rfl
        · exact .inl (.inl (by show (x g).2 - (x f).2 = _; rw [h]))
    · obtain ⟨rfl, rfl⟩ := wide b hb' q hq hw
      refine .inr ⟨_, mf, foll_of fi, own_zero _, ⟨1, zero_le_one, le_rfl, ?_, ?_⟩, fun q hq hq' _ hlt => ?_⟩
      · show (x l).1 - 0 = 1 * ((sig n _ 0 _ (x f).1 (rk _ c)).1 - 0)
        rw [hck, ← hsv, one_mul]
      · show (x l).2 - (x f).2 - _ = 1 * ((sig n _ 0 _ (x f).1 (rk _ c)).2 - _)
        rw [hck, ← hsv, one_mul]
      · rcases mem q hq with rfl | rfl | ⟨g, h1, h3, rfl⟩
        · exact absurd hlt (lt_irrefl _)
        · exact absurd nl (hq' 0 hb)
        · have hlt : |(x g).1 - 0| < |(x f).1 - 0| := hlt
          rw [sub_zero, sub_zero] at hlt
          rcases hg g h1 h3 with h | ⟨-, h⟩
          · show (x g).2 - (x f).2 = row _ _
            rw [rowv, h]; rfl
          · exact absurd hlt h
  all_goals
    have hee : Two.Heed n (palette col) (tidy n Q) (x f).1 ((x f).1, row Ξ k - (x f).2) := by
      refine ⟨0, hb, (((x l).1, (x l).2 - (x f).2), col l), ?_, nl, Ξ - (x f).2, k,
        ⟨hsv, hk.1, hk.2, own_zero _, foll_of fi, fun q hq hq' _ hne => ?_⟩, ?_, by linarith [hf.2], by rw [rowv]⟩
      · refine Finset.mem_image.2 ⟨_, hQ.mem hfl.symm, Prod.ext ?_ rfl⟩
        show snap n ((x l).1, (x l).2 - (x f).2) = _
        unfold snap home
        rw [ite_eq_left ho]
        exact ite_eq_right fun h => h.2 nl
      · obtain ⟨h1, h3⟩ := tidy_inner hn hq hq'
        obtain ⟨g, hgf, rfl⟩ := (hQ q).1 h1
        have hgl : g ≠ l := fun h => h3 0 hb (h ▸ hl.2)
        rcases hg g hgl hgf with h | ⟨h, -⟩
        · refine .inr ?_
          show (x g).2 - (x f).2 = row _ _
          rw [rowv, h]; rfl
        · exact .inl (by show (x g).2 - (x f).2 = _; rw [h])
      · rw [rowv]; linarith [hf.1]
  · exact ⟨_, hee.obey⟩
  · exact ⟨_, hee⟩
  · exact hee

/-! ## The four events -/

/-- **One event in units, with the literal rule**: a robot moves on towards its target, or a robot at its target looks and gets a
target on the way to the destination of `GridStep`, at least `q` away or the destination itself.  These are the events of
`SevenOver.unit_event`. -/
def Event (col : Fin n → Fin m) (q : ℝ) (p p' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : Prop :=
  (p'.2 = p.2 ∧ ∃ i β, 0 ≤ β ∧ β ≤ 1 ∧ p'.1 i = partWay (p.1 i) (p.2 i) β ∧ ∀ j, j ≠ i → p'.1 j = p.1 j) ∨
  (p'.1 = p.1 ∧ ∃ i, p.2 i = p.1 i ∧ (∀ j, j ≠ i → p'.2 j = p.2 j) ∧
    ∃ Q σ s, Sight (lower (p.1 i).2 p.1) col i Q ∧ GridStep σ n (palette col) Q (p.1 i).1 s ∧ Toward q (p.1 i) (p'.2 i) s)

theorem sight_ex (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (i : Fin n) (v : ℝ) : ∃ Q, Sight (lower v x) col i Q :=
  ⟨(Finset.univ.erase i).image fun j => (lower v x j, col j), fun q => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j, (Finset.mem_erase.1 hj).1, h.symm⟩,
      fun ⟨j, hj, h⟩ => ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, h.symm⟩⟩⟩

/-- Moving inside the column of the base, or up and down, keeps the cells. -/
theorem cells_move (hn : 5 ≤ n) (hc : Cells x e) {z : ℝ × ℝ}
    (h : z.1 = (x i).1 ∨ Leads x 0 i ∧ |z.1| ≤ 1 / 2) : Cells (Function.update x i z) e := fun j => by
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    rcases h with h | ⟨hl, h⟩
    · rw [h]; exact hc j
    · obtain ⟨hb, h0⟩ := (lead_iff hn hc).1 hl
      refine .inl ⟨h0 ▸ hb, ?_⟩
      rw [← h0]
      unfold Wide
      rw [ite_eq_left rfl]; exact h
  · rw [Function.update_of_ne hj]; exact hc j

/-- **A wrong deep target for any follower**, by four events of the literal program, for every odd `n ≥ 5`.  All other followers
are on their rows under `Ξ`, `f` has an old target `η` below `Ξ`, `0 < η ≤ 1/10`, and the leader rests on the ray to
the signal point of `f`, at the depth of the signal point for a smaller rank `k`.  Then `f` moves to its old target, the leader
looks and breaks outwards, it passes the signal point for `k`, and `f` looks: its target is the row of rank `k`, not its own. -/
theorem wrong_call (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hfl : f ≠ l) {k : ℕ} (h1 : 1 ≤ k)
    (hkr : k < rk (palette col) (col f)) (hη : 0 < η ∧ η ≤ 1 / 10) (hyf : y f = ((x f).1, Ξ - η))
    (hg : ∀ g, g ≠ l → g ≠ f → (x g).2 = rowOf col Ξ g) (h2 : ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ k)
    (hyl : y l = x l) {t : ℝ} (ht : 0 < t) (hray : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x f).1 (rk (palette col) (col f))) t)
    (hdep : (x l).2 = (sig n (palette col).card 0 Ξ (x f).1 k).2) (q : ℝ) :
    ∃ x' y', Relation.ReflTransGen (Event col q) (x, y) (x', y') ∧
      x' f = ((x f).1, Ξ - η) ∧ y' f = ((x f).1, row Ξ k) ∧ (y' f).2 ≠ rowOf col Ξ f ∧
      (∀ g, g ≠ l → g ≠ f → x' g = x g ∧ y' g = y g) ∧ x' l = sig n (palette col).card 0 Ξ (x f).1 k := by
  have fi := inner_of_ne ho hn hc hl hfl
  obtain ⟨s, a, d, a', d', hs, a0, a1, a2, d0, d1, d2, hsig⟩ :=
    sig_less ho (onCol_of hn hc fi) (foll_of fi) h1 hkr (rk_le _ _)
  obtain ⟨sk, sr⟩ := hsig Ξ
  rw [sk] at hdep ⊢
  have hdep : (x l).2 = Ξ - d := hdep
  rw [sr] at hray
  have r1 : (x l).1 = s * (t * a') := by rw [hray]; show 0 + t * (s * a' - 0) = _; ring
  have r2 : t * d' = d := by
    have : (x l).2 = Ξ + t * (Ξ - d' - Ξ) := by rw [hray]; rfl
    linarith
  have t1 : t < 1 := by
    by_contra h
    nlinarith
  have ta : 0 < t * a' ∧ t * a' < a := ⟨mul_pos ht a0, by nlinarith⟩
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsign : Real.sign (x l).1 = s := by
    rw [r1]
    rcases hs with rfl | rfl
    · rw [one_mul]; exact Real.sign_of_pos ta.1
    · exact Real.sign_of_neg (by linarith [ta.1])
  have habs : ∀ z : ℝ, 0 ≤ z → |s * z| = z := fun z hz => by
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_nonneg hz]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg hz]
  have circ : (s * a) ^ 2 + (Ξ - d - Ξ) ^ 2 = 1 / 9 := by
    have := (SevenRow.sig_circle ho (onCol_of hn hc fi) (foll_of fi) h1 (hkr.le.trans (rk_le _ _)) Ξ).1
    rwa [sk] at this
  -- the states
  let x₁ := Function.update x f ((x f).1, Ξ - η)
  let y₁ := Function.update y l (s / 2, Ξ - d)
  let x₂ := Function.update x₁ l (s * a, Ξ - d)
  let y₂ := Function.update y₁ f ((x f).1, row Ξ k)
  have x1f : x₁ f = ((x f).1, Ξ - η) := Function.update_self ..
  have x1 : ∀ g, g ≠ f → x₁ g = x g := fun g h => Function.update_of_ne h ..
  have x2l : x₂ l = (s * a, Ξ - d) := Function.update_self ..
  have x2 : ∀ g, g ≠ l → x₂ g = x₁ g := fun g h => Function.update_of_ne h ..
  have y1l : y₁ l = (s / 2, Ξ - d) := Function.update_self ..
  have y1 : ∀ g, g ≠ l → y₁ g = y g := fun g h => Function.update_of_ne h ..
  have hc1 : Cells x₁ e := cells_move hn hc (.inl rfl)
  have hl1 : Leads x₁ 0 l := ⟨hl.1, by rw [x1 l hfl.symm]; exact hl.2⟩
  have hc2 : Cells x₂ e := cells_move hn hc1 (.inr ⟨hl1, by
    show |s * a| ≤ 1 / 2
    rw [habs a (by linarith)]; linarith⟩)
  have hl2 : Leads x₂ 0 l := by
    refine ⟨hl.1, ?_⟩
    rw [x2l]; unfold Wide; rw [ite_eq_left rfl]
    show |s * a| ≤ 1 / 2
    rw [habs a (by linarith)]; linarith
  have x2f : x₂ f = ((x f).1, Ξ - η) := (x2 f hfl).trans x1f
  have hrow : row Ξ k ≤ Ξ - 3 / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast h1
    show Ξ - ((k : ℝ) + 1 / 2) ≤ _; linarith
  refine ⟨x₂, y₂, ?_, x2f, Function.update_self .., ?_, fun g h h' => ⟨by rw [x2 g h, x1 g h'], ?_⟩, x2l⟩
  · -- 1. the old move
    have E1 : Event col q (x, y) (x₁, y) := .inl ⟨rfl, f, 1, zero_le_one, le_rfl, by
      show x₁ f = partWay (x f) (y f) 1
      rw [x1f, hyf]; unfold partWay; exact Prod.ext (by simp) (by simp), fun j hj => x1 j hj⟩
    -- 2. the leader looks
    have E2 : Event col q (x₁, y) (x₁, y₁) := by
      refine .inr ⟨rfl, l, by show y l = x₁ l; rw [hyl, x1 l hfl.symm], fun j hj => y1 j hj, ?_⟩
      obtain ⟨Q, hQ⟩ := sight_ex x₁ col l (x₁ l).2
      have xl := x1 l hfl.symm
      refine ⟨Q, 1, _, hQ, breaks_out (Ξ := Ξ) (f := f) ho hn hc1 hl1 ?_ hfl ?_ (fun g h h' => ?_) ?_ ?_ hQ, 1, zero_le_one, le_rfl, ?_,
        .inl rfl⟩
      · dsimp only; rw [xl, r1]; exact mul_ne_zero hs0 ta.1.ne'
      · dsimp only; rw [x1f]; constructor
        · show Ξ - 1 / 10 ≤ Ξ - η; linarith [hη.2]
        · show Ξ - η < Ξ; linarith [hη.1]
      · dsimp only; rw [x1 g h']; exact hg g h h'
      · dsimp only; rw [xl, hdep]; constructor <;> linarith
      · dsimp only; rw [xl, hdep, r1]
        have : (s * (t * a')) ^ 2 < (s * a) ^ 2 := by
          rw [mul_pow s, mul_pow s, hs2, one_mul, one_mul]
          exact pow_lt_pow_left₀ ta.2 ta.1.le two_ne_zero
        linarith
      · show y₁ l = partWay (x₁ l) (Real.sign (x₁ l).1 / 2, 0 + (x₁ l).2) 1
        rw [y1l, xl, hsign, hdep]; unfold partWay; exact Prod.ext (by simp) (by simp)
    -- 3. the leader passes the signal point
    have E3 : Event col q (x₁, y₁) (x₂, y₁) := by
      have den : 0 < 1 / 2 - t * a' := by linarith [ta.2]
      refine .inl ⟨rfl, l, (a - t * a') / (1 / 2 - t * a'), div_nonneg (by linarith [ta.2]) den.le,
        (div_le_one den).2 (by linarith), ?_, fun j hj => x2 j hj⟩
      show x₂ l = partWay (x₁ l) (y₁ l) _
      rw [x2l, y1l, x1 l hfl.symm]
      refine Prod.ext ?_ ?_
      · show s * a = (x l).1 + _ * (s / 2 - (x l).1)
        have h := div_mul_cancel₀ (a - t * a') den.ne'
        rw [r1]
        linear_combination (-s) * h
      · show Ξ - d = (x l).2 + _ * (Ξ - d - (x l).2)
        rw [hdep]; ring
    -- 4. the follower looks
    have E4 : Event col q (x₂, y₁) (x₂, y₂) := by
      refine .inr ⟨rfl, f, by show y₁ f = x₂ f; rw [y1 f hfl, x2f, hyf], fun j hj => Function.update_of_ne hj .., ?_⟩
      obtain ⟨Q, hQ⟩ := sight_ex x₂ col f (x₂ f).2
      have e1 : (x₂ f).1 = (x f).1 := by rw [x2f]
      have e2 : (x₂ f).2 = Ξ - η := by rw [x2f]
      refine ⟨Q, 1, _, hQ, obeys_any (Ξ := Ξ) (k := k) ho hn hc2 hl2 hfl ⟨h1, hkr.le.trans (rk_le _ _)⟩ (by rw [x2l, e1, sk]) ?_
        (fun g h h' => .inl (by rw [x2 g h, x1 g h']; exact hg g h h')) h2 hQ, 1, zero_le_one, le_rfl, ?_, .inl rfl⟩
      · rw [e2]; constructor <;> linarith [hη.1, hη.2]
      · show y₂ f = partWay (x₂ f) ((x₂ f).1, row Ξ k - (x₂ f).2 + (x₂ f).2) 1
        rw [show y₂ f = ((x f).1, row Ξ k) from Function.update_self .., x2f]
        unfold partWay; exact Prod.ext (by simp) (by simp)
    exact (((Relation.ReflTransGen.single E1).tail E2).tail E3).tail E4
  · rw [show y₂ f = ((x f).1, row Ξ k) from Function.update_self ..]
    show Ξ - ((k : ℝ) + 1 / 2) ≠ Ξ - ((rk (palette col) (col f) : ℕ) + 1 / 2)
    have : (k : ℝ) < (rk (palette col) (col f) : ℕ) := by exact_mod_cast hkr
    intro h; linarith
  · rw [show y₂ g = y₁ g from Function.update_of_ne h' .., y1 g h]

/-! ## Five robots: the wrong target is not next to the middle -/

/-- The colours of the columns `-2, -1, 0, 1, 2`. -/
def hue : Fin 5 → Fin 2 := ![0, 1, 0, 0, 1]

theorem palette_hue : palette hue = Finset.univ := by decide

theorem rk_hue : rk (palette hue) (hue 4) = 2 ∧ rk (palette hue) (hue 1) = 2 := by
  constructor <;> rw [palette_hue] <;> decide

theorem five_half : half 5 = 2 := by unfold half; norm_num

theorem base_five (b : ℝ) : Base 5 b ↔ b = 0 := base_odd (by decide)

/-- **"Wrong deep targets only next to the middle" is false**, already for `n = 5` and two colours, however small the old move
`η` is.  The row is `0`.  At the start all followers but one are on their rows, that one rests on `0` with the old target `-η`, and
the leader rests on the ray to its signal point.  Four events of the literal program later the follower in column `2` has a
pending target `-3/2`, more than `1/10` below the row, and its own row is `-5/2`. -/
theorem not_next_to_middle {η : ℝ} (hη : 0 < η ∧ η ≤ 1 / 10) (q : ℝ) :
    ∃ (x y x' y' : Fin 5 → ℝ × ℝ) (l f : Fin 5), Cells x (Equiv.refl _) ∧ Leads x 0 l ∧ f ≠ l ∧ y l = x l ∧
      x f = (2, 0) ∧ y f = (2, -η) ∧ (∀ g, g ≠ l → g ≠ f → (x g).2 = rowOf hue 0 g ∧ y g = x g) ∧
      Relation.ReflTransGen (Event hue q) (x, y) (x', y') ∧ |(x' f).1| = 2 ∧ (x' f).2 = -η ∧
      (y' f).2 = -(3 / 2) ∧ rowOf hue 0 f = -(5 / 2) := by
  have ho : Odd 5 := by decide
  have onc : OnCol 5 (2 : ℝ) := ⟨4, by norm_num, by rw [five_half]; norm_num⟩
  have fo : Foll 5 (2 : ℝ) := fun b hb hN => by
    rw [(base_five b).1 hb] at hN
    unfold Near at hN; norm_num at hN
  have hcard : (palette hue).card = 2 := by rw [palette_hue]; decide
  obtain ⟨s, a, d, a', d', hs, a0, a1, a2, d0, d1, d2, hsig⟩ := sig_less ho onc fo (κ := 2) (k := 1) (r := 2) le_rfl (by norm_num) le_rfl
  have d'0 : 0 < d' := d0.trans d1
  set P : ℝ × ℝ := onWay 0 0 (sig 5 2 0 0 2 2) (d / d') with hP
  have P1 : P.1 = d / d' * (s * a') := by rw [hP, (hsig 0).2]; show 0 + d / d' * (s * a' - 0) = _; ring
  have P2 : P.2 = 0 - d := by
    rw [hP, (hsig 0).2]; show 0 + d / d' * (0 - d' - 0) = _
    field_simp; ring
  have Pw : Wide P.1 0 := by
    unfold Wide
    rw [ite_eq_left rfl, P1, abs_mul, abs_of_pos (div_pos d0 d'0)]
    have : |s * a'| = a' := by rcases hs with rfl | rfl <;> simp [abs_of_pos a0]
    rw [this]
    have : d / d' < 1 := (div_lt_one d'0).2 d1
    nlinarith
  let x : Fin 5 → ℝ × ℝ := ![(-2, rowOf hue 0 0), (-1, rowOf hue 0 1), P, (1, rowOf hue 0 3), (2, 0)]
  let y : Fin 5 → ℝ × ℝ := Function.update x 4 (2, 0 - η)
  have hc : Cells x (Equiv.refl _) := by
    intro j
    unfold FCol
    rw [five_half]
    fin_cases j
    · exact .inr ⟨fun h => by have := (base_five _).1 h; norm_num at this, by show (-2 : ℝ) = _; norm_num⟩
    · exact .inr ⟨fun h => by have := (base_five _).1 h; norm_num at this, by show (-1 : ℝ) = _; norm_num⟩
    · refine .inl ⟨(base_five _).2 (by norm_num), ?_⟩
      show Wide P.1 _
      convert Pw using 1; norm_num
    · exact .inr ⟨fun h => by have := (base_five _).1 h; norm_num at this, by show (1 : ℝ) = _; norm_num⟩
    · exact .inr ⟨fun h => by have := (base_five _).1 h; norm_num at this, by show (2 : ℝ) = _; norm_num⟩
  have hl : Leads x 0 2 := ⟨(base_five _).2 rfl, Pw⟩
  have others : ∀ g : Fin 5, g ≠ 2 → g ≠ 4 → (x g).2 = rowOf hue 0 g := by
    intro g h1 h3
    fin_cases g
    · rfl
    · rfl
    · exact absurd rfl h1
    · rfl
    · exact absurd rfl h3
  have r4 := rk_hue.1
  obtain ⟨x', y', hrun, e1, e2, -, -, -⟩ := wrong_call (x := x) (y := y) (f := 4) (l := 2) (Ξ := 0) (η := η) (col := hue) (k := 1)
    (t := d / d') ho le_rfl hc hl (by decide) le_rfl (by rw [r4]; norm_num) hη (Function.update_self ..) others
    ⟨1, by decide, by decide, by rw [rk_hue.2]; norm_num⟩ (Function.update_of_ne (by decide) ..) (div_pos d0 d'0)
    (by rw [r4, hcard]; rfl) (by
      rw [hcard]
      show P.2 = (sig 5 2 0 0 2 1).2
      rw [(hsig 0).1]; exact P2) q
  refine ⟨x, y, x', y', 2, 4, hc, hl, by decide, Function.update_of_ne (by decide) .., rfl, ?_, fun g h1 h3 =>
    ⟨others g h1 h3, Function.update_of_ne h3 ..⟩, hrun, ?_, ?_, ?_, ?_⟩
  · rw [show y 4 = (2, 0 - η) from Function.update_self .., zero_sub]
  · rw [e1]; show |(2 : ℝ)| = 2; norm_num
  · rw [e1]; exact zero_sub η
  · rw [e2]; show (0 : ℝ) - ((1 : ℕ) + 1 / 2) = _; norm_num
  · show (0 : ℝ) - ((rk (palette hue) (hue 4) : ℕ) + 1 / 2) = _
    rw [r4]; norm_num

/-! ## The number behind five robots -/

/-- For `n = 5` and five colours (`τ = π/25`) the cheapest way found to free the common height costs
`(sin 6τ - sin 3τ) / 3`.  **It is more than the `1/10` that old targets allow**, by less than `6/1000`. -/
theorem five_margin : 1 / 10 < (Real.sin (6 * (Real.pi / 25)) - Real.sin (3 * (Real.pi / 25))) / 3 := by
  have h := Real.sin_sub_sin (6 * (Real.pi / 25)) (3 * (Real.pi / 25))
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have a := Real.sin_gt_sub_cube (x := 3 * Real.pi / 50) (by positivity)
  have b := Real.one_sub_sq_div_two_le_cos (x := 9 * Real.pi / 50)
  rw [show (6 * (Real.pi / 25) - 3 * (Real.pi / 25)) / 2 = 3 * Real.pi / 50 by ring,
    show (6 * (Real.pi / 25) + 3 * (Real.pi / 25)) / 2 = 9 * Real.pi / 50 by ring] at h
  have a' : (1866 / 10000 : ℝ) < Real.sin (3 * Real.pi / 50) := by
    have : (3 * Real.pi / 50) ^ 3 ≤ (189 / 1000) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    norm_num at this ⊢; linarith
  have b' : (8392 / 10000 : ℝ) < Real.cos (9 * Real.pi / 50) := by
    have : (9 * Real.pi / 50) ^ 2 ≤ (567 / 1000) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    norm_num at this ⊢; linarith
  rw [h]
  nlinarith [mul_pos (sub_pos.2 a') (sub_pos.2 b')]

end SevenColumnFirst

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
