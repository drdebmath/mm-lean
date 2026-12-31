module

public import MobilityMatters.Survey.Separation.Async.SevenLooseRun

@[expose] public section

/-!
# Loose even teams: the time outside the breaks (our revised program, seventh revision)

Hub task 7434, after task 7427 (`SevenLooseRun`).  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals, p. 188), never about the printed program: nothing here says that the
paper is right or wrong.  No survey row is booked.

`SevenLooseRun.two_heights` is an admitted run of six robots in which two followers are called under two heights while the start is open.  There the leaders
have a break as pending target.  This file looks at the other times: the leaders rest.  All general theorems are for **every even team of at least six robots with at least
two colours** (`Even r α c e`, `6 ≤ n`), so for `n = 6` too; `Loose` is not used.

## Results

* `one_call_height`: while the leaders rest (`Quiet r α c s T`: at `s` no leader has a pending move, no leader looks in `[s, T)`), all calls that are obeyed
  (the follower looks and gets a new target) are under **one height**.  The followers may have old moves pending, of any origin.
* `rest_or_sent`: if at `s` **all** robots rest, the leaders are inside (`Inside`) and rest up to `T`, then at each time of `[s, T]` a follower
  either rests at its place of `s`, or it was called by its resting leader under a height `X` for a rank `k`: its target is not below row `k` under `X`, and it is
  between its target and `X`.  `sent_one`: one follower of each half at most is sent.
* `over_of_view`: if a leader has a sound view then (`Snd`, for some own colour), the start is over, or the places are `Rows`: all followers rest on their rows
  under some `X` and the other leader `l'` is on its base column at a height other than `X`.
* `over_or_breaks`: from such a rest, within one epoch, `Found`: the start is over, or a leader breaks (`Breaks`: it looks, no own colour makes its view sound, and
  it sees neither a homecoming nor a complete break), or `l'` looks in the places `Rows` and stood on its base column at `s`.
* `idle_start`: from idle robots with both leaders inside and off their base columns, in the first epoch the start gets over or a leader breaks.
* `heights_need_break`: the run of `two_heights` has all hypotheses of `idle_start` (so they are not empty), and in it a leader breaks at a time `v ≤ u`,
  up to which the leaders rest; `u` is the time of the second call.  So "the leaders rest" cannot be dropped from `one_call_height`.

## Why

A signal point under `Z` is at the distance `1/3` from `(b, Z)` and on the inner side.  A sound view with the height `Y` puts the leader on a ray under `Y`, so within `1/3` of
`(b, Y)`.  Hence `Y ≤ Z` (`reach_high`): the height of an exact signal is the largest one that fits the place.  With both leaders at rest, two calls in different halves
each bound the other (`call_le`); in one half a place is the signal for one follower only (`SevenPoor.sig_eq`).  A follower that obeys has an open gate,
so a sound view exists (`gate_of_move`).  For `over_of_view`, the equality case says that a call seen as sound is for the true rank of the follower
(`true_rank`), so its target is above its true row; then the places and targets are a service or a final phase, which is `Clean`.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| Item 1, times at which the leaders rest: `one_call_height` (`D : Even`, `hn : 6 ≤ n`, `h : Quiet`; `hi`, `hj` the two obeyed calls) | PROVED here, for our revised program |
| `rest_or_sent` (`D : Duo`, `h : Quiet`, `hI : Inside`, `h0` all robots rest at `s`) | PROVED here |
| `over_of_view` (`D : Duo`, `hn : 6 ≤ n`, `h : Quiet`, `h0` all rest at `s`, `hoff` one leader off its base column, `hp`, `hS : Snd` the sound view) | PROVED here |
| `first_look`, `over_or_breaks` (`D`, `hn`, `h0`, `hI : Inside`; `hv`, `hlk` a later leader *Look*, or `E : r.Epoch s T`) | PROVED here |
| `idle_start` (`D`, `hn`, `hr : EAdmitted`, `hF : IsFrame`, `hI : Inside`, `hoff` the other leader off its base column) | PROVED here |
| `heights_need_break` (`hδ : 0 < δ`) | PROVED here; one team, one start |
| Item 1 when a leader makes a move that is no break, or for followers that still move at `s` (`over_of_view`, `over_or_breaks`) | OPEN |
| Item 2, an open idle start of a `Loose` team of six gets over in time | NOT PROVED: after a break nothing is said here, and breaks could come again |
| Rests with both leaders on their base columns, or with a leader outside | NOT PROVED here |
| Item 3, an analogue of `two_heights` for `n = 8` | OPEN; nothing is proved here, and it was not searched |
| Theorem 2 of the paper | NOT STATED here |

**Search.**  A C++ copy of our rules, aimed at leaders seen in transit (all robots are moved along their legs to places that fit one height, then one looks), `n = 6`:
294002 runs with two or three colours, about 2.5 CPU-minutes.  It does find runs with two heights, 12 of them, all during a break.  It found none after the
breaks and the moves pending from them had ended, and all runs got over within 9 epochs, with at most 2 returns.  Hits are rare, so these zeros are **weak evidence**.
The theorems do not use the search.

## What still separates this from the row

* One break must be followed to the next time at which all robots rest, or to the end, and the number of breaks must be bounded.
* The moves of the leaders on their rays between two rests: there the leaders do not rest and `one_call_height` does not apply.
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

namespace SevenLooseOver

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (sign_sq offs_end)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenCalls (Even)
open SevenRowGroups (Fol colOf Shows fol_iff at_col on_col ne_zero foll_far sig_point sig_shift offs_base)
open SevenRowsNear (sig_right)
open SevenSeenInside (seenBy)
open SevenPoor (In one_height sig_eq gate_shows)

/-! ## One leader place, read under several heights -/

section grid

variable {n m : ℕ} {x x' y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b b' v X Y Z ρ : ℝ} {i i' j l p f : Fin n}
  {k k' : ℕ} {S S' : GridView m} {K : Finset (Fin m)} {a : Fin m} {z : ℝ × ℝ}

/-- A signal point is at most `1/3` from its base point. -/
theorem sig_disc (hb0 : b ≠ 0) (κ : ℕ) (Y u : ℝ) (k : ℕ) :
    (offs b (sig n κ b Y u k).1) ^ 2 + ((sig n κ b Y u k).2 - Y) ^ 2 ≤ 1 / 9 := by
  rw [offs_end hb0]
  unfold sig
  simp only
  have h1 := sign_sq hb0
  have h2 : Real.sign (u - b) * Real.sign (u - b) ≤ 1 := by
    rcases Real.sign_apply_eq (u - b) with h | h | h <;> rw [h] <;> norm_num
  have h3 := Real.sin_sq_add_cos_sq (ang n κ b u k)
  have h4 := sq_nonneg (Real.cos (ang n κ b u k))
  have e1 : (Real.sign b * (b + Real.sign (u - b) * (Real.cos (ang n κ b u k) / 3) - b)) ^ 2 +
      (Y - Real.sin (ang n κ b u k) / 3 - Y) ^ 2 = (Real.sign b * Real.sign b) * (Real.sign (u - b) * Real.sign (u - b)) *
        Real.cos (ang n κ b u k) ^ 2 / 9 + Real.sin (ang n κ b u k) ^ 2 / 9 := by ring
  rw [e1, h1, one_mul]
  nlinarith

/-- So is every place that `Reach` allows, and a place at the full distance is a signal point. -/
theorem reach_disc (hb0 : b ≠ 0) (h : Reach n K S b Y z) : (offs b z.1) ^ 2 + (z.2 - Y) ^ 2 ≤ 1 / 9 ∧
    ((offs b z.1) ^ 2 + (z.2 - Y) ^ 2 = 1 / 9 → ∃ q ∈ S, Foll n q.1.1 ∧ Own b q.1.1 ∧ z = sigOf n K b Y q) := by
  rcases h with rfl | ⟨q, hq, hf, ho, ⟨s, s0, s1, e1, e2⟩, -⟩
  · simp only
    rw [offs_base hb0]
    exact ⟨by norm_num, fun h => by norm_num at h⟩
  · have h1 : (offs b (sigOf n K b Y q).1) ^ 2 + ((sigOf n K b Y q).2 - Y) ^ 2 ≤ 1 / 9 := sig_disc hb0 ..
    have e3 : offs b z.1 = s * offs b (sigOf n K b Y q).1 := by rw [offs_end hb0, offs_end hb0, e1]; ring
    have e4 : (offs b z.1) ^ 2 + (z.2 - Y) ^ 2 = s ^ 2 * ((offs b (sigOf n K b Y q).1) ^ 2 + ((sigOf n K b Y q).2 - Y) ^ 2) := by
      rw [e3, e2]; ring
    have h0 : 0 ≤ (offs b (sigOf n K b Y q).1) ^ 2 + ((sigOf n K b Y q).2 - Y) ^ 2 := by positivity
    have s2 : s ^ 2 ≤ 1 := by nlinarith
    refine ⟨by rw [e4]; nlinarith, fun h => ⟨q, hq, hf, ho, ?_⟩⟩
    rw [e4] at h
    have h2 : 1 ≤ s ^ 2 := by nlinarith
    have h3 : s = 1 := by nlinarith
    rw [h3, one_mul] at e1 e2
    exact Prod.ext (by linarith) (by linarith)

/-- **The height of a signal is the largest one**: a leader exactly on a signal point under `Z` is reached only under heights `Y ≤ Z`. -/
theorem reach_high (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hi : In e b i) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hz : z = sig n (palette col).card b Z (colOf e i) k) (h : Reach n K S b Y z) : Y ≤ Z := by
  obtain ⟨-, a2, -, a4⟩ := sig_point (Ξ := Z) hn hodd hb (on_col i) hi.2 (foll_far hi.1 hb) k1 k2
  rw [← hz] at a2 a4
  have h1 := (reach_disc (ne_zero hn hodd hb) h).1
  by_contra hno
  push Not at hno
  nlinarith

/-- In a sound view a leader on the inner side of its base line is on a ray. -/
theorem view_reach (hb0 : b ≠ 0) (hl : Leads x b l) (h0 : offs b (x l).1 < 0) (hV : Shows col x j v S)
    (hX : InService n (palette col) S Y ∨ InFinal n (palette col) S Y) : Reach n (palette col) S b Y ((x l).1, (x l).2 - v) := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  have hne : (x l).1 ≠ b := fun h => by rw [h, offs_base hb0] at h0; exact lt_irrefl _ h0
  rcases hX with hX | hX
  · exact hX.2.2 b hl.1 _ hcS hl.2
  · rcases hX.2 b hl.1 _ hcS hl.2 with h | h | h | ⟨-, h | h⟩
    · exact absurd h.2.1 hne
    · exact absurd (congrArg Prod.fst h) hne
    · exact absurd h.1 hne
    · exact h
    · exact absurd h.2.1 hne

theorem called_neg (hn : 5 ≤ n) (hodd : ¬ Odd n) (H : SevenPoor.Called e col x b i X k) (hl : x l = sig n (palette col).card b X (colOf e i) k) :
    offs b (x l).1 < 0 := by
  rw [hl]; exact (sig_point hn hodd H.base (on_col i) H.mem.2 (foll_far H.mem.1 H.base) H.pos H.le).1

/-- **Of two calls the first is not higher**, if some robot has a sound view of the places `x` of the first one, and the leaders have the same places at
the second one.  The followers may be anywhere at the second one. -/
theorem call_le (hn : 6 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hc' : Cells x' e) (H : SevenPoor.Called e col x b i X k) (H' : SevenPoor.Called e col x' b' i' Z k')
    (hx : ∀ β q, Leads x β q → x' q = x q) (hV : Shows col x j v S) (hP : ∀ q ∈ S, q.2 ∈ palette col)
    (hX : InService n (palette col) S Y ∨ InFinal n (palette col) S Y) : X ≤ Z := by
  have h5 : 5 ≤ n := by omega
  obtain ⟨q, hq, hqx⟩ := H'.lead
  have hq' : Leads x b' q := Settle.same_lead h5 hc' hc hq
  have h0 := called_neg h5 hodd H' hqx
  rw [hx b' q hq'] at hqx h0
  obtain rfl := one_height hn hodd hc H hV hP hX
  have h1 := reach_high h5 hodd H'.base H'.mem H'.pos H'.le (Z := Z - v) (by rw [sig_shift, ← hqx]) (view_reach (ne_zero h5 hodd H'.base) hq' h0 hV hX)
  linarith

/-- A called follower that gets a new target has an open gate: some view of the places is sound. -/
theorem gate_of_move (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (H : SevenPoor.Called e col x b i X k) (hT : Turn col x i ρ z) (hz : z ≠ x i) :
    ∃ S Y, Shows col x i (x i).2 S ∧ (∀ q ∈ S, q.2 ∈ palette col) ∧ (InService n (palette col) S Y ∨ InFinal n (palette col) S Y) := by
  obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, rfl, -⟩ := hT
  obtain ⟨l, hl, hlx⟩ := H.lead
  have h0 := called_neg hn hodd H hlx
  by_cases hG : Gate n (palette col) Q (x i).1
  · obtain ⟨S, hV, ⟨-, Y, hX⟩, hP⟩ := gate_shows hQ hG
    exact ⟨S, Y, hV, hP, hX⟩
  · exfalso
    rcases SevenCalls.closed_rule hG hQ hs ((fol_iff hn hc).1 H.mem.1) with rfl | ⟨h, hW, -⟩
    · exact hz (SevenSpan.way_self (x i) β)
    · have := (hW.1 b l hl).1
      linarith

theorem seen_mem (ha : a ∈ palette col) : ∀ q ∈ seenBy col x p a, q.2 ∈ palette col := by
  intro q hq
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  simp only
  split_ifs
  · exact ha
  · exact mem_palette col j

theorem seen_foll (h : Team x col e) (hp : Leads x b p) : ∀ q ∈ seenBy col x p a, Foll n q.1.1 → ∃ j, q = (x j, col j) ∧ Fol e j := by
  intro q hq hf
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  have hj : j ≠ p := fun e' => h.not_foll hp (e' ▸ hf)
  exact ⟨j, by rw [ite_eq_right hj], h.foll_iff.1 hf⟩

/-- **A sound view of a leader fixes the rank of a call**: it is the rank of the called follower. -/
theorem true_rank (h : Team x col e) (hodd : ¬ Odd n) (hc : Cells x e) (hp : Leads x b' p) (H : SevenPoor.Called e col x b i X k)
    (hl : x l = sig n (palette col).card b X (colOf e i) k) (hR : Reach n (palette col) (seenBy col x p a) b X (x l)) :
    k = rk (palette col) (col i) := by
  have hb0 := ne_zero h.n5 hodd H.base
  obtain ⟨-, -, -, a4⟩ := sig_point (Ξ := X) h.n5 hodd H.base (on_col i) H.mem.2 (foll_far H.mem.1 H.base) H.pos H.le
  rw [← hl] at a4
  obtain ⟨q, hq, hf, ho, hz⟩ := (reach_disc hb0 hR).2 (by linear_combination a4)
  obtain ⟨j, rfl, hj⟩ := seen_foll h hp q hq hf
  have ho : Own b (x j).1 := ho
  have hz : x l = sig n (palette col).card b X (x j).1 (rk (palette col) (col j)) := hz
  rw [at_col h.n5 hc hj] at ho hz
  obtain ⟨-, rfl, e3⟩ := sig_eq H.base H.mem ⟨hj, ho⟩ ⟨H.pos, H.le⟩ ⟨rk_pos (mem_palette col j), rk_le _ _⟩ (hl.symm.trans hz)
  exact e3

/-- The leader `l` is off its base column on the inner side: no homecoming and no complete break. -/
theorem no_home (hin : ∀ β q, Leads x β q → offs β (x q).1 ≤ 0) (hodd : ¬ Odd n) (hn : 5 ≤ n) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, -, h2, β, q, hq, hne⟩
  have h1 := (h2 β q hq).1.1
  have h3 := hin β q hq
  have hβ := ne_zero hn hodd hq.1
  have h4 : offs β (x q).1 = 0 := le_antisymm h3 h1
  exact hne (SevenOver.offs_zero h4)

theorem no_wait (hl : Leads x b l) (hin : ∀ β q, Leads x β q → offs β (x q).1 ≤ 0) : ¬ ∃ H, WaitX x H := by
  rintro ⟨H, h1, -⟩
  have := (h1 b l hl).1
  linarith [hin b l hl]

end grid

/-! ## Runs in which the leaders rest -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s t T : ℕ}

/-- From `s` on no leader looks before `T`, and at `s` no leader has a pending move. -/
structure Quiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop where
  rest : ∀ β q, Leads (plc r α c s) β q → tgt r α c s q = plc r α c s q
  look : ∀ u, s ≤ u → u < T → ∀ β q, Leads (plc r α c u) β q → ¬ r.Looks u q

/-- The leaders keep their places. -/
theorem Quiet.keeps (h : Quiet r α c s T) (D : Duo r α c e b b' l l') : ∀ u, s ≤ u → u ≤ T → ∀ β q, Leads (plc r α c s) β q →
    plc r α c u q = plc r α c s q ∧ tgt r α c u q = plc r α c s q := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact fun _ β q hq => ⟨rfl, h.rest β q hq⟩
  | succ u hu ih =>
    intro huT β q hq
    obtain ⟨h1, h2⟩ := ih (by omega) β q hq
    rcases D.one u q with ⟨β', -, -, e1, e2⟩ | ⟨hk, -⟩
    · exact ⟨by rw [e1, h1, h2, mix_self], by rw [e2, h2]⟩
    · exact absurd hk (h.look u hu (by omega) β q (Settle.same_lead D.n5 (D.cells s) (D.cells u) hq))

theorem duo (D : Even r α c e) : ∃ b b' l l', Duo r α c e b b' l l' := by
  obtain ⟨l, hl⟩ := SevenPoor.exists_lead D.n5 (D.cells 0) D.even ((base_even D.even).2 (.inl rfl))
  obtain ⟨b, l', h⟩ := SevenCalledBack.duo_of D hl
  exact ⟨_, _, _, _, h⟩

/-- **While the leaders rest all calls are under one height**, for every even team of at least six robots.  The followers may have old moves pending, of
any origin; a call counts if the follower gets a new target. -/
theorem one_call_height (D : Even r α c e) (hn : 6 ≤ w.1.n) (h : Quiet r α c s T) {t u : ℕ} (ht : s ≤ t ∧ t < T) (hu : s ≤ u ∧ u < T)
    {i j : Fin w.1.n} {β β' X Z : ℝ} {k k' : ℕ}
    (hi : r.Looks t i ∧ SevenPoor.Called e w.1.col (plc r α c t) β i X k ∧ tgt r α c (t + 1) i ≠ plc r α c t i)
    (hj : r.Looks u j ∧ SevenPoor.Called e w.1.col (plc r α c u) β' j Z k' ∧ tgt r α c (u + 1) j ≠ plc r α c u j) : X = Z := by
  obtain ⟨b, b', l, l', D'⟩ := duo D
  have key : ∀ {t u : ℕ} {i j : Fin w.1.n} {β β' X Z : ℝ} {k k' : ℕ}, (s ≤ t ∧ t < T) → (s ≤ u ∧ u < T) →
      (r.Looks t i ∧ SevenPoor.Called e w.1.col (plc r α c t) β i X k ∧ tgt r α c (t + 1) i ≠ plc r α c t i) →
      SevenPoor.Called e w.1.col (plc r α c u) β' j Z k' → X ≤ Z := by
    intro t u i j β β' X Z k k' ht hu ⟨h1, h2, h3⟩ h4
    obtain ⟨S, Y, hV, hP, hX⟩ := gate_of_move D.n5 D.even (D.cells t) h2 (D'.look h1).2.2 h3
    refine call_le hn D.even (D.cells t) (D.cells u) h2 h4 (fun β q hq => ?_) hV hP hX
    have hq := Settle.same_lead D.n5 (D.cells t) (D.cells s) hq
    exact ((h.keeps D' u hu.1 hu.2.le β q hq).1).trans ((h.keeps D' t ht.1 ht.2.le β q hq).1).symm
  exact le_antisymm (key ht hu hi hj.2.1) (key hu ht hj hi.2.1)

/-! ## All robots rest: what the first *Look* of a leader sees -/

/-- The follower `f` was called after `s`, by a leader that rests: under `X`, for the rank `k`. -/
def Sent (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (s u : ℕ) (f : Fin w.1.n) : Prop :=
  ∃ β q X k, In e β f ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ Leads (plc r α c s) β q ∧
    plc r α c s q = sig w.1.n (palette w.1.col).card β X (colOf e f) k ∧
    (∀ g, g ≠ f → In e β g → (plc r α c s g).2 = X ∨ (plc r α c s g).2 = rowOf w.1.col X g) ∧
    row X k ≤ (tgt r α c u f).2 ∧ (tgt r α c u f).2 ≤ (plc r α c u f).2 ∧ (plc r α c u f).2 ≤ X

/-- In one half only one follower is sent. -/
theorem sent_one (D : Duo r α c e b b' l l') {u : ℕ} {f g q : Fin w.1.n} {β X : ℝ} {k : ℕ} (hf : In e β f) (hg : In e β g)
    (hk : 1 ≤ k ∧ k ≤ (palette w.1.col).card) (hq : Leads (plc r α c s) β q)
    (hx : plc r α c s q = sig w.1.n (palette w.1.col).card β X (colOf e f) k) (h : Sent r α c e s u g) : g = f := by
  obtain ⟨β', q', X', k', h1, h2, h3, h4, -⟩ := h
  obtain rfl := own_unique h3.1 hq.1 (on_col g) h1.2 hg.2
  obtain rfl := Settle.lead_one D.n5 (D.cells s) hq h3
  exact (sig_eq hq.1 hf h1 hk h2 (hx.symm.trans h4)).2.1.symm

/-- The leaders are inside or on their base columns at `s`, `l` is off its column. -/
structure Inside (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (s : ℕ) : Prop where
  near : ∀ β q, Leads (plc r α c s) β q → Near (plc r α c s q).1 β ∧ offs β (plc r α c s q).1 ≤ 0
  off : (plc r α c s l).1 ≠ b

theorem team_at (D : Duo r α c e b b' l l') (h : Quiet r α c s T) (hI : Inside r α c b l s) {u : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) :
    Team (plc r α c u) w.1.col e :=
  team_of (p := r.posAt u) D.n5 D.two w.2.2.2 (fun i => ((D.stay u).2 i).1) fun β q hq => by
    have hq' := Settle.same_lead D.n5 (D.cells u) (D.cells s) hq
    show Near (plc r α c u q).1 β
    rw [(h.keeps D u h1 h2 β q hq').1]
    exact (hI.near β q hq').1

theorem inside_at (D : Duo r α c e b b' l l') (h : Quiet r α c s T) (hI : Inside r α c b l s) {u : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) :
    ∀ β q, Leads (plc r α c u) β q → offs β (plc r α c u q).1 ≤ 0 := fun β q hq => by
  have hq' := Settle.same_lead D.n5 (D.cells u) (D.cells s) hq
  rw [(h.keeps D u h1 h2 β q hq').1]
  exact (hI.near β q hq').2

/-- **Followers after a rest**: each one rests since `s`, or it was sent by its resting leader. -/
theorem rest_or_sent (D : Duo r α c e b b' l l') (h : Quiet r α c s T) (hI : Inside r α c b l s) (h0 : tgt r α c s = plc r α c s) :
    ∀ u, s ≤ u → u ≤ T → ∀ f, Fol e f → (tgt r α c u f = plc r α c u f ∧ plc r α c u f = plc r α c s f) ∨ Sent r α c e s u f := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact fun _ f _ => .inl ⟨by rw [h0], rfl⟩
  | succ u hu ih =>
    intro huT f hf
    have IH := ih (by omega)
    rcases D.one u f with ⟨β, b0, b1, e1, e2⟩ | ⟨hk, hy, hx, hT⟩
    · rcases IH f hf with ⟨h1, h2⟩ | ⟨β', q, X, k, a1, a2, a3, a4, a5, a6, a7, a8⟩
      · exact .inl ⟨by rw [e1, e2, h1, mix_self], by rw [e1, h1, mix_self, h2]⟩
      · have e3 : (plc r α c (u + 1) f).2 = (plc r α c u f).2 + β * ((tgt r α c u f).2 - (plc r α c u f).2) := by rw [e1]; rfl
        refine .inr ⟨β', q, X, k, a1, a2, a3, a4, a5, by rw [e2]; exact a6, ?_, ?_⟩
        · rw [e2, e3]; nlinarith
        · rw [e3]; nlinarith
    · have hin := inside_at D h hI hu (by omega : u ≤ T)
      have tm := team_at D h hI hu (by omega : u ≤ T)
      have hff : Foll w.1.n (plc r α c u f).1 := tm.foll_iff.2 hf
      rcases SevenSeenService.foll_look tm (no_wait (D.lead u) hin) (no_home hin D.even D.n5) hff hT with
        hz | hz | ⟨β, q, hq, ho, X, k, k1, k2, hs, hg, p1, p2, p3⟩
      · rcases IH f hf with ⟨h1, h2⟩ | ⟨β', q, X, k, a1, a2, a3, a4, a5, a6, a7, a8⟩
        · exact .inl ⟨by rw [hz, hx], by rw [hx, h2]⟩
        · exact .inr ⟨β', q, X, k, a1, a2, a3, a4, a5, by rw [hz, ← hy]; exact a6, by rw [hz, hx], by rw [hx]; exact a8⟩
      · have := hz b l (D.lead u)
        rw [(h.keeps D u hu (by omega) b l (D.lead s)).1] at this
        exact absurd this hI.off
      · have hq' := Settle.same_lead D.n5 (D.cells u) (D.cells s) hq
        have ec := at_col D.n5 (D.cells u) hf
        rw [ec] at ho hs
        rw [(h.keeps D u hu (by omega) β q hq').1] at hs
        refine .inr ⟨β, q, X, k, ⟨hf, ho⟩, ⟨k1, k2⟩, hq', hs, fun g hgf hg' => ?_, p2, by rw [hx]; exact p3, by rw [hx]; exact p1⟩
        rcases IH g hg'.1 with ⟨-, h2⟩ | h2
        · rw [← h2]
          exact hg g (tm.foll_iff.2 hg'.1) (by rw [at_col D.n5 (D.cells u) hg'.1]; exact hg'.2) hgf
        · exact absurd (sent_one D ⟨hf, ho⟩ hg' ⟨k1, k2⟩ hq' hs h2) hgf

/-- A sent follower is called at all later times while the leaders rest. -/
theorem Sent.called (D : Duo r α c e b b' l l') (h : Quiet r α c s T) (hI : Inside r α c b l s) (h0 : tgt r α c s = plc r α c s) {u : ℕ}
    (h1 : s ≤ u) (h2 : u ≤ T) {f : Fin w.1.n} (hs : Sent r α c e s u f) : ∃ β q X k, SevenPoor.Called e w.1.col (plc r α c u) β f X k ∧
      Leads (plc r α c u) β q ∧ plc r α c u q = sig w.1.n (palette w.1.col).card β X (colOf e f) k ∧
      row X k ≤ (tgt r α c u f).2 ∧ (tgt r α c u f).2 ≤ (plc r α c u f).2 ∧ (plc r α c u f).2 ≤ X := by
  obtain ⟨β, q, X, k, a1, a2, a3, a4, a5, a6⟩ := hs
  have hq := Settle.same_lead D.n5 (D.cells s) (D.cells u) a3
  have ex := (h.keeps D u h1 h2 β q a3).1.trans a4
  refine ⟨β, q, X, k, ⟨a3.1, a1, a2.1, a2.2, ⟨q, hq, ex⟩, fun g hgf hg => ?_⟩, hq, ex, a6⟩
  rcases rest_or_sent D h hI h0 u h1 h2 g hg.1 with ⟨-, h3⟩ | h3
  · rw [h3]; exact a5 g hgf hg
  · exact absurd (sent_one D a1 hg a2 a3 a4 h3) hgf

/-- The one exception: all followers rest on their rows under `X`, and the other leader `l'` is on its base column, but not at the height `X`. -/
def Rows (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, (∀ f, Fol e f → (plc r α c t f).2 = rowOf w.1.col X f ∧ tgt r α c t f = plc r α c t f) ∧
    (plc r α c t l').1 = b' ∧ (plc r α c t l').2 ≠ X

/-- **After a rest the first sound view of a leader says that the start is over**, for every even team of at least six robots, or the places are `Rows`. -/
theorem over_of_view (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (h : Quiet r α c s t) (h0 : tgt r α c s = plc r α c s) (hst : s ≤ t)
    (hoff : (plc r α c s l).1 ≠ b) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Over r α c t ∨ (p = l' ∧ Rows r α c b' e l' t) := by
  obtain ⟨a, ha, hS1, X, hX⟩ := hS
  have hV : Shows w.1.col (plc r α c t) p 0 (seenBy w.1.col (plc r α c t) p a) := SevenGoodForever.shows_seen
  have hP : ∀ q ∈ seenBy w.1.col (plc r α c t) p a, q.2 ∈ palette w.1.col := seen_mem ha
  have K := h.keeps D t hst le_rfl
  have hI : Inside r α c b l s := by
    refine ⟨fun β q hq => ?_, hoff⟩
    have hq' := Settle.same_lead D.n5 (D.cells s) (D.cells t) hq
    obtain ⟨h1, h2⟩ := hS1 β hq.1 (plc r α c t q, if q = p then a else w.1.col q) (Finset.mem_image_of_mem _ (Finset.mem_univ q)) hq'.2
    have h1 : Near (plc r α c t q).1 β := h1
    have h2 : ¬ Outside β (plc r α c t q).1 := h2
    rw [(K β q hq).1] at h1 h2
    have hβ := ne_zero D.n5 D.even hq.1
    refine ⟨h1, ?_⟩
    unfold Outside at h2
    rw [ite_eq_right hβ] at h2
    rw [offs_end hβ]; exact not_lt.1 h2
  have tm := team_at D h hI hst le_rfl
  have hc := D.cells t
  have hcy : Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  have fol : ∀ {f}, Fol e f → Foll w.1.n (plc r α c t f).1 := fun hf => tm.foll_iff.2 hf
  have fol' : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fol e f := fun hf => tm.foll_iff.1 hf
  have lead_y : ∀ β q, Leads (plc r α c t) β q → tgt r α c t q = plc r α c t q := fun β q hq => by
    have := K β q (Settle.same_lead D.n5 (D.cells t) (D.cells s) hq)
    rw [this.1, this.2]
  have y1 : ∀ {f}, Fol e f → (tgt r α c t f).1 = (plc r α c t f).1 := fun {f} hf => by
    have i1 := (fol_iff D.n5 hc).1 hf
    rw [Settle.inner_at D.n5 hcy (Settle.same_inner D.n5 hc hcy i1), Settle.inner_at D.n5 hc i1]
  have near : ∀ β q, Leads (plc r α c t) β q → Near (plc r α c t q).1 β := fun β q hq => tm.lead_near hq
  have neg : offs b (plc r α c t l).1 < 0 := by
    rw [(K b l (D.lead s)).1]
    exact lt_of_le_of_ne (hI.near b l (D.lead s)).2 fun h => hoff (SevenOver.offs_zero h)
  -- the sent followers are called under `X`, for their own rank
  have sent : ∀ f, Fol e f → (tgt r α c t f = plc r α c t f) ∨ ∃ β q, Leads (plc r α c t) β q ∧ Own β (plc r α c t f).1 ∧
      plc r α c t q = signalFor w.1.col (plc r α c t) β X f ∧ rowOf w.1.col X f ≤ (tgt r α c t f).2 ∧
      (tgt r α c t f).2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ X := fun f hf => by
    rcases rest_or_sent D h hI h0 t hst le_rfl f hf with h1 | h1
    · exact .inl h1.1
    · obtain ⟨β, q, X', k, H, hq, ex, p1, p2, p3⟩ := Sent.called D h hI h0 hst le_rfl h1
      have hXX := one_height hn D.even hc H hV hP hX
      rw [sub_zero] at hXX
      subst hXX
      have hR := view_reach (ne_zero D.n5 D.even hq.1) hq (called_neg D.n5 D.even H ex) hV hX
      rw [sub_zero] at hR
      have ek := true_rank tm D.even hc hp H ex hR
      rw [ek] at ex p1
      have ec := at_col D.n5 hc hf
      exact .inr ⟨β, q, hq, by rw [ec]; exact H.mem.2, by unfold signalFor; rw [ec]; exact ex, p1, p2, p3⟩
  have clean : Service.InOrder w.1.col (plc r α c t) (tgt r α c t) X → Over r α c t := fun hO =>
    .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, near, X, hO⟩)
  rcases hX with hX | hX
  · -- a service
    left
    obtain ⟨hS, hO⟩ := SevenSeenService.serve_of tm hp hX
    have hS' : Serve w.1.col (plc r α c t) (tgt r α c t) X := by
      refine ⟨hS.two, fun f hf => ⟨y1 (fol' hf), ?_⟩, fun β q hq => ?_⟩
      · rcases sent f (fol' hf) with h1 | ⟨β, q, hq, ho, ex, p1, p2, p3⟩
        · rcases (hS.foll f hf).2 with h2 | ⟨p1, p2, p3, β, q, hq, ho, ex, -⟩
          · exact .inl ⟨h1, h2.2⟩
          · exact .inr ⟨by rw [h1]; exact p1, by rw [h1], p3, β, q, hq, ho, ex, lead_y β q hq⟩
        · exact .inr ⟨p1, p2, p3, β, q, hq, ho, ex, lead_y β q hq⟩
      · rw [lead_y β q hq]; exact hS.lead β q hq
    refine clean ⟨.inl ⟨hS', fun β q hq => ?_⟩, SevenSeenService.serve_notLow tm hS'⟩
    rw [lead_y β q hq]; exact hO β q hq
  · -- a final phase
    have hr := sig_right D.b0 hV hX (D.lead t) neg
    have rows : ∀ f, Fol e f → (plc r α c t f).2 = rowOf w.1.col X f ∧ tgt r α c t f = plc r α c t f := fun f hf => by
      have hfp : f ≠ p := fun e' => tm.not_foll hp (e' ▸ fol hf)
      have h1 : (plc r α c t f).2 = rowOf w.1.col X f := hr _ (SevenSeenInside.mem_seenBy hfp) (fol hf)
      refine ⟨h1, ?_⟩
      rcases sent f hf with h2 | ⟨-, -, -, -, -, p1, p2, -⟩
      · exact h2
      · exact Prod.ext (y1 hf) (le_antisymm p2 (by rw [h1]; exact p1))
    by_cases hex : (plc r α c t p).1 = β ∧ (plc r α c t p).2 ≠ X
    · right
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hex.1, offs_base D.b0] at neg; exact absurd neg (lt_irrefl _)
      · exact ⟨rfl, X, rows, hex⟩
    left
    have g0 : ∀ f, Foll w.1.n (plc r α c t f).1 → gap w.1.col (plc r α c t) X f = 0 := fun f hf => sub_eq_zero.2 (rows f (fol' hf)).1
    have g1 : ∀ f, Foll w.1.n (plc r α c t f).1 → gap w.1.col (tgt r α c t) X f = 0 := fun f hf => by
      unfold gap; rw [(rows f (fol' hf)).2]; exact g0 f hf
    have seat : ∀ γ q, Leads (plc r α c t) γ q → (LeadDone w.1.col (plc r α c t) (tgt r α c t) X γ q ∨ LeadWaits (plc r α c t) (tgt r α c t) X γ q ∨
        LeadHome w.1.col (plc r α c t) (tgt r α c t) X γ q) ∧
        ((∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col q) → (plc r α c t q).1 = γ → row X (palette w.1.col).card ≤ (plc r α c t q).2) := by
      intro γ q hq
      have hγ := ne_zero D.n5 D.even hq.1
      have all : ∀ f, Foll w.1.n (plc r α c t f).1 → (plc r α c t f).2 = rowOf w.1.col X f ∧ tgt r α c t f = plc r α c t f := fun f hf => rows f (fol' hf)
      have at_X : plc r α c t q = (γ, X) → _ := fun ex => (⟨.inr (.inl ⟨ex, lead_y γ q hq⟩), fun _ _ => by rw [ex]; exact Service.row_card_le _ _⟩ :
        (LeadDone w.1.col (plc r α c t) (tgt r α c t) X γ q ∨ LeadWaits (plc r α c t) (tgt r α c t) X γ q ∨
        LeadHome w.1.col (plc r α c t) (tgt r α c t) X γ q) ∧
        ((∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col q) → (plc r α c t q).1 = γ → row X (palette w.1.col).card ≤ (plc r α c t q).2))
      by_cases hz : (plc r α c t q).1 = γ ∧ (plc r α c t q).2 = X
      · exact at_X (Prod.ext hz.1 hz.2)
      have L := hX.2 γ hq.1 (plc r α c t q, if q = p then a else w.1.col q) (Finset.mem_image_of_mem _ (Finset.mem_univ q)) hq.2
      have hcol : (plc r α c t q).1 = γ → (if q = p then a else w.1.col q) = w.1.col q := fun h1 => by
        refine ite_eq_right fun e' => ?_
        subst e'
        have : γ = β := ((Settle.lead_iff D.n5 hc).1 hq).2.trans ((Settle.lead_iff D.n5 hc).1 hp).2.symm
        subst this
        exact hex ⟨h1, fun h2 => hz ⟨h1, h2⟩⟩
      rcases L with ⟨⟨q', hq', hf', hc'⟩, h1, h2⟩ | h1 | ⟨h1, -, -, q', hq', hf', -, -, h2⟩ | ⟨-, h1 | ⟨h1, h2, h3, h4⟩⟩
      · have h1 : (plc r α c t q).1 = γ := h1
        rw [hcol h1] at hc' h2
        obtain ⟨j, rfl, hj⟩ := seen_foll tm hp q' hq' hf'
        have hc' : w.1.col j = w.1.col q := hc'
        exact ⟨.inl ⟨⟨j, hf', hc'⟩, Prod.ext h1 h2, lead_y γ q hq⟩, fun h3 => absurd hc' (h3 j hf')⟩
      · exact at_X h1
      · have := hr q' hq' hf'
        unfold Right at this
        unfold off at h2
        rw [this, sub_self, abs_zero] at h2
        norm_num at h2
      · rcases h1 with h1 | ⟨q', hq', hf', ho', ⟨τ, t0, t1, e1, e2⟩, -⟩
        · exact at_X h1
        · obtain ⟨j, rfl, hj⟩ := seen_foll tm hp q' hq' hf'
          have e1 : (plc r α c t q).1 - γ = τ * ((signalFor w.1.col (plc r α c t) γ X j).1 - γ) := e1
          have e2 : (plc r α c t q).2 - X = τ * ((signalFor w.1.col (plc r α c t) γ X j).2 - X) := e2
          have ex : plc r α c t q = onWay γ X (signalFor w.1.col (plc r α c t) γ X j) τ := by
            unfold onWay; exact Prod.ext (by simp only; linarith) (by simp only; linarith)
          refine ⟨.inr (.inr ⟨all, .inl ⟨j, hf', ho', τ, τ, t0, le_rfl, t1, ex, (lead_y γ q hq).trans ex⟩⟩), fun _ h3 => ?_⟩
          have h4 : plc r α c t q = (γ, X) := by
            rw [ex] at h3 ⊢; exact Service.onWay_col tm hq.1 hf' ho' t0 t1 h3
          exact absurd ⟨congrArg Prod.fst h4, congrArg Prod.snd h4⟩ hz
      · have h2 : (plc r α c t q).1 = γ := h2
        rw [hcol h2] at h1
        refine ⟨.inr (.inr ⟨all, .inr ⟨fun f hf => ?_, h2, by rw [lead_y γ q hq]; exact h2, by rw [lead_y γ q hq], by rw [lead_y γ q hq]; exact h4⟩⟩),
          fun _ _ => h3⟩
        exact h1 _ (SevenSeenInside.mem_seenBy fun e' => tm.not_foll hp (e' ▸ hf)) hf
    refine clean ⟨.inr ⟨fun f hf => ⟨y1 (fol' hf), ?_, ?_⟩, fun f hf h1 => absurd (g0 f hf) h1, fun f hf h1 => absurd (g1 f hf) h1,
      fun f hf h1 => ?_, fun γ q hq => ?_, fun f hf h1 => ?_⟩, fun γ q hq h1 h2 => (seat γ q hq).2 h1 h2⟩
    · rw [g0 f hf, abs_zero]; norm_num
    · rw [g1 f hf, abs_zero]; norm_num
    · rw [g0 f hf, g1 f hf] at h1; exact absurd h1 (by simp)
    · rcases (seat γ q hq).1 with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inr h1))
    · rw [g0 f hf, g1 f hf] at h1; exact absurd h1 (by simp)

/-- The leader `q` breaks at `t`: it looks, the places are sound for no own colour of it, and no homecoming and no complete break is seen. -/
def Breaks (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (q : Fin w.1.n) : Prop :=
  r.Looks t q ∧ ¬ Snd w.1.col (plc r α c t) q ∧ (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ ∃ H, WaitX (plc r α c t) H

/-- What the first *Look* of a leader finds, at time `t`, if all robots rest at `s`: the start is over, or that leader breaks, or `l'` looks in the places
`Rows` and stood on its base column at `s` already. -/
def Found (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (s t : ℕ) : Prop :=
  Over r α c t ∨ (∃ β q, Leads (plc r α c t) β q ∧ Breaks r α c t q) ∨ ((plc r α c s l').1 = b' ∧ r.Looks t l' ∧ Rows r α c b' e l' t)

/-- **From a rest, up to the first *Look* of a leader.** -/
theorem first_look (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (h0 : tgt r α c s = plc r α c s) (hI : Inside r α c b l s) {v : ℕ} (hv : s ≤ v)
    (hlk : ∃ β q, Leads (plc r α c v) β q ∧ r.Looks v q) : ∃ t, s ≤ t ∧ t ≤ v ∧ Quiet r α c s t ∧ Found r α c b' e l' s t := by
  have hE : ∃ t, s ≤ t ∧ ∃ β q, Leads (plc r α c t) β q ∧ r.Looks t q := ⟨v, hv, hlk⟩
  obtain ⟨hs, β, q, hq, hk⟩ := Nat.find_spec hE
  have hle : Nat.find hE ≤ v := Nat.find_min' hE ⟨hv, hlk⟩
  have hmin : ∀ u, u < Nat.find hE → ¬ (s ≤ u ∧ ∃ β q, Leads (plc r α c u) β q ∧ r.Looks u q) := fun u hu => Nat.find_min hE hu
  generalize Nat.find hE = t at hs hq hk hle hmin
  have Q : Quiet r α c s t := ⟨fun _ q _ => congrFun h0 q, fun u hu hut β q hq hk => hmin u hut ⟨hu, β, q, hq, hk⟩⟩
  refine ⟨t, hs, hle, Q, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) q
  · rcases over_of_view D hn Q h0 hs hI.off hq hS with h | ⟨rfl, h⟩
    · exact .inl h
    · refine .inr (.inr ⟨?_, hk, h⟩)
      obtain ⟨X, -, h1, -⟩ := h
      rw [(Q.keeps D t hs le_rfl b' q (D.lead' s)).1] at h1
      exact h1
  · have hin := inside_at D Q hI hs le_rfl
    exact .inr (.inl ⟨β, q, hq, hk, hS, no_home hin D.even D.n5, no_wait (D.lead t) hin⟩)

/-- **From a rest, within one epoch.** -/
theorem over_or_breaks (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (h0 : tgt r α c s = plc r α c s) (hI : Inside r α c b l s) (E : r.Epoch s T) :
    ∃ t, s ≤ t ∧ t < T ∧ Quiet r α c s t ∧ Found r α c b' e l' s t := by
  obtain ⟨v, h1, h2, h3⟩ := SevenSeenService.Sys.look_in E l
  obtain ⟨t, a1, a2, a3⟩ := first_look D hn h0 hI h1 ⟨b, l, D.lead v, h3⟩
  exact ⟨t, a1, by omega, a3⟩

/-- **An idle start**, of any even team of at least six robots, with both leaders on the inner side of their base lines and off their base columns: in the
first epoch the start gets over or a leader breaks. -/
theorem idle_start (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hr : EAdmitted (axesAt δ) w.1 r) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hI : Inside r α c b l 0) (hoff : (plc r α c 0 l').1 ≠ b') : ∃ T, r.Epoch 0 T ∧
      ∃ t < T, Quiet r α c 0 t ∧ (Over r α c t ∨ ∃ β q, Leads (plc r α c t) β q ∧ Breaks r α c t q) := by
  obtain ⟨T, u, E, -⟩ := epochs_exist hr.2.1 1 0
  have h0 : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [(SevenFirstTargets.start_framed hr D.n5 hF).2]
  obtain ⟨t, -, h2, h3, h4 | h4 | h4⟩ := over_or_breaks D hn h0 hI E
  · exact ⟨u, E, t, h2, h3, .inl h4⟩
  · exact ⟨u, E, t, h2, h3, .inr h4⟩
  · exact absurd h4.1 hoff

end runs

/-! ## The hypotheses hold in a run, and two heights need a break -/

section six

open SevenLooseRun

/-- The start of `two_heights` has both leaders on the inner side and off their base columns. -/
theorem first_inside {δ : ℝ} {r : Run five6 twice δ first (cells6 ends0)} (h : placesAt r 1 0 0 = first) :
    Inside (w := SevenNotRich.team five6 hue twice first (cells6 ends0)) r 1 0 (-(5 / 2)) 0 0 ∧ (plc r 1 0 0 5).1 ≠ 5 / 2 := by
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := nums
  have ex : plc r 1 0 0 = first := h
  refine ⟨⟨fun β q hq => ?_, ?_⟩, ?_⟩
  · rw [ex] at hq ⊢
    rcases (base6 β).1 hq.1 with rfl | rfl
    · obtain rfl := Settle.lead_one five6 (cells6 ends0) (leads5 ends0) hq
      show Near (5 / 2 - 33 / 100) (5 / 2) ∧ offs (5 / 2) (5 / 2 - 33 / 100) ≤ 0
      rw [offs_end (by norm_num), Real.sign_of_pos (by norm_num)]
      exact ⟨by unfold Near; rw [abs_lt]; constructor <;> norm_num, by norm_num⟩
    · obtain rfl := Settle.lead_one five6 (cells6 ends0) (leads0 ends0) hq
      show Near (-(5 / 2) + c₁) (-(5 / 2)) ∧ offs (-(5 / 2)) (-(5 / 2) + c₁) ≤ 0
      rw [offs_l]
      exact ⟨by unfold Near; rw [abs_lt]; constructor <;> linarith, by linarith⟩
  · rw [ex]; show -(5 / 2) + c₁ ≠ -(5 / 2); linarith
  · rw [ex]; show (5 / 2 - 33 / 100 : ℝ) ≠ 5 / 2; norm_num

/-- **Two heights need a break.**  For every `δ > 0` there is an admitted run of six robots from an idle start that has all hypotheses of `idle_start`, with
two obeyed calls under different heights at `t < u` before the start is over; and a leader breaks at some time `v ≤ u`, before which the leaders rest. -/
theorem heights_need_break {δ : ℝ} (hδ : 0 < δ) : ∃ (r : Run five6 twice δ first (cells6 ends0)) (t u v : ℕ),
    EAdmitted (axesAt δ) (SevenNotRich.team five6 hue twice first (cells6 ends0)).1 r ∧ t < u ∧ (∀ s ≤ u + 1, ¬ Over r 1 0 s) ∧
      (r.Looks t 1 ∧ SevenPoor.Called (Equiv.refl _) hue (placesAt r 1 0 t) (-(5 / 2)) 1 0 1 ∧ (aimsAt r 1 0 (t + 1) 1).2 = row 0 1) ∧
      (r.Looks u 2 ∧ SevenPoor.Called (Equiv.refl _) hue (placesAt r 1 0 u) (-(5 / 2)) 2 η 2 ∧ (aimsAt r 1 0 (u + 1) 2).2 = row η 2) ∧ 0 < η ∧
      Inside (w := SevenNotRich.team five6 hue twice first (cells6 ends0)) r 1 0 (-(5 / 2)) 0 0 ∧ (plc r 1 0 0 5).1 ≠ 5 / 2 ∧
      v ≤ u ∧ Quiet (w := SevenNotRich.team five6 hue twice first (cells6 ends0)) r 1 0 0 v ∧
      ∃ β q, Leads (plc r 1 0 v) β q ∧ Breaks (w := SevenNotRich.team five6 hue twice first (cells6 ends0)) r 1 0 v q := by
  obtain ⟨r, t, u, hr, D, hF, e0, -, htu, hO, -, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, -, ⟨c1, c2⟩, hη, -⟩ := two_heights hδ
  obtain ⟨-, -, n1, n2⟩ := nums
  obtain ⟨hI, hoff⟩ := first_inside e0
  have hrest : tgt r 1 0 0 = plc r 1 0 0 := by unfold tgt plc; rw [(SevenFirstTargets.start_framed hr five6 hF).2]
  have D' : Duo (w := SevenNotRich.team five6 hue twice first (cells6 ends0)) r 1 0 (Equiv.refl _) (-(5 / 2)) (5 / 2) 0 5 := by
    have hl : ∀ t, Leads (plc r 1 0 t) (-(5 / 2)) 0 ∧ Leads (plc r 1 0 t) (5 / 2) 5 := fun t =>
      ⟨Settle.same_lead (x := first) five6 (cells6 ends0) (D.cells t) (leads0 ends0),
        Settle.same_lead (x := first) five6 (cells6 ends0) (D.cells t) (leads5 ends0)⟩
    exact ⟨D.pos, D.adm, D.n5, D.two, D.even, D.stay, fun t => (hl t).1, fun t => (hl t).2, by norm_num, by norm_num, by norm_num⟩
  have hlk : ∃ v, v ≤ u ∧ ∃ β q, Leads (plc r 1 0 v) β q ∧ r.Looks v q := by
    by_contra hno
    push Not at hno
    have Q : Quiet (w := SevenNotRich.team five6 hue twice first (cells6 ends0)) r 1 0 0 (u + 1) :=
      ⟨fun _ q _ => congrFun hrest q, fun v _ hv β q hq => hno v (by omega) β q hq⟩
    have := one_call_height D (by show 6 ≤ 6; norm_num) Q (t := t) (u := u) ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩
      ⟨a1, a2, fun h => by
        have h : (aimsAt r 1 0 (t + 1) 1).2 = (placesAt r 1 0 t 1).2 := congrArg Prod.snd h
        rw [a3, c1, r1] at h; norm_num at h⟩
      ⟨b1, b2, fun h => by
        have h : (aimsAt r 1 0 (u + 1) 2).2 = (placesAt r 1 0 u 2).2 := congrArg Prod.snd h
        rw [b3, c2, r2] at h; linarith⟩
    linarith
  obtain ⟨v, hv, hlk⟩ := hlk
  obtain ⟨v', -, h1, h2, h3 | h3 | h3⟩ := first_look D' (by show 6 ≤ 6; norm_num) hrest hI (Nat.zero_le v) hlk
  · exact absurd h3 (hO v' (by omega))
  · exact ⟨r, t, u, v', hr, htu, hO, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hη, hI, hoff, by omega, h2, h3⟩
  · exact absurd h3.1 hoff

end six

end SevenLooseOver

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
