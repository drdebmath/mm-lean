module

public import MobilityMatters.Survey.Separation.Opaque.FiveLosses

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: two turns need a move of a robot between the ends

Hub task #7114, on **our** revised program (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed,
for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23).  The task is to prove or refute
`∃ k, FiveLosses.Relays5 k`: before the ends are level, a relay (the two ends go inside **by turns**) has a weight of at most `k n`.
**`Relays5` and `Lifts5` stay OPEN: neither proved nor refuted.**  What is proved: between two turns some robot that is no end moves.

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, the bound before level ends | `RevisedFive.Lifts5` | OPEN; `FiveLosses.lifts5_of_relays` gives it from `Relays5 k` |
| the statement of this task | `FiveLosses.Relays5` | OPEN: neither proved nor refuted |
| the partner of an end that goes inside is the next robot of its level | `row_partner` | PROVED, hypotheses: distinct robots; the end sees only robots of the circle over itself and the partner; the robot is on the level of the end and not further out |
| the shade: all lower robots are on or under one line through a robot of the circle | `shade` | PROVED, hypotheses: distinct robots, `Outer`, the same view, some robot is lower than the end |
| the other end cannot answer unless a robot beyond the partner moved | `no_answer` | PROVED, hypotheses: those listed in its statement |
| the same in a run, if between the two rounds no end goes inside and only ends move | `still_turn` | PROVED, for every step rule with `Rounds5` |
| between two turns some robot that is no end moves | `turn_needs_inner` | PROVED, for every step rule with `Rounds5` (distinct robots, `Round`, `Sharp`, not in one column, ends not level) |
| the weight of a relay is at most `(n + 1) (M + 1)`, `M` the number of rounds in which a robot moves that is no end | `relay_le_inner` | PROVED, for every step rule with `Rounds5` |
| the same for the fifth revision | `relay5_le_inner` | PROVED, hypotheses: `Chooser χ`, a run, not in one column at the start, ends not level |
| at most `2 n + 2 + (n + 1) (M + 1)` epochs before level ends | `epochs5_inner` | PROVED, hypotheses: `Chooser χ`, a run, ends not level, at least one epoch |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

`M` is **not** bounded here, so none of these bounds gives `Relays5`.  No survey row is booked.

## The idea

Let the left end `e` go inside from the highest level, with the partner `c`.  All that it sees is on the circle over `e` and `c`.  Take the
robot `k` below this level that is seen from `e` under the least slope.  It is on the circle, so to the left of `c`, and every
lower robot is on the line from `e` through `k` or under it (`shade`).  Later the right end `b` is on the same level and sees only robots
of a circle to the right of `c`.  So `k` is hidden from `b`, by a robot that is not to the left of `c`.  The way from `b` to `k` is strictly
above the line from `e` through `k`, so this robot was not there before (`no_answer`).  If only ends move in between, the right end
goes up and outwards, `c` stands still, and `k` stays or is the new left end and goes up, but stays below the highest level; then the
argument still holds (`still_turn`).

## What is left, and what was tried BY HAND (none of it closes)

1. **The robot next to `c`.**  The last robot to the left of `c` sees `c` and a robot beyond `c`, so in most views it waits, and later discs must
   not contain it.  But a robot also sinks if the leftmost and the rightmost robot in its sight are on its own level (`midRule5By`, second
   case), and a robot from which `c` is hidden can move over a lower false pair.  No bound on the number of such moves is known.
2. **The sizes of the discs.**  A new end goes out by at least twice the width that it sees, so discs over one partner grow.  If all robots
   of the circles are on grid places, the sizes of three turns seem to contradict each other; robots that shift along the circle
   (`slide5By`) break this, as #7090 found.
3. **Counting coincidences.**  Each hidden robot asks for one more exact coincidence than the moves have free parameters, so long relays look very
   unlikely.  This is no proof: regular positions satisfy many such equations at once, and the short moves down bring new parameters.

`Relay` counts rounds and not epochs; whether many turns fit into few epochs, which would hurt `Relays5` but not `Lifts5`, is open too.

## Tests (scratch program of #7046, 1500 bits, equality to 250 digits; **not exact arithmetic**)

`ownscratch/lane7/t7114/turns.py`, starts planted for turns: the left end on a complete false semicircle, all others hidden behind it, right robots
on or near a second semicircle over the same partner.  The right end was put where its climb should end at the end of that semicircle in
only 665 starts.  8, 10 and 14 robots: 161306 runs, 25228 rounds in which an end goes inside, **never two of them in one run**, so a second turn
was again not tested.  Control: on the fourth revision the check of the fronts fails 112210 times in 6735 runs.  Weak evidence for `Relays5`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveRelays

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveLosses

noncomputable section

open Classical

/-! ## One configuration: what an end sees that goes inside -/

section Shade

variable {n : ℕ} {p q : Config n} {o : ℝ} {b c c' e i j k : Fin n}

/-- A robot of the circle over two level robots that is below them is strictly between their columns. -/
theorem circ_between (ho : o = 1 ∨ o = -1) (hx : o * p c 0 < o * p e 0) (hC : OnCirc (p e) (p c) (p k))
    (hk : p k 1 < p e 1) : o * p c 0 < o * p k 0 := by
  unfold OnCirc midX radius at hC
  rw [div_pow, sq_abs] at hC
  have h1 : 0 < (p k 1 - p e 1) ^ 2 := by have : p k 1 - p e 1 ≠ 0 := by linarith
                                          positivity
  by_contra h
  rw [not_lt] at h
  rcases ho with rfl | rfl <;> nlinarith

/-- A robot of the circle on the level of its two robots is in the column of one of them. -/
theorem circ_level (hC : OnCirc (p e) (p c) (p k)) (hk : p k 1 = p e 1) : p k 0 = p e 0 ∨ p k 0 = p c 0 := by
  unfold OnCirc midX radius at hC
  rw [div_pow, sq_abs, hk] at hC
  have : (p k 0 - p e 0) * (p k 0 - p c 0) = 0 := by linear_combination hC
  exact (mul_eq_zero.1 this).imp sub_eq_zero.1 sub_eq_zero.1

/-- **The partner is the next robot of the level**: nobody of the level of `e` is nearer to `e` than `c`. -/
theorem row_partner (hp : Function.Injective p)
    (hA : AllOn p e e c) (hi : i ≠ e) (hl : p i 1 = p e 1) (hout : o * p i 0 ≤ o * p e 0) : o * p i 0 ≤ o * p c 0 := by
  obtain ⟨k, hk, hv, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp hi
  have hk1 : p k 1 = p e 1 := by rw [hl, sub_self, mul_zero] at e1; linarith
  have hk0 : p k 0 = p c 0 := (circ_level (hA.2 k hk hv) hk1).resolve_left fun h => hk (hp (P_ext h hk1))
  rw [hk0] at e0
  have h1 : o * p c 0 - o * p e 0 = t * (o * p i 0 - o * p e 0) := by linear_combination o * e0
  nlinarith

/-- **The shade.**  An end `e` that sees only robots of the circle over itself and `c` has a robot `k` of the circle, below its level and
on its own side of `c`, such that every robot below this level is on the line from `e` through `k` or under it. -/
theorem shade (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hx : o * p c 0 < o * p e 0)
    (hA : AllOn p e e c) (hb : p b 1 < p e 1) :
    ∃ k, p k 1 < p e 1 ∧ o * p c 0 < o * p k 0 ∧ ∀ i, p i 1 < p e 1 →
      (p e 1 - p k 1) * (o * p e 0 - o * p i 0) ≤ (p e 1 - p i 1) * (o * p e 0 - o * p k 0) := by
  have pos : ∀ i, p i 1 < p e 1 → 0 < o * p e 0 - o * p i 0 := fun i hi => by
    rcases he i (fun h => by rw [h] at hi; exact lt_irrefl _ hi) with h | ⟨-, h⟩ <;> linarith
  obtain ⟨i, hi, hm⟩ := (Finset.univ.filter fun i => p i 1 < p e 1).exists_min_image
    (fun i => (p e 1 - p i 1) / (o * p e 0 - o * p i 0)) ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩
  replace hi := (Finset.mem_filter.1 hi).2
  obtain ⟨k, hk, hv, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp (i := e) (j := i)
    fun h => by rw [h] at hi; exact lt_irrefl _ hi
  have hk1 : p k 1 < p e 1 := by nlinarith
  refine ⟨k, hk1, circ_between ho hx (hA.2 k hk hv) hk1, fun j hj => ?_⟩
  have h1 := hm j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  rw [div_le_div_iff₀ (pos i hi) (pos j hj)] at h1
  have e2 : p e 1 - p k 1 = t * (p e 1 - p i 1) := by linarith
  have e3 : o * p e 0 - o * p k 0 = t * (o * p e 0 - o * p i 0) := by linear_combination (-o) * e0
  rw [e2, e3]
  have := mul_le_mul_of_nonneg_left h1 t0.le
  linarith

/-- **No answer from the other side.**  In `p` the end `e` sees only the circle over itself and `c`, and `k` is as in `shade`.  In `q` the
end `b` of the other side is on the same highest level and sees only the circle over itself and `c'`.  If `c` stands still and `k` is still
below the level and not lower than before, then some robot other than `b` on the other side of `c` has moved. -/
theorem no_answer (hq : Function.Injective q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hl : p c 1 = p e 1)
    (hk : p k 1 < p e 1) (hck : o * p c 0 < o * p k 0)
    (hs : ∀ i, p i 1 < p e 1 →
      (p e 1 - p k 1) * (o * p e 0 - o * p i 0) ≤ (p e 1 - p i 1) * (o * p e 0 - o * p k 0))
    (htop : ∀ i, q i 1 ≤ p e 1) (hc : q c = p c) (hcb : c ≠ b) (hb : Outer (-o) q b) (hov : ¬ Over q b)
    (hx' : -o * q c' 0 < -o * q b 0) (hA' : AllOn q b b c') (hk1 : p k 1 ≤ q k 1)
    (hk2 : q k 1 < p e 1) (hstill : ∀ i, i ≠ b → o * q i 0 ≤ o * p c 0 → q i = p i) : False := by
  have hno : -o = 1 ∨ -o = -1 := neg_side ho
  have hbl : q b 1 = p e 1 := le_antisymm (htop b) (by
    rw [← hl, ← hc]; exact not_lt.1 fun h => hov ⟨c, h⟩)
  have hcc := row_partner hq hA' hcb (by rw [hc, hl, hbl]) (hb.le c)
  rw [hc] at hcc
  obtain ⟨u, hu, hv, t, t0, t1, -, e1⟩ := Distinct.exists_sees hq (i := b) (j := k)
    fun h => by rw [h, hbl] at hk2; exact lt_irrefl _ hk2
  rw [hbl] at e1
  have hu1 : q u 1 < q b 1 := by rw [hbl]; nlinarith
  have hu0 := circ_between hno hx' (hA'.2 u hu hv) hu1
  have hup := hstill u hu (by linarith)
  rw [hup] at e1 hu0 hu1
  have h1 := hs u (by linarith)
  have h2 : p e 1 - p u 1 ≤ p e 1 - p k 1 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 (he.le k))
  have h4 : (p e 1 - p k 1) * (o * p e 0 - o * p k 0) < (p e 1 - p k 1) * (o * p e 0 - o * p u 0) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  linarith

end Shade

/-! ## Runs, for every step rule -/

section Runs

variable {n : ℕ} {p : ℕ → Config n} {σ : RoundSchedule (Fin n)} {o : ℝ} {x r r' T w : ℕ}

/-- **A robot that is no end moves** in the round from `p` to `q`. -/
def InnerMove (p q : Config n) : Prop := ∃ i, ¬ Outer 1 p i ∧ ¬ Outer (-1) p i ∧ q i ≠ p i

theorem no_inner {p q : Config n} (h : ¬ InnerMove p q) (ho : o = 1 ∨ o = -1) {i : Fin n} (h1 : ¬ Outer o p i)
    (h2 : ¬ Outer (-o) p i) : q i = p i := by
  by_contra h'
  rcases ho with rfl | rfl
  · exact h ⟨i, h1, h2, h'⟩
  · rw [neg_neg] at h2; exact h ⟨i, h2, h1, h'⟩

theorem no_departure {p q : Config n} (ho : o = 1 ∨ o = -1) (h1 : ¬ DepartsAt o p q) (h2 : ¬ DepartsAt (-o) p q) :
    ¬ Departure p q := by
  rintro ⟨o', e, ho', he, h⟩
  have : o' = o ∨ o' = -o := by rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> norm_num
  rcases this with rfl | rfl
  · exact h1 ⟨e, he, h⟩
  · exact h2 ⟨e, he, h⟩

/-- The end that goes inside, with its partner. -/
theorem departs_view (H : Rounds5 σ p x T) (ho : o = 1 ∨ o = -1) (hx : x ≤ r) (hr : r < T)
    (h : DepartsAt o (p r) (p (r + 1))) :
    ∃ e c, Outer o (p r) e ∧ ¬ Over (p r) e ∧ c ≠ e ∧ o * p r c 0 < o * p (r + 1) e 0 ∧ o * p (r + 1) e 0 < o * p r e 0 ∧
      p r c 1 = p r e 1 ∧ AllOn (p r) e e c := by
  have ht := departs_top H ho hx hr h
  obtain ⟨e, he, h1⟩ := h
  have hov := not_low he ht
  rcases (H.round r).top o e ho (H.broad r hx hr.le) he hov with h2 | ⟨h2, -⟩ | ⟨-, c, h3, h4, h5, h6⟩
  · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
  · linarith
  · exact ⟨e, c, he, hov, h3, h4, h1, h5, h6⟩

/-- **Two turns next to each other need a move of a robot that is no end**: the end of the side `o` goes inside in round `r`, the end of
the other side in round `r'`, and no end goes inside between.  If in the rounds from `r` to `r' - 1` only ends move, this cannot be. -/
theorem still_turn (H : Rounds5 σ p x T) (ho : o = 1 ∨ o = -1) (hx : x ≤ r) (hrr : r < r') (hr' : r' < T)
    (h : DepartsAt o (p r) (p (r + 1))) (h' : DepartsAt (-o) (p r') (p (r' + 1)))
    (hd : ∀ s, r < s → s < r' → ¬ Departure (p s) (p (s + 1)))
    (hI : ∀ s, r ≤ s → s < r' → ¬ InnerMove (p s) (p (s + 1))) : False := by
  have hno : -o = 1 ∨ -o = -1 := neg_side ho
  have hbr : Broad (p r) := H.broad r hx (by omega)
  -- the end of the side `o` is low from round `r + 1` to round `r'`
  have hlow : ∀ d s, r' - s = d → r + 1 ≤ s → s ≤ r' → Low o (p s) := by
    intro d
    induction d with
    | zero =>
      intro s h1 h2 h3
      have := low_or (H.inj s) (H.broad s (by omega) (by omega)) (H.level s (by omega) (by omega)) hno
        (by rw [show s = r' by omega]; exact departs_top H hno (by omega) hr' h')
      rwa [neg_neg] at this
    | succ d ih =>
      intro s h1 h2 h3
      by_contra hl
      refine top_stays (H.round s) (H.inj s) (H.broad s (by omega) (by omega)) (H.level s (by omega) (by omega)) ho hl
        (fun hD => ?_) (ih (s + 1) (by omega) (by omega) (by omega))
      obtain ⟨a, ha, h4⟩ := hD
      exact hd s (by omega) (by omega) ⟨o, a, ho, ha, h4⟩
  obtain ⟨e, c, he, hov, hce, hcx, hxe, hcl, hA⟩ := departs_view H ho hx (by omega) h
  have htop : ∀ i, p r i 1 ≤ p r e 1 := fun i => not_lt.1 fun h => hov ⟨i, h⟩
  obtain ⟨b, hb, hbo⟩ := low_or (H.inj r) hbr (H.level r hx (by omega)) ho (departs_top H ho hx (by omega) h)
  have hbl : p r b 1 < p r e 1 := by obtain ⟨j, hj⟩ := id hbo; exact hj.trans_le (htop j)
  have hcb : c ≠ b := fun h => by rw [h] at hcl; linarith
  obtain ⟨k, hk, hck, hs⟩ := shade (H.inj r) ho he (hcx.trans hxe) hA hbl
  have hke : k ≠ e := fun h => by rw [h] at hk; exact lt_irrefl _ hk
  -- what stays true from round `r + 1` to round `r'`
  have inv : ∀ s, r + 1 ≤ s → s ≤ r' → (∀ i, p s i 1 ≤ p r e 1) ∧ p s c = p r c ∧ Outer (-o) (p s) b ∧
      (∀ i, i ≠ b → o * p s i 0 ≤ o * p r c 0 → p s i = p r i) ∧ o * p r c 0 < o * p s k 0 ∧ p r k 1 ≤ p s k 1 ∧
      p s k 1 < p r e 1 := by
    intro s hs1
    induction s, hs1 using Nat.le_induction with
    | base =>
      intro hs2
      have hI' := hI r le_rfl hrr
      have R := H.round r
      have hbk : k ≠ b := fun h => by have := hb.le c; rw [h] at hck; linarith
      have mid : ∀ i, i ≠ e → i ≠ b → p (r + 1) i = p r i := fun i h1 h2 =>
        no_inner hI' ho (fun h => h1 (outer_unique h he)) fun h => h2 (outer_unique h hb)
      have hkk := mid k hke hbk
      refine ⟨fun i => ?_, mid c hce hcb, over_outer R hbr hno hb hbo, fun i h1 h2 => ?_, by rw [hkk]; exact hck,
        by rw [hkk], by rw [hkk]; exact hk⟩
      · by_cases h1 : i = e
        · rw [h1]; exact (H.sharp r).down o e ho he hov
        by_cases h2 : i = b
        · rw [h2]
          by_cases h3 : b ∈ σ r
          · obtain ⟨-, ⟨j, -, h4⟩, -⟩ := R.climb (-o) b hno hbr hb h3 hbo
            rw [h4]; exact htop j
          · rw [R.idle b h3]; exact htop b
        · rw [mid i h1 h2]; exact htop i
      · by_cases h3 : i = e
        · rw [h3] at h2; linarith
        · exact mid i h3 h1
    | succ s hs1 ih =>
      intro hs2
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih (by omega)
      have R := H.round s
      have hbs : Broad (p s) := H.broad s (by omega) (by omega)
      have hD := hd s (by omega) (by omega)
      have hI' := hI s (by omega) (by omega)
      obtain ⟨a, ha, -⟩ := hlow _ s rfl hs1 (by omega)
      have hka := ha.le k
      have mid : ∀ i, i ≠ a → i ≠ b → p (s + 1) i = p s i := fun i h1 h2 =>
        no_inner hI' ho (fun h => h1 (outer_unique h ha)) fun h => h2 (outer_unique h i3)
      have hca : c ≠ a := fun h => by rw [← h, i2] at hka; linarith
      have hkb : k ≠ b := fun h => by have := i3.le c; rw [i2] at this; rw [h] at i5; linarith
      have up : ∀ o', o' = 1 ∨ o' = -1 → ∀ f, Outer o' (p s) f →
          o' * p s f 0 ≤ o' * p (s + 1) f 0 ∧ p s f 1 ≤ p (s + 1) f 1 ∧ p (s + 1) f 1 ≤ p r e 1 := fun o' ho' f hf => by
        obtain ⟨h1, h2, h3⟩ := R.end_up hbs hD ho' hf
        refine ⟨not_departs hD ho' hf, h2, ?_⟩
        rcases h3 with h3 | ⟨j, h3⟩
        · exact h3.trans (i1 f)
        · exact h3.trans (i1 j)
      have j1 : ∀ i, p (s + 1) i 1 ≤ p r e 1 := fun i => by
        by_cases h1 : i = a
        · rw [h1]; exact (up o ho a ha).2.2
        by_cases h2 : i = b
        · rw [h2]; exact (up (-o) hno b i3).2.2
        · rw [mid i h1 h2]; exact i1 i
      refine ⟨j1, (mid c hca hcb).trans i2, R.outer hbs hD hno i3, fun i h1 h2 => ?_, ?_, ?_, ?_⟩
      · by_cases h3 : i = a
        · rw [h3] at h2; have := (up o ho a ha).1; linarith
        · rw [mid i h3 h1] at h2 ⊢; exact i4 i h1 h2
      · by_cases h3 : k = a
        · have := (up o ho a ha).1; rw [h3] at i5 ⊢; linarith
        · rw [mid k h3 hkb]; exact i5
      · by_cases h3 : k = a
        · have := (up o ho a ha).2.1; rw [← h3] at this; linarith
        · rw [mid k h3 hkb]; exact i6
      · by_cases h3 : k = a
        · obtain ⟨a', ha', j, hj⟩ := hlow _ (s + 1) rfl (by omega) hs2
          rw [outer_unique ha' (R.outer hbs hD ho ha), ← h3] at hj
          exact hj.trans_le (j1 j)
        · rw [mid k h3 hkb]; exact i7
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := inv r' (by omega) le_rfl
  obtain ⟨b', c', hb', hov', -, h1, h2, -, hA'⟩ := departs_view H hno (by omega) hr' h'
  rw [outer_unique hb' i3] at hov' h1 h2 hA'
  exact no_answer (H.inj r') ho he hcl hk hck hs i1 i2 hcb i3 hov' (h1.trans h2) hA' i6 i7 i4

/-- **Between two turns some robot that is no end moves**, whatever happens between them: the end of one side goes inside in round `r`,
and the end of the other side in the later round `r'`. -/
theorem turn_needs_inner (H : Rounds5 σ p x T) (ho : o = 1 ∨ o = -1) (hx : x ≤ r) (hrr : r < r') (hr' : r' < T)
    (h : DepartsAt o (p r) (p (r + 1))) (h' : DepartsAt (-o) (p r') (p (r' + 1))) :
    ∃ s, r ≤ s ∧ s < r' ∧ InnerMove (p s) (p (s + 1)) := by
  -- the first turn back, and the last departure of the side `o` before it
  have hex : ∃ v, r < v ∧ DepartsAt (-o) (p v) (p (v + 1)) := ⟨r', hrr, h'⟩
  obtain ⟨hv1, hv2⟩ := Nat.find_spec hex
  have hv3 : ∀ s, r < s → s < Nat.find hex → ¬ DepartsAt (-o) (p s) (p (s + 1)) := fun s h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  have hv4 : Nat.find hex ≤ r' := Nat.find_min' hex ⟨hrr, h'⟩
  generalize Nat.find hex = v at hv1 hv2 hv3 hv4
  obtain ⟨u, hu, hm⟩ := ((Finset.Ico r v).filter fun s => DepartsAt o (p s) (p (s + 1))).exists_max_image id
    ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hv1⟩, h⟩⟩
  obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
  obtain ⟨hu1, hu3⟩ := Finset.mem_Ico.1 hu1
  by_contra hno
  refine still_turn H ho (hx.trans hu1) hu3 (by omega) hu2 hv2 (fun s h1 h2 => ?_)
    fun s h1 h2 h3 => hno ⟨s, by omega, by omega, h3⟩
  refine no_departure ho (fun h3 => ?_) (hv3 s (by omega) h2)
  have := hm s (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h2⟩, h3⟩)
  simp only [id] at this
  omega

/-- **The number of rounds in which a robot moves that is no end**, from round `x` on and before round `T`. -/
def inner (p : ℕ → Config n) (T x : ℕ) : ℕ := ((Finset.Ico x T).filter fun s => InnerMove (p s) (p (s + 1))).card

theorem inner_anti (h : x ≤ r) : inner p T r ≤ inner p T x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left h))

theorem inner_lt {s : ℕ} (h1 : r ≤ s) (h2 : s < r') (h3 : r' ≤ T) (h : InnerMove (p s) (p (s + 1))) :
    inner p T r' + 1 ≤ inner p T r := by
  have h4 : s ∉ (Finset.Ico r' T).filter fun s => InnerMove (p s) (p (s + 1)) := fun h5 => by
    have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h5).1).1; omega
  unfold inner
  rw [← Finset.card_insert_of_notMem h4]
  refine Finset.card_le_card fun u hu => ?_
  rcases Finset.mem_insert.1 hu with rfl | hu
  · exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, h⟩
  · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hu
    obtain ⟨h5, h7⟩ := Finset.mem_Ico.1 h5
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h7⟩, h6⟩

/-- **The weight of a relay by the moves of the robots between the ends**: at most `(n + 1) (M + 1)`, where `M` is the number of rounds in
which a robot moves that is no end. -/
theorem relay_le_inner (h : Relay σ p T o x w) (H : Rounds5 σ p x T) (ho : o = 1 ∨ o = -1) :
    w ≤ (n + 1) * (inner p T x + 1) := by
  have key : Rounds5 σ p x T → (o = 1 ∨ o = -1) → w = 0 ∨ ∃ r, x ≤ r ∧ r < T ∧ DepartsAt o (p r) (p (r + 1)) ∧
      w ≤ (n + 1) * (inner p T r + 1) := by
    clear H ho
    induction h with
    | nil => exact fun _ _ => Or.inl rfl
    | cons o x r w hx hr hd _ ih =>
      intro H ho
      have h1 := rise_le (H.mono (show x ≤ r + 1 by omega)) ho (by omega)
      refine Or.inr ⟨r, hx, hr, hd, ?_⟩
      rcases ih (H.mono (by omega)) (neg_side ho) with h2 | ⟨r2, h2, h3, h4, h5⟩
      · rw [h2]; nlinarith [Nat.zero_le ((n + 1) * inner p T r)]
      · obtain ⟨s, h6, h7, h8⟩ := turn_needs_inner H ho hx (by omega) h3 hd h4
        have h9 := Nat.mul_le_mul_left (n + 1) (inner_lt h6 h7 h3.le h8)
        rw [mul_add] at h5 ⊢
        rw [mul_add] at h9
        omega
  rcases key H ho with h1 | ⟨r, h1, -, -, h2⟩
  · rw [h1]; exact Nat.zero_le _
  · exact h2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (inner_anti h1)))

end Runs

/-! ## Runs of the fifth revision -/

section Fifth

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} {χ : Choice}

/-- **Relays of the fifth revision**, for every choice: with the hypotheses of `FiveLosses.Relays5`, the weight is at most
`(n + 1) (M + 1)`, where `M` is the number of rounds in which a robot moves that is no end. -/
theorem relay5_le_inner (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) {x T : ℕ} (hb : Broad (p x))
    (hL : ∀ r, x ≤ r → r < T → ¬ Level (p r)) {o : ℝ} (ho : o = 1 ∨ o = -1) {w : ℕ} (h : Relay σ p T o x w) :
    w ≤ (n + 1) * (inner p T x + 1) :=
  relay_le_inner h ⟨hr.inj, run_rounds hχ hr, run_sharp hχ hr, broad_from hr.inj (run_rounds hχ hr) hb hL, hL⟩ ho

/-- **The epochs before level ends, by the moves of the robots between the ends**: at most `2 n + 2 + (n + 1) (M + 1)`, where `M`
is the number of rounds from the second epoch on in which a robot moves that is no end.  So the bound is linear for a bounded `M`. -/
theorem epochs5_inner (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (e : Fin n) {N : ℕ} (hN : 0 < N) {t s : ℕ → ℕ}
    (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (p r)) :
    N ≤ 2 * n + 2 + (n + 1) * (inner p (t N) (t 1) + 1) := by
  obtain ⟨w, h1, h2⟩ := epochs5_relay hχ hr e hN hE hL (o := 1) (Or.inl rfl)
  have h0 := hE 0 hN
  have h01 : s 0 ≤ t 1 := h0.2
  have h1N : t 1 ≤ t N := by
    rcases Nat.lt_or_ge 1 N with h | h
    · exact (hE 1 h).1.1.trans (in_order hE h le_rfl)
    · rw [show N = 1 by omega]
  have hR := run_rounds hχ hr
  have hb := broad_from hr.inj hR (broad_of_epoch hr.inj hR h0.1 (two_robots hr e) fun r h h' => hL r h (by omega)) (u := t N)
    (fun r h h' => hL r (h0.1.1.trans h) h') (t 1) h01 h1N
  have := relay5_le_inner hχ hr hb (fun r h => hL r ((h0.1.1.trans h01).trans h)) (Or.inl rfl) h1
  omega

end Fifth

end

end MobilityMatters.Survey.Separation.Opaque.FiveRelays
