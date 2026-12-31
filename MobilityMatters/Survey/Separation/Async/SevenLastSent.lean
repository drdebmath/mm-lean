module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeft

@[expose] public section

/-!
# Even teams, `n ≥ 8`: the other leader on its base column ends the start; a leader strictly inside and case (i) are left

Hub task 7571, after 7558 (`SevenLastLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without
memory in the asynchronous scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result**: of the two kinds of looks that
`SevenLastLeft.open_of_half` left open in case (ii), the one from the base column is closed in full; the one from strictly inside, and case (i) with `g` below the row, are open.

The state is `SevenLastLeft.Sent`: all followers but `g` have the colour `a`; `g`, next to its base, has left the row `R` downwards; the leader `l` of its half is on the way to the signal
point `Z` of `g`; with `l` put at `Z` everything is in order.  The other leader `l'` looks before `l` arrives, in a bad view.

## Results

1. **A height that parts two followers ends the start while a leader is outside** (`parted_ends`).  `SevenLastHeld.outside_ends` wants two followers at rest at different heights.  Here they
   may still move: it is enough that one height `q` is strictly above the place and target of one, and strictly below those of the other.  A follower that looks while a leader is outside
   stays where it is, so `q` parts them for ever, nobody is called home, and the leader that is outside is lost.
2. **`l'` on its base column, a follower `f` of its half off the row** (`sent_off_ends`).  The state is a service and `l'` is at `(b', R)`, so `f` rests on its own row, at least `3/2` under
   `R`.  So the break of `l'` is not straight down: it goes **out** at the height `R` (`SevenLoosePending.out_only`).  Until `l'` moves, for up to an epoch, `l` may arrive and serve its whole
   half, and the final phase may begin (`Leaving`, `leaving_next`): with the old target of `l'` put back, the state stays in order.  In all that time `f` is within `1/4` of its row, and
   either `k₀`, the far follower of the half of `g`, rests on `R`, or `g`, which is served before `k₀`, is within `1/4` of its own row, which is another row than that of `f` (`Heights`).  When
   `l'` leaves its place it is outside, and in both cases a height parts two followers.  This takes `N + 3` epochs.
3. **`l'` on its base column, in full** (`sent_base_ends`): with `SevenLastLeft.sent_home_ends` for two followers of its half on the row.
4. **What is left** (`inside_of_half`, `over_or_inside_of_restStep`): case (i) with `g` below the row, or a look of `l'` from **strictly inside** its base, in the state `Sent`.

## What is open

* **(ii)** The look of `l'` from strictly inside its base.  By hand, no Lean statement: `l'` can return to a good place, on the ray of a follower of its half that is not served yet.  With no
  follower of the half served in between, each return is on a steeper ray, so the measure should be the pair (followers of the half off their rows, steepness of the ray of `l'`).
  `SevenGoodViews` and `SevenGoodForever` count such returns, but for halves of two colours (`Varied`), and the half of `l'` has one colour.
* **(i)** `g` below the row, `l` still at `(b, R)`; also where `l` is already sent to the signal point of `g`.
* The case `n = 6`, and `over_of_foreign` and `over_of_restStep` without `TwoBeside`.

## Tests: evidence, not a proof

Before the proof an own C++ program (`ownscratch/lane6/t7571/meas.cpp`) ran random adversarial runs from `Begins` with the literal rule, about 5 CPU-minutes: `n = 8` and `10`, `g` of rank 1 and 2,
about `9.3·10⁶` runs in all.  Every run ended with the start over or a leader lost, after at most 6 epochs.  For the open kind, a leader with a good view after a bad one was seen 317 times, only for
`n = 8` and `g` of rank 1; each time fewer followers of its half were unserved than before, and no return was on the base column.  This fits the measure above, but it is thin: the three other
configurations had no return at all.

## Status

`K : Base8`, `M : Nest`, `B : Begins`, `C : NextToBase` are the hypotheses of `SevenLastHeld`, `I : Sent` is the state of `SevenLastLeft`, `hZ` says that `Z` is the signal point of `g`; `D : Duo`,
`O : Opn` (a run that is not over up to `T`), and the sizes `hH`, `hN`, `hJ` are as there.

| Statement (with its hypotheses) | Status |
|---|---|
| `close_target` (`InOrder`, a follower with its place within `1/4` of its row) | PROVED here, one state |
| `rests_or_nearer` (`Team`, `InOrder`, two followers of one half, `g` nearer to the base than `k`) | PROVED here, one state |
| `level_or_row` (`Team`, `Serve`, the leader of the half on its base column) | PROVED here, one state |
| `gap_stop` (a stop between a place and a target within `1/4` of the row) | PROVED here |
| `parted_ends` (`O`, `hH`, `hN`, `l'` outside, place and target, `q` parts two followers, `N + 2` epochs): `False` | PROVED here, over time |
| `leaders_ne`, `foll_ne_lead` (`D`) | PROVED here |
| `SentHome.arrived` (`SentHome`, `l` at `Z`), `SentHome.views` (`SentHome`, `K`, `M`, `hZ`, `l` not at `Z`, `l'` at `(b', R)`) | PROVED here, one state |
| `leaving_next` (`Leaving`, `K`, `M`, `hZ`, `f` a follower, `t ≤ T`): `Leaving` again, or `l'` is outside with `Heights` | PROVED here, one event |
| `Heights.ends` (`Heights`, `K`, `M`, `f ≠ g` a follower, `l'` outside, `N + 2` epochs): `False` | PROVED here, over time |
| `sent_off_ends` (`I`, `K`, `M`, `hZ`, `t ≤ T`, `l'` looks on its base column, a follower of its half is off `R`, `N + 3` epochs): `False` | PROVED here, over time |
| `sent_base_ends` (`I`, `K`, `M`, `hZ`, `t ≤ T`, `l'` looks on its base column, `sunkEpochs` epochs): `False` | PROVED here, over time |
| `inside_of_half` (`K`, `og` the half of `g`, `C`, `B`, `2 + sunkEpochs` epochs): case (i) with `g` below `R`, or a look of `l'` from strictly inside, with `Sent` | PROVED here, over time |
| `over_or_inside_of_restStep` (hypotheses of `SevenLastLeft.over_or_open_of_restStep`): over in time, or the same | PROVED here, over time |
| Case (ii), `l'` strictly inside at its first look | OPEN |
| Case (i) with `g` below `R` | OPEN |
| `over_of_foreign` and `over_of_restStep` without `TwoBeside` for `n ≥ 8` | OPEN |

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastSent

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (Views look_read rk_close)
open SevenReturns (offs_mix)
open SevenLooseBreak (Low Opn)
open SevenOver (HomeX WaitX)
open SevenLastMono (team_in sunkEpochs)
open SevenLastHeld (Base8 Nest OffRow Begins NextToBase nest_ex sig_offs left_of_begins over_or_begins_of_restStep order_look ray_of_order)
open SevenRowGroups (offs_base)

open SevenLastLeft (Left Sent rest_at_home only_two foll_or_lead open_not_order sent_home_ends sent_of_begins sent_look offRow_ends epochs_joined)

section order

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β R : ℝ} {p f k g : Fin n}

/-- In an orderly state a follower whose place is within `1/4` of its row has a target within `1/4` of its row. -/
theorem close_target (hC : Service.InOrder col x y R) (hf : Foll n (x f).1) (h : |gap col x R f| ≤ 1 / 4) : |gap col y R f| ≤ 1 / 4 := by
  rcases hC.1 with ⟨S, -⟩ | F
  · rcases (S.foll f hf).2 with ⟨h1, -⟩ | ⟨h1, h2, -⟩
    · unfold gap at h ⊢; rwa [h1]
    · unfold gap at h ⊢
      exact abs_le.2 ⟨by linarith, by linarith [(abs_le.1 h).2]⟩
  · exact (F.foll f hf).2.2

/-- In an orderly state a follower `k` rests, or every follower `g` of its half that is nearer to the base is within `1/4` of its row. -/
theorem rests_or_nearer (h : Team x col e) (hC : Service.InOrder col x y R) (hb : Base n b) (hk : Foll n (x k).1) (ok : Own b (x k).1)
    (hg : Foll n (x g).1) (og : Own b (x g).1) (lt : |(x g).1 - b| < |(x k).1 - b|) : y k = x k ∨ |gap col x R g| ≤ 1 / 4 := by
  rcases hC.1 with ⟨S, O⟩ | F
  · rcases (S.foll k hk).2 with ⟨h1, -⟩ | ⟨-, -, -, β, q, hq, oq, h1, -⟩
    · exact .inl h1
    · obtain rfl := own_unique hb hq.1 (h.onCol hk) ok oq
      have := (O _ q hq).1 k hk ok 1 zero_lt_one le_rfl (by rw [onWay_one]; exact h1) g hg og lt
      exact .inr (by unfold gap; rw [this, sub_self, abs_zero]; norm_num)
  · exact .inr (F.foll g hg).2.1

/-- A follower of a service whose leader is on the base column is on the level or on its row. -/
theorem level_or_row (h : Team x col e) (S : Serve col x y R) (hp : Leads x β p) (h0 : (x p).1 = β) (hf : Foll n (x f).1) (ho : Own β (x f).1) :
    (x f).2 = R ∨ (x f).2 = rowOf col R f := by
  rcases (S.foll f hf).2 with h1 | ⟨-, -, -, β₁, q, hq, o1, h2, -⟩
  · exact h1.2
  exfalso
  obtain rfl := own_unique hp.1 hq.1 (h.onCol hf) ho o1
  obtain rfl := h.lead_one hp hq
  have := (h.way_facts (col := col) (Ξ := R) hp.1 hf ho zero_le_one le_rfl).2.2.2.2.2.1
  rw [onWay_one, ← h2] at this
  exact one_ne_zero (this h0)

/-- The gap of a stop between two heights within `1/4` of the row. -/
theorem gap_stop {x' : Fin n → ℝ × ℝ} {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : x' f = partWay (x f) (y f) s) (h1 : |gap col x R f| ≤ 1 / 4) (h2 : |gap col y R f| ≤ 1 / 4) :
    |gap col x' R f| ≤ 1 / 4 := by
  have e1 : gap col x' R f = gap col x R f + s * (gap col y R f - gap col x R f) := by
    unfold gap; rw [h]; show (x f).2 + s * ((y f).2 - (x f).2) - _ = _; ring
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  rw [e1]
  exact abs_le.2 ⟨by nlinarith [mul_nonneg s0 (sub_nonneg.2 a3), mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 a1)],
    by nlinarith [mul_nonneg s0 (sub_nonneg.2 a4), mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 a2)]⟩

end order

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k₀ k₁ u : Fin w.1.n}
  {s t T N J : ℕ} {H R o : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ} {a : Fin w.1.m}
variable {Z : ℝ × ℝ} {f i j : Fin w.1.n} {q : ℝ}

/-- **A leader outside ends the start if a height parts two followers**, places and targets.  They need not rest: while a leader is outside, a follower that looks stays where it is
(`SevenLastMono.out_stay`), so the height parts them for ever and nobody is called home. -/
theorem parted_ends (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (h : 0 < offs b' (plc r α c s l').1 ∧ 0 < offs b' (tgt r α c s l').1) (hi : Inner w.1.n (plc r α c s i).1) (hj : Inner w.1.n (plc r α c s j).1)
    (pi : (plc r α c s i).2 < q ∧ (tgt r α c s i).2 < q) (pj : q < (plc r α c s j).2 ∧ q < (tgt r α c s j).2) (hE : r.EpochsBetween (N + 2) s T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have key : ∀ t, s ≤ t → t ≤ T → (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∧
      ((plc r α c t i).2 < q ∧ (tgt r α c t i).2 < q) ∧ q < (plc r α c t j).2 ∧ q < (tgt r α c t j).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨h, pi, pj⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨i1, i2⟩, ⟨i3, i4⟩, i5, i6⟩ := ih (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
        · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
            rw [e1]; exact offs_mix D.b0' _ _ _
          rw [e2, e3]
          exact ⟨by rcases b1.eq_or_lt with rfl | b1
                    · linarith
                    · nlinarith [mul_nonneg b0 i2.le, mul_pos (sub_pos.2 b1) i1], i2⟩
        · rw [e2]
          have hH' : ¬ ∃ H, HomeX (plc r α c t) H := by
            rintro ⟨H', hH'⟩
            linarith [hH'.1 i (D.inner t hi), hH'.1 j (D.inner t hj)]
          exact ⟨i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨hH', SevenMixed.out_not_snd (D.lead' t) i1 D.b0' l'⟩).1⟩
      · rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT'⟩
        · have e3 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
          rw [e2, e3]
          exact ⟨by rcases b1.eq_or_lt with rfl | b1
                    · linarith
                    · nlinarith [mul_nonneg b0 (sub_pos.2 i4).le, mul_pos (sub_pos.2 b1) (sub_pos.2 i3)], i4⟩
        · rw [e2, SevenLastMono.out_stay O (by omega) (D.inner t hi) hT' (D.lead' t) i1]; exact ⟨i3, i3⟩
      · rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT'⟩
        · have e3 : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
          rw [e2, e3]
          exact ⟨by rcases b1.eq_or_lt with rfl | b1
                    · linarith
                    · nlinarith [mul_nonneg b0 (sub_pos.2 i6).le, mul_pos (sub_pos.2 b1) (sub_pos.2 i5)], i6⟩
        · rw [e2, SevenLastMono.out_stay O (by omega) (D.inner t hj) hT' (D.lead' t) i1]; exact ⟨i5, i5⟩
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  refine O.outside_end hB hR (N := N) h (fun t h1 h2 => ?_) (by linarith) hE
  rintro ⟨H', hH'⟩
  obtain ⟨-, ⟨i3, -⟩, i5, -⟩ := key t h1 h2
  linarith [hH'.1 i (D.inner t hi), hH'.1 j (D.inner t hj)]

/-- **`SevenLastLeft.Sent` after the other leader has looked at home**: as `Sent`, but only with the old target `(b', R)` of `l'` put back the targets are in order. -/
structure SentHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' g k₀ k₁ : Fin w.1.n) (R : ℝ) (Z : ℝ × ℝ) (t : ℕ) : Prop where
  r0 : (plc r α c t k₀).2 = R ∧ tgt r α c t k₀ = plc r α c t k₀
  r1 : (plc r α c t k₁).2 = R ∧ tgt r α c t k₁ = plc r α c t k₁
  gl : (plc r α c t g).2 < R ∧ (tgt r α c t g).2 < R
  gp : R - 1 / 4 ≤ (plc r α c t g).2 ∧ R - 1 / 4 ≤ (tgt r α c t g).2
  ray : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ plc r α c t l = onWay b R Z s
  aim : tgt r α c t l = Z
  ord : Team (Function.update (plc r α c t) l Z) w.1.col e ∧
    Service.InOrder w.1.col (Function.update (plc r α c t) l Z) (Function.update (Function.update (tgt r α c t) l Z) l' (b', R)) R

/-- **The two heights**: a follower `f` is near its row, place and target; and `k₀` rests on the level, or `g` is near its row, place and target. -/
def Heights (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (f g k₀ : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  (|gap w.1.col (plc r α c t) R f| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) R f| ≤ 1 / 4) ∧
    (((plc r α c t k₀).2 = R ∧ tgt r α c t k₀ = plc r α c t k₀) ∨ (|gap w.1.col (plc r α c t) R g| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) R g| ≤ 1 / 4))

/-- **The other leader is still at home, with a target outside**: with its old target put back the state is in order, or it is so as soon as `l` arrives. -/
structure Leaving (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' f g k₀ k₁ : Fin w.1.n) (R : ℝ) (Z : ℝ × ℝ) (t : ℕ) : Prop where
  home : plc r α c t l' = (b', R)
  out : 0 < offs b' (tgt r α c t l').1
  two : Heights r α c f g k₀ R t
  ord : SentHome r α c b b' e l l' g k₀ k₁ R Z t ∨
    (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', R)) R)

/-- The two leaders are different robots. -/
theorem leaders_ne (D : Duo r α c e b b' l l') : l' ≠ l := fun h =>
  D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))

/-- A follower is none of the two leaders. -/
theorem foll_ne_lead (D : Duo r α c e b b' l l') (h : Inner w.1.n (plc r α c t f).1) : f ≠ l ∧ f ≠ l' :=
  ⟨fun h' => h _ (D.lead t).1 (h' ▸ (D.lead t).2), fun h' => h _ (D.lead' t).1 (h' ▸ (D.lead' t).2)⟩

/-- On arrival of `l` the state is in order, but for the target of `l'`. -/
theorem SentHome.arrived (I : SentHome r α c b b' e l l' g k₀ k₁ R Z t) (h : plc r α c t l = Z) :
    Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', R)) R := by
  obtain ⟨h1, h2⟩ := I.ord
  have e1 : Function.update (plc r α c t) l Z = plc r α c t := by rw [← h]; exact Function.update_eq_self _ _
  have e2 : Function.update (tgt r α c t) l Z = tgt r α c t := by rw [← I.aim]; exact Function.update_eq_self _ _
  rw [e1] at h1
  rw [e1, e2] at h2
  exact ⟨h1, h2⟩

/-- **The view while `l` is on its way and `l'` is at home**: the places are `Left`, and nobody is called home. -/
theorem SentHome.views (I : SentHome r α c b b' e l l' g k₀ k₁ R Z t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (hZ : ∀ t, signalFor w.1.col (plc r α c t) b R g = Z) (hs : plc r α c t l ≠ Z) (hp : plc r α c t l' = (b', R)) :
    Team (plc r α c t) w.1.col e ∧ Left w.1.col (plc r α c t) b R g k₀ k₁ l a ∧ ¬ ∃ H, HomeX (plc r α c t) H := by
  have D := K.O.duo
  have lg : g ≠ l := (foll_ne_lead D (M.fg t)).1
  obtain ⟨h1, -⟩ := I.ord
  have eg : Function.update (plc r α c t) l Z g = plc r α c t g := Function.update_of_ne lg _ _
  have sg : signalFor w.1.col (Function.update (plc r α c t) l Z) b R g = Z :=
    (show _ = signalFor w.1.col (plc r α c t) b R g by unfold signalFor; rw [eg]).trans (hZ t)
  obtain ⟨s, s0, s1, f1⟩ := I.ray
  obtain ⟨-, q2, q3, -, -, -, q7⟩ := h1.way_facts (col := w.1.col) (Ξ := R) (f := g) (D.lead t).1 (by rw [eg]; exact (M.fg t).foll) (by rw [eg]; exact M.og t) s0.le s1
  rw [sg, ← f1] at q2 q3 q7
  have z1 : offs b (plc r α c t l).1 ≤ 0 := not_lt.1 fun h => q2 (SevenStretch.outside_of_offs D.b0 h)
  refine ⟨team_in D z1 (by rw [hp]; exact (offs_base D.b0').le), ⟨D.lead t, M.fg t, M.f0 t, M.f1 t, M.og t, M.o0 t, M.o1 t, M.n0, M.n1, fun h => ?_,
    fun i hi hf => K.one i hi (D.inner 0 hf), only_two K, K.ne.symm, I.r0.1,
    I.r1.1, I.gl.1.ne, abs_le.2 ⟨by linarith [I.gp.1], by linarith [I.gl.1]⟩, q3, fun _ => ⟨lt_of_le_of_ne q3 fun h => s0.ne' (q7 h), by rw [hZ t]; exact hs⟩⟩, fun ⟨H', hH'⟩ => ?_⟩
  · have := M.lt t
    rw [h] at this; exact lt_irrefl _ this
  · have e1 := (hH'.1 g (M.fg t)).trans ((hH'.1 k₀ (M.f0 t)).symm.trans I.r0.1)
    linarith [I.gl.1]

/-- **One event while `l'` is at home with a target outside**: the state is kept, or `l'` is outside, place and target, and the two heights are still there. -/
theorem leaving_next (I : Leaving r α c b b' e l l' f g k₀ k₁ R Z t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (hZ : ∀ t, signalFor w.1.col (plc r α c t) b R g = Z) (hf : Inner w.1.n (plc r α c t f).1) (ht : t ≤ T) :
    Leaving r α c b b' e l l' f g k₀ k₁ R Z (t + 1) ∨
      ((0 < offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1) ∧ Heights r α c f g k₀ R (t + 1)) := by
  have O := K.O
  have D := O.duo
  have ll := leaders_ne D
  have fl := foll_ne_lead D hf
  have gl := foll_ne_lead D (M.fg t)
  have kl := foll_ne_lead D (M.f0 t)
  obtain ⟨hp, ho, ⟨n1, n2⟩, hord⟩ := I
  -- on arrival the first kind is the second kind
  have hord : (SentHome r α c b b' e l l' g k₀ k₁ R Z t ∧ plc r α c t l ≠ Z) ∨
      (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', R)) R) := by
    rcases hord with h | h
    · by_cases hz : plc r α c t l = Z
      · exact .inr (h.arrived hz)
      · exact .inl ⟨h, hz⟩
    · exact .inr h
  by_cases hL : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hL
    obtain ⟨q1, q2, q3⟩ := D.look hi
    have il' : i ≠ l' := fun h => by
      subst h
      rw [q1, hp, offs_base D.b0'] at ho; exact lt_irrefl _ ho
    have oth : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
      rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
      · exact h
      · exact absurd (SevenNoSink.looks_same hj' hi) hj
    refine .inl ?_
    rcases hord with ⟨h, hz⟩ | ⟨h1, h2⟩
    · -- the robot is a follower, and it stays
      obtain ⟨tm, S, hH⟩ := h.views K M hZ hz hp
      have hW := O.no_wait ht
      have hf : Inner w.1.n (plc r α c t i).1 := by
        rcases foll_or_lead D t i with h' | h' | h'
        · exact h'
        · exact absurd (by rw [← h.aim, ← h', q1]) hz
        · exact absurd h' il'
      have st : tgt r α c (t + 1) i = plc r α c t i := by
        by_cases h1 : i = g
        · subst h1; exact S.still tm hW hH (M.lt t) (M.fu t) M.nu (M.away t) q3
        by_cases h2 : i = k₀
        · subst h2; exact S.keeps tm D.even hW hH q3
        by_cases h3 : i = k₁
        · subst h3; exact S.swap.keeps tm D.even hW hH q3
        exact S.shut tm hW hH hf h1 h2 h3 q3
      have et : tgt r α c (t + 1) = tgt r α c t := by
        funext j
        by_cases hj : j = i
        · rw [hj, st, q1]
        · exact oth j hj
      refine ⟨by rw [q2]; exact hp, by rw [et]; exact ho, by unfold Heights; rw [q2, et]; exact ⟨n1, n2⟩, .inl ?_⟩
      exact ⟨by rw [q2, et]; exact h.r0, by rw [q2, et]; exact h.r1, by rw [q2, et]; exact h.gl, by rw [q2, et]; exact h.gp, by rw [q2]; exact h.ray, by rw [et]; exact h.aim,
        by rw [q2, et]; exact h.ord⟩
    · -- a look in an orderly state
      have hk := order_look h1 h2 q3 (by rw [Function.update_of_ne il']; exact q1)
      have ex : Function.update (Function.update (tgt r α c t) l' (b', R)) i (tgt r α c (t + 1) i) = Function.update (tgt r α c (t + 1)) l' (b', R) := by
        funext j
        by_cases hj : j = i
        · rw [hj, Function.update_self, Function.update_of_ne il']
        rw [Function.update_of_ne hj]
        by_cases hj' : j = l'
        · rw [hj', Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj', Function.update_of_ne hj', oth j hj]
      rw [ex] at hk
      have cl : ∀ {k}, Inner w.1.n (plc r α c t k).1 → |gap w.1.col (plc r α c t) R k| ≤ 1 / 4 → |gap w.1.col (tgt r α c (t + 1)) R k| ≤ 1 / 4 := fun {k} hk' h => by
        have := close_target hk hk'.foll h
        unfold gap at this ⊢
        rwa [Function.update_of_ne (foll_ne_lead D hk').2] at this
      refine ⟨by rw [q2]; exact hp, by rw [oth l' il'.symm]; exact ho, ?_, .inr ⟨by rw [q2]; exact h1, by rw [q2]; exact hk⟩⟩
      unfold Heights
      rw [q2]
      refine ⟨⟨n1.1, cl hf n1.1⟩, ?_⟩
      rcases n2 with ⟨k1, -⟩ | ⟨g1, -⟩
      · rcases rests_or_nearer h1 hk (D.lead t).1 (M.f0 t).foll (M.o0 t) (M.fg t).foll (M.og t) (M.close t k₀ M.n0 (M.f0 t) (M.o0 t)) with h | h
        · rw [Function.update_of_ne kl.2] at h; exact .inl ⟨k1, h⟩
        · exact .inr ⟨h, cl (M.fg t) h⟩
      · exact .inr ⟨g1, cl (M.fg t) g1⟩
  -- a move
  have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
    fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
  choose β b0 b1 e1 e2 using mv
  have rest : ∀ {k}, (plc r α c t k).2 = R ∧ tgt r α c t k = plc r α c t k → (plc r α c (t + 1) k).2 = R ∧ tgt r α c (t + 1) k = plc r α c (t + 1) k := by
    rintro k ⟨h1, h2⟩
    have h3 : plc r α c (t + 1) k = plc r α c t k := by rw [e1, h2, mix_self]
    exact ⟨by rw [h3]; exact h1, by rw [e2, h2, h3]⟩
  have hts : Heights r α c f g k₀ R (t + 1) := by
    refine ⟨⟨gap_stop (b0 f) (b1 f) (e1 f) n1.1 n1.2, by rw [funext e2]; exact n1.2⟩, ?_⟩
    rcases n2 with h | h
    · exact .inl (rest h)
    · exact .inr ⟨gap_stop (b0 g) (b1 g) (e1 g) h.1 h.2, by rw [funext e2]; exact h.2⟩
  rcases (b0 l').eq_or_lt with hz | hz
  swap
  · refine .inr ⟨⟨?_, by rw [e2]; exact ho⟩, hts⟩
    rw [e1]
    show 0 < offs b' ((plc r α c t l').1 + β l' * ((tgt r α c t l').1 - (plc r α c t l').1))
    rw [offs_mix D.b0', hp, offs_base D.b0', zero_add, sub_zero]
    exact mul_pos hz ho
  have hp' : plc r α c (t + 1) l' = (b', R) := by
    rw [e1, ← hz, ← hp]
    refine Prod.ext ?_ ?_
    · show _ + 0 * (_ - _) = _; ring
    · show _ + 0 * (_ - _) = _; ring
  refine .inl ⟨hp', by rw [e2]; exact ho, hts, ?_⟩
  rcases hord with ⟨h, -⟩ | ⟨h1, h2⟩
  · refine .inl ?_
    have hk := Service.inOrder_stop h.ord.1 h.ord.2 (s := fun i => if i = l then 0 else β i) (fun i => by
      by_cases hi : i = l
      · simp [hi]
      · simp only [ite_eq_right hi]; exact ⟨b0 i, b1 i⟩)
    have ex : (fun j => partWay (Function.update (plc r α c t) l Z j) (Function.update (Function.update (tgt r α c t) l Z) l' (b', R) j) ((fun i => if i = l then (0 : ℝ) else β i) j)) =
        Function.update (plc r α c (t + 1)) l Z := by
      funext j
      by_cases hj : j = l
      · rw [hj, Function.update_self, Function.update_of_ne ll.symm, Function.update_self, Function.update_self, mix_self]
      · simp only [ite_eq_right hj]
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
        by_cases hj' : j = l'
        · rw [hj', Function.update_self, hp, hp', mix_self]
        · rw [Function.update_of_ne hj', Function.update_of_ne hj, e1]
    rw [ex] at hk
    obtain ⟨s, s0, s1, f1⟩ := h.ray
    have eg : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β g * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    have p1 := h.gl
    have p2 := h.gp
    have g0 := b0 g
    have g1 := b1 g
    refine ⟨rest h.r0, rest h.r1, ⟨?_, by rw [e2]; exact p1.2⟩, ⟨?_, by rw [e2]; exact p2.2⟩, ⟨s + β l * (1 - s), ?_, ?_, ?_⟩, by rw [e2]; exact h.aim, by rw [funext e2]; exact hk⟩
    · rw [eg]
      rcases g1.eq_or_lt with h | h
      · rw [h]; linarith [p1.2]
      · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 p1.1), mul_nonneg g0 (sub_pos.2 p1.2).le]
    · rw [eg]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 p2.1), mul_nonneg g0 (sub_nonneg.2 p2.2)]
    · have := mul_nonneg (b0 l) (sub_nonneg.2 s1); linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 (b1 l)) (sub_nonneg.2 s1)]
    · rw [e1, f1, h.aim]
      have : Z = onWay b R Z 1 := (onWay_one _ _ _).symm
      conv_lhs => rw [this]
      rw [onWay_one, ← mix_onWay, onWay_one]
  · refine .inr ?_
    have hk := Service.inOrder_stop h1 h2 (s := β) (fun i => ⟨b0 i, b1 i⟩)
    have ex : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) l' (b', R) j) (β j)) = plc r α c (t + 1) := by
      funext j
      by_cases hj : j = l'
      · rw [hj, Function.update_self, hp, hp', mix_self]
      · rw [Function.update_of_ne hj, e1]
    rw [ex] at hk
    exact ⟨hk.1, by rw [funext e2]; exact hk.2⟩

/-- The two heights part two followers, if `f` has another colour than `g`. -/
theorem Heights.ends (h : Heights r α c f g k₀ R s) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (hf : Inner w.1.n (plc r α c s f).1) (fg : f ≠ g)
    (ho : 0 < offs b' (plc r α c s l').1 ∧ 0 < offs b' (tgt r α c s l').1) (hE : r.EpochsBetween (N + 2) s T) : False := by
  have D := K.O.duo
  have O := K.O
  obtain ⟨⟨f1, f2⟩, h⟩ := h
  have f1 := abs_le.1 f1
  have f2 := abs_le.1 f2
  unfold gap at f1 f2 h
  have rf := rowOf_le w.1.col R f
  rcases h with ⟨h1, h2⟩ | ⟨g1, g2⟩
  · exact parted_ends (q := R - 1) O K.low K.hN ho hf (M.f0 s) ⟨by linarith [f1.2], by linarith [f2.2]⟩ ⟨by linarith, by rw [h2]; linarith⟩ hE
  have g1 := abs_le.1 g1
  have g2 := abs_le.1 g2
  have cf : w.1.col f = a := K.one f fg (D.inner 0 hf)
  have rr : 1 ≤ |(rk (palette w.1.col) (w.1.col f) : ℝ) - rk (palette w.1.col) (w.1.col g)| := by
    by_contra hlt
    exact K.ne (cf ▸ rk_close (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (not_le.1 hlt))
  have ef : rowOf w.1.col R f = R - (rk (palette w.1.col) (w.1.col f) + 1 / 2) := rfl
  have eg : rowOf w.1.col R g = R - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := rfl
  rcases le_abs.1 rr with h | h
  · exact parted_ends (q := rowOf w.1.col R f + 1 / 2) O K.low K.hN ho hf (M.fg s) ⟨by linarith [f1.2], by linarith [f2.2]⟩ ⟨by linarith [g1.1], by linarith [g2.1]⟩ hE
  · exact parted_ends (q := rowOf w.1.col R g + 1 / 2) O K.low K.hN ho (M.fg s) hf ⟨by linarith [g1.2], by linarith [g2.2]⟩ ⟨by linarith [f1.1], by linarith [f2.1]⟩ hE

/-- **Case (ii), the other leader at home, a follower of its half off the row**: if `l'` looks from its base column while `l` is on its way to the signal point of `g`, and a follower `f`
of its half is not on `R`, the start is over within `N + 3` epochs: `l'` breaks outwards, and it is outside before the followers can be at one height. -/
theorem sent_off_ends (I : Sent r α c b e l g k₀ k₁ R Z t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (hZ : ∀ t, signalFor w.1.col (plc r α c t) b R g = Z) (ht : t ≤ T) (hl : r.Looks t l') (h0 : (plc r α c t l').1 = b')
    (hf : Inner w.1.n (plc r α c t f).1) (of : Own b' (plc r α c t f).1) (pf : (plc r α c t f).2 ≠ R) (hE : r.EpochsBetween (1 + (N + 2)) (t + 1) T) : False := by
  have D := K.O.duo
  obtain ⟨tm, S, hH, -⟩ := I.views K M hZ ht
  obtain ⟨h1, h2⟩ := I.ord
  have ll := leaders_ne D
  have fl := foll_ne_lead D hf
  have hlead : Leads (Function.update (plc r α c t) l Z) b' l' := ⟨(D.lead' t).1, by rw [Function.update_of_ne ll]; exact (D.lead' t).2⟩
  have hx0 : (Function.update (plc r α c t) l Z l').1 = b' := by rw [Function.update_of_ne ll]; exact h0
  have ef : Function.update (plc r α c t) l Z f = plc r α c t f := Function.update_of_ne fl.1 _ _
  -- the state is a service, since `k₀` is on the level
  have hS : Serve w.1.col (Function.update (plc r α c t) l Z) (Function.update (tgt r α c t) l Z) R := by
    rcases h2.1 with h | F
    · exact h.1
    exfalso
    have k0 := (foll_ne_lead D (M.f0 t)).1
    have h3 := (abs_le.1 (F.foll k₀ (by rw [Function.update_of_ne k0]; exact (M.f0 t).foll)).2.1).2
    unfold gap at h3
    rw [Function.update_of_ne k0, I.r0.1] at h3
    linarith [rowOf_le w.1.col R k₀]
  have rf : tgt r α c t f = plc r α c t f := by
    have := rest_at_home h1 hS hlead hx0 (f := f) (by rw [ef]; exact hf.foll) (by rw [ef]; exact of)
    rwa [Function.update_of_ne fl.1, ef] at this
  have hrow : (plc r α c t f).2 = rowOf w.1.col R f := by
    have := level_or_row h1 hS hlead hx0 (f := f) (by rw [ef]; exact hf.foll) (by rw [ef]; exact of)
    rw [ef] at this
    exact this.resolve_left pf
  have hp : plc r α c t l' = (b', R) := by
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b' l' hlead
    have hs := (h1.way_facts (col := w.1.col) (Ξ := R) hlead.1 hf ho s0 s1).2.2.2.2.2.1 (by rw [← ex]; exact hx0)
    rw [hs, onWay_zero, Function.update_of_ne ll] at ex
    exact ex
  have fg : f ≠ g := fun h => by
    subst h
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hf.foll) (M.og t) of)
  obtain ⟨q1, q2, q3⟩ := D.look hl
  have oth : ∀ j, j ≠ l' → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
    rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
    · exact h
    · exact absurd (SevenNoSink.looks_same hj' hl) hj
  -- the break goes outwards
  have a1 : offs b' (plc r α c t l').1 = 0 := by rw [hp]; exact offs_base D.b0'
  have hout : 0 < offs b' (tgt r α c (t + 1) l').1 := by
    have := (SevenLoosePending.out_only D.n5 (D.lead' t) D.b0' D.step_pos q3 (by rw [a1]; norm_num) hH (K.O.no_wait ht) (S.blind tm (D.lead' t)) hf
      (by rw [hrow, hp]; linarith [rowOf_le w.1.col R f]) fun β p hp' h => by
        exfalso
        have h5 := tm.lead_near hp'
        unfold Near at h5
        have h6 : offs β (plc r α c t p).1 ≤ |(plc r α c t p).1 - β| := by
          unfold offs
          split_ifs with h7
          · rw [h7, sub_zero]
          · rcases lt_or_gt_of_ne h7 with h8 | h8
            · rw [Real.sign_of_neg h8]; linarith [neg_abs_le ((plc r α c t p).1 - β)]
            · rw [Real.sign_of_pos h8]; linarith [le_abs_self ((plc r α c t p).1 - β)]
        rw [h] at h6; linarith).2
    rw [a1, zero_add] at this
    rcases this with h | h
    · rw [h]; norm_num
    · exact D.step_pos.trans_le h
  have I' : Leaving r α c b b' e l l' f g k₀ k₁ R Z (t + 1) := by
    have z : ∀ {x : Fin w.1.n → ℝ × ℝ}, (x f).2 = rowOf w.1.col R f → |gap w.1.col x R f| ≤ 1 / 4 := fun h => by
      unfold gap; rw [h, sub_self, abs_zero]; norm_num
    have k0 := oth _ (foll_ne_lead D (M.f0 t)).2
    have k1 := oth _ (foll_ne_lead D (M.f1 t)).2
    have kg := oth _ (foll_ne_lead D (M.fg t)).2
    refine ⟨by rw [q2]; exact hp, hout, ⟨⟨by rw [q2]; exact z hrow, z (by rw [oth f fl.2, rf]; exact hrow)⟩, .inl (by rw [q2, k0]; exact I.r0)⟩,
      .inl ⟨by rw [q2, k0]; exact I.r0, by rw [q2, k1]; exact I.r1, by rw [q2, kg]; exact I.gl, by rw [q2, kg]; exact I.gp, by rw [q2]; exact I.ray,
        by rw [oth l ll.symm]; exact I.aim, by rw [q2]; exact h1, ?_⟩⟩
    rw [q2]
    convert h2 using 1
    funext j
    by_cases hj : j = l'
    · rw [hj, Function.update_self, Function.update_of_ne ll, q1, hp]
    rw [Function.update_of_ne hj]
    by_cases hj' : j = l
    · rw [hj', Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj', Function.update_of_ne hj', oth j hj]
  obtain ⟨v₁, ⟨v₁', E, hv⟩, hE⟩ := epochs_add 1 hE
  have hv : v₁' ≤ v₁ := hv
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l'
  -- up to the next look of `l'` it leaves its place
  by_contra
  have all : ∀ τ, t + 1 ≤ τ → τ ≤ v → Leaving r α c b b' e l l' f g k₀ k₁ R Z τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => I'
    | succ τ hτ ih =>
      intro h
      refine (leaving_next (ih (by omega)) K M hZ (D.inner τ hf) (by omega)).resolve_right fun ⟨h3, h4⟩ => ?_
      exact h4.ends K M (D.inner (τ + 1) hf) fg h3 (epochs_earlier (by omega) hE)
  have := (all v v1 le_rfl).home
  rw [v4] at this
  rw [this, offs_base D.b0'] at hout
  exact lt_irrefl _ hout

/-- **Case (ii), the other leader on its base column, in full**: if `l'` looks from its base column while `l` is on its way to the signal point of `g`, the start is over in time. -/
theorem sent_base_ends (I : Sent r α c b e l g k₀ k₁ R Z t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (hZ : ∀ t, signalFor w.1.col (plc r α c t) b R g = Z) (ht : t ≤ T) (hl : r.Looks t l') (h0 : (plc r α c t l').1 = b')
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) : False := by
  obtain ⟨i, j, -, -, i1, j1, i2, j2, lt⟩ := K.pair (K.O.duo.lead' t).1 t
  have hE' : r.EpochsBetween (1 + (N + 2)) (t + 1) T := epochs_fewer hE (by unfold sunkEpochs; omega)
  by_cases hi : (plc r α c t i).2 = R
  swap
  · exact sent_off_ends I K M hZ ht hl h0 i1 i2 hi hE'
  by_cases hj : (plc r α c t j).2 = R
  swap
  · exact sent_off_ends I K M hZ ht hl h0 j1 j2 hj hE'
  exact sent_home_ends I K M hZ ht hl h0 i1 j1 i2 j2 (fun h => by rw [h] at lt; exact lt_irrefl _ lt) hi hj hE

/-- **Case B from `Begins`, what is left**: in time `g` leaves the row downwards, and then either `l` is still at `(b, R)`, or `l` is sent to the signal point of `g` and the other leader
looks before `l` arrives, everything but the place of `l` in order (`Sent`), from a place strictly inside its base. -/
theorem inside_of_half (K : Base8 r α c e b b' l l' g a H N J x₀ T) (og : Own b (x₀ g).1) (C : NextToBase x₀ g) (B : Begins r α c g R s)
    (hE : r.EpochsBetween (1 + (1 + sunkEpochs J N (SevenStartEnds.size δ w.1))) s T) :
    ∃ τ, s < τ ∧ τ ≤ T ∧ OffRow r α c b l g R τ ∧ (plc r α c τ g).2 < R ∧ (plc r α c τ l = (b, R) ∨
      ∃ k₀ k₁ t, τ ≤ t ∧ t ≤ T ∧ r.Looks t l' ∧ Sent r α c b e l g k₀ k₁ R (signalFor w.1.col (plc r α c τ) b R g) t ∧ offs b' (plc r α c t l').1 < 0) := by
  have D := K.O.duo
  obtain ⟨k₀, k₁, u, M⟩ := nest_ex K og C
  obtain ⟨u₁, ⟨u₁', E₁, h₁⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₂, ⟨u₂', E₂, h₂⟩, hE⟩ := epochs_add 1 hE
  have h₁ : u₁' ≤ u₁ := h₁
  have h₂ : u₂' ≤ u₂ := h₂
  have m₂ : u₁ ≤ u₂' := E₂.1
  have m₃ := epochs_le hE
  obtain ⟨τ, a1, a2, L, hs⟩ := sent_of_begins K M B E₁ (by omega)
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E₂ l'
  have hends : ¬ (R < (plc r α c τ g).2 ∨ (plc r α c τ l ≠ (b, R) ∧ tgt r α c τ l ≠ signalFor w.1.col (plc r α c τ) b R g)) := fun h =>
    offRow_ends K M L h (epochs_earlier (by omega) (epochs_fewer hE (by unfold sunkEpochs; omega)))
  have gl : (plc r α c τ g).2 < R := lt_of_le_of_ne (not_lt.1 fun h => hends (.inl h)) fun h => by
    have := L.side
    rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this
  refine ⟨τ, a1, by omega, L, gl, ?_⟩
  by_cases p0 : plc r α c τ l = (b, R)
  · exact .inl p0
  have hZ : ∀ q, signalFor w.1.col (plc r α c q) b R g = signalFor w.1.col (plc r α c τ) b R g := fun q => by
    unfold signalFor; rw [D.column q (M.fg τ)]
  obtain ⟨t, t1, t2, t3, I⟩ := sent_look (hs gl p0 (by_contra fun h => hends (.inr ⟨p0, h⟩))) K M hZ (by omega) (by omega) v3
  refine .inr ⟨k₀, k₁, t, t1, by omega, t3, I, lt_of_le_of_ne (I.views K M hZ (by omega)).2.2.2 fun z => ?_⟩
  exact sent_base_ends I K M hZ (by omega) t3 (SevenHaltSix.base_of_offs D.b0' z) (epochs_earlier (by omega) hE)

/-- **A last step at rest for `n ≥ 8`, what is left of case B**: `inside_of_half` for the half of `g`, whichever of the two it is; `p` is the leader of this half and `p'` the other one. -/
theorem over_or_inside_of_restStep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1) + 2) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ g β β' p p' R τ, β ≠ β' ∧ Leads (plc r α c τ) β p ∧ Leads (plc r α c τ) β' p' ∧ t < τ ∧ τ ≤ T ∧ OffRow r α c β p g R τ ∧
      (plc r α c τ g).2 < R ∧ (plc r α c τ p = (β, R) ∨
      ∃ k₀ k₁ q, τ ≤ q ∧ q ≤ T ∧ r.Looks q p' ∧ Sent r α c β e p g k₀ k₁ R (signalFor w.1.col (plc r α c τ) β R g) q ∧ offs β' (plc r α c q p').1 < 0) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  push Not at hO
  refine .inr ?_
  obtain ⟨T', E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  rcases over_or_begins_of_restStep D n8 hF hH hN hJ h0 hb h E₁ with ⟨u, h1, h2⟩ | ⟨g, a, R, s, K₁, C, h1, -, B, E⟩
  · exact absurd h2 (hO u (h1.trans hT))
  have K : Base8 r α c e b b' l l' g a H N J (plc r α c t) T := { K₁ with O := ⟨D, hF, hO⟩ }
  have E' : r.EpochsBetween (1 + (1 + sunkEpochs J N (SevenStartEnds.size δ w.1))) s T := epochs_fewer (epochs_joined _ E E₂) (by omega)
  have ho : Own b (plc r α c t g).1 ∨ Own b' (plc r α c t g).1 := by
    have hh : b' = -b := by
      rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2 <;> first
        | exact absurd (h2.trans h1.symm) D.ne
        | exact absurd (h1.trans h2.symm) D.ne
        | linarith
    unfold Own
    rw [hh]
    rcases le_total 0 ((plc r α c t g).1 * b) with h | h
    · exact .inl h
    · exact .inr (by linarith)
  rcases ho with ho | ho
  · obtain ⟨τ, h3, h4, h5⟩ := inside_of_half K ho C B E'
    exact ⟨g, b, b', l, l', R, τ, D.ne, D.lead τ, D.lead' τ, h1.trans_lt h3, h4, h5⟩
  · obtain ⟨τ, h3, h4, h5⟩ := inside_of_half K.symm ho C B E'
    exact ⟨g, b', b, l', l, R, τ, D.ne.symm, D.lead' τ, D.lead τ, h1.trans_lt h3, h4, h5⟩

end SevenLastSent
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
