module

public import MobilityMatters.Survey.Separation.Async.SevenRowsNear

@[expose] public section

/-!
# The runs from starts on the rows: who moves first, and how long a leader can be without a good view (seventh revision)

Hub task 7322, after task 7311.  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189), never about the printed program.  `SevenRowsNear.lean` shows that the followers come near
their rows (`Close`) only from an `OnRows` start.  Here we follow the run from such a start while it is open.

## Results (even `n`, runs from a frame)

`κ` is the number of colours, `H` a bound on the height differences of the frame, `N` a number of least moves with
`2 (H + 4 κ + 4) + 2 κ + 4 + 2 δ / α ≤ N δ / α`.

* `first_call`: as long as no follower has got a new target all of them stand as at the start.  The first one that gets one is called down by the
  leader of its half, with all nearer followers of the half on their rows (`Down`), or it stands near a row (`Beside`).  `first_level`: if all
  followers are on `Ξ` at the start, then it is the first case, and the follower is the nearest one of its half.
* `look_or_over`: if all followers stay in a band of height `κ + 1`, then in `2 N + 3` epochs the start is over, or there is a homecoming, or a
  given leader has a good view.  No follower has to stand still for this, as it had to in `SevenCalledBack.good_or_over`.
* `view_or_over`: the same from an `OnRows` start, with `N` from the frame.  `view_or_over_low`: once a follower is `5/4` below `Ξ` there is no
  homecoming; so each leader has a good view in every `2 N + 3` epochs until the start is over, and then no leader is outside.
* `outside_over`: if a leader is outside, place and target, while a follower is `5/4` below `Ξ`, the start is over within `2 N + 3` epochs.

## Why

Without a good view a leader only goes down or out (`goes_far`), in steps of at least `δ / α`; so it ends outside or `κ + 1` below all followers
(`sinks_out`, after `SevenCalledBack.Duo.bad_out`).  From there nobody has a good view, the followers come to rest, and both leaders go to the
places of the break and wait there.  A leader that is outside stays outside, because only a good view or a homecoming brings it back.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| `first_call`, `first_level`, `look_or_over`, `view_or_over`, `view_or_over_low`, `outside_over` | proved here |
| Even `n` and an admitted run (`Even`), `IsFrame` | hypotheses, by name |
| `Full` teams (six far followers of two colours in each half), an `OnRows` start | hypotheses, by name, of all but `look_or_over` |
| The start is open up to `T` (no `Over`) | hypothesis of `first_call`; elsewhere `Over` is a conclusion |
| A bound on the number of good views before `Over` or `Close`, so a number of epochs until one of them | not proved |
| `rests_from_frame` with a bound counted from the frame; `SevenSeen.InsideEnds` | not treated |

A search came first, over idle `OnRows` starts only (nothing planted in motion), `n = 6, 8` and a `Full` team of 34 robots.  In about 27600 open
starts each run was over or `Close` after at most 9 epochs, nearly always over.  Equality of numbers was tested modulo two primes, signs in
floating point.  The control, the homecomings of #7160, was found.  Good views were rare there.  The theorems do not use the search.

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

namespace SevenRowsReach

open Settle (Cells le_mix mix_le)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX Sinks Falls epochs_falls completes_aims part_fst part_snd Looking)
open SevenReturns (offs_mix offs_end)
open SevenMixed (Turn Snd Duo rule_lead goes_far out_not_snd)
open SevenCalls (Even)
open SevenRowGroups (colOf Fol Far fol_iff)
open SevenCalledBack (Gap gap_of gap_zero gap_mono lead_offs rule_break duo_of)
open SevenRowsNear

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H : ℝ}
  {b b' : ℝ} {l l' : Fin w.1.n} {s t T : ℕ}

/-! ## Who moves first -/

/-- Up to `t` no follower has left its height at the start, and none is about to. -/
def Still (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (t : ℕ) : Prop :=
  ∀ f, Fol e f → (placesAt r α c t f).2 = (placesAt r α c 0 f).2 ∧ (aimsAt r α c t f).2 = (placesAt r α c 0 f).2

/-- At the time `u` the follower `i` is the first one that gets a new target: a leader calls it down, or it stands near a row. -/
def First (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (u : ℕ) (i : Fin w.1.n) : Prop :=
  Fol e i ∧ Still r α c e u ∧ (aimsAt r α c (u + 1) i).2 ≠ (placesAt r α c 0 i).2 ∧
    (∀ f, f ≠ i → aimsAt r α c (u + 1) f = aimsAt r α c u f) ∧
    ∃ β Z, 0 ≤ β ∧ β ≤ 1 ∧ (aimsAt r α c (u + 1) i).2 = (placesAt r α c 0 i).2 + β * (Z - (placesAt r α c 0 i).2) ∧
      (SevenRowsNear.Down e w.1.col Ξ (placesAt r α c u) i Z ∨ SevenRowsNear.Beside e w.1.col Ξ (placesAt r α c u) i Z)

/-- While the start is open the reading of an `OnRows` start is fixed. -/
theorem fixed_at (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (ht : t ≤ T) :
    Fixed e w.1.col Ξ (placesAt r α c t) := by
  rcases (states D hFr hF hOv h0 (aims_start D) t ht).2 with ⟨hE, -⟩ | ⟨_, _, _, L⟩
  · exact hE.fixed D.n5 D.even hF
  · exact L.fixed D hF

/-- **Who moves first** from an `OnRows` start. -/
theorem first_call (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) : ∀ t ≤ T,
    Still r α c e t ∨ ∃ u < t, ∃ i, First r α c e Ξ u i := by
  intro t
  induction t with
  | zero => exact fun _ => .inl fun f _ => ⟨rfl, by rw [aims_start D]⟩
  | succ t ih =>
    intro ht
    rcases ih (by omega) with h | ⟨u, hu, h⟩
    swap
    · exact .inr ⟨u, by omega, h⟩
    by_cases hP : ∃ i, Fol e i ∧ Looking r α c t i ∧ (aimsAt r α c (t + 1) i).2 ≠ (aimsAt r α c t i).2
    · obtain ⟨j, hj, ⟨e1, e2, e3, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩, hne⟩ := hP
      have hW : ¬ ∃ h, WaitX (placesAt r α c t) h := SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv (by omega : t ≤ T)
      have ez : (aimsAt r α c (t + 1) j).2 = (placesAt r α c t j).2 + β * (d.2 + (placesAt r α c t j).2 - (placesAt r α c t j).2) := by
        rw [hz, part_snd]
      refine .inr ⟨t, by omega, j, hj, h, by rw [← (h j hj).2]; exact hne, fun f hf => e3 f hf, β, _, b0, b1,
        by rw [← (h j hj).1]; exact ez, ?_⟩
      refine (foll_call D.n5 D.even (D.cells t) (fixed_at D hFr hF hOv h0 (by omega)) hj hW hQ hd).resolve_left fun h1 => hne ?_
      rw [ez, h1, e2]; ring
    · refine .inl fun f hf => ?_
      obtain ⟨a1, a2⟩ := h f hf
      rcases D.event t f with ⟨β, b0, b1, e1, e2⟩ | hL
      · exact ⟨by rw [e1, part_snd, a1, a2]; ring, by rw [e2]; exact a2⟩
      · exact ⟨by rw [hL.1]; exact a1, (by_contra fun h => hP ⟨f, hf, hL, h⟩ : (aimsAt r α c (t + 1) f).2 = (aimsAt r α c t f).2).trans a2⟩

/-- **From the level row the nearest follower of a half moves first**, and the leader of the half calls it. -/
theorem first_level (hlev : ∀ f, Fol e f → (placesAt r α c 0 f).2 = Ξ) {u : ℕ} {i : Fin w.1.n} (h : First r α c e Ξ u i) :
    ∃ b l k, Leads (placesAt r α c u) b l ∧ Own b (colOf e i) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧
      placesAt r α c u l = sig w.1.n (palette w.1.col).card b Ξ (colOf e i) k ∧
      ∀ f, Fol e f → Own b (colOf e f) → |colOf e i - b| ≤ |colOf e f - b| := by
  obtain ⟨hi, hS, -, -, β, Z, -, -, -, hZ⟩ := h
  have lev : ∀ f, Fol e f → (placesAt r α c u f).2 = Ξ := fun f hf => (hS f hf).1.trans (hlev f hf)
  rcases hZ with ⟨b, l, k, ⟨hl, ho, k1, k2, hs, -⟩, hd⟩ | hZ
  · refine ⟨b, l, k, hl, ho, ⟨k1, k2⟩, hs, fun f hf hfo => ?_⟩
    by_contra hlt
    have hlt := not_le.1 hlt
    have hfi : f ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have h1 := (hd f hf hfi hfo).2 hlt
    rw [lev f hf, rowOf_eq] at h1
    have : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := Nat.cast_nonneg _
    linarith
  · exact absurd (lev i hi) (not_beside hZ)

/-! ## A stretch without a good view -/

/-- **A leader without good views ends outside or below all followers**: `SevenCalledBack.Duo.bad_out` with a bound `V + κ + 1` for some follower
at each time in place of a standing follower. -/
theorem sinks_out (D : Duo r α c e b b' l l') {a u v : ℕ} {N : ℕ} {V : ℝ}
    (hB : ∀ t, s ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l')
    (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h)
    (hV : ∀ t, s ≤ t → t ≤ T → ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 ≤ V + (palette w.1.col).card + 1)
    (hsa : s ≤ a) (ha : r.Looks a l') (hau : a < u) (hE : r.EpochsBetween N u v) (hv : v ≤ T)
    (hN : (plc r α c u l').2 - (V - (palette w.1.col).card - 1) + 1 / 3 ≤ N * (δ / α)) :
    ∀ t, v ≤ t → t ≤ T → 0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≤ V - (palette w.1.col).card - 1 := by
  have hρ := D.step_pos
  have huv := epochs_le hE
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = V - (palette w.1.col).card - 1 := ⟨_, rfl⟩
  rw [← hG] at hN ⊢
  have hA := D.ahead_run hB hsa ha
  set X : ℕ → ℝ := fun t => Gap G (offs b' (plc r α c t l').1) (plc r α c t l').2 with hX
  set Y : ℕ → ℝ := fun t => Gap G (offs b' (tgt r α c t l').1) (tgt r α c t l').2 with hY
  have hYX : ∀ t, a < t → t ≤ T → Y t ≤ X t := fun t h1 h2 => gap_mono (hA t h1 h2).1 (hA t h1 h2).2
  have hS : Sinks X Y u T := fun t h1 h2 => by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2, -⟩
    · refine ⟨by simp only [hY, e2]; exact le_rfl, le_max_of_le_left ?_⟩
      have h3 := hA t (by omega) (by omega)
      simp only [hX, e1]
      refine gap_mono ?_ ?_
      · unfold partWay; simp only
        rw [offs_mix D.b0']; exact le_mix b0 b1 (min_le_right _ _) h3.1
      · unfold partWay; simp only
        exact mix_le b0 b1 le_rfl h3.2
    · have e3 : X (t + 1) = X t := by simp only [hX, e2]
      have e4 : Y t = X t := by simp only [hX, hY, e1]
      exact ⟨by rw [e4, ← e3]; exact hYX (t + 1) (by omega) (by omega), by rw [e3]; exact le_max_left _ _⟩
  have hF : Falls r l' (δ / α) X Y u T := fun t h1 h2 => by
    refine ⟨fun hl => ?_, fun hc => ?_⟩
    · obtain ⟨-, e2, hT⟩ := D.look hl
      by_cases hz : 0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≤ G
      · refine le_max_of_le_left ((hYX (t + 1) (by omega) (by omega)).trans ?_)
        simp only [hX, e2]
        exact (gap_of hz).le
      obtain ⟨z1, z2⟩ := not_or.1 hz
      obtain ⟨k1, k2⟩ := hB t (by omega) h2 hl
      rcases rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨-, -, q, -, hq, p, β, b0, b1, hz1, hz2, hGo⟩
      · exact absurd ⟨H, h⟩ k1
      · exact absurd h (hW t h2.le)
      · exact absurd h k2
      have hqV : q ≤ V + (palette w.1.col).card + 1 := by
        obtain ⟨g, g1, g2⟩ := hV t (by omega) h2.le
        exact (hq g g1).trans g2
      rcases goes_far D.b0' hρ hGo b0 b1 (not_lt.1 z1) hz1 hz2 with ⟨h, -⟩ | ⟨h3, h4, h5⟩ | ⟨-, h⟩
      · exact le_max_of_le_left (gap_of (.inl (by linarith))).le
      · by_cases h6 : 0 < offs b' (tgt r α c (t + 1) l').1 ∨ (tgt r α c (t + 1) l').2 ≤ G
        · exact le_max_of_le_left (gap_of h6).le
        · refine le_max_of_le_right ?_
          simp only [hX, hY]
          unfold Gap
          rw [ite_eq_right h6, ite_eq_right hz]
          linarith
      · exact le_max_of_le_left (gap_of (.inr (by rw [h, hG]; linarith))).le
    · have := completes_aims (α := α) (c := c) hc
      show Gap G (offs b' (placesAt r α c (t + 1) l').1) (placesAt r α c (t + 1) l').2 = _
      rw [this]
      rfl
  have h0 := epochs_falls hρ.le N hE (fun t h1 h2 => hS t h1 (by omega)) (fun t h1 h2 => hF t h1 (by omega))
  have h1 : X u - N * (δ / α) ≤ 0 := by
    simp only [hX]
    by_cases hz : 0 < offs b' (plc r α c u l').1 ∨ (plc r α c u l').2 ≤ G
    · rw [gap_of hz]
      have : 0 ≤ (N : ℝ) * (δ / α) := by positivity
      linarith
    · unfold Gap
      rw [ite_eq_right hz]
      linarith [(lead_offs (D.lead' u) D.b0').1]
  rw [max_eq_left (hYX u hau (by omega)), max_eq_left h1] at h0
  intro t h2 h3
  have h4 := (hS.mono huv h2 h3).2
  exact gap_zero ((le_max_left _ _).trans (h4.trans h0))

/-- **A good view of the leader `l'` in `2 N + 3` epochs, or a homecoming, or the start is over**, if all followers stay between `V` and
`V + κ + 1` and all robots within `R` of `V`.  This needs neither a `Full` team nor a follower that stands still. -/
theorem look_or_over (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {N : ℕ} {V R : ℝ} (hg : ∃ g, Fol e g)
    (hV : ∀ t, s ≤ t → t ≤ T → ∀ f, Fol e f → V ≤ (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 ≤ V + (palette w.1.col).card + 1)
    (hR : ∀ t, s ≤ t → t ≤ T → ∀ i, |(placesAt r α c t i).2 - V| ≤ R)
    (hN : 2 * R + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hl : Leads (placesAt r α c s) b' l') :
    (∃ t ≤ T, Over r α c t) ∨ (∃ t, s ≤ t ∧ t ≤ T ∧ ∃ H, HomeX (placesAt r α c t) H) ∨
      ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l' ∧ Snd w.1.col (placesAt r α c t) l' := by
  by_contra hno
  obtain ⟨hno1, hno⟩ := not_or.1 hno
  obtain ⟨hno3, hno2⟩ := not_or.1 hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hno1 ⟨t, h, h'⟩
  obtain ⟨b, l, DD⟩ := duo_of D hl
  have hn := D.n5
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h := fun t ht =>
    SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv ht
  have hH : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H := fun t t1 t2 h => hno3 ⟨t, t1, t2, h⟩
  have hB : ∀ t, s ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' :=
    fun t t1 t2 hlk => ⟨hH t t1 t2.le, fun h => hno2 ⟨t, t1, t2, hlk, h⟩⟩
  obtain ⟨g, hgF⟩ := hg
  have hgI : ∀ t, Inner w.1.n (plc r α c t g).1 := fun t => (fol_iff hn (D.cells t)).1 hgF
  have hV' : ∀ t, s ≤ t → t ≤ T → ∀ f, Fol e f → V ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ V + (palette w.1.col).card + 1 := hV
  -- the epochs
  obtain ⟨u₀, E₀, hE⟩ := hE
  obtain ⟨u₁, H₁, u₂, E₂, u₃, E₃, H₃⟩ := epochs_add N hE
  obtain ⟨a, d, sa, ad, du, hla, -⟩ := E₀.2 l'
  have g1 := epochs_le H₁
  have g2 : u₁ ≤ u₂ := epochs_le (a := 1) ⟨u₂, E₂, le_rfl⟩
  have g3 : u₂ ≤ u₃ := epochs_le (a := 1) ⟨u₃, E₃, le_rfl⟩
  have g4 := epochs_le H₃
  have hR' : ∀ t, s ≤ t → t ≤ T → ∀ i, V - R ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ V + R := fun t t1 t2 i => by
    have : -R ≤ (plc r α c t i).2 - V ∧ (plc r α c t i).2 - V ≤ R := abs_le.1 (hR t t1 t2 i)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR s le_rfl (by omega) l')
  have hρ := DD.step_pos
  have low := sinks_out DD hB hW (fun t t1 t2 => ⟨g, hgI t, (hV' t t1 t2 g hgF).2⟩) sa hla (by omega) H₁ (by omega) (by
    linarith [(hR' u₀ (by omega) (by omega) l').2])
  have low' : ∀ t, u₁ ≤ t → t ≤ T → 0 < offs b' (plc r α c t l').1 ∨
      (plc r α c t l').2 ≤ (plc r α c t g).2 - (palette w.1.col).card - 1 := fun t t1 t2 =>
    (low t t1 t2).imp_right fun h => by linarith [(hV' t (by omega) t2 g hgF).1]
  have hS : ∀ t, u₁ ≤ t → t ≤ T → ∀ i, ¬ Snd w.1.col (plc r α c t) i := fun t t1 t2 i =>
    SevenCalledBack.Duo.none_good DD (hgI t) (low' t t1 t2) i
  have stop : ∀ f, Fol e f → ∀ t, u₂ ≤ t → t ≤ T → tgt r α c t f = plc r α c t f ∧ plc r α c t f = plc r α c u₂ f :=
    fun f hf => SevenCalledBack.Duo.foll_stop DD hW low' (hgI u₁) ((fol_iff hn (D.cells u₁)).1 hf) E₂ (by omega)
  -- the lowest follower
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fol e f) (fun f => (plc r α c u₂ f).2)
    ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgF⟩⟩
  have hg₀F := (Finset.mem_filter.1 hg₀).2
  have hat : ∀ t, u₂ ≤ t → t ≤ T → ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = (plc r α c u₂ g₀).2 :=
    fun t t1 t2 => ⟨g₀, (fol_iff hn (D.cells t)).1 hg₀F, by rw [(stop g₀ hg₀F t t1 t2).2]⟩
  have hlo : ∀ t, u₂ ≤ t → t ≤ T → ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c u₂ g₀).2 ≤ (plc r α c t f).2 :=
    fun t t1 t2 f hf => by
      have hf' := (fol_iff hn (D.cells t)).2 hf
      rw [(stop f hf' t t1 t2).2]
      exact hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf'⟩)
  have hWl := (hR' u₂ (by omega) (by omega) g₀).1
  have hM : 0 ≤ 2 * R + 2 * ((palette w.1.col).card : ℝ) + 2 := by linarith
  have w1 := SevenCalledBack.Duo.leader_waits DD hW (fun t t1 t2 => hH t (by omega) t2) (fun t t1 t2 => hS t (by omega) t2 l') hat hlo
    E₃ H₃ hM (by linarith [(hR' u₃ (by omega) g4 l').2]) (by linarith)
  have w2 := SevenCalledBack.Duo.leader_waits DD.symm hW (fun t t1 t2 => hH t (by omega) t2) (fun t t1 t2 => hS t (by omega) t2 l) hat hlo
    E₃ H₃ hM (by linarith [(hR' u₃ (by omega) g4 l).2]) (by linarith)
  have foll : ∀ f, Inner w.1.n (plc r α c T f).1 →
      (plc r α c u₂ g₀).2 ≤ (plc r α c T f).2 ∧ (plc r α c u₂ g₀).2 ≤ (tgt r α c T f).2 := fun f hf => by
    have k1 := hlo T (by omega) le_rfl f hf
    refine ⟨k1, ?_⟩
    rw [(stop f ((fol_iff hn (D.cells T)).2 hf) T (by omega) le_rfl).1]; exact k1
  refine hOv T le_rfl (.inr (.inl fun β j hj => ?_))
  rcases DD.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨w2.1.1, w2.2⟩, fun f hf => ⟨by linarith [(foll f hf).1, w2.1.2], by linarith [(foll f hf).2, w2.1.2]⟩⟩
  · exact ⟨⟨w1.1.1, w1.2⟩, fun f hf => ⟨by linarith [(foll f hf).1, w1.1.2], by linarith [(foll f hf).2, w1.1.2]⟩⟩

/-! ## From an `OnRows` start -/

/-- **From an `OnRows` start**, for any stretch of `2 N + 3` epochs and any leader `l`: the start is over at its end, or there is a homecoming in
it, at the height `Ξ`, or `l` has a good view in it.  `N` depends on `H`, `κ` and `δ / α` only. -/
theorem view_or_over (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) {N : ℕ} (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hl : Leads (placesAt r α c s) b l) :
    (∃ t ≤ T, Over r α c t) ∨ (∃ t, s ≤ t ∧ t ≤ T ∧ HomeX (placesAt r α c t) Ξ) ∨
      ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l ∧ Snd w.1.col (placesAt r α c t) l := by
  by_cases hO : ∃ t ≤ T, Over r α c t
  · exact .inl hO
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hO ⟨t, h, h'⟩
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH l l)
  obtain ⟨f₀, -, -, -, -, -, -, h1, -⟩ := hF.rich.pick hl.1 l
  have band : ∀ t ≤ T, ∀ f, Fol e f → Ξ - (palette w.1.col).card - 1 ≤ (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 ≤ Ξ :=
    fun t ht f hf => ((states D hFr hF hOv h0 (aims_start D) t ht).1 f hf).1
  have near : ∀ t, s ≤ t → t ≤ T → ∀ i,
      |(placesAt r α c t i).2 - (Ξ - (palette w.1.col).card - 1)| ≤ H + 4 * (palette w.1.col).card + 4 := fun t _ t2 i => by
    by_cases hi : Inner w.1.n (placesAt r α c t i).1
    · obtain ⟨a1, a2⟩ := band t t2 i ((fol_iff D.n5 (D.cells t)).2 hi)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · unfold Inner at hi
      push Not at hi
      obtain ⟨β, hβ, hw⟩ := hi
      have h2 := abs_le.1 (lead_heights D hFr hF hOv h0 hH t t2 β i ⟨hβ, hw⟩).1
      exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  rcases look_or_over D hFr ⟨f₀, h1.1.1⟩
    (fun t _ t2 f hf => ⟨(band t t2 f hf).1, by linarith [(band t t2 f hf).2]⟩) near hN hE hl with h | ⟨t, t1, t2, H', h⟩ | h
  · exact .inl h
  · obtain rfl := fixed_home D.n5 (D.cells t) (fixed_at D hFr hF hOv h0 t2) h
    exact .inr (.inl ⟨t, t1, t2, h⟩)
  · exact .inr (.inr h)

/-- A follower that is `5/4` below `Ξ` stays so, as long as the start is open. -/
theorem stays_low (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) {f : Fin w.1.n} (hf : Fol e f)
    (hlow : (placesAt r α c s f).2 ≤ Ξ - 5 / 4) (hst : s ≤ t) : t ≤ T → (placesAt r α c t f).2 ≤ Ξ - 5 / 4 := by
  induction t, hst using Nat.le_induction with
  | base => exact fun _ => hlow
  | succ t ht ih =>
    intro h1
    have h2 := ih (by omega)
    rcases D.event t f with ⟨β, b0, b1, e1, -⟩ | hL
    · rw [e1, part_snd]
      refine mix_le b0 b1 h2 ?_
      rcases ((states D hFr hF hOv h0 (aims_start D) t (by omega)).1 f hf).2.2 with h | h
      · exact h.trans h2
      · exact h
    · rw [hL.1]; exact h2

/-- With a follower `5/4` below `Ξ` there is no homecoming, as long as the start is open. -/
theorem no_home (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c s f).2 ≤ Ξ - 5 / 4) (hst : s ≤ t) (ht : t ≤ T) : ¬ ∃ H, HomeX (placesAt r α c t) H := by
  rintro ⟨H', h⟩
  obtain ⟨f, hf, h1⟩ := hlow
  have h2 := stays_low D hFr hF hOv h0 hf h1 hst ht
  obtain rfl := fixed_home D.n5 (D.cells t) (fixed_at D hFr hF hOv h0 ht) h
  have h3 : (placesAt r α c t f).2 = H' := h.1 f ((fol_iff D.n5 (D.cells t)).1 hf)
  linarith

/-- **Once a follower is low, each leader has a good view in every `2 N + 3` epochs until the start is over**, and at that time no leader is
outside. -/
theorem view_or_over_low (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) {N : ℕ} (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c s f).2 ≤ Ξ - 5 / 4)
    (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hl : Leads (placesAt r α c s) b l) :
    (∃ t ≤ T, Over r α c t) ∨ ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l ∧ Snd w.1.col (placesAt r α c t) l ∧
      ∀ β j, Leads (placesAt r α c t) β j → offs β (placesAt r α c t j).1 ≤ 0 := by
  by_cases hO : ∃ t ≤ T, Over r α c t
  · exact .inl hO
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hO ⟨t, h, h'⟩
  rcases view_or_over D hFr hF h0 hH hN hE hl with h | ⟨t, t1, t2, h⟩ | ⟨t, t1, t2, t3, h⟩
  · exact .inl h
  · exact absurd ⟨_, h⟩ (no_home D hFr hF hOv h0 hlow t1 t2)
  · exact .inr ⟨t, t1, t2, t3, h, fun β j hj => not_lt.1 fun ho => out_not_snd hj ho (D.ne0 hj.1) l h⟩

/-- **A leader outside while a follower is low ends the start** within `2 N + 3` epochs. -/
theorem outside_over (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) {N : ℕ} (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c s f).2 ≤ Ξ - 5 / 4)
    (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hl : Leads (placesAt r α c s) b l)
    (ho : 0 < offs b (placesAt r α c s l).1 ∧ 0 < offs b (aimsAt r α c s l).1) : ∃ t ≤ T, Over r α c t := by
  by_contra hO
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hO ⟨t, h, h'⟩
  have hb := D.ne0 hl.1
  obtain ⟨b₂, l₂, DD⟩ := duo_of D hl
  have pos : ∀ {β o o' : ℝ}, 0 ≤ β → β ≤ 1 → 0 < o → 0 < o' → 0 < o + β * (o' - o) := fun {β o o'} b0 b1 h h' =>
    (lt_min h h').trans_le (le_mix b0 b1 (min_le_left _ _) (min_le_right _ _))
  have key : ∀ t, s ≤ t → t ≤ T → 0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ho
    | succ t ht ih =>
      intro h1
      obtain ⟨p1, p2⟩ := ih (by omega)
      rcases DD.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
      · rw [e1, e2, part_fst]
        refine ⟨?_, p2⟩
        rw [offs_mix hb]; exact pos b0 b1 p1 p2
      · rw [e2]
        refine ⟨p1, ?_⟩
        obtain ⟨f₁, hf₁, -⟩ := id hlow
        obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fol e f) (fun f => (plc r α c t f).2)
          ⟨f₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf₁⟩⟩
        obtain ⟨o₁, h₁, β, b0, b1, hA, k1, -, -⟩ := rule_break D.n5 (DD.lead' t) hb hT (no_home D hFr hF hOv h0 hlow ht (by omega))
          (SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv (by omega : t ≤ T)) (out_not_snd (DD.lead' t) p1 hb l)
          ⟨g₀, (fol_iff D.n5 (D.cells t)).1 (Finset.mem_filter.1 hg₀).2, rfl⟩
          fun f hf => hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, (fol_iff D.n5 (D.cells t)).2 hf⟩)
        rw [k1]
        refine pos b0 b1 p1 ?_
        rcases hA with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩
        · rw [h]; exact p1
        · rw [h]; norm_num
        · rw [h]; norm_num
        · rw [h]; exact p1
  rcases view_or_over_low D hFr hF h0 hH hN hlow hE hl with h | ⟨t, t1, t2, -, h, -⟩
  · exact hO h
  · exact out_not_snd (DD.lead' t) (key t t1 t2.le).1 hb l h

end SevenRowsReach

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
