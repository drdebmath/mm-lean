module

public import MobilityMatters.Survey.Separation.Async.SevenReturns

@[expose] public section

/-!
# Seventh revision for `separation/async`: `StartEnds`, the length of the start without `PhiDrops`

Hub task 7166.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

`StartEnds` replaces `StartLength`, which has the false hypothesis `PhiDrops` (`not_phiDrops`, `Async/SevenPhi.lean`).
**`StartEnds` as printed here is VACUOUS (25 Dec 2026)**: `FewReturns` is false (`not_fewReturns`, `Async/SevenFewReturns.lean`, task 7173), and it is a
hypothesis of `StartEnds`.  What is wanted is its conclusion, which is OPEN.  The reduction to three statements about one stretch
of a run stands, but the count of the stretches needs a statement in place of `FewReturns`.

| source | Lean | status |
|---|---|---|
| ours, S4 repaired, on pp. 187-189: the start is over within `C` times `epochs` epochs | `StartEnds` | VACUOUS, see above; its conclusion is **OPEN**, searched |
| ours: a clean state in time, any start, `n ≥ 5`, two colours | `cleanInTime_of_startEnds` | PROVED (CONDITIONAL: `FewReturns`, `Span`, `StartEnds`, `RowOver`, `OverClean`); `FewReturns`, `Span` and `RowOver` are false |
| Theorem 2, p. 189, as an existence statement | `theorem2_of_startEnds` | PROVED (CONDITIONAL: the same five) |
| ours: at most two robots ever lead | `SevenStartEnds.two_leaders` | PROVED |
| ours: `StartEnds` from the length of one stretch in which no leader changes its kind of view | `SevenStartEnds.startEnds_of_stretch` | PROVED (CONDITIONAL: `StretchEnds`, which may use `Span`); `FewReturns` is used here |
| ours: the length of one stretch | `SevenStartEnds.StretchEnds` | STATED ONLY |
| ours: ... from its three cases | `SevenStartEnds.stretchEnds_of` | PROVED (CONDITIONAL: `QuietEnds`, `SeenEnds`, `MixedEnds` of this file) |
| ours, case 1: no leader has a sound view or a homecoming | `SevenStartEnds.QuietEnds` | STATED ONLY |
| ours, case 2: every leader has only such views | `SevenStartEnds.SeenEnds` | STATED ONLY |
| ours, case 3: one leader has only such views, the other never | `SevenStartEnds.MixedEnds` | STATED ONLY |
| ours: case 3 does not occur for odd `n` | `SevenStartEnds.mixed_even` | PROVED |
| ours: `StartEnds` from the three cases | `SevenStartEnds.startEnds_of` | PROVED (CONDITIONAL: the three cases, each may use `Span`) |

`FewReturns`, `Span`, `RowOver` (all false) and `OverClean` (proved: `SevenEvenClimb.overClean`) are stated in
`Async/RevisedSeven.lean`; they occur here only as
explicit hypotheses.  `P5_frame` and `CleanServes` are proved in `Async/SevenService.lean`.

## Why few returns are enough for the count

Cut the run into `4 n + 4` stretches of `C (⌈height / δ⌉ + ⌈width / δ⌉)` epochs.  If the start is not over, then in every
stretch some leader looks both in a view that it `Sees` (sound, or a homecoming) and in one that it does not.  Only two
robots ever lead, so one of them does so in `2 n + 2` stretches.  A bad *Look* in one of these and a good one in the next
are a return, so there are `n + 1` returns, against `FewReturns`.  Since `epochs` is `n (⌈height / δ⌉ + ⌈width / δ⌉)`, the
constant is `5 C`.  **No potential is needed.**

**Repeated false homecomings.**  A homecoming that calls a leader after an unsound *Look* of it is a return by definition,
so `FewReturns` bounds these calls.  Several calls with no unsound *Look* between them do occur: the leader is stopped on
its home line while the other leader is still at the height of the followers.  They lie in one stretch.

`StretchEnds` is not known to follow from `StartEnds`: it asks for a time without the factor `n`.  So a refutation of one
of the three cases would not refute `StartEnds`.

## Search: evidence, not a proof

Own C++ program with the literal rule, **doubles, tolerance `10⁻⁷`, not exact arithmetic**, about 20 CPU-minutes: beam
search from idle starts that are frames, scored by the number of epochs before the start is over; stops at all special
points and at the minimum distance `δ`; a state met again with more epochs would be reported as a loop.  The starts aim at
coincidences: leaders on their home lines, at `2/5`, on their base column above or below a row, on rays.  Let
`N = ⌈height / δ⌉ + ⌈width / δ⌉`; `StartEnds` allows `C n N`.

* **Control**: from the start of `SevenPhi.bad_run` the search finds the rise of `phi` by `2`, and at most `13` epochs.
* **Longest starts**, in epochs divided by `N`: `n = 5`: `1.77`; `n = 6`: `1.42` with two colours, `1.67` with three;
  `n = 7`: `1.31`; `n = 8`: `1.00`.  No growth with `n` was seen, but the beam is narrow and larger teams are searched less.
* **No loop.**  A leader called home again after another kind of view: never seen (at most one such call in a run).
  Calls in a row in one coincidence: up to `4` for `δ = 1/8`.
* **Not searched**: `n > 8`, more than three colours, old targets at the start (the statement has none).
  The three cases were not searched apart from whole starts.

## What is left (a flat list)

1. `QuietEnds`.  By hand: an unsound *Look* sends a leader down or out (`SevenReturns.look_goes`, end bases), `Span` gives
   the floor, so it comes to `2/5` below all followers and waits.  To prove: the followers settle, also after a complete
   break that is only transient (`SevenSpan.TrueBreaks` is open), and odd `n`.
2. `SeenEnds`.  By hand: after a few epochs all pending targets come from sound views or homecomings.  To prove: these
   views have one `Ξ`, and the targets together are a clean state or a homecoming.
3. `MixedEnds`, only even `n`.  By hand: the leader without a good view comes to `2/5`, where no view is sound; then the
   other one can only be called home, and a *Look* of the first in the same places is a homecoming too.
4. A true statement in place of `FewReturns`; `Span`, `RowOver`, `OverClean`.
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

section runs

variable {δ : ℝ} {w : SepWorld}

/-! ## The statement -/

/-- **Task S4, repaired: the length of the start**, VACUOUS since `FewReturns` is false (task 7173): with few returns and no drift, the start is over within `C`
times `epochs` epochs.  The conclusion is that of `StartLength`, word by word; `PhiDrops` does not occur. -/
def StartEnds : Prop := FewReturns → Span → ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T → ∃ u ≤ T, Over r α c u

/-! ## The assembly over the new statement -/

variable {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **`CleanInTime` from the five statements.**  Two ways, as in `cleanInTime_of`: the start is a frame (`StartEnds`), or the
first frame is a level row (`RowOver`); then `OverClean`. -/
theorem cleanInTime_of_startEnds (hf : FewReturns) (hs : Span) (hl : StartEnds) (ho : RowOver) (hc : OverClean) :
    CleanInTime := by
  obtain ⟨C₁, h5⟩ := p5_frame
  obtain ⟨C₂, hl⟩ := hl hf hs
  obtain ⟨C₃, ho⟩ := ho
  obtain ⟨C₄, hc⟩ := hc
  refine ⟨(1 + C₁) + ((C₂ + C₃) + 27 * C₄), fun δ hδ w hn h2 r hr T hE => ?_⟩
  rw [add_mul, add_mul, add_mul] at hE
  obtain ⟨T₁, e₁, hE⟩ := epochs_add _ hE
  obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hE
  have hκ := two_colours_le w
  have hH := height_nonneg w
  -- a frame, and the first one
  obtain ⟨T₀, d₁, d₂⟩ := epochs_add _ e₁
  have hd : ∀ t ≥ T₀, Function.Injective (fun i => r.posAt t i 0) := by
    obtain ⟨t0, ht0, hinj⟩ := exists_distinct_columns hδ hr h2
      (epochs_fewer d₁ (by rw [one_mul]; exact n_le_epochs hδ w))
    exact fun t ht => distinct_after p2_order hδ hr hinj (by omega)
  obtain ⟨α', c', hF'⟩ := h5 δ hδ w hn h2 r hr T₀ hd T₁ d₂
  obtain ⟨t₀, ht₀, ⟨α, c, hF₀⟩, hmin⟩ := first_frame (r := r) ⟨α', c', hF' T₁ le_rfl⟩
  have hfr := p2_frame δ hδ w r hr hn h2 α c t₀ (p2_enter δ hδ w r hr hn h2 α c t₀ hF₀)
  have hα := spacing δ hδ w r hr hn h2 α c t₀ hmin hF₀
  have hα0 : 0 < α := hF₀.1
  have hb := spacing_budget (κ := (palette w.1.col).card) hα0 hn hκ hα
  have l₂ := epochs_le e₂
  have l₃ := epochs_le e₃
  have hκ0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hκα := mul_nonneg hκ0 hα0.le
  rcases Nat.eq_zero_or_pos t₀ with h0 | h0
  · -- the start is a frame
    subst h0
    have hst : IsFrame w.1.n α c (Finset.univ.image w.1.start) := by rw [← start_at hr]; exact hF₀
    obtain ⟨u, hu, hO⟩ := hl δ hδ w hn h2 r hr α c hst T₂
      (epochs_earlier (Nat.zero_le _) (epochs_fewer e₂ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
    by_cases hcl : ∃ v ≤ u, Clean α c (r.posAt v) (aimAt r v) w.1.col
    · obtain ⟨v, hv, h⟩ := hcl
      exact ⟨v, by omega, α, c, h, hα⟩
    have hB := height_bounds w
    have ha : ∀ v ≤ u, ∀ i, (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r v i 1 ∧
        aimAt r v i 1 ≤ (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α := fun v hv =>
      hs δ hδ w hn h2 r hr α c hst _ _ hB v fun s hs h => hcl ⟨s, by omega, h⟩
    have hpos := band hδ hr (A := (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α)
      (B := (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α)
      (fun i => ⟨by nlinarith [(hB i).1], by nlinarith [(hB i).2]⟩) u fun s hs => ha s hs.le
    obtain ⟨v, -, hv, h⟩ := clean_of_over hc hδ hn h2 hr (hfr u (Nat.zero_le _)) hO (ha u le_rfl) hpos (by
      have e : height w.1 = (⨆ i, w.1.start i 1) - ⨅ i, w.1.start i 1 := rfl
      nlinarith) (epochs_earlier hu e₃)
    exact ⟨v, hv, α, c, h, hα⟩
  · -- the first frame is a level row
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hrow := enterRow δ hδ w r hr hn h2 α c d (fun u hu => hmin u (by omega)) hF₀
    obtain ⟨u, hu1, hu2, hO, hnear⟩ := ho δ hδ w hn h2 r hr α c (d + 1) (hfr _ le_rfl) hrow hα T₂
      (epochs_earlier ht₀ (epochs_fewer e₂ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
    obtain ⟨L, R, k, hk⟩ := hrow
    have hlev : ∀ i, r.posAt (d + 1) i 1 = r.posAt (d + 1) ⟨0, w.2.1⟩ 1 := fun i => hk.row _ _
    set Y := r.posAt (d + 1) ⟨0, w.2.1⟩ 1 with hY
    obtain ⟨v, -, hv, h⟩ := clean_of_over hc hδ hn h2 hr (hfr u hu1) hO
      (A := Y - (3 * (palette w.1.col).card + 3) * α) (B := Y + (3 * (palette w.1.col).card + 3) * α)
      (fun i => by
        have := abs_le.1 (hnear i).2
        rw [hlev i] at this
        constructor <;> linarith [this.1, this.2])
      (fun i => by
        have := abs_le.1 (hnear i).1
        rw [hlev i] at this
        constructor <;> linarith [this.1, this.2])
      (by nlinarith) (epochs_earlier hu2 e₃)
    exact ⟨v, hv, α, c, h, hα⟩

/-- **Theorem 2 (p. 189) as an existence statement, from the five open statements about the start.** -/
theorem theorem2_of_startEnds (hf : FewReturns) (hs : Span) (hl : StartEnds) (ho : RowOver) (hc : OverClean) : Theorem2 :=
  theorem2_of_P7 (main_of (cleanInTime_of_startEnds hf hs hl ho hc) cleanServes)

namespace SevenStartEnds

open SevenReturns (Stay stay_start stay_run)

/-! ## Stretches of a run -/

/-- The epochs that the size of the start asks for, without the factor `n` of `epochs`. -/
def size (δ : ℝ) (w : ColouredWorld) : ℕ := ⌈height w / δ⌉₊ + ⌈width w / δ⌉₊

/-- From time `s` to `T` every *Look* of the leader `l` at which the break is not complete (`LeadLooks`) is in a sound view
or a homecoming. -/
def Seen (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) (l : Fin w.1.n) : Prop :=
  ∀ t, s ≤ t → t < T → LeadLooks r α c t l → Sees r α c t l

/-- From time `s` to `T` no such *Look* of the leader `l` is in a sound view or a homecoming. -/
def Unseen (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) (l : Fin w.1.n) : Prop :=
  ∀ t, s ≤ t → t < T → LeadLooks r α c t l → ¬ Sees r α c t l

/-- One leader looks and has only good views, another one looks and has none. -/
def Mixed (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∃ l l', (Seen r α c s T l ∧ ∃ t, s ≤ t ∧ t < T ∧ LeadLooks r α c t l ∧ Sees r α c t l) ∧
    Unseen r α c s T l' ∧ ∃ t, s ≤ t ∧ t < T ∧ LeadLooks r α c t l' ∧ ¬ Sees r α c t l'

/-- In a run from a start that is a frame, every stretch of `C (⌈height / δ⌉ + ⌈width / δ⌉)` epochs with the property `S`
contains, or comes after, the end of the start. -/
def EndsWhen (S : ∀ {δ : ℝ} {w : SepWorld}, SepERun (axesAt δ) program w.1 w.junk → ℝ → ℝ → ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * size δ w.1) s T →
      S r α c s T → ∃ u ≤ T, Over r α c u

/-- **The length of one stretch**, STATED ONLY: no leader has both kinds of views. -/
def StretchEnds : Prop := EndsWhen fun r α c s T => ∀ l, Seen r α c s T l ∨ Unseen r α c s T l

/-- **Case 1**, STATED ONLY: no leader has a good view. -/
def QuietEnds : Prop := EndsWhen fun r α c s T => ∀ l, Unseen r α c s T l

/-- **Case 2**, STATED ONLY: all leaders have only good views. -/
def SeenEnds : Prop := EndsWhen fun r α c s T => ∀ l, Seen r α c s T l

/-- **Case 3**, STATED ONLY: one leader has only good views, the other one has none. -/
def MixedEnds : Prop := EndsWhen fun r α c s T => Mixed r α c s T

/-- The three cases are all. -/
theorem stretchEnds_of (h1 : QuietEnds) (h2 : SeenEnds) (h3 : MixedEnds) : StretchEnds := by
  obtain ⟨C₁, h1⟩ := h1
  obtain ⟨C₂, h2⟩ := h2
  obtain ⟨C₃, h3⟩ := h3
  refine ⟨C₁ + C₂ + C₃, fun δ hδ w hn hc r hr α c hF s T hE hS => ?_⟩
  have k1 : C₁ * size δ w.1 ≤ (C₁ + C₂ + C₃) * size δ w.1 := Nat.mul_le_mul_right _ (by omega)
  have k2 : C₂ * size δ w.1 ≤ (C₁ + C₂ + C₃) * size δ w.1 := Nat.mul_le_mul_right _ (by omega)
  have k3 : C₃ * size δ w.1 ≤ (C₁ + C₂ + C₃) * size δ w.1 := Nat.mul_le_mul_right _ (by omega)
  by_cases hU : ∀ l, Unseen r α c s T l
  · exact h1 δ hδ w hn hc r hr α c hF s T (epochs_fewer hE k1) hU
  by_cases hG : ∀ l, Seen r α c s T l
  · exact h2 δ hδ w hn hc r hr α c hF s T (epochs_fewer hE k2) hG
  obtain ⟨l, hl⟩ := not_forall.1 hU
  obtain ⟨l', hl'⟩ := not_forall.1 hG
  refine h3 δ hδ w hn hc r hr α c hF s T (epochs_fewer hE k3)
    ⟨l, l', ⟨(hS l).resolve_right hl, ?_⟩, (hS l').resolve_left hl', ?_⟩
  · by_contra hno
    exact hl fun t a b d e => hno ⟨t, a, b, d, e⟩
  · by_contra hno
    exact hl' fun t a b d => by_contra fun e => hno ⟨t, a, b, d, e⟩

/-! ## The leaders -/

/-- **At most two robots ever lead**, and for odd `n` at most one. -/
theorem two_leaders (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) :
    ∃ l₁ l₂, (Odd w.1.n → l₁ = l₂) ∧ ∀ t b l, Leads (shape w.1.n α c (r.posAt t)) b l → l = l₁ ∨ l = l₂ := by
  obtain ⟨e, h0⟩ := stay_start hδ hr hn h2 hF
  have key : ∀ t b l, Leads (shape w.1.n α c (r.posAt t)) b l → Base w.1.n b ∧ b = ((e l : ℕ) : ℝ) - half w.1.n :=
    fun t b l h => (Settle.lead_iff hn fun j => ((stay_run hr hn h2 h0 t (Nat.zero_le _)).2 j).1).1 h
  have one : ∀ v : ℝ, ∃ l₀, ∀ l, v = ((e l : ℕ) : ℝ) - half w.1.n → l = l₀ := fun v => by
    by_cases h : ∃ l₀, v = ((e l₀ : ℕ) : ℝ) - half w.1.n
    · obtain ⟨l₀, h⟩ := h
      refine ⟨l₀, fun l hl => e.injective (Fin.ext ?_)⟩
      have : ((e l : ℕ) : ℝ) = (e l₀ : ℕ) := by linarith
      exact_mod_cast this
    · exact ⟨⟨0, by omega⟩, fun l hl => absurd ⟨l, hl⟩ h⟩
  by_cases ho : Odd w.1.n
  · obtain ⟨l₀, h⟩ := one 0
    refine ⟨l₀, l₀, fun _ => rfl, fun t b l hl => .inl (h l ?_)⟩
    obtain ⟨hb, e1⟩ := key t b l hl
    rw [Base, ite_eq_left ho] at hb
    rw [← e1, hb]
  · obtain ⟨l₁, h⟩ := one (half w.1.n)
    obtain ⟨l₂, h'⟩ := one (-half w.1.n)
    refine ⟨l₁, l₂, fun h => absurd h ho, fun t b l hl => ?_⟩
    obtain ⟨hb, e1⟩ := key t b l hl
    rw [Base, ite_eq_right ho] at hb
    rcases hb with hb | hb
    · exact .inl (h l (hb ▸ e1))
    · exact .inr (h' l (hb ▸ e1))

/-- **Case 3 is about even `n` only.** -/
theorem mixed_even (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {α c : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s T : ℕ} (h : Mixed r α c s T) : ¬ Odd w.1.n := by
  intro ho
  obtain ⟨l₁, l₂, he, hl⟩ := two_leaders hδ hr hn h2 hF
  obtain ⟨l, l', ⟨-, t, a, b, d, g⟩, hU, t', -, -, d', -⟩ := h
  obtain ⟨-, ⟨β, k⟩, -⟩ := id d
  obtain ⟨-, ⟨β', k'⟩, -⟩ := d'
  have e1 : l = l₂ := (hl t β l k).elim (fun x => x.trans (he ho)) id
  have e2 : l' = l₂ := (hl t' β' l' k').elim (fun x => x.trans (he ho)) id
  subst e1 e2
  exact hU t a b d g

/-! ## The count -/

/-- `M a` epochs are `M` stretches of `a` epochs. -/
theorem cuts {a : ℕ} : ∀ (M : ℕ) {s T : ℕ}, r.EpochsBetween (M * a) s T →
    ∃ g : ℕ → ℕ, g 0 = s ∧ (∀ j < M, r.EpochsBetween a (g j) (g (j + 1))) ∧ g M ≤ T
  | 0, s, T, h => ⟨fun _ => s, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), epochs_le h⟩
  | M + 1, s, T, h => by
    rw [Nat.succ_mul, Nat.add_comm] at h
    obtain ⟨u, h1, h3⟩ := epochs_add a h
    obtain ⟨g, g0, g1, g2⟩ := cuts M h3
    refine ⟨fun j => Nat.casesOn j s g, rfl, fun j hj => ?_, g2⟩
    cases j with
    | zero => exact (g0.symm ▸ h1 : r.EpochsBetween a s (g 0))
    | succ j => exact g1 j (by omega)

/-- In the stretch from `s` to `T` the leader `l` has a good view and a bad one. -/
def Both (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) (l : Fin w.1.n) : Prop :=
  (∃ t, s ≤ t ∧ t < T ∧ LeadLooks r α c t l ∧ ¬ Sees r α c t l) ∧
    ∃ t, s ≤ t ∧ t < T ∧ LeadLooks r α c t l ∧ Sees r α c t l

/-- **Two stretches with both kinds of views give a return**: `2 k` such stretches before the end of the start give `k`
returns. -/
theorem returns_of_both {α c : ℝ} {l : Fin w.1.n} {g : ℕ → ℕ} {M k : ℕ} (hg : ∀ i j, i ≤ j → j ≤ M → g i ≤ g j)
    (hO : ∀ u ≤ g M, ¬ Over r α c u) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < M ∧ Both r α c (g j) (g (j + 1)) l)
    (hk : 2 * k ≤ J.card) : ∃ a b, Returns r α c l k a b := by
  have hq := fun i => hJ _ (J.orderEmbOfCardLe_mem hk i)
  have hm : ∀ i j : Fin (2 * k), i < j → J.orderEmbOfCardLe hk i < J.orderEmbOfCardLe hk j := fun i j h =>
    (J.orderEmbOfCardLe hk).strictMono h
  generalize (J.orderEmbOfCardLe hk : Fin (2 * k) → ℕ) = q at hq hm
  choose A a1 a2 a3 a4 using fun i => (hq i).2.1
  choose B b1 b2 b3 b4 using fun i => (hq i).2.2
  refine ⟨fun i => if h : 2 * i < 2 * k then A ⟨2 * i, h⟩ else 0,
    fun i => if h : 2 * i + 1 < 2 * k then B ⟨2 * i + 1, h⟩ else 0, fun i hi => ?_, fun i hi => ?_⟩
  · have e1 : 2 * i < 2 * k := by omega
    have e2 : 2 * i + 1 < 2 * k := by omega
    simp only [dite_eq_left e1, dite_eq_left e2]
    refine ⟨?_, ⟨a3 _, a4 _⟩, b3 _, b4 _, fun s hs => hO s ?_⟩
    · have := hm ⟨2 * i, e1⟩ ⟨2 * i + 1, e2⟩ (Nat.lt_succ_self _)
      exact ((a2 _).trans_le (hg _ _ this (hq _).1.le)).trans_le (b1 _)
    · exact hs.trans ((b2 _).le.trans (hg _ _ (hq _).1 le_rfl))
  · have e1 : 2 * (i + 1) < 2 * k := by omega
    have e2 : 2 * i + 1 < 2 * k := by omega
    simp only [dite_eq_left e1, dite_eq_left e2]
    have := hm ⟨2 * i + 1, e2⟩ ⟨2 * (i + 1), e1⟩ (by show 2 * i + 1 < 2 * (i + 1); omega)
    exact ((b2 _).le.trans (hg _ _ this (hq _).1.le)).trans (a1 _)

/-- **`StartEnds` from the length of one stretch**, with the constant `5 C`.  The statement about the stretch may use
`Span`. -/
theorem startEnds_of_stretch (h : Span → StretchEnds) : StartEnds := by
  intro hf hs
  obtain ⟨C, hC⟩ := h hs
  refine ⟨5 * C, fun δ hδ w hn h2 r hr α c hF T hE => ?_⟩
  by_contra hcon
  have hO : ∀ u ≤ T, ¬ Over r α c u := fun u hu ho => hcon ⟨u, hu, ho⟩
  have hM : (4 * w.1.n + 4) * (C * size δ w.1) ≤ 5 * C * epochs δ w.1 := by
    have e1 : 5 * C * epochs δ w.1 = 5 * w.1.n * (C * size δ w.1) := by unfold epochs size; ring
    rw [e1]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨g, -, g1, g2⟩ := cuts _ (epochs_fewer hE hM)
  have hg : ∀ i j, i ≤ j → j ≤ 4 * w.1.n + 4 → g i ≤ g j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (epochs_le (g1 j (by omega)))
  have both : ∀ j < 4 * w.1.n + 4, ∃ l, Both r α c (g j) (g (j + 1)) l := by
    intro j hj
    by_contra hno
    obtain ⟨u, hu, ho⟩ := hC δ hδ w hn h2 r hr α c hF _ _ (g1 j hj) fun l => by
      by_contra hl
      obtain ⟨k1, k2⟩ := not_or.1 hl
      refine hno ⟨l, ?_, ?_⟩
      · by_contra hx
        exact k1 fun t a b d => by_contra fun e => hx ⟨t, a, b, d, e⟩
      · by_contra hx
        exact k2 fun t a b d e => hx ⟨t, a, b, d, e⟩
    exact hO u (hu.trans ((hg _ _ hj le_rfl).trans g2)) ho
  obtain ⟨l₁, l₂, -, hl⟩ := two_leaders hδ hr hn h2 hF
  have two : ∀ j < 4 * w.1.n + 4, Both r α c (g j) (g (j + 1)) l₁ ∨ Both r α c (g j) (g (j + 1)) l₂ := by
    intro j hj
    obtain ⟨l, hb⟩ := both j hj
    obtain ⟨⟨t, -, -, ⟨-, ⟨b, k⟩, -⟩, -⟩, -⟩ := id hb
    rcases hl t b l k with e | e
    · exact .inl (e ▸ hb)
    · exact .inr (e ▸ hb)
  -- one leader has both kinds of views in `2 n + 2` stretches
  have few : ∀ l, ((Finset.range (4 * w.1.n + 4)).filter fun j => Both r α c (g j) (g (j + 1)) l).card < 2 * (w.1.n + 1) := by
    intro l
    by_contra hge
    obtain ⟨a, b, hR⟩ := returns_of_both (k := w.1.n + 1) hg (fun u hu => hO u (hu.trans g2))
      (fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩) (not_lt.1 hge)
    have := hf δ hδ w hn h2 r hr α c hF l _ a b hR
    omega
  have hc := Finset.card_le_card (s := Finset.range (4 * w.1.n + 4))
    (t := ((Finset.range (4 * w.1.n + 4)).filter fun j => Both r α c (g j) (g (j + 1)) l₁) ∪
      (Finset.range (4 * w.1.n + 4)).filter fun j => Both r α c (g j) (g (j + 1)) l₂) fun j hj => by
    rcases two j (Finset.mem_range.1 hj) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, h⟩)
  have := hc.trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at this
  have a1 := few l₁
  have a2 := few l₂
  omega

/-- **`StartEnds` from the three cases**, each of which may use `Span`. -/
theorem startEnds_of (h1 : Span → QuietEnds) (h2 : Span → SeenEnds) (h3 : Span → MixedEnds) : StartEnds :=
  startEnds_of_stretch fun hs => stretchEnds_of (h1 hs) (h2 hs) (h3 hs)

end SevenStartEnds

end runs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
