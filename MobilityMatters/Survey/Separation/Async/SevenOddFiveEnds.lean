module

public import MobilityMatters.Survey.Separation.Async.SevenOddFiveLast
public import MobilityMatters.Survey.Separation.Async.SevenOddLevelTime
public import MobilityMatters.Survey.Separation.Async.SevenOddTwoOff

/-!
# Seventh revision, odd teams, five colours or more: from the first final phase to the end

Hub task 7629, after tasks 7620 (`SevenOddFiveLast.lean`) and 7614 (the final phase for three or four colours).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.  The numbers of epochs are ours and are not in the paper.

**The result** (`five_per_size`): for every odd `n` and every `k ≥ 5` there is a constant `fiveCost n k`, so that each run of `n` robots with `k` colours is over, or all robots rest, within `fiveCost n k * epochs` epochs after `Held`; `eleven_five_ends` is `n = 11`, `k = 5`.  `five_solved` is the same from every start.
The leader has any rank, and there is no hypothesis on the state at the first final phase.

## Why

* **The leader is at the level** (`MidAt`, item (2)).  `SevenColumnHeight` keeps an invariant with a level `Z`; in its second phase the leader, when it breaks out, is only known to be *not below* `Z` on the middle column.  `MidAt` adds that it is *at* `Z` there.  This is kept by every event: when the second phase begins, the leader has a good
view, so on the middle column it is at the start of the ray; a move back to the column along a ray ends there, and a leader that breaks out on one height never comes back to the column (`midAt_go`).
* **The rows** (`lastRows_site`, item (2)).  `SevenOddFiveLast.LastRows` holds at the first final phase.  A follower at distance `3` on its row shows that the first phase is over, and one at distance `2` that both levels are the same.  So `SevenOddFinal.Site` holds.
* **At most two low followers** (item (1)).  By `LastRows.low` only the two followers next to the middle and `i` can have a target below the row, so `SevenOddFinal.Site.cheap` replaces the account, and `SevenOddFinal.site_ends` ends the run or leaves `TwoOff`.
* **`TwoOff`** (item (3), `rows_ends`).  Then the leader has the last rank.  With five colours at least three ranks are below `κ - 1`, each with two robots; so outside `i` and the two next to the middle there is one such follower (`rank_low`); it rests on its row by `LastRows.dn` in `rows_ends`.  Besides any robot a follower before the last rank rests on its row too (`NoBig.out`).  These are the two
conditions of `SevenOddTwoOff.site_two_low`.  `TwoOff` is not excluded; the run ends from it.

Once `SevenOddRank.Fv` holds, the level is fixed by `Fv.lev_or`, so nothing about how many followers stay on their rows later is needed.

## Status

`Run`: `0 < δ`, an admitted run, odd `n ≥ 7`.  `Fix`: as in `SevenOddHeld`.

| Statement | Status | Hypotheses |
|---|---|---|
| `midAt_ray` | PROVED | a place on a ray of `Geo`, on the middle column |
| `MidAt.inv` | PROVED | `MidAt` |
| `midAt_go` | PROVED | `Geo.Two`, the leader at `Z` if on the middle column, a move of the leader by a part in `[0, 1]` of its way |
| `midAt_look` | PROVED | `Geo.Base`, `Geo.Two`, a good view (`Geo.Sees`) |
| `midAt_step` | PROVED | odd `n ≥ 7`, the columns `Cells`, two colours, each colour twice, the leader on the middle base, no `WaitX`, `0 ≤ q`, `MidAt`, one event `Evt`, no robot gets a new target by a last view |
| `midAt_run` | PROVED | `Run`, two colours, a frame and `Dropped` at `s`; the conclusion at `t ≥ s` is for `SevenHeightFinal.Quiet` up to `t` |
| `lastRows_site` (item (2)) | PROVED | `Run`, two colours, a frame, `Dropped` and the leader at `t₀`, `t₀ ≤ t`, `Early` up to `t`, the leader on the middle column at `t`, `Z ≤ ρ`, `LastRows` at `t` |
| `rank_low` | PROVED | each colour twice, five colours or more, a leader of the last rank, a set of at most three robots |
| `rows_ends` (items (1) and (3)) | PROVED | `Run`, five colours or more, an `Entry` at `s ≤ t` and the leader there, `Fix`, `LastRows` and `Site` at `t`, `ρ - 1/10 ≤ Z ≤ ρ` |
| `five_ends`: from the first `LastPhase` to the end | PROVED | `0 < δ`, an admitted run, odd `n`, five colours or more, an `Entry` at `s` and the leader there, `Dropped` at `t₀ ≥ s`, `t₀ ≤ t`, `Early` up to `t`, `LastPhase` at `t` |
| `five_per_size` (item (4)): `PerSizeEnds n k`, written out | PROVED | odd `n`, `k ≥ 5` |
| `eleven_five_ends`: `PerSizeEnds 11 5`, written out | PROVED | none |
| `five_solved` | PROVED | odd `n`, `k ≥ 5` |
| one constant for all `n` and `k` | OPEN | |

## Limits

* The constant depends on `n` and `k`: `fiveCost n k = SevenOddLevelTime.cst n k + (48 n + 88)`, times `epochs`.
* Each colour has two robots or more, so `k ≥ 5` needs `n ≥ 10`; for odd `n ≤ 9` the statements are vacuous.
* `SevenOddPerSize.PerSizeEnds` is not named in the statements, because that file and this one together have an import closure above the limit.  `five_per_size` has the same proposition with the definition written out, so a file that imports both can use it as `PerSizeEnds n k` directly.
* "All robots rest" is said of one moment, as in `Soon`.  Even teams, and three or four colours, are not treated here.  No search was run and no example run is given.
* Import closure: 178 modules of this library with this file (limit 185).
-/

@[expose] public section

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

namespace SevenOddFiveEnds

open Settle (Cells)
open SevenOver (WaitX part_fst part_snd)
open SevenRow (offs_mid)
open SevenCalledEnds (inner_ne)
open Settle (lead_one)
open SevenSpan (plc tgt)
open SevenSpanMid (rr row_eq rr_one rr_col)
open SevenOddHeld (Fix Dn)
open SevenOddEnter (Entry Soon Held)
open SevenOddWrongCalls (LastPhase)
open SevenRowRest (Dropped)
open SevenColumnHeight (Geo Team' geo hts Evt Mix row_le ray_iff col_dist)
open SevenHeightFinal (LastView lead_event foll_event)
open SevenOddLevelLost (Early quiet fixed)
open SevenOddFiveLast (NoBig noBig_five atDist mem_atDist atDist_two LastRows first_lastRows)
open SevenOddFinal (Site Cheap TwoOff site_ends)
open SevenOddExact (LooseAnyAt separates_of_any_at)

/-! ## On the middle column the leader is at the level -/

section abstract

variable {F : Type} {κ : ℕ} {G : Geo F κ} {ρ Z Ξ β a : ℝ} {X Y : F → ℝ} {p q p' z : ℝ × ℝ} {f g : F}

/-- A point of a ray on the middle column is the place `(0, Ξ)`. -/
theorem midAt_ray (h : G.Ray p Ξ f (G.r f) a) (h0 : p.1 = 0) : p.2 = Ξ := by
  obtain ⟨a1, -, -⟩ := G.pos f _ (G.rank f).1 (G.rank f).2
  have hs : G.sg f ≠ 0 := by rcases G.side f with h | h <;> rw [h] <;> norm_num
  have ha : a = 0 := (mul_eq_zero.1 (h.1.symm.trans h0)).resolve_right (mul_ne_zero hs a1.ne')
  rw [h.2, ha]; ring

/-- **The invariant of `SevenColumnHeight`, with the place of the leader**: in the second phase the leader is at the level `Z` whenever it is on the middle column.  `Geo.Lost` says only that it is not below `Z` there. -/
def MidAt (G : Geo F κ) (ρ Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop := G.Base ρ Z X Y p q ∧ (G.One ρ Z X Y p q ∨ G.Two ρ Z X Y p q ∧ (p.1 = 0 → p.2 = Z))

theorem MidAt.inv (h : MidAt G ρ Z X Y p q) : G.Inv ρ Z X Y p q := ⟨h.1, h.2.imp id And.left⟩

/-- **A move of the leader keeps its height on the middle column.** -/
theorem midAt_go (h : G.Two ρ Z X Y p q) (m : p.1 = 0 → p.2 = Z) (hM : Mix p q p' β) (b0 : 0 ≤ β) (b1 : β ≤ 1) : p'.1 = 0 → p'.2 = Z := fun h0 => by
  obtain ⟨m1, m2⟩ := hM
  rcases h.2.2 with ⟨g, a, a', -, -, -, r1, r2, -⟩ | ⟨-, -, t, ht, ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, -⟩⟩
  · refine midAt_ray (G := G) (f := g) (a := a + β * (a' - a)) ⟨?_, ?_⟩ h0
    · rw [m1, r1.1, r2.1]; ring
    · rw [m2, r1.2, r2.2]; ring
  · have := Mix.low ⟨m1, m2⟩ b0 b1 h1 h2
    rw [h0, mul_zero] at this; norm_num at this
  · have h4 : t * p.1 + β * (t * q.1 - t * p.1) = 0 := by linear_combination t * h0 - t * m1
    have h5 : t * p.1 = 0 := le_antisymm (by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2)]) h1
    have h6 : p.1 = 0 := (mul_eq_zero.1 h5).resolve_left (by rcases ht with rfl | rfl <;> norm_num)
    rw [m2, h3, m h6]; ring

/-- **When the second phase begins with a good view**, a leader on the middle column is at the level of this view, and this is the level. -/
theorem midAt_look (hB : G.Base ρ Z X Y p z) (h : G.Two ρ Z X Y p z) (hL : G.Sees X p z Ξ) : p.1 = 0 → p.2 = Z := fun h0 => by
  rcases h.2.2 with ⟨g, a, a', -, -, -, r1, -⟩ | ⟨-, -, t, -, ⟨h1, -⟩ | ⟨-, -, h3, -⟩⟩
  · exact midAt_ray r1 h0
  · rw [h0, mul_zero] at h1; norm_num at h1
  · obtain rfl := hL.snd.fixed h.1 (by linarith [hB.high])
    obtain ⟨-, f, s, s', -, -, r, -⟩ := hL
    exact midAt_ray r h0

end abstract

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l : Fin n} {col : Fin n → Fin m} {ρ Z q : ℝ}

/-- **One event keeps it**, as `SevenLossBound.evt_floor`, for some level, as long as no robot gets a new target by a last view. -/
theorem midAt_step (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q)
    (h : MidAt (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l)) (hE : Evt col q x y x' y') (hL : ∀ i, y' i ≠ y i → ¬ LastView col x i) :
    ∃ Z', MidAt (geo ho hn col hle) ρ Z' (hts l x') (hts l y') (x' l) (y' l) := by
  have h5 : 5 ≤ n := by omega
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hs, hT⟩
  · exact ⟨Z, h⟩
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
      have hM : Mix (x i) (y' i) (x' i) β := ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩
      obtain ⟨a, b, c⟩ := h.inv.go hM b0 b1
      rw [e1]
      exact ⟨Z, a, h.2.imp b fun t => ⟨c t.1, midAt_go t.1 t.2 hM b0 b1⟩⟩
    · have e1 : x' l = x l := hne l (Ne.symm hil)
      have key : ∀ f : Team' l, hts l x' f ≤ hts l x f ∧ hts l y' f ≤ hts l x' f := fun f =>
        SevenColumnFixed.move_foll (h.1.yx f) b0 b1 hi hne
      obtain ⟨a, b, c⟩ := h.inv.fall (fun f => (key f).1) fun f => (key f).2
      rw [e1]
      exact ⟨Z, a, h.2.imp b fun t => ⟨c t.1, t.2⟩⟩
  · by_cases hyy : y' i = y i
    · obtain rfl : y' = y := funext fun j => by
        by_cases hj : j = i
        · rw [hj]; exact hyy
        · exact hne j hj
      exact ⟨Z, h⟩
    by_cases hil : i = l
    · subst hil
      have e1 : hts i y' = hts i y := funext fun f => by unfold hts; rw [hne f.1 f.2]
      rw [e1]
      rw [hy] at h
      have hK := lead_event ho hn hle hc h2 htw hl hW (hL i hyy) hQ hs hT
      rcases h.2 with h1 | ⟨h2', hm⟩
      · rcases hK with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hB, -⟩
        · obtain ⟨a, b⟩ := h1.home h.1 hH
          exact ⟨Z, a, .inl b⟩
        · obtain ⟨Z', -, a, b⟩ := h1.look h.1 hS
          exact ⟨Z', a, b.imp_right fun t => ⟨t, midAt_look a t hS⟩⟩
        · obtain ⟨a, b⟩ := h1.brk h.1 hB
          exact ⟨Z, a, .inl b⟩
      · rcases hK with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hB, hno⟩
        · refine absurd ?_ (h2'.no_home h.1 hH)
          intro hp
          by_contra hcon
          push Not at hcon
          refine hW ⟨(x' i).2, fun b l' hl' => ?_, fun f hf => hcon ⟨f, (inner_ne ho h5 hc hl).1 hf⟩⟩
          obtain rfl := (base_odd ho).1 hl'.1
          rw [lead_one h5 hc hl' hl, offs_mid]; exact ⟨hp, rfl⟩
        · obtain ⟨a, b⟩ := h2'.look h.1 hS
          exact ⟨Z, a, .inr ⟨b, hm⟩⟩
        · obtain ⟨a, b, -⟩ := h2'.brk h.1 hB (hno Z)
          exact ⟨Z, a, .inr ⟨b, hm⟩⟩
    · have hj : ∀ j : Team' l, j ≠ ⟨i, hil⟩ → hts l y' j = hts l y j := fun j hj => by
        unfold hts; rw [hne j.1 fun h => hj (Subtype.ext h)]
      rw [hne l (Ne.symm hil)]
      rcases foll_event ho hn hle hc hl hW hq ⟨i, hil⟩ hQ hs hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩ | ⟨hF, -⟩
      · have e1 : hts l y' = hts l y := funext fun j => by
          by_cases hji : j = ⟨i, hil⟩
          · rw [hji]; show (y' i).2 = (y i).2; rw [hk, hy]
          · exact hj j hji
        rw [e1]; exact ⟨Z, h⟩
      · rcases h.2 with h1 | ⟨h2', hm⟩
        · obtain ⟨Z', -, a, b⟩ := h1.call h.1 hj hC hS
          exact ⟨Z', a, .inl b⟩
        · obtain ⟨a, b⟩ := h2'.call h.1 hj hC
          exact ⟨Z, a, .inr ⟨b, hm⟩⟩
      · exact absurd hF (hL i hyy)

end grid

/-! ## The first last signal -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Z M : ℝ} {i l : Fin w.1.n} {s t₀ t : ℕ}

/-- **The invariant with the place of the leader along the run**, from a dropped row on, as long as the run is `Quiet`. -/
theorem midAt_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) :
    ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (hle : ((e l : ℕ) : ℝ) = half w.1.n), (∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l) ∧
      ∀ t ≥ s, SevenHeightFinal.Quiet r α c s t → ∃ Z, MidAt (geo ho hn w.1.col hle) ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) := by
  obtain ⟨e, l, hle, h1, h3⟩ := SevenHeightFinal.run_held hδ hr ho hn h2 hFr hD
  refine ⟨e, l, hle, fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.1⟩, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    intro hO
    obtain ⟨Z, hB, h⟩ := h3 s le_rfl hO
    refine ⟨Z, hB, .inl (h.resolve_right fun h => ?_)⟩
    obtain ⟨g, -, hg⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) 2 (.inr (.inl rfl))
    have a1 : ρ - 1 / 10 ≤ hts l (aimsAt r α c s) g := (hD.1.2 g.1 ((inner_ne ho (by omega) (h1 s le_rfl).1 (h1 s le_rfl).2.1).2 g.2)).1
    linarith [h.1 g hg, hB.yx g, (geo ho hn w.1.col hle).ro_le (Z := Z) g, hB.high]
  | succ t ht ih =>
    intro hO
    obtain ⟨Z, hZ⟩ := ih (hO.sub (Nat.le_succ t))
    obtain ⟨hW, hF⟩ := hO t ht (Nat.lt_succ_self t)
    obtain ⟨hc, hl, hE⟩ := h1 t ht
    exact midAt_step ho hn hle hc h2 w.2.2.2 hl hW (div_pos hδ hFr.1).le hZ hE hF

/-- **The state `LastRows` gives the rows `Site`** (item (2)): at the first time in the final phase the leader is at `(0, Z)`, also when it breaks out, and its target is on a ray to a right signal point or at the height `Z`. -/
theorem lastRows_site (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt t₀) (aimAt r t₀)) (hD : Dropped r α c ρ t₀) (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t)
    (h0 : (plc r α c t l).1 = 0) (hZ : Z ≤ ρ) (R : LastRows w.1.col (plc r α c t) (tgt r α c t) l i Z) : Site w.1.col (plc r α c t) (tgt r α c t) l i Z := by
  have h5 : 5 ≤ w.1.n := by omega
  have hQ := quiet hδ hr ho hn h2 hFr hD hl ht hE
  obtain ⟨e₁, fx⟩ := fixed hr ho h5 h2 hFr hl
  obtain ⟨-, C⟩ := fx t ht
  obtain ⟨e, l', hle, h1, h3⟩ := midAt_run hδ hr ho hn h2 hFr hD
  obtain rfl : l' = l := Settle.lead_one h5 (h1 t₀ le_rfl).1 (h1 t₀ le_rfl).2 hl
  obtain ⟨hc, -⟩ := h1 t ht
  obtain ⟨Z', hB, h⟩ := h3 t ht hQ
  have cd : ∀ {j} (hj : j ≠ l'), |(plc r α c t j).1| = |(geo ho hn w.1.col hle).u ⟨j, hj⟩| := fun hj => col_dist ho hn w.1.col hle hc (C.inn hj) hj
  have at_ : ∀ d : ℝ, d = 2 ∨ d = 3 → ∃ j, ∃ hj : j ≠ l', |(geo ho hn w.1.col hle).u ⟨j, hj⟩| = d ∧ Dn w.1.col (plc r α c t) (tgt r α c t) Z j := fun d hd => by
    have hd1 : d ≠ 1 := by rcases hd with rfl | rfl <;> norm_num
    obtain ⟨f, f1, f2⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) d (.inr hd)
    obtain ⟨g, g1, g2⟩ := (geo ho hn w.1.col hle).ex (-1) (.inr rfl) d (.inr hd)
    by_cases hf : f.1 = i
    · refine ⟨g.1, g.2, g2, R.dn g.1 g.2 (fun hg => ?_) (by rw [cd g.2]; exact fun h => hd1 (g2.symm.trans h))⟩
      have : f = g := Subtype.ext (hf.trans hg.symm)
      rw [this, g1] at f1; norm_num at f1
    · exact ⟨f.1, f.2, f2, R.dn f.1 f.2 hf (by rw [cd f.2]; exact fun h => hd1 (f2.symm.trans h))⟩
  obtain ⟨T, hm⟩ := h.resolve_left fun h => by
    obtain ⟨j, hj, j1, j2, j3⟩ := at_ 3 (.inr rfl)
    have a : ρ - 1 / 10 ≤ (tgt r α c t j).2 := h.1 ⟨j, hj⟩ j1.ge
    rw [j2, j3, row_eq] at a
    linarith [rr_one w.1.col j]
  obtain rfl : Z' = Z := by
    obtain ⟨j, hj, j1, -, j3⟩ := at_ 2 (.inl rfl)
    have a : (plc r α c t j).2 = rowOf w.1.col Z' j := T.1 ⟨j, hj⟩ j1
    rw [j3, row_eq, row_eq] at a; linarith
  have xl : (plc r α c t l').2 = Z' := hm h0
  have fo : ∀ j, j ≠ l' → Z' - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ Z' := fun j hj =>
    ⟨(R.bot j hj).1, (R.bot j hj).2, hB.xZ ⟨j, hj⟩⟩
  have lo := fun j h h' => (R.lo j h h').2
  rcases T.2.2 with ⟨g, a, a', -, ha, ha', r1, r2, -⟩ | ⟨-, -, τ, -, ⟨h, -⟩ | ⟨-, hq, -⟩⟩
  · obtain ⟨k1, k2⟩ := (geo ho hn w.1.col hle).rank g
    refine ⟨h0, xl, midAt_ray r2, (r2.box k1 k2 ha'.1 ha'.2).2.1, .inl ⟨g.1, g.2, a, a', ha.1, ha.2, ha'.1, ha'.2, ?_, ?_⟩, fo, lo⟩
    · exact (ray_iff ho hn w.1.col hle hc g (C.inn g.2) k1 k2).2 r1
    · exact (ray_iff ho hn w.1.col hle hc g (C.inn g.2) k1 k2).2 r2
  · have h : 2 / 5 ≤ τ * (plc r α c t l').1 := h
    rw [h0, mul_zero] at h; norm_num at h
  · have hq : (tgt r α c t l').2 = Z' := Eq.trans hq xl
    exact ⟨h0, xl, fun _ => hq, by rw [hq]; linarith, .inr hq, fo, lo⟩

/-! ## The end -/

/-- **Outside any three robots there is a robot of rank below `κ - 1`**, five colours or more, a leader of the last rank: the robot is outside the set, is not the leader, and has `rr col p + 1 < (palette col).card`.  This says nothing about where the robot is. -/
theorem rank_low {n m : ℕ} {col : Fin n → Fin m} {l : Fin n} (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (c5 : 5 ≤ (palette col).card) (rl : rr col l = (palette col).card)
    (S : Finset (Fin n)) (hS : S.card ≤ 3) : ∃ p, p ∉ S ∧ p ≠ l ∧ rr col p + 1 < (palette col).card := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin m), T = (palette col).filter fun a => rk (palette col) a + 1 < (palette col).card := ⟨_, rfl⟩
  have h3 : 3 ≤ T.card := by
    have h1 : ((palette col).filter fun a => ¬ rk (palette col) a + 1 < (palette col).card).card ≤ 2 := by
      refine (Finset.card_le_card_of_injOn (t := {(palette col).card - 1, (palette col).card}) (rk (palette col)) (fun a ha => ?_) fun a ha b hb h => ?_).trans Finset.card_le_two
      · have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
        have h2 := rk_le (palette col) a
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      · exact rk_inj (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1 h
    have h2 := Finset.card_filter_add_card_filter_not (s := palette col) (fun a => rk (palette col) a + 1 < (palette col).card)
    rw [hT]; omega
  obtain ⟨d, hd, hlt⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (s := S) (t := T) (f := col) (n := 2) (by omega)
  rw [hT] at hd
  obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd1
  obtain ⟨j', hj, he⟩ := tw j
  have ne : ∀ g, col g = col j → g ≠ l ∧ rr col g + 1 < (palette col).card := fun g hg => by
    have h1 : rr col g + 1 < (palette col).card := by unfold rr; rw [hg]; exact hd2
    exact ⟨fun h => by rw [h, rl] at h1; omega, h1⟩
  by_cases h1 : j ∈ S
  · refine ⟨j', fun h4 => absurd hlt (not_lt.2 (Finset.one_lt_card.2 ⟨j, ?_, j', ?_, hj.symm⟩)), ne j' he⟩
    · exact Finset.mem_filter.2 ⟨h1, rfl⟩
    · exact Finset.mem_filter.2 ⟨h4, he⟩
  · exact ⟨j, h1, ne j rfl⟩

/-- **From the state `LastRows` with the rows `Site` to the end** (items (1) and (3)), five colours or more, a leader of any rank: within `7 + SevenOddRank.time n (δ / α)` epochs the run is over or all robots rest, at a height within `1/8` of the row.  `TwoOff` is not excluded, but the run ends from it. -/
theorem rows_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (c5 : 5 ≤ (palette w.1.col).card) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    {e : Fin w.1.n ≃ Fin w.1.n} (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (v1 : ρ - 1 / 10 ≤ Z) (v2 : Z ≤ ρ) (R : LastRows w.1.col (plc r α c t) (tgt r α c t) l i Z)
    (S : Site w.1.col (plc r α c t) (tgt r α c t) l i Z) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  have c3 : 3 ≤ (palette w.1.col).card := by omega
  have H : NoBig w.1.col := noBig_five w.2.2.2 c5
  have d2 := atDist_two C 1
  have Q : Cheap w.1.col (plc r α c t) (tgt r α c t) e l i Z := S.cheap C c3 hn d2 fun j j1 _ h => mem_atDist.2 ⟨j1, R.low j j1 h⟩
  rcases site_ends hδ hr ho hn c3 hEn hl hs C v1 v2 S Q with h | hO
  · exact h
  have rl := hO.1
  -- a follower outside `i` and the two next to the middle rests on its row
  have rest : ∀ f, f ≠ l → f ∉ insert i (atDist (plc r α c t) l 1) → (tgt r α c t f).2 = rowOf w.1.col Z f := fun f h1 h => by
    simp only [Finset.mem_insert, mem_atDist, not_or, not_and] at h
    obtain ⟨a, b⟩ := R.dn f h1 h.1 (h.2 h1)
    rw [a, b]
  refine SevenOddTwoOff.site_two_low hδ hr ho c3 hEn hl hs C v1 v2 S Q (.inl ?_) (.inl fun u => ?_) hO
  · obtain ⟨p, p1, p2, p3⟩ := rank_low w.2.2.2 c5 rl (insert i (atDist (plc r α c t) l 1)) ((Finset.card_insert_le _ _).trans (by omega))
    refine ⟨p, p2, p3, ?_⟩
    have p4 : ((rr w.1.col p : ℕ) : ℝ) + 1 + 1 ≤ (palette w.1.col).card := by exact_mod_cast p3
    rw [rest p p2 p1, row_eq]; linarith
  · obtain ⟨f, f1, f2⟩ := H.out (({l, u} : Finset (Fin w.1.n)) ∪ insert i (atDist (plc r α c t) l 1))
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_le_two (Finset.card_insert_le _ _)).trans (by omega))) (w.1.col l)
    simp only [Finset.mem_union, not_or] at f1
    obtain ⟨f1, f3⟩ := f1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at f1
    exact ⟨f, f1.1, f1.2, lt_of_le_of_ne (rk_le _ _) fun h => f2 (rr_col (h.trans rl.symm)), (rest f f1.1 f3).ge⟩

/-- **From the first `LastPhase` to the end**, every odd `n`, five colours or more, a leader of any rank: `t` is the first time since a dropped row at `t₀` at which the run is over or in the final phase, and it is in the final phase.  No hypothesis on the state at `t`. -/
theorem five_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (c5 : 5 ≤ (palette w.1.col).card) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t) (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  have H : NoBig w.1.col := noBig_five w.2.2.2 c5
  have hn : 7 ≤ w.1.n := le_trans (Nat.le_add_left _ _) (H (w.1.col l))
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := SevenOddSink.two_of_three (by omega)
  have hFr := p2_frame δ hδ w r hr (by omega) h2 α c s hEn.framed t₀ hs
  obtain ⟨e, fx⟩ := fixed hr ho (by omega) h2 hEn.framed hl
  have hl₀ := (fx t₀ hs).2.hl
  obtain ⟨Z, hU, hZ⟩ := first_lastRows hδ hr ho hn h2 H hFr hD hl₀ ht hE hL
  obtain ⟨h0, i, M, hP⟩ := id hL
  obtain ⟨-, R⟩ := hZ i M hP
  exact rows_ends hδ hr ho hn c5 hEn hl (hs.trans ht) (fx t (hs.trans ht)).2 hU.low hU.high R (lastRows_site hδ hr ho hn h2 hFr hD hl₀ ht hE h0 hU.high R)

end run

/-! ## One constant for each team size -/

/-- The constant for `n` robots and `k` colours. -/
def fiveCost (n k : ℕ) : ℕ := SevenOddLevelTime.cst n k + (48 * n + 88)

/-- **From `Held` to the end, five colours or more** (item (4)); the statement is `SevenOddPerSize.PerSizeEnds n k` written out: for every odd `n` and every `k ≥ 5`, within `fiveCost n k * epochs` epochs after `Held` the run is over or all robots rest.  A leader of any rank, no hypothesis on the state. -/
theorem five_per_size {n k : ℕ} (ho : Odd n) (hk : 5 ≤ k) : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = k → LooseAnyAt K δ w := by
  refine ⟨fiveCost n k, fun δ hδ w hw hc r hr α c ρ s t₁ l hEn _ _ hH _ T hT => ?_⟩
  subst hw
  subst hc
  have hn : 7 ≤ w.1.n := le_trans (Nat.le_add_left _ _) (noBig_five w.2.2.2 hk (w.1.col l))
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := SevenOddSink.two_of_three (by omega)
  unfold fiveCost at hT
  rw [add_mul] at hT
  obtain ⟨m, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  rcases SevenOddLevelTime.held_in_time hδ hr ho hn h2 hEn hH e1 with ⟨u, u1, u2, h⟩ | ⟨u, Z, u1, t₀, ⟨g1, -, g3⟩, -, hD, -, hE, hL, -⟩
  · exact ⟨_, u, u1, u2.trans l2, h⟩
  · obtain ⟨v, -, h⟩ := five_ends hδ hr ho hk hEn hH.lead g1 hD g3 hE hL
    obtain ⟨u', a1, a2, a3⟩ := h T (epochs_earlier u1 (epochs_fewer e2 (SevenOddFinal.time_le hδ hEn.framed.1 (by omega) hEn.size)))
    exact ⟨_, u', (g1.trans g3).trans a1, a2, a3⟩

/-- **The team of the task**: eleven robots, five colours. -/
theorem eleven_five_ends : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = 11 → (palette w.1.col).card = 5 → LooseAnyAt K δ w := five_per_size (by decide) le_rfl

/-- **All odd teams with five colours or more are solved** by the seventh revision, from every start; the constant depends on `n` and on the number `k` of colours.  When `2 k > n` there is no world with every colour used at least twice, so the statement is vacuous there. -/
theorem five_solved {n k : ℕ} (ho : Odd n) (hk : 5 ≤ k) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = k → ∀ δ : ℝ, 0 < δ →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) := by
  obtain ⟨K, h⟩ := five_per_size ho hk
  obtain ⟨C, h'⟩ := separates_of_any_at
  exact ⟨C + K, fun w hw hc δ hδ => h' K δ hδ w (hw ▸ ho) fun _ _ => h δ hδ w hw hc⟩

end SevenOddFiveEnds

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
