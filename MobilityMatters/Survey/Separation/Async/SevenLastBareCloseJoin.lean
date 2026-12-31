module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareResidual
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFitLoose
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutDropped

@[expose] public section

/-!
# Even teams, two colours: `BareClose` joined with the later reductions

Hub task 8010, after 7987 (`SevenLastBareAstray.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: `BareClose` is not closed**; it is cut to the smaller `BareCloseJoin`.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns, and the target of a leader `l'` is off its column; `X` is a level that is read at `t`.  `BareOut`: the target is outside.  `BareIn`: it is strictly inside,
`n = 8`, and a follower `i` that is called (*the misreader*) takes a colour `a` for its own that is not its own.

## Which accepted theorems apply

* To `BareOut`: it contains `OutCalled`, so `SevenLastHomeOutDropped.met_of_called` applies.  It gives `OutMet`: the false signal is gone.
* To `BareIn`: it contains `Stray`, `Crest` and `InLess`, so these apply one after the other: `over_or_drift` (`SevenLastHomeInStray.lean`), `over_or_lure` (`…InDrift`), `over_or_snare` (`…InLure`), `over_or_noose` (`…InSnare`), `over_or_fitNoose`
  (`…InFit`), `over_or_fitLooseNoose` (`…InFitLoose`).  They end in `FitLooseNoose`.  The other branch of these files, `Perch`, needs three colours.
* **Not joined**: `SevenLastHomeOutStaleStart.OutNext`, which also goes on from `OutCalled`.  With it the import closure would be 260 files, over the limit of 245 of the task.

## Results

1. **The join** (`bareCloseJoin_out`, `bareCloseJoin_in`, `over_or_bareCloseJoin`): from `BareClose` the start is over in time, or `BareCloseJoin` holds, which is contained in `BareClose` (`BareCloseJoin.close`).
2. **`BareIn` becomes a condition on the state at `t`** (`BareCloseJoinNoose`).  `FitLooseNoose` allows in its case (2) a state at a later time (`Fallen`); this is gone (`bareCloseJoin_noose`, `bareCloseJoin_shallow`).
3. **The colours are fixed** (`bareCloseJoin_pin`, one view, every even `n ≥ 8`): if a follower of the other half than that of `i` is above its row for `X`, then `i` has the second colour, and so have the leader `p` of its half and the whole other half; the
   other leader and the rest of the half of `i` have the first one.  This holds always in case (2); in case (1) it holds, or all followers beside `i` are exactly on their rows.
4. **Old targets** (`bareCloseJoin_aim`, any colours): at the first last step a follower of the last colour which is not the closest one of its half has no old target under its row for `X`, if it and a nearer follower are not under their rows.

## Why results 3 and 4 hold

* A follower `k` above its row is called by the leader of the other half, so by `p`.  Were `a` the colour of `k`, then `k` would be nearer to the base of `p` than `i`, which is in the half of `p`.  So `k` has the colour of `i`, and as the closest one for `p`
  it leaves no other follower of this colour in the half of `p`.  The caller of `i` has the colour `a`, so it is the other leader, and `i` is the closest one of the colour `a` for it: none is in the other half.  If `i` is exactly on the row of `a`, its
  caller is found from its new target, a last signal.
* If the target of a follower `f` is not its place, take its last call, for a level `Z`.  Each nearer follower `g` was on its row for `Z`, and since then it only went down; at `t` it is not under its row for `X`, so `Z ≥ X`.  A target is at most as far under `Z`
  as the row of the last colour, which is the colour of `f`.

## Status table

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Two* is `card` or `two`
(exactly two colours).  *Frame* is `hF`.  *Low* is `hH : Low` and `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `κ` the number of colours; *Bounds* is *Low* and `hJ : H + 8 κ + 10 ≤ J δ/α`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from
`s` on before `t`).  *Home* is `home`, `home'` (both leaders on their base columns at `t`).  *Team* is `tm : Team` (one state).  `hE`, `hE'` are numbers of epochs, named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| `bareCloseJoin_near` | `ho` (`n` even), `hb` (a base), `hu` (a column), `own`, `no` (one column in the half of `β`, the other not) | PROVED |
| **`bareCloseJoin_pin`** | *Team*, `ho`, *Eight*, `hp`, `hq`, `ne`, `third` (the two leaders, and no other), `home` (both on their base columns), *Two*, `hT`, `hz` (`i` looks and gets a new target), `hi` (`i` in the half of `p`), `V : Views`, `high` (`i` is `3/4` or more above its row), `hk`, `up` (`k` in the other half, above its row) | PROVED, one view |
| **`bareCloseJoin_aim`** | `P : Past` (from the last rest to `t`), *Open*, *Eight*, *Low*, `hE`, `hf`, `hg`, `nr` (`f`, `g` in the half of `l'`, `g` nearer), `top` (`f` has the last colour), `lf`, `lg` (neither is under its row) | PROVED, over time; `outEpochs` |
| `bareCloseJoin_shallow` | *Team*, *Duo*, *Eight*, `A : BareCloseJoinAims` | PROVED: `Shallow`, one state |
| `BareCloseJoinNoose.noose` | `h : BareCloseJoinNoose`, *Team*, *Duo*, *Eight* | PROVED: containment in `FitLooseNoose` |
| **`bareCloseJoin_noose`** | *Open*, *Eight*, *Low*, *Two*, *Rooted*, `hE`, *Home*, `h : FitLooseNoose` | PROVED: `BareCloseJoinNoose`; `outEpochs` |
| `bareCloseJoin_out` | *Duo*, *Eight*, *Frame*, *Bounds*, `h : BareOut` up to `T₁`, `hE` from `T₁` to `T` | PROVED, over time, from an accepted step; `fallEpochs`; `BareCloseJoinOut` is OPEN |
| **`bareCloseJoin_in`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, *Rooted*, `hE`, `hE'`, *Home*, `h : BareIn` | PROVED, over time; `crestEpochs` and `1 + (1 + (1 + (N + 2)))`; `BareCloseJoinIn` is OPEN |
| `BareCloseJoinHome.home`; `BareCloseJoinHome.out` | `h : BareCloseJoinHome`; for `out` also `n10 : 10 ≤ n` | PROVED: containment in `BareHome`; only `BareCloseJoinOut` is left |
| `bareCloseJoin_home` | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, *Rooted*, `tT : t ≤ T₁`, `hE` from `T₁`, *Home*, `h : BareHome` | PROVED, over time; `bareCloseJoinEpochs` |
| **`BareCloseJoin.close`** | `h : BareCloseJoin` | PROVED: containment in `BareClose` up to `T₁` |
| **`over_or_bareCloseJoin`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, `h : BareClose` up to `T₁`, `hE` from `T₁` to `T` | PROVED, over time; `bareCloseJoinEpochs`; `BareCloseJoin` is OPEN |
| `BareCloseJoinHues`, `BareCloseJoinAims`, `BareCloseJoinNoose`, `BareCloseJoinOut`, `BareCloseJoinIn`, `BareCloseJoinHome`, `BareCloseJoin`, `bareCloseJoinEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, and none is claimed.

**Not covered here.**

* **`BareCloseJoinOut`**, every even `n ≥ 8`: `BareOut` with `OutMet`.  It is not a condition on one state: `OutMet` speaks of a last rise and a call at later times.
* **`BareCloseJoinIn`**, `n = 8`: `BareIn` with `BareCloseJoinNoose`.  In full, with two follower colours, `l'` at `X` and its target strictly inside:
  * *case (1)*, the misreader is the follower `j` of the half of `l'`, with `Ready`, `CanFit` and `FitLooseLeft`: (a) all followers beside `j` are exactly on their rows for `X` (their targets may be elsewhere, or `l` is not at rest at `X`); or (b) one of the
    half of `l` is above its row, the colours are fixed, and only the closest follower of the half of `l` may have an old target under its row;
  * *case (2)*, the misreader is in the half of `l`, the target of `l` is strictly inside too, with `Ready` and both leaders at one height: the colours are fixed, and only the closest follower of the half of `l'` may have an old target under its row.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.
* If the targets of both leaders are off their base columns, `BareCloseJoin` is stated for one of them only, as `BareClose` is.
* **The way from a start** to `BareClose` is `SevenLastBareAstray.start_or_bareClose`.  The two theorems fit together (epochs add), but the composed statement is not written here: importing that file too gives a closure of more than 245.
* `OutNext` of `SevenLastHomeOutStaleStart.lean`, see above.
* **Three or more colours**; a start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* The numbers of epochs are sums, not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastBareCloseJoin

open SevenSeenService (halfOf mem_half)
open SevenLastFalls (Views)

/-! ## 1. One view: a misread colour fixes the colours -/

section view

open SevenMixed (Turn)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β β' X ρ u u' : ℝ} {i k p q : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- A column of the half of `β` is nearer to `β` than a column of the other half. -/
theorem bareCloseJoin_near (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (own : Own β u) (no : ¬ Own β u') : |u - β| < |u' - β| := by
  have h1 : |u| ≤ |β| := by
    have := onCol_abs hu
    rcases (base_even ho).1 hb with h | h
    · rw [h]; exact this.trans (le_abs_self _)
    · rw [h, abs_neg]; exact this.trans (le_abs_self _)
  have own : 0 ≤ u * β := own
  have no : u' * β < 0 := not_le.1 no
  have h2 : u ^ 2 ≤ u * β := by
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg u)
    rw [abs_mul_abs_self, ← abs_mul, abs_of_nonneg own] at h3
    rw [sq]; exact h3
  refine sq_lt_sq.1 ?_
  nlinarith [sq_nonneg u']

/-- **The colours of a state with a misreader `i`** in the half of the leader `p` of the base `β`, `q` the other leader: `i` has the second colour, and so have `p` and the whole half of `q`; `q` and the rest of the half of `p` have not. -/
structure BareCloseJoinHues (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (β β' : ℝ) (p q i : Fin n) : Prop where
  near : col p = col i
  far : col q ≠ col i
  mates : ∀ g ∈ halfOf x β, g ≠ i → col g ≠ col i
  half : ∀ g ∈ halfOf x β', col g = col i
  top : rk (palette col) (col i) = 2

/-- **One view fixes the colours**, two colours: the follower `i` of the half of `p` looks and moves (`hT`, `hz`), and is `3/4` or more above its row for `X`; it takes `a` for its own colour and reads `X`; and a follower
`k` of the other half is above its row for `X`. -/
theorem bareCloseJoin_pin (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hp : Leads x β p) (hq : Leads x β' q) (ne : β ≠ β') (third : ∀ γ o, Leads x γ o → (γ = β ∧ o = p) ∨ (γ = β' ∧ o = q))
    (home : ∀ b l, Leads x b l → (x l).1 = b) (two : (palette col).card = 2) (hT : Turn col x i ρ z) (hz : z ≠ x i) (hi : i ∈ halfOf x β) (V : Views col x i a X) (high : 3 / 4 ≤ gap col x X i)
    (hk : k ∈ halfOf x β') (up : 0 < gap col x X k) : BareCloseJoinHues x col β β' p q i := by
  have fol : ∀ {γ g}, g ∈ halfOf x γ → Foll n (x g).1 := fun h => (mem_half.1 h).1
  have own : ∀ {γ g}, g ∈ halfOf x γ → Own γ (x g).1 := fun h => (mem_half.1 h).2
  -- the ranks
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have lt : rk (palette col) a < rk (palette col) (col i) := by
    by_contra h
    have h : (rk (palette col) (col i) : ℝ) ≤ rk (palette col) a := by exact_mod_cast not_lt.1 h
    unfold gap rowOf row at high
    unfold row at o1 o2
    linarith
  have r1 := rk_pos V.mem
  have r2 := rk_le (palette col) (col i)
  have ri : rk (palette col) (col i) = 2 := by omega
  have ai : a ≠ col i := fun h => by rw [h] at lt; exact lt_irrefl _ lt
  have hue : ∀ g, col g ≠ a → col g = col i := fun g h => by
    by_contra h'
    have := Finset.two_lt_card.2 ⟨a, V.mem, col g, mem_palette _ _, col i, mem_palette _ _, h.symm, ai, h'⟩
    omega
  -- the two halves
  have no : ∀ {g}, g ∈ halfOf x β' → ¬ Own β (x g).1 := fun hg h => ne (own_unique hp.1 hq.1 (tm.onCol (fol hg)) h (own hg))
  have no' : ∀ {g}, g ∈ halfOf x β → ¬ Own β' (x g).1 := fun hg h => ne (own_unique hp.1 hq.1 (tm.onCol (fol hg)) (own hg) h)
  have N1 : ∀ {g h}, g ∈ halfOf x β → h ∈ halfOf x β' → |(x g).1 - β| < |(x h).1 - β| := fun hg hh => bareCloseJoin_near ho hp.1 (tm.onCol (fol hg)) (own hg) (no hh)
  have N2 : ∀ {g h}, g ∈ halfOf x β → h ∈ halfOf x β' → |(x h).1 - β'| < |(x g).1 - β'| := fun hg hh => bareCloseJoin_near ho hq.1 (tm.onCol (fol hh)) (own hh) (no' hg)
  have ne_i : ∀ {g}, g ∈ halfOf x β' → g ≠ i := fun hg h => no hg (by rw [h]; exact own hi)
  -- the caller of `k` is `p`
  obtain ⟨γ, o, hl, hc, tw, cl, cl'⟩ := (V.others k (ne_i hk) (fol hk)).2 up.ne'
  have tw : ¬ Own γ (x k).1 := by
    rcases tw with h | h
    · exact absurd h.1 up.not_gt
    · exact h.2
  obtain ⟨eγ, eo⟩ : γ = β ∧ o = p := (third γ o hl).resolve_right fun h => tw (by rw [h.1]; exact own hk)
  rw [eo] at hc
  rw [eγ] at cl cl'
  have ck : col k = col i := hue k fun h => (cl' h.symm).not_gt (N1 hi hk)
  have cp : col p = col i := hc.trans ck
  have mates : ∀ g ∈ halfOf x β, g ≠ i → col g = a := fun g hg gi => by
    by_contra h
    exact (cl g gi (fol hg) ((hue g h).trans ck.symm)).not_gt (N1 hg hk)
  have mates' : ∀ g ∈ halfOf x β, g ≠ i → col g ≠ col i := fun g hg gi h => ai ((mates g hg gi).symm.trans h)
  -- a leader of the colour `a` is `q`
  have lead : ∀ {γ o}, Leads x γ o → col o = a → γ = β' ∧ o = q := fun {γ o} h h' => (third γ o h).resolve_left fun h2 => ai (by rw [← h', h2.2]; exact cp)
  have key : (∃ γ o, Leads x γ o ∧ col o = a ∧ ∀ g, g ≠ i → Foll n (x g).1 → col g = a → |(x i).1 - γ| ≤ |(x g).1 - γ|) → BareCloseJoinHues x col β β' p q i := by
    rintro ⟨γ, o, h1, h2, h3⟩
    obtain ⟨e1, e2⟩ := lead h1 h2
    rw [e1] at h3
    rw [e2] at h2
    exact ⟨cp, by rw [h2]; exact ai, mates', fun g hg => hue g fun h => (h3 g (ne_i hg) (fol hg) h).not_gt (N2 hi hg), ri⟩
  by_cases own0 : (x i).2 - row X (rk (palette col) a) = 0
  swap
  · obtain ⟨γ, o, h1, h2, -, h3⟩ := V.own.2 own0
    exact key ⟨γ, o, h1, h2, h3⟩
  by_cases all : ∀ g ∈ halfOf x β, g ≠ i → gap col x X g = 0
  swap
  · push Not at all
    obtain ⟨g, hg, gi, g0⟩ := all
    obtain ⟨γ, o, h1, h2, -, h3, -⟩ := (V.others g gi (fol hg)).2 g0
    have cg := mates g hg gi
    obtain ⟨e1, e2⟩ := lead h1 (h2.trans cg)
    rw [e1] at h3
    rw [e2] at h2
    exact ⟨cp, by rw [h2, cg]; exact ai, mates', fun h hh => hue h fun h' => (h3 h (ne_i hh) (fol hh) (h'.trans cg.symm)).not_gt (N2 hg hh), ri⟩
  -- `i` and its half are on the row of `a`: then `i` gets a last signal
  have z1 : z.1 = (x i).1 := by
    rcases SevenLastCaseOne.look_exact tm ho (fol hi) hT home with h | ⟨-, -, -, -, -, -, -, h, -⟩
    · rw [h]
    · exact h
  rcases SevenLastFalls.look_read tm ho (fol hi) hT home with h | ⟨a', X', V', b, s, -, -, hz2, -, hs⟩
  · exact absurd h hz
  obtain ⟨g, hg, h, hh, gh⟩ : ∃ g ∈ (halfOf x β).erase i, ∃ h ∈ (halfOf x β).erase i, g ≠ h := by
    have h1 := SevenLateSignals.half_three tm ho n8 hp.1
    have h2 := Finset.pred_card_le_card_erase (s := halfOf x β) (a := i)
    exact Finset.one_lt_card.1 (by omega)
  obtain ⟨gi, hg⟩ := Finset.mem_erase.1 hg
  obtain ⟨hi', hh⟩ := Finset.mem_erase.1 hh
  have cg := mates g hg gi
  have ch := mates h hh hi'
  have yg := all g hg gi
  have yh := all h hh hi'
  have same : gap col x X' g = gap col x X' h := by
    unfold gap rowOf row at yg yh ⊢
    rw [cg] at yg ⊢; rw [ch] at yh ⊢
    linarith
  have g0 : gap col x X' g = 0 := by
    by_contra h0
    obtain ⟨γ₁, o₁, a1, a2, -, a3, -⟩ := (V'.others g gi (fol hg)).2 h0
    obtain ⟨γ₂, o₂, b1, b2, -, b3, -⟩ := (V'.others h hi' (fol hh)).2 (by rw [← same]; exact h0)
    rw [(lead a1 (a2.trans cg)).1] at a3
    rw [(lead b1 (b2.trans ch)).1] at b3
    have eq := le_antisymm (a3 h hi' (fol hh) (ch.trans cg.symm)) (b3 g gi (fol hg) (cg.trans ch.symm))
    have col1 : (x g).1 = (x h).1 := by
      rcases abs_eq_abs.1 eq with h1 | h1
      · linarith
      · exfalso
        have n1 : (x g).1 * β' < 0 := not_le.1 (no' hg)
        have n2 : (x h).1 * β' < 0 := not_le.1 (no' hh)
        have h1 : (x g).1 + (x h).1 = 2 * β' := by linarith
        have h2 : ((x g).1 + (x h).1) * β' = 2 * β' * β' := by rw [h1]
        nlinarith [mul_self_nonneg β']
    exact gh ((SevenLooseCut.fan_of tm ho (by omega) hp.1 (SevenRowGroups.ne_zero tm.n5 ho hp.1)).key g hg h hh (by show |(x g).1 - β| = |(x h).1 - β|; rw [col1]))
  have eX : X' = X := by
    unfold gap rowOf row at yg g0
    linarith
  have ea : a' = a := by
    have h1 := abs_le.1 V'.own.1
    rw [eX] at h1
    unfold row at h1 own0
    exact SevenLastFalls.rk_close V'.mem V.mem (abs_lt.2 ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩)
  rw [ea, eX] at hz2
  rw [ea] at hs
  refine key (hs fun s0 => hz (Prod.ext z1 ?_))
  rw [hz2, s0, add_zero, show row X (rk (palette col) a) - (x i).2 = 0 by linarith, mul_zero, add_zero]

end view

/-! ## 2. The old targets of a half -/

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeInRest (Past)
open SevenLastHomeInPerchThree (Shallow)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInSnare (CanFit)
open SevenLastHomeInFitLoose (FitLooseHues FitLooseLeft FitLooseNoose)
open SevenLastHomeOutDropped (OutMet fallEpochs met_of_called)
open SevenLastJoined (Stop Astray)
open SevenLastBareAstray (BareOut BareIn BareHome BareClose)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n} {s s₀ t T T₁ N J : ℕ} {H X : ℝ}

/-- **No old target far under a row in the half of `β`**: a follower that is not the closest one to `β` has its target at its row for `X` or higher.  A condition on the targets at one time. -/
def BareCloseJoinAims (r : SepERun (axesAt δ) program w.1 w.junk) (α c β X : ℝ) (t : ℕ) : Prop :=
  ∀ f ∈ halfOf (plc r α c t) β, ∀ g ∈ halfOf (plc r α c t) β, |(plc r α c t g).1 - β| < |(plc r α c t f).1 - β| → rowOf w.1.col X f ≤ (tgt r α c t f).2

/-- **A follower `f` of the last colour, not the closest one of its half, has no old target under its row for `X`** at the first last step, if neither `f` nor a nearer follower `g` is under its row: at the last call of `f`, for a level `Z`, `g` was
on its row for `Z`, and `g` only sinks, so `Z` is at least `X`.  Any colours. -/
theorem bareCloseJoin_aim (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hf : f ∈ halfOf (plc r α c t) b') (hg : g ∈ halfOf (plc r α c t) b') (nr : |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'|)
    (top : (palette w.1.col).card ≤ rk (palette w.1.col) (w.1.col f)) (lf : rowOf w.1.col X f ≤ (plc r α c t f).2) (lg : rowOf w.1.col X g ≤ (plc r α c t g).2) : rowOf w.1.col X f ≤ (tgt r α c t f).2 := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases le_or_gt (plc r α c t f).2 (tgt r α c t f).2 with h | pend
  · exact lf.trans h
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex (P.team D le_rfl P.le) (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  have tm := P.team D P.le le_rfl
  have cf := D.column s₀ (inner_of tm (mem_half.1 hf).1)
  have cg := D.column s₀ (inner_of tm (mem_half.1 hg).1)
  have hf₀ : f ∈ halfOf (plc r α c s₀) b' := mem_half.2 (by rw [cf]; exact mem_half.1 hf)
  have hg₀ : g ∈ halfOf (plc r α c s₀) b' := mem_half.2 (by rw [cg]; exact mem_half.1 hg)
  obtain ⟨u, u1, u2, ⟨Z, k, -, k2, -, -, -, near, -, low⟩, -⟩ := F.last hf₀ P.le le_rfl pend
  have h1 : (plc r α c u g).2 = Z - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) := near g hg₀ (by show |(plc r α c s₀ g).1 - b'| < |(plc r α c s₀ f).1 - b'|; rw [cf, cg]; exact nr)
  have h2 : (plc r α c t g).2 ≤ (plc r α c u g).2 := F.anti hg₀ u1 u2.le le_rfl
  have low : Z - ((k : ℝ) + 1 / 2) ≤ (tgt r α c t f).2 := low
  have k3 : (k : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast k2.trans top
  unfold rowOf row at lg ⊢
  linarith

/-! ## 3. The smaller residual with the target of `l'` strictly inside -/

/-- **What is left of `FitLooseNoose`, two colours: a condition on the state at `t`.**  In case (1) the other followers are exactly on their rows, or the colours are fixed and the half of `l` has no old target far under a row; in case (2) the
colours are fixed and the half of `l'` has no such target.  `FitLooseNoose` allows in case (2) a state at a later time; this is gone. -/
def BareCloseJoinNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLooseLeft r α c b l i X t ∧
        ((∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → gap w.1.col (plc r α c t) X k = 0) ∨
          (BareCloseJoinHues (plc r α c t) w.1.col b' b l' l i ∧ BareCloseJoinAims r α c b X t))) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        BareCloseJoinHues (plc r α c t) w.1.col b b' l l' i ∧ BareCloseJoinAims r α c b' X t))

/-- With `BareCloseJoinAims` for the half of `b'`, some follower beside `j` has no target far under its row: `Shallow`. -/
theorem bareCloseJoin_shallow (tm : Team (plc r α c t) w.1.col e) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : BareCloseJoinAims r α c b' X t) (j : Fin w.1.n) : Shallow r α c b' j X t := by
  have hb := (D.lead' t).1
  obtain ⟨f, hf, g, hg, fg⟩ : ∃ f ∈ (halfOf (plc r α c t) b').erase j, ∃ g ∈ (halfOf (plc r α c t) b').erase j, f ≠ g := by
    have h1 := SevenLateSignals.half_three tm D.even n8 hb
    have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := j)
    exact Finset.one_lt_card.1 (by omega)
  obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
  obtain ⟨gj, hg⟩ := Finset.mem_erase.1 hg
  rcases lt_trichotomy |(plc r α c t f).1 - b'| |(plc r α c t g).1 - b'| with h | h | h
  · exact ⟨g, hg, gj, by linarith [A g hg f hf h]⟩
  · exact absurd ((SevenLooseCut.fan_of tm D.even (by omega) hb D.b0').key f hf g hg h) fg
  · exact ⟨f, hf, fj, by linarith [A f hf g hg h]⟩

/-- **It is contained in `FitLooseNoose`**, at the same time. -/
theorem BareCloseJoinNoose.noose (h : BareCloseJoinNoose r α c b b' l l' X t) (tm : Team (plc r α c t) w.1.col e) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : FitLooseNoose r α c b b' l l' X t := by
  obtain ⟨hue, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h⟩ := h
  refine ⟨hue, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .inl ?_⟩⟩
  rw [h8]
  exact bareCloseJoin_shallow tm D n8 h.2.2.2.2.2 j

/-- **At the first last step of an open run `FitLooseNoose` is `BareCloseJoinNoose`**, two colours, even `n ≥ 8`: what it takes out cannot occur. -/
theorem bareCloseJoin_noose (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : FitLooseNoose r α c b b' l l' X t) : BareCloseJoinNoose r α c b b' l l' X t := by
  have D := O.duo
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have tm := P.team D P.le le_rfl
  have homes := SevenLastHomeStrip.homes D home home'
  have inn : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Inner w.1.n (plc r α c t k).1 := fun hk => inner_of tm (mem_half.1 hk).1
  have ge : ∀ {k}, rowOf w.1.col X k ≤ (plc r α c t k).2 → 0 ≤ gap w.1.col (plc r α c t) X k := fun h => sub_nonneg.2 h
  have apart : ∀ {i k}, i ∈ halfOf (plc r α c t) b → k ∈ halfOf (plc r α c t) b' → i ≠ k := fun hi hk h => by
    subst h
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hi).1) (mem_half.1 hi).2 (mem_half.1 hk).2)
  obtain ⟨hue, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h⟩ := h
  have hT := (D.look h1.2.1).2.2
  refine ⟨hue, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h.imp (fun ⟨ij, Q, C, F⟩ => ⟨ij, Q, C, F, ?_⟩) fun ⟨hi, Q, z, lev, _⟩ => ⟨hi, Q, z, lev, ?_⟩⟩
  · refine or_iff_not_imp_left.2 fun no => ?_
    push Not at no
    obtain ⟨k, ik, hk, k0⟩ := no
    have hi : i ∈ halfOf (plc r α c t) b' := by rw [ij]; exact hj
    have hk' : k ∈ halfOf (plc r α c t) b := by
      refine mem_half.2 ⟨hk.foll, (SevenLastCaseOne.half_own D _).resolve_right fun h => k0 ?_⟩
      have := oth k (mem_half.2 ⟨hk.foll, h⟩) (by rw [← ij]; exact ik.symm)
      rwa [h8] at this
    have S := bareCloseJoin_pin tm D.even n8 (D.lead' t) (D.lead t) D.ne.symm (fun γ o h => (D.third h).symm) homes card hT h1.2.2 hi V h7 hk' (lt_of_le_of_ne (ge (Q.2 k ik hk).1) (Ne.symm k0))
    refine ⟨S, fun f hf g hg nr => ?_⟩
    exact bareCloseJoin_aim P.symm O.symm n8 hH.symm hN hE hf hg nr (by rw [S.half f hf, S.top, card]) (Q.2 f (apart hf hi).symm (inn hf)).1 (Q.2 g (apart hg hi).symm (inn hg)).1
  · have S := bareCloseJoin_pin tm D.even n8 (D.lead t) (D.lead' t) D.ne (fun γ o h => D.third h) homes card hT h1.2.2 hi V h7 hj (by rw [← h8]; exact up)
    refine ⟨S, fun f hf g hg nr => ?_⟩
    exact bareCloseJoin_aim P O n8 hH hN hE hf hg nr (by rw [S.half f hf, S.top, card]) (Q.2 f (apart hi hf) (inn hf)).1 (Q.2 g (apart hi hg) (inn hg)).1

/-! ## 4. The joined residuals -/

/-- **`BareOut` joined with the later reductions of `OutCalled`**: `BareOut` up to `T₁`, and `OutMet` up to the later time `T`; the false signal of `SevenLastHomeOutBack` is gone. -/
def BareCloseJoinOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T₁ T : ℕ) : Prop :=
  BareOut r α c b b' l l' X t T₁ ∧ OutMet r α c b b' l l' X t T

/-- **`BareIn` joined with the later reductions of `Stray`**: a condition on the state at `t`. -/
def BareCloseJoinIn (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  BareIn r α c b b' l l' X t ∧ BareCloseJoinNoose r α c b b' l l' X t

/-- **`BareOut` leads in time to the end of the start, or it is `BareCloseJoinOut`**, even `n ≥ 8`. -/
theorem bareCloseJoin_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : BareOut r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (fallEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : (∃ v ≤ T, Over r α c v) ∨ BareCloseJoinOut r α c b b' l l' X t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  exact .inr ⟨h, met_of_called ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ h.1 hE⟩

/-- **`BareIn` leads in time to the end of the start, or it is `BareCloseJoinIn`**, two colours. -/
theorem bareCloseJoin_in (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (hE' : r.EpochsBetween (1 + (1 + (1 + (N + 2)))) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : BareIn r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseJoinIn r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs lostEpochs; omega)
  have L := h.old.old.old
  have k1 := (SevenLastHomeInStray.over_or_drift D n8 hF hH hN hJ K st first E1 E3 home home' L.inw h.crest h.stray).resolve_left hO
  have k2 := (SevenLastHomeInDrift.over_or_lure D n8 hF hH hN hJ K st first E1 E3 home home' L.inw k1).resolve_left hO
  have k3 := (SevenLastHomeInLure.over_or_snare D n8 hF hH hN hJ K st first E1 E3 home home' k2).resolve_left hO
  have k4 := (SevenLastHomeInSnare.over_or_noose D n8 hF hH hN hJ K st first E1 E3 home home' k3).resolve_left hO
  have k5 := (SevenLastHomeInFit.over_or_fitNoose D n8 hF hH hN hE' home' k4).resolve_left hO
  have k6 := (SevenLastHomeInFitLoose.over_or_fitLooseNoose D n8 hF hH hN hJ K st first E1 E3 home home' L.inw L.aim k5).resolve_left hO
  exact .inr ⟨h, bareCloseJoin_noose O n8 hH hN card K st first E1 home home' k6⟩

/-- `BareHome` with the two joined residuals. -/
def BareCloseJoinHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (BareCloseJoinOut r α c b b' l l' X t T₁ T ∨ BareCloseJoinIn r α c b b' l l' X t)

/-- It is part of `BareHome`. -/
theorem BareCloseJoinHome.home (h : BareCloseJoinHome r α c b b' l l' t T₁ T) : BareHome r α c b b' l l' t T₁ := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp And.left And.left⟩

/-- For `n ≥ 10` only `BareCloseJoinOut` is left in it. -/
theorem BareCloseJoinHome.out (h : BareCloseJoinHome r α c b b' l l' t T₁ T) (n10 : 10 ≤ w.1.n) : ∃ X, Reads r α c t X ∧ BareCloseJoinOut r α c b b' l l' X t T₁ T := by
  obtain ⟨X, R, h | h⟩ := h
  · exact ⟨X, R, h⟩
  · have := h.1.eight
    omega

/-- **The residual of this file**: `BareClose` with `BareCloseJoinHome` in place of `BareHome`. -/
def BareCloseJoin (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T₁ T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T₁ ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ (BareCloseJoinHome r α c b b' l l' t T₁ T ∨ BareCloseJoinHome r α c b' b l' l t T₁ T)

/-- **It is contained in `BareClose`.** -/
theorem BareCloseJoin.close (h : BareCloseJoin r α c b b' l l' s T₁ T) : BareClose r α c b b' l l' s T₁ := by
  obtain ⟨s₀, t, tT, S, A, h⟩ := h
  exact ⟨s₀, t, tT, S, A, h.imp BareCloseJoinHome.home BareCloseJoinHome.home⟩

/-- The epochs of `over_or_bareCloseJoin`. -/
def bareCloseJoinEpochs (J N S : ℕ) : ℕ := crestEpochs J N S + (1 + (1 + (1 + (N + 2)))) + fallEpochs J N S

/-- One leader. -/
theorem bareCloseJoin_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (tT : t ≤ T₁) (hE : r.EpochsBetween (bareCloseJoinEpochs J N (SevenStartEnds.size δ w.1)) T₁ T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : BareHome r α c b b' l l' t T₁) : (∃ v ≤ T, Over r α c v) ∨ BareCloseJoinHome r α c b b' l l' t T₁ T := by
  unfold bareCloseJoinEpochs at hE
  have E := epochs_earlier tT hE
  obtain ⟨X, R, h | h⟩ := h
  · exact (bareCloseJoin_out D n8 hF hH hN hJ h (epochs_fewer hE (by omega))).imp id fun h => ⟨X, R, .inl h⟩
  · exact (bareCloseJoin_in D n8 hF hH hN hJ card K st first (epochs_fewer E (by omega)) (epochs_fewer E (by omega)) home home' h).imp id fun h => ⟨X, R, .inr h⟩

/-- **`BareClose` leads in time to the end of the start, or it is `BareCloseJoin`**, two colours, even `n ≥ 8`. -/
theorem over_or_bareCloseJoin (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (h : BareClose r α c b b' l l' s T₁) (hE : r.EpochsBetween (bareCloseJoinEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : (∃ v ≤ T, Over r α c v) ∨ BareCloseJoin r α c b b' l l' s T₁ T := by
  obtain ⟨s₀, t, tT, S, A, h⟩ := h
  have K : RestRooted r α c b b' l l' s₀ := ⟨s₀, le_rfl, S.begins, S.rest, fun v h1 h2 => absurd h2 (not_lt.2 h1)⟩
  have st := S.root.trans S.late
  have home := A.home _ _ (D.lead t)
  have home' := A.home _ _ (D.lead' t)
  rcases h with h | h
  · exact (bareCloseJoin_home D n8 hF hH hN hJ card K st S.first tT hE home home' h).imp id fun h => ⟨s₀, t, tT, S, A, .inl h⟩
  · exact (bareCloseJoin_home D.symm n8 hF hH.symm hN hJ card (SevenLastHomeInside.rooted_symm K) st S.first tT hE home' home h).imp id fun h => ⟨s₀, t, tT, S, A, .inr h⟩

end SevenLastBareCloseJoin
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
