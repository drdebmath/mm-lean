module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInShallow

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Clear` with one far old target at `Perch` is over in time

Hub task 7936, after 7918 (`SevenLastHomeInShallow.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `Stalled`: case (c) needs no separate branch. The cases left are failure of `Clear` and `Clear` with `Close`.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside.  `j` is the farthest follower of the half of `l'`; the others of this half are its *companions*.
A *mark* (`SevenLastHomeInFallen.Mark`) is a follower `0` to `1/4` above its row for `X`, with its target, that the leader of its own half cannot call down.  `Clear` (`SevenLastHomeInShallow`) says that there are two marks of different colours, one in the half of `l`, the other one there too or `j`.
`Stalled` was: (a) `Clear` fails; or (b) every companion has its target at most `7/12` under its row; or (c) `l` looks at `t`, has not the colour of `j`, and may call a companion of its own colour across, whose target is at most `7/12` under its row.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`lost_ends`**: `Perch` at `t`, `Clear`, and **one** follower `g` of either half with a far old target: the start is over in time.  *Far* means more than `1/4` under its row; or under its row at all, if another follower of its colour is nearer to the base of its half (`Cover`).  Nothing is asked of the other companions, nor of `l`.
* **`Stuck`**, what is left of `Stalled`, is a condition on the state at `t`: `Clear` fails, or no old target is far (`Close`).  `Stuck.stalled`: it is part of `Stalled`.
* **Case (c)** can still occur in `Stuck` if (a) holds or if the state satisfies `Close`.
* **`Lost.not_over`**: a `Lost` state with Duo and Home is not over at `t`. The reduction from `Perch` outside `Stuck` to `Lost` uses the open-run hypothesis of `lost_of_perch`. No reachability witness is claimed.
* `close_rest` says what `Close` means at `t`: every covered follower but `j` stands on its row, with its target.
* **`over_or_homePerchStuck`** puts it into the residual of case B.  `HomePerchStuck.stalled`: the new residual is part of the old one.  `Perch` is **not** removed.

## Why

* **Nobody reads a level above `X`, whoever is called across** (`Flat.level`).  Under a higher level each follower not above its row calls the leader of its half, as the closest one of its colour, so two such followers in one half, beside the one that looks, exclude it.  If this fails, the one that looks is in the half of `l`, and a companion `f` has been called across by `l`.
  Then `f` is the closest follower of the colour of `l` to the base of `l`, and so no follower of the half of `l` can call `l`.  In 7918 the companion `f` had to stay under its row, and (c) kept apart that `l` calls it.
* **No level under `X` fits, but for the marks** (`level_top`).  In a service the mark `q` of the half of `l` is not called, as `l` is not inside; in a final phase the two marks are not both off their rows, as their colours differ.  7918 had only `X - 1/3` and `X - 1/4` here, and so `7/12` for a far target.
* So a follower `g` more than `1/4` under its row fits no view (`lost_shut`).  Neither does a covered one under its row at all: it could only be a caller of the leader of its own half, and the follower that covers it is nearer.  When `g` looks itself it stays that low (`lost_look`).
* When `g` has arrived, `l'` has no good view any more, and each follower beside the marks, `g` and the one that covers it stays where it is (`Lost.still`).  A leader that is blind for ever beside a follower at rest ends the start (`SevenLastHomeAlone.blind_over`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`;
*Blind time* is `hE'` with `1 + (1 + restEpochs J N)` epochs, *Short time* with `1 + restEpochs J N`.  *Team* is `tm : Team` with `ho` (`n` even) where `D` is not given.  *In* is `out` (no leader is outside).  *Shown* is `hc`, `cf` (the view shows present colours, and each follower but the one that looks with its own), *Fits* is `hS` (a service or a final phase under `Ξ` fits the view).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchStuck`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs` | PROVED: over in time, or `HomePerchStuck` for one of the two leaders |
| `over_or_stuck` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, `h : HomePerchStalled` | PROVED: over in time, or `HomePerchStuck` |
| `HomePerchStuck.stalled`; `Stuck.stalled` | Duo, Home, `h` (the state) | PROVED: `HomePerchStalled`; `Stalled` |
| **`over_or_perchStuck`** | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch` | PROVED: over in time, or `PerchStuck` |
| **`lost_ends`** | Open, `8 ≤ n`, Bounds, Rooted, Exit, Short time, Home, Inside, `h : Perch`, `st'` (not `Stuck`) | PROVED: impossible, so the start is over by `T` |
| `lost_of_perch` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Inside, `h : Perch`, `st'` (not `Stuck`) | PROVED: `Lost` at `t`, and a follower beside the four |
| **`Lost.not_over`** | Duo, `S : Lost`, Home | PROVED, one state: not `Over` |
| `close_rest` | Open, `8 ≤ n`, Bounds', Rooted, Exit, `h : Perch`, `cl : Close`, `hg`, `gj` (`g ≠ j` is a follower), `C : Cover` | PROVED, the state at `t` |
| `perch_places` | Open, `8 ≤ n`, Bounds', Rooted, Exit, `h : Perch` | PROVED, the state at `t` |
| **`Lost.ends`** | Open, `8 ≤ n`, Bounds, `S : Lost`, `hf`, `fp`, `fq`, `fg`, `fk` (`f` is a follower beside `p`, `q`, `g`, `k`), Short time | PROVED: impossible, so the start is over by `T` |
| `Lost.still` | Open, `ht`, `S : Lost`, `L` (`g` is under its bar) | PROVED, one look of `l'` or of a follower beside the four |
| **`Lost.next`** | Open, `8 ≤ n`, `ht`, `S : Lost` | PROVED, one event: the state again, and `g` stays under its bar; or `l'` is outside (`Off`) |
| `Lost.top` | Duo, `S : Lost`, In, `pi`, `qi` (the marks do not look), Shown, Fits | PROVED, one view: `X ≤ Ξ + v` |
| `Lost.pair`, `Lost.no_home`, `Lost.apart` | `S : Lost` | PROVED, one state |
| `in_team`; `in_home` | Duo, In; for the second also `h1`, `h2` (both leaders `Held`) | PROVED, one state |
| `bar_at` | Duo, `hg` (`g` is a follower), `B : Bar` | PROVED: it does not change |
| **`Flat.next`** | Duo, `8 ≤ n`, `S : Flat`, `rd` (`Sees` for each follower that looks) | PROVED, one event of the followers |
| `Flat.read` | Duo, `8 ≤ n`, `S : Flat`, `hi`, `hl` (a follower looks), `R : Sees` | PROVED, one look |
| **`Flat.level`** | Duo, `tm`, `8 ≤ n`, `S : Flat`, `V : Views` at the level `Y` | PROVED, one view: `Y ≤ X` |
| `Flat.mate` | Duo, `tm`, `8 ≤ n`, `S : Flat` | PROVED, one state |
| `most_sit` | Duo, `tm`, `hb` (a base), `hA` (each of the set sits or is `Nearest` for one leader) | PROVED, one state |
| `caller` | `tm`, `V : Views` at `Y`, `hY : X < Y`, `hb`, `gi`, `hg`, `og`, `lg` (another follower of the half of `β`, not above its row for `X`) | PROVED, one view |
| `mark_look` | Team, `8 ≤ n`, `hW`, `hH` (no waiting line, no home line), `home` (every leader is on its base column), `M : Pair` (two marks), `F : Firm`, `ceil` (all followers at `X - 1` or lower), `hY` (no level read is above `X`), `hT` (a look) | PROVED, one look |
| `lost_look` | `R : Reading`, `hY` (each level it can read is at least `X`), `B : Bar`, `lg` (`g` is under its bar) | PROVED, one look |
| **`lost_shut`** | `hX : X ≤ Ξ + v`, `cf`, `gi` (`g` does not look), `hg`, `B : Bar`, `ki` (nor does `k`, if `d = 0`), `lg` | PROVED, one view: it does not fit |
| **`level_top`** | Team, `hl`, `held` (`l` is not strictly inside), `M : Pair`, `oq` (`q` is in the half of `l`), `pi`, `qi`, Shown, `up` (all leaders on their base columns, or one at `X - 1/3` or higher), Fits | PROVED, one view: `X ≤ Ξ + v` |
| `Bar.range` | `h : Bar` | PROVED: numbers |
| `Cover`, `Bar`, `Flat`, `Sees`, `Lost`, `Close`, `Stuck`, `PerchStuck`, `InPerchStuck`, `HomePerchStuck` | | DEFINED |

No computation and no simulation was made for this file.  `mark_look` repeats the proof of `SevenLastHomeInFallen.look_mark` with a weaker hypothesis.

## Not covered here

* **`Stuck`**: not shown to end, nor to be impossible, and no run that is never over is given.  Its two cases are open:
  * *(a) `Clear` fails*: there are no two marks off the companions.  Nothing is proved here for it.
  * *what is left of (b): `Clear` and `Close`*: every old target, in either half, is at most `1/4` under its row, and a follower that is under its row, or will be, is the closest one of its colour to the base of its half.  By hand only: nobody need be blind here, `l'` may call `j` from inside and come home again, so another argument is needed, one that follows a service or a final phase under `X`.
* **`AllOld`, and whether an admitted run reaches `Perch`, `Shallow` or `Stuck`**: not treated.  No such run is given in Lean, so it is also not shown that `lost_ends` speaks of a run that exists.
* **`Slump` without two marks** (the second case of `PerchMarks`): not treated, kept as it is.
* **A foreign colour is read** (`Foreign`): not treated, kept as it is in `InPerchMany`.
* **The target of `l'` outside** (`OutRest`): not treated, kept in `HomePerchStuck` as it is.
* **A leader off its base column at `t`** (with `Drift`); case C; **`n = 6`**; odd teams; case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeInStalled

/-! ## 1. One view -/

section view

open SevenOver (HomeX WaitX)
open SevenMixed (Turn)
open SevenLastFalls (Views)
open SevenLastBadInside (Shown svc_foll rank_ge)
open SevenLastHomeInTop (off_shown)
open SevenLastHomeInPerchThree (lead_le same_level)
open SevenLastHomeInFallen (Band Firm Pair level_two)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {g i k l p q : Fin n} {b d β v X Y Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- **`k` covers `g`**: it has the colour of `g` and is nearer to the base of the half of `g`.  So `g` can never call the leader of its own half, whatever colour this leader is taken to have. -/
def Cover (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (g k : Fin n) : Prop :=
  Inner n (x k).1 ∧ col k = col g ∧ ∀ β, Base n β → Own β (x g).1 → |(x k).1 - β| < |(x g).1 - β|

/-- How far under its row the follower `g` is lost: more than `d = 1/4`; or at all (`d = 0`), if `k` covers it. -/
def Bar (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (g k : Fin n) (d : ℝ) : Prop := d = 1 / 4 ∨ (d = 0 ∧ Cover x col g k)

theorem Bar.range (h : Bar x col g k d) : 0 ≤ d ∧ d ≤ 1 / 4 := by
  rcases h with h | ⟨h, -⟩ <;> constructor <;> linarith

/-- **Two marks `p`, `q` that do not look, `q` in the half of `l`, and `l` not strictly inside: each level that fits the view is at least `X`**, if all leaders are on their base columns or some leader is at `X - 1/3` or higher. -/
theorem level_top (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (held : 0 ≤ offs b (x l).1) (M : Pair x col X p q) (oq : Own b (x q).1) (pi : p ≠ i) (qi : q ≠ i)
    (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f) (up : (∀ β P, Leads x β P → (x P).1 = β) ∨ ∃ β P, Leads x β P ∧ X - 1 / 3 ≤ (x P).2)
    (hS : InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) : X ≤ Ξ + v := by
  obtain ⟨p1, p2⟩ := M.bp
  obtain ⟨q1, q2⟩ := M.bq
  rcases hS with hI | hI
  · rcases up with home | ⟨β, P, hP, hi⟩
    · exact (level_two tm ho home M hc cf).1 hI
    rcases svc_foll (cf q qi M.fq) M.fq hI with h | h | ⟨β', P', hP', op, h, -⟩
    · have h1 := lead_le tm ho hP hc (.inl hI)
      have h2 := rank_ge col q
      unfold rowOf row at q2; linarith
    · unfold rowOf row at h q1; linarith
    · exfalso
      obtain rfl := own_unique hl.1 hP'.1 (tm.onCol M.fq) oq op
      obtain rfl := tm.lead_one hl hP'
      have h : x l = sig n (palette col).card b (Ξ + v) (x q).1 (rk (palette col) (col q)) := h
      have h1 := (SevenRowGroups.sig_point (Ξ := Ξ + v) tm.n5 ho hl.1 (tm.onCol M.fq) oq M.fq (rk_pos (mem_palette col q)) (rk_le _ _)).1
      rw [← h] at h1
      exact absurd held (not_le.2 h1)
  · by_contra hX
    have hX := not_le.1 hX
    have h := ((hI.1 _ (Shown.mem p) M.fp).2 (by rw [off_shown (cf p pi M.fp)]; unfold gap; unfold rowOf row at p1 ⊢; intro h; linarith)).1 _ (Shown.mem q) M.fq
      (by rw [off_shown (cf q qi M.fq)]; unfold gap; unfold rowOf row at q1 ⊢; intro h; linarith)
    have h : c q = c p := h
    rw [cf p pi M.fp, cf q qi M.fq] at h
    exact M.ne h.symm

/-- **A lost follower fits no level from `X` on**, in the view of any other robot. -/
theorem lost_shut (hX : X ≤ Ξ + v) (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f) (gi : g ≠ i) (hg : Foll n (x g).1) (B : Bar x col g k d) (ki : d = 0 → k ≠ i) (lg : (x g).2 < rowOf col X g - d) :
    ¬ (InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) := by
  have d0 := B.range.1
  have r1 := rank_ge col g
  unfold rowOf row at lg
  rintro (hI | hI)
  · rcases svc_foll (cf g gi hg) hg hI with h | h | ⟨-, -, -, -, -, h, -⟩
    · linarith
    · unfold rowOf row at h; linarith
    · unfold rowOf row at h; linarith
  · obtain ⟨h1, h2⟩ := hI.1 _ (Shown.mem g) hg
    rw [off_shown (cf g gi hg)] at h1 h2
    have neg : gap col x (Ξ + v) g < -d := by unfold gap rowOf row; linarith
    rcases B with rfl | ⟨rfl, C1, C2, C3⟩
    · linarith [(abs_le.1 h1).1]
    · obtain ⟨-, ⟨β, -, -, -, -, hb, cl, hs⟩, -⟩ := h2 (by linarith)
      rw [off_shown (cf g gi hg)] at hs
      rcases hs with ⟨-, ow⟩ | ⟨h, -⟩
      · have h3 := cl _ (Shown.mem k) C1.foll (by show c k = c g; rw [cf k (ki rfl) C1.foll, cf g gi hg, C2])
        exact absurd (C3 β hb ow) (not_lt.2 h3)
      · linarith

/-- **A lost follower stays lost when it looks** and reads the level `X`. -/
theorem lost_look (R : SevenLastHomeInMarks.Reading x col g X z) (hY : ∀ a Y, Views col x g a Y → X ≤ Y) (B : Bar x col g k d) (lg : (x g).2 < rowOf col X g - d) : z.2 < rowOf col X g - d := by
  obtain ⟨d0, d1⟩ := B.range
  obtain ⟨a, Y, γ, s, V, ⟨-, y2⟩, ⟨g0, g1⟩, ez, s4, -⟩ := R
  obtain rfl := le_antisymm y2 (hY a Y V)
  have own := (abs_le.1 V.own.1).1
  rcases lt_trichotomy (rk (palette col) (col g)) (rk (palette col) a) with hr | hr | hr
  · have hr : (rk (palette col) (col g) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hr
    have u : row Y (rk (palette col) a) + s ≤ max (x g).2 (rowOf col Y g - 3 / 4) := le_trans (by unfold rowOf row; linarith) (le_max_right _ _)
    rw [ez]; exact (SevenLastHomeInMarks.Reading.mix g0 g1 (le_max_left _ _) u).trans_lt (max_lt lg (by linarith))
  · exfalso
    obtain rfl := rk_eq_of_mem (mem_palette col g) V.mem hr
    have lg' : (x g).2 - row Y (rk (palette col) (col g)) < -d := by unfold rowOf at lg; linarith
    rcases B with rfl | ⟨rfl, C1, C2, C3⟩
    · linarith
    · obtain ⟨β, P, hP, -, hw, cl⟩ := V.own.2 (by linarith)
      rcases hw with ⟨-, hw⟩ | ⟨hw, -⟩
      · have h3 := C3 β hP.1 hw
        exact absurd (cl k (fun h => by rw [h] at h3; exact lt_irrefl _ h3) C1.foll C2) (not_le.2 h3)
      · linarith
  · have hr : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col g) := by exact_mod_cast hr
    exfalso
    unfold row at own
    unfold rowOf row at lg
    linarith

/-- **One look of a mark `p`**, as `SevenLastHomeInFallen.look_mark`, with the bound `hY` for the level in place of two followers under their rows. -/
theorem mark_look (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (M : Pair x col X p q) (F : Firm x col p) (ceil : ∀ k, Foll n (x k).1 → (x k).2 ≤ X - 1) (hY : ∀ a Y, Views col x p a Y → Y ≤ X) (hT : Turn col x p ρ z) : Band col X p z.2 := by
  rcases SevenLastDown.look_why tm ho M.fp hT home with rfl | ⟨a, Y, V, γ, s, g0, g1, ez, hs⟩
  · exact M.bp
  rcases SevenLastBadInside.gate tm hW hH M.fp hT with rfl | ⟨c, hc, cf, Ξ, hS⟩
  · exact M.bp
  have qp : q ≠ p := fun h => M.ne (by rw [h])
  obtain ⟨p1, p2⟩ := M.bp
  obtain ⟨q1, q2⟩ := M.bq
  have y2 := hY a Y V
  have y1 : X - 1 / 4 ≤ Y := by
    have := (abs_le.1 (V.others q qp M.fq).1).2
    unfold gap rowOf row at this
    unfold rowOf row at q1
    linarith
  have own : ∀ {a}, a ∈ palette col → |(x p).2 - row Y (rk (palette col) a)| ≤ 1 / 4 → a = col p := fun {a} ha h => by
    obtain ⟨h3, h4⟩ := abs_le.1 h
    unfold rowOf row at p1 p2
    unfold row at h3 h4
    refine rk_eq_of_mem ha (mem_palette col p) ?_
    have u1 : (rk (palette col) a : ℝ) < rk (palette col) (col p) + 1 := by linarith
    have u2 : (rk (palette col) (col p) : ℝ) < rk (palette col) a + 1 := by linarith
    have u1 : rk (palette col) a < rk (palette col) (col p) + 1 := by exact_mod_cast u1
    have u2 : rk (palette col) (col p) < rk (palette col) a + 1 := by exact_mod_cast u2
    omega
  have ea := own V.mem V.own.1
  have hX : X ≤ Y := by
    by_contra hX
    have hX := not_le.1 hX
    have e1 := same_level tm ho n8 home V hc cf hS fun k hk => by
      have h1 := (level_two (v := (x p).2) (Ξ := Ξ) tm ho home M hc cf)
      have h2 : X - 1 / 4 ≤ Ξ + (x p).2 := hS.elim (fun h => by linarith [h1.1 h]) h1.2
      linarith [ceil k hk]
    rcases hS with hS | hS
    · linarith [(level_two (v := (x p).2) (Ξ := Ξ) tm ho home M hc cf).1 hS]
    have o1 : ∀ k, off (palette col) Ξ (((x k).1, (x k).2 - (x p).2), c k) = (x k).2 - row Y (rk (palette col) (c k)) := fun k => by
      unfold off row; rw [e1]; show (x k).2 - _ - _ = _; ring
    obtain ⟨h1, h2⟩ := hS.1 _ (Shown.mem p) M.fp
    rw [o1] at h1 h2
    have ec := own (hc p) h1
    have h3 := (h2 (by rw [ec]; unfold row; unfold rowOf row at p1; intro h; linarith)).1 _ (Shown.mem q) M.fq
      (by rw [o1, cf q qp M.fq]; unfold row; unfold rowOf row at q1; intro h; linarith)
    have h3 : c q = c p := h3
    rw [ec, cf q qp M.fq] at h3
    exact M.ne h3.symm
  obtain rfl := le_antisymm y2 hX
  rw [ea] at ez hs
  have s0 : 0 ≤ s ∧ s ≤ 1 / 4 := by
    rcases hs with ⟨-, ⟨β, P, hP, hPc, hw, -, cl⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨k, k1, k2, k3⟩ := F β P hP hPc hw
      exact absurd (cl k (fun h => by rw [h] at k3; exact lt_irrefl _ k3) k1.foll k2) (not_le.2 k3)
    · constructor <;> linarith
    · constructor <;> linarith
  have ez : z.2 = (x p).2 + γ * (rowOf col Y p + s - (x p).2) := ez
  constructor
  · rw [ez]; nlinarith [mul_nonneg g0 s0.1, mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 p1)]
  · rw [ez]; nlinarith [mul_nonneg g0 (sub_nonneg.2 s0.2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 p2)]

/-- A follower `g` of the half of `β`, not above its row for `X`, calls the leader of its half under a level above `X`, as the closest one of its colour. -/
theorem caller (tm : Team x col e) {a : Fin m} (V : Views col x i a Y) (hY : X < Y) (hb : Base n β) (gi : g ≠ i) (hg : Foll n (x g).1) (og : Own β (x g).1) (lg : (x g).2 ≤ rowOf col X g) :
    ∃ P, Leads x β P ∧ col P = col g ∧ ∀ g', g' ≠ i → Foll n (x g').1 → col g' = col g → |(x g).1 - β| ≤ |(x g').1 - β| := by
  have neg : gap col x Y g < 0 := by unfold gap rowOf row; unfold rowOf row at lg; linarith
  obtain ⟨β', P, hP, hPc, hw, cl, -⟩ := (V.others g gi hg).2 neg.ne
  rcases hw with ⟨-, hw⟩ | ⟨hw, -⟩
  · obtain rfl := own_unique hb hP.1 (tm.onCol hg) og hw
    exact ⟨P, hP, hPc, cl⟩
  · exact absurd hw (not_lt.2 neg.le)

end view

/-! ## 2. One event -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLastFalls (Views)
open SevenLastBadInside (Shown)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastManyEightRest (Off)
open SevenLastHomeInPerchThree (Up Held Sight3 row_deep same_level)
open SevenLastHomeInFallen (Band Pair Mark held_next lead_stays)
open SevenLastHomeInMarks (reading_of level_le look_inside deep deep_at Nearest Rises up_reads mark_next)
open SevenLastHomeInShallow (Sits nearest_next)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' d X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q : Fin w.1.n} {t T : ℕ}

/-- **The followers that are followed**: none is above `X - 1`, with its target; each one but `j` is not above its row for `X`, with its target, unless the leader of the *other* half may call it across (`Nearest`).  Nothing is asked of a companion of `j` beyond this. -/
structure Flat (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 ∧ (tgt r α c t k).2 ≤ X - 1
  sits : ∀ k, Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → Sits r α c X k t ∨ Nearest r α c b' l' k t
  sits' : ∀ k, Inner w.1.n (plc r α c t k).1 → Own b' (plc r α c t k).1 → k ≠ j → Sits r α c X k t ∨ Nearest r α c b l k t

/-- All but at most one of a set of followers are not above their rows, if only the closest one of the colour of `P` may be. -/
theorem most_sit (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {β : ℝ} {P : Fin w.1.n} (hb : Base w.1.n β) {A : Finset (Fin w.1.n)}
    (hA : ∀ k ∈ A, Foll w.1.n (plc r α c t k).1 ∧ (Sits r α c X k t ∨ Nearest r α c β P k t)) : A.card ≤ (A.filter fun k => (plc r α c t k).2 ≤ rowOf w.1.col X k).card + 1 := by
  have one : (A.filter fun k => ¬ (plc r α c t k).2 ≤ rowOf w.1.col X k).card ≤ 1 := Finset.card_le_one.2 fun k hk k' hk' => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hk'
    obtain ⟨a1, a2⟩ := hA k h1
    obtain ⟨a1', a2'⟩ := hA k' h1'
    obtain ⟨c1, c2⟩ := a2.resolve_left fun h => h2 h.1
    obtain ⟨c1', c2'⟩ := a2'.resolve_left fun h => h2' h.1
    by_contra ne
    exact ne (SevenHaltSix.only_one tm D.even hb a1 a1' (c2 k' (Ne.symm ne) (inner_of tm a1') (c1'.trans c1.symm)) (c2' k ne (inner_of tm a1) (c1.trans c1'.symm)))
  have := Finset.card_filter_add_card_filter_not (s := A) fun k => (plc r α c t k).2 ≤ rowOf w.1.col X k
  omega

/-- Some companion of `j` is not above its row for `X`. -/
theorem Flat.mate (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (S : Flat r α c b b' l l' j X t) :
    ∃ f, f ≠ j ∧ (Foll w.1.n (plc r α c t f).1 ∧ Own b' (plc r α c t f).1) ∧ (plc r α c t f).2 ≤ rowOf w.1.col X f := by
  have h1 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
  have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := j)
  have h3 := most_sit (X := X) (P := l) D tm (D.lead t).1 (A := (halfOf (plc r α c t) b').erase j) fun k hk => by
    obtain ⟨kj, hk⟩ := Finset.mem_erase.1 hk
    exact ⟨(mem_half.1 hk).1, S.sits' k (inner_of tm (mem_half.1 hk).1) (mem_half.1 hk).2 kj⟩
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (show 0 < (((halfOf (plc r α c t) b').erase j).filter fun k => (plc r α c t k).2 ≤ rowOf w.1.col X k).card by omega)
  obtain ⟨hf, lf⟩ := Finset.mem_filter.1 hf
  obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
  exact ⟨f, fj, mem_half.1 hf, lf⟩

/-- **No follower reads a level above `X`**, whoever has been called across: if a companion of `j` may be above its row, it is the closest one of the colour of `l`, so nobody of the half of `l` can call `l` down. -/
theorem Flat.level (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (S : Flat r α c b b' l l' j X t) {a : Fin w.1.m} {Y : ℝ}
    (V : Views w.1.col (plc r α c t) i a Y) : Y ≤ X := by
  by_contra hY
  have hY := not_le.1 hY
  have hb := (D.lead t).1
  have hb' := (D.lead' t).1
  have apart : ∀ {k k'}, Foll w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → Own b' (plc r α c t k').1 → k ≠ k' := fun hk o o' h => by
    subst h; exact D.ne (own_unique hb hb' (tm.onCol hk) o o')
  have h1 := SevenLateSignals.half_three tm D.even n8 hb
  have h3 := most_sit (X := X) (P := l') D tm hb' (A := halfOf (plc r α c t) b) fun k hk => ⟨(mem_half.1 hk).1, S.sits k (inner_of tm (mem_half.1 hk).1) (mem_half.1 hk).2⟩
  obtain ⟨k, hk, k', hk', ne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c t) b).filter fun k => (plc r α c t k).2 ≤ rowOf w.1.col X k).card by omega)
  obtain ⟨hk, lk⟩ := Finset.mem_filter.1 hk
  obtain ⟨hk', lk'⟩ := Finset.mem_filter.1 hk'
  have hk := mem_half.1 hk
  have hk' := mem_half.1 hk'
  by_cases hi : k = i ∨ k' = i
  swap
  · obtain ⟨i1, i2⟩ := not_or.1 hi
    exact absurd (level_le tm D.even V hb ne i1 i2 hk hk' lk lk') (not_le.2 hY)
  -- `i` is in the half of `l`; `g` is another one of this half, not above its row
  obtain ⟨oi, g, gi, hg, lg⟩ : (Foll w.1.n (plc r α c t i).1 ∧ Own b (plc r α c t i).1) ∧ ∃ g, g ≠ i ∧ (Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1) ∧ (plc r α c t g).2 ≤ rowOf w.1.col X g := by
    rcases hi with rfl | rfl
    exacts [⟨hk, k', ne.symm, hk', lk'⟩, ⟨hk', k, ne, hk, lk⟩]
  by_cases all : ∀ f ∈ (halfOf (plc r α c t) b').erase j, (plc r α c t f).2 ≤ rowOf w.1.col X f
  · obtain ⟨f, hf, f', hf', ff⟩ : ∃ f ∈ (halfOf (plc r α c t) b').erase j, ∃ f' ∈ (halfOf (plc r α c t) b').erase j, f ≠ f' := by
      have h1 := SevenLateSignals.half_three tm D.even n8 hb'
      have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := j)
      exact Finset.one_lt_card.1 (by omega)
    have h1 := mem_half.1 (Finset.mem_of_mem_erase hf)
    have h1' := mem_half.1 (Finset.mem_of_mem_erase hf')
    exact absurd (level_le tm D.even V hb' ff (apart oi.1 oi.2 h1.2).symm (apart oi.1 oi.2 h1'.2).symm h1 h1' (all f hf) (all f' hf')) (not_le.2 hY)
  · push Not at all
    obtain ⟨f, hf, lf⟩ := all
    obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
    have hf := mem_half.1 hf
    obtain ⟨n1, n2⟩ := (S.sits' f (inner_of tm hf.1) hf.2 fj).resolve_left fun h => absurd h.1 (not_le.2 lf)
    obtain ⟨P, hP, h4, h5⟩ := caller tm V hY hb gi hg.1 hg.2 lg
    obtain rfl := tm.lead_one (D.lead t) hP
    have gf := apart hg.1 hg.2 hf.2
    exact gf (SevenHaltSix.only_one tm D.even hb hg.1 hf.1 (h5 f (apart oi.1 oi.2 hf.2).symm hf.1 (n1.trans h4)) (n2 g gf (inner_of tm hg.1) (h4.symm.trans n1.symm)))

/-- What is known of a look: the follower does not aim higher than its place, or both leaders are on their base columns and it reads `X - 1/3` or higher (`SevenLastHomeInMarks.up_reads`). -/
def Sees (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (i : Fin w.1.n) (t : ℕ) : Prop :=
  (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨
    ((∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β) ∧ Team (plc r α c t) w.1.col e ∧ ∀ a Y, Views w.1.col (plc r α c t) i a Y → X - 1 / 3 ≤ Y)

theorem Flat.read (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (S : Flat r α c b b' l l' j X t) (hi : Inner w.1.n (plc r α c t i).1) (hl : r.Looks t i) (R : Sees r α c X e i t) :
    (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨ SevenLastHomeInMarks.Reading (plc r α c t) w.1.col i X (tgt r α c (t + 1) i) := by
  rcases R with h | ⟨home, tm, lo⟩
  · exact .inl h
  · exact (reading_of tm D.even hi.foll (D.look hl).2.2 home lo fun a Y V => S.level D tm n8 V).imp (fun h => by rw [h]) id

/-- **One event of the followers.** -/
theorem Flat.next (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (S : Flat r α c b b' l l' j X t) (rd : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → Sees r α c X e i t) :
    Flat r α c b b' l l' j X (t + 1) := by
  have col : ∀ {k}, Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).1 = (plc r α c t k).1 := fun hk => D.column (t + 1) hk
  have sit : ∀ k, Inner w.1.n (plc r α c t k).1 → Sits r α c X k t → Sits r α c X k (t + 1) ∨ ∃ β P, Leads (plc r α c t) β P ∧ ¬ Own β (plc r α c t k).1 ∧ Nearest r α c β P k t := fun k hk ⟨a1, a2⟩ => by
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · exact .inl ⟨by rw [e1, SevenOver.part_snd]; exact SevenLastHomeInMarks.Reading.mix g0 g1 a1 a2, by rw [e2]; exact a2⟩
    rcases S.read D n8 hk hl (rd k hk hl) with h | h
    · exact .inl ⟨by rw [e1]; exact a1, h.trans a1⟩
    rcases h.sits a1 with h | ⟨β, P, hP, hc, hw, cl⟩
    · exact .inl ⟨by rw [e1]; exact a1, h⟩
    · exact .inr ⟨β, P, hP, hw, hc.symm, fun k' ne hk' hc' => cl k' ne hk'.foll hc'⟩
  refine ⟨fun k hk => ?_, fun k hk ok => ?_, fun k hk ok kj => ?_⟩
  · have hk := D.inner t hk
    obtain ⟨a1, a2⟩ := S.ceil k hk
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · exact ⟨by rw [e1, SevenOver.part_snd]; exact SevenLastHomeInMarks.Reading.mix g0 g1 a1 a2, by rw [e2]; exact a2⟩
    refine ⟨by rw [e1]; exact a1, ?_⟩
    rcases S.read D n8 hk hl (rd k hk hl) with h | h
    · exact h.trans a1
    · exact h.ceil a1
  · have hk := D.inner t hk
    rw [col hk] at ok
    rcases S.sits k hk ok with h | h
    swap
    · exact .inr (nearest_next D hk h)
    refine (sit k hk h).imp id ?_
    rintro ⟨β, P, hP, hw, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [absurd ok hw, nearest_next D hk h]
  · have hk := D.inner t hk
    rw [col hk] at ok
    rcases S.sits' k hk ok kj with h | h
    swap
    · exact .inr (nearest_next D hk h)
    refine (sit k hk h).imp id ?_
    rintro ⟨β, P, hP, hw, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [nearest_next D hk h, absurd ok hw]

/-- Followers keep their columns, so a covered follower stays covered. -/
theorem bar_at (D : Duo r α c e b b' l l') (hg : Inner w.1.n (plc r α c t g).1) (B : Bar (plc r α c t) w.1.col g k d) (t' : ℕ) : Bar (plc r α c t') w.1.col g k d :=
  B.imp id fun ⟨h, C1, C2, C3⟩ => ⟨h, D.inner _ C1, C2, by rw [D.column t' hg, D.column t' C1]; exact C3⟩

/-- **The state with two marks `p`, `q` of different colours, `q` in the half of `l`, `p` there too or `p = j`, and one lost follower `g`**: `g` is not above its row for `X` and has its target more than `d` under it (`Bar`).  `l` is not strictly inside; `l'` is up at `φ`, or not strictly inside either. -/
structure Lost (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j g k p q : Fin w.1.n) (X φ d : ℝ) (t : ℕ) : Prop where
  flat : Flat r α c b b' l l' j X t
  inn : Inner w.1.n (plc r α c t g).1
  bar : Bar (plc r α c t) w.1.col g k d
  aims : (plc r α c t g).2 ≤ rowOf w.1.col X g ∧ (tgt r α c t g).2 < rowOf w.1.col X g - d
  held : Held r α c b l t
  lead' : Rises r α c b b' l l' p q X φ t ∨ Held r α c b' l' t
  mp : Mark r α c X p t
  mq : Mark r α c X q t
  ne : w.1.col p ≠ w.1.col q
  op : p = j ∨ Own b (plc r α c t p).1
  oq : Own b (plc r α c t q).1

theorem Lost.pair (S : Lost r α c b b' l l' j g k p q X φ d t) : Pair (plc r α c t) w.1.col X p q := ⟨S.mp.inn.foll, S.mq.inn.foll, S.ne, S.mp.place, S.mq.place⟩

theorem Lost.no_home (S : Lost r α c b b' l l' j g k p q X φ d t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  exact S.pair.apart ((h p S.mp.inn).trans (h q S.mq.inn).symm)

/-- The lost follower is not a mark. -/
theorem Lost.apart (S : Lost r α c b b' l l' j g k p q X φ d t) : p ≠ g ∧ q ≠ g := by
  have d0 := S.bar.range.1
  constructor
  · rintro rfl; linarith [S.aims.2, S.mp.aim.1]
  · rintro rfl; linarith [S.aims.2, S.mq.aim.1]

/-- Nobody outside: a team on its columns. -/
theorem in_team (D : Duo r α c e b b' l l') (out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) : Team (plc r α c t) w.1.col e :=
  team_le D fun β P hP => not_lt.1 fun h => out ⟨β, P, hP, h⟩

/-- Nobody outside, and both leaders not strictly inside: they are on their base columns. -/
theorem in_home (D : Duo r α c e b b' l l') (h1 : Held r α c b l t) (h2 : Held r α c b' l' t) (out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) :
    ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun β P hP => by
  have h : offs β (plc r α c t P).1 ≤ 0 := not_lt.1 fun h => out ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm h h1.1)
  · exact SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm h h2.1)

/-- Each level that fits the view of a robot beside the two marks is at least `X`, while nobody is outside. -/
theorem Lost.top (D : Duo r α c e b b' l l') (S : Lost r α c b b' l l' j g k p q X φ d t) (out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) (pi : p ≠ i) (qi : q ≠ i)
    {h : Fin w.1.n → Fin w.1.m} {v Ξ : ℝ} (hc : ∀ j, h j ∈ palette w.1.col) (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → h f = w.1.col f)
    (hS : InService w.1.n (palette w.1.col) (Shown (plc r α c t) h v) Ξ ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) h v) Ξ) : X ≤ Ξ + v := by
  refine level_top (in_team D out) D.even (D.lead t) S.held.1 S.pair S.oq pi qi hc cf ?_ hS
  rcases S.lead' with R | H'
  · exact .inr ⟨b', l', D.lead' t, by linarith [R.up.high.1, R.high]⟩
  · exact .inl (in_home D S.held H' out)

/-- **One event of the state**: the state again, or `l'` has left its base outwards. -/
theorem Lost.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : Lost r α c b b' l l' j g k p q X φ d t) :
    (Lost r α c b b' l l' j g k p q X φ d (t + 1) ∧ ((plc r α c t g).2 < rowOf w.1.col X g - d → (plc r α c (t + 1) g).2 < rowOf w.1.col X g - d)) ∨ ∃ Y, Off r α c b b' Y l l' g (t + 1) := by
  have D := O.duo
  have hH := S.no_home
  have M := S.pair
  have C := S.flat
  obtain ⟨pg, qg⟩ := S.apart
  obtain ⟨d0, d1⟩ := S.bar.range
  have col : ∀ {k}, Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).1 = (plc r α c t k).1 := fun hk => D.column (t + 1) hk
  have opn : p = j ∨ Own b (plc r α c (t + 1) p).1 := by rw [col S.mp.inn]; exact S.op
  have oqn : Own b (plc r α c (t + 1) q).1 := by rw [col S.mq.inn]; exact S.oq
  -- a mark that looks
  have look : ∀ p q, Mark r α c X p t → Pair (plc r α c t) w.1.col X p q → (¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2) →
      Mark r α c X p (t + 1) := fun p q m M ins => mark_next D m fun hl => by
    by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
    · obtain ⟨β, P, hP, h⟩ := out
      rw [SevenLastInsideOld.out_still O ht m.inn (D.look hl).2.2 hP h]; exact m.place
    by_cases h' : (plc r α c t l').1 = b'
    · have tm := in_team D out
      have home : ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun β P hP => by
        rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm (not_lt.1 fun h => out ⟨_, _, hP, h⟩) S.held.1), h']
      exact mark_look tm D.even n8 (O.no_wait ht) hH home M m.firm (fun k hk => (C.ceil k (inner_of tm hk)).1) (fun a Y V => C.level D tm n8 V) (D.look hl).2.2
    · exact ins out h' hl
  -- the lost follower
  have lost : (∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → Sees r α c X e i t) →
      ((plc r α c (t + 1) g).2 ≤ rowOf w.1.col X g ∧ (tgt r α c (t + 1) g).2 < rowOf w.1.col X g - d) ∧
        ((plc r α c t g).2 < rowOf w.1.col X g - d → (plc r α c (t + 1) g).2 < rowOf w.1.col X g - d) := fun rd => by
    obtain ⟨a1, a2⟩ := S.aims
    rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · refine ⟨⟨by rw [e1, SevenOver.part_snd]; exact SevenLastHomeInMarks.Reading.mix g0 g1 a1 (by linarith), by rw [e2]; exact a2⟩, fun h => ?_⟩
      rw [e1, SevenOver.part_snd]; exact SevenLastManyEight.mix_lt g0 g1 h a2
    have lk : (plc r α c t g).2 < rowOf w.1.col X g - d := by rw [← e0]; exact a2
    refine ⟨⟨by rw [e1]; exact a1, ?_⟩, fun h => by rw [e1]; exact h⟩
    rcases rd g S.inn hl with h | ⟨home, tm, lo⟩
    · exact h.trans_lt lk
    rcases SevenLastBadInside.gate tm (O.no_wait ht) hH S.inn.foll (D.look hl).2.2 with h | ⟨h, hc, cf, Ξ, hS⟩
    · rw [h]; exact lk
    have out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
      rintro ⟨β, P, hP, h⟩
      rw [home β P hP, SevenOver.offs_self] at h; exact lt_irrefl _ h
    have h1 := S.top D out pg qg hc cf hS
    rcases C.read D n8 S.inn hl (rd g S.inn hl) with h | R
    · exact h.trans_lt lk
    · refine lost_look R (fun a Y V => ?_) S.bar lk
      rw [same_level tm D.even n8 home V hc cf hS fun f hf => by linarith [(C.ceil f (inner_of tm hf)).1]]
      exact h1
  have bar := bar_at D S.inn S.bar (t + 1)
  rcases S.lead' with R | H'
  · -- `l'` is up
    have V : Sight3 r α c (φ + 1 / 3) t := ⟨fun k hk => by linarith [(C.ceil k hk).1, R.high], ⟨g, S.inn, by linarith [S.aims.1, row_deep (w := w) X g, R.high]⟩, ⟨p, q, S.mp.inn, S.mq.inn, S.ne⟩, ⟨b', l', D.lead' t, R.up.high.1, R.up.inn⟩⟩
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := R.up
    have hφ : φ ≤ (plc r α c t l').2 := by linarith
    have rd : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → Sees r α c X e i t := fun i hi hl =>
      up_reads O n8 ht hH (fun k hk => (C.ceil k hk).1) ⟨b', l', D.lead' t, R.high.trans hφ⟩ hi hl
    have C' := C.next D n8 rd
    obtain ⟨L, L'⟩ := lost rd
    have ins : ∀ p, p = j ∨ Own b (plc r α c t p).1 → Mark r α c X p t → (Own b (plc r α c t p).1 ∨ (Own b' (plc r α c t p).1 ∧ X - deep (plc r α c t) w.1.col b' p ≤ φ ∧ ∃ q, q ≠ p ∧ (Foll w.1.n (plc r α c t q).1 ∧ Own b (plc r α c t q).1) ∧ Band w.1.col X q (plc r α c t q).2)) →
        ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2 := fun p op m kin out off' hl => by
      have tm := in_team D out
      obtain ⟨f, fj, hf, lf⟩ := C.mate D tm n8
      have fp : f ≠ p := by
        rcases op with rfl | op
        · exact fj
        · rintro rfl; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hf.1) op hf.2)
      exact look_inside tm D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) S.held.1 hφ R.high off' hf fp lf m.inn.foll m.place kin (D.look hl).2.2
    have mp := look p q S.mp M (ins p S.op S.mp (R.op.imp id fun ⟨h1, h2⟩ => ⟨h1, h2, q, fun h => S.ne (by rw [h]), ⟨S.mq.inn.foll, S.oq⟩, S.mq.place⟩))
    have mq := look q p S.mq M.symm (ins q (.inr S.oq) S.mq (.inl S.oq))
    have held := S.held.next O.symm ht V
    have rim := V.rim D.symm R.rim
    rcases R.up.next O ht V with h | ⟨a1, a2, a3⟩ | ⟨-, -, h⟩
    · refine .inl ⟨⟨C', D.inner _ S.inn, bar, L, held, .inl ⟨h, R.high, rim, oqn, ?_⟩, mp, mq, S.ne, opn, oqn⟩, L'⟩
      rw [col S.mp.inn, deep_at D S.mp.inn]; exact R.op
    · have := row_deep (w := w) X g
      have := R.high
      exact .inr ⟨_, a1, rim, D.inner _ S.inn, ⟨by linarith [L.1], by linarith [L.2]⟩, .inl ⟨rfl, a3⟩⟩
    · exact .inl ⟨⟨C', D.inner _ S.inn, bar, L, held, .inr h, mp, mq, S.ne, opn, oqn⟩, L'⟩
  · -- both leaders are home or outside
    have rd : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → Sees r α c X e i t := fun i hi hl => by
      by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
      · obtain ⟨β, P, hP, h⟩ := out
        exact .inl (by rw [SevenLastInsideOld.out_still O ht hi (D.look hl).2.2 hP h])
      · refine .inr ⟨in_home D S.held H' out, in_team D out, fun a Y V => ?_⟩
        have near : ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → rowOf w.1.col X k ≤ (plc r α c t k).2 → X - 1 / 3 ≤ Y := fun k ki hk h => by
          have := (abs_le.1 (V.others k ki hk).1).2
          unfold gap rowOf row at this
          unfold rowOf row at h
          linarith
        by_cases h : p = i
        · exact near q (fun h' => M.ne (by rw [h, h'])) M.fq M.bq.1
        · exact near p h M.fp M.bp.1
    obtain ⟨L, L'⟩ := lost rd
    have no : ∀ p, ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2 := fun p out h =>
      absurd (in_home D S.held H' out b' l' (D.lead' t)) h
    have good : ∀ {β P}, Leads (plc r α c t) β P → Snd w.1.col (plc r α c t) P → r.Looks t P → (tgt r α c (t + 1) P).1 = β := fun {β P} hP hS hl => by
      have out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
        rintro ⟨β', P', hP', h⟩
        exact SevenMixed.out_not_snd hP' h (SevenRowGroups.ne_zero D.n5 D.even hP'.1) P hS
      have tm := in_team D out
      exact lead_stays tm D.even (O.no_wait ht) (in_home D S.held H' out) M (fun k hk => (C.ceil k (inner_of tm hk)).1) hP (D.look hl).2.2 hS
    exact .inl ⟨⟨C.next D n8 rd, D.inner _ S.inn, bar, L, held_next D.symm hH S.held (good (D.lead t)), .inr (held_next D hH H' (good (D.lead' t))), look p q S.mp M (no p), look q p S.mq M.symm (no q), S.ne, opn, oqn⟩, L'⟩

/-- **`g` under its bar: only the marks, `g` and `k` can have a good view.**  So `l'` has none, and any other follower stays where it is when it looks. -/
theorem Lost.still (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (S : Lost r α c b b' l l' j g k p q X φ d t) (L : (plc r α c t g).2 < rowOf w.1.col X g - d) :
    ¬ Snd w.1.col (plc r α c t) l' ∧ ∀ f, Inner w.1.n (plc r α c t f).1 → f ≠ p → f ≠ q → f ≠ g → f ≠ k → r.Looks t f → tgt r α c (t + 1) f = plc r α c t f := by
  have D := O.duo
  by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
  · obtain ⟨β, P, hP, h⟩ := out
    exact ⟨SevenMixed.out_not_snd hP h (SevenRowGroups.ne_zero D.n5 D.even hP.1) l', fun f hf _ _ _ _ hl => SevenLastInsideOld.out_still O ht hf (D.look hl).2.2 hP h⟩
  have tm := in_team D out
  have nl : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ l' := fun hf h => tm.not_foll (D.lead' t) (h ▸ hf.foll)
  constructor
  · rintro ⟨a, ha, -, Ξ, h1⟩
    have e1 : Shown (plc r α c t) (fun j => if j = l' then a else w.1.col j) 0 = Finset.univ.image fun j => (plc r α c t j, if j = l' then a else w.1.col j) := by
      unfold Shown; simp only [sub_zero]
    rw [← e1] at h1
    have cf : ∀ f, f ≠ l' → Foll w.1.n (plc r α c t f).1 → (if f = l' then a else w.1.col f) = w.1.col f := fun f hf _ => ite_eq_right hf
    have h2 := S.top D out (nl S.mp.inn) (nl S.mq.inn) (fun j => by show (if j = l' then a else w.1.col j) ∈ _; split_ifs; exacts [ha, mem_palette _ j]) cf h1
    refine lost_shut h2 cf (nl S.inn) S.inn.foll S.bar (fun d0 => ?_) L h1
    rcases S.bar with h | ⟨-, C⟩
    · rw [d0] at h; norm_num at h
    · exact nl C.1
  · intro f hf fp fq fg fk hl
    refine (SevenLastBadInside.gate tm (O.no_wait ht) S.no_home hf.foll (D.look hl).2.2).resolve_right ?_
    rintro ⟨h, hc, cf, Ξ, hS⟩
    exact lost_shut (S.top D out fp.symm fq.symm hc cf hS) cf fg.symm S.inn.foll S.bar (fun _ => fk.symm) L hS

end event

/-! ## 3. The run -/

section time

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half far)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastBadInside (Shown)
open SevenLastHomeInFallen (Pair)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastManyEightRest (Off restEpochs)
open SevenLastHomeInPerchThree (Up Shallow row_deep)
open SevenLastHomeInFallen (Mark)
open SevenLastHomeInMarks (deep Nearest aim_floor PerchMarks)
open SevenLastHomeInShallow (Stalled PerchStalled InPerchStalled HomePerchStalled over_or_perchStalled over_or_homePerchStalled)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' d H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j f g k p q : Fin w.1.n} {s t T N J : ℕ}

/-- **The state with two marks and one lost follower does not last**: `1 + restEpochs J N` epochs, and the start is over.  `f` is any follower beside `p`, `q`, `g`, `k`. -/
theorem Lost.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Lost r α c b b' l l' j g k p q X φ d t) (hf : Inner w.1.n (plc r α c t f).1) (fp : f ≠ p) (fq : f ≠ q) (fg : f ≠ g) (fk : f ≠ k)
    (hE : r.EpochsBetween (1 + restEpochs J N) t T) : False := by
  have D := O.duo
  have hE : r.EpochsBetween (1 + (1 + (J + (N + 2 + 1) + 1))) t T := epochs_fewer hE (by unfold restEpochs SevenLastAloneAfter.darkEpochs; omega)
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨z, ⟨z', E', hz⟩, hE⟩ := epochs_add 1 hE
  have hz : z' ≤ z := hz
  have hzT := epochs_le hE
  obtain ⟨vg, g1, g2, -, g4, -⟩ := SevenLooseCut.next_look D E g
  obtain ⟨vf, f1, f2, -, f4, f5⟩ := SevenLooseCut.next_look D E' f
  have main : ∀ τ, t ≤ τ → τ ≤ T → (Lost r α c b b' l l' j g k p q X φ d τ ∧ (vg ≤ τ → (plc r α c τ g).2 < rowOf w.1.col X g - d)) ∨ ∃ Y, Off r α c b b' Y l l' g τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      refine fun _ => .inl ⟨S, fun h => ?_⟩
      obtain rfl := le_antisymm h g1
      rw [g4]; exact S.aims.2
    | succ τ hτ ih =>
      intro hT
      rcases ih (by omega) with ⟨S', l1⟩ | ⟨Y, F⟩
      · refine (S'.next O n8 (by omega)).imp (fun ⟨S₁, l2⟩ => ⟨S₁, fun h => ?_⟩) id
        rcases h.lt_or_eq with h | h
        · exact l2 (l1 (by omega))
        · rw [← h, g4]; exact S.aims.2
      · exact .inr ⟨Y, F.next O (by omega)⟩
  have dark : ∀ τ, vf ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l' ∧ (r.Looks τ f → tgt r α c (τ + 1) f = plc r α c τ f) := fun τ h1 h2 => by
    rcases main τ (by omega) h2 with ⟨S', l1⟩ | ⟨Y, F⟩
    · obtain ⟨a1, a2⟩ := S'.still O h2 (l1 (by omega))
      exact ⟨S'.no_home, a1, a2 f (D.inner _ hf) fp fq fg fk⟩
    · exact ⟨F.no_home O h2, (F.blind D).not_snd D l', fun hl => ((F.blind D).stay O h2 (F.no_home O h2) (D.inner _ hf)).trans (D.look hl).1⟩
  have rest : ∀ τ, vf ≤ τ → τ ≤ T → plc r α c τ f = tgt r α c u f ∧ tgt r α c τ f = tgt r α c u f := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨f4, f5⟩
    | succ τ hτ ih =>
      intro hT
      obtain ⟨h1, h2⟩ := ih (by omega)
      rcases D.one τ f with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · exact ⟨by rw [e1, h1, h2]; exact Prod.ext (by rw [SevenOver.part_fst]; ring) (by rw [SevenOver.part_snd]; ring), by rw [e2, h2]⟩
      · exact ⟨by rw [e1, h1], by rw [(dark τ hτ (by omega)).2.2 hl, h1]⟩
  exact SevenLastHomeAlone.blind_over (g := f) (v := vf) (y := (tgt r α c u f).2) O hH hN hJ (D.inner 0 hf) (fun τ h1 h2 => (dark τ h1 h2).1) (fun τ h1 h2 _ => (dark τ h1 h2).2.1)
    (fun τ h1 h2 => by obtain ⟨h3, h4⟩ := rest τ h1 h2; rw [h3, h4]; exact ⟨rfl, rfl⟩) (epochs_earlier (by omega) hE)

/-- **No old target is far under its row for `X`**: each follower, of either half, has its target at most `1/4` under its row, and not under it at all if another follower of its colour is nearer to the base of its half (`Cover`). -/
def Close (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop :=
  ∀ g, Inner w.1.n (plc r α c t g).1 → rowOf w.1.col X g - 1 / 4 ≤ (tgt r α c t g).2 ∧ ∀ k, Cover (plc r α c t) w.1.col g k → rowOf w.1.col X g ≤ (tgt r α c t g).2

/-- **What is left of `Stalled`, a condition on the state at `t`**: there are no two marks off the companions of `j`; or no old target is far under its row (`Close`).  Case (c) of `Stalled` is gone. -/
def Stuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop := ¬ SevenLastHomeInShallow.Clear r α c b j X t ∨ Close r α c X t

/-- It is part of `Stalled`. -/
theorem Stuck.stalled (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : Stuck r α c b j X t) : Stalled r α c b b' l j X t := by
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inl fun f hf _ => by linarith [(h f (inner_of tm (mem_half.1 hf).1)).1])

/-- **What `Perch` gives at the first last step for the followers**: the places, and no target above its place. -/
theorem perch_places (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (h : Perch r α c b b' l l' j X t) :
    (∀ k, Inner w.1.n (plc r α c t k).1 → (tgt r α c t k).2 ≤ (plc r α c t k).2) ∧ (∀ k, Inner w.1.n (plc r α c t k).1 → k ≠ j → (plc r α c t k).2 ≤ rowOf w.1.col X k) ∧
      rowOf w.1.col X j < (tgt r α c t j).2 ∧ (plc r α c t j).2 ≤ rowOf w.1.col X j + 1 / 4 := by
  have D := O.duo
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  have gp : ∀ (x : Fin w.1.n → ℝ × ℝ) k, gap w.1.col x X k = (x k).2 - rowOf w.1.col X k := fun _ _ => rfl
  obtain ⟨u1, u2, u3⟩ := h.up
  rw [gp] at u1 u3
  refine ⟨sink, fun k hk kj => ?_, by linarith, by linarith⟩
  rcases SevenLastCaseOne.half_own D (plc r α c t k).1 with ho | ho
  · have := (h.rows k (mem_half.2 ⟨hk.foll, ho⟩)).1
    rw [gp] at this; linarith
  · have h1 : gap w.1.col (plc r α c t) X k ≤ 0 := by
      rcases h.mates k (mem_half.2 ⟨hk.foll, ho⟩) kj with h1 | ⟨⟨-, h1⟩, -⟩
      · exact h1.le
      · exact h1.le
    rw [gp] at h1; linarith

/-- **`Close` at the first last step from `Perch`, in words**: every covered follower but `j` stands on its row with its target. -/
theorem close_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (h : Perch r α c b b' l l' j X t) (cl : Close r α c X t) (hg : Inner w.1.n (plc r α c t g).1) (gj : g ≠ j) (C : Cover (plc r α c t) w.1.col g k) :
    (plc r α c t g).2 = rowOf w.1.col X g ∧ (tgt r α c t g).2 = rowOf w.1.col X g := by
  obtain ⟨sink, low, -, -⟩ := perch_places O n8 hH hN K st first hE h
  have h1 := (cl g hg).2 k C
  have h2 := sink g hg
  have h3 := low g hg gj
  constructor <;> linarith

/-- **`Perch` at the first last step, not `Stuck`: the state `Lost` holds at `t`**, for some lost follower `g`, and there is a follower `f` beside the marks, `g` and `k`. -/
theorem lost_of_perch (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (st' : ¬ Stuck r α c b j X t) :
    ∃ g k p q φ d f, Lost r α c b b' l l' j g k p q X φ d t ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ p ∧ f ≠ q ∧ f ≠ g ∧ f ≠ k := by
  have D := O.duo
  obtain ⟨n1, n2⟩ := not_or.1 st'
  obtain ⟨p, q, hp, hq, ne, op, oq⟩ := not_not.1 n1
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, j1, j2⟩ := perch_places O n8 hH hN K st first hE h
  -- the lost follower
  obtain ⟨g, k, d, hg, B, lg⟩ : ∃ g k d, Inner w.1.n (plc r α c t g).1 ∧ Bar (plc r α c t) w.1.col g k d ∧ (tgt r α c t g).2 < rowOf w.1.col X g - d := by
    by_contra no
    push Not at no
    exact n2 fun g hg => ⟨no g g (1 / 4) hg (.inl rfl), fun k C => by simpa using no g k 0 hg (.inr ⟨rfl, C⟩)⟩
  have gj : g ≠ j := by rintro rfl; linarith [B.range.1]
  have rows : ∀ k, Inner w.1.n (plc r α c t k).1 → k ≠ j → SevenLastHomeInShallow.Sits r α c X k t := fun k hk kj => ⟨low k hk kj, (sink k hk).trans (low k hk kj)⟩
  have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => by
    have h1 := row_deep (w := w) X k
    by_cases kj : k = j
    · rw [kj] at h1 ⊢; linarith
    · linarith [low k hk kj]
  have jb : ∀ k, Own b (plc r α c t k).1 → k ≠ j := fun k ok hk => by
    rw [hk] at ok; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 h.mem).1) ok (mem_half.1 h.mem).2)
  have C : Flat r α c b b' l l' j X t := ⟨fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩, fun k hk ok => .inl (rows k hk (jb k ok)), fun k hk _ kj => .inl (rows k hk kj)⟩
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have G := SevenLastHomeInside.signs_of tm D.even (D.lead' t).1
  have r1 := rk_pos (mem_palette w.1.col j)
  have r2 := rk_le (palette w.1.col) (w.1.col j)
  have d1 : deep (plc r α c t) w.1.col b' j ≤ 1 / 3 := G.third h.mem r1 r2
  have d0 : 0 < deep (plc r α c t) w.1.col b' j := (G.pos j h.mem _ r1 r2).2.1
  have floor := aim_floor O n8 hH hN K st first hE home' inw h.mem h.last
  rw [h.level] at floor
  have up : Up r α c b' (X - deep (plc r α c t) w.1.col b' j + 1 / 3) l' t := ⟨⟨by rw [h.level]; linarith, by linarith⟩, o'.le, .inl inw.le⟩
  -- a follower beside the marks, `g` and `k`
  obtain ⟨f, hf, hn⟩ : ∃ f ∈ halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b', f ∉ ({p, q, g, k} : Finset (Fin w.1.n)) := by
    by_contra no
    push Not at no
    have h1 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have h2 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
    have h3 : Disjoint (halfOf (plc r α c t) b) (halfOf (plc r α c t) b') := Finset.disjoint_left.2 fun f h4 h5 =>
      D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 h4).1) (mem_half.1 h4).2 (mem_half.1 h5).2)
    have h4 := Finset.card_union_of_disjoint h3
    have h5 := Finset.card_le_card (s := halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b') (t := {p, q, g, k}) no
    have h6 := Finset.card_le_four (a := p) (b := q) (c := g) (d := k)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨fp, fq, fg, fk⟩ := hn
  have hf : Inner w.1.n (plc r α c t f).1 := inner_of tm (by rcases Finset.mem_union.1 hf with hf | hf <;> exact (mem_half.1 hf).1)
  refine ⟨g, k, p, q, X - deep (plc r α c t) w.1.col b' j, d, f, ⟨C, hg, B, ⟨low g hg gj, lg⟩, ⟨o.ge, h.aim⟩, .inl ⟨up, by linarith, fun h => by linarith, oq, ?_⟩, hp, hq, ne, op, oq⟩, hf, fp, fq, fg, fk⟩
  rcases op with rfl | ho
  · exact .inr ⟨(mem_half.1 h.mem).2, le_rfl⟩
  · exact .inl ho

/-- **`Perch` with two marks off the companions and not `Close`: impossible in a run that is not over up to `T`.**  One far target is enough, in either half, and `l` may look and call whom it can. -/
theorem lost_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (st' : ¬ Stuck r α c b j X t) : False := by
  obtain ⟨g, k, p, q, φ, d, f, S, hf, fp, fq, fg, fk⟩ := lost_of_perch O n8 hH hN K st first hE home home' inw h st'
  exact S.ends O n8 hH hN hJ hf fp fq fg fk hE'

/-- **A state `Lost` with both leaders on their base columns is not over**: no waiting line, no homecoming, and not clean, since no level fits as soon as `g` has arrived.  So each state that `Stuck` takes out of `Stalled` is one that is not already over. -/
theorem Lost.not_over (D : Duo r α c e b b' l l') (S : Lost r α c b b' l l' j g k p q X φ d t) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') : ¬ Over r α c t := by
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have nl : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ l' := fun hf h => tm.not_foll (D.lead' t) (h ▸ hf.foll)
  rintro (⟨-, h⟩ | h | ⟨H', h, -⟩)
  · -- `g` at its target, all others at their places
    obtain ⟨x, hx⟩ : ∃ x : Fin w.1.n → ℝ × ℝ, x = fun i => if i = g then tgt r α c t g else plc r α c t i := ⟨_, rfl⟩
    have xg : x g = tgt r α c t g := by rw [hx]; exact ite_eq_left rfl
    have xo : ∀ {i}, i ≠ g → x i = plc r α c t i := fun h => by rw [hx]; exact ite_eq_right h
    have h1 := (h (fun i => if i = g then 1 else 0) fun i => by split_ifs <;> constructor <;> norm_num).2
    have h2 : (Finset.univ.image fun i => (((plc r α c t i).1 + (if i = g then 1 else 0) * ((tgt r α c t i).1 - (plc r α c t i).1),
        (plc r α c t i).2 + (if i = g then 1 else 0) * ((tgt r α c t i).2 - (plc r α c t i).2)), w.1.col i)) = Shown x w.1.col 0 := by
      unfold Shown
      refine Finset.image_congr fun i _ => ?_
      by_cases h : i = g
      · subst h; rw [xg, ite_eq_left rfl]; simp
      · rw [xo h, ite_eq_right h]; simp
    have g1 : (tgt r α c t g).1 = (plc r α c t g).1 := by
      have hc : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
      rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc S.inn), Settle.inner_at D.n5 (D.cells t) S.inn]
    have x1 : ∀ i, (x i).1 = (plc r α c t i).1 := fun i => by
      by_cases h : i = g
      · rw [h, xg, g1]
      · rw [xo h]
    have ld : ∀ {β P}, Leads x β P → Leads (plc r α c t) β P := fun h => ⟨h.1, by have := h.2; rwa [x1] at this⟩
    have tm' : Team x w.1.col e := ⟨tm.n5, fun i => by rw [x1]; exact tm.cell i, tm.two, tm.twice⟩
    obtain ⟨pg, qg⟩ := S.apart
    have M := S.pair
    have M' : Pair x w.1.col X p q := ⟨by rw [xo pg]; exact M.fp, by rw [xo qg]; exact M.fq, M.ne, by rw [xo pg]; exact M.bp, by rw [xo qg]; exact M.bq⟩
    have hl : Leads x b l := ⟨(D.lead t).1, by rw [x1]; exact (D.lead t).2⟩
    have B : Bar x w.1.col g k d := S.bar.imp id fun ⟨h, C1, C2, C3⟩ => ⟨h, by rw [x1]; exact C1, C2, by rw [x1, x1]; exact C3⟩
    obtain ⟨Ξ, h3⟩ := h1
    have h3 : InService w.1.n (palette w.1.col) (Shown x w.1.col 0) Ξ ∨ InFinal w.1.n (palette w.1.col) (Shown x w.1.col 0) Ξ := by rw [← h2]; exact h3
    have h4 := level_top tm' D.even hl (by rw [x1]; exact S.held.1) M' (by rw [x1]; exact S.oq) (nl S.mp.inn) (nl S.mq.inn) (fun j => mem_palette _ j) (fun _ _ _ => rfl)
      (.inl fun β P hP => by
        rw [x1]
        rcases D.third (ld hP) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [home, home']) h3
    refine lost_shut h4 (fun _ _ _ => rfl) (nl S.inn) (by rw [x1]; exact S.inn.foll) B (fun d0 => ?_) (by rw [xg]; exact S.aims.2) h3
    rcases S.bar with h | ⟨-, C⟩
    · rw [d0] at h; norm_num at h
    · exact nl C.1
  · have h1 := (h b' l' (D.lead' t)).1.1
    have h1 : offs b' (plc r α c t l').1 = 2 / 5 := h1
    rw [home', offs_base D.b0'] at h1; norm_num at h1
  · exact S.no_home (SevenMixed.home_x.1 ⟨H', h⟩)

/-! ## 4. What is left -/

/-- **What is left of `Perch`**: `PerchMarks`, and if a companion is `Shallow`, then `Stuck`. -/
def PerchStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop :=
  PerchMarks r α c b b' l l' j X t T ∧ (Shallow r α c b' j X t → Stuck r α c b j X t)

/-- **`Perch` at a first last step: over in time or `PerchStuck`**, every even `n ≥ 8`, any number of colours, any colour of `l`. -/
theorem over_or_perchStuck (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + (1 + restEpochs J N)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchStuck r α c b b' l l' j X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ⟨((over_or_perchStalled D n8 hF hH hN hJ K st first hE hE' home home' inw h).resolve_left hO).1, fun _ => by_contra fun no => ?_⟩
  exact lost_ends O n8 hH hN hJ K st first hE (epochs_fewer hE' (by omega)) home home' inw h no

/-- **What is left with the target of `l'` strictly inside**: `InPerchStalled` with `PerchStuck` for `PerchStalled`. -/
structure InPerchStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchStuck r α c b b' l l' j X t T)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomePerchStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchStuck r α c b b' l l' X t T)

/-- It is part of `HomePerchStalled`. -/
theorem HomePerchStuck.stalled (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchStuck r α c b b' l l' t T) : HomePerchStalled r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6, h7⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6, fun sh => (h7 sh).stalled D home home'⟩⟩⟩]

/-- `HomePerchStalled` at the first last step: over in time or `HomePerchStuck`. -/
theorem over_or_stuck (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + (1 + restEpochs J N)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchStalled r α c b b' l l' t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchStuck r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, -⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchStuck D n8 hF hH hN hJ K st first hE hE' home home' h.old.old.old.old.old.old.old.old.old.inw hP).imp id fun h5 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩

/-- **Case B with both leaders home, the residual with `InPerchStuck` for `InPerchStalled`.** -/
theorem over_or_homePerchStuck (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchStuck r α c b b' l l' t T ∨ HomePerchStuck r α c b' b l' l t T := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + (1 + restEpochs J N)) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  rcases over_or_homePerchStalled D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_stuck D n8 hF hH hN hJ K st first E1 E2 home home' h).imp id .inl
  · exact (over_or_stuck D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E1 E2 home' home h).imp id .inr

end time

end SevenLastHomeInStalled

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
