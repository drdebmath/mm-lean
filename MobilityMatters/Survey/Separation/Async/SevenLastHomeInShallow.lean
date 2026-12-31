module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInMarks

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Shallow` with a far companion and two marks is over in time

Hub task 7918, after 7900 (`SevenLastHomeInMarks.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `Shallow`, the first case of `SevenLastHomeInMarks.PerchMarks`: it is replaced by the smaller condition `Stalled` on the state at `t`.  Whether a run can reach `Shallow` is **not** settled.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside.  `j` is the farthest follower of the half of `l'`; the others of this half are its *companions*.  A companion is *shallow* if its target is at most `7/12` under its row for `X`, and *far* if not;
`Shallow` says that some companion is shallow.  A *mark* (`SevenLastHomeInFallen.Mark`) is a follower `0` to `1/4` above its row for `X`, with its target, that the leader of its own half cannot call down.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`shallow_ends`**: `Perch` at `t`, a companion shallow, and not `Stalled`: the start is over in time.
* **`Stalled`**, what is left of `Shallow`, speaks of the state at `t` only.  One of these holds: (a) there are no two marks of different colours at `t` off the companions (`Clear` fails); (b) **every** companion is shallow; (c) `l` looks at `t`, has not the colour of `j`, and some shallow companion has the colour of `l` and is the closest follower of this colour to the base of `l`.
* **`over_or_perchStalled`**: from `Perch` the start is over in time, or `PerchStalled` holds: `PerchMarks`, and `Stalled` if a companion is shallow.
* **`over_or_homePerchStalled`** puts it into the residual of case B.  `HomePerchStalled.marks`: the new residual is part of the old one.  `Perch` is **not** removed.
* `marked_not_clear`: if there are two marks at `t` but (a) holds, then a companion is itself a mark, exactly on its row for `X`.

## Why

* 7900 needs two far companions.  Here only one, `g`, is far; the other one, `f`, only is not above its row for `X`, nor is its target (`Mates`).  That is enough for the level: `f` and `g` are not above their rows, so a follower outside their pair reads a level of at most `X`, and `f` stays under its row unless `l` calls it across.  This is what (c) keeps apart.
* The two marks last as in 7900 (`Tied.next`), if `f` is none of them.  This is what (a) keeps apart.
* When `g` has arrived, more than `7/12` under its row, no level fits any view **but the one of `g` itself** (`ShutBut`, `but_of_high`, `but_of_marks`): `g` may still take itself for a robot of a later colour and move, but it stays far (`Reading.low`).  So `l'` has no good view any more and `f` comes to rest (`Tied.still`).
  A leader that is blind for ever beside a follower at rest ends the start (`SevenLastHomeAlone.blind_over`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`;
*Blind time* is `hE'` with `1 + (1 + restEpochs J N)` epochs, *Short time* with `1 + restEpochs J N`.  *Team* is `tm : Team`, with `ho` (`n` even) where `D` is not given.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchStalled`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs` | PROVED: over in time, or `HomePerchStalled` for one of the two leaders |
| `over_or_stalled` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, `h : HomePerchMarks` | PROVED: over in time, or `HomePerchStalled` |
| `HomePerchStalled.marks` | `h : HomePerchStalled` | PROVED: `HomePerchMarks` holds |
| **`over_or_perchStalled`** | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch` | PROVED: over in time, or `PerchStalled` |
| **`shallow_ends`** | Open, `8 ≤ n`, Bounds, Rooted, Exit, Short time, Home, Inside, `h : Perch`, `sh : Shallow`, `st'` (not `Stalled`) | PROVED: impossible, so the start is over by `T` |
| `marked_not_clear` | Duo, `h : Perch`, `M : Marked`, `no` (not `Clear`) | PROVED, the state at `t` |
| **`Tied.ends`** | Open, `8 ≤ n`, Bounds, `S : Tied`, Short time | PROVED: impossible, so the start is over by `T` |
| `Tied.still` | Open, `ht`, `S : Tied`, `L` (`g` is more than `7/12` under its row) | PROVED, one look of `l'` or `f` |
| `Tied.shut` | Duo, `S : Tied`, `L` | PROVED, one state |
| **`Tied.next`** | Open, `8 ≤ n`, `ht`, `S : Tied` | PROVED, one event: the state again, or `l'` is outside (`Off`) |
| `Tied.sight`; `Tied.pair`, `Tied.no_home` | `S : Tied`; for the first also Duo, `R : Rises` | PROVED, one state |
| **`Mates.next`** | Duo, `8 ≤ n`, `S : Mates`, `rd` (what `SevenLastHomeInMarks.up_reads` gives, for each follower that looks) | PROVED, one event of the followers |
| `Mates.two` | Duo, Team, `8 ≤ n`, `S : Mates` | PROVED, one state |
| `nearest_next` | Duo, `hk` (`k` is a follower), `h : Nearest` | PROVED: it does not change |
| `but_of_marks` | Team, `home` (every leader is on its base column), `M : Pair` (two marks), `hg`, `lg` (the follower `g` is more than `7/12` under its row) | PROVED, one state: `ShutBut` |
| `but_of_high` | Team, `hq`, `hi` (a leader at `X - 1/3` or higher), `hg`, `lg` | PROVED, one state: `ShutBut` |
| `ShutBut.not_snd` | `h : ShutBut`, `ig : i ≠ g` | PROVED, one view |
| `ShutBut`, `Sits`, `Mates`, `Tied`, `Clear`, `Stalled`, `PerchStalled`, `InPerchStalled`, `HomePerchStalled` | | DEFINED |

No computation and no simulation was made for this file.

## Not covered here

* **Whether an admitted run reaches `Shallow`** (item 1 of the task): neither a run nor a proof that there is none.  By hand only: it seems possible whenever `Perch` is, since the scheduler may stop a companion that sinks from its row for a higher level exactly on its row for `X`.  No run that reaches `Perch`, or one of the states below, is given in Lean; so it is also not shown that `shallow_ends` speaks of a run that exists.
* **`Stalled`**: not shown to end, nor to be impossible, and no run that is never over is given.  Its three cases (a) no two marks off the companions, (b) every companion shallow, (c) `l` looks and may call a shallow companion of its own colour across, are all open.  In (b) `l'` may wait inside for `j` and come home again, by hand only; the blind end used here is then not available.
* **`Slump` without two marks** (the second case of `PerchMarks`): not treated, kept as it is.
* **A foreign colour is read** (`Foreign`): not treated, kept as it is in `InPerchMany`.
* **The target of `l'` outside** (`OutRest`): not treated, kept in `HomePerchStalled` as it is.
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

namespace SevenLastHomeInShallow

/-! ## 1. One view -/

section view

open SevenLastBadInside (Shown)
open SevenLastHomeInPerchThree (lead_le foll_ge)
open SevenLastHomeInFallen (Pair level_two)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {g i p q : Fin n} {b X : ℝ}

/-- **No level fits any view but the one of `g`** (`SevenLastManyEightRest.Shut` with one exception). -/
def ShutBut (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (g : Fin n) : Prop :=
  ∀ (i : Fin n) (c : Fin n → Fin m) (v Ξ : ℝ), i ≠ g → (∀ j, c j ∈ palette col) → (∀ f, f ≠ i → Foll n (x f).1 → c f = col f) →
    ¬ (InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ)

theorem ShutBut.not_snd (h : ShutBut x col g) (ig : i ≠ g) : ¬ SevenMixed.Snd col x i := by
  rintro ⟨a, ha, -, Ξ, h1⟩
  have e1 : Shown x (fun j => if j = i then a else col j) 0 = Finset.univ.image fun j => (x j, if j = i then a else col j) := by
    unfold Shown; simp only [sub_zero]
  refine h i (fun j => if j = i then a else col j) 0 Ξ ig (fun j => ?_) (fun f hf _ => ite_eq_right hf) (by rw [e1]; exact h1)
  show (if j = i then a else col j) ∈ palette col
  split_ifs
  exacts [ha, mem_palette col j]

/-- **A leader at `X - 1/3` or higher and one follower `g` more than `7/12` under its row for `X`**: only `g` can have a good view. -/
theorem but_of_high (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x b q) (hi : X - 1 / 3 ≤ (x q).2) (hg : Foll n (x g).1) (lg : (x g).2 < rowOf col X g - 7 / 12) : ShutBut x col g := by
  intro i c v Ξ ig hc cf hS
  have h1 := lead_le tm ho hq hc hS
  have h2 := foll_ge hg hS
  rw [cf g ig.symm hg] at h2
  unfold rowOf row at lg
  linarith

/-- **Two marks, both leaders on their base columns and one follower `g` more than `7/12` under its row for `X`**: only `g` can have a good view. -/
theorem but_of_marks (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Pair x col X p q) (hg : Foll n (x g).1) (lg : (x g).2 < rowOf col X g - 7 / 12) : ShutBut x col g := by
  intro i c v Ξ ig hc cf hS
  obtain ⟨h1, h2⟩ := level_two (v := v) (Ξ := Ξ) tm ho home M hc cf
  have h3 : X - 1 / 4 ≤ Ξ + v := hS.elim (fun h => by linarith [h1 h]) h2
  have h4 := foll_ge hg hS
  rw [cf g ig.symm hg] at h4
  unfold rowOf row at lg
  linarith

end view

/-! ## 2. One event -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastManyEightRest (Off)
open SevenLastHomeInPerchThree (Up Held Sight3 Aims row_deep)
open SevenLastHomeInFallen (Band Pair Mark held_next lead_stays look_mark read_near)
open SevenLastHomeInMarks (reading_of level_le look_inside deep deep_at Nearest Rises up_reads mark_next)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q : Fin w.1.n} {t T : ℕ}

/-- The follower `k` is not above its row for `X`, nor is its target. -/
def Sits (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (k : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t k).2 ≤ rowOf w.1.col X k ∧ (tgt r α c t k).2 ≤ rowOf w.1.col X k

/-- **The followers that are followed** (`SevenLastHomeInMarks.Crew` with only one far companion): `f`, `g` in the half of `l'`; `g` is not above its row for `X` and has its target more than `7/12` under it; `f` and its target are not above its row, and `l` cannot call `f` across (`own`);
no follower or target is above `X - 1`; each follower of the half of `l` sits, but for the one that `l'` may call across. -/
structure Mates (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  inf : Inner w.1.n (plc r α c t f).1 ∧ Own b' (plc r α c t f).1
  ing : Inner w.1.n (plc r α c t g).1 ∧ Own b' (plc r α c t g).1
  ne : f ≠ g
  ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 ∧ (tgt r α c t k).2 ≤ X - 1
  sf : Sits r α c X f t
  own : ¬ Nearest r α c b l f t
  ag : Aims r α c X g t
  sits : ∀ k, Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → Sits r α c X k t ∨ Nearest r α c b' l' k t

/-- Two followers of the half of `l` are not above their rows. -/
theorem Mates.two (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (S : Mates r α c b b' l l' f g X t) :
    ∃ k k', k ≠ k' ∧ (Foll w.1.n (plc r α c t k).1 ∧ Own b (plc r α c t k).1) ∧ (Foll w.1.n (plc r α c t k').1 ∧ Own b (plc r α c t k').1) ∧ (plc r α c t k).2 ≤ rowOf w.1.col X k ∧ (plc r α c t k').2 ≤ rowOf w.1.col X k' := by
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨B, hB⟩ : ∃ B, B = (halfOf (plc r α c t) b).filter fun k => ¬ (plc r α c t k).2 ≤ rowOf w.1.col X k := ⟨_, rfl⟩
  have one : B.card ≤ 1 := Finset.card_le_one.2 fun k hk k' hk' => by
    rw [hB] at hk hk'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hk'
    obtain ⟨a1, a2⟩ := mem_half.1 h1
    obtain ⟨a1', a2'⟩ := mem_half.1 h1'
    obtain ⟨c1, c2⟩ := (S.sits k (inner_of tm a1) a2).resolve_left fun h => h2 h.1
    obtain ⟨c1', c2'⟩ := (S.sits k' (inner_of tm a1') a2').resolve_left fun h => h2' h.1
    by_contra ne
    exact ne (SevenHaltSix.only_one tm D.even (D.lead' t).1 a1 a1' (c2 k' (Ne.symm ne) (inner_of tm a1') (c1'.trans c1.symm)) (c2' k ne (inner_of tm a1) (c1.trans c1'.symm)))
  have h4 : 1 < (halfOf (plc r α c t) b \ B).card := by
    have := Finset.le_card_sdiff B (halfOf (plc r α c t) b)
    omega
  obtain ⟨k, hk, k', hk', ne⟩ := Finset.one_lt_card.1 h4
  have key : ∀ {k}, k ∈ halfOf (plc r α c t) b \ B → k ∈ halfOf (plc r α c t) b ∧ (plc r α c t k).2 ≤ rowOf w.1.col X k := fun {k} hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hk
    refine ⟨h1, ?_⟩
    by_contra h
    exact h2 (by rw [hB]; exact Finset.mem_filter.2 ⟨h1, h⟩)
  exact ⟨k, k', ne, mem_half.1 (key hk).1, mem_half.1 (key hk').1, (key hk).2, (key hk').2⟩

/-- `Nearest` does not change: followers keep their columns. -/
theorem nearest_next (D : Duo r α c e b b' l l') {β : ℝ} {P : Fin w.1.n} {t t' : ℕ} (hk : Inner w.1.n (plc r α c t k).1) (h : Nearest r α c β P k t) : Nearest r α c β P k t' :=
  ⟨h.1, fun k' ne hk' hc => by
    have hk' := D.inner t hk'
    rw [D.column t' hk, D.column t' hk']; exact h.2 k' ne hk' hc⟩

/-- **One event of the followers** (`rd` as in `SevenLastHomeInMarks.Crew.next`). -/
theorem Mates.next (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (S : Mates r α c b b' l l' f g X t)
    (rd : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨
      ((∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β) ∧ Team (plc r α c t) w.1.col e ∧ ∀ a Y, Views w.1.col (plc r α c t) i a Y → X - 1 / 3 ≤ Y)) : Mates r α c b b' l l' f g X (t + 1) := by
  have look : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨ SevenLastHomeInMarks.Reading (plc r α c t) w.1.col i X (tgt r α c (t + 1) i) := fun i hi hl => by
    rcases rd i hi hl with h | ⟨home, tm, lo⟩
    · exact .inl h
    refine (reading_of tm D.even hi.foll (D.look hl).2.2 home lo fun a Y V => ?_).imp (fun h => by rw [h]) id
    by_cases h : f = i ∨ g = i
    · obtain ⟨k, k', ne, hk, hk', lk, lk'⟩ := S.two D tm n8
      have oi : Own b' (plc r α c t i).1 := by
        rcases h with rfl | rfl
        exacts [S.inf.2, S.ing.2]
      have ni : ∀ {k}, Foll w.1.n (plc r α c t k).1 ∧ Own b (plc r α c t k).1 → k ≠ i := fun hk h => by
        subst h; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hk.1) hk.2 oi)
      exact level_le tm D.even V (D.lead t).1 ne (ni hk) (ni hk') hk hk' lk lk'
    · obtain ⟨h1, h2⟩ := not_or.1 h
      exact level_le tm D.even V (D.lead' t).1 S.ne h1 h2 ⟨S.inf.1.foll, S.inf.2⟩ ⟨S.ing.1.foll, S.ing.2⟩ S.sf.1 S.ag.1
  have col : ∀ {k}, Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).1 = (plc r α c t k).1 := fun hk => D.column (t + 1) hk
  have aims : Aims r α c X g (t + 1) := by
    have A := S.ag
    rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · exact ⟨by rw [e1, SevenOver.part_snd]; exact SevenLastHomeInMarks.Reading.mix g0 g1 A.1 (by linarith [A.2]), by rw [e2]; exact A.2⟩
    have lk : (plc r α c t g).2 < rowOf w.1.col X g - 7 / 12 := by rw [← e0]; exact A.2
    refine ⟨by rw [e1]; exact A.1, ?_⟩
    rcases look g S.ing.1 hl with h | h
    · exact h.trans_lt lk
    · exact h.low lk
  -- a follower that sits: it sits again, or the leader of the other half may call it across
  have sit : ∀ k, Inner w.1.n (plc r α c t k).1 → Sits r α c X k t → Sits r α c X k (t + 1) ∨ ∃ β P, Leads (plc r α c t) β P ∧ ¬ Own β (plc r α c t k).1 ∧ Nearest r α c β P k t := fun k hk ⟨a1, a2⟩ => by
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · exact .inl ⟨by rw [e1, SevenOver.part_snd]; exact SevenLastHomeInMarks.Reading.mix g0 g1 a1 a2, by rw [e2]; exact a2⟩
    rcases look k hk hl with h | h
    · exact .inl ⟨by rw [e1]; exact a1, h.trans a1⟩
    rcases h.sits a1 with h | ⟨β, P, hP, hc, hw, cl⟩
    · exact .inl ⟨by rw [e1]; exact a1, h⟩
    · exact .inr ⟨β, P, hP, hw, hc.symm, fun k' ne hk' hc' => cl k' ne hk'.foll hc'⟩
  refine ⟨⟨D.inner _ S.inf.1, by rw [col S.inf.1]; exact S.inf.2⟩, ⟨D.inner _ S.ing.1, by rw [col S.ing.1]; exact S.ing.2⟩, S.ne, fun k hk => ?_,
    (sit f S.inf.1 S.sf).resolve_right ?_, fun h => S.own (nearest_next D (D.inner _ S.inf.1) h), aims, fun k hk ok => ?_⟩
  · have hk := D.inner t hk
    obtain ⟨a1, a2⟩ := S.ceil k hk
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · exact ⟨by rw [e1, SevenOver.part_snd]; exact SevenLastHomeInMarks.Reading.mix g0 g1 a1 a2, by rw [e2]; exact a2⟩
    refine ⟨by rw [e1]; exact a1, ?_⟩
    rcases look k hk hl with h | h
    · exact h.trans a1
    · exact h.ceil a1
  · rintro ⟨β, P, hP, hw, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.own h, hw S.inf.2]
  · have hk := D.inner t hk
    rw [col hk] at ok
    rcases S.sits k hk ok with h | h
    swap
    · exact .inr (nearest_next D hk h)
    refine (sit k hk h).imp id ?_
    rintro ⟨β, P, hP, hw, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [absurd ok hw, nearest_next D hk h]

/-- **The state with two marks `p`, `q` of different colours and one far companion `g`** (`SevenLastHomeInMarks.Moored` with `Mates`); the other companion `f` is not one of the two marks. -/
structure Tied (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g p q : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  mates : Mates r α c b b' l l' f g X t
  held : Held r α c b l t
  lead' : Rises r α c b b' l l' p q X φ t ∨ Held r α c b' l' t
  mp : Mark r α c X p t
  mq : Mark r α c X q t
  ne : w.1.col p ≠ w.1.col q
  fp : f ≠ p
  fq : f ≠ q

theorem Tied.pair (S : Tied r α c b b' l l' f g p q X φ t) : Pair (plc r α c t) w.1.col X p q := ⟨S.mp.inn.foll, S.mq.inn.foll, S.ne, S.mp.place, S.mq.place⟩

theorem Tied.no_home (S : Tied r α c b b' l l' f g p q X φ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  exact S.pair.apart ((h p S.mp.inn).trans (h q S.mq.inn).symm)

/-- What the leaders see while `l'` is up at `φ`. -/
theorem Tied.sight (D : Duo r α c e b b' l l') (S : Tied r α c b b' l l' f g p q X φ t) (R : Rises r α c b b' l l' p q X φ t) : Sight3 r α c (φ + 1 / 3) t :=
  ⟨fun k hk => by linarith [(S.mates.ceil k hk).1, R.high], ⟨f, S.mates.inf.1, by linarith [S.mates.sf.1, row_deep (w := w) X f, R.high]⟩, ⟨p, q, S.mp.inn, S.mq.inn, S.ne⟩, ⟨b', l', D.lead' t, R.up.high.1, R.up.inn⟩⟩

/-- **One event of the state**: the state again, or `l'` has left its base outwards. -/
theorem Tied.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : Tied r α c b b' l l' f g p q X φ t) :
    Tied r α c b b' l l' f g p q X φ (t + 1) ∨ ∃ Y, Off r α c b b' Y l l' f (t + 1) := by
  have D := O.duo
  have hH := S.no_home
  have M := S.pair
  have C := S.mates
  have ndist : ∀ {k'}, Mark r α c X k' t → g ≠ k' := fun M h => by
    subst h; linarith [C.ag.2, M.aim.1]
  have col : ∀ {k}, Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).1 = (plc r α c t k).1 := fun hk => D.column (t + 1) hk
  have tm : ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → Team (plc r α c t) w.1.col e := fun out => team_le D fun β P hP => not_lt.1 fun h => out ⟨β, P, hP, h⟩
  have on : ∀ {β P}, Leads (plc r α c t) β P → 0 ≤ offs β (plc r α c t P).1 → ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t P).1 = β := fun {β P} hP h0 out => by
    have hb := SevenRowGroups.ne_zero D.n5 D.even hP.1
    exact SevenReturns.offs_inj hb (by rw [offs_base hb]; exact le_antisymm (not_lt.1 fun h => out ⟨β, P, hP, h⟩) h0)
  -- a mark that looks
  have look : ∀ p q, f ≠ p → Mark r α c X p t → Pair (plc r α c t) w.1.col X p q → (¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2) →
      Mark r α c X p (t + 1) := fun p q fp m M ins => mark_next D m fun hl => by
    by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
    · obtain ⟨β, P, hP, h⟩ := out
      rw [SevenLastInsideOld.out_still O ht m.inn (D.look hl).2.2 hP h]; exact m.place
    by_cases h' : (plc r α c t l').1 = b'
    · have home : ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun β P hP => by
        rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [on hP S.held.1 out, h']
      exact look_mark (tm out) D.even n8 (O.no_wait ht) hH home M m.firm (fun k hk => (C.ceil k (inner_of (tm out) hk)).1) C.ne C.inf.1.foll C.ing.1.foll (D.lead' t).1
        C.inf.2 C.ing.2 fp (ndist m) C.sf.1 C.ag.1 (D.look hl).2.2
    · exact ins out h' hl
  rcases S.lead' with R | H'
  · -- `l'` is up
    have V := S.sight D R
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := R.up
    have hφ : φ ≤ (plc r α c t l').2 := by linarith
    have C' := C.next D n8 fun i hi hl => up_reads O n8 ht hH (fun k hk => (C.ceil k hk).1) ⟨b', l', D.lead' t, R.high.trans hφ⟩ hi hl
    have ins : ∀ p, f ≠ p → Mark r α c X p t → (Own b (plc r α c t p).1 ∨ (Own b' (plc r α c t p).1 ∧ X - deep (plc r α c t) w.1.col b' p ≤ φ ∧ ∃ q, q ≠ p ∧ (Foll w.1.n (plc r α c t q).1 ∧ Own b (plc r α c t q).1) ∧ Band w.1.col X q (plc r α c t q).2)) →
        ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2 := fun p fp m kin out off' hl =>
      look_inside (tm out) D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) S.held.1 hφ R.high off' ⟨C.inf.1.foll, C.inf.2⟩ fp C.sf.1 m.inn.foll m.place kin (D.look hl).2.2
    have mp := look p q S.fp S.mp M (ins p S.fp S.mp (R.op.imp id fun ⟨h1, h2⟩ => ⟨h1, h2, q, fun h => S.ne (by rw [h]), ⟨S.mq.inn.foll, R.oq⟩, S.mq.place⟩))
    have mq := look q p S.fq S.mq M.symm (ins q S.fq S.mq (.inl R.oq))
    have held := S.held.next O.symm ht V
    have rim := V.rim D.symm R.rim
    rcases R.up.next O ht V with h | ⟨a1, a2, a3⟩ | ⟨-, -, h⟩
    · refine .inl ⟨C', held, .inl ⟨h, R.high, rim, by rw [col S.mq.inn]; exact R.oq, ?_⟩, mp, mq, S.ne, S.fp, S.fq⟩
      rw [col S.mp.inn, deep_at D S.mp.inn]; exact R.op
    · have := row_deep (w := w) X f
      have := R.high
      exact .inr ⟨_, a1, rim, C'.inf.1, ⟨by linarith [C'.sf.1], by linarith [C'.sf.2]⟩, .inl ⟨rfl, a3⟩⟩
    · exact .inl ⟨C', held, .inr h, mp, mq, S.ne, S.fp, S.fq⟩
  · -- both leaders are home or outside
    have home : ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun out β P hP => by
      rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [on hP S.held.1 out, on hP H'.1 out]
    have C' := C.next D n8 fun i hi hl => by
      by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
      · obtain ⟨β, P, hP, h⟩ := out
        exact .inl (by rw [SevenLastInsideOld.out_still O ht hi (D.look hl).2.2 hP h])
      · exact .inr ⟨home out, tm out, fun a Y V => by linarith [(read_near M V C.ne C.inf.1.foll C.ing.1.foll C.sf.1 C.ag.1).1]⟩
    have no : ∀ p, ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2 := fun p out h => absurd (on (D.lead' t) H'.1 out) h
    have good : ∀ {β P}, Leads (plc r α c t) β P → Snd w.1.col (plc r α c t) P → r.Looks t P → (tgt r α c (t + 1) P).1 = β := fun {β P} hP hS hl => by
      have out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
        rintro ⟨β', P', hP', h⟩
        exact SevenMixed.out_not_snd hP' h (SevenRowGroups.ne_zero D.n5 D.even hP'.1) P hS
      exact lead_stays (tm out) D.even (O.no_wait ht) (home out) M (fun k hk => (C.ceil k (inner_of (tm out) hk)).1) hP (D.look hl).2.2 hS
    exact .inl ⟨C', held_next D.symm hH S.held (good (D.lead t)), .inr (held_next D hH H' (good (D.lead' t))), look p q S.fp S.mp M (no p), look q p S.fq S.mq M.symm (no q), S.ne, S.fp, S.fq⟩

/-- **`g` sunk: nobody but `g` can have a good view**, or a leader is outside. -/
theorem Tied.shut (D : Duo r α c e b b' l l') (S : Tied r α c b b' l l' f g p q X φ t) (L : (plc r α c t g).2 < rowOf w.1.col X g - 7 / 12) :
    (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) ∨ (Team (plc r α c t) w.1.col e ∧ ShutBut (plc r α c t) w.1.col g) := by
  by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
  · exact .inl out
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β P hP => not_lt.1 fun h => out ⟨β, P, hP, h⟩
  refine .inr ⟨tm, ?_⟩
  rcases S.lead' with R | H'
  · exact but_of_high tm D.even (D.lead' t) (by linarith [R.up.high.1, R.high]) S.mates.ing.1.foll L
  refine but_of_marks tm D.even (fun β P hP => ?_) S.pair S.mates.ing.1.foll L
  have h1 : offs β (plc r α c t P).1 ≤ 0 := not_lt.1 fun h => out ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm h1 S.held.1)
  · exact SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm h1 H'.1)

/-- **`g` sunk: `l'` has no good view, and `f` stays where it is when it looks.** -/
theorem Tied.still (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (S : Tied r α c b b' l l' f g p q X φ t) (L : (plc r α c t g).2 < rowOf w.1.col X g - 7 / 12) :
    ¬ Snd w.1.col (plc r α c t) l' ∧ (r.Looks t f → tgt r α c (t + 1) f = plc r α c t f) := by
  have D := O.duo
  rcases S.shut D L with ⟨β, P, hP, h⟩ | ⟨tm, h⟩
  · exact ⟨SevenMixed.out_not_snd hP h (SevenRowGroups.ne_zero D.n5 D.even hP.1) l', fun hl => SevenLastInsideOld.out_still O ht S.mates.inf.1 (D.look hl).2.2 hP h⟩
  refine ⟨h.not_snd fun h' => tm.not_foll (D.lead' t) (h' ▸ S.mates.ing.1.foll), fun hl => ?_⟩
  refine (SevenLastBadInside.gate tm (O.no_wait ht) S.no_home S.mates.inf.1.foll (D.look hl).2.2).resolve_right ?_
  rintro ⟨c', hc, cf, Ξ, hS⟩
  exact h f c' _ Ξ S.mates.ne hc cf hS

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
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastManyEightRest (Off restEpochs)
open SevenLastHomeInPerchThree (Up Held Aims Shallow row_deep nearer)
open SevenLastHomeInFallen (Mark Marked)
open SevenLastHomeInMarks (deep Nearest Rises keep_low aim_floor PerchMarks InPerchMarks HomePerchMarks over_or_perchMarks over_or_homePerchMarks)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j f g k p q : Fin w.1.n} {s t u v T N J : ℕ}

/-- **The state with two marks and one far companion does not last**: `1 + restEpochs J N` epochs, and the start is over. -/
theorem Tied.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Tied r α c b b' l l' f g p q X φ t) (hE : r.EpochsBetween (1 + restEpochs J N) t T) : False := by
  have D := O.duo
  have hE : r.EpochsBetween (1 + (1 + (J + (N + 2 + 1) + 1))) t T := epochs_fewer hE (by unfold restEpochs SevenLastAloneAfter.darkEpochs; omega)
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨z, ⟨z', E', hz⟩, hE⟩ := epochs_add 1 hE
  have hz : z' ≤ z := hz
  have hzT := epochs_le hE
  obtain ⟨vg, g1, g2, -, g4, -⟩ := SevenLooseCut.next_look D E g
  obtain ⟨vf, f1, f2, -, f4, f5⟩ := SevenLooseCut.next_look D E' f
  have main : ∀ τ, t ≤ τ → τ ≤ T → (Tied r α c b b' l l' f g p q X φ τ ∧ (vg ≤ τ → (plc r α c τ g).2 < rowOf w.1.col X g - 7 / 12)) ∨ ∃ Y, Off r α c b b' Y l l' f τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      refine fun _ => .inl ⟨S, fun h => ?_⟩
      obtain rfl := le_antisymm h g1
      rw [g4]; exact S.mates.ag.2
    | succ τ hτ ih =>
      intro hT
      rcases ih (by omega) with ⟨S', l1⟩ | ⟨Y, F⟩
      · exact (S'.next O n8 (by omega)).imp (fun S₁ => ⟨S₁, fun h => keep_low D h g4 S.mates.ag.2 S'.mates.ag.2 l1⟩) id
      · exact .inr ⟨Y, F.next O (by omega)⟩
  have dark : ∀ τ, vf ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l' ∧ (r.Looks τ f → tgt r α c (τ + 1) f = plc r α c τ f) := fun τ h1 h2 => by
    rcases main τ (by omega) h2 with ⟨S', l1⟩ | ⟨Y, F⟩
    · exact ⟨S'.no_home, S'.still O h2 (l1 (by omega))⟩
    · exact ⟨F.no_home O h2, (F.blind D).not_snd D l', fun hl => ((F.blind D).stay O h2 (F.no_home O h2) F.inn).trans (D.look hl).1⟩
  -- `f` rests from its look at `vf` on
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
  exact SevenLastHomeAlone.blind_over (g := f) (v := vf) (y := (tgt r α c u f).2) O hH hN hJ (D.inner 0 S.mates.inf.1) (fun τ h1 h2 => (dark τ h1 h2).1) (fun τ h1 h2 _ => (dark τ h1 h2).2.1)
    (fun τ h1 h2 => by obtain ⟨h3, h4⟩ := rest τ h1 h2; rw [h3, h4]; exact ⟨rfl, rfl⟩) (epochs_earlier (by omega) hE)

/-- **Two marks off the companions**: marks `p`, `q` of different colours, `q` in the half of `l`, and `p` there too or `p = j`. -/
def Clear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ p q, Mark r α c X p t ∧ Mark r α c X q t ∧ w.1.col p ≠ w.1.col q ∧ (p = j ∨ Own b (plc r α c t p).1) ∧ Own b (plc r α c t q).1

/-- **What two marks at `t` without `Clear` mean**: a companion of `j` is itself one of the marks, exactly on its row for `X` and with its target not under it, so it is shallow. -/
theorem marked_not_clear (D : Duo r α c e b b' l l') (h : Perch r α c b b' l l' j X t) (M : Marked r α c X t) (no : ¬ Clear r α c b j X t) :
    ∃ f ∈ halfOf (plc r α c t) b', f ≠ j ∧ Mark r α c X f t ∧ (plc r α c t f).2 = rowOf w.1.col X f := by
  obtain ⟨p, q, hp, hq, ne⟩ := M
  by_contra hn
  have who : ∀ p, Mark r α c X p t → p = j ∨ Own b (plc r α c t p).1 := fun p m => by
    rcases SevenLastCaseOne.half_own D (plc r α c t p).1 with ho | ho
    · exact .inr ho
    · refine .inl (by_contra fun pj => hn ⟨p, mem_half.2 ⟨m.inn.foll, ho⟩, pj, m, ?_⟩)
      have h1 : (plc r α c t p).2 - rowOf w.1.col X p ≤ 0 := by
        rcases h.mates p (mem_half.2 ⟨m.inn.foll, ho⟩) pj with h1 | ⟨⟨-, h1⟩, -⟩
        · exact h1.le
        · exact h1.le
      linarith [m.place.1]
  rcases who q hq with rfl | oq
  · exact no ⟨q, p, hq, hp, ne.symm, .inl rfl, (who p hp).resolve_left fun h => ne (by rw [h])⟩
  · exact no ⟨p, q, hp, hq, ne, who p hp, oq⟩

/-- **What is left of `Shallow`, a condition on the state at `t`**: there are no two marks off the companions; or **every** companion of `j` is shallow; or `l` looks at `t`, has not the colour of `j`, and is of the colour of a shallow companion that it may call across. -/
def Stalled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ¬ Clear r α c b j X t ∨ (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → rowOf w.1.col X f - 7 / 12 ≤ (tgt r α c t f).2) ∨
    (r.Looks t l ∧ w.1.col l ≠ w.1.col j ∧ ∃ f ∈ halfOf (plc r α c t) b', f ≠ j ∧ rowOf w.1.col X f - 7 / 12 ≤ (tgt r α c t f).2 ∧ Nearest r α c b l f t)

/-- **`Perch` with a shallow companion and not `Stalled`: impossible in a run that is not over up to `T`.** -/
theorem shallow_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (sh : Shallow r α c b' j X t) (st' : ¬ Stalled r α c b b' l j X t) : False := by
  have D := O.duo
  obtain ⟨n1, n2⟩ := not_or.1 st'
  obtain ⟨n2, n3⟩ := not_or.1 n2
  obtain ⟨p, q, hp, hq, ne, op, oq⟩ := not_not.1 n1
  push Not at n2
  obtain ⟨g, hg, gj, lg⟩ := n2
  obtain ⟨f, hf, fj, lf⟩ := sh
  have fg : f ≠ g := fun h => by subst h; linarith
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have inn : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Inner w.1.n (plc r α c t k).1 := fun hk => inner_of tm (mem_half.1 hk).1
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  have gp : ∀ (x : Fin w.1.n → ℝ × ℝ) k, gap w.1.col x X k = (x k).2 - rowOf w.1.col X k := fun _ _ => rfl
  have low : ∀ k ∈ halfOf (plc r α c t) b', k ≠ j → (plc r α c t k).2 ≤ rowOf w.1.col X k := fun k hk kj => by
    have h1 : gap w.1.col (plc r α c t) X k ≤ 0 := by
      rcases h.mates k hk kj with h1 | ⟨⟨-, h1⟩, -⟩
      · exact h1.le
      · exact h1.le
    rw [gp] at h1; linarith
  have rows : ∀ k ∈ halfOf (plc r α c t) b, (plc r α c t k).2 = rowOf w.1.col X k := fun k hk => by
    have := (h.rows k hk).1
    rw [gp] at this; linarith
  have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => by
    have h1 := row_deep (w := w) X k
    rcases SevenLastCaseOne.half_own D (plc r α c t k).1 with ho | ho
    · linarith [rows k (mem_half.2 ⟨hk.foll, ho⟩)]
    · by_cases kj : k = j
      · have := h.up.2.2
        rw [gp] at this
        rw [kj] at h1 ⊢; linarith
      · linarith [low k (mem_half.2 ⟨hk.foll, ho⟩) kj]
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  -- `l` cannot call `f` across
  have own : ¬ Nearest r α c b l f t := fun hc => by
    have cj : w.1.col l ≠ w.1.col j := fun h1 => by
      have := nearer D.even (D.lead t).1 (D.lead' t).1 D.ne (tm.onCol (mem_half.1 hf).1) (tm.onCol (mem_half.1 h.mem).1) (h.last f hf fj)
      exact absurd (hc.2 j (Ne.symm fj) (inn h.mem) (h1.symm.trans hc.1.symm)) (not_le.2 this)
    exact n3 ⟨h.hue.resolve_left cj, cj, f, hf, fj, lf, hc⟩
  have other : ∀ {k}, Own b (plc r α c t k).1 → f ≠ k := fun ok h1 => by
    subst h1; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hf).1) ok (mem_half.1 hf).2)
  have C : Mates r α c b b' l l' f g X t := ⟨⟨inn hf, (mem_half.1 hf).2⟩, ⟨inn hg, (mem_half.1 hg).2⟩, fg, fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩,
    ⟨low f hf fj, (sink f (inn hf)).trans (low f hf fj)⟩, own, ⟨low g hg gj, lg⟩, fun k hk ok => .inl ?_⟩
  swap
  · have h1 := rows k (mem_half.2 ⟨hk.foll, ok⟩)
    exact ⟨h1.le, (sink k hk).trans h1.le⟩
  have G := SevenLastHomeInside.signs_of tm D.even (D.lead' t).1
  have r1 := rk_pos (mem_palette w.1.col j)
  have r2 := rk_le (palette w.1.col) (w.1.col j)
  have d1 : deep (plc r α c t) w.1.col b' j ≤ 1 / 3 := G.third h.mem r1 r2
  have d0 : 0 < deep (plc r α c t) w.1.col b' j := (G.pos j h.mem _ r1 r2).2.1
  have floor := aim_floor O n8 hH hN K st first hE home' inw h.mem h.last
  rw [h.level] at floor
  have up : Up r α c b' (X - deep (plc r α c t) w.1.col b' j + 1 / 3) l' t := ⟨⟨by rw [h.level]; linarith, by linarith⟩, o'.le, .inl inw.le⟩
  refine Tied.ends (φ := X - deep (plc r α c t) w.1.col b' j) O n8 hH hN hJ ⟨C, ⟨o.ge, h.aim⟩, .inl ⟨up, by linarith, fun h => by linarith, oq, ?_⟩, hp, hq, ne, ?_, other oq⟩ hE'
  · rcases op with rfl | ho
    · exact .inr ⟨(mem_half.1 h.mem).2, le_rfl⟩
    · exact .inl ho
  · rcases op with rfl | ho
    exacts [fj, other ho]

/-! ## 4. What is left -/

/-- **What is left of `Perch`**: `PerchMarks`, and if a companion is `Shallow`, then `Stalled`. -/
def PerchStalled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop :=
  PerchMarks r α c b b' l l' j X t T ∧ (Shallow r α c b' j X t → Stalled r α c b b' l j X t)

/-- **`Perch` at a first last step: over in time or `PerchStalled`**, every even `n ≥ 8`, any number of colours, any colour of `l`. -/
theorem over_or_perchStalled (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + (1 + restEpochs J N)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchStalled r α c b b' l l' j X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ⟨(over_or_perchMarks D n8 hF hH hN hJ K st first hE hE' home home' inw h).resolve_left hO, fun sh => by_contra fun no => ?_⟩
  exact shallow_ends O n8 hH hN hJ K st first hE (epochs_fewer hE' (by omega)) home home' inw h sh no

/-- **What is left with the target of `l'` strictly inside**: `InPerchMarks` with `PerchStalled` for `PerchMarks`. -/
structure InPerchStalled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchStalled r α c b b' l l' j X t T)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomePerchStalled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchStalled r α c b b' l l' X t T)

/-- It is part of `HomePerchMarks`. -/
theorem HomePerchStalled.marks (h : HomePerchStalled r α c b b' l l' t T) : HomePerchMarks r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.1⟩⟩⟩]

/-- `HomePerchMarks` at the first last step: over in time or `HomePerchStalled`. -/
theorem over_or_stalled (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + (1 + restEpochs J N)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchMarks r α c b b' l l' t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchStalled r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, -⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchStalled D n8 hF hH hN hJ K st first hE hE' home home' h.old.old.old.old.old.old.old.old.old.inw hP).imp id fun h5 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩

/-- **Case B with both leaders home, the residual with `InPerchStalled` for `InPerchMarks`.** -/
theorem over_or_homePerchStalled (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchStalled r α c b b' l l' t T ∨ HomePerchStalled r α c b' b l' l t T := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + (1 + restEpochs J N)) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  rcases over_or_homePerchMarks D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_stalled D n8 hF hH hN hJ K st first E1 E2 home home' h).imp id .inl
  · exact (over_or_stalled D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E1 E2 home' home h).imp id .inr

end time

end SevenLastHomeInShallow

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
