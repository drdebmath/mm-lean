module

public import MobilityMatters.Survey.Separation.Async.SevenLastTrueLeft

/-!
# Even teams, case C2 with the true colour: two leaders of different colours do not occur, every even `n ≥ 8`, two colours

Hub task 7811, after 7802 (`SevenLastTrueLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

## Results

`t` is the first last step after a time `s₀` at which all robots rest; `g` is the follower that is called at `t`; it reads the level `X` and its own, true colour.  In case C2 the followers with a target at most `1/4` off their
rows under `X` have one colour only (`¬ TwoHues`), and some target is `3/4` or more under its row.

1. **C2 with the true colour does not occur with two leaders of different colours** (`no_mixed`), in a run that is not over in time.  The depth `3/4` is not used.
2. So **C2 with the true colour ends the start in time**, whatever colours the leaders have (`over_of_hue`): for two leaders of one colour this is `SevenLastTrueLeft.over_of_true` and `SevenLastTrueLeft.no_call`.
3. So **from a rest the start is over in time, or `Bare` holds** (`over_or_bare`, and `start_or_bare` from the start of a run): case C is closed, and only (A) and (B) are left: no follower is called at `t` with all leaders at
   home, or a leader has its target off its base column.  The number of epochs is `SevenLastManyStates.statesEpochs`, as in 7796 and 7802.

## The proof

Let `a` be the colour of `g` and of the leader `l` with the base `b`; the leader `l'` with the base `b'` has the other colour.

* **The state at `t`** (`Facts`, `facts_of`).  If `g` moves, all followers of the other colour are exactly on their rows: `look_settled`, or `SevenLastManyLeader.gate_reads` if `g` is off its row itself.  `¬ TwoHues` then puts their
  targets more than `1/4` under the rows, so each of them was called after `s₀`.  There is one, since each colour has two robots.  A follower of the colour `a` off its row is the closest of its colour to `b`, and it calls `l`, not `l'`; so
  `l'` is exactly on `X`, `X - 3/2` or `X - 5/2` (`place_of`, `place_other`).
* **Rank `1` for `a`** (`not_one`).  In a half with a follower `m` of the other colour, `m` is the nearest one, and the others rest on `X - 3/2` (`lone_half`).  By `SevenLastTrueLeft.alone_home` the leader of this half is strictly
  between `X - 7/4` and `X - 3/2`, and the gate of `g` allows no such place.
* **Rank `2` for `a`** (`not_two`).  The half of `l` has a follower of the colour `a`, so those across are exactly on `X - 5/2`.
  * *`l'` is not under `X - 1/3`* (`high_two`).  Else all but the nearest one of its half rest on `X - 5/2` since `s₀`.  Then each follower of the other colour was called at the level `X`; at this call `l'` was not under `X - 1/3`
    (`call_lead`), and it stays so high (`keep_high`).
  * *`l'` is under `X`.*  `g` does not go to its signal height, for this needs `l'` on `X - 3/2`.  So `g` is under its row, and some call had a level under `X`; `l'` is not above this level.
  * Both together leave no place for `l'`.
* **Why both leaders are near the level of a call** (`call_lead`).  In a final phase all followers would be right for what the called follower reads, and its leader on the ray of the follower itself; so it would stand on the row to
  which it is sent, and not move.  So the gate is that of a service, and there each leader is at most `1/3` under the level.

**Proof and computation.**  All theorems are proofs in Lean; nothing depends on a computation.  Before the proof a solver (z3) was run on facts of the state at `t` for 8, 10 and 12 robots.  With the facts of 7802 only it found states
for rank `2`; with more facts it found none, but these facts were not complete (a leader can also come home by a sideways stop on its base column).  So its answer is no evidence for the theorem.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.
*Sizes* is `hH : Low` with `hN` (and `hJ`, where named): `H` bounds the heights, `N` and `J` are large enough.  *Halves* is `S`, `S' : Side`: the two halves of the run in numbers from `s₀` to `t`.  *Rest* is `s₀ ≤ t`, `still` (all robots
rest at `s₀`).  *Home* is `home` (the leaders are on their base columns at `t`).  *Called* is `call` (`g` is called at `t`) and `V : Views` (`g` reads its own colour and `X`).  *Before* is `JK` (`Indoors`, and with `LooseOrder` where
named, from `s₀` to `t`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`start_or_bare`** | Duo, `8 ≤ n`, `hF : IsFrame`, Sizes with `hJ`, `card` (two colours), `W` (no leader outside at time `0`), `hE` (`statesEpochs` epochs) | PROVED here, over time; the second alternative is OPEN |
| **`over_or_bare`** | Duo, `8 ≤ n`, `hF : IsFrame`, Sizes with `hJ`, `card`, `K : RestRooted` at `s`, `hE` (`statesEpochs` epochs) | PROVED here, over time; the second alternative is OPEN |
| **`over_of_hue`** | Duo, `8 ≤ n`, `hF : IsFrame`, Sizes with `hJ`, `card`, Rest, Before with `LooseOrder`, `first` (no last step from `s₀` to before `t`), Home with the targets too, Called, `nt` (`¬ TwoHues`), `hE` (`afterEpochs + N + 3` epochs from `t`) | PROVED here, over time |
| **`no_mixed`** | Open, `8 ≤ n`, Sizes, `card`, Rest, Before with `LooseOrder`, `first`, Home, Called, `nt`, `mixed` (the leaders have different colours), `hE` (`N + 3` epochs from `t`); the conclusion is `False` | PROVED here, over time |
| `no_mixed_left` | the same, with `hl`, `hl'` (`l` has the colour of `g`, `l'` has not) for `mixed` | PROVED here, over time |
| `not_two` | Open, `8 ≤ n`, `card`, `t ≤ T`, Rest, Halves, Before, Home, Called, `Fc : Facts`, `hl`, `hl'`, `rg` (rank `2` for the colour of `g`); the conclusion is `False` | PROVED here, over time |
| `not_one` | the same without `hl`, `hl'`, and `rg` for rank `1`; the conclusion is `False` | PROVED here, over time |
| `high_two` | Open, `8 ≤ n`, `card`, `t ≤ T`, Rest, Halves, Before, `Fc : Facts`, `rg` (rank `2`), `inn'` (the followers of the colour of `g` in the half of `l'` are on their rows) | PROVED here, over time |
| `lone_half` | Open, `8 ≤ n`, `card`, `t ≤ T`, Rest, Halves, Before, `hβ` (a base), `Fc : Facts`, `rg` (rank `1`), `h0` (`l'` is at home), `hm`, `cm` (`m` is in its half and has not the colour of `g`) | PROVED here, over time |
| `facts_of` | Open, `8 ≤ n`, `card`, `t ≤ T`, `JK` (`Indoors` at `t`), Home, `sink` (no target above its place), Called, `nt`, `hl`, `hl'` | PROVED here, one time |
| `place_of` | Open, `8 ≤ n`, `card`, `t ≤ T`, `JK` (`Indoors` at `t`), Home, Called, `Fc : Facts`, `hp` (a leader) | PROVED here, one time |
| `place_other` | Duo, `Fc : Facts`, `h` (the conclusion of `place_of` for `l'`), `tm : Team` | PROVED here, one time |
| `call_lead` | Open, `8 ≤ n`, `card`, `t ≤ T`, Halves, `s₀ ≤ x < t`, Before, `hf`, `hc` (a follower of the half of `l'` is called at `x`) | PROVED here, over time |
| `keep_high` | `F : Flow` (one half in numbers), `s₀ ≤ x ≤ t`, `hq`, `flat`, `rq` (a follower of rank `2` rests at `R`), `hv` (the leader is at `R + 13/6` or higher at `x`) | PROVED here, numbers over time |
| `look_settled` | `h : Team`, `n` even, `hi` (a follower), `hT : Turn`, `home` | PROVED here, one view |
| `rank_other`, `below_eq` | `card`, and the colours of two robots that the statement names | PROVED here, numbers |

`Facts` and `Bare` are definitions.  `no_mixed` says that its hypotheses do not occur together.  That those of `over_of_hue` do occur together in some run is not checked in Lean (7802 has such a run by hand, with two leaders of one
colour).  `Open` and `SevenLastManyPlaces.over_of_places` with enough epochs contradict each other; this is how `over_or_bare` uses them.

## Not covered here

* **The cases A and B of `Bare`**: (A) no follower is called at `t` with all leaders on their base columns, so the last step is one of a leader; (B) some leader has its target off its base column.  Nothing is proved about them, not even
  that they occur.
* **Three or more colours**: `card` is used throughout.
* Runs that start with a leader outside, or from a state that is not `RestRooted`; a start with pending moves of the leaders.
* C2 at a last step that is not the first one after a rest.
* Even teams of 4 or 6 robots, odd teams, and what comes after the start is over (`Over` is not separation).
* So neither the whole start of the program nor Theorem 2 for the revision is proved, and no run that is never over is given.  The printed program of the paper is not formalised here.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals on p. 188), of which this is a revision.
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

namespace SevenLastTrueMixed

/-! ## 1. The look of a follower: the others must be right -/

section look

open SevenMixed (Turn)
open SevenLastFalls (Views)
open SevenLooseHalt (inner_of)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- **What a look of a follower asks of the others** (`SevenLastDown.look_why` does not say it): if it does not stay and does not go towards the row of the colour that it takes for its own, all followers of the other
colours are exactly on their rows. -/
theorem look_settled (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ((∀ f, f ≠ i → Foll n (x f).1 → col f ≠ a → gap col x X f = 0) ∨ ∃ β : ℝ, z.2 = (x i).2 + β * (row X (rk (palette col) a) - (x i).2)) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have V : Views col x i a (X + (x i).2) := by
    refine ⟨ha, fun f hfi hf => ?_, ?_⟩
    · have h1 := hP _ (mem hfi) hf
      rw [offs f] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = col f := hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offs f] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc, fun hc => hC.2.1 _ own hi hc⟩
    · have h1 := hP _ own hi
      rw [offi] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = a := hLg _ own hi β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offi] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc⟩
  have right : Three.Settled n (palette col) W X a → ∀ f, f ≠ i → Foll n (x f).1 → col f ≠ a → gap col x (X + (x i).2) f = 0 := fun st f hfi hf hc => by
    have h1 : (lower (x i).2 x f).2 = row X (rk (palette col) (col f)) := st.2 _ (mem hfi) hf hc
    rw [← offs f]; unfold off
    exact sub_eq_zero.2 h1
  rcases hS with ⟨-, ⟨st, -⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · exact .inr ⟨a, _, V, .inl (right st)⟩
  · exact .inl (stay ht)
  · exact .inr ⟨a, _, V, .inr ⟨β, by have := aim 0 (by rw [ht, add_zero]); rwa [add_zero] at this⟩⟩

end look

/-! ## 2. What a call says of both leaders -/

section calls

open SevenLooseCut (inA)
open SevenSeenService (halfOf mem_half below far sigD same_half)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastHomeInside (ptC ptS Flow Cal Move)
open SevenLastBadInside (Shown gate svc_foll reach_ge others_of)
open SevenLastManyStates (Side Rung Pair same_point level_own level_other reach_le sees_of_gate called_level)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q ν ν' : Fin w.1.n} {s₀ s t u x T N J : ℕ} {B H X : ℝ}

/-- **A call at `x` of a follower `f` of the half of `l'`**, before the first last step: at the level `Y` of the call *both* leaders are at most `1/3` under `Y`.  `SevenLastManyStates.called_level` bounds them only from
above.  The reason for the leader `l` of the other half: the gate of `f` is that of a service, because in a final phase `f` would stand on the very row to which it is sent. -/
theorem call_lead (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t) (h0 : s₀ ≤ x) (h1 : x < t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (hf : f ∈ halfOf (plc r α c s₀) b') (hc : SevenLooseCut.Called r α c x f) :
    ∃ Y, (∀ q ∈ halfOf (plc r α c s₀) b', q ≠ f → (plc r α c x q).2 = Y ∨ (plc r α c x q).2 = Y - below w.1.col q) ∧ (plc r α c x f).2 ≤ Y ∧ Y - 1 / 3 ≤ (plc r α c x l').2 ∧ Y - 1 / 3 ≤ (plc r α c x l).2 ∧
      (∀ q ∈ halfOf (plc r α c s₀) b, (plc r α c x q).2 = Y ∨ (plc r α c x q).2 = Y - below w.1.col q ∨ (Y - below w.1.col q ≤ (plc r α c x q).2 ∧
        ∀ q' ∈ halfOf (plc r α c s₀) b, q' ≠ q → (plc r α c x q').2 = Y ∨ (plc r α c x q').2 = Y - below w.1.col q')) ∧
      ((plc r α c t l').2 ≤ Y ∨ Pair r α c b' ν' s₀ x Y) ∧ ((plc r α c t l).2 ≤ Y ∨ Pair r α c b ν s₀ x Y) := by
  have D := O.duo
  obtain ⟨hi, hlk, hz⟩ := hc
  obtain ⟨e0, e1, hT⟩ := D.look hlk
  have F := S'.flow
  have G := S.flow
  have nz : (tgt r α c (x + 1) f).2 ≠ (tgt r α c x f).2 := by
    have := SevenLastManyTrue.height_ne D (t := x + 1) (D.inner (x + 1) hi) (by rw [e1]; exact hz)
    rwa [e1, ← e0] at this
  obtain ⟨Y, k, k1, k2, p1, p2, oth, near, le, land⟩ := (F.foll x h0 h1 f hf).resolve_left nz
  have hin := (JK x h0 h1.le).all D
  have tm := SevenLoosePending.team_le D hin
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl (h0.trans h1.le)).all D)
  have colm : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ → (plc r α c x q).1 = (plc r α c s₀ q).1 := fun {γ q} hq => D.column x fun β hβ hw => tm₀.not_foll ⟨hβ, hw⟩ (mem_half.1 hq).1
  have hh : ∀ γ, halfOf (plc r α c x) γ = halfOf (plc r α c s₀) γ := fun γ => by ext q; rw [same_half tm₀ tm, mem_half]
  obtain ⟨c0, c1, c2⟩ := F.sg.pos f hf k k1 k2
  have c3 := F.sg.third hf k1 k2
  have h0' := O.duo.b0'
  have ins : offs b' (plc r α c x l').1 < 0 := by linarith
  have nh : (plc r α c x l').1 ≠ b' := fun h => by rw [h, offs_base h0'] at ins; exact lt_irrefl _ ins
  obtain ⟨d, hd, hdf, X₀, hG⟩ := (gate tm (O.no_wait (h1.le.trans tT)) (SevenLooseOver.no_home hin D.even D.n5) hi.foll hT).resolve_left hz
  have bel : ∀ q, (3 / 2 : ℝ) ≤ below w.1.col q := fun q => by
    have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col q) := SevenLastBadInside.rank_ge w.1.col q
    unfold below; linarith
  have V := sees_of_gate (ν := ν) tm D.even n8 (D.lead x) (D.lead' x) D.ne ins (JK x h0 h1.le).1.1 (by rw [hh]; exact hf) hd hdf hG (Ξ := Y) (by linarith) (by linarith)
    (fun q hq hqf => oth q (by rwa [hh] at hq) hqf) (by rw [hh]; exact G.mem) (fun q hq hne => by
      rw [hh] at hq
      have := G.min q hq hne
      unfold far at this ⊢
      rwa [colm hq, colm G.mem])
  have V' : SevenLastManyStates.Sees (halfOf (plc r α c s₀) b) (inA w.1.col (plc r α c s₀) b) (sigD w.1.col (plc r α c s₀) b) (below w.1.col) ν Y (fun g => (plc r α c x g).2) (-offs b (plc r α c x l).1) (plc r α c x l).2 := by
    have num : ∀ q ∈ halfOf (plc r α c s₀) b, _ := fun q hq => SevenLoosePending.sigNum_eq (col := w.1.col) (b := b) (colm hq)
    obtain ⟨v1, v2, v3⟩ := V
    rw [(num ν G.mem).1, (num ν G.mem).2] at v2
    refine ⟨v1, v2, fun q hq => ?_⟩
    have := v3 q (by rw [hh]; exact hq)
    rwa [(num q hq).1, (num q hq).2] at this
  obtain ⟨q₁, q₂, q12, q1f, q2f, ⟨f1, o1⟩, f2, o2⟩ := others_of tm D.even n8 (D.lead' x).1 f
  have mh : ∀ {q}, Foll w.1.n (plc r α c x q).1 → Own b' (plc r α c x q).1 → q ∈ halfOf (plc r α c s₀) b' := fun h h' => by rw [← hh]; exact mem_half.2 ⟨h, h'⟩
  -- the gate of `f` is that of a service, and its level is `Y`
  have low : Y - 1 / 3 ≤ (plc r α c x l).2 := by
    rcases hG with hI | hF
    · have R' := hI.2.2 b' (D.lead' x).1 _ (Shown.mem l') (D.lead' x).2
      have r1 : X₀ - 1 / 3 ≤ (plc r α c x l').2 - (plc r α c x f).2 := reach_ge R'
      have r2 : (plc r α c x l').2 - (plc r α c x f).2 ≤ X₀ := reach_le tm D.even (D.lead' x).1 hd R'
      have r3 : X₀ - 1 / 3 ≤ (plc r α c x l).2 - (plc r α c x f).2 := reach_ge (hI.2.2 b (D.lead x).1 _ (Shown.mem l) (D.lead x).2)
      have key : ∀ q, q ≠ f → Foll w.1.n (plc r α c x q).1 → Own b' (plc r α c x q).1 → X₀ + (plc r α c x f).2 = Y ∨ plc r α c x l' = signalFor w.1.col (plc r α c x) b' (X₀ + (plc r α c x f).2) q := fun q hq hqf hqo => by
        have rq := bel q
        have rb : rowOf w.1.col (X₀ + (plc r α c x f).2) q = X₀ + (plc r α c x f).2 - below w.1.col q := by unfold rowOf row below; ring
        have h1 : (plc r α c x q).2 = Y ∨ (plc r α c x q).2 = Y - below w.1.col q := oth q (mh hqf hqo) hq
        rcases svc_foll (hdf q hq hqf) hqf hI with h | h | ⟨β, p, hp, h2, h3, -⟩
        · left; rcases h1 with h1 | h1 <;> linarith
        · rw [rb] at h; left; rcases h1 with h1 | h1 <;> linarith
        · obtain rfl := own_unique hp.1 (D.lead' x).1 (tm.onCol hqf) h2 hqo
          obtain rfl := tm.lead_one hp (D.lead' x)
          exact .inr h3
      have eY : X₀ + (plc r α c x f).2 = Y := by
        rcases key q₁ q1f f1 o1 with h | h
        · exact h
        rcases key q₂ q2f f2 o2 with h' | h'
        · exact h'
        exact absurd (tm.signal_inj (Ξ := X₀ + (plc r α c x f).2) (D.lead' x).1 f1 o1 f2 o2 zero_le_one le_rfl (by rw [onWay_one, ← h, h'])).2 q12
      linarith
    · exfalso
      obtain ⟨all, hR⟩ : (∀ q ∈ Shown (plc r α c x) d (plc r α c x f).2, Foll w.1.n q.1.1 → Right (palette w.1.col) X₀ q) ∧
          Reach w.1.n (palette w.1.col) (Shown (plc r α c x) d (plc r α c x f).2) b' X₀ ((plc r α c x l').1, (plc r α c x l').2 - (plc r α c x f).2) := by
        rcases hF.2 b' (D.lead' x).1 _ (Shown.mem l') (D.lead' x).2 with h | h | h | ⟨h, h1 | h1⟩
        · exact absurd h.2.1 nh
        · exact absurd (congrArg Prod.fst h) nh
        · exact absurd h.1 nh
        · exact ⟨h, h1⟩
        · exact absurd h1.2.1 nh
      have r1 : X₀ - 1 / 3 ≤ (plc r α c x l').2 - (plc r α c x f).2 := reach_ge hR
      have r2 : (plc r α c x l').2 - (plc r α c x f).2 ≤ X₀ := reach_le tm D.even (D.lead' x).1 hd hR
      have eY : X₀ + (plc r α c x f).2 = Y := by
        have h : (plc r α c x q₁).2 - (plc r α c x f).2 = row X₀ (rk (palette w.1.col) (d q₁)) := all _ (Shown.mem q₁) f1
        rw [hdf q₁ q1f f1] at h
        have rq := bel q₁
        have h : (plc r α c x q₁).2 = X₀ + (plc r α c x f).2 - below w.1.col q₁ := by unfold row at h; unfold below; linarith
        have h1 : (plc r α c x q₁).2 = Y ∨ (plc r α c x q₁).2 = Y - below w.1.col q₁ := oth q₁ (mh f1 o1) q1f
        rcases h1 with h1 | h1 <;> linarith
      rcases hR with h | ⟨q, hq, hqf, hqo, ⟨s, s0, s1, e1, e2⟩, -⟩
      · exact nh (congrArg Prod.fst h)
      obtain ⟨j, rfl⟩ := Shown.ex hq
      have hj : j ∈ halfOf (plc r α c s₀) b' := mh hqf hqo
      obtain ⟨k', hk'⟩ : ∃ k', k' = rk (palette w.1.col) (d j) := ⟨_, rfl⟩
      have a1 : 1 ≤ k' := hk' ▸ rk_pos (hd j)
      have a2 : k' ≤ (palette w.1.col).card := hk' ▸ rk_le _ _
      have e1 : (plc r α c x l').1 - b' = s * ((sig w.1.n (palette w.1.col).card b' X₀ (plc r α c x j).1 k').1 - b') := by rw [hk']; exact e1
      have e2 : (plc r α c x l').2 - (plc r α c x f).2 - X₀ = s * ((sig w.1.n (palette w.1.col).card b' X₀ (plc r α c x j).1 k').2 - X₀) := by rw [hk']; exact e2
      have cC : ptC (plc r α c s₀) w.1.col b' j k' = -offs b' (sig w.1.n (palette w.1.col).card b' X₀ (plc r α c x j).1 k').1 := by unfold ptC; rw [colm hj]; rfl
      have cS : ptS (plc r α c s₀) w.1.col b' j k' = X₀ - (sig w.1.n (palette w.1.col).card b' X₀ (plc r α c x j).1 k').2 := by unfold ptS sig; rw [colm hj]; ring
      have g1 : ptC (plc r α c s₀) w.1.col b' f k = s * ptC (plc r α c s₀) w.1.col b' j k' := by
        rw [← p1, cC, show (plc r α c x l').1 = b' + s * ((sig w.1.n (palette w.1.col).card b' X₀ (plc r α c x j).1 k').1 - b') by linarith, SevenReturns.offs_mix h0', offs_base h0']; ring
      have g2 : ptS (plc r α c s₀) w.1.col b' f k = s * ptS (plc r α c s₀) w.1.col b' j k' := by rw [cS]; linarith
      obtain ⟨-, -, c2'⟩ := F.sg.pos j hj k' a1 a2
      have s2 : s ^ 2 = 1 := by rw [g1, g2] at c2; linear_combination 9 * c2 - 9 * s ^ 2 * c2'
      have s1 : s = 1 := by nlinarith
      rw [s1, one_mul] at g1
      obtain ⟨rfl, rfl⟩ := same_point F.fan F.sg hf hj k1 k2 a1 a2 g1
      have h : (plc r α c x f).2 - (plc r α c x f).2 = row X₀ (rk (palette w.1.col) (d f)) := all _ (Shown.mem f) hqf
      rw [← hk'] at h; unfold row at h
      have h2 : (tgt r α c (x + 1) f).2 ≤ (plc r α c (x + 1) f).2 := F.sink (x + 1) (by omega) h1 f hf
      have h3 : (plc r α c (x + 1) f).2 ≤ (plc r α c x f).2 := (F.fall x h0 h1 f hf).1
      have h4 : Y - (k + 1 / 2) ≤ (tgt r α c (x + 1) f).2 := land
      exact nz (by rw [e0]; linarith)
  obtain ⟨q, hq⟩ := S.ex
  obtain ⟨q', hq'⟩ := S'.ex
  refine ⟨Y, oth, le, by linarith, low, fun q hq => ?_, ?_, ?_⟩
  · rcases V'.2.2 q hq with h | h | ⟨h, -, h', -⟩
    · exact .inl h
    · exact .inr (.inl h)
    refine .inr (.inr ⟨h, fun q' hq' ne => ?_⟩)
    rcases V'.2.2 q' hq' with h1 | h1 | ⟨-, -, h1, -⟩
    · exact .inl h1
    · exact .inr h1
    · -- the leader is on one signal point only
      have h2 := h1.symm.trans h'
      rw [(G.sg.own q hq).1, (G.sg.own q' hq').1] at h2
      exact absurd (same_point G.fan G.sg hq' hq (G.sg.rk1 q' hq') (G.sg.rkM q' hq') (G.sg.rk1 q hq) (G.sg.rkM q hq) h2).1 ne
  · exact level_own F card S'.three hq' h0 h1 hf k1 k2 p1 p2 oth near le land |>.imp_right fun ⟨j, h1, h2, h3, h4, h5, h6⟩ => ⟨j, h1, h2, h3, h4, h5, h6⟩
  · exact level_other G card S.three hq h0 h1.le V' |>.imp_right fun ⟨j, h1, h2, h3, h4, h5, h6⟩ => ⟨j, h1, h2, h3, h4, h5, h6⟩

/-- **A leader that is `5/2 - 1/3` or more above a resting follower of rank `2` of its half stays so high**: each ray that it can follow then has the same level, and it cannot dive. -/
theorem keep_high {n : ℕ} {H I : Finset (Fin n)} {A d ρ κ : Fin n → ℝ} {rnk : Fin n → ℕ} {M : ℕ} {C E : Fin n → ℕ → ℝ} {ν q : Fin n} {y z : ℕ → Fin n → ℝ} {P v P' v' : ℕ → ℝ} {R : ℝ}
    (F : Flow H I A d ρ κ rnk M C E ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (xt : x ≤ t) (hq : q ∈ H) (flat : ∀ w, s₀ ≤ w → w ≤ t → y w q = R) (rq : ρ q = 5 / 2) (hv : R + 13 / 6 ≤ v x) : R + 13 / 6 ≤ v t := by
  have ray : ∀ {g s s' X₁ v₁ v₂}, g ∈ H → 0 ≤ s → s ≤ 1 → 0 ≤ s' → s' ≤ 1 → v₁ = X₁ - s * d g → v₂ = X₁ - s' * d g → (R = X₁ ∨ R = X₁ - 5 / 2) → (R + 13 / 6 ≤ v₁ ∨ R + 13 / 6 ≤ v₂) → R + 13 / 6 ≤ v₂ := by
    intro g s s' X₁ v₁ v₂ hg a1 a2 a3 a4 e1 e2 h h'
    obtain ⟨n1, n2⟩ := F.ray_near hg (X := X₁) a1 a2
    obtain ⟨n3, n4⟩ := F.ray_near hg (X := X₁) a3 a4
    rcases h with h | h
    · exfalso; rcases h' with h' | h' <;> linarith
    · linarith
  have start : R + 13 / 6 ≤ v' x := by
    rcases F.leg h0 xt with ⟨⟨-, h⟩, -⟩ | ⟨w₀, w1, w2, -, mv, way⟩
    · rw [h]; exact hv
    obtain ⟨γ, g0, g1, -, e, -⟩ := way x w2.le le_rfl
    have hv' : R + 13 / 6 ≤ v w₀ ∨ R + 13 / 6 ≤ v' x := by
      by_contra h
      push Not at h
      have := SevenLastManyAfter.mix_dn' g0 g1 h.1 h.2
      linarith
    rcases mv with ⟨-, h⟩ | ⟨X₁, g, hg, s, s', s0, s1, s0', s1', ⟨-, a2⟩, ⟨-, a4⟩, all, -⟩ | ⟨h, -⟩ | ⟨-, h, h'⟩
    · rw [h] at hv' ⊢; exact hv'.elim id id
    · exact ray hg s0 s1 s0' s1' a2 a4 (by rw [← flat w₀ w1 (by omega), ← rq]; exact all q hq) hv'
    · rw [h] at hv' ⊢; exact hv'.elim id id
    · exfalso
      have := h' q (F.sub hq)
      rw [flat w₀ w1 (by omega)] at this
      rcases hv' with h1 | h1 <;> linarith
  suffices ∀ w, x ≤ w → w ≤ t → R + 13 / 6 ≤ v w ∧ R + 13 / 6 ≤ v' w from (this t xt le_rfl).1
  intro w hw
  induction w, hw using Nat.le_induction with
  | base => exact fun _ => ⟨hv, start⟩
  | succ w hw ih =>
    intro h1
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases F.lead w (by omega) h1 with ⟨⟨-, e2⟩, γ, g0, g1, -, e4⟩ | ⟨⟨-, e2⟩, -, mv⟩
    · rw [e2, e4]; exact ⟨SevenLastManyAfter.mix_up g0 g1 i1 i2, i2⟩
    rw [e2]
    refine ⟨i1, ?_⟩
    rcases mv with ⟨-, h⟩ | ⟨X₁, g, hg, s, s', s0, s1, s0', s1', ⟨-, a2⟩, ⟨-, a4⟩, all, -⟩ | ⟨h, -⟩ | ⟨-, h, h'⟩
    · rw [h]; exact i1
    · exact ray hg s0 s1 s0' s1' a2 a4 (by rw [← flat w (by omega) (by omega), ← rq]; exact all q hq) (.inl i1)
    · rw [h]; exact i1
    · exfalso
      have := h' q (F.sub hq)
      rw [flat w (by omega) (by omega)] at this
      linarith

end calls

/-! ## 3. The state at the last step -/

section state

open SevenLooseCut (inA)
open SevenSeenService (halfOf mem_half below far sigD same_half)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastFalls (Views)
open SevenLastBadInside (gate)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side pending_call)
open SevenLastManyLeader (Sent Twin Level levels hue lift closest_one reads_one gate_reads)
open SevenLastTrueLeft (unsent alone_home gate_exact)
open SevenLastHomeInside (closer)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k m p q ν ν' : Fin w.1.n} {s₀ s t u x T N J : ℕ} {B H X : ℝ}

/-- **The followers at `t`**, for the level `X` and the colour of `g`; `β` is the base of the leader of this colour.  The followers of the other colour are exactly on their rows and were sent more than `1/4` under them; one of the
colour of `g` that is off its row is the closest of them to `β`, under the row in the half of `β` and above it across. -/
structure Facts (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  mu : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j ≠ w.1.col g → (plc r α c t j).2 = X - below w.1.col j ∧ (tgt r α c t j).2 < X - below w.1.col j - 1 / 4
  near : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col g → |(plc r α c t j).2 - (X - below w.1.col j)| ≤ 1 / 4
  off : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col g → (plc r α c t j).2 ≠ X - below w.1.col j →
    (((plc r α c t j).2 < X - below w.1.col j ∧ Own β (plc r α c t j).1) ∨ (X - below w.1.col j < (plc r α c t j).2 ∧ ¬ Own β (plc r α c t j).1)) ∧
      ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col g → |(plc r α c t j).1 - β| ≤ |(plc r α c t k).1 - β|
  ex : ∃ j, Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ w.1.col g

/-- The ranks of two colours. -/
theorem rank_other (card : (palette w.1.col).card = 2) (h : w.1.col j ≠ w.1.col g) :
    (below w.1.col g = 3 / 2 ∧ below w.1.col j = 5 / 2 ∧ rk (palette w.1.col) (w.1.col g) = 1) ∨ (below w.1.col g = 5 / 2 ∧ below w.1.col j = 3 / 2 ∧ rk (palette w.1.col) (w.1.col g) = 2 ∧ rk (palette w.1.col) (w.1.col j) = 1) := by
  have h1 := rk_pos (mem_palette w.1.col g)
  have h2 := rk_le (palette w.1.col) (w.1.col g)
  have h3 := rk_pos (mem_palette w.1.col j)
  have h4 := rk_le (palette w.1.col) (w.1.col j)
  have h5 : rk (palette w.1.col) (w.1.col j) ≠ rk (palette w.1.col) (w.1.col g) := fun h' => h (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) h')
  rw [card] at h2 h4
  unfold below
  rcases (by omega : (rk (palette w.1.col) (w.1.col g) = 1 ∧ rk (palette w.1.col) (w.1.col j) = 2) ∨ (rk (palette w.1.col) (w.1.col g) = 2 ∧ rk (palette w.1.col) (w.1.col j) = 1)) with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · left; rw [a1, a2]; norm_num
  · right; rw [a1, a2]; norm_num

/-- Followers of one colour have rows of one height. -/
theorem below_eq (h : w.1.col j = w.1.col g) : below w.1.col j = below w.1.col g := by unfold below; rw [h]

/-- **`Facts` holds at a last step in case C2 with the true colour, if the leaders have different colours**: `l` has the colour of `g`. -/
theorem facts_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (JK : Indoors r α c b b' l l' t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (sink : SevenLoosePending.AllSink r α c t) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (nt : ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t))
    (hl : w.1.col l = w.1.col g) (hl' : w.1.col l' ≠ w.1.col g) : Facts r α c b g X t := by
  have D := O.duo
  have tm := SevenLoosePending.team_le D (JK.all D)
  have hgi := call.1
  obtain ⟨eg, -, hT⟩ := D.look call.2.1
  have hne : (tgt r α c (t + 1) g).2 ≠ (plc r α c t g).2 := fun h => call.2.2 (Prod.ext (by
    have hcy : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    exact (Settle.inner_at D.n5 hcy (Settle.same_inner D.n5 (D.cells t) hcy hgi)).trans (Settle.inner_at D.n5 (D.cells t) hgi).symm) h)
  have row_eq : ∀ j, rowOf w.1.col X j = X - below w.1.col j := fun j => rfl
  have gap_eq : ∀ j, gap w.1.col (plc r α c t) X j = (plc r α c t j).2 - (X - below w.1.col j) := fun j => rfl
  have ld : ∀ {β p}, Leads (plc r α c t) β p → w.1.col p = w.1.col g → β = b ∧ p = l := fun {β p} hp hc => by
    rcases D.third hp with h | ⟨-, rfl⟩
    · exact h
    · exact absurd hc hl'
  -- the other colour is right
  have right : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j ≠ w.1.col g → (plc r α c t j).2 = X - below w.1.col j := fun j hj hc => by
    have jg : j ≠ g := fun h => hc (by rw [h])
    rcases look_settled tm D.even hgi.foll hT home with h | ⟨a', X', V', hw⟩
    · exact absurd h call.2.2
    obtain ⟨rfl, rfl⟩ := reads_one tm D.even n8 V' V
    rcases hw with hw | ⟨γ, hz⟩
    · have := hw j jg hj.foll hc
      rw [gap_eq] at this; linarith
    · obtain ⟨d, hd, hdf, X₀, hG⟩ := (gate tm (O.no_wait tT) (SevenLooseOver.no_home (JK.all D) D.even D.n5) hgi.foll hT).resolve_left call.2.2
      have one := (gate_reads tm D.even n8 card home hgi.foll hd hdf hG V).1
      by_contra h
      have hug : hue w.1.col g (w.1.col g) g = w.1.col g := by unfold hue; simp
      have huj : hue w.1.col g (w.1.col g) j = w.1.col j := by unfold hue; rw [ite_eq_right jg]
      refine hc ?_
      rw [← hug, ← huj]
      refine one j g hj.foll hgi.foll (fun h' => h ?_) fun h' => hne ?_
      · unfold lift at h'; rw [huj] at h'; unfold below; linarith
      · unfold lift at h'; rw [hug] at h'
        rw [hz]; unfold row
        rw [show X' - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) - (plc r α c t g).2 = 0 by linarith]; ring
  have g_on : g ∉ offRows r α c X t := fun h => by
    have h1 := (mem_off.1 h).2
    rw [eg] at h1
    exact absurd V.own.1 (not_le.2 h1)
  refine ⟨fun j hj hc => ⟨right j hj hc, ?_⟩, fun j hj hc => ?_, fun j hj hc h => ?_, ?_⟩
  · by_contra h
    refine nt ⟨j, g, ⟨fun h1 => ?_, hj⟩, ⟨g_on, hgi⟩, hc⟩
    have h1 := (mem_off.1 h1).2
    have h2 := sink j hj
    rw [right j hj hc] at h2
    rw [row_eq] at h1
    exact absurd h1 (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
  · by_cases jg : j = g
    · rw [jg]; exact V.own.1
    · exact (V.others j jg hj.foll).1
  · by_cases jg : j = g
    · subst jg
      obtain ⟨β, p, hp, hpc, tw, hk⟩ := V.own.2 (fun h' => h (by unfold row at h'; unfold below; linarith))
      obtain ⟨rfl, rfl⟩ := ld hp hpc
      refine ⟨tw.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩, fun k hk' hc' => ?_⟩
      · have := h.1; unfold row at this; unfold below; linarith
      · have := h.1; unfold row at this; unfold below; linarith
      · by_cases kj : k = j
        · rw [kj]
        · exact hk k kj hk'.foll hc'
    · obtain ⟨β, p, hp, hpc, tw, hk, hkg⟩ := (V.others j jg hj.foll).2 (fun h' => h (by rw [gap_eq] at h'; linarith))
      obtain ⟨rfl, rfl⟩ := ld hp (hpc.trans hc)
      rw [gap_eq] at tw
      refine ⟨tw.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨by linarith [h.1], h.2⟩, fun k hk' hc' => ?_⟩
      by_cases kg : k = g
      · rw [kg]; exact hkg hc.symm
      · exact hk k kg hk'.foll (hc'.trans hc.symm)
  · obtain ⟨p', h1, h2⟩ := w.2.2.2 l'
    refine ⟨p', fun β hβ hw => ?_, by rw [h2]; exact hl'⟩
    rcases D.third ⟨hβ, hw⟩ with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h] at h2; exact hl' (h2.symm.trans hl)
    · exact h1 h

/-- **Where a leader is when the gate of `g` is open**: at the level, on a row, or a follower of the colour of `g` gives it a full signal. -/
theorem place_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (JK : Indoors r α c b b' l l' t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (Fc : Facts r α c β g X t) {γ : ℝ} (hp : Leads (plc r α c t) γ p) :
    (plc r α c t p).2 = X ∨ (plc r α c t p).2 = X - 3 / 2 ∨ (plc r α c t p).2 = X - 5 / 2 ∨ ∃ k, Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = w.1.col g ∧ (Own γ (plc r α c t k).1 → (plc r α c t k).2 = X - below w.1.col k - 1 / 4) ∧
      (¬ Own γ (plc r α c t k).1 → (plc r α c t k).2 = X - below w.1.col k + 1 / 4) := by
  have D := O.duo
  have tm := SevenLoosePending.team_le D (JK.all D)
  have hgi := call.1
  obtain ⟨-, -, hT⟩ := D.look call.2.1
  obtain ⟨d, hd, hdf, X₀, hG⟩ := (gate tm (O.no_wait tT) (SevenLooseOver.no_home (JK.all D) D.even D.n5) hgi.foll hT).resolve_left call.2.2
  have hu : ∀ j, hue w.1.col g (w.1.col g) j = w.1.col j := fun j => by unfold hue; split_ifs with h; exacts [by rw [h], rfl]
  have hlift : ∀ j, lift (plc r α c t) w.1.col g (w.1.col g) X j = (plc r α c t j).2 - (X - below w.1.col j) := fun j => by unfold lift; rw [hu]; rfl
  obtain ⟨i, hi, hia⟩ := Fc.ex
  have place := gate_exact tm D.even n8 card home hgi.foll hd hdf hG V fun d hd => by
    by_cases h : d = w.1.col g
    · exact ⟨g, hgi.foll, by rw [hu, h]⟩
    · refine ⟨i, hi.foll, (hu i).trans ?_⟩
      by_contra h1
      have h2 : ({w.1.col g, w.1.col i, d} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [mem_palette _ _, mem_palette _ _, hd]
      have h3 := Finset.card_le_card h2
      rw [card, Finset.card_eq_three.2 ⟨w.1.col g, w.1.col i, d, fun h => hia h.symm, fun h' => h h'.symm, h1, rfl⟩] at h3
      omega
  rcases place _ _ hp with h | h | h | ⟨k, hk, h1, h2, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  have hk := SevenLooseHalt.inner_of tm hk
  rw [hlift] at h1 h2
  refine .inr (.inr (.inr ⟨k, hk, ?_, fun h => by linarith [h1 h], fun h => by linarith [h2 h]⟩))
  by_contra hc
  have h3 := (Fc.mu k hk hc).1
  by_cases h : Own γ (plc r α c t k).1
  · linarith [h1 h]
  · linarith [h2 h]

/-- **The leader of the other colour is on one of three heights**: a follower that is off its row gives no signal to it. -/
theorem place_other (D : Duo r α c e b b' l l') (Fc : Facts r α c b g X t)
    (h : (plc r α c t l').2 = X ∨ (plc r α c t l').2 = X - 3 / 2 ∨ (plc r α c t l').2 = X - 5 / 2 ∨ ∃ k, Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = w.1.col g ∧ (Own b' (plc r α c t k).1 → (plc r α c t k).2 = X - below w.1.col k - 1 / 4) ∧
      (¬ Own b' (plc r α c t k).1 → (plc r α c t k).2 = X - below w.1.col k + 1 / 4)) (tm : Team (plc r α c t) w.1.col e) :
    (plc r α c t l').2 = X ∨ (plc r α c t l').2 = X - 3 / 2 ∨ (plc r α c t l').2 = X - 5 / 2 := by
  rcases h with h | h | h | ⟨k, hk, hc, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  exfalso
  by_cases h : Own b' (plc r α c t k).1
  · have h3 := h1 h
    rcases (Fc.off k hk hc (by linarith)).1 with ⟨-, h4⟩ | ⟨h4, -⟩
    · exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hk.foll) h4 h)
    · linarith
  · have h3 := h2 h
    rcases (Fc.off k hk hc (by linarith)).1 with ⟨h4, -⟩ | ⟨-, h4⟩
    · linarith
    · exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 h4 h)

/-- **Rank `1` for the colour of `g`**: a half with a follower `m` of the other colour has no second one, all others are exactly on their rows, and its leader is strictly between `X - 7/4` and `X - 3/2`. -/
theorem lone_half (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (hβ : Base w.1.n β) (Fc : Facts r α c β g X t) (rg : below w.1.col g = 3 / 2) (h0 : (plc r α c t l').1 = b')
    (hm : m ∈ halfOf (plc r α c s₀) b') (cm : w.1.col m ≠ w.1.col g) :
    (∀ k ∈ halfOf (plc r α c s₀) b', k ≠ m → w.1.col k = w.1.col g ∧ (plc r α c t k).2 = X - 3 / 2) ∧ X - 7 / 4 < (plc r α c t l').2 ∧ (plc r α c t l').2 < X - 3 / 2 := by
  have D := O.duo
  have F := S'.flow
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).all D)
  have hinn : ∀ {γ}, ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) γ, Inner w.1.n (plc r α c v q).1 := fun {γ} v _ _ q hq => D.inner v (SevenLooseHalt.inner_of tm₀ (mem_half.1 hq).1)
  obtain ⟨q₂, lv, rs⟩ := levels O n8 card tT st S S' JK still
  have mu : ∀ {j}, w.1.col j ≠ w.1.col g → below w.1.col j = 5 / 2 := fun h => by
    rcases rank_other card h with h | h
    · exact h.2.1
    · linarith [h.1]
  have sent : ∀ {j}, j ∈ halfOf (plc r α c s₀) b' → w.1.col j ≠ w.1.col g → Sent r α c s₀ t j := fun {j} hj hc => by
    by_contra h
    obtain ⟨h1, h2⟩ := Fc.mu j (hinn t st le_rfl j hj) hc
    rw [rs j hj h] at h2; linarith
  have bd : ∀ {j}, Inner w.1.n (plc r α c t j).1 → X - below w.1.col j - 1 / 4 ≤ (plc r α c t j).2 := fun {j} hj => by
    by_cases hc : w.1.col j = w.1.col g
    · have := (abs_le.1 (Fc.near j hj hc)).1; linarith
    · linarith [(Fc.mu j hj hc).1]
  -- a follower of the other colour is the nearest one
  have first : ∀ {j}, j ∈ halfOf (plc r α c s₀) b' → w.1.col j ≠ w.1.col g → j = ν' := fun {j} hj hc => by
    by_contra h
    obtain ⟨Y, L⟩ := lv j hj (sent hj hc)
    have h1 := L.near ν' F.mem (F.min j hj h)
    have h2 := bd (hinn t st le_rfl ν' F.mem)
    have h3 := (Fc.mu j (hinn t st le_rfl j hj) hc).2
    rw [mu hc] at h3
    linarith [L.tgt]
  obtain rfl := first hm cm
  have ym := Fc.mu m (hinn t st le_rfl m hm) cm
  rw [mu cm] at ym
  have la : ∀ {k}, k ∈ halfOf (plc r α c s₀) b' → k ≠ m → w.1.col k = w.1.col g ∧ ¬ Sent r α c s₀ t k := fun {k} hk km => by
    refine ⟨by_contra fun h => km (first hk h), fun h => ?_⟩
    obtain ⟨Y, L⟩ := lv k hk h
    have h1 := L.near m F.mem (F.min k hk km)
    rw [mu cm] at h1
    linarith [L.top km]
  obtain ⟨Y, L⟩ := lv m hm (sent hm cm)
  have atY : ∀ {k}, k ∈ halfOf (plc r α c s₀) b' → k ≠ m → (plc r α c t k).2 = Y := fun {k} hk km => by
    obtain ⟨h1, h2⟩ := la hk km
    have h3 := bd (hinn t st le_rfl k hk)
    rw [below_eq h1, rg] at h3
    rcases L.oth k hk km with h | h | h
    · exact absurd h h2
    · exact h
    · rw [below_eq h1, rg] at h; linarith [L.tgt]
  have exact' : ∀ {k}, k ∈ halfOf (plc r α c s₀) b' → k ≠ m → (plc r α c t k).2 = X - 3 / 2 := fun {k} hk km => by
    obtain ⟨j, hj, jm, jk⟩ := S'.three k hk km
    have ck := (la hk km).1
    have cj := (la hj jm).1
    have ik := hinn t st le_rfl k hk
    have ij := hinn t st le_rfl j hj
    by_contra h
    have h1 := (Fc.off k ik ck (by rw [below_eq ck, rg]; exact h)).2 j ij cj
    have h2 := (Fc.off j ij cj (by rw [below_eq cj, rg, atY hj jm, ← atY hk km]; exact h)).2 k ik ck
    exact jk (closest_one tm D.even hβ ij.foll ik.foll h2 h1)
  refine ⟨fun k hk km => ⟨(la hk km).1, exact' hk km⟩, ?_⟩
  refine alone_home O n8 card tT st S S' JK still hinn (fun q hq => ?_) (fun q hq => ?_) (fun k hk km => ?_) (mu cm) (by linarith) ym.1 h0
  · have hi := SevenLooseHalves.mem_folls.1 hq
    by_cases h : Own b (plc r α c s₀ q).1
    · exact .inl (mem_half.2 ⟨hi.foll, h⟩)
    · exact .inr (mem_half.2 ⟨hi.foll, by_contra fun h' => D.ne (not_own_one (D.lead s₀).1 (D.lead' s₀).1 h h')⟩)
  · have hi := D.inner t (SevenLooseHalves.mem_folls.1 hq)
    by_cases hc : w.1.col q = w.1.col g
    · have := bd hi; rw [below_eq hc, rg] at this; linarith
    · have := (Fc.mu q hi hc).1; rw [mu hc] at this; linarith
  · obtain ⟨h1, h2⟩ := la hk km
    exact ⟨h2, rs k hk h2, exact' hk km, (below_eq h1).trans rg⟩

/-- **Rank `1` for the colour of `g` is impossible** if only one leader has this colour. -/
theorem not_one (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g)
    (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (Fc : Facts r α c b g X t) (rg : below w.1.col g = 3 / 2) : False := by
  have D := O.duo
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).all D)
  have hh : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ ↔ Foll w.1.n (plc r α c t q).1 ∧ Own γ (plc r α c t q).1 := same_half tm₀ tm
  obtain ⟨j, hj, cj⟩ := Fc.ex
  by_cases h : Own b' (plc r α c t j).1
  · obtain ⟨-, h1, h2⟩ := lone_half O n8 card tT st S S' JK still (D.lead t).1 Fc rg (home _ _ (D.lead' t)) (hh.2 ⟨hj.foll, h⟩) cj
    rcases place_other D Fc (place_of O n8 card tT (JK t st le_rfl) home call V Fc (D.lead' t)) tm with h | h | h <;> linarith
  · have hjb : j ∈ halfOf (plc r α c s₀) b := hh.2 ⟨hj.foll, by_contra fun h' => D.ne (not_own_one (D.lead t).1 (D.lead' t).1 h' h)⟩
    obtain ⟨h0, h1, h2⟩ := lone_half O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still (D.lead t).1 Fc rg (home _ _ (D.lead t)) hjb cj
    rcases place_of O n8 card tT (JK t st le_rfl) home call V Fc (D.lead t) with h | h | h | ⟨k, hk, ck, h3, h4⟩
    · linarith
    · linarith
    · linarith
    rw [below_eq ck, rg] at h3 h4
    by_cases ho : Own b (plc r α c t k).1
    · have := (h0 k (hh.2 ⟨hk.foll, ho⟩) fun h => cj (by rw [← h]; exact ck)).2
      linarith [h3 ho]
    · obtain ⟨q, hq, qj⟩ : ∃ q ∈ halfOf (plc r α c s₀) b, q ≠ j := by
        obtain ⟨q, hq, qν⟩ := S.ex
        by_cases h : q = j
        · obtain ⟨f, h1, h2, h3⟩ := S.three q hq qν
          exact ⟨f, h1, by rw [← h]; exact h3⟩
        · exact ⟨q, hq, h⟩
      have hqt := hh.1 hq
      have hqi := SevenLooseHalt.inner_of tm hqt.1
      have h5 := (Fc.off k hk ck (by rw [below_eq ck, rg]; linarith [h4 ho])).2 q hqi (h0 q hq qj).1
      exact closer tm D.even (D.lead' t).1 (D.lead t).1 D.ne.symm ⟨hk, by_contra fun h' => D.ne (not_own_one (D.lead t).1 (D.lead' t).1 ho h')⟩ ⟨hqi, hqt.2⟩ h5

/-- **Rank `2` for the colour of `g`**: the leader `l'` of the other colour is at most `1/3` under the level `X`.  `inn'`: the followers of the colour of `g` in its half are exactly on their rows. -/
theorem high_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (Fc : Facts r α c β g X t) (rg : below w.1.col g = 5 / 2)
    (inn' : ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k = w.1.col g → (plc r α c t k).2 = X - 5 / 2) : X - 1 / 3 ≤ (plc r α c t l').2 := by
  have D := O.duo
  have F := S'.flow
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).all D)
  have hinn : ∀ {γ}, ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) γ, Inner w.1.n (plc r α c v q).1 := fun {γ} v _ _ q hq => D.inner v (SevenLooseHalt.inner_of tm₀ (mem_half.1 hq).1)
  obtain ⟨q₂, lv, rs⟩ := levels O n8 card tT st S S' JK still
  have mu : ∀ {j}, w.1.col j ≠ w.1.col g → below w.1.col j = 3 / 2 := fun h => by
    rcases rank_other card h with h | h
    · linarith [h.1]
    · exact h.2.1
  by_contra hlow
  push Not at hlow
  have yν : (plc r α c t ν').2 = X - below w.1.col ν' := by
    by_cases h : w.1.col ν' = w.1.col g
    · rw [below_eq h, rg]; exact inn' ν' F.mem h
    · exact (Fc.mu ν' (hinn t st le_rfl ν' F.mem) h).1
  -- nobody but the nearest one was called in this half
  have calm : ∀ {k}, k ∈ halfOf (plc r α c s₀) b' → k ≠ ν' → ¬ Sent r α c s₀ t k := fun {k} hk kν h => by
    obtain ⟨Y, L⟩ := lv k hk h
    have := L.low kν
    rw [yν] at this; linarith
  have flat : ∀ {k}, k ∈ halfOf (plc r α c s₀) b' → k ≠ ν' → w.1.col k = w.1.col g ∧ ∀ v, s₀ ≤ v → v ≤ t → (plc r α c v k).2 = X - 5 / 2 := fun {k} hk kν => by
    have h1 := calm hk kν
    have ck : w.1.col k = w.1.col g := by
      by_contra h
      obtain ⟨h2, h3⟩ := Fc.mu k (hinn t st le_rfl k hk) h
      rw [rs k hk h1] at h3; linarith
    exact ⟨ck, fun v h2 h3 => (unsent D S' still hinn hk h1 (rs k hk h1) h2 h3).trans (inn' k hk ck)⟩
  obtain ⟨q, hq, qν⟩ := S'.ex
  obtain ⟨cq, fq⟩ := flat hq qν
  have bq : below w.1.col q = 5 / 2 := (below_eq cq).trans rg
  -- the call of a follower of the other colour
  obtain ⟨j, hj, cj⟩ := Fc.ex
  obtain ⟨yj, zj⟩ := Fc.mu j hj cj
  rw [mu cj] at yj zj
  obtain ⟨x, x1, x2, x3, -⟩ := pending_call D st still hj fun h => by rw [h] at zj; linarith
  have high : X - 1 / 3 ≤ (plc r α c x l').2 := by
    by_cases ho : Own b' (plc r α c s₀ j).1
    · have hjb : j ∈ halfOf (plc r α c s₀) b' := mem_half.2 ⟨(D.inner s₀ hj).foll, ho⟩
      obtain ⟨Y, oth, le, h1, -⟩ := call_lead O n8 card tT S S' x1 x2 JK hjb x3
      have h2 : (plc r α c t j).2 ≤ (plc r α c x j).2 := F.anti hjb x1 x2.le le_rfl
      have h3 := oth q hq fun h => cj (by rw [← h]; exact cq)
      rw [fq x x1 x2.le, bq] at h3
      rcases h3 with h3 | h3 <;> linarith
    · have hjb : j ∈ halfOf (plc r α c s₀) b := mem_half.2 ⟨(D.inner s₀ hj).foll, by_contra fun h' => D.ne (not_own_one (D.lead s₀).1 (D.lead' s₀).1 h' ho)⟩
      obtain ⟨Y, -, le, -, h1, oth, -⟩ := call_lead O.symm n8 card tT S' S x1 x2 (fun v h1 h2 => (JK v h1 h2).symm) hjb x3
      have h2 : (plc r α c t j).2 ≤ (plc r α c x j).2 := S.flow.anti hjb x1 x2.le le_rfl
      obtain ⟨q', hq', qν', qq⟩ := S'.three q hq qν
      obtain ⟨cq', fq'⟩ := flat hq' qν'
      have h3 := oth q hq
      rw [fq x x1 x2.le, bq] at h3
      rcases h3 with h3 | h3 | ⟨-, h3⟩
      · linarith
      · linarith
      · have h3 := h3 q' hq' qq
        rw [fq' x x1 x2.le, below_eq cq', rg] at h3
        rcases h3 with h3 | h3 <;> linarith
  have := keep_high F x1 x2.le hq fq bq (by show X - 5 / 2 + 13 / 6 ≤ (plc r α c x l').2; linarith)
  have : X - 5 / 2 + 13 / 6 ≤ (plc r α c t l').2 := this
  linarith

/-- **Rank `2` for the colour of `g` is impossible** if only one leader has this colour. -/
theorem not_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g)
    (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (Fc : Facts r α c b g X t) (hl : w.1.col l = w.1.col g) (hl' : w.1.col l' ≠ w.1.col g) (rg : below w.1.col g = 5 / 2) : False := by
  have D := O.duo
  have F := S.flow
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).all D)
  have hh : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ ↔ Foll w.1.n (plc r α c t q).1 ∧ Own γ (plc r α c t q).1 := same_half tm₀ tm
  have hinn : ∀ {γ}, ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) γ, Inner w.1.n (plc r α c v q).1 := fun {γ} v _ _ q hq => D.inner v (SevenLooseHalt.inner_of tm₀ (mem_half.1 hq).1)
  have hgi := call.1
  obtain ⟨eg, -, hT⟩ := D.look call.2.1
  have hne : (tgt r α c (t + 1) g).2 ≠ (plc r α c t g).2 := fun h => call.2.2 (Prod.ext (by
    have hcy : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    exact (Settle.inner_at D.n5 hcy (Settle.same_inner D.n5 (D.cells t) hcy hgi)).trans (Settle.inner_at D.n5 (D.cells t) hgi).symm) h)
  obtain ⟨q₁, lv, rs⟩ := levels O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still
  have mu : ∀ {j}, w.1.col j ≠ w.1.col g → below w.1.col j = 3 / 2 := fun h => by
    rcases rank_other card h with h | h
    · linarith [h.1]
    · exact h.2.1
  have rg' : (rk (palette w.1.col) (w.1.col g) : ℝ) = 2 := by unfold below at rg; linarith
  -- the half of `l` has a follower of the colour of `g`
  obtain ⟨k₀, hk₀, ck₀⟩ : ∃ k ∈ halfOf (plc r α c s₀) b, w.1.col k = w.1.col g := by
    by_contra h
    push Not at h
    obtain ⟨k, hk, kν, kq⟩ : ∃ k ∈ halfOf (plc r α c s₀) b, k ≠ ν ∧ k ≠ q₁ := by
      obtain ⟨q, hq, qν⟩ := S.ex
      by_cases h : q = q₁
      · obtain ⟨f, h1, h2, h3⟩ := S.three q hq qν
        exact ⟨f, h1, h2, by rw [← h]; exact h3⟩
      · exact ⟨q, hq, qν, h⟩
    obtain ⟨h1, h2⟩ := Fc.mu k (hinn t st le_rfl k hk) (h k hk)
    obtain ⟨Y, L⟩ := lv k hk (by_contra fun h' => by rw [rs k hk h'] at h2; linarith)
    have h3 := L.near ν F.mem (F.min k hk kν)
    rw [(Fc.mu ν (hinn t st le_rfl ν F.mem) (h ν F.mem)).1] at h3
    linarith [L.wrong kν kq]
  have hk₀t := hh.1 hk₀
  have hk₀i := SevenLooseHalt.inner_of tm hk₀t.1
  have nob : ∀ {k}, Inner w.1.n (plc r α c t k).1 → ¬ Own b (plc r α c t k).1 → ¬ |(plc r α c t k).1 - b| ≤ |(plc r α c t k₀).1 - b| := fun {k} hk ho h =>
    closer tm D.even (D.lead' t).1 (D.lead t).1 D.ne.symm ⟨hk, by_contra fun h' => D.ne (not_own_one (D.lead t).1 (D.lead' t).1 ho h')⟩ ⟨hk₀i, hk₀t.2⟩ h
  have inn' : ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k = w.1.col g → (plc r α c t k).2 = X - 5 / 2 := fun k hk ck => by
    have hkt := hh.1 hk
    have hki := SevenLooseHalt.inner_of tm hkt.1
    by_contra h
    refine nob hki (fun h' => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hkt.1) h' hkt.2)) ((Fc.off k hki ck ?_).2 k₀ hk₀i ck₀)
    rw [below_eq ck, rg]; exact h
  have high := high_two O n8 card tT st S S' JK still Fc rg inn'
  -- `g` is in the half of `l` and under its row
  obtain ⟨og, lowg⟩ : Own b (plc r α c t g).1 ∧ (plc r α c t g).2 < X - 5 / 2 := by
    have off : (plc r α c t g).2 ≠ X - 5 / 2 → Own b (plc r α c t g).1 ∧ (plc r α c t g).2 < X - 5 / 2 := fun h => by
      have h1 := Fc.off g hgi rfl (by rw [rg]; exact h)
      rw [rg] at h1
      rcases h1 with ⟨⟨h2, h3⟩ | ⟨-, h3⟩, h4⟩
      · exact ⟨h3, h2⟩
      · exact absurd (h4 k₀ hk₀i ck₀) (nob hgi h3)
    obtain ⟨a', X', V', κ, s, -, -, hz, hw⟩ := (SevenLastDown.look_why tm D.even hgi.foll hT home).resolve_left call.2.2
    obtain ⟨rfl, rfl⟩ := reads_one tm D.even n8 V' V
    rcases hw with ⟨-, -, h⟩ | ⟨-, β, p, hp, hpc, h1, h2⟩ | ⟨rfl, -⟩
    · exfalso
      have lt : w.1.col l' < w.1.col g := lt_of_le_of_ne (not_lt.1 fun h' => by
        have h1 := rk_lt (mem_palette w.1.col l') h'
        have h2 := rk_le (palette w.1.col) (w.1.col l')
        have h3 : rk (palette w.1.col) (w.1.col g) = 2 := by exact_mod_cast rg'
        omega) hl'
      have h1 := h _ _ (D.lead' t) lt
      have h2 := mu hl'
      unfold row at h1; unfold below at h2
      linarith
    · exfalso
      obtain ⟨rfl, rfl⟩ : β = b ∧ p = l := by
        rcases D.third hp with h | ⟨-, rfl⟩
        · exact h
        · exact absurd hpc hl'
      refine nob hgi h1 ?_
      by_cases h : k₀ = g
      · rw [h]
      · exact h2 k₀ h hk₀t.1 ck₀
    · refine off fun h => hne ?_
      rw [hz]; unfold row
      rw [show X' - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) + 0 - (plc r α c t g).2 = 0 by rw [h, rg']; ring]; ring
  have hgb : g ∈ halfOf (plc r α c s₀) b := hh.2 ⟨hgi.foll, og⟩
  -- so some call had a lower level, and `l'` is not above it
  have yν : rk (palette w.1.col) (w.1.col ν') = 1 → (plc r α c t ν').2 = X - 3 / 2 := fun h => by
    have hc : w.1.col ν' ≠ w.1.col g := fun h' => by rw [h'] at h; rw [h] at rg'; norm_num at rg'
    rw [(Fc.mu ν' (hinn t st le_rfl ν' S'.flow.mem) hc).1, mu hc]
  have r1 : rk (palette w.1.col) (w.1.col ν') = 1 → below w.1.col ν' = 3 / 2 := fun h => by unfold below; rw [h]; norm_num
  have under : (plc r α c t l').2 < X := by
    by_cases hs : Sent r α c s₀ t g
    · obtain ⟨Y, L⟩ := lv g hgb hs
      have h1 := L.tgt
      rw [eg] at h1
      rcases L.lead with h | ⟨h, h2, -⟩
      · linarith
      · rw [yν h] at h2; linarith
    · have fg := fun v h1 h2 => unsent (v := v) D.symm S still hinn hgb hs (rs g hgb hs) h1 h2
      obtain ⟨j, hj, cj⟩ := Fc.ex
      have zj := Fc.mu j hj cj
      obtain ⟨x, x1, x2, x3, -⟩ := pending_call D st still hj fun h => by rw [h] at zj; linarith [zj.1, zj.2]
      have fin : ∀ {Y}, Y < X → ((plc r α c t l').2 ≤ Y ∨ SevenLastManyStates.Pair r α c b' ν' s₀ x Y) → (plc r α c t l').2 < X := fun {Y} hY h => by
        rcases h with h | ⟨-, -, -, h, -, h2, -⟩
        · linarith
        · have h3 : (plc r α c t ν').2 ≤ (plc r α c x ν').2 := S'.flow.anti S'.flow.mem x1 x2.le le_rfl
          rw [yν h, h2, r1 h] at h3; linarith
      by_cases ho : Own b' (plc r α c s₀ j).1
      · obtain ⟨Y, -, -, -, -, oth, h', -⟩ := call_lead O n8 card tT S S' x1 x2 JK (mem_half.2 ⟨(D.inner s₀ hj).foll, ho⟩) x3
        refine fin ?_ h'
        have h3 := oth g hgb
        rw [fg x x1 x2.le, rg] at h3
        rcases h3 with h3 | h3 | ⟨h3, -⟩ <;> linarith
      · obtain ⟨Y, oth, -, -, -, -, -, h'⟩ := call_lead O.symm n8 card tT S' S x1 x2 (fun v h1 h2 => (JK v h1 h2).symm)
          (mem_half.2 ⟨(D.inner s₀ hj).foll, by_contra fun h' => D.ne (not_own_one (D.lead s₀).1 (D.lead' s₀).1 h' ho)⟩) x3
        refine fin ?_ h'
        have h3 := oth g hgb fun h => cj (by rw [h])
        rw [fg x x1 x2.le, rg] at h3
        rcases h3 with h3 | h3 <;> linarith
  rcases place_other D Fc (place_of O n8 card tT (JK t st le_rfl) home call V Fc (D.lead' t)) tm with h | h | h <;> linarith

end state

/-! ## 4. The theorems -/

section rooted

open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastFalls (Views)
open SevenLastTwoOld (offRows)
open SevenLastManyStates (side_of last_of_rest statesEpochs)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g : Fin w.1.n} {s₀ s t T N J : ℕ} {H X : ℝ}

/-- `no_mixed` if `l` has the colour of `g`. -/
theorem no_mixed_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (card : (palette w.1.col).card = 2)
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (nt : ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (hl : w.1.col l = w.1.col g) (hl' : w.1.col l' ≠ w.1.col g) (hE : r.EpochsBetween (N + 2 + 1) t T) : False := by
  have tT := epochs_le hE
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE st still JK first
  obtain ⟨ν, S⟩ := side_of O.symm n8 hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have JK' := fun v h1 h2 => (JK v h1 h2).1
  have Fc := facts_of O n8 card tT (JK' t st le_rfl) home (JK t st le_rfl).2.loose.sink call V nt hl hl'
  rcases rank_other card hl' with h | h
  · exact not_one O n8 card tT st S S' JK' still home call V Fc h.1
  · exact not_two O n8 card tT st S S' JK' still home call V Fc hl hl' h.1

/-- **C2 with the true colour and two leaders of different colours does not occur** at the first last step `t` after a rest at `s₀`: every even `n ≥ 8`, two colours, any number of pending followers.  In a run that is not over up to
`T`, no follower `g` that reads its own colour and `X` is called at `t` with all leaders at home, if the followers with a target at most `1/4` off their rows have one colour only, and the leaders have two.  No depth
of a target is asked. -/
theorem no_mixed (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (card : (palette w.1.col).card = 2)
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (nt : ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (mixed : w.1.col l ≠ w.1.col l') (hE : r.EpochsBetween (N + 2 + 1) t T) : False := by
  have D := O.duo
  by_cases hl : w.1.col l = w.1.col g
  · exact no_mixed_left O n8 hH hN card st still JK first home call V nt hl (fun h => mixed (hl.trans h.symm)) hE
  · refine no_mixed_left O.symm n8 hH.symm hN card st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first home call V nt ?_ hl hE
    -- there are two colours only
    by_contra hl'
    have h2 : ({w.1.col g, w.1.col l, w.1.col l'} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact mem_palette _ _
    have h3 := Finset.card_le_card h2
    rw [card, Finset.card_eq_three.2 ⟨w.1.col g, w.1.col l, w.1.col l', fun h => hl h.symm, fun h => hl' h.symm, mixed, rfl⟩] at h3
    omega

/-- **C2 with the true colour ends the start in time**, whatever colours the leaders have: `SevenLastTrueLeft.over_of_true` without the hypothesis on the leaders. -/
theorem over_of_hue (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (nt : ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (hE : r.EpochsBetween (SevenLastManyAfter.afterEpochs J N (SevenStartEnds.size δ w.1) + (N + 2 + 1)) t T) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have hO : ∀ u ≤ T, ¬ Over r α c u := fun u h1 h2 => hno ⟨u, h1, h2⟩
  have home₁ := fun β p h => (home β p h).1
  have hc : w.1.col l = w.1.col l' := by_contra fun h => no_mixed ⟨D, hF, hO⟩ n8 hH hN card st still JK first home₁ call V nt h (epochs_fewer hE (by omega))
  by_cases hl : w.1.col l = w.1.col g
  · refine hno (SevenLastTrueLeft.over_of_true D n8 hF hH hN hJ card st still JK first home call V nt (fun β p hp => ?_) hE)
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hl
    · exact hc.symm.trans hl
  · refine SevenLastTrueLeft.no_call (SevenLoosePending.team_le D ((JK t st le_rfl).1.all D)) D n8 home₁ call V fun β p hp => ?_
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hl
    · exact fun h => hl (hc.trans h)

/-- **What is left at the first last step `t` after `s`**: (A) no follower is called at `t` with all leaders on their base columns; or (B) some leader has its target off its base column.  Case C is closed. -/
def Bare (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧
    ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ SevenLastManyTrue.Home r α c t) ∨ ∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β)

/-- **From a rest, every even `n ≥ 8`, two colours: the start is over in time, or `Bare`.**  Only the cases A and B are left. -/
theorem over_or_bare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : (∃ u ≤ T, Over r α c u) ∨ Bare r α c s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8 hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  have close := fun t g X S => SevenLastManyPlaces.over_of_places (t := t) (T := T) (g := g) (A := X) D n8 hF hH hN hJ card S
  have true' := fun t g X h1 h2 h3 h4 h5 h6 h7 => over_of_hue (s₀ := s₀) (t := t) (T := T) (g := g) (X := X) D n8 hF hH hN hJ card h1 still h2 h3 h4 h5 h6 h7
  unfold statesEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize SevenLastManyAfter.afterEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE close true'
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₁, s1, -, -, t, t0, tT, hL, first, -, h⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans T1, h⟩
  have st : s ≤ t := not_lt.1 fun h5 => h4 t t0 h5 hL
  refine .inr ⟨t, st, tT.trans T1, hL, fun v h5 h6 => first v (s1.trans (h1.trans h5)) h6, ?_⟩
  rcases h with h | h | ⟨home, JK, g, a, X, i, j, call, -, -, -, -, -, V, Q, -, -, h⟩
  · exact .inl h
  · exact .inr h
  exfalso
  have hE₃ := epochs_earlier tT hE₂
  have hE₄ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE₃ (by omega)
  have JK' := fun v h5 h6 => JK v (s1.trans h5) h6
  have first' := fun v h5 h6 => first v (s1.trans h5) h6
  rcases h with ⟨c1, three, -⟩ | ⟨rfl, nt, -⟩
  · have S := last_of_rest O n8 hH hN card t0 still JK' first' home call ⟨a, V⟩ three c1 (SevenLastManyLeader.no_leader_rest O n8 hH hN card t0 still JK' first' home call V c1 Q hE₄) hE₄
    exact hO (close t g X S (epochs_fewer hE₃ (by omega)))
  · exact hO (true' t g X t0 JK' first' home call V nt hE₃)

/-- **From the start of a run** in a frame with no leader outside, every even `n ≥ 8`, two colours: the start is over in time, or `Bare`. -/
theorem start_or_bare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) : (∃ u ≤ T, Over r α c u) ∨ Bare r α c 0 T := by
  have left := over_or_bare D n8 hF hH hN hJ card (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end rooted

end SevenLastTrueMixed

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
