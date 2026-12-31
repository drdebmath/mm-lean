module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyLeader

/-!
# Even teams, case C2 with the true colour: two leaders of one colour, every even `n ≥ 8`, two colours

Hub task 7802, after 7796 (`SevenLastManyLeader.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: item (2) of the task is proved in full, and more than it asks (any colours of the
pending followers, any number of them); item (1) is proved if both leaders have one colour; two leaders of different colours are OPEN, and so is item (3) in full.**

## Results

`t` is the first last step after a time `s₀` at which all robots rest; `g` is the follower that is called at `t`; it reads the level `X` and its own, true colour.  Case C2 is that the followers near their rows under `X` have one
colour only, and some target is `3/4` or more under its row.  A follower with an old target is called pending.

1. **If both leaders have the colour that `g` reads, the start is over in time** (`over_of_true`): two colours, every even `n ≥ 8`, no hypothesis on the run after `t` but the number of epochs.
2. **If no leader has this colour, `g` is not called** (`no_call`), for any number of colours: such a `g` has nobody to call and stays.
3. So **from a rest the start is over in time, or `TrueLeft` holds** (`over_or_left_hues`, and `start_left_hues` from the start of a run): what is left are the cases (A) and (B) as before, and C2 only with two leaders of
   different colours.  The number of epochs is `SevenLastManyStates.statesEpochs`, as in 7796.

## The proof

* **The heights in the gate** (`gate_exact`).  If `g` sees both colours, each leader is exactly at `X`, `X - 3/2` or `X - 5/2`, or a follower that is the closest of its colour gives it a full signal.
* **The state at `t`** (`Shot` in numbers, `state_of_run` from the run).  Let `a` be the colour that `g` reads, and of the leaders.  All followers of the other colour are pending.
  * *Rank `1` for `a` is impossible* (`Shot.lone`, `alone_home`, in `state_of_run`): one half would have its nearest follower pending and the others at rest on their rows since `s₀`; then the leader of this half came home at a
    height strictly between `X - 7/4` and `X - 3/2` (`lone_home`), and no such height is allowed by the gate.
  * *Rank `2`* (`State`): the followers of the colour `a` rest, all but the nearest one of each half on `X - 5/2`; the others stand on `X - 3/2` with targets from `X - 5/2` to under `X - 7/4`; the leaders are
    not above `X`, their targets not above their places, and from `X - 3/2` or higher no target of a leader is under `X - 3/2`.
* **From `t` on.**  If each half has one follower of the colour `a` only, the state is of case C1, and `SevenLastManyPlaces.over_of_places` ends it.  Else some follower of the colour `a` is not the nearest one of its half (`mid` in
  `Crew`).  It stays on `X - 5/2` and so fixes the level of each view (`final_step`, `no_final`).  The invariant `Inv` is kept (`Inv.next`) as long as `Calm` holds; when `Calm` fails, or after one epoch, when each follower of the
  other colour has looked, no leader has a view that lets it act (`Gone`, `SevenLastAloneAfter.Dark`), and the start is over in time (`Inv.ends`).

**Proof and computation.**  All theorems are proofs in Lean.  A solver (z3) was used before to find which facts of the state at `t` are enough, for 8 and 10 robots, and in part for 12; nothing here depends on it.  By hand, not
checked in Lean: a run with 8 robots and the colours `1 0 1 1 1 1 0 1` that comes to case C2 with the true colour, so the case is not empty.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by
contradiction.  *Crewed* is `O : Op`: Open, and the team `C : Crew` in its columns at each time.  *Sizes* is `hH : Low` with `hN` (and `hJ`): `H` bounds the heights, `N` and `J` are large enough.  *Halves* is `S`, `S' : Side`: the two halves of the run in
numbers from `s₀` to `t`.  *Half* is `F : Flow`: one half.  *Rest* is `s₀ ≤ t`, `still` (all robots rest at `s₀`).  *Home* is `home` (the leaders are on their base columns), *Home with the targets* that their targets are too.
*View* is `hx : On C x` (the columns), and `tm : Team` if named.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`start_left_hues`** | Duo, `8 ≤ n`, `hF : IsFrame`, Sizes, `card` (two colours), `W` (no leader outside at time `0`), `hE` (`statesEpochs` epochs) | PROVED here, over time; the second alternative is OPEN |
| **`over_or_left_hues`** | Duo, `8 ≤ n`, `hF : IsFrame`, Sizes, `card`, `K : RestRooted` at `s`, `hE` (`statesEpochs` epochs) | PROVED here, over time; the second alternative is OPEN |
| **`over_of_true`** | Duo, `8 ≤ n`, `hF : IsFrame`, Sizes, `card`, Rest, `JK` (`Indoors` and `LooseOrder` from `s₀` to `t`), `first` (no last step from `s₀` to before `t`), Home with the targets at `t`, `call` (`g` is called at `t`), `V : Views` (`g` reads its own colour and `X`), `nt` (not `TwoHues`), `hld` (both leaders have the colour of `g`), `hE` (`afterEpochs + N + 3` epochs from `t`) | PROVED here, over time |
| **`no_call`** | `tm : Team`, Duo, `8 ≤ n`, Home, `call`, `V`, `no` (no leader has the colour of `g`); the conclusion is `False` | PROVED here, one step |
| **`state_of_run`** | Open, `8 ≤ n`, `card`, `t ≤ T`, Rest, Halves, `JK` (`Indoors`), Home with the targets, `sink` (no target above its place), `call`, `hga` (`g` reads its own colour), `V`, `nt`, `ap` (the clause of `RootLeft` on a leader and two followers of its colour, `SevenLastManyTrue.lead_apart`), `hld` | PROVED here, over time |
| `State.inv` | `S : State`, Duo, `hF`, `8 ≤ n`, `card`, `hO` (not over up to `T`), Home with the targets, `hld`, `mid` (some follower of the colour of `g` is not the nearest of its half) | PROVED here, one time |
| `State.three` | `S : State`, Duo, `8 ≤ n`, Home, `one` (one follower of the colour of `g` in each half) | PROVED here, one time |
| `crew_ex` | `8 ≤ n`, `n` even, `tm`, `hc` (the columns), `card`, `rkm`, `rkl`, `mem` (the two ranks), `ldc` (the colour of the leaders), `some`, `mid`, `two` (followers that exist) | PROVED here, one view |
| **`Inv.ends`** | `I : Inv` at `s`, Crewed, Sizes, `hE` (`endEpochs` epochs); the conclusion is `False` | PROVED here, over time |
| `Inv.next`, `Inv.lead_next` | `I : Inv`, Crewed, `t ≤ T`, `M : Calm` (and `hp`, a leader) | PROVED here, one step |
| `Inv.stops` | `I : Inv`, Crewed, Sizes, `h` (`Calm` fails), `hE`; the conclusion is `False` | PROVED here, over time |
| `flat_ends` | Crewed, Sizes, `hf` (all followers rest on `A - 5/2`), `L : Lead` for both leaders, `h` (a leader can act), and the epochs; the conclusion is `False` | PROVED here, over time |
| `Gone.ends`, `dark_ends` | Crewed, Sizes, `hp` (a leader), `G : Gone`, or `S : Dark` with `hk`, `uT`, `top`; `hE`; the conclusion is `False` | PROVED here, over time |
| `Gone.dark`, `Gone.next` | `G : Gone`, Crewed, `hp`, and `h` (the leader is low) or `t ≤ T` | PROVED here, one step |
| `gate_exact` | `tm`, `n` even, `8 ≤ n`, `card`, Home, `hg` (`g` is a follower), `hc`, `hcf` (the colours shown in the gate), `hG` (the open gate), `V`, `all` (`g` sees both colours) | PROVED here, one view |
| `home_down` | Half, `s₀ ≤ t`, `p0`, `p0'` (the leader and its target are on the base column) | PROVED here, numbers over time |
| `lone_home` | Half, `s₀ ≤ x ≤ t`, `oth` (all but the nearest rest at `Y₀`, of rank `1`), `hq`, `rν` (the nearest has rank `2`), `low`, `anti` (the other half), `px`, `vx` (the leader at `x`), `p0` | PROVED here, numbers over time |
| `keep_half` | Open, `8 ≤ n`, `card`, `t ≤ T`, Rest, Halves, `JK`, `hin` (the half consists of followers), `h0`, `h0'` (the leader and its target are at home), `rest` (who was not called rests, at most at `X - 5/2`) | PROVED here, over time |
| `alone_home` | the same without `h0'` and `rest`, with `split` (the two halves are all), `lo` (no follower under `X - 5/2`), `data`, `rν`, `zν`, `yν` (the nearest one is pending, the others are not) | PROVED here, over time |
| `unsent` | Duo, one of Halves, `still`, `hin`, `hq`, `hs` (not called), `rest`, `s₀ ≤ v ≤ t` | PROVED here, over time |
| `Shot.mu2`, `some2`, `la_le`, `la_far`, `level2`, `gate2`, `la_rest`, `mu_deep`, `lead_le` | `S : Shot` with rank `2` for `a`, and the follower or half that the statement names | PROVED here, numbers at one time |
| `AtTwo` | the facts about a rank-`2` state that `Shot` and `SevenLastLeadBad.Marks` share | DEFINED here |
| `AtTwo.la_le`, `la_far`, `level2` | `AtTwo`, and the follower that the statement names | PROVED here, numbers at one time |
| `Shot.mu1`, `lone` | `S : Shot` with rank `1` for `a`, and the follower that the statement names | PROVED here, numbers at one time |
| `Shot.bd`, `on`, `sunk`, `ds`, `free`, `other` | `S : Shot`, and the follower or half that the statement names | PROVED here, numbers at one time |
| `foll_home`, `final_gap`, `final_far`, `no_final`, `final_step`, `svc_all`, `good_final`, `good_band`, `half_service`, `half_foll` | View, and what the statement names: who looks, its `Turn`, Home, no `WaitX` or `HomeX`, the open gate, `Band`, the heights | PROVED here, one view |
| `On.across`, `own_iff`, `near`, `third_lt`, `views`, `own_view`; `Crew.mid_kd`, `ne`, `col_mem`, `fo_or`, `not_both`, `third_kd`, `third_eq`, `third_half`, `bs_ne`, `gap0`, `gap1`, `row0`, `row1`; `Band.mid`; `Lead.out'`; `at_base`; `endEpochs_le` | the team `C` or View, and what the statement names | PROVED here, one view |
| `Op.lds`, `inn`, `side`, `team_of`, `home_of`, `snd_team`, `out_blind`, `lead_ev`, `foll_ev` | Crewed, and what the statement names | PROVED here, one step |

`Shot`, `State`, `Crew`, `On`, `Op`, `Band`, `Level`, `Reads`, `Gone`, `Lead`, `Far`, `Inv`, `Calm`, `ox`, `oy`, `endEpochs`, `TrueLeft` are definitions.  That all hypotheses of `over_of_true` occur together in one run is not
checked in Lean.  `over_of_true` does not say that C2 with the true colour is impossible, only that it is over in time; `Open` and `Inv` with enough epochs contradict each other, and this is what `Inv.ends` says.

## Not covered here

* **C2 with the true colour and two leaders of different colours**: OPEN, the third alternative of `TrueLeft`.  `State`, `Crew` and the invariant use that both leaders have the colour that `g` reads.  A solver (not a proof) finds no
  contradiction in the facts at `t` alone if the colour that `g` reads has rank `2`.  So `TrueLeft` is not reduced to (A) and (B), and item (3) of the task is proved only in this weaker form.
* The cases A (no follower is called at `t` with all leaders on their base columns) and B (a leader with its target off its base column): left as they are, nothing new is proved about them here.
* **Three or more colours**; only `no_call` holds for them.
* Runs that start with a leader outside, or from a state that is not `RestRooted`; a start with pending moves of the leaders.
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

namespace SevenLastTrueLeft

open SevenLastManyAfter (mix_up mix_dn mix_up' mix_dn')

/-! ## The exact heights that an open gate leaves for a leader -/

section views

open SevenSeenService (halfOf mem_half)
open SevenLastBadInside (Shown svc_foll)
open SevenLastFalls (Views)
open SevenLastManyLeader (hue lift both_on closest_one)
open SevenMixed (sig_off Turn)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β X X₀ ζ : ℝ} {g i j k p q : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **What the open gate of `g` says about the leaders**, two colours, leaders on their base columns, every even `n ≥ 8`, if `g` sees followers of both colours: each leader is exactly at the level `X` or on one of the
two rows, or some follower that is the closest of its colour gives it a full last signal.  `SevenLastManyLeader.gate_reads` says only that a leader under `X` is on the upper row or lower. -/
theorem gate_exact (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (card : (palette col).card = 2) (home : ∀ β p, Leads x β p → (x p).1 = β) (hg : Foll n (x g).1) (hc : ∀ j, c j ∈ palette col)
    (hcf : ∀ q, q ≠ g → Foll n (x q).1 → c q = col q) (hG : InService n (palette col) (Shown x c (x g).2) X₀ ∨ InFinal n (palette col) (Shown x c (x g).2) X₀) (V : Views col x g a X)
    (all : ∀ d ∈ palette col, ∃ j, Foll n (x j).1 ∧ hue col g a j = d) :
    ∀ β p, Leads x β p → (x p).2 = X ∨ (x p).2 = X - 3 / 2 ∨ (x p).2 = X - 5 / 2 ∨ ∃ k, Foll n (x k).1 ∧ (Own β (x k).1 → lift x col g a X k = -(1 / 4)) ∧ (¬ Own β (x k).1 → lift x col g a X k = 1 / 4) ∧
      ∀ j, Foll n (x j).1 → |(x j).1 - β| < |(x k).1 - β| → hue col g a j ≠ hue col g a k := by
  have hr : ∀ {d}, d ∈ palette col → (rk (palette col) d : ℝ) = 1 ∨ (rk (palette col) d : ℝ) = 2 := fun {d} hd => by
    have h1 := rk_pos hd
    have h2 := rk_le (palette col) d
    rw [card] at h2
    have : rk (palette col) d = 1 ∨ rk (palette col) d = 2 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have hrc : ∀ j, (rk (palette col) (col j) : ℝ) = 1 ∨ (rk (palette col) (col j) : ℝ) = 2 := fun j => hr (mem_palette _ _)
  have ra := hr V.mem
  have hs : ∀ {j}, j ≠ g → hue col g a j = col j := fun h => ite_eq_right h
  have hsg : hue col g a g = a := ite_eq_left rfl
  have far : ∀ {γ q k}, Leads x γ q → Foll n (x k).1 → Own γ (x k).1 → ∀ {Z}, (x q).1 ≠ (sig n (palette col).card γ Z (x k).1 (rk (palette col) (c k))).1 := fun {γ q k} hq hk hko {Z} h =>
    sig_off hq.1 (tm.onCol hk) hko hk (rk_pos (hc _)) (rk_le (palette col) _) (h.symm.trans (home _ _ hq))
  have reach : ∀ {β p}, Leads x β p → Reach n (palette col) (Shown x c (x g).2) β X₀ ((x p).1, (x p).2 - (x g).2) → (x p).2 = X₀ + (x g).2 := fun {β p} hp h => by
    rcases h with h | ⟨q, hq, hqf, hqo, ⟨s, -, -, e1, e2⟩, -⟩
    · have : (x p).2 - (x g).2 = X₀ := congrArg Prod.snd h
      linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hq
      have e1 : (x p).1 - β = s * ((sig n (palette col).card β X₀ (x j).1 (rk (palette col) (c j))).1 - β) := e1
      have e2 : (x p).2 - (x g).2 - X₀ = s * ((sigOf n (palette col) β X₀ (((x j).1, (x j).2 - (x g).2), c j)).2 - X₀) := e2
      have s0 : s = 0 := by
        rw [home β p hp, sub_self] at e1
        exact (mul_eq_zero.1 e1.symm).resolve_right fun h => far hp hqf hqo (Z := X₀) (by rw [home β p hp]; linarith)
      rw [s0, zero_mul] at e2; linarith
  -- the followers off their rows in the view of `g`
  let R : Fin n → ℝ → Prop := fun j β => ∃ p, Leads x β p ∧ col p = col j ∧ ∀ k, k ≠ g → Foll n (x k).1 → col k = col j → |(x j).1 - β| ≤ |(x k).1 - β|
  let A : Fin n → Prop := fun j => gap col x X j ≠ 0
  have hR : ∀ j, j ≠ g → Foll n (x j).1 → A j → ∃ β, Base n β ∧ R j β := fun j jg hj h => by
    obtain ⟨β, p, hp, hpc, -, hk, -⟩ := (V.others j jg hj).2 h
    exact ⟨β, hp.1, p, hp, hpc, hk⟩
  have inj : ∀ i j β, Base n β → Foll n (x i).1 → Foll n (x j).1 → i ≠ g → j ≠ g → A i → A j → R i β → R j β → i = j := fun i j β hβ hi hj ig jg _ _ ⟨p, hp, hpc, h1⟩ ⟨p', hp', hpc', h2⟩ => by
    obtain rfl := tm.lead_one hp hp'
    exact closest_one tm ho hβ hi hj (h1 j jg hj (hpc'.symm.trans hpc)) (h2 i ig hi (hpc.symm.trans hpc'))
  have gapE : ∀ j, gap col x X j = (x j).2 - (X - (rk (palette col) (col j) + 1 / 2)) := fun j => rfl
  have hgap : ∀ {j}, j ≠ g → lift x col g a X j = gap col x X j := fun h => by unfold lift; rw [hs h, gapE]
  rcases hG with hI | hF
  · -- a service: all followers beside `g` are on their rows
    obtain ⟨j₀, jg, hj, h0, -⟩ := both_on tm ho n8 g hR hR inj inj
    have h0 : gap col x X j₀ = 0 := not_not.1 h0
    rw [gapE] at h0
    have ht : ∀ {j}, j ≠ g → Foll n (x j).1 → (x j).2 = X₀ + (x g).2 ∨ (x j).2 = X₀ + (x g).2 - (rk (palette col) (col j) + 1 / 2) := fun {j} jg hj => by
      rcases svc_foll (hcf j jg hj) hj hI with h | h | ⟨γ, q, hq, hqo, h, -⟩
      · exact .inl h
      · exact .inr h
      · exact absurd (by rw [hcf j jg hj]; exact congrArg Prod.fst h) (far hq hj hqo (Z := X₀ + (x g).2))
    intro β p hp
    have := reach hp (hI.2.2 β hp.1 _ (Shown.mem p) hp.2)
    rcases ht jg hj with h3 | h3
    · rcases hrc j₀ with h5 | h5 <;> rw [h5] at h0
      · right; left; linarith
      · right; right; left; linarith
    · left; linarith
  · -- the final phase: the level is `X`, and `g` is shown with the colour `a`
    have offE : ∀ j, off (palette col) X₀ (((x j).1, (x j).2 - (x g).2), c j) = (x j).2 - (X₀ + (x g).2 - (rk (palette col) (c j) + 1 / 2)) := fun j => by
      unfold off row; simp only; ring
    let R' : Fin n → ℝ → Prop := fun j β => ∀ k, Foll n (x k).1 → c k = c j → |(x j).1 - β| ≤ |(x k).1 - β|
    let A' : Fin n → Prop := fun j => off (palette col) X₀ (((x j).1, (x j).2 - (x g).2), c j) ≠ 0
    have hR' : ∀ j, j ≠ g → Foll n (x j).1 → A' j → ∃ β, Base n β ∧ R' j β := fun j _ hj h => by
      obtain ⟨β, -, -, -, -, hC⟩ := ((hF.1 _ (Shown.mem j) hj).2 h).2.1
      exact ⟨β, hC.1, fun k hk hkc => hC.2.1 _ (Shown.mem k) hk hkc⟩
    have inj' : ∀ i j β, Base n β → Foll n (x i).1 → Foll n (x j).1 → i ≠ g → j ≠ g → A' i → A' j → R' i β → R' j β → i = j := fun i j β hβ hi hj _ _ hi' hj' h1 h2 => by
      have h3 : c j = c i := ((hF.1 _ (Shown.mem i) hi).2 hi').1 _ (Shown.mem j) hj hj'
      exact closest_one tm ho hβ hi hj (h1 j hj h3) (h2 i hi h3.symm)
    obtain ⟨j₀, jg, hj, h0, h0'⟩ := both_on tm ho n8 g hR hR' inj inj'
    have h0 : gap col x X j₀ = 0 := not_not.1 h0
    have h0' : off (palette col) X₀ (((x j₀).1, (x j₀).2 - (x g).2), c j₀) = 0 := not_not.1 h0'
    rw [gapE] at h0
    rw [offE, hcf j₀ jg hj] at h0'
    have eX : X₀ + (x g).2 = X := by linarith
    have cg : c g = a := by
      refine rk_eq_of_mem (hc g) V.mem ?_
      have h1 := (hF.1 _ (Shown.mem g) hg).1
      rw [offE, eX] at h1
      obtain ⟨h1, h2⟩ := abs_le.1 h1
      obtain ⟨h3, h4⟩ := abs_le.1 V.own.1
      unfold row at h3 h4
      have : (rk (palette col) (c g) : ℝ) = rk (palette col) a := by
        rcases hr (hc g) with h5 | h5 <;> rcases ra with h6 | h6 <;> rw [h5] at h1 h2 ⊢ <;> rw [h6] at h3 h4 ⊢ <;> linarith
      exact_mod_cast this
    have ch : ∀ {j}, Foll n (x j).1 → c j = hue col g a j := fun {j} hj => by
      by_cases h : j = g
      · rw [h, hsg, cg]
      · rw [hs h, hcf j h hj]
    have liftE : ∀ {j}, Foll n (x j).1 → off (palette col) X₀ (((x j).1, (x j).2 - (x g).2), c j) = lift x col g a X j := fun {j} hj => by
      rw [offE, eX, ch hj]; rfl
    intro β p hp
    rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with h | h | ⟨-, -, -, q, hq, hqf, hqc, hC, hq4⟩ | ⟨-, h | h⟩
    · have h4 : (x p).2 - (x g).2 = X₀ - (rk (palette col) (c p) + 1 / 2) := h.2.2
      rcases hr (hc p) with h5 | h5 <;> rw [h5] at h4
      · right; left; linarith
      · right; right; left; linarith
    · left
      have : (x p).2 - (x g).2 = X₀ := congrArg Prod.snd h
      linarith
    · right; right; right
      obtain ⟨k, rfl⟩ := Shown.ex hq
      have h4 := hC.2.2
      rw [liftE hqf] at h4 hq4
      refine ⟨k, hqf, fun ho => ?_, fun ho => ?_, fun j hj hlt h5 => ?_⟩
      · rcases h4 with ⟨h4, -⟩ | ⟨-, h5⟩
        · rw [abs_of_neg h4] at hq4; linarith
        · exact absurd ho h5
      · rcases h4 with ⟨-, h5⟩ | ⟨h4, -⟩
        · exact absurd h5 ho
        · rw [abs_of_pos h4] at hq4; exact hq4
      · exact absurd (hC.2.1 _ (Shown.mem j) hj (by show c j = c k; rw [ch hj, ch hqf, h5])) (not_le.2 hlt)
    · left; rw [reach hp h, eX]
    · obtain ⟨j, hj, h4⟩ := all _ (hc p)
      exact absurd ((ch hj).trans h4) (h.1 _ (Shown.mem j) hj)

end views

/-! ## A leader at home, over time -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g j q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x : ℕ} {Y₀ : ℝ}

/-- **The target of a leader at home** with its target at home is not above its place; and it is its place, or the last look was a dive, at a height at most `3/4` above all followers. -/
theorem home_down (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (p0 : P t = 0) (p0' : P' t = 0) :
    v' t = v t ∨ (v' t ≤ v t ∧ ∃ w₀, s₀ ≤ w₀ ∧ w₀ < t ∧ v t ≤ v w₀ ∧ ∀ g ∈ I, v w₀ - 3 / 4 ≤ y w₀ g) := by
  rcases F.leg st le_rfl with ⟨⟨-, h⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
  · exact .inl h
  obtain ⟨γ, g0, g1, e1, e2, -⟩ := way t w2.le le_rfl
  rcases m with ⟨-, h⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ | ⟨h, -⟩ | ⟨-, h, h'⟩
  · left; rw [h] at e2 ⊢; linarith
  · left
    have A0 := (F.sg.nums hj).1
    have h3 : s' = 0 := (mul_eq_zero.1 (b3.symm.trans p0')).resolve_right A0.ne'
    have h4 : s + γ * (s' - s) = 0 := by
      refine (mul_eq_zero.1 (?_ : (s + γ * (s' - s)) * A j = 0)).resolve_right A0.ne'
      rw [← p0, e1, b1, b3]; ring
    rw [e2, b2, b4]; linear_combination d j * h4 - d j * h3
  · left; rw [h] at e2 ⊢; linarith
  · right
    have h1 : v t ≤ v w₀ := by rw [e2]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h)]
    have h2 : v' t ≤ v t := by rw [e2]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)]
    exact ⟨h2, w₀, w1, w2, h1, h'⟩

/-- **After a call of the nearest follower alone, a leader that is home again is strictly between `Y₀ - 1/4` and `Y₀`**: all other followers `q` of the half rest at the height `Y₀`, with rows of rank `1`, the nearest one
has rank `2`, and no follower is under `Y₀ - 1`.  At `x` the leader is inside and under `Y₀`.  From there it goes out only on a level break, over a follower more than `3/4` lower, and then it does not dive again. -/
theorem lone_home (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (h1 : x ≤ t) (oth : ∀ w, s₀ ≤ w → w ≤ t → ∀ q ∈ H, q ≠ ν → ρ q = 3 / 2 ∧ y w q = Y₀) (hq : q ∈ H ∧ q ≠ ν) (rν : ρ ν = 5 / 2)
    (low : ∀ w, s₀ ≤ w → w ≤ t → ∀ g ∈ I, Y₀ - 1 ≤ y w g) (anti : ∀ g ∈ I, ∀ w w', s₀ ≤ w → w ≤ w' → w' ≤ t → y w' g ≤ y w g) (px : 0 < P x) (vx : v x < Y₀) (p0 : P t = 0) : Y₀ - 1 / 4 < v t ∧ v t < Y₀ := by
  -- a leg on a ray under `Y₀` goes inwards, and its reading is `Y₀`
  have ray : ∀ {w X' : ℝ} {w₀ : ℕ} {g : Fin N} {s s' : ℝ}, s₀ ≤ w₀ → w₀ ≤ t → g ∈ H → 0 ≤ s → s ≤ 1 → w = X' - s * d g → w < Y₀ → (∀ q ∈ H, y w₀ q = X' ∨ y w₀ q = X' - ρ q) →
      ((s < s' ∧ y w₀ g = X') ∨ (s' < s ∧ y w₀ g = X' - ρ g)) → X' = Y₀ ∧ s < s' := by
    intro w X' w₀ g s s' w1 w2 hg a0 a1 e hw all io
    obtain ⟨-, d0, d1, -⟩ := F.sg.nums hg
    have h5 : s * d g ≤ 1 / 3 := by nlinarith
    obtain ⟨r1, r2⟩ := oth w₀ w1 w2 q hq.1 hq.2
    have eX : X' = Y₀ := by
      rcases all q hq.1 with h6 | h6
      · linarith
      · rw [r1] at h6; linarith
    subst eX
    refine ⟨rfl, ?_⟩
    rcases io with ⟨h6, -⟩ | ⟨-, h6⟩
    · exact h6
    · exfalso
      by_cases gν : g = ν
      · rw [gν, rν] at h6
        linarith [low w₀ w1 w2 ν (F.sub F.mem)]
      · obtain ⟨r3, r4⟩ := oth w₀ w1 w2 g hg gν
        rw [r3, r4] at h6; linarith
  have inv : ∀ w, x ≤ w → w ≤ t → v w < Y₀ ∧ v' w ≤ v w ∧ ((0 < P w ∧ 0 < P' w) ∨ (v' w = v w ∧ ∃ g ∈ I, y w g + 3 / 4 < v w)) := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base =>
      intro _
      refine ⟨vx, ?_⟩
      rcases F.leg h0 h1 with ⟨⟨e1, e2⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
      · exact ⟨e2.le, .inl ⟨px, by rw [e1]; exact px⟩⟩
      obtain ⟨γ, g0, g1, e1, e2, -⟩ := way x w2.le le_rfl
      rcases m with ⟨h2, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -, io⟩ | ⟨h2, -, g, hg, h3⟩ | ⟨h2, h3, -⟩
      · rw [h2] at e1 ⊢; rw [h3] at e2 ⊢
        have e1 : P x = P w₀ := by linarith
        exact ⟨by linarith, .inl ⟨px, by rw [← e1]; exact px⟩⟩
      · obtain ⟨A0, d0, -, -⟩ := F.sg.nums hj
        have t0 : 0 ≤ s + γ * (s' - s) := by nlinarith [mul_nonneg g0 a0', mul_nonneg (sub_nonneg.2 g1) a0]
        have t1 : s + γ * (s' - s) ≤ 1 := by nlinarith [mul_nonneg g0 (sub_nonneg.2 a1'), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a1)]
        obtain ⟨-, lt⟩ := ray (s := s + γ * (s' - s)) (s' := if s < s' then 2 else -1) w1 (w2.le.trans h1) hj t0 t1 (w := v x) (by rw [e2, b2, b4]; ring) vx all (by
          rcases io with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · left; rw [ite_eq_left h4]; exact ⟨by linarith, h5⟩
          · right; rw [ite_eq_right (not_lt.2 h4.le)]; exact ⟨by linarith, h5⟩)
        have hs : s < s' := by by_contra h; rw [ite_eq_right h] at lt; linarith
        have s0 : 0 < s' := lt_of_le_of_lt a0 hs
        refine ⟨?_, .inl ⟨px, by rw [b3]; exact mul_pos s0 A0⟩⟩
        rw [e2, b4, b2]
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 hs.le)) d0.le]
      · rw [h2] at e2 ⊢
        have e2 : v x = v w₀ := by linarith
        exact ⟨e2.ge, .inr ⟨e2.symm, g, hg, by rw [e2]; linarith [anti g hg w₀ x w1 w2.le h1]⟩⟩
      · rw [h2] at e1 ⊢
        have e1 : P x = P w₀ := by linarith
        exact ⟨by rw [e2]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h3)], .inl ⟨px, by rw [← e1]; exact px⟩⟩
    | succ w hw ih =>
      intro w1
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      rcases F.lead w (by omega) w1 with ⟨⟨e1, e2⟩, β, b0, b1, e3, e4⟩ | ⟨⟨e1, e2⟩, ⟨e3, e4⟩, m⟩
      · rw [e1, e2, e3, e4]
        refine ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 i2)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i2)], ?_⟩
        rcases i3 with ⟨h2, h3⟩ | ⟨h2, g, hg, h3⟩
        · exact .inl ⟨mix_up' b0 b1 h2 h3, h3⟩
        · exact .inr ⟨by rw [h2]; ring, g, hg, by rw [h2, sub_self, mul_zero, add_zero]; linarith [anti g hg w (w + 1) (by omega) (by omega) w1]⟩
      · rw [e1, e2]
        refine ⟨i1, ?_⟩
        rcases m with ⟨h2, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -, io⟩ | ⟨h2, -, g, hg, h3⟩ | ⟨h2, h3, h4⟩
        · rw [h2, h3]
          refine ⟨le_rfl, i3.imp (fun h => ⟨h.1, h.1⟩) fun ⟨_, g, hg, h⟩ => ⟨rfl, g, hg, ?_⟩⟩
          linarith [anti g hg w (w + 1) (by omega) (by omega) w1]
        · obtain ⟨A0, d0, -, -⟩ := F.sg.nums hj
          obtain ⟨rfl, hs⟩ := ray (by omega) (by omega) hj a0 a1 b2 i1 all io
          have s0 : 0 < s := lt_of_le_of_ne a0 fun h => by rw [← h] at b2; linarith
          refine ⟨by rw [b2, b4]; nlinarith, .inl ⟨by rw [b1]; exact mul_pos s0 A0, by rw [b3]; exact mul_pos (s0.trans hs) A0⟩⟩
        · exact ⟨h2.le, .inr ⟨h2, g, hg, by linarith [anti g hg w (w + 1) (by omega) (by omega) w1]⟩⟩
        · refine ⟨h3, ?_⟩
          rcases i3 with ⟨h5, h6⟩ | ⟨-, g, hg, h5⟩
          · exact .inl ⟨h5, by rw [h2]; exact h5⟩
          · linarith [h4 g hg]
  obtain ⟨i1, -, i3⟩ := inv t h1 le_rfl
  rcases i3 with ⟨h2, -⟩ | ⟨-, g, hg, h2⟩
  · rw [p0] at h2; exact absurd h2 (lt_irrefl _)
  · exact ⟨by linarith [low t (h0.trans h1) le_rfl g hg], i1⟩

end numbers

/-- The common facts about a rank-`2` state used by `la_le`, `la_far` and `level2` of both
`Shot` (this file) and `SevenLastLeadBad.Marks`; the three proofs are shared here. -/
structure AtTwo {F : Type*} (D : Bool → F → ℝ) (s : F → Bool) (ρ y z Y : F → ℝ) (K : F → Prop) (ν : Bool → F) : Prop where
  rho : ∀ j, ρ j = 3 / 2 ∨ ρ j = 5 / 2
  inj : ∀ h i j, i ≠ j → D h i < D h j ∨ D h j < D h i
  half : ∀ h i j, s i = h → s j ≠ h → D h i < D h j
  own : ∀ h, s (ν h) = h
  first : ∀ h i, s i = h → i ≠ ν h → D h (ν h) < D h i
  le : ∀ j, z j ≤ y j
  view : ∀ j, |y j + ρ j| ≤ 1 / 4 ∧ (y j + ρ j = 0 ∨ (ρ j = 5 / 2 ∧ ∃ h, (s j = h → y j + ρ j < 0) ∧ (s j ≠ h → 0 < y j + ρ j) ∧ ∀ i, D h i < D h j → ρ i ≠ ρ j))
  mu2y : ∀ j, ρ j = 3 / 2 → y j = -(3 / 2)
  near : ∀ i j, K j → s i = s j → D (s j) i < D (s j) j → y i ≤ Y j - ρ i
  oth : ∀ i j, K j → s i = s j → i ≠ j → K i ∨ y i = Y j ∨ y i = Y j - ρ i
  top : ∀ j, K j → j ≠ ν (s j) → Y j ≤ z (ν (s j)) + 5 / 2
  some2 : ∀ h, ∃ k, s k = h ∧ ρ k = 5 / 2
  other : ∀ h i, ∃ k, s k = h ∧ k ≠ ν h ∧ k ≠ i

namespace AtTwo

variable {F : Type*} {D : Bool → F → ℝ} {s : F → Bool} {ρ y z Y : F → ℝ} {K : F → Prop} {ν : Bool → F} {i j k : F}

theorem la_le (A : AtTwo D s ρ y z Y K ν) (h : ρ j = 5 / 2) : y j ≤ -(5 / 2) ∧ -(11 / 4) ≤ y j := by
  have h1 := abs_le.1 (A.view j).1
  rw [h] at h1
  refine ⟨?_, by linarith⟩
  rcases (A.view j).2 with h2 | ⟨-, h', h2, h3, h4⟩
  · rw [h] at h2; linarith
  · by_cases h5 : s j = h'
    · have := h2 h5; rw [h] at this; linarith
    · obtain ⟨k, k1, k2⟩ := A.some2 h'
      exact absurd (k2.trans h.symm) (h4 k (A.half h' k j k1 h5))

theorem la_far (A : AtTwo D s ρ y z Y K ν) (h : ρ j = 5 / 2) (hi : ρ i = 5 / 2) (hd : D (s j) i < D (s j) j) : y j = -(5 / 2) := by
  rcases (A.view j).2 with h2 | ⟨-, h', h2, h3, h4⟩
  · rw [h] at h2; linarith
  · exfalso
    by_cases h5 : s j = h'
    · subst h5; exact h4 i hd (hi.trans h.symm)
    · obtain ⟨k, k1, k2⟩ := A.some2 h'
      exact absurd (k2.trans h.symm) (h4 k (A.half h' k j k1 h5))

theorem level2 (A : AtTwo D s ρ y z Y K ν) (hK : K i) (hi : i ≠ ν (s i)) : 0 ≤ Y i := by
  have n1 := A.near _ i hK (A.own _) (A.first _ i rfl hi)
  rcases A.rho (ν (s i)) with r | r
  · have := A.mu2y (j := ν (s i)) r
    rw [r] at n1; linarith
  by_contra hY
  have hY := not_le.1 hY
  have ex : ∀ j, s j = s i → j ≠ ν (s i) → y j = -ρ j := fun j h1 h2 => by
    rcases A.rho j with h3 | h3
    · rw [h3]; exact A.mu2y (j := j) h3
    · rw [h3]; exact la_far A h3 r (by rw [h1]; exact A.first _ j h1 h2)
  obtain ⟨k, k1, k2, k3⟩ := A.other (s i) i
  have ek := ex k k1 k2
  have bν := (la_le A r).2
  rw [r] at n1
  rcases A.inj (s i) k i k3 with h | h
  · have := A.near k i hK k1 h
    linarith
  · rcases A.oth k i hK k1 k3 with h1 | h1 | h1
    · have a1 := A.near i k h1 k1.symm (by rw [k1]; exact h)
      have a2 := A.top k h1 (by rw [k1]; exact k2)
      have a3 := A.le (ν (s i))
      rw [k1] at a2
      rw [ex i rfl hi] at a1
      linarith
    · have := A.rho k
      rcases this with h2 | h2 <;> rw [h2] at ek <;> linarith
    · linarith

end AtTwo

/-! ## The state at a last step, in numbers -/

/-- **What holds at a last step in case C2 with the true colour, both leaders of the colour that `g` reads**, in numbers, for followers `F` in the two halves `false` and `true`; the names are those of
`SevenLastManyLeader.Snap`.  `hue`: who has its target near its row has the colour that `g` reads (`¬ TwoHues`); `two`: two followers have the other colour; `place`: the exact heights that the gate of `g` leaves;
`apart`: `SevenLastManyTrue.lead_apart`. -/
structure Shot {F : Type*} (D : Bool → F → ℝ) (s : F → Bool) (ρ y z Y : F → ℝ) (K : F → Prop) (g : F) (ν q : Bool → F) (V : Bool → ℝ) (a : ℝ) : Prop where
  rho : ∀ j, ρ j = 3 / 2 ∨ ρ j = 5 / 2
  inj : ∀ h i j, i ≠ j → D h i < D h j ∨ D h j < D h i
  rev : ∀ h i j, D h i < D h j → D (!h) j < D (!h) i
  half : ∀ h i j, s i = h → s j ≠ h → D h i < D h j
  own : ∀ h, s (ν h) = h
  first : ∀ h i, s i = h → i ≠ ν h → D h (ν h) < D h i
  size : ∀ h, ∃ i j, s i = h ∧ s j = h ∧ i ≠ j ∧ i ≠ ν h ∧ j ≠ ν h
  le : ∀ j, z j ≤ y j
  zg : z g = y g
  rg : ρ g = a
  view : ∀ j, |y j + ρ j| ≤ 1 / 4 ∧ (y j + ρ j = 0 ∨ (ρ j = a ∧ ∃ h, (s j = h → y j + ρ j < 0) ∧ (s j ≠ h → 0 < y j + ρ j) ∧ ∀ i, D h i < D h j → ρ i ≠ ρ j))
  why : (y g + a ≠ -(1 / 4) ∧ V (s g) ≠ -a ∧ ∀ i, D (s g) i < D (s g) g → ρ i ≠ a) ∨ (∃ h, s g ≠ h ∧ ∀ i, D h i < D h g → ρ i ≠ a) ∨
    (y g + a ≠ 0 ∧ ∀ h, (∀ i, D h i < D h g → ρ i ≠ a) → V h = -a)
  hue : ∀ j, |z j + ρ j| ≤ 1 / 4 → ρ j = a
  two : ∃ i j, i ≠ j ∧ ρ i ≠ a ∧ ρ j ≠ a
  call : ∀ j, ¬ K j → z j = y j
  near : ∀ i j, K j → s i = s j → D (s j) i < D (s j) j → y i ≤ Y j - ρ i
  tgt : ∀ j, K j → Y j - 5 / 2 ≤ z j
  lead : ∀ j, K j → ∀ h, V h ≤ Y j ∨ (ρ (ν h) = 3 / 2 ∧ y (ν h) ≤ Y j - 3 / 2 ∧ ∃ i, s i = h ∧ i ≠ ν h ∧ ρ i = 3 / 2 ∧ y i ≤ Y j - 3 / 2)
  oth : ∀ i j, K j → s i = s j → i ≠ j → K i ∨ y i = Y j ∨ y i = Y j - ρ i
  wrong : ∀ j, K j → j ≠ ν (s j) → j ≠ q (s j) → Y j - ρ j ≤ z j
  low : ∀ j, K j → j ≠ ν (s j) → y (ν (s j)) + ρ (ν (s j)) - 1 / 3 ≤ V (s j)
  top : ∀ j, K j → j ≠ ν (s j) → Y j ≤ z (ν (s j)) + 5 / 2
  place : ∀ h, V h = 0 ∨ V h = -(3 / 2) ∨ V h = -(5 / 2) ∨ ∃ j, (s j = h → y j + ρ j = -(1 / 4)) ∧ (s j ≠ h → y j + ρ j = 1 / 4) ∧ ∀ i, D h i < D h j → ρ i ≠ ρ j
  apart : ∀ i j, s i = s j → i ≠ j → z i ≠ y i → y j = -a → V (s i) < -a ∨ -a + 3 / 4 < V (s i)

namespace Shot

variable {F : Type*} {D : Bool → F → ℝ} {s : F → Bool} {ρ y z Y : F → ℝ} {K : F → Prop} {g : F} {ν q : Bool → F} {V : Bool → ℝ} {a : ℝ} {h : Bool} {i j k : F}

theorem bd (S : Shot D s ρ y z Y K g ν q V a) (j : F) : -(1 / 4) ≤ y j + ρ j ∧ y j + ρ j ≤ 1 / 4 := abs_le.1 (S.view j).1

/-- A follower of the other colour is exactly on its row. -/
theorem on (S : Shot D s ρ y z Y K g ν q V a) (h : ρ j ≠ a) : y j + ρ j = 0 := (S.view j).2.resolve_right fun h' => h h'.1

/-- ... and its target is more than `1/4` under its row, so it was called. -/
theorem sunk (S : Shot D s ρ y z Y K g ν q V a) (h : ρ j ≠ a) : z j + ρ j < -(1 / 4) ∧ K j := by
  have h1 := S.on h
  have h2 := S.le j
  have h3 : z j + ρ j < -(1 / 4) := by
    by_contra h3
    exact h (S.hue j (abs_le.2 ⟨not_lt.1 h3, by linarith⟩))
  exact ⟨h3, by_contra fun h4 => by have := S.call j h4; linarith⟩

theorem ds (S : Shot D s ρ y z Y K g ν q V a) (hj : j ≠ ν (s j)) : D (s j) (ν (s j)) < D (s j) j := S.first _ j rfl hj

/-- In each half there is a follower that is neither the nearest one nor `q`. -/
theorem free (S : Shot D s ρ y z Y K g ν q V a) (h : Bool) : ∃ k, s k = h ∧ k ≠ ν h ∧ k ≠ q h := by
  obtain ⟨i, j, h1, h2, ij, h3, h4⟩ := S.size h
  by_cases h5 : i = q h
  · exact ⟨j, h2, h4, fun h6 => ij (h5.trans h6.symm)⟩
  · exact ⟨i, h1, h3, h5⟩

/-- In each half there is a follower that is neither the nearest one nor `i`. -/
theorem other (S : Shot D s ρ y z Y K g ν q V a) (h : Bool) (i : F) : ∃ k, s k = h ∧ k ≠ ν h ∧ k ≠ i := by
  obtain ⟨k, j, h1, h2, ij, h3, h4⟩ := S.size h
  by_cases h5 : k = i
  · exact ⟨j, h2, h4, fun h6 => ij (h5.trans h6.symm)⟩
  · exact ⟨k, h1, h3, h5⟩

/-! ### The colour that `g` reads has rank `2` -/

section two

variable (S : Shot D s ρ y z Y K g ν q V (5 / 2))
include S

theorem mu2 (h : ρ j = 3 / 2) : y j = -(3 / 2) ∧ z j < -(7 / 4) ∧ K j := by
  have h0 : ρ j ≠ 5 / 2 := by rw [h]; norm_num
  have h1 := S.on h0
  obtain ⟨h2, h3⟩ := S.sunk h0
  rw [h] at h1 h2
  exact ⟨by linarith, by linarith, h3⟩

/-- **Each half has a follower of the colour that `g` reads**: else two followers beside the nearest one were sent under their rows. -/
theorem some2 (h : Bool) : ∃ k, s k = h ∧ ρ k = 5 / 2 := by
  by_contra hno
  have all : ∀ k, s k = h → ρ k = 3 / 2 := fun k hk => (S.rho k).resolve_right fun h' => hno ⟨k, hk, h'⟩
  obtain ⟨k, rfl, h2, h3⟩ := S.free h
  obtain ⟨a1, a2, a3⟩ := S.mu2 (all k rfl)
  have b1 := S.near _ k a3 (S.own _) (S.ds h2)
  have b2 := S.wrong k a3 h2 h3
  have c1 := all _ (S.own (s k))
  obtain ⟨c2, -, -⟩ := S.mu2 c1
  rw [c1, c2] at b1
  rw [all k rfl] at b2
  linarith

theorem la_le (h : ρ j = 5 / 2) : y j ≤ -(5 / 2) ∧ -(11 / 4) ≤ y j :=
  AtTwo.la_le ⟨S.rho, S.inj, S.half, S.own, S.first, S.le, S.view, fun _ hj => (S.mu2 hj).1, S.near, S.oth, S.top, S.some2, S.other⟩ h

/-- One of this colour that is not the nearest one of its colour in its half is exactly on its row. -/
theorem la_far (h : ρ j = 5 / 2) (hi : ρ i = 5 / 2) (hd : D (s j) i < D (s j) j) : y j = -(5 / 2) :=
  AtTwo.la_far ⟨S.rho, S.inj, S.half, S.own, S.first, S.le, S.view, fun _ hj => (S.mu2 hj).1, S.near, S.oth, S.top, S.some2, S.other⟩ h hi hd

/-- **A follower beside the nearest one was called at the level `0` or higher.** -/
theorem level2 (hK : K i) (hi : i ≠ ν (s i)) : 0 ≤ Y i :=
  AtTwo.level2 ⟨S.rho, S.inj, S.half, S.own, S.first, S.le, S.view, fun _ hj => (S.mu2 hj).1, S.near, S.oth, S.top, S.some2, S.other⟩ hK hi

/-- The exact heights that are left for a leader: `0`, one of the two rows, or the nearest one of its colour in its half is `1/4` under its row. -/
theorem gate2 (h : Bool) : V h = 0 ∨ V h = -(3 / 2) ∨ V h = -(5 / 2) ∨ ∃ c, s c = h ∧ ρ c = 5 / 2 ∧ y c = -(11 / 4) ∧ ∀ i, D h i < D h c → ρ i ≠ 5 / 2 := by
  refine (S.place h).imp_right (Or.imp_right (Or.imp_right ?_))
  rintro ⟨j, h1, h2, h3⟩
  rcases S.rho j with r | r
  · have e := (S.mu2 r).1
    by_cases h4 : s j = h
    · have := h1 h4; rw [e, r] at this; norm_num at this
    · have := h2 h4; rw [e, r] at this; norm_num at this
  · by_cases h4 : s j = h
    · have := h1 h4; rw [r] at this
      rw [r] at h3
      exact ⟨j, h4, r, by linarith, h3⟩
    · have := h2 h4; rw [r] at this
      linarith [(S.la_le r).1]

/-- **The followers of the colour that `g` reads are at rest.** -/
theorem la_rest (h : ρ j = 5 / 2) : z j = y j := by
  by_contra hne
  have hz := lt_of_le_of_ne (S.le j) hne
  have hK : K j := by_contra fun h' => hne (S.call j h')
  have t1 := S.tgt j hK
  have y1 := (S.la_le h).1
  by_cases jν : j = ν (s j)
  swap
  · linarith [S.level2 hK jν]
  have hY : Y j < 0 := by linarith
  have none : ∀ k, s k = s j → k ≠ j → ¬ K k := fun k h1 h2 h3 => by
    have h4 : k ≠ ν (s k) := by rw [h1, ← jν]; exact h2
    have h5 := S.top k h3 h4
    rw [h1, ← jν] at h5
    linarith [S.level2 h3 h4]
  have nomu : ∀ m, ρ m ≠ 5 / 2 → s m = !(s j) := fun m hm => by
    have h1 := (S.rho m).resolve_right hm
    have h2 : s m ≠ s j := fun h2 => none m h2 (fun h3 => hm (h3 ▸ h)) (S.mu2 h1).2.2
    revert h2; cases s m <;> cases s j <;> simp
  obtain ⟨m, hm, mν⟩ : ∃ m, ρ m ≠ 5 / 2 ∧ m ≠ ν (!(s j)) := by
    obtain ⟨m, m', h1, h2, h3⟩ := S.two
    by_cases h4 : m = ν (!(s j))
    · exact ⟨m', h3, fun h5 => h1 (h4.trans h5.symm)⟩
    · exact ⟨m, h2, h4⟩
  have sm := nomu m hm
  have l1 := S.low m (S.mu2 ((S.rho m).resolve_right hm)).2.2 (by rw [sm]; exact mν)
  rw [sm] at l1
  have l2 := (S.bd (ν (!(s j)))).1
  have l3 : V (!(s j)) ≤ Y j := by
    refine (S.lead j hK (!(s j))).resolve_right fun ⟨h1, h2, _⟩ => ?_
    rw [(S.mu2 h1).1] at h2; linarith
  obtain ⟨c, c1, c2, c3, c4⟩ : ∃ c, (s c = !(s j)) ∧ ρ c = 5 / 2 ∧ y c = -(11 / 4) ∧ (∀ i, D (!(s j)) i < D (!(s j)) c → ρ i ≠ 5 / 2) := by
    rcases S.gate2 (!(s j)) with h1 | h1 | h1 | h1
    · linarith
    · linarith
    · linarith
    · exact h1
  -- the reason for the target of `g`
  have sg : s g = s j ∨ (s g = !(s j)) := by cases s g <;> cases s j <;> simp
  have g1 : s g = s j → (∀ i, D (s g) i < D (s g) g → ρ i ≠ 5 / 2) → False := fun h1 h2 => by
    by_cases h3 : g = j
    · rw [← h3] at hne; exact hne S.zg
    · refine h2 j ?_ h
      rw [h1, jν, ← jν]
      have := S.first (s j) g h1 (by rw [← jν]; exact h3)
      rwa [← jν] at this
  have g2 : (s g = !(s j)) → (∀ i, D (s g) i < D (s g) g → ρ i ≠ 5 / 2) → g = c := fun h1 h2 => by
    by_contra h3
    rw [h1] at h2
    rcases S.inj (!(s j)) g c h3 with h4 | h4
    · exact c4 g h4 S.rg
    · exact h2 c h4 c2
  rcases S.why with ⟨h1, -, h3⟩ | ⟨h', h1, h2⟩ | ⟨h1, h2⟩
  · rcases sg with h4 | h4
    · exact g1 h4 h3
    · apply h1; rw [g2 h4 h3, c3]; norm_num
  · obtain ⟨k, k1, k2⟩ := S.some2 h'
    exact h2 k (S.half h' k g k1 h1) k2
  · have h3 : ∀ i, D (s g) i < D (s g) g → ρ i ≠ 5 / 2 := by
      rcases (S.view g).2 with h3 | ⟨-, h', -, -, h3⟩
      · rw [S.rg] at h3; exact absurd h3 h1
      · rw [S.rg] at h3
        by_cases h4 : s g = h'
        · rw [h4]; exact h3
        · obtain ⟨k, k1, k2⟩ := S.some2 h'
          exact absurd k2 (h3 k (S.half h' k g k1 h4))
    have h5 := h2 _ h3
    rcases sg with h4 | h4
    · exact g1 h4 h3
    · rw [h4] at h5; linarith

/-- **No target of the other colour is under the lowest row.** -/
theorem mu_deep (h : ρ j = 3 / 2) : -(5 / 2) ≤ z j := by
  obtain ⟨y1, z1, hK⟩ := S.mu2 h
  have t1 := S.tgt j hK
  by_cases jν : j = ν (s j)
  swap
  · linarith [S.level2 hK jν]
  by_contra hz
  have hz := not_le.1 hz
  have none : ∀ k, s k = s j → k ≠ j → ¬ K k := fun k h1 h2 h3 => by
    have h4 : k ≠ ν (s k) := by rw [h1, ← jν]; exact h2
    have h5 := S.top k h3 h4
    rw [h1, ← jν] at h5
    linarith [S.level2 h3 h4]
  have la : ∀ k, s k = s j → k ≠ j → ρ k = 5 / 2 := fun k h1 h2 => (S.rho k).resolve_left fun h3 => none k h1 h2 (S.mu2 h3).2.2
  have fit : ∀ k, s k = s j → k ≠ j → y k = Y j ∨ y k = Y j - 5 / 2 := fun k h1 h2 => by
    have := (S.oth k j hK h1 h2).resolve_left (none k h1 h2)
    rwa [la k h1 h2] at this
  -- one of two is exactly on its row, so the level of the call is this row
  have lev : Y j = -(5 / 2) := by
    obtain ⟨k, k', h1, h2, h3, h4, h5⟩ := S.size (s j)
    rw [← jν] at h4 h5
    have key : ∀ k k', s k = s j → s k' = s j → k ≠ j → k' ≠ j → D (s j) k < D (s j) k' → Y j = -(5 / 2) := fun k k' h1 h2 h4 h5 hd => by
      have e := S.la_far (la k' h2 h5) (la k h1 h4) (by rw [h2]; exact hd)
      rcases fit k' h2 h5 with h6 | h6 <;> rw [e] at h6 <;> linarith
    rcases S.inj (s j) k k' h3 with h6 | h6
    · exact key k k' h1 h2 h4 h5 h6
    · exact key k' k h2 h1 h5 h4 h6
  have all : ∀ k, s k = s j → k ≠ j → y k = -(5 / 2) := fun k h1 h2 => by
    rcases fit k h1 h2 with h3 | h3
    · rw [h3, lev]
    · have := (S.la_le (la k h1 h2)).2
      linarith
  have v1 : V (s j) ≤ -(5 / 2) := by
    rcases S.lead j hK (s j) with h1 | ⟨-, -, i, h1, h2, h3, -⟩
    · linarith
    · rw [← jν] at h2
      have := la i h1 h2
      rw [h3] at this; norm_num at this
  have v2 : V (s j) = -(5 / 2) := by
    rcases S.gate2 (s j) with h1 | h1 | h1 | ⟨c, h1, h2, h3, -⟩
    · linarith
    · linarith
    · exact h1
    · have := all c h1 fun h4 => by rw [h4, h] at h2; norm_num at h2
      linarith
  obtain ⟨k, k1, k2, k3⟩ := S.other (s j) j
  rcases S.apart j k k1.symm k3.symm (by rw [y1]; linarith) (all k k1 k3) with h1 | h1 <;> linarith

/-- **No leader is above the level that `g` reads.** -/
theorem lead_le (h : Bool) : V h ≤ 0 := by
  rcases S.gate2 h with h1 | h1 | h1 | ⟨c, rfl, c2, c3, c4⟩
  · linarith
  · linarith
  · linarith
  by_contra hV
  have hV := not_le.1 hV
  have noK : c ≠ ν (s c) → ¬ K c := fun h1 h2 => by
    have := S.level2 h2 h1
    have := S.tgt c h2
    have := S.le c
    linarith
  have noTwin : ρ (ν (s c)) = 3 / 2 → False := fun h1 => by
    have h2 : c ≠ ν (s c) := fun h3 => by rw [← h3, c2] at h1; norm_num at h1
    obtain ⟨-, -, hK⟩ := S.mu2 h1
    have h3 : Y (ν (s c)) < 0 := by
      rcases S.oth c _ hK (S.own _).symm h2 with h4 | h4 | h4
      · exact absurd h4 (noK h2)
      · linarith
      · rw [c2] at h4; linarith
    rcases S.lead _ hK (s c) with h4 | ⟨-, -, i, -, -, h5, h6⟩
    · linarith
    · rw [(S.mu2 h5).1] at h6; linarith
  have up : ∀ i, K i → 0 < Y i := fun i hi => by
    rcases S.lead i hi (s c) with h1 | ⟨h1, -⟩
    · linarith
    · exact (noTwin h1).elim
  obtain ⟨m, -, -, hm, -⟩ := S.two
  have rm := (S.rho m).resolve_right hm
  obtain ⟨-, -, Km⟩ := S.mu2 rm
  obtain ⟨k, k1, k2, k3⟩ := S.free (s m)
  rw [← k1] at k2 k3
  rcases S.rho k with r | r
  · obtain ⟨-, h2, h3⟩ := S.mu2 r
    have := S.wrong k h3 k2 k3
    rw [r] at this
    linarith [up k h3]
  · have km : k ≠ m := fun h => hm (h ▸ r)
    have b := (S.la_le r).1
    have um := up m Km
    have Kk : K k := by
      rcases S.oth k m Km k1 km with h | h | h
      · exact h
      · linarith
      · rw [r] at h; linarith
    have := S.tgt k Kk
    have := S.le k
    linarith [up k Kk]

end two

/-! ### The colour that `g` reads has rank `1` -/

section one

variable (S : Shot D s ρ y z Y K g ν q V (3 / 2))
include S

theorem mu1 (h : ρ j = 5 / 2) : y j = -(5 / 2) ∧ z j < -(11 / 4) ∧ K j := by
  have h0 : ρ j ≠ 3 / 2 := by rw [h]; norm_num
  have h1 := S.on h0
  obtain ⟨h2, h3⟩ := S.sunk h0
  rw [h] at h1 h2
  exact ⟨by linarith, by linarith, h3⟩

/-- **What a last step would be**: in some half only the nearest follower was called, all others rest at the height of the upper row, and the leader is exactly at one of three heights. -/
theorem lone : ∃ h, ρ (ν h) = 5 / 2 ∧ z (ν h) < -(11 / 4) ∧ y (ν h) = -(5 / 2) ∧ (∀ k, s k = h → k ≠ ν h → ¬ K k ∧ y k = -(3 / 2) ∧ ρ k = 3 / 2) ∧ (V h = 0 ∨ V h = -(3 / 2) ∨ V h = -(5 / 2)) := by
  have isν : ∀ m, ρ m = 5 / 2 → m = ν (s m) := fun m hm => by
    by_contra h
    obtain ⟨h1, h2, h3⟩ := S.mu1 hm
    have h4 := S.near _ m h3 (S.own _) (S.ds h)
    have h5 := S.tgt m h3
    have h6 := (S.bd (ν (s m))).1
    linarith
  obtain ⟨m, -, -, hm, -⟩ := S.two
  have hm := (S.rho m).resolve_left hm
  have mν := isν m hm
  obtain ⟨m1, m2, m3⟩ := S.mu1 hm
  have la : ∀ k, s k = s m → k ≠ m → ρ k = 3 / 2 := fun k h1 h2 => (S.rho k).resolve_right fun h3 => h2 (by rw [isν k h3, h1, ← mν])
  have none : ∀ k, s k = s m → k ≠ m → ¬ K k := fun k h1 h2 h3 => by
    have h4 : k ≠ ν (s k) := by rw [h1, ← mν]; exact h2
    have h5 := S.top k h3 h4
    have h6 := S.near _ k h3 (S.own _) (S.ds h4)
    rw [h1, ← mν] at h5 h6
    rw [hm, m1] at h6
    linarith
  have fit : ∀ k, s k = s m → k ≠ m → y k = Y m := fun k h1 h2 => by
    rcases (S.oth k m m3 h1 h2).resolve_left (none k h1 h2) with h3 | h3
    · exact h3
    · have h4 := (S.bd k).1
      have h5 := S.tgt m m3
      linarith
  have lev : Y m = -(3 / 2) := by
    obtain ⟨k, k', h1, h2, h3, h4, h5⟩ := S.size (s m)
    rw [← mν] at h4 h5
    have key : ∀ k k', s k = s m → s k' = s m → k ≠ m → k' ≠ m → D (s m) k < D (s m) k' → Y m = -(3 / 2) := fun k k' h1 h2 h4 h5 hd => by
      have r := la k h1 h4
      have r' := la k' h2 h5
      have e := fit k h1 h4
      have e' := fit k' h2 h5
      have up : y k ≤ -(3 / 2) := by
        rcases (S.view k).2 with h6 | ⟨-, h', h6, h7, h8⟩
        · rw [r] at h6; linarith
        · by_cases h9 : s k = h'
          · have := h6 h9; rw [r] at this; linarith
          · have h10 : h' = !(s m) := by rw [h1] at h9; revert h9; cases h' <;> cases s m <;> simp
            subst h10
            exact absurd (r'.trans r.symm) (h8 k' (S.rev _ _ _ hd))
      have dn : -(3 / 2) ≤ y k' := by
        rcases (S.view k').2 with h6 | ⟨-, h', h6, h7, h8⟩
        · rw [r'] at h6; linarith
        · by_cases h9 : s k' = h'
          · rw [← h9, h2] at h8
            exact absurd (r.trans r'.symm) (h8 k hd)
          · have := h7 h9; rw [r'] at this; linarith
      linarith
    rcases S.inj (s m) k k' h3 with h6 | h6
    · exact key k k' h1 h2 h4 h5 h6
    · exact key k' k h2 h1 h5 h4 h6
  refine ⟨s m, by rw [← mν]; exact hm, by rw [← mν]; exact m2, by rw [← mν]; exact m1, fun k h1 h2 => ?_, ?_⟩
  · rw [← mν] at h2
    exact ⟨none k h1 h2, (fit k h1 h2).trans lev, la k h1 h2⟩
  · rcases S.place (s m) with h1 | h1 | h1 | ⟨j, h1, h2, h3⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr h1)
    · exfalso
      by_cases h4 : s j = s m
      · have h5 := h1 h4
        by_cases h6 : j = m
        · rw [h6, m1, hm] at h5; norm_num at h5
        · rw [fit j h4 h6, lev, la j h4 h6] at h5; norm_num at h5
      · have h5 := h2 h4
        rcases S.rho j with r | r
        · obtain ⟨k, k1, k2, k3⟩ := S.other (s m) m
          exact h3 k (S.half _ _ _ k1 h4) ((la k k1 k3).trans r.symm)
        · rw [(S.mu1 r).1, r] at h5; norm_num at h5

end one

end Shot

/-! ## The state at the first last step, from the run -/

section state

open SevenLooseCut (inA)
open SevenSeenService (halfOf mem_half below far sigD same_half)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastFalls (Views)
open SevenLastBadInside (gate)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side home_still)
open SevenLastManyLeader (Sent Twin Level levels sent_of_low hue lift closest_one reads_one)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q ν ν' : Fin w.1.n} {s₀ s t u x T N J : ℕ} {B H X : ℝ} {a : Fin w.1.m}

/-- A follower that was not sent keeps its height. -/
theorem unsent (D : Duo r α c e b b' l l') (S' : Side r α c b' l' ν' s₀ t) (still : tgt r α c s₀ = plc r α c s₀) (hin : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', Inner w.1.n (plc r α c v q).1)
    (hq : q ∈ halfOf (plc r α c s₀) b') (hs : ¬ Sent r α c s₀ t q) (rest : tgt r α c t q = plc r α c t q) {v : ℕ} (h0 : s₀ ≤ v) (h1 : v ≤ t) : (plc r α c v q).2 = (plc r α c t q).2 := by
  refine le_antisymm (not_lt.1 fun h => hs ?_) (S'.flow.anti hq h0 h1 le_rfl)
  obtain ⟨u, a1, a2, a3, a4⟩ := sent_of_low D S' still hin hq h0 h1 le_rfl h
  exact ⟨u, a1, a2, a3, by rw [rest]; exact a4⟩

/-- **The old target of a leader at home**: it is not above the place; and it is not under the upper row if the place is not, for a half whose followers that were not sent are on the lower row or under it. -/
theorem keep_half (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (hin : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', Inner w.1.n (plc r α c v q).1)
    (h0 : (plc r α c t l').1 = b') (h0' : (tgt r α c t l').1 = b') (rest : ∀ k ∈ halfOf (plc r α c s₀) b', ¬ Sent r α c s₀ t k → tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 ≤ X - 5 / 2) :
    (tgt r α c t l').2 ≤ (plc r α c t l').2 ∧ (X - 3 / 2 ≤ (plc r α c t l').2 → X - 3 / 2 ≤ (tgt r α c t l').2) := by
  have F := S'.flow
  have p0 : -offs b' (plc r α c t l').1 = 0 := by rw [h0, offs_base O.duo.b0', neg_zero]
  have p0' : -offs b' (tgt r α c t l').1 = 0 := by rw [h0', offs_base O.duo.b0', neg_zero]
  rcases home_down F st p0 p0' with h | ⟨h1, w₀, w1, w2, h2, h3⟩
  · have h : (tgt r α c t l').2 = (plc r α c t l').2 := h
    rw [h]; exact ⟨le_rfl, id⟩
  refine ⟨h1, fun h4 => ?_⟩
  obtain ⟨k, hk, kν⟩ := S'.ex
  by_cases hs : Sent r α c s₀ t k
  · obtain ⟨x, x1, x2, x3, -⟩ := hs
    obtain ⟨hR, -⟩ := SevenLastManyStates.called_level O n8 card tT S S' x1 x2 JK hk x3
    have h : (tgt r α c t l').2 = (plc r α c t l').2 := home_still F hk kν x1 x2.le hR p0 p0'
    rw [h]; exact h4
  · obtain ⟨r1, r2⟩ := rest k hk hs
    have h5 := unsent O.duo S' still hin hk hs r1 w1 w2.le
    have h6 := h3 k (F.sub hk)
    have h6 : (plc r α c w₀ l').2 - 3 / 4 ≤ (plc r α c w₀ k).2 := h6
    have h2 : (plc r α c t l').2 ≤ (plc r α c w₀ l').2 := h2
    linarith

/-- **A half whose nearest follower alone was called, under the upper row**: its leader is at home strictly between the two heights `X - 7/4` and `X - 3/2`. -/
theorem alone_home (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (hin : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', Inner w.1.n (plc r α c v q).1)
    (split : ∀ q ∈ SevenLooseHalves.folls (plc r α c s₀), q ∈ halfOf (plc r α c s₀) b ∨ q ∈ halfOf (plc r α c s₀) b')
    (lo : ∀ q ∈ SevenLooseHalves.folls (plc r α c s₀), X - 5 / 2 ≤ (plc r α c t q).2) (data : ∀ k ∈ halfOf (plc r α c s₀) b', k ≠ ν' → ¬ Sent r α c s₀ t k ∧ tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 = X - 3 / 2 ∧ below w.1.col k = 3 / 2)
    (rν : below w.1.col ν' = 5 / 2) (zν : (tgt r α c t ν').2 < X - 11 / 4) (yν : (plc r α c t ν').2 = X - 5 / 2) (h0 : (plc r α c t l').1 = b') : X - 7 / 4 < (plc r α c t l').2 ∧ (plc r α c t l').2 < X - 3 / 2 := by
  have F := S'.flow
  obtain ⟨x, x1, x2, x3, x4⟩ := SevenLastManyStates.pending_call O.duo st still (hin t st le_rfl ν' F.mem) fun h => by rw [h] at zν; linarith
  obtain ⟨⟨X', k, k1, k2, p1, p2, oth, -, -, land⟩, -⟩ := SevenLastManyStates.called_level O n8 card tT S S' x1 x2 JK F.mem x3
  obtain ⟨q, hq, qν⟩ := S'.ex
  have flat : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ ν' → below w.1.col q = 3 / 2 ∧ (plc r α c v q).2 = X - 3 / 2 := fun v h1 h2 q hq h => by
    obtain ⟨d1, d2, d3, d4⟩ := data q hq h
    exact ⟨d4, (unsent O.duo S' still hin hq d1 d2 h1 h2).trans d3⟩
  obtain ⟨c0, c1, -⟩ := F.sg.pos ν' F.mem k k1 k2
  have k3 : (k : ℝ) ≤ 2 := by rw [card] at k2; exact_mod_cast k2
  obtain ⟨f1, f2⟩ := flat x x1 x2.le q hq qν
  have eX : X' = X - 3 / 2 := by
    rcases oth q hq qν with h | h
    · have h : (plc r α c x q).2 = X' := h
      linarith
    · have h : (plc r α c x q).2 = X' - below w.1.col q := h
      have land : X' - (k + 1 / 2) ≤ (tgt r α c (x + 1) ν').2 := land
      rw [x4] at land; linarith
  have anti : ∀ g ∈ SevenLooseHalves.folls (plc r α c s₀), ∀ v v', s₀ ≤ v → v ≤ v' → v' ≤ t → (plc r α c v' g).2 ≤ (plc r α c v g).2 := fun g hg v v' h1 h2 h3 =>
    (split g hg).elim (fun h => S.flow.anti h h1 h2 h3) fun h => F.anti h h1 h2 h3
  have := lone_home (Y₀ := X - 3 / 2) F x1 x2.le flat ⟨hq, qν⟩ rν (fun v h1 h2 g hg => by linarith [lo g hg, anti g hg v t h1 h2 le_rfl]) anti (by rw [p1]; exact c0) (by rw [p2, eX]; linarith) (by rw [h0, offs_base O.duo.b0', neg_zero])
  exact ⟨by linarith [this.1], this.2⟩

/-- **The state at the first last step in case C2 with the true colour, if both leaders have the colour that `g` reads**, for the level `X`: places and targets only at `t`.  `la` are the followers with this colour, `mu` the
others. -/
structure State (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  rank : rk (palette w.1.col) (w.1.col g) = 2
  two : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col g) ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ w.1.col g
  some : ∀ β p, Leads (plc r α c t) β p → ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = w.1.col g
  la : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col g → tgt r α c t k = plc r α c t k ∧ X - 11 / 4 ≤ (plc r α c t k).2 ∧ (plc r α c t k).2 ≤ X - 5 / 2
  far : ∀ β j i, Base w.1.n β → Inner w.1.n (plc r α c t j).1 → Inner w.1.n (plc r α c t i).1 → Own β (plc r α c t j).1 → Own β (plc r α c t i).1 → w.1.col j = w.1.col g → w.1.col i = w.1.col g →
    |(plc r α c t i).1 - β| < |(plc r α c t j).1 - β| → (plc r α c t j).2 = X - 5 / 2
  mu : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j ≠ w.1.col g → (plc r α c t j).2 = X - 3 / 2 ∧ X - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 < X - 7 / 4
  lead : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).2 ≤ X ∧ ((plc r α c t p).2 ≤ X - 5 / 2 ∨ X - 3 / 2 ≤ (plc r α c t p).2 ∨ ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = w.1.col g ∧
    (plc r α c t k).2 = X - 11 / 4 ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col g → |(plc r α c t k).1 - β| ≤ |(plc r α c t i).1 - β|)
  keep : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).2 ≤ (plc r α c t p).2 ∧ (X - 3 / 2 ≤ (plc r α c t p).2 → X - 3 / 2 ≤ (tgt r α c t p).2)

end state

/-! ## The state at the first last step, from the run -/

section state

open SevenLooseCut (inA)
open SevenSeenService (halfOf mem_half below far sigD same_half)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastFalls (Views)
open SevenLastBadInside (gate)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side home_still)
open SevenLastManyLeader (Sent Twin Level levels sent_of_low hue lift closest_one reads_one)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q ν ν' : Fin w.1.n} {s₀ s t u x T N J : ℕ} {B H X : ℝ} {a : Fin w.1.m}

set_option maxHeartbeats 1600000 in
/-- **C2 with the true colour and both leaders of this colour gives `State`** at a last step `t` after a rest at `s₀`: in particular the colour has rank `2`. -/
theorem state_of_run (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (sink : SevenLoosePending.AllSink r α c t) (call : SevenLooseCut.Called r α c t g) (hga : w.1.col g = a) (V : Views w.1.col (plc r α c t) g a X) (nt : ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t))
    (ap : ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β → tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = row X (rk (palette w.1.col) a) →
      (plc r α c t p).2 < row X (rk (palette w.1.col) a) ∨ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2) (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a) : State r α c g X t := by
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p h => (home₂ β p h).1
  have D := O.duo
  have F := S.flow
  have F' := S'.flow
  have ho := D.even
  have hn := D.n5
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).all D)
  have hgi := call.1
  obtain ⟨eg, -, hT⟩ := D.look call.2.1
  have hne : (tgt r α c (t + 1) g).2 ≠ (plc r α c t g).2 := fun h => call.2.2 (Prod.ext (by
    have hcy : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    exact (Settle.inner_at hn hcy (Settle.same_inner hn (D.cells t) hcy hgi)).trans (Settle.inner_at hn (D.cells t) hgi).symm) h)
  have inn : ∀ {q}, Foll w.1.n (plc r α c t q).1 → Inner w.1.n (plc r α c t q).1 := fun h => SevenLooseHalt.inner_of tm h
  have hh : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ ↔ Foll w.1.n (plc r α c t q).1 ∧ Own γ (plc r α c t q).1 := same_half tm₀ tm
  have hfar : ∀ {γ q}, Inner w.1.n (plc r α c t q).1 → far (plc r α c s₀) γ q = |(plc r α c t q).1 - γ| := fun h => by unfold far; rw [D.column s₀ h]
  -- both halves
  let bs : Bool → ℝ := fun h => cond h b' b
  let ld : Bool → Fin w.1.n := fun h => cond h l' l
  let nu : Bool → Fin w.1.n := fun h => cond h ν' ν
  have hL : ∀ h, Leads (plc r α c t) (bs h) (ld h) := fun h => by cases h; exacts [D.lead t, D.lead' t]
  have hL' : ∀ {β p}, Leads (plc r α c t) β p → ∃ h, β = bs h ∧ p = ld h := fun {β p} hp => by
    rcases D.third hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, h1, h2⟩
    · exact ⟨true, h1, h2⟩
  have bne : ∀ {h h'}, h ≠ h' → bs h ≠ bs h' := fun {h h'} hne => by
    cases h <;> cases h' <;> first | exact absurd rfl hne | exact D.ne | exact D.ne.symm
  obtain ⟨q₁, lv, rs⟩ := levels O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still
  obtain ⟨q₂, lv', rs'⟩ := levels O n8 card tT st S S' JK still
  -- the rows
  have hr : ∀ {d}, d ∈ palette w.1.col → (rk (palette w.1.col) d : ℝ) + 1 / 2 = 3 / 2 ∨ (rk (palette w.1.col) d : ℝ) + 1 / 2 = 5 / 2 := fun {d} hd => by
    have h1 := rk_pos hd
    have h2 := rk_le (palette w.1.col) d
    rw [card] at h2
    have : rk (palette w.1.col) d = 1 ∨ rk (palette w.1.col) d = 2 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have hcol : ∀ {d d'}, d ∈ palette w.1.col → d' ∈ palette w.1.col → ((rk (palette w.1.col) d : ℝ) + 1 / 2 = rk (palette w.1.col) d' + 1 / 2 ↔ d = d') := fun hd hd' =>
    ⟨fun h => rk_eq_of_mem hd hd' (by have : (rk (palette w.1.col) _ : ℝ) = rk (palette w.1.col) _ := add_right_cancel h
                                      exact_mod_cast this), fun h => by rw [h]⟩
  have mp := mem_palette w.1.col
  have mh : ∀ j, hue w.1.col g a j ∈ palette w.1.col := fun j => by unfold hue; split_ifs; exacts [V.mem, mp j]
  -- the leaders have the colour that `g` reads, and it is the colour of `g`
  have lc : ∀ h, w.1.col (ld h) = a := fun h => hld _ _ (hL h)
  have hu : ∀ j, hue w.1.col g a j = w.1.col j := fun j => by unfold hue; split_ifs with h; exacts [by rw [h, hga], rfl]
  have mu2 : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a) ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ a := by
    have key : ∀ j, w.1.col j ≠ a → Inner w.1.n (plc r α c t j).1 := fun j hj β hβ hw => hj (hld β j ⟨hβ, hw⟩)
    obtain ⟨p', hp'⟩ : ∃ p', w.1.col p' ≠ a := by
      obtain ⟨i₁, i₂, h7⟩ := D.two
      by_cases h8 : w.1.col i₁ = a
      · exact ⟨i₂, fun h9 => h7 (h8.trans h9.symm)⟩
      · exact ⟨i₁, h8⟩
    obtain ⟨p'', h7, h8⟩ := w.2.2.2 p'
    have hp'' : w.1.col p'' ≠ a := by rw [h8]; exact hp'
    exact ⟨p'', p', h7, ⟨key _ hp'', hp''⟩, key _ hp', hp'⟩
  -- the reading and the gate of `g`
  obtain ⟨d, hd, hdf, X₀, hG⟩ := (gate tm (O.no_wait tT) (SevenLooseOver.no_home ((JK t st le_rfl).all D) ho hn) hgi.foll hT).resolve_left fun h => hne (congrArg Prod.snd h)
  have place := gate_exact tm ho n8 card home hgi.foll hd hdf hG V fun d hd => by
    by_cases h : d = a
    · exact ⟨g, hgi.foll, by rw [hu, hga, h]⟩
    · obtain ⟨i, -, -, ⟨hi, hia⟩, -⟩ := mu2
      refine ⟨i, hi.foll, (hu i).trans ?_⟩
      by_contra h1
      have h2 : ({a, w.1.col i, d} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [V.mem, mp _, hd]
      have h3 := Finset.card_le_card h2
      rw [card, Finset.card_eq_three.2 ⟨a, w.1.col i, d, fun h => hia h.symm, fun h' => h h'.symm, h1, rfl⟩] at h3
      omega
  -- the followers, with their halves
  let G := {j : Fin w.1.n // Inner w.1.n (plc r α c t j).1}
  let sd : G → Bool := fun j => if Own b (plc r α c t j.1).1 then false else true
  have hs : ∀ (j : G) h, sd j = h ↔ Own (bs h) (plc r α c t j.1).1 := fun j h => by
    by_cases h1 : Own b (plc r α c t j.1).1
    · have h2 : ¬ Own b' (plc r α c t j.1).1 := fun h2 => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol j.2.foll) h1 h2)
      cases h <;> simp [sd, bs, h1, h2]
    · have h2 : Own b' (plc r α c t j.1).1 := by
        by_contra h2
        exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 h1 h2)
      cases h <;> simp [sd, bs, h1, h2]
  have hH : ∀ {j : G} {h}, sd j = h → j.1 ∈ halfOf (plc r α c s₀) (bs h) := fun {j h} h1 => hh.2 ⟨j.2.foll, (hs j h).1 h1⟩
  have hI : ∀ {q γ}, q ∈ halfOf (plc r α c s₀) γ → Inner w.1.n (plc r α c t q).1 := fun h => inn (hh.1 h).1
  have nm : ∀ h, nu h ∈ halfOf (plc r α c s₀) (bs h) := fun h => by cases h; exacts [F.mem, F'.mem]
  let nG : Bool → G := fun h => ⟨nu h, hI (nm h)⟩
  let qf : Bool → Fin w.1.n := fun h => cond h q₂ q₁
  let qG : Bool → G := fun h => if h1 : Inner w.1.n (plc r α c t (qf h)).1 then ⟨qf h, h1⟩ else nG h
  let L : Bool → Fin w.1.n → ℝ → Prop := fun h f Y => (∀ q ∈ halfOf (plc r α c s₀) (bs h), far (plc r α c s₀) (bs h) q < far (plc r α c s₀) (bs h) f → (plc r α c t q).2 ≤ Y - below w.1.col q) ∧
    Y - 5 / 2 ≤ (tgt r α c t f).2 ∧ (∀ h', (plc r α c t (ld h')).2 ≤ Y ∨ Twin r α c (bs h') (nu h') s₀ t Y) ∧
    (∀ q ∈ halfOf (plc r α c s₀) (bs h), q ≠ f → Sent r α c s₀ t q ∨ (plc r α c t q).2 = Y ∨ (plc r α c t q).2 = Y - below w.1.col q) ∧
    (f ≠ nu h → (f ≠ qf h → Y - below w.1.col f ≤ (tgt r α c t f).2) ∧ (plc r α c t (nu h)).2 + below w.1.col (nu h) - 1 / 3 ≤ (plc r α c t (ld h)).2 ∧ Y ≤ (tgt r α c t (nu h)).2 + 5 / 2)
  have hY : ∀ j : G, ∃ Y, Sent r α c s₀ t j.1 → L (sd j) j.1 Y := fun j => by
    by_cases h : Sent r α c s₀ t j.1
    · have h1 := hH (j := j) rfl
      cases h2 : sd j <;> rw [h2] at h1
      · obtain ⟨Y, hl⟩ := lv j.1 h1 h
        exact ⟨Y, fun _ => ⟨hl.near, hl.tgt, fun h' => by cases h'; exacts [hl.lead', hl.lead], hl.oth, fun h3 => ⟨hl.wrong h3, hl.low h3, hl.top h3⟩⟩⟩
      · obtain ⟨Y, hl⟩ := lv' j.1 h1 h
        exact ⟨Y, fun _ => ⟨hl.near, hl.tgt, fun h' => by cases h'; exacts [hl.lead, hl.lead'], hl.oth, fun h3 => ⟨hl.wrong h3, hl.low h3, hl.top h3⟩⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Y hY using hY
  have rest : ∀ j : G, ¬ Sent r α c s₀ t j.1 → tgt r α c t j.1 = plc r α c t j.1 := fun j h => by
    have h1 := hH (j := j) rfl
    cases h2 : sd j <;> rw [h2] at h1
    · exact rs j.1 h1 h
    · exact rs' j.1 h1 h
  have ne1 : ∀ {j k : G}, j ≠ k → j.1 ≠ k.1 := fun h h' => h (Subtype.ext h')
  have hB : ∀ h, Base w.1.n (bs h) := fun h => (hL h).1
  have hbel : ∀ j, below w.1.col j = rk (palette w.1.col) (w.1.col j) + 1 / 2 := fun j => rfl
  have shot : Shot (F := G) (fun h j => |(plc r α c t j.1).1 - bs h|) sd (fun j => rk (palette w.1.col) (w.1.col j.1) + 1 / 2) (fun j => (plc r α c t j.1).2 - X) (fun j => (tgt r α c t j.1).2 - X)
      (fun j => Y j - X) (fun j => Sent r α c s₀ t j.1) ⟨g, hgi⟩ nG qG (fun h => (plc r α c t (ld h)).2 - X) (rk (palette w.1.col) a + 1 / 2) := by
    constructor
    case rho => exact fun j => hr (mp _)
    case rg => rw [hga]
    case inj =>
      intro h i j ij
      refine lt_or_gt_of_ne fun h1 => ij (Subtype.ext ?_)
      exact closest_one tm ho (hB h) i.2.foll j.2.foll h1.le h1.ge
    case rev =>
      intro h i j h1
      obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs (tm.onCol i.2.foll))
      obtain ⟨u3, u4⟩ := abs_le.1 (onCol_abs (tm.onCol j.2.foll))
      have h2 := bne (h := h) (h' := !h) (by cases h <;> decide)
      rcases (base_even ho).1 (hB h) with h3 | h3 <;> rcases (base_even ho).1 (hB (!h)) with h4 | h4
      · exact absurd (h3.trans h4.symm) h2
      · rw [h3, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h1
        rw [h4, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [h3, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
        rw [h4, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · exact absurd (h3.trans h4.symm) h2
    case half =>
      intro h i j h1 h2
      by_contra h3
      have h4 : sd j = !h := by revert h2; cases sd j <;> cases h <;> simp
      exact SevenLastHomeInside.closer tm ho (hB (!h)) (hB h) (bne (by cases h <;> decide)) ⟨j.2, (hs j _).1 h4⟩ ⟨i.2, (hs i h).1 h1⟩ (not_lt.1 h3)
    case own => exact fun h => (hs _ h).2 (hh.1 (nm h)).2
    case first =>
      intro h i h1 h2
      have h3 := hH h1
      have h4 := ne1 h2
      rw [← hfar i.2, ← hfar (nG h).2]
      cases h
      · exact F.min i.1 h3 h4
      · exact F'.min i.1 h3 h4
    case size =>
      intro h
      have key : ∃ i ∈ halfOf (plc r α c s₀) (bs h), ∃ j ∈ halfOf (plc r α c s₀) (bs h), i ≠ j ∧ i ≠ nu h ∧ j ≠ nu h := by
        cases h
        · obtain ⟨i, h1, h2⟩ := S.ex
          obtain ⟨j, h3, h4, h5⟩ := S.three i h1 h2
          exact ⟨i, h1, j, h3, h5.symm, h2, h4⟩
        · obtain ⟨i, h1, h2⟩ := S'.ex
          obtain ⟨j, h3, h4, h5⟩ := S'.three i h1 h2
          exact ⟨i, h1, j, h3, h5.symm, h2, h4⟩
      obtain ⟨i, h1, j, h2, ij, h3, h4⟩ := key
      exact ⟨⟨i, hI h1⟩, ⟨j, hI h2⟩, (hs _ h).2 (hh.1 h1).2, (hs _ h).2 (hh.1 h2).2, fun h' => ij (congrArg Subtype.val h'), fun h' => h3 (congrArg Subtype.val h'), fun h' => h4 (congrArg Subtype.val h')⟩
    case le => exact fun j => by have := sink j.1 j.2; linarith
    case zg => rw [eg]
    case view =>
      intro j
      have e0 : (plc r α c t j.1).2 - X + (rk (palette w.1.col) (w.1.col j.1) + 1 / 2) = gap w.1.col (plc r α c t) X j.1 := by unfold gap rowOf row; ring
      have off : ∀ h, Towards (plc r α c t) (bs h) j.1 (gap w.1.col (plc r α c t) X j.1) → w.1.col j.1 = a → (∀ i, i ≠ j.1 → Inner w.1.n (plc r α c t i).1 → w.1.col i = a → |(plc r α c t j.1).1 - bs h| ≤ |(plc r α c t i).1 - bs h|) →
          (rk (palette w.1.col) (w.1.col j.1) : ℝ) + 1 / 2 = rk (palette w.1.col) a + 1 / 2 ∧ ∃ h, (sd j = h → gap w.1.col (plc r α c t) X j.1 < 0) ∧ (sd j ≠ h → 0 < gap w.1.col (plc r α c t) X j.1) ∧
            ∀ i : G, |(plc r α c t i.1).1 - bs h| < |(plc r α c t j.1).1 - bs h| → (rk (palette w.1.col) (w.1.col i.1) : ℝ) + 1 / 2 ≠ rk (palette w.1.col) (w.1.col j.1) + 1 / 2 := fun h tw hc hk => by
        refine ⟨by rw [hc], h, fun h1 => (tw.resolve_right fun h2 => h2.2 ((hs j h).1 h1)).1, fun h1 => (tw.resolve_left fun h2 => h1 ((hs j h).2 h2.2)).1, fun i h1 h2 => ?_⟩
        exact absurd h1 (not_lt.2 (hk i.1 (fun h3 => by rw [h3] at h1; exact lt_irrefl _ h1) i.2 (((hcol (mp _) (mp _)).1 h2).trans hc)))
      rw [e0]
      by_cases jg : j.1 = g
      · have e1 : gap w.1.col (plc r α c t) X j.1 = (plc r α c t g).2 - row X (rk (palette w.1.col) a) := by rw [jg, ← hga]; rfl
        refine ⟨by rw [e1]; exact V.own.1, or_iff_not_imp_left.2 fun h => ?_⟩
        rw [e1] at h
        obtain ⟨β, p, hp, hpc, tw, hk⟩ := V.own.2 h
        obtain ⟨h, rfl, rfl⟩ := hL' hp
        rw [← jg] at tw hk
        refine off h (by rw [e1, ← jg]; exact tw) (by rw [jg, hga]) fun i h1 h2 h3 => hk i h1 h2.foll h3
      · obtain ⟨h0, h0'⟩ := V.others j.1 jg j.2.foll
        refine ⟨h0, or_iff_not_imp_left.2 fun h => ?_⟩
        obtain ⟨β, p, hp, hpc, tw, hk, hkg⟩ := h0' h
        obtain ⟨h, rfl, rfl⟩ := hL' hp
        have hc : w.1.col j.1 = a := hpc.symm.trans (lc h)
        refine off h tw hc fun i h1 h2 h3 => ?_
        by_cases ig : i = g
        · rw [ig]; exact hkg hc.symm
        · exact hk i ig h2.foll (h3.trans hc.symm)
    case why =>
      obtain ⟨a', X', V', κ, s, -, -, hz, hw⟩ := (SevenLastDown.look_why tm ho hgi.foll hT home).resolve_left fun h => hne (congrArg Prod.snd h)
      -- the two readings are the same
      obtain ⟨rfl, rfl⟩ : a' = a ∧ X' = X := reads_one tm ho n8 V' V
      have hgs : (plc r α c t g).2 - X' + (rk (palette w.1.col) a' + 1 / 2) ≠ s := fun h => hne (by
        rw [hz]; unfold row
        rw [show X' - ((rk (palette w.1.col) a' : ℝ) + 1 / 2) + s - (plc r α c t g).2 = 0 by linarith]; ring)
      have clo : ∀ {h}, SevenLastDown.Closest (plc r α c t) w.1.col a' g (bs h) ↔ ∀ i : G, |(plc r α c t i.1).1 - bs h| < |(plc r α c t g).1 - bs h| → (rk (palette w.1.col) (w.1.col i.1) : ℝ) + 1 / 2 ≠ rk (palette w.1.col) a' + 1 / 2 :=
        fun {h} => ⟨fun h1 i h2 h3 => absurd (h1 i.1 (fun h4 => by rw [h4] at h2; exact lt_irrefl _ h2) i.2.foll ((hcol (mp _) V.mem).1 h3)) (not_le.2 h2),
          fun h1 k _ hk hkc => not_lt.1 fun h2 => h1 ⟨k, inn hk⟩ h2 (by rw [hkc])⟩
      have onr : ∀ {h}, (plc r α c t (ld h)).2 - X' = -((rk (palette w.1.col) a' : ℝ) + 1 / 2) ↔ (plc r α c t (ld h)).2 = row X' (rk (palette w.1.col) a') := fun {h} => by
        unfold row; constructor <;> intro h1 <;> linarith
      rcases hw with ⟨rfl, ⟨β, p, hp, h1, h2, h3, h4⟩, h5⟩ | ⟨rfl, β, p, hp, h1, h2, h3⟩ | ⟨rfl, h1⟩
      · left
        obtain ⟨h, rfl, rfl⟩ := hL' hp
        have e : sd ⟨g, hgi⟩ = h := (hs _ h).2 h2
        rw [e]
        exact ⟨hgs, fun h6 => h3 (onr.1 h6), clo.1 h4⟩
      · right; left
        obtain ⟨h, rfl, rfl⟩ := hL' hp
        exact ⟨h, fun h6 => h2 ((hs _ h).1 h6), clo.1 h3⟩
      · right; right
        refine ⟨hgs, fun h h3 => ?_⟩
        rcases h1 with ⟨β, q, hq, h2, -⟩ | h2
        · rw [hld _ _ hq] at h2; exact absurd h2 (lt_irrefl _)
        · exact onr.2 (h2 _ _ (hL h) (lc h) (clo.2 h3))
    case hue =>
      intro j hj
      have h1 : j.1 ∉ offRows r α c X t := fun h5 => by
        have h6 := (mem_off.1 h5).2
        rw [show (tgt r α c t j.1).2 - rowOf w.1.col X j.1 = (tgt r α c t j.1).2 - X + (rk (palette w.1.col) (w.1.col j.1) + 1 / 2) by unfold rowOf row; ring] at h6
        linarith
      have h2 : g ∉ offRows r α c X t := fun h5 => by
        have h6 := (mem_off.1 h5).2
        have h7 := V.own.1
        rw [← hga] at h7
        have h8 : |(plc r α c t g).2 - rowOf w.1.col X g| ≤ 1 / 4 := h7
        rw [eg] at h6; linarith
      by_contra h3
      exact nt ⟨j.1, g, ⟨h1, j.2⟩, ⟨h2, hgi⟩, fun h4 => h3 (by rw [h4, hga])⟩
    case two =>
      obtain ⟨i, j, ij, ⟨h1, h2⟩, h3, h4⟩ := mu2
      exact ⟨⟨i, h1⟩, ⟨j, h3⟩, fun h => ij (congrArg Subtype.val h), fun h => h2 ((hcol (mp _) V.mem).1 h), fun h => h4 ((hcol (mp _) V.mem).1 h)⟩
    case apart =>
      intro i j h1 h2 h3 h4
      have e : (plc r α c t j.1).2 = row X (rk (palette w.1.col) a) := by unfold row; linarith
      have hj := (hs j (sd i)).1 h1.symm
      rcases ap (bs (sd i)) (ld (sd i)) i.1 j.1 (hL _) (mem_half.2 ⟨i.2.foll, (hs i _).1 rfl⟩) (fun h => h3 (by rw [h])) (mem_half.2 ⟨j.2.foll, hj⟩) (ne1 h2).symm e with h5 | h5 <;> unfold row at h5
      · left; linarith
      · right; linarith
    case call => exact fun j h => by rw [rest j h]
    case near =>
      intro i j hj hij h1
      have h2 := (hY j hj).1 i.1 (hH hij) (by rw [hfar i.2, hfar j.2]; exact h1)
      rw [hbel] at h2; linarith
    case tgt => exact fun j hj => by have := (hY j hj).2.1; linarith
    case lead =>
      intro j hj h
      rcases (hY j hj).2.2.1 h with h1 | ⟨h1, h2, k, h3, h4, h5, h6⟩
      · left; linarith
      · right
        refine ⟨?_, by simp only [nG]; linarith, ⟨k, hI h3⟩, (hs _ h).2 (hh.1 h3).2, fun h' => h4 (congrArg Subtype.val h'), ?_, by linarith⟩
        · simp only [nG]; rw [h1]; norm_num
        · rw [h5]; norm_num
    case oth =>
      intro i j hj hij h1
      rcases (hY j hj).2.2.2.1 i.1 (hH hij) (ne1 h1) with h2 | h2 | h2
      · exact .inl h2
      · right; left; linarith
      · right; right; rw [hbel] at h2; linarith
    case wrong =>
      intro j hj h1 h2
      have h3 := ((hY j hj).2.2.2.2 (ne1 h1)).1 fun h3 => h2 (Subtype.ext (by
        have : Inner w.1.n (plc r α c t (qf (sd j))).1 := h3 ▸ j.2
        simp only [qG]; rw [dite_eq_left this]; exact h3))
      rw [hbel] at h3; linarith
    case low =>
      intro j hj h1
      have h3 := ((hY j hj).2.2.2.2 (ne1 h1)).2.1
      rw [hbel] at h3; simp only [nG]; linarith
    case top =>
      intro j hj h1
      have h3 := ((hY j hj).2.2.2.2 (ne1 h1)).2.2
      simp only [nG]; linarith
    case place =>
      intro h
      have e1 : ∀ j : G, lift (plc r α c t) w.1.col g a X j.1 = (plc r α c t j.1).2 - X + (rk (palette w.1.col) (w.1.col j.1) + 1 / 2) := fun j => by unfold lift; rw [hu]; ring
      rcases place _ _ (hL h) with h1 | h1 | h1 | ⟨k, hk, h1, h2, h3⟩
      · left; linarith
      · right; left; linarith
      · right; right; left; linarith
      · right; right; right
        have e2 := e1 ⟨k, inn hk⟩
        refine ⟨⟨k, inn hk⟩, fun h4 => ?_, fun h4 => ?_, fun j h4 h5 => h3 j.1 j.2.foll h4 (by rw [hu, hu]; exact (hcol (mp _) (mp _)).1 h5)⟩
        · rw [← e2]; exact h1 ((hs ⟨k, inn hk⟩ h).1 h4)
        · rw [← e2]; exact h2 fun h5 => h4 ((hs ⟨k, inn hk⟩ h).2 h5)
  have hinn : ∀ {γ}, ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) γ, Inner w.1.n (plc r α c v q).1 := fun {γ} v h1 h2 q hq => D.inner v (hI hq)
  have hfol : ∀ q ∈ SevenLooseHalves.folls (plc r α c s₀), Inner w.1.n (plc r α c t q).1 := fun q hq => D.inner t (SevenLooseHalves.mem_folls.1 hq)
  have split : ∀ q ∈ SevenLooseHalves.folls (plc r α c s₀), q ∈ halfOf (plc r α c s₀) b ∨ q ∈ halfOf (plc r α c s₀) b' := fun q hq => by
    have h1 := hH (j := ⟨q, hfol q hq⟩) rfl
    cases h2 : sd ⟨q, hfol q hq⟩ <;> rw [h2] at h1
    · exact .inl h1
    · exact .inr h1
  have ra : (rk (palette w.1.col) a : ℝ) + 1 / 2 = 5 / 2 := by
    refine (hr V.mem).resolve_left fun r1 => ?_
    rw [r1] at shot
    obtain ⟨h, n1, n2, n3, n4, n5⟩ := shot.lone
    have lo : ∀ j, Inner w.1.n (plc r α c t j).1 → X - 5 / 2 ≤ (plc r α c t j).2 := fun j hj => by
      have h1 := shot.bd ⟨j, hj⟩
      rcases hr (mp j) with h2 | h2
      · have h1 := h1.1; simp only [h2] at h1; linarith
      · have := (shot.mu1 (j := ⟨j, hj⟩) h2).1
        simp only at this; linarith
    have data : ∀ k ∈ halfOf (plc r α c s₀) (bs h), k ≠ nu h → ¬ Sent r α c s₀ t k ∧ tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 = X - 3 / 2 ∧ below w.1.col k = 3 / 2 := fun k hk hkn => by
      obtain ⟨h1, h2, h3⟩ := n4 ⟨k, hI hk⟩ ((hs _ h).2 (hh.1 hk).2) fun h' => hkn (congrArg Subtype.val h')
      exact ⟨h1, rest ⟨k, hI hk⟩ h1, by simp only at h2; linarith, h3⟩
    have n2 : (tgt r α c t (nu h)).2 - X < -(11 / 4) := n2
    have n3 : (plc r α c t (nu h)).2 - X = -(5 / 2) := n3
    have m2 : (tgt r α c t (nu h)).2 < X - 11 / 4 := by linarith
    have m3 : (plc r α c t (nu h)).2 = X - 5 / 2 := by linarith
    have := home _ _ (hL h)
    have key : X - 7 / 4 < (plc r α c t (ld h)).2 ∧ (plc r α c t (ld h)).2 < X - 3 / 2 := by
      cases h
      · exact alone_home O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still hinn (fun q hq => (split q hq).symm) (fun q hq => lo q (hfol q hq)) data n1 m2 m3 this
      · exact alone_home O n8 card tT st S S' JK still hinn split (fun q hq => lo q (hfol q hq)) data n1 m2 m3 this
    rcases n5 with h1 | h1 | h1 <;> linarith [key.1, key.2]
  rw [ra] at shot
  have rka : rk (palette w.1.col) a = 2 := by
    have : (rk (palette w.1.col) a : ℝ) = 2 := by linarith
    exact_mod_cast this
  have ne : ∀ {j}, w.1.col j ≠ a → (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 3 / 2 := fun {j} hj => (hr (mp j)).resolve_right fun h => hj ((hcol (mp _) V.mem).1 (h.trans ra.symm))
  have la : ∀ {j}, w.1.col j = a → (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 5 / 2 := fun h => by rw [h, ra]
  have la' : ∀ {j}, (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 5 / 2 → w.1.col j = a := fun h => (hcol (mp _) V.mem).1 (h.trans ra.symm)
  have hside : ∀ j : G, Own (bs (sd j)) (plc r α c t j.1).1 := fun j => (hs j _).1 rfl
  have un : ∀ h, ∀ k ∈ halfOf (plc r α c s₀) (bs h), ¬ Sent r α c s₀ t k → tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 ≤ X - 5 / 2 := fun h k hk hs => by
    obtain ⟨j, rfl⟩ : ∃ j : G, j.1 = k := ⟨⟨k, hI hk⟩, rfl⟩
    refine ⟨rest j hs, ?_⟩
    rcases hr (mp j.1) with h1 | h1
    · exact absurd (shot.mu2 h1).2.2 hs
    · have h2 : (plc r α c t j.1).2 - X ≤ -(5 / 2) := (shot.la_le h1).1
      linarith
  have kp : ∀ h, (tgt r α c t (ld h)).2 ≤ (plc r α c t (ld h)).2 ∧ (X - 3 / 2 ≤ (plc r α c t (ld h)).2 → X - 3 / 2 ≤ (tgt r α c t (ld h)).2) := fun h => by
    obtain ⟨h1, h2⟩ := home₂ _ _ (hL h)
    have h3 := un h
    cases h
    · exact keep_half O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still hinn h1 h2 h3
    · exact keep_half O n8 card tT st S S' JK still hinn h1 h2 h3
  subst hga
  refine ⟨rka, mu2, fun β p hp => ?_, fun k hk hc => ?_, fun β j i hβ hj hi oj oi cj ci hd => ?_, fun j hj hc => ?_, fun β p hp => ?_, fun β p hp => ?_⟩
  · obtain ⟨h, rfl, rfl⟩ := hL' hp
    obtain ⟨k, h1, h2⟩ := shot.some2 h
    exact ⟨k.1, k.2, (hs k h).1 h1, la' h2⟩
  · have h1 := shot.la_rest (j := ⟨k, hk⟩) (la hc)
    have h2 := shot.la_le (j := ⟨k, hk⟩) (la hc)
    simp only at h1 h2
    exact ⟨by_contra fun h => SevenLastManyTrue.height_ne D hk h (by linarith), by linarith [h2.2], by linarith [h2.1]⟩
  · obtain ⟨h, hb⟩ : ∃ h, β = bs h := by
      obtain ⟨p, hp⟩ := tm.lead_ex hβ
      obtain ⟨h, h1, -⟩ := hL' hp; exact ⟨h, h1⟩
    subst hb
    have e : sd ⟨j, hj⟩ = h := (hs _ h).2 oj
    have := shot.la_far (j := ⟨j, hj⟩) (i := ⟨i, hi⟩) (la cj) (la ci) (by rw [e]; exact hd)
    simp only at this; linarith
  · obtain ⟨h1, h2, -⟩ := shot.mu2 (j := ⟨j, hj⟩) (ne hc)
    have h3 := shot.mu_deep (j := ⟨j, hj⟩) (ne hc)
    simp only at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨h, rfl, rfl⟩ := hL' hp
    have h1 := shot.lead_le h
    refine ⟨by linarith, ?_⟩
    rcases shot.gate2 h with h2 | h2 | h2 | ⟨c, h2, h3, h4, h5⟩
    · right; left; linarith
    · right; left; linarith
    · left; linarith
    · right; right
      refine ⟨c.1, c.2, (hs c h).1 h2, la' h3, by linarith, fun i hi hc => not_lt.1 fun h6 => h5 ⟨i, hi⟩ h6 (la hc)⟩
  · obtain ⟨h, rfl, rfl⟩ := hL' hp
    exact kp h

end state

section engine

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd out_not_snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (gap_eq Views)

/-! ## The team -/

/-- **An even team of two colours** whose two leaders have the colour `la` of rank `2`, with a follower of this colour in each half, the nearest one to the base being `third`; one follower `mid` of this colour
is not the nearest one of its half, and at least two followers have the other colour `mu` (`pd_other`), in any halves.  `Fo` are the followers, `Ld` the leaders, `chief j` is the leader of the half of `j`, `bs j`
its base, and `cl` are the columns of the followers. -/
structure Crew {n m : ℕ} (col : Fin n → Fin m) where
  Fo : Fin n → Prop
  Ld : Fin n → Prop
  chief : Fin n → Fin n
  third : Fin n → Fin n
  mid : Fin n
  bs : Fin n → ℝ
  cl : Fin n → ℝ
  mu : Fin m
  la : Fin m
  n5 : 5 ≤ n
  odd : ¬ Odd n
  card : (palette col).card = 2
  rkm : rk (palette col) mu = 1
  rkl : rk (palette col) la = 2
  mem : ∀ a ∈ palette col, a = mu ∨ a = la
  not_fo : ∀ {j}, ¬ Fo j → Ld j
  ld_not : ∀ {j}, Ld j → ¬ Fo j
  ld_col : ∀ {j}, Ld j → col j = la
  chief_ld : ∀ j, Ld (chief j)
  chief_of : ∀ {j}, Ld j → chief j = j
  third_fo : ∀ j, Fo (third j) ∧ col (third j) = la
  third_chief : ∀ j, chief (third j) = chief j
  third_near : ∀ {j k}, Fo k → col k = la → chief k = chief j → k ≠ third j → |cl (third j) - bs j| < |cl k - bs j|
  mid_fo : Fo mid ∧ col mid = la
  mid_ne : mid ≠ third mid
  buddy : ∀ {p}, Ld p → ∃ v, Fo v ∧ chief v = p ∧ v ≠ third p
  pd_other : ∀ i, ∃ g, (Fo g ∧ col g = mu) ∧ g ≠ i
  bs_base : ∀ j, Base n (bs j)
  bs_chief : ∀ j, bs (chief j) = bs j
  base_or : ∀ {β}, Base n β → ∃ q, Ld q ∧ β = bs q
  own : ∀ {f p}, Fo f → Ld p → (Own (bs p) (cl f) ↔ p = chief f)
  half_lt : ∀ {f g q}, Fo f → Fo g → Ld q → chief f = q → chief g ≠ q → |cl f - bs q| < |cl g - bs q|
  dist_ne : ∀ {f g}, Fo f → Fo g → f ≠ g → chief f = chief g → |cl f - bs f| ≠ |cl g - bs f|

/-- The places `x` are those of the team `C`: the followers are on their columns and the leaders at their bases. -/
structure On {n m : ℕ} {col : Fin n → Fin m} (C : Crew col) (x : Fin n → ℝ × ℝ) : Prop where
  col : ∀ {f}, C.Fo f → (x f).1 = C.cl f
  inner : ∀ {f}, Inner n (x f).1 ↔ C.Fo f
  leads : ∀ {β p}, Leads x β p ↔ C.Ld p ∧ β = C.bs p

section static

variable {n m : ℕ} {col : Fin n → Fin m} {C : Crew col} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {A β b X ρ : ℝ} {i j k f p q u : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- A follower of the other colour. -/
def Crew.Pd (C : Crew col) (j : Fin n) : Prop := C.Fo j ∧ col j = C.mu
/-- A follower with the colour of the leaders. -/
def Crew.Kd (C : Crew col) (j : Fin n) : Prop := C.Fo j ∧ col j = C.la

theorem Crew.mid_kd (C : Crew col) : C.Kd C.mid := C.mid_fo

theorem Crew.ne (C : Crew col) : C.mu ≠ C.la := fun h => by
  have h1 := C.rkm
  rw [h, C.rkl] at h1; exact absurd h1 (by norm_num)

theorem Crew.col_mem (C : Crew col) (j : Fin n) : col j = C.mu ∨ col j = C.la := C.mem _ (mem_palette _ _)

theorem Crew.fo_or (C : Crew col) (h : C.Fo j) : C.Pd j ∨ C.Kd j := (C.col_mem j).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩

theorem Crew.not_both (C : Crew col) (hj : C.Pd j) (hk : C.Kd k) : j ≠ k := fun h => by
  subst h; exact C.ne (hj.2.symm.trans hk.2)

theorem Crew.third_kd (C : Crew col) (j : Fin n) : C.Kd (C.third j) := C.third_fo j
theorem Crew.third_eq (C : Crew col) (h : C.chief i = C.chief j) : C.third i = C.third j :=
by
  by_contra hne
  have h1 := C.third_near (C.third_fo j).1 (C.third_fo j).2 ((C.third_chief j).trans h.symm) (Ne.symm hne)
  have h2 := C.third_near (C.third_fo i).1 (C.third_fo i).2 ((C.third_chief i).trans h) hne
  rw [← C.bs_chief i, h, C.bs_chief] at h1
  exact lt_asymm h1 h2

theorem Crew.bs_ne (C : Crew col) (j : Fin n) : C.bs j ≠ 0 := ne_zero C.n5 C.odd (C.bs_base j)

/-- Across, a follower with the colour of the leaders is nearer. -/
theorem On.across (hx : On C x) (hf : C.Fo f) (hβ : Base n β) (ho : ¬ Own β (x f).1) : ∃ k, C.Kd k ∧ k ≠ f ∧ |(x k).1 - β| < |(x f).1 - β| := by
  obtain ⟨q, hq, rfl⟩ := C.base_or hβ
  rw [hx.col hf, C.own hf hq] at ho
  have h1 : C.chief (C.third q) = q := (C.third_chief q).trans (C.chief_of hq)
  refine ⟨C.third q, C.third_kd q, fun h => ho ?_, ?_⟩
  · rw [← h, h1]
  · rw [hx.col hf, hx.col (C.third_fo q).1]
    exact C.half_lt (C.third_fo q).1 hf hq h1 fun h => ho h.symm

theorem On.own_iff (hx : On C x) (hf : C.Fo f) (hp : C.Ld p) : Own (C.bs p) (x f).1 ↔ p = C.chief f := by rw [hx.col hf]; exact C.own hf hp

/-- A follower that is not farther than `third` is the nearest one among those with the colour of the leaders. -/
theorem On.near (hx : On C x) (hf : C.Fo f) (h : C.third f ≠ f → |(x f).1 - C.bs f| < |(x (C.third f)).1 - C.bs f|) (hk : C.Kd k) : |(x f).1 - C.bs f| ≤ |(x k).1 - C.bs f| := by
  by_cases hkf : k = f
  · rw [hkf]
  by_cases hc : C.chief k = C.chief f
  · have h1 : |(x f).1 - C.bs f| ≤ |(x (C.third f)).1 - C.bs f| := by
      by_cases h' : C.third f = f
      · rw [h']
      · exact (h h').le
    by_cases h2 : k = C.third f
    · rw [h2]; exact h1
    · have := C.third_near hk.1 hk.2 hc h2
      rw [hx.col (C.third_fo f).1] at h1
      rw [hx.col hk.1]; exact h1.trans this.le
  · have := C.half_lt hf hk.1 (C.chief_ld f) rfl hc
    rw [C.bs_chief] at this
    rw [hx.col hf, hx.col hk.1]; exact this.le

theorem Crew.gap0 (C : Crew col) (h : col f = C.mu) : gap col x X f = (x f).2 + 3 / 2 - X := by rw [gap_eq, h, C.rkm]; push_cast; ring
theorem Crew.gap1 (C : Crew col) (h : col f = C.la) : gap col x X f = (x f).2 + 5 / 2 - X := by rw [gap_eq, h, C.rkl]; push_cast; ring
theorem Crew.row0 (C : Crew col) : row X (rk (palette col) C.mu) = X - 3 / 2 := by rw [C.rkm]; unfold row; push_cast; ring
theorem Crew.row1 (C : Crew col) : row X (rk (palette col) C.la) = X - 5 / 2 := by rw [C.rkl]; unfold row; push_cast; ring

/-- In the half of a follower with the colour of the leaders that is not the nearest one, `third` is nearer. -/
theorem On.third_lt (hx : On C x) (hk : C.Kd k) (h : k ≠ C.third k) : |(x (C.third k)).1 - C.bs k| < |(x k).1 - C.bs k| := by
  rw [hx.col hk.1, hx.col (C.third_fo k).1]; exact C.third_near hk.1 hk.2 rfl h

/-- **What a follower `i` that moves has read**, with both leaders at home: the followers of the other colour but `i` are on one height `Y`, the others are at most `1/4` under `Y - 1`, and so is `i`; the ones that
are not the nearest of their half are exactly on `Y - 1`, and `i` is not one of them; `i` goes to `Y - 1` if its leader is there, and else to `Y - 5/4`, or it stops on the way. -/
def Reads (C : Crew col) (x : Fin n → ℝ × ℝ) (i : Fin n) (v : ℝ) : Prop :=
  ¬ (C.Kd i ∧ i ≠ C.third i) ∧ ∃ Y, (∀ j, C.Pd j → j ≠ i → (x j).2 = Y) ∧ (∀ k, C.Kd k ∨ k = i → Y - 5 / 4 ≤ (x k).2 ∧ (x k).2 ≤ Y - 1) ∧ (C.third i ≠ i → (x (C.third i)).2 = Y - 1) ∧
    (∀ k, C.Kd k → k ≠ i → k ≠ C.third k → (x k).2 = Y - 1) ∧
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ((v = (x i).2 + β * (Y - 5 / 4 - (x i).2) ∧ (x (C.chief i)).2 ≠ Y - 1) ∨ (v = (x i).2 + β * (Y - 1 - (x i).2) ∧ (x (C.chief i)).2 = Y - 1))

/-- **What a reading says about the heights**: the other colour is exact beside `i`, and the colour of the leaders is at most `1/4` under its row, beside `i`. -/
theorem On.views (hx : On C x) (V : Views col x i a X) : (∀ j, C.Pd j → j ≠ i → (x j).2 = X - 3 / 2) ∧
    ∀ k, C.Kd k → k ≠ i → (i ∈ ({j | C.Kd j → a = C.la} : Set (Fin n))) → -(1 / 4) ≤ (x k).2 - (X - 5 / 2) ∧ (x k).2 - (X - 5 / 2) ≤ 0 := by
  have inn : ∀ {j}, C.Fo j → Foll n (x j).1 := fun h => (hx.inner.2 h).foll
  refine ⟨fun j hj hji => ?_, fun k hk hki ha => ?_⟩
  · obtain ⟨-, h⟩ := V.others j hji (inn hj.1)
    by_contra hne
    obtain ⟨β, p, hp, hpc, -⟩ := h (by rw [C.gap0 hj.2]; intro h; apply hne; linarith)
    rw [C.ld_col (hx.leads.1 hp).1, hj.2] at hpc; exact C.ne hpc.symm
  · have h := V.others k hki (inn hk.1)
    rw [C.gap1 hk.2] at h
    refine ⟨by linarith [(abs_le.1 h.1).1], not_lt.1 fun h0 => ?_⟩
    obtain ⟨β, p, hp, -, ht, hcl, hcl'⟩ := h.2 (by linarith [h0] : (x k).2 + 5 / 2 - X > 0).ne'
    obtain ⟨g, hg, hgk, hlt⟩ := hx.across hk.1 hp.1 (ht.resolve_left fun h => by linarith [h.1]).2
    by_cases hgi : g = i
    · subst hgi
      exact absurd (hcl' ((ha hg).trans hk.2.symm)) (not_le.2 hlt)
    · exact absurd (hcl g hgi (inn hg.1) (hg.2.trans hk.2.symm)) (not_le.2 hlt)

/-- The height of the reader itself, if it takes the colour of the leaders for its own. -/
theorem On.own_view (hx : On C x) (hi : C.Fo i) (V : Views col x i C.la X) : -(1 / 4) ≤ (x i).2 - (X - 5 / 2) ∧ (x i).2 - (X - 5 / 2) ≤ 0 := by
  have h := V.own
  rw [C.row1] at h
  refine ⟨(abs_le.1 h.1).1, not_lt.1 fun h0 => ?_⟩
  obtain ⟨β, p, hp, -, ht, hcl⟩ := h.2 h0.ne'
  obtain ⟨k, hk, hki, hlt⟩ := hx.across hi hp.1 (ht.resolve_left fun h => absurd h.1 (not_lt.2 h0.le)).2
  exact absurd (hcl k hki (hx.inner.2 hk.1).foll hk.2) (not_le.2 hlt)

theorem foll_home (hx : On C x) (tm : Team x col e) (hi : C.Fo i) (hT : Turn col x i ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) : z.2 = (x i).2 ∨ Reads C x i z.2 := by
  have inn : ∀ {j}, C.Fo j → Foll n (x j).1 := fun h => (hx.inner.2 h).foll
  have lh : ∀ {β p}, Leads x β p → col p = C.la := fun h => C.ld_col (hx.leads.1 h).1
  rcases SevenLastDown.look_why tm C.odd (inn hi) hT home with h | ⟨a, X, V, β, s, b0, b1, hz, hs⟩
  · exact .inl (by rw [h])
  obtain ⟨pd, kd⟩ := hx.views V
  rcases C.mem a V.mem with rfl | rfl
  · left
    have own : (x i).2 - row X (rk (palette col) C.mu) = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hpc, -⟩ := V.own.2 h0
      rw [lh hp] at hpc; exact C.ne hpc.symm
    have s0 : s = 0 := by
      rcases hs with ⟨-, ⟨β, p, hp, hpc, -⟩, -⟩ | ⟨-, β, p, hp, hpc, -⟩ | ⟨h, -⟩
      · rw [lh hp] at hpc; exact absurd hpc.symm C.ne
      · rw [lh hp] at hpc; exact absurd hpc.symm C.ne
      · exact h
    rw [hz, s0]; linear_combination (-β) * own
  have own := hx.own_view hi V
  have kd := fun k hk hki => kd k hk hki fun _ => rfl
  have hcl : Leads x (C.bs (C.chief i)) (C.chief i) := hx.leads.2 ⟨C.chief_ld i, rfl⟩
  by_cases hfar : C.third i ≠ i ∧ ¬ |(x i).1 - C.bs i| < |(x (C.third i)).1 - C.bs i|
  · -- `third` is nearer: `i` stays
    left
    obtain ⟨hne, hge⟩ := hfar
    have hk := C.third_kd i
    have lt : |(x (C.third i)).1 - C.bs i| < |(x i).1 - C.bs i| := lt_of_le_of_ne (not_lt.1 hge) fun h => by
      rw [hx.col hi, hx.col hk.1] at h
      exact C.dist_ne hi hk.1 (Ne.symm hne) (C.third_chief i).symm h.symm
    have cl : ∀ β p, Leads x β p → Own β (x i).1 → ¬ ∀ k, k ≠ i → Foll n (x k).1 → col k = C.la → |(x i).1 - β| ≤ |(x k).1 - β| := fun β p hp ho h => by
      obtain ⟨h1, rfl⟩ := hx.leads.1 hp
      rw [(hx.own_iff hi h1).1 ho, C.bs_chief] at h
      exact absurd (h _ hne (inn hk.1) hk.2) (not_le.2 lt)
    have o0 : (x i).2 - row X (rk (palette col) C.la) = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, -, ht, h⟩ := V.own.2 h0
      rcases ht with ⟨-, ho⟩ | ⟨h1, -⟩
      · exact cl β p hp ho h
      · rw [C.row1] at h1; linarith [own.2]
    have s0 : s = 0 := by
      rcases hs with ⟨-, ⟨β, p, hp, -, ho, -, h⟩, -⟩ | ⟨-, β, p, hp, -, ho, h⟩ | ⟨h, -⟩
      · exact absurd h (cl β p hp ho)
      · obtain ⟨k, hk, hki, hlt⟩ := hx.across hi hp.1 ho
        exact absurd (h k hki (inn hk.1) hk.2) (not_le.2 hlt)
      · exact h
    rw [hz, s0]; linear_combination (-β) * o0
  right
  have nr : C.third i ≠ i → |(x i).1 - C.bs i| < |(x (C.third i)).1 - C.bs i| := fun h => by_contra fun h' => hfar ⟨h, h'⟩
  have ex : C.third i ≠ i → (x (C.third i)).2 = X - 5 / 2 := fun hne => by
    have hk := C.third_kd i
    have h := V.others _ hne (inn hk.1)
    rw [C.gap1 hk.2] at h
    by_contra h0
    obtain ⟨β, p, hp, -, ht, -, hcl⟩ := h.2 (by intro h; apply h0; linarith)
    have h1 := (kd _ hk hne).2
    have ho := (ht.resolve_right fun h => by linarith [h.1]).2
    obtain ⟨hp1, rfl⟩ := hx.leads.1 hp
    have e := (hx.own_iff hk.1 hp1).1 ho
    rw [C.third_chief] at e
    rw [e, C.bs_chief] at hcl
    exact absurd (hcl hk.2.symm) (not_le.2 (nr hne))
  have ex' : ∀ k, C.Kd k → k ≠ i → k ≠ C.third k → (x k).2 = X - 5 / 2 := fun k hk hki hkt => by
    have h := V.others _ hki (inn hk.1)
    rw [C.gap1 hk.2] at h
    by_contra h0
    obtain ⟨β, p, hp, -, ht, hcl, hcl'⟩ := h.2 (by intro h; apply h0; linarith)
    have h1 := (kd _ hk hki).2
    have ho := (ht.resolve_right fun h => by linarith [h.1]).2
    obtain ⟨hp1, rfl⟩ := hx.leads.1 hp
    have e := (hx.own_iff hk.1 hp1).1 ho
    have n1 := hx.third_lt hk hkt
    rw [e, C.bs_chief] at hcl hcl'
    have k3 := C.third_kd k
    by_cases h3 : C.third k = i
    · rw [h3] at n1; exact absurd (hcl' hk.2.symm) (not_le.2 n1)
    · exact absurd (hcl _ h3 (inn k3.1) (k3.2.trans hk.2.symm)) (not_le.2 n1)
  refine ⟨fun h => lt_asymm (hx.third_lt h.1 h.2) (nr h.2.symm), X - 3 / 2, pd, fun k hk => ?_, fun h => by rw [ex h]; ring, fun k hk h h' => by rw [ex' k hk h h']; ring, β, b0, b1, ?_⟩
  · by_cases hki : k = i
    · rw [hki]; constructor <;> linarith [own.1, own.2]
    · obtain ⟨h1, h2⟩ := kd k (hk.resolve_right hki) hki; constructor <;> linarith
  rw [C.row1] at hz hs
  rcases hs with ⟨rfl, ⟨β', p, hp, -, ho, hne, -⟩, -⟩ | ⟨-, β', p, hp, -, ho, hcl⟩ | ⟨rfl, h | h⟩
  · left
    obtain ⟨h1, rfl⟩ := hx.leads.1 hp
    rw [← (hx.own_iff hi h1).1 ho]
    exact ⟨by rw [hz]; ring, fun h => hne (by rw [h]; ring)⟩
  · obtain ⟨k, hk, hki, hlt⟩ := hx.across hi hp.1 ho
    exact absurd (hcl k hki (inn hk.1) hk.2) (not_le.2 hlt)
  · obtain ⟨β', q, hq, hlt, -⟩ := h
    rw [lh hq] at hlt; exact absurd hlt (lt_irrefl _)
  · right
    refine ⟨by rw [hz]; ring, ?_⟩
    rw [h _ _ hcl (C.ld_col (C.chief_ld i)) fun k _ hkf hk => ?_]
    · ring
    · rw [C.bs_chief]
      exact hx.near hi nr ⟨hx.inner.1 (inner_of tm hkf), hk⟩

/-- All followers are on `A - 5/2`, and both leaders at the same height on their base columns. -/
def Level (C : Crew col) (A : ℝ) (x : Fin n → ℝ × ℝ) : Prop := (∀ f, C.Fo f → (x f).2 = A - 5 / 2) ∧ ∀ q, C.Ld q → x q = (C.bs q, A - 5 / 2)

theorem final_gap (hx : On C x) (hp : C.Ld p) (hI : InFinal n (palette col) (seenBy col x p a) X) :
    (∀ j, C.Pd j → (x j).2 = X - 3 / 2 ∨ ((x j).2 < X - 3 / 2 ∧ C.chief j = p ∧ ∀ v, C.Pd v → |(x j).1 - C.bs p| ≤ |(x v).1 - C.bs p|) ∨ X - 3 / 2 < (x j).2) ∧
      (∀ k, C.Kd k → (x k).2 ≤ X - 5 / 2 ∧ (k ≠ C.third k → (x k).2 = X - 5 / 2)) ∧ ∀ f, C.Fo f → |gap col x X f| ≤ 1 / 4 := by
  have np : ∀ {f}, C.Fo f → f ≠ p := fun hf e => C.ld_not hp (e ▸ hf)
  refine ⟨fun j hj => ?_, fun k hk => ?_, fun f hf => ?_⟩
  · rcases lt_trichotomy (x j).2 (X - 3 / 2) with hlt | h | h
    swap
    · exact .inl h
    swap
    · exact .inr (.inr h)
    have e : SevenSeenInside.lev col x j - X = (x j).2 + 3 / 2 - X := by rw [lev_gap, C.gap0 hj.2]
    obtain ⟨β, q, hq, hc, hcl, hs⟩ := final_off hI (hx.inner.2 hj.1) (np hj.1) (by
      rw [← sub_ne_zero, e]; intro h; linarith)
    obtain ⟨hq', rfl⟩ := hx.leads.1 hq
    have hqp : q = p := by
      by_contra h
      rw [ite_eq_right h, C.ld_col hq', hj.2] at hc; exact C.ne hc.symm
    subst hqp
    have ho := (hs.resolve_right fun h => by linarith [h.1]).2
    exact .inr (.inl ⟨hlt, ((hx.own_iff hj.1 hq').1 ho).symm, fun v hv => hcl v (np hv.1) (hx.inner.2 hv.1) (hv.2.trans hj.2.symm)⟩)
  · have e : SevenSeenInside.lev col x k - X = (x k).2 + 5 / 2 - X := by rw [lev_gap, C.gap1 hk.2]
    have le : (x k).2 ≤ X - 5 / 2 := by
      by_contra hlt
      obtain ⟨β, q, hq, -, hcl, hs⟩ := final_off hI (hx.inner.2 hk.1) (np hk.1) (by
        rw [← sub_ne_zero, e]; intro h; apply hlt; linarith)
      obtain ⟨g, hg, hgk, h⟩ := hx.across hk.1 hq.1 (hs.resolve_left fun h => by linarith [h.1]).2
      exact absurd (hcl g (np hg.1) (hx.inner.2 hg.1) (hg.2.trans hk.2.symm)) (not_le.2 h)
    refine ⟨le, fun hkt => ?_⟩
    by_contra hne
    obtain ⟨β, q, hq, -, hcl, hs⟩ := final_off hI (hx.inner.2 hk.1) (np hk.1) (by
      rw [← sub_ne_zero, e]; intro h; apply hne; linarith)
    obtain ⟨hq', rfl⟩ := hx.leads.1 hq
    have ho := (hx.own_iff hk.1 hq').1 (hs.resolve_right fun h => by linarith [h.1]).2
    have h1 := hx.third_lt hk hkt
    have k3 := C.third_kd k
    have h2 := hcl _ (np k3.1) (hx.inner.2 k3.1) (k3.2.trans hk.2.symm)
    rw [ho, C.bs_chief] at h2
    exact absurd h2 (not_le.2 h1)
  · have := final_near hI (hx.inner.2 hf) (np hf)
    rwa [lev_gap] at this

/-- In a view of the final phase some follower of the other colour is not under its row. -/
theorem final_far (hx : On C x) (hp : C.Ld p) (hI : InFinal n (palette col) (seenBy col x p a) X) : ∃ u, C.Pd u ∧ X - 3 / 2 ≤ (x u).2 := by
  obtain ⟨h, -, -⟩ := final_gap hx hp hI
  obtain ⟨u, hu, -⟩ := C.pd_other p
  obtain ⟨v, hv, hvu⟩ := C.pd_other u
  rcases h u hu with h1 | ⟨-, h1, h1'⟩ | h1
  · exact ⟨u, hu, h1.ge⟩
  swap
  · exact ⟨u, hu, h1.le⟩
  rcases h v hv with h2 | ⟨-, h2, h2'⟩ | h2
  · exact ⟨v, hv, h2.ge⟩
  swap
  · exact ⟨v, hv, h2.le⟩
  exfalso
  have h3 := le_antisymm (h1' v hv) (h2' u hu)
  rw [hx.col hu.1, hx.col hv.1, ← h1, C.bs_chief] at h3
  exact C.dist_ne hu.1 hv.1 (Ne.symm hvu) (h1.trans h2.symm) h3

/-- No view of the final phase while a follower with the colour of the leaders is on `A - 5/2` and one of the other colour is not above this height. -/
theorem no_final (hx : On C x) (hk : C.Kd k) (hk' : (x k).2 = A - 5 / 2) (hu : C.Pd u) (hu' : (x u).2 ≤ A - 5 / 2) (hq : C.Ld q) : ¬ InFinal n (palette col) (seenBy col x q a) X := fun hI => by
  obtain ⟨-, h, h'⟩ := final_gap hx hq hI
  have h1 := (h k hk).1
  have h2 := h' u hu.1
  rw [C.gap0 hu.2] at h2
  linarith [(abs_le.1 h2).1]

theorem final_step (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (hT : Turn col x p ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) (hW : ¬ ∃ H, WaitX x H) (ha : a ∈ palette col)
    (hM : (x C.mid).2 = A - 5 / 2) (xP : ∀ j, C.Pd j → (x j).2 ≤ A - 3 / 2) (hI : InFinal n (palette col) (seenBy col x p a) X) : z.1 = C.bs p ∧ z.2 ≤ (x p).2 ∧
      ((x (C.third p)).2 = A - 5 / 2 → A - 3 / 2 ≤ (x p).2 → A - 3 / 2 ≤ z.2) := by
  obtain ⟨-, hk, hg⟩ := final_gap hx hp hI
  have X0 : X = A := by have := (hk _ C.mid_kd).2 C.mid_ne; linarith
  subst X0
  obtain ⟨u, hu, h2⟩ := final_far hx hp hI
  have h2 := le_antisymm (xP u hu) h2
  have hl : Leads x (C.bs p) p := hx.leads.2 ⟨hp, rfl⟩
  have hex : ∃ f, Foll n (x f).1 ∧ gap col x X f = 0 := ⟨u, (hx.inner.2 hu.1).foll, by rw [C.gap0 hu.2, h2]; ring⟩
  obtain ⟨z1, z2⟩ := SevenHaltSix.final_look tm C.odd hl home hT hW ha hI hex
  have F3 := C.third_kd p
  refine ⟨z1, z2 fun β q hq => ⟨_, (hx.inner.2 F3.1).foll, F3.2.trans (C.ld_col (hx.leads.1 hq).1).symm⟩, fun hk3 xp => ?_⟩
  have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun β q hq => by
    rw [home β q hq]; unfold Outside
    rw [ite_eq_right (ne_zero C.n5 C.odd hq.1), sub_self, mul_zero]; exact lt_irrefl _
  have hH : ¬ ∃ H, HomeX x H := by
    rintro ⟨H, -, -, β, q, hq, hne⟩; exact hne (home β q hq)
  obtain ⟨zt, β, b0, b1, rfl, -, hcase⟩ := SevenSeenOver.lead_go tm C.odd hl hT hH hW hin ha hI hex
  suffices h : X - 3 / 2 ≤ zt.2 by
    rw [SevenOver.part_snd]; nlinarith
  rcases hcase with ⟨-, rfl⟩ | ⟨-, -, ⟨f, hf, hF, h⟩ | ⟨-, ⟨rfl, -⟩ | ⟨h, -⟩⟩⟩
  · show X - 3 / 2 ≤ X; linarith
  · have hf' := hx.inner.1 (inner_of tm hf)
    rcases C.fo_or hf' with h0 | hkf
    · rw [h]; unfold rowOf; rw [h0.2, C.row0]
    · exfalso
      have h1 := (hk f hkf).1
      rcases hF with ⟨ho, hq⟩ | ⟨-, hq⟩
      · have e1 := (hx.own_iff hf' hp).1 ho
        have e3 : C.third f = C.third p := C.third_eq (e1.symm.trans (C.chief_of hp).symm)
        have h3 : (x f).2 = X - 5 / 2 := by
          by_cases h : f = C.third f
          · rw [h, e3]; exact hk3
          · exact (hk f hkf).2 h
        rw [C.gap1 hkf.2, h3] at hq; linarith
      · rw [C.gap1 hkf.2] at hq; linarith
  · exact xp
  · rw [h]; linarith

theorem svc_all (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (home : ∀ β p, Leads x β p → (x p).1 = β) (hI : InService n (palette col) (seenBy col x p a) X) :
    (∀ f, C.Pd f → (x f).2 = X ∨ (x f).2 = X - 3 / 2) ∧ (∀ f, C.Kd f → (x f).2 = X ∨ (x f).2 = X - 5 / 2) ∧ ∀ q, C.Ld q → x q = (C.bs q, X) := by
  have hl : Leads x (C.bs p) p := hx.leads.2 ⟨hp, rfl⟩
  have key : ∀ f, C.Fo f → (x f).2 = X ∨ gap col x X f = 0 := fun f hf =>
    SevenLastMono.service_good tm hl hI (hx.inner.2 hf).foll fun β q hq _ => home β q hq
  refine ⟨fun f hf => (key f hf.1).imp_right fun h => ?_, fun f hf => (key f hf.1).imp_right fun h => ?_, fun q hq => ?_⟩
  · rw [C.gap0 hf.2] at h; linarith
  · rw [C.gap1 hf.2] at h; linarith
  · have h := hx.leads.2 ⟨hq, rfl⟩
    exact SevenLastMono.service_home tm hl hI h (home _ _ h)

/-- **The band of the followers**: places. -/
structure Band (C : Crew col) (A : ℝ) (x : Fin n → ℝ × ℝ) : Prop where
  pd : ∀ j, C.Pd j → A - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ A - 3 / 2
  kd : ∀ k, C.Kd k → A - 11 / 4 ≤ (x k).2 ∧ (x k).2 ≤ A - 5 / 2
  far : ∀ k, C.Kd k → k ≠ C.third k → (x k).2 = A - 5 / 2

theorem Band.mid (B : Band C A x) : (x C.mid).2 = A - 5 / 2 := B.far _ C.mid_kd C.mid_ne

/-- In the band a good view of a leader at home is `Level` or one of a final phase. -/
theorem good_final (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (home : ∀ β p, Leads x β p → (x p).1 = β)
    (hB : Band C A x) (hS : Snd col x p) : Level C A x ∨ ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X := by
  have hl : Leads x (C.bs p) p := hx.leads.2 ⟨hp, rfl⟩
  have hM := hB.mid
  have hS' := hS
  obtain ⟨a, ha, -, X, hI | hI⟩ := hS
  swap
  · exact .inr ⟨a, ha, X, hI⟩
  obtain ⟨s1, s2, s3⟩ := svc_all hx tm hp home hI
  have hX := s2 _ C.mid_kd
  rw [hM] at hX
  rcases hX with hX | hX
  · left
    subst hX
    refine ⟨fun f hf => (C.fo_or hf).elim (fun h => (s1 f h).resolve_right fun e => ?_) fun h => (s2 f h).resolve_right fun e => ?_, s3⟩
    · linarith [(hB.pd f h).1]
    · linarith [(hB.kd f h).1]
  · right
    have near : ∀ f, Foll n (x f).1 → |gap col x X f| ≤ 1 / 4 := fun f hf => by
      rcases C.fo_or (hx.inner.1 (inner_of tm hf)) with h | h
      · rw [C.gap0 h.2, (s1 f h).resolve_left fun e => by linarith [(hB.pd f h).2]]; norm_num
      · rw [C.gap1 h.2, (s2 f h).resolve_left fun e => by linarith [(hB.kd f h).2]]; norm_num
    exact SevenHaltSix.final_of_good tm home near hl hS'

theorem good_band (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (hT : Turn col x p ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) (hW : ¬ ∃ H, WaitX x H)
    (hB : Band C A x) (hS : Snd col x p) :
    Level C A x ∨ ((∀ j, C.Pd j → A - 5 / 2 < (x j).2) ∧ z.1 = C.bs p ∧ z.2 ≤ (x p).2 ∧ ((x (C.third p)).2 = A - 5 / 2 → A - 3 / 2 ≤ (x p).2 → A - 3 / 2 ≤ z.2)) :=
  (good_final hx tm hp home hB hS).imp_right fun ⟨_, ha, _, hI⟩ =>
    ⟨fun _ hj => not_le.1 fun h => no_final hx C.mid_kd hB.mid hj h hp hI, final_step (A := A) hx tm hp hT home hW ha hB.mid (fun j hj => (hB.pd j hj).2) hI⟩

/-! ## One half at rest on `A - 5/2` -/

theorem half_service (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (hh : ∀ f, C.Fo f → C.chief f = p → (x f).2 = A - 5 / 2) (h0 : (x p).1 = C.bs p) (low : (x p).2 ≤ A - 5 / 2)
    (hq : C.Ld q) (hI : InService n (palette col) (seenBy col x q a) X) : X = A - 5 / 2 ∧ (x p).2 = A - 5 / 2 := by
  have hlq : Leads x (C.bs q) q := hx.leads.2 ⟨hq, rfl⟩
  have e := SevenLastMono.service_home tm hlq hI (hx.leads.2 ⟨hp, rfl⟩) h0
  have eX : (x p).2 = X := by rw [e]
  have hk := C.third_kd p
  have hck : C.chief (C.third p) = p := (C.third_chief p).trans (C.chief_of hp)
  have h3 := hh _ hk.1 hck
  have hX : (x (C.third p)).2 = X ∨ gap col x X (C.third p) = 0 := SevenLastMono.service_good tm hlq hI (hx.inner.2 hk.1).foll fun β r hr ho => by
    obtain ⟨h1, rfl⟩ := hx.leads.1 hr
    rw [(hx.own_iff hk.1 h1).1 ho, hck]; exact h0
  rcases hX with h | h
  · rw [h3] at h; exact ⟨h.symm, by rw [eX, ← h]⟩
  · rw [C.gap1 hk.2, h3] at h; linarith

/-- A follower of the half at rest stays, and one of the other half does not get under `A - 15/2`. -/
theorem half_foll (hx : On C x) (hc : Settle.Cells x e) (tm : Team x col e) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hp : C.Ld p) (hh : ∀ f, C.Fo f → C.chief f = p → (x f).2 = A - 5 / 2)
    (h0 : (x p).1 = C.bs p) (low : (x p).2 ≤ A - 5 / 2) (top : ∀ f, C.Fo f → (x f).2 ≤ A - 5 / 2) (hi : C.Fo i) (hT : Turn col x i ρ z) : (C.chief i = p → z.2 = (x i).2) ∧ z.2 ≤ (x i).2 ∧ (A - 15 / 2 ≤ (x i).2 → A - 15 / 2 ≤ z.2) := by
  have hF : Foll n (x i).1 := (hx.inner.2 hi).foll
  have hv := C.third_kd p
  have hvp : C.chief (C.third p) = p := (C.third_chief p).trans (C.chief_of hp)
  have stay : (∀ β p, Leads x β p → (x p).1 = β) → z.2 = (x i).2 := fun home => by
    rcases foll_home hx tm hi hT home with h | ⟨-, Y, h1, h2, -⟩
    · exact h
    · exfalso
      have h3 := (h2 _ (.inl hv)).2
      rw [hh _ hv.1 hvp] at h3
      obtain ⟨j, hj, hji⟩ := C.pd_other i
      have := h1 j hj hji
      have := top j hj.1
      linarith
  have first : C.chief i = p → z.2 = (x i).2 := fun hip => by
    rcases SevenSeenService.foll_look tm hW hH hF hT with h | home | ⟨b, l, hl, ho, Ξ, k, k1, k2, e, -⟩
    · rw [h]
    · exact stay home
    · exfalso
      obtain ⟨h1, rfl⟩ := hx.leads.1 hl
      have := (hx.own_iff hi h1).1 ho
      rw [hip] at this; subst this
      exact SevenMixed.sig_off hl.1 (tm.onCol hF) ho hF k1 k2 ((congrArg Prod.fst e).symm.trans h0)
  have down : z.2 ≤ (x i).2 := by
    rcases SevenSeenService.foll_look tm hW hH hF hT with h | home | ⟨b, l, hl, ho, Ξ, k, k1, k2, e, -, -, -, h⟩
    · rw [h]
    · exact (stay home).le
    · exact h
  refine ⟨first, down, fun hx' => ?_⟩
  by_cases hip : C.chief i = p
  · rw [first hip]; exact hx'
  have hκ : ((palette col).card : ℝ) = 2 := by rw [C.card]; norm_num
  rcases SevenMixed.rule_foll C.n5 hc (hx.inner.2 hi) hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
  · rw [h]; exact hx'
  · exact absurd ⟨h, h'⟩ hW
  · rw [h]; exact hx'
  have hz := h.2.1
  rw [hκ] at hz
  obtain ⟨u, hu, hup, huv⟩ := C.buddy hp
  have Fu := (hx.inner.2 hu).foll
  have Fv := (hx.inner.2 hv.1).foll
  rcases SevenLastBadInside.gate tm hW hH hF hT with h | ⟨c, -, hcol, X, hI | hI⟩
  · rw [h]; exact hx'
  · have W : SevenLastBadInside.Two x (A - 5 / 2) u (C.third p) := by
      refine ⟨huv, Fu, Fv, ?_, ?_, ?_⟩
      · exact ⟨C.bs p, C.bs_base p, (hx.own_iff hu hp).2 hup.symm, (hx.own_iff hv.1 hp).2 hvp.symm⟩
      · exact hh u hu hup
      · exact hh _ hv.1 hvp
    have hX := SevenLastBadInside.svc_level tm W (hcol u (fun e => hip (e ▸ hup)) Fu) (hcol _ (fun e => hip (e ▸ hvp)) Fv) (hx.leads.2 ⟨hp, rfl⟩) low hI
    have lf : (rk (palette col) (c i) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    rw [hκ] at lf
    have hl : X - (2 + 1 / 2) ≤ (x i).2 - (x i).2 := by
      rcases hI.2.1 _ (SevenLastBadInside.Shown.mem i) hF with (h1 | h1) | ⟨-, -, -, ⟨h1, -⟩, -⟩
      · have h1 : (x i).2 - (x i).2 = X := h1
        linarith
      · have h1 : (x i).2 - (x i).2 = X - ((rk (palette col) (c i) : ℝ) + 1 / 2) := h1
        linarith
      · have h1 : X - ((rk (palette col) (c i) : ℝ) + 1 / 2) < (x i).2 - (x i).2 := h1
        linarith
    linarith
  · exfalso
    obtain ⟨g, hg, hgi⟩ := C.pd_other i
    have Fg := (hx.inner.2 hg.1).foll
    have a1 : |(x g).2 - (x i).2 - row X (rk (palette col) (c g))| ≤ 1 / 4 := (hI.1 _ (SevenLastBadInside.Shown.mem g) Fg).1
    have a2 : |(x (C.third p)).2 - (x i).2 - row X (rk (palette col) (c (C.third p)))| ≤ 1 / 4 := (hI.1 _ (SevenLastBadInside.Shown.mem _) Fv).1
    rw [hcol g hgi Fg, hg.2, C.row0] at a1
    rw [hcol _ (fun e => hip (e ▸ hvp)) Fv, hv.2, C.row1, hh _ hv.1 hvp] at a2
    linarith [(abs_le.1 a1).1, (abs_le.1 a2).2, top g hg.1]

end static

/-! ## Runs -/

variable {δ H α c b b' A : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {e : Fin w.1.n ≃ Fin w.1.n} {l l' p q i j f k : Fin w.1.n} {C : Crew w.1.col} {s t u T N J : ℕ}

/-- The place of a leader outside its base. -/
def ox (C : Crew w.1.col) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (p : Fin w.1.n) : ℝ := offs (C.bs p) (plc r α c t p).1
/-- The target of a leader outside its base. -/
def oy (C : Crew w.1.col) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (p : Fin w.1.n) : ℝ := offs (C.bs p) (tgt r α c t p).1

/-- The run is open up to `T`, and `C` is its team. -/
structure Op (C : Crew w.1.col) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  on : ∀ t, On C (plc r α c t)

section one_event

variable (O : Op C r α c e b b' l l' T)
include O

theorem Op.lds (t : ℕ) (hp : C.Ld p) : Leads (plc r α c t) (C.bs p) p := (O.on t).leads.2 ⟨hp, rfl⟩

theorem Op.inn (t : ℕ) (hf : C.Fo f) : Inner w.1.n (plc r α c t f).1 := (O.on t).inner.2 hf

theorem Op.side (hp : C.Ld p) : (C.bs p = b ∧ p = l) ∨ (C.bs p = b' ∧ p = l') := O.opn.duo.third (O.lds 0 hp)

theorem Op.team_of (h : ∀ p, C.Ld p → ox C r α c t p ≤ 0) : Team (plc r α c t) w.1.col e :=
  SevenLoosePending.team_le O.opn.duo fun β p hp => by
    obtain ⟨h1, rfl⟩ := (O.on t).leads.1 hp; exact h p h1

/-- **One event of a leader**: it goes on, or it looks from its target; a look without a good view does not lead inwards from `2/5` or less, and not up. -/
theorem Op.lead_ev (t : ℕ) (hp : C.Ld p) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ox C r α c (t + 1) p = ox C r α c t p + β * (oy C r α c t p - ox C r α c t p) ∧ (plc r α c (t + 1) p).2 = (plc r α c t p).2 + β * ((tgt r α c t p).2 - (plc r α c t p).2) ∧
      oy C r α c (t + 1) p = oy C r α c t p ∧ (tgt r α c (t + 1) p).2 = (tgt r α c t p).2) ∨
    (tgt r α c t p = plc r α c t p ∧ oy C r α c t p = ox C r α c t p ∧ ox C r α c (t + 1) p = ox C r α c t p ∧ (plc r α c (t + 1) p).2 = (plc r α c t p).2 ∧
      Turn w.1.col (plc r α c t) p (δ / α) (tgt r α c (t + 1) p) ∧
      ((¬ ∃ H, HomeX (plc r α c t) H) → ¬ Snd w.1.col (plc r α c t) p → min (2 / 5) (ox C r α c t p) ≤ oy C r α c (t + 1) p ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2)) := by
  have D := O.opn.duo
  rcases D.one t p with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · left
    refine ⟨β, b0, b1, ?_, by rw [e1, SevenOver.part_snd], by unfold oy; rw [e2], by rw [e2]⟩
    unfold ox oy; rw [e1, SevenOver.part_fst, SevenReturns.offs_mix (C.bs_ne p)]
  · right
    refine ⟨e0, by unfold ox oy; rw [e0], by unfold ox; rw [e1], by rw [e1], hT, fun hH hS => ?_⟩
    unfold ox oy
    rcases O.side hp with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h]
    · exact D.symm.bad_mono hl ⟨hH, hS⟩
    · exact D.bad_mono hl ⟨hH, hS⟩

theorem Op.out_blind (hp : C.Ld p) (h : 0 < ox C r α c t p) (q : Fin w.1.n) : ¬ Snd w.1.col (plc r α c t) q := out_not_snd (O.lds t hp) h (C.bs_ne p) q

omit O in
theorem at_base (h : ox C r α c t p = 0) : (plc r α c t p).1 = C.bs p := SevenHaltSix.base_of_offs (C.bs_ne p) h

theorem Op.snd_team (h : Snd w.1.col (plc r α c t) q) : (∀ p, C.Ld p → ox C r α c t p ≤ 0) ∧ Team (plc r α c t) w.1.col e := by
  have h1 : ∀ p, C.Ld p → ox C r α c t p ≤ 0 := fun p hp => not_lt.1 fun h0 => O.out_blind hp h0 q h
  exact ⟨h1, O.team_of h1⟩

theorem Op.home_of (h : ∀ p, C.Ld p → ox C r α c t p = 0) : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
  obtain ⟨h1, rfl⟩ := (O.on t).leads.1 hp; exact at_base (h p h1)

/-- **One event of a follower** while the leaders are at home or one of them is outside. -/
theorem Op.foll_ev (ht : t ≤ T) (hi : C.Fo i) (h0 : ∀ p, C.Ld p → 0 ≤ ox C r α c t p) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∨
    ((tgt r α c t i).2 = (plc r α c t i).2 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 ∧
      ((tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (Reads C (plc r α c t) i (tgt r α c (t + 1) i).2 ∧ ∀ p, C.Ld p → ox C r α c t p = 0))) := by
  rcases O.opn.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl ⟨β, b0, b1, by rw [e1, SevenOver.part_snd], by rw [e2]⟩
  · refine .inr ⟨by rw [e0], by rw [e1], ?_⟩
    by_cases ho : ∃ p, C.Ld p ∧ 0 < ox C r α c t p
    · obtain ⟨p, hp, h⟩ := ho
      left; rw [SevenLastMono.out_stay O.opn ht (O.inn t hi) hT (O.lds t hp) h]
    · push Not at ho
      have e : ∀ p, C.Ld p → ox C r α c t p = 0 := fun p hp => le_antisymm (ho p hp) (h0 p hp)
      rcases foll_home (O.on t) (O.team_of ho) hi hT (O.home_of e) with h | h
      · exact .inl h
      · exact .inr ⟨h, e⟩

end one_event

/-! ## A leader that leaves a level half -/

/-- **The leader `p` leaves**: the followers of its half rest on `A - 5/2`; its place is not above the home line to `A - 5/2`, and its target is strictly below this line. -/
structure Gone (C : Crew w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop where
  half : ∀ f, C.Fo f → C.chief f = p → (plc r α c t f).2 = A - 5 / 2 ∧ (tgt r α c t f).2 = A - 5 / 2
  low : ∀ f, C.Fo f → A - 15 / 2 ≤ (plc r α c t f).2 ∧ A - 15 / 2 ≤ (tgt r α c t f).2
  top : ∀ f, C.Fo f → (plc r α c t f).2 ≤ A - 5 / 2 ∧ (tgt r α c t f).2 ≤ A - 5 / 2
  out : 0 ≤ ox C r α c t p ∧ 0 ≤ oy C r α c t p
  ht : (plc r α c t p).2 ≤ A - 12 / 5 ∧ (tgt r α c t p).2 ≤ A - 12 / 5
  wx : (plc r α c t p).2 ≤ A - 5 / 2 + ox C r α c t p / 4
  wy : (tgt r α c t p).2 < A - 5 / 2 + oy C r α c t p / 4

theorem Crew.third_half (C : Crew w.1.col) (hp : C.Ld p) : C.Fo (C.third p) ∧ C.chief (C.third p) = p := ⟨(C.third_fo p).1, (C.third_chief p).trans (C.chief_of hp)⟩

/-- Strictly below the line there is no home line and no good view of the leader. -/
theorem Gone.dark (G : Gone C A r α c p t) (O : Op C r α c e b b' l l' T) (hp : C.Ld p) (h : (plc r α c t p).2 < A - 5 / 2 + ox C r α c t p / 4) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) p := by
  have hx := O.on t
  obtain ⟨k1, k2⟩ := C.third_half hp
  constructor
  · rintro ⟨H, h1, h2, -⟩
    have h3 := h1 _ (O.inn t k1)
    rw [(G.half _ k1 k2).1] at h3
    have h4 := (h2 _ _ (O.lds t hp)).2
    rw [← h3] at h4
    exact absurd h4 h.ne
  · intro hS
    obtain ⟨h1, tm⟩ := O.snd_team hS
    have h0 : ox C r α c t p = 0 := le_antisymm (h1 p hp) G.out.1
    rw [h0] at h
    obtain ⟨a, -, -, X, hI | hI⟩ := hS
    · have := half_service hx tm hp (fun f hf hfp => (G.half f hf hfp).1) (at_base h0) (by linarith) hp hI
      linarith [this.2]
    · obtain ⟨u, hu, -⟩ := C.pd_other p
      exact no_final hx (C.third_kd p) (G.half _ k1 k2).1 hu (G.top u hu.1).1 hp hI

theorem Gone.next (G : Gone C A r α c p t) (O : Op C r α c e b b' l l' T) (hp : C.Ld p) (ht : t ≤ T) :
    Gone C A r α c p (t + 1) ∧ ((plc r α c t p).2 < A - 5 / 2 + ox C r α c t p / 4 → (plc r α c (t + 1) p).2 < A - 5 / 2 + ox C r α c (t + 1) p / 4) := by
  have n5 := O.opn.duo.n5
  have hW := O.opn.no_wait ht
  -- the followers
  have F : ∀ i, C.Fo i → (C.chief i = p → (plc r α c (t + 1) i).2 = A - 5 / 2 ∧ (tgt r α c (t + 1) i).2 = A - 5 / 2) ∧
      (A - 15 / 2 ≤ (plc r α c (t + 1) i).2 ∧ A - 15 / 2 ≤ (tgt r α c (t + 1) i).2) ∧ (plc r α c (t + 1) i).2 ≤ A - 5 / 2 ∧ (tgt r α c (t + 1) i).2 ≤ A - 5 / 2 := fun i hi => by
    obtain ⟨l1, l2⟩ := G.low i hi
    obtain ⟨u1, u2⟩ := G.top i hi
    rcases O.opn.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · rw [e1, e2, SevenOver.part_snd]
      refine ⟨fun h => ?_, ⟨mix_up b0 b1 l1 l2, l2⟩, mix_dn b0 b1 u1 u2, u2⟩
      obtain ⟨h1, h2⟩ := G.half i hi h
      rw [h1, h2]; exact ⟨by ring, rfl⟩
    · rw [e1]
      have key : (C.chief i = p → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (A - 15 / 2 ≤ (plc r α c t i).2 → A - 15 / 2 ≤ (tgt r α c (t + 1) i).2) := by
        by_cases hH : ∃ H, HomeX (plc r α c t) H
        · obtain ⟨-, -, -, h⟩ := SevenGoodForever.turn_home n5 hT hH (b := 0)
          rw [h (O.inn t hi)]; exact ⟨fun _ => rfl, le_rfl, id⟩
        by_cases ho : ∃ q, C.Ld q ∧ 0 < ox C r α c t q
        · obtain ⟨q, hq, h⟩ := ho
          rw [SevenLastMono.out_stay O.opn ht (O.inn t hi) hT (O.lds t hq) h]; exact ⟨fun _ => rfl, le_rfl, id⟩
        · push Not at ho
          have h0 : ox C r α c t p = 0 := le_antisymm (ho p hp) G.out.1
          exact half_foll (O.on t) (O.opn.duo.cells t) (O.team_of ho) hW hH hp (fun f hf hfp => (G.half f hf hfp).1) (at_base h0) (by have := G.wx; rw [h0] at this; linarith) (fun f hf => (G.top f hf).1) hi hT
      exact ⟨fun h => ⟨(G.half i hi h).1, (key.1 h).trans (G.half i hi h).1⟩, ⟨l1, key.2.2 l1⟩, u1, key.2.1.trans u1⟩
  obtain ⟨g1, g2⟩ := G.out
  obtain ⟨t1, t2⟩ := G.ht
  have wx := G.wx
  have wy := G.wy
  rcases O.lead_ev t hp with ⟨β, b0, b1, e1, e2, e3, e4⟩ | ⟨e0, e0', e1, e2, hT, bad⟩
  · refine ⟨⟨fun f hf => (F f hf).1, fun f hf => (F f hf).2.1, fun f hf => (F f hf).2.2, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
    · rw [e1, e3]; exact ⟨mix_up b0 b1 g1 g2, g2⟩
    · rw [e2, e4]; exact ⟨mix_dn b0 b1 t1 t2, t2⟩
    · rw [e1, e2]; nlinarith
    · rw [e3, e4]; exact wy
    · rw [e1, e2]
      have := mix_dn' b0 b1 (sub_neg.2 h) (sub_neg.2 wy)
      linarith
  · have st : (plc r α c t p).2 < A - 5 / 2 + ox C r α c t p / 4 := by rw [← e0', ← e0]; exact wy
    obtain ⟨hH, hS⟩ := G.dark O hp st
    obtain ⟨m1, m2⟩ := bad hH hS
    have y0 : 0 ≤ oy C r α c (t + 1) p := (le_min (by norm_num) g1).trans m1
    refine ⟨⟨fun f hf => (F f hf).1, fun f hf => (F f hf).2.1, fun f hf => (F f hf).2.2, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
    · rw [e1]; exact ⟨g1, y0⟩
    · rw [e2]; exact ⟨t1, m2.trans t1⟩
    · rw [e1, e2]; exact wx
    · rcases le_or_gt (ox C r α c t p) (2 / 5) with h | h
      · rw [min_eq_right h] at m1; linarith
      · obtain ⟨k1, k2⟩ := C.third_half hp
        rcases SevenLastDown.far_look n5 (O.lds t hp) (C.bs_ne p) hT hW hH (O.inn t k1) h with h' | h'
        · have h' : 2 / 5 < oy C r α c (t + 1) p := h'
          linarith
        · rw [(G.half _ k1 k2).1] at h'; linarith
    · rw [e1, e2]; exact h

theorem dark_ends {F y : ℝ} (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hp : C.Ld p) (hk : C.Fo k) (S : SevenLastAloneAfter.Dark r α c p F y k s u) (uT : u ≤ T)
    (top : (plc r α c s p).2 ≤ F + (H + 13) ∧ (tgt r α c s p).2 ≤ F + (H + 13)) (hE : r.EpochsBetween (SevenLastAloneAfter.darkEpochs J N) s u) : False := by
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by rw [C.card]; norm_num
  have e : H + 4 * ((palette w.1.col).card : ℝ) + 5 = H + 13 := by rw [hκ]; ring
  rw [← e] at top
  have : ∃ v ≤ u, Over r α c v := by
    rcases O.side hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact SevenLastAloneAfter.dark_over O.opn.duo.symm O.opn.frame hH.symm hN hJ (O.inn 0 hk) S top hE
    · exact SevenLastAloneAfter.dark_over O.opn.duo O.opn.frame hH hN hJ (O.inn 0 hk) S top hE
  obtain ⟨v, h1, h2⟩ := this
  exact O.opn.opn v (h1.trans uT) h2

theorem Gone.ends (G : Gone C A r α c p s) (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hp : C.Ld p)
    (hE : r.EpochsBetween (SevenLastManyAfter.goneEpochs J N) s T) : False := by
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  have all : ∀ τ, s ≤ τ → τ ≤ T → Gone C A r α c p τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ hτ ih => exact fun h => ((ih (by omega)).next O hp (by omega)).1
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look O.opn.duo E p
  have str : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ p).2 < A - 5 / 2 + ox C r α c τ p / 4 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _
      have h := (all v v1 (by omega)).wy
      unfold oy at h; unfold ox
      rw [v3]; rw [v4] at h; exact h
    | succ τ hτ ih => exact fun h => ((all τ (by omega) (by omega)).next O hp (by omega)).2 (ih (by omega))
  obtain ⟨k1, k2⟩ := C.third_half hp
  exact dark_ends (s := v) (u := T) (k := C.third p) (F := A - 15 / 2) (y := A - 5 / 2) O hH hN hJ hp k1
    ⟨fun τ a b => ((all τ (by omega) b).dark O hp (str τ a b)).1, fun τ a b => ((all τ (by omega) b).dark O hp (str τ a b)).2,
      fun τ a b i hi => ((all τ (by omega) b).low i ((O.on τ).inner.1 hi)).1, fun τ a b => (all τ (by omega) b).half _ k1 k2⟩ le_rfl
    (by have := (all v v1 (by omega)).ht; have := hH.1; constructor <;> linarith) (epochs_earlier (by omega) hE)

/-- **What is known of a leader**: it is at home or outside, place and target; it is on the way outwards, or its target is `2/5` or more outside; it goes down, and it is not above `A`. -/
structure Lead (C : Crew w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 ≤ ox C r α c t p
  aim : min (2 / 5) (ox C r α c t p) ≤ oy C r α c t p
  down : (tgt r α c t p).2 ≤ (plc r α c t p).2
  top : (plc r α c t p).2 ≤ A

theorem Lead.out' (L : Lead C A r α c p t) : 0 ≤ oy C r α c t p := (le_min (by norm_num) L.out).trans L.aim

/-- **All followers at rest on `A - 5/2`, and a home line or a service: over in time.** -/
theorem flat_ends (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hf : ∀ f, C.Fo f → (plc r α c s f).2 = A - 5 / 2 ∧ (tgt r α c s f).2 = A - 5 / 2) (L : ∀ p, C.Ld p → Lead C A r α c p s)
    (h : (∃ H, HomeX (plc r α c s) H) ∨ (Level C A (plc r α c s) ∧ ∃ q, C.Ld q ∧ Snd w.1.col (plc r α c s) q)) (hE : r.EpochsBetween (SevenLastManyAfter.goneEpochs J N) s T) : False := by
  have D := O.opn.duo
  have hsT := epochs_le hE
  -- the leaders are on the home line
  have line : ∀ p, C.Ld p → ox C r α c s p ≤ 2 / 5 ∧ (plc r α c s p).2 = A - 5 / 2 + ox C r α c s p / 4 := fun p hp => by
    rcases h with ⟨X, h1, h2, -⟩ | ⟨h, -⟩
    · have hk := (C.third_fo p).1
      have h3 := h1 _ (O.inn s hk)
      rw [(hf _ hk).1] at h3
      obtain ⟨⟨-, h4⟩, h5⟩ := h2 _ _ (O.lds s hp)
      rw [← h3] at h5
      exact ⟨h4, h5⟩
    · have h3 := h.2 p hp
      have h4 : ox C r α c s p = 0 := by unfold ox; rw [h3]; exact offs_base (C.bs_ne p)
      rw [h4, h3]; norm_num
  by_cases hr : ∀ p, C.Ld p → tgt r α c s p = plc r α c s p
  · have all : tgt r α c s = plc r α c s := funext fun j => by
      by_cases hj : C.Fo j
      · exact by_contra fun h => SevenLastManyTrue.height_ne D (O.inn s hj) h ((hf j hj).2.trans (hf j hj).1.symm)
      · exact hr j (C.not_fo hj)
    rcases h with ⟨X, hX⟩ | ⟨-, q, hq, hS⟩
    · refine O.opn.opn s hsT (.inr (.inr ⟨X, ?_, fun f hf' => ?_, fun b l hl => ?_⟩))
      · exact (SevenOver.homeAt_iff (SevenSpan.image_iff (plc r α c s))).2 (by rw [add_zero]; exact hX)
      · show (tgt r α c s f).2 = X
        rw [all]; exact hX.1 f hf'
      · show (0 ≤ offs b (tgt r α c s l).1 ∧ offs b (tgt r α c s l).1 ≤ offs b (plc r α c s l).1) ∧ (tgt r α c s l).2 = X + offs b (tgt r α c s l).1 / 4
        rw [all]
        obtain ⟨⟨h1, -⟩, h2⟩ := hX.2.1 b l hl
        exact ⟨⟨h1, le_rfl⟩, h2⟩
    · rcases SevenLooseHalt.final_or_over D all (O.lds s hq) hS with h | ⟨a, -, X, hI⟩
      · exact O.opn.opn s hsT h
      · obtain ⟨u, hu, -⟩ := C.pd_other q
        exact no_final (O.on s) (C.third_kd q) (hf _ (C.third_fo q).1).1 hu (hf u hu.1).1.le hq hI
  · push Not at hr
    obtain ⟨p, hp, hne⟩ := hr
    have Lp := L p hp
    obtain ⟨l1, l2⟩ := line p hp
    have a1 := Lp.aim
    rw [min_eq_right l1] at a1
    have a2 := Lp.down
    refine Gone.ends (p := p) (s := s) (A := A) ⟨fun f h _ => hf f h, fun f h => by rw [(hf f h).1, (hf f h).2]; constructor <;> linarith, fun f h => ⟨(hf f h).1.le, (hf f h).2.le⟩, ⟨Lp.out, Lp.out'⟩, ⟨by linarith, by linarith⟩, l2.le, ?_⟩ O hH hN hJ hp hE
    by_contra hlt
    have hlt := not_lt.1 hlt
    have e1 : (tgt r α c s p).2 = (plc r α c s p).2 := by linarith
    have e2 : oy C r α c s p = ox C r α c s p := by linarith
    exact hne (Prod.ext (SevenReturns.offs_inj (C.bs_ne p) e2) e1)

/-! ## The invariant -/

/-- **The leader `p` is not on a home line to `A - 5/2`, and does not get there**: it is high, or it is lower than `A - 5/2`, or it is more than `2/5` outside, or both leaders are at least `2/5` outside. -/
def Far (C : Crew w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (A - 3 / 2 ≤ (plc r α c t p).2 ∧ A - 3 / 2 ≤ (tgt r α c t p).2) ∨ (plc r α c t p).2 < A - 5 / 2 ∨ (2 / 5 < ox C r α c t p ∧ 2 / 5 < oy C r α c t p) ∨
    ∀ q, C.Ld q → 2 / 5 ≤ ox C r α c t q ∧ 2 / 5 ≤ oy C r α c t q

/-- **The invariant**, places and targets.  `band`, `aim`, `hi`, `lo`: the followers are between `A - 11/4` and `A - 3/2`, and none crosses `A - 5/2`; those of the other colour have targets under `A - 3/2`.
`kd`: the targets of those with the colour of the leaders; `rest`: the ones that are not the nearest of their half are at rest on `A - 5/2`.  `lead`: the leaders.  `g`, `rr`, `tt`: where the leader of a half is
while a follower of this half is on `A - 5/2`, or goes there, or goes on from there. -/
structure Inv (C : Crew w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop where
  band : Band C A (plc r α c t)
  aim : ∀ j, C.Pd j → A - 11 / 4 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 < A - 3 / 2
  hi : ∀ j, C.Pd j → A - 5 / 2 < (plc r α c t j).2 → A - 5 / 2 ≤ (tgt r α c t j).2
  lo : ∀ j, C.Pd j → (plc r α c t j).2 ≤ A - 5 / 2 → (tgt r α c t j).2 ≤ A - 5 / 2
  kd : ∀ k, C.Kd k → A - 11 / 4 ≤ (tgt r α c t k).2 ∧ (tgt r α c t k).2 ≤ A - 5 / 2
  rest : ∀ k, C.Kd k → k ≠ C.third k → (tgt r α c t k).2 = A - 5 / 2
  lead : ∀ p, C.Ld p → Lead C A r α c p t
  g : ∀ p, C.Ld p → (plc r α c t (C.third p)).2 = A - 5 / 2 → (plc r α c t p).2 ≤ A - 5 / 2 ∨ Far C A r α c p t
  rr : ∀ p, C.Ld p → (plc r α c t (C.third p)).2 ≠ A - 5 / 2 → (tgt r α c t (C.third p)).2 = A - 5 / 2 → (plc r α c t p).2 ≤ A - 5 / 2
  tt : ∀ f, C.Fo f → (plc r α c t f).2 = A - 5 / 2 → (tgt r α c t f).2 < A - 5 / 2 → Far C A r α c (C.chief f) t

/-- No home line, and no service with all robots on `A - 5/2`. -/
def Calm (C : Crew w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  (¬ ∃ H, HomeX (plc r α c t) H) ∧ ∀ q, C.Ld q → Snd w.1.col (plc r α c t) q → ¬ Level C A (plc r α c t)

/-- **If the calm ends, the start is over in time.** -/
theorem Inv.stops (I : Inv C A r α c s) (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : ¬ Calm C A r α c s)
    (hE : r.EpochsBetween (SevenLastManyAfter.goneEpochs J N) s T) : False := by
  have hsT := epochs_le hE
  have h' : (∃ H, HomeX (plc r α c s) H) ∨ (Level C A (plc r α c s) ∧ ∃ q, C.Ld q ∧ Snd w.1.col (plc r α c s) q) := by
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    exact h ⟨h1, fun q hq hS hL => h2 ⟨hL, q, hq, hS⟩⟩
  -- all followers are on `A - 5/2`
  have pl : ∀ f, C.Fo f → (plc r α c s f).2 = A - 5 / 2 := by
    rcases h' with ⟨X, hX⟩ | ⟨hL, -⟩
    · have lev : ∀ f, C.Fo f → (plc r α c s f).2 = X := fun f hf => hX.1 f (O.inn s hf)
      have hX := lev _ C.mid_kd.1
      rw [I.band.mid] at hX
      intro f hf; rw [lev f hf, hX]
    · exact hL.1
  have near : ∀ p, C.Ld p → ¬ Far C A r α c p s := fun p hp hZ => by
    have Lp := I.lead p hp
    rcases h' with ⟨X, hX⟩ | ⟨hL, -⟩
    · have h1 : ∀ q, C.Ld q → ox C r α c s q ≤ 2 / 5 ∧ (plc r α c s q).2 = A - 5 / 2 + ox C r α c s q / 4 := fun q hq => by
        obtain ⟨⟨-, h1⟩, h2⟩ := hX.2.1 _ _ (O.lds s hq)
        have hk := (C.third_fo q).1
        have h3 := hX.1 _ (O.inn s hk)
        rw [pl _ hk] at h3
        rw [← h3] at h2; exact ⟨h1, h2⟩
      obtain ⟨a1, a2⟩ := h1 p hp
      have a3 := Lp.out
      rcases hZ with ⟨h, -⟩ | h | ⟨h, -⟩ | h
      · linarith
      · linarith
      · linarith
      · refine O.opn.no_wait hsT ⟨A - 12 / 5, fun b q hq => ?_, fun f hf => ?_⟩
        · obtain ⟨hq', rfl⟩ := (O.on s).leads.1 hq
          obtain ⟨b1, b2⟩ := h1 q hq'
          have e : ox C r α c s q = 2 / 5 := le_antisymm b1 (h q hq').1
          rw [e] at b2
          exact ⟨e, by rw [b2]; ring⟩
        · rw [pl f ((O.on s).inner.1 hf)]; linarith
    · have h1 := hL.2 p hp
      have h2 : ox C r α c s p = 0 := by unfold ox; rw [h1]; exact offs_base (C.bs_ne p)
      have h3 : (plc r α c s p).2 = A - 5 / 2 := by rw [h1]
      rcases hZ with ⟨h, -⟩ | h | ⟨h, -⟩ | h
      · linarith
      · linarith
      · rw [h2] at h; norm_num at h
      · have := (h p hp).1; rw [h2] at this; norm_num at this
  have ta : ∀ f, C.Fo f → (tgt r α c s f).2 = A - 5 / 2 := fun f hf => by
    have le : (tgt r α c s f).2 ≤ A - 5 / 2 := by
      exact (C.fo_or hf).elim (fun h1 => I.lo f h1 (pl f hf).le) fun h1 => (I.kd f h1).2
    exact le_antisymm le (not_lt.1 fun h1 => near _ (C.chief_ld f) (I.tt f hf (pl f hf) h1))
  exact flat_ends O hH hN hJ (fun f hf => ⟨pl f hf, ta f hf⟩) I.lead h' hE

/-- One event of a leader in the calm. -/
theorem Inv.lead_next (I : Inv C A r α c t) (O : Op C r α c e b b' l l' T) (ht : t ≤ T) (M : Calm C A r α c t) (hp : C.Ld p) :
    Lead C A r α c p (t + 1) ∧ ((plc r α c t p).2 ≤ A - 5 / 2 → (plc r α c (t + 1) p).2 ≤ A - 5 / 2) ∧
      (((plc r α c t (C.third p)).2 = A - 5 / 2 ∨ ∃ j, C.Pd j ∧ (plc r α c t j).2 ≤ A - 5 / 2) → Far C A r α c p t → Far C A r α c p (t + 1)) := by
  have n5 := O.opn.duo.n5
  have hx := O.on t
  have hW := O.opn.no_wait ht
  obtain ⟨hH, hL⟩ := M
  -- what a look does to a leader
  have key : ∀ q, C.Ld q → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ox C r α c (t + 1) q = ox C r α c t q + β * (oy C r α c t q - ox C r α c t q) ∧ (plc r α c (t + 1) q).2 = (plc r α c t q).2 + β * ((tgt r α c t q).2 - (plc r α c t q).2) ∧
      oy C r α c (t + 1) q = oy C r α c t q ∧ (tgt r α c (t + 1) q).2 = (tgt r α c t q).2) ∨
      ((ox C r α c (t + 1) q = ox C r α c t q ∧ (plc r α c (t + 1) q).2 = (plc r α c t q).2 ∧ min (2 / 5) (ox C r α c t q) ≤ oy C r α c (t + 1) q ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2) ∧
        ((((∀ p, C.Ld p → ox C r α c t p = 0) ∧ (((plc r α c t (C.third q)).2 = A - 5 / 2 ∨ ∃ j, C.Pd j ∧ (plc r α c t j).2 ≤ A - 5 / 2) → A - 3 / 2 ≤ (plc r α c t q).2 → A - 3 / 2 ≤ (tgt r α c (t + 1) q).2)) ∨
          ((A - 3 / 2 ≤ (plc r α c t q).2 → A - 3 / 2 ≤ (tgt r α c (t + 1) q).2 ∨ (2 / 5 < ox C r α c t q ∧ 2 / 5 < oy C r α c (t + 1) q) ∨ ∀ p, C.Ld p → 2 / 5 ≤ ox C r α c t p) ∧
            (2 / 5 < ox C r α c t q → 2 / 5 < oy C r α c (t + 1) q ∨ (plc r α c t q).2 < A - 5 / 2))))) := fun q hq => by
    rcases O.lead_ev t hq with h | ⟨-, -, e1, e2, hT, bad⟩
    · exact .inl h
    right
    by_cases hS : Snd w.1.col (plc r α c t) q
    · obtain ⟨h1, tm⟩ := O.snd_team hS
      have h0 : ∀ p, C.Ld p → ox C r α c t p = 0 := fun p hp => le_antisymm (h1 p hp) (I.lead p hp).out
      rcases good_band hx tm hq hT (O.home_of h0) hW I.band hS with h | ⟨nb, z1, z2, z3⟩
      · exact absurd h (hL q hq hS)
      · have y0 : oy C r α c (t + 1) q = 0 := by unfold oy; rw [z1]; exact offs_base (C.bs_ne q)
        refine ⟨⟨e1, e2, ?_, z2⟩, .inl ⟨h0, fun h => z3 (h.resolve_right fun ⟨j, hj, h⟩ => absurd (nb j hj) (not_lt.2 h))⟩⟩
        rw [y0, h0 q hq]; exact min_le_right _ _
    · obtain ⟨m1, m2⟩ := bad hH hS
      have hk := C.third_kd q
      have k3 := (I.band.kd _ hk).2
      refine ⟨⟨e1, e2, m1, m2⟩, .inr ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · rcases SevenLastDown.high_look (R := A) n5 (O.lds t hq) (C.bs_ne q) hT hW hH hS (O.inn t hk.1) k3 hi with h | h | ⟨h, β, j, hne, hj, h', -⟩
        · exact .inl h
        · exact .inr (.inl h)
        · refine .inr (.inr fun p hp => ?_)
          by_cases hpq : p = q
          · subst hpq; exact h.ge
          · obtain ⟨hj1, rfl⟩ := hx.leads.1 hj
            have e : p = j := by
              rcases O.side hp with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rcases O.side hq with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases O.side hj1 with ⟨-, h3⟩ | ⟨-, h3⟩
              · exact absurd (h1.trans h2.symm) hpq
              · exact absurd (h1.trans h2.symm) hpq
              · exact h1.trans h3.symm
              · exact absurd (by rw [h2, h3]) hne
              · exact absurd (by rw [h2, h3]) hne
              · exact h1.trans h3.symm
              · exact absurd (h1.trans h2.symm) hpq
              · exact absurd (h1.trans h2.symm) hpq
            subst e; exact h'.ge
      · rcases SevenLastDown.far_look n5 (O.lds t hq) (C.bs_ne q) hT hW hH (O.inn t hk.1) hi with h | h
        · exact .inl h
        · exact .inr (by linarith)
  have Lp := I.lead p hp
  have l1 := Lp.out
  have l2 := Lp.out'
  have l3 := Lp.aim
  have l4 := Lp.down
  have l5 := Lp.top
  refine ⟨?_, ?_, ?_⟩
  · rcases key p hp with ⟨β, b0, b1, e1, e2, e3, e4⟩ | ⟨⟨e1, e2, m1, m2⟩, -⟩
    · refine ⟨by rw [e1]; exact mix_up b0 b1 l1 l2, ?_, by rw [e2, e4]; nlinarith, by rw [e2]; exact mix_dn b0 b1 l5 (l4.trans l5)⟩
      rw [e1, e3]
      rcases min_le_iff.1 l3 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (mix_dn b0 b1 h le_rfl)
    · exact ⟨by rw [e1]; exact l1, by rw [e1]; exact m1, by rw [e2]; exact m2, by rw [e2]; exact l5⟩
  · intro h
    rcases key p hp with ⟨β, b0, b1, -, e2, -⟩ | ⟨⟨-, e2, -⟩, -⟩
    · rw [e2]; exact mix_dn b0 b1 h (l4.trans h)
    · rw [e2]; exact h
  · intro hcond hZ
    have two : (∀ q, C.Ld q → 2 / 5 ≤ ox C r α c t q) → ∀ q, C.Ld q → 2 / 5 ≤ ox C r α c (t + 1) q ∧ 2 / 5 ≤ oy C r α c (t + 1) q := fun h q hq => by
      have h1 := h q hq
      have h2 : 2 / 5 ≤ oy C r α c t q := by have := (I.lead q hq).aim; rwa [min_eq_left h1] at this
      rcases key q hq with ⟨β, b0, b1, e1, -, e3, -⟩ | ⟨⟨e1, -, m1, -⟩, -⟩
      · rw [e1, e3]; exact ⟨mix_up b0 b1 h1 h2, h2⟩
      · rw [min_eq_left h1] at m1; rw [e1]; exact ⟨h1, m1⟩
    rcases hZ with ⟨z1, z2⟩ | z1 | ⟨z1, z2⟩ | z
    · rcases key p hp with ⟨β, b0, b1, -, e2, -, e4⟩ | ⟨⟨e1, e2, -⟩, ⟨-, h⟩ | ⟨h, -⟩⟩
      · left; rw [e2, e4]; exact ⟨mix_up b0 b1 z1 z2, z2⟩
      · left; rw [e2]; exact ⟨z1, h hcond z1⟩
      · rcases h z1 with h | ⟨h, h'⟩ | h
        · left; rw [e2]; exact ⟨z1, h⟩
        · right; right; left; rw [e1]; exact ⟨h, h'⟩
        · right; right; right; exact two h
    · right; left
      rcases key p hp with ⟨β, b0, b1, -, e2, -⟩ | ⟨⟨-, e2, -⟩, -⟩
      · rw [e2]; exact mix_dn' b0 b1 z1 (l4.trans_lt z1)
      · rw [e2]; exact z1
    · rcases key p hp with ⟨β, b0, b1, e1, -, e3, -⟩ | ⟨⟨e1, e2, -⟩, ⟨h, -⟩ | ⟨-, h⟩⟩
      · right; right; left; rw [e1, e3]; exact ⟨mix_up' b0 b1 z1 z2, z2⟩
      · rw [h p hp] at z1; norm_num at z1
      · rcases h z1 with h | h
        · right; right; left; rw [e1]; exact ⟨z1, h⟩
        · right; left; rw [e2]; exact h
    · right; right; right; exact two fun q hq => (z q hq).1

/-- **The invariant lasts as long as the calm.** -/
theorem Inv.next (I : Inv C A r α c t) (O : Op C r α c e b b' l l' T) (ht : t ≤ T) (M : Calm C A r α c t) : Inv C A r α c (t + 1) := by
  have L := fun p (hp : C.Ld p) => I.lead_next O ht M hp
  have ev := fun i (hi : C.Fo i) => O.foll_ev ht hi fun p hp => (I.lead p hp).out
  have BP := I.band.pd
  have BK := I.band.kd
  have hM := I.band.mid
  -- a view is one of the level `A`, and `i` is not above `A - 5/2`
  have rd : ∀ {i v}, C.Fo i → Reads C (plc r α c t) i v → (plc r α c t i).2 ≤ A - 5 / 2 ∧ A - 11 / 4 ≤ (plc r α c t i).2 ∧ ¬ (C.Kd i ∧ i ≠ C.third i) ∧ (C.third i ≠ i → (plc r α c t (C.third i)).2 = A - 5 / 2) ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ((v = (plc r α c t i).2 + β * (A - 11 / 4 - (plc r α c t i).2) ∧ (plc r α c t (C.chief i)).2 ≠ A - 5 / 2) ∨
        (v = (plc r α c t i).2 + β * (A - 5 / 2 - (plc r α c t i).2) ∧ (plc r α c t (C.chief i)).2 = A - 5 / 2)) := fun {i v} hi ⟨hn, Y, z1, z2, z3, z4, β, b0, b1, hv⟩ => by
    by_cases him : i = C.mid
    · subst him
      exact absurd ⟨C.mid_kd, C.mid_ne⟩ hn
    · have hY : Y = A - 3 / 2 := by have := z4 _ C.mid_kd (Ne.symm him) C.mid_ne; linarith
      subst hY
      have a := z2 i (.inr rfl)
      refine ⟨by linarith [a.2], by linarith [a.1], hn, fun h => by rw [z3 h]; ring, β, b0, b1, ?_⟩
      have e1 : A - 3 / 2 - 5 / 4 = A - 11 / 4 := by ring
      have e2 : A - 3 / 2 - 1 = A - 5 / 2 := by ring
      rw [e1, e2] at hv; exact hv
  have rd2 : ∀ {i v}, C.Fo i → Reads C (plc r α c t) i v → A - 11 / 4 ≤ v ∧ v ≤ A - 5 / 2 := fun {i v} hi h => by
    obtain ⟨a1, a2, -, h⟩ := rd hi h
    obtain ⟨-, β, b0, b1, ⟨hv, -⟩ | ⟨hv, -⟩⟩   := h <;> rw [hv]
    · exact ⟨mix_up b0 b1 a2 le_rfl, mix_dn b0 b1 a1 (by linarith)⟩
    · exact ⟨mix_up b0 b1 a2 (by linarith), mix_dn b0 b1 a1 le_rfl⟩
  -- the followers of the other colour
  have P : ∀ j, C.Pd j → (A - 11 / 4 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ A - 3 / 2) ∧ (A - 11 / 4 ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 < A - 3 / 2) ∧
      (A - 5 / 2 < (plc r α c (t + 1) j).2 → A - 5 / 2 ≤ (tgt r α c (t + 1) j).2) ∧ ((plc r α c (t + 1) j).2 ≤ A - 5 / 2 → (tgt r α c (t + 1) j).2 ≤ A - 5 / 2) := fun j hj => by
    obtain ⟨a1, a2⟩ := BP j hj
    obtain ⟨a3, a4⟩ := I.aim j hj
    have h1 := I.hi j hj
    have h2 := I.lo j hj
    rcases ev j hj.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨h, -⟩⟩
    · rw [e1, e2]
      refine ⟨⟨mix_up b0 b1 a1 a3, mix_dn b0 b1 a2 a4.le⟩, ⟨a3, a4⟩, fun h => ?_, fun h => ?_⟩
      · by_contra h3
        have h3 := not_le.1 h3
        rcases le_or_gt (plc r α c t j).2 (A - 5 / 2) with h4 | h4
        · exact absurd h (not_lt.2 (mix_dn b0 b1 h4 (h2 h4)))
        · exact absurd (h1 h4) (not_le.2 h3)
      · by_contra h3
        have h3 := not_le.1 h3
        rcases le_or_gt (plc r α c t j).2 (A - 5 / 2) with h4 | h4
        · exact absurd (h2 h4) (not_le.2 h3)
        · exact absurd h (not_le.2 (mix_up' b0 b1 h4 h3))
    · rw [e1, e2]; rw [e] at a4; exact ⟨⟨a1, a2⟩, ⟨a1, a4⟩, le_of_lt, id⟩
    · have a5 := (rd hj.1 h).1
      obtain ⟨a6, a7⟩ := rd2 hj.1 h
      rw [e1]
      exact ⟨⟨a1, a2⟩, ⟨a6, by linarith⟩, fun h => absurd h (not_lt.2 a5), fun _ => a7⟩
  -- the others
  have far' : ∀ k, C.Kd k → k ≠ C.third k → (plc r α c (t + 1) k).2 = A - 5 / 2 ∧ (tgt r α c (t + 1) k).2 = A - 5 / 2 := fun k hk hne => by
    have a1 := I.band.far k hk hne
    have a2 := I.rest k hk hne
    rcases ev k hk.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨h, -⟩⟩
    · rw [e1, e2, a1, a2]; exact ⟨by ring, rfl⟩
    · rw [e1, e2]; exact ⟨a1, a1⟩
    · exact absurd ⟨hk, hne⟩ h.1
  have K : ∀ k, C.Kd k → (A - 11 / 4 ≤ (plc r α c (t + 1) k).2 ∧ (plc r α c (t + 1) k).2 ≤ A - 5 / 2) ∧ A - 11 / 4 ≤ (tgt r α c (t + 1) k).2 ∧ (tgt r α c (t + 1) k).2 ≤ A - 5 / 2 := fun k hk => by
    by_cases hne : k = C.third k
    · obtain ⟨a1, a2⟩ := BK k hk
      obtain ⟨a3, a4⟩ := I.kd k hk
      rcases ev k hk.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨h, -⟩⟩
      · rw [e1, e2]; exact ⟨⟨mix_up b0 b1 a1 a3, mix_dn b0 b1 a2 a4⟩, a3, a4⟩
      · rw [e1, e2]; exact ⟨⟨a1, a2⟩, a1, a2⟩
      · rw [e1]; exact ⟨⟨a1, a2⟩, rd2 hk.1 h⟩
    · obtain ⟨h1, h2⟩ := far' k hk hne
      rw [h1, h2]; constructor <;> constructor <;> linarith
  -- a follower that goes on from `A - 5/2`
  have on : ∀ f, C.Fo f → (plc r α c t f).2 = A - 5 / 2 → (tgt r α c (t + 1) f).2 < A - 5 / 2 → Reads C (plc r α c t) f (tgt r α c (t + 1) f).2 →
      Far C A r α c (C.chief f) t ∧ (plc r α c t (C.third f)).2 = A - 5 / 2 := fun f hf hx hlt h => by
    obtain ⟨-, -, -, z3, β, b0, b1, hv⟩ := rd hf h
    have k3 : (plc r α c t (C.third f)).2 = A - 5 / 2 := by
      by_cases h : C.third f = f
      · rw [h]; exact hx
      · exact z3 h
    refine ⟨?_, k3⟩
    have ne : (plc r α c t (C.chief f)).2 ≠ A - 5 / 2 := by
      rcases hv with ⟨-, h⟩ | ⟨hv, -⟩
      · exact h
      · exfalso
        have : (tgt r α c (t + 1) f).2 = A - 5 / 2 := by rw [hv, hx]; ring
        exact absurd this hlt.ne
    have := I.g _ (C.chief_ld f) (by rw [C.third_eq (C.chief_of (C.chief_ld f))]; exact k3)
    exact this.elim (fun h => .inr (.inl (lt_of_le_of_ne h ne))) id
  refine ⟨⟨fun j hj => (P j hj).1, fun k hk => (K k hk).1, fun k hk h => (far' k hk h).1⟩, fun j hj => (P j hj).2.1, fun j hj => (P j hj).2.2.1, fun j hj => (P j hj).2.2.2, fun k hk => (K k hk).2,
    fun k hk h => (far' k hk h).2, fun p hp => (L p hp).1, fun p hp hx => ?_, fun p hp hx hy => ?_, fun f hf hx hy => ?_⟩
  · obtain ⟨-, l2, l3⟩ := L p hp
    have hk := C.third_kd p
    have a2 := (I.kd _ hk).2
    have a4 := (BK _ hk).2
    by_cases h : (plc r α c t (C.third p)).2 = A - 5 / 2
    · exact (I.g p hp h).imp l2 (l3 (.inl h))
    · left
      apply l2
      refine I.rr p hp h ?_
      rcases ev _ hk.1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · by_contra h'
        have := mix_dn' b0 b1 (lt_of_le_of_ne a4 h) (lt_of_le_of_ne a2 h')
        rw [← e1, hx] at this; exact lt_irrefl _ this
      · rw [e1] at hx; exact absurd hx h
  · have l2 := (L p hp).2.1
    apply l2
    have hk := C.third_kd p
    have a4 := (BK _ hk).2
    rcases ev _ hk.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨h, -⟩⟩
    · rw [e2] at hy
      refine I.rr p hp (fun h => hx ?_) hy
      rw [e1, h, hy]; ring
    · rw [e1] at hx; rw [e2] at hy; exact absurd hy hx
    · rw [e1] at hx
      have lt := lt_of_le_of_ne a4 hx
      obtain ⟨-, -, -, -, β, b0, b1, hv⟩ := rd hk.1 h
      rw [C.third_chief, C.chief_of hp] at hv
      rcases hv with ⟨hv, -⟩ | ⟨-, e⟩
      · rw [hv] at hy
        have := mix_dn' b0 b1 lt (show A - 11 / 4 < A - 5 / 2 by linarith)
        rw [hy] at this; exact absurd this (lt_irrefl _)
      · exact e.le
  · have l3 := (L _ (C.chief_ld f)).2.2
    rw [C.third_eq (C.chief_of (C.chief_ld f))] at l3
    rcases ev f hf with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨h, -⟩⟩
    · rw [e2] at hy
      have le : (plc r α c t f).2 ≤ A - 5 / 2 := by
        rcases C.fo_or hf with h1 | h1
        · exact not_lt.1 fun h => absurd (I.hi f h1 h) (not_le.2 hy)
        · exact (BK f h1).2
      have hx' : (plc r α c t f).2 = A - 5 / 2 := by
        by_contra h
        have := mix_dn' b0 b1 (lt_of_le_of_ne le h) hy
        rw [← e1, hx] at this; exact lt_irrefl _ this
      refine l3 ?_ (I.tt f hf hx' hy)
      rcases C.fo_or hf with h1 | h1
      · exact .inr ⟨f, h1, le⟩
      · left
        by_cases h : f = C.third f
        · rw [← h]; exact hx'
        · exact absurd (I.rest f h1 h) hy.ne
    · rw [e1] at hx; rw [e2, hx] at hy; exact absurd hy (lt_irrefl _)
    · rw [e1] at hx
      obtain ⟨h1, h2⟩ := on f hf hx hy h
      exact l3 (.inl h2) h1

/-! ## The end -/

/-- Epochs from a state of the invariant up to `Over`. -/
def endEpochs (J N : ℕ) : ℕ := 1 + (SevenLastAloneAfter.darkEpochs J N + SevenLastManyAfter.goneEpochs J N)

/-- **From the invariant the start is over in time**: when each follower of the other colour has looked once, all of them are under `A - 3/2`, and after this no leader has a good view. -/
theorem Inv.ends (I : Inv C A r α c s) (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (endEpochs J N) s T) : False := by
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨T', hE1, hE2⟩ := epochs_add _ hE
  have h1 := epochs_le hE1
  have h2 := epochs_le hE2
  have hs : s ≤ u' := E.1
  by_cases calm : ∀ τ, s ≤ τ → τ ≤ T' → Calm C A r α c τ
  swap
  · push Not at calm
    obtain ⟨τ, a, b, hc⟩ := calm
    have hex : ∃ τ, s ≤ τ ∧ τ ≤ T' ∧ ¬ Calm C A r α c τ := ⟨τ, a, b, hc⟩
    obtain ⟨a, b, hc⟩ := Nat.find_spec hex
    have inv : ∀ τ, s ≤ τ → τ ≤ Nat.find hex → Inv C A r α c τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => I
      | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) (not_not.1 fun h' => Nat.find_min hex (m := τ) (by omega) ⟨hτ, by omega, h'⟩)
    exact (inv _ a le_rfl).stops O hH hN hJ hc (epochs_earlier b hE2)
  have inv : ∀ τ, s ≤ τ → τ ≤ T' → Inv C A r α c τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => I
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) (calm τ hτ (by omega))
  have under : ∀ j, C.Pd j → ∀ τ, u ≤ τ → τ ≤ T' → (plc r α c τ j).2 < A - 3 / 2 := fun j hj => by
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look O.opn.duo E j
    have key : ∀ τ, v ≤ τ → τ ≤ T' → (plc r α c τ j).2 < A - 3 / 2 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => intro _; rw [v3]; exact (I.aim j hj).2
      | succ τ hτ ih =>
        intro h
        have h3 := ih (by omega)
        have I' := inv τ (by omega) (by omega)
        rcases O.foll_ev (t := τ) (by omega) hj.1 fun p hp => (I'.lead p hp).out with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
        · rw [e1]; exact mix_dn' b0 b1 h3 (I'.aim j hj).2
        · rw [e1]; exact h3
    exact fun τ a b => key τ (by omega) b
  have hl : C.Ld l := ((O.on 0).leads.1 (O.opn.duo.lead 0)).1
  refine dark_ends (s := u) (u := T') (k := C.mid) (F := A - 15 / 4) (y := A - 5 / 2) O hH hN hJ hl C.mid_kd.1 ⟨fun τ a b => (calm τ (by omega) b).1, fun τ a b hS => ?_, fun τ a b i hi => ?_, fun τ a b => ?_⟩ h2 ?_ hE1
  · have I' := inv τ (by omega) b
    obtain ⟨h0, tm⟩ := O.snd_team hS
    have h0 : ∀ p, C.Ld p → ox C r α c τ p = 0 := fun p hp => le_antisymm (h0 p hp) (I'.lead p hp).out
    rcases good_final (O.on τ) tm hl (O.home_of h0) I'.band hS with h | ⟨a', -, X, hI⟩
    · exact (calm τ (by omega) b).2 l hl hS h
    · have hX := ((final_gap (O.on τ) hl hI).2.1 _ C.mid_kd).2 C.mid_ne
      rw [I'.band.mid] at hX
      obtain ⟨v, hv, h3⟩ := final_far (O.on τ) hl hI
      linarith [under v hv τ a b]
  · have I' := inv τ (by omega) b
    rcases C.fo_or ((O.on τ).inner.1 hi) with h | h
    · linarith [(I'.band.pd i h).1]
    · linarith [(I'.band.kd i h).1]
  · have I' := inv τ (by omega) b
    exact ⟨I'.band.mid, I'.rest _ C.mid_kd C.mid_ne⟩
  · have L := (inv u (by omega) h1).lead l hl
    have := L.top
    have := L.down
    have := hH.1
    constructor <;> linarith

end engine

/-! ## From the run to the invariant -/

section team

open SevenRowGroups (colOf Fol half_pos fol_iff at_col dist_inj col_inj)
open SevenLastManyPlaces (side side_base side_or own_side side_lead lead_side side_lt)

variable {n m : ℕ} {col : Fin n → Fin m} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {β : ℝ} {f g j k : Fin n} {mu la : Fin m}

/-- **The team of an even number `n ≥ 8` of robots of two colours** whose leaders have the colour `la` of rank `2`: each half has a follower of this colour (`some`), one of them is not the nearest one of its half
(`mid`), and two followers have the other colour (`two`). -/
theorem crew_ex (n8 : 8 ≤ n) (ho : ¬ Odd n) (tm : Team x col e) (hc : Settle.Cells x e) (card : (palette col).card = 2) (rkm : rk (palette col) mu = 1) (rkl : rk (palette col) la = 2)
    (mem : ∀ a ∈ palette col, a = mu ∨ a = la) (ldc : ∀ j, Base n (colOf e j) → col j = la) (some : ∀ j, ∃ k, (Fol e k ∧ col k = la) ∧ side e k = side e j)
    (mid : ∃ k i, (Fol e k ∧ col k = la) ∧ (Fol e i ∧ col i = la) ∧ side e i = side e k ∧ |colOf e i - side e k| < |colOf e k - side e k|) (two : ∃ i j, i ≠ j ∧ (Fol e i ∧ col i = mu) ∧ Fol e j ∧ col j = mu) :
    ∃ C : Crew col, C.mu = mu ∧ C.la = la ∧ ∀ x', Settle.Cells x' e → On C x' := by
  have hn : 5 ≤ n := by omega
  have hch : ∀ j, ∃ q, colOf e q = side e j := fun j => by
    obtain ⟨k, hk, h⟩ := base_index (by omega) (side_base (e := e) ho j)
    exact ⟨e.symm ⟨k, hk⟩, by unfold colOf; rw [Equiv.apply_symm_apply]; exact h.symm⟩
  have near : ∀ j, ∃ k, ((Fol e k ∧ col k = la) ∧ side e k = side e j) ∧ ∀ i, Fol e i → col i = la → side e i = side e j → i ≠ k → |colOf e k - side e j| < |colOf e i - side e j| := fun j => by
    obtain ⟨k₀, h0⟩ := some j
    obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun k => (Fol e k ∧ col k = la) ∧ side e k = side e j).exists_min_image (fun k => |colOf e k - side e j|) ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
    refine ⟨k, (Finset.mem_filter.1 hk).2, fun i h1 h2 h3 h4 => lt_of_le_of_ne (hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h1, h2⟩, h3⟩)) fun h5 => h4 (dist_inj hn ho (side_base (e := e) ho j) h5.symm)⟩
  choose chief hch using hch
  choose third h3 h4 using near
  obtain ⟨k₁, i₁, hk₁, hi₁, hs₁, hd₁⟩ := mid
  obtain ⟨u₁, u₂, u12, hu₁, hu₂⟩ := two
  have cb : ∀ j, Base n (colOf e (chief j)) := fun j => by rw [hch]; exact side_base ho j
  have cs : ∀ j, side e (chief j) = side e j := fun j => (side_lead hn ho (cb j)).trans (hch j)
  have ce : ∀ {i j}, side e i = side e j → chief i = chief j := fun h => col_inj (e := e) (by rw [hch, hch, h])
  have ce' : ∀ {i j}, chief i = chief j → side e i = side e j := fun h => by rw [← cs, h, cs]
  have cl : ∀ {j}, Base n (colOf e j) → chief j = j := fun h => col_inj (e := e) (by rw [hch, side_lead hn ho h])
  refine ⟨⟨Fol e, fun j => Base n (colOf e j), chief, third, k₁, side e, colOf e, mu, la, hn, ho, card, rkm, rkl, mem, fun h => not_not.1 h, fun h h' => h' h, fun h => ldc _ h, cb, cl, fun j => (h3 j).1, fun j => ce (h3 j).2,
    fun {j k} hk hkc h hne => h4 j k hk hkc (ce' h) hne, hk₁, fun h => ?_, fun {p} hp => ?_, fun i => ?_, side_base ho, cs, fun {β} hβ => ?_, fun {f p} hf hp => ?_, fun {f g q} hf hg hq h1 h2 => ?_,
    fun {f g} hf hg hne hh h => hne ?_⟩, rfl, rfl, fun x' hc' => ⟨fun hf => at_col hn hc' hf, (fol_iff hn hc').symm, lead_side hn ho hc'⟩⟩
  · by_cases h5 : i₁ = third k₁
    · rw [h5, ← h] at hd₁; exact lt_irrefl _ hd₁
    · have := h4 k₁ i₁ hi₁.1 hi₁.2 hs₁ h5
      rw [← h] at this; exact lt_asymm this hd₁
  · obtain ⟨f, f', ne, h1, h2, ⟨h4, h5⟩, -⟩ := SevenLastBadInside.others_of tm ho n8 (side_base (e := e) ho p) (third p)
    have hf : Fol e f := (fol_iff hn hc).2 (SevenLooseHalt.inner_of tm h4)
    rw [at_col hn hc hf, own_side hn ho (side_base ho p)] at h5
    exact ⟨f, hf, (ce h5.symm).trans (cl hp), h1⟩
  · by_cases h : u₁ = i
    · exact ⟨u₂, hu₂, fun h' => u12 (h.trans h'.symm)⟩
    · exact ⟨u₁, hu₁, h⟩
  · obtain ⟨k, hk, h⟩ := base_index (by omega) hβ
    have h' : colOf e (e.symm ⟨k, hk⟩) = β := by unfold colOf; rw [Equiv.apply_symm_apply]; exact h.symm
    have hb : Base n (colOf e (e.symm ⟨k, hk⟩)) := h' ▸ hβ
    exact ⟨_, hb, by rw [side_lead hn ho hb, h']⟩
  · rw [own_side hn ho (side_base ho p)]
    exact ⟨fun h => by rw [← ce h, cl hp], fun h => by rw [h, cs]⟩
  · have a1 : side e f = side e q := by rw [← cs, h1]
    have a2 : side e g ≠ side e f := fun h => h2 ((ce (h.trans a1)).trans (cl hq))
    rw [← a1]; exact side_lt ho a2
  · exact dist_inj hn ho (side_base (e := e) ho f) h

end team

section rooted

open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastFalls (Views)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyPlaces (C1 side side_base own_side lead_side side_lt)
open SevenLastManyStates (side_of last_of_rest statesEpochs)
open SevenLastManyLeader (reads_one)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (colOf Fol fol_iff at_col offs_base ne_zero)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β A : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q : Fin w.1.n} {s₀ s t T N J : ℕ} {H X : ℝ} {a : Fin w.1.m}

/-- **The state has the invariant**, for a team `C`, if some follower of the colour that `g` reads is not the nearest one of its half. -/
theorem State.inv (S : State r α c g A t) (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2)
    (hO : ∀ u ≤ T, ¬ Over r α c u) (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = w.1.col g)
    (mid : ∃ β k i, Base w.1.n β ∧ (Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = w.1.col g) ∧ (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = w.1.col g) ∧
      |(plc r α c t i).1 - β| < |(plc r α c t k).1 - β|) : ∃ C : Crew w.1.col, Op C r α c e b b' l l' T ∧ Inv C A r α c t := by
  have hc := D.cells t
  have ho := D.even
  have hn := D.n5
  have tm : Team (plc r α c t) w.1.col e := SevenLoosePending.team_le D fun β p hp => by rw [(home₂ β p hp).1, offs_base (ne_zero hn ho hp.1)]
  obtain ⟨i₀, j₀, ij, ⟨hi₀, ci⟩, hj₀, cj⟩ := S.two
  have mem : ∀ a ∈ palette w.1.col, a = w.1.col i₀ ∨ a = w.1.col g := fun a ha => by
    have h1 : ({w.1.col i₀, w.1.col g} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact mem_palette _ _
      · rw [Finset.mem_singleton.1 hd]; exact mem_palette _ _
    rw [← Finset.eq_of_subset_of_card_le h1 (by rw [card, Finset.card_pair ci])] at ha
    simpa using ha
  have rm : rk (palette w.1.col) (w.1.col i₀) = 1 := by
    obtain ⟨-, h | h⟩ := SevenLastBadInside.ranks (g := g) (Ne.symm ci) (fun j => mem _ (mem_palette _ _)) (mem_palette w.1.col i₀)
    · exact h.1
    · rw [S.rank] at h; exact absurd h.2 (by norm_num)
  have fo := fun {j} (hj : Inner w.1.n (plc r α c t j).1) => (fol_iff hn hc).2 hj
  have osd : ∀ {β j}, Base w.1.n β → Inner w.1.n (plc r α c t j).1 → Own β (plc r α c t j).1 → β = side e j := fun hβ hj h => by
    rw [at_col hn hc (fo hj), own_side hn ho hβ] at h; exact h
  obtain ⟨C, cm, cla, hon⟩ := crew_ex n8 ho tm hc card rm S.rank mem (fun j hj => hld _ _ ((lead_side hn ho hc).2 ⟨hj, rfl⟩)) (fun j => by
      have hb := side_base (e := e) ho j
      obtain ⟨p, hp⟩ : ∃ p, Leads (plc r α c t) (side e j) p := tm.lead_ex hb
      obtain ⟨k, h1, h2, h3⟩ := S.some _ p hp
      exact ⟨k, ⟨fo h1, h3⟩, (osd hb h1 h2).symm⟩) (by
      obtain ⟨β, k, i, hβ, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := mid
      have e1 := osd hβ h1 h2
      have e2 := osd hβ h4 h5
      rw [at_col hn hc (fo h1), at_col hn hc (fo h4), e1] at h7
      exact ⟨k, i, ⟨fo h1, h3⟩, ⟨fo h4, h6⟩, e2.symm.trans e1, h7⟩)
    ⟨i₀, j₀, ij, ⟨fo hi₀, rfl⟩, fo hj₀, (mem _ (mem_palette _ _)).resolve_right cj⟩
  have O : Op C r α c e b b' l l' T := ⟨⟨D, hF, hO⟩, fun t => hon _ (D.cells t)⟩
  refine ⟨C, O, ?_⟩
  have hx := O.on t
  have x0 : ∀ p, C.Ld p → ox C r α c t p = 0 ∧ oy C r α c t p = 0 := fun p hp => by
    obtain ⟨h1, h2⟩ := home₂ _ _ (O.lds t hp)
    unfold ox oy; rw [h1, h2]; exact ⟨offs_base (C.bs_ne p), offs_base (C.bs_ne p)⟩
  have hK := fun k (hk : C.Kd k) => S.la k (hx.inner.2 hk.1) (hk.2.trans cla)
  have hP := fun j (hj : C.Pd j) => S.mu j (hx.inner.2 hj.1) (by rw [hj.2, cm]; exact ci)
  have own : ∀ {j}, C.Fo j → Own (C.bs j) (plc r α c t j).1 := fun {j} hj => by
    rw [← C.bs_chief j]; exact (hx.own_iff hj (C.chief_ld j)).2 rfl
  have hR : ∀ k, C.Kd k → k ≠ C.third k → (plc r α c t k).2 = A - 5 / 2 := fun k hk hne => by
    have k3 := C.third_kd k
    have h1 := own k3.1
    rw [← C.bs_chief, C.third_chief, C.bs_chief] at h1
    exact S.far _ k _ (C.bs_base k) (hx.inner.2 hk.1) (hx.inner.2 k3.1) (own hk.1) h1 (hk.2.trans cla) (k3.2.trans cla) (hx.third_lt hk hne)
  refine ⟨⟨fun j hj => ?_, fun k hk => (hK k hk).2, hR⟩, fun j hj => ?_, fun j hj _ => (hP j hj).2.1, fun j hj h => ?_, fun k hk => ?_, fun k hk h => ?_, fun p hp => ?_, fun p hp h => ?_, fun p hp h1 h2 => ?_, fun f hf h1 h2 => ?_⟩
  · rw [(hP j hj).1]; constructor <;> linarith
  · obtain ⟨-, h1, h2⟩ := hP j hj; constructor <;> linarith
  · rw [(hP j hj).1] at h; linarith
  · obtain ⟨h1, h2⟩ := hK k hk; rw [h1]; exact h2
  · rw [(hK k hk).1]; exact hR k hk h
  · refine ⟨(x0 p hp).1.ge, ?_, (S.keep _ _ (O.lds t hp)).1, (S.lead _ _ (O.lds t hp)).1⟩
    rw [(x0 p hp).1, (x0 p hp).2]; exact min_le_right _ _
  · rcases (S.lead _ _ (O.lds t hp)).2 with h1 | h1 | ⟨k, h1, h2, h3, h4, h5⟩
    · exact .inl h1
    · exact .inr (.inl ⟨h1, (S.keep _ _ (O.lds t hp)).2 h1⟩)
    · exfalso
      have hk : C.Kd k := ⟨hx.inner.1 h1, h3.trans cla.symm⟩
      have e1 := (hx.own_iff hk.1 hp).1 h2
      by_cases h6 : k = C.third k
      · have h7 : C.third k = C.third p := C.third_eq (e1.symm.trans (C.chief_of hp).symm)
        rw [← h7, ← h6, h4] at h; linarith
      · have h7 := hx.third_lt hk h6
        have k3 := C.third_kd k
        have h8 := h5 _ (hx.inner.2 k3.1) (k3.2.trans cla)
        rw [e1, C.bs_chief] at h8
        exact absurd h7 (not_lt.2 h8)
  · rw [(hK _ (C.third_kd p)).1] at h2; exact absurd h2 h1
  · exfalso
    rcases C.fo_or hf with h | h
    · rw [(hP f h).1] at h1; linarith
    · rw [(hK f h).1, h1] at h2; exact lt_irrefl _ h2

/-- In the state with C1 at least three followers are pending. -/
theorem State.three (S : State r α c g X t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (one : ∀ β k i, Base w.1.n β → (Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = w.1.col g) → (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = w.1.col g) → k = i) (f f' : Fin w.1.n) :
    ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i := by
  have hn := D.n5
  have tm : Team (plc r α c t) w.1.col e := SevenLoosePending.team_le D fun β p hp => by rw [home β p hp, offs_base (ne_zero hn D.even hp.1)]
  have key : ∀ β p, Leads (plc r α c t) β p → ∃ u v, u ≠ v ∧ (Inner w.1.n (plc r α c t u).1 ∧ Own β (plc r α c t u).1 ∧ tgt r α c t u ≠ plc r α c t u) ∧ Inner w.1.n (plc r α c t v).1 ∧ Own β (plc r α c t v).1 ∧ tgt r α c t v ≠ plc r α c t v :=
    fun β p hp => by
      obtain ⟨k, h1, h2, h3⟩ := S.some β p hp
      obtain ⟨u, v, uv, uk, vk, ⟨h4, h5⟩, h6, h7⟩ := SevenLastBadInside.others_of tm D.even n8 hp.1 k
      have pd : ∀ {u}, u ≠ k → Foll w.1.n (plc r α c t u).1 → Own β (plc r α c t u).1 → Inner w.1.n (plc r α c t u).1 ∧ Own β (plc r α c t u).1 ∧ tgt r α c t u ≠ plc r α c t u := fun {u} a1 a2 a3 => by
        have a4 := SevenLooseHalt.inner_of tm a2
        refine ⟨a4, a3, fun a5 => ?_⟩
        obtain ⟨a6, a7, a8⟩ := S.mu u a4 fun a6 => a1 (one β u k hp.1 ⟨a4, a3, a6⟩ ⟨h1, h2, h3⟩)
        rw [a5] at a7 a8; linarith
      exact ⟨u, v, uv, pd uk h4 h5, pd vk h6 h7⟩
  obtain ⟨u, v, uv, ⟨u1, u2, u3⟩, v1, v2, v3⟩ := key _ _ (D.lead t)
  obtain ⟨u', v', uv', ⟨u1', u2', u3'⟩, v1', v2', v3'⟩ := key _ _ (D.lead' t)
  have ne : ∀ {i j}, Inner w.1.n (plc r α c t i).1 → Own b (plc r α c t i).1 → Own b' (plc r α c t j).1 → i ≠ j := fun h1 h2 h3 h4 => by
    subst h4; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol h1.foll) h2 h3)
  by_contra hno
  have all : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → i = f ∨ i = f' := fun i h1 h2 => by
    by_contra h
    exact hno ⟨i, fun h3 => h (.inl h3), fun h3 => h (.inr h3), h1, h2⟩
  have n1 := ne (j := u') u1 u2 u2'
  have n2 := ne (j := u') v1 v2 u2'
  rcases all u u1 u3 with h1 | h1 <;> rcases all v v1 v3 with h2 | h2 <;> rcases all u' u1' u3' with h3 | h3 <;> first
    | exact uv (h1.trans h2.symm)
    | exact n1 (h1.trans h3.symm)
    | exact n2 (h2.trans h3.symm)

/-- **If no leader has the colour of `g`, `g` is not called**: it is on its row for the view with its true colour, and there is nobody to call. -/
theorem no_call (tm : Team (plc r α c t) w.1.col e) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g)
    (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (no : ∀ β p, Leads (plc r α c t) β p → w.1.col p ≠ w.1.col g) : False := by
  obtain ⟨-, -, hT⟩ := D.look call.2.1
  rcases SevenLastDown.look_why tm D.even call.1.foll hT home with h | ⟨a', X', V', κ, s, -, -, hz, hw⟩
  · exact call.2.2 h
  obtain ⟨rfl, rfl⟩ := reads_one tm D.even n8 V' V
  have o0 : (plc r α c t g).2 - row X' (rk (palette w.1.col) (w.1.col g)) = 0 := by
    by_contra h
    obtain ⟨β, p, hp, hpc, -⟩ := V.own.2 h
    exact no β p hp hpc
  have s0 : s = 0 := by
    rcases hw with ⟨-, ⟨β, p, hp, hpc, -⟩, -⟩ | ⟨-, β, p, hp, hpc, -⟩ | ⟨h, -⟩
    · exact (no β p hp hpc).elim
    · exact (no β p hp hpc).elim
    · exact h
  have hcy : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
  refine call.2.2 (Prod.ext ((Settle.inner_at D.n5 hcy (Settle.same_inner D.n5 (D.cells t) hcy call.1)).trans (Settle.inner_at D.n5 (D.cells t) call.1).symm) ?_)
  rw [hz, s0]; linear_combination (-κ) * o0

/-- **What is left at the first last step `t` after `s`**, two colours: (A) no follower is called at `t` with all leaders on their base columns; (B) some leader has its target off its base column; or (C2) with the true
colour, and then the two leaders have different colours. -/
def TrueLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧
    ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ SevenLastManyTrue.Home r α c t) ∨ (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
      ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g (w.1.col g) X ∧
        ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ (∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) ∧
          (∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col g) ∧ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p ≠ w.1.col g))

theorem endEpochs_le (J N S : ℕ) : endEpochs J N ≤ SevenLastManyAfter.afterEpochs J N S := by
  unfold endEpochs SevenLastManyAfter.afterEpochs
  generalize SevenLastAloneAfter.darkEpochs J N = x₁
  generalize SevenLastManyAfter.goneEpochs J N = x₂
  omega

/-- **C2 with the true colour ends the start in time if both leaders have the colour that `g` reads**, at the first last step `t` after a rest at `s₀`: every even `n ≥ 8`, two colours, any number of pending followers of
any colour. -/
theorem over_of_true (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (nt : ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = w.1.col g)
    (hE : r.EpochsBetween (SevenLastManyAfter.afterEpochs J N (SevenStartEnds.size δ w.1) + (N + 2 + 1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have hO : ∀ u ≤ T, ¬ Over r α c u := fun u h1 h2 => hno ⟨u, h1, h2⟩
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have tT := epochs_le hE
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by omega)
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE' st still JK first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN hE' st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  have still' : ∀ i, Inner w.1.n (plc r α c s₀ i).1 → tgt r α c s₀ i = plc r α c s₀ i := fun i _ => by rw [still]
  have S := state_of_run O n8 card tT st S₁ S' (fun v h1 h2 => (JK v h1 h2).1) still home sink call rfl V nt (fun β p f k hp hf old hk kf k0 => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SevenLastManyTrue.lead_apart O.symm st tT still' (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first V hf old hk kf k0
    · exact SevenLastManyTrue.lead_apart O st tT still' JK first V hf old hk kf k0) hld
  have non : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col g → k ∉ offRows r α c X t := fun k hk hc h => by
    obtain ⟨h1, h2, h3⟩ := S.la k hk hc
    have h4 := (mem_off.1 h).2
    have h5 : rowOf w.1.col X k = X - 5 / 2 := by unfold rowOf row; rw [hc, S.rank]; push_cast; ring
    rw [h1, h5] at h4
    exact absurd h4 (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
  by_cases mid : ∃ β k i, Base w.1.n β ∧ (Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = w.1.col g) ∧ (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = w.1.col g) ∧
      |(plc r α c t i).1 - β| < |(plc r α c t k).1 - β|
  · obtain ⟨C, O', I⟩ := S.inv D hF n8 card hO home hld mid
    exact I.ends O' hH hN hJ (epochs_fewer hE ((endEpochs_le J N (SevenStartEnds.size δ w.1)).trans (by omega)))
  · -- one follower of this colour in each half: this is case C1
    have tm : Team (plc r α c t) w.1.col e := SevenLoosePending.team_le D ((JK t st le_rfl).1.all D)
    have one : ∀ β k i, Base w.1.n β → (Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = w.1.col g) → (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = w.1.col g) → k = i := fun β k i hβ h1 h2 =>
      SevenLastManyLeader.closest_one tm D.even hβ h1.1.foll h2.1.foll (not_lt.1 fun h => mid ⟨β, k, i, hβ, h1, h2, h⟩) (not_lt.1 fun h => mid ⟨β, i, k, hβ, h2, h1, h⟩)
    have hnt : ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col g := fun k h1 h2 => by_contra fun h3 => nt ⟨k, g, ⟨h1, h2⟩, ⟨non g call.1 rfl, call.1⟩, h3⟩
    have c1 : C1 r α c X t := by
      rintro ⟨k, j, h1, h2, -, h3, -⟩
      have hk := hnt k h1 h2
      obtain ⟨β, p, hp, hpo⟩ : ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t k).1 := by
        by_cases h : Own b (plc r α c t k).1
        · exact ⟨b, l, D.lead t, h⟩
        · exact ⟨b', l', D.lead' t, by_contra fun h' => D.ne (not_own_one (D.lead t).1 (D.lead' t).1 h h')⟩
      refine h3 ⟨β, p, hp, (hld _ _ hp).trans hk.symm, fun i h4 h5 h6 => ?_⟩
      have h5 := SevenLooseHalt.inner_of tm h5
      by_cases h7 : Own β (plc r α c t i).1
      · rw [one β k i hp.1 ⟨h2, hpo, hk⟩ ⟨h5, h7, h6.trans hk⟩]
      · obtain ⟨γ, q, hq, hqo⟩ : ∃ γ q, Leads (plc r α c t) γ q ∧ γ ≠ β := by
          rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact ⟨b', l', D.lead' t, D.ne.symm⟩
          · exact ⟨b, l, D.lead t, D.ne⟩
        have h8 : Own γ (plc r α c t i).1 := by_contra fun h' => hqo (not_own_one hq.1 hp.1 h' h7)
        refine not_lt.1 fun h9 => ?_
        exact absurd (SevenLastHomeInside.closer tm D.even hq.1 hp.1 hqo ⟨h5, h8⟩ ⟨h2, hpo⟩ h9.le) id
    have L := last_of_rest O n8 hH hN card st still JK first home call ⟨_, V⟩ (S.three D n8 (fun β p h => (home β p h).1) one) c1
      (fun i hi old β p hp h => old (S.la i hi (h.trans (hld β p hp))).1) hE'
    exact hno (SevenLastManyPlaces.over_of_places D n8 hF hH hN hJ card L (epochs_fewer hE (by omega)))

/-- **From a rest, every even `n ≥ 8`, two colours: the start is over in time, or `TrueLeft`.**  So C2 with the true colour is left only for two leaders of different colours. -/
theorem over_or_left_hues (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : (∃ u ≤ T, Over r α c u) ∨ TrueLeft r α c s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8 hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  have close := fun t g X S => SevenLastManyPlaces.over_of_places (t := t) (T := T) (g := g) (A := X) D n8 hF hH hN hJ card S
  have true' := fun t g X h1 h2 h3 h4 h5 h6 h7 h8 => over_of_true (s₀ := s₀) (t := t) (T := T) (g := g) (X := X) D n8 hF hH hN hJ card h1 still h2 h3 h4 h5 h6 h7 h8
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
  · exact .inr (.inl h)
  have hE₃ := epochs_earlier tT hE₂
  have hE₄ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE₃ (by omega)
  have JK' := fun v h5 h6 => JK v (s1.trans h5) h6
  have first' := fun v h5 h6 => first v (s1.trans h5) h6
  rcases h with ⟨c1, three, -⟩ | ⟨rfl, nt, c2⟩
  · exfalso
    have S := last_of_rest O n8 hH hN card t0 still JK' first' home call ⟨a, V⟩ three c1 (SevenLastManyLeader.no_leader_rest O n8 hH hN card t0 still JK' first' home call V c1 Q hE₄) hE₄
    exact hO (close t g X S (epochs_fewer hE₃ (by omega)))
  · refine .inr (.inr ⟨home, g, X, call, V, nt, c2, ?_, ?_⟩)
    · by_contra hno
      exact no_call (SevenLoosePending.team_le D ((JK' t t0 le_rfl).1.all D)) D n8 (fun β p h => (home β p h).1) call V fun β p hp h => hno ⟨β, p, hp, h⟩
    · by_contra hno
      exact hO (true' t g X t0 JK' first' home call V nt (fun β p hp => by_contra fun h => hno ⟨β, p, hp, h⟩) hE₃)
/-- **From the start of a run** in a frame with no leader outside, every even `n ≥ 8`, two colours: the start is over in time, or `TrueLeft`. -/
theorem start_left_hues (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) : (∃ u ≤ T, Over r α c u) ∨ TrueLeft r α c 0 T := by
  have left := over_or_left_hues D n8 hF hH hN hJ card (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end rooted

end SevenLastTrueLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
