module

public import MobilityMatters.Survey.Separation.Async.SevenLastPending
public import MobilityMatters.Survey.Separation.Async.SevenOwnRank

@[expose] public section

/-!
# Even teams, a last step with one follower pending: how the follower was called

Hub task 7698, after 7661 (`SevenLastPending.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: none
of the four cases A to D of `SevenLastPending.over_or_left` is closed in full.  Case D gets smaller.**

In case D a follower `g` is called at the first last step `t`, all leaders are on their base columns with their targets, and all followers beside `f` rest.  `g` reads the level `X` and takes the
colour `a` for its own; all followers beside `f` and `g` have the colour `a`, and `R` is the row of `a` under `X`.  `SevenLastPending.Crosses` says that the way of `f` comes to `R` up to `1/4`, **or**
to the row of `f` under `R`.

## Results

1. **The way of `f` does not come down to its row under `R`** (`not_low`), if the colours of the leaders are `Present`, the ranks of `a` and `f`, and those of `g` and `f`, add up to more than the
   number of colours, and `f` has no old target at the start `s`, or looks between `s` and `t`.
2. **If `g` reads its true colour** (`true_narrow`), these conditions on ranks and colours hold by themselves: there are two colours (`true_ranks`).  Then **the case that `f` has a higher rank than `a` does not
   occur**.  In the other case `f` has rank 1 and all other followers have rank 2, and the target of `f` is strictly between its row under `R` and `R + 1/4`.
3. **From `LooseOrder` with no old target of a follower** (`over_or_left_of_still`), for example from a rest with no leader outside: the start is over, or one of the cases A to D holds, with
   the two facts above in case D.

## Why

* Go back to the last *Look* of `f` before `t`, at a time `s₀`.  It was no last step, so the leader of the half of `f` called `f`: this leader was strictly under a level `X₀`, and all other followers
  of the half were at `X₀` or on their rows under it.  If the target of `f` is so low, `X₀` is low too, by the condition on the ranks, and no follower of the half is low enough to send the leader up.  So
  the leader does not rise above `X₀`, and at `t`, back on its base column, it rests strictly under some follower `k` beside `f` and `g` (`lead_low`).
* `g` moves at `t` with all leaders on their base columns, so it has a sound view of a service or of a final phase (`gate_home`).  In such a view a leader strictly under `k` is under all followers
  beside `f` and `g` (`under_all`).  This is `UnderLeader`, which `Crosses` excludes.

## Status

`D : Duo` is an admitted run of an even team with its two leaders; `O : Opn` is `D` with a frame and no `Over` up to `T`.  *Case D* is: `hc` (`g` is called at `t`), `home` (all leaders on their base
columns), `hf`, `hfg` (`f` is a follower other than `g`), `V : Views` (what `g` reads), `C : Crosses`.  *Order* is `JK` (`Indoors` and `LooseOrder` at all times from `s` to `t`) and `first` (no last step from `s`
to `t`, `t` not counted).  *From* is `from_s`: `f` has no old target at `s`, or it looks from `s` on before `t`.  *Ranks* is `k1`, `k2`: `κ < rk a + rk f` and `κ < rk g + rk f`, for `κ` colours.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_left_of_still`** | `D`, `8 ≤ n`, `hF : IsFrame`, `hH : Low`, `hN`, `hJ` (lower bounds for `N`, `J`), `K : LooseOrder` at `s`, `still` (no follower has an old target at `s`), `hE` (`leftEpochs` epochs up to `T`): over, or one of four cases | PROVED here, over time |
| **`not_low`**, `not_low_half` | `O`, `8 ≤ n`, `t ≤ T`, `s ≤ t`, Order, Case D, `hP : Present`, Ranks, From; for the second `f` is in the half of `l'` | PROVED here, over time |
| **`true_narrow`** | `O`, `8 ≤ n`, `t ≤ T`, `s ≤ t`, Order, Case D, `hag` (`a` is the colour of `g`), From | PROVED here, over time |
| `true_ranks` | `D`, a team at `t`, `hag`, `C : Crosses` | PROVED here, one state |
| `lead_low` | `O`, `8 ≤ n`, `s₀ < t ≤ T`; from `s₀` to `t`: `Indoors`, `AllSink`, `HalfKept` for `l'`; `nl` (no last step at `s₀`), `hl`, `quiet` (`f` looks at `s₀` and not again before `t`), `home` (`l'` on its base column at `t`), `V`, `one` (the followers beside `f`, `g` have the colour `a`), `hf`, `hfg`, `hg`, Ranks, `low` (the target of `f` is at most its row under `R`) | PROVED here, over time |
| `tgt_quiet`, `sinks` | `D`; no *Look* of `f`; `AllSink` in the whole time, `i` a follower | PROVED here, over time |
| `under_all` | a team, even, `8 ≤ n`, all leaders on their base columns, `Crowd`, `V`, a sound view of `g` (`hV`, `hP`, `hX`), `one`, `hp` (`p` is a leader), `hk`, `kf`, `kg`, `low` (`p` is strictly under the follower `k`) | PROVED here, one view |
| `gate_home` | a team, all leaders on their base columns, a follower whose *Look* gives a new target | PROVED here, one view |
| `free_both`, `half_other` | a team, even; `Crowd`; `8 ≤ n` | PROVED here, one state |
| `present_symm`, `crosses_symm` | the two leaders change places | PROVED here |
| Cases A, B, C of `SevenLastPending.over_or_left` | | OPEN, not treated here |
| Case D | | OPEN, less the part above |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **A, B, C** as in `SevenLastPending.lean`: a last step of the second kind only; a leader with an old target off its base column; two or more followers with old targets.
* **D, true colour.**  Two colours, `f` alone of rank 1 among the followers, and its target above its row under `R` and at most at `R + 1/4`: the way of `f` may end near `R`, or pass it.  What is missing is a reason
  why both leaders are not at `R` when `f` is there.
* **D, foreign colour.**  The way of `f` comes to `R` up to `1/4`; it also may come to the row of `f` under `R`, if the colours of the leaders are not `Present` or one of the two conditions
  on the ranks fails.  This includes the case that all followers rest and only a leader has an old target, on its base column.
* **D from a state `LooseOrder` in which `f` has an old target already**, and does not look before the last step: only `SevenLastPending.over_or_left` holds.  This does not occur from a rest.
* `n = 6` (hub task 7655); odd teams; a start with a leader outside; the correctness of the whole program and the headline row.

No run that is never over is excluded in these cases, and none is given.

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

namespace SevenLastCross

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo Turn)
open SevenRowGroups (ne_zero offs_base Shows)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink HalfKept)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLooseHalt (inner_of)
open SevenLastFalls (Views gap_eq)
open SevenLastPending (Crosses Present UnderLeader)
open SevenSeenService (halfOf mem_half below)
open SevenLooseHalves (Nearest FitAt KeptAt Lie)

/-! ## What the reading of a follower says about the leaders -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {M : Finset (Fin n)} {S : GridView m} {b X Y ρ : ℝ} {p f g i k : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **A follower that moves while the leaders are on their base columns has a sound view.** -/
theorem gate_home (h : Team x col e) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) (hz : z ≠ x i) :
    ∃ S Y, Shows col x i (x i).2 S ∧ (∀ q ∈ S, q.2 ∈ palette col) ∧ (InService n (palette col) S Y ∨ InFinal n (palette col) S Y) := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, rfl, -⟩ := hT
  by_cases hG : Gate n (palette col) Q (x i).1
  · obtain ⟨S, hV, ⟨-, Y, hX⟩, hP⟩ := SevenPoor.gate_shows hQ hG
    exact ⟨S, Y, hV, hP, hX⟩
  exfalso
  rcases SevenCalls.closed_rule hG hQ hs (inner_of h hi) with rfl | ⟨H, hW, -⟩
  · exact hz (SevenSpan.way_self (x i) β)
  · obtain ⟨b₀, hb₀⟩ := Team.base_ex n
    obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
    have := (hW.1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this

/-- Of three followers outside `M` one is, for each base, not the closest one outside `M`. -/
theorem free_both (C : SevenLastPending.Crowd M x) (h : Team x col e) (ho : ¬ Odd n) :
    ∃ k, k ∉ M ∧ Foll n (x k).1 ∧ ∀ β, Base n β → ∃ j, j ∉ M ∧ Foll n (x j).1 ∧ |(x j).1 - β| < |(x k).1 - β| := by
  by_contra hno
  push Not at hno
  obtain ⟨p, q, s, ⟨p1, p4⟩, ⟨q1, q4⟩, ⟨s1, s4⟩, q2, s2, s3⟩ := C
  replace p4 := p4.foll
  replace q4 := q4.foll
  replace s4 := s4.foll
  obtain ⟨β₁, b1, d1⟩ := hno p p1 p4
  obtain ⟨β₂, b2, d2⟩ := hno q q1 q4
  obtain ⟨β₃, b3, d3⟩ := hno s s1 s4
  have : β₁ = β₂ ∨ β₁ = β₃ ∨ β₂ = β₃ := by
    rcases (base_even ho).1 b1 with h1 | h1 <;> rcases (base_even ho).1 b2 with h2 | h2 <;> rcases (base_even ho).1 b3 with h3 | h3 <;> first
      | exact .inl (h1.trans h2.symm)
      | exact .inr (.inl (h1.trans h3.symm))
      | exact .inr (.inr (h2.trans h3.symm))
  rcases this with rfl | rfl | rfl
  · exact q2 (SevenHaltSix.only_one h ho b1 q4 p4 (d2 p p1 p4) (d1 q q1 q4))
  · exact s2 (SevenHaltSix.only_one h ho b1 s4 p4 (d3 p p1 p4) (d1 s s1 s4))
  · exact s3 (SevenHaltSix.only_one h ho b2 s4 q4 (d3 q q1 q4) (d2 s s1 s4))

/-- In each half of at least eight robots there is a follower other than `f` and `g`. -/
theorem half_other (h : Team x col e) (ho : ¬ Odd n) (hn : 8 ≤ n) (hb : Base n b) (f g : Fin n) : ∃ k ∈ halfOf x b, k ≠ f ∧ k ≠ g := by
  by_contra hno
  push Not at hno
  have h1 : halfOf x b ⊆ {f, g} := fun k hk => by
    by_cases hf : k = f
    · simp [hf]
    · simp [hno k hk hf]
  have := (SevenLateSignals.half_three h ho hn hb).trans ((Finset.card_le_card h1).trans Finset.card_le_two)
  omega

/-- **A leader strictly under one follower `k` of its half is under all of them.**  `g` moves while the leaders are on their base columns, and reads the level `X` with the colour `a` for its own; the
followers beside `f` and `g` have the colour `a`, and `k` is one of them.  `S` is the sound view of `g`. -/
theorem under_all (h : Team x col e) (ho : ¬ Odd n) (hn : 8 ≤ n) (home : ∀ b l, Leads x b l → (x l).1 = b) (C : SevenLastPending.Crowd {f, g} x) (V : Views col x g a X)
    (hV : Shows col x g (x g).2 S) (hP : ∀ q ∈ S, q.2 ∈ palette col) (hX : InService n (palette col) S Y ∨ InFinal n (palette col) S Y)
    (one : ∀ i, i ≠ f → i ≠ g → Foll n (x i).1 → col i = a) (hp : Leads x b p) (hk : Foll n (x k).1) (kf : k ≠ f) (kg : k ≠ g)
    (low : (x p).2 < (x k).2) : ∀ i, i ≠ f → i ≠ g → Foll n (x i).1 → (x p).2 < (x i).2 := by
  obtain ⟨R, hR⟩ : ∃ R, R = row X (rk (palette col) a) := ⟨_, rfl⟩
  have ra : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
  have eR : R = X - rk (palette col) a - 1 / 2 := by rw [hR]; unfold row; ring
  have nM : ∀ {j}, j ∉ ({f, g} : Finset (Fin n)) ↔ j ≠ f ∧ j ≠ g := fun {j} => by simp [not_or]
  have gapR : ∀ i, i ≠ f → i ≠ g → Foll n (x i).1 → gap col x X i = (x i).2 - R := fun i h1 h2 h3 => by
    rw [gap_eq, one i h1 h2 h3, eR]; ring
  have near : ∀ i, i ≠ f → i ≠ g → Foll n (x i).1 → |(x i).2 - R| ≤ 1 / 4 := fun i h1 h2 h3 => by
    rw [← gapR i h1 h2 h3]; exact (V.others i h2 h3).1
  -- `k` is not above `R`: it would call the other leader, and the other half has a closer follower
  have kR : (x k).2 ≤ R := by
    by_contra hc
    have h1 : 0 < gap col x X k := by rw [gapR k kf kg hk]; linarith
    obtain ⟨β, p', hp', -, ht, hcl, -⟩ := (V.others k kg hk).2 h1.ne'
    rcases ht with ⟨h2, -⟩ | ⟨-, h2⟩
    · linarith
    obtain ⟨j, hj, jf, jg⟩ := half_other h ho hn hp'.1 f g
    obtain ⟨j1, j2⟩ := mem_half.1 hj
    exact absurd (hcl j jg j1 ((one j jf jg j1).trans (one k kf kg hk).symm)) (not_le.2 (SevenOwnRank.own_closer h ho hp'.1 j1 hk j2 h2))
  have kn := abs_le.1 (near k kf kg hk)
  obtain ⟨v, hv⟩ : ∃ v, v = (x g).2 := ⟨_, rfl⟩
  rw [← hv] at hV
  have offS : ∀ i c, off (palette col) Y (((x i).1, (x i).2 - v), c) = (x i).2 - (Y + v) + rk (palette col) c + 1 / 2 := fun i c => by unfold off row; ring
  -- the entry of a follower beside `g`
  have ent : ∀ i, i ≠ g → Foll n (x i).1 → (((x i).1, (x i).2 - v), col i) ∈ S := fun i h1 h2 => by
    obtain ⟨c, hc, hcc⟩ := hV.all i
    rwa [hcc (inner_of h h2) h1] at hc
  obtain ⟨cp, hcp, -⟩ := hV.all p
  have pb := home b p hp
  rcases hX with hX | hX
  · -- a service: the leader is at the level
    exfalso
    have hpY : (x p).2 = Y + v := by
      rcases hX.2.2 b hp.1 _ hcp hp.2 with h1 | ⟨q, hq, hqf, hqo, ⟨s, -, -, e1, e2⟩, -⟩
      · have := congrArg Prod.snd h1
        simp only at this; linarith
      · obtain ⟨j, hj, -⟩ := hV.back q hq
        have hq1 : q.1.1 = (x j).1 := by rw [hj]
        have h2 := SevenMixed.sig_off (Ξ := Y) hp.1 (h.onCol (by rw [← hq1]; exact hqf)) (by rw [← hq1]; exact hqo) (by rw [← hq1]; exact hqf) (rk_pos (hP q hq)) (rk_le (palette col) q.2)
        have e1 : (x p).1 - b = s * ((sigOf n (palette col) b Y q).1 - b) := e1
        have e2 : (x p).2 - v - Y = s * ((sigOf n (palette col) b Y q).2 - Y) := e2
        rw [pb, sub_self] at e1
        have h3 : (sigOf n (palette col) b Y q).1 ≠ b := by unfold sigOf; rw [hq1]; exact h2
        have s0 : s = 0 := (mul_eq_zero.1 e1.symm).resolve_right (sub_ne_zero.2 h3)
        rw [s0, zero_mul] at e2
        linarith
    rcases hX.2.1 _ (ent k kg hk) hk with (h1 | h1) | ⟨β, hβ, hog, ⟨-, h2⟩, -⟩
    · have h1 : (x k).2 - v = Y := h1
      linarith
    · have h1 : (x k).2 - v = row Y (rk (palette col) (col k)) := h1
      rw [one k kf kg hk] at h1
      unfold row at h1; linarith
    · have h2 : (x k).2 - v < Y := h2
      linarith
  -- a final view has the level `X`
  obtain ⟨j, hjM, hj, hcl⟩ := free_both C h ho
  obtain ⟨jf, jg⟩ := nM.1 hjM
  have j0 : (x j).2 = R := by
    by_contra hc
    obtain ⟨β, p', hp', -, -, hcl', -⟩ := (V.others j jg hj).2 (by rw [gapR j jf jg hj]; exact sub_ne_zero.2 hc)
    obtain ⟨j', h1, h2, h3⟩ := hcl β hp'.1
    obtain ⟨h4, h5⟩ := nM.1 h1
    exact absurd (hcl' j' h5 h2 ((one j' h4 h5 h2).trans (one j jf jg hj).symm)) (not_le.2 h3)
  have j1 : off (palette col) Y (((x j).1, (x j).2 - v), col j) = 0 := by
    by_contra hc
    obtain ⟨-, ⟨β, l, -, -, -, hβ, hclo, -⟩, -⟩ := (hX.1 _ (ent j jg hj) hj).2 hc
    obtain ⟨j', h1, h2, h3⟩ := hcl β hβ
    obtain ⟨h4, h5⟩ := nM.1 h1
    exact absurd (hclo _ (ent j' h5 h2) h2 ((one j' h4 h5 h2).trans (one j jf jg hj).symm)) (not_le.2 h3)
  have eY : Y + v = X := by rw [offS, one j jf jg hj, j0, eR] at j1; linarith
  have offX : ∀ i, i ≠ f → i ≠ g → Foll n (x i).1 → off (palette col) Y (((x i).1, (x i).2 - v), col i) = (x i).2 - R := fun i h1 h2 h3 => by
    rw [offS, one i h1 h2 h3, eY, eR]; ring
  have right : (∀ q ∈ S, Foll n q.1.1 → Right (palette col) Y q) → ∀ i, i ≠ f → i ≠ g → Foll n (x i).1 → (x i).2 = R := fun H i h1 h2 h3 => by
    have h4 : off (palette col) Y (((x i).1, (x i).2 - v), col i) = 0 := sub_eq_zero.2 (H _ (ent i h2 h3) h3)
    rw [offX i h1 h2 h3] at h4; linarith
  intro i h1 h2 h3
  have i0 := abs_le.1 (near i h1 h2 h3)
  rcases hX.2 b hp.1 _ hcp hp.2 with ⟨-, -, h4⟩ | h4 | ⟨-, h4, -, q, hq, hqf, hqc, -, hq4⟩ | ⟨h4, -⟩
  · -- on a row
    have h4 : (x p).2 - v = row Y (rk (palette col) cp) := h4
    unfold row at h4
    rcases Nat.lt_trichotomy (rk (palette col) cp) (rk (palette col) a) with hc | hc | hc
    · have : (rk (palette col) cp : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hc
      linarith
    · rw [hc] at h4; linarith
    · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) cp := by exact_mod_cast hc
      linarith
  · have := congrArg Prod.snd h4
    simp only at this; linarith
  · -- called by a complete caller
    have h4 : row Y (rk (palette col) cp) ≤ (x p).2 - v := h4
    by_cases hc : cp = a
    · rw [hc] at h4; unfold row at h4; linarith
    have q0 : off (palette col) Y q ≠ 0 := fun h => by rw [h, abs_zero] at hq4; norm_num at hq4
    have ex : ∀ i, i ≠ f → i ≠ g → Foll n (x i).1 → (x i).2 = R := fun i h1 h2 h3 => by
      by_contra hne
      have h5 := (hX.1 q hq hqf).2 q0
      have h6 := h5.1 _ (ent i h2 h3) h3 (by rw [offX i h1 h2 h3]; exact sub_ne_zero.2 hne)
      exact hc ((hqc.symm.trans h6.symm).trans (one i h1 h2 h3))
    rw [ex i h1 h2 h3]; linarith
  · rw [right h4 i h1 h2 h3]; linarith

end view

/-! ## From the call of a follower to a last step -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n} {a : Fin w.1.m}
  {s s₀ t T J N : ℕ}

/-- Without a *Look* of `f` its target stays. -/
theorem tgt_quiet (D : Duo r α c e b b' l l') {u t : ℕ} (ut : u ≤ t) (quiet : ∀ v, u ≤ v → v < t → ¬ r.Looks v f) : tgt r α c t f = tgt r α c u f := by
  induction t, ut using Nat.le_induction with
  | base => rfl
  | succ t ut ih =>
    rcases D.one t f with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
    · rw [h]; exact ih fun v h1 h2 => quiet v h1 (by omega)
    · exact absurd h (quiet t ut (by omega))

/-- While no target of a follower is above its place, the followers only go down. -/
theorem sinks (D : Duo r α c e b b' l l') {u t : ℕ} (ut : u ≤ t) (hS : ∀ v, u ≤ v → v ≤ t → AllSink r α c v) {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c t i).1) :
    (plc r α c t i).2 ≤ (plc r α c u i).2 := by
  induction t, ut using Nat.le_induction with
  | base => exact le_rfl
  | succ t ut ih =>
    have hi' := D.inner t hi
    exact ((hS t ut (by omega)).fall D hi').1.trans (ih (fun v h1 h2 => hS v h1 (by omega)) hi')

/-- **A follower of the half of `l'` called to its row under `R`, or lower, before the last step `t`, leaves its leader low.**  `f` looks at `s₀` and not again before `t`; from `s₀` to `t` the
state is as after `LooseOrder` (`J`, `hS`, `K`), and `s₀` is no last step.  At `t` all leaders are on their base columns, `g` reads the level `X` with the colour `a` for its own, and the followers
beside `f` and `g` have the colour `a`, with the row `R` under `X`.  The target of `f` is at most the row of `f` under `R`.  The ranks of `a` and `f`, and those of `g` and `f`, add up to more than
the number of colours.  Then the leader rests strictly under some other follower of its half. -/
theorem lead_low (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (st : s₀ < t) (tT : t ≤ T) (J : ∀ u, s₀ ≤ u → u ≤ t → Indoors r α c b b' l l' u)
    (hS : ∀ u, s₀ ≤ u → u ≤ t → AllSink r α c u) (K : ∀ u, s₀ ≤ u → u ≤ t → HalfKept r α c b' l' u) (nl : ¬ LastStep r α c s₀) (hl : r.Looks s₀ f)
    (quiet : ∀ u, s₀ < u → u < t → ¬ r.Looks u f) (home : (plc r α c t l').1 = b') (V : Views w.1.col (plc r α c t) g a X)
    (one : ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (hf : f ∈ halfOf (plc r α c t) b') (hfg : f ≠ g) (hg : Inner w.1.n (plc r α c t g).1)
    (k1 : (palette w.1.col).card < rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col f))
    (k2 : (palette w.1.col).card < rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col f))
    (low : (tgt r α c t f).2 ≤ rowOf w.1.col (row X (rk (palette w.1.col) a)) f) :
    ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own b' (plc r α c t k).1 ∧ k ≠ f ∧ k ≠ g ∧ (plc r α c t l').2 < (plc r α c t k).2 ∧ (tgt r α c t l').2 = (plc r α c t l').2 := by
  have D := O.duo
  have hn : 6 ≤ w.1.n := by omega
  have tm : ∀ u, s₀ ≤ u → u ≤ t → Team (plc r α c u) w.1.col e := fun u h1 h2 => team_le D ((J u h1 h2).all D)
  have tmt := tm t st.le le_rfl
  have half : ∀ u, s₀ ≤ u → u ≤ t → ∀ i, i ∈ halfOf (plc r α c u) b' ↔ i ∈ halfOf (plc r α c t) b' := fun u h1 h2 i => by
    rw [mem_half, mem_half]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 := inner_of (tm u h1 h2) h3
      exact ⟨(D.inner t h5).foll, by rw [D.column t h5]; exact h4⟩
    · rintro ⟨h3, h4⟩
      have h5 := inner_of tmt h3
      exact ⟨(D.inner u h5).foll, by rw [D.column u h5]; exact h4⟩
  have inn : ∀ {i}, i ∈ halfOf (plc r α c t) b' → Inner w.1.n (plc r α c t i).1 := fun hi => inner_of tmt (mem_half.1 hi).1
  have hfi := inn hf
  have r0 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have q1 : ((palette w.1.col).card : ℝ) + 1 ≤ rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col f) := by exact_mod_cast k1
  have q2 : ((palette w.1.col).card : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col f) := by exact_mod_cast k2
  -- the heights at `t`
  have f1 := abs_le.1 (V.others f hfg hfi.foll).1
  rw [gap_eq] at f1
  have g1 := abs_le.1 V.own.1
  have o1 : ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → |(plc r α c t i).2 - row X (rk (palette w.1.col) a)| ≤ 1 / 4 := fun i h1 h2 h3 => by
    have h4 := (V.others i h2 h3.foll).1
    rw [gap_eq, one i h1 h2 h3] at h4
    rwa [show (plc r α c t i).2 - row X (rk (palette w.1.col) a) = (plc r α c t i).2 + rk (palette w.1.col) a + 1 / 2 - X by unfold row; ring]
  have low' : (tgt r α c t f).2 ≤ X - rk (palette w.1.col) a - rk (palette w.1.col) (w.1.col f) - 1 := by
    refine low.trans (le_of_eq ?_); unfold rowOf row; ring
  have pend : (tgt r α c t f).2 < (plc r α c t f).2 := by linarith [f1.1]
  -- the call at `s₀`
  have hT : ∀ u, s₀ < u → u ≤ t → tgt r α c u f = tgt r α c t f := fun u h1 h2 => (tgt_quiet D h2 fun v h3 h4 => quiet v (by omega) h4).symm
  have dn : ∀ u, s₀ ≤ u → u ≤ t → ∀ {i}, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 ≤ (plc r α c u i).2 := fun u h1 h2 _ hi =>
    sinks D h2 (fun v h3 h4 => hS v (by omega) h4) hi
  have in₀ := (J s₀ le_rfl st.le).all D
  obtain ⟨X₀, k, kk, hs, hr, hle, hz⟩ : ∃ X₀ k, (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ (plc r α c s₀ l').2 < X₀ ∧
      (∀ i, i ∈ halfOf (plc r α c t) b' → i ≠ f → (plc r α c s₀ i).2 = X₀ ∨ (plc r α c s₀ i).2 = rowOf w.1.col X₀ i) ∧ (plc r α c s₀ f).2 ≤ X₀ ∧
        row X₀ k ≤ (tgt r α c t f).2 := by
    have hz₀ := hT (s₀ + 1) (by omega) st
    have hne : tgt r α c (s₀ + 1) f ≠ plc r α c s₀ f := fun h => by
      have := dn s₀ le_rfl st.le hfi
      rw [← h, hz₀] at this; linarith
    rcases SevenSeenService.foll_look (tm s₀ le_rfl st.le) (O.no_wait (by omega)) (SevenLooseOver.no_home in₀ D.even D.n5) (D.inner s₀ hfi).foll (D.look hl).2.2 with
      h | h | ⟨β, p, hp, hown, X₀, k, k1, k2, hs, hr, h1, h2, -⟩
    · exact absurd h hne
    · exact absurd (.inl ⟨f, ⟨D.inner s₀ hfi, hl, hne⟩, h⟩) nl
    · have hf₀ := (mem_half.1 ((half s₀ le_rfl st.le f).2 hf))
      obtain rfl : β = b' := own_unique hp.1 (D.lead' s₀).1 ((tm s₀ le_rfl st.le).onCol hf₀.1) hown hf₀.2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells s₀) hp (D.lead' s₀)
      refine ⟨X₀, k, ⟨k1, k2⟩, ?_, fun i hi hif => ?_, h1, by rw [← hz₀]; exact h2⟩
      · rw [hs]
        exact (SevenRowGroups.sig_point D.n5 D.even hp.1 ((tm s₀ le_rfl st.le).onCol hf₀.1) hown hf₀.1 k1 k2).2.1
      · obtain ⟨h3, h4⟩ := mem_half.1 ((half s₀ le_rfl st.le i).2 hi)
        exact hr i h3 h4 hif
  have kκ : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast kk.2
  have x0 : X₀ ≤ X - rk (palette w.1.col) a - rk (palette w.1.col) (w.1.col f) + (palette w.1.col).card - 1 / 2 := by unfold row at hz; linarith
  -- no follower of the half is low for the leader
  have high : ∀ u, s₀ < u → u ≤ t → (plc r α c u l').2 ≤ X₀ → ∀ ν, ν ∈ halfOf (plc r α c t) b' → ¬ (plc r α c u ν).2 + below w.1.col ν ≤ (plc r α c u l').2 + 1 / 3 := by
    intro u h1 h2 h3 ν hν hc
    have h4 := dn u h1.le h2 (inn hν)
    unfold below at hc
    by_cases h5 : ν = f
    · subst h5; linarith [f1.1]
    by_cases h6 : ν = g
    · subst h6
      have := g1.1
      unfold row at this; linarith
    · have h7 := (abs_le.1 (o1 ν h5 h6 (inn hν))).1
      rw [one ν h5 h6 (inn hν)] at hc
      unfold row at h7; linarith
  -- so only `f` has a target, and the leader does not go up
  have fit : ∀ u, s₀ < u → u ≤ t → (plc r α c u l').2 ≤ X₀ → ∃ d, Nearest (plc r α c u) w.1.col b' f d ∧ FitAt r α c b' l' u f d u ∧
      ∀ i ∈ halfOf (plc r α c t) b', i ≠ f → tgt r α c u i = plc r α c u i := by
    intro u h1 h2 h3
    obtain ⟨ν, d, hN, h4 | h4⟩ := K u h1.le h2
    · obtain ⟨h4, h5⟩ := h4
      have : f = ν := by_contra fun h => by
        have h6 := h5 f ((half u h1.le h2 f).2 hf) h
        have h7 := dn u h1.le h2 hfi
        rw [← h6, hT u h1 h2] at h7; linarith
      subst this
      exact ⟨d, hN, h4, fun i hi hif => h5 i ((half u h1.le h2 i).2 hi) hif⟩
    · exact absurd h4.1 (high u h1 h2 h3 ν ((half u h1.le h2 ν).1 hN.mem))
  have keep : ∀ u, s₀ < u → u ≤ t → (plc r α c u l').2 ≤ X₀ ∧ ∀ i ∈ halfOf (plc r α c t) b', i ≠ f → plc r α c u i = plc r α c s₀ i := by
    intro u h1
    induction u, h1 using Nat.le_induction with
    | base =>
      intro _
      rw [(D.look hl).2.1]
      exact ⟨hs.le, fun _ _ _ => rfl⟩
    | succ u h1 ih =>
      intro h2
      have h1 : s₀ < u := h1
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨d, -, F, rest⟩ := fit u h1 (by omega) i1
      constructor
      · rcases D.one u l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
        · have h3 : (tgt r α c u l').2 ≤ (plc r α c u l').2 := by
            rcases F.leg with h | h
            · exact absurd h.1 (high u h1 (by omega) i1 f hf)
            · exact h.1
          rw [e1]
          show (plc r α c u l').2 + β * ((tgt r α c u l').2 - (plc r α c u l').2) ≤ X₀
          nlinarith [mul_nonneg b0 (sub_nonneg.2 h3)]
        · rw [e2]; exact i1
      · intro i hi hif
        rw [← i2 i hi hif]
        rcases D.one u i with ⟨β, -, -, e1, -⟩ | ⟨-, -, e2, -⟩
        · rw [e1, rest i hi hif]
          exact Prod.ext (by show _ + β * (_ - _) = _; ring) (by show _ + β * (_ - _) = _; ring)
        · rw [e2]
  -- at `t`
  obtain ⟨v0, rest⟩ := keep t st le_rfl
  obtain ⟨d, hN, F, -⟩ := fit t st le_rfl v0
  obtain ⟨k, hk, kf, kg⟩ := half_other tmt D.even n8 (D.lead' t).1 f g
  have k3 := abs_le.1 (o1 k kf kg (inn hk))
  have e3 : ∀ Z, rowOf w.1.col Z k = Z - rk (palette w.1.col) a - 1 / 2 := fun Z => by unfold rowOf row; rw [one k kf kg (inn hk)]; ring
  have k4 : (plc r α c t k).2 = X₀ := by
    rw [rest k hk kf]
    refine (hr k hk kf).resolve_right fun h => ?_
    rw [← rest k hk kf, e3] at h
    have := k3.1
    unfold row at this; linarith [r0 f, kκ]
  refine ⟨k, inn hk, (mem_half.1 hk).2, kf, kg, ?_⟩
  obtain ⟨Fa, -, ha, -⟩ := SevenLooseInner.nums_at D hn (J t st.le le_rfl) hN
  have d0 : 0 < d := (Fa.pos k hk).1.trans (ha k hk kf)
  rcases F.pend pend with h | ⟨X', x1, x2, x3, x4⟩
  · exact absurd h.1 (high t st le_rfl v0 f hf)
  have k5 : (plc r α c t k).2 = X' := by
    rcases x1 k hk kf with h | ⟨-, h⟩
    · exact h
    · linarith
  rcases x4 with h | ⟨-, h⟩
  · exfalso
    have := k3.1
    unfold below at h
    unfold row at this; linarith
  · obtain ⟨h1, h2, -⟩ := h (by rw [home, offs_base D.b0', neg_zero]; exact d0)
    rw [home, offs_base D.b0'] at h2
    exact ⟨by rw [k5]; linarith, h1⟩

/-- **`f` is not called to its row under `R`, or lower, before a last step at which `Crosses` holds** (half of `l'`).  See `not_low`. -/
theorem not_low_half (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tT : t ≤ T) (st : s ≤ t) (JK : ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hc : SevenLooseCut.Called r α c t g) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hP : Present r α c l l') (hf : f ∈ halfOf (plc r α c t) b') (hfg : f ≠ g) (V : Views w.1.col (plc r α c t) g a X) (C : Crosses r α c l l' f g a X t)
    (k1 : (palette w.1.col).card < rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col f))
    (k2 : (palette w.1.col).card < rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col f))
    (from_s : tgt r α c s f = plc r α c s f ∨ ∃ v, s ≤ v ∧ v < t ∧ r.Looks v f) :
    rowOf w.1.col (row X (rk (palette w.1.col) a)) f < (tgt r α c t f).2 := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := team_le D ((JK t st le_rfl).1.all D)
  have hfi := inner_of tm (mem_half.1 hf).1
  have hS : ∀ v, s ≤ v → v ≤ t → AllSink r α c v := fun v h1 h2 => (JK v h1 h2).2.loose.sink
  by_contra hlow
  have low := not_lt.1 hlow
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have looked : ∃ v, s ≤ v ∧ v < t ∧ r.Looks v f := by
    rcases from_s with h | h
    swap
    · exact h
    by_contra hno
    have h1 := tgt_quiet D st fun v h1 h2 h3 => hno ⟨v, h1, h2, h3⟩
    have h2 := sinks D st hS hfi
    rw [← h, ← h1] at h2
    have h3 := (abs_le.1 (V.others f hfg hfi.foll).1).1
    rw [gap_eq] at h3
    unfold rowOf row at low; linarith
  -- the last *Look* of `f` before `t`
  obtain ⟨s₀, ⟨h1, h2, hl⟩, quiet⟩ : ∃ s₀, (s ≤ s₀ ∧ s₀ < t ∧ r.Looks s₀ f) ∧ ∀ u, s₀ < u → u < t → ¬ r.Looks u f := by
    obtain ⟨v, v1, v2, v3⟩ := looked
    have h3 := Nat.findGreatest_spec (P := fun u => s ≤ u ∧ u < t ∧ r.Looks u f) v2.le ⟨v1, v2, v3⟩
    exact ⟨_, h3, fun u h4 h5 h6 => Nat.findGreatest_is_greatest h4 h5.le ⟨h3.1.trans h4.le, h5, h6⟩⟩
  obtain ⟨k, hk, hown, kf, kg, h3, h4⟩ := lead_low O n8 h2 tT (fun u h3 h4 => (JK u (h1.trans h3) h4).1) (fun u h3 h4 => hS u (h1.trans h3) h4) (fun u h3 h4 => (JK u (h1.trans h3) h4).2.half')
    (first s₀ h1 h2) hl quiet (home b' l' (D.lead' t)) V C.1 hf hfg hc.1 k1 k2 low
  obtain ⟨S, Y, hV, hp, hX⟩ := gate_home tm hc.1.foll (D.look hc.2.1).2.2 home hc.2.2
  refine C.2.1 hP ⟨l', .inr rfl, fun i i1 i2 i3 => ?_⟩
  have h5 := under_all tm D.even n8 home (SevenLastPending.crowd_eight D n8 f g) V hV hp hX (fun i h1 h2 h3 => C.1 i h1 h2 (inner_of tm h3)) (D.lead' t) hk.foll kf kg h3 i i1 i2 i3.foll
  exact ⟨h5, h4 ▸ h5⟩

theorem present_symm (h : Present r α c l l') : Present r α c l' l := fun p hp => h p hp.symm

theorem crosses_symm (h : Crosses r α c l l' f g a X t) : Crosses r α c l' l f g a X t :=
  ⟨h.1, fun hP ⟨p, hp, h1⟩ => h.2.1 (present_symm hP) ⟨p, hp.symm, h1⟩, fun ha => ⟨(h.2.2.1 ha).1, present_symm (h.2.2.1 ha).2.1, (h.2.2.1 ha).2.2⟩, h.2.2.2⟩

/-- **The way of `f` does not end at its row under `R`, or lower.**  `t` is the first last step from `s` on, a follower `g` is called at `t` with all leaders on their base columns, and `Crosses`
holds for `f` and for the reading `a`, `X` of `g`; `R` is the row of `a` under `X`.  The colours of the leaders are `Present`; the ranks of `a` and `f`, and those of `g` and `f`, add up to more
than the number of colours.  At `s` the follower `f` has no old target, or it looks between `s` and `t`.  Then the target of `f` is above its row under `R`. -/
theorem not_low (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tT : t ≤ T) (st : s ≤ t) (JK : ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hc : SevenLooseCut.Called r α c t g) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hP : Present r α c l l') (hf : Inner w.1.n (plc r α c t f).1) (hfg : f ≠ g) (V : Views w.1.col (plc r α c t) g a X) (C : Crosses r α c l l' f g a X t)
    (k1 : (palette w.1.col).card < rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col f))
    (k2 : (palette w.1.col).card < rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col f))
    (from_s : tgt r α c s f = plc r α c s f ∨ ∃ v, s ≤ v ∧ v < t ∧ r.Looks v f) :
    rowOf w.1.col (row X (rk (palette w.1.col) a)) f < (tgt r α c t f).2 := by
  rcases SevenLastCaseOne.half_own O.duo (plc r α c t f).1 with h | h
  · exact not_low_half O.symm n8 tT st (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first hc home (present_symm hP) (mem_half.2 ⟨hf.foll, h⟩) hfg V (crosses_symm C) k1 k2 from_s
  · exact not_low_half O n8 tT st JK first hc home hP (mem_half.2 ⟨hf.foll, h⟩) hfg V C k1 k2 from_s

/-- **If `g` reads its true colour, there are two colours**, and the rank conditions of `not_low` hold. -/
theorem true_ranks (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hag : a = w.1.col g) (C : Crosses r α c l l' f g a X t) :
    (palette w.1.col).card ≤ 2 ∧ rk (palette w.1.col) a ≠ rk (palette w.1.col) (w.1.col f) := by
  obtain ⟨hfa, hP, -⟩ := C.2.2.1 hag
  have fol : ∀ j, Foll w.1.n (plc r α c t j).1 → w.1.col j = a ∨ w.1.col j = w.1.col f := fun j hj => by
    by_cases h1 : j = f
    · exact .inr (by rw [h1])
    by_cases h2 : j = g
    · exact .inl (by rw [h2, hag])
    exact .inl (C.1 j h1 h2 (inner_of tm hj))
  have any : ∀ j, w.1.col j = a ∨ w.1.col j = w.1.col f := fun j => by
    rcases tm.foll_or j with h | ⟨β, h⟩
    · exact fol j h
    · obtain ⟨k, hk, hk'⟩ := hP j ((D.third h).imp And.right And.right)
      rw [← hk']; exact fol k (D.inner t hk).foll
  refine ⟨(Finset.card_le_card (t := {a, w.1.col f}) fun c hc => ?_).trans Finset.card_le_two, fun h => hfa (rk_inj (mem_palette _ _) (hag ▸ mem_palette _ _) h.symm)⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
  simpa using any j

/-- **`g` reads its true colour** (`Crosses` at the first last step `t`, `f` without an old target at `s` or with a *Look* after it): there are two colours, `f` has the one of rank 1 and all other
followers the one of rank 2, and the target of `f` is strictly between its own row under `R` and the height `R + 1/4`.  In particular **`f` does not have the higher rank**. -/
theorem true_narrow (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tT : t ≤ T) (st : s ≤ t) (JK : ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hc : SevenLooseCut.Called r α c t g) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hf : Inner w.1.n (plc r α c t f).1) (hfg : f ≠ g) (V : Views w.1.col (plc r α c t) g a X) (C : Crosses r α c l l' f g a X t) (hag : a = w.1.col g)
    (from_s : tgt r α c s f = plc r α c s f ∨ ∃ v, s ≤ v ∧ v < t ∧ r.Looks v f) :
    (palette w.1.col).card = 2 ∧ rk (palette w.1.col) (w.1.col f) = 1 ∧ rk (palette w.1.col) a = 2 ∧
      rowOf w.1.col (row X (rk (palette w.1.col) a)) f < (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ row X (rk (palette w.1.col) a) + 1 / 4 := by
  have tm : Team (plc r α c t) w.1.col e := team_le O.duo ((JK t st le_rfl).1.all O.duo)
  obtain ⟨h1, h2⟩ := true_ranks O.duo tm hag C
  obtain ⟨-, hP, h3⟩ := C.2.2.1 hag
  have a1 := rk_pos V.mem
  have a2 := rk_le (palette w.1.col) a
  have f1 := rk_pos (mem_palette w.1.col f)
  have f2 := rk_le (palette w.1.col) (w.1.col f)
  have h4 := not_low O n8 tT st JK first hc home hP hf hfg V C (by omega) (by rw [← hag]; omega) from_s
  have h5 := (abs_le.1 (V.others f hfg hf.foll).1).2
  rw [gap_eq] at h5
  have h6 : rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a := by
    by_contra hcon
    have e1 : rk (palette w.1.col) (w.1.col f) = 2 := by omega
    have e2 : rk (palette w.1.col) a = 1 := by omega
    rcases C.2.2.2 with ⟨h, -⟩ | ⟨-, h⟩
    · rw [e2] at h; rw [e1] at h5
      unfold row at h; push_cast at h h5; linarith
    · exact absurd h (not_le.2 h4)
  have e1 : rk (palette w.1.col) (w.1.col f) = 1 := by omega
  have e2 : rk (palette w.1.col) a = 2 := by omega
  refine ⟨by omega, e1, e2, h4, ?_⟩
  rw [e2]
  unfold rowOf at h3
  rw [e1] at h3
  unfold row at h3 ⊢; push_cast at h3 ⊢; linarith

/-- **What is left from `LooseOrder` with no old target of a follower at `s`**, even `n ≥ 8` (for example from a rest, `SevenLastPending.order_of_rest`): `SevenLastPending.over_or_left` with a
smaller case (D).  If `g` reads its true colour, there are two colours, `f` alone has the one of rank 1 among the followers, and the target of `f` is strictly above its row under `R`, and at most `1/4` above
`R`.  If `g` takes a foreign colour `a`, the colours of the leaders are `Present`, and the ranks of `a` and `f`, and of `g` and `f`, add up to more than the number of colours, the target of `f`
is also above its row under `R`; so its way comes to `R` up to `1/4`. -/
theorem over_or_left_of_still (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' s)
    (still : ∀ i, Inner w.1.n (plc r α c s i).1 → tgt r α c s i = plc r α c s i)
    (hE : r.EpochsBetween (SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
      ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧
          (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧ Views w.1.col (plc r α c t) g a X ∧ Crosses r α c l l' f g a X t ∧
          (tgt r α c t f ≠ plc r α c t f ∨ (tgt r α c t f = plc r α c t f ∧ a ≠ w.1.col g ∧ ∃ p, (p = l ∨ p = l') ∧ tgt r α c t p ≠ plc r α c t p)) ∧
          (a = w.1.col g → (palette w.1.col).card = 2 ∧ rk (palette w.1.col) (w.1.col f) = 1 ∧ rk (palette w.1.col) a = 2 ∧
            rowOf w.1.col (row X (rk (palette w.1.col) a)) f < (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ row X (rk (palette w.1.col) a) + 1 / 4) ∧
          (Present r α c l l' → (palette w.1.col).card < rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col f) →
            (palette w.1.col).card < rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col f) →
            rowOf w.1.col (row X (rk (palette w.1.col) a)) f < (tgt r α c t f).2))) := by
  have left := SevenLastPending.over_or_left D n8 hF hH hN hJ K (T := T)
  -- the number of epochs is large, and Lean must not compute it
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = k at hE left
  rcases left hE with h | ⟨t, st, tT, hL, first, S, LO, h⟩
  · exact .inl h
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  refine .inr ⟨t, st, tT, hL, first, S, h.imp id (Or.imp id (Or.imp id ?_))⟩
  rintro ⟨hb, g, f, a, X, hc, hf, hfg, rest, V, C, hp⟩
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have JK := LO fun β p h => by rw [(hb β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have home := fun β p h => (hb β p h).1
  have hs := still f (D.inner s hf)
  exact ⟨hb, g, f, a, X, hc, hf, hfg, rest, V, C, hp, fun hag => true_narrow O n8 tT st JK first hc home hf hfg V C hag (.inl hs),
    fun hP k1 k2 => not_low O n8 tT st JK first hc home hP hf hfg V C k1 k2 (.inl hs)⟩

end runs

end SevenLastCross

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
