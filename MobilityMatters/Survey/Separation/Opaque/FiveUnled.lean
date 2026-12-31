module

public import MobilityMatters.Survey.Separation.Opaque.RevisedFive
public import MobilityMatters.Survey.Separation.Opaque.FourSectors

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: the third part of Lemma 5

Hub task #7096, on **our revised program** (`Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1, and Lemma 5, p. 21 (arXiv version 2510.22434, pp. 17-23; the journal version was not read).
**Proved: `UnledDrops5 20`, for every choice of the free places.**  From a grid state without a leader the goal of Lemma 5 or a state
of `Led5` comes within `20 (Psi5 + 1)` epochs, or a grid state without a leader and with a smaller `Psi5` comes within `20` epochs for each
unit by which it is smaller.  The constant 20 is ours and not optimised.

| source | Lean name | status |
|---|---|---|
| third part of Lemma 5, p. 21, for the fifth revision | `unledDrops5`, `exists_unledDrops5` | PROVED for our revised program and every `Chooser χ`: `RevisedFive.UnledDrops5 20` |
| the same for every rule that is the third revision on full semicircles | `unledDrops_of` | PROVED (CONDITIONAL: `OnCircle3 St`, `DiveBack St`) |
| after a wrong dive all are on the semicircle again within two epochs | `DiveBack` | DEFINED; PROVED for `step5 χ`, every `Chooser χ`: `diveBack_step5` |
| what one robot does in a grid state without a leader | `first_act`, `sgn_of` | PROVED for `act3`, hypotheses: `Wd`, no leader, ends of one colour, `Fr`; for `first_act` also: not all sorted with somebody marked, and every colour that has to go inside is on two robots between the ends |
| the first round after such a state | `first_round`, `first_circle` | PROVED for `revStep3`, hypotheses: `Num`, all on the semicircle, grid state, no leader; for `first_round` not all sorted with somebody marked; for `first_circle` nobody dives and somebody moves |
| stage 3 (p. 11), robot by robot, with the time | `ret_epoch`, `stage_time`, `stage_round`, `entry_ends` | PROVED; `entry_ends` for every `OnCircle3` rule, hypotheses: a run, two colours, ends of one colour, `Entry` within three epochs |
| what the fifth revision does while one robot is inside | `Sit.end_left`, `Sit.end_right`, `Sit.hidden_end`, `Sit.not_legal`, `Sit.other_rule`, `Sit.r_rule`, `Base.next` | PROVED for every choice, hypotheses: `Sit` or `Base` (one robot off the semicircle); `Fix`, `Ins` for `Base.next` |
| the landing | `land_entry` | PROVED, hypotheses: `Base`, and what is known of the round of the dive and of the landing |
| first and second part of Lemma 5 | `RevisedFive.LedEnds5`, `RevisedFive.StaleEnds5` | STATED ONLY, not treated here |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

No survey row is booked.  `UnledDrops` speaks of admitted runs only (`Stages.Run`): distinct robots, each colour at least twice, every
robot active again and again.

## The proof

Let `p` be a grid state without a leader.  If all robots are sorted and somebody is marked, `p` is the end phase, a goal.
1. **The first round in which anything changes** comes within one epoch (`first_change`, `waiting_revStep3`).  A robot that moves
   *signals* (`Sig`: it becomes a leader; every lower robot is the only unsorted one it sees, and somebody is marked), or it *dives
   wrongly* (`Dv`: it is the only unsorted robot, and nobody is higher).  At most three robots signal.
2. **Nobody dives** (`first_circle`).  A new leader shows a quiet code only if all others are sorted and nobody is marked; then all codes are
   true, so `Led5` holds.  Otherwise no code is quiet, and `Led5` holds if the grid test does.  It fails only if two new leaders are in one
   half; then one of them was not on the grid point of its rank (`Sig.clash`), and stage 3 begins.
3. **Robot `r` dives** (`diveBack_step5`).  Until it comes back the ends stay, and each other robot makes at most one move, outwards by less than
   a third of the way to the next column.  So the order in each half is kept.  If nobody became a leader, a marked robot moves first.  As soon as
   anybody has moved or leads, the view of `r` is not legal, and `r` comes down in one move at its next activity, in its old half and above
   all others of this half.
4. **Stage 3** (`entry_ends`).  A robot that has moved is on a grid point only at an index not above its rank, and in a grid state no index is
   below the rank.  So at the next grid state without a leader the robots that are marked, or not on the grid point of their rank, are among those
   of `p`, and at least one is missing.  One epoch brings back all robots that were on the grid point of their rank, but for at most eight; after
   that each epoch settles one of the others or uses up one of at most four shifts of leaders.

**The three gaps of #7038**: this statement needs all of them.  Other movers in the round of the dive: they are new leaders, item 3 allows them.
The diver as the only marked robot: then `r` itself was not on the grid point of its rank.  From a dive in a run to the state after it:
`first_round`, `dive_lands`, `Dived.base`.
**A new point**: `r` may hide an end or another robot from a robot, since the dive avoids lines through the *old* places only and a new
leader moves in the same round.  A robot that does not see an end stays (`Sit.hidden_end`).  With one hidden robot no view is legal, since
`x / K = y / (K - 1)` has no solution with `0 < x < K` (`Sit.not_legal`).
**On `Led5`** (#7094: its first alternative allows false commands): the leaders that arise here may show old commands after stage 3 has
run again, so the goal cannot simply be replaced by "all codes are true".

## The search that came first (scratch programs, 1500 bits, not exact arithmetic; no proof)

`ownscratch/lane5/t7096/unled8.py`, starts aimed at this statement (a diver on top; two lowest unsorted robots of one half; many marks), 5 to 8
robots: 2698 runs of `rule5`, 2320 states without a leader, 108 dives, no failure, at most 2 epochs for each unit of `Psi5`.  Control: the
same search on `rule3` finds a return with the same `Psi5`, the outdated mark of #7000.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveUnled

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl Diam unitOf mem_pos allOthers eq_polar ownSide_pm flip_fst flip_snd)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_refl)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.RevisedFour (Hold4 OnCircle3)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (other_mid Fr Wd pl pl_world frame apart_iff bend_onC view_all world_k
  onC_frame w_others Ap act3_grid two_card sect_num slot_num turn_between seg_in InFr)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (Fix Landed ap_iff disc_all base_diam pl_onC pl_inside)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.FourStates

noncomputable section

/-! ## Time -/

section Time

variable {n : ℕ} {σ : RoundSchedule (Fin n)}

/-- Round `u` comes before the end of the next `k` epochs after `t`. -/
def Within (σ : RoundSchedule (Fin n)) (k t u : ℕ) : Prop := t ≤ u ∧ ∀ T, EpochsBetween σ k t T → u ≤ T

theorem Within.trans {k l t u v : ℕ} (h : Within σ k t u) (h' : Within σ l u v) : Within σ (k + l) t v :=
  ⟨h.1.trans h'.1, fun T hT => by
    obtain ⟨w, w1, w2⟩ := Counting.epochsBetween_split hT
    exact h'.2 T (epochsBetween_start (h.2 w w1) w2)⟩

theorem Within.mono {k l t u : ℕ} (h : Within σ k t u) (hl : k ≤ l) : Within σ l t u :=
  ⟨h.1, fun T hT => h.2 T (hT.mono hl)⟩

/-- **The first change**: if some robot changes the state whenever it is active, the first change comes within one epoch. -/
theorem first_change {A : Type*} {c : ℕ → A} (hσ : IsSSync σ) {t : ℕ} (i : Fin n)
    (h : ∀ r, t ≤ r → (∀ r', t ≤ r' → r' ≤ r → c r' = c t) → i ∈ σ r → c (r + 1) ≠ c t) :
    ∃ v, Within σ 1 t (v + 1) ∧ t ≤ v ∧ (∀ r, t ≤ r → r ≤ v → c r = c t) ∧ c (v + 1) ≠ c t := by
  have hex : ∀ y, t ≤ y → i ∈ σ y → ∃ v, t ≤ v ∧ v ≤ y ∧ (∀ r, t ≤ r → r ≤ v → c r = c t) ∧ c (v + 1) ≠ c t := by
    intro y hy hi
    by_contra hn
    push Not at hn
    have hall : ∀ d, t + d ≤ y → ∀ r, t ≤ r → r ≤ t + d → c r = c t := fun d => by
      induction d with
      | zero => intro _ r h1 h2; rw [show r = t by omega]
      | succ d ih =>
        intro hd r h1 h2
        rcases Nat.lt_or_ge r (t + d + 1) with h3 | h3
        · exact ih (by omega) r h1 (by omega)
        · rw [show r = t + d + 1 by omega]
          exact hn (t + d) (by omega) (by omega) (ih (by omega))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hy
    have h1 := hall d le_rfl
    exact h _ hy h1 hi (hn _ hy le_rfl h1)
  obtain ⟨y, hy, hi⟩ := hσ.2 i t
  obtain ⟨v, v1, -, v3, v4⟩ := hex y hy hi
  refine ⟨v, ⟨by omega, fun T ⟨w, hw, hwT⟩ => ?_⟩, v1, v3, v4⟩
  obtain ⟨y', y1, y2, y3⟩ := hw.2 i
  obtain ⟨v', w1, w2, w3, w4⟩ := hex y' y1 y3
  have hwT : w ≤ T := hwT
  have : v ≤ v' := by
    by_contra hlt
    exact w4 (v3 _ (by omega) (by omega))
  omega

end Time

/-! ## Stage 3 without geometry, with shifts, robot by robot

`StageGrid` counts the robots that are not on the grid point of their rank.  Here it is needed which robots these are. -/

section Abstract

open Classical

variable {n : ℕ} {O : Finset (Fin n)} {S y S' y' : Fin n → ℝ} {g : ℕ → ℝ} {A : Set (Fin n)} {Q : Fin n → Prop}

/-- The rank of robot `i` in its own half. -/
def rk (O : Finset (Fin n)) (S y : Fin n → ℝ) (i : Fin n) : ℕ := Rk O S y (S i) i

/-- **One round of stage 3 with shifts**: the robots of `Q`, all below the grid points, shift upwards and pass nobody; the
others do a round of `StageGrid.PStep`. -/
structure Rd (O : Finset (Fin n)) (g : ℕ → ℝ) (A : Set (Fin n)) (S y S' y' : Fin n → ℝ) (Q : Fin n → Prop) : Prop where
  sg : ∀ i ∈ O, S i = 1 ∨ S i = -1
  semi : Semi O S y
  step : PStep O g A S y (fun i => if Q i then S i else S' i) (fun i => if Q i then y i else y' i)
  side : ∀ i ∈ O, S' i = S i
  up : ∀ i ∈ O, Q i → y i < y' i
  pass : ∀ i ∈ O, Q i → ∀ j ∈ O, S j = S i → y i < y j → y' i < y j
  low : ∀ i ∈ O, Q i → ∀ r ≤ n, y i < g r

/-- **Above the grid point of its rank, with a free way down to it.** -/
def Ret (O : Finset (Fin n)) (g : ℕ → ℝ) (S y : Fin n → ℝ) (i : Fin n) : Prop :=
  g (rk O S y i) < y i ∧ ∀ k ∈ O, k ≠ i → S k = S i → y i < y k ∨ y k < g (rk O S y i)

variable (hg : ∀ r r', r < r' → r' ≤ n → g r' < g r) (R : Rd O g A S y S' y' Q) {i k : Fin n}

include R in
theorem Rd.own (hi : i ∈ O) (hQ : ¬ Q i) : (y' i = y i ∧ (i ∈ A → Blk O S y g (S i) i)) ∨ (i ∈ A ∧ y' i = g (rk O S y i)) := by
  have h0 : S i ≠ 0 := by rcases R.sg i hi with h | h <;> rw [h] <;> norm_num
  rcases R.step i hi with ⟨-, h2, h3⟩ | ⟨h1, e, -, h3, -, -, h5⟩
  · simp only [ite_eq_right hQ] at h2
    refine Or.inl ⟨h2, fun h => ?_⟩
    obtain ⟨e, -, h4, h5⟩ := h3 h
    rwa [h4.resolve_right h0]
  · simp only [ite_eq_right hQ] at h5
    refine Or.inr ⟨h1, ?_⟩
    rw [h5, ← h3.resolve_right h0]; rfl

include hg R in
theorem Rd.above (hi : i ∈ O) (hk : k ∈ O) (hQ : ¬ Q i) (hS : S k = S i) (h : y i < y k) : y' i < y' k := by
  have h1 := order_keep hg R.step (R.sg i hi) hi hk
    (Or.inl (by simp only [ite_eq_right hQ]; exact R.side i hi)) hS h
  simp only [ite_eq_right hQ] at h1
  split_ifs at h1 with h2
  · exact h1.trans (R.up k hk h2)
  · exact h1

include hg R in
/-- The rank of a robot that does not shift does not get smaller. -/
theorem Rd.rk_mono (hi : i ∈ O) (hQ : ¬ Q i) : rk O S y i ≤ rk O S' y' i := by
  unfold rk Rk
  refine Nat.succ_le_succ (Finset.card_le_card fun k hk => ?_)
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨h1, by rw [R.side k h1, R.side i hi, h2], R.above hg hi h1 hQ h2 h3⟩

theorem rk_le' (hi : i ∈ O) : rk O S y i ≤ n := rk_le hi _

include hg R in
theorem Rd.below (hi : i ∈ O) (hk : k ∈ O) (hS : S k = S i) (h : y k < y i) (h1 : y k < g (rk O S y i))
    (h2 : Q k → y' k < g (rk O S y i)) : y' k < g (rk O S y i) := by
  by_cases hQ : Q k
  · exact h2 hQ
  rcases R.own hk hQ with h3 | h3
  · rw [h3.1]; exact h1
  · rw [h3.2]
    refine hg _ _ ?_ (rk_le' hk)
    unfold rk; rw [hS]; exact rk_lt hi rfl h

include hg R in
theorem Rd.rk_eq (hi : i ∈ O) (hQ : ¬ Q i) (h1 : g (rk O S y i) ≤ y' i)
    (h2 : ∀ k ∈ O, k ≠ i → S k = S i → y k < y i → y' k < g (rk O S y i)) : rk O S' y' i = rk O S y i := by
  refine le_antisymm ?_ (R.rk_mono hg hi hQ)
  unfold rk Rk
  refine Nat.succ_le_succ (Finset.card_le_card fun k hk => ?_)
  obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hk
  rw [R.side k k1, R.side i hi] at k2
  refine Finset.mem_filter.2 ⟨k1, k2, ?_⟩
  by_contra h
  have hne : k ≠ i := fun e => by rw [e] at k3; exact lt_irrefl _ k3
  have h3 : y k < y i := lt_of_le_of_ne (not_lt.1 h) fun e => hne (R.semi.inj k k1 i hi k2 e)
  linarith [h2 k k1 hne k2 h3]

include hg R in
/-- **A robot on the grid point of its rank stays there.** -/
theorem Rd.at_keep (hi : i ∈ O) (h : y i = g (rk O S y i)) : y' i = g (rk O S' y' i) ∧ y' i = y i := by
  have hQ : ¬ Q i := fun hQ => by have := R.low i hi hQ _ (rk_le' (S := S) (y := y) hi); rw [← h] at this; exact lt_irrefl _ this
  have h1 : y' i = y i := by
    rcases R.own hi hQ with h1 | h1
    · exact h1.1
    · rw [h1.2, h]
  refine ⟨?_, h1⟩
  rw [R.rk_eq hg hi hQ (by rw [h1, h]) fun k k1 _ k3 k4 => ?_, h1, h]
  exact R.below hg hi k1 k3 k4 (by rw [← h]; exact k4) fun hk => by
    rw [← h]; exact R.pass k k1 hk i hi k3.symm k4

include hg R in
/-- **A free way down stays free, or the robot arrives**, unless a robot that shifts comes above the grid point. -/
theorem Rd.ret_keep (hi : i ∈ O) (h : Ret O g S y i) (hno : ∀ k ∈ O, Q k → S k = S i → y' k < g (rk O S y i)) :
    (i ∈ A ∧ y' i = g (rk O S' y' i)) ∨ (i ∉ A ∧ Ret O g S' y' i) := by
  obtain ⟨h1, h2⟩ := h
  have hQ : ¬ Q i := fun hQ => by have := R.low i hi hQ _ (rk_le' (S := S) (y := y) hi); linarith
  have hb : ∀ k ∈ O, k ≠ i → S k = S i → y k < y i → y' k < g (rk O S y i) := fun k k1 k2 k3 k4 =>
    R.below hg hi k1 k3 k4 ((h2 k k1 k2 k3).resolve_left (lt_asymm k4)) fun hk => hno k k1 hk k3
  have hnB : ¬ Blk O S y g (S i) i := by
    rintro ⟨j, j1, j2, j3, j4, j5⟩
    change min (g (rk O S y i)) _ ≤ _ at j4
    change _ ≤ max (g (rk O S y i)) _ at j5
    rw [min_eq_left h1.le] at j4; rw [max_eq_right h1.le] at j5
    have j3 : S j = S i := j3.resolve_right fun h => by
      rcases R.sg j j1 with h' | h' <;> rw [h] at h' <;> norm_num at h'
    rcases h2 j j1 j2 j3 with h | h <;> linarith
  rcases R.own hi hQ with h3 | h3
  · have hA : i ∉ A := fun h => hnB (h3.2 h)
    have h4 := R.rk_eq hg hi hQ (by rw [h3.1]; exact h1.le) hb
    refine Or.inr ⟨hA, by rw [h4, h3.1]; exact h1, fun k k1 k2 k3 => ?_⟩
    rw [R.side k k1, R.side i hi] at k3
    rw [h4]
    rcases h2 k k1 k2 k3 with h | h
    · exact Or.inl (R.above hg hi k1 hQ k3 h)
    · exact Or.inr (hb k k1 k2 k3 (h.trans h1))
  · exact Or.inl ⟨h3.1, by rw [R.rk_eq hg hi hQ h3.2.ge hb]; exact h3.2⟩

variable {σ : RoundSchedule (Fin n)}

theorem late_eq (hs : ∀ i ∈ O, S i = 1 ∨ S i = -1) : late O g S y = (O.filter fun i => y i ≠ g (rk O S y i)).card := by
  unfold late
  congr 1
  refine Finset.filter_congr fun i hi => not_congr ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases hs i hi with h | h <;> rw [h] <;> norm_num

variable {Sr yr : ℕ → Fin n → ℝ} {Qr : ℕ → Fin n → Prop} {Z : ℕ → ℕ}

include hg in
/-- **One epoch of stage 3 is enough for all robots with a free way down**, up to one for each shift. -/
theorem ret_epoch {s u : ℕ} (hep : RoundEpoch σ s u)
    (hR : ∀ r, s ≤ r → r < u → Rd O g (σ r) (Sr r) (yr r) (Sr (r + 1)) (yr (r + 1)) (Qr r))
    (hZ : ∀ r, s ≤ r → r < u → Z (r + 1) + (O.filter (Qr r)).card ≤ Z r) {A0 : Finset (Fin n)} (hA : A0 ⊆ O)
    (h0 : ∀ i ∈ A0, yr s i = g (rk O (Sr s) (yr s) i) ∨ Ret O g (Sr s) (yr s) i) :
    (O.filter fun i => yr u i ≠ g (rk O (Sr u) (yr u) i)).card + Z u ≤ (O \ A0).card + Z s := by
  have key : ∀ d, s + d ≤ u → ∃ Bd ⊆ A0, Bd.card + Z (s + d) ≤ Z s ∧ ∀ i ∈ A0, i ∉ Bd →
      yr (s + d) i = g (rk O (Sr (s + d)) (yr (s + d)) i) ∨
        (Ret O g (Sr (s + d)) (yr (s + d)) i ∧ ∀ r, s ≤ r → r < s + d → i ∉ σ r) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset _, by simp, fun i hi _ => (h0 i hi).imp_right fun h => ⟨h, fun r h1 h2 => by omega⟩⟩
    | succ d ih =>
      intro hd
      obtain ⟨Bd, b1, b2, b3⟩ := ih (by omega)
      have R := hR (s + d) (by omega) (by omega)
      have z := hZ (s + d) (by omega) (by omega)
      -- the robots whose way is closed in this round
      let sp : Finset (Fin n) := (A0 \ Bd).filter fun i => Ret O g (Sr (s + d)) (yr (s + d)) i ∧
        ∃ k ∈ O, Qr (s + d) k ∧ Sr (s + d) k = Sr (s + d) i ∧ g (rk O (Sr (s + d)) (yr (s + d)) i) ≤ yr (s + d + 1) k
      have hsp : sp.card ≤ (O.filter (Qr (s + d))).card := by
        have hch : ∀ i, ∃ k, i ∈ sp → k ∈ O ∧ Qr (s + d) k ∧ Sr (s + d) k = Sr (s + d) i ∧
            g (rk O (Sr (s + d)) (yr (s + d)) i) ≤ yr (s + d + 1) k := fun i => by
          by_cases hi : i ∈ sp
          · obtain ⟨k, k1, k2⟩ := (Finset.mem_filter.1 hi).2.2
            exact ⟨k, fun _ => ⟨k1, k2⟩⟩
          · exact ⟨i, fun h => absurd h hi⟩
        choose f hf using hch
        refine Finset.card_le_card_of_injOn f (fun i hi => Finset.mem_filter.2 ⟨(hf i hi).1, (hf i hi).2.1⟩) ?_
        have main : ∀ i j, i ∈ sp → j ∈ sp → f i = f j → yr (s + d) i < yr (s + d) j → False := by
          intro i j hi hj e hlt
          obtain ⟨i1, i2, i3, i4⟩ := hf i hi
          obtain ⟨j1, j2, j3, j4⟩ := hf j hj
          have hiO := hA (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi).1).1
          have hRi := (Finset.mem_filter.1 hi).2.1
          have hRj := (Finset.mem_filter.1 hj).2.1
          rw [← e] at j3 j4
          have h1 := (hRj.2 i hiO (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt) (i3.symm.trans j3)).resolve_left (lt_asymm hlt)
          have h2 := R.low (f i) i1 i2 _ (rk_le' (S := Sr (s + d)) (y := yr (s + d)) hiO)
          have h3 := R.pass (f i) i1 i2 i hiO i3.symm (h2.trans hRi.1)
          linarith
        intro i hi j hj e
        by_contra hne
        have hiO := hA (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi).1).1
        have hjO := hA (Finset.mem_sdiff.1 (Finset.mem_filter.1 hj).1).1
        have hS : Sr (s + d) i = Sr (s + d) j := by
          rw [← (hf i hi).2.2.1, ← (hf j hj).2.2.1]; exact congrArg _ e
        rcases lt_trichotomy (yr (s + d) i) (yr (s + d) j) with h | h | h
        · exact main i j hi hj e h
        · exact hne (R.semi.inj i hiO j hjO hS h)
        · exact main j i hj hi e.symm h
      refine ⟨Bd ∪ sp, Finset.union_subset b1 fun i hi => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi).1).1, ?_, ?_⟩
      · have := Finset.card_union_le Bd sp
        show _ + Z (s + d + 1) ≤ _
        omega
      · intro i hi hn
        obtain ⟨n1, n2⟩ := not_or.1 fun h => hn (Finset.mem_union.2 h)
        rcases b3 i hi n1 with h | ⟨h, h'⟩
        · exact Or.inl (R.at_keep hg (hA hi) h).1
        · have hno : ∀ k ∈ O, Qr (s + d) k → Sr (s + d) k = Sr (s + d) i →
              yr (s + d + 1) k < g (rk O (Sr (s + d)) (yr (s + d)) i) := fun k k1 k2 k3 => by
            by_contra h5
            exact n2 (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hi, n1⟩, h, k, k1, k2, k3, not_lt.1 h5⟩)
          rcases R.ret_keep hg (hA hi) h hno with h4 | h4
          · exact Or.inl h4.2
          · refine Or.inr ⟨h4.2, fun r r1 r2 => ?_⟩
            rcases Nat.lt_or_ge r (s + d) with h5 | h5
            · exact h' r r1 h5
            · obtain rfl : r = s + d := by omega
              exact h4.1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hep.1
  obtain ⟨Bd, b1, b2, b3⟩ := key d le_rfl
  have hsub : (O.filter fun i => yr (s + d) i ≠ g (rk O (Sr (s + d)) (yr (s + d)) i)) ⊆ (O \ A0) ∪ Bd := fun i hi => by
    obtain ⟨i1, i2⟩ := Finset.mem_filter.1 hi
    by_cases h : i ∈ A0
    · refine Finset.mem_union_right _ ?_
      by_contra h2
      obtain ⟨r, r1, r2, r3⟩ := hep.2 i
      rcases b3 i h h2 with h3 | h3
      · exact i2 h3
      · exact h3.2 r r1 r2 r3
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨i1, h⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

include hg in
theorem late_mono {s u : ℕ} (hsu : s ≤ u)
    (hR : ∀ r, s ≤ r → r < u → Rd O g (σ r) (Sr r) (yr r) (Sr (r + 1)) (yr (r + 1)) (Qr r))
    (hZ : ∀ r, s ≤ r → r < u → Z (r + 1) + (O.filter (Qr r)).card ≤ Z r) :
    (O.filter fun i => yr u i ≠ g (rk O (Sr u) (yr u) i)) ⊆ (O.filter fun i => yr s i ≠ g (rk O (Sr s) (yr s) i)) ∧
      Z u ≤ Z s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsu
  clear hsu
  induction d with
  | zero => exact ⟨fun _ h => h, le_rfl⟩
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih (fun r a b => hR r a (by omega)) fun r a b => hZ r a (by omega)
    have z := hZ (s + d) (by omega) (by omega)
    refine ⟨fun i hi => h1 ?_, by show Z (s + d + 1) ≤ _; omega⟩
    obtain ⟨i1, i2⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨i1, fun h => i2 ((hR (s + d) (by omega) (by omega)).at_keep hg i1 h).1⟩

include hg in
/-- **The time of stage 3**: every epoch brings a robot to the grid point of its rank, or uses up a shift. -/
theorem stage_time (hn : 0 < n) (hg1 : ∀ r ≤ n, -1 < g r) : ∀ (K s T : ℕ), EpochsBetween σ K s T →
    (∀ r, s ≤ r → r < T → Rd O g (σ r) (Sr r) (yr r) (Sr (r + 1)) (yr (r + 1)) (Qr r)) →
    (∀ r, s ≤ r → r < T → Z (r + 1) + (O.filter (Qr r)).card ≤ Z r) →
    (∀ r, s ≤ r → r < T → ∃ i ∈ O, yr r i ≠ g (rk O (Sr r) (yr r) i)) →
    (∀ r, s ≤ r → r ≤ T → Semi O (Sr r) (yr r) ∧ ∀ i ∈ O, Sr r i = 1 ∨ Sr r i = -1) →
    K + (O.filter fun i => yr T i ≠ g (rk O (Sr T) (yr T) i)).card + Z T ≤
      (O.filter fun i => yr s i ≠ g (rk O (Sr s) (yr s) i)).card + Z s := by
  intro K
  induction K with
  | zero =>
    intro s T hT hR hZ _ _
    obtain ⟨h1, h2⟩ := late_mono hg (show s ≤ T from hT) hR hZ
    have := Finset.card_le_card h1
    omega
  | succ K ih =>
    rintro s T ⟨v, hv, hT⟩ hR hZ hL hS
    have hvT := hT.le
    have h1 := ih v T hT (fun r a b => hR r (hv.1.trans a) b) (fun r a b => hZ r (hv.1.trans a) b)
      (fun r a b => hL r (hv.1.trans a) b) fun r a b => hS r (hv.1.trans a) b
    have hR' : ∀ r, s ≤ r → r < v → _ := fun r a b => hR r a (b.trans_le hvT)
    have hZ' : ∀ r, s ≤ r → r < v → _ := fun r a b => hZ r a (b.trans_le hvT)
    obtain ⟨h2, h3⟩ := late_mono hg hv.1 hR' hZ'
    have h2 := Finset.card_le_card h2
    rcases hv.1.eq_or_lt with e | hlt
    · -- an epoch is not empty
      subst e
      obtain ⟨r, r1, r2, -⟩ := hv.2 ⟨0, hn⟩
      omega
    have hlt2 := hlt.trans_le hvT
    by_cases hQ : ∃ r, s ≤ r ∧ r < v ∧ ∃ i ∈ O, Qr r i
    · obtain ⟨r, r1, r2, i, i1, i2⟩ := hQ
      have h4 := (late_mono hg r1 (fun x a b => hR' x a (b.trans r2)) fun x a b => hZ' x a (b.trans r2)).2
      have h5 := (late_mono hg (show r + 1 ≤ v from r2) (fun x a b => hR' x (by omega) b) fun x a b => hZ' x (by omega) b).2
      have h6 := hZ' r r1 r2
      have h7 : 0 < (O.filter (Qr r)).card := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨i1, i2⟩⟩
      omega
    · push Not at hQ
      have h4 := late_epoch (g := g) (O := O) hg hg1 hv (S := Sr) (y := yr) (fun r a b => (hS r a (b.trans hvT)).1) (fun r a b => ?_) ?_
      · rw [late_eq (hS v hv.1 hvT).2, late_eq (hS s le_rfl (hv.1.trans hvT)).2] at h4
        omega
      · intro i hi
        have := (hR' r a b).step i hi
        simpa only [ite_eq_right (hQ r a b i hi)] using this
      · obtain ⟨i, i1, i2⟩ := hL s le_rfl hlt2
        exact ⟨i, i1, fun h => i2 h.2⟩

end Abstract

/-! ## Where a robot goes on a full semicircle, for every action -/

section Dest

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b i : Fin n} {t : ℝ}

theorem pl_hat (H : Diam p a b) : unitOf (hat m p a b) a b = pl m p a b := funext fun i => unit_hat H i

/-- The destination `y` of robot `i` belongs to the action `x` in the frame of sign `t`. -/
def Does (m : ℕ) (p : Config n) (a b i : Fin n) (t : ℝ) (x : Act) (y : P) : Prop :=
  (x = .stay → y = p i) ∧ (∀ u, x = .go u → Low u → cp (numV n m) (p a) (p b) y = refl t u) ∧
    (x = .project → (unitOf p a b i).1 ≠ 0 → TwoGrid.Sh (unitOf p a b) i (Program.unit (p a) (p b) y)) ∧
    ∀ r, x = .jump r → (unitOf p a b i).1 ≠ 0 → y = ThreeInside.diveTo m (p a) (p b) (p i) (Finset.univ.image p) r

theorem insert_all (p : Config n) (col : Fin n → Fin m) (i : Fin n) :
    insert (p i) ((allOthers p col i).image Prod.fst) = Finset.univ.image p := by
  ext x
  rw [Finset.mem_insert, mem_pos, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, -, h⟩)
    · exact ⟨i, Finset.mem_univ _, rfl⟩
    · exact ⟨j, Finset.mem_univ _, h⟩
  · rintro ⟨j, -, h⟩
    by_cases e : j = i
    · exact Or.inl (by rw [← h, e])
    · exact Or.inr ⟨j, e, h⟩

theorem mid_one (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (ha : i ≠ a) (hb : i ≠ b) :
    ∃ g : Prop, g ∧ Does m p a b i 1 (act3 (rv (pl m p a b) col 1 i) g) (rule3At p col i) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have h1 : (Revised.viewIn p a b col i).n = (numV n m).n := by
    rw [ThreeWaiting.vin_n h.diam hp i, numV_n hn hm]
  refine ⟨Apart3 (Revised.viewIn p a b col i), ?_, ?_⟩
  · intro z hz hz'
    exfalso
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hz' (h.onC i)
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ho
      exact hz' (h.onC j)
  unfold Does rule3At
  rw [rule3_circle h.diam h.onC ha hb, chart_view h hp htw, pl_hat h.diam]
  refine ⟨fun e => by rw [e]; rfl, fun u e hu => ?_, fun e h0 => ?_, fun r e _ => ?_⟩
  · rw [e, InnerPoint.refl_one]
    have h2 : perform3 (Revised.viewIn p a b col i) (p a) (p b) (p i) ((allOthers p col i).image Prod.fst) (.go u) =
        !₂[midX (p a) (p b) + radius (p a) (p b) * (bend (warp (numV n m)) u).1,
          p a 1 + radius (p a) (p b) * (bend (warp (numV n m)) u).2] := by
      rw [← warp_num h1]; rfl
    unfold cp
    rw [h2, unit_put h.diam.radius_pos.ne']
    exact (low_warp hm hu).2
  · rw [e]; exact slide_sh h hp ha hb h0
  · rw [e]
    show dive m (p a) (p b) (p i) _ r = _
    unfold dive ThreeInside.diveTo
    rw [insert_all]

/-- **The destination of a robot between the ends on a full semicircle**, for both signs and every action. -/
theorem mid_any (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (ht : t = 1 ∨ t = -1) (ha : i ≠ a) (hb : i ≠ b) :
    ∃ g : Prop, g ∧ Does m p a b i t (act3 (rv (pl m p a b) col t i) g) (Revised.destOf revisedThree col t p i) := by
  rw [dest3_eq h.circle hp]
  rcases ht with rfl | rfl
  · simp only [InnerPoint.flip_one]; exact mid_one h hp htw ha hb
  have hm : 0 < m := (col a).pos
  have hr := TwoGrid.ring_mirror h
  have hv : rv (pl m p a b) col (-1) i = rv (pl m (fun j => Program.flip (-1) (p j)) b a) col 1 i := by
    rw [← pl_hat h.diam, TwoGrid.rv_mirror (hat_ring hm h).diam, ← hat_flip h.diam, pl_hat hr.diam]
  rw [hv]
  obtain ⟨g, hg, h1, h2, h3, h4⟩ := mid_one (m := m) hr (flip_inj hp) htw hb ha
  refine ⟨g, hg, fun e => by rw [h1 e]; exact flip_flip (Or.inr rfl) _, fun u e hu => ?_, fun e h0 => ?_, fun r e h0 => ?_⟩
  · have := cp_flip (numV n m) (a := Program.flip (-1) (p a)) (b := Program.flip (-1) (p b))
      (by simpa [Program.flip] using h.diam.level) (rule3At (fun j => Program.flip (-1) (p j)) col i)
    simp only [flip_flip (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)] at this
    rw [this, h2 u e hu, InnerPoint.refl_one]
  · have e1 : unitOf (fun j => Program.flip (-1) (p j)) b a = fun j => refl (-1) (unitOf p a b j) :=
      funext (InnerPoint.unitOf_mirror h.diam)
    have h5 := h3 e (by rw [e1]; simpa [InnerPoint.refl] using h0)
    rw [e1] at h5
    rw [TwoGrid.unit_mirror h.diam]
    exact TwoGrid.sh_mirror h5
  · have e1 : unitOf (fun j => Program.flip (-1) (p j)) b a = fun j => refl (-1) (unitOf p a b j) :=
      funext (InnerPoint.unitOf_mirror h.diam)
    rw [h4 r e (by rw [e1]; simpa [InnerPoint.refl] using h0)]
    have e2 : (Finset.univ.image fun j => Program.flip (-1) (p j)) = (Finset.univ.image p).image (Program.flip (-1)) := by
      rw [Finset.image_image]; rfl
    rw [e2, ThreeInside.diveTo_flip h.diam.level (fun h5 => h0 ?_), flip_flip (Or.inr rfl)]
    show (p i 0 - _) / _ = 0
    rw [h5, sub_self, zero_div]

end Dest

/-! ## One round of stage 3 on the semicircle, robot by robot -/

section Stage3

open Classical

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i : Fin n} {σ : Set (Fin n)} {s : Fin n → ℝ}

/-- The half of robot `i`, read in the chart. -/
def hf (m : ℕ) (p : Config n) (a b i : Fin n) : ℝ := side (pl m p a b i)
/-- Its height in the chart. -/
def ht (m : ℕ) (p : Config n) (a b i : Fin n) : ℝ := (pl m p a b i).2

/-- A leader that shows a code. -/
def Shows (m : ℕ) (p : Config n) (a b i : Fin n) : Prop :=
  (numV n m).Arc (pl m p a b i) ∧ (numV n m).code (pl m p a b i) ≠ 0

/-- **The state of stage 3**: all on the semicircle, nobody on a heir place or in the middle column, no quiet leader. -/
structure Stg (m : ℕ) (p : Config n) (a b : Fin n) : Prop where
  ring : Ring p a b
  heir : TwoGrid.NoH (numV n m) (pl m p a b) a b
  half : ∀ i ∈ body a b, hf m p a b i = 1 ∨ hf m p a b i = -1
  quiet : ∀ i ∈ body a b, (numV n m).Arc (pl m p a b i) → ¬ (numV n m).Quiet ((numV n m).code (pl m p a b i))

theorem Stg.semi (h : Stg m p a b) (hp : Function.Injective p) (htw : Twice col) :
    Semi (body a b) (hf m p a b) (ht m p a b) := by
  have := semi_of (hat_world (col := col) h.ring hp htw)
  rwa [pl_hat h.ring.diam] at this

/-- **One round of stage 3.**  `X` are the robots that shift: they showed a code, and afterwards show none and are on no grid
point.  Every other robot keeps its place or goes to the grid point of its rank. -/
theorem stage_round (htw : Twice col) (h2 : TwoColours col) (hs : ∀ i, s i = 1 ∨ s i = -1) (hp : Function.Injective p)
    (h : Stg m p a b) (hG : ¬ Grid3 col p) (hq : q = revStep3 n m col σ s p) :
    Stg m q a b ∧ ∃ X : Fin n → Prop, Rd (body a b) (gh n m) σ (hf m p a b) (ht m p a b) (hf m q a b) (ht m q a b) X ∧
      (∀ i ∈ body a b, X i → Shows m p a b i ∧ ¬ Shows m q a b i ∧ (numV n m).idx (pl m q a b i) = 0) ∧
      (∀ i ∈ body a b, ¬ X i → pl m q a b i = pl m p a b i ∨
        (numV n m).idx (pl m q a b i) = rk (body a b) (hf m p a b) (ht m p a b) i) ∧
      ∀ i ∈ body a b, Shows m q a b i → Shows m p a b i := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hR := numV_n hn hm
  have hN := h.heir
  rw [← pl_hat h.ring.diam] at hN
  obtain ⟨hr, -, -, key⟩ := pack_round3 htw h2 hs hp h.ring hN hG hq
  obtain ⟨-, hN', -⟩ := pack_next3 htw h2 hs hp h.ring hN hG hq
  rw [pl_hat hr.diam] at hN'
  have H := hat_world (m := m) h.ring hp htw
  rw [pl_hat h.ring.diam] at H
  have hsem := h.semi hp htw
  -- the ends
  obtain ⟨hqa, hqb⟩ := ends_stay htw h2 hs hp h.ring hN hq
  -- the shifts
  have shift : ∀ i ∈ body a b, i ∈ σ → (∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (hf m p a b i = e ∨ hf m p a b i = 0) ∧
      StageGrid.Blk (body a b) (hf m p a b) (ht m p a b) (gh n m) e i) → Shows m p a b i →
      (numV n m).idx (pl m q a b i) = 0 ∧ ht m p a b i < ht m q a b i := by
    intro i hi hA ⟨e, he, h3, h4⟩ h5
    obtain ⟨ia, ib⟩ := mem_body.1 hi
    have h0 : (pl m p a b i).1 ≠ 0 := (code_spec (Nat.pos_of_ne_zero h5.2)).1
    obtain ⟨g, -, -, -, hd, -⟩ := mid_any (m := m) (t := s i) h.ring hp htw (hs i) ia ib
    have hact : act3 (rv (pl m p a b) col (s i) i) g = .project := by
      have hG' := (grid3_iff h.ring hp htw).not.1 hG
      rw [pl_hat h.ring.diam] at hG'
      rw [act3_eq g (Or.inr (Or.inl (mt (gridOK_iff H (hs i) hR ia ib).1 hG')))]
      have h6 : (rv (pl m p a b) col (s i) i).Arc (rv (pl m p a b) col (s i) i).me := (rv_arc H (hs i) hR i).2 h5.1
      have h7 : (rv (pl m p a b) col (s i) i).code (rv (pl m p a b) col (s i) i).me ≠ 0 := by
        rw [code_num (rv_same H (hs i) hR i)]
        show (numV n m).code (refl (s i) (pl m p a b i)) ≠ 0
        rw [code_refl (hs i)]; exact h5.2
      have h8 : (rv (pl m p a b) col (s i) i).pack = .stay := by
        obtain ⟨e', he', k1, k2 | k2⟩ := pack_rv H (hs i) hR ia ib
        · exact k2.2
        · exfalso
          refine k2.1 ?_
          have hne : hf m p a b i ≠ 0 := by rcases h.half i hi with h | h <;> rw [h] <;> norm_num
          have e1 : e' = e := (k1.resolve_right hne).symm.trans (h3.resolve_right hne)
          rw [e1]; exact h4
      unfold act2
      rw [ite_eq_right (not_le.2 (rv_k H h2 (s i) i)),
        ite_eq_right (fun h' => (TwoGrid.heirIn_iff H (hs i) hR ia ib).1 h' h.heir),
        ite_eq_left (mt (gridOK_iff H (hs i) hR ia ib).1 hG'), ite_eq_left ⟨h8, h6, h7⟩]
    have hin : q i = Revised.destOf revisedThree col (s i) p i := by rw [hq]; exact ite_eq_left hA
    have hlow := ring_low h.ring ia ib
    have h0' : (unitOf p a b i).1 ≠ 0 := fun h' => h0 (by
      rw [← side_zero]
      show side (bend _ (unitOf p a b i)) = 0
      rw [side_bend hm hlow, side_zero.2 h'])
    have hsh := hd hact h0'
    rw [← hin] at hsh
    have hq' : pl m q a b i = bend (unwarp (numV n m)) (Program.unit (p a) (p b) (q i)) := by
      show bend _ (Program.unit (q a) (q b) (q i)) = _; rw [hqa, hqb]
    generalize Program.unit (p a) (p b) (q i) = v at hsh hq'
    have hv : Low v := ⟨hsh.onC, hsh.low⟩
    constructor
    · by_contra h6
      obtain ⟨h7, h8⟩ := idx_spec (Nat.pos_of_ne_zero h6)
      rw [hq'] at h7 h8
      obtain ⟨e', he', h9⟩ := eq_polar (bend_low (D := numV n m) hm hv.1 hv.2).1 h8
      have hT : Target (bend (unwarp (numV n m)) v) := by
        rw [h9]; exact target_grid hm he' (by rw [← hq']; exact Nat.pos_of_ne_zero h6) h7.le
      obtain ⟨⟨e2, he2, q2, -, -, h10⟩, -⟩ := target_bend (D := numV n m) hm hT
      rw [bend_back hm] at h10
      exact hsh.ne_polar he2 q2 h10
    · show (pl m p a b i).2 < (pl m q a b i).2
      rw [hq']
      refine height_bend hm hlow hv ?_
      show (unitOf p a b i).2 < v.2
      obtain ⟨δ, d0, d1, -⟩ := hsh.far
      have c1 : (unitOf p a b i).1 ^ 2 + (unitOf p a b i).2 ^ 2 = 1 := hlow.1
      have c2 : v.1 ^ 2 + v.2 ^ 2 = 1 := hv.1
      have n1 := hlow.2
      have n2 := hv.2
      have : (unitOf p a b i).1 ^ 2 < v.1 ^ 2 := by
        rw [d1]
        rcases lt_or_gt_of_ne h0' with k | k
        · rw [show side (unitOf p a b i) = -1 by unfold side; rw [ite_eq_right (not_lt.2 k.le), ite_eq_left k]]; nlinarith
        · rw [show side (unitOf p a b i) = 1 by unfold side; rw [ite_eq_left k]]; nlinarith
      have h11 : v.2 ^ 2 < (unitOf p a b i).2 ^ 2 := by linarith
      by_contra h12
      have h12 := not_lt.1 h12
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (by linarith : 0 ≤ -(v.2 + (unitOf p a b i).2))]
  -- in terms of the chart
  unfold PackDoes3 at key
  have hhp : halfOf (hat m p a b) a b = hf m p a b := by funext j; unfold halfOf hf; rw [pl_hat h.ring.diam]
  have hhq : halfOf (hat m q a b) a b = hf m q a b := by funext j; unfold halfOf hf; rw [pl_hat hr.diam]
  have hyp : heightOf (hat m p a b) a b = ht m p a b := by funext j; unfold heightOf ht; rw [pl_hat h.ring.diam]
  simp only [pl_hat h.ring.diam, pl_hat hr.diam, hhp, hyp] at key
  have hne : ∀ i ∈ body a b, hf m p a b i ≠ 0 := fun i hi => by rcases h.half i hi with h | h <;> rw [h] <;> norm_num
  have hrk : ∀ i ∈ body a b, 1 ≤ rk (body a b) (hf m p a b) (ht m p a b) i ∧
      rk (body a b) (hf m p a b) (ht m p a b) i < (numV n m).I := fun i hi =>
    ⟨Nat.succ_pos _, (rk_le' hi).trans_lt (I_gt hn hm)⟩
  let X : Fin n → Prop := fun i => i ∈ σ ∧ (∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (hf m p a b i = e ∨ hf m p a b i = 0) ∧
      StageGrid.Blk (body a b) (hf m p a b) (ht m p a b) (gh n m) e i) ∧ (numV n m).Arc (pl m p a b i) ∧
      (numV n m).code (pl m p a b i) ≠ 0 ∧ Slid (numV n m) (pl m p a b) a b i (pl m q a b i)
  have key' : ∀ i ∈ body a b, ¬ X i → (pl m q a b i = pl m p a b i ∧ (i ∈ σ → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        (hf m p a b i = e ∨ hf m p a b i = 0) ∧
          StageGrid.Blk (body a b) (hf m p a b) (ht m p a b) (gh n m) e i)) ∨
      (i ∈ σ ∧ ¬ StageGrid.Blk (body a b) (hf m p a b) (ht m p a b) (gh n m) (hf m p a b i) i ∧
        pl m q a b i = (numV n m).grid (hf m p a b i) (rk (body a b) (hf m p a b) (ht m p a b) i)) := by
    intro i hi hX
    obtain ⟨ia, ib⟩ := mem_body.1 hi
    rcases key i ia ib with k | ⟨k1, e, he, k2, k3, k4⟩ | k
    · exact Or.inl k
    · obtain rfl := k2.resolve_right (hne i hi)
      exact Or.inr ⟨k1, k3, k4⟩
    · exact absurd k hX
  have hside : ∀ i ∈ body a b, hf m q a b i = hf m p a b i := fun i hi => by
    by_cases hX : X i
    · exact hX.2.2.2.2.half
    · rcases key' i hi hX with k | k
      · unfold hf; rw [k.1]
      · show side (pl m q a b i) = _
        rw [k.2.2, side_grid (h.half i hi) (hrk i hi).2]
  have hsh' : ∀ i ∈ body a b, Shows m q a b i → pl m q a b i = pl m p a b i := by
    intro i hi hS
    by_cases hX : X i
    · exact absurd hX.2.2.2.2.code hS.2
    · rcases key' i hi hX with k | k
      · exact k.1
      · exfalso
        have h5 := hS.1
        rw [k.2.2] at h5
        exact (code_of_idx (by rw [idx_grid _ (hrk i hi).1 (hrk i hi).2]; exact (hrk i hi).1)).1 h5
  refine ⟨⟨hr, hN', fun i hi => by rw [hside i hi]; exact h.half i hi, fun i hi hA hQu => ?_⟩, X, ?_, ?_, ?_, ?_⟩
  · have h5 := hsh' i hi ⟨hA, fun h => by rw [h] at hQu; exact absurd hQu.1 (by norm_num)⟩
    rw [h5] at hA hQu
    exact h.quiet i hi hA hQu
  · refine ⟨h.half, hsem, fun i hi => ?_, hside, fun i hi hX => (shift i hi hX.1 hX.2.1 ⟨hX.2.2.1, hX.2.2.2.1⟩).2,
      fun i hi hX j hj h3 h4 => hX.2.2.2.2.pass j (mem_body.1 hj).1 (mem_body.1 hj).2 h3 h4,
      fun i hi hX r hr => TwoGrid.arc_below hR hn hm hX.2.2.1 hr⟩
    by_cases hX : X i
    · simp only [ite_eq_left hX]
      exact Or.inl ⟨trivial, trivial, fun _ => hX.2.1⟩
    · simp only [ite_eq_right hX]
      rcases key' i hi hX with k | k
      · exact Or.inl ⟨by unfold hf; rw [k.1], by unfold ht; rw [k.1], k.2⟩
      · refine Or.inr ⟨k.1, hf m p a b i, h.half i hi, Or.inl rfl, k.2.1, hside i hi, ?_⟩
        unfold ht; rw [k.2.2]; rfl
  · exact fun i hi hX => ⟨⟨hX.2.2.1, hX.2.2.2.1⟩, fun h => h.2 hX.2.2.2.2.code,
      (shift i hi hX.1 hX.2.1 ⟨hX.2.2.1, hX.2.2.2.1⟩).1⟩
  · intro i hi hX
    rcases key' i hi hX with k | k
    · exact Or.inl k.1
    · refine Or.inr ?_
      rw [k.2.2, idx_grid _ (hrk i hi).1 (hrk i hi).2]
  · intro i hi hS
    have := hsh' i hi hS
    unfold Shows at hS ⊢; rwa [this] at hS

end Stage3

/-! ## The states without a leader, by index -/

section Index

open Classical

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i : Fin n}

/-- The index of the grid point of robot `i`; `0` if it is on none. -/
def ix (m : ℕ) (p : Config n) (a b i : Fin n) : ℕ := (numV n m).idx (pl m p a b i)
/-- The rank of robot `i` in its half. -/
def rnk (m : ℕ) (p : Config n) (a b i : Fin n) : ℕ := rk (body a b) (hf m p a b) (ht m p a b) i
/-- `View.mark` for `n` robots and `k` present colours. -/
def mrk (n m k x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x + 1 < (numV n m).I ∧ (numV n m).n < (numV n m).off x ∧ (numV n m).off x ≤ (numV n m).n + k then
    (numV n m).off x - (numV n m).n else 0

theorem mark_eq {D : View m} (hn : D.n = (numV n m).n) {k : ℕ} (hk : D.k = k) (x : ℕ) : D.mark x = mrk n m k x := by
  unfold View.mark mrk View.off; rw [I_num hn, hn, hk]

theorem mrk_big (hn : 0 < n) (hm : 0 < m) {k x : ℕ} (h : 0 < mrk n m k x) : n < x := by
  unfold mrk at h
  split_ifs at h with h1
  · obtain ⟨h2, -, h3, -⟩ := h1
    unfold View.off at h3
    rw [numV_n hn hm] at h3
    have := Nat.mod_le (x - 1) (2 * n)
    omega
  · exact absurd h (lt_irrefl _)

theorem rnk_facts (hn : 0 < n) (hm : 0 < m) (hi : i ∈ body a b) : 1 ≤ rnk m p a b i ∧ rnk m p a b i ≤ n ∧
    rnk m p a b i < (numV n m).I :=
  ⟨Nat.succ_pos _, rk_le' hi, (rk_le' hi).trans_lt (I_gt hn hm)⟩

/-- On the grid point of its rank, by height and by index. -/
theorem at_iff (hm : 0 < m) (hi : i ∈ body a b) :
    ht m p a b i = gh n m (rk (body a b) (hf m p a b) (ht m p a b) i) ↔ ix m p a b i = rnk m p a b i := by
  obtain ⟨h1, h2, h3⟩ := rnk_facts (p := p) i.pos hm hi
  constructor
  · intro h
    exact idx_eq h1 h3 (h.trans (show -(1 * Real.sin _) = _ by rw [one_mul]; rfl))
  · intro h
    have h4 := idx_spec (show 0 < (numV n m).idx (pl m p a b i) by unfold ix at h; rw [h]; exact h1)
    have h5 : (numV n m).idx (pl m p a b i) = rnk m p a b i := h
    rw [h5] at h4
    exact h4.2.trans (show _ = -(1 * Real.sin _) by rw [one_mul]; rfl)

/-- **On the grid no index is smaller than the rank.** -/
theorem rnk_le (hm : 0 < m) (hinj : ∀ i ∈ body a b, ∀ j ∈ body a b, hf m p a b i = hf m p a b j → ht m p a b i = ht m p a b j → i = j)
    (hx : ∀ j ∈ body a b, 0 < ix m p a b j) (hi : i ∈ body a b) : rnk m p a b i ≤ ix m p a b i := by
  have hlt : ∀ j ∈ body a b, ht m p a b i < ht m p a b j → ix m p a b j < ix m p a b i := fun j hj h => by
    by_contra h'
    obtain ⟨h1, h2⟩ := idx_spec (hx i hi)
    obtain ⟨h3, h4⟩ := idx_spec (hx j hj)
    unfold ht at h
    rcases (not_lt.1 h').lt_or_eq with h5 | h5
    · have := grid_lt (D := numV n m) hm 1 1 h5 h3.le
      change -(1 * Real.sin _) < -(1 * Real.sin _) at this
      rw [one_mul, one_mul] at this
      rw [h2, h4] at h
      exact lt_asymm h this
    · unfold ix at h5
      rw [h2, h4, h5] at h; exact lt_irrefl _ h
  have h1 : ((body a b).filter fun j => hf m p a b j = hf m p a b i ∧ ht m p a b i < ht m p a b j).card ≤
      (Finset.Ico 1 (ix m p a b i)).card := by
    refine Finset.card_le_card_of_injOn (fun j => ix m p a b j) (fun j hj => ?_) fun j hj j' hj' e => ?_
    · obtain ⟨j1, j2, j3⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨hx j j1, hlt j j1 j3⟩)
    · obtain ⟨j1, j2, j3⟩ := Finset.mem_filter.1 hj
      obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hj'
      refine hinj j j1 j' k1 (j2.trans k2.symm) ?_
      have e : (numV n m).idx (pl m p a b j) = (numV n m).idx (pl m p a b j') := e
      exact ((idx_spec (hx j j1)).2.trans (by rw [e])).trans (idx_spec (hx j' k1)).2.symm
  rw [Nat.card_Ico] at h1
  have := hx i hi
  show Rk _ _ _ _ _ ≤ _
  unfold Rk; omega

/-- The view of robot `i` in its own frame is that of the chart. -/
theorem chart_pl (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (ha : i ≠ a) (hb : i ≠ b) :
    chartOf col p i = rv (pl m p a b) col 1 i := by rw [chartOf_rv h hp htw ha hb, pl_hat h.diam]

theorem grid_pl (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) :
    Grid3 col p ↔ GW (numV n m) (pl m p a b) a b := by rw [grid3_iff h hp htw, pl_hat h.diam]

theorem world_pl (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) : SemiWorld (pl m p a b) col a b :=
  ThreeSectors.semi_pl (col a).pos h.diam hp htw h.onC

theorem lead_iff (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (ha : i ≠ a) (hb : i ≠ b) :
    (IsLead col p i ↔ (numV n m).Arc (pl m p a b i)) ∧
      (chartOf col p i).code (chartOf col p i).me = (numV n m).code (pl m p a b i) := by
  have H := world_pl (col := col) h hp htw
  have hR := numV_n a.pos (col a).pos
  unfold IsLead
  rw [chart_pl h hp htw ha hb]
  refine ⟨rv_arc H (Or.inl rfl) hR i, ?_⟩
  rw [code_num (rv_same H (Or.inl rfl) hR i)]
  exact code_refl (Or.inl rfl) _

/-- **The potential of `FourStates`, by indices and ranks.** -/
theorem psi_eq (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) :
    Psi5 col p = ((body a b).filter fun i => 0 < mrk n m (Finset.univ.image col).card (ix m p a b i)).card +
      ((body a b).filter fun i => ix m p a b i ≠ rnk m p a b i).card := by
  have H := world_pl (col := col) h hp htw
  have hR := numV_n a.pos (col a).pos
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hup : ∀ i, (∃ j, p i 1 < p j 1) ↔ i ∈ body a b := fun i => by
    rw [mem_body]
    constructor
    · rintro ⟨j, hj⟩
      have top : p j 1 ≤ p a 1 := by
        by_cases ja : j = a
        · rw [ja]
        by_cases jb : j = b
        · rw [jb, h.diam.level]
        exact (h.diam.below j ja jb).1.le
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [e] at hj; linarith
      · rw [e, ← h.diam.level] at hj; linarith
    · rintro ⟨ia, ib⟩; exact ⟨a, (h.diam.below i ia ib).1⟩
  have hidx : ∀ i ∈ body a b, (chartOf col p i).idx (chartOf col p i).me = ix m p a b i := fun i hi => by
    rw [chart_pl h hp htw (mem_body.1 hi).1 (mem_body.1 hi).2, idx_num (rv_same H h1 hR i)]
    exact idx_refl _ _
  unfold Psi5
  congr 1
  · refine congrArg Finset.card (Finset.ext fun i => ?_)
    rw [Finset.mem_filter, Finset.mem_filter, hup]
    refine ⟨fun ⟨_, hi, h2⟩ => ⟨hi, ?_⟩, fun ⟨hi, h2⟩ => ⟨Finset.mem_univ _, hi, ?_⟩⟩
    · rw [hidx i hi] at h2
      rwa [chart_pl h hp htw (mem_body.1 hi).1 (mem_body.1 hi).2, mark_eq (rv_same H h1 hR i) (world_k H.toUnitWorld _ _)] at h2
    · rw [hidx i hi]
      rwa [chart_pl h hp htw (mem_body.1 hi).1 (mem_body.1 hi).2, mark_eq (rv_same H h1 hR i) (world_k H.toUnitWorld _ _)]
  · refine congrArg Finset.card (Finset.ext fun i => ?_)
    rw [Finset.mem_filter, Finset.mem_filter, hup]
    have key : i ∈ body a b → 0 < ix m p a b i ∨ True → ((chartOf col p i).half.filter fun o => (chartOf col p i).me.2 < o.1.2).card + 1 =
        rnk m p a b i ∨ side (pl m p a b i) = 0 := fun hi _ => by
      by_cases h0 : side (pl m p a b i) = 0
      · exact Or.inr h0
      left
      rw [chart_pl h hp htw (mem_body.1 hi).1 (mem_body.1 hi).2]
      show _ = Rk _ _ _ _ _
      unfold Rk
      congr 1
      have hown : ownSide (refl 1 (pl m p a b i)) = side (pl m p a b i) := by
        rw [InnerPoint.refl_one]; unfold ownSide; rw [ite_eq_right h0]
      have : ((rv (pl m p a b) col 1 i).half.filter fun o => (rv (pl m p a b) col 1 i).me.2 < o.1.2) =
          ((body a b).filter fun j => hf m p a b j = hf m p a b i ∧ ht m p a b i < ht m p a b j).image
            fun j => (refl 1 (pl m p a b j), col j) := by
        ext o
        unfold View.half
        rw [Finset.mem_filter, Finset.mem_filter, rv_others H h1, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨j, j1, j2, j3, rfl⟩, h4⟩, h5⟩
          change (pl m p a b i).2 < (pl m p a b j).2 at h5
          refine ⟨j, Finset.mem_filter.2 ⟨mem_body.2 ⟨j2, j3⟩, ?_, h5⟩, rfl⟩
          rcases h4 with h4 | ⟨h4, -⟩
          · change side (refl 1 (pl m p a b j)) = ownSide (refl 1 (pl m p a b i)) at h4
            rwa [hown, InnerPoint.refl_one] at h4
          · exfalso
            change side (refl 1 (pl m p a b j)) = 0 at h4
            rw [InnerPoint.refl_one, side_zero] at h4
            have c1 : (pl m p a b j).1 ^ 2 + (pl m p a b j).2 ^ 2 = 1 := H.onC j
            have c2 : (pl m p a b i).1 ^ 2 + (pl m p a b i).2 ^ 2 = 1 := H.onC i
            have c3 := H.below j j2 j3
            rw [h4] at c1
            nlinarith [sq_nonneg (pl m p a b i).1]
        · rintro ⟨j, hj, rfl⟩
          obtain ⟨j1, j2, j3⟩ := Finset.mem_filter.1 hj
          refine ⟨⟨⟨j, fun e => ?_, (mem_body.1 j1).1, (mem_body.1 j1).2, rfl⟩, Or.inl ?_⟩, j3⟩
          · rw [e] at j3; exact lt_irrefl _ j3
          · show side (refl 1 (pl m p a b j)) = ownSide (refl 1 (pl m p a b i))
            rw [hown, InnerPoint.refl_one]; exact j2
      rw [this, Finset.card_image_of_injective]
      intro j j' e
      exact H.inj (InnerPoint.refl_inj h1 (congrArg Prod.fst e))
    -- in the middle column a robot is on no grid point
    have mid : side (pl m p a b i) = 0 → ix m p a b i = 0 := fun h0 => by
      by_contra h2
      exact grid_off_axis (H.onC i) (Nat.pos_of_ne_zero h2) (side_zero.1 h0)
    refine ⟨fun ⟨_, hi, h2⟩ => ⟨hi, ?_⟩, fun ⟨hi, h2⟩ => ⟨Finset.mem_univ _, hi, ?_⟩⟩
    · rw [hidx i hi] at h2
      rcases key hi (Or.inr trivial) with h3 | h3
      · rwa [h3] at h2
      · rw [mid h3]; exact fun e => absurd (e ▸ Nat.succ_pos _ : 0 < 0) (lt_irrefl _)
    · rw [hidx i hi]
      rcases key hi (Or.inr trivial) with h3 | h3
      · rwa [h3]
      · rw [mid h3]; omega

end Index

/-! ## From the semicircle to the next grid state -/

section Again

open Classical

variable {n m : ℕ} {col : Fin n → Fin m} {a b : Fin n} {St : StepRule} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}

/-- **All are on the semicircle again**, in the state `q`, after a leaderless grid state `p`.  A robot that has moved is on no grid
point.  Of the robots that were on the grid point of their rank all but those of `Ex` are in their half, not lower than before,
with the same robots above them, and all other robots of the half are below that grid point.  Some robot has moved that was not on
the grid point of its rank. -/
structure Entry (m : ℕ) (p q : Config n) (a b : Fin n) (Ex : Finset (Fin n)) : Prop where
  stg : Stg m q a b
  small : Ex.card ≤ 4
  shown : ∀ i ∈ body a b, Shows m q a b i → i ∈ Ex
  moved : ∀ i ∈ body a b, pl m q a b i = pl m p a b i ∨ ix m q a b i = 0
  exc : ∀ i ∈ Ex, ix m q a b i = 0
  up : ∀ i ∈ body a b, i ∉ Ex → ix m p a b i = rnk m p a b i → hf m q a b i = hf m p a b i ∧ ht m p a b i ≤ ht m q a b i
  above : ∀ i ∈ body a b, i ∉ Ex → ix m p a b i = rnk m p a b i → ∀ k ∈ body a b, hf m p a b k = hf m p a b i →
    ht m p a b i < ht m p a b k → hf m q a b k = hf m q a b i ∧ ht m q a b i < ht m q a b k
  below : ∀ i ∈ body a b, i ∉ Ex → ix m p a b i = rnk m p a b i → ∀ k ∈ body a b, k ≠ i → hf m q a b k = hf m q a b i →
    ¬ (hf m p a b k = hf m p a b i ∧ ht m p a b i < ht m p a b k) → ht m q a b k < ht m p a b i
  late : ∃ i ∈ body a b, ix m p a b i ≠ rnk m p a b i ∧ ix m q a b i = 0

variable {p q : Config n} {Ex : Finset (Fin n)}

theorem Entry.rnk_eq (E : Entry m p q a b Ex) {i : Fin n} (hi : i ∈ body a b) (hE : i ∉ Ex)
    (h : ix m p a b i = rnk m p a b i) : rnk m q a b i = rnk m p a b i := by
  unfold rnk rk Rk
  congr 2
  refine Finset.filter_congr fun k hk => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => E.above i hi hE h k hk h1 h2⟩
  by_contra h3
  have h4 := E.below i hi hE h k hk (fun e => by rw [e] at h2; exact lt_irrefl _ h2) h1 h3
  linarith [(E.up i hi hE h).2]

/-- **From all on the semicircle to the next grid state, with the time paid by the potential**, for every rule that is the third
revision on full semicircles. -/
theorem entry_ends (hS : OnCircle3 St) (hr : Run St col σ c) (h2 : TwoColours col) (hab : col a = col b) {t r0 : ℕ}
    (h0 : Ring (c t) a b) (hx : ∀ i ∈ body a b, 0 < ix m (c t) a b i) (E : Entry m (c t) (c r0) a b Ex)
    (hT : Within σ 3 t r0) : ∃ u, t ≤ u ∧ ((Led5 n m col (c u) ∧ Within σ (20 * (Psi5 col (c t) + 1)) t u) ∨
      (Unled5 n m col (c u) ∧ Psi5 col (c u) < Psi5 col (c t) ∧
        Within σ (20 * (Psi5 col (c t) - Psi5 col (c u))) t u)) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have htw := hr.twice
  have hI := I_gt hn hm
  have hgm : ∀ r r', r < r' → r' ≤ n → gh n m r' < gh n m r := fun r r' h h' => grid_lt hm 1 1 h (h'.trans hI.le)
  have hg1 : ∀ r ≤ n, -1 < gh n m r := fun r h => by
    have := grid_lt (D := numV n m) hm 1 1 (h.trans_lt hI) le_rfl
    rwa [grid_bottom hm] at this
  obtain ⟨i0, i01, i02, i03⟩ := E.late
  let G : ℕ → Prop := fun r => Grid3 col (c r)
  -- the state as long as the grid test fails
  have hstg : ∀ d, (∀ r, r0 ≤ r → r < r0 + d → ¬ G r) → Stg m (c (r0 + d)) a b := fun d => by
    induction d with
    | zero => intro _; exact E.stg
    | succ d ih =>
      intro h
      have h1 := ih fun r a b => h r a (by omega)
      obtain ⟨s, hs, e⟩ := hS.step hr h1.ring
      exact (stage_round htw h2 hs (hr.inj _) h1 (h _ (by omega) (by omega)) e).1
  have hex : ∀ r, ∃ X : Fin n → Prop, Stg m (c r) a b → ¬ G r →
      Rd (body a b) (gh n m) (σ r) (hf m (c r) a b) (ht m (c r) a b) (hf m (c (r + 1)) a b) (ht m (c (r + 1)) a b) X ∧
      (∀ i ∈ body a b, X i → Shows m (c r) a b i ∧ ¬ Shows m (c (r + 1)) a b i ∧ ix m (c (r + 1)) a b i = 0) ∧
      (∀ i ∈ body a b, ¬ X i → pl m (c (r + 1)) a b i = pl m (c r) a b i ∨
        ix m (c (r + 1)) a b i = rnk m (c r) a b i) ∧
      ∀ i ∈ body a b, Shows m (c (r + 1)) a b i → Shows m (c r) a b i := fun r => by
    by_cases h : Stg m (c r) a b ∧ ¬ G r
    · obtain ⟨s, hs, e⟩ := hS.step hr h.1.ring
      obtain ⟨-, X, hX⟩ := stage_round htw h2 hs (hr.inj _) h.1 h.2 e
      exact ⟨X, fun _ _ => hX⟩
    · exact ⟨fun _ => False, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Q hQ using hex
  let Z : ℕ → ℕ := fun r => ((body a b).filter (Shows m (c r) a b)).card
  let L : ℕ → Finset (Fin n) := fun r => (body a b).filter fun i => ix m (c r) a b i ≠ rnk m (c r) a b i
  have hLd : ∀ r, ((body a b).filter fun i => ht m (c r) a b i ≠
      gh n m (rk (body a b) (hf m (c r) a b) (ht m (c r) a b) i)) = L r := fun r =>
    Finset.filter_congr fun i hi => not_congr (at_iff hm hi)
  -- what holds before the grid is reached
  have pre : ∀ T, (∀ r, r0 ≤ r → r < T → ¬ G r) → (∀ r, r0 ≤ r → r ≤ T → Stg m (c r) a b) ∧
      (∀ r, r0 ≤ r → r < T → Rd (body a b) (gh n m) (σ r) (hf m (c r) a b) (ht m (c r) a b) (hf m (c (r + 1)) a b)
        (ht m (c (r + 1)) a b) (Q r)) ∧
      (∀ r, r0 ≤ r → r < T → Z (r + 1) + ((body a b).filter (Q r)).card ≤ Z r) ∧
      (∀ r, r0 ≤ r → r < T → ∃ i ∈ body a b, ht m (c r) a b i ≠
        gh n m (rk (body a b) (hf m (c r) a b) (ht m (c r) a b) i)) := by
    intro T hT
    have h1 : ∀ r, r0 ≤ r → r ≤ T → Stg m (c r) a b := fun r r1 r2 => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le r1
      exact hstg d fun r a b => hT r a (by omega)
    refine ⟨h1, fun r r1 r2 => (hQ r (h1 r r1 r2.le) (hT r r1 r2)).1, fun r r1 r2 => ?_, fun r r1 r2 => ?_⟩
    · obtain ⟨-, k1, -, k3⟩ := hQ r (h1 r r1 r2.le) (hT r r1 r2)
      have hd : Disjoint ((body a b).filter (Shows m (c (r + 1)) a b)) ((body a b).filter (Q r)) :=
        Finset.disjoint_filter.2 fun i hi h h' => (k1 i hi h').2.1 h
      show Finset.card _ + _ ≤ Finset.card _
      rw [← Finset.card_union_of_disjoint hd]
      refine Finset.card_le_card fun i hi => ?_
      rcases Finset.mem_union.1 hi with h | h
      · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h; exact Finset.mem_filter.2 ⟨h4, k3 i h4 h5⟩
      · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h; exact Finset.mem_filter.2 ⟨h4, (k1 i h4 h5).1⟩
    · by_contra h
      push Not at h
      have hs := h1 r r1 r2.le
      refine hT r r1 r2 ((grid3_hat hs.ring (hr.inj r) htw).2
        (grid_of_atT (hat_ring hm hs.ring) (hat_inj hm hs.ring (hr.inj r)) htw fun i hi => ?_))
      have e1 : halfOf (hat m (c r) a b) a b = hf m (c r) a b := by funext j; unfold halfOf hf; rw [pl_hat hs.ring.diam]
      have e2 : heightOf (hat m (c r) a b) a b = ht m (c r) a b := by funext j; unfold heightOf ht; rw [pl_hat hs.ring.diam]
      rw [e1, e2]
      exact ⟨by rcases hs.half i hi with h | h <;> rw [h] <;> norm_num, h i hi⟩
  have hsm : ∀ T, (∀ r, r0 ≤ r → r ≤ T → Stg m (c r) a b) → ∀ r, r0 ≤ r → r ≤ T →
      Semi (body a b) (hf m (c r) a b) (ht m (c r) a b) ∧ ∀ i ∈ body a b, hf m (c r) a b i = 1 ∨ hf m (c r) a b i = -1 :=
    fun T h r r1 r2 => ⟨(h r r1 r2).semi (hr.inj r) htw, (h r r1 r2).half⟩
  -- the grid is reached, for the first time at `u`
  have hexu : ∃ u, r0 ≤ u ∧ G u := by
    by_contra hno
    push Not at hno
    obtain ⟨T, hT'⟩ := exists_epochsBetween hr.ssync.2 ((L r0).card + Z r0 + 1) r0
    obtain ⟨p1, p2, p3, p4⟩ := pre T fun r a _ => hno r a
    have := stage_time hgm hn hg1 _ r0 T hT' p2 p3 p4 (hsm T p1)
    rw [hLd, hLd] at this
    omega
  obtain ⟨u, ⟨u1, u2⟩, u3⟩ : ∃ u, (r0 ≤ u ∧ G u) ∧ ∀ r, r0 ≤ r → r < u → ¬ G r :=
    ⟨Nat.find hexu, Nat.find_spec hexu, fun r r1 r2 r3 => Nat.find_min hexu r2 ⟨r1, r3⟩⟩
  obtain ⟨p1, p2, p3, p4⟩ := pre u u3
  have hsu := p1 u u1 le_rfl
  -- a robot that has moved is on the grid only at an index not above its rank
  have inv : ∀ d, r0 + d ≤ u → ∀ i ∈ body a b, ix m (c (r0 + d)) a b i = 0 ∨
      ix m (c (r0 + d)) a b i ≤ rnk m (c (r0 + d)) a b i ∨
      (pl m (c (r0 + d)) a b i = pl m (c t) a b i ∧ ix m (c t) a b i ≠ rnk m (c t) a b i ∧ i ≠ i0) := fun d => by
    induction d with
    | zero =>
      intro _ i hi
      rcases E.moved i hi with h | h
      · refine Or.inr ?_
        have hix : ix m (c r0) a b i = ix m (c t) a b i := by unfold ix; rw [h]
        have hpos := hx i hi
        by_cases hl : ix m (c t) a b i = rnk m (c t) a b i
        · have hE : i ∉ Ex := fun h' => by have := E.exc i h'; omega
          refine Or.inl ?_
          show ix m (c r0) a b i ≤ rnk m (c r0) a b i
          rw [hix, E.rnk_eq hi hE hl, hl]
        · refine Or.inr ⟨h, hl, fun e => ?_⟩
          rw [e] at hix hpos; omega
      · exact Or.inl h
    | succ d ih =>
      intro hd i hi
      have R := p2 (r0 + d) (by omega) (by omega)
      obtain ⟨-, k1, k2, -⟩ := hQ (r0 + d) (p1 _ (by omega) (by omega)) (u3 _ (by omega) (by omega))
      by_cases hX : Q (r0 + d) i
      · exact Or.inl (k1 i hi hX).2.2
      have hmon : rnk m (c (r0 + d)) a b i ≤ rnk m (c (r0 + d + 1)) a b i := R.rk_mono hgm hi hX
      rcases k2 i hi hX with h | h
      · have e : ix m (c (r0 + d + 1)) a b i = ix m (c (r0 + d)) a b i := by unfold ix; rw [h]
        rcases ih (by omega) i hi with h' | h' | h'
        · exact Or.inl (e.trans h')
        · refine Or.inr (Or.inl ?_)
          show ix m (c (r0 + d + 1)) a b i ≤ rnk m (c (r0 + d + 1)) a b i
          rw [e]; exact h'.trans hmon
        · exact Or.inr (Or.inr ⟨h.trans h'.1, h'.2⟩)
      · refine Or.inr (Or.inl ?_)
        show ix m (c (r0 + d + 1)) a b i ≤ rnk m (c (r0 + d + 1)) a b i
        rw [h]; exact hmon
  have invu : ∀ i ∈ body a b, ix m (c u) a b i = 0 ∨ ix m (c u) a b i ≤ rnk m (c u) a b i ∨
      (pl m (c u) a b i = pl m (c t) a b i ∧ ix m (c t) a b i ≠ rnk m (c t) a b i ∧ i ≠ i0) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le u1
    exact inv d le_rfl
  -- the time
  have time : ∀ K T, EpochsBetween σ K r0 T → T < u → K ≤ (L t).card + 9 ∧
      ((∀ i ∈ body a b, 0 < ix m (c u) a b i) → K + (L u).card ≤ (L t).card + 9) := by
    intro K T hKT hTu
    have hrT := hKT.le
    obtain ⟨q1, q2, q3, q4⟩ := pre T fun r a b => u3 r a (b.trans hTu)
    have hZ0 : Z r0 ≤ 4 := (Finset.card_le_card fun i hi => E.shown i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2).trans E.small
    let A0 : Finset (Fin n) := (body a b).filter fun i => i ∉ Ex ∧ ix m (c t) a b i = rnk m (c t) a b i
    have hA0 : (body a b \ A0).card ≤ (L t).card + 4 := by
      refine (Finset.card_le_card (t := L t ∪ Ex) fun i hi => ?_).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left E.small _))
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
      by_cases h3 : i ∈ Ex
      · exact Finset.mem_union_right _ h3
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, fun h4 => h2 (Finset.mem_filter.2 ⟨h1, h3, h4⟩)⟩)
    have hret : ∀ i ∈ A0, ht m (c r0) a b i = gh n m (rk (body a b) (hf m (c r0) a b) (ht m (c r0) a b) i) ∨
        Ret (body a b) (gh n m) (hf m (c r0) a b) (ht m (c r0) a b) i := by
      intro i hi
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hi
      have h4 := E.rnk_eq h1 h2 h3
      have h5 := (at_iff (p := c t) hm h1).2 h3
      have h6 := E.up i h1 h2 h3
      change _ = gh n m (rnk m (c t) a b i) at h5
      unfold Ret
      change _ = gh n m (rnk m (c r0) a b i) ∨ gh n m (rnk m (c r0) a b i) < _ ∧ ∀ k ∈ _, _ → _ → _ ∨ _ < gh n m (rnk m (c r0) a b i)
      rw [h4, ← h5]
      rcases h6.2.eq_or_lt with h7 | h7
      · exact Or.inl h7.symm
      · refine Or.inr ⟨h7, fun k k1 k2 k3 => ?_⟩
        by_cases h8 : hf m (c t) a b k = hf m (c t) a b i ∧ ht m (c t) a b i < ht m (c t) a b k
        · exact Or.inl (E.above i h1 h2 h3 k k1 h8.1 h8.2).2
        · exact Or.inr (E.below i h1 h2 h3 k k1 k2 k3 h8)
    have hLu : ∀ r, r0 ≤ r → r ≤ u → L u ⊆ L r := fun r r1 r2 => by
      have := (late_mono hgm r2 (fun x a b => p2 x (r1.trans a) b) fun x a b => p3 x (r1.trans a) b).1
      rwa [hLd, hLd] at this
    cases K with
    | zero =>
      refine ⟨by omega, fun hpos => ?_⟩
      have : L u ⊆ L t := fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
        have h3 := rnk_le hm (hsu.semi (hr.inj u) htw).inj hpos h1
        rcases invu i h1 with h | h | h
        · exact absurd h (hpos i h1).ne'
        · exact absurd (le_antisymm h h3) h2
        · exact Finset.mem_filter.2 ⟨h1, h.2.1⟩
      have := Finset.card_le_card this
      omega
    | succ K =>
      obtain ⟨v, hv, hK⟩ := hKT
      have hvT := hK.le
      have k1 := ret_epoch hgm hv (fun r a b => q2 r a (b.trans_le hvT)) (fun r a b => q3 r a (b.trans_le hvT))
        (Finset.filter_subset _ _) hret
      have k2 := stage_time hgm hn hg1 K v T hK (fun r a b => q2 r (hv.1.trans a) b) (fun r a b => q3 r (hv.1.trans a) b)
        (fun r a b => q4 r (hv.1.trans a) b) fun r a b => hsm T q1 r (hv.1.trans a) b
      rw [hLd] at k1; rw [hLd, hLd] at k2
      change _ ≤ (body a b \ A0).card + _ at k1
      have k3 := Finset.card_le_card (hLu T hrT hTu.le)
      constructor
      · omega
      · intro _; omega
  -- the state at `u`
  have hGu := (grid_pl hsu.ring (hr.inj u) htw).1 u2
  have hG5 : Grid5 n m col (c u) := ⟨h2, u2, (gw_sameExt3 hsu.ring (by rw [pl_hat hsu.ring.diam]; exact hGu) hab).1⟩
  have hP0 := psi_eq h0 (hr.inj t) htw
  have hPu := psi_eq hsu.ring (hr.inj u) htw
  refine ⟨u, hT.1.trans u1, ?_⟩
  have fin : ∀ K, ((L t).card + 9 < K - 3 ∨ ((∀ i ∈ body a b, 0 < ix m (c u) a b i) ∧ (L t).card + 9 < K - 3 + (L u).card)) →
      3 ≤ K → Within σ K t u := by
    intro K hK h3K
    refine ⟨hT.1.trans u1, fun T hT' => ?_⟩
    by_contra hlt
    rw [show K = 3 + (K - 3) by omega] at hT'
    obtain ⟨w, w1, w2⟩ := Counting.epochsBetween_split hT'
    have := time (K - 3) T (epochsBetween_start (hT.2 w w1) w2) (not_le.1 hlt)
    rcases hK with hK | ⟨hK, hK'⟩
    · omega
    · have := this.2 hK; omega
  by_cases hl : ∃ i ∈ body a b, (numV n m).Arc (pl m (c u) a b i)
  · obtain ⟨i, hi, hA⟩ := hl
    obtain ⟨ia, ib⟩ := mem_body.1 hi
    refine Or.inl ⟨⟨hG5, a, b, hsu.ring.diam, ⟨i, ia, ib, (lead_iff hsu.ring (hr.inj u) htw ia ib).1.2 hA⟩, Or.inl ?_⟩, fin _ (Or.inl ?_) (by omega)⟩
    · intro j ja jb hj
      obtain ⟨j1, j2⟩ := lead_iff (col := col) hsu.ring (hr.inj u) htw ja jb
      rw [j2]
      exact hsu.quiet j (mem_body.2 ⟨ja, jb⟩) (j1.1 hj)
    · rw [hP0]
      show (L t).card + 9 < 20 * (_ + (L t).card + 1) - 3
      omega
  · push Not at hl
    have hpos : ∀ i ∈ body a b, 0 < ix m (c u) a b i := fun i hi =>
      (hGu.2 i (mem_body.1 hi).1 (mem_body.1 hi).2).resolve_left (hl i hi)
    have hold : ∀ i ∈ body a b, ix m (c u) a b i ≠ rnk m (c u) a b i → pl m (c u) a b i = pl m (c t) a b i ∧
        ix m (c t) a b i ≠ rnk m (c t) a b i ∧ i ≠ i0 := fun i hi h => by
      have h3 := rnk_le hm (hsu.semi (hr.inj u) htw).inj hpos hi
      rcases invu i hi with h' | h' | h'
      · exact absurd h' (hpos i hi).ne'
      · exact absurd (le_antisymm h' h3) h
      · exact h'
    have hLlt : (L u).card < (L t).card := Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, (hold i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2).2.1⟩).2
      ⟨i0, Finset.mem_filter.2 ⟨i01, i02⟩, fun h => (hold i0 i01 (Finset.mem_filter.1 h).2).2.2 rfl⟩)
    have hMle : ((body a b).filter fun i => 0 < mrk n m (Finset.univ.image col).card (ix m (c u) a b i)).card ≤
        ((body a b).filter fun i => 0 < mrk n m (Finset.univ.image col).card (ix m (c t) a b i)).card := by
      refine Finset.card_le_card fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      have h3 := mrk_big hn hm h2
      have h4 := hold i h1 fun e => by have := (rnk_facts (p := c u) hn hm h1).2.1; omega
      have e : ix m (c u) a b i = ix m (c t) a b i := by unfold ix; rw [h4.1]
      exact Finset.mem_filter.2 ⟨h1, by rw [← e]; exact h2⟩
    have hP0' : Psi5 col (c t) = _ + (L t).card := hP0
    have hPu' : Psi5 col (c u) = _ + (L u).card := hPu
    refine Or.inr ⟨⟨hG5, a, b, hsu.ring.diam, fun i ia ib h => hl i (mem_body.2 ⟨ia, ib⟩)
      ((lead_iff hsu.ring (hr.inj u) htw ia ib).1.1 h)⟩, by rw [hP0', hPu']; omega, fin _ (Or.inr ⟨hpos, ?_⟩) ?_⟩
    · rw [hP0', hPu']; omega
    · rw [hP0', hPu']; omega

end Again

/-! ## The first round after a leaderless grid state: what one robot does -/

section First

open Classical

variable {n m : ℕ} {R : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i j : Fin n}

/-- Somebody is marked. -/
def Mk (R : View m) (w : Fin n → ℝ × ℝ) (B : Finset (Fin n)) : Prop := ∃ j ∈ B, 0 < R.mark (R.idx (w j))

/-- Robot `i` skips robot `j`: somebody is marked, and `j` is the only unsorted robot that `i` sees. -/
def SkipP (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (i j : Fin n) : Prop :=
  Mk R w B ∧ ¬ R.Sorted (w j, col j) ∧ ∀ j' ∈ B, j' ≠ i → ¬ R.Sorted (w j', col j') → j' = j

/-- **Robot `i` signals**: its view is no legal one, and it skips every lower robot. -/
structure Sig (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (i : Fin n) : Prop where
  mem : i ∈ B
  bad : (∀ j ∈ B, j ≠ i → R.Sorted (w j, col j)) → Mk R w B → ¬ R.Slot (R.idx (w i))
  low : ∀ j ∈ B, j ≠ i → (w j).2 < (w i).2 → SkipP R w col B i j

/-- **The place `v` to which a robot `i` that signals goes.** -/
structure Sgn (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (i : Fin n) (v : ℝ × ℝ) : Prop where
  arc : R.Arc v
  low : Low v
  half : side v = 1 ∨ side v = -1
  own : (∃ j ∈ B, j ≠ i ∧ (w j).2 = (w i).2 ∧ ¬ SkipP R w col B i j) → side v = side (w i)
  quiet : R.Quiet (R.code v) → R.code v = 1 ∧ ¬ Mk R w B ∧ ∀ j ∈ B, j ≠ i → R.Sorted (w j, col j)
  mute : ¬ Mk R w B → (∃ j ∈ B, j ≠ i ∧ (w j).2 = (w i).2) →
    (∀ j ∈ B, j ≠ i → side (w j) = side (w i) → R.Sorted (w j, col j)) → R.code v = 0 ∨ R.code v = 1

variable (W : Wd R w col B a b) (hab : col a = col b) (hn : ∀ x ∈ B, ¬ R.Arc (w x))

include W hn in
theorem ipos (hj : j ∈ B) : 0 < R.idx (w j) := (W.grid.2 j hj).resolve_left (hn j hj)

include W hn in
/-- A larger index is a lower place. -/
theorem lower_of (hi : i ∈ B) (hj : j ∈ B) (h : R.idx (w i) < R.idx (w j)) : (w j).2 < (w i).2 := by
  obtain ⟨h1, h2⟩ := idx_spec (ipos W hn hi)
  obtain ⟨h3, h4⟩ := idx_spec (ipos W hn hj)
  have := grid_lt (D := R) W.hm 1 1 h h3.le
  rwa [grid_snd, grid_snd, ← h2, ← h4] at this

include W hn in
theorem side_ne' (hi : i ∈ B) (hj : j ∈ B) (hij : j ≠ i) (h : (w j).2 = (w i).2) : side (w j) = -side (w i) := by
  have h1 := W.side_pm hi (hn i hi)
  have h2 := W.side_pm hj (hn j hj)
  have h3 : side (w j) ≠ side (w i) := fun h' => hij (W.inj j hj i hi (place_eq (W.onC j hj) (W.onC i hi) h' h))
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h3 ⊢ <;> first | exact absurd rfl h3 | norm_num

theorem mark_slot {x : ℕ} (h : 0 < R.mark x) : R.Slot x ∧ ¬ R.Plain x := by
  refine ⟨Or.inr h, fun h' => ?_⟩
  unfold View.mark at h
  split_ifs at h with h1
  · exact absurd h'.2.2 (not_le.2 h1.2.2.1)
  · exact lt_irrefl _ h

theorem mark_big {x : ℕ} (h : 0 < R.mark x) : R.n < x := by
  unfold View.mark at h
  split_ifs at h with h1
  · obtain ⟨h2, -, h3, -⟩ := h1
    unfold View.off at h3
    have := Nat.mod_le (x - 1) (2 * R.n)
    omega
  · exact absurd h (lt_irrefl _)

theorem small_slot (hm : 0 < m) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ R.n) (h3 : 2 ≤ R.n) : R.Slot x := by
  refine Or.inl ⟨h1, ?_, ?_⟩
  · have : 2 * R.n * 1 ≤ 2 * R.n * m := Nat.mul_le_mul_left _ hm
    unfold View.I; omega
  · unfold View.off
    have : (x - 1) % (2 * R.n) ≤ x - 1 := Nat.mod_le _ _
    omega

section Robot

variable {E : View m} {s : ℝ} (F : Fr R w col B a b E s i) {g : Prop}
include F W hab hn

theorem legit_iff (hg : g) (hi : i ∈ B) : Legit3 E g ↔
    (∀ j ∈ B, j ≠ i → R.Sorted (w j, col j)) ∧ R.Slot (R.idx (w i)) ∧ Mk R w B := by
  have hA : ¬ E.Arc E.me := by rw [F.me]; exact fun h => hn i hi (F.arc.1 h)
  have hN : ¬ E.arcs.Nonempty := fun h => by obtain ⟨j, j1, -, j3⟩ := F.arcs_ne.1 h; exact hn j j1 j3
  have hC : OnC E.me := by
    obtain ⟨a', b', -, H⟩ := F.rd; rw [H.me]; exact H.onC i hi
  have hM := Wd.marked_iff F hi (W.onC i hi) hn
  unfold Legit3
  rw [ite_eq_right (not_or.2 ⟨hA, hN⟩), F.othersOK W hab]
  constructor
  · rintro ⟨h1, h2, -, h3⟩
    refine ⟨fun j hj hji => h1 j hj hji (hn j hj), ?_, ?_⟩
    · rcases h2 with h2 | ⟨-, h2⟩ | ⟨h2, -⟩
      · exact absurd h2 hA
      · rwa [F.me, F.idx, F.slot] at h2
      · exact absurd hC h2
    · rcases h3 with h3 | h3 | h3
      · rw [F.inner] at h3; exact absurd h3 Finset.not_nonempty_empty
      · exact absurd hC h3
      · exact hM.1 h3
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun j hj hji _ => h1 j hj hji, Or.inr (Or.inl ⟨hC, by rw [F.me, F.idx, F.slot]; exact h2⟩), hg,
      Or.inr (Or.inr (hM.2 h3))⟩

theorem skip_iff (hi : i ∈ B) (hj : j ∈ B) : Skip3 E (refl s (w j), col j) ↔ SkipP R w col B i j := by
  unfold Skip3 SkipP
  rw [Wd.marked_iff F hi (W.onC i hi) hn, F.sorted hab]
  constructor
  · rintro ⟨h1, -, -, h2, h3⟩
    refine ⟨h1, h2, fun j' j1 j2 j3 => ?_⟩
    have := h3 _ (F.onW.2 ⟨j', j1, j2, hn j' j1, rfl⟩) fun h => j3 ((F.sorted hab _).1 h)
    exact W.inj j' j1 j hj (InnerPoint.refl_inj F.hs (congrArg Prod.fst this))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, F.inner, F.ends.2 hab, h2, fun o ho ho' => ?_⟩
    obtain ⟨j', j1, j2, -, rfl⟩ := F.onW.1 ho
    rw [h3 j' j1 j2 fun h => ho' ((F.sorted hab _).2 h)]

omit W in
/-- **The three outcomes of the signalling procedure for a robot that is no leader.** -/
theorem cmd2_new (hi : i ∈ B) (two : Prop) :
    (∃ e k, CanCmd2 E two e k ∧ cmd2 E two = E.codePt e (task2 E e k)) ∨
    ((¬ ∃ k, ∃ e, CanCmd2 E two e k) ∧ (∃ o ∈ E.onW, ¬ E.Sorted o) ∧ cmd2 E two = E.nothing (ownSide E.me)) ∨
    ((¬ ∃ k, ∃ e, CanCmd2 E two e k) ∧ (∀ o ∈ E.onW, E.Sorted o) ∧ cmd2 E two = E.codePt (ownSide E.me) 1) := by
  have hK : ¬ Keep2 E two := fun hK => hn i hi (F.arc.1 (by rw [← F.me]; exact hK.1))
  have hS := F.ends.2 hab
  unfold cmd2
  rw [ite_eq_right hK]
  split_ifs with h2 h3 h4
  · exact Or.inl ⟨_, _, h3, rfl⟩
  · obtain ⟨s', hs⟩ := Nat.find_spec h2
    have e : s' = -ownSide E.me := by
      have h5 : s' ≠ ownSide E.me := fun h => h3 (h ▸ hs)
      rcases hs.2.2.1 with h | h <;> rcases ownSide_pm E.me with h' | h' <;>
        first | exact absurd (h.trans h'.symm) h5 | (rw [h, h']; norm_num) | rw [h, h']
    rw [e] at hs
    exact Or.inl ⟨_, _, hs, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, h4.resolve_left (not_not.2 hS), rfl⟩)
  · refine Or.inr (Or.inr ⟨h2, fun o ho => ?_, rfl⟩)
    by_contra h; exact h4 (Or.inr ⟨o, ho, h⟩)

/-- **The place where a new leader shows its code.** -/
theorem sgn_of (S : Sig R w col B i) {two : Prop}
    (h2 : two ↔ ∃ j ∈ B, j ≠ i ∧ (w j).2 = (w i).2 ∧ ¬ SkipP R w col B i j) : Sgn R w col B i (refl s (cmd2 E two)) := by
  have hi := S.mem
  have hm := W.hm
  obtain ⟨a', b', -, H⟩ := id F.rd
  have hsm := W.side_pm hi (hn i hi)
  have hse : side (refl s (w i)) = 1 ∨ side (refl s (w i)) = -1 := by
    rw [side_refl F.hs]; rcases F.hs with h | h <;> rcases hsm with h' | h' <;> rw [h, h'] <;> norm_num
  have hown : ownSide (refl s (w i)) = side (refl s (w i)) := by
    unfold ownSide; exact ite_eq_right (by rcases hse with h | h <;> rw [h] <;> norm_num)
  have hme := F.me
  have hS := F.ends.2 hab
  have hcode : R.code (refl s (cmd2 E two)) = E.code (cmd2 E two) := by rw [code_refl F.hs, code_num F.hn]
  have hall : (∀ o ∈ E.onW, E.Sorted o) ↔ ∀ j ∈ B, j ≠ i → R.Sorted (w j, col j) :=
    ⟨fun h j j1 j2 => (F.sorted hab _).1 (h _ (F.onW.2 ⟨j, j1, j2, hn j j1, rfl⟩)), fun h o ho => by
      obtain ⟨j, j1, j2, -, rfl⟩ := F.onW.1 ho; exact (F.sorted hab _).2 (h j j1 j2)⟩
  have hsk : ∀ x : ℝ, side (refl s (w i)) = x ↔ side (w i) = s * x := fun x => by
    rw [side_refl F.hs]; rcases F.hs with rfl | rfl <;> constructor <;> intro h <;> linarith
  obtain ⟨c1, c2, c3, -⟩ : E.Arc (cmd2 E two) ∧ Target (cmd2 E two) ∧ (two → side (cmd2 E two) = ownSide (refl s (w i))) ∧ True := by
    rcases H.cmd2_spec hm two with h | h
    · exact absurd h (ThreeWaiting.cmd2_arc H hm (fun h => hn i hi (F.arc.1 h)) two)
    · exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩
  have hlow : Low (cmd2 E two) := by
    refine ⟨c2.onC, ?_⟩
    obtain ⟨e, -, r, h1, h2, h3⟩ := c2
    have := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
    rw [h3]; simpa [polar] using this
  -- the outcomes
  have cmdcode : ∀ e k, CanCmd2 E two e k → side (E.codePt e (task2 E e k)) = e ∧
      (∃ k' t, E.code (E.codePt e (task2 E e k)) = E.mv k' t) := by
    rintro e k ⟨k1, k2, he, -, k4⟩
    obtain ⟨x, -, -, -, -, ⟨t, t1, t2⟩, -⟩ := H.task2_spec hm k4
    have hlt : task2 E e k < E.G := by rw [t2]; exact mv_lt k2 t1
    obtain ⟨-, -, d3, d4⟩ := Reads.codePt_spec (E := E) hm he hlt
    exact ⟨d3, k, t, d4.trans t2⟩
  have hnew := cmd2_new hab hn F hi two
  have hsd : side (cmd2 E two) = 1 ∨ side (cmd2 E two) = -1 := by
    rcases hnew with ⟨e, k, h1, h2⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · rw [h2, (cmdcode e k h1).1]; exact h1.2.2.1
    · rw [h]
      rcases H.nothing_spec hm (ownSide_pm E.me) with h' | h'
      · exact absurd (h.trans h') (ThreeWaiting.cmd2_arc H hm (fun h => hn i hi (F.arc.1 h)) two)
      · rw [h'.2.2.1]; exact ownSide_pm _
    · rw [h, side_codePt hm (ownSide_pm _) (Reads.small_lt_G (by omega))]; exact ownSide_pm _
  refine ⟨by rw [arc_refl F.hs, ← arc_num F.hn]; exact c1, low_refl F.hs hlow, ?_, fun h => ?_, fun hq => ?_, fun hM hj hsort => ?_⟩
  · rw [side_refl F.hs]; rcases F.hs with h | h <;> rcases hsd with h' | h' <;> rw [h, h'] <;> norm_num
  · rw [side_refl F.hs, c3 (h2.2 h), hown, ← (hsk _).1 rfl]
  · rw [hcode] at hq ⊢
    rcases hnew with ⟨e, k, h1, h3⟩ | ⟨-, -, h⟩ | ⟨h1, h3, h4⟩
    · exfalso
      obtain ⟨-, k', t, h5⟩ := cmdcode e k h1
      rw [h3, h5] at hq
      have := hq.2; unfold View.mv at this; omega
    · exfalso
      rcases H.nothing_spec hm (ownSide_pm E.me) with h' | h'
      · exact absurd (h.trans h') (ThreeWaiting.cmd2_arc H hm (fun h => hn i hi (F.arc.1 h)) two)
      · rw [h, h'.2.2.2] at hq; exact absurd hq.1 (by norm_num)
    · have hso := hall.1 h3
      refine ⟨by rw [h4, code_codePt hm (ownSide_pm _) (Reads.small_lt_G (by omega))], fun hM => ?_, hso⟩
      have hb := S.bad hso hM
      obtain ⟨x, x1, x2⟩ := hM
      have hxi : x ≠ i := fun e => hb (e ▸ (mark_slot x2).1)
      have hnt : ¬ two := fun h => by
        obtain ⟨j, j1, j2, j3, -⟩ := h2.1 h
        have := (hso j j1 j2).1
        rw [show R.idx (w j) = R.idx (w i) from ThreeWaiting.idx_snd j3] at this
        exact hb this
      have hxA : ¬ E.Arc (refl s (w x)) := fun h => hn x x1 (F.arc.1 h)
      have hpx : 0 < E.idx (refl s (w x)) := by rw [F.idx]; exact ipos W hn x1
      refine h1 (ThreeWaiting.can_cmd H x1 hpx (fun h => absurd h hnt) (ThreeWaiting.task2_marked H x1 hxi hxA hpx ?_ hS h3))
      rw [F.idx]
      have := (mark_slot x2).2
      unfold View.Plain View.off at this ⊢; rwa [I_num F.hn, F.hn]
  · rw [hcode]
    rcases hnew with ⟨e, k, h1, h3⟩ | ⟨-, -, h⟩ | ⟨-, -, h4⟩
    · exfalso
      obtain ⟨j, j1, j2, j3⟩ := hj
      have htwo : two := h2.2 ⟨j, j1, j2, j3, fun h => hM h.1⟩
      obtain ⟨k1, k2, he, k3, k4⟩ := h1
      have hsk := k3 htwo
      rw [hme, hown] at hsk
      obtain ⟨x, x1, x2, x3, x4, -, x5⟩ := H.task2_spec hm k4
      have hxk : E.idx (refl s (w x)) = k := by rw [x4]; exact idx_grid _ k1 k2
      have hxs : side (w x) = side (w i) := (F.side_eq x i).1 (by rw [x4, hsk]; rw [← hsk]; exact side_grid he k2)
      have hsx := hsort x x1 x2 hxs
      by_cases hall' : ∀ o ∈ E.onW, E.Sorted o
      · -- all are sorted, so the command clears a mark
        obtain ⟨c, hc, -⟩ := ThreeWaiting.task2_same hS k4
        obtain ⟨y, y1, y2, y3, y4, rfl⟩ := H.colAt_some hc
        have hyx : y = x := H.inj y y1 x x1 (y4.trans x4.symm)
        subst hyx
        unfold task2 at k4
        rw [hc] at k4; simp only at k4
        rw [ite_eq_left ⟨hS, hall'⟩] at k4
        have hsE := (F.sorted hab (col y)).2 hsx
        have hnp : ¬ E.Plain k := fun h => by
          rw [ite_eq_left ⟨h, by rw [← hxk]; exact hsE.2⟩] at k4; exact lt_irrefl _ k4
        refine hM ⟨y, y1, ?_⟩
        rw [← F.idx, hxk, ← F.mark]
        have := hsE.1
        rw [hxk] at this
        exact this.resolve_left hnp
      · push Not at hall'
        exact x5 hS hall' hxk.symm ((F.sorted hab _).2 hsx)
    · left
      rcases H.nothing_spec hm (ownSide_pm E.me) with h' | h'
      · exact absurd (h.trans h') (ThreeWaiting.cmd2_arc H hm (fun h => hn i hi (F.arc.1 h)) two)
      · rw [h, h'.2.2.2]
    · right; rw [h4, code_codePt hm (ownSide_pm _) (Reads.small_lt_G (by omega))]

/-- **What robot `i` does in a leaderless grid state** in which not all are sorted, or nobody is marked. -/
theorem first_act (tw : ∀ j ∈ B, R.rank (col j) < R.k → ∃ j' ∈ B, j' ≠ j ∧ col j' = col j) (hg : g) (hi : i ∈ B)
    (hend : ¬ ((∀ j ∈ B, R.Sorted (w j, col j)) ∧ Mk R w B)) :
    act3 E g = .stay ∨ (∃ u, act3 E g = .go u ∧ Low u ∧ Sig R w col B i ∧ Sgn R w col B i (refl s u)) ∨
      (act3 E g = .jump ((R.sect (R.idx (w i)) : ℝ) / R.k) ∧ (∀ j ∈ B, j ≠ i → R.Sorted (w j, col j)) ∧
        ¬ R.Sorted (w i, col i) ∧ Mk R w B ∧ (∀ j ∈ B, (w j).2 ≤ (w i).2) ∧ R.sect (R.idx (w i)) < R.k ∧ R.Slot (R.idx (w i))) := by
  have hA : ¬ E.Arc E.me := by rw [F.me]; exact fun h => hn i hi (F.arc.1 h)
  have hN : ¬ E.arcs.Nonempty := fun h => by obtain ⟨j, j1, -, j3⟩ := F.arcs_ne.1 h; exact hn j j1 j3
  have hL := legit_iff W hab hn F hg hi
  have e0 : act3 E g = unled3 E g := by
    rw [act3_grid W.hm (F.hk ▸ W.two) (F.gridOK W), ite_eq_right hA, ite_eq_right hN]
  by_cases c1 : Legit3 E g
  · have e1 : act3 E g = goIn3 E := by rw [e0]; unfold unled3; rw [ite_eq_left c1]
    by_cases c2 : E.MeU ∧ ∀ o ∈ E.U, o.1.2 ≤ E.me.2
    · have e2 : act3 E g = .jump ((E.sect (E.idx E.me) : ℝ) / E.k) := by rw [e1]; unfold goIn3; rw [ite_eq_left c2]
      obtain ⟨-, -, d3, d4, d5, d6, -⟩ := dive_wrong W hab F hi tw e2
      have hlt := c2.1.2
      rw [F.me, F.idx, F.sect, F.hk] at hlt
      refine Or.inr (Or.inr ⟨by rw [e2, d3], d4, fun h => hend ⟨fun j hj => ?_, d5⟩, d5, d6, hlt, (hL.1 c1).2.1⟩)
      by_cases e : j = i
      · rw [e]; exact h
      · exact d4 j hj e
    · exact Or.inl (by rw [e1]; unfold goIn3; rw [ite_eq_right c2])
  · have e1 : act3 E g = if ∃ o ∈ E.onW, ¬ Skip3 E o ∧ o.1.2 < E.me.2 then .stay
        else .go (cmd2 E (Tie3 E ∧ E.SameEnds)) := by
      rw [e0]; unfold unled3; rw [ite_eq_right c1]
      split_ifs with h1 h2
      · rfl
      · exact absurd (F.ends.2 hab) h2.2.1
      · rfl
    by_cases c2 : ∃ o ∈ E.onW, ¬ Skip3 E o ∧ o.1.2 < E.me.2
    · exact Or.inl (by rw [e1, ite_eq_left c2])
    · rw [ite_eq_right c2] at e1
      have S : Sig R w col B i := by
        refine ⟨hi, fun h1 h2 h3 => c1 (hL.2 ⟨h1, h3, h2⟩), fun j hj hji h => ?_⟩
        by_contra h'
        refine c2 ⟨_, F.onW.2 ⟨j, hj, hji, hn j hj, rfl⟩, fun h2 => h' ((skip_iff W hab hn F hi hj).1 h2), ?_⟩
        rw [F.me]; exact h
      have hT : (Tie3 E ∧ E.SameEnds) ↔ ∃ j ∈ B, j ≠ i ∧ (w j).2 = (w i).2 ∧ ¬ SkipP R w col B i j := by
        constructor
        · rintro ⟨⟨o, ho, h1, h2⟩, -⟩
          obtain ⟨j, j1, j2, -, rfl⟩ := F.onW.1 ho
          rw [F.me] at h2
          exact ⟨j, j1, j2, h2, fun h => h1 ((skip_iff W hab hn F hi j1).2 h)⟩
        · rintro ⟨j, j1, j2, j3, j4⟩
          exact ⟨⟨_, F.onW.2 ⟨j, j1, j2, hn j j1, rfl⟩, fun h => j4 ((skip_iff W hab hn F hi j1).1 h), by rw [F.me]; exact j3⟩,
            F.ends.2 hab⟩
      have hs := sgn_of W hab hn F S hT
      refine Or.inr (Or.inl ⟨_, e1, ?_, S, hs⟩)
      have := low_refl F.hs hs.low
      rwa [InnerPoint.refl_refl F.hs] at this

end Robot

/-! ### Several robots at once -/

include W hn

/-- **A robot with a small index is not lower than one that signals.** -/
theorem Sig.small (S : Sig R w col B i) (hj : j ∈ B) (hx : R.idx (w j) ≤ R.n) : (w i).2 ≤ (w j).2 := by
  by_contra h
  have h := not_le.1 h
  have hji : j ≠ i := fun e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨⟨x, x1, x2⟩, h2, h3⟩ := S.low j hj hji h
  have h4 := lower_of W hn hj x1 (hx.trans_lt (mark_big x2))
  by_cases e : x = i
  · rw [e] at h4; exact lt_asymm h h4
  · obtain ⟨-, h5, -⟩ := S.low x x1 e (h4.trans h)
    have h6 := h3 x x1 e h5
    rw [h6] at h4; exact lt_irrefl _ h4

/-- If nobody is marked, two robots that signal are at one height, in different halves, and stay there. -/
theorem Sig.pair {v v' : ℝ × ℝ} (S : Sig R w col B i) (S' : Sig R w col B j) (hij : i ≠ j) (hM : ¬ Mk R w B)
    (V : Sgn R w col B i v) (V' : Sgn R w col B j v') : (w i).2 = (w j).2 ∧ side v * side v' = -1 := by
  have h1 : (w i).2 = (w j).2 := le_antisymm
    (not_lt.1 fun h => hM (S.low j S'.mem hij.symm h).1) (not_lt.1 fun h => hM (S'.low i S.mem hij h).1)
  refine ⟨h1, ?_⟩
  rw [V.own ⟨j, S'.mem, hij.symm, h1.symm, fun h => hM h.1⟩, V'.own ⟨i, S.mem, hij, h1, fun h => hM h.1⟩,
    side_ne' W hn S.mem S'.mem hij.symm h1.symm]
  rcases W.side_pm S.mem (hn i S.mem) with h | h <;> rw [h] <;> norm_num

/-- **Two new leaders in one half**: one of them had a large index. -/
theorem Sig.clash {v v' : ℝ × ℝ} (S : Sig R w col B i) (S' : Sig R w col B j) (hij : i ≠ j)
    (V : Sgn R w col B i v) (V' : Sgn R w col B j v') (h : side v * side v' ≠ -1) : R.n < R.idx (w i) ∨ R.n < R.idx (w j) := by
  by_contra h0
  obtain ⟨h1, h2⟩ := not_or.1 h0
  have h1 := not_lt.1 h1
  have h2 := not_lt.1 h2
  have he : (w i).2 = (w j).2 := le_antisymm (S.small W hn S'.mem h2) (S'.small W hn S.mem h1)
  have key : ∀ {i j : Fin n}, Sig R w col B i → Sig R w col B j → i ≠ j → R.idx (w i) ≤ R.n → R.idx (w j) ≤ R.n →
      ¬ SkipP R w col B i j := by
    rintro i j S S' hij h1 h2 ⟨⟨x, x1, x2⟩, -, h5⟩
    have h6 := mark_big x2
    have h7 := lower_of W hn S.mem x1 (h1.trans_lt h6)
    have hxi : x ≠ i := fun e => by rw [e] at h7; exact lt_irrefl _ h7
    obtain ⟨-, h8, -⟩ := S.low x x1 hxi h7
    have := h5 x x1 hxi h8
    rw [this] at h6; omega
  refine h ?_
  rw [V.own ⟨j, S'.mem, hij.symm, he.symm, key S S' hij h1 h2⟩, V'.own ⟨i, S.mem, hij, he, key S' S hij.symm h2 h1⟩,
    side_ne' W hn S.mem S'.mem hij.symm he.symm]
  rcases W.side_pm S.mem (hn i S.mem) with h | h <;> rw [h] <;> norm_num

/-- **A dive and a new leader in one round**: one of the two had a large index. -/
theorem Sig.dive {r : Fin n} (S : Sig R w col B i) (hs : ∀ j ∈ B, j ≠ r → R.Sorted (w j, col j)) (hM : Mk R w B) : R.n < R.idx (w i) ∨ R.n < R.idx (w r) := by
  by_contra h0
  obtain ⟨h1, h2⟩ := not_or.1 h0
  obtain ⟨x, x1, x2⟩ := hM
  have h6 := mark_big x2
  have h7 := lower_of W hn S.mem x1 ((not_lt.1 h1).trans_lt h6)
  have hxi : x ≠ i := fun e => by rw [e] at h7; exact lt_irrefl _ h7
  obtain ⟨-, h8, -⟩ := S.low x x1 hxi h7
  have : x = r := by by_contra e; exact h8 (hs x x1 e)
  rw [this] at h6; exact h2 h6

/-- **At most three robots signal.** -/
theorem sig_card (T : Finset (Fin n)) (hT : ∀ i ∈ T, Sig R w col B i) : T.card ≤ 3 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image T (fun i => (w i).2) hne
  have S := hT i hi
  have hsub : T ⊆ (T.filter fun j => (w j).2 < (w i).2) ∪ (T.filter fun j => (w j).2 = (w i).2) := fun j hj => by
    rcases (hmax j hj).lt_or_eq with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, h⟩)
  have h1 : (T.filter fun j => (w j).2 < (w i).2).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
    obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
    have ne : ∀ z, (w z).2 < (w i).2 → z ≠ i := fun z h e => by rw [e] at h; exact lt_irrefl _ h
    exact (S.low y (hT y y1).mem (ne y y2) y2).2.2 x (hT x x1).mem (ne x x2) (S.low x (hT x x1).mem (ne x x2) x2).2.1
  have h2 : (T.filter fun j => (w j).2 = (w i).2).card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn (t := {1, -1}) (fun j => side (w j)) (fun j hj => ?_) fun x hx y hy e => ?_).trans
      Finset.card_le_two
    · have := W.side_pm (hT j (Finset.mem_filter.1 hj).1).mem (hn j (hT j (Finset.mem_filter.1 hj).1).mem)
      simpa using this
    · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
      obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
      exact W.inj x (hT x x1).mem y (hT y y1).mem (place_eq (W.onC x (hT x x1).mem) (W.onC y (hT y y1).mem) e (x2.trans y2.symm))
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

end First

/-! ## The first round in the plane -/

section Round

open Classical

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i : Fin n} {σ : Set (Fin n)} {s : Fin n → ℝ} {R : View m}

/-- What does not change in a run: `ThreeInside.Fix`, and the numbers of the colours. -/
structure Num (R : View m) (col : Fin n → Fin m) (a b : Fin n) : Prop where
  fix : Fix R col a b
  rk : ∀ c, R.rank c = Codes.number col (col a) c

theorem exists_num (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (h2 : TwoColours col) (hab : col a = col b) :
    ∃ R : View m, Num R col a b := by
  have U := (world_pl (col := col) h hp htw).toUnitWorld
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  obtain ⟨i, hi, -, -⟩ := other_mid htw h2 hab a
  exact ⟨rv (pl m p a b) col 1 i, ⟨(col a).pos, htw, h2, hab, InnerPoint.viewIn_n U h1 i, world_k U _ _⟩,
    Codes.rank_eq U hab h1 (mem_body.1 hi).1 (mem_body.1 hi).2⟩

variable (M : Num R col a b)
include M

theorem Num.numV : (numV n m).n = R.n := (numV_n a.pos M.fix.hm).trans M.fix.n_eq.symm

theorem Num.wd (H : Ring p a b) (hp : Function.Injective p) (hG : GridB R (pl m p a b) (body a b)) :
    Wd R (pl m p a b) col (body a b) a b where
  hm := M.fix.hm
  onC j _ := (world_pl (col := col) H hp M.fix.twice).onC j
  inj _ _ _ _ h := (world_pl (col := col) H hp M.fix.twice).inj h
  grid := hG
  two := by rw [M.fix.k_eq]; exact two_card M.fix.two
  diff h := absurd M.fix.ends h
  same _ l := by obtain ⟨j, h1, h2, -⟩ := other_mid M.fix.twice M.fix.two M.fix.ends l; exact ⟨j, h1, h2⟩
  low _ := by
    obtain ⟨j, h1, -, h2⟩ := other_mid M.fix.twice M.fix.two M.fix.ends a
    exact ⟨j, h1, by rw [M.rk, M.fix.k_eq]; exact ThreeWaiting.number_low h2⟩

theorem Num.fr (H : Ring p a b) (hp : Function.Injective p) {t : ℝ} (ht : t = 1 ∨ t = -1) (hi : i ∈ body a b) :
    Fr R (pl m p a b) col (body a b) a b (rv (pl m p a b) col t i) t i where
  hs := ht
  rd := by
    have W := world_pl (col := col) H hp M.fix.twice
    rcases ht with rfl | rfl
    · exact ⟨a, b, Or.inl ⟨rfl, rfl, rfl⟩, ThreeWaiting.rv_reads W (Or.inl ⟨rfl, rfl, rfl⟩) hi⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl, rfl⟩, ThreeWaiting.rv_reads W (Or.inr ⟨rfl, rfl, rfl⟩) hi⟩
  hn := (rv_n (world_pl (col := col) H hp M.fix.twice) ht i).trans M.fix.n_eq.symm
  hk := (world_k (world_pl (col := col) H hp M.fix.twice).toUnitWorld t i).trans M.fix.k_eq.symm
  rk hab c := (Codes.rank_eq (world_pl (col := col) H hp M.fix.twice).toUnitWorld hab ht (mem_body.1 hi).1
    (mem_body.1 hi).2 c).trans (M.rk c).symm

theorem Num.gridB (H : Ring p a b) (hp : Function.Injective p) : Grid3 col p ↔ GridB R (pl m p a b) (body a b) := by
  rw [grid_pl H hp M.fix.twice]
  unfold GW GridB
  rw [arc_num M.numV, idx_num M.numV]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j hj j' hj' h => h1 j j' (mem_body.1 hj).1 (mem_body.1 hj).2 (mem_body.1 hj').1 (mem_body.1 hj').2 h,
      fun j hj => h2 j (mem_body.1 hj).1 (mem_body.1 hj).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun j j' h3 h4 h5 h6 h => h1 j (mem_body.2 ⟨h3, h4⟩) j' (mem_body.2 ⟨h5, h6⟩) h,
      fun j h3 h4 => h2 j (mem_body.2 ⟨h3, h4⟩)⟩

/-- A colour that has to go inside is on two robots between the ends. -/
theorem Num.tw : ∀ j ∈ body a b, R.rank (col j) < R.k → ∃ j' ∈ body a b, j' ≠ j ∧ col j' = col j := fun j _ h => by
  obtain ⟨j', h1, h2⟩ := M.fix.twice j
  rw [M.rk, M.fix.k_eq] at h
  refine ⟨j', mem_body.2 ⟨fun e => ?_, fun e => ?_⟩, h1, h2⟩
  · rw [← h2, e, ThreeWaiting.number_top] at h; exact lt_irrefl _ h
  · rw [← h2, e, ← M.fix.ends, ThreeWaiting.number_top] at h; exact lt_irrefl _ h

omit M in
/-- A grid state has nobody on a heir place. -/
theorem noH_grid (hm : 0 < m) (h : ∀ j ∈ body a b, (numV n m).Arc (pl m p a b j) ∨ 0 < (numV n m).idx (pl m p a b j)) :
    TwoGrid.NoH (numV n m) (pl m p a b) a b := fun j ha hb e _ h1 => by
  have h3 : (pl m p a b j).2 = (heirPt (numV n m) 1).2 := by rw [h1, heir_snd, heir_snd]
  rcases h j (mem_body.2 ⟨ha, hb⟩) with h4 | h4
  · exact not_arc_heir hm h3 h4
  · rw [ThreeWaiting.heir_idx hm h3] at h4; exact lt_irrefl _ h4

/-- **Robot `r` dives wrongly**: all others are sorted, `r` is not, somebody is marked, nobody is higher than `r`. -/
structure Dv (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (r : Fin n) : Prop where
  mem : r ∈ B
  others : ∀ j ∈ B, j ≠ r → R.Sorted (w j, col j)
  self : ¬ R.Sorted (w r, col r)
  marked : Mk R w B
  top : ∀ j ∈ B, (w j).2 ≤ (w r).2
  sect : R.sect (R.idx (w r)) < R.k
  slot : R.Slot (R.idx (w r))

/-- **The first round after a leaderless grid state**: the ends stay; a robot between them stays, or signals, or dives wrongly. -/
theorem first_round (H : Ring p a b) (hp : Function.Injective p) (hG : Grid3 col p)
    (hn : ∀ x ∈ body a b, ¬ R.Arc (pl m p a b x))
    (hend : ¬ ((∀ j ∈ body a b, R.Sorted (pl m p a b j, col j)) ∧ Mk R (pl m p a b) (body a b)))
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = revStep3 n m col σ s p) :
    (q a = p a ∧ q b = p b) ∧ ∀ i ∈ body a b, q i = p i ∨
      (Sig R (pl m p a b) col (body a b) i ∧ Sgn R (pl m p a b) col (body a b) i (pl m q a b i)) ∨
      (Dv R (pl m p a b) col (body a b) i ∧
        q i = ThreeInside.diveTo m (p a) (p b) (p i) (Finset.univ.image p) ((R.sect (R.idx (pl m p a b i)) : ℝ) / R.k)) := by
  have hm := M.fix.hm
  have hGB := (M.gridB H hp).1 hG
  have W := M.wd H hp hGB
  have hN : TwoGrid.NoH (numV n m) (unitOf (hat m p a b) a b) a b := by
    rw [pl_hat H.diam]
    refine noH_grid hm fun j hj => ?_
    rw [arc_num M.numV, idx_num M.numV]; exact hGB.2 j hj
  obtain ⟨hqa, hqb⟩ := ends_stay M.fix.twice M.fix.two hs hp H hN hq
  refine ⟨⟨hqa, hqb⟩, fun i hi => ?_⟩
  obtain ⟨ia, ib⟩ := mem_body.1 hi
  by_cases hA : i ∈ σ
  swap
  · exact Or.inl (by rw [hq]; exact ite_eq_right hA)
  have hin : q i = Revised.destOf revisedThree col (s i) p i := by rw [hq]; exact ite_eq_left hA
  obtain ⟨g, hg, d1, d2, -, d4⟩ := mid_any (m := m) (t := s i) H hp M.fix.twice (hs i) ia ib
  rw [← hin] at d1 d2 d4
  have h0 : (unitOf p a b i).1 ≠ 0 := fun h' => grid_off_axis (W.onC i hi) (ipos W hn hi) (by
    rw [← side_zero]
    show side (bend _ (unitOf p a b i)) = 0
    rw [side_bend hm (ring_low H ia ib), side_zero.2 h'])
  rcases first_act W M.fix.ends hn (M.fr H hp (hs i) hi) M.tw hg hi hend with h | ⟨u, h, h1, h2, h3⟩ | ⟨h, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl (d1 h)
  · refine Or.inr (Or.inl ⟨h2, ?_⟩)
    have : pl m q a b i = refl (s i) u := by
      rw [← d2 u h h1]; show cp _ (q a) (q b) (q i) = _; rw [hqa, hqb]
    rw [this]; exact h3
  · exact Or.inr (Or.inr ⟨⟨hi, h1, h2, h3, h4, h5, h6⟩, d4 _ h h0⟩)

/-- **Without a dive the first change leads to a leader that can be trusted, or back to stage 3.** -/
theorem first_circle (H : Ring p a b) (hp : Function.Injective p) (hqi : Function.Injective q) (hG : Grid3 col p)
    (hn : ∀ x ∈ body a b, ¬ R.Arc (pl m p a b x)) (hqa : q a = p a) (hqb : q b = p b) (hne : q ≠ p)
    (h : ∀ i ∈ body a b, q i = p i ∨
      (Sig R (pl m p a b) col (body a b) i ∧ Sgn R (pl m p a b) col (body a b) i (pl m q a b i))) :
    Led5 n m col q ∨ ∃ Ex, Entry m p q a b Ex := by
  have hm := M.fix.hm
  have hnp : 0 < n := a.pos
  have hGB := (M.gridB H hp).1 hG
  have W := M.wd H hp hGB
  have hRn := M.numV
  have eq : ∀ j, pl m q a b j = cp (numV n m) (p a) (p b) (q j) := fun j => by unfold pl; rw [hqa, hqb]
  have same : ∀ {j}, q j = p j → pl m q a b j = pl m p a b j := fun e => by rw [eq, e]; rfl
  let T : Finset (Fin n) := (body a b).filter fun i => q i ≠ p i
  have hT : ∀ i ∈ T, Sig R (pl m p a b) col (body a b) i ∧ Sgn R (pl m p a b) col (body a b) i (pl m q a b i) := fun i hi =>
    (h i (Finset.mem_filter.1 hi).1).resolve_left (Finset.mem_filter.1 hi).2
  have hnT : ∀ i ∈ body a b, i ∉ T → pl m q a b i = pl m p a b i := fun i hi h' =>
    same (by by_contra e; exact h' (Finset.mem_filter.2 ⟨hi, e⟩))
  have hwl : ∀ j ∈ body a b, Low (pl m p a b j) := fun j hj =>
    ⟨W.onC j hj, (world_pl (col := col) H hp M.fix.twice).below j (mem_body.1 hj).1 (mem_body.1 hj).2⟩
  have hlow : ∀ j ∈ body a b, Low (pl m q a b j) := fun j hj => by
    by_cases h' : j ∈ T
    · exact (hT j h').2.low
    · rw [hnT j hj h']; exact hwl j hj
  have H' : Ring q a b := ring_next H hqa hqb fun j ha hb =>
    low_of_cp (D := numV n m) hm H.diam.left H.diam.radius_pos.ne' (by rw [← eq]; exact hlow j (mem_body.2 ⟨ha, hb⟩))
  have hhalf : ∀ j ∈ body a b, side (pl m q a b j) = 1 ∨ side (pl m q a b j) = -1 := fun j hj => by
    by_cases h' : j ∈ T
    · exact (hT j h').2.half
    · rw [hnT j hj h']; exact W.side_pm hj (hn j hj)
  have harc : ∀ j ∈ body a b, R.Arc (pl m q a b j) ↔ j ∈ T := fun j hj => by
    refine ⟨fun h1 => ?_, fun h' => (hT j h').2.arc⟩
    by_contra h'
    rw [hnT j hj h'] at h1; exact hn j hj h1
  have hTB : ∀ i ∈ T, i ∈ body a b := fun i hi => (Finset.mem_filter.1 hi).1
  obtain ⟨x0, hx0⟩ : T.Nonempty := by
    by_contra h'
    rw [Finset.not_nonempty_iff_eq_empty] at h'
    refine hne (funext fun j => ?_)
    by_cases ja : j = a
    · rw [ja, hqa]
    by_cases jb : j = b
    · rw [jb, hqb]
    by_contra e
    have : j ∈ T := Finset.mem_filter.2 ⟨mem_body.2 ⟨ja, jb⟩, e⟩
    rw [h'] at this; exact Finset.notMem_empty _ this
  have hgr : ∀ j ∈ body a b, R.Arc (pl m q a b j) ∨ 0 < R.idx (pl m q a b j) := fun j hj => by
    by_cases h' : j ∈ T
    · exact Or.inl ((harc j hj).2 h')
    · rw [hnT j hj h']; exact Or.inr (ipos W hn hj)
  have led : GridB R (pl m q a b) (body a b) →
      ((∀ i ∈ T, ¬ R.Quiet (R.code (pl m q a b i))) ∨ ∀ i, i ≠ a → i ≠ b → IsLead col q i → Honest5 col q i) → Led5 n m col q := by
    intro hGq hh
    have hG' := (M.gridB H' hqi).2 hGq
    have hld : ∀ i, i ≠ a → i ≠ b → (IsLead col q i ↔ i ∈ T) ∧
        (chartOf col q i).code (chartOf col q i).me = R.code (pl m q a b i) := fun i ia ib => by
      obtain ⟨h1, h2⟩ := lead_iff (col := col) H' hqi M.fix.twice ia ib
      rw [h1, h2, arc_num hRn, code_num hRn]
      exact ⟨harc i (mem_body.2 ⟨ia, ib⟩), rfl⟩
    refine ⟨⟨M.fix.two, hG', (gw_sameExt3 H' (by
      rw [pl_hat H'.diam]; exact (grid_pl H' hqi M.fix.twice).1 hG') M.fix.ends).1⟩, a, b, H'.diam, ?_, ?_⟩
    · obtain ⟨xa, xb⟩ := mem_body.1 (hTB x0 hx0)
      exact ⟨x0, xa, xb, (hld x0 xa xb).1.2 hx0⟩
    · rcases hh with hh | hh
      · refine Or.inl fun i ia ib hi => ?_
        rw [(hld i ia ib).2]
        exact hh i ((hld i ia ib).1.1 hi)
      · exact Or.inr hh
  by_cases hq : ∃ i ∈ T, R.Quiet (R.code (pl m q a b i))
  · -- a new leader says that all are sorted: nobody is marked
    obtain ⟨i0, i1, i2⟩ := hq
    obtain ⟨-, i4, i5⟩ := (hT i0 i1).2.quiet i2
    have hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (pl m p a b i).2 = (pl m p a b j).2 ∧
        side (pl m q a b i) * side (pl m q a b j) = -1 := fun i hi j hj hij =>
      (hT i hi).1.pair W hn (hT j hj).1 hij i4 (hT i hi).2 (hT j hj).2
    have hGq : GridB R (pl m q a b) (body a b) :=
      ⟨fun j hj j' hj' hne h1 h2 => (hpair j ((harc j hj).1 h1) j' ((harc j' hj').1 h2) hne).2, hgr⟩
    refine Or.inl (led hGq (Or.inr fun l la lb hl => ?_))
    have hlB := mem_body.2 ⟨la, lb⟩
    obtain ⟨l1, l2⟩ := lead_iff (col := col) H' hqi M.fix.twice la lb
    rw [arc_num hRn] at l1
    have hlT := (harc l hlB).1 (l1.1 hl)
    rw [code_num hRn] at l2
    have hcd : R.code (pl m q a b l) = 0 ∨ R.code (pl m q a b l) = 1 := by
      by_cases e : l = i0
      · rw [e]; exact Or.inr ((hT i0 i1).2.quiet i2).1
      · have h1 := (hpair l hlT i0 i1 e).1
        refine (hT l hlT).2.mute i4 ⟨i0, hTB i0 i1, Ne.symm e, h1.symm⟩ fun j hj _ hjs => i5 j hj fun e' => ?_
        rw [e', side_ne' W hn hlB (hTB i0 i1) (Ne.symm e) h1.symm] at hjs
        rcases W.side_pm hlB (hn l hlB) with h' | h' <;> rw [h'] at hjs <;> norm_num at hjs
    have F := M.fr H' hqi (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hlB
    have Wq := M.wd H' hqi hGq
    unfold Honest5
    rw [l2, chart_pl H' hqi M.fix.twice la lb]
    refine ⟨fun x t _ h1 => ?_, fun hqu => ⟨?_, fun o ho _ => Or.inl ?_, fun o _ => Or.inl ?_⟩⟩
    · unfold View.mv at h1; omega
    · refine (F.othersOK Wq M.fix.ends).2 fun j hj hjl hjA => ?_
      have hjT : j ∉ T := fun h' => hjA ((harc j hj).2 h')
      rw [hnT j hj hjT]
      exact i5 j hj fun e => hjT (e ▸ i1)
    · obtain ⟨j, hj, -, hjA, rfl⟩ := F.onW.1 ho
      have hjT : j ∉ T := fun h' => hjA ((harc j hj).2 h')
      rw [F.idx, F.mark, hnT j hj hjT]
      by_contra h'
      exact i4 ⟨j, hj, Nat.pos_of_ne_zero h'⟩
    · exact hcd.resolve_left fun h' => by rw [h'] at hqu; exact absurd hqu.1 (by norm_num)
  · push Not at hq
    by_cases hGq : GridB R (pl m q a b) (body a b)
    · exact Or.inl (led hGq (Or.inl hq))
    · right
      obtain ⟨x, hx, y, hy, hxy, hxT, hyT, hsd⟩ : ∃ x ∈ body a b, ∃ y ∈ body a b, x ≠ y ∧ x ∈ T ∧ y ∈ T ∧
          side (pl m q a b x) * side (pl m q a b y) ≠ -1 := by
        by_contra hno
        push Not at hno
        exact hGq ⟨fun j hj j' hj' hne h1 h2 => hno j hj j' hj' hne ((harc j hj).1 h1) ((harc j' hj').1 h2), hgr⟩
      have hidx0 : ∀ i ∈ T, ix m q a b i = 0 := fun i hi => by
        unfold ix; rw [idx_num hRn]; exact idx_of_arc (hT i hi).2.arc
      have hsml : ∀ i ∈ body a b, ix m p a b i = rnk m p a b i → R.idx (pl m p a b i) ≤ R.n := fun i hi h1 => by
        unfold ix at h1; rw [idx_num hRn] at h1; rw [h1, M.fix.n_eq]; exact (rnk_facts hnp hm hi).2.1
      refine ⟨T, ⟨⟨H', noH_grid hm fun j hj => by rw [arc_num hRn, idx_num hRn]; exact hgr j hj, hhalf, fun i hi hA => ?_⟩,
        (sig_card W hn T fun i hi => (hT i hi).1).trans (by norm_num), fun i hi hS => ?_, fun i hi => ?_, hidx0,
        fun i hi hiT _ => ?_, fun i hi hiT hr k hk h1 h2 => ?_, fun i hi hiT hr k hk hki h1 h2 => ?_, ?_⟩⟩
      · rw [arc_num hRn] at hA
        rw [code_num hRn]; exact hq i ((harc i hi).1 hA)
      · have := hS.1; rw [arc_num hRn] at this; exact (harc i hi).1 this
      · by_cases h' : i ∈ T
        · exact Or.inr (hidx0 i h')
        · exact Or.inl (hnT i hi h')
      · unfold hf ht; rw [hnT i hi hiT]; exact ⟨rfl, le_rfl⟩
      · have hkT : k ∉ T := fun h' => not_lt.2 ((hT k h').1.small W hn hi (hsml i hi hr)) h2
        unfold hf ht; rw [hnT i hi hiT, hnT k hk hkT]; exact ⟨h1, h2⟩
      · by_cases hkT : k ∈ T
        · have h3 := (at_iff hm hi).2 hr
          rw [h3]
          have hA := (hT k hkT).2.arc
          rw [← arc_num hRn] at hA
          exact TwoGrid.arc_below (numV_n hnp hm) hnp hm hA (rnk_facts hnp hm hi).2.1
        · unfold hf ht at *
          rw [hnT i hi hiT, hnT k hk hkT] at h1
          rw [hnT k hk hkT]
          refine lt_of_le_of_ne (not_lt.1 fun h3 => h2 ⟨h1, h3⟩) fun e => hki ?_
          exact W.inj k hk i hi (place_eq (W.onC k hk) (W.onC i hi) h1 e)
      · have key : ∀ i ∈ T, R.n < R.idx (pl m p a b i) → ∃ i ∈ body a b, ix m p a b i ≠ rnk m p a b i ∧ ix m q a b i = 0 :=
          fun i hi h1 => ⟨i, hTB i hi, fun h2 => not_le.2 h1 (hsml i (hTB i hi) h2), hidx0 i hi⟩
        rcases (hT x hxT).1.clash W hn (hT y hyT).1 hxy (hT x hxT).2 (hT y hyT).2 hsd with h1 | h1
        · exact key x hxT h1
        · exact key y hyT h1

end Round

/-! ## One robot inside: what the rule of the fifth revision does -/

section Inside

open Classical

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b r i j k l : Fin n} {χ : Choice}

/-- **One robot `r` inside**, all others on the semicircle over the ends `a`, `b`. -/
structure Sit (q : Config n) (a b r : Fin n) : Prop where
  diam : Diam q a b
  inj : Function.Injective q
  ra : r ≠ a
  rb : r ≠ b
  off : ¬ OnCirc (q a) (q b) (q r)
  on : ∀ l, l ≠ a → l ≠ b → l ≠ r → OnCirc (q a) (q b) (q l)

namespace Sit

variable (S : Sit q a b r)
include S

theorem onc (h : l ≠ r) : OnCirc (q a) (q b) (q l) := by
  obtain ⟨ca, cb⟩ := circ_ends (q := q) S.diam.level
  by_cases la : l = a
  · rw [la]; exact ca
  by_cases lb : l = b
  · rw [lb]; exact cb
  exact S.on l la lb h

/-- Only `r` hides anybody. -/
theorem block (hij : i ≠ j) (h : ¬ SeesOpaque q i j) : i ≠ r ∧ j ≠ r ∧ StageInside.Between q i r j := by
  obtain ⟨l, l1, l2, l3, -⟩ := StageInside.nearest S.inj h
  obtain ⟨t, t0, t1, e0, e1⟩ := id l3
  have h1 := (seg_in (disc_all S.diam i) (disc_all S.diam j) (S.inj.ne hij) t0 t1 e0 e1).2
  have e : l = r := by by_contra e; exact h1 (S.onc e)
  subst e
  exact ⟨l1.symm, l2.symm, l3⟩

theorem sees_r (h : i ≠ r) : SeesOpaque q i r := by
  by_contra h'; exact (S.block h h').2.1 rfl

theorem r_sees (h : r ≠ i) : SeesOpaque q r i := by
  by_contra h'; exact (S.block h h').1 rfl

/-- **At most one robot is hidden** from a robot on the semicircle. -/
theorem one_hidden (hj : j ≠ r) (hjk : j ≠ k) (hjl : j ≠ l) (hk : ¬ SeesOpaque q j k) (hl : ¬ SeesOpaque q j l) : k = l := by
  obtain ⟨-, kr, t, t0, t1, e0, e1⟩ := S.block hjk hk
  obtain ⟨-, lr, u, u0, u1, f0, f1⟩ := S.block hjl hl
  have cj := S.onc hj
  have ck := S.onc kr
  have cl := S.onc lr
  have hne : (q r 0 - q j 0) ^ 2 + (q r 1 - q j 1) ^ 2 ≠ 0 := fun h => by
    have h1 : q r 0 = q j 0 := by nlinarith [sq_nonneg (q r 0 - q j 0), sq_nonneg (q r 1 - q j 1)]
    have h2 : q r 1 = q j 1 := by nlinarith [sq_nonneg (q r 0 - q j 0), sq_nonneg (q r 1 - q j 1)]
    exact hj (S.inj (P_ext h1 h2)).symm
  -- the two chords have the same direction, so the same length
  have key : ∀ {x : P} {t : ℝ}, 0 < t → OnCirc (q a) (q b) x → q r 0 = q j 0 + t * (x 0 - q j 0) →
      q r 1 = q j 1 + t * (x 1 - q j 1) → (q r 0 - q j 0) ^ 2 + (q r 1 - q j 1) ^ 2 =
        -2 * t * ((q r 0 - q j 0) * (q j 0 - midX (q a) (q b)) + (q r 1 - q j 1) * (q j 1 - q a 1)) := by
    intro x t t0 cx e0 e1
    unfold OnCirc at cx cj
    have h1 : (x 0 - q j 0) ^ 2 + (x 1 - q j 1) ^ 2 =
        -2 * ((x 0 - q j 0) * (q j 0 - midX (q a) (q b)) + (x 1 - q j 1) * (q j 1 - q a 1)) := by linear_combination cx - cj
    rw [e0, e1]; linear_combination t ^ 2 * h1
  have k1 := key t0 ck e0 e1
  have l1 := key u0 cl f0 f1
  have htu : t = u := by
    have h1 : (t - u) * ((q r 0 - q j 0) * (q j 0 - midX (q a) (q b)) + (q r 1 - q j 1) * (q j 1 - q a 1)) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · rw [h2] at k1; exact absurd (k1.trans (mul_zero _)) hne
  subst htu
  have t0' := t0.ne'
  refine S.inj (P_ext ?_ ?_)
  · have : t * (q k 0 - q l 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h t0'
    · linarith
  · have : t * (q k 1 - q l 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h t0'
    · linarith

theorem ends_see : SeesOpaque q a b := by
  by_contra h
  obtain ⟨-, -, t, t0, t1, e0, e1⟩ := S.block S.diam.ne h
  have := (S.diam.below r S.ra S.rb).1
  rw [S.diam.level] at this e1
  linarith

/-- **The ends stay**: `r` is in sight and off the semicircle. -/
theorem end_left : rule5By χ (q a) (globalView col q a) = q a := by
  have H := S.diam
  have hB : q b ∈ (globalView col q a).image Prod.fst := mem_vis.2 ⟨b, H.ne.symm, S.ends_see, rfl⟩
  have hR : q r ∈ (globalView col q a).image Prod.fst := mem_vis.2 ⟨r, S.ra, S.sees_r S.ra.symm, rfl⟩
  have hlt : ∀ l, l ≠ a → q a 0 < q l 0 := fun l hl => by
    by_cases h : l = b
    · rw [h]; exact H.left
    · exact (H.between hl h).1
  have hL : LeftTerm (q a) ((globalView col q a).image Prod.fst) := by
    intro x hx; obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx; exact Or.inl (hlt l hl)
  have hE : rightEnd ((globalView col q a).image Prod.fst) = q b := by
    refine InnerPoint.rightEnd_eq hB fun x hx hne => ?_
    obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx
    exact (H.between hl fun e => hne (by rw [e])).2
  unfold rule5By endRule5
  rw [ite_eq_left (Or.inl hL), ite_eq_left, ite_eq_left hL, hE, ite_eq_right, endDest3, ite_eq_right]
  · rintro ⟨-, h, -⟩
    exact S.off (h _ hR (S.inj.ne S.ra) (S.inj.ne S.rb)).2
  · rintro ⟨-, x, hx, h1, h2⟩
    obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx
    exact h2 (disc_all H l)
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx; exact (hlt l hl).ne'
    · obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx
      by_cases h : l = b
      · rw [h, H.level]
      · exact (H.below l hl h).1.le

theorem end_right : rule5By χ (q b) (globalView col q b) = q b := by
  have H := S.diam
  have hA : q a ∈ (globalView col q b).image Prod.fst := mem_vis.2 ⟨a, H.ne, StageInside.sees_symm S.ends_see, rfl⟩
  have hR : q r ∈ (globalView col q b).image Prod.fst := mem_vis.2 ⟨r, S.rb, S.sees_r S.rb.symm, rfl⟩
  have hlt : ∀ l, l ≠ b → q l 0 < q b 0 := fun l hl => by
    by_cases h : l = a
    · rw [h]; exact H.left
    · exact (H.between h hl).2
  have hT : RightTerm (q b) ((globalView col q b).image Prod.fst) := by
    intro x hx; obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx; exact Or.inl (hlt l hl)
  have hnL : ¬ LeftTerm (q b) ((globalView col q b).image Prod.fst) := fun h => by
    rcases h _ hA with h | h
    · exact lt_asymm h H.left
    · exact H.left.ne h.1
  have hE : leftEnd ((globalView col q b).image Prod.fst) = q a := by
    refine InnerPoint.leftEnd_eq hA fun x hx hne => ?_
    obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx
    exact (H.between (fun e => hne (by rw [e])) hl).1
  unfold rule5By endRule5
  rw [ite_eq_left (Or.inr hT), ite_eq_left, ite_eq_right hnL, hE, ite_eq_right, endDest3, ite_eq_right]
  · rintro ⟨-, h, -⟩
    exact S.off (h _ hR (S.inj.ne S.ra) (S.inj.ne S.rb)).2
  · rintro ⟨-, x, hx, h1, h2⟩
    obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx
    exact h2 (disc_all H l)
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx; exact (hlt l hl).ne
    · obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx
      by_cases h : l = a
      · rw [h, H.level]
      · rw [← H.level]; exact (H.below l h hl).1.le

/-- **A robot from which `r` hides an end stays**: it sees no level ends. -/
theorem hidden_end (ja : j ≠ a) (jb : j ≠ b) (hj : j ≠ r) (h : ¬ SeesOpaque q j a ∨ ¬ SeesOpaque q j b) :
    rule5By χ (q j) (globalView col q j) = q j := by
  have H := S.diam
  have hbt := H.between ja jb
  have hR : q r ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨r, hj.symm, S.sees_r hj, rfl⟩
  have hlow : ∀ l, l ≠ a → l ≠ b → q l 1 < q a 1 := fun l h1 h2 => (H.below l h1 h2).1
  have hne : ((globalView col q j).image Prod.fst).Nonempty := ⟨_, hR⟩
  -- the end that is seen, on the other side of `r`
  have key : ∀ e e', (e = a ∧ e' = b) ∨ (e = b ∧ e' = a) → ¬ SeesOpaque q j e → SeesOpaque q j e' := by
    rintro e e' hee h1
    by_contra h2
    refine H.ne ?_
    rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact S.one_hidden hj ja jb h1 h2
    · exact S.one_hidden hj ja jb h2 h1
  have hsum : ∀ e e', (e = a ∧ e' = b) ∨ (e = b ∧ e' = a) → ¬ SeesOpaque q j e →
      ¬ (LeftTerm (q j) ((globalView col q j).image Prod.fst) ∨ RightTerm (q j) ((globalView col q j).image Prod.fst)) ∧
      ¬ (leftEnd ((globalView col q j).image Prod.fst) 1 = rightEnd ((globalView col q j).image Prod.fst) 1) := by
    rintro e e' hee h1
    have h2 := key e e' hee h1
    have je : j ≠ e := by rcases hee with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have je' : j ≠ e' := by rcases hee with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    obtain ⟨-, -, t, t0, t1, e0, -⟩ := S.block je h1
    have hE : q e' ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨e', je'.symm, h2, rfl⟩
    have ra := (H.between S.ra S.rb).1
    have rb := (H.between S.ra S.rb).2
    rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hrj : q r 0 < q j 0 := by rw [e0]; nlinarith [hbt.1]
      refine ⟨?_, ?_⟩
      · rintro (h | h)
        · rcases h _ hR with h | h
          · exact lt_asymm h hrj
          · exact hrj.ne h.1
        · rcases h _ hE with h | h
          · exact lt_asymm h hbt.2
          · exact hbt.2.ne' h.1
      · have hr : rightEnd ((globalView col q j).image Prod.fst) = q e' := by
          refine InnerPoint.rightEnd_eq hE fun x hx hne => ?_
          obtain ⟨l, hl, hs, rfl⟩ := mem_vis.1 hx
          exact (H.between (fun e => h1 (e ▸ hs)) fun e => hne (by rw [e])).2
        rw [hr]
        obtain ⟨x, hx, hxe⟩ := lowOf_mem (S := ((globalView col q j).image Prod.fst).filter fun y =>
          y 0 = lowOf ((globalView col q j).image Prod.fst) fun y => y 0) (by
            obtain ⟨y, hy, hye⟩ := lowOf_mem hne fun y : P => y 0
            exact ⟨y, Finset.mem_filter.2 ⟨hy, hye⟩⟩) fun y => y 1
        have e2 : leftEnd ((globalView col q j).image Prod.fst) 1 = x 1 := by rw [hxe]; simp [leftEnd]
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        obtain ⟨l, hl, hs, rfl⟩ := mem_vis.1 hx1
        have h3 : q l 0 ≤ q r 0 := by rw [hx2]; exact lowOf_le (fun y : P => y 0) hR
        rw [e2, ← H.level]
        exact (hlow l (fun e => h1 (e ▸ hs)) fun e => by rw [e] at h3; linarith).ne
    · have hrj : q j 0 < q r 0 := by rw [e0]; nlinarith [hbt.2]
      refine ⟨?_, ?_⟩
      · rintro (h | h)
        · rcases h _ hE with h | h
          · exact lt_asymm h hbt.1
          · exact hbt.1.ne h.1
        · rcases h _ hR with h | h
          · exact lt_asymm h hrj
          · exact hrj.ne' h.1
      · have hr : leftEnd ((globalView col q j).image Prod.fst) = q e' := by
          refine InnerPoint.leftEnd_eq hE fun x hx hne => ?_
          obtain ⟨l, hl, hs, rfl⟩ := mem_vis.1 hx
          exact (H.between (fun e => hne (by rw [e])) fun e => h1 (e ▸ hs)).1
        rw [hr]
        obtain ⟨x, hx, hxe⟩ := lowOf_mem (S := ((globalView col q j).image Prod.fst).filter fun y =>
          y 0 = highOf ((globalView col q j).image Prod.fst) fun y => y 0) (by
            obtain ⟨y, hy, hye⟩ := lowOf_mem hne fun y : P => -y 0
            exact ⟨y, Finset.mem_filter.2 ⟨hy, by unfold highOf; rw [← hye, neg_neg]⟩⟩) fun y => y 1
        have e2 : rightEnd ((globalView col q j).image Prod.fst) 1 = x 1 := by rw [hxe]; simp [rightEnd]
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        obtain ⟨l, hl, hs, rfl⟩ := mem_vis.1 hx1
        have h3 : q r 0 ≤ q l 0 := by
          rw [hx2]
          have := lowOf_le (fun y : P => -y 0) hR
          unfold highOf; linarith
        rw [e2]
        exact (hlow l (fun e => by rw [e] at h3; linarith) fun e => h1 (e ▸ hs)).ne'
  obtain ⟨e', hE', hle, h1, h2⟩ : ∃ e', SeesOpaque q j e' ∧ (j ≠ e' ∧ q e' 1 = q a 1) ∧
      ¬ (LeftTerm (q j) ((globalView col q j).image Prod.fst) ∨ RightTerm (q j) ((globalView col q j).image Prod.fst)) ∧
      ¬ (leftEnd ((globalView col q j).image Prod.fst) 1 = rightEnd ((globalView col q j).image Prod.fst) 1) := by
    rcases h with h | h
    · exact ⟨b, key a b (Or.inl ⟨rfl, rfl⟩) h, ⟨jb, H.level.symm⟩, hsum a b (Or.inl ⟨rfl, rfl⟩) h⟩
    · exact ⟨a, key b a (Or.inr ⟨rfl, rfl⟩) h, ⟨ja, rfl⟩, hsum b a (Or.inr ⟨rfl, rfl⟩) h⟩
  unfold rule5By midRule5By
  rw [ite_eq_right h1, ite_eq_left (fun h => h2 h.1), ite_eq_right]
  rintro ⟨-, h3⟩
  have := h3 _ (mem_vis.2 ⟨e', hle.1.symm, hE', rfl⟩)
  have := hlow j ja jb
  linarith [hle.2]

variable (hra : ∃ x : ℕ, 1 ≤ x ∧ x < (Finset.univ.image col).card ∧
    (Program.unit (q a) (q b) (q r)).1 ^ 2 + (Program.unit (q a) (q b) (q r)).2 ^ 2 = ((x : ℝ) / (Finset.univ.image col).card) ^ 2)
  (hw : ¬ (Codes.number col (col a) (col r) < (Finset.univ.image col).card ∧
    (Program.unit (q a) (q b) (q r)).1 ^ 2 + (Program.unit (q a) (q b) (q r)).2 ^ 2 =
      ((Codes.number col (col a) (col r) : ℝ) / (Finset.univ.image col).card) ^ 2))
include hra hw

/-- **Nobody on the semicircle has a legal view**, also if one robot is hidden from it: `r` is not on the semicircle of its colour,
whether the observer sees all `K` colours or `K - 1`. -/
theorem not_legal (htw : Twice col) (ja : j ≠ a) (hj : j ≠ r) (sa : SeesOpaque q j a) :
    ¬ LegalAt (q a) (q b) (q j) (globalView col q j) := by
  intro hL
  have H := S.diam
  have hm : 0 < m := (col a).pos
  unfold LegalAt at hL
  obtain ⟨D, hD⟩ : ∃ D, D = viewAt (q a) (q b) (q j) (globalView col q j) := ⟨_, rfl⟩
  rw [← hD] at hL
  have hseen : ∀ z c, (z, c) ∈ (chart D).seen ↔ ∃ l, l ≠ j ∧ SeesOpaque q j l ∧ cp D (q a) (q b) (q l) = z ∧ col l = c := by
    intro z c
    have e0 : (chart D).seen = D.seen.image fun o => (bend (unwarp D) o.1, o.2) := rfl
    rw [e0, Finset.mem_image]
    generalize hf : unwarp D = f
    have e1 : ∀ y, cp D (q a) (q b) y = bend f (Program.unit (q a) (q b) y) := fun y => by unfold cp; rw [hf]
    simp only [e1]
    constructor
    · rintro ⟨⟨z', c'⟩, ho, e⟩
      rw [hD] at ho
      obtain ⟨l, l1, l2, l3, l4⟩ := StageInside.mem_viewAt.1 ho
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact ⟨l, l1, l2, (congrArg (bend f) l3).trans e1, l4.trans e2⟩
    · rintro ⟨l, l1, l2, rfl, rfl⟩
      exact ⟨(Program.unit (q a) (q b) (q l), col l), by rw [hD]; exact StageInside.mem_viewAt.2 ⟨l, l1, l2, rfl, rfl⟩, rfl⟩
  have hea := cp_ends (D := D) H.level H.left
  have hcol : ∀ c, c ∈ (chart D).seen.image Prod.snd ↔ ∃ l, l ≠ j ∧ SeesOpaque q j l ∧ col l = c := fun c => by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨z, c'⟩, h, rfl⟩; obtain ⟨l, l1, l2, -, l4⟩ := (hseen _ _).1 h; exact ⟨l, l1, l2, l4⟩
    · rintro ⟨l, l1, l2, l3⟩; exact ⟨_, (hseen _ _).2 ⟨l, l1, l2, rfl, l3⟩, rfl⟩
  have hend : ∀ c, (endL, c) ∈ (chart D).seen ↔ c = col a := fun c => by
    rw [hseen]
    constructor
    · rintro ⟨l, -, -, l3, l4⟩
      rw [← l4, S.inj (cp_inj hm H.left (l3.trans hea.1.symm))]
    · rintro rfl; exact ⟨a, ja.symm, sa, hea.1, rfl⟩
  have hoffC : ¬ OnC (Program.unit (q a) (q b) (q r)) := fun h => S.off ((unit_onC H.left).1 h)
  have hbr : cp D (q a) (q b) (q r) = Program.unit (q a) (q b) (q r) := by
    show bend _ _ = _; unfold bend; rw [ite_eq_right fun h => hoffC h.1]
  have hneg : (Program.unit (q a) (q b) (q r)).2 < 0 := (unit_neg H.left).2 (H.below r S.ra S.rb).1
  have hin : (Program.unit (q a) (q b) (q r), col r) ∈ (chart D).inner := by
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(hseen _ _).2 ⟨r, hj.symm, S.sees_r hj, hbr, rfl⟩,
      fun h => ?_, fun h => ?_⟩, fun h => hoffC h.1⟩, hoffC⟩
    · simp only at h; rw [h] at hneg; exact lt_irrefl _ hneg
    · simp only at h; rw [h] at hneg; exact lt_irrefl _ hneg
  obtain ⟨s1, s2⟩ := hL.1.2.2.2 _ hin
  simp only at s1 s2
  have hka : col r ≠ col a := fun h => by
    unfold View.rank at s1; rw [ite_eq_left ((hend _).2 h)] at s1; exact lt_irrefl _ s1
  have hrank : (chart D).rank (col r) = (((chart D).seen.image Prod.snd).filter fun c' => c' ≠ col a ∧ c' < col r).card + 1 := by
    unfold View.rank; rw [ite_eq_right fun h => hka ((hend _).1 h)]
    congr 2
    refine Finset.filter_congr fun c _ => ?_
    rw [hend]
  obtain ⟨x, x1, x2, x3⟩ := hra
  have hsub : (chart D).seen.image Prod.snd ⊆ Finset.univ.image col := fun c hc => by
    obtain ⟨l, -, -, h⟩ := (hcol c).1 hc; exact h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l)
  by_cases hall : Finset.univ.image col ⊆ (chart D).seen.image Prod.snd
  · -- all colours are seen
    have e := Finset.Subset.antisymm hsub hall
    refine hw ?_
    have e1 : (chart D).rank (col r) = Codes.number col (col a) (col r) := by
      rw [hrank, e]; unfold Codes.number; rw [ite_eq_right hka]
    have e2 : (chart D).k = (Finset.univ.image col).card := by unfold View.k; rw [e]
    rw [e1, e2] at s1 s2
    exact ⟨s1, s2⟩
  · -- one colour is hidden
    obtain ⟨c0, c1, c2⟩ := Finset.not_subset.1 hall
    have hid : ∀ c ∈ Finset.univ.image col, c ∉ (chart D).seen.image Prod.snd → ∃ l, j ≠ l ∧ ¬ SeesOpaque q j l ∧ col l = c := by
      intro c h1 h2
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨l', l1, l2⟩ : ∃ l', l' ≠ j ∧ col l' = col l := by
        by_cases e : l = j
        · obtain ⟨l', h3, h4⟩ := htw l; exact ⟨l', e ▸ h3, h4⟩
        · exact ⟨l, e, rfl⟩
      exact ⟨l', l1.symm, fun h => h2 ((hcol _).2 ⟨l', l1, h, l2⟩), l2⟩
    obtain ⟨l0, l1, l2, l3⟩ := hid c0 c1 c2
    have e : (chart D).seen.image Prod.snd = (Finset.univ.image col).erase c0 := by
      refine Finset.Subset.antisymm (fun c hc => Finset.mem_erase.2 ⟨fun e => c2 (e ▸ hc), hsub hc⟩) fun c hc => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hc
      by_contra h3
      obtain ⟨l', k1, k2, k3⟩ := hid c h2 h3
      exact h1 (by rw [← k3, ← l3, S.one_hidden hj k1 l1 k2 l2])
    have hk : (chart D).k = (Finset.univ.image col).card - 1 := by unfold View.k; rw [e, Finset.card_erase_of_mem c1]
    generalize (Finset.univ.image col).card = K at *
    generalize (chart D).rank (col r) = y at *
    rw [hk] at s1 s2
    have hK : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hK1 : (0 : ℝ) < (K - 1 : ℕ) := by exact_mod_cast (by omega : 0 < K - 1)
    rw [x3] at s2
    have h1 : (x : ℝ) / K = y / (K - 1 : ℕ) := by
      have p1 : (0 : ℝ) ≤ (x : ℝ) / K := by positivity
      have p2 : (0 : ℝ) ≤ (y : ℝ) / (K - 1 : ℕ) := by positivity
      nlinarith [sq_nonneg ((x : ℝ) / K - y / (K - 1 : ℕ)), sq_nonneg ((x : ℝ) / K + y / (K - 1 : ℕ))]
    rw [div_eq_div_iff hK.ne' hK1.ne'] at h1
    have h2 : x * (K - 1) = y * K := by exact_mod_cast h1
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h2
    -- `x K' = y (K' + 1)`, so `K' + 1` divides `x`
    have h3 : (K' + 1) ∣ x := by
      refine (Nat.dvd_add_right (Dvd.intro_left y rfl : K' + 1 ∣ y * (K' + 1))).1 ?_
      rw [← h2]; exact ⟨x, by ring⟩
    exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)

end Sit

end Inside

/-! ## The two short moves while a robot is inside -/

section Moves

open Classical

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b r i j k l : Fin n} {χ : Choice} {ε : ℝ} {D : P}

/-- **A short move of robot `j` to the place `D` of the semicircle**, outwards for `ε = 1` and inwards for `ε = -1`: to no rational
multiple of `π`, and by less than a third of the way to the column of any other robot. -/
def Shf (q : Config n) (a b j : Fin n) (ε : ℝ) (D : P) : Prop :=
  OnCirc (q a) (q b) D ∧ D 1 < q a 1 ∧ (¬ ∃ t : ℚ, (Program.unit (q a) (q b) D).2 = -Real.sin (t * Real.pi)) ∧
    ∃ δ : ℝ, 0 < δ ∧ D 0 = q j 0 + ε * away (q a) (q b) (q j) * δ ∧ ∀ k, q k 0 ≠ q j 0 → 3 * δ < |q k 0 - q j 0|

theorem lower_on {A B : P} {x : ℝ} (h1 : A 0 < x) (h2 : x < B 0) :
    OnCirc A B (lower A B x) ∧ lower A B x 1 < A 1 := by
  have hr : radius A B = (B 0 - A 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hin : 0 < radius A B ^ 2 - (x - midX A B) ^ 2 := by rw [hr]; unfold midX; nlinarith
  have h3 := Real.sqrt_pos.2 hin
  have h4 := Real.sq_sqrt hin.le
  constructor
  · show (x - midX A B) ^ 2 + (A 1 - √(radius A B ^ 2 - (x - midX A B) ^ 2) - A 1) ^ 2 = radius A B ^ 2
    linear_combination h4
  · show A 1 - √(radius A B ^ 2 - (x - midX A B) ^ 2) < A 1
    linarith

/-- The step of a short move is short also for the columns of hidden robots. -/
theorem horiz_all (hq : Function.Injective q) (h : q k 0 ≠ q j 0) :
    horiz (q j) ((globalView col q j).image Prod.fst) ≤ |q k 0 - q j 0| := by
  obtain ⟨v, hv, c, c1, e⟩ := behind (col := col) (i := j) hq k
  have e0 : q k 0 - q j 0 = c * (v 0 - q j 0) := by rw [← e]; simp [out]
  have hv0 : v 0 ≠ q j 0 := fun h' => h (by rw [h', sub_self, mul_zero] at e0; linarith)
  have hvS := (Finset.mem_insert.1 hv).resolve_left fun h' => hv0 (by rw [h'])
  refine (horiz_le hvS hv0).trans ?_
  rw [e0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c)]
  nlinarith [abs_nonneg (v 0 - q j 0)]

namespace Sit

variable (S : Sit q a b r)
include S

/-- A short move along or onto the semicircle, with a good destination. -/
theorem shf_of (hj : j ≠ a ∧ j ≠ b) (hε : ε = 1 ∨ ε = -1) {δ : ℝ} (h0 : 0 < δ)
    (h1 : 3 * δ < horiz (q j) ((globalView col q j).image Prod.fst))
    (hD : D = lower (q a) (q b) (q j 0 + ε * away (q a) (q b) (q j) * δ))
    (hG : Good5 ((globalView col q j).image Prod.fst) (q j) D) : Shf q a b j ε D := by
  have H := S.diam
  obtain ⟨h2, h3⟩ := H.between hj.1 hj.2
  have hx : D 0 = q j 0 + ε * away (q a) (q b) (q j) * δ := by rw [hD]; simp [lower]
  have hall : ∀ k, q k 0 ≠ q j 0 → 3 * δ < |q k 0 - q j 0| := fun k hk => h1.trans_le (horiz_all S.inj hk)
  have ha := hall a h2.ne
  have hb := hall b h3.ne'
  rw [abs_of_neg (by linarith)] at ha
  rw [abs_of_pos (by linarith)] at hb
  have hs : ε * away (q a) (q b) (q j) = 1 ∨ ε * away (q a) (q b) (q j) = -1 := by
    rcases hε with h | h <;> rcases away_cases (q a) (q b) (q j) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] <;> norm_num
  obtain ⟨h4, h5⟩ : q a 0 < q j 0 + ε * away (q a) (q b) (q j) * δ ∧ q j 0 + ε * away (q a) (q b) (q j) * δ < q b 0 := by
    rcases hs with h | h <;> rw [h] <;> constructor <;> linarith
  obtain ⟨h6, h7⟩ := lower_on h4 h5
  rw [← hD] at h6 h7
  refine ⟨h6, h7, fun ⟨t, ht⟩ => ?_, δ, h0, hx, hall⟩
  exact good5_avoids S.inj hG H.level H.left (Or.inl (H.below j hj.1 hj.2).1.ne') (FourRise.ratPt_of H.left h6 h7 ht)

/-- The ends in sight of a robot that sees both. -/
theorem view_ends (ja : j ≠ a) (jb : j ≠ b) (sa : SeesOpaque q j a) (sb : SeesOpaque q j b) :
    q a ∈ (globalView col q j).image Prod.fst ∧ q b ∈ (globalView col q j).image Prod.fst ∧
    leftEnd ((globalView col q j).image Prod.fst) = q a ∧ rightEnd ((globalView col q j).image Prod.fst) = q b ∧
    ¬ (LeftTerm (q j) ((globalView col q j).image Prod.fst) ∨ RightTerm (q j) ((globalView col q j).image Prod.fst)) ∧
    ∀ x, ¬ Above (q a) (q b) ((globalView col q j).image Prod.fst) x := by
  have H := S.diam
  obtain ⟨h1, h2⟩ := H.between ja jb
  have hA : q a ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨a, ja.symm, sa, rfl⟩
  have hB : q b ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨b, jb.symm, sb, rfl⟩
  refine ⟨hA, hB, InnerPoint.leftEnd_eq hA fun x hx hne => ?_, InnerPoint.rightEnd_eq hB fun x hx hne => ?_, ?_, ?_⟩
  · obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx
    by_cases e : l = b
    · rw [e]; exact H.left
    · exact (H.between (fun e => hne (by rw [e])) e).1
  · obtain ⟨l, hl, -, rfl⟩ := mem_vis.1 hx
    by_cases e : l = a
    · rw [e]; exact H.left
    · exact (H.between e fun e => hne (by rw [e])).2
  · rintro (h | h)
    · rcases h _ hA with h | h
      · exact lt_asymm h h1
      · exact h1.ne h.1
    · rcases h _ hB with h | h
      · exact lt_asymm h h2
      · exact h2.ne' h.1
  · rintro x ⟨hx, h3, h4, h5⟩
    obtain ⟨l, -, -, rfl⟩ := mem_vis.1 hx
    exact not_lt.2 h5 (H.below l (fun e => h3 (by rw [e])) fun e => h4 (by rw [e])).1

/-- **What a robot of the semicircle does while `r` is inside**, both ends in sight, without a legal view. -/
theorem circle_eq (ja : j ≠ a) (jb : j ≠ b) (hj : j ≠ r) (sa : SeesOpaque q j a) (sb : SeesOpaque q j b)
    (hL : ¬ LegalAt (q a) (q b) (q j) (globalView col q j)) : rule5By χ (q j) (globalView col q j) =
      if Hold4 (chart (viewAt (q a) (q b) (q j) (globalView col q j))) (Apart3 (viewAt (q a) (q b) (q j) (globalView col q j))) then q j
      else if RatAngle (viewAt (q a) (q b) (q j) (globalView col q j)) then
        slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) else q j := by
  have H := S.diam
  obtain ⟨-, -, hl, hr, ht, hab⟩ := S.view_ends (col := col) ja jb sa sb
  have hbl := (H.below j ja jb).1
  unfold rule5By midRule5By
  rw [ite_eq_right ht, hl, hr, ite_eq_right (not_not.2 ⟨H.level, H.left⟩), ite_eq_right hbl.ne,
    ite_eq_right (not_or.2 ⟨not_lt.2 hbl.le, not_exists.2 hab⟩), ite_eq_left (S.on j ja jb hj)]
  unfold circleRule5By
  rw [ite_eq_right, ite_eq_right]
  · rintro ⟨x, ⟨hx, -⟩, h2, -⟩
    obtain ⟨l, -, -, rfl⟩ := mem_vis.1 hx
    exact h2 (disc_all H l)
  · rintro (h | h)
    · exact h _ ⟨mem_vis.2 ⟨r, hj.symm, S.sees_r hj, rfl⟩, S.inj.ne S.ra, S.inj.ne S.rb, (H.below r S.ra S.rb).1, S.off⟩
    · exact hL h.2

theorem slide_shf (hχ : Chooser χ) (ja : j ≠ a) (jb : j ≠ b) (hj : j ≠ r) (sa : SeesOpaque q j a) (sb : SeesOpaque q j b) :
    Shf q a b j 1 (slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst)) := by
  have H := S.diam
  obtain ⟨hA, hB, -⟩ := S.view_ends (col := col) ja jb sa sb
  have hz := own_not (col := col) (i := j) S.inj
  have hbl := (H.below j ja jb).1
  have hC := S.on j ja jb hj
  have hG := slide5_good5 hχ H.left hA hB hz hC hbl
  have h4 := slideStep_pos H.left hA hz (H.between ja jb).1 hbl
  have h5 : slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst) ≤ horiz (q j) ((globalView col q j).image Prod.fst) / 3 :=
    min_le_left _ _
  obtain ⟨⟨w0, w1⟩, -⟩ := hχ.unit fun w => Good5 ((globalView col q j).image Prod.fst) (q j)
    (lower (q a) (q b) (q j 0 + away (q a) (q b) (q j) * w.1 * slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst)))
  refine S.shf_of (col := col) ⟨ja, jb⟩ (Or.inl rfl) (mul_pos w0 h4) (by nlinarith) ?_ hG
  unfold slide5By aim5
  beta_reduce
  generalize (χ _).1 = w
  congr 1; ring

/-- **A robot of the semicircle stays, or makes a short move outwards** from a rational place. -/
theorem other_rule (hχ : Chooser χ) (ja : j ≠ a) (jb : j ≠ b) (hj : j ≠ r)
    (hL : SeesOpaque q j a → ¬ LegalAt (q a) (q b) (q j) (globalView col q j)) :
    rule5By χ (q j) (globalView col q j) = q j ∨ (Shf q a b j 1 (rule5By χ (q j) (globalView col q j)) ∧
      ∃ t : ℚ, (Program.unit (q a) (q b) (q j)).2 = -Real.sin (t * Real.pi)) := by
  by_cases h : SeesOpaque q j a ∧ SeesOpaque q j b
  · obtain ⟨sa, sb⟩ := h
    rw [S.circle_eq ja jb hj sa sb (hL sa)]
    split_ifs with h1 h2
    · exact Or.inl rfl
    · exact Or.inr ⟨S.slide_shf hχ ja jb hj sa sb, h2⟩
    · exact Or.inl rfl
  · exact Or.inl (S.hidden_end ja jb hj (not_and_or.1 h))

/-- With all robots in sight and a rational place it moves, unless it has to hold. -/
theorem other_moves (hχ : Chooser χ) (ja : j ≠ a) (jb : j ≠ b) (hj : j ≠ r) (sa : SeesOpaque q j a) (sb : SeesOpaque q j b)
    (hL : ¬ LegalAt (q a) (q b) (q j) (globalView col q j))
    (hH : ¬ Hold4 (chart (viewAt (q a) (q b) (q j) (globalView col q j))) (Apart3 (viewAt (q a) (q b) (q j) (globalView col q j))))
    {t : ℚ} (ht : (Program.unit (q a) (q b) (q j)).2 = -Real.sin (t * Real.pi)) :
    rule5By χ (q j) (globalView col q j) ≠ q j := by
  rw [S.circle_eq ja jb hj sa sb hL, ite_eq_right hH, ite_eq_left ⟨t, ht⟩]
  intro h
  have := (S.slide_shf (col := col) hχ ja jb hj sa sb).2.2.1
  rw [h] at this; exact this ⟨t, ht⟩

/-- **The robot inside**: it stays, if its view is legal; else it goes down onto the semicircle, inwards.  Hypotheses: it is alone in its
column, and not flanked. -/
theorem r_rule (hχ : Chooser χ) (hc : ∀ l, l ≠ r → q l 0 ≠ q r 0) (hf : ¬ Flanked ((globalView col q r).image Prod.fst) (q r))
    (hm : q r 0 ≠ midX (q a) (q b)) : (rule5By χ (q r) (globalView col q r) = q r ∨ Shf q a b r (-1) (rule5By χ (q r) (globalView col q r))) ∧
    (¬ LegalAt (q a) (q b) (q r) (globalView col q r) → Shf q a b r (-1) (rule5By χ (q r) (globalView col q r))) ∧
    (1 < (viewAt (q a) (q b) (q r) (globalView col q r)).k → LegalAt (q a) (q b) (q r) (globalView col q r) →
      rule5By χ (q r) (globalView col q r) = q r) := by
  have H := S.diam
  have hbl := H.below r S.ra S.rb
  obtain ⟨hA, hB, hl, hr, ht, hab⟩ := S.view_ends (col := col) S.ra S.rb (S.r_sees S.ra) (S.r_sees S.rb)
  have e : rule5By χ (q r) (globalView col q r) = if Clean (q a) (q b) ((globalView col q r).image Prod.fst) ∧
      1 < (viewAt (q a) (q b) (q r) (globalView col q r)).k ∧ LegalAt (q a) (q b) (q r) (globalView col q r) then q r
      else downBy χ (q a) (q b) (q r) ((globalView col q r).image Prod.fst) := by
    unfold rule5By midRule5By
    rw [ite_eq_right ht, hl, hr, ite_eq_right (not_not.2 ⟨H.level, H.left⟩), ite_eq_right hbl.1.ne,
      ite_eq_right (not_or.2 ⟨not_lt.2 hbl.1.le, not_exists.2 hab⟩), ite_eq_right S.off]
    unfold looseRule5By
    rw [ite_eq_right (not_not.2 hbl.2)]
    congr 1
    refine ite_eq_right ?_
    rintro (⟨x, hx, h1, -⟩ | h)
    · obtain ⟨l, l1, -, rfl⟩ := mem_vis.1 hx; exact hc l l1 h1
    · exact hf h
  have hdown : Shf q a b r (-1) (downBy χ (q a) (q b) (q r) ((globalView col q r).image Prod.fst)) := by
    have hex : ∃ x ∈ (globalView col q r).image Prod.fst, x 0 ≠ q r 0 := ⟨q a, hA, (H.between S.ra S.rb).1.ne⟩
    have h1 := horiz_pos hex
    have h2 := gap_pos H.left hbl.2 S.off
    have hG := down_good5 hχ hex H.left hbl.2 S.off
    obtain ⟨⟨w0, w1⟩, -⟩ := hχ.unit fun w => Good5 ((globalView col q r).image Prod.fst) (q r)
      (lower (q a) (q b) (q r 0 + w.1 * (inward (q a) (q b) (q r) *
        min (horiz (q r) ((globalView col q r).image Prod.fst) / 3) (gap (q a) (q b) (q r)))))
    have h3 : 0 < min (horiz (q r) ((globalView col q r).image Prod.fst) / 3) (gap (q a) (q b) (q r)) := lt_min (by positivity) h2
    have h4 := min_le_left (horiz (q r) ((globalView col q r).image Prod.fst) / 3) (gap (q a) (q b) (q r))
    refine S.shf_of (col := col) ⟨S.ra, S.rb⟩ (Or.inr rfl) (mul_pos w0 h3) (by nlinarith) ?_ hG
    have hin : inward (q a) (q b) (q r) = -away (q a) (q b) (q r) := by
      unfold inward away
      rcases lt_or_gt_of_ne hm with h | h
      · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]; norm_num
      · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]
    unfold downBy aim5
    rw [hin]
    beta_reduce
    generalize (χ _).1 = w
    congr 1; ring
  rw [e]
  refine ⟨?_, fun h => ?_, fun h1 h2 => ?_⟩
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr hdown
  · rw [ite_eq_right fun h' => h h'.2.2]; exact hdown
  · refine ite_eq_left ⟨⟨hab, ?_⟩, h1, h2⟩
    rintro x ⟨hx, -⟩
    obtain ⟨l, -, -, rfl⟩ := mem_vis.1 hx
    exact disc_all H l

end Sit

/-! ### The same in the global frame -/

theorem Sit.mirror (S : Sit q a b r) : Sit (fun j => Program.flip (-1) (q j)) b a r where
  diam := InnerPoint.diam_mirror S.diam
  inj := flip_inj S.inj
  ra := S.rb
  rb := S.ra
  off h := S.off ((circ_flip S.diam.level.symm).1 h)
  on l h1 h2 h3 := (circ_flip S.diam.level.symm).2 (S.on l h2 h1 h3)

theorem unit_flip' {A B : P} (hl : A 1 = B 1) (x : P) :
    Program.unit (Program.flip (-1) B) (Program.flip (-1) A) (Program.flip (-1) x) = refl (-1) (Program.unit A B x) := by
  have e2 : |(-1) * A 0 - (-1) * B 0| = |B 0 - A 0| := by congr 1; ring
  refine Prod.ext ?_ ?_
  · simp only [Program.unit, InnerPoint.refl, midX, radius, flip_fst, e2]; ring
  · simp only [Program.unit, InnerPoint.refl, radius, flip_fst, flip_snd, e2, hl]

theorem shf_mirror (hl : q a 1 = q b 1) (hm : q j 0 ≠ midX (q a) (q b))
    (h : Shf (fun j => Program.flip (-1) (q j)) b a j ε D) : Shf q a b j ε (Program.flip (-1) D) := by
  obtain ⟨h1, h2, h3, δ, h4, h5, h6⟩ := h
  have hD : Program.flip (-1) (Program.flip (-1) D) = D := flip_flip (Or.inr rfl) D
  have hu : (Program.unit (Program.flip (-1) (q b)) (Program.flip (-1) (q a)) D).2 =
      (Program.unit (q a) (q b) (Program.flip (-1) D)).2 := by
    conv_lhs => rw [← hD]
    rw [unit_flip' hl]; rfl
  refine ⟨?_, ?_, ?_, δ, h4, ?_, fun k hk => ?_⟩
  · rw [← hD] at h1; exact (circ_flip hl.symm).1 h1
  · rw [flip_snd]; rw [flip_snd] at h2; rw [hl]; exact h2
  · rw [← hu]; exact h3
  · rw [ThreeInside.away_flip hm, flip_fst] at h5
    rw [flip_fst, h5]; ring
  · have := h6 k (by rw [flip_fst, flip_fst]; intro h; exact hk (by linarith))
    rw [flip_fst, flip_fst, show (-1) * q k 0 - (-1) * q j 0 = -(q k 0 - q j 0) by ring, abs_neg] at this
    exact this

variable {p : Config n} {s : ℝ} {R : View m}

theorem dest5_eq (hs : s = 1 ∨ s = -1) (i : Fin n) : Revised.destOf (revisedFive χ) col s p i =
    Program.flip s (rule5By χ (Program.flip s (p i)) (globalView col (fun j => Program.flip s (p j)) i)) := by
  unfold Revised.destOf; rw [view_flip hs]; rfl

/-- The numbers behind the radius of `r`: it is that of a sector, and not that of its colour. -/
structure Off (R : View m) (col : Fin n → Fin m) (p : Config n) (a b r : Fin n) : Prop where
  ring : ∃ x : ℕ, 1 ≤ x ∧ x < R.k ∧ (unitOf p a b r).1 ^ 2 + (unitOf p a b r).2 ^ 2 = ((x : ℝ) / R.k) ^ 2
  wrong : ¬ (Codes.number col (col a) (col r) < R.k ∧
    (unitOf p a b r).1 ^ 2 + (unitOf p a b r).2 ^ 2 = ((Codes.number col (col a) (col r) : ℝ) / R.k) ^ 2)

theorem dest_end (S : Sit p a b r) (hs : s = 1 ∨ s = -1) (hi : i = a ∨ i = b) : Revised.destOf (revisedFive χ) col s p i = p i := by
  rw [dest5_eq hs]
  rcases hs with rfl | rfl
  · simp only [Distinct.flip_id]
    rcases hi with rfl | rfl
    · exact S.end_left
    · exact S.end_right
  · have h : rule5By χ (Program.flip (-1) (p i)) (globalView col (fun j => Program.flip (-1) (p j)) i) = Program.flip (-1) (p i) := by
      rcases hi with rfl | rfl
      · exact S.mirror.end_right
      · exact S.mirror.end_left
    rw [h, flip_flip (Or.inr rfl)]

/-- **A robot of the semicircle stays, or makes a short move outwards** from a rational place, in every frame. -/
theorem dest_other (F : Fix R col a b) (hχ : Chooser χ) (S : Sit p a b r) (O : Off R col p a b r) (hs : s = 1 ∨ s = -1)
    (ja : j ≠ a) (jb : j ≠ b) (hj : j ≠ r) (hm : p j 0 ≠ midX (p a) (p b)) :
    Revised.destOf (revisedFive χ) col s p j = p j ∨ (Shf p a b j 1 (Revised.destOf (revisedFive χ) col s p j) ∧
      ∃ t : ℚ, (unitOf p a b j).2 = -Real.sin (t * Real.pi)) := by
  rw [dest5_eq hs]
  obtain ⟨o1, o2⟩ := O
  rw [F.k_eq] at o1 o2
  rcases hs with rfl | rfl
  · simp only [Distinct.flip_id]
    exact S.other_rule hχ ja jb hj fun sa => S.not_legal o1 o2 F.twice ja hj sa
  · have e : unitOf (fun j => Program.flip (-1) (p j)) b a r = refl (-1) (unitOf p a b r) := InnerPoint.unitOf_mirror S.diam r
    have e1 : (unitOf (fun j => Program.flip (-1) (p j)) b a r).1 ^ 2 + (unitOf (fun j => Program.flip (-1) (p j)) b a r).2 ^ 2 =
        (unitOf p a b r).1 ^ 2 + (unitOf p a b r).2 ^ 2 := by rw [e]; simp only [InnerPoint.refl]; ring
    rw [← e1] at o1 o2
    rw [F.ends] at o2
    rcases S.mirror.other_rule (col := col) hχ jb ja hj fun sa => S.mirror.not_legal o1 o2 F.twice jb hj sa with h | ⟨h, t, ht⟩
    · left
      have h : rule5By χ (Program.flip (-1) (p j)) (globalView col (fun j => Program.flip (-1) (p j)) j) = Program.flip (-1) (p j) := h
      rw [h, flip_flip (Or.inr rfl)]
    · refine Or.inr ⟨shf_mirror S.diam.level hm h, t, ?_⟩
      rw [← ht]
      show _ = (unitOf (fun j => Program.flip (-1) (p j)) b a j).2
      rw [InnerPoint.unitOf_mirror S.diam]; rfl

/-- **The robot inside stays or comes down in one move**, in every frame; and it comes down if its view is not legal. -/
theorem dest_r (hχ : Chooser χ) (S : Sit p a b r) (hs : s = 1 ∨ s = -1) (hc : ∀ l, l ≠ r → p l 0 ≠ p r 0)
    (hf : ¬ ((∃ l, l ≠ r ∧ p l 1 = p r 1 ∧ p l 0 < p r 0) ∧ ∃ l, l ≠ r ∧ p l 1 = p r 1 ∧ p r 0 < p l 0))
    (hm : p r 0 ≠ midX (p a) (p b)) :
    (Revised.destOf (revisedFive χ) col s p r = p r ∨ Shf p a b r (-1) (Revised.destOf (revisedFive χ) col s p r)) ∧
    ((∀ g : Prop, ¬ Legit3 (rv (pl m p a b) col s r) g) → Shf p a b r (-1) (Revised.destOf (revisedFive χ) col s p r)) := by
  have hm0 : 0 < m := (col a).pos
  -- the view of `r`, with all robots in sight
  have legal : ∀ {q : Config n} {a' b' : Fin n}, Sit q a' b' r →
      (chart (Revised.viewIn q a' b' col r) = rv (pl m p a b) col s r) →
      LegalAt (q a') (q b') (q r) (globalView col q r) → ∃ g : Prop, Legit3 (rv (pl m p a b) col s r) g := by
    intro q a' b' Sq hch hL
    have hv : globalView col q r = allOthers q col r := by
      ext ⟨x, c⟩
      simp only [globalView, InnerPoint.allOthers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨l, ⟨h1, -⟩, h2⟩; exact ⟨l, h1, h2⟩
      · rintro ⟨l, h1, h2⟩; exact ⟨l, ⟨h1, Sq.r_sees h1.symm⟩, h2⟩
    unfold LegalAt at hL
    rw [hv, viewAt_all, hch] at hL
    exact ⟨_, hL⟩
  obtain ⟨a', b', hfr, -, -, hch⟩ := frame (col := col) hm0 S.diam S.inj hs
  rw [dest5_eq hs]
  rcases hs with rfl | rfl
  · obtain ⟨-, rfl, rfl⟩ := hfr.resolve_right fun h => by have := h.1; norm_num at this
    simp only [Distinct.flip_id] at hch ⊢
    obtain ⟨h1, h2, -⟩ := S.r_rule (col := col) hχ hc (fun ⟨⟨x, hx, x1, x2⟩, y, hy, y1, y2⟩ => hf (by
      obtain ⟨l, l1, -, rfl⟩ := mem_vis.1 hx
      obtain ⟨k, k1, -, rfl⟩ := mem_vis.1 hy
      exact ⟨⟨l, l1, x1, x2⟩, k, k1, y1, y2⟩)) hm
    exact ⟨h1, fun h => h2 fun hL => by obtain ⟨g, hg⟩ := legal S (hch r) hL; exact h g hg⟩
  · obtain ⟨-, rfl, rfl⟩ := hfr.resolve_left fun h => by have := h.1; norm_num at this
    have hmid : Program.flip (-1) (p r) 0 ≠ midX (Program.flip (-1) (p a')) (Program.flip (-1) (p b')) := by
      rw [ThreeInside.midX_flip, flip_fst]; intro h; exact hm (by linarith)
    obtain ⟨h1, h2, -⟩ := S.mirror.r_rule (col := col) hχ (fun l hl h => hc l hl (by rw [flip_fst, flip_fst] at h; linarith))
      (fun ⟨⟨x, hx, x1, x2⟩, y, hy, y1, y2⟩ => hf (by
        obtain ⟨l, l1, -, rfl⟩ := mem_vis.1 hx
        obtain ⟨k, k1, -, rfl⟩ := mem_vis.1 hy
        simp only [flip_fst, flip_snd] at x1 x2 y1 y2
        exact ⟨⟨k, k1, y1, by linarith⟩, l, l1, x1, by linarith⟩)) hmid
    refine ⟨h1.imp (fun h => ?_) fun h => shf_mirror S.diam.level hm h, fun h => ?_⟩
    · have h : rule5By χ (Program.flip (-1) (p r)) (globalView col (fun j => Program.flip (-1) (p j)) r) = Program.flip (-1) (p r) := h
      rw [h, flip_flip (Or.inr rfl)]
    · exact shf_mirror S.diam.level hm (h2 fun hL => by obtain ⟨g, hg⟩ := legal S.mirror (hch r) hL; exact h g hg)

end Moves

/-! ## From the dive back to the semicircle -/

section Back

open Classical

variable {n m : ℕ} {p q β p0 : Config n} {col : Fin n → Fin m} {a b r i j k l : Fin n} {χ : Choice} {R : View m}
  {σ : Set (Fin n)} {s : Fin n → ℝ}

/-! ### Heights in the chart, by columns -/

/-- Two places of the semicircle: the one further from the middle column is higher, also in the chart. -/
theorem chart_x (hm : 0 < m) {A B y y' : P} (hab : A 0 < B 0) (h : OnCirc A B y ∧ y 1 < A 1) (h' : OnCirc A B y' ∧ y' 1 < A 1) :
    (cp (numV n m) A B y).2 < (cp (numV n m) A B y').2 ↔ |y 0 - midX A B| < |y' 0 - midX A B| := by
  have hR := radius_pos' hab
  have hl : Low (Program.unit A B y) := ⟨(unit_onC hab).2 h.1, (unit_neg hab).2 h.2⟩
  have hl' : Low (Program.unit A B y') := ⟨(unit_onC hab).2 h'.1, (unit_neg hab).2 h'.2⟩
  have key : (Program.unit A B y).2 < (Program.unit A B y').2 ↔ |y 0 - midX A B| < |y' 0 - midX A B| := by
    rw [← sq_lt_sq]
    have e : (Program.unit A B y).2 = (y 1 - A 1) / radius A B := rfl
    have e' : (Program.unit A B y').2 = (y' 1 - A 1) / radius A B := rfl
    rw [e, e', div_lt_div_iff_of_pos_right hR]
    have c1 := h.1; have c2 := h'.1; have c3 := h.2; have c4 := h'.2
    unfold OnCirc at c1 c2
    constructor
    · intro h5; nlinarith
    · intro h5; by_contra h6; have := not_lt.1 h6; nlinarith
  rw [← key]
  exact ⟨height_of_bend hm hl hl', height_bend hm hl hl'⟩

theorem chart_side (hm : 0 < m) {A B y : P} (hab : A 0 < B 0) (h : OnCirc A B y ∧ y 1 < A 1) :
    (side (cp (numV n m) A B y) = 1 ↔ 0 < y 0 - midX A B) ∧ (side (cp (numV n m) A B y) = -1 ↔ y 0 - midX A B < 0) := by
  have hR := radius_pos' hab
  have hl : Low (Program.unit A B y) := ⟨(unit_onC hab).2 h.1, (unit_neg hab).2 h.2⟩
  have e : side (cp (numV n m) A B y) = side (Program.unit A B y) := side_bend hm hl
  rw [e]
  have e1 : (Program.unit A B y).1 = (y 0 - midX A B) / radius A B := rfl
  unfold side
  rw [e1]
  rcases lt_trichotomy (y 0 - midX A B) 0 with h1 | h1 | h1
  · have h2 := div_neg_of_neg_of_pos h1 hR
    rw [ite_eq_right (not_lt.2 h2.le), ite_eq_left h2]
    exact ⟨⟨fun h => by norm_num at h, fun h => by linarith⟩, fun _ => h1, fun _ => rfl⟩
  · rw [h1, zero_div, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    exact ⟨⟨fun h => by norm_num at h, fun h => absurd h (lt_irrefl _)⟩, fun h => by norm_num at h, fun h => absurd h (lt_irrefl _)⟩
  · have h2 := div_pos h1 hR
    rw [ite_eq_left h2]
    exact ⟨⟨fun _ => h1, fun _ => rfl⟩, fun h => by norm_num at h, fun h => by linarith⟩

/-- Two places of the semicircle are in one half of the chart if they are on one side of the middle column. -/
theorem chart_half (hm : 0 < m) {A B y y' : P} (hab : A 0 < B 0) (h : OnCirc A B y ∧ y 1 < A 1) (h' : OnCirc A B y' ∧ y' 1 < A 1)
    (h0 : y 0 ≠ midX A B) (h0' : y' 0 ≠ midX A B) :
    side (cp (numV n m) A B y) = side (cp (numV n m) A B y') ↔ 0 < (y 0 - midX A B) * (y' 0 - midX A B) := by
  obtain ⟨h1, h2⟩ := chart_side (n := n) hm hab h
  obtain ⟨h3, h4⟩ := chart_side (n := n) hm hab h'
  rcases lt_or_gt_of_ne (sub_ne_zero.2 h0) with c | c <;> rcases lt_or_gt_of_ne (sub_ne_zero.2 h0') with d | d
  · exact iff_of_true ((h2.2 c).trans (h4.2 d).symm) (mul_pos_of_neg_of_neg c d)
  · exact iff_of_false (by rw [h2.2 c, h3.2 d]; norm_num) (not_lt.2 (mul_neg_of_neg_of_pos c d).le)
  · exact iff_of_false (by rw [h1.2 c, h4.2 d]; norm_num) (not_lt.2 (mul_neg_of_pos_of_neg c d).le)
  · exact iff_of_true ((h1.2 c).trans (h3.2 d).symm) (mul_pos c d)

/-- A place that is at no rational multiple of `π` is no grid point, no heir place, and shows no code. -/
theorem irr_facts (hm : 0 < m) {A B y : P} (hab : A 0 < B 0) (h : OnCirc A B y ∧ y 1 < A 1)
    (hi : ¬ ∃ t : ℚ, (Program.unit A B y).2 = -Real.sin (t * Real.pi)) :
    (numV n m).idx (cp (numV n m) A B y) = 0 ∧ (∀ e : ℝ, (e = 1 ∨ e = -1) → cp (numV n m) A B y ≠ heirPt (numV n m) e) ∧
      (numV n m).code (cp (numV n m) A B y) = 0 := by
  have hT : ¬ Target (cp (numV n m) A B y) := fun hT => by
    obtain ⟨⟨e, -, t, -, -, h2⟩, -⟩ := target_bend (D := numV n m) hm hT
    unfold cp at h2
    rw [bend_back hm] at h2
    exact hi ⟨t, by rw [h2]; simp [polar]⟩
  have hC := (cp_low (D := numV n m) hm hab h.1 h.2).1
  refine ⟨?_, fun e he h1 => hT (h1 ▸ target_heir hm he), ?_⟩
  · by_contra h1
    exact hi (rat_of_idx hm (Nat.pos_of_ne_zero h1) hC)
  · by_contra h1
    have h2 := Nat.pos_of_ne_zero h1
    obtain ⟨-, h3⟩ := code_spec h2
    obtain ⟨e, he, h4⟩ := eq_polar hC h3
    have h5 := target_code (E := numV n m) hm he (code_lt h2)
    exact hT (by rw [h4]; exact h5)

/-! ### The state with the robot inside -/

/-- Robot `j` has made one short move outwards since the state `β`. -/
def Sl (β p : Config n) (a b r j : Fin n) : Prop :=
  (OnCirc (β a) (β b) (p j) ∧ p j 1 < β a 1) ∧ (¬ ∃ t : ℚ, (Program.unit (β a) (β b) (p j)).2 = -Real.sin (t * Real.pi)) ∧
    ∃ δ : ℝ, 0 < δ ∧ p j 0 = β j 0 + away (β a) (β b) (β j) * δ ∧ 3 * δ < |β r 0 - β j 0| ∧
      ∀ k ∈ body a b, k ≠ r → k ≠ j → 9 * δ < 4 * |β k 0 - β j 0| ∧ (p k = β k → 3 * δ < |β k 0 - β j 0|)

/-- **The state right after a dive of `r`**: all others are on the semicircle, nearer to the middle column than `r`. -/
structure Base (R : View m) (col : Fin n → Fin m) (β : Config n) (a b r : Fin n) : Prop where
  sit : Sit β a b r
  off : Off R col β a b r
  mid : ∀ j ∈ body a b, β j 0 ≠ midX (β a) (β b)
  near : ∀ j ∈ body a b, j ≠ r → |β j 0 - midX (β a) (β b)| < |β r 0 - midX (β a) (β b)|

/-- **The state while `r` is inside.** -/
structure Ins (β p : Config n) (a b r : Fin n) : Prop where
  ends : p a = β a ∧ p b = β b ∧ p r = β r
  st : ∀ j ∈ body a b, j ≠ r → p j = β j ∨ Sl β p a b r j

namespace Base

variable (C : Base R col β a b r)
include C

theorem col_ne (hj : j ∈ body a b) (hk : k ∈ body a b) (h : j ≠ k) : β j 0 ≠ β k 0 := by
  intro e
  have key : ∀ x ∈ body a b, x ≠ r → β x 0 ≠ β r 0 := fun x hx hxr e => by
    have := C.near x hx hxr; rw [e] at this; exact lt_irrefl _ this
  by_cases jr : j = r
  · subst jr; exact key k hk h.symm e.symm
  by_cases kr : k = r
  · subst kr; exact key j hj h e
  obtain ⟨j1, j2⟩ := mem_body.1 hj
  obtain ⟨k1, k2⟩ := mem_body.1 hk
  have cj := C.sit.on j j1 j2 jr
  have ck := C.sit.on k k1 k2 kr
  have lj := (C.sit.diam.below j j1 j2).1
  have lk := (C.sit.diam.below k k1 k2).1
  unfold OnCirc at cj ck
  rw [e] at cj
  refine h (C.sit.inj (P_ext e ?_))
  nlinarith

theorem sit_of (I : Ins β p a b r) (hp : Function.Injective p) : Sit p a b r where
  diam := by
    obtain ⟨ha, hb, hr⟩ := I.ends
    have H := C.sit.diam
    have hon : ∀ l, l ≠ a → l ≠ b → l ≠ r → OnCirc (β a) (β b) (p l) ∧ p l 1 < β a 1 := fun l h1 h2 h3 => by
      rcases I.st l (mem_body.2 ⟨h1, h2⟩) h3 with h | h
      · rw [h]; exact ⟨C.sit.on l h1 h2 h3, (H.below l h1 h2).1⟩
      · exact h.1
    exact ⟨by rw [ha, hb]; exact H.level, by rw [ha, hb]; exact H.left, fun l h1 h2 => by
      rw [ha, hb]
      by_cases h3 : l = r
      · rw [h3, hr]; exact H.below r C.sit.ra C.sit.rb
      · exact ⟨(hon l h1 h2 h3).2, le_of_eq (hon l h1 h2 h3).1⟩⟩
  inj := hp
  ra := C.sit.ra
  rb := C.sit.rb
  off := by rw [I.ends.1, I.ends.2.1, I.ends.2.2]; exact C.sit.off
  on l h1 h2 h3 := by
    rw [I.ends.1, I.ends.2.1]
    rcases I.st l (mem_body.2 ⟨h1, h2⟩) h3 with h | h
    · rw [h]; exact C.sit.on l h1 h2 h3
    · exact h.1.1

omit C in
/-- What a short move does to the distance from the middle column. -/
theorem away_abs {A B z : P} {x δ : ℝ} (h0 : z 0 ≠ midX A B) (hδ : 0 ≤ δ) (h : x = z 0 + away A B z * δ) :
    |x - midX A B| = |z 0 - midX A B| + δ ∧ 0 < (x - midX A B) * (z 0 - midX A B) := by
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · have e : away A B z = -1 := by unfold away; rw [ite_eq_left h1]
    rw [h, e, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    exact ⟨by ring, by nlinarith⟩
  · have e : away A B z = 1 := by unfold away; rw [ite_eq_right (not_lt.2 h1.le)]
    rw [h, e, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    exact ⟨by ring, by nlinarith⟩

/-- The position of robot `j` against `β`: outwards by `δ`, less than a third of the way to `r`. -/
theorem out_by (h : p j = β j ∨ Sl β p a b r j) (hj : j ∈ body a b) (hjr : j ≠ r) :
    ∃ δ : ℝ, 0 ≤ δ ∧ |p j 0 - midX (β a) (β b)| = |β j 0 - midX (β a) (β b)| + δ ∧
      0 < (p j 0 - midX (β a) (β b)) * (β j 0 - midX (β a) (β b)) ∧ 3 * δ < |β r 0 - β j 0| ∧
      (∀ k ∈ body a b, k ≠ r → k ≠ j → 9 * δ < 4 * |β k 0 - β j 0|) ∧ (p j = β j → δ = 0) := by
  have h0 := C.mid j hj
  rcases h with h | ⟨-, -, δ, d0, d1, d2, d3⟩
  · refine ⟨0, le_rfl, by rw [h, add_zero], by rw [h]; exact mul_self_pos.2 (sub_ne_zero.2 h0), ?_, fun k hk _ hkj => ?_, fun _ => rfl⟩
    · rw [mul_zero]; exact abs_pos.2 (sub_ne_zero.2 (C.col_ne hj (mem_body.2 ⟨C.sit.ra, C.sit.rb⟩) hjr).symm)
    · rw [mul_zero]; have := abs_pos.2 (sub_ne_zero.2 (C.col_ne hk hj hkj)); linarith
  · obtain ⟨h1, h2⟩ := away_abs h0 d0.le d1
    refine ⟨δ, d0.le, h1, h2, d2, fun k hk hkr hkj => (d3 k hk hkr hkj).1, fun e => ?_⟩
    rw [e] at h1; linarith

omit C in
theorem same_abs {x y μ : ℝ} (h : 0 < (x - μ) * (y - μ)) : |x - y| = |(|x - μ| - |y - μ|)| := by
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1, abs_of_pos h2]; congr 1; ring
  · rw [abs_of_neg h1, abs_of_neg h2, ← abs_neg]; congr 1; ring

/-- **The order in a half is kept** by the short moves. -/
theorem pair (hk : k ∈ body a b) (hkr : k ≠ r) (hj : j ∈ body a b) (hjr : j ≠ r) (h : p k = β k ∨ Sl β p a b r k)
    (hs : 0 < (β k 0 - midX (β a) (β b)) * (β j 0 - midX (β a) (β b)))
    (hlt : |β k 0 - midX (β a) (β b)| < |β j 0 - midX (β a) (β b)|) :
    |p k 0 - midX (β a) (β b)| < |β j 0 - midX (β a) (β b)| := by
  obtain ⟨δ, -, d1, -, -, d4, -⟩ := C.out_by h hk hkr
  have h1 := d4 j hj hjr fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  rw [same_abs (by rwa [mul_comm] at hs), abs_of_pos (by linarith)] at h1
  rw [d1]; linarith

/-- **One round while `r` is inside**, for every choice: the ends stay, every other robot stays or makes its only short move. -/
theorem next (F : Fix R col a b) (hχ : Chooser χ) (I : Ins β p a b r) (hp : Function.Injective p)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = step5 χ n m col σ s p) :
    (q a = β a ∧ q b = β b) ∧ (∀ j ∈ body a b, j ≠ r → q j = β j ∨ Sl β q a b r j) ∧
      (q r = p r ∨ Shf p a b r (-1) (q r)) ∧
      (r ∈ σ → (∃ l ∈ body a b, l ≠ r ∧ ix m p a b l = 0) → Shf p a b r (-1) (q r)) ∧
      ∀ j ∈ body a b, j ≠ r → q j = p j ∨ p j = β j := by
  have hm := F.hm
  have S := C.sit_of I hp
  obtain ⟨ea, eb, er⟩ := I.ends
  have hin : ∀ i, i ∈ σ → q i = Revised.destOf (revisedFive χ) col (s i) p i := fun i hi => by rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ σ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  have hen : ∀ i, i = a ∨ i = b → q i = p i := fun i hi => by
    by_cases h : i ∈ σ
    · rw [hin i h]; exact dest_end S (hs i) hi
    · exact hout i h
  have O : Off R col p a b r := by
    have e : unitOf p a b r = unitOf β a b r := by unfold unitOf; rw [ea, eb, er]
    exact ⟨by rw [e]; exact C.off.ring, by rw [e]; exact C.off.wrong⟩
  have rB : r ∈ body a b := mem_body.2 ⟨C.sit.ra, C.sit.rb⟩
  have hmid : ∀ j ∈ body a b, j ≠ r → p j 0 ≠ midX (p a) (p b) := fun j hj hjr h => by
    obtain ⟨δ, -, -, d2, -⟩ := C.out_by (I.st j hj hjr) hj hjr
    rw [ea, eb] at h
    rw [h, sub_self, zero_mul] at d2; exact lt_irrefl _ d2
  have act : ∀ j ∈ body a b, j ≠ r → q j = p j ∨ (Shf p a b j 1 (q j) ∧ ∃ t : ℚ, (unitOf p a b j).2 = -Real.sin (t * Real.pi)) := by
    intro j hj hjr
    by_cases h : j ∈ σ
    · rw [hin j h]
      exact dest_other F hχ S O (hs j) (mem_body.1 hj).1 (mem_body.1 hj).2 hjr (hmid j hj hjr)
    · exact Or.inl (hout j h)
  have slid : ∀ j ∈ body a b, j ≠ r → Sl β p a b r j → q j = p j := fun j hj hjr h => by
    refine (act j hj hjr).resolve_right fun h' => h.2.1 ?_
    obtain ⟨-, t, ht⟩ := h'
    unfold unitOf at ht; rw [ea, eb] at ht; exact ⟨t, ht⟩
  have slne : ∀ {p' : Config n}, ∀ j ∈ body a b, j ≠ r → Sl β p' a b r j → p' j ≠ β j := fun {p'} j hj hjr h e => by
    obtain ⟨-, -, δ, d0, d1, -⟩ := h
    rw [e] at d1
    have h1 : away (β a) (β b) (β j) * δ = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases away_cases (β a) (β b) (β j) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h2 <;> norm_num at h2
    · linarith
  -- where `r` is, seen from the others
  have hrc : ∀ j ∈ body a b, j ≠ r → 0 < (β j 0 - midX (β a) (β b)) * (β r 0 - midX (β a) (β b)) →
      |p j 0 - midX (β a) (β b)| < |β r 0 - midX (β a) (β b)| := fun j hj hjr h => by
    obtain ⟨δ, -, d1, -, d3, -⟩ := C.out_by (I.st j hj hjr) hj hjr
    have h1 := C.near j hj hjr
    rw [same_abs (by rwa [mul_comm] at h), abs_of_pos (by linarith)] at d3
    rw [d1]; linarith
  have hrr : β r 0 ≠ midX (β a) (β b) := C.mid r rB
  have key : ∀ j ∈ body a b, j ≠ r → 0 < (p j 0 - midX (β a) (β b)) * (β r 0 - midX (β a) (β b)) →
      |p j 0 - midX (β a) (β b)| < |β r 0 - midX (β a) (β b)| := fun j hj hjr h => by
    obtain ⟨δ, -, -, d2, -⟩ := C.out_by (I.st j hj hjr) hj hjr
    refine hrc j hj hjr ?_
    rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases mul_pos_iff.1 d2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact mul_pos h4 h2
    · linarith
    · linarith
    · exact mul_pos_of_neg_of_neg h4 h2
  have hcol : ∀ l, l ≠ r → p l 0 ≠ p r 0 := fun l hl e => by
    by_cases la : l = a
    · rw [la] at e; exact (S.diam.between C.sit.ra C.sit.rb).1.ne e
    by_cases lb : l = b
    · rw [lb] at e; exact (S.diam.between C.sit.ra C.sit.rb).2.ne' e
    rw [er] at e
    have := key l (mem_body.2 ⟨la, lb⟩) hl (by rw [e]; exact mul_self_pos.2 (sub_ne_zero.2 hrr))
    rw [e] at this; exact lt_irrefl _ this
  have hflank : ¬ ((∃ l, l ≠ r ∧ p l 1 = p r 1 ∧ p l 0 < p r 0) ∧ ∃ l, l ≠ r ∧ p l 1 = p r 1 ∧ p r 0 < p l 0) := by
    rintro ⟨⟨x, x1, x2, x3⟩, y, y1, y2, y3⟩
    have main : ∀ l, l ≠ r → p l 1 = p r 1 → 0 < (p l 0 - midX (β a) (β b)) * (β r 0 - midX (β a) (β b)) →
        ¬ |β r 0 - midX (β a) (β b)| < |p l 0 - midX (β a) (β b)| := fun l h1 h2 h3 h4 => by
      have hbl := (S.diam.below r C.sit.ra C.sit.rb).1
      have la : l ≠ a := fun e => by rw [e] at h2; linarith
      have lb : l ≠ b := fun e => by rw [e, ← S.diam.level] at h2; linarith
      exact lt_asymm h4 (key l (mem_body.2 ⟨la, lb⟩) h1 h3)
    rw [er] at x3 y3
    rcases lt_or_gt_of_ne hrr with h | h
    · refine main x x1 x2 (mul_pos_of_neg_of_neg (by linarith) (by linarith)) ?_
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · refine main y y1 y2 (mul_pos (by linarith) (by linarith)) ?_
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  have hmr : p r 0 ≠ midX (p a) (p b) := by rw [er, ea, eb]; exact hrr
  refine ⟨⟨(hen a (Or.inl rfl)).trans ea, (hen b (Or.inr rfl)).trans eb⟩, fun j hj hjr => ?_, ?_, fun hrσ hl => ?_,
    fun j hj hjr => (I.st j hj hjr).elim Or.inr fun h => Or.inl (slid j hj hjr h)⟩
  · rcases I.st j hj hjr with h | h
    · rcases act j hj hjr with h1 | ⟨⟨h1, h2, h3, δ, d0, d1, d2⟩, -⟩
      · exact Or.inl (h1.trans h)
      · rw [ea, eb] at h1 h3 d1; rw [ea] at h2
        rw [h] at d1 d2
        refine Or.inr ⟨⟨h1, h2⟩, h3, δ, d0, by rw [d1]; ring, ?_, fun k hk hkr hkj => ?_⟩
        · have := d2 r (by rw [er]; exact C.col_ne rB hj hjr.symm)
          rwa [er] at this
        · have hbc := C.col_ne hk hj hkj
          have hp0 := abs_pos.2 (sub_ne_zero.2 hbc)
          have h5 : 3 * δ < |p k 0 - β j 0| ∧ (p k 0 = β k 0 ∨ |p k 0 - β j 0| ≤ 4 / 3 * |β k 0 - β j 0|) := by
            rcases I.st k hk hkr with h6 | ⟨-, -, δ', e0, e1, -, e3⟩
            · exact ⟨d2 k (by rw [h6]; exact hbc), Or.inl (by rw [h6])⟩
            · have e4 := (e3 j hj hjr hkj.symm).2 h
              rw [abs_sub_comm] at e4
              have e5 : |p k 0 - β j 0| ≤ |β k 0 - β j 0| + δ' ∧ |β k 0 - β j 0| ≤ |p k 0 - β j 0| + δ' := by
                have e6 : |away (β a) (β b) (β k) * δ'| = δ' := by
                  rw [abs_mul, abs_of_pos e0]
                  rcases away_cases (β a) (β b) (β k) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;> norm_num
                constructor
                · calc |p k 0 - β j 0| = |(β k 0 - β j 0) + away (β a) (β b) (β k) * δ'| := by rw [e1]; congr 1; ring
                    _ ≤ _ := (abs_add_le _ _).trans (by rw [e6])
                · calc |β k 0 - β j 0| = |(p k 0 - β j 0) + -(away (β a) (β b) (β k) * δ')| := by rw [e1]; congr 1; ring
                    _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg, e6])
              refine ⟨d2 k fun e => ?_, Or.inr (by linarith [e5.1])⟩
              rw [e, sub_self, abs_zero] at e5; linarith [e5.2]
          refine ⟨?_, fun hqk => ?_⟩
          · rcases h5.2 with h6 | h6
            · rw [h6] at h5; linarith [h5.1]
            · linarith [h5.1]
          · rcases I.st k hk hkr with h6 | h6
            · rw [h6] at h5; exact h5.1
            · exact absurd ((slid k hk hkr h6).symm.trans hqk) (slne k hk hkr h6)
    · have e := slid j hj hjr h
      right
      obtain ⟨h1, h2, δ, d0, d1, d2, d3⟩ := h
      refine ⟨by rw [e]; exact h1, by rw [e]; exact h2, δ, d0, by rw [e]; exact d1, d2, fun k hk hkr hkj => ⟨(d3 k hk hkr hkj).1, fun hqk => ?_⟩⟩
      refine (d3 k hk hkr hkj).2 ?_
      rcases I.st k hk hkr with h6 | h6
      · exact h6
      · exact absurd ((slid k hk hkr h6).symm.trans hqk) (slne k hk hkr h6)
  · by_cases h : r ∈ σ
    · rw [hin r h]; exact (dest_r (col := col) (m := m) hχ S (hs r) hcol hflank hmr).1
    · exact Or.inl (hout r h)
  · rw [hin r hrσ]
    refine (dest_r (col := col) (m := m) hχ S (hs r) hcol hflank hmr).2 fun g hL => ?_
    obtain ⟨l, l1, l2, l3⟩ := hl
    have U := pl_world hm S.diam hp F.twice
    have hn : (rv (pl m p a b) col (s r) r).n = (numV n m).n := (InnerPoint.viewIn_n U (hs r) r).trans (numV_n r.pos hm).symm
    have hrC : ¬ OnC (rv (pl m p a b) col (s r) r).me := fun h => by
      have h1 := (onC_frame (hs r) _).1 h
      exact S.off ((unit_onC S.diam.left).1 ((pl_onC hm S.diam rB).1 h1))
    have hlo : (refl (s r) (pl m p a b l), col l) ∈ (rv (pl m p a b) col (s r) r).others := (w_others U (hs r)).2 ⟨l, l1, l2, rfl⟩
    have hlC : OnC (pl m p a b l) := (pl_onC hm S.diam l1).2 ((unit_onC S.diam.left).2 (S.on l (mem_body.1 l1).1 (mem_body.1 l1).2 l2))
    by_cases hA : (rv (pl m p a b) col (s r) r).Arc (refl (s r) (pl m p a b l))
    · have h1 := hL.2.2.2
      rw [ite_eq_left (Or.inr ⟨_, Finset.mem_filter.2 ⟨hlo, hA⟩⟩)] at h1
      exact hrC h1.2.1
    · have h1 := hL.1.1.2.1 _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hlo, hA⟩, (onC_frame (hs r) _).2 hlC⟩)
      rw [idx_refl, idx_num hn] at h1
      unfold ix at l3; omega

end Base

/-- **The landing gives the entry to stage 3.**  `p0` is the leaderless grid state, `β` the state after the dive, `q` the state after
the round in which `r` came down; `Ld` are the robots that became leaders in the round of the dive. -/
theorem land_entry (hm : 0 < m) (htw : Twice col) (C : Base R col β a b r) (h0 : Ring p0 a b) (hp0 : Function.Injective p0)
    (hx0 : ∀ i ∈ body a b, 0 < ix m p0 a b i) (hh0 : ∀ i ∈ body a b, hf m p0 a b i = 1 ∨ hf m p0 a b i = -1)
    (ea : β a = p0 a) (eb : β b = p0 b) {Ld : Finset (Fin n)} (hLd : Ld.card ≤ 3) (hLB : ∀ k ∈ Ld, k ∈ body a b ∧ k ≠ r)
    (hold : ∀ j ∈ body a b, j ≠ r → j ∉ Ld → β j = p0 j)
    (harc : ∀ k ∈ Ld, (numV n m).Arc (pl m β a b k) ∧ ¬ (numV n m).Quiet ((numV n m).code (pl m β a b k)))
    (hlow : ∀ k ∈ Ld, ∀ i ∈ body a b, ix m p0 a b i = rnk m p0 a b i → ¬ ht m p0 a b i < ht m p0 a b k)
    (htop : ∀ i ∈ body a b, ht m p0 a b i ≤ ht m p0 a b r) (hside : 0 < (β r 0 - midX (β a) (β b)) * (p0 r 0 - midX (β a) (β b)))
    (hpi : ∃ j ∈ body a b, j ≠ r) (hI : ∀ j ∈ body a b, j ≠ r → p j = β j ∨ Sl β p a b r j) (her : p r = β r)
    (hpe : p a = β a ∧ p b = β b) (hqe : q a = β a ∧ q b = β b)
    (hst : ∀ j ∈ body a b, j ≠ r → q j = β j ∨ Sl β q a b r j) (hkeep : ∀ j ∈ body a b, j ≠ r → q j = p j ∨ p j = β j)
    (hL : Shf p a b r (-1) (q r)) (hlate : ∃ i ∈ body a b, ix m p0 a b i ≠ rnk m p0 a b i ∧ ix m q a b i = 0) :
    Entry m p0 q a b (insert r Ld) := by
  have hn : 0 < n := a.pos
  have H := C.sit.diam
  have hab := H.left
  have rB : r ∈ body a b := mem_body.2 ⟨C.sit.ra, C.sit.rb⟩
  obtain ⟨l1, l2, l3, δ, d0, d1, d2⟩ := hL
  rw [hpe.1, hpe.2] at l1 l3 d1
  rw [hpe.1] at l2
  rw [her] at d1 d2
  have hrr : β r 0 ≠ midX (β a) (β b) := C.mid r rB
  -- the columns of the others in the old state, against the landing place
  have hcolp : ∀ j ∈ body a b, j ≠ r → 0 < (β j 0 - midX (β a) (β b)) * (β r 0 - midX (β a) (β b)) →
      3 * δ < |β r 0 - midX (β a) (β b)| - |p j 0 - midX (β a) (β b)| := fun j hj hjr h => by
    obtain ⟨ε, -, e1, e2, e3, -⟩ := C.out_by (hI j hj hjr) hj hjr
    have h1 := C.near j hj hjr
    rw [Base.same_abs (by rwa [mul_comm] at h), abs_of_pos (by linarith)] at e3
    have h2 : 0 < (p j 0 - midX (β a) (β b)) * (β r 0 - midX (β a) (β b)) := by
      rcases mul_pos_iff.1 h with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases mul_pos_iff.1 e2 with ⟨k3, k4⟩ | ⟨k3, k4⟩
      · exact mul_pos k3 k2
      · linarith
      · linarith
      · exact mul_pos_of_neg_of_neg k3 k2
    have h3 : p j 0 ≠ β r 0 := fun e => by rw [e] at e1; linarith
    have h4 := d2 j h3
    rwa [Base.same_abs h2, abs_sub_comm, abs_of_pos (by linarith)] at h4
  -- the landing place is on the side of `r`
  have hδr : δ < |β r 0 - midX (β a) (β b)| := by
    obtain ⟨j, hj, hjr⟩ := hpi
    obtain ⟨ε, -, e1, -, e3, -⟩ := C.out_by (hI j hj hjr) hj hjr
    have h1 := C.near j hj hjr
    have hs1 : |β r 0 - β j 0| ≤ |β r 0 - midX (β a) (β b)| + |β j 0 - midX (β a) (β b)| := by
      have := abs_sub (β r 0 - midX (β a) (β b)) (β j 0 - midX (β a) (β b))
      rwa [show β r 0 - midX (β a) (β b) - (β j 0 - midX (β a) (β b)) = β r 0 - β j 0 by ring] at this
    have hs2 : |p j 0 - β r 0| ≤ |p j 0 - midX (β a) (β b)| + |β r 0 - midX (β a) (β b)| := by
      have := abs_sub (p j 0 - midX (β a) (β b)) (β r 0 - midX (β a) (β b))
      rwa [show p j 0 - midX (β a) (β b) - (β r 0 - midX (β a) (β b)) = p j 0 - β r 0 by ring] at this
    by_cases hc : p j 0 = β r 0
    · exfalso
      -- then `j` is on the side of `r`
      by_cases hs : 0 < (β j 0 - midX (β a) (β b)) * (β r 0 - midX (β a) (β b))
      · have := hcolp j hj hjr hs; rw [hc] at this; linarith
      · obtain ⟨-, -, -, e2, -⟩ := C.out_by (hI j hj hjr) hj hjr
        rw [hc, mul_comm] at e2; exact hs e2
    · have := d2 j hc; linarith
  have hrabs : |q r 0 - midX (β a) (β b)| = |β r 0 - midX (β a) (β b)| - δ ∧
      0 < (q r 0 - midX (β a) (β b)) * (β r 0 - midX (β a) (β b)) := by
    rcases lt_or_gt_of_ne hrr with h1 | h1
    · have e : away (β a) (β b) (β r) = -1 := by unfold away; rw [ite_eq_left h1]
      rw [abs_of_neg (by linarith)] at hδr
      rw [d1, e, abs_of_neg (by linarith), abs_of_neg (by linarith)]
      exact ⟨by ring, mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    · have e : away (β a) (β b) (β r) = 1 := by unfold away; rw [ite_eq_right (not_lt.2 h1.le)]
      rw [abs_of_pos (by linarith)] at hδr
      rw [d1, e, abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact ⟨by ring, mul_pos (by linarith) (by linarith)⟩
  -- `r` is above all others of its half
  have hrtop : ∀ j ∈ body a b, j ≠ r → 0 < (β j 0 - midX (β a) (β b)) * (β r 0 - midX (β a) (β b)) →
      |q j 0 - midX (β a) (β b)| < |q r 0 - midX (β a) (β b)| := fun j hj hjr h => by
    have h1 := hcolp j hj hjr h
    rw [hrabs.1]
    rcases hkeep j hj hjr with h2 | h2
    · rw [h2]; linarith
    · obtain ⟨ε, -, e1, -, e3, -⟩ := C.out_by (hst j hj hjr) hj hjr
      have h3 := C.near j hj hjr
      rw [Base.same_abs (by rwa [mul_comm] at h), abs_of_pos (by linarith)] at e3
      rw [h2] at h1
      rw [e1]; linarith
  -- everybody is on the semicircle
  have hqC : ∀ j ∈ body a b, OnCirc (β a) (β b) (q j) ∧ q j 1 < β a 1 := fun j hj => by
    by_cases hjr : j = r
    · rw [hjr]; exact ⟨l1, l2⟩
    · rcases hst j hj hjr with h | h
      · rw [h]; exact ⟨C.sit.on j (mem_body.1 hj).1 (mem_body.1 hj).2 hjr, (H.below j (mem_body.1 hj).1 (mem_body.1 hj).2).1⟩
      · exact h.1
  have hplq : ∀ j, pl m q a b j = cp (numV n m) (β a) (β b) (q j) := fun j => by unfold pl; rw [hqe.1, hqe.2]
  have hplβ : ∀ j, pl m β a b j = cp (numV n m) (β a) (β b) (β j) := fun j => rfl
  have hpl0 : ∀ j, pl m p0 a b j = cp (numV n m) (β a) (β b) (p0 j) := fun j => by unfold pl; rw [ea, eb]
  have h0C : ∀ j ∈ body a b, OnCirc (β a) (β b) (p0 j) ∧ p0 j 1 < β a 1 := fun j hj => by
    rw [ea, eb]
    exact ⟨onCirc_of_onC h0.diam (h0.onC j), (h0.diam.below j (mem_body.1 hj).1 (mem_body.1 hj).2).1⟩
  have hβC : ∀ j ∈ body a b, j ≠ r → OnCirc (β a) (β b) (β j) ∧ β j 1 < β a 1 := fun j hj hjr =>
    ⟨C.sit.on j (mem_body.1 hj).1 (mem_body.1 hj).2 hjr, (H.below j (mem_body.1 hj).1 (mem_body.1 hj).2).1⟩
  have hqm : ∀ j ∈ body a b, q j 0 ≠ midX (β a) (β b) := fun j hj e => by
    by_cases hjr : j = r
    · have := hrabs.2; rw [← hjr, e, sub_self, zero_mul] at this; exact lt_irrefl _ this
    · obtain ⟨-, -, -, e2, -⟩ := C.out_by (hst j hj hjr) hj hjr
      rw [e, sub_self, zero_mul] at e2; exact lt_irrefl _ e2
  have h0m : ∀ j ∈ body a b, p0 j 0 ≠ midX (β a) (β b) := fun j hj e => by
    obtain ⟨k1, k2⟩ := chart_side (n := n) hm hab (h0C j hj)
    rw [e, sub_self, ← hpl0] at k1 k2
    rcases hh0 j hj with h | h
    · exact lt_irrefl _ (k1.1 h)
    · exact lt_irrefl _ (k2.1 h)
  have H' : Ring q a b := by
    refine ring_next h0 (hqe.1.trans ea) (hqe.2.trans eb) fun j ja jb => ?_
    rw [← ea, ← eb]
    exact ⟨(unit_onC hab).2 (hqC j (mem_body.2 ⟨ja, jb⟩)).1, (unit_neg hab).2 (hqC j (mem_body.2 ⟨ja, jb⟩)).2⟩
  -- a robot that made a short move is on no special place
  have hirr : ∀ j ∈ body a b, (j = r ∨ Sl β q a b r j) → ix m q a b j = 0 ∧
      (∀ e : ℝ, (e = 1 ∨ e = -1) → pl m q a b j ≠ heirPt (numV n m) e) ∧ (numV n m).code (pl m q a b j) = 0 := fun j hj h => by
    unfold ix
    rw [hplq]
    refine irr_facts hm hab (hqC j hj) ?_
    rcases h with h | h
    · rw [h]; exact l3
    · exact h.2.1
  -- the others: an old grid point, or a leader
  have hcase : ∀ j ∈ body a b, (j = r ∨ Sl β q a b r j) ∨ (j ≠ r ∧ j ∉ Ld ∧ pl m q a b j = pl m p0 a b j) ∨
      (j ∈ Ld ∧ pl m q a b j = pl m β a b j) := fun j hj => by
    by_cases hjr : j = r
    · exact Or.inl (Or.inl hjr)
    rcases hst j hj hjr with h | h
    · by_cases hl : j ∈ Ld
      · exact Or.inr (Or.inr ⟨hl, by rw [hplq, h]; rfl⟩)
      · exact Or.inr (Or.inl ⟨hjr, hl, by rw [hplq, h, hold j hj hjr hl, ← hpl0]⟩)
    · exact Or.inl (Or.inr h)
  have hNA : ∀ j ∈ body a b, ¬ (numV n m).Arc (pl m p0 a b j) := fun j hj hA => by
    have := hx0 j hj; unfold ix at this; rw [idx_of_arc hA] at this; exact lt_irrefl _ this
  have half0 : ∀ i ∈ body a b, ∀ j ∈ body a b, hf m p0 a b i = hf m p0 a b j ↔
      0 < (p0 i 0 - midX (β a) (β b)) * (p0 j 0 - midX (β a) (β b)) := fun i hi j hj => by
    unfold hf; rw [hpl0, hpl0]; exact chart_half hm hab (h0C i hi) (h0C j hj) (h0m i hi) (h0m j hj)
  have halfq : ∀ i ∈ body a b, ∀ j ∈ body a b, hf m q a b i = hf m q a b j ↔
      0 < (q i 0 - midX (β a) (β b)) * (q j 0 - midX (β a) (β b)) := fun i hi j hj => by
    unfold hf; rw [hplq, hplq]; exact chart_half hm hab (hqC i hi) (hqC j hj) (hqm i hi) (hqm j hj)
  have lt0 : ∀ i ∈ body a b, ∀ j ∈ body a b, ht m p0 a b i < ht m p0 a b j ↔
      |p0 i 0 - midX (β a) (β b)| < |p0 j 0 - midX (β a) (β b)| := fun i hi j hj => by
    unfold ht; rw [hpl0, hpl0]; exact chart_x hm hab (h0C i hi) (h0C j hj)
  have ltq : ∀ i ∈ body a b, ∀ j ∈ body a b, ht m q a b i < ht m q a b j ↔
      |q i 0 - midX (β a) (β b)| < |q j 0 - midX (β a) (β b)| := fun i hi j hj => by
    unfold ht; rw [hplq, hplq]; exact chart_x hm hab (hqC i hi) (hqC j hj)
  have ltq0 : ∀ i ∈ body a b, ∀ j ∈ body a b, ht m q a b i < ht m p0 a b j ↔
      |q i 0 - midX (β a) (β b)| < |p0 j 0 - midX (β a) (β b)| := fun i hi j hj => by
    unfold ht; rw [hplq, hpl0]; exact chart_x hm hab (hqC i hi) (h0C j hj)
  have sgn : ∀ j ∈ body a b, j ≠ r → 0 < (q j 0 - midX (β a) (β b)) * (β j 0 - midX (β a) (β b)) := fun j hj hjr => by
    obtain ⟨-, -, -, e2, -⟩ := C.out_by (hst j hj hjr) hj hjr; exact e2
  have tr : ∀ {x y z : ℝ}, 0 < x * y → 0 < y * z → 0 < x * z := fun {x y z} h1 h2 => by
    rcases mul_pos_iff.1 h1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases mul_pos_iff.1 h2 with ⟨k3, k4⟩ | ⟨k3, k4⟩
    · exact mul_pos k1 k4
    · linarith
    · linarith
    · exact mul_pos_of_neg_of_neg k1 k4
  have cm : ∀ {x y : ℝ}, 0 < x * y → 0 < y * x := fun h => by rwa [mul_comm] at h
  refine ⟨⟨H', fun j ja jb e he => ?_, fun j hj => ?_, fun j hj hA => ?_⟩, ?_, fun j hj hS => ?_, fun j hj => ?_, fun j hj => ?_,
    fun i hi hE hr => ?_, fun i hi hE hr k hk h1 h2 => ?_, fun i hi hE hr k hk hki h1 h2 => ?_, hlate⟩
  · have hj := mem_body.2 ⟨ja, jb⟩
    have hh : (heirPt (numV n m) e).2 = (heirPt (numV n m) 1).2 := by rw [heir_snd, heir_snd]
    rcases hcase j hj with h | ⟨-, -, h⟩ | ⟨h, h'⟩
    · exact (hirr j hj h).2.1 e he
    · intro e1
      have := hx0 j hj
      unfold ix at this
      rw [← h, e1, ThreeWaiting.heir_idx hm hh] at this; exact lt_irrefl _ this
    · intro e1
      rw [h'] at e1
      exact not_arc_heir hm (congrArg Prod.snd e1 |>.trans hh) (harc j h).1
  · obtain ⟨k1, k2⟩ := chart_side (n := n) hm hab (hqC j hj)
    rw [← hplq] at k1 k2
    rcases lt_or_gt_of_ne (sub_ne_zero.2 (hqm j hj)) with h | h
    · exact Or.inr (k2.2 h)
    · exact Or.inl (k1.2 h)
  · rcases hcase j hj with h | ⟨-, -, h⟩ | ⟨h, h'⟩
    · rw [(hirr j hj h).2.2]; exact fun h => absurd h.1 (by norm_num)
    · rw [h] at hA; exact absurd hA (hNA j hj)
    · rw [h']; exact (harc j h).2
  · exact (Finset.card_insert_le _ _).trans (by omega)
  · rcases hcase j hj with h | ⟨-, -, h⟩ | ⟨h, -⟩
    · exact absurd (hirr j hj h).2.2 hS.2
    · have := hS.1; rw [h] at this; exact absurd this (hNA j hj)
    · exact Finset.mem_insert_of_mem h
  · rcases hcase j hj with h | ⟨-, -, h⟩ | ⟨h, h'⟩
    · exact Or.inr (hirr j hj h).1
    · exact Or.inl h
    · right; unfold ix; rw [h']; exact idx_of_arc (harc j h).1
  · rcases Finset.mem_insert.1 hj with h | h
    · rw [h]; exact (hirr r rB (Or.inl rfl)).1
    · obtain ⟨hjB, hjr⟩ := hLB j h
      rcases hst j hjB hjr with h1 | h1
      · unfold ix; rw [hplq, h1]; exact idx_of_arc (harc j h).1
      · exact (hirr j hjB (Or.inr h1)).1
  all_goals
    obtain ⟨hir, hiL⟩ := not_or.1 fun h => hE (Finset.mem_insert.2 h)
    have hio := hold i hi hir hiL
    have hsi := sgn i hi hir
    rw [hio] at hsi
    have hsame : hf m q a b i = hf m p0 a b i := by
      unfold hf; rw [hplq, hpl0]
      exact (chart_half hm hab (hqC i hi) (h0C i hi) (hqm i hi) (h0m i hi)).2 hsi
  · refine ⟨hsame, not_lt.1 fun h => ?_⟩
    obtain ⟨ε, e0, e1, -⟩ := C.out_by (hst i hi hir) hi hir
    rw [hio] at e1
    have := (ltq0 i hi i hi).1 h
    linarith
  · -- the robots above
    have hs0 := (half0 k hk i hi).1 h1
    have hlt := (lt0 i hi k hk).1 h2
    by_cases hkr : k = r
    · subst hkr
      have hs1 : 0 < (β k 0 - midX (β a) (β b)) * (p0 i 0 - midX (β a) (β b)) := tr hside hs0
      refine ⟨(halfq k hk i hi).2 (tr hrabs.2 (tr hs1 (cm hsi))), (ltq i hi k hk).2 (hrtop i hi hir ?_)⟩
      rw [hio]; exact cm hs1
    by_cases hkL : k ∈ Ld
    · exact absurd h2 (hlow k hkL i hi hr)
    have hko := hold k hk hkr hkL
    have hsk := sgn k hk hkr
    rw [hko] at hsk
    refine ⟨(halfq k hk i hi).2 (tr hsk (tr hs0 (cm hsi))), (ltq i hi k hk).2 ?_⟩
    have h3 := C.pair hi hir hk hkr (hst i hi hir) (by rw [hio, hko]; exact cm hs0) (by rw [hio, hko]; exact hlt)
    obtain ⟨ε, e0, e1, -⟩ := C.out_by (hst k hk hkr) hk hkr
    linarith
  · -- the robots below
    have hsq := (halfq k hk i hi).1 h1
    refine (ltq0 k hk i hi).2 ?_
    by_cases hkr : k = r
    · exfalso
      subst hkr
      have hs1 : hf m p0 a b k = hf m p0 a b i := (half0 k hk i hi).2 (tr (tr (cm hside) (cm hrabs.2)) (tr hsq hsi))
      rcases (htop i hi).lt_or_eq with h3 | h3
      · exact h2 ⟨hs1, h3⟩
      · refine hki (hp0 (cp_inj (D := numV n m) hm h0.diam.left ?_))
        exact place_eq ((world_pl (col := col) h0 hp0 htw).onC k) ((world_pl (col := col) h0 hp0 htw).onC i) hs1 h3.symm
    have hsk := sgn k hk hkr
    have hsb : 0 < (β k 0 - midX (β a) (β b)) * (β i 0 - midX (β a) (β b)) := by
      rw [hio]; exact tr (cm hsk) (tr hsq hsi)
    have hlt : |β k 0 - midX (β a) (β b)| < |β i 0 - midX (β a) (β b)| := by
      by_cases hkL : k ∈ Ld
      · have h3 := (at_iff hm hi).2 hr
        have h4 := TwoGrid.arc_below (numV_n hn hm) hn hm (harc k hkL).1 (rnk_facts (p := p0) hn hm hi).2.1
        change _ < gh n m (rk _ _ _ i) at h4
        rw [← h3] at h4
        unfold ht at h4
        rw [hplβ, hpl0] at h4
        rw [hio]; exact (chart_x hm hab (hβC k hk hkr) (h0C i hi)).1 h4
      · have hko := hold k hk hkr hkL
        rw [hko, hio] at hsb ⊢
        have hs1 := (half0 k hk i hi).2 hsb
        have h3 : ht m p0 a b k ≤ ht m p0 a b i := not_lt.1 fun h => h2 ⟨hs1, h⟩
        refine (lt0 k hk i hi).1 (lt_of_le_of_ne h3 fun e => hki (hp0 (cp_inj (D := numV n m) hm h0.diam.left ?_)))
        exact place_eq ((world_pl (col := col) h0 hp0 htw).onC k) ((world_pl (col := col) h0 hp0 htw).onC i) hs1 e
    have := C.pair hk hkr hi hir (hst k hk hkr) hsb hlt
    rwa [hio] at this

end Back

/-! ## The dive, and the way back within two epochs -/

section Return

open Classical

variable {n m : ℕ} {p q β p0 : Config n} {col : Fin n → Fin m} {a b r i j : Fin n} {χ : Choice} {R : View m} {s : ℝ}

/-- **Where a wrong dive ends**: on the inner semicircle of a sector that is not that of the robot, in the same half, further from the
middle column. -/
theorem dive_lands (M : Num R col a b) (H : Ring p a b) (hp : Function.Injective p) (hG : Grid3 col p)
    (hn : ∀ x ∈ body a b, ¬ R.Arc (pl m p a b x)) (V : Dv R (pl m p a b) col (body a b) r) {d : P}
    (hd : d = ThreeInside.diveTo m (p a) (p b) (p r) (Finset.univ.image p) ((R.sect (R.idx (pl m p a b r)) : ℝ) / R.k)) :
    Landed (p a) (p b) (Finset.univ.image p) ((R.sect (R.idx (pl m p a b r)) : ℝ) / R.k) d ∧
      R.sect (R.idx (pl m p a b r)) ≠ Codes.number col (col a) (col r) ∧
      0 < (d 0 - midX (p a) (p b)) * (p r 0 - midX (p a) (p b)) ∧ |p r 0 - midX (p a) (p b)| < |d 0 - midX (p a) (p b)| := by
  have hm := M.fix.hm
  have W := M.wd H hp ((M.gridB H hp).1 hG)
  obtain ⟨ra, rb⟩ := mem_body.1 V.mem
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have F := M.fr H hp h1 V.mem
  have hab := H.diam.left
  have hbl := H.diam.below r ra rb
  have hO : OnCirc (p a) (p b) (p r) := onCirc_of_onC H.diam (H.onC r)
  have hch : chart (viewAt (p a) (p b) (p r) (allOthers p col r)) = rv (pl m p a b) col 1 r := by
    rw [viewAt_all, chart_view H hp M.fix.twice, pl_hat H.diam]
  have hL : Legit3 (rv (pl m p a b) col 1 r) True := (legit_iff W M.fix.ends hn F trivial V.mem).2 ⟨V.others, V.slot, V.marked⟩
  have hU : (rv (pl m p a b) col 1 r).MeU := by
    refine ⟨⟨(onC_frame h1 _).2 (W.onC r V.mem), fun h => hn r V.mem (F.arc.1 h)⟩, ?_⟩
    show (rv (pl m p a b) col 1 r).sect ((rv (pl m p a b) col 1 r).idx (refl 1 (pl m p a b r))) < _
    rw [F.idx, F.sect, F.hk]; exact V.sect
  have hS := dive_strip (z := p r) (g := True) hm hab (allOthers p col r) (by rw [hch]; exact hL) (by rw [hch]; exact hU)
  have e1 : (rv (pl m p a b) col 1 r).sect ((rv (pl m p a b) col 1 r).idx (rv (pl m p a b) col 1 r).me) =
      R.sect (R.idx (pl m p a b r)) := by
    show (rv (pl m p a b) col 1 r).sect ((rv (pl m p a b) col 1 r).idx (refl 1 (pl m p a b r))) = _
    rw [F.idx, F.sect]
  rw [hch, e1, F.hk] at hS
  obtain ⟨r0, r1, hin⟩ := hS
  have hA : p a ∈ (allOthers p col r).image Prod.fst := mem_pos.2 ⟨a, ra.symm, rfl⟩
  have hB : p b ∈ (allOthers p col r).image Prod.fst := mem_pos.2 ⟨b, rb.symm, rfl⟩
  have hLd := ThreeInside.landed hm hab hA hB hO hbl.1 r0 r1 hin
  rw [insert_all, ← hd] at hLd
  refine ⟨hLd, fun h => V.self ⟨V.slot, by rw [M.rk]; exact h⟩, ?_⟩
  -- outwards
  have hr0 : p r 0 ≠ midX (p a) (p b) := fun h => by
    refine grid_off_axis (W.onC r V.mem) (ipos W hn V.mem) ?_
    rw [← side_zero]
    show side (bend _ (unitOf p a b r)) = 0
    rw [side_bend hm (ring_low H ra rb), side_zero]
    show (p r 0 - _) / _ = 0
    rw [h, sub_self, zero_div]
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hR := radius_pos' hab
  obtain ⟨c1, c2⟩ := H.diam.between ra rb
  have p1 : 0 < horiz (p r) (Finset.univ.image p) := horiz_pos ⟨p a, Finset.mem_image_of_mem _ (Finset.mem_univ a), c1.ne⟩
  have p2 : 0 < horiz (mir (p a) (p b) (p r)) (Finset.univ.image p) := by
    have e : mir (p a) (p b) (p r) 0 = 2 * midX (p a) (p b) - p r 0 := by simp [mir]
    by_cases h : p a 0 = mir (p a) (p b) (p r) 0
    · exact horiz_pos ⟨p b, Finset.mem_image_of_mem _ (Finset.mem_univ b), fun h' => by linarith⟩
    · exact horiz_pos ⟨p a, Finset.mem_image_of_mem _ (Finset.mem_univ a), h⟩
  have p4 : 0 < diveStep m (p a) (p b) (p r) (Finset.univ.image p) := by
    have := lt_min p1 p2
    unfold diveStep; exact lt_min (by positivity) (by positivity)
  obtain ⟨⟨w0, -⟩, -⟩ := chooseTwo_unit (DiveOK m (p a) (p b) (p r) (Finset.univ.image p) ((R.sect (R.idx (pl m p a b r)) : ℝ) / R.k))
  have hu := mul_pos w0 p4
  have e0 : d 0 = p r 0 + away (p a) (p b) (p r) * ((chooseTwo (DiveOK m (p a) (p b) (p r) (Finset.univ.image p)
      ((R.sect (R.idx (pl m p a b r)) : ℝ) / R.k))).1 * diveStep m (p a) (p b) (p r) (Finset.univ.image p)) := by
    rw [hd]; unfold ThreeInside.diveTo diveAt; simp only [lower, Matrix.cons_val_zero]; ring
  obtain ⟨h2, h3⟩ := Base.away_abs hr0 hu.le e0
  exact ⟨h3, by rw [h2]; linarith⟩

theorem arc_low {v v' : ℝ × ℝ} (hm : 0 < m) (h : R.Arc v) (h' : 0 < R.idx v') : v.2 < v'.2 := by
  obtain ⟨h1, h2⟩ := idx_spec h'
  refine h.2.trans_le ?_
  rw [h2, neg_le_neg_iff]
  have ha := alpha_pos (D := R) hm
  have hI := I_alpha (D := R) hm
  have h3 : (R.idx v' : ℝ) ≤ (R.I : ℝ) - 1 := by
    have : (R.idx v' : ℝ) + 1 ≤ R.I := by exact_mod_cast h1
    linarith
  have h0 : (0 : ℝ) ≤ R.idx v' := Nat.cast_nonneg _
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos]) (by nlinarith) (by nlinarith)

/-- What the first round did, if robot `r` dived. -/
structure Dived (R : View m) (col : Fin n → Fin m) (p0 β : Config n) (a b r : Fin n) : Prop where
  num : Num R col a b
  ring : Ring p0 a b
  inj : Function.Injective p0
  grid : Grid3 col p0
  none : ∀ x ∈ body a b, ¬ R.Arc (pl m p0 a b x)
  ends : β a = p0 a ∧ β b = p0 b
  dv : Dv R (pl m p0 a b) col (body a b) r
  goes : β r = ThreeInside.diveTo m (p0 a) (p0 b) (p0 r) (Finset.univ.image p0) ((R.sect (R.idx (pl m p0 a b r)) : ℝ) / R.k)
  others : ∀ j ∈ body a b, j ≠ r → β j = p0 j ∨
    (Sig R (pl m p0 a b) col (body a b) j ∧ Sgn R (pl m p0 a b) col (body a b) j (pl m β a b j))

theorem Dived.base (D : Dived R col p0 β a b r) (hβ : Function.Injective β) : Base R col β a b r := by
  have M := D.num
  have hm := M.fix.hm
  have H := D.ring
  have W := M.wd H D.inj ((M.gridB H D.inj).1 D.grid)
  obtain ⟨ea, eb⟩ := D.ends
  obtain ⟨ra, rb⟩ := mem_body.1 D.dv.mem
  obtain ⟨L, hx, hsd, hout⟩ := dive_lands M H D.inj D.grid D.none D.dv D.goes
  have hab := H.diam.left
  have hR := radius_pos' hab
  have hk0 : 0 < R.k := (Nat.zero_le _).trans_lt D.dv.sect
  have hk : (0 : ℝ) < R.k := by exact_mod_cast hk0
  generalize hxe : R.sect (R.idx (pl m p0 a b r)) = x at L hx
  have x1 : 1 ≤ x := by rw [← hxe]; exact Nat.succ_pos _
  have x2 : x < R.k := by rw [← hxe]; exact D.dv.sect
  have hx0 : (0 : ℝ) ≤ (x : ℝ) / R.k := by positivity
  have hx3 : (x : ℝ) / R.k < 1 := (div_lt_one hk).2 (by exact_mod_cast x2)
  have hsq : (unitOf β a b r).1 ^ 2 + (unitOf β a b r).2 ^ 2 = ((x : ℝ) / R.k) ^ 2 := by
    unfold unitOf Program.unit
    simp only
    rw [ea, eb, div_pow, div_pow, ← add_div, L.circ, mul_pow, mul_div_cancel_right₀ _ (pow_pos hR 2).ne']
  have h0C : ∀ j ∈ body a b, OnCirc (p0 a) (p0 b) (p0 j) ∧ p0 j 1 < p0 a 1 := fun j hj =>
    ⟨onCirc_of_onC H.diam (H.onC j), (H.diam.below j (mem_body.1 hj).1 (mem_body.1 hj).2).1⟩
  have hC : ∀ j ∈ body a b, j ≠ r → OnCirc (p0 a) (p0 b) (β j) ∧ β j 1 < p0 a 1 := fun j hj hjr => by
    rcases D.others j hj hjr with h | ⟨-, h⟩
    · rw [h]; exact h0C j hj
    · have h1 : cp (numV n m) (p0 a) (p0 b) (β j) = pl m β a b j := by unfold pl; rw [ea, eb]
      have h2 := low_of_cp (D := numV n m) hm hab hR.ne' (by rw [h1]; exact h.low)
      exact ⟨(unit_onC hab).1 h2.1, (unit_neg hab).1 h2.2⟩
  have hside : ∀ j ∈ body a b, j ≠ r → side (cp (numV n m) (p0 a) (p0 b) (β j)) = 1 ∨ side (cp (numV n m) (p0 a) (p0 b) (β j)) = -1 := by
    intro j hj hjr
    have h1 : cp (numV n m) (p0 a) (p0 b) (β j) = pl m β a b j := by unfold pl; rw [ea, eb]
    rcases D.others j hj hjr with h | ⟨-, h⟩
    · rw [h]; exact W.side_pm hj (D.none j hj)
    · rw [h1]; exact h.half
  have hdisc : ¬ OnCirc (p0 a) (p0 b) (β r) := fun h => by
    unfold OnCirc at h
    rw [L.circ, mul_pow] at h
    have := pow_lt_one₀ hx0 hx3 two_ne_zero
    nlinarith [pow_pos hR 2]
  have H' : Diam β a b := by
    refine ⟨by rw [ea, eb]; exact H.diam.level, by rw [ea, eb]; exact H.diam.left, fun i ia ib => ?_⟩
    rw [ea, eb]
    by_cases h : i = r
    · rw [h]
      refine ⟨L.low, ?_⟩
      show _ ≤ _
      rw [L.circ, mul_pow]
      have := pow_le_one₀ (n := 2) hx0 hx3.le
      nlinarith [sq_nonneg (radius (p0 a) (p0 b))]
    · obtain ⟨h1, h2⟩ := hC i (mem_body.2 ⟨ia, ib⟩) h
      exact ⟨h2, le_of_eq h1⟩
  refine ⟨⟨H', hβ, ra, rb, by rw [ea, eb]; exact hdisc, fun l h1 h2 h3 => by rw [ea, eb]; exact (hC l (mem_body.2 ⟨h1, h2⟩) h3).1⟩,
    ⟨⟨x, x1, x2, hsq⟩, ?_⟩, fun j hj => ?_, fun j hj hjr => ?_⟩
  · rintro ⟨-, h2⟩
    rw [hsq] at h2
    refine hx ?_
    have h3 : (x : ℝ) / R.k = (Codes.number col (col a) (col r) : ℝ) / R.k :=
      (pow_left_inj₀ hx0 (by positivity) two_ne_zero).1 h2
    rw [div_left_inj' hk.ne'] at h3
    exact_mod_cast h3
  · rw [ea, eb]
    by_cases hjr : j = r
    · rw [hjr]; exact L.side
    · intro h
      obtain ⟨k1, k2⟩ := chart_side (n := n) hm hab (hC j hj hjr)
      rw [h, sub_self] at k1 k2
      rcases hside j hj hjr with h' | h'
      · exact lt_irrefl _ (k1.1 h')
      · exact lt_irrefl _ (k2.1 h')
  · rw [ea, eb]
    refine lt_of_le_of_lt ?_ hout
    rcases D.others j hj hjr with h | ⟨-, h⟩
    · rw [h]
      refine not_lt.1 fun h' => not_lt.2 (D.dv.top j hj) ((chart_x (n := n) hm hab (h0C r D.dv.mem) (h0C j hj)).2 h')
    · have h1 : cp (numV n m) (p0 a) (p0 b) (β j) = pl m β a b j := by unfold pl; rw [ea, eb]
      refine ((chart_x (n := n) hm hab (hC j hj hjr) (h0C r D.dv.mem)).1 ?_).le
      rw [h1]; exact arc_low hm h.arc (ipos W D.none D.dv.mem)

/-! ### Before anything else has moved, if nobody became a leader -/

/-- The same frame as `FourSectors.After.frame_of`, as a `Sit`. -/
theorem after_sit (F : Fix R col a b) (I : FourSectors.After R col a b p r) (hs : s = 1 ∨ s = -1) :
    ∃ a' b', Sit (fun j => Program.flip s (p j)) a' b' r ∧ (∀ j, j ∈ body a b ↔ j ≠ a' ∧ j ≠ b') ∧
      (∀ x : P, (Program.unit (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s x)).2 =
        (Program.unit (p a) (p b) x).2) ∧
      ∀ i, chart (Revised.viewIn (fun j => Program.flip s (p j)) a' b' col i) = rv (pl m p a b) col s i ∧
        Apart3 (Revised.viewIn (fun j => Program.flip s (p j)) a' b' col i) = Ap p a b := by
  obtain ⟨a', b', hb, H, -, hC, hun, hv⟩ := I.frame_of (col := col) F.hm hs
  obtain ⟨ra, rb⟩ := (hb r).1 I.mem
  refine ⟨a', b', ⟨H, (Distinct.flip_injective hs).comp I.inj, ra, rb, fun h => I.off ((hC _).1 h), fun l h1 h2 h3 => ?_⟩, hb, hun, hv⟩
  have hl := (hb l).2 ⟨h1, h2⟩
  exact (hC _).2 ((unit_onC I.diam.left).1 ((pl_onC F.hm I.diam hl).1 (I.good l hl h3).1))

/-- **The robot inside stays**, as long as nobody else has moved. -/
theorem after_r (F : Fix R col a b) (I : FourSectors.After R col a b p r) (hs : s = 1 ∨ s = -1) :
    Revised.destOf (revisedFive χ) col s p r = p r := by
  obtain ⟨a', b', S, -, -, hv⟩ := after_sit F I hs
  obtain ⟨v1, v2⟩ := hv r
  have hk := (I.view F hs I.mem).2.1
  have hL := I.legit_self F hs
  rw [dest5_eq hs, view_all I.sees hs]
  have H := S.diam
  have hbl := H.below r S.ra S.rb
  have key : rule5By χ (Program.flip s (p r)) (allOthers (fun j => Program.flip s (p j)) col r) = Program.flip s (p r) := by
    unfold rule5By
    rw [ite_eq_right (FourSectors.not_term H S.ra S.rb), (InnerPoint.ends H S.ra S.rb).1, (InnerPoint.ends H S.ra S.rb).2]
    have hcl := ThreeWaiting.clean_all (col := col) H r
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨H.level, H.left⟩), ite_eq_right hbl.1.ne,
      ite_eq_right (not_or.2 ⟨not_lt.2 hbl.1.le, not_exists.2 hcl.1⟩), ite_eq_right S.off]
    unfold looseRule5By
    rw [ite_eq_right (not_not.2 hbl.2)]
    refine ite_eq_left ⟨hcl, ?_, ?_⟩
    · rw [viewAt_all (fun j => Program.flip s (p j)) a' b' r, ← chart_k, v1, hk, F.k_eq]; exact two_card F.two
    · unfold LegalAt; rw [viewAt_all (fun j => Program.flip s (p j)) a' b' r, v1, v2]; exact hL
  rw [key, Program.flip_flip hs]

/-- **While nobody else has moved, a marked robot leaves first**: an unmarked robot holds, if somebody else is marked; a marked one
moves when it is active, and so does everybody, if nobody is marked. -/
theorem after_other (F : Fix R col a b) (hχ : Chooser χ) (I : FourSectors.After R col a b p r) (hs : s = 1 ∨ s = -1) (hj : j ∈ body a b) (hjr : j ≠ r) :
    ((∃ x, FourSectors.IsMarked R a b p x) → ¬ FourSectors.IsMarked R a b p j → Revised.destOf (revisedFive χ) col s p j = p j) ∧
    (((∃ x, FourSectors.IsMarked R a b p x) → FourSectors.IsMarked R a b p j) → Revised.destOf (revisedFive χ) col s p j ≠ p j) := by
  obtain ⟨a', b', S, hb, hun, hv⟩ := after_sit F I hs
  obtain ⟨ja, jb⟩ := (hb j).1 hj
  obtain ⟨v1, v2⟩ := hv j
  have hsee : ∀ x, j ≠ x → SeesOpaque (fun j => Program.flip s (p j)) j x := fun x h => (sees_flip hs p j x).2 (I.sees j x h)
  have hva := view_all (col := col) I.sees hs j
  have hnL : ¬ LegalAt (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s (p j))
      (globalView col (fun j => Program.flip s (p j)) j) := by
    unfold LegalAt; rw [hva, viewAt_all (fun j => Program.flip s (p j)) a' b' j, v1, v2]
    exact I.not_legit F hs hj hjr _
  obtain ⟨g1, g2, g3, g4, g5⟩ := I.good j hj hjr
  obtain ⟨hn, hk, -, -, -, hme, hW, -⟩ := I.view F hs hj
  have hmk : ∀ y, (rv (pl m p a b) col s j).mark y = R.mark y := fun y => by
    unfold View.mark View.off; rw [I_num hn, hn, hk]
  have hback := Program.flip_flip hs (p j)
  have hE := S.circle_eq (col := col) (χ := χ) ja jb hjr (hsee a' ja) (hsee b' jb) hnL
  refine ⟨fun ⟨x, hx⟩ h => ?_, fun h => ?_⟩
  · have h0 : R.mark (R.idx (pl m p a b j)) = 0 := Nat.eq_zero_of_not_pos fun h' => h ⟨hj, g1, h'⟩
    obtain ⟨-, -, -, -, -, hH⟩ := I.holds F hs hj hjr h0 hx
    rw [(InnerPoint.ends S.diam ja jb).1, (InnerPoint.ends S.diam ja jb).2, ← hva] at hH
    rw [dest5_eq hs]
    have : rule5By χ (Program.flip s (p j)) (globalView col (fun j => Program.flip s (p j)) j) = Program.flip s (p j) :=
      hE.trans (ite_eq_left hH)
    rw [this, hback]
  · obtain ⟨t, ht⟩ : ∃ t : ℚ, (Program.unit (p a) (p b) (p j)).2 = -Real.sin (t * Real.pi) :=
      rat_of_idx (D := numV n m) F.hm (by
        show 0 < (numV n m).idx (pl m p a b j)
        rw [idx_num ((numV_n j.pos F.hm).trans F.n_eq.symm)]; exact g3) g1
    have hmv := S.other_moves (col := col) hχ ja jb hjr (hsee a' ja) (hsee b' jb) hnL (fun hH => ?_) (t := t)
      ((hun (p j)).trans ht)
    · rw [dest5_eq hs]
      intro h'
      refine hmv ?_
      have := congrArg (Program.flip s) h'
      rwa [Program.flip_flip hs] at this
    · rw [hva, viewAt_all (fun j => Program.flip s (p j)) a' b' j, v1] at hH
      obtain ⟨-, -, -, -, -, h6, -, -, ⟨o, ho, h7⟩, -⟩ := hH
      obtain ⟨x, x1, -, x3, rfl⟩ := (hW o).1 ho
      rw [idx_refl, idx_num hn, hmk] at h7
      have h8 := (mark_slot (h ⟨x, x1, (I.good x x1 x3).1, h7⟩).2.2).2
      change (rv (pl m p a b) col s j).Plain ((rv (pl m p a b) col s j).idx (refl s (pl m p a b j))) at h6
      rw [idx_refl, idx_num hn] at h6
      refine h8 ?_
      unfold View.Plain View.off at h6 ⊢; rwa [I_num hn, hn] at h6

/-! ### The way back, in a run -/

/-- **After a wrong dive everybody is on the semicircle again within two epochs**, in a state from which stage 3 leads to a smaller
potential. -/
def DiveBack (St : StepRule) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n), Run St col σ c →
    ∀ (R : View m) (a b r : Fin n) (p0 : Config n) (u : ℕ), Dived R col p0 (c u) a b r →
      ∃ r0 Ex, Within σ 2 u r0 ∧ Entry m p0 (c r0) a b Ex

theorem diveBack_step5 (hχ : Chooser χ) : DiveBack (step5 χ) := by
  intro n m col σ c hr R a b r p0 u D
  have M := D.num
  have F := M.fix
  have hm := F.hm
  have hnp : 0 < n := a.pos
  have H := D.ring
  have C := D.base (hr.inj u)
  have W := M.wd H D.inj ((M.gridB H D.inj).1 D.grid)
  have hRn := M.numV
  obtain ⟨ea, eb⟩ := D.ends
  have rB := D.dv.mem
  obtain ⟨L, hx, hsd, hout⟩ := dive_lands M H D.inj D.grid D.none D.dv D.goes
  have hpi : ∃ j ∈ body a b, j ≠ r := by obtain ⟨j, h1, h2, -⟩ := other_mid F.twice F.two F.ends r; exact ⟨j, h1, h2⟩
  let Ld : Finset (Fin n) := (body a b).filter fun j => j ≠ r ∧ c u j ≠ p0 j
  have hLd : ∀ j ∈ Ld, Sig R (pl m p0 a b) col (body a b) j ∧ Sgn R (pl m p0 a b) col (body a b) j (pl m (c u) a b j) := fun j hj => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hj; exact (D.others j h1 h2).resolve_left h3
  have hsml : ∀ i ∈ body a b, ix m p0 a b i = rnk m p0 a b i → R.idx (pl m p0 a b i) ≤ R.n := fun i hi h1 => by
    unfold ix at h1; rw [idx_num hRn] at h1; rw [h1, F.n_eq]; exact (rnk_facts hnp hm hi).2.1
  have hbig : ∀ i ∈ body a b, R.n < R.idx (pl m p0 a b i) → ix m p0 a b i ≠ rnk m p0 a b i := fun i hi h1 h2 =>
    not_le.2 h1 (hsml i hi h2)
  -- one round
  have step : ∀ v, Ins (c u) (c v) a b r →
      (c (v + 1) a = c u a ∧ c (v + 1) b = c u b) ∧ (∀ j ∈ body a b, j ≠ r → c (v + 1) j = c u j ∨ Sl (c u) (c (v + 1)) a b r j) ∧
      (c (v + 1) r = c v r ∨ Shf (c v) a b r (-1) (c (v + 1) r)) ∧
      (r ∈ σ v → (∃ l ∈ body a b, l ≠ r ∧ ix m (c v) a b l = 0) → Shf (c v) a b r (-1) (c (v + 1) r)) ∧
      ∀ j ∈ body a b, j ≠ r → c (v + 1) j = c v j ∨ c v j = c u j := fun v I => by
    obtain ⟨s, hs, e⟩ := hr.step v
    exact C.next F hχ I (hr.inj v) hs e
  -- a robot that has moved stays off the grid
  have hslid : ∀ v, (c v a = c u a ∧ c v b = c u b) → ∀ j ∈ body a b, Sl (c u) (c v) a b r j → ix m (c v) a b j = 0 := by
    intro v he j hj h
    have := (irr_facts (n := n) hm C.sit.diam.left h.1 h.2.1).1
    unfold ix pl; rw [he.1, he.2]; exact this
  have keep : ∀ v, Ins (c u) (c v) a b r → ∀ j ∈ body a b, j ≠ r → ix m (c v) a b j = 0 → ix m (c (v + 1)) a b j = 0 := by
    intro v I j hj hjr h0
    obtain ⟨he, h1, -, -, h2⟩ := step v I
    rcases h1 j hj hjr with h | h
    · have e : c (v + 1) j = c v j := (h2 j hj hjr).elim id fun e => h.trans e.symm
      unfold ix pl at h0 ⊢
      rw [he.1, he.2, e, ← I.ends.1, ← I.ends.2.1]; exact h0
    · exact hslid (v + 1) he j hj h
  have I0 : Ins (c u) (c u) a b r := ⟨⟨rfl, rfl, rfl⟩, fun j _ _ => Or.inl rfl⟩
  -- the robots move, `r` first excepted
  obtain ⟨t2, ht2, I2, ⟨l, l1, l2, l3⟩, i0, i1, i2, i3⟩ : ∃ t2, Within σ 1 u t2 ∧ Ins (c u) (c t2) a b r ∧
      (∃ l ∈ body a b, l ≠ r ∧ ix m (c t2) a b l = 0) ∧
      ∃ i ∈ body a b, ix m p0 a b i ≠ rnk m p0 a b i ∧ (i = r ∨ i ≠ r ∧ ix m (c t2) a b i = 0) := by
    by_cases hne : Ld.Nonempty
    · obtain ⟨l, hl⟩ := hne
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hl
      have h3 : ix m (c u) a b l = 0 := by unfold ix; rw [idx_num hRn]; exact idx_of_arc (hLd l hl).2.arc
      refine ⟨u, ⟨le_rfl, fun T hT => hT.le⟩, I0, ⟨l, h1, h2, h3⟩, ?_⟩
      rcases (hLd l hl).1.dive W D.none D.dv.others D.dv.marked with h | h
      · exact ⟨l, h1, hbig l h1 h, Or.inr ⟨h2, h3⟩⟩
      · exact ⟨r, rB, hbig r rB h, Or.inl rfl⟩
    · -- nobody became a leader
      have hold : ∀ i, i ≠ r → c u i = p0 i := fun i hi => by
        by_cases ia : i = a
        · rw [ia]; exact ea
        by_cases ib : i = b
        · rw [ib]; exact eb
        by_contra h
        exact hne ⟨i, Finset.mem_filter.2 ⟨mem_body.2 ⟨ia, ib⟩, hi, h⟩⟩
      have hplu : ∀ j, j ≠ r → pl m (c u) a b j = pl m p0 a b j := fun j hj => by unfold pl; rw [ea, eb, hold j hj]
      have A : FourSectors.After R col a b (c u) r := FourSectors.after_dive H.diam D.inj H.onC rB (fun j hj hjr =>
        ⟨W.onC j hj, D.none j hj, ipos W D.none hj, (D.dv.others j hj hjr).1, by rw [(D.dv.others j hj hjr).2, M.rk]⟩) hold
        (Nat.succ_pos _) D.dv.sect hx L
      -- somebody who moves when active
      obtain ⟨w, w1, w2, w3⟩ : ∃ w ∈ body a b, w ≠ r ∧ ((∃ x, FourSectors.IsMarked R a b (c u) x) → FourSectors.IsMarked R a b (c u) w) := by
        by_cases h : ∃ x, FourSectors.IsMarked R a b (c u) x
        · obtain ⟨x, hx⟩ := h
          exact ⟨x, hx.1, fun e => A.inside (e ▸ hx.2.1), fun _ => hx⟩
        · obtain ⟨j, j1, j2⟩ := hpi; exact ⟨j, j1, j2, fun h' => absurd h' h⟩
      have one : ∀ v, c v = c u → ∀ j ∈ body a b, j ≠ r →
          ((∃ x, FourSectors.IsMarked R a b (c u) x) → ¬ FourSectors.IsMarked R a b (c u) j → c (v + 1) j = c u j) ∧
          (j ∈ σ v → ((∃ x, FourSectors.IsMarked R a b (c u) x) → FourSectors.IsMarked R a b (c u) j) → c (v + 1) j ≠ c u j) := by
        intro v hv j hj hjr
        obtain ⟨s, hs, e⟩ := hr.step v
        rw [hv] at e
        obtain ⟨k1, k2⟩ := after_other F hχ A (hs j) hj hjr
        have e1 : c (v + 1) j = if j ∈ σ v then Revised.destOf (revisedFive χ) col (s j) (c u) j else c u j := by rw [e]; rfl
        rw [e1]
        refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
        · split_ifs
          · exact k1 h1 h2
          · rfl
        · rw [ite_eq_left h1]; exact k2 h2
      obtain ⟨v, v1, v2, v3, v4⟩ := first_change hr.ssync w fun v _ h1 h2 h3 =>
        (one v (h1 v (by omega) le_rfl) w w1 w2).2 h2 w3 (congrFun h3 w)
      have hv := v3 v v2 le_rfl
      have Iv : Ins (c u) (c v) a b r := by rw [hv]; exact I0
      obtain ⟨he, h1, -, -, -⟩ := step v Iv
      have hrr : c (v + 1) r = c u r := by
        obtain ⟨s, hs, e⟩ := hr.step v
        rw [hv] at e
        have e1 : c (v + 1) r = if r ∈ σ v then Revised.destOf (revisedFive χ) col (s r) (c u) r else c u r := by rw [e]; rfl
        rw [e1]; split_ifs
        · exact after_r F A (hs r)
        · rfl
      obtain ⟨j, hj⟩ : ∃ j, c (v + 1) j ≠ c u j := by by_contra h; push Not at h; exact v4 (funext h)
      have hjr : j ≠ r := fun e => hj (e ▸ hrr)
      have hjB : j ∈ body a b := mem_body.2 ⟨fun e => hj (e ▸ he.1), fun e => hj (e ▸ he.2)⟩
      have hj0 := hslid (v + 1) he j hjB ((h1 j hjB hjr).resolve_left hj)
      refine ⟨v + 1, v1, ⟨⟨he.1, he.2, hrr⟩, h1⟩, ⟨j, hjB, hjr, hj0⟩, ?_⟩
      obtain ⟨x, x1, x2⟩ := D.dv.marked
      by_cases hxr : x = r
      · rw [hxr] at x2; exact ⟨r, rB, hbig r rB (mark_big x2), Or.inl rfl⟩
      · have hxm : FourSectors.IsMarked R a b (c u) x := ⟨x1, by rw [hplu x hxr]; exact W.onC x x1, by rw [hplu x hxr]; exact x2⟩
        have hjm : FourSectors.IsMarked R a b (c u) j := by
          by_contra h; exact hj ((one v hv j hjB hjr).1 ⟨x, hxm⟩ h)
        have h2 := hjm.2.2
        rw [hplu j hjr] at h2
        exact ⟨j, hjB, hbig j hjB (mark_big h2), Or.inr ⟨hjr, hj0⟩⟩
  -- `r` comes down at its next activity
  have stay : ∀ v, t2 ≤ v → (∀ v', t2 ≤ v' → v' ≤ v → c v' r = c t2 r) → Ins (c u) (c v) a b r ∧ ix m (c v) a b l = 0 ∧
      (i0 = r ∨ i0 ≠ r ∧ ix m (c v) a b i0 = 0) := by
    intro v hv
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hv
    clear hv
    induction d with
    | zero => intro _; exact ⟨I2, l3, i3⟩
    | succ d ih =>
      intro h
      obtain ⟨I, h1, h2⟩ := ih fun v' a b => h v' a (by omega)
      obtain ⟨he, h3, -, -, -⟩ := step _ I
      exact ⟨⟨⟨he.1, he.2, (h (t2 + d + 1) (by omega) le_rfl).trans I2.ends.2.2⟩, h3⟩, keep _ I l l1 l2 h1,
        h2.imp_right fun h2 => ⟨h2.1, keep _ I i0 i1 h2.1 h2.2⟩⟩
  have offr : ∀ v, Ins (c u) (c v) a b r → ∀ y, Shf (c v) a b r (-1) y → y ≠ c u r := fun v I y h e => by
    have := h.1
    rw [I.ends.1, I.ends.2.1, e] at this
    exact C.sit.off this
  obtain ⟨v, v1, v2, v3, v4⟩ := first_change (c := fun v => c v r) hr.ssync r fun v h1 h2 h3 => by
    obtain ⟨I, h4, -⟩ := stay v h1 h2
    rw [I2.ends.2.2]
    exact offr v I _ ((step v I).2.2.2.1 h3 ⟨l, l1, l2, h4⟩)
  obtain ⟨I, h4, h5⟩ := stay v v2 v3
  obtain ⟨he, h6, h7, -, h8⟩ := step v I
  have hland := h7.resolve_left fun h => v4 (h.trans (v3 v v2 le_rfl))
  refine ⟨v + 1, insert r Ld, ht2.trans v1, ?_⟩
  refine land_entry (p := c v) (R := R) (col := col) hm F.twice C H D.inj (fun i hi => ?_) (fun i hi => W.side_pm hi (D.none i hi)) ea eb
    (sig_card W D.none Ld fun i hi => (hLd i hi).1) (fun k hk => ?_) (fun j hj hjr hjL => ?_) (fun k hk => ?_) (fun k hk i hi h => ?_)
    D.dv.top (by rw [ea, eb]; exact hsd) hpi I.st I.ends.2.2 ⟨I.ends.1, I.ends.2.1⟩ he h6 h8 hland ?_
  · unfold ix; rw [idx_num hRn]; exact ipos W D.none hi
  · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hk; exact ⟨h1, h2⟩
  · by_contra h; exact hjL (Finset.mem_filter.2 ⟨hj, hjr, h⟩)
  · rw [arc_num hRn, code_num hRn]
    exact ⟨(hLd k hk).2.arc, fun h => ((hLd k hk).2.quiet h).2.1 D.dv.marked⟩
  · exact not_lt.2 ((hLd k hk).1.small W D.none hi (hsml i hi h))
  · refine ⟨i0, i1, i2, ?_⟩
    rcases h5 with h | h
    · rw [h]
      obtain ⟨s1, s2, s3, -⟩ := hland
      rw [I.ends.1, I.ends.2.1] at s1 s3
      rw [I.ends.1] at s2
      have := (irr_facts (n := n) hm C.sit.diam.left ⟨s1, s2⟩ s3).1
      unfold ix pl; rw [he.1, he.2]; exact this
    · exact keep v I i0 i1 h.1 h.2

end Return

/-! ## The third part of Lemma 5 -/

section Main

open Classical

/-- **The third part of Lemma 5 for every rule that is the third revision on full semicircles**, from the one property that concerns
the robot inside, `DiveBack`. -/
theorem unledDrops_of {St : StepRule} (hS : OnCircle3 St) (hB : DiveBack St) : UnledDrops St 20 := by
  intro n m col σ c hr t hU
  obtain ⟨⟨h2, hG, hE⟩, a, b, H, hnl⟩ := hU
  have htw := hr.twice
  have hm : 0 < m := (col a).pos
  have hp := hr.inj t
  have hring : Ring (c t) a b := by
    obtain ⟨a', b', H', hC, -⟩ := id hG
    obtain ⟨rfl, rfl⟩ := diam_unique H H'
    exact ⟨H', hC⟩
  have hab : col a = col b := (sameExt_iff H).1 hE.1
  obtain ⟨R, M⟩ := exists_num hring hp htw h2 hab
  have hRn := M.numV
  have hn : ∀ x ∈ body a b, ¬ R.Arc (pl m (c t) a b x) := fun x hx h => by
    obtain ⟨xa, xb⟩ := mem_body.1 hx
    refine hnl x xa xb ((lead_iff hring hp htw xa xb).1.2 ?_)
    rw [arc_num hRn]; exact h
  have W := M.wd hring hp ((M.gridB hring hp).1 hG)
  have hx : ∀ i ∈ body a b, 0 < ix m (c t) a b i := fun i hi => by unfold ix; rw [idx_num hRn]; exact ipos W hn hi
  have now : Goal5 St n m col (c t) → ∃ u, t ≤ u ∧
      (((Goal5 St n m col (c u) ∨ Led5 n m col (c u)) ∧ ∀ T, EpochsBetween σ (20 * (Psi5 col (c t) + 1)) t T → u ≤ T) ∨
        (Unled5 n m col (c u) ∧ Psi5 col (c u) < Psi5 col (c t) ∧
          ∀ T, EpochsBetween σ (20 * (Psi5 col (c t) - Psi5 col (c u))) t T → u ≤ T)) := fun h =>
    ⟨t, le_rfl, Or.inl ⟨Or.inl h, fun T hT => hT.le⟩⟩
  by_cases hend : (∀ j ∈ body a b, R.Sorted (pl m (c t) a b j, col j)) ∧ Mk R (pl m (c t) a b) (body a b)
  · -- all are sorted and somebody is marked: the end phase
    refine now (Or.inr ⟨h2, a, b, H, hab, fun i ia ib => ?_⟩)
    have hi := mem_body.2 ⟨ia, ib⟩
    have F := M.fr hring hp (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hi
    have hg : Apart3 (Revised.viewOf col 1 (c t) i) := by
      rw [viewOf_rv hring hp (Or.inl rfl) ia ib]
      intro z hz hz'
      exfalso
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hz' ((onC_frame (Or.inl rfl) _).2 (hring.onC i))
      · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ho
        exact hz' ((onC_frame (Or.inl rfl) _).2 (hring.onC j))
    rw [chart_pl hring hp htw ia ib]
    refine ⟨(legit_iff W hab hn F hg hi).2 ⟨fun j hj _ => hend.1 j hj, (hend.1 i hi).1, hend.2⟩, fun h => hn i hi (F.arc.1 h), ?_⟩
    by_contra h
    obtain ⟨j, j1, -, j3⟩ := F.arcs_ne.1 (Finset.nonempty_iff_ne_empty.2 h)
    exact hn j j1 j3
  by_cases hdone : Done revStep3 n m col (c t)
  · refine now (Or.inl ⟨hdone.1, fun σ s hs => ?_⟩)
    rw [hS n m col σ s (c t) hp hring.circle hs]; exact hdone.2 σ s hs
  -- the first change
  obtain ⟨i, hi⟩ := ThreeWaiting.waiting_revStep3 n m col (c t) htw hp hdone
  obtain ⟨v, v1, v2, v3, v4⟩ := first_change hr.ssync i fun r _ h1 h3 h4 => by
    have hrt : c r = c t := h1 r (by omega) le_rfl
    obtain ⟨s, hs, e⟩ := hS.step hr (r := r) (by rw [hrt]; exact hring)
    rw [hrt] at e
    exact hi (σ r) s hs h3 (by rw [← e, h4])
  have hvt := v3 v v2 le_rfl
  obtain ⟨s, hs, e⟩ := hS.step hr (r := v) (by rw [hvt]; exact hring)
  rw [hvt] at e
  obtain ⟨⟨qa, qb⟩, act⟩ := first_round M hring hp hG hn hend hs e
  have finish : ∀ r0 Ex, Within σ 3 t r0 → Entry m (c t) (c r0) a b Ex → ∃ u, t ≤ u ∧
      (((Goal5 St n m col (c u) ∨ Led5 n m col (c u)) ∧ ∀ T, EpochsBetween σ (20 * (Psi5 col (c t) + 1)) t T → u ≤ T) ∨
        (Unled5 n m col (c u) ∧ Psi5 col (c u) < Psi5 col (c t) ∧
          ∀ T, EpochsBetween σ (20 * (Psi5 col (c t) - Psi5 col (c u))) t T → u ≤ T)) := fun r0 Ex h1 h3 => by
    obtain ⟨u, u1, u2⟩ := entry_ends hS hr h2 hab hring hx h3 h1
    exact ⟨u, u1, u2.imp (fun h => ⟨Or.inr h.1, h.2.2⟩) fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  by_cases hdv : ∃ r ∈ body a b, Dv R (pl m (c t) a b) col (body a b) r ∧
      c (v + 1) r = ThreeInside.diveTo m (c t a) (c t b) (c t r) (Finset.univ.image (c t)) ((R.sect (R.idx (pl m (c t) a b r)) : ℝ) / R.k)
  · obtain ⟨r, hrB, hrD, hrT⟩ := hdv
    have D : Dived R col (c t) (c (v + 1)) a b r := by
      refine ⟨M, hring, hp, hG, hn, ⟨qa, qb⟩, hrD, hrT, fun j hj hjr => ?_⟩
      rcases act j hj with h | h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hrD.others j hj hjr) h.self
    obtain ⟨r0, Ex, h1, h3⟩ := hB n m col σ c hr R a b r (c t) (v + 1) D
    exact finish r0 Ex (v1.trans h1) h3
  · rcases first_circle M hring hp (hr.inj _) hG hn qa qb v4 fun j hj => by
      rcases act j hj with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd ⟨j, hj, h⟩ hdv with h | ⟨Ex, h⟩
    · refine ⟨v + 1, by omega, Or.inl ⟨Or.inr h, (v1.mono ?_).2⟩⟩
      omega
    · exact finish (v + 1) Ex (v1.mono (by norm_num)) h

/-- **`UnledDrops5`, the third part of Lemma 5 (p. 21) for our revised program**, for every choice of the free places. -/
theorem unledDrops5 : UnledDrops5 20 := fun χ hχ => unledDrops_of (onCircle_step5 χ) (diveBack_step5 hχ)

theorem exists_unledDrops5 : ∃ c, UnledDrops5 c := ⟨20, unledDrops5⟩

end Main

end

end MobilityMatters.Survey.Separation.Opaque.FiveUnled
