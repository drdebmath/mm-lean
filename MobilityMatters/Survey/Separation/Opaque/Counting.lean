module

public import MobilityMatters.Survey.Separation.OpaqueModel

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, step P1: counting epochs with a potential

Hub task #6854, part of the plan of #6840 for [Pyati2026Separation], Theorem 1.  **Neither Theorem 1
nor the survey's row is proved here.**  This file turns a potential into an epoch bound: a natural
number that is at most `C * n` at the start and drops in every epoch that starts before the goal
gives the goal after `C * n` epochs.

## Source

[Pyati2026Separation], arXiv version 2510.22434 (the journal version was not read).  Theorem 1,
p. 23, claims "O(n) epochs"; an epoch is "the smallest time interval in which every robot is
activated and completes one full LCM cycle at least once" (p. 4).  The stage proofs count robots per
epoch, for example "in each epoch, at least one robot settles on its assigned grid point" (p. 21) or
"in at most two consecutive epochs, at least one robot settles to its designated sector" (p. 21).
The paper states no potential and no counting lemma: the lemmas below are the bookkeeping that the
plan of #6840 adds.  That such a potential exists for the algorithm is not claimed here.

| source | Lean name | status |
|---|---|---|
| none (bookkeeping): `a + b` epochs are `a` epochs and then `b` epochs | `epochsBetween_split` | PROVED |
| none: a potential that drops in every epoch, for one stage of a run | `stage_reached_of_potential` | PROVED |
| none: the same with a drop in every `q` epochs, `q * m` epochs in all | `stage_reached_of_potential_every` | PROVED |
| none: one stage that is the whole run | `reached_of_potential` | PROVED |
| none: the form with a possible last epoch that reaches the goal without a drop | `reached_succ_of_potential` | PROVED |
| none: two stages one after the other | `reached_add` | PROVED |
| none: a potential that never grows and drops in one round of the epoch | `epoch_drop_of_round_drop` | PROVED |
| none: the same, from one robot whose activation makes it drop | `epoch_drop_of_robot` | PROVED |
| sanity: the number of epochs cannot be lowered | `reached_of_potential_sharp` | PROVED |
| Definition 1, p. 4: the goal persists once it holds | `holdsFrom_monotone`, `holdsFrom_of_done` | PROVED |
| the potential gives `TimeBound` of the model | `timeBound_of_potential`, `timeBound_of_done_potential` | PROVED |
| Theorem 1, p. 23, from one program with such a potential | `theorem1_of_potential` | PROVED (the implication only) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |
| row `obligation_Pyati2026Separation_v_opaque_0` | the claims file | STATED ONLY |

## How to use it

* The run is abstract in the first part: a round schedule `σ`, a goal `Q t` ("the goal holds from
  round `t` on") and a potential `Φ t`.  The potential may depend on the whole run, so an invariant
  of the run can be used when its drop is proved.
* The drop is asked only for epochs that **start before the goal**.  Under a fair schedule this
  forces `Q s` when `Φ s = 0`, so exactly `Φ 0` epochs suffice, without an additive constant.
* No repair G1 to G6 of the algorithm is used or needed here.
-/

namespace MobilityMatters.Survey.Separation.Opaque.Counting

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Schedule
open MobilityMatters.Survey.Separation.OpaqueModel

/-! ## Counting epochs of an abstract run -/

section Abstract

variable {k : ℕ} {σ : RoundSchedule (Fin k)}

/-- Rounds that contain `a + b` consecutive epochs split into `a` epochs followed by `b` epochs. -/
theorem epochsBetween_split {b t : ℕ} :
    ∀ {a s : ℕ}, EpochsBetween σ (a + b) s t →
      ∃ u, EpochsBetween σ a s u ∧ EpochsBetween σ b u t
  | 0, s, h => ⟨s, le_rfl, by rwa [Nat.zero_add] at h⟩
  | a + 1, s, h => by
    rw [Nat.succ_add] at h
    obtain ⟨v, hv, hrest⟩ := h
    obtain ⟨u, h1, h2⟩ := epochsBetween_split hrest
    exact ⟨u, ⟨v, hv, h1⟩, h2⟩

/-- **The counting lemma for one stage.**  `A` is the condition under which the stage runs and `B`
its goal; both persist once they hold.  If the potential drops in every epoch that starts in the
stage before its goal, then a stage entered at round `s` with `Φ s ≤ m` reaches its goal within `m`
epochs. -/
theorem stage_reached_of_potential (hfair : σ.Fair) {A B : ℕ → Prop} {Φ : ℕ → ℕ}
    (hA : Monotone A) (hB : Monotone B)
    (hdrop : ∀ s u, RoundEpoch σ s u → A s → ¬ B s → Φ u < Φ s) :
    ∀ {m s t : ℕ}, A s → Φ s ≤ m → EpochsBetween σ m s t → B t
  | 0, s, t, hs, hm, h => by
    by_contra hBt
    obtain ⟨u, hu⟩ := exists_roundEpoch hfair s
    have := hdrop s u hu hs (fun hBs => hBt (hB h.le hBs))
    omega
  | m + 1, s, t, hs, hm, h => by
    by_cases hBs : B s
    · exact hB h.le hBs
    · obtain ⟨u, hu, hrest⟩ := h
      have := hdrop s u hu hs hBs
      exact stage_reached_of_potential hfair hA hB hdrop (hA hu.1 hs) (by omega) hrest

/-- **The counting lemma for one stage, with a drop in every `q` epochs.**  If the potential drops
whenever `q` consecutive epochs start in the stage before its goal, then a stage entered at round `s`
with `Φ s ≤ m` reaches its goal within `q * m` epochs. -/
theorem stage_reached_of_potential_every (hfair : σ.Fair) {q : ℕ} {A B : ℕ → Prop} {Φ : ℕ → ℕ}
    (hA : Monotone A) (hB : Monotone B)
    (hdrop : ∀ s u, EpochsBetween σ q s u → A s → ¬ B s → Φ u < Φ s) :
    ∀ {m s t : ℕ}, A s → Φ s ≤ m → EpochsBetween σ (q * m) s t → B t
  | 0, s, t, hs, hm, h => by
    by_contra hBt
    obtain ⟨u, hu⟩ := exists_epochsBetween hfair q s
    have := hdrop s u hu hs (fun hBs => hBt (hB h.le hBs))
    omega
  | m + 1, s, t, hs, hm, h => by
    by_cases hBs : B s
    · exact hB h.le hBs
    · rw [Nat.mul_succ, Nat.add_comm] at h
      obtain ⟨u, hu, hrest⟩ := epochsBetween_split h
      have := hdrop s u hu hs hBs
      exact stage_reached_of_potential_every hfair hA hB hdrop (hA hu.le hs) (by omega) hrest

/-- **The counting lemma.**  A potential that drops in every epoch that starts before the goal
gives the goal within `Φ s` epochs from round `s`. -/
theorem reached_of_potential (hfair : σ.Fair) {Q : ℕ → Prop} {Φ : ℕ → ℕ} (hQ : Monotone Q)
    (hdrop : ∀ s u, RoundEpoch σ s u → ¬ Q s → Φ u < Φ s) {m s t : ℕ} (hm : Φ s ≤ m)
    (h : EpochsBetween σ m s t) : Q t :=
  stage_reached_of_potential (A := fun _ => True) hfair (fun _ _ _ => id) hQ
    (fun s u hu _ => hdrop s u hu) trivial hm h

/-- **The counting lemma, weaker drop.**  If every epoch ends in the goal or lowers the potential,
one more epoch is enough.  No fairness is needed. -/
theorem reached_succ_of_potential {Q : ℕ → Prop} {Φ : ℕ → ℕ} (hQ : Monotone Q)
    (hdrop : ∀ s u, RoundEpoch σ s u → Q u ∨ Φ u < Φ s) :
    ∀ {m s t : ℕ}, Φ s ≤ m → EpochsBetween σ (m + 1) s t → Q t
  | m, s, t, hm, ⟨u, hu, hrest⟩ => by
    rcases hdrop s u hu with hQu | hlt
    · exact hQ hrest.le hQu
    · match m, hrest with
      | 0, _ => omega
      | m + 1, hrest => exact reached_succ_of_potential hQ hdrop (by omega) hrest

/-- **Two stages one after the other**: `a` epochs to reach `A` and `b` further epochs to reach `B`
are `a + b` epochs to reach `B`. -/
theorem reached_add {A B : ℕ → Prop} {a b s t : ℕ}
    (hA : ∀ u, EpochsBetween σ a s u → A u)
    (hB : ∀ u, A u → EpochsBetween σ b u t → B t)
    (h : EpochsBetween σ (a + b) s t) : B t := by
  obtain ⟨u, h1, h2⟩ := epochsBetween_split h
  exact hB u (hA u h1) h2

/-- **From rounds to epochs.**  A potential that never grows and drops in one round of the epoch
drops over the epoch. -/
theorem epoch_drop_of_round_drop {Φ : ℕ → ℕ} {s u r : ℕ} (hmono : ∀ t, Φ (t + 1) ≤ Φ t)
    (hsr : s ≤ r) (hru : r < u) (hr : Φ (r + 1) < Φ r) : Φ u < Φ s := by
  have hanti : Antitone Φ := antitone_nat_of_succ_le hmono
  exact ((hanti (Nat.succ_le_of_lt hru)).trans_lt hr).trans_le (hanti hsr)

/-- **From one robot to epochs.**  Suppose that the potential never grows, and that before the goal
some robot lowers it when it is activated, as long as the potential has not changed in between.
Then the potential drops in every epoch that starts before the goal. -/
theorem epoch_drop_of_robot {Q : ℕ → Prop} {Φ : ℕ → ℕ} (hmono : ∀ t, Φ (t + 1) ≤ Φ t)
    (hrobot : ∀ s, ¬ Q s → ∃ i, ∀ r, s ≤ r → Φ r = Φ s → i ∈ σ r → Φ (r + 1) < Φ r) :
    ∀ s u, RoundEpoch σ s u → ¬ Q s → Φ u < Φ s := by
  intro s u hu hs
  have hanti : Antitone Φ := antitone_nat_of_succ_le hmono
  obtain ⟨i, hi⟩ := hrobot s hs
  obtain ⟨r, hsr, hru, hir⟩ := hu.2 i
  rcases (hanti hsr).lt_or_eq with hlt | heq
  · exact (hanti hru.le).trans_lt hlt
  · exact epoch_drop_of_round_drop hmono hsr hru (hi r hsr heq hir)

/-- **Sanity: the bound is sharp.**  For every `b` there is a fair schedule, a goal and a potential
with `Φ 0 = b` that satisfy the hypotheses of `reached_of_potential`, while no smaller number of
epochs is enough. -/
theorem reached_of_potential_sharp (b : ℕ) :
    ∃ (σ : RoundSchedule (Fin 1)) (Q : ℕ → Prop) (Φ : ℕ → ℕ),
      σ.Fair ∧ Monotone Q ∧ (∀ s u, RoundEpoch σ s u → ¬ Q s → Φ u < Φ s) ∧ Φ 0 = b ∧
        ∀ m < b, ∃ t, EpochsBetween σ m 0 t ∧ ¬ Q t := by
  refine ⟨fun _ => Set.univ, fun t => b ≤ t, fun t => b - t, fun i t => ⟨t, le_rfl, trivial⟩,
    fun _ _ hst h => le_trans h hst, ?_, Nat.sub_zero b, ?_⟩
  · rintro s u ⟨-, hall⟩ hs
    obtain ⟨r, hsr, hru, -⟩ := hall 0
    show b - u < b - s
    have : ¬ b ≤ s := hs
    omega
  · intro m hm
    exact ⟨m, (epochsBetween_fsync_iff one_pos (fun _ => rfl)).2 (by omega), not_le.2 hm⟩

end Abstract

/-! ## The instance for the opaque model -/

/-- **The goal persists**: robots that are stationary in a separated configuration from round `T`
on are so from every later round on. -/
theorem holdsFrom_monotone {n m : ℕ} (col : Fin n → Fin m) (c : ℕ → Config n) :
    Monotone (opaqueGoal.holdsFrom col c) := by
  rintro T T' hT ⟨hstay, hsep⟩
  have h : c T' = c T := hstay T' hT
  exact ⟨fun t ht => (hstay t (le_trans hT ht)).trans h.symm, by rw [h]; exact hsep⟩

/-- The goal from a condition on configurations: if a `Done` configuration is separated and the
next round leaves it unchanged, then the goal holds from every round with a `Done` configuration. -/
theorem holdsFrom_of_done {n m : ℕ} {col : Fin n → Fin m} {c : ℕ → Config n}
    {Done : Config n → Prop} (hsep : ∀ t, Done (c t) → Survey.Separation.SemicirclesAt col (c t))
    (hstay : ∀ t, Done (c t) → c (t + 1) = c t) {T : ℕ} (hT : Done (c T)) :
    opaqueGoal.holdsFrom col c T := by
  refine ⟨fun t ht => ?_, hsep T hT⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [hstay t (by rw [ih]; exact hT), ih]

/-- **A potential gives an epoch bound of the model.**  If every admitted run has a potential that
is at most `b` at the start and drops in every epoch that starts before the goal, then `b` epochs
are a time bound. -/
theorem timeBound_of_potential {π : model_v_opaque.Algo} {w : model_v_opaque.World} {b : ℕ}
    (h : ∀ e : SepRun axes_v_opaque π w.1 w.junk, Admitted axes_v_opaque w.1 e →
      ∃ Φ : ℕ → ℕ, Φ 0 ≤ b ∧ ∀ s u, RoundEpoch e.sched s u →
        ¬ opaqueGoal.holdsFrom w.1.col e.pos s → Φ u < Φ s) :
    TimeBound axes_v_opaque opaqueGoal π w.1 w.junk b := by
  intro e he T hT
  have hs : Schedule.IsSSync e.sched := he.2.1
  obtain ⟨Φ, h0, hdrop⟩ := h e he
  exact reached_of_potential hs.2 (holdsFrom_monotone w.1.col e.pos) hdrop h0 hT

/-- **The same with a final condition on configurations.**  `Done` configurations are separated and
are left unchanged by every round of an admitted run, and the potential drops in every epoch that
starts in a configuration that is not `Done`. -/
theorem timeBound_of_done_potential {π : model_v_opaque.Algo} {w : model_v_opaque.World} {b : ℕ}
    (Done : Config w.1.n → Prop)
    (h : ∀ e : SepRun axes_v_opaque π w.1 w.junk, Admitted axes_v_opaque w.1 e →
      (∀ t, Done (e.pos t) → Survey.Separation.SemicirclesAt w.1.col (e.pos t)) ∧
      (∀ t, Done (e.pos t) → e.pos (t + 1) = e.pos t) ∧
      ∃ Φ : ℕ → ℕ, Φ 0 ≤ b ∧ ∀ s u, RoundEpoch e.sched s u → ¬ Done (e.pos s) → Φ u < Φ s) :
    TimeBound axes_v_opaque opaqueGoal π w.1 w.junk b := by
  refine timeBound_of_potential fun e he => ?_
  obtain ⟨hsep, hstay, Φ, h0, hdrop⟩ := h e he
  exact ⟨Φ, h0, fun s u hu hs => hdrop s u hu fun hd => hs (holdsFrom_of_done hsep hstay hd)⟩

/-- **Theorem 1 from a potential of size `O(n)`** (the implication only): it is enough to give one
program and one constant `C` such that every admitted run on every instance has a potential that is
at most `C * n` at the start and drops in every epoch that starts before the goal. -/
theorem theorem1_of_potential (π : model_v_opaque.Algo) (C : ℕ)
    (h : ∀ (w : model_v_opaque.World) (e : SepRun axes_v_opaque π w.1 w.junk),
      Admitted axes_v_opaque w.1 e →
      ∃ Φ : ℕ → ℕ, Φ 0 ≤ C * w.1.n ∧ ∀ s u, RoundEpoch e.sched s u →
        ¬ opaqueGoal.holdsFrom w.1.col e.pos s → Φ u < Φ s) :
    Theorem1 :=
  ⟨π, C, fun w => timeBound_of_potential (h w)⟩

end MobilityMatters.Survey.Separation.Opaque.Counting
