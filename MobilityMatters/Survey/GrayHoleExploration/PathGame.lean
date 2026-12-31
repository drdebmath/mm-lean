module

public import MobilityMatters.Survey.GrayHoleExploration.Models
public import MobilityMatters.Techniques.GraphInstances.PathInstance

@[expose] public section

/-!
# The game on a path with a gray hole (hub tasks #6269 and #6270)

The lower bounds of [Bhattacharya2025Perpetual] on paths are about one benign run and the sets of
agents that can be left.  This file holds the part that does not depend on the target of the
exploration: the game, its first lemmas, the proof that a round of the engine is a round of the game,
and the path with the home at an end.  It was moved here, unchanged, from the proof of hub task #6269
(`Rows/TreeAnyLower.lean`); only `gameOf`, with the winning condition as a parameter, is new.

## Table: source → Lean name → status

| Source ([Bhattacharya2025Perpetual]) | Lean name | Status |
|---|---|---|
| Sect. 2 pp. 3-5, agents on a path, a hole active in chosen rounds | `Game` | DEFINED |
| Def. 17 p. 19, consistent instances | `Game.Gd` | DEFINED |
| the game of a protocol | `gameOf` | DEFINED |
| a round of the engine is a round of the game | `abs_round`, `abs_run` | PROVED |
| the path with `m + 2` nodes and the home at an end | `pathInst`, `path_tree`, `path_connected` | PROVED |
-/

namespace MobilityMatters.Survey.GrayHoleExploration.PathGame

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models

/-! ## Part 1: the game on the path -/

/-- **The game of `k` agents on a path with nodes `1, …, n`.**  `X A a` is the node of agent `a` in
the state `A`, and `0` when `a` is destroyed; `step` is a round with an inactive hole; `restr A R`
destroys the agents outside `R`; `W b A` says that the protocol explores from `A` when the hole is
`b`, whatever the later activations are. -/
structure Game (k n : ℕ) where
  S : Type
  X : S → Fin k → ℕ
  step : S → S
  restr : S → (Fin k → Prop) → S
  W : ℕ → S → Prop
  cont_up : ∀ A a, X (step A) a ≤ X A a + 1
  cont_down : ∀ A a, X A a ≤ X (step A) a + 1
  dead : ∀ A a, X (step A) a = 0 ↔ X A a = 0
  restr_in : ∀ A (R : Fin k → Prop) a, R a → X (restr A R) a = X A a
  restr_out : ∀ A (R : Fin k → Prop) a, ¬ R a → X (restr A R) a = 0
  restr_top : ∀ A, restr A (fun _ => True) = A
  restr_restr : ∀ A (R R' : Fin k → Prop), restr (restr A R) R' = restr A fun a => R a ∧ R' a
  restr_congr : ∀ A (R R' : Fin k → Prop), (∀ a, X A a ≠ 0 → (R a ↔ R' a)) →
    restr A R = restr A R'
  sep : ∀ A (R : Fin k → Prop), (∀ a c, R a → ¬ R c → X A a = X A c → X A a = 0) →
    step (restr A R) = restr (step A) R
  win_step : ∀ b A, W b A → W b (step A)
  win_kill : ∀ b A, W b A → W b (restr (step A) fun a => X A a ≠ b ∧ X (step A) a ≠ b)
  win_range : ∀ b A, W b A → 2 ≤ b ∧ b ≤ n
  win_goal : ∀ b A, W b A →
    (∀ v, 1 ≤ v → v < b → ∃ t a, X (step^[t] A) a = v) ∨
      (b < n ∧ ∀ v, b < v → v ≤ n → ∃ t a, X (step^[t] A) a = v)

/-- The last time at which `p` holds. -/
theorem lastT (p : ℕ → Prop) {s t : ℕ} (hs : p s) (hst : s ≤ t) (ht : ¬ p t) :
    ∃ r, s ≤ r ∧ r < t ∧ p r ∧ ∀ τ, r < τ → τ ≤ t → ¬ p τ := by
  induction t, hst using Nat.le_induction with
  | base => exact absurd hs ht
  | succ t hst ih =>
    by_cases h : p t
    · refine ⟨t, hst, by omega, h, fun τ h1 h2 => ?_⟩
      obtain rfl : τ = t + 1 := by omega
      exact ht
    · obtain ⟨r, h1, h2, h3, h4⟩ := ih h
      refine ⟨r, h1, by omega, h3, fun τ h5 h6 => ?_⟩
      by_cases h7 : τ = t + 1
      · rw [h7]; exact ht
      · exact h4 τ h5 (by omega)

/-- The first time from `s` on at which `p` holds. -/
theorem firstT (p : ℕ → Prop) {s t : ℕ} (hst : s ≤ t) (ht : p t) :
    ∃ r, s ≤ r ∧ r ≤ t ∧ p r ∧ ∀ τ, s ≤ τ → τ < r → ¬ p τ := by
  classical
  have h : ∃ r, s ≤ r ∧ p r := ⟨t, hst, ht⟩
  refine ⟨Nat.find h, (Nat.find_spec h).1, Nat.find_min' h ⟨hst, ht⟩, (Nat.find_spec h).2,
    fun τ h1 h2 h3 => Nat.find_min h h2 ⟨h1, h3⟩⟩

namespace Game

variable {k n : ℕ} (Γ : Game k n)

/-- The benign run from `A`. -/
def tr (A : Γ.S) (t : ℕ) : Γ.S := Γ.step^[t] A

/-- The node of agent `a` at time `t` of the benign run from `A`. -/
def x (A : Γ.S) (t : ℕ) (a : Fin k) : ℕ := Γ.X (Γ.tr A t) a

/-- With the hole at `b`, the adversary can reach the state in which exactly the agents of `R` are
left at time `t` of the benign run from `A`. -/
def Gd (A : Γ.S) (b t : ℕ) (R : Fin k → Prop) : Prop := Γ.W b (Γ.restr (Γ.tr A t) R)

/-- At time `t` no agent of `R` meets an agent outside `R`. -/
def Sep (A : Γ.S) (t : ℕ) (R : Fin k → Prop) : Prop :=
  ∀ a c, R a → ¬ R c → Γ.x A t a = Γ.x A t c → Γ.x A t a = 0

/-- In round `t` agent `a` is in, enters or leaves the part `i, i + 1, …` of the path. -/
def Tch (A : Γ.S) (i t : ℕ) (a : Fin k) : Prop := i ≤ Γ.x A t a ∨ i ≤ Γ.x A (t + 1) a

variable {Γ}
variable {A : Γ.S} {b i t s : ℕ} {R R' : Fin k → Prop}

/-- One more step of the benign run from `A`: `Γ.tr A (t + 1)`, the state after `t + 1` applications of `Γ.step` to `A`, is `Γ.step (Γ.tr A t)`, one step from the state after `t` steps. No hypothesis is needed; this is the successor case of `Function.iterate_succ_apply'`. -/
theorem tr_succ (A : Γ.S) (t : ℕ) : Γ.tr A (t + 1) = Γ.step (Γ.tr A t) :=
  Function.iterate_succ_apply' _ _ _

/-- Continuing the benign run: starting from `Γ.tr A s`, the state `A` after `s` steps, and then running `t` further steps gives `Γ.tr A (s + t)`, the state after `s + t` steps from `A`. No hypothesis is needed. -/
theorem tr_add (A : Γ.S) (s t : ℕ) : Γ.tr (Γ.tr A s) t = Γ.tr A (s + t) := by
  unfold tr
  rw [← Function.iterate_add_apply, Nat.add_comm]

/-- Agent `a` moves at most one node up in one round of the benign run from `A`: `Γ.x A (t + 1) a ≤ Γ.x A t a + 1`, i.e. the node of `a` at time `t + 1` exceeds its node at time `t` by at most `1`. This is `Γ.cont_up` applied at `Γ.tr A t`. -/
theorem x_up (A : Γ.S) (t : ℕ) (a : Fin k) : Γ.x A (t + 1) a ≤ Γ.x A t a + 1 := by
  unfold x; rw [tr_succ]; exact Γ.cont_up _ _

/-- Agent `a` moves at most one node down in one round of the benign run from `A`: `Γ.x A t a ≤ Γ.x A (t + 1) a + 1`, i.e. the node of `a` at time `t` exceeds its node at time `t + 1` by at most `1`. This is `Γ.cont_down` applied at `Γ.tr A t`. -/
theorem x_down (A : Γ.S) (t : ℕ) (a : Fin k) : Γ.x A t a ≤ Γ.x A (t + 1) a + 1 := by
  unfold x; rw [tr_succ]; exact Γ.cont_down _ _

/-- Destroyed agents stay destroyed in the benign run from `A`: for every time `t`, agent `a` is at node `0` at time `t` (`Γ.x A t a = 0`) if and only if it is already at node `0` at time `0` (`Γ.x A 0 a = 0`). `0` is the destroyed marker for `Γ.X`; the step is `Γ.dead`, which preserves being at `0` under `Γ.step`. -/
theorem x_dead (A : Γ.S) (a : Fin k) : ∀ t, Γ.x A t a = 0 ↔ Γ.x A 0 a = 0
  | 0 => Iff.rfl
  | t + 1 => by
    rw [← x_dead A a t]
    unfold x; rw [tr_succ]; exact Γ.dead _ _

/-- Destroyed status is the same at any two times in the benign run from `A`: agent `a` is at node `0` at time `t` if and only if it is at node `0` at time `s`. Both sides are compared with time `0` via `x_dead`; `s` and `t` are arbitrary. -/
theorem x_dead' (A : Γ.S) (a : Fin k) (s t : ℕ) : Γ.x A t a = 0 ↔ Γ.x A s a = 0 := by
  rw [x_dead A a t, x_dead A a s]

/-- Restricting first and then running commutes with running first and then restricting, provided the kept agents stay separated: if `h : ∀ τ, τ < t → Γ.Sep A τ R`, i.e. at every time `τ < t` no agent of `R` meets an agent outside `R` in the benign run from `A` (unless both are at `0`), then `Γ.tr (Γ.restr A R) t = Γ.restr (Γ.tr A t) R`. The hypothesis is used at each round through `Γ.sep`. -/
theorem tr_restr (h : ∀ τ, τ < t → Γ.Sep A τ R) :
    Γ.tr (Γ.restr A R) t = Γ.restr (Γ.tr A t) R := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [tr_succ, ih fun τ hτ => h τ (by omega), tr_succ]
    exact Γ.sep _ _ (h t (by omega))

/-- The commutation of `tr` and `restr` from a later start: if `h : ∀ τ, s ≤ τ → τ < s + t → Γ.Sep A τ R`, i.e. separation holds for `R` at every time `τ` from `s` up to (but not including) `s + t`, then running `t` steps from the state `Γ.restr (Γ.tr A s) R` (the benign run from `A` at time `s`, restricted to `R`) gives `Γ.restr (Γ.tr A (s + t)) R`. -/
theorem tr_restr_from (h : ∀ τ, s ≤ τ → τ < s + t → Γ.Sep A τ R) :
    Γ.tr (Γ.restr (Γ.tr A s) R) t = Γ.restr (Γ.tr A (s + t)) R := by
  rw [tr_restr, tr_add]
  intro τ hτ
  have := h (s + τ) (by omega) (by omega)
  unfold Sep x at this ⊢
  rwa [tr_add]

/-- Winning is preserved along the benign run: if `h : Γ.W b A`, i.e. the protocol explores from `A` when the hole is at `b`, then `Γ.W b (Γ.tr A t)` for every `t` — winning holds at every state of the benign run from `A`. Each step uses `Γ.win_step`. -/
theorem win_tr (h : Γ.W b A) : ∀ t, Γ.W b (Γ.tr A t)
  | 0 => h
  | t + 1 => by rw [tr_succ]; exact Γ.win_step _ _ (win_tr h t)

/-- Starting from a winning state with no restriction: if `h : Γ.W b A`, then for every `t`, `Γ.Gd A b t fun _ => True`, i.e. `Γ.W b (Γ.restr (Γ.tr A t) fun _ => True)`. The restriction to all agents is the identity (`Γ.restr_top`), so this reduces to `win_tr h t`. -/
theorem gd_top (h : Γ.W b A) (t : ℕ) : Γ.Gd A b t fun _ => True := by
  unfold Gd; rw [Γ.restr_top]; exact win_tr h t

/-- `Γ.Gd` does not depend on how `R` and `R'` treat destroyed agents: if `h : Γ.Gd A b t R` and `hR : ∀ a, Γ.x A t a ≠ 0 → (R a ↔ R' a)`, i.e. `R` and `R'` agree on every agent `a` that is not destroyed at time `t` (`Γ.x A t a ≠ 0`), then `Γ.Gd A b t R'`. This is `Γ.restr_congr` at `Γ.tr A t`. -/
theorem gd_congr (h : Γ.Gd A b t R) (hR : ∀ a, Γ.x A t a ≠ 0 → (R a ↔ R' a)) :
    Γ.Gd A b t R' := by
  unfold Gd at h ⊢; rwa [← Γ.restr_congr _ _ _ hR]

/-- A consistent restriction can be carried forward along the benign run while it stays separated: if `h : Γ.Gd A b s R`, `hst : s ≤ t`, and `hs : ∀ τ, s ≤ τ → τ < t → Γ.Sep A τ R` (separation for `R` at every time `τ` from `s` up to `t`), then `Γ.Gd A b t R`. The time gap is handled by `tr_restr_from`, then `win_tr`. -/
theorem gd_run (h : Γ.Gd A b s R) (hst : s ≤ t) (hs : ∀ τ, s ≤ τ → τ < t → Γ.Sep A τ R) :
    Γ.Gd A b t R := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  unfold Gd at h ⊢
  rw [← tr_restr_from hs]
  exact win_tr h d

/-- If `h : Γ.Gd A b t R` (the adversary can leave exactly the agents of `R` at time `t` of the benign run from `A`, with the hole at `b`) and `hs : Γ.Sep A t R` (at time `t` no agent of `R` meets an agent outside `R`, unless both are destroyed), then the hole can kill in the next round exactly those kept agents that are at `b` at time `t` or at time `t + 1`: `Γ.Gd A b (t + 1) fun a => R a ∧ Γ.x A t a ≠ b ∧ Γ.x A (t + 1) a ≠ b`. -/
theorem gd_kill (h : Γ.Gd A b t R) (hs : Γ.Sep A t R) :
    Γ.Gd A b (t + 1) fun a => R a ∧ Γ.x A t a ≠ b ∧ Γ.x A (t + 1) a ≠ b := by
  have h1 := Γ.win_kill _ _ h
  rw [Γ.sep _ _ hs, Γ.restr_restr] at h1
  unfold Gd x
  rw [tr_succ]
  rwa [Γ.restr_congr _ (fun a => R a ∧ Γ.X (Γ.tr A t) a ≠ b ∧ Γ.X (Γ.step (Γ.tr A t)) a ≠ b)]
  intro a _
  constructor
  · rintro ⟨h2, h3⟩
    rw [Γ.restr_in _ _ _ h2, Γ.restr_in _ _ _ h2]
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    rw [Γ.restr_in _ _ _ h2, Γ.restr_in _ _ _ h2] at h3
    exact ⟨h2, h3⟩

/-- Every agent is kept, so `Γ.Sep A t fun _ => True` holds vacuously: there is no agent outside `fun _ => True`, so the hypothesis `¬ R c` of `Γ.Sep` can never hold. -/
theorem sep_top : Γ.Sep A t fun _ => True := fun _ _ _ h => absurd trivial h

/-- Starting from a winning state `h : Γ.W b A`, one round of the hole at `b` leaves exactly the agents that avoid `b` at both time `t` and time `t + 1` of the benign run from `A`: `Γ.Gd A b (t + 1) fun a => Γ.x A t a ≠ b ∧ Γ.x A (t + 1) a ≠ b`. This is `gd_kill` applied to `gd_top h t` with `sep_top`, with the kept set simplified by `gd_congr`. -/
theorem gd_kill_top (h : Γ.W b A) (t : ℕ) :
    Γ.Gd A b (t + 1) fun a => Γ.x A t a ≠ b ∧ Γ.x A (t + 1) a ≠ b :=
  gd_congr (gd_kill (gd_top h t) sep_top) fun _ _ => by simp

/-- Agent `a` touches the hole `j` in round `r` and no other agent does; later the others do not
meet `a`.  So the others are left at time `t`. -/
theorem solo_kill {j r : ℕ} {a : Fin k} (h : Γ.W j A) (hrt : r < t)
    (ha : Γ.x A r a = j ∨ Γ.x A (r + 1) a = j)
    (ho : ∀ c, c ≠ a → Γ.x A r c ≠ j ∧ Γ.x A (r + 1) c ≠ j)
    (hm : ∀ τ, r < τ → τ < t → ∀ c, c ≠ a → Γ.x A τ c = Γ.x A τ a → Γ.x A τ c = 0) :
    Γ.Gd A j t fun c => c ≠ a := by
  have h1 : Γ.Gd A j (r + 1) fun c => c ≠ a := by
    refine gd_congr (gd_kill_top h r) fun c _ => ⟨?_, ho c⟩
    rintro ⟨h1, h2⟩ rfl
    rcases ha with ha | ha
    · exact h1 ha
    · exact h2 ha
  refine gd_run h1 (by omega) fun τ h2 h3 c d hc hd => ?_
  obtain rfl : d = a := not_not.1 hd
  exact hm τ (by omega) h3 c hc

end Game

/-! ## Part 2: the engine plays the game -/

section Bridge

open Classical in
/-- Destroy the agents outside `R`. -/
noncomputable def restrS {k n : ℕ} (A : Fin k → Option (Fin n × Option ℕ × ℕ))
    (R : Fin k → Prop) : Fin k → Option (Fin n × Option ℕ × ℕ) :=
  fun i => if R i then A i else none

variable {k n D : ℕ}

/-- The node of an agent, counted from `1`; `0` when it is destroyed. -/
def XS (A : Fin k → Option (Fin n × Option ℕ × ℕ)) (i : Fin k) : ℕ :=
  (A i).elim 0 fun l => l.1.val + 1

/-- The other agents at the node `y` and their messages. -/
def matesS (P : Proto) (A : Fin k → Option (Fin n × Option ℕ × ℕ)) (y : Fin n) (i : Fin k) :
    List (ℕ × ℕ) :=
  (List.finRange k).filterMap fun j =>
    if j ≠ i then (A j).bind fun l => if l.1 = y then some (j.val, P.say l.2.2) else none
    else none

/-- What agent `i` does. -/
def actS (G : PortGraph (Fin n) D) (P : Proto) (A : Fin k → Option (Fin n × Option ℕ × ℕ))
    (i : Fin k) (l : Fin n × Option ℕ × ℕ) : ℕ × Action :=
  P.act l.2.2 ⟨G.degree l.1, l.2.1, matesS P A l.1 i, [], 0, 0⟩

/-- Where agent `i` goes, with its new memory. -/
def moveS (G : PortGraph (Fin n) D) (P : Proto) (A : Fin k → Option (Fin n × Option ℕ × ℕ))
    (i : Fin k) (l : Fin n × Option ℕ × ℕ) : Fin n × Option ℕ × ℕ :=
  ((moveTo G l.1 l.2.1 (actS G P A i l).2.move).1, (moveTo G l.1 l.2.1 (actS G P A i l).2.move).2,
    (actS G P A i l).1)

/-- A round with an inactive hole. -/
def stepS (G : PortGraph (Fin n) D) (P : Proto) (A : Fin k → Option (Fin n × Option ℕ × ℕ)) :
    Fin k → Option (Fin n × Option ℕ × ℕ) :=
  fun i => (A i).map (moveS G P A i)

/-- A round in which the hole `b` is active. -/
noncomputable def killS (G : PortGraph (Fin n) D) (P : Proto) (b : ℕ)
    (A : Fin k → Option (Fin n × Option ℕ × ℕ)) : Fin k → Option (Fin n × Option ℕ × ℕ) :=
  restrS (stepS G P A) fun a => XS A a ≠ b ∧ XS (stepS G P A) a ≠ b

/-- The run with the hole `b`, active in the rounds `act`. -/
noncomputable def runS (G : PortGraph (Fin n) D) (P : Proto) (b : ℕ) (act : ℕ → Bool)
    (A : Fin k → Option (Fin n × Option ℕ × ℕ)) : ℕ → Fin k → Option (Fin n × Option ℕ × ℕ)
  | 0 => A
  | t + 1 => if act t = true then killS G P b (runS G P b act A t)
      else stepS G P (runS G P b act A t)

/-- The nodes of the port graph `G` lie on a path in their order. -/
structure PathLike (G : PortGraph (Fin n) D) : Prop where
  near : ∀ x (p : Fin D), p.val < G.degree x →
    (G.nbr x p).val = x.val + 1 ∨ x.val = (G.nbr x p).val + 1
  adj : ∀ x y : Fin n, x.val + 1 = y.val → Papers.BlackHoleModel.Adj G x y

variable {G : PortGraph (Fin n) D} {P : Proto}

/-- Shifting a run by one round: for every `t`, `runS G P b act A (t + 1)` is the run of length `t` from the state obtained after the first round of `runS G P b act A` (a `killS G P b A` round when `act 0 = true`, otherwise a `stepS G P A` round), with the activation schedule shifted so that round `s` of the new run uses `act (s + 1)`. No hypothesis is needed. -/
theorem runS_shift (b : ℕ) (act : ℕ → Bool) (A : Fin k → Option (Fin n × Option ℕ × ℕ)) :
    ∀ t, runS G P b act A (t + 1) =
      runS G P b (fun s => act (s + 1)) (if act 0 = true then killS G P b A else stepS G P A) t
  | 0 => rfl
  | t + 1 => by
    rw [runS, runS_shift b act A t]
    rfl

/-- With the hole never active (`fun _ => false`), `runS G P b (fun _ => false) A t` is exactly `t` applications of `stepS G P` to `A`, i.e. `(stepS G P)^[t] A`, for every `t`. The hole position `b` is irrelevant in this case. -/
theorem runS_idle (b : ℕ) (A : Fin k → Option (Fin n × Option ℕ × ℕ)) :
    ∀ t, runS G P b (fun _ => false) A t = (stepS G P)^[t] A
  | 0 => rfl
  | t + 1 => by
    rw [runS, runS_idle b A t, Function.iterate_succ_apply']
    simp

/-- Moving up a path: if `hG : PathLike G`, `y.val = x.val + d`, and every node `z` with `x.val ≤ z.val ≤ y.val` satisfies `z ≠ g` (the forbidden node `g` does not lie in the interval from `x` up to `y`), then `Reach G g x y`. The case `d = 0` is reflexivity; for `d + 1` the claim is reduced to the node of value `x.val + d` and one adjacency step given by `hG.adj`. -/
theorem reach_up (hG : PathLike G) {g x : Fin n} : ∀ d (y : Fin n), y.val = x.val + d →
    (∀ z : Fin n, x.val ≤ z.val → z.val ≤ y.val → z ≠ g) → Reach G g x y
  | 0, y, h, _ => by
    obtain rfl : y = x := Fin.ext h
    exact .refl
  | d + 1, y, h, hz => by
    have hy := y.isLt
    refine Relation.ReflTransGen.tail
      (reach_up hG d ⟨x.val + d, by omega⟩ rfl fun z h1 h2 => hz z h1 ?_)
      ⟨hz _ ?_ ?_, hz y ?_ le_rfl, hG.adj _ _ ?_⟩
    · have : z.val ≤ x.val + d := h2
      omega
    · show x.val ≤ x.val + d
      omega
    · show x.val + d ≤ y.val
      omega
    · omega
    · show x.val + d + 1 = y.val
      omega

/-- Two nodes on the same side of `g`: if `hG : PathLike G` and `h` says both `x.val < g.val` and `y.val < g.val`, or both `g.val < x.val` and `g.val < y.val`, then `Reach G g x y`. The interval between `x` and `y` avoids `g`, so `reach_up` applies in one direction or the other. -/
theorem reach_side (hG : PathLike G) {g x y : Fin n}
    (h : (x.val < g.val ∧ y.val < g.val) ∨ (g.val < x.val ∧ g.val < y.val)) : Reach G g x y := by
  rcases le_total x.val y.val with h1 | h1
  · refine reach_up hG (y.val - x.val) y (by omega) ?_
    rintro z h2 h3 rfl
    omega
  · refine reach_symm (reach_up hG (x.val - y.val) x (by omega) ?_)
    rintro z h2 h3 rfl
    omega

/-- If agent `i` is alive in state `A` at the record `l`, i.e. `h : A i = some l`, then its node counted from `1`, `XS A i`, is `l.1.val + 1`. -/
theorem XS_some {A : Fin k → Option (Fin n × Option ℕ × ℕ)} {i : Fin k}
    {l : Fin n × Option ℕ × ℕ} (h : A i = some l) : XS A i = l.1.val + 1 := by
  simp [XS, h]

/-- If agent `i` is destroyed in state `A`, i.e. `h : A i = none`, then its node counted from `1`, `XS A i`, is the destroyed marker `0`. -/
theorem XS_none {A : Fin k → Option (Fin n × Option ℕ × ℕ)} {i : Fin k} (h : A i = none) :
    XS A i = 0 := by
  simp [XS, h]

/-- Agent `i` is at the destroyed marker `0` in state `A`, i.e. `XS A i = 0`, if and only if it is destroyed in `A`, i.e. `A i = none`. -/
theorem XS_eq_zero {A : Fin k → Option (Fin n × Option ℕ × ℕ)} {i : Fin k} :
    XS A i = 0 ↔ A i = none := by
  cases h : A i with
  | none => simp [XS_none h]
  | some l => simp [XS_some h]

/-- A move from `x` stays within one node: if `hG : PathLike G`, then the destination of `moveTo G x e q` (with entry port `e` and move `q`) satisfies `(moveTo G x e q).1.val ≤ x.val + 1 ∧ x.val ≤ (moveTo G x e q).1.val + 1`. With no move (`q = none`) this is `Nat.le_succ`; otherwise it follows from `hG.near` when the port is in range, and from staying at `x` when it is not. -/
theorem moveTo_near (hG : PathLike G) (x : Fin n) (e q : Option ℕ) :
    (moveTo G x e q).1.val ≤ x.val + 1 ∧ x.val ≤ (moveTo G x e q).1.val + 1 := by
  cases q with
  | none => exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  | some p =>
    unfold moveTo
    by_cases hp : p < G.degree x
    · have := hG.near x ⟨p, lt_of_lt_of_le hp (G.degree_le x)⟩ hp
      simp only [hp, dite_true]
      omega
    · simp only [hp, dite_false]
      omega

/-- Restricting to `R` commutes with one benign round when `R` is separated: if `h` says that whenever `R a` and `¬ R c` and `XS A a = XS A c`, then `XS A a = 0` (a kept and an unkept agent at the same nonzero node never occur in state `A`), then `stepS G P (restrS A R) = restrS (stepS G P A) R` — taking one `stepS` round of the restricted state gives the same result as restricting the stepped state. -/
theorem stepS_sep (A : Fin k → Option (Fin n × Option ℕ × ℕ)) (R : Fin k → Prop)
    (h : ∀ a c, R a → ¬ R c → XS A a = XS A c → XS A a = 0) :
    stepS G P (restrS A R) = restrS (stepS G P A) R := by
  funext i
  by_cases hi : R i
  · cases hA : A i with
    | none => simp [stepS, restrS, hi, hA]
    | some l =>
      have hm : matesS P (restrS A R) l.1 i = matesS P A l.1 i := by
        unfold matesS
        refine congrArg (fun f => List.filterMap f (List.finRange k)) (funext fun j => ?_)
        by_cases hj : R j
        · simp [restrS, hj]
        · cases hB : A j with
          | none => simp [restrS, hj]
          | some l' =>
            have hne : l'.1 ≠ l.1 := by
              intro he
              have := h i j hi hj (by rw [XS_some hA, XS_some hB, he])
              rw [XS_some hA] at this
              omega
            simp [restrS, hj, hne]
      simp [stepS, restrS, hi, hA, moveS, actS, hm]
  · simp [stepS, restrS, hi]

/-- **The game of a protocol on a path**, with the winning condition `W`. -/
noncomputable def gameOf (k : ℕ) (hG : PathLike G) (P : Proto)
    (W : ℕ → (Fin k → Option (Fin n × Option ℕ × ℕ)) → Prop)
    (win_step : ∀ b A, W b A → W b (stepS G P A)) (win_kill : ∀ b A, W b A → W b (killS G P b A))
    (win_range : ∀ b A, W b A → 2 ≤ b ∧ b ≤ n)
    (win_goal : ∀ b A, W b A → (∀ v, 1 ≤ v → v < b → ∃ t a, XS ((stepS G P)^[t] A) a = v) ∨
      (b < n ∧ ∀ v, b < v → v ≤ n → ∃ t a, XS ((stepS G P)^[t] A) a = v)) : Game k n where
  S := Fin k → Option (Fin n × Option ℕ × ℕ)
  X := XS
  step := stepS G P
  restr := restrS
  W := W
  cont_up A a := by
    cases h : A a with
    | none => rw [XS_none (show stepS G P A a = none by simp [stepS, h])]; omega
    | some l =>
      rw [XS_some h, XS_some (show stepS G P A a = some (moveS G P A a l) by simp [stepS, h])]
      have := (moveTo_near hG l.1 l.2.1 (actS G P A a l).2.move).1
      unfold moveS
      dsimp only
      omega
  cont_down A a := by
    cases h : A a with
    | none => rw [XS_none h]; omega
    | some l =>
      rw [XS_some h, XS_some (show stepS G P A a = some (moveS G P A a l) by simp [stepS, h])]
      have := (moveTo_near hG l.1 l.2.1 (actS G P A a l).2.move).2
      unfold moveS
      dsimp only
      omega
  dead A a := by
    rw [XS_eq_zero, XS_eq_zero]
    simp [stepS]
  restr_in A R a h := by simp [XS, restrS, h]
  restr_out A R a h := by simp [XS, restrS, h]
  restr_top A := by funext i; simp [restrS]
  restr_restr A R R' := by
    funext i
    by_cases h : R i <;> by_cases h' : R' i <;> simp [restrS, h, h']
  restr_congr A R R' h := by
    funext i
    by_cases h0 : A i = none
    · simp [restrS, h0]
    · have := h i fun h1 => h0 (XS_eq_zero.1 h1)
      by_cases h1 : R i
      · simp [restrS, h1, this.1 h1]
      · simp [restrS, h1, mt this.2 h1]
  sep := stepS_sep
  win_step := win_step
  win_kill := win_kill
  win_range := win_range
  win_goal := win_goal

/-- The state of the game in a configuration of the engine. -/
def absS (c : Config n k) : Fin k → Option (Fin n × Option ℕ × ℕ) :=
  fun i => if c.alive i = true then some (c.pos i, c.entry i, c.state i) else none

/-- The environment: face-to-face communication, honest agents, hole `g`. -/
def envS (k : ℕ) (G : PortGraph (Fin n) D) (P : Proto) (g : Fin n) (ha : HoleAdv) : Env n D k :=
  ⟨G, g, .byzantine, .none, P, ∅, advIdle, ha⟩

theorem up_envS (g : Fin n) (ha : HoleAdv) (t : ℕ) (c : Config n k) (a : Fin k) :
    (envS k G P g ha).up t c a = (c.alive a && (!ha.act t || decide (c.pos a ≠ g))) := by
  have h : (envS k G P g ha).up t c a = (c.alive a &&
      (decide (a ∈ (∅ : Finset (Fin k))) || !ha.act t || decide (c.pos a ≠ g))) := rfl
  rw [h, decide_eq_false (Finset.notMem_empty a), Bool.false_or]

theorem carry_round (g : Fin n) (ha : HoleAdv) (t : ℕ) (c : Config n k) (hc : ∀ i, c.carry i = 0)
    (i : Fin k) : ((envS k G P g ha).round t c).carry i = 0 := by
  have h1 : (envS k G P g ha).picks t c i = false := by simp [Env.picks, Env.wantsPick, envS]
  simp [Env.round, h1, hc i]

/-- What a surviving agent does is what it does in the game. -/
theorem res_eq (g : Fin n) (ha : HoleAdv) (t : ℕ) (c : Config n k) (hc : ∀ i, c.carry i = 0)
    (i : Fin k) (hu : (envS k G P g ha).up t c i = true) :
    (envS k G P g ha).res t c i = actS G P (absS c) i (c.pos i, c.entry i, c.state i) := by
  have hm : (envS k G P g ha).mates t c i = matesS P (absS c) (c.pos i) i := by
    unfold Env.mates matesS
    refine congrArg (fun f => List.filterMap f (List.finRange k)) (funext fun j => ?_)
    have hs : (envS k G P g ha).sayOf t c j i = some (P.say (c.state j)) := by
      simp [Env.sayOf, envS]
    rw [hs]
    by_cases hji : j = i
    · simp [hji]
    by_cases hp : c.pos j = c.pos i
    · have hup : (envS k G P g ha).up t c j = c.alive j := by
        rw [up_envS] at hu ⊢
        rw [hp]
        simp only [Bool.and_eq_true] at hu
        rw [hu.2, Bool.and_true]
      cases hal : c.alive j <;> simp [hji, hp, hup, hal, absS]
    · cases hal : c.alive j <;> simp [hji, hp, hal, absS]
  unfold Env.res Env.view actS
  rw [hm, hc i]
  rfl

/-- **A round of the engine is a round of the game.** -/
theorem abs_round (g : Fin n) (ha : HoleAdv) (t : ℕ) (c : Config n k) (hc : ∀ i, c.carry i = 0) :
    absS ((envS k G P g ha).round t c) =
      if ha.act t = true then killS G P (g.val + 1) (absS c) else stepS G P (absS c) := by
  funext i
  cases hal : c.alive i with
  | false =>
    have h0 : absS c i = none := by simp [absS, hal]
    have h1 : ((envS k G P g ha).round t c).alive i = false := by
      simp [Env.round, up_envS, hal]
    have h2 : stepS G P (absS c) i = none := by simp [stepS, h0]
    have h3 : absS ((envS k G P g ha).round t c) i = none := by simp [absS, h1]
    rw [h3]
    split_ifs
    · simp [killS, restrS, h2]
    · exact h2.symm
  | true =>
    have h0 : absS c i = some (c.pos i, c.entry i, c.state i) := by simp [absS, hal]
    have h2 : stepS G P (absS c) i =
        some (moveS G P (absS c) i (c.pos i, c.entry i, c.state i)) := by simp [stepS, h0]
    by_cases hu : (envS k G P g ha).up t c i = true
    · have hr := res_eq g ha t c hc i hu
      have hd : (envS k G P g ha).dest t c i =
          moveTo G (c.pos i) (c.entry i)
            (actS G P (absS c) i (c.pos i, c.entry i, c.state i)).2.move := by
        unfold Env.dest
        rw [hr]
        simp [envS]
      have hh : (envS k G P g ha).honestUp t c i = true := by
        unfold Env.honestUp
        rw [hu]
        simp [envS]
      have ha1 : ((envS k G P g ha).round t c).alive i =
          (!ha.act t || decide ((moveS G P (absS c) i (c.pos i, c.entry i, c.state i)).1 ≠ g)) := by
        have : ((envS k G P g ha).round t c).alive i = ((envS k G P g ha).up t c i &&
            (decide (i ∈ (∅ : Finset (Fin k))) || !ha.act t ||
              decide (((envS k G P g ha).dest t c i).1 ≠ g))) := rfl
        rw [this, hu, hd, decide_eq_false (Finset.notMem_empty i), Bool.false_or, Bool.true_and]
        rfl
      have hs : (((envS k G P g ha).round t c).pos i, ((envS k G P g ha).round t c).entry i,
          ((envS k G P g ha).round t c).state i) =
          moveS G P (absS c) i (c.pos i, c.entry i, c.state i) := by
        simp only [Env.round, hu, hh, hd, hr, ite_true]
        rfl
      unfold absS at hs ⊢
      rw [hs, ha1]
      rw [up_envS, hal, Bool.true_and] at hu
      cases hact : ha.act t with
      | false => exact h2.symm
      | true =>
        have hpg : c.pos i ≠ g := by simpa [hact] using hu
        have x1 : XS (absS c) i ≠ g.val + 1 := by
          rw [XS_some h0]
          exact fun h => hpg (Fin.ext (Nat.succ.inj h))
        by_cases hm : (moveS G P (absS c) i (c.pos i, c.entry i, c.state i)).1 = g
        · have x2 : XS (stepS G P (absS c)) i = g.val + 1 := by rw [XS_some h2, hm]
          have e : killS G P (g.val + 1) (absS c) i = none := by simp [killS, restrS, x2]
          unfold absS at e
          simp [e, hm]
        · have x2 : XS (stepS G P (absS c)) i ≠ g.val + 1 := by
            rw [XS_some h2]
            exact fun h => hm (Fin.ext (Nat.succ.inj h))
          have e : killS G P (g.val + 1) (absS c) i =
              some (moveS G P (absS c) i (c.pos i, c.entry i, c.state i)) := by
            simp [killS, restrS, x1, x2, h2]
          unfold absS at e
          simp [e, hm]
    · have h1 : ((envS k G P g ha).round t c).alive i = false := by
        simp [Env.round, hu]
      have h3 : absS ((envS k G P g ha).round t c) i = none := by simp [absS, h1]
      rw [up_envS, hal, Bool.true_and] at hu
      have hu' : ha.act t = true ∧ c.pos i = g := by
        simpa using hu
      have x1 : XS (absS c) i = g.val + 1 := by rw [XS_some h0, hu'.2]
      rw [h3, hu'.1]
      simp [killS, restrS, x1]

theorem abs_run (g : Fin n) (ha : HoleAdv) (c0 : Config n k) (hc : ∀ i, c0.carry i = 0) :
    ∀ t, absS ((envS k G P g ha).run c0 t) = runS G P (g.val + 1) ha.act (absS c0) t ∧
      ∀ i, ((envS k G P g ha).run c0 t).carry i = 0
  | 0 => ⟨rfl, hc⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := abs_run g ha c0 hc t
    refine ⟨?_, fun i => carry_round g ha t _ h2 i⟩
    rw [Env.run_succ, abs_round g ha t _ h2, h1]
    rfl

end Bridge

/-! ## Part 3: the path -/

open MobilityMatters.Survey.Dispersion.PathInstance (pathPG pnbr pdeg path_adj_iff)

theorem path_adj (m : ℕ) (x y : Fin (m + 2)) (h : x.val + 1 = y.val ∨ y.val + 1 = x.val) :
    Papers.BlackHoleModel.Adj (pathPG m) x y :=
  (path_adj_iff m x y).1 (SimpleGraph.pathGraph_adj.2 h)

theorem path_pathLike (m : ℕ) : PathLike (pathPG m) where
  near x p hp := by
    have h := SimpleGraph.pathGraph_adj.1 ((path_adj_iff m x (pnbr m x p)).2 ⟨p, hp, rfl⟩)
    exact h.imp Eq.symm Eq.symm
  adj x y h := path_adj m x y (.inl h)

theorem path_noLoops (m : ℕ) : Papers.BlackHoleModel.NoLoops (pathPG m) := by
  intro x p hp h
  have := (path_pathLike m).near x p hp
  rw [h] at this
  omega

theorem path_connected (m : ℕ) : PConnected (pathPG m) := by
  have up : ∀ d (x y : Fin (m + 2)), y.val = x.val + d →
      Relation.ReflTransGen (Papers.BlackHoleModel.Adj (pathPG m)) x y ∧
        Relation.ReflTransGen (Papers.BlackHoleModel.Adj (pathPG m)) y x := by
    intro d
    induction d with
    | zero =>
      intro x y h
      obtain rfl : y = x := Fin.ext h
      exact ⟨.refl, .refl⟩
    | succ d ih =>
      intro x y h
      have hy := y.isLt
      obtain ⟨h1, h2⟩ := ih x ⟨x.val + d, by omega⟩ rfl
      have e : x.val + d + 1 = y.val := by omega
      exact ⟨h1.tail (path_adj m _ _ (.inl e)), .head (path_adj m _ _ (.inr e)) h2⟩
  intro x y
  rcases le_total x.val y.val with h | h
  · exact (up (y.val - x.val) x y (by omega)).1
  · exact (up (x.val - y.val) y x (by omega)).2

theorem path_tree (m : ℕ) : TreeShaped (pathPG m) := by
  show (∑ x : Fin (m + 2), pdeg m x) = 2 * (m + 2 - 1)
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h1 : pdeg m 0 = 1 := by simp [pdeg]
  have h2 : pdeg m (Fin.last m).succ = 1 := by simp [pdeg]
  have h3 : ∀ i : Fin m, pdeg m i.castSucc.succ = 2 := by
    intro i
    have := i.isLt
    unfold pdeg
    rw [ite_eq_right]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  rw [h1, h2, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

/-- The path with `m + 2` nodes, `k` agents at its end `0`, hole `g`. -/
def pathInst (m k : ℕ) (g : Fin (m + 2)) (hg : g ≠ 0) : GHInst where
  n := m + 2
  D := 2
  G := pathPG m
  noLoops := path_noLoops m
  connected := path_connected m
  h := 0
  g := g
  hole_ne_home := hg
  k := k
  f := 0
  start _ := 0
  start_safe _ := hg.symm

end MobilityMatters.Survey.GrayHoleExploration.PathGame
