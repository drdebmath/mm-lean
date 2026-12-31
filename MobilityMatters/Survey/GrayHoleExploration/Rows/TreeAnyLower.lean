module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.TreeAny
public import MobilityMatters.Survey.GrayHoleExploration.PathGame

@[expose] public section

/-!
# Three agents fail on paths with at least nine nodes (hub task #6269)

Take a path with `n ≥ 9` nodes and a protocol for at most three agents that start together at an end of
the path and communicate face to face.  For some position of the Byzantine black hole and some
activation schedule, no component of the path without the hole is explored perpetually.

## Table: source → Lean name → status

| Source ([Bhattacharya2025Perpetual]) | Lean name | Status |
|---|---|---|
| Thm 6 p. 6, Thm 27 p. 24, the survey's row | `tree_any_lb` | PROVED |
| the same for every size `n = m + 2 ≥ 9`, also when `n` is known | `three_agents_fail` | PROVED |
| Lemma 18 p. 19, one agent and two possible holes | `Game.solo_lt` | PROVED |
| Lemma 19 p. 20, two agents on one side of three possible holes | `Game.two_left` | PROVED for consecutive holes |
| Lemma 20 p. 21, one agent on each side | `Game.opposite` | PROVED for consecutive holes, in a variant: see below |
| Lemma 22 p. 21, three agents and seven possible holes | `Game.three_left` | PROVED for consecutive holes |
| Lemma 25 p. 23, three agents and eight possible holes | `Game.no_win` | PROVED for consecutive holes |
| Def. 17 p. 19, consistent instances | `Game.Gd` | DEFINED |
| a round of the engine is a round of the game | `abs_round`, `win_of_solves` | PROVED |

## Proof

A state of the game (`Game`) holds node, entry port and memory of the agents that are left.  `W b A`
says that the protocol explores from `A` when the hole is `b`.  The adversary may let a round pass or
destroy the agents that are at `b`, enter `b` or leave `b` in the round.  Agents that do not meet do not
influence each other (`sep`).  So all arguments are about one benign run and the sets of agents that
can be left (`Gd`).  As in the source, two holes that leave the same single agent in the same state are a
contradiction (`gd_solo`).

## Declared deviations

* The source orders the last joint visits; the proof here uses the first joint visit after the last
  time at which a part of the path is empty (`Game.pair_kill`).  The case that two agents touch a hole
  in the same round, which the proofs of Lemmas 20 and 22 of the source do not discuss, is included:
  `Game.opposite` allows that one of the two agents is already destroyed for an outer hole.
* The class of the row is every tree with at least nine nodes; the instances used are paths with the
  home at an end, as in the source.
* `three_agents_fail` fixes the size before the protocol, so it covers known `n`.  The model of the
  variant has unknown `n`.
* The memory of the agents is not restricted.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.TreeAnyLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.PathGame

/-! ## Part 1: the game on the path -/

/-- Among at most three agents, the one different from two given agents is unique. -/
theorem third {k : ℕ} (hk : k ≤ 3) {a b c d : Fin k} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  have := Fin.val_ne_of_ne hab
  have := Fin.val_ne_of_ne hca
  have := Fin.val_ne_of_ne hcb
  have := Fin.val_ne_of_ne hda
  have := Fin.val_ne_of_ne hdb
  exact Fin.ext (by omega)

namespace Game

open PathGame.Game

variable {k n : ℕ} {Γ : PathGame.Game k n}
variable {A : Γ.S} {b i t s : ℕ} {R R' : Fin k → Prop}

/-- The benign run visits all nodes on one side of the hole. -/
theorem goal (h : Γ.W b A) :
    (∀ v, 1 ≤ v → v < b → ∃ t a, Γ.x A t a = v) ∨
      (b < n ∧ ∀ v, b < v → v ≤ n → ∃ t a, Γ.x A t a = v) :=
  Γ.win_goal _ _ h

/-- If the protocol explores from `A` when the hole is `b`, then some agent is not destroyed in the
initial state `A`: there is an agent `a` with `Γ.X A a ≠ 0`. -/
theorem some_alive (h : Γ.W b A) : ∃ a, Γ.X A a ≠ 0 := by
  have h2 := Γ.win_range _ _ h
  have h3 : ∃ t a, Γ.x A t a ≠ 0 := by
    rcases goal h with h1 | ⟨h0, h1⟩
    · obtain ⟨t, a, h⟩ := h1 1 le_rfl (by omega)
      exact ⟨t, a, by omega⟩
    · obtain ⟨t, a, h⟩ := h1 n h0 le_rfl
      exact ⟨t, a, by omega⟩
  obtain ⟨t, a, h3⟩ := h3
  exact ⟨a, fun h4 => h3 ((x_dead A a t).2 h4)⟩

/-- Restricting the benign run from `A` at time `t` by `R` keeps the position of every kept agent and
destroys the others: if `R a` then `Γ.X (Γ.restr (Γ.tr A t) R) a = Γ.x A t a`, and if `¬ R a` then
`Γ.X (Γ.restr (Γ.tr A t) R) a = 0`. Here `Γ.tr A t` is the state after `t` rounds and `Γ.x A t a`
is the node of agent `a` at that time. -/
theorem x_restr (A : Γ.S) (R : Fin k → Prop) (t : ℕ) (a : Fin k) :
    (R a → Γ.X (Γ.restr (Γ.tr A t) R) a = Γ.x A t a) ∧
      (¬ R a → Γ.X (Γ.restr (Γ.tr A t) R) a = 0) :=
  ⟨Γ.restr_in _ _ _, Γ.restr_out _ _ _⟩

/-- A reachable game state is not empty: if `Γ.Gd A b t R`, i.e. the protocol explores from the state
obtained by running the benign run from `A` for `t` rounds and keeping exactly the agents of `R`, when
the hole is `b`, then some kept agent `a` is alive at time `t` in the benign run, so `R a` and
`Γ.x A t a ≠ 0`. -/
theorem gd_none (h : Γ.Gd A b t R) : ∃ a, R a ∧ Γ.x A t a ≠ 0 := by
  obtain ⟨a, ha⟩ := some_alive h
  by_cases hR : R a
  · exact ⟨a, hR, by rwa [(x_restr A R t a).1 hR] at ha⟩
  · exact absurd ((x_restr A R t a).2 hR) ha

/-- An agent passes every node between two nodes it visits. -/
theorem cross {a : Fin k} {v s t : ℕ} (hs : Γ.x A s a ≤ v) (ht : v ≤ Γ.x A t a) :
    ∃ r, Γ.x A r a = v := by
  by_cases he : Γ.x A t a = v
  · exact ⟨t, he⟩
  rcases le_total s t with h | h
  · obtain ⟨r, -, h2, h3, h4⟩ := lastT (fun τ => Γ.x A τ a ≤ v) hs h (by omega)
    have := h4 (r + 1) (by omega) (by omega)
    have := x_up A r a
    exact ⟨r, by omega⟩
  · by_cases he' : Γ.x A s a = v
    · exact ⟨s, he'⟩
    obtain ⟨r, -, h2, h3, h4⟩ := lastT (fun τ => v ≤ Γ.x A τ a) ht h (by omega)
    have := h4 (r + 1) (by omega) (by omega)
    have := x_down A r a
    exact ⟨r, by omega⟩

/-- **One agent, two possible holes** ([Bhattacharya2025Perpetual] Lemma 18 p. 19). -/
theorem solo_lt {b' : ℕ} (h : Γ.W b A) (h' : Γ.W b' A) (hb : b < b')
    (h1 : ∀ a c, a ≠ c → Γ.X A a = 0 ∨ Γ.X A c = 0) : False := by
  have key : ∀ d, Γ.W d A → ∀ t a, Γ.x A t a ≠ d := by
    intro d hd t a ha
    have h2 := (Γ.win_range _ _ hd).1
    obtain ⟨c, hc, hc'⟩ := gd_none (gd_kill_top hd t)
    have hca : a ≠ c := by rintro rfl; exact hc.1 ha
    rcases h1 a c hca with h3 | h3
    · have := (x_dead A a t).2 h3
      omega
    · exact hc' ((x_dead A c (t + 1)).2 h3)
  have r1 := Γ.win_range _ _ h
  have r2 := Γ.win_range _ _ h'
  rcases goal h with g | ⟨-, g⟩
  · rcases goal h' with g' | ⟨h0, g'⟩
    · obtain ⟨t, a, h3⟩ := g' b (by omega) hb
      exact key b h t a h3
    · obtain ⟨s, a, h3⟩ := g 1 le_rfl (by omega)
      obtain ⟨t, c, h4⟩ := g' n h0 le_rfl
      have hac : a = c := by
        by_contra hac
        rcases h1 a c hac with h5 | h5
        · have := (x_dead A a s).2 h5
          omega
        · have := (x_dead A c t).2 h5
          omega
      subst hac
      obtain ⟨r, hr⟩ := cross (v := b) (s := s) (t := t) (a := a) (A := A) (by omega) (by omega)
      exact key b h r a hr
  · obtain ⟨t, a, h3⟩ := g b' hb r2.2
    exact key b' h' t a h3

/-- One agent, two possible holes, in a reachable game state. If `Γ.Gd A b t R` and `Γ.Gd A b' t R'`
hold at the same time `t` with `b ≠ b'`, if `R` and `R'` agree on every agent alive at time `t`
(`hR`), and if among the agents of `R` at most one is alive at time `t` (`h1`), then this is
impossible. -/
theorem gd_solo {b' : ℕ} (h : Γ.Gd A b t R) (h' : Γ.Gd A b' t R') (hb : b ≠ b')
    (hR : ∀ a, Γ.x A t a ≠ 0 → (R' a ↔ R a))
    (h1 : ∀ a c, R a → R c → a ≠ c → Γ.x A t a = 0 ∨ Γ.x A t c = 0) : False := by
  have h2 := gd_congr h' hR
  have h3 : ∀ a c, a ≠ c → Γ.X (Γ.restr (Γ.tr A t) R) a = 0 ∨
      Γ.X (Γ.restr (Γ.tr A t) R) c = 0 := by
    intro a c hac
    by_cases ha : R a
    · by_cases hc : R c
      · rw [(x_restr A R t a).1 ha, (x_restr A R t c).1 hc]
        exact h1 a c ha hc hac
      · exact .inr ((x_restr A R t c).2 hc)
    · exact .inl ((x_restr A R t a).2 ha)
  rcases Nat.lt_or_gt_of_ne hb with hb | hb
  · exact solo_lt h h2 hb h3
  · exact solo_lt h2 h hb h3

/-- **The first joint visit.**  All agents are outside the part `i, i + 1, …` at time `s`, and `σ` is
the first round from `s` on in which two agents touch it.  With the hole at `i`, all agents that
touch the part in round `σ` can be destroyed. -/
theorem pair_kill {σ : ℕ} (h : Γ.W i A) (h0 : ∀ a, Γ.x A s a < i) (hs : s ≤ σ)
    (hf : ∀ ρ, s ≤ ρ → ρ < σ → ∀ a c, a ≠ c → Γ.Tch A i ρ a → Γ.Tch A i ρ c → False) :
    Γ.Gd A i (σ + 1) fun c => ¬ Γ.Tch A i σ c := by
  by_cases hd : ∃ d, i ≤ Γ.x A σ d
  · obtain ⟨d, hd⟩ := hd
    obtain ⟨r, h1, h2, h3, h4⟩ := lastT (fun τ => Γ.x A τ d < i) (h0 d) hs (by omega)
    have td : ∀ τ, r ≤ τ → τ ≤ σ → Γ.Tch A i τ d := by
      intro τ h5 h6
      by_cases h7 : τ = r
      · exact .inr (not_lt.1 (h4 (τ + 1) (by omega) (by omega)))
      · exact .inl (not_lt.1 (h4 τ (by omega) h6))
    have ho : ∀ τ, r ≤ τ → τ ≤ σ → ∀ c, c ≠ d → Γ.x A τ c < i := by
      intro τ h5 h6 c hc
      by_contra h7
      by_cases h8 : τ = σ
      · obtain ⟨u, rfl⟩ : ∃ u, σ = u + 1 := ⟨σ - 1, by omega⟩
        subst h8
        exact hf u (by omega) (by omega) c d hc (.inr (by omega)) (td u (by omega) (by omega))
      · exact hf τ (by omega) (by omega) c d hc (.inl (by omega)) (td τ h5 h6)
    have h5 : Γ.x A (r + 1) d = i := by
      have := h4 (r + 1) (by omega) (by omega)
      have := x_up A r d
      omega
    have g := solo_kill (t := σ) h h2 (.inr h5)
      (fun c hc => ⟨by have := ho r le_rfl (by omega) c hc; omega,
        by have := ho (r + 1) (by omega) (by omega) c hc; omega⟩)
      (fun τ h6 h7 c hc h8 => by
        have := ho τ (by omega) (by omega) c hc
        have := h4 τ h6 (by omega)
        omega)
    have g2 := gd_kill g (by
      intro a c ha hc hac
      obtain rfl : c = d := not_not.1 hc
      have := ho σ (by omega) le_rfl a ha
      omega)
    refine gd_congr g2 fun c _ => ?_
    unfold Tch
    have := x_up A σ c
    by_cases hc : c = d
    · subst hc
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]
      omega
    · have := ho σ (by omega) le_rfl c hc
      simp only [ne_eq, hc, not_false_eq_true, true_and]
      omega
  · refine gd_congr (gd_kill_top h σ) fun c _ => ?_
    have h1 : ¬ i ≤ Γ.x A σ c := fun h1 => hd ⟨c, h1⟩
    have := x_up A σ c
    unfold Tch
    omega

/-- Agents left of `m` visit `m` when the hole is `m + 1`. -/
theorem visit {m : ℕ} (h : Γ.W (m + 1) A) (hm : 1 ≤ m) (h0 : ∀ a, Γ.x A 0 a ≤ m) :
    ∃ t a, Γ.x A t a = m := by
  rcases goal h with g | ⟨h1, g⟩
  · exact g m hm (by omega)
  · obtain ⟨t, a, ha⟩ := g n h1 le_rfl
    obtain ⟨r, hr⟩ := cross (v := m) (s := 0) (t := t) (a := a) (A := A) (h0 a) (by omega)
    exact ⟨r, a, hr⟩

/-- If no two agents touch the part `i, …` in one round and agent `a` visits `m ≥ i`, then the other
agents are left of `i` and `a` can be destroyed at each of `i, …, m`. -/
theorem alone_kill {m : ℕ} {a : Fin k} (h0 : ∀ a, Γ.x A 0 a < i)
    (hnp : ∀ ρ a c, a ≠ c → Γ.Tch A i ρ a → Γ.Tch A i ρ c → False) (ha : Γ.x A t a = m)
    (him : i ≤ m) :
    (∀ c, c ≠ a → Γ.x A t c < i) ∧
      ∀ j, i ≤ j → j ≤ m → Γ.W j A → Γ.Gd A j t fun c => c ≠ a := by
  obtain ⟨r, -, h2, h3, h4⟩ := lastT (fun τ => Γ.x A τ a < i) (h0 a) (Nat.zero_le t) (by omega)
  have ho : ∀ τ, r ≤ τ → τ ≤ t → ∀ c, c ≠ a → Γ.x A τ c < i := by
    intro τ h5 h6 c hc
    by_contra h7
    refine hnp τ c a hc (.inl (by omega)) ?_
    by_cases h8 : τ = r
    · exact .inr (not_lt.1 (h4 (τ + 1) (by omega) (by omega)))
    · exact .inl (not_lt.1 (h4 τ (by omega) h6))
  refine ⟨ho t (by omega) le_rfl, fun j hj hjm hW => ?_⟩
  obtain ⟨q, h5, h6, h7, h8⟩ := lastT (fun τ => Γ.x A τ a < j) (s := r) (t := t) (by omega)
    (by omega) (by omega)
  have h9 := h8 (q + 1) (by omega) (by omega)
  have := x_up A q a
  refine solo_kill hW h6 (.inr (by omega)) (fun c hc => ?_) (fun τ h10 h11 c hc h12 => ?_)
  · have := ho q h5 (by omega) c hc
    have := ho (q + 1) (by omega) (by omega) c hc
    omega
  · have := ho τ (by omega) (by omega) c hc
    have := h4 τ (by omega) (by omega)
    omega

/-- **Two agents left of three possible holes** ([Bhattacharya2025Perpetual] Lemma 19 p. 20). -/
theorem two_left (hi : 2 ≤ i) (h0 : ∀ a, Γ.X A a < i)
    (h3 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Γ.X A a = 0 ∨ Γ.X A b = 0 ∨ Γ.X A c = 0)
    (w0 : Γ.W i A) (w1 : Γ.W (i + 1) A) (w2 : Γ.W (i + 2) A) : False := by
  have h0' : ∀ a, Γ.x A 0 a < i := h0
  by_cases hp : ∃ ρ a c, a ≠ c ∧ Γ.Tch A i ρ a ∧ Γ.Tch A i ρ c
  · obtain ⟨ρ, hp⟩ := hp
    obtain ⟨σ, -, -, ⟨a, c, hac, ha, hc⟩, hf⟩ := firstT
      (fun ρ => ∃ a c, a ≠ c ∧ Γ.Tch A i ρ a ∧ Γ.Tch A i ρ c) (Nat.zero_le ρ) hp
    obtain ⟨d, hd, hd'⟩ := gd_none (pair_kill w0 h0' (Nat.zero_le σ)
      fun ρ h1 h2 a c h4 h5 h6 => hf ρ h1 h2 ⟨a, c, h4, h5, h6⟩)
    have al : ∀ e, Γ.Tch A i σ e → Γ.X A e ≠ 0 := by
      intro e he h4
      have := (x_dead A e σ).2 h4
      have := (x_dead A e (σ + 1)).2 h4
      unfold Tch at he
      omega
    rcases h3 a c d hac (by rintro rfl; exact hd ha) (by rintro rfl; exact hd hc) with h | h | h
    · exact al a ha h
    · exact al c hc h
    · exact hd' ((x_dead A d (σ + 1)).2 h)
  · obtain ⟨t, a, ha⟩ := visit w2 (by omega) (fun a => by have := h0' a; omega)
    obtain ⟨-, hk⟩ := alone_kill h0' (fun ρ a c h1 h2 h4 => hp ⟨ρ, a, c, h1, h2, h4⟩) ha
      (by omega)
    refine gd_solo (hk i le_rfl (by omega) w0) (hk (i + 1) (by omega) le_rfl w1) (by omega)
      (fun _ _ => Iff.rfl) fun c d hc hd hcd => ?_
    rcases h3 c d a hcd hc hd with h | h | h
    · exact .inl ((x_dead A c t).2 h)
    · exact .inr ((x_dead A d t).2 h)
    · have := (x_dead A a t).2 h
      omega

/-- **One agent on each side of a possible hole `i + 1`** (after [Bhattacharya2025Perpetual]
Lemma 20 p. 21).  With the hole at `i` the left agent, and with the hole at `i + 2` the agent `q` on
the right, may already be destroyed. -/
theorem opposite {q : Fin k} (hi : 2 ≤ i) (hq : i + 2 ≤ Γ.X A q)
    (ho : ∀ c, c ≠ q → Γ.X A c ≤ i)
    (h1 : ∀ c d, c ≠ q → d ≠ q → c ≠ d → Γ.X A c = 0 ∨ Γ.X A d = 0)
    (w0 : Γ.W i A ∨ Γ.W i (Γ.restr A fun c => c = q)) (w1 : Γ.W (i + 1) A)
    (w2 : Γ.W (i + 2) A ∨ Γ.W (i + 2) (Γ.restr A fun c => c ≠ q)) : False := by
  have stay : ∀ t, (∀ τ, τ ≤ t → ∀ a, Γ.x A τ a ≠ i + 1) →
      i + 2 ≤ Γ.x A t q ∧ ∀ c, c ≠ q → Γ.x A t c ≤ i := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨hq, ho⟩
    | succ t ih =>
      intro h
      obtain ⟨h2, h3⟩ := ih fun τ hτ => h τ (by omega)
      refine ⟨?_, fun c hc => ?_⟩
      · have := h (t + 1) le_rfl q
        have := x_down A t q
        omega
      · have := h (t + 1) le_rfl c
        have := x_up A t c
        have := h3 c hc
        omega
  have al : ∀ t c d, c ≠ q → d ≠ q → c ≠ d → Γ.x A t c = 0 ∨ Γ.x A t d = 0 := by
    intro t c d hc hd hcd
    rw [x_dead A c t, x_dead A d t]
    exact h1 c d hc hd hcd
  have sq : ∀ t, (∀ τ, τ ≤ t → ∀ a, Γ.x A τ a ≠ i + 1) →
      Γ.Sep A t (fun c => c = q) ∧ Γ.Sep A t (fun c => c ≠ q) := by
    intro t h
    obtain ⟨h2, h3⟩ := stay t h
    refine ⟨fun a c ha hc hac => ?_, fun a c ha hc hac => ?_⟩
    · have ha' : a = q := ha
      subst ha'
      have := h3 c hc
      omega
    · have hc' : c = q := not_not.1 hc
      subst hc'
      have := h3 a ha
      omega
  by_cases hit : ∃ t a, Γ.x A t a = i + 1
  · obtain ⟨t, hit⟩ := hit
    obtain ⟨t, -, -, ⟨a, ha⟩, hf⟩ := firstT (fun t => ∃ a, Γ.x A t a = i + 1) (Nat.zero_le t) hit
    have hf' : ∀ τ, τ < t → ∀ a, Γ.x A τ a ≠ i + 1 := fun τ h a h2 => hf τ (Nat.zero_le τ) h ⟨a, h2⟩
    obtain _ | u := t
    · exfalso
      by_cases haq : a = q
      · subst haq
        have : Γ.x A 0 a = Γ.X A a := rfl
        omega
      · have := ho a haq
        have : Γ.x A 0 a = Γ.X A a := rfl
        omega
    obtain ⟨h2, h3⟩ := stay u fun τ hτ => hf' τ (by omega)
    have g1 := gd_kill_top w1 u
    by_cases hqh : Γ.x A (u + 1) q = i + 1
    · have g2 : Γ.Gd A (i + 2) (u + 1) fun c => c ≠ q := by
        rcases w2 with w2 | w2
        · refine solo_kill w2 (Nat.lt_succ_self u) (.inl ?_) (fun c hc => ?_) fun τ _ _ => by omega
          · have := x_down A u q
            omega
          · have := h3 c hc
            have := x_up A u c
            omega
        · exact gd_run (s := 0) w2 (Nat.zero_le _) fun τ _ h => (sq τ fun τ' h' => hf' τ' (by omega)).2
      by_cases hc : ∃ c, c ≠ q ∧ Γ.x A (u + 1) c = i + 1
      · obtain ⟨c, hc, hc'⟩ := hc
        obtain ⟨d, hd, hd'⟩ := gd_none g1
        rcases al (u + 1) c d hc (by rintro rfl; exact hd.2 hqh) (by rintro rfl; exact hd.2 hc')
          with h | h
        · omega
        · exact hd' h
      · refine gd_solo g2 g1 (by omega) (fun d _ => ⟨?_, fun hd => ⟨?_, ?_⟩⟩)
          fun c d hc hd hcd => al _ c d hc hd hcd
        · rintro h rfl
          exact h.2 hqh
        · have := h3 d hd
          omega
        · exact fun h => hc ⟨d, hd, h⟩
    · have haq : a ≠ q := by rintro rfl; exact hqh ha
      have hau : Γ.x A u a = i := by
        have := h3 a haq
        have := x_up A u a
        omega
      have := x_down A u q
      have dd : ∀ d, d ≠ q → d ≠ a → Γ.x A (u + 1) d = 0 := by
        intro d hd hda
        rcases al (u + 1) a d haq hd (Ne.symm hda) with h | h
        · omega
        · exact h
      have g0 : Γ.Gd A i (u + 1) fun c => c = q := by
        rcases w0 with w0 | w0
        · refine gd_congr (gd_kill_top w0 u) fun d hd => ⟨fun h => ?_, ?_⟩
          · by_contra hdq
            by_cases hda : d = a
            · subst hda
              exact h.1 hau
            · exact hd (dd d hdq hda)
          · rintro rfl
            omega
        · exact gd_run (s := 0) w0 (Nat.zero_le _) fun τ _ h => (sq τ fun τ' h' => hf' τ' (by omega)).1
      refine gd_solo g0 g1 (by omega) (fun d hd => ⟨fun h => ?_, ?_⟩) ?_
      · by_contra hdq
        by_cases hda : d = a
        · subst hda
          exact h.2 ha
        · exact hd (dd d hdq hda)
      · rintro rfl
        exact ⟨by omega, hqh⟩
      · rintro c d rfl rfl h
        exact absurd rfl h
  · have nh : ∀ t a, Γ.x A t a ≠ i + 1 := fun t a h => hit ⟨t, a, h⟩
    have st := fun t => stay t fun τ _ => nh τ
    have ss := fun t => sq t fun τ _ => nh τ
    have rg := Γ.win_range _ _ w1
    rcases goal w1 with g | ⟨h0, g⟩
    · obtain ⟨t, a, ha⟩ := g i (by omega) (by omega)
      have haq : a ≠ q := by
        rintro rfl
        have := (st t).1
        omega
      have g0 : Γ.Gd A i (t + 1) fun c => c = q := by
        rcases w0 with w0 | w0
        · refine gd_congr (gd_kill_top w0 t) fun d hd => ⟨fun h => ?_, ?_⟩
          · by_contra hdq
            by_cases hda : d = a
            · subst hda
              exact h.1 ha
            · rcases al (t + 1) a d haq hdq (Ne.symm hda) with h | h
              · have := (x_dead' A a t (t + 1)).1 h
                omega
              · exact hd h
          · rintro rfl
            have := (st t).1
            have := (st (t + 1)).1
            omega
        · exact gd_run (s := 0) w0 (Nat.zero_le _) fun τ _ _ => (ss τ).1
      have key : ∀ s b, Γ.x (Γ.restr (Γ.tr A (t + 1)) fun c => c = q) s b = 0 ∨
          i + 2 ≤ Γ.x (Γ.restr (Γ.tr A (t + 1)) fun c => c = q) s b := by
        intro s b
        unfold x
        rw [tr_restr_from fun τ _ _ => (ss τ).1]
        by_cases hb : b = q
        · right
          rw [(x_restr A (fun c => c = q) _ b).1 hb, hb]
          exact (st _).1
        · exact .inl ((x_restr A (fun c => c = q) _ b).2 hb)
      rcases goal g0 with g' | ⟨-, g'⟩
      · obtain ⟨s, b, h⟩ := g' 1 le_rfl (by omega)
        have := key s b
        omega
      · obtain ⟨s, b, h⟩ := g' (i + 1) (by omega) (by omega)
        have := key s b
        omega
    · obtain ⟨t, a, ha⟩ := g (i + 2) (by omega) (by omega)
      have haq : a = q := by
        by_contra haq
        have := (st t).2 a haq
        omega
      subst haq
      have g2 : Γ.Gd A (i + 2) (t + 1) fun c => c ≠ a := by
        rcases w2 with w2 | w2
        · refine solo_kill w2 (Nat.lt_succ_self t) (.inl ha) (fun c hc => ?_) fun τ _ _ => by omega
          have := (st t).2 c hc
          have := (st (t + 1)).2 c hc
          omega
        · exact gd_run (s := 0) w2 (Nat.zero_le _) fun τ _ _ => (ss τ).2
      have key : ∀ s b, Γ.x (Γ.restr (Γ.tr A (t + 1)) fun c => c ≠ a) s b ≤ i := by
        intro s b
        unfold x
        rw [tr_restr_from fun τ _ _ => (ss τ).2]
        by_cases hb : b ≠ a
        · rw [(x_restr A (fun c => c ≠ a) _ b).1 hb]
          exact (st _).2 b hb
        · rw [(x_restr A (fun c => c ≠ a) _ b).2 hb]
          omega
      rcases goal g2 with g' | ⟨h5, g'⟩
      · obtain ⟨s, b, h⟩ := g' (i + 1) (by omega) (by omega)
        have := key s b
        omega
      · obtain ⟨s, b, h⟩ := g' n h5 le_rfl
        have := key s b
        omega

/-- **Three agents left of seven possible holes** `i, …, i + 6` are in some round all in the part
`i, …` ([Bhattacharya2025Perpetual] Lemma 22 p. 21). -/
theorem three_left (hk : k ≤ 3) (hi : 2 ≤ i) (h0 : ∀ a, Γ.X A a < i)
    (hW : ∀ j, i ≤ j → j ≤ i + 6 → Γ.W j A) :
    ∃ t a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Γ.Tch A i t a ∧ Γ.Tch A i t b ∧ Γ.Tch A i t c := by
  by_contra hno
  have hno : ∀ t a b c, a ≠ b → a ≠ c → b ≠ c → Γ.Tch A i t a → Γ.Tch A i t b →
      Γ.Tch A i t c → False := fun t a b c h1 h2 h3 h4 h5 h6 =>
    hno ⟨t, a, b, c, h1, h2, h3, h4, h5, h6⟩
  have h0' : ∀ a, Γ.x A 0 a < i := h0
  have mono : ∀ {j t a}, i ≤ j → Γ.Tch A j t a → Γ.Tch A i t a := by
    intro j t a hj h
    unfold Tch at h ⊢
    omega
  -- two agents touch the part from `i + 3` on in one round
  have P4 : ∃ t a c, a ≠ c ∧ Γ.Tch A (i + 3) t a ∧ Γ.Tch A (i + 3) t c := by
    by_contra hnp
    obtain ⟨t, a, ha⟩ := visit (m := i + 5) (hW (i + 6) (by omega) le_rfl) (by omega)
      (fun a => by have := h0' a; omega)
    obtain ⟨hl, hs⟩ := alone_kill (i := i + 3) (fun a => by have := h0' a; omega)
      (fun ρ a c h1 h2 h3 => hnp ⟨ρ, a, c, h1, h2, h3⟩) ha (by omega)
    refine two_left (i := i + 3) (A := Γ.restr (Γ.tr A t) fun c => c ≠ a) (by omega) (fun c => ?_)
      (fun c d e h1 h2 h3 => ?_) (hs (i + 3) (by omega) (by omega) (hW _ (by omega) (by omega)))
      (hs (i + 4) (by omega) (by omega) (hW _ (by omega) (by omega)))
      (hs (i + 5) (by omega) (by omega) (hW _ (by omega) (by omega)))
    · by_cases hc : c ≠ a
      · rw [(x_restr A (fun c => c ≠ a) t c).1 hc]
        exact hl c hc
      · rw [(x_restr A (fun c => c ≠ a) t c).2 hc]
        omega
    · by_cases hc : c ≠ a
      · by_cases hd : d ≠ a
        · by_cases he : e ≠ a
          · exact absurd (third hk hd h1 hc (Ne.symm h3) he) h2
          · exact .inr (.inr ((x_restr A (fun c => c ≠ a) t e).2 he))
        · exact .inr (.inl ((x_restr A (fun c => c ≠ a) t d).2 hd))
      · exact .inl ((x_restr A (fun c => c ≠ a) t c).2 hc)
  obtain ⟨t', P4⟩ := P4
  obtain ⟨T, -, -, ⟨a, b, hab, ha, hb⟩, hf⟩ := firstT
    (fun t => ∃ a c, a ≠ c ∧ Γ.Tch A (i + 3) t a ∧ Γ.Tch A (i + 3) t c) (Nat.zero_le t') P4
  have g4 := pair_kill (hW (i + 3) (by omega) (by omega)) (s := 0)
    (fun a => by have := h0' a; omega) (Nat.zero_le T)
    fun ρ h1 h2 a c h3 h4 h5 => hf ρ h1 h2 ⟨a, c, h3, h4, h5⟩
  have haT : i + 2 ≤ Γ.x A T a := by
    have := x_up A T a
    unfold Tch at ha
    omega
  have hbT : i + 2 ≤ Γ.x A T b := by
    have := x_up A T b
    unfold Tch at hb
    omega
  -- the last time at which nobody is in the part from `i + 2` on
  obtain ⟨s0, -, hs0, hs1, hs2⟩ := lastT (fun τ => ∀ a, Γ.x A τ a < i + 2) (s := 0) (t := T)
    (fun a => by have := h0' a; omega) (Nat.zero_le T) (fun h => by have := h a; omega)
  have some2 : ∀ τ, s0 < τ → τ ≤ T → ∃ a, i + 2 ≤ Γ.x A τ a := by
    intro τ h1 h2
    by_contra h3
    exact hs2 τ h1 h2 fun a => by
      by_contra h4
      exact h3 ⟨a, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, T = u + 1 := ⟨T - 1, by omega⟩
  obtain ⟨σ, hσ0, hσ1, ⟨p, q, hpq, hp, hq⟩, hσf⟩ := firstT
    (fun t => ∃ a c, a ≠ c ∧ Γ.Tch A (i + 2) t a ∧ Γ.Tch A (i + 2) t c) (s := s0) (t := u)
    (by omega) ⟨a, b, hab, .inr haT, .inr hbT⟩
  have g3 := pair_kill (hW (i + 2) (by omega) (by omega)) (s := s0) hs1 hσ0
    fun ρ h1 h2 a c h3 h4 h5 => hσf ρ h1 h2 ⟨a, c, h3, h4, h5⟩
  -- as long as both agents stay, the third agent is alone outside
  have oth : ∀ p q, p ≠ q → Γ.Tch A (i + 2) σ p → Γ.Tch A (i + 2) σ q → ∀ s,
      (∀ τ, σ < τ → τ ≤ s → i ≤ Γ.x A τ p ∧ i ≤ Γ.x A τ q) → ∀ w, w ≠ p → w ≠ q →
      ∀ τ, σ ≤ τ → τ ≤ s → ¬ Γ.Tch A i τ w := by
    intro p q hpq hp hq s h w hwp hwq τ h1 h2 h3
    by_cases h4 : τ = σ
    · subst h4
      exact hno τ p q w hpq (Ne.symm hwp) (Ne.symm hwq) (mono (by omega) hp)
        (mono (by omega) hq) h3
    · have := h τ (by omega) h2
      exact hno τ p q w hpq (Ne.symm hwp) (Ne.symm hwq) (.inl this.1) (.inl this.2) h3
  have run3 : ∀ p q, p ≠ q → Γ.Tch A (i + 2) σ p → Γ.Tch A (i + 2) σ q → ∀ s, σ ≤ s →
      (∀ τ, σ < τ → τ ≤ s → i ≤ Γ.x A τ p ∧ i ≤ Γ.x A τ q) →
      Γ.Gd A (i + 2) (s + 1) fun c => c ≠ p ∧ c ≠ q := by
    intro p q hpq hp hq s hs h
    have g : Γ.Gd A (i + 2) (σ + 1) fun c => c ≠ p ∧ c ≠ q := by
      refine gd_congr g3 fun c _ => ⟨fun hn => ⟨?_, ?_⟩, fun hn h' => ?_⟩
      · rintro rfl; exact hn hp
      · rintro rfl; exact hn hq
      · exact hno σ p q c hpq (Ne.symm hn.1) (Ne.symm hn.2) (mono (by omega) hp)
          (mono (by omega) hq) (mono (by omega) h')
    refine gd_run g (by omega) fun τ h1 h2 c d hc hd hcd => ?_
    have h3 := oth p q hpq hp hq s h c hc.1 hc.2 τ (by omega) (by omega)
    have h4 := h τ (by omega) (by omega)
    have h5 : i ≤ Γ.x A τ d := by
      by_cases hdp : d = p
      · rw [hdp]; exact h4.1
      · by_cases hdq : d = q
        · rw [hdq]; exact h4.2
        · exact absurd ⟨hdp, hdq⟩ hd
    unfold Tch at h3
    omega
  -- neither of the two agents leaves the part from `i` on
  have key : ∀ p q, p ≠ q → Γ.Tch A (i + 2) σ p → Γ.Tch A (i + 2) σ q → ∀ v, σ < v → v ≤ u →
      (∀ τ, σ < τ → τ ≤ v → i ≤ Γ.x A τ p ∧ i ≤ Γ.x A τ q) → Γ.x A (v + 1) p < i → False := by
    intro p q hpq hp hq v hv hvu h hout
    have ho := oth p q hpq hp hq v h
    have hvp := (h v hv le_rfl).1
    have hvd := x_down A v p
    obtain ⟨s1, hs1, hs1', hs1''⟩ : ∃ s1, σ ≤ s1 ∧ s1 ≤ σ + 1 ∧ i + 2 ≤ Γ.x A s1 p := by
      rcases hp with hp | hp
      · exact ⟨σ, le_rfl, by omega, hp⟩
      · exact ⟨σ + 1, by omega, le_rfl, hp⟩
    obtain ⟨s, hs3, hs4, hs5, hs6⟩ := lastT (fun τ => i + 2 ≤ Γ.x A τ p) hs1''
      (show s1 ≤ v + 1 by omega) (by omega)
    have hsv : s < v := by
      by_contra h1
      obtain rfl : s = v := by omega
      omega
    have hqh : ∀ τ, s < τ → τ ≤ v + 1 → i + 2 ≤ Γ.x A τ q := by
      intro τ h1 h2
      obtain ⟨c, hc⟩ := some2 τ (by omega) (by omega)
      by_cases hcp : c = p
      · subst hcp
        exact absurd hc (hs6 τ h1 h2)
      · by_cases hcq : c = q
        · rwa [hcq] at hc
        · exfalso
          obtain ⟨τ', rfl⟩ : ∃ τ', τ = τ' + 1 := ⟨τ - 1, by omega⟩
          exact ho c hcp hcq τ' (by omega) (by omega) (.inr (by omega))
    have hol : ∀ τ, s < τ → τ ≤ v → ∀ c, c ≠ p →
        (i + 2 ≤ Γ.x A τ c ∧ i + 2 ≤ Γ.x A (τ + 1) c) ∨ (Γ.x A τ c < i ∧ Γ.x A (τ + 1) c < i) := by
      intro τ h1 h2 c hc
      by_cases hcq : c = q
      · rw [hcq]
        exact .inl ⟨hqh τ h1 (by omega), hqh (τ + 1) (by omega) (by omega)⟩
      · have := ho c hc hcq τ (by omega) h2
        unfold Tch at this
        exact .inr (by omega)
    have g1 : Γ.Gd A i (v + 1) fun c => c ≠ p :=
      solo_kill (hW i le_rfl (by omega)) (Nat.lt_succ_self v) (.inl (by omega))
        (fun c hc => by have := hol v hsv le_rfl c hc; omega) fun τ _ _ => by omega
    have g2 : Γ.Gd A (i + 1) (v + 1) fun c => c ≠ p := by
      have h1 := x_down A s p
      obtain ⟨ρ, h2, h3, h4, h5⟩ := lastT (fun τ => i + 1 ≤ Γ.x A τ p) (s := s + 1) (t := v + 1)
        (by omega) (by omega) (by omega)
      have h6 := hs6 ρ (by omega) (by omega)
      refine solo_kill (hW _ (by omega) (by omega)) h3 (.inl (by omega))
        (fun c hc => by have := hol ρ (by omega) (by omega) c hc; omega) fun τ h7 h8 c hc h9 => ?_
      have := hol τ (by omega) (by omega) c hc
      have := h5 τ h7 (by omega)
      have := (h τ (by omega) (by omega)).1
      omega
    have g3 := run3 p q hpq hp hq v (by omega) h
    have xr := fun c => x_restr A (fun c => c ≠ p) (v + 1) c
    refine opposite (A := Γ.restr (Γ.tr A (v + 1)) fun c => c ≠ p) (q := q) hi ?_ (fun c hc => ?_)
      (fun c d hc hd hcd => ?_) (.inl g1) g2 (.inr ?_)
    · rw [(xr q).1 (Ne.symm hpq)]
      exact hqh (v + 1) (by omega) le_rfl
    · by_cases hcp : c ≠ p
      · rw [(xr c).1 hcp]
        have := ho c hcp hc v (by omega) le_rfl
        unfold Tch at this
        omega
      · rw [(xr c).2 hcp]
        omega
    · by_cases hcp : c ≠ p
      · by_cases hdp : d ≠ p
        · exact absurd (third hk hpq hcp hc hdp hd) hcd
        · exact .inr ((xr d).2 hdp)
      · exact .inl ((xr c).2 hcp)
    · rw [Γ.restr_restr]
      exact g3
  have both : ∀ v, v ≤ u + 1 → ∀ τ, σ < τ → τ ≤ v → i ≤ Γ.x A τ p ∧ i ≤ Γ.x A τ q := by
    intro v
    induction v with
    | zero => intro _ τ h1 h2; omega
    | succ v ih =>
      intro hv τ h1 h2
      by_cases h3 : τ ≤ v
      · exact ih (by omega) τ h1 h3
      obtain rfl : τ = v + 1 := by omega
      by_cases h4 : v = σ
      · subst h4
        have := x_down A v p
        have := x_down A v q
        unfold Tch at hp hq
        omega
      have ih := ih (by omega)
      constructor
      · by_contra h5
        exact key p q hpq hp hq v (by omega) (by omega) ih (by omega)
      · by_contra h5
        exact key q p (Ne.symm hpq) hq hp v (by omega) (by omega)
          (fun τ h6 h7 => (ih τ h6 h7).symm) (by omega)
  have bo := both (u + 1) le_rfl
  have g3' := run3 p q hpq hp hq (u + 1) (by omega) bo
  have ho := oth p q hpq hp hq (u + 1) bo
  have hmem : ∀ c, Γ.Tch A (i + 3) (u + 1) c → c = p ∨ c = q := by
    intro c hc
    by_contra h1
    push Not at h1
    exact ho c h1.1 h1.2 (u + 1) (by omega) le_rfl (mono (by omega) hc)
  refine gd_solo g3' g4 (by omega) (fun c _ => ⟨fun h => ⟨?_, ?_⟩, fun h h' => ?_⟩)
    fun c d hc hd hcd => absurd (third hk hpq hc.1 hc.2 hd.1 hd.2) hcd
  · rintro rfl
    rcases hmem a ha with h1 | h1
    · exact h (h1 ▸ ha)
    · rcases hmem b hb with h2 | h2
      · exact h (h2 ▸ hb)
      · exact hab (h1.trans h2.symm)
  · rintro rfl
    rcases hmem a ha with h1 | h1
    · rcases hmem b hb with h2 | h2
      · exact hab (h1.trans h2.symm)
      · exact h (h2 ▸ hb)
    · exact h (h1 ▸ ha)
  · rcases hmem c h' with h1 | h1
    · exact h.1 h1
    · exact h.2 h1

/-- **Three agents at the end of a path with eight possible holes fail**
([Bhattacharya2025Perpetual] Lemma 25 p. 23). -/
theorem no_win (hk : k ≤ 3) (h0 : ∀ a, Γ.X A a ≤ 1)
    (hW : ∀ j, 2 ≤ j → j ≤ 9 → Γ.W j A) : False := by
  have h0' : ∀ a, Γ.x A 0 a ≤ 1 := h0
  have w2 := hW 2 le_rfl (by omega)
  have w3 := hW 3 (by omega) (by omega)
  have w4 := hW 4 (by omega) (by omega)
  obtain ⟨T', hT'⟩ := three_left hk (i := 3) (by omega) (fun a => by have := h0 a; omega)
    fun j h1 h2 => hW j (by omega) (by omega)
  obtain ⟨T, -, -, ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩, hf⟩ := firstT
    (fun t => ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Γ.Tch A 3 t a ∧ Γ.Tch A 3 t b ∧ Γ.Tch A 3 t c)
    (Nat.zero_le T') hT'
  have hf : ∀ τ, τ < T → ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Γ.Tch A 3 τ a → Γ.Tch A 3 τ b →
      Γ.Tch A 3 τ c → False := fun τ h a b c h1 h2 h3 h4 h5 h6 =>
    hf τ (Nat.zero_le τ) h ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩
  have enter : ∀ c, Γ.Tch A 3 T c → Γ.x A T c < 3 → Γ.x A T c = 2 ∧ Γ.x A (T + 1) c = 3 := by
    intro c h1 h2
    have := x_up A T c
    unfold Tch at h1
    omega
  -- two agents enter in round `T`
  have core2 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Γ.Tch A 3 T a → Γ.Tch A 3 T b → Γ.Tch A 3 T c →
      Γ.x A T b < 3 → Γ.x A T c < 3 → False := by
    intro a b c hab hac hbc ha hb hc hb3 hc3
    have eb := enter b hb hb3
    have ec := enter c hc hc3
    have only : ∀ d, d ≠ b → d ≠ c → d = a := fun d h1 h2 => third hk hbc h1 h2 hab hac
    by_cases h : Γ.x A T a = 3 ∨ Γ.x A (T + 1) a = 3
    · obtain ⟨d, hd, -⟩ := gd_none (gd_kill_top w3 T)
      by_cases h1 : d = b
      · subst h1; exact hd.2 eb.2
      by_cases h2 : d = c
      · subst h2; exact hd.2 ec.2
      rw [only d h1 h2] at hd
      omega
    · have := x_down A T a
      have := x_up A T a
      unfold Tch at ha
      have e : ∀ j, j = 2 ∨ j = 3 → ∀ d, (Γ.x A T d ≠ j ∧ Γ.x A (T + 1) d ≠ j) ↔ d = a := by
        intro j hj d
        constructor
        · intro hd
          refine only d ?_ ?_
          · rintro rfl; omega
          · rintro rfl; omega
        · rintro rfl
          omega
      refine gd_solo (gd_kill_top w2 T) (gd_kill_top w3 T) (by omega)
        (fun d _ => (e 3 (by omega) d).trans (e 2 (by omega) d).symm) fun d d' h1 h2 h3 => ?_
      exact absurd (((e 2 (by omega) d).1 h1).trans ((e 2 (by omega) d').1 h2).symm) h3
  -- one agent enters in round `T`
  have core1 : ∀ e f c, e ≠ f → e ≠ c → f ≠ c → Γ.Tch A 3 T c → Γ.x A T c < 3 → ∀ m, m < T →
      Γ.x A m e < 3 → (∀ τ, m < τ → τ ≤ T → 3 ≤ Γ.x A τ e ∧ 3 ≤ Γ.x A τ f) → False := by
    intro e f c hef hec hfc hc hc3 m hm hme hin
    have ec := enter c hc hc3
    have all : ∀ d, d = e ∨ d = f ∨ d = c := by
      intro d
      by_cases h1 : d = e
      · exact .inl h1
      by_cases h2 : d = f
      · exact .inr (.inl h2)
      exact .inr (.inr (third hk hef h1 h2 (Ne.symm hec) (Ne.symm hfc)))
    have clow : ∀ τ, m ≤ τ → τ ≤ T → Γ.x A τ c ≤ 2 := by
      intro τ h1 h2
      by_cases h3 : τ = T
      · subst h3; omega
      by_contra h4
      have h5 := hin (τ + 1) (by omega) (by omega)
      exact hf τ (by omega) e f c hef hec hfc (.inr h5.1) (.inr h5.2) (.inl (by omega))
    have both : ∀ ρ, m ≤ ρ → ρ ≤ T → (Γ.x A ρ e = 3 ∨ Γ.x A (ρ + 1) e = 3) →
        ¬ (Γ.x A ρ f = 3 ∨ Γ.x A (ρ + 1) f = 3) := by
      intro ρ h1 h2 h3 h4
      have g := gd_kill_top w3 ρ
      by_cases h5 : ρ = T
      · subst h5
        obtain ⟨d, hd, -⟩ := gd_none g
        rcases all d with rfl | rfl | rfl <;> omega
      · have g' : Γ.Gd A 3 (ρ + 1) fun d => d = c := by
          refine gd_congr g fun d _ => ⟨fun hd => ?_, ?_⟩
          · rcases all d with rfl | rfl | rfl
            · omega
            · omega
            · rfl
          · rintro rfl
            have := clow ρ h1 h2
            have := clow (ρ + 1) (by omega) (by omega)
            omega
        have sp : ∀ τ, ρ < τ → τ ≤ T → Γ.Sep A τ fun d => d = c := by
          intro τ h6 h7 d d' hd hd' h8
          have hd : d = c := hd
          subst hd
          have := clow τ (by omega) h7
          have := hin τ (by omega) h7
          rcases all d' with rfl | rfl | rfl
          · omega
          · omega
          · exact absurd rfl hd'
        have g2 := gd_kill (gd_run (t := T) g' (by omega) fun τ h6 h7 => sp τ (by omega) (by omega))
          (sp T (by omega) le_rfl)
        obtain ⟨d, ⟨hd, hd'⟩, -⟩ := gd_none g2
        have hd : d = c := hd
        subst hd
        omega
    have em : Γ.x A m e = 2 ∧ Γ.x A (m + 1) e = 3 := by
      have := (hin (m + 1) (by omega) (by omega)).1
      have := x_up A m e
      omega
    have fm : 4 ≤ Γ.x A m f ∧ 4 ≤ Γ.x A (m + 1) f := by
      have := (hin (m + 1) (by omega) (by omega)).2
      have := x_up A m f
      have := both m le_rfl (by omega) (.inr em.2)
      omega
    by_cases h : ∃ τ, m < τ ∧ τ ≤ T ∧ 4 ≤ Γ.x A τ e
    · obtain ⟨τ, h1, h2, h3⟩ := h
      obtain ⟨μ, h4, h5, h6, h7⟩ := firstT (fun τ => 4 ≤ Γ.x A τ e) (s := m + 1) (t := τ) h1 h3
      have h8 : μ ≠ m + 1 := by rintro rfl; omega
      obtain ⟨μ, rfl⟩ : ∃ μ', μ = μ' + 1 := ⟨μ - 1, by omega⟩
      have e3 : ∀ τ, m < τ → τ ≤ μ → Γ.x A τ e = 3 := by
        intro τ h9 h10
        have := h7 τ (by omega) (by omega)
        have := (hin τ h9 (by omega)).1
        omega
      have eμ := e3 μ (by omega) le_rfl
      have := x_up A μ e
      have f4 : ∀ τ, m < τ → τ ≤ μ + 1 → 4 ≤ Γ.x A τ f := by
        intro τ h9 h10
        have := (hin τ h9 (by omega)).2
        by_cases h11 : τ = μ + 1
        · subst h11
          have := both μ (by omega) (by omega) (.inl eμ)
          omega
        · have := both τ (by omega) (by omega) (.inl (e3 τ h9 (by omega)))
          omega
      have sp : ∀ τ, m < τ → τ ≤ μ → ∀ R, Γ.Sep A τ R := by
        intro τ h9 h10 R d d' hd hd' h11
        have := e3 τ h9 h10
        have := f4 τ h9 (by omega)
        have := clow τ (by omega) (by omega)
        have hne : d ≠ d' := by rintro rfl; exact hd' hd
        rcases all d with rfl | rfl | rfl <;> rcases all d' with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | omega
      have cm := clow m le_rfl (by omega)
      have cm' := clow (m + 1) (by omega) (by omega)
      have cμ := clow μ (by omega) (by omega)
      have cμ' := clow (μ + 1) (by omega) (by omega)
      have fμ := f4 μ (by omega) (by omega)
      have fμ' := f4 (μ + 1) (by omega) le_rfl
      have g3 : Γ.Gd A 3 (μ + 1) fun d => d ≠ e := by
        refine gd_run (gd_congr (gd_kill_top w3 m) fun d _ => ⟨?_, fun hd => ?_⟩) (by omega)
          fun τ h9 h10 => sp τ (by omega) (by omega) _
        · rintro hd rfl
          omega
        · rcases all d with rfl | rfl | rfl
          · exact absurd rfl hd
          · omega
          · omega
      have g2 : Γ.Gd A 2 (μ + 1) (fun d => d ≠ e) ∨
          Γ.Gd A 2 (μ + 1) (fun d => d ≠ e ∧ d = f) := by
        by_cases h9 : Γ.x A m c = 2 ∨ Γ.x A (m + 1) c = 2
        · right
          refine gd_run (gd_congr (gd_kill_top w2 m) fun d _ => ⟨fun hd => ?_, ?_⟩) (by omega)
            fun τ h9 h10 => sp τ (by omega) (by omega) _
          · rcases all d with rfl | rfl | rfl
            · omega
            · exact ⟨Ne.symm hef, rfl⟩
            · omega
          · rintro ⟨-, rfl⟩
            omega
        · left
          refine gd_run (gd_congr (gd_kill_top w2 m) fun d _ => ⟨?_, fun hd => ?_⟩) (by omega)
            fun τ h9 h10 => sp τ (by omega) (by omega) _
          · rintro hd rfl
            omega
          · rcases all d with rfl | rfl | rfl
            · exact absurd rfl hd
            · omega
            · omega
      have g4 : Γ.Gd A 4 (μ + 1) (fun d => d ≠ e) ∨
          Γ.Gd A 4 (μ + 1) (fun d => d ≠ e ∧ d ≠ f) := by
        by_cases h9 : Γ.x A μ f = 4 ∨ Γ.x A (μ + 1) f = 4
        · right
          refine gd_congr (gd_kill_top w4 μ) fun d _ => ⟨fun hd => ⟨?_, ?_⟩, fun hd => ?_⟩
          · rintro rfl; omega
          · rintro rfl; omega
          · rcases all d with rfl | rfl | rfl
            · exact absurd rfl hd.1
            · exact absurd rfl hd.2
            · omega
        · left
          refine gd_congr (gd_kill_top w4 μ) fun d _ => ⟨?_, fun hd => ?_⟩
          · rintro hd rfl
            omega
          · rcases all d with rfl | rfl | rfl
            · exact absurd rfl hd
            · omega
            · omega
      have xr := fun d => x_restr A (fun d => d ≠ e) (μ + 1) d
      refine opposite (A := Γ.restr (Γ.tr A (μ + 1)) fun d => d ≠ e) (q := f) (i := 2) le_rfl ?_
        (fun d hd => ?_) (fun d d' hd hd' hdd => ?_) ?_ g3 ?_
      · rw [(xr f).1 (Ne.symm hef)]
        exact fμ'
      · rcases all d with rfl | rfl | rfl
        · rw [(xr d).2 fun h => h rfl]
          omega
        · exact absurd rfl hd
        · rw [(xr d).1 (Ne.symm hec)]
          exact cμ'
      · rcases all d with rfl | rfl | rfl
        · exact .inl ((xr d).2 fun h => h rfl)
        · exact absurd rfl hd
        · rcases all d' with rfl | rfl | rfl
          · exact .inr ((xr d').2 fun h => h rfl)
          · exact absurd rfl hd'
          · exact absurd rfl hdd
      · rw [Γ.restr_restr]
        exact g2
      · rw [Γ.restr_restr]
        exact g4
    · have e3 : ∀ τ, m < τ → τ ≤ T → Γ.x A τ e = 3 := by
        intro τ h9 h10
        have := (hin τ h9 h10).1
        by_contra h11
        exact h ⟨τ, h9, h10, by omega⟩
      have f4 : ∀ τ, m < τ → τ ≤ T → 4 ≤ Γ.x A τ f ∧ 4 ≤ Γ.x A (τ + 1) f := by
        intro τ h9 h10
        have := (hin τ h9 h10).2
        have := both τ (by omega) h10 (.inl (e3 τ h9 h10))
        have := x_down A τ f
        omega
      have sp : ∀ τ, m < τ → τ ≤ T → ∀ R, Γ.Sep A τ R := by
        intro τ h9 h10 R d d' hd hd' h11
        have := e3 τ h9 h10
        have := f4 τ h9 (by omega)
        have := clow τ (by omega) (by omega)
        have hne : d ≠ d' := by rintro rfl; exact hd' hd
        rcases all d with rfl | rfl | rfl <;> rcases all d' with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | omega
      have f4T := f4 T hm le_rfl
      have g : ∀ j, j = 2 ∨ j = 3 → Γ.W j A → Γ.Gd A j (T + 1) fun d => d = f := by
        intro j hj hw
        refine gd_congr (gd_kill (gd_run (t := T) (gd_kill_top hw m) (by omega)
          fun τ h9 h10 => sp τ (by omega) (by omega) _) (sp T hm le_rfl _)) fun d _ =>
            ⟨fun hd => ?_, ?_⟩
        · rcases all d with rfl | rfl | rfl
          · omega
          · rfl
          · omega
        · rintro rfl
          omega
      refine gd_solo (g 2 (by omega) w2) (g 3 (by omega) w3) (by omega) (fun _ _ => Iff.rfl) ?_
      rintro d d' rfl rfl h9
      exact absurd rfl h9
  have one : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Γ.Tch A 3 T c → Γ.x A T c < 3 → 3 ≤ Γ.x A T a →
      3 ≤ Γ.x A T b → False := by
    intro a b c hab hac hbc hc hc3 ha3 hb3
    obtain ⟨m, -, h2, h3, h4⟩ := lastT (fun τ => ¬ (3 ≤ Γ.x A τ a ∧ 3 ≤ Γ.x A τ b)) (s := 0)
      (t := T) (fun h => by have := h0' a; omega) (Nat.zero_le T) (fun h => h ⟨ha3, hb3⟩)
    have h4 := fun τ h5 h6 => not_not.1 (h4 τ h5 h6)
    by_cases h5 : Γ.x A m a < 3
    · exact core1 a b c hab hac hbc hc hc3 m h2 h5 h4
    · exact core1 b a c (Ne.symm hab) hbc hac hc hc3 m h2 (by omega)
        fun τ h6 h7 => (h4 τ h6 h7).symm
  rcases Nat.lt_or_ge (Γ.x A T a) 3 with ha3 | ha3 <;>
    rcases Nat.lt_or_ge (Γ.x A T b) 3 with hb3 | hb3 <;>
    rcases Nat.lt_or_ge (Γ.x A T c) 3 with hc3 | hc3
  · exact core2 a b c hab hac hbc ha hb hc hb3 hc3
  · exact core2 c a b (Ne.symm hac) (Ne.symm hbc) hab hc ha hb ha3 hb3
  · exact core2 b a c (Ne.symm hab) hbc hac hb ha hc ha3 hc3
  · exact one b c a hbc (Ne.symm hab) (Ne.symm hac) ha ha3 hb3 hc3
  · exact core2 a b c hab hac hbc ha hb hc hb3 hc3
  · exact one a c b hac hab (Ne.symm hbc) hb hb3 ha3 hc3
  · exact one a b c hab hac hbc hc hc3 ha3 hb3
  · obtain _ | u := T
    · have := h0' a
      omega
    · exact hf u (Nat.lt_succ_self u) a b c hab hac hbc (.inr ha3) (.inr hb3) (.inr hc3)

end Game

/-! ## Part 2: the engine plays the game -/

section Bridge

variable {k n D : ℕ}

/-- The protocol explores from `A` when the hole is `b`, against every activation schedule. -/
def WS (G : PortGraph (Fin n) D) (P : Proto) (b : ℕ)
    (A : Fin k → Option (Fin n × Option ℕ × ℕ)) : Prop :=
  ∃ g : Fin n, g.val + 1 = b ∧ g.val ≠ 0 ∧ ∀ act : ℕ → Bool,
    GoalMet (some .any) G g g fun v => ∀ T, ∃ t, T ≤ t ∧ ∃ i, XS (runS G P b act A t) i = v.val + 1

variable {G : PortGraph (Fin n) D} {P : Proto}

/-- One round preserves exploration. If `WS G P b A`, i.e. the protocol `P` on the graph `G` explores
from the initial configuration `A` when the hole is `b` (at node `g` with `g.val + 1 = b`) against every
activation schedule, then the same holds after one round: `killS G P b A` when `c = true`, i.e. the
hole is active and destroys the agents at `b` before or after the step, and `stepS G P A` when
`c = false`, i.e. the hole is inactive. -/
theorem WS_round {b : ℕ} {A : Fin k → Option (Fin n × Option ℕ × ℕ)} (h : WS G P b A) (c : Bool) :
    WS G P b (if c = true then killS G P b A else stepS G P A) := by
  obtain ⟨g, h1, h2, h3⟩ := h
  refine ⟨g, h1, h2, fun act => ?_⟩
  obtain ⟨u, hu, hv⟩ := h3 fun t => Nat.casesOn t c act
  refine ⟨u, hu, fun v hr T => ?_⟩
  obtain ⟨t, ht, i, hi⟩ := hv v hr (T + 1)
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [runS_shift] at hi
  exact ⟨t, by omega, i, hi⟩

/-- **The game of a protocol on a path.** -/
noncomputable def pathGame (k : ℕ) (hG : PathLike G) (P : Proto) : Game k n :=
  gameOf k hG P (WS G P)
    (fun b A h => by simpa using WS_round h false)
    (fun b A h => by
      have := WS_round h true
      simp only [ite_true] at this
      exact this)
    (fun b A h => by
      obtain ⟨g, h1, h2, -⟩ := h
      have := g.isLt
      omega)
    fun b A h => by
      obtain ⟨g, h1, h2, h3⟩ := h
      obtain ⟨u, hu, hv⟩ := h3 fun _ => false
      have hu' : u.val ≠ g.val := fun e => hu (Fin.ext e)
      have un := u.isLt
      have vis : ∀ v : Fin n, Reach G g u v → ∃ t a, XS ((stepS G P)^[t] A) a = v.val + 1 := by
        intro v hr
        obtain ⟨t, -, i, hi⟩ := hv v hr 0
        rw [runS_idle] at hi
        exact ⟨t, i, hi⟩
      rcases Nat.lt_or_gt_of_ne hu' with h4 | h4
      · left
        intro v h5 h6
        have := g.isLt
        obtain ⟨t, a, ha⟩ := vis ⟨v - 1, by omega⟩ (reach_side hG (.inl ⟨h4, by
          show v - 1 < g.val
          omega⟩))
        exact ⟨t, a, by rw [ha]; show v - 1 + 1 = v; omega⟩
      · right
        refine ⟨by omega, fun v h5 h6 => ?_⟩
        obtain ⟨t, a, ha⟩ := vis ⟨v - 1, by omega⟩ (reach_side hG (.inr ⟨h4, by
          show g.val < v - 1
          omega⟩))
        exact ⟨t, a, by rw [ha]; show v - 1 + 1 = v; omega⟩

/-- A protocol that explores with the hole `g` wins the game with the hole `g`. -/
theorem win_of_solves {g h : Fin n} (hg : g.val ≠ 0) (c0 : Config n k)
    (hc : ∀ i, c0.carry i = 0)
    (S : ∀ ha, GoalMet (some .any) G g h (VisitedIO ((envS k G P g ha).run c0) ∅)) :
    WS G P (g.val + 1) (absS c0) := by
  refine ⟨g, rfl, hg, fun act => ?_⟩
  obtain ⟨u, hu, hv⟩ := S ⟨act, fun _ => false⟩
  refine ⟨u, hu, fun v hr T => ?_⟩
  obtain ⟨t, ht, i, -, hal, hpos⟩ := hv v hr T
  refine ⟨t, ht, i, ?_⟩
  rw [← (abs_run g ⟨act, fun _ => false⟩ c0 hc t).1]
  rw [XS_some (l := (v, _, _)) (by unfold absS; rw [hal, hpos]; rfl)]

end Bridge

/-! ## Part 3: the path and the row -/

open MobilityMatters.Survey.Dispersion.PathInstance (pathPG pnbr pdeg path_adj_iff)

/-- **Three agents fail on every path with at least nine nodes** ([Bhattacharya2025Perpetual] Thm 27
p. 24): for every size `m + 2 ≥ 9` and every protocol, at most three agents that start at an end of
the path fail for some position of the hole.  The size is fixed before the protocol. -/
theorem three_agents_fail (m k : ℕ) (hm : 9 ≤ m + 2) (hk : k ≤ 3) (P : Proto) :
    ∃ g, ∃ hg : g ≠ 0, ¬ SolvesW axes_tree_any P (pathInst m k g hg) := by
  by_contra hcon
  push Not at hcon
  let c0 : Config (m + 2) k := initConfig .none .none P 0 fun _ => 0
  refine Game.no_win (Γ := pathGame k (path_pathLike m) P) (A := absS c0) hk (fun a => ?_)
    fun j h1 h2 => ?_
  · show XS (absS c0) a ≤ 1
    rw [XS_some (l := (0, none, P.init a.val)) rfl]
    exact le_rfl
  · obtain ⟨g, hgj⟩ : ∃ g : Fin (m + 2), g.val + 1 = j := ⟨⟨j - 1, by omega⟩, by
      show j - 1 + 1 = j
      omega⟩
    have hg0 : g.val ≠ 0 := by omega
    have hg : g ≠ 0 := fun h => hg0 (by rw [h]; rfl)
    subst hgj
    refine win_of_solves (G := pathPG m) (h := 0) hg0 c0 (fun _ => rfl) fun ha => ?_
    exact hcon g hg ha ∅ advIdle (by simp)

/-- **The survey's row** ([Bhattacharya2025Perpetual] Thm 6 p. 6, Thm 27 p. 24): three agents do not
solve perpetual exploration of some component on all trees with at least nine nodes. -/
theorem tree_any_lb :
    Claims.gray_hole_exploration.obligation_lb_Bhattacharya2025Perpetual_tree_any_0_at_model := by
  rintro ⟨alg, ha, -, -, -, ⟨w, -, -⟩, hall⟩
  have hk : (alg : GHAlgo).k ≤ 3 := ha w
  obtain ⟨g, hg, hno⟩ := three_agents_fail 7 (alg : GHAlgo).k (by omega) hk (alg : GHAlgo).P
  have hfit : Fits axes_tree_any (pathInst 7 (alg : GHAlgo).k g hg) :=
    ⟨path_tree 7, fun _ => rfl, fun _ _ => rfl⟩
  refine hno (solves_iff.1 (hall ⟨_, hfit⟩ (admits_iff.2 ⟨rfl, ?_, ?_⟩) (le_refl 9)))
  · intro h
    exact absurd h (by decide)
  · intro h
    exact absurd h (by decide)

end MobilityMatters.Survey.GrayHoleExploration.Rows.TreeAnyLower
