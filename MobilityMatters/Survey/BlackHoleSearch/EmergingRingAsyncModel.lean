module

public import MobilityMatters.Assemble.BlackHoleEmergingAsync
public import MobilityMatters.Formalization.Claims.BlackHoleSearch.EmergingRingAsync

@[expose] public section

/-!
# Eventually-emerging black hole, asynchronous agents, oriented ring: the model and its two rows

Hub task #6904 (Step-1 contract approved by the coordinator on 24 Dec 2026).  This file holds the
hand-written leaf model of the variant `black-hole-search/emerging-ring-async` and the proofs of
its two rows.

## Source

[Bonnet2026Searching]: the model, section 2, pp. 18:3-18:5; Table 1, p. 18:3; Theorem 1, p. 18:7;
Algorithm A5 and Theorem 7, section 4.1, p. 18:14.

| source | Lean name | status |
|---|---|---|
| the model, pp. 18:3-18:5 | `Models.model_emerging_ring_async` | DEFINED |
| the survey's assumptions of the variant | `Models.model_emerging_ring_async_assumptions` | PROVED |
| implicit termination, the two conditions of p. 18:5 | `SolvesA`, `CleanFrom`; `solvesA_iff_printed` | DEFINED; PROVED equal to the printed conditions `Printed` |
| time with implicit termination, p. 18:5 | `CostA`, `Models.time_emerging_ring_async` | DEFINED |
| Algorithm A5, p. 18:14 (our program, D5) | `a5`, `a5Algo` | DEFINED |
| Theorem 7, p. 18:14: `n` agents, at most `2n` rounds, for `n ≥ 3` | `theorem7_two_n` (`a5_solves`, `a5_cost`) | PROVED |
| Theorem 7 for `n = 2` | none (D4) | NOT FORMALISED |
| "asymptotically optimal in `O(n)`", p. 18:14 (no lower bound is stated there) | none | NOT STATED |
| row `obligation_Bonnet2026Searching_emerging_ring_async_0` | `result_emerging_ring_async` | PROVED |
| row `obligation_lb_Bonnet2026Searching_emerging_ring_async_0`: at least 3 agents | `lb_emerging_ring_async` | PROVED (the survey's derivation, see below) |
| at most two agents fail on every graph with at least three nodes | `two_fail`, `two_fail_ring` | PROVED (not in the source) |
| sanity: an admitted instance of every size `n ≥ 3` | `oringInst_admitted` | PROVED |
| sanity: an algorithm that solves an admitted instance | `lb_emerging_ring_async_met` | PROVED |
| sanity: a failing algorithm | `silent_fails_model` | PROVED |
| why the readouts of `assembleEA` are not used | `engine_moving_fails`, `engine_cost_zero` | PROVED |

**The lower row is the survey's derivation; the paper states Theorem 1 for synchronous agents**
(two synchronized agents, even with a safe home base, whiteboards and the knowledge of `n`, and
with implicit termination).  Table 1 lists it only under synchronous agents.  The proof here is a
direct one for asynchronous agents, under D1 and D3.  It does not use the synchronous theorem of
the library, which is about explicit termination.

**The `2n` bound** is an upper bound on the time.  That some execution needs `2n` rounds is not
claimed.

## The model

* **Reused** from `Assemble/BlackHoleEmergingAsync.lean` (hub task #341): views, events, the
  appearance (`earun`), the admissible appearances (`Admissible`: the home base is safe in the
  first asynchronous round, p. 18:4), and asynchronous rounds (`roundEnd`, `roundsAfter`).
* **Instances**: rings of `n ≥ 3` nodes with a home base, admitted when every port `0` leads
  clockwise and the coding is a weak sense of direction (consistent orientation, p. 18:3).
* **Algorithms** (`ESodAlgo`): distinct identifiers, unbounded memory, told `n`; the measure
  `agents` is the algorithm's team.
* **Suspicion**: a path read from the node where the agent last looked (`anchor`, `LeadsA`).
* **Time**: the least `m` such that in every fair execution, from some instant at most `m`
  asynchronous rounds after the appearance, every agent that is still alive suspects the black
  hole or suspects nothing, for as long as it lives, and some survivor suspects it.  When no `m`
  exists `timeBounded` fails and `time` is `0`.
* `colours` and `bits` are `0`: the source has no lights and does not measure memory.  They carry
  no claim.

## Why not `assembleEA`

* It reads a suspicion from the agent's present node.  An arrival changes the node and not the
  state, so an agent that always moves never keeps a suspicion (`engine_moving_fails`), and A5
  always moves.  The source sets the suspicion when the agent computes and then treats it as a
  node (p. 18:4).
* Its cost speaks only of agents that never die, so the wrong suspicions of an agent that dies
  later cost nothing (`engine_cost_zero`).  The source counts the rounds "until all the agents
  suspecting a black hole suspect the correct location" (p. 18:5).

## Deviations

* D1: reading the states, computing and leaving are one event.  This is a weaker scheduler than
  the source's for the upper row.
* D2': the suspicion is read from the node of the last look.
* D3: no pebbles and no whiteboards.  Theorem 1 also covers whiteboards; the lower row does not.
* D4: `n ≥ 3`; the source has `n ≥ 2`.
* D5: our program for A5 reads `n`.  Table 1 lists A5 without knowledge of `n`, and the paper
  gives no pseudo-code for it.  Identifiers are `0, …, n - 1`, and `u_0` is the home base.
  Agent `0` therefore starts on its own node `u_0`; it leaves it in the first round and does not
  enter it again.
* D6: the team grows with the ring, so there is one algorithm for each size, as in the row.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingRingAsyncModel

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Assemble.BlackHoleEmergingAsync

variable {V : Type*} {S : Type*} {D k : ℕ}

/-- The node at which the agent last looked (the home base before its first look). -/
def anchor (σ : ℕ → Fin k × Bool) (ρ : ℕ → EConfig V S D k) (h : V) : ℕ → Fin k → V
  | 0 => fun _ => h
  | t + 1 => fun i =>
      if σ t = (i, true) ∧ (ρ t).status i = .here then (ρ t).pos i else anchor σ ρ h t i

/-- At `t`, the agent `i` suspects `u`: the path is read from the node of its last look. -/
def LeadsA (N : Net V D) (P : EProtocol S D) (σ : ℕ → Fin k × Bool) (ρ : ℕ → EConfig V S D k)
    (h : V) (t : ℕ) (i : Fin k) (u : V) : Prop :=
  ∃ out, P.suspect ((ρ t).state i) = some out ∧ follow N (anchor σ ρ h t i) out = some u

/-- From `T` on every agent, as long as it is alive, suspects `u`, or as long as it is alive
suspects nothing; and some survivor suspects `u`. -/
def CleanFrom (N : Net V D) (P : EProtocol S D) (σ : ℕ → Fin k × Bool)
    (ρ : ℕ → EConfig V S D k) (h u : V) (T : ℕ) : Prop :=
  (∀ i, (∀ t, T ≤ t → (ρ t).status i ≠ .dead → LeadsA N P σ ρ h t i u) ∨
      (∀ t, T ≤ t → (ρ t).status i ≠ .dead → P.suspect ((ρ t).state i) = none)) ∧
    ∃ i, Survivor ρ i ∧ ∀ t, T ≤ t → LeadsA N P σ ρ h t i u

/-- The protocol `P` with `k` agents **solves** the instance under implicit termination (p. 18:5):
in every fair execution with an admissible appearance some `T` satisfies `CleanFrom`. -/
def SolvesA [DecidableEq V] (G : PortGraph V D) (h : V) (P : EProtocol S D) (k : ℕ) : Prop :=
  0 < k ∧ ∀ σ : ℕ → Fin k × Bool, Fair σ → ∀ u t₀, Admissible (net G) h P σ u t₀ →
    ∃ T, CleanFrom (net G) P σ (earun (net G) u t₀ h P σ) h u T

/-! ### Engine finding 2: wrong suspicions of doomed agents cost nothing -/

/-- With the readouts of `assembleEA`, if one survivor always suspects `u` and every other agent
dies at some time, the suspicions count as stable from instant `0`, whatever the others suspect. -/
theorem engine_cost_zero (N : Net V D) (P : EProtocol S D) (ρ : ℕ → EConfig V S D k) (u : V)
    (j : Fin k) (hj : Survivor ρ j) (hl : ∀ t, Leads N P ρ t j u)
    (hd : ∀ i, i ≠ j → ¬ Survivor ρ i) : StableFrom N P ρ u 0 := by
  refine ⟨fun i hi => Or.inl fun t _ => ?_, j, hj, fun t _ => hl t⟩
  by_cases h : i = j
  · subst h; exact hl t
  · exact absurd hi (hd i h)

/-! ### Engine finding 1: an agent that always moves never keeps a suspicion -/

/-- The appearance step changes nothing but statuses, and only to `dead`. -/
theorem killAt_same [DecidableEq V] (ap : Option (V × ℕ)) (t : ℕ) (c : EConfig V S D k)
    (i : Fin k) : (killAt ap t c).pos = c.pos ∧ (killAt ap t c).state = c.state ∧
      (killAt ap t c).entry = c.entry ∧
      ((killAt ap t c).status i = .dead ∨ (killAt ap t c).status i = c.status i) := by
  rcases ap with _ | ⟨u, t₀⟩
  · exact ⟨rfl, rfl, rfl, Or.inr rfl⟩
  · by_cases h : t = t₀
    · have e : killAt (some (u, t₀)) t c = kill u c := by simp [killAt, h]
      rw [e]
      refine ⟨rfl, rfl, rfl, ?_⟩
      show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [killAt_ne h]; exact ⟨rfl, rfl, rfl, Or.inr rfl⟩

/-- On an oriented ring, a team that never waits does not solve the engine's `EASolves`. -/
theorem engine_moving_fails (n : ℕ) (hn : 3 ≤ n) (h : ZMod n) (P : EProtocol S 2) (k : ℕ)
    (hP : ∀ s v, ∃ p, (P.act s v).2 = .go p) :
    ¬ EASolves (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0)) h P k := by
  rintro ⟨hk, hall⟩
  have hσ := rrSched_fair hk
  set σ := rrSched k hk
  set N := net (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0)) with hN
  obtain ⟨T, -, i, hs, hl⟩ := hall σ hσ h (roundEnd (nrun N h P σ) σ 0) (Or.inr le_rfl)
  set t₀ := roundEnd (nrun N h P σ) σ 0
  set ρ := earun N h t₀ h P σ with hρ
  have hstep : ∀ t, ρ (t + 1) = killAt (some (h, t₀)) (t + 1)
      (estep N (active (some (h, t₀)) (t + 1)) P (ρ t) (σ t)) := fun t => rfl
  -- no arrival of `i` after `T`
  have harr : ∀ t, T ≤ t → σ t = (i, true) → ∀ p, (ρ t).status i ≠ .transit p := by
    intro t ht hst p hp
    obtain ⟨o1, a1, b1⟩ := hl t ht
    obtain ⟨o2, a2, b2⟩ := hl (t + 1) (by omega)
    obtain ⟨kp, ks, -, kd⟩ := killAt_same (some (h, t₀)) (t + 1)
      (estep N (active (some (h, t₀)) (t + 1)) P (ρ t) (σ t)) i
    have hnd := hs (t + 1)
    rw [hstep, ks] at a2
    rw [hstep, kp] at b2
    rw [hstep] at hnd
    simp only [estep, hst, hp, ↓reduceIte, earrive] at a2 b2 kd
    simp only [estep, hst, hp, ↓reduceIte, earrive] at hnd
    split at kd
    · rename_i hb
      simp only [Function.update_self, or_self] at kd
      simp only [hb, ↓reduceIte] at hnd
      exact hnd kd
    · rename_i hb
      simp only [hb, ↓reduceIte, Function.update_self] at a2 b2
      rw [a1] at a2
      cases a2
      rw [oring_follow] at b1 b2
      have e := (Option.some.inj b1).trans (Option.some.inj b2).symm
      have e' : (ρ t).pos i = N.nbr ((ρ t).pos i) p := add_right_cancel e
      have : Fact (1 < n) := ⟨by omega⟩
      obtain ⟨pv, hpv⟩ := p
      rcases (by omega : pv = 0 ∨ pv = 1) with rfl | rfl <;>
        simp [hN, net, Papers.BlackHoleRingTwoAgents.ringL] at e'
      exact one_ne_zero (sub_eq_self.1 e'.symm)
  obtain ⟨t1, h1, e1⟩ := hσ i T
  have hhere : (ρ t1).status i = .here := by
    cases hq : (ρ t1).status i with
    | here => rfl
    | transit p => exact absurd hq (harr t1 h1 e1 p)
    | dead => exact absurd hq (hs t1)
  obtain ⟨p, hp⟩ := hP ((ρ t1).state i) (eview N (ρ t1) i)
  have htr : ∀ d, (ρ (t1 + 1 + d)).status i = .transit p := by
    intro d
    induction d with
    | zero =>
      obtain ⟨-, -, -, kd⟩ := killAt_same (some (h, t₀)) (t1 + 1)
        (estep N (active (some (h, t₀)) (t1 + 1)) P (ρ t1) (σ t1)) i
      have hnd := hs (t1 + 1)
      rw [hstep] at hnd
      have := kd.resolve_left hnd
      show (ρ (t1 + 1)).status i = _
      rw [hstep, this]
      have hdeg : p.val < N.degree ((ρ t1).pos i) := p.isLt
      simp [estep, e1, hhere, eact, hp, eafter, hdeg]
    | succ d ih =>
      obtain ⟨-, -, -, kd⟩ := killAt_same (some (h, t₀)) (t1 + 1 + d + 1)
        (estep N (active (some (h, t₀)) (t1 + 1 + d + 1)) P (ρ (t1 + 1 + d)) (σ (t1 + 1 + d))) i
      have hnd := hs (t1 + 1 + d + 1)
      rw [hstep] at hnd
      have := kd.resolve_left hnd
      show (ρ (t1 + 1 + d + 1)).status i = _
      rw [hstep, this]
      have hne : σ (t1 + 1 + d) ≠ (i, true) := fun he => harr _ (by omega) he p ih
      generalize hE : σ (t1 + 1 + d) = e at hne
      obtain ⟨j, b⟩ := e
      cases b with
      | false => simpa [estep] using ih
      | true =>
        have hij : i ≠ j := fun q => hne (by rw [q])
        simp only [estep, ↓reduceIte]
        split
        · simpa [eact, Function.update_of_ne hij] using ih
        · unfold earrive; split <;> simpa [Function.update_of_ne hij] using ih
        · exact ih
  obtain ⟨t2, h2, e2⟩ := hσ i (t1 + 1)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  exact harr _ (by omega) e2 p (htr d)

/-! ### The lower bound -/

/-- Agent `i` has the same data in two configurations. -/
def Same (c c' : EConfig V S D k) (i : Fin k) : Prop :=
  c.pos i = c'.pos i ∧ c.status i = c'.status i ∧ c.entry i = c'.entry i ∧ c.state i = c'.state i

/-- One instant with a black hole and without one, for an agent with the same data and, at a
node, the same mates: it dies, or it has the same data again. -/
theorem estep_same [DecidableEq V] (N : Net V D) (bh : Option V) (P : EProtocol S D)
    (c c' : EConfig V S D k) (e : Fin k × Bool) (i : Fin k) (hs : Same c c' i)
    (hm : c.status i = .here → mates c i = mates c' i) :
    (estep N bh P c e).status i = .dead ∨ Same (estep N bh P c e) (estep N none P c' e) i := by
  obtain ⟨j, b⟩ := e
  obtain ⟨h1, h2, h3, h4⟩ := hs
  cases b with
  | false => exact Or.inr (by simpa [estep] using ⟨h1, h2, h3, h4⟩)
  | true =>
    by_cases hij : i = j
    · subst hij
      cases hq : c.status i with
      | here =>
        right
        have hv : eview N c i = eview N c' i := by simp only [eview, h1, h3, hm hq]
        have hq' := h2 ▸ hq
        simp [Same, estep, hq, hq', eact, hv, h1, h3, h4]
      | transit p =>
        have hq' := h2 ▸ hq
        simp only [Same, estep, hq, hq', ↓reduceIte, earrive, h1]
        by_cases hb : bh = some (N.nbr (c'.pos i) p)
        · left; simp [hb]
        · right; simp [hb, h4]
      | dead => left; simp [estep, hq]
    · right
      have key : ∀ (bh : Option V) (c : EConfig V S D k),
          Same (estep N bh P c (j, true)) c i := by
        intro bh c
        simp only [estep, ↓reduceIte]
        split
        · simp [Same, eact, Function.update_of_ne hij]
        · unfold earrive; split <;> simp [Same, Function.update_of_ne hij]
        · exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨a1, a2, a3, a4⟩ := key bh c
      obtain ⟨b1, b2, b3, b4⟩ := key none c'
      exact ⟨by rw [a1, b1, h1], by rw [a2, b2, h2], by rw [a3, b3, h3], by rw [a4, b4, h4]⟩

/-- An agent that is alone at its node sees nobody. -/
theorem mates_nil [DecidableEq V] (c : EConfig V S D k) (i : Fin k)
    (h : ∀ j, j ≠ i → ¬ (c.pos j = c.pos i ∧ c.status j = .here)) : mates c i = [] := by
  unfold mates
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro j _ hj
  have := of_decide_eq_true hj
  exact h j this.1 this.2

/-- **At most two agents fail** on every graph with at least three nodes. -/
theorem two_fail [DecidableEq V] [Fintype V] (hV : 3 ≤ Fintype.card V) (G : PortGraph V D)
    (h : V) (P : EProtocol S D) (k : ℕ) (hk2 : k ≤ 2) : ¬ SolvesA G h P k := by
  classical
  rintro ⟨hk, hall⟩
  have hσ := rrSched_fair hk
  set σ := rrSched k hk
  set N := net G
  set η := nrun N h P σ with hη
  set R := roundEnd η σ 0 with hR
  by_cases hA : ∃ t, R ≤ t ∧ ∃ u, ∀ i, (η t).pos i = u ∧ (η t).status i = .here
  · obtain ⟨t, ht, u, hu⟩ := hA
    obtain ⟨T, -, i, hs, -⟩ := hall σ hσ u t (Or.inr ht)
    apply hs t
    cases t with
    | zero =>
      rw [earun_appear_zero]
      exact kill_here (hu i).1 (hu i).2
    | succ t =>
      rw [earun_appear_succ, earun_before N u (t + 1) h P σ t (by omega)]
      have hu' := hu i
      have e : η (t + 1) = estep N none P (η t) (σ t) := rfl
      rw [e] at hu'
      rcases estep_same N (some u) P (η t) (η t) (σ t) i ⟨rfl, rfl, rfl, rfl⟩ (fun _ => rfl)
        with hd | ⟨a, b, -, -⟩
      · show (if _ then _ else _) = _
        split
        · rfl
        · exact hd
      · exact kill_here (a.trans hu'.1) (b.trans hu'.2)
  · -- the agents never meet after `R`: each follows a run of its own
    let L : Fin k → V := fun i =>
      if q : ∃ v, ∃ T, ∀ t, T ≤ t → LeadsA N P σ η h t i v then q.choose else h
    obtain ⟨u, hu⟩ : ∃ u, u ∉ Finset.univ.image L := by
      by_contra hc
      push Not at hc
      have h1 : (Finset.univ : Finset V) ⊆ Finset.univ.image L := fun x _ => hc x
      have h2 := Finset.card_le_card h1
      have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := L)
      simp only [Finset.card_univ, Fintype.card_fin] at h2 h3
      omega
    obtain ⟨T, -, i, hs, hl⟩ := hall σ hσ u R (Or.inr le_rfl)
    set ρ := earun N u R h P σ with hρ
    have hsim : ∀ t j, (ρ t).status j = .dead ∨
        (Same (ρ t) (η t) j ∧ anchor σ ρ h t j = anchor σ η h t j) := by
      intro t
      induction t with
      | zero =>
        intro j
        obtain ⟨a, b, c, d⟩ := killAt_same (some (u, R)) 0 (einit P h : EConfig V S D k) j
        rcases d with d | d
        · exact Or.inl d
        · exact Or.inr ⟨⟨congrFun a j, d, congrFun c j, congrFun b j⟩, rfl⟩
      | succ t ih =>
        intro j
        obtain ⟨a, b, c, d⟩ := killAt_same (some (u, R)) (t + 1)
          (estep N (active (some (u, R)) (t + 1)) P (ρ t) (σ t)) j
        rcases d with d | d
        · exact Or.inl d
        rcases ih j with hd | ⟨hsj, han⟩
        · left
          have : (estep N (active (some (u, R)) (t + 1)) P (ρ t) (σ t)).status j = .dead := by
            generalize σ t = e
            obtain ⟨j', bb⟩ := e
            cases bb with
            | false => simpa [estep] using hd
            | true =>
              by_cases hij : j = j'
              · subst hij; simp [estep, hd]
              · simp only [estep, ↓reduceIte]
                split
                · simpa [eact, Function.update_of_ne hij] using hd
                · unfold earrive; split <;> simpa [Function.update_of_ne hij] using hd
                · exact hd
          exact d.trans this
        have hm : (ρ t).status j = .here → mates (ρ t) j = mates (η t) j := by
          intro hh
          by_cases htR : t < R
          · rw [hρ, earun_before N u R h P σ t htR]
          · have hn : ∀ j', j' ≠ j →
                ¬ ((η t).pos j' = (η t).pos j ∧ (η t).status j' = .here) := by
              rintro j' hne ⟨e1, e2⟩
              refine hA ⟨t, by omega, (η t).pos j, fun x => ?_⟩
              have hx : x = j ∨ x = j' := by
                have := x.isLt; have := j.isLt; have := j'.isLt
                have : j'.val ≠ j.val := fun q => hne (Fin.ext q)
                rcases (by omega : x.val = j.val ∨ x.val = j'.val) with q | q
                · exact Or.inl (Fin.ext q)
                · exact Or.inr (Fin.ext q)
              rcases hx with rfl | rfl
              · exact ⟨rfl, hsj.2.1 ▸ hh⟩
              · exact ⟨e1, e2⟩
            rw [mates_nil (η t) j hn]
            apply mates_nil
            rintro j' hne ⟨e1, e2⟩
            rcases ih j' with q | ⟨q, -⟩
            · rw [q] at e2; cases e2
            · exact hn j' hne ⟨by rw [← q.1, ← hsj.1, e1], q.2.1 ▸ e2⟩
        rcases estep_same N (active (some (u, R)) (t + 1)) P (ρ t) (η t) (σ t) j hsj hm
          with q | ⟨q1, q2, q3, q4⟩
        · exact Or.inl (d.trans q)
        · refine Or.inr ⟨⟨(congrFun a j).trans q1, d.trans q2, (congrFun c j).trans q3,
            (congrFun b j).trans q4⟩, ?_⟩
          simp only [anchor, hsj.1, hsj.2.1, han]
    have hlim : ∀ t, T ≤ t → LeadsA N P σ η h t i u := by
      intro t ht
      obtain ⟨out, o1, o2⟩ := hl t ht
      obtain ⟨q, qa⟩ := (hsim t i).resolve_left (hs t)
      exact ⟨out, q.2.2.2 ▸ o1, qa ▸ o2⟩
    apply hu
    refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
    have q : ∃ v, ∃ T, ∀ t, T ≤ t → LeadsA N P σ η h t i v := ⟨u, T, hlim⟩
    have hL : L i = q.choose := dite_eq_left q
    rw [hL]
    obtain ⟨T', hT'⟩ := q.choose_spec
    obtain ⟨o1, a1, b1⟩ := hT' (max T T') (le_max_right _ _)
    obtain ⟨o2, a2, b2⟩ := hlim (max T T') (le_max_left _ _)
    rw [a1] at a2
    cases a2
    exact Option.some.inj (b1.symm.trans b2)

/-! ### Runs: general facts -/

section Runs

variable [DecidableEq V] {N : Net V D} {P : EProtocol S D}

/-- An event of another agent, or an event that activates nobody, leaves the data of `i`. -/
theorem estep_other (bh : Option V) (c : EConfig V S D k) (e : Fin k × Bool) (i : Fin k)
    (he : e ≠ (i, true)) : Same (estep N bh P c e) c i := by
  obtain ⟨j, b⟩ := e
  cases b with
  | false => exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    have hij : i ≠ j := fun q => he (by rw [q])
    simp only [estep, ↓reduceIte]
    split
    · simp [Same, eact, Function.update_of_ne hij]
    · unfold earrive; split <;> simp [Same, Function.update_of_ne hij]
    · exact ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq V] in
/-- An active black hole at `s` comes from an appearance not later than `s`. -/
theorem active_some {ap : Option (V × ℕ)} {s : ℕ} {u : V} (h : active ap s = some u) :
    ∃ t₀, ap = some (u, t₀) ∧ t₀ ≤ s := by
  rcases ap with _ | ⟨v, t₀⟩
  · cases h
  · by_cases ht : t₀ ≤ s
    · simp only [active, ht, ↓reduceIte, Option.some.injEq] at h
      exact ⟨t₀, by rw [h], ht⟩
    · simp [active, ht] at h

/-- The appearance step destroys only agents at the node of the appearance. -/
theorem killAt_cases (ap : Option (V × ℕ)) (s : ℕ) (c : EConfig V S D k) (i : Fin k) :
    ((killAt ap s c).status i = .dead ∧ ∃ u, ap = some (u, s) ∧ c.pos i = u ∧
      c.status i = .here) ∨ (killAt ap s c).status i = c.status i := by
  rcases ap with _ | ⟨u, t₀⟩
  · exact Or.inr rfl
  · by_cases h : s = t₀
    · subst h
      have e : killAt (some (u, s)) s c = kill u c := by simp [killAt]
      rw [e]
      by_cases hc : c.pos i = u ∧ c.status i = .here
      · exact Or.inl ⟨kill_here hc.1 hc.2, u, rfl, hc.1, hc.2⟩
      · right
        show (if _ then _ else _) = _
        rw [ite_eq_right hc]
    · rw [killAt_ne h]; exact Or.inr rfl

/-- An agent dead at `t` is dead at `t + 1`. -/
theorem xrun_dead_succ (ap : Option (V × ℕ)) (h : V) (σ : ℕ → Fin k × Bool) (i : Fin k)
    (t : ℕ) (hd : (xrun N ap h P σ t).status i = .dead) :
    (xrun N ap h P σ (t + 1)).status i = .dead := by
  have h1 : (estep N (active ap (t + 1)) P (xrun N ap h P σ t) (σ t)).status i = .dead := by
    by_cases he : σ t = (i, true)
    · simp [estep, he, hd]
    · rw [(estep_other _ _ _ i he).2.1, hd]
  rw [xrun_succ]
  rcases killAt_cases ap (t + 1) (estep N (active ap (t + 1)) P (xrun N ap h P σ t) (σ t)) i
    with q | q
  · exact q.1
  · rw [q, h1]

/-- A destroyed agent stays destroyed. -/
theorem xrun_dead (ap : Option (V × ℕ)) (h : V) (σ : ℕ → Fin k × Bool) (i : Fin k) {s t : ℕ}
    (hst : s ≤ t) (hd : (xrun N ap h P σ s).status i = .dead) :
    (xrun N ap h P σ t).status i = .dead := by
  induction t, hst using Nat.le_induction with
  | base => exact hd
  | succ t _ ih => exact xrun_dead_succ ap h σ i t ih

/-- An agent that is not activated in `[s, t)` keeps its status, or is destroyed. -/
theorem xrun_stay (ap : Option (V × ℕ)) (h : V) (σ : ℕ → Fin k × Bool) (i : Fin k) {s t : ℕ}
    (hst : s ≤ t) (hn : ∀ r, s ≤ r → r < t → σ r ≠ (i, true)) :
    (xrun N ap h P σ t).status i = .dead ∨
      (xrun N ap h P σ t).status i = (xrun N ap h P σ s).status i := by
  induction t, hst using Nat.le_induction with
  | base => exact Or.inr rfl
  | succ t hst ih =>
    rcases ih (fun r h1 h2 => hn r h1 (by omega)) with q | q
    · exact Or.inl (xrun_dead_succ ap h σ i t q)
    · rw [xrun_succ]
      rcases killAt_cases ap (t + 1)
        (estep N (active ap (t + 1)) P (xrun N ap h P σ t) (σ t)) i with r | r
      · exact Or.inl r.1
      · right
        rw [r, (estep_other _ _ _ i (hn t hst (by omega))).2.1, q]

/-- An agent that is never destroyed is at a node again and again. -/
theorem xrun_here (ap : Option (V × ℕ)) (h : V) {σ : ℕ → Fin k × Bool} (hσ : Fair σ)
    (i : Fin k) (hs : Survivor (xrun N ap h P σ) i) (a : ℕ) :
    ∃ s, a ≤ s ∧ (xrun N ap h P σ s).status i = .here := by
  obtain ⟨t, hat, ht⟩ := hσ i a
  cases hq : (xrun N ap h P σ t).status i with
  | here => exact ⟨t, hat, hq⟩
  | dead => exact absurd hq (hs t)
  | transit p =>
    refine ⟨t + 1, by omega, ?_⟩
    have hnd := hs (t + 1)
    rw [xrun_succ] at hnd ⊢
    rcases killAt_cases ap (t + 1)
      (estep N (active ap (t + 1)) P (xrun N ap h P σ t) (σ t)) i with r | r
    · exact absurd r.1 hnd
    · rw [r] at hnd ⊢
      simp only [estep, ht, hq, ↓reduceIte, earrive] at hnd ⊢
      split at hnd
      · simp at hnd
      · rename_i hb; simp [hb]

/-- For a fair schedule every agent completes a cycle by some instant, and by every later one. -/
theorem exists_cycle (ap : Option (V × ℕ)) (h : V) {σ : ℕ → Fin k × Bool} (hσ : Fair σ)
    (a : ℕ) (i : Fin k) : ∃ b, ∀ b', b ≤ b' → CycleIn (xrun N ap h P σ) σ a b' i := by
  classical
  by_cases hd : ∃ s, (xrun N ap h P σ s).status i = .dead
  · obtain ⟨s, hs⟩ := hd
    exact ⟨s, fun b' hb => Or.inl (xrun_dead ap h σ i hb hs)⟩
  · push Not at hd
    obtain ⟨s, has, hs⟩ := xrun_here (N := N) (P := P) ap h hσ i hd a
    have hex := hσ i s
    obtain ⟨hst, ht⟩ := Nat.find_spec hex
    have hmin := fun r => Nat.find_min (m := r) hex
    set t := Nat.find hex
    have hh : (xrun N ap h P σ t).status i = .here :=
      ((xrun_stay ap h σ i hst fun r h1 h2 e => hmin r h2 ⟨h1, e⟩).resolve_left (hd t)).trans hs
    obtain ⟨r, hr, hrh⟩ := xrun_here (N := N) (P := P) ap h hσ i hd (t + 1)
    refine ⟨r, fun b' hb => Or.inr ⟨t, r - 1, by omega, by omega, by omega, ht, hh, ?_⟩⟩
    rw [show r - 1 + 1 = r by omega, hrh]
    exact fun p q => by cases q

/-- For a fair schedule a round ends, and every agent has then completed a cycle. -/
theorem roundEnd_spec (ap : Option (V × ℕ)) (h : V) {σ : ℕ → Fin k × Bool} (hσ : Fair σ)
    (a : ℕ) : a < roundEnd (xrun N ap h P σ) σ a ∧
      ∀ i, CycleIn (xrun N ap h P σ) σ a (roundEnd (xrun N ap h P σ) σ a) i := by
  classical
  choose f hf using exists_cycle (N := N) (P := P) ap h hσ a
  have hex : ∃ b, a < b ∧ ∀ i, CycleIn (xrun N ap h P σ) σ a b i :=
    ⟨a + 1 + Finset.univ.sup f, by omega, fun i => hf i _
      (le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_add_left _ _))⟩
  unfold roundEnd
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

/-- Rounds do not go back in time. -/
theorem le_roundsAfter (ap : Option (V × ℕ)) (h : V) {σ : ℕ → Fin k × Bool} (hσ : Fair σ)
    (a m : ℕ) : a ≤ roundsAfter (xrun N ap h P σ) σ a m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (roundEnd_spec ap h hσ _).1.le

/-- After the appearance no agent is at the black hole. -/
theorem earun_clear (u : V) (t₀ : ℕ) (h : V) (σ : ℕ → Fin k × Bool) (i : Fin k) {t : ℕ}
    (ht : t₀ ≤ t) : (earun N u t₀ h P σ t).status i = .here →
      (earun N u t₀ h P σ t).pos i ≠ u := by
  induction t, ht using Nat.le_induction with
  | base => exact fun a b => earun_hole_clear N u t₀ h P σ i b a
  | succ t ht ih =>
    have e : earun N u t₀ h P σ (t + 1) = estep N (some u) P (earun N u t₀ h P σ t) (σ t) := by
      show killAt (some (u, t₀)) (t + 1) (estep N (active (some (u, t₀)) (t + 1)) P _ _) = _
      rw [killAt_ne (by omega)]
      have : active (some (u, t₀)) (t + 1) = some u := by
        simp [active, show t₀ ≤ t + 1 by omega]
      rw [this]; rfl
    rw [e]
    generalize earun N u t₀ h P σ t = c at ih
    by_cases he : σ t = (i, true)
    · rw [he]
      cases hq : c.status i with
      | here => intro _; simpa [estep, hq, eact] using ih hq
      | dead => intro a; simp [estep, hq] at a
      | transit p =>
        simp only [estep, hq, ↓reduceIte, earrive]
        split
        · intro a; simp at a
        · rename_i hb
          intro _ a
          simp only [Function.update_self] at a
          exact hb (by rw [a])
    · obtain ⟨a, b, -, -⟩ := estep_other (N := N) (P := P) (some u) c (σ t) i he
      rw [a, b]; exact ih

/-! ### Sanity: the two printed conditions of p. 18:5 -/

/-- The two conditions of p. 18:5 as printed: every surviving agent has a time after which it
suspects `u` forever or suspects nothing forever, and some surviving agent has a time after which
it suspects `u` forever. -/
def Printed (N : Net V D) (P : EProtocol S D) (σ : ℕ → Fin k × Bool)
    (ρ : ℕ → EConfig V S D k) (h u : V) : Prop :=
  (∀ i, Survivor ρ i → ∃ T, (∀ t, T < t → LeadsA N P σ ρ h t i u) ∨
      (∀ t, T < t → P.suspect ((ρ t).state i) = none)) ∧
    ∃ i, Survivor ρ i ∧ ∃ T, ∀ t, T < t → LeadsA N P σ ρ h t i u

/-- **Sanity.**  Some `T` satisfies `CleanFrom` exactly when the two printed conditions, which
speak of survivors only, hold. -/
theorem cleanFrom_iff_printed (ap : Option (V × ℕ)) (h u : V) (σ : ℕ → Fin k × Bool) :
    (∃ T, CleanFrom N P σ (xrun N ap h P σ) h u T) ↔ Printed N P σ (xrun N ap h P σ) h u := by
  classical
  constructor
  · rintro ⟨T, h1, i, hi, hl⟩
    refine ⟨fun j hj => ⟨T, ?_⟩, i, hi, T, fun t ht => hl t ht.le⟩
    rcases h1 j with q | q
    · exact Or.inl fun t ht => q t ht.le (hj t)
    · exact Or.inr fun t ht => q t ht.le (hj t)
  · rintro ⟨h1, i, hi, T, hl⟩
    have h2 : ∀ j, ∃ T, (∀ t, T < t → (xrun N ap h P σ t).status j ≠ .dead →
          LeadsA N P σ (xrun N ap h P σ) h t j u) ∨
        (∀ t, T < t → (xrun N ap h P σ t).status j ≠ .dead →
          P.suspect ((xrun N ap h P σ t).state j) = none) := by
      intro j
      by_cases hj : Survivor (xrun N ap h P σ) j
      · obtain ⟨T, q | q⟩ := h1 j hj
        · exact ⟨T, Or.inl fun t ht _ => q t ht⟩
        · exact ⟨T, Or.inr fun t ht _ => q t ht⟩
      · unfold Survivor at hj
        push Not at hj
        obtain ⟨s, hs⟩ := hj
        exact ⟨s, Or.inl fun t ht hn => absurd (xrun_dead ap h σ j ht.le hs) hn⟩
    choose f hf using h2
    refine ⟨T + 1 + Finset.univ.sup f, fun j => ?_, i, hi, fun t ht => hl t (by omega)⟩
    have hle : f j ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ j)
    rcases hf j with q | q
    · exact Or.inl fun t ht hn => q t (by omega) hn
    · exact Or.inr fun t ht hn => q t (by omega) hn

end Runs

/-- **Sanity.**  `SolvesA` is: a nonempty team, and the printed conditions of p. 18:5 in every
fair execution with an admissible appearance. -/
theorem solvesA_iff_printed [DecidableEq V] (G : PortGraph V D) (h : V) (P : EProtocol S D)
    (k : ℕ) : SolvesA G h P k ↔ 0 < k ∧ ∀ σ : ℕ → Fin k × Bool, Fair σ → ∀ u t₀,
      Admissible (net G) h P σ u t₀ → Printed (net G) P σ (earun (net G) u t₀ h P σ) h u :=
  and_congr_right fun _ => forall_congr' fun σ => imp_congr_right fun _ => forall_congr' fun u =>
    forall_congr' fun t₀ => imp_congr_right fun _ => cleanFrom_iff_printed (some (u, t₀)) h u σ

/-- A protocol that never suspects a node solves no instance. -/
theorem silent_failsA [DecidableEq V] (G : PortGraph V D) (h : V) (P : EProtocol S D) (k : ℕ)
    (hP : ∀ s, P.suspect s = none) : ¬ SolvesA G h P k := by
  rintro ⟨hk, hall⟩
  obtain ⟨T, -, i, -, hi⟩ := hall (rrSched k hk) (rrSched_fair hk) h
    (roundEnd (nrun (net G) h P (rrSched k hk)) (rrSched k hk) 0) (Or.inr le_rfl)
  obtain ⟨out, hout, -⟩ := hi T le_rfl
  rw [hP] at hout
  cases hout

/-! ### The cost -/

/-- `m` bounds the time: for every fair schedule and admissible appearance, `CleanFrom` holds
from an instant at most `m` asynchronous rounds after the appearance (p. 18:5). -/
def CostA [DecidableEq V] (G : PortGraph V D) (h : V) (P : EProtocol S D) (k m : ℕ) : Prop :=
  ∀ σ : ℕ → Fin k × Bool, Fair σ → ∀ u t₀, Admissible (net G) h P σ u t₀ →
    ∃ T, T ≤ roundsAfter (earun (net G) u t₀ h P σ) σ t₀ m ∧
      CleanFrom (net G) P σ (earun (net G) u t₀ h P σ) h u T

/-! ## Algorithm A5 -/

/-- The clockwise distance from `u_i` after the move the agent decided on at distance `z`
(`d = 0`: no move yet, `d = 1`: clockwise, `d = 2`: counterclockwise). -/
def cur (z d : ℕ) : ℕ := if d = 1 then z + 1 else if d = 2 then z - 1 else z

/-- The next direction at distance `c` after a move in direction `d`: go on until the
neighbour is `u_i`, then turn. -/
def nd (n c d : ℕ) : ℕ := if d = 2 ∧ 1 < c then 2 else if c < n - 1 then 1 else 2

/-- The initial clockwise distance of the home base `u_0` from `u_i`. -/
def z0 (n i : ℕ) : ℕ := if i = 0 then 0 else n - i

/-- **Algorithm A5** (p. 18:14) as a program for agents that know `n`: agent `i` tours the ring
back and forth, does not enter `u_i`, and always suspects `u_i`.  The state codes the distance
from `u_i` at the last look and the last direction; the program does not read its view. -/
def a5 (n D : ℕ) : EProtocol ℕ D where
  init i := Nat.pair (z0 n i) 0
  act s _ :=
    (Nat.pair (cur s.unpair.1 s.unpair.2) (nd n (cur s.unpair.1 s.unpair.2) s.unpair.2),
      if h : (if nd n (cur s.unpair.1 s.unpair.2) s.unpair.2 = 1 then 0 else 1) < D then
        .go ⟨_, h⟩ else .wait)
  suspect s := if h : 1 < D then some (List.replicate s.unpair.1 ⟨1, h⟩) else none

/-- The port of a direction on the oriented ring. -/
def prt (d : ℕ) : Fin 2 := ⟨if d = 1 then 0 else 1, by split <;> omega⟩

/-- The rule of A5 on a coded state, on two ports. -/
theorem a5_act (n z d : ℕ) (v : EView ℕ 2) : (a5 n 2).act (Nat.pair z d) v =
    (Nat.pair (cur z d) (nd n (cur z d) d), .go (prt (nd n (cur z d) d))) := by
  have h : (if nd n (cur z d) d = 1 then 0 else 1) < 2 := by split <;> omega
  simp only [a5, Nat.unpair_pair, prt]
  rw [dite_eq_left h]

/-- The next direction is clockwise or counterclockwise. -/
theorem nd_cases (n c d : ℕ) : nd n c d = 1 ∨ nd n c d = 2 := by
  unfold nd; split_ifs <;> simp

/-- The number of moves until the agent enters the node at distance `w`. -/
def rk (n w c d : ℕ) : ℕ :=
  if c = w then 0
  else if nd n c d = 1 then (if c < w then w - c else (n - 1 - c) + (n - 1 - w))
  else (if w < c then c - w else (c - 1) + (w - 1))

/-- The number of moves until the node at distance `w` is less than `2n`. -/
theorem rk_lt {n w c d : ℕ} (hw : 1 ≤ w) (hwn : w < n) (hc : c < n) : rk n w c d < 2 * n := by
  unfold rk; split_ifs <;> omega

/-- Every move of A5 lowers the number of moves that remain. -/
theorem rk_dec {n w c d : ℕ} (hn : 3 ≤ n) (hw : 1 ≤ w) (hwn : w < n) (hc : c < n)
    (hcw : c ≠ w) : rk n w (cur c (nd n c d)) (nd n c d) < rk n w c d := by
  unfold rk cur nd; split_ifs <;> omega

/-- A move of A5 ends at a clockwise distance in `[1, n - 1]`: it does not enter `u_i`. -/
theorem cur_bounds {n c d : ℕ} (hn : 3 ≤ n) (hc : c < n) :
    cur c (nd n c d) < n ∧ 1 ≤ cur c (nd n c d) := by
  unfold cur nd; split_ifs <;> omega

/-- The oriented ring as a network. -/
abbrev RN (n : ℕ) (hn : 3 ≤ n) : Net (ZMod n) 2 :=
  net (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0))

/-- The displacement of `z` counterclockwise steps. -/
theorem oringDisp_replicate (n z : ℕ) :
    oringDisp n (List.replicate z (⟨1, by omega⟩ : Fin 2)) = -(z : ZMod n) := by
  induction z with
  | zero => simp [oringDisp]
  | succ z ih => simp only [List.replicate_succ, oringDisp, ih]; push_cast; simp

/-- The place of agent `i` in a run of A5, relative to its assigned node `u₀`, with the node
`an` of its last look. -/
structure Tr (n : ℕ) (u₀ : ZMod n) (zi : ℕ) (c : EConfig (ZMod n) ℕ 2 k) (an : ZMod n)
    (i : Fin k) (z d : ℕ) : Prop where
  st : c.state i = Nat.pair z d
  h0 : d = 0 → z = zi
  hd : d ≤ 2
  hc : cur z d < n
  h1 : d ≠ 0 → 1 ≤ cur z d
  an_eq : an = u₀ + z
  loc : (c.status i = .here ∧ c.pos i = u₀ + (cur z d : ℕ)) ∨
    (d ≠ 0 ∧ c.status i = .transit (prt d) ∧ c.pos i = u₀ + z)

/-- An agent placed by `Tr` suspects its assigned node. -/
theorem Tr.suspects {n : ℕ} {hn : 3 ≤ n} {u₀ : ZMod n} {zi : ℕ} {c : EConfig (ZMod n) ℕ 2 k}
    {an : ZMod n} {i : Fin k} {z d : ℕ} (h : Tr n u₀ zi c an i z d) :
    ∃ out, (a5 n 2).suspect (c.state i) = some out ∧ follow (RN n hn) an out = some u₀ := by
  refine ⟨List.replicate z ⟨1, by omega⟩, ?_, ?_⟩
  · rw [h.st]; simp [a5]
  · rw [oring_follow, oringDisp_replicate, h.an_eq]; simp

/-- An agent placed by `Tr` is alive. -/
theorem Tr.not_dead {n : ℕ} {u₀ : ZMod n} {zi : ℕ} {c : EConfig (ZMod n) ℕ 2 k}
    {an : ZMod n} {i : Fin k} {z d : ℕ} (h : Tr n u₀ zi c an i z d) : c.status i ≠ .dead := by
  rcases h.loc with q | q
  · rw [q.1]; intro e; cases e
  · rw [q.2.1]; intro e; cases e

/-- The appearance step: the agent keeps its place, or it is at the black hole and dies. -/
theorem Tr.killAt {n : ℕ} {u₀ : ZMod n} {zi : ℕ} {c : EConfig (ZMod n) ℕ 2 k} {an : ZMod n}
    {i : Fin k} {z d : ℕ} (h : Tr n u₀ zi c an i z d) (ap : Option (ZMod n × ℕ)) (s : ℕ) :
    ((killAt ap s c).status i = .dead ∧ ap = some (u₀ + (cur z d : ℕ), s) ∧
      c.status i = .here) ∨ Tr n u₀ zi (killAt ap s c) an i z d := by
  obtain ⟨kp, ks, -, -⟩ := killAt_same ap s c i
  rcases killAt_cases ap s c i with ⟨q, u, e, hp, hh⟩ | q
  · left
    rcases h.loc with r | r
    · exact ⟨q, by rw [e, ← hp, r.2], hh⟩
    · rw [r.2.1] at hh; cases hh
  · exact Or.inr ⟨by rw [ks]; exact h.st, h.h0, h.hd, h.hc, h.h1, h.an_eq, by
      rw [q, kp]; exact h.loc⟩

/-- One instant of a run of A5, for one agent. -/
theorem Tr.step {n : ℕ} (hn : 3 ≤ n) {u₀ : ZMod n} {zi : ℕ} {c : EConfig (ZMod n) ℕ 2 k}
    {an : ZMod n} {i : Fin k} {z d : ℕ} (h : Tr n u₀ zi c an i z d)
    (ap : Option (ZMod n × ℕ)) (s : ℕ) (e : Fin k × Bool) :
    ((MobilityMatters.Assemble.BlackHoleEmergingAsync.killAt ap s
          (estep (RN n hn) (active ap s) (a5 n 2) c e)).status i = .dead ∧
        ¬ (e = (i, true) ∧ c.status i = .here) ∧
        ∃ t₀, ap = some (u₀ + (cur z d : ℕ), t₀) ∧ (d ≠ 0 ∨ t₀ = s)) ∨
      (¬ (e = (i, true) ∧ c.status i = .here) ∧
        Tr n u₀ zi (MobilityMatters.Assemble.BlackHoleEmergingAsync.killAt ap s
          (estep (RN n hn) (active ap s) (a5 n 2) c e))
          (if e = (i, true) ∧ c.status i = .here then c.pos i else an) i z d) ∨
      ((e = (i, true) ∧ c.status i = .here) ∧
        Tr n u₀ zi (MobilityMatters.Assemble.BlackHoleEmergingAsync.killAt ap s
          (estep (RN n hn) (active ap s) (a5 n 2) c e))
          (if e = (i, true) ∧ c.status i = .here then c.pos i else an) i
          (cur z d) (nd n (cur z d) d)) := by
  by_cases he : e = (i, true)
  · subst he
    rcases h.loc with ⟨hh, hp⟩ | ⟨hd0, hh, hp⟩
    · -- a look
      right; right
      refine ⟨⟨rfl, hh⟩, ?_⟩
      rw [ite_eq_left ⟨rfl, hh⟩]
      obtain ⟨b1, b2⟩ := cur_bounds (d := d) hn h.hc
      have hdeg : (prt (nd n (cur z d) d)).val < (RN n hn).degree (c.pos i) :=
        (prt (nd n (cur z d) d)).isLt
      have hnd : nd n (cur z d) d ≠ 0 := by rcases nd_cases n (cur z d) d with q | q <;> omega
      have key : Tr n u₀ zi (estep (RN n hn) (active ap s) (a5 n 2) c (i, true)) (c.pos i) i
          (cur z d) (nd n (cur z d) d) := by
        refine ⟨?_, fun q => absurd q hnd, ?_, b1, fun _ => b2, hp, Or.inr ⟨hnd, ?_, ?_⟩⟩
        · simp only [estep, hh, ↓reduceIte, eact, h.st, a5_act, Function.update_self]
        · rcases nd_cases n (cur z d) d with q | q <;> omega
        · simp only [estep, hh, ↓reduceIte, eact, h.st, a5_act, Function.update_self, eafter,
            hdeg]
        · simp only [estep, hh, ↓reduceIte, eact, hp]
      rcases key.killAt ap s with q | q
      · rcases key.loc with r | r
        · rcases r with ⟨r, -⟩
          simp only [estep, hh, ↓reduceIte, eact, h.st, a5_act, Function.update_self, eafter,
            hdeg] at r
          cases r
        · rw [r.2.1] at q; cases q.2.2
      · exact q
    · -- an arrival
      have hne : ¬ ((i, true) = (i, true) ∧ c.status i = .here) := by
        rw [hh]; rintro ⟨-, q⟩; cases q
      have hc1 := h.h1 hd0
      have hnbr : (RN n hn).nbr (c.pos i) (prt d) = u₀ + (cur z d : ℕ) := by
        rw [hp]
        have hd2 := h.hd
        rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
        · simp [net, Papers.BlackHoleRingTwoAgents.ringL, prt, cur, add_assoc]
        · have hz : 1 ≤ z := by simp [cur] at hc1; omega
          simp [net, Papers.BlackHoleRingTwoAgents.ringL, prt, cur, Nat.cast_sub hz]
          ring
      by_cases hb : active ap s = some ((RN n hn).nbr (c.pos i) (prt d))
      · left
        refine ⟨?_, hne, ?_⟩
        · have q : (estep (RN n hn) (active ap s) (a5 n 2) c (i, true)).status i = .dead := by
            simp only [estep, hh, ↓reduceIte, earrive]
            rw [ite_eq_left hb]; simp
          rcases killAt_cases ap s (estep (RN n hn) (active ap s) (a5 n 2) c (i, true)) i
            with r | r
          · exact r.1
          · rw [r, q]
        · rw [hnbr] at hb
          obtain ⟨t₀, a, -⟩ := active_some hb
          exact ⟨t₀, a, Or.inl hd0⟩
      · rw [ite_eq_right hne]
        have key : Tr n u₀ zi (estep (RN n hn) (active ap s) (a5 n 2) c (i, true)) an i z d := by
          have q : estep (RN n hn) (active ap s) (a5 n 2) c (i, true) =
              { c with
                pos := Function.update c.pos i ((RN n hn).nbr (c.pos i) (prt d))
                entry := Function.update c.entry i (some ((RN n hn).rev (c.pos i) (prt d)))
                status := Function.update c.status i .here } := by
            simp only [estep, hh, ↓reduceIte, earrive]
            rw [ite_eq_right hb]
          rw [q]
          exact ⟨h.st, h.h0, h.hd, h.hc, h.h1, h.an_eq, Or.inl ⟨by simp, by simp [hnbr]⟩⟩
        rcases key.killAt ap s with q | q
        · exact Or.inl ⟨q.1, hne, s, q.2.1, Or.inr rfl⟩
        · exact Or.inr (Or.inl ⟨hne, q⟩)
  · -- another agent's event
    have hne : ¬ (e = (i, true) ∧ c.status i = .here) := fun q => he q.1
    rw [ite_eq_right hne]
    obtain ⟨a1, a2, -, a4⟩ := estep_other (N := RN n hn) (P := a5 n 2) (active ap s) c e i he
    have key : Tr n u₀ zi (estep (RN n hn) (active ap s) (a5 n 2) c e) an i z d :=
      ⟨a4.trans h.st, h.h0, h.hd, h.hc, h.h1, h.an_eq, by rw [a1, a2]; exact h.loc⟩
    rcases key.killAt ap s with q | q
    · exact Or.inl ⟨q.1, hne, s, q.2.1, Or.inr rfl⟩
    · exact Or.inr (Or.inl ⟨hne, q⟩)

section A5Run

variable {n : ℕ} (hn : 3 ≤ n) (h : ZMod n)

include hn in
/-- The initial configuration places every agent. -/
theorem tr_init (i : Fin n) : Tr n (h + (i.val : ZMod n)) (z0 n i.val)
    (einit (a5 n 2) h : EConfig (ZMod n) ℕ 2 n) h i (z0 n i.val) 0 := by
  have hz : (h : ZMod n) = h + (i.val : ZMod n) + (z0 n i.val : ℕ) := by
    unfold z0
    split
    · rename_i q; simp [q]
    · rw [Nat.cast_sub i.isLt.le]; simp
  refine ⟨rfl, fun _ => rfl, by omega, ?_, fun q => absurd rfl q, hz, Or.inl ⟨rfl, ?_⟩⟩
  · have := i.isLt
    show z0 n i.val < n
    unfold z0
    split
    · omega
    · rename_i hi
      exact Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hi)
  · exact hz

/-- In every run of A5 every agent is dead or keeps its place. -/
theorem a5_inv (ap : Option (ZMod n × ℕ)) (σ : ℕ → Fin n × Bool) (i : Fin n) (t : ℕ) :
    (xrun (RN n hn) ap h (a5 n 2) σ t).status i = .dead ∨
      ∃ z d, Tr n (h + (i.val : ZMod n)) (z0 n i.val) (xrun (RN n hn) ap h (a5 n 2) σ t)
        (anchor σ (xrun (RN n hn) ap h (a5 n 2) σ) h t i) i z d := by
  induction t with
  | zero =>
    rcases (tr_init hn h i).killAt ap 0 with q | q
    · exact Or.inl q.1
    · exact Or.inr ⟨_, _, q⟩
  | succ t ih =>
    rcases ih with q | ⟨z, d, q⟩
    · exact Or.inl (xrun_dead_succ ap h σ i t q)
    · rcases q.step hn ap (t + 1) (σ t) with r | r | r
      · exact Or.inl r.1
      · exact Or.inr ⟨_, _, r.2⟩
      · exact Or.inr ⟨_, _, r.2⟩

/-- Without a black hole no agent dies. -/
theorem a5_nrun_alive (σ : ℕ → Fin n × Bool) (i : Fin n) (t : ℕ) :
    ∃ z d, Tr n (h + (i.val : ZMod n)) (z0 n i.val) (nrun (RN n hn) h (a5 n 2) σ t)
      (anchor σ (nrun (RN n hn) h (a5 n 2) σ) h t i) i z d := by
  induction t with
  | zero => exact ⟨_, _, tr_init hn h i⟩
  | succ t ih =>
    obtain ⟨z, d, q⟩ := ih
    rcases q.step hn none (t + 1) (σ t) with ⟨-, -, t₀, r, -⟩ | r | r
    · cases r
    · exact ⟨_, _, r.2⟩
    · exact ⟨_, _, r.2⟩

/-- A number below `n` that is `0` modulo `n` is `0`. -/
theorem cast_eq_zero {c : ℕ} (hc : c < n) (h0 : ((c : ℕ) : ZMod n) = 0) : c = 0 := by
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact Nat.eq_zero_of_dvd_of_lt h0 hc

/-- **The agent assigned to the black hole survives**, and it always suspects its node. -/
theorem a5_survivor {σ : ℕ → Fin n × Bool} (hσ : Fair σ) (j : Fin n) (t₀ : ℕ)
    (hadm : Admissible (RN n hn) h (a5 n 2) σ (h + (j.val : ZMod n)) t₀) (t : ℕ) :
    ∃ z d, Tr n (h + (j.val : ZMod n)) (z0 n j.val)
        (earun (RN n hn) (h + (j.val : ZMod n)) t₀ h (a5 n 2) σ t)
        (anchor σ (earun (RN n hn) (h + (j.val : ZMod n)) t₀ h (a5 n 2) σ) h t j) j z d ∧
      ∀ s, s < t → σ s = (j, true) →
        (earun (RN n hn) (h + (j.val : ZMod n)) t₀ h (a5 n 2) σ s).status j = .here →
          d ≠ 0 := by
  -- an agent at `u_j` when the black hole appears has looked before
  have hacted : z0 n j.val = 0 → ∃ s, s < t₀ ∧ σ s = (j, true) ∧
      (earun (RN n hn) (h + (j.val : ZMod n)) t₀ h (a5 n 2) σ s).status j = .here := by
    intro hz
    have hj : j.val = 0 := by
      have := j.isLt
      unfold z0 at hz; split_ifs at hz <;> omega
    have hle := hadm.resolve_left (by simp [hj])
    rcases (roundEnd_spec (N := RN n hn) (P := a5 n 2) none h hσ 0).2 j with q | q
    · obtain ⟨z, d, r⟩ := a5_nrun_alive hn h σ j
        (roundEnd (xrun (RN n hn) none h (a5 n 2) σ) σ 0)
      exact absurd q r.not_dead
    · obtain ⟨s, s', -, h2, h3, h4, h5, -⟩ := q
      have hlt : s < t₀ := lt_of_lt_of_le (lt_of_le_of_lt h2 h3) hle
      refine ⟨s, hlt, h4, ?_⟩
      rw [earun_before (RN n hn) _ t₀ h (a5 n 2) σ s hlt]
      exact h5
  have hzero : ∀ {z d t₁ : ℕ}, cur z d < n →
      (some (h + (j.val : ZMod n), t₀) : Option (ZMod n × ℕ)) =
        some (h + (j.val : ZMod n) + (cur z d : ℕ), t₁) → cur z d = 0 ∧ t₀ = t₁ := by
    intro z d t₁ hc e
    simp only [Option.some.injEq, Prod.mk.injEq, left_eq_add] at e
    exact ⟨cast_eq_zero hc e.1, e.2⟩
  induction t with
  | zero =>
    rcases (tr_init hn h j).killAt (some (h + (j.val : ZMod n), t₀)) 0 with ⟨-, q, -⟩ | q
    · obtain ⟨a, b⟩ := hzero (tr_init hn h j).hc q
      obtain ⟨s, hs, -⟩ := hacted (by simpa [cur] using a)
      omega
    · exact ⟨_, _, q, fun s hs => absurd hs (by omega)⟩
  | succ t ih =>
    obtain ⟨z, d, q, ha⟩ := ih
    rcases q.step hn (some (h + (j.val : ZMod n), t₀)) (t + 1) (σ t) with
      ⟨-, hne, t₁, e, r⟩ | ⟨hne, r⟩ | ⟨-, r⟩
    · exfalso
      obtain ⟨a, b⟩ := hzero q.hc e
      have hd0 : d = 0 := by
        by_contra hd
        have := q.h1 hd
        omega
      have ht : t₀ = t + 1 := b.trans (r.resolve_left (not_not.2 hd0))
      have hz := q.h0 hd0
      obtain ⟨s, h1, h2, h3⟩ := hacted (by rw [← hz]; simpa [cur, hd0] using a)
      rcases (by omega : s < t ∨ s = t) with hs | rfl
      · exact ha s hs h2 h3 hd0
      · exact hne ⟨h2, h3⟩
    · refine ⟨z, d, r, fun s hs h2 h3 => ?_⟩
      rcases (by omega : s < t ∨ s = t) with hs | rfl
      · exact ha s hs h2 h3
      · exact absurd ⟨h2, h3⟩ hne
    · refine ⟨_, _, r, fun s _ _ _ => ?_⟩
      rcases nd_cases n (cur z d) d with q | q <;> omega

/-- **Every other agent is dead after `2n` rounds.** -/
theorem a5_others_die {σ : ℕ → Fin n × Bool} (hσ : Fair σ) (i : Fin n) (w t₀ : ℕ)
    (hw : 1 ≤ w) (hwn : w < n) :
    (earun (RN n hn) (h + (i.val : ZMod n) + (w : ZMod n)) t₀ h (a5 n 2) σ
      (roundsAfter (earun (RN n hn) (h + (i.val : ZMod n) + (w : ZMod n)) t₀ h (a5 n 2) σ) σ t₀
        (2 * n))).status i = .dead := by
  set u := h + (i.val : ZMod n) + (w : ZMod n) with hu
  set ρ := earun (RN n hn) u t₀ h (a5 n 2) σ with hρ
  let F : ℕ → ℕ → Prop := fun t m => (ρ t).status i = .dead ∨
    ∃ z d, Tr n (h + (i.val : ZMod n)) (z0 n i.val) (ρ t) (anchor σ ρ h t i) i z d ∧
      rk n w (cur z d) d + m < 2 * n
  have hstep : ∀ t m, t₀ ≤ t → F t m → F (t + 1) m ∧
      (σ t = (i, true) → (ρ t).status i = .here → F (t + 1) (m + 1)) := by
    intro t m ht hF
    rcases hF with q | ⟨z, d, q, hr⟩
    · have := xrun_dead_succ (some (u, t₀)) h σ i t q
      exact ⟨Or.inl this, fun _ _ => Or.inl this⟩
    · rcases q.step hn (some (u, t₀)) (t + 1) (σ t) with ⟨r, -⟩ | ⟨hne, r⟩ | ⟨⟨h1, h2⟩, r⟩
      · exact ⟨Or.inl r, fun _ _ => Or.inl r⟩
      · exact ⟨Or.inr ⟨_, _, r, hr⟩, fun a b => absurd ⟨a, b⟩ hne⟩
      · have hcw : cur z d ≠ w := by
          intro e
          refine earun_clear (N := RN n hn) (P := a5 n 2) u t₀ h σ i ht h2 ?_
          rcases q.loc with l | l
          · exact l.2.trans (by rw [e])
          · have := l.2.1; rw [h2] at this; cases this
        have := rk_dec (d := d) hn hw hwn q.hc hcw
        exact ⟨Or.inr ⟨_, _, r, by omega⟩, fun _ _ => Or.inr ⟨_, _, r, by omega⟩⟩
  have hmono : ∀ {a b m}, t₀ ≤ a → a ≤ b → F a m → F b m := by
    intro a b m ha hab hF
    induction b, hab using Nat.le_induction with
    | base => exact hF
    | succ b hab ih => exact (hstep b m (ha.trans hab) ih).1
  have hround : ∀ m, F (roundsAfter ρ σ t₀ m) m := by
    intro m
    induction m with
    | zero =>
      show F t₀ 0
      rcases a5_inv hn h (some (u, t₀)) σ i t₀ with q | ⟨z, d, q⟩
      · exact Or.inl q
      · exact Or.inr ⟨z, d, q, by simpa using rk_lt hw hwn q.hc⟩
    | succ m ih =>
      have ha : t₀ ≤ roundsAfter ρ σ t₀ m := le_roundsAfter (some (u, t₀)) h hσ t₀ m
      rcases (roundEnd_spec (N := RN n hn) (P := a5 n 2) (some (u, t₀)) h hσ
        (roundsAfter ρ σ t₀ m)).2 i with q | ⟨s, s', h1, h2, h3, h4, h5, -⟩
      · exact Or.inl q
      · have h6 := (hstep s m (ha.trans h1) (hmono ha h1 ih)).2 h4 h5
        exact hmono (by omega) (show s + 1 ≤ _ from lt_of_le_of_lt h2 h3) h6
  rcases hround (2 * n) with q | ⟨z, d, -, q⟩
  · exact q
  · omega

/-- **Theorem 7 of [Bonnet2026Searching], the time bound** (p. 18:14), for `n ≥ 3`: with `n`
agents, A5 stabilises on the black hole within `2n` asynchronous rounds after the appearance. -/
theorem a5_cost : CostA (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0)) h (a5 n 2) n
    (2 * n) := by
  have : NeZero n := ⟨by omega⟩
  intro σ hσ u t₀ hadm
  obtain ⟨j, rfl⟩ : ∃ j : Fin n, u = h + (j.val : ZMod n) :=
    ⟨⟨(u - h).val, ZMod.val_lt _⟩, by simp⟩
  have hs := a5_survivor hn h hσ j t₀ hadm
  have hl : ∀ t, LeadsA (RN n hn) (a5 n 2) σ
      (earun (RN n hn) (h + (j.val : ZMod n)) t₀ h (a5 n 2) σ) h t j (h + (j.val : ZMod n)) := by
    intro t
    obtain ⟨z, d, q, -⟩ := hs t
    exact q.suspects (hn := hn)
  refine ⟨_, le_rfl, fun i => ?_, j, fun t => ?_, fun t _ => hl t⟩
  · by_cases hij : i = j
    · subst hij; exact Or.inl fun t _ _ => hl t
    · left
      intro t ht hnd
      exfalso
      have hne : h + (j.val : ZMod n) - (h + (i.val : ZMod n)) ≠ 0 := by
        intro e
        have e' : (j.val : ZMod n) = (i.val : ZMod n) := by linear_combination e
        have e2 := congrArg ZMod.val e'
        rw [ZMod.val_cast_of_lt j.isLt, ZMod.val_cast_of_lt i.isLt] at e2
        exact hij (Fin.ext e2.symm)
      have hw : 1 ≤ (h + (j.val : ZMod n) - (h + (i.val : ZMod n))).val :=
        Nat.one_le_iff_ne_zero.2 fun q => hne ((ZMod.val_eq_zero _).1 q)
      have hdie := a5_others_die hn h hσ i _ t₀ hw (ZMod.val_lt _)
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at hdie
      exact hnd (xrun_dead _ h σ i ht hdie)
  · obtain ⟨z, d, q, -⟩ := hs t
    exact q.not_dead

/-- **Theorem 7 of [Bonnet2026Searching], correctness** (p. 18:14), for `n ≥ 3`. -/
theorem a5_solves : SolvesA (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0)) h
    (a5 n 2) n := by
  refine ⟨by omega, fun σ hσ u t₀ hadm => ?_⟩
  obtain ⟨T, -, hT⟩ := a5_cost hn h σ hσ u t₀ hadm
  exact ⟨T, hT⟩

end A5Run

end MobilityMatters.Survey.BlackHoleSearch.EmergingRingAsyncModel

/-! ## The model -/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization MobilityMatters.Assemble.BlackHole
open MobilityMatters.Assemble.BlackHoleEmergingAsync
open MobilityMatters.Survey.BlackHoleSearch.EmergingRingAsyncModel

/-- The **axes** of the variant `emerging-ring-async`: those of `emerging-ring-sync` with
asynchronous timing. -/
def axes_emerging_ring_async : BlackHoleAxes where
  appearance := .eventual
  direction := .undirected
  dynamics := .static
  faults := .none
  knowledge := .sod
  marking := .none
  timing := .async
  topology := .ring

/-- `m` bounds the time of the algorithm on the instance, in asynchronous rounds after the
appearance. -/
def costAt_emerging_ring_async (alg : ESodAlgo) (w : RingInst) (m : ℕ) : Prop :=
  CostA (Papers.BlackHoleRingTwoAgents.ringL w.n w.hn w.lab) w.h (alg.P w.n 2 w.code) alg.k m

/-- The **time**: the least bound on an admitted instance; `0` when there is none (then
`timeBounded` fails) and off the admitted instances (the convention of `BlackHole.cost`). -/
noncomputable def time_emerging_ring_async (alg : ESodAlgo) (w : RingInst) : ℕ := by
  classical
  exact if Admitted axes_emerging_ring_async w then
    (if h : ∃ m, costAt_emerging_ring_async alg w m then Nat.find h else 0) else 0

/-- The time is at most every bound. -/
theorem time_emerging_ring_async_le (alg : ESodAlgo) (w : RingInst) (m : ℕ)
    (hm : costAt_emerging_ring_async alg w m) : time_emerging_ring_async alg w ≤ m := by
  classical
  unfold time_emerging_ring_async
  split_ifs with h1 h2
  · exact Nat.find_min' h2 hm
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- **The model of `emerging-ring-async`** ([Bonnet2026Searching], section 2, pp. 18:3-18:5):
asynchronous agents on a consistently oriented ring, an eventually-emerging black hole, implicit
termination, time in asynchronous rounds after the appearance.  `colours` and `bits` are `0`
because the source has no lights and does not measure memory; they carry no claim.  The
assumptions are written out because `axesToAssumptions` leaves out `timing = async`. -/
noncomputable def model_emerging_ring_async : Model where
  assumptions := [("appearance", "eventual"), ("direction", "undirected"),
    ("dynamics", "static"), ("faults", "none"), ("knowledge", "sod"), ("timing", "async"),
    ("topology", "ring")]
  World := RingInst
  Algo := ESodAlgo
  goal alg w := SolvesA (Papers.BlackHoleRingTwoAgents.ringL w.n w.hn w.lab) w.h
    (alg.P w.n 2 w.code) alg.k
  Solves alg w := SolvesA (Papers.BlackHoleRingTwoAgents.ringL w.n w.hn w.lab) w.h
    (alg.P w.n 2 w.code) alg.k
  admits _ w := Admitted axes_emerging_ring_async w
  timeBounded alg w := ∃ m, costAt_emerging_ring_async alg w m
  team _ := 0
  size w := w.n
  edges w := w.n
  degree _ := 2
  diameter w := diameter .ring w
  agents alg := alg.k
  colours _ := 0
  bits _ _ := 0
  time alg w := time_emerging_ring_async alg w

/-- The model has exactly the assumptions the survey records for the variant. -/
theorem model_emerging_ring_async_assumptions : model_emerging_ring_async.assumptions = Claims.black_hole_search.assumptions_emerging_ring_async := by rfl

end MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## The rows -/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingRingAsyncModel

open MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Formalization MobilityMatters.Assemble.BlackHole
open MobilityMatters.Assemble.BlackHoleEmergingAsync

/-- Algorithm A5 with the team of the rings of `n` nodes: `n` agents. -/
def a5Algo (n : ℕ) : ESodAlgo := ⟨fun m D _ => a5 m D, n⟩

/-- The oriented ring of `n` nodes with its displacement coding is admitted. -/
theorem oringInst_admitted (n : ℕ) (hn : 3 ≤ n) :
    Admitted axes_emerging_ring_async (oringInst n hn) :=
  fun _ => ⟨oringCode_sod n hn, fun _ => rfl⟩

/-- **The `2n` bound of Theorem 7** (p. 18:14) at the model: on every admitted ring of `n`
nodes, A5 with `n` agents solves the problem, its time is bounded, and it is at most `2n`
asynchronous rounds after the appearance. -/
theorem theorem7_two_n (w : model_emerging_ring_async.World)
    (hw : model_emerging_ring_async.admits (a5Algo (model_emerging_ring_async.size w)) w) :
    model_emerging_ring_async.Solves (a5Algo (model_emerging_ring_async.size w)) w ∧
      model_emerging_ring_async.timeBounded (a5Algo (model_emerging_ring_async.size w)) w ∧
      model_emerging_ring_async.time (a5Algo (model_emerging_ring_async.size w)) w ≤
        2 * model_emerging_ring_async.size w := by
  have hlab := (hw rfl).2
  obtain ⟨n, hn, lab, h, code⟩ := w
  obtain rfl : lab = fun _ => 0 := funext hlab
  have hc : costAt_emerging_ring_async (a5Algo n) ⟨n, hn, fun _ => 0, h, code⟩ (2 * n) :=
    a5_cost hn h
  exact ⟨a5_solves hn h, ⟨_, hc⟩, time_emerging_ring_async_le _ _ _ hc⟩

/-- **The survey's result [Bonnet2026Searching] for `emerging-ring-async`: `n` agents, `O(n)`
asynchronous rounds** (Algorithm A5, Theorem 7, p. 18:14).  PROVED, with the constant `2`. -/
theorem result_emerging_ring_async :
    Claims.black_hole_search.obligation_Bonnet2026Searching_emerging_ring_async_0
      model_emerging_ring_async model_emerging_ring_async_assumptions := by
  refine ⟨2, fun n hex => ?_⟩
  obtain ⟨w₀, rfl⟩ := hex
  refine ⟨a5Algo (model_emerging_ring_async.size w₀), le_rfl,
    ⟨oringInst _ w₀.hn, oringInst_admitted _ w₀.hn, rfl⟩, fun w hw hs => ?_⟩
  rw [← hs] at hw ⊢
  obtain ⟨h1, h2, h3⟩ := theorem7_two_n w hw
  exact ⟨h1, h2, by omega⟩

/-- **At most two agents fail on every ring instance** of the model. -/
theorem two_fail_ring (alg : model_emerging_ring_async.Algo)
    (hk : model_emerging_ring_async.agents alg ≤ 2) (w : model_emerging_ring_async.World) :
    ¬ model_emerging_ring_async.Solves alg w := by
  obtain ⟨n, hn, lab, h, code⟩ := w
  have : NeZero n := ⟨by omega⟩
  exact two_fail (by rw [ZMod.card]; exact hn) _ h _ _ hk

/-- **The survey's lower bound for `emerging-ring-async`: at least three agents.**  PROVED.  It
is the survey's derivation; the paper states Theorem 1 (p. 18:7) for synchronous agents.
Deviations: D1 (look and compute are one event) and D3 (no whiteboards, no pebbles). -/
theorem lb_emerging_ring_async :
    Claims.black_hole_search.obligation_lb_Bonnet2026Searching_emerging_ring_async_0
      model_emerging_ring_async model_emerging_ring_async_assumptions := by
  rintro ⟨alg, ha, -, -, -, ⟨w, hw, -⟩, hall⟩
  exact two_fail_ring alg (ha w) w (hall w hw trivial)

/-- **The class of the lower bound is met**: A5 solves the oriented ring of three nodes. -/
theorem lb_emerging_ring_async_met :
    QuestionOn.Met model_emerging_ring_async (fun _ => True) :=
  ⟨a5Algo 3, oringInst 3 le_rfl, oringInst_admitted 3 le_rfl, trivial,
    (theorem7_two_n (oringInst 3 le_rfl) (oringInst_admitted 3 le_rfl)).1⟩

/-- **A failing algorithm**: the silent protocol solves no instance, whatever its team. -/
theorem silent_fails_model (k : ℕ) (w : model_emerging_ring_async.World) :
    ¬ model_emerging_ring_async.Solves (⟨fun _ _ _ => silent 0, k⟩ : ESodAlgo) w :=
  silent_failsA _ _ _ k fun _ => rfl

end MobilityMatters.Survey.BlackHoleSearch.EmergingRingAsyncModel
