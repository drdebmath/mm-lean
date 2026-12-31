module

public import MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver

@[expose] public section

/-!
# The deployment phase of `DynamicSolver.dyn`, started from any configuration

Subtask of hub task #3402 (Theorem 5 of [Shibata2022Almost], agents know `k` only).

`DynamicSolver` proves the deployment phase of `dyn` (gathering `3n` rounds clockwise, then
`⌈log₂ k⌉` splitting subphases of `n` rounds) only inside runs of `dyn` started from the initial
configuration (`DynamicSolver.gather`, `phases`, `final`). Theorem 5's agents enter that phase
after a selection phase of their own, at a round of their own and from arbitrary nodes. This
file states the deployment phase for **any** synchronous sequence of configurations that follows
`dyn`'s program (`stepD`, every agent that has not halted is activated, one missing edge per
round, chosen arbitrarily), started in the decided states `depSt` (clock `3n + 1`, the clock
value of `dyn` right after its decision): every agent has an evenly spread candidate set
`Uset n k b_i` (the same set for all agents) and its destination `b_i + offs n k ρ_i`
(distinct destinations).

`deploy_generic`: after `Tend n k - 3n` rounds every agent has halted and the configuration is
almost uniformly deployed (all agents but at most one on distinct nodes of the common set), and
no run makes more than `16 k n + 16` moves. The proof is that of `DynamicSolver.gather`,
`subphase`, `phases`, `final` (which only use one step of the program at a time) and of
`MoveCertificate` for the moves, over the sequence `c` instead of `cf w sch adv`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §3.2, Algorithm 2, Lemma 2 (deployment phase, as `dyn`) | `deploy_generic` | PROVED (deployment phase of `dyn` from any decided configuration; generic run `c` following `stepD`) |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Deploy

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Places
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver

/-- **The decided state** of `dyn` built from the data `δ` (node minus home), `β` (base minus
home) and `ρ` (rank): deployment phase, clock `3n + 1`, position `δ`, destination `β + offs ρ`,
candidate set the evenly spread set from the base `β` (offsets from the home), no pending move. -/
noncomputable def depSt (n k δ β ρ : ℕ) : St n k :=
  { ph := .dep, τ := clampT n k (3 * n + 1), m := clampT n k 0, pp := fz n δ,
    dst := fz n (β + offs n k ρ), S := ⟨∅, by simp⟩,
    C := mkSeen (Finset.univ.filter fun d : Fin n => zv d ∈ Uset n k (β : ZMod n)),
    dir := true, pend := .stay }

/-- **One synchronous step of `dyn`'s program** on configurations whose states are `St n k`
(as `Conf.next` for `dyn`, every agent activated): the agents that have not halted run
`pstep`, the missing edge is `missing`, the tokens lie on `home`. -/
noncomputable def stepD (n k : ℕ) (home : Fin k → ZMod n) (missing : Option (ZMod n))
    (c : Conf n k (St n k)) : Conf n k (St n k) :=
  let live : Fin k → Bool := fun i => decide ((c.st i).ph ≠ .done)
  let out : Fin k → St n k × Move := fun i => pstep n k (c.st i) (viewOf home c i)
  { pos := fun i => if live i then moveResult .undirected missing (c.pos i) (out i).2 else c.pos i
    st := fun i => if live i then (out i).1 else c.st i
    blocked := fun i => if live i then
        decide ((out i).2 ≠ .stay ∧ moveResult .undirected missing (c.pos i) (out i).2 = c.pos i)
      else c.blocked i }

/-! ## The run, one step at a time -/

/-- The state of agent `i` at time `t`, its last move absorbed. -/
def Eg {n k : ℕ} (c : ℕ → Conf n k (St n k)) (t : ℕ) (i : Fin k) : St n k :=
  absorb ((c t).st i) ((c t).blocked i)

/-- The candidate set of agent `i` at time `t`, as nodes. -/
def Cg {n k : ℕ} (home : Fin k → ZMod n) (c : ℕ → Conf n k (St n k)) (t : ℕ) (i : Fin k) :
    Finset (ZMod n) :=
  ((Eg c t i).C.1.image zv).image (home i + ·)

/-- **The deployment-phase predicate** (as `DynamicSolver.DepOK`, the clock shifted by
`3n + 1`): the agent has halted on its destination, or it is in the deployment phase with
clock `3n + 1 + t`, its stored position and destination tracking the ring. -/
def GOK {n k : ℕ} (home : Fin k → ZMod n) (c : ℕ → Conf n k (St n k)) (D : Fin k → ZMod n)
    (t : ℕ) (i : Fin k) : Prop :=
  (((c t).st i).ph = .done ∧ (c t).pos i = D i) ∨
  (((c t).st i).ph = .dep ∧ (Eg c t i).τ.val = 3 * n + 1 + t ∧ (Eg c t i).pp.val < n ∧
    (Eg c t i).dst.val < n ∧ (c t).pos i = home i + zp (Eg c t i).pp ∧
    D i = home i + zp (Eg c t i).dst)

/-- A halted agent does not change. -/
theorem g_frozen {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (t : ℕ) (i : Fin k) (h : ((c t).st i).ph = .done) :
    (c (t + 1)).st i = (c t).st i ∧ (c (t + 1)).pos i = (c t).pos i := by
  have hl : decide (((c t).st i).ph ≠ .done) = false := by simp [h]
  rw [hc]; simp only [stepD, hl, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial⟩

/-- A live agent acts on its absorbed state. -/
theorem g_live {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (t : ℕ) (i : Fin k) (h : ((c t).st i).ph ≠ .done) :
    (c (t + 1)).st i = (act n k (Eg c t i) (viewOf home (c t) i)).1 ∧
    (c (t + 1)).pos i = moveResult .undirected (e t) ((c t).pos i)
      (act n k (Eg c t i) (viewOf home (c t) i)).2 ∧
    (c (t + 1)).blocked i = decide ((act n k (Eg c t i) (viewOf home (c t) i)).2 ≠ .stay ∧
      moveResult .undirected (e t) ((c t).pos i) (act n k (Eg c t i) (viewOf home (c t) i)).2 =
        (c t).pos i) := by
  have hl : decide (((c t).st i).ph ≠ .done) = true := by simpa using h
  rw [hc]; simp only [stepD, hl, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩

/-- **The next absorbed state of a live agent.** If agent `i` has not halted at time `t`, its
state at `t + 1`, read with the last move absorbed (`Eg`), is the state that `act` makes from its
absorbed state `Eg c t i` and its view `viewOf home (c t) i`: the move `act` chose is stored in
`pend` (`act_pend`) and the `blocked` bit is set exactly when that move is not `.stay` and the
missing edge `e t` leaves the agent on its node. Hypotheses: `hc` says the run follows `stepD`,
`h` that the agent is live. Local caller: `g_active_step` rewrites with this lemma and
`absorb_C`, `absorb_dir`, `absorb_τ`, `absorb_dst` to carry the state fields through a step. -/
theorem g_Esucc {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (t : ℕ) (i : Fin k) (h : ((c t).st i).ph ≠ .done) :
    Eg c (t + 1) i = absorb (act n k (Eg c t i) (viewOf home (c t) i)).1
      (decide ((act n k (Eg c t i) (viewOf home (c t) i)).1.pend ≠ .stay ∧
        moveResult .undirected (e t) ((c t).pos i)
          (act n k (Eg c t i) (viewOf home (c t) i)).1.pend = (c t).pos i)) := by
  obtain ⟨h1, -, h3⟩ := g_live hc t i h
  have hp := act_pend n k (Eg c t i) (viewOf home (c t) i) (by rw [Eg, absorb_ph]; exact h)
  rw [Eg, h1, h3, hp]

/-- **The ring position follows the stored offset.** If a live agent's position at time `t` is
`home i + zp (Eg c t i).pp`, so is its position at `t + 1` with its new absorbed offset: the
applied move moves the position, and `absorb_pos` reads the same move back from the stored offset,
which `act_pp` leaves unchanged. The hypothesis `3 ≤ n` is the side condition of `absorb_pos`; `hc`
says the run follows `stepD`, `h` that the agent is live. This is the `pos` component of `GOK`
after an active step (`g_active_step`). -/
theorem g_pos_succ {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (hn : 3 ≤ n) (t : ℕ) (i : Fin k) (h : ((c t).st i).ph ≠ .done)
    (hp : (c t).pos i = home i + zp (Eg c t i).pp) :
    (c (t + 1)).pos i = home i + zp (Eg c (t + 1) i).pp := by
  obtain ⟨-, h2, -⟩ := g_live hc t i h
  have hpe := act_pend n k (Eg c t i) (viewOf home (c t) i) (by rw [Eg, absorb_ph]; exact h)
  rw [g_Esucc hc t i h, h2, ← hpe]
  apply absorb_pos hn
  rw [hp, act_pp]

/-- A settled agent halts and stays on its destination. -/
theorem g_settled {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (D : Fin k → ZMod n) (t : ℕ) (i : Fin k) (h : GOK home c D t i)
    (hD : (c t).pos i = D i) :
    GOK home c D (t + 1) i ∧ (c (t + 1)).pos i = D i ∧ ((c (t + 1)).st i).ph = .done := by
  rcases h with ⟨hph, -⟩ | ⟨hph, -, hpl, hdl, hpos, hdst⟩
  · obtain ⟨h1, h2⟩ := g_frozen hc t i hph
    exact ⟨Or.inl ⟨by rw [h1]; exact hph, by rw [h2]; exact hD⟩, by rw [h2]; exact hD,
      by rw [h1]; exact hph⟩
  · have hEph : (Eg c t i).ph = .dep := by rw [Eg, absorb_ph]; exact hph
    have heq : (Eg c t i).pp = (Eg c t i).dst :=
      zp_inj hpl hdl (add_left_cancel (hpos.symm.trans (hD.trans hdst)))
    have hlive : ((c t).st i).ph ≠ .done := by rw [hph]; decide
    obtain ⟨h1, h2, -⟩ := g_live hc t i hlive
    rw [act_dep_at _ _ hEph heq] at h1 h2
    have h2' : (c (t + 1)).pos i = (c t).pos i := by rw [h2]; rfl
    exact ⟨Or.inl ⟨by rw [h1], h2'.trans hD⟩, h2'.trans hD, by rw [h1]⟩

/-- An active agent (in the deployment phase, not on its destination). -/
theorem g_active_dep {n k : ℕ} {home : Fin k → ZMod n} {c : ℕ → Conf n k (St n k)}
    (D : Fin k → ZMod n) (t : ℕ) (i : Fin k) (h : GOK home c D t i)
    (hD : (c t).pos i ≠ D i) :
    ((c t).st i).ph = .dep ∧ (Eg c t i).ph = .dep ∧ (Eg c t i).pp ≠ (Eg c t i).dst ∧
      (Eg c t i).τ.val = 3 * n + 1 + t := by
  rcases h with ⟨-, hpD⟩ | ⟨hph, hτ, -, -, hpos, hdst⟩
  · exact absurd hpD hD
  · refine ⟨hph, by rw [Eg, absorb_ph]; exact hph, fun he => hD ?_, hτ⟩
    rw [hpos, hdst, he]

/-- An active step: the agent moves as `act` says and stays in the deployment phase. -/
theorem g_active_step {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (hn3 : 3 ≤ n) (D : Fin k → ZMod n) (t : ℕ) (i : Fin k) (h : GOK home c D t i)
    (hD : (c t).pos i ≠ D i) (ht : 3 * n + 1 + t < Tend n k) (s' : St n k) (mv : Move)
    (hact : act n k (Eg c t i) (viewOf home (c t) i) = (s', mv))
    (hph' : s'.ph = .dep) (hτ' : s'.τ = clampT n k (3 * n + 1 + t + 1))
    (hdst' : s'.dst = (Eg c t i).dst) :
    GOK home c D (t + 1) i ∧
      (c (t + 1)).pos i = moveResult .undirected (e t) ((c t).pos i) mv ∧
      (Eg c (t + 1) i).C = s'.C ∧ (Eg c (t + 1) i).dir = s'.dir := by
  have hn0 : 0 < n := by omega
  rcases h with ⟨-, hpD⟩ | ⟨hph, hτ, hpl, hdl, hpos, hdst⟩
  · exact absurd hpD hD
  have hlive : ((c t).st i).ph ≠ .done := by rw [hph]; decide
  have hpp' : s'.pp = (Eg c t i).pp := by
    have := act_pp n k (Eg c t i) (viewOf home (c t) i); rw [hact] at this; exact this
  obtain ⟨h1, h2, -⟩ := g_live hc t i hlive
  have hE := g_Esucc hc t i hlive
  have hps := g_pos_succ hc hn3 t i hlive hpos
  rw [hact] at h1 h2 hE
  refine ⟨Or.inr ⟨by rw [h1]; exact hph', ?_, ?_, ?_, hps, ?_⟩, h2, by rw [hE, absorb_C],
    by rw [hE, absorb_dir]⟩
  · rw [hE, absorb_τ, hτ', clampT_val _ (by have := Tend_lt_Tb n k; omega)]; omega
  · rw [hE]; exact absorb_pp_lt hn0 _ _ (hpp' ▸ hpl)
  · rw [hE, absorb_dst, hdst']; exact hdl
  · rw [hE, absorb_dst, hdst']; exact hdst

/-- Gathering: during the first `3n` rounds, an agent that has not reached its destination
walks clockwise. -/
theorem g_gather {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (hn3 : 3 ≤ n) (D : Fin k → ZMod n) (hD0 : ∀ i, GOK home c D 0 i) :
    ∀ s ≤ 3 * n, ∀ i, GOK home c D s i ∧
      ((c s).pos i ≠ D i →
        (c s).pos i = DynamicSelection.walk e ((c 0).pos i) s ∧
        (∀ s' ≤ s, (c s').pos i ≠ D i) ∧ (Eg c s i).C = (Eg c 0 i).C) := by
  intro s
  induction s with
  | zero =>
    intro _ i
    refine ⟨hD0 i, fun hne => ⟨rfl, fun s' hs' => ?_, rfl⟩⟩
    rw [show s' = 0 by omega]; exact hne
  | succ s ih =>
    intro hs i
    obtain ⟨hok, hwalk⟩ := ih (by omega) i
    by_cases hD : (c s).pos i = D i
    · obtain ⟨h1, h2, -⟩ := g_settled hc D s i hok hD
      exact ⟨h1, fun hne => absurd h2 hne⟩
    · obtain ⟨hw', hnever, hC⟩ := hwalk hD
      obtain ⟨-, hEph, hne, hτ⟩ := g_active_dep D s i hok hD
      have hT : T2 n ≤ Tend n k := by unfold Tend; omega
      have hT2 : T2 n = 6 * n + 1 := rfl
      have hact := act_dep_gather _ (viewOf home (c s) i) hEph hne
        (by rw [hτ]; omega) (by rw [hτ]; omega)
      obtain ⟨h1, h2, h3, -⟩ := g_active_step hc hn3 D s i hok hD (by omega) _ _ hact hEph
        (by rw [hτ]) rfl
      refine ⟨h1, fun hne' => ⟨?_, fun s' hs' => ?_, ?_⟩⟩
      · rw [h2, hw']; rfl
      · rcases Nat.lt_or_ge s' (s + 1) with hlt | hge
        · exact hnever s' (by omega)
        · rw [show s' = s + 1 by omega]; exact hne'
      · rw [h3]; exact hC

/-- After gathering, the agents that have not reached their destination are on one node. -/
theorem g_gather_end {n k : ℕ} [NeZero n] {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (hn3 : 3 ≤ n) (D : Fin k → ZMod n) (hD0 : ∀ i, GOK home c D 0 i) :
    ∃ x, ∀ i, GOK home c D (3 * n) i ∧ ((c (3 * n)).pos i ≠ D i →
      (c (3 * n)).pos i = x ∧ (Eg c (3 * n) i).C = (Eg c 0 i).C) := by
  have G := g_gather hc hn3 D hD0
  have act_walk : ∀ i, (c (3 * n)).pos i ≠ D i →
      (c (3 * n)).pos i = DynamicSelection.walk e ((c 0).pos i) (3 * n) ∧
      DynamicSelection.progress e ((c 0).pos i) (3 * n) < n := by
    intro i hi
    obtain ⟨hw', hnever, -⟩ := (G (3 * n) le_rfl i).2 hi
    refine ⟨hw', progress_lt_of_avoid _ _ (D i) _ fun s hs => ?_⟩
    have hns := hnever s hs
    rw [← ((G s (by omega) i).2 hns).1]; exact hns
  by_cases hex : ∃ i₀, (c (3 * n)).pos i₀ ≠ D i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨(c (3 * n)).pos i₀, fun i => ⟨(G _ le_rfl i).1, fun hi =>
      ⟨?_, ((G _ le_rfl i).2 hi).2.2⟩⟩⟩
    obtain ⟨hwi, hpi⟩ := act_walk i hi
    obtain ⟨hw0, -⟩ := act_walk i₀ hi₀
    rw [hwi, hw0]
    exact DynamicSelection.coalesce_after_three_n (by omega) _ _ _ hpi
  · push Not at hex
    exact ⟨0, fun i => ⟨(G _ le_rfl i).1, fun hi => absurd (hex i) hi⟩⟩

/-- The side of an agent, read from its frame. -/
theorem fwdOf_abs {n k : ℕ} (s : St n k) (h x Di : ZMod n) (C : Finset (ZMod n))
    (hC : (s.C.1.image zv).image (h + ·) = C) (hx : h + zp s.pp = x)
    (hD : h + zp s.dst = Di) :
    fwdOf s = decide (rank C x Di < (C.card + 1) / 2) := by
  rw [fwdOf, ← hC, ← hx, ← hD, rank_shift,
    Finset.card_image_of_injective _ (add_right_injective _)]

/-- The new candidate set is the agent's half, read from its frame. -/
theorem newC_abs' {n k : ℕ} (s : St n k) (h x : ZMod n) (C : Finset (ZMod n))
    (hC : (s.C.1.image zv).image (h + ·) = C) (hx : h + zp s.pp = x) :
    ((newC s).1.image zv).image (h + ·) = part C x (fwdOf s) := by
  have hcard : (s.C.1.filter fun d =>
      decide (rank (s.C.1.image zv) (zp s.pp) (zv d) < ((s.C.1.image zv).card + 1) / 2) =
        fwdOf s).card ≤ k :=
    (Finset.card_filter_le _ _).trans s.C.2
  have hfi : (s.C.1.filter fun d =>
      decide (rank (s.C.1.image zv) (zp s.pp) (zv d) < ((s.C.1.image zv).card + 1) / 2) =
        fwdOf s).image zv = part (s.C.1.image zv) (zp s.pp) (fwdOf s) := by
    unfold part; rw [Finset.filter_image]
  rw [newC, mkSeen_val hcard, hfi, ← hC, ← hx, part_shift]

/-- One subphase: if the active agents are on one node `x` with the candidate set `C`, after
`n` rounds they are again on one node, with half of `C`. -/
theorem g_subphase {n k : ℕ} [NeZero n] {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (hn3 : 3 ≤ n) (D : Fin k → ZMod n) (j : ℕ) (hj : j < nSub k) (x : ZMod n)
    (C : Finset (ZMod n))
    (hin : ∀ i, GOK home c D (3 * n + j * n) i ∧
      ((c (3 * n + j * n)).pos i ≠ D i → (c (3 * n + j * n)).pos i = x ∧
        Cg home c (3 * n + j * n) i = C ∧ D i ∈ C)) :
    ∃ x' C', C'.card ≤ (C.card + 1) / 2 ∧ ∀ i, GOK home c D (3 * n + j * n + n) i ∧
      ((c (3 * n + j * n + n)).pos i ≠ D i →
        (c (3 * n + j * n + n)).pos i = x' ∧ Cg home c (3 * n + j * n + n) i = C' ∧
          D i ∈ C') := by
  set T := 3 * n + j * n with hT
  set e' : ℕ → Option (ZMod n) := fun u => e (T + u) with he'
  set fw : Fin k → Bool := fun i => decide (rank C x (D i) < (C.card + 1) / 2) with hfw
  have hTe := Tsub_le n k j hj
  have hT2 : T2 n = 6 * n + 1 := rfl
  have inner : ∀ s ≤ n, ∀ i, GOK home c D (T + s) i ∧
      ((c (T + s)).pos i ≠ D i →
        (c (T + s)).pos i = walkD (mvB (fw i)) e' x s ∧
        (∀ s' ≤ s, (c (T + s')).pos i ≠ D i) ∧
        (0 < s → Cg home c (T + s) i = part C x (fw i) ∧ (Eg c (T + s) i).dir = fw i)) := by
    intro s
    induction s with
    | zero =>
      intro _ i
      refine ⟨(hin i).1, fun hne => ⟨(hin i).2 hne |>.1, fun s' hs' => ?_, fun h => absurd h
        (lt_irrefl 0)⟩⟩
      rw [show s' = 0 by omega]; exact hne
    | succ s ih =>
      intro hs i
      rw [show T + (s + 1) = T + s + 1 by ring]
      obtain ⟨hok, hrest⟩ := ih (by omega) i
      by_cases hD : (c (T + s)).pos i = D i
      · obtain ⟨h1, h2, -⟩ := g_settled hc D _ i hok hD
        exact ⟨h1, fun hne => absurd h2 hne⟩
      obtain ⟨hwk, hnever, hCd⟩ := hrest hD
      obtain ⟨-, hEph, hne, hτ⟩ := g_active_dep D _ i hok hD
      have hτT : 3 * n + 1 + (T + s) = T2 n + (s + j * n) := by rw [hT, hT2]; ring
      have hτv : (Eg c (T + s) i).τ.val = T2 n + (s + j * n) := by rw [hτ, hτT]
      have hτ1 : ¬ Tend n k ≤ (Eg c (T + s) i).τ.val := by rw [hτv]; omega
      have hτ2 : ¬ (Eg c (T + s) i).τ.val < T2 n := by rw [hτv]; omega
      have hmod : ((Eg c (T + s) i).τ.val - T2 n) % n = s := by
        rw [hτv, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
      have hdep : (c (T + s)).pos i = home i + zp (Eg c (T + s) i).pp ∧
          D i = home i + zp (Eg c (T + s) i).dst := by
        rcases hok with ⟨-, hpD⟩ | ⟨-, -, -, -, hpos, hdst⟩
        · exact absurd hpD hD
        · exact ⟨hpos, hdst⟩
      rcases Nat.eq_zero_or_pos s with hs0 | hs0
      · -- the first round: choose the side
        subst hs0
        have hact := act_dep_start _ (viewOf home (c (T + 0)) i) hEph hne hτ1 hτ2
          (by rw [hmod])
        obtain ⟨h1, h2, h3, h4⟩ := g_active_step hc hn3 D _ i hok hD (by omega) _ _
          hact hEph (by rw [hτ]) rfl
        have hx0 : (c (T + 0)).pos i = x := by
          simpa using ((hin i).2 (by simpa using hD)).1
        have hC0 : Cg home c (T + 0) i = C := by
          simpa using ((hin i).2 (by simpa using hD)).2.1
        have hfw0 : fwdOf (Eg c (T + 0) i) = fw i :=
          fwdOf_abs (Eg c (T + 0) i) (home i) x (D i) C hC0 (hdep.1.symm.trans hx0)
            hdep.2.symm
        refine ⟨h1, fun hne' => ⟨?_, fun s' hs' => ?_, fun _ => ⟨?_, ?_⟩⟩⟩
        · rw [h2, hx0, hfw0]; rfl
        · rcases Nat.lt_or_ge s' 1 with hlt | hge
          · rw [show s' = 0 by omega]; exact hD
          · rw [show s' = 0 + 1 by omega]; exact hne'
        · rw [Cg, h3, ← hfw0]
          exact newC_abs' (Eg c (T + 0) i) (home i) x C hC0 (hdep.1.symm.trans hx0)
        · rw [h4, hfw0]
      · -- a later round: keep the side
        obtain ⟨hC, hdir⟩ := hCd hs0
        have hact := act_dep_mid _ (viewOf home (c (T + s)) i) hEph hne hτ1 hτ2
          (by rw [hmod]; omega)
        obtain ⟨h1, h2, h3, h4⟩ := g_active_step hc hn3 D _ i hok hD (by omega) _ _
          hact hEph (by rw [hτ]) rfl
        refine ⟨h1, fun hne' => ⟨?_, fun s' hs' => ?_, fun _ => ⟨?_, ?_⟩⟩⟩
        · rw [h2, hwk, hdir]; rfl
        · rcases Nat.lt_or_ge s' (s + 1) with hlt | hge
          · exact hnever s' (by omega)
          · rw [show s' = s + 1 by omega]; exact hne'
        · rw [Cg, h3]; exact hC
        · rw [h4]; exact hdir
  -- two active agents are on the same side
  have same : ∀ i i', (c (T + n)).pos i ≠ D i → (c (T + n)).pos i' ≠ D i' →
      fw i = true → fw i' = false → False := by
    intro i i' hi hi' hfi hfi'
    obtain ⟨-, hnv, -⟩ := (inner n le_rfl i).2 hi
    obtain ⟨-, hnv', -⟩ := (inner n le_rfl i').2 hi'
    have hDi : D i ∈ C := ((hin i).2 (by simpa using hnv 0 (Nat.zero_le _))).2.2
    have hDi' : D i' ∈ C := ((hin i').2 (by simpa using hnv' 0 (Nat.zero_le _))).2.2
    have hord := part_order C x (D i) (D i') ((mem_part_iff _ _ _ _).mpr ⟨hDi, hfi⟩)
      ((mem_part_iff _ _ _ _).mpr ⟨hDi', hfi'⟩)
    apply split_core e' x _ _ hord (ZMod.val_lt _)
    · intro s hs
      have h1 := hnv s hs
      have h2 := ((inner s hs i).2 h1).1
      rw [hfi] at h2
      rw [ZMod.natCast_zmod_val, show x + (D i - x) = D i by ring]
      rw [show walkD .cw e' x s = walkD (mvB true) e' x s from rfl, ← h2]; exact h1
    · intro s hs
      have h1 := hnv' s hs
      have h2 := ((inner s hs i').2 h1).1
      rw [hfi'] at h2
      rw [ZMod.natCast_zmod_val, show x + (D i' - x) = D i' by ring]
      rw [show walkD .ccw e' x s = walkD (mvB false) e' x s from rfl, ← h2]; exact h1
  by_cases hex : ∃ i₀, (c (T + n)).pos i₀ ≠ D i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨walkD (mvB (fw i₀)) e' x n, part C x (fw i₀), part_card C x _, fun i =>
      ⟨(inner n le_rfl i).1, fun hi => ?_⟩⟩
    have hfeq : fw i = fw i₀ := by
      cases hf : fw i <;> cases hf0 : fw i₀
      · rfl
      · exact (same i₀ i hi₀ hi hf0 hf).elim
      · exact (same i i₀ hi hi₀ hf hf0).elim
      · rfl
    obtain ⟨hwk, hnv, hCd⟩ := (inner n le_rfl i).2 hi
    have hDi : D i ∈ C := ((hin i).2 (by simpa using hnv 0 (Nat.zero_le _))).2.2
    refine ⟨by rw [hwk, hfeq], by rw [(hCd (by omega)).1, hfeq], ?_⟩
    rw [← hfeq, mem_part_iff]; exact ⟨hDi, rfl⟩
  · push Not at hex
    exact ⟨x, part C x true, part_card C x _, fun i =>
      ⟨(inner n le_rfl i).1, fun hi => absurd (hex i) hi⟩⟩

/-- The subphases: at the start of subphase `j`, the active agents are on one node, with a
common candidate set of at most `csz k j` nodes containing their destinations. -/
theorem g_phases {n k : ℕ} [NeZero n] {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (hn3 : 3 ≤ n) (D : Fin k → ZMod n) (U : Finset (ZMod n)) (hU : U.card ≤ k)
    (hDU : ∀ i, D i ∈ U) (hD0 : ∀ i, GOK home c D 0 i) (hC0 : ∀ i, Cg home c 0 i = U) :
    ∀ j ≤ nSub k, ∃ x C, C.card ≤ csz k j ∧ ∀ i, GOK home c D (3 * n + j * n) i ∧
      ((c (3 * n + j * n)).pos i ≠ D i → (c (3 * n + j * n)).pos i = x ∧
        Cg home c (3 * n + j * n) i = C ∧ D i ∈ C) := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨x, hx⟩ := g_gather_end hc hn3 D hD0
    refine ⟨x, U, hU, fun i => ?_⟩
    simp only [zero_mul, add_zero]
    refine ⟨(hx i).1, fun hi => ⟨((hx i).2 hi).1, ?_, hDU i⟩⟩
    rw [← hC0 i, Cg, Cg, ((hx i).2 hi).2]
  | succ j ih =>
    intro hj
    obtain ⟨x, C, hC, hinv⟩ := ih (by omega)
    obtain ⟨x', C', hC', hinv'⟩ := g_subphase hc hn3 D j (by omega) x C hinv
    refine ⟨x', C', hC'.trans (Nat.div_le_div_right (by omega)), ?_⟩
    rw [show 3 * n + (j + 1) * n = 3 * n + j * n + n by ring]
    exact hinv'

/-- The last round: every agent halts, and none moves. -/
theorem g_last {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (D : Fin k → ZMod n) (hok : ∀ i, GOK home c D (3 * n + nSub k * n) i) (i : Fin k) :
    ((c (3 * n + nSub k * n + 1)).st i).ph = .done ∧
      (c (3 * n + nSub k * n + 1)).pos i = (c (3 * n + nSub k * n)).pos i := by
  by_cases hD : (c (3 * n + nSub k * n)).pos i = D i
  · obtain ⟨-, h2, h3⟩ := g_settled hc D _ i (hok i) hD
    exact ⟨h3, h2.trans hD.symm⟩
  · obtain ⟨hph, hEph, hne, hτ⟩ := g_active_dep D _ i (hok i) hD
    have hlive : ((c (3 * n + nSub k * n)).st i).ph ≠ .done := by rw [hph]; decide
    obtain ⟨h1, h2, -⟩ := g_live hc _ i hlive
    rw [act_dep_end _ _ hEph hne (by rw [hτ]; unfold Tend T2; omega)] at h1 h2
    exact ⟨by rw [h1], by rw [h2]; rfl⟩

/-- Once every agent has halted, nothing changes. -/
theorem g_frozen_all {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (t₀ : ℕ) (h : ∀ i, ((c t₀).st i).ph = .done) :
    ∀ t, t₀ ≤ t → ∀ i, ((c t).st i).ph = .done ∧ (c t).pos i = (c t₀).pos i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun i => ⟨h i, rfl⟩
  | succ t _ ih =>
    intro i
    obtain ⟨h1, h2⟩ := g_frozen hc t i (ih i).1
    exact ⟨h1 ▸ (ih i).1, h2.trans (ih i).2⟩

/-- A settled agent stays settled. -/
theorem g_settled_forever {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (D : Fin k → ZMod n) (t₀ : ℕ) (i : Fin k) (h : GOK home c D t₀ i)
    (hD : (c t₀).pos i = D i) :
    ∀ t, t₀ ≤ t → GOK home c D t i ∧ (c t).pos i = D i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨h, hD⟩
  | succ t _ ih =>
    obtain ⟨h1, h2, -⟩ := g_settled hc D t i ih.1 ih.2
    exact ⟨h1, h2⟩

/-! ## Moves -/

/-- The number of agents that move in round `s`. -/
def mvs {n k : ℕ} (c : ℕ → Conf n k (St n k)) (s : ℕ) : ℕ :=
  ∑ i : Fin k, if (c (s + 1)).pos i = (c s).pos i then 0 else 1

/-- In one round at most `k` agents move: each of the `k` agents contributes at most one to the
sum `mvs c s`. Used by `deploy_generic` to charge the `3n` gathering rounds with at most `3nk`
moves. -/
theorem mvs_le_k {n k : ℕ} (c : ℕ → Conf n k (St n k)) (s : ℕ) : mvs c s ≤ k := by
  unfold mvs
  calc _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = k := by simp

/-- Only the agents unsettled at `T₀` move after `T₀`; they have distinct destinations in `C`. -/
theorem mvs_le_of {n k : ℕ} {home : Fin k → ZMod n} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k (St n k)} (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (D : Fin k → ZMod n) (hDinj : Function.Injective D) (T₀ : ℕ) (C : Finset (ZMod n))
    (hok : ∀ i, GOK home c D T₀ i) (hC : ∀ i, (c T₀).pos i ≠ D i → D i ∈ C) (s : ℕ)
    (hs : T₀ ≤ s) : mvs c s ≤ C.card := by
  unfold mvs
  calc (∑ i : Fin k, if (c (s + 1)).pos i = (c s).pos i then 0 else 1)
      ≤ ∑ i : Fin k, if (c T₀).pos i = D i then 0 else 1 := by
        apply Finset.sum_le_sum; intro i _
        by_cases hi : (c T₀).pos i = D i
        · have hf := g_settled_forever hc D T₀ i (hok i) hi
          have hq : (c (s + 1)).pos i = (c s).pos i := (hf (s + 1) (by omega)).2.trans (hf s hs).2.symm
          simp [hq, hi]
        · simp only [hi, ↓reduceIte]; split_ifs <;> omega
    _ = (Finset.univ.filter fun i => (c T₀).pos i ≠ D i).card := by
        rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro i _
        by_cases hi : (c T₀).pos i = D i <;> simp [hi]
    _ ≤ C.card := by
        apply Finset.card_le_card_of_injOn D
        · intro i hi; exact hC i (Finset.mem_filter.mp hi).2
        · intro a _ b _ hab; exact hDinj hab

/-- **The candidate sets of the subphases add up to at most `2k`.** The bound `csz k j` on the
number of candidates after `j` splitting subphases starts at `k` and halves, so
`∑ j < m, csz k j + 2 * csz k m ≤ 2 * k + 2 * m`. With `m = nSub k` and `nSub k ≤ k` this bounds
the sum over the subphases by `4k`, which is how `deploy_generic` charges the splitting phase
with at most `n * (4 * k)` moves. -/
theorem csz_sum (k : ℕ) : ∀ m, (∑ j ∈ Finset.range m, csz k j) + 2 * csz k m ≤ 2 * k + 2 * m
  | 0 => by simp [csz]
  | m + 1 => by
    have ih := csz_sum k m
    rw [Finset.sum_range_succ]
    have : 2 * csz k (m + 1) ≤ csz k m + 1 := by
      show 2 * ((csz k m + 1) / 2) ≤ csz k m + 1; omega
    omega

/-- The evenly spread set from a base is evenly spread. -/
theorem uniform_Uset {n k : ℕ} [NeZero n] (hk : 0 < k) (hkn : k ≤ n) (b : ZMod n) :
    UniformSet n k (Uset n k b) := by
  have hAc : ((Finset.range k).image fun r : ℕ => (r : ZMod n)).card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b' hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have := congrArg ZMod.val hab
    simp only at this
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
  have := uniformSet_image_place ((Finset.range k).image fun r : ℕ => (r : ZMod n))
    (by omega) (by omega) b
  rwa [image_place_eq, hAc] at this

/-- **The deployment phase of `dyn` from any decided configuration** ([Shibata2022Almost]
§3.2): every sequence of configurations that follows `stepD` from decided states with a common
evenly spread candidate set and distinct destinations is almost uniformly deployed, with every
agent halted, from `Tend n k - 3n` rounds on, and makes at most `16 k n + 16` moves. -/
theorem deploy_generic {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (home : Fin k → ZMod n) (e : ℕ → Option (ZMod n)) (c : ℕ → Conf n k (St n k))
    (hc : ∀ t, c (t + 1) = stepD n k home (e t) (c t))
    (δ β ρ : Fin k → ℕ) (hρ : ∀ i, ρ i < k)
    (h0 : ∀ i, (c 0).st i = depSt n k (δ i) (β i) (ρ i))
    (hpos : ∀ i, (c 0).pos i = home i + (δ i : ZMod n))
    (hU : ∀ i j, Uset n k (home i + (β i : ZMod n)) = Uset n k (home j + (β j : ZMod n)))
    (hD : Function.Injective fun i =>
      home i + (β i : ZMod n) + ((offs n k (ρ i) : ℕ) : ZMod n)) :
    (∀ t, Tend n k - 3 * n ≤ t →
      Deployed .almost (c t).pos ∧ ∀ i, ((c t).st i).ph = .done) ∧
    ∀ t, (∑ s ∈ Finset.range t, ∑ i : Fin k,
      if (c (s + 1)).pos i = (c s).pos i then 0 else 1) ≤ 16 * (k * n) + 16 := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  obtain ⟨D, hDd⟩ : ∃ D : Fin k → ZMod n, ∀ i,
      D i = home i + (β i : ZMod n) + ((offs n k (ρ i) : ℕ) : ZMod n) := ⟨_, fun _ => rfl⟩
  let i0 : Fin k := ⟨0, by omega⟩
  have hdep0 : ∀ i, Eg c 0 i = depSt n k (δ i) (β i) (ρ i) := by
    intro i; rw [Eg, h0 i]; exact absorb_stay _ _ rfl
  have hD0 : ∀ i, GOK home c D 0 i := by
    intro i
    right
    refine ⟨by rw [h0 i]; rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdep0]
      show (clampT n k (3 * n + 1)).val = 3 * n + 1 + 0
      rw [clampT_val _ (by unfold Tb Tend T2; omega)]
    · rw [hdep0]; exact fz_lt hn0 _
    · rw [hdep0]; exact fz_lt hn0 _
    · rw [hpos, hdep0]; show _ = home i + zp (fz n (δ i)); rw [zp_fz hn0]
    · rw [hdep0, hDd]; show _ = home i + zp (fz n (β i + offs n k (ρ i))); rw [zp_fz hn0]
      push_cast; ring
  have hCabs : ∀ i, Cg home c 0 i = Uset n k (home i + (β i : ZMod n)) := by
    intro i
    obtain ⟨hcard, himg⟩ := cset_spec (n := n) (k := k) (Uset n k (β i : ZMod n))
      (Uset_card_le _)
    rw [Cg, hdep0]; simp only [depSt]
    rw [mkSeen_val hcard, himg, Uset_shift]
  set U := Uset n k (home i0 + (β i0 : ZMod n)) with hUdef
  have hC0 : ∀ i, Cg home c 0 i = U := fun i => (hCabs i).trans (hU i i0)
  have hDU : ∀ i, D i ∈ U := by
    intro i
    rw [hUdef, ← hU i i0]; unfold Uset
    exact Finset.mem_image.mpr ⟨ρ i, Finset.mem_range.mpr (hρ i), (hDd i).symm⟩
  have hDinj : Function.Injective D := by
    intro a b hab; rw [hDd, hDd] at hab; exact hD hab
  have P := g_phases hc hn D U (Uset_card_le _) hDU hD0 hC0
  obtain ⟨x, C, hCc, hinv⟩ := P (nSub k) le_rfl
  have hC1 : C.card ≤ 1 := hCc.trans (csz_final k)
  have hlast := g_last hc D (fun i => (hinv i).1)
  set s₀ := 3 * n + nSub k * n with hs₀
  have hfr := g_frozen_all hc (s₀ + 1) (fun i => (hlast i).1)
  have hTend : Tend n k - 3 * n = s₀ + 1 := by rw [hs₀]; unfold Tend T2; omega
  have uniq : ∀ i i', (c s₀).pos i ≠ D i → (c s₀).pos i' ≠ D i' → i = i' := fun i i' hi hi' =>
    hDinj (Finset.card_le_one.mp hC1 _ ((hinv i).2 hi).2.2 _ ((hinv i').2 hi').2.2)
  have hposT : ∀ t, s₀ + 1 ≤ t → ∀ i, (c t).pos i = (c s₀).pos i := fun t ht i =>
    ((hfr t ht i).2).trans (hlast i).2
  refine ⟨fun t ht => ?_, fun t => ?_⟩
  · rw [hTend] at ht
    refine ⟨?_, fun i => (hfr t ht i).1⟩
    have hU' : UniformSet n k U := uniform_Uset (by omega) hkn _
    by_cases hex : ∃ i₀, (c s₀).pos i₀ ≠ D i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      have hset : ∀ i, i ≠ i₀ → (c t).pos i = D i := by
        intro i hi; rw [hposT t ht i]; by_contra h; exact hi (uniq i i₀ h hi₀)
      exact ⟨i₀, U, hU', fun i hi => by rw [hset i hi]; exact hDU i,
        fun i j hi hj hij => hDinj (by rw [← hset i hi, ← hset j hj]; exact hij)⟩
    · push Not at hex
      have hset : ∀ i, (c t).pos i = D i := fun i => (hposT t ht i).trans (hex i)
      exact ⟨i0, U, hU', fun i _ => by rw [hset i]; exact hDU i,
        fun i j _ _ hij => hDinj (by rw [← hset i, ← hset j]; exact hij)⟩
  · show ∑ s ∈ Finset.range t, mvs c s ≤ _
    have hzero : ∀ s, s₀ ≤ s → mvs c s = 0 := by
      intro s hs
      unfold mvs
      apply Finset.sum_eq_zero; intro i _
      suffices hq : (c (s + 1)).pos i = (c s).pos i by simp [hq]
      rcases Nat.eq_or_lt_of_le hs with h | h
      · rw [← h]; exact (hlast i).2
      · rw [hposT (s + 1) (by omega) i, hposT s h i]
    have hsub : ∀ m ≤ nSub k, ∑ x ∈ Finset.range (m * n), mvs c (3 * n + x) ≤
        n * ∑ j ∈ Finset.range m, csz k j := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, Nat.mul_add]
        have h1 := ih (by omega)
        obtain ⟨xm, Cm, hCm, hinvm⟩ := P m (by omega)
        have h2 : ∑ x ∈ Finset.range n, mvs c (3 * n + (m * n + x)) ≤ n * csz k m := by
          calc _ ≤ ∑ x ∈ Finset.range n, csz k m := Finset.sum_le_sum fun x _ =>
                (mvs_le_of hc D hDinj (3 * n + m * n) Cm (fun i => (hinvm i).1)
                  (fun i hi => ((hinvm i).2 hi).2.2) _ (by omega)).trans hCm
            _ = n * csz k m := by simp
        omega
    have hnk : nSub k ≤ k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have hA : ∑ s ∈ Finset.range t, mvs c s ≤ ∑ s ∈ Finset.range (s₀ + t), mvs c s :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left t s₀))
    rw [Finset.sum_range_add] at hA
    have hB : ∑ x ∈ Finset.range t, mvs c (s₀ + x) = 0 :=
      Finset.sum_eq_zero fun x _ => hzero _ (by omega)
    have hC : ∑ s ∈ Finset.range s₀, mvs c s ≤
        3 * (n * k) + n * ∑ j ∈ Finset.range (nSub k), csz k j := by
      rw [hs₀, Finset.sum_range_add]
      have h1 : ∑ s ∈ Finset.range (3 * n), mvs c s ≤ 3 * (n * k) := by
        calc _ ≤ ∑ s ∈ Finset.range (3 * n), k := Finset.sum_le_sum fun s _ => mvs_le_k c s
          _ = 3 * (n * k) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      have h2 := hsub (nSub k) le_rfl
      omega
    have hD' := csz_sum k (nSub k)
    have hE : n * ∑ j ∈ Finset.range (nSub k), csz k j ≤ n * (4 * k) :=
      Nat.mul_le_mul_left n (by omega)
    have hE' : n * (4 * k) = 4 * (n * k) := by ring
    have hkn' : k * n = n * k := Nat.mul_comm _ _
    omega

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Deploy
