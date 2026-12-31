module

public import MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver

@[expose] public section

/-!
# Theorem 4 of [Shibata2022Almost] for agents that know only `n`

`DynamicSolver.dyn` is run with the model's `n` **and** `k`. Theorem 4 of [Shibata2022Almost]
gives its agents `n` only: they learn `k` at the end of the selection phase, "by counting
tokens" when they have toured the ring, and "by counting the agents on their node" when
missing edges have piled them all on one node (Algorithm 1, lines 11-13 and 19-21).

This file gives the algorithm `dynN`, which knows `n` only (its states, its initial state and
its step do not depend on `k`; `dynN.knowing .size = dynN`), and proves it correct with the
bounds of Theorem 4, in the model whose agents know `n` only (`Assemble.UniformDeployment
.assembleK _ .size _`, without the team of one agent, as the source).

## The algorithm

A state of `dynN` is a pair `⟨K, s⟩` of a **team bound** `K ≤ n` and a state `s : St n K` of
`dyn`. It starts with `K = n` (every team has at most `n` agents) in `dyn`'s initial state, and
runs `dyn`'s program with the team `K`. In the **decision** round (the round `3n`, the last of
the selection phase) it **learns the team**: if it has made at least `n` clockwise moves, `k` is
the number of token offsets it recorded (`learnK`: it toured the ring, and recorded every token
once); otherwise all agents are on its node (`DynamicSelection.coalesce_after_three_n`), and
`k` is the number of agents it sees there. It then sets `K := k` and continues as `dyn` with
the team `k`.

## The proof: a simulation

On every instance with `k ≥ 2` agents, against every adversary, the run of `dynN` follows the
run of `dyn` against the adversary that removes the same edges (`advD`): the agents are on the
same nodes, were blocked in the same activations, and the state of `dyn` is the state of `dynN`
read with the team `k` (`rsz`), as long as the selection phase lasts and after it
(`sim`). In the selection phase the team bound only bounds the clock and the recorded set, and
the recorded set is a set of token offsets, of at most `k` elements (`Solver.Srel_card`); in the
decision round the learned team is `k` (`learnK_eq`). Correctness and time follow from
`DynamicSolver.dyn_done`.

**Memory.** The states of `dynN` that occur on an instance with `k` agents are, in the selection
phase, states with `K = n`, a clock and a move count at most `3n` and a recorded set of at most
`k` offsets, and afterwards states with `K = k`; reading them with the team `k` and the phase
bit is injective on them (`good_inj`). So at most `2 |St n k|` states occur, and the memory is
at most `13 k log₂ n + 14` bits (`dynN_bits_le`).
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolverN

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Places
open MobilityMatters.Survey.UniformDeploymentGraphs.Solver (Seen Srel insertG Srel_card
  image_Srel)
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSelection
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver

/-! ## Reading a state with another team bound -/

/-- The state `s`, read with the team bound `k₂`: the clock and the move count clamped, the
sets kept if they fit. -/
def rsz {n k₁ : ℕ} (k₂ : ℕ) (s : St n k₁) : St n k₂ :=
  ⟨s.ph, clampT n k₂ s.τ.val, clampT n k₂ s.m.val, s.pp, s.dst, mkSeen s.S.1, mkSeen s.C.1,
    s.dir, s.pend⟩

theorem clampT_self {n k : ℕ} (x : Fin (Tb n k)) : clampT n k x.val = x :=
  Fin.ext (clampT_val _ x.2)

theorem mkSeen_self {n k : ℕ} (S : Seen n k) : (mkSeen S.1 : Seen n k) = S :=
  Subtype.ext (mkSeen_val S.2)

@[simp] theorem rsz_self {n k : ℕ} (s : St n k) : rsz k s = s := by
  cases s; simp only [rsz, clampT_self, mkSeen_self]

@[simp] theorem rsz_ph {n k₁ : ℕ} (k₂ : ℕ) (s : St n k₁) : (rsz k₂ s).ph = s.ph := rfl

/-! ## The program -/

/-- A state of `dynN`: a team bound `K ≤ n` and a state of `dyn` for it. -/
abbrev NSt (n : ℕ) : Type := Σ K : Fin (n + 1), St n K

/-- **The learned team**: the number of recorded token offsets after a tour of the ring, the
number of agents on the node otherwise. -/
noncomputable def learnK {n k : ℕ} (a : St n k) (v : View) : ℕ :=
  if n ≤ a.m.val then (recS a v).1.card else v.agents

/-- A team bound, capped at `n`. -/
def capK (n K : ℕ) : Fin (n + 1) := ⟨min K n, by omega⟩

/-- **The program** of `dynN`: absorb the last move; in the decision round, learn the team and
act as `dyn` with it; otherwise act as `dyn` with the current team bound. -/
noncomputable def nstep (n : ℕ) (x : NSt n) (v : View) : NSt n × Move :=
  if (absorb x.2 v.blocked).ph = .sel ∧ ¬ (absorb x.2 v.blocked).τ.val < 3 * n then
    (⟨capK n (learnK (absorb x.2 v.blocked) v),
        (act n _ (rsz _ (absorb x.2 v.blocked)) v).1⟩,
      (act n (capK n (learnK (absorb x.2 v.blocked) v)) (rsz _ (absorb x.2 v.blocked)) v).2)
  else (⟨x.1, (act n x.1 (absorb x.2 v.blocked) v).1⟩, (act n x.1 (absorb x.2 v.blocked) v).2)

theorem nstep_learn {n : ℕ} (x : NSt n) (v : View)
    (h : (absorb x.2 v.blocked).ph = .sel ∧ ¬ (absorb x.2 v.blocked).τ.val < 3 * n) :
    nstep n x v = (⟨capK n (learnK (absorb x.2 v.blocked) v),
        (act n _ (rsz _ (absorb x.2 v.blocked)) v).1⟩,
      (act n (capK n (learnK (absorb x.2 v.blocked) v)) (rsz _ (absorb x.2 v.blocked)) v).2) := by
  unfold nstep; split_ifs; rfl

theorem nstep_run {n : ℕ} (x : NSt n) (v : View)
    (h : ¬ ((absorb x.2 v.blocked).ph = .sel ∧ ¬ (absorb x.2 v.blocked).τ.val < 3 * n)) :
    nstep n x v =
      (⟨x.1, (act n x.1 (absorb x.2 v.blocked) v).1⟩, (act n x.1 (absorb x.2 v.blocked) v).2) := by
  unfold nstep; split_ifs; rfl

/-- The initial state: the team bound `n`, the initial state of `dyn` for it. -/
def initN (n : ℕ) : NSt n := ⟨⟨n, by omega⟩, initSt n n⟩

/-- **The algorithm** for agents that know `n` only: nothing depends on `k`. -/
noncomputable def dynN : UAlgorithm where
  states n _ := Fintype.card (NSt n)
  init n _ := Fintype.equivFin _ (initN n)
  halted n _ s := decide (((Fintype.equivFin (NSt n)).symm s).2.ph = .done)
  step n _ s v :=
    ((Fintype.equivFin _) (nstep n ((Fintype.equivFin (NSt n)).symm s) v).1,
      (nstep n ((Fintype.equivFin (NSt n)).symm s) v).2)

/-- **`dynN` knows `n` only**: run by agents that know only `n`, it is itself. -/
theorem dynN_knowing : dynN.knowing .size = dynN := rfl

/-! ## One step, compared -/

section Local

variable {n : ℕ}

theorem Tb_gt' (n k : ℕ) : 3 * n + 1 < Tb n k := by have := Tb_gt n k; omega

/-- Absorbing commutes with the change of team bound, while the move count is small. -/
theorem absorb_rsz {k₁ : ℕ} (k₂ : ℕ) (s : St n k₁) (bl : Bool) (hm : s.m.val ≤ 3 * n) :
    absorb (rsz k₂ s) bl = rsz k₂ (absorb s bl) := by
  have h1 := Tb_gt' n k₁
  have h2 := Tb_gt' n k₂
  unfold absorb
  by_cases hb : bl = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rcases hp : s.pend with _ | _ | _
    · simp [rsz, hp]
    · simp only [rsz, hp]
      congr 1
      rw [clampT_val _ (by omega), clampT_val _ (by omega)]
    · simp [rsz, hp]

theorem absorb_m_le {k : ℕ} (s : St n k) (bl : Bool) (hm : s.m.val + 1 < Tb n k) :
    (absorb s bl).m.val ≤ s.m.val + 1 := by
  unfold absorb
  split_ifs
  · omega
  · rcases s.pend with _ | _ | _
    · simp
    · simp only; rw [clampT_val _ hm]
    · simp

/-- A program step with team bound `K = k` is the step with `k`. -/
theorem act_rsz_eq {k₁ : ℕ} (K k : ℕ) (h : K = k) (a : St n k₁) (v : View) :
    rsz k (act n K (rsz K a) v).1 = (act n k (rsz k a) v).1 ∧
      (act n K (rsz K a) v).2 = (act n k (rsz k a) v).2 := by
  subst h; simp

/-- After the selection phase a step stays out of it. -/
theorem act_ph_ne_sel {k : ℕ} (s : St n k) (v : View) (h : s.ph ≠ .sel) :
    (act n k s v).1.ph ≠ .sel := by
  unfold act
  rcases hph : s.ph with _ | _ | _
  · exact absurd hph h
  · simp only; split_ifs <;> simp
  · simp only; rw [hph]; simp

/-- **The selection step, compared**: with team bounds `K` (as large as `n`) and `k`, when the
recorded set after the step is the same set `X` of at most `k` offsets. -/
theorem sel_step_rsz {K k : ℕ} (a : St n K) (v : View) (hph : a.ph = .sel)
    (hτ : a.τ.val < 3 * n) (X : Finset (Fin n)) (hX : X.card ≤ k)
    (h1 : (recS a v).1 = X) (h2 : (recS (rsz k a) v).1 = X) :
    rsz k (act n K a v).1 = (act n k (rsz k a) v).1 ∧ (act n K a v).2 = (act n k (rsz k a) v).2 ∧
      (act n K a v).2 = .cw ∧ (act n K a v).1.ph = .sel ∧
      (act n K a v).1.τ.val = a.τ.val + 1 ∧ (act n K a v).1.m = a.m ∧
      (act n K a v).1.S.1 = X ∧ (act n K a v).1.C = a.C := by
  have hK := Tb_gt' n K
  have hk := Tb_gt' n k
  have hph' : (rsz k a).ph = .sel := hph
  have hτ' : (rsz k a).τ.val < 3 * n := by
    show (clampT n k a.τ.val).val < 3 * n; rw [clampT_val _ (by omega)]; exact hτ
  rw [act_sel a v hph hτ, act_sel (rsz k a) v hph' hτ']
  refine ⟨?_, rfl, rfl, hph, clampT_val _ (by omega), rfl, h1, rfl⟩
  simp only [rsz]
  congr 1
  · apply Fin.ext
    rw [clampT_val _ (by rw [clampT_val _ (by omega)]; omega), clampT_val _ (by omega),
      clampT_val _ (by rw [clampT_val _ (by omega)]; omega), clampT_val _ (by omega)]
  · apply Subtype.ext
    show (mkSeen (recS a v).1 : Seen n k).1 = (recS (rsz k a) v).1
    rw [h2, mkSeen_val (by rw [h1]; exact hX), h1]

/-- The decision step with a team bound read back. -/
theorem act_absorb_rsz_eq (K k : ℕ) (h : K = k) (y : St n K) (bl : Bool) (v : View) :
    (act n k (absorb (rsz k y) bl) v).1 = rsz k (act n K (absorb y bl) v).1 ∧
      (act n k (absorb (rsz k y) bl) v).2 = (act n K (absorb y bl) v).2 := by
  subst h; simp

/-- A whole token set, recorded: its offsets are as many as its tokens. -/
theorem card_Srel_n [NeZero n] (H : Finset (ZMod n)) (h : ZMod n) :
    (Srel H h n).card = H.card := by
  calc (Srel H h n).card = ((Srel H h n).image zv).card :=
        (Finset.card_image_of_injective _ zv_injective).symm
    _ = (rot h H).card := by rw [← Solver.image_Srel (H := H) (h := h)]; rfl
    _ = H.card := Finset.card_image_of_injective _ (sub_left_injective)

end Local

/-! ## The run of `dynN`, one step at a time -/

section RunN

variable (w : UInstance) (sch : USchedule w.k) (advN : UAdversary dynN w.n w.k)

/-- The configuration of `dynN` at time `t`. -/
noncomputable abbrev cfN (t : ℕ) : Conf w.n w.k (Fin (dynN.states w.n w.k)) :=
  run dynN .undirected w sch advN t

/-- The decoded state of agent `i` at time `t`. -/
noncomputable def decN (t : ℕ) (i : Fin w.k) : NSt w.n :=
  (Fintype.equivFin (NSt w.n)).symm ((cfN w sch advN t).st i)

theorem decN_zero (i : Fin w.k) : decN w sch advN 0 i = initN w.n := by
  simp [decN, cfN, run, initConf, dynN]

theorem haltedN_eq (t : ℕ) (i : Fin w.k) :
    dynN.halted w.n w.k ((cfN w sch advN t).st i) = decide ((decN w sch advN t i).2.ph = .done) :=
  rfl

theorem stepN_frozen (t : ℕ) (i : Fin w.k) (h : (decN w sch advN t i).2.ph = .done) :
    decN w sch advN (t + 1) i = decN w sch advN t i ∧
      (cfN w sch advN (t + 1)).pos i = (cfN w sch advN t).pos i ∧
      (cfN w sch advN (t + 1)).blocked i = (cfN w sch advN t).blocked i := by
  have hh : dynN.halted w.n w.k ((cfN w sch advN t).st i) = true := by
    rw [haltedN_eq, h]; rfl
  simp only [decN, cfN, run, Conf.next]
  simp only [cfN] at hh
  simp [hh]

theorem stepN_live (t : ℕ) (i : Fin w.k) (hs : sch t i = true)
    (h : (decN w sch advN t i).2.ph ≠ .done) :
    decN w sch advN (t + 1) i =
        (nstep w.n (decN w sch advN t i) (viewOf w.start (cfN w sch advN t) i)).1 ∧
      (cfN w sch advN (t + 1)).pos i = moveResult .undirected (advN t (cfN w sch advN t))
        ((cfN w sch advN t).pos i)
        (nstep w.n (decN w sch advN t i) (viewOf w.start (cfN w sch advN t) i)).2 ∧
      (cfN w sch advN (t + 1)).blocked i =
        decide ((nstep w.n (decN w sch advN t i) (viewOf w.start (cfN w sch advN t) i)).2 ≠
            .stay ∧
          moveResult .undirected (advN t (cfN w sch advN t)) ((cfN w sch advN t).pos i)
            (nstep w.n (decN w sch advN t i) (viewOf w.start (cfN w sch advN t) i)).2 =
            (cfN w sch advN t).pos i) := by
  have hh : dynN.halted w.n w.k ((cfN w sch advN t).st i) = false := by
    rw [haltedN_eq]; simpa using h
  simp only [cfN] at hh
  simp only [decN, cfN, run, Conf.next, hs, hh, Bool.not_false, Bool.true_and, ite_true]
  refine ⟨?_, rfl, rfl⟩
  simp [dynN]

/-- **The adversary of `dyn` that removes the edges `advN` removes** in the run of `dynN`. -/
noncomputable def advD : UAdversary dyn w.n w.k := fun t _ => advN t (cfN w sch advN t)

end RunN

/-! ## The simulation -/

/-- **The simulation invariant** at time `t`: the state of `dyn` is the state of `dynN` read
with the team `k`; after the selection phase the team bound is `k`; during it, the team bound
is `n`, the clock reads `t ≤ 3n`, at most `t` moves are counted, and the sets fit in `k`. -/
def Rel (n k t : ℕ) (x : NSt n) (s : St n k) : Prop :=
  s = rsz k x.2 ∧ ((x.2.ph ≠ .sel ∧ (x.1 : ℕ) = k) ∨
    ((x.1 : ℕ) = n ∧ x.2.ph = .sel ∧ x.2.τ.val = t ∧ t ≤ 3 * n ∧ x.2.m.val ≤ t ∧
      x.2.S.1.card ≤ k ∧ x.2.C.1.card ≤ k))

theorem viewOf_congr {n k : ℕ} {σ σ' : Type} (home : Fin k → ZMod n) (c : Conf n k σ)
    (c' : Conf n k σ') (hp : c.pos = c'.pos) (hb : c.blocked = c'.blocked) (i : Fin k) :
    viewOf home c i = viewOf home c' i := by
  simp [viewOf, hp, hb]

section Sim

variable (w : UInstance) (sch : USchedule w.k) (advN : UAdversary dynN w.n w.k)

/-- The recorded set after the step, in the selection phase of `dyn`. -/
theorem recS_E [NeZero w.n] (adv : UAdversary dyn w.n w.k) (hw : InstanceOk w) (hk2 : 2 ≤ w.k)
    (hsync : ∀ t i, sch t i = true) (t : ℕ) (ht : t ≤ 3 * w.n) (i : Fin w.k) :
    (vw w sch adv t i).token = true ↔
      w.start i + (((E w sch adv t i).m.val : ℕ) : ZMod w.n) ∈ Hs w := by
  obtain ⟨-, -, hm, -, hpos, -, -, hwalk⟩ := sel_inv w sch adv hw hk2 hsync t ht i
  rw [token_iff, hpos, hm]
  have : zp (E w sch adv t i).pp =
      ((progress (ed w sch adv) (w.start i) t : ℕ) : ZMod w.n) := by
    rw [hwalk, walk_eq_add] at hpos
    exact (add_left_cancel hpos).symm
  rw [this]

theorem rsz_init (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) : rsz k (initSt n n) = initSt n k := by
  have h1 := Tb_gt' n k
  have h2 := Tb_gt' n n
  have hc : (clampT n n 0).val = 0 := clampT_val _ (by omega)
  simp only [rsz, initSt, show 2 ≤ n by omega, hk, ↓reduceIte, hc]
  rw [show (mkSeen ∅ : Seen n k) = ⟨∅, by simp⟩ from Subtype.ext (mkSeen_val (by simp))]

/-- **The simulation**: the run of `dynN` follows the run of `dyn` against `advD`. -/
theorem sim [NeZero w.n] (hw : InstanceOk w) (hk2 : 2 ≤ w.k) (hsync : ∀ t i, sch t i = true) :
    ∀ t, (cf w sch (advD w sch advN) t).pos = (cfN w sch advN t).pos ∧
      (cf w sch (advD w sch advN) t).blocked = (cfN w sch advN t).blocked ∧
      ∀ i, Rel w.n w.k t (decN w sch advN t i) (dec w sch (advD w sch advN) t i) := by
  have hn3 : 3 ≤ w.n := hw.1
  have hkn : w.k ≤ w.n := hw.2.2.1
  have hTk := Tb_gt' w.n w.k
  have hTn := Tb_gt' w.n w.n
  intro t
  induction t with
  | zero =>
    refine ⟨rfl, rfl, fun i => ?_⟩
    rw [decN_zero, dec_zero]
    refine ⟨(rsz_init _ _ hn3 hk2).symm, Or.inr ⟨rfl, ?_, ?_, by omega, ?_, ?_, ?_⟩⟩
    · simp [initN, initSt, show 2 ≤ w.n by omega]
    · exact clampT_val _ (by omega)
    · exact (clampT_val _ (by omega)).le
    · simp [initN, initSt]
    · simp [initN, initSt]
  | succ t ih =>
    obtain ⟨hp, hb, hR⟩ := ih
    have key : ∀ i, (cf w sch (advD w sch advN) (t + 1)).pos i = (cfN w sch advN (t + 1)).pos i ∧
        (cf w sch (advD w sch advN) (t + 1)).blocked i = (cfN w sch advN (t + 1)).blocked i ∧
        Rel w.n w.k (t + 1) (decN w sch advN (t + 1) i) (dec w sch (advD w sch advN) (t + 1) i) := by
      intro i
      obtain ⟨hs, hdisj⟩ := hR i
      have hv : vw w sch (advD w sch advN) t i = viewOf w.start (cfN w sch advN t) i :=
        viewOf_congr _ _ _ hp hb i
      by_cases hd : (decN w sch advN t i).2.ph = .done
      · have hd' : (dec w sch (advD w sch advN) t i).ph = .done := by rw [hs]; exact hd
        obtain ⟨d1, d2, d3⟩ := step_frozen w sch (advD w sch advN) t i hd'
        obtain ⟨e1, e2, e3⟩ := stepN_frozen w sch advN t i hd
        refine ⟨by rw [d2, e2, hp], by rw [d3, e3, hb], ?_⟩
        rw [d1, e1]
        refine ⟨hs, ?_⟩
        rcases hdisj with h | h
        · exact Or.inl h
        · rw [h.2.1] at hd; exact absurd hd (by decide)
      · have hd' : (dec w sch (advD w sch advN) t i).ph ≠ .done := by rw [hs]; exact hd
        obtain ⟨d1, d2, d3⟩ := step_live w sch (advD w sch advN) t i (hsync t i) hd'
        obtain ⟨e1, e2, e3⟩ := stepN_live w sch advN t i (hsync t i) hd
        set x := decN w sch advN t i with hx
        set v := viewOf w.start (cfN w sch advN t) i with hvdef
        have hE : E w sch (advD w sch advN) t i = absorb (rsz w.k x.2) v.blocked := by
          rw [E, hs]
          congr 1
          rw [hb, hvdef]; rfl
        suffices loc : (nstep w.n x v).2 = (act w.n w.k (E w sch (advD w sch advN) t i)
            (vw w sch (advD w sch advN) t i)).2 ∧ Rel w.n w.k (t + 1) (nstep w.n x v).1
            (act w.n w.k (E w sch (advD w sch advN) t i) (vw w sch (advD w sch advN) t i)).1 by
          refine ⟨?_, ?_, ?_⟩
          · rw [d2, e2, ← loc.1, hp]; rfl
          · rw [d3, e3, ← loc.1, hp]; rfl
          · rw [d1, e1]; exact loc.2
        rw [hE, hv]
        rcases hdisj with h | h
        · -- after the selection phase: the team bound is `k`
          have hne : ¬ ((absorb x.2 v.blocked).ph = .sel ∧
              ¬ (absorb x.2 v.blocked).τ.val < 3 * w.n) := by
            rw [absorb_ph]; exact fun h' => h.1 h'.1
          obtain ⟨q1, q2⟩ := act_absorb_rsz_eq (n := w.n) x.1 w.k h.2 x.2 v.blocked v
          rw [nstep_run _ _ hne]
          refine ⟨q2.symm, q1, Or.inl ⟨act_ph_ne_sel _ _ (by rw [absorb_ph]; exact h.1), h.2⟩⟩
        · -- the selection phase
          obtain ⟨hK1, hph, hτ, ht3, hm, hSc, hCc⟩ := h
          rw [absorb_rsz _ _ _ (by omega)]
          set a := absorb x.2 v.blocked with ha
          have hEa : E w sch (advD w sch advN) t i = rsz w.k a := by
            rw [hE]; exact absorb_rsz _ _ _ (by omega)
          obtain ⟨-, hτE, hmE, -, -, hS1, hS2, -⟩ :=
            sel_inv w sch (advD w sch advN) hw hk2 hsync t ht3 i
          have haph : a.ph = .sel := by rw [ha, absorb_ph]; exact hph
          have haτ : a.τ.val = t := by rw [ha, absorb_τ]; exact hτ
          have haS : a.S = x.2.S := by rw [ha, absorb_S]
          have ham : a.m.val ≤ t + 1 :=
            (absorb_m_le _ _ (by have := Tb_gt' w.n x.1; omega)).trans (by omega)
          have hEm : (E w sch (advD w sch advN) t i).m.val = a.m.val := by
            rw [hEa]; exact clampT_val _ (by omega)
          have hES : (E w sch (advD w sch advN) t i).S.1 = a.S.1 := by
            rw [hEa]; exact mkSeen_val (by rw [haS]; exact hSc)
          set p := progress (ed w sch (advD w sch advN)) (w.start i) t with hpdef
          have hap : a.m.val = p := by rw [← hEm, hmE]
          have htok : v.token = true ↔ w.start i + ((a.m.val : ℕ) : ZMod w.n) ∈ Hs w := by
            rw [← hv, ← hEm]; exact recS_E w sch _ hw hk2 hsync t ht3 i
          have hHn : (Hs w).card ≤ (x.1 : ℕ) := by rw [Hs_card w hw, hK1]; exact hkn
          have hrecA : (recS a v).1 = Srel (Hs w) (w.start i) (p + 1) := by
            rw [recS, ← hap]
            exact seen_step (Hs w) (w.start i) hHn _ a.S (by rw [hap, ← hES]; exact hS1)
              (by rw [hap, ← hES]; exact hS2) _ htok
          have hrecE : (recS (rsz w.k a) v).1 = Srel (Hs w) (w.start i) (p + 1) := by
            have htok' : v.token = true ↔
                w.start i + (((rsz w.k a).m.val : ℕ) : ZMod w.n) ∈ Hs w := by
              rw [← hEa, hEm]; exact htok
            have hm' : (rsz w.k a).m.val = p := by rw [← hEa, hEm, hap]
            rw [recS, ← hm']
            exact seen_step (Hs w) (w.start i) (Hs_card w hw).le _ (rsz w.k a).S
              (by rw [hm', ← hEa]; exact hS1) (by rw [hm', ← hEa]; exact hS2) _ htok'
          have hX : (Srel (Hs w) (w.start i) (p + 1)).card ≤ w.k :=
            (Srel_card _ _ _).trans (Hs_card w hw).le
          by_cases hlt : t < 3 * w.n
          · -- a selection step
            have hne : ¬ (a.ph = .sel ∧ ¬ a.τ.val < 3 * w.n) := by
              rw [haτ]; exact fun h' => h'.2 hlt
            obtain ⟨q1, q2, -, q4, q5, q6, q7, q8⟩ :=
              sel_step_rsz a v haph (by rw [haτ]; exact hlt) _ hX hrecA hrecE
            rw [nstep_run _ _ hne]
            refine ⟨q2, q1.symm, Or.inr ⟨hK1, q4, by rw [q5, haτ], by omega, ?_, ?_, ?_⟩⟩
            · show (act w.n x.1 a v).1.m.val ≤ t + 1
              rw [q6]; exact ham
            · show (act w.n x.1 a v).1.S.1.card ≤ w.k
              rw [q7]; exact hX
            · show (act w.n x.1 a v).1.C.1.card ≤ w.k
              rw [q8, ha, absorb_C]; exact hCc
          · -- the decision step: the team is learned
            have ht : t = 3 * w.n := by omega
            have hlearn : learnK a v = w.k := by
              unfold learnK
              split_ifs with hnm
              · rw [hrecA, Srel_of_ge _ _ (by omega), card_Srel_n, Hs_card w hw]
              · rw [← hv]
                apply (agents_eq_iff w _ i).mpr
                intro j
                have hwj := (sel_inv w sch (advD w sch advN) hw hk2 hsync t ht3 j).2.2.2.2.2.2.2
                have hwi := (sel_inv w sch (advD w sch advN) hw hk2 hsync t ht3 i).2.2.2.2.2.2.2
                rw [hwj, hwi, ht]
                rw [ht] at hpdef
                exact (coalesce_after_three_n (by omega) _ (w.start i) (w.start j)
                  (by rw [← hpdef, ← hap]; omega)).symm
            have hK : ((capK w.n (learnK a v) : Fin (w.n + 1)) : ℕ) = w.k := by
              simp only [capK, hlearn]; omega
            have hcond : a.ph = .sel ∧ ¬ a.τ.val < 3 * w.n := ⟨haph, by rw [haτ]; exact hlt⟩
            obtain ⟨q1, q2⟩ := act_rsz_eq (n := w.n) _ w.k hK a v
            have hdep : (act w.n w.k (rsz w.k a) v).1.ph = .dep := by
              have hτ' : ¬ (rsz w.k a).τ.val < 3 * w.n := by
                show ¬ (clampT w.n w.k a.τ.val).val < 3 * w.n
                rw [clampT_val _ (by omega)]; exact hcond.2
              rw [act_decide (rsz w.k a) v haph hτ']
            rw [nstep_learn _ _ hcond]
            refine ⟨q2, q1.symm, Or.inl ⟨?_, hK⟩⟩
            show (act w.n _ (rsz _ a) v).1.ph ≠ .sel
            rw [← rsz_ph w.k, q1, hdep]; decide
    exact ⟨funext fun i => (key i).1, funext fun i => (key i).2.1, fun i => (key i).2.2⟩

end Sim

/-! ## Correctness and time -/

section Results

/-- **Correctness**: on every well-formed instance with at least two agents, under the
synchronous schedule and every adversary, the goal holds from round `doneTime n k` on (the time
of `dyn`). -/
theorem dynN_done (ax : UDAxes) (hsync : ax.timing = .sync) (hdir : ax.direction = .undirected)
    (hgoal : ax.goal = .almost) (w : UInstance) (hw : InstanceOk w) (hk2 : 2 ≤ w.k)
    (sch : USchedule w.k) (advN : UAdversary dynN w.n w.k) (hsch : SchedOk ax sch) :
    ∀ t, doneTime w.n w.k ≤ t → Done ax dynN w (run dynN ax.direction w sch advN t) := by
  have : NeZero w.n := ⟨by have := hw.1; omega⟩
  have hs : ∀ t i, sch t i = true := by
    intro t i; unfold SchedOk at hsch; rw [hsync] at hsch; exact hsch t i
  intro t ht
  have hD := dyn_done ax hsync hdir hgoal w hw sch (advD w sch advN) hsch t ht
  obtain ⟨hp, -, hR⟩ := sim w sch advN hw hk2 hs t
  rw [hdir] at hD ⊢
  obtain ⟨hdep, hhalt⟩ := hD
  refine ⟨?_, fun i => ?_⟩
  · show Deployed ax.goal (cfN w sch advN t).pos
    rw [← hp]; exact hdep
  · have h1 := hhalt i
    rw [halted_eq, (hR i).1] at h1
    rw [haltedN_eq]; exact h1

/-- **The time bound**: `doneTime n k` rounds, as `dyn`. -/
theorem dynN_timeBound (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (hgoal : ax.goal = .almost) (w : UInstance)
    (hw : InstanceOk w) (hk2 : 2 ≤ w.k) : TimeBound ax dynN w (doneTime w.n w.k) :=
  fun sch adv hsch _ t hR =>
    dynN_done ax hsync hdir hgoal w hw hk2 sch adv hsch t (le_of_roundsBy hw.2.1 sch _ t hR)

/-- **`dynN` solves almost uniform deployment** with at least two agents. -/
theorem dynN_solves (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (hgoal : ax.goal = .almost) (w : UInstance)
    (hw : InstanceOk w) (hk2 : 2 ≤ w.k) : USolves ax dynN w :=
  ⟨hw, fun sch adv hsch _ => ⟨_, dynN_done ax hsync hdir hgoal w hw hk2 sch adv hsch _ le_rfl⟩⟩

theorem dynN_instanceTime_le (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (hgoal : ax.goal = .almost) (w : UInstance)
    (hw : InstanceOk w) (hk2 : 2 ≤ w.k) : instanceTime ax dynN w ≤ doneTime w.n w.k := by
  classical
  have hex : ∃ T, TimeBound ax dynN w T := ⟨_, dynN_timeBound ax hsync hdir hgoal w hw hk2⟩
  unfold instanceTime
  rw [dite_eq_left hex]
  exact Nat.find_min' hex (dynN_timeBound ax hsync hdir hgoal w hw hk2)

end Results

/-! ## Memory: the states that occur -/

section Memory

/-- The states the invariant allows: after the selection phase, team bound `k`; during it, team
bound `n`, clock and move count at most `3n`, sets of at most `k` offsets. -/
def Good (n k : ℕ) (y : NSt n) : Prop :=
  (y.2.ph ≠ .sel ∧ (y.1 : ℕ) = k) ∨
    ((y.1 : ℕ) = n ∧ y.2.ph = .sel ∧ y.2.τ.val ≤ 3 * n ∧ y.2.m.val ≤ 3 * n ∧
      y.2.S.1.card ≤ k ∧ y.2.C.1.card ≤ k)

theorem Rel.good {n k t : ℕ} {x : NSt n} {s : St n k} (h : Rel n k t x s) : Good n k x := by
  rcases h.2 with h | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, by omega, by omega, h6, h7⟩

/-- The reading of a state: its phase bit and its state of `dyn` with the team `k`. -/
def readG (n k : ℕ) (y : NSt n) : Bool × St n k := (decide (y.2.ph = .sel), rsz k y.2)

/-- In the selection phase, a state with small clock, move count and sets is determined by its
reading with the team `k`. -/
theorem rsz_inj_small {n k₁ k : ℕ} (s s' : St n k₁) (hτ : s.τ.val ≤ 3 * n)
    (hτ' : s'.τ.val ≤ 3 * n) (hm : s.m.val ≤ 3 * n) (hm' : s'.m.val ≤ 3 * n)
    (hS : s.S.1.card ≤ k) (hS' : s'.S.1.card ≤ k) (hC : s.C.1.card ≤ k) (hC' : s'.C.1.card ≤ k)
    (h : rsz k s = rsz k s') : s = s' := by
  have hT := Tb_gt' n k
  obtain ⟨ph, τ, m, pp, dst, S, C, dir, pend⟩ := s
  obtain ⟨ph', τ', m', pp', dst', S', C', dir', pend'⟩ := s'
  simp only [rsz, St.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h
  simp only at hτ hτ' hm hm' hS hS' hC hC'
  have eτ : τ = τ' := by
    apply Fin.ext
    have := congrArg Fin.val e2
    rwa [clampT_val _ (by omega), clampT_val _ (by omega)] at this
  have em : m = m' := by
    apply Fin.ext
    have := congrArg Fin.val e3
    rwa [clampT_val _ (by omega), clampT_val _ (by omega)] at this
  have eS : S = S' := by
    apply Subtype.ext
    have := congrArg Subtype.val e6
    rwa [mkSeen_val hS, mkSeen_val hS'] at this
  have eC : C = C' := by
    apply Subtype.ext
    have := congrArg Subtype.val e7
    rwa [mkSeen_val hC, mkSeen_val hC'] at this
  subst e1 eτ em e4 e5 eS eC e8 e9
  rfl

/-- **The reading is injective on the states the invariant allows.** -/
theorem good_inj (n k : ℕ) (y y' : NSt n) (hy : Good n k y) (hy' : Good n k y')
    (h : readG n k y = readG n k y') : y = y' := by
  obtain ⟨⟨a, ha⟩, s⟩ := y
  obtain ⟨⟨b, hb⟩, s'⟩ := y'
  simp only [readG, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨hph, hr⟩ := h
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ <;>
    rcases hy' with ⟨hy1', hy2'⟩ | ⟨hy1', hy2', hy3', hy4', hy5', hy6'⟩
  · simp only at hy2 hy2'
    subst hy2 hy2'
    simp only [rsz_self] at hr
    subst hr
    rfl
  · exact absurd (hph.mpr hy2') hy1
  · exact absurd (hph.mp hy2) hy1'
  · simp only at hy1 hy1'
    subst hy1 hy1'
    rw [rsz_inj_small s s' hy3 hy3' hy4 hy4' hy5 hy5' hy6 hy6' hr]

/-- **Every state that occurs is allowed by the invariant.** -/
theorem occurs_good (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (w : UInstance) (hw : InstanceOk w) (hk2 : 2 ≤ w.k)
    (x : Fin (dynN.states w.n w.k)) (hx : Occurs ax dynN w x) :
    Good w.n w.k ((Fintype.equivFin (NSt w.n)).symm x) := by
  have : NeZero w.n := ⟨by have := hw.1; omega⟩
  obtain ⟨sch, adv, hsch, -, t, i, hst⟩ := hx
  have hs : ∀ t i, sch t i = true := by
    intro t i; unfold SchedOk at hsch; rw [hsync] at hsch; exact hsch t i
  obtain ⟨-, -, hR⟩ := sim w sch adv hw hk2 hs t
  have := (hR i).good
  rw [hdir] at hst
  rwa [decN, cfN, hst] at this

/-- **At most `2 |St n k|` states occur**: twice as many as `dyn` has. -/
theorem dynN_used_le (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (w : UInstance) (hw : InstanceOk w) (hk2 : 2 ≤ w.k) :
    usedStates ax dynN w ≤ 2 * Fintype.card (St w.n w.k) := by
  classical
  unfold usedStates
  let g : {s // Occurs ax dynN w s} → Bool × St w.n w.k :=
    fun s => readG w.n w.k ((Fintype.equivFin (NSt w.n)).symm s.1)
  have hg : Function.Injective g := by
    rintro ⟨s, hs⟩ ⟨s', hs'⟩ h
    apply Subtype.ext
    exact (Fintype.equivFin (NSt w.n)).symm.injective
      (good_inj _ _ _ _ (occurs_good ax hsync hdir w hw hk2 s hs)
        (occurs_good ax hsync hdir w hw hk2 s' hs') h)
  calc Fintype.card {s // Occurs ax dynN w s} ≤ Fintype.card (Bool × St w.n w.k) :=
        Fintype.card_le_of_injective g hg
    _ = 2 * Fintype.card (St w.n w.k) := by simp [Fintype.card_prod]

/-- **The memory**: at most `13 k log₂ n + 14` bits are used, for `n ≥ 3` and `2 ≤ k ≤ n`. -/
theorem dynN_bits_le (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (w : UInstance) (hw : InstanceOk w) (hk2 : 2 ≤ w.k) :
    Nat.clog 2 (usedStates ax dynN w) ≤ 13 * (w.k * Nat.log2 w.n) + 14 := by
  set c := Fintype.card (St w.n w.k) with hc
  have h1 := dynN_used_le ax hsync hdir w hw hk2
  have h2 : Nat.clog 2 c ≤ 13 * (w.k * Nat.log2 w.n) + 13 :=
    dyn_bits_le w.n w.k hw.1 hw.2.1 hw.2.2.1
  have h3 : 2 * c ≤ 2 ^ (Nat.clog 2 c + 1) := by
    rw [pow_succ]; have := Nat.le_pow_clog one_lt_two c; omega
  calc Nat.clog 2 (usedStates ax dynN w) ≤ Nat.clog 2 (2 * c) := Nat.clog_mono_right _ h1
    _ ≤ Nat.clog 2 c + 1 := Nat.clog_le_of_le_pow h3
    _ ≤ 13 * (w.k * Nat.log2 w.n) + 14 := by omega

end Memory

/-! ## The claim over the assembled models -/

/-- **Theorem 4 of [Shibata2022Almost], for agents that know only `n`**, over every assembled
model with synchronous timing, undirected rings and the almost uniform goal, whose agents know
`n` only, without the team of one agent: `dynN`, with memory `O(k log n)` (bits used) and time
at most `C f + C` whenever `n log₂ k ≤ f` on the instances. -/
theorem dynN_claimT_assembled (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (hgoal : ax.goal = .almost) (g : UDGoal)
    (f : UInstance → ℕ) (hf : ∀ w, InstanceOk w → 2 ≤ w.k → w.n * Nat.log2 w.k ≤ f w) :
    ClaimT ((assembleK ax .size g).excluding (teamAtLeast 2)) .finite .finite
      (.bigO fun w => w.k * Nat.log2 w.n) (.bigO f) := by
  classical
  refine ⟨dynN, 0, ⟨Solver.lbInstance 0, ⟨Solver.lbInstance_ok 0, by simp [teamAtLeast]⟩,
    trivial⟩, trivial, ⟨14, fun (w : UInstance) hw => ?_⟩,
    ⟨⟨8, fun (w : UInstance) hw => ?_⟩, fun (w : UInstance) hw =>
      ⟨_, dynN_timeBound ax hsync hdir hgoal w hw.1.1 hw.1.2⟩⟩, fun (w : UInstance) hw =>
      ⟨dynN_solves ax hsync hdir hgoal w hw.1.1 hw.1.2, hw.1.2⟩⟩
  · obtain ⟨⟨hok, hk2⟩, -⟩ := hw
    have hok' : InstanceOk w := hok
    show (if InstanceOk w then Nat.clog 2 (usedStates ax dynN w) else 0) ≤ _
    simp only [hok', ↓reduceIte]
    have := dynN_bits_le ax hsync hdir w hok hk2
    omega
  · obtain ⟨⟨hok, hk2⟩, -⟩ := hw
    have hok' : InstanceOk w := hok
    show (if InstanceOk w then instanceTime ax dynN w else 0) ≤ _
    simp only [hok', ↓reduceIte]
    have h1 := dynN_instanceTime_le ax hsync hdir hgoal w hok hk2
    have h2 := doneTime_le w.n w.k
    have h3 := hf w hok hk2
    nlinarith

end MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolverN
