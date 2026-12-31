module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingF2fUnknown
public import MobilityMatters.Survey.GrayHoleExploration.RingUnknownFive

@[expose] public section

/-!
# Five agents that talk only when they meet explore a ring of unknown size (hub task #6265)

One protocol for five agents at one home, without marks on the nodes and without knowledge of the size,
explores every oriented ring with `n ≥ 3` nodes and a Byzantine black hole perpetually.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Bhattacharya2026GrayHole] Thm 7 p. 34 (five honest agents, `n` unknown) | `ring_f2f_unknown_five` | PROVED (the row; the second run differs from Algorithm 6, see below) |
| the protocol and its proof (Algorithm 6 changed; Lemmas 9 to 12) | `RingUnknownFive.explores` | PROVED (shared with the whiteboard row, `RingUnknownFive.lean`) |
| agents that meet tell each other their states | `proto`, `ctx` | DEFINED, PROVED |
| necessity of five agents (Thm 6) | none | not in this file (hub task #6264) |

## The protocol

`RingUnknownFive.lean` describes it: a first run with the tight chain and, once an agent is lost, a second
run in the other direction.  Here a step of that file is one round.

## Declared deviations

* **The home is not recognised.**  In the source the nodes are "anonymous except for the home node"
  (Sect. 1.1, p. 3).  The view of the engine `Assemble/GrayHole.lean` has no such flag, so here the
  agents know the home only by an agent that waits there.  Algorithm 6 sends all three agents that may be
  left into the second run; its last agent can then have two candidates and no way to find the home.
  The second run in `RingUnknownFive.lean` keeps one agent at the home instead.  The model of the row is
  thus weaker for the agents than that of the source, and the upper bound proved here is not weaker than
  Theorem 7.
* In the first run agent 0 does not relay what it finds out; agents 1 and 2 find out enough themselves.
* Agents tell each other their whole state when they meet.  The memory is not bounded, as in the source;
  the row asks only for a finite bound.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingF2fUnknownUpper

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords
open MobilityMatters.Survey.GrayHoleExploration.RingUnknownFive

set_option linter.unusedSectionVars false

/-! ## The protocol with messages -/

/-- The state of agent `j`, if it is at the node (an agent tells its state). -/
def seen (v : View) (j : ℕ) : Option Q :=
  (v.mates.find? fun p => decide (p.1 = j)).map fun p => dec p.2

/-- **The protocol**, the same for every size of the ring. -/
def proto : Proto where
  init i := enc (if i ≤ 2 then .pre i else .wait i)
  say s := s
  act s v := (enc (rule (dec s) (seen v)).1, ⟨(rule (dec s) (seen v)).2, none, .keep⟩)

section Run

variable {n D : ℕ} [NeZero n] {E : Env n D 5} {c0 : Config n 5} {H : ℕ}

/-- The run of the engine; a step is one round. -/
def sys (E : Env n D 5) (c0 : Config n 5) (hB : E.B = ∅) : Sys n where
  g := E.g
  pos t i := (E.run c0 t).pos i
  alive t i := (E.run c0 t).alive i = true
  st t i := dec ((E.run c0 t).state i)
  Up t i := E.up t (E.run c0 t) i = true
  ActE t := E.active t = true
  ActS t := E.active t = true
  act_mono := id
  up_alive h := ((up_iff hB).1 h).1
  up_prev h := ((round_alive hB).1 h).1

/-- An agent sees the states of the acting agents at its node. -/
theorem seen_eq (hB : E.B = ∅) (hP : E.P = proto) (t : ℕ) (i : Fin 5) :
    seen (E.view t (E.run c0 t) i) = (sys E c0 hB).see t i := by
  have hm : ∀ p, p ∈ E.mates t (E.run c0 t) i ↔ ∃ j, j ≠ i ∧ E.up t (E.run c0 t) j = true ∧
      (E.run c0 t).pos j = (E.run c0 t).pos i ∧ p = (j.val, (E.run c0 t).state j) := by
    intro p
    unfold Env.mates
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨j, -, hj⟩
      split_ifs at hj with hc
      refine ⟨j, hc.1, hc.2.1, hc.2.2, ?_⟩
      simpa [Env.sayOf, hB, hP, proto, eq_comm] using hj
    · rintro ⟨j, h1, h2, h3, rfl⟩
      refine ⟨j, List.mem_finRange j, ?_⟩
      rw [ite_eq_left ⟨h1, h2, h3⟩]
      simp [Env.sayOf, hB, hP, proto]
  funext j
  by_cases h : ∃ a : Fin 5, a.val = j ∧ a ≠ i ∧ E.up t (E.run c0 t) a = true ∧
      (E.run c0 t).pos a = (E.run c0 t).pos i
  · obtain ⟨a, rfl, h1, h2, h3⟩ := h
    rw [see_some (E := sys E c0 hB) h1 h2 h3]
    refine find_some ⟨_, (hm _).2 ⟨a, h1, h2, h3, rfl⟩, by simp⟩ fun p hp hpa => ?_
    obtain ⟨b, -, -, -, rfl⟩ := (hm p).1 hp
    obtain rfl : b = a := Fin.ext (by simpa using hpa)
    rfl
  · rw [see_none (E := sys E c0 hB) fun a h1 h2 h3 h4 => h ⟨a, h1, h2, h3, h4⟩]
    refine find_none fun p hp hpa => ?_
    obtain ⟨b, h1, h2, h3, rfl⟩ := (hm p).1 hp
    exact h ⟨b, by simpa using hpa, h1, h2, h3⟩

/-- The run follows the rule of the shared protocol. -/
theorem ctx (hB : E.B = ∅) (hP : E.P = proto) (hn : 3 ≤ n) (hr : OrientedRing E.G)
    (alive0 : ∀ i, c0.alive i = true)
    (st0 : ∀ i, c0.state i = enc (if i.val ≤ 2 then .pre i.val else .wait i.val))
    (pos0 : ∀ i, c0.pos i = nd H 0) (safe : (nd H 0 : Fin n) ≠ E.g) :
    RingUnknownFive.Ctx (sys E c0 hB) H where
  hn := hn
  start i := ⟨alive0 i, (congrArg dec (st0 i)).trans (dec_enc _), pos0 i⟩
  safe := safe
  up_or {t i} h := by
    by_cases hu : E.up t (E.run c0 t) i = true
    · exact .inl hu
    · refine .inr ⟨hu, ?_⟩
      by_contra hc
      exact hu ((up_iff hB).2 ⟨h, hc⟩)
  not_act h hp ha := ((up_iff hB).1 h).2 ⟨ha, hp⟩
  not_act_prev h hp ha := ((round_alive hB).1 h).2 ⟨ha, hp⟩
  step {t i q q' a z z'} h hu hrl hz := by
    obtain ⟨-, h2, h3⟩ := h
    have h2 : dec ((E.run c0 t).state i) = q := h2
    have h3 : (E.run c0 t).pos i = nd H z := h3
    have hres : E.res t (E.run c0 t) i = (enc q', ⟨a, none, .keep⟩) := by
      unfold Env.res
      rw [hP]
      show (enc (rule (dec ((E.run c0 t).state i)) (seen (E.view t (E.run c0 t) i))).1,
        (⟨(rule (dec ((E.run c0 t).state i)) (seen (E.view t (E.run c0 t) i))).2, none, .keep⟩ :
          Action)) = _
      rw [seen_eq hB hP, h2, hrl]
    have hp : (E.run c0 (t + 1)).pos i = nd H z' := by
      refine (round_pos_move hB hu).trans ?_
      rw [hres, h3]
      exact leads_move hr hz _
    have hs : dec ((E.run c0 (t + 1)).state i) = q' := by
      rw [show (E.run c0 (t + 1)).state i = _ from round_state hB hu, hres]
      exact dec_enc q'
    by_cases hal : (E.run c0 (t + 1)).alive i = true
    · exact .inl ⟨hal, hs, hp⟩
    · refine .inr ⟨fun hh => hal ((up_iff hB).1 hh).1, ?_⟩
      by_contra hc
      exact hal ((round_alive hB).2 ⟨hu, fun hh => hc ⟨hh.1, hp.symm.trans hh.2⟩⟩)

end Run

/-! ## The row -/

/-- The protocol solves every instance with five agents at one home. -/
theorem solves {axes : GHAxes} (hT : axes.topology = .ring) (hf : axes.faults = .none)
    (hi : axes.initial = .rooted) (htg : axes.target = none) (w : GHInst)
    (hw : Fits axes w) (hk : w.k = 5) : SolvesW axes proto w := by
  obtain ⟨n, D, G, nl, conn, h, g, hgh, k, f, start, safe⟩ := w
  simp only at hk
  subst hk
  obtain ⟨hfit, hf0, hroot⟩ := hw
  rw [hT] at hfit
  have hring : OrientedRing G := hfit
  have hn : 3 ≤ n := hring.1
  have : NeZero n := ⟨by omega⟩
  have hf0' : f = 0 := hf0 hf
  have hst : ∀ i, start i = h := hroot hi
  intro ha B adv hB
  have hB0 : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hf0' ▸ hB))
  have h00 : (nd h.val 0 : Fin n) = h :=
    Fin.ext (by show (h.val + 0) % n = _; rw [Nat.add_zero, Nat.mod_eq_of_lt h.isLt])
  have C : RingUnknownFive.Ctx (sys ⟨G, g, axes.hole, axes.marking, proto, B, adv, ha⟩
      (initConfig axes.marking axes.pebbles proto h start) hB0) h.val :=
    ctx hB0 rfl hn hring (fun _ => rfl) (fun _ => rfl) (fun i => (hst i).trans h00.symm)
      (by rw [h00]; exact Ne.symm hgh)
  show GoalMet axes.target G g h _
  rw [htg]
  intro y hy T
  obtain ⟨t, ht, i, h1, h2⟩ := explores C y (reach_ne hy (Ne.symm hgh)) T
  exact ⟨t, ht, i, by simp [hB0], h1, h2⟩

/-- **[Bhattacharya2026GrayHole] Theorem 7**: five agents that talk only when they meet explore every
ring of unknown size. -/
theorem ring_f2f_unknown_five :
    Claims.gray_hole_exploration.obligation_Bhattacharya2026GrayHole_ring_f2f_unknown_0_at_model :=
  ⟨(⟨0, 5, 0, proto⟩ : GHAlgo), fun _ => le_rfl, trivial, trivial, trivial,
    ⟨⟨inst5, ring_oriented (n := 3) le_rfl, fun _ => rfl, fun _ _ => rfl⟩,
      ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩,
    fun w hadm => solves (axes := axes_ring_f2f_unknown) rfl rfl rfl rfl w.1 w.2 hadm.1⟩

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingF2fUnknownUpper
