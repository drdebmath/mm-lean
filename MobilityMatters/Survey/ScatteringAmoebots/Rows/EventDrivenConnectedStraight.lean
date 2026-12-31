module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.EventDrivenConnected

@[expose] public section

/-!
# Scattering under event-driven activation: connected starts and the straight table

`Rows/EventDrivenConnected.lean` leaves 826 tables (`EdcTable`) for the answers of a program to one
contracted neighbour, if it scatters all connected contracted starts, as [Navarra2025Scattering] claims
(Theorem 6, Corollary 2, PDF p. 7) for `model_event_driven`. This file treats one of them, the **straight
table**: every `oneView e` is answered `e + 3`, away from the neighbour, as in Algorithm A of the source
(§4.1, PDF pp. 6-7). It is **not** settled here for all programs. What is proved is that a program with this
table fails on a connected start as soon as it answers one line view sideways and one corner view not
between the two neighbours, whatever it answers to all other views.

* `edcsLineView d`: contracted neighbours in the directions `d` and `d + 3` only. *Sideways* is an answer
  `d + 1`, `d + 2`, `d + 4` or `d + 5`; *along the line* is `d` or `d + 3`.
* `edcsCornerView d`: contracted neighbours in the directions `d` and `d + 2` only. *Between* is `d + 1`.
* `EdcsFails P N`: `P` fails on an admitted, contracted, connected start of at most `N` particles.

| Source | Lean name | Hypotheses | Status |
|---|---|---|---|
| Theorem 6 / Corollary 2 (PDF p. 7), for connected contracted starts only | `EventDrivenConnected.EdcConnectedRow` | | STATED ONLY (open) |
| no statement of the source: a class of programs with the straight table fails | `edcs_straight_fails` | `P (oneView e) = e + 3` for all `e`; `P (edcsLineView d) = d + t` for one `d` and one `t` of `1, 2, 4, 5`; `P (edcsCornerView d') ≠ d' + 1` for one `d'` | PROVED |
| no statement of the source: what is left of the straight table | `edcs_straight_table` | `EdcSolves P 69`; `P (oneView e) = e + 3` for all `e` | PROVED |
| no statement of the source: the same for a witness of `EdcConnectedRow` | `edcs_row_straight` | `P` scatters every admitted connected contracted start; `P (oneView e) = e + 3` for all `e` | PROVED |
| no statement of the source: the hypotheses of `edcs_straight_fails` can be met | `edcs_straight_example` | none | PROVED |
| no statement of the source: an infinite run that need not repeat defeats a program | `edcs_defeats` | `EdcsTrace st ev`; the program answers as `ev` says; `0 < n` | PROVED |
| no statement of the source: a checked certificate defeats a program | `EdcsCert.fails` | `C.check = true`; `C` has a particle; `P (oneView e) = e + 3` for all `e`; `EdcsHas P K` for each group `K` of answers of `C` | PROVED |

**The argument.** All particles look at the start, and the adversary may let each of them keep that first
decision as long as it likes. So of every view with two or three neighbours only one answer matters, and the
frames can be chosen for each particle. Most particles serve as glue: they connect the start, are released
in a suitable order, and come to rest with no neighbour, where they never look again. What remains is
a small group of particles in a loop that is never scattered. Which loop is used depends on the
answers to one expanded neighbour (toward or away from the particle), and all answers to these views and to
three neighbours at 120 degrees are covered (`edcs_core_cases`, `edcs_fork_cases`). In one case (`edcsDrift...`)
the loop moves one node per round, past particles at rest; `EdcsFar` shows that they stay apart
for ever, so the run is infinite without being periodic. A corner view answered by staying or toward
a neighbour fails already on six particles around an empty node (`edcToward22`, `edcToward23`).

**What is a computation.** The 38 certificates were found by a search outside Lean (about 29 CPU-minutes, all
attempts included). Nothing rests on that search: `EdcsCert.check` is evaluated by the kernel
for each certificate, and `EdcsCert.trace` proves that a checked certificate is an admitted run of
`Silbot.EDAtOnce` in which two particles are adjacent again and again.

**Not covered.**
* The straight table with every line view answered along the line or by staying (any mixture of the two over
  the directions). `RowsEventDriven.line_fails` defeats some programs that stay, but it also needs the answers
  to an expanded neighbour.
* The straight table with every corner view answered between the two neighbours.
* So the straight table as a whole is not excluded, and no table of `EdcTable` is excluded as a whole.
* The other 825 tables of `EdcTable`: the uniform turns, the alternating tables, the mixed tables of `e + 2`,
  `e + 3`, `e + 4`, and the tables with sideways answers. Nothing is proved about them here.
* A program that satisfies `EdcSolves P 6`: none is given.
* `EdcConnectedRow` and its negation.
* Other readings of the scheduler: only `Silbot.EDAtOnce` is treated.
* Particles with a common orientation or a common chirality: the frames are chosen by the adversary.
* Whether 69 particles are needed: the number is not claimed sharp.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnectedStraight

open MobilityMatters
open MobilityMatters.Matter (Node dirVec lattice Amp LocalOrientation ConnectedShape)
open MobilityMatters.Assemble.Matter (MatterInstance lineInstance)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenLater
  (Hold CSt act act_surj inv comp inv_left inv_right comp_apply HRel Rel)
open MobilityMatters.Survey.ScatteringAmoebots.RowsEventDriven
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnected

/-! ## Infinite runs that need not be periodic -/

variable {n : ℕ}

/-- The start with the heads `p`, all particles contracted. -/
def edcsWorld (p : Fin n → Node) : MatterInstance :=
  { (lineInstance n) with
    n := n, init := fun i => ⟨p i, none⟩, sources := ∅, colour := fun _ => false }

/-- The run with the events `ev`, with the frames inverse to `τ`. -/
def edcsRun (ev : ℕ → CEv n) (τ : Fin n → LocalOrientation) : Run (Fin n) :=
  ⟨fun t => (ev t).base.toEvent, fun i => inv (τ i)⟩

/-- An infinite sequence of states and events that satisfies every clause of `EDAtOnce` and has two
adjacent particles again and again. -/
structure EdcsTrace (st : ℕ → CSt n) (ev : ℕ → CEv n) : Prop where
  start : ∀ i, (st 0).tl i = none ∧ (st 0).pd i = .none
  inj : ∀ i j, i ≠ j → (st 0).pos i ≠ (st 0).pos j
  step : ∀ t, StepOk (st t) (ev t) (st (t + 1))
  batch : ∀ t, (ev t).isMv = true → (0 < t ∧ (ev (t - 1)).isMv = true) ∨
    ∀ i, (st t).pd i = .none → ¬ (st t).Trig i
  live : ∀ i, (∀ t, (∃ x ≥ t, (ev x).base.toEvent = .look i) ∧
      ∃ x ≥ t, (ev x).base.toEvent = .move i) ∨
    ∀ t, ∃ x ≥ t, (st x).pd i = .none ∧ (st x).tl i = none ∧ ¬ (st x).Trig i
  bad : ∀ t, ∃ x ≥ t, ∃ i j d, (st x).pos j = (st x).pos i + dirVec d

theorem edcs_rel {st : ℕ → CSt n} {ev : ℕ → CEv n} (h : EdcsTrace st ev) {P : Program}
    {τ : Fin n → LocalOrientation} (ha : ∀ t i c r, ev t = .lk i c r → Answers P τ (i, c, r)) (t : ℕ) :
    Rel 0 (st t) ((edcsRun ev τ).state P ⟨false, false⟩ (edcsWorld (st 0).pos).init t) := by
  induction t with
  | zero =>
    intro i
    obtain ⟨a, b⟩ := h.start i
    refine ⟨?_, ?_⟩
    · simp [Run.state, a, edcsWorld]
    · rw [b]; rfl
  | succ t ih => exact step_sound (P := P) (τ := τ) ih (h.step t) (fun i o r he => ha t i o r he)

/-- **Soundness for infinite runs**: the start is admitted, and a program that answers as the events say
does not scatter it. -/
theorem edcs_defeats (hn : 0 < n) {st : ℕ → CSt n} {ev : ℕ → CEv n} (h : EdcsTrace st ev) {P : Program}
    {τ : Fin n → LocalOrientation} (ha : ∀ t i c r, ev t = .lk i c r → Answers P τ (i, c, r)) :
    model_event_driven.admits P (edcsWorld (st 0).pos) ∧
      ¬ model_event_driven.Solves P (edcsWorld (st 0).pos) := by
  have hrel := edcs_rel h ha
  have hev : ∀ t, (edcsRun ev τ).ev t = (ev t).base.toEvent := fun _ => rfl
  have hrest : ∀ i, (∀ t, ∃ x ≥ t, (st x).pd i = .none ∧ (st x).tl i = none ∧ ¬ (st x).Trig i) →
      ∀ t, ∃ x ≥ t,
      ((edcsRun ev τ).state P ⟨false, false⟩ (edcsWorld (st 0).pos).init x).pending i = none ∧
      (((edcsRun ev τ).state P ⟨false, false⟩ (edcsWorld (st 0).pos).init x).shape i).contracted ∧
      ¬ Triggered ((edcsRun ev τ).state P ⟨false, false⟩ (edcsWorld (st 0).pos).init x).shape i := by
    intro i hi t
    obtain ⟨x, hx, a, b, c⟩ := hi t
    exact ⟨x, hx, (pending_none_iff (hrel x) i).2 a, ((hrel x).contracted i).2 b,
      fun q => c ((trig_iff (hrel x) i).1 q)⟩
  have hadm : Admissible eventDrivenReading P (edcsWorld (st 0).pos) (edcsRun ev τ) := by
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t i
      have hp := pending_none_iff (hrel t) i
      have hs := h.step t
      constructor
      · intro he
        rcases Cert.look_of_toEvent ((hev t).symm.trans he) with hq | ⟨c, r, hq⟩
        · rw [hq] at hs; exact hp.2 hs.1
        · rw [hq] at hs; exact hp.2 hs.1
      · intro he hnone
        rw [Cert.move_of_toEvent ((hev t).symm.trans he)] at hs
        exact hs.1 (hp.1 hnone)
    · intro t i he hc
      have hs := h.step t
      rcases Cert.look_of_toEvent ((hev t).symm.trans he) with hq | ⟨c, r, hq⟩
      · rw [hq] at hs; exact absurd (((hrel t).contracted i).1 hc) hs.2.1
      · rw [hq] at hs; exact (hrel t).trig hs.2.2.1
    · intro t j he hb i hi htr
      have hmv := Cert.move_of_toEvent ((hev t).symm.trans he)
      rcases h.batch t (by rw [hmv]; rfl) with ⟨h1, h2⟩ | h
      · rcases hb with hb | hb
        · omega
        cases hq : ev (t - 1) with
        | junk a => rw [hq] at h2; cases h2
        | lk a c r => rw [hq] at h2; cases h2
        | mv a => exact hb a ((hev (t - 1)).trans (by rw [hq]; rfl))
      · exact h i ((pending_none_iff (hrel t) i).1 hi) ((trig_iff (hrel t) i).1 htr)
    · intro t i _ _
      rcases h.live i with h | h
      · obtain ⟨x, hx, hl⟩ := (h t).1
        exact ⟨x, hx, Or.inl hl⟩
      · obtain ⟨x, hx, _, _, hl⟩ := hrest i h t
        exact ⟨x, hx, Or.inr hl⟩
    · intro t i hi hx
      rcases h.live i with h | h
      · exact (h t).1
      · obtain ⟨x, hxt, _, hc, _⟩ := hrest i h t
        by_contra hno
        have := (Run.inactive_between (P := P) (sig := ⟨false, false⟩) (init := (edcsWorld (st 0).pos).init)
          hxt hi fun v h1 _ h3 => hno ⟨v, h1, h3⟩).2
        obtain ⟨w, hw⟩ := hx
        exact absurd (hw.symm.trans ((congrArg Amp.tail this).symm.trans hc)) (by simp)
    · intro t i hi
      rcases h.live i with h | h
      · exact (h t).2
      · obtain ⟨x, hxt, hp, _, _⟩ := hrest i h t
        by_contra hno
        exact Run.held_between (P := P) (sig := ⟨false, false⟩) (init := (edcsWorld (st 0).pos).init)
          hxt hi (fun v h1 _ h3 => hno ⟨v, h1, h3⟩) hp
  refine ⟨⟨hn, trivial, ⟨fun _ => trivial, fun i j hij => ⟨h.inj i j hij, ?_⟩⟩, fun _ => rfl⟩, ?_⟩
  · intro x y h
    simp [edcsWorld, Uses] at h
  · rintro ⟨_, hall⟩
    obtain ⟨T, ⟨hscat, hstab⟩, _⟩ := hall _ hadm
    obtain ⟨x, hx, i₀, j₀, d₀, hbad⟩ := h.bad T
    have hs := hstab x hx
    have mem : ∀ i, (0 : Node) + (st x).pos i ∈
        support ((edcsRun ev τ).state P ⟨false, false⟩ (edcsWorld (st 0).pos).init x).shape :=
      fun i => Or.inl (((hrel x).occ _).2 ⟨i, rfl⟩)
    have m1 := mem i₀
    have m2 := mem j₀
    change support ((edcsRun ev τ).state P ⟨false, false⟩ (edcsWorld (st 0).pos).init x).shape =
      support ((edcsRun ev τ).state P ⟨false, false⟩ (edcsWorld (st 0).pos).init T).shape at hs
    rw [hs] at m1 m2
    exact hscat _ m1 _ m2 ⟨d₀, by rw [hbad, add_assoc]⟩

/-! ## Drift: some particles move on, the others rest -/

/-- The particles of `W` moved by `m` nodes in direction `1`, the others where they are. -/
def edcsOff (W : Fin n → Bool) (m : ℕ) (i : Fin n) : Node := if W i then (0, (m : ℤ)) else 0

/-- The state in which the particles of `W` are moved by `m` nodes in direction `1`. -/
def edcsShift (W : Fin n → Bool) (m : ℕ) (s : CSt n) : CSt n :=
  ⟨fun i => s.pos i + edcsOff W m i, fun i => (s.tl i).map (· + edcsOff W m i),
    fun i => match s.pd i with | .goto w => .goto (w + edcsOff W m i) | h => h, s.ow⟩

/-- Tails and goals are one step away, the resting particles are contracted, and no moving particle
comes next to a resting one, now or after any drift. -/
structure EdcsFar (W : Fin n → Bool) (s : CSt n) : Prop where
  tail : ∀ i w, s.tl i = some w → ∃ d, w = s.pos i + dirVec d
  goal : ∀ i w, s.pd i = .goto w → ∃ d, w = s.pos i + dirVec d
  rest : ∀ i, W i = false → s.tl i = none
  far : ∀ i j, W i = true → W j = false → ∀ m : ℕ, ∀ a b : ℤ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
    s.pos j ≠ ((s.pos i).1 + a, (s.pos i).2 + m + b)

theorem edcs_dir_small : ∀ d : ZMod 6, -1 ≤ (dirVec d).1 ∧ (dirVec d).1 ≤ 1 ∧ -1 ≤ (dirVec d).2 ∧
    (dirVec d).2 ≤ 1 := by decide

theorem edcs_dir_inj : ∀ d e : ZMod 6, dirVec d = dirVec e → d = e := by decide

theorem edcs_dir_ne : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide

theorem edcsShift_tl_none (W : Fin n → Bool) (m : ℕ) (s : CSt n) (j : Fin n) : (edcsShift W m s).tl j = none ↔ s.tl j = none := by
  simp [edcsShift]

theorem edcsShift_pd_none (W : Fin n → Bool) (m : ℕ) (s : CSt n) (j : Fin n) : (edcsShift W m s).pd j = .none ↔ s.pd j = .none := by
  simp only [edcsShift]; cases s.pd j <;> simp

theorem edcsShift_pd_junk (W : Fin n → Bool) (m : ℕ) (s : CSt n) (j : Fin n) : (edcsShift W m s).pd j = .junk ↔ s.pd j = .junk := by
  simp only [edcsShift]; cases s.pd j <;> simp

section
variable {W : Fin n → Bool} {s : CSt n} (F : EdcsFar W s) (m : ℕ)
include F

theorem EdcsFar.pos_iff {i j : Fin n} (hi : W i = true) {δ : Node}
    (hδ : -1 ≤ δ.1 ∧ δ.1 ≤ 1 ∧ -1 ≤ δ.2 ∧ δ.2 ≤ 1) :
    (edcsShift W m s).pos j = (edcsShift W m s).pos i + δ ↔ s.pos j = s.pos i + δ := by
  obtain ⟨h1, h2, h3, h4⟩ := hδ
  cases hj : W j with
  | true =>
    simp only [edcsShift, edcsOff, hi, hj, ite_true]
    rw [add_right_comm]; exact add_left_inj _
  | false =>
    have f1 := F.far i j hi hj m δ.1 δ.2 h1 h2 h3 h4
    have f0 := F.far i j hi hj 0 δ.1 δ.2 h1 h2 h3 h4
    simp only [edcsShift, edcsOff, hi, hj, ite_true, Bool.false_eq_true, ite_false, add_zero]
    constructor
    · intro h; exact absurd (h.trans (by ext <;> simp)) f1
    · intro h; exact absurd (h.trans (by ext <;> simp)) f0

theorem EdcsFar.tail_iff {i j : Fin n} (hi : W i = true) {δ : Node} :
    (edcsShift W m s).tl j = some ((edcsShift W m s).pos i + δ) ↔ s.tl j = some (s.pos i + δ) := by
  cases hj : W j with
  | true =>
    simp only [edcsShift, edcsOff, hi, hj, ite_true]
    rw [add_right_comm]
    cases s.tl j <;> simp
  | false => simp [edcsShift, F.rest j hj]

theorem EdcsFar.cell_eq {i : Fin n} (hi : W i = true) (d : ZMod 6) :
    (edcsShift W m s).cell ((edcsShift W m s).pos i + dirVec d) = s.cell (s.pos i + dirVec d) := by
  unfold CSt.cell
  simp only [F.pos_iff m hi (edcs_dir_small d), edcsShift_tl_none W m s]

theorem EdcsFar.edge_iff {i : Fin n} (hi : W i = true) (d : ZMod 6) :
    (edcsShift W m s).Edge ((edcsShift W m s).pos i) ((edcsShift W m s).pos i + dirVec d) ↔
      s.Edge (s.pos i) (s.pos i + dirVec d) := by
  unfold CSt.Edge
  refine exists_congr fun j => ?_
  have h0 : (edcsShift W m s).pos j = (edcsShift W m s).pos i ↔ s.pos j = s.pos i := by
    simpa using F.pos_iff m (j := j) hi (δ := 0) (by simp)
  have ht : ∀ δ : Node, (edcsShift W m s).tl j = some ((edcsShift W m s).pos i + δ) ↔
      s.tl j = some (s.pos i + δ) := by
    intro δ
    cases hj : W j with
    | true => exact F.tail_iff m hi
    | false => simp [edcsShift, F.rest j hj]
  have ht0 := ht 0
  simp only [add_zero] at ht0
  rw [h0, F.pos_iff m hi (edcs_dir_small d), ht, ht0]

theorem EdcsFar.trig_iff (i : Fin n) : (edcsShift W m s).Trig i ↔ s.Trig i := by
  unfold CSt.Trig
  rw [edcsShift_tl_none W m s]
  refine and_congr_right fun _ => exists_congr fun j => and_congr_right fun _ => ?_
  cases hi : W i with
  | true => exact exists_congr fun d => F.pos_iff m hi (edcs_dir_small d)
  | false =>
    cases hj : W j with
    | false => simp [edcsShift, edcsOff, hi, hj]
    | true =>
      have flip : ∀ (p q : Node) (d : ZMod 6), q = p + dirVec d ↔ p = q + dirVec (d + 3) := by
        intro p q d
        rw [Matter.dirVec_add_three]
        constructor <;> rintro rfl <;> abel
      refine exists_congr fun d => ?_
      rw [flip ((edcsShift W m s).pos i) _ d, flip (s.pos i) _ d]
      exact F.pos_iff m hj (edcs_dir_small _)

/-- A step of a moving particle stays correct after any drift. -/
theorem EdcsFar.step {t : CSt n} {e : CEv n} (h : StepOk s e t) (he : ∀ i, e.base.toEvent = .look i ∨
    e.base.toEvent = .move i → W i = true) : StepOk (edcsShift W m s) e (edcsShift W m t) := by
  cases e with
  | junk i =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨(edcsShift_pd_none W m s i).2 h1, fun q => h2 ((edcsShift_tl_none W m s i).1 q), fun j => ?_⟩
    obtain ⟨a, b, c⟩ := h3 j
    refine ⟨by simp only [edcsShift, a], by simp only [edcsShift, b], ?_⟩
    simp only [edcsShift, c]
    by_cases hj : j = i <;> simp [hj]
  | lk i c r =>
    have hi : W i = true := he i (Or.inl rfl)
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨(edcsShift_pd_none W m s i).2 h1, (edcsShift_tl_none W m s i).2 h2, (F.trig_iff m i).2 h3,
      fun d => ?_, fun j => ?_⟩
    · obtain ⟨a, b⟩ := h4 d
      refine ⟨(F.cell_eq m hi d).trans a, ?_⟩
      rw [← b]; exact decide_eq_decide.2 (F.edge_iff m hi d)
    · obtain ⟨a, b, c⟩ := h5 j
      refine ⟨by simp only [edcsShift, a], by simp only [edcsShift, b], ?_⟩
      simp only [edcsShift, c]
      by_cases hj : j = i
      · subst hj
        cases r <;> simp [add_right_comm]
      · simp [hj]
  | mv i =>
    have hi : W i = true := he i (Or.inr rfl)
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun q => h1 ((edcsShift_pd_none W m s i).1 q), fun q r => h2 ((edcsShift_pd_junk W m s i).1 q)
      ((edcsShift_tl_none W m s i).1 r), fun j => ?_⟩
    obtain ⟨a, b⟩ := h3 j
    have key : (edcsShift W m s).mvd i =
        ((s.mvd i).1 + edcsOff W m i, (s.mvd i).2.map (· + edcsOff W m i)) := by
      cases ht : s.tl i with
      | some w =>
        obtain ⟨d, rfl⟩ := F.tail i w ht
        have ht' : (edcsShift W m s).tl i = some ((edcsShift W m s).pos i + dirVec d) := by
          simp [edcsShift, ht, add_right_comm]
        unfold CSt.mvd
        simp only [ht, ht', F.pos_iff m hi (edcs_dir_small d)]
        split
        · simp [edcsShift, add_right_comm]
        · simp [edcsShift, add_right_comm]
      | none =>
        have ht' := (edcsShift_tl_none W m s i).2 ht
        cases hp : s.pd i with
        | goto w =>
          obtain ⟨d, rfl⟩ := F.goal i w hp
          have hp' : (edcsShift W m s).pd i = .goto ((edcsShift W m s).pos i + dirVec d) := by
            simp [edcsShift, hp, add_right_comm]
          unfold CSt.mvd
          simp only [ht, ht', hp, hp', F.edge_iff m hi d]
          have t1 : ∃ e, (edcsShift W m s).pos i + dirVec d = (edcsShift W m s).pos i + dirVec e := ⟨d, rfl⟩
          have t2 : ∃ e, s.pos i + dirVec d = s.pos i + dirVec e := ⟨d, rfl⟩
          simp only [t1, t2, true_and]
          split
          · simp [edcsShift, add_right_comm]
          · simp [edcsShift]
        | none => exact absurd hp h1
        | junk => exact absurd ht (h2 hp)
        | stay =>
          have hp' : (edcsShift W m s).pd i = .stay := by simp [edcsShift, hp]
          unfold CSt.mvd
          simp only [ht, ht', hp, hp']
          simp [edcsShift]
    refine ⟨?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [ite_eq_left rfl] at a ⊢
        rw [key, ← a]; rfl
      · rw [ite_eq_right hj] at a ⊢
        have a1 : t.pos j = s.pos j := congrArg Prod.fst a
        have a2 : t.tl j = s.tl j := congrArg Prod.snd a
        simp only [edcsShift, a1, a2]
    · simp only [edcsShift, b]
      by_cases hj : j = i <;> simp [hj]

end

/-! ## States as lists of numbers -/

/-- A particle of a listed state: its head `(x, y)`; `t = 0` for a contracted particle, `t = d + 1` for one
expanded in direction `d`; `p = 0, 1, 2, 3 + d` for no decision, the decision of an expanded particle,
stay, and a step in direction `d`. -/
structure EdcsPt where
  x : ℕ
  y : ℕ
  t : ℕ
  p : ℕ
  deriving DecidableEq

/-- An event of a list: a move, the look of an expanded particle, or the look of a contracted particle
with the code of what it sees and its answer (`6`: stay). -/
inductive EdcsEv where
  | mv (i : ℕ) | jk (i : ℕ) | lk (i c r : ℕ)

/-- An event from its number. -/
def edcsEv (m : ℕ) : EdcsEv :=
  if m < 100 then .mv m else if m < 200 then .jk (m - 100) else
    .lk (m % 1000 - 200) (m / 8000) (m / 1000 % 8)

namespace EdcsPt

/-- The unit vector of a direction given by a number. -/
def dv (d : ℕ) : Node := dirVec (d : ZMod 6)

/-- The head. -/
def pos (a : EdcsPt) : Node := ((a.x : ℤ), (a.y : ℤ))

/-- The tail. -/
def tail (a : EdcsPt) : Option Node := match a.t with | 0 => none | d + 1 => some (a.pos + dv d)

/-- The decision. -/
def hold (a : EdcsPt) : Hold := match a.p with
  | 0 => .none | 1 => .junk | 2 => .stay | d + 3 => .goto (a.pos + dv d)

/-- `b` stands one step in direction `d` from `a`. -/
def isAt (d : ℕ) (a b : EdcsPt) : Bool := match d with
  | 0 => b.x == a.x + 1 && b.y == a.y
  | 1 => b.x == a.x && b.y == a.y + 1
  | 2 => b.x + 1 == a.x && b.y == a.y + 1
  | 3 => b.x + 1 == a.x && b.y == a.y
  | 4 => b.x == a.x && b.y + 1 == a.y
  | 5 => b.x == a.x + 1 && b.y + 1 == a.y
  | _ => false

/-- `a` and `b` are at most one apart in both coordinates. -/
def near (a b : EdcsPt) : Bool :=
  Nat.ble b.x (a.x + 1) && Nat.ble a.x (b.x + 1) && Nat.ble b.y (a.y + 1) && Nat.ble a.y (b.y + 1)

/-- `b` holds the edge from `a` in direction `d`. -/
def edge (d : ℕ) (a b : EdcsPt) : Bool :=
  (b.x == a.x && b.y == a.y && (b.t != 0 && (b.t + 5) % 6 == d)) ||
    (isAt d a b && (b.t != 0 && (b.t + 5) % 6 == (d + 3) % 6))

theorem isAt_iff {d : ℕ} (hd : d < 6) (a b : EdcsPt) : isAt d a b = true ↔ b.pos = a.pos + dv d := by
  have h0 : dv 0 = (1, 0) := by decide
  have h1 : dv 1 = (0, 1) := by decide
  have h2 : dv 2 = (-1, 1) := by decide
  have h3 : dv 3 = (-1, 0) := by decide
  have h4 : dv 4 = (0, -1) := by decide
  have h5 : dv 5 = (1, -1) := by decide
  interval_cases d <;>
    simp only [isAt, pos, h0, h1, h2, h3, h4, h5, Bool.and_eq_true, beq_iff_eq, Prod.mk_add_mk,
      Prod.mk.injEq] <;> omega

theorem dv_inj {d e : ℕ} : dv d = dv e ↔ d % 6 = e % 6 := by
  rw [← ZMod.natCast_eq_natCast_iff']
  exact ⟨edcs_dir_inj _ _, fun h => congrArg dirVec h⟩

theorem isAt_near {d : ℕ} (hd : d < 6) {a b : EdcsPt} (h : isAt d a b = true) : near a b = true := by
  interval_cases d <;> simp only [isAt, near, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h ⊢ <;> omega

theorem tail_iff {d : ℕ} {b : EdcsPt} : (b.t != 0 && (b.t + 5) % 6 == d % 6) = true ↔
    b.tail = some (b.pos + dv d) := by
  unfold tail
  cases b.t with
  | zero => simp
  | succ k =>
    simp only [Option.some.injEq, add_right_inj, dv_inj, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    omega

theorem tail_none {b : EdcsPt} : b.tail = none ↔ b.t = 0 := by
  unfold tail; cases b.t <;> simp

theorem hold_none {b : EdcsPt} : b.hold = .none ↔ b.p = 0 := by
  unfold hold; rcases b.p with _ | _ | _ | _ <;> simp

theorem hold_junk {b : EdcsPt} : b.hold = .junk ↔ b.p = 1 := by
  unfold hold; rcases b.p with _ | _ | _ | _ <;> simp

theorem edge_iff {d : ℕ} (hd : d < 6) (a b : EdcsPt) : edge d a b = true ↔
    (b.pos = a.pos ∧ b.tail = some (a.pos + dv d)) ∨
      (b.pos = a.pos + dv d ∧ b.tail = some a.pos) := by
  have e0 : (b.x == a.x && b.y == a.y) = true ↔ b.pos = a.pos := by
    simp only [pos, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]; omega
  have e1 : d % 6 = d := Nat.mod_eq_of_lt hd
  have opp : ∀ p : Node, p + dv d + dv (d + 3) = p := by
    intro p
    have : dv (d + 3) = - dv d := by
      unfold dv; push_cast; exact Matter.dirVec_add_three _
    rw [this]; abel
  unfold edge
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true (isAt d a b), e0, isAt_iff hd]
  have t1 := tail_iff (d := d) (b := b)
  have t2 := tail_iff (d := d + 3) (b := b)
  rw [e1] at t1
  rw [t1, t2]
  refine or_congr (and_congr_right fun h => by rw [h]) (and_congr_right fun h => by rw [h, opp])

end EdcsPt

/-- The particle used outside a list. -/
def edcsPt0 : EdcsPt := ⟨0, 0, 0, 0⟩

/-- The certificate state of a list. -/
def edcsSt (n : ℕ) (l : List EdcsPt) : CSt n :=
  ⟨fun j => (l.getD j edcsPt0).pos, fun j => (l.getD j edcsPt0).tail, fun j => (l.getD j edcsPt0).hold,
    fun _ => false⟩

theorem edcs_getD {α : Type} {l : List α} {j : ℕ} (hj : j < l.length) (z : α) : l.getD j z = l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

theorem edcs_ex {l : List EdcsPt} (hl : l.length = n) (Q : EdcsPt → Prop) :
    (∃ j : Fin n, Q (l.getD j edcsPt0)) ↔ ∃ a ∈ l, Q a := by
  constructor
  · rintro ⟨j, h⟩
    have hj : j.val < l.length := by rw [hl]; exact j.2
    rw [edcs_getD hj] at h
    exact ⟨_, List.getElem_mem hj, h⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact ⟨⟨j, hl ▸ hj⟩, by rw [edcs_getD hj]; exact h⟩

/-- Digit `d` of a view code. -/
def edcsDig (c d : ℕ) : ℕ := c / 4 ^ d % 4

/-- The state after a move of `a` among the particles `l`. -/
def edcsMoved (l : List EdcsPt) (a : EdcsPt) : EdcsPt :=
  if a.t == 0 then
    if Nat.ble 3 a.p && !(l.any (EdcsPt.edge ((a.p - 3) % 6) a)) then ⟨a.x, a.y, (a.p - 3) % 6 + 1, 0⟩
    else ⟨a.x, a.y, 0, 0⟩
  else if l.any (EdcsPt.isAt ((a.t - 1) % 6) a) then ⟨a.x, a.y, a.t, 0⟩
  else match (a.t - 1) % 6 with
    | 0 => ⟨a.x + 1, a.y, 0, 0⟩
    | 1 => ⟨a.x, a.y + 1, 0, 0⟩
    | 2 => ⟨a.x - 1, a.y + 1, 0, 0⟩
    | 3 => ⟨a.x - 1, a.y, 0, 0⟩
    | 4 => ⟨a.x, a.y - 1, 0, 0⟩
    | _ => ⟨a.x + 1, a.y - 1, 0, 0⟩

/-- The state after an event. -/
def edcsNext (l : List EdcsPt) : EdcsEv → List EdcsPt
  | .mv i => l.set i (edcsMoved l (l.getD i edcsPt0))
  | .jk i => let a := l.getD i edcsPt0; l.set i ⟨a.x, a.y, a.t, 1⟩
  | .lk i _ r => let a := l.getD i edcsPt0; l.set i ⟨a.x, a.y, a.t, if r == 6 then 2 else r + 3⟩

/-- `a` has a neighbour in `l`. -/
def edcsNbr (l : List EdcsPt) (a : EdcsPt) : Bool :=
  (List.range 6).any fun d => l.any (EdcsPt.isAt d a)

/-- What `a` sees among `l` has the code `c`. -/
def edcsSees (l : List EdcsPt) (a : EdcsPt) (c : ℕ) : Bool :=
  (List.range 6).all fun d =>
    let q := edcsDig c d
    (q == if l.any (fun b => EdcsPt.isAt d a b && b.t == 0) then 1 else
      if l.any (EdcsPt.isAt d a) then (if q == 3 then 3 else 2) else 0) &&
    (l.any (EdcsPt.edge d a) == (q == 3))

/-- The event is correct in the state `l`. -/
def edcsStep (l : List EdcsPt) : EdcsEv → Bool
  | .mv i => let a := l.getD i edcsPt0
      Nat.blt i l.length && (a.p != 0 && (a.p != 1 || a.t != 0)) &&
        (a.t == 0 || (l.any (EdcsPt.isAt ((a.t - 1) % 6) a) ||
          EdcsPt.isAt ((a.t - 1) % 6) a (edcsMoved l a)))
  | .jk i => let a := l.getD i edcsPt0
      Nat.blt i l.length && (a.p == 0 && a.t != 0)
  | .lk i c r => let a := l.getD i edcsPt0
      let b := l.filter (EdcsPt.near a)
      Nat.blt i l.length && (a.p == 0 && a.t == 0) && Nat.ble r 6 && edcsNbr b a && edcsSees b a c

/-- The answer with a number. -/
def edcsAns (r : ℕ) : Option (ZMod 6) := if r = 6 then none else some (r : ZMod 6)

/-- The event of a certificate that a listed event stands for. -/
def EdcsEv.toC (hn : 0 < n) : EdcsEv → CEv n
  | .mv i => .mv ⟨i % n, Nat.mod_lt _ hn⟩
  | .jk i => .junk ⟨i % n, Nat.mod_lt _ hn⟩
  | .lk i c r => .lk ⟨i % n, Nat.mod_lt _ hn⟩ c (edcsAns r)

theorem edcs_any_near {l : List EdcsPt} {a : EdcsPt} {f : EdcsPt → Bool}
    (hf : ∀ b, f b = true → EdcsPt.near a b = true) : (l.filter (EdcsPt.near a)).any f = l.any f := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨b, hb, h⟩; exact ⟨b, (List.mem_filter.1 hb).1, h⟩
  · rintro ⟨b, hb, h⟩; exact ⟨b, List.mem_filter.2 ⟨hb, hf b h⟩, h⟩

theorem edcs_edge_near {d : ℕ} (hd : d < 6) {a b : EdcsPt} (h : EdcsPt.edge d a b = true) :
    EdcsPt.near a b = true := by
  unfold EdcsPt.edge at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [EdcsPt.near, Bool.and_eq_true, Nat.ble_eq]; omega
  · rw [Bool.and_eq_true] at h; exact EdcsPt.isAt_near hd h.1

theorem edcs_dir (d : ZMod 6) : ∃ k < 6, EdcsPt.dv k = dirVec d ∧ ZMod.val d = k ∧ (k : ZMod 6) = d := by
  refine ⟨ZMod.val d, ZMod.val_lt d, ?_, rfl, ZMod.natCast_zmod_val d⟩
  unfold EdcsPt.dv; rw [ZMod.natCast_zmod_val]

section
variable {l : List EdcsPt} (hl : l.length = n)
include hl

theorem edcs_occ {d : ℕ} (hd : d < 6) (a : EdcsPt) :
    (∃ j, (edcsSt n l).pos j = a.pos + EdcsPt.dv d) ↔ l.any (EdcsPt.isAt d a) = true := by
  rw [List.any_eq_true]
  refine (edcs_ex hl fun b => b.pos = a.pos + EdcsPt.dv d).trans ?_
  simp only [EdcsPt.isAt_iff hd]

theorem edcs_con {d : ℕ} (hd : d < 6) (a : EdcsPt) :
    (∃ j, (edcsSt n l).pos j = a.pos + EdcsPt.dv d ∧ (edcsSt n l).tl j = none) ↔
      l.any (fun b => EdcsPt.isAt d a b && b.t == 0) = true := by
  rw [List.any_eq_true]
  refine (edcs_ex hl fun b => b.pos = a.pos + EdcsPt.dv d ∧ b.tail = none).trans ?_
  simp only [EdcsPt.isAt_iff hd, Bool.and_eq_true, beq_iff_eq, EdcsPt.tail_none]

theorem edcs_edge {d : ℕ} (hd : d < 6) (a : EdcsPt) :
    (edcsSt n l).Edge a.pos (a.pos + EdcsPt.dv d) ↔ l.any (EdcsPt.edge d a) = true := by
  rw [List.any_eq_true]
  refine (edcs_ex hl fun b => (b.pos = a.pos ∧ b.tail = some (a.pos + EdcsPt.dv d)) ∨
      (b.pos = a.pos + EdcsPt.dv d ∧ b.tail = some a.pos)).trans ?_
  simp only [EdcsPt.edge_iff hd]

theorem edcs_trig {i : Fin n} : (edcsSt n l).Trig i ↔ (l.getD i edcsPt0).t = 0 ∧
    edcsNbr l (l.getD i edcsPt0) = true := by
  unfold CSt.Trig
  refine and_congr EdcsPt.tail_none ?_
  unfold edcsNbr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, _, d, hd⟩
    obtain ⟨k, hk, h1, _, _⟩ := edcs_dir d
    exact ⟨k, List.mem_range.2 hk, (edcs_occ hl hk _).1 ⟨j, by rw [h1]; exact hd⟩⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨j, hj⟩ := (edcs_occ hl (List.mem_range.1 hk) _).2 h
    refine ⟨j, ?_, _, hj⟩
    rintro rfl
    exact edcs_dir_ne _ (left_eq_add.1 hj)

/-- **The check of one event is sound.** -/
theorem edcs_step_ok (hn : 0 < n) {e : EdcsEv} (h : edcsStep l e = true) :
    StepOk (edcsSt n l) (e.toC hn) (edcsSt n (edcsNext l e)) := by
  have get : ∀ (i : ℕ) (hi : i < n) (b : EdcsPt) (j : Fin n), (l.set i b).getD j edcsPt0 =
      if j = ⟨i % n, Nat.mod_lt _ hn⟩ then b else l.getD j edcsPt0 := by
    intro i hi b j
    have hj : j.val < l.length := by rw [hl]; exact j.2
    have e1 : (j = ⟨i % n, Nat.mod_lt _ hn⟩) ↔ i = j.val := by
      rw [Fin.ext_iff]; simp only [Nat.mod_eq_of_lt hi]; exact eq_comm
    rw [edcs_getD (by simpa using hj), List.getElem_set, edcs_getD hj]
    simp only [e1]
  cases e with
  | jk i =>
    simp only [edcsStep, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨hi, h1, h2⟩ := h
    rw [hl] at hi
    have hm : i % n = i := Nat.mod_eq_of_lt hi
    refine ⟨?_, ?_, fun j => ?_⟩
    · change (l.getD (i % n) edcsPt0).hold = _; rw [hm]; exact EdcsPt.hold_none.2 h1
    · change (l.getD (i % n) edcsPt0).tail ≠ _; rw [hm]; exact fun q => h2 (EdcsPt.tail_none.1 q)
    · simp only [edcsSt, edcsNext, get i hi]
      by_cases hj : j = ⟨i % n, Nat.mod_lt _ hn⟩
      · subst hj; simp [hm, EdcsPt.pos, EdcsPt.tail, EdcsPt.hold]
      · simp [hj]
  | lk i c r =>
    simp only [edcsStep, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hi, h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rw [hl] at hi
    have hm : i % n = i := Nat.mod_eq_of_lt hi
    generalize ha : l.getD i edcsPt0 = a at *
    have hai : l.getD (i % n) edcsPt0 = a := by rw [hm, ha]
    refine ⟨?_, ?_, ?_, fun d => ?_, fun j => ?_⟩
    · change (l.getD (i % n) edcsPt0).hold = _; rw [hai]; exact EdcsPt.hold_none.2 h1
    · change (l.getD (i % n) edcsPt0).tail = _; rw [hai]; exact EdcsPt.tail_none.2 h2
    · refine (edcs_trig hl).2 ?_
      change (l.getD (i % n) edcsPt0).t = 0 ∧ edcsNbr l (l.getD (i % n) edcsPt0) = true
      rw [hai]
      refine ⟨h2, ?_⟩
      unfold edcsNbr at h4 ⊢
      rw [List.any_eq_true] at h4 ⊢
      obtain ⟨d, hd, q⟩ := h4
      exact ⟨d, hd, by rwa [edcs_any_near fun b => EdcsPt.isAt_near (List.mem_range.1 hd)] at q⟩
    · obtain ⟨k, hk, k1, k2, _⟩ := edcs_dir d
      have hp : (edcsSt n l).pos ⟨i % n, Nat.mod_lt _ hn⟩ = a.pos := congrArg EdcsPt.pos hai
      rw [hp, ← k1]
      unfold edcsSees at h5
      rw [List.all_eq_true] at h5
      have h5 := h5 k (List.mem_range.2 hk)
      rw [edcs_any_near fun b => EdcsPt.isAt_near hk,
        edcs_any_near fun b hb => EdcsPt.isAt_near hk (Bool.and_eq_true _ _ ▸ hb).1,
        edcs_any_near fun b => edcs_edge_near hk] at h5
      simp only [Bool.and_eq_true, beq_iff_eq] at h5
      obtain ⟨a1, a2⟩ := h5
      have hc : (code c d).val = edcsDig c k := by
        simp only [code, k2, edcsDig]; exact Fin.val_ofNat _ _
      have hc3 : code c d = 3 ↔ edcsDig c k = 3 := by rw [← hc, Fin.ext_iff]; rfl
      constructor
      · unfold CSt.cell
        simp only [edcs_con hl hk, edcs_occ hl hk]
        unfold symCell
        have z0 : code c d = 0 ↔ edcsDig c k = 0 := by rw [← hc, Fin.ext_iff]; rfl
        have z1 : code c d = 1 ↔ edcsDig c k = 1 := by rw [← hc, Fin.ext_iff]; rfl
        simp only [z0, z1]
        by_cases b1 : l.any (fun b => EdcsPt.isAt k a b && b.t == 0) = true
        · rw [ite_eq_left b1] at a1 ⊢; simp [a1]
        · rw [ite_eq_right b1] at a1 ⊢
          by_cases b2 : l.any (EdcsPt.isAt k a) = true
          · rw [ite_eq_left b2] at a1 ⊢
            split at a1 <;> simp [a1]
          · rw [ite_eq_right b2] at a1 ⊢; simp [a1]
      · refine decide_eq_decide.2 ((edcs_edge hl hk a).trans ?_)
        rw [a2, hc3, beq_iff_eq]
    · simp only [edcsSt, edcsNext, get i hi, ha]
      by_cases hj : j = ⟨i % n, Nat.mod_lt _ hn⟩
      · subst hj
        simp only [ite_true, hai]
        refine ⟨rfl, rfl, ?_⟩
        unfold edcsAns
        by_cases hr : r = 6
        · subst hr; rfl
        · simp only [hr, ite_false, beq_iff_eq]; rfl
      · simp [hj]
  | mv i =>
    simp only [edcsStep, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, bne_iff_ne, Bool.or_eq_true] at h
    obtain ⟨⟨hi, h1, h2⟩, h3⟩ := h
    rw [hl] at hi
    have hm : i % n = i := Nat.mod_eq_of_lt hi
    generalize ha : l.getD i edcsPt0 = a at *
    have hai : l.getD (i % n) edcsPt0 = a := by rw [hm, ha]
    have hp : (edcsSt n l).pos ⟨i % n, Nat.mod_lt _ hn⟩ = a.pos := congrArg EdcsPt.pos hai
    have ht : (edcsSt n l).tl ⟨i % n, Nat.mod_lt _ hn⟩ = a.tail := congrArg EdcsPt.tail hai
    have hh : (edcsSt n l).pd ⟨i % n, Nat.mod_lt _ hn⟩ = a.hold := congrArg EdcsPt.hold hai
    have hmod : ∀ k : ℕ, EdcsPt.dv (k % 6) = EdcsPt.dv k := fun k => EdcsPt.dv_inj.2 (Nat.mod_mod _ _)
    have key : ((edcsMoved l a).pos, (edcsMoved l a).tail) =
        (edcsSt n l).mvd ⟨i % n, Nat.mod_lt _ hn⟩ ∧ (edcsMoved l a).p = 0 := by
      unfold CSt.mvd
      rw [ht, hp, hh]
      cases hat : a.t with
      | zero =>
        have e1 : a.tail = none := EdcsPt.tail_none.2 hat
        rw [e1]
        rcases hap : a.p with _ | _ | _ | k
        · exact absurd hap h1
        · exact absurd hat (h2.resolve_left fun q => q hap)
        · have : a.hold = .stay := by unfold EdcsPt.hold; rw [hap]
          simp [edcsMoved, hat, hap, this, EdcsPt.pos, EdcsPt.tail]
        · have e2 : a.hold = .goto (a.pos + EdcsPt.dv (k % 6)) := by
            unfold EdcsPt.hold; rw [hap, hmod]
          rw [e2]
          have hE := edcs_edge hl (Nat.mod_lt k (by decide : 0 < 6)) a
          have t1 : ∃ e, a.pos + EdcsPt.dv (k % 6) = a.pos + dirVec e := ⟨_, rfl⟩
          simp only [t1, true_and, hE]
          have hk3 : (k + 1 + 1 + 1 - 3) % 6 = k % 6 := by omega
          have hb : Nat.ble 3 (k + 1 + 1 + 1) = true := by rw [Nat.ble_eq]; omega
          unfold edcsMoved
          rw [hat, hap, hk3, hb]
          by_cases q : l.any (EdcsPt.edge (k % 6) a) = true
          · simp [q, EdcsPt.pos, EdcsPt.tail]
          · simp only [q]
            simp [EdcsPt.pos, EdcsPt.tail]
      | succ k =>
        have e1 : a.tail = some (a.pos + EdcsPt.dv (k % 6)) := by
          unfold EdcsPt.tail; rw [hat, hmod]
        rw [e1]
        have hk6 := Nat.mod_lt k (by decide : 0 < 6)
        have hO := edcs_occ hl hk6 a
        simp only [hO]
        rw [hat] at h3
        simp only [Nat.succ_ne_zero, false_or, Nat.add_sub_cancel] at h3
        have hmv : edcsMoved l a = if l.any (EdcsPt.isAt (k % 6) a) then ⟨a.x, a.y, a.t, 0⟩ else
            edcsMoved l a := by
          split
          · rename_i q; unfold edcsMoved; simp [hat, q]
          · rfl
        by_cases q : l.any (EdcsPt.isAt (k % 6) a) = true
        · rw [hmv, ite_eq_left q, ite_eq_left q]
          refine ⟨?_, rfl⟩
          rw [← e1]; rfl
        · have h3 := h3.resolve_left q
          rw [EdcsPt.isAt_iff hk6] at h3
          rw [ite_eq_right q]
          have hz : (edcsMoved l a).t = 0 ∧ (edcsMoved l a).p = 0 := by
            unfold edcsMoved
            rw [hat]
            simp only [Nat.add_sub_cancel, q]
            simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, Bool.false_eq_true]
            split <;> exact ⟨rfl, rfl⟩
          exact ⟨Prod.ext h3 (EdcsPt.tail_none.2 hz.1), hz.2⟩
    refine ⟨?_, ?_, fun j => ?_⟩
    · rw [hh]; exact fun q => h1 (EdcsPt.hold_none.1 q)
    · rw [hh, ht]; intro q r
      exact (h2.resolve_left fun z => z (EdcsPt.hold_junk.1 q)) (EdcsPt.tail_none.1 r)
    · by_cases hj : j = ⟨i % n, Nat.mod_lt _ hn⟩
      · subst hj
        simp only [ite_true]
        rw [← key.1]
        simp only [edcsSt, edcsNext, get i hi, ha, ite_true]
        exact ⟨by trivial, EdcsPt.hold_none.2 key.2⟩
      · simp only [edcsSt, edcsNext, get i hi, hj, ite_false]
        exact ⟨by trivial, by trivial⟩

end

/-! ## Certificates: a prefix, then a loop that may drift -/

/-- The event is a move. -/
def EdcsEv.isMv : EdcsEv → Bool
  | .mv _ => true
  | _ => false

/-- The event is a look of particle `i`. -/
def EdcsEv.looks (i : ℕ) : EdcsEv → Bool
  | .mv _ => false
  | .jk j => j == i
  | .lk j _ _ => j == i

/-- The event is a move of particle `i`. -/
def EdcsEv.moves (i : ℕ) : EdcsEv → Bool
  | .mv j => j == i
  | _ => false

/-- The event is a look of a contracted particle. -/
def EdcsEv.isLk : EdcsEv → Bool
  | .lk _ _ _ => true
  | _ => false

/-- The particle of the event. -/
def EdcsEv.who : EdcsEv → ℕ
  | .mv i => i
  | .jk i => i
  | .lk i _ _ => i

/-- The heads as the bits of a number, the head `(x, y)` at place `x + 128 y`. -/
def edcsMask (l : List EdcsPt) : ℕ := l.foldr (fun b m => m ||| 2 ^ (b.x + 128 * b.y)) 0

/-- No inactive contracted particle has a neighbour, read off the bits of `edcsMask`. The places of the
six neighbours of the place `k` are `k - 128 + j` for the bits `j` of the constant. -/
def edcsQuiet (l : List EdcsPt) : Bool :=
  match edcsMask l with
  | 0 => false
  | m + 1 => l.all fun a => !(a.p == 0 && a.t == 0) || (Nat.ble 128 (a.x + 128 * a.y) &&
      ((m + 1) >>> (a.x + 128 * a.y - 128)) &&&
        (2 ^ 0 + 2 ^ 1 + 2 ^ 127 + 2 ^ 129 + 2 ^ 255 + 2 ^ 256) == 0)

theorem edcsMask_mem {l : List EdcsPt} {b : EdcsPt} (hb : b ∈ l) :
    (edcsMask l).testBit (b.x + 128 * b.y) = true := by
  induction l with
  | nil => cases hb
  | cons a l ih =>
    change (edcsMask l ||| 2 ^ (a.x + 128 * a.y)).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Or.inr Nat.testBit_two_pow_self
    · exact Or.inl (ih hb)

theorem edcsQuiet_spec {l : List EdcsPt} (h : edcsQuiet l = true) {a : EdcsPt} (ha : a ∈ l)
    (hp : a.p = 0) (ht : a.t = 0) : edcsNbr l a = false := by
  unfold edcsQuiet at h
  split at h
  · cases h
  · rename_i m hm
    have h1 := List.all_eq_true.1 h a ha
    simp only [hp, ht, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Nat.ble_eq, beq_iff_eq] at h1
    obtain ⟨h1, h2⟩ := h1
    rw [show m + 1 = edcsMask l from hm.symm] at h2
    rw [Bool.eq_false_iff]
    intro hn
    unfold edcsNbr at hn
    obtain ⟨d, hd, hn⟩ := List.any_eq_true.1 hn
    obtain ⟨b, hb, hn⟩ := List.any_eq_true.1 hn
    have key := edcsMask_mem hb
    have no : ∀ j, (2 ^ 0 + 2 ^ 1 + 2 ^ 127 + 2 ^ 129 + 2 ^ 255 + 2 ^ 256 : ℕ).testBit j = true →
        b.x + 128 * b.y = a.x + 128 * a.y - 128 + j → False := by
      intro j hj hq
      have := congrArg (fun z => Nat.testBit z j) h2
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, hj, Bool.and_true, Nat.zero_testBit] at this
      rw [hq, this] at key
      cases key
    have hd := List.mem_range.1 hd
    interval_cases d <;> simp only [EdcsPt.isAt, Bool.and_eq_true, beq_iff_eq] at hn
    · exact no 129 (by decide) (by omega)
    · exact no 256 (by decide) (by omega)
    · exact no 255 (by decide) (by omega)
    · exact no 127 (by decide) (by omega)
    · exact no 0 (by decide) (by omega)
    · exact no 1 (by decide) (by omega)

/-- The check of a list of events from the state `l`; `g` is an additional check. -/
def edcsChk (g : List EdcsPt → EdcsEv → Bool) : Bool → List EdcsPt → List ℕ → Bool
  | _, _, [] => true
  | prev, l, m :: es => edcsStep l (edcsEv m) && (prev || !(edcsEv m).isMv || edcsQuiet l) &&
      g l (edcsEv m) && edcsChk g (edcsEv m).isMv (edcsNext l (edcsEv m)) es

/-- The state after a list of events. -/
def edcsRunL (l : List EdcsPt) (es : List ℕ) : List EdcsPt :=
  es.foldl (fun l m => edcsNext l (edcsEv m)) l

/-- The code `c0` with the answer `a0`, read in the frame with the code `f`, is `c` with the answer `r`. -/
def edcsFits (f : ℕ) (y : ℕ × ℕ) (c r : ℕ) : Bool :=
  Nat.ble y.2 6 && ((List.range 6).all fun d => edcsDig y.1 d == edcsDig c (if f < 6 then (f + d) % 6 else (f - d) % 6)) &&
    (r == if y.2 == 6 then 6 else if f < 6 then (f + y.2) % 6 else (f - y.2) % 6)

/-- A certificate: the start, the events of the prefix and of the loop, the particles that drift in the
loop (one node in direction `1` per round), the answers used, in groups, and for each particle the group
and the frame in which it uses them. The straight answers to one neighbour are not listed. -/
structure EdcsCert where
  s : List (ℕ × ℕ)
  a : List ℕ
  b : List ℕ
  w : List ℕ
  ks : List (List (ℕ × ℕ))
  fr : List (ℕ × ℕ)

namespace EdcsCert

/-- The first state. -/
def l0 (C : EdcsCert) : List EdcsPt := C.s.map fun q => ⟨q.1, q.2, 0, 0⟩

/-- The state in which the loop starts. -/
def mid (C : EdcsCert) : List EdcsPt := edcsRunL C.l0 C.a

/-- The answer of the event is allowed. -/
def ans (C : EdcsCert) : EdcsEv → Bool
  | .lk i c r => ((List.range 6).any fun e => c == 4 ^ e && r == (e + 3) % 6) ||
      (Nat.blt (C.fr.getD i (0, 0)).2 12 &&
        (C.ks.getD (C.fr.getD i (0, 0)).1 []).any fun y => edcsFits (C.fr.getD i (0, 0)).2 y c r)
  | _ => true

/-- In a drifting loop only particles of `w` act, and they stay clear of the others. -/
def clear (C : EdcsCert) (l : List EdcsPt) (e : EdcsEv) : Bool :=
  C.w.isEmpty || (C.w.contains e.who && (List.range l.length).all fun j => C.w.contains j ||
    ((l.getD j edcsPt0).t == 0 && C.w.all fun i =>
      Nat.ble ((l.getD i edcsPt0).x + 2) (l.getD j edcsPt0).x ||
      Nat.ble ((l.getD j edcsPt0).x + 2) (l.getD i edcsPt0).x ||
      Nat.ble ((l.getD j edcsPt0).y + 2) (l.getD i edcsPt0).y))

/-- The state `l` with the particles of `w` one node further. -/
def up (C : EdcsCert) (l : List EdcsPt) : List EdcsPt :=
  l.mapIdx fun i a => if C.w.contains i then ⟨a.x, a.y + 1, a.t, a.p⟩ else a

/-- Every node of the list after the first is next to an earlier one. -/
def linked : List EdcsPt → List EdcsPt → Bool
  | _, [] => true
  | acc, a :: l => (acc.isEmpty || edcsNbr acc a) && linked (acc ++ [a]) l

/-- The nodes are different. -/
def distinct : List EdcsPt → Bool
  | [] => true
  | a :: l => l.all (fun b => !(b.x == a.x && b.y == a.y)) && distinct l

/-- The check of a certificate. -/
def check (C : EdcsCert) : Bool :=
  edcsChk (fun _ e => C.ans e) false C.l0 C.a &&
  edcsChk (fun l e => C.ans e && C.clear l e) false C.mid C.b &&
  decide (edcsRunL C.mid C.b = C.up C.mid) &&
  ((List.range C.s.length).all fun i =>
    (C.b.any (fun m => (edcsEv m).looks i) && C.b.any (fun m => (edcsEv m).moves i)) ||
    (((C.mid.getD i edcsPt0).p == 0 && (C.mid.getD i edcsPt0).t == 0) &&
      !edcsNbr C.mid (C.mid.getD i edcsPt0))) &&
  C.b.any (fun m => (edcsEv m).isLk) && linked [] C.l0 && distinct C.l0

end EdcsCert

theorem edcs_next_len (l : List EdcsPt) (e : EdcsEv) : (edcsNext l e).length = l.length := by
  cases e <;> simp [edcsNext]

theorem edcs_run_len (es : List ℕ) : ∀ l, (edcsRunL l es).length = l.length := by
  induction es with
  | nil => intro l; rfl
  | cons m es ih => intro l; exact (ih _).trans (edcs_next_len _ _)

theorem edcs_run_succ {l : List EdcsPt} {es : List ℕ} {k : ℕ} (hk : k < es.length) :
    edcsRunL l (es.take (k + 1)) = edcsNext (edcsRunL l (es.take k)) (edcsEv (es.getD k 0)) := by
  rw [edcs_getD hk, ← List.take_append_getElem hk]
  unfold edcsRunL
  rw [List.foldl_append]; rfl

theorem edcs_chk_spec {g : List EdcsPt → EdcsEv → Bool} (es : List ℕ) : ∀ (prev : Bool) (l : List EdcsPt),
    edcsChk g prev l es = true → ∀ k < es.length,
      edcsStep (edcsRunL l (es.take k)) (edcsEv (es.getD k 0)) = true ∧
      g (edcsRunL l (es.take k)) (edcsEv (es.getD k 0)) = true ∧
      ((edcsEv (es.getD k 0)).isMv = true → (k = 0 ∧ prev = true) ∨
        (0 < k ∧ (edcsEv (es.getD (k - 1) 0)).isMv = true) ∨ edcsQuiet (edcsRunL l (es.take k)) = true) := by
  induction es with
  | nil => intro _ _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | cons m es ih =>
    intro prev l h k hk
    simp only [edcsChk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    cases k with
    | zero =>
      refine ⟨h1, h3, fun q => ?_⟩
      rcases h2 with (h2 | h2) | h2
      · exact Or.inl ⟨rfl, h2⟩
      · exact absurd (h2.symm.trans q) (by decide)
      · exact Or.inr (Or.inr h2)
    | succ k =>
      obtain ⟨a, b, c⟩ := ih _ _ h4 k (Nat.lt_of_succ_lt_succ hk)
      refine ⟨a, b, fun q => ?_⟩
      rcases c q with ⟨rfl, c0⟩ | ⟨c1, c2⟩ | c
      · exact Or.inr (Or.inl ⟨Nat.succ_pos _, c0⟩)
      · refine Or.inr (Or.inl ⟨Nat.succ_pos _, ?_⟩)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt c1)
        exact c2
      · exact Or.inr (Or.inr c)

theorem edcs_quiet {l : List EdcsPt} (hl : l.length = n) (h : edcsQuiet l = true) (i : Fin n)
    (hp : (edcsSt n l).pd i = .none) : ¬ (edcsSt n l).Trig i := by
  intro ht
  obtain ⟨h1, h2⟩ := (edcs_trig hl).1 ht
  have hi : i.val < l.length := by rw [hl]; exact i.2
  have h0 : (l.getD i edcsPt0).p = 0 := EdcsPt.hold_none.1 hp
  rw [edcsQuiet_spec h (by rw [edcs_getD hi]; exact List.getElem_mem hi) h0 h1] at h2
  cases h2

theorem edcsShift_zero (W : Fin n → Bool) (s : CSt n) : edcsShift W 0 s = s := by
  obtain ⟨a, b, c, d⟩ := s
  simp only [edcsShift, edcsOff, Nat.cast_zero, ← Prod.zero_eq_mk, ite_self, add_zero, Option.map_id']
  congr 1
  funext i; cases c i <;> rfl

theorem edcsShift_none {W : Fin n → Bool} (hW : ∀ i, W i = false) (m : ℕ) (s : CSt n) :
    edcsShift W m s = s := by
  obtain ⟨a, b, c, d⟩ := s
  simp only [edcsShift, edcsOff, hW, Bool.false_eq_true, ite_false, add_zero, Option.map_id']
  congr 1
  funext i; cases c i <;> rfl

theorem edcsShift_add (W : Fin n → Bool) (m : ℕ) (s : CSt n) :
    edcsShift W m (edcsShift W 1 s) = edcsShift W (m + 1) s := by
  obtain ⟨a, b, c, d⟩ := s
  have h : ∀ i, edcsOff W 1 i + edcsOff W m i = edcsOff W (m + 1) i := by
    intro i; unfold edcsOff; split
    · ext <;> simp [add_comm]
    · simp
  simp only [edcsShift, add_assoc, h, Option.map_map, Function.comp_def]
  congr 1
  funext i; cases c i <;> simp [add_assoc, h]

namespace EdcsCert

variable (C : EdcsCert)

/-- The drifting particles. -/
def W (i : Fin C.s.length) : Bool := C.w.contains i.val

/-- The state at time `t`. -/
def st (t : ℕ) : CSt C.s.length :=
  if t < C.a.length then edcsSt _ (edcsRunL C.l0 (C.a.take t)) else
    edcsShift C.W ((t - C.a.length) / C.b.length)
      (edcsSt _ (edcsRunL C.mid (C.b.take ((t - C.a.length) % C.b.length))))

/-- The number of the event at time `t`. -/
def num (t : ℕ) : ℕ :=
  if t < C.a.length then C.a.getD t 0 else C.b.getD ((t - C.a.length) % C.b.length) 0

variable {C}

theorem l0_len : C.l0.length = C.s.length := by simp [l0]

theorem mid_len : C.mid.length = C.s.length := (edcs_run_len _ _).trans l0_len

theorem up_st : edcsSt C.s.length (C.up C.mid) = edcsShift C.W 1 (edcsSt C.s.length C.mid) := by
  have key : ∀ i : Fin C.s.length, (C.up C.mid).getD i edcsPt0 =
      if C.W i then ⟨(C.mid.getD i edcsPt0).x, (C.mid.getD i edcsPt0).y + 1, (C.mid.getD i edcsPt0).t,
        (C.mid.getD i edcsPt0).p⟩ else C.mid.getD i edcsPt0 := by
    intro i
    have hi : i.val < C.mid.length := by rw [mid_len]; exact i.2
    rw [edcs_getD (by simpa [up] using hi), edcs_getD hi]
    simp [up, W]
  unfold edcsSt edcsShift
  simp only [key]
  congr 1
  · funext i; unfold edcsOff; split
    · ext <;> simp [EdcsPt.pos]
    · simp
  · funext i; unfold edcsOff; split
    · simp only [EdcsPt.tail]
      cases (C.mid.getD i edcsPt0).t
      · rfl
      · simp only [Option.map_some, Option.some.injEq]
        ext <;> simp [EdcsPt.pos, add_right_comm]
    · simp
  · funext i; unfold edcsOff; split
    · simp only [EdcsPt.hold]
      rcases (C.mid.getD i edcsPt0).p with _ | _ | _ | _
      · rfl
      · rfl
      · rfl
      · simp only [Hold.goto.injEq]
        ext <;> simp [EdcsPt.pos, add_right_comm]
    · simp only [add_zero]
      cases (C.mid.getD i edcsPt0).hold <;> rfl

/-- What a state of the loop satisfies: nothing drifts, or the drifting particles are clear. -/
theorem clear_far {l : List EdcsPt} (hl : l.length = C.s.length) {e : EdcsEv} (h : C.clear l e = true) :
    (∀ i, C.W i = false) ∨ (EdcsFar C.W (edcsSt _ l) ∧ C.w.contains e.who = true) := by
  unfold clear at h
  rw [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h, h'⟩
  · left; intro i; unfold W; rw [List.isEmpty_iff.1 h]; rfl
  · right
    refine ⟨⟨?_, ?_, ?_, ?_⟩, h⟩
    · intro i w hw
      change (l.getD i edcsPt0).tail = _ at hw
      unfold EdcsPt.tail at hw
      split at hw
      · cases hw
      · exact ⟨_, (Option.some.inj hw).symm⟩
    · intro i w hw
      change (l.getD i edcsPt0).hold = _ at hw
      unfold EdcsPt.hold at hw
      split at hw <;> cases hw
      exact ⟨_, rfl⟩
    · intro j hj
      have := List.all_eq_true.1 h' j.val (List.mem_range.2 (by rw [hl]; exact j.2))
      unfold W at hj
      rw [hj, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
      exact EdcsPt.tail_none.2 this.1
    · intro i j hi hj m a b h1 h2 h3 h4 heq
      have := List.all_eq_true.1 h' j.val (List.mem_range.2 (by rw [hl]; exact j.2))
      unfold W at hi hj
      rw [hj, Bool.false_or, Bool.and_eq_true] at this
      have := List.all_eq_true.1 this.2 i.val (List.contains_iff_mem.1 hi)
      simp only [Bool.or_eq_true, Nat.ble_eq] at this
      have e1 := congrArg Prod.fst heq
      have e2 := congrArg Prod.snd heq
      change ((l.getD j edcsPt0).x : ℤ) = (l.getD i edcsPt0).x + a at e1
      change ((l.getD j edcsPt0).y : ℤ) = (l.getD i edcsPt0).y + m + b at e2
      omega

theorem linked_spec : ∀ (l acc : List EdcsPt), linked acc l = true → ∀ i, acc.length ≤ i → i ≠ 0 →
    i < (acc ++ l).length → ∃ j < i, ∃ d, EdcsPt.isAt d ((acc ++ l).getD i edcsPt0)
      ((acc ++ l).getD j edcsPt0) = true ∧ d < 6 := by
  intro l
  induction l with
  | nil => intro acc _ i h1 _ h2; simp at h2; omega
  | cons a l ih =>
    intro acc h i h1 h0 h2
    simp only [linked, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
    obtain ⟨h3, h4⟩ := h
    by_cases hi : i = acc.length
    · rcases h3 with h3 | h3
      · subst h3; exact absurd hi h0
      · unfold edcsNbr at h3
        rw [List.any_eq_true] at h3
        obtain ⟨d, hd, h3⟩ := h3
        obtain ⟨b, hb, h3⟩ := List.any_eq_true.1 h3
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        refine ⟨j, by omega, d, ?_, List.mem_range.1 hd⟩
        have e1 : (acc ++ a :: l).getD i edcsPt0 = a := by
          subst hi; rw [edcs_getD h2]; simp
        have e2 : (acc ++ a :: l).getD j edcsPt0 = acc[j] := by
          rw [edcs_getD (by omega)]; exact List.getElem_append_left hj
        rw [e1, e2]; exact h3
    · have := ih (acc ++ [a]) h4 i (by simp; omega) h0 (by simpa using h2)
      simpa using this

theorem distinct_spec : ∀ l : List EdcsPt, distinct l = true → ∀ i j, i < j → j < l.length →
    (l.getD i edcsPt0).pos ≠ (l.getD j edcsPt0).pos := by
  intro l
  induction l with
  | nil => intro _ i j _ h; simp at h
  | cons a l ih =>
    intro h i j hij hj
    simp only [distinct, Bool.and_eq_true] at h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hij))
    have hj' : j < l.length := Nat.lt_of_succ_lt_succ hj
    cases i with
    | zero =>
      have := List.all_eq_true.1 h.1 (l.getD j edcsPt0) (by rw [edcs_getD hj']; exact List.getElem_mem hj')
      intro q
      simp only [List.getD_cons_zero, List.getD_cons_succ, EdcsPt.pos, Prod.mk.injEq] at q
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at this
      omega
    | succ i => simpa using ih h.2 i j (Nat.lt_of_succ_lt_succ hij) hj'

/-- **A checked certificate gives an infinite run** of the scheduler `EDAtOnce`. -/
theorem trace (h : C.check = true) (hn : 0 < C.s.length) :
    EdcsTrace C.st (fun t => (edcsEv (C.num t)).toC hn) ∧
      ∀ t, C.ans (edcsEv (C.num t)) = true ∧ (edcsEv (C.num t)).who < C.s.length := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hA, hB⟩, hE⟩, hL⟩, hK⟩, _⟩, hD⟩ := h
  have hA := edcs_chk_spec _ _ _ hA
  have hB := edcs_chk_spec _ _ _ hB
  have hb : 0 < C.b.length := by
    obtain ⟨m, hm, _⟩ := List.any_eq_true.1 hK
    exact List.length_pos_of_mem hm
  have lenA : ∀ k, (edcsRunL C.l0 (C.a.take k)).length = C.s.length := fun k => (edcs_run_len _ _).trans l0_len
  have lenB : ∀ k, (edcsRunL C.mid (C.b.take k)).length = C.s.length :=
    fun k => (edcs_run_len _ _).trans mid_len
  have farB : ∀ k < C.b.length, (∀ i, C.W i = false) ∨
      (EdcsFar C.W (edcsSt _ (edcsRunL C.mid (C.b.take k))) ∧
        C.w.contains (edcsEv (C.b.getD k 0)).who = true) := fun k hk =>
    clear_far (lenB k) (Bool.and_eq_true _ _ ▸ (hB k hk).2.1).2
  have who : ∀ l e, edcsStep l e = true → l.length = C.s.length → e.who < C.s.length := by
    intro l e he hl
    rw [← hl]
    cases e <;> simp only [edcsStep, Bool.and_eq_true, Nat.blt_eq] at he
    · exact he.1.1
    · exact he.1
    · exact he.1.1.1.1
  -- a step of the loop, after any drift
  have loop : ∀ k < C.b.length, ∀ m, StepOk (edcsShift C.W m (edcsSt _ (edcsRunL C.mid (C.b.take k))))
      ((edcsEv (C.b.getD k 0)).toC hn) (edcsShift C.W m (edcsSt _ (edcsRunL C.mid (C.b.take (k + 1))))) := by
    intro k hk m
    have h1 := edcs_step_ok (lenB k) hn (hB k hk).1
    rw [← edcs_run_succ hk] at h1
    rcases farB k hk with hW | ⟨F, hw⟩
    · rw [edcsShift_none hW, edcsShift_none hW]; exact h1
    · refine F.step m h1 fun i hi => ?_
      have hlt := who _ _ (hB k hk).1 (lenB k)
      have : i.val = (edcsEv (C.b.getD k 0)).who := by
        revert hi hlt
        cases edcsEv (C.b.getD k 0) <;> intro hi hlt <;>
          simp only [EdcsEv.toC, CEv.base, EventDrivenLater.CEv.toEvent, reduceCtorEq, false_or, or_false,
            Event.look.injEq, Event.move.injEq] at hi <;> rw [← hi] <;> exact Nat.mod_eq_of_lt hlt
      unfold W; rw [this]; exact hw
  have trigB : ∀ k < C.b.length, ∀ m i,
      (edcsShift C.W m (edcsSt _ (edcsRunL C.mid (C.b.take k)))).Trig i ↔
        (edcsSt _ (edcsRunL C.mid (C.b.take k))).Trig i := by
    intro k hk m i
    rcases farB k hk with hW | ⟨F, _⟩
    · rw [edcsShift_none hW]
    · exact F.trig_iff m i
  have at_ : ∀ q k, k < C.b.length → C.num (C.a.length + (C.b.length * q + k)) = C.b.getD k 0 ∧
      C.st (C.a.length + (C.b.length * q + k)) =
        edcsShift C.W q (edcsSt _ (edcsRunL C.mid (C.b.take k))) := by
    intro q k hk
    have e0 : ¬ C.a.length + (C.b.length * q + k) < C.a.length := by omega
    have e1 : (C.b.length * q + k) % C.b.length = k := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have e2 : (C.b.length * q + k) / C.b.length = q := by
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hk, Nat.add_zero]
    unfold num st
    simp only [e0, ite_false, Nat.add_sub_cancel_left, e1, e2, and_self]
  have split : ∀ t, t < C.a.length ∨ ∃ q k, k < C.b.length ∧ t = C.a.length + (C.b.length * q + k) := by
    intro t
    by_cases ht : t < C.a.length
    · exact Or.inl ht
    · refine Or.inr ⟨(t - C.a.length) / C.b.length, (t - C.a.length) % C.b.length, Nat.mod_lt _ hb, ?_⟩
      rw [Nat.div_add_mod]; omega
  have atA : ∀ t < C.a.length, C.num t = C.a.getD t 0 ∧
      C.st t = edcsSt _ (edcsRunL C.l0 (C.a.take t)) := by
    intro t ht; unfold num st; simp only [ht, ite_true, and_self]
  have hmid : C.st C.a.length = edcsSt _ C.mid := by
    have := (at_ 0 0 hb).2
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, edcsShift_zero]; rfl
  have hstep : ∀ t, StepOk (C.st t) ((edcsEv (C.num t)).toC hn) (C.st (t + 1)) := by
    intro t
    rcases split t with ht | ⟨q, k, hk, rfl⟩
    · obtain ⟨e1, e2⟩ := atA t ht
      have h1 := edcs_step_ok (lenA t) hn (hA t ht).1
      rw [← edcs_run_succ ht] at h1
      rw [e1, e2]
      by_cases ht' : t + 1 < C.a.length
      · rw [(atA _ ht').2]; exact h1
      · have : t + 1 = C.a.length := by omega
        rw [this, hmid]
        rw [this, List.take_length] at h1
        exact h1
    · obtain ⟨e1, e2⟩ := at_ q k hk
      rw [e1, e2]
      by_cases hk' : k + 1 < C.b.length
      · have := (at_ q (k + 1) hk').2
        rw [show C.a.length + (C.b.length * q + k) + 1 = C.a.length + (C.b.length * q + (k + 1)) by omega,
          this]
        exact loop k hk q
      · have hk2 : k + 1 = C.b.length := by omega
        have := (at_ (q + 1) 0 hb).2
        rw [show C.a.length + (C.b.length * q + k) + 1 = C.a.length + (C.b.length * (q + 1) + 0) by
          rw [Nat.mul_add]; omega, this]
        have h1 := loop k hk q
        rw [hk2, List.take_length, hE, up_st, edcsShift_add] at h1
        exact h1
  have hrange : ∀ k < C.b.length, C.b.getD k 0 ∈ C.b := by
    intro k hk; rw [edcs_getD hk]; exact List.getElem_mem hk
  have hfind : ∀ f : ℕ → Bool, C.b.any f = true → ∃ k < C.b.length, f (C.b.getD k 0) = true := by
    intro f hf
    obtain ⟨m, hm, h⟩ := List.any_eq_true.1 hf
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    exact ⟨k, hk, by rw [edcs_getD hk]; exact h⟩
  have big : ∀ t k, t ≤ C.a.length + (C.b.length * t + k) := by
    intro t k
    have : 1 * t ≤ C.b.length * t := Nat.mul_le_mul_right t hb
    omega
  have h0 : C.st 0 = edcsSt _ C.l0 := by
    rcases Nat.eq_zero_or_pos C.a.length with h | h
    · rw [h] at hmid
      rw [hmid]; unfold mid; rw [List.length_eq_zero_iff.1 h]; rfl
    · rw [(atA 0 h).2]; rfl
  refine ⟨⟨?_, ?_, hstep, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [h0]
    have hi : i.val < C.l0.length := by rw [l0_len]; exact i.2
    have : (C.l0.getD i edcsPt0).t = 0 ∧ (C.l0.getD i edcsPt0).p = 0 := by
      rw [edcs_getD hi]; simp [l0]
    exact ⟨EdcsPt.tail_none.2 this.1, EdcsPt.hold_none.2 this.2⟩
  · intro i j hij
    rw [h0]
    have hi : i.val < C.l0.length := by rw [l0_len]; exact i.2
    have hj : j.val < C.l0.length := by rw [l0_len]; exact j.2
    rcases Nat.lt_or_gt_of_ne (fun q => hij (Fin.ext q)) with q | q
    · exact distinct_spec _ hD _ _ q hj
    · exact (distinct_spec _ hD _ _ q hi).symm
  · intro t ht
    have isMv_toC : ∀ e : EdcsEv, (e.toC hn).isMv = e.isMv := fun e => by cases e <;> rfl
    rw [isMv_toC] at ht ⊢
    rcases split t with h | ⟨q, k, hk, rfl⟩
    · obtain ⟨e1, e2⟩ := atA t h
      rw [e1] at ht
      rcases (hA t h).2.2 ht with ⟨_, h1⟩ | ⟨h1, h2⟩ | h1
      · cases h1
      · left; refine ⟨h1, ?_⟩
        rw [(atA (t - 1) (by omega)).1]; exact h2
      · right; rw [e2]; exact edcs_quiet (lenA t) h1
    · obtain ⟨e1, e2⟩ := at_ q k hk
      rw [e1] at ht
      rcases (hB k hk).2.2 ht with ⟨_, h1⟩ | ⟨h1, h2⟩ | h1
      · cases h1
      · left; refine ⟨by omega, ?_⟩
        rw [show C.a.length + (C.b.length * q + k) - 1 = C.a.length + (C.b.length * q + (k - 1)) by omega,
          (at_ q (k - 1) (by omega)).1]
        exact h2
      · right; rw [e2]; intro i hi
        rw [trigB k hk]
        exact edcs_quiet (lenB k) h1 i ((edcsShift_pd_none _ _ _ _).1 hi)
  · intro i
    have := List.all_eq_true.1 hL i.val (List.mem_range.2 i.2)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    rcases this with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
    · left; intro t
      obtain ⟨k, hk, h1⟩ := hfind _ h1
      obtain ⟨k', hk', h2⟩ := hfind _ h2
      refine ⟨⟨_, big t k, ?_⟩, ⟨_, big t k', ?_⟩⟩
      · simp only [(at_ t k hk).1]
        revert h1
        cases edcsEv (C.b.getD k 0) <;> intro h1 <;>
          simp only [EdcsEv.looks, Bool.false_eq_true, beq_iff_eq] at h1 <;>
          (subst h1; simp [EdcsEv.toC, CEv.base, EventDrivenLater.CEv.toEvent, Nat.mod_eq_of_lt i.2])
      · simp only [(at_ t k' hk').1]
        revert h2
        cases edcsEv (C.b.getD k' 0) <;> intro h2 <;>
          simp only [EdcsEv.moves, Bool.false_eq_true, beq_iff_eq] at h2
        subst h2
        simp [EdcsEv.toC, CEv.base, EventDrivenLater.CEv.toEvent, Nat.mod_eq_of_lt i.2]
    · right; intro t
      refine ⟨_, big t 0, ?_⟩
      rw [(at_ t 0 hb).2]
      refine ⟨(edcsShift_pd_none _ _ _ _).2 (EdcsPt.hold_none.2 h1),
        (edcsShift_tl_none _ _ _ _).2 (EdcsPt.tail_none.2 h2), ?_⟩
      rw [trigB 0 hb]
      intro q
      have := ((edcs_trig (l := C.mid) mid_len).1 q).2
      rw [h3] at this; cases this
  · intro t
    obtain ⟨k, hk, h1⟩ := hfind _ hK
    refine ⟨_, big t k, ?_⟩
    have h2 := hstep (C.a.length + (C.b.length * t + k))
    simp only [(at_ t k hk).1] at h2
    revert h1 h2
    cases edcsEv (C.b.getD k 0) with
    | mv i => intro h1; cases h1
    | jk i => intro h1; cases h1
    | lk i c r =>
      intro _ h2
      obtain ⟨_, j, _, d, hd⟩ := h2.2.2.1
      exact ⟨_, j, d, hd⟩
  · intro t
    rcases split t with h | ⟨q, k, hk, rfl⟩
    · rw [(atA t h).1]
      exact ⟨(hA t h).2.1, who _ _ (hA t h).1 (lenA t)⟩
    · rw [(at_ q k hk).1]
      exact ⟨(Bool.and_eq_true _ _ ▸ (hB k hk).2.1).1, who _ _ (hB k hk).1 (lenB k)⟩

end EdcsCert

/-! ## The same check, evaluated faster -/

/-- `k n`, with `n` evaluated first. -/
def edcsNat {β : Type} (n : ℕ) (k : ℕ → β) : β :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

theorem edcsNat_eq {β : Type} (n : ℕ) (k : ℕ → β) : edcsNat n k = k n := by cases n <;> rfl

/-- `k a`, with the numbers of `a` evaluated first. -/
def edcsPtF {β : Type} (a : EdcsPt) (k : EdcsPt → β) : β :=
  edcsNat a.x fun x => edcsNat a.y fun y => edcsNat a.t fun t => edcsNat a.p fun p => k ⟨x, y, t, p⟩

theorem edcsPtF_eq {β : Type} (a : EdcsPt) (k : EdcsPt → β) : edcsPtF a k = k a := by
  simp only [edcsPtF, edcsNat_eq]

/-- `EdcsPt.isAt`. -/
def edcsAtF (d : ℕ) (a b : EdcsPt) : Bool := match d with
  | 0 => Nat.beq b.y a.y && Nat.beq b.x (Nat.succ a.x)
  | 1 => Nat.beq b.x a.x && Nat.beq b.y (Nat.succ a.y)
  | 2 => Nat.beq (Nat.succ b.x) a.x && Nat.beq b.y (Nat.succ a.y)
  | 3 => Nat.beq b.y a.y && Nat.beq (Nat.succ b.x) a.x
  | 4 => Nat.beq b.x a.x && Nat.beq (Nat.succ b.y) a.y
  | 5 => Nat.beq b.x (Nat.succ a.x) && Nat.beq (Nat.succ b.y) a.y
  | _ => false

/-- `EdcsPt.edge`. -/
def edcsEdgeF (d : ℕ) (a b : EdcsPt) : Bool := match b.t with
  | 0 => false
  | t + 1 => (Nat.beq (Nat.mod (Nat.add t 6) 6) d && (Nat.beq b.x a.x && Nat.beq b.y a.y)) ||
      (Nat.beq (Nat.mod (Nat.add t 6) 6) (Nat.mod (Nat.add d 3) 6) && edcsAtF d a b)

theorem edcs_beq (a b : ℕ) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]

theorem edcsAtF_eq : edcsAtF = EdcsPt.isAt := by
  funext d a b
  unfold edcsAtF EdcsPt.isAt
  split <;> simp only [edcs_beq, Bool.and_comm, Nat.succ_eq_add_one]

theorem edcsEdgeF_eq : edcsEdgeF = EdcsPt.edge := by
  funext d a b
  unfold edcsEdgeF EdcsPt.edge
  rw [edcsAtF_eq]
  split
  · rename_i h; simp [h]
  · rename_i t h
    rw [h, show t + 1 + 5 = t + 6 from rfl]
    simp only [edcs_beq, Bool.true_and, show (t + 1 != 0) = true from rfl]
    change (((t + 6) % 6 == d && _) || ((t + 6) % 6 == (d + 3) % 6 && _)) = _
    rw [Bool.and_comm, Bool.and_comm (_ == (d + 3) % 6)]

/-- `edcsQuiet`. -/
def edcsQuietF (l : List EdcsPt) : Bool :=
  match l.foldr (fun b m => Nat.lor m (Nat.pow 2 (Nat.add b.x (Nat.mul 128 b.y)))) 0 with
  | 0 => false
  | m + 1 => l.all fun a => !(Nat.beq a.p 0 && Nat.beq a.t 0) ||
      edcsNat (Nat.add a.x (Nat.mul 128 a.y)) fun k => Nat.ble 128 k &&
        Nat.beq (Nat.land (Nat.shiftRight (Nat.succ m) (Nat.sub k 128))
          (2 ^ 0 + 2 ^ 1 + 2 ^ 127 + 2 ^ 129 + 2 ^ 255 + 2 ^ 256)) 0

theorem edcsQuietF_eq : edcsQuietF = edcsQuiet := by
  funext l
  unfold edcsQuietF edcsQuiet
  simp only [edcsNat_eq, edcs_beq]
  rfl

/-- `edcsMoved`. -/
def edcsMovedF (l : List EdcsPt) (a : EdcsPt) : EdcsPt :=
  if Nat.beq a.t 0 then
    if Nat.ble 3 a.p && !(l.any (edcsEdgeF ((a.p - 3) % 6) a)) then ⟨a.x, a.y, (a.p - 3) % 6 + 1, 0⟩
    else ⟨a.x, a.y, 0, 0⟩
  else if l.any (edcsAtF ((a.t - 1) % 6) a) then ⟨a.x, a.y, a.t, 0⟩
  else match (a.t - 1) % 6 with
    | 0 => ⟨a.x + 1, a.y, 0, 0⟩
    | 1 => ⟨a.x, a.y + 1, 0, 0⟩
    | 2 => ⟨a.x - 1, a.y + 1, 0, 0⟩
    | 3 => ⟨a.x - 1, a.y, 0, 0⟩
    | 4 => ⟨a.x, a.y - 1, 0, 0⟩
    | _ => ⟨a.x + 1, a.y - 1, 0, 0⟩

theorem edcsMovedF_eq : edcsMovedF = edcsMoved := by
  funext l a
  unfold edcsMovedF edcsMoved
  rw [edcsAtF_eq, edcsEdgeF_eq, edcs_beq]

/-- `edcsStep`, with the acting particle `a` given. -/
def edcsStepA (l : List EdcsPt) (a : EdcsPt) : EdcsEv → Bool
  | .mv i => Nat.blt i l.length && (!(Nat.beq a.p 0) && (!(Nat.beq a.p 1) || !(Nat.beq a.t 0))) &&
        (Nat.beq a.t 0 || (l.any (edcsAtF ((a.t - 1) % 6) a) ||
          EdcsPt.isAt ((a.t - 1) % 6) a (edcsMovedF l a)))
  | .jk i => Nat.blt i l.length && (Nat.beq a.p 0 && !(Nat.beq a.t 0))
  | .lk i c r => let b := l.filter (EdcsPt.near a)
      Nat.blt i l.length && (Nat.beq a.p 0 && Nat.beq a.t 0) && Nat.ble r 6 && edcsNbr b a && edcsSees b a c

/-- The acting particle `a` after the event. -/
def edcsNewA (l : List EdcsPt) (a : EdcsPt) : EdcsEv → EdcsPt
  | .mv _ => edcsMovedF l a
  | .jk _ => ⟨a.x, a.y, a.t, 1⟩
  | .lk _ _ r => ⟨a.x, a.y, a.t, if r == 6 then 2 else r + 3⟩

theorem edcsStepA_eq (l : List EdcsPt) (e : EdcsEv) :
    edcsStepA l (l.getD e.who edcsPt0) e = edcsStep l e := by
  cases e <;> simp only [edcsStepA, edcs_beq, edcsAtF_eq, edcsMovedF_eq] <;> rfl

theorem edcsNewA_eq (l : List EdcsPt) (e : EdcsEv) :
    l.set e.who (edcsNewA l (l.getD e.who edcsPt0) e) = edcsNext l e := by
  unfold edcsNewA; rw [edcsMovedF_eq]; cases e <;> rfl

/-- `edcsChk`, followed by the check `k` of the last state. -/
def edcsChkF (g : List EdcsPt → EdcsEv → Bool) :
    Bool → List EdcsPt → List ℕ → (List EdcsPt → Bool) → Bool
  | _, l, [], k => k l
  | prev, l, m :: es, k => edcsPtF (l.getD (edcsEv m).who edcsPt0) fun a =>
      edcsStepA l a (edcsEv m) && (prev || !(edcsEv m).isMv || edcsQuietF l) && g l (edcsEv m) &&
        edcsPtF (edcsNewA l a (edcsEv m)) fun b =>
          edcsChkF g (edcsEv m).isMv (l.set (edcsEv m).who b) es k

theorem edcsChkF_eq {g : List EdcsPt → EdcsEv → Bool} (k : List EdcsPt → Bool) (es : List ℕ) :
    ∀ (prev : Bool) (l : List EdcsPt),
      edcsChkF g prev l es k = (edcsChk g prev l es && k (edcsRunL l es)) := by
  induction es with
  | nil => intro _ l; exact (Bool.true_and _).symm
  | cons m es ih =>
    intro prev l
    simp only [edcsChkF, edcsPtF_eq, edcsStepA_eq, edcsNewA_eq, edcsQuietF_eq, ih, edcsChk, Bool.and_assoc]
    rfl

/-- `edcsNbr`. -/
def edcsNbrF (l : List EdcsPt) (a : EdcsPt) : Bool :=
  let b := l.filter (EdcsPt.near a)
  (List.range 6).any fun d => b.any (edcsAtF d a)

theorem edcsNbrF_eq : edcsNbrF = edcsNbr := by
  funext l a
  unfold edcsNbrF edcsNbr
  rw [edcsAtF_eq, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun d => and_congr_right fun hd => ?_
  rw [edcs_any_near fun b => EdcsPt.isAt_near (List.mem_range.1 hd)]

/-- `EdcsCert.linked`. -/
def edcsLinkedF : List EdcsPt → List EdcsPt → Bool
  | _, [] => true
  | acc, a :: l => (acc.isEmpty ||
      (let b := acc.filter (EdcsPt.near a); (List.range 6).any fun d => b.any (edcsAtF d a))) &&
      edcsLinkedF (a :: acc) l

theorem edcsLinkedF_spec (l : List EdcsPt) : ∀ acc acc' : List EdcsPt, (∀ x, x ∈ acc → x ∈ acc') →
    (acc = [] → acc' = []) → edcsLinkedF acc l = true → EdcsCert.linked acc' l = true := by
  induction l with
  | nil => intro _ _ _ _ _; rfl
  | cons a l ih =>
    intro acc acc' h h0 q
    simp only [edcsLinkedF, edcsAtF_eq, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at q
    simp only [EdcsCert.linked, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff]
    refine ⟨q.1.imp h0 fun q => ?_, ih (a :: acc) (acc' ++ [a]) ?_ (fun h => by cases h) q.2⟩
    · obtain ⟨d, hd, q⟩ := List.any_eq_true.1 q
      obtain ⟨b, hb, q⟩ := List.any_eq_true.1 q
      exact List.any_eq_true.2 ⟨d, hd, List.any_eq_true.2 ⟨b, h b (List.mem_filter.1 hb).1, q⟩⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact List.mem_append_left _ (h x hx)

/-- `EdcsCert.check` in one pass over the events. -/
def EdcsCert.fast (C : EdcsCert) : Bool :=
  C.b.any (fun m => (edcsEv m).isLk) && edcsLinkedF [] C.l0 && distinct C.l0 &&
  edcsChkF (fun _ e => C.ans e) false C.l0 C.a fun mid =>
    ((List.range C.s.length).all fun i =>
      (C.b.any (fun m => (edcsEv m).looks i) && C.b.any (fun m => (edcsEv m).moves i)) ||
      (((mid.getD i edcsPt0).p == 0 && (mid.getD i edcsPt0).t == 0) &&
        !edcsNbrF mid (mid.getD i edcsPt0))) &&
    edcsChkF (fun l e => C.ans e && C.clear l e) false mid C.b fun l => decide (l = C.up mid)

theorem EdcsCert.check_of_fast {C : EdcsCert} (h : C.fast = true) : C.check = true := by
  unfold EdcsCert.fast at h
  rw [edcsChkF_eq] at h
  rw [edcsChkF_eq] at h
  change (_ && (_ && (_ && (edcsChk _ _ C.mid _ && decide (edcsRunL C.mid _ = _))))) = true at h
  rw [edcsNbrF_eq] at h
  unfold EdcsCert.check
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  have h2 := edcsLinkedF_spec _ [] [] (fun _ h => h) (fun h => h) h2
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h4, h5, h6, h7⟩ := h
  rw [h1, h2, h3, h4, h6, show decide (edcsRunL C.mid C.b = C.up C.mid) = true from h7]
  simp only [Bool.true_and, Bool.and_true]
  exact h5

/-! ## A program that answers as a certificate asks -/

/-- In one frame the program gives all the answers of the list; an answer is `0` to `5`, or `6` for stay. -/
def EdcsHas (P : Program) (K : List (ℕ × ℕ)) : Prop :=
  ∃ σ : LocalOrientation, ∀ y ∈ K, RowsEventDriven.Fact P σ (y.1, edcsAns y.2)

theorem edcs_fits {f : ℕ} (hf : f < 12) {y : ℕ × ℕ} {c r : ℕ} (h : edcsFits f y c r = true)
    {P : Program} {σ : LocalOrientation} (hF : RowsEventDriven.Fact P σ (y.1, edcsAns y.2)) :
    P (mkLook (Look.map (comp σ (inv (fr f))) (code c))) =
      act ((edcsAns r).map (comp σ (inv (fr f))).toGlobal) := by
  simp only [edcsFits, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have v : ∀ f < 12, ∀ d : ZMod 6, ZMod.val ((fr f).toGlobal d) =
      if f < 6 then (f + ZMod.val d) % 6 else (f - ZMod.val d) % 6 := by decide
  have w : ∀ f < 12, ∀ a < 7, edcsAns (if a = 6 then 6 else if f < 6 then (f + a) % 6 else (f - a) % 6) =
      (edcsAns a).map (fr f).toGlobal := by decide
  have h3 : ∀ d, code y.1 d = code c ((fr f).toGlobal d) := by
    intro d
    have := h1 (ZMod.val d) (ZMod.val_lt d)
    unfold edcsDig at this
    unfold code
    rw [v f hf d]
    exact Fin.ext this
  have h4 : edcsAns r = (edcsAns y.2).map (fr f).toGlobal := by
    rw [h2]; exact w f hf y.2 (by omega)
  unfold RowsEventDriven.Fact at hF
  generalize fr f = g at h3 h4 ⊢
  have e1 : Look.map (comp σ (inv g)) (code c) = Look.map σ (code y.1) := by
    funext d
    unfold Look.map
    rw [h3]
    congr 1
    have a1 := inv_right (comp σ (inv g)) d
    rw [comp_apply] at a1
    have a2 := congrArg (inv σ).toGlobal a1
    rw [inv_left] at a2
    rw [← a2, inv_right]
  have e2 : (edcsAns r).map (comp σ (inv g)).toGlobal = (edcsAns y.2).map σ.toGlobal := by
    rw [h4, Option.map_map]
    congr 1
    funext d
    simp only [Function.comp, comp_apply, inv_left]
  rw [e1, e2]; exact hF

theorem edcs_straight_look {P : Program} (h : ∀ e, P (oneView e) = .expand (e + 3)) {e : ℕ} (he : e < 6)
    (τ : LocalOrientation) :
    P (mkLook (Look.map τ (code (4 ^ e)))) = act ((edcsAns ((e + 3) % 6)).map τ.toGlobal) := by
  have h1 : ∀ e : ℕ, e < 6 → singleDecode (4 ^ e) = some (1, (e : ZMod 6)) := by decide
  have h2 : ∀ e : ℕ, e < 6 → edcsAns ((e + 3) % 6) = some ((e : ZMod 6) + 3) := by decide
  have h3 : ∀ (τ : LocalOrientation) (d : ZMod 6), τ.toGlobal (d + 3) = τ.toGlobal d + 3 := by
    rintro ⟨a, b⟩; revert a b; decide
  rw [map_singleDecode τ (h1 e he), h2 e he, Option.map_some, h3]
  exact h _

/-- `P` fails on an admitted, contracted, connected start of at most `N` particles. -/
def EdcsFails (P : Program) (N : ℕ) : Prop :=
  ∃ w, model_event_driven.admits P w ∧ (∀ i, (w.init i).tail = none) ∧ ConnectedShape w.occupied ∧
    w.n ≤ N ∧ ¬ model_event_driven.Solves P w

theorem EdcsFails.mono {P : Program} {M N : ℕ} (h : EdcsFails P M) (hMN : M ≤ N) : EdcsFails P N := by
  obtain ⟨w, a, b, c, d, e⟩ := h
  exact ⟨w, a, b, c, d.trans hMN, e⟩

theorem EdcsFails.of_ref {P : Program} {r : Ref} (hl : r.cert.Linked) (h : Defeated [r] P) :
    EdcsFails P r.n := by
  obtain ⟨r', hr, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.1 hr
  exact ⟨_, h1, fun _ => rfl, r'.cert.connected r'.ok.1.1 hl, le_rfl, h2⟩

/-- **Soundness**: a program with the straight table that has the answers of a checked certificate fails
on its start. -/
theorem EdcsCert.fails {C : EdcsCert} (h : C.check = true) (hn : 0 < C.s.length) {P : Program}
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (hK : ∀ K ∈ C.ks, EdcsHas P K) :
    EdcsFails P C.s.length := by
  classical
  obtain ⟨T, hans⟩ := EdcsCert.trace h hn
  have hs : ∀ k, ∃ σ : LocalOrientation, ∀ y ∈ C.ks.getD k [], RowsEventDriven.Fact P σ (y.1, edcsAns y.2) := by
    intro k
    by_cases hk : k < C.ks.length
    · rw [edcs_getD hk]; exact hK _ (List.getElem_mem hk)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
      exact ⟨⟨0, false⟩, fun y hy => absurd hy List.not_mem_nil⟩
  choose σ hσ using hs
  have key := edcs_defeats hn T (P := P)
    (τ := fun i => comp (σ (C.fr.getD i (0, 0)).1) (inv (RowsEventDriven.fr (C.fr.getD i (0, 0)).2))) (by
      intro t i c r he
      obtain ⟨ha, hw⟩ := hans t
      revert he ha hw
      cases edcsEv (C.num t) with
      | mv j => intro he; cases he
      | jk j => intro he; cases he
      | lk j c' r' =>
        intro he ha hw
        cases he
        have hw : j < C.s.length := hw
        unfold Answers
        simp only [EdcsCert.ans, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
          beq_iff_eq, Nat.blt_eq] at ha
        rcases ha with ⟨e, he, rfl, rfl⟩ | ⟨hf, y, hy, hfit⟩
        · exact edcs_straight_look h1 he _
        · have e1 : j % C.s.length = j := Nat.mod_eq_of_lt hw
          simp only [e1]
          exact edcs_fits hf hfit (hσ _ y hy))
  have hl : EdcsCert.linked [] C.l0 = true := by
    simp only [EdcsCert.check, Bool.and_eq_true] at h
    exact h.1.2
  have h0 : ∀ i : Fin C.s.length, (C.st 0).pos i = (C.l0.getD i edcsPt0).pos := by
    intro i
    by_cases hA : 0 < C.a.length
    · unfold EdcsCert.st; rw [ite_eq_left hA]; rfl
    · unfold EdcsCert.st
      rw [ite_eq_right hA, Nat.zero_sub, Nat.zero_div, Nat.zero_mod, edcsShift_zero]
      have : C.a = [] := List.length_eq_zero_iff.1 (Nat.eq_zero_of_not_pos hA)
      unfold EdcsCert.mid; rw [this]; rfl
  refine ⟨_, key.1, fun _ => rfl, ?_, le_rfl, key.2⟩
  let D : Cert C.s.length := mkCert (C.st 0, .mv ⟨0, hn⟩) [] 0 (0, 0) []
  have hD : D.Linked := by
    intro i hi
    obtain ⟨j, hj, d, hd, hd6⟩ := EdcsCert.linked_spec C.l0 [] hl i.val (Nat.zero_le _) hi
      (by rw [List.nil_append, EdcsCert.l0_len]; exact i.2)
    refine ⟨⟨j, hj.trans i.2⟩, hj, (d : ZMod 6) + 3, ?_⟩
    change (C.st 0).pos i = (C.st 0).pos ⟨j, hj.trans i.2⟩ + _
    rw [h0, h0]
    have e := (EdcsPt.isAt_iff hd6 _ _).1 hd
    simp only [List.nil_append] at e
    have neg : ∀ d : ZMod 6, dirVec d + dirVec (d + 3) = 0 := by decide
    rw [e, add_assoc]; unfold EdcsPt.dv; rw [neg, add_zero]
  exact D.connected hn hD

/-! ## Views with two opposite neighbours, and with two neighbours two directions apart -/

/-- The view with contracted neighbours in the opposite directions `d` and `d + 3`, and nothing else. -/
def edcsLineView (d : ZMod 6) : View := mkLook fun x => if x = d ∨ x = d + 3 then 1 else 0

/-- The view with contracted neighbours in the directions `d` and `d + 2`, and nothing else. -/
def edcsCornerView (d : ZMod 6) : View := mkLook fun x => if x = d ∨ x = d + 2 then 1 else 0

theorem edcs_line_code (σ : LocalOrientation) :
    mkLook (Look.map σ (code 65)) = edcsLineView (σ.toGlobal 0) := by
  have h : ∀ (a : ZMod 6) (b : Bool) (x : ZMod 6), Look.map ⟨a, b⟩ (code 65) x =
      if x = LocalOrientation.toGlobal ⟨a, b⟩ 0 ∨ x = LocalOrientation.toGlobal ⟨a, b⟩ 0 + 3 then 1
        else 0 := by decide
  unfold edcsLineView
  congr 1; funext x; exact h σ.1 σ.2 x

theorem edcs_corner_code (d : ZMod 6) :
    mkLook (Look.map ⟨d, false⟩ (code 17)) = edcsCornerView d := by
  have h : ∀ (a x : ZMod 6), Look.map ⟨a, false⟩ (code 17) x = if x = a ∨ x = a + 2 then 1 else 0 := by
    decide
  unfold edcsCornerView
  congr 1; funext x; exact h d x

/-! ## The cases -/

/-- Case analysis over the directions. -/
theorem edcs_six (d : ZMod 6) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by revert d; decide

/-- In every frame the answer to a view is some answer. -/
theorem edcs_ask (P : Program) (σ : LocalOrientation) (c : ℕ) :
    ∃ a : Option (ZMod 6), RowsEventDriven.Fact P σ (c, a) := by
  obtain ⟨x, hx⟩ := act_surj (P (mkLook (Look.map σ (code c))))
  refine ⟨x.map (inv σ).toGlobal, ?_⟩
  unfold RowsEventDriven.Fact
  simp only [Option.map_map]
  rw [hx]
  congr 1
  cases x <;> simp [inv_right]

/-- The same answer in another frame, if the view is the same. -/
theorem edcs_refit {P : Program} {σ : LocalOrientation} {c c' : ℕ} {a a' : Option (ZMod 6)} (f : ℕ)
    (h : RowsEventDriven.Fact P σ (c, a)) (hc : ∀ d, code c d = code c' ((fr f).toGlobal d))
    (ha : a' = a.map (fr f).toGlobal) : RowsEventDriven.Fact P (comp σ (inv (fr f))) (c', a') := by
  unfold RowsEventDriven.Fact at h ⊢
  generalize fr f = g at hc ha ⊢
  have e1 : Look.map (comp σ (inv g)) (code c') = Look.map σ (code c) := by
    funext d
    unfold Look.map
    rw [hc]
    congr 1
    have a1 := inv_right (comp σ (inv g)) d
    rw [comp_apply] at a1
    have a2 := congrArg (inv σ).toGlobal a1
    rw [inv_left] at a2
    rw [← a2, inv_right]
  have e2 : a'.map (comp σ (inv g)).toGlobal = a.map σ.toGlobal := by
    rw [ha, Option.map_map]
    congr 1
    funext d
    simp only [Function.comp, comp_apply, inv_left]
  simp only [e1, e2]; exact h

/-- One answer, in one frame. -/
def EdcsOne (P : Program) (c a : ℕ) : Prop := EdcsHas P [(c, a)]

theorem EdcsOne.of {P : Program} {σ : LocalOrientation} {c : ℕ} {a : Option (ZMod 6)} (f : ℕ)
    (h : RowsEventDriven.Fact P σ (c, a)) {c' b : ℕ} (hc : ∀ d, code c d = code c' ((fr f).toGlobal d))
    (ha : edcsAns b = a.map (fr f).toGlobal) : EdcsOne P c' b :=
  ⟨_, fun y hy => by obtain rfl := List.mem_singleton.1 hy; exact edcs_refit f h hc ha⟩

/-- The answers to a line view that leave the line are all the same up to the frame. -/
theorem edcs_line_cases {P : Program} {d t : ZMod 6} (ht : t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5)
    (h : P (edcsLineView d) = .expand (d + t)) : EdcsOne P 65 1 := by
  have e : ∀ d t : ZMod 6, LocalOrientation.toGlobal ⟨d, false⟩ t = d + t := by decide
  have ha : RowsEventDriven.Fact P ⟨d, false⟩ (65, some t) := by
    unfold RowsEventDriven.Fact
    simp only [edcs_line_code, e, add_zero]
    exact h.trans (congrArg Action.expand (e d t).symm)
  rcases ht with rfl | rfl | rfl | rfl
  · exact .of 0 ha (by decide) (by decide)
  · exact .of 9 ha (by decide) (by decide)
  · exact .of 3 ha (by decide) (by decide)
  · exact .of 6 ha (by decide) (by decide)

/-- The answers to a corner view that are not between the two neighbours, up to the frame. -/
theorem edcs_corner_cases {P : Program} {d : ZMod 6} (h1 : P (edcsCornerView d) ≠ .expand (d + 1)) :
    EdcsOne P 17 3 ∨ EdcsOne P 17 4 ∨ EdcsOne P 17 0 ∨ EdcsOne P 17 6 := by
  have t : ∀ d : ZMod 6, LocalOrientation.toGlobal ⟨d, false⟩ 1 = d + 1 := by decide
  obtain ⟨a, ha⟩ := edcs_ask P ⟨d, false⟩ 17
  have hv := ha
  unfold RowsEventDriven.Fact at hv
  simp only [edcs_corner_code] at hv
  cases a with
  | none => exact Or.inr (Or.inr (Or.inr (.of 0 ha (by decide) (by decide))))
  | some a =>
    rcases edcs_six a with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (.of 0 ha (by decide) (by decide))))
    · exact absurd (hv.trans (congrArg Action.expand (t d))) h1
    · exact Or.inr (Or.inr (Or.inl (.of 8 ha (by decide) (by decide))))
    · exact Or.inl (.of 0 ha (by decide) (by decide))
    · exact Or.inr (Or.inl (.of 0 ha (by decide) (by decide)))
    · exact Or.inl (.of 8 ha (by decide) (by decide))

/-- The answers to three neighbours at 120 degrees, up to the frame. -/
theorem edcs_fork_cases (P : Program) : EdcsOne P 273 0 ∨ EdcsOne P 273 1 ∨ EdcsOne P 273 6 := by
  obtain ⟨a, ha⟩ := edcs_ask P ⟨0, false⟩ 273
  cases a with
  | none => exact Or.inr (Or.inr (.of 0 ha (by decide) (by decide)))
  | some a =>
    rcases edcs_six a with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (.of 0 ha (by decide) (by decide))
    · exact Or.inr (Or.inl (.of 0 ha (by decide) (by decide)))
    · exact Or.inl (.of 4 ha (by decide) (by decide))
    · exact Or.inr (Or.inl (.of 4 ha (by decide) (by decide)))
    · exact Or.inl (.of 2 ha (by decide) (by decide))
    · exact Or.inr (Or.inl (.of 2 ha (by decide) (by decide)))

/-- The answers to one expanded neighbour, up to the frame. -/
theorem edcs_core_cases (P : Program) :
    EdcsOne P 3 0 ∨ EdcsOne P 3 2 ∨ EdcsOne P 3 3 ∨ EdcsOne P 3 6 ∨
      EdcsHas P [(3, 1), (2048, 2)] ∨ EdcsOne P 2048 1 ∨ EdcsOne P 2048 4 ∨ EdcsOne P 2048 5 ∨
      EdcsOne P 2048 6 := by
  have main : ∀ σ : LocalOrientation, RowsEventDriven.Fact P σ (3, some 1) →
      EdcsHas P [(3, 1), (2048, 2)] ∨ EdcsOne P 2048 1 ∨ EdcsOne P 2048 4 ∨ EdcsOne P 2048 5 ∨
      EdcsOne P 2048 6 := by
    intro σ h
    obtain ⟨a, ha⟩ := edcs_ask P σ 2048
    cases a with
    | none => exact Or.inr (Or.inr (Or.inr (Or.inr (.of 0 ha (by decide) (by decide)))))
    | some a =>
      rcases edcs_six a with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (.of 10 ha (by decide) (by decide))))
      · exact Or.inr (Or.inl (.of 0 ha (by decide) (by decide)))
      · refine Or.inl ⟨σ, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h
        · obtain rfl := List.mem_singleton.1 hy; exact ha
      · exact Or.inr (Or.inl (.of 10 ha (by decide) (by decide)))
      · exact Or.inr (Or.inr (Or.inl (.of 0 ha (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (.of 0 ha (by decide) (by decide)))))
  obtain ⟨a, ha⟩ := edcs_ask P ⟨0, false⟩ 3
  cases a with
  | none => exact Or.inr (Or.inr (Or.inr (Or.inl (.of 0 ha (by decide) (by decide)))))
  | some a =>
    rcases edcs_six a with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (.of 0 ha (by decide) (by decide))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (main _ ha))))
    · exact Or.inr (Or.inl (.of 0 ha (by decide) (by decide)))
    · exact Or.inr (Or.inr (Or.inl (.of 0 ha (by decide) (by decide))))
    · exact Or.inr (Or.inl (.of 6 ha (by decide) (by decide)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (main _ (edcs_refit (c' := 3) (a' := some 1) 6 ha (by decide) (by decide))))))

/-! ## Small starts of the library -/

theorem edcs_corner_toward {P : Program} (h : EdcsOne P 17 0) : EdcsFails P 6 := by
  obtain ⟨σ, h⟩ := h
  exact EdcsFails.of_ref (r := edcToward22) (by decide +kernel)
    (leaf_sound (l := [(17, some 0)]) (fs := [7, 6, 8, 11, 9, 10]) (σ := σ) (List.mem_singleton.2 rfl)
      (by decide +kernel) fun y hy => by
        obtain rfl := List.mem_singleton.1 hy; exact h _ (List.mem_singleton.2 rfl))

theorem edcs_corner_stay {P : Program} (h : EdcsOne P 17 6) : EdcsFails P 6 := by
  obtain ⟨σ, h⟩ := h
  exact EdcsFails.of_ref (r := edcToward23) (by decide +kernel)
    (leaf_sound (l := [(17, none)]) (fs := [5, 4, 0, 3, 1, 2]) (σ := σ) (List.mem_singleton.2 rfl)
      (by decide +kernel) fun y hy => by
        obtain rfl := List.mem_singleton.1 hy; exact h _ (List.mem_singleton.2 rfl))

/-! ## The certificates -/

/-- A start of 16 particles, with the corner view answered 3. -/
def edcsSide3 : EdcsCert where
  s := [(12, 14), (12, 15), (13, 13), (13, 15), (14, 13), (14, 15), (15, 12), (16, 12), (16, 13), (17, 13), (18,
    13), (19, 13), (19, 14), (18, 15), (17, 15), (16, 15)]
  a := [8228200, 2057201, 141202, 522203, 8706204, 512205, 141206, 544207, 2059208, 521209, 525210, 544211,
    2177212, 8706213, 521214, 11215, 0, 1, 2, 4, 5, 14, 11, 12, 100, 101, 102, 104, 105, 114, 111, 112, 0, 1, 2,
    4, 5, 14, 11, 12, 8194201, 11202, 36204, 11205, 512212, 8194214, 1, 3, 2, 5, 15, 9, 14, 13, 12, 101, 103,
    102, 105, 115, 109, 114, 113, 112, 1, 3, 2, 5, 15, 9, 14, 13, 12, 8194200, 8194201, 133202, 133203, 11205,
    8194209, 133213, 8194214, 512215, 1, 0, 2, 4, 6, 7, 8, 14, 13, 10, 101, 100, 102, 104, 106, 107, 108, 114,
    113, 110, 1, 0, 2, 4, 6, 7, 8, 14, 13, 10, 3, 9]
  b := [5, 15, 105, 115, 5, 15, 103, 109, 384205, 24579215, 3, 9, 5, 15, 105, 115, 5, 15, 11205, 512215]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(3, 2)]]
  fr := [(1, 7), (1, 4), (1, 8), (0, 9), (1, 11), (2, 8), (1, 8), (1, 9), (1, 6), (0, 0), (0, 6), (1, 9), (1, 10),
    (1, 11), (0, 0), (2, 11)]

theorem edcsSide3_ok : edcsSide3.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 21 particles, with the corner view answered 3. -/
def edcsPass3 : EdcsCert where
  s := [(12, 13), (12, 14), (13, 12), (12, 15), (14, 12), (12, 16), (14, 13), (13, 16), (15, 13), (14, 16), (15,
    14), (15, 16), (16, 16), (17, 16), (18, 16), (19, 15), (20, 14), (20, 13), (19, 13), (18, 13), (17, 14)]
  a := [8226200, 2085201, 139202, 2083203, 544204, 2059205, 2057206, 522207, 544208, 522209, 2049210, 521211,
    521212, 525213, 8706214, 8321215, 2177216, 548217, 521218, 141219, 8194220, 0, 5, 2, 7, 6, 9, 10, 11, 19,
    14, 18, 17, 16, 100, 105, 102, 107, 106, 109, 110, 111, 119, 114, 118, 117, 116, 0, 5, 2, 7, 6, 9, 10, 11,
    19, 14, 18, 17, 16, 11200, 8194205, 8194206, 11207, 512209, 8194211, 2049214, 512216, 512217, 36218, 11219,
    1, 7, 9, 4, 6, 8, 13, 14, 19, 18, 17, 16, 101, 107, 109, 104, 106, 108, 113, 114, 119, 118, 117, 116, 1, 7,
    9, 4, 6, 8, 13, 14, 19, 18, 17, 16, 512206, 2049207, 11209, 11213, 0, 5, 7, 3, 9, 11, 12, 20, 15, 100, 105,
    107, 103, 109, 111, 112, 120, 115, 0, 5, 7, 3, 9, 11, 12, 20, 15, 11210, 512220, 6, 13]
  b := [10, 20, 110, 120, 10, 20, 106, 113, 1536210, 27220, 6, 13, 10, 20, 110, 120, 10, 20, 11210, 512220]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(3, 3)]]
  fr := [(1, 5), (0, 4), (1, 0), (0, 10), (1, 9), (1, 6), (1, 4), (0, 9), (1, 9), (0, 9), (2, 3), (0, 0), (0, 0),
    (0, 6), (1, 11), (0, 8), (1, 10), (1, 1), (0, 0), (1, 8), (2, 0)]

theorem edcsPass3_ok : edcsPass3.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 9 particles, with the corner view answered 3. -/
def edcsHug3 : EdcsCert where
  s := [(12, 13), (12, 14), (13, 14), (14, 14), (15, 14), (16, 13), (16, 12), (15, 12), (14, 12)]
  a := [36200, 2059201, 522202, 524203, 8706204, 2177205, 548206, 524207, 11208, 0, 1, 2, 8, 7, 4, 6, 100, 101,
    102, 108, 107, 104, 106, 0, 1, 2, 8, 7, 4, 6, 11200, 2049204, 512206, 11207, 512208, 8, 4, 7, 108, 104, 107,
    8, 4, 7, 36207, 2049208, 0, 7, 6, 5, 100, 107, 106, 105, 0, 7, 6, 5, 8, 3, 108, 8, 97208, 8]
  b := [97208, 103, 3, 8]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(3, 0)]]
  fr := [(0, 0), (1, 6), (0, 9), (0, 3), (1, 11), (1, 10), (1, 1), (0, 3), (2, 1)]

theorem edcsHug3_ok : edcsHug3.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 9 particles, with the corner view answered 3. -/
def edcsWait3 : EdcsCert where
  s := [(12, 13), (12, 14), (13, 14), (14, 14), (15, 14), (16, 13), (16, 12), (15, 12), (14, 12)]
  a := [36200, 2059201, 522202, 524203, 8706204, 2177205, 548206, 524207, 11208, 0, 1, 2, 8, 7, 4, 6, 100, 101,
    102, 108, 107, 104, 106, 0, 1, 2, 8, 7, 4, 6, 11200, 2049204, 512206, 11207, 512208, 8, 4, 7, 108, 104, 107,
    8, 4, 7, 36207, 2049208, 0, 7, 6, 5, 100, 107, 106, 105, 0, 7, 6, 5, 8, 3, 108, 8, 102208, 8]
  b := [102208, 103, 3, 8]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(3, 6)]]
  fr := [(0, 0), (1, 6), (0, 9), (0, 3), (1, 11), (1, 10), (1, 1), (0, 3), (2, 1)]

theorem edcsWait3_ok : edcsWait3.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 42 particles, with the corner view answered 3 and the fork view 0. -/
def edcsSectors30 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 18), (12, 21), (14, 17), (12, 22), (15, 17), (12, 23), (15, 18), (16, 16), (13,
    23), (14, 19), (17, 15), (14, 22), (17, 14), (15, 21), (17, 13), (16, 21), (18, 12), (17, 21), (19, 12),
    (17, 22), (18, 20), (20, 12), (18, 22), (19, 20), (21, 12), (19, 22), (22, 12), (20, 21), (22, 13), (21,
    20), (22, 14), (22, 19), (21, 15), (23, 18), (21, 16), (20, 15), (23, 17), (21, 17), (20, 14), (22, 17)]
  a := [8226200, 2083201, 8323202, 2082203, 139204, 2082205, 8739206, 2057207, 2181208, 8324209, 8704210, 8194211,
    2181212, 8323213, 2085214, 139215, 8226216, 522217, 139218, 8737219, 524220, 2057221, 139222, 524223,
    521224, 512225, 525226, 8704227, 548228, 8321229, 2085230, 8320231, 2181232, 8320233, 8741234, 2181235,
    2080236, 2057237, 548238, 2057239, 36240, 521241, 0, 3, 5, 7, 2, 4, 8, 15, 9, 17, 12, 21, 18, 22, 24, 20,
    27, 23, 37, 36, 39, 31, 28, 30, 32, 33, 35, 100, 103, 105, 107, 102, 104, 108, 115, 109, 117, 112, 121, 118,
    122, 124, 120, 127, 123, 137, 136, 139, 131, 128, 130, 132, 133, 135, 0, 3, 5, 7, 2, 4, 8, 15, 9, 17, 12,
    21, 18, 22, 24, 20, 27, 23, 37, 36, 39, 31, 28, 30, 32, 33, 35, 11200, 8194202, 36203, 133204, 2049205,
    8194207, 512208, 8194209, 512212, 36215, 512217, 36218, 11220, 11221, 36222, 512223, 512224, 2049227,
    133228, 36230, 8194231, 2049232, 133233, 512235, 36236, 8194237, 8194239, 0, 3, 5, 2, 4, 10, 11, 13, 6, 16,
    14, 19, 21, 24, 20, 25, 23, 40, 27, 34, 28, 41, 31, 30, 32, 38, 33, 100, 103, 105, 102, 104, 110, 111, 113,
    106, 116, 114, 119, 121, 124, 120, 125, 123, 140, 127, 134, 128, 141, 131, 130, 132, 138, 133, 0, 3, 5, 2,
    4, 10, 11, 13, 6, 16, 14, 19, 21, 24, 20, 25, 23, 40, 27, 34, 28, 41, 31, 30, 32, 38, 33, 8194200, 133202,
    8194203, 36204, 11205, 2049206, 8194210, 512211, 8194213, 36214, 36216, 133219, 133220, 8194221, 36223,
    11224, 36225, 512227, 36228, 2049230, 512231, 512232, 2049233, 11234, 512238, 8194240, 512241, 0, 2, 3, 5,
    1, 7, 13, 4, 6, 10, 17, 16, 9, 21, 18, 19, 20, 14, 24, 29, 27, 23, 26, 31, 34, 36, 41, 28, 30, 32, 38, 35,
    33, 100, 102, 103, 105, 101, 107, 113, 104, 106, 110, 117, 116, 109, 121, 118, 119, 120, 114, 124, 129, 127,
    123, 126, 131, 134, 136, 141, 128, 130, 132, 138, 135, 133, 0, 2, 3, 5, 1, 7, 13, 4, 6, 10, 17, 16, 9, 21,
    18, 19, 20, 14, 24, 29, 27, 23, 26, 31, 34, 36, 41, 28, 30, 32, 38, 35, 33, 40, 25, 11, 8, 37, 22, 12, 39,
    15, 140, 125, 111, 40, 25, 11, 1538240, 24580225, 96211, 108, 137, 122, 8, 37, 22]
  b := [112, 139, 115, 12, 39, 15, 40, 25, 11, 140, 125, 111, 40, 25, 11, 4097240, 19225, 261211, 40, 25, 11, 140,
    125, 111, 40, 25, 11, 133240, 2049225, 11211, 8194208, 36237, 512222, 40, 25, 11, 8, 37, 22, 140, 125, 111,
    108, 137, 122, 40, 25, 11, 8, 37, 22, 36240, 512225, 8194211, 133208, 2049237, 11222, 40, 25, 11, 8, 37, 22,
    140, 125, 111, 108, 137, 122, 40, 25, 11, 8, 37, 22, 1538240, 24580225, 96211]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 0)], [(3, 1), (2048, 2)]]
  fr := [(1, 5), (0, 10), (0, 2), (0, 1), (1, 0), (0, 1), (2, 3), (1, 4), (1, 2), (0, 11), (1, 3), (3, 7), (1, 2),
    (0, 2), (0, 4), (1, 0), (1, 5), (0, 9), (1, 0), (2, 1), (0, 3), (1, 4), (1, 0), (0, 3), (0, 0), (3, 11), (0,
    6), (1, 3), (1, 1), (0, 8), (0, 4), (0, 5), (1, 2), (0, 5), (2, 5), (1, 2), (0, 7), (1, 4), (1, 1), (1, 4),
    (3, 9), (0, 0)]

theorem edcsSectors30_ok : edcsSectors30.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 51 particles, with the corner view answered 3 and the fork view 0. -/
def edcsPlusOne30 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 18), (13, 20), (14, 17), (13, 21), (14, 19), (15, 17), (14, 16), (14, 21), (16,
    17), (14, 15), (15, 21), (17, 16), (15, 14), (16, 21), (18, 15), (16, 14), (17, 21), (19, 14), (17, 14),
    (17, 22), (20, 13), (17, 23), (21, 13), (18, 23), (16, 24), (21, 14), (22, 12), (19, 23), (15, 25), (23,
    12), (20, 22), (14, 25), (23, 13), (20, 21), (14, 24), (23, 14), (19, 21), (21, 20), (14, 23), (24, 14),
    (22, 15), (21, 19), (25, 14), (21, 16), (21, 18), (25, 15), (21, 17), (24, 16), (23, 17)]
  a := [8228200, 2059201, 8323202, 8737203, 2188204, 2059205, 133206, 524207, 2083208, 522209, 8704210, 8228211,
    524212, 8321213, 141214, 525215, 8320216, 525217, 548218, 8324219, 512220, 2082221, 141222, 2186223,
    8739224, 521225, 8321226, 2049227, 141228, 8706229, 8706230, 544231, 2177232, 2059233, 2085234, 8741235,
    2083236, 2184237, 11238, 2177239, 36240, 525241, 8320242, 2080243, 544244, 8226245, 2082246, 2177247,
    2083248, 8321249, 8194250, 0, 1, 5, 8, 6, 9, 40, 33, 14, 7, 12, 15, 26, 20, 13, 21, 16, 19, 38, 29, 22, 32,
    27, 48, 46, 43, 39, 28, 42, 31, 50, 41, 47, 100, 101, 105, 108, 106, 109, 140, 133, 114, 107, 112, 115, 126,
    120, 113, 121, 116, 119, 138, 129, 122, 132, 127, 148, 146, 143, 139, 128, 142, 131, 150, 141, 147, 0, 1, 5,
    8, 6, 9, 40, 33, 14, 7, 12, 15, 26, 20, 13, 21, 16, 19, 38, 29, 22, 32, 27, 48, 46, 43, 39, 28, 42, 31, 50,
    41, 47, 11200, 8194205, 8194206, 133207, 8194208, 11209, 512213, 36214, 36215, 133219, 8194220, 11221,
    36222, 512226, 36227, 2049229, 133231, 8194233, 512238, 512239, 512240, 36241, 2049242, 2049243, 512247,
    8194248, 36250, 0, 8, 9, 33, 4, 40, 36, 7, 6, 14, 17, 10, 21, 26, 13, 15, 18, 23, 20, 38, 29, 19, 48, 27,
    45, 50, 43, 37, 42, 31, 49, 41, 47, 100, 108, 109, 133, 104, 140, 136, 107, 106, 114, 117, 110, 121, 126,
    113, 115, 118, 123, 120, 138, 129, 119, 148, 127, 145, 150, 143, 137, 142, 131, 149, 141, 147, 0, 8, 9, 33,
    4, 40, 36, 7, 6, 14, 17, 21, 26, 13, 10, 15, 18, 23, 20, 38, 29, 19, 48, 27, 45, 50, 43, 37, 42, 31, 49, 41,
    47, 8194200, 2049204, 133206, 11207, 133208, 2049209, 11210, 512213, 36215, 2049218, 11219, 512220, 2049221,
    133223, 11226, 2049227, 512229, 36231, 11237, 11238, 36240, 2049241, 133242, 133243, 133245, 8194248,
    8194250, 0, 8, 5, 9, 2, 3, 11, 4, 6, 40, 21, 30, 7, 23, 20, 10, 15, 18, 26, 13, 25, 29, 48, 38, 19, 45, 35,
    22, 24, 27, 39, 50, 43, 34, 42, 37, 31, 41, 44, 100, 108, 105, 109, 102, 103, 111, 104, 106, 140, 121, 130,
    107, 123, 120, 110, 115, 118, 126, 113, 125, 129, 148, 138, 119, 145, 135, 122, 124, 127, 139, 150, 143,
    134, 142, 137, 131, 141, 144, 0, 8, 5, 9, 2, 3, 11, 4, 6, 40, 21, 30, 7, 23, 20, 10, 15, 18, 26, 13, 25, 29,
    48, 38, 19, 45, 35, 22, 24, 27, 39, 50, 43, 34, 42, 37, 31, 41, 44, 8194206, 133210, 36212, 512216, 11218,
    11220, 36227, 512238, 2049240, 2049245, 8194246, 133250]
  b := [12, 10, 16, 45, 46, 18, 112, 110, 116, 145, 146, 118, 12, 10, 16, 45, 46, 18, 2049212, 8194210, 11216,
    36245, 133246, 512218, 27, 50, 38, 40, 6, 20, 127, 150, 138, 140, 106, 120, 12, 10, 16, 45, 46, 18, 27, 50,
    38, 40, 6, 20, 257227, 1026250, 4099238, 16388240, 21206, 64220, 27, 50, 38, 40, 6, 20, 112, 110, 116, 145,
    146, 118, 127, 150, 138, 140, 106, 120, 12, 10, 16, 45, 46, 18, 27, 50, 38, 40, 6, 20, 36227, 133250,
    512238, 2049240, 8194206, 11220, 36212, 133210, 512216, 2049245, 8194246, 11218]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 0)], [(2048, 4)]]
  fr := [(1, 7), (1, 6), (0, 2), (2, 1), (2, 4), (1, 6), (3, 1), (0, 3), (0, 10), (0, 9), (1, 3), (1, 7), (0, 3),
    (0, 8), (1, 8), (0, 6), (0, 5), (0, 6), (1, 1), (0, 11), (3, 2), (0, 1), (1, 8), (2, 2), (2, 3), (0, 0), (0,
    8), (3, 3), (1, 8), (1, 11), (1, 11), (1, 9), (1, 10), (1, 6), (0, 4), (2, 5), (0, 10), (2, 0), (3, 5), (1,
    10), (3, 0), (0, 6), (0, 5), (0, 7), (1, 9), (1, 5), (0, 1), (1, 10), (0, 10), (0, 8), (3, 4)]

theorem edcsPlusOne30_ok : edcsPlusOne30.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 48 particles, with the corner view answered 3 and the fork view 0. -/
def edcsRest30 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 18), (13, 20), (14, 17), (13, 21), (14, 19), (15, 16), (14, 21), (16, 15), (14,
    22), (15, 20), (17, 14), (14, 23), (16, 20), (18, 14), (14, 24), (16, 21), (19, 14), (15, 24), (20, 14),
    (16, 24), (20, 15), (21, 13), (17, 24), (19, 16), (22, 13), (18, 24), (18, 16), (22, 14), (23, 12), (19,
    24), (24, 12), (20, 23), (24, 13), (20, 22), (24, 14), (19, 22), (21, 21), (24, 15), (21, 20), (24, 16),
    (20, 20), (22, 19), (24, 17), (20, 19), (23, 18), (21, 18)]
  a := [8228200, 2057201, 8324202, 8741203, 8321204, 2057205, 133206, 8323207, 8741208, 8323209, 2082210, 141211,
    141212, 2082213, 544214, 524215, 2059216, 2049217, 524218, 521219, 8737220, 521221, 2177222, 139223, 525224,
    8706225, 8737226, 522227, 11228, 2049229, 139230, 8706231, 544232, 2181233, 2080234, 8739235, 2083236,
    11237, 2181238, 2085239, 8739240, 2085241, 2059242, 8320243, 2177244, 8228245, 8320246, 133247, 1, 2, 3, 6,
    8, 13, 11, 14, 17, 15, 28, 27, 25, 37, 20, 22, 45, 42, 35, 33, 47, 40, 26, 29, 30, 46, 34, 101, 102, 103,
    106, 108, 113, 111, 114, 117, 115, 128, 127, 125, 137, 120, 122, 145, 142, 135, 133, 147, 140, 126, 129,
    130, 146, 134, 1, 2, 6, 3, 13, 11, 8, 14, 17, 15, 28, 27, 25, 37, 22, 20, 45, 42, 35, 33, 47, 40, 29, 26,
    30, 46, 34, 11201, 11202, 8194203, 133206, 8194208, 133211, 11213, 133215, 36220, 2049222, 36226, 2049227,
    2049229, 133230, 2049233, 133234, 512235, 11237, 512240, 11242, 2049246, 0, 1, 5, 13, 4, 3, 16, 19, 9, 11,
    12, 24, 15, 42, 35, 31, 22, 23, 38, 33, 30, 26, 32, 36, 41, 44, 46, 100, 101, 105, 113, 104, 103, 116, 119,
    109, 111, 112, 124, 115, 142, 135, 131, 122, 123, 138, 133, 130, 126, 132, 136, 141, 144, 146, 0, 1, 5, 13,
    4, 3, 16, 19, 9, 11, 24, 15, 12, 42, 35, 31, 22, 23, 38, 33, 30, 26, 32, 36, 41, 46, 44, 8194200, 11204,
    11205, 36209, 8194211, 8194212, 11213, 11214, 133215, 512216, 8194219, 36222, 133223, 2049224, 133225,
    512231, 36232, 133236, 2049238, 512241, 512242, 36244, 2049245, 2049246, 0, 13, 2, 5, 16, 4, 10, 9, 7, 6, 8,
    19, 21, 11, 14, 27, 12, 25, 42, 37, 24, 31, 15, 18, 23, 20, 22, 45, 40, 29, 43, 38, 36, 39, 44, 46, 32, 34,
    41, 100, 113, 102, 105, 116, 104, 110, 109, 107, 106, 108, 119, 121, 111, 114, 127, 112, 125, 142, 137, 124,
    131, 115, 118, 123, 120, 122, 145, 140, 129, 143, 138, 136, 139, 144, 146, 132, 134, 141, 0, 13, 2, 5, 16,
    4, 10, 9, 7, 6, 8, 19, 21, 11, 14, 27, 12, 25, 42, 37, 24, 31, 15, 18, 23, 20, 22, 45, 40, 29, 43, 38, 36,
    39, 44, 46, 32, 34, 41, 8194206, 36211, 2049214, 11217, 512222, 11225, 133228, 36229, 512237, 8194242,
    133245, 2049247, 11, 22, 25, 42, 14, 45, 111, 122, 125, 142, 114, 145, 11, 22, 25, 42, 14, 45, 2049211,
    11222, 512225, 133242, 36214, 8194245, 17, 28, 29, 47, 6, 37, 117, 128, 129, 147, 106, 137, 11, 22, 25, 42,
    14, 45, 17, 28, 29, 47, 6, 37, 16390217, 70228, 262229, 1030247, 22206, 4102237, 111, 122, 125, 142, 114,
    145, 11, 22, 25, 42, 14, 45, 36211, 512222, 11225, 8194242, 2049214, 133245]
  b := [11, 22, 25, 42, 14, 45, 111, 122, 125, 142, 114, 145, 11, 22, 25, 42, 14, 45, 512211, 8194222, 2049225,
    36242, 133214, 11245, 11, 22, 25, 42, 14, 45, 17, 28, 29, 47, 6, 37, 16390217, 70228, 262229, 1030247,
    22206, 4102237, 111, 122, 125, 142, 114, 145, 11, 22, 25, 42, 14, 45, 8194211, 36222, 133225, 512242, 11214,
    2049245, 11, 22, 25, 42, 14, 45, 111, 122, 125, 142, 114, 145, 11, 22, 25, 42, 14, 45, 36211, 512222, 11225,
    8194242, 2049214, 133245]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 0)], [(2048, 6)]]
  fr := [(1, 7), (1, 4), (0, 11), (2, 5), (0, 8), (1, 4), (3, 1), (0, 2), (2, 5), (0, 2), (0, 1), (1, 8), (1, 8),
    (0, 1), (1, 9), (0, 3), (1, 6), (3, 0), (0, 3), (0, 0), (2, 1), (0, 0), (1, 10), (1, 0), (0, 6), (1, 11),
    (2, 1), (0, 9), (3, 2), (3, 3), (1, 0), (1, 11), (1, 9), (1, 2), (0, 7), (2, 3), (0, 10), (3, 5), (1, 2),
    (0, 4), (2, 3), (0, 4), (1, 6), (0, 5), (1, 10), (1, 7), (0, 5), (3, 4)]

theorem edcsRest30_ok : edcsRest30.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 48 particles, with the corner view answered 3 and the fork view 0. -/
def edcsPlusTwo30 : EdcsCert where
  s := [(12, 20), (12, 21), (13, 19), (12, 22), (14, 19), (13, 18), (13, 22), (15, 19), (14, 17), (13, 23), (14,
    21), (15, 16), (14, 23), (15, 21), (16, 15), (15, 23), (17, 15), (15, 24), (18, 14), (16, 24), (19, 13),
    (17, 24), (20, 13), (18, 24), (20, 14), (21, 12), (19, 23), (19, 15), (22, 12), (20, 23), (19, 22), (23,
    12), (21, 22), (19, 21), (23, 13), (22, 21), (24, 13), (22, 14), (22, 20), (24, 14), (21, 15), (21, 20),
    (23, 19), (24, 15), (21, 19), (23, 18), (24, 16), (23, 17)]
  a := [8226200, 2082201, 2188202, 2057203, 522204, 8226205, 8739206, 512207, 8320208, 2057209, 141210, 8323211,
    524212, 512213, 141214, 544215, 8706216, 2059217, 8320218, 521219, 139220, 524221, 8741222, 8704223,
    2177224, 139225, 2186226, 8194227, 524228, 8704229, 2080230, 548231, 8320232, 36233, 2184234, 2181235,
    548236, 8324237, 8737238, 2082239, 8194240, 2059241, 2181242, 2085243, 36244, 2082245, 2177246, 8228247, 3,
    9, 10, 12, 7, 13, 15, 17, 14, 16, 18, 20, 27, 33, 24, 25, 40, 44, 41, 35, 47, 45, 42, 46, 103, 109, 110,
    112, 107, 113, 115, 117, 114, 116, 118, 120, 127, 133, 124, 125, 140, 144, 141, 135, 147, 145, 142, 146, 3,
    9, 10, 12, 7, 13, 15, 17, 14, 16, 18, 20, 27, 33, 24, 25, 40, 44, 41, 35, 47, 45, 42, 46, 8194203, 133207,
    11209, 8194210, 512212, 8194214, 36215, 512216, 512217, 8194218, 133220, 36224, 36225, 11233, 512235,
    2049240, 512241, 2049242, 36245, 36246, 8194247, 0, 3, 5, 6, 9, 8, 10, 16, 7, 15, 21, 20, 23, 33, 25, 22,
    24, 40, 41, 29, 38, 31, 47, 35, 36, 39, 42, 100, 103, 105, 106, 109, 108, 110, 116, 107, 115, 121, 120, 123,
    133, 125, 122, 124, 140, 141, 129, 138, 131, 147, 135, 136, 139, 142, 0, 3, 5, 6, 9, 8, 10, 16, 7, 15, 21,
    20, 23, 33, 25, 22, 24, 40, 41, 29, 38, 31, 47, 35, 36, 39, 42, 11200, 11203, 11205, 2049206, 2049208,
    512209, 36210, 36213, 2049215, 11216, 8194220, 133221, 11222, 2049223, 512224, 133225, 512227, 2049229,
    133231, 2049235, 133236, 133238, 11239, 8194241, 36242, 8194244, 133247, 0, 5, 1, 6, 9, 2, 4, 10, 12, 8, 15,
    16, 21, 20, 18, 30, 26, 23, 24, 22, 41, 32, 29, 28, 37, 47, 45, 38, 31, 34, 39, 36, 42, 100, 105, 101, 106,
    109, 102, 104, 110, 112, 108, 115, 116, 121, 120, 118, 130, 126, 123, 124, 122, 141, 132, 129, 128, 137,
    147, 145, 138, 131, 134, 139, 136, 142, 0, 5, 1, 6, 9, 2, 4, 10, 12, 8, 15, 16, 21, 20, 18, 30, 26, 23, 24,
    22, 41, 32, 29, 28, 37, 47, 45, 38, 31, 34, 39, 36, 42, 11204, 133206, 11209, 512210, 8194212, 36215,
    512216, 36218, 133220, 2049222, 8194224, 2049230, 133237, 11238, 36241, 2049242, 512245, 8194247, 3, 6, 4,
    9, 10, 17, 11, 12, 16, 13, 15, 19, 14, 20, 18, 27, 25, 22, 41, 30, 24, 44, 37, 45, 47, 38, 43, 46, 42, 35,
    103, 106, 104, 109, 110, 117, 111, 112, 116, 113, 115, 119, 114, 120, 118, 127, 125, 122, 141, 130, 124,
    144, 137, 145, 147, 138, 143, 146, 142, 135, 3, 6, 4, 9, 10, 17, 11, 12, 16, 13, 15, 19, 14, 20, 18, 27, 25,
    22, 41, 30, 24, 44, 37, 45, 47, 38, 43, 46, 42, 35, 11210, 512213, 133224, 8194227, 2049241, 36244, 13, 27,
    44, 113, 127, 144, 13, 27, 44, 36240, 512233, 8194207, 11213, 133227, 2049244, 13, 27, 44, 113, 127, 144,
    13, 27, 44, 512213, 8194227, 36244, 13, 27, 44, 113, 127, 144, 13, 27, 44, 40, 33, 7, 20213, 256227,
    4098244, 140, 133, 107, 40, 33, 7, 2049240, 11233, 133207, 10, 24, 41, 40, 33, 7, 110, 124, 141, 140, 133,
    107, 10, 24, 41, 13, 27, 44, 40, 33, 7, 67240, 1029233, 16385207]
  b := [113, 127, 144, 13, 27, 44, 2049213, 11227, 133244, 13, 27, 44, 113, 127, 144, 13, 27, 44, 40, 33, 7, 20213,
    256227, 4098244, 140, 133, 107, 40, 33, 7, 512240, 8194233, 36207, 40, 33, 7, 140, 133, 107, 13, 27, 44, 40,
    33, 7, 67240, 1029233, 16385207]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 0)], [(2048, 1)]]
  fr := [(1, 5), (0, 1), (2, 4), (1, 4), (0, 9), (1, 5), (2, 3), (3, 0), (0, 5), (1, 4), (1, 8), (0, 2), (0, 3), (3,
    11), (1, 8), (1, 9), (1, 11), (1, 6), (0, 5), (0, 0), (1, 0), (0, 3), (2, 5), (1, 3), (1, 10), (1, 0), (2,
    2), (3, 7), (0, 3), (1, 3), (0, 7), (1, 1), (0, 5), (3, 4), (2, 0), (1, 2), (1, 1), (0, 11), (2, 1), (0, 1),
    (3, 2), (1, 6), (1, 2), (0, 4), (3, 9), (0, 1), (1, 10), (1, 7)]

theorem edcsPlusTwo30_ok : edcsPlusTwo30.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 16 particles, with the corner view answered 3 and the fork view 0. -/
def edcsDrift30 : EdcsCert where
  s := [(18, 14), (18, 13), (17, 15), (17, 13), (16, 16), (17, 12), (16, 14), (16, 12), (15, 13), (14, 14), (13,
    15), (12, 16), (12, 17), (12, 18), (13, 18), (14, 17)]
  a := [2177200, 544201, 8321202, 2186203, 8194204, 548205, 8194206, 139207, 8321208, 8324209, 8323210, 8226211,
    2080212, 2059213, 8706214, 133215, 0, 2, 4, 6, 7, 8, 9, 14, 10, 100, 102, 104, 106, 107, 108, 109, 114, 110,
    0, 2, 4, 6, 7, 8, 9, 14, 10, 133200, 8194202, 512204, 2049206, 133207, 36208, 8194209, 36210, 2049214, 2, 3,
    8, 7, 13, 12, 11, 102, 103, 108, 107, 113, 112, 111, 2, 3, 8, 7, 13, 12, 11, 512202, 133203, 512208, 36211,
    11212, 2049213, 0, 1, 5, 2, 4, 8, 15, 9, 14, 100, 101, 105, 102, 104, 108, 115, 109, 114, 0, 1, 5, 2, 4, 8,
    15, 9, 14, 2049200, 36201, 512202, 11204, 512205, 11207, 36208, 133209, 2049215, 0, 1, 2, 5, 4, 3, 8, 7, 12,
    9, 10, 13, 11, 100, 101, 102, 105, 104, 103, 108, 107, 112, 109, 110, 113, 111, 0, 1, 2, 5, 4, 3, 8, 7, 12,
    9, 10, 13, 11, 2049204, 15, 4, 115, 104, 15, 4, 115, 15, 36215, 2049204, 15, 115, 15, 2049215, 15, 4, 115,
    15, 65215, 6, 15, 106, 6, 65206]
  b := [115, 15, 115, 104, 15, 4, 115, 15, 36215, 2049204, 15, 115, 15, 2049215, 6, 15, 4, 106, 115, 6, 15, 65215,
    15, 106, 6, 65206]
  w := [4, 6, 15]
  ks := [[(65, 1)], [(17, 3)], [(273, 0)], [(2048, 5)]]
  fr := [(1, 10), (1, 9), (0, 8), (2, 2), (0, 0), (1, 1), (3, 2), (1, 0), (0, 8), (0, 11), (0, 2), (1, 5), (0, 7),
    (1, 6), (1, 11), (3, 2)]

theorem edcsDrift30_ok : edcsDrift30.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 36 particles, with the corner view answered 3 and the fork view 1. -/
def edcsSectors31 : EdcsCert where
  s := [(12, 22), (12, 23), (13, 21), (13, 23), (14, 21), (13, 20), (14, 23), (14, 19), (15, 23), (15, 18), (16,
    23), (16, 17), (17, 23), (17, 16), (18, 23), (18, 15), (19, 23), (19, 14), (20, 23), (20, 13), (21, 22),
    (21, 12), (22, 22), (21, 21), (22, 12), (23, 21), (22, 13), (23, 20), (23, 13), (21, 14), (23, 19), (23,
    14), (23, 18), (23, 15), (23, 17), (23, 16)]
  a := [8228200, 2059201, 2185202, 521203, 512204, 8228205, 525206, 8320207, 522208, 8320209, 522210, 8320211,
    524212, 8324213, 524214, 8324215, 524216, 8321217, 8706218, 8323219, 2189220, 141221, 8706222, 36223,
    544224, 2177225, 2187226, 2085227, 544228, 8194229, 2083230, 2082231, 2080232, 2082233, 2080234, 2082235, 0,
    1, 2, 3, 11, 12, 19, 21, 20, 24, 26, 22, 35, 27, 25, 100, 101, 102, 103, 111, 112, 119, 121, 120, 124, 126,
    122, 135, 127, 125, 0, 1, 2, 3, 11, 12, 19, 21, 20, 24, 26, 22, 35, 27, 25, 8194200, 8194202, 8194203,
    2049211, 133212, 36219, 512220, 512222, 36224, 36226, 512227, 11235, 0, 9, 11, 12, 14, 22, 35, 24, 33, 100,
    109, 111, 112, 114, 122, 135, 124, 133, 0, 9, 11, 12, 14, 22, 35, 24, 33, 36200, 2049201, 11209, 512211,
    36212, 2049214, 11221, 8194222, 512224, 133225, 133233, 8194235, 0, 2, 6, 9, 10, 13, 14, 17, 26, 33, 20, 22,
    24, 34, 30, 100, 102, 106, 109, 110, 113, 114, 117, 126, 133, 120, 122, 124, 134, 130, 0, 2, 6, 9, 10, 13,
    14, 17, 26, 33, 20, 22, 24, 34, 30, 512202, 36206, 133209, 2049210, 11213, 11214, 512217, 36220, 8194226,
    8194230, 2049233, 133234, 1, 2, 5, 3, 7, 9, 8, 10, 13, 15, 14, 19, 16, 18, 26, 21, 28, 31, 33, 32, 20, 25,
    34, 27, 101, 102, 105, 103, 107, 109, 108, 110, 113, 115, 114, 119, 116, 118, 126, 121, 128, 131, 133, 132,
    120, 125, 134, 127, 1, 2, 5, 3, 7, 9, 8, 10, 13, 15, 14, 19, 16, 18, 26, 21, 28, 31, 33, 32, 20, 25, 34, 27,
    29, 23, 4, 11, 35, 12, 17, 30, 6, 129, 123, 104, 29, 23, 4, 1538229, 24580223, 96204, 111, 135, 112, 11, 35,
    12]
  b := [117, 130, 106, 17, 30, 6, 29, 23, 4, 129, 123, 104, 29, 23, 4, 4097229, 19223, 261204, 29, 23, 4, 129, 123,
    104, 29, 23, 4, 133229, 2049223, 11204, 8194211, 36235, 512212, 29, 23, 4, 11, 35, 12, 129, 123, 104, 111,
    135, 112, 29, 23, 4, 11, 35, 12, 36229, 512223, 8194204, 133211, 2049235, 11212, 29, 23, 4, 11, 35, 12, 129,
    123, 104, 111, 135, 112, 29, 23, 4, 11, 35, 12, 1538229, 24580223, 96204]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 1)], [(3, 1), (2048, 2)]]
  fr := [(1, 7), (1, 6), (2, 0), (0, 0), (3, 7), (1, 7), (0, 6), (0, 5), (0, 9), (0, 5), (0, 9), (0, 5), (0, 3), (0,
    11), (0, 3), (0, 11), (0, 3), (0, 8), (1, 11), (0, 2), (2, 4), (1, 8), (1, 11), (3, 11), (1, 9), (1, 10),
    (2, 2), (0, 4), (1, 9), (3, 9), (0, 10), (0, 1), (0, 7), (0, 1), (0, 7), (0, 1)]

theorem edcsSectors31_ok : edcsSectors31.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 45 particles, with the corner view answered 3 and the fork view 1. -/
def edcsPlusOne31 : EdcsCert where
  s := [(12, 23), (13, 23), (13, 24), (14, 22), (14, 24), (15, 22), (15, 24), (16, 24), (16, 25), (17, 23), (18,
    22), (19, 21), (20, 21), (19, 20), (18, 20), (20, 19), (18, 19), (20, 18), (17, 19), (19, 18), (21, 17),
    (16, 20), (17, 18), (22, 17), (21, 16), (17, 17), (23, 17), (17, 16), (24, 17), (16, 16), (18, 15), (24,
    18), (25, 16), (19, 14), (24, 19), (20, 13), (24, 20), (21, 13), (23, 21), (21, 14), (22, 12), (23, 22),
    (22, 21), (20, 15), (22, 20)]
  a := [11200, 8738201, 2057202, 139203, 524204, 512205, 522206, 8738207, 2049208, 8321209, 8321210, 2187211,
    512212, 8736213, 2059214, 2177215, 8738216, 8740217, 2189218, 141219, 2185220, 8194221, 2083222, 525223,
    36224, 2083225, 525226, 8740227, 8736228, 11229, 8324230, 2080231, 133232, 8320233, 2082234, 139235,
    2181236, 8740237, 8736238, 2181239, 133240, 2049241, 2057242, 8194243, 36244, 1, 2, 3, 29, 21, 7, 8, 27, 22,
    18, 14, 10, 19, 11, 35, 15, 12, 37, 39, 24, 20, 23, 42, 38, 28, 36, 32, 101, 102, 103, 129, 121, 107, 108,
    127, 122, 118, 114, 110, 119, 111, 135, 115, 112, 137, 139, 124, 120, 123, 142, 138, 128, 136, 132, 1, 2, 3,
    29, 21, 7, 8, 27, 22, 18, 14, 10, 19, 11, 35, 15, 12, 37, 39, 24, 20, 23, 42, 38, 28, 36, 32, 2049201,
    8194202, 133203, 2049207, 512210, 8194211, 8194212, 8194214, 512215, 36218, 36219, 512220, 36221, 8194222,
    36223, 512224, 11227, 133228, 36235, 512236, 11237, 133238, 2049239, 11242, 1, 3, 2, 4, 21, 5, 6, 25, 14, 9,
    30, 35, 33, 43, 19, 15, 37, 24, 12, 39, 44, 42, 26, 31, 34, 38, 36, 101, 103, 102, 104, 121, 105, 106, 125,
    114, 109, 130, 135, 133, 143, 119, 115, 137, 124, 112, 139, 144, 142, 126, 131, 134, 138, 136, 1, 3, 2, 4,
    21, 5, 6, 25, 14, 9, 30, 35, 33, 43, 19, 15, 37, 24, 12, 39, 44, 42, 26, 31, 34, 38, 36, 36201, 2049202,
    8194203, 2049205, 11206, 8194209, 11212, 36214, 8194215, 512219, 133221, 2049224, 36225, 512226, 133230,
    2049231, 11235, 133236, 512237, 8194238, 36239, 512242, 11243, 133244, 0, 2, 3, 7, 22, 27, 18, 16, 11, 10,
    35, 13, 17, 20, 42, 40, 39, 23, 41, 28, 36, 100, 102, 103, 107, 122, 127, 118, 116, 111, 110, 135, 113, 117,
    120, 142, 140, 139, 123, 141, 128, 136, 0, 2, 3, 7, 22, 27, 18, 16, 11, 10, 35, 13, 17, 20, 42, 40, 39, 23,
    41, 28, 36, 11207, 512208, 8194210, 512211, 11213, 133216, 2049217, 8194218, 36220, 36222, 512223, 133227,
    2049228, 8194229, 36232, 1, 6, 29, 22, 21, 7, 27, 25, 8, 16, 11, 9, 30, 18, 10, 37, 17, 13, 12, 24, 20, 23,
    26, 31, 38, 32, 28, 101, 106, 129, 122, 121, 107, 127, 125, 108, 116, 111, 109, 130, 118, 110, 137, 117,
    113, 112, 124, 120, 123, 126, 131, 138, 132, 128, 1, 6, 29, 22, 21, 7, 27, 25, 8, 16, 11, 9, 30, 18, 10, 37,
    17, 13, 12, 24, 20, 23, 26, 31, 38, 32, 28, 11211, 512212, 133218, 2049220, 8194221, 36224]
  b := [14, 18, 19, 20, 15, 11, 114, 118, 119, 120, 115, 111, 14, 18, 19, 20, 15, 11, 2049214, 8194218, 11219,
    36220, 133215, 512211, 24, 44, 12, 5, 21, 43, 124, 144, 112, 105, 121, 143, 14, 18, 19, 20, 15, 11, 24, 44,
    12, 5, 21, 43, 257224, 1026244, 4099212, 16388205, 21221, 64243, 24, 44, 12, 5, 21, 43, 114, 118, 119, 120,
    115, 111, 124, 144, 112, 105, 121, 143, 14, 18, 19, 20, 15, 11, 24, 44, 12, 5, 21, 43, 36224, 133244,
    512212, 2049205, 8194221, 11243, 36214, 133218, 512219, 2049220, 8194215, 11211]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 1)], [(2048, 4)]]
  fr := [(0, 0), (2, 1), (1, 4), (1, 0), (0, 3), (3, 0), (0, 9), (2, 1), (0, 0), (0, 8), (0, 8), (2, 2), (3, 5), (2,
    5), (1, 6), (1, 10), (2, 1), (2, 3), (2, 4), (1, 8), (2, 0), (3, 1), (0, 10), (0, 6), (3, 3), (0, 10), (0,
    6), (2, 3), (2, 5), (0, 0), (0, 11), (0, 7), (0, 0), (0, 5), (0, 1), (1, 0), (1, 2), (2, 3), (2, 5), (1, 2),
    (0, 0), (0, 0), (1, 4), (3, 2), (3, 4)]

theorem edcsPlusOne31_ok : edcsPlusOne31.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 51 particles, with the corner view answered 3 and the fork view 1. -/
def edcsRest31 : EdcsCert where
  s := [(12, 23), (12, 24), (13, 22), (12, 25), (14, 21), (13, 25), (15, 20), (14, 25), (16, 20), (15, 19), (15,
    24), (16, 21), (14, 19), (16, 24), (14, 18), (17, 23), (15, 17), (18, 23), (17, 22), (16, 17), (15, 16),
    (19, 22), (16, 15), (19, 21), (16, 14), (20, 20), (17, 13), (21, 20), (20, 19), (18, 12), (22, 20), (21,
    18), (19, 12), (23, 20), (20, 12), (24, 19), (20, 13), (25, 18), (20, 14), (25, 17), (20, 15), (25, 16),
    (21, 15), (19, 16), (24, 16), (22, 14), (18, 16), (24, 15), (23, 14), (23, 15), (22, 16)]
  a := [8226200, 2085201, 8323202, 2059203, 8321204, 521205, 2187206, 8704207, 544208, 544209, 139210, 2049211,
    2059212, 8704213, 8226214, 2185215, 2187216, 8704217, 36218, 512219, 8226220, 2177221, 2181222, 8228223,
    8226224, 2185225, 8323226, 525227, 8228228, 141229, 521230, 133231, 521232, 8704233, 548234, 8323235,
    2085236, 2177237, 2083238, 2085239, 2189240, 548241, 8706242, 8706243, 2057244, 141245, 11246, 548247,
    548248, 2189249, 8194250, 14, 16, 9, 8, 11, 15, 46, 17, 43, 23, 28, 42, 31, 48, 49, 114, 116, 109, 108, 111,
    115, 146, 117, 143, 123, 128, 142, 131, 148, 149, 14, 16, 9, 8, 11, 15, 46, 17, 43, 23, 28, 42, 31, 48, 49,
    133209, 11211, 11214, 512215, 8194216, 2049217, 11223, 2049231, 2049242, 133246, 133248, 36249, 2, 16, 4, 6,
    9, 11, 46, 15, 23, 36, 38, 40, 42, 25, 27, 31, 30, 49, 102, 116, 104, 106, 109, 111, 146, 115, 123, 136,
    138, 140, 142, 125, 127, 131, 130, 149, 2, 16, 4, 6, 9, 11, 46, 15, 23, 36, 38, 40, 42, 25, 27, 31, 30, 49,
    36202, 11204, 2049206, 11208, 8194209, 512211, 8194215, 36216, 512223, 133225, 2049227, 2049228, 8194230,
    36231, 512236, 133238, 11240, 36242, 133243, 8194246, 512249, 0, 1, 3, 14, 5, 6, 7, 20, 24, 19, 13, 26, 9,
    18, 29, 23, 32, 17, 34, 42, 25, 40, 50, 48, 33, 47, 35, 41, 39, 37, 100, 101, 103, 114, 105, 106, 107, 120,
    124, 119, 113, 126, 109, 118, 129, 123, 132, 117, 134, 142, 125, 140, 150, 148, 133, 147, 135, 141, 139,
    137, 0, 1, 3, 14, 5, 6, 7, 20, 24, 19, 13, 26, 9, 18, 29, 23, 32, 17, 34, 42, 25, 40, 50, 48, 33, 47, 35,
    41, 39, 37, 36200, 8194201, 2049203, 36206, 2049207, 11213, 8194214, 512217, 2049218, 11219, 133220, 11224,
    8194225, 11229, 36232, 8194233, 512234, 512235, 133237, 512240, 133241, 2049247, 36248, 133250, 0, 3, 14, 2,
    16, 1, 20, 12, 6, 4, 24, 11, 10, 7, 22, 19, 8, 18, 13, 46, 43, 15, 29, 32, 38, 21, 17, 34, 40, 28, 36, 50,
    25, 45, 31, 27, 30, 35, 48, 49, 47, 44, 33, 41, 37, 100, 103, 114, 102, 116, 101, 120, 112, 106, 104, 124,
    111, 110, 107, 122, 119, 108, 118, 113, 146, 143, 115, 129, 132, 138, 121, 117, 134, 140, 128, 136, 150,
    125, 145, 131, 127, 130, 135, 148, 149, 147, 144, 133, 141, 137, 0, 3, 14, 2, 16, 1, 20, 12, 6, 4, 24, 11,
    10, 7, 22, 19, 8, 18, 13, 46, 43, 15, 29, 32, 38, 21, 17, 34, 40, 28, 36, 50, 25, 45, 31, 27, 30, 35, 48,
    49, 47, 44, 33, 41, 37, 2049208, 36209, 11211, 512218, 8194219, 8194223, 133228, 2049231, 512242, 11243,
    133246, 36250, 9, 42, 43, 23, 8, 28, 109, 142, 143, 123, 108, 128, 9, 42, 43, 23, 8, 28, 2049209, 11242,
    512243, 133223, 36208, 8194228, 11, 46, 50, 31, 19, 18, 111, 146, 150, 131, 119, 118, 9, 42, 43, 23, 8, 28,
    11, 46, 50, 31, 19, 18, 16390211, 70246, 262250, 1030231, 22219, 4102218, 109, 142, 143, 123, 108, 128, 9,
    42, 43, 23, 8, 28, 36209, 512242, 11243, 8194223, 2049208, 133228]
  b := [9, 42, 43, 23, 8, 28, 109, 142, 143, 123, 108, 128, 9, 42, 43, 23, 8, 28, 512209, 8194242, 2049243, 36223,
    133208, 11228, 9, 42, 43, 23, 8, 28, 11, 46, 50, 31, 19, 18, 16390211, 70246, 262250, 1030231, 22219,
    4102218, 109, 142, 143, 123, 108, 128, 9, 42, 43, 23, 8, 28, 8194209, 36242, 133243, 512223, 11208, 2049228,
    9, 42, 43, 23, 8, 28, 109, 142, 143, 123, 108, 128, 9, 42, 43, 23, 8, 28, 36209, 512242, 11243, 8194223,
    2049208, 133228]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 1)], [(2048, 6)]]
  fr := [(1, 5), (0, 4), (0, 2), (1, 6), (0, 8), (0, 0), (2, 2), (1, 3), (1, 9), (1, 9), (1, 0), (3, 0), (1, 6), (1,
    3), (1, 5), (2, 0), (2, 2), (1, 3), (3, 5), (3, 1), (1, 5), (1, 10), (1, 2), (1, 7), (1, 5), (2, 0), (0, 2),
    (0, 6), (1, 7), (1, 8), (0, 0), (3, 4), (0, 0), (1, 3), (1, 1), (0, 2), (0, 4), (1, 10), (0, 10), (0, 4),
    (2, 4), (1, 1), (1, 11), (1, 11), (1, 4), (1, 8), (3, 2), (1, 1), (1, 1), (2, 4), (3, 3)]

theorem edcsRest31_ok : edcsRest31.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 42 particles, with the corner view answered 3 and the fork view 1. -/
def edcsPlusTwo31 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 18), (12, 21), (14, 18), (13, 17), (13, 21), (15, 18), (14, 16), (14, 21), (15,
    19), (16, 17), (15, 15), (14, 22), (16, 14), (15, 22), (17, 14), (16, 22), (18, 13), (17, 22), (19, 12),
    (18, 21), (20, 12), (19, 21), (18, 20), (21, 12), (20, 20), (18, 19), (21, 13), (21, 19), (17, 19), (19,
    18), (22, 13), (20, 14), (21, 18), (22, 14), (19, 15), (21, 17), (22, 15), (19, 16), (18, 15), (22, 16)]
  a := [8226200, 2082201, 2187202, 2059203, 525204, 8226205, 521206, 8738207, 8324208, 544209, 2049210, 133211,
    8324212, 2059213, 141214, 522215, 8706216, 522217, 8323218, 8704219, 141220, 2185221, 524222, 8704223,
    2083224, 548225, 8320226, 8736227, 2189228, 2177229, 11230, 133231, 548232, 8321233, 2085234, 2080235,
    8740236, 8228237, 2080238, 2049239, 11240, 2177241, 1, 8, 4, 9, 13, 12, 7, 10, 15, 14, 17, 16, 40, 27, 24,
    36, 31, 22, 33, 26, 37, 35, 38, 41, 101, 108, 104, 109, 113, 112, 107, 110, 115, 114, 117, 116, 140, 127,
    124, 136, 131, 122, 133, 126, 137, 135, 138, 141, 1, 8, 4, 9, 13, 12, 7, 10, 15, 14, 17, 16, 40, 27, 24, 36,
    31, 22, 33, 26, 37, 35, 38, 41, 11201, 11204, 8194208, 2049209, 36210, 133212, 2049213, 11214, 11215, 11216,
    512217, 133222, 2049224, 2049226, 8194231, 133233, 36235, 133237, 2049238, 512240, 133241, 0, 5, 13, 10, 14,
    40, 19, 23, 31, 25, 32, 41, 100, 105, 113, 110, 114, 140, 119, 123, 131, 125, 132, 141, 0, 5, 13, 10, 14,
    40, 19, 23, 31, 25, 32, 41, 36200, 11205, 11207, 512210, 11213, 133214, 2049219, 8194223, 512225, 2049227,
    36231, 133232, 133236, 8194240, 2049241, 0, 1, 5, 3, 13, 15, 12, 9, 14, 16, 11, 30, 19, 20, 39, 22, 23, 25,
    37, 29, 26, 32, 38, 41, 100, 101, 105, 103, 113, 115, 112, 109, 114, 116, 111, 130, 119, 120, 139, 122, 123,
    125, 137, 129, 126, 132, 138, 141, 0, 1, 5, 3, 13, 15, 9, 14, 12, 16, 11, 30, 19, 39, 22, 20, 23, 25, 37,
    26, 29, 32, 41, 38, 2049200, 11201, 512203, 36205, 36209, 8194211, 8194212, 11213, 133214, 512215, 512216,
    8194219, 8194220, 133222, 133223, 11225, 2049226, 36229, 512230, 512232, 8194237, 36238, 36239, 2049241, 1,
    5, 0, 3, 13, 2, 6, 15, 8, 16, 4, 9, 17, 12, 30, 14, 11, 24, 18, 21, 19, 39, 23, 20, 33, 22, 28, 34, 29, 26,
    25, 37, 32, 35, 38, 41, 101, 105, 100, 103, 113, 102, 106, 115, 108, 116, 104, 109, 117, 112, 130, 114, 111,
    124, 118, 121, 119, 139, 123, 120, 133, 122, 128, 134, 129, 126, 125, 137, 132, 135, 138, 141, 1, 5, 0, 3,
    13, 2, 6, 15, 8, 16, 4, 9, 17, 12, 30, 14, 11, 24, 18, 21, 19, 39, 23, 20, 33, 22, 28, 34, 29, 26, 25, 37,
    32, 35, 38, 41, 10, 40, 31, 110, 140, 131, 10, 40, 31, 36239, 512230, 8194211, 11210, 133240, 2049231, 10,
    40, 31, 110, 140, 131, 10, 40, 31, 512210, 8194240, 36231, 10, 40, 31, 110, 140, 131, 10, 40, 31, 39, 30,
    11, 20210, 256240, 4098231, 139, 130, 111, 39, 30, 11, 2049239, 11230, 133211, 7, 36, 27, 39, 30, 11, 107,
    136, 127, 139, 130, 111, 7, 36, 27, 10, 40, 31, 39, 30, 11, 67239, 1029230, 16385211]
  b := [110, 140, 131, 10, 40, 31, 2049210, 11240, 133231, 10, 40, 31, 110, 140, 131, 10, 40, 31, 39, 30, 11,
    20210, 256240, 4098231, 139, 130, 111, 39, 30, 11, 512239, 8194230, 36211, 39, 30, 11, 139, 130, 111, 10,
    40, 31, 39, 30, 11, 67239, 1029230, 16385211]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 1)], [(2048, 1)]]
  fr := [(1, 5), (0, 1), (2, 2), (1, 6), (0, 6), (1, 5), (0, 0), (2, 1), (0, 11), (1, 9), (3, 11), (3, 0), (0, 11),
    (1, 6), (1, 8), (0, 9), (1, 11), (0, 9), (0, 2), (1, 3), (1, 8), (2, 0), (0, 3), (1, 3), (0, 10), (1, 1),
    (0, 5), (2, 5), (2, 4), (1, 10), (3, 4), (3, 9), (1, 1), (0, 8), (0, 4), (0, 7), (2, 3), (1, 7), (0, 7), (3,
    2), (3, 7), (1, 10)]

theorem edcsPlusTwo31_ok : edcsPlusTwo31.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 14 particles, with the corner view answered 3 and the fork view 1. -/
def edcsDrift31 : EdcsCert where
  s := [(17, 14), (17, 13), (16, 15), (17, 12), (16, 12), (15, 13), (14, 13), (15, 14), (13, 14), (12, 15), (12,
    16), (12, 17), (13, 17), (14, 16)]
  a := [2177200, 2082201, 8194202, 548203, 139204, 8736205, 139206, 2049207, 8323208, 8226209, 2080210, 2059211,
    8706212, 133213, 0, 1, 3, 2, 12, 100, 101, 103, 102, 112, 0, 1, 3, 2, 12, 512201, 512202, 133203, 2049212,
    1, 4, 5, 8, 12, 11, 10, 101, 104, 105, 108, 112, 111, 110, 1, 4, 5, 8, 12, 11, 10, 2049200, 36201, 133204,
    133205, 36208, 11210, 0, 1, 3, 2, 4, 13, 6, 9, 100, 101, 103, 102, 104, 113, 106, 109, 0, 1, 3, 2, 4, 13, 6,
    9, 512200, 512201, 11202, 133206, 36209, 2049211, 2049213, 0, 1, 2, 5, 10, 6, 8, 11, 9, 100, 101, 102, 105,
    110, 106, 108, 111, 109, 0, 1, 2, 5, 10, 6, 8, 11, 9, 2049202, 13, 2, 113, 102, 13, 2, 113, 13, 36213,
    2049202, 13, 113, 13, 2049213, 13, 2, 113, 13, 65213, 7, 13, 107, 7, 65207]
  b := [113, 13, 113, 102, 13, 2, 113, 13, 36213, 2049202, 13, 113, 13, 2049213, 7, 13, 2, 107, 113, 7, 13, 65213,
    13, 107, 7, 65207]
  w := [2, 7, 13]
  ks := [[(65, 1)], [(17, 3)], [(273, 1)], [(2048, 5)]]
  fr := [(1, 10), (0, 1), (0, 0), (1, 1), (1, 0), (2, 5), (1, 0), (3, 2), (0, 2), (1, 5), (0, 7), (1, 6), (1, 11),
    (3, 2)]

theorem edcsDrift31_ok : edcsDrift31.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 48 particles, with the corner view answered 3 and the fork view by staying. -/
def edcsSectors36 : EdcsCert where
  s := [(12, 20), (12, 21), (13, 19), (12, 22), (14, 18), (12, 23), (15, 18), (12, 24), (16, 17), (13, 24), (17,
    16), (13, 25), (14, 23), (17, 15), (14, 25), (14, 22), (17, 14), (15, 24), (18, 13), (16, 23), (19, 13),
    (17, 23), (19, 14), (20, 12), (18, 23), (20, 14), (21, 12), (18, 24), (22, 12), (19, 24), (23, 12), (20,
    24), (24, 12), (21, 23), (24, 13), (22, 22), (24, 14), (23, 21), (23, 15), (24, 20), (23, 16), (24, 19),
    (23, 17), (23, 19), (25, 18), (24, 17), (22, 20), (25, 17)]
  a := [8228200, 2083201, 8320202, 2085203, 139204, 2083205, 8704206, 2059207, 8321208, 8742209, 2181210, 2059211,
    2181212, 2083213, 8706214, 36215, 8228216, 8321217, 141218, 139219, 8742220, 525221, 2057222, 141223,
    548224, 512225, 525226, 2057227, 521228, 524229, 525230, 8706231, 544232, 8321233, 2082234, 8323235,
    2181236, 8321237, 8226238, 2177239, 2083240, 8742241, 2057242, 139243, 2177244, 525245, 8194246, 544247, 1,
    3, 7, 2, 11, 4, 15, 14, 17, 8, 19, 16, 13, 10, 21, 18, 27, 29, 23, 25, 33, 28, 46, 35, 30, 40, 42, 34, 36,
    45, 39, 47, 44, 101, 103, 107, 102, 111, 104, 115, 114, 117, 108, 119, 116, 113, 110, 121, 118, 127, 129,
    123, 125, 133, 128, 146, 135, 130, 140, 142, 134, 136, 145, 139, 147, 144, 1, 3, 7, 2, 11, 4, 15, 14, 17, 8,
    19, 16, 13, 10, 21, 18, 27, 29, 23, 25, 33, 28, 46, 35, 30, 40, 42, 34, 36, 45, 39, 47, 44, 8194201,
    8194202, 11203, 8194207, 512208, 8194210, 8194211, 512215, 36218, 512219, 36221, 36223, 8194225, 133228,
    512229, 36230, 512233, 36234, 2049235, 512239, 8194240, 36242, 512244, 36246, 1, 7, 0, 5, 11, 2, 12, 6, 8,
    21, 24, 18, 22, 29, 31, 23, 26, 33, 40, 34, 38, 43, 37, 30, 32, 39, 44, 101, 107, 100, 105, 111, 102, 112,
    106, 108, 121, 124, 118, 122, 129, 131, 123, 126, 133, 140, 134, 138, 143, 137, 130, 132, 139, 144, 1, 7, 0,
    5, 11, 2, 12, 8, 6, 21, 24, 18, 22, 29, 31, 23, 26, 33, 40, 34, 38, 43, 37, 30, 32, 39, 44, 9, 20, 41,
    8194200, 36202, 133204, 11206, 512208, 36212, 36221, 512222, 2049224, 11227, 8194229, 512231, 36232, 512234,
    2049236, 133238, 8194240, 8194243, 0, 4, 2, 3, 19, 6, 10, 24, 27, 31, 29, 35, 28, 38, 34, 42, 32, 36, 100,
    104, 102, 103, 119, 106, 110, 124, 127, 131, 129, 135, 128, 138, 134, 142, 132, 136, 0, 4, 2, 3, 19, 6, 10,
    24, 27, 31, 29, 35, 28, 38, 34, 42, 32, 36, 25, 46, 15, 8, 40, 21, 22, 43, 12, 125, 146, 115, 25, 46, 15,
    1538225, 24580246, 96215, 108, 140, 121, 8, 40, 21]
  b := [122, 143, 112, 22, 43, 12, 25, 46, 15, 125, 146, 115, 25, 46, 15, 4097225, 19246, 261215, 25, 46, 15, 125,
    146, 115, 25, 46, 15, 133225, 2049246, 11215, 8194208, 36240, 512221, 25, 46, 15, 8, 40, 21, 125, 146, 115,
    108, 140, 121, 25, 46, 15, 8, 40, 21, 36225, 512246, 8194215, 133208, 2049240, 11221, 25, 46, 15, 8, 40, 21,
    125, 146, 115, 108, 140, 121, 25, 46, 15, 8, 40, 21, 1538225, 24580246, 96215]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 6)], [(3, 1), (2048, 2)]]
  fr := [(1, 7), (0, 10), (0, 5), (0, 4), (1, 0), (0, 10), (1, 3), (1, 6), (0, 8), (2, 1), (1, 2), (1, 6), (1, 2),
    (0, 10), (1, 11), (3, 7), (1, 7), (0, 8), (1, 8), (1, 0), (2, 1), (0, 6), (1, 4), (1, 8), (1, 1), (3, 9),
    (0, 6), (1, 4), (0, 0), (0, 3), (0, 6), (1, 11), (1, 9), (0, 8), (0, 1), (0, 2), (1, 2), (0, 8), (1, 5), (1,
    10), (0, 10), (2, 1), (1, 4), (1, 0), (1, 10), (0, 6), (3, 11), (1, 9)]

theorem edcsSectors36_ok : edcsSectors36.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 69 particles, with the corner view answered 3 and the fork view by staying. -/
def edcsPlusOne36 : EdcsCert where
  s := [(12, 23), (12, 24), (13, 22), (12, 25), (14, 21), (13, 25), (15, 20), (13, 26), (14, 24), (15, 19), (13,
    27), (15, 24), (15, 18), (14, 27), (16, 23), (16, 17), (15, 27), (17, 22), (17, 16), (16, 27), (18, 22),
    (17, 21), (18, 15), (17, 27), (18, 23), (19, 14), (18, 27), (17, 24), (20, 13), (19, 26), (21, 13), (20,
    25), (22, 13), (21, 25), (22, 14), (23, 12), (22, 25), (21, 15), (24, 12), (23, 25), (21, 16), (25, 12),
    (24, 24), (21, 17), (25, 13), (25, 23), (22, 17), (20, 18), (25, 14), (25, 22), (19, 18), (25, 15), (24,
    22), (26, 21), (19, 17), (26, 15), (24, 21), (27, 20), (27, 15), (23, 21), (27, 19), (27, 16), (22, 21),
    (27, 18), (27, 17), (21, 22), (22, 20), (23, 19), (24, 19)]
  a := [8228200, 2083201, 8324202, 2059203, 8324204, 8742205, 2181206, 2082207, 139208, 2083209, 2057210, 8706211,
    8228212, 525213, 8323214, 8324215, 521216, 2190217, 8321218, 525219, 548220, 36221, 8323222, 522223,
    2177224, 8321225, 8706226, 8194227, 139228, 8321229, 524230, 139231, 8742232, 522233, 2181234, 141235,
    522236, 8228237, 525238, 8706239, 2085240, 544241, 8321242, 2190243, 2080244, 2177245, 512246, 8704247,
    2080248, 8742249, 2059250, 2057251, 2057252, 8320253, 36254, 525255, 544256, 2181257, 544258, 521259,
    2083260, 2080261, 2190262, 2085263, 2083264, 8194265, 8226266, 141267, 512268, 0, 1, 3, 7, 10, 4, 8, 12, 9,
    6, 11, 16, 14, 22, 24, 26, 50, 29, 28, 31, 30, 37, 40, 33, 34, 35, 67, 59, 39, 38, 56, 52, 42, 41, 48, 51,
    45, 55, 53, 58, 63, 57, 100, 101, 103, 107, 110, 104, 108, 112, 109, 106, 111, 116, 114, 122, 124, 126, 150,
    129, 128, 131, 130, 137, 140, 133, 134, 135, 167, 159, 139, 138, 156, 152, 142, 141, 148, 151, 145, 155,
    153, 158, 163, 157, 0, 1, 3, 7, 10, 4, 8, 12, 9, 6, 11, 16, 14, 22, 24, 26, 50, 29, 28, 31, 30, 37, 40, 33,
    34, 35, 67, 59, 39, 38, 56, 52, 42, 41, 48, 51, 45, 55, 53, 58, 63, 57, 11200, 36201, 2049203, 2049204,
    36208, 36209, 8194210, 512211, 11212, 8194216, 36222, 512224, 2049226, 36228, 8194229, 133233, 512234,
    11235, 8194237, 512238, 2049239, 133241, 8194242, 133245, 11248, 8194250, 8194252, 512255, 36256, 512257,
    133258, 512263, 36267, 1, 3, 0, 2, 10, 13, 19, 18, 27, 50, 24, 28, 25, 54, 36, 39, 35, 67, 68, 42, 38, 44,
    45, 41, 64, 60, 57, 101, 103, 100, 102, 110, 113, 119, 118, 127, 150, 124, 128, 125, 154, 136, 139, 135,
    167, 168, 142, 138, 144, 145, 141, 164, 160, 157, 1, 3, 0, 2, 10, 13, 19, 18, 27, 50, 24, 28, 25, 54, 36,
    39, 35, 67, 68, 42, 38, 44, 45, 41, 64, 60, 57, 36200, 2049201, 8194202, 11206, 8194213, 512218, 36219,
    36224, 36225, 133227, 2049231, 512236, 11238, 8194239, 512241, 133242, 36244, 512250, 133251, 2049254,
    512260, 8194264, 8194267, 11268, 0, 9, 13, 27, 18, 50, 21, 19, 20, 25, 54, 24, 29, 47, 65, 46, 66, 39, 67,
    68, 64, 60, 41, 55, 100, 109, 113, 127, 118, 150, 121, 119, 120, 125, 154, 124, 129, 147, 165, 146, 166,
    139, 167, 168, 164, 160, 141, 155, 0, 9, 13, 27, 18, 50, 21, 19, 20, 25, 54, 24, 29, 47, 65, 46, 66, 39, 67,
    68, 64, 60, 41, 55, 8194209, 11218, 2049219, 133220, 8194221, 11224, 36227, 512229, 36246, 2049247, 133250,
    512254, 36255, 133264, 512265, 11266, 2049267, 8194268, 1, 2, 8, 9, 4, 11, 12, 16, 15, 6, 22, 27, 19, 23,
    26, 18, 20, 29, 54, 31, 33, 37, 47, 66, 36, 34, 42, 68, 52, 51, 64, 56, 38, 44, 48, 61, 55, 58, 63, 101,
    102, 108, 109, 104, 111, 112, 116, 115, 106, 122, 127, 119, 123, 126, 118, 120, 129, 154, 131, 133, 137,
    147, 166, 136, 134, 142, 168, 152, 151, 164, 156, 138, 144, 148, 161, 155, 158, 163, 1, 2, 8, 9, 4, 11, 12,
    16, 15, 6, 22, 27, 19, 23, 26, 18, 20, 29, 54, 31, 33, 37, 47, 66, 36, 34, 42, 68, 52, 51, 64, 56, 38, 44,
    48, 61, 55, 58, 63, 5, 17, 43, 32, 62, 49, 36217, 2049227, 512243, 11254, 8194262, 133268]
  b := [17, 50, 43, 67, 62, 24, 117, 150, 143, 167, 162, 124, 17, 50, 43, 67, 62, 24, 2049217, 8194250, 11243,
    36267, 133262, 512224, 46, 68, 65, 27, 21, 54, 146, 168, 165, 127, 121, 154, 17, 50, 43, 67, 62, 24, 46, 68,
    65, 27, 21, 54, 257246, 1026268, 4099265, 16388227, 21221, 64254, 46, 68, 65, 27, 21, 54, 117, 150, 143,
    167, 162, 124, 146, 168, 165, 127, 121, 154, 17, 50, 43, 67, 62, 24, 46, 68, 65, 27, 21, 54, 36246, 133268,
    512265, 2049227, 8194221, 11254, 36217, 133250, 512243, 2049267, 8194262, 11224]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 6)], [(2048, 4)]]
  fr := [(1, 7), (0, 10), (0, 11), (1, 6), (0, 11), (2, 1), (1, 2), (0, 1), (1, 0), (0, 10), (1, 4), (1, 11), (1,
    7), (0, 6), (0, 2), (0, 11), (0, 0), (2, 0), (0, 8), (0, 6), (1, 1), (3, 1), (0, 2), (0, 9), (1, 10), (0,
    8), (1, 11), (3, 0), (1, 0), (0, 8), (0, 3), (1, 0), (2, 1), (0, 9), (1, 2), (1, 8), (0, 9), (1, 7), (0, 6),
    (1, 11), (0, 4), (1, 9), (0, 8), (2, 0), (0, 7), (1, 10), (3, 3), (1, 3), (0, 7), (2, 1), (1, 6), (1, 4),
    (1, 4), (0, 5), (3, 2), (0, 6), (1, 9), (1, 2), (1, 9), (0, 0), (0, 10), (0, 7), (2, 0), (0, 4), (0, 10),
    (3, 5), (1, 5), (1, 8), (3, 4)]

theorem edcsPlusOne36_ok : edcsPlusOne36.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 48 particles, with the corner view answered 3 and the fork view by staying. -/
def edcsRest36 : EdcsCert where
  s := [(12, 17), (12, 18), (13, 16), (13, 18), (13, 15), (13, 19), (14, 17), (14, 14), (13, 20), (15, 16), (15,
    13), (13, 21), (16, 12), (14, 21), (12, 22), (17, 12), (12, 23), (18, 12), (12, 24), (18, 13), (13, 24),
    (19, 13), (17, 14), (14, 24), (20, 13), (15, 24), (21, 13), (16, 23), (21, 14), (22, 12), (17, 23), (21,
    15), (23, 12), (18, 22), (23, 13), (18, 21), (24, 13), (17, 21), (19, 20), (24, 14), (16, 21), (20, 19),
    (24, 15), (21, 18), (24, 16), (22, 18), (21, 17), (23, 17)]
  a := [8228200, 2059201, 2181202, 8742203, 8228204, 2082205, 8321206, 8320207, 2085208, 133209, 8324210, 2190211,
    141212, 512213, 8228214, 525215, 2083216, 544217, 2059218, 2190219, 522220, 521221, 8194222, 524223, 524224,
    8706225, 8742226, 139227, 2083228, 141229, 8706230, 2049231, 544232, 2177233, 2057234, 8742235, 544236,
    525237, 8320238, 2082239, 11240, 8323241, 2080242, 2190243, 2177244, 8706245, 36246, 8321247, 14, 18, 4, 2,
    8, 20, 7, 23, 10, 25, 12, 27, 17, 21, 41, 45, 34, 36, 39, 42, 44, 114, 118, 104, 102, 108, 120, 107, 123,
    110, 125, 112, 127, 117, 121, 141, 145, 134, 136, 139, 142, 144, 14, 18, 4, 2, 8, 20, 7, 23, 10, 25, 12, 27,
    17, 21, 41, 45, 34, 36, 39, 42, 44, 8194202, 133207, 512208, 36212, 11214, 133217, 8194218, 8194221, 11223,
    512227, 36234, 2049239, 36241, 512244, 2049245, 18, 1, 14, 16, 5, 2, 6, 8, 9, 27, 40, 12, 15, 37, 33, 17,
    21, 41, 38, 24, 28, 31, 45, 29, 34, 47, 44, 118, 101, 114, 116, 105, 102, 106, 108, 109, 127, 140, 112, 115,
    137, 133, 117, 121, 141, 138, 124, 128, 131, 145, 129, 134, 147, 144, 18, 1, 14, 16, 5, 2, 6, 8, 9, 27, 40,
    12, 15, 37, 33, 17, 21, 41, 38, 24, 28, 31, 45, 29, 34, 47, 44, 3, 11, 19, 35, 26, 43, 8194201, 133202,
    11203, 133205, 512206, 8194209, 11211, 8194214, 36217, 133219, 2049224, 133226, 11227, 8194228, 36229,
    36231, 512233, 2049234, 2049235, 36237, 11238, 512240, 2049243, 512245, 1, 14, 0, 2, 3, 6, 13, 23, 7, 40, 9,
    27, 22, 30, 37, 35, 33, 17, 28, 26, 31, 46, 45, 29, 32, 34, 39, 101, 114, 100, 102, 103, 106, 113, 123, 107,
    140, 109, 127, 122, 130, 137, 135, 133, 117, 128, 126, 131, 146, 145, 129, 132, 134, 139, 1, 14, 0, 2, 3, 6,
    23, 7, 40, 13, 9, 27, 22, 30, 37, 35, 33, 17, 28, 26, 31, 46, 45, 29, 32, 34, 39, 36206, 2049208, 8194209,
    11213, 11221, 133222, 512228, 36231, 8194237, 512240, 133241, 2049246, 5, 11, 6, 8, 19, 21, 37, 28, 41, 24,
    38, 43, 105, 111, 106, 108, 119, 121, 137, 128, 141, 124, 138, 143, 5, 11, 6, 8, 19, 21, 37, 28, 41, 24, 38,
    43, 2049206, 36208, 512221, 11228, 133237, 8194241, 13, 22, 31, 46, 9, 40, 113, 122, 131, 146, 109, 140, 6,
    28, 21, 37, 8, 41, 13, 22, 31, 46, 9, 40, 16390213, 70222, 262231, 1030246, 22209, 4102240, 106, 128, 121,
    137, 108, 141, 6, 28, 21, 37, 8, 41, 36206, 512228, 11221, 8194237, 2049208, 133241]
  b := [6, 28, 21, 37, 8, 41, 106, 128, 121, 137, 108, 141, 6, 28, 21, 37, 8, 41, 512206, 8194228, 2049221, 36237,
    133208, 11241, 6, 28, 21, 37, 8, 41, 13, 22, 31, 46, 9, 40, 16390213, 70222, 262231, 1030246, 22209,
    4102240, 106, 128, 121, 137, 108, 141, 6, 28, 21, 37, 8, 41, 8194206, 36228, 133221, 512237, 11208, 2049241,
    6, 28, 21, 37, 8, 41, 106, 128, 121, 137, 108, 141, 6, 28, 21, 37, 8, 41, 36206, 512228, 11221, 8194237,
    2049208, 133241]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 6)], [(2048, 6)]]
  fr := [(1, 7), (1, 6), (1, 2), (2, 1), (1, 7), (0, 1), (0, 8), (0, 5), (0, 4), (3, 1), (0, 11), (2, 0), (1, 8),
    (3, 0), (1, 7), (0, 6), (0, 10), (1, 9), (1, 6), (2, 0), (0, 9), (0, 0), (3, 2), (0, 3), (0, 3), (1, 11),
    (2, 1), (1, 0), (0, 10), (1, 8), (1, 11), (3, 3), (1, 9), (1, 10), (1, 4), (2, 1), (1, 9), (0, 6), (0, 5),
    (0, 1), (3, 5), (0, 2), (0, 7), (2, 0), (1, 10), (1, 11), (3, 4), (0, 8)]

theorem edcsRest36_ok : edcsRest36.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 42 particles, with the corner view answered 3 and the fork view by staying. -/
def edcsPlusTwo36 : EdcsCert where
  s := [(12, 21), (12, 22), (13, 20), (12, 23), (14, 19), (13, 23), (15, 19), (14, 18), (14, 23), (15, 20), (16,
    18), (15, 17), (15, 23), (16, 16), (16, 23), (17, 15), (17, 23), (18, 14), (18, 23), (19, 13), (19, 22),
    (20, 12), (20, 22), (19, 21), (21, 12), (21, 22), (18, 21), (20, 20), (22, 12), (22, 21), (22, 13), (23,
    20), (22, 14), (23, 19), (23, 14), (21, 15), (23, 18), (23, 15), (21, 16), (20, 15), (23, 17), (23, 16)]
  a := [8228200, 2083201, 8323202, 2059203, 2190204, 525205, 8742206, 8228207, 521208, 2049209, 133210, 8321211,
    524212, 8324213, 522214, 8320215, 525216, 8323217, 8706218, 8321219, 2190220, 141221, 521222, 8742223,
    525224, 8706225, 11226, 133227, 544228, 8321229, 2085230, 2177231, 2190232, 2083233, 544234, 8742235,
    2085236, 2083237, 2049238, 11239, 2082240, 2080241, 1, 2, 5, 7, 8, 12, 13, 10, 14, 15, 17, 26, 18, 19, 22,
    24, 38, 30, 29, 34, 41, 40, 36, 33, 101, 102, 105, 107, 108, 112, 113, 110, 114, 115, 117, 126, 118, 119,
    122, 124, 138, 130, 129, 134, 141, 140, 136, 133, 1, 2, 5, 7, 8, 12, 13, 10, 14, 15, 17, 26, 18, 19, 22, 24,
    38, 30, 29, 34, 41, 40, 36, 33, 4, 20, 32, 8194201, 36202, 11204, 11205, 11207, 11208, 512212, 8194213,
    512214, 8194215, 133217, 2049218, 133219, 2049220, 8194222, 36224, 512229, 512230, 133232, 2049233, 133234,
    2049236, 36240, 36241, 2, 3, 4, 11, 9, 12, 14, 13, 16, 15, 20, 21, 39, 27, 22, 32, 40, 30, 37, 31, 41, 102,
    103, 104, 111, 109, 112, 114, 113, 116, 115, 120, 121, 139, 127, 122, 132, 140, 130, 137, 131, 141, 2, 3, 4,
    11, 9, 12, 14, 13, 16, 15, 20, 21, 39, 27, 22, 32, 40, 30, 37, 31, 41, 6, 23, 35, 11202, 2049203, 512204,
    2049206, 133209, 2049210, 36211, 8194212, 133213, 11214, 36215, 8194216, 36220, 11221, 2049222, 133223,
    133226, 11227, 133230, 133231, 8194232, 11235, 512237, 11238, 2049239, 512240, 2049241, 0, 4, 7, 11, 9, 12,
    15, 18, 16, 39, 20, 27, 25, 28, 37, 40, 32, 34, 100, 104, 107, 111, 109, 112, 115, 118, 116, 139, 120, 127,
    125, 128, 137, 140, 132, 134, 0, 4, 7, 11, 9, 12, 15, 18, 16, 39, 20, 27, 25, 28, 37, 40, 32, 34, 2049200,
    11204, 2049211, 133212, 2049215, 133216, 2049220, 133225, 11228, 133232, 11237, 11240, 1, 3, 2, 0, 4, 5, 8,
    13, 11, 6, 12, 14, 17, 15, 10, 26, 16, 19, 23, 20, 22, 25, 21, 35, 38, 24, 32, 33, 29, 28, 37, 40, 31, 30,
    41, 36, 101, 103, 102, 100, 104, 105, 108, 113, 111, 106, 112, 114, 117, 115, 110, 126, 116, 119, 123, 120,
    122, 125, 121, 135, 138, 124, 132, 133, 129, 128, 137, 140, 131, 130, 141, 136, 1, 3, 2, 0, 4, 5, 8, 13, 11,
    6, 12, 14, 17, 15, 10, 26, 16, 19, 23, 20, 22, 25, 21, 35, 38, 24, 32, 33, 29, 28, 37, 40, 31, 30, 41, 36,
    11206, 512209, 2049223, 36227, 133235, 8194239, 9, 39, 27, 109, 139, 127, 9, 39, 27, 36238, 512226, 8194210,
    11209, 133239, 2049227, 9, 39, 27, 109, 139, 127, 9, 39, 27, 512209, 8194239, 36227, 9, 39, 27, 109, 139,
    127, 9, 39, 27, 38, 26, 10, 20209, 256239, 4098227, 138, 126, 110, 38, 26, 10, 2049238, 11226, 133210, 6,
    35, 23, 38, 26, 10, 106, 135, 123, 138, 126, 110, 6, 35, 23, 9, 39, 27, 38, 26, 10, 67238, 1029226,
    16385210]
  b := [109, 139, 127, 9, 39, 27, 2049209, 11239, 133227, 9, 39, 27, 109, 139, 127, 9, 39, 27, 38, 26, 10, 20209,
    256239, 4098227, 138, 126, 110, 38, 26, 10, 512238, 8194226, 36210, 38, 26, 10, 138, 126, 110, 9, 39, 27,
    38, 26, 10, 67238, 1029226, 16385210]
  w := []
  ks := [[(65, 1)], [(17, 3)], [(273, 6)], [(2048, 1)]]
  fr := [(1, 7), (0, 10), (0, 2), (1, 6), (2, 0), (0, 6), (2, 1), (1, 7), (0, 0), (3, 11), (3, 0), (0, 8), (0, 3),
    (0, 11), (0, 9), (0, 5), (0, 6), (0, 2), (1, 11), (0, 8), (2, 0), (1, 8), (0, 0), (2, 1), (0, 6), (1, 11),
    (3, 4), (3, 9), (1, 9), (0, 8), (0, 4), (1, 10), (2, 0), (0, 10), (1, 9), (2, 1), (0, 4), (0, 10), (3, 2),
    (3, 7), (0, 1), (0, 7)]

theorem edcsPlusTwo36_ok : edcsPlusTwo36.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 16 particles, with the corner view answered 3 and the fork view by staying. -/
def edcsDrift36 : EdcsCert where
  s := [(17, 16), (17, 15), (16, 17), (17, 14), (15, 17), (17, 13), (16, 13), (16, 12), (15, 14), (15, 12), (14,
    13), (13, 14), (12, 15), (12, 16), (12, 17), (13, 17)]
  a := [2177200, 2080201, 8704202, 2080203, 11204, 548205, 2190206, 548207, 8194208, 139209, 8321210, 8323211,
    8226212, 2082213, 2057214, 512215, 0, 1, 3, 9, 15, 11, 14, 100, 101, 103, 109, 115, 111, 114, 0, 1, 3, 9,
    15, 11, 14, 512200, 2049201, 36203, 36209, 36211, 11215, 3, 5, 7, 8, 15, 10, 103, 105, 107, 108, 115, 110,
    3, 5, 7, 8, 15, 10, 133205, 2049208, 36210, 8194214, 133215, 1, 0, 9, 15, 12, 11, 101, 100, 109, 115, 112,
    111, 1, 0, 9, 15, 12, 11, 2049200, 36201, 11212, 2049215, 0, 1, 5, 2, 4, 10, 14, 13, 12, 100, 101, 105, 102,
    104, 110, 114, 113, 112, 0, 1, 5, 2, 4, 10, 14, 13, 12, 6, 2049204, 15, 4, 115, 104, 15, 4, 115, 15, 36215,
    2049204, 15, 115, 15, 2049215, 15, 4, 115, 15, 65215, 8, 15, 108, 8, 65208]
  b := [115, 15, 115, 104, 15, 4, 115, 15, 36215, 2049204, 15, 115, 15, 2049215, 8, 15, 4, 108, 115, 8, 15, 65215,
    15, 108, 8, 65208]
  w := [4, 8, 15]
  ks := [[(65, 1)], [(17, 3)], [(273, 6)], [(2048, 5)]]
  fr := [(1, 10), (0, 7), (1, 3), (0, 7), (0, 0), (1, 1), (2, 0), (1, 1), (3, 2), (1, 0), (0, 8), (0, 2), (1, 5),
    (0, 1), (1, 4), (3, 2)]

theorem edcsDrift36_ok : edcsDrift36.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 20 particles, with the corner view answered 4. -/
def edcsSide4 : EdcsCert where
  s := [(12, 13), (12, 14), (13, 12), (12, 15), (14, 12), (12, 16), (15, 12), (13, 16), (16, 12), (14, 15), (17,
    12), (17, 13), (17, 14), (17, 15), (18, 15), (18, 16), (17, 17), (16, 17), (15, 17), (15, 16)]
  a := [8227200, 2080201, 140202, 2083203, 522204, 2058205, 524206, 8705207, 525208, 133209, 549210, 2080211,
    2085212, 2058213, 549214, 2176215, 8705216, 525217, 2058218, 36219, 0, 1, 3, 2, 4, 6, 19, 18, 8, 17, 11, 13,
    16, 14, 15, 100, 101, 103, 102, 104, 106, 119, 118, 108, 117, 111, 113, 116, 114, 115, 0, 1, 3, 2, 4, 6, 19,
    18, 8, 17, 11, 13, 16, 14, 15, 2049201, 36204, 36208, 133211, 11213, 512217, 512219, 4, 1, 7, 9, 19, 8, 10,
    12, 17, 11, 104, 101, 107, 109, 119, 108, 110, 112, 117, 111, 4, 1, 7, 9, 19, 8, 10, 17, 11, 12, 133201,
    36202, 2049204, 133211, 8194212, 512215, 11217, 36219, 5, 2, 4, 19, 13, 17, 11, 15, 105, 102, 104, 119, 113,
    117, 111, 115, 5, 2, 4, 19, 13, 17, 11, 15, 11209, 512219, 1, 12]
  b := [9, 19, 109, 119, 9, 19, 101, 112, 384209, 24579219, 1, 12, 9, 19, 109, 119, 9, 19, 11209, 512219]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(3, 2)]]
  fr := [(1, 5), (0, 7), (1, 0), (0, 10), (0, 9), (1, 4), (0, 3), (1, 3), (0, 6), (2, 8), (1, 1), (0, 7), (0, 4),
    (1, 4), (1, 1), (1, 2), (1, 3), (0, 6), (1, 4), (2, 11)]

theorem edcsSide4_ok : edcsSide4.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 17 particles, with the corner view answered 4. -/
def edcsPass4 : EdcsCert where
  s := [(12, 13), (12, 14), (13, 12), (13, 14), (14, 12), (14, 14), (15, 12), (16, 12), (16, 13), (16, 14), (16,
    15), (16, 16), (17, 16), (18, 15), (19, 14), (19, 13), (18, 13)]
  a := [8227200, 2058201, 140202, 522203, 521204, 512205, 524206, 549207, 2085208, 2082209, 2080210, 2058211,
    8705212, 8320213, 2176214, 549215, 11216, 0, 3, 4, 5, 8, 9, 10, 12, 13, 100, 103, 104, 105, 108, 109, 110,
    112, 113, 0, 3, 4, 5, 8, 9, 10, 12, 13, 2049203, 8194204, 36205, 512208, 2049209, 133210, 2049213, 3, 2, 4,
    5, 9, 7, 8, 10, 16, 15, 103, 102, 104, 105, 109, 107, 108, 110, 116, 115, 3, 2, 4, 5, 9, 7, 8, 10, 16, 15,
    512204, 2049205, 133208, 11209, 11210, 8194216, 1, 6, 5, 9, 11, 16, 8, 14, 13, 101, 106, 105, 109, 111, 116,
    108, 114, 113, 1, 6, 5, 9, 11, 16, 8, 14, 13, 11205, 512216, 4, 10]
  b := [5, 16, 105, 116, 5, 16, 104, 110, 1536205, 27216, 4, 10, 5, 16, 105, 116, 5, 16, 11205, 512216]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(3, 3)]]
  fr := [(1, 5), (1, 4), (1, 0), (0, 9), (0, 0), (2, 3), (0, 3), (1, 1), (0, 4), (0, 1), (0, 7), (1, 4), (1, 3), (0,
    5), (1, 2), (1, 1), (2, 0)]

theorem edcsPass4_ok : edcsPass4.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 16 particles, with the corner view answered 4. -/
def edcsHug4 : EdcsCert where
  s := [(12, 13), (12, 14), (13, 12), (12, 15), (14, 12), (12, 16), (15, 12), (12, 17), (12, 18), (13, 18), (14,
    18), (15, 17), (15, 16), (14, 16), (14, 15), (14, 14)]
  a := [8227200, 2085201, 140202, 2082203, 524204, 2082205, 512206, 2085207, 2058208, 522209, 8705210, 2176211,
    549212, 2058213, 2085214, 36215, 0, 5, 8, 2, 9, 4, 15, 14, 13, 12, 11, 100, 105, 108, 102, 109, 104, 115,
    114, 113, 112, 111, 0, 5, 8, 2, 9, 4, 15, 14, 13, 12, 11, 11202, 512204, 11205, 11208, 512209, 512213,
    8194215, 8, 1, 3, 7, 9, 4, 15, 10, 6, 108, 101, 103, 107, 109, 104, 115, 110, 106, 8, 1, 3, 7, 9, 4, 15, 10,
    6, 36201, 36203, 36207, 11209, 512210, 2049215, 3, 5, 2, 1, 13, 9, 10, 103, 105, 102, 101, 113, 109, 110, 3,
    5, 2, 1, 13, 9, 10, 15, 7, 115, 15, 97215, 15]
  b := [97215, 107, 7, 15]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(3, 0)]]
  fr := [(1, 5), (0, 4), (1, 0), (0, 1), (0, 3), (0, 1), (0, 0), (0, 4), (1, 4), (0, 9), (1, 3), (1, 2), (1, 1), (1,
    4), (0, 4), (2, 1)]

theorem edcsHug4_ok : edcsHug4.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 16 particles, with the corner view answered 4. -/
def edcsWait4 : EdcsCert where
  s := [(12, 13), (12, 14), (13, 12), (12, 15), (14, 12), (12, 16), (15, 12), (12, 17), (12, 18), (13, 18), (14,
    18), (15, 17), (15, 16), (14, 16), (14, 15), (14, 14)]
  a := [8227200, 2085201, 140202, 2082203, 524204, 2082205, 512206, 2085207, 2058208, 522209, 8705210, 2176211,
    549212, 2058213, 2085214, 36215, 0, 5, 8, 2, 9, 4, 15, 14, 13, 12, 11, 100, 105, 108, 102, 109, 104, 115,
    114, 113, 112, 111, 0, 5, 8, 2, 9, 4, 15, 14, 13, 12, 11, 11202, 512204, 11205, 11208, 512209, 512213,
    8194215, 8, 1, 3, 7, 9, 4, 15, 10, 6, 108, 101, 103, 107, 109, 104, 115, 110, 106, 8, 1, 3, 7, 9, 4, 15, 10,
    6, 36201, 36203, 36207, 11209, 512210, 2049215, 3, 5, 2, 1, 13, 9, 10, 103, 105, 102, 101, 113, 109, 110, 3,
    5, 2, 1, 13, 9, 10, 15, 7, 115, 15, 102215, 15]
  b := [102215, 107, 7, 15]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(3, 6)]]
  fr := [(1, 5), (0, 4), (1, 0), (0, 1), (0, 3), (0, 1), (0, 0), (0, 4), (1, 4), (0, 9), (1, 3), (1, 2), (1, 1), (1,
    4), (0, 4), (2, 1)]

theorem edcsWait4_ok : edcsWait4.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 33 particles, with the corner view answered 4 and the fork view 0. -/
def edcsSectors40 : EdcsCert where
  s := [(12, 20), (12, 21), (13, 19), (12, 22), (14, 18), (13, 22), (15, 17), (14, 21), (16, 16), (15, 21), (14,
    20), (17, 15), (16, 21), (18, 14), (17, 21), (19, 14), (18, 13), (18, 21), (19, 12), (19, 21), (20, 12),
    (20, 21), (21, 12), (21, 20), (21, 13), (22, 19), (21, 14), (22, 18), (21, 15), (21, 18), (21, 16), (20,
    19), (21, 17)]
  a := [8227200, 2083201, 8323202, 2058203, 8320204, 8705205, 8324206, 2188207, 8324208, 521209, 36210, 8323211,
    522212, 2184213, 522214, 512215, 8227216, 524217, 140218, 521219, 525220, 8705221, 549222, 8321223, 2085224,
    2176225, 2082226, 549227, 2080228, 2186229, 2080230, 8194231, 2085232, 1, 8, 12, 20, 30, 23, 101, 108, 112,
    120, 130, 123, 1, 8, 12, 20, 30, 23, 8194201, 11208, 2049212, 36220, 512223, 133230, 1, 2, 4, 10, 6, 12, 8,
    14, 17, 15, 19, 31, 20, 24, 26, 28, 23, 30, 101, 102, 104, 110, 106, 112, 108, 114, 117, 115, 119, 131, 120,
    124, 126, 128, 123, 130, 1, 2, 4, 10, 6, 12, 8, 14, 17, 15, 19, 31, 20, 24, 26, 28, 23, 30, 36202, 133204,
    2049206, 36208, 8194210, 8194212, 133214, 36215, 11217, 8194219, 512224, 2049226, 11228, 512230, 512231, 3,
    5, 10, 8, 6, 4, 9, 12, 14, 11, 16, 17, 18, 31, 15, 26, 32, 28, 27, 25, 30, 103, 105, 110, 108, 106, 104,
    109, 112, 114, 111, 116, 117, 118, 131, 115, 126, 132, 128, 127, 125, 130, 3, 5, 10, 8, 6, 4, 9, 12, 14, 11,
    16, 17, 18, 31, 15, 26, 32, 28, 27, 25, 30, 512204, 11206, 512210, 2049214, 8194215, 36217, 8194226, 133228,
    36231, 2, 0, 6, 14, 19, 21, 22, 28, 24, 102, 100, 106, 114, 119, 121, 122, 128, 124, 2, 0, 6, 14, 19, 21,
    22, 28, 24, 15, 31, 10, 4, 26, 17, 13, 29, 7, 115, 131, 110, 15, 31, 10, 1538215, 24580231, 96210, 104, 126,
    117, 4, 26, 17]
  b := [113, 129, 107, 13, 29, 7, 15, 31, 10, 115, 131, 110, 15, 31, 10, 4097215, 19231, 261210, 15, 31, 10, 115,
    131, 110, 15, 31, 10, 133215, 2049231, 11210, 8194204, 36226, 512217, 15, 31, 10, 4, 26, 17, 115, 131, 110,
    104, 126, 117, 15, 31, 10, 4, 26, 17, 36215, 512231, 8194210, 133204, 2049226, 11217, 15, 31, 10, 4, 26, 17,
    115, 131, 110, 104, 126, 117, 15, 31, 10, 4, 26, 17, 1538215, 24580231, 96210]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 0)], [(3, 1), (2048, 2)]]
  fr := [(1, 5), (0, 10), (0, 2), (1, 4), (0, 5), (1, 3), (0, 11), (2, 4), (0, 11), (0, 0), (3, 7), (0, 2), (0, 9),
    (2, 0), (0, 9), (3, 9), (1, 5), (0, 3), (1, 0), (0, 0), (0, 6), (1, 3), (1, 1), (0, 8), (0, 4), (1, 2), (0,
    1), (1, 1), (0, 7), (2, 2), (0, 7), (3, 11), (0, 4)]

theorem edcsSectors40_ok : edcsSectors40.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 51 particles, with the corner view answered 4 and the fork view 0. -/
def edcsPlusOne40 : EdcsCert where
  s := [(12, 21), (12, 22), (13, 20), (12, 23), (14, 20), (13, 19), (13, 23), (13, 18), (13, 24), (14, 22), (13,
    17), (14, 24), (14, 16), (14, 25), (15, 16), (14, 15), (15, 25), (15, 17), (15, 14), (16, 24), (16, 14),
    (17, 24), (16, 23), (17, 13), (18, 23), (17, 22), (18, 13), (19, 22), (18, 14), (19, 12), (20, 21), (20,
    12), (21, 21), (20, 20), (21, 12), (22, 20), (21, 13), (23, 19), (22, 13), (20, 14), (23, 18), (23, 13),
    (22, 18), (24, 17), (24, 13), (24, 16), (24, 14), (25, 15), (25, 14), (23, 15), (22, 15)]
  a := [8227200, 2083201, 2186202, 2058203, 512204, 2082205, 8741206, 2083207, 2058208, 133209, 8227210, 549211,
    2184212, 2058213, 549214, 8227215, 8705216, 2049217, 140218, 2188219, 8705220, 8705221, 8227222, 140223,
    8321224, 133225, 8737226, 8320227, 2049228, 140229, 2184230, 525231, 8705232, 36233, 549234, 8321235,
    2188236, 2176237, 524238, 8194239, 8739240, 525241, 11242, 2176243, 549244, 8227245, 2186246, 2176247,
    549248, 8705249, 11250, 1, 15, 4, 9, 13, 18, 14, 16, 22, 28, 31, 39, 33, 42, 35, 49, 48, 47, 101, 115, 104,
    109, 113, 118, 114, 116, 122, 128, 131, 139, 133, 142, 135, 149, 148, 147, 1, 15, 4, 9, 13, 18, 14, 16, 22,
    28, 31, 39, 33, 42, 35, 49, 48, 47, 8194201, 36204, 2049209, 2049214, 133222, 11228, 36231, 8194233, 512235,
    512239, 133242, 11249, 1, 0, 7, 2, 6, 8, 11, 17, 22, 20, 14, 23, 25, 26, 24, 30, 31, 34, 36, 32, 50, 35, 41,
    49, 40, 45, 43, 101, 100, 107, 102, 106, 108, 111, 117, 122, 120, 114, 123, 125, 126, 124, 130, 131, 134,
    136, 132, 150, 135, 141, 149, 140, 145, 143, 1, 0, 7, 2, 6, 8, 17, 22, 11, 14, 20, 23, 25, 26, 24, 31, 34,
    36, 32, 30, 50, 35, 41, 49, 40, 45, 43, 11200, 512202, 8194206, 8194207, 8194211, 2049214, 36220, 133222,
    512224, 36226, 36230, 2049232, 133234, 8194236, 512240, 36241, 512245, 11249, 0, 7, 2, 3, 10, 5, 12, 6, 11,
    20, 14, 22, 19, 21, 26, 24, 29, 27, 36, 30, 32, 34, 38, 49, 40, 45, 37, 41, 44, 46, 100, 107, 102, 103, 110,
    105, 112, 106, 111, 120, 114, 122, 119, 121, 126, 124, 129, 127, 136, 130, 132, 134, 138, 149, 140, 145,
    137, 141, 144, 146, 0, 7, 2, 3, 10, 5, 12, 6, 11, 20, 14, 22, 19, 21, 26, 24, 29, 27, 36, 30, 32, 34, 38,
    49, 40, 45, 37, 41, 44, 46, 133214, 8194217, 11222, 512225, 2049249, 36250]
  b := [4, 14, 39, 49, 33, 22, 104, 114, 139, 149, 133, 122, 4, 14, 39, 49, 33, 22, 2049204, 8194214, 11239, 36249,
    133233, 512222, 50, 42, 25, 9, 17, 28, 150, 142, 125, 109, 117, 128, 4, 14, 39, 49, 33, 22, 50, 42, 25, 9,
    17, 28, 257250, 1026242, 4099225, 16388209, 21217, 64228, 50, 42, 25, 9, 17, 28, 104, 114, 139, 149, 133,
    122, 150, 142, 125, 109, 117, 128, 4, 14, 39, 49, 33, 22, 50, 42, 25, 9, 17, 28, 36250, 133242, 512225,
    2049209, 8194217, 11228, 36204, 133214, 512239, 2049249, 8194233, 11222]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 0)], [(2048, 4)]]
  fr := [(1, 5), (0, 10), (2, 2), (1, 4), (0, 0), (0, 1), (2, 5), (0, 10), (1, 4), (3, 0), (1, 5), (1, 1), (2, 0),
    (1, 4), (1, 1), (1, 5), (1, 3), (3, 1), (1, 0), (2, 4), (1, 3), (1, 3), (1, 5), (1, 0), (0, 8), (3, 5), (2,
    1), (0, 5), (3, 2), (1, 0), (2, 0), (0, 6), (1, 3), (0, 0), (1, 1), (0, 8), (2, 4), (1, 2), (0, 3), (0, 0),
    (2, 3), (0, 6), (3, 4), (1, 2), (1, 1), (1, 5), (2, 2), (1, 2), (1, 1), (1, 3), (3, 3)]

theorem edcsPlusOne40_ok : edcsPlusOne40.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 54 particles, with the corner view answered 4 and the fork view 0. -/
def edcsRest40 : EdcsCert where
  s := [(12, 21), (12, 22), (13, 20), (12, 23), (14, 20), (13, 19), (13, 23), (15, 20), (13, 18), (13, 24), (16,
    20), (14, 17), (13, 25), (17, 20), (15, 16), (14, 25), (16, 15), (15, 24), (17, 15), (16, 14), (16, 24),
    (15, 23), (17, 13), (17, 24), (18, 13), (18, 24), (19, 13), (19, 23), (20, 12), (20, 22), (21, 12), (21,
    22), (20, 21), (22, 12), (22, 21), (20, 20), (22, 13), (23, 20), (20, 19), (23, 13), (21, 14), (23, 19),
    (20, 18), (24, 13), (20, 15), (24, 18), (24, 14), (19, 16), (25, 17), (24, 15), (18, 17), (25, 16), (24,
    16), (23, 17)]
  a := [8227200, 2083201, 2186202, 2058203, 525204, 2080205, 549206, 522207, 8227208, 2083209, 525210, 8321211,
    2058212, 512213, 8323214, 8705215, 2186216, 2184217, 512218, 8227219, 521220, 36221, 140222, 525223, 525224,
    8705225, 8705226, 8324227, 140228, 2184229, 525230, 8705231, 2083232, 549233, 8321234, 2080235, 2188236,
    2176237, 2083238, 522239, 8321240, 8227241, 36242, 549243, 8324244, 8321245, 2083246, 8321247, 2176248,
    2085249, 8194250, 549251, 2188252, 8194253, 0, 1, 3, 8, 6, 11, 14, 21, 17, 16, 10, 20, 18, 13, 23, 50, 25,
    26, 47, 28, 42, 38, 30, 31, 33, 34, 53, 41, 37, 43, 46, 49, 52, 100, 101, 103, 108, 106, 111, 114, 121, 117,
    116, 110, 120, 118, 113, 123, 150, 125, 126, 147, 128, 142, 138, 130, 131, 133, 134, 153, 141, 137, 143,
    146, 149, 152, 0, 1, 3, 8, 6, 11, 14, 21, 16, 10, 20, 17, 18, 13, 23, 50, 25, 26, 47, 28, 42, 38, 30, 31,
    33, 34, 53, 41, 37, 43, 46, 49, 52, 36200, 2049201, 11206, 2049210, 133211, 8194213, 11214, 512216, 36217,
    8194218, 2049220, 512221, 11223, 133226, 11230, 8194231, 512233, 133234, 133238, 2049241, 512242, 2049246,
    11247, 133249, 36250, 8194252, 36253, 1, 5, 2, 12, 11, 4, 15, 16, 7, 19, 17, 22, 10, 23, 47, 38, 27, 44, 35,
    32, 29, 40, 30, 36, 34, 39, 46, 52, 51, 48, 101, 105, 102, 112, 111, 104, 115, 116, 107, 119, 117, 122, 110,
    123, 147, 138, 127, 144, 135, 132, 129, 140, 130, 136, 134, 139, 146, 152, 151, 148, 1, 5, 2, 12, 11, 4, 15,
    16, 7, 19, 17, 22, 10, 23, 47, 38, 27, 44, 35, 32, 29, 40, 30, 36, 34, 39, 46, 52, 51, 48, 36201, 512202,
    2049203, 512204, 11205, 36207, 11210, 8194211, 133216, 11217, 512223, 2049227, 11228, 36229, 512230, 36232,
    8194234, 8194235, 8194236, 133237, 2049238, 133239, 8194240, 512244, 36246, 133247, 2049252, 1, 2, 9, 14,
    11, 4, 16, 17, 20, 50, 23, 24, 13, 32, 42, 30, 40, 29, 36, 46, 52, 34, 45, 49, 101, 102, 109, 114, 111, 104,
    116, 117, 120, 150, 123, 124, 113, 132, 142, 130, 140, 129, 136, 146, 152, 134, 145, 149, 1, 2, 9, 14, 11,
    4, 16, 17, 20, 50, 23, 24, 13, 32, 42, 30, 40, 29, 36, 46, 52, 34, 45, 49, 2049201, 11202, 512209, 36211,
    2049213, 11216, 2049217, 8194223, 8194224, 2049229, 11230, 133234, 133236, 133242, 36245, 512246, 11250,
    133252, 0, 1, 3, 9, 2, 11, 5, 7, 6, 21, 17, 16, 50, 10, 13, 18, 47, 23, 24, 26, 27, 28, 44, 38, 36, 42, 35,
    29, 31, 30, 39, 53, 41, 34, 33, 46, 52, 45, 37, 100, 101, 103, 109, 102, 111, 105, 107, 106, 121, 117, 116,
    150, 110, 113, 118, 147, 123, 124, 126, 127, 128, 144, 138, 136, 142, 135, 129, 131, 130, 139, 153, 141,
    134, 133, 146, 152, 145, 137, 0, 1, 3, 9, 2, 11, 5, 7, 6, 21, 17, 16, 50, 10, 13, 18, 47, 23, 24, 26, 27,
    28, 44, 38, 36, 42, 35, 29, 31, 30, 39, 53, 41, 34, 33, 46, 52, 45, 37, 36204, 2049210, 512213, 133218,
    11221, 8194232, 133238, 512240, 36242, 11247, 8194250, 2049253, 4, 40, 47, 32, 10, 38, 104, 140, 147, 132,
    110, 138, 4, 40, 47, 32, 10, 38, 2049204, 11240, 512247, 133232, 36210, 8194238, 21, 18, 42, 53, 50, 13,
    121, 118, 142, 153, 150, 113, 4, 40, 47, 32, 10, 38, 21, 18, 42, 53, 50, 13, 16390221, 70218, 262242,
    1030253, 22250, 4102213, 104, 140, 147, 132, 110, 138, 4, 40, 47, 32, 10, 38, 36204, 512240, 11247, 8194232,
    2049210, 133238]
  b := [4, 40, 47, 32, 10, 38, 104, 140, 147, 132, 110, 138, 4, 40, 47, 32, 10, 38, 512204, 8194240, 2049247,
    36232, 133210, 11238, 4, 40, 47, 32, 10, 38, 21, 18, 42, 53, 50, 13, 16390221, 70218, 262242, 1030253,
    22250, 4102213, 104, 140, 147, 132, 110, 138, 4, 40, 47, 32, 10, 38, 8194204, 36240, 133247, 512232, 11210,
    2049238, 4, 40, 47, 32, 10, 38, 104, 140, 147, 132, 110, 138, 4, 40, 47, 32, 10, 38, 36204, 512240, 11247,
    8194232, 2049210, 133238]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 0)], [(2048, 6)]]
  fr := [(1, 5), (0, 10), (2, 2), (1, 4), (0, 6), (0, 7), (1, 1), (0, 9), (1, 5), (0, 10), (0, 6), (0, 8), (1, 4),
    (3, 5), (0, 2), (1, 3), (2, 2), (2, 0), (3, 2), (1, 5), (0, 0), (3, 0), (1, 0), (0, 6), (0, 6), (1, 3), (1,
    3), (0, 11), (1, 0), (2, 0), (0, 6), (1, 3), (0, 10), (1, 1), (0, 8), (0, 7), (2, 4), (1, 2), (0, 10), (0,
    9), (0, 8), (1, 5), (3, 3), (1, 1), (0, 11), (0, 8), (0, 10), (0, 8), (1, 2), (0, 4), (3, 1), (1, 1), (2,
    4), (3, 4)]

theorem edcsRest40_ok : edcsRest40.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 42 particles, with the corner view answered 4 and the fork view 0. -/
def edcsPlusTwo40 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 18), (12, 21), (14, 18), (13, 17), (13, 21), (14, 16), (13, 22), (14, 20), (15,
    15), (14, 22), (15, 20), (16, 14), (15, 22), (16, 20), (17, 13), (16, 22), (18, 13), (17, 22), (18, 14),
    (19, 12), (18, 21), (17, 15), (20, 12), (19, 21), (18, 20), (16, 16), (21, 12), (20, 20), (21, 13), (21,
    19), (22, 13), (20, 14), (21, 18), (22, 14), (20, 18), (22, 17), (22, 15), (20, 17), (22, 16), (20, 16)]
  a := [8227200, 2082201, 2188202, 2058203, 512204, 8227205, 8739206, 8324207, 2058208, 140209, 8320210, 522211,
    522212, 8324213, 524214, 512215, 140216, 522217, 8741218, 8705219, 2176220, 140221, 2186222, 8324223,
    524224, 8705225, 36226, 8194227, 549228, 8320229, 2184230, 2176231, 549232, 8194233, 8737234, 2080235,
    2058236, 2176237, 2082238, 2080239, 2080240, 36241, 1, 3, 5, 2, 8, 7, 4, 11, 13, 27, 15, 17, 16, 19, 26, 22,
    21, 24, 33, 41, 29, 30, 31, 32, 35, 40, 37, 101, 103, 105, 102, 108, 107, 104, 111, 113, 127, 115, 117, 116,
    119, 126, 122, 121, 124, 133, 141, 129, 130, 131, 132, 135, 140, 137, 1, 3, 5, 2, 8, 7, 4, 11, 13, 27, 15,
    17, 16, 19, 26, 22, 21, 24, 33, 41, 29, 31, 32, 30, 35, 40, 37, 36201, 512202, 2049203, 2049204, 11205,
    11207, 11208, 512211, 8194213, 8194215, 133216, 2049217, 2049219, 11221, 36222, 512224, 133226, 36227,
    8194229, 8194230, 133231, 133232, 11233, 133235, 2049237, 36240, 512241, 1, 3, 5, 6, 9, 27, 12, 23, 15, 19,
    18, 20, 21, 24, 41, 39, 36, 34, 29, 31, 32, 101, 103, 105, 106, 109, 127, 112, 123, 115, 119, 118, 120, 121,
    124, 141, 139, 136, 134, 129, 131, 132, 1, 3, 5, 6, 9, 27, 12, 23, 15, 19, 18, 20, 21, 24, 41, 39, 36, 34,
    29, 31, 32, 8194201, 11203, 8194209, 133215, 36220, 133221, 36224, 2049227, 512229, 2049231, 512236, 11241,
    3, 8, 2, 9, 10, 27, 4, 14, 15, 16, 22, 21, 26, 20, 33, 36, 41, 30, 38, 37, 31, 103, 108, 102, 109, 110, 127,
    104, 114, 115, 116, 122, 121, 126, 120, 133, 136, 141, 130, 138, 137, 131, 3, 8, 2, 9, 10, 27, 4, 14, 15,
    22, 21, 16, 26, 20, 33, 36, 41, 30, 38, 31, 37, 11202, 11203, 8194206, 512208, 133209, 8194210, 11212,
    512214, 36215, 8194216, 36218, 2049220, 133221, 2049222, 133223, 512227, 133230, 2049231, 512234, 11236,
    36237, 36238, 2049239, 8194241, 3, 1, 8, 0, 6, 9, 11, 7, 2, 12, 27, 14, 17, 13, 10, 23, 15, 22, 16, 21, 18,
    20, 25, 41, 36, 29, 24, 28, 30, 38, 39, 34, 35, 40, 37, 31, 103, 101, 108, 100, 106, 109, 111, 107, 102,
    112, 127, 114, 117, 113, 110, 123, 115, 122, 116, 121, 118, 120, 125, 141, 136, 129, 124, 128, 130, 138,
    139, 134, 135, 140, 137, 131, 3, 1, 8, 0, 6, 9, 11, 7, 2, 12, 27, 14, 17, 13, 10, 23, 15, 22, 16, 21, 18,
    20, 25, 41, 36, 29, 24, 28, 30, 38, 39, 34, 35, 40, 37, 31, 512204, 11209, 133220, 36226, 8194233, 2049236,
    4, 33, 26, 104, 133, 126, 4, 33, 26, 36241, 512215, 8194227, 11204, 133233, 2049226, 4, 33, 26, 104, 133,
    126, 4, 33, 26, 512204, 8194233, 36226, 4, 33, 26, 104, 133, 126, 4, 33, 26, 41, 15, 27, 20204, 256233,
    4098226, 141, 115, 127, 41, 15, 27, 2049241, 11215, 133227, 9, 20, 36, 41, 15, 27, 109, 120, 136, 141, 115,
    127, 9, 20, 36, 4, 33, 26, 41, 15, 27, 67241, 1029215, 16385227]
  b := [104, 133, 126, 4, 33, 26, 2049204, 11233, 133226, 4, 33, 26, 104, 133, 126, 4, 33, 26, 41, 15, 27, 20204,
    256233, 4098226, 141, 115, 127, 41, 15, 27, 512241, 8194215, 36227, 41, 15, 27, 141, 115, 127, 4, 33, 26,
    41, 15, 27, 67241, 1029215, 16385227]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 0)], [(2048, 1)]]
  fr := [(1, 5), (0, 1), (2, 4), (1, 4), (3, 11), (1, 5), (2, 3), (0, 11), (1, 4), (1, 0), (0, 5), (0, 9), (0, 9),
    (0, 11), (0, 3), (3, 4), (1, 0), (0, 9), (2, 5), (1, 3), (1, 2), (1, 0), (2, 2), (0, 11), (0, 3), (1, 3),
    (3, 9), (3, 0), (1, 1), (0, 5), (2, 0), (1, 2), (1, 1), (3, 7), (2, 1), (0, 7), (1, 4), (1, 2), (0, 1), (0,
    7), (0, 7), (3, 2)]

theorem edcsPlusTwo40_ok : edcsPlusTwo40.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 22 particles, with the corner view answered 4 and the fork view 0. -/
def edcsDrift40 : EdcsCert where
  s := [(18, 13), (18, 12), (17, 14), (16, 14), (17, 15), (16, 13), (15, 15), (16, 16), (16, 12), (15, 17), (15,
    12), (14, 12), (13, 13), (13, 14), (14, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20),
    (12, 21)]
  a := [2176200, 36201, 8737202, 2184203, 2176204, 2083205, 8194206, 8320207, 549208, 8194209, 524210, 140211,
    8227212, 2184213, 512214, 8227215, 2080216, 2080217, 2082218, 2082219, 2085220, 2049221, 0, 1, 4, 7, 8, 9,
    10, 21, 20, 19, 18, 17, 16, 15, 100, 101, 104, 107, 108, 109, 110, 121, 120, 119, 118, 117, 116, 115, 0, 1,
    4, 7, 8, 9, 10, 21, 20, 19, 18, 17, 16, 15, 512201, 133204, 8194207, 11208, 133209, 133210, 36216, 2049217,
    36218, 2049219, 8194220, 4, 1, 7, 2, 8, 3, 5, 6, 9, 14, 16, 12, 104, 101, 107, 102, 108, 103, 105, 106, 109,
    114, 116, 112, 4, 1, 7, 2, 8, 3, 5, 6, 9, 14, 16, 12, 36200, 2049202, 36203, 2049204, 36205, 133206, 512207,
    512208, 11209, 2049214, 2049216, 4, 0, 2, 7, 8, 9, 5, 10, 6, 11, 20, 17, 16, 13, 104, 100, 102, 107, 108,
    109, 105, 110, 106, 111, 120, 117, 116, 113, 4, 0, 2, 7, 8, 9, 5, 10, 6, 11, 20, 17, 16, 13, 2049200, 36201,
    36202, 2049206, 2049207, 133209, 11213, 8194217, 512220, 0, 1, 7, 2, 3, 9, 13, 17, 20, 19, 18, 100, 101,
    107, 102, 103, 109, 113, 117, 120, 119, 118, 0, 1, 7, 2, 3, 9, 13, 17, 20, 19, 18, 2049209, 6, 9, 106, 109,
    6, 9, 106, 6, 36206, 2049209, 6, 106, 6, 2049206, 6, 9, 106, 6, 65206, 14, 6, 114, 14, 65214]
  b := [106, 6, 106, 109, 6, 9, 106, 6, 36206, 2049209, 6, 106, 6, 2049206, 14, 6, 9, 114, 106, 14, 6, 65206, 6,
    114, 14, 65214]
  w := [6, 9, 14]
  ks := [[(65, 1)], [(17, 4)], [(273, 0)], [(2048, 5)]]
  fr := [(1, 2), (0, 0), (2, 1), (2, 0), (1, 2), (0, 10), (3, 2), (0, 5), (1, 1), (0, 0), (0, 3), (1, 0), (1, 5),
    (2, 0), (3, 2), (1, 5), (0, 7), (0, 7), (0, 1), (0, 1), (0, 4), (0, 0)]

theorem edcsDrift40_ok : edcsDrift40.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 45 particles, with the corner view answered 4 and the fork view 1. -/
def edcsSectors41 : EdcsCert where
  s := [(12, 20), (12, 21), (13, 19), (12, 22), (14, 19), (12, 23), (14, 20), (15, 18), (13, 23), (16, 18), (15,
    17), (14, 23), (16, 16), (14, 24), (17, 15), (15, 24), (18, 14), (16, 24), (19, 14), (17, 24), (20, 13),
    (18, 23), (21, 12), (19, 23), (18, 22), (22, 12), (19, 24), (20, 22), (23, 12), (20, 24), (24, 12), (21,
    23), (24, 13), (22, 22), (23, 14), (23, 21), (23, 15), (22, 14), (23, 20), (24, 15), (22, 16), (23, 19),
    (24, 16), (24, 18), (24, 17)]
  a := [8227200, 2080201, 140202, 2082203, 8738204, 2058205, 2049206, 2189207, 521208, 512209, 8227210, 549211,
    8320212, 2058213, 8320214, 524215, 140216, 524217, 8705218, 8705219, 8323220, 2187221, 140222, 8736223,
    36224, 524225, 2058226, 133227, 522228, 8705229, 549230, 8324231, 2176232, 8320233, 8740234, 2176235,
    2185236, 11237, 2085238, 549239, 8194240, 8227241, 2082242, 2176243, 2082244, 1, 3, 2, 8, 11, 13, 10, 7, 15,
    9, 14, 19, 16, 24, 21, 18, 26, 20, 31, 25, 40, 33, 28, 36, 41, 38, 32, 39, 44, 43, 101, 103, 102, 108, 111,
    113, 110, 107, 115, 109, 114, 119, 116, 124, 121, 118, 126, 120, 131, 125, 140, 133, 128, 136, 141, 138,
    132, 139, 144, 143, 1, 3, 2, 8, 11, 13, 10, 7, 15, 9, 14, 19, 16, 24, 21, 18, 26, 20, 31, 25, 40, 33, 28,
    36, 41, 38, 32, 39, 44, 43, 8194201, 8194202, 11203, 2049207, 36208, 133210, 36211, 2049213, 11214, 2049215,
    11216, 512218, 11219, 512220, 133221, 133225, 512226, 36228, 512231, 36232, 2049233, 11236, 8194238,
    2049239, 8194241, 133243, 133244, 0, 2, 13, 6, 15, 7, 21, 16, 14, 26, 27, 29, 37, 36, 44, 30, 32, 43, 100,
    102, 113, 106, 115, 107, 121, 116, 114, 126, 127, 129, 137, 136, 144, 130, 132, 143, 0, 2, 13, 6, 15, 7, 21,
    16, 14, 26, 27, 29, 37, 36, 44, 30, 32, 43, 8194200, 133202, 512206, 11207, 512209, 133214, 11215, 2049221,
    36224, 11226, 36227, 512229, 36230, 2049232, 133236, 8194237, 8194240, 2049244, 0, 3, 2, 5, 1, 8, 10, 4, 15,
    12, 7, 17, 14, 19, 21, 20, 23, 26, 29, 22, 31, 25, 28, 36, 34, 35, 33, 42, 44, 38, 30, 32, 39, 100, 103,
    102, 105, 101, 108, 110, 104, 115, 112, 107, 117, 114, 119, 121, 120, 123, 126, 129, 122, 131, 125, 128,
    136, 134, 135, 133, 142, 144, 138, 130, 132, 139, 0, 3, 2, 5, 1, 8, 10, 4, 15, 12, 7, 17, 14, 19, 21, 20,
    23, 26, 29, 22, 31, 25, 28, 36, 34, 35, 33, 42, 44, 38, 30, 32, 39, 37, 27, 6, 9, 40, 24, 18, 41, 11, 137,
    127, 106, 37, 27, 6, 1538237, 24580227, 96206, 109, 140, 124, 9, 40, 24]
  b := [118, 141, 111, 18, 41, 11, 37, 27, 6, 137, 127, 106, 37, 27, 6, 4097237, 19227, 261206, 37, 27, 6, 137,
    127, 106, 37, 27, 6, 133237, 2049227, 11206, 8194209, 36240, 512224, 37, 27, 6, 9, 40, 24, 137, 127, 106,
    109, 140, 124, 37, 27, 6, 9, 40, 24, 36237, 512227, 8194206, 133209, 2049240, 11224, 37, 27, 6, 9, 40, 24,
    137, 127, 106, 109, 140, 124, 37, 27, 6, 9, 40, 24, 1538237, 24580227, 96206]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 1)], [(3, 1), (2048, 2)]]
  fr := [(1, 5), (0, 7), (1, 0), (0, 1), (2, 1), (1, 4), (3, 7), (2, 4), (0, 0), (0, 0), (1, 5), (1, 1), (0, 5), (1,
    4), (0, 5), (0, 3), (1, 0), (0, 3), (1, 3), (1, 3), (0, 2), (2, 2), (1, 0), (2, 5), (0, 0), (0, 3), (1, 4),
    (3, 11), (0, 9), (1, 3), (1, 1), (0, 11), (1, 2), (0, 5), (2, 3), (1, 2), (2, 0), (3, 9), (0, 4), (1, 1),
    (0, 0), (1, 5), (0, 1), (1, 2), (0, 1)]

theorem edcsSectors41_ok : edcsSectors41.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 51 particles, with the corner view answered 4 and the fork view 1. -/
def edcsPlusOne41 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 18), (13, 20), (14, 17), (13, 21), (14, 19), (15, 16), (13, 22), (16, 16), (15,
    15), (13, 23), (17, 16), (16, 14), (13, 24), (17, 17), (18, 15), (17, 13), (14, 24), (18, 13), (15, 24),
    (19, 13), (16, 23), (20, 13), (17, 23), (16, 22), (21, 13), (18, 23), (16, 21), (21, 14), (22, 12), (19,
    23), (15, 21), (17, 20), (23, 12), (20, 22), (23, 13), (20, 21), (23, 14), (19, 21), (21, 20), (23, 15),
    (22, 19), (24, 15), (22, 16), (23, 18), (24, 16), (21, 17), (24, 17), (21, 18), (20, 17)]
  a := [8227200, 2058201, 8323202, 8740203, 8321204, 2082205, 133206, 2189207, 2083208, 521209, 8227210, 2083211,
    8736212, 8324213, 2058214, 2049215, 133216, 140217, 522218, 525219, 8705220, 525221, 2187222, 524223,
    525224, 2085225, 8736226, 521227, 8740228, 2049229, 140230, 8705231, 11232, 133233, 549234, 2176235,
    2085236, 8738237, 2083238, 11239, 8320240, 2185241, 8321242, 549243, 8323244, 8321245, 2080246, 8738247,
    2176248, 2049249, 11250, 1, 2, 8, 4, 18, 10, 20, 13, 24, 27, 21, 35, 30, 42, 36, 38, 43, 46, 101, 102, 108,
    104, 118, 110, 120, 113, 124, 127, 121, 135, 130, 142, 136, 138, 143, 146, 1, 2, 8, 4, 18, 10, 20, 13, 24,
    27, 21, 35, 30, 42, 36, 38, 43, 46, 36202, 36204, 8194208, 11213, 2049218, 36221, 8194224, 8194227, 512236,
    512238, 512242, 133246, 0, 8, 3, 11, 14, 4, 7, 32, 28, 22, 17, 12, 19, 16, 24, 31, 21, 37, 26, 47, 49, 38,
    42, 34, 41, 45, 48, 100, 108, 103, 111, 114, 104, 107, 132, 128, 122, 117, 112, 119, 116, 124, 131, 121,
    137, 126, 147, 149, 138, 142, 134, 141, 145, 148, 0, 8, 3, 11, 14, 4, 7, 32, 28, 22, 17, 12, 19, 16, 24, 31,
    21, 37, 26, 47, 49, 38, 42, 34, 41, 45, 48, 8194200, 11203, 36207, 11208, 512211, 133212, 11214, 8194216,
    133217, 8194219, 133221, 8194222, 133226, 11228, 512231, 512232, 36234, 2049237, 512241, 2049242, 36245,
    2049247, 2049248, 36249, 0, 8, 2, 11, 14, 3, 5, 18, 6, 32, 22, 13, 7, 9, 28, 25, 17, 15, 33, 12, 27, 19, 16,
    39, 37, 31, 21, 23, 50, 47, 29, 49, 40, 26, 44, 41, 45, 42, 34, 36, 46, 48, 100, 108, 102, 111, 114, 103,
    105, 118, 106, 132, 122, 113, 107, 109, 128, 125, 117, 115, 133, 112, 127, 119, 116, 139, 137, 131, 121,
    123, 150, 147, 129, 149, 140, 126, 144, 141, 145, 142, 134, 136, 146, 148, 0, 8, 2, 11, 14, 3, 5, 18, 6, 32,
    22, 13, 7, 9, 28, 25, 17, 15, 33, 12, 27, 19, 16, 39, 37, 31, 21, 23, 50, 47, 29, 49, 40, 26, 44, 41, 45,
    42, 34, 36, 46, 48, 8194206, 133209, 512212, 11216, 11225, 36228, 36229, 2049232, 512239, 2049244, 8194247,
    133249]
  b := [28, 9, 12, 44, 47, 25, 128, 109, 112, 144, 147, 125, 28, 9, 12, 44, 47, 25, 2049228, 8194209, 11212, 36244,
    133247, 512225, 29, 49, 39, 32, 6, 16, 129, 149, 139, 132, 106, 116, 28, 9, 12, 44, 47, 25, 29, 49, 39, 32,
    6, 16, 257229, 1026249, 4099239, 16388232, 21206, 64216, 29, 49, 39, 32, 6, 16, 128, 109, 112, 144, 147,
    125, 129, 149, 139, 132, 106, 116, 28, 9, 12, 44, 47, 25, 29, 49, 39, 32, 6, 16, 36229, 133249, 512239,
    2049232, 8194206, 11216, 36228, 133209, 512212, 2049244, 8194247, 11225]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 1)], [(2048, 4)]]
  fr := [(1, 5), (1, 4), (0, 2), (2, 3), (0, 8), (0, 1), (3, 1), (2, 4), (0, 10), (0, 0), (1, 5), (0, 10), (2, 5),
    (0, 11), (1, 4), (0, 0), (3, 2), (1, 0), (0, 9), (0, 6), (1, 3), (0, 6), (2, 2), (0, 3), (0, 6), (0, 4), (2,
    5), (0, 0), (2, 3), (3, 3), (1, 0), (1, 3), (3, 0), (0, 0), (1, 1), (1, 2), (0, 4), (2, 1), (0, 10), (3, 5),
    (0, 5), (2, 0), (0, 8), (1, 1), (0, 2), (0, 8), (0, 7), (2, 1), (1, 2), (3, 4), (0, 0)]

theorem edcsPlusOne41_ok : edcsPlusOne41.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 48 particles, with the corner view answered 4 and the fork view 1. -/
def edcsRest41 : EdcsCert where
  s := [(12, 24), (13, 23), (14, 23), (13, 22), (14, 24), (15, 22), (13, 21), (15, 24), (14, 20), (15, 25), (16,
    23), (15, 20), (14, 19), (16, 25), (14, 18), (17, 24), (14, 17), (18, 23), (14, 16), (19, 22), (15, 15),
    (20, 21), (16, 15), (21, 21), (20, 20), (16, 16), (17, 14), (22, 20), (18, 14), (23, 19), (18, 15), (19,
    13), (24, 19), (23, 18), (20, 13), (19, 12), (22, 18), (24, 17), (21, 13), (24, 16), (21, 14), (23, 16),
    (25, 15), (22, 14), (20, 15), (25, 14), (23, 14), (24, 14)]
  a := [8194200, 2189201, 8740202, 2082203, 2058204, 133205, 8227206, 8736207, 2185208, 2058209, 133210, 512211,
    2083212, 8705213, 2082214, 8320215, 2082216, 8320217, 8227218, 8321219, 140220, 2189221, 8738222, 8705223,
    36224, 2049225, 140226, 8320227, 8736228, 2187229, 2049230, 2185231, 512232, 8738233, 524234, 36235, 11236,
    2176237, 549238, 8740239, 2187240, 11241, 2176242, 525243, 8194244, 549245, 524246, 524247, 0, 3, 18, 14, 2,
    20, 11, 5, 7, 9, 22, 25, 10, 13, 28, 30, 17, 35, 34, 44, 24, 36, 27, 46, 41, 33, 39, 32, 45, 42, 100, 103,
    118, 114, 102, 120, 111, 105, 107, 109, 122, 125, 110, 113, 128, 130, 117, 135, 134, 144, 124, 136, 127,
    146, 141, 133, 139, 132, 145, 142, 0, 3, 18, 14, 2, 20, 11, 5, 7, 9, 22, 25, 10, 13, 28, 30, 17, 35, 34, 44,
    24, 36, 27, 46, 41, 33, 39, 32, 45, 42, 133202, 11203, 2049205, 11207, 36211, 11214, 2049217, 133222,
    8194224, 2049227, 2049228, 11230, 11233, 133234, 133236, 2049239, 512244, 133246, 14, 1, 16, 2, 4, 22, 11,
    5, 7, 26, 15, 30, 31, 28, 44, 17, 24, 36, 33, 46, 29, 47, 39, 37, 114, 101, 116, 102, 104, 122, 111, 105,
    107, 126, 115, 130, 131, 128, 144, 117, 124, 136, 133, 146, 129, 147, 139, 137, 14, 16, 2, 1, 4, 22, 11, 5,
    7, 26, 15, 30, 28, 31, 44, 17, 24, 36, 33, 46, 29, 47, 39, 37, 8194201, 133202, 11205, 512210, 8194214,
    11215, 133216, 512217, 8194225, 2049228, 512229, 133230, 36231, 11233, 2049236, 36241, 36246, 2049247, 14,
    3, 16, 6, 12, 8, 1, 2, 15, 31, 28, 19, 17, 34, 21, 38, 40, 33, 23, 43, 29, 27, 46, 47, 114, 103, 116, 106,
    112, 108, 101, 102, 115, 131, 128, 119, 117, 134, 121, 138, 140, 133, 123, 143, 129, 127, 146, 147, 14, 3,
    16, 6, 12, 8, 1, 2, 15, 31, 28, 19, 17, 34, 21, 38, 40, 33, 23, 43, 29, 27, 46, 47, 2049202, 36211, 8194224,
    11228, 133233, 512244, 11, 44, 28, 24, 2, 33, 111, 144, 128, 124, 102, 133, 11, 44, 28, 24, 2, 33, 2049211,
    11244, 512228, 133224, 36202, 8194233, 5, 30, 41, 36, 25, 10, 105, 130, 141, 136, 125, 110, 11, 44, 28, 24,
    2, 33, 5, 30, 41, 36, 25, 10, 16390205, 70230, 262241, 1030236, 22225, 4102210, 111, 144, 128, 124, 102,
    133, 11, 44, 28, 24, 2, 33, 36211, 512244, 11228, 8194224, 2049202, 133233]
  b := [11, 44, 28, 24, 2, 33, 111, 144, 128, 124, 102, 133, 11, 44, 28, 24, 2, 33, 512211, 8194244, 2049228,
    36224, 133202, 11233, 11, 44, 28, 24, 2, 33, 5, 30, 41, 36, 25, 10, 16390205, 70230, 262241, 1030236, 22225,
    4102210, 111, 144, 128, 124, 102, 133, 11, 44, 28, 24, 2, 33, 8194211, 36244, 133228, 512224, 11202,
    2049233, 11, 44, 28, 24, 2, 33, 111, 144, 128, 124, 102, 133, 11, 44, 28, 24, 2, 33, 36211, 512244, 11228,
    8194224, 2049202, 133233]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 1)], [(2048, 6)]]
  fr := [(0, 0), (2, 4), (2, 3), (0, 1), (1, 4), (3, 0), (1, 5), (2, 5), (2, 0), (1, 4), (3, 5), (0, 0), (0, 10),
    (1, 3), (0, 1), (0, 5), (0, 1), (0, 5), (1, 5), (0, 8), (1, 0), (2, 4), (2, 1), (1, 3), (0, 0), (3, 1), (1,
    0), (0, 5), (2, 5), (2, 2), (3, 2), (2, 0), (0, 0), (2, 1), (0, 3), (0, 0), (3, 4), (1, 2), (1, 1), (2, 3),
    (2, 2), (3, 3), (1, 2), (0, 6), (0, 0), (1, 1), (0, 3), (0, 3)]

theorem edcsRest41_ok : edcsRest41.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 48 particles, with the corner view answered 4 and the fork view 1. -/
def edcsPlusTwo41 : EdcsCert where
  s := [(12, 22), (13, 22), (13, 23), (14, 21), (13, 24), (15, 21), (14, 20), (14, 24), (15, 19), (15, 24), (16,
    18), (16, 23), (17, 18), (17, 23), (16, 22), (17, 19), (18, 17), (18, 23), (19, 16), (18, 24), (19, 22),
    (20, 16), (19, 15), (19, 24), (20, 14), (20, 24), (21, 13), (21, 23), (22, 13), (22, 23), (21, 22), (23,
    13), (22, 24), (23, 22), (23, 14), (24, 12), (24, 21), (24, 14), (22, 15), (24, 20), (24, 15), (24, 19),
    (24, 16), (23, 19), (23, 17), (22, 20), (23, 18), (22, 17)]
  a := [11200, 8738201, 2085202, 2187203, 2058204, 512205, 8227206, 525207, 8324208, 8705209, 140210, 2185211,
    8738212, 521213, 36214, 2049215, 8323216, 8736217, 2187218, 2058219, 133220, 512221, 8227222, 522223,
    8321224, 8705225, 140226, 2185227, 521228, 8736229, 36230, 8740231, 2049232, 8323233, 2189234, 133235,
    2176236, 549237, 8194238, 2083239, 2080240, 549241, 2176242, 2189243, 8740244, 8194245, 2085246, 11247, 0,
    1, 4, 3, 8, 10, 14, 19, 23, 21, 26, 27, 45, 29, 32, 31, 34, 35, 40, 42, 36, 100, 101, 104, 103, 108, 110,
    114, 119, 123, 121, 126, 127, 145, 129, 132, 131, 134, 135, 140, 142, 136, 0, 1, 4, 3, 8, 10, 14, 19, 23,
    21, 26, 27, 45, 29, 32, 31, 34, 35, 40, 42, 36, 11201, 8194203, 8194208, 133210, 512214, 11219, 8194221,
    512223, 512227, 2049229, 133231, 36234, 36240, 2049242, 36245, 1, 8, 9, 12, 13, 16, 17, 23, 22, 31, 44, 46,
    29, 41, 40, 101, 108, 109, 112, 113, 116, 117, 123, 122, 131, 144, 146, 129, 141, 140, 1, 8, 9, 12, 13, 16,
    17, 23, 22, 31, 44, 46, 29, 41, 40, 36200, 2049201, 36208, 11212, 36213, 512216, 2049217, 8194223, 133229,
    11231, 8194232, 512235, 512240, 133244, 8194246, 0, 2, 10, 16, 15, 13, 19, 20, 28, 47, 32, 33, 46, 35, 42,
    100, 102, 110, 116, 115, 113, 119, 120, 128, 147, 132, 133, 146, 135, 142, 0, 2, 10, 16, 15, 13, 19, 20, 28,
    47, 32, 33, 46, 35, 42, 8194202, 11209, 8194210, 512213, 133215, 8194216, 512219, 11220, 133222, 36228,
    512233, 2049241, 36242, 36246, 2049247, 1, 3, 8, 6, 2, 7, 5, 9, 12, 14, 11, 19, 10, 15, 13, 22, 16, 18, 17,
    23, 24, 20, 25, 21, 47, 45, 30, 27, 28, 38, 33, 44, 46, 43, 29, 31, 34, 37, 39, 40, 42, 41, 101, 103, 108,
    106, 102, 107, 105, 109, 112, 114, 111, 119, 110, 115, 113, 122, 116, 118, 117, 123, 124, 120, 125, 121,
    147, 145, 130, 127, 128, 138, 133, 144, 146, 143, 129, 131, 134, 137, 139, 140, 142, 141, 1, 3, 8, 6, 2, 7,
    9, 12, 14, 5, 11, 19, 10, 15, 13, 22, 16, 18, 17, 23, 24, 20, 25, 21, 47, 45, 30, 27, 28, 38, 33, 44, 46,
    43, 29, 31, 34, 37, 39, 40, 42, 41, 11205, 512214, 8194221, 2049230, 133238, 36245, 14, 21, 45, 114, 121,
    145, 14, 21, 45, 36247, 512220, 8194215, 11214, 133221, 2049245, 14, 21, 45, 114, 121, 145, 14, 21, 45,
    512214, 8194221, 36245, 14, 21, 45, 114, 121, 145, 14, 21, 45, 47, 20, 15, 20214, 256221, 4098245, 147, 120,
    115, 47, 20, 15, 2049247, 11220, 133215, 5, 38, 30, 47, 20, 15, 105, 138, 130, 147, 120, 115, 5, 38, 30, 14,
    21, 45, 47, 20, 15, 67247, 1029220, 16385215]
  b := [114, 121, 145, 14, 21, 45, 2049214, 11221, 133245, 14, 21, 45, 114, 121, 145, 14, 21, 45, 47, 20, 15,
    20214, 256221, 4098245, 147, 120, 115, 47, 20, 15, 512247, 8194220, 36215, 47, 20, 15, 147, 120, 115, 14,
    21, 45, 47, 20, 15, 67247, 1029220, 16385215]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 1)], [(2048, 1)]]
  fr := [(0, 0), (2, 1), (0, 4), (2, 2), (1, 4), (0, 0), (1, 5), (0, 6), (0, 11), (1, 3), (1, 0), (2, 0), (2, 1),
    (0, 0), (3, 11), (3, 0), (0, 2), (2, 5), (2, 2), (1, 4), (3, 4), (3, 7), (1, 5), (0, 9), (0, 8), (1, 3), (1,
    0), (2, 0), (0, 0), (2, 5), (0, 0), (2, 3), (0, 0), (0, 2), (2, 4), (0, 0), (1, 2), (1, 1), (0, 0), (0, 10),
    (0, 7), (1, 1), (1, 2), (2, 4), (2, 3), (3, 9), (0, 4), (3, 2)]

theorem edcsPlusTwo41_ok : edcsPlusTwo41.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 22 particles, with the corner view answered 4 and the fork view 1. -/
def edcsDrift41 : EdcsCert where
  s := [(18, 14), (17, 15), (16, 15), (16, 14), (15, 16), (16, 13), (16, 12), (15, 12), (14, 13), (13, 14), (13,
    15), (14, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 19), (14, 19), (15, 18), (14, 20), (15, 20),
    (16, 20)]
  a := [133200, 8705201, 2189202, 2083203, 8194204, 2085205, 549206, 140207, 8321208, 8227209, 2185210, 512211,
    8227212, 2080213, 2082214, 2058215, 524216, 8738217, 133218, 2058219, 524220, 512221, 0, 1, 2, 3, 5, 20, 18,
    4, 7, 17, 11, 16, 10, 15, 14, 12, 100, 101, 102, 103, 105, 120, 118, 104, 107, 117, 111, 116, 110, 115, 114,
    112, 0, 1, 2, 3, 5, 20, 18, 4, 7, 17, 11, 16, 10, 15, 14, 12, 133201, 36203, 133204, 512205, 133210,
    2049211, 36214, 2049215, 8194216, 11217, 8194218, 133220, 1, 5, 21, 18, 6, 3, 19, 10, 9, 101, 105, 121, 118,
    106, 103, 119, 110, 109, 1, 5, 21, 18, 6, 3, 19, 10, 9, 512203, 11210, 36218, 2049219, 20, 3, 4, 8, 19, 17,
    120, 103, 104, 108, 119, 117, 20, 3, 4, 8, 19, 17, 2049204, 36208, 512217, 512220, 20, 18, 10, 8, 16, 17,
    13, 15, 14, 120, 118, 110, 108, 116, 117, 113, 115, 114, 20, 18, 10, 8, 16, 17, 13, 15, 14, 2049218, 4, 18,
    104, 118, 4, 18, 104, 4, 36204, 2049218, 4, 104, 4, 2049204, 4, 18, 104, 4, 65204, 11, 4, 111, 11, 65211]
  b := [104, 4, 104, 118, 4, 18, 104, 4, 36204, 2049218, 4, 104, 4, 2049204, 11, 4, 18, 111, 104, 11, 4, 65204, 4,
    111, 11, 65211]
  w := [4, 11, 18]
  ks := [[(65, 1)], [(17, 4)], [(273, 1)], [(2048, 5)]]
  fr := [(0, 0), (1, 3), (2, 4), (0, 10), (3, 2), (0, 4), (1, 1), (1, 0), (0, 8), (1, 5), (2, 0), (3, 2), (1, 5),
    (0, 7), (0, 1), (1, 4), (0, 3), (2, 1), (0, 0), (1, 4), (0, 3), (0, 0)]

theorem edcsDrift41_ok : edcsDrift41.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 42 particles, with the corner view answered 4 and the fork view by staying. -/
def edcsSectors46 : EdcsCert where
  s := [(12, 23), (12, 24), (13, 22), (13, 24), (13, 21), (14, 24), (14, 20), (15, 24), (15, 20), (16, 24), (15,
    21), (16, 19), (17, 24), (17, 18), (18, 24), (18, 17), (19, 24), (19, 16), (20, 24), (20, 15), (20, 25),
    (21, 23), (21, 14), (21, 25), (22, 13), (22, 24), (23, 12), (23, 24), (24, 12), (24, 23), (24, 13), (24,
    22), (25, 13), (24, 21), (25, 14), (24, 20), (24, 15), (24, 19), (24, 16), (23, 15), (24, 18), (24, 17)]
  a := [8227200, 2058201, 2176202, 522203, 8227204, 521205, 140206, 525207, 8742208, 521209, 2049210, 8320211,
    521212, 8321213, 525214, 8323215, 524216, 8323217, 8742218, 8321219, 2058220, 133221, 8323222, 8705223,
    8324224, 140225, 140226, 8705227, 549228, 2176229, 2058230, 2080231, 549232, 2085233, 2176234, 2083235,
    8742236, 2085237, 2082238, 11239, 2085240, 2083241, 2, 6, 10, 7, 13, 14, 19, 20, 21, 25, 39, 30, 41, 35, 34,
    102, 106, 110, 107, 113, 114, 119, 120, 121, 125, 139, 130, 141, 135, 134, 2, 6, 10, 7, 13, 14, 19, 20, 21,
    25, 39, 30, 41, 35, 34, 8, 18, 36, 11202, 36207, 8194208, 512210, 512213, 36214, 512218, 512219, 36221,
    2049225, 133230, 8194235, 36236, 8194239, 8194241, 0, 3, 2, 11, 9, 13, 17, 14, 16, 24, 25, 30, 41, 27, 28,
    38, 37, 31, 100, 103, 102, 111, 109, 113, 117, 114, 116, 124, 125, 130, 141, 127, 128, 138, 137, 131, 0, 3,
    2, 9, 13, 11, 17, 14, 16, 24, 25, 30, 41, 27, 28, 38, 37, 31, 2049202, 2049203, 8194209, 11211, 512213,
    36214, 2049216, 36217, 11224, 133225, 11230, 133231, 512237, 133238, 8194241, 1, 3, 4, 2, 5, 8, 9, 11, 12,
    17, 15, 16, 18, 22, 23, 24, 25, 26, 38, 30, 36, 40, 33, 29, 32, 37, 31, 101, 103, 104, 102, 105, 108, 109,
    111, 112, 117, 115, 116, 118, 122, 123, 124, 125, 126, 138, 130, 136, 140, 133, 129, 132, 137, 131, 1, 3, 4,
    2, 5, 8, 9, 11, 12, 17, 15, 16, 18, 22, 23, 24, 25, 26, 38, 30, 36, 40, 33, 29, 32, 37, 31, 39, 21, 10, 13,
    41, 14, 19, 35, 7, 139, 121, 110, 39, 21, 10, 1538239, 24580221, 96210, 113, 141, 114, 13, 41, 14]
  b := [119, 135, 107, 19, 35, 7, 39, 21, 10, 139, 121, 110, 39, 21, 10, 4097239, 19221, 261210, 39, 21, 10, 139,
    121, 110, 39, 21, 10, 133239, 2049221, 11210, 8194213, 36241, 512214, 39, 21, 10, 13, 41, 14, 139, 121, 110,
    113, 141, 114, 39, 21, 10, 13, 41, 14, 36239, 512221, 8194210, 133213, 2049241, 11214, 39, 21, 10, 13, 41,
    14, 139, 121, 110, 113, 141, 114, 39, 21, 10, 13, 41, 14, 1538239, 24580221, 96210]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 6)], [(3, 1), (2048, 2)]]
  fr := [(1, 5), (1, 4), (1, 2), (0, 9), (1, 5), (0, 0), (1, 0), (0, 6), (2, 1), (0, 0), (3, 7), (0, 5), (0, 0), (0,
    8), (0, 6), (0, 2), (0, 3), (0, 2), (2, 1), (0, 8), (1, 4), (3, 11), (0, 2), (1, 3), (0, 11), (1, 0), (1,
    0), (1, 3), (1, 1), (1, 2), (1, 4), (0, 7), (1, 1), (0, 4), (1, 2), (0, 10), (2, 1), (0, 4), (0, 1), (3, 9),
    (0, 4), (0, 10)]

theorem edcsSectors46_ok : edcsSectors46.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 54 particles, with the corner view answered 4 and the fork view by staying. -/
def edcsPlusOne46 : EdcsCert where
  s := [(12, 18), (12, 19), (13, 17), (12, 20), (14, 16), (12, 21), (15, 15), (12, 22), (16, 15), (15, 14), (13,
    22), (17, 15), (16, 13), (13, 23), (14, 21), (17, 13), (13, 24), (15, 20), (18, 13), (13, 25), (15, 19),
    (19, 13), (14, 25), (19, 14), (20, 12), (15, 24), (19, 15), (21, 12), (16, 24), (15, 23), (20, 15), (22,
    12), (17, 24), (15, 22), (23, 12), (18, 24), (24, 12), (19, 23), (24, 13), (20, 22), (24, 14), (21, 21),
    (24, 15), (22, 20), (25, 15), (23, 16), (22, 19), (25, 16), (22, 17), (21, 19), (23, 18), (24, 17), (20,
    19), (19, 20)]
  a := [8227200, 2085201, 8323202, 2083203, 8320204, 2085205, 2190206, 2058207, 521208, 8227209, 8742210, 512211,
    140212, 2083213, 8324214, 524215, 2082216, 2176217, 525218, 2058219, 36220, 8742221, 8705222, 2080223,
    140224, 2190225, 2058226, 521227, 524228, 2085229, 512230, 525231, 521232, 36233, 521234, 8705235, 549236,
    8323237, 2085238, 8321239, 2082240, 8323241, 2190242, 2176243, 549244, 8323245, 8742246, 2176247, 8194248,
    522249, 8321250, 8320251, 140252, 8194253, 3, 5, 7, 16, 14, 22, 9, 20, 17, 33, 29, 8, 15, 11, 23, 26, 53,
    24, 30, 52, 39, 27, 49, 41, 31, 48, 43, 45, 51, 44, 103, 105, 107, 116, 114, 122, 109, 120, 117, 133, 129,
    108, 115, 111, 123, 126, 153, 124, 130, 152, 139, 127, 149, 141, 131, 148, 143, 145, 151, 144, 3, 5, 7, 16,
    14, 22, 9, 20, 17, 33, 29, 8, 15, 11, 23, 26, 53, 24, 30, 52, 39, 27, 49, 41, 31, 48, 43, 45, 51, 44, 10, 6,
    25, 21, 46, 42, 8194203, 11205, 133206, 36210, 36211, 512214, 133215, 11216, 133217, 512221, 8194223, 11225,
    2049226, 133227, 36231, 8194233, 512239, 2049241, 2049242, 8194246, 512248, 36249, 2049251, 11252, 3, 0, 1,
    2, 5, 10, 6, 33, 25, 17, 32, 11, 26, 35, 21, 37, 52, 41, 39, 27, 48, 46, 31, 34, 36, 38, 42, 103, 100, 101,
    102, 105, 110, 106, 133, 125, 117, 132, 111, 126, 135, 121, 137, 152, 141, 139, 127, 148, 146, 131, 134,
    136, 138, 142, 3, 0, 1, 2, 5, 10, 6, 33, 25, 17, 32, 11, 26, 35, 21, 37, 52, 41, 39, 27, 48, 46, 31, 34, 36,
    38, 42, 8194200, 133202, 2049206, 8194210, 2049211, 36221, 133225, 11232, 133233, 512235, 36236, 2049238,
    11242, 512246, 11248, 0, 16, 13, 19, 14, 25, 12, 6, 15, 18, 35, 23, 49, 50, 42, 36, 47, 51, 100, 116, 113,
    119, 114, 125, 112, 106, 115, 118, 135, 123, 149, 150, 142, 136, 147, 151, 0, 16, 13, 19, 14, 25, 12, 6, 15,
    18, 35, 23, 49, 50, 42, 36, 47, 51, 36206, 11207, 2049208, 512213, 8194218, 133224, 8194225, 133229, 512242,
    2049243, 11245, 36250, 7, 2, 13, 10, 4, 33, 25, 6, 8, 29, 28, 32, 11, 18, 24, 21, 46, 45, 48, 42, 50, 43,
    40, 38, 107, 102, 113, 110, 104, 133, 125, 106, 108, 129, 128, 132, 111, 118, 124, 121, 146, 145, 148, 142,
    150, 143, 140, 138, 7, 2, 13, 10, 4, 33, 25, 6, 8, 29, 28, 32, 11, 18, 24, 21, 46, 45, 48, 42, 50, 43, 40,
    38, 133208, 11211, 36214, 8194220, 512223, 11229, 36230, 2049233, 2049245, 133248, 8194249, 512253]
  b := [14, 8, 23, 45, 49, 29, 114, 108, 123, 145, 149, 129, 14, 8, 23, 45, 49, 29, 2049214, 8194208, 11223, 36245,
    133249, 512229, 30, 48, 53, 33, 20, 11, 130, 148, 153, 133, 120, 111, 14, 8, 23, 45, 49, 29, 30, 48, 53, 33,
    20, 11, 257230, 1026248, 4099253, 16388233, 21220, 64211, 30, 48, 53, 33, 20, 11, 114, 108, 123, 145, 149,
    129, 130, 148, 153, 133, 120, 111, 14, 8, 23, 45, 49, 29, 30, 48, 53, 33, 20, 11, 36230, 133248, 512253,
    2049233, 8194220, 11211, 36214, 133208, 512223, 2049245, 8194249, 11229]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 6)], [(2048, 4)]]
  fr := [(1, 5), (0, 4), (0, 2), (0, 10), (0, 5), (0, 4), (2, 0), (1, 4), (0, 0), (1, 5), (2, 1), (3, 2), (1, 0),
    (0, 10), (0, 11), (0, 3), (0, 1), (1, 2), (0, 6), (1, 4), (3, 1), (2, 1), (1, 3), (0, 7), (1, 0), (2, 0),
    (1, 4), (0, 0), (0, 3), (0, 4), (3, 3), (0, 6), (0, 0), (3, 0), (0, 0), (1, 3), (1, 1), (0, 2), (0, 4), (0,
    8), (0, 1), (0, 2), (2, 0), (1, 2), (1, 1), (0, 2), (2, 1), (1, 2), (3, 4), (0, 9), (0, 8), (0, 5), (1, 0),
    (3, 5)]

theorem edcsPlusOne46_ok : edcsPlusOne46.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 51 particles, with the corner view answered 4 and the fork view by staying. -/
def edcsRest46 : EdcsCert where
  s := [(12, 20), (12, 21), (13, 19), (13, 21), (13, 18), (13, 22), (14, 20), (13, 17), (13, 23), (15, 19), (14,
    16), (13, 24), (15, 18), (15, 15), (14, 24), (16, 14), (14, 25), (15, 23), (17, 14), (15, 25), (17, 15),
    (18, 13), (16, 25), (19, 13), (17, 25), (20, 13), (18, 24), (21, 13), (19, 23), (21, 14), (22, 12), (20,
    23), (21, 15), (23, 12), (21, 22), (22, 15), (23, 13), (21, 21), (24, 13), (20, 21), (22, 20), (25, 13),
    (19, 21), (23, 19), (25, 14), (18, 22), (24, 18), (25, 15), (24, 17), (25, 16), (23, 17)]
  a := [8227200, 2058201, 2176202, 8742203, 2085204, 2080205, 8320206, 8227207, 2082208, 2176209, 8323210, 2058211,
    36212, 8321213, 8742214, 140215, 2058216, 133217, 8742218, 525219, 2049220, 140221, 521222, 524223, 8705224,
    522225, 8323226, 8742227, 140228, 2082229, 140230, 8705231, 2058232, 549233, 2176234, 512235, 2058236,
    8742237, 521238, 524239, 8324240, 549241, 140242, 8320243, 2085244, 8194245, 2176246, 2083247, 8742248,
    2176249, 11250, 0, 1, 2, 5, 8, 6, 12, 45, 23, 28, 25, 39, 31, 29, 34, 30, 35, 40, 33, 36, 43, 100, 101, 102,
    105, 108, 106, 112, 145, 123, 128, 125, 139, 131, 129, 134, 130, 135, 140, 133, 136, 143, 0, 1, 2, 5, 8, 6,
    12, 45, 23, 28, 25, 39, 31, 29, 34, 30, 35, 40, 33, 36, 43, 3, 27, 37, 11202, 2049206, 11208, 133223,
    2049228, 11229, 133236, 133239, 2049243, 7, 4, 10, 9, 6, 17, 22, 20, 24, 26, 42, 29, 39, 32, 50, 38, 41, 44,
    107, 104, 110, 109, 106, 117, 122, 120, 124, 126, 142, 129, 139, 132, 150, 138, 141, 144, 7, 4, 10, 9, 6,
    17, 22, 20, 24, 26, 42, 29, 39, 32, 50, 38, 41, 44, 11204, 8194205, 133206, 8194207, 133210, 512212, 11222,
    512224, 36225, 2049226, 2049229, 8194235, 133238, 11239, 512240, 36241, 2049244, 36245, 7, 8, 10, 11, 4, 2,
    5, 16, 13, 12, 6, 19, 15, 22, 45, 26, 24, 21, 23, 25, 29, 28, 39, 36, 40, 35, 38, 46, 43, 47, 49, 41, 44,
    107, 108, 110, 111, 104, 102, 105, 116, 113, 112, 106, 119, 115, 122, 145, 126, 124, 121, 123, 125, 129,
    128, 139, 136, 140, 135, 138, 146, 143, 147, 149, 141, 144, 7, 8, 10, 11, 4, 2, 5, 16, 13, 12, 6, 19, 15,
    22, 45, 26, 24, 21, 23, 25, 29, 28, 39, 36, 40, 35, 38, 46, 43, 47, 49, 41, 44, 14, 18, 48, 2049206, 36209,
    8194212, 11217, 133220, 11229, 512232, 36235, 133239, 8194242, 512245, 2049250, 9, 32, 29, 42, 6, 39, 109,
    132, 129, 142, 106, 139, 9, 32, 29, 42, 6, 39, 2049209, 11232, 512229, 133242, 36206, 8194239, 17, 20, 35,
    50, 12, 45, 117, 120, 135, 150, 112, 145, 9, 32, 29, 42, 6, 39, 17, 20, 35, 50, 12, 45, 16390217, 70220,
    262235, 1030250, 22212, 4102245, 109, 132, 129, 142, 106, 139, 9, 32, 29, 42, 6, 39, 36209, 512232, 11229,
    8194242, 2049206, 133239]
  b := [9, 32, 29, 42, 6, 39, 109, 132, 129, 142, 106, 139, 9, 32, 29, 42, 6, 39, 512209, 8194232, 2049229, 36242,
    133206, 11239, 9, 32, 29, 42, 6, 39, 17, 20, 35, 50, 12, 45, 16390217, 70220, 262235, 1030250, 22212,
    4102245, 109, 132, 129, 142, 106, 139, 9, 32, 29, 42, 6, 39, 8194209, 36232, 133229, 512242, 11206, 2049239,
    9, 32, 29, 42, 6, 39, 109, 132, 129, 142, 106, 139, 9, 32, 29, 42, 6, 39, 36209, 512232, 11229, 8194242,
    2049206, 133239]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 6)], [(2048, 6)]]
  fr := [(1, 5), (1, 4), (1, 2), (2, 1), (0, 4), (0, 7), (0, 5), (1, 5), (0, 1), (1, 2), (0, 2), (1, 4), (3, 1), (0,
    8), (2, 1), (1, 0), (1, 4), (3, 0), (2, 1), (0, 6), (3, 2), (1, 0), (0, 0), (0, 3), (1, 3), (0, 9), (0, 2),
    (2, 1), (1, 0), (0, 1), (1, 0), (1, 3), (1, 4), (1, 1), (1, 2), (3, 3), (1, 4), (2, 1), (0, 0), (0, 3), (0,
    11), (1, 1), (1, 0), (0, 5), (0, 4), (3, 5), (1, 2), (0, 10), (2, 1), (1, 2), (3, 4)]

theorem edcsRest46_ok : edcsRest46.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 42 particles, with the corner view answered 4 and the fork view by staying. -/
def edcsPlusTwo46 : EdcsCert where
  s := [(12, 17), (12, 18), (13, 16), (12, 19), (14, 16), (12, 20), (15, 15), (12, 21), (16, 14), (13, 21), (17,
    14), (14, 21), (17, 15), (18, 13), (14, 22), (15, 20), (18, 15), (16, 16), (19, 12), (15, 22), (16, 20),
    (15, 19), (20, 12), (16, 22), (21, 12), (16, 23), (22, 12), (17, 23), (23, 12), (18, 22), (23, 13), (19,
    21), (22, 14), (20, 20), (22, 15), (21, 19), (22, 16), (21, 18), (21, 17), (20, 17), (19, 18), (20, 16)]
  a := [8227200, 2082201, 140202, 2083203, 8705204, 2082205, 8324206, 2058207, 140208, 524209, 8742210, 8742211,
    2190212, 8320213, 2058214, 2190215, 512216, 8194217, 140218, 522219, 512220, 36221, 524222, 549223, 525224,
    2058225, 524226, 8705227, 549228, 8320229, 2176230, 8321231, 8227232, 8320233, 2080234, 2176235, 2176236,
    2082237, 8742238, 2190239, 8194240, 36241, 1, 5, 9, 4, 14, 6, 19, 8, 17, 20, 23, 13, 29, 22, 41, 33, 37, 26,
    32, 34, 36, 101, 105, 109, 104, 114, 106, 119, 108, 117, 120, 123, 113, 129, 122, 141, 133, 137, 126, 132,
    134, 136, 1, 5, 9, 4, 14, 6, 19, 8, 17, 20, 23, 13, 29, 22, 41, 33, 37, 26, 32, 34, 36, 11, 10, 38, 11201,
    11204, 11205, 8194206, 133208, 133209, 36210, 8194211, 2049213, 11214, 512217, 512219, 36220, 133222,
    2049223, 133226, 2049229, 133232, 2049233, 36234, 2049236, 11237, 512238, 8194241, 1, 3, 9, 11, 19, 6, 10,
    13, 31, 29, 37, 24, 38, 26, 34, 101, 103, 109, 111, 119, 106, 110, 113, 131, 129, 137, 124, 138, 126, 134,
    1, 3, 9, 11, 19, 6, 10, 13, 29, 31, 37, 38, 26, 24, 34, 15, 12, 39, 11201, 512203, 133206, 11209, 512210,
    36211, 11212, 133213, 2049215, 11219, 8194224, 133226, 2049229, 36231, 2049234, 2049237, 8194238, 133239, 1,
    3, 5, 7, 9, 21, 16, 18, 13, 40, 37, 31, 29, 22, 35, 33, 24, 26, 101, 103, 105, 107, 109, 121, 116, 118, 113,
    140, 137, 131, 129, 122, 135, 133, 124, 126, 1, 3, 5, 7, 9, 21, 16, 18, 13, 40, 37, 31, 29, 22, 35, 33, 24,
    26, 11203, 512209, 8194213, 11216, 2049221, 133224, 2049231, 36237, 133240, 0, 3, 2, 9, 11, 14, 6, 4, 17,
    21, 15, 19, 8, 25, 10, 12, 20, 23, 27, 40, 16, 37, 31, 13, 41, 39, 24, 32, 38, 28, 30, 34, 36, 100, 103,
    102, 109, 111, 114, 106, 104, 117, 121, 115, 119, 108, 125, 110, 112, 120, 123, 127, 140, 116, 137, 131,
    113, 141, 139, 124, 132, 138, 128, 130, 134, 136, 0, 3, 2, 9, 11, 14, 6, 4, 17, 21, 15, 19, 8, 25, 10, 12,
    20, 23, 27, 40, 16, 37, 31, 13, 41, 39, 24, 32, 38, 28, 30, 34, 36, 11209, 133213, 8194216, 512221, 2049237,
    36240, 21, 16, 40, 121, 116, 140, 21, 16, 40, 36241, 512220, 8194217, 11221, 133216, 2049240, 21, 16, 40,
    121, 116, 140, 21, 16, 40, 512221, 8194216, 36240, 21, 16, 40, 121, 116, 140, 21, 16, 40, 41, 20, 17, 20221,
    256216, 4098240, 141, 120, 117, 41, 20, 17, 2049241, 11220, 133217, 9, 13, 37, 41, 20, 17, 109, 113, 137,
    141, 120, 117, 9, 13, 37, 21, 16, 40, 41, 20, 17, 67241, 1029220, 16385217]
  b := [121, 116, 140, 21, 16, 40, 2049221, 11216, 133240, 21, 16, 40, 121, 116, 140, 21, 16, 40, 41, 20, 17,
    20221, 256216, 4098240, 141, 120, 117, 41, 20, 17, 512241, 8194220, 36217, 41, 20, 17, 141, 120, 117, 21,
    16, 40, 41, 20, 17, 67241, 1029220, 16385217]
  w := []
  ks := [[(65, 1)], [(17, 4)], [(273, 6)], [(2048, 1)]]
  fr := [(1, 5), (0, 1), (1, 0), (0, 10), (1, 3), (0, 1), (0, 11), (1, 4), (1, 0), (0, 3), (2, 1), (2, 1), (2, 0),
    (0, 5), (1, 4), (2, 0), (3, 7), (3, 0), (1, 0), (0, 9), (3, 4), (3, 11), (0, 3), (1, 1), (0, 6), (1, 4), (0,
    3), (1, 3), (1, 1), (0, 5), (1, 2), (0, 8), (1, 5), (0, 5), (0, 7), (1, 2), (1, 2), (0, 1), (2, 1), (2, 0),
    (3, 9), (3, 2)]

theorem edcsPlusTwo46_ok : edcsPlusTwo46.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 21 particles, with the corner view answered 4 and the fork view by staying. -/
def edcsDrift46 : EdcsCert where
  s := [(18, 16), (18, 15), (17, 17), (18, 14), (16, 17), (18, 13), (17, 13), (17, 12), (16, 12), (15, 13), (14,
    13), (13, 14), (13, 15), (14, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 19), (14, 18), (13, 20)]
  a := [2176200, 2082201, 8705202, 2080203, 11204, 549205, 2058206, 549207, 140208, 8705209, 140210, 8227211,
    2190212, 512213, 8227214, 2080215, 2082216, 2058217, 8742218, 133219, 2049220, 0, 1, 4, 10, 20, 11, 17, 16,
    100, 101, 104, 110, 120, 111, 117, 116, 0, 1, 4, 10, 20, 11, 17, 16, 18, 36201, 133204, 36216, 2049217,
    8194218, 2, 4, 9, 13, 18, 15, 16, 102, 104, 109, 113, 118, 115, 116, 2, 4, 9, 13, 18, 15, 16, 11204, 36209,
    2049213, 512218, 3, 1, 6, 7, 4, 8, 9, 18, 103, 101, 106, 107, 104, 108, 109, 118, 3, 1, 6, 7, 4, 8, 9, 18,
    2049204, 133206, 36218, 2049220, 5, 6, 19, 20, 18, 14, 17, 105, 106, 119, 120, 118, 114, 117, 5, 6, 19, 20,
    18, 14, 17, 12, 2049219, 4, 19, 104, 119, 4, 19, 104, 4, 36204, 2049219, 4, 104, 4, 2049204, 4, 19, 104, 4,
    65204, 13, 4, 113, 13, 65213]
  b := [104, 4, 104, 119, 4, 19, 104, 4, 36204, 2049219, 4, 104, 4, 2049204, 13, 4, 19, 113, 104, 13, 4, 65204, 4,
    113, 13, 65213]
  w := [4, 13, 19]
  ks := [[(65, 1)], [(17, 4)], [(273, 6)], [(2048, 5)]]
  fr := [(1, 2), (0, 1), (1, 3), (0, 7), (3, 2), (1, 1), (1, 4), (1, 1), (1, 0), (1, 3), (1, 0), (1, 5), (2, 0), (3,
    2), (1, 5), (0, 7), (0, 1), (1, 4), (2, 1), (0, 0), (0, 0)]

theorem edcsDrift46_ok : edcsDrift46.check = true :=
  EdcsCert.check_of_fast (by decide +kernel)

/-! ## The straight table -/

theorem edcs_ks3 {P : Program} {a b c : List (ℕ × ℕ)} (ha : EdcsHas P a) (hb : EdcsHas P b)
    (hc : EdcsHas P c) : ∀ K ∈ [a, b, c], EdcsHas P K := by
  intro K hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl <;> assumption

theorem edcs_ks4 {P : Program} {a b c d : List (ℕ × ℕ)} (ha : EdcsHas P a) (hb : EdcsHas P b)
    (hc : EdcsHas P c) (hd : EdcsHas P d) : ∀ K ∈ [a, b, c, d], EdcsHas P K := by
  intro K hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl <;> assumption

/-- The straight table, a line view answered sideways and a corner view answered away from one of its two neighbours. -/
theorem edcs_case3 {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (hL : EdcsOne P 65 1)
    (hV : EdcsOne P 17 3) : EdcsFails P 69 := by
  rcases edcs_core_cases P with h | h | h | h | h | h | h | h | h
  · exact (EdcsCert.fails edcsHug3_ok (by decide) h1 (edcs_ks3 hL hV h)).mono (by decide)
  · exact (EdcsCert.fails edcsSide3_ok (by decide) h1 (edcs_ks3 hL hV h)).mono (by decide)
  · exact (EdcsCert.fails edcsPass3_ok (by decide) h1 (edcs_ks3 hL hV h)).mono (by decide)
  · exact (EdcsCert.fails edcsWait3_ok (by decide) h1 (edcs_ks3 hL hV h)).mono (by decide)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact (EdcsCert.fails edcsSectors30_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsSectors31_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsSectors36_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact (EdcsCert.fails edcsPlusTwo30_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsPlusTwo31_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsPlusTwo36_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact (EdcsCert.fails edcsPlusOne30_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsPlusOne31_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsPlusOne36_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact (EdcsCert.fails edcsDrift30_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsDrift31_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsDrift36_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact (EdcsCert.fails edcsRest30_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsRest31_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsRest36_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)

/-- The straight table, a line view answered sideways and a corner view answered away from both neighbours. -/
theorem edcs_case4 {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (hL : EdcsOne P 65 1)
    (hV : EdcsOne P 17 4) : EdcsFails P 69 := by
  rcases edcs_core_cases P with h | h | h | h | h | h | h | h | h
  · exact (EdcsCert.fails edcsHug4_ok (by decide) h1 (edcs_ks3 hL hV h)).mono (by decide)
  · exact (EdcsCert.fails edcsSide4_ok (by decide) h1 (edcs_ks3 hL hV h)).mono (by decide)
  · exact (EdcsCert.fails edcsPass4_ok (by decide) h1 (edcs_ks3 hL hV h)).mono (by decide)
  · exact (EdcsCert.fails edcsWait4_ok (by decide) h1 (edcs_ks3 hL hV h)).mono (by decide)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact (EdcsCert.fails edcsSectors40_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsSectors41_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsSectors46_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact (EdcsCert.fails edcsPlusTwo40_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsPlusTwo41_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsPlusTwo46_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact (EdcsCert.fails edcsPlusOne40_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsPlusOne41_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsPlusOne46_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact (EdcsCert.fails edcsDrift40_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsDrift41_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsDrift46_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact (EdcsCert.fails edcsRest40_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsRest41_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)
    · exact (EdcsCert.fails edcsRest46_ok (by decide) h1 (edcs_ks4 hL hV hY h)).mono (by decide)

/-- **The straight table fails on connected starts if some line view is answered sideways and some corner
view is not answered between the two neighbours.** Let `P` answer every `oneView e` straight away, one
line view `d + t` with `t` one of `1, 2, 4, 5`, and one corner view not `d' + 1`. Then `P` fails on an
admitted, contracted, connected start of at most 69 particles, whatever it answers to the other views. -/
theorem edcs_straight_fails {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3))
    {d t : ZMod 6} (ht : t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5) (hL : P (edcsLineView d) = .expand (d + t))
    {d' : ZMod 6} (hV : P (edcsCornerView d') ≠ .expand (d' + 1)) : EdcsFails P 69 := by
  have hL := edcs_line_cases ht hL
  rcases edcs_corner_cases hV with hV | hV | hV | hV
  · exact edcs_case3 h1 hL hV
  · exact edcs_case4 h1 hL hV
  · exact (edcs_corner_toward hV).mono (by decide)
  · exact (edcs_corner_stay hV).mono (by decide)

/-- **What connected starts leave of the straight table**: a program with the straight table that scatters
the connected contracted starts of at most 69 particles either answers no line view sideways (it stays or
goes along the line), or answers every corner view between the two neighbours. -/
theorem edcs_straight_table {P : Program} (h : EdcSolves P 69)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) :
    (∀ d, P (edcsLineView d) = .stay ∨ P (edcsLineView d) = .expand d ∨
        P (edcsLineView d) = .expand (d + 3)) ∨
      ∀ d, P (edcsCornerView d) = .expand (d + 1) := by
  by_contra hno
  rw [not_or, not_forall, not_forall] at hno
  obtain ⟨⟨d, hL⟩, d', hV⟩ := hno
  rw [not_or, not_or] at hL
  obtain ⟨hs, h0, h3⟩ := hL
  have six : ∀ d a : ZMod 6, a = d ∨ a = d + 3 ∨
      ∃ t : ZMod 6, (t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5) ∧ a = d + t := by decide
  cases hP : P (edcsLineView d) with
  | stay => exact hs hP
  | expand a =>
    rcases six d a with rfl | rfl | ⟨t, ht, rfl⟩
    · exact h0 hP
    · exact h3 hP
    · obtain ⟨w, a, b, c, e, f⟩ := edcs_straight_fails h1 ht hP hV
      exact f (h w a b c e)

/-- What is left, for the row restricted to connected contracted starts. -/
theorem edcs_row_straight {P : Program} (h : ∀ w, model_event_driven.admits P w →
      (∀ i, (w.init i).tail = none) → ConnectedShape w.occupied → model_event_driven.Solves P w)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) :
    (∀ d, P (edcsLineView d) = .stay ∨ P (edcsLineView d) = .expand d ∨
        P (edcsLineView d) = .expand (d + 3)) ∨
      ∀ d, P (edcsCornerView d) = .expand (d + 1) :=
  edcs_straight_table (fun w a b c _ => h w a b c) h1

/-- The hypotheses of `edcs_straight_fails` can be met: Algorithm A of the source, changed on two views. -/
theorem edcs_straight_example : ∃ P : Program, (∀ e, P (oneView e) = .expand (e + 3)) ∧
    P (edcsLineView 0) = .expand (0 + 1) ∧ P (edcsCornerView 0) ≠ .expand (0 + 1) := by
  classical
  have near : ∀ (o : Look) (d : ZMod 6), (mkLook o).near d = symCell (o d) := fun _ _ => rfl
  have ne : ∀ o o' : Look, (∃ d, symCell (o d) ≠ symCell (o' d)) → mkLook o ≠ mkLook o' := by
    rintro o o' ⟨d, hd⟩ h
    exact hd ((near o d).symm.trans ((congrArg (fun v => v.near d) h).trans (near o' d)))
  have n1 : ∀ e, oneView e ≠ edcsLineView 0 := fun e => ne _ _ (by revert e; decide)
  have n2 : ∀ e, oneView e ≠ edcsCornerView 0 := fun e => ne _ _ (by revert e; decide)
  have n3 : edcsCornerView 0 ≠ edcsLineView 0 := ne _ _ (by decide)
  refine ⟨fun v => if v = edcsLineView 0 then .expand (0 + 1) else if v = edcsCornerView 0 then .stay
    else AlgADeadlock.algorithmA true v, fun e => ?_, ?_, ?_⟩
  · simp only [n1 e, n2 e, ite_false]
    refine AlgADeadlock.algorithmA_one true _ e ?_ fun x hx => ?_
    · rw [oneView, near]; simp [symCell]
    · rw [oneView, near]; simp [hx, symCell]
  · simp
  · simp [n3]

end MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnectedStraight
