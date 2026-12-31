module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Models.EventDriven

@[expose] public section

/-!
# Scattering amoebots: which exclusion the admitted runs keep (D8, hub task 1478)

Follow-up D8 of hub task 147 (note 8636). The brief asks that every admitted run of
`model_silbot` (weak scheduler) and `model_event_driven` (ED-Async) keep the particles on
distinct nodes, `Matter.Exclusive` (pairwise disjoint occupied sets), at every time.

Since the Generator 2b of hub task 145 (Lean d6704b531) both models are
`Assemble.Matter.Silbot.model`, whose physics follows the SILBOT sources: an expansion needs only
a free *edge*, and "node u may still be occupied by another particle. If the other particle leaves
node u in the future, the expanded particle will contract into node u" (DAngelo2020Silent
p. 207622; Navarra2025Scattering §2, PDF p. 2). The tail of an expanded particle may therefore lie
on the head of another particle.

* **Proved (every run, every scheduler)**: `silbot_headExclusive`, `eventDriven_headExclusive`.
  From an admitted start, every run (admitted or not) keeps `HeadExclusive`: every particle well
  formed, the heads (the nodes the particles occupy) pairwise distinct, no edge used by two
  particles, and contracted particles on pairwise disjoint nodes ([Navarra2025Scattering] Def. 2,
  §4.1.2: contracted particles on distinct nodes). This is `Silbot.Run.valid`.
* **Refuted**: `silbot_exclusive_fails`, `eventDriven_exclusive_fails`. The literal statement with
  `Matter.Exclusive` is false under both schedulers. Counterexample `triWorld`: three contracted
  particles on the triangle `(0,0)`, `(1,0)`, `(0,1)`, frames rotated by `0, 2, 4`, the
  always-expand program, and the periodic run `triRun` (look 0, look 1, look 2, move 0, move 1,
  move 2, repeated). Each particle expands toward the next particle's node; after the first round
  every contraction is blocked forever. The run is fair, and it is event-driven under the "as soon
  as" reading `Silbot.EDAtOnce` of the model (hub task 7790): each particle has a neighbour at its
  first Look, afterwards all are expanded, and the three moves of a round form one batch, which
  starts when every particle holds a decision. At time 4
  particle 0 occupies `(0,0)` and `(1,0)` while particle 1 is contracted at `(1,0)`.

Engine finding: `MatterGoal.runAdmissible_physicallyValid` (old amoebot engine) does not apply to
these models any more; the exclusion they keep is `Silbot.Valid` (heads), not `Matter.Exclusive`.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.Exclusive

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-- `model_silbot` is, by definition (`rfl`), the SILBOT model `Silbot.model` built from the assumptions `axesToAssumptions axes_silbot familyGoal` and the reading `scatteringReading` (weak scheduler). No hypotheses. -/
theorem model_silbot_eq :
    model_silbot = Silbot.model (axesToAssumptions axes_silbot familyGoal) scatteringReading := rfl

/-- `model_event_driven` is, by definition (`rfl`), the SILBOT model `Silbot.model` built from `axesToAssumptions axes_event_driven familyGoal` and the reading `eventDrivenReading` (ED-Async scheduler). No hypotheses. -/
theorem model_event_driven_eq :
    model_event_driven =
      Silbot.model (axesToAssumptions axes_event_driven familyGoal) eventDrivenReading := rfl

/-- Distinct heads, well formed, no shared edge, contracted particles on distinct nodes. -/
def HeadExclusive {ι : Type} (c : ι → Silbot.Shape) : Prop :=
  (∀ i, (c i).WellFormed) ∧ (∀ i j, i ≠ j → (c i).head ≠ (c j).head) ∧
  (∀ i j, i ≠ j → ∀ x y, Uses (c i) x y → ¬ Uses (c j) x y) ∧
  (∀ i j, i ≠ j → (c i).contracted → (c j).contracted →
    Disjoint (c i).occupied (c j).occupied)

/-- If a configuration `c` of shapes is `Silbot.Valid` (every shape well formed, heads pairwise distinct, no edge used by two particles), then it is `HeadExclusive`. For two contracted particles the occupied sets are their heads, which are distinct, hence disjoint. -/
theorem headExclusive_of_valid {ι : Type} {c : ι → Silbot.Shape} (h : Silbot.Valid c) :
    HeadExclusive c := by
  refine ⟨h.1, fun i j hij => (h.2 i j hij).1, fun i j hij => (h.2 i j hij).2, ?_⟩
  intro i j hij hi hj
  have hh := (h.2 i j hij).1
  unfold Amp.occupied
  rw [show (c i).tail = none from hi, show (c j).tail = none from hj]
  simpa using hh

/-- For any readings `R`, program `P` and instance `w` whose initial configuration `w.init` is `Silbot.Valid`, every run `r` (admissible or not, any scheduler) is `HeadExclusive` at every time `t`: the shapes of `r.state P R.sensing w.init t` keep distinct heads, no shared edge, and disjoint contracted particles. Follows from `Silbot.Run.valid`. -/
theorem every_run_headExclusive (R : Silbot.Readings) (P : Silbot.Program) (w : MatterInstance)
    (hv : Silbot.Valid w.init) (r : Silbot.Run (Fin w.n)) (t : ℕ) :
    HeadExclusive (r.state P R.sensing w.init t).shape :=
  headExclusive_of_valid (r.valid P R.sensing hv t)

/-- SILBOT (weak scheduler): if `model_silbot` admits program `P` on instance `w`, then for every run `r` of `Fin w.n` (admissibility `_hr` is not used) and every time `t`, the configuration `r.state P scatteringReading.sensing w.init t` is `HeadExclusive`. The validity of `w.init` comes from the admission. -/
theorem silbot_headExclusive (P : Silbot.Program) (w : MatterInstance)
    (hw : model_silbot.admits P w) (r : Silbot.Run (Fin w.n))
    (_hr : Silbot.Admissible scatteringReading P w r) (t : ℕ) :
    HeadExclusive (r.state P scatteringReading.sensing w.init t).shape := by
  have h : 0 < w.n ∧ scatteringReading.shape w.occupied ∧ Silbot.Valid w.init ∧
      scatteringReading.input w := hw
  exact every_run_headExclusive _ P w h.2.2.1 r t

/-- Event-driven (ED-Async): if `model_event_driven` admits program `P` on instance `w`, then for every run `r` of `Fin w.n` (admissibility `_hr` is not used) and every time `t`, the configuration `r.state P eventDrivenReading.sensing w.init t` is `HeadExclusive`. The validity of `w.init` comes from the admission. -/
theorem eventDriven_headExclusive (P : Silbot.Program) (w : MatterInstance)
    (hw : model_event_driven.admits P w) (r : Silbot.Run (Fin w.n))
    (_hr : Silbot.Admissible eventDrivenReading P w r) (t : ℕ) :
    HeadExclusive (r.state P eventDrivenReading.sensing w.init t).shape := by
  have h : 0 < w.n ∧ eventDrivenReading.shape w.occupied ∧ Silbot.Valid w.init ∧
      eventDrivenReading.input w := hw
  exact every_run_headExclusive _ P w h.2.2.1 r t

/-! ## The counterexample to `Matter.Exclusive` -/

/-- The three nodes of the triangle used in the counterexample, in cyclic order: `corner 0 = (0, 0)`, `corner 1 = (1, 0)` and `corner 2 = (0, 1)`. Particle `i` starts at `corner i`. -/
def corner : Fin 3 → Node := ![(0,0), (1,0), (0,1)]
/-- The direction index assigned to particle `i` in the counterexample: `rot 0 = 0`, `rot 1 = 2` and `rot 2 = 4`. By `corner_step`, stepping from `corner i` along `dirVec (rot i)` reaches the next corner `corner (i + 1)`. -/
def rot : Fin 3 → ZMod 6 := ![0, 2, 4]
/-- The initial shape of particle `i` in the counterexample: contracted at `corner i`, with no tail (`none`). -/
def tri (i : Fin 3) : Silbot.Shape := ⟨corner i, none⟩
/-- The expanded shape particle `i` reaches in the counterexample: head at `corner i` and tail at `corner (i + 1)`, the node of the next particle in the cyclic order. `expd i` is the shape the always-expand program gives particle `i` once it has moved. -/
def expd (i : Fin 3) : Silbot.Shape := ⟨corner i, some (corner (i+1))⟩

/-- Stepping from `corner i` along the direction `rot i` lands on the next triangle corner `corner (i + 1)`, indices taken cyclically in `Fin 3`. This is the adjacency used to expand particle `i` toward particle `i + 1`. -/
theorem corner_step (i : Fin 3) : corner i + dirVec (rot i) = corner (i+1) := by
  fin_cases i <;> rfl

/-- The three corners are pairwise distinct nodes: `corner` is injective, so `corner a = corner b` implies `a = b`. -/
theorem corner_inj : Function.Injective corner := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [corner] at h)

/-- In `Fin 3`, the cyclic successor `i + 1` is never `i` itself. -/
theorem succ_ne (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide

/-- If `j ≠ m`, the expanded shape `expd j` does not use the edge from `corner m` to `corner (m + 1)`. An expanded shape uses only the edge between its own head and tail, so this follows from injectivity of `corner` and the successor being distinct. -/
theorem expd_free (j m : Fin 3) (h : j ≠ m) : ¬ Uses (expd j) (corner m) (corner (m+1)) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact h (corner_inj h1)
  · have e1 := corner_inj h1
    have e2 := corner_inj (Option.some.inj h2)
    subst e1
    fin_cases m <;> simp at e2

/-- The periodic event schedule of the counterexample run, of period 6: for `t % 6 < 3` it is a look by particle `⟨t % 6, _⟩`, and otherwise it is a move by particle `⟨t % 6 - 3, _⟩`. Each particle looks once and then moves once per period, in particle order. -/
def triEv (t : ℕ) : Silbot.Event (Fin 3) :=
  if h : t % 6 < 3 then .look ⟨t % 6, h⟩ else .move ⟨t % 6 - 3, by omega⟩

/-- The periodic run of the counterexample: its event at time `t` is `triEv t`, and particle `i` is given frame `rot i` (with second component `false`). -/
def triRun : Silbot.Run (Fin 3) := ⟨triEv, fun i => ⟨rot i, false⟩⟩

/-- If `t % 6 = k.val`, then `t` lies in the look phase of the period (so `k.val < 3`) and the event of `triRun` at time `t` is the look by particle `k`. -/
theorem ev_look {k : Fin 3} {t : ℕ} (h : t % 6 = k.val) : triRun.ev t = .look k := by
  have : t % 6 < 3 := by omega
  simp only [triRun, triEv, this, dite_true]
  congr 1; ext; simp [h]

/-- If `t % 6 = k.val + 3`, then `t` lies in the move phase of the period and the event of `triRun` at time `t` is the move by particle `k`. -/
theorem ev_move {k : Fin 3} {t : ℕ} (h : t % 6 = k.val + 3) : triRun.ev t = .move k := by
  have : ¬ t % 6 < 3 := by omega
  simp only [triRun, triEv, this, dite_false]
  congr 1; ext; simp; omega

theorem ev_eq_look {k : Fin 3} {t : ℕ} (h : triRun.ev t = .look k) : t % 6 = k.val := by
  simp only [triRun, triEv] at h
  split at h
  · cases h; rfl
  · cases h

theorem ev_eq_move {k : Fin 3} {t : ℕ} (h : triRun.ev t = .move k) : t % 6 = k.val + 3 := by
  simp only [triRun, triEv] at h
  split at h
  · cases h
  · cases h; simp; omega

def S (t : ℕ) : Silbot.State (Fin 3) :=
  ⟨fun i => if i.val + 4 ≤ t then expd i else tri i,
   fun i => if i.val < t % 6 ∧ t % 6 ≤ i.val + 3 then some (.toward (corner (i+1))) else none⟩

theorem S_head (t : ℕ) (i : Fin 3) : ((S t).shape i).head = corner i := by
  simp only [S]; split <;> rfl

theorem tri_state (sig : Sensing) (t : ℕ) : triRun.state expandProgram sig tri t = S t := by
  induction t with
  | zero =>
    simp only [Run.state, S, Silbot.State.mk.injEq]
    constructor <;> funext i <;> simp [tri]
  | succ t ih =>
    simp only [Run.state, ih]
    have h6 : t % 6 < 6 := Nat.mod_lt _ (by norm_num)
    by_cases hl : t % 6 < 3
    · -- a Look of k
      let k : Fin 3 := ⟨t % 6, hl⟩
      rw [ev_look (k := k) rfl]
      have hp : (S t).pending k = none := by simp [S, k]
      simp only [Silbot.State.step, hp, ite_true]
      unfold S
      simp only [Silbot.State.mk.injEq]
      refine ⟨?_, ?_⟩
      · funext i
        have : (i.val + 4 ≤ t + 1) ↔ (i.val + 4 ≤ t) := by
          constructor
          · intro h; by_contra h'; have : t = i.val + 3 := by omega
            omega
          · omega
        simp only [this]
      · funext i
        by_cases hik : i = k
        · subst hik
          simp only [Function.update_self, expandProgram, resolve, Amp.neighbour,
            LocalOrientation.toGlobal, triRun]
          have hs := S_head t k
          simp only [S] at hs
          simp only [hs, Bool.false_eq_true, ite_false, add_zero, corner_step]
          have : k.val < (t + 1) % 6 ∧ (t + 1) % 6 ≤ k.val + 3 := by
            simp only [k]; omega
          simp [this]
        · rw [Function.update_of_ne hik]
          have hv : i.val ≠ k.val := fun h => hik (Fin.ext h)
          have : (i.val < (t + 1) % 6 ∧ (t + 1) % 6 ≤ i.val + 3) ↔
              (i.val < t % 6 ∧ t % 6 ≤ i.val + 3) := by
            simp only [k] at hv; omega
          simp only [this]
    · -- a Move of m
      let m : Fin 3 := ⟨t % 6 - 3, by omega⟩
      rw [ev_move (k := m) (by simp [m]; omega)]
      have hp : (S t).pending m = some (.toward (corner (m+1))) := by
        simp only [S, m]; rw [ite_eq_left_of_eq_true _ _ (eq_true <| by simp; omega)]
      have hmv : moveShape (S t).shape m (.toward (corner (m+1))) = expd m := by
        by_cases hf : m.val + 4 ≤ t
        · have ht : ((S t).shape m).tail = some (corner (m+1)) := by
            simp only [S, ite_eq_left_of_eq_true _ _ (eq_true hf)]; rfl
          rw [contract_blocked _ m _ _ ht ⟨m+1, S_head t (m+1)⟩]
          simp only [S, ite_eq_left_of_eq_true _ _ (eq_true hf)]
        · have hc : ((S t).shape m).contracted := by
            show ((S t).shape m).tail = none
            simp only [S, ite_eq_right_of_eq_false _ _ (eq_false hf)]; rfl
          have hadj : lattice.Adj ((S t).shape m).head (corner (m+1)) :=
            ⟨rot m, by rw [S_head, corner_step]⟩
          have hfree : ¬ edgeOccupied (S t).shape ((S t).shape m).head (corner (m+1)) := by
            rintro ⟨j, hj⟩
            rw [S_head] at hj
            by_cases hjm : j = m
            · rw [hjm] at hj
              rcases hj with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [show ((S t).shape m).tail = none from hc] at h <;>
                cases h
            · simp only [S] at hj
              split at hj
              · exact expd_free j m hjm hj
              · rcases hj with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
          rw [expand_on_free_edge _ m _ hc hadj hfree, S_head]; rfl
      simp only [Silbot.State.step, hp]
      unfold S at hmv ⊢
      simp only [Silbot.State.mk.injEq]
      refine ⟨?_, ?_⟩
      · funext i
        by_cases him : i = m
        · subst him
          rw [Function.update_self, hmv, ite_eq_left_of_eq_true _ _ (eq_true <| by simp only [m]; omega)]
        · rw [Function.update_of_ne him]
          have hv : i.val ≠ m.val := fun h => him (Fin.ext h)
          have : (i.val + 4 ≤ t + 1) ↔ (i.val + 4 ≤ t) := by
            simp only [m] at hv; omega
          simp only [this]
      · funext i
        by_cases him : i = m
        · subst him
          rw [Function.update_self, ite_eq_right_of_eq_false _ _ (eq_false <| by simp only [m]; omega)]
        · rw [Function.update_of_ne him]
          have hv : i.val ≠ m.val := fun h => him (Fin.ext h)
          have : (i.val < (t + 1) % 6 ∧ (t + 1) % 6 ≤ i.val + 3) ↔
              (i.val < t % 6 ∧ t % 6 ≤ i.val + 3) := by
            simp only [m] at hv; omega
          simp only [this]

theorem tri_states (sig : Sensing) : triRun.state expandProgram sig tri = S :=
  funext (tri_state sig)

theorem tri_valid : Silbot.Valid tri :=
  ⟨fun _ => trivial, fun i j hij =>
    ⟨fun h => hij (corner_inj h), fun x y h => by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h⟩⟩

theorem tri_fair : Fair triRun := fun i t =>
  ⟨⟨6 * t + i.val, by omega, ev_look (by omega)⟩, ⟨6 * t + i.val + 3, by omega, ev_move (by omega)⟩⟩

theorem tri_phased (sig : Sensing) : Phased triRun (triRun.state expandProgram sig tri) := by
  rw [tri_states]
  intro t i
  constructor
  · intro h
    have := ev_eq_look h
    simp only [S]
    rw [ite_eq_right_of_eq_false _ _ (eq_false <| by omega)]
  · intro h
    have := ev_eq_move h
    simp only [S]
    rw [ite_eq_left_of_eq_true _ _ (eq_true <| by omega)]
    simp

/-- The periodic run is a run of the "as soon as" scheduler `Silbot.EDAtOnce`, for every sensing
`sig`: contracted particles look next to a neighbour, and when the batch of the three moves of a
round starts, every particle holds a decision. -/
theorem tri_atOnce (sig : Sensing) :
    EDAtOnce triRun (triRun.state expandProgram sig tri) := by
  rw [tri_states]
  refine ⟨?_, ?_, fun t i _ _ => (tri_fair i t).1.imp fun u hu => ⟨hu.1, Or.inl hu.2⟩,
    fun t i _ _ => (tri_fair i t).1, fun t i _ => (tri_fair i t).2⟩
  · intro t i _ hc
    refine ⟨hc, i + 1, succ_ne i, ?_⟩
    rw [S_head, S_head]
    exact ⟨rot i, (corner_step i).symm⟩
  · intro t j hm hb i hn
    have hj := ev_eq_move hm
    have hj3 := j.isLt
    have hi3 := i.isLt
    have h3 : t % 6 = 3 := by
      rcases hb with h | h
      · omega
      · by_contra hne
        exact h ⟨j.val - 1, by omega⟩ (ev_move (by simp only; omega))
    simp only [S] at hn
    rw [ite_eq_left_of_eq_true _ _ (eq_true <| by omega)] at hn
    cases hn

/-- The three-particle start: a triangle of contracted particles. -/
abbrev triWorld : MatterInstance :=
  { (lineInstance 3) with
    n := 3
    init := tri
    sources := ∅
    colour := fun _ => false }

theorem tri_admits_silbot : model_silbot.admits expandProgram triWorld :=
  ⟨by decide, trivial, tri_valid, fun _ => rfl⟩

theorem tri_admits_eventDriven : model_event_driven.admits expandProgram triWorld :=
  ⟨by decide, trivial, tri_valid, fun _ => rfl⟩

theorem tri_admissible_silbot :
    Silbot.Admissible scatteringReading expandProgram triWorld triRun :=
  ⟨trivial, tri_phased _, tri_fair⟩

theorem tri_admissible_eventDriven :
    Silbot.Admissible eventDrivenReading expandProgram triWorld triRun :=
  ⟨trivial, tri_phased _, tri_atOnce _⟩

/-- At time 4 particle 0 is expanded toward the node of the contracted particle 1. -/
theorem tri_not_exclusive (sig : Sensing) :
    ¬ Matter.Exclusive (triRun.state expandProgram sig tri 4).shape := by
  intro h
  have h01 := h 0 1 (by decide)
  rw [tri_states, Finset.disjoint_left] at h01
  exact h01 (a := corner 1) (by simp [S, expd, Amp.occupied]) (by simp [S, tri, Amp.occupied])

/-- **D8, SILBOT (weak scheduler)**: `Matter.Exclusive` fails on an admitted run. -/
theorem silbot_exclusive_fails :
    ¬ ∀ (P : Silbot.Program) (w : MatterInstance), model_silbot.admits P w →
      ∀ r : Silbot.Run (Fin w.n), Silbot.Admissible scatteringReading P w r →
        ∀ t, Matter.Exclusive (r.state P scatteringReading.sensing w.init t).shape :=
  fun h => tri_not_exclusive _
    (h expandProgram triWorld tri_admits_silbot triRun tri_admissible_silbot 4)

/-- **D8, event-driven scheduler**: `Matter.Exclusive` fails on an admitted run. -/
theorem eventDriven_exclusive_fails :
    ¬ ∀ (P : Silbot.Program) (w : MatterInstance), model_event_driven.admits P w →
      ∀ r : Silbot.Run (Fin w.n), Silbot.Admissible eventDrivenReading P w r →
        ∀ t, Matter.Exclusive (r.state P eventDrivenReading.sensing w.init t).shape :=
  fun h => tri_not_exclusive _
    (h expandProgram triWorld tri_admits_eventDriven triRun tri_admissible_eventDriven 4)

end MobilityMatters.Survey.ScatteringAmoebots.Exclusive
