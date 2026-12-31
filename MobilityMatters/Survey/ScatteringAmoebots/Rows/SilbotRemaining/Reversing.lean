module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Shared.SelfNe
public import MobilityMatters.Survey.ScatteringAmoebots.Shared.LookContracted
public import MobilityMatters.Survey.ScatteringAmoebots.Shared.CellContracted

@[expose] public section

/-!
# Hub task 948, piece: the source's loop

Part of the proof that no oblivious one-hop SILBOT program scatters every admitted start of
three contracted particles (rows `obligation_lb_Navarra2025Scattering_silbot_0` and
`obligation_optimal_time_silbot`, `QuestionOnT model_silbot (fun _ => True) (.exact 3) ...`;
[Navarra2025Scattering] Thm 4, PDF p. 5, any-start reading). The parent file
`Rows/SilbotRemaining.lean` combines the pieces by cases on the program's response to the
isolated view and to the views with one contracted neighbour.

Proof (hub task 2000): with `α = f a` and `f b = α + 3`, the middle particle `M` (frame
orientation) starts at `0`, `R` at `dirVec a`, `L` at `dirVec α + dirVec b`. The period-12 run
`Rev.run`: `M` looks (sees `R` at port `a`, expands toward `p1 = dirVec α`), moves, looks,
moves (forced contraction to `p1`); `R` looks (isolated: stays) and moves; `M` looks (sees `L`
at port `b`, expands toward `p1 + dirVec (α + 3) = 0`), moves, looks, moves (back at `0`); `L`
looks (isolated) and moves. The geometry (`Rev.geo`, all cases by `decide`) keeps `R` away from
`p1` and from `L`, and `L` away from `0`. The state at time `12k` is the start (`Rev.periodic`),
and at every time the support holds two adjacent nodes, so `scatterAt` never holds.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-! ## Helpers: the source's loop as a period-12 run -/

/-- The three particles: `0` is the reversing middle particle `M`, `1` is `R`, `2` is `L`. -/
def Rev.cfg (x : Silbot.Shape) (R L : Matter.Node) : Fin 3 → Silbot.Shape
  | 0 => x
  | 1 => ⟨R, none⟩
  | 2 => ⟨L, none⟩

/-- Updating `Rev.cfg x R L` at particle `0` from shape `x` to shape `y` gives `Rev.cfg y R L`: the shapes of particles `1` and `2`, namely `⟨R, none⟩` and `⟨L, none⟩`, are unchanged. -/
theorem Rev.cfg_upd (x y : Silbot.Shape) (R L : Matter.Node) :
    Function.update (Rev.cfg x R L) 0 y = Rev.cfg y R L := by
  funext i; fin_cases i <;> rfl

/-- The start: three contracted particles at `0`, `R`, `L`. -/
abbrev Rev.world (R L : Matter.Node) : MatterInstance :=
  { (lineInstance 3) with
    n := 3
    init := Rev.cfg ⟨0, none⟩ R L
    sources := ∅
    colour := fun _ => false }

/-- The events in one period: `M` goes `0 → p1`, `R` is activated, `M` comes back, `L` is
activated. -/
def Rev.evAt : ℕ → Silbot.Event (Fin 3)
  | 0 => .look 0 | 1 => .move 0 | 2 => .look 0 | 3 => .move 0
  | 4 => .look 1 | 5 => .move 1 | 6 => .look 0 | 7 => .move 0
  | 8 => .look 0 | 9 => .move 0 | 10 => .look 2 | _ => .move 2

/-- The period-12 run for the source's loop: at time `t` the event is `Rev.evAt (t % 12)`, and every particle is oriented by `Silbot.frame`. One period is `Rev.evAt 0, …, Rev.evAt 11`; the run then repeats. -/
def Rev.run : Silbot.Run (Fin 3) := ⟨fun t => Rev.evAt (t % 12), fun _ => Silbot.frame⟩

/-- For every program `P`, sensing `sig`, initial configuration `init`, time `t` and particle `i`, particle `i` has no pending decision in the state of `Rev.run` at time `t` if and only if the event at `t`, namely `Rev.evAt (t % 12)`, is not `.move i`. In particular a pending decision is present exactly when the current event is the move of `i`. -/
theorem Rev.pending (P : Silbot.Program) (sig : Silbot.Sensing) (init : Fin 3 → Silbot.Shape)
    (t : ℕ) : ∀ i : Fin 3,
      (Rev.run.state P sig init t).pending i = none ↔ Rev.evAt (t % 12) ≠ .move i := by
  induction t with
  | zero => intro i; simp [Silbot.Run.state, Rev.evAt]
  | succ t ih =>
    intro i
    have h12 : t % 12 < 12 := Nat.mod_lt _ (by norm_num)
    have hs : (t+1) % 12 = (t % 12 + 1) % 12 := by omega
    rw [Silbot.Run.state_succ, hs]
    have he : Rev.run.ev t = Rev.evAt (t % 12) := rfl
    rw [he]
    interval_cases h : t % 12 <;> fin_cases i <;>
      simp_all [Rev.evAt, Silbot.State.step] <;>
      (try split) <;> simp_all

/-- The event sequence of `Rev.run` is periodic with period `12`: the event at time `12 * k + j` is the same as the event at time `j`, for every `k` and `j`. -/
theorem Rev.ev_shift (k j : ℕ) : Rev.run.ev (12 * k + j) = Rev.run.ev j := by
  show Rev.evAt _ = Rev.evAt _
  congr 1; omega

/-- For every program `P`, sensing `sig` and initial configuration `init`, `Rev.run` is phased along its state sequence: at each time `t` and for each particle `i`, a `.look i` event occurs only when `i` has no pending decision in the state at `t`, and a `.move i` event occurs only when `i` does have a pending decision there. This follows from `Rev.pending`. -/
theorem Rev.phased (P : Silbot.Program) (sig : Silbot.Sensing) (init : Fin 3 → Silbot.Shape) :
    Silbot.Phased Rev.run (Rev.run.state P sig init) := by
  intro t i
  have hp := Rev.pending P sig init t i
  have he : Rev.run.ev t = Rev.evAt (t % 12) := rfl
  rw [he]
  constructor
  · intro hl; rw [hp, hl]; simp
  · intro hm; rw [Ne, hp, hm]; simp

/-- `Rev.run` is fair: for every particle `i` and every time `t`, there is a later (or present) time at which `i` looks and a later (or present) time at which `i` moves, since each particle is looked at and moved in every period of length `12`. -/
theorem Rev.fair : Silbot.Fair Rev.run := by
  intro i t
  have hev : ∀ j, Rev.run.ev (12 * t + j) = Rev.evAt (j % 12) := fun j => by
    show Rev.evAt _ = _; congr 1; omega
  fin_cases i
  · exact ⟨⟨12*t, by omega, by simpa [Rev.evAt] using hev 0⟩,
      ⟨12*t+1, by omega, by simpa [Rev.evAt] using hev 1⟩⟩
  · exact ⟨⟨12*t+4, by omega, by simpa [Rev.evAt] using hev 4⟩,
      ⟨12*t+5, by omega, by simpa [Rev.evAt] using hev 5⟩⟩
  · exact ⟨⟨12*t+10, by omega, by simpa [Rev.evAt] using hev 10⟩,
      ⟨12*t+11, by omega, by simpa [Rev.evAt] using hev 11⟩⟩

/-- If the state of `Rev.run` at time `12 * k` equals the state at time `0`, then the whole trajectory repeats after `12 * k`: for every offset `j`, the state at time `12 * k + j` equals the state at time `j`. The step from `j` to `j + 1` uses the same event in both trajectories by `Rev.ev_shift`. -/
theorem Rev.shift (P : Silbot.Program) (sig : Silbot.Sensing) (init : Fin 3 → Silbot.Shape)
    (k : ℕ) (h : Rev.run.state P sig init (12 * k) = Rev.run.state P sig init 0) :
    ∀ j, Rev.run.state P sig init (12 * k + j) = Rev.run.state P sig init j
  | 0 => h
  | j+1 => by
    rw [← add_assoc, Silbot.Run.state_succ, Silbot.Run.state_succ, Rev.shift P sig init k h j,
      Rev.ev_shift]

/-- If one period returns the state to its starting value, i.e. the state at time `12` equals the state at time `0`, then every period does: for every `k`, the state at time `12 * k` equals the state at time `0`. The step from `k` to `k + 1` uses `Rev.shift` together with the one-period hypothesis. -/
theorem Rev.periodic (P : Silbot.Program) (sig : Silbot.Sensing) (init : Fin 3 → Silbot.Shape)
    (h : Rev.run.state P sig init 12 = Rev.run.state P sig init 0) :
    ∀ k, Rev.run.state P sig init (12 * k) = Rev.run.state P sig init 0
  | 0 => rfl
  | k+1 => by
    rw [show 12 * (k+1) = 12 * k + 12 by ring, Rev.shift P sig init k (Rev.periodic P sig init h k)]
    exact h

/-- A `.look i` step from a state with no pending decisions leaves the configuration `c` unchanged and records, as the sole pending decision for `i`, the decision obtained by resolving `P` applied to the view `Silbot.look sig c i (o i)` against the shape `c i` and orientation `o i`. -/
theorem Rev.look_step (c : Fin 3 → Silbot.Shape) (P : Silbot.Program) (sig : Silbot.Sensing)
    (o : Fin 3 → Matter.LocalOrientation) (i : Fin 3) :
    (⟨c, fun _ => none⟩ : Silbot.State (Fin 3)).step P sig o (.look i) =
      ⟨c, Function.update (fun _ => none) i
        (some (Silbot.resolve (c i) (o i) (P (Silbot.look sig c i (o i)))))⟩ := by
  simp [Silbot.State.step]

/-- A `.move i` step from a state whose pending decision for `i` is `some d` (and `none` for every other particle) updates the configuration at `i` to `Silbot.moveShape c i d`, leaving all other shapes unchanged, and clears all pending decisions. -/
theorem Rev.move_step (c : Fin 3 → Silbot.Shape) (P : Silbot.Program) (sig : Silbot.Sensing)
    (o : Fin 3 → Matter.LocalOrientation) (i : Fin 3) (d : Silbot.Decision) :
    (⟨c, Function.update (fun _ => none) i (some d)⟩ : Silbot.State (Fin 3)).step P sig o
      (.move i) = ⟨Function.update c i (Silbot.moveShape c i d), fun _ => none⟩ := by
  simp [Silbot.State.step]

/-- The view of a contracted particle in a configuration of contracted particles; a thin
application of the shared `Shared.look_contracted` (hub task 4984). -/
theorem Rev.look_contracted {n : ℕ} (c : Fin n → Silbot.Shape) (hc : ∀ j, (c j).tail = none)
    (i : Fin n) (o : Matter.LocalOrientation) :
    Silbot.look ⟨false,false⟩ c i o =
      ⟨fun d => Silbot.cell ⟨false,false⟩ c ((c i).neighbour o d), fun _ _ => .hidden,
        fun _ => false, fun _ _ => false⟩ :=
  MobilityMatters.Survey.ScatteringAmoebots.Shared.look_contracted c hc i o

/-- A contracted particle's head reads `.contracted`; a thin application of the shared
`Shared.cell_contracted` (hub task 4998). -/
theorem Rev.cell_contracted {n : ℕ} (s : Silbot.Sensing) (c : Fin n → Silbot.Shape) (j : Fin n)
    (x : Matter.Node) (h : (c j).head = x) (ht : (c j).tail = none) : Silbot.cell s c x = .contracted :=
  MobilityMatters.Survey.ScatteringAmoebots.Shared.cell_contracted s c j x h ht

/-- If no particle head in `c` is at node `x`, then the cell reading at `x` under sensing `⟨false, false⟩` is `.empty`. -/
theorem Rev.cell_empty {n : ℕ} (c : Fin n → Silbot.Shape) (x : Matter.Node)
    (h : ∀ j, (c j).head ≠ x) : Silbot.cell ⟨false,false⟩ c x = .empty :=
  (Silbot.empty_readings c x (fun ⟨j, hj⟩ => h j hj) false).1

/-- The head node `(c j).head` of particle `j` belongs to the support of `c`, since `j` itself witnesses that the node is occupied. -/
theorem Rev.head_mem_support {n : ℕ} (c : Fin n → Silbot.Shape) (j : Fin n) :
    (c j).head ∈ Silbot.support c := Or.inl ⟨j, rfl⟩

theorem Rev.tail_mem_support {n : ℕ} (c : Fin n → Silbot.Shape) (j : Fin n) (y : Matter.Node)
    (h : (c j).tail = some y) : y ∈ Silbot.support c := by
  by_cases hy : Silbot.occupiedAt c y
  · exact Or.inl hy
  · exact Or.inr ⟨hy, j, h⟩

/-- The frame view with one contracted neighbour at port `a`. -/
theorem Rev.pair_view (c : Fin 3 → Silbot.Shape) (hc : ∀ j, (c j).tail = none) (i j : Fin 3)
    (a : ZMod 6) (hj : (c j).head = (c i).head + Matter.dirVec a)
    (hother : ∀ e, e ≠ a → ∀ k, (c k).head ≠ (c i).head + Matter.dirVec e) :
    Silbot.look ⟨false,false⟩ c i Silbot.frame = ⟨fun d => if d = a then .contracted else .empty,
      fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ := by
  rw [Rev.look_contracted c hc]
  congr 1
  funext d
  have hg : Silbot.frame.toGlobal d = d := by
    simp [Silbot.frame, Matter.LocalOrientation.toGlobal]
  simp only [Matter.Amp.neighbour, hg]
  split_ifs with hd
  · subst hd
    exact Rev.cell_contracted _ c j _ hj (hc j)
  · exact Rev.cell_empty c _ (hother _ hd)

/-- The view of an isolated contracted particle. -/
theorem Rev.iso_view (c : Fin 3 → Silbot.Shape) (hc : ∀ j, (c j).tail = none) (i : Fin 3)
    (o : Matter.LocalOrientation) (hother : ∀ e k, (c k).head ≠ (c i).head + Matter.dirVec e) :
    Silbot.look ⟨false,false⟩ c i o =
      ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ := by
  rw [Rev.look_contracted c hc]
  congr 1
  funext d
  exact Rev.cell_empty c _ (hother _)

theorem Rev.dirVec_ne_zero : ∀ d : ZMod 6, Matter.dirVec d ≠ 0 := by decide

theorem Rev.dirVec_inj : ∀ d e : ZMod 6, Matter.dirVec d = Matter.dirVec e → d = e := by decide

/-- The positions (checked on all cases): `p1 = dirVec α`, `R = dirVec a`,
`L = p1 + dirVec b`, where `α = f a` and `f b = α + 3`. -/
theorem Rev.geo : ∀ a α b : ZMod 6, (α = a + 2 ∨ α = a + 3 ∨ α = a + 4) →
    (α + 3 = b + 2 ∨ α + 3 = b + 3 ∨ α + 3 = b + 4) →
    Matter.dirVec a ≠ Matter.dirVec α ∧
    Matter.dirVec α + Matter.dirVec b ≠ 0 ∧
    Matter.dirVec a ≠ Matter.dirVec α + Matter.dirVec b ∧
    (∀ e, Matter.dirVec α + Matter.dirVec b ≠ Matter.dirVec e) ∧
    (∀ e, Matter.dirVec α ≠ Matter.dirVec a + Matter.dirVec e) ∧
    (∀ e, Matter.dirVec α + Matter.dirVec b ≠ Matter.dirVec a + Matter.dirVec e) ∧
    (∀ e, Matter.dirVec a ≠ Matter.dirVec α + Matter.dirVec e) ∧
    (∀ e, (0:Matter.Node) ≠ Matter.dirVec α + Matter.dirVec b + Matter.dirVec e) ∧
    (∀ e, Matter.dirVec a ≠ Matter.dirVec α + Matter.dirVec b + Matter.dirVec e) := by
  decide

/-- A node is not its own neighbour; a thin application of the shared
`Shared.node_ne_add_dirVec` (hub task 4967). -/
theorem Rev.self_ne (x : Matter.Node) (e : ZMod 6) : x ≠ x + Matter.dirVec e :=
  MobilityMatters.Survey.ScatteringAmoebots.Shared.node_ne_add_dirVec x e

theorem Rev.adj_support (c : Fin 3 → Silbot.Shape) (x y : Matter.Node)
    (hx : x ∈ Silbot.support c) (hy : y ∈ Silbot.support c) (d : ZMod 6)
    (hxy : y = x + Matter.dirVec d) :
    ∃ x ∈ Silbot.support c, ∃ y ∈ Silbot.support c, Matter.lattice.Adj x y :=
  ⟨x, hx, y, hy, d, hxy⟩

/-- **The source's loop** ([Navarra2025Scattering] Thm 4, PDF p. 5, Figs. 3b-c, 4a-b). -/
theorem reversing_fails (P : Silbot.Program) (f : ZMod 6 → ZMod 6)
    (hiso : P ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ = .stay)
    (hf : ∀ a, P ⟨fun d => if d = a then .contracted else .empty, fun _ _ => .hidden,
      fun _ => false, fun _ _ => false⟩ = .expand (f a))
    (hrev : ∃ a b, f b = f a + 3 ∧ (f a = a + 2 ∨ f a = a + 3 ∨ f a = a + 4) ∧
      (f b = b + 2 ∨ f b = b + 3 ∨ f b = b + 4)) :
    ∃ w : MatterInstance, w.n = 3 ∧ model_silbot.admits P w ∧ ¬ model_silbot.Solves P w := by
  obtain ⟨a, b, hab, ha, hb⟩ := hrev
  have hfa := hf a
  have hfb := hf b
  generalize f a = α at hab ha hfa
  rw [hab] at hb hfb
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := Rev.geo a α b ha hb
  set p1 : Matter.Node := Matter.dirVec α with hp1
  set R : Matter.Node := Matter.dirVec a with hR
  set L : Matter.Node := p1 + Matter.dirVec b with hL
  let c0 := Rev.cfg ⟨0, none⟩ R L
  let cE := Rev.cfg ⟨0, some p1⟩ R L
  let c1 := Rev.cfg ⟨p1, none⟩ R L
  let cE' := Rev.cfg ⟨p1, some 0⟩ R L
  have hc0 : ∀ j, (c0 j).tail = none := fun j => by fin_cases j <;> rfl
  have hc1 : ∀ j, (c1 j).tail = none := fun j => by fin_cases j <;> rfl
  have hvalid : Silbot.Valid (Rev.world R L).init := by
    refine ⟨fun i => by fin_cases i <;> trivial, fun i j hij => ⟨?_, ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      all_goals simp only [Rev.cfg]
      all_goals first
        | exact fun h => Rev.dirVec_ne_zero a h.symm
        | exact fun h => g2 h.symm
        | exact fun h => Rev.dirVec_ne_zero a h
        | exact fun h => g3 h
        | exact g2
        | exact fun h => g3 h.symm
    · intro x y hu
      fin_cases i <;> simp [Silbot.Uses, Rev.cfg] at hu
  have hadm : model_silbot.admits P (Rev.world R L) :=
    ⟨show 0 < 3 by norm_num, trivial, hvalid, hc0⟩
  refine ⟨Rev.world R L, rfl, hadm, ?_⟩
  rintro ⟨-, hs⟩
  have hra : Silbot.Admissible Silbot.scatteringReading P (Rev.world R L) Rev.run :=
    ⟨trivial, Rev.phased P _ _, Rev.fair⟩
  obtain ⟨T, ⟨hT1, -⟩, -⟩ := hs Rev.run hra
  let s := Rev.run.state P ⟨false,false⟩ c0
  have hsig : Silbot.scatteringReading.sensing = ⟨false,false⟩ := rfl
  have ho : Rev.run.orient = fun _ => Silbot.frame := rfl
  have hst : ∀ t, s (t+1) = (s t).step P ⟨false,false⟩ (fun _ => Silbot.frame) (Rev.evAt (t % 12)) :=
    fun t => rfl
  -- the views
  have v1 : Silbot.look ⟨false,false⟩ c0 0 Silbot.frame = ⟨fun d => if d = a then .contracted else .empty,
      fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ := by
    refine Rev.pair_view c0 hc0 0 1 a (by simp [c0, Rev.cfg, R]) ?_
    intro e he k
    fin_cases k <;> simp only [c0, Rev.cfg, zero_add]
    · exact fun h => Rev.dirVec_ne_zero e h.symm
    · exact fun h => he (Rev.dirVec_inj _ _ h).symm
    · exact g4 e
  have v2 : Silbot.look ⟨false,false⟩ c1 1 Silbot.frame =
      ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ := by
    refine Rev.iso_view c1 hc1 1 _ ?_
    intro e k
    fin_cases k <;> simp only [c1, Rev.cfg]
    · exact g5 e
    · exact Rev.self_ne _ e
    · exact g6 e
  have v3 : Silbot.look ⟨false,false⟩ c1 0 Silbot.frame = ⟨fun d => if d = b then .contracted else .empty,
      fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ := by
    refine Rev.pair_view c1 hc1 0 2 b rfl ?_
    intro e he k
    fin_cases k <;> simp only [c1, Rev.cfg]
    · exact Rev.self_ne _ e
    · exact g7 e
    · intro h; exact he (Rev.dirVec_inj _ _ (add_left_cancel h)).symm
  have v4 : Silbot.look ⟨false,false⟩ c0 2 Silbot.frame =
      ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ := by
    refine Rev.iso_view c0 hc0 2 _ ?_
    intro e k
    fin_cases k <;> simp only [c0, Rev.cfg]
    · exact g8 e
    · exact g9 e
    · exact Rev.self_ne _ e
  have hg : ∀ d, Silbot.frame.toGlobal d = d := fun d => by
    simp [Silbot.frame, Matter.LocalOrientation.toGlobal]
  -- the states of one period
  have s1 : s 1 = ⟨c0, Function.update (fun _ => none) 0 (some (.toward p1))⟩ := by
    rw [hst 0]
    simp only [Nat.zero_mod, Rev.evAt]
    rw [show s 0 = ⟨c0, fun _ => none⟩ from rfl, Rev.look_step, v1, hfa]
    simp [Silbot.resolve, Matter.Amp.neighbour, hg, c0, Rev.cfg, p1]
  have s2 : s 2 = ⟨cE, fun _ => none⟩ := by
    rw [hst 1, s1]
    simp only [Rev.evAt, Nat.one_mod]
    rw [Rev.move_step]
    congr 1
    rw [Silbot.expand_on_free_edge c0 0 p1 (hc0 0) ⟨α, by simp [c0, Rev.cfg, p1]⟩ ?_]
    · exact Rev.cfg_upd _ _ R L
    · rintro ⟨j, hj⟩
      fin_cases j <;> simp [Silbot.Uses, c0, Rev.cfg] at hj
  have s4 : s 4 = ⟨c1, fun _ => none⟩ := by
    rw [hst 3, hst 2, s2]
    simp only [Rev.evAt]
    rw [Rev.look_step, Rev.move_step]
    congr 1
    rw [Silbot.contract_forced cE 0 p1 _ rfl ?_]
    · exact Rev.cfg_upd _ _ R L
    · rintro ⟨j, hj⟩
      fin_cases j <;> simp only [cE, Rev.cfg] at hj
      · exact Rev.dirVec_ne_zero α hj.symm
      · exact g1 hj
      · exact Rev.self_ne _ b hj.symm
  have s6 : s 6 = ⟨c1, fun _ => none⟩ := by
    rw [hst 5, hst 4, s4]
    simp only [Rev.evAt]
    rw [Rev.look_step, v2, hiso, Rev.move_step]
    congr 1
    simp [Silbot.resolve, Silbot.moveShape, c1, Rev.cfg]
  have s8 : s 8 = ⟨cE', fun _ => none⟩ := by
    have ht : p1 + Matter.dirVec (α + 3) = 0 := by
      rw [Matter.dirVec_add_three, hp1, add_neg_cancel]
    rw [hst 7, hst 6, s6]
    simp only [Rev.evAt]
    rw [Rev.look_step, v3, hfb, Rev.move_step]
    congr 1
    have hr : Silbot.resolve (c1 0) Silbot.frame (.expand (α + 3)) = .toward 0 := by
      simp only [Silbot.resolve, Matter.Amp.neighbour, hg]
      exact congrArg _ ht
    rw [hr, Silbot.expand_on_free_edge c1 0 0 (hc1 0) ⟨α + 3, ht.symm⟩ ?_]
    · exact Rev.cfg_upd _ _ R L
    · rintro ⟨j, hj⟩
      fin_cases j <;> simp [Silbot.Uses, c1, Rev.cfg] at hj
  have s10 : s 10 = ⟨c0, fun _ => none⟩ := by
    rw [hst 9, hst 8, s8]
    simp only [Rev.evAt]
    rw [Rev.look_step, Rev.move_step]
    congr 1
    rw [Silbot.contract_forced cE' 0 0 _ rfl ?_]
    · exact Rev.cfg_upd _ _ R L
    · rintro ⟨j, hj⟩
      fin_cases j <;> simp only [cE', Rev.cfg] at hj
      · exact Rev.dirVec_ne_zero α hj
      · exact Rev.dirVec_ne_zero a hj
      · exact g2 hj
  have s12 : s 12 = ⟨c0, fun _ => none⟩ := by
    rw [hst 11, hst 10, s10]
    simp only [Rev.evAt]
    rw [Rev.look_step, v4, hiso, Rev.move_step]
    congr 1
    simp [Silbot.resolve, Silbot.moveShape, c0, Rev.cfg]
  have hper := Rev.periodic P ⟨false,false⟩ c0 s12
  -- at every time the support holds two adjacent nodes
  have bad : ∀ j, j < 12 → ∃ x ∈ Silbot.support (s j).shape, ∃ y ∈ Silbot.support (s j).shape,
      Matter.lattice.Adj x y := by
    have A0 : ∃ x ∈ Silbot.support c0, ∃ y ∈ Silbot.support c0, Matter.lattice.Adj x y :=
      Rev.adj_support c0 0 R (Rev.head_mem_support c0 0) (Rev.head_mem_support c0 1) a
        (by simp [R])
    have AE : ∃ x ∈ Silbot.support cE, ∃ y ∈ Silbot.support cE, Matter.lattice.Adj x y :=
      Rev.adj_support cE 0 p1 (Rev.head_mem_support cE 0) (Rev.tail_mem_support cE 0 p1 rfl) α
        (by simp [p1])
    have A1 : ∃ x ∈ Silbot.support c1, ∃ y ∈ Silbot.support c1, Matter.lattice.Adj x y :=
      Rev.adj_support c1 p1 L (Rev.head_mem_support c1 0) (Rev.head_mem_support c1 2) b rfl
    have AE' : ∃ x ∈ Silbot.support cE', ∃ y ∈ Silbot.support cE', Matter.lattice.Adj x y :=
      Rev.adj_support cE' p1 0 (Rev.head_mem_support cE' 0) (Rev.tail_mem_support cE' 0 0 rfl)
        (α + 3) (by rw [Matter.dirVec_add_three, hp1, add_neg_cancel])
    have L1 : (s 1).shape = c0 := by rw [s1]
    have L3 : (s 3).shape = cE := by
      rw [hst 2, s2]; simp only [Rev.evAt]; rw [Rev.look_step]
    have L5 : (s 5).shape = c1 := by
      rw [hst 4, s4]; simp only [Rev.evAt]; rw [Rev.look_step]
    have L7 : (s 7).shape = c1 := by
      rw [hst 6, s6]; simp only [Rev.evAt]; rw [Rev.look_step]
    have L9 : (s 9).shape = cE' := by
      rw [hst 8, s8]; simp only [Rev.evAt]; rw [Rev.look_step]
    have L11 : (s 11).shape = c0 := by
      rw [hst 10, s10]; simp only [Rev.evAt]; rw [Rev.look_step]
    intro j hj
    interval_cases j
    · exact A0
    · rw [L1]; exact A0
    · rw [s2]; exact AE
    · rw [L3]; exact AE
    · rw [s4]; exact A1
    · rw [L5]; exact A1
    · rw [s6]; exact A1
    · rw [L7]; exact A1
    · rw [s8]; exact AE'
    · rw [L9]; exact AE'
    · rw [s10]; exact A0
    · rw [L11]; exact A0
  have hT : s T = s (T % 12) := by
    conv_lhs => rw [← Nat.div_add_mod T 12]
    exact Rev.shift P ⟨false,false⟩ c0 (T / 12) (hper (T / 12)) (T % 12)
  obtain ⟨x, hx, y, hy, hxy⟩ := bad (T % 12) (Nat.mod_lt _ (by norm_num))
  rw [← hT] at hx hy
  exact hT1 x hx y hy hxy

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining
