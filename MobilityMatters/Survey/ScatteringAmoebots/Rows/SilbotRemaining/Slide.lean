module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Shared.SelfNe
public import MobilityMatters.Survey.ScatteringAmoebots.Shared.LookContracted
public import MobilityMatters.Survey.ScatteringAmoebots.Shared.CellContracted

@[expose] public section

/-!
# Hub task 948, piece: sliding responses

Part of the proof that no oblivious one-hop SILBOT program scatters every admitted start of
three contracted particles (rows `obligation_lb_Navarra2025Scattering_silbot_0` and
`obligation_optimal_time_silbot`, `QuestionOnT model_silbot (fun _ => True) (.exact 3) ...`;
[Navarra2025Scattering] Thm 4, PDF p. 5, any-start reading). The parent file
`Rows/SilbotRemaining.lean` combines the pieces by cases on the program's response to the
isolated view and to the views with one contracted neighbour.

Proof (hub task 2002): let `f a = a + 1` (resp. `a + 5`). Particle `A` (index 0) starts at
`(0,0)`, `B` (index 1) at `(1,-1)`, `C` (index 2) at `(-2,0)`. `A` is oriented so that it sees
`B` (global direction 5) at its local port `a`, and its response `f a` points East (global 0);
`B` has the opposite chirality, so that, once `A` has slid to the node East of it, `B` sees `A`
(global direction 1) at its local port `a` and its response also points East. The period-10 run
`Slide.run`: `A` looks, expands East, looks, contracts (forced) East; `B` does the same; `C`
(isolated, `x ≤ -2` while `A` and `B` stay at `x ≥ 0`) looks and stays. After one period the pair
is translated by `(1,0)` (`Slide.c0 z` at time `10 z`), and at every time the heads of `A` and
`B` are adjacent, so `scatterAt` never holds.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-! ## Helpers: a sliding pair translated East, period 10 -/

/-- The node of the far particle `C`. -/
def Slide.far : Matter.Node := (-2, 0)

/-- The three particles: `0` is `A`, `1` is `B`, `2` is the far particle `C`. -/
def Slide.cfg (x y : Silbot.Shape) : Fin 3 → Silbot.Shape
  | 0 => x
  | 1 => y
  | 2 => ⟨Slide.far, none⟩

/-- Updating `Slide.cfg x y` at index `0` (particle `A`) to `w` gives `Slide.cfg w y`: the shape at `0` is replaced by `w`, while the shape at `1` remains `y` and the far particle at `2` is unchanged. -/
theorem Slide.cfg_upd0 (x y w : Silbot.Shape) :
    Function.update (Slide.cfg x y) 0 w = Slide.cfg w y := by
  funext i; fin_cases i <;> rfl

/-- Updating `Slide.cfg x y` at index `1` (particle `B`) to `w` gives `Slide.cfg x w`: the shape at `1` is replaced by `w`, while the shape at `0` remains `x` and the far particle at `2` is unchanged. -/
theorem Slide.cfg_upd1 (x y w : Silbot.Shape) :
    Function.update (Slide.cfg x y) 1 w = Slide.cfg x w := by
  funext i; fin_cases i <;> rfl

/-- The configurations of one period, for the pair at `x = z`. -/
def Slide.c0 (z : ℤ) : Fin 3 → Silbot.Shape := Slide.cfg ⟨(z, 0), none⟩ ⟨(z + 1, -1), none⟩
/-- The configuration after `A` has expanded east from `(z, 0)` toward `(z + 1, 0)`: `A` (index `0`) has head `(z, 0)` and tail `some (z + 1, 0)`, `B` (index `1`) is contracted at `(z + 1, -1)`, and `C` (index `2`) is the far particle `Slide.far`. -/
def Slide.cE (z : ℤ) : Fin 3 → Silbot.Shape :=
  Slide.cfg ⟨(z, 0), some (z + 1, 0)⟩ ⟨(z + 1, -1), none⟩
/-- The configuration after `A` has slid east and contracted: `A` (index `0`) is contracted at `(z + 1, 0)`, `B` (index `1`) is contracted at `(z + 1, -1)`, and `C` (index `2`) is the far particle `Slide.far`. -/
def Slide.c1 (z : ℤ) : Fin 3 → Silbot.Shape := Slide.cfg ⟨(z + 1, 0), none⟩ ⟨(z + 1, -1), none⟩
/-- The configuration after `B` has expanded east from `(z + 1, -1)` toward `(z + 1 + 1, -1)`: `A` (index `0`) is contracted at `(z + 1, 0)`, `B` (index `1`) has head `(z + 1, -1)` and tail `some (z + 1 + 1, -1)`, and `C` (index `2`) is the far particle `Slide.far`. -/
def Slide.cF (z : ℤ) : Fin 3 → Silbot.Shape :=
  Slide.cfg ⟨(z + 1, 0), none⟩ ⟨(z + 1, -1), some (z + 1 + 1, -1)⟩

/-- The start: three contracted particles at `(0,0)`, `(1,-1)`, `(-2,0)`. -/
abbrev Slide.world : MatterInstance :=
  { (lineInstance 3) with
    n := 3
    init := Slide.c0 0
    sources := ∅
    colour := fun _ => false }

/-- The local orientations for the run: particle `0` (`A`) uses `oA`, particle `1` (`B`) uses `oB`, and the far particle `2` (`C`) uses `Silbot.frame`. -/
def Slide.ori (oA oB : Matter.LocalOrientation) : Fin 3 → Matter.LocalOrientation
  | 0 => oA
  | 1 => oB
  | 2 => Silbot.frame

/-- The events in one period: `A` slides, `B` slides, `C` is activated. -/
def Slide.evAt : ℕ → Silbot.Event (Fin 3)
  | 0 => .look 0 | 1 => .move 0 | 2 => .look 0 | 3 => .move 0
  | 4 => .look 1 | 5 => .move 1 | 6 => .look 1 | 7 => .move 1
  | 8 => .look 2 | _ => .move 2

/-- The period-`10` run with orientations `oA` for `A` and `oB` for `B`: at time `t` its event is `Slide.evAt (t % 10)` and its orientations are `Slide.ori oA oB`. -/
def Slide.run (oA oB : Matter.LocalOrientation) : Silbot.Run (Fin 3) :=
  ⟨fun t => Slide.evAt (t % 10), Slide.ori oA oB⟩

/-- For every particle `i`, in the state of `Slide.run oA oB` under program `P`, sensing `sig` and initial configuration `init` at time `t`, the pending decision for `i` is `none` exactly when the event at that time, `Slide.evAt (t % 10)`, is not `.move i`. -/
theorem Slide.pending (oA oB : Matter.LocalOrientation) (P : Silbot.Program)
    (sig : Silbot.Sensing) (init : Fin 3 → Silbot.Shape) (t : ℕ) : ∀ i : Fin 3,
      ((Slide.run oA oB).state P sig init t).pending i = none ↔
        Slide.evAt (t % 10) ≠ .move i := by
  induction t with
  | zero => intro i; simp [Silbot.Run.state, Slide.evAt]
  | succ t ih =>
    intro i
    have h10 : t % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have hs : (t+1) % 10 = (t % 10 + 1) % 10 := by omega
    rw [Silbot.Run.state_succ, hs]
    have he : (Slide.run oA oB).ev t = Slide.evAt (t % 10) := rfl
    rw [he]
    interval_cases h : t % 10 <;> fin_cases i <;>
      simp_all [Slide.evAt, Silbot.State.step] <;>
      (try split) <;> simp_all

/-- `Slide.run oA oB` is phased with respect to the state sequence obtained from program `P`, sensing `sig` and initial configuration `init`: at every time `t`, a `.look i` event happens only when particle `i` has no pending decision (`pending i = none`), and a `.move i` event only when it has one (`pending i ≠ none`). -/
theorem Slide.phased (oA oB : Matter.LocalOrientation) (P : Silbot.Program)
    (sig : Silbot.Sensing) (init : Fin 3 → Silbot.Shape) :
    Silbot.Phased (Slide.run oA oB) ((Slide.run oA oB).state P sig init) := by
  intro t i
  have hp := Slide.pending oA oB P sig init t i
  have he : (Slide.run oA oB).ev t = Slide.evAt (t % 10) := rfl
  rw [he]
  constructor
  · intro hl; rw [hp, hl]; simp
  · intro hm; rw [Ne, hp, hm]; simp

/-- `Slide.run oA oB` is fair: every particle `i : Fin 3` is given both a `.look` and a `.move` event infinitely often: for every time `t` some time `u ≥ t` has `ev u = .look i` and some time `u ≥ t` has `ev u = .move i`. -/
theorem Slide.fair (oA oB : Matter.LocalOrientation) : Silbot.Fair (Slide.run oA oB) := by
  intro i t
  have hev : ∀ j, (Slide.run oA oB).ev (10 * t + j) = Slide.evAt (j % 10) := fun j => by
    show Slide.evAt _ = _; congr 1; omega
  fin_cases i
  · exact ⟨⟨10*t, by omega, by simpa [Slide.evAt] using hev 0⟩,
      ⟨10*t+1, by omega, by simpa [Slide.evAt] using hev 1⟩⟩
  · exact ⟨⟨10*t+4, by omega, by simpa [Slide.evAt] using hev 4⟩,
      ⟨10*t+5, by omega, by simpa [Slide.evAt] using hev 5⟩⟩
  · exact ⟨⟨10*t+8, by omega, by simpa [Slide.evAt] using hev 8⟩,
      ⟨10*t+9, by omega, by simpa [Slide.evAt] using hev 9⟩⟩

/-- A `.look i` step from a state with shape `c` and no pending decisions leaves the shape `c` unchanged and records, as the pending decision for `i`, the resolution of `P (Silbot.look sig c i (o i))` against `c i` and `o i` via `Silbot.resolve`. -/
theorem Slide.look_step (c : Fin 3 → Silbot.Shape) (P : Silbot.Program) (sig : Silbot.Sensing)
    (o : Fin 3 → Matter.LocalOrientation) (i : Fin 3) :
    (⟨c, fun _ => none⟩ : Silbot.State (Fin 3)).step P sig o (.look i) =
      ⟨c, Function.update (fun _ => none) i
        (some (Silbot.resolve (c i) (o i) (P (Silbot.look sig c i (o i)))))⟩ := by
  simp [Silbot.State.step]

/-- A `.move i` step from a state with shape `c` and pending decision `some d` for `i` (and `none` elsewhere) replaces the shape at `i` by `Silbot.moveShape c i d` and clears all pending decisions. -/
theorem Slide.move_step (c : Fin 3 → Silbot.Shape) (P : Silbot.Program) (sig : Silbot.Sensing)
    (o : Fin 3 → Matter.LocalOrientation) (i : Fin 3) (d : Silbot.Decision) :
    (⟨c, Function.update (fun _ => none) i (some d)⟩ : Silbot.State (Fin 3)).step P sig o
      (.move i) = ⟨Function.update c i (Silbot.moveShape c i d), fun _ => none⟩ := by
  simp [Silbot.State.step]

/-- The view of a contracted particle in a configuration of contracted particles; a thin
application of the shared `Shared.look_contracted` (hub task 4984). -/
theorem Slide.look_contracted {n : ℕ} (c : Fin n → Silbot.Shape) (hc : ∀ j, (c j).tail = none)
    (i : Fin n) (o : Matter.LocalOrientation) :
    Silbot.look ⟨false,false⟩ c i o =
      ⟨fun d => Silbot.cell ⟨false,false⟩ c ((c i).neighbour o d), fun _ _ => .hidden,
        fun _ => false, fun _ _ => false⟩ :=
  MobilityMatters.Survey.ScatteringAmoebots.Shared.look_contracted c hc i o

/-- A contracted particle's head reads `.contracted`; a thin application of the shared
`Shared.cell_contracted` (hub task 4998). -/
theorem Slide.cell_contracted {n : ℕ} (s : Silbot.Sensing) (c : Fin n → Silbot.Shape)
    (j : Fin n) (x : Matter.Node) (h : (c j).head = x) (ht : (c j).tail = none) : Silbot.cell s c x = .contracted :=
  MobilityMatters.Survey.ScatteringAmoebots.Shared.cell_contracted s c j x h ht

theorem Slide.cell_empty {n : ℕ} (c : Fin n → Silbot.Shape) (x : Matter.Node)
    (h : ∀ j, (c j).head ≠ x) : Silbot.cell ⟨false,false⟩ c x = .empty :=
  (Silbot.empty_readings c x (fun ⟨j, hj⟩ => h j hj) false).1

/-- The view with one contracted neighbour at local port `a`, in any orientation. -/
theorem Slide.pair_view (c : Fin 3 → Silbot.Shape) (hc : ∀ j, (c j).tail = none) (i j : Fin 3)
    (o : Matter.LocalOrientation) (a : ZMod 6)
    (hj : (c j).head = (c i).head + Matter.dirVec (o.toGlobal a))
    (hother : ∀ e, e ≠ a → ∀ k, (c k).head ≠ (c i).head + Matter.dirVec (o.toGlobal e)) :
    Silbot.look ⟨false,false⟩ c i o = ⟨fun d => if d = a then .contracted else .empty,
      fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ := by
  rw [Slide.look_contracted c hc]
  congr 1
  funext d
  simp only [Matter.Amp.neighbour]
  split_ifs with hd
  · subst hd
    exact Slide.cell_contracted _ c j _ hj (hc j)
  · exact Slide.cell_empty c _ (hother _ hd)

/-- The view of an isolated contracted particle. -/
theorem Slide.iso_view (c : Fin 3 → Silbot.Shape) (hc : ∀ j, (c j).tail = none) (i : Fin 3)
    (o : Matter.LocalOrientation) (hother : ∀ e k, (c k).head ≠ (c i).head + Matter.dirVec e) :
    Silbot.look ⟨false,false⟩ c i o =
      ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ := by
  rw [Slide.look_contracted c hc]
  congr 1
  funext d
  exact Slide.cell_empty c _ (hother _)

theorem Slide.dirVec_ne_zero : ∀ d : ZMod 6, Matter.dirVec d ≠ 0 := by decide

theorem Slide.dirVec_inj : ∀ d e : ZMod 6, Matter.dirVec d = Matter.dirVec e → d = e := by
  decide

theorem Slide.dir_fst : ∀ e : ZMod 6, -1 ≤ (Matter.dirVec e).1 ∧ (Matter.dirVec e).1 ≤ 1 := by
  decide

theorem Slide.dir0 : Matter.dirVec 0 = (1, 0) := rfl
theorem Slide.dir1 : Matter.dirVec 1 = (0, 1) := rfl
theorem Slide.dir5 : Matter.dirVec 5 = (1, -1) := rfl

theorem Slide.toGlobal_inj (o : Matter.LocalOrientation) {d e : ZMod 6}
    (h : o.toGlobal d = o.toGlobal e) : d = e := by
  unfold Matter.LocalOrientation.toGlobal at h
  split_ifs at h
  · exact sub_right_injective h
  · exact add_left_cancel h

theorem Slide.tg_pos (r d : ZMod 6) : Matter.LocalOrientation.toGlobal ⟨r, false⟩ d = r + d := by
  simp [Matter.LocalOrientation.toGlobal]

theorem Slide.tg_neg (r d : ZMod 6) : Matter.LocalOrientation.toGlobal ⟨r, true⟩ d = r - d := by
  simp [Matter.LocalOrientation.toGlobal]

theorem Slide.zm : ∀ a : ZMod 6, 5 - a + a = 5 ∧ 5 - a + (a + 1) = 0 ∧ a + 1 - a = 1 ∧
    a + 1 - (a + 1) = 0 ∧ 5 + a - a = 5 ∧ 5 + a - (a + 5) = 0 ∧ 1 - a + a = 1 ∧
    1 - a + (a + 5) = 0 := by
  decide

/-- A node is not its own neighbour; a thin application of the shared
`Shared.node_ne_add_dirVec` (hub task 4967). -/
theorem Slide.self_ne (x : Matter.Node) (e : ZMod 6) : x ≠ x + Matter.dirVec e :=
  MobilityMatters.Survey.ScatteringAmoebots.Shared.node_ne_add_dirVec x e

/-- Only the port `a` of `o` leads from `x` to `y`. -/
theorem Slide.port_unique (o : Matter.LocalOrientation) (x y : Matter.Node) (a e : ZMod 6)
    (he : e ≠ a) (hy : y = x + Matter.dirVec (o.toGlobal a)) :
    y ≠ x + Matter.dirVec (o.toGlobal e) := by
  rw [hy]
  intro h
  exact he (Slide.toGlobal_inj o (Slide.dirVec_inj _ _ (add_left_cancel h))).symm

/-- Nodes two columns apart are not neighbours. -/
theorem Slide.far_ne (p q : Matter.Node) (e : ZMod 6) (h : p.1 + 2 ≤ q.1) :
    q ≠ p + Matter.dirVec e ∧ p ≠ q + Matter.dirVec e := by
  have := Slide.dir_fst e
  constructor
  · intro hh
    have h1 := congrArg Prod.fst hh
    simp only [Prod.fst_add] at h1
    omega
  · intro hh
    have h1 := congrArg Prod.fst hh
    simp only [Prod.fst_add] at h1
    omega

theorem Slide.head_mem_support {n : ℕ} (c : Fin n → Silbot.Shape) (j : Fin n) :
    (c j).head ∈ Silbot.support c := Or.inl ⟨j, rfl⟩

/-- The support holds two adjacent nodes. -/
def Slide.Bad (c : Fin 3 → Silbot.Shape) : Prop :=
  ∃ x ∈ Silbot.support c, ∃ y ∈ Silbot.support c, Matter.lattice.Adj x y

theorem Slide.bad_of (c : Fin 3 → Silbot.Shape) (d : ZMod 6)
    (h : (c 1).head = (c 0).head + Matter.dirVec d) : Slide.Bad c :=
  ⟨_, Slide.head_mem_support c 0, _, Slide.head_mem_support c 1, d, h⟩

theorem Slide.bad_of' (c : Fin 3 → Silbot.Shape) (d : ZMod 6)
    (h : (c 0).head = (c 1).head + Matter.dirVec d) : Slide.Bad c :=
  ⟨_, Slide.head_mem_support c 1, _, Slide.head_mem_support c 0, d, h⟩

/-- The sliding pair, for any orientations meeting the port conditions. -/
theorem Slide.main (P : Silbot.Program) (a α : ZMod 6) (oA oB : Matter.LocalOrientation)
    (hiso : P ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ = .stay)
    (hfa : P ⟨fun d => if d = a then .contracted else .empty, fun _ _ => .hidden,
      fun _ => false, fun _ _ => false⟩ = .expand α)
    (hA5 : oA.toGlobal a = 5) (hA0 : oA.toGlobal α = 0)
    (hB1 : oB.toGlobal a = 1) (hB0 : oB.toGlobal α = 0) :
    ∃ w : MatterInstance, w.n = 3 ∧ model_silbot.admits P w ∧ ¬ model_silbot.Solves P w := by
  have hc0 : ∀ z j, (Slide.c0 z j).tail = none := fun z j => by fin_cases j <;> rfl
  have hc1 : ∀ z j, (Slide.c1 z j).tail = none := fun z j => by fin_cases j <;> rfl
  have hvalid : Silbot.Valid (Slide.c0 0) := by
    refine ⟨fun i => by fin_cases i <;> trivial, fun i j hij => ⟨?_, ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simp [Slide.c0, Slide.cfg, Slide.far, Prod.ext_iff]
    · intro x y hu
      fin_cases i <;> simp [Silbot.Uses, Slide.c0, Slide.cfg] at hu
  refine ⟨Slide.world, rfl, ⟨show 0 < 3 by norm_num, trivial, hvalid, hc0 0⟩, ?_⟩
  rintro ⟨-, hs⟩
  have hra : Silbot.Admissible Silbot.scatteringReading P Slide.world (Slide.run oA oB) :=
    ⟨trivial, Slide.phased oA oB P _ _, Slide.fair oA oB⟩
  obtain ⟨T, ⟨hT1, -⟩, -⟩ := hs (Slide.run oA oB) hra
  let s := (Slide.run oA oB).state P ⟨false,false⟩ (Slide.c0 0)
  have hst : ∀ t, s (t+1) =
      (s t).step P ⟨false,false⟩ (Slide.ori oA oB) (Slide.evAt (t % 10)) := fun t => rfl
  -- the positions
  have A1eq : ∀ z : ℤ, ((z + 1, 0) : Matter.Node) = (z, 0) + Matter.dirVec (oA.toGlobal α) :=
    fun z => by rw [hA0, Slide.dir0]; simp
  have B1eq : ∀ z : ℤ,
      ((z + 1 + 1, -1) : Matter.Node) = (z + 1, -1) + Matter.dirVec (oB.toGlobal α) :=
    fun z => by rw [hB0, Slide.dir0]; simp
  have Aport : ∀ z : ℤ, ((z + 1, -1) : Matter.Node) = (z, 0) + Matter.dirVec (oA.toGlobal a) :=
    fun z => by rw [hA5, Slide.dir5]; simp
  have Bport : ∀ z : ℤ,
      ((z + 1, 0) : Matter.Node) = (z + 1, -1) + Matter.dirVec (oB.toGlobal a) :=
    fun z => by rw [hB1, Slide.dir1]; simp
  have round : ∀ (z : ℤ) (t : ℕ), 0 ≤ z → t % 10 = 0 → s t = ⟨Slide.c0 z, fun _ => none⟩ →
      (∀ j, j < 10 → Slide.Bad (s (t+j)).shape) ∧
        s (t+10) = ⟨Slide.c0 (z+1), fun _ => none⟩ := by
    intro z t hz ht h0
    have E : ∀ j, j < 10 → s (t + j + 1) =
        (s (t+j)).step P ⟨false,false⟩ (Slide.ori oA oB) (Slide.evAt j) :=
      fun j hj => by have := hst (t+j); rwa [show (t+j) % 10 = j by omega] at this
    have e0 : s (t+1) = (s t).step P ⟨false,false⟩ (Slide.ori oA oB) (.look 0) :=
      E 0 (by norm_num)
    have e1 : s (t+2) = (s (t+1)).step P ⟨false,false⟩ (Slide.ori oA oB) (.move 0) :=
      E 1 (by norm_num)
    have e2 : s (t+3) = (s (t+2)).step P ⟨false,false⟩ (Slide.ori oA oB) (.look 0) :=
      E 2 (by norm_num)
    have e3 : s (t+4) = (s (t+3)).step P ⟨false,false⟩ (Slide.ori oA oB) (.move 0) :=
      E 3 (by norm_num)
    have e4 : s (t+5) = (s (t+4)).step P ⟨false,false⟩ (Slide.ori oA oB) (.look 1) :=
      E 4 (by norm_num)
    have e5 : s (t+6) = (s (t+5)).step P ⟨false,false⟩ (Slide.ori oA oB) (.move 1) :=
      E 5 (by norm_num)
    have e6 : s (t+7) = (s (t+6)).step P ⟨false,false⟩ (Slide.ori oA oB) (.look 1) :=
      E 6 (by norm_num)
    have e7 : s (t+8) = (s (t+7)).step P ⟨false,false⟩ (Slide.ori oA oB) (.move 1) :=
      E 7 (by norm_num)
    have e8 : s (t+9) = (s (t+8)).step P ⟨false,false⟩ (Slide.ori oA oB) (.look 2) :=
      E 8 (by norm_num)
    have e9 : s (t+10) = (s (t+9)).step P ⟨false,false⟩ (Slide.ori oA oB) (.move 2) :=
      E 9 (by norm_num)
    -- the views
    have vA : Silbot.look ⟨false,false⟩ (Slide.c0 z) 0 (Slide.ori oA oB 0) =
        ⟨fun d => if d = a then .contracted else .empty, fun _ _ => .hidden,
          fun _ => false, fun _ _ => false⟩ := by
      refine Slide.pair_view (Slide.c0 z) (hc0 z) 0 1 oA a (Aport z) ?_
      intro e he k
      fin_cases k <;> simp only [Slide.c0, Slide.cfg]
      · exact Slide.self_ne _ _
      · exact Slide.port_unique oA _ _ a e he (Aport z)
      · exact (Slide.far_ne _ _ _ (by simp [Slide.far]; omega)).2
    have vB : Silbot.look ⟨false,false⟩ (Slide.c1 z) 1 (Slide.ori oA oB 1) =
        ⟨fun d => if d = a then .contracted else .empty, fun _ _ => .hidden,
          fun _ => false, fun _ _ => false⟩ := by
      refine Slide.pair_view (Slide.c1 z) (hc1 z) 1 0 oB a (Bport z) ?_
      intro e he k
      fin_cases k <;> simp only [Slide.c1, Slide.cfg]
      · exact Slide.port_unique oB _ _ a e he (Bport z)
      · exact Slide.self_ne _ _
      · exact (Slide.far_ne _ _ _ (by simp [Slide.far]; omega)).2
    have vC : Silbot.look ⟨false,false⟩ (Slide.c0 (z+1)) 2 (Slide.ori oA oB 2) =
        ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ := by
      refine Slide.iso_view (Slide.c0 (z+1)) (hc0 (z+1)) 2 _ ?_
      intro e k
      fin_cases k <;> simp only [Slide.c0, Slide.cfg]
      · exact (Slide.far_ne _ _ _ (by simp [Slide.far]; omega)).1
      · exact (Slide.far_ne _ _ _ (by simp [Slide.far]; omega)).1
      · exact Slide.self_ne _ _
    -- the states of one period
    have st1 : s (t+1) = ⟨Slide.c0 z, Function.update (fun _ => none) 0
        (some (.toward ((z + 1, 0) : Matter.Node)))⟩ := by
      rw [e0, h0, Slide.look_step, vA, hfa, A1eq z]
      rfl
    have st2 : s (t+2) = ⟨Slide.cE z, fun _ => none⟩ := by
      rw [e1, st1, Slide.move_step]
      congr 1
      rw [Silbot.expand_on_free_edge (Slide.c0 z) 0 ((z + 1, 0) : Matter.Node) (hc0 z 0)
        ⟨_, A1eq z⟩ ?_]
      · exact Slide.cfg_upd0 _ _ _
      · rintro ⟨j, hj⟩
        fin_cases j <;> simp [Silbot.Uses, Slide.c0, Slide.cfg] at hj
    have st4 : s (t+4) = ⟨Slide.c1 z, fun _ => none⟩ := by
      rw [e3, e2, st2, Slide.look_step, Slide.move_step]
      congr 1
      rw [Silbot.contract_forced (Slide.cE z) 0 ((z + 1, 0) : Matter.Node) _ rfl ?_]
      · exact Slide.cfg_upd0 _ _ _
      · rintro ⟨j, hj⟩
        fin_cases j <;> simp [Slide.cE, Slide.cfg, Slide.far, Prod.ext_iff] at hj
        omega
    have st5 : s (t+5) = ⟨Slide.c1 z, Function.update (fun _ => none) 1
        (some (.toward ((z + 1 + 1, -1) : Matter.Node)))⟩ := by
      rw [e4, st4, Slide.look_step, vB, hfa, B1eq z]
      rfl
    have st6 : s (t+6) = ⟨Slide.cF z, fun _ => none⟩ := by
      rw [e5, st5, Slide.move_step]
      congr 1
      rw [Silbot.expand_on_free_edge (Slide.c1 z) 1 ((z + 1 + 1, -1) : Matter.Node) (hc1 z 1)
        ⟨_, B1eq z⟩ ?_]
      · exact Slide.cfg_upd1 _ _ _
      · rintro ⟨j, hj⟩
        fin_cases j <;> simp [Silbot.Uses, Slide.c1, Slide.cfg] at hj
    have st8 : s (t+8) = ⟨Slide.c0 (z+1), fun _ => none⟩ := by
      rw [e7, e6, st6, Slide.look_step, Slide.move_step]
      congr 1
      rw [Silbot.contract_forced (Slide.cF z) 1 ((z + 1 + 1, -1) : Matter.Node) _ rfl ?_]
      · exact Slide.cfg_upd1 _ _ _
      · rintro ⟨j, hj⟩
        fin_cases j <;> simp [Slide.cF, Slide.cfg, Slide.far, Prod.ext_iff] at hj
    have st10 : s (t+10) = ⟨Slide.c0 (z+1), fun _ => none⟩ := by
      rw [e9, e8, st8, Slide.look_step, vC, hiso, Slide.move_step]
      congr 1
      exact Function.update_eq_self _ _
    have b0 : ∀ w : ℤ, Slide.Bad (Slide.c0 w) := fun w => Slide.bad_of _ _ (Aport w)
    have bE : Slide.Bad (Slide.cE z) := Slide.bad_of _ _ (Aport z)
    have b1 : Slide.Bad (Slide.c1 z) := Slide.bad_of' _ _ (Bport z)
    have bF : Slide.Bad (Slide.cF z) := Slide.bad_of' _ _ (Bport z)
    refine ⟨fun j hj => ?_, st10⟩
    interval_cases j
    · show Slide.Bad (s t).shape; rw [h0]; exact b0 z
    · show Slide.Bad (s (t+1)).shape; rw [st1]; exact b0 z
    · show Slide.Bad (s (t+2)).shape; rw [st2]; exact bE
    · show Slide.Bad (s (t+3)).shape; rw [e2, st2, Slide.look_step]; exact bE
    · show Slide.Bad (s (t+4)).shape; rw [st4]; exact b1
    · show Slide.Bad (s (t+5)).shape; rw [st5]; exact b1
    · show Slide.Bad (s (t+6)).shape; rw [st6]; exact bF
    · show Slide.Bad (s (t+7)).shape; rw [e6, st6, Slide.look_step]; exact bF
    · show Slide.Bad (s (t+8)).shape; rw [st8]; exact b0 (z+1)
    · show Slide.Bad (s (t+9)).shape; rw [e8, st8, Slide.look_step]; exact b0 (z+1)
  have hz0 : ∀ k : ℕ, s (10*k) = ⟨Slide.c0 k, fun _ => none⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have := (round k (10*k) (by omega) (by omega) ih).2
      rw [show 10*(k+1) = 10*k+10 by ring, this, Nat.cast_succ]
  have hT := (round ((T/10 : ℕ) : ℤ) (10*(T/10)) (by omega) (by omega) (hz0 (T/10))).1
    (T % 10) (Nat.mod_lt _ (by norm_num))
  rw [show 10*(T/10) + T % 10 = T by omega] at hT
  obtain ⟨x, hx, y, hy, hxy⟩ := hT
  exact hT1 x hx y hy hxy

/-- **A particle sliding around its neighbour** (the target stays adjacent to it). -/
theorem slide_fails (P : Silbot.Program) (f : ZMod 6 → ZMod 6)
    (hiso : P ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ = .stay)
    (hf : ∀ a, P ⟨fun d => if d = a then .contracted else .empty, fun _ _ => .hidden,
      fun _ => false, fun _ _ => false⟩ = .expand (f a))
    (h0 : ∀ a, f a ≠ a) (h1 : ∃ a, f a = a + 1 ∨ f a = a + 5) :
    ∃ w : MatterInstance, w.n = 3 ∧ model_silbot.admits P w ∧ ¬ model_silbot.Solves P w := by
  have _unused := h0
  obtain ⟨a, ha | ha⟩ := h1
  · exact Slide.main P a (f a) ⟨5 - a, false⟩ ⟨a + 1, true⟩ hiso (hf a)
      (by rw [Slide.tg_pos]; exact (Slide.zm a).1)
      (by rw [Slide.tg_pos, ha]; exact (Slide.zm a).2.1)
      (by rw [Slide.tg_neg]; exact (Slide.zm a).2.2.1)
      (by rw [Slide.tg_neg, ha]; exact (Slide.zm a).2.2.2.1)
  · exact Slide.main P a (f a) ⟨5 + a, true⟩ ⟨1 - a, false⟩ hiso (hf a)
      (by rw [Slide.tg_neg]; exact (Slide.zm a).2.2.2.2.1)
      (by rw [Slide.tg_neg, ha]; exact (Slide.zm a).2.2.2.2.2.1)
      (by rw [Slide.tg_pos]; exact (Slide.zm a).2.2.2.2.2.2.1)
      (by rw [Slide.tg_pos, ha]; exact (Slide.zm a).2.2.2.2.2.2.2)

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining
