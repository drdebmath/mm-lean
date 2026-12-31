module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Shared.LookContracted
public import MobilityMatters.Survey.ScatteringAmoebots.Shared.CellContracted

@[expose] public section

/-!
# Hub task 948, piece: easy cases

Part of the proof that no oblivious one-hop SILBOT program scatters every admitted start of
three contracted particles (rows `obligation_lb_Navarra2025Scattering_silbot_0` and
`obligation_optimal_time_silbot`, `QuestionOnT model_silbot (fun _ => True) (.exact 3) ...`;
[Navarra2025Scattering] Thm 4, PDF p. 5, any-start reading). The parent file
`Rows/SilbotRemaining.lean` combines the pieces by cases on the program's response to the
isolated view and to the views with one contracted neighbour.

Proofs (hub task 1999): all three use the round-robin run `Easy.rr` (look 0, move 0, look 1,
move 1, look 2, move 2, period 6; fair and phased for every program, `Easy.rr_fair`,
`Easy.rr_phased`).
- `isolated_move_fails`: three contracted particles far apart. If `scatterAt T` held, then at
  time `6T` every particle is contracted (an expanded one puts two adjacent nodes in the
  support) and isolated, so particle 0 sees the isolated view, expands on a free edge, and the
  support at `6T+2` holds two adjacent nodes, against constancy.
- `pair_stay_fails`: particles 0, 1 on adjacent nodes, oriented so each sees the other at
  local port `a`, particle 2 far away; every look is a staying view, so the run is the stay
  program's (`Easy.stay_congr_orient`) and the pair stays adjacent forever.
- `three_met`: the stay program on three pairwise non-adjacent contracted particles.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-! ## Helpers: three contracted particles and a round-robin run -/

/-- Three contracted particles at the nodes `p`. -/
abbrev Easy.trioWorld (p : Fin 3 → Matter.Node) : MatterInstance :=
  { (lineInstance 3) with
    n := 3
    init := fun i => ⟨p i, none⟩
    sources := ∅
    colour := fun _ => false }

/-- Round robin: look 0, move 0, look 1, move 1, look 2, move 2, period 6. -/
def Easy.rrEvent (t : ℕ) : Silbot.Event (Fin 3) :=
  match t % 6 with
  | 0 => .look 0
  | 1 => .move 0
  | 2 => .look 1
  | 3 => .move 1
  | 4 => .look 2
  | _ => .move 2

/-- The round-robin run with the orientations `o`. -/
def Easy.rr (o : Fin 3 → Matter.LocalOrientation) : Silbot.Run (Fin 3) := ⟨Easy.rrEvent, o⟩

/-- For every orientation family `o`, program `P`, sensing `sig` and start `init`, in the round-robin run `Easy.rr o` particle `i` has no pending action at time `t` exactly when `t % 6 ≠ 2 * i + 1`: particle `i` holds a pending look result only between its look (time `6k+2i`) and its move (time `6k+2i+1`), i.e. at the single phase `t % 6 = 2 * i + 1`. Proved by induction on `t`, stepping the state with `Silbot.State.step` for each of the six phases. -/
theorem Easy.rr_pending (o : Fin 3 → Matter.LocalOrientation) (P : Silbot.Program) (sig : Silbot.Sensing)
    (init : Fin 3 → Silbot.Shape) (t : ℕ) :
    ∀ i : Fin 3, ((Easy.rr o).state P sig init t).pending i = none ↔ t % 6 ≠ 2 * i.val + 1 := by
  induction t with
  | zero => intro i; simp [Silbot.Run.state]
  | succ t ih =>
    intro i
    have h6 : t % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hs : (t+1) % 6 = (t % 6 + 1) % 6 := by omega
    rw [Silbot.Run.state_succ, hs]
    have he : (Easy.rr o).ev t = Easy.rrEvent t := rfl
    rw [he]
    interval_cases h : t % 6 <;> fin_cases i <;>
      simp_all [Easy.rrEvent, Silbot.State.step] <;>
      (try split) <;> simp_all

/-- The round-robin run `Easy.rr o` has, in every period `k`, the events `look 0`, `move 0`, `look 1`, `move 1`, `look 2`, `move 2` at times `6k`, `6k+1`, ..., `6k+5`, for every orientation family `o`. -/
theorem Easy.rr_ev (o : Fin 3 → Matter.LocalOrientation) (k : ℕ) :
    (Easy.rr o).ev (6*k) = .look 0 ∧ (Easy.rr o).ev (6*k+1) = .move 0 ∧
    (Easy.rr o).ev (6*k+2) = .look 1 ∧ (Easy.rr o).ev (6*k+3) = .move 1 ∧
    (Easy.rr o).ev (6*k+4) = .look 2 ∧ (Easy.rr o).ev (6*k+5) = .move 2 := by
  have h0 : (6*k) % 6 = 0 := by omega
  have h1 : (6*k+1) % 6 = 1 := by omega
  have h2 : (6*k+2) % 6 = 2 := by omega
  have h3 : (6*k+3) % 6 = 3 := by omega
  have h4 : (6*k+4) % 6 = 4 := by omega
  have h5 : (6*k+5) % 6 = 5 := by omega
  simp [Easy.rr, Easy.rrEvent, h0, h1, h2, h3, h4, h5]

/-- For every orientation family `o`, program `P`, sensing `sig` and start `init`, the round-robin run `Easy.rr o` is phased along the state sequence `(Easy.rr o).state P sig init`: at each time `t` and for each particle `i`, a look event for `i` happens exactly when `i` has no pending action, and a move event for `i` exactly when `i` has one (`Silbot.Phased`). Follows from `Easy.rr_pending` by cases on `t % 6`. -/
theorem Easy.rr_phased (o : Fin 3 → Matter.LocalOrientation) (P : Silbot.Program) (sig : Silbot.Sensing)
    (init : Fin 3 → Silbot.Shape) : Silbot.Phased (Easy.rr o) ((Easy.rr o).state P sig init) := by
  intro t i
  have h6 : t % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have he : (Easy.rr o).ev t = Easy.rrEvent t := rfl
  simp only [he, Easy.rr_pending]
  constructor <;> intro hev <;>
    interval_cases h : t % 6 <;> simp [Easy.rrEvent, h] at hev <;> subst hev <;> simp [Easy.rr_pending, h]

/-- For every orientation family `o`, the round-robin run `Easy.rr o` is fair (`Silbot.Fair`): for each particle `i` and each time `t`, both a look and a move of `i` occur at some later time (`6t + 2i` and `6t + 2i + 1` are witnesses, from `Easy.rr_ev`). -/
theorem Easy.rr_fair (o : Fin 3 → Matter.LocalOrientation) : Silbot.Fair (Easy.rr o) := by
  intro i t
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := Easy.rr_ev o t
  fin_cases i
  · exact ⟨⟨6*t, by omega, e0⟩, ⟨6*t+1, by omega, e1⟩⟩
  · exact ⟨⟨6*t+2, by omega, e2⟩, ⟨6*t+3, by omega, e3⟩⟩
  · exact ⟨⟨6*t+4, by omega, e4⟩, ⟨6*t+5, by omega, e5⟩⟩

/-- If the three positions `p 0, p 1, p 2` are pairwise distinct (`hp`), the start of `Easy.trioWorld p` is a valid configuration (`Silbot.Valid`): all three particles are contracted, their heads are pairwise distinct, and no node is used by two particles, since no particle has a tail (`Silbot.Uses` is empty). -/
theorem Easy.trio_valid (p : Fin 3 → Matter.Node) (hp : ∀ i j, i ≠ j → p i ≠ p j) :
    Silbot.Valid (Easy.trioWorld p).init := by
  refine ⟨fun i => trivial, fun i j hij => ⟨hp i j hij, ?_⟩⟩
  intro x y hu
  simp [Silbot.Uses] at hu

/-- If the three positions `p 0, p 1, p 2` are pairwise distinct (`hp`), then for every program `P` the start `Easy.trioWorld p` is admitted by `model_silbot`: `model_silbot.admits P (Easy.trioWorld p)`. This follows from `Easy.trio_valid`, since every particle of `Easy.trioWorld p` is contracted at its position `p i`. -/
theorem Easy.trio_admits (p : Fin 3 → Matter.Node) (hp : ∀ i j, i ≠ j → p i ≠ p j) (P : Silbot.Program) :
    model_silbot.admits P (Easy.trioWorld p) :=
  ⟨show 0 < 3 by norm_num, trivial, Easy.trio_valid p hp, fun _ => rfl⟩

/-- For every orientation family `o`, every position family `p` and every program `P`, the round-robin run `Easy.rr o` is admissible for the scattering reading on the start `Easy.trioWorld p`: `Silbot.Admissible Silbot.scatteringReading P (Easy.trioWorld p) (Easy.rr o)`. No hypothesis on `p` or `P` is needed; admissibility is the conjunction of `Easy.rr_phased` and `Easy.rr_fair`. -/
theorem Easy.rr_admissible (o : Fin 3 → Matter.LocalOrientation) (p : Fin 3 → Matter.Node) (P : Silbot.Program) :
    Silbot.Admissible Silbot.scatteringReading P (Easy.trioWorld p) (Easy.rr o) :=
  ⟨trivial, Easy.rr_phased o P _ _, Easy.rr_fair o⟩

/-- The view of a contracted particle in a configuration of contracted particles; a thin
application of the shared `Shared.look_contracted` (hub task 4984). -/
theorem Easy.look_contracted {n : ℕ} (c : Fin n → Silbot.Shape) (hc : ∀ j, (c j).tail = none)
    (i : Fin n) (o : Matter.LocalOrientation) :
    Silbot.look ⟨false,false⟩ c i o =
      ⟨fun d => Silbot.cell ⟨false,false⟩ c ((c i).neighbour o d), fun _ _ => .hidden,
        fun _ => false, fun _ _ => false⟩ :=
  MobilityMatters.Survey.ScatteringAmoebots.Shared.look_contracted c hc i o

/-- A contracted particle's head reads `.contracted`; a thin application of the shared
`Shared.cell_contracted` (hub task 4998). -/
theorem Easy.cell_contracted {n : ℕ} (s : Silbot.Sensing) (c : Fin n → Silbot.Shape) (j : Fin n)
    (x : Matter.Node) (h : (c j).head = x) (ht : (c j).tail = none) : Silbot.cell s c x = .contracted :=
  MobilityMatters.Survey.ScatteringAmoebots.Shared.cell_contracted s c j x h ht

/-- If no particle head of `c` is at `x` (`h : ∀ j, (c j).head ≠ x`), then with sensing `⟨false, false⟩` the cell at `x` reads `.empty`: `Silbot.cell ⟨false, false⟩ c x = .empty`. -/
theorem Easy.cell_empty {n : ℕ} (c : Fin n → Silbot.Shape) (x : Matter.Node)
    (h : ∀ j, (c j).head ≠ x) : Silbot.cell ⟨false,false⟩ c x = .empty :=
  (Silbot.empty_readings c x (fun ⟨j, hj⟩ => h j hj) false).1

/-- The head of particle `j` lies in the support of the configuration `c`: `(c j).head ∈ Silbot.support c`, witnessed by `j` itself. -/
theorem Easy.head_mem_support {n : ℕ} (c : Fin n → Silbot.Shape) (j : Fin n) :
    (c j).head ∈ Silbot.support c := Or.inl ⟨j, rfl⟩

/-- If particle `j` has tail `y` (`h : (c j).tail = some y`), then `y` lies in the support of the configuration `c`: `y ∈ Silbot.support c`. -/
theorem Easy.tail_mem_support {n : ℕ} (c : Fin n → Silbot.Shape) (j : Fin n) (y : Matter.Node)
    (h : (c j).tail = some y) : y ∈ Silbot.support c := by
  by_cases hy : Silbot.occupiedAt c y
  · exact Or.inl hy
  · exact Or.inr ⟨hy, j, h⟩

/-- The run keeps the stay program's states when every particle stays on its own start view. -/
theorem Easy.stay_congr_orient {ι : Type} [DecidableEq ι] (r : Silbot.Run ι) (sig : Silbot.Sensing)
    (init : ι → Silbot.Shape) (hc : ∀ i, (init i).contracted) {P : Silbot.Program}
    (h : ∀ i, P (Silbot.look sig init i (r.orient i)) = .stay) (t : ℕ) :
    r.state P sig init t = r.state Silbot.stayProgram sig init t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Silbot.Run.state_succ, Silbot.Run.state_succ, ih]
    have hs := (Silbot.stay_shape init hc r sig t).1
    cases r.ev t with
    | idle => rfl
    | look i => simp only [Silbot.State.step, hs, h, Silbot.stayProgram]
    | move i => rfl

/-- The isolated view. -/
abbrev Easy.isoView : Silbot.View :=
  ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩

/-- The view of a contracted particle with one contracted neighbour, seen at local port `a`. -/
theorem Easy.pair_view (c : Fin 3 → Silbot.Shape) (hc : ∀ j, (c j).tail = none) (i j : Fin 3)
    (o : Matter.LocalOrientation) (a g : ZMod 6) (hg : o.toGlobal a = g)
    (hj : (c j).head = (c i).head + Matter.dirVec g)
    (hother : ∀ e, e ≠ g → ∀ k, (c k).head ≠ (c i).head + Matter.dirVec e)
    (hinj : ∀ d, o.toGlobal d = g → d = a) :
    Silbot.look ⟨false,false⟩ c i o = ⟨fun d => if d = a then .contracted else .empty,
      fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ := by
  rw [Easy.look_contracted c hc]
  congr 1
  funext d
  simp only [Matter.Amp.neighbour]
  split_ifs with hd
  · subst hd
    exact Easy.cell_contracted _ c j _ (by rw [hj, hg]) (hc j)
  · exact Easy.cell_empty c _ (hother _ (fun h => hd (hinj d h)))

/-- The view of an isolated contracted particle. -/
theorem Easy.iso_view (c : Fin 3 → Silbot.Shape) (hc : ∀ j, (c j).tail = none) (i : Fin 3)
    (o : Matter.LocalOrientation) (hother : ∀ e k, (c k).head ≠ (c i).head + Matter.dirVec e) :
    Silbot.look ⟨false,false⟩ c i o = Easy.isoView := by
  rw [Easy.look_contracted c hc]
  congr 1
  funext d
  exact Easy.cell_empty c _ (hother _)

/-- Every node `x` in the support of the initial configuration of `Easy.trioWorld p` is the position of one of the three particles: `∃ k, x = p k`. This uses that every particle of `Easy.trioWorld p` is contracted, so the support consists only of heads. -/
theorem Easy.trio_support (p : Fin 3 → Matter.Node) (x : Matter.Node)
    (hx : x ∈ Silbot.support (Easy.trioWorld p).init) : ∃ k, x = p k := by
  rcases hx with ⟨k, rfl⟩ | ⟨_, k, hk⟩
  · exact ⟨k, rfl⟩
  · cases hk

/-! ## The pieces -/

/-- **An isolated particle that moves never settles**: any 3-particle start, round-robin run. -/
theorem isolated_move_fails (P : Silbot.Program) (d : ZMod 6)
    (hiso : P ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ = .expand d) :
    ∃ w : MatterInstance, w.n = 3 ∧ model_silbot.admits P w ∧ ¬ model_silbot.Solves P w := by
  let p : Fin 3 → Matter.Node := ![(0,0), (5,0), (10,0)]
  have hp : ∀ i j, i ≠ j → p i ≠ p j := by decide
  refine ⟨Easy.trioWorld p, rfl, Easy.trio_admits p hp P, ?_⟩
  rintro ⟨-, hs⟩
  let o : Fin 3 → Matter.LocalOrientation := fun _ => Silbot.frame
  obtain ⟨T, ⟨hT1, hT2⟩, -⟩ := hs (Easy.rr o) (Easy.rr_admissible o p P)
  let s := (Easy.rr o).state P Silbot.scatteringReading.sensing (Easy.trioWorld p).init
  have hsig : Silbot.scatteringReading.sensing = ⟨false,false⟩ := rfl
  let c := (s (6*T)).shape
  have hnone : ∀ i, (s (6*T)).pending i = none := by
    intro i; rw [Easy.rr_pending]; omega
  have hna : ∀ x ∈ Silbot.support c, ∀ y ∈ Silbot.support c, ¬ Matter.lattice.Adj x y := by
    have := hT2 (6*T) (by omega)
    change Silbot.support c = _ at this
    rw [this]; exact hT1
  have hval := Silbot.Run.valid (Easy.rr o) P Silbot.scatteringReading.sensing
    (Easy.trio_valid p hp) (6*T)
  have hcon : ∀ i, (c i).tail = none := by
    intro i
    cases h : (c i).tail with
    | none => rfl
    | some y =>
      exfalso
      have hw := hval.1 i
      change (match (c i).tail with | none => True | some t => Matter.lattice.Adj (c i).head t) at hw
      rw [h] at hw
      exact hna _ (Easy.head_mem_support c i) _ (Easy.tail_mem_support c i y h) hw
  let wt := (c 0).neighbour Silbot.frame d
  have hview : Silbot.look ⟨false,false⟩ c 0 Silbot.frame = Easy.isoView := by
    rw [Easy.look_contracted c hcon]
    congr
    funext e
    apply Easy.cell_empty
    intro j hj
    exact hna _ (Easy.head_mem_support c 0) _ (hj ▸ Easy.head_mem_support c j)
      ((c 0).neighbour_adj Silbot.frame e)
  obtain ⟨e0, e1, -⟩ := Easy.rr_ev o T
  have h1 : s (6*T+1) = ⟨c, Function.update (s (6*T)).pending 0 (some (.toward wt))⟩ := by
    show (s (6*T)).step P _ _ ((Easy.rr o).ev (6*T)) = _
    rw [e0]
    simp only [Silbot.State.step, hnone, ite_true]
    rw [hsig]
    change (⟨c, _⟩ : Silbot.State (Fin 3)) = _
    rw [show (Easy.rr o).orient 0 = Silbot.frame from rfl, hview, hiso]
    rfl
  have hfree : ¬ Silbot.edgeOccupied c (c 0).head wt := by
    rintro ⟨j, hj⟩
    simp [Silbot.Uses, hcon j] at hj
  have h2 : (s (6*T+2)).shape 0 = ⟨(c 0).head, some wt⟩ := by
    show ((s (6*T+1)).step P _ _ ((Easy.rr o).ev (6*T+1))).shape 0 = _
    rw [e1, h1]
    simp only [Silbot.State.step, Function.update_self]
    exact Silbot.expand_on_free_edge c 0 wt (hcon 0) ((c 0).neighbour_adj _ _) hfree
  have hna2 := hT2 (6*T+2) (by omega)
  have hA : (c 0).head ∈ Silbot.support (s (6*T+2)).shape := by
    rw [← show ((s (6*T+2)).shape 0).head = (c 0).head by rw [h2]]
    exact Easy.head_mem_support _ 0
  have hB : wt ∈ Silbot.support (s (6*T+2)).shape :=
    Easy.tail_mem_support _ 0 wt (by rw [h2])
  change Silbot.support (s (6*T+2)).shape = _ at hna2
  rw [hna2] at hA hB
  exact hT1 _ hA _ hB ((c 0).neighbour_adj _ _)

/-- **A frozen pair**: the program stays on some one-neighbour view. -/
theorem pair_stay_fails (P : Silbot.Program) (a : ZMod 6)
    (hiso : P ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ = .stay)
    (hstay : P ⟨fun d => if d = a then .contracted else .empty, fun _ _ => .hidden,
      fun _ => false, fun _ _ => false⟩ = .stay) :
    ∃ w : MatterInstance, w.n = 3 ∧ model_silbot.admits P w ∧ ¬ model_silbot.Solves P w := by
  let p : Fin 3 → Matter.Node := ![(0,0), (1,0), (10,0)]
  have hp : ∀ i j, i ≠ j → p i ≠ p j := by decide
  refine ⟨Easy.trioWorld p, rfl, Easy.trio_admits p hp P, ?_⟩
  rintro ⟨-, hs⟩
  let o : Fin 3 → Matter.LocalOrientation := ![⟨-a, false⟩, ⟨3 - a, false⟩, Silbot.frame]
  obtain ⟨T, ⟨hT1, -⟩, -⟩ := hs (Easy.rr o) (Easy.rr_admissible o p P)
  have hc : ∀ j, ((Easy.trioWorld p).init j).tail = none := fun _ => rfl
  have hlook : ∀ i, P (Silbot.look Silbot.scatteringReading.sensing (Easy.trioWorld p).init i
      ((Easy.rr o).orient i)) = .stay := by
    intro i
    change P (Silbot.look ⟨false,false⟩ (Easy.trioWorld p).init i (o i)) = .stay
    have l0 : P (Silbot.look ⟨false,false⟩ (Easy.trioWorld p).init 0 (o 0)) = .stay := by
      rw [Easy.pair_view _ hc 0 1 (o 0) a 0 (by simp [o, Matter.LocalOrientation.toGlobal])
        (by decide) ?_ ?_]
      · exact hstay
      · intro e he k
        fin_cases e <;> fin_cases k <;> first | exact absurd rfl he | decide
      · intro d h
        simp [o, Matter.LocalOrientation.toGlobal] at h
        linear_combination h
    have l1 : P (Silbot.look ⟨false,false⟩ (Easy.trioWorld p).init 1 (o 1)) = .stay := by
      rw [Easy.pair_view _ hc 1 0 (o 1) a 3 (by simp [o, Matter.LocalOrientation.toGlobal])
        (by decide) ?_ ?_]
      · exact hstay
      · intro e he k
        fin_cases e <;> fin_cases k <;> first | exact absurd rfl he | decide
      · intro d h
        simp [o, Matter.LocalOrientation.toGlobal] at h
        linear_combination h
    have l2 : P (Silbot.look ⟨false,false⟩ (Easy.trioWorld p).init 2 (o 2)) = .stay := by
      rw [Easy.iso_view _ hc 2 (o 2) ?_]
      · exact hiso
      · intro e k
        fin_cases e <;> fin_cases k <;> decide
    fin_cases i
    exacts [l0, l1, l2]
  have hst : ∀ t, ((Easy.rr o).state P Silbot.scatteringReading.sensing (Easy.trioWorld p).init t).shape =
      (Easy.trioWorld p).init := fun t => by
    rw [Easy.stay_congr_orient (Easy.rr o) _ _ hc hlook t]
    exact (Silbot.stay_shape _ hc _ _ t).1
  have h0 : (0, 0) ∈ Silbot.support (Easy.trioWorld p).init := Easy.head_mem_support _ 0
  have h1 : (1, 0) ∈ Silbot.support (Easy.trioWorld p).init := Easy.head_mem_support _ 1
  simp only [hst] at hT1
  exact hT1 _ h0 _ h1 ⟨0, by decide⟩

/-- **Non-vacuity**: some program (the stay program) solves an admitted three-particle start. -/
theorem three_met : QuestionOnT.Met model_silbot (fun _ => True) (Bound.exact 3) := by
  let p : Fin 3 → Matter.Node := ![(0,0), (5,0), (10,0)]
  have hp : ∀ i j, i ≠ j → p i ≠ p j := by decide
  let o : Fin 3 → Matter.LocalOrientation := fun _ => Silbot.frame
  refine ⟨Silbot.stayProgram, 0, Easy.trioWorld p, ⟨Easy.trio_admits p hp _, rfl⟩, trivial,
    ⟨Easy.rr o, Easy.rr_admissible o p _⟩, fun r _ => ⟨0, ⟨?_, ?_⟩, trivial⟩⟩
  · change ∀ x ∈ Silbot.support
      ((r.state Silbot.stayProgram Silbot.scatteringReading.sensing (Easy.trioWorld p).init 0).shape),
      ∀ y ∈ Silbot.support
      ((r.state Silbot.stayProgram Silbot.scatteringReading.sensing (Easy.trioWorld p).init 0).shape),
      ¬ Matter.lattice.Adj x y
    intro x hx y hy
    obtain ⟨k, rfl⟩ := Easy.trio_support p x hx
    obtain ⟨l, rfl⟩ := Easy.trio_support p y hy
    rintro ⟨d, hd⟩
    revert hd
    fin_cases k <;> fin_cases l <;> fin_cases d <;> decide
  · intro t _
    have := Silbot.stay_run (Easy.trioWorld p) (fun _ => rfl) r Silbot.scatteringReading.sensing
    exact congrArg (fun c => Silbot.support (c t)) this |>.trans
      (congrArg (fun c => Silbot.support (c 0)) this).symm


end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining
