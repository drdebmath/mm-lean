module

public import MobilityMatters.Survey.Dispersion.Models.StrongByzantine
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Dispersion.StrongByzTokenExplorer
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# Compiling a token explorer into a strong-Byzantine dispersion program (subtask of hub task 511)

The engine half of `StrongByzTokenSolver.sb_rooted_solver` (hub task 511, row
`obligation_Molla2021ByzantineGraphs_strong_byzantine_0`, audit #215).  From any correct token
explorer (`StrongByzTokenExplorer.TokenExplorer.Correct`), build one uniform program of
`axes_strong_byzantine` that, on every admitted instance with a rooted start, `k = n` and
`n ≥ 8`, disperses the good agents (the model's `Solves`, including `RegBoundedOn`) within
`1024 n³ + 1024` rounds, a uniform bound (`timeBounded`).

Suggested program (any program meeting the statement is fine):
* round 0 (every light is initial, all `n` agents on the root): `n` = number of co-located lights
  plus one, rank `r` = number of smaller labels; ranks `< n / 2` form the explorer group A, the
  others the token group B (each has at least three honest agents when `n ≥ 8`);
* A runs `X` from `X.init n D` in the register, two engine rounds per explorer step: announce the
  command in the light (one round), then act on it (next round); `tok` is "at least two B lights
  here" (one Byzantine light never makes two);
* a B agent leaves by `p` in a round exactly when at least two A lights on its node announce
  `go p true` (one Byzantine light never makes two, the honest A lights agree);
* after `X` halts with the tour `l`, A walks `l` carrying B; at the `j`-th `none` entry the agent
  of settling rank `j` stops for ever (B's agents first, so that B always sees at least two A
  lights); settled agents never move;
* the register holds only data fixed at round 0 or computed by honest agents (`n`, rank, role,
  explorer state, tour position): never a value copied from another light, so `RegBoundedOn`
  follows from the explorer's state bound.

Time: `1 + 2 (T + |l|) + O(1) ≤ 512 n³ + 520 ≤ 1024 n³ + 1024`.

| source | Lean name | status |
|---|---|---|
| a correct token explorer compiles into a strong-Byzantine rooted dispersion program, `O(n³)` rounds | `sb_of_explorer` | PROVED |

**The program proved here** (`sbProg`, register only: one state, one data value; a variant of the
suggestion above).  Register contents `SR`, encoded into `ℕ` through `Encodable`:
* round 0 (`fresh`): rank `r` = number of smaller co-located labels, `n` = co-located lights plus
  one; ranks `r < 3` form the explorer group A (`expl r (X.init n D) none`), the others the token
  group B (`bwait r`);
* A, two rounds per explorer step: announce (`expl r s none` → `expl r s' (some c)`, where
  `(s', c) = X.step D s deg arr tok` and `tok` = at least two `bwait` lights here), then act
  (move by `c`); B leaves by `p` exactly when at least two co-located lights announce `go p true`;
* when `X.tour D s = some l`, A writes `halt r s`; B adopts `s` from at least two agreeing `halt`
  lights; from then every agent walks `l` on its own (`tour s k j`, `j` counting down its rank)
  and stops for ever at the `r`-th settling entry (`tw`, `tw_final`).
The invariants (`EInv`, `MInv`, `HInv`, `TInv`) hold for every agent that followed every step so
far; the others lie in the fault set, of at most one agent, so one light never makes two
(`Ctx.cnt_le_one`, `Ctx.cnt_ge_two`; three agents per group).  Registers hold only round-0 data,
explorer states of the abstract run (bounded by `hX`), tour positions and ranks (`reg_bound`), and
one value copied from two agreeing lights, hence from an honest one.  Time:
`3 + 2 Th + |l| ≤ 512 n³ + 515` (`Ctx.final`), with `Th` the explorer's halting step.
-/

namespace MobilityMatters.Survey.Dispersion.StrongByzTokenCompile

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.StrongByzTokenExplorer
open MobilityMatters.Survey.Dispersion.EngineMask

/-- The register contents of the compiled program. -/
inductive SR where
  | fresh
  | expl (r s : ℕ) (pend : Option (Option (ℕ × Bool)))
  | bwait (r : ℕ)
  | halt (r s : ℕ)
  | tour (s k j : ℕ)

/-- The tuple type carrying the `Encodable` instance of `SR`. -/
abbrev SRT : Type :=
  Unit ⊕ (ℕ × ℕ × Option (Option (ℕ × Bool))) ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)

/-- From a register content to its tuple. -/
def SR.toT : SR → SRT
  | .fresh => .inl ()
  | .expl r s p => .inr (.inl (r, s, p))
  | .bwait r => .inr (.inr (.inl r))
  | .halt r s => .inr (.inr (.inr (.inl (r, s))))
  | .tour s k j => .inr (.inr (.inr (.inr (s, k, j))))

/-- From a tuple to a register content. -/
def SR.ofT : SRT → SR
  | .inl () => .fresh
  | .inr (.inl (r, s, p)) => .expl r s p
  | .inr (.inr (.inl r)) => .bwait r
  | .inr (.inr (.inr (.inl (r, s)))) => .halt r s
  | .inr (.inr (.inr (.inr (s, k, j)))) => .tour s k j

theorem SR.ofT_toT (x : SR) : SR.ofT x.toT = x := by
  cases x <;> rfl

/-- The code of a register content. -/
def enc (x : SR) : ℕ := Encodable.encode x.toT

/-- Decoding a register. -/
def dec (m : ℕ) : Option SR := (Encodable.decode (α := SRT) m).map SR.ofT

theorem dec_enc (x : SR) : dec (enc x) = some x := by
  simp [dec, enc, Encodable.encodek, SR.ofT_toT]

/-- The light of the compiled program. -/
abbrev L (D : ℕ) : Type := GraphAgentMem 1 D (RegType true)

/-- The register content of a light (`fresh` for garbage). -/
def rd {D : ℕ} (m : L D) : SR := (dec m.reg).getD .fresh

/-- The label of a light as a number. -/
def labOf {D : ℕ} (m : L D) : ℕ := m.label.getD 0

/-- A waiting token agent. -/
def isBw : SR → Bool
  | .bwait _ => true
  | _ => false

/-- The port an announcing explorer carries the token through. -/
def goOf : SR → Option ℕ
  | .expl _ _ (some (some (p, true))) => some p
  | _ => none

/-- The halted state an explorer announces. -/
def haltOf : SR → Option ℕ
  | .halt _ s => some s
  | _ => none

/-- A command as register data. -/
def cmdC {D : ℕ} : TCmd D → Option (ℕ × Bool)
  | .stay => none
  | .go p c => some (p.val, c)

/-- Acting on a stored command. -/
def actC (D : ℕ) : Option (ℕ × Bool) → Graphs.AgentsRound.AgentAct (Fin D)
  | none => .stay
  | some (p, _) => if h : p < D then .leave ⟨p, h⟩ else .stay

/-- The view of the compiled program. -/
abbrev V (D : ℕ) : Type := GraphUniformView (L D) (Fin D) ℕ ℕ

/-- The tour walk on a tour `l`: register `(s, k, j)`. -/
def tourStep {D : ℕ} (l : List (Option (Fin D))) (s k j : ℕ) :
    SR × Graphs.AgentsRound.AgentAct (Fin D) :=
  match l[k]? with
  | some (some p) => (.tour s (k + 1) j, .leave p)
  | some none => if j = 0 then (.tour s k j, .stay) else (.tour s (k + 1) (j - 1), .stay)
  | none => (.tour s k j, .stay)

open Classical in
/-- One round of the compiled program: the new register content and the action. -/
noncomputable def sbStep (X : TokenExplorer) (D : ℕ) (v : V D) :
    SR × Graphs.AgentsRound.AgentAct (Fin D) :=
  match rd v.own with
  | .fresh =>
    if v.others.countP (fun m => labOf m < labOf v.own) < 3 then
      (.expl (v.others.countP (fun m => labOf m < labOf v.own))
        (X.init (Multiset.card v.others + 1) D) none, .stay)
    else (.bwait (v.others.countP (fun m => labOf m < labOf v.own)), .stay)
  | .expl r s none =>
    match X.tour D s with
    | some _ => (.halt r s, .stay)
    | none =>
      (.expl r (X.step D s v.degree v.arrival
          (decide (2 ≤ v.others.countP (fun m => isBw (rd m) = true)))).1
        (some (cmdC (X.step D s v.degree v.arrival
          (decide (2 ≤ v.others.countP (fun m => isBw (rd m) = true)))).2)), .stay)
  | .expl r s (some c) => (.expl r s none, actC D c)
  | .halt r s => (.tour s 0 r, .stay)
  | .bwait r =>
    if h : ∃ p : Fin D, 2 ≤ v.others.countP (fun m => goOf (rd m) = some p.val) then
      (.bwait r, .leave (Classical.choose h))
    else if h2 : ∃ s : ℕ, 2 ≤ v.others.countP (fun m => haltOf (rd m) = some s) then
      (.tour (Classical.choose h2) 0 r, .stay)
    else (.bwait r, .stay)
  | .tour s k j =>
    match X.tour D s with
    | some l => tourStep l s k j
    | none => (.tour s k j, .stay)

/-- **The compiled program.** -/
noncomputable def sbProg (X : TokenExplorer) : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, enc .fresh⟩
  compute := fun D s v => (s, { v.own with reg := enc (sbStep X D v).1 }, (sbStep X D v).2)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The uniform algorithm. -/
noncomputable def sbAlg (X : TokenExplorer) : (partsOf axes_strong_byzantine familyGoal).UniformAlgo :=
  ⟨sbProg X, fun hc => absurd (cast (communicationOf_isNone _) hc) (by decide)⟩


/-! ## The engine runs -/

/-- The program with the team size. -/
noncomputable abbrev P (X : TokenExplorer) (k : ℕ) : GraphAgentProgram := (sbProg X).runProgram k

/-- An engine execution. -/
abbrev Exec (X : TokenExplorer) (w : GraphAgentInstance) (k : ℕ) :=
  Common.RelaxedExecution (graphAgentSystem w (P X k)) ((P X k).toAlgorithm w)

/-- The position. -/
def ePos  {X : TokenExplorer} {w : GraphAgentInstance} {k : ℕ} (e : Exec X w k) (t : ℕ) (i : Fin (P X k).agents) : Fin w.n := (e.conf t i).1.1

/-- The light. -/
def eLt  {X : TokenExplorer} {w : GraphAgentInstance} {k : ℕ} (e : Exec X w k) (t : ℕ) (i : Fin (P X k).agents) : L w.D := (e.conf t i).1.2

/-- The view of the uniform program. -/
noncomputable def eV  {X : TokenExplorer} {w : GraphAgentInstance} {k : ℕ} (e : Exec X w k) (t : ℕ) (i : Fin (P X k).agents) : V w.D :=
  collapseView ((graphAgentSystem w (P X k)).look (e.adv t) (fun j => (e.conf t j).1) i)

theorem eV_degree  {X : TokenExplorer} {w : GraphAgentInstance} {k : ℕ} (e : Exec X w k) (t : ℕ) (i : Fin (P X k).agents) :
    (eV e t i).degree = w.G.degree (ePos e t i) := rfl

theorem eV_arrival  {X : TokenExplorer} {w : GraphAgentInstance} {k : ℕ} (e : Exec X w k) (t : ℕ) (i : Fin (P X k).agents) :
    (eV e t i).arrival = (maskG w.G).rev (ePos e t i) := rfl

theorem eV_own  {X : TokenExplorer} {w : GraphAgentInstance} {k : ℕ} (e : Exec X w k) (t : ℕ) (i : Fin (P X k).agents) :
    (eV e t i).own = eLt e t i := rfl

open Classical in
open MobilityMatters.Survey.Dispersion.GraphFacts (look_others_some) in
/-- The co-located lights, as a map over the co-located agents. -/
theorem eV_others  {X : TokenExplorer} {w : GraphAgentInstance} {k : ℕ} (e : Exec X w k) (t : ℕ) (i : Fin (P X k).agents) :
    (eV e t i).others =
      (Finset.univ.filter (fun a => a ≠ i ∧ ePos e t a = ePos e t i)).val.map (eLt e t) := by
  have key : ∀ a, ((graphAgentSystem w (P X k)).look (e.adv t) (fun j => (e.conf t j).1) i).others a
      = if a ≠ i ∧ ePos e t a = ePos e t i then some (eLt e t a) else none := by
    intro a
    split_ifs with h
    · exact (look_others_some (P X k) _ _ i a _).2 ⟨h.1, h.2, rfl⟩
    · cases hx : ((graphAgentSystem w (P X k)).look (e.adv t) (fun j => (e.conf t j).1) i).others a
      · rfl
      · exact absurd ((look_others_some (P X k) _ _ i a _).1 hx) (fun h' => h ⟨h'.1, h'.2.1⟩)
  unfold eV collapseView
  dsimp only
  rw [show ((graphAgentSystem w (P X k)).look (e.adv t) (fun j => (e.conf t j).1) i).others = _
    from funext key]
  rw [Finset.filter_val, Multiset.filterMap_map]
  show Multiset.filterMap (id ∘ fun a => if a ≠ i ∧ ePos e t a = ePos e t i then
    some (eLt e t a) else none) Finset.univ.val = _
  have hid : (id ∘ fun a => if a ≠ i ∧ ePos e t a = ePos e t i then some (eLt e t a) else none)
      = fun a => if a ≠ i ∧ ePos e t a = ePos e t i then some (eLt e t a) else none := rfl
  rw [hid]
  exact Shared.filterMap_ite _ (fun a => a ≠ i ∧ ePos e t a = ePos e t i) (eLt e t)

open Classical in
/-- Counting co-located lights. -/
theorem cnt_eq {X : TokenExplorer} {w : GraphAgentInstance} {k : ℕ} (e : Exec X w k) (t : ℕ)
    (i : Fin (P X k).agents) (f : L w.D → Prop) [DecidablePred f] :
    (eV e t i).others.countP f =
      (Finset.univ.filter (fun a => a ≠ i ∧ ePos e t a = ePos e t i ∧ f (eLt e t a))).card := by
  rw [eV_others, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.filter_filter]
  congr 1
  ext a
  simp [and_assoc]

/-- Engine motion. -/
def mv {n D : ℕ} (G : Graphs.AgentsRound.PortGraph (Fin n) D) (v : Fin n) :
    Graphs.AgentsRound.AgentAct (Fin D) → Fin n
  | .stay => v
  | .leave p => G.nbr v p
  | .terminate => v

/-- One synchronous engine step of a following agent. -/
theorem engine_step {X : TokenExplorer} {w : GraphAgentInstance} {k : ℕ} (e : Exec X w k)
    (t : ℕ) (i : Fin (P X k).agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t + 1) i = mv (maskG w.G) (ePos e t i) (sbStep X w.D (eV e t i)).2 ∧
      eLt e (t + 1) i = { eLt e t i with reg := enc (sbStep X w.D (eV e t i)).1 } := by
  unfold Common.RelaxedExecution.FollowsStep at hf
  have hs : e.conf (t + 1) i =
      (((graphAgentSystem w (P X k)).move (e.adv t) (fun j => (e.conf t j).1) i
        (sbStep X w.D (eV e t i)).2,
        ({ eLt e t i with reg := enc (sbStep X w.D (eV e t i)).1 } : L w.D)), (e.conf t i).2) := by
    rw [hf, Common.step]
    simp only [ha, ↓reduceIte]
    rfl
  constructor
  · change (e.conf (t + 1) i).1.1 = _
    rw [hs]
    cases (sbStep X w.D (eV e t i)).2 <;> rfl
  · change (e.conf (t + 1) i).1.2 = _
    rw [hs]

/-! ## An admitted rooted run -/

/-- The data of an admitted rooted run with `k = n`. -/
structure Ctx (X : TokenExplorer) (w : GraphAgentInstance) where
  e : Exec X w w.team
  F : Set (Fin (P X w.team).agents)
  hF : F.Subsingleton
  hfol : ∀ t i, i ∉ F → e.FollowsStep t i
  hsync : ∀ t, e.sched t = Set.univ
  hag : (P X w.team).agents = w.n
  h8 : 8 ≤ w.n
  root : Fin w.n
  lab : Fin (P X w.team).agents → ℕ
  hlab : Function.Injective lab
  hpos0 : ∀ i, ePos e 0 i = root
  hlt0 : ∀ i, eLt e 0 i = ⟨⟨none, 0⟩, some (lab i), enc .fresh⟩
  hconn : ∀ u v, Relation.ReflTransGen (TAdj (maskG w.G)) u v

/-- An agent that followed every step before `t`. -/
def Ctx.Hon {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (t : ℕ)
    (a : Fin (P X w.team).agents) : Prop :=
  ∀ s < t, C.e.FollowsStep s a

theorem Ctx.mem_F {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) {t : ℕ}
    {a : Fin (P X w.team).agents} (h : ¬ C.Hon t a) : a ∈ C.F := by
  by_contra ha
  exact h (fun s _ => C.hfol s a ha)

theorem Ctx.hon_of_not_F {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (t : ℕ)
    {a : Fin (P X w.team).agents} (h : a ∉ C.F) : C.Hon t a :=
  fun s _ => C.hfol s a h

theorem Ctx.hon_mono {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) {t t' : ℕ}
    (htt : t' ≤ t) {a : Fin (P X w.team).agents} (h : C.Hon t a) : C.Hon t' a :=
  fun s hs => h s (by omega)

/-- At most one agent is dishonest. -/
theorem Ctx.card_dis {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (t : ℕ)
    (S : Finset (Fin (P X w.team).agents)) (hS : ∀ a ∈ S, ¬ C.Hon t a) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  exact C.hF (C.mem_F (hS a ha)) (C.mem_F (hS b hb))

open Classical in
/-- Few lights: only dishonest agents satisfy the predicate. -/
theorem Ctx.cnt_le_one {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (t : ℕ)
    (x : Fin (P X w.team).agents) (f : L w.D → Prop) [DecidablePred f]
    (h : ∀ a, a ≠ x → ePos C.e t a = ePos C.e t x → f (eLt C.e t a) → ¬ C.Hon t a) :
    (eV C.e t x).others.countP f ≤ 1 := by
  rw [cnt_eq]
  apply C.card_dis t
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact h a ha.1 ha.2.1 ha.2.2

open Classical in
/-- Two lights satisfying a predicate: an honest one does. -/
theorem Ctx.hon_of_two {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (t : ℕ)
    (x : Fin (P X w.team).agents) (f : L w.D → Prop) [DecidablePred f]
    (h2 : 2 ≤ (eV C.e t x).others.countP f) :
    ∃ a, a ≠ x ∧ ePos C.e t a = ePos C.e t x ∧ f (eLt C.e t a) ∧ C.Hon t a := by
  by_contra hc
  push Not at hc
  have := C.cnt_le_one t x f (fun a h1 h2 h3 h4 => absurd (hc a h1 h2 h3) (not_not.2 h4))
  omega

open Classical in
/-- Many lights: a group of three, all honest members co-located and satisfying the predicate. -/
theorem Ctx.cnt_ge_two {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (t : ℕ)
    (x : Fin (P X w.team).agents) (f : L w.D → Prop) [DecidablePred f]
    (S : Finset (Fin (P X w.team).agents)) (hS : 3 ≤ S.card) (hx : x ∉ S)
    (h : ∀ a ∈ S, C.Hon t a → ePos C.e t a = ePos C.e t x ∧ f (eLt C.e t a)) :
    2 ≤ (eV C.e t x).others.countP f := by
  rw [cnt_eq]
  have h1 : (S.filter (fun a => ¬ C.Hon t a)).card ≤ 1 :=
    C.card_dis t _ (fun a ha => (Finset.mem_filter.1 ha).2)
  have h2 := Finset.card_filter_add_card_filter_not (s := S) (fun a => C.Hon t a)
  have h3 : S.filter (fun a => C.Hon t a) ⊆
      Finset.univ.filter (fun a => a ≠ x ∧ ePos C.e t a = ePos C.e t x ∧ f (eLt C.e t a)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have := h a ha.1 ha.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hax => hx (hax ▸ ha.1), this.1, this.2⟩
  have := Finset.card_le_card h3
  omega

/-- The rank of an agent: the number of smaller labels. -/
noncomputable def Ctx.rk {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w)
    (a : Fin (P X w.team).agents) : ℕ :=
  (Finset.univ.filter (fun b => C.lab b < C.lab a)).card

theorem Ctx.rk_lt_of_lt {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w)
    {a b : Fin (P X w.team).agents} (h : C.lab a < C.lab b) : C.rk a < C.rk b := by
  apply Finset.card_lt_card
  refine ⟨fun c hc => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    omega
  · have := hs (by simp [h] : a ∈ Finset.univ.filter (fun c => C.lab c < C.lab b))
    simp at this

theorem Ctx.rk_inj {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) :
    Function.Injective C.rk := by
  intro a b hab
  by_contra hne
  have hl : C.lab a ≠ C.lab b := fun h => hne (C.hlab h)
  rcases lt_or_gt_of_ne hl with h | h
  · have := C.rk_lt_of_lt h; omega
  · have := C.rk_lt_of_lt h; omega

theorem Ctx.rk_lt {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w)
    (a : Fin (P X w.team).agents) : C.rk a < w.n := by
  have hsub : Finset.univ.filter (fun b => C.lab b < C.lab a) ⊆ Finset.univ.erase a := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact Finset.mem_erase.2 ⟨fun h => by subst h; omega, Finset.mem_univ _⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  have hag := C.hag
  unfold Ctx.rk
  have : 1 ≤ w.n := by have := C.h8; omega
  omega

theorem Ctx.image_rk {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) :
    Finset.univ.image C.rk = Finset.range w.n := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_range.2 (C.rk_lt a)
  · rw [Finset.card_image_of_injective _ C.rk_inj, Finset.card_univ, Fintype.card_fin, C.hag,
      Finset.card_range]

theorem Ctx.exists_rk {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) {r : ℕ}
    (hr : r < w.n) : ∃ a, C.rk a = r := by
  have : r ∈ Finset.univ.image C.rk := by rw [C.image_rk]; exact Finset.mem_range.2 hr
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 this
  exact ⟨a, ha⟩

/-- The explorer group. -/
noncomputable def Ctx.GA {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) :
    Finset (Fin (P X w.team).agents) :=
  Finset.univ.filter (fun a => C.rk a < 3)

/-- The token group. -/
noncomputable def Ctx.GB {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) :
    Finset (Fin (P X w.team).agents) :=
  Finset.univ.filter (fun a => 3 ≤ C.rk a)

theorem Ctx.card_GA {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) :
    3 ≤ C.GA.card := by
  have hsub : Finset.range 3 ⊆ C.GA.image C.rk := by
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨a, ha⟩ := C.exists_rk (r := r) (by have := C.h8; omega)
    exact Finset.mem_image.2 ⟨a, by simp [Ctx.GA, ha, hr], ha⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  exact this.trans Finset.card_image_le

theorem Ctx.card_GB {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) :
    3 ≤ C.GB.card := by
  have hsub : Finset.Ico 3 6 ⊆ C.GB.image C.rk := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    obtain ⟨a, ha⟩ := C.exists_rk (r := r) (by have := C.h8; omega)
    exact Finset.mem_image.2 ⟨a, by simp [Ctx.GB, ha, hr.1], ha⟩
  have := Finset.card_le_card hsub
  simp only [Nat.card_Ico] at this
  exact this.trans Finset.card_image_le

/-! ## The cases of one step -/

theorem rd_of {D : ℕ} {m : L D} {x : SR} (h : m.reg = enc x) : rd m = x := by
  simp [rd, h, dec_enc]

open Classical in
theorem sbStep_fresh (X : TokenExplorer) (D : ℕ) (v : V D) (h : rd v.own = .fresh) :
    sbStep X D v =
      if v.others.countP (fun m => labOf m < labOf v.own) < 3 then
        (.expl (v.others.countP (fun m => labOf m < labOf v.own))
          (X.init (Multiset.card v.others + 1) D) none, .stay)
      else (.bwait (v.others.countP (fun m => labOf m < labOf v.own)), .stay) := by
  rw [sbStep, h]

theorem sbStep_halting (X : TokenExplorer) (D : ℕ) (v : V D) {r s : ℕ}
    (h : rd v.own = .expl r s none) {l : List (Option (Fin D))} (ht : X.tour D s = some l) :
    sbStep X D v = (.halt r s, .stay) := by
  rw [sbStep, h]
  simp only [ht]

open Classical in
theorem sbStep_announce (X : TokenExplorer) (D : ℕ) (v : V D) {r s : ℕ}
    (h : rd v.own = .expl r s none) (ht : X.tour D s = none) :
    sbStep X D v =
      (.expl r (X.step D s v.degree v.arrival
          (decide (2 ≤ v.others.countP (fun m => isBw (rd m) = true)))).1
        (some (cmdC (X.step D s v.degree v.arrival
          (decide (2 ≤ v.others.countP (fun m => isBw (rd m) = true)))).2)), .stay) := by
  rw [sbStep, h]
  simp only [ht]

theorem sbStep_act (X : TokenExplorer) (D : ℕ) (v : V D) {r s : ℕ} {c : Option (ℕ × Bool)}
    (h : rd v.own = .expl r s (some c)) :
    sbStep X D v = (.expl r s none, actC D c) := by
  rw [sbStep, h]

theorem sbStep_halt (X : TokenExplorer) (D : ℕ) (v : V D) {r s : ℕ}
    (h : rd v.own = .halt r s) : sbStep X D v = (.tour s 0 r, .stay) := by
  rw [sbStep, h]

theorem sbStep_tour (X : TokenExplorer) (D : ℕ) (v : V D) {s k j : ℕ}
    (h : rd v.own = .tour s k j) {l : List (Option (Fin D))} (ht : X.tour D s = some l) :
    sbStep X D v = tourStep l s k j := by
  rw [sbStep, h]
  simp only [ht]

open Classical in
theorem sbStep_go (X : TokenExplorer) (D : ℕ) (v : V D) {r : ℕ}
    (h : rd v.own = .bwait r) (p : Fin D)
    (hp : 2 ≤ v.others.countP (fun m => goOf (rd m) = some p.val))
    (hu : ∀ q : Fin D, 2 ≤ v.others.countP (fun m => goOf (rd m) = some q.val) → q = p) :
    sbStep X D v = (.bwait r, .leave p) := by
  have hex : ∃ p : Fin D, 2 ≤ v.others.countP (fun m => goOf (rd m) = some p.val) := ⟨p, hp⟩
  rw [sbStep, h]
  simp only [hex, ↓reduceDIte]
  rw [hu _ (Classical.choose_spec hex)]

open Classical in
theorem sbStep_adopt (X : TokenExplorer) (D : ℕ) (v : V D) {r : ℕ}
    (h : rd v.own = .bwait r)
    (hno : ∀ q : Fin D, v.others.countP (fun m => goOf (rd m) = some q.val) < 2) (s : ℕ)
    (hs : 2 ≤ v.others.countP (fun m => haltOf (rd m) = some s))
    (hu : ∀ s', 2 ≤ v.others.countP (fun m => haltOf (rd m) = some s') → s' = s) :
    sbStep X D v = (.tour s 0 r, .stay) := by
  have hex : ∃ s : ℕ, 2 ≤ v.others.countP (fun m => haltOf (rd m) = some s) := ⟨s, hs⟩
  have hnex : ¬ ∃ p : Fin D, 2 ≤ v.others.countP (fun m => goOf (rd m) = some p.val) := by
    rintro ⟨q, hq⟩; have := hno q; omega
  rw [sbStep, h]
  simp only [hnex, hex, ↓reduceDIte]
  rw [hu _ (Classical.choose_spec hex)]

open Classical in
theorem sbStep_wait (X : TokenExplorer) (D : ℕ) (v : V D) {r : ℕ}
    (h : rd v.own = .bwait r)
    (hno : ∀ q : Fin D, v.others.countP (fun m => goOf (rd m) = some q.val) < 2)
    (hno2 : ∀ s, v.others.countP (fun m => haltOf (rd m) = some s) < 2) :
    sbStep X D v = (.bwait r, .stay) := by
  have hnex : ¬ ∃ p : Fin D, 2 ≤ v.others.countP (fun m => goOf (rd m) = some p.val) := by
    rintro ⟨q, hq⟩; have := hno q; omega
  have hnex2 : ¬ ∃ s : ℕ, 2 ≤ v.others.countP (fun m => haltOf (rd m) = some s) := by
    rintro ⟨q, hq⟩; have := hno2 q; omega
  rw [sbStep, h]
  simp only [hnex, hnex2, ↓reduceDIte]

/-- One step of an honest agent in the run. -/
theorem Ctx.step {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (t : ℕ)
    (a : Fin (P X w.team).agents) (h : C.Hon (t + 1) a) :
    ePos C.e (t + 1) a = mv (maskG w.G) (ePos C.e t a) (sbStep X w.D (eV C.e t a)).2 ∧
      (eLt C.e (t + 1) a).reg = enc (sbStep X w.D (eV C.e t a)).1 ∧ C.Hon t a := by
  have hs := engine_step C.e t a (h t (by omega)) (by rw [C.hsync t]; trivial)
  exact ⟨hs.1, by rw [hs.2], C.hon_mono (by omega) h⟩

/-! ## The explorer phase -/

/-- The abstract run. -/
def Ctx.R {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ) :
    ℕ × Fin w.n × Fin w.n :=
  X.run (maskG w.G) C.root i

/-- The explorer's step at abstract step `i`. -/
def Ctx.SX {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ) : ℕ × TCmd w.D :=
  X.step w.D (C.R i).1 ((maskG w.G).degree (C.R i).2.1) ((maskG w.G).rev (C.R i).2.1)
    (decide ((C.R i).2.1 = (C.R i).2.2))

/-- The invariant at round `1 + 2 i`. -/
def Ctx.EInv {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ) : Prop :=
  ∀ a, C.Hon (1 + 2 * i) a →
    (C.rk a < 3 → ePos C.e (1 + 2 * i) a = (C.R i).2.1 ∧
      (eLt C.e (1 + 2 * i) a).reg = enc (.expl (C.rk a) (C.R i).1 none)) ∧
    (3 ≤ C.rk a → ePos C.e (1 + 2 * i) a = (C.R i).2.2 ∧
      (eLt C.e (1 + 2 * i) a).reg = enc (.bwait (C.rk a)))

/-- The invariant at round `2 + 2 i`. -/
def Ctx.MInv {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ) : Prop :=
  ∀ a, C.Hon (2 + 2 * i) a →
    (C.rk a < 3 → ePos C.e (2 + 2 * i) a = (C.R i).2.1 ∧
      (eLt C.e (2 + 2 * i) a).reg =
        enc (.expl (C.rk a) (C.SX i).1 (some (cmdC (C.SX i).2)))) ∧
    (3 ≤ C.rk a → ePos C.e (2 + 2 * i) a = (C.R i).2.2 ∧
      (eLt C.e (2 + 2 * i) a).reg = enc (.bwait (C.rk a)))

open Classical in
/-- No honest light satisfies the predicate: fewer than two lights do. -/
theorem Ctx.lt_two {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (t : ℕ)
    (x : Fin (P X w.team).agents) (f : L w.D → Prop) [DecidablePred f]
    (h : ∀ b, b ≠ x → ePos C.e t b = ePos C.e t x → C.Hon t b → ¬ f (eLt C.e t b)) :
    (eV C.e t x).others.countP f < 2 := by
  have := C.cnt_le_one t x f (fun b h1 h2 h3 h4 => h b h1 h2 h4 h3)
  omega

theorem Ctx.lab0 {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w)
    (a : Fin (P X w.team).agents) : labOf (eLt C.e 0 a) = C.lab a := by
  rw [C.hlt0]; rfl

open Classical in
theorem Ctx.rank0 {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w)
    (a : Fin (P X w.team).agents) :
    (eV C.e 0 a).others.countP (fun m => labOf m < labOf (eV C.e 0 a).own) = C.rk a := by
  rw [cnt_eq, eV_own]
  unfold Ctx.rk
  congr 1
  ext b
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb, C.lab0, C.hpos0]

open Classical in
theorem Ctx.card0 {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w)
    (a : Fin (P X w.team).agents) : Multiset.card (eV C.e 0 a).others + 1 = w.n := by
  have h := cnt_eq C.e 0 a (fun _ => True)
  rw [(Multiset.countP_eq_card (p := fun _ => True)).2 (fun _ _ => trivial)] at h
  rw [h]
  have : Finset.univ.filter (fun b => b ≠ a ∧ ePos C.e 0 b = ePos C.e 0 a ∧ True) =
      Finset.univ.erase a := by
    ext b
    simp [C.hpos0]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    C.hag]
  have := C.h8
  omega

theorem Ctx.E0 {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) : C.EInv 0 := by
  intro a ha
  obtain ⟨hp, hr, -⟩ := C.step 0 a ha
  have hf : rd (eV C.e 0 a).own = .fresh := by
    rw [eV_own, C.hlt0]; exact rd_of rfl
  rw [sbStep_fresh X w.D _ hf, C.rank0, C.card0] at hp hr
  have hR : C.R 0 = (X.init w.n w.D, C.root, C.root) := rfl
  refine ⟨fun hA => ?_, fun hB => ?_⟩
  · simp only [hA, ↓reduceIte] at hp hr
    exact ⟨by rw [hp, mv, C.hpos0, hR], by rw [hr, hR]⟩
  · simp only [show ¬ C.rk a < 3 by omega, ↓reduceIte] at hp hr
    exact ⟨by rw [hp, mv, C.hpos0, hR], hr⟩

/-- Honest lights at round `1 + 2 i` announce nothing. -/
theorem Ctx.E_go {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) {i : ℕ}
    (hE : C.EInv i) (b : Fin (P X w.team).agents) (hb : C.Hon (1 + 2 * i) b) :
    goOf (rd (eLt C.e (1 + 2 * i) b)) = none ∧ haltOf (rd (eLt C.e (1 + 2 * i) b)) = none := by
  rcases Nat.lt_or_ge (C.rk b) 3 with h | h
  · rw [rd_of ((hE b hb).1 h).2]; exact ⟨rfl, rfl⟩
  · rw [rd_of ((hE b hb).2 h).2]; exact ⟨rfl, rfl⟩

theorem Ctx.EM {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ)
    (ht : X.tour w.D (C.R i).1 = none) (hE : C.EInv i) : C.MInv i := by
  intro a ha
  have e2 : 2 + 2 * i = 1 + 2 * i + 1 := by omega
  rw [e2] at ha ⊢
  obtain ⟨hp, hr, hh⟩ := C.step (1 + 2 * i) a ha
  obtain ⟨hA, hB⟩ := hE a hh
  refine ⟨fun hra => ?_, fun hrb => ?_⟩
  · obtain ⟨hpa, hra'⟩ := hA hra
    have hrd := rd_of hra'
    rw [← eV_own] at hrd
    rw [sbStep_announce X w.D _ hrd ht] at hp hr
    have htok : decide (2 ≤ (eV C.e (1 + 2 * i) a).others.countP (fun m => isBw (rd m) = true))
        = decide ((C.R i).2.1 = (C.R i).2.2) := by
      apply decide_eq_decide.2
      constructor
      · intro h2
        obtain ⟨b, -, hb2, hb3, hb4⟩ := C.hon_of_two _ a _ h2
        rcases Nat.lt_or_ge (C.rk b) 3 with h | h
        · rw [rd_of ((hE b hb4).1 h).2] at hb3; simp [isBw] at hb3
        · rw [((hE b hb4).2 h).1, hpa] at hb2; exact hb2.symm
      · intro hab
        apply C.cnt_ge_two _ a _ C.GB C.card_GB (by simp [Ctx.GB]; omega)
        intro b hb hbh
        have hb' : 3 ≤ C.rk b := (Finset.mem_filter.1 hb).2
        refine ⟨by rw [((hE b hbh).2 hb').1, hpa, hab], ?_⟩
        rw [rd_of ((hE b hbh).2 hb').2]; rfl
    rw [eV_degree, eV_arrival, hpa, htok] at hr
    exact ⟨by rw [hp, mv, hpa], by rw [hr]; rfl⟩
  · obtain ⟨hpb, hrb'⟩ := hB hrb
    have hrd := rd_of hrb'
    rw [← eV_own] at hrd
    rw [sbStep_wait X w.D _ hrd
      (fun q => C.lt_two _ a _ (fun b _ _ hb => by rw [(C.E_go hE b hb).1]; simp))
      (fun s => C.lt_two _ a _ (fun b _ _ hb => by rw [(C.E_go hE b hb).2]; simp))] at hp hr
    exact ⟨by rw [hp, mv, hpb], hr⟩

/-- Acting on a stored command moves through its port. -/
theorem mv_act {n D : ℕ} (G : Graphs.AgentsRound.PortGraph (Fin n) D) (v : Fin n) (c : TCmd D) :
    mv G v (actC D (cmdC c)) = match c with
      | .stay => v
      | .go p _ => G.nbr v p := by
  cases c with
  | stay => rfl
  | go p carry =>
    simp only [cmdC, actC, p.isLt, ↓reduceDIte]
    rfl

/-- The abstract run, one step (stay). -/
theorem Ctx.R_stay {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ)
    (ht : X.tour w.D (C.R i).1 = none) {s : ℕ} (hc : C.SX i = (s, .stay)) :
    C.R (i + 1) = (s, (C.R i).2.1, (C.R i).2.2) := by
  show X.next (maskG w.G) (C.R i) = _
  unfold TokenExplorer.next
  rw [ht]
  dsimp only
  have h : X.step w.D (C.R i).1 ((maskG w.G).degree (C.R i).2.1) ((maskG w.G).rev (C.R i).2.1)
      (decide ((C.R i).2.1 = (C.R i).2.2)) = C.SX i := rfl
  rw [h, hc]

/-- The abstract run, one step (move). -/
theorem Ctx.R_go {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ)
    (ht : X.tour w.D (C.R i).1 = none) {s : ℕ} {p : Fin w.D} {carry : Bool}
    (hc : C.SX i = (s, .go p carry)) :
    C.R (i + 1) = (s, (maskG w.G).nbr (C.R i).2.1 p,
      if carry = true ∧ (C.R i).2.1 = (C.R i).2.2 then (maskG w.G).nbr (C.R i).2.1 p else (C.R i).2.2) := by
  show X.next (maskG w.G) (C.R i) = _
  unfold TokenExplorer.next
  rw [ht]
  dsimp only
  have h : X.step w.D (C.R i).1 ((maskG w.G).degree (C.R i).2.1) ((maskG w.G).rev (C.R i).2.1)
      (decide ((C.R i).2.1 = (C.R i).2.2)) = C.SX i := rfl
  rw [h, hc]

/-- Honest lights at round `2 + 2 i`. -/
theorem Ctx.M_light {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) {i : ℕ}
    (hM : C.MInv i) (b : Fin (P X w.team).agents) (hb : C.Hon (2 + 2 * i) b) :
    haltOf (rd (eLt C.e (2 + 2 * i) b)) = none ∧
      (∀ q, goOf (rd (eLt C.e (2 + 2 * i) b)) = some q →
        C.rk b < 3 ∧ ePos C.e (2 + 2 * i) b = (C.R i).2.1 ∧ cmdC (C.SX i).2 = some (q, true)) := by
  rcases Nat.lt_or_ge (C.rk b) 3 with h | h
  · rw [rd_of ((hM b hb).1 h).2]
    refine ⟨rfl, fun q hq => ⟨h, ((hM b hb).1 h).1, ?_⟩⟩
    revert hq
    rcases cmdC (C.SX i).2 with _ | ⟨p, c⟩
    · intro hq; cases hq
    · cases c
      · intro hq; cases hq
      · intro hq; cases hq; rfl
  · rw [rd_of ((hM b hb).2 h).2]
    exact ⟨rfl, fun q hq => by cases hq⟩

theorem Ctx.ME {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ)
    (ht : X.tour w.D (C.R i).1 = none) (hM : C.MInv i) : C.EInv (i + 1) := by
  intro a ha
  have e2 : 1 + 2 * (i + 1) = 2 + 2 * i + 1 := by omega
  rw [e2] at ha ⊢
  obtain ⟨hp, hr, hh⟩ := C.step (2 + 2 * i) a ha
  obtain ⟨hA, hB⟩ := hM a hh
  refine ⟨fun hra => ?_, fun hrb => ?_⟩
  · obtain ⟨hpa, hra'⟩ := hA hra
    have hrd := rd_of hra'
    rw [← eV_own] at hrd
    rw [sbStep_act X w.D _ hrd] at hp hr
    refine ⟨?_, ?_⟩
    · rw [hp, mv_act, hpa]
      rcases hS : C.SX i with ⟨s, _ | ⟨p, carry⟩⟩
      · rw [C.R_stay i ht hS]
      · rw [C.R_go i ht hS]
    · rw [hr]
      rcases hS : C.SX i with ⟨s, _ | ⟨p, carry⟩⟩
      · rw [C.R_stay i ht hS]
      · rw [C.R_go i ht hS]
  · obtain ⟨hpb, hrb'⟩ := hB hrb
    have hrd := rd_of hrb'
    rw [← eV_own] at hrd
    have hnoh : ∀ s, (eV C.e (2 + 2 * i) a).others.countP (fun m => haltOf (rd m) = some s) < 2 :=
      fun s => C.lt_two _ a _ (fun b _ _ hb => by rw [(C.M_light hM b hb).1]; simp)
    by_cases hcase : ∃ p, (C.SX i).2 = .go p true ∧ (C.R i).2.1 = (C.R i).2.2
    · obtain ⟨p, hp1, hp2⟩ := hcase
      have hgo : sbStep X w.D (eV C.e (2 + 2 * i) a) = (.bwait (C.rk a), .leave p) := by
        apply sbStep_go X w.D _ hrd p
        · apply C.cnt_ge_two _ a _ C.GA C.card_GA (by simp [Ctx.GA]; omega)
          intro b hb hbh
          have hb' : C.rk b < 3 := (Finset.mem_filter.1 hb).2
          refine ⟨by rw [((hM b hbh).1 hb').1, hpb, hp2], ?_⟩
          rw [rd_of ((hM b hbh).1 hb').2, hp1]; rfl
        · intro q hq
          obtain ⟨b, -, hb2, hb3, hb4⟩ := C.hon_of_two _ a _ hq
          obtain ⟨-, -, hc⟩ := (C.M_light hM b hb4).2 _ hb3
          rw [hp1] at hc
          simp only [cmdC, Option.some.injEq, Prod.mk.injEq, and_true] at hc
          exact Fin.ext hc.symm
      rw [hgo] at hp hr
      refine ⟨?_, hr⟩
      rw [hp, mv, hpb]
      rcases hS : C.SX i with ⟨s, c⟩
      rw [hS] at hp1
      cases hp1
      rw [C.R_go i ht hS]
      simp [hp2]
    · have hwait : sbStep X w.D (eV C.e (2 + 2 * i) a) = (.bwait (C.rk a), .stay) := by
        apply sbStep_wait X w.D _ hrd _ hnoh
        intro q
        by_contra hq
        push Not at hq
        obtain ⟨b, -, hb2, hb3, hb4⟩ := C.hon_of_two _ a _ hq
        obtain ⟨-, hb5, hc⟩ := (C.M_light hM b hb4).2 _ hb3
        apply hcase
        rcases hS : (C.SX i).2 with _ | ⟨p, carry⟩
        · rw [hS] at hc; cases hc
        · rw [hS] at hc
          simp only [cmdC, Option.some.injEq, Prod.mk.injEq] at hc
          refine ⟨p, by rw [hc.2], ?_⟩
          rw [← hb5, hb2, hpb]
      rw [hwait] at hp hr
      refine ⟨?_, hr⟩
      rw [hp, mv, hpb]
      rcases hS : C.SX i with ⟨s, _ | ⟨p, carry⟩⟩
      · rw [C.R_stay i ht hS]
      · rw [C.R_go i ht hS]
        have : ¬ (carry = true ∧ (C.R i).2.1 = (C.R i).2.2) := by
          rintro ⟨h1, h2⟩
          exact hcase ⟨p, by rw [hS, h1], h2⟩
        simp [this]

/-! ## Halting and the tour -/

/-- The invariant at round `2 + 2 i` once the explorer has halted at step `i`. -/
def Ctx.HInv {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ) : Prop :=
  ∀ a, C.Hon (2 + 2 * i) a →
    (C.rk a < 3 → ePos C.e (2 + 2 * i) a = (C.R i).2.1 ∧
      (eLt C.e (2 + 2 * i) a).reg = enc (.halt (C.rk a) (C.R i).1)) ∧
    (3 ≤ C.rk a → ePos C.e (2 + 2 * i) a = (C.R i).2.2 ∧
      (eLt C.e (2 + 2 * i) a).reg = enc (.bwait (C.rk a)))

theorem Ctx.EH {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ)
    {l : List (Option (Fin w.D))} (ht : X.tour w.D (C.R i).1 = some l) (hE : C.EInv i) :
    C.HInv i := by
  intro a ha
  have e2 : 2 + 2 * i = 1 + 2 * i + 1 := by omega
  rw [e2] at ha ⊢
  obtain ⟨hp, hr, hh⟩ := C.step (1 + 2 * i) a ha
  obtain ⟨hA, hB⟩ := hE a hh
  refine ⟨fun hra => ?_, fun hrb => ?_⟩
  · obtain ⟨hpa, hra'⟩ := hA hra
    have hrd := rd_of hra'
    rw [← eV_own] at hrd
    rw [sbStep_halting X w.D _ hrd ht] at hp hr
    exact ⟨by rw [hp, mv, hpa], hr⟩
  · obtain ⟨hpb, hrb'⟩ := hB hrb
    have hrd := rd_of hrb'
    rw [← eV_own] at hrd
    rw [sbStep_wait X w.D _ hrd
      (fun q => C.lt_two _ a _ (fun b _ _ hb => by rw [(C.E_go hE b hb).1]; simp))
      (fun s => C.lt_two _ a _ (fun b _ _ hb => by rw [(C.E_go hE b hb).2]; simp))] at hp hr
    exact ⟨by rw [hp, mv, hpb], hr⟩

/-- One step of the tour walk: node, tour position, remaining settling index. -/
def tw {n D : ℕ} (G : Graphs.AgentsRound.PortGraph (Fin n) D) (l : List (Option (Fin D)))
    (x : Fin n × ℕ × ℕ) : Fin n × ℕ × ℕ :=
  match l[x.2.1]? with
  | some (some p) => (G.nbr x.1 p, x.2.1 + 1, x.2.2)
  | some none => if x.2.2 = 0 then x else (x.1, x.2.1 + 1, x.2.2 - 1)
  | none => x

theorem tourStep_tw {n D : ℕ} (G : Graphs.AgentsRound.PortGraph (Fin n) D)
    (l : List (Option (Fin D))) (s : ℕ) (v : Fin n) (k j : ℕ) :
    (tourStep l s k j).1 = .tour s (tw G l (v, k, j)).2.1 (tw G l (v, k, j)).2.2 ∧
      mv G v (tourStep l s k j).2 = (tw G l (v, k, j)).1 := by
  unfold tourStep tw
  dsimp only
  rcases l[k]? with _ | _ | p
  · exact ⟨rfl, rfl⟩
  · by_cases hj : j = 0
    · simp [hj, mv]
    · simp [hj, mv]
  · exact ⟨rfl, rfl⟩

/-- The invariant of the tour phase, `m` rounds after the start of the tour. -/
def Ctx.TInv {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ)
    (l : List (Option (Fin w.D))) (m : ℕ) : Prop :=
  ∀ a, C.Hon (3 + 2 * i + m) a →
    ePos C.e (3 + 2 * i + m) a = ((tw (maskG w.G) l)^[m] ((C.R i).2.1, 0, C.rk a)).1 ∧
      (eLt C.e (3 + 2 * i + m) a).reg = enc (.tour (C.R i).1
        ((tw (maskG w.G) l)^[m] ((C.R i).2.1, 0, C.rk a)).2.1 ((tw (maskG w.G) l)^[m] ((C.R i).2.1, 0, C.rk a)).2.2)

theorem Ctx.HT {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ)
    (l : List (Option (Fin w.D))) (hab : (C.R i).2.1 = (C.R i).2.2) (hH : C.HInv i) :
    C.TInv i l 0 := by
  intro a ha
  have e2 : 3 + 2 * i + 0 = 2 + 2 * i + 1 := by omega
  rw [e2] at ha ⊢
  obtain ⟨hp, hr, hh⟩ := C.step (2 + 2 * i) a ha
  obtain ⟨hA, hB⟩ := hH a hh
  have hlight : ∀ b, C.Hon (2 + 2 * i) b → goOf (rd (eLt C.e (2 + 2 * i) b)) = none ∧
      ∀ s, haltOf (rd (eLt C.e (2 + 2 * i) b)) = some s → C.rk b < 3 ∧ s = (C.R i).1 := by
    intro b hb
    rcases Nat.lt_or_ge (C.rk b) 3 with h | h
    · rw [rd_of ((hH b hb).1 h).2]
      exact ⟨rfl, fun s hs => ⟨h, by cases hs; rfl⟩⟩
    · rw [rd_of ((hH b hb).2 h).2]
      exact ⟨rfl, fun s hs => by cases hs⟩
  refine Nat.lt_or_ge (C.rk a) 3 |>.elim (fun hra => ?_) (fun hrb => ?_)
  · obtain ⟨hpa, hra'⟩ := hA hra
    have hrd := rd_of hra'
    rw [← eV_own] at hrd
    rw [sbStep_halt X w.D _ hrd] at hp hr
    exact ⟨by rw [hp, mv, hpa]; rfl, by rw [hr]; rfl⟩
  · obtain ⟨hpb, hrb'⟩ := hB hrb
    have hrd := rd_of hrb'
    rw [← eV_own] at hrd
    have had : sbStep X w.D (eV C.e (2 + 2 * i) a) = (.tour (C.R i).1 0 (C.rk a), .stay) := by
      apply sbStep_adopt X w.D _ hrd
        (fun q => C.lt_two _ a _ (fun b _ _ hb => by rw [(hlight b hb).1]; simp))
      · apply C.cnt_ge_two _ a _ C.GA C.card_GA (by simp [Ctx.GA]; omega)
        intro b hb hbh
        have hb' : C.rk b < 3 := (Finset.mem_filter.1 hb).2
        refine ⟨by rw [((hH b hbh).1 hb').1, hpb, hab], ?_⟩
        rw [rd_of ((hH b hbh).1 hb').2]; rfl
      · intro s' hs'
        obtain ⟨b, -, -, hb3, hb4⟩ := C.hon_of_two _ a _ hs'
        exact ((hlight b hb4).2 s' hb3).2
    rw [had] at hp hr
    exact ⟨by rw [hp, mv, hpb, ← hab]; rfl, by rw [hr]; rfl⟩

theorem Ctx.TT {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ)
    {l : List (Option (Fin w.D))} (ht : X.tour w.D (C.R i).1 = some l) (m : ℕ)
    (hT : C.TInv i l m) : C.TInv i l (m + 1) := by
  intro a ha
  have e2 : 3 + 2 * i + (m + 1) = 3 + 2 * i + m + 1 := by omega
  rw [e2] at ha ⊢
  obtain ⟨hp, hr, hh⟩ := C.step (3 + 2 * i + m) a ha
  obtain ⟨hpa, hra⟩ := hT a hh
  have hrd := rd_of hra
  rw [← eV_own] at hrd
  rw [sbStep_tour X w.D _ hrd ht] at hp hr
  have key := tourStep_tw (maskG w.G) l (C.R i).1 (ePos C.e (3 + 2 * i + m) a)
    ((tw (maskG w.G) l)^[m] ((C.R i).2.1, 0, C.rk a)).2.1 ((tw (maskG w.G) l)^[m] ((C.R i).2.1, 0, C.rk a)).2.2
  rw [Function.iterate_succ_apply']
  rw [hr, key.1, hp, key.2, hpa]
  exact ⟨rfl, rfl⟩

/-- **The walk of the tour**: the agent with remaining settling index `j` ends on the `j`-th
settling node of the rest of the tour, and stays there. -/
theorem tw_final {n D : ℕ} (G : Graphs.AgentsRound.PortGraph (Fin n) D)
    (l : List (Option (Fin D))) : ∀ (rest : List (Option (Fin D))) (v : Fin n) (k j : ℕ),
      l.drop k = rest → j < (tourNodes G v rest).length →
      ∃ u k', (tourNodes G v rest)[j]? = some u ∧
        ∀ m, rest.length ≤ m → (tw G l)^[m] (v, k, j) = (u, k', 0) := by
  intro rest
  induction rest with
  | nil => intro v k j _ hj; simp [tourNodes] at hj
  | cons x rest ih =>
    intro v k j hd hj
    have hk : l[k]? = some x := by
      have := (List.getElem?_drop (xs := l) (i := k) (j := 0))
      rw [hd] at this
      simpa using this.symm
    have hd' : l.drop (k + 1) = rest := by
      rw [← List.tail_drop, hd]; rfl
    cases x with
    | none =>
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        have hfix : tw G l (v, k, 0) = (v, k, 0) := by
          unfold tw; dsimp only; rw [hk]; simp
        refine ⟨v, k, by simp [tourNodes], fun m _ => Function.iterate_fixed hfix m⟩
      · have hstep : tw G l (v, k, j) = (v, k + 1, j - 1) := by
          unfold tw; dsimp only; rw [hk]; simp; omega
        have hj' : j - 1 < (tourNodes G v rest).length := by
          simp [tourNodes] at hj; omega
        obtain ⟨u, k', hu, hm⟩ := ih v (k + 1) (j - 1) hd' hj'
        refine ⟨u, k', ?_, fun m hm' => ?_⟩
        · have : j = (j - 1) + 1 := by omega
          rw [this]; simpa [tourNodes] using hu
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm'; omega⟩
          rw [Function.iterate_succ_apply, hstep]
          exact hm m' (by simp at hm'; omega)
    | some p =>
      have hstep : tw G l (v, k, j) = (G.nbr v p, k + 1, j) := by
        unfold tw; dsimp only; rw [hk]
      have hj' : j < (tourNodes G (G.nbr v p) rest).length := by simpa [tourNodes] using hj
      obtain ⟨u, k', hu, hm⟩ := ih (G.nbr v p) (k + 1) j hd' hj'
      refine ⟨u, k', by simpa [tourNodes] using hu, fun m hm' => ?_⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm'; omega⟩
      rw [Function.iterate_succ_apply, hstep]
      exact hm m' (by simp at hm'; omega)

/-- The tour walk keeps its position within the tour and its index below the start. -/
theorem tw_bound {n D : ℕ} (G : Graphs.AgentsRound.PortGraph (Fin n) D)
    (l : List (Option (Fin D))) (v : Fin n) (j : ℕ) :
    ∀ m, ((tw G l)^[m] (v, 0, j)).2.1 ≤ l.length ∧ ((tw G l)^[m] (v, 0, j)).2.2 ≤ j := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    generalize (tw G l)^[m] (v, 0, j) = x at ih ⊢
    obtain ⟨x1, x2, x3⟩ := x
    unfold tw
    dsimp only at ih ⊢
    rcases hx : l[x2]? with _ | _ | p
    · exact ih
    · have : x2 < l.length := by
        rcases List.getElem?_eq_some_iff.1 hx with ⟨h, -⟩; exact h
      by_cases h3 : x3 = 0
      · simp [h3]; omega
      · simp [h3]; omega
    · have : x2 < l.length := by
        rcases List.getElem?_eq_some_iff.1 hx with ⟨h, -⟩; exact h
      dsimp only; omega

/-! ## Assembly -/

/-- A halted explorer does not change any more. -/
theorem run_frozen (X : TokenExplorer) {n D : ℕ} (G : Graphs.AgentsRound.PortGraph (Fin n) D)
    (root : Fin n) (i : ℕ) {l : List (Option (Fin D))} (hl : X.tour D (X.run G root i).1 = some l) :
    ∀ j, X.run G root (i + j) = X.run G root i := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    show X.next G (X.run G root (i + j)) = _
    unfold TokenExplorer.next
    rw [ih, hl]

/-- The facts of a correct explorer that the compilation uses. -/
theorem explorer_facts {X : TokenExplorer} (hX : X.Correct) {n D : ℕ}
    (G : Graphs.AgentsRound.PortGraph (Fin n) D) (root : Fin n)
    (hconn : ∀ u v, Relation.ReflTransGen (TAdj G) u v) :
    ∃ (Bs Th : ℕ) (l : List (Option (Fin D))), (∀ t, (X.run G root t).1 ≤ Bs) ∧
      (∀ i < Th, X.tour D (X.run G root i).1 = none) ∧
      X.tour D (X.run G root Th).1 = some l ∧
      (X.run G root Th).2.1 = (X.run G root Th).2.2 ∧
      (tourNodes G (X.run G root Th).2.1 l).Nodup ∧
      (tourNodes G (X.run G root Th).2.1 l).length = n ∧
      2 * Th + l.length ≤ 512 * n ^ 3 + 512 := by
  classical
  obtain ⟨⟨Bs, hBs⟩, T, l, hTl, ht, hab, hnd, hlen⟩ := hX n D G root hconn
  have hex : ∃ i, (X.tour D (X.run G root i).1).isSome := ⟨T, by rw [ht]; rfl⟩
  have hTh : Nat.find hex ≤ T := Nat.find_min' hex (by rw [ht]; rfl)
  have hfr : X.run G root T = X.run G root (Nat.find hex) := by
    obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
    have := run_frozen X G root (Nat.find hex) hl' (T - Nat.find hex)
    rwa [Nat.add_sub_cancel' hTh] at this
  refine ⟨Bs, Nat.find hex, l, hBs, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Nat.find_min hex hi
    simpa using this
  · rw [← hfr]; exact ht
  · rw [← hfr]; exact hab
  · rw [← hfr]; exact hnd
  · rw [← hfr]; exact hlen
  · omega

/-- All the phase invariants. -/
theorem Ctx.phases {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (Th : ℕ)
    (hmin : ∀ i < Th, X.tour w.D (C.R i).1 = none) {l : List (Option (Fin w.D))}
    (hl : X.tour w.D (C.R Th).1 = some l) (hab : (C.R Th).2.1 = (C.R Th).2.2) :
    (∀ i ≤ Th, C.EInv i) ∧ (∀ i < Th, C.MInv i) ∧ C.HInv Th ∧ ∀ m, C.TInv Th l m := by
  have hE : ∀ i ≤ Th, C.EInv i := by
    intro i
    induction i with
    | zero => intro _; exact C.E0
    | succ i ih =>
      intro hi
      exact C.ME i (hmin i (by omega)) (C.EM i (hmin i (by omega)) (ih (by omega)))
  have hH := C.EH Th hl (hE Th le_rfl)
  refine ⟨hE, fun i hi => C.EM i (hmin i hi) (hE i (by omega)), hH, fun m => ?_⟩
  induction m with
  | zero => exact C.HT Th l hab hH
  | succ m ih => exact C.TT Th hl m ih

/-- The explorer's state after a step that did not halt. -/
theorem Ctx.SX_fst {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (i : ℕ)
    (ht : X.tour w.D (C.R i).1 = none) : (C.SX i).1 = (C.R (i + 1)).1 := by
  rcases hS : C.SX i with ⟨s, _ | ⟨p, carry⟩⟩
  · rw [C.R_stay i ht hS]
  · rw [C.R_go i ht hS]

/-- **The run disperses the honest agents.** -/
theorem Ctx.final {X : TokenExplorer} {w : GraphAgentInstance} (C : Ctx X w) (hX : X.Correct) :
    ∃ Tf, Tf ≤ 1024 * w.n ^ 3 + 1024 ∧
      (∀ a b, a ∉ C.F → b ∉ C.F → a ≠ b → ePos C.e Tf a ≠ ePos C.e Tf b) ∧
      ∀ t, Tf ≤ t → ∀ a, a ∉ C.F → ePos C.e t a = ePos C.e Tf a := by
  obtain ⟨Bs, Th, l, -, hmin, hl, hab, hnd, hlen, hT⟩ := explorer_facts hX (maskG w.G) C.root C.hconn
  change ∀ i < Th, X.tour w.D (C.R i).1 = none at hmin
  change X.tour w.D (C.R Th).1 = some l at hl
  change (C.R Th).2.1 = (C.R Th).2.2 at hab
  change (tourNodes (maskG w.G) (C.R Th).2.1 l).Nodup at hnd
  change (tourNodes (maskG w.G) (C.R Th).2.1 l).length = w.n at hlen
  obtain ⟨-, -, -, hTI⟩ := C.phases Th hmin hl hab
  have hfin : ∀ a, a ∉ C.F → ∃ u, (tourNodes (maskG w.G) (C.R Th).2.1 l)[C.rk a]? = some u ∧
      ∀ m, l.length ≤ m → ePos C.e (3 + 2 * Th + m) a = u := by
    intro a ha
    obtain ⟨u, k', hu, hm⟩ := tw_final (maskG w.G) l l (C.R Th).2.1 0 (C.rk a) rfl
      (by rw [hlen]; exact C.rk_lt a)
    refine ⟨u, hu, fun m hm' => ?_⟩
    rw [(hTI m a (C.hon_of_not_F _ ha)).1, hm m hm']
  refine ⟨3 + 2 * Th + l.length, ?_, ?_, ?_⟩
  · have : 512 * w.n ^ 3 + 512 ≤ 1024 * w.n ^ 3 + 1021 := by omega
    omega
  · intro a b ha hb hne
    obtain ⟨u, hu, hmu⟩ := hfin a ha
    obtain ⟨u', hu', hmu'⟩ := hfin b hb
    rw [hmu _ le_rfl, hmu' _ le_rfl]
    intro huu
    subst huu
    have hi : C.rk a < (tourNodes (maskG w.G) (C.R Th).2.1 l).length := by rw [hlen]; exact C.rk_lt a
    have := (List.Nodup.getElem?_inj hi hnd).1 (hu.trans hu'.symm)
    exact hne (C.rk_inj this)
  · intro t ht a ha
    obtain ⟨u, -, hmu⟩ := hfin a ha
    obtain ⟨m, rfl⟩ : ∃ m, t = 3 + 2 * Th + m := ⟨t - (3 + 2 * Th), by omega⟩
    rw [hmu _ le_rfl, hmu m (by omega)]

/-! ## The registers -/

open Classical in
/-- The stored commands. -/
noncomputable def PC (D : ℕ) : Finset (Option (Option (ℕ × Bool))) :=
  insert none (insert (some none)
    ((Finset.range D ×ˢ (Finset.univ : Finset Bool)).image (fun x => some (some x))))

open Classical in
/-- The register contents of honest agents. -/
noncomputable def Zset (n D Bs L : ℕ) : Finset SR :=
  insert SR.fresh
    (((Finset.range 3 ×ˢ Finset.range (Bs + 1) ×ˢ PC D).image
        (fun x => SR.expl x.1 x.2.1 x.2.2) ∪
      (Finset.range n).image SR.bwait) ∪
      (Finset.range 3 ×ˢ Finset.range (Bs + 1)).image (fun x => SR.halt x.1 x.2) ∪
      (Finset.range (Bs + 1) ×ˢ Finset.range (L + 1) ×ˢ Finset.range n).image
        (fun x => SR.tour x.1 x.2.1 x.2.2))

theorem none_mem_PC (D : ℕ) : none ∈ PC D := Finset.mem_insert_self _ _

theorem cmd_mem_PC {D : ℕ} (c : TCmd D) : some (cmdC c) ∈ PC D := by
  cases c with
  | stay => exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  | go p carry =>
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.2 ⟨(p.val, carry), by simp, rfl⟩

open Classical in
theorem mem_fresh (n D Bs L : ℕ) : SR.fresh ∈ Zset n D Bs L := Finset.mem_insert_self _ _

open Classical in
theorem mem_expl {n D Bs L r s : ℕ} {c : Option (Option (ℕ × Bool))} (hr : r < 3) (hs : s ≤ Bs)
    (hc : c ∈ PC D) : SR.expl r s c ∈ Zset n D Bs L := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(r, s, c), ?_, rfl⟩))))
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨hr, by omega, hc⟩

open Classical in
theorem mem_bwait {n D Bs L r : ℕ} (hr : r < n) : SR.bwait r ∈ Zset n D Bs L := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, rfl⟩))))

open Classical in
theorem mem_halt {n D Bs L r s : ℕ} (hr : r < 3) (hs : s ≤ Bs) : SR.halt r s ∈ Zset n D Bs L := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(r, s), ?_, rfl⟩)))
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨hr, by omega⟩

open Classical in
theorem mem_tour {n D Bs L s k j : ℕ} (hs : s ≤ Bs) (hk : k ≤ L) (hj : j < n) :
    SR.tour s k j ∈ Zset n D Bs L := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(s, k, j), ?_, rfl⟩))
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega, hj⟩

/-- **The registers are bounded**, uniformly over the runs of the instance. -/
theorem reg_bound {X : TokenExplorer} (hX : X.Correct) (w : GraphAgentInstance) (root : Fin w.n)
    (hconn : ∀ u v, Relation.ReflTransGen (TAdj (maskG w.G)) u v) :
    ∃ M, ∀ C : Ctx X w, C.root = root → ∀ t a, C.Hon t a → Nat.size (eLt C.e t a).reg ≤ M := by
  obtain ⟨Bs, Th, l, hBs, hmin, hl, hab, -, -, -⟩ := explorer_facts hX (maskG w.G) root hconn
  refine ⟨(Zset w.n w.D Bs l.length).sup (fun x => Nat.size (enc x)), fun C hC t a ha => ?_⟩
  subst hC
  change ∀ i < Th, X.tour w.D (C.R i).1 = none at hmin
  change X.tour w.D (C.R Th).1 = some l at hl
  change (C.R Th).2.1 = (C.R Th).2.2 at hab
  have hBs' : ∀ i, (C.R i).1 ≤ Bs := hBs
  obtain ⟨hE, hM, hH, hT⟩ := C.phases Th hmin hl hab
  suffices h : ∃ x ∈ Zset w.n w.D Bs l.length, (eLt C.e t a).reg = enc x by
    obtain ⟨x, hx, he⟩ := h
    rw [he]
    exact Finset.le_sup (f := fun x => Nat.size (enc x)) hx
  have hrk := C.rk_lt a
  have htour : ∀ m, C.Hon (3 + 2 * Th + m) a →
      ∃ x ∈ Zset w.n w.D Bs l.length, (eLt C.e (3 + 2 * Th + m) a).reg = enc x := by
    intro m hm
    have hb := tw_bound (maskG w.G) l (C.R Th).2.1 (C.rk a) m
    exact ⟨_, mem_tour (hBs' Th) hb.1 (by omega), (hT m a hm).2⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · exact ⟨.fresh, mem_fresh _ _ _ _, by rw [C.hlt0]⟩
  obtain ⟨i, hti⟩ : ∃ i, t = 1 + 2 * i ∨ t = 2 + 2 * i := ⟨(t - 1) / 2, by omega⟩
  rcases hti with rfl | rfl
  · by_cases hi : i ≤ Th
    · have := hE i hi a ha
      rcases Nat.lt_or_ge (C.rk a) 3 with h | h
      · exact ⟨_, mem_expl h (hBs' i) (none_mem_PC _), (this.1 h).2⟩
      · exact ⟨_, mem_bwait hrk, (this.2 h).2⟩
    · obtain ⟨m, hm⟩ : ∃ m, 1 + 2 * i = 3 + 2 * Th + m := ⟨1 + 2 * i - (3 + 2 * Th), by omega⟩
      rw [hm] at ha ⊢
      exact htour m ha
  · rcases lt_trichotomy i Th with hi | rfl | hi
    · have := hM i hi a ha
      rcases Nat.lt_or_ge (C.rk a) 3 with h | h
      · refine ⟨_, mem_expl h ?_ (cmd_mem_PC _), (this.1 h).2⟩
        rw [C.SX_fst i (hmin i hi)]; exact hBs' _
      · exact ⟨_, mem_bwait hrk, (this.2 h).2⟩
    · have := hH a ha
      rcases Nat.lt_or_ge (C.rk a) 3 with h | h
      · exact ⟨_, mem_halt h (hBs' _), (this.1 h).2⟩
      · exact ⟨_, mem_bwait hrk, (this.2 h).2⟩
    · obtain ⟨m, hm⟩ : ∃ m, 2 + 2 * i = 3 + 2 * Th + m := ⟨2 + 2 * i - (3 + 2 * Th), by omega⟩
      rw [hm] at ha ⊢
      exact htour m ha

/-! ## The model -/

/-- Connectedness transfers to the port graph. -/
theorem tadj_of_connected (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (TAdj (maskG w.G)) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, by rw [maskG_nbr w.G _ _ hq]; exact hnbr⟩ ih

/-- An admitted rooted run, as a context. -/
noncomputable def mkCtx (X : TokenExplorer) (w : GraphAgentInstance)
    (hw : (partsOf axes_strong_byzantine familyGoal).instanceOk axes_strong_byzantine w)
    (hr : MobilityMatters.Graphs.Rooted w.start) (hn : w.team = w.n) (h8 : 8 ≤ w.n)
    (h : (P X w.team).agents = w.team) (e : Exec X w w.team)
    (hsync : ∀ t, e.sched t = Set.univ)
    (h0 : e.conf 0 = (partsOf axes_strong_byzantine familyGoal).initialConf w (P X w.team) h)
    (F : Set (Fin (P X w.team).agents)) (hF : F.Subsingleton)
    (hfol : ∀ t i, i ∉ F → e.FollowsStep t i) : Ctx X w where
  e := e
  F := F
  hF := hF
  hfol := hfol
  hsync := hsync
  hag := h.trans hn
  h8 := h8
  root := w.start ⟨0, w.hteam⟩
  lab := fun i => w.labels (Fin.cast h i)
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := hw.2.1
    exact Fin.cast_injective h (hu hab)
  hpos0 := by
    intro i
    unfold ePos; rw [h0]
    exact hr _ _
  hlt0 := by
    intro i
    unfold eLt; rw [h0]
    rfl
  hconn := tadj_of_connected w (hw.2.2.2.2.2.2.1 trivial)

/-- The faults of an admitted run. -/
theorem faults_of_ok (X : TokenExplorer) (w : GraphAgentInstance) (h : (P X w.team).agents = w.team)
    (e : Exec X w w.team)
    (hok : (partsOf axes_strong_byzantine familyGoal).execOk axes_strong_byzantine w h e) :
    ∃ F : Set (Fin (P X w.team).agents), F.Subsingleton ∧
      (∀ t i, i ∉ F → e.FollowsStep t i) ∧
      ∀ i ∈ F, i ∉ goodTeamOf (p := P X w.team) (w := w) := by
  obtain ⟨F, hat, hfol, hgood⟩ : ∃ F : Set (Fin (P X w.team).agents),
      MobilityMatters.Common.AtMostFaulty 1 F ∧ (∀ t i, i ∉ F → e.FollowsStep t i) ∧
      ∀ i ∈ F, i ∉ goodTeamOf (p := P X w.team) (w := w) := by
    obtain ⟨F, hat, hfol, hgood, -⟩ := hok.1
    exact ⟨F, hat, hfol, hgood⟩
  exact ⟨F, (Set.ncard_le_one hat.1).1 hat.2, hfol, hgood⟩

/-- The good agents of an admitted rooted run disperse within the bound. -/
theorem run_final {X : TokenExplorer} (hX : X.Correct) (w : GraphAgentInstance)
    (hw : (partsOf axes_strong_byzantine familyGoal).instanceOk axes_strong_byzantine w)
    (hr : MobilityMatters.Graphs.Rooted w.start) (hn : w.team = w.n) (h8 : 8 ≤ w.n)
    (h : (P X w.team).agents = w.team) (e : Exec X w w.team)
    (htime : (timingOf axes_strong_byzantine.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes_strong_byzantine familyGoal).initialConf w (P X w.team) h)
    (hok : (partsOf axes_strong_byzantine familyGoal).execOk axes_strong_byzantine w h e) :
    ∃ T, T ≤ 1024 * w.n ^ 3 + 1024 ∧
      (∀ a b, a ∈ goodTeamOf (p := P X w.team) (w := w) →
        b ∈ goodTeamOf (p := P X w.team) (w := w) → a ≠ b → ePos e T a ≠ ePos e T b) ∧
      ∀ t, T ≤ t → ∀ a, a ∈ goodTeamOf (p := P X w.team) (w := w) →
        ePos e t a = ePos e T a := by
  obtain ⟨F, hF, hfol, hgood⟩ := faults_of_ok X w h e hok
  let C := mkCtx X w hw hr hn h8 h e htime h0 F hF hfol
  obtain ⟨T, hT, hd, hs⟩ := C.final hX
  exact ⟨T, hT, fun a b ha hb hab => hd a b (fun hc => hgood a hc ha) (fun hc => hgood b hc hb) hab,
    fun t ht a ha => hs t ht a (fun hc => hgood a hc ha)⟩

/-- The bound is a uniform time bound. -/
theorem sb_timeBound {X : TokenExplorer} (hX : X.Correct) (w : GraphAgentInstance)
    (hw : (partsOf axes_strong_byzantine familyGoal).instanceOk axes_strong_byzantine w)
    (hr : MobilityMatters.Graphs.Rooted w.start) (hn : w.team = w.n) (h8 : 8 ≤ w.n)
    (h : (P X w.team).agents = w.team) :
    (partsOf axes_strong_byzantine familyGoal).TimeBound axes_strong_byzantine
      ((partsOf axes_strong_byzantine familyGoal).uniformRun (axes := axes_strong_byzantine)
        (goal := familyGoal) (epochs := false) (sbAlg X) () w.team).1 w h
      (1024 * w.n ^ 3 + 1024) := by
  intro e htime h0 hok
  obtain ⟨T, hT, hd, hs⟩ := run_final hX w hw hr hn h8 h e htime h0 hok
  exact ⟨T, hT.trans (Nat.le_add_left _ _), hd, hs⟩

/-- The registers of the counted runs are bounded. -/
theorem sb_regBounded {X : TokenExplorer} (hX : X.Correct) (w : GraphAgentInstance)
    (hw : (partsOf axes_strong_byzantine familyGoal).instanceOk axes_strong_byzantine w)
    (hr : MobilityMatters.Graphs.Rooted w.start) (hn : w.team = w.n) (h8 : 8 ≤ w.n) :
    (partsOf axes_strong_byzantine familyGoal).RegBoundedOn axes_strong_byzantine w
      (P X w.team) := by
  obtain ⟨M, hM⟩ := reg_bound hX w (w.start ⟨0, w.hteam⟩)
    (tadj_of_connected w (hw.2.2.2.2.2.2.1 trivial))
  refine ⟨M, ?_⟩
  rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, hfol, -, hreg⟩, rfl⟩
  have ht : (timingOf axes_strong_byzantine.timing).predicate e.sched := by
    have hsch : (partsOf axes_strong_byzantine familyGoal).schedule e = e.sched := by
      simp [Parts.schedule, goalOf_live_false familyGoal (by decide)]
    rw [hsch] at htime; exact htime
  obtain ⟨F, hF, hfol', -⟩ := faults_of_ok X w h e hok
  let C := mkCtx X w hw hr hn h8 h e ht h0 F hF hfol'
  have := hM C rfl t i hfol
  change Nat.size r ≤ M
  rw [← hreg]
  exact this

/-- **Compilation**: a correct token explorer gives one uniform program of
`axes_strong_byzantine` that, on every admitted instance with a rooted start, `k = n` and
`n ≥ 8`, disperses the good agents within `1024 n³ + 1024` rounds (a uniform bound). -/
theorem sb_of_explorer (X : TokenExplorer) (hX : X.Correct) :
    ∃ alg : (partsOf axes_strong_byzantine familyGoal).UniformAlgo,
      ∀ w : GraphAgentInstance,
        (partsOf axes_strong_byzantine familyGoal).instanceOk axes_strong_byzantine w →
        MobilityMatters.Graphs.Rooted w.start → w.team = w.n → 8 ≤ w.n →
        (composeU axes_strong_byzantine familyGoal false
          (partsOf axes_strong_byzantine familyGoal)).Solves alg w ∧
        (composeU axes_strong_byzantine familyGoal false
          (partsOf axes_strong_byzantine familyGoal)).time alg w ≤ 1024 * w.n ^ 3 + 1024 ∧
        (composeU axes_strong_byzantine familyGoal false
          (partsOf axes_strong_byzantine familyGoal)).timeBounded alg w := by
  refine ⟨sbAlg X, fun w hw hr hn h8 => ?_⟩
  have hag : (P X w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hT := sb_timeBound hX w hw hr hn h8 hag
  refine ⟨?_, leastTime_le hag _ hT, ⟨hag, _, hT⟩⟩
  change (partsOf axes_strong_byzantine familyGoal).graphTask axes_strong_byzantine
    ((partsOf axes_strong_byzantine familyGoal).uniformRun (axes := axes_strong_byzantine)
      (goal := familyGoal) (epochs := false) (sbAlg X) () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent (sbProg X) (sbAlg X).2 w.team,
    sb_regBounded hX w hw hr hn h8⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨T, _, hd, hs⟩ := run_final hX w hw hr hn h8 h e htime h0 hok
  exact ⟨T, hd, hs⟩

end MobilityMatters.Survey.Dispersion.StrongByzTokenCompile
