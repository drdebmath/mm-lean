module

public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.Helpers19
public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

@[expose] public section

/-!
# compose the phases and handle the singleton

The phase embedding, the composed rule and the two simulation lemmas are also used by
`ButterflyCompose` (hub task 6434), which imports this file.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] Theorems 1–2 and §V-A/B | `triCert_of_phases` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleCompose

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

/-- Embed a phase light with its entry port, label and register intact. -/
def tagged {D : ℕ} (tag : Fin 3) (l : TMem 1 D) : TMem 3 D :=
  ⟨⟨l.mem.entry, tag⟩, l.label, l.reg⟩

/-- Recover the light seen by the standalone rule. -/
def projected {D : ℕ} (l : TMem 3 D) : TMem 1 D :=
  ⟨⟨l.mem.entry, 0⟩, l.label, l.reg⟩

/-- The phase tag of an embedded light is the `data` component of its memory, namely `tag`. -/
theorem tagged_data {D : ℕ} (tag : Fin 3) (l : TMem 1 D) :
    (tagged tag l).mem.data = tag := rfl

/-- Projecting an embedded light recovers the original phase light: `projected (tagged tag l) = l`. This holds because the tag component of a one-phase memory is a `Fin 1` and so is `0`. -/
theorem projected_tagged {D : ℕ} (tag : Fin 3) (l : TMem 1 D) :
    projected (tagged tag l) = l := by
  rcases l with ⟨⟨entry, data⟩, label, reg⟩
  have hd : data = 0 := Subsingleton.elim _ _
  subst data
  rfl

/-- Projecting the co-located lights of the tagged configuration gives the co-located lights of the untagged one, for every robot `i`: `(tCoLights pos (tagged tag ∘ lt) i).map projected = tCoLights pos lt i`. -/
theorem projected_coLights {n k D : ℕ} (pos : Fin k → Fin n)
    (lt : Fin k → TMem 1 D) (tag : Fin 3) (i : Fin k) :
    (tCoLights pos (fun j => tagged tag (lt j)) i).map projected = tCoLights pos lt i := by
  simp [tCoLights, Multiset.map_map, projected_tagged]

/-- A ready phase yields a register for the next phase. The final phase always continues. -/
def composedRule (rules : Fin 3 → TRule 1)
    (next : Fin 3 → ∀ D, TMem 1 D → Option ℕ) : TRule 3 :=
  fun D degree rev l others =>
    if degree = 0 then (l, .stay)
    else
      let tag := l.mem.data
      match next tag D (projected l) with
      | some reg => (tagged (tag + 1) (phaseLight D reg l.label), .stay)
      | none =>
        let result := rules tag D degree rev (projected l) (others.map projected)
        (tagged tag result.1, result.2)

/-- Initial light of the composed rule: phase tag `0`, wrapping the phase light with register `0` and no label. -/
def composedInit (D : ℕ) : TMem 3 D :=
  tagged 0 (phaseLight D 0 none)

/-- On the singleton the unchanged initial light represents the count zero. -/
def composedOut (out : ∀ D, TMem 1 D → Option ℕ) (D : ℕ)
    (l : TMem 3 D) : Option ℕ :=
  if l.mem.data = 2 then out D (projected l)
  else if l.mem.data = 0 ∧ l.reg = 0 then some 0 else none

open MobilityMatters.Assemble.GraphAgents in
/-- Positions and lights after `t` rounds when the standalone one-phase `rule` runs from `start` and `light` on the instance `w`. Each robot applies the rule to its degree, port reversal, light and co-located lights, moves by `tStepTo`, and keeps its label. -/
def phaseStates {w : GraphAgentInstance} {k : ℕ} (rule : TRule 1)
    (start : Fin k → Fin w.n) (light : Fin k → TMem 1 w.D) :
    ℕ → (Fin k → Fin w.n) × (Fin k → TMem 1 w.D)
  | 0 => (start, light)
  | t + 1 =>
    let (pos, lt) := phaseStates rule start light t
    let step := fun i => rule w.D (w.G.degree (pos i)) (w.G.rev (pos i)) (lt i)
      (tCoLights pos lt i)
    (fun i => tStepTo w.G (pos i) (step i).2,
      fun i => { (step i).1 with label := (lt i).label })

open MobilityMatters.Assemble.GraphAgents in
/-- Builds a `PhaseRun` for `phase` from the run `R` of a larger rule. It starts at positions `start` with phase lights holding the registers `reg` and the labels of `R`, and evolves by `phaseStates`. Labels and the connectivity and size facts are inherited from `R`. -/
def startPhase {ds : ℕ} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {w : GraphAgentInstance} {k : ℕ} (R : TRun ds rule init w k)
    (phase : TRule 1) (start : Fin k → Fin w.n) (reg : Fin k → ℕ) : PhaseRun phase w k where
  pos t := (phaseStates phase start (fun i => phaseLight w.D (reg i) (some (R.lab i))) t).1
  lt t := (phaseStates phase start (fun i => phaseLight w.D (reg i) (some (R.lab i))) t).2
  hstep := fun _ _ => ⟨rfl, rfl⟩
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 := fun _ => rfl
  hkn := R.hkn
  hconn := R.hconn

open MobilityMatters.Assemble.GraphAgents in
/-- Simulation of a phase by the composed rule. If at round `a` the composed run `R` has the positions and tagged lights of the phase run `P` at round 0, the graph has no node of degree zero, and the phase is not ready (`next tag` is `none`) at every round before `t`, then at round `a + t` the run `R` again agrees with `P` at round `t`: same positions and lights tagged by `tag`. -/
theorem simulatePhase {w : GraphAgentInstance} {k : ℕ}
    {rules : Fin 3 → TRule 1} {next : Fin 3 → ∀ D, TMem 1 D → Option ℕ}
    (R : TRun 3 (composedRule rules next) composedInit w k) (tag : Fin 3)
    (P : PhaseRun (rules tag) w k) (a : ℕ)
    (hdegree : ∀ v, w.G.degree v ≠ 0)
    (hp : R.pos a = P.pos 0)
    (hl : R.lt a = fun i => tagged tag (P.lt 0 i))
    (t : ℕ) (hready : ∀ s < t, ∀ i, next tag w.D (P.lt s i) = none) :
    R.pos (a + t) = P.pos t ∧ R.lt (a + t) = fun i => tagged tag (P.lt t i) := by
  induction t with
  | zero => exact ⟨hp, hl⟩
  | succ t ih =>
    obtain ⟨hpos, hlight⟩ := ih (fun s hs => hready s (by omega))
    have hstep := fun i => R.hstep (a + t) i
    have hsame (i : Fin k) :
        composedRule rules next w.D (w.G.degree (R.pos (a + t) i))
          (w.G.rev (R.pos (a + t) i)) (R.lt (a + t) i)
          (tCoLights (R.pos (a + t)) (R.lt (a + t)) i) =
        let result := rules tag w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
          (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)
        (tagged tag result.1, result.2) := by
      rw [hpos, hlight]
      simp [composedRule, hdegree, tagged_data, projected_coLights, projected_tagged,
        hready t (Nat.lt_succ_self t) i]
    constructor
    · funext i
      rw [Nat.add_succ, (hstep i).1, hsame i, hpos]
      exact (P.hstep t i).1.symm
    · funext i
      rw [Nat.add_succ, (hstep i).2, hsame i, hlight, (P.hstep t i).2]
      rfl

open MobilityMatters.Assemble.GraphAgents in
/-- Phase handoff. If all lights of `R` at round `t` are tagged by `tag` and every robot's phase light is ready with register `reg i`, then in one round nobody moves and each light becomes the next-tag light `phaseLight w.D (reg i) label`, with its label kept. Needs every degree to be nonzero. -/
theorem handoff {w : GraphAgentInstance} {k : ℕ}
    {rules : Fin 3 → TRule 1} {next : Fin 3 → ∀ D, TMem 1 D → Option ℕ}
    (R : TRun 3 (composedRule rules next) composedInit w k) (tag : Fin 3)
    {t : ℕ} {lt : Fin k → TMem 1 w.D} (reg : Fin k → ℕ)
    (hdegree : ∀ v, w.G.degree v ≠ 0)
    (hl : R.lt t = fun i => tagged tag (lt i))
    (hr : ∀ i, next tag w.D (lt i) = some (reg i)) :
    R.pos (t + 1) = R.pos t ∧
      R.lt (t + 1) = fun i => tagged (tag + 1) (phaseLight w.D (reg i) (lt i).label) := by
  have hs (i : Fin k) :
      composedRule rules next w.D (w.G.degree (R.pos t i))
        (w.G.rev (R.pos t i)) (R.lt t i) (tCoLights (R.pos t) (R.lt t) i) =
      (tagged (tag + 1) (phaseLight w.D (reg i) (lt i).label), .stay) := by
    rw [hl]
    simp [composedRule, hdegree, tagged_data, projected_tagged, hr]
    rfl
  constructor
  · funext i
    rw [(R.hstep t i).1, hs i]
    rfl
  · funext i
    rw [(R.hstep t i).2, hs i, hl]
    rfl

open MobilityMatters.Assemble.GraphAgents in
/-- In a connected graph with at least two nodes every node has nonzero degree. Any node has a walk to a different node, and its first edge uses a port. -/
theorem degree_nonzero {w : GraphAgentInstance} (hc : w.H.Connected)
    (hn : 2 ≤ w.n) (v : Fin w.n) : w.G.degree v ≠ 0 := by
  let u : Fin w.n := ⟨0, by omega⟩
  let z : Fin w.n := ⟨1, by omega⟩
  have huz : u ≠ z := by
    intro h
    have := congrArg Fin.val h
    simp [u, z] at this
  have firstPort : ∀ {a b}, w.H.Walk a b → a ≠ b → w.G.degree a ≠ 0 := by
    intro a b walk
    cases walk with
    | nil => exact fun h => (h rfl).elim
    | cons edge _ =>
      obtain ⟨p, hp, _⟩ := (w.compat _ _).mp edge
      exact fun _ hz => by omega
  by_cases h : v = u
  · obtain ⟨walk⟩ := hc.preconnected v z
    exact firstPort walk (h ▸ huz)
  · obtain ⟨walk⟩ := hc.preconnected v u
    exact firstPort walk h

open MobilityMatters.Assemble.GraphAgents in
/-- On an instance with a single node, every node has degree zero. A port would give a neighbour different from the node itself, which is impossible. -/
theorem singleton_degree {w : GraphAgentInstance} (hn : w.n = 1)
    (v : Fin w.n) : w.G.degree v = 0 := by
  by_contra h
  have hd : w.G.degree v ≤ w.D := w.G.degree_le v
  let p : Fin w.D := ⟨0, by omega⟩
  have ha : w.H.Adj v (w.G.nbr v p) := (w.compat _ _).mpr ⟨p, by change 0 < _; omega, rfl⟩
  have hv : v = w.G.nbr v p := by
    apply Fin.ext
    have h₁ := v.isLt
    have h₂ := (w.G.nbr v p).isLt
    omega
  exact (w.H.ne_of_adj ha) hv

open MobilityMatters.Assemble.GraphAgents in
/-- On an instance with a single node, the number of triangles at any node is zero, since a triangle needs three nodes. -/
theorem singleton_triangles {w : GraphAgentInstance} (hn : w.n = 1)
    (v : Fin w.n) : (letI := w.hAdj; Specs.trianglesAt w.H v) = 0 := by
  classical
  simp only [Specs.trianglesAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    SimpleGraph.mem_cliqueFinset_iff]
  intro s hs _
  have hcard := hs.2
  have hle := Finset.card_le_univ s
  simp only [Fintype.card_fin] at hle
  omega

/-- The three phase certificates and the ordered-pair identity imply the full run certificate. -/
theorem triCert_of_phases :
    (∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      SetupCert rule ready C) →
    (∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option (ℕ × ℕ)) (C : ℕ),
      DiscoveryCert rule ready C) →
    (∃ (rule : TRule 1) (out : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      CountingCert rule out C) →
    TrianglePairFormula →
    ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
      (out : ∀ D, TMem ds D → Option ℕ) (C : ℕ), TriCert ds rule init out C := by
  rintro ⟨setup, sr, Cs, hs⟩ ⟨discovery, dr, Cd, hd⟩ ⟨counting, out, Cc, hc⟩ pairs
  let rules : Fin 3 → TRule 1 := fun tag =>
    if tag = 0 then setup else if tag = 1 then discovery else counting
  let next : Fin 3 → ∀ D, TMem 1 D → Option ℕ := fun tag D lt =>
    if tag = 0 then sr D lt else if tag = 1 then (dr D lt).map (fun p => Nat.pair p.1 p.2)
    else none
  let C := Cs + Cd + Cc + 2
  refine ⟨3, by decide, composedRule rules next, composedInit, composedOut out, C, ?_⟩
  intro w k R
  by_cases hn : w.n = 1
  · have hlight (t : ℕ) (i : Fin k) : R.lt t i = R.lt 0 i := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [(R.hstep t i).2]
        simpa only [composedRule, singleton_degree hn, ite_eq_left, Prod.fst] using ih
    refine ⟨?_, ?_, 0, Nat.zero_le _, ?_, ?_⟩
    · intro t i
      simp [hlight, R.hlt0, composedInit, tagged, phaseLight]
    · intro _ t i
      rw [hlight, R.hlt0]
    · intro v
      have hk := R.hkn
      let i : Fin k := ⟨0, by omega⟩
      refine ⟨i, Fin.ext ?_⟩
      have h₁ := (R.pos 0 i).isLt
      have h₂ := v.isLt
      omega
    · intro i
      rw [singleton_triangles hn, R.hlt0]
      rfl
  have hn₂ : 2 ≤ w.n := by
    obtain ⟨v⟩ := R.hconn.nonempty
    have := v.isLt
    omega
  have hdeg := degree_nonzero R.hconn hn₂
  let S := startPhase R (rules 0) (R.pos 0) (fun _ => 0)
  have hS : SetupCert (rules 0) sr Cs := hs
  obtain ⟨bs, s, hsTime, B, hB, hbij, hsBefore, hsReady⟩ :=
    hS w k S hn₂ (fun _ => rfl)
  have simS (t : ℕ) (ht : t ≤ s) :=
    simulatePhase R 0 S 0 hdeg rfl (funext fun i => R.hlt0 i) t
      (fun u hu i => hsBefore u (by omega) i)
  have atS := simS s (Nat.le_refl s)
  simp only [Nat.zero_add] at atS
  have passS := handoff R 0 (fun _ => B) hdeg atS.2 hsReady
  let a := s + 1
  let Dsc := startPhase R (rules 1) (S.pos s) (fun _ => B)
  have hD : DiscoveryCert (rules 1) dr Cd := hd
  obtain ⟨bd, d, hdTime, hdBefore, hdReady⟩ :=
    hD w k Dsc B hn₂ hB hbij (fun _ => rfl)
  have simD (t : ℕ) (ht : t ≤ d) :=
    simulatePhase R 1 Dsc a hdeg (passS.1.trans atS.1)
      (passS.2.trans (funext fun i => by rw [phaseRun_label S s i]; rfl)) t
      (fun u hu i => by
        change (dr w.D (Dsc.lt u i)).map _ = none
        rw [hdBefore u (by omega) i]; rfl)
  have atD := simD d (Nat.le_refl d)
  let b := a + d + 1
  let packed := fun i => Nat.pair B (packLabels B (neighbourLabels w (S.pos s) R.lab i))
  have passD := handoff R 1 packed hdeg atD.2 (fun i => by
    change (dr w.D (Dsc.lt d i)).map _ = some (packed i)
    rw [(hdReady i).2]; rfl)
  let T := startPhase R (rules 2) (S.pos s) packed
  have hT : CountingCert (rules 2) out Cc := hc
  obtain ⟨bt, r, htTime, htReady⟩ :=
    hT w k T B hn₂ hB hbij (fun _ => rfl)
  have simT (t : ℕ) :=
    simulatePhase R 2 T b hdeg
      (passD.1.trans (atD.1.trans (funext fun i => (hdReady i).1)))
      (passD.2.trans (funext fun i => by rw [phaseRun_label Dsc d i]; rfl)) t
      (fun _ _ _ => rfl)
  have memLe (c : ℕ) (hle : c ≤ C) :
      c * (w.D * Nat.log2 w.n) + c ≤ C * (w.D * Nat.log2 w.n) + C :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hle) hle
  refine ⟨?_, fun h => (hn h).elim, b + r, ?_, ?_, ?_⟩
  · intro t i
    by_cases hts : t ≤ s
    · have e := congrFun (simS t hts).2 i
      rw [Nat.zero_add] at e
      rw [e]
      exact (bs t i).trans (memLe Cs (by dsimp [C]; omega))
    by_cases htd : t ≤ a + d
    · have e := congrFun (simD (t - a) (by omega)).2 i
      rw [show a + (t - a) = t by dsimp [a]; omega] at e
      rw [e]
      exact (bd (t - a) i).trans (memLe Cd (by dsimp [C]; omega))
    · have e := congrFun (simT (t - b)).2 i
      rw [show b + (t - b) = t by dsimp [b]; omega] at e
      rw [e]
      exact (bt (t - b) i).trans (memLe Cc (by dsimp [C]; omega))
  · dsimp [b, a, C]
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  · intro v
    obtain ⟨i, hi⟩ := hbij.2 v
    refine ⟨i, ?_⟩
    rw [(simT r).1, (htReady r (Nat.le_refl r) i).1]
    exact hi
  · intro i
    rw [(simT r).1, congrFun (simT r).2 i]
    change out w.D (projected (tagged 2 (T.lt r i))) = _
    rw [projected_tagged, (htReady r (Nat.le_refl r) i).2,
      (htReady r (Nat.le_refl r) i).1, pairs w k (T.pos 0) T.lab hbij T.hlab i]

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleCompose
