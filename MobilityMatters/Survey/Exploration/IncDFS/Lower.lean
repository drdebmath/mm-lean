module

public import MobilityMatters.Survey.Exploration.IncDFS.CCC
public import MobilityMatters.Survey.Exploration.TreesPerpetualLower

@[expose] public section

/-!
# Rows 50 and 51: `Ω(D log Δ)` bits on cube-connected cycles ([Fraigniaud2005Automaton] Thm 4, Cor. 5)

The model admits teams of every size `k`.  On `CCC(2m)` (cubic, ports an edge colouring) put the
`k` agents at node `0`.  A program of the model is silent (communication `none`), so co-located
clones see the same view -- degree `3`, arrival map the identity, an empty board, `k` agents, their
own memory -- and stay clones (`round_const`, `run_const`): the synchronous run of **any** program
has the (state, light) sequence `U p` (`run_U`), the same on every `CCC`, and the walk is driven
by the fixed actions `actU p` (`run_pos`).

* `trap` (`Graphs/CubeConnectedCycles.lean`): if the actions are periodic from `a` with period `L`,
  the walk on `CCC(2m)` takes at most `a + 4mL + 1` positions (a move is `(x, i) ↦ (x xor F(i), π(i))`, so twice a period whose
  cycle position recurs brings the walk back);
* `U_inj`: a solver never repeats its (state, light) -- else a large `CCC` is a trap;
* `ccc_usedMemory_ge`: up to the first coverage the `n = 2^{2m} · 2m` rounds carry pairwise
  distinct memories, so `n ≤ |usedMemory| · 2^{registerBits}` and `2m ≤ bits` (`ccc_bits_ge`);
* `D ≤ 8m`, `log₂ 3 = 1`: `D · log₂ Δ ≤ 4 · bits + 4` (row 50); with row 1, row 51.
-/

namespace MobilityMatters.Survey.Exploration.IncDFS.Lower

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Schedule
open MobilityMatters.Problems
open MobilityMatters.Survey.Exploration.IncDFS.CCC
open Function

variable (p : GraphAgentProgram)

/-- The view (memories of the others forgotten) of an agent of a team of clones on a cubic
edge-coloured instance: degree `3`, arrival map the identity, an empty board, `k` agents at
the node. -/
def snapC (L : p.Mem 3) : AgentSnap (Fin p.agents) (p.Mem 3) (Fin 3) ℕ ℕ :=
  ⟨L.mem.entry, 3, fun q => q, L, fun _ => none, 0, p.agents, none⟩

/-- The (state, light) sequence. -/
noncomputable def U : ℕ → p.stateType × p.Mem 3
  | 0 => (p.init, ⟨(p.initLight 3).mem, none, (p.initLight 3).reg⟩)
  | t + 1 => ((p.computeFixed 3 (U t).1 (snapC p (U t).2)).1,
      (p.computeFixed 3 (U t).1 (snapC p (U t).2)).2.1)

/-- The actions. -/
noncomputable def actU (t : ℕ) : AgentAct (Fin 3) :=
  (p.computeFixed 3 (U p t).1 (snapC p (U p t).2)).2.2

/-- One step of the (state, light) sequence: `U p (t + 1)` is the state and light
produced by `p.computeFixed` at degree `3` from the state `(U p t).1` on the clone
view `snapC p (U p t).2`. No hypothesis is needed; this is the defining equation
of `U`. -/
theorem U_succ (t : ℕ) : U p (t + 1) = ((p.computeFixed 3 (U p t).1 (snapC p (U p t).2)).1,
    (p.computeFixed 3 (U p t).1 (snapC p (U p t).2)).2.1) := rfl

/-- A silent program computes on the view with the others forgotten. -/
theorem computeFixed_forget (hsil : p.Silent) (D : ℕ) (s : Fin p.states)
    (v : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ) :
    p.computeFixed D s v = p.computeFixed D s (forgetOthers v) := by
  unfold GraphAgentProgram.computeFixed
  rw [hsil D s v]
  rfl

section run

variable {m : ℕ} (hm : 2 ≤ m) (hsil : p.Silent)

/-- The synchronous run on `CCC(2m)`, all agents of the team at node `0`. -/
noncomputable abbrev runC (t : ℕ) : GraphAgentConf (cccInst hm p.agents p.hagents) p :=
  graphAgentRun (cccInst hm p.agents p.hagents) p
    ((partsOf axes_perpetual familyGoal).initialConf (cccInst hm p.agents p.hagents) p rfl) t

/-- Agent `0`. -/
def i0 : Fin p.agents := ⟨0, p.hagents⟩

/-- One round of a clone. -/
noncomputable def cl (X : (Fin (Fintype.card (Node m)) × p.Mem 3) × p.stateType) :
    (Fin (Fintype.card (Node m)) × p.Mem 3) × p.stateType :=
  ((eqv m (sig (p.computeFixed 3 X.2 (snapC p X.1.2)).2.2 ((eqv m).symm X.1.1)),
    (p.computeFixed 3 X.2 (snapC p X.1.2)).2.1), (p.computeFixed 3 X.2 (snapC p X.1.2)).1)

/-- The view of an agent among clones, the others forgotten. -/
theorem forget_look (X : (Fin (Fintype.card (Node m)) × p.Mem 3) × p.stateType)
    (j : Fin p.agents) :
    forgetOthers ((graphAgentSystem (cccInst hm p.agents p.hagents) p).look ⟨fun _ => 0, ()⟩
      (fun _ => X.1) j : AgentSnap (Fin p.agents) (p.Mem 3) (Fin 3) ℕ ℕ) = snapC p X.1.2 := by
  have hextra : ((graphAgentSystem (cccInst hm p.agents p.hagents) p).look ⟨fun _ => 0, ()⟩
      (fun _ => X.1) j : AgentSnap (Fin p.agents) (p.Mem 3) (Fin 3) ℕ ℕ).extra = p.agents := by
    simp only [graphAgentSystem, labelledAgentSystem]
    simp
  have e : forgetOthers ((graphAgentSystem (cccInst hm p.agents p.hagents) p).look
      ⟨fun _ => 0, ()⟩ (fun _ => X.1) j : AgentSnap (Fin p.agents) (p.Mem 3) (Fin 3) ℕ ℕ) =
      AgentSnap.mk X.1.2.mem.entry 3 (fun q => q) X.1.2 (fun _ => none) 0
      ((graphAgentSystem (cccInst hm p.agents p.hagents) p).look ⟨fun _ => 0, ()⟩
        (fun _ => X.1) j : AgentSnap (Fin p.agents) (p.Mem 3) (Fin 3) ℕ ℕ).extra none := by
    -- every port of `CCC` is valid (degree `3`, `D = 3`), so the arrival map is the identity
    have harr : ((graphAgentSystem (cccInst hm p.agents p.hagents) p).look ⟨fun _ => 0, ()⟩
        (fun _ => X.1) j : AgentSnap (Fin p.agents) (p.Mem 3) (Fin 3) ℕ ℕ).arrival =
        fun q => q := by
      funext q
      exact (ite_eq_left (show q.val < 3 from q.isLt)).trans rfl
    unfold forgetOthers
    rw [harr]
    rfl
  rw [e, hextra]
  rfl

include hsil in
/-- **Clones stay clones**: a round from a configuration of clones. -/
theorem round_const (X : (Fin (Fintype.card (Node m)) × p.Mem 3) × p.stateType) :
    graphAgentRound (cccInst hm p.agents p.hagents) p (fun _ => X) = fun _ => cl p X := by
  funext j
  show Common.step _ _ Set.univ _ _ j = _
  unfold Common.step
  simp only [Set.mem_univ]
  have hc : (p.toAlgorithm (cccInst hm p.agents p.hagents)).compute X.2
      ((graphAgentSystem (cccInst hm p.agents p.hagents) p).look ⟨fun _ => 0, ()⟩
        (fun _ => X.1) j) = p.computeFixed 3 X.2 (snapC p X.1.2) := by
    show p.computeFixed 3 X.2 _ = _
    refine (computeFixed_forget p hsil 3 X.2 _).trans ?_
    exact congrArg _ (forget_look p hm X j)
  rw [hc]
  unfold cl
  generalize (p.computeFixed 3 X.2 (snapC p X.1.2)) = o
  obtain ⟨s, L, a⟩ := o
  cases a with
  | stay => simp [sig]; rfl
  | leave q =>
    simp only
    exact Prod.ext (Prod.ext (ite_eq_left (show q.val < 3 from q.isLt)) rfl) rfl
  | terminate => simp [sig]; rfl

include hsil in
/-- A round from clones. -/
theorem round_clones (c : GraphAgentConf (cccInst hm p.agents p.hagents) p)
    (hc : ∀ j, c j = c (i0 p)) (j : Fin p.agents) :
    graphAgentRound (cccInst hm p.agents p.hagents) p c j = cl p (c (i0 p)) := by
  have e : c = fun _ => c (i0 p) := funext hc
  rw [e]
  exact congrFun (round_const p hm hsil (c (i0 p))) j

include hsil in
/-- The run is a run of clones. -/
theorem run_const : ∀ t j, runC p hm t j = runC p hm t (i0 p) := by
  intro t
  induction t with
  | zero => intro j; rfl
  | succ t ih =>
    intro j
    show graphAgentRound _ p (runC p hm t) j = graphAgentRound _ p (runC p hm t) (i0 p)
    rw [round_clones p hm hsil _ ih, round_clones p hm hsil _ ih]

include hsil in
/-- One round of the synchronous run, seen at agent `i0 p`: under `hm : 2 ≤ m` and
`hsil : p.Silent`, the configuration at time `t + 1` is `cl p` applied to agent
`i0 p`'s configuration at time `t`, since all agents are clones. -/
theorem runC_succ' (t : ℕ) : runC p hm (t + 1) (i0 p) = cl p (runC p hm t (i0 p)) :=
  round_clones p hm hsil _ (run_const p hm hsil t) _

include hsil in
/-- **The run follows `U`.** -/
theorem run_U : ∀ t, ((runC p hm t (i0 p)).2, (runC p hm t (i0 p)).1.2) = U p t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runC_succ' p hm hsil, U_succ]
    have h1 : (runC p hm t (i0 p)).2 = (U p t).1 := congrArg Prod.fst ih
    have h2 : (runC p hm t (i0 p)).1.2 = (U p t).2 := congrArg Prod.snd ih
    unfold cl
    rw [h1, h2]
    rfl

include hsil in
/-- **The node moves by `actU`.** -/
theorem run_pos (t : ℕ) : (eqv m).symm (runC p hm (t + 1) (i0 p)).1.1 =
    sig (actU p t) ((eqv m).symm (runC p hm t (i0 p)).1.1) := by
  rw [runC_succ' p hm hsil]
  have ih := run_U p hm hsil t
  have h1 : (runC p hm t (i0 p)).2 = (U p t).1 := congrArg Prod.fst ih
  have h2 : (runC p hm t (i0 p)).1.2 = (U p t).2 := congrArg Prod.snd ih
  unfold cl actU
  rw [h1, h2]
  simp

end run

/-! ## No repeated state -/

/-- Equal values of `U` propagate forward: if `U p a = U p b`, then
`U p (a + t) = U p (b + t)` for every `t`, by induction on `t` using `U_succ`. -/
theorem U_shift (a b : ℕ) (h : U p a = U p b) : ∀ t, U p (a + t) = U p (b + t) := by
  intro t
  induction t with
  | zero => simpa using h
  | succ t ih => rw [← Nat.add_assoc, ← Nat.add_assoc, U_succ, U_succ, ih]

/-- Equal values of `U` give equal shifted actions: if `U p a = U p b`, then
`actU p (a + t) = actU p (b + t)` for every `t`, since `actU` is read off `U`. -/
theorem actU_shift (a b : ℕ) (h : U p a = U p b) (t : ℕ) : actU p (a + t) = actU p (b + t) := by
  unfold actU; rw [U_shift p a b h t]

/-- **A solver never repeats its state**: else its walk is eventually periodic, and a large
`CCC` is a trap. -/
theorem no_rep (hsil : p.Silent)
    (hexp : ∀ m (hm : 2 ≤ m), ∀ v, ∃ t, (runC p hm t (i0 p)).1.1 = v)
    (a b : ℕ) (hlt : a < b) (hab : U p a = U p b) : False := by
  set L := b - a
  set m := a + L + 2
  have hm : 2 ≤ m := by omega
  have hper : ∀ t, a ≤ t → actU p (t + L) = actU p t := by
    intro t ht
    have := actU_shift p a b hab (t - a)
    rw [show a + (t - a) = t by omega, show b + (t - a) = t + L by omega] at this
    exact this.symm
  set z : ℕ → Node m := fun t => (eqv m).symm (runC p hm t (i0 p)).1.1
  have hz : ∀ t, z (t + 1) = sig (actU p t) (z t) := fun t => run_pos p hm hsil t
  obtain ⟨y, hy⟩ := trap_misses (actU p) z hz a L (by omega) hper le_rfl
  obtain ⟨t, ht⟩ := hexp m hm (eqv m y)
  exact hy t (by show (eqv m).symm (runC p hm t (i0 p)).1.1 = y; rw [ht]; simp)

/-- The (state, light) sequence of a silent solver never repeats: under
`hsil : p.Silent` and `hexp`, which says agent `i0 p` visits every node `v` at
some time on every `CCC(2m)` with `2 ≤ m`, `U p` is injective. A repetition at
distinct times would make the walk eventually periodic and trap a large `CCC`,
contradicting `hexp`. -/
theorem U_inj (hsil : p.Silent)
    (hexp : ∀ m (hm : 2 ≤ m), ∀ v, ∃ t, (runC p hm t (i0 p)).1.1 = v) : Injective (U p) := by
  intro a b hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact no_rep p hsil hexp a b h hab
  · exact no_rep p hsil hexp b a h hab.symm

/-! ## The lower bound on `CCC(2m)` -/

/-- Extensionality for `GraphAgentMem`: two memories `x` and `y` with the same
entry port (`h1`), data (`h2`), label (`h3`) and register (`h4`) are equal. -/
theorem light_eq {d D : ℕ} {R : Type} (x y : GraphAgentMem d D R)
    (h1 : x.mem.entry = y.mem.entry) (h2 : x.mem.data = y.mem.data) (h3 : x.label = y.label)
    (h4 : x.reg = y.reg) : x = y := TreesPerpetualLower.light_ext x y h1 h2 h3 h4

theorem label_U (t : ℕ) : (U p t).2.label = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [U_succ]; simp only [GraphAgentProgram.computeFixed]; exact ih

/-! ## The bound on `CCC(2m)` and the rows -/

section diamLower

/-! ### The diameter of `CCC(2m)` is at least `2m` (for the `Θ` row read with growth in the
bound, 12 Nov 2026) -/

variable {m : ℕ}

/-- The number of set bits of a word. -/
def ones (x : Fin (2 * m) → Bool) : ℕ := (Finset.univ.filter (fun i => x i = true)).card

theorem ones_flip_le (x : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    ones (CCC.flip x i) ≤ ones x + 1 := by
  unfold ones
  calc (Finset.univ.filter (fun j => CCC.flip x i j = true)).card
      ≤ (insert i (Finset.univ.filter (fun j => x j = true))).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          simpa [CCC.flip, Function.update_of_ne hji] using hj
    _ ≤ _ := Finset.card_insert_le _ _

/-- **One edge changes the number of set bits by at most one.** -/
theorem ones_adj (hm : 2 ≤ m) {a b : Fin (Fintype.card (Node m))} (h : (cccH hm).Adj a b) :
    ones ((eqv m).symm b).1 ≤ ones ((eqv m).symm a).1 + 1 := by
  obtain ⟨q, hq⟩ := h
  rw [← hq]
  unfold nbrC
  split_ifs
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact ones_flip_le _ _

theorem ones_walk (hm : 2 ≤ m) : ∀ {a b : Fin (Fintype.card (Node m))} (w : (cccH hm).Walk a b),
    ones ((eqv m).symm b).1 ≤ ones ((eqv m).symm a).1 + w.length
  | _, _, .nil => by simp
  | _, _, .cons h w => by
    have h1 := ones_adj hm h
    have h2 := ones_walk hm w
    rw [SimpleGraph.Walk.length_cons]; omega

/-- **The diameter of `CCC(2m)` is at least `2m`**: the words `0…0` and `1…1` are `2m` flips
apart. -/
theorem ccc_diam_ge (hm : 2 ≤ m) : 2 * m ≤ graphDiameter (cccH hm) := by
  set u := eqv m ((fun _ => false), (⟨0, by omega⟩ : Fin (2 * m)))
  set v := eqv m ((fun _ => true), (⟨0, by omega⟩ : Fin (2 * m)))
  obtain ⟨w, hw⟩ := (ccc_connected hm).exists_walk_length_eq_dist u v
  have h1 := ones_walk hm w
  have hu : ones ((eqv m).symm u).1 = 0 := by simp [u, ones]
  have hv : ones ((eqv m).symm v).1 = 2 * m := by simp [v, ones]
  have h2 := dist_le_graphDiameter (ccc_connected hm) u v
  omega

end diamLower

section bound

variable (alg : model_perpetual.Algo)

/-- The program of an algorithm of the model is silent (communication `none`). -/
theorem alg_silent : alg.1.program.Silent := alg.2 rfl

/-- The synchronous execution on `CCC(2m)`. -/
noncomputable abbrev execC {m : ℕ} (hm : 2 ≤ m) :=
  (graphAgentExecution (cccInst hm alg.1.program.agents alg.1.program.hagents) alg.1.program
    ((partsOf axes_perpetual familyGoal).initialConf (cccInst hm alg.1.program.agents alg.1.program.hagents)
      alg.1.program rfl)).toRelaxed

theorem execC_timing {m : ℕ} (hm : 2 ≤ m) :
    (timingOf axes_perpetual.timing).predicate (execC alg hm).sched := by
  have : Nonempty (Fin alg.1.program.agents) := ⟨⟨0, alg.1.program.hagents⟩⟩
  exact (IsFSync.isSSync (fun _ => rfl)).2

theorem execC_ok {m : ℕ} (hm : 2 ≤ m) :
    (partsOf axes_perpetual familyGoal).execOk axes_perpetual (cccInst hm alg.1.program.agents alg.1.program.hagents)
      rfl (execC alg hm) :=
  ⟨⟨∅, AtMostFaulty.empty _, fun t i _ => Execution.noFaults _ t i,
    fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩,
      fun _ t v => rfl,
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- A solver explores `CCC(2m)` in the synchronous run. -/
theorem ccc_explores {m : ℕ} (hm : 2 ≤ m)
    (hsol : model_perpetual.Solves alg (cccInst hm alg.1.program.agents alg.1.program.hagents)) :
    ∀ v, ∃ t, (runC alg.1.program hm t (i0 alg.1.program)).1.1 = v := by
  have hread := hsol.2.2.2.2 rfl (execC alg hm) (execC_timing alg hm) rfl (execC_ok alg hm)
  change ExplorePerpetual (fun s => ((execC alg hm).conf s ⟨0, _⟩).1.1) at hread
  exact hread

/-- **Counting on `CCC(2m)`**: a program whose (state, light) sequence never repeats takes, up to
the first coverage, at least `n` memory values (control and register). -/
theorem ccc_usedMemory_ge {m : ℕ} (hm : 2 ≤ m) (hinj : Injective (U alg.1.program))
    (hsol : model_perpetual.Solves alg (cccInst hm alg.1.program.agents alg.1.program.hagents)) :
    Fintype.card (Node m) ≤
      ((partsOf axes_perpetual familyGoal).usedMemory axes_perpetual (cccInst hm alg.1.program.agents alg.1.program.hagents)
        alg.1.program).card *
      2 ^ (partsOf axes_perpetual familyGoal).registerBits axes_perpetual
        (cccInst hm alg.1.program.agents alg.1.program.hagents) alg.1.program := by
  classical
  set p := alg.1.program with hp
  set w := cccInst hm p.agents p.hagents with hw
  set E := execC alg hm
  have hT := execC_timing alg hm
  have hok := execC_ok alg hm
  let pos : ℕ → Fin w.n := fun t => (runC p hm t (i0 p)).1.1
  have hvisit : ∀ v, ∃ t, pos t = v := ccc_explores alg hm hsol
  have hcov : ∃ T, Problems.CoversBy pos T := by
    choose f hf using hvisit
    exact ⟨Finset.univ.sup f, fun v => ⟨f v, Finset.le_sup (Finset.mem_univ v), hf v⟩⟩
  set T := Nat.find hcov
  have hTc : Problems.CoversBy pos T := Nat.find_spec hcov
  have hbefore : ∀ u < T, ¬ Problems.CoversBy pos u := fun u hu => Nat.find_min hcov hu
  -- every node is visited by round `T`
  have hn : Fintype.card (Node m) ≤ T + 1 := by
    have hsub : (Finset.univ : Finset (Fin w.n)) ⊆ (Finset.range (T + 1)).image pos := by
      intro v _
      obtain ⟨t, ht, hv⟩ := hTc v
      exact Finset.mem_image.2 ⟨t, Finset.mem_range.2 (by omega), hv⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : Fintype.card (Node m) = (Finset.univ : Finset (Fin w.n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; rfl
    rw [Finset.card_range] at h1
    rw [h2]; exact h1
  -- the rounds up to `T` are measured
  have hhor : ∀ t ≤ T, (partsOf axes_perpetual familyGoal).memoryHorizon E t :=
    fun t ht _ u hu => hbefore u (by omega)
  set B := (partsOf axes_perpetual familyGoal).registerBits axes_perpetual w p
  have hsched : (timingOf axes_perpetual.timing).predicate
      ((partsOf axes_perpetual familyGoal).schedule E) := hT
  have hreg : ∀ t ≤ T, p.regBits (runC p hm t (i0 p)).1.2.reg ≤ B := fun t ht =>
    le_csSup (show (partsOf axes_perpetual familyGoal).RegBoundedOn axes_perpetual w p from hsol.2.1.2)
      ⟨_, ⟨rfl, E, t, i0 p, hsched, rfl, hok, fun s _ => Execution.noFaults _ s (i0 p), hhor t ht, rfl⟩, rfl⟩
  have hlt : ∀ t ≤ T, regCode p.usesReg (runC p hm t (i0 p)).1.2.reg < 2 ^ B :=
    fun t ht => Nat.size_le.mp (hreg t ht)
  let val : ℕ → (Fin p.states × Fin p.dataStates × Option (Fin w.D)) × ℕ := fun t =>
    (((runC p hm t (i0 p)).2, (runC p hm t (i0 p)).1.2.mem.data,
      (runC p hm t (i0 p)).1.2.mem.entry), regCode p.usesReg (runC p hm t (i0 p)).1.2.reg)
  have hmem : ∀ t ∈ Finset.range (T + 1),
      val t ∈ (partsOf axes_perpetual familyGoal).usedMemory axes_perpetual w p ×ˢ Finset.range (2 ^ B) := by
    intro t ht
    have ht' : t ≤ T := by have := Finset.mem_range.1 ht; omega
    simp only [Finset.mem_product, Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨⟨rfl, E, t, i0 p, hT, rfl, hok, hhor t ht', rfl⟩, hlt t ht'⟩
  have hinjOn : Set.InjOn val (Finset.range (T + 1) : Set ℕ) := by
    intro a _ b _ hab
    apply hinj
    rw [← run_U p hm (alg_silent alg) a, ← run_U p hm (alg_silent alg) b]
    have hst := congrArg (fun x => x.1.1) hab
    have hdat := congrArg (fun x => x.1.2.1) hab
    have hent := congrArg (fun x => x.1.2.2) hab
    have hrc := congrArg (fun x => x.2) hab
    simp only [val] at hst hdat hent hrc
    have hla : (runC p hm a (i0 p)).1.2.label = none := by
      rw [show (runC p hm a (i0 p)).1.2 = (U p a).2 from
        congrArg Prod.snd (run_U p hm (alg_silent alg) a)]
      exact label_U p a
    have hlb : (runC p hm b (i0 p)).1.2.label = none := by
      rw [show (runC p hm b (i0 p)).1.2 = (U p b).2 from
        congrArg Prod.snd (run_U p hm (alg_silent alg) b)]
      exact label_U p b
    exact Prod.ext hst (light_eq _ _ hent hdat (hla.trans hlb.symm) (regCode_injective _ hrc))
  have hc := Finset.card_le_card_of_injOn val hmem hinjOn
  rw [Finset.card_range, Finset.card_product, Finset.card_range] at hc
  exact hn.trans hc

/-- **The bound on `CCC(2m)`**: a solver of every admitted instance uses at least `2m` bits on
`CCC(2m)`. -/
theorem ccc_bits_ge (hsol : ∀ w, model_perpetual.admits alg w → model_perpetual.Solves alg w)
    {m : ℕ} (hm : 2 ≤ m) :
    2 * m ≤ model_perpetual.bits alg (cccInst hm alg.1.program.agents alg.1.program.hagents) := by
  have hexp : ∀ m' (hm' : 2 ≤ m'), ∀ v, ∃ t,
      (runC alg.1.program hm' t (i0 alg.1.program)).1.1 = v :=
    fun m' hm' => ccc_explores alg hm' (hsol _ ⟨rfl, cccInst_ok hm' _ _⟩)
  have hinj := U_inj alg.1.program (alg_silent alg) hexp
  have hge := ccc_usedMemory_ge alg hm hinj (hsol _ ⟨rfl, cccInst_ok hm _ _⟩)
  change 2 * m ≤ Nat.clog 2
    ((partsOf axes_perpetual familyGoal).usedMemory axes_perpetual (cccInst hm alg.1.program.agents alg.1.program.hagents)
      alg.1.program).card + (partsOf axes_perpetual familyGoal).registerBits axes_perpetual
        (cccInst hm alg.1.program.agents alg.1.program.hagents) alg.1.program
  set A := ((partsOf axes_perpetual familyGoal).usedMemory axes_perpetual
    (cccInst hm alg.1.program.agents alg.1.program.hagents) alg.1.program).card
  set B := (partsOf axes_perpetual familyGoal).registerBits axes_perpetual
    (cccInst hm alg.1.program.agents alg.1.program.hagents) alg.1.program
  have hle : 2 ^ (2 * m) ≤ 2 ^ (Nat.clog 2 A + B) := by
    calc 2 ^ (2 * m) ≤ 2 ^ (2 * m) * (2 * m) := Nat.le_mul_of_pos_right _ (by omega)
      _ = Fintype.card (Node m) := (card_node m).symm
      _ ≤ A * 2 ^ B := hge
      _ ≤ 2 ^ Nat.clog 2 A * 2 ^ B := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) A)
      _ = 2 ^ (Nat.clog 2 A + B) := (pow_add 2 _ _).symm
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hle

theorem log2_three : Nat.log2 3 = 1 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

/-- **Row 50** (`obligation_lb_Fraigniaud2005Automaton_perpetual_0`, [Fraigniaud2005Automaton]
Theorem 4 / Corollary 5 in the form `Ω(D log Δ)`), in the generated model `model_perpetual`:
every algorithm that explores every admitted instance perpetually uses, on the admitted
cube-connected cycles `CCC(2m)` (`n = 2^{2m} · 2m`, `Δ = 3`, `D ≤ 8m`), at least `2m` bits until
coverage, so `D · log₂ Δ ≤ 4 · bits + 4`. -/
theorem obligation_lb_Fraigniaud2005Automaton_perpetual_0_generated :
    Claims.exploration.obligation_lb_Fraigniaud2005Automaton_perpetual_0 model_perpetual
      model_perpetual_assumptions := by
  intro alg hsol
  refine ⟨4, by norm_num, fun N => ?_⟩
  have hm : 2 ≤ N + 2 := by omega
  refine ⟨cccInst hm alg.1.program.agents alg.1.program.hagents, ⟨rfl, cccInst_ok hm _ _⟩, ?_, ?_⟩
  · change N ≤ Fintype.card (Node (N + 2))
    rw [card_node]
    have h1 : 2 * (N + 2) < 2 ^ (2 * (N + 2)) := Nat.lt_two_pow_self
    nlinarith
  · have hb := ccc_bits_ge alg hsol hm
    have hd := ccc_diam (m := N + 2) hm
    change graphDiameter (cccH hm) * Nat.log2 3 ≤
      4 * model_perpetual.bits alg (cccInst hm alg.1.program.agents alg.1.program.hagents) + 4
    rw [log2_three, Nat.mul_one]
    unfold graphDiameter
    omega

/-- **The lower half with growth in the bound** (`NeedsOmegaT`, item 30): on `CCC(2(N+2))`
the bound `D · log₂ Δ = D` is at least `2(N+2) ≥ N` and at most `4 · bits + 4`. -/
theorem lb_perpetual_growth :
    NeedsOmegaT model_perpetual (fun alg w => model_perpetual.bits alg w)
      (fun w => (model_perpetual.diameter w * Nat.log2 (model_perpetual.degree w))) := by
  intro alg hsol
  refine ⟨4, by norm_num, fun N => ?_⟩
  have hm : 2 ≤ N + 2 := by omega
  refine ⟨cccInst hm alg.1.program.agents alg.1.program.hagents, ⟨rfl, cccInst_ok hm _ _⟩,
    trivial, ?_, ?_⟩
  · have hd := ccc_diam_ge hm
    change N ≤ graphDiameter (cccH hm) * Nat.log2 3
    rw [log2_three, Nat.mul_one]
    omega
  · have hb := ccc_bits_ge alg (fun w hw => hsol w hw trivial) hm
    have hd := ccc_diam (m := N + 2) hm
    change graphDiameter (cccH hm) * Nat.log2 3 ≤
      4 * model_perpetual.bits alg (cccInst hm alg.1.program.agents alg.1.program.hagents) + 4
    rw [log2_three, Nat.mul_one]
    unfold graphDiameter
    omega

/-- **Row 51** (`obligation_optimal_memory_perpetual`): `Θ(D log Δ)` bits, measured until
coverage -- row 1 (increasing DFS) and row 50 (cube-connected cycles). -/
theorem obligation_optimal_memory_perpetual_generated :
    Claims.exploration.obligation_optimal_memory_perpetual model_perpetual
      model_perpetual_assumptions :=
  ⟨IncDFS.obligation_Fraigniaud2005Automaton_perpetual_0_generated, lb_perpetual_growth⟩

end bound

end MobilityMatters.Survey.Exploration.IncDFS.Lower
