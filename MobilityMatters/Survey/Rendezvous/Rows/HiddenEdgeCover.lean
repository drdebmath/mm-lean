module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Graphs.HiddenEdge
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# Covers of the clique and the hidden edge, for every model of the graph agents (hub task #6247)

Moved from `Rows/LabelledHiddenEdge.lean` (#6150), same names and namespace, so that the rows of
several variants use them. No survey row is stated here. The clique ports (`kn` to `exists_port`) and the counting
lemmas of the hidden edge (`edges` to `exists_signing`) now live in `Rendezvous/Lemmas/HiddenEdge.lean` (#6344), same names and namespace.

| Source | Lean name | Status |
|---|---|---|
| [Pattanayak2026Rendezvous] Lemma 2.2 (PDF p.10): agents execute fixed words | `sched_solo` (every schedule), `sync_solo` | PROVED, on covers of the clique with cyclic ports |
| Lemma 3.1 (PDF p.10): the hidden edge, over `F₂` | `exists_signing`, `exists_light_edge` | PROVED |
| Lemma 3.2 (PDF p.11), connectivity only, inside the four-sheet cover | `g4_conn` | PROVED; the diameter is NOT FORMALISED |
| Corollary 3.4 (PDF p.13), the graph and the two halves | `exists_hard_cover` | PROVED |

A cover of `K_{d+1}` is given by its fibre `F` and voltages `g x y : F → F`; port `p` of a node
over `x` leads to the fibre over `x + p + 1`, and its reverse port is `d - 1 - p`. A lone agent
sees the same view at every node of every cover, so its projection to the clique (`X`) depends
on its label only, and its fibre (`fib`) is computed from that projection.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.HiddenEdge

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule

/-! ## 1. Covers of the clique with cyclic ports -/

section cover

variable {d : ℕ}

variable {F : Type} {N : ℕ} (g : Fin (d + 1) → Fin (d + 1) → F → F)
  (hg : ∀ x y f, g y x (g x y f) = f) (e : F × Fin (d + 1) ≃ Fin N)

/-- The neighbour through port `p` in the cover: the fibre changes by `g`. -/
def cnbr (v : F × Fin (d + 1)) (p : Fin d) : F × Fin (d + 1) := (g v.2 (kn v.2 p) v.1, kn v.2 p)

/-- **The cover** of the clique with cyclic ports with fibre `F` and voltages `g`, on `Fin N`. -/
def coverPG : PortGraph (Fin N) d where
  degree := fun _ => d
  degree_le := fun _ => le_rfl
  nbr := fun u p => e (cnbr g (e.symm u) p)
  nbr_inj := fun _ _ _ _ _ hpq h => hpq (kn_inj _ (congrArg Prod.snd (e.injective h)))
  rev := fun _ p => bk p
  rev_valid := fun _ p _ => (bk p).isLt
  rev_spec := fun u p _ => by
    rw [Equiv.symm_apply_apply]
    have : cnbr g (cnbr g (e.symm u) p) (bk p) = e.symm u := by
      unfold cnbr
      simp only [kn_bk, hg, Prod.mk.eta]
    rw [this, Equiv.apply_symm_apply]

/-- The simple graph of the cover. -/
def coverG : SimpleGraph (Fin N) where
  Adj u w := ∃ p : Fin d, p.val < d ∧ e (cnbr g (e.symm u) p) = w
  symm := ⟨by
    rintro u w ⟨p, _, rfl⟩
    exact ⟨bk p, (bk p).isLt, (coverPG g hg e).rev_spec u p p.isLt⟩⟩
  loopless := ⟨by
    rintro u ⟨p, _, h⟩
    have h2 := congrArg (fun z => (e.symm z).2) h
    simp only [Equiv.symm_apply_apply] at h2
    exact kn_ne _ p h2⟩

/-- The edge of the cover over the edge `xy`, from the fibre element `f`. -/
theorem cover_link {x y : Fin (d + 1)} (h : x ≠ y) (f : F) :
    (coverG g hg e).Adj (e (f, x)) (e (g x y f, y)) := by
  obtain ⟨p, hp⟩ := exists_port h
  refine ⟨p, p.isLt, ?_⟩
  rw [Equiv.symm_apply_apply]
  unfold cnbr
  simp only [hp]

/-- **The instance**: a team of `k` agents on the cover, agent `i` in the fibre `st i` over the
node `0`. -/
noncomputable def cinst (k : ℕ) (hk : 1 ≤ k) (st : Fin k → F) (lab : Fin k → ℕ) :
    GraphAgentInstance where
  n := N
  D := d
  G := coverPG g hg e
  H := coverG g hg e
  hAdj := Classical.decRel _
  compat := fun _ _ => Iff.rfl
  team := k
  hteam := hk
  start := fun i => e (st i, 0)
  labels := lab
  blackHole := e (st ⟨0, hk⟩, 0)
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := e (st ⟨0, hk⟩, 0)

end cover

/-! ## 2. The solo sequence of a label ([Pattanayak2026Rendezvous] Lemma 2.2) -/

section solo

variable (d : ℕ) (p : GraphAgentProgram)

/-- What a lone agent sees at every node of every cover. -/
def soloView (l : p.Mem d) : AgentSnap (Fin p.agents) (p.Mem d) (Fin d) ℕ ℕ where
  entry := l.mem.entry
  degree := d
  arrival := bk
  own := l
  others := fun _ => none
  board := 0
  extra := 1

/-- The move of an action in the clique. -/
def mvX (x : Fin (d + 1)) : AgentAct (Fin d) → Fin (d + 1)
  | .stay => x
  | .leave q => kn x q
  | .terminate => x

/-- The solo run of the label `ℓ`: state, light and node of the clique. -/
noncomputable def solo (ℓ : ℕ) : ℕ → Fin p.states × p.Mem d × Fin (d + 1)
  | 0 => (p.init, ⟨(p.initLight d).mem, some ℓ, (p.initLight d).reg⟩, 0)
  | t + 1 =>
    let o := p.computeFixed d (solo ℓ t).1 (soloView d p (solo ℓ t).2.1)
    (o.1, o.2.1, mvX d (solo ℓ t).2.2 o.2.2)

/-- The node of the clique after `t` rounds of the solo run. -/
noncomputable def X (ℓ t : ℕ) : Fin (d + 1) := (solo d p ℓ t).2.2

variable {d} {F : Type} (g : Fin (d + 1) → Fin (d + 1) → F → F)

/-- The fibre of an agent whose projection follows `x`. -/
def fib (x : ℕ → Fin (d + 1)) (f : F) : ℕ → F
  | 0 => f
  | t + 1 => if x (t + 1) = x t then fib x f t else g (x t) (x (t + 1)) (fib x f t)

end solo

/-! ## 3. The runs on a cover -/

/-- The number of activations of `i` in the first `t` rounds of the schedule `σ`. -/
noncomputable def clk {ι : Type} (σ : ℕ → Set ι) (i : ι) : ℕ → ℕ
  | 0 => 0
  | t + 1 => open Classical in if i ∈ σ t then clk σ i t + 1 else clk σ i t

/-- An activation counts. -/
theorem clk_succ_of_mem {ι : Type} {σ : ℕ → Set ι} {i : ι} {t : ℕ} (h : i ∈ σ t) :
    clk σ i (t + 1) = clk σ i t + 1 := by
  rw [clk]; exact ite_eq_left h

/-- A round without an activation does not count. -/
theorem clk_succ_of_notMem {ι : Type} {σ : ℕ → Set ι} {i : ι} {t : ℕ} (h : i ∉ σ t) :
    clk σ i (t + 1) = clk σ i t := by
  rw [clk]; exact ite_eq_right h

/-- On the fully synchronous schedule every round counts. -/
theorem clk_univ {ι : Type} (i : ι) (t : ℕ) : clk (fun _ => (Set.univ : Set ι)) i t = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [clk_succ_of_mem (Set.mem_univ i), ih]

section sync

variable {d : ℕ} {F : Type} {N : ℕ} (g : Fin (d + 1) → Fin (d + 1) → F → F)
  (hg : ∀ x y f, g y x (g x y f) = f) (e : F × Fin (d + 1) ≃ Fin N)
  (k : ℕ) (hk : 1 ≤ k) (st : Fin k → F) (lab : Fin k → ℕ)
  (p : GraphAgentProgram) (h : p.agents = (cinst g hg e k hk st lab).team)

/-- The environment: empty whiteboards. -/
def env0 : (graphAgentSystem (cinst g hg e k hk st lab) p).Adv := ⟨fun _ => 0, ()⟩

/-- The initial configuration: every agent at its start with its label. -/
noncomputable def init0 :
    Common.Configuration (graphAgentSystem (cinst g hg e k hk st lab) p) p.stateType :=
  fun i =>
    let m := p.initLight (cinst g hg e k hk st lab).D
    (((cinst g hg e k hk st lab).start (Fin.cast h i),
      ⟨m.mem, some ((cinst g hg e k hk st lab).labels (Fin.cast h i)), m.reg⟩), p.init)

/-- The run under the schedule `σ`. -/
noncomputable def schedConf (σ : ℕ → Set (Fin p.agents)) :
    ℕ → Common.Configuration (graphAgentSystem (cinst g hg e k hk st lab) p) p.stateType
  | 0 => init0 g hg e k hk st lab p h
  | t + 1 => Common.step (graphAgentSystem (cinst g hg e k hk st lab) p)
      (p.toAlgorithm (cinst g hg e k hk st lab)) (σ t) (env0 g hg e k hk st lab p)
      (schedConf σ t)

/-- The fully synchronous run. -/
noncomputable def syncConf :
    ℕ → Common.Configuration (graphAgentSystem (cinst g hg e k hk st lab) p) p.stateType :=
  schedConf g hg e k hk st lab p h fun _ => Set.univ

/-- An agent that is alone has the solo view. -/
theorem look_alone (c : Fin p.agents → (graphAgentSystem (cinst g hg e k hk st lab) p).Pos ×
      (graphAgentSystem (cinst g hg e k hk st lab) p).Light) (i : Fin p.agents)
    (hapart : ∀ j, j ≠ i → (c j).1 ≠ (c i).1) :
    (graphAgentSystem (cinst g hg e k hk st lab) p).look (env0 g hg e k hk st lab p) c i =
      soloView d p (c i).2 := by
  show AgentSnap.mk _ _ _ _ _ _ _ _ = soloView d p (c i).2
  unfold soloView
  congr 1
  all_goals first
    | rfl
    | (funext q; exact ite_eq_left q.isLt)
    | (funext j
       split_ifs with h1 h2
       · rfl
       · exact absurd h2 (hapart j h1)
       · rfl)
    | (dsimp only
       rw [Finset.card_eq_one]
       refine ⟨i, ?_⟩
       ext j
       simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
       exact ⟨fun hj => Classical.byContradiction fun hne => hapart j hne hj,
         fun hj => hj ▸ rfl⟩)

/-- One move on the cover, over the move on the clique. -/
theorem move_cover (c : Fin p.agents → Fin N × p.Mem d) (i : Fin p.agents)
    (act : AgentAct (Fin d)) (f : F) (x : Fin (d + 1)) (hc : (c i).1 = e (f, x)) :
    ((graphAgentSystem (cinst g hg e k hk st lab) p).move (env0 g hg e k hk st lab p) c i act :
        Fin N) =
      e (if mvX d x act = x then f else g x (mvX d x act) f, mvX d x act) := by
  cases act with
  | stay => show (c i).1 = _; simp [mvX, hc]
  | terminate => show (c i).1 = _; simp [mvX, hc]
  | leave q =>
    refine (ite_eq_left (show q.val < d from q.isLt)).trans ?_
    show e (cnbr g (e.symm (c i).1) q) = _
    rw [hc, Equiv.symm_apply_apply]
    exact congrArg (fun z => e (z, kn x q)) (ite_eq_right (kn_ne x q)).symm

/-- **Before the agents meet, a run is the solo runs, lifted to the cover**, each read at the
number of activations of its agent. -/
theorem sched_solo (σ : ℕ → Set (Fin p.agents)) (t : ℕ)
    (hapart : ∀ s < t, ∀ i j : Fin p.agents, i ≠ j →
      (schedConf g hg e k hk st lab p h σ s i).1.1 ≠ (schedConf g hg e k hk st lab p h σ s j).1.1)
    (i : Fin p.agents) :
    ((schedConf g hg e k hk st lab p h σ t i).1.1 : Fin N) =
        e (fib g (X d p (lab (Fin.cast h i))) (st (Fin.cast h i)) (clk σ i t),
          X d p (lab (Fin.cast h i)) (clk σ i t)) ∧
      ((schedConf g hg e k hk st lab p h σ t i).1.2 : p.Mem d) =
        (solo d p (lab (Fin.cast h i)) (clk σ i t)).2.1 ∧
      (schedConf g hg e k hk st lab p h σ t i).2 =
        (solo d p (lab (Fin.cast h i)) (clk σ i t)).1 := by
  induction t generalizing i with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    have hih := ih (fun s hs => hapart s (by omega)) i
    by_cases hi : i ∈ σ t
    swap
    · have hst : schedConf g hg e k hk st lab p h σ (t + 1) i =
          schedConf g hg e k hk st lab p h σ t i :=
        Common.step_inactive _ _ _ _ _ hi
      rw [hst, clk_succ_of_notMem hi]
      exact hih
    rw [clk_succ_of_mem hi]
    set c := schedConf g hg e k hk st lab p h σ t with hc
    set l := lab (Fin.cast h i) with hl
    have hcomp : (p.toAlgorithm (cinst g hg e k hk st lab)).compute (c i).2
        ((graphAgentSystem (cinst g hg e k hk st lab) p).look (env0 g hg e k hk st lab p)
          (fun j => (c j).1) i) =
        p.computeFixed d (solo d p l (clk σ i t)).1
          (soloView d p (solo d p l (clk σ i t)).2.1) := by
      rw [look_alone g hg e k hk st lab p (fun j => (c j).1) i
        (fun j hj => hapart t (by omega) j i hj), hih.2.1, hih.2.2]
      rfl
    have hpos := Common.step_active_position (graphAgentSystem (cinst g hg e k hk st lab) p)
      (p.toAlgorithm (cinst g hg e k hk st lab)) (σ t) (env0 g hg e k hk st lab p) c hi
    have hlight := Common.step_active_light (graphAgentSystem (cinst g hg e k hk st lab) p)
      (p.toAlgorithm (cinst g hg e k hk st lab)) (σ t) (env0 g hg e k hk st lab p) c hi
    have hst := Common.step_active (graphAgentSystem (cinst g hg e k hk st lab) p)
      (p.toAlgorithm (cinst g hg e k hk st lab)) (σ t) (env0 g hg e k hk st lab p) c hi
    refine ⟨?_, ?_, ?_⟩
    · show ((Common.step _ _ (σ t) (env0 g hg e k hk st lab p) c i).1.1 : Fin N) = _
      refine hpos.trans ?_
      rw [hcomp]
      exact move_cover g hg e k hk st lab p (fun j => (c j).1) i _ _ _ hih.1
    · show (Common.step _ _ (σ t) (env0 g hg e k hk st lab p) c i).1.2 = _
      rw [hlight]
      exact congrArg (fun o => o.2.1) hcomp
    · show (Common.step _ _ (σ t) (env0 g hg e k hk st lab p) c i).2 = _
      rw [hst]
      exact congrArg (fun o => o.1) hcomp

/-- If the lifted solo runs are apart at the activation counts, so are the agents. -/
theorem sched_apart (σ : ℕ → Set (Fin p.agents)) (T : ℕ)
    (hne : ∀ t ≤ T, ∀ i j : Fin p.agents, i ≠ j →
      (fib g (X d p (lab (Fin.cast h i))) (st (Fin.cast h i)) (clk σ i t),
          X d p (lab (Fin.cast h i)) (clk σ i t)) ≠
        (fib g (X d p (lab (Fin.cast h j))) (st (Fin.cast h j)) (clk σ j t),
          X d p (lab (Fin.cast h j)) (clk σ j t))) (t : ℕ) (ht : t ≤ T) :
    ∀ i j : Fin p.agents, i ≠ j →
      (schedConf g hg e k hk st lab p h σ t i).1.1 ≠
        (schedConf g hg e k hk st lab p h σ t j).1.1 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i j hij he
    have hs := sched_solo g hg e k hk st lab p h σ t (fun s hs => ih s hs (by omega))
    exact hne t ht i j hij (e.injective ((hs i).1.symm.trans (Eq.trans he (hs j).1)))

/-- **Before the agents meet, the synchronous run is the solo runs, lifted to the cover.** -/
theorem sync_solo (t : ℕ)
    (hapart : ∀ s < t, ∀ i j : Fin p.agents, i ≠ j →
      (syncConf g hg e k hk st lab p h s i).1.1 ≠ (syncConf g hg e k hk st lab p h s j).1.1)
    (i : Fin p.agents) :
    ((syncConf g hg e k hk st lab p h t i).1.1 : Fin N) =
        e (fib g (X d p (lab (Fin.cast h i))) (st (Fin.cast h i)) t,
          X d p (lab (Fin.cast h i)) t) ∧
      ((syncConf g hg e k hk st lab p h t i).1.2 : p.Mem d) =
        (solo d p (lab (Fin.cast h i)) t).2.1 ∧
      (syncConf g hg e k hk st lab p h t i).2 = (solo d p (lab (Fin.cast h i)) t).1 := by
  have := sched_solo g hg e k hk st lab p h (fun _ => Set.univ) t hapart i
  rwa [clk_univ] at this

/-- If the lifted solo runs are apart, so are the agents. -/
theorem sync_apart (T : ℕ)
    (hne : ∀ t ≤ T, ∀ i j : Fin k, i ≠ j →
      (fib g (X d p (lab i)) (st i) t, X d p (lab i) t) ≠
        (fib g (X d p (lab j)) (st j) t, X d p (lab j) t)) (t : ℕ) (ht : t ≤ T) :
    ∀ i j : Fin p.agents, i ≠ j →
      (syncConf g hg e k hk st lab p h t i).1.1 ≠ (syncConf g hg e k hk st lab p h t j).1.1 := by
  refine sched_apart g hg e k hk st lab p h (fun _ => Set.univ) T (fun s hs i j hij => ?_) t ht
  rw [clk_univ, clk_univ]
  exact hne s hs _ _ fun hc => hij (Fin.cast_injective h hc)

end sync

/-! ## 4. Hiding an edge ([Pattanayak2026Rendezvous] Lemma 3.1, Corollary 3.4) -/

section hide

variable {q : ℕ}

/-- **A common hidden edge** for two sequences with fewer than `|E| |off u|` moves together. -/
theorem exists_light_edge (x y : ℕ → Fin q) (T β : ℕ) (hT : 2 * T < (edges q).card * β) :
    ∃ a ∈ edges q, cnt x T a < β ∧ cnt y T a < β := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ _a ∈ edges q, β ≤ ∑ a ∈ edges q, (cnt x T a + cnt y T a) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have := hcon a ha
    by_cases hx : cnt x T a < β
    · have := this hx; omega
    · omega
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at h1
  have := sum_cnt_le x T
  have := sum_cnt_le y T
  omega

end hide

/-! ## 5. The four-sheet cover with two hidden edges -/

section four

variable {d : ℕ} (a : Sym2 (Fin (d + 1))) (σ : Bool → Sym2 (Fin (d + 1)) → ZMod 2)

/-- The voltages: part `j` is the two-sheet cover of the signing `σ j`; the copies of `a` in
sheet `1` are replaced by edges between the parts. -/
def g4 (x y : Fin (d + 1)) (f : Bool × ZMod 2) : Bool × ZMod 2 :=
  if f.2 = 1 ∧ s(x, y) = a then (!f.1, 1) else (f.1, f.2 + σ f.1 s(x, y))

/-- The voltages of the four-sheet cover are inverse along an edge and its reverse. -/
theorem g4_inv (h0 : ∀ j, σ j a = 0) (x y : Fin (d + 1)) (f : Bool × ZMod 2) :
    g4 a σ y x (g4 a σ x y f) = f := by
  obtain ⟨j, s⟩ := f
  have hsw : s(y, x) = s(x, y) := Sym2.eq_swap
  have dbl : ∀ z w : ZMod 2, z + w + w = z := by decide
  unfold g4
  rw [hsw]
  by_cases h : s = 1 ∧ s(x, y) = a
  · simp [h.1, h.2]
  · have h2 : ¬ (s + σ j s(x, y) = 1 ∧ s(x, y) = a) := by
      rintro ⟨h3, h4⟩
      rw [h4, h0, add_zero] at h3
      exact h ⟨h3, h4⟩
    simp only [ite_eq_right h, ite_eq_right h2, dbl]

/-- The four-sheet cover is connected. -/
theorem g4_conn {N : ℕ} (e : (Bool × ZMod 2) × Fin (d + 1) ≃ Fin N) (hd : 2 ≤ d)
    {u v : Fin (d + 1)} (huv : u ≠ v) (ha : a = s(u, v))
    (hu : ∀ j b, b ∉ off u → σ j b = 0) (hone : ∀ j, ∃ b ∈ off u, σ j b = 1)
    (hinv : ∀ x y f, g4 a σ y x (g4 a σ x y f) = f) :
    (coverG (g4 a σ) hinv e).Connected := by
  let R (z w : (Bool × ZMod 2) × Fin (d + 1)) : Prop :=
    (coverG (g4 a σ) hinv e).Reachable (e z) (e w)
  have rs : ∀ {z w}, R z w → R w z := fun h => h.symm
  have rt : ∀ {z w t}, R z w → R w t → R z t := fun h1 h2 => h1.trans h2
  have link : ∀ x y f, x ≠ y → R (f, x) (g4 a σ x y f, y) := fun x y f hxy =>
    (cover_link (g4 a σ) hinv e hxy f).reachable
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have star : ∀ j x, σ j s(u, x) = 0 := fun j x =>
    hu j _ (by unfold off; rw [Finset.mem_filter]; rintro ⟨_, h⟩; exact h (Sym2.mem_mk_left _ _))
  have hA : ∀ j x, R ((j, 0), u) ((j, 0), x) := by
    intro j x
    by_cases hx : u = x
    · rw [← hx]
    · have := link u x (j, 0) hx
      unfold g4 at this
      rw [ite_eq_right (fun h => h01 h.1)] at this
      simpa [star] using this
  have hB : ∀ j x, x ≠ v → R ((j, 1), u) ((j, 1), x) := by
    intro j x hxv
    by_cases hx : u = x
    · rw [← hx]
    · have := link u x (j, 1) hx
      unfold g4 at this
      rw [ite_eq_right (fun h => hxv (by
        have h2 := h.2
        rw [ha] at h2
        rcases Sym2.eq_iff.1 h2 with ⟨_, h3⟩ | ⟨h3, h4⟩
        · exact h3
        · exact absurd h3 huv))] at this
      simpa [star] using this
  have hC : ∀ j, R ((j, 0), u) ((j, 1), u) := by
    intro j
    obtain ⟨b, hb, hb1⟩ := hone j
    induction b with
    | _ b c =>
      have hbc : b ≠ c := by
        have := (Finset.mem_filter.1 hb).1
        simpa using this
      have key : ∀ b c : Fin (d + 1), b ≠ c → σ j s(b, c) = 1 → c ≠ v →
          R ((j, 0), u) ((j, 1), u) := by
        intro b c hbc h1 hc
        have := link b c (j, 0) hbc
        unfold g4 at this
        rw [ite_eq_right (fun h => h01 h.1)] at this
        simp only [h1, zero_add] at this
        exact rt (rt (hA j b) this) (rs (hB j c hc))
      by_cases hc : c = v
      · exact key c b hbc.symm (by rw [Sym2.eq_swap]; exact hb1) (fun h => hbc (h.trans hc.symm))
      · exact key b c hbc hb1 hc
  have hD : ∀ j, R ((j, 0), u) ((j, 1), v) := by
    intro j
    obtain ⟨w, hw⟩ : ∃ w : Fin (d + 1), w ∉ ({u, v} : Finset (Fin (d + 1))) := by
      by_contra hcon
      push Not at hcon
      have := Finset.card_le_card (fun x (_ : x ∈ (Finset.univ : Finset (Fin (d + 1)))) => hcon x)
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_le_two (a := u) (b := v)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have := link v w (j, 1) (Ne.symm hw.2)
    unfold g4 at this
    rw [ite_eq_right (fun h => by
      have h2 := h.2
      rw [ha] at h2
      rcases Sym2.eq_iff.1 h2 with ⟨h3, _⟩ | ⟨_, h4⟩
      · exact huv h3.symm
      · exact hw.1 h4)] at this
    simp only at this
    rcases two (σ j s(v, w)) with h | h
    · rw [h, add_zero] at this
      exact rt (rt (hC j) (hB j w hw.2)) (rs this)
    · rw [h, show (1 : ZMod 2) + 1 = 0 by decide] at this
      exact rt (hA j w) (rs this)
  have hall : ∀ j s x, R ((j, 0), u) ((j, s), x) := by
    intro j s x
    rcases two s with rfl | rfl
    · exact hA j x
    · by_cases hx : x = v
      · rw [hx]; exact hD j
      · exact rt (hC j) (hB j x hx)
  have hE : R ((false, 0), u) ((true, 0), u) := by
    have := link u v (false, 1) huv
    unfold g4 at this
    rw [ite_eq_left ⟨rfl, ha.symm⟩] at this
    exact rt (rt (hall false 1 u) this) (rs (hall true 1 v))
  have hroot : ∀ z, R ((false, 0), u) z := by
    rintro ⟨⟨j, s⟩, x⟩
    cases j
    · exact hall false s x
    · exact rt hE (hall true s x)
  have : Nonempty (Fin N) := ⟨e ((false, 0), u)⟩
  refine ⟨fun z w => ?_⟩
  have h1 := hroot (e.symm z)
  have h2 := hroot (e.symm w)
  simp only [R, Equiv.apply_symm_apply] at h1 h2
  exact h1.symm.trans h2

/-- An agent that is in sheet `0` whenever it traverses `a` stays in its part. -/
theorem g4_fib (hloop : ∀ j x, σ j s(x, x) = 0) (j : Bool)
    (x : ℕ → Fin (d + 1)) (T : ℕ)
    (hz : ∀ t < T, tr x t = a → ∑ r ∈ Finset.range t, σ j (tr x r) = 0) (t : ℕ) (ht : t ≤ T) :
    fib (g4 a σ) x (j, 0) t = (j, ∑ r ∈ Finset.range t, σ j (tr x r)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [fib, ih (by omega), Finset.sum_range_succ]
    split_ifs with hs
    · unfold tr at *; rw [hs, hloop, add_zero]
    · unfold g4
      rw [ite_eq_right]
      · rfl
      · rintro ⟨h1, h2⟩
        have := hz t (by omega) h2
        simp only at h1
        rw [this] at h1
        exact absurd h1 (by decide)

/-- **A cover on which two solo runs stay in different halves** ([Pattanayak2026Rendezvous]
Corollary 3.4): for every program and any two labels, a connected cover of the clique on
`q = d + 1 ≥ 3` nodes with `4 q` nodes, on which the agent `la` stays in the half `false` and the
agent `lb` in the half `true` for `T` rounds, `2 T < |E| (|E| - (q - 1))`, `|E| = q (q - 1) / 2`. -/
theorem exists_hard_cover (p : GraphAgentProgram) (hd : 2 ≤ d) (la lb T : ℕ)
    (hT : 2 * T < (edges (d + 1)).card * ((edges (d + 1)).card - d)) :
    ∃ (g : Fin (d + 1) → Fin (d + 1) → Bool × ZMod 2 → Bool × ZMod 2)
      (hinv : ∀ x y f, g y x (g x y f) = f)
      (e : (Bool × ZMod 2) × Fin (d + 1) ≃ Fin (4 * (d + 1))), (coverG g hinv e).Connected ∧
      (∀ t ≤ T, (fib g (X d p la) (false, 0) t).1 = false) ∧
      ∀ t ≤ T, (fib g (X d p lb) (true, 0) t).1 = true := by
  set β := (edges (d + 1)).card - d with hβ
  obtain ⟨a, ha, hx, hy⟩ := exists_light_edge (X d p la) (X d p lb) T β hT
  induction a with
  | _ u v =>
    have huv : u ≠ v := by simpa using ha
    have hoff : (off u).card = β := by have := card_off u; omega
    obtain ⟨σ, s1, s2, s3⟩ := exists_signing _ T u _ (hoff ▸ hx)
    obtain ⟨τ, t1, t2, t3⟩ := exists_signing _ T u _ (hoff ▸ hy)
    let S : Bool → Sym2 (Fin (d + 1)) → ZMod 2 := fun j => if j then τ else σ
    have hS : ∀ j b, b ∉ off u → S j b = 0 := by
      intro j b hb; cases j
      · exact s1 b hb
      · exact t1 b hb
    have h0 : ∀ j, S j s(u, v) = 0 := fun j => hS j _ (fun h =>
      (Finset.mem_filter.1 h).2 (Sym2.mem_mk_left _ _))
    have hloop : ∀ j x, S j s(x, x) = 0 := fun j x => hS j _ (fun h => by
      have := (Finset.mem_filter.1 h).1
      simp at this)
    have hone : ∀ j, ∃ b ∈ off u, S j b = 1 := by
      intro j; cases j
      · exact s2
      · exact t2
    have hinv := g4_inv s(u, v) S h0
    let e : (Bool × ZMod 2) × Fin (d + 1) ≃ Fin (4 * (d + 1)) :=
      Fintype.equivFinOfCardEq (by simp [ZMod.card])
    have hc := g4_conn s(u, v) S e (by omega) huv rfl hS hone hinv
    refine ⟨g4 s(u, v) S, hinv, e, hc, fun t ht => ?_, fun t ht => ?_⟩
    · exact congrArg Prod.fst (g4_fib _ S hloop false _ T s3 t ht)
    · exact congrArg Prod.fst (g4_fib _ S hloop true _ T t3 t ht)

end four

end MobilityMatters.Survey.Rendezvous.Rows.HiddenEdge
