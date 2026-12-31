module

public import MobilityMatters.Survey.CollaborativeExploration.ConnectedModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The connected team explores with overhead `O(min(√D, k^(1/3)) log k)` when `n ≤ k`

Hub task 7036.  Survey row `collaborative-exploration/connected`, [Mutzari2026Competitive] (pages of
the PDF).  Model and readings Q1 to Q4: `Survey/CollaborativeExploration/ConnectedModel.lean`.

| source | Lean name | status |
|---|---|---|
| Corollary 3 and Theorem 4, p. 5, as one minimum; hypothesis `n ≤ k` | `ccRowMutzari_proved : ccRowMutzari` | PROVED, constant 900, by OUR program |
| contribution sentence, p. 2 (stronger, no `log k` inside the minimum); hypothesis `n ≤ k` | `ccRowMutzariIntro_proved : ccRowMutzariIntro` | PROVED, constant 900, by OUR program |
| Algorithms 1 and 2, pp. 3-5, as printed | none | NOT STATED: the program here is a different one |
| Lemmas 1 and 2, p. 4 | none | NOT STATED: not used |
| (ours) the program | `ccProg` | DEFINITION |
| (ours) O1: a program tree runs as a `CCAlgo`, and is replayed backwards to the root | `algo_solves`, `withBack_ok` | PROVED |
| (ours) O2: planned moves with a robot staying on every visited node | `compile_ok`, `conn_of_good` | PROVED |
| (ours) O3: regrouping, a maximal layer, sources and search steps exist | `exists_regroup`, `exists_layer`, `exists_sources`, `exists_step` | PROVED |
| (ours) O4: one iteration | `layers_ok`, `rep_ok` | PROVED |
| (ours) O5: the depth-first search | `dfs_ok` | PROVED |
| (ours) O6: the time budget | `main_ok`, `bud_budget`, `bud_le` | PROVED |

The only hypothesis of the rows is `n ≤ k` (title of Section 4, p. 3).  The program is not given `n`,
`D` or the graph.  Neighbour labels in the view are the model's reading Q1; the time includes the
return to the root, the optimum does not (reading Q2).

**The program is ours, not the printed one.**  It keeps the idea of the paper: baby steps of the
sources inside giant steps of length about `√d`.  It differs in the points where the printed argument
has the gaps G1 to G6 listed in `ConnectedModel.lean`.

* **Guards.**  One robot stays on every visited node.  So the occupied nodes are the visited nodes and
  are connected in every round, also while robots regroup.  The other `M = k - |S|` robots are spare
  (`S` the visited nodes); since `n ≤ k` there are at least as many as unvisited nodes.
* **Main loop** (`mainP`), with a depth `d` up to which everything is visited and `e = d + ⌊√d⌋ + 1`.
  1. If every known neighbour is visited, stop.
  2. If `d³ ≥ k²`, gather the spare robots at the root and let them make a depth-first search as one
     group, at most `2k` rounds (`dfs`).
  3. If `d < ⌊log₂ k⌋²`, gather them at the root and send one to every node at distance `d + 1`.
  4. Otherwise make one iteration (`rep`).  Choose at most `M` sources at depth at most `d`, among them
     a nearest one for each known unvisited node (`SRC`).  A repetition gives each of the `l` sources
     `⌊M/l⌋` spare robots, then for `j = 1, ..., e - d` places robots standing on sources on distinct
     unvisited nodes within distance `j`, as many as possible (`LS`).  The sources left without spare
     robots are the sources of the next repetition.  If they are fewer than half, repeat; otherwise the
     iteration is aborted, and `M` has dropped to at most `3M/4` (`abort_arith`).  When no source is
     left, everything up to depth `e` is visited.
* **Return.**  The team replays its walk backwards (`withBack`).

**Why no disjoint cells are needed** (gap G2).  A source that still has a spare robot after layer `j`
has its whole ball of radius `j` visited, whichever source sent the robots (`layer_step`).

**Count.**  A repetition takes at most `6 D` rounds (`rep_cost`), an iteration has at most
`⌊log₂ k⌋ + 1` repetitions, and there are at most `3 min(√D, k^(1/3)) + 1 + 6 log₂ k` iterations.  Steps 2
and 3 take at most `2D + 2k` rounds (only if `D³ > k²`) and `3 D min(D, ⌊log₂ k⌋²)` rounds.  The sum is
`bud`, and the return doubles it.  The constant is not optimised.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Connected.Program

open MobilityMatters.Specs

noncomputable section
open Classical

/-! ### Program trees and their runs -/

/-- A program tree: stop, or send every robot to a label and continue with the next view. -/
inductive Prog (k : ℕ) where
  | stop : Prog k
  | mv (g : Fin k → ℕ) (c : CCView k → Prog k) : Prog k

/-- The next move of a tree after the views `l` (oldest first). -/
def follow {k : ℕ} : Prog k → List (CCView k) → Option (Fin k → ℕ)
  | .stop, _ => none
  | .mv g _, [] => some g
  | .mv _ c, V :: l => follow (c V) l

/-- The program that builds its tree from the first view and follows it. -/
def algoOf (P : (k : ℕ) → CCView k → Prog k) : CCAlgo :=
  ⟨fun k h => match h.reverse with
    | [] => none
    | V :: l => follow (P k V) l⟩

/-- The positions after one round. -/
def nxt (w : CCWorld) (pos : Fin w.k → Fin w.n) (g : Fin w.k → ℕ) : Fin w.k → Fin w.n :=
  fun i => ccMove w (pos i) (g i)

/-- From the state `pos`, `seen` the tree stops within `T` rounds, all robots at the root, all nodes
visited, every later configuration connected. -/
def RunOk (w : CCWorld) : Prog w.k → (Fin w.k → Fin w.n) → Finset (Fin w.n) → ℕ → Prop
  | .stop, pos, seen, _ => (∀ i, pos i = w.root) ∧ ∀ v, v ∈ seen
  | .mv g c, pos, seen, T => ∃ T', T = T' + 1 ∧ w.ConnectedAt (nxt w pos g) ∧
      RunOk w (c (ccView w (nxt w pos g) (seen ∪ Finset.univ.image (nxt w pos g))))
        (nxt w pos g) (seen ∪ Finset.univ.image (nxt w pos g)) T'

/-- A visited node was occupied at some time. -/
theorem seen_occupied (a : CCAlgo) (w : CCWorld) (t : ℕ) (v : Fin w.n)
    (hv : v ∈ (ccRun a w t).seen) : ∃ s ≤ t, ∃ i, (ccRun a w s).pos i = v := by
  induction t with
  | zero =>
    have : v ∈ (∅ : Finset (Fin w.n)) ∪ Finset.univ.image (fun _ : Fin w.k => w.root) := hv
    simp only [Finset.empty_union, Finset.mem_image, Finset.mem_univ, true_and] at this
    obtain ⟨i, hi⟩ := this
    exact ⟨0, le_rfl, i, hi⟩
  | succ t ih =>
    cases h : a.act w.k (ccRun a w t).hist with
    | none =>
      have e : ccRun a w (t + 1) = ccRun a w t := ccRun_succ_of_halted h
      rw [e] at hv
      obtain ⟨s, hs, i, hi⟩ := ih hv
      exact ⟨s, by omega, i, hi⟩
    | some g =>
      have e : ccRun a w (t + 1) = ccArrive w (nxt w (ccRun a w t).pos g)
          (ccRun a w t).seen (ccRun a w t).hist := by
        simp only [ccRun, h]; rfl
      rw [e] at hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨s, hs, i, hi⟩ := ih hv
        exact ⟨s, by omega, i, hi⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hv
        exact ⟨t + 1, le_rfl, i, by rw [e]; exact hi⟩

/-- The run of a program follows its tree. -/
theorem run_of_ok (a : CCAlgo) (w : CCWorld) : ∀ (p : Prog w.k) (t T : ℕ),
    (∀ l, a.act w.k (l ++ (ccRun a w t).hist) = follow p l.reverse) →
    RunOk w p (ccRun a w t).pos (ccRun a w t).seen T →
    ∃ T', t ≤ T' ∧ T' ≤ t + T ∧ CCHalted a w T' ∧ (∀ i, (ccRun a w T').pos i = w.root) ∧
      (∀ v, v ∈ (ccRun a w T').seen) ∧ ∀ s, t < s → s ≤ T' → w.ConnectedAt (ccRun a w s).pos := by
  intro p
  induction p with
  | stop =>
    intro t T hf hr
    refine ⟨t, le_rfl, by omega, ?_, hr.1, hr.2, fun s h1 h2 => by omega⟩
    have := hf []
    simpa [CCHalted, follow] using this
  | mv g c ih =>
    intro t T hf hr
    obtain ⟨T1, rfl, hc, hr⟩ := hr
    have h : a.act w.k (ccRun a w t).hist = some g := by
      have := hf []
      simpa [follow] using this
    have e : ccRun a w (t + 1) = ccArrive w (nxt w (ccRun a w t).pos g)
        (ccRun a w t).seen (ccRun a w t).hist := by
      simp only [ccRun, h]; rfl
    obtain ⟨T', h1, h2, h3, h4, h5, h6⟩ := ih _ (t + 1) T1 (fun l => by
      have := hf (l ++ [ccView w (nxt w (ccRun a w t).pos g)
        ((ccRun a w t).seen ∪ Finset.univ.image (nxt w (ccRun a w t).pos g))])
      rw [e]
      simpa [follow, ccArrive] using this) (by rw [e]; exact hr)
    refine ⟨T', by omega, by omega, h3, h4, h5, fun s hs hs' => ?_⟩
    rcases Nat.lt_or_ge (t + 1) s with h' | h'
    · exact h6 s h' hs'
    · have : s = t + 1 := by omega
      subst this
      rw [e]; exact hc

/-- A tree that is good from the start gives a program that solves the instance in time. -/
theorem algo_solves (P : (k : ℕ) → CCView k → Prog k) (w : CCWorld) (T : ℕ)
    (h : RunOk w (P w.k (ccView w (fun _ => w.root) (Finset.univ.image fun _ : Fin w.k => w.root)))
      (fun _ => w.root) (Finset.univ.image fun _ : Fin w.k => w.root) T) :
    CCSolves (algoOf P) w ∧ ccTime (algoOf P) w ≤ T := by
  have e0 : ccRun (algoOf P) w 0 = ⟨fun _ => w.root, Finset.univ.image fun _ : Fin w.k => w.root,
      [ccView w (fun _ => w.root) (Finset.univ.image fun _ : Fin w.k => w.root)]⟩ := by
    simp [ccRun, ccArrive]
  obtain ⟨T', -, h2, h3, h4, h5, h6⟩ := run_of_ok (algoOf P) w
      (P w.k (ccView w (fun _ => w.root) (Finset.univ.image fun _ : Fin w.k => w.root))) 0 T (fun l => by
    rw [e0]; simp [algoOf]) (by rw [e0]; exact h)
  refine ⟨⟨T', h3, h4, fun v => ?_, fun t ht => ?_⟩, (Nat.sInf_le h3).trans (by omega)⟩
  · obtain ⟨s, hs, i, hi⟩ := seen_occupied _ w T' v (h5 v)
    exact ⟨s, hs, i, hi⟩
  · rcases Nat.eq_zero_or_pos t with rfl | h0
    · exact cc_unit_connected w _
    · exact h6 t h0 ht

/-! ### Exploring, then replaying the walk backwards -/

/-- The labels of the positions. -/
def labs (w : CCWorld) (X : Fin w.k → Fin w.n) : Fin w.k → ℕ := fun i => w.label (X i)

/-- As `RunOk`, but the team may stop anywhere. -/
def Fwd (w : CCWorld) : Prog w.k → (Fin w.k → Fin w.n) → Finset (Fin w.n) → ℕ → Prop
  | .stop, _, seen, _ => ∀ v, v ∈ seen
  | .mv g c, pos, seen, T => ∃ T', T = T' + 1 ∧ w.ConnectedAt (nxt w pos g) ∧
      Fwd w (c (ccView w (nxt w pos g) (seen ∪ Finset.univ.image (nxt w pos g))))
        (nxt w pos g) (seen ∪ Finset.univ.image (nxt w pos g)) T'

/-- Play a list of moves, then stop. -/
def back {k : ℕ} : List (Fin k → ℕ) → Prog k
  | [] => .stop
  | g :: l => .mv g fun _ => back l

/-- Run a tree and remember the positions; when it stops, replay them backwards. -/
def withBack {k : ℕ} : Prog k → (Fin k → ℕ) → List (Fin k → ℕ) → Prog k
  | .stop, _, L => back L
  | .mv g c, cur, L => .mv g fun V => withBack (c V) V.pos (cur :: L)

/-- The list `L` leads from `pos` back to the root through connected configurations. -/
def BackOk (w : CCWorld) : (Fin w.k → Fin w.n) → List (Fin w.k → ℕ) → Prop
  | pos, [] => ∀ i, pos i = w.root
  | pos, g :: L => ∃ pos', g = labs w pos' ∧ w.Trans pos pos' ∧ w.ConnectedAt pos' ∧ BackOk w pos' L

/-- A robot sent to the label of its own node or of a neighbour arrives there. -/
theorem ccMove_label (w : CCWorld) {x y : Fin w.n} (h : y = x ∨ w.G.Adj x y) :
    ccMove w x (w.label y) = y := by
  rcases h with rfl | h
  · unfold ccMove
    rw [dite_eq_right]
    rintro ⟨u, hu, he⟩
    exact hu.ne (w.label_inj he).symm
  · exact ccMove_adj w h

/-- Sending the team to the labels of a transition carries it out. -/
theorem nxt_labs (w : CCWorld) {X Y : Fin w.k → Fin w.n} (h : w.Trans X Y) :
    nxt w X (labs w Y) = Y := funext fun i => ccMove_label w (h i)

/-- The replay reaches the root. -/
theorem back_ok (w : CCWorld) : ∀ (L : List (Fin w.k → ℕ)) (pos : Fin w.k → Fin w.n)
    (seen : Finset (Fin w.n)) (T : ℕ), BackOk w pos L → (∀ v, v ∈ seen) → L.length ≤ T →
    RunOk w (back L) pos seen T := by
  intro L
  induction L with
  | nil => intro pos seen T h hs _; exact ⟨h, hs⟩
  | cons g L ih =>
    rintro pos seen T ⟨pos', rfl, ht, hc, hb⟩ hs hT
    simp only [List.length_cons] at hT
    refine ⟨T - 1, by omega, ?_, ?_⟩
    · rw [nxt_labs w ht]; exact hc
    · rw [nxt_labs w ht]
      exact ih _ _ _ hb (fun v => Finset.mem_union_left _ (hs v)) (by omega)

/-- Exploration in `T` rounds gives exploration with return in `2 T` rounds. -/
theorem withBack_ok (w : CCWorld) : ∀ (p : Prog w.k) (pos : Fin w.k → Fin w.n)
    (seen : Finset (Fin w.n)) (T : ℕ) (L : List (Fin w.k → ℕ)), w.ConnectedAt pos →
    Fwd w p pos seen T → BackOk w pos L →
    RunOk w (withBack p (labs w pos) L) pos seen (2 * T + L.length) := by
  intro p
  induction p with
  | stop => intro pos seen T L _ h hb; exact back_ok w L pos seen _ hb h (by omega)
  | mv g c ih =>
    rintro pos seen T L hc ⟨T', rfl, hc', h⟩ hb
    refine ⟨2 * T' + (L.length + 1), by omega, hc', ?_⟩
    refine ih _ _ _ T' (labs w pos :: L) hc' h ⟨pos, rfl, ?_, hc, hb⟩
    exact CCWorld.Trans.symm (fun i => ccMove_step w _ _)

/-! ### Planned moves -/

/-- Play the planned positions `f (j+1), ..., f (j+m)`, then continue. -/
def play {k : ℕ} (f : ℕ → Fin k → ℕ) : ℕ → ℕ → (CCView k → Prog k) → CCView k → Prog k
  | 0, _, c, V => c V
  | m + 1, j, c, _ => .mv (f (j + 1)) (play f m (j + 1) c)

/-- A plan through visited nodes, with connected configurations, is carried out as planned. -/
theorem play_ok (w : CCWorld) (X : ℕ → Fin w.k → Fin w.n) (L : ℕ) (S : Finset (Fin w.n))
    (c : CCView w.k → Prog w.k) (T : ℕ) (f : ℕ → Fin w.k → ℕ) (hf : ∀ j ≤ L, f j = labs w (X j))
    (hX : ∀ j < L, w.Trans (X j) (X (j + 1))) (hc : ∀ j ≤ L, w.ConnectedAt (X j))
    (hS : ∀ j < L, Finset.univ.image (X j) ⊆ S)
    (h : Fwd w (c (ccView w (X L) (S ∪ Finset.univ.image (X L)))) (X L)
      (S ∪ Finset.univ.image (X L)) T) :
    ∀ m j V, j + (m + 1) = L → Fwd w (play f (m + 1) j c V) (X j) S (T + (m + 1)) := by
  intro m
  induction m with
  | zero =>
    intro j V hj
    have e : nxt w (X j) (f (j + 1)) = X (j + 1) := by
      rw [hf _ (by omega)]; exact nxt_labs w (hX j (by omega))
    refine ⟨T, rfl, ?_, ?_⟩
    · rw [e]; exact hc _ (by omega)
    · rw [e]
      have : j + 1 = L := by omega
      subst this
      exact h
  | succ m ih =>
    intro j V hj
    have e : nxt w (X j) (f (j + 1)) = X (j + 1) := by
      rw [hf _ (by omega)]; exact nxt_labs w (hX j (by omega))
    refine ⟨T + (m + 1), by omega, ?_, ?_⟩
    · rw [e]; exact hc _ (by omega)
    · rw [e, Finset.union_eq_left.2 (hS (j + 1) (by omega))]
      exact ih (j + 1) _ (by omega)

/-! ### Known walks -/

/-- A known walk of length at most `m`: all nodes but the last are visited. -/
def KW {k : ℕ} (V : CCView k) : ℕ → ℕ → ℕ → Prop
  | 0, a, b => a = b
  | m + 1, a, b => ∃ z ∈ V.visited, KW V m a z ∧ (z = b ∨ (z, b) ∈ V.edges)

/-- The nodes of a known walk, padded to exactly `m` steps. -/
def PathSpec {k : ℕ} (V : CCView k) (m a b : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = a ∧ f m = b ∧ (∀ j < m, f j ∈ V.visited) ∧
    ∀ j < m, f j = f (j + 1) ∨ (f j, f (j + 1)) ∈ V.edges

/-- A known walk has a list of nodes. -/
theorem kw_path {k : ℕ} {V : CCView k} {a : ℕ} : ∀ {m b : ℕ}, KW V m a b →
    ∃ f, PathSpec V m a b f := by
  intro m
  induction m with
  | zero =>
    intro b h
    exact ⟨fun _ => a, rfl, h, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  | succ m ih =>
    rintro b ⟨z, hz, h, hb⟩
    obtain ⟨f, h0, hm, hv, he⟩ := ih h
    refine ⟨fun j => if j ≤ m then f j else b, by simp [h0], by simp, fun j hj => ?_, fun j hj => ?_⟩
    · have : j ≤ m := by omega
      simp only [this, ite_true]
      rcases Nat.lt_or_ge j m with h' | h'
      · exact hv j h'
      · have : j = m := by omega
        rw [this, hm]; exact hz
    · have h1 : j ≤ m := by omega
      rcases Nat.lt_or_ge j m with h' | h'
      · have h2 : j + 1 ≤ m := h'
        simpa only [h1, h2, ite_true] using he j h'
      · have e : j = m := by omega
        have h2 : ¬ j + 1 ≤ m := by omega
        simp only [h1, h2, ite_true, ite_false]
        rw [e, hm]; exact hb

/-- Every prefix of a known walk is a known walk. -/
theorem path_kw {k : ℕ} {V : CCView k} {m a b : ℕ} {f : ℕ → ℕ} (h : PathSpec V m a b f) :
    ∀ j ≤ m, KW V j a (f j) := by
  intro j
  induction j with
  | zero => intro _; exact h.1.symm
  | succ j ih => intro hj; exact ⟨f j, h.2.2.1 j (by omega), ih (by omega), h.2.2.2 j (by omega)⟩

/-- A known walk from a visited node may wait at its start for one step. -/
theorem kw_succ {k : ℕ} {V : CCView k} {a : ℕ} (ha : a ∈ V.visited) :
    ∀ {m b : ℕ}, KW V m a b → KW V (m + 1) a b := by
  intro m
  induction m with
  | zero => intro b h; exact ⟨a, ha, rfl, Or.inl h⟩
  | succ m ih => rintro b ⟨z, hz, h, hb⟩; exact ⟨z, hz, ih h, hb⟩

/-- A known walk of length at most `m` has length at most every `m' ≥ m`. -/
theorem kw_le {k : ℕ} {V : CCView k} {a b m m' : ℕ} (ha : a ∈ V.visited) (h : m ≤ m')
    (hk : KW V m a b) : KW V m' a b := by
  induction m', h using Nat.le_induction with
  | base => exact hk
  | succ _ _ ih => exact kw_succ ha ih

/-- Known walks can be joined. -/
theorem kw_trans {k : ℕ} {V : CCView k} {a b m : ℕ} (h : KW V m a b) :
    ∀ {m' c : ℕ}, KW V m' b c → KW V (m + m') a c := by
  intro m'
  induction m' with
  | zero => intro c e; exact (show b = c from e) ▸ h
  | succ m' ih => rintro c ⟨z, hz, h', hc⟩; exact ⟨z, hz, ih h', hc⟩

/-! ### The macro level: planned moves with guards -/

/-- Every robot has a known walk of length at most `L` to its target, and on every visited node some
robot stays. -/
def GoSpec {k : ℕ} (V : CCView k) (L : ℕ) (tgt : Fin k → ℕ) : Prop :=
  1 ≤ L ∧ (∀ i, KW V L (V.pos i) (tgt i)) ∧ ∀ v ∈ V.visited, ∃ i, V.pos i = v ∧ tgt i = v

/-- A program whose steps are planned moves of a given length. -/
inductive MProg (k : ℕ) where
  | stop : MProg k
  | go (L : ℕ) (tgt : Fin k → ℕ) (c : CCView k → MProg k) : MProg k

/-- The plan: robot `i` stays, or follows a known walk to its target. -/
def plan {k : ℕ} (V : CCView k) (L : ℕ) (tgt : Fin k → ℕ) (j : ℕ) (i : Fin k) : ℕ :=
  if h : tgt i ≠ V.pos i ∧ ∃ f, PathSpec V L (V.pos i) (tgt i) f then h.2.choose j else V.pos i

/-- Planned moves as rounds. -/
def compile {k : ℕ} : MProg k → CCView k → Prog k
  | .stop, _ => .stop
  | .go L tgt c, V => play (plan V L tgt) L 0 (fun V' => compile (c V') V') V

/-- An instance seen through its labels: nodes `N`, adjacency `H`, root `r`, distances `δ` from the
root, radius at most `D`, at most `k` nodes. -/
structure Env (k : ℕ) where
  N : Finset ℕ
  H : ℕ → ℕ → Prop
  r : ℕ
  δ : ℕ → ℕ
  D : ℕ
  symm : ∀ {a b}, H a b → H b a
  irrefl : ∀ a, ¬ H a a
  mem : ∀ {a b}, H a b → b ∈ N
  r_mem : r ∈ N
  δ_zero : ∀ v ∈ N, δ v = 0 → v = r
  δ_pred : ∀ v ∈ N, ∀ m, δ v = m + 1 → ∃ u, H u v ∧ δ u = m
  δ_le : ∀ v ∈ N, δ v ≤ D
  D_lt : D < k
  card_le : N.card ≤ k

/-- The occupied nodes. -/
def occ {k : ℕ} (p : Fin k → ℕ) : Finset ℕ := Finset.univ.image p

/-- Membership in the occupied nodes. -/
theorem mem_occ {k : ℕ} {p : Fin k → ℕ} {v : ℕ} : v ∈ occ p ↔ ∃ i, p i = v := by simp [occ]

/-- The view when the visited nodes are the occupied ones. -/
def Env.view {k : ℕ} (E : Env k) (p : Fin k → ℕ) : CCView k where
  pos := p
  visited := occ p
  edges := (E.N ×ˢ E.N).filter fun e => e.1 ∈ occ p ∧ E.H e.1 e.2

/-- The known edges are the edges at occupied nodes. -/
theorem Env.mem_edges {k : ℕ} (E : Env k) {p : Fin k → ℕ} {a b : ℕ} :
    (a, b) ∈ (E.view p).edges ↔ a ∈ occ p ∧ E.H a b := by
  simp only [Env.view, Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
  exact fun h => ⟨E.mem (E.symm h.2), E.mem h.2⟩

/-- The occupied nodes are nodes, include the root and are joined to it by occupied walks. -/
def Env.Good {k : ℕ} (E : Env k) (p : Fin k → ℕ) : Prop :=
  E.r ∈ occ p ∧ (∀ i, p i ∈ E.N) ∧ ∀ i, ∃ m, KW (E.view p) m E.r (p i)

/-- The macro program visits everything within `T` rounds. -/
def MOk {k : ℕ} (E : Env k) : MProg k → (Fin k → ℕ) → ℝ → Prop
  | .stop, p, T => 0 ≤ T ∧ E.N ⊆ occ p
  | .go L tgt c, p, T => GoSpec (E.view p) L tgt ∧ MOk E (c (E.view tgt)) tgt (T - L)

/-- A larger time bound is easier to meet. -/
theorem mok_mono {k : ℕ} {E : Env k} : ∀ {P : MProg k} {p : Fin k → ℕ} {T T' : ℝ}, T ≤ T' →
    MOk E P p T → MOk E P p T' := by
  intro P
  induction P with
  | stop => intro p T T' h h'; exact ⟨h'.1.trans h, h'.2⟩
  | go L tgt c ih => intro p T T' h h'; exact ⟨h'.1, ih _ (by linarith) h'.2⟩

/-- A known walk stays known when more nodes are visited. -/
theorem kw_view_mono {k : ℕ} {E : Env k} {p q : Fin k → ℕ} (h : occ p ⊆ occ q) {a : ℕ} :
    ∀ {m b : ℕ}, KW (E.view p) m a b → KW (E.view q) m a b := by
  intro m
  induction m with
  | zero => exact fun h => h
  | succ m ih =>
    rintro b ⟨z, hz, h', hb⟩
    exact ⟨z, h hz, ih h', hb.imp_right fun he => E.mem_edges.2
      ⟨h hz, (E.mem_edges.1 he).2⟩⟩

/-- A known walk ends at a node. -/
theorem kw_mem {k : ℕ} {E : Env k} {p : Fin k → ℕ} {a : ℕ} (ha : a ∈ E.N) (hp : ∀ i, p i ∈ E.N) :
    ∀ {m b : ℕ}, KW (E.view p) m a b → b ∈ E.N := by
  intro m
  cases m with
  | zero => intro b e; exact (show a = b from e) ▸ ha
  | succ m =>
    rintro b ⟨z, hz, _, rfl | he⟩
    · obtain ⟨i, rfl⟩ := mem_occ.1 hz; exact hp i
    · exact E.mem (E.mem_edges.1 he).2

/-- A planned move leaves no visited node empty. -/
theorem GoSpec.sub {k : ℕ} {E : Env k} {p tgt : Fin k → ℕ} {L : ℕ}
    (h : GoSpec (E.view p) L tgt) : occ p ⊆ occ tgt := fun v hv =>
  let ⟨i, _, hi⟩ := h.2.2 v hv; mem_occ.2 ⟨i, hi⟩

/-- A planned move keeps the team good. -/
theorem good_go {k : ℕ} {E : Env k} {p tgt : Fin k → ℕ} {L : ℕ} (hg : E.Good p)
    (h : GoSpec (E.view p) L tgt) : E.Good tgt :=
  ⟨h.sub hg.1, fun i => kw_mem (hg.2.1 i) hg.2.1 (h.2.1 i), fun i =>
    let ⟨m, hm⟩ := hg.2.2 i; ⟨m + L, kw_view_mono h.sub (kw_trans hm (h.2.1 i))⟩⟩

/-- The plan starts at the current positions. -/
theorem plan_zero {k : ℕ} (V : CCView k) (L : ℕ) (tgt : Fin k → ℕ) : plan V L tgt 0 = V.pos := by
  funext i
  unfold plan
  split
  · next h => exact h.2.choose_spec.1
  · rfl

/-- Each robot of a plan follows a known walk to its target. -/
theorem plan_spec {k : ℕ} {E : Env k} {p tgt : Fin k → ℕ} {L : ℕ}
    (h : GoSpec (E.view p) L tgt) (i : Fin k) :
    PathSpec (E.view p) L (p i) (tgt i) (fun j => plan (E.view p) L tgt j i) := by
  by_cases h1 : tgt i ≠ (E.view p).pos i
  · have h2 : tgt i ≠ (E.view p).pos i ∧ ∃ f, PathSpec (E.view p) L ((E.view p).pos i) (tgt i) f :=
      ⟨h1, kw_path (h.2.1 i)⟩
    have e : (fun j => plan (E.view p) L tgt j i) = h2.2.choose := by
      funext j; unfold plan; rw [dite_eq_left h2]
    rw [e]; exact h2.2.choose_spec
  · have e : ∀ j, plan (E.view p) L tgt j i = p i := by
      intro j; unfold plan; rw [dite_eq_right (fun h' => h1 h'.1)]; rfl
    have h1' : tgt i = p i := not_not.1 h1
    refine ⟨e 0, (e L).trans h1'.symm, fun j _ => ?_, fun j _ => Or.inl ((e j).trans (e _).symm)⟩
    change plan _ _ _ _ _ ∈ occ p
    rw [e]; exact mem_occ.2 ⟨i, rfl⟩

/-- The plan ends at the targets. -/
theorem plan_last {k : ℕ} {E : Env k} {p tgt : Fin k → ℕ} {L : ℕ}
    (h : GoSpec (E.view p) L tgt) : plan (E.view p) L tgt L = tgt :=
  funext fun i => (plan_spec h i).2.1

/-- During a plan every visited node stays occupied. -/
theorem plan_occ {k : ℕ} {E : Env k} {p tgt : Fin k → ℕ} {L : ℕ}
    (h : GoSpec (E.view p) L tgt) (j : ℕ) : occ p ⊆ occ (plan (E.view p) L tgt j) := by
  intro v hv
  obtain ⟨i, h1, h2⟩ := h.2.2 v hv
  refine mem_occ.2 ⟨i, ?_⟩
  unfold plan
  rw [dite_eq_right (fun h' => h'.1 (h2.trans h1.symm))]
  exact h1

/-- During a plan the team is good in every round. -/
theorem plan_good {k : ℕ} {E : Env k} {p tgt : Fin k → ℕ} {L : ℕ} (hg : E.Good p)
    (h : GoSpec (E.view p) L tgt) {j : ℕ} (hj : j ≤ L) : E.Good (plan (E.view p) L tgt j) := by
  have hk : ∀ i, KW (E.view p) j (p i) (plan (E.view p) L tgt j i) :=
    fun i => path_kw (plan_spec h i) j hj
  exact ⟨plan_occ h j hg.1, fun i => kw_mem (hg.2.1 i) hg.2.1 (hk i), fun i =>
    let ⟨m, hm⟩ := hg.2.2 i; ⟨m + j, kw_view_mono (plan_occ h j) (kw_trans hm (hk i))⟩⟩

/-! ### The labels of an instance -/

/-- The node with a given label. -/
def nd (w : CCWorld) (a : ℕ) : Fin w.n := if h : ∃ x, w.label x = a then h.choose else w.root

/-- `nd` inverts the labels. -/
theorem nd_label (w : CCWorld) (x : Fin w.n) : nd w (w.label x) = x := by
  have h : ∃ y, w.label y = w.label x := ⟨x, rfl⟩
  unfold nd
  rw [dite_eq_left h]
  exact w.label_inj h.choose_spec

/-- The radius is smaller than the number of nodes. -/
theorem radius_lt (w : CCWorld) : w.radius < w.n := by
  have hn : 0 < w.n := Fin.pos w.root
  refine (Finset.sup_lt_iff (by simpa using hn)).2 fun v _ => ?_
  obtain ⟨q, hq, hl⟩ := w.conn.exists_path_of_dist w.root v
  rw [← hl]
  simpa using hq.length_lt

/-- An instance with `n ≤ k` seen through its labels. -/
def envOf (w : CCWorld) (h : w.n ≤ w.k) : Env w.k where
  N := Finset.univ.image w.label
  H := fun a b => ∃ x y, w.label x = a ∧ w.label y = b ∧ w.G.Adj x y
  r := w.label w.root
  δ := fun a => w.G.dist w.root (nd w a)
  D := w.radius
  symm := fun ⟨x, y, hx, hy, e⟩ => ⟨y, x, hy, hx, e.symm⟩
  irrefl := fun a ⟨x, y, hx, hy, e⟩ => e.ne (w.label_inj (hx.trans hy.symm))
  mem := fun ⟨_, y, _, hy, _⟩ => Finset.mem_image.2 ⟨y, Finset.mem_univ _, hy⟩
  r_mem := Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  δ_zero := by
    intro v hv h0
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hv
    rw [nd_label, w.conn.dist_eq_zero_iff] at h0
    rw [h0]
  δ_pred := by
    intro v hv m hm
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hv
    rw [nd_label] at hm
    obtain ⟨q, hq⟩ := (w.conn.preconnected w.root x).exists_walk_length_eq_dist
    have ha : w.G.Adj (q.getVert m) x := by
      have := q.adj_getVert_succ (i := m) (by omega)
      rwa [q.getVert_of_length_le (i := m + 1) (by omega)] at this
    refine ⟨w.label (q.getVert m), ⟨_, x, rfl, rfl, ha⟩, ?_⟩
    rw [nd_label]
    have h1 := cc_dist_getVert_le w.conn q m
    have h2 := w.conn.dist_triangle (u := w.root) (v := q.getVert m) (w := x)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 ha] at h2
    omega
  δ_le := by
    intro v _
    exact Finset.le_sup (f := fun v => w.G.dist w.root v) (Finset.mem_univ _)
  D_lt := (radius_lt w).trans_le h
  card_le := (Finset.card_image_le.trans (by simp)).trans h

/-- The view through labels is the view of the model. -/
theorem view_labs (w : CCWorld) (h : w.n ≤ w.k) (X : Fin w.k → Fin w.n) :
    (envOf w h).view (labs w X) = ccView w X (Finset.univ.image X) := by
  have hocc : occ (labs w X) = (Finset.univ.image X).image w.label := by
    ext v; simp [occ, labs]
  have he : ((envOf w h).view (labs w X)).edges = (ccView w X (Finset.univ.image X)).edges := by
    ext ⟨a, b⟩
    rw [Env.mem_edges, hocc]
    simp only [ccView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      Prod.exists, envOf]
    constructor
    · rintro ⟨⟨_, ⟨i, rfl⟩, rfl⟩, x, y, hx, rfl, e⟩
      exact ⟨x, y, ⟨⟨i, (w.label_inj hx).symm⟩, e⟩, hx, rfl⟩
    · rintro ⟨x, y, ⟨⟨i, hi⟩, e⟩, rfl, rfl⟩
      exact ⟨⟨x, ⟨i, hi⟩, rfl⟩, x, y, rfl, rfl, e⟩
  unfold Env.view at he ⊢
  unfold ccView at he ⊢
  simp only at he ⊢
  rw [he, hocc]
  rfl

/-- A good occupied set is connected. -/
theorem conn_of_good (w : CCWorld) (h : w.n ≤ w.k) (X : Fin w.k → Fin w.n)
    (hg : (envOf w h).Good (labs w X)) : w.ConnectedAt X := by
  obtain ⟨i0, hi0⟩ := mem_occ.1 hg.1
  have hr : w.root ∈ Set.range X := ⟨i0, w.label_inj hi0⟩
  have key : ∀ m b, KW ((envOf w h).view (labs w X)) m (w.label w.root) b → ∀ y, w.label y = b →
      ∀ hy : y ∈ Set.range X, (w.G.induce (Set.range X)).Reachable ⟨w.root, hr⟩ ⟨y, hy⟩ := by
    intro m
    induction m with
    | zero =>
      intro b e y hy hy'
      have : w.root = y := w.label_inj ((show w.label w.root = b from e).trans hy.symm)
      subst this
      exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      rintro b ⟨z, hz, hk, he⟩ y hy hy'
      obtain ⟨i, rfl⟩ := mem_occ.1 hz
      have hR := ih _ hk (X i) rfl ⟨i, rfl⟩
      rcases he with he | he
      · have : X i = y := w.label_inj (he.trans hy.symm)
        subst this
        exact hR
      · obtain ⟨x, y', hx, hy2, ha⟩ := ((envOf w h).mem_edges.1 he).2
        have e1 : x = X i := w.label_inj hx
        have e2 : y' = y := w.label_inj (hy2.trans hy.symm)
        subst e1 e2
        exact hR.trans (SimpleGraph.Adj.reachable ha)
  have hall : ∀ a : Set.range X, (w.G.induce (Set.range X)).Reachable ⟨w.root, hr⟩ a := by
    rintro ⟨x, i, rfl⟩
    obtain ⟨m, hm⟩ := hg.2.2 i
    exact key m _ hm _ rfl _
  exact { preconnected := fun a b => (hall a).symm.trans (hall b), nonempty := ⟨⟨w.root, hr⟩⟩ }

/-- A macro program that is good at the level of labels is good as a sequence of rounds. -/
theorem compile_ok (w : CCWorld) (h : w.n ≤ w.k) : ∀ (P : MProg w.k) (X : Fin w.k → Fin w.n) (T : ℝ),
    (envOf w h).Good (labs w X) → MOk (envOf w h) P (labs w X) T →
    ∃ T' : ℕ, (T' : ℝ) ≤ T ∧ Fwd w (compile P ((envOf w h).view (labs w X))) X
      (Finset.univ.image X) T' := by
  intro P
  induction P with
  | stop =>
    rintro X T _ ⟨h0, hN⟩
    refine ⟨0, by simpa using h0, fun v => ?_⟩
    obtain ⟨i, hi⟩ := mem_occ.1 (hN (Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩))
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, w.label_inj hi⟩
  | go L tgt c ih =>
    rintro X T hg ⟨hs, hm⟩
    let Y : ℕ → Fin w.k → Fin w.n := fun j i => nd w (plan ((envOf w h).view (labs w X)) L tgt j i)
    have hY : ∀ j ≤ L, plan ((envOf w h).view (labs w X)) L tgt j = labs w (Y j) := by
      intro j hj
      funext i
      obtain ⟨x, _, hx⟩ := Finset.mem_image.1 ((plan_good hg hs hj).2.1 i)
      change _ = w.label (nd w _)
      rw [← hx, nd_label]
    have hY0 : Y 0 = X := by
      funext i
      change nd w (plan _ _ _ 0 i) = X i
      rw [plan_zero]; exact nd_label w _
    have hYL : labs w (Y L) = tgt := by rw [← hY L le_rfl, plan_last hs]
    have hsub : Finset.univ.image X ⊆ Finset.univ.image (Y L) := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, hj⟩ := mem_occ.1 (hs.sub (mem_occ.2 ⟨i, rfl⟩))
      rw [← hYL] at hj
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, w.label_inj hj⟩
    obtain ⟨T', hT, hF⟩ := ih ((envOf w h).view tgt) (Y L) (T - L) (by
      rw [hYL]; exact good_go hg hs) (by rw [hYL]; exact hm)
    refine ⟨T' + L, by push_cast; linarith, ?_⟩
    have hL := hs.1
    have := play_ok w Y L (Finset.univ.image X)
      (fun V' => compile (c V') V') T' (plan ((envOf w h).view (labs w X)) L tgt) hY
      (fun j hj i => ?_) (fun j hj => conn_of_good w h _ (by rw [← hY j hj]; exact plan_good hg hs hj))
      (fun j hj => ?_) ?_ (L - 1) 0 ((envOf w h).view (labs w X)) (by omega)
    · rw [show L - 1 + 1 = L by omega, hY0] at this
      exact this
    · have e1 := congrFun (hY j (by omega)) i
      have e2 := congrFun (hY (j + 1) hj) i
      rcases (plan_spec hs i).2.2.2 j hj with e | e
      · left
        simp only [e1, e2] at e
        exact (w.label_inj e).symm
      · right
        simp only [e1, e2] at e
        obtain ⟨x, y, hx, hy, ha⟩ := ((envOf w h).mem_edges.1 e).2
        rwa [w.label_inj hx, w.label_inj hy] at ha
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      have := (plan_spec hs i).2.2.1 j hj
      change plan ((envOf w h).view (labs w X)) L tgt j i ∈ occ (labs w X) at this
      rw [show plan ((envOf w h).view (labs w X)) L tgt j i = w.label (Y j i) from
        congrFun (hY j (by omega)) i] at this
      obtain ⟨i', hi'⟩ := mem_occ.1 this
      exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, w.label_inj hi'⟩
    · rw [Finset.union_eq_right.2 hsub, ← view_labs w h, hYL]
      rw [hYL] at hF
      exact hF

/-! ### Counting robots -/

/-- The number of robots on `v`. -/
def cnt {k : ℕ} (p : Fin k → ℕ) (v : ℕ) : ℕ := (Finset.univ.filter fun i => p i = v).card

/-- The robots on the occupied nodes add up to `k`. -/
theorem sum_cnt {k : ℕ} (p : Fin k → ℕ) : ∑ v ∈ occ p, cnt p v = k := by
  have := Finset.card_eq_sum_card_image p Finset.univ
  simpa [occ, cnt] using this.symm

/-- Old nodes only lose robots and every new node has one robot. -/
def Mono {k : ℕ} (p q : Fin k → ℕ) : Prop :=
  occ p ⊆ occ q ∧ (∀ v ∈ occ p, cnt q v ≤ cnt p v) ∧ ∀ v ∉ occ p, cnt q v ≤ 1

/-- `Mono` is reflexive. -/
theorem Mono.refl {k : ℕ} (p : Fin k → ℕ) : Mono p p := by
  refine ⟨subset_rfl, fun _ _ => le_rfl, fun v hv => ?_⟩
  have : cnt p v = 0 := by
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ e => hv (mem_occ.2 ⟨i, e⟩)
  omega

/-- `Mono` is transitive. -/
theorem Mono.trans {k : ℕ} {p q s : Fin k → ℕ} (h : Mono p q) (h' : Mono q s) : Mono p s := by
  refine ⟨h.1.trans h'.1, fun v hv => (h'.2.1 v (h.1 hv)).trans (h.2.1 v hv), fun v hv => ?_⟩
  by_cases hq : v ∈ occ q
  · exact (h'.2.1 v hq).trans (h.2.2 v hv)
  · exact h'.2.2 v hq

/-- Sources that used all their `a` spare robots have visited `a` new nodes each. -/
theorem count_drop {k : ℕ} {p q : Fin k → ℕ} (h : Mono p q) {A : Finset ℕ} {a : ℕ}
    (hA : A ⊆ occ p) (h1 : ∀ c ∈ A, cnt q c ≤ 1) (h2 : ∀ c ∈ A, 1 + a ≤ cnt p c) :
    (occ p).card + a * A.card ≤ (occ q).card := by
  have e1 := sum_cnt q
  rw [← Finset.sum_sdiff h.1] at e1
  have e2 : ∑ v ∈ occ q \ occ p, cnt q v ≤ (occ q \ occ p).card := by
    have := Finset.sum_le_card_nsmul (occ q \ occ p) (cnt q) 1
      fun v hv => h.2.2 v (Finset.mem_sdiff.1 hv).2
    simpa using this
  have e3 : ∑ v ∈ occ p, (cnt q v + if v ∈ A then a else 0) ≤ ∑ v ∈ occ p, cnt p v := by
    refine Finset.sum_le_sum fun v hv => ?_
    split
    · next hv' => have := h1 v hv'; have := h2 v hv'; omega
    · simpa using h.2.1 v hv
  rw [sum_cnt, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 hA] at e3
  simp only [Finset.sum_const, smul_eq_mul] at e3
  rw [Finset.card_sdiff_of_subset h.1] at e2
  have := Finset.card_le_card h.1
  rw [Nat.mul_comm]
  omega

/-- At most `k` nodes are occupied. -/
theorem occ_card_le {k : ℕ} (p : Fin k → ℕ) : (occ p).card ≤ k := by
  simpa [occ] using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := p)

/-! ### The specifications of the moves -/

/-- Regroup: nobody leaves the visited nodes, every source of `A` gets `a` spare robots. -/
def RG {k : ℕ} (V : CCView k) (A : Finset ℕ) (a L : ℕ) (tgt : Fin k → ℕ) : Prop :=
  GoSpec V L tgt ∧ (∀ i, tgt i ∈ V.visited) ∧ ∀ c ∈ A, 1 + a ≤ cnt tgt c

/-- One layer: a maximal placement of robots standing on sources onto distinct unvisited nodes with
known walks of length at most `j`. -/
def LS {k : ℕ} (V : CCView k) (A : Finset ℕ) (j : ℕ) (tgt : Fin k → ℕ) : Prop :=
  GoSpec V j tgt ∧ (∀ i, tgt i = V.pos i ∨ (V.pos i ∈ A ∧ tgt i ∉ V.visited)) ∧
    (∀ v ∉ V.visited, cnt tgt v ≤ 1) ∧
    ∀ c ∈ A, ∀ y ∉ V.visited, KW V j c y → (∃ i, tgt i = y) ∨ cnt tgt c ≤ 1

/-- Sources: visited nodes with a known walk of length at most `d` from the root, at most as many as
spare robots, among them a nearest one for every known unvisited node. -/
def SRC {k : ℕ} (V : CCView k) (r d : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ V.visited ∧ (∀ c ∈ A, KW V d r c) ∧ A.card + V.visited.card ≤ k ∧
    ∀ c ∈ V.visited, KW V d r c → ∀ y ∉ V.visited, ∀ m, KW V m c y → ∃ c' ∈ A, KW V m c' y

/-- One step of the group from `q` to its neighbour `u`: all spare robots arrive at `u`. -/
def DS {k : ℕ} (V : CCView k) (u : ℕ) (tgt : Fin k → ℕ) : Prop :=
  GoSpec V 1 tgt ∧ (∃ i, tgt i = u) ∧ 1 + k ≤ cnt tgt u + (occ tgt).card

/-- Some assignment with property `P`, if there is one. -/
def pick {k : ℕ} (P : (Fin k → ℕ) → Prop) : Fin k → ℕ := if h : ∃ t, P t then h.choose else fun _ => 0

/-- `pick` satisfies a satisfiable property. -/
theorem pick_spec {k : ℕ} {P : (Fin k → ℕ) → Prop} (h : ∃ t, P t) : P (pick P) := by
  unfold pick; rw [dite_eq_left h]; exact h.choose_spec

/-- Some finite set with property `P`, if there is one. -/
def pickSet (P : Finset ℕ → Prop) : Finset ℕ := if h : ∃ t, P t then h.choose else ∅

/-- `pickSet` satisfies a satisfiable property. -/
theorem pickSet_spec {P : Finset ℕ → Prop} (h : ∃ t, P t) : P (pickSet P) := by
  unfold pickSet; rw [dite_eq_left h]; exact h.choose_spec

/-! ### The moves exist -/

/-- Robots `Sp` can be shared out so that each node of `A` gets at least `a` of them. -/
theorem distribute {k : ℕ} (a r : ℕ) (A : Finset ℕ) : ∀ Sp : Finset (Fin k), a * A.card ≤ Sp.card →
    ∃ f : Fin k → ℕ, (∀ i, f i ∈ A ∨ f i = r) ∧ ∀ c ∈ A, a ≤ (Sp.filter fun i => f i = c).card := by
  induction A using Finset.induction_on with
  | empty => intro Sp _; exact ⟨fun _ => r, fun _ => Or.inr rfl, by simp⟩
  | insert c A hc ih =>
    intro Sp h
    rw [Finset.card_insert_of_notMem hc, Nat.mul_add, Nat.mul_one] at h
    obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq (show a ≤ Sp.card by omega)
    obtain ⟨f, hf, hf'⟩ := ih (Sp \ U) (by rw [Finset.card_sdiff_of_subset hU]; omega)
    refine ⟨fun i => if i ∈ U then c else f i, fun i => ?_, fun b hb => ?_⟩
    · by_cases hi : i ∈ U
      · left; simp [hi]
      · simp only [hi, ite_false, Finset.mem_insert]
        exact (hf i).imp_left Or.inr
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [← hUc]
        exact Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨hU hi, by simp [hi]⟩
      · refine (hf' b hb).trans (Finset.card_le_card fun i hi => ?_)
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
        obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h1
        exact Finset.mem_filter.2 ⟨h3, by simp [h4, h2]⟩

/-- A known walk between occupied nodes can be reversed. -/
theorem kw_symm {k : ℕ} {E : Env k} {p : Fin k → ℕ} {a : ℕ} :
    ∀ {m b : ℕ}, b ∈ occ p → KW (E.view p) m a b → KW (E.view p) m b a := by
  intro m
  induction m with
  | zero => intro b _ h; exact (show a = b from h).symm
  | succ m ih =>
    rintro b hb ⟨z, hz, h, he⟩
    have h1 : KW (E.view p) 1 b z := ⟨b, hb, rfl, he.imp Eq.symm fun h =>
      E.mem_edges.2 ⟨hb, E.symm (E.mem_edges.1 h).2⟩⟩
    have := kw_trans h1 (ih hz h)
    rwa [Nat.add_comm] at this

/-- Every occupied node has an occupied walk of length at most `e` from the root. -/
def Env.HS {k : ℕ} (E : Env k) (e : ℕ) (p : Fin k → ℕ) : Prop := ∀ v ∈ occ p, KW (E.view p) e E.r v

/-- All nodes within distance `d` of the root are occupied. -/
def Env.BV {k : ℕ} (E : Env k) (d : ℕ) (p : Fin k → ℕ) : Prop := ∀ v ∈ E.N, E.δ v ≤ d → v ∈ occ p

/-- The spare robots can regroup on the sources by way of the root. -/
theorem exists_regroup {k : ℕ} {E : Env k} {p : Fin k → ℕ} {A : Finset ℕ} {a d e : ℕ}
    (hg : E.Good p) (he : E.HS e p) (h1 : 1 ≤ e + d) (hA : A ⊆ occ p)
    (hd : ∀ c ∈ A, KW (E.view p) d E.r c) (ha : a * A.card + (occ p).card ≤ k) :
    ∃ tgt, RG (E.view p) A a (e + d) tgt := by
  have hgu : ∀ v : ℕ, ∃ i, v ∈ occ p → p i = v := fun v => by
    by_cases hv : v ∈ occ p
    · obtain ⟨i, hi⟩ := mem_occ.1 hv; exact ⟨i, fun _ => hi⟩
    · obtain ⟨i, _⟩ := mem_occ.1 hg.1; exact ⟨i, fun h => absurd h hv⟩
  choose g hgp using hgu
  have hinj : ((occ p).image g).card = (occ p).card :=
    Finset.card_image_of_injOn fun x hx y hy h => by
      rw [← hgp x hx, ← hgp y hy, h]
  obtain ⟨f, hf, hf'⟩ := distribute a E.r A (Finset.univ \ (occ p).image g) (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hinj, Finset.card_univ, Fintype.card_fin]
    omega)
  have hfo : ∀ i, f i ∈ occ p := fun i => (hf i).elim (fun h => hA h) fun h => h ▸ hg.1
  refine ⟨fun i => if i ∈ (occ p).image g then p i else f i, ⟨h1, fun i => ?_, fun v hv => ?_⟩,
    fun i => ?_, fun c hc => ?_⟩
  · have hpi : p i ∈ occ p := mem_occ.2 ⟨i, rfl⟩
    by_cases hi : i ∈ (occ p).image g
    · simp only [hi, ite_true]
      exact kw_le hpi (Nat.zero_le _) (show KW (E.view p) 0 (p i) (p i) from rfl)
    · simp only [hi, ite_false]
      refine kw_trans (kw_symm hpi (he _ hpi)) ?_
      rcases hf i with h | h
      · exact hd _ h
      · rw [h]; exact kw_le hg.1 (Nat.zero_le _) (show KW (E.view p) 0 E.r E.r from rfl)
  · refine ⟨g v, hgp v hv, ?_⟩
    have : g v ∈ (occ p).image g := Finset.mem_image.2 ⟨v, hv, rfl⟩
    simp only [this, ite_true]; exact hgp v hv
  · by_cases hi : i ∈ (occ p).image g
    · simp only [hi, ite_true]; exact mem_occ.2 ⟨i, rfl⟩
    · simp only [hi, ite_false]; exact hfo i
  · have hcg : g c ∈ (occ p).image g := Finset.mem_image.2 ⟨c, hA hc, rfl⟩
    have hn : g c ∉ (Finset.univ \ (occ p).image g).filter fun i => f i = c := fun h =>
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).2 hcg
    have := hf' c hc
    refine (show 1 + a ≤ (insert (g c) ((Finset.univ \ (occ p).image g).filter
      fun i => f i = c)).card by rw [Finset.card_insert_of_notMem hn]; omega).trans ?_
    refine Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simp only [hcg, ite_true]; exact hgp c (hA hc)
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hi
      simp only [(Finset.mem_sdiff.1 h2).2, ite_false]; exact h3

/-- A maximal placement for one layer exists. -/
theorem exists_layer {k : ℕ} {E : Env k} {p : Fin k → ℕ} {A : Finset ℕ} {j : ℕ}
    (hj : 1 ≤ j) (hA : A ⊆ occ p) : ∃ tgt, LS (E.view p) A j tgt := by
  by_contra hno
  have key : ∀ m, ∃ tgt, GoSpec (E.view p) j tgt ∧
      (∀ i, tgt i = p i ∨ (p i ∈ A ∧ tgt i ∉ occ p)) ∧ (∀ v ∉ occ p, cnt tgt v ≤ 1) ∧
      m ≤ (occ tgt).card := by
    intro m
    induction m with
    | zero =>
      exact ⟨p, ⟨hj, fun i => kw_le (mem_occ.2 ⟨i, rfl⟩) (Nat.zero_le _)
        (show KW (E.view p) 0 (p i) (p i) from rfl), fun v hv =>
          let ⟨i, hi⟩ := mem_occ.1 hv; ⟨i, hi, hi⟩⟩, fun i => Or.inl rfl, (Mono.refl p).2.2,
        Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨tgt, h1, h2, h3, h4⟩ := ih
      by_contra hmax
      refine hno ⟨tgt, h1, h2, h3, fun c hc y hy hk => ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨hy', hc2⟩ := hcon
      obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.1 hc2
      have hi := (Finset.mem_filter.1 hi).2
      have hi' := (Finset.mem_filter.1 hi').2
      have hco : c ∈ occ p := hA hc
      have hp : ∀ x, tgt x = c → p x = c := fun x hx =>
        (h2 x).elim (fun h => h.symm.trans hx) fun h => absurd (hx ▸ hco) h.2
      have hu : ∀ x, x ≠ i → Function.update tgt i y x = tgt x := fun x hx =>
        Function.update_of_ne hx _ _
      refine hmax ⟨Function.update tgt i y, ⟨hj, fun x => ?_, fun v hv => ?_⟩, fun x => ?_,
        fun v hv => ?_, ?_⟩
      · by_cases hx : x = i
        · subst hx
          rw [Function.update_self]
          change KW _ _ (p x) _
          rw [hp x hi]; exact hk
        · rw [hu x hx]; exact h1.2.1 x
      · obtain ⟨x, hx1, hx2⟩ := h1.2.2 v hv
        by_cases hx : x = i
        · subst hx
          refine ⟨i', (hp i' hi').trans (hi.symm.trans hx2), ?_⟩
          rw [hu i' (Ne.symm hne)]; exact hi'.trans (hi.symm.trans hx2)
        · exact ⟨x, hx1, (hu x hx).trans hx2⟩
      · by_cases hx : x = i
        · subst hx
          rw [Function.update_self]; exact Or.inr ⟨(hp x hi).symm ▸ hc, hy⟩
        · rw [hu x hx]; exact h2 x
      · by_cases hvy : v = y
        · subst hvy
          refine Finset.card_le_one.2 fun x hx x' hx' => ?_
          have : ∀ x, Function.update tgt i v x = v → x = i := fun x hx => by
            by_contra hxi
            rw [hu x hxi] at hx
            exact hy' x hx
          rw [this x (Finset.mem_filter.1 hx).2, this x' (Finset.mem_filter.1 hx').2]
        · refine (Finset.card_le_card fun x hx => ?_).trans (h3 v hv)
          have hx := (Finset.mem_filter.1 hx).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          by_cases hxi : x = i
          · subst hxi; rw [Function.update_self] at hx; exact absurd hx.symm hvy
          · rwa [hu x hxi] at hx
      · have hyo : y ∉ occ tgt := fun h => let ⟨x, hx⟩ := mem_occ.1 h; hy' x hx
        have : insert y (occ tgt) ⊆ occ (Function.update tgt i y) := by
          intro b hb
          rcases Finset.mem_insert.1 hb with rfl | hb
          · exact mem_occ.2 ⟨i, Function.update_self ..⟩
          · obtain ⟨x, rfl⟩ := mem_occ.1 hb
            by_cases hx : x = i
            · subst hx
              exact mem_occ.2 ⟨i', (hu i' (Ne.symm hne)).trans (hi'.trans hi.symm)⟩
            · exact mem_occ.2 ⟨x, hu x hx⟩
        have := Finset.card_le_card this
        rw [Finset.card_insert_of_notMem hyo] at this
        omega
  obtain ⟨tgt, _, _, _, h⟩ := key (k + 1)
  have := occ_card_le tgt
  omega

/-- Occupied nodes are nodes. -/
theorem occ_sub {k : ℕ} {E : Env k} {p : Fin k → ℕ} (hg : E.Good p) : occ p ⊆ E.N := fun _ hv =>
  let ⟨i, hi⟩ := mem_occ.1 hv; hi ▸ hg.2.1 i

/-- At most as many sources as unvisited nodes suffice. -/
theorem exists_sources {k : ℕ} {E : Env k} {p : Fin k → ℕ} (hg : E.Good p) (d : ℕ) :
    ∃ A, SRC (E.view p) E.r d A := by
  let Q : ℕ → ℕ → Prop := fun y m => ∃ c, c ∈ occ p ∧ KW (E.view p) d E.r c ∧ KW (E.view p) m c y
  let Y : Finset ℕ := (E.N \ occ p).filter fun y => ∃ m, Q y m
  have hc : ∀ y, ∃ c, ∀ h : ∃ m, Q y m, c ∈ occ p ∧ KW (E.view p) d E.r c ∧
      KW (E.view p) (Nat.find h) c y := fun y => by
    by_cases h : ∃ m, Q y m
    · obtain ⟨c, hc⟩ := Nat.find_spec h; exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  refine ⟨Y.image c, fun x hx => ?_, fun x hx => ?_, ?_, fun x hx hd y hy m hm => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (hc y (Finset.mem_filter.1 hy).2).1
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (hc y (Finset.mem_filter.1 hy).2).2.1
  · have h1 : (Y.image c).card ≤ (E.N \ occ p).card :=
      Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
    rw [Finset.card_sdiff_of_subset (occ_sub hg)] at h1
    have h2 := Finset.card_le_card (occ_sub hg)
    have h3 := E.card_le
    change (Y.image c).card + (occ p).card ≤ k
    omega
  · have hQ : ∃ m, Q y m := ⟨m, x, hx, hd, hm⟩
    have hyN : y ∈ E.N := kw_mem (occ_sub hg hx) hg.2.1 hm
    have h := hc y hQ
    exact ⟨c y, Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hyN, hy⟩, hQ⟩, rfl⟩,
      kw_le h.1 (Nat.find_min' hQ ⟨x, hx, hd, hm⟩) h.2.2⟩

/-- The group can take one step of the search and leave a robot behind. -/
theorem exists_step {k : ℕ} {E : Env k} {p : Fin k → ℕ} {q u : ℕ} (hg : E.Good p)
    (hq : q ∈ occ p) (hc : 1 + k ≤ cnt p q + (occ p).card) (hu : E.H q u) :
    ∃ tgt, DS (E.view p) u tgt := by
  obtain ⟨g, hg1⟩ := mem_occ.1 hq
  have hqu : u ≠ q := fun h => E.irrefl q (h ▸ hu)
  let tgt : Fin k → ℕ := fun i => if p i = q ∧ i ≠ g then u else p i
  have hstay : ∀ i, ¬ (p i = q ∧ i ≠ g) → tgt i = p i := fun i h => ite_eq_right h
  have hmove : ∀ i, (p i = q ∧ i ≠ g) → tgt i = u := fun i h => ite_eq_left h
  have hspec : ∀ v ∈ occ p, ∃ i, p i = v ∧ tgt i = v := fun v hv => by
    by_cases hvq : v = q
    · subst hvq; exact ⟨g, hg1, (hstay g fun h => h.2 rfl).trans hg1⟩
    · obtain ⟨i, hi⟩ := mem_occ.1 hv
      exact ⟨i, hi, (hstay i fun h => hvq (hi.symm.trans h.1)).trans hi⟩
  have hsub : occ p ⊆ occ tgt := fun v hv => let ⟨i, _, h⟩ := hspec v hv
    mem_occ.2 ⟨i, h⟩
  have hm : ((Finset.univ.filter fun i => p i = q).erase g).card = cnt p q - 1 :=
    Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg1⟩)
  have hme : ∀ i ∈ (Finset.univ.filter fun i => p i = q).erase g, tgt i = u := fun i hi =>
    let ⟨h1, h2⟩ := Finset.mem_erase.1 hi
    hmove i ⟨(Finset.mem_filter.1 h2).2, h1⟩
  have hcu : cnt p q - 1 ≤ cnt tgt u := by
    rw [← hm]
    exact Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hme i hi⟩
  have hgo : GoSpec (E.view p) 1 tgt := by
    refine ⟨le_rfl, fun i => ?_, hspec⟩
    refine ⟨p i, mem_occ.2 ⟨i, rfl⟩, rfl, ?_⟩
    by_cases h : p i = q ∧ i ≠ g
    · right; rw [hmove i h, h.1]; exact E.mem_edges.2 ⟨hq, hu⟩
    · left; exact (hstay i h).symm
  have hpos : 1 ≤ cnt p q := Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg1⟩⟩
  refine ⟨tgt, hgo, ?_⟩
  by_cases huo : u ∈ occ p
  · obtain ⟨x, hx, hx'⟩ := hspec u huo
    refine ⟨⟨x, hx'⟩, ?_⟩
    have hn : x ∉ (Finset.univ.filter fun i => p i = q).erase g := fun h =>
      hqu (hx.symm.trans (Finset.mem_filter.1 (Finset.mem_erase.1 h).2).2)
    have h1 : cnt p q ≤ cnt tgt u := by
      have : (insert x ((Finset.univ.filter fun i => p i = q).erase g)).card ≤ cnt tgt u := by
        refine Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hx'
        · exact hme i hi
      rw [Finset.card_insert_of_notMem hn, hm] at this
      omega
    have := Finset.card_le_card hsub
    omega
  · have h1 : (occ p).card + 1 ≤ E.N.card := by
      rw [← Finset.card_insert_of_notMem huo]
      exact Finset.card_le_card (Finset.insert_subset (E.mem hu) (occ_sub hg))
    have h2 := E.card_le
    obtain ⟨i, hi⟩ : ((Finset.univ.filter fun i => p i = q).erase g).Nonempty :=
      Finset.card_pos.1 (by omega)
    have h3 := hme i hi
    refine ⟨⟨i, h3⟩, ?_⟩
    have h4 : (occ p).card + 1 ≤ (occ tgt).card := by
      rw [← Finset.card_insert_of_notMem huo]
      exact Finset.card_le_card (Finset.insert_subset (mem_occ.2 ⟨i, h3⟩) hsub)
    omega

/-! ### The program -/

/-- Every known neighbour is visited. -/
def closed {k : ℕ} (V : CCView k) : Prop := ∀ e ∈ V.edges, e.2 ∈ V.visited

/-- Depth-first search by the group of spare robots; `W` are the nodes it has met, the list is the
stack. -/
def dfs {k : ℕ} : ℕ → Finset ℕ → List ℕ → CCView k → MProg k
  | 0, _, _, _ => .stop
  | _ + 1, _, [], _ => .stop
  | f + 1, W, q :: s, V =>
    if h : ∃ u, (q, u) ∈ V.edges ∧ u ∉ W then
      .go 1 (pick (DS V h.choose)) (dfs f (insert h.choose W) (h.choose :: q :: s))
    else match s with
      | [] => .stop
      | q' :: s' => .go 1 (pick (DS V q')) (dfs f W (q' :: s'))

/-- `m` layers, from layer `j + 1` on. -/
def layers {k : ℕ} (A : Finset ℕ) : ℕ → ℕ → (CCView k → MProg k) → CCView k → MProg k
  | 0, _, c, V => c V
  | m + 1, j, c, V => .go (j + 1) (pick (LS V A (j + 1))) (layers A m (j + 1) c)

/-- The repetitions of one iteration: regroup on the sources, grow `e - d` layers, keep the sources
that have no spare robot left. -/
def rep {k : ℕ} (d e : ℕ) (done abort : CCView k → MProg k) :
    ℕ → Finset ℕ → CCView k → MProg k
  | 0, _, V => abort V
  | f + 1, A, V =>
    if A = ∅ then done V else
      .go (e + d) (pick (RG V A ((k - V.visited.card) / A.card) (e + d)))
        (layers A (e - d) 0 fun V' =>
          if 2 * (A.filter fun c => cnt V'.pos c ≤ 1).card < A.card ∧
              (A.filter fun c => cnt V'.pos c ≤ 1).card + V'.visited.card ≤ k then
            rep d e done abort f (A.filter fun c => cnt V'.pos c ≤ 1) V'
          else abort V')

/-- The next target depth. -/
def stp (d : ℕ) : ℕ := d + Nat.sqrt d + 1

/-- The main loop; `d` is a depth up to which everything is visited. -/
def mainP {k : ℕ} (r : ℕ) : ℕ → ℕ → CCView k → MProg k
  | 0, _, _ => .stop
  | f + 1, d, V =>
    if closed V then .stop
    else if k ^ 2 ≤ d ^ 3 then
      .go (stp d + 0) (pick (RG V {r} (k - V.visited.card) (stp d + 0))) (dfs (2 * k + 2) {r} [r])
    else if d < Nat.log 2 k ^ 2 then
      .go (stp d + 0) (pick (RG V {r} (k - V.visited.card) (stp d + 0))) fun V' =>
        .go (d + 1) (pick (LS V' {r} (d + 1))) (mainP r f (d + 1))
    else rep d (stp d) (mainP r f (stp d)) (mainP r f d) (k + 1) (pickSet (SRC V r d)) V

/-- **The program**: the repaired exploration, then its replay backwards. -/
def ccProg : CCAlgo := algoOf fun k V =>
  if h : 0 < k then withBack (compile (mainP (V.pos ⟨0, h⟩) (2 * k + 1) 0 V) V) V.pos [] else .stop

/-! ### What a move achieves -/

/-- A walk of length at most `m` in the graph itself. -/
def Env.DW {k : ℕ} (E : Env k) : ℕ → ℕ → ℕ → Prop
  | 0, a, b => a = b
  | m + 1, a, b => ∃ z, E.DW m a z ∧ (z = b ∨ E.H z b)

/-- A walk may wait for one step. -/
theorem dw_succ {k : ℕ} {E : Env k} {m a b : ℕ} (h : E.DW m a b) : E.DW (m + 1) a b :=
  ⟨b, h, Or.inl rfl⟩

/-- A walk of length at most `m` has length at most every `m' ≥ m`. -/
theorem dw_le {k : ℕ} {E : Env k} {m m' a b : ℕ} (hm : m ≤ m') (h : E.DW m a b) : E.DW m' a b := by
  induction m', hm using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact dw_succ ih

/-- A known walk is a walk. -/
theorem kw_dw {k : ℕ} {E : Env k} {p : Fin k → ℕ} {a : ℕ} : ∀ {m b : ℕ},
    KW (E.view p) m a b → E.DW m a b := by
  intro m
  induction m with
  | zero => exact fun h => h
  | succ m ih => rintro b ⟨z, _, h, hb⟩; exact ⟨z, ih h, hb.imp_right fun e => (E.mem_edges.1 e).2⟩

/-- If the `m`-ball of `a` is occupied, a walk of length `m + 1` from `a` is known. -/
theorem dw_kw {k : ℕ} {E : Env k} {p : Fin k → ℕ} {a m : ℕ} (hb : ∀ y, E.DW m a y → y ∈ occ p) :
    ∀ j ≤ m + 1, ∀ y, E.DW j a y → KW (E.view p) j a y := by
  intro j
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih =>
    rintro hj y ⟨z, hz, hy⟩
    have hzo : z ∈ occ p := hb z (dw_le (by omega) hz)
    exact ⟨z, hzo, ih (by omega) z hz, hy.imp_right fun h => E.mem_edges.2 ⟨hzo, h⟩⟩

/-- A visited ball stays visited. -/
theorem bv_mono {k : ℕ} {E : Env k} {p q : Fin k → ℕ} {d : ℕ} (h : occ p ⊆ occ q) (hb : E.BV d p) :
    E.BV d q := fun v hv hd => h (hb v hv hd)

/-- Inside the visited ball the distances from the root are known. -/
theorem geo {k : ℕ} {E : Env k} {p : Fin k → ℕ} {d : ℕ} (hb : E.BV d p) :
    ∀ m ≤ d, ∀ v ∈ E.N, E.δ v = m → KW (E.view p) m E.r v := by
  intro m
  induction m with
  | zero => intro _ v hv h; exact (E.δ_zero v hv h).symm
  | succ m ih =>
    intro hm v hv h
    obtain ⟨u, hu, hd⟩ := E.δ_pred v hv m h
    have hun : u ∈ E.N := E.mem (E.symm hu)
    have huo := hb u hun (by omega)
    exact ⟨u, huo, ih (by omega) u hun hd, Or.inr (E.mem_edges.2 ⟨huo, hu⟩)⟩

/-- Regrouping does not change the occupied nodes. -/
theorem RG.occ_eq {k : ℕ} {E : Env k} {p tgt : Fin k → ℕ} {A : Finset ℕ} {a L : ℕ}
    (h : RG (E.view p) A a L tgt) : occ tgt = occ p :=
  Finset.Subset.antisymm (fun _ hv => let ⟨i, hi⟩ := mem_occ.1 hv; hi ▸ h.2.1 i) h.1.sub

/-- `HS` depends on the occupied nodes only. -/
theorem hs_of_eq {k : ℕ} {E : Env k} {p q : Fin k → ℕ} {e : ℕ} (h : occ q = occ p)
    (hs : E.HS e p) : E.HS e q := fun v hv => kw_view_mono h.ge (hs v (h ▸ hv))

/-- In a layer old nodes only lose robots and new nodes get one. -/
theorem LS.mono {k : ℕ} {E : Env k} {p tgt : Fin k → ℕ} {A : Finset ℕ} {j : ℕ}
    (h : LS (E.view p) A j tgt) : Mono p tgt := by
  refine ⟨h.1.sub, fun v hv => Finset.card_le_card fun i hi => ?_, h.2.2.1⟩
  have hi := (Finset.mem_filter.1 hi).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  exact (h.2.1 i).elim (fun h' => h'.symm.trans hi) fun h' => absurd (hi ▸ hv) h'.2

/-- The nodes of a layer lie within the target depth. -/
theorem LS.hs {k : ℕ} {E : Env k} {p tgt : Fin k → ℕ} {A : Finset ℕ} {j d e : ℕ}
    (h : LS (E.view p) A j tgt) (hg : E.Good p) (hA : ∀ c ∈ A, KW (E.view p) d E.r c)
    (hd : d + j ≤ e) (hs : E.HS e p) : E.HS e tgt := by
  intro v hv
  obtain ⟨i, rfl⟩ := mem_occ.1 hv
  refine kw_view_mono h.1.sub ?_
  rcases h.2.1 i with h' | h'
  · rw [h']; exact hs _ (mem_occ.2 ⟨i, rfl⟩)
  · exact kw_le hg.1 hd (kw_trans (hA _ h'.1) (h.1.2.1 i))

/-! ### The layers -/

/-- The state after `j` layers of a repetition that started in `p₀`. -/
def LInv {k : ℕ} (E : Env k) (A : Finset ℕ) (e : ℕ) (p₀ : Fin k → ℕ) (j : ℕ) (p : Fin k → ℕ) :
    Prop :=
  E.Good p ∧ Mono p₀ p ∧ E.HS e p ∧ ∀ c ∈ A, 2 ≤ cnt p c → ∀ y, E.DW j c y → y ∈ occ p

/-- One more layer keeps the invariant of the repetition. -/
theorem layer_step {k : ℕ} {E : Env k} {A : Finset ℕ} {d e j : ℕ} {p₀ p tgt : Fin k → ℕ}
    (hA : A ⊆ occ p₀) (hd : ∀ c ∈ A, KW (E.view p₀) d E.r c) (hj : d + (j + 1) ≤ e)
    (h : LInv E A e p₀ j p) (hl : LS (E.view p) A (j + 1) tgt) : LInv E A e p₀ (j + 1) tgt := by
  obtain ⟨hg, hm, hs, hb⟩ := h
  refine ⟨good_go hg hl.1, hm.trans hl.mono,
    hl.hs hg (fun c hc => kw_view_mono hm.1 (hd c hc)) hj hs, fun c hc h2 y hy => ?_⟩
  have hco : c ∈ occ p := hm.1 (hA hc)
  have hb' := hb c hc (h2.trans (hl.mono.2.1 c hco))
  by_cases hyo : y ∈ occ p
  · exact hl.1.sub hyo
  · rcases hl.2.2.2 c hc y hyo (dw_kw hb' (j + 1) le_rfl y hy) with h' | h'
    · exact mem_occ.2 h'
    · omega

/-- `D` layers take at most `D * D` rounds. -/
theorem layers_ok {k : ℕ} {E : Env k} {A : Finset ℕ} {d e D : ℕ} {p₀ : Fin k → ℕ} (hA : A ⊆ occ p₀)
    (hd : ∀ c ∈ A, KW (E.view p₀) d E.r c) (hD : d + D ≤ e) (c : CCView k → MProg k) (T : ℝ)
    (hc : ∀ p, LInv E A e p₀ D p → MOk E (c (E.view p)) p T) :
    ∀ m j p, j + m = D → LInv E A e p₀ j p →
      MOk E (layers A m j c (E.view p)) p (T + m * D) := by
  intro m
  induction m with
  | zero =>
    intro j p hj h
    have : j = D := by omega
    subst this
    simpa [layers] using hc p h
  | succ m ih =>
    intro j p hj h
    have hl := pick_spec (exists_layer (E := E) (p := p) (j := j + 1) (by omega)
      (hA.trans h.2.1.1))
    refine ⟨hl.1, mok_mono ?_ (ih (j + 1) _ (by omega) (layer_step hA hd (by omega) h hl))⟩
    have : ((j + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast (by omega : j + 1 ≤ D)
    push_cast at this ⊢
    linarith

/-! ### One iteration -/

/-- The invariant between two repetitions: every unvisited node of the target ball is within `e - d`
of a source. -/
structure RInv {k : ℕ} (E : Env k) (d e : ℕ) (A : Finset ℕ) (p : Fin k → ℕ) : Prop where
  good : E.Good p
  hs : E.HS e p
  bv : E.BV d p
  sub : A ⊆ occ p
  near : ∀ c ∈ A, KW (E.view p) d E.r c
  card : A.card + (occ p).card ≤ k
  cov : ∀ x ∈ E.N, E.δ x ≤ e → x ∉ occ p → ∃ c ∈ A, E.DW (e - d) c x

/-- The number of robots `M'` left when an iteration is aborted. -/
theorem abort_arith {M l l' M' : ℕ} (hl : 1 ≤ l) (hM : l ≤ M) (hd : M' + M / l * l' ≤ M)
    (h : ¬ (2 * l' < l ∧ l' ≤ M')) : 4 * M' ≤ 3 * M := by
  have h1 : 1 ≤ M / l := (Nat.one_le_div_iff hl).2 hM
  have h2 : M < M / l * l + l := by
    have h3 := Nat.div_add_mod M l
    have h4 := Nat.mod_lt M hl
    rw [Nat.mul_comm l] at h3; omega
  by_cases h3 : 2 * l' < l
  · have : M' < l' := by
      by_contra h4; exact h ⟨h3, by omega⟩
    omega
  · have h4 : M / l * l ≤ M / l * (2 * l') := Nat.mul_le_mul_left _ (by omega)
    have h5 : l ≤ M / l * l := Nat.le_mul_of_pos_left _ h1
    have h6 : M / l * (2 * l') = 2 * (M / l * l') := by ring
    omega

/-- Halving the sources lowers the logarithm by one. -/
theorem log_half {l l' : ℕ} (h : 2 * l' < l) (h0 : l' ≠ 0) : Nat.log 2 l' + 1 ≤ Nat.log 2 l := by
  rw [← Nat.log_mul_base (by norm_num) h0]
  exact Nat.log_mono_right (by omega)

/-- One iteration: at most `log₂ |A| + 1` repetitions, after which the target ball is visited or the
number of spare robots has dropped to three quarters. -/
theorem rep_ok {k : ℕ} {E : Env k} {d e : ℕ} (hde : d < e) (done abort : CCView k → MProg k) (T : ℝ)
    (S₀ : ℕ)
    (hdone : ∀ p, E.Good p → E.HS e p → E.BV e p → S₀ ≤ (occ p).card → MOk E (done (E.view p)) p T)
    (habort : ∀ p, E.Good p → E.HS e p → E.BV d p → 4 * (k - (occ p).card) ≤ 3 * (k - S₀) →
      S₀ < k → MOk E (abort (E.view p)) p T) :
    ∀ f A p, A.card < f → S₀ ≤ (occ p).card → RInv E d e A p →
      MOk E (rep d e done abort f A (E.view p)) p
        (T + ((e + d : ℕ) + (e - d : ℕ) * (e - d : ℕ)) *
          (if A = ∅ then 0 else (Nat.log 2 A.card : ℝ) + 1)) := by
  intro f
  induction f with
  | zero => intro A p h; omega
  | succ f ih =>
    intro A p hf hS h
    by_cases hA : A = ∅
    · simp only [rep, hA, ite_true, mul_zero, add_zero]
      refine hdone p h.good h.hs (fun x hx hd => ?_) hS
      by_contra hxo
      obtain ⟨c, hc, _⟩ := h.cov x hx hd hxo
      simp [hA] at hc
    · simp only [rep, hA, ite_false]
      have hl : 1 ≤ A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA)
      have hcard := h.card
      have hM : A.card ≤ k - (occ p).card := by omega
      have hr := pick_spec (exists_regroup (E := E) (p := p) (A := A)
        (a := (k - (occ p).card) / A.card) h.good h.hs (by omega) h.sub h.near (by
          have := Nat.div_mul_le_self (k - (occ p).card) A.card
          omega))
      change RG (E.view p) A ((k - (E.view p).visited.card) / A.card) (e + d) _ at hr
      set q := pick (RG (E.view p) A ((k - (E.view p).visited.card) / A.card) (e + d)) with hqdef
      have hqo : occ q = occ p := hr.occ_eq
      have hqd : ∀ c ∈ A, KW (E.view q) d E.r c := fun c hc => kw_view_mono hqo.ge (h.near c hc)
      have hqA : A ⊆ occ q := hqo ▸ h.sub
      refine ⟨hr.1, ?_⟩
      have hstart : LInv E A e q 0 q := ⟨good_go h.good hr.1, Mono.refl q, hs_of_eq hqo h.hs,
        fun c hc _ y hy => (show c = y from hy) ▸ hqA hc⟩
      refine mok_mono ?_ (layers_ok hqA hqd (by omega : d + (e - d) ≤ e) _
        (T + ((e + d : ℕ) + (e - d : ℕ) * (e - d : ℕ)) * (Nat.log 2 A.card : ℝ)) ?_ (e - d) 0 q
        (by omega) hstart)
      · push_cast; ring_nf; exact le_rfl
      · intro p' hp'
        obtain ⟨hg', hm', hs', hb'⟩ := hp'
        set A' := A.filter fun c => cnt (E.view p').pos c ≤ 1 with hA'
        have hA'A : A' ⊆ A := Finset.filter_subset _ _
        have hA'c : ∀ c ∈ A', cnt p' c ≤ 1 := fun c hc => (Finset.mem_filter.1 hc).2
        have hdrop := count_drop hm' (hA'A.trans hqA) hA'c fun c hc => hr.2.2 c (hA'A hc)
        have hpp : occ p ⊆ occ p' := hqo ▸ hm'.1
        have hS' := hS.trans (Finset.card_le_card hpp)
        have hk' := occ_card_le p'
        rw [hqo] at hdrop
        change (occ p).card + (k - (occ p).card) / A.card * A'.card ≤ (occ p').card at hdrop
        have hbase : 0 ≤ ((e + d : ℕ) : ℝ) + (e - d : ℕ) * (e - d : ℕ) := by positivity
        split
        · next hif =>
          have hif2 : A'.card + (occ p').card ≤ k := hif.2
          refine mok_mono ?_ (ih A' p' (by omega) hS' ⟨hg', hs', bv_mono hpp h.bv,
            hA'A.trans (hqA.trans hm'.1), fun c hc => kw_view_mono hm'.1 (hqd c (hA'A hc)), hif2,
            fun x hx hd hxo => ?_⟩)
          · have : (if A' = ∅ then (0 : ℝ) else (Nat.log 2 A'.card : ℝ) + 1) ≤ Nat.log 2 A.card := by
              split
              · positivity
              · next hne =>
                exact_mod_cast log_half hif.1 (Finset.card_ne_zero.2
                  (Finset.nonempty_iff_ne_empty.2 hne))
            have := mul_le_mul_of_nonneg_left this hbase
            linarith
          · obtain ⟨c, hc, hw⟩ := h.cov x hx hd fun hxp => hxo (hpp hxp)
            refine ⟨c, Finset.mem_filter.2 ⟨hc, ?_⟩, hw⟩
            by_contra h2
            exact hxo (hb' c hc (by change ¬ cnt p' c ≤ 1 at h2; omega) x hw)
        · next hif =>
          refine mok_mono ?_ (habort p' hg' hs' (bv_mono hpp h.bv) ?_ (by omega))
          · have : (0 : ℝ) ≤ Nat.log 2 A.card := by positivity
            have := mul_nonneg hbase this
            linarith
          · have := abort_arith (M' := k - (occ p').card) (l' := A'.card) hl hM (by omega)
              fun h' => hif ⟨h'.1, by change A'.card + (occ p').card ≤ k; omega⟩
            omega

/-- The sources chosen at the start of an iteration satisfy the invariant. -/
theorem start_inv {k : ℕ} {E : Env k} {d e : ℕ} {p : Fin k → ℕ} {A : Finset ℕ} (hg : E.Good p)
    (hs : E.HS e p) (hb : E.BV d p) (h : SRC (E.view p) E.r d A) : RInv E d e A p := by
  have key : ∀ m, ∀ x ∈ E.N, E.δ x = d + m →
      (∃ c ∈ occ p, KW (E.view p) d E.r c ∧ KW (E.view p) m c x) ∨ ∃ c ∈ A, E.DW m c x := by
    intro m
    induction m with
    | zero =>
      intro x hx hd
      exact Or.inl ⟨x, hb x hx (by omega), geo hb d le_rfl x hx hd, rfl⟩
    | succ m ih =>
      intro x hx hd
      obtain ⟨u, hu, hud⟩ := E.δ_pred x hx (d + m) (by omega)
      rcases ih u (E.mem (E.symm hu)) hud with ⟨c, hc, hc1, hc2⟩ | ⟨c, hc, hc'⟩
      · by_cases huo : u ∈ occ p
        · exact Or.inl ⟨c, hc, hc1, u, huo, hc2, Or.inr (E.mem_edges.2 ⟨huo, hu⟩)⟩
        · obtain ⟨c', h1, h2⟩ := h.2.2.2 c hc hc1 u huo m hc2
          exact Or.inr ⟨c', h1, u, kw_dw h2, Or.inr hu⟩
      · exact Or.inr ⟨c, hc, u, hc', Or.inr hu⟩
  refine ⟨hg, hs, hb, h.1, h.2.1, h.2.2.1, fun x hx hd hxo => ?_⟩
  have hdx : d < E.δ x := by
    by_contra h'; exact hxo (hb x hx (by omega))
  rcases key (E.δ x - d) x hx (by omega) with ⟨c, hc, hc1, hc2⟩ | ⟨c, hc, hc'⟩
  · obtain ⟨c', h1, h2⟩ := h.2.2.2 c hc hc1 x hxo _ hc2
    exact ⟨c', h1, dw_le (by omega) (kw_dw h2)⟩
  · exact ⟨c, hc, dw_le (by omega) hc'⟩

/-! ### The depth-first search -/

/-- A set that contains the root and all neighbours of its nodes contains every node. -/
theorem all_of_closed {k : ℕ} {E : Env k} {W : Finset ℕ} (hr : E.r ∈ W)
    (h : ∀ v ∈ W, ∀ u, E.H v u → u ∈ W) : E.N ⊆ W := by
  have : ∀ m, ∀ v ∈ E.N, E.δ v = m → v ∈ W := by
    intro m
    induction m with
    | zero => intro v hv h0; rw [E.δ_zero v hv h0]; exact hr
    | succ m ih =>
      intro v hv hm
      obtain ⟨u, hu, hd⟩ := E.δ_pred v hv m hm
      exact h u (ih u (E.mem (E.symm hu)) hd) v hu
  exact fun v hv => this _ v hv rfl

/-- The search visits everything; every node costs at most two rounds. -/
theorem dfs_ok {k : ℕ} {E : Env k} : ∀ (f : ℕ) (W : Finset ℕ) (q : ℕ) (s : List ℕ) (p : Fin k → ℕ),
    2 * (k - W.card) + s.length < f → E.Good p → W ⊆ occ p → E.r ∈ W →
    (q :: s).IsChain (fun a b => E.H a b) → (∀ v ∈ q :: s, v ∈ W) →
    (∀ v ∈ W, v ∉ q :: s → ∀ u, E.H v u → u ∈ W) → 1 + k ≤ cnt p q + (occ p).card →
    MOk E (dfs f W (q :: s) (E.view p)) p ((2 * (k - W.card) + s.length : ℕ) : ℝ) := by
  intro f
  induction f with
  | zero => intro W q s p h; omega
  | succ f ih =>
    intro W q s p hf hg hW hr hch hs hcl hc
    have hqW : q ∈ W := hs q (List.mem_cons_self ..)
    by_cases h : ∃ u, (q, u) ∈ (E.view p).edges ∧ u ∉ W
    · have hu := h.choose_spec
      have hH := (E.mem_edges.1 hu.1).2
      have ht := pick_spec (exists_step hg (hW hqW) hc hH)
      have hrw : dfs (f + 1) W (q :: s) (E.view p) = .go 1 (pick (DS (E.view p) h.choose))
          (dfs f (insert h.choose W) (h.choose :: q :: s)) := by
        cases s <;> simp only [dfs] <;> rw [dite_eq_left h]
      rw [hrw]
      set u := h.choose with hudef
      have hcW : (insert u W).card = W.card + 1 := Finset.card_insert_of_notMem hu.2
      have hsub : insert u W ⊆ occ (pick (DS (E.view p) u)) :=
        Finset.insert_subset (mem_occ.2 ht.2.1) (hW.trans ht.1.sub)
      have hle : W.card + 1 ≤ k := by
        rw [← hcW]; exact (Finset.card_le_card hsub).trans (occ_card_le _)
      refine ⟨ht.1, mok_mono ?_ (ih (insert u W) u (q :: s) _ ?_ (good_go hg ht.1) hsub
        (Finset.mem_insert_of_mem hr) (List.isChain_cons_cons.2 ⟨E.symm hH, hch⟩) ?_ ?_ ht.2.2)⟩
      · rw [hcW, List.length_cons]
        have : (2 * (k - (W.card + 1)) + (s.length + 1) : ℕ) + 1 =
            2 * (k - W.card) + s.length := by omega
        rw [← this]; push_cast; linarith
      · rw [hcW, List.length_cons]; omega
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hs v hv)
      · intro v hv hvs x hx
        rw [List.mem_cons, not_or] at hvs
        exact Finset.mem_insert_of_mem
          (hcl v ((Finset.mem_insert.1 hv).resolve_left hvs.1) hvs.2 x hx)
    · have hqcl : ∀ x, E.H q x → x ∈ W := fun x hx => by
        by_contra hxW; exact h ⟨x, E.mem_edges.2 ⟨hW hqW, hx⟩, hxW⟩
      cases s with
      | nil =>
        have hrw : dfs (f + 1) W [q] (E.view p) = .stop := by
          simp only [dfs]; rw [dite_eq_right h]
        rw [hrw]
        refine ⟨by positivity, (all_of_closed hr fun v hv x hx => ?_).trans hW⟩
        by_cases hvq : v = q
        · subst hvq; exact hqcl x hx
        · exact hcl v hv (by simpa using hvq) x hx
      | cons q' s =>
        have hrw : dfs (f + 1) W (q :: q' :: s) (E.view p) = .go 1 (pick (DS (E.view p) q'))
            (dfs f W (q' :: s)) := by
          simp only [dfs]; rw [dite_eq_right h]
        rw [hrw]
        have hch' := List.isChain_cons_cons.1 hch
        have ht := pick_spec (exists_step hg (hW hqW) hc hch'.1)
        rw [List.length_cons] at hf
        refine ⟨ht.1, mok_mono ?_ (ih W q' s _ (by omega) (good_go hg ht.1) (hW.trans ht.1.sub) hr
          hch'.2 (fun v hv => hs v (List.mem_cons_of_mem _ hv)) (fun v hv hvs x hx => ?_) ht.2.2)⟩
        · rw [List.length_cons]; push_cast; linarith
        · by_cases hvq : v = q
          · subst hvq; exact hqcl x hx
          · exact hcl v hv (by rw [List.mem_cons, not_or]; exact ⟨hvq, hvs⟩) x hx

/-! ### The main loop -/

/-- What the time budget `B d M` must pay for: `d` is the finished depth, `M` the number of spare
robots, `D` the radius. -/
structure Budget (k D : ℕ) (B : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ d M, 0 ≤ B d M
  mono : ∀ d M M', M' ≤ M → B d M' ≤ B d M
  layer : ∀ d M, d < D → d < Nat.log 2 k ^ 2 → B (d + 1) M + (stp d + (d + 1) : ℕ) ≤ B d M
  search : ∀ d M, d < D → k ^ 2 ≤ d ^ 3 → ((stp d + 2 * k : ℕ) : ℝ) ≤ B d M
  finish : ∀ d M, d < D → Nat.log 2 k ^ 2 ≤ d → d ^ 3 < k ^ 2 →
    B (stp d) M + ((stp d + d : ℕ) + (stp d - d : ℕ) * (stp d - d : ℕ)) * ((Nat.log 2 k : ℝ) + 1)
      ≤ B d M
  abort : ∀ d M M', d < D → Nat.log 2 k ^ 2 ≤ d → d ^ 3 < k ^ 2 → 1 ≤ M → 4 * M' ≤ 3 * M →
    B d M' + ((stp d + d : ℕ) + (stp d - d : ℕ) * (stp d - d : ℕ)) * ((Nat.log 2 k : ℝ) + 1)
      ≤ B d M

/-- `stp` is monotone. -/
theorem stp_mono {d e : ℕ} (h : d ≤ e) : stp d ≤ stp e := by
  have := Nat.sqrt_le_sqrt h
  unfold stp; omega

/-- `HS` is monotone in the depth. -/
theorem hs_mono {k : ℕ} {E : Env k} {p : Fin k → ℕ} {e e' : ℕ} (hg : E.Good p) (h : e ≤ e')
    (hs : E.HS e p) : E.HS e' p := fun v hv => kw_le hg.1 h (hs v hv)

/-- The main loop visits everything within its budget. -/
theorem main_ok {k : ℕ} {E : Env k} {B : ℕ → ℕ → ℝ} (hB : Budget k E.D B) :
    ∀ f d p, (E.D - d) + (k - (occ p).card) < f → E.Good p → E.HS (stp d) p → E.BV d p →
      MOk E (mainP E.r f d (E.view p)) p (B d (k - (occ p).card)) := by
  intro f
  induction f with
  | zero => intro d p h; omega
  | succ f ih =>
    intro d p hf hg hs hb
    unfold mainP
    by_cases hcl : closed (E.view p)
    · rw [ite_eq_left hcl]
      refine ⟨hB.nonneg _ _, all_of_closed hg.1 fun v hv u hu => ?_⟩
      exact hcl (v, u) (E.mem_edges.2 ⟨hv, hu⟩)
    · rw [ite_eq_right hcl]
      obtain ⟨x, hxN, hxo⟩ : ∃ x ∈ E.N, x ∉ occ p := by
        unfold closed at hcl
        push Not at hcl
        obtain ⟨⟨a, b⟩, he, hb'⟩ := hcl
        exact ⟨b, E.mem (E.mem_edges.1 he).2, hb'⟩
      have hdD : d < E.D := by
        by_contra h'; exact hxo (hb x hxN ((E.δ_le x hxN).trans (by omega)))
      have hlt : (occ p).card < k := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨occ_sub hg, fun h' => hxo (h' ▸ hxN)⟩)
        exact this.trans_le E.card_le
      have hstp : 1 ≤ stp d := by unfold stp; omega
      have hroot : ∃ tgt, RG (E.view p) {E.r} (k - (E.view p).visited.card) (stp d + 0) tgt :=
        exists_regroup hg hs (by omega) (Finset.singleton_subset_iff.2 hg.1)
          (fun c hc => by rw [Finset.mem_singleton.1 hc]; rfl) (by
            change (k - (occ p).card) * _ + _ ≤ k
            rw [Finset.card_singleton]; omega)
      have hr := pick_spec hroot
      by_cases h1 : k ^ 2 ≤ d ^ 3
      · rw [ite_eq_left h1]
        set q := pick (RG (E.view p) {E.r} (k - (E.view p).visited.card) (stp d + 0))
        have hqo : occ q = occ p := hr.occ_eq
        have hcq : 1 + (k - (occ p).card) ≤ cnt q E.r := hr.2.2 _ (Finset.mem_singleton_self _)
        refine ⟨hr.1, mok_mono ?_ (dfs_ok (2 * k + 2) {E.r} E.r [] q (by
          rw [List.length_nil]; omega) (good_go hg hr.1)
          (Finset.singleton_subset_iff.2 (hqo ▸ hg.1)) (Finset.mem_singleton_self _)
          (List.isChain_singleton _) (by simp) (fun v hv hv' => absurd (Finset.mem_singleton.1 hv)
            (by simpa using hv')) (by rw [hqo]; omega))⟩
        have h2 := hB.search d (k - (occ p).card) hdD h1
        have h3 : ((2 * (k - ({E.r} : Finset ℕ).card) + ([] : List ℕ).length : ℕ) : ℝ) ≤
            (2 * k : ℕ) := by
          exact_mod_cast (by rw [List.length_nil]; omega)
        push_cast at h2 h3 ⊢
        linarith
      · rw [ite_eq_right h1]
        by_cases h2 : d < Nat.log 2 k ^ 2
        · rw [ite_eq_left h2]
          set q := pick (RG (E.view p) {E.r} (k - (E.view p).visited.card) (stp d + 0))
          have hqo : occ q = occ p := hr.occ_eq
          have hcq : 1 + (k - (occ p).card) ≤ cnt q E.r := hr.2.2 _ (Finset.mem_singleton_self _)
          have hgq : E.Good q := good_go hg hr.1
          have hrA : ({E.r} : Finset ℕ) ⊆ occ q := Finset.singleton_subset_iff.2 hgq.1
          have hl := pick_spec (exists_layer (E := E) (p := q) (j := d + 1) (by omega) hrA)
          refine ⟨hr.1, hl.1, ?_⟩
          set s := pick (LS (E.view q) {E.r} (d + 1))
          have hbq : E.BV d q := bv_mono hqo.ge hb
          have hps : (occ p).card ≤ (occ s).card := by
            rw [← hqo]; exact Finset.card_le_card hl.mono.1
          have hgs : E.Good s := good_go hgq hl.1
          have hbs : E.BV (d + 1) s := by
            intro y hy hyd
            by_contra hyo
            have hyq : y ∉ occ q := fun h' => hyo (hl.mono.1 h')
            have hyd' : E.δ y = d + 1 := by
              by_contra h'; exact hyq (hbq y hy (by omega))
            obtain ⟨u, hu, hud⟩ := E.δ_pred y hy d hyd'
            have huN : u ∈ E.N := E.mem (E.symm hu)
            have huo := hbq u huN hud.le
            have hky : KW (E.view q) (d + 1) E.r y :=
              ⟨u, huo, geo hbq d le_rfl u huN hud, Or.inr (E.mem_edges.2 ⟨huo, hu⟩)⟩
            have hc1 : cnt s E.r ≤ 1 :=
              (hl.2.2.2 _ (Finset.mem_singleton_self _) y hyq hky).resolve_left
                fun h' => hyo (mem_occ.2 h')
            have := count_drop hl.mono hrA (fun c hc => by rwa [Finset.mem_singleton.1 hc])
              (a := k - (occ p).card) (fun c hc => by rwa [Finset.mem_singleton.1 hc])
            rw [Finset.card_singleton, hqo] at this
            have h5 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
              ⟨occ_sub hgs, fun h' => hyo (h' ▸ hy)⟩)
            have h6 := E.card_le
            omega
          have hss : E.HS (stp (d + 1)) s := by
            refine hs_mono hgs (stp_mono (Nat.le_succ d)) (hl.hs (d := 0) hgq (fun c hc => by
              rw [Finset.mem_singleton.1 hc]; rfl) ?_ (hs_of_eq hqo hs))
            unfold stp; omega
          refine mok_mono ?_ (ih (d + 1) s (by omega) hgs hss hbs)
          have h3 := hB.layer d (k - (occ s).card) hdD h2
          have h4 := hB.mono d (k - (occ p).card) (k - (occ s).card) (by omega)
          push_cast at h3 ⊢
          linarith
        · rw [ite_eq_right h2]
          have hsrc := pickSet_spec (exists_sources hg d)
          have hds : d < stp d := by unfold stp; omega
          have hinv := start_inv hg hs hb hsrc
          set A := pickSet (SRC (E.view p) E.r d)
          have hAk : A.card ≤ k := by have := hinv.card; omega
          have hQ : (0 : ℝ) ≤ (stp d + d : ℕ) + (stp d - d : ℕ) * (stp d - d : ℕ) := by positivity
          let c : ℝ := ((stp d + d : ℕ) + (stp d - d : ℕ) * (stp d - d : ℕ)) *
            ((Nat.log 2 k : ℝ) + 1)
          have hM : 1 ≤ k - (occ p).card := by omega
          refine mok_mono ?_ (rep_ok hds (mainP E.r f (stp d)) (mainP E.r f d)
            (B d (k - (occ p).card) - c) (occ p).card ?_ ?_ (k + 1) A p (by omega) le_rfl hinv)
          · have : (if A = ∅ then (0 : ℝ) else (Nat.log 2 A.card : ℝ) + 1) ≤
                (Nat.log 2 k : ℝ) + 1 := by
              split
              · positivity
              · have : (Nat.log 2 A.card : ℝ) ≤ Nat.log 2 k := by
                  exact_mod_cast Nat.log_mono_right hAk
                linarith
            have := mul_le_mul_of_nonneg_left this hQ
            change _ ≤ c at this
            linarith
          · intro q hgq hsq hbq hcq
            refine mok_mono ?_ (ih (stp d) q (by omega) hgq
              (hs_mono hgq (by unfold stp; omega) hsq) hbq)
            have h3 := hB.finish d (k - (occ q).card) hdD (by omega) (by omega)
            have h4 := hB.mono d (k - (occ p).card) (k - (occ q).card) (by omega)
            change _ + c ≤ _ at h3
            linarith
          · intro q hgq hsq hbq hcq _
            refine mok_mono ?_ (ih d q (by omega) hgq hsq hbq)
            have h3 := hB.abort d (k - (occ p).card) (k - (occ q).card) hdD (by omega) (by omega)
              hM hcq
            change _ + c ≤ _ at h3
            linarith

/-! ### The time budget -/

/-- A finished iteration raises `√d` by at least one third. -/
theorem sqrt_stp (d : ℕ) : Real.sqrt d + 1 / 3 ≤ Real.sqrt (stp d) := by
  have h0 := Real.sqrt_nonneg (d : ℝ)
  have h1 : Real.sqrt d < Nat.sqrt d + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have := Nat.lt_succ_sqrt d
    have h : d < (Nat.sqrt d + 1) * (Nat.sqrt d + 1) := this
    have h' : (d : ℝ) < (Nat.sqrt d + 1) * (Nat.sqrt d + 1) := by exact_mod_cast h
    nlinarith
  refine Real.le_sqrt_of_sq_le ?_
  have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  have h3 : (0 : ℝ) ≤ Nat.sqrt d := Nat.cast_nonneg _
  unfold stp
  push_cast
  nlinarith

/-- Losing a quarter of the spare robots lowers `6 log₂ (M + 1)` by at least one. -/
theorem log_drop {M M' : ℕ} (h1 : 1 ≤ M) (h : 4 * M' ≤ 3 * M) :
    6 * Real.logb 2 ((M' : ℝ) + 1) + 1 ≤ 6 * Real.logb 2 ((M : ℝ) + 1) := by
  have h1' : (1 : ℝ) ≤ M := by exact_mod_cast h1
  have h' : 4 * (M' : ℝ) ≤ 3 * M := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ M' := Nat.cast_nonneg _
  have e1 : 6 * Real.logb 2 ((M' : ℝ) + 1) + 1 = Real.logb 2 (((M' : ℝ) + 1) ^ 6 * 2) := by
    rw [Real.logb_mul (by positivity) (by norm_num), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast; ring
  have e2 : 6 * Real.logb 2 ((M : ℝ) + 1) = Real.logb 2 (((M : ℝ) + 1) ^ 6) := by
    rw [Real.logb_pow]; push_cast; ring
  rw [e1, e2]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  have h2 : (M' : ℝ) + 1 ≤ 7 / 8 * (M + 1) := by linarith
  have h3 : ((M' : ℝ) + 1) ^ 6 ≤ (7 / 8 * ((M : ℝ) + 1)) ^ 6 :=
    pow_le_pow_left₀ (by positivity) h2 6
  rw [mul_pow] at h3
  have h4 : (0 : ℝ) ≤ ((M : ℝ) + 1) ^ 6 := by positivity
  norm_num at h3
  nlinarith

/-- The budget: layers, iterations, search. -/
def bud (k D : ℕ) (Y : ℝ) (d M : ℕ) : ℝ :=
  3 * D * ((min D (Nat.log 2 k ^ 2) - d : ℕ) : ℝ) +
  (if Nat.log 2 k ^ 2 < D then
    6 * D * ((Nat.log 2 k : ℝ) + 1) *
      (max 0 (3 * (Y - Real.sqrt d) + 1) + 6 * Real.logb 2 ((M : ℝ) + 1)) else 0) +
  if k ^ 2 < D ^ 3 then 2 * (D : ℝ) + 2 * k else 0

/-- `log₂ (M + 1)` is nonnegative. -/
theorem logb_succ_nonneg (M : ℕ) : 0 ≤ Real.logb 2 ((M : ℝ) + 1) :=
  Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) M; linarith)

/-- Two facts on the integer square root. -/
theorem sqrt_self_le (d : ℕ) : Nat.sqrt d ≤ d ∧ Nat.sqrt d * Nat.sqrt d ≤ d :=
  ⟨Nat.sqrt_le_self d, Nat.sqrt_le d⟩

/-- One repetition costs at most `6 D` rounds. -/
theorem rep_cost {d D : ℕ} (h : d < D) :
    ((stp d + d : ℕ) : ℝ) + (stp d - d : ℕ) * (stp d - d : ℕ) ≤ 6 * D := by
  obtain ⟨h1, h2⟩ := sqrt_self_le d
  have e : stp d - d = Nat.sqrt d + 1 := by unfold stp; omega
  rw [e]
  have : (stp d + d) + (Nat.sqrt d + 1) * (Nat.sqrt d + 1) ≤ 6 * D := by
    have e2 : (Nat.sqrt d + 1) * (Nat.sqrt d + 1) = Nat.sqrt d * Nat.sqrt d + 2 * Nat.sqrt d + 1 := by
      ring
    rw [e2]; unfold stp; omega
  exact_mod_cast this

/-- `bud` pays for every step of the main loop. -/
theorem bud_budget {k D : ℕ} {Y : ℝ} (hY : ∀ d : ℕ, d < D → d ^ 3 < k ^ 2 → Real.sqrt d ≤ Y) :
    Budget k D (bud k D Y) := by
  have hL : (0 : ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ 6 * D * ((Nat.log 2 k : ℝ) + 1) := by positivity
  have hF : (0 : ℝ) ≤ if k ^ 2 < D ^ 3 then 2 * (D : ℝ) + 2 * k else 0 := by
    split <;> positivity
  have hI : ∀ d M : ℕ, (0 : ℝ) ≤ if Nat.log 2 k ^ 2 < D then
      6 * D * ((Nat.log 2 k : ℝ) + 1) *
        (max 0 (3 * (Y - Real.sqrt d) + 1) + 6 * Real.logb 2 ((M : ℝ) + 1)) else 0 := by
    intro d M
    split
    · have := logb_succ_nonneg M
      have := le_max_left 0 (3 * (Y - Real.sqrt d) + 1)
      exact mul_nonneg hc (by linarith)
    · exact le_rfl
  have hP : ∀ d : ℕ, (0 : ℝ) ≤ 3 * D * ((min D (Nat.log 2 k ^ 2) - d : ℕ) : ℝ) := fun d => by
    positivity
  refine ⟨fun d M => ?_, fun d M M' h => ?_, fun d M h1 h2 => ?_, fun d M h1 h2 => ?_,
    fun d M h1 h2 h3 => ?_, fun d M M' h1 h2 h3 h4 h5 => ?_⟩
  · unfold bud; linarith [hP d, hI d M]
  · unfold bud
    split
    · have h' : (M' : ℝ) ≤ M := by exact_mod_cast h
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (by have := Nat.cast_nonneg (α := ℝ) M'; linarith : (0 : ℝ) < M' + 1)
        (by linarith : (M' : ℝ) + 1 ≤ M + 1)
      have := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left this
        (by norm_num : (0 : ℝ) ≤ 6)) (max 0 (3 * (Y - Real.sqrt d) + 1))) hc
      linarith
    · exact le_rfl
  · have hcost : ((stp d + (d + 1) : ℕ) : ℝ) ≤ 3 * D := by
      have := (sqrt_self_le d).1
      exact_mod_cast (by unfold stp; omega : stp d + (d + 1) ≤ 3 * D)
    have e : min D (Nat.log 2 k ^ 2) - d = (min D (Nat.log 2 k ^ 2) - (d + 1)) + 1 := by
      have : d < min D (Nat.log 2 k ^ 2) := lt_min h1 h2
      omega
    have hI' : (if Nat.log 2 k ^ 2 < D then
        6 * D * ((Nat.log 2 k : ℝ) + 1) *
          (max 0 (3 * (Y - Real.sqrt ((d + 1 : ℕ) : ℝ)) + 1) + 6 * Real.logb 2 ((M : ℝ) + 1)) else 0) ≤
        if Nat.log 2 k ^ 2 < D then
        6 * D * ((Nat.log 2 k : ℝ) + 1) *
          (max 0 (3 * (Y - Real.sqrt d) + 1) + 6 * Real.logb 2 ((M : ℝ) + 1)) else 0 := by
      split
      · have h : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ d)
        have := max_le_max_left 0 (by linarith :
          3 * (Y - Real.sqrt ((d + 1 : ℕ) : ℝ)) + 1 ≤ 3 * (Y - Real.sqrt d) + 1)
        exact mul_le_mul_of_nonneg_left (by linarith) hc
      · exact le_rfl
    have e' : 3 * (D : ℝ) * ((min D (Nat.log 2 k ^ 2) - d : ℕ) : ℝ) =
        3 * D * ((min D (Nat.log 2 k ^ 2) - (d + 1) : ℕ) : ℝ) + 3 * D := by
      rw [e]; push_cast; ring
    unfold bud
    linarith
  · have hlt : k ^ 2 < D ^ 3 := h2.trans_lt (Nat.pow_lt_pow_left h1 (by norm_num))
    have hcost : ((stp d + 2 * k : ℕ) : ℝ) ≤ 2 * D + 2 * k := by
      have := (sqrt_self_le d).1
      exact_mod_cast (by unfold stp; omega : stp d + 2 * k ≤ 2 * D + 2 * k)
    have h3 := hP d
    have h4 := hI d M
    unfold bud
    rw [ite_eq_left hlt]
    linarith
  · have hq := mul_le_mul_of_nonneg_right (rep_cost h1) (by linarith : 0 ≤ (Nat.log 2 k : ℝ) + 1)
    have hmax : max 0 (3 * (Y - Real.sqrt (stp d)) + 1) + 1 ≤ max 0 (3 * (Y - Real.sqrt d) + 1) := by
      have h4 := hY d h1 h3
      have h5 := sqrt_stp d
      have h6 := le_max_right 0 (3 * (Y - Real.sqrt d) + 1)
      rcases max_cases 0 (3 * (Y - Real.sqrt (stp d)) + 1) with ⟨h7, _⟩ | ⟨h7, _⟩ <;> rw [h7] <;>
        linarith
    have hP' : 3 * D * ((min D (Nat.log 2 k ^ 2) - stp d : ℕ) : ℝ) ≤
        3 * D * ((min D (Nat.log 2 k ^ 2) - d : ℕ) : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast (by unfold stp; omega : min D (Nat.log 2 k ^ 2) - stp d ≤
        min D (Nat.log 2 k ^ 2) - d)
    have := mul_le_mul_of_nonneg_left hmax hc
    unfold bud
    rw [ite_eq_left (h2.trans_lt h1), ite_eq_left (h2.trans_lt h1)]
    linarith
  · have hq := mul_le_mul_of_nonneg_right (rep_cost h1) (by linarith : 0 ≤ (Nat.log 2 k : ℝ) + 1)
    have := mul_le_mul_of_nonneg_left (log_drop h4 h5) hc
    unfold bud
    rw [ite_eq_left (h2.trans_lt h1), ite_eq_left (h2.trans_lt h1)]
    linarith

/-- The budget is `O(min (√D) (k^(1/3)) log k)` times `D`. -/
theorem bud_le {k D : ℕ} (hD : 1 ≤ D) (hk : 2 ≤ k) :
    bud k D (min (Real.sqrt D) ((k : ℝ) ^ ((1 : ℝ) / 3))) 0 (k - 1) ≤
      450 * ccFactorIntro k D * D := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set ρ : ℝ := (k : ℝ) ^ ((1 : ℝ) / 3) with hρ
  set ℓ : ℝ := Real.logb 2 k with hℓ
  set s : ℝ := Real.sqrt D with hs
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow (by linarith) (by norm_num)
  have hρ3 : ρ ^ 3 = k := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hD'
  have hs2 : s ^ 2 = D := Real.sq_sqrt (by linarith)
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hk'
  have hLℓ : (Nat.log 2 k : ℝ) ≤ ℓ := by
    have := Real.natLog_le_logb k 2
    exact_mod_cast this
  have hℓL : ℓ < Nat.log 2 k + 1 := by
    rw [hℓ, Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
    have h : (k : ℝ) < 2 ^ (Nat.log 2 k + 1) := by exact_mod_cast this
    rw [← Real.rpow_natCast] at h
    push_cast at h
    exact h
  have hℓρ : ℓ ≤ 5 * ρ := by
    have h1 : Real.log k = 3 * Real.log ρ := by rw [← hρ3, Real.log_pow]; norm_num
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < ρ)
    have h3 := Real.log_two_gt_d9
    rw [hℓ, Real.logb, div_le_iff₀ (by linarith), h1]
    nlinarith
  set L : ℝ := (Nat.log 2 k : ℝ) with hL
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  set Y := min s ρ with hYdef
  have hY1 : 1 ≤ Y := le_min hs1 hρ1
  have hf : ccFactorIntro k D = Y * ℓ := rfl
  rw [hf]
  have hYℓ : 1 ≤ Y * ℓ := one_le_mul_of_one_le_of_one_le hY1 hℓ1
  have hYℓ' : ℓ ≤ Y * ℓ := le_mul_of_one_le_left (by linarith) hY1
  -- layers
  have hP : ((min D (Nat.log 2 k ^ 2) - 0 : ℕ) : ℝ) ≤ 5 * (Y * ℓ) := by
    rw [Nat.sub_zero, Nat.cast_min, Nat.cast_pow, ← hL]
    have h1 : min (D : ℝ) (L ^ 2) ≤ s * ℓ := by
      rcases le_total s L with h | h
      · refine (min_le_left _ _).trans ?_
        rw [← hs2, sq]
        exact mul_le_mul_of_nonneg_left (h.trans hLℓ) (by linarith)
      · refine (min_le_right _ _).trans ?_
        rw [sq]
        exact mul_le_mul h hLℓ hL0 (by linarith)
    have h2 : min (D : ℝ) (L ^ 2) ≤ 5 * ρ * ℓ := by
      refine (min_le_right _ _).trans ?_
      rw [sq]
      exact mul_le_mul (hLℓ.trans hℓρ) hLℓ hL0 (by linarith)
    rcases min_cases s ρ with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [hYdef, h3]
    · nlinarith
    · linarith
  have hP' := mul_le_mul_of_nonneg_left hP (by linarith : 0 ≤ 3 * (D : ℝ))
  -- iterations
  have hI : (if Nat.log 2 k ^ 2 < D then
      6 * D * (L + 1) * (max 0 (3 * (Y - Real.sqrt ((0 : ℕ) : ℝ)) + 1) +
        6 * Real.logb 2 (((k - 1 : ℕ) : ℝ) + 1)) else 0) ≤ 408 * (Y * ℓ) * D := by
    split
    · next h =>
      have e1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have e2 : max 0 (3 * (Y - Real.sqrt ((0 : ℕ) : ℝ)) + 1) = 3 * Y + 1 := by
        rw [Nat.cast_zero, Real.sqrt_zero, sub_zero]; exact max_eq_right (by linarith)
      rw [e1, e2]
      have h1 : L ≤ s := by
        refine Real.le_sqrt_of_sq_le ?_
        have : ((Nat.log 2 k ^ 2 : ℕ) : ℝ) ≤ D := by exact_mod_cast h.le
        rwa [Nat.cast_pow] at this
      have h2 : ℓ ≤ 5 * Y := by
        rcases min_cases s ρ with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [hYdef, h3]
        · linarith
        · exact hℓρ
      have h4 : 3 * Y + 1 + 6 * ℓ ≤ 34 * Y := by linarith
      have h5 : 6 * D * (L + 1) ≤ 12 * D * ℓ := by nlinarith
      calc 6 * D * (L + 1) * (3 * Y + 1 + 6 * ℓ) ≤ 12 * D * ℓ * (34 * Y) :=
            mul_le_mul h5 h4 (by linarith) (by positivity)
        _ = 408 * (Y * ℓ) * D := by ring
    · positivity
  -- search
  have hF : (if k ^ 2 < D ^ 3 then 2 * (D : ℝ) + 2 * k else 0) ≤ 4 * (Y * ℓ) * D := by
    split
    · next h =>
      have h1 : (k : ℝ) ^ 2 < (D : ℝ) ^ 3 := by exact_mod_cast h
      have h2 : ρ ≤ s := by
        refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by linarith) ?_
        have e1 : ρ ^ 6 = (k : ℝ) ^ 2 := by rw [← hρ3]; ring
        have e2 : s ^ 6 = (D : ℝ) ^ 3 := by rw [← hs2]; ring
        rw [e1, e2]; exact h1.le
      have h3 : Y = ρ := min_eq_right h2
      have h4 : (k : ℝ) ≤ Y * D := by
        rw [h3, ← hρ3, ← hs2]
        have := pow_le_pow_left₀ (by linarith) h2 2
        nlinarith
      have h5 : Y * D ≤ Y * ℓ * D := by
        have := mul_le_mul_of_nonneg_left hℓ1 (by positivity : 0 ≤ Y * D)
        nlinarith
      have h6 : (D : ℝ) ≤ Y * ℓ * D := le_mul_of_one_le_left (by linarith) hYℓ
      linarith
    · positivity
  have hpos : 0 ≤ Y * ℓ * D := by positivity
  unfold bud
  linarith

/-- For `D = 0` the budget is 0. -/
theorem bud_zero (k : ℕ) (Y : ℝ) (d M : ℕ) : bud k 0 Y d M = 0 := by
  unfold bud; simp

/-! ### The rows -/

/-- The program explores every instance with `n ≤ k` within twice the budget. -/
theorem ccProg_solves (w : CCWorld) (h : w.n ≤ w.k) :
    CCSolves ccProg w ∧ (ccTime ccProg w : ℝ) ≤
      2 * bud w.k w.radius (min (Real.sqrt w.radius) ((w.k : ℝ) ^ ((1 : ℝ) / 3))) 0 (w.k - 1) := by
  let X : Fin w.k → Fin w.n := fun _ => w.root
  let E := envOf w h
  have hB : Budget w.k E.D
      (bud w.k w.radius (min (Real.sqrt w.radius) ((w.k : ℝ) ^ ((1 : ℝ) / 3)))) := by
    refine bud_budget fun d hd hd3 => le_min (Real.sqrt_le_sqrt (by exact_mod_cast hd.le)) ?_
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
    have e1 : Real.sqrt (d : ℝ) ^ 6 = (d : ℝ) ^ 3 := by
      rw [show 6 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    have e2 : ((w.k : ℝ) ^ ((1 : ℝ) / 3)) ^ 6 = (w.k : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]; norm_num
    rw [e1, e2]; exact_mod_cast hd3.le
  have hocc : occ (labs w X) = {E.r} := by
    ext v
    rw [mem_occ, Finset.mem_singleton]
    exact ⟨fun ⟨_, hi⟩ => hi.symm, fun hv => ⟨⟨0, w.k_pos⟩, hv.symm⟩⟩
  have hg : E.Good (labs w X) := ⟨hocc ▸ Finset.mem_singleton_self _, fun _ => E.r_mem,
    fun _ => ⟨0, rfl⟩⟩
  have hc1 : (occ (labs w X)).card = 1 := by rw [hocc, Finset.card_singleton]
  have hm := main_ok hB (2 * w.k + 1) 0 (labs w X) (by have := E.D_lt; omega) hg
    (fun v hv => by
      rw [hocc, Finset.mem_singleton] at hv
      rw [hv]
      exact kw_le hg.1 (Nat.zero_le _) (show KW (E.view (labs w X)) 0 E.r E.r from rfl))
    (fun v hv hd => by
      rw [E.δ_zero v hv (by omega)]; exact hg.1)
  rw [hc1] at hm
  obtain ⟨T, hT, hF⟩ := compile_ok w h _ X _ hg hm
  have hrun := withBack_ok w _ X _ T [] (cc_unit_connected w _) hF fun _ => rfl
  have hfin := algo_solves (fun k V => if h : 0 < k then
      withBack (compile (mainP (V.pos ⟨0, h⟩) (2 * k + 1) 0 V) V) V.pos [] else .stop) w (2 * T) (by
    simp only [w.k_pos, dite_true]
    rw [view_labs w h X] at hrun
    exact hrun)
  refine ⟨hfin.1, ?_⟩
  have h2 : (ccTime ccProg w : ℝ) ≤ (2 * T : ℕ) := by exact_mod_cast hfin.2
  push_cast at h2
  linarith

/-- **PROVED.**  The form of the introduction of [Mutzari2026Competitive] (p. 2): for `n ≤ k` one
deterministic program for all `k` has overhead `O(min(√D, k^(1/3)) log k)`.  The program is ours. -/
theorem ccRowMutzariIntro_proved : ccRowMutzariIntro := by
  refine ⟨ccProg, 900, by norm_num, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := ccProg_solves w hw
  refine ⟨h1, h2.trans ?_⟩
  rw [ccOpt_eq_radius w hw]
  have hlt := (radius_lt w).trans_le hw
  rcases Nat.eq_zero_or_pos w.radius with h0 | h0
  · rw [h0, bud_zero]; simp
  · have := bud_le h0 (by omega : 2 ≤ w.k)
    linarith

/-- **PROVED.**  Corollary 3 and Theorem 4 of [Mutzari2026Competitive] (p. 5) as one minimum: for
`n ≤ k` one deterministic program for all `k` has overhead
`O(min(max(√D, log k), k^(1/3)) log k)`. -/
theorem ccRowMutzari_proved : ccRowMutzari := ccRow_of_intro ccRowMutzariIntro_proved

end

end MobilityMatters.Survey.CollaborativeExploration.Connected.Program
