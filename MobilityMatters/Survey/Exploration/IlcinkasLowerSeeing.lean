module

public import MobilityMatters.Assemble.DynamicRingInterval
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exploring dynamic rings: the lower bound for an agent that sees which edges are present

Variant `exploration/dynamic_ring`, hub task 7302.

| Source | Lean name | Status |
|---|---|---|
| [Ilcinkas2018Ring] Thm 4 p. 1158 (proof pp. 1158-1159): for every `N ≥ 3`, `T ≥ 1`, `δ ≥ 1` and every agent, some δ-recurrent T-interval-connected dynamic ring `C_N` needs at least `N − 1 + ⌊(N − 3)/max{1, T − 1}⌋(δ − 1)` time units, "even if the agent knows n, T and δ"; here for an agent that sees in each round which edges at its node are present | `ilcinkasLowerSeeing` : `IlcinkasLowerSeeing State` (restated row `obligation_lb_Ilcinkas2018Ring_dynamic_ring_0`) | PROVED, for every state type; `not_uniformExploreS` gives it at every start, orientation and announced bound on the size |
| the same bound for every deterministic agent, whatever it sees of the present and the past | `exists_delaying_schedule` | PROVED (ours; the source's proof uses no more) |
| the same bound for the engine's agent, which does not see the edges (`IlcinkasLower`) | `ilcinkasLower_of_seeing` | PROVED, as a consequence of the row above |

**The model** (`assembleSeeing`, `model_dynamic_ring_seeing`) is written by hand over the engine
`Assemble.DynamicRing` and the class of `Assemble.DynamicRingInterval`.
* The source's agent has no limit on computation or memory, crosses at most one edge per time unit
  and may stay (p. 1148).  It "does not know the times of appearance and disappearance of the edges"
  (Section 4, p. 1157).  The source does not define what the agent sees at its node.  Here it sees,
  before it computes, which of its two ports has its edge present in the current round (`Sight`),
  besides the engine's view.
* A round with absent edge `d` writes the sight of `snapshot w d` into the state (`look`) and then is
  the engine's `step` with the same `d`.  No rule of the engine is changed.
* The agent may depend on `n`, `T` and `δ`: it is quantified after them, and it reads `N` exactly
  (`boundSlack = 0`).
* The admitted schedules (Defs. 3-4 p. 1148), the goal (visit every node, no stop) and the time
  (completed rounds) are those of `DynamicRingInterval`.  A schedule is fixed for the whole run; since
  the agent is deterministic, the adversary computes it from the agent's run.

**Non-vacuity.**  `seeing_solver`: an agent explores every admitted one-agent instance with finite
`δ`.  `seeing_failure`: another agent does not.  `uniformExploreS_ofBlind`: every agent of the engine
is a seeing agent that ignores its sight, and keeps its exploration bounds.

**Proof.**  Positions are lifted to `ℤ`; the adversary records the visited interval `[-lo, hi]`.  With
`G = max{1, T − 1}`, it removes the edge `{hi, hi + 1}` while the agent is at `hi = iG + 1`, `i ≥ 1`,
and the edge `{−lo, −lo − 1}` while the agent is at `−lo = −iG`, `i ≥ 0`, for at most `δ − 1`
consecutive rounds, as long as a node is unvisited.  These are the edges of the source's proof, but
only at the ends of the visited interval, which is enough.  The choice depends on the past only, not
on the action of the round, so seeing the removal does not help.  `time_ge` counts one round for each
new node and `δ − 1` rounds for each removable edge crossed for the first time.
-/

namespace MobilityMatters.Survey.Exploration.RowsDynamicRingSeeing

open MobilityMatters.Assemble.DynamicGraph
open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRingInterval
open MobilityMatters.Formalization

variable {State : Type}

/-! ## The seeing agent -/

/-- What the agent sees of the edges at its node in the current round: whether the edge at its
port 0, and the edge at its port 1, is present. -/
structure Sight where
  port0 : Bool
  port1 : Bool

/-- A deterministic team whose program reads, besides the engine's view, the edges present at the
agent's node in the current round. -/
structure SeeingAlgorithm (State : Type) where
  k : ℕ
  initial : Fin k → State
  program : View → Sight → State → State × Action

/-- The node behind port 0 (`q = false`) or port 1 (`q = true`) of agent `i` at node `p`, in the
agent's private orientation. -/
def portNode (w : World) (i : ℕ) (p : Fin (w.n + 3)) (q : Bool) : Fin (w.n + 3) :=
  if xor q (w.reversed i) then p - 1 else p + 1

/-- A move through port 0 goes to `portNode w i p false`. -/
theorem agentRequest_port0 {k : ℕ} (w : World) (i : Fin k) (p : Fin (w.n + 3)) :
    agentRequest w i p .port0 = .move (portNode w i.val p false) := by
  unfold agentRequest portNode
  cases w.reversed i.val <;> rfl

/-- A move through port 1 goes to `portNode w i p true`. -/
theorem agentRequest_port1 {k : ℕ} (w : World) (i : Fin k) (p : Fin (w.n + 3)) :
    agentRequest w i p .port1 = .move (portNode w i.val p true) := by
  unfold agentRequest portNode
  cases w.reversed i.val <;> rfl

open Classical in
/-- The sight of agent `i` at node `p` in a round with absent edge `d`. -/
noncomputable def sight (w : World) (d : Deletion w) (i : ℕ) (p : Fin (w.n + 3)) : Sight :=
  ⟨decide ((snapshot w d).Adj p (portNode w i p false)),
    decide ((snapshot w d).Adj p (portNode w i p true))⟩

/-- The seeing team as a team of the engine: the state carries the current sight. -/
def SeeingAlgorithm.engine (a : SeeingAlgorithm State) : Algorithm (State × Sight) where
  k := a.k
  initial := fun i => (a.initial i, ⟨true, true⟩)
  program := fun v s => (((a.program v s.2 s.1).1, s.2), (a.program v s.2 s.1).2)

/-- Every agent looks at the edges present at its node. -/
noncomputable def look (a : SeeingAlgorithm State) (w : World) (d : Deletion w)
    (c : Config a.engine w) : Config a.engine w :=
  { c with state := fun i => ((c.state i).1, sight w d i.val (c.pos i)) }

/-- One round: look at the present edges, then the engine's round with the same absent edge. -/
noncomputable def stepS (a : SeeingAlgorithm State) (w : World) (d : Deletion w)
    (c : Config a.engine w) (arb : Arbitration a.engine w (look a w d c)) : Config a.engine w :=
  step a.engine w d (look a w d c) arb

/-- The run of a seeing team against a schedule of absent edges. -/
noncomputable def runS (a : SeeingAlgorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a.engine w) : ℕ → Config a.engine w
  | 0 => initialConfig a.engine w h
  | t + 1 => stepS a w (schedule t) (runS a w h schedule arbs t)
      (arbs t (look a w (schedule t) (runS a w h schedule arbs t)))

/-! ## Goal, time and model -/

/-- Every node is visited by configuration `T`. -/
def ExploredByS (a : SeeingAlgorithm State) (w : IWorld) (h : w.base.team = a.k)
    (schedule : ℕ → Deletion w.base) (arbs : ArbitrationSchedule a.engine w.base) (T : ℕ) : Prop :=
  ∀ v, ∃ t ≤ T, ∃ i, (runS a w.base h schedule arbs t).pos i = v

/-- Every admitted execution visits every node by configuration `T`. -/
def UniformExploreS (a : SeeingAlgorithm State) (w : IWorld) (T : ℕ) : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule, Admissible w schedule →
    ∀ arbs : ArbitrationSchedule a.engine w.base, ExploredByS a w h schedule arbs T

/-- Every admitted execution visits every node. -/
def ExploresS (a : SeeingAlgorithm State) (w : IWorld) : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule, Admissible w schedule →
    ∀ arbs : ArbitrationSchedule a.engine w.base, ∃ T, ExploredByS a w h schedule arbs T

open Classical in
/-- The worst-case exploration time over the admitted executions (`0` when unbounded, guarded by
`timeBounded` in `assembleSeeing`). -/
noncomputable def explorationTimeS (a : SeeingAlgorithm State) (w : IWorld) : ℕ :=
  if h : ∃ T, UniformExploreS a w T then Nat.find h else 0

/-- The model of seeing teams over the class of T-interval-connected, δ-recurrent rings; the fields
are those of `DynamicRingInterval.assemble`. -/
noncomputable def assembleSeeing (State : Type) (assumptions : Assumptions) : Model where
  assumptions := assumptions
  World := IWorld
  Algo := SeeingAlgorithm State
  goal := ExploresS
  Solves := ExploresS
  team := fun w => w.base.team
  size := fun w => w.base.n + 3
  edges := fun w => w.base.n + 3
  degree := fun _ => 2
  agents := SeeingAlgorithm.k
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := explorationTimeS
  timeBounded := fun a w => ∃ T, UniformExploreS a w T
  admits := fun a w => w.base.team = a.k
  knownBound := fun w => w.base.n + 3 + w.base.boundSlack

/-- The variant "Dynamic rings" with an agent that sees the edges present at its node. -/
noncomputable def model_dynamic_ring_seeing : Model :=
  assembleSeeing ℕ [("direction", "undirected"), ("dynamics", "1-interval"),
    ("termination", "perpetual"), ("topology", "ring")]

/-- The assumptions of the model are the survey's for the variant.  (The list is the value of
`Claims.exploration.assumptions_dynamic_ring`; this file does not import the claims, so that the
claims can import it.) -/
theorem model_dynamic_ring_seeing_assumptions :
    model_dynamic_ring_seeing.assumptions = [("direction", "undirected"),
      ("dynamics", "1-interval"), ("termination", "perpetual"), ("topology", "ring")] := rfl

/-- **The restated lower row** ([Ilcinkas2018Ring] Thm 4 p. 1158): for every `N = n + 3`, `T ≥ 1`,
`δ ≥ 1` and every single agent that sees the edges present at its node in each round (and may depend
on `n`, `T`, `δ`), some instance has an admitted schedule that keeps a node unvisited until
configuration `lowerTime N T δ - 1`. -/
def IlcinkasLowerSeeing (State : Type) : Prop :=
  ∀ n T δ : ℕ, 1 ≤ T → 1 ≤ δ → ∀ a : SeeingAlgorithm State, a.k = 1 →
    ∃ w : IWorld, w.base.n = n ∧ w.base.team = 1 ∧ w.base.boundSlack = 0 ∧ w.T = T ∧
      w.δ = some δ ∧ ¬ UniformExploreS a w (lowerTime (n + 3) T δ - 1)

/-! ## The adversary on positions in `ℤ` -/

/-- The adversary's record: the lifted position `z`, the visited interval `[-lo, hi]` and the number
`c` of consecutive rounds the edge in front of the agent has been absent. -/
structure Rec where
  z : ℤ
  hi : ℕ
  lo : ℕ
  c : ℕ

/-- The agent is at the clockwise end of the visited interval, before a removable edge. -/
def SiteUp (G : ℕ) (S : Rec) : Prop := S.z = S.hi ∧ 2 ≤ S.z ∧ (G : ℤ) ∣ S.z - 1

/-- The agent is at the counter-clockwise end of the visited interval, before a removable edge. -/
def SiteDown (G : ℕ) (S : Rec) : Prop := S.z = -(S.lo : ℤ) ∧ (G : ℤ) ∣ S.z

/-- A node is unvisited and δ-recurrence allows one more absence. -/
def Active (n δ : ℕ) (S : Rec) : Prop := S.hi + S.lo < n + 2 ∧ S.c + 1 < δ

open Classical in
/-- The side on which the adversary removes the edge at the agent's node in this round: `1`
clockwise, `-1` counter-clockwise, `0` no edge.  It depends on the past only. -/
noncomputable def side (n δ G : ℕ) (S : Rec) : ℤ :=
  if Active n δ S then (if SiteUp G S then 1 else if SiteDown G S then -1 else 0) else 0

open Classical in
/-- The record after a round in which the edge on side `e` was absent and the agent moved by `d`. -/
noncomputable def Rec.next (S : Rec) (e d : ℤ) : Rec :=
  ⟨S.z + d, max S.hi (S.z + d).toNat, max S.lo (-(S.z + d)).toNat,
    if e ≠ 0 ∧ d = 0 then S.c + 1 else 0⟩

theorem side_cases (n δ G : ℕ) (S : Rec) :
    side n δ G S = 0 ∨ (side n δ G S = 1 ∧ Active n δ S ∧ SiteUp G S) ∨
      (side n δ G S = -1 ∧ Active n δ S ∧ SiteDown G S) := by
  unfold side
  split_ifs with h1 h2 h3
  · exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
  · exact Or.inr (Or.inr ⟨rfl, h1, h3⟩)
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem side_up {n δ G : ℕ} {S : Rec} (h : Active n δ S) (hs : SiteUp G S) :
    side n δ G S = 1 := by
  unfold side
  rw [ite_eq_left h, ite_eq_left hs]

theorem side_down {n δ G : ℕ} {S : Rec} (h : Active n δ S) (hs : SiteDown G S) :
    side n δ G S = -1 := by
  have hn : ¬ SiteUp G S := fun hu => by
    have h1 := hu.2.1
    have h2 := hs.1
    omega
  unfold side
  rw [ite_eq_left h, ite_eq_right hn, ite_eq_left hs]

section sequence

variable {n δ G : ℕ} {S : ℕ → Rec} {D : ℕ → ℤ}

/-- The lifted position lies in the visited interval. -/
theorem rec_range (h0 : S 0 = ⟨0, 0, 0, 0⟩)
    (hS : ∀ t, S (t + 1) = (S t).next (side n δ G (S t)) (D t)) (t : ℕ) :
    -((S t).lo : ℤ) ≤ (S t).z ∧ (S t).z ≤ (S t).hi := by
  cases t with
  | zero => rw [h0]; simp
  | succ t => rw [hS]; dsimp only [Rec.next]; omega

/-- The visited interval grows. -/
theorem rec_mono (hS : ∀ t, S (t + 1) = (S t).next (side n δ G (S t)) (D t)) :
    Monotone (fun t => (S t).hi) ∧ Monotone (fun t => (S t).lo) := by
  constructor <;> refine monotone_nat_of_le_succ fun t => ?_ <;> rw [hS] <;>
    exact le_max_left _ _

/-- In `r` rounds the agent moves by at most `r`. -/
theorem rec_disp (hD : ∀ t, D t = 0 ∨ D t = 1 ∨ D t = -1)
    (hS : ∀ t, S (t + 1) = (S t).next (side n δ G (S t)) (D t)) (t r : ℕ) :
    (S (t + r)).z - (S t).z ≤ r ∧ (S t).z - (S (t + r)).z ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, hS]
    have hd := hD (t + r)
    dsimp only [Rec.next]
    push_cast
    omega

/-- **The count.**  While a node is unvisited, `x` removable edges clockwise and `y` counter-clockwise
have been crossed, each after `δ - 1` rounds of waiting, and they bound the visited interval.  When
all nodes are visited, at least `n + 2 + ⌊n / G⌋ (δ - 1)` rounds have passed. -/
theorem time_ge (hG : 1 ≤ G) (h0 : S 0 = ⟨0, 0, 0, 0⟩)
    (hD : ∀ t, D t = 0 ∨ D t = 1 ∨ D t = -1)
    (hS : ∀ t, S (t + 1) = (S t).next (side n δ G (S t)) (D t))
    (hB : ∀ t, side n δ G (S t) ≠ 0 → D t ≠ side n δ G (S t)) (t : ℕ) :
    ((S t).hi + (S t).lo < n + 2 ∧ ∃ x y, (S t).hi ≤ G * x + G + 1 ∧ (S t).lo ≤ G * y ∧
      (S t).hi + (S t).lo + (x + y) * (δ - 1) + (S t).c ≤ t) ∨
    n + 2 + n / G * (δ - 1) ≤ t := by
  induction t with
  | zero =>
    left
    rw [h0]
    exact ⟨by simp, 0, 0, by simp, by simp, by simp⟩
  | succ t ih =>
    rcases ih with ⟨h1, x, y, hx, hy, ht⟩ | h
    swap
    · right; omega
    have hr := rec_range h0 hS t
    have hd := hD t
    have hb := hB t
    rw [hS]
    generalize S t = A at *
    generalize D t = d at *
    have key : ∀ hi' lo' c' x' y', hi' ≤ G * x' + G + 1 → lo' ≤ G * y' →
        hi' + lo' + (x' + y') * (δ - 1) + c' ≤ t + 1 →
        (hi' + lo' < n + 2 ∧ ∃ x y, hi' ≤ G * x + G + 1 ∧ lo' ≤ G * y ∧
          hi' + lo' + (x + y) * (δ - 1) + c' ≤ t + 1) ∨ n + 2 + n / G * (δ - 1) ≤ t + 1 := by
      intro hi' lo' c' x' y' e1 e2 e3
      by_cases hlt : hi' + lo' < n + 2
      · exact Or.inl ⟨hlt, x', y', e1, e2, e3⟩
      · right
        have hq : n / G ≤ x' + y' := by
          apply Nat.le_of_lt_succ
          rw [Nat.div_lt_iff_lt_mul hG]
          have : (x' + y').succ * G = G * x' + G * y' + G := by
            rw [Nat.succ_eq_add_one]; ring
          omega
        have := Nat.mul_le_mul_right (δ - 1) hq
        omega
    dsimp only [Rec.next]
    by_cases hd0 : d = 0
    · have e1 : max A.hi (A.z + d).toNat = A.hi := by omega
      have e2 : max A.lo (-(A.z + d)).toNat = A.lo := by omega
      rw [e1, e2]
      refine key _ _ _ x y hx hy ?_
      split <;> omega
    rw [ite_eq_right (fun h => hd0 h.2)]
    by_cases hhi : A.z + d ≤ A.hi
    · by_cases hlo : -(A.lo : ℤ) ≤ A.z + d
      · have e1 : max A.hi (A.z + d).toNat = A.hi := by omega
        have e2 : max A.lo (-(A.z + d)).toNat = A.lo := by omega
        rw [e1, e2]
        exact key _ _ _ x y hx hy (by omega)
      · -- a new node counter-clockwise
        have hz : A.z = -(A.lo : ℤ) := by omega
        have hd1 : d = -1 := by omega
        have e1 : max A.hi (A.z + d).toNat = A.hi := by omega
        have e2 : max A.lo (-(A.z + d)).toNat = A.lo + 1 := by omega
        rw [e1, e2]
        by_cases hdv : (G : ℤ) ∣ A.z
        · have hc : δ ≤ A.c + 1 := by
            by_contra hc
            have hs := side_down (n := n) (δ := δ) ⟨h1, by omega⟩ ⟨hz, hdv⟩
            rw [hs] at hb
            exact hb (by omega) hd1
          refine key _ _ _ x (y + 1) hx (by rw [Nat.mul_succ]; omega) ?_
          rw [show x + (y + 1) = (x + y).succ from rfl, Nat.succ_mul]
          omega
        · have hne : A.lo ≠ G * y := by
            intro he
            apply hdv
            rw [hz, he]
            push_cast
            exact (Dvd.intro _ rfl).neg_right
          exact key _ _ _ x y hx (by omega) (by omega)
    · -- a new node clockwise
      have hz : A.z = (A.hi : ℤ) := by omega
      have hd1 : d = 1 := by omega
      have e1 : max A.hi (A.z + d).toNat = A.hi + 1 := by omega
      have e2 : max A.lo (-(A.z + d)).toNat = A.lo := by omega
      rw [e1, e2]
      by_cases hs : SiteUp G A
      · have hc : δ ≤ A.c + 1 := by
          by_contra hc
          have hs := side_up (n := n) (δ := δ) ⟨h1, by omega⟩ hs
          rw [hs] at hb
          exact hb (by omega) hd1
        refine key _ _ _ (x + 1) y (by rw [Nat.mul_succ]; omega) hy ?_
        rw [Nat.add_right_comm x 1 y, Nat.succ_mul]
        omega
      · have hne : A.hi ≠ G * x + G + 1 := by
          intro he
          refine hs ⟨hz, by omega, ⟨(x : ℤ) + 1, ?_⟩⟩
          rw [hz, he]
          push_cast
          ring
        exact key _ _ _ x y (by omega) hy (by omega)

/-- Two rounds in which different edges are absent are more than `G` rounds apart. -/
theorem removal_far (h0 : S 0 = ⟨0, 0, 0, 0⟩) (hD : ∀ t, D t = 0 ∨ D t = 1 ∨ D t = -1)
    (hS : ∀ t, S (t + 1) = (S t).next (side n δ G (S t)) (D t))
    (hB : ∀ t, side n δ G (S t) ≠ 0 → D t ≠ side n δ G (S t)) (r r' : ℕ) (hr : r ≤ r')
    (h : side n δ G (S r) ≠ 0) (h' : side n δ G (S r') ≠ 0)
    (hne : ¬ ((S r').z = (S r).z ∧ side n δ G (S r') = side n δ G (S r))) : r + G + 1 ≤ r' := by
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · exact absurd ⟨rfl, rfl⟩ hne
  have hdisp := rec_disp hD hS (r + 1) (r' - (r + 1))
  rw [show r + 1 + (r' - (r + 1)) = r' by omega] at hdisp
  have hz1 : (S (r + 1)).z = (S r).z + D r := by rw [hS]; rfl
  have hhi : (S r).hi ≤ (S r').hi := (rec_mono hS).1 hr
  have hlo : (S r).lo ≤ (S r').lo := (rec_mono hS).2 hr
  have hb := hB r h
  have hd := hD r
  have hR := rec_range h0 hS r
  rcases side_cases n δ G (S r) with e | ⟨e, -, a1, a2, a3⟩ | ⟨e, -, a1, a3⟩
  · exact absurd e h
  · rw [e] at hb
    have hG := Int.le_of_dvd (by omega) a3
    rcases side_cases n δ G (S r') with e' | ⟨e', -, b1, b2, b3⟩ | ⟨e', -, b1, b3⟩
    · exact absurd e' h'
    · have hdv := dvd_sub b3 a3
      have hzz : (S r').z ≠ (S r).z := fun hz => hne ⟨hz, by rw [e, e']⟩
      have := Int.le_of_dvd (by omega) hdv
      omega
    · omega
  · rw [e] at hb
    rcases side_cases n δ G (S r') with e' | ⟨e', -, b1, b2, b3⟩ | ⟨e', -, b1, b3⟩
    · exact absurd e' h'
    · have hG := Int.le_of_dvd (by omega) b3
      omega
    · have hdv := dvd_sub a3 b3
      have hzz : (S r').z ≠ (S r).z := fun hz => hne ⟨hz, by rw [e, e']⟩
      have := Int.le_of_dvd (by omega) hdv
      omega

/-- In every `δ` consecutive rounds there is one without a removal. -/
theorem exists_free_round (hδ : 1 ≤ δ) (h0 : S 0 = ⟨0, 0, 0, 0⟩)
    (hD : ∀ t, D t = 0 ∨ D t = 1 ∨ D t = -1)
    (hS : ∀ t, S (t + 1) = (S t).next (side n δ G (S t)) (D t))
    (hB : ∀ t, side n δ G (S t) ≠ 0 → D t ≠ side n δ G (S t)) (hG : 1 ≤ G) (t : ℕ) :
    ∃ r, t ≤ r ∧ r < t + δ ∧ side n δ G (S r) = 0 := by
  by_contra hcon
  have hall : ∀ r, t ≤ r → r < t + δ → side n δ G (S r) ≠ 0 :=
    fun r h1 h2 h3 => hcon ⟨r, h1, h2, h3⟩
  have hc : ∀ r, r < δ → r ≤ (S (t + r)).c := by
    intro r
    induction r with
    | zero => exact fun _ => Nat.zero_le _
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have e1 := hall (t + r) (by omega) (by omega)
      have e2 := hall (t + r + 1) (by omega) (by omega)
      have hz : (S (t + r + 1)).z = (S (t + r)).z := by
        by_contra hz
        have := removal_far h0 hD hS hB (t + r) (t + r + 1) (by omega) e1 e2 (fun h => hz h.1)
        omega
      have hz1 : (S (t + r + 1)).z = (S (t + r)).z + D (t + r) := by rw [hS]; rfl
      have hd0 : D (t + r) = 0 := by omega
      rw [← Nat.add_assoc, hS]
      dsimp only [Rec.next]
      rw [ite_eq_left ⟨e1, hd0⟩]
      omega
  have h1 := hc (δ - 1) (by omega)
  have h2 := hall (t + (δ - 1)) (by omega) (by omega)
  rcases side_cases n δ G (S (t + (δ - 1))) with e | ⟨-, e, -⟩ | ⟨-, e, -⟩
  · exact h2 e
  · have := e.2; omega
  · have := e.2; omega

end sequence

/-! ## The adversary against any deterministic system on the ring -/

section system

open Fin.NatCast Fin.IntCast Fin.CommRing

/-- The displacement of a step from `p` to a neighbour, or to `p` itself. -/
def shift {m : ℕ} (p q : Fin (m + 3)) : ℤ := if q = p then 0 else if q = p + 1 then 1 else -1

theorem shift_cases {m : ℕ} (p q : Fin (m + 3)) :
    shift p q = 0 ∨ shift p q = 1 ∨ shift p q = -1 := by
  unfold shift
  split_ifs <;> simp

/-- A step that stays or follows an edge of the ring moves by its displacement. -/
theorem add_shift (b : World) (d : Deletion b) (p q : Fin (b.n + 3))
    (h : q = p ∨ (snapshot b d).Adj p q) : q = p + ((shift p q : ℤ) : Fin (b.n + 3)) := by
  unfold shift
  split_ifs with h1 h2
  · simpa using h1
  · simpa using h2
  · have hadj : (SimpleGraph.cycleGraph (b.n + 3)).Adj p q := by
      rcases h with h | h
      · exact absurd h h1
      · cases d with
        | none => exact h
        | some e => exact h.1
    have hm : q ∈ (SimpleGraph.cycleGraph (b.n + 3)).neighborSet p := hadj
    rw [show (SimpleGraph.cycleGraph (b.n + 3)).neighborSet p = {p - 1, p + 1} from
      SimpleGraph.cycleGraph_neighborSet] at hm
    rcases hm with hm | hm
    · rw [hm]; push_cast; ring
    · exact absurd hm h2

open Classical in
/-- The absent edge: the edge on side `e` of the node with lifted position `z`, from origin `o`. -/
noncomputable def cut (b : World) (o : Fin (b.n + 3)) (z e : ℤ) : Deletion b :=
  if e = 0 then none
  else some (o + (z : Fin (b.n + 3)), o + (z : Fin (b.n + 3)) + (e : Fin (b.n + 3)))

variable {C : Type*}

/-- The run of the system against the adversary, with the adversary's record.  The absent edge of a
round is chosen from the record before the system makes its step. -/
noncomputable def chase (b : World) (δ G : ℕ) (pos : C → Fin (b.n + 3)) (c₀ : C)
    (next : ℕ → Deletion b → C → C) : ℕ → C × Rec
  | 0 => (c₀, ⟨0, 0, 0, 0⟩)
  | t + 1 =>
    let x := chase b δ G pos c₀ next t
    let e := side b.n δ G x.2
    let c' := next t (cut b (pos c₀) x.2.z e) x.1
    (c', x.2.next e (shift (pos x.1) (pos c')))

/-- **An adaptive adversary as one evolving ring.**  Let a deterministic system have a position on
the ring that, in each round, stays or crosses an edge present in that round; its step may use the
whole present ring and the whole past.  Then one δ-recurrent T-interval-connected evolving ring,
fixed in advance, keeps some node unvisited in every configuration before `lowerTime`. -/
theorem exists_delaying_schedule (b : World) (T δ : ℕ) (hδ : 1 ≤ δ) (pos : C → Fin (b.n + 3))
    (c₀ : C) (next : ℕ → Deletion b → C → C)
    (hnext : ∀ t d c, pos (next t d c) = pos c ∨
      (snapshot b d).Adj (pos c) (pos (next t d c))) :
    ∃ s : ℕ → Deletion b, Admissible ⟨b, T, some δ⟩ s ∧ ∃ v, ∀ r : ℕ → C, r 0 = c₀ →
      (∀ t, r (t + 1) = next t (s t) (r t)) → ∀ t < lowerTime (b.n + 3) T δ, pos (r t) ≠ v := by
  have hG : 1 ≤ gap T := le_max_left _ _
  have hGT : T ≤ gap T + 1 := by unfold gap; omega
  generalize hg : gap T = G at hG hGT
  let X := chase b δ G pos c₀ next
  let S : ℕ → Rec := fun t => (X t).2
  let E : ℕ → ℤ := fun t => side b.n δ G (S t)
  let s : ℕ → Deletion b := fun t => cut b (pos c₀) (S t).z (E t)
  let D : ℕ → ℤ := fun t => shift (pos (X t).1) (pos (X (t + 1)).1)
  have hX : ∀ t, (X (t + 1)).1 = next t (s t) (X t).1 := fun _ => rfl
  have h0 : S 0 = ⟨0, 0, 0, 0⟩ := rfl
  have hS : ∀ t, S (t + 1) = (S t).next (side b.n δ G (S t)) (D t) := fun _ => rfl
  have hD : ∀ t, D t = 0 ∨ D t = 1 ∨ D t = -1 := fun t => shift_cases _ _
  have hmove : ∀ t, pos (X (t + 1)).1 = pos (X t).1 ∨
      (snapshot b (s t)).Adj (pos (X t).1) (pos (X (t + 1)).1) := by
    intro t
    rw [hX]
    exact hnext t (s t) (X t).1
  have hadd : ∀ t, pos (X (t + 1)).1 = pos (X t).1 + ((D t : ℤ) : Fin (b.n + 3)) :=
    fun t => add_shift b (s t) _ _ (hmove t)
  have hpos : ∀ t, pos (X t).1 = pos c₀ + (((S t).z : ℤ) : Fin (b.n + 3)) := by
    intro t
    induction t with
    | zero => rw [h0]; simp [X, chase]
    | succ t ih =>
      rw [hadd, ih, hS]
      dsimp only [Rec.next]
      push_cast
      ring
  have hB : ∀ t, side b.n δ G (S t) ≠ 0 → D t ≠ side b.n δ G (S t) := by
    intro t he hde
    rcases hmove t with hm | hm
    · have : D t = 0 := ite_eq_left hm
      exact he (hde ▸ this)
    · rw [hadd t, hde, hpos t] at hm
      have hs : s t = some (pos c₀ + (((S t).z : ℤ) : Fin (b.n + 3)),
          pos c₀ + (((S t).z : ℤ) : Fin (b.n + 3)) +
            ((side b.n δ G (S t) : ℤ) : Fin (b.n + 3))) := ite_eq_right he
      rw [hs] at hm
      exact hm.2 (Or.inl ⟨rfl, rfl⟩)
  have hfree : ∀ t, side b.n δ G (S t) = 0 → s t = none := fun t h => ite_eq_left h
  have hle : ∀ d : Deletion b, snapshot b d ≤ snapshot b none := by
    intro d
    cases d with
    | none => exact le_rfl
    | some e => exact fun _ _ h => h.1
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · -- T-interval connectivity
    intro t
    have hex : ∃ d : Deletion b, ∀ j : Fin T, snapshot b d ≤ snapshot b (s (t + j)) := by
      by_cases hst : ∃ j : Fin T, side b.n δ G (S (t + j)) ≠ 0
      · obtain ⟨j0, hj0⟩ := hst
        refine ⟨s (t + j0), fun j => ?_⟩
        by_cases hj : side b.n δ G (S (t + j)) = 0
        · rw [hfree _ hj]; exact hle _
        · have b1 := j.isLt
          have b2 := j0.isLt
          have hsame : (S (t + j)).z = (S (t + j0)).z ∧
              side b.n δ G (S (t + j)) = side b.n δ G (S (t + j0)) := by
            by_contra hcon
            rcases le_total j0.val j.val with hl | hl
            · have := removal_far h0 hD hS hB _ _ (by omega) hj0 hj hcon
              omega
            · have := removal_far h0 hD hS hB (t + j) (t + j0) (by omega) hj hj0
                (fun h => hcon ⟨h.1.symm, h.2.symm⟩)
              omega
          have : s (t + j) = s (t + j0) := by
            change cut b _ (S (t + j)).z (side b.n δ G (S (t + j))) = _
            rw [hsame.1, hsame.2]
          rw [this]
      · refine ⟨none, fun j => ?_⟩
        rw [hfree (t + j) (by_contra fun h => hst ⟨j, h⟩)]
    obtain ⟨d, hd⟩ := hex
    exact (snapshot_connected b d).mono (le_iInf hd)
  · -- δ-recurrence
    intro t x y hxy
    obtain ⟨r, h1, h2, h3⟩ := exists_free_round hδ h0 hD hS hB hG t
    refine ⟨r, h1, h2, ?_⟩
    change (snapshot b (s r)).Adj x y
    rw [hfree r h3]
    exact hxy
  · -- the unvisited node
    have hlow : lowerTime (b.n + 3) T δ = b.n + 2 + b.n / G * (δ - 1) := by
      rw [← hg]; rfl
    obtain ⟨L, hL⟩ : ∃ L, lowerTime (b.n + 3) T δ = L + 1 := ⟨b.n + 1 + b.n / G * (δ - 1), by omega⟩
    have hlt : (S L).hi + (S L).lo < b.n + 2 := by
      rcases time_ge hG h0 hD hS hB L with h1 | h1
      · exact h1.1
      · omega
    refine ⟨pos c₀ + ((((S L).hi : ℤ) + 1 : ℤ) : Fin (b.n + 3)), fun r hr0 hr t ht hv => ?_⟩
    have hrX : ∀ t, r t = (X t).1 := by
      intro t
      induction t with
      | zero => exact hr0
      | succ t ih => rw [hr, ih, hX]
    rw [hrX, hpos] at hv
    have hv' := add_left_cancel hv
    have hdvd := ((CharP.intCast_eq_intCast (Fin (b.n + 3)) (b.n + 3)).mp hv').dvd
    have hR := rec_range h0 hS t
    have h1 : (S t).hi ≤ (S L).hi := (rec_mono hS).1 (by omega)
    have h2 : (S t).lo ≤ (S L).lo := (rec_mono hS).2 (by omega)
    have := Int.le_of_dvd (by omega) hdvd
    push_cast at this
    omega

end system

/-! ## The lower bound for seeing agents -/

/-- In a round of the engine an agent stays or crosses an edge present in that round. -/
theorem step_stay_or_adj (a : Algorithm State) (w : World) (d : Deletion w) (c : Config a w)
    (arb : Arbitration a w c) (i : Fin a.k) :
    (step a w d c arb).pos i = c.pos i ∨
      (snapshot w d).Adj (c.pos i) ((step a w d c arb).pos i) := by
  classical
  by_cases hg : granted a w c arb i
  · rw [step_pos_granted _ _ _ _ _ _ hg]
    exact move_legal _ _ _
  · left
    simp [step, hg]

/-- **[Ilcinkas2018Ring] Theorem 4** (p. 1158) for a seeing agent, at every instance: whatever the
start, the orientation and the announced bound on the size, no single seeing agent explores every
admitted ring before `lowerTime`. -/
theorem not_uniformExploreS (a : SeeingAlgorithm State) (hk : a.k = 1) (w : IWorld)
    (hteam : w.base.team = 1) (δ : ℕ) (hδ : 1 ≤ δ) (hw : w.δ = some δ) (L : ℕ)
    (hL : L < lowerTime (w.base.n + 3) w.T δ) : ¬ UniformExploreS a w L := by
  intro hu
  obtain ⟨b, T, δ'⟩ := w
  dsimp only at hteam hw hL
  subst hw
  have h : b.team = a.k := hteam.trans hk.symm
  let i : Fin a.engine.k := ⟨0, by change 0 < a.k; omega⟩
  let arbs := prioritySchedule a.engine b
  obtain ⟨s, hs, v, hv⟩ := exists_delaying_schedule b T δ hδ
    (fun c : Config a.engine b => c.pos i) (initialConfig a.engine b h)
    (fun t d c => stepS a b d c (arbs t (look a b d c)))
    (fun t d c => step_stay_or_adj a.engine b d (look a b d c) _ i)
  obtain ⟨t, ht, j, hj⟩ := hu h s hs arbs v
  have hji : j = i := Fin.ext (by
    have h1 : j.val < a.k := j.isLt
    have h2 : i.val < a.k := i.isLt
    omega)
  rw [hji] at hj
  exact hv (runS a b h s arbs) rfl (fun _ => rfl) t (by omega) hj

/-- **The restated row**, for agents with any state type. -/
theorem ilcinkasLowerSeeing (State : Type) : IlcinkasLowerSeeing State := by
  intro n T δ _ hδ a hk
  refine ⟨⟨{ n := n, team := 1, start := fun _ => 0 }, T, some δ⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine not_uniformExploreS a hk _ rfl δ hδ rfl _ ?_
  change lowerTime (n + 3) T δ - 1 < lowerTime (n + 3) T δ
  have : 1 ≤ lowerTime (n + 3) T δ := by unfold lowerTime; omega
  omega

/-- The bound on the model's time: a single seeing agent with a bounded exploration time on an
instance needs at least `lowerTime` rounds there. -/
theorem lowerTime_le_time (alg : model_dynamic_ring_seeing.Algo)
    (w : model_dynamic_ring_seeing.World) (hk : model_dynamic_ring_seeing.agents alg = 1)
    (hadm : model_dynamic_ring_seeing.admits alg w) (δ : ℕ) (hδ : 1 ≤ δ)
    (hw : IWorld.δ w = some δ) (hb : model_dynamic_ring_seeing.timeBounded alg w) :
    lowerTime (model_dynamic_ring_seeing.size w) (IWorld.T w) δ ≤
      model_dynamic_ring_seeing.time alg w := by
  classical
  by_contra hlt
  have hb' : ∃ T, UniformExploreS alg w T := hb
  have ht : model_dynamic_ring_seeing.time alg w = Nat.find hb' := dite_eq_left hb'
  rw [ht] at hlt
  exact not_uniformExploreS alg hk w (Eq.trans hadm hk) δ hδ hw _ (not_le.mp hlt)
    (Nat.find_spec hb')

/-! ## The engine's agents are seeing agents -/

/-- An agent of the engine as a seeing agent that ignores its sight. -/
def ofBlind (a : Algorithm State) : SeeingAlgorithm State where
  k := a.k
  initial := a.initial
  program := fun v _ s => a.program v s

/-- The configuration without the sight. -/
def forget (a : Algorithm State) (w : World) (c : Config (ofBlind a).engine w) : Config a w where
  pos := c.pos
  state := fun i => (c.state i).1
  stopped := c.stopped
  lastBlocked := c.lastBlocked
  port := c.port
  lastFailed := c.lastFailed

theorem proposed_ofBlind (a : Algorithm State) (w : World) (c : Config (ofBlind a).engine w)
    (i : Fin a.k) : proposed (ofBlind a).engine w c i =
      (((proposed a w (forget a w c) i).1, (c.state i).2), (proposed a w (forget a w c) i).2) := by
  unfold proposed
  change (if c.stopped i then _ else _) = ((((if c.stopped i then _ else _) : State × Action).1, _),
    ((if c.stopped i then _ else _) : State × Action).2)
  split <;> rfl

theorem eligible_ofBlind (a : Algorithm State) (w : World) (c : Config (ofBlind a).engine w)
    (v : Fin (w.n + 3)) (p : Bool) (i : Fin a.k) :
    eligible (ofBlind a).engine w c v p i ↔ eligible a w (forget a w c) v p i := by
  unfold eligible
  rw [proposed_ofBlind]
  exact Iff.rfl

/-- The same decision of the arbiter, without the sight. -/
def forgetArb (a : Algorithm State) (w : World) (c : Config (ofBlind a).engine w)
    (arb : Arbitration (ofBlind a).engine w c) : Arbitration a w (forget a w c) where
  select := arb.select
  eligible_of_select := fun v p i h =>
    (eligible_ofBlind a w c v p i).mp (arb.eligible_of_select v p i h)
  select_of_nonempty := fun v p ⟨i, hi⟩ =>
    arb.select_of_nonempty v p ⟨i, (eligible_ofBlind a w c v p i).mpr hi⟩

theorem granted_ofBlind (a : Algorithm State) (w : World) (c : Config (ofBlind a).engine w)
    (arb : Arbitration (ofBlind a).engine w c) (i : Fin a.k) :
    granted (ofBlind a).engine w c arb i ↔ granted a w (forget a w c) (forgetArb a w c arb) i := by
  unfold granted
  rw [proposed_ofBlind]
  exact Iff.rfl

theorem forget_step (a : Algorithm State) (w : World) (d : Deletion w)
    (c : Config (ofBlind a).engine w) (arb : Arbitration (ofBlind a).engine w c) :
    forget a w (step (ofBlind a).engine w d c arb) =
      step a w d (forget a w c) (forgetArb a w c arb) := by
  classical
  have hp := fun i : Fin (ofBlind a).engine.k => proposed_ofBlind a w c i
  have hg := fun i : Fin (ofBlind a).engine.k => propext (granted_ofBlind a w c arb i)
  unfold step
  simp only [hp, hg]
  rfl

/-- **The bridge**: an agent of the engine keeps its exploration bound as a seeing agent. -/
theorem uniformExploreS_ofBlind (a : Algorithm State) (w : IWorld) (T : ℕ)
    (hu : UniformExplore a w T) : UniformExploreS (ofBlind a) w T := by
  classical
  intro h s hs arbs v
  let R := runS (ofBlind a) w.base h s arbs
  let K := fun t => look (ofBlind a) w.base (s t) (R t)
  let arbs' : ArbitrationSchedule a w.base := fun t c =>
    if hc : forget a w.base (K t) = c then hc ▸ forgetArb a w.base (K t) (arbs t (K t))
    else priorityArbitration a w.base c
  have hrun : ∀ t, run a w.base h s arbs' t = forget a w.base (R t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hK : forget a w.base (R t) = forget a w.base (K t) := rfl
      have ha : arbs' t (forget a w.base (K t)) =
          forgetArb a w.base (K t) (arbs t (K t)) := by
        simp only [arbs', dite_true]
      change step a w.base (s t) (run a w.base h s arbs' t)
        (arbs' t (run a w.base h s arbs' t)) = _
      rw [ih, hK, ha]
      exact (forget_step a w.base (s t) (K t) (arbs t (K t))).symm
  obtain ⟨t, ht, i, hi⟩ := hu h s hs arbs' v
  rw [hrun] at hi
  exact ⟨t, ht, i, hi⟩

/-- The restated row implies the row for the engine's agent, which does not see the edges. -/
theorem ilcinkasLower_of_seeing (State : Type) (h : IlcinkasLowerSeeing State) :
    IlcinkasLower State := by
  intro n T δ hT hδ a hk
  obtain ⟨w, h1, h2, h3, h4, h5, h6⟩ := h n T δ hT hδ (ofBlind a) hk
  exact ⟨w, h1, h2, h3, h4, h5, fun hu => h6 (uniformExploreS_ofBlind a w _ hu)⟩

/-! ## Non-vacuity -/

/-- **A solver**: one seeing agent explores every admitted one-agent instance with finite `δ`, in
bounded time. -/
theorem seeing_solver : ∃ alg : model_dynamic_ring_seeing.Algo,
    model_dynamic_ring_seeing.agents alg = 1 ∧ ∀ w : model_dynamic_ring_seeing.World,
      model_dynamic_ring_seeing.team w = 1 → (∃ δ, IWorld.δ w = some δ) →
        model_dynamic_ring_seeing.admits alg w ∧ model_dynamic_ring_seeing.Solves alg w ∧
          model_dynamic_ring_seeing.timeBounded alg w := by
  refine ⟨ofBlind stubborn, rfl, fun w hteam ⟨δ, hδ⟩ => ?_⟩
  have hu := uniformExploreS_ofBlind stubborn w _ (stubborn_explores w δ hδ)
  exact ⟨hteam, fun h s hs arbs => ⟨_, hu h s hs arbs⟩, _, hu⟩

/-- An agent that always stays does not move. -/
theorem stay_posS (w : World) (h : w.team = (ofBlind stay).k) (s : ℕ → Deletion w)
    (arbs : ArbitrationSchedule (ofBlind stay).engine w) (t : ℕ) (i : Fin stay.k) :
    (runS (ofBlind stay) w h s arbs t).pos i = w.start (Fin.cast h.symm i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hst := congrArg (fun c => c.pos i) (forget_step stay w (s t)
      (look (ofBlind stay) w (s t) (runS (ofBlind stay) w h s arbs t)) (arbs t _))
    exact (hst.trans (stay_step w (s t) _ _ i)).trans ih

/-- **A failing agent**: the seeing agent that always stays explores no admitted one-agent instance
with `δ ≥ 1`. -/
theorem seeing_failure : ∃ alg : model_dynamic_ring_seeing.Algo,
    model_dynamic_ring_seeing.agents alg = 1 ∧ ∀ w : model_dynamic_ring_seeing.World,
      model_dynamic_ring_seeing.team w = 1 → (∀ δ, IWorld.δ w = some δ → 1 ≤ δ) →
        model_dynamic_ring_seeing.admits alg w ∧ ¬ model_dynamic_ring_seeing.Solves alg w := by
  refine ⟨ofBlind stay, rfl, fun w hteam hδ => ⟨hteam, fun hex => ?_⟩⟩
  have h : (IWorld.base w).team = (ofBlind stay).k := hteam
  let i : Fin stay.k := ⟨0, by decide⟩
  obtain ⟨T, hT⟩ := hex h (fun _ => none) (fullRing_admissible w hδ) (prioritySchedule _ _)
  obtain ⟨t, _, j, hj⟩ := hT ((IWorld.base w).start (Fin.cast h.symm i) + 1)
  have hji : j = i := Subsingleton.elim (α := Fin stay.k) j i
  rw [hji, stay_posS] at hj
  have hne : (1 : Fin ((IWorld.base w).n + 3)) ≠ 0 := by
    intro h1
    have := congrArg Fin.val h1
    simp at this
  exact hne (by simpa using hj.symm)

end MobilityMatters.Survey.Exploration.RowsDynamicRingSeeing
