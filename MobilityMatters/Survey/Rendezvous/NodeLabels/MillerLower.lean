module

public import MobilityMatters.Survey.Rendezvous.NodeLabelsPathsModel
public import MobilityMatters.Assemble.GraphAgents.OrientedRing
public import MobilityMatters.Theorems.LinialPathColouring

@[expose] public section

/-!
# The lower bound `Ω(d log* σ_max)` for rendezvous on rings with labelled nodes (hub task #6889)

[Miller2025Fast] Lemma 4.9, p. 28 (`d = 1`), and Theorem 4.10, p. 29 (known `d > 1`), carried to
rings: the proposition `millerLowerSimultaneous` of `Survey/Rendezvous/NodeLabelsPathsModel.lean`,
which that file only states, and with it `millerLower`.  **No survey row is booked here.**

**The transfer to rings is ours.** Both source results are about the infinite line.  The ring form,
with `n ≥ d log* σ_max`, is a remark of section 1.3, p. 5, without a written proof.

## Table (source → Lean name → status)

| source ([Miller2025Fast]) | Lean name | status, hypotheses |
|---|---|---|
| Lemma 4.9, p. 28, and Theorem 4.10, p. 29, on rings, all `d ≥ 1` | `millerLowerSimultaneous_holds` | PROVED, no hypothesis, constant `4` |
| the same, only for algorithms that meet under every delay | `millerLower_holds` | PROVED, no hypothesis |
| the same, for one algorithm `a` and one `d` | `exists_slow_ring` | PROVED; `hd`: `d ≥ 1`. Nothing is assumed about `a` |
| Proposition 4.5, p. 25 (behaviour is fixed by what is seen) | `lineRun_congr` | PROVED in another form: the run up to round `T` depends only on the labels within distance `T` |
| Proposition 4.6, p. 25 (equal behaviour, no meeting) | `no_meeting` | PROVED on the oriented ring; `hd`, `hdn`: `0 < d < n`; `he`: equal displacements in round `t` |
| Lemma 4.7, p. 26 (the behaviour is a proper colouring) | `behaviour`, `not_met_of_behaviour_eq` | PROVED in another form: windows of `2r + 1` blocks of `d` nodes, displacements instead of base-4 strings; hypotheses in the statement |
| Lemma 4.8, p. 27 (reduction to 3 colours by `EarlyStopCV`) | none | NOT STATED, not needed: `card_le_of_increasing` (#6888) takes any finite colour set |
| Theorem 4.10, proof, p. 29-30 (stages of `d` rounds, dummy nodes) | `blockLab` | replaced by blocks of `d` nodes; no algorithm `Arv-adj` is built |
| Lemma 4.9 and Theorem 4.10 on the infinite line | none | NOT FORMALISED (the model has finite rings only) |

## The argument

1. *The rings* (`ringInst`).  Port `0` leads clockwise at every node, so the lower bound also holds
   for agents with a common orientation.  The ring has `6r + 2` blocks of `d` nodes, and node `i` has the
   label `d g(i / d) + i % d` for an injective `g`, the key of the block.  The agents start on the first
   nodes of the blocks `r` and `r + 1`, at distance `d`.
2. *Behaviour.*  The displacements of an agent up to round `d r` depend only on the keys of the
   `2r + 1` blocks around its start.  If they are the same for both agents, the agents keep their
   distance along the ring and do not meet by round `d r`.
3. *Elimination.*  If the two windows of every increasing sequence of `2r + 2` keys from
   `[tower N, tower (4r))` had different behaviours, Linial's elimination would bound the number
   of keys by `2r` exponentials on top of the number of behaviours, that is by `tower (3r + 3)` for
   `r ≥ d`.  There are more keys (`exists_equal_behaviour`).
4. *Conclusion.*  On the ring of a sequence with equal behaviours every meeting takes more than `d r`
   rounds, and `N ≤ log* σ_max ≤ 4r`.

`d` is fixed before `N`, so `r` may be chosen larger than `d`; this is why the number of behaviours in
`d r` rounds does no harm.

## Remarks

* The hypothesis of `millerLowerSimultaneous` that `a` meets on all rings at distance `d` is not used:
  if the agents never meet on the ring found, the bound on the meeting rounds holds vacuously there.
  For an algorithm that does meet, the round is one of those bounded.
* `log*` is the engine's `logStar` (rounded-down logarithms), as in the statement.
* `sigmaMax` is attained at the start node of block `r + 1`, as in the source (larger start label).
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels.MillerLower

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.NodeLabelledView
open MobilityMatters.Assemble.GraphAgents.OrientedRing
open MobilityMatters.Assemble.GraphAgentsArbitraryLabels
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Theorems.LinialPathColouring

/-! ## 1. The solo run on the integer line -/

/-- One move on the line whose ports are oriented: port `0` leads to `x + 1`, port `1` to `x - 1`. -/
def lineMove (x : ℤ) (e : Option ℕ) : Option ℕ → ℤ × Option ℕ
  | some 0 => (x + 1, some 1)
  | some 1 => (x - 1, some 0)
  | _ => (x, e)

/-- The solo run on the line with labels `l`, in the coordinates of the agent (it starts at `0`):
coordinate, entry port, state. -/
def lineRun (a : NLAlgo) (l : ℤ → ℕ) : ℕ → ℤ × Option ℕ × ℕ
  | 0 => (0, none, a.init)
  | t + 1 =>
    let c := lineRun a l t
    let r := a.step c.2.2 ⟨l c.1, 2, c.2.1⟩
    let m := lineMove c.1 c.2.1 r.2
    (m.1, m.2, r.1)

/-- A move changes the coordinate by at most one. -/
theorem lineMove_near (x : ℤ) (e o : Option ℕ) :
    x - 1 ≤ (lineMove x e o).1 ∧ (lineMove x e o).1 ≤ x + 1 := by
  rcases o with _ | _ | _ | p <;> simp only [lineMove] <;> omega

/-- After `t` rounds the agent is within distance `t` of its start. -/
theorem lineRun_near (a : NLAlgo) (l : ℤ → ℕ) (t : ℕ) :
    -(t : ℤ) ≤ (lineRun a l t).1 ∧ (lineRun a l t).1 ≤ t := by
  induction t with
  | zero => simp [lineRun]
  | succ t ih =>
    have h := lineMove_near (lineRun a l t).1 (lineRun a l t).2.1
      (a.step (lineRun a l t).2.2 ⟨l (lineRun a l t).1, 2, (lineRun a l t).2.1⟩).2
    simp only [lineRun]
    push_cast
    omega

/-- The run up to round `T` depends only on the labels within distance `T`. -/
theorem lineRun_congr (a : NLAlgo) {l l' : ℤ → ℕ} {T : ℕ}
    (h : ∀ j : ℤ, -(T : ℤ) ≤ j → j ≤ T → l j = l' j) :
    ∀ t ≤ T, lineRun a l t = lineRun a l' t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hn := lineRun_near a l' t
    have e := h (lineRun a l' t).1 (by omega) (by omega)
    simp only [lineRun]
    rw [ih (by omega), e]

/-! ## 2. The oriented ring -/

/-- The node of the `n`-ring at the integer coordinate `x`. -/
def nodeAt (n : ℕ) (hn : 3 ≤ n) (x : ℤ) : Fin n :=
  ⟨(x % n).toNat, by
    have h1 := Int.emod_nonneg x (show (n : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < n by omega)
    omega⟩

theorem dvd_nodeAt {n : ℕ} (hn : 3 ≤ n) (x : ℤ) : (n : ℤ) ∣ x - (nodeAt n hn x).val := by
  have h1 := Int.emod_nonneg x (show (n : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_add_mul_ediv x n
  refine ⟨x / n, ?_⟩
  simp only [nodeAt]
  omega

theorem nodeAt_eq {n : ℕ} (hn : 3 ≤ n) {x : ℤ} {v : Fin n} (h : (n : ℤ) ∣ x - v.val) :
    nodeAt n hn x = v := by
  obtain ⟨k, hk⟩ := h
  have hv := v.isLt
  apply Fin.ext
  simp only [nodeAt]
  rw [show x = v.val + n * k by omega, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem nodeAt_val {n : ℕ} (hn : 3 ≤ n) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < n) :
    (nodeAt n hn x).val = x.toNat := by
  simp only [nodeAt]
  rw [Int.emod_eq_of_lt h0 h1]

theorem succR_nodeAt {n : ℕ} (hn : 3 ≤ n) (x : ℤ) :
    succR (nodeAt n hn x) = nodeAt n hn (x + 1) := by
  symm
  apply nodeAt_eq
  obtain ⟨k, hk⟩ := dvd_nodeAt hn x
  rw [succR_val]
  split_ifs with h
  · refine ⟨k + 1, ?_⟩
    rw [mul_add, mul_one]
    push_cast
    omega
  · refine ⟨k, ?_⟩
    push_cast
    omega

theorem predR_nodeAt {n : ℕ} (hn : 3 ≤ n) (x : ℤ) :
    predR (nodeAt n hn x) = nodeAt n hn (x - 1) := by
  rw [← predR_succR (nodeAt n hn (x - 1)), succR_nodeAt]
  congr 2
  omega

/-- The oriented `n`-ring with visible node labels `lab` and two agents, which start at the
coordinates `x` and `y`. -/
def ringInst (n : ℕ) (hn : 3 ≤ n) (lab : Fin n ↪ ℕ) (x y : ℤ) : GraphAgentInstance :=
  { orientedRingInstance n hn with
    team := 2
    hteam := by omega
    start := fun i => nodeAt n hn (if i.val = 0 then x else y)
    labels := fun _ => 0
    goodCount := 2
    hgoodCount := le_rfl
    nodeLabel := lab
    labelsVisible := true }

theorem ringInst_ok (n : ℕ) (hn : 3 ≤ n) (lab : Fin n ↪ ℕ) (x y : ℤ) :
    NLOk (ringInst n hn lab x y) :=
  ⟨orientedRingInstance_isRing n hn, rfl, rfl⟩

/-- The run on the oriented ring is the run on the line, taken modulo `n`. -/
theorem nlRun_ring (a : NLAlgo) (n : ℕ) (hn : 3 ≤ n) (lab : Fin n ↪ ℕ) (x y p : ℤ) (t : ℕ) :
    nlRun a (ringInst n hn lab x y) (nodeAt n hn p) t =
      (nodeAt n hn (p + (lineRun a (fun j => lab (nodeAt n hn (p + j))) t).1),
        (lineRun a (fun j => lab (nodeAt n hn (p + j))) t).2) := by
  induction t with
  | zero =>
    simp only [nlRun, lineRun, add_zero]
    rfl
  | succ t ih =>
    simp only [nlRun, lineRun]
    rw [ih]
    generalize lineRun a (fun j => lab (nodeAt n hn (p + j))) t = c
    obtain ⟨z, e, q⟩ := c
    change (let r := a.step q ⟨lab (nodeAt n hn (p + z)), 2, e⟩
      let m := nlMove (ringInst n hn lab x y) (nodeAt n hn (p + z)) e r.2
      (m.1, m.2, r.1)) = _
    generalize a.step q ⟨lab (nodeAt n hn (p + z)), 2, e⟩ = r
    obtain ⟨q', o⟩ := r
    rcases o with _ | _ | _ | k
    · rfl
    · change (succR (nodeAt n hn (p + z)), some 1, q') = (nodeAt n hn (p + (z + 1)), some 1, q')
      rw [succR_nodeAt, add_assoc]
    · change (predR (nodeAt n hn (p + z)), some 0, q') = (nodeAt n hn (p + (z - 1)), some 0, q')
      rw [predR_nodeAt, add_sub_assoc]
    · have h : ¬ k + 1 + 1 < (ringInst n hn lab x y).G.degree (nodeAt n hn (p + z)) := by
        change ¬ k + 1 + 1 < 2
        omega
      simp only [nlMove, lineMove, dite_eq_right h]
      rfl

/-- Along a walk the coordinate changes by at most the length of the walk, modulo `n`. -/
theorem walk_shift {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (w : (ringGraph n hn).Walk u v) :
    ∃ z : ℤ, -(w.length : ℤ) ≤ z ∧ z ≤ w.length ∧ (n : ℤ) ∣ (v.val : ℤ) - u.val - z := by
  induction w with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | @cons u v' w' h p ih =>
    obtain ⟨z, h1, h2, k, hk⟩ := ih
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    rcases h with h | h
    · have e := congrArg Fin.val h
      rw [succR_val] at e
      split_ifs at e with hc
      · refine ⟨z + 1, by omega, by omega, k - 1, ?_⟩
        rw [mul_sub, mul_one]; omega
      · exact ⟨z + 1, by omega, by omega, k, by omega⟩
    · have e := congrArg Fin.val h
      rw [predR_val] at e
      split_ifs at e with hc
      · refine ⟨z - 1, by omega, by omega, k + 1, ?_⟩
        rw [mul_add, mul_one]; omega
      · exact ⟨z - 1, by omega, by omega, k, by omega⟩

theorem ring_connected {n : ℕ} (hn : 3 ≤ n) : (ringGraph n hn).Connected :=
  (orientedRingInstance_isRing n hn).1

/-- Two nodes `d` steps apart, `2 d ≤ n`, are at distance `d`. -/
theorem dist_nodeAt {n : ℕ} (hn : 3 ≤ n) (x : ℤ) {d : ℕ} (hd : 2 * d ≤ n) :
    (ringGraph n hn).dist (nodeAt n hn x) (nodeAt n hn (x + d)) = d := by
  apply le_antisymm
  · clear hd
    induction d with
    | zero => simp
    | succ d ih =>
      refine ((ring_connected hn).dist_triangle (v := nodeAt n hn (x + d))).trans
        (Nat.add_le_add ih (SimpleGraph.dist_eq_one_iff_adj.2 (Or.inl ?_)).le)
      rw [succR_nodeAt]
      congr 1
      push_cast
      ring
  · obtain ⟨w, hw⟩ := (ring_connected hn).exists_walk_length_eq_dist (nodeAt n hn x)
      (nodeAt n hn (x + d))
    rw [← hw]
    obtain ⟨z, h1, h2, h3⟩ := walk_shift hn w
    by_contra hlt
    have h4 := dvd_nodeAt hn x
    have h5 := dvd_nodeAt hn (x + d)
    have h6 : (n : ℤ) ∣ (d : ℤ) - z := by
      have := (h3.add h5).sub h4
      convert this using 1
      ring
    have := Int.le_of_dvd (by omega) h6
    omega

theorem startDistance_ringInst {n : ℕ} (hn : 3 ≤ n) (lab : Fin n ↪ ℕ) (x : ℤ) {d : ℕ}
    (hd : 2 * d ≤ n) : startDistance (ringInst n hn lab x (x + d)) = d := by
  have key := dist_nodeAt hn x hd
  apply le_antisymm
  · refine Finset.sup_le fun ij _ => ?_
    obtain ⟨i, j⟩ := ij
    change (ringGraph n hn).dist (nodeAt n hn (if i.val = 0 then x else x + d))
      (nodeAt n hn (if j.val = 0 then x else x + d)) ≤ d
    split_ifs
    · simp
    · exact key.le
    · rw [SimpleGraph.dist_comm]; exact key.le
    · simp
  · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
    exact key.ge

/-- **Equal behaviour, no meeting** ([Miller2025Fast] Proposition 4.6, p. 25, on the ring): two
agents whose displacements in round `t` are equal are not on one node, if `0 < d < n`. -/
theorem no_meeting (a : NLAlgo) {n : ℕ} (hn : 3 ≤ n) (lab : Fin n ↪ ℕ) (x : ℤ) {d : ℕ}
    (hd : 1 ≤ d) (hdn : d < n) (t : ℕ)
    (he : (lineRun a (fun j => lab (nodeAt n hn (x + j))) t).1 =
      (lineRun a (fun j => lab (nodeAt n hn (x + d + j))) t).1) :
    ¬ ∀ i j, nlPos a (ringInst n hn lab x (x + d)) (fun _ => 0) t i =
      nlPos a (ringInst n hn lab x (x + d)) (fun _ => 0) t j := by
  intro h
  have h01 := h (0 : Fin 2) (1 : Fin 2)
  change (nlRun a (ringInst n hn lab x (x + d)) (nodeAt n hn x) t).1 =
    (nlRun a (ringInst n hn lab x (x + d)) (nodeAt n hn (x + d)) t).1 at h01
  rw [nlRun_ring, nlRun_ring, ← he] at h01
  simp only at h01
  have h4 := dvd_nodeAt hn (x + (lineRun a (fun j => lab (nodeAt n hn (x + j))) t).1)
  have h5 := dvd_nodeAt hn (x + d + (lineRun a (fun j => lab (nodeAt n hn (x + j))) t).1)
  rw [← h01] at h5
  have h6 : (n : ℤ) ∣ (d : ℤ) := by
    have := h5.sub h4
    convert this using 1
    ring
  have := Int.le_of_dvd (by omega) h6
  omega

/-! ## 3. Blocks of `d` nodes, and the behaviour as a colour -/

/-- The label of the node `i` when block `m` (the nodes `d m, …, d m + d - 1`) has the key `g m`. -/
def blockLab (d : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℕ := d * g (i / d) + i % d

theorem blockLab_injective {d : ℕ} (hd : 1 ≤ d) {g : ℕ → ℕ} (hg : Function.Injective g) :
    Function.Injective (blockLab d g) := by
  intro i j h
  unfold blockLab at h
  have hi := Nat.mod_lt i hd
  have hj := Nat.mod_lt j hd
  have h1 := congrArg (· / d) h
  have h2 := congrArg (· % d) h
  simp only [Nat.mul_add_div hd, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, add_zero] at h1
  simp only [Nat.mul_add_mod, Nat.mod_mod] at h2
  rw [← Nat.div_add_mod i d, ← Nat.div_add_mod j d, hg h1, h2]

/-- The keys of a window of `2r + 1` blocks, continued by `0`. -/
def padKeys {r : ℕ} (w : Fin (2 * r + 1) → ℕ) (i : ℕ) : ℕ :=
  if h : i < 2 * r + 1 then w ⟨i, h⟩ else 0

/-- The labels seen from the first node of the middle block of a window. -/
def windowLab (d : ℕ) {r : ℕ} (w : Fin (2 * r + 1) → ℕ) (j : ℤ) : ℕ :=
  blockLab d (padKeys w) (((d * r : ℕ) : ℤ) + j).toNat

/-- **The behaviour as a colour** ([Miller2025Fast] Lemma 4.7, p. 26, with blocks of `d` nodes):
the displacements in the rounds `0, …, d r` of the agent that starts on the first node of the middle
block of the window, shifted by `d r`. -/
def behaviour (a : NLAlgo) (d r : ℕ) (w : Fin (2 * r + 1) → ℕ) :
    Fin (d * r + 1) → Fin (2 * (d * r) + 1) := fun t =>
  ⟨((lineRun a (windowLab d w) t).1 + ((d * r : ℕ) : ℤ)).toNat, by
    have h := lineRun_near a (windowLab d w) t
    have ht := t.isLt
    generalize d * r = A at *
    omega⟩

theorem displacement_eq (a : NLAlgo) {d r : ℕ} {w w' : Fin (2 * r + 1) → ℕ}
    (h : behaviour a d r w = behaviour a d r w') {t : ℕ} (ht : t ≤ d * r) :
    (lineRun a (windowLab d w) t).1 = (lineRun a (windowLab d w') t).1 := by
  have h0 := congrArg Fin.val (congrFun h ⟨t, by omega⟩)
  have h1 := lineRun_near a (windowLab d w) t
  have h2 := lineRun_near a (windowLab d w') t
  simp only [behaviour] at h0
  clear h
  generalize d * r = A at *
  omega

/-- Agents that start on the first nodes of the blocks `r` and `r + 1` do not meet by round `d r`
if the windows around these blocks give the same behaviour. -/
theorem not_met_of_behaviour_eq (a : NLAlgo) {d r n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n)
    (hrn : d * (2 * r + 2) ≤ n) (s : Fin (2 * r + 2) → ℕ) (g : ℕ → ℕ)
    (hg : ∀ i : Fin (2 * r + 2), g i = s i) (lab : Fin n ↪ ℕ)
    (hlab : ∀ v, lab v = blockLab d g v.val)
    (hb : behaviour a d r (fun i => s i.castSucc) = behaviour a d r (fun i => s i.succ))
    {t : ℕ} (ht : t ≤ d * r) :
    ¬ ∀ i j, nlPos a (ringInst n hn lab ((d * r : ℕ) : ℤ) (((d * r : ℕ) : ℤ) + d))
        (fun _ => 0) t i =
      nlPos a (ringInst n hn lab ((d * r : ℕ) : ℤ) (((d * r : ℕ) : ℤ) + d)) (fun _ => 0) t j := by
  have hexp : d * (2 * r + 2) = 2 * (d * r) + 2 * d := by ring
  have hdiv : ∀ i : ℕ, i ≤ 2 * (d * r) → i / d < 2 * r + 1 := by
    intro i hi
    rw [Nat.div_lt_iff_lt_mul hd]
    have : (2 * r + 1) * d = 2 * (d * r) + d := by ring
    omega
  refine no_meeting a hn lab _ hd (by omega) t ?_
  have e1 := lineRun_congr a (T := d * r) (l := windowLab d fun i => s i.castSucc)
    (l' := fun j => lab (nodeAt n hn (((d * r : ℕ) : ℤ) + j))) (by
      intro j h1 h2
      rw [hlab, nodeAt_val hn (by omega) (by omega)]
      have hi := hdiv (((d * r : ℕ) : ℤ) + j).toNat (by omega)
      unfold windowLab blockLab padKeys
      rw [dite_eq_left hi]
      change d * s (Fin.castSucc ⟨_, hi⟩) + _ = _
      rw [← hg]
      rfl) t ht
  have e2 := lineRun_congr a (T := d * r) (l := windowLab d fun i => s i.succ)
    (l' := fun j => lab (nodeAt n hn (((d * r : ℕ) : ℤ) + d + j))) (by
      intro j h1 h2
      rw [hlab, nodeAt_val hn (by omega) (by omega)]
      have hi := hdiv (((d * r : ℕ) : ℤ) + j).toNat (by omega)
      rw [show (((d * r : ℕ) : ℤ) + d + j).toNat = (((d * r : ℕ) : ℤ) + j).toNat + d by omega]
      unfold windowLab blockLab padKeys
      rw [dite_eq_left hi, Nat.add_div_right _ hd, Nat.add_mod_right]
      change d * s (Fin.succ ⟨_, hi⟩) + _ = _
      rw [← hg]
      rfl) t ht
  rw [← e1, ← e2]
  exact displacement_eq a hb ht

/-! ## 4. Towers -/

theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ fun k => by rw [tower_succ]; exact Nat.lt_two_pow_self

theorem add_two_le_tower {k : ℕ} (hk : 2 ≤ k) : k + 2 ≤ tower k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact add_four_le_tower m

theorem mul_self_le_two_pow {x : ℕ} (hx : 4 ≤ x) : x * x ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih => rw [pow_succ]; nlinarith

/-- `log*` of the tower of height `k` is at least `k`. -/
theorem le_logStar_tower (k : ℕ) : k ≤ logStar (tower k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h : 1 < tower (k + 1) := by
      have := tower_strictMono (Nat.succ_pos k)
      simpa [tower] using this
    rw [logStar_of_one_lt h, tower_succ, Nat.log_pow (by norm_num)]
    omega

/-- The number of behaviours is below the tower of height `r + 3`, for `r ≥ d`. -/
theorem behaviours_le_tower {d r : ℕ} (hr : 2 ≤ r) (hdr : d ≤ r) :
    (2 * (d * r) + 1) ^ (d * r + 1) ≤ tower (r + 3) := by
  have hx := add_two_le_tower hr
  have hA : d * r + 1 ≤ tower (r + 1) := by
    rw [tower_succ]
    refine le_trans ?_ (mul_self_le_two_pow (x := tower r) (by omega))
    nlinarith [Nat.mul_le_mul hdr (le_refl r)]
  have hy : 4 ≤ tower (r + 1) := by
    have := add_two_le_tower (show 2 ≤ r + 1 by omega); omega
  have h2 : 2 * (d * r) + 1 ≤ 2 ^ tower (r + 1) := by
    refine le_trans ?_ (mul_self_le_two_pow hy)
    nlinarith
  calc (2 * (d * r) + 1) ^ (d * r + 1) ≤ (2 ^ tower (r + 1)) ^ (d * r + 1) :=
        Nat.pow_le_pow_left h2 _
    _ ≤ (2 ^ tower (r + 1)) ^ tower (r + 1) := Nat.pow_le_pow_right (by positivity) hA
    _ = 2 ^ (tower (r + 1) * tower (r + 1)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (2 ^ tower (r + 1)) := Nat.pow_le_pow_right (by norm_num) (mul_self_le_two_pow hy)
    _ = tower (r + 3) := by rw [← tower_succ, ← tower_succ]

/-! ## 5. The lower bound -/

/-- **Two windows with the same behaviour.** Among the keys in `[tower N, tower (4 r))` there is an
increasing sequence of `2r + 2` keys whose two windows give the same behaviour. -/
theorem exists_equal_behaviour (a : NLAlgo) {d r N : ℕ} (hr : 5 ≤ r) (hdr : d ≤ r) (hN : N ≤ r) :
    ∃ s : Fin (2 * r + 2) → ℕ, StrictMono s ∧ (∀ i, tower N ≤ s i ∧ s i < tower (4 * r)) ∧
      behaviour a d r (fun i => s i.castSucc) = behaviour a d r (fun i => s i.succ) := by
  by_contra hcon
  push Not at hcon
  have h := card_le_of_increasing (Finset.Ico (tower N) (tower (4 * r))) (2 * r)
    (Fin (d * r + 1) → Fin (2 * (d * r) + 1)) (behaviour a d r)
    (fun s hs hI => hcon s hs fun i => Finset.mem_Ico.1 (hI i))
  rw [Nat.card_Ico, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  have hE : StrictMono (fun m : ℕ => 2 ^ m) := fun a b h => Nat.pow_lt_pow_right (by norm_num) h
  have h2 : tower (4 * r) - tower N ≤ tower (2 * r + (r + 3)) := by
    refine h.trans ((hE.monotone.iterate (2 * r) (behaviours_le_tower (by omega) hdr)).trans ?_)
    simp only [tower, Function.iterate_add_apply]
    exact le_rfl
  obtain ⟨m, hm⟩ : ∃ m, 4 * r = m + 1 := ⟨4 * r - 1, by omega⟩
  have h3 : tower N < tower m := tower_strictMono (by omega)
  have h4 : tower (2 * r + (r + 3)) ≤ tower m := tower_strictMono.monotone (by omega)
  have h5 := add_two_le_tower (show 2 ≤ m by omega)
  have h6 := mul_self_le_two_pow (x := tower m) (by omega)
  rw [hm, tower_succ] at h2
  have h7 : 2 * tower m ≤ tower m * tower m := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The lower bound, for every algorithm.** For every distance `d ≥ 1`, algorithm `a` and `N`
there is a ring at distance `d` with `N ≤ log* σ_max` and `n ≥ d log* σ_max` on which every meeting
round `t` under simultaneous start satisfies `d log* σ_max ≤ 4 t`. -/
theorem exists_slow_ring {d : ℕ} (hd : 1 ≤ d) (a : NLAlgo) (N : ℕ) :
    ∃ w : NLWorld, startDistance w.1 = d ∧ N ≤ logStar (sigmaMax w.1) ∧
      d * logStar (sigmaMax w.1) ≤ w.1.n ∧
      ∀ t : ℕ, (∀ i j, nlPos a w.1 (fun _ => 0) t i = nlPos a w.1 (fun _ => 0) t j) →
        d * logStar (sigmaMax w.1) ≤ 4 * t := by
  obtain ⟨r, hr5, hdr, hNr⟩ : ∃ r, 5 ≤ r ∧ d ≤ r ∧ N ≤ r := ⟨N + d + 5, by omega, by omega, by omega⟩
  obtain ⟨s, hs, hsI, hb⟩ := exists_equal_behaviour a hr5 hdr hNr
  let g : ℕ → ℕ := fun i => if h : i < 2 * r + 2 then s ⟨i, h⟩ else tower (4 * r) + i
  have hgs : ∀ i : Fin (2 * r + 2), g i = s i := fun i => dite_eq_left i.isLt
  have hg : Function.Injective g := by
    intro i j h
    simp only [g] at h
    split_ifs at h with hi hj hj
    · exact congrArg Fin.val (hs.injective h)
    · have := (hsI ⟨i, hi⟩).2; omega
    · have := (hsI ⟨j, hj⟩).2; omega
    · omega
  have hsize : 6 * r + 2 ≤ d * (6 * r + 2) := Nat.le_mul_of_pos_left _ hd
  have hn : 3 ≤ d * (6 * r + 2) := by omega
  let lab : Fin (d * (6 * r + 2)) ↪ ℕ :=
    ⟨fun v => blockLab d g v.val, fun u v h => Fin.ext (blockLab_injective hd hg h)⟩
  have hexp : d * (6 * r + 2) = 6 * (d * r) + 2 * d := by ring
  have hdr1 : d ≤ d * r := Nat.le_mul_of_pos_right _ (by omega)
  let w := ringInst (d * (6 * r + 2)) hn lab ((d * r : ℕ) : ℤ) (((d * r : ℕ) : ℤ) + d)
  -- the labels of the start nodes
  have hl0 : lab (nodeAt _ hn ((d * r : ℕ) : ℤ)) = d * g r := by
    change blockLab d g (nodeAt _ hn ((d * r : ℕ) : ℤ)).val = _
    rw [nodeAt_val hn (by omega) (by omega), Int.toNat_natCast]
    simp [blockLab, Nat.mul_div_cancel_left _ hd]
  have hl1 : lab (nodeAt _ hn (((d * r : ℕ) : ℤ) + d)) = d * g (r + 1) := by
    change blockLab d g (nodeAt _ hn (((d * r : ℕ) : ℤ) + d)).val = _
    rw [nodeAt_val hn (by omega) (by omega),
      show (((d * r : ℕ) : ℤ) + d).toNat = d * (r + 1) by rw [mul_add, mul_one]; omega]
    simp [blockLab, Nat.mul_div_cancel_left _ hd]
  have hg0 := hsI ⟨r, by omega⟩
  have hg1 := hsI ⟨r + 1, by omega⟩
  rw [← hgs] at hg0 hg1
  simp only at hg0 hg1
  have hlow : tower N ≤ sigmaMax w := by
    refine le_trans ?_ (nodeLabel_start_le_sigmaMax w (1 : Fin 2))
    change _ ≤ lab (nodeAt _ hn (((d * r : ℕ) : ℤ) + d))
    rw [hl1]
    exact hg1.1.trans (Nat.le_mul_of_pos_left _ hd)
  have hhigh : sigmaMax w ≤ d * tower (4 * r) := by
    refine Finset.sup_le fun i _ => ?_
    change lab (nodeAt _ hn (if i.val = 0 then ((d * r : ℕ) : ℤ) else ((d * r : ℕ) : ℤ) + d)) ≤ _
    split_ifs
    · rw [hl0]; exact Nat.mul_le_mul_left _ hg0.2.le
    · rw [hl1]; exact Nat.mul_le_mul_left _ hg1.2.le
  have hstar : logStar (sigmaMax w) ≤ 4 * r := by
    refine logStar_le_of_lt_tower _ _ (hhigh.trans_lt ?_)
    have h1 := add_two_le_tower (show 2 ≤ 4 * r by omega)
    rw [tower_succ]
    exact (Nat.mul_lt_mul_of_pos_right (show d < tower (4 * r) by omega) (by omega)).trans_le
      (mul_self_le_two_pow (by omega))
  have hdstar : d * logStar (sigmaMax w) ≤ 4 * (d * r) :=
    (Nat.mul_le_mul_left d hstar).trans (by rw [Nat.mul_left_comm])
  refine ⟨⟨w, ringInst_ok _ _ _ _ _⟩, startDistance_ringInst hn lab _ (by omega),
    (le_logStar_tower N).trans (logStar_mono hlow), ?_, ?_⟩
  · change d * logStar (sigmaMax w) ≤ d * (6 * r + 2)
    omega
  · intro t ht
    change d * logStar (sigmaMax w) ≤ 4 * t
    by_contra hlt
    refine not_met_of_behaviour_eq a hd hn ?_ s g hgs lab (fun _ => rfl) hb
      (show t ≤ d * r by omega) ht
    exact Nat.mul_le_mul_left d (by omega)

/-- **[Miller2025Fast] Lemma 4.9 (p. 28) and Theorem 4.10 (p. 29) on rings**, with the constant
`c = 4`. -/
theorem millerLowerSimultaneous_holds : millerLowerSimultaneous :=
  ⟨4, by norm_num, fun _ hd a _ N => exists_slow_ring hd a N⟩

/-- The lower bound for the algorithms that meet under every delay. -/
theorem millerLower_holds : millerLower :=
  millerLower_of_simultaneous millerLowerSimultaneous_holds

end MobilityMatters.Survey.Rendezvous.NodeLabels.MillerLower
