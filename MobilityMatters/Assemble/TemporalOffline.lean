module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Specs.Graphs

@[expose] public section

namespace MobilityMatters.Assemble.TemporalOffline

open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Specs

/-- An instance: an always-connected (1-interval connected) undirected temporal graph on the
nodes `Fin n`, with one snapshot per time step, and the start node of the agent. -/
structure World where
  n : ℕ
  G : TemporalGraph (Fin n)
  conn : OneIntervalConnected G
  start : Fin n

/-- An offline algorithm: a walk chosen from the whole instance (the schedule is known). -/
def Algorithm : Type := (w : World) → ℕ → Fin w.n

/-- The walk as the position sequence of a team of one agent. -/
def track (w : World) (p : ℕ → Fin w.n) : ℕ → Fin 1 → Fin w.n := fun t _ => p t

/-- The goal: start at the start node, cross only edges present in the step, visit every node. -/
def Explores (alg : Algorithm) (w : World) : Prop :=
  alg w 0 = w.start ∧ ExploresDynamic w.G (track w (alg w))

/-- The arrival time: the first `T` by which every node has been visited (junk `0` if never). -/
noncomputable def arrivalTime (alg : Algorithm) (w : World) : ℕ := by
  classical
  exact if h : ∃ T, TeamExploresBy (track w (alg w)) T then Nat.find h else 0

theorem arrivalTime_le {alg : Algorithm} {w : World} {T : ℕ}
    (h : TeamExploresBy (track w (alg w)) T) : arrivalTime alg w ≤ T := by
  classical
  unfold arrivalTime
  split
  · exact Nat.find_min' _ h
  · rename_i hne
    exact absurd ⟨T, h⟩ hne

/-- The underlying graph: the union of all snapshots. -/
def underlying (w : World) : SimpleGraph (Fin w.n) := ⨆ t, w.G t

noncomputable def maxDegree (w : World) : ℕ := by
  classical exact Finset.univ.sup fun v => (underlying w).degree v

noncomputable def edgeCount (w : World) : ℕ := by
  classical exact (underlying w).edgeFinset.card

noncomputable def assemble (assumptions : Assumptions) : Model where
  assumptions := assumptions
  World := World
  Algo := Algorithm
  goal := Explores
  Solves := Explores
  team := fun _ => 1
  size := World.n
  edges := edgeCount
  degree := maxDegree
  agents := fun _ => 1
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := arrivalTime
  timeBounded := fun alg w => ∃ T, TeamExploresBy (track w (alg w)) T

/-! ## Reachability within `n - 1` steps -/

/-- A valid segment of `s` steps from `u`, the step `i` taken in the snapshot `t + i`. -/
def Seg (w : World) (t : ℕ) (u : Fin w.n) (s : ℕ) (p : ℕ → Fin w.n) : Prop :=
  p 0 = u ∧ ∀ i < s, p (i + 1) = p i ∨ (w.G (t + i)).Adj (p i) (p (i + 1))

/-- The nodes where a valid segment of `s` steps from `u` can be. -/
noncomputable def reachSet (w : World) (t : ℕ) (u : Fin w.n) (s : ℕ) : Finset (Fin w.n) := by
  classical exact Finset.univ.filter fun v => ∃ p, Seg w t u s p ∧ p s = v

theorem mem_reachSet {w : World} {t : ℕ} {u : Fin w.n} {s : ℕ} {v : Fin w.n} :
    v ∈ reachSet w t u s ↔ ∃ p, Seg w t u s p ∧ p s = v := by
  classical
  unfold reachSet
  simp

theorem reachSet_extend {w : World} {t : ℕ} {u : Fin w.n} {s : ℕ} {v x : Fin w.n}
    (hv : v ∈ reachSet w t u s) (hx : x = v ∨ (w.G (t + s)).Adj v x) :
    x ∈ reachSet w t u (s + 1) := by
  obtain ⟨p, ⟨hp0, hp⟩, hps⟩ := mem_reachSet.mp hv
  refine mem_reachSet.mpr ⟨fun i => if i ≤ s then p i else x, ⟨?_, ?_⟩, ?_⟩
  · simp [hp0]
  · intro i hi
    by_cases his : i < s
    · have h1 : i + 1 ≤ s := his
      have h2 : i ≤ s := le_of_lt his
      simp only [h1, h2, ite_true]
      exact hp i his
    · have hi' : i = s := by omega
      subst hi'
      simp only [le_refl, ite_true, show ¬ (i + 1 ≤ i) by omega, ite_false, hps]
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr hx
  · simp

theorem reachSet_mono {w : World} {t : ℕ} {u : Fin w.n} {s : ℕ} :
    reachSet w t u s ⊆ reachSet w t u (s + 1) :=
  fun _ hv => reachSet_extend hv (Or.inl rfl)

theorem card_reachSet (w : World) (t : ℕ) (u : Fin w.n) :
    ∀ s, min (s + 1) w.n ≤ (reachSet w t u s).card := by
  classical
  intro s
  induction s with
  | zero =>
    have hu : u ∈ reachSet w t u 0 :=
      mem_reachSet.mpr ⟨fun _ => u, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, rfl⟩
    have := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  | succ s ih =>
    by_cases hall : reachSet w t u s = Finset.univ
    · have hsub := @reachSet_mono w t u s
      rw [hall] at hsub
      have heq : reachSet w t u (s + 1) = Finset.univ := Finset.univ_subset_iff.mp hsub
      rw [heq, Finset.card_univ, Fintype.card_fin]
      omega
    · obtain ⟨b, hb⟩ : ∃ b, b ∉ reachSet w t u s := by
        by_contra hcon
        push Not at hcon
        exact hall (Finset.eq_univ_iff_forall.mpr hcon)
      have hu : u ∈ reachSet w t u s := by
        have hu0 : u ∈ reachSet w t u 0 :=
          mem_reachSet.mpr ⟨fun _ => u, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, rfl⟩
        have key : ∀ j, u ∈ reachSet w t u j := by
          intro j
          induction j with
          | zero => exact hu0
          | succ j ihj => exact reachSet_mono ihj
        exact key s
      obtain ⟨q⟩ := (w.conn (t + s)).preconnected u b
      obtain ⟨d, -, hd1, hd2⟩ :=
        q.exists_boundary_dart (↑(reachSet w t u s) : Set (Fin w.n)) (by simpa using hu)
          (by simpa using hb)
      have hd1' : d.fst ∈ reachSet w t u s := by simpa using hd1
      have hd2' : d.snd ∉ reachSet w t u s := by simpa using hd2
      have hnew : d.snd ∈ reachSet w t u (s + 1) := reachSet_extend hd1' (Or.inr d.adj)
      have hss : insert d.snd (reachSet w t u s) ⊆ reachSet w t u (s + 1) :=
        Finset.insert_subset hnew reachSet_mono
      have h1 := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem hd2'] at h1
      omega

/-- **Reachability** (the argument behind [Erlebach2021Temporal] p. 2, after Michail and
Spirakis): in an always-connected temporal graph on `n` nodes, from any node at any time, every
node can be reached in exactly `n - 1` steps (waiting allowed). -/
theorem reach (w : World) (t : ℕ) (u v : Fin w.n) :
    ∃ p, Seg w t u (w.n - 1) p ∧ p (w.n - 1) = v := by
  classical
  have hn : 1 ≤ w.n := Nat.pos_of_ne_zero (fun h => by have := u.2; omega)
  have hc := card_reachSet w t u (w.n - 1)
  have hle : (reachSet w t u (w.n - 1)).card ≤ w.n := by
    simpa using Finset.card_le_univ (reachSet w t u (w.n - 1))
  have heq : reachSet w t u (w.n - 1) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    omega
  have hv : v ∈ reachSet w t u (w.n - 1) := by rw [heq]; exact Finset.mem_univ v
  exact mem_reachSet.mp hv

/-- The chosen segment from `u` at time `t` to `v`, of `n - 1` steps. -/
noncomputable def seg (w : World) (t : ℕ) (u v : Fin w.n) : ℕ → Fin w.n :=
  Classical.choose (reach w t u v)

theorem seg_spec (w : World) (t : ℕ) (u v : Fin w.n) :
    Seg w t u (w.n - 1) (seg w t u v) ∧ seg w t u v (w.n - 1) = v :=
  Classical.choose_spec (reach w t u v)

/-! ## The solver: visit the nodes `0, 1, 2, …` in turn, `n - 1` steps each -/

/-- The `k`-th target, `k mod n`. -/
def target (w : World) (h : 2 ≤ w.n) (k : ℕ) : Fin w.n := ⟨k % w.n, Nat.mod_lt _ (by omega)⟩

/-- The node the block `k` starts from. -/
def source (w : World) (h : 2 ≤ w.n) (k : ℕ) : Fin w.n :=
  if k = 0 then w.start else target w h (k - 1)

/-- The block `k` of the walk: from `source k` at time `k (n - 1)` to `target k`. -/
noncomputable def block (w : World) (h : 2 ≤ w.n) (k : ℕ) : ℕ → Fin w.n :=
  seg w (k * (w.n - 1)) (source w h k) (target w h k)

/-- The glued walk (for `n ≥ 2`). -/
noncomputable def glued (w : World) (h : 2 ≤ w.n) (t : ℕ) : Fin w.n :=
  block w h (t / (w.n - 1)) (t % (w.n - 1))

/-- **The solver**: the glued walk if `n ≥ 2`; with one node, stay. -/
noncomputable def solver : Algorithm := fun w =>
  if h : 2 ≤ w.n then glued w h else fun _ => w.start

theorem div_mod_of {m k r : ℕ} (hm : 0 < m) (hr : r < m) :
    (r + k * m) / m = k ∧ (r + k * m) % m = r := by
  constructor
  · rw [Nat.add_mul_div_right r k hm, Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem glued_at (w : World) (h : 2 ≤ w.n) (k r : ℕ) (hr : r < w.n - 1) :
    glued w h (r + k * (w.n - 1)) = block w h k r := by
  have hm : 0 < w.n - 1 := by omega
  obtain ⟨h1, h2⟩ := div_mod_of (k := k) hm hr
  unfold glued
  rw [h1, h2]

theorem block_zero (w : World) (h : 2 ≤ w.n) (k : ℕ) : block w h k 0 = source w h k :=
  (seg_spec w _ _ _).1.1

theorem block_end (w : World) (h : 2 ≤ w.n) (k : ℕ) :
    block w h k (w.n - 1) = target w h k :=
  (seg_spec w _ _ _).2

theorem glued_moves (w : World) (h : 2 ≤ w.n) (t : ℕ) :
    glued w h (t + 1) = glued w h t ∨ (w.G t).Adj (glued w h t) (glued w h (t + 1)) := by
  have hm : 0 < w.n - 1 := by omega
  set m := w.n - 1 with hmdef
  set k := t / m
  set r := t % m
  have hr : r < m := Nat.mod_lt _ hm
  have ht : t = r + k * m := by
    have := Nat.div_add_mod t m
    simp only [k, r]; rw [Nat.mul_comm]; omega
  have hstep := (seg_spec w (k * m) (source w h k) (target w h k)).1.2 r hr
  have hgt : glued w h t = block w h k r := by rw [ht]; exact glued_at w h k r hr
  have htime : k * m + r = t := by omega
  rw [htime] at hstep
  by_cases hr1 : r + 1 < m
  · have h1 : glued w h (t + 1) = block w h k (r + 1) := by
      rw [show t + 1 = (r + 1) + k * m by omega]; exact glued_at w h k (r + 1) hr1
    rw [hgt, h1]
    exact hstep
  · have hrm : r + 1 = m := by omega
    have h1 : glued w h (t + 1) = block w h (k + 1) 0 := by
      rw [show t + 1 = 0 + (k + 1) * m by rw [Nat.add_mul]; omega]
      exact glued_at w h (k + 1) 0 hm
    have h2 : block w h (k + 1) 0 = block w h k (r + 1) := by
      rw [block_zero, hrm, block_end]
      simp [source]
    rw [hgt, h1, h2]
    exact hstep

theorem glued_visits (w : World) (h : 2 ≤ w.n) (v : Fin w.n) :
    glued w h ((v.val + 1) * (w.n - 1)) = v := by
  have hm : 0 < w.n - 1 := by omega
  have h1 := glued_at w h (v.val + 1) 0 hm
  rw [zero_add] at h1
  rw [h1, block_zero]
  simp only [source, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  ext
  simp [target, Nat.mod_eq_of_lt v.2]

theorem solver_explores_by (w : World) :
    solver w 0 = w.start ∧ MovesAlongEdges w.G (track w (solver w)) ∧
      TeamExploresBy (track w (solver w)) (w.n * (w.n - 1)) := by
  by_cases h : 2 ≤ w.n
  · have hs : solver w = glued w h := by simp [solver, h]
    rw [hs]
    refine ⟨?_, fun t _ => glued_moves w h t, fun v => ⟨(v.val + 1) * (w.n - 1), ?_, 0, ?_⟩⟩
    · have := glued_at w h 0 0 (by omega)
      simp only [zero_add, zero_mul] at this
      rw [this, block_zero]
      simp [source]
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact glued_visits w h v
  · have hs : solver w = fun _ => w.start := by simp [solver, h]
    rw [hs]
    refine ⟨rfl, fun t _ => Or.inl rfl, fun v => ⟨0, Nat.zero_le _, 0, ?_⟩⟩
    have : w.n = 1 := by have := v.2; omega
    apply Fin.ext
    have h1 := v.2; have h2 := w.start.2
    show w.start.val = v.val
    omega

/-- **The solver explores every instance.** -/
theorem solver_explores (w : World) : Explores solver w :=
  ⟨(solver_explores_by w).1, (solver_explores_by w).2.1, _, (solver_explores_by w).2.2⟩

/-- **Arrival time at most `n (n - 1) ≤ n²`** ([Erlebach2021Temporal] p. 2: "every temporal graph
with n vertices can be explored with an arrival time of at most n^2", after Michail and
Spirakis). -/
theorem solver_time_le (w : World) : arrivalTime solver w ≤ w.n * (w.n - 1) :=
  arrivalTime_le (solver_explores_by w).2.2

theorem solver_time_le_sq (w : World) : arrivalTime solver w ≤ w.n ^ 2 :=
  (solver_time_le w).trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-! ## Sanity: an admitted world, a solver and a failing algorithm -/

/-- Two nodes joined by an edge in every snapshot, the agent at node `0`. -/
def pair : World where
  n := 2
  G := fun _ => ⊤
  conn := fun _ => SimpleGraph.connected_top
  start := 0

/-- The walk that never moves. -/
def stay : Algorithm := fun w _ => w.start

theorem stay_fails : ¬ Explores stay pair := by
  rintro ⟨-, -, T, hT⟩
  obtain ⟨t, -, a, ha⟩ := hT (⟨1, by decide⟩ : Fin 2)
  have h0 : (pair.start : Fin 2) = ⟨1, by decide⟩ := ha
  exact absurd h0 (by decide)

theorem assemble_solver (assumptions : Assumptions) :
    ∀ w, (assemble assumptions).Solves solver w := solver_explores

theorem assemble_separates (assumptions : Assumptions) :
    (assemble assumptions).Solves solver pair ∧ ¬ (assemble assumptions).Solves stay pair :=
  ⟨solver_explores pair, stay_fails⟩

end MobilityMatters.Assemble.TemporalOffline
