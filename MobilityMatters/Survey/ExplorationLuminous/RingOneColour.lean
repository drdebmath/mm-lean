module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedRing

@[expose] public section

/-!
# Two robots with one colour cannot explore a ring perpetually (FSYNC), over the generated model

The survey's lower bound of [Ooshita2022Ring] on the colours of the variant "Rings, FSYNC,
perpetual, `φ = 1`": **with two robots, one colour does not suffice**.  The row
`obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_1` was proved only vacuously before
(`lb_colours_ring_fsync_perpetual_vacuous`, in a model whose algorithms never meet the goal);
here it is proved over the generated model `model_ring_fsync_perpetual` (the paper's model on
every ring `C_n`, `n ≥ 3`; `Assemble/LuminousRing.lean`), in which Algorithm 1 (two robots,
two colours) meets the goal on every ring (`ringOneColour_met`).

The argument is the paper's (Lemmas 5 and 6), completed by the case of a tower.  Two robots
that start with the **same colour** on a ring of `n ≥ 6` nodes are defeated by an FSYNC
scheduler, for every well-defined algorithm (any set of colours):

* disconnected robots (distance at least two): Lemma 5 confines each robot to a territory of
  two nodes (`lemma5`);
* adjacent robots of the same colour: Lemma 6 (`lemma6`);
* a tower of two robots of the same colour (`tower_misses`, new here): the two robots have the
  same view, which is symmetric, so they take the same action, `⊥` or `← ∨ →`, and keep equal
  colours.  The scheduler sends robot `0` to `+1` and robot `1` to `-1`.  While the action is
  `⊥` (or no rule is enabled) the tower stays where it is; when it is `← ∨ →`, the robots land
  on `u + 1` and `u - 1`, at distance two, and Lemma 5 (`gap2`) keeps them in
  `[u - 2, u + 2]` forever.

With one colour (or none) the two robots always have the same colour, so the start the
algorithm designates is defeated on every ring of six nodes or more.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RingOneColour

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.PaperRing
open MobilityMatters.Survey.ExplorationLuminous.GeneratedRing

universe u

/-! ## The tower -/

section Tower

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {A : Algo Col}

/-- **The step of a tower.** Two robots on the same node `u` with the same colour, under an
algorithm that respects the convention on symmetric views, with the scheduler sending robot
`0` to `+1` and robot `1` to `-1`: they stay together on `u` with equal colours, or they move
to `u + 1` and `u - 1`. -/
lemma tower_step (h1 : (1 : G) ≠ 0) (hA : RespectsSymmetry A) {c : Config G Col 2} {u : G}
    (h0 : (c 0).1 = u) (h1' : (c 1).1 = u) (hc : (c 0).2 = (c 1).2) :
    ((newPos A c 0 1).1 = u ∧ (newPos A c 1 (-1)).1 = u ∧
        (newPos A c 0 1).2 = (newPos A c 1 (-1)).2) ∨
      ((newPos A c 0 1).1 = u + 1 ∧ (newPos A c 1 (-1)).1 = u - 1) := by
  have hcc : c 1 = c 0 := Prod.ext (h1'.trans h0.symm) hc.symm
  rw [newPos_congr (A := A) hcc]
  have hl : occ c (u + 1) = 0 := occ_eq_zero fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, h0]; exact ne_add_one h1 u
    · simp only [Fin.mk_one, h1']; exact ne_add_one h1 u
  have hr : occ c (u - 1) = 0 := occ_eq_zero fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, h0]; exact ne_sub_one h1 u
    · simp only [Fin.mk_one, h1']; exact ne_sub_one h1 u
  have hsym : ∀ o, (view c 0 o).left = (view c 0 o).right := by
    intro o; cases o <;> simp only [view, leftNode, rightNode, h0, hl, hr]
  unfold newPos
  cases hact : act A c 0 with
  | none => exact Or.inl ⟨h0, h0, rfl⟩
  | some p =>
    obtain ⟨⟨col, mv⟩, o⟩ := p
    rcases hA _ (hsym o) col mv (act_spec hact) with rfl | rfl
    · exact Or.inl ⟨h0, h0, rfl⟩
    · right
      simp only [target, h0, ite_true]
      exact ⟨trivial, by norm_num⟩

variable {n : ℕ}

/-- The directions of the tower scheduler: robot `0` to `+1`, robot `1` to `-1`. -/
def towerDir : Fin 2 → ℤ := fun i => if i = 0 then 1 else -1

lemma towerDir_range (i : Fin 2) : towerDir i = 1 ∨ towerDir i = -1 := by
  unfold towerDir; split_ifs <;> simp

/-- The FSYNC policy of the tower scheduler. -/
def towerPol (_c : Config (ZMod n) Col 2) : (Fin 2 → Bool) × (Fin 2 → ℤ) :=
  (fun _ => true, towerDir)

/-- **A tower of two robots of the same colour** on a ring of `n ≥ 6` nodes: some FSYNC
execution of any algorithm that respects the convention on symmetric views never visits some
node. -/
theorem tower_misses (hn : 6 ≤ n) (hA : RespectsSymmetry A) (c₀ : Config (ZMod n) Col 2)
    (u : ZMod n) (h0 : (c₀ 0).1 = u) (h1 : (c₀ 1).1 = u) (hcol : (c₀ 0).2 = (c₀ 1).2) :
    ∃ e : Execution A c₀, e.IsFSYNC ∧ ∃ x : ZMod n, ∀ t i, (e.conf t i).1 ≠ x := by
  obtain ⟨hn1, -, -, -, -⟩ := smalls hn
  let R := runPol A (towerPol (Col := Col)) c₀
  let PS : Config (ZMod n) Col 2 → Prop := fun c =>
    (c 0).1 = u ∧ (c 1).1 = u ∧ (c 0).2 = (c 1).2
  let Split : Config (ZMod n) Col 2 → Prop := fun c =>
    (c 0).1 = u + 1 ∧ (c 1).1 = u - 1
  have hR : ∀ t, R (t + 1) = stepS A (R t) (fun _ => true) towerDir := fun _ => rfl
  have hstep : ∀ c, PS c → PS (stepS A c (fun _ => true) towerDir) ∨
      Split (stepS A c (fun _ => true) towerDir) := by
    rintro c ⟨p0, p1, hc⟩
    have hs0 : stepS A c (fun _ => true) towerDir 0 = newPos A c 0 1 := by
      simp only [stepS, ite_true, towerDir]
    have hs1 : stepS A c (fun _ => true) towerDir 1 = newPos A c 1 (-1) := by
      simp only [stepS, ite_true, towerDir]; rfl
    simp only [PS, Split, hs0, hs1]
    exact tower_step hn1 hA p0 p1 hc
  have hPS0 : PS (R 0) := ⟨h0, h1, hcol⟩
  by_cases hall : ∀ t, PS (R t)
  · obtain ⟨x, hx⟩ := exists_not_mem_list [u] (by simp; omega)
    refine ⟨polExec A towerPol c₀ (by norm_num) (fun _ _ => rfl) (fun _ i => towerDir_range i),
      polExec_fsync _ _ _, x, fun t i hti => hx ?_⟩
    obtain ⟨q0, q1, -⟩ := hall t
    change (R t i).1 = x at hti
    rw [← hti]
    fin_cases i
    · simp [q0]
    · simp [q1]
  · push Not at hall
    classical
    let T := Nat.find hall
    have hT : ¬ PS (R T) := Nat.find_spec hall
    have hbefore : ∀ t < T, PS (R t) := fun t ht => by
      have := Nat.find_min hall ht; simpa using this
    obtain ⟨T', hT'⟩ : ∃ T', T = T' + 1 := by
      rcases Nat.eq_zero_or_pos T with h | h
      · exact absurd (h ▸ hPS0) hT
      · exact ⟨T - 1, by omega⟩
    have hsplit : Split (R T) := by
      have hps := hbefore T' (by omega)
      rcases hstep _ hps with h | h
      · rw [hT', hR] at hT; exact absurd h hT
      · rw [hT', hR]; exact h
    obtain ⟨e₂, he₂, hin⟩ := gap2 hn hA (R T) u (Or.inr hsplit)
    let e := glue (A := A) T R (fun _ _ => true) (fun _ => towerDir) rfl
      (fun t _ => hR t) (fun _ _ i => towerDir_range i) (fun _ _ => ⟨0, rfl⟩) e₂
    obtain ⟨x, hx⟩ := exists_not_mem_list [u - 2, u - 1, u, u + 1, u + 2] (by simp; omega)
    refine ⟨e, glue_fsync (fun _ _ _ => rfl) he₂, x, fun t i hti => hx ?_⟩
    rw [glue_conf] at hti
    have hmem : ∀ t ≤ T, ∀ i, (R t i).1 ∈ [u - 2, u - 1, u, u + 1, u + 2] := by
      intro t htT
      rw [Fin.forall_fin_two]
      rcases Nat.lt_or_ge t T with htT' | htT'
      · obtain ⟨q0, q1, -⟩ := hbefore t htT'
        simp [q0, q1]
      · have : t = T := le_antisymm htT htT'
        subst this
        simp [hsplit.1, hsplit.2]
    split_ifs at hti with htT
    · rw [← hti]; exact hmem t htT i
    · rw [← hti]; exact hin _ _

end Tower

/-! ## Two robots of the same colour -/

section SameColour

variable {Col : Type u} {A : Algo Col} {n : ℕ}

/-- **Two robots that start with the same colour** on a ring of `n ≥ 6` nodes: for every
well-defined algorithm (any set of colours), some FSYNC execution never visits some node
(Lemma 5 if they are disconnected, Lemma 6 if they are adjacent, `tower_misses` if they form a
tower). -/
theorem same_colour_misses (hn : 6 ≤ n) (hA : WellDefined A) (c₀ : Config (ZMod n) Col 2)
    (hcol : (c₀ 0).2 = (c₀ 1).2) :
    ∃ e : Execution A c₀, e.IsFSYNC ∧ ∃ x : ZMod n, ∀ t i, (e.conf t i).1 ≠ x := by
  by_cases hd : Disconnected c₀
  · exact lemma5 hn hA.respectsSymmetry c₀ hd
  have hd' : (c₀ 1).1 - (c₀ 0).1 = 0 ∨ (c₀ 1).1 - (c₀ 0).1 = 1 ∨
      (c₀ 1).1 - (c₀ 0).1 = -1 := by
    unfold Disconnected at hd
    by_contra hcon
    push Not at hcon
    exact hd ⟨hcon.1, hcon.2.1, hcon.2.2⟩
  rcases hd' with h | h | h
  · exact tower_misses hn hA.respectsSymmetry c₀ (c₀ 0).1 rfl (by linear_combination h) hcol
  · exact lemma6 hn hA c₀ (c₀ 0).1 (Or.inl ⟨rfl, by linear_combination h⟩) hcol
  · exact lemma6 hn hA c₀ (c₀ 1).1 (Or.inr ⟨by linear_combination -h, rfl⟩) hcol

/-- Two robots that start with the same colour do not solve perpetual exploration of a ring of
`n ≥ 6` nodes under FSYNC. -/
theorem same_colour_unsolvable (hn : 6 ≤ n) (hA : WellDefined A) (c₀ : Config (ZMod n) Col 2)
    (hcol : (c₀ 0).2 = (c₀ 1).2) : ¬ SolvesFSYNC A c₀ ExploresPerpetually := by
  intro hs
  obtain ⟨e, he, x, hx⟩ := same_colour_misses hn hA c₀ hcol
  exact not_perpetual_of_unvisited hx (hs e he)

end SameColour

/-! ## The algorithms of the generated model -/

/-- **No algorithm of the paper's model with two robots and at most one colour solves
perpetual exploration of a ring of `n ≥ 6` nodes** (FSYNC): the two robots of the designated
start have the same colour. -/
theorem two_robots_one_colour_not_perp (alg : RingAlgo) (hk : alg.robots = 2)
    (hc : alg.colours ≤ 1) {n : ℕ} (hn : 6 ≤ n) : ¬ SolvesPerp alg n := by
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hk hc
  subst hk
  have hcol : (st n 0).2 = (st n 1).2 := Fin.ext (by omega)
  exact same_colour_unsolvable hn hA (st n) hcol

/-- **[Ooshita2022Ring]: with two robots, at least two colours for perpetual exploration
(uniform) — PROVED over the generated model, not vacuously**: an algorithm with two robots
and at most one colour misses a node of the ring of six nodes (`ringOneColour_met`: Algorithm 1,
two robots and two colours, meets the goal on every ring). -/
theorem lb_colours_perpetual :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_1
      model_ring_fsync_perpetual model_ring_fsync_perpetual_assumptions := by
  rintro ⟨alg, ha, hc, -, -, -, hall⟩
  have hk : (alg : RingAlgo).robots = 2 := ha ring6
  have hc1 : (alg : RingAlgo).colours ≤ 1 := hc ring6
  exact two_robots_one_colour_not_perp alg hk hc1 le_rfl (hall ring6 trivial trivial)

/-- **The non-vacuity witness** of `lb_colours_perpetual`: the class (every ring) is met —
Algorithm 1 (two robots, two colours) explores the ring of six nodes perpetually, so the bound
is about the colours and not about a model in which the goal is out of reach. -/
theorem ringOneColour_met :
    QuestionOn.Met model_ring_fsync_perpetual (fun _ => True) :=
  ⟨algorithm1Ring, ring6, trivial, trivial, algorithm1Ring_solves ring6.2⟩

/-- **The colour complexity of `ring-fsync-perpetual` is two, for two robots — PROVED over the
generated model** (as restated on 5 Nov 2026 for the team of the survey's note): Algorithm 1
(two robots, two colours) explores every ring, and no two-robot algorithm with one colour
does (`lb_colours_perpetual`). -/
theorem optimal_colours_perpetual :
    Claims.exploration_luminous.obligation_optimal_colours_ring_fsync_perpetual
      model_ring_fsync_perpetual model_ring_fsync_perpetual_assumptions :=
  ⟨⟨algorithm1Ring, fun _ => rfl, fun _ => le_rfl, trivial, trivial, ⟨⟨6, by norm_num⟩, trivial⟩,
    fun w _ => algorithm1Ring_solves w.2⟩, lb_colours_perpetual⟩

#print axioms tower_misses
#print axioms same_colour_misses
#print axioms lb_colours_perpetual
#print axioms ringOneColour_met
#print axioms optimal_colours_perpetual

end MobilityMatters.Survey.ExplorationLuminous.RingOneColour
