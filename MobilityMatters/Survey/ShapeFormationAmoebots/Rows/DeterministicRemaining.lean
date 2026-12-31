module

public import MobilityMatters.Formalization.Bound.ShapeFormationAmoebots.Deterministic
public import MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic

@[expose] public section

/-!
# `shape-formation-amoebots/deterministic`: the remaining source-scoped rows (hub task 949)

Rows of [DiLuna2020Shape] over the generated model `model_deterministic` (no orientation, strong
scheduler, adversarial activation, constant memory, simply connected start, connected, moving;
the variant's own goal `ExecGoalEquiv`, hub task 1391), on its move measure `onMoves`.

| source | Lean | status |
|---|---|---|
| [DiLuna2020Shape] Thm 9 (upper bound, `O(n²)` moves / time), row `obligation_DiLuna2020Shape_deterministic_0` | — | NOT STATED (coordinator ruling of 25 Nov 2026, task 316 2b, Lean c64d855c5: E1 no messages in the engine; D2 goal) |
| same, row `obligation_DiLuna2020Shape_deterministic_0_moves` | — | NOT STATED (same ruling) |
| [DiLuna2020Shape] Thm 2 (p. 13): forming a shape from some contracted starts needs `Ω(n²)` moves, restated on the class `LineWorkLower.compactEdge` (contracted `k × k` block, `k ≥ 2`, target the edge `{(0,0),(1,0)}`) | `obligation_lb_DiLuna2020Shape_deterministic_0` : `Claims.shape_formation_amoebots.obligation_lb_DiLuna2020Shape_deterministic_0_at_model` | PROVED (the generated statement at the model; constant `c = 32`, witness side `k = 4(N + 1)`); CONDITIONAL on E1 for its content: whether some Lean program solves the class is open (the engine passes no message), so the row may be vacuous and is not booked while E1 stands |
| Theta(n²) moves (optimality), row `obligation_optimal_moves_deterministic` | — | NOT STATED (same ruling) |
| the block start is admitted (simply connected) | `blockNodes_not_hole`, `blockNodes_simplyConnected` | PROVED |
| the scaled edge is a line of `s + 1` nodes along `dirVec 0` | `mem_scaledComplex_edge` | PROVED |
| a lattice isometry maps `dirVec 0` to a lattice direction | `latLinear_dirVec_zero`, `latRot_iterate_dirVec` | PROVED |
| the distance argument on a coordinate `π` with `π δ = ±1` | `dir_work_lower` (from `LineWorkLower.proj_work_lower`) | PROVED |

**The argument** (Thm 2, the distance bound, on the block start).  At the formation round `T`
the occupied nodes are `latLinear r b '' scaledComplex s edge + v`, the `s + 1` nodes
`m • δ + v`, `m ≤ s`, with `δ` a lattice direction.  The particles stay pairwise disjoint
(`Amoebot.runAdmissible_physicallyValid`, strong scheduler, adversarial activation), so their
`n = k²` heads are distinct nodes of this line and `k² ≤ s + 1`: the particles do not have to
be contracted at the end (p. 13), but each covers at most two nodes.  The direction `δ` moves the
first or the second coordinate by exactly one (`dirVec_unit`), every move changes it by at most
one, and the block occupies `k` values of it, so `D · (s + 1 - k - 2D) ≤ 2 · moves`
(`dir_work_lower`).  With `k = 4m`, `D = 4m²`: `n² = 256 m⁴ ≤ 32 · moves`.

Not formalised (as in the model): the constant base size `m` and `n ≥ Θ(m³)` of Thm 9 and the
hexagon `H_d` of the paper's own proof of Thm 2 (the class is the block start, the restated
row of hub task 1391).
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.Rows.DeterministicRemaining

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.ShapeFormationAmoebots (scaledComplex LatticeCongruent latLinear latRot
  latRefl latRot_dirVec latRefl_dirVec occupiedSet)
open MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower
open MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic
  (edgeShape mem_edgeShape edgeShape_no_triangle latLinear_nsmul baseShape_edge)

/-- `n` sixth turns map the direction `dirVec d` to `dirVec (d + n)`. -/
theorem latRot_iterate_dirVec (n : ℕ) (d : ZMod 6) : latRot^[n] (dirVec d) = dirVec (d + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, latRot_dirVec]
      congr 1
      push_cast
      ring

/-- A lattice isometry maps the direction `dirVec 0` to a lattice direction. -/
theorem latLinear_dirVec_zero (r : Fin 6) (b : Bool) : ∃ d, latLinear r b (dirVec 0) = dirVec d := by
  cases b
  · exact ⟨0 + (r.val : ZMod 6), by
      simp only [latLinear, Bool.false_eq_true, ite_false]
      exact latRot_iterate_dirVec _ _⟩
  · refine ⟨1 + (r.val : ZMod 6), ?_⟩
    simp only [latLinear, ite_true]
    rw [latRefl_dirVec.1]
    exact latRot_iterate_dirVec _ _

/-- The closed complex of the edge, scaled by `s`, is the line of the `s + 1` nodes
`m • dirVec 0`, `m ≤ s`. -/
theorem mem_scaledComplex_edge {s : ℕ} {x : Node} :
    x ∈ scaledComplex s edgeShape ↔ ∃ m ≤ s, x = m • dirVec 0 := by
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, d, hd, j, hj, rfl⟩ | ⟨u, hu, d, hd, hd', -⟩)
    · rcases mem_edgeShape.mp hu with rfl | rfl
      · exact ⟨0, Nat.zero_le _, by ext <;> simp [dirVec]⟩
      · exact ⟨s, le_rfl, by ext <;> simp [dirVec]⟩
    · have key0 : ∀ d : ZMod 6, ((0, 0) : Node) + dirVec d = (0, 0) ∨
          ((0, 0) : Node) + dirVec d = (1, 0) → dirVec d = (1, 0) := by decide
      have key1 : ∀ d : ZMod 6, ((1, 0) : Node) + dirVec d = (0, 0) ∨
          ((1, 0) : Node) + dirVec d = (1, 0) → dirVec d = (-1, 0) := by decide
      rcases mem_edgeShape.mp hu with rfl | rfl
      · have h := key0 d (mem_edgeShape.mp hd)
        refine ⟨j, hj, ?_⟩
        rw [h]
        ext <;> simp [dirVec]
      · have h := key1 d (mem_edgeShape.mp hd)
        refine ⟨s - j, Nat.sub_le _ _, ?_⟩
        rw [h]
        ext <;> simp [dirVec, Nat.cast_sub hj]
        ring
    · exact (edgeShape_no_triangle u d hu hd hd').elim
  · rintro ⟨m, hm, rfl⟩
    refine Or.inr (Or.inl ⟨(0, 0), mem_edgeShape.mpr (Or.inl rfl), 0,
      mem_edgeShape.mpr (Or.inr (by ext <;> simp [dirVec])), m, hm, by ext <;> simp⟩)

/-- Every lattice direction moves the first or the second coordinate by exactly one. -/
theorem dirVec_unit (d : ZMod 6) :
    ((dirVec d).1 = 1 ∨ (dirVec d).1 = -1) ∨ ((dirVec d).2 = 1 ∨ (dirVec d).2 = -1) := by
  revert d; decide

/-- The counting bound on a coordinate `π` whose value on the line direction `δ` is `±1`. -/
theorem dir_work_lower (π : Node →+ ℤ) (hπ : ∀ d, |π (dirVec d)| ≤ 1) {n : ℕ} {S : Type}
    {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (k D s : ℕ)
    (h0 : ∀ i, ((e.conf 0 i).1.1).tail = none ∧ 0 ≤ π ((e.conf 0 i).1.1).head ∧
      π ((e.conf 0 i).1.1).head < k)
    (T : ℕ) (δ v : Node) (hδ : π δ = 1 ∨ π δ = -1)
    (hocc : ∀ m ≤ s, m • δ + v ∈ occupiedSet e T) :
    D * ((s + 1) - (k + 2 * D)) ≤ 2 * Amoebot.movesUpTo e T := by
  rcases hδ with hδ | hδ
  · refine proj_work_lower π hπ e k D (s + 1) h0 T (fun j => j • δ + v) (π v)
      (fun j => ?_) (fun j hj => hocc j (by omega))
    show π (j • δ + v) = π v + j
    rw [map_add, map_nsmul, hδ, nsmul_eq_mul, mul_one]; ring
  · refine proj_work_lower π hπ e k D (s + 1) h0 T (fun j => ((s : ℤ) - j) • δ + v) (π v - s)
      (fun j => ?_) (fun j hj => ?_)
    · show π (((s : ℤ) - j) • δ + v) = π v - s + j
      rw [map_add, map_zsmul, hδ, smul_eq_mul]; ring
    · have h1 : ((s : ℤ) - j) • δ = (s - j : ℕ) • δ := by
        rw [← natCast_zsmul]; congr 1; push_cast [Nat.cast_sub (show j ≤ s by omega)]; ring
      simp only [h1]
      exact hocc _ (Nat.sub_le _ _)

/-- A ray of nodes outside `S`, each a neighbour of the previous one, leaves no hole at its
start (the argument of `TargetBlindCheck.not_hole_of_ray`, restated here to keep the import
closure of the variant small). -/
theorem not_hole_of_ray {S : Set Node} (r : ℕ → Node) (hadj : ∀ j, lattice.Adj (r j) (r (j + 1)))
    (hS : ∀ j, r j ∉ S) (hinj : Function.Injective r) : ¬ IsHoleNode S (r 0) := by
  rintro ⟨-, hfin⟩
  have hreach : ∀ j, (lattice.induce Sᶜ).Reachable ⟨r 0, hS 0⟩ ⟨r j, hS j⟩ := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (G := lattice.induce Sᶜ)
        (u := ⟨r j, hS j⟩) (v := ⟨r (j + 1), hS (j + 1)⟩) (hadj j))
  refine Set.infinite_of_injective_forall_mem hinj (fun j => ?_) hfin
  exact ⟨hS 0, hS j, hreach j⟩

/-- Membership in the block. -/
theorem mem_blockNodes {k : ℕ} {a b : ℤ} (h : ((a, b) : Node) ∈ blockNodes k) :
    0 ≤ a ∧ a < k ∧ 0 ≤ b ∧ b < k := by
  obtain ⟨a', b', ha, hb, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨by positivity, by exact_mod_cast ha, by positivity, by exact_mod_cast hb⟩

/-- **The block has no hole**: from every empty node a straight ray of empty nodes (west, east,
south or north) leaves the block. -/
theorem blockNodes_not_hole (k : ℕ) (x : Node) : ¬ IsHoleNode (blockNodes k) x := by
  obtain ⟨a, b⟩ := x
  intro hx
  have hxS := hx.1
  have hout : ¬ (0 ≤ a ∧ a < k ∧ 0 ≤ b ∧ b < k) := by
    intro h
    apply hxS
    refine ⟨a.toNat, b.toNat, by omega, by omega, ?_⟩
    simp only [Prod.mk.injEq]
    omega
  have ray : ∀ (d : ZMod 6), (∀ j : ℕ, (a + j * (dirVec d).1, b + j * (dirVec d).2) ∉ blockNodes k) →
      ¬ IsHoleNode (blockNodes k) (a, b) := by
    intro d hd
    have h := not_hole_of_ray (S := blockNodes k)
      (fun j : ℕ => ((a + j * (dirVec d).1, b + j * (dirVec d).2) : Node))
      (fun j => ⟨d, Prod.ext (by simp; ring) (by simp; ring)⟩) hd (fun i j hij => by
        simp only [Prod.mk.injEq] at hij
        rcases MobilityMatters.Survey.ShapeFormationAmoebots.dirVec_coord_ne_zero d with h | h
        · exact_mod_cast mul_right_cancel₀ h
            (show (i : ℤ) * (dirVec d).1 = (j : ℤ) * (dirVec d).1 by linarith [hij.1])
        · exact_mod_cast mul_right_cancel₀ h
            (show (i : ℤ) * (dirVec d).2 = (j : ℤ) * (dirVec d).2 by linarith [hij.2]))
    simpa using h
  by_cases h1 : a < 0
  · refine ray 3 (fun j hj => ?_) hx
    have := mem_blockNodes hj; simp [dirVec] at this; omega
  by_cases h2 : (k : ℤ) ≤ a
  · refine ray 0 (fun j hj => ?_) hx
    have := mem_blockNodes hj; simp [dirVec] at this; omega
  by_cases h3 : b < 0
  · refine ray 4 (fun j hj => ?_) hx
    have := mem_blockNodes hj; simp [dirVec] at this; omega
  · refine ray 1 (fun j hj => ?_) hx
    have := mem_blockNodes hj; simp [dirVec] at this; omega

/-- The block of side `k ≥ 1` is simply connected. -/
theorem blockNodes_simplyConnected (k : ℕ) (hk : 1 ≤ k) : SimplyConnectedShape (blockNodes k) :=
  ⟨blockNodes_connected k hk, blockNodes_not_hole k⟩

open Models in
/-- **Row 3 of `deterministic`** ([DiLuna2020Shape], Theorem 2, p. 13), restated on
`compactEdge` (hub task 1391): every algorithm of `model_deterministic` that solves every
admitted block-to-edge instance makes `Ω(n²)` moves on some of them, `n²  ≤ 32 · moves + 32` on
the block of side `4(N + 1)`.  CONDITIONAL on engine finding E1 for its content (possibly
vacuous); see the module docstring. -/
theorem obligation_lb_DiLuna2020Shape_deterministic_0 :
    Claims.shape_formation_amoebots.obligation_lb_DiLuna2020Shape_deterministic_0_at_model := by
  intro world u hsol
  refine ⟨32, by norm_num, fun N => ?_⟩
  have hk : 1 ≤ 4 * (N + 1) := by omega
  have hadm : model_deterministic.onMoves.admits u (blockEdgeInstance (4 * (N + 1))) := by
    refine (Amoebot.assembleT_admits _ _ _ u _).2 ⟨⟨?_, ?_, ?_⟩, baseShape_edge, fun _ => rfl⟩
    · show 0 < 4 * (N + 1) * (4 * (N + 1)); positivity
    · show SimplyConnectedShape _
      rw [blockEdgeInstance_occupied]; exact blockNodes_simplyConnected _ hk
    · exact blockInstance_physicallyValid _
  have hP : compactEdge (cast world (blockEdgeInstance (4 * (N + 1)))) :=
    ⟨4 * (N + 1), by omega, rfl⟩
  refine ⟨blockEdgeInstance (4 * (N + 1)), hadm, hP, ?_, ?_⟩
  · show N ≤ (blockInstance (4 * (N + 1))).config.card ^ 2
    rw [blockInstance_config_card]
    have h1 : N ≤ 4 * (N + 1) * (4 * (N + 1)) := by nlinarith
    exact h1.trans (Nat.le_self_pow two_ne_zero _)
  · by_cases hb : model_deterministic.onMoves.timeBounded u (blockEdgeInstance (4 * (N + 1)))
    · right
      have hs := hsol _ hadm hP
      obtain ⟨e, he⟩ := hs.1
      obtain ⟨-, -, T, ⟨s, -, r, b, v, hT⟩, -⟩ := hs.2 e he
      have hT' : occupiedSet e T = (fun p => latLinear r b p + v) '' scaledComplex s edgeShape :=
        hT
      obtain ⟨d, hd⟩ := latLinear_dirVec_zero r b
      have hocc : ∀ m ≤ s, m • dirVec d + v ∈ occupiedSet e T := by
        intro m hm
        rw [hT']
        exact ⟨m • dirVec 0, mem_scaledComplex_edge.2 ⟨m, hm, rfl⟩,
          by simp only [latLinear_nsmul, hd]⟩
      have hsub : ∀ x ∈ occupiedSet e T, ∃ m ≤ s, x = m • dirVec d + v := by
        intro x hx
        rw [hT'] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨m, hm, rfl⟩ := mem_scaledComplex_edge.1 hy
        exact ⟨m, hm, by simp only [latLinear_nsmul, hd]⟩
      have hval := (Amoebot.runAdmissible_physicallyValid parts_deterministic
        Assemble.Matter.Assumptions.Model.Scheduler.Strong.atomic
        Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.keepsAtomic
        _ _ e (blockInstance_physicallyValid _) he T).2
      have hh : ∀ i, ∃ m, m ≤ s ∧ ((e.conf T i).1.1).head = m • dirVec d + v := by
        intro i
        obtain ⟨m, hm, h⟩ := hsub _ ⟨i, Amp.mem_occupied_head _⟩
        exact ⟨m, hm, h⟩
      choose φ hφ1 hφ2 using hh
      have hinj : Function.Injective
          (fun i => (⟨φ i, Nat.lt_succ_of_le (hφ1 i)⟩ : Fin (s + 1))) := by
        intro i j hij
        simp only [Fin.mk.injEq] at hij
        by_contra hne
        have hhead : ((e.conf T i).1.1).head = ((e.conf T j).1.1).head := by
          rw [hφ2 i, hφ2 j, hij]
        exact Finset.disjoint_left.mp (hval i j hne) (Amp.mem_occupied_head _)
          (hhead ▸ Amp.mem_occupied_head _)
      have hn := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hn
      have h0 : ∀ i, ((e.conf 0 i).1.1).tail = none ∧ 0 ≤ ((e.conf 0 i).1.1).head.1 ∧
          ((e.conf 0 i).1.1).head.1 < ((4 * (N + 1) : ℕ) : ℤ) ∧
          0 ≤ ((e.conf 0 i).1.1).head.2 ∧
          ((e.conf 0 i).1.1).head.2 < ((4 * (N + 1) : ℕ) : ℤ) := by
        intro i
        have hpos : (e.conf 0 i).1.1 = (blockInstance (4 * (N + 1))).init i := by
          rw [he.1]; rfl
        rw [hpos]
        exact blockInstance_start_axis _ i
      have hlow : 4 * ((N + 1) * (N + 1)) * ((s + 1) - (4 * (N + 1) +
          2 * (4 * ((N + 1) * (N + 1))))) ≤ 2 * Amoebot.movesUpTo e T := by
        rcases dirVec_unit d with h | h
        · exact dir_work_lower (AddMonoidHom.fst ℤ ℤ) dirVec_abs_fst e _ _ s
            (fun i => ⟨(h0 i).1, (h0 i).2.1, (h0 i).2.2.1⟩) T _ v h hocc
        · exact dir_work_lower (AddMonoidHom.snd ℤ ℤ) dirVec_abs_snd e _ _ s
            (fun i => ⟨(h0 i).1, (h0 i).2.2.2.1, (h0 i).2.2.2.2⟩) T _ v h hocc
      have hup : Amoebot.movesUpTo e T ≤ model_deterministic.onMoves.time u
          (blockEdgeInstance (4 * (N + 1))) :=
        (moveBound_moves _ _ _ hadm.1 hb).2 e he T
      show (blockInstance (4 * (N + 1))).config.card ^ 2 ≤ 32 * _ + 32
      rw [blockInstance_config_card]
      generalize model_deterministic.onMoves.time u (blockEdgeInstance (4 * (N + 1))) = mv
        at hup ⊢
      generalize Amoebot.movesUpTo e T = mu at hlow hup
      have hq : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_self _
      have hn' : 4 * (N + 1) * (4 * (N + 1)) ≤ s + 1 := hn
      generalize hQ : (N + 1) * (N + 1) = Q at hq hlow
      have e1 : 4 * (N + 1) * (4 * (N + 1)) = 16 * Q := by rw [← hQ]; ring
      rw [e1] at hn' ⊢
      have e2 : s + 1 - (4 * (N + 1) + 2 * (4 * Q)) ≥ 4 * Q := by omega
      have e3 : 4 * Q * (4 * Q) ≤ 2 * mu :=
        (Nat.mul_le_mul_left _ e2).trans hlow
      nlinarith
    · exact Or.inl hb

end MobilityMatters.Survey.ShapeFormationAmoebots.Rows.DeterministicRemaining
