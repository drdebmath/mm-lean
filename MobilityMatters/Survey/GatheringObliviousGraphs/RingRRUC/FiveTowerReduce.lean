module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start: reduction to the normalised start

Piece of hub task 1375 (`RingRRUC.fiveTower_never`, [Navarra2025Oblivious] Theorem III.3, p.5;
k = 4 repaired by `RingRRFive.no_rule_gathers_five_four`).  Normalised start on the 5-ring: every
robot on `0`, `1` or `3`, at least two robots on `0` (the tower), at least one on `1` and on `3`
(`k ≥ 4`, any team).  No multiplicity detection.  Views (frame `z`, node `p + sign o * z`):
`V1 = {0,1,3}` (a robot of the pair `0, 1` whose partner is at `+1`), `V2 = {0,2,4}` (partner at
`-1`), `V3 = {0,2,3}` (the robot on `3`; symmetric, so the adversary picks the side of a move).
For a robot of the pair, `V1`/`fwd` and `V2`/`bwd` move toward the partner, `V1`/`bwd` and
`V2`/`fwd` move away (to the empty neighbour).
Transport by a rotation/reflection of the ring (`x ↦ ±x + v`; the orientation flips with a
reflection), valid for every axes.

| source | Lean name | status |
|---|---|---|
| normalisation step of [Navarra2025Oblivious] Thm III.3 (hub task 1398) | `fiveTower_reduce` | PROVED |

Proof.  On the 5-ring two distinct non-adjacent empty nodes leave the occupied nodes `a, a+1, a+3`
(`ft_y`); a tower next to another occupied node is on `a` or `a+1` (`ft_tow`).  The map
`x ↦ ε (x − c)` (`ε = 1, c = a`, or `ε = −1, c = a + 1`) sends the start to the normalised one
(`ft_c1`, `ft_c2`).  An execution `e'` from the image start maps back by `z ↦ ε z + c`, with the
orientation flipped when `ε = −1` (`ft_dest`: the view is the same, the move is transported), and
it gathers iff `e'` does (`ft_transport`).  The finite facts on `ZMod 5` are checked by `decide`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Finite facts on the 5-ring -/

/-- Two distinct, non-adjacent empty nodes on the 5-ring leave exactly three occupied nodes in the pattern `a, a + 1, a + 3`. The hypotheses `y₁ ≠ y₂`, `y₂ ≠ y₁ + 1` and `y₁ ≠ y₂ + 1` say the two empty nodes `y₁, y₂` are distinct and neither is the successor of the other; on a 5-ring this forces the complement to be a block of two adjacent nodes together with the node two steps beyond them, for some `a`. -/
theorem ft_y (n : ℕ) (h : n = 5) : ∀ y₁ y₂ : ZMod n, y₁ ≠ y₂ → y₂ ≠ y₁ + 1 → y₁ ≠ y₂ + 1 →
    ∃ a : ZMod n, ∀ x, (x ≠ y₁ ∧ x ≠ y₂) ↔ (x = a ∨ x = a + 1 ∨ x = a + 3) := by
  subst h; decide

/-- Among the three nodes `a, a + 1, a + 3`, a node `p` adjacent to another one of them (`q = p + 1` or `q = p - 1`, with `q` also in the triple) cannot be `a + 3`, whose two neighbours lie outside the triple. Hence such a `p` is `a` or `a + 1`. -/
theorem ft_tow (n : ℕ) (h : n = 5) : ∀ a p q : ZMod n, (p = a ∨ p = a + 1 ∨ p = a + 3) →
    (q = a ∨ q = a + 1 ∨ q = a + 3) → (q = p + 1 ∨ q = p - 1) → (p = a ∨ p = a + 1) := by
  subst h; decide

/-- The rotation `x ↦ sign true * (x - a)` (with `sign true = 1`) sends the triple `a, a + 1, a + 3` to `0, 1, 3`: membership in the triple is equivalent to the image being `0`, `1` or `3`. -/
theorem ft_c1 (n : ℕ) (h : n = 5) : ∀ a x : ZMod n, (x = a ∨ x = a + 1 ∨ x = a + 3) ↔
    (sign true * (x - a) = 0 ∨ sign true * (x - a) = 1 ∨ sign true * (x - a) = 3) := by
  subst h; decide

/-- The reflection `x ↦ sign false * (x - (a + 1))` (with `sign false = -1`) sends the triple `a, a + 1, a + 3` to `1, 0, 3`: membership in the triple is equivalent to the image being `0`, `1` or `3`. This is the normalisation used when the tower sits at `a + 1`. -/
theorem ft_c2 (n : ℕ) (h : n = 5) : ∀ a x : ZMod n, (x = a ∨ x = a + 1 ∨ x = a + 3) ↔
    (sign false * (x - (a + 1)) = 0 ∨ sign false * (x - (a + 1)) = 1 ∨
      sign false * (x - (a + 1)) = 3) := by
  subst h; decide

/-! ## Transport by `z ↦ ε z + c` -/

/-- Flipping the orientation `o` when `β` is `false` multiplies its sign by `sign β`: `sign (if β then o else !o) = sign β * sign o`. When `β` is `true` the orientation is unchanged; when `β` is `false` it is negated, matching the reflection `x ↦ sign β * x + c` used for transport. -/
theorem ft_sign (n : ℕ) (β o : Bool) :
    (sign (if β then o else !o) : ZMod n) = sign β * sign o := by
  cases β <;> cases o <;> simp [sign]

/-- **The move is transported** (the view is unchanged). -/
theorem ft_dest {n : ℕ} (μ : Common.Multiplicity) (alg : RingProgram) (β : Bool) (c : ZMod n)
    (c' : Fin alg.robots → ZMod n) (o : Bool) (j : Fin alg.robots) :
    dest μ alg (fun i => sign β * c' i + c) (if β then o else !o) j =
      sign β * dest μ alg c' o j + c := by
  have hββ : (sign β : ZMod n) * sign β = 1 := sign_mul_self β
  have hv : view μ (fun i => sign β * c' i + c) (sign β * c' j + c) (if β then o else !o) =
      view μ c' (c' j) o := by
    funext z
    unfold view
    congr 1
    unfold count
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [ft_sign]
    constructor
    · intro h
      linear_combination sign β * h - (c' i - c' j - sign o * z) * hββ
    · intro h
      linear_combination sign β * h
  unfold dest
  dsimp only
  rw [hv, ft_sign]
  ring

/-- **An execution from the image start maps back.** -/
theorem ft_transport (axes : GatherAxes) (alg : RingProgram) (w : RingInstance) (β : Bool)
    (c : ZMod w.n)
    (e' : Execution axes ⟨w.n, w.three_le, fun k j => sign β * (w.start k j - c)⟩ alg)
    (hng : ¬ Gathers e'.pos) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have hββ : (sign β : ZMod w.n) * sign β = 1 := sign_mul_self β
  refine ⟨{ pos := fun t j => sign β * e'.pos t j + c
            active := e'.active
            orient := fun t j => if β then e'.orient t j else !e'.orient t j
            start := ?_
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := e'.sched }, ?_⟩
  · funext j
    have h0 : e'.pos 0 j = sign β * (w.start alg.robots j - c) := congrFun e'.start j
    show sign β * e'.pos 0 j + c = w.start alg.robots j
    rw [h0]
    linear_combination (w.start alg.robots j - c) * hββ
  · show sign β * e'.pos (t + 1) j + c =
      dest axes.multiplicity alg (fun i => sign β * e'.pos t i + c)
        (if β then e'.orient t j else !e'.orient t j) j
    rw [e'.step_active t j hj, ft_dest]
  · show sign β * e'.pos (t + 1) j + c = sign β * e'.pos t j + c
    rw [e'.step_idle t j hj]
  · rintro ⟨T, x, hT⟩
    apply hng
    refine ⟨T, sign β * (x - c), fun t ht j => ?_⟩
    have h := hT t ht j
    have h' : sign β * e'.pos t j + c = x := h
    linear_combination sign β * h' - e'.pos t j * hββ

/-- **Normalisation**: three occupied nodes of the 5-ring whose two empty nodes `y₁, y₂` are not
adjacent, a tower next to another occupied node: a rotation or reflection maps the start to the
normalised one, and an execution there maps back. -/
theorem fiveTower_reduce (axes : GatherAxes) (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (y₁ y₂ : ZMod w.n) (hy : y₁ ≠ y₂) (h1 : y₂ ≠ y₁ + 1) (h2 : y₁ ≠ y₂ + 1)
    (he : ∀ j, w.start alg.robots j ≠ y₁ ∧ w.start alg.robots j ≠ y₂)
    (hocc : ∀ x, x ≠ y₁ → x ≠ y₂ → ∃ j, w.start alg.robots j = x)
    (htow : ∃ i j, i ≠ j ∧ w.start alg.robots i = w.start alg.robots j ∧
        ∃ l, w.start alg.robots l = w.start alg.robots i + 1 ∨ w.start alg.robots l = w.start alg.robots i - 1)
    (H : ∀ w' : RingInstance, w'.n = 5 →
      ((∀ j, w'.start alg.robots j = 0 ∨ w'.start alg.robots j = 1 ∨ w'.start alg.robots j = 3) ∧
        (∃ i j, i ≠ j ∧ w'.start alg.robots i = 0 ∧ w'.start alg.robots j = 0) ∧
        (∃ j, w'.start alg.robots j = 1) ∧ (∃ j, w'.start alg.robots j = 3)) →
      ∃ e : Execution axes w' alg, ¬ Gathers e.pos) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨a, ha⟩ := ft_y w.n h5 y₁ y₂ hy h1 h2
  have hall : ∀ j, w.start alg.robots j = a ∨ w.start alg.robots j = a + 1 ∨
      w.start alg.robots j = a + 3 := fun j => (ha _).1 (he j)
  have hex : ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 3) → ∃ j, w.start alg.robots j = x :=
    fun x hx => hocc x ((ha x).2 hx).1 ((ha x).2 hx).2
  obtain ⟨i, j, hij, hsij, l, hl⟩ := htow
  have hp := ft_tow w.n h5 a _ _ (hall i) (hall l) hl
  obtain ⟨β, c, hβi, hβc⟩ : ∃ (β : Bool) (c : ZMod w.n), w.start alg.robots i = c ∧
      ∀ x : ZMod w.n, (x = a ∨ x = a + 1 ∨ x = a + 3) ↔
        (sign β * (x - c) = 0 ∨ sign β * (x - c) = 1 ∨ sign β * (x - c) = 3) := by
    rcases hp with hp | hp
    · exact ⟨true, a, hp, ft_c1 w.n h5 a⟩
    · exact ⟨false, a + 1, hp, ft_c2 w.n h5 a⟩
  have hββ : (sign β : ZMod w.n) * sign β = 1 := sign_mul_self β
  have hpre : ∀ v : ZMod w.n, sign β * ((sign β * v + c) - c) = v := fun v => by
    rw [add_sub_cancel_right, ← mul_assoc, hββ, one_mul]
  obtain ⟨e', he'⟩ := H ⟨w.n, w.three_le, fun k j => sign β * (w.start k j - c)⟩ h5
    ⟨fun j => (hβc _).1 (hall j),
     ⟨i, j, hij, show sign β * (w.start alg.robots i - c) = 0 by rw [hβi, sub_self, mul_zero],
       show sign β * (w.start alg.robots j - c) = 0 by rw [← hsij, hβi, sub_self, mul_zero]⟩,
     by
       obtain ⟨m, hm⟩ := hex _ ((hβc _).2 (Or.inr (Or.inl (hpre 1))))
       exact ⟨m, show sign β * (w.start alg.robots m - c) = 1 by rw [hm]; exact hpre 1⟩,
     by
       obtain ⟨m, hm⟩ := hex _ ((hβc _).2 (Or.inr (Or.inr (hpre 3))))
       exact ⟨m, show sign β * (w.start alg.robots m - c) = 3 by rw [hm]; exact hpre 3⟩⟩
  exact ft_transport axes alg w β c e' he'

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
