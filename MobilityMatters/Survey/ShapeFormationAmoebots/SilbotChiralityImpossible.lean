module

public import MobilityMatters.Formalization.Bound.ShapeFormationAmoebots.SilbotChirality
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# shape-formation-amoebots / silbot-chirality: line formation is impossible with chirality alone

Hub task #890, Step 2.  [Navarra2023Line] Theorem 1 (PDF p. 5): "Line formation is unsolvable
within SILBOT, even though particles share a common chirality".  The proof of the paper takes the
start of Figure 2(b) (PDF p. 4): three pairwise adjacent contracted particles; a synchronous
adversary keeps the rotational symmetry of order three for every algorithm, and a line of three
nodes has no such symmetry (it needs a middle particle).

The model is the generated `model_silbot_chirality` = `Silbot.model _ Silbot.chiralityLineReading`
(two-hop view, common chirality, fair non-atomic Look/Move events, committed expansions and
forced contractions, goal `lineAt`: [Navarra2023Line] Definition 2 on any axis, connectivity at the
end only).

| source | Lean | status |
|---|---|---|
| Fig. 2(b), PDF p. 4: the start (W1) | `triWorld`, `triWorld_admits` | PROVED (admitted) |
| Thm 1 proof, PDF p. 5: frames rotated by 120° (common chirality), synchronous rounds (W2) | `triRun`, `triRun_admissible` | PROVED (admissible for every program) |
| invariant: at every round end the configuration is the orbit of one shape under the rotation `rho` | `moves3`, `sym_round`, `round_start` | PROVED |
| W3, reach-once form (coordinator condition of 4 Dec 2026): at no time are the three particles all contracted and aligned on an axis | `never_contracted_aligned` | PROVED |
| Thm 1: no program solves the start | `triangle_not_solves` | PROVED |
| W4 non-vacuity: the goal is reachable (one particle, stay program) | `goal_nonvacuous` | PROVED |
| survey optimality `time` = impossible | `obligation_optimal_time_silbot_chirality_proved` : `Claims.shape_formation_amoebots.obligation_optimal_time_silbot_chirality_at_model` | PROVED |
| survey optimality `moves` = impossible (the same `QuestionT`) | `obligation_optimal_moves_silbot_chirality_proved` : `..._moves_..._at_model` | PROVED |
| survey lower bound record (R1) and open question (R4) | none | NOT STATED (withheld by the ruling of 4 Dec 2026) |

The rotation `rho (x, y) = (1 - x - y, x)` turns the lattice by 120° about the centre of the
triangle `(0,0), (1,0), (0,1)` and fixes no node.  Particle `i` has the frame rotated by `2 i`
(no reflection), so the three views are equal at every round start, the three decisions are
`rho`-images of one another, and the three sequential Move events of a round keep the symmetry
(`moves3`).  A `rho`-invariant set of nodes is never a translate of `axisLine 3 a`
(`not_line_of_rho`).
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.SilbotChiralityImpossible

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter.Silbot

/-! ## The rotation by 120° -/

/-- The rotation by 120° about the centre of the triangle `(0,0), (1,0), (0,1)`. -/
def rho (x : Node) : Node := (1 - x.1 - x.2, x.1)

/-- Its linear part. -/
def rho0 (v : Node) : Node := (-v.1 - v.2, v.1)

/-- `rho` is affine with linear part `rho0`: rotating a sum `x + v` rotates the base point `x` by `rho` and the displacement `v` by `rho0`. No hypothesis is needed; `x` and `v` are arbitrary nodes. -/
theorem rho_add (x v : Node) : rho (x + v) = rho x + rho0 v := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := v
  show ((1 : ℤ) - (a + c) - (b + d), a + c) = (1 - a - b + (-c - d), a + c)
  congr 1
  ring

/-- The linear part `rho0` sends the unit step `dirVec d` in direction `d : ZMod 6` to the unit step in direction `d + 2`, i.e. two steps further round the hexagon. This is the direction shift used when a rotated frame is compared with the original. -/
theorem rho0_dirVec : ∀ d : ZMod 6, rho0 (dirVec d) = dirVec (d + 2) := by decide

/-- Applying the 120° rotation `rho` three times returns every node `x` to itself: three turns make a full turn, so `rho` has order three. No hypothesis is needed. -/
theorem rho_rho_rho (x : Node) : rho (rho (rho x)) = x := by
  obtain ⟨a, b⟩ := x
  simp only [rho, Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;> omega

/-- The rotation `rho` is injective: distinct nodes have distinct `rho`-images. This lets `rho`-images be identified with their preimages, e.g. when matching occupied nodes or tails after rotation. -/
theorem rho_injective : Function.Injective rho := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [rho, Prod.mk.injEq] at h
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- The rotation `rho` fixes no node: for every `x`, `rho x ≠ x`. The centre of the 120° rotation is not a lattice node, so no particle can be mapped to itself. -/
theorem rho_ne (x : Node) : rho x ≠ x := by
  obtain ⟨a, b⟩ := x
  intro h
  simp only [rho, Prod.mk.injEq] at h
  omega

/-- The square `rho ∘ rho` also fixes no node: for every `x`, `rho (rho x) ≠ x`. Together with `rho_ne` this says the three iterates `x`, `rho x` and `rho (rho x)` are pairwise distinct. -/
theorem rho_rho_ne (x : Node) : rho (rho x) ≠ x := by
  obtain ⟨a, b⟩ := x
  intro h
  simp only [rho, Prod.mk.injEq] at h
  omega

/-- If `x` and `y` are adjacent nodes (`h : lattice.Adj x y`), then their rotations `rho x` and `rho y` are adjacent. The rotation sends the step from `x` to `y`, a `dirVec d`, to the step `dirVec (d + 2)`, by `rho_add` and `rho0_dirVec`. -/
theorem rho_adj {x y : Node} (h : lattice.Adj x y) : lattice.Adj (rho x) (rho y) := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨d + 2, by rw [rho_add, rho0_dirVec]⟩

/-! ## Symmetric configurations -/

/-- The image of a particle's shape. -/
def rhoS (s : Shape) : Shape := ⟨rho s.head, s.tail.map rho⟩

/-- The head of the rotated shape `rhoS s` is the rotation `rho` of the head of `s`; `rhoS` rotates the head and maps the optional tail by `rho`. -/
@[simp] theorem rhoS_head (s : Shape) : (rhoS s).head = rho s.head := rfl
/-- The tail of the rotated shape `rhoS s` is the tail of `s` mapped by `rho`: `none` stays `none`, and `some t` becomes `some (rho t)`. Rotating preserves whether a shape is contracted. -/
@[simp] theorem rhoS_tail (s : Shape) : (rhoS s).tail = s.tail.map rho := rfl

/-- Applying the shape rotation `rhoS` three times returns every shape `s` to itself, since each application rotates the head and tail by `rho`, and `rho` has order three by `rho_rho_rho`. -/
theorem rhoS_rhoS_rhoS (s : Shape) : rhoS (rhoS (rhoS s)) = s := by
  obtain ⟨h, t⟩ := s
  cases t <;> simp [rhoS, rho_rho_rho]

/-- The symmetric configuration of three particles generated by one shape. -/
def tri (s : Shape) : Fin 3 → Shape := ![s, rhoS s, rhoS (rhoS s)]

/-- Successing the index in the symmetric configuration `tri s : Fin 3 → Shape` applies one shape rotation: `tri s (i + 1) = rhoS (tri s i)`, including the wrap from index `2` back to `0`, where this is `rhoS_rhoS_rhoS`. -/
theorem tri_succ (s : Shape) : ∀ i : Fin 3, tri s (i + 1) = rhoS (tri s i) := by
  intro i
  fin_cases i
  · rfl
  · rfl
  · exact (rhoS_rhoS_rhoS s).symm

/-- Existence over the three particles of `tri s` is invariant under one `rhoS` step when the predicates match under that step. Given `h : ∀ a, Q (rhoS a) ↔ Q' a`, some particle satisfies `Q` exactly when some particle satisfies `Q'`: a witness at index `i` rotates to a witness at index `i + 1` (or `i - 1` in the other direction), using `tri_succ`. -/
theorem exists_tri_rho (s : Shape) (Q Q' : Shape → Prop) (h : ∀ a, Q (rhoS a) ↔ Q' a) :
    (∃ i, Q (tri s i)) ↔ ∃ i, Q' (tri s i) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i - 1, (h _).1 ?_⟩
    rw [← tri_succ, sub_add_cancel]
    exact hi
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, by rw [tri_succ]; exact (h _).2 hi⟩

/-- Mapping an optional node by `rho` gives `some (rho y)` exactly when the option was `some y`. Since `rho` is injective, no other node maps to `rho y`, and `none` maps to `none`. -/
theorem map_rho_eq_some (t : Option Node) (y : Node) : t.map rho = some (rho y) ↔ t = some y := by
  cases t <;> simp [rho_injective.eq_iff]

/-- In the symmetric configuration `tri s`, a node is occupied (some particle's head) at `rho x` exactly when it is occupied at `x`: `tri` cycles the shape through its `rho` images, so rotating the query rotates the witnessing particle. -/
theorem occupiedAt_rho (s : Shape) (x : Node) :
    occupiedAt (tri s) (rho x) ↔ occupiedAt (tri s) x :=
  exists_tri_rho s (fun a => a.head = rho x) (fun a => a.head = x)
    fun a => by simp [rho_injective.eq_iff]

/-- In `tri s`, some particle has head `rho x` and is contracted (tail `none`) exactly when some particle has head `x` and is contracted. Rotating a shape by `rhoS` moves the head and tail but preserves contractedness. -/
theorem contractedAt_rho (s : Shape) (x : Node) :
    (∃ i, (tri s i).head = rho x ∧ (tri s i).contracted) ↔
      ∃ i, (tri s i).head = x ∧ (tri s i).contracted :=
  exists_tri_rho s (fun a => a.head = rho x ∧ a.contracted) (fun a => a.head = x ∧ a.contracted)
    fun a => by simp [Amp.contracted, rho_injective.eq_iff]

/-- In `tri s`, some particle has tail `some (rho x)` exactly when some particle has tail `some x`: `rhoS` maps each tail by `rho`, and `rho` is injective. -/
theorem tailAt_rho (s : Shape) (x : Node) :
    (∃ i, (tri s i).tail = some (rho x)) ↔ ∃ i, (tri s i).tail = some x :=
  exists_tri_rho s (fun a => a.tail = some (rho x)) (fun a => a.tail = some x)
    fun _ => map_rho_eq_some _ _

/-- A shape `rhoS a` uses the edge between `rho x` and `rho y` exactly when `a` uses the edge between `x` and `y`. `Uses` says the head is one endpoint and the tail is the other, and `rhoS` maps both endpoints by `rho`. -/
theorem uses_rho (a : Shape) (x y : Node) : Uses (rhoS a) (rho x) (rho y) ↔ Uses a x y := by
  simp only [Uses, rhoS_head, rhoS_tail, map_rho_eq_some, rho_injective.eq_iff]

/-- In `tri s`, the edge between `rho x` and `rho y` is occupied (used by some particle) exactly when the edge between `x` and `y` is occupied, since the particles of `tri s` are the `rho`-rotates of one another. -/
theorem edge_rho (s : Shape) (x y : Node) :
    edgeOccupied (tri s) (rho x) (rho y) ↔ edgeOccupied (tri s) x y :=
  exists_tri_rho s (fun a => Uses a (rho x) (rho y)) (fun a => Uses a x y)
    fun a => uses_rho a x y

/-- If `x` is in the support of `tri s` — occupied by a head, or semi-occupied as the tail of some particle — then `rho x` is also in the support. No hypothesis on the shape `s` is needed beyond membership in `h`; the conclusion follows from `occupiedAt_rho` and `tailAt_rho`. -/
theorem support_rho (s : Shape) (x : Node) (h : x ∈ support (tri s)) :
    rho x ∈ support (tri s) := by
  simp only [support, semiOccupied, Set.mem_ofPred_eq] at h ⊢
  rw [occupiedAt_rho, tailAt_rho]
  exact h

/-- With exterior awareness off (`hx : sig.exterior = false`), the sensed cell at `rho x` equals that at `x` in `tri s`: empty nodes both read `.empty`, and contracted or expanded status is preserved under `rho` by `contractedAt_rho` and `occupiedAt_rho`. -/
theorem cell_rho (sig : Sensing) (hx : sig.exterior = false) (s : Shape) (x : Node) :
    cell sig (tri s) (rho x) = cell sig (tri s) x := by
  unfold cell
  simp only [hx, Bool.false_eq_true, ite_false]
  by_cases h1 : ∃ i, (tri s i).head = x ∧ (tri s i).contracted
  · simp only [(contractedAt_rho s x).2 h1, h1, ↓reduceIte]
  · simp only [mt (contractedAt_rho s x).1 h1, h1, ↓reduceIte]
    by_cases h2 : occupiedAt (tri s) x
    · simp only [(occupiedAt_rho s x).2 h2, h2, ↓reduceIte]
    · simp only [mt (occupiedAt_rho s x).1 h2, h2, ↓reduceIte]

/-! ## Frames rotated by 120°: equal views -/

/-- The frame of particle `i`: rotated by `2 i` (120° per particle), not reflected. -/
def orient (i : Fin 3) : LocalOrientation := ⟨2 * ((i.val : ℕ) : ZMod 6), false⟩

/-- Successing a particle index in `Fin 3` advances its frame rotation by `2` (120 degrees) in `ZMod 6`: `orient i` has rotation `2 * i`, so `orient (i + 1)` has rotation `orient i` plus `2`, including the wrap from `i = 2` back to `0`. -/
theorem orient_succ : ∀ i : Fin 3, (orient (i + 1)).rot = (orient i).rot + 2 := by
  intro i
  fin_cases i <;> decide

/-- For the unflipped frames `orient i`, a local direction `d` maps to the global direction `rot + d`. Hence the successor particle's frame, whose rotation is `2` more by `orient_succ`, sends every local direction `2` steps further globally. -/
theorem toGlobal_succ (i : Fin 3) (d : ZMod 6) :
    (orient (i + 1)).toGlobal d = (orient i).toGlobal d + 2 := by
  have h1 : (orient (i + 1)).flip = false := rfl
  have h0 : (orient i).flip = false := rfl
  simp only [LocalOrientation.toGlobal, h1, h0, Bool.false_eq_true, ite_false, orient_succ]
  ring

/-- The neighbour of the rotated shape `rhoS s` in frame `orient (i + 1)`, in local direction `d`, is the `rho`-image of the neighbour of `s` in frame `orient i`: the head is rotated by `rho` and `rho` sends `dirVec` in direction `toGlobal d` to `dirVec` in direction `toGlobal d + 2`. -/
theorem neighbour_succ (s : Shape) (i : Fin 3) (d : ZMod 6) :
    (rhoS s).neighbour (orient (i + 1)) d = rho (s.neighbour (orient i) d) := by
  simp only [Amp.neighbour, rhoS_head, toGlobal_succ, rho_add, rho0_dirVec]

/-- With exterior awareness off (`hx : sig.exterior = false`), particle `i + 1` in the symmetric configuration `tri s`, viewed from its frame `orient (i + 1)`, sees exactly what particle `i` sees from `orient i`. Its shape is `rhoS` of particle `i`'s shape and its frame is rotated by `2`, so every sensed cell and edge is the `rho`-image of the corresponding one for `i`, and `cell_rho` and `edge_rho` identify them. -/
theorem look_succ (sig : Sensing) (hx : sig.exterior = false) (s : Shape) (i : Fin 3) :
    look sig (tri s) (i + 1) (orient (i + 1)) = look sig (tri s) i (orient i) := by
  have hh : (tri s (i + 1)).head = rho (tri s i).head := by rw [tri_succ]; rfl
  have hf : ∀ X e, rho X + dirVec ((orient (i + 1)).toGlobal e) =
      rho (X + dirVec ((orient i).toGlobal e)) := by
    intro X e; rw [toGlobal_succ, ← rho0_dirVec, rho_add]
  unfold look
  simp only [Amp.neighbour, hh, hf, cell_rho sig hx]
  congr 1
  · funext d; refine decide_eq_decide.2 ?_; simp only [hh, hf]; exact edge_rho _ _ _
  · funext d e; congr 1; refine decide_eq_decide.2 ?_; simp only [hh, hf]; exact edge_rho _ _ _

/-- The image of a decision. -/
def rhoD : Decision → Decision
  | .stay => .stay
  | .toward w => .toward (rho w)

theorem resolve_succ (s : Shape) (i : Fin 3) (a : Action) :
    resolve (rhoS s) (orient (i + 1)) a = rhoD (resolve s (orient i) a) := by
  cases a <;> simp [resolve, rhoD, neighbour_succ]

/-! ## The three Move events of a round keep the symmetry -/

/-- The Move of particle `i` with the decision `a`, on the configuration `c`. -/
noncomputable def mv (c : Fin 3 → Shape) (i : Fin 3) (a : Decision) : Fin 3 → Shape :=
  Function.update c i (moveShape c i a)

theorem upd0 (a b c a' : Shape) : Function.update ![a, b, c] 0 a' = ![a', b, c] := by
  funext i; fin_cases i <;> rfl

theorem upd1 (a b c b' : Shape) : Function.update ![a, b, c] 1 b' = ![a, b', c] := by
  funext i; fin_cases i <;> rfl

theorem upd2 (a b c c' : Shape) : Function.update ![a, b, c] 2 c' = ![a, b, c'] := by
  funext i; fin_cases i <;> rfl

theorem occ3 (a b c : Shape) (x : Node) :
    occupiedAt ![a, b, c] x ↔ a.head = x ∨ b.head = x ∨ c.head = x := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  · rintro (h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

theorem edge3 (a b c : Shape) (x y : Node) :
    edgeOccupied ![a, b, c] x y ↔ Uses a x y ∨ Uses b x y ∨ Uses c x y := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  · rintro (h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

theorem stay_move (c : Fin 3 → Shape) (i : Fin 3) (h : (c i).tail = none) :
    moveShape c i .stay = c i := by
  simp [moveShape, h]

/-- **One round of Moves.** From the symmetric configuration `tri s`, the Moves of particles
0, 1, 2 (in this order) with the decisions `δ`, `rho δ`, `rho² δ` end in a symmetric
configuration; in between, the configuration is unchanged or some particle is expanded. -/
theorem moves3 (s : Shape) (δ : Decision) (hδ : ∀ w, δ = .toward w → lattice.Adj s.head w) :
    ∃ s', mv (mv (mv (tri s) 0 δ) 1 (rhoD δ)) 2 (rhoD (rhoD δ)) = tri s' ∧
      (mv (tri s) 0 δ = tri s ∨ ∃ i, (mv (tri s) 0 δ i).expanded) ∧
      (mv (mv (tri s) 0 δ) 1 (rhoD δ) = tri s ∨
        ∃ i, (mv (mv (tri s) 0 δ) 1 (rhoD δ) i).expanded) := by
  obtain ⟨⟨h1, h2⟩, t⟩ := s
  cases t with
  | some τ =>
    by_cases hocc : occupiedAt (tri ⟨(h1, h2), some τ⟩) τ
    · have e0 : mv (tri ⟨(h1, h2), some τ⟩) 0 δ = tri ⟨(h1, h2), some τ⟩ := by
        unfold mv; rw [contract_blocked _ _ τ _ rfl hocc, Function.update_eq_self]
      have e1 : mv (tri ⟨(h1, h2), some τ⟩) 1 (rhoD δ) = tri ⟨(h1, h2), some τ⟩ := by
        unfold mv
        rw [contract_blocked _ _ (rho τ) _ rfl ((occupiedAt_rho _ _).2 hocc),
          Function.update_eq_self]
      have e2 : mv (tri ⟨(h1, h2), some τ⟩) 2 (rhoD (rhoD δ)) = tri ⟨(h1, h2), some τ⟩ := by
        unfold mv
        rw [contract_blocked _ _ (rho (rho τ)) _ rfl
          ((occupiedAt_rho _ _).2 ((occupiedAt_rho _ _).2 hocc)), Function.update_eq_self]
      exact ⟨_, by rw [e0, e1, e2], Or.inl e0, Or.inl (by rw [e0, e1])⟩
    · obtain ⟨t1, t2⟩ := τ
      have hocc' := fun hh => hocc ((occ3 ⟨(h1, h2), some (t1, t2)⟩ (rhoS ⟨(h1, h2), some (t1, t2)⟩)
        (rhoS (rhoS ⟨(h1, h2), some (t1, t2)⟩)) (t1, t2)).2 hh)
      simp only [rhoS_head, rho, Prod.mk.injEq] at hocc'
      have e0 : mv (tri ⟨(h1, h2), some (t1, t2)⟩) 0 δ =
          ![⟨(t1, t2), none⟩, rhoS ⟨(h1, h2), some (t1, t2)⟩,
            rhoS (rhoS ⟨(h1, h2), some (t1, t2)⟩)] := by
        unfold mv; rw [contract_forced _ _ (t1, t2) _ rfl hocc]; exact upd0 _ _ _ _
      have n1 : ¬ occupiedAt ![⟨(t1, t2), none⟩, rhoS ⟨(h1, h2), some (t1, t2)⟩,
          rhoS (rhoS ⟨(h1, h2), some (t1, t2)⟩)] (rho (t1, t2)) := by
        rw [occ3]
        simp only [rhoS_head, rho, Prod.mk.injEq]
        rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;>
          first
          | omega
          | exact hocc' (Or.inl ⟨by omega, by omega⟩)
          | exact hocc' (Or.inr (Or.inl ⟨by omega, by omega⟩))
      have e1 : mv (mv (tri ⟨(h1, h2), some (t1, t2)⟩) 0 δ) 1 (rhoD δ) =
          ![⟨(t1, t2), none⟩, ⟨rho (t1, t2), none⟩,
            rhoS (rhoS ⟨(h1, h2), some (t1, t2)⟩)] := by
        rw [e0]; unfold mv; rw [contract_forced _ _ (rho (t1, t2)) _ rfl n1]; exact upd1 _ _ _ _
      have n2 : ¬ occupiedAt ![⟨(t1, t2), none⟩, ⟨rho (t1, t2), none⟩,
          rhoS (rhoS ⟨(h1, h2), some (t1, t2)⟩)] (rho (rho (t1, t2))) := by
        rw [occ3]
        simp only [rhoS_head, rho, Prod.mk.injEq]
        rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;>
          first
          | omega
          | exact hocc' (Or.inl ⟨by omega, by omega⟩)
      have e2 : mv (mv (mv (tri ⟨(h1, h2), some (t1, t2)⟩) 0 δ) 1 (rhoD δ)) 2
          (rhoD (rhoD δ)) = tri ⟨(t1, t2), none⟩ := by
        rw [e1]; unfold mv; rw [contract_forced _ _ (rho (rho (t1, t2))) _ rfl n2]
        exact upd2 _ _ _ _
      exact ⟨_, e2, Or.inr ⟨1, by rw [e0]; exact ⟨_, rfl⟩⟩, Or.inr ⟨2, by rw [e1]; exact ⟨_, rfl⟩⟩⟩
  | none =>
    cases δ with
    | stay =>
      have e : ∀ c : Fin 3 → Shape, (∀ i, (c i).tail = none) → mv c 0 .stay = c ∧
          mv c 1 .stay = c ∧ mv c 2 .stay = c := fun c hc =>
        ⟨by unfold mv; rw [stay_move _ _ (hc 0), Function.update_eq_self],
         by unfold mv; rw [stay_move _ _ (hc 1), Function.update_eq_self],
         by unfold mv; rw [stay_move _ _ (hc 2), Function.update_eq_self]⟩
      have hc : ∀ i, (tri ⟨(h1, h2), none⟩ i).tail = none := by
        intro i; fin_cases i <;> rfl
      obtain ⟨a0, a1, a2⟩ := e _ hc
      refine ⟨⟨(h1, h2), none⟩, ?_, Or.inl a0, Or.inl ?_⟩
      · show mv (mv (mv _ 0 .stay) 1 .stay) 2 .stay = _
        rw [a0, a1, a2]
      · show mv (mv _ 0 .stay) 1 .stay = _
        rw [a0, a1]
    | toward w =>
      have hw := hδ w rfl
      obtain ⟨w1, w2⟩ := w
      have m0 : moveShape (tri ⟨(h1, h2), none⟩) 0 (.toward (w1, w2)) = ⟨(h1, h2), some (w1, w2)⟩ := by
        refine expand_on_free_edge _ _ _ rfl hw ?_
        rw [show tri ⟨(h1, h2), none⟩ = ![_, _, _] from rfl, edge3]
        simp [Uses, rhoS]
      have e0 : mv (tri ⟨(h1, h2), none⟩) 0 (.toward (w1, w2)) =
          ![⟨(h1, h2), some (w1, w2)⟩, rhoS ⟨(h1, h2), none⟩, rhoS (rhoS ⟨(h1, h2), none⟩)] := by
        unfold mv; rw [m0]; exact upd0 _ _ _ _
      have m1 : moveShape (![⟨(h1, h2), some (w1, w2)⟩, rhoS ⟨(h1, h2), none⟩,
          rhoS (rhoS ⟨(h1, h2), none⟩)]) 1 (rhoD (.toward (w1, w2))) =
          ⟨rho (h1, h2), some (rho (w1, w2))⟩ := by
        refine expand_on_free_edge _ _ _ rfl (rho_adj hw) ?_
        rw [edge3]
        simp [Uses, rhoS, rho, Prod.ext_iff]
        repeat' apply And.intro
        all_goals (intros; omega)
      have e1 : mv (mv (tri ⟨(h1, h2), none⟩) 0 (.toward (w1, w2))) 1 (rhoD (.toward (w1, w2))) =
          ![⟨(h1, h2), some (w1, w2)⟩, ⟨rho (h1, h2), some (rho (w1, w2))⟩,
            rhoS (rhoS ⟨(h1, h2), none⟩)] := by
        rw [e0]; unfold mv; rw [m1]; exact upd1 _ _ _ _
      have m2 : moveShape (![⟨(h1, h2), some (w1, w2)⟩, ⟨rho (h1, h2), some (rho (w1, w2))⟩,
          rhoS (rhoS ⟨(h1, h2), none⟩)]) 2 (rhoD (rhoD (.toward (w1, w2)))) =
          ⟨rho (rho (h1, h2)), some (rho (rho (w1, w2)))⟩ := by
        refine expand_on_free_edge _ _ _ rfl (rho_adj (rho_adj hw)) ?_
        rw [edge3]
        simp [Uses, rhoS, rho, Prod.ext_iff]
        repeat' apply And.intro
        all_goals (intros; omega)
      have e2 : mv (mv (mv (tri ⟨(h1, h2), none⟩) 0 (.toward (w1, w2))) 1
          (rhoD (.toward (w1, w2)))) 2 (rhoD (rhoD (.toward (w1, w2)))) =
          tri ⟨(h1, h2), some (w1, w2)⟩ := by
        rw [e1]; unfold mv; rw [m2]; exact upd2 _ _ _ _
      exact ⟨_, e2, Or.inr ⟨0, by rw [e0]; exact ⟨_, rfl⟩⟩, Or.inr ⟨0, by rw [e1]; exact ⟨_, rfl⟩⟩⟩

/-! ## The adversary: rotated frames and synchronous rounds -/

/-- The events of a round: three Looks, then the three Moves in the order 0, 1, 2. -/
def evj : ℕ → Event (Fin 3)
  | 0 => .look 0
  | 1 => .look 1
  | 2 => .look 2
  | 3 => .move 0
  | 4 => .move 1
  | _ => .move 2

/-- The synchronous adversary of [Navarra2023Line] Thm 1 (PDF p. 5), with the rotated frames. -/
def triRun : Assemble.Matter.Silbot.Run (Fin 3) := ⟨fun t => evj (t % 6), orient⟩

theorem ev_at (k j : ℕ) (hj : j < 6) : triRun.ev (6 * k + j) = evj j := by
  show evj ((6 * k + j) % 6) = evj j
  rw [show (6 * k + j) % 6 = j by omega]

/-- The sensing of the reading: two hops, no exterior awareness. -/
abbrev sig : Sensing := chiralityLineReading.sensing

theorem sig_exterior : sig.exterior = false := rfl

theorem step_look (st : State (Fin 3)) (P : Program) (o : Fin 3 → LocalOrientation) (i : Fin 3)
    (h : st.pending i = none) :
    st.step P sig o (.look i) = ⟨st.shape, Function.update st.pending i
      (some (resolve (st.shape i) (o i) (P (look sig st.shape i (o i)))))⟩ := by
  simp [State.step, h]

theorem step_move (st : State (Fin 3)) (P : Program) (o : Fin 3 → LocalOrientation) (i : Fin 3)
    (a : Decision) (h : st.pending i = some a) :
    st.step P sig o (.move i) = ⟨mv st.shape i a, Function.update st.pending i none⟩ := by
  simp [State.step, h, mv]

/-- **One round.** From a symmetric configuration with no pending decision, the round ends in
a symmetric configuration with no pending decision; on the way the Looks and Moves are phased,
and every configuration is the start one or has an expanded particle. -/
theorem sym_round (P : Program) (init : Fin 3 → Shape) (k : ℕ) (s : Shape)
    (h0 : triRun.state P sig init (6 * k) = ⟨tri s, fun _ => none⟩) :
    ∃ s', triRun.state P sig init (6 * k + 6) = ⟨tri s', fun _ => none⟩ ∧
      ∀ j < 6, (∀ i, (triRun.ev (6 * k + j) = .look i →
          (triRun.state P sig init (6 * k + j)).pending i = none) ∧
        (triRun.ev (6 * k + j) = .move i →
          (triRun.state P sig init (6 * k + j)).pending i ≠ none)) ∧
        ((triRun.state P sig init (6 * k + j)).shape = tri s ∨
          ∃ i, ((triRun.state P sig init (6 * k + j)).shape i).expanded) := by
  have ho : triRun.orient = orient := rfl
  set δ := resolve s (orient 0) (P (look sig (tri s) 0 (orient 0))) with hδdef
  have look1 : look sig (tri s) 1 (orient 1) = look sig (tri s) 0 (orient 0) :=
    look_succ sig rfl s 0
  have look2 : look sig (tri s) 2 (orient 2) = look sig (tri s) 0 (orient 0) :=
    (look_succ sig rfl s 1).trans look1
  have res1 : resolve (tri s 1) (orient 1) (P (look sig (tri s) 0 (orient 0))) = rhoD δ :=
    resolve_succ s 0 _
  have res2 : resolve (tri s 2) (orient 2) (P (look sig (tri s) 0 (orient 0))) = rhoD (rhoD δ) :=
    (resolve_succ (rhoS s) 1 _).trans (congrArg rhoD res1)
  have hδ : ∀ w, δ = .toward w → lattice.Adj s.head w := by
    intro w hw
    rw [hδdef] at hw
    cases hA : P (look sig (tri s) 0 (orient 0)) with
    | stay => rw [hA] at hw; cases hw
    | expand d =>
      rw [hA] at hw
      simp only [resolve, Decision.toward.injEq] at hw
      rw [← hw]
      exact Amp.neighbour_adj _ _ _
  obtain ⟨s', hc3, hc1, hc2⟩ := moves3 s δ hδ
  have e1 : triRun.state P sig init (6 * k + 1) = ⟨tri s, ![some δ, none, none]⟩ := by
    rw [Run.state_succ, h0, show triRun.ev (6 * k) = .look 0 from ev_at k 0 (by norm_num),
      step_look _ _ _ _ rfl, ho]
    congr 1; funext i; fin_cases i <;> rfl
  have e2 : triRun.state P sig init (6 * k + 2) = ⟨tri s, ![some δ, some (rhoD δ), none]⟩ := by
    rw [Run.state_succ, e1, ev_at k 1 (by norm_num), show evj 1 = .look 1 from rfl,
      step_look _ _ _ _ rfl, ho]
    dsimp only
    rw [look1, res1]
    congr 1; funext i; fin_cases i <;> rfl
  have e3 : triRun.state P sig init (6 * k + 3) =
      ⟨tri s, ![some δ, some (rhoD δ), some (rhoD (rhoD δ))]⟩ := by
    rw [Run.state_succ, e2, ev_at k 2 (by norm_num), show evj 2 = .look 2 from rfl,
      step_look _ _ _ _ rfl, ho]
    dsimp only
    rw [look2, res2]
    congr 1; funext i; fin_cases i <;> rfl
  have e4 : triRun.state P sig init (6 * k + 4) =
      ⟨mv (tri s) 0 δ, ![none, some (rhoD δ), some (rhoD (rhoD δ))]⟩ := by
    rw [Run.state_succ, e3, ev_at k 3 (by norm_num), show evj 3 = .move 0 from rfl,
      step_move _ _ _ _ δ rfl]
    congr 1; funext i; fin_cases i <;> rfl
  have e5 : triRun.state P sig init (6 * k + 5) =
      ⟨mv (mv (tri s) 0 δ) 1 (rhoD δ), ![none, none, some (rhoD (rhoD δ))]⟩ := by
    rw [Run.state_succ, e4, ev_at k 4 (by norm_num), show evj 4 = .move 1 from rfl,
      step_move _ _ _ _ (rhoD δ) rfl]
    congr 1; funext i; fin_cases i <;> rfl
  have e6 : triRun.state P sig init (6 * k + 6) = ⟨tri s', fun _ => none⟩ := by
    rw [Run.state_succ, e5, ev_at k 5 (by norm_num), show evj 5 = .move 2 from rfl,
      step_move _ _ _ _ (rhoD (rhoD δ)) rfl, hc3]
    congr 1; funext i; fin_cases i <;> rfl
  refine ⟨s', e6, fun j hj => ?_⟩
  have hev := ev_at k j hj
  interval_cases j
  · rw [Nat.add_zero] at hev ⊢
    rw [h0, hev, show evj 0 = .look 0 from rfl]
    refine ⟨fun i => ⟨fun _ => rfl, fun h => by cases h⟩, Or.inl rfl⟩
  · rw [e1, hev, show evj 1 = .look 1 from rfl]
    refine ⟨fun i => ⟨fun h => ?_, fun h => by cases h⟩, Or.inl rfl⟩
    cases (Event.look.inj h); rfl
  · rw [e2, hev, show evj 2 = .look 2 from rfl]
    refine ⟨fun i => ⟨fun h => ?_, fun h => by cases h⟩, Or.inl rfl⟩
    cases (Event.look.inj h); rfl
  · rw [e3, hev, show evj 3 = .move 0 from rfl]
    refine ⟨fun i => ⟨fun h => (by cases h), fun h => ?_⟩, Or.inl rfl⟩
    cases (Event.move.inj h); simp
  · rw [e4, hev, show evj 4 = .move 1 from rfl]
    refine ⟨fun i => ⟨fun h => (by cases h), fun h => ?_⟩, hc1⟩
    cases (Event.move.inj h); simp
  · rw [e5, hev, show evj 5 = .move 2 from rfl]
    refine ⟨fun i => ⟨fun h => (by cases h), fun h => ?_⟩, hc2⟩
    cases (Event.move.inj h); simp

/-! ## The start of Figure 2(b) -/

/-- Particle 0 contracted at the origin. -/
def s0 : Shape := ⟨(0, 0), none⟩

/-- **The instance of [Navarra2023Line] Fig. 2(b)** (PDF p. 4): three contracted particles on the
pairwise adjacent nodes `(0,0)`, `(1,0)`, `(0,1)`. -/
abbrev triWorld : Assemble.Matter.MatterInstance :=
  { (Assemble.Matter.lineInstance 3) with
    n := 3
    init := tri s0
    sources := ∅
    colour := fun _ => false }

theorem round_start (P : Program) : ∀ k : ℕ, ∃ s,
    triRun.state P sig (tri s0) (6 * k) = ⟨tri s, fun _ => none⟩
  | 0 => ⟨s0, rfl⟩
  | k + 1 => by
    obtain ⟨s, hs⟩ := round_start P k
    obtain ⟨s', h', _⟩ := sym_round P (tri s0) k s hs
    exact ⟨s', by rw [show 6 * (k + 1) = 6 * k + 6 by ring]; exact h'⟩

theorem at_time (P : Program) (t : ℕ) : ∃ s,
    (∀ i, (triRun.ev t = .look i → (triRun.state P sig (tri s0) t).pending i = none) ∧
        (triRun.ev t = .move i → (triRun.state P sig (tri s0) t).pending i ≠ none)) ∧
      ((triRun.state P sig (tri s0) t).shape = tri s ∨
        ∃ i, ((triRun.state P sig (tri s0) t).shape i).expanded) := by
  obtain ⟨s, hs⟩ := round_start P (t / 6)
  obtain ⟨_, _, h⟩ := sym_round P (tri s0) (t / 6) s hs
  have ht : t = 6 * (t / 6) + t % 6 := by omega
  have := h (t % 6) (Nat.mod_lt _ (by norm_num))
  rw [← ht] at this
  exact ⟨s, this⟩

/-- **No line of three, ever (reach-once form).** At no time of the symmetric run are the three
particles all contracted and aligned along an axis, whatever the program. -/
theorem not_line_of_rho (S : Set Node) (hS : ∀ x ∈ S, rho x ∈ S) (a : Fin 3) (v : Node) :
    S ≠ (· + v) '' (Survey.ShapeFormationAmoebots.axisLine 3 a : Set Node) := by
  intro h
  have mem : ∀ x, x ∈ S ↔ ∃ k : ℕ, k < 3 ∧
      x = ((k : ℤ) * (Survey.ShapeFormationAmoebots.axisVec a).1 + v.1,
        (k : ℤ) * (Survey.ShapeFormationAmoebots.axisVec a).2 + v.2) := by
    intro x
    rw [h]
    simp only [Set.mem_image, Finset.mem_coe, Survey.ShapeFormationAmoebots.axisLine,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  obtain ⟨k1, hk1, e1⟩ := (mem _).1 (hS _ ((mem _).2 ⟨0, by norm_num, rfl⟩))
  obtain ⟨k2, hk2, e2⟩ := (mem _).1 (hS _ ((mem _).2 ⟨1, by norm_num, rfl⟩))
  obtain ⟨v1, v2⟩ := v
  fin_cases a <;>
    simp only [rho, Survey.ShapeFormationAmoebots.axisVec, Prod.mk.injEq] at e1 e2 <;>
    push_cast at e1 e2 <;> omega

theorem never_contracted_aligned (P : Program) (t : ℕ) :
    ¬ ((∀ i, ((triRun.state P sig (tri s0) t).shape i).contracted) ∧
      ∃ a v, support (triRun.state P sig (tri s0) t).shape =
        (· + v) '' (Survey.ShapeFormationAmoebots.axisLine 3 a : Set Node)) := by
  rintro ⟨hc, a, v, hv⟩
  obtain ⟨s, _, hs | ⟨i, x, hx⟩⟩ := at_time P t
  · rw [hs] at hv
    exact not_line_of_rho _ (support_rho s) a v hv
  · have := hc i
    rw [Amp.contracted, hx] at this
    cases this

/-! ## Admission and failure -/

theorem triRun_fair : Fair triRun := by
  intro i t
  have hi := i.isLt
  refine ⟨⟨6 * t + i.val, by omega, ?_⟩, ⟨6 * t + (3 + i.val), by omega, ?_⟩⟩
  · rw [ev_at t _ (by omega)]
    fin_cases i <;> rfl
  · rw [ev_at t _ (by omega)]
    fin_cases i <;> rfl

theorem triRun_admissible (P : Program) : Admissible chiralityLineReading P triWorld triRun := by
  refine ⟨fun _ => rfl, fun t i => ?_, triRun_fair⟩
  obtain ⟨s, h, _⟩ := at_time P t
  exact h i

theorem occupied_triWorld : triWorld.occupied = {(0, 0), (1, 0), (0, 1)} := by
  ext x
  simp only [Assemble.Matter.MatterInstance.occupied, occupiedNodes, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [tri, s0, rhoS, rho, Amp.occupied] at hi <;> simp [hi]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp [tri, s0, Amp.occupied]⟩
    · exact ⟨1, by simp [tri, s0, rhoS, rho, Amp.occupied]⟩
    · exact ⟨2, by simp [tri, s0, rhoS, rho, Amp.occupied]⟩

theorem triangle_connected : ConnectedShape ({(0, 0), (1, 0), (0, 1)} : Set Node) := by
  have hx : ((0, 0) : Node) ∈ ({(0, 0), (1, 0), (0, 1)} : Set Node) := Or.inl rfl
  have reach : ∀ z : ({(0, 0), (1, 0), (0, 1)} : Set Node),
      (induced ({(0, 0), (1, 0), (0, 1)} : Set Node)).Reachable ⟨(0, 0), hx⟩ z := by
    rintro ⟨z, hz⟩
    rcases hz with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr ⟨0, by simp [dirVec]⟩)
    · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr ⟨1, by simp [dirVec]⟩)
  exact SimpleGraph.Connected.mk (preconnected := fun a b => (reach a).symm.trans (reach b))
    (nonempty := ⟨⟨(0, 0), hx⟩⟩)

theorem triWorld_admits (asm : Assumptions) (P : Program) :
    (model asm chiralityLineReading).admits P triWorld := by
  refine ⟨by decide, ?_, ⟨fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
  · show ConnectedShape triWorld.occupied
    rw [occupied_triWorld]; exact triangle_connected
  · fin_cases i <;> trivial
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact ⟨by simp [tri, s0, rhoS, rho], fun x y hu => by simp [Uses, tri, s0, rhoS] at hu⟩
  · fin_cases i <;> rfl

/-- **[Navarra2023Line] Theorem 1** (PDF p. 5): no SILBOT program with common chirality forms a
line from the triangle of Figure 2(b): in the admissible symmetric run, no time succeeds. -/
theorem triangle_not_solves (asm : Assumptions) (P : Program) :
    ¬ (model asm chiralityLineReading).Solves P triWorld := by
  rintro ⟨_, hall⟩
  obtain ⟨T, hT, _⟩ := hall triRun (triRun_admissible P)
  have hT' : lineAt triWorld (fun u => (triRun.state P sig (tri s0) u).shape) T := hT
  obtain ⟨⟨a, v, hv⟩, _, hc⟩ := hT'
  exact never_contracted_aligned P T ⟨fun i => hc T le_rfl i, a, v, hv⟩

/-- No program solves every admitted instance: the generated `QuestionT` over the model. -/
theorem question (asm : Assumptions) :
    QuestionT (model asm chiralityLineReading) .finite .finite .finite .finite :=
  QuestionT.of_forall fun P _ _ =>
    ⟨triWorld, (Covers_finite _ _ _ _).2 (triWorld_admits asm P), triangle_not_solves asm P⟩

/-- **W4, non-vacuity**: the goal is reachable in the same model (one particle, stay program,
every admitted run), so the impossibility does not come from an unreachable goal. -/
theorem goal_nonvacuous (asm : Assumptions) :
    (model asm chiralityLineReading).admits stayProgram singletonWorld ∧
    (model asm chiralityLineReading).Solves stayProgram singletonWorld := by
  obtain ⟨hadm, _, hsol⟩ := line_stay_solves asm
  refine ⟨hadm, ⟨alternating, fun _ => rfl, alternating_admitted _ _ _⟩, fun r hr => ?_⟩
  exact hsol.2 r ⟨fun p q => by rw [Subsingleton.elim p q], hr.2.1, hr.2.2⟩

end MobilityMatters.Survey.ShapeFormationAmoebots.SilbotChiralityImpossible

namespace Claims.shape_formation_amoebots

open MobilityMatters.Survey.ShapeFormationAmoebots.SilbotChiralityImpossible

/-- **Survey optimality `time` = impossible** ([Navarra2023Line] Thm 1, PDF p. 5), at the model. -/
theorem obligation_optimal_time_silbot_chirality_proved :
    obligation_optimal_time_silbot_chirality_at_model :=
  question _

/-- **Survey optimality `moves` = impossible** ([Navarra2023Line] Thm 1, PDF p. 5): the same
`QuestionT`, at the model. -/
theorem obligation_optimal_moves_silbot_chirality_proved :
    obligation_optimal_moves_silbot_chirality_at_model :=
  question _

end Claims.shape_formation_amoebots
