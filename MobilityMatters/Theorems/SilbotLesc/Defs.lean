module

public import MobilityMatters.Assemble.Matter.Silbot

@[expose] public section

/-!
# Algorithm LESC over the SILBOT engine: definitions and the view bridge

Hub task #940 (leader-election-amoebots / silbot), split piece "Defs".

[DAngelo2020Silent] Algorithm 1 LESC (p. 207624): a CONTRACTED particle `p` with `G(N1(p))`
connected and whose contracted 2-hop neighbourhood (with `p`) is not a configuration in `5`
(Def. 1, p. 207623: one, two or three mutually adjacent contracted particles) expands along
`(p, q)`: when `N1(p) = {q}` or `{q, r}`, toward `q`; when `N1(p) = {r, q, s}` with `q` central,
toward `q` only if `|N1(r)| > 2`, `|N1(q)| > 3` and `|N1(s)| > 2`. `N1(x)` is the set of
contracted neighbours of `x`. No contraction is ever induced.

* `lesc` is the rule on the SILBOT view (`Silbot.View`, 2-hop sensing `Silbot.leaderReading`):
  `n1` (local directions of the contracted neighbours), `degAt` (contracted neighbours of a
  neighbour, read on `far d e`), `localContracted` (the contracted nodes of the 2-ball in local
  coordinates, the particle at `0`), `locFinal` (they are pairwise adjacent: locally in `5`).
* `targets C p` is the same rule in global coordinates on a set `C` of contracted nodes: the nodes
  toward which `p` may expand under some local orientation (any `q` of an arc `N1` of size one or
  two; the central `q` of an arc of size three that passes the degree test).
* `lesc_decision` (to prove): for a contracted particle and every orientation, the program stays
  iff `targets` is empty, and an expansion goes to a node of `targets`.
* `Good`, `Final`, `StaleTrace`, `Start`, `shapes`, `Cof`: the invariant (the contracted part of
  the paper's "deeply simply connected"), the goal configurations `5`, the abstract stale-view
  trace of the contracted sets, the admitted starts and the contracted sets of a run.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-! ## The rule on the view -/

/-- The local directions of the contracted neighbours. -/
def n1 (v : Silbot.View) : Finset (ZMod 6) :=
  Finset.univ.filter (fun d => v.near d = .contracted)

/-- The number of contracted neighbours of the neighbour in the local direction `d`. -/
def degAt (v : Silbot.View) (d : ZMod 6) : ℕ :=
  (Finset.univ.filter (fun e => v.far d e = .contracted)).card

/-- The contracted nodes of the 2-ball, in local coordinates: the particle at `0`, the
neighbour `d` at `dirVec d`, the node `far d e` at `dirVec d + dirVec e`. -/
def localContracted (v : Silbot.View) : Finset Node :=
  insert 0 (((Finset.univ.filter (fun d => v.near d = .contracted)).image dirVec) ∪
    (((Finset.univ : Finset (ZMod 6 × ZMod 6)).filter
      (fun de => v.far de.1 de.2 = .contracted)).image (fun de => dirVec de.1 + dirVec de.2)))

/-- Locally in `5`: the contracted nodes of the 2-ball (with the particle) are pairwise adjacent. -/
def locFinal (v : Silbot.View) : Prop :=
  ∀ x ∈ localContracted v, ∀ y ∈ localContracted v, x ≠ y → lattice.Adj x y

/-- **Algorithm LESC** ([DAngelo2020Silent] Algorithm 1, p. 207624) as a SILBOT program. -/
def lesc (v : Silbot.View) : Silbot.Action :=
  if locFinal v then .stay
  else if h1 : ∃ d, n1 v = {d} ∨ n1 v = {d, d + 1} then .expand h1.choose
  else if h3 : ∃ d, n1 v = {d - 1, d, d + 1} ∧ 2 < degAt v (d - 1) ∧ 3 < degAt v d ∧
      2 < degAt v (d + 1) then .expand h3.choose
  else .stay

/-! ## The rule in global coordinates -/

/-- The nodes of the contracted particles of a configuration. -/
def contractedSet {ι : Type} (c : ι → Silbot.Shape) : Set Node :=
  {x | ∃ i, (c i).head = x ∧ (c i).contracted}

/-- The contracted neighbours `N1(p)` of `p` in `C`. -/
def N1 (C : Set Node) (p : Node) : Set Node := {x | x ∈ C ∧ lattice.Adj p x}

/-- The nodes within two hops of `p`. -/
def Ball2 (p : Node) : Set Node :=
  {x | x = p ∨ lattice.Adj p x ∨ ∃ y, lattice.Adj p y ∧ lattice.Adj y x}

/-- `p` sees a configuration in `5`: the nodes of `C` within two hops are pairwise adjacent. -/
def LocFinal (C : Set Node) (p : Node) : Prop :=
  ∀ x ∈ C ∩ Ball2 p, ∀ y ∈ C ∩ Ball2 p, x ≠ y → lattice.Adj x y

/-- The number of neighbours of `x` in `C`. -/
def deg (C : Set Node) (x : Node) : ℕ :=
  (Finset.univ.filter (fun d : ZMod 6 => x + dirVec d ∈ C)).card

/-- The nodes toward which LESC lets the contracted `p` expand, under some local orientation. -/
def targets (C : Set Node) (p : Node) : Set Node :=
  {q | p ∈ C ∧ ¬ LocFinal C p ∧
    ((∃ d : ZMod 6, (N1 C p = {p + dirVec d} ∨ N1 C p = {p + dirVec d, p + dirVec (d + 1)}) ∧
        q ∈ N1 C p) ∨
      (∃ d : ZMod 6, N1 C p = {p + dirVec (d - 1), p + dirVec d, p + dirVec (d + 1)} ∧
        q = p + dirVec d ∧ 2 < deg C (p + dirVec (d - 1)) ∧ 3 < deg C q ∧
        2 < deg C (p + dirVec (d + 1))))}

/-- The configurations `5` of [DAngelo2020Silent] Def. 1 on the contracted nodes: nonempty and
pairwise adjacent (hence one, two or three nodes). -/
def Final (C : Set Node) : Prop := C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → lattice.Adj x y

/-- The invariant: the contracted nodes are finite, nonempty and simply connected (the contracted
part of "deeply simply connected", [DAngelo2020Silent] p. 207623). -/
def Good (C : Set Node) : Prop := C.Finite ∧ C.Nonempty ∧ SimplyConnectedShape C

/-- **The abstract stale-view trace** of the contracted sets: each step removes at most one node
`p`, which expands toward `T p = some q`, a target of `p` in the view of an earlier step `s`
(the decision is fixed at the Look, executed at the Move, [DAngelo2020Silent] p. 207621-2);
the expansion is not blocked, i.e. `q` has not expanded toward `p` (the edge is free). -/
def StaleTrace (C : ℕ → Set Node) (T : Node → Option Node) : Prop :=
  ∀ t, C (t + 1) = C t ∨ ∃ p q s, s ≤ t ∧ p ∈ C t ∧ C (t + 1) = C t \ {p} ∧ T p = some q ∧
    q ∈ targets (C s) p ∧ ¬ (q ∉ C t ∧ T q = some p)

/-! ## Runs of LESC -/

/-- The admitted starts of `model_silbot` (`Silbot.model _ Silbot.leaderReading`). -/
def Start (w : MatterInstance) : Prop :=
  0 < w.n ∧ SimplyConnectedShape w.occupied ∧ Silbot.Valid w.init ∧ InitiallyContracted w.init

/-- The configurations of a run of LESC from the start of `w`. -/
def shapes (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : Fin w.n → Silbot.Shape :=
  (r.state lesc Silbot.leaderReading.sensing w.init t).shape

/-- The contracted nodes of a run of LESC at step `t`. -/
def Cof (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : Set Node :=
  contractedSet (shapes w r t)

/-! ## The view bridge (to prove) -/

/-! ### Helpers: readings, orientations and the local-to-global map -/

/-- Adjacency in the lattice is exactly displacement by one direction vector: for nodes `x` and `y`, `lattice.Adj x y` holds iff some direction `d : ZMod 6` satisfies `y = x + dirVec d`. -/
theorem vb_adj_iff (x y : Node) : lattice.Adj x y ↔ ∃ d, y = x + dirVec d := Iff.rfl

/-- Membership in the two-hop ball `Ball2 p` is unfolded: for nodes `p` and `x`, `x ∈ Ball2 p` iff `x = p`, or `x` is adjacent to `p`, or some node `y` is adjacent to `p` and `x` is adjacent to `y`. -/
theorem vb_mem_Ball2 (p x : Node) :
    x ∈ Ball2 p ↔ x = p ∨ lattice.Adj p x ∨ ∃ y, lattice.Adj p y ∧ lattice.Adj y x := Iff.rfl

/-- Membership in `contractedSet c` is unfolded: for a configuration `c : Fin n → Silbot.Shape` and a node `x`, `x ∈ contractedSet c` iff some index `i` has `(c i).head = x` and `(c i).contracted`. -/
theorem vb_mem_contractedSet {n : ℕ} (c : Fin n → Silbot.Shape) (x : Node) :
    x ∈ contractedSet c ↔ ∃ i, (c i).head = x ∧ (c i).contracted := Iff.rfl

/-- Membership in the contracted-neighbour set `N1 C p` is unfolded: for `C : Set Node` and nodes `p` and `x`, `x ∈ N1 C p` iff `x ∈ C` and `lattice.Adj p x`. -/
theorem vb_mem_N1 (C : Set Node) (p x : Node) : x ∈ N1 C p ↔ x ∈ C ∧ lattice.Adj p x := Iff.rfl

/-- The sensing used by `Silbot.leaderReading` is exactly the pair `⟨true, false⟩`. -/
theorem vb_sensing : Silbot.leaderReading.sensing = ⟨true, false⟩ := rfl

/-- A node reads `contracted` iff it is the head of a contracted particle. -/
theorem vb_cell_contracted {n : ℕ} (c : Fin n → Silbot.Shape) (x : Node) :
    Silbot.cell Silbot.leaderReading.sensing c x = .contracted ↔ x ∈ contractedSet c := by
  rw [vb_sensing]
  unfold Silbot.cell
  by_cases h : ∃ i, (c i).head = x ∧ (c i).contracted
  · rw [ite_eq_left h]
    exact ⟨fun _ => (vb_mem_contractedSet c x).2 h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    constructor
    · intro h'
      split_ifs at h'
    · intro h'
      exact absurd ((vb_mem_contractedSet c x).1 h') h

/-- The one-hop reading at local direction `d` is contracted exactly when the corresponding global node is contracted. For a configuration `c : Fin n → Silbot.Shape`, an index `i`, an orientation `o`, and a local direction `d`, the `near d` entry of the view of `i` under `o` equals `.contracted` iff `(c i).head + dirVec (o.toGlobal d) ∈ contractedSet c`. -/
theorem vb_near {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o : LocalOrientation)
    (d : ZMod 6) :
    (Silbot.look Silbot.leaderReading.sensing c i o).near d = .contracted ↔
      (c i).head + dirVec (o.toGlobal d) ∈ contractedSet c :=
  vb_cell_contracted c ((c i).head + dirVec (o.toGlobal d))

/-- The two-hop reading at local directions `d` and `e` is contracted exactly when the corresponding global node is contracted. For a configuration `c : Fin n → Silbot.Shape`, an index `i`, an orientation `o`, and local directions `d` and `e`, the `far d e` entry of the view of `i` under `o` equals `.contracted` iff `(c i).head + dirVec (o.toGlobal d) + dirVec (o.toGlobal e) ∈ contractedSet c`. -/
theorem vb_far {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o : LocalOrientation)
    (d e : ZMod 6) :
    (Silbot.look Silbot.leaderReading.sensing c i o).far d e = .contracted ↔
      (c i).head + dirVec (o.toGlobal d) + dirVec (o.toGlobal e) ∈ contractedSet c := by
  have h : (Silbot.look Silbot.leaderReading.sensing c i o).far d e =
      Silbot.cell Silbot.leaderReading.sensing c
        ((c i).head + dirVec (o.toGlobal d) + dirVec (o.toGlobal e)) := by
    simp only [Silbot.look]
    split
    · rfl
    · rename_i hh
      exact (hh rfl).elim
  rw [h]
  exact vb_cell_contracted c _

/-- For the non-reflecting orientation `⟨r, false⟩`, the global direction of a local direction `i` is `r + i`, where `r` and `i` are directions in `ZMod 6`. -/
theorem vb_toGlobal_false (r i : ZMod 6) : LocalOrientation.toGlobal ⟨r, false⟩ i = r + i := by
  simp [LocalOrientation.toGlobal]

/-- For the reflecting orientation `⟨r, true⟩`, the global direction of a local direction `i` is `r - i`, where `r` and `i` are directions in `ZMod 6`. -/
theorem vb_toGlobal_true (r i : ZMod 6) : LocalOrientation.toGlobal ⟨r, true⟩ i = r - i := by
  simp [LocalOrientation.toGlobal]

/-- The map `o.toGlobal` from local to global directions is injective: for any orientation `o`, distinct local directions have distinct global directions. -/
theorem vb_toGlobal_injective (o : LocalOrientation) : Function.Injective o.toGlobal := by
  intro a b h
  rcases o with ⟨r, _ | _⟩
  · rw [vb_toGlobal_false, vb_toGlobal_false] at h
    exact add_left_cancel h
  · rw [vb_toGlobal_true, vb_toGlobal_true] at h
    exact sub_right_inj.mp h

/-- The map `o.toGlobal` is surjective onto global directions: for any orientation `o` and any global direction `e : ZMod 6`, there is a local direction `d` with `o.toGlobal d = e`. -/
theorem vb_toGlobal_surj (o : LocalOrientation) (e : ZMod 6) : ∃ d, o.toGlobal d = e := by
  rcases o with ⟨r, _ | _⟩
  · exact ⟨e - r, by rw [vb_toGlobal_false]; ring⟩
  · exact ⟨r - e, by rw [vb_toGlobal_true]; ring⟩

/-- Neighbouring local directions go to neighbouring global directions, in the same or in the
reversed order. -/
theorem vb_toGlobal_pm (o : LocalOrientation) (d : ZMod 6) :
    (o.toGlobal (d - 1) = o.toGlobal d - 1 ∧ o.toGlobal (d + 1) = o.toGlobal d + 1) ∨
      (o.toGlobal (d - 1) = o.toGlobal d + 1 ∧ o.toGlobal (d + 1) = o.toGlobal d - 1) := by
  rcases o with ⟨r, _ | _⟩
  · left
    simp only [vb_toGlobal_false]
    constructor <;> ring
  · right
    simp only [vb_toGlobal_true]
    constructor <;> ring

/-- A pair of consecutive local directions maps to a pair of consecutive global directions. For any orientation `o` and local direction `d`, the image of the finset `{d, d + 1}` under `o.toGlobal` is `{d', d' + 1}` for some global direction `d'`. -/
theorem vb_img_pair (o : LocalOrientation) (d : ZMod 6) :
    ∃ d', ({d, d + 1} : Finset (ZMod 6)).image o.toGlobal = {d', d' + 1} := by
  rw [Finset.image_insert, Finset.image_singleton]
  rcases vb_toGlobal_pm o d with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨o.toGlobal d, by rw [h]⟩
  · exact ⟨o.toGlobal d - 1, by rw [h, sub_add_cancel, Finset.pair_comm]⟩

theorem vb_img_triple (o : LocalOrientation) (d : ZMod 6) :
    ({d - 1, d, d + 1} : Finset (ZMod 6)).image o.toGlobal =
      {o.toGlobal d - 1, o.toGlobal d, o.toGlobal d + 1} := by
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  rcases vb_toGlobal_pm o d with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

theorem vb_dirVec_inj : ∀ a b : ZMod 6, dirVec a = dirVec b → a = b := by decide

theorem vb_shift_injective (p : Node) : Function.Injective (fun e : ZMod 6 => p + dirVec e) :=
  fun a b h => vb_dirVec_inj a b (add_left_cancel h)

/-- The linear map of the lattice that sends `dirVec d` to `dirVec (o.toGlobal d)`. -/
def vbPsi (o : LocalOrientation) (x : Node) : Node :=
  (x.1 * (dirVec (o.toGlobal 0)).1 + x.2 * (dirVec (o.toGlobal 1)).1,
    x.1 * (dirVec (o.toGlobal 0)).2 + x.2 * (dirVec (o.toGlobal 1)).2)

theorem vbPsi_dirVec_aux : ∀ (r : ZMod 6) (f : Bool) (d : ZMod 6),
    vbPsi ⟨r, f⟩ (dirVec d) = dirVec (LocalOrientation.toGlobal ⟨r, f⟩ d) := by
  decide

theorem vbPsi_dirVec (o : LocalOrientation) (d : ZMod 6) :
    vbPsi o (dirVec d) = dirVec (o.toGlobal d) := by
  rcases o with ⟨r, f⟩
  exact vbPsi_dirVec_aux r f d

theorem vbPsi_det : ∀ (r : ZMod 6) (f : Bool),
    (dirVec (LocalOrientation.toGlobal ⟨r, f⟩ 0)).1 *
        (dirVec (LocalOrientation.toGlobal ⟨r, f⟩ 1)).2 -
      (dirVec (LocalOrientation.toGlobal ⟨r, f⟩ 0)).2 *
        (dirVec (LocalOrientation.toGlobal ⟨r, f⟩ 1)).1 ≠ 0 := by
  decide

theorem vbPsi_add (o : LocalOrientation) (x y : Node) : vbPsi o (x + y) = vbPsi o x + vbPsi o y := by
  simp only [vbPsi, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem vbPsi_zero (o : LocalOrientation) : vbPsi o 0 = 0 := by
  ext <;> simp [vbPsi]

theorem vbPsi_injective (o : LocalOrientation) : Function.Injective (vbPsi o) := by
  intro x y h
  rcases o with ⟨r, f⟩
  have hdet := vbPsi_det r f
  simp only [vbPsi, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  set U := dirVec (LocalOrientation.toGlobal ⟨r, f⟩ 0) with hU
  set W := dirVec (LocalOrientation.toGlobal ⟨r, f⟩ 1) with hW
  have e1 : (x.1 - y.1) * (U.1 * W.2 - U.2 * W.1) = 0 := by
    linear_combination W.2 * h1 - W.1 * h2
  have e2 : (x.2 - y.2) * (U.1 * W.2 - U.2 * W.1) = 0 := by
    linear_combination U.1 * h2 - U.2 * h1
  have ha : x.1 = y.1 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hdet
  have hb : x.2 = y.2 := by
    rcases mul_eq_zero.mp e2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hdet
  exact Prod.ext ha hb

theorem vbPsi_adj_iff (o : LocalOrientation) (p x y : Node) :
    lattice.Adj (p + vbPsi o x) (p + vbPsi o y) ↔ lattice.Adj x y := by
  rw [vb_adj_iff, vb_adj_iff]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨d, rfl⟩ := vb_toGlobal_surj o e
    refine ⟨d, vbPsi_injective o ?_⟩
    rw [vbPsi_add, vbPsi_dirVec]
    rw [add_assoc] at he
    exact add_left_cancel he
  · rintro ⟨d, rfl⟩
    exact ⟨o.toGlobal d, by rw [vbPsi_add, vbPsi_dirVec, add_assoc]⟩

theorem vb_mem_localContracted (v : Silbot.View) (x : Node) :
    x ∈ localContracted v ↔ x = 0 ∨ (∃ d, v.near d = .contracted ∧ dirVec d = x) ∨
      ∃ d e, v.far d e = .contracted ∧ dirVec d + dirVec e = x := by
  unfold localContracted
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]

/-- The local 2-ball maps into the contracted nodes within two hops. -/
theorem vb_local_mem {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o : LocalOrientation)
    (hi : (c i).contracted) {x : Node}
    (hx : x ∈ localContracted (Silbot.look Silbot.leaderReading.sensing c i o)) :
    (c i).head + vbPsi o x ∈ contractedSet c ∩ Ball2 (c i).head := by
  rcases (vb_mem_localContracted _ x).1 hx with rfl | ⟨d, hd, rfl⟩ | ⟨d, e, hde, rfl⟩
  · rw [vbPsi_zero, add_zero]
    exact Set.mem_inter ((vb_mem_contractedSet c _).2 ⟨i, rfl, hi⟩)
      ((vb_mem_Ball2 _ _).2 (Or.inl rfl))
  · rw [vbPsi_dirVec]
    exact Set.mem_inter ((vb_near c i o d).1 hd)
      ((vb_mem_Ball2 _ _).2 (Or.inr (Or.inl ((vb_adj_iff _ _).2 ⟨o.toGlobal d, rfl⟩))))
  · rw [vbPsi_add, vbPsi_dirVec, vbPsi_dirVec, ← add_assoc]
    exact Set.mem_inter ((vb_far c i o d e).1 hde)
      ((vb_mem_Ball2 _ _).2 (Or.inr (Or.inr ⟨(c i).head + dirVec (o.toGlobal d),
        (vb_adj_iff _ _).2 ⟨o.toGlobal d, rfl⟩, (vb_adj_iff _ _).2 ⟨o.toGlobal e, rfl⟩⟩)))

/-- Every contracted node within two hops comes from the local 2-ball. -/
theorem vb_local_surj {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o : LocalOrientation)
    {y : Node} (hy : y ∈ contractedSet c ∩ Ball2 (c i).head) :
    ∃ x ∈ localContracted (Silbot.look Silbot.leaderReading.sensing c i o),
      (c i).head + vbPsi o x = y := by
  obtain ⟨hyC, hyB⟩ := hy
  rcases (vb_mem_Ball2 _ _).1 hyB with rfl | hadj | ⟨z, hz, hzy⟩
  · exact ⟨0, (vb_mem_localContracted _ _).2 (Or.inl rfl), by rw [vbPsi_zero, add_zero]⟩
  · obtain ⟨e, rfl⟩ := (vb_adj_iff _ _).1 hadj
    obtain ⟨d, rfl⟩ := vb_toGlobal_surj o e
    refine ⟨dirVec d, (vb_mem_localContracted _ _).2
      (Or.inr (Or.inl ⟨d, (vb_near c i o d).2 hyC, rfl⟩)), ?_⟩
    rw [vbPsi_dirVec]
  · obtain ⟨e1, rfl⟩ := (vb_adj_iff _ _).1 hz
    obtain ⟨e2, rfl⟩ := (vb_adj_iff _ _).1 hzy
    obtain ⟨d1, rfl⟩ := vb_toGlobal_surj o e1
    obtain ⟨d2, rfl⟩ := vb_toGlobal_surj o e2
    refine ⟨dirVec d1 + dirVec d2, (vb_mem_localContracted _ _).2
      (Or.inr (Or.inr ⟨d1, d2, (vb_far c i o d1 d2).2 hyC, rfl⟩)), ?_⟩
    rw [vbPsi_add, vbPsi_dirVec, vbPsi_dirVec, add_assoc]

/-- `locFinal` on the view is `LocFinal` in global coordinates. -/
theorem vb_locFinal_iff {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o : LocalOrientation)
    (hi : (c i).contracted) :
    locFinal (Silbot.look Silbot.leaderReading.sensing c i o) ↔
      LocFinal (contractedSet c) (c i).head := by
  constructor
  · intro h y1 hy1 y2 hy2 hne
    obtain ⟨x1, hx1, rfl⟩ := vb_local_surj c i o hy1
    obtain ⟨x2, hx2, rfl⟩ := vb_local_surj c i o hy2
    exact (vbPsi_adj_iff o _ x1 x2).2 (h x1 hx1 x2 hx2 fun e => hne (by rw [e]))
  · intro h x1 hx1 x2 hx2 hne
    exact (vbPsi_adj_iff o _ x1 x2).1 (h _ (vb_local_mem c i o hi hx1) _
      (vb_local_mem c i o hi hx2) fun e => hne (vbPsi_injective o (add_left_cancel e)))

/-- The global directions of the contracted neighbours of `p`. -/
def vbT (C : Set Node) (p : Node) : Finset (ZMod 6) :=
  Finset.univ.filter (fun e => p + dirVec e ∈ C)

theorem vb_N1_eq (C : Set Node) (p : Node) :
    N1 C p = (fun e => p + dirVec e) '' (vbT C p : Set (ZMod 6)) := by
  ext x
  rw [Set.mem_image, vb_mem_N1]
  constructor
  · rintro ⟨hx, hadj⟩
    obtain ⟨d, rfl⟩ := (vb_adj_iff _ _).1 hadj
    exact ⟨d, by simpa [vbT] using hx, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨by simpa [vbT] using hd, (vb_adj_iff _ _).2 ⟨d, rfl⟩⟩

theorem vb_T_eq {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o : LocalOrientation) :
    vbT (contractedSet c) (c i).head =
      (n1 (Silbot.look Silbot.leaderReading.sensing c i o)).image o.toGlobal := by
  ext e
  simp only [vbT, n1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro he
    obtain ⟨d, rfl⟩ := vb_toGlobal_surj o e
    exact ⟨d, (vb_near c i o d).2 he, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact (vb_near c i o d).1 hd

theorem vb_degAt_eq {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o : LocalOrientation)
    (d : ZMod 6) :
    degAt (Silbot.look Silbot.leaderReading.sensing c i o) d =
      deg (contractedSet c) ((c i).head + dirVec (o.toGlobal d)) := by
  unfold degAt deg
  refine Finset.card_bij (fun e _ => o.toGlobal e) ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (vb_far c i o d e).1 (Finset.mem_filter.1 he).2⟩
  · intro a _ b _ h
    exact vb_toGlobal_injective o h
  · intro b hb
    obtain ⟨a, rfl⟩ := vb_toGlobal_surj o b
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (vb_far c i o d a).2 (Finset.mem_filter.1 hb).2⟩, rfl⟩

/-- The decision of LESC on an abstract view, given the bridge facts. -/
theorem vb_decision_core (V : Silbot.View) (C : Set Node) (p : Node) (o : LocalOrientation)
    (hpC : p ∈ C) (hloc : locFinal V ↔ LocFinal C p)
    (hT : vbT C p = (n1 V).image o.toGlobal)
    (hdeg : ∀ d, degAt V d = deg C (p + dirVec (o.toGlobal d))) :
    (lesc V = .stay ↔ targets C p = ∅) ∧
      ∀ d, lesc V = .expand d → p + dirVec (o.toGlobal d) ∈ targets C p := by
  have hinj : Function.Injective (Finset.image o.toGlobal) :=
    Finset.image_injective (vb_toGlobal_injective o)
  have himg : ∀ X Y : Finset (ZMod 6), (fun e => p + dirVec e) '' (X : Set (ZMod 6)) =
      (fun e => p + dirVec e) '' (Y : Set (ZMod 6)) → X = Y := fun X Y h =>
    Finset.coe_inj.1 (Set.image_injective.2 (vb_shift_injective p) h)
  have hA : ∀ d', (vbT C p = {d'} ∨ vbT C p = {d', d' + 1}) → ∀ e ∈ vbT C p,
      ¬ LocFinal C p → p + dirVec e ∈ targets C p := by
    intro d' hd' e he hnot
    simp only [targets, Set.mem_ofPred_eq]
    refine ⟨hpC, hnot, Or.inl ⟨d', ?_, ?_⟩⟩
    · rcases hd' with h | h
      · left
        rw [vb_N1_eq, h]
        simp
      · right
        rw [vb_N1_eq, h]
        simp [Set.image_insert_eq]
    · rw [vb_N1_eq]
      exact Set.mem_image_of_mem _ (Finset.mem_coe.2 he)
  have hB : ∀ d', vbT C p = {d' - 1, d', d' + 1} → 2 < deg C (p + dirVec (d' - 1)) →
      3 < deg C (p + dirVec d') → 2 < deg C (p + dirVec (d' + 1)) → ¬ LocFinal C p →
      p + dirVec d' ∈ targets C p := by
    intro d' h ha hb hc hnot
    simp only [targets, Set.mem_ofPred_eq]
    exact ⟨hpC, hnot, Or.inr ⟨d', by rw [vb_N1_eq, h]; simp [Set.image_insert_eq], rfl, ha, hb, hc⟩⟩
  have hrev : ∀ q ∈ targets C p, ¬ LocFinal C p ∧
      ((∃ d', vbT C p = {d'} ∨ vbT C p = {d', d' + 1}) ∨
        ∃ d', vbT C p = {d' - 1, d', d' + 1} ∧ 2 < deg C (p + dirVec (d' - 1)) ∧
          3 < deg C (p + dirVec d') ∧ 2 < deg C (p + dirVec (d' + 1))) := by
    intro q hq
    simp only [targets, Set.mem_ofPred_eq] at hq
    obtain ⟨_, hnot, ⟨d', hd', _⟩ | ⟨d', hd', rfl, ha, hb, hc⟩⟩ := hq
    · refine ⟨hnot, Or.inl ⟨d', ?_⟩⟩
      rcases hd' with h | h
      · left
        exact himg _ _ (by rw [← vb_N1_eq C p, h]; simp)
      · right
        exact himg _ _ (by rw [← vb_N1_eq C p, h]; simp [Set.image_insert_eq])
    · exact ⟨hnot, Or.inr ⟨d', himg _ _ (by rw [← vb_N1_eq C p, hd']; simp [Set.image_insert_eq]),
        ha, hb, hc⟩⟩
  have K1 : ∀ d, (n1 V = {d} ∨ n1 V = {d, d + 1}) → ¬ LocFinal C p →
      p + dirVec (o.toGlobal d) ∈ targets C p := by
    intro d hd hnot
    have hmem : o.toGlobal d ∈ vbT C p := by
      rw [hT]
      apply Finset.mem_image_of_mem
      rcases hd with h | h <;> rw [h] <;> simp
    rcases hd with h | h
    · exact hA (o.toGlobal d) (Or.inl (by rw [hT, h, Finset.image_singleton])) _ hmem hnot
    · obtain ⟨d', e⟩ := vb_img_pair o d
      exact hA d' (Or.inr (by rw [hT, h, e])) _ hmem hnot
  have K3 : ∀ d, n1 V = {d - 1, d, d + 1} → 2 < degAt V (d - 1) → 3 < degAt V d →
      2 < degAt V (d + 1) → ¬ LocFinal C p → p + dirVec (o.toGlobal d) ∈ targets C p := by
    intro d h ha hb hc hnot
    rw [hdeg] at ha
    rw [hdeg] at hb
    rw [hdeg] at hc
    refine hB (o.toGlobal d) (by rw [hT, h, vb_img_triple]) ?_ hb ?_ hnot
    · rcases vb_toGlobal_pm o d with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rwa [e1] at ha
      · rwa [e2] at hc
    · rcases vb_toGlobal_pm o d with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rwa [e2] at hc
      · rwa [e1] at ha
  have K0 : (¬ ∃ d, n1 V = {d} ∨ n1 V = {d, d + 1}) →
      (¬ ∃ d, n1 V = {d - 1, d, d + 1} ∧ 2 < degAt V (d - 1) ∧ 3 < degAt V d ∧
        2 < degAt V (d + 1)) → targets C p = ∅ := by
    intro n1h n3h
    ext q
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hq
    obtain ⟨_, h | ⟨d', hd', ha, hb, hc⟩⟩ := hrev q hq
    · obtain ⟨d', hd'⟩ := h
      obtain ⟨d, rfl⟩ := vb_toGlobal_surj o d'
      rcases hd' with h | h
      · exact n1h ⟨d, Or.inl (hinj (by rw [← hT, h, Finset.image_singleton]))⟩
      · rcases vb_toGlobal_pm o d with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact n1h ⟨d, Or.inr (hinj (by
            rw [← hT, h, Finset.image_insert, Finset.image_singleton, e2]))⟩
        · refine n1h ⟨d - 1, Or.inr (hinj ?_)⟩
          rw [← hT, h, sub_add_cancel, Finset.image_insert, Finset.image_singleton, e1,
            Finset.pair_comm]
    · obtain ⟨d, rfl⟩ := vb_toGlobal_surj o d'
      refine n3h ⟨d, hinj (by rw [← hT, hd', vb_img_triple]), ?_, ?_, ?_⟩
      · rw [hdeg]
        rcases vb_toGlobal_pm o d with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] <;> assumption
      · rw [hdeg]
        exact hb
      · rw [hdeg]
        rcases vb_toGlobal_pm o d with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> assumption
  have hne : ∀ x, x ∈ targets C p → ¬ targets C p = ∅ := fun x hx hE => by
    rw [hE] at hx
    exact (Set.mem_empty_iff_false x).1 hx
  by_cases hL : locFinal V
  · have hs : lesc V = .stay := by
      unfold lesc
      rw [ite_eq_left hL]
    refine ⟨⟨fun _ => ?_, fun _ => hs⟩, fun d hd => ?_⟩
    · ext q
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hq
      exact (hrev q hq).1 (hloc.1 hL)
    · rw [hs] at hd
      cases hd
  have hnot : ¬ LocFinal C p := fun h => hL (hloc.2 h)
  by_cases h1 : ∃ d, n1 V = {d} ∨ n1 V = {d, d + 1}
  · have hs : lesc V = .expand h1.choose := by
      unfold lesc
      rw [ite_eq_right hL, dite_eq_left h1]
    have hm := K1 _ h1.choose_spec hnot
    refine ⟨⟨fun h => ?_, fun h => absurd h (hne _ hm)⟩, fun d hd => ?_⟩
    · rw [hs] at h
      cases h
    · rw [hs] at hd
      cases hd
      exact hm
  by_cases h3 : ∃ d, n1 V = {d - 1, d, d + 1} ∧ 2 < degAt V (d - 1) ∧ 3 < degAt V d ∧
      2 < degAt V (d + 1)
  · have hs : lesc V = .expand h3.choose := by
      unfold lesc
      rw [ite_eq_right hL, dite_eq_right h1, dite_eq_left h3]
    obtain ⟨e0, ea, eb, ec⟩ := h3.choose_spec
    have hm := K3 _ e0 ea eb ec hnot
    refine ⟨⟨fun h => ?_, fun h => absurd h (hne _ hm)⟩, fun d hd => ?_⟩
    · rw [hs] at h
      cases h
    · rw [hs] at hd
      cases hd
      exact hm
  · have hs : lesc V = .stay := by
      unfold lesc
      rw [ite_eq_right hL, dite_eq_right h1, dite_eq_right h3]
    refine ⟨⟨fun _ => K0 h1 h3, fun _ => hs⟩, fun d hd => ?_⟩
    rw [hs] at hd
    cases hd


/-- **The program computes the global rule**: for a contracted particle and every local
orientation, LESC stays iff `targets` is empty, and an expansion goes to a node of `targets`. -/
theorem lesc_decision {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o : LocalOrientation)
    (hi : (c i).contracted) :
    (Silbot.resolve (c i) o (lesc (Silbot.look Silbot.leaderReading.sensing c i o)) =
        Silbot.Decision.stay ↔ targets (contractedSet c) (c i).head = ∅) ∧
    ∀ q, Silbot.resolve (c i) o (lesc (Silbot.look Silbot.leaderReading.sensing c i o)) =
        Silbot.Decision.toward q → q ∈ targets (contractedSet c) (c i).head := by
  obtain ⟨h1, h2⟩ := vb_decision_core _ _ _ o ((vb_mem_contractedSet c _).2 ⟨i, rfl, hi⟩)
    (vb_locFinal_iff c i o hi) (vb_T_eq c i o) (vb_degAt_eq c i o)
  constructor
  · rw [← h1]
    generalize lesc (Silbot.look Silbot.leaderReading.sensing c i o) = a
    cases a <;> simp [Silbot.resolve]
  · intro q hq
    cases ha : lesc (Silbot.look Silbot.leaderReading.sensing c i o) with
    | stay =>
      rw [ha] at hq
      simp [Silbot.resolve] at hq
    | expand d =>
      rw [ha] at hq
      simp only [Silbot.resolve, Silbot.Decision.toward.injEq] at hq
      subst hq
      exact h2 d ha

end

end MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc
