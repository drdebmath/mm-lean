module

public import MobilityMatters.Survey.ShapeFormationAmoebots.Rows.SilbotLine.WRainDefs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# A quiescent, `Rel21`-connected configuration is a line

Hub task #951 (shape-formation-amoebots / silbot-line), split piece 5 (hub task #1984).  The end
of the proof of Theorem 2 of [Navarra2023Line] (PDF pp. 7-8: the final configuration is
contracted, connected and on one line), with the connectivity of piece 2.

Proof: all particles are contracted, so no edge is used: `Pointed` and `Near` are false and
WRain staying means `Upper ∨ ¬Lower` for every particle (`ql_stay`).  Take a particle `i₀` of the
top row in the frame (the largest height `ql_h`, which is `0` on `±E`, `+1` on `NE`, `NW` and
`-1` on `SW`, `SE`).  A particle of the top row sees no `Upper`, so no `Lower`: the nodes `SW`,
`SE`, `SE + E` of it are empty.  Its `Rel21` neighbours in the support are therefore only
`±E` (`ql_step`).  By `Conn21` every node of the support is reached from `i₀` by such steps
(`key`), so the support is `{x₀ + m • E | a ≤ m ≤ b}` with no gap; it has `n` nodes (distinct
heads, `Valid`), so `b + 1 - a = n`, and it is a translate of `axisLine n ax` for the axis `ax`
of the frame's East (up to sign, `ql_translate`).  The same steps are lattice edges, so it is
connected.

| source | statement | status |
|---|---|---|
| Navarra2023Line Thm 2 (end of proof, pp. 7-8): the final configuration is a line | `quiet_line` | PROVED |
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-- The height of a node in the frame `o`: `0` on the frame's East, `1` on its North-West. -/
def ql_h (o : LocalOrientation) (x : Node) : ℤ :=
  ((dirVec (o.toGlobal 0)).1 * (dirVec (o.toGlobal 2)).2 -
      (dirVec (o.toGlobal 0)).2 * (dirVec (o.toGlobal 2)).1) *
    ((dirVec (o.toGlobal 0)).1 * x.2 - (dirVec (o.toGlobal 0)).2 * x.1)

/-- The height ql_h o in the frame o is additive: the height of x + y is the sum of the heights of x and y. -/
private theorem ql_h_add (o : LocalOrientation) (x y : Node) :
    ql_h o (x + y) = ql_h o x + ql_h o y := by
  unfold ql_h; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The height ql_h o in the frame o is homogeneous: scaling a node by k scales its height by k. -/
private theorem ql_h_smul (o : LocalOrientation) (k : ℤ) (x : Node) :
    ql_h o (k • x) = k * ql_h o x := by
  unfold ql_h; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The heights of the six frame directions. -/
private theorem ql_hv (o : LocalOrientation) :
    ql_h o (dirVec (o.toGlobal 0)) = 0 ∧ ql_h o (dirVec (o.toGlobal 1)) = 1 ∧
      ql_h o (dirVec (o.toGlobal 2)) = 1 ∧ ql_h o (dirVec (o.toGlobal 3)) = 0 ∧
      ql_h o (dirVec (o.toGlobal 4)) = -1 ∧ ql_h o (dirVec (o.toGlobal 5)) = -1 := by
  obtain ⟨r, b⟩ := o
  revert r b
  decide

/-- In the frame o, the direction o.toGlobal 3 (west) is the negative of the direction o.toGlobal 0 (east). -/
private theorem ql_west (o : LocalOrientation) :
    dirVec (o.toGlobal 3) = -dirVec (o.toGlobal 0) := by
  obtain ⟨r, b⟩ := o
  revert r b
  decide

/-- The frame map o.toGlobal is surjective onto ZMod 6: every global direction d is the image of some local direction d'. -/
private theorem ql_surj (o : LocalOrientation) (d : ZMod 6) : ∃ d', o.toGlobal d' = d := by
  obtain ⟨r, b⟩ := o
  revert r b d
  decide

/-- Every element of ZMod 6 is one of 0, 1, 2, 3, 4, 5. -/
private theorem ql_six (d : ZMod 6) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
  revert d
  decide

/-- Every global direction d is, up to sign, one of the three axis vectors axisVec ax for some ax : Fin 3. -/
private theorem ql_axis (d : ZMod 6) :
    ∃ ax : Fin 3, dirVec d = axisVec ax ∨ dirVec d = -axisVec ax := by
  revert d
  decide

/-- The vector dirVec d is nonzero: at least one of its coordinates is nonzero. -/
private theorem ql_ne (d : ZMod 6) : (dirVec d).1 ≠ 0 ∨ (dirVec d).2 ≠ 0 := by
  revert d
  decide

/-- When every particle is contracted (hcon), a node x lies in the support of c exactly when x is occupied by some particle (Silbot.occupiedAt c x): with no tails, support membership is head occupancy. -/
private theorem ql_mem_support {n : ℕ} {c : Fin n → Silbot.Shape}
    (hcon : ∀ i, (c i).contracted) (x : Node) :
    x ∈ Silbot.support c ↔ Silbot.occupiedAt c x := by
  constructor
  · rintro (h | ⟨-, i, h⟩)
    · exact h
    · rw [show (c i).tail = none from hcon i] at h
      cases h
  · exact fun h => Or.inl h

/-- When every particle is contracted (hcon), no edge of c is occupied: an occupied edge would require a tail, and every tail is none. -/
private theorem ql_noedge {n : ℕ} {c : Fin n → Silbot.Shape}
    (hcon : ∀ i, (c i).contracted) (x y : Node) : ¬ Silbot.edgeOccupied c x y := by
  rintro ⟨i, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [show (c i).tail = none from hcon i] at h <;> cases h

/-- When every particle is contracted (hcon), the sensed cell at x is occupied (Occ) exactly when x is occupied by some particle (Silbot.occupiedAt c x). -/
private theorem ql_occ {n : ℕ} {c : Fin n → Silbot.Shape}
    (hcon : ∀ i, (c i).contracted) (x : Node) :
    Occ (Silbot.cell Silbot.lineReading.sensing c x) ↔ Silbot.occupiedAt c x := by
  unfold Occ Silbot.cell
  constructor
  · intro h
    by_contra hn
    have h1 : ¬ ∃ i, (c i).head = x ∧ (c i).contracted := fun ⟨i, hi, _⟩ => hn ⟨i, hi⟩
    rw [ite_eq_right h1, ite_eq_right hn] at h
    split_ifs at h <;> rcases h with h | h <;> cases h
  · rintro ⟨i, hi⟩
    exact Or.inl (ite_eq_left ⟨i, hi, hcon i⟩)

/-- The near d cell seen by particle i in orientation o is the sensed cell at the neighbour node (c i).head + dirVec (o.toGlobal d), one step from i in direction d. -/
private theorem ql_near {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o : LocalOrientation)
    (d : ZMod 6) :
    (Silbot.look Silbot.lineReading.sensing c i o).near d =
      Silbot.cell Silbot.lineReading.sensing c ((c i).head + dirVec (o.toGlobal d)) := rfl

/-- The far d e cell seen by particle i in orientation o is the sensed cell at the node (c i).head + dirVec (o.toGlobal d) + dirVec (o.toGlobal e), two steps from i, first in direction d and then in direction e. -/
private theorem ql_far {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o : LocalOrientation)
    (d e : ZMod 6) :
    (Silbot.look Silbot.lineReading.sensing c i o).far d e =
      Silbot.cell Silbot.lineReading.sensing c
        ((c i).head + dirVec (o.toGlobal d) + dirVec (o.toGlobal e)) := rfl

/-- In a quiescent configuration WRain stays everywhere because `Upper ∨ ¬Lower`. -/
private theorem ql_stay {n : ℕ} {c : Fin n → Silbot.Shape} {o : LocalOrientation}
    (hq : Quiet o c) (i : Fin n) :
    UpperV (Silbot.look Silbot.lineReading.sensing c i o) ∨
      ¬ LowerV (Silbot.look Silbot.lineReading.sensing c i o) := by
  have hN : ¬ NearV (Silbot.look Silbot.lineReading.sensing c i o) := by
    rintro ⟨d, -, e, he⟩
    simp [Silbot.look, ql_noedge hq.1] at he
  have hP : ¬ PointedV (Silbot.look Silbot.lineReading.sensing c i o) := by
    rintro ⟨d, hd⟩
    simp [Silbot.look, ql_noedge hq.1] at hd
  have h := hq.2 i
  by_contra hh
  rw [not_or, not_not] at hh
  unfold wrain at h
  rw [ite_eq_right hN, ite_eq_right hP, ite_eq_left hh] at h
  cases h

/-- From a particle of the top row, the `Rel21` steps inside the support go only East or West. -/
private theorem ql_step {n : ℕ} {c : Fin n → Silbot.Shape} {o : LocalOrientation}
    (hq : Quiet o c) (i : Fin n) (hmax : ∀ j, ql_h o (c j).head ≤ ql_h o (c i).head) (y : Node)
    (hy : Silbot.occupiedAt c y) (hr : Rel21 o (c i).head y) :
    y = (c i).head + dirVec (o.toGlobal 0) ∨ y = (c i).head + dirVec (o.toGlobal 3) := by
  have hcon := hq.1
  obtain ⟨hv0, hv1, hv2, hv3, -, hv5⟩ := ql_hv o
  have hab : ∀ z, Silbot.occupiedAt c z → ql_h o z ≤ ql_h o (c i).head := by
    rintro z ⟨j, rfl⟩
    exact hmax j
  have hU : ¬ UpperV (Silbot.look Silbot.lineReading.sensing c i o) := by
    unfold UpperV
    simp only [ql_far, ql_near, ql_occ hcon]
    rintro (h | h | h | h | h) <;>
    · have := hab _ h
      simp only [ql_h_add, hv1, hv2, hv3] at this
      omega
  have hL : ¬ LowerV (Silbot.look Silbot.lineReading.sensing c i o) := (ql_stay hq i).resolve_left hU
  unfold LowerV at hL
  simp only [ql_far, ql_near, ql_occ hcon, not_or] at hL
  obtain ⟨-, -, hL50, hL5, hL4⟩ := hL
  rcases hr with ⟨d, hd⟩ | hd | hd
  · obtain ⟨d', rfl⟩ := ql_surj o d
    rcases ql_six d' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hd
    · exfalso
      have := hab _ hy
      rw [hd, ql_h_add, hv1] at this
      omega
    · exfalso
      have := hab _ hy
      rw [hd, ql_h_add, hv2] at this
      omega
    · exact Or.inr hd
    · rw [hd] at hy
      exact absurd hy hL4
    · rw [hd] at hy
      exact absurd hy hL5
  · unfold eDir seDir at hd
    rw [hd, add_right_comm] at hy
    exact absurd hy hL50
  · exfalso
    have h2 := congrArg (ql_h o) hd
    unfold eDir seDir at h2
    rw [ql_h_add, ql_h_add, hv0, hv5] at h2
    have := hab _ hy
    omega

/-- A set of the nodes `x₀ + m • axisVec ax`, `a ≤ m ≤ b`, with `b + 1 - a = n`, is a translate
of the line `axisLine n ax`. -/
private theorem ql_translate (S : Set Node) (x0 : Node) (ax : Fin 3) (a b : ℤ) (n : ℕ)
    (hab : b + 1 - a = n)
    (hS : ∀ x, x ∈ S ↔ ∃ m, a ≤ m ∧ m ≤ b ∧ x = x0 + m • axisVec ax) :
    Specs.IsTranslateOf S (axisLine n ax : Set Node) := by
  refine ⟨x0 + a • axisVec ax, ?_⟩
  ext x
  rw [hS, Set.mem_image]
  constructor
  · rintro ⟨m, ham, hmb, rfl⟩
    have h : (((m - a).toNat : ℕ) : ℤ) = m - a := Int.toNat_of_nonneg (by omega)
    refine ⟨(((m - a).toNat : ℤ) * (axisVec ax).1, ((m - a).toNat : ℤ) * (axisVec ax).2), ?_, ?_⟩
    · rw [Finset.mem_coe, axisLine, Finset.mem_image]
      exact ⟨(m - a).toNat, Finset.mem_range.2 (by omega), rfl⟩
    · rw [h]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
  · rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_coe, axisLine, Finset.mem_image] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    have hk' := Finset.mem_range.1 hk
    refine ⟨a + k, by omega, by omega, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring

/-- **Quiescent and `Rel21`-connected gives the line**: the support is a translate of a line of
`n` nodes along an axis, and connected. -/
theorem quiet_line {n : ℕ} (hn : 0 < n) (c : Fin n → Silbot.Shape) (hv : Silbot.Valid c)
    (o : LocalOrientation) (hq : Quiet o c) (hc : Conn21 o (Silbot.support c)) :
    (∃ a, Specs.IsTranslateOf (Silbot.support c) (axisLine n a : Set Node)) ∧
      ConnectedShape (Silbot.support c) := by
  have hcon := hq.1
  have hmemS : ∀ x, x ∈ Silbot.support c ↔ Silbot.occupiedAt c x := ql_mem_support hcon
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun j => ql_h o (c j).head) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨hv0, -, -, -, -, -⟩ := ql_hv o
  have hx0 : (c i0).head ∈ Silbot.support c := (hmemS _).2 ⟨i0, rfl⟩
  have key : ∀ y, Relation.ReflTransGen
      (fun a b => a ∈ Silbot.support c ∧ b ∈ Silbot.support c ∧ Rel21 o a b) (c i0).head y →
      ∃ k : ℤ, y = (c i0).head + k • dirVec (o.toGlobal 0) ∧
        (∀ m : ℤ, (0 ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ 0) →
          Silbot.occupiedAt c ((c i0).head + m • dirVec (o.toGlobal 0))) ∧
        ∀ hy : y ∈ Silbot.support c,
          (lattice.induce (Silbot.support c)).Reachable ⟨(c i0).head, hx0⟩ ⟨y, hy⟩ := by
    intro y hy
    induction hy with
    | refl =>
      refine ⟨0, by simp, fun m hm => ?_, fun _ => SimpleGraph.Reachable.refl _⟩
      obtain rfl : m = 0 := by omega
      exact ⟨i0, by simp⟩
    | @tail b d _ hbd ih =>
      obtain ⟨k, hbk, hconv, hreach⟩ := ih
      obtain ⟨hbS, hdS, hrel⟩ := hbd
      obtain ⟨j, hj⟩ := (hmemS b).1 hbS
      have hjk : (c j).head = (c i0).head + k • dirVec (o.toGlobal 0) := hj.trans hbk
      have hmaxj : ∀ j', ql_h o (c j').head ≤ ql_h o (c j).head := by
        intro j'
        rw [hjk, ql_h_add, ql_h_smul, hv0, mul_zero, add_zero]
        exact hi0 j' (Finset.mem_univ _)
      have hrel' : Rel21 o (c j).head d := by rw [hj]; exact hrel
      rcases ql_step hq j hmaxj d ((hmemS d).1 hdS) hrel' with hd | hd
      · have hdk : d = (c i0).head + (k + 1) • dirVec (o.toGlobal 0) := by
          rw [hd, hjk, add_smul, one_smul, add_assoc]
        refine ⟨k + 1, hdk, fun m hm => ?_, fun hy => (hreach hbS).trans
          (SimpleGraph.Adj.reachable ?_)⟩
        · rcases (show m = k + 1 ∨ (0 ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ 0) by omega) with rfl | h
          · rw [← hdk]
            exact (hmemS d).1 hdS
          · exact hconv m h
        · rw [SimpleGraph.induce_adj]
          exact ⟨o.toGlobal 0, show d = b + _ by rw [hd, hj]⟩
      · have hdk : d = (c i0).head + (k - 1) • dirVec (o.toGlobal 0) := by
          rw [hd, hjk, ql_west, sub_smul, one_smul]
          abel
        refine ⟨k - 1, hdk, fun m hm => ?_, fun hy => (hreach hbS).trans
          (SimpleGraph.Adj.reachable ?_)⟩
        · rcases (show m = k - 1 ∨ (0 ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ 0) by omega) with rfl | h
          · rw [← hdk]
            exact (hmemS d).1 hdS
          · exact hconv m h
        · rw [SimpleGraph.induce_adj]
          exact ⟨o.toGlobal 3, show d = b + _ by rw [hd, hj]⟩
  -- the positions of the particles along the frame's East
  have hk : ∀ j, ∃ k : ℤ, (c j).head = (c i0).head + k • dirVec (o.toGlobal 0) ∧
      ∀ m : ℤ, (0 ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ 0) →
        Silbot.occupiedAt c ((c i0).head + m • dirVec (o.toGlobal 0)) := by
    intro j
    obtain ⟨k, h1, h2, -⟩ := key _ (hc _ hx0 _ ((hmemS _).2 ⟨j, rfl⟩))
    exact ⟨k, h1, h2⟩
  choose kf hkf hconv using hk
  obtain ⟨jl, -, hjl⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) kf
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨ju, -, hju⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) kf
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hocc : ∀ x, Silbot.occupiedAt c x ↔
      ∃ m, kf jl ≤ m ∧ m ≤ kf ju ∧ x = (c i0).head + m • dirVec (o.toGlobal 0) := by
    intro x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨kf j, hjl j (Finset.mem_univ _), hju j (Finset.mem_univ _), hkf j⟩
    · rintro ⟨m, h1, h2, rfl⟩
      by_cases h0 : 0 ≤ m
      · exact hconv ju m (Or.inl ⟨h0, h2⟩)
      · exact hconv jl m (Or.inr ⟨h1, by omega⟩)
  -- counting: the interval has `n` points
  have hinj : Function.Injective (fun m : ℤ => (c i0).head + m • dirVec (o.toGlobal 0)) := by
    intro m m' h
    have h' : m • dirVec (o.toGlobal 0) = m' • dirVec (o.toGlobal 0) := add_left_cancel h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    rcases ql_ne (o.toGlobal 0) with hne | hne
    · exact mul_right_cancel₀ hne h1
    · exact mul_right_cancel₀ hne h2
  have hheads : Function.Injective (fun j => (c j).head) := by
    intro j j' h
    by_contra hjj
    exact (hv.2 j j' hjj).1 h
  have himg : (Finset.Icc (kf jl) (kf ju)).image
      (fun m : ℤ => (c i0).head + m • dirVec (o.toGlobal 0)) =
      (Finset.univ : Finset (Fin n)).image (fun j => (c j).head) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact (hocc _).2 ⟨m, h1, h2, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨m, h1, h2, h⟩ := (hocc (c j).head).1 ⟨j, rfl⟩
      exact ⟨m, ⟨h1, h2⟩, h.symm⟩
  have hn' : (Finset.Icc (kf jl) (kf ju)).card = n := by
    rw [← Finset.card_image_of_injective _ hinj, himg,
      Finset.card_image_of_injective _ hheads, Finset.card_univ, Fintype.card_fin]
  rw [Int.card_Icc] at hn'
  have hle : kf jl ≤ kf ju := hjl ju (Finset.mem_univ _)
  have hab : kf ju + 1 - kf jl = n := by
    have h := Int.toNat_of_nonneg (show 0 ≤ kf ju + 1 - kf jl by omega)
    omega
  have hsupp : ∀ x, x ∈ Silbot.support c ↔
      ∃ m, kf jl ≤ m ∧ m ≤ kf ju ∧ x = (c i0).head + m • dirVec (o.toGlobal 0) :=
    fun x => (hmemS x).trans (hocc x)
  refine ⟨?_, ?_⟩
  · obtain ⟨ax, hax | hax⟩ := ql_axis (o.toGlobal 0)
    · refine ⟨ax, ql_translate _ (c i0).head ax (kf jl) (kf ju) n hab ?_⟩
      intro x
      rw [hsupp, hax]
    · refine ⟨ax, ql_translate _ (c i0).head ax (-kf ju) (-kf jl) n (by omega) ?_⟩
      intro x
      rw [hsupp, hax]
      constructor
      · rintro ⟨m, h1, h2, rfl⟩
        exact ⟨-m, by omega, by omega, by rw [smul_neg, neg_smul]⟩
      · rintro ⟨m, h1, h2, rfl⟩
        exact ⟨-m, by omega, by omega, by rw [smul_neg, neg_smul, neg_neg]⟩
  · unfold ConnectedShape induced
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨(c i0).head, hx0⟩, fun w => ?_⟩
    obtain ⟨_, _, _, h⟩ := key w.1 (hc _ hx0 _ w.2)
    exact h w.2

end

end MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain
