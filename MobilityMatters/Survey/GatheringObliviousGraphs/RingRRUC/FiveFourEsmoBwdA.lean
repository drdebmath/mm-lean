module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay, inner robots step out: I' bwd, pair robots step away

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_esmoBwdA` → PROVED (CONDITIONAL: the move
hypotheses of this case).
Proof piece of hub task #1397 (`fiveFour_endStayMiddleOut`, the 5-ring with one hole, endpoint view
`hole at -1` stays, inner view `hole at -2` steps back to its nearer endpoint), under no multiplicity
detection and round robin.  The other-orientation inner view moves to the other inner node; the pair views step away from the partner.

**The adversary** is order-free (any round-robin order works, here `rrSchedule`).  It tracks the
capped levels `min (count c x) 2`.  Its invariant set (`ebInv`, `ebPat`): relative to some empty node
`y`, either the four other nodes are occupied and one of them holds two or more robots, or the occupied
nodes are a pair and an isolated node (between two holes) where the isolated node holds two or more
robots and the pair is not two single robots.  An endpoint robot takes the frame with the hole behind
it and stays; an inner robot steps to its nearer endpoint or to the other inner node, whichever keeps
the invariant (when it is the last robot of its node); a robot of the pair steps away from its partner;
the isolated robot (whose view `{0, 2, 3}` is not fixed by this case) may stay or move either way, since
its node stays occupied.  Each step keeps the invariant whatever the multiplicities (`eb_abstract`, a
finite check by `decide` over the level vectors, the robot, the frame and whether its node keeps two
robots).  The start is in the set since `k ≥ 5` robots on four nodes put two on one node.  At least two
nodes are always occupied, so the configuration is never gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The invariant pattern of the levels at `y + 1, …, y + 4` (the level at `y` is `0`): four occupied
nodes with a node of two robots, or a pair and an isolated node of two robots, the pair not two singles. -/
def ebPat (l1 l2 l3 l4 : ℕ) : Bool :=
  decide (l1 ≠ 0 ∧ l2 ≠ 0 ∧ l3 ≠ 0 ∧ l4 ≠ 0 ∧ (l1 = 2 ∨ l2 = 2 ∨ l3 = 2 ∨ l4 = 2)) ||
  decide (l2 = 0 ∧ l1 = 2 ∧ l3 ≠ 0 ∧ l4 ≠ 0 ∧ (l3 = 2 ∨ l4 = 2)) ||
  decide (l3 = 0 ∧ l4 = 2 ∧ l1 ≠ 0 ∧ l2 ≠ 0 ∧ (l1 = 2 ∨ l2 = 2))

/-- The invariant on a level function `L : ZMod 5 → ℕ`: some node `y` has level `0` and the levels at `y + 1, …, y + 4` satisfy `ebPat`. -/
abbrev ebInv (L : ZMod 5 → ℕ) : Prop :=
  ∃ y : ZMod 5, L y = 0 ∧ ebPat (L (y + 1)) (L (y + 2)) (L (y + 3)) (L (y + 4)) = true

/-- The levels after the robot at `a0` moves to `d`; `m`: its node held three or more robots. -/
def ebNew (L : ZMod 5 → ℕ) (a0 d : ZMod 5) (m : Bool) (x : ZMod 5) : ℕ :=
  if x = a0 then (if x = d then L x else if L x = 2 then (if m then 2 else 1) else 0)
  else if x = d then min (L x + 1) 2 else L x

/-- The move of a robot at `a0` to `d` is safe for `L`: whatever `m : Bool` says about whether its node held three or more robots, the levels `ebNew L a0 d m` still satisfy `ebInv`. -/
abbrev ebGood (L : ZMod 5 → ℕ) (a0 d : ZMod 5) : Prop := ∀ m : Bool, ebInv (ebNew L a0 d m)

/-- The view of the robot at `a0` with orientation `o` (`sign o` is the direction), read off the levels `L`: at offset `z` it is `0` if the node `a0 + sign o * z` is empty and `1` otherwise (no multiplicity detection). -/
def ebView (L : ZMod 5 → ℕ) (a0 : ZMod 5) (o : Bool) (z : ZMod 5) : ℕ :=
  if L (a0 + sign o * z) = 0 then 0 else 1

/-- The level function on `ZMod 5` with values `a, b, c, d, e` (each in `Fin 3`, so at most `2`) at the nodes `0, 1, 2, 3, 4`; it makes the finite checks decidable. -/
def mkL (a b c d e : Fin 3) (x : ZMod 5) : ℕ :=
  if x = 0 then a.val else if x = 1 then b.val else if x = 2 then c.val else if x = 3 then d.val
  else e.val

/-- The finite property of a level function `L`: if `ebInv L` holds, every robot at a node `a0` with `L a0 ≠ 0` has an orientation `o` under which its view is one of the fixed views (hole at `-1`, hole at `-2`, hole at `2`, the pair views `{0, 1, 3}` and `{0, 2, 4}`) and the move prescribed for that view is `ebGood`, or its view is the free isolated view `{0, 2, 3}` and all three moves (stay, forward, backward) are `ebGood`. -/
abbrev ebCheck (L : ZMod 5 → ℕ) : Prop :=
  ebInv L → ∀ a0 : ZMod 5, L a0 ≠ 0 → ∃ o : Bool,
    ((∀ z, ebView L a0 o z = if z = -1 then 0 else 1) ∧ ebGood L a0 (a0 + sign o * 0)) ∨
    ((∀ z, ebView L a0 o z = if z = -2 then 0 else 1) ∧ ebGood L a0 (a0 + sign o * (-1))) ∨
    ((∀ z, ebView L a0 o z = if z = 2 then 0 else 1) ∧ ebGood L a0 (a0 + sign o * (-1))) ∨
    ((∀ z, ebView L a0 o z = if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧
      ebGood L a0 (a0 + sign o * (-1))) ∨
    ((∀ z, ebView L a0 o z = if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
      ebGood L a0 (a0 + sign o * 1)) ∨
    ((∀ z, ebView L a0 o z = if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ∧
      ebGood L a0 (a0 + sign o * 0) ∧ ebGood L a0 (a0 + sign o * 1) ∧
      ebGood L a0 (a0 + sign o * (-1)))

/-- **The finite check**: every robot of an invariant configuration has a frame whose view is one of
the fixed views (or the free isolated view) and whose move keeps the invariant. -/
private theorem eb_abstract : ∀ a b c d e : Fin 3, ebCheck (mkL a b c d e) := by
  decide

/-- For every level vector `mkL a b c d e` satisfying `ebInv`, there are two distinct nodes `u ≠ v` with nonzero level, so at least two nodes are occupied; proved by `decide`. -/
private theorem eb_abstract2 : ∀ a b c d e : Fin 3, ebInv (mkL a b c d e) →
    ∃ u v : ZMod 5, u ≠ v ∧ mkL a b c d e u ≠ 0 ∧ mkL a b c d e v ≠ 0 := by
  decide

/-- A level function `L` with all values at most `2` equals `mkL` applied to its five values `L 0, …, L 4` (as elements of `Fin 3`), so `L` is covered by the finite checks. -/
private theorem eb_mk (L : ZMod 5 → ℕ) (hL : ∀ x, L x ≤ 2) :
    L = mkL ⟨L 0, by have := hL 0; omega⟩ ⟨L 1, by have := hL 1; omega⟩
      ⟨L 2, by have := hL 2; omega⟩ ⟨L 3, by have := hL 3; omega⟩ ⟨L 4, by have := hL 4; omega⟩ := by
  funext x
  have : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases this x with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `ebCheck L` holds for every level function `L : ZMod 5 → ℕ` with `L x ≤ 2` for all `x`: rewrite `L` as `mkL …` with `eb_mk` and apply `eb_abstract`. -/
private theorem eb_check_all (L : ZMod 5 → ℕ) (hL : ∀ x, L x ≤ 2) : ebCheck L := by
  rw [eb_mk L hL]
  exact eb_abstract _ _ _ _ _

/-- The invariant on a configuration, through its capped levels `min (count c x) 2`. -/
abbrev ebInvC {k : ℕ} (c : Fin k → ZMod 5) : Prop := ebInv (fun x => min (count c x) 2)

/-- With no multiplicity detection, the view `view .none c p o` of a robot at `p` in the configuration `c` equals `ebView` of the capped levels `fun x => min (count c x) 2`. -/
private theorem eb_view {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) (o : Bool) :
    view .none c p o = ebView (fun x => min (count c x) 2) p o := by
  funext z
  simp only [view, cap, ebView]
  split_ifs <;> omega

/-- Counting identity for moving robot `j` to `d`: the number of robots at `x` after `Function.update c j d`, plus `1` if `c j = x`, equals the number before, plus `1` if `d = x`. -/
private theorem eb_count_update {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (d x : ZMod 5) :
    count (Function.update c j d) x + (if c j = x then 1 else 0) =
      count c x + (if d = x then 1 else 0) := by
  simp only [count, Finset.card_filter]
  rw [Fintype.sum_eq_add_sum_compl j,
    Fintype.sum_eq_add_sum_compl j (fun i => if c i = x then 1 else 0)]
  simp only [Function.update_self]
  have h : ∑ i ∈ ({j}ᶜ : Finset (Fin k)), (if Function.update c j d i = x then 1 else 0) =
      ∑ i ∈ ({j}ᶜ : Finset (Fin k)), (if c i = x then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (by simpa using hi)]
  rw [h]
  omega

/-- The node `c j` of robot `j` holds at least one robot, so `0 < count c (c j)`. -/
private theorem eb_count_pos {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) : 0 < count c (c j) :=
  Finset.card_pos.mpr ⟨j, by simp⟩

/-- The capped levels `min (count … x) 2` after robot `j` moves to `d` (`Function.update c j d`) equal `ebNew` applied to the capped levels before, with `a0 = c j` and `m = decide (3 ≤ count c (c j))`, i.e. whether the node of `j` held three or more robots. -/
private theorem eb_new {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (d x : ZMod 5) :
    min (count (Function.update c j d) x) 2 =
      ebNew (fun x => min (count c x) 2) (c j) d (decide (3 ≤ count c (c j))) x := by
  have hcu := eb_count_update c j d x
  have hj := eb_count_pos c j
  unfold ebNew
  dsimp only
  by_cases h1 : x = c j
  · subst h1
    rw [ite_eq_left (rfl : c j = c j)] at hcu ⊢
    by_cases h2 : c j = d
    · rw [ite_eq_left h2]
      rw [ite_eq_left h2.symm] at hcu
      omega
    · rw [ite_eq_right h2]
      rw [ite_eq_right (Ne.symm h2)] at hcu
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
  · rw [ite_eq_right h1]
    rw [ite_eq_right (Ne.symm h1)] at hcu
    by_cases h2 : x = d
    · rw [ite_eq_left h2]
      rw [ite_eq_left h2.symm] at hcu
      omega
    · rw [ite_eq_right h2]
      rw [ite_eq_right (Ne.symm h2)] at hcu
      omega

private theorem eb_step (alg : RingProgram)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move 5 (fun z => if z = 2 then 0 else 1) = .bwd)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) (hc : ebInvC c) :
    ∃ o, ebInvC (Function.update c j (dest .none alg c o j)) := by
  have hpos := eb_count_pos c j
  obtain ⟨o, hcase⟩ := eb_check_all (fun x => min (count c x) 2) (fun x => min_le_right _ _) hc
    (c j) (by show min (count c (c j)) 2 ≠ 0; omega)
  refine ⟨o, ?_⟩
  have hview := eb_view c (c j) o
  have fin (f : ZMod 5 → ℕ) (mv : Move) (δ : ZMod 5)
      (hf : ∀ z, ebView (fun x => min (count c x) 2) (c j) o z = f z)
      (hmv : alg.move 5 f = mv) (hδ : (mv.delta : ZMod 5) = δ)
      (hG : ebGood (fun x => min (count c x) 2) (c j) (c j + sign o * δ)) :
      ebInvC (Function.update c j (dest .none alg c o j)) := by
    have hd : dest .none alg c o j = c j + sign o * δ := by
      have hfv : view .none c (c j) o = f := hview.trans (funext hf)
      simp only [dest, hfv, hmv, hδ]
    rw [hd]
    have h := hG (decide (3 ≤ count c (c j)))
    have he : (fun x => min (count (Function.update c j (c j + sign o * δ)) x) 2) =
        ebNew (fun x => min (count c x) 2) (c j) (c j + sign o * δ) (decide (3 ≤ count c (c j))) :=
      funext (eb_new c j _)
    show ebInv (fun x => min (count (Function.update c j (c j + sign o * δ)) x) 2)
    rw [he]
    exact h
  rcases hcase with ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hf, hG0, hG1, hG2⟩
  · exact fin _ _ _ hf h0 rfl hG
  · exact fin _ _ _ hf h1 rfl hG
  · exact fin _ _ _ hf h2 rfl hG
  · exact fin _ _ _ hf hA1 rfl hG
  · exact fin _ _ _ hf hA2 rfl hG
  · cases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
    | stay => exact fin _ _ _ hf hmv rfl hG0
    | fwd => exact fin _ _ _ hf hmv rfl hG1
    | bwd => exact fin _ _ _ hf hmv rfl hG2

private theorem eb_not_gathered {k : ℕ} (c : Fin k → ZMod 5) (hc : ebInvC c) : ¬ Gathered c := by
  intro hg
  have hL : ∀ x, (fun x => min (count c x) 2) x ≤ 2 := fun x => min_le_right _ _
  have h2 := eb_abstract2 _ _ _ _ _ (by rw [← eb_mk _ hL]; exact hc)
  rw [← eb_mk _ hL] at h2
  obtain ⟨u, v, huv, hu, hv⟩ := h2
  have occ : ∀ x, min (count c x) 2 ≠ 0 → ∃ i, c i = x := by
    intro x hx
    have : 0 < count c x := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp this
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  obtain ⟨i, hi⟩ := occ u hu
  obtain ⟨l, hl⟩ := occ v hv
  have h := hg i l
  rw [hi, hl] at h
  exact huv h

/-- The other-orientation inner view moves to the other inner node; the pair views step away from the partner. -/
theorem fiveFour_esmoBwdA (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) = .bwd)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  obtain ⟨y, hy, hcov⟩ := hc
  have hstart : ebInvC (s alg.robots) := by
    have hne : ∀ a : ZMod 5, a ≠ 0 → y + a ≠ y := fun a ha h =>
      ha (add_left_cancel (h.trans (add_zero y).symm))
    have hocc : ∀ a : ZMod 5, a ≠ 0 → min (count (s alg.robots) (y + a)) 2 ≠ 0 := by
      intro a ha
      obtain ⟨j, hj⟩ := hcov _ (hne a ha)
      have : 0 < count (s alg.robots) (y + a) := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      omega
    have hy0 : count (s alg.robots) y = 0 := by simp [count, hy]
    -- some node holds two robots: otherwise the start injects into the four nodes other than `y`
    have htwo : ∃ x, 2 ≤ count (s alg.robots) x := by
      by_contra hno'
      have hno : ∀ x, count (s alg.robots) x < 2 := fun x => Nat.lt_of_not_le (fun h => hno' ⟨x, h⟩)
      have hinj : Function.Injective (s alg.robots) := by
        intro a b hab
        by_contra hne'
        have hsub : ({a, b} : Finset (Fin alg.robots)) ⊆
            Finset.univ.filter (fun i => s alg.robots i = s alg.robots a) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [hab]
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_pair hne'] at h1
        have h2 := hno (s alg.robots a)
        simp only [count] at h2
        omega
      have hcard : Fintype.card (Fin alg.robots) = Fintype.card (ZMod 5) := by
        have := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin, ZMod.card] at this ⊢
        omega
      obtain ⟨i, hi⟩ :=
        ((Fintype.bijective_iff_injective_and_card (s alg.robots)).mpr ⟨hinj, hcard⟩).2 y
      exact hy i hi
    obtain ⟨x, hx⟩ := htwo
    have hxy : x ≠ y := fun h => by rw [h, hy0] at hx; omega
    have hoff : ∀ a : ZMod 5, a ≠ 0 → a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
    have hxe : x = y + (x - y) := by abel
    refine ⟨y, by show min (count (s alg.robots) y) 2 = 0; rw [hy0]; rfl, ?_⟩
    unfold ebPat
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    refine Or.inl (Or.inl ⟨hocc 1 (by decide), hocc 2 (by decide), hocc 3 (by decide),
      hocc 4 (by decide), ?_⟩)
    rcases hoff (x - y) (sub_ne_zero.mpr hxy) with h | h | h | h <;> rw [h] at hxe <;>
      rw [← hxe] <;> omega
  have hk0 : 0 < alg.robots := by omega
  let active := rrSchedule alg.robots hk0
  let index : ℕ → Fin alg.robots := fun t => ⟨t % alg.robots, Nat.mod_lt t hk0⟩
  let orient (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) : Bool :=
    if h : ebInvC c then Classical.choose (eb_step alg h0 h1 h2 hA1 hA2 c j h) else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (s alg.robots) (fun t c =>
      Function.update c (index t) (dest .none alg c (orient c (index t)) (index t)))
  have hpos (t : ℕ) : pos (t + 1) = Function.update (pos t) (index t)
      (dest .none alg (pos t) (orient (pos t) (index t)) (index t)) := rfl
  have hinv : ∀ t, ebInvC (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      rw [hpos]
      simp only [orient, dite_eq_left ih]
      exact Classical.choose_spec (eb_step alg h0 h1 h2 hA1 hA2 (pos t) (index t) ih)
  have hact (t : ℕ) (j : Fin alg.robots) : j ∈ active t ↔ j = index t :=
    Set.mem_singleton_iff
  have hrr : RoundRobin active := by
    refine ⟨Equiv.refl _, fun t j ht => ?_⟩
    change ({index t} : Set (Fin alg.robots)) = {j}
    rw [show index t = j from Fin.ext ht]
  refine ⟨{
    pos := pos
    active := active
    orient := fun t => orient (pos t)
    start := rfl
    step_active := ?_
    step_idle := ?_
    sched := by
      rw [hs, ho]
      exact ⟨⟨fun t => ⟨index t, rfl⟩, rrSchedule_fair _ hk0⟩, hrr⟩ }, ?_⟩
  · intro t j hj
    have hj' := (hact t j).1 hj
    subst j
    rw [hpos, Function.update_self, hm]
  · intro t j hj
    rw [hpos, Function.update_of_ne (fun e => hj ((hact t j).2 e))]
  · exact not_gathers_of_forall (fun t => eb_not_gathered _ (hinv t))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
