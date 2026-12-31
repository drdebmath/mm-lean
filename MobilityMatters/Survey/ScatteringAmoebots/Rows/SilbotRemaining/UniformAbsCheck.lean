module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbstract

@[expose] public section

/-!
# The uniform SILBOT candidate: a checkable certificate for the abstract graph (hub #3156 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #3156 split, framework | `graphOK_of_explore`, `start_mem`, `calm_graphOK` | PROVED |

`GraphOK o h0` collects the three properties of the abstract Reserve/Commit graph from the
start `⟨h0, no targets⟩` (#3156: `reach_good`, `reach_rank`, `reach_sink_settled`).
`explore o n a` is a Boolean tree search of depth `n` through the successors `succs o a`:
it checks `Good` at every node and `Settled` at every node without successors.
`startPairs` lists the interacting starts with `h0 0 = 0` (heads 1 and 2 in a box of radius 3).
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
open MobilityMatters.Assemble.Matter MobilityMatters.Matter

/-- The abstract graph from the start `⟨h0, no targets⟩`: every reachable state is good, a
strict rank decreases along every reachable step, and every reachable sink is settled. -/
def GraphOK (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node) : Prop :=
  (∀ a, Relation.ReflTransGen (AStep o) ⟨h0, fun _ => none⟩ a → Good a) ∧
  (∃ rank : AState (Fin 3) → ℕ, ∀ a b,
    Relation.ReflTransGen (AStep o) ⟨h0, fun _ => none⟩ a → AStep o a b → rank b < rank a) ∧
  (∀ a, Relation.ReflTransGen (AStep o) ⟨h0, fun _ => none⟩ a → (∀ b, ¬ AStep o a b) →
    Settled a)

/-- The hypotheses of #3156 on a start: distinct heads, and the third particle is within
distance two of every adjacent pair. -/
def Start (h0 : Fin 3 → Node) : Prop :=
  (∀ i j, i ≠ j → h0 i ≠ h0 j) ∧
  ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → lattice.Adj (h0 i) (h0 j) →
    ∃ x ∈ [h0 i, h0 j], lattice.Adj (h0 k) x ∨ ∃ z, lattice.Adj (h0 k) z ∧ lattice.Adj z x

/-- A start with an adjacent pair. -/
def Interacting (h0 : Fin 3 → Node) : Prop := ∃ i j, i ≠ j ∧ lattice.Adj (h0 i) (h0 j)

/-- Boolean adjacency. -/
def adjB (x y : Node) : Bool := decide (∃ d : ZMod 6, y = x + dirVec d)

/-- The abstract successors: a commit of every reserved particle, a reservation of every
unreserved particle whose decision at the current heads is an expansion. -/
def succs (o : Fin 3 → LocalOrientation) (a : AState (Fin 3)) : List (AState (Fin 3)) :=
  (List.finRange 3).flatMap fun i =>
    match a.target i with
    | some x => [⟨Function.update a.head i x, Function.update a.target i none⟩]
    | none =>
      match SilbotUniformGeometry.program (aview (o i) a.head i) with
      | .expand d =>
        [⟨a.head, Function.update a.target i (some (a.head i + dirVec ((o i).toGlobal d)))⟩]
      | .stay => []

/-- Boolean `Good`. -/
def goodB (a : AState (Fin 3)) : Bool :=
  decide (∀ i j : Fin 3, i ≠ j → a.head i ≠ a.head j) &&
  (List.finRange 3).all fun i =>
    match a.target i with
    | none => true
    | some x => adjB (a.head i) x && decide (∀ j : Fin 3, a.head j ≠ x) &&
        decide (∀ j : Fin 3, j ≠ i → a.target j ≠ some x)

/-- Boolean `Settled`. -/
def settledB (a : AState (Fin 3)) : Bool :=
  decide (∀ i : Fin 3, a.target i = none) &&
    decide (∀ i j : Fin 3, adjB (a.head i) (a.head j) = false)

/-- Tree search of depth `n`: every node is good, every leaf is settled, every path has
fewer than `n` steps. -/
def explore (o : Fin 3 → LocalOrientation) : ℕ → AState (Fin 3) → Bool
  | 0, _ => false
  | n + 1, a => goodB a &&
      (if (succs o a).isEmpty then settledB a else (succs o a).all (explore o n))

/-- The nodes with both coordinates in `[-3, 3]`. -/
def box : List Node :=
  (List.range 7).flatMap fun x => (List.range 7).map fun y => ((x : ℤ) - 3, (y : ℤ) - 3)

/-- Boolean `Start ∧ Interacting`. -/
def startB (h : Fin 3 → Node) : Bool :=
  decide (∀ i j : Fin 3, i ≠ j → h i ≠ h j) &&
  decide (∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → adjB (h i) (h j) = true →
    ∃ x ∈ [h i, h j], adjB (h k) x = true ∨ ∃ d : ZMod 6, adjB (h k + dirVec d) x = true) &&
  decide (∃ i j : Fin 3, i ≠ j ∧ adjB (h i) (h j) = true)

/-- The interacting starts with `h0 0 = 0`, as the pair `(h0 1, h0 2)`. -/
def startPairs : List (Node × Node) :=
  (box.flatMap fun p => box.map fun q => (p, q)).filter fun pq => startB ![0, pq.1, pq.2]

/-- The ten frame pairs of particles 1 and 2 once particle 0 has frame `⟨0, false⟩`
(rotations up to 2, particles 1 and 2 up to exchange). -/
def frameCases : List (LocalOrientation × LocalOrientation) :=
  [(⟨0, false⟩, ⟨0, false⟩), (⟨0, false⟩, ⟨0, true⟩), (⟨0, false⟩, ⟨1, false⟩),
   (⟨0, false⟩, ⟨1, true⟩), (⟨0, true⟩, ⟨0, true⟩), (⟨0, true⟩, ⟨1, false⟩),
   (⟨0, true⟩, ⟨1, true⟩), (⟨1, false⟩, ⟨1, false⟩), (⟨1, false⟩, ⟨1, true⟩),
   (⟨1, true⟩, ⟨1, true⟩)]

/-- The Boolean adjacency test `adjB` agrees with the lattice relation `lattice.Adj`. Used to turn the Boolean checkers (`goodB`, `settledB`, `startB`) into statements about `Good`, `Settled` and `Start`. -/
theorem adjB_iff (x y : Node) : adjB x y = true ↔ lattice.Adj x y := by
  simp only [adjB, decide_eq_true_eq]
  rfl

/-- The abstract step relation `AStep o` is exactly membership in the successor list `succs o a`: a reserve for an unreserved particle whose decision is an expansion, or a commit for a reserved particle. This lets the Boolean tree search `explore` speak about reachability. -/
theorem mem_succs (o : Fin 3 → LocalOrientation) (a b : AState (Fin 3)) :
    AStep o a b ↔ b ∈ succs o a := by
  unfold succs
  rw [List.mem_flatMap]
  constructor
  · intro h
    cases h with
    | reserve i d hfree hdec =>
      exact ⟨i, List.mem_finRange i, by simp only [hfree, hdec, List.mem_singleton]⟩
    | commit i x hx =>
      exact ⟨i, List.mem_finRange i, by simp only [hx, List.mem_singleton]⟩
  · rintro ⟨i, -, hb⟩
    rcases ht : a.target i with _ | x
    · rw [ht] at hb
      rcases hp : SilbotUniformGeometry.program (aview (o i) a.head i) with _ | d
      · rw [hp] at hb
        simp at hb
      · rw [hp, List.mem_singleton] at hb
        subst hb
        exact AStep.reserve a i d ht hp
    · rw [ht, List.mem_singleton] at hb
      subst hb
      exact AStep.commit a i x ht

/-- Soundness of `goodB`: a state accepted by the Boolean test is `Good` (distinct heads; each target adjacent to its head, free of heads, and not shared with another target). -/
theorem good_of_goodB {a : AState (Fin 3)} (h : goodB a = true) : Good a := by
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hd, ht⟩ := h
  refine ⟨hd, fun i x hx => ?_⟩
  have := ht i (List.mem_finRange i)
  rw [hx] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq, adjB_iff] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- Soundness of `settledB`: a state accepted by the Boolean test is `Settled` (no targets, and no two heads adjacent). -/
theorem settled_of_settledB {a : AState (Fin 3)} (h : settledB a = true) : Settled a := by
  simp only [settledB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun i j hij => ?_⟩
  rw [← adjB_iff, h.2 i j] at hij
  exact Bool.false_ne_true hij

/-- Unfolds a successful search of depth `n + 1` at `a`: the state is good, a state without successors is settled, and every successor is explored successfully at depth `n`. Used by `reach_explore` and `graphOK_of_explore` to propagate `explore` along steps. -/
theorem explore_succ {o : Fin 3 → LocalOrientation} {n : ℕ} {a : AState (Fin 3)}
    (h : explore o (n + 1) a = true) :
    goodB a = true ∧ (succs o a = [] → settledB a = true) ∧
      ∀ b ∈ succs o a, explore o n b = true := by
  rw [explore, Bool.and_eq_true] at h
  obtain ⟨hg, hr⟩ := h
  refine ⟨hg, fun he => ?_, fun b hb => ?_⟩
  · simpa [he] using hr
  · have hne : (succs o a).isEmpty = false := by
      cases hl : succs o a with
      | nil => rw [hl] at hb; simp at hb
      | cons _ _ => rfl
    rw [hne] at hr
    exact List.all_eq_true.1 hr b hb

theorem explore_zero (o : Fin 3 → LocalOrientation) (a : AState (Fin 3)) :
    explore o 0 a = false := rfl

theorem reach_explore {o : Fin 3 → LocalOrientation} {s a : AState (Fin 3)} {n : ℕ}
    (h : explore o n s = true) (hr : Relation.ReflTransGen (AStep o) s a) :
    ∃ m, explore o m a = true := by
  induction hr with
  | refl => exact ⟨n, h⟩
  | tail _ hbc ih =>
    obtain ⟨m, hm⟩ := ih
    cases m with
    | zero => simp [explore_zero] at hm
    | succ m => exact ⟨m, (explore_succ hm).2.2 _ ((mem_succs o _ _).1 hbc)⟩

theorem graphOK_of_explore (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node) (n : ℕ)
    (h : explore o n ⟨h0, fun _ => none⟩ = true) : GraphOK o h0 := by
  refine ⟨fun a ha => ?_, ?_, fun a ha hsink => ?_⟩
  · obtain ⟨m, hm⟩ := reach_explore h ha
    cases m with
    | zero => simp [explore_zero] at hm
    | succ m => exact good_of_goodB (explore_succ hm).1
  · classical
    refine ⟨fun b => if hb : ∃ m, explore o m b = true then Nat.find hb else 0, ?_⟩
    intro a b ha hab
    have ea := reach_explore h ha
    have eb := reach_explore h (ha.tail hab)
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ea), dite_eq_left_of_eq_true (eq_true eb)]
    have hs := Nat.find_spec ea
    cases hm : Nat.find ea with
    | zero => rw [hm] at hs; simp [explore_zero] at hs
    | succ m =>
      rw [hm] at hs
      have := Nat.find_min' eb ((explore_succ hs).2.2 b ((mem_succs o a b).1 hab))
      omega
  · obtain ⟨m, hm⟩ := reach_explore h ha
    cases m with
    | zero => simp [explore_zero] at hm
    | succ m =>
      have hm' := explore_succ hm
      cases hl : succs o a with
      | nil => exact settled_of_settledB (hm'.2.1 hl)
      | cons b l =>
        exact absurd ((mem_succs o a b).2 (by rw [hl]; exact List.mem_cons_self ..)) (hsink b)

/-- Closeness: both coordinates differ by at most `n`. -/
def Cl (n : ℤ) (x y : Node) : Prop :=
  x.1 - n ≤ y.1 ∧ y.1 ≤ x.1 + n ∧ x.2 - n ≤ y.2 ∧ y.2 ≤ x.2 + n

theorem dirVec_bounds : ∀ d : ZMod 6, -1 ≤ (dirVec d).1 ∧ (dirVec d).1 ≤ 1 ∧
    -1 ≤ (dirVec d).2 ∧ (dirVec d).2 ≤ 1 := by decide

theorem cl_of_adj {x y : Node} (h : lattice.Adj x y) : Cl 1 x y := by
  obtain ⟨d, rfl⟩ := h
  have := dirVec_bounds d
  simp only [Cl, Prod.fst_add, Prod.snd_add]
  omega

theorem mem_box {p : Node} (h : Cl 3 0 p) : p ∈ box := by
  simp only [Cl, Prod.fst_zero, Prod.snd_zero] at h
  simp [box]
  refine ⟨(p.1 + 3).toNat, by omega, (p.2 + 3).toNat, by omega, ?_⟩
  ext <;> simp <;> omega

theorem third_exists : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide

theorem fin3_cases : ∀ i j k p : Fin 3, i ≠ j → k ≠ i → k ≠ j → p = i ∨ p = j ∨ p = k := by
  decide

theorem start_mem (h0 : Fin 3 → Node) (h00 : h0 0 = 0) (hs : Start h0)
    (hi : Interacting h0) : (h0 1, h0 2) ∈ startPairs := by
  obtain ⟨i, j, hij, hadj⟩ := hi
  obtain ⟨k, hki, hkj⟩ := third_exists i j hij
  have hij1 := cl_of_adj hadj
  have hk : Cl 2 (h0 k) (h0 i) ∨ Cl 2 (h0 k) (h0 j) := by
    obtain ⟨x, hx, hx'⟩ := hs.2 i j k hij hki hkj hadj
    have hx2 : Cl 2 (h0 k) x := by
      rcases hx' with h1 | ⟨z, h1, h2⟩
      · have := cl_of_adj h1; simp only [Cl] at *; omega
      · have := cl_of_adj h1; have := cl_of_adj h2; simp only [Cl] at *; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hx2
    · exact Or.inr hx2
  have hall : ∀ p q, Cl 3 (h0 p) (h0 q) := by
    intro p q
    obtain h | h | h := fin3_cases i j k p hij hki hkj <;>
      obtain h' | h' | h' := fin3_cases i j k q hij hki hkj <;> rw [h, h'] <;>
      simp only [Cl] at hij1 hk ⊢ <;> omega
  have hb1 := hall 0 1
  have hb2 := hall 0 2
  rw [h00] at hb1 hb2
  have hfun : (![0, h0 1, h0 2] : Fin 3 → Node) = h0 := by
    funext p
    fin_cases p <;> simp [h00]
  have hB : startB ![0, h0 1, h0 2] = true := by
    rw [hfun]
    simp only [startB, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hs.1, ?_⟩, ⟨i, j, hij, (adjB_iff _ _).2 hadj⟩⟩
    intro i j k hij hki hkj hadj'
    obtain ⟨x, hx, hx'⟩ := hs.2 i j k hij hki hkj ((adjB_iff _ _).1 hadj')
    refine ⟨x, hx, ?_⟩
    rcases hx' with h1 | ⟨z, ⟨d, hd⟩, h2⟩
    · exact Or.inl ((adjB_iff _ _).2 h1)
    · exact Or.inr ⟨d, by rw [← hd]; exact (adjB_iff _ _).2 h2⟩
  exact List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨h0 1, mem_box hb1,
    List.mem_map.2 ⟨h0 2, mem_box hb2, rfl⟩⟩, hB⟩

theorem calm_graphOK (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node) (hs : Start h0)
    (hc : ¬ Interacting h0) : GraphOK o h0 := by
  have hnadj : ∀ i j, ¬ lattice.Adj (h0 i) (h0 j) := by
    intro i j h
    by_cases hij : i = j
    · subst hij; exact lattice.irrefl h
    · exact hc ⟨i, j, hij, h⟩
  have hstay : ∀ i, SilbotUniformGeometry.program (aview (o i) h0 i) = .stay := by
    intro i
    rw [program_congr (w := ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false,
      fun _ _ => false⟩)]
    · rfl
    · intro d
      have hn : ¬ ∃ j, h0 j = h0 i + dirVec ((o i).toGlobal d) := by
        rintro ⟨j, hj⟩
        exact hnadj i j ⟨_, hj⟩
      show _ = false
      simpa using (isHead_aview (o i) h0 i d).not.2 hn
  have hno : ∀ c, ¬ AStep o ⟨h0, fun _ => none⟩ c := by
    intro c hc'
    cases hc' with
    | reserve i d hfree hdec =>
      have := hdec.symm.trans (hstay i)
      cases this
    | commit i x hx => cases hx
  have hreach : ∀ a, Relation.ReflTransGen (AStep o) ⟨h0, fun _ => none⟩ a →
      a = ⟨h0, fun _ => none⟩ := by
    intro a ha
    induction ha with
    | refl => rfl
    | tail _ hbc ih =>
      subst ih
      exact absurd hbc (hno _)
  refine ⟨fun a ha => ?_, ⟨fun _ => 0, fun a b ha hab => ?_⟩, fun a ha _ => ?_⟩
  · rw [hreach a ha]
    exact ⟨hs.1, fun i x hx => by cases hx⟩
  · rw [hreach a ha] at hab
    exact absurd hab (hno b)
  · rw [hreach a ha]
    exact ⟨fun _ => rfl, hnadj⟩

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
