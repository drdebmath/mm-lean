module

public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoRule
public import MobilityMatters.Survey.PatternFormation.Shared.DupEyelMemleft

@[expose] public section

/-!
# [Bose2020Fat] Phase 2 for the repaired program: the *Looks* while the eyes decide

Hub task (piece of 6931).  The rule `phaseTwoRule` is our own (`BoseFat/TwoPhaseTwoRule`), not the printed Algorithm 3; no
survey row is booked here.

*Proof.*  At most `n - 1` robots are paired off, so every other robot is more than `pairGap + 3` to
the right of the eyes (`eyeL_far`).  Hence an eye sees its mate (`eyeL_seesMate`) and the whole next column
(`eyeL_seesNext`), and its right column in sight is exactly that column (`eyeL_rightCol`).  The mate
gives the axis, and the sign of the frame cancels, so `verdict` is the verdict of the table
(`eyeL_verdict`).  A robot of the next column has exactly the two eyes as its left column
(`eyeL_leftCol`) and knows whether it is an end (`eyeL_ends`); any other robot outside `D` has a robot
outside `D` in its left column, which is never `failed` or `symmetry` (`eyeL_offFar`).

| Source | Lean declarations | Status |
| --- | --- | --- |
| obligation 1 of `TwoPhaseTwoRule` (ours; cf. Bose2020Fat Thm 6 pp.14-15) | `eyeLook` | PROVED (for our own rule; the hypotheses are those of `EyeLook`: `F.card = n`, `3 ≤ n`, a unit frame, `EyeInv`) |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section


/-! ### Geometry of a state of `EyeInv` -/

/-- Every robot that is not paired off is more than `pairGap + 3` to the right of the eyes. -/
private theorem eyeL_far {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (hn : F.card = n) (h3 : 3 ≤ n) (h : R.EyeInv F rule g) {i : Fin n}
    (hi : i ∉ R.D) : R.X + pairGap F + 3 < g.pos i 1 := by
  have h1 := h.geo.room i hi
  rw [(h.rest i hi).1]
  have hc : R.D.card + 1 ≤ n := by
    have := Finset.card_lt_univ_of_notMem hi
    rw [Fintype.card_fin] at this; omega
  have hc' : (R.D.card : ℝ) + 1 ≤ n := by exact_mod_cast hc
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold gapD at h1
  rw [hn] at h1
  have e : (1 + 1 / (n : ℝ)) * R.D.card ≤ (1 + 1 / (n : ℝ)) * (n - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : (1 + 1 / (n : ℝ)) * (n - 1) = n - 1 / n := by field_simp; ring
  have : 0 < 1 / (n : ℝ) := by positivity
  linarith

private theorem eyeL_gap {n : ℕ} {F : Multiset P}
    (hn : F.card = n) (h3 : 3 ≤ n) : 2 < pairGap F :=
  two_lt_pairGap (by omega)

private theorem eyeL_inD {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) {j : Fin n} (hj : j ∈ R.D) :
    j = R.a ∨ j = R.b ∨ (g.pos j 1 + pairGap F ≤ R.X ∧ g.lt j = move) := by
  by_cases ha : j = R.a
  · exact Or.inl ha
  by_cases hb : j = R.b
  · exact Or.inr (Or.inl hb)
  exact Or.inr (Or.inr ⟨(h.geo.old j hj ha hb).1, (h.geo.old j hj ha hb).2.1⟩)

private theorem eyeL_leD {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h2 : 2 < pairGap F) (h : R.EyeInv F rule g) {j : Fin n} (hj : j ∈ R.D) :
    g.pos j 1 ≤ R.X := by
  rcases eyeL_inD h hj with e | e | e
  · rw [e]; exact h.geo.eyeA.le
  · rw [e]; exact h.geo.eyeB.le
  · linarith [e.1]

private theorem eyeL_ne {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n} {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) : R.a ≠ R.b := fun hab => by
  have h1 := h.geo.below
  have h2 := h.geo.mirror
  rw [← hab] at h2; linarith

private theorem eyeL_pos {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) {e f : Fin n} (he : R.Eyes e f) :
    g.pos e 1 = R.X ∧ g.pos f 1 = R.X ∧ e ∈ R.D ∧ f ∈ R.D ∧ e ≠ f ∧
      R.p e 0 + R.p f 0 = 2 * R.L := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h.geo.eyeA, h.geo.eyeB, h.geo.memA, h.geo.memB, eyeL_ne h, h.geo.mirror⟩
  · exact ⟨h.geo.eyeB, h.geo.eyeA, h.geo.memB, h.geo.memA, (eyeL_ne h).symm,
      by rw [add_comm]; exact h.geo.mirror⟩

private theorem eyeL_unique {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) {e f f' : Fin n} (he : R.Eyes e f)
    (he' : R.Eyes e f') : f' = f := by
  have := eyeL_ne h
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h2, h4]
  · exact absurd (h1.symm.trans h3) this
  · exact absurd (h3.symm.trans h1) this
  · rw [h2, h4]

private theorem eyeL_next {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) : ∃ k, R.Next k := by
  obtain ⟨i, hi⟩ := h.geo.exists_out
  obtain ⟨k, hk, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun j => j ∉ R.D)
    (fun j => R.p j 1) ⟨i, by simp [hi]⟩
  exact ⟨k, by simpa using hk, fun j hj => hm j (by simp [hj])⟩

private theorem eyeL_nextLe {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) {k j : Fin n} (hk : R.Next k) (hj : j ∉ R.D) :
    g.pos k 1 ≤ g.pos j 1 := by
  rw [(h.rest k hk.1).1, (h.rest j hj).1]; exact hk.2 j hj

private theorem eyeL_nextOf {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) {k j : Fin n} (hk : R.Next k) (hj : j ∉ R.D)
    (e : g.pos j 1 ≤ g.pos k 1) : R.Next j :=
  ⟨hj, fun l hl => by
    have := eyeL_nextLe h hk hl
    rw [← (h.rest j hj).1, ← (h.rest l hl).1]; linarith⟩

private theorem eyeL_heightNe {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) {k j : Fin n} (hk : R.Next k) (hj : R.Next j)
    (hne : k ≠ j) : R.p k 0 ≠ R.p j 0 := fun e =>
  hne (h.geo.fatStart.injective (ext2 e (le_antisymm (hk.2 j hj.1) (hj.2 k hk.1))))

/-! ### Sight -/

/-- An eye sees the whole next column. -/
private theorem eyeL_seesNext {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (hn : F.card = n) (h3 : 3 ≤ n) (h : R.EyeInv F rule g) {e f k : Fin n}
    (he : R.Eyes e f) (hk : R.Next k) : SeesFatBoundary g.pos e k := by
  have hp := (eyeL_pos h he).1
  have hf := eyeL_far hn h3 h hk.1
  have h2 := eyeL_gap hn h3
  refine sees_facing h.geo.fat (by linarith) fun l => ?_
  by_cases hl : l ∈ R.D
  · left; rw [hp]; exact eyeL_leD h2 h hl
  · right; exact eyeL_nextLe h hk hl

/-- The eyes see each other. -/
private theorem eyeL_seesMate {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (hn : F.card = n) (h3 : 3 ≤ n) (h : R.EyeInv F rule g) {e f : Fin n}
    (he : R.Eyes e f) : SeesFatBoundary g.pos e f := by
  have h2 := eyeL_gap hn h3
  have hA := h.geo.eyeA
  have key : SeesFatBoundary g.pos R.a R.b := by
    have b1 := h.geo.below
    have b2 := h.geo.mirror
    refine sees_neighbour (hA.trans h.geo.eyeB.symm)
      (by rw [h.geo.height, h.geo.height]; linarith) fun l ha hb => ?_
    by_cases hl : l ∈ R.D
    · rcases eyeL_inD h hl with e | e | e
      · exact absurd e ha
      · exact absurd e hb
      · left; linarith [e.1]
    · have := eyeL_far hn h3 h hl
      exact Or.inr ⟨by linarith, fun e => by linarith⟩
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · exact sees_comm.1 key

/-- On each side of a robot of the next column with a robot of this column, it sees one. -/
private theorem eyeL_seesSide {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (hn : F.card = n) (h3 : 3 ≤ n) (h : R.EyeInv F rule g) {d : ℝ}
    (hd : d = 1 ∨ d = -1) {i j : Fin n} (hi : R.Next i) (hj : R.Next j)
    (hlt : d * R.p i 0 < d * R.p j 0) :
    ∃ m, R.Next m ∧ m ≠ i ∧ d * R.p i 0 < d * R.p m 0 ∧ SeesFatBoundary g.pos i m := by
  have h2 := eyeL_gap hn h3
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun l => R.Next l ∧ d * R.p i 0 < d * R.p l 0) (fun l => d * R.p l 0)
    ⟨j, by simp [hj, hlt]⟩
  obtain ⟨hm1, hm2⟩ : R.Next m ∧ d * R.p i 0 < d * R.p m 0 := by simpa using hm
  have hne : m ≠ i := fun e => by rw [e] at hm2; exact lt_irrefl _ hm2
  have hcol : g.pos i 1 = g.pos m 1 :=
    le_antisymm (eyeL_nextLe h hi hm1.1) (eyeL_nextLe h hm1 hi.1)
  have hfar := eyeL_far hn h3 h hi.1
  have H : ∀ l, l ≠ i → l ≠ m → g.pos l 1 + 2 < g.pos i 1 ∨ (g.pos i 1 ≤ g.pos l 1 ∧
      (g.pos l 1 = g.pos i 1 → d * R.p l 0 < d * R.p i 0 ∨ d * R.p m 0 < d * R.p l 0)) := by
    intro l hli hlm
    by_cases hl : l ∈ R.D
    · left; linarith [eyeL_leD h2 h hl]
    refine Or.inr ⟨eyeL_nextLe h hi hl, fun e => ?_⟩
    have hN := eyeL_nextOf h hi hl e.le
    have n1 := eyeL_heightNe h hN hi hli
    have n2 := eyeL_heightNe h hN hm1 hlm
    have d0 : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
    by_cases hs : d * R.p i 0 < d * R.p l 0
    · right
      exact lt_of_le_of_ne (hmin l (by simp [hN, hs])) fun e => n2 (mul_left_cancel₀ d0 e).symm
    · left
      exact lt_of_le_of_ne (not_lt.1 hs) fun e => n1 (mul_left_cancel₀ d0 e)
  refine ⟨m, hm1, hne, hm2, ?_⟩
  rcases hd with rfl | rfl
  · refine sees_neighbour hcol (by rw [h.geo.height, h.geo.height]; linarith) fun l h1 h2 => ?_
    rcases H l h1 h2 with h' | ⟨h', h''⟩
    · exact Or.inl h'
    · refine Or.inr ⟨h', fun e => ?_⟩
      simp only [h.geo.height]
      rcases h'' e with h'' | h''
      · left; linarith
      · right; linarith
  · refine sees_comm.1 (sees_neighbour hcol.symm (by rw [h.geo.height, h.geo.height]; linarith)
      fun l h1 h2 => ?_)
    rw [← hcol]
    rcases H l h2 h1 with h' | ⟨h', h''⟩
    · exact Or.inl h'
    · refine Or.inr ⟨h', fun e => ?_⟩
      simp only [h.geo.height]
      rcases h'' e with h'' | h''
      · right; linarith
      · left; linarith

/-! ### Lights -/

private theorem eyeL_eyeLt {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) {e f : Fin n} (he : R.Eyes e f) :
    g.lt e = terminal ∨ g.lt e = ready ∨ g.lt e = symmetry ∨ g.lt e = failed ∨ g.lt e = move := by
  rcases (h.eye e f he).lights with h | h | h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))

private theorem eyeL_outLt {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) {i : Fin n} (hi : i ∉ R.D) :
    g.lt i = off ∨ g.lt i = interior ∨ g.lt i = ready := by
  rcases h.out i hi with h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)

private theorem eyeL_colours {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) (j : Fin n) :
    g.lt j ≠ leader ∧ g.lt j ≠ done ∧ g.lt j ≠ switchOff := by
  by_cases hj : j ∈ R.D
  · have : g.lt j = terminal ∨ g.lt j = ready ∨ g.lt j = symmetry ∨ g.lt j = failed ∨
        g.lt j = move := by
      rcases eyeL_inD h hj with e | e | e
      · exact eyeL_eyeLt h (Or.inl ⟨e, rfl⟩)
      · exact eyeL_eyeLt h (Or.inr ⟨e, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr e.2)))
    rcases this with h | h | h | h | h <;> rw [h] <;> decide
  · rcases eyeL_outLt h hj with h | h | h <;> rw [h] <;> decide

/-! ### The columns in the view -/

private theorem eyeL_memLeft {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hg : FatConfig g.pos) {q : P × Fin 10} :
    q ∈ leftOf (viewTwo Fr g i) ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧
      g.pos j 1 < g.pos i 1 ∧ q = (Fr.toLocal (g.pos j), g.lt j) := MobilityMatters.Survey.PatternFormation.Shared.DupEyelMemleft.memLeft hU hg

private theorem eyeL_memRight {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hg : FatConfig g.pos) {q : P × Fin 10} :
    q ∈ rightOf (viewTwo Fr g i) ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧
      g.pos i 1 < g.pos j 1 ∧ q = (Fr.toLocal (g.pos j), g.lt j) := by
  have ax := toLocal_axis hU.1 hU.2.1 hU.2.2
  have e : (viewTwo Fr g i).own 1 = g.pos i 1 - Fr.origin 1 := ax _
  rw [rightOf, Finset.mem_filter, mem_viewTwo hg, e]
  constructor
  · rintro ⟨⟨j, h1, h2, rfl⟩, h3⟩
    have h3 : _ < Fr.toLocal (g.pos j) 1 := h3
    rw [ax] at h3
    exact ⟨j, h1, h2, by linarith, rfl⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    refine ⟨⟨j, h1, h2, rfl⟩, ?_⟩
    show _ < Fr.toLocal (g.pos j) 1
    rw [ax]; linarith

private theorem eyeL_memOwn {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hg : FatConfig g.pos) {q : P × Fin 10} :
    q ∈ ownCol (viewTwo Fr g i) ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧
      g.pos j 1 = g.pos i 1 ∧ q = (Fr.toLocal (g.pos j), g.lt j) := MobilityMatters.Survey.PatternFormation.Shared.DupEyelMemleft.memOwn hU hg
private theorem eyeL_rightCol {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) {f : Fin n} (he : R.Eyes i f) {q : P × Fin 10} :
    q ∈ rightCol (viewTwo Fr g i) ↔ ∃ j, R.Next j ∧ q = (Fr.toLocal (g.pos j), g.lt j) := by
  have hg := h.geo.fat
  have ax := toLocal_axis hU.1 hU.2.1 hU.2.2
  have h2 := eyeL_gap hn h3
  obtain ⟨hp, -, hiD, -⟩ := eyeL_pos h he
  obtain ⟨k, hk⟩ := eyeL_next h
  have hD : ∀ j, g.pos i 1 < g.pos j 1 → j ∉ R.D := fun j hj hjD => by
    linarith [eyeL_leD h2 h hjD]
  have hright : ∀ j, R.Next j → (Fr.toLocal (g.pos j), g.lt j) ∈ rightOf (viewTwo Fr g i) :=
    fun j hj => (eyeL_memRight hU hg).2 ⟨j, fun e => hj.1 (by rw [e]; exact hiD),
      eyeL_seesNext hn h3 h he hj, by linarith [eyeL_far hn h3 h hj.1], rfl⟩
  rw [rightCol, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hm⟩
    obtain ⟨j, h1, h2, h4, rfl⟩ := (eyeL_memRight hU hg).1 hq
    have hm' : Fr.toLocal (g.pos j) 1 ≤ Fr.toLocal (g.pos k) 1 := hm _ (hright k hk)
    rw [ax, ax] at hm'
    exact ⟨j, eyeL_nextOf h hk (hD j h4) (by linarith), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨hright j hj, fun r hr => ?_⟩
    obtain ⟨l, l1, l2, l3, rfl⟩ := (eyeL_memRight hU hg).1 hr
    show Fr.toLocal (g.pos j) 1 ≤ Fr.toLocal (g.pos l) 1
    rw [ax, ax]; linarith [eyeL_nextLe h hj (hD l l3)]

/-- The own column of an eye is its mate. -/
private theorem eyeL_ownCol {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) {f : Fin n} (he : R.Eyes i f) :
    ownCol (viewTwo Fr g i) = {(Fr.toLocal (g.pos f), g.lt f)} := by
  have h2 := eyeL_gap hn h3
  obtain ⟨hp, hpf, hiD, -, hne, -⟩ := eyeL_pos h he
  ext q
  rw [eyeL_memOwn hU h.geo.fat, Finset.mem_singleton]
  constructor
  · rintro ⟨j, h1, -, h4, rfl⟩
    have hj : j ∈ R.D := by
      by_contra hj; linarith [eyeL_far hn h3 h hj]
    have : j = f := by
      rcases eyeL_inD h hj with e | e | e
      · rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact absurd (e.trans e1.symm) h1
        · exact e.trans e2.symm
      · rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact e.trans e2.symm
        · exact absurd (e.trans e1.symm) h1
      · linarith [e.1]
    rw [this]
  · rintro rfl
    exact ⟨f, hne.symm, eyeL_seesMate hn h3 h he, hpf.trans hp.symm, rfl⟩

/-- The left column of a robot of the next column is the two eyes. -/
private theorem eyeL_leftCol {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) (hi : R.Next i) :
    leftCol (viewTwo Fr g i) =
      {(Fr.toLocal (g.pos R.a), g.lt R.a), (Fr.toLocal (g.pos R.b), g.lt R.b)} := by
  have hg := h.geo.fat
  have ax := toLocal_axis hU.1 hU.2.1 hU.2.2
  have h2 := eyeL_gap hn h3
  have hf := eyeL_far hn h3 h hi.1
  have hleft : ∀ e f, R.Eyes e f →
      (Fr.toLocal (g.pos e), g.lt e) ∈ leftOf (viewTwo Fr g i) := fun e f he =>
    (eyeL_memLeft hU hg).2 ⟨e, fun e' => hi.1 (by rw [← e']; exact (eyeL_pos h he).2.2.1),
      sees_comm.1 (eyeL_seesNext hn h3 h he hi), by linarith [(eyeL_pos h he).1], rfl⟩
  have hD : ∀ j, g.pos j 1 < g.pos i 1 → j ∈ R.D := fun j hj => by
    by_contra hjD; linarith [eyeL_nextLe h hi hjD]
  have hall : ∀ e f, R.Eyes e f →
      (Fr.toLocal (g.pos e), g.lt e) ∈ leftCol (viewTwo Fr g i) := fun e f he => by
    rw [leftCol, Finset.mem_filter]
    refine ⟨hleft e f he, fun r hr => ?_⟩
    obtain ⟨l, l1, l2, l3, rfl⟩ := (eyeL_memLeft hU hg).1 hr
    show Fr.toLocal (g.pos l) 1 ≤ Fr.toLocal (g.pos e) 1
    rw [ax, ax]; linarith [eyeL_leD h2 h (hD l l3), (eyeL_pos h he).1]
  ext q
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hq
    rw [leftCol, Finset.mem_filter] at hq
    obtain ⟨hq, hm⟩ := hq
    obtain ⟨j, h1, -, h4, rfl⟩ := (eyeL_memLeft hU hg).1 hq
    have hm' : Fr.toLocal (g.pos R.a) 1 ≤ Fr.toLocal (g.pos j) 1 :=
      hm _ (hleft R.a R.b (Or.inl ⟨rfl, rfl⟩))
    rw [ax, ax] at hm'
    rcases eyeL_inD h (hD j h4) with e | e | e
    · left; rw [e]
    · right; rw [e]
    · linarith [e.1, h.geo.eyeA]
  · rintro (rfl | rfl)
    · exact hall _ _ (Or.inl ⟨rfl, rfl⟩)
    · exact hall _ _ (Or.inr ⟨rfl, rfl⟩)

/-- A robot outside `D` and outside the next column has in its left column a robot that is neither
`failed` nor `symmetry`. -/
private theorem eyeL_offFar {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) (hiD : i ∉ R.D) (hi : ¬ R.Next i) :
    ∃ q ∈ leftCol (viewTwo Fr g i), q.2 ≠ failed ∧ q.2 ≠ symmetry := by
  have hg := h.geo.fat
  have ax := toLocal_axis hU.1 hU.2.1 hU.2.2
  have h2 := eyeL_gap hn h3
  have hf := eyeL_far hn h3 h hiD
  obtain ⟨k, hk⟩ := eyeL_next h
  have hki : g.pos k 1 < g.pos i 1 := by
    by_contra hc; exact hi (eyeL_nextOf h hk hiD (not_lt.1 hc))
  have hfk := eyeL_far hn h3 h hk.1
  obtain ⟨m, m1, m2, m3, m4⟩ := sees_near_group hg (i := i) (j := k) (d := -1)
    (o := g.pos i 1 - g.pos k 1) (T := g.pos i 1 - R.X) (Or.inr rfl) (by linarith) (by linarith)
    (fun l _ _ => by
      by_cases hl : l ∈ R.D
      · right; linarith [eyeL_leD h2 h hl]
      · left; linarith [eyeL_nextLe h hk hl]) (by linarith) (by linarith)
  have hm : (Fr.toLocal (g.pos m), g.lt m) ∈ leftOf (viewTwo Fr g i) :=
    (eyeL_memLeft hU hg).2 ⟨m, m1, m4, by linarith, rfl⟩
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (leftOf (viewTwo Fr g i)) (fun q => q.1 1) ⟨_, hm⟩
  refine ⟨q, by rw [leftCol, Finset.mem_filter]; exact ⟨hq, hmax⟩, ?_⟩
  obtain ⟨j, -, -, -, rfl⟩ := (eyeL_memLeft hU hg).1 hq
  have hj : Fr.toLocal (g.pos m) 1 ≤ Fr.toLocal (g.pos j) 1 := hmax _ hm
  rw [ax, ax] at hj
  have hjD : j ∉ R.D := fun hjD => by linarith [eyeL_leD h2 h hjD]
  show g.lt j ≠ failed ∧ g.lt j ≠ symmetry
  rcases eyeL_outLt h hjD with h | h | h <;> rw [h] <;> decide

/-- A robot of the next column knows whether it is an end. -/
private theorem eyeL_ends {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) (hi : R.Next i) :
    ((∀ q ∈ ownCol (viewTwo Fr g i), q.1 0 < (viewTwo Fr g i).own 0) ∨
      ∀ q ∈ ownCol (viewTwo Fr g i), (viewTwo Fr g i).own 0 < q.1 0) ↔ R.IsEnd i := by
  have hg := h.geo.fat
  obtain ⟨σ, hσ, hloc, -⟩ := hU.coord
  have hl : ∀ j, Fr.toLocal (g.pos j) 0 = σ * (R.p j 0 - Fr.origin 0) := fun j => by
    rw [(hloc _).1, h.geo.height]
  have hown : (viewTwo Fr g i).own 0 = σ * (R.p i 0 - Fr.origin 0) := hl i
  have side : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ((∀ q ∈ ownCol (viewTwo Fr g i), d * q.1 0 < d * (viewTwo Fr g i).own 0) ↔
        ∀ j, R.Next j → d * σ * R.p j 0 ≤ d * σ * R.p i 0) := fun d hd => by
    have hds : d * σ = 1 ∨ d * σ = -1 := by
      rcases hd with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
    constructor
    · intro H j hj
      by_contra hc
      obtain ⟨m, m1, m2, m3, m4⟩ := eyeL_seesSide hn h3 h hds hi hj (not_le.1 hc)
      have := H _ ((eyeL_memOwn hU hg).2 ⟨m, m2, m4,
        le_antisymm (eyeL_nextLe h m1 hi.1) (eyeL_nextLe h hi m1.1), rfl⟩)
      have : d * Fr.toLocal (g.pos m) 0 < _ := this
      rw [hown, hl] at this
      linarith
    · intro H q hq
      obtain ⟨j, h1, -, h4, rfl⟩ := (eyeL_memOwn hU hg).1 hq
      have hjD : j ∉ R.D := fun hjD => by
        linarith [eyeL_leD (eyeL_gap hn h3) h hjD, eyeL_far hn h3 h hi.1, eyeL_gap hn h3]
      have hj := eyeL_nextOf h hi hjD h4.le
      have hne := eyeL_heightNe h hj hi h1
      have d0 : d * σ ≠ 0 := by rcases hds with e | e <;> rw [e] <;> norm_num
      have := lt_of_le_of_ne (H j hj) fun e => hne (mul_left_cancel₀ d0 e)
      show d * Fr.toLocal (g.pos j) 0 < _
      rw [hown, hl]; linarith
  have s1 := side 1 (Or.inl rfl)
  have s2 := side (-1) (Or.inr rfl)
  simp only [one_mul, neg_mul, neg_lt_neg_iff, neg_le_neg_iff] at s1 s2
  rw [s1, s2]
  unfold Round.IsEnd
  rcases hσ with rfl | rfl
  · simp only [one_mul]; exact ⟨fun H => ⟨hi, H⟩, fun H => H.2⟩
  · simp only [neg_mul, one_mul, neg_le_neg_iff]
    exact ⟨fun H => ⟨hi, H.symm⟩, fun H => H.2.symm⟩

/-- The `off` rule in the next column. -/
private theorem eyeL_offNext {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) (hi : R.Next i) :
    offRule (viewTwo Fr g i) = showing (viewTwo Fr g i)
      (if R.IsEnd i ∧ g.lt R.a = failed ∧ g.lt R.b = failed then ready
        else if R.Next i ∧ R.p i 0 = R.L ∧ g.lt R.a = symmetry ∧ g.lt R.b = symmetry then switchOff
        else off) := by
  obtain ⟨σ, hσ, hloc, -⟩ := hU.coord
  have hl : ∀ j, Fr.toLocal (g.pos j) 0 = σ * (R.p j 0 - Fr.origin 0) := fun j => by
    rw [(hloc _).1, h.geo.height]
  have hown : (viewTwo Fr g i).own 0 = σ * (R.p i 0 - Fr.origin 0) := hl i
  have hmir := h.geo.mirror
  have hne : ((Fr.toLocal (g.pos R.a), g.lt R.a) : P × Fin 10) ≠
      (Fr.toLocal (g.pos R.b), g.lt R.b) := fun e =>
    eyeL_ne h (h.geo.fat.injective
      ((Function.LeftInverse.injective Fr.toGlobal_toLocal) (congrArg Prod.fst e)))
  have hcard : (leftCol (viewTwo Fr g i)).card = 2 := by
    rw [eyeL_leftCol hU hn h3 h hi]; exact Finset.card_pair hne
  have hcol : ∀ c : Fin 10, (∀ q ∈ leftCol (viewTwo Fr g i), q.2 = c) ↔
      g.lt R.a = c ∧ g.lt R.b = c := fun c => by
    rw [eyeL_leftCol hU hn h3 h hi]; simp
  have c1 : ((leftCol (viewTwo Fr g i)).card = 2 ∧ (∀ q ∈ leftCol (viewTwo Fr g i), q.2 = failed) ∧
      ((∀ q ∈ ownCol (viewTwo Fr g i), q.1 0 < (viewTwo Fr g i).own 0) ∨
        ∀ q ∈ ownCol (viewTwo Fr g i), (viewTwo Fr g i).own 0 < q.1 0)) ↔
      R.IsEnd i ∧ g.lt R.a = failed ∧ g.lt R.b = failed := by
    rw [eyeL_ends hU hn h3 h hi, hcol]
    exact ⟨fun H => ⟨H.2.2, H.2.1⟩, fun H => ⟨hcard, H.2, H.1⟩⟩
  have hmid : (∀ q ∈ leftCol (viewTwo Fr g i), ∀ r ∈ leftCol (viewTwo Fr g i), q ≠ r →
      q.1 0 + r.1 0 = 2 * (viewTwo Fr g i).own 0) ↔ R.p i 0 = R.L := by
    have key : Fr.toLocal (g.pos R.a) 0 + Fr.toLocal (g.pos R.b) 0 = 2 * (viewTwo Fr g i).own 0 ↔
        R.p i 0 = R.L := by
      rw [hown, hl, hl]
      rcases hσ with rfl | rfl <;> constructor <;> intro H <;> linarith
    rw [← key, eyeL_leftCol hU hn h3 h hi]
    constructor
    · intro H
      exact H _ (Finset.mem_insert_self _ _) _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
    · intro H q hq r hr hqr
      rw [Finset.mem_insert, Finset.mem_singleton] at hq hr
      rcases hq with rfl | rfl <;> rcases hr with rfl | rfl
      · exact absurd rfl hqr
      · exact H
      · rw [add_comm]; exact H
      · exact absurd rfl hqr
  have c2 : ((leftCol (viewTwo Fr g i)).card = 2 ∧
      (∀ q ∈ leftCol (viewTwo Fr g i), q.2 = symmetry) ∧
      (∀ q ∈ leftCol (viewTwo Fr g i), ∀ r ∈ leftCol (viewTwo Fr g i), q ≠ r →
        q.1 0 + r.1 0 = 2 * (viewTwo Fr g i).own 0)) ↔
      R.Next i ∧ R.p i 0 = R.L ∧ g.lt R.a = symmetry ∧ g.lt R.b = symmetry := by
    rw [hmid, hcol]
    exact ⟨fun H => ⟨hi, H.2.2, H.2.1⟩, fun H => ⟨hcard, H.2.2, H.2.1⟩⟩
  unfold offRule
  by_cases h1 : R.IsEnd i ∧ g.lt R.a = failed ∧ g.lt R.b = failed
  · rw [ite_eq_left (c1.2 h1), ite_eq_left h1]
  rw [ite_eq_right (mt c1.1 h1), ite_eq_right h1]
  by_cases h2 : R.Next i ∧ R.p i 0 = R.L ∧ g.lt R.a = symmetry ∧ g.lt R.b = symmetry
  · rw [ite_eq_left (c2.2 h2), ite_eq_left h2]
  · rw [ite_eq_right (mt c2.1 h2), ite_eq_right h2]

/-! ### The verdict of an eye -/

/-- The verdict that an eye reads in its view is the verdict of the table. -/
private theorem eyeL_verdict {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) {f : Fin n} (he : R.Eyes i f) :
    verdict (viewTwo Fr g i) ((viewTwo Fr g i).own 0 + Fr.toLocal (g.pos f) 0) =
      if R.OnAxis then symmetry else if R.Balanced then failed
        else if R.Heavy i then switchOff else ready := by
  obtain ⟨σ, hσ, hloc, -⟩ := hU.coord
  have hl : ∀ j, Fr.toLocal (g.pos j) 0 = σ * (R.p j 0 - Fr.origin 0) := fun j => by
    rw [(hloc _).1, h.geo.height]
  have hown : (viewTwo Fr g i).own 0 = σ * (R.p i 0 - Fr.origin 0) := hl i
  have hmir := (eyeL_pos h he).2.2.2.2.2
  have hR := fun q => eyeL_rightCol hU hn h3 h he (q := q)
  obtain ⟨s, hs⟩ : ∃ s, s = (viewTwo Fr g i).own 0 + Fr.toLocal (g.pos f) 0 := ⟨_, rfl⟩
  have hs' : s = 2 * σ * (R.L - Fr.origin 0) := by
    rw [hs, hown, hl]; linear_combination σ * hmir
  have hdiff : ∀ j, 2 * Fr.toLocal (g.pos j) 0 - s = 2 * σ * (R.p j 0 - R.L) := fun j => by
    rw [hs', hl]; ring
  have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have σ0 : σ ≠ 0 := fun e => by rw [e] at hsq; norm_num at hsq
  have habs : ∀ j, |2 * Fr.toLocal (g.pos j) 0 - s| = 2 * |R.p j 0 - R.L| := fun j => by
    rw [hdiff, abs_mul, abs_mul]
    rcases hσ with rfl | rfl <;> norm_num
  have hsum : ∀ j k, Fr.toLocal (g.pos j) 0 + Fr.toLocal (g.pos k) 0 = s ↔
      R.p j 0 + R.p k 0 = 2 * R.L := fun j k => by
    rw [hs', hl, hl]
    rcases hσ with rfl | rfl <;> constructor <;> intro H <;> linarith
  rw [← hs]
  have cA : (∃ q ∈ rightCol (viewTwo Fr g i), 2 * q.1 0 = s) ↔ R.OnAxis := by
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨j, hj, rfl⟩ := (hR q).1 hq
      have := (hsum j j).1 (by rw [← two_mul]; exact e)
      exact ⟨j, hj, by linarith⟩
    · rintro ⟨j, hj, e⟩
      refine ⟨_, (hR _).2 ⟨j, hj, rfl⟩, ?_⟩
      show 2 * Fr.toLocal (g.pos j) 0 = s
      rw [two_mul]; exact (hsum j j).2 (by linarith)
  have cL : ∀ q, Lonely (viewTwo Fr g i) s q ↔
      ∃ j, R.Unmatched j ∧ q = (Fr.toLocal (g.pos j), g.lt j) := by
    intro q
    constructor
    · rintro ⟨hq, H⟩
      obtain ⟨j, hj, rfl⟩ := (hR q).1 hq
      exact ⟨j, ⟨hj, fun k hk e => H _ ((hR _).2 ⟨k, hk, rfl⟩) ((hsum j k).2 e)⟩, rfl⟩
    · rintro ⟨j, ⟨hj, H⟩, rfl⟩
      refine ⟨(hR _).2 ⟨j, hj, rfl⟩, fun r hr e => ?_⟩
      obtain ⟨k, hk, rfl⟩ := (hR r).1 hr
      exact H k hk ((hsum j k).1 e)
  unfold verdict
  by_cases h1 : R.OnAxis
  · rw [ite_eq_left (cA.2 h1), ite_eq_left h1]
  rw [ite_eq_right (mt cA.1 h1), ite_eq_right h1]
  have cB : (∀ q, ¬ Lonely (viewTwo Fr g i) s q) ↔ R.Balanced := by
    constructor
    · exact fun H => ⟨h1, fun j hj => H _ ((cL _).2 ⟨j, hj, rfl⟩)⟩
    · rintro H q hq
      obtain ⟨j, hj, -⟩ := (cL q).1 hq
      exact H.2 j hj
  by_cases h2 : R.Balanced
  · rw [ite_eq_left (cB.2 h2), ite_eq_left h2]
  rw [ite_eq_right (mt cB.1 h2), ite_eq_right h2]
  have hside : ∀ j, (2 * (viewTwo Fr g i).own 0 - s) * (2 * Fr.toLocal (g.pos j) 0 - s) =
      4 * ((R.p i 0 - R.L) * (R.p j 0 - R.L)) := fun j => by
    have e : 2 * (viewTwo Fr g i).own 0 - s = 2 * σ * (R.p i 0 - R.L) := hdiff i
    rw [e, hdiff]; linear_combination 4 * (R.p i 0 - R.L) * (R.p j 0 - R.L) * hsq
  have cH : (∃ q, Lonely (viewTwo Fr g i) s q ∧
      0 < (2 * (viewTwo Fr g i).own 0 - s) * (2 * q.1 0 - s) ∧
      ∀ r, Lonely (viewTwo Fr g i) s r → |2 * r.1 0 - s| ≤ |2 * q.1 0 - s|) ↔ R.Heavy i := by
    constructor
    · rintro ⟨q, hq, H1, H2⟩
      obtain ⟨j, hj, rfl⟩ := (cL q).1 hq
      have H1 : 0 < (2 * (viewTwo Fr g i).own 0 - s) * (2 * Fr.toLocal (g.pos j) 0 - s) := H1
      rw [hside] at H1
      refine ⟨h1, j, hj, by linarith, fun k hk => ?_⟩
      have : |2 * Fr.toLocal (g.pos k) 0 - s| ≤ |2 * Fr.toLocal (g.pos j) 0 - s| :=
        H2 _ ((cL _).2 ⟨k, hk, rfl⟩)
      rw [habs, habs] at this; linarith
    · rintro ⟨-, j, hj, H1, H2⟩
      refine ⟨_, (cL _).2 ⟨j, hj, rfl⟩, ?_, fun r hr => ?_⟩
      · show 0 < (2 * (viewTwo Fr g i).own 0 - s) * (2 * Fr.toLocal (g.pos j) 0 - s)
        rw [hside]; linarith
      · obtain ⟨k, hk, rfl⟩ := (cL r).1 hr
        show |2 * Fr.toLocal (g.pos k) 0 - s| ≤ |2 * Fr.toLocal (g.pos j) 0 - s|
        rw [habs, habs]; linarith [H2 k hk]
  by_cases h4 : R.Heavy i
  · rw [ite_eq_left (cH.2 h4), ite_eq_left h4]
  · rw [ite_eq_right (mt cH.1 h4), ite_eq_right h4]

/-- An eye at its place decides as in the table. -/
private theorem eyeL_eyeRule {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) {f : Fin n} (he : R.Eyes i f) :
    eyeRule (viewTwo Fr g i) = showing (viewTwo Fr g i)
      (if (∀ f, R.Eyes i f → g.lt f = ready ∨ g.lt f = symmetry ∨ g.lt f = failed) ∧ R.AllOff g then
        if R.OnAxis then symmetry else if R.Balanced then failed
        else if R.Heavy i then switchOff else ready
      else ready) := by
  have hown := eyeL_ownCol hU hn h3 h he
  have hR := fun q => eyeL_rightCol hU hn h3 h he (q := q)
  unfold eyeRule
  by_cases hM : (∀ f, R.Eyes i f → g.lt f = ready ∨ g.lt f = symmetry ∨ g.lt f = failed) ∧
      R.AllOff g
  · have hb : ∃ b, EyeMate (viewTwo Fr g i) b := by
      obtain ⟨k, hk⟩ := eyeL_next h
      refine ⟨_, hown, hM.1 f he, ⟨_, (hR _).2 ⟨k, hk, rfl⟩⟩, fun q hq => ?_⟩
      obtain ⟨j, hj, rfl⟩ := (hR q).1 hq
      exact hM.2 j hj
    have hc : hb.choose = (Fr.toLocal (g.pos f), g.lt f) :=
      Finset.singleton_injective (hb.choose_spec.1.symm.trans hown)
    rw [dite_eq_left hb, ite_eq_left hM, hc, ← eyeL_verdict hU hn h3 h he]
  · have hb : ¬ ∃ b, EyeMate (viewTwo Fr g i) b := by
      rintro ⟨b, b1, b2, -, b4⟩
      have hc : b = (Fr.toLocal (g.pos f), g.lt f) :=
        Finset.singleton_injective (b1.symm.trans hown)
      rw [hc] at b2
      exact hM ⟨fun f' he' => by rw [eyeL_unique h he he']; exact b2,
        fun j hj => b4 _ ((hR _).2 ⟨j, hj, rfl⟩)⟩
    rw [dite_eq_right hb, ite_eq_right hM]

/-- A `ready` eye is at its place. -/
private theorem eyeL_readyRule {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) {f : Fin n} (he : R.Eyes i f) :
    readyRule F (viewTwo Fr g i) = eyeRule (viewTwo Fr g i) := by
  have hg := h.geo.fat
  have ax := toLocal_axis hU.1 hU.2.1 hU.2.2
  have h2 := eyeL_gap hn h3
  obtain ⟨hp, hpf, hiD, -⟩ := eyeL_pos h he
  have hold : ∀ j, g.pos j 1 < g.pos i 1 →
      j ≠ R.a ∧ j ≠ R.b ∧ j ∈ R.D ∧ g.pos j 1 + pairGap F ≤ R.X ∧ g.lt j = move := fun j hj => by
    have hjD : j ∈ R.D := by
      by_contra hc; linarith [eyeL_far hn h3 h hc]
    have ha : j ≠ R.a := fun e => by rw [e, h.geo.eyeA] at hj; linarith
    have hb : j ≠ R.b := fun e => by rw [e, h.geo.eyeB] at hj; linarith
    exact ⟨ha, hb, hjD, (h.geo.old j hjD ha hb).1, (h.geo.old j hjD ha hb).2.1⟩
  unfold readyRule
  by_cases hL : (leftOf (viewTwo Fr g i)).Nonempty
  · rw [ite_eq_left hL]
    have hf : ¬ ∃ q ∈ leftOf (viewTwo Fr g i), q.2 = failed := by
      rintro ⟨q, hq, e⟩
      obtain ⟨j, -, -, h4, rfl⟩ := (eyeL_memLeft hU hg).1 hq
      have e : g.lt j = failed := e
      rw [(hold j h4).2.2.2.2] at e
      exact absurd e (by decide)
    rw [ite_eq_right hf]
    obtain ⟨q, hq⟩ := hL
    obtain ⟨j, -, -, h4, rfl⟩ := (eyeL_memLeft hU hg).1 hq
    obtain ⟨m, hmD, hm⟩ : ∃ m ∈ R.D, g.pos m 1 + pairGap F = R.X := by
      rcases h.geo.prev with H | H
      · obtain ⟨a1, a2, a3, -⟩ := hold j h4
        rcases H j a3 with e | e
        · exact absurd e a1
        · exact absurd e a2
      · exact H
    have hmi : g.pos m 1 < g.pos i 1 := by linarith
    have hsee : SeesFatBoundary g.pos i m := by
      refine sees_comm.1 (sees_facing hg (by linarith) fun l => ?_)
      by_cases hl : g.pos l 1 < g.pos i 1
      · left; linarith [(hold l hl).2.2.2.1]
      · right; exact not_lt.1 hl
    have hmem : (Fr.toLocal (g.pos m), g.lt m) ∈
        (leftOf (viewTwo Fr g i)).filter fun q => q.2 = move :=
      Finset.mem_filter.2 ⟨(eyeL_memLeft hU hg).2
        ⟨m, fun e => by rw [e] at hmi; exact lt_irrefl _ hmi, hsee, hmi, rfl⟩, (hold m hmi).2.2.2.2⟩
    rw [dite_eq_left ⟨_, hmem⟩]
    have hle : Fr.toLocal (g.pos m) 1 ≤ _ :=
      Finset.le_sup' (fun q : P × Fin 10 => q.1 1) hmem
    have hx : (viewTwo Fr g i).own 1 = g.pos i 1 - Fr.origin 1 := ax _
    rw [ax] at hle
    exact ite_eq_right (by rw [hx]; exact not_lt.2 (by linarith))
  · rw [ite_eq_right hL]

/-- A `failed` eye reads the ends of the next column. -/
private theorem eyeL_failedRule {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) {f : Fin n} (he : R.Eyes i f) :
    failedRule (viewTwo Fr g i) = showing (viewTwo Fr g i)
      (if ∀ j, R.IsEnd j → g.lt j = ready then move else failed) := by
  obtain ⟨σ, hσ, hloc, -⟩ := hU.coord
  have hl : ∀ j, Fr.toLocal (g.pos j) 0 = σ * (R.p j 0 - Fr.origin 0) := fun j => by
    rw [(hloc _).1, h.geo.height]
  have hR := fun q => eyeL_rightCol hU hn h3 h he (q := q)
  have hne : (rightCol (viewTwo Fr g i)).Nonempty := by
    obtain ⟨k, hk⟩ := eyeL_next h
    exact ⟨_, (hR _).2 ⟨k, hk, rfl⟩⟩
  have hend : ∀ j, R.Next j →
      (((∀ r ∈ rightCol (viewTwo Fr g i), r.1 0 ≤ Fr.toLocal (g.pos j) 0) ∨
        ∀ r ∈ rightCol (viewTwo Fr g i), Fr.toLocal (g.pos j) 0 ≤ r.1 0) ↔ R.IsEnd j) := by
    intro j hj
    have e1 : (∀ r ∈ rightCol (viewTwo Fr g i), r.1 0 ≤ Fr.toLocal (g.pos j) 0) ↔
        ∀ k, R.Next k → σ * R.p k 0 ≤ σ * R.p j 0 := by
      constructor
      · intro H k hk
        have : Fr.toLocal (g.pos k) 0 ≤ _ := H _ ((hR _).2 ⟨k, hk, rfl⟩)
        rw [hl, hl] at this; linarith
      · intro H r hr
        obtain ⟨k, hk, rfl⟩ := (hR r).1 hr
        show Fr.toLocal (g.pos k) 0 ≤ _
        rw [hl, hl]; linarith [H k hk]
    have e2 : (∀ r ∈ rightCol (viewTwo Fr g i), Fr.toLocal (g.pos j) 0 ≤ r.1 0) ↔
        ∀ k, R.Next k → σ * R.p j 0 ≤ σ * R.p k 0 := by
      constructor
      · intro H k hk
        have : _ ≤ Fr.toLocal (g.pos k) 0 := H _ ((hR _).2 ⟨k, hk, rfl⟩)
        rw [hl, hl] at this; linarith
      · intro H r hr
        obtain ⟨k, hk, rfl⟩ := (hR r).1 hr
        show _ ≤ Fr.toLocal (g.pos k) 0
        rw [hl, hl]; linarith [H k hk]
    rw [e1, e2]
    unfold Round.IsEnd
    rcases hσ with rfl | rfl
    · simp only [one_mul]; exact ⟨fun H => ⟨hj, H⟩, fun H => H.2⟩
    · simp only [neg_mul, one_mul, neg_le_neg_iff]
      exact ⟨fun H => ⟨hj, H.symm⟩, fun H => H.2.symm⟩
  have cc : ((rightCol (viewTwo Fr g i)).Nonempty ∧ ∀ q ∈ rightCol (viewTwo Fr g i),
      ((∀ r ∈ rightCol (viewTwo Fr g i), r.1 0 ≤ q.1 0) ∨
        ∀ r ∈ rightCol (viewTwo Fr g i), q.1 0 ≤ r.1 0) → q.2 = ready) ↔
      ∀ j, R.IsEnd j → g.lt j = ready := by
    constructor
    · exact fun H j hj => H.2 _ ((hR _).2 ⟨j, hj.1, rfl⟩) ((hend j hj.1).2 hj)
    · refine fun H => ⟨hne, fun q hq hq' => ?_⟩
      obtain ⟨j, hj, rfl⟩ := (hR q).1 hq
      exact H j ((hend j hj).1 hq')
  unfold failedRule
  by_cases h1 : ∀ j, R.IsEnd j → g.lt j = ready
  · rw [ite_eq_left (cc.2 h1), ite_eq_left h1]
  · rw [ite_eq_right (mt cc.1 h1), ite_eq_right h1]

/-! ### The branches of `phaseTwoRule` -/

private theorem eyeL_bTerminal {F : Multiset P} {v : FView 0}
    (h : light v = terminal) : phaseTwoRule F v = showing v ready := by
  unfold phaseTwoRule; rw [ite_eq_left h]

private theorem eyeL_bInterior {F : Multiset P} {v : FView 0}
    (h : light v = interior) : phaseTwoRule F v = showing v off := by
  unfold phaseTwoRule; rw [h, ite_eq_right (by decide), ite_eq_left rfl]

private theorem eyeL_bMove {F : Multiset P} {v : FView 0}
    (hs : ¬ sees v switchOff) (h : light v = move) :
    phaseTwoRule F v = showing v move := by
  unfold phaseTwoRule
  rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left rfl, ite_eq_right fun ⟨q, hq, h1, _⟩ => hs ⟨q, hq, h1⟩]

private theorem eyeL_bOff {F : Multiset P} {v : FView 0}
    (hs : ¬ sees v switchOff) (h : light v = off) :
    phaseTwoRule F v = offRule v := by
  unfold phaseTwoRule
  rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right hs, ite_eq_left rfl]

private theorem eyeL_bFailed {F : Multiset P} {v : FView 0}
    (hs : ¬ sees v switchOff) (h : light v = failed) :
    phaseTwoRule F v = failedRule v := by
  unfold phaseTwoRule
  rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right hs, ite_eq_right (by decide), ite_eq_left rfl]

private theorem eyeL_bReady {F : Multiset P} {v : FView 0}
    (hs : ¬ sees v switchOff) (h : light v = ready) :
    phaseTwoRule F v = readyRule F v := MobilityMatters.Survey.PatternFormation.Shared.DupEyelMemleft.bReady hs h

private theorem eyeL_bSymmetry {F : Multiset P} {v : FView 0}
    (hs : ¬ sees v switchOff) (h : light v = symmetry) :
    phaseTwoRule F v = showing v symmetry := by
  unfold phaseTwoRule
  rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right hs, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), stay, h, showing]

/-! ### The dispatcher -/

private theorem eyeL_notStage {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (h : R.EyeInv F rule g) : ¬ stageTwoRoute (viewTwo Fr g i) := by
  have hg := h.geo.fat
  rintro (h' | h' | ⟨q, hq, h'⟩ | ⟨q, hq, h'⟩)
  · exact (eyeL_colours h i).1 h'
  · exact (eyeL_colours h i).2.1 h'
  · obtain ⟨j, -, -, rfl⟩ := (mem_viewTwo hg).1 hq; exact (eyeL_colours h j).1 h'
  · obtain ⟨j, -, -, rfl⟩ := (mem_viewTwo hg).1 hq; exact (eyeL_colours h j).2.1 h'

private theorem eyeL_notSwitch {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (h : R.EyeInv F rule g) : ¬ sees (viewTwo Fr g i) switchOff := by
  rintro ⟨q, hq, h'⟩
  obtain ⟨j, -, -, rfl⟩ := (mem_viewTwo h.geo.fat).1 hq
  exact (eyeL_colours h j).2.2 h'

/-- With both eyes `terminal` an eye passes the repaired line 5. -/
private theorem eyeL_lineFive {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) {f : Fin n} (he : R.Eyes i f) (hi : g.lt i = terminal)
    (hf : g.lt f = terminal) : lineFiveTwo F (viewTwo Fr g i) := by
  have hg := h.geo.fat
  have ax := toLocal_axis hU.1 hU.2.1 hU.2.2
  have h2 := eyeL_gap hn h3
  obtain ⟨hp, hpf, hiD, hfD, hne, -⟩ := eyeL_pos h he
  have hx : (viewTwo Fr g i).own 1 = g.pos i 1 - Fr.origin 1 := ax _
  have hD := (h.eye i f he).first hi
  have hD' : ∀ j ∈ R.D, j = i ∨ j = f := fun j hj => by
    rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hD j hj with e | e
    · exact Or.inl (e.trans e1.symm)
    · exact Or.inr (e.trans e2.symm)
    · exact Or.inr (e.trans e2.symm)
    · exact Or.inl (e.trans e1.symm)
  obtain ⟨col, -, hcol⟩ := h.start
    (by rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩; exacts [e1 ▸ hi, e2 ▸ hf])
    (by rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩; exacts [e2 ▸ hf, e1 ▸ hi])
  have hout : ∀ q ∈ lights (viewTwo Fr g i), q ≠ (Fr.toLocal (g.pos f), g.lt f) →
      ∃ j, j ∉ R.D ∧ q = (Fr.toLocal (g.pos j), g.lt j) := fun q hq hqf => by
    obtain ⟨j, h1, -, rfl⟩ := (mem_viewTwo hg).1 hq
    refine ⟨j, fun hj => ?_, rfl⟩
    rcases hD' j hj with e | e
    · exact h1 e
    · exact hqf (by rw [e])
  obtain ⟨k, hk⟩ := eyeL_next h
  have hkf := eyeL_far hn h3 h hk.1
  have hkm : (Fr.toLocal (g.pos k), g.lt k) ∈ lights (viewTwo Fr g i) :=
    (mem_viewTwo hg).2 ⟨k, fun e => hk.1 (by rw [e]; exact hiD), eyeL_seesNext hn h3 h he hk, rfl⟩
  have hkne : ((Fr.toLocal (g.pos k), g.lt k) : P × Fin 10) ≠ (Fr.toLocal (g.pos f), g.lt f) :=
    fun e => by
      have := congrArg (fun q : P × Fin 10 => q.1 1) e
      simp only [ax] at this
      linarith
  have hcolour : ∀ q ∈ lights (viewTwo Fr g i), q ≠ (Fr.toLocal (g.pos f), g.lt f) →
      (∀ r ∈ lights (viewTwo Fr g i), r ≠ (Fr.toLocal (g.pos f), g.lt f) → q.1 1 ≤ r.1 1) →
      q.2 = col := fun q hq hqf hmin => by
    obtain ⟨j, hj, rfl⟩ := hout q hq hqf
    have : Fr.toLocal (g.pos j) 1 ≤ Fr.toLocal (g.pos k) 1 := hmin _ hkm hkne
    rw [ax, ax] at this
    have hN := eyeL_nextOf h hk hj (by linarith)
    show g.lt j = col
    rw [(hcol j hj).1, ite_eq_left hN]
  refine ⟨hi, _, (mem_viewTwo hg).2 ⟨f, hne.symm, eyeL_seesMate hn h3 h he, rfl⟩, ?_, hf,
    fun q hq hqf => ?_, fun q hq q' hq' h1 h1' hm hm' =>
      (hcolour q hq h1 hm).trans (hcolour q' hq' h1' hm').symm⟩
  · show Fr.toLocal (g.pos f) 1 = _
    rw [hx, ax, hp, hpf]
  · obtain ⟨j, hj, rfl⟩ := hout q hq hqf
    show _ ≤ Fr.toLocal (g.pos j) 1
    rw [hx, ax, (h.rest j hj).1, hp]
    have hroom := h.geo.room j hj
    have hc : R.D.card ≤ 2 :=
      (Finset.card_le_card (t := {i, f}) fun j hj => by
        rcases hD' j hj with e | e <;> simp [e]).trans Finset.card_le_two
    have hc' : (R.D.card : ℝ) ≤ 2 := by exact_mod_cast hc
    have c0 : (0 : ℝ) ≤ 1 / (F.card : ℝ) := by positivity
    have e1 : (1 + 1 / (F.card : ℝ)) * R.D.card ≤ (1 + 1 / (F.card : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left hc' (by linarith)
    have e2 : pairGap F = (1 + 1 / (F.card : ℝ)) * 2 := by unfold pairGap; ring
    linarith

/-! ### The *Looks* -/

private theorem eyeL_p2
    {c : Fin 10}
    (h : c = ready ∨ c = symmetry ∨ c = failed ∨ c = move) : phaseTwoColour c := by
  unfold phaseTwoColour; tauto

/-- The *Look* of an eye. -/
private theorem eyeL_lookEye {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n} {s2 : PatternRule}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) {f : Fin n} (he : R.Eyes i f) :
    ruleTwo s2 F n (oview .unlimited (fatSight n) Fr (cur g) i) =
      showing (viewTwo Fr g i) (R.table g i) := by
  have hg := h.geo.fat
  have hs := eyeL_notSwitch (Fr := Fr) (i := i) h
  have hc : ∀ j, g.lt j ≠ leader ∧ g.lt j ≠ done := fun j =>
    ⟨(eyeL_colours h j).1, (eyeL_colours h j).2.1⟩
  obtain ⟨-, -, hiD, -, hne, -⟩ := eyeL_pos h he
  have hlv : light (viewTwo Fr g i) = g.lt i := rfl
  unfold Round.table
  rw [ite_eq_left hiD]
  rcases eyeL_eyeLt h he with hi | hi | hi | hi | hi
  · rw [ite_eq_left hi]
    refine Eq.trans ?_ (eyeL_bTerminal (F := F) (hlv.trans hi))
    have hf : R.Eyes f i := by
      rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr ⟨e2, e1⟩
      · exact Or.inl ⟨e2, e1⟩
    rcases eyeL_eyeLt h hf with hf | hf
    · show dispatchTwo phaseTwoRule s2 F (viewTwo Fr g i) = _
      unfold dispatchTwo
      rw [ite_eq_right (eyeL_notStage h),
        ite_eq_left (show phaseTwoRouteTwo F (viewTwo Fr g i) from
          Or.inl (eyeL_lineFive hU hn h3 h he hi hf))]
    · exact look_phaseTwo hg s2 F hc
        (Or.inr ⟨f, hne.symm, eyeL_seesMate hn h3 h he, eyeL_p2 hf⟩)
  · rw [look_phaseTwo hg s2 F hc (Or.inl (eyeL_p2 (Or.inl hi))), eyeL_bReady hs (hlv.trans hi),
      eyeL_readyRule hU hn h3 h he, eyeL_eyeRule hU hn h3 h he,
      ite_eq_right (show ¬ g.lt i = terminal by rw [hi]; decide), ite_eq_left hi]
  · rw [look_phaseTwo hg s2 F hc (Or.inl (eyeL_p2 (Or.inr (Or.inl hi)))),
      eyeL_bSymmetry hs (hlv.trans hi), hi, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]
  · rw [look_phaseTwo hg s2 F hc (Or.inl (eyeL_p2 (Or.inr (Or.inr (Or.inl hi))))),
      eyeL_bFailed hs (hlv.trans hi), eyeL_failedRule hU hn h3 h he,
      ite_eq_right (show ¬ g.lt i = terminal by rw [hi]; decide),
      ite_eq_right (show ¬ g.lt i = ready by rw [hi]; decide), ite_eq_left hi]
  · rw [look_phaseTwo hg s2 F hc (Or.inl (eyeL_p2 (Or.inr (Or.inr (Or.inr hi))))),
      eyeL_bMove hs (hlv.trans hi), hi, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]

/-- The *Look* of a robot that is not paired off. -/
private theorem eyeL_lookOut {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n} {s2 : PatternRule}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.EyeInv F rule g) (hiD : i ∉ R.D) :
    ruleTwo s2 F n (oview .unlimited (fatSight n) Fr (cur g) i) =
      showing (viewTwo Fr g i) (R.table g i) := by
  have hg := h.geo.fat
  have h2 := eyeL_gap hn h3
  have hs := eyeL_notSwitch (Fr := Fr) (i := i) h
  have hc : ∀ j, g.lt j ≠ leader ∧ g.lt j ≠ done := fun j =>
    ⟨(eyeL_colours h j).1, (eyeL_colours h j).2.1⟩
  have hlv : light (viewTwo Fr g i) = g.lt i := rfl
  have hfar := eyeL_far hn h3 h hiD
  have eA : R.Eyes R.a R.b := Or.inl ⟨rfl, rfl⟩
  have eB : R.Eyes R.b R.a := Or.inr ⟨rfl, rfl⟩
  have hsee : R.Next i → ∀ e f, R.Eyes e f → e ≠ i ∧ SeesFatBoundary g.pos i e := fun hN e f he =>
    ⟨fun e' => hiD (by rw [← e']; exact (eyeL_pos h he).2.2.1),
      sees_comm.1 (eyeL_seesNext hn h3 h he hN)⟩
  -- a robot of the next column sees a Phase 2 colour unless both eyes are `terminal`
  have hp2 : R.Next i → ¬ (g.lt R.a = terminal ∧ g.lt R.b = terminal) →
      ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ phaseTwoColour (g.lt j) := fun hN hT => by
    rcases eyeL_eyeLt h eA with ha | ha
    · rcases eyeL_eyeLt h eB with hb | hb
      · exact absurd ⟨ha, hb⟩ hT
      · exact ⟨R.b, (hsee hN _ _ eB).1, (hsee hN _ _ eB).2, eyeL_p2 hb⟩
    · exact ⟨R.a, (hsee hN _ _ eA).1, (hsee hN _ _ eA).2, eyeL_p2 ha⟩
  unfold Round.table
  rw [ite_eq_right hiD]
  rcases eyeL_outLt h hiD with hi | hi | hi
  · rw [ite_eq_right (by rw [hi]; decide), ite_eq_left hi]
    by_cases hP : ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ phaseTwoColour (g.lt j)
    · rw [look_phaseTwo hg s2 F hc (Or.inr hP), eyeL_bOff hs (hlv.trans hi)]
      by_cases hN : R.Next i
      · exact eyeL_offNext hU hn h3 h hN
      · obtain ⟨q, hq, q1, q2⟩ := eyeL_offFar hU hn h3 h hiD hN
        unfold offRule
        rw [ite_eq_right fun H => q1 (H.2.1 q hq), ite_eq_right fun H => q2 (H.2.1 q hq),
          ite_eq_right fun H => hN H.1.1, ite_eq_right fun H => hN H.1]
    · have hT : R.Next i → g.lt R.a = terminal ∧ g.lt R.b = terminal := fun hN => by
        by_contra hc; exact hP (hp2 hN hc)
      rw [look_quiet hU hg s2 F hc hi (fun j h1 h4 h5 => hP ⟨j, h1, h4, h5⟩)
        ⟨R.a, by linarith [h.geo.eyeA]⟩ fun j hj hji => ?_]
      · rw [ite_eq_right fun H => absurd ((hT H.1.1).1.symm.trans H.2.1) (by decide),
          ite_eq_right fun H => absurd ((hT H.1).1.symm.trans H.2.2.1) (by decide)]
      · have hjD : j ∉ R.D := fun hjD => by linarith [eyeL_leD h2 h hjD]
        have hjN := (h.inter j hjD hji).1
        have hN := eyeL_nextOf h hjN hiD hj.ge
        obtain ⟨col, -, hcol⟩ := h.start (hT hN).1 (hT hN).2
        have e1 := (hcol j hjD).1
        have e2 := (hcol i hiD).1
        rw [ite_eq_left hjN, hji] at e1
        rw [ite_eq_left hN, hi, ← e1] at e2
        exact absurd e2 (by decide)
  · rw [ite_eq_left hi]
    obtain ⟨hN, hD⟩ := h.inter i hiD hi
    by_cases hT : g.lt R.a = terminal ∧ g.lt R.b = terminal
    · rw [ite_eq_left hT]
      obtain ⟨col, hcc, hcol⟩ := h.start hT.1 hT.2
      have h2 : ¬ phaseTwoRouteTwo F (viewTwo Fr g i) := by
        rintro (⟨h', -⟩ | h' | ⟨q, hq, h'⟩)
        · rw [hlv, hi] at h'; exact absurd h' (by decide)
        · rw [hlv, hi] at h'; revert h'; unfold phaseTwoColour; decide
        · obtain ⟨j, -, -, rfl⟩ := (mem_viewTwo hg).1 hq
          have h' : phaseTwoColour (g.lt j) := h'
          have hj : g.lt j = terminal ∨ g.lt j = off ∨ g.lt j = interior := by
            by_cases hj : j ∈ R.D
            · rcases hD j hj with e | e
              · rw [e]; exact Or.inl hT.1
              · rw [e]; exact Or.inl hT.2
            · rw [(hcol j hj).1]
              split_ifs
              · exact Or.inr hcc
              · exact Or.inr (Or.inl rfl)
          revert h'; unfold phaseTwoColour
          rcases hj with e | e | e <;> rw [e] <;> decide
      show dispatchTwo phaseTwoRule s2 F (viewTwo Fr g i) = _
      unfold dispatchTwo phaseOneTwo phaseOne
      rw [ite_eq_right (eyeL_notStage h), ite_eq_right h2, hlv, hi,
        ite_eq_right fun H => absurd H.1 (by decide), ite_eq_right fun H => absurd H.1 (by decide)]
      simp only []
      rw [ite_eq_right (by decide), ite_eq_right (by decide), stay, hlv, hi, showing]
    · rw [ite_eq_right hT, look_phaseTwo hg s2 F hc (Or.inr (hp2 hN hT)),
        eyeL_bInterior (hlv.trans hi)]
  · rw [ite_eq_right (by rw [hi]; decide), ite_eq_right (by rw [hi]; decide), hi,
      look_phaseTwo hg s2 F hc (Or.inl (eyeL_p2 (Or.inl hi))), eyeL_bReady hs (hlv.trans hi)]
    obtain ⟨hE, ha, hb⟩ := h.ends i hiD (Or.inl hi)
    obtain ⟨e, f, he, hef⟩ : ∃ e f, R.Eyes e f ∧ g.lt e = failed := by
      rcases ha with ha | ha
      · exact ⟨_, _, eA, ha⟩
      · rcases hb with hb | hb
        · exact ⟨_, _, eB, hb⟩
        · exact absurd ⟨ha, hb⟩ h.notBoth
    have hm : (Fr.toLocal (g.pos e), g.lt e) ∈ leftOf (viewTwo Fr g i) :=
      (eyeL_memLeft hU hg).2 ⟨e, (hsee hE.1 e f he).1, (hsee hE.1 e f he).2,
        by linarith [(eyeL_pos h he).1], rfl⟩
    unfold readyRule
    rw [ite_eq_left ⟨_, hm⟩, ite_eq_left ⟨_, hm, hef⟩]

/-- The *Look* of a robot of an older pair. -/
private theorem eyeL_lookOld {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n} {s2 : PatternRule}
    (h : R.EyeInv F rule g) (hiD : i ∈ R.D) (hi : g.lt i = move) :
    ruleTwo s2 F n (oview .unlimited (fatSight n) Fr (cur g) i) =
      showing (viewTwo Fr g i) (R.table g i) := by
  rw [look_phaseTwo h.geo.fat s2 F
    (fun j => ⟨(eyeL_colours h j).1, (eyeL_colours h j).2.1⟩)
    (Or.inl (eyeL_p2 (Or.inr (Or.inr (Or.inr hi))))), eyeL_bMove (eyeL_notSwitch h) hi]
  unfold Round.table
  rw [ite_eq_left hiD, hi, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]


/-- **Obligation 1** of `TwoPhaseTwoRule`: in a state of `EyeInv` a *Look* gives `Round.table`, and
nobody moves. -/
theorem eyeLook : EyeLook := by
  intro s2 F n hn h3 R g Fr i hU h
  have key : ruleTwo s2 F n (oview .unlimited (fatSight n) Fr (cur g) i) =
      showing (viewTwo Fr g i) (R.table g i) := by
    by_cases hiD : i ∈ R.D
    · rcases eyeL_inD h hiD with e | e | e
      · exact eyeL_lookEye hU hn h3 h (Or.inl ⟨e, rfl⟩)
      · exact eyeL_lookEye hU hn h3 h (Or.inr ⟨e, rfl⟩)
      · exact eyeL_lookOld h hiD e.2
    · exact eyeL_lookOut hU hn h3 h hiD
  unfold lookLight lookDest
  rw [key]
  exact ⟨rfl, toGlobal_own⟩

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
