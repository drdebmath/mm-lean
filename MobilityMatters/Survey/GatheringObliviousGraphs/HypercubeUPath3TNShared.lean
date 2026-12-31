module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GoodNone
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers09
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Doutviewbit
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcHdestMap
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcSchedidOk
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TnSchedidOk

@[expose] public section

/-!
# Hypercubes, round robin: declarations shared by the path-case files TN and CentreBX

Cleanup task #6425 (no proof credit).  The declarations that `HypercubeUPath3EndOutHighCOutTNTriple`,
`HypercubeUPath3EndOutHighCOutTNSafety`, `HypercubeUPath3EndOutHighCOutTNCycle` and
`HypercubeUPath3EndOutHighCOutTFQOutRCentreBX` repeated word for word now live here once; the four
files import this one (the three TN files keep their old names through `export`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helpers for #1455) | `tn_three_safe`, `tn_triple_guard`, `tn_hook_cycle` and their lemmas | PROVED (as in the files that used them) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3TNShared

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word with one coordinate flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- The conclusion of `tn_triple_guard` for one configuration and one active robot. -/
def Good (u : HRule) {d : ℕ} (forbidTwo : Bool) (c : Fin 3 → (Fin d → Bool)) (i : Fin 3) :
    Prop :=
  ∃ π : Equiv.Perm (Fin d),
    let c' := Function.update c i (hdest (c i) π (u.move d (hview .none c (c i) π)))
    Function.Injective c' ∨
      ∃ j k, (if forbidTwo then 3 else 2) ≤
        (Finset.univ.filter (fun l => (c' j) l ≠ (c' k) l)).card

/-- The Hamming distance. -/
def hd {d : ℕ} (p q : Fin d → Bool) : ℕ := (Finset.univ.filter (fun l => p l ≠ q l)).card

/-- `flipR p x` negates the coordinate `x`: its value there is `!p x`. -/
theorem flipR_at {d : ℕ} (p : Fin d → Bool) (x : Fin d) : flipR p x x = !p x := by
  simp [flipR]

/-- `flipR p x` keeps every coordinate `l ≠ x` of `p`. -/
theorem flipR_ne {d : ℕ} (p : Fin d → Bool) {x l : Fin d} (h : l ≠ x) : flipR p x l = p l := by
  simp [flipR, h]

/-- Flipping the same coordinate twice returns the word: the two moves along one edge of `Q_d`
cancel. -/
theorem flipR_flipR_self {d : ℕ} (p : Fin d → Bool) (x : Fin d) : flipR (flipR p x) x = p := by
  funext l
  by_cases h : l = x
  · subst h; simp [flipR]
  · simp [flipR, h]

/-- Flips of two coordinates commute (both orders reach the same node of `Q_d`, two flips from `p`
when `x ≠ y`). -/
theorem flipR_comm {d : ℕ} (p : Fin d → Bool) (x y : Fin d) :
    flipR (flipR p x) y = flipR (flipR p y) x := by
  funext l
  simp only [flipR]
  cases p l <;> cases decide (l = x) <;> cases decide (l = y) <;> rfl

/-- Distinct coordinates give distinct neighbours: `flipR p x = flipR p y` forces `x = y` (compare
the coordinate `x`). Used to show that an answer `f`, `e` or `j ≠ b` read in the frame `π` does not
lead onto an occupied neighbour. -/
theorem flipR_inj {d : ℕ} {p : Fin d → Bool} {x y : Fin d} (h : flipR p x = flipR p y) :
    x = y := by
  by_contra hne
  have := congrFun h x
  rw [flipR_at, flipR_ne p hne] at this
  cases hpx : p x <;> simp [hpx] at this

/-- The answer `some j`, read in the frame `π` of a robot at `p`, moves it along the coordinate `π
j` of the hypercube: `hdest p π (some j) = flipR p (π j)`. With `hdest p π none = p` this is the
only way a robot changes node. -/
theorem hdest_some {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip.hdest_some_xor p π j

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem hview_none' {d k : ℕ} (c : Fin k → (Fin d → Bool)) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Doutviewbit.hview_none_bit c p π z

/-- **Equal occupancies give equal views** (no multiplicity detection, three robots). If, for every
word `z` of the frame, `z` is occupied in the frame `π` of a robot at `s` in `c` exactly when it is
occupied in the identity frame of a robot at `s0` in `c0`, then the two views `hview .none` agree;
the rule then gives the same answer to both. Built on `hview_none'`. -/
theorem view_match {d : ℕ} (c c0 : Fin 3 → (Fin d → Bool)) (s s0 : Fin d → Bool)
    (π : Equiv.Perm (Fin d))
    (h : ∀ z, (∃ m, c m = hframe s π z) ↔ (∃ m, c0 m = hframe s0 1 z)) :
    hview .none c s π = hview .none c0 s0 1 := by
  funext z
  rw [hview_none', hview_none']
  by_cases h1 : ∃ m, c m = hframe s π z
  · have h2 : ∃ m, c0 m = hframe s0 1 z := (h z).1 h1
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ ∃ m, c0 m = hframe s0 1 z := fun h2 => h1 ((h z).2 h2)
    simp only [h1, h2, ↓reduceIte]

/-- The node `X` is the word `z` of the frame of a robot at `s` through `π` iff `z` is the relative
word of `X`: `z l = s (π l) ⊕ X (π l)` for every coordinate `l` (`hframe` inverted). -/
theorem frame_eq_iff {d : ℕ} (s X : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (z : Fin d → Bool) :
    X = hframe s π z ↔ (fun l => xor (s (π l)) (X (π l))) = z := by
  constructor
  · intro h
    subst h
    funext l
    show xor (s (π l)) (xor (s (π l)) (z (π.symm (π l)))) = z l
    rw [Equiv.symm_apply_apply]
    cases s (π l) <;> cases z l <;> rfl
  · intro h
    subst h
    funext l
    show X l = xor (s l) (xor (s (π (π.symm l))) (X (π (π.symm l))))
    rw [Equiv.apply_symm_apply]
    cases s l <;> cases X l <;> rfl

/-- **Equal relative words.** If the relative word of `X` in the frame `(s, π)` equals the relative
word of `X0` in the identity frame of `s0` (coordinatewise, the hypothesis `h`), then `X` stands at
the frame word `z` iff `X0` does. This is the step `view_match` is fed with, one occupied node at a
time. -/
theorem frame_match {d : ℕ} {s X s0 X0 : Fin d → Bool} {π : Equiv.Perm (Fin d)}
    (z : Fin d → Bool) (h : ∀ l, xor (s (π l)) (X (π l)) = xor (s0 l) (X0 l)) :
    (X = hframe s π z ↔ X0 = hframe s0 1 z) := by
  rw [frame_eq_iff, frame_eq_iff]
  try simp only [Equiv.Perm.one_apply]
  constructor
  · intro h'; rw [← h']; exact (funext h).symm
  · intro h'; rw [← h']; exact funext h

/-- A word is occupied by the configuration `![A, B, C]` iff it is `A`, `B` or `C`. -/
theorem ex3 {d : ℕ} (A B C X : Fin d → Bool) :
    (∃ m, ![A, B, C] m = X) ↔ (A = X ∨ B = X ∨ C = X) := by
  constructor
  · rintro ⟨m, hm⟩
    fin_cases m
    · exact Or.inl (by simpa using hm)
    · exact Or.inr (Or.inl (by simpa using hm))
    · exact Or.inr (Or.inr (by simpa using hm))
  · rintro (h | h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩

/-- A word is occupied by `c` iff it is `c i`, `c jp` or `c jq`, when every index of `Fin 3` is one
of `i, jp, jq` (`hcov`). -/
theorem ex_cov {d : ℕ} (c : Fin 3 → (Fin d → Bool)) (i jp jq : Fin 3)
    (hcov : ∀ m, m = i ∨ m = jp ∨ m = jq) (X : Fin d → Bool) :
    (∃ m, c m = X) ↔ (c i = X ∨ c jp = X ∨ c jq = X) := by
  constructor
  · rintro ⟨m, hm⟩
    rcases hcov m with h | h | h <;> rw [h] at hm <;> tauto
  · rintro (h | h | h)
    exacts [⟨i, h⟩, ⟨jp, h⟩, ⟨jq, h⟩]

/-- If `π r = ρ`, then `π l = ρ` iff `l = r` (as `decide`). Rewrites the coordinate flipped in the
global word `flipR (c i) ρ` into the reference coordinate `r` of the frame. -/
theorem dec_perm {d : ℕ} (π : Equiv.Perm (Fin d)) {r ρ : Fin d} (h : π r = ρ) (l : Fin d) :
    decide (π l = ρ) = decide (l = r) := by
  subst h; simp

/-- **A frame sending two reference coordinates to two given ones.** For distinct `x1, x2` and
distinct `v1, v2` there is a permutation `π` of the coordinates with `π x1 = v1` and `π x2 = v2`,
built from two `Equiv.swap`s. In `good_both` and `good_one_E` it maps the reference directions `a,
b` to the directions `α, β` of the actual configuration. -/
theorem perm2 {d : ℕ} (x1 x2 v1 v2 : Fin d) (hx : x1 ≠ x2) (hv : v1 ≠ v2) :
    ∃ π : Equiv.Perm (Fin d), π x1 = v1 ∧ π x2 = v2 := by
  refine ⟨Equiv.swap (Equiv.swap x1 v1 x2) v2 * Equiv.swap x1 v1, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne _ hv
    intro h
    apply hx
    apply (Equiv.swap x1 v1).injective
    rw [Equiv.swap_apply_left]
    exact h
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- **A frame sending three reference coordinates to three given ones.** For pairwise distinct `x1,
x2, x3` and pairwise distinct `v1, v2, v3` there is a permutation `π` with `π x1 = v1`, `π x2 = v2`,
`π x3 = v3` (the frame of `perm2` followed by one more swap). In `good_one_hook` it maps `a, b, e`
to `γ, α, δ`. -/
theorem perm3 {d : ℕ} (x1 x2 x3 v1 v2 v3 : Fin d) (hx12 : x1 ≠ x2) (hx31 : x3 ≠ x1)
    (hx32 : x3 ≠ x2) (hv12 : v1 ≠ v2) (hv31 : v3 ≠ v1) (hv32 : v3 ≠ v2) :
    ∃ π : Equiv.Perm (Fin d), π x1 = v1 ∧ π x2 = v2 ∧ π x3 = v3 := by
  obtain ⟨σ, h1, h2⟩ := perm2 x1 x2 v1 v2 hx12 hv12
  refine ⟨Equiv.swap (σ x3) v3 * σ, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, h1]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; apply hx31; apply σ.injective; rw [h1]; exact h.symm
    · exact fun h => hv31 h.symm
  · rw [Equiv.Perm.mul_apply, h2]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; apply hx32; apply σ.injective; rw [h2]; exact h.symm
    · exact fun h => hv32 h.symm
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- On a coordinate where `p` and `q` differ, `q l = !p l` (words are Boolean). -/
theorem q_of_mem {d : ℕ} {p q : Fin d → Bool} {l : Fin d}
    (h : l ∈ Finset.univ.filter (fun l => p l ≠ q l)) : q l = !p l := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  cases hp : p l <;> cases hq : q l <;> simp_all

/-- On a coordinate where `p` and `q` do not differ, `q l = p l`. -/
theorem q_of_not_mem {d : ℕ} {p q : Fin d → Bool} {l : Fin d}
    (h : l ∉ Finset.univ.filter (fun l => p l ≠ q l)) : q l = p l := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
  exact h.symm

/-- **Distance one.** Two distinct words at Hamming distance at most `1` are neighbours in `Q_d`: `q
= flipR p β` for some coordinate `β`. -/
theorem near1 {d : ℕ} (p q : Fin d → Bool) (h : hd p q ≤ 1) (hne : p ≠ q) :
    ∃ β, q = flipR p β := by
  have h0 : hd p q ≠ 0 := by
    intro h0
    apply hne
    funext l
    by_contra hl
    have hm : l ∈ Finset.univ.filter (fun l => p l ≠ q l) := by simp [hl]
    rw [Finset.card_eq_zero.mp h0] at hm
    simp at hm
  obtain ⟨β, hβ⟩ := Finset.card_eq_one.mp (show hd p q = 1 by omega)
  refine ⟨β, funext fun l => ?_⟩
  by_cases hl : l = β
  · rw [hl, flipR_at]
    exact q_of_mem (by rw [hβ]; exact Finset.mem_singleton_self _)
  · rw [flipR_ne p hl]
    exact q_of_not_mem (by rw [hβ]; simpa using hl)

/-- **Distance two.** Two words at Hamming distance exactly `2` are two flips apart: `q = flipR
(flipR p γ) δ` for some coordinates `γ, δ` (distinct, from `Finset.card_eq_two`, though only the
equation is returned). -/
theorem near2 {d : ℕ} (p q : Fin d → Bool) (h : hd p q = 2) :
    ∃ γ δ, q = flipR (flipR p γ) δ := by
  obtain ⟨γ, δ, hγδ, hs⟩ := Finset.card_eq_two.mp h
  refine ⟨γ, δ, funext fun l => ?_⟩
  by_cases h1 : l = γ
  · have h2 : l ≠ δ := by rw [h1]; exact hγδ
    rw [flipR_ne _ h2, h1, flipR_at]
    exact q_of_mem (by rw [hs]; simp)
  · by_cases h2 : l = δ
    · have hδγ : δ ≠ γ := fun h => hγδ h.symm
      rw [h2, flipR_at, flipR_ne p hδγ]
      exact q_of_mem (by rw [hs]; simp)
    · rw [flipR_ne _ h2, flipR_ne p h1]
      exact q_of_not_mem (by rw [hs]; simp [h1, h2])

/-- Moving one robot keeps the three sites distinct: if `c` is injective and the new node `D` of
robot `i` differs from the node of every other robot `m ≠ i`, then `Function.update c i D` is
injective. -/
theorem inj_update {d : ℕ} {c : Fin 3 → (Fin d → Bool)} (hc : Function.Injective c)
    (i : Fin 3) (D : Fin d → Bool) (hD : ∀ m, m ≠ i → D ≠ c m) :
    Function.Injective (Function.update c i D) :=
  Shared.GoodNone.inj_update hc i D hD

/-- **The move lands on no other site.** With the frame `π`, if the destination of the active robot
`i` differs from the nodes `c jp` and `c jq` of the two other robots (`h1`, `h2`, with `hcov`: these
are all robots), the three sites stay distinct, so `Good` holds by its first disjunct (via
`inj_update`). -/
theorem good_of_two (u : HRule) {d : ℕ} (forbidTwo : Bool) (c : Fin 3 → (Fin d → Bool))
    (hc : Function.Injective c) (i jp jq : Fin 3) (hcov : ∀ m, m = i ∨ m = jp ∨ m = jq)
    (π : Equiv.Perm (Fin d))
    (h1 : hdest (c i) π (u.move d (hview .none c (c i) π)) ≠ c jp)
    (h2 : hdest (c i) π (u.move d (hview .none c (c i) π)) ≠ c jq) :
    Good u forbidTwo c i :=
  Shared.GoodNone.good_of_two u forbidTwo c hc i jp jq hcov π h1 h2

/-- **The other two sites are far apart.** If the robots `j, k`, both different from the active
robot `i`, are at Hamming distance at least `3` (`2` when `forbidTwo` is false), then `Good` holds
with any frame (here the identity `1`) by its second disjunct: robots `j` and `k` do not move. -/
theorem good_of_far (u : HRule) {d : ℕ} (forbidTwo : Bool) (c : Fin 3 → (Fin d → Bool))
    (i j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i)
    (h : (if forbidTwo then 3 else 2) ≤ hd (c j) (c k)) : Good u forbidTwo c i := by
  refine ⟨1, ?_⟩
  intro c'
  refine Or.inr ⟨j, k, ?_⟩
  have ej : c' j = c j := Function.update_of_ne hj _ _
  have ek : c' k = c k := Function.update_of_ne hk _ _
  rw [ej, ek]
  exact h

/-- **The active robot has no occupied neighbour.** If neither `c jp` nor `c jq` is a neighbour
`flipR (c i) α` of `c i` (`hp`, `hq`), then under the identity frame the robot either stays (on its
own node, distinct from the others by `hc`) or moves to a neighbour (not occupied); `Good` holds by
`good_of_two`. -/
theorem good_none (u : HRule) {d : ℕ} (forbidTwo : Bool) (c : Fin 3 → (Fin d → Bool))
    (hc : Function.Injective c) (i jp jq : Fin 3) (hcov : ∀ m, m = i ∨ m = jp ∨ m = jq)
    (hip : jp ≠ i) (hiq : jq ≠ i)
    (hp : ∀ α, c jp ≠ flipR (c i) α) (hq : ∀ α, c jq ≠ flipR (c i) α) :
    Good u forbidTwo c i :=
  Shared.GoodNone.good_none_core u forbidTwo c hc i jp jq hcov hip hiq hp hq

/-- **Case `P₃` centre.** The active robot `i` has both other robots as neighbours, along `α` and
`β` (`hp`, `hq`; `α ≠ β` since the sites are distinct). The frame `π` with `π a = α`, `π b = β`
(`perm2`) gives it the view of the centre `y` of the reference path `![flipR y a, y, flipR y b]`
(`view_match`, `frame_match`). There the rule answers `f ∉ {a, b}` (`hC`), so it moves along `π f ∉
{α, β}` and lands on neither neighbour; `Good` holds by `good_of_two`. -/
theorem good_both (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b : Fin d) (hab : a ≠ b)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (forbidTwo : Bool) (c : Fin 3 → (Fin d → Bool)) (hc : Function.Injective c)
    (i jp jq : Fin 3) (hcov : ∀ m, m = i ∨ m = jp ∨ m = jq) (hpq : jp ≠ jq)
    (α β : Fin d) (hp : c jp = flipR (c i) α) (hq : c jq = flipR (c i) β) :
    Good u forbidTwo c i := by
  have hαβ : α ≠ β := by
    rintro rfl; exact hpq (hc (hp.trans hq.symm))
  obtain ⟨π, hπa, hπb⟩ := perm2 a b α β hab hαβ
  have hv : hview .none c (c i) π = hview .none ![flipR y a, y, flipR y b] y 1 := by
    apply view_match
    intro z
    have e1 : (c i = hframe (c i) π z ↔ y = hframe y 1 z) := frame_match z (by
      intro l
      generalize c i (π l) = S; generalize y l = Y
      cases S <;> cases Y <;> rfl)
    have e2 : (c jp = hframe (c i) π z ↔ flipR y a = hframe y 1 z) := frame_match z (by
      intro l; rw [hp]
      simp only [flipR, dec_perm π hπa l]
      generalize c i (π l) = S; generalize y l = Y
      generalize decide (l = a) = A; generalize decide (l = b) = B
      cases S <;> cases Y <;> cases A <;> cases B <;> rfl)
    have e3 : (c jq = hframe (c i) π z ↔ flipR y b = hframe y 1 z) := frame_match z (by
      intro l; rw [hq]
      simp only [flipR, dec_perm π hπb l]
      generalize c i (π l) = S; generalize y l = Y
      generalize decide (l = a) = A; generalize decide (l = b) = B
      cases S <;> cases Y <;> cases A <;> cases B <;> rfl)
    rw [ex_cov c i jp jq hcov, ex3, e1, e2, e3]
    all_goals tauto
  apply good_of_two u forbidTwo c hc i jp jq hcov π
  · rw [hv, hC, hdest_some, hp]
    intro h
    exact hfa (π.injective ((flipR_inj h).trans hπa.symm))
  · rw [hv, hC, hdest_some, hq]
    intro h
    exact hfb (π.injective ((flipR_inj h).trans hπb.symm))

/-- **Case endpoint of a `P₃`.** The robot at `c jp` is a neighbour of the active robot along `α`
(`hp`), the robot at `c jq` is not a neighbour of `c i` (`hq`) but a neighbour of `c jp` along `β`
(`hqb`; `α ≠ β` since `c jq ≠ c i`). The frame `π` with `π a = α`, `π b = β` gives the active robot
the view of the endpoint `flipR y a` of the reference path `![flipR y a, y, flipR y b]` (`c i ↦
flipR y a`, `c jp ↦ y`, `c jq ↦ flipR y b`). There the rule answers `e ≠ a` (`hE`), so the robot
does not land on `c jp`, and it cannot land on `c jq`, which is not a neighbour; `Good` holds by
`good_of_two`. -/
theorem good_one_E (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b e : Fin d) (hab : a ≠ b)
    (hea : e ≠ a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (forbidTwo : Bool) (c : Fin 3 → (Fin d → Bool)) (hc : Function.Injective c)
    (i jp jq : Fin 3) (hcov : ∀ m, m = i ∨ m = jp ∨ m = jq) (hiq : jq ≠ i)
    (α : Fin d) (hp : c jp = flipR (c i) α) (hq : ∀ β, c jq ≠ flipR (c i) β)
    (β : Fin d) (hqb : c jq = flipR (c jp) β) : Good u forbidTwo c i := by
  have hαβ : α ≠ β := by
    rintro rfl
    apply hiq; apply hc; rw [hqb, hp, flipR_flipR_self]
  obtain ⟨π, hπa, hπb⟩ := perm2 a b α β hab hαβ
  have hv : hview .none c (c i) π =
      hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
    apply view_match
    intro z
    have e1 : (c i = hframe (c i) π z ↔ flipR y a = hframe (flipR y a) 1 z) :=
      frame_match z (by
        intro l
        simp only [flipR]
        generalize c i (π l) = S; generalize y l = Y
        generalize decide (l = a) = A; generalize decide (l = b) = B
        cases S <;> cases Y <;> cases A <;> cases B <;> rfl)
    have e2 : (c jp = hframe (c i) π z ↔ y = hframe (flipR y a) 1 z) := frame_match z (by
      intro l; rw [hp]
      simp only [flipR, dec_perm π hπa l]
      generalize c i (π l) = S; generalize y l = Y
      generalize decide (l = a) = A; generalize decide (l = b) = B
      cases S <;> cases Y <;> cases A <;> cases B <;> rfl)
    have e3 : (c jq = hframe (c i) π z ↔ flipR y b = hframe (flipR y a) 1 z) :=
      frame_match z (by
        intro l; rw [hqb, hp]
        simp only [flipR, dec_perm π hπa l, dec_perm π hπb l]
        generalize c i (π l) = S; generalize y l = Y
        generalize decide (l = a) = A; generalize decide (l = b) = B
        cases S <;> cases Y <;> cases A <;> cases B <;> rfl)
    rw [ex_cov c i jp jq hcov, ex3, e1, e2, e3]
  apply good_of_two u forbidTwo c hc i jp jq hcov π
  · rw [hv, hE, hdest_some, hp]
    intro h
    exact hea (π.injective ((flipR_inj h).trans hπa.symm))
  · rw [hv, hE, hdest_some]
    exact fun h => hq _ h.symm

/-- **Case hook (only when `forbidTwo`).** The robot at `c jp` is a neighbour of the active robot
along `α` (`hp`), the robot at `c jq` is not a neighbour of `c i` (`hq`) and is two flips `γ, δ`
from `c jp` (`hqd`); then `γ, δ, α` are pairwise distinct. The frame `π` with `π a = γ`, `π b = α`,
`π e = δ` (`perm3`) gives the active robot the view of `flipR y b` in the reference hook `![flipR
(flipR y a) e, y, flipR y b]` (`c i ↦ flipR y b`, `c jp ↦ y`, `c jq ↦ flipR (flipR y a) e`). By
`hHook` (applied with `hF : forbidTwo = true`) the rule does not answer `b`, so the robot stays or
moves along a direction other than `α`: it lands neither on `c jp` nor on the non-neighbour `c jq`;
`Good` holds by `good_of_two`. -/
theorem good_one_hook (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b e : Fin d) (hab : a ≠ b)
    (hea : e ≠ a) (heb : e ≠ b) (forbidTwo : Bool)
    (hHook : forbidTwo = true →
      u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) ≠ some b)
    (hF : forbidTwo = true)
    (c : Fin 3 → (Fin d → Bool)) (hc : Function.Injective c) (i jp jq : Fin 3)
    (hcov : ∀ m, m = i ∨ m = jp ∨ m = jq) (hip : jp ≠ i) (hiq : jq ≠ i) (hpq : jp ≠ jq)
    (α : Fin d) (hp : c jp = flipR (c i) α) (hq : ∀ β, c jq ≠ flipR (c i) β)
    (γ δ : Fin d) (hqd : c jq = flipR (flipR (c jp) γ) δ) : Good u forbidTwo c i := by
  have hγδ : γ ≠ δ := by
    rintro rfl
    apply hpq; apply hc; rw [hqd, flipR_flipR_self]
  have hγα : γ ≠ α := by
    rintro rfl
    exact hq δ (by rw [hqd, hp, flipR_flipR_self])
  have hδα : δ ≠ α := by
    rintro rfl
    exact hq γ (by rw [hqd, hp, flipR_comm, flipR_flipR_self])
  obtain ⟨π, hπa, hπb, hπe⟩ :=
    perm3 a b e γ α δ hab hea heb hγα (fun h => hγδ h.symm) hδα
  have hv : hview .none c (c i) π =
      hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1 := by
    apply view_match
    intro z
    have e1 : (c i = hframe (c i) π z ↔ flipR y b = hframe (flipR y b) 1 z) :=
      frame_match z (by
        intro l
        simp only [flipR]
        generalize c i (π l) = S; generalize y l = Y
        generalize decide (l = a) = A; generalize decide (l = b) = B
        generalize decide (l = e) = E
        cases S <;> cases Y <;> cases A <;> cases B <;> cases E <;> rfl)
    have e2 : (c jp = hframe (c i) π z ↔ y = hframe (flipR y b) 1 z) := frame_match z (by
      intro l; rw [hp]
      simp only [flipR, dec_perm π hπb l]
      generalize c i (π l) = S; generalize y l = Y
      generalize decide (l = a) = A; generalize decide (l = b) = B
      generalize decide (l = e) = E
      cases S <;> cases Y <;> cases A <;> cases B <;> cases E <;> rfl)
    have e3 : (c jq = hframe (c i) π z ↔ flipR (flipR y a) e = hframe (flipR y b) 1 z) :=
      frame_match z (by
        intro l; rw [hqd, hp]
        simp only [flipR, dec_perm π hπa l, dec_perm π hπb l, dec_perm π hπe l]
        generalize c i (π l) = S; generalize y l = Y
        generalize decide (l = a) = A; generalize decide (l = b) = B
        generalize decide (l = e) = E
        cases S <;> cases Y <;> cases A <;> cases B <;> cases E <;> rfl)
    rw [ex_cov c i jp jq hcov, ex3, e1, e2, e3]
    all_goals tauto
  have hmv := hHook hF
  rw [← hv] at hmv
  cases hm : u.move d (hview .none c (c i) π) with
  | none =>
    apply good_of_two u forbidTwo c hc i jp jq hcov π
    · rw [hm]; show c i ≠ c jp; exact fun h => hip (hc h).symm
    · rw [hm]; show c i ≠ c jq; exact fun h => hiq (hc h).symm
  | some j =>
    have hjb : j ≠ b := fun h => hmv (by rw [hm, h])
    apply good_of_two u forbidTwo c hc i jp jq hcov π
    · rw [hm, hdest_some, hp]
      intro h
      exact hjb (π.injective ((flipR_inj h).trans hπb.symm))
    · rw [hm, hdest_some]
      exact fun h => hq _ h.symm

/-- **`Good` for one active robot `i`**, the two other robots being `jp, jq` (`hcov`, all three
distinct). If the other two sites are at distance at least `3` (`2` when `forbidTwo` is false),
`good_of_far`. Otherwise they are one flip apart, or (only when `forbidTwo`) two flips apart
(`near1`, `near2`). Then by the occupied neighbours of `c i`: both (`good_both`), exactly one, with
the far site one flip from it (`good_one_E`) or two flips from it (`good_one_hook`), in either order
of `jp, jq` (`hcov'`), or none (`good_none`). The hypotheses are those of `tn_triple_guard`. -/
theorem core (u : HRule) {d : ℕ} (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (forbidTwo : Bool)
    (hHook : forbidTwo = true →
      u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) ≠ some b)
    (c : Fin 3 → (Fin d → Bool)) (hc : Function.Injective c) (i jp jq : Fin 3)
    (hcov : ∀ m, m = i ∨ m = jp ∨ m = jq) (hip : jp ≠ i) (hiq : jq ≠ i) (hpq : jp ≠ jq) :
    Good u forbidTwo c i := by
  by_cases hfar : (if forbidTwo then 3 else 2) ≤ hd (c jp) (c jq)
  · exact good_of_far u forbidTwo c i jp jq hip hiq hfar
  have hne : c jp ≠ c jq := fun h => hpq (hc h)
  have hnear : (∃ β, c jq = flipR (c jp) β) ∨
      (forbidTwo = true ∧ ∃ γ δ, c jq = flipR (flipR (c jp) γ) δ) := by
    cases forbidTwo
    · left
      simp only [Bool.false_eq_true, ↓reduceIte, not_le] at hfar
      exact near1 _ _ (by omega) hne
    · simp only [↓reduceIte, not_le] at hfar
      rcases (by omega : hd (c jp) (c jq) ≤ 1 ∨ hd (c jp) (c jq) = 2) with h | h
      · exact Or.inl (near1 _ _ h hne)
      · exact Or.inr ⟨rfl, near2 _ _ h⟩
  have hnear' : (∃ β, c jp = flipR (c jq) β) ∨
      (forbidTwo = true ∧ ∃ γ δ, c jp = flipR (flipR (c jq) γ) δ) := by
    rcases hnear with ⟨β, h⟩ | ⟨hF, γ, δ, h⟩
    · exact Or.inl ⟨β, by rw [h, flipR_flipR_self]⟩
    · exact Or.inr ⟨hF, δ, γ, by rw [h, flipR_flipR_self, flipR_flipR_self]⟩
  have hcov' : ∀ m, m = i ∨ m = jq ∨ m = jp := fun m => by
    rcases hcov m with h | h | h
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
  by_cases hsp : ∃ α, c jp = flipR (c i) α
  · obtain ⟨α, hα⟩ := hsp
    by_cases hsq : ∃ β, c jq = flipR (c i) β
    · obtain ⟨β, hβ⟩ := hsq
      exact good_both u y a b hab f hfa hfb hC forbidTwo c hc i jp jq hcov hpq α β hα hβ
    · replace hsq : ∀ β, c jq ≠ flipR (c i) β := fun β h => hsq ⟨β, h⟩
      rcases hnear with ⟨β, h⟩ | ⟨hF, γ, δ, h⟩
      · exact good_one_E u y a b e hab hea hE forbidTwo c hc i jp jq hcov hiq α hα hsq β h
      · exact good_one_hook u y a b e hab hea heb forbidTwo hHook hF c hc i jp jq hcov
          hip hiq hpq α hα hsq γ δ h
  · replace hsp : ∀ α, c jp ≠ flipR (c i) α := fun α h => hsp ⟨α, h⟩
    by_cases hsq : ∃ β, c jq = flipR (c i) β
    · obtain ⟨β, hβ⟩ := hsq
      rcases hnear' with ⟨α, h⟩ | ⟨hF, γ, δ, h⟩
      · exact good_one_E u y a b e hab hea hE forbidTwo c hc i jq jp hcov' hip β hβ hsp α h
      · exact good_one_hook u y a b e hab hea heb forbidTwo hHook hF c hc i jq jp hcov'
          hiq hip (fun h' => hpq h'.symm) β hβ hsp γ δ h
    · replace hsq : ∀ β, c jq ≠ flipR (c i) β := fun β h => hsq ⟨β, h⟩
      exact good_none u forbidTwo c hc i jp jq hcov hip hiq hsp hsq

/-- **The move that reduces three sites keeps them apart** ([Cicerone2025Gathering], Corollary 1
p.8; helper for #1455). Let the rule `u` answer, with the reference directions `a ≠ b` and `e ∉ {a,
b}`: `e` at the endpoint `flipR y a` of the path `![flipR y a, y, flipR y b]` (`hE`), some `f ∉ {a,
b}` at its centre `y` (`hC`), and, when `forbidTwo`, not `b` at the robot `flipR y b` of the hook
`![flipR (flipR y a) e, y, flipR y b]` (`hHook`). Then for every three distinct sites `c` on `Q_d`
and every active robot `i`, the adversary has a frame `π` after whose move either the three sites
are still distinct, or some two sites are at Hamming distance at least `3` (`2` when `forbidTwo` is
false). This is `Good u forbidTwo c i`, proved by `core` with the two other indices of `Fin 3`. -/
theorem tn_triple_guard (u : HRule) {d : ℕ} (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (forbidTwo : Bool)
    (hHook : forbidTwo = true → u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) ≠ some b) :
    ∀ (c : Fin 3 → (Fin d → Bool)) (i : Fin 3), Function.Injective c →
    ∃ π : Equiv.Perm (Fin d),
      let c' := Function.update c i (hdest (c i) π (u.move d (hview .none c (c i) π)))
      Function.Injective c' ∨
        ∃ j k, (if forbidTwo then 3 else 2) ≤ (Finset.univ.filter (fun l => (c' j) l ≠ (c' k) l)).card := by
  intro c i hc
  fin_cases i
  · exact core u y a b e hab hea heb hE f hfa hfb hC forbidTwo hHook c hc _ 1 2
      (by decide) (by decide) (by decide) (by decide)
  · exact core u y a b e hab hea heb hE f hfa hfb hC forbidTwo hHook c hc _ 0 2
      (by decide) (by decide) (by decide) (by decide)
  · exact core u y a b e hab hea heb hE f hfa hfb hC forbidTwo hHook c hc _ 0 1
      (by decide) (by decide) (by decide) (by decide)

/-- The words of `Q_d`. -/
abbrev TW (d : ℕ) := Fin d → Bool

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def tn_actId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

open MobilityMatters.Schedule in
/-- The round robin `0, 1, …, k - 1`. -/
def tn_schedId (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) := fun t => {tn_actId k hk t}

open MobilityMatters.Schedule in
/-- **The round robin is admitted**: `tn_schedId k hk` is allowed by the sequential scheduler
with the round-robin order of `axes_hypercube_rr`.  Sequential: round `t` activates the single
robot `tn_actId k hk t`, and robot `a` is active again at round `t * k + a ≥ t`.  Round robin:
the fixed cyclic order is the identity permutation `1`, since round `t` with `t % k = j`
activates `j`.  Used by `tn_mkExec`. -/
theorem tn_schedId_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (tn_schedId k hk) :=
  Shared.TnSchedidOk.roundRobin_schedId_ok k (tn_actId k hk) (fun _ => rfl)

/-- **An execution from a recursion**: positions that follow the rule, one robot per round in
the order `0, 1, …, k - 1`, with the adversary's frames `F`. -/
def tn_mkExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → TW d) (u : HRule)
    (pos : ℕ → Fin k → TW d) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (tn_actId k hk t)
      (hdest (pos t (tn_actId k hk t)) (F t (tn_actId k hk t))
        (u.move d (hview .none (pos t) (pos t (tn_actId k hk t))
          (F t (tn_actId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := tn_schedId k hk
  frame := F
  start := h0
  sched := tn_schedId_ok k hk
  step_active t j hj := by
    have hj' : j = tn_actId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ tn_actId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- The Hamming distance of two words. -/
def tdist {d : ℕ} (x z : TW d) : ℕ := (Finset.univ.filter (fun l => x l ≠ z l)).card

/-- The word `x` with the coordinate `m` flipped. -/
def flipW {d : ℕ} (x : TW d) (m : Fin d) : TW d := fun l => xor (x l) (decide (l = m))

/-- The Hamming distance is symmetric. -/
theorem tdist_comm {d : ℕ} (x z : TW d) : tdist x z = tdist z x := by
  unfold tdist
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Ne.symm, Ne.symm⟩

/-- Two words at Hamming distance at least `1` are different nodes. -/
theorem ne_of_tdist {d : ℕ} {x z : TW d} (h : 1 ≤ tdist x z) : x ≠ z := by
  rintro rfl
  simp [tdist] at h

/-- A flip changes the distance by at most one (the difference set with the flipped
coordinate erased stays a difference set). -/
theorem tdist_flip {d : ℕ} (x z : TW d) (m : Fin d) : tdist x z ≤ tdist (flipW x m) z + 1 := by
  unfold tdist
  have hsub : (Finset.univ.filter (fun l => x l ≠ z l)).erase m ⊆
      Finset.univ.filter (fun l => flipW x m l ≠ z l) := by
    intro l hl
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    simp [flipW, hl.1, hl.2]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun l => x l ≠ z l)) (a := m)
  omega

/-- Flipping one coordinate changes the word: a move along an edge leaves the node. -/
theorem flipW_ne {d : ℕ} (x : TW d) (m : Fin d) : flipW x m ≠ x := by
  intro h
  have := congrFun h m
  simp only [flipW, decide_true] at this
  revert this
  cases x m <;> decide

/-- With the frame `1` (the identity permutation), the answer `some m` moves the robot along
coordinate `m`: its destination is `flipW x m`. -/
theorem hdest_one_some {d : ℕ} (x : TW d) (m : Fin d) : hdest x 1 (some m) = flipW x m := by
  funext l
  rfl

/-- With the frame `1`, the word `Y` of the frame of a robot at `p` is the node `p ⊕ Y`. -/
theorem hframe_one {d : ℕ} (p Y : TW d) : hframe p 1 Y = fun l => xor (p l) (Y l) := by
  funext l
  rfl

/-- Three pairwise distinct indices `i, r, ρ` cover `Fin 3` (checked by `decide`). -/
theorem fin3_cases : ∀ i r ρ a : Fin 3, i ≠ r → i ≠ ρ → r ≠ ρ → a = i ∨ a = r ∨ a = ρ := by
  decide

/-- A state of three robots is injective as soon as three robots `i, r, ρ` stand on pairwise
distinct nodes (the three indices are then all of `Fin 3`, `fin3_cases`). -/
theorem inj_of3 {α : Type*} (f : Fin 3 → α) {i r ρ : Fin 3} (e1 : f i ≠ f r) (e2 : f i ≠ f ρ)
    (e3 : f r ≠ f ρ) : Function.Injective f := by
  have h1 : i ≠ r := fun h => e1 (h ▸ rfl)
  have h2 : i ≠ ρ := fun h => e2 (h ▸ rfl)
  have h3 : r ≠ ρ := fun h => e3 (h ▸ rfl)
  intro a b hab
  rcases fin3_cases i r ρ a h1 h2 h3 with ha | ha | ha <;>
  rcases fin3_cases i r ρ b h1 h2 h3 with hb | hb | hb <;>
  rw [ha, hb] at hab ⊢ <;>
  first | rfl | exact absurd hab e1 | exact absurd hab.symm e1 | exact absurd hab e2 | exact absurd hab.symm e2 | exact absurd hab e3 | exact absurd hab.symm e3

/-- A non-injective state of three robots lies on the two sites of any two robots apart. -/
theorem cover3 {α : Type*} (c : Fin 3 → α) (hni : ¬ Function.Injective c) {j k : Fin 3}
    (hjk : c j ≠ c k) (r : Fin 3) : c r = c j ∨ c r = c k := by
  by_contra h
  push Not at h
  exact hni (inj_of3 c h.1 h.2 hjk)

/-- On a state whose occupied nodes are exactly `s` and `q` (every robot on one of them, each
occupied), a node `Y` is occupied iff `Y = s` or `Y = q`. -/
theorem occ_iff {d k : ℕ} {c : Fin k → TW d} {s q : TW d} (hcov : ∀ r, c r = s ∨ c r = q)
    (hs : ∃ r, c r = s) (hq : ∃ r, c r = q) (Y : TW d) : (∃ r, c r = Y) ↔ (Y = s ∨ Y = q) := by
  constructor
  · rintro ⟨r, rfl⟩; exact hcov r
  · rintro (rfl | rfl)
    · exact hs
    · exact hq

/-- With the frame `1`, the frame word `Y` points into `{X, Z}` from `X` iff it points into
`{Z, X}` from `Z`: `X ⊕ Y = X` forces `Y = 0`, and `X ⊕ Y = Z` gives `Z ⊕ Y = X`.  The forward
direction, coordinatewise. -/
theorem swap2 {d : ℕ} (X Z Y : TW d) (h : hframe X 1 Y = X ∨ hframe X 1 Y = Z) :
    hframe Z 1 Y = Z ∨ hframe Z 1 Y = X := by
  rw [hframe_one] at h ⊢
  rcases h with h | h
  · left; funext l; have := congrFun h l; revert this
    cases X l <;> cases Y l <;> cases Z l <;> simp
  · right; funext l; have := congrFun h l; revert this
    cases X l <;> cases Y l <;> cases Z l <;> simp

/-- `swap2` for any two robots' nodes `A, B ∈ {s, q}`: with the frame `1`, a frame word `Y` that
points into `{s, q}` from `A` points into `{s, q}` from `B`. -/
theorem sym2 {d : ℕ} {s q A B : TW d} (hA : A = s ∨ A = q) (hB : B = s ∨ B = q) (Y : TW d)
    (h : hframe A 1 Y = s ∨ hframe A 1 Y = q) : hframe B 1 Y = s ∨ hframe B 1 Y = q := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact h
  · exact (swap2 _ _ Y h).symm
  · exact swap2 _ _ Y h.symm
  · exact h

/-- **The common view**: on two sites, with the frame `1`, every robot has the same view. -/
theorem tn_view_common {d : ℕ} (c : Fin 3 → TW d) {s q : TW d} (hcov : ∀ r, c r = s ∨ c r = q)
    (hs : ∃ r, c r = s) (hq : ∃ r, c r = q) (a b : Fin 3) :
    hview .none c (c a) 1 = hview .none c (c b) 1 := by
  funext Y
  rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite]
  have e : (∃ r, c r = hframe (c a) 1 Y) ↔ (∃ r, c r = hframe (c b) 1 Y) := by
    rw [occ_iff hcov hs hq, occ_iff hcov hs hq]
    exact ⟨sym2 (hcov a) (hcov b) Y, sym2 (hcov b) (hcov a) Y⟩
  by_cases h : ∃ r, c r = hframe (c a) 1 Y
  · rw [ite_eq_left h, ite_eq_left (e.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.2 h'))]

/-- The view of a state on two sites is that of the two-robot state `![x, z]`. -/
theorem tn_view_pair {d : ℕ} (c : Fin 3 → TW d) {x z : TW d} (hcov : ∀ r, c r = x ∨ c r = z)
    (hx : ∃ r, c r = x) (hz : ∃ r, c r = z) (π : Equiv.Perm (Fin d)) :
    hview .none c x π = hview .none ![x, z] x π := by
  funext Y
  rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite]
  have e : (∃ r, c r = hframe x π Y) ↔ (∃ r, ![x, z] r = hframe x π Y) := by
    rw [occ_iff hcov hx hz, occ_iff (c := ![x, z]) (s := x) (q := z) (fun r => by fin_cases r <;> simp)
      ⟨0, by simp⟩ ⟨1, by simp⟩]
  by_cases h : ∃ r, c r = hframe x π Y
  · rw [ite_eq_left h, ite_eq_left (e.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.2 h'))]

/-- The active robot of round `t`. -/
def tnAct (t : ℕ) : Fin 3 := tn_actId 3 (by decide) t

/-- Rounds `t + a` and `t + b` with `a % 3 ≠ b % 3` activate different robots. -/
theorem tnAct_ne (t a b : ℕ) (h : a % 3 ≠ b % 3) : tnAct (t + a) ≠ tnAct (t + b) := by
  intro e
  have := congrArg Fin.val e
  simp only [tnAct, tn_actId] at this
  omega

open Classical in
/-- The adversary's frame. -/
noncomputable def tnF {d : ℕ} (forbidTwo : Bool) (T : (Fin 3 → TW d) → Fin 3 → Equiv.Perm (Fin d))
    (P : TW d → TW d → Equiv.Perm (Fin d)) (c : Fin 3 → TW d) (i : Fin 3) : Equiv.Perm (Fin d) :=
  if Function.Injective c then T c i
  else if h : forbidTwo = false ∧ ∃ r, tdist (c i) (c r) = 2 then P (c i) (c h.2.choose) else 1

/-- One round: the active robot moves. -/
noncomputable def tnStep (u : HRule) {d : ℕ} (F : (Fin 3 → TW d) → Fin 3 → Equiv.Perm (Fin d))
    (t : ℕ) (c : Fin 3 → TW d) : Fin 3 → TW d :=
  Function.update c (tnAct t)
    (hdest (c (tnAct t)) (F c (tnAct t)) (u.move d (hview .none c (c (tnAct t)) (F c (tnAct t)))))

/-- The positions of the run. -/
noncomputable def tnPos (u : HRule) {d : ℕ} (F : (Fin 3 → TW d) → Fin 3 → Equiv.Perm (Fin d))
    (c₀ : Fin 3 → TW d) : ℕ → Fin 3 → TW d
  | 0 => c₀
  | t + 1 => tnStep u F t (tnPos u F c₀ t)

/-- **The invariant** at round `t`. -/
def tnInv (u : HRule) {d : ℕ} (forbidTwo : Bool) (t : ℕ) (c : Fin 3 → TW d) : Prop :=
  Function.Injective c ∨ ∃ j k, 2 ≤ tdist (c j) (c k) ∧
    (forbidTwo = true → tdist (c j) (c k) = 2 →
      (∃ r, r ≠ tnAct t ∧ c r = c (tnAct t)) ∨
      u.move d (hview .none c (c (tnAct t)) 1) = none)

/-- **The invariant excludes gathering**: an injective state of three robots, or a state with two
robots at distance `≥ 2`, is not gathered. -/
theorem tn_not_gathered {u : HRule} {d : ℕ} {forbidTwo : Bool} {t : ℕ} {c : Fin 3 → TW d}
    (h : tnInv u forbidTwo t c) : ¬ Gathered c := by
  intro hg
  rcases h with h | ⟨j, k, h2, -⟩
  · exact absurd (h (hg 0 1)) (by decide)
  · exact ne_of_tdist (by omega) (hg j k)

/-- **The invariant is preserved by one round** under the frames `tnF forbidTwo T P`.

Hypotheses: `hT`, at an injective state the frame `T c i` makes the move of the active robot `i`
leave an injective state or two robots at distance `≥ 3` (if `forbidTwo`) or `≥ 2` (otherwise);
`hP`, when `forbidTwo = false`, a robot at `x` with the frame `P x z` and the view of the
two-robot state `![x, z]`, `tdist x z = 2`, ends at distance `≥ 2` from `z`.

Cases of the proof: an injective state (by `hT`); two sites with the active robot at distance
`2` from a robot and `forbidTwo = false` (by `hP` and `tn_view_pair`, the condition on
`forbidTwo` is void); otherwise the frame `1`: a stay keeps the state, and the next robot has the
common view (`tn_view_common`), so it stays too; a tower member's move gives three sites; a
singleton's move happens only at distance `≥ 3` (distance `2` is excluded by the invariant),
leaves distance `≥ 2`, and the robots of rounds `t + 1`, `t + 2` share the other site, so the next
active robot is a tower member. -/
theorem tn_inv_step (u : HRule) {d : ℕ} (forbidTwo : Bool)
    (T : (Fin 3 → TW d) → Fin 3 → Equiv.Perm (Fin d)) (P : TW d → TW d → Equiv.Perm (Fin d))
    (hT : ∀ c i, Function.Injective c →
      Function.Injective (Function.update c i
        (hdest (c i) (T c i) (u.move d (hview .none c (c i) (T c i))))) ∨
      ∃ j k, (if forbidTwo then 3 else 2) ≤
        tdist (Function.update c i (hdest (c i) (T c i) (u.move d (hview .none c (c i) (T c i)))) j)
          (Function.update c i (hdest (c i) (T c i) (u.move d (hview .none c (c i) (T c i)))) k))
    (hP : forbidTwo = false → ∀ x z, tdist x z = 2 →
      2 ≤ tdist (hdest x (P x z) (u.move d (hview .none ![x, z] x (P x z)))) z)
    (t : ℕ) (c : Fin 3 → TW d) (hc : tnInv u forbidTwo t c) :
    tnInv u forbidTwo (t + 1) (tnStep u (tnF forbidTwo T P) t c) := by
  have a1 : tnAct (t + 1) ≠ tnAct t := by
    have := tnAct_ne t 1 0 (by omega); simpa using this
  have a2 : tnAct (t + 2) ≠ tnAct t := by
    have := tnAct_ne t 2 0 (by omega); simpa using this
  have a12 : tnAct (t + 1 + 1) ≠ tnAct (t + 1) := by
    have := tnAct_ne t 2 1 (by omega); simpa using this
  have a2' : tnAct (t + 1 + 1) ≠ tnAct t := a2
  unfold tnStep
  unfold tnInv at hc ⊢
  generalize hi : tnAct t = i at hc a1 a2' ⊢
  by_cases hinj : Function.Injective c
  · have hF : tnF forbidTwo T P c i = T c i := by simp only [tnF, ite_eq_left hinj]
    rw [hF]
    rcases hT c i hinj with h | ⟨j, k, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨j, k, ?_, ?_⟩
      · cases forbidTwo <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> omega
      · intro hf h2; subst hf; simp only [ite_true] at h; omega
  obtain ⟨j, k, hjk2, hcond⟩ := hc.resolve_left hinj
  have hjk : c j ≠ c k := ne_of_tdist (by omega)
  have hcov := cover3 c hinj hjk
  obtain ⟨ρ, hρ, hcovρ, hdρ⟩ : ∃ ρ, c ρ ≠ c i ∧ (∀ r, c r = c i ∨ c r = c ρ) ∧
      tdist (c i) (c ρ) = tdist (c j) (c k) := by
    rcases hcov i with h | h
    · exact ⟨k, by rw [h]; exact hjk.symm, fun r => by rw [h]; exact hcov r, by rw [h]⟩
    · exact ⟨j, by rw [h]; exact hjk, fun r => by rw [h]; exact (hcov r).symm,
        by rw [h, tdist_comm]⟩
  have hρi : ρ ≠ i := fun e => hρ (e ▸ rfl)
  by_cases hB1 : forbidTwo = false ∧ ∃ r, tdist (c i) (c r) = 2
  · have hF : tnF forbidTwo T P c i = P (c i) (c hB1.2.choose) := by
      simp only [tnF, ite_eq_right hinj, dite_eq_left hB1]
    rw [hF]
    have hr0 : tdist (c i) (c hB1.2.choose) = 2 := hB1.2.choose_spec
    generalize hB1.2.choose = r0 at hr0 ⊢
    have hne : c i ≠ c r0 := ne_of_tdist (by omega)
    have hr0i : r0 ≠ i := fun e => hne (e ▸ rfl)
    rw [tn_view_pair c (cover3 c hinj hne) ⟨i, rfl⟩ ⟨r0, rfl⟩]
    have h2 := hP hB1.1 (c i) (c r0) hr0
    refine Or.inr ⟨i, r0, ?_, ?_⟩
    · rw [Function.update_self, Function.update_of_ne hr0i]; exact h2
    · intro hf; rw [hB1.1] at hf; exact absurd hf (by decide)
  · have hF : tnF forbidTwo T P c i = 1 := by simp only [tnF, ite_eq_right hinj, dite_eq_right hB1]
    rw [hF]
    cases ha : u.move d (hview .none c (c i) 1) with
    | none =>
      have hc' : Function.update c i (hdest (c i) 1 none) = c := Function.update_eq_self i c
      rw [hc']
      refine Or.inr ⟨j, k, hjk2, fun _ _ => Or.inr ?_⟩
      rw [tn_view_common c hcovρ ⟨i, rfl⟩ ⟨ρ, rfl⟩ (tnAct (t + 1)) i]
      exact ha
    | some m =>
      rw [hdest_one_some]
      have hwd := tdist_flip (c i) (c ρ) m
      have hwx := flipW_ne (c i) m
      by_cases htow : ∃ r, r ≠ i ∧ c r = c i
      · obtain ⟨r, hri, hr⟩ := htow
        have hrρ : r ≠ ρ := fun e => hρ (e ▸ hr)
        have hwρ : flipW (c i) m ≠ c ρ := ne_of_tdist (by omega)
        left
        refine inj_of3 _ (i := i) (r := r) (ρ := ρ) ?_ ?_ ?_ <;>
          simp only [Function.update_of_ne hri, Function.update_of_ne hρi, Function.update_self]
        · rw [hr]; exact hwx
        · exact hwρ
        · rw [hr]; exact hρ.symm
      · push Not at htow
        have hoth : ∀ r, r ≠ i → c r = c ρ := fun r hr => (hcovρ r).resolve_left (htow r hr)
        have hD3 : 3 ≤ tdist (c i) (c ρ) := by
          by_contra hlt
          have hD2 : tdist (c i) (c ρ) = 2 := by omega
          cases hf : forbidTwo
          · exact hB1 ⟨hf, ρ, hD2⟩
          · rcases hcond hf (by rw [← hdρ]; exact hD2) with ⟨r, hr, hr'⟩ | hnone
            · exact htow r hr hr'
            · rw [ha] at hnone; cases hnone
        refine Or.inr ⟨i, ρ, ?_, fun _ _ => Or.inl ⟨tnAct (t + 1 + 1), a12, ?_⟩⟩
        · rw [Function.update_self, Function.update_of_ne hρi]; omega
        · rw [Function.update_of_ne a2', Function.update_of_ne a1, hoth _ a2', hoth _ a1]

/-- **The three-robot round-robin safety criterion** ([Cicerone2025Gathering] Corollary 1 p.8,
helper for #1455).  Let `u` be a rule on `Q_d`, `d ≥ 1`, three robots starting on three distinct
nodes `c₀`, and `forbidTwo` a flag.  Suppose (`hTriple`) at every injective state, for every
active robot `i`, the adversary has a frame after which the state is injective or has two robots
at distance `≥ 3` (`forbidTwo = true`) or `≥ 2` (`forbidTwo = false`); and (`hPair`, needed only
when `forbidTwo = false`) for two nodes `x, z` at distance `2`, a frame for the robot at `x`
viewing `![x, z]` after which it is at distance `≥ 2` from `z`.  Then `u` does not solve the
instance `⟨d, hd, 3, _, c₀⟩` of `axes_hypercube_rr`: the run `tnPos` in the order `0, 1, 2`
keeps `tnInv` (`tn_inv_step`) and is never gathered (`tn_not_gathered`, `Helpers09.not_solves_of`). -/
theorem tn_three_safe (u : HRule) {d : ℕ} (hd : 1 ≤ d) (c₀ : Fin 3 → (Fin d → Bool))
    (hstart : Function.Injective c₀) (forbidTwo : Bool)
    (hTriple : ∀ (c : Fin 3 → (Fin d → Bool)) (i : Fin 3), Function.Injective c →
    ∃ π : Equiv.Perm (Fin d),
      let c' := Function.update c i (hdest (c i) π (u.move d (hview .none c (c i) π)))
      Function.Injective c' ∨
        ∃ j k, (if forbidTwo then 3 else 2) ≤ (Finset.univ.filter (fun l => (c' j) l ≠ (c' k) l)).card)
    (hPair : forbidTwo = false → ∀ (x z : Fin d → Bool), (Finset.univ.filter (fun l => x l ≠ z l)).card = 2 →
    ∃ π : Equiv.Perm (Fin d),
      let w := hdest x π (u.move d (hview .none ![x, z] x π))
      2 ≤ (Finset.univ.filter (fun l => w l ≠ z l)).card) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c₀⟩ := by
  classical
  choose T0 hT0 using hTriple
  choose P0 hP0 using hPair
  let T : (Fin 3 → TW d) → Fin 3 → Equiv.Perm (Fin d) := fun c i =>
    if h : Function.Injective c then T0 c i h else 1
  let P : TW d → TW d → Equiv.Perm (Fin d) := fun x z =>
    if h : forbidTwo = false ∧ tdist x z = 2 then P0 h.1 x z h.2 else 1
  have hT : ∀ c i, Function.Injective c →
      Function.Injective (Function.update c i
        (hdest (c i) (T c i) (u.move d (hview .none c (c i) (T c i))))) ∨
      ∃ j k, (if forbidTwo then 3 else 2) ≤
        tdist (Function.update c i (hdest (c i) (T c i) (u.move d (hview .none c (c i) (T c i)))) j)
          (Function.update c i (hdest (c i) (T c i) (u.move d (hview .none c (c i) (T c i)))) k) := by
    intro c i hc
    have e : T c i = T0 c i hc := dite_eq_left hc
    rw [e]
    exact hT0 c i hc
  have hP : forbidTwo = false → ∀ x z, tdist x z = 2 →
      2 ≤ tdist (hdest x (P x z) (u.move d (hview .none ![x, z] x (P x z)))) z := by
    intro hf x z h2
    have e : P x z = P0 hf x z h2 := dite_eq_left ⟨hf, h2⟩
    rw [e]
    exact hP0 hf x z h2
  let F := tnF forbidTwo T P
  have hinv : ∀ t, tnInv u forbidTwo t (tnPos u F c₀ t) := by
    intro t
    induction t with
    | zero => exact Or.inl hstart
    | succ t ih => exact tn_inv_step u forbidTwo T P hT hP t _ ih
  let e := tn_mkExec hd (by decide) c₀ u (tnPos u F c₀) (fun t => F (tnPos u F c₀ t)) rfl
    (fun t => rfl)
  exact Helpers09.not_solves_of e (fun t => tn_not_gathered (hinv t))

/-- Two configurations with the same occupied nodes give the same view. -/
theorem tc_view_occ {d k k' : ℕ} (c : Fin k → TW d) (c' : Fin k' → TW d) (p : TW d)
    (π : Equiv.Perm (Fin d)) (h : ∀ w, (∃ r, c r = w) ↔ (∃ r, c' r = w)) :
    hview .none c p π = hview .none c' p π := by
  funext z
  rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite]
  simp only [h]

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def tc_actId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

open MobilityMatters.Schedule in
/-- The round robin `0, 1, …, k - 1`. -/
def tc_schedId (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) := fun t => {tc_actId k hk t}

open MobilityMatters.Schedule in
/-- The round robin `tc_schedId k hk` is a schedule the axes `Models.axes_hypercube_rr` admit:
it is sequential (one robot, `t % k`, is active in round `t`, and robot `a` is active again in
round `t * k + a`, which is at least `t`) and round robin with the identity permutation `1` as
the cyclic order.  Used as the field `sched` of `tc_mkExec`. -/
theorem tc_schedId_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (tc_schedId k hk) := by
  exact Shared.TcSchedidOk.schedId_ok k (tc_actId k hk) (fun _ => rfl)

/-- **An execution from a recursion**: positions that follow the rule, one robot per round in
the order `0, 1, …, k - 1`, with the adversary's frames `F`. -/
def tc_mkExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → TW d) (u : HRule)
    (pos : ℕ → Fin k → TW d) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (tc_actId k hk t)
      (hdest (pos t (tc_actId k hk t)) (F t (tc_actId k hk t))
        (u.move d (hview .none (pos t) (pos t (tc_actId k hk t))
          (F t (tc_actId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := tc_schedId k hk
  frame := F
  start := h0
  sched := tc_schedId_ok k hk
  step_active t j hj := by
    have hj' : j = tc_actId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ tc_actId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- The move of the image is the image of the move. -/
theorem tc_hdest_map {d : ℕ} (y p : Fin d → Bool) (σ π : Equiv.Perm (Fin d))
    (a : Option (Fin d)) : hdest (hframe y σ p) (σ * π) a = hframe y σ (hdest p π a) :=
  Shared.TcHdestMap.hdest_map y p σ π a

/-- Flipping the same coordinate twice gives the word back. -/
theorem tc_flip_flip {d : ℕ} (p : TW d) (i : Fin d) : flipR (flipR p i) i = p := by
  funext l
  simp only [flipR]
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Flips of two coordinates commute. -/
theorem tc_flip_comm {d : ℕ} (p : TW d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  simp only [flipR]
  generalize decide (l = i) = u1
  generalize decide (l = j) = u2
  generalize p l = u0
  cases u0 <;> cases u1 <;> cases u2 <;> rfl

/-- The neighbours of `p` along two distinct coordinates `i ≠ j` are distinct nodes. -/
theorem tc_flip_ne {d : ℕ} (p : TW d) {i j : Fin d} (h : i ≠ j) : flipR p i ≠ flipR p j := by
  intro hc
  have h1 := congrFun hc i
  cases hp : p i <;> simp [flipR, h, hp] at h1

/-- The automorphism `w ↦ c ⊕ σ w` sends the neighbour of `w` along `j` to the neighbour of the
image along `σ j`. -/
theorem tc_hframe_flip {d : ℕ} (c : TW d) (σ : Equiv.Perm (Fin d)) (w : TW d) (j : Fin d) :
    hframe c σ (flipR w j) = flipR (hframe c σ w) (σ j) := by
  funext i
  have h : decide (σ.symm i = j) = decide (i = σ j) := by
    rw [decide_eq_decide]; exact Equiv.symm_apply_eq σ
  simp only [hframe, flipR, h, Bool.xor_assoc]

/-- The automorphism with translation `x ⊕ σ y` (that is, `hframe x σ y`) and permutation `σ`
sends `y` to `x`; in `tc_main` it is `φ` with `x = flipR y a`, so `φ y = x`. -/
theorem tc_hframe_centre {d : ℕ} (x y : TW d) (σ : Equiv.Perm (Fin d)) :
    hframe (hframe x σ y) σ y = x := by
  funext i
  simp only [hframe]
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- In the identity frame `1`, the answer `some j` moves the robot at `p` along the coordinate
`j`, to `flipR p j`. -/
theorem tc_hdest_one {d : ℕ} (p : TW d) (j : Fin d) : hdest p 1 (some j) = flipR p j := by
  show hframe p 1 (unitW j) = _
  rw [Helpers09.hframe_unitW]; rfl

/-- The frame `swap a e` at `y` does not change the view of the pair `y`, `y ⊕ e_a ⊕ e_e`. -/
theorem tc_swap_view {d : ℕ} (y : TW d) (a e : Fin d) :
    hview .none ![y, flipR (flipR y a) e] y (Equiv.swap a e) =
      hview .none ![y, flipR (flipR y a) e] y 1 := by
  have hψy : hframe (hframe y (Equiv.swap a e) y) (Equiv.swap a e) y = y :=
    tc_hframe_centre y y _
  have hψq : hframe (hframe y (Equiv.swap a e) y) (Equiv.swap a e) (flipR (flipR y a) e) =
      flipR (flipR y a) e := by
    rw [tc_hframe_flip, tc_hframe_flip, hψy, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact tc_flip_comm y e a
  have h := Helpers09.hview_map .none (hframe y (Equiv.swap a e) y) (Equiv.swap a e) 1
    ![y, flipR (flipR y a) e] y
  have hc : (fun j => hframe (hframe y (Equiv.swap a e) y) (Equiv.swap a e)
      (![y, flipR (flipR y a) e] j)) = ![y, flipR (flipR y a) e] := by
    funext j
    fin_cases j
    · exact hψy
    · exact hψq
  rw [hc, hψy, mul_one] at h
  exact h

/-- The powers of the automorphism `w ↦ hframe c σ w`, as (translation, permutation). -/
def tc_pow {d : ℕ} (c : TW d) (σ : Equiv.Perm (Fin d)) : ℕ → TW d × Equiv.Perm (Fin d)
  | 0 => (fun _ => false, 1)
  | n + 1 => (hframe (tc_pow c σ n).1 (tc_pow c σ n).2 c, (tc_pow c σ n).2 * σ)

/-- The `n`-th power applied to a word. -/
def tc_A {d : ℕ} (c : TW d) (σ : Equiv.Perm (Fin d)) (n : ℕ) (w : TW d) : TW d :=
  hframe (tc_pow c σ n).1 (tc_pow c σ n).2 w

/-- The `0`-th power `tc_A c σ 0` is the identity. -/
theorem tc_A_zero {d : ℕ} (c : TW d) (σ : Equiv.Perm (Fin d)) (w : TW d) :
    tc_A c σ 0 w = w := by
  funext i
  show xor false (w ((1 : Equiv.Perm (Fin d)).symm i)) = w i
  rw [show ((1 : Equiv.Perm (Fin d)).symm i) = i from rfl, Bool.false_xor]

/-- The `(n + 1)`-th power is the `n`-th power after one application of `w ↦ hframe c σ w`. -/
theorem tc_A_succ {d : ℕ} (c : TW d) (σ : Equiv.Perm (Fin d)) (n : ℕ) (w : TW d) :
    tc_A c σ (n + 1) w = tc_A c σ n (hframe c σ w) :=
  Helpers09.hframe_comp _ _ _ _ _

/-- The positions: block `t / 3` of the base state `t % 3`. -/
def tc_pos {d : ℕ} (B : ℕ → Fin 3 → TW d) (c : TW d) (σ : Equiv.Perm (Fin d)) (t : ℕ)
    (j : Fin 3) : TW d :=
  tc_A c σ (t / 3) (B (t % 3) j)

/-- The frames: `σ ^ (t / 3)` after the base frame. -/
def tc_F {d : ℕ} (BF : ℕ → Equiv.Perm (Fin d)) (c : TW d) (σ : Equiv.Perm (Fin d)) (t : ℕ)
    (_ : Fin 3) : Equiv.Perm (Fin d) :=
  (tc_pow c σ (t / 3)).2 * BF (t % 3)

/-- One round in the image under an automorphism. -/
theorem tc_step_map {d : ℕ} (u : HRule) (y0 : TW d) (s : Equiv.Perm (Fin d))
    (g : Fin 3 → TW d) (i : Fin 3) (π : Equiv.Perm (Fin d)) :
    (fun j => hframe y0 s (Function.update g i (hdest (g i) π
        (u.move d (hview .none g (g i) π))) j)) =
      Function.update (fun j => hframe y0 s (g j)) i (hdest (hframe y0 s (g i)) (s * π)
        (u.move d (hview .none (fun j => hframe y0 s (g j)) (hframe y0 s (g i)) (s * π)))) := by
  rw [Helpers09.hview_map, tc_hdest_map]
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

/-- **The lasso under an automorphism**: three base states, each one round of the rule from the
previous one, the fourth the image of the first under `hframe c σ`, two robots apart in each:
the rule does not solve the first. -/
theorem tc_cycle {d : ℕ} (hd : 1 ≤ d) (u : HRule) (B : ℕ → Fin 3 → TW d)
    (BF : ℕ → Equiv.Perm (Fin d)) (c : TW d) (σ : Equiv.Perm (Fin d))
    (h3 : B 3 = fun j => hframe c σ (B 0 j))
    (hB : ∀ r, r < 3 → B (r + 1) = Function.update (B r) (tc_actId 3 (by decide) r)
      (hdest (B r (tc_actId 3 (by decide) r)) (BF r)
        (u.move d (hview .none (B r) (B r (tc_actId 3 (by decide) r)) (BF r)))))
    (hng : ∀ r, r < 3 → B r 0 ≠ B r 1) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, B 0⟩ := by
  have h0 : tc_pos B c σ 0 = B 0 := by
    funext j
    simp only [tc_pos, Nat.zero_div, Nat.zero_mod, tc_A_zero]
  have hstep : ∀ t, tc_pos B c σ (t + 1) = Function.update (tc_pos B c σ t)
      (tc_actId 3 (by decide) t)
      (hdest (tc_pos B c σ t (tc_actId 3 (by decide) t)) (tc_F BF c σ t (tc_actId 3 (by decide) t))
        (u.move d (hview .none (tc_pos B c σ t) (tc_pos B c σ t (tc_actId 3 (by decide) t))
          (tc_F BF c σ t (tc_actId 3 (by decide) t))))) := by
    intro t
    have hact : tc_actId 3 (by decide) t = tc_actId 3 (by decide) (t % 3) := by
      ext; simp [tc_actId]
    have hnext : tc_pos B c σ (t + 1) = fun j => tc_A c σ (t / 3) (B (t % 3 + 1) j) := by
      funext j
      show tc_A c σ ((t + 1) / 3) (B ((t + 1) % 3) j) = tc_A c σ (t / 3) (B (t % 3 + 1) j)
      rcases Nat.lt_or_ge (t % 3) 2 with h | h
      · rw [show (t + 1) / 3 = t / 3 by omega, show (t + 1) % 3 = t % 3 + 1 by omega]
      · rw [show (t + 1) / 3 = t / 3 + 1 by omega, show (t + 1) % 3 = 0 by omega,
          show t % 3 + 1 = 3 by omega, h3]
        exact tc_A_succ c σ (t / 3) (B 0 j)
    rw [hnext, hB _ (Nat.mod_lt _ (by decide)), ← hact]
    exact tc_step_map u _ _ (B (t % 3)) (tc_actId 3 (by decide) t) (BF (t % 3))
  refine Helpers09.not_solves_of (tc_mkExec hd (by decide) (B 0) u (tc_pos B c σ) (tc_F BF c σ) h0
    hstep) ?_
  intro t hg
  have h1 : hframe (tc_pow c σ (t / 3)).1 (tc_pow c σ (t / 3)).2 (B (t % 3) 0) =
      hframe (tc_pow c σ (t / 3)).1 (tc_pow c σ (t / 3)).2 (B (t % 3) 1) := hg 0 1
  exact hng _ (Nat.mod_lt _ (by decide)) (Helpers09.hframe_inj _ _ h1)

/-- The three base states and the image of the first. -/
def tc_B {d : ℕ} (y : TW d) (a b e : Fin d) : ℕ → Fin 3 → TW d
  | 0 => ![flipR y a, flipR y b, y]
  | 1 => ![flipR (flipR y a) e, flipR y b, y]
  | 2 => ![flipR (flipR y a) e, y, y]
  | _ => ![flipR (flipR y a) e, y, flipR y a]

/-- **The cycle with a given third frame.**  For distinct coordinates `a, b` and `e ∉ {a, b}`,
three robots on `x = flipR y a`, `z = flipR y b`, `y` (round robin `0, 1, 2`), suppose:
`hE` the robot at `x` (view of `{x, y, z}` in frame `1`) flips `e`, to `q = flipR x e`;
`hHook` the robot at `z` (view of `{q, y, z}` in frame `1`) flips `b`, onto `y`;
`hfin` the robot `2` on the tower `y` (view of `{q, y}` in frame `π2`) moves to `x`.
Then the rule does not solve the start: the three base states `tc_B y a b e` and the frames
`1, 1, π2` feed `tc_cycle` with `σ = swap a b * swap a e` and `c = hframe x σ y`; the image
of the start `x, z, y` is `q, y, x` (`hφx`, `hφz`, `hφy`), and robots `0, 1` stand apart in
each base state (`x ≠ z`, `q ≠ z`, `q ≠ y`). -/
theorem tc_main (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : TW d) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (π2 : Equiv.Perm (Fin d))
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hHook : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b)
    (hfin : hdest y π2 (u.move d (hview .none ![flipR (flipR y a) e, y, y] y π2)) = flipR y a) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin d), σ = Equiv.swap a b * Equiv.swap a e := ⟨_, rfl⟩
  have hσa : σ a = e := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hea heb]
  have hσb : σ b = a := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm (Ne.symm heb),
      Equiv.swap_apply_right]
  have hφy : hframe (hframe (flipR y a) σ y) σ y = flipR y a := tc_hframe_centre _ _ _
  have hφx : hframe (hframe (flipR y a) σ y) σ (flipR y a) = flipR (flipR y a) e := by
    rw [tc_hframe_flip, hφy, hσa]
  have hφz : hframe (hframe (flipR y a) σ y) σ (flipR y b) = y := by
    rw [tc_hframe_flip, hφy, hσb, tc_flip_flip]
  have hqz : flipR (flipR y a) e ≠ flipR y b := by
    intro h
    have h1 := congrFun h e
    cases hy : y e <;> simp [flipR, hea, heb, hy] at h1
  have hqy : flipR (flipR y a) e ≠ y := by
    intro h
    have h1 := congrFun h e
    cases hy : y e <;> simp [flipR, hea, hy] at h1
  have hv0 : hview .none ![flipR y a, flipR y b, y] (flipR y a) 1 =
      hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 :=
    tc_view_occ _ _ _ _ (by intro w; simp [Fin.exists_fin_succ]; tauto)
  have hv1 : hview .none ![flipR (flipR y a) e, flipR y b, y] (flipR y b) 1 =
      hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1 :=
    tc_view_occ _ _ _ _ (by intro w; simp [Fin.exists_fin_succ]; tauto)
  refine tc_cycle hd u (tc_B y a b e) (fun r => if r = 2 then π2 else 1)
    (hframe (flipR y a) σ y) σ ?_ ?_ ?_
  · funext j
    fin_cases j
    · exact hφx.symm
    · exact hφz.symm
    · exact hφy.symm
  · intro r hr
    interval_cases r
    · show ![flipR (flipR y a) e, flipR y b, y] = Function.update ![flipR y a, flipR y b, y] 0
        (hdest (flipR y a) 1 (u.move d (hview .none ![flipR y a, flipR y b, y] (flipR y a) 1)))
      rw [hv0, hE, tc_hdest_one]
      funext j
      fin_cases j <;> simp
    · show ![flipR (flipR y a) e, y, y] = Function.update ![flipR (flipR y a) e, flipR y b, y] 1
        (hdest (flipR y b) 1
          (u.move d (hview .none ![flipR (flipR y a) e, flipR y b, y] (flipR y b) 1)))
      rw [hv1, hHook, tc_hdest_one, tc_flip_flip]
      funext j
      fin_cases j <;> simp
    · show ![flipR (flipR y a) e, y, flipR y a] = Function.update ![flipR (flipR y a) e, y, y] 2
        (hdest y π2 (u.move d (hview .none ![flipR (flipR y a) e, y, y] y π2)))
      rw [hfin]
      funext j
      fin_cases j <;> simp
  · intro r hr
    interval_cases r
    · exact tc_flip_ne y hab
    · exact hqz
    · exact hqy

/-- **The merging answers give a cycle** ([Cicerone2025Gathering] Corollary 1 p.8; helper for
#1455).  With `x = flipR y a`, `z = flipR y b`, `q = flipR x e` for `a ≠ b`, `e ∉ {a, b}`,
if in frame `1` the robot at `x` of `{x, y, z}` flips `e` (`hE`), the robot at `z` of
`{q, y, z}` flips `b` onto `y` (`hHook`), and the robot at `y` of the pair `{y, q}` flips `a`
or `e` (`hD`), then the rule does not solve the start `x, z, y` on `Q_d`.  On `some a` the
third frame is `1`; on `some e` it is `swap a e`, which leaves the pair's view unchanged
(`tc_swap_view`) and sends `e` to `a`; either way the robot leaves the tower `y` for `x`, and
`tc_main` concludes.  The view of `{q, y, y}` equals that of `{y, q}` (`tc_view_occ`). -/
theorem tn_hook_cycle (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hHook : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b)
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some a ∨ u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some e) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ := by
  have hv : ∀ π : Equiv.Perm (Fin d), hview .none ![flipR (flipR y a) e, y, y] y π =
      hview .none ![y, flipR (flipR y a) e] y π := fun π =>
    tc_view_occ _ _ _ _ (by intro w; simp [Fin.exists_fin_succ]; tauto)
  rcases hD with hD | hD
  · refine tc_main u hd y a b e hab hea heb 1 hE hHook ?_
    rw [hv, hD, tc_hdest_one]
  · refine tc_main u hd y a b e hab hea heb (Equiv.swap a e) hE hHook ?_
    rw [hv, tc_swap_view, hD]
    show hframe y (Equiv.swap a e) (unitW e) = flipR y a
    rw [Helpers09.hframe_unitW, Equiv.swap_apply_right]; rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3TNShared
