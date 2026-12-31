module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# Chains on a ring (11 Nov 2026)

Lemma 3 of the plan of `proof/dispersion-dynamics.md` §9, stated abstractly: a ring is a type with
a clockwise map `f` and its inverse `g`; `W x` is the number of agents at `x` (compared with `0`, `1`
and `2` only, so a weak count `min 2` reads the same), `Ed u` says the edge `u – f u` is present.

* `Cw f W m d`: a **chain** from the multinode `m`: singletons at `f^[b] m` (`0 < b < d`), a hole at
  `f^[d] m`; an anticlockwise chain is `Cw g W m d`.  Good when its edges are present (`GoodCw`,
  `GoodAcw`).
* Both kinds exist when a multinode and a hole exist (`exists_chain`); a clockwise and an
  anticlockwise chain share no interior node (`interior_disjoint`) and no edge (`edge_disjoint`):
  anticlockwise of a node, the first node that is not a singleton is unique; with at most one
  missing edge one of them is good (`one_good`).
* The predicates are invariant under a map of rings (`transport`), which carries the agent's view
  (positions relative to itself) to the ring.
-/

namespace MobilityMatters.Survey.Dispersion.DynRingChains

open Function

section defs

variable {V : Type} (f g : V → V) (W : V → ℕ) (Ed : V → Prop)

/-- A **chain** from `m` in the direction `f`: `m` a multinode, singletons, then a hole at `f^[d] m`. -/
def Cw (m : V) (d : ℕ) : Prop :=
  1 ≤ d ∧ 2 ≤ W m ∧ (∀ b, 0 < b → b < d → W (f^[b] m) = 1) ∧ W (f^[d] m) = 0

/-- A **good clockwise chain**: its edges `f^[b] m – f^[b+1] m` are present. -/
def GoodCw (m : V) (d : ℕ) : Prop := Cw f W m d ∧ ∀ b < d, Ed (f^[b] m)

/-- A **good anticlockwise chain**: its edges `g^[b+1] m – g^[b] m` are present. -/
def GoodAcw (m : V) (d : ℕ) : Prop := Cw g W m d ∧ ∀ b < d, Ed (g^[b + 1] m)

/-- `y` is inside a good clockwise chain. -/
def InCw (y : V) : Prop := ∃ a d, 0 < a ∧ a < d ∧ GoodCw f W Ed (g^[a] y) d

/-- `y` is inside a good anticlockwise chain whose multinode is in no good clockwise chain. -/
def InAcw (y : V) : Prop :=
  ∃ a d, 0 < a ∧ a < d ∧ GoodAcw g W Ed (f^[a] y) d ∧ ¬ ∃ d', GoodCw f W Ed (f^[a] y) d'

end defs

/-! ## Transport along a map of rings -/

section transport

variable {V V' : Type} {f g : V → V} {W : V → ℕ} {Ed : V → Prop}
  {f' g' : V' → V'} {W' : V' → ℕ} {Ed' : V' → Prop} (φ : V' → V)
  (hf : ∀ j, φ (f' j) = f (φ j)) (hg : ∀ j, φ (g' j) = g (φ j))
  (hW : ∀ j, (W' j = 0 ↔ W (φ j) = 0) ∧ (W' j = 1 ↔ W (φ j) = 1) ∧ (2 ≤ W' j ↔ 2 ≤ W (φ j)))
  (hE : ∀ j, Ed' j ↔ Ed (φ j))

include hf in
theorem iter_f (a : ℕ) (j : V') : φ (f'^[a] j) = f^[a] (φ j) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [iterate_succ_apply', iterate_succ_apply', hf, ih]

include hg in
theorem iter_g (a : ℕ) (j : V') : φ (g'^[a] j) = g^[a] (φ j) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [iterate_succ_apply', iterate_succ_apply', hg, ih]

include hW in
theorem cw_transport {F' : V' → V'} {F : V → V} (hF : ∀ a j, φ (F'^[a] j) = F^[a] (φ j))
    (j : V') (d : ℕ) : Cw F' W' j d ↔ Cw F W (φ j) d := by
  unfold Cw
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, (hW j).2.2.1 h2, fun b hb hbd => ?_, ?_⟩
    · rw [← hF]; exact (hW _).2.1.1 (h3 b hb hbd)
    · rw [← hF]; exact (hW _).1.1 h4
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, (hW j).2.2.2 h2, fun b hb hbd => ?_, ?_⟩
    · apply (hW _).2.1.2; rw [hF]; exact h3 b hb hbd
    · apply (hW _).1.2; rw [hF]; exact h4

include hf hg hW hE

/-- **Transport of a good clockwise chain.** Given a map `φ : V → V` of rings (`φ ∘ f = f ∘ φ`, `φ ∘ g = g ∘ φ`), a count `W ` that agrees with `W ∘ φ` on the tests `= 0`, `= 1`, `2 ≤ ·`, and edge predicates with `Ed j ↔ Ed (φ j)`, the node `j` is the multinode of a good clockwise chain of length `d` for `(f, W, Ed)` iff `φ j` is one for `(f, W, Ed)`: both the chain (`Cw`) and its present edges are preserved. -/
theorem goodCw_transport (j : V') (d : ℕ) : GoodCw f' W' Ed' j d ↔ GoodCw f W Ed (φ j) d := by
  unfold GoodCw
  rw [cw_transport φ hW (iter_f φ hf) j d]
  refine and_congr Iff.rfl (forall_congr' fun b => imp_congr Iff.rfl ?_)
  rw [hE, iter_f φ hf]

/-- **Transport of a good anticlockwise chain.** Under the same hypotheses as `goodCw_transport` (map of rings `φ`, agreeing counts and edges), `j` is the multinode of a good anticlockwise chain of length `d` for `(g, W, Ed)` iff `φ j` is one for `(g, W, Ed)`; the edges tested are `g^[b+1] j – g^[b] j`. -/
theorem goodAcw_transport (j : V') (d : ℕ) : GoodAcw g' W' Ed' j d ↔ GoodAcw g W Ed (φ j) d := by
  unfold GoodAcw
  rw [cw_transport φ hW (iter_g φ hg) j d]
  refine and_congr Iff.rfl (forall_congr' fun b => imp_congr Iff.rfl ?_)
  rw [hE, iter_g φ hg]

/-- **Transport of `InCw`.** Under the same hypotheses as `goodCw_transport`, `j` lies inside a good clockwise chain (strictly between its multinode and its hole) iff `φ j` does, so `InCw` is invariant under a map of rings. -/
theorem inCw_transport (j : V') : InCw f' g' W' Ed' j ↔ InCw f g W Ed (φ j) := by
  unfold InCw
  simp only [goodCw_transport φ hf hg hW hE, iter_g φ hg]

/-- **Transport of `InAcw`.** Under the same hypotheses as `goodCw_transport`, `j` lies inside a good anticlockwise chain whose multinode is in no good clockwise chain iff `φ j` does, so `InAcw` is invariant under a map of rings. -/
theorem inAcw_transport (j : V') : InAcw f' g' W' Ed' j ↔ InAcw f g W Ed (φ j) := by
  unfold InAcw
  simp only [goodCw_transport φ hf hg hW hE, goodAcw_transport φ hf hg hW hE, iter_f φ hf]

end transport

/-! ## The combinatorics -/

section comb

variable {V : Type} {f g : V → V} (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x)
  {W : V → ℕ} {Ed : V → Prop}

include hgf in
theorem g_f_iter (x : V) (c b : ℕ) : g^[b] (f^[c + b] x) = f^[c] x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [iterate_succ_apply, show c + (b + 1) = (c + b) + 1 by omega, iterate_succ_apply', hgf, ih]

include hfg in
theorem f_g_iter (x : V) (c b : ℕ) : f^[b] (g^[c + b] x) = g^[c] x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [iterate_succ_apply, show c + (b + 1) = (c + b) + 1 by omega, iterate_succ_apply', hfg, ih]

/-- **The first node that is not a singleton, scanning from `u`, is unique.** -/
theorem scan_unique (h : V → V) (u : V) {i i' : ℕ} (hi : 0 < i) (hi' : 0 < i')
    (s : ∀ r, 0 < r → r < i → W (h^[r] u) = 1) (e : W (h^[i] u) ≠ 1)
    (s' : ∀ r, 0 < r → r < i' → W (h^[r] u) = 1) (e' : W (h^[i'] u) ≠ 1) : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd (s' i hi hlt) e
  · exact heq
  · exact absurd (s i' hi' hgt) e'

include hgf in
/-- **No node is inside both a clockwise and an anticlockwise chain.** -/
theorem interior_disjoint {m m' : V} {d d' j j' : ℕ} (hc : Cw f W m d) (ha : Cw g W m' d')
    (hj : 0 < j) (hjd : j < d) (hj' : 0 < j') (hjd' : j' < d') (heq : f^[j] m = g^[j'] m') :
    False := by
  obtain ⟨-, hm, hs, -⟩ := hc
  obtain ⟨-, -, hs', hh'⟩ := ha
  have h1 : g^[j] (f^[j] m) = m := by simpa using g_f_iter hgf m 0 j
  have key := scan_unique g (f^[j] m) hj (Nat.sub_pos_of_lt hjd')
    (fun r hr hrj => by
      rw [show j = (j - r) + r by omega, g_f_iter hgf]
      exact hs _ (by omega) (by omega))
    (by rw [h1]; omega)
    (fun r hr hrd => by
      rw [heq, ← iterate_add_apply]
      exact hs' _ (by omega) (by omega))
    (by rw [heq, ← iterate_add_apply, show d' - j' + j' = d' by omega, hh']; omega)
  have h2 : g^[j] (f^[j] m) = g^[d'] m' := by
    conv_lhs => rw [heq]
    rw [← iterate_add_apply, key, show d' - j' + j' = d' by omega]
  rw [h1] at h2
  rw [h2, hh'] at hm
  omega

include hgf in
/-- **A clockwise and an anticlockwise chain share no edge.** -/
theorem edge_disjoint {m m' : V} {d d' b b' : ℕ} (hc : Cw f W m d) (ha : Cw g W m' d')
    (hb : b < d) (hb' : b' < d') (heq : f^[b] m = g^[b' + 1] m') : False := by
  have hc' := hc
  have ha' := ha
  obtain ⟨-, hm, hs, -⟩ := hc
  obtain ⟨-, -, hs', hh'⟩ := ha
  rcases Nat.eq_zero_or_pos b with h0 | hbpos
  · subst h0
    simp only [iterate_zero_apply] at heq
    rcases (show b' + 1 = d' ∨ b' + 1 < d' by omega) with h | h
    · rw [heq, h, hh'] at hm; omega
    · rw [heq, hs' _ (by omega) h] at hm; omega
  · rcases (show b' + 1 = d' ∨ b' + 1 < d' by omega) with h | h
    · have := hs b hbpos hb
      rw [heq, h, hh'] at this; omega
    · exact interior_disjoint hgf hc' ha' hbpos hb (by omega) h heq

/-- **A chain exists** when a multinode and a hole exist and every node is reached from every
node. -/
theorem exists_chain (F : V → V) (hsurj : ∀ x y, ∃ a, F^[a] x = y) (hm : ∃ m, 2 ≤ W m)
    (hh : ∃ h, W h = 0) : ∃ m d, Cw F W m d := by
  classical
  have hP : ∃ d, ∃ m, 2 ≤ W m ∧ 1 ≤ d ∧ W (F^[d] m) = 0 := by
    obtain ⟨m, hm⟩ := hm
    obtain ⟨h, hh⟩ := hh
    obtain ⟨a, ha⟩ := hsurj m h
    refine ⟨a, m, hm, ?_, ha ▸ hh⟩
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp only [iterate_zero_apply] at ha; subst ha; omega
    · exact h0
  obtain ⟨m, hm, hd, hh⟩ := Nat.find_spec hP
  refine ⟨m, Nat.find hP, hd, hm, fun b hb hbd => ?_, hh⟩
  have hmin := Nat.find_min hP hbd
  rcases (show W (F^[b] m) = 0 ∨ W (F^[b] m) = 1 ∨ 2 ≤ W (F^[b] m) by omega) with h | h | h
  · exact absurd ⟨m, hm, hb, h⟩ hmin
  · exact h
  · have hmin' := Nat.find_min hP (show Nat.find hP - b < Nat.find hP by omega)
    refine absurd ⟨F^[b] m, h, by omega, ?_⟩ hmin'
    rw [← iterate_add_apply, show Nat.find hP - b + b = Nat.find hP by omega]
    exact hh

include hgf hfg in
/-- **One chain is good** when the ring misses at most one edge. -/
theorem one_good (hmiss : ∀ u u', ¬ Ed u → ¬ Ed u' → u = u') {m m' : V} {d d' : ℕ}
    (hc : Cw f W m d) (ha : Cw g W m' d') : GoodCw f W Ed m d ∨ GoodAcw g W Ed m' d' := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  have h1' : ∃ b < d, ¬ Ed (f^[b] m) := by
    by_contra h; push Not at h; exact h1 ⟨hc, h⟩
  have h2' : ∃ b < d', ¬ Ed (g^[b + 1] m') := by
    by_contra h; push Not at h; exact h2 ⟨ha, h⟩
  obtain ⟨b, hb, hnb⟩ := h1'
  obtain ⟨b', hb', hnb'⟩ := h2'
  exact edge_disjoint hgf hc ha hb hb' (hmiss _ _ hnb hnb')

end comb

end MobilityMatters.Survey.Dispersion.DynRingChains
