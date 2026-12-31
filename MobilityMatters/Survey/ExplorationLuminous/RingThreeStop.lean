module

public import MobilityMatters.Survey.ExplorationLuminous.PaperRing

@[expose] public section

/-!
# Three robots cannot explore every ring and terminate under SSYNC ([Ooshita2022Ring], Theorem 15)

Fukuhito Ooshita and Sébastien Tixeuil, *Ring exploration with myopic luminous robots*
(arXiv:1805.03965v1), Theorem 15 (p. 12): "In case of `φ = 1` and `k = 3`, no algorithm solves
terminating exploration in the SSYNC model. This holds even if robots can use an infinite
number of colors."

This file proves the statement the survey's lower bound needs, in the model of
`Papers/Ooshita2022Ring.lean` (well-defined rule tables, `φ = 1`, towers allowed, fair SSYNC
executions):

> **`three_robots_not_terminate`**: for every well-defined rule table over `c` colours (any
> `c`) and every choice of a start `start n` on every ring, some ring `C_n` with `n ≥ 6` has an
> SSYNC execution from `start n` that is not a terminating exploration.

The start may depend on `n` (the survey's variants designate the start per ring), and the ring
is chosen after the algorithm; so the number of colours is finite (it bounds the number of
patterns below).  With infinitely many colours and a start chosen per ring the statement would
be false (the robots could carry a counter up to `n` in their colours); the paper's start is
fixed independently of `n`.

## The proof (a simplification of the paper's)

The paper's proof runs the trio on a ring `R₁` until it terminates or becomes disconnected
and then invokes the case analysis of Appendix B (Lemmas 24–29) for disconnected trios.  Here
the case analysis is replaced by one confinement lemma for **separated** trios and a
pigeonhole over **compact** ones.

* **Compact and separated.**  Call a robot *lone* when both other robots are at ring distance
  at least `6` from it (`Lone`).  A configuration with a lone robot is *separated*; the others
  are *compact*: every robot has another robot within distance `5`, so all three lie within
  distance `10` of robot `0`, and up to translation a compact configuration is one of finitely
  many **patterns** (`pat3`, at most `c · (21 c)²` of them).

* **Separated trios are confined** (`separated_confine`).  The two non-lone robots form a pair
  that the SSYNC scheduler of Theorem 12 keeps within distance `3` of their initial nodes
  (`pair_confine`, the proof of `theorem12` with the bound made explicit); the lone robot is
  kept in its territory `{v, v + 1}` by Lemma 4 (`lemma4`).  The two regions never see each
  other, so the two executions run side by side as one execution of the trio (`combine`; the
  robots are relabelled with `relabel`).  Every robot stays within distance `3` of a node
  occupied at the start, so at most `21` nodes are ever visited.

* **Compact trios: the line run** (`theorem8_three`, Theorem 8 for three robots).  From a
  pattern `P`, run the robots on the line `ℤ` (FSYNC, every `← ∨ →` to `+1`).  While the trio
  is compact its span is at most `10`, so on every ring of `n ≥ 12` nodes the robots see what
  they see on the line ("they do not recognize the difference between `R₁` and `R₂`").  If the
  trio stays compact and enabled for ever, the ring execution never terminates.  Otherwise let
  `T` be the first instant at which it is terminal or separated: if terminal, at most
  `2 (B + T) + 1` nodes were visited; if separated, `separated_confine` takes over and keeps
  every robot within `3` of its node at `T`.  Either way a large ring has an unvisited node.

* **The start** (`three_robots_not_terminate`).  Take `n` larger than the bound of every
  pattern.  If `start n` is separated, it is confined at once; otherwise it is a translate of a
  pattern, and translation commutes with the execution.

So the paper's Lemmas 24–29 are not needed: the SSYNC adversary only uses the pair scheduler
of Theorem 12, the territories of Lemma 4, and FSYNC rounds.

| statement | Lean name |
|---|---|
| a robot's cycle depends only on the robots on its node and its two neighbours | `newPos_local` |
| two executions far apart run side by side | `combine` |
| relabelling the robots | `relabel` |
| two robots are kept within distance 3 of their start (Theorem 12, SSYNC) | `pair_confine` |
| a separated trio is confined | `separated_confine` |
| Theorem 8 for three robots, from a pattern on the line | `theorem8_three` |
| **Theorem 15** (finitely many colours, start per ring) | `three_robots_not_terminate` |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RingThreeStop

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Survey.ExplorationLuminous.PaperRing
open MobilityMatters.Theorems.RingCrashTerminating (cast_eq_iff)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Distances on the ring -/

section Near

variable {G : Type} [CommRing G]

/-- `x` is within distance `r` of `0`: `x = z` for an integer `z` with `|z| ≤ r`. -/
def Near (x : G) (r : ℕ) : Prop := ∃ z : ℤ, z.natAbs ≤ r ∧ (z : G) = x

lemma near_of (z : ℤ) {x : G} {r : ℕ} (hz : z.natAbs ≤ r) (h : x = (z : G)) : Near x r :=
  ⟨z, hz, h.symm⟩

lemma Near.mono {x : G} {r s : ℕ} (h : Near x r) (hrs : r ≤ s) : Near x s := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨z, by omega, rfl⟩

lemma Near.add {x y : G} {r s : ℕ} (hx : Near x r) (hy : Near y s) : Near (x + y) (r + s) := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨z + w, by omega, by push_cast; ring⟩

lemma Near.neg {x : G} {r : ℕ} (h : Near x r) : Near (-x) r := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨-z, by omega, by push_cast; ring⟩

lemma Near.sub {x y : G} {r s : ℕ} (hx : Near x r) (hy : Near y s) : Near (x - y) (r + s) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Near.symm {x y : G} {r : ℕ} (h : Near (x - y) r) : Near (y - x) r := by
  have := h.neg; rwa [neg_sub] at this

/-- Two nodes see each other's robots only when they are equal or neighbours: `Apart u v`
says that a robot on `v` and a robot on `u` do not see each other. -/
def Apart (u v : G) : Prop := v ≠ u ∧ v ≠ u + 1 ∧ v ≠ u - 1

/-- If `v - u` is not within `2`, the nodes `u` (and `u + 1`) and `v` do not see each other. -/
lemma apart_of_not_near {u v b : G} (hu : InT u b) (h : ¬ Near (v - b) 2) : Apart u v := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hv <;> apply h <;> rcases hu with rfl | rfl <;> rw [hv]
  · exact near_of 0 (by norm_num) (by push_cast; ring)
  · exact near_of 1 (by norm_num) (by push_cast; ring)
  · exact near_of 1 (by norm_num) (by push_cast; ring)
  · exact near_of 2 (by norm_num) (by push_cast; ring)
  · exact near_of (-1) (by norm_num) (by push_cast; ring)
  · exact near_of 0 (by norm_num) (by push_cast; ring)

end Near

/-! ## Locality, combining executions, relabelling robots -/

section Local

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type} {A : Algo Col}

/-- **Locality**: the cycle of a robot depends only on its own node and colour and on the
robots on its node and its two neighbours. -/
lemma newPos_local {k k' : ℕ} {c : Config G Col k} {c' : Config G Col k'} {i : Fin k}
    {i' : Fin k'} (h : c i = c' i')
    (hocc : ∀ y, y = (c i).1 ∨ y = (c i).1 + 1 ∨ y = (c i).1 - 1 → occ c y = occ c' y)
    (s : ℤ) : newPos A c i s = newPos A c' i' s := by
  have hv : ∀ o, view c i o = view c' i' o := by
    intro o
    have e1 := hocc (leftNode (c i).1 o) (by cases o <;> simp [leftNode])
    have e2 := hocc (rightNode (c i).1 o) (by cases o <;> simp [rightNode])
    have e3 := hocc (c i).1 (Or.inl rfl)
    simp only [view]
    rw [e1, e2, e3, h]
  unfold newPos act
  rw [hv .fwd, hv .bwd, h]

/-- Two robots and one robot, as one configuration of three robots. -/
def join3 (x : Config G Col 2) (y : Config G Col 1) : Config G Col 3 := ![x 0, x 1, y 0]

lemma occ_join3 (x : Config G Col 2) (y : Config G Col 1) (z : G) :
    occ (join3 x y) z = occ x z + occ y z := by
  unfold occ
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
  rfl

/-- **Two executions far apart run side by side**: if the robots of an execution of two robots
never see the robot of an execution of one robot, the two form an execution of three
robots. -/
theorem combine {c₂ : Config G Col 2} {c₁ : Config G Col 1} (e₂ : Execution A c₂)
    (e₁ : Execution A c₁) (hsep : ∀ t i, Apart (e₁.conf t 0).1 (e₂.conf t i).1)
    (c₃ : Config G Col 3) (h₃ : c₃ = join3 c₂ c₁) :
    ∃ e : Execution A c₃, ∀ t, e.conf t = join3 (e₂.conf t) (e₁.conf t) := by
  subst h₃
  have hpair : ∀ t (i : Fin 2) (i3 : Fin 3), join3 (e₂.conf t) (e₁.conf t) i3 = e₂.conf t i →
      ∀ s, newPos A (join3 (e₂.conf t) (e₁.conf t)) i3 s = newPos A (e₂.conf t) i s := by
    intro t i i3 hi s
    refine newPos_local hi (fun y hy => ?_) s
    rw [occ_join3]
    rw [hi] at hy
    have : occ (e₁.conf t) y = 0 := by
      apply occ_eq_zero
      intro j
      fin_cases j
      obtain ⟨h0, h1, h2⟩ := hsep t i
      rcases hy with rfl | rfl | rfl
      · exact fun h => h0 h.symm
      · intro h
        have h' : (e₁.conf t 0).1 = (e₂.conf t i).1 + 1 := h
        apply h2; rw [h']; ring
      · intro h
        have h' : (e₁.conf t 0).1 = (e₂.conf t i).1 - 1 := h
        apply h1; rw [h']; ring
    rw [this, add_zero]
  have hlone : ∀ t s, newPos A (join3 (e₂.conf t) (e₁.conf t)) 2 s =
      newPos A (e₁.conf t) 0 s := by
    intro t s
    have hi : join3 (e₂.conf t) (e₁.conf t) 2 = e₁.conf t 0 := rfl
    refine newPos_local hi (fun y hy => ?_) s
    rw [occ_join3]
    rw [hi] at hy
    have : occ (e₂.conf t) y = 0 := by
      apply occ_eq_zero
      intro j
      obtain ⟨h0, h1, h2⟩ := hsep t j
      rcases hy with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    rw [this, zero_add]
  refine ⟨{ conf := fun t => join3 (e₂.conf t) (e₁.conf t)
            active := fun t => ![e₂.active t 0, e₂.active t 1, e₁.active t 0]
            dir := fun t => ![e₂.dir t 0, e₂.dir t 1, e₁.dir t 0]
            start := by rw [e₂.start, e₁.start]
            step := ?_
            dir_range := ?_
            nonempty := ?_
            fair := ?_ }, fun _ => rfl⟩
  · intro t
    funext m
    rw [e₂.step, e₁.step]
    fin_cases m
    · change (if e₂.active t 0 = true then newPos A (e₂.conf t) 0 (e₂.dir t 0) else e₂.conf t 0) =
        (if e₂.active t 0 = true then newPos A (join3 (e₂.conf t) (e₁.conf t)) 0 (e₂.dir t 0)
          else e₂.conf t 0)
      rw [hpair t 0 0 rfl]
    · change (if e₂.active t 1 = true then newPos A (e₂.conf t) 1 (e₂.dir t 1) else e₂.conf t 1) =
        (if e₂.active t 1 = true then newPos A (join3 (e₂.conf t) (e₁.conf t)) 1 (e₂.dir t 1)
          else e₂.conf t 1)
      rw [hpair t 1 1 rfl]
    · change (if e₁.active t 0 = true then newPos A (e₁.conf t) 0 (e₁.dir t 0) else e₁.conf t 0) =
        (if e₁.active t 0 = true then newPos A (join3 (e₂.conf t) (e₁.conf t)) 2 (e₁.dir t 0)
          else e₁.conf t 0)
      rw [hlone t]
  · intro t m
    fin_cases m
    · exact e₂.dir_range t 0
    · exact e₂.dir_range t 1
    · exact e₁.dir_range t 0
  · intro t
    obtain ⟨j, hj⟩ := e₁.nonempty t
    fin_cases j
    exact ⟨2, hj⟩
  · intro m t
    fin_cases m
    · exact e₂.fair 0 t
    · exact e₂.fair 1 t
    · exact e₁.fair 0 t

variable {k : ℕ}

lemma occ_comp (c : Config G Col k) (π : Equiv.Perm (Fin k)) (x : G) :
    occ (fun i => c (π i)) x = occ c x := by
  unfold occ
  exact Equiv.sum_comp π (fun i => if (c i).1 = x then ({(c i).2} : Multiset Col) else 0)

lemma newPos_comp (c : Config G Col k) (π : Equiv.Perm (Fin k)) (i : Fin k) (s : ℤ) :
    newPos A (fun j => c (π j)) i s = newPos A c (π i) s :=
  newPos_local (c := fun j => c (π j)) (c' := c) (i := i) (i' := π i) rfl
    (fun y _ => occ_comp c π y) s

/-- **Relabelling the robots**: an execution from `c₀ ∘ π` gives one from `c₀`. -/
def relabel (π : Equiv.Perm (Fin k)) {c₀ : Config G Col k}
    (e : Execution A (fun i => c₀ (π i))) : Execution A c₀ where
  conf t := fun i => e.conf t (π.symm i)
  active t := fun i => e.active t (π.symm i)
  dir t := fun i => e.dir t (π.symm i)
  start := by funext i; rw [e.start]; simp
  step t := by
    funext i
    rw [e.step]
    simp only [stepS]
    have := newPos_comp (A := A) (fun j => e.conf t (π.symm j)) π (π.symm i)
      (e.dir t (π.symm i))
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at this
    rw [← this]
  dir_range t i := e.dir_range t _
  nonempty t := by
    obtain ⟨i, hi⟩ := e.nonempty t
    exact ⟨π i, by simpa using hi⟩
  fair i t := e.fair (π.symm i) t

lemma relabel_conf (π : Equiv.Perm (Fin k)) {c₀ : Config G Col k}
    (e : Execution A (fun i => c₀ (π i))) (t : ℕ) (i : Fin k) :
    (relabel π e).conf t i = e.conf t (π.symm i) := rfl

end Local

/-! ## Two robots are kept near their start (Theorem 12, SSYNC) -/

section Pair

variable {Col : Type} {A : Algo Col} {n : ℕ}

lemma terr_near {p b v : ZMod n} (hb : b = p - 1 ∨ b = p) (hv : InT v b) : Near (v - p) 3 := by
  rcases hb with rfl | rfl <;> rcases hv with rfl | rfl
  · exact near_of (-1) (by norm_num) (by push_cast; ring)
  · exact near_of 0 (by norm_num) (by push_cast; ring)
  · exact near_of 0 (by norm_num) (by push_cast; ring)
  · exact near_of 1 (by norm_num) (by push_cast; ring)

lemma list5_near {x m : ZMod n} (h : x ∈ [m - 2, m - 1, m, m + 1, m + 2]) : Near (x - m) 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact near_of (-2) (by norm_num) (by push_cast; ring)
  · exact near_of (-1) (by norm_num) (by push_cast; ring)
  · exact near_of 0 (by norm_num) (by push_cast; ring)
  · exact near_of 1 (by norm_num) (by push_cast; ring)
  · exact near_of 2 (by norm_num) (by push_cast; ring)

lemma inT_near {x a : ZMod n} (h : InT x a) : Near (x - a) 1 := by
  rcases h with rfl | rfl
  · exact near_of 0 (by norm_num) (by push_cast; ring)
  · exact near_of 1 (by norm_num) (by push_cast; ring)

/-- **Two robots are kept near their start** (the scheduler of Theorem 12, with the bound made
explicit): from every configuration of two robots on a ring of `n ≥ 6` nodes, some fair SSYNC
execution keeps every robot within distance `3` of a node occupied at the start. -/
theorem pair_confine (hn : 6 ≤ n) (hA : RespectsSymmetry A) (c₀ : Config (ZMod n) Col 2) :
    ∃ e : Execution A c₀, ∀ t i, ∃ j, Near ((e.conf t i).1 - (c₀ j).1) 3 := by
  obtain ⟨h1, -, -, -, -⟩ := smalls hn
  by_cases hd : Disconnected c₀
  · obtain ⟨b0, b1, hb0, hb1, e, -, hT⟩ := lemma5_territories hn hA c₀ hd
    refine ⟨e, fun t i => ?_⟩
    fin_cases i
    · exact ⟨0, terr_near hb0 (hT t).1⟩
    · exact ⟨1, terr_near hb1 (hT t).2⟩
  -- the two robots are connected: they lie on a pair `{a, a + 1}`
  obtain ⟨a, ha0, ha1⟩ : ∃ a, InT (c₀ 0).1 a ∧ InT (c₀ 1).1 a := by
    unfold Disconnected at hd
    by_cases d0 : (c₀ 1).1 - (c₀ 0).1 = 0
    · exact ⟨(c₀ 0).1, Or.inl rfl, Or.inl (by linear_combination d0)⟩
    by_cases d1 : (c₀ 1).1 - (c₀ 0).1 = 1
    · exact ⟨(c₀ 0).1, Or.inl rfl, Or.inr (by linear_combination d1)⟩
    have d2 : (c₀ 1).1 - (c₀ 0).1 = -1 := by
      by_contra d2; exact hd ⟨d0, d1, d2⟩
    exact ⟨(c₀ 1).1, Or.inr (by linear_combination -d2), Or.inl rfl⟩
  -- every node within `1` of `a`, or within `2` of `m` with `a ∈ {m - 1, m}`, is near robot 0
  have hp0 : Near ((c₀ 0).1 - a) 1 := inT_near ha0
  let pol := pairPol A a
  let R := runPol A pol c₀
  have hR : ∀ t, R (t + 1) = stepS A (R t) (pol (R t)).1 (pol (R t)).2 := fun _ => rfl
  let Good : Config (ZMod n) Col 2 → Prop := fun c => InT (c 0).1 a ∧ InT (c 1).1 a
  let Bad : Config (ZMod n) Col 2 → Prop := fun c =>
    ¬ InT (newPos A c 0 (keepDir (fun _ => a) c 0)).1 a ∨
      ¬ InT (newPos A c 1 (keepDir (fun _ => a) c 1)).1 a
  have hgood : ∀ c, ¬ Bad c → (pol c).1 = (fun _ => true) ∧
      Good (stepS A c (pol c).1 (pol c).2) := by
    intro c hc
    simp only [Bad, not_or, not_not] at hc
    have hp : (pol c).1 = fun _ => true := by
      simp only [pol, pairPol, hc.1, hc.2, not_true_eq_false, ite_false]
    refine ⟨hp, ?_⟩
    rw [hp]
    exact ⟨hc.1, hc.2⟩
  have hdir : ∀ c i, (pol c).2 i = 1 ∨ (pol c).2 i = -1 :=
    fun c i => keepDir_range (fun _ => a) c i
  have nearA : ∀ x, InT x a → Near (x - (c₀ 0).1) 3 := by
    intro x hx
    have := (inT_near hx).sub hp0
    rw [show x - a - ((c₀ 0).1 - a) = x - (c₀ 0).1 by ring] at this
    exact this.mono (by norm_num)
  by_cases hb : ∃ t, Bad (R t)
  · classical
    let T := Nat.find hb
    have hT : Bad (R T) := Nat.find_spec hb
    have hbefore : ∀ t < T, ¬ Bad (R t) := fun t ht => Nat.find_min hb ht
    have hG : ∀ t ≤ T, Good (R t) := by
      intro t
      induction t with
      | zero => intro _; exact ⟨ha0, ha1⟩
      | succ t ih =>
        intro ht
        rw [hR]
        exact (hgood _ (hbefore t (by omega))).2
    have hGT := hG T le_rfl
    obtain ⟨m, hm, hma⟩ : ∃ m : ZMod n,
        ((R (T + 1) 0).1 = m - 1 ∧ (R (T + 1) 1).1 = m + 1 ∨
          (R (T + 1) 0).1 = m + 1 ∧ (R (T + 1) 1).1 = m - 1) ∧ (a = m - 1 ∨ a = m) := by
      rw [hR]
      by_cases hb0 : ¬ InT (newPos A (R T) 0 (keepDir (fun _ => a) (R T) 0)).1 a
      · have hp : (pol (R T)).1 = fun i => decide (i = 0) := by
          simp only [pol, pairPol, hb0, not_false_eq_true, ite_true]
        have hs0 : stepS A (R T) (pol (R T)).1 (pol (R T)).2 0 =
            newPos A (R T) 0 (keepDir (fun _ => a) (R T) 0) := by
          simp only [stepS, hp]; rfl
        have hs1 : stepS A (R T) (pol (R T)).1 (pol (R T)).2 1 = R T 1 := by
          simp only [stepS, hp]; rfl
        rw [hs0, hs1]
        rcases pair_bad h1 hA (i := 0) (j := 1) (by decide) hGT.1 hGT.2 hb0 with
          ⟨_, hy, hz⟩ | ⟨_, hy, hz⟩
        · exact ⟨a, Or.inl ⟨hz, hy⟩, Or.inr rfl⟩
        · refine ⟨a + 1, Or.inr ⟨by rw [hz]; ring, by rw [hy]; ring⟩, Or.inl (by ring)⟩
      · have hb1 : ¬ InT (newPos A (R T) 1 (keepDir (fun _ => a) (R T) 1)).1 a := by
          rcases hT with h | h
          · exact absurd h hb0
          · exact h
        have hp : (pol (R T)).1 = fun i => decide (i = 1) := by
          simp only [pol, pairPol, hb0, hb1, not_false_eq_true, ite_true, ite_false]
        have hs0 : stepS A (R T) (pol (R T)).1 (pol (R T)).2 0 = R T 0 := by
          simp only [stepS, hp]; rfl
        have hs1 : stepS A (R T) (pol (R T)).1 (pol (R T)).2 1 =
            newPos A (R T) 1 (keepDir (fun _ => a) (R T) 1) := by
          simp only [stepS, hp]; rfl
        rw [hs0, hs1]
        rcases pair_bad h1 hA (i := 1) (j := 0) (by decide) hGT.2 hGT.1 hb1 with
          ⟨_, hy, hz⟩ | ⟨_, hy, hz⟩
        · exact ⟨a, Or.inr ⟨hy, hz⟩, Or.inr rfl⟩
        · refine ⟨a + 1, Or.inl ⟨by rw [hy]; ring, by rw [hz]; ring⟩, Or.inl (by ring)⟩
    obtain ⟨e₂, -, hin⟩ := gap2 hn hA (R (T + 1)) m hm
    let e := glue (A := A) (T + 1) R (fun t => (pol (R t)).1) (fun t => (pol (R t)).2) rfl
      (fun t _ => hR t) (fun t _ i => hdir _ i) (fun t _ => pairPol_ne a (R t)) e₂
    have nearM : ∀ x, x ∈ [m - 2, m - 1, m, m + 1, m + 2] → Near (x - (c₀ 0).1) 3 := by
      intro x hx
      have hmp : Near (m - (c₀ 0).1) 1 := by
        rcases hma with h | h <;> rcases ha0 with h' | h' <;> rw [h', h]
        · exact near_of 1 (by norm_num) (by push_cast; ring)
        · exact near_of 0 (by norm_num) (by push_cast; ring)
        · exact near_of 0 (by norm_num) (by push_cast; ring)
        · exact near_of (-1) (by norm_num) (by push_cast; ring)
      have := (list5_near hx).add hmp
      rw [show x - m + (m - (c₀ 0).1) = x - (c₀ 0).1 by ring] at this
      exact this
    refine ⟨e, fun t i => ⟨0, ?_⟩⟩
    rw [glue_conf]
    split_ifs with htT
    · rcases Nat.lt_or_ge t (T + 1) with ht' | ht'
      · obtain ⟨g0, g1⟩ := hG t (by omega)
        fin_cases i
        · exact nearA _ g0
        · exact nearA _ g1
      · have : t = T + 1 := le_antisymm htT ht'
        subst this
        apply nearM
        fin_cases i <;> rcases hm with hp | hp <;> simp [hp.1, hp.2]
    · exact nearM _ (hin _ _)
  · -- no robot ever leaves the pair: both robots stay on `{a, a + 1}`
    push Not at hb
    have hG : ∀ t, Good (R t) ∧ (pol (R t)).1 = (fun _ => true) := by
      intro t
      induction t with
      | zero => exact ⟨⟨ha0, ha1⟩, (hgood _ (hb 0)).1⟩
      | succ t ih =>
        refine ⟨?_, (hgood _ (hb (t + 1))).1⟩
        rw [hR]; exact (hgood _ (hb t)).2
    let e := runExec A pol c₀ hdir (fun t => pairPol_ne a (R t))
      (fun i t => ⟨t, le_rfl, by rw [(hG t).2]⟩)
    refine ⟨e, fun t i => ⟨0, ?_⟩⟩
    obtain ⟨⟨g0, g1⟩, -⟩ := hG t
    fin_cases i
    · exact nearA _ g0
    · exact nearA _ g1

end Pair

/-! ## Separated trios are confined -/

section Separated

variable {Col : Type} {A : Algo Col} {n : ℕ}

/-- Robot `l` is **lone**: both other robots are at distance at least `6` from it. -/
def Lone {G : Type} [CommRing G] (c : Config G Col 3) (l : Fin 3) : Prop :=
  ∀ m, m ≠ l → ¬ Near ((c m).1 - (c l).1) 5

/-- **A separated trio is confined**: if some robot is lone, some fair SSYNC execution keeps
every robot within distance `3` of a node occupied at the start.  The two other robots are
kept near their start by the scheduler of Theorem 12 (`pair_confine`), the lone robot in its
territory by Lemma 4; they never see each other. -/
theorem separated_confine (hn : 6 ≤ n) (hA : RespectsSymmetry A) (c : Config (ZMod n) Col 3)
    (l : Fin 3) (hl : Lone c l) :
    ∃ e : Execution A c, ∀ t i, ∃ j, Near ((e.conf t i).1 - (c j).1) 3 := by
  classical
  let π : Equiv.Perm (Fin 3) := Equiv.swap l 2
  have hπ : ∀ j : Fin 3, j ≠ 2 → π j ≠ l := by
    intro j hj h
    apply hj
    have := Equiv.swap_apply_eq_iff.mp h
    rw [this, Equiv.swap_apply_left]
  let c' : Config (ZMod n) Col 3 := fun i => c (π i)
  let x : Config (ZMod n) Col 2 := ![c' 0, c' 1]
  let y : Config (ZMod n) Col 1 := ![c l]
  obtain ⟨e₂, he₂⟩ := pair_confine hn hA x
  let b : Fin 1 → ZMod n := fun _ => (c l).1
  let e₁ := confExec A b y (by norm_num)
  have h1 : (1 : ZMod n) ≠ 0 := (smalls hn).1
  have he₁ : ∀ t, InT (e₁.conf t 0).1 (c l).1 := by
    intro t
    have hL := lemma4 h1 hA b y
      (fun i j h => absurd (congrArg (fun m => (y m).1) (Subsingleton.elim j i)) h)
      (fun i j _ => by rw [Subsingleton.elim i j])
      (fun i => by rw [Subsingleton.elim i 0]; exact Or.inl rfl)
      (fun i j h => absurd rfl h) t 0
    exact hL
  have hx : ∀ j : Fin 2, ¬ Near ((x j).1 - (c l).1) 5 ∧ ∃ j3, x j = c j3 := by
    intro j
    fin_cases j
    · exact ⟨hl _ (hπ 0 (by decide)), π 0, rfl⟩
    · exact ⟨hl _ (hπ 1 (by decide)), π 1, rfl⟩
  have hsep : ∀ t i, Apart (e₁.conf t 0).1 (e₂.conf t i).1 := by
    intro t i
    apply apart_of_not_near (he₁ t)
    intro hnear
    obtain ⟨j, hj⟩ := he₂ t i
    apply (hx j).1
    have := hnear.sub hj
    rw [show (e₂.conf t i).1 - (c l).1 - ((e₂.conf t i).1 - (x j).1) = (x j).1 - (c l).1 by ring]
      at this
    exact this
  have hjoin : c' = join3 x y := by
    funext m
    fin_cases m
    · rfl
    · rfl
    · show c (π 2) = c l
      rw [Equiv.swap_apply_right]
  obtain ⟨e₃, he₃⟩ := combine e₂ e₁ hsep c' hjoin
  refine ⟨relabel π e₃, fun t i => ?_⟩
  rw [relabel_conf, he₃]
  generalize π.symm i = m
  fin_cases m
  · obtain ⟨j, hj⟩ := he₂ t 0
    obtain ⟨j3, hj3⟩ := (hx j).2
    exact ⟨j3, by rw [← hj3]; exact hj⟩
  · obtain ⟨j, hj⟩ := he₂ t 1
    obtain ⟨j3, hj3⟩ := (hx j).2
    exact ⟨j3, by rw [← hj3]; exact hj⟩
  · exact ⟨l, (inT_near (he₁ t)).mono (by norm_num)⟩

end Separated

/-! ## Compact trios: the line run (Theorem 8 for three robots) -/

section Line

variable {Col : Type} {A : Algo Col} {k n : ℕ}

/-- All robots of a configuration on the line lie within distance `S` of each other. -/
def SpanLe (c : Config ℤ Col k) (S : ℕ) : Prop := ∀ i j, ((c i).1 - (c j).1).natAbs ≤ S

lemma occ_castS {S : ℕ} (hn : S + 2 ≤ n) {c : Config ℤ Col k} (hc : SpanLe c S) {i : Fin k}
    {y : ℤ} (hy : (y - (c i).1).natAbs ≤ 1) : occ (castC n c) (y : ZMod n) = occ c y := by
  unfold occ
  apply Finset.sum_congr rfl
  intro j _
  have hj : ((c j).1 - y).natAbs < n := by have := hc j i; omega
  have : ((c j).1 : ZMod n) = (y : ZMod n) ↔ (c j).1 = y := cast_eq_iff hj
  simp only [castC, this]

lemma view_castS {S : ℕ} (hn : S + 2 ≤ n) {c : Config ℤ Col k} (hc : SpanLe c S) (i : Fin k)
    (o : Orient) : view (castC n c) i o = view c i o := by
  have hl : occ (castC n c) (leftNode ((castC n c i).1) o) = occ c (leftNode (c i).1 o) := by
    rw [show (castC n c i).1 = ((c i).1 : ZMod n) from rfl, leftNode_cast]
    exact occ_castS hn hc (i := i) (by cases o <;> simp [leftNode])
  have hr : occ (castC n c) (rightNode ((castC n c i).1) o) = occ c (rightNode (c i).1 o) := by
    rw [show (castC n c i).1 = ((c i).1 : ZMod n) from rfl, rightNode_cast]
    exact occ_castS hn hc (i := i) (by cases o <;> simp [rightNode])
  have hm : occ (castC n c) ((castC n c i).1) = occ c (c i).1 :=
    occ_castS hn hc (i := i) (by simp)
  simp only [view, hl, hr, hm]
  rfl

lemma act_castS {S : ℕ} (hn : S + 2 ≤ n) {c : Config ℤ Col k} (hc : SpanLe c S) (i : Fin k) :
    act A (castC n c) i = act A c i := by
  unfold act; rw [view_castS hn hc, view_castS hn hc]

lemma noEnabled_castS {S : ℕ} (hn : S + 2 ≤ n) {c : Config ℤ Col k} (hc : SpanLe c S) :
    NoEnabled A (castC n c) ↔ NoEnabled A c := by
  unfold NoEnabled; simp only [act_castS hn hc]

lemma stepS_castS {S : ℕ} (hn : S + 2 ≤ n) {c : Config ℤ Col k} (hc : SpanLe c S)
    (a : Fin k → Bool) (s : Fin k → ℤ) : stepS A (castC n c) a s = castC n (stepS A c a s) := by
  funext i
  simp only [stepS, castC]
  split_ifs
  · unfold newPos
    rw [act_castS hn hc]
    rcases act A c i with _ | ⟨⟨col, mv⟩, o⟩
    · rfl
    · simp only [castC]; rw [target_cast]
  · rfl

/-- The execution that stays at a terminal configuration (any number of robots). -/
def constExecK {G : Type} [CommRing G] [DecidableEq G] (c : Config G Col k) (hk : 0 < k)
    (h : NoEnabled A c) : Execution A c where
  conf _ := c
  active _ _ := true
  dir _ _ := 1
  start := rfl
  step _ := by funext i; simp only [stepS, ite_true]; rw [newPos_none (h i)]
  dir_range _ _ := Or.inl rfl
  nonempty _ := ⟨⟨0, hk⟩, rfl⟩
  fair _ t := ⟨t, le_rfl, rfl⟩

lemma exists_unvisited_k {W : ℕ} (hn : 2 * W + 1 < n) (q : ℕ → Fin k → ZMod n)
    (h : ∀ t i, ∃ z : ℤ, z.natAbs ≤ W ∧ (z : ZMod n) = q t i) : ∃ x, ∀ t i, q t i ≠ x := by
  choose p hp using h
  obtain ⟨x, hx⟩ :=
    MobilityMatters.Theorems.RingCrashTerminating.exists_unvisited hn p (fun t i => (hp t i).1)
  exact ⟨x, fun t i h => hx t i (by rw [(hp t i).2, h])⟩

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- A trio on the line is **compact** when every robot has another robot within distance
`5`. -/
def Compact3 (c : Config ℤ Col 3) : Prop :=
  (((c 1).1 - (c 0).1).natAbs ≤ 5 ∨ ((c 2).1 - (c 0).1).natAbs ≤ 5) ∧
    (((c 1).1 - (c 0).1).natAbs ≤ 5 ∨ ((c 2).1 - (c 1).1).natAbs ≤ 5) ∧
    (((c 2).1 - (c 0).1).natAbs ≤ 5 ∨ ((c 2).1 - (c 1).1).natAbs ≤ 5)

lemma Compact3.span {c : Config ℤ Col 3} (h : Compact3 c) : SpanLe c 10 := by
  obtain ⟨h1, h2, h3⟩ := h
  intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;> omega

lemma not_compact3 {c : Config ℤ Col 3} (h : ¬ Compact3 c) :
    ∃ l, ∀ m, m ≠ l → 5 < ((c m).1 - (c l).1).natAbs := by
  unfold Compact3 at h
  by_cases h0 : 5 < ((c 1).1 - (c 0).1).natAbs ∧ 5 < ((c 2).1 - (c 0).1).natAbs
  · refine ⟨0, fun m hm => ?_⟩
    rcases fin3_cases m with rfl | rfl | rfl
    · exact absurd rfl hm
    · exact h0.1
    · exact h0.2
  by_cases h1 : 5 < ((c 1).1 - (c 0).1).natAbs ∧ 5 < ((c 2).1 - (c 1).1).natAbs
  · refine ⟨1, fun m hm => ?_⟩
    rcases fin3_cases m with rfl | rfl | rfl
    · omega
    · exact absurd rfl hm
    · exact h1.2
  · refine ⟨2, fun m hm => ?_⟩
    rcases fin3_cases m with rfl | rfl | rfl
    · omega
    · omega
    · exact absurd rfl hm

/-- A separated trio on the line, placed on a large ring, is separated there. -/
lemma lone_cast {c : Config ℤ Col 3} {W : ℕ} (hW : ∀ i, ((c i).1).natAbs ≤ W)
    (hn : 2 * W + 6 ≤ n) {l : Fin 3} (hl : ∀ m, m ≠ l → 5 < ((c m).1 - (c l).1).natAbs) :
    Lone (castC n c) l := by
  rintro m hm ⟨z, hz, hzeq⟩
  have h5 := hl m hm
  have hm' : ((((c m).1 - (c l).1 : ℤ)) : ZMod n) = (z : ZMod n) := by
    rw [hzeq]; simp [castC]
  have hWm := hW m
  have hWl := hW l
  have := (cast_eq_iff (n := n) (a := (c m).1 - (c l).1) (b := z) (by omega)).mp hm'
  omega

/-- **Theorem 8 for three robots** (the connected phase of Theorem 15).  For every rule table
respecting the §2.4 convention (any colours) and every initial pattern `P` on the line, there
is `N` such that on every ring of `n ≥ N` nodes some fair SSYNC execution from `P` is not a
terminating exploration.  The execution is FSYNC while the trio is compact and enabled; if
the trio becomes separated, `separated_confine` takes over. -/
theorem theorem8_three (hA : RespectsSymmetry A) (P : Config ℤ Col 3) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ e : Execution A (castC n P), ¬ ExploresTerminating e := by
  let pol₁ : Config ℤ Col 3 → (Fin 3 → Bool) × (Fin 3 → ℤ) :=
    fun _ => (fun _ => true, fun _ => 1)
  let L := runPol A pol₁ P
  have hL : ∀ t, L (t + 1) = stepS A (L t) (fun _ => true) (fun _ => 1) := fun _ => rfl
  let B := (P 0).1.natAbs + (P 1).1.natAbs + (P 2).1.natAbs
  have hbound : ∀ t i, (L t i).1.natAbs ≤ B + t := by
    intro t
    induction t with
    | zero =>
      intro i
      rcases fin3_cases i with rfl | rfl | rfl <;> simp only [L, runPol, B] <;> omega
    | succ t ih =>
      intro i
      have h := ih i
      rw [hL]
      simp only [stepS, ite_true]
      rcases newPos_mem (A := A) (L t) i (s := 1) with h' | h' | h' <;> rw [h'] <;> omega
  have hstepC : ∀ n, 12 ≤ n → ∀ t, Compact3 (L t) →
      castC n (L (t + 1)) = stepS A (castC n (L t)) (fun _ => true) (fun _ => 1) := by
    intro n hn t hc
    rw [stepS_castS (S := 10) (by omega) hc.span, hL]
  by_cases hall : ∀ t, Compact3 (L t) ∧ ¬ NoEnabled A (L t)
  · -- the trio stays compact and never terminates: the ring execution never terminates
    refine ⟨12, fun n hn => ?_⟩
    let e : Execution A (castC n P) :=
      { conf := fun t => castC n (L t)
        active := fun _ _ => true
        dir := fun _ _ => 1
        start := rfl
        step := fun t => hstepC n hn t (hall t).1
        dir_range := fun _ _ => Or.inl rfl
        nonempty := fun _ => ⟨0, rfl⟩
        fair := fun _ t => ⟨t, le_rfl, rfl⟩ }
    refine ⟨e, ?_⟩
    rintro ⟨-, t₀, ht₀⟩
    exact (hall t₀).2
      ((noEnabled_castS (S := 10) (by omega) (hall t₀).1.span).mp (ht₀ t₀ le_rfl))
  · -- `T`: the first instant at which the trio is terminal or separated
    push Not at hall
    classical
    let T := Nat.find hall
    have hT : Compact3 (L T) → NoEnabled A (L T) := Nat.find_spec hall
    have hbefore : ∀ t < T, Compact3 (L t) ∧ ¬ NoEnabled A (L t) := fun t ht => by
      have := Nat.find_min hall ht
      simp only [not_imp] at this
      exact this
    let W := B + T + 3
    refine ⟨2 * W + 12, fun n hn => ?_⟩
    have hn12 : 12 ≤ n := by omega
    have hrepL : ∀ t ≤ T, ∀ i, ∃ z : ℤ, z.natAbs ≤ W ∧ (z : ZMod n) = (castC n (L t) i).1 :=
      fun t ht i => ⟨(L t i).1, by have := hbound t i; omega, rfl⟩
    by_cases hc : Compact3 (L T)
    · -- the trio terminates at `T` after visiting few nodes
      have hne : NoEnabled A (castC n (L T)) :=
        (noEnabled_castS (S := 10) (by omega) hc.span).mpr (hT hc)
      let e := glue (A := A) T (fun t => castC n (L t)) (fun _ _ => true) (fun _ _ => 1) rfl
        (fun t ht => hstepC n hn12 t (hbefore t ht).1) (fun _ _ _ => Or.inl rfl)
        (fun _ _ => ⟨0, rfl⟩) (constExecK _ (by norm_num) hne)
      refine ⟨e, ?_⟩
      obtain ⟨x, hx⟩ := exists_unvisited_k (W := W) (by omega) (fun t i => (e.conf t i).1)
        (by
          intro t i
          rw [glue_conf]
          split_ifs with ht
          · exact hrepL t ht i
          · exact hrepL T le_rfl i)
      exact not_terminating_of_unvisited hx
    · -- the trio is separated at `T`: it is confined from `T` on
      obtain ⟨l, hl⟩ := not_compact3 hc
      have hlone : Lone (castC n (L T)) l :=
        lone_cast (W := B + T) (fun i => hbound T i) (by omega) hl
      obtain ⟨e₂, he₂⟩ := separated_confine (by omega) hA (castC n (L T)) l hlone
      let e := glue (A := A) T (fun t => castC n (L t)) (fun _ _ => true) (fun _ _ => 1) rfl
        (fun t ht => hstepC n hn12 t (hbefore t ht).1) (fun _ _ _ => Or.inl rfl)
        (fun _ _ => ⟨0, rfl⟩) e₂
      refine ⟨e, ?_⟩
      obtain ⟨x, hx⟩ := exists_unvisited_k (W := W) (by omega) (fun t i => (e.conf t i).1)
        (by
          intro t i
          rw [glue_conf]
          split_ifs with ht
          · exact hrepL t ht i
          · obtain ⟨j, z, hz, hzeq⟩ := he₂ (t - T) i
            refine ⟨(L T j).1 + z, by have := hbound T j; omega, ?_⟩
            push_cast
            rw [hzeq]
            simp only [castC]
            ring)
      exact not_terminating_of_unvisited hx

end Line

/-! ## Theorem 15 -/

section Theorem15

variable {Col : Type} {n : ℕ}

/-- Fewer than `n` nodes lie within distance `r` of three given nodes. -/
lemma exists_far (p : Fin 3 → ZMod n) (r : ℕ) (hn : 3 * (2 * r + 1) < n) :
    ∃ x : ZMod n, ∀ j, ¬ Near (x - p j) r := by
  have : NeZero n := ⟨by omega⟩
  let S : Finset (ZMod n) := Finset.univ.biUnion
    (fun j : Fin 3 => (Finset.Icc (-(r : ℤ)) r).image (fun z : ℤ => p j + (z : ZMod n)))
  have hS : S.card < n := by
    calc S.card ≤ ∑ j : Fin 3,
          ((Finset.Icc (-(r : ℤ)) r).image (fun z : ℤ => p j + (z : ZMod n))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 3, (Finset.Icc (-(r : ℤ)) r).card :=
          Finset.sum_le_sum (fun j _ => Finset.card_image_le)
      _ = 3 * (2 * r + 1) := by
          simp only [Int.card_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
          omega
      _ < n := hn
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (fun x _ => hc x : (Finset.univ : Finset (ZMod n)) ⊆ S)
    rw [Finset.card_univ, ZMod.card] at this
    omega
  refine ⟨x, fun j ⟨z, hz, hzeq⟩ => hx ?_⟩
  simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
  exact ⟨j, z, ⟨by omega, by omega⟩, by rw [hzeq]; ring⟩

/-- **Translation invariance** (SSYNC). -/
theorem not_terminating_shiftS {G : Type} [CommRing G] [DecidableEq G] {k : ℕ} (y : G)
    {A : Algo Col} {c₀ : Config G Col k} (h : ∃ e : Execution A c₀, ¬ ExploresTerminating e) :
    ∃ e : Execution A (shiftC y c₀), ¬ ExploresTerminating e := by
  obtain ⟨e, hn⟩ := h
  refine ⟨shiftExec y e, ?_⟩
  rintro ⟨hall, t₀, ht⟩
  apply hn
  refine ⟨fun x => ?_, t₀, fun t ht' => ?_⟩
  · obtain ⟨t, i, hi⟩ := hall (x + y)
    exact ⟨t, i, by simpa [shiftExec, shiftC] using hi⟩
  · have := ht t ht'
    intro i
    have h2 := this i
    simpa [shiftExec, act_shift] using h2

/-- The patterns of a compact trio: robot `0` on node `0`, the two others on `-10, …, 10`. -/
abbrev Pat (c : ℕ) := Fin c × (Fin 21 × Fin c) × (Fin 21 × Fin c)

/-- The configuration on the line of a pattern. -/
def pat3 {c : ℕ} (s : Pat c) : Config ℤ (Fin c) 3 :=
  ![((0 : ℤ), s.1), ((s.2.1.1 : ℤ) - 10, s.2.1.2), ((s.2.2.1 : ℤ) - 10, s.2.2.2)]

/-- **Theorem 15 of [Ooshita2022Ring]** (for a start chosen per ring, finitely many colours):
for every well-defined rule table over `c` colours and every choice of a start on every ring,
some ring of `n ≥ 6` nodes has a fair SSYNC execution from the start that is not a
terminating exploration.  So three robots do not solve terminating exploration of every ring
under SSYNC (nor under ASYNC). -/
theorem three_robots_not_terminate {c : ℕ} (A : Algo (Fin c)) (hA : WellDefined A)
    (start : ∀ n, Config (ZMod n) (Fin c) 3) :
    ∃ n, 6 ≤ n ∧ ¬ SolvesSSYNC A (start n) ExploresTerminating := by
  classical
  have h8 : ∀ s : Pat c, ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ e : Execution A (castC n (pat3 s)), ¬ ExploresTerminating e :=
    fun s => theorem8_three hA.respectsSymmetry (pat3 s)
  choose N hN using h8
  have hn30 : 30 ≤ max 30 (Finset.univ.sup N) := le_max_left _ _
  refine ⟨max 30 (Finset.univ.sup N), by omega, ?_⟩
  set n := max 30 (Finset.univ.sup N) with hn
  intro Hs
  by_cases hsep : ∃ l, Lone (start n) l
  · -- a separated start is confined at once
    obtain ⟨l, hl⟩ := hsep
    obtain ⟨e, he⟩ := separated_confine (by omega) hA.respectsSymmetry (start n) l hl
    obtain ⟨x, hx⟩ := exists_far (fun j => (start n j).1) 3 (by omega)
    refine not_terminating_of_unvisited (x := x) (fun t i hti => ?_) (Hs e)
    obtain ⟨j, hj⟩ := he t i
    rw [hti] at hj
    exact hx j hj
  · -- a compact start is a translate of a pattern
    push Not at hsep
    have hc : ∀ l, ∃ m, m ≠ l ∧ Near ((start n m).1 - (start n l).1) 5 := by
      intro l
      have := hsep l
      unfold Lone at this
      push Not at this
      exact this
    set P := fun i => (start n i).1 with hP
    have d0 : Near (P 1 - P 0) 5 ∨ Near (P 2 - P 0) 5 := by
      obtain ⟨m, hm, h⟩ := hc 0
      rcases fin3_cases m with rfl | rfl | rfl
      · exact absurd rfl hm
      · exact Or.inl h
      · exact Or.inr h
    have d1 : Near (P 1 - P 0) 5 ∨ Near (P 2 - P 1) 5 := by
      obtain ⟨m, hm, h⟩ := hc 1
      rcases fin3_cases m with rfl | rfl | rfl
      · exact Or.inl h.symm
      · exact absurd rfl hm
      · exact Or.inr h
    have d2 : Near (P 2 - P 0) 5 ∨ Near (P 2 - P 1) 5 := by
      obtain ⟨m, hm, h⟩ := hc 2
      rcases fin3_cases m with rfl | rfl | rfl
      · exact Or.inl h.symm
      · exact Or.inr h.symm
      · exact absurd rfl hm
    have key : Near (P 1 - P 0) 10 ∧ Near (P 2 - P 0) 10 := by
      rcases d0 with a | a
      · refine ⟨a.mono (by norm_num), ?_⟩
        rcases d2 with b | b
        · exact b.mono (by norm_num)
        · have := b.add a
          rwa [show P 2 - P 1 + (P 1 - P 0) = P 2 - P 0 by ring] at this
      · refine ⟨?_, a.mono (by norm_num)⟩
        rcases d1 with b | b
        · exact b.mono (by norm_num)
        · have := a.sub b
          rwa [show P 2 - P 0 - (P 2 - P 1) = P 1 - P 0 by ring] at this
    obtain ⟨⟨z1, hz1, e1⟩, ⟨z2, hz2, e2⟩⟩ := key
    let s : Pat c := ((start n 0).2, (⟨(z1 + 10).toNat, by omega⟩, (start n 1).2),
      (⟨(z2 + 10).toNat, by omega⟩, (start n 2).2))
    have hz1' : (((z1 + 10).toNat : ℕ) : ℤ) - 10 = z1 := by omega
    have hz2' : (((z2 + 10).toNat : ℕ) : ℤ) - 10 = z2 := by omega
    have hstart : start n = shiftC (start n 0).1 (castC n (pat3 s)) := by
      funext i
      rcases fin3_cases i with rfl | rfl | rfl
      · simp [shiftC, castC, pat3, s]
      · refine Prod.ext ?_ rfl
        show (start n 1).1 = (((((z1 + 10).toNat : ℕ) : ℤ) - 10 : ℤ) : ZMod n) + (start n 0).1
        rw [hz1', e1]
        simp only [hP]
        ring
      · refine Prod.ext ?_ rfl
        show (start n 2).1 = (((((z2 + 10).toNat : ℕ) : ℤ) - 10 : ℤ) : ZMod n) + (start n 0).1
        rw [hz2', e2]
        simp only [hP]
        ring
    have hle : N s ≤ n := le_trans (Finset.le_sup (Finset.mem_univ s)) (le_max_right _ _)
    have h1 := not_terminating_shiftS (start n 0).1 (hN s n hle)
    rw [← hstart] at h1
    obtain ⟨e, hne⟩ := h1
    exact hne (Hs e)

end Theorem15

end MobilityMatters.Survey.ExplorationLuminous.RingThreeStop
