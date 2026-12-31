module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourMotions

@[expose] public section

/-!
# One colour and the proximity goal: unequal rotations

Hub task #7398 (continues #7389). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common
chirality only (p. 3), so the adversary chooses the three rotations.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| the same with rotations chosen anew at each look | `cor2_three_one_fresh` (`UniformLower.lean`) | STATED ONLY; not treated here |
| not in the source: far from a side, two particles with opposite rotations are never far from the third one | `oneColourUnequal_opposite_not_alone` | PROVED. Hypotheses: the rule solves every admitted instance; a particle that sees nobody and no boundary stays (`(rule seesNone).2 = .stay`); `K j = K i + 3`, the third rotation is arbitrary; `Side a b`; `Start s` in the half-plane; round robin; all three at depth `1000` or more at time `r` |
| not in the source: the outcomes at a side for two equal rotations and one opposite rotation, for example `0, 0, 3` | `oneColourUnequal_side` | PROVED. Hypotheses: the rule solves every admitted instance; `LoneStays rule`; `K 1 = K 0`, `K 2 = K 0 + 3`; `Side a b`; `Start s` in the half-plane; round robin. Three outcomes are left, the third one is narrowed, not excluded |
| not in the source: one rule with three motions in the plane for the rotations `0, 0, 3` | `oneColourUnequal_three_motions` | PROVED. One rule, three starts, round robin, no boundary, no black hole |
| not in the source: for one unequal triple, every rule whose lone particle stays fails on an admitted world, or one rule solves all of them | - | NOT FORMALISED; open |
| not in the source: the third outcome does not occur for some unequal triple | - | NOT FORMALISED; open |
| not in the source: rules whose lone particle walks | - | NOT FORMALISED |

**No survey row is proved here.** If Corollary 2 holds, no rule satisfies the first hypothesis of the first
two theorems; they are necessary conditions for a solver.

## What is new about the third outcome

In the third outcome of `oneColourMotions_side` the group is deeper and deeper, each time in a
configuration that separates for ever in the plane. If lone particles stay, one particle waits and the
other two go away. It was open which particle waits. For the rotations `0, 0, 3` it can only be the
particle with rotation `3`: the pair that goes away has equal rotations. For three arbitrary rotations the
pair that goes away is not a pair with opposite rotations.

We found no argument against a pair with equal rotations that goes to the side and back over old nodes
while the third one waits: two such particles can walk in one direction under every schedule, if in each
configuration only one of them is enabled (a remark, not a Lean theorem).

## The proof: the scheduler can hold two particles in opposite frames

* `pview_pair`, `At.step`: as long as the third particle is out of sight, the pair moves as if it were
  alone (`pa`).
* `pa_mi`: a half-turn that exchanges the two particles also exchanges their frames. So if the two
  particles exchange their turns, the motion is turned by a half-turn.
* `macro_step`: from two contracted particles, a list of at most four turns, the first particle leading,
  gives two contracted particles again, or a configuration in which neither can move (one is expanded
  toward the other one's node).
* `hold`: contracted pairs in sight of each other have at most 25 displacements, so one comes back. The
  second configuration is the first one after a half-turn. The same turns with the two particles exchanged
  lead back to the first one. So the pair goes round for ever, and both have turns.
* `held`: with the turns of the third particle, which stays, this is a fair schedule under which nobody
  gets further than 400 from its place. `sched_fails`: a motion that is bounded under one fair schedule
  misses a black hole outside the bound. This contradicts a solver.

The round robin itself does not hold the pair: a pair in opposite frames may walk under it, for example if
each particle steps when it has the first turn (a remark, not a Lean theorem). The proof changes the schedule after time `r`.

## What the search says (a guide, not proved in Lean)

About 24 CPU-minutes, SAT solver, `ownscratch/lane2/t7398` (`s5.cpp`). Only *sequential* rules: in every
reachable configuration exactly one particle is enabled, and each move ends next to one fellow and within
distance 2 of both. Asked for: a motion to the right, one to the left with a step up at the right side, and
one down, each recognised by a fixed shape, from every start and for every assignment of the rotations.
* In the plane such rules exist for `0, 0, 3`. `rule3` is the part of one of them that the three motions
  use. In the samples we ran, none was found for `0, 0, 1`, `0, 0, 2`, `0, 0, 4`, `0, 0, 5`,
  `0, 1, 3`, `0, 2, 4`.
* For one choice of the three shapes, five of the six plane rules we found extend to each single side
  (the sixth was not decided for one side). For three fixed plane
  rules the solver reports UNSAT for two parallel sides `x = const`, and also for `x + y = const`: a
  particle in the opposite frame reads the right side as the others read the left side. Without a fixed
  plane rule this was not decided. So nothing follows for other shapes, or for rules that are not
  sequential.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace OneColourUnequal

open Fresh OneColourFixedOpp OneColourProximity OneColourSide

/-! ## Two particles, seen without the third -/

/-- The configuration of two particles, called `0` and `1` here; the third is absent. -/
def pc (s : Silbot.Shape × Silbot.Shape) : Conf := pr 0 1 (some s.1) (some s.2)

theorem pc_zero (s : Silbot.Shape × Silbot.Shape) : pc s 0 = some s.1 := rfl
theorem pc_one (s : Silbot.Shape × Silbot.Shape) : pc s 1 = some s.2 := rfl
theorem pc_two (s : Silbot.Shape × Silbot.Shape) : pc s 2 = none := rfl

/-- The two heads differ. -/
def Dis (s : Silbot.Shape × Silbot.Shape) : Prop := s.1.head ≠ s.2.head

theorem pc_inj {s : Silbot.Shape × Silbot.Shape} (h : Dis s) : Inj (pc s) :=
  inj_pr fun S T hS hT => by cases hS; cases hT; exact h

/-- What is read at the node of a fellow. -/
theorem pcell_fellow {f : Conf} (hi : Inj f) {y : Fin 3} {T : Silbot.Shape} (hy : f y = some T)
    {u : Node} (hu : T.head ≠ u) (o : LocalOrientation) :
    pcell f u o T.head = match T.tail with
      | none => .contracted 0
      | some z => .expanded 0 (if z = u ∨ InN2 u z then dirTo o T.head z else none) := by
  unfold pcell
  have s1 : (full f).shape y = T := by simp [full, hy]
  rw [ite_eq_right hu, at_some hi hy]
  simp only [s1]
  cases T.tail <;> rfl

theorem pcell_empty {f : Conf} {u x : Node} (h : ∀ y T, f y = some T → T.head ≠ x) (hx : x ≠ u)
    (o : LocalOrientation) : pcell f u o x = .empty := by
  unfold pcell
  rw [ite_eq_right hx, at_none h]

/-- **A particle does not notice who is out of sight**: two configurations in which it has the same shape
and the same fellow, and every other particle is more than two hops away, give the same view. -/
theorem pview_pair {f g : Conf} {i j i' j' : Fin 3} {S T : Silbot.Shape} (fi : Inj f) (gi : Inj g)
    (h1 : f i = some S) (h2 : f j = some T) (h1' : g i' = some S) (h2' : g j' = some T)
    (hf : ∀ y U, y ≠ i → y ≠ j → f y = some U → ¬ Box 2 (U.head - S.head))
    (hg : ∀ y U, y ≠ i' → y ≠ j' → g y = some U → ¬ Box 2 (U.head - S.head))
    (hST : T.head ≠ S.head) (o : LocalOrientation) : pview f i o = pview g i' o := by
  have hc : ∀ x, Box 2 (x - S.head) → pcell f S.head o x = pcell g S.head o x := by
    intro x hx
    by_cases hxu : x = S.head
    · subst hxu; simp [pcell]
    by_cases hxT : x = T.head
    · subst hxT; rw [pcell_fellow fi h2 hST, pcell_fellow gi h2' hST]
    · have key : ∀ (f : Conf) (i j : Fin 3), f i = some S → f j = some T →
          (∀ y U, y ≠ i → y ≠ j → f y = some U → ¬ Box 2 (U.head - S.head)) →
          ∀ y U, f y = some U → U.head ≠ x := by
        intro f i j h1 h2 hf y U hy e
        by_cases hi : y = i
        · subst hi; rw [h1] at hy; cases hy; exact hxu e.symm
        by_cases hj : y = j
        · subst hj; rw [h2] at hy; cases hy; exact hxT e.symm
        · exact hf y U hi hj hy (e ▸ hx)
      rw [pcell_empty (key f i j h1 h2 hf) hxu, pcell_empty (key g i' j' h1' h2' hg) hxu]
  have b1 : ∀ d, Box 2 (S.head + dirVec d - S.head) := fun d => by
    rw [add_sub_cancel_left]; exact (box_dir d).mono (by norm_num)
  have b2 : ∀ d e, Box 2 (S.head + dirVec d + dirVec e - S.head) := fun d e => by
    rw [add_assoc, add_sub_cancel_left]; exact (box_dir d).add e
  have s1 : (full f).shape i = S := by simp [full, h1]
  have s2 : (full g).shape i' = S := by simp [full, h1']
  unfold pview
  simp only [s1, s2, View.mk.injEq]
  exact ⟨funext fun d => hc _ (b1 _), funext fun d => funext fun e => hc _ (b2 _ _), trivial⟩

/-! ### Moves -/

theorem mv_none (f : Conf) (p : Node) (a : Silbot.Decision) : mv f ⟨p, none⟩ a = ⟨p, none⟩ ∨
    ∃ d, mv f ⟨p, none⟩ a = ⟨p, some (p + dirVec d)⟩ ∧ ¬ Edg f p (p + dirVec d) := by
  cases a with
  | stay => exact Or.inl rfl
  | toward w =>
    simp only [mv]
    split_ifs with h
    · obtain ⟨⟨d, rfl⟩, h⟩ := h
      exact Or.inr ⟨d, rfl, h⟩
    · exact Or.inl rfl

theorem mv_some (f : Conf) (p w : Node) (a : Silbot.Decision) :
    mv f ⟨p, some w⟩ a = if Occ f w then ⟨p, some w⟩ else ⟨w, none⟩ := rfl

theorem mv_near {f : Conf} {S : Silbot.Shape} (h : Val S) (a : Silbot.Decision) :
    Box 1 ((mv f S a).head - S.head) := by
  rcases OneColourProximity.mv_head f S a with e | e
  · rw [e, sub_self]; simp [Box]
  · obtain ⟨d, hd⟩ := h _ e
    rw [hd, add_sub_cancel_left]; exact box_dir d

theorem dir_ne (p : Node) (d : ZMod 6) : p + dirVec d ≠ p := by
  intro h
  have h' : dirVec d = 0 := by simpa using h
  clear h
  revert d; decide

theorem occ_pc {s : Silbot.Shape × Silbot.Shape} {w : Node} :
    Occ (pc s) w ↔ s.1.head = w ∨ s.2.head = w := by
  constructor
  · rintro ⟨y, hy⟩
    obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by clear hy; revert y; decide
    · exact Or.inl (Option.some.inj hy)
    · exact Or.inr (Option.some.inj hy)
    · cases hy
  · rintro (h | h)
    · exact ⟨0, congrArg some h⟩
    · exact ⟨1, congrArg some h⟩

theorem Occ.of {f : Conf} {y : Fin 3} {T : Silbot.Shape} (h : f y = some T) : Occ f T.head :=
  ⟨y, by rw [h]; rfl⟩

/-- The move of a particle does not depend on a contracted particle that is far away. -/
theorem mv_pair {f g : Conf} {i j i' j' : Fin 3} {S T : Silbot.Shape}
    (h1 : f i = some S) (h2 : f j = some T) (h1' : g i' = some S) (h2' : g j' = some T)
    (hf : ∀ y U, y ≠ i → y ≠ j → f y = some U → ¬ Box 2 (U.head - S.head) ∧ U.tail = none)
    (hg : ∀ y U, y ≠ i' → y ≠ j' → g y = some U → ¬ Box 2 (U.head - S.head) ∧ U.tail = none)
    (hv : Val S) (a : Silbot.Decision) : mv f S a = mv g S a := by
  have ho : ∀ d, Occ f (S.head + dirVec d) ↔ Occ g (S.head + dirVec d) := by
    intro d
    have key : ∀ (f g : Conf) (i j i' j' : Fin 3), f i = some S → f j = some T → g i' = some S →
        g j' = some T → (∀ y U, y ≠ i → y ≠ j → f y = some U → ¬ Box 2 (U.head - S.head) ∧ U.tail = none) →
        Occ f (S.head + dirVec d) → Occ g (S.head + dirVec d) := by
      rintro f g i j i' j' h1 h2 h1' h2' hf ⟨y, hy⟩
      obtain ⟨U, hU, e⟩ := Option.map_eq_some_iff.1 hy
      by_cases hi : y = i
      · subst hi; rw [h1] at hU; cases hU; exact e ▸ Occ.of h1'
      by_cases hj : y = j
      · subst hj; rw [h2] at hU; cases hU; exact e ▸ Occ.of h2'
      · refine absurd ?_ (hf y U hi hj hU).1
        change U.head = _ at e
        rw [e, add_sub_cancel_left]; exact (box_dir d).mono (by norm_num)
    exact ⟨key f g i j i' j' h1 h2 h1' h2' hf, key g f i' j' i j h1' h2' h1 h2 hg⟩
  have he : ∀ h t, Edg f h t ↔ Edg g h t := by
    intro h t
    have key : ∀ (f g : Conf) (i j i' j' : Fin 3), f i = some S → f j = some T → g i' = some S →
        g j' = some T → (∀ y U, y ≠ i → y ≠ j → f y = some U → ¬ Box 2 (U.head - S.head) ∧ U.tail = none) →
        Edg f h t → Edg g h t := by
      rintro f g i j i' j' h1 h2 h1' h2' hf ⟨y, hy⟩
      by_cases hi : y = i
      · subst hi; rw [h1] at hy; exact ⟨i', by rw [h1']; exact hy⟩
      by_cases hj : y = j
      · subst hj; rw [h2] at hy; exact ⟨j', by rw [h2']; exact hy⟩
      · rcases hy with hy | hy <;> cases (hf y _ hi hj hy).2
    exact ⟨key f g i j i' j' h1 h2 h1' h2' hf, key g f i' j' i j h1' h2' h1 h2 hg⟩
  obtain ⟨p, _ | w⟩ := S
  · cases a with
    | stay => rfl
    | toward w => simp only [mv, he]
  · obtain ⟨d, hd⟩ := hv w rfl
    change w = p + dirVec d at hd
    subst hd
    have := ho d
    simp only [mv_some]
    by_cases h : Occ f (p + dirVec d)
    · rw [ite_eq_left h, ite_eq_left (this.1 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (this.2 h')]

/-! ## The motion of two particles in opposite frames -/

/-- The frames of the two particles: `κ` and the opposite one. -/
def fr (κ : ZMod 6) : Fin 3 → ZMod 6 := ![κ, κ + 3, 0]

section Pair
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (κ : ZMod 6)

/-- One turn of the first (`true`) or the second particle (`false`), with nobody else around. -/
def pa (s : Silbot.Shape × Silbot.Shape) : Bool → Silbot.Shape × Silbot.Shape
  | true => (mv (pc s) s.1 (pdec rule (fr κ) (pc s) 0 s.1), s.2)
  | false => (s.1, mv (pc s) s.2 (pdec rule (fr κ) (pc s) 1 s.2))

/-- The turns of a list, one after the other. -/
def prun (s : Silbot.Shape × Silbot.Shape) (l : List Bool) : Silbot.Shape × Silbot.Shape :=
  l.foldl (pa rule κ) s

variable {rule κ}

theorem prun_append (s : Silbot.Shape × Silbot.Shape) (l m : List Bool) :
    prun rule κ s (l ++ m) = prun rule κ (prun rule κ s l) m := List.foldl_append

theorem pa_dis {s : Silbot.Shape × Silbot.Shape} (h : Dis s) (x : Bool) : Dis (pa rule κ s x) := by
  cases x with
  | true =>
    rcases OneColourFixedOpp.mv_head (pc s) s.1 (pdec rule (fr κ) (pc s) 0 s.1) with e | e
    · show (mv _ _ _).head ≠ _
      rw [e]; exact h
    · exact fun e' => e (occ_pc.2 (Or.inr e'.symm))
  | false =>
    rcases OneColourFixedOpp.mv_head (pc s) s.2 (pdec rule (fr κ) (pc s) 1 s.2) with e | e
    · show _ ≠ (mv _ _ _).head
      rw [e]; exact h
    · exact fun e' => e (occ_pc.2 (Or.inl e'))

theorem prun_dis {s : Silbot.Shape × Silbot.Shape} (h : Dis s) (l : List Bool) :
    Dis (prun rule κ s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons x l ih => exact ih (pa_dis h x)

/-- Both targets are neighbours. -/
def Vl (s : Silbot.Shape × Silbot.Shape) : Prop := Val s.1 ∧ Val s.2

theorem pa_vl {s : Silbot.Shape × Silbot.Shape} (h : Vl s) (x : Bool) : Vl (pa rule κ s x) := by
  cases x with
  | true => exact ⟨mv_val h.1 _, h.2⟩
  | false => exact ⟨h.1, mv_val h.2 _⟩

/-! ### The half-turn -/

/-- The half-turn `x ↦ σ - x`, with the two particles exchanged. -/
def mi (σ : Node) (s : Silbot.Shape × Silbot.Shape) : Silbot.Shape × Silbot.Shape := (rs σ s.2, rs σ s.1)

theorem pc_mi (σ : Node) (s : Silbot.Shape × Silbot.Shape) : pc (mi σ s) = rc σ 0 1 (pc s) :=
  (rc_pr σ (show (0 : Fin 3) ≠ 1 by decide) (some s.1) (some s.2)).symm

theorem mi_dis {σ : Node} {s : Silbot.Shape × Silbot.Shape} (h : Dis s) : Dis (mi σ s) :=
  fun e => h (sub_right_injective e).symm

/-- **After a half-turn the opposite frame shows the same view.** -/
theorem pview_mi (σ : Node) {f : Conf} (hi : Inj f) {x : Fin 3} {S : Silbot.Shape} (hS : f x = some S)
    (k : ZMod 6) : pview (rc σ 0 1 f) (ex 0 1 x) ⟨k + 3, false⟩ = pview f x ⟨k, false⟩ := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = |S.head.1| + |S.head.2| + |σ.1| + |σ.2| + 4 := ⟨_, rfl⟩
  have a1 := abs_le.1 (le_refl |S.head.1|)
  have a2 := abs_le.1 (le_refl |S.head.2|)
  have a3 := abs_le.1 (le_refl |σ.1|)
  have a4 := abs_le.1 (le_refl |σ.2|)
  have n1 := abs_nonneg S.head.1
  have n2 := abs_nonneg S.head.2
  have n3 := abs_nonneg σ.1
  have n4 := abs_nonneg σ.2
  have sym : ∀ v, (sy N σ).Has (σ - v) ↔ (sy N σ).Has v := by
    intro v
    simp only [Area.Has, sy, Prod.fst_sub, Prod.snd_sub]
    constructor <;> intro h <;> omega
  have near : ∀ v, Box 2 (v - S.head) → (sy N σ).Has v := by
    intro v hv
    simp only [Box, Area.Has, sy, Prod.fst_sub, Prod.snd_sub] at *
    omega
  have b1 : ∀ d, (sy N σ).Has (S.head + dirVec d) := fun d => near _ (by
    rw [add_sub_cancel_left]; exact (box_dir d).mono (by norm_num))
  have b2 : ∀ d e, (sy N σ).Has (S.head + dirVec d + dirVec e) := fun d e => near _ (by
    rw [add_assoc, add_sub_cancel_left]; exact (box_dir d).add e)
  have b1' : ∀ d, (sy N σ).Has (σ - S.head + dirVec d) := fun d => by
    have := (sym _).2 (b1 (d + 3))
    rwa [dir_rot, add_assoc, show (3 : ZMod 6) + 3 = 0 by decide, add_zero] at this
  have b2' : ∀ d e, (sy N σ).Has (σ - S.head + dirVec d + dirVec e) := fun d e => by
    have := (sym _).2 (b2 (d + 3) (e + 3))
    rwa [dir_rot, sub_add_eq_sub_sub, sub_eq_add_neg _ (dirVec (d + 3)), ← dirVec_add_three,
      add_assoc d, add_assoc e, show (3 : ZMod 6) + 3 = 0 by decide, add_zero, add_zero] at this
  have e1 : pview f x ⟨k, false⟩ = look (sy N σ) (full f) x ⟨k, false⟩ :=
    (vf_plane (K := fun _ => k) hS b1 b2).symm
  have e2 : pview (rc σ 0 1 f) (ex 0 1 x) ⟨k + 3, false⟩ =
      look (sy N σ) (full (rc σ 0 1 f)) (ex 0 1 x) ⟨k + 3, false⟩ :=
    (vf_plane (K := fun _ => k + 3) (rc_some hS) b1' b2').symm
  rw [e1, e2]
  exact look_rot _ σ 0 1 hi hS k (fun d => sym _) fun d e => sym _

theorem pdec_mi (σ : Node) {f : Conf} (hi : Inj f) {x : Fin 3} {S : Silbot.Shape} (hS : f x = some S)
    {K : Fin 3 → ZMod 6} (hK : K (ex 0 1 x) = K x + 3) :
    pdec rule K (rc σ 0 1 f) (ex 0 1 x) (rs σ S) = na σ (pdec rule K f x S) := by
  unfold pdec
  rw [hK, pview_mi σ hi hS]
  obtain ⟨p, _ | w⟩ := S
  · simp only [rs, Option.map_none, ite_true]
    cases (rule (pview f x ⟨K x, false⟩)).2 with
    | stay => rfl
    | expand d =>
      show Silbot.Decision.toward (σ - p + dirVec (K x + 3 + d)) = .toward (σ - (p + dirVec (K x + d)))
      rw [dir_rot, add_right_comm]
  · simp [rs, na]

/-- **Exchanging the turns of the two particles turns the motion by a half-turn.** -/
theorem pa_mi (σ : Node) {s : Silbot.Shape × Silbot.Shape} (h : Dis s) (x : Bool) :
    pa rule κ (mi σ s) (!x) = mi σ (pa rule κ s x) := by
  have hi := pc_inj h
  cases x with
  | true =>
    have h1 := pdec_mi (rule := rule) (K := fr κ) σ hi (pc_zero s) rfl
    refine Prod.ext rfl ?_
    show mv (pc (mi σ s)) (rs σ s.1) (pdec rule (fr κ) (pc (mi σ s)) 1 (rs σ s.1)) = rs σ (mv _ _ _)
    rw [pc_mi]
    exact (congrArg _ h1).trans (mv_rot _ _ _)
  | false =>
    have h1 := pdec_mi (rule := rule) (K := fr κ) σ hi (pc_one s) (by
      show κ = κ + 3 + 3
      rw [add_assoc, show (3 : ZMod 6) + 3 = 0 by decide, add_zero])
    refine Prod.ext ?_ rfl
    show mv (pc (mi σ s)) (rs σ s.2) (pdec rule (fr κ) (pc (mi σ s)) 0 (rs σ s.2)) = rs σ (mv _ _ _)
    rw [pc_mi]
    exact (congrArg _ h1).trans (mv_rot _ _ _)

theorem prun_mi (σ : Node) {s : Silbot.Shape × Silbot.Shape} (h : Dis s) (l : List Bool) :
    prun rule κ (mi σ s) (l.map not) = mi σ (prun rule κ s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    show prun rule κ (pa rule κ (mi σ s) (!x)) (l.map not) = _
    rw [pa_mi σ h, ih (pa_dis h x)]; rfl

/-! ### From one contracted pair to the next -/

/-- Both contracted, at `u.1` and `u.2`. -/
def cp (u : Node × Node) : Silbot.Shape × Silbot.Shape := (⟨u.1, none⟩, ⟨u.2, none⟩)

theorem mi_cp (σ : Node) (u : Node × Node) : mi σ (cp u) = cp (σ - u.2, σ - u.1) := rfl

/-- Neither particle changes anything in its turn. -/
def Frozen (rule : View 1 → Option (Fin 1) × Silbot.Action) (κ : ZMod 6)
    (s : Silbot.Shape × Silbot.Shape) : Prop := ∀ x, pa rule κ s x = s

/-- The first particle is expanded toward the node of the second. -/
theorem stuck_one {p q : Node} (hpq : p ≠ q) :
    Frozen rule κ (⟨p, some q⟩, ⟨q, none⟩) ∨
      ∃ v, v.1 ≠ v.2 ∧ prun rule κ (⟨p, some q⟩, ⟨q, none⟩) [false, false, true] = cp v := by
  have h1 : pa rule κ (⟨p, some q⟩, ⟨q, none⟩) true = (⟨p, some q⟩, ⟨q, none⟩) :=
    Prod.ext (ite_eq_left (occ_pc.2 (Or.inr rfl))) rfl
  rcases mv_none (pc (⟨p, some q⟩, ⟨q, none⟩)) q
      (pdec rule (fr κ) (pc (⟨p, some q⟩, ⟨q, none⟩)) 1 ⟨q, none⟩) with h | ⟨d, h, he⟩
  · left
    intro x
    cases x with
    | true => exact h1
    | false => exact Prod.ext rfl h
  · right
    have hne : q + dirVec d ≠ p := fun e => he ⟨0, Or.inr (by rw [e]; rfl)⟩
    refine ⟨(q, q + dirVec d), (dir_ne q d).symm, ?_⟩
    have e1 : pa rule κ (⟨p, some q⟩, ⟨q, none⟩) false = (⟨p, some q⟩, ⟨q, some (q + dirVec d)⟩) :=
      Prod.ext rfl h
    have e2 : pa rule κ (⟨p, some q⟩, ⟨q, some (q + dirVec d)⟩) false =
        (⟨p, some q⟩, ⟨q + dirVec d, none⟩) :=
      Prod.ext rfl (ite_eq_right fun ho => by
        rcases occ_pc.1 ho with e | e
        · exact hne e.symm
        · exact dir_ne q d e.symm)
    have e3 : pa rule κ (⟨p, some q⟩, ⟨q + dirVec d, none⟩) true = cp (q, q + dirVec d) :=
      Prod.ext (ite_eq_right fun ho => by
        rcases occ_pc.1 ho with e | e
        · exact hpq e
        · exact dir_ne q d e) rfl
    show pa rule κ (pa rule κ (pa rule κ _ false) false) true = _
    rw [e1, e2, e3]

/-- The second particle is expanded toward the node of the first: the same after a half-turn. -/
theorem stuck_two {p q : Node} (hpq : p ≠ q) :
    Frozen rule κ (⟨p, none⟩, ⟨q, some p⟩) ∨
      ∃ v, v.1 ≠ v.2 ∧ prun rule κ (⟨p, none⟩, ⟨q, some p⟩) [true, true, false] = cp v := by
  have hd : Dis (⟨p, some q⟩, ⟨q, none⟩) := hpq
  have e : ((⟨p, none⟩, ⟨q, some p⟩) : Silbot.Shape × Silbot.Shape) =
      mi (p + q) (⟨p, some q⟩, ⟨q, none⟩) := by
    simp [mi, rs]
  rcases stuck_one (rule := rule) (κ := κ) hpq with h | ⟨v, hv, h⟩
  · left
    intro x
    have := pa_mi (rule := rule) (κ := κ) (p + q) hd (!x)
    rw [Bool.not_not, h] at this
    rw [e]; exact this
  · right
    refine ⟨(p + q - v.2, p + q - v.1), fun e => hv (sub_right_injective e).symm, ?_⟩
    have := prun_mi (rule := rule) (κ := κ) (p + q) hd [false, false, true]
    rw [e]
    exact this.trans (by rw [h]; rfl)

/-- **From one contracted pair to the next**, the first particle leading, or to a configuration in which
neither particle can move. -/
theorem macro_step {u : Node × Node} (hu : u.1 ≠ u.2) : ∃ (l : List Bool) (v : Node × Node),
    l.length ≤ 4 ∧ true ∈ l ∧
      ((v.1 ≠ v.2 ∧ prun rule κ (cp u) l = cp v) ∨ Frozen rule κ (prun rule κ (cp u) l)) := by
  obtain ⟨p, q⟩ := u
  rcases mv_none (pc (cp (p, q))) p (pdec rule (fr κ) (pc (cp (p, q))) 0 ⟨p, none⟩) with h | ⟨d, h, -⟩
  · exact ⟨[true], (p, q), by simp, by simp, Or.inl ⟨hu, Prod.ext h rfl⟩⟩
  have e1 : pa rule κ (cp (p, q)) true = (⟨p, some (p + dirVec d)⟩, ⟨q, none⟩) := Prod.ext h rfl
  by_cases hq : p + dirVec d = q
  · rw [hq] at e1
    rcases stuck_one (rule := rule) (κ := κ) hu with h | ⟨v, hv, h⟩
    · refine ⟨[true], (p, q), by simp, by simp, Or.inr ?_⟩
      show Frozen rule κ (pa rule κ _ true)
      rw [e1]; exact h
    · refine ⟨[true, false, false, true], v, by simp, by simp, Or.inl ⟨hv, ?_⟩⟩
      show prun rule κ (pa rule κ _ true) [false, false, true] = _
      rw [e1]; exact h
  · refine ⟨[true, true], (p + dirVec d, q), by simp, by simp, Or.inl ⟨hq, ?_⟩⟩
    show pa rule κ (pa rule κ _ true) true = _
    rw [e1]
    exact Prod.ext (ite_eq_right fun ho => by
      rcases occ_pc.1 ho with e | e
      · exact dir_ne p d e.symm
      · exact hq e.symm) rfl

/-- From any configuration of the pair to a contracted one, or to one in which neither can move. -/
theorem settle {s : Silbot.Shape × Silbot.Shape} (hs : Dis s) (hv : Vl s) : ∃ l : List Bool,
    l.length ≤ 5 ∧ ((∃ v, v.1 ≠ v.2 ∧ prun rule κ s l = cp v) ∨ Frozen rule κ (prun rule κ s l)) := by
  obtain ⟨⟨p, tp⟩, ⟨q, tq⟩⟩ := s
  change p ≠ q at hs
  have nb : ∀ {x : Node} {t : Option Node} {w : Node}, Val ⟨x, t⟩ → t = some w → w ≠ x := by
    intro x t w h e
    obtain ⟨d, hd⟩ := h w e
    rw [hd]; exact dir_ne x d
  -- the second particle finishes its expansion
  have second : ∀ {p q w : Node}, w ≠ p → w ≠ q →
      pa rule κ (⟨p, none⟩, ⟨q, some w⟩) false = cp (p, w) := fun h1 h2 =>
    Prod.ext rfl (ite_eq_right fun ho => (occ_pc.1 ho).elim (fun e => h1 e.symm) fun e => h2 e.symm)
  have first : ∀ {p q w : Node} {t : Option Node}, w ≠ p → w ≠ q →
      pa rule κ (⟨p, some w⟩, ⟨q, t⟩) true = (⟨w, none⟩, ⟨q, t⟩) := fun h1 h2 =>
    Prod.ext (ite_eq_right fun ho => (occ_pc.1 ho).elim (fun e => h1 e.symm) fun e => h2 e.symm) rfl
  -- the first particle is contracted
  have half : ∀ {p q : Node} {t : Option Node}, p ≠ q → Val ⟨q, t⟩ → ∃ l : List Bool, l.length ≤ 3 ∧
      ((∃ v, v.1 ≠ v.2 ∧ prun rule κ (⟨p, none⟩, ⟨q, t⟩) l = cp v) ∨
        Frozen rule κ (prun rule κ (⟨p, none⟩, ⟨q, t⟩) l)) := by
    intro p q t hpq hv
    cases t with
    | none => exact ⟨[], by simp, Or.inl ⟨(p, q), hpq, rfl⟩⟩
    | some w =>
      have hw := nb hv rfl
      by_cases hwp : w = p
      · subst hwp
        rcases stuck_two (rule := rule) (κ := κ) hpq with h | ⟨v, hv, h⟩
        · exact ⟨[], by simp, Or.inr h⟩
        · exact ⟨_, by simp, Or.inl ⟨v, hv, h⟩⟩
      · exact ⟨[false], by simp, Or.inl ⟨(p, w), Ne.symm hwp, second hwp hw⟩⟩
  cases tp with
  | none =>
    obtain ⟨l, hl, h⟩ := half hs hv.2
    exact ⟨l, by omega, h⟩
  | some w =>
    have hw := nb hv.1 rfl
    by_cases hwq : w = q
    · subst hwq
      cases tq with
      | none =>
        rcases stuck_one (rule := rule) (κ := κ) hs with h | ⟨v, hv, h⟩
        · exact ⟨[], by simp, Or.inr h⟩
        · exact ⟨_, by simp, Or.inl ⟨v, hv, h⟩⟩
      | some z =>
        have hz := nb hv.2 rfl
        by_cases hzp : z = p
        · subst hzp
          refine ⟨[], by simp, Or.inr fun x => ?_⟩
          cases x with
          | true => exact Prod.ext (ite_eq_left (occ_pc.2 (Or.inr rfl))) rfl
          | false => exact Prod.ext rfl (ite_eq_left (occ_pc.2 (Or.inl rfl)))
        · refine ⟨[false, true], by simp, Or.inl ⟨(w, z), hz.symm, ?_⟩⟩
          have e1 : pa rule κ (⟨p, some w⟩, ⟨w, some z⟩) false = (⟨p, some w⟩, ⟨z, none⟩) :=
            Prod.ext rfl (ite_eq_right fun ho =>
              (occ_pc.1 ho).elim (fun e => hzp e.symm) fun e => hz e.symm)
          show pa rule κ (pa rule κ _ false) true = _
          rw [e1]; exact first hw hz.symm
    · obtain ⟨l, hl, h⟩ := half hwq hv.2
      refine ⟨true :: l, by simp; omega, ?_⟩
      have e : prun rule κ (⟨p, some w⟩, ⟨q, tq⟩) (true :: l) =
          prun rule κ (⟨w, none⟩, ⟨q, tq⟩) l := by
        show prun rule κ (pa rule κ _ true) l = _
        rw [first hw hwq]
      rw [e]; exact h

/-! ### The pair can be held -/

theorem frozen_run {s : Silbot.Shape × Silbot.Shape} (h : Frozen rule κ s) :
    prun rule κ s [true, false] = s := by
  show pa rule κ (pa rule κ s true) false = s
  rw [h, h]

/-- Two contracted particles that do not see each other stay. -/
theorem lone_cp (hst : (rule seesNone).2 = .stay) {u : Node × Node} (h : ¬ Box 2 (u.2 - u.1)) :
    Frozen rule κ (cp u) := by
  have h' : ¬ Box 2 (u.1 - u.2) := fun h' => h (by
    simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)
  intro x
  cases x with
  | true =>
    refine Prod.ext ?_ rfl
    show mv _ ⟨u.1, none⟩ (pdec rule (fr κ) (pc (cp u)) 0 ⟨u.1, none⟩) = _
    have e : pview (pc (cp u)) 0 ⟨fr κ 0, false⟩ = seesNone := pview_none rfl (fun y S hy hS => by
      obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by clear hy hS; revert y; decide
      · exact absurd rfl hy
      · cases hS; exact h
      · cases hS) _ rfl
    unfold pdec
    rw [e, hst]; rfl
  | false =>
    refine Prod.ext rfl ?_
    show mv _ ⟨u.2, none⟩ (pdec rule (fr κ) (pc (cp u)) 1 ⟨u.2, none⟩) = _
    have e : pview (pc (cp u)) 1 ⟨fr κ 1, false⟩ = seesNone := pview_none rfl (fun y S hy hS => by
      obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by clear hy hS; revert y; decide
      · cases hS; exact h'
      · exact absurd rfl hy
      · cases hS) _ rfl
    unfold pdec
    rw [e, hst]; rfl

/-- `n` steps from one contracted pair to the next, unless the pair freezes before. -/
theorem chain (n : ℕ) : ∀ u : Node × Node, u.1 ≠ u.2 →
    (∃ P : List Bool, P.length ≤ 4 * n ∧ Frozen rule κ (prun rule κ (cp u) P)) ∨
    ∃ (w : ℕ → Node × Node) (L : ℕ → List Bool), w 0 = u ∧ (∀ m ≤ n, (w m).1 ≠ (w m).2) ∧
      ∀ m < n, (L m).length ≤ 4 ∧ true ∈ L m ∧ prun rule κ (cp (w m)) (L m) = cp (w (m + 1)) := by
  induction n with
  | zero => exact fun u hu => Or.inr ⟨fun _ => u, fun _ => [], rfl, fun _ _ => hu, fun m hm => by omega⟩
  | succ n ih =>
    intro u hu
    obtain ⟨l, v, hl, ht, ⟨hv, h⟩ | h⟩ := macro_step (rule := rule) (κ := κ) hu
    · rcases ih v hv with ⟨P, hP, hf⟩ | ⟨w, L, h0, h1, h2⟩
      · refine Or.inl ⟨l ++ P, by rw [List.length_append]; omega, ?_⟩
        rw [prun_append, h]; exact hf
      · refine Or.inr ⟨fun m => Nat.casesOn m u w, fun m => Nat.casesOn m l L, rfl, ?_, ?_⟩
        · intro m hm
          cases m with
          | zero => exact hu
          | succ m => exact h1 m (by omega)
        · intro m hm
          cases m with
          | zero => exact ⟨hl, ht, h.trans (congrArg cp h0.symm)⟩
          | succ m => exact h2 m (by omega)
    · exact Or.inl ⟨l, by omega, h⟩

theorem join {n : ℕ} {w : ℕ → Node × Node} {L : ℕ → List Bool}
    (h : ∀ m < n, (L m).length ≤ 4 ∧ true ∈ L m ∧ prun rule κ (cp (w m)) (L m) = cp (w (m + 1)))
    (a d : ℕ) (hd : a + d ≤ n) : ∃ l : List Bool, l.length ≤ 4 * d ∧ (0 < d → true ∈ l) ∧
      prun rule κ (cp (w a)) l = cp (w (a + d)) := by
  induction d with
  | zero => exact ⟨[], by simp, fun h => by omega, rfl⟩
  | succ d ih =>
    obtain ⟨l, hl, -, hr⟩ := ih (by omega)
    obtain ⟨h1, h2, h3⟩ := h (a + d) (by omega)
    refine ⟨l ++ L (a + d), by rw [List.length_append]; omega,
      fun _ => List.mem_append_right _ h2, ?_⟩
    rw [prun_append, hr]; exact h3

/-- **Two particles in opposite frames can be held for ever.** After at most 110 turns there is a list of at
most 210 turns, with turns of both, that leads back to the same configuration. -/
theorem hold (hst : (rule seesNone).2 = .stay) {s : Silbot.Shape × Silbot.Shape} (hs : Dis s) (hv : Vl s) :
    ∃ P Q : List Bool, P.length ≤ 110 ∧ Q.length ≤ 210 ∧ true ∈ Q ∧ false ∈ Q ∧
      prun rule κ (prun rule κ s P) Q = prun rule κ s P := by
  have froz : ∀ P : List Bool, P.length ≤ 110 → Frozen rule κ (prun rule κ s P) →
      ∃ P Q : List Bool, P.length ≤ 110 ∧ Q.length ≤ 210 ∧ true ∈ Q ∧ false ∈ Q ∧
        prun rule κ (prun rule κ s P) Q = prun rule κ s P := fun P hP h =>
    ⟨P, [true, false], hP, by simp, by simp, by simp, frozen_run h⟩
  obtain ⟨l, hl, ⟨u, hu, h⟩ | h⟩ := settle (rule := rule) (κ := κ) hs hv
  swap
  · exact froz l (by omega) h
  rcases chain (rule := rule) (κ := κ) 26 u hu with ⟨P, hP, hf⟩ | ⟨w, L, h0, h1, h2⟩
  · refine froz (l ++ P) (by rw [List.length_append]; omega) ?_
    rw [prun_append, h]; exact hf
  have pre : ∀ m ≤ 26, ∃ P : List Bool, P.length ≤ 110 ∧ prun rule κ s P = cp (w m) := by
    intro m hm
    obtain ⟨l', hl', -, h'⟩ := join h2 0 m (by omega)
    refine ⟨l ++ l', by rw [List.length_append]; omega, ?_⟩
    rw [prun_append, h, ← h0, h', Nat.zero_add]
  by_cases hsee : ∀ m ≤ 26, Box 2 ((w m).2 - (w m).1)
  swap
  · push Not at hsee
    obtain ⟨m, hm, hb⟩ := hsee
    obtain ⟨P, hP, e⟩ := pre m hm
    exact froz P hP (e ▸ lone_cp hst hb)
  obtain ⟨a, ha, b, hb, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range 27) (t := Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2)
    (f := fun m => (w m).2 - (w m).1) (by decide) (fun m hm => by
      have := hsee m (by have := Finset.mem_range.1 hm; omega)
      simp only [Box] at this
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
      exact this)
  have lap : ∀ a b, a < b → b ≤ 26 → (w a).2 - (w a).1 = (w b).2 - (w b).1 →
      ∃ P Q : List Bool, P.length ≤ 110 ∧ Q.length ≤ 210 ∧ true ∈ Q ∧ false ∈ Q ∧
        prun rule κ (prun rule κ s P) Q = prun rule κ s P := by
    intro a b hab hb he
    obtain ⟨P, hP, eP⟩ := pre a (by omega)
    obtain ⟨l, hl, ht, e⟩ := join h2 a (b - a) (by omega)
    rw [show a + (b - a) = b by omega] at e
    have ht := ht (by omega)
    -- the second configuration is the first after a half-turn
    have hm : mi ((w b).1 + (w a).2) (cp (w a)) = cp (w b) := by
      rw [mi_cp]
      congr 1
      refine Prod.ext (add_sub_cancel_right _ _) ?_
      show (w b).1 + (w a).2 - (w a).1 = (w b).2
      rw [add_sub_assoc, he]; abel
    have hm' : mi ((w b).1 + (w a).2) (cp (w b)) = cp (w a) := by
      rw [← hm]; simp [mi, rs_rs]
    refine ⟨P, l ++ l.map not, hP, by rw [List.length_append, List.length_map]; omega,
      List.mem_append_left _ ht, List.mem_append_right _ (List.mem_map.2 ⟨true, ht, rfl⟩), ?_⟩
    rw [eP, prun_append, e, ← hm, prun_mi _ (s := cp (w a)) (h1 a (by omega)), e, hm']
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact lap a b h (by omega) he
  · exact lap b a h (by omega) he.symm

end Pair

/-! ## The third particle waits far away -/

section Lift
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6)

/-- The particles of the list look and move one after the other, in the plane. -/
def acts (c : Cf) (l : List (Fin 3)) : Cf := l.foldl (act rule K) c

/-- The motion in the plane under the schedule `τ`. -/
def runP (τ : ℕ → Fin 3) (c : Cf) : ℕ → Cf
  | 0 => c
  | n + 1 => act rule K (runP τ c n) (τ n)

/-- The motion in the region `H` under the schedule `τ`. -/
def runH (H : Node → Prop) [DecidablePred H] (τ : ℕ → Fin 3) (c : Cf) : ℕ → Cf
  | 0 => c
  | n + 1 => ract rule K H (runH H τ c n) (τ n)

variable {rule K}

theorem acts_append (c : Cf) (l m : List (Fin 3)) :
    acts rule K c (l ++ m) = acts rule K (acts rule K c l) m := List.foldl_append

theorem act_val {c : Cf} (h : ∀ x, Val (c x)) (i x : Fin 3) : Val (act rule K c i x) := by
  by_cases hx : x = i
  · subst hx; simp only [act, Function.update_self]; exact mv_val (h x) _
  · simp only [act, Function.update_of_ne hx]; exact h x

theorem act_near {c : Cf} (h : ∀ x, Val (c x)) (i x : Fin 3) :
    Box 1 ((act rule K c i x).head - (c x).head) := by
  by_cases hx : x = i
  · subst hx; simp only [act, Function.update_self]; exact mv_near (h x) _
  · simp only [act, Function.update_of_ne hx, sub_self]; simp [Box]

theorem acts_near (l : List (Fin 3)) {c : Cf} (h : ∀ x, Val (c x)) (x : Fin 3) :
    Box l.length ((acts rule K c l x).head - (c x).head) := by
  induction l generalizing c with
  | nil => simp [acts, Box]
  | cons i l ih =>
    have h1 := ih (act_val (rule := rule) (K := K) h i)
    have h2 := act_near (rule := rule) (K := K) h i x
    change Box _ ((acts rule K (act rule K c i) l x).head - _)
    simp only [Box, Prod.fst_sub, Prod.snd_sub, List.length_cons, Nat.cast_add, Nat.cast_one] at *
    omega

/-- The pair `i`, `j` has the shapes `s`, and `k` is contracted at `z`. -/
structure At (i j k : Fin 3) (c : Cf) (s : Silbot.Shape × Silbot.Shape) (z : Node) : Prop where
  one : c i = s.1
  two : c j = s.2
  three : c k = ⟨z, none⟩

theorem cases3 : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ y, y = i ∨ y = j ∨ y = k := by decide

theorem At.unique {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {c c' : Cf}
    {s : Silbot.Shape × Silbot.Shape} {z : Node} (h : At i j k c s z) (h' : At i j k c' s z) : c = c' := by
  funext y
  rcases cases3 i j k hij hik hjk y with rfl | rfl | rfl
  · rw [h.one, h'.one]
  · rw [h.two, h'.two]
  · rw [h.three, h'.three]

/-- The first particle of the pair is `i`, the second one `j`. -/
def tf (i j : Fin 3) (x : Bool) : Fin 3 := if x then i else j

/-- **As long as the third particle is far away, the pair moves as if it were alone.** -/
theorem At.step {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hK : K j = K i + 3) {c : Cf}
    {s : Silbot.Shape × Silbot.Shape} {z : Node} (h : At i j k c s z) (hd : Dis s) (hv : Vl s)
    (f1 : ¬ Box 2 (z - s.1.head)) (f2 : ¬ Box 2 (z - s.2.head)) (x : Bool) :
    At i j k (act rule K c (tf i j x)) (pa rule (K i) s x) z := by
  have hc := cases3 i j k hij hik hjk
  have zb : ∀ v : Node, Box 2 (v - v) := fun v => by simp [Box]
  have hi : Inj (emb c) := by
    intro a b S T ha hb e
    cases ha; cases hb
    rcases hc a with rfl | rfl | rfl <;> rcases hc b with rfl | rfl | rfl <;>
      first
        | rfl
        | (exfalso; simp only [h.one, h.two, h.three] at e
           first
             | exact hd e
             | exact hd e.symm
             | (apply f1; rw [e]; exact zb _)
             | (apply f2; rw [e]; exact zb _))
  have o1 : ∀ y U, y ≠ i → y ≠ j → emb c y = some U → U = ⟨z, none⟩ := by
    intro y U h1 h2 hU
    cases hU
    rcases hc y with rfl | rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact h.three
  have o2 : ∀ y U, y ≠ 0 → y ≠ 1 → pc s y = some U → False := by
    intro y U h1 h2 hU
    obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by clear h1 h2 hU; revert y; decide
    · exact h1 rfl
    · exact h2 rfl
    · cases hU
  have e1 : emb c i = some s.1 := congrArg some h.one
  have e2 : emb c j = some s.2 := congrArg some h.two
  cases x with
  | true =>
    have key : act rule K c i i = (pa rule (K i) s true).1 := by
      simp only [act, Function.update_self, h.one]
      have hd' : pdec rule K (emb c) i s.1 = pdec rule (fr (K i)) (pc s) 0 s.1 := by
        unfold pdec
        rw [pview_pair (g := pc s) (i' := 0) (j' := 1) hi (pc_inj hd) e1 e2 rfl rfl
          (fun y U h1 h2 hU => by rw [o1 y U h1 h2 hU]; exact f1)
          (fun y U h1 h2 hU => (o2 y U h1 h2 hU).elim) (Ne.symm hd)]
        rfl
      rw [hd']
      exact mv_pair (i' := 0) (j' := 1) e1 e2 rfl rfl
        (fun y U h1 h2 hU => by rw [o1 y U h1 h2 hU]; exact ⟨f1, rfl⟩)
        (fun y U h1 h2 hU => (o2 y U h1 h2 hU).elim) hv.1 _
    exact ⟨key, by show act rule K c i j = _; rw [act, Function.update_of_ne hij.symm]; exact h.two,
      by show act rule K c i k = _; rw [act, Function.update_of_ne hik.symm]; exact h.three⟩
  | false =>
    have key : act rule K c j j = (pa rule (K i) s false).2 := by
      simp only [act, Function.update_self, h.two]
      have hd' : pdec rule K (emb c) j s.2 = pdec rule (fr (K i)) (pc s) 1 s.2 := by
        unfold pdec
        rw [pview_pair (g := pc s) (i' := 1) (j' := 0) hi (pc_inj hd) e2 e1 rfl rfl
          (fun y U h1 h2 hU => by rw [o1 y U h2 h1 hU]; exact f2)
          (fun y U h1 h2 hU => (o2 y U h2 h1 hU).elim) hd, hK]
        rfl
      rw [hd']
      exact mv_pair (i' := 1) (j' := 0) e2 e1 rfl rfl
        (fun y U h1 h2 hU => by rw [o1 y U h2 h1 hU]; exact ⟨f2, rfl⟩)
        (fun y U h1 h2 hU => (o2 y U h2 h1 hU).elim) hv.2 _
    exact ⟨by show act rule K c j i = _; rw [act, Function.update_of_ne hij]; exact h.one, key,
      by show act rule K c j k = _; rw [act, Function.update_of_ne hjk.symm]; exact h.three⟩

theorem pa_near {s : Silbot.Shape × Silbot.Shape} {κ : ZMod 6} (h : Vl s) (x : Bool) :
    Box 1 ((pa rule κ s x).1.head - s.1.head) ∧ Box 1 ((pa rule κ s x).2.head - s.2.head) := by
  have z0 : ∀ v : Node, Box 1 (v - v) := fun v => by simp [Box]
  cases x with
  | true => exact ⟨mv_near h.1 _, z0 _⟩
  | false => exact ⟨z0 _, mv_near h.2 _⟩

theorem At.run {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hK : K j = K i + 3)
    (l : List Bool) {c : Cf} {s : Silbot.Shape × Silbot.Shape} {z : Node} (h : At i j k c s z) (hd : Dis s)
    (hv : Vl s) (f1 : ¬ Box (l.length + 2) (z - s.1.head)) (f2 : ¬ Box (l.length + 2) (z - s.2.head)) :
    At i j k (acts rule K c (l.map (tf i j))) (prun rule (K i) s l) z := by
  induction l generalizing c s with
  | nil => exact h
  | cons x l ih =>
    have hn := pa_near (rule := rule) (κ := K i) hv x
    refine ih (h.step hij hik hjk hK hd hv ?_ ?_ x) (pa_dis hd x) (pa_vl hv x) ?_ ?_ <;>
      (simp only [Box, Prod.fst_sub, Prod.snd_sub, List.length_cons, Nat.cast_add, Nat.cast_one] at *
       omega)

/-- A contracted particle that sees nobody stays. -/
theorem act_far (hst : (rule seesNone).2 = .stay) {c : Cf} {k : Fin 3} {z : Node} (h : c k = ⟨z, none⟩)
    (hf : ∀ y, y ≠ k → ¬ Box 2 ((c y).head - z)) : act rule K c k = c := by
  have e : pview (emb c) k ⟨K k, false⟩ = seesNone :=
    pview_none (congrArg some h) (fun y S hy hS => by cases hS; exact hf y hy) _ rfl
  unfold act
  rw [h]
  unfold pdec
  rw [e, hst]
  show Function.update c k ⟨z, none⟩ = c
  rw [← h, Function.update_eq_self]

/-- A particle that is far from the others is contracted after one turn. -/
theorem act_far' (hst : (rule seesNone).2 = .stay) {c : Cf} {k : Fin 3} (hv : ∀ x, Val (c x))
    (hf : ∀ y, y ≠ k → ¬ Box 2 ((c y).head - (c k).head)) :
    ∃ z, Box 1 (z - (c k).head) ∧ act rule K c k = Function.update c k ⟨z, none⟩ := by
  obtain ⟨p, t, h⟩ : ∃ p t, c k = ⟨p, t⟩ := ⟨_, _, rfl⟩
  cases t with
  | none =>
    refine ⟨p, by rw [h]; simp [Box], ?_⟩
    rw [act_far hst h fun y hy => by have := hf y hy; rwa [h] at this, ← h, Function.update_eq_self]
  | some w =>
    obtain ⟨d, hd⟩ := hv k w (by rw [h])
    rw [h] at hd
    change w = p + dirVec d at hd
    refine ⟨w, by rw [h, hd]; show Box 1 (p + dirVec d - p); rw [add_sub_cancel_left]; exact box_dir d, ?_⟩
    unfold act
    rw [h, mv_some, ite_eq_right]
    rintro ⟨y, hy⟩
    have hy : (c y).head = w := Option.some.inj hy
    by_cases hyk : y = k
    · subst hyk; rw [h] at hy; exact dir_ne p d (hd.symm.trans hy.symm)
    · apply hf y hyk
      rw [hy, h, hd]
      show Box 2 (p + dirVec d - p)
      rw [add_sub_cancel_left]; exact (box_dir d).mono (by norm_num)

/-! ### From lists to a fair schedule -/

/-- A list that leads back to the same configuration, repeated for ever. -/
theorem loop {c : Cf} {Q : List (Fin 3)} (hQ : acts rule K c Q = c) (h0 : Q ≠ []) :
    ∃ τ : ℕ → Fin 3, (∀ x ∈ Q, ∀ t, ∃ u ≥ t, τ u = x) ∧
      ∀ n, ∃ l : List (Fin 3), l.length ≤ Q.length ∧ runP rule K τ c n = acts rule K c l := by
  have hq : 0 < Q.length := List.length_pos_iff.2 h0
  refine ⟨fun n => Q[n % Q.length]'(Nat.mod_lt _ hq), fun x hx t => ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
    refine ⟨t * Q.length + m, by nlinarith, ?_⟩
    have e : (t * Q.length + m) % Q.length = m := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
    simp only [e]
  · have key : ∀ n, runP rule K (fun n => Q[n % Q.length]'(Nat.mod_lt _ hq)) c n =
        acts rule K c (Q.take (n % Q.length)) := by
      intro n
      induction n with
      | zero => simp [runP, acts]
      | succ n ih =>
        have hr := Nat.mod_lt n hq
        rw [runP, ih]
        have e : act rule K (acts rule K c (Q.take (n % Q.length))) (Q[n % Q.length]'hr) =
            acts rule K c (Q.take (n % Q.length + 1)) := by
          rw [List.take_succ_eq_append_getElem hr, acts_append]; rfl
        rw [e]
        by_cases hl : n % Q.length + 1 = Q.length
        · have : (n + 1) % Q.length = 0 := by
            rw [← Nat.mod_add_mod, hl, Nat.mod_self]
          rw [this, hl, List.take_length, hQ]; rfl
        · have : (n + 1) % Q.length = n % Q.length + 1 := by
            rw [← Nat.mod_add_mod]
            exact Nat.mod_eq_of_lt (by omega)
          rw [this]
    exact fun n => ⟨_, List.length_take_le' _ _, key n⟩

/-- The same after a first list. -/
theorem loop' {Q : List (Fin 3)} (h0 : Q ≠ []) (P : List (Fin 3)) : ∀ {c : Cf},
    acts rule K (acts rule K c P) Q = acts rule K c P →
    ∃ τ : ℕ → Fin 3, (∀ x ∈ Q, ∀ t, ∃ u ≥ t, τ u = x) ∧
      ∀ n, ∃ l : List (Fin 3), l.length ≤ P.length + Q.length ∧ runP rule K τ c n = acts rule K c l := by
  induction P with
  | nil =>
    intro c h
    obtain ⟨τ, h1, h2⟩ := loop h h0
    exact ⟨τ, h1, fun n => by obtain ⟨l, hl, e⟩ := h2 n; exact ⟨l, by simpa using hl, e⟩⟩
  | cons p P ih =>
    intro c h
    obtain ⟨τ, h1, h2⟩ := ih (c := act rule K c p) h
    refine ⟨fun n => Nat.casesOn n p τ, fun x hx t => ?_, fun n => ?_⟩
    · obtain ⟨u, hu, e⟩ := h1 x hx t
      exact ⟨u + 1, by omega, e⟩
    · have key : ∀ n, runP rule K (fun n => Nat.casesOn n p τ) c (n + 1) =
          runP rule K τ (act rule K c p) n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [runP, ih]; rfl
      cases n with
      | zero => exact ⟨[], by simp, rfl⟩
      | succ n =>
        obtain ⟨l, hl, e⟩ := h2 n
        exact ⟨p :: l, by simp only [List.length_cons]; omega, (key n).trans e⟩

/-- **The scheduler holds two particles in opposite frames that are far from the third one.** There is a
fair schedule under which, in the plane, nobody ever gets further than 400 from where it is. -/
theorem held (hst : (rule seesNone).2 = .stay) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hK : K j = K i + 3) {c : Cf} (hv : ∀ x, Val (c x)) (hd : (c i).head ≠ (c j).head)
    (f1 : ¬ Box 1000 ((c k).head - (c i).head)) (f2 : ¬ Box 1000 ((c k).head - (c j).head)) :
    ∃ τ : ℕ → Fin 3, (∀ x t, ∃ u ≥ t, τ u = x) ∧
      ∀ n x, Box 400 ((runP rule K τ c n x).head - (c x).head) := by
  have hc := cases3 i j k hij hik hjk
  obtain ⟨z, hz, e⟩ := act_far' (K := K) hst (k := k) hv fun y hy => by
    rcases hc y with rfl | rfl | rfl
    · intro h; apply f1; simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
    · intro h; apply f2; simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
    · exact absurd rfl hy
  have h0 : At i j k (act rule K c k) (c i, c j) z := by
    rw [e]
    exact ⟨Function.update_of_ne hik _ _, Function.update_of_ne hjk _ _, Function.update_self _ _ _⟩
  have hvl : Vl (c i, c j) := ⟨hv i, hv j⟩
  obtain ⟨P, Q, hP, hQ, q1, q2, hPQ⟩ := hold (rule := rule) (κ := K i) hst (s := (c i, c j)) hd hvl
  have hP' : (P.length : ℤ) ≤ 110 := by exact_mod_cast hP
  have hQ' : (Q.length : ℤ) ≤ 210 := by exact_mod_cast hQ
  have h1 := h0.run (rule := rule) hij hik hjk hK P hd hvl
    (by simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)
    (by simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)
  have hPQ' : prun rule (K i) (c i, c j) (P ++ Q) = prun rule (K i) (c i, c j) P := by
    rw [prun_append]; exact hPQ
  have h2 := h0.run (rule := rule) hij hik hjk hK (P ++ Q) hd hvl
    (by simp only [Box, Prod.fst_sub, Prod.snd_sub, List.length_append, Nat.cast_add] at *; omega)
    (by simp only [Box, Prod.fst_sub, Prod.snd_sub, List.length_append, Nat.cast_add] at *; omega)
  rw [hPQ'] at h2
  have h3 := h2.unique hij hik hjk h1
  rw [List.map_append, acts_append] at h3
  -- the third particle has its turn as well
  have h4 : act rule K (acts rule K (act rule K c k) (P.map (tf i j))) k =
      acts rule K (act rule K c k) (P.map (tf i j)) := by
    refine act_far hst h1.three fun y hy => ?_
    have n1 := act_near (rule := rule) (K := K) hv k y
    have n2 := acts_near (rule := rule) (K := K) (P.map (tf i j)) (act_val (rule := rule) (K := K) hv k) y
    rw [List.length_map] at n2
    rcases hc y with rfl | rfl | rfl
    · simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
    · simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
    · exact absurd rfl hy
  obtain ⟨τ, t1, t2⟩ := loop' (rule := rule) (K := K) (Q := Q.map (tf i j) ++ [k]) (by simp)
    (k :: P.map (tf i j)) (c := c) (by
      show acts rule K (acts rule K (act rule K c k) (P.map (tf i j))) _ = _
      rw [acts_append, h3]; exact h4)
  refine ⟨τ, fun x t => t1 x ?_ t, fun n x => ?_⟩
  · rcases hc x with rfl | rfl | rfl
    · exact List.mem_append_left _ (List.mem_map.2 ⟨true, q1, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨false, q2, rfl⟩)
    · exact List.mem_append_right _ (by simp)
  · obtain ⟨l, hl, e⟩ := t2 n
    rw [e]
    simp only [List.length_cons, List.length_append, List.length_map, List.length_nil] at hl
    exact (acts_near l hv x).mono (by exact_mod_cast (by omega : l.length ≤ 400))

end Lift

/-! ## Runs under another schedule than the round robin -/

section Side
variable {a b : ℤ} (hs : Side a b) {rule : View 1 → Option (Fin 1) × Silbot.Action}
  {K : Fin 3 → ZMod 6} {out : View 1 → Finset (List (ZMod 6))}

/-- As `run_region`, for every schedule in which a particle moves at once. -/
theorem run_sched {H : Node → Prop} [DecidablePred H] {A : Area} {h : Node} {N : ℤ} {c : Cf}
    {σ : ℕ → Fin 3} (hA : ∀ x, Box (N + 2) x → (A.Has x ↔ H x))
    (hN : ∀ t i, Box N (runH rule K H σ c t i).head) (hb : ∀ t i, (runH rule K H σ c t i).head ≠ h)
    (t : ℕ) : sq rule A K h (fun t => .one (σ t)) (emb c) t = emb (runH rule K H σ c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hw := wf_region (rule := rule) (K := K) (H := H) (A := A) (f := emb (runH rule K H σ c t))
      (i := σ t) rfl (fun x hx => hA x (by
        have := hN t (σ t)
        simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega))
    have hne := hb (t + 1) (σ t)
    simp only [runH, ract, Function.update_self] at hne
    rw [OneColourFixedOpp.sq, ih, ap, hw]
    funext y
    by_cases hy : y = σ t
    · subst hy
      simp only [push, emb, runH, ract, Function.update_self]
      rw [ite_eq_right hne]
    · simp only [push, emb, runH, ract, Function.update_of_ne hy]

include hs in
/-- **A motion that is bounded under some fair schedule fails** (`side_bounded_fails` is the case of the
round robin). -/
theorem sched_fails {s : Fin 3 → Node} (hst : Start s) (hh : ∀ i, Half a b (s i)) {σ : ℕ → Fin 3}
    (hσ : ∀ x t, ∃ u ≥ t, σ u = x) {N : ℤ}
    (hN : ∀ t i, Box N (runH rule K (Half a b) σ (con s) t i).head) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  have hN0 : 0 ≤ N := by have := hN 0 0; simp only [Box] at this; omega
  obtain ⟨h, hh1, hh2, hh3⟩ : ∃ h : Node, Half a b h ∧ Box (2 * (N + 3)) h ∧ ¬ Box (N + 2) h := by
    refine ⟨(-((N + 3) * (2 * a - b)), -((N + 3) * (2 * b - a))), ?_⟩
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Half, ht, Box] <;> omega
  have hne : ∀ t i, (runH rule K (Half a b) σ (con s) t i).head ≠ h := fun t i e =>
    hh3 (e ▸ (hN t i).mono (by omega))
  refine ⟨⟨sideArea a b (4 * (N + 4)), h, s⟩, admitted_side hs hst (B := 2 * (N + 4)) (by omega) (by omega)
    (fun i => (hN 0 i).mono (by omega)) hh (hh2.mono (by omega)) hh1 (fun i => hne 0 i), fun hsol => ?_⟩
  obtain ⟨t, -, hg⟩ := solved_run (K := K) hsol (fun t => .one (σ t)) fun i t =>
    let ⟨u, hu, e⟩ := hσ i t
    ⟨u, hu, e.symm⟩
  have hr := run_sched (rule := rule) (K := K) (H := Half a b) (A := sideArea a b (4 * (N + 4))) (h := h)
    (N := N) (c := con s) (σ := σ) (fun x hx => sideArea_has hs (by omega) hx) hN hne t
  have h0 := hg 0 (runH rule K (Half a b) σ (con s) t 0) (by
    show sq rule (sideArea a b (4 * (N + 4))) K h _ (emb (con s)) t 0 = _
    rw [hr]; rfl)
  have h1 := box_of_inN2 h0
  have h2 := hN t 0
  apply hh3
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega

/-- No two particles are at the same node. -/
theorem rflow_ne {H : Node → Prop} [DecidablePred H] {s : Fin 3 → Node} (hi : Function.Injective s)
    (t : ℕ) : ∀ x y, x ≠ y → (rflow rule K H (con s) t x).head ≠ (rflow rule K H (con s) t y).head := by
  induction t with
  | zero => exact fun x y h e => h (hi e)
  | succ t ih =>
    have main : ∀ y, y ≠ tn t →
        (rflow rule K H (con s) (t + 1) (tn t)).head ≠ (rflow rule K H (con s) (t + 1) y).head := by
      intro y hy
      rw [rflow_other hy, rflow_self]
      rcases OneColourFixedOpp.mv_head (emb (rflow rule K H (con s) t)) (rflow rule K H (con s) t (tn t))
        (rdec rule K H (emb (rflow rule K H (con s) t)) (tn t) (rflow rule K H (con s) t (tn t))) with h | h
      · rw [h]; exact ih _ _ hy.symm
      · exact fun e => h ⟨y, congrArg some e.symm⟩
    intro x y hxy
    by_cases hx : x = tn t
    · subst hx; exact main y hxy.symm
    · by_cases hy : y = tn t
      · subst hy; exact (main x hx).symm
      · rw [rflow_other hx, rflow_other hy]; exact ih x y hxy

include hs in
/-- The main step: far from the side, the third particle is never far from both. -/
theorem not_alone (hst : (rule seesNone).2 = .stay) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, Half a b (s i)) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hK : K j = K i + 3) {r : ℕ}
    (hdeep : ∀ x, ht a b (rflow rule K (Half a b) (con s) r x).head ≤ -1000) :
    Box 1000 ((rflow rule K (Half a b) (con s) r k).head - (rflow rule K (Half a b) (con s) r i).head) ∨
    Box 1000 ((rflow rule K (Half a b) (con s) r k).head - (rflow rule K (Half a b) (con s) r j).head) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨τ, t1, t2⟩ := held (K := K) hst hij hik hjk hK (rflow_val (con_val s) r)
    (rflow_ne h0.distinct r i j hij) hcon.1 hcon.2
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Fin 3, σ = fun t => if t < r then tn t else τ (t - r) := ⟨_, rfl⟩
  have e1 : ∀ t ≤ r, runH rule K (Half a b) σ (con s) t = rflow rule K (Half a b) (con s) t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [runH, ih (by omega), rflow, hσ]
      simp only [show t < r by omega, ↓reduceIte]
  have e2 : ∀ n, runH rule K (Half a b) σ (con s) (r + n) =
      runP rule K τ (rflow rule K (Half a b) (con s) r) n := by
    intro n
    induction n with
    | zero => exact e1 r le_rfl
    | succ n ih =>
      rw [← add_assoc, runH, ih, runP]
      have : σ (r + n) = τ n := by
        rw [hσ]; simp only [show ¬ r + n < r by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [this, ract, act, rdec_deep rfl]
      refine deep_half hs ?_
      have h1 := ht_box_sub hs (t2 n (τ n))
      have h2 := hdeep (τ n)
      omega
  obtain ⟨m, -, hm⟩ := start_box s
  obtain ⟨w, hw, hn⟩ := sched_fails (rule := rule) (K := K) (out := out) hs h0 hh (σ := σ) (fun x t => by
    obtain ⟨u, hu, e⟩ := t1 x t
    refine ⟨r + u, by omega, ?_⟩
    rw [hσ]; simp only [show ¬ r + u < r by omega, ↓reduceIte, Nat.add_sub_cancel_left]; exact e)
    (N := m + r + 400) (fun t x => by
      by_cases ht : t ≤ r
      · rw [e1 t ht]
        exact (rflow_box (con_val s) hm t x).mono (by
          have : (t : ℤ) ≤ r := by exact_mod_cast ht
          omega)
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le ht)
        rw [e2]
        have h1 := rflow_box (rule := rule) (K := K) (H := Half a b) (con_val s) hm r x
        have h2 := t2 n x
        simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)
  exact hn (hsol w hw)

include hs in
/-- Two rotations equal, the third one opposite: if the group is not together, far from the side, then the
two particles with equal rotations are together and the third one is alone. -/
theorem third_alone (hst : (rule seesNone).2 = .stay) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, Half a b (s i)) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (h1 : K 1 = K 0) (h2 : K 2 = K 0 + 3) {r : ℕ} {R : ℕ}
    (hdeep : ∀ x, ht a b (rflow rule K (Half a b) (con s) r x).head ≤ -1000)
    (hR : ¬ Together (R + 2000) (rflow rule K (Half a b) (con s) r)) :
    Box 1000 ((rflow rule K (Half a b) (con s) r 0).head - (rflow rule K (Half a b) (con s) r 1).head) ∧
    ¬ Box R ((rflow rule K (Half a b) (con s) r 2).head - (rflow rule K (Half a b) (con s) r 0).head) ∧
    ¬ Box R ((rflow rule K (Half a b) (con s) r 2).head - (rflow rule K (Half a b) (con s) r 1).head) := by
  have c1 := not_alone (out := out) hs hst h0 hh hsol (i := 0) (j := 2) (k := 1) (by decide) (by decide)
    (by decide) h2 hdeep
  have c2 := not_alone (out := out) hs hst h0 hh hsol (i := 1) (j := 2) (k := 0) (by decide) (by decide)
    (by decide) (h2.trans (by rw [h1])) hdeep
  revert c1 c2 hR
  generalize rflow rule K (Half a b) (con s) r = c
  intro hR c1 c2
  have tog : Box (R + 2000) ((c 0).head - (c 1).head) → Box (R + 2000) ((c 0).head - (c 2).head) →
      Box (R + 2000) ((c 1).head - (c 2).head) → False := by
    intro b1 b2 b3
    apply hR
    intro x y
    obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by clear * -; revert x; decide
    all_goals
      obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by clear * -; revert y; decide
      all_goals (clear hR; simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)
  clear hR
  have near : Box 1000 ((c 0).head - (c 1).head) := by
    by_contra hn
    apply tog <;> (simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)
  refine ⟨near, fun hb => ?_, fun hb => ?_⟩ <;>
    (apply tog <;> (simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega))

end Side

/-! ## One rule with three motions in the plane, for the rotations `0, 0, 3` -/

/-- The table: the displacements of the two fellows, as paths, and the direction of the expansion. -/
def table3 : List (((ZMod 6 × ZMod 6) × (ZMod 6 × ZMod 6)) × ZMod 6) :=
  [(((2, 4), (0, 2)), 0),   -- fellows at (-1,0), (0,1)
   (((0, 1), (0, 0)), 0),   -- (1,1), (2,0)
   (((1, 3), (0, 2)), 3),   -- (-1,1), (0,1)
   (((3, 5), (1, 5)), 3),   -- (0,-1), (1,0)
   (((3, 3), (3, 4)), 3),   -- (-2,0), (-1,-1)
   (((3, 5), (0, 4)), 0),   -- (0,-1), (1,-1)
   (((1, 3), (3, 5)), 5),   -- (-1,1), (0,-1)
   (((2, 2), (1, 2)), 1),   -- (-2,2), (-1,2)
   (((1, 3), (1, 5)), 5),   -- (-1,1), (1,0)
   (((2, 3), (2, 2)), 3)]   -- (-2,1), (-2,2)

/-- **The rule** (ours): one colour; a particle acts only if it sees both fellows contracted. -/
def rule3 (v : View 1) : Option (Fin 1) × Silbot.Action :=
  match table3.find? fun e => OneColourMotions.isC (v.far e.1.1.1 e.1.1.2) &&
      OneColourMotions.isC (v.far e.1.2.1 e.1.2.2) with
  | none => (none, .stay)
  | some e => (none, .expand e.2)

theorem rule3_loneStays : OneColourMotions.LoneStays rule3 := by
  intro v hv
  have h : ∀ d e, OneColourMotions.isC (v.far d e) = false := fun d e => by
    rcases hv.2 d e with h | h | h <;> rw [h] <;> rfl
  unfold rule3
  rw [List.find?_eq_none.2 fun e _ => by simp [h]]

/-- Two frames are equal, the third one is opposite. -/
def K3 : Fin 3 → ZMod 6 := ![0, 0, 3]

/-- The starts of the three motions. -/
def startR : Fin 3 → Node := ![(0, 0), (-1, 0), (0, 1)]
/-- The start of the motion to the left. -/
def startL : Fin 3 → Node := ![(0, 0), (1, 0), (0, -1)]
/-- The start of the motion in direction `5`. -/
def startD : Fin 3 → Node := ![(0, -1), (0, 0), (-1, 1)]

/-- The configurations of the list follow `c`, from the turn `t` on. -/
def follows3 : ℕ → Cf → List Cf → Bool
  | t, c, c' :: l => decide (act rule3 K3 c (tn t) = c') && follows3 (t + 1) c' l
  | _, _, [] => true

theorem flow_follows3 {c : Cf} (l : List Cf) : ∀ (t : ℕ) (e : Cf), flow rule3 K3 c t = e →
    follows3 t e l = true → flow rule3 K3 c (t + l.length) = (e :: l).getLast (by simp) := by
  induction l with
  | nil => intro t e h _; exact h
  | cons e' l ih =>
    intro t e h hf
    have hf' := Bool.and_eq_true_iff.1 hf
    rw [decide_eq_true_iff] at hf'
    have h' : flow rule3 K3 c (t + 1) = e' := by rw [flow, h]; exact hf'.1
    have := ih (t + 1) e' h' hf'.2
    rw [List.length_cons, List.getLast_cons (by simp), ← this]
    congr 1; omega

theorem drift3 {c : Cf} {D : Node} {q : ℕ} (hq : 0 < q) (h3 : tn q = tn 0)
    (h : flow rule3 K3 c q = shift D c) : Drift rule3 K3 c D :=
  ⟨0, q, hq, fun n => by rw [Nat.zero_add]; exact flow_shift h3 h n⟩

/-- One period to the right, turn by turn. -/
def listR : List Cf :=
  [![⟨(0, 0), some (1, 0)⟩, ⟨(-1, 0), none⟩, ⟨(0, 1), none⟩],
   ![⟨(0, 0), some (1, 0)⟩, ⟨(-1, 0), none⟩, ⟨(0, 1), none⟩],
   ![⟨(0, 0), some (1, 0)⟩, ⟨(-1, 0), none⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(-1, 0), none⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, 1), some (1, 1)⟩],
   ![⟨(1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, 1), some (1, 1)⟩],
   ![⟨(1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, 1), some (1, 1)⟩],
   ![⟨(1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(1, 1), none⟩]]

/-- One period to the left, turn by turn. -/
def listL : List Cf :=
  [![⟨(0, 0), some (-1, 0)⟩, ⟨(1, 0), none⟩, ⟨(0, -1), none⟩],
   ![⟨(0, 0), some (-1, 0)⟩, ⟨(1, 0), none⟩, ⟨(0, -1), none⟩],
   ![⟨(0, 0), some (-1, 0)⟩, ⟨(1, 0), none⟩, ⟨(0, -1), none⟩],
   ![⟨(-1, 0), none⟩, ⟨(1, 0), none⟩, ⟨(0, -1), none⟩],
   ![⟨(-1, 0), none⟩, ⟨(1, 0), some (0, 0)⟩, ⟨(0, -1), none⟩],
   ![⟨(-1, 0), none⟩, ⟨(1, 0), some (0, 0)⟩, ⟨(0, -1), none⟩],
   ![⟨(-1, 0), none⟩, ⟨(1, 0), some (0, 0)⟩, ⟨(0, -1), none⟩],
   ![⟨(-1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, -1), none⟩],
   ![⟨(-1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, -1), some (-1, -1)⟩],
   ![⟨(-1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, -1), some (-1, -1)⟩],
   ![⟨(-1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, -1), some (-1, -1)⟩],
   ![⟨(-1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(-1, -1), none⟩]]

/-- One period in direction `5`, turn by turn. -/
def listD : List Cf :=
  [![⟨(0, -1), none⟩, ⟨(0, 0), none⟩, ⟨(-1, 1), none⟩],
   ![⟨(0, -1), none⟩, ⟨(0, 0), some (1, -1)⟩, ⟨(-1, 1), none⟩],
   ![⟨(0, -1), none⟩, ⟨(0, 0), some (1, -1)⟩, ⟨(-1, 1), none⟩],
   ![⟨(0, -1), none⟩, ⟨(0, 0), some (1, -1)⟩, ⟨(-1, 1), none⟩],
   ![⟨(0, -1), none⟩, ⟨(1, -1), none⟩, ⟨(-1, 1), none⟩],
   ![⟨(0, -1), none⟩, ⟨(1, -1), none⟩, ⟨(-1, 1), some (-1, 0)⟩],
   ![⟨(0, -1), none⟩, ⟨(1, -1), none⟩, ⟨(-1, 1), some (-1, 0)⟩],
   ![⟨(0, -1), none⟩, ⟨(1, -1), none⟩, ⟨(-1, 1), some (-1, 0)⟩],
   ![⟨(0, -1), none⟩, ⟨(1, -1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(0, -1), some (1, -2)⟩, ⟨(1, -1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(0, -1), some (1, -2)⟩, ⟨(1, -1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(0, -1), some (1, -2)⟩, ⟨(1, -1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(1, -2), none⟩, ⟨(1, -1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(1, -2), none⟩, ⟨(1, -1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(1, -2), none⟩, ⟨(1, -1), none⟩, ⟨(-1, 0), some (0, 0)⟩],
   ![⟨(1, -2), none⟩, ⟨(1, -1), none⟩, ⟨(-1, 0), some (0, 0)⟩],
   ![⟨(1, -2), none⟩, ⟨(1, -1), none⟩, ⟨(-1, 0), some (0, 0)⟩],
   ![⟨(1, -2), none⟩, ⟨(1, -1), none⟩, ⟨(0, 0), none⟩]]

end OneColourUnequal

/-! ## The results -/

open OneColourUnequal OneColourSide OneColourProximity Fresh in
/-- **Two particles with opposite rotations are never alone, far from the side.** Hypotheses: the rule
solves every admitted instance; a particle that sees nobody and no boundary stays; the rotations of `i`
and `j` differ by `3`, that of `k` is arbitrary; the motion is the round robin in the half-plane from an
initial configuration that is not a Δ. Then at each time at which all three particles are at depth
`1000` or more, `k` is within `1000` of `i` or of `j`. The constant is not optimised. If Corollary 2 holds,
no rule satisfies the first hypothesis. -/
theorem oneColourUnequal_opposite_not_alone (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (hst : (rule seesNone).2 = .stay) (K : Fin 3 → ZMod 6) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hK : K j = K i + 3) {a b : ℤ} (hs : Side a b) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ x, Half a b (s x)) (r : ℕ)
    (hdeep : ∀ x, ht a b (rflow rule K (Half a b) (con s) r x).head ≤ -1000) :
    Box 1000 ((rflow rule K (Half a b) (con s) r k).head - (rflow rule K (Half a b) (con s) r i).head) ∨
    Box 1000 ((rflow rule K (Half a b) (con s) r k).head - (rflow rule K (Half a b) (con s) r j).head) :=
  not_alone hs hst h0 hh hsol hij hik hjk hK hdeep

open OneColourUnequal OneColourMotions OneColourSide OneColourProximity Fresh in
/-- **A solver at a straight side, for two equal rotations and one opposite rotation** (for example
`0, 0, 3`), if lone particles stay. The first two outcomes are those of `oneColourMotions_side`. The third
is narrowed, **not excluded**: at arbitrary depth the particles `0` and `1`, whose rotations are equal, are
within `1000` of each other, and particle `2` is alone, further than any given `R` from both. So no other
particle can be the one that is left alone there. The theorem is about these rotations only. -/
theorem oneColourUnequal_side (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) (h1 : K 1 = K 0) (h2 : K 2 = K 0 + 3) {a b : ℤ} (hs : Side a b)
    {s : Fin 3 → Node} (h0 : Start s) (hh : ∀ i, Half a b (s i)) :
    (∃ E, E ≠ 0 ∧ ht a b E = 0 ∧ RDrift rule K (Half a b) (con s) E) ∨
    (∃ D, ht a b D < 0 ∧ ∃ r q, 0 < q ∧ ∀ n,
      (∀ i, ht a b (rflow rule K (Half a b) (con s) (r + n) i).head ≤ -2) ∧
      rflow rule K (Half a b) (con s) (r + q + n) = shift D (rflow rule K (Half a b) (con s) (r + n))) ∨
    ∀ R T : ℕ, ∃ r ≥ T, (∀ i, ht a b (rflow rule K (Half a b) (con s) r i).head ≤ -T) ∧
      Box 1000 ((rflow rule K (Half a b) (con s) r 0).head - (rflow rule K (Half a b) (con s) r 1).head) ∧
      ¬ Box R ((rflow rule K (Half a b) (con s) r 2).head - (rflow rule K (Half a b) (con s) r 0).head) ∧
      ¬ Box R ((rflow rule K (Half a b) (con s) r 2).head - (rflow rule K (Half a b) (con s) r 1).head) := by
  have hst := hl _ seesNone_nobody
  rcases oneColourMotions_side rule out hsol hl K hs h0 hh with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr fun R T => ?_)
  choose r hr h3 hd hA using h
  have hv := con_val s
  by_cases hB : ∃ M, ∀ m, ∃ m' ∈ {m' | Together M (rflow rule K (Half a b) (con s) (r m'))}, m < m'
  swap
  · -- the group is not together at late times of the sequence
    push Not at hB
    obtain ⟨m, hm⟩ := hB (R + 2000)
    obtain ⟨n, hn⟩ : ∃ n, n = m + T + 1001 := ⟨_, rfl⟩
    have hnt : ¬ Together (R + 2000) (rflow rule K (Half a b) (con s) (r n)) := fun h => by
      have := hm n h; omega
    refine ⟨r n, by have := hr n; omega, fun i => ?_, third_alone (out := out) hs hst h0 hh hsol h1 h2
      (fun x => ?_) hnt⟩
    · have := hd n i; push_cast [hn] at this ⊢; omega
    · have := hd n x; push_cast [hn] at this ⊢; omega
  · -- one configuration comes back deeper and deeper, and separates each time
    obtain ⟨M, hB⟩ := hB
    obtain ⟨m, -, hm⟩ := pigeon (c := fun m => rflow rule K (Half a b) (con s) (r m))
      (G := fun m => (rflow rule K (Half a b) (con s) (r m) 0).head) (B := M) hB
      (fun m i => rflow_val hv _ i) (fun m hm i => hm i 0)
    obtain ⟨t, hsep⟩ := hA m (R + 2000)
    have hsep := hsep t le_rfl
    obtain ⟨n, -, hn, e⟩ := hm (T + 2 * t + 1000)
    have hnear : ∀ (u : ℕ) (x : Fin 3), Box u ((flow rule K (rflow rule K (Half a b) (con s) (r n)) u x).head -
        (rflow rule K (Half a b) (con s) (r n) x).head) := by
      intro u x
      have := rflow_near' (rule := rule) (K := K) (H := fun _ => True)
        (rflow_val (rule := rule) (K := K) (H := Half a b) hv (r n)) 0 u x
      rw [zero_add] at this
      rw [flow_eq]; exact this
    have hdep : ∀ u ≤ t, ∀ x, ht a b (flow rule K (rflow rule K (Half a b) (con s) (r n)) u x).head ≤
        -(T + 1000) := by
      intro u hu x
      have a1 := ht_box_sub hs (hnear u x)
      have a2 := hd n x
      omega
    have ef : rflow rule K (Half a b) (con s) (r n + t) =
        flow rule K (rflow rule K (Half a b) (con s) (r n)) t := by
      obtain ⟨q, hq⟩ := h3 n
      rw [hq, rflow_add, ← hq]
      exact follow (fun u hu x => deep_half hs (by have := hdep u hu.le x; omega)) t le_rfl
    refine ⟨r n + t, by have := hr n; omega, fun i => ?_, third_alone (out := out) hs hst h0 hh hsol h1 h2
      (fun x => ?_) ?_⟩
    · rw [ef]; have := hdep t le_rfl i; omega
    · rw [ef]; have := hdep t le_rfl x; omega
    · rw [ef, e, flow_shiftc, together_shift]; exact hsep

open OneColourUnequal OneColourMotions OneColourProximity in
/-- **One rule with three motions in the plane for the unequal rotations `0, 0, 3`**, from three starts that
are not a Δ: to the right, to the left, and in direction `5`. Its lone particles stay. Round robin, no
boundary, no black hole. The theorem does not say that the rule solves any instance; it says that one
rule can have motions in three directions although the rotations are not equal. -/
theorem oneColourUnequal_three_motions : LoneStays rule3 ∧
    (Start startR ∧ Drift rule3 ![0, 0, 3] (con startR) (1, 0)) ∧
    (Start startL ∧ Drift rule3 ![0, 0, 3] (con startL) (-1, 0)) ∧
    Start startD ∧ Drift rule3 ![0, 0, 3] (con startD) (1, -1) :=
  ⟨rule3_loneStays,
    ⟨start_of 0 (by decide) (by unfold lattice; decide) ⟨1, 2, by decide, by decide⟩,
      drift3 (q := 12) (by norm_num) (by decide)
        ((flow_follows3 listR 0 _ rfl (by decide +kernel)).trans (by decide +kernel))⟩,
    ⟨start_of 0 (by decide) (by unfold lattice; decide) ⟨1, 2, by decide, by decide⟩,
      drift3 (q := 12) (by norm_num) (by decide)
        ((flow_follows3 listL 0 _ rfl (by decide +kernel)).trans (by decide +kernel))⟩,
    start_of 1 (by decide) (by unfold lattice; decide) ⟨0, 2, by decide, by decide⟩,
    drift3 (q := 18) (by norm_num) (by decide)
      ((flow_follows3 listD 0 _ rfl (by decide +kernel)).trans (by decide +kernel))⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
