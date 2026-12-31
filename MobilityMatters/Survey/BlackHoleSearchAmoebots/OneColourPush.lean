module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourCompass
@[expose] public section
/-!
# One colour: an end of the straight start pushes the middle particle

Hub task #7533 (continues #7516). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start), rotations fixed for the run. Source: [DiLuna2026Proximity], arXiv
2611.12170v1; pages are PDF pages. The model is on pp. 3-4, the initial configuration and the problem are Definitions 1 and 2
(p. 4): the particles have a common chirality only (p. 3), so the adversary chooses their rotations; the scheduler is fair and
asynchronous (p. 4).

**To push** is to expand toward the node of a fellow. `OneColourCompass.act rule κ (dirVec a) (dirVec a + dirVec a)` is the
decision of an end of the straight start, of rotation `κ`, whose neighbour is in direction `a`; it pushes if this is `some a`.
`both rule μ v` is the decision of the middle particle, of rotation `μ`, when both ends of the line in direction `v` push;
`one rule μ v` the same when only the end at `dirVec v` pushes; `other rule β v` is then the decision of the other end. All
directions are read from outside.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source, (1) of the task: **every** rule whose middle particle stays and whose ends push fails on an admitted instance | - | NOT FORMALISED; open. By `oneColourPush_boundary` no argument that uses only schedules of pieces `Mac` and stays away from the boundary proves it; longer delays between a look and its move are not excluded |
| not in the source, part of (1) and (2): **both ends push, and the middle particle is stuck** | `oneColourPush_both` | PROVED: some admitted instance is not solved, for every output rule. Hypotheses: an end pushes for some rotation; for some rotation `μ` and line `v`, `both rl μ v` is `none`, `v` or `3 + v`. Nothing is assumed about the middle particle before the push |
| not in the source, part of (1) and (2): **one end pushes, and the two others are stuck** | `oneColourPush_one` | PROVED: the same conclusion. Hypotheses: an end pushes for some rotation; for some `μ`, `β`, `v`, `one rl μ v` is `none` or `v`, and `other rl β v = none` |
| not in the source, (2) of the task: **what is missing** | `oneColourPush_remains` | PROVED: `cor2_three_one` is equivalent to its restriction to the rules with `¬ Free rl`, `Left rl` and `Answers rl`. No hypothesis. The restricted statement is open |
| not in the source, (3) of the task: **a pushing rule that only the boundary can defeat** | `oneColourPush_boundary` | PROVED for the table `tab`. No hypothesis on the area, the start, the black hole or the rotations beyond `w.Admitted`; the schedule is a fair sequence of pieces `Mac` (one particle looks and moves; or two look and then both move). Conclusion: rest with a survivor and all survivors within two hops of the black hole, or a particle has a node outside the area within two hops (true at time 0 for a start near the boundary, so the content is in the starts away from it) |
| not in the source: the table is no solver | `oneColourPush_rule_fails` | PROVED, for every output rule. No hypothesis |

**No survey row is proved here.**

## The table

Eight pictures (`tab`); a particle that sees none of them, in any rotation, stays. In the straight start the middle particle stays
and both ends push, for all rotations. If only one end has pushed, the middle particle pushes on. If both have, its view has a
half-turn symmetry; here, and only here, the compass is used: the particle takes the first of the two rotations of the picture in
its own labels and goes aside. This breaks the symmetry that defeats every rule without compass from the straight start
(`oneColourTwo_straight`). After that the group is in the cycle of the bent start: eight configurations, always in the same
rotation, and in one round the group moves one node to the west of the picture (`phi`). If a particle dies, the two others finish
the moves they have begun and stay.

So (1) is not a statement about the neighbourhood of the start: for this table nothing goes wrong before a particle sees the
boundary. The same holds for every table with the same entries for views without boundary, since its runs are equal until
then (a remark, not stated in Lean). The method of #7516 (the first mover
dies, the rotations of its fellows are free) cannot settle the pushing case. With schedules of pieces, a proof has to use what the group does at the boundary;
that longer delays do not help either is only a result of the search below.

## The proof

* `wf_clear`, `dz_pl`, `push_pl`: away from the boundary, decisions and moves commute with shifts, rotations and names (`pl`).
* `lives`, `deads`: 17 configurations with three living particles, 8 after a death. `live_ok`, `dead_ok`: each result of one piece
  (`outs`), for each place of the black hole that matters (`xs`), is the same configuration or one of the list, later in the order;
  and some particle changes the configuration, whoever moves with it, or the run is over at the goal. `avs`: nodes on which
  somebody was before, so the black hole is not there. `ops_ok`, `stay_ok`: the decisions, for all rotations. All by
  `decide +kernel`, in a few seconds.
* `mL`: the number of changes that are left is bounded, since the area is bounded and `phi` grows. `run_over`: so a fair
  run ends.
* `no_both`, `no_one`: after the push nobody can move, and the black hole is five hops from the middle particle (`Ends.rest`).

## What the search says (a guide, not proved in Lean)

`ownscratch/lane3/t7533`, less than 10 CPU-minutes. Different from #7516: a table entry is filled in only when a run asks for it; the
steps that `oneColourCompass_leaves` excludes are excluded from the beginning; and the compass is used only at views with a half-turn
symmetry, so that there is one entry for each other view up to rotation. Then tables survive after a few seconds, for all 216
rotations, from both starts, with every order of looks and moves (also a look long before its move), within 7 hops. The table of
this file is one of the two smallest that were found. `v.py`, `w.py`: a second program, written from `push`, `mv` and `pcell`,
found the same configurations up to 20 hops. The theorem is for pieces; that the table also survives longer delays is only
the result of the search, within 7 hops.

Without the condition on the compass, and only for the rotations `κ`, `μ`, `κ + 3` with a lone particle that stays, a table survives too. The remaining runs ended at
their time limit of 40 seconds.

## What is left

The rules with compass that satisfy `Left` and `Answers`. If the middle particle stays, take a rule that behaves like the table away
from the boundary: the group walks to the boundary in one of six directions, which the start and the rotation of the middle
particle determine, and the entries for views with boundary decide on which line it comes back. `OneColourBoundary.lean` does this for rules that
enable one particle at a time.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourPush
open Fresh OneColourFixedOpp OneColourProximity OneColourSide
open OneColourSchedules (R R_add R_dir R_mul R_zero R_inj R_hex hex_plus hex_dir vue out0 Un Free perms)
open OneColourReached (perm_comp perm_inj perm_surj start_shape)
open OneColourBent (gt bt st3 two_starts hex_of_inN2 cn)
open OneColourClash (near_iff hex_R)
open OneColourFixed (Hex)
open OneColourCompass (Ends big big_has big_admitted ends_start lin lin_start lin_facts Shp Leaves Circles Left)

/-! ## The view away from the boundary -/

section Look
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} {K : Fin 3 → ZMod 6}

/-- The decision of particle `j` of rotation `κ` in the plane without a boundary. -/
def dz (rule : View 1 → Option (Fin 1) × Silbot.Action) (κ : ZMod 6) (t : Conf) (j : Fin 3) : Silbot.Decision :=
  match t j with
  | none => .stay
  | some S => if S.tail = none then aim S.head κ (rule (pview t j ⟨κ, false⟩)).2 else .stay

/-- The particle sees no boundary: all nodes within two hops are in the area. -/
def Clear (A : Area) (p : Node) : Prop := ∀ y, Hex 2 y → A.Has (p + y)

theorem wf_clear {f : Conf} {i : Fin 3} (h : ∀ S, f i = some S → Clear A S.head) :
    wf rule A K f i = dz rule (K i) f i := by
  unfold wf dz
  cases hS : f i with
  | none => rfl
  | some S =>
    have hc := h S hS
    dsimp only
    split_ifs with ht
    · have e : (full f).shape i = S := by simp [full, hS]
      have n1 : ∀ d : ZMod 6, A.Has (S.head + dirVec d) := fun d => hc _ (by
        have := hex_dir d; simp only [Hex] at *; omega)
      have hv : vf A K f i = pview f i ⟨K i, false⟩ := by
        unfold vf look pview
        simp only [e, View.mk.injEq]
        refine ⟨funext fun d => ?_, funext fun d => funext fun e => ?_, trivial⟩
        · unfold cell pcell
          rw [ite_eq_right (not_not.2 (n1 _))]; rfl
        · unfold cell pcell
          rw [ite_eq_right (not_not.2 (by rw [add_assoc]; exact hc _ (hex_plus (hex_dir _) (hex_dir _))))]; rfl
      rw [hv]
      cases (rule (pview f i ⟨K i, false⟩)).2 with
      | stay => rfl
      | expand d => exact ite_eq_left (n1 _)
    · rfl

end Look

/-! ## Rotations, shifts and names -/

/-- Rotate by `g` and shift by `v`. -/
def mI (g : ZMod 6) (v p : Node) : Node := v + R g p
/-- The same for a particle. -/
def mS (g : ZMod 6) (v : Node) (S : Silbot.Shape) : Silbot.Shape := ⟨mI g v S.head, S.tail.map (mI g v)⟩
/-- The same for a decision. -/
def mD (g : ZMod 6) (v : Node) : Silbot.Decision → Silbot.Decision
  | .stay => .stay
  | .toward w => .toward (mI g v w)
/-- The configuration `t`, with the names `σ`, rotated by `g` and shifted by `v`. -/
def pl (g : ZMod 6) (v : Node) (σ : Fin 3 → Fin 3) (t : Conf) : Conf := fun i => (t (σ i)).map (mS g v)

section Place
variable {g : ZMod 6} {v : Node} {σ : Fin 3 → Fin 3} {t : Conf}

theorem mI_inj {p q : Node} : mI g v p = mI g v q ↔ p = q := by unfold mI; rw [add_right_inj, R_inj]

theorem mI_dir (p : Node) (d : ZMod 6) : mI g v (p + dirVec d) = mI g v p + dirVec (g + d) := by
  unfold mI; rw [R_add, R_dir, add_assoc]

theorem mI_adj {p w : Node} {k d : ZMod 6} : mI g v w = mI g v p + dirVec (k + g + d) ↔ w = p + dirVec (k + d) := by
  rw [show k + g + d = g + (k + d) by ring, ← mI_dir, mI_inj]

theorem mS_inj {S T : Silbot.Shape} : mS g v S = mS g v T ↔ S = T := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨p, a⟩ := S
  obtain ⟨q, c⟩ := T
  have h1 : mI g v p = mI g v q := congrArg (fun S : Silbot.Shape => S.head) h
  have h2 : a.map (mI g v) = c.map (mI g v) := congrArg (fun S : Silbot.Shape => S.tail) h
  rw [mI_inj.1 h1, Option.map_injective (fun x y h => mI_inj.1 h) h2]

theorem pl_some {i : Fin 3} {S : Silbot.Shape} : pl g v σ t i = some (mS g v S) ↔ t (σ i) = some S := by
  unfold pl
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨T, h1, h2⟩ => by rw [h1, mS_inj.1 h2], fun h => ⟨S, h, rfl⟩⟩

theorem pl_inv {i : Fin 3} {S : Silbot.Shape} (h : pl g v σ t i = some S) : ∃ T, t (σ i) = some T ∧ S = mS g v T := by
  obtain ⟨T, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨T, h1, h2.symm⟩

theorem pl_pl (g' : ZMod 6) (v' : Node) (σ' : Fin 3 → Fin 3) :
    pl g v σ (pl g' v' σ' t) = pl (g + g') (mI g v v') (fun i => σ' (σ i)) t := by
  funext i
  unfold pl
  rw [Option.map_map]
  congr 1
  funext S
  have h : ∀ p, mI g v (mI g' v' p) = mI (g + g') (mI g v v') p := fun p => by
    unfold mI; rw [R_add, R_mul, add_assoc]
  show mS g v (mS g' v' S) = _
  unfold mS
  simp only [h, Option.map_map]
  congr 2
  funext p
  exact h p

theorem occ_pl (hσ : σ ∈ perms) {w : Node} : Occ (pl g v σ t) (mI g v w) ↔ Occ t w := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨S, h1, h2⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨T, h3, rfl⟩ := pl_inv h1
    exact ⟨σ j, by rw [h3]; exact congrArg some (mI_inj.1 h2)⟩
  · rintro ⟨j, hj⟩
    obtain ⟨S, h1, rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨i, rfl⟩ := perm_surj σ hσ j
    exact ⟨i, by rw [pl_some.2 h1]; rfl⟩

theorem edg_pl (hσ : σ ∈ perms) {h w : Node} : Edg (pl g v σ t) (mI g v h) (mI g v w) ↔ Edg t h w := by
  have e : ∀ i (a c : Node), pl g v σ t i = some ⟨mI g v a, some (mI g v c)⟩ ↔ t (σ i) = some ⟨a, some c⟩ :=
    fun i a c => pl_some (S := ⟨a, some c⟩)
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨σ j, by simpa only [e] using hj⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := perm_surj σ hσ j
    exact ⟨i, by simpa only [e] using hj⟩

theorem mv_pl (hσ : σ ∈ perms) (S : Silbot.Shape) (a : Silbot.Decision) :
    mv (pl g v σ t) (mS g v S) (mD g v a) = mS g v (mv t S a) := by
  obtain ⟨p, c⟩ := S
  cases c with
  | some w =>
    show (if Occ (pl g v σ t) (mI g v w) then _ else _) = mS g v (if Occ t w then _ else _)
    by_cases h : Occ t w
    · rw [ite_eq_left ((occ_pl hσ).2 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h ((occ_pl hσ).1 h'), ite_eq_right h]; rfl
  | none =>
    cases a with
    | stay => rfl
    | toward w =>
      have e : ((∃ d, mI g v w = mI g v p + dirVec d) ∧ ¬ Edg (pl g v σ t) (mI g v p) (mI g v w)) ↔
          ((∃ d, w = p + dirVec d) ∧ ¬ Edg t p w) := by
        rw [edg_pl hσ]
        refine and_congr_left fun _ => ⟨?_, ?_⟩
        · rintro ⟨d, hd⟩
          exact ⟨0 + (d - g), mI_adj.1 (by rw [hd]; congr 2; ring)⟩
        · rintro ⟨d, rfl⟩
          exact ⟨g + d, mI_dir p d⟩
      show (if (∃ d, mI g v w = mI g v p + dirVec d) ∧ ¬ Edg (pl g v σ t) (mI g v p) (mI g v w) then _ else _) =
        mS g v (if (∃ d, w = p + dirVec d) ∧ ¬ Edg t p w then _ else _)
      by_cases h : (∃ d, w = p + dirVec d) ∧ ¬ Edg t p w
      · rw [ite_eq_left (e.2 h), ite_eq_left h]; rfl
      · rw [ite_eq_right fun h' => h (e.1 h'), ite_eq_right h]

theorem push_pl (hσ : σ ∈ perms) (b : Node) (i : Fin 3) (a : Silbot.Decision) :
    push (mI g v b) (pl g v σ t) i (mD g v a) = pl g v σ (push b t (σ i) a) := by
  unfold push
  cases h : t (σ i) with
  | none =>
    have : pl g v σ t i = none := by unfold pl; rw [h]; rfl
    rw [this]
  | some S =>
    rw [pl_some.2 h]
    dsimp only
    rw [mv_pl hσ]
    funext l
    unfold pl
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, Function.update_self]
      by_cases hb : (mv t S a).head = b
      · rw [ite_eq_left hb, ite_eq_left (show (mS g v (mv t S a)).head = mI g v b from congrArg (mI g v) hb)]; rfl
      · rw [ite_eq_right hb, ite_eq_right (show ¬ (mS g v (mv t S a)).head = mI g v b from fun h' => hb (mI_inj.1 h'))]; rfl
    · rw [Function.update_of_ne hl, Function.update_of_ne fun h' => hl (perm_inj σ hσ _ _ h')]

theorem pl_heads (hσ : σ ∈ perms) (ht : OneColourFixedOpp.Inj t) : OneColourFixedOpp.Inj (pl g v σ t) := by
  intro x y S T hx hy e
  obtain ⟨S', h1, rfl⟩ := pl_inv hx
  obtain ⟨T', h2, rfl⟩ := pl_inv hy
  exact perm_inj σ hσ _ _ (ht _ _ _ _ h1 h2 (mI_inj.1 e))

theorem dirTo_pl (κ : ZMod 6) (x y : Node) : dirTo ⟨κ + g, false⟩ (mI g v x) (mI g v y) = dirTo ⟨κ, false⟩ x y := by
  unfold dirTo
  congr 1
  funext d
  exact decide_eq_decide.2 (mI_adj (k := κ) (d := d))

theorem pcell_pl (hσ : σ ∈ perms) (ht : OneColourFixedOpp.Inj t) (κ : ZMod 6) (u x : Node) :
    pcell (pl g v σ t) (mI g v u) ⟨κ + g, false⟩ (mI g v x) = pcell t u ⟨κ, false⟩ x := by
  unfold pcell
  by_cases hx : x = u
  · rw [ite_eq_left hx, ite_eq_left (by rw [hx])]
  rw [ite_eq_right hx, ite_eq_right fun h => hx (mI_inj.1 h)]
  by_cases h : ∃ j S, t j = some S ∧ S.head = x
  · obtain ⟨j, S, hj, rfl⟩ := h
    obtain ⟨i, rfl⟩ := perm_surj σ hσ j
    have hi := pl_some (g := g) (v := v) (σ := σ).2 hj
    have e1 : (full (pl g v σ t)).at (mI g v S.head) = some i := OneColourFixedOpp.at_some (pl_heads hσ ht) hi
    rw [e1, OneColourFixedOpp.at_some ht hj]
    have s1 : ((full (pl g v σ t)).shape i) = mS g v S := by simp [full, hi]
    have s2 : ((full t).shape (σ i)) = S := by simp [full, hj]
    dsimp only
    rw [s1, s2]
    obtain ⟨p, c⟩ := S
    cases c with
    | none => rfl
    | some y =>
      show Cell.expanded 0 (if mI g v y = mI g v u ∨ InN2 (mI g v u) (mI g v y) then dirTo _ (mI g v p) (mI g v y) else none) =
        Cell.expanded 0 (if y = u ∨ InN2 u y then dirTo _ p y else none)
      have e : (mI g v y = mI g v u ∨ InN2 (mI g v u) (mI g v y)) ↔ (y = u ∨ InN2 u y) := by
        rw [near_iff, near_iff]
        have : mI g v y - mI g v u = R g (y - u) := by
          unfold mI; rw [add_sub_add_left_eq_sub, OneColourSchedules.R_sub]
        rw [this, hex_R]
      rw [dirTo_pl]
      by_cases h : y = u ∨ InN2 u y
      · rw [ite_eq_left h, ite_eq_left (e.2 h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (e.1 h')]
  · push Not at h
    rw [OneColourFixedOpp.at_none h, OneColourFixedOpp.at_none fun j S hj e => ?_]
    obtain ⟨T, h1, rfl⟩ := pl_inv hj
    exact h _ T h1 (mI_inj.1 e)

theorem dz_pl {rule : View 1 → Option (Fin 1) × Silbot.Action} (hσ : σ ∈ perms) (ht : OneColourFixedOpp.Inj t)
    (κ : ZMod 6) (i : Fin 3) : dz rule (κ + g) (pl g v σ t) i = mD g v (dz rule κ t (σ i)) := by
  unfold dz
  cases h : t (σ i) with
  | none =>
    have : pl g v σ t i = none := by unfold pl; rw [h]; rfl
    rw [this]; rfl
  | some S =>
    have hi := pl_some (g := g) (v := v) (σ := σ).2 h
    rw [hi]
    dsimp only
    obtain ⟨p, c⟩ := S
    cases c with
    | some y => rfl
    | none =>
      have hv : pview (pl g v σ t) i ⟨κ + g, false⟩ = pview t (σ i) ⟨κ, false⟩ := by
        have s1 : ((full (pl g v σ t)).shape i) = mS g v ⟨p, none⟩ := by simp [full, hi]
        have s2 : ((full t).shape (σ i)) = ⟨p, none⟩ := by simp [full, h]
        have q : ∀ (k d : ZMod 6), (⟨k, false⟩ : LocalOrientation).toGlobal d = k + d := fun _ _ => rfl
        have e : ∀ (x : Node) (d : ZMod 6), mI g v x + dirVec (κ + g + d) = mI g v (x + dirVec (κ + d)) := fun x d => by
          rw [mI_dir]; congr 2; ring
        unfold pview
        simp only [s1, s2, q, View.mk.injEq]
        refine ⟨funext fun d => ?_, funext fun d => funext fun e' => ?_, rfl⟩
        · show pcell _ (mI g v p) _ (mI g v p + _) = _
          rw [e, pcell_pl hσ ht]
        · show pcell _ (mI g v p) _ (mI g v p + _ + _) = _
          rw [e, e, pcell_pl hσ ht]
      rw [hv]
      show aim (mI g v p) (κ + g) _ = mD g v (aim p κ _)
      cases (rule (pview t (σ i) ⟨κ, false⟩)).2 with
      | stay => rfl
      | expand d =>
        show Silbot.Decision.toward (mI g v p + dirVec (κ + g + d)) = .toward (mI g v (p + dirVec (κ + d)))
        rw [mI_dir]; congr 3; ring

end Place

/-! ## An end pushes: what the others must do -/

section Pushed
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {out : View 1 → Finset (List (ZMod 6))}

/-- The line in direction `v` through the origin; the end at `dirVec v` is expanded toward the middle particle, and
the other end too if `b2`. -/
def psh (b2 : Bool) (v : ZMod 6) : Conf :=
  ![some ⟨0, none⟩, some ⟨dirVec v, some 0⟩, some ⟨dirVec (3 + v), if b2 then some 0 else none⟩]

/-- **The decision of the middle particle, of rotation `μ`, if both ends push.** -/
def both (rule : View 1 → Option (Fin 1) × Silbot.Action) (μ v : ZMod 6) : Option (ZMod 6) :=
  out0 μ (rule (pview (psh true v) 0 ⟨μ, false⟩)).2

/-- **The decision of the middle particle, of rotation `μ`, if only the end at `dirVec v` pushes.** -/
def one (rule : View 1 → Option (Fin 1) × Silbot.Action) (μ v : ZMod 6) : Option (ZMod 6) :=
  out0 μ (rule (pview (psh false v) 0 ⟨μ, false⟩)).2

/-- **The decision of the other end, of rotation `μ`**, if only the end at `dirVec v` pushes. -/
def other (rule : View 1 → Option (Fin 1) × Silbot.Action) (μ v : ZMod 6) : Option (ZMod 6) :=
  out0 μ (rule (pview (psh false v) 2 ⟨μ, false⟩)).2

theorem aim_get (p : Node) (κ : ZMod 6) (a : Silbot.Action) :
    aim p κ a = match out0 κ a with | none => .stay | some d => .toward (p + dirVec d) := by
  cases a <;> rfl

theorem big_clear {p : Node} (h : Hex 12 p) : Clear big p := fun y hy =>
  big_has (by simp only [Hex, Prod.fst_add, Prod.snd_add] at *; omega)

/-- The ends of the straight start, with rotations for which they push. -/
theorem ends_push {κ a : ZMod 6} (h : OneColourCompass.act rule κ (dirVec a) (dirVec a + dirVec a) = some a) (v : ZMod 6)
    (K : Fin 3 → ZMod 6) (h1 : K 1 = κ + (3 + v - a)) :
    wf rule big K (cn fun i => some (lin v i)) 1 = .toward 0 ∧
      (K 2 = κ + (v - a) → wf rule big K (cn fun i => some (lin v i)) 2 = .toward 0) := by
  obtain ⟨inj, hx, -, r1, r2, r3, r4⟩ := lin_facts v
  have hu : OneColourBent.Dj fun i => some (lin v i) := fun i j p a c => inj (Option.some.inj (a.trans c.symm))
  have dp : ∀ i, OneColourBent.Dp big (lin v i) := fun i => OneColourCompass.big_dp (by
    have := hx i; simp only [Hex] at *; omega)
  have turn : ∀ g, OneColourCompass.act rule (κ + g) (dirVec (g + a)) (dirVec (g + a) + dirVec (g + a)) = some (g + a) := fun g => by
    rw [← R_dir, ← R_add, OneColourCompass.act_turn, h]; rfl
  constructor
  · rw [OneColourCompass.wf_act hu (i := 1) rfl (dp 1), h1]
    show OneColourCompass.tgt (dirVec v) (OneColourCompass.act rule _ (dirVec (3 + v) - dirVec v) (0 - dirVec v)) = _
    have := turn (3 + v - a)
    rw [sub_add_cancel] at this
    rw [OneColourCompass.act_sym, r1, r2, this]
    show Silbot.Decision.toward (dirVec v + dirVec (3 + v)) = _
    rw [OneColourCompass.opp_dir, add_neg_cancel]
  · intro h2
    rw [OneColourCompass.wf_act hu (i := 2) rfl (dp 2), h2]
    show OneColourCompass.tgt (dirVec (3 + v)) (OneColourCompass.act rule _ (0 - dirVec (3 + v)) (dirVec v - dirVec (3 + v))) = _
    have := turn (v - a)
    rw [sub_add_cancel] at this
    have e : ∀ v : ZMod 6, 0 - dirVec (3 + v) = dirVec v ∧ dirVec v - dirVec (3 + v) = dirVec v + dirVec v ∧
      dirVec (3 + v) + dirVec v = 0 := by decide
    rw [(e v).1, (e v).2.1, this]
    show Silbot.Decision.toward (dirVec (3 + v) + dirVec v) = _
    rw [(e v).2.2]

theorem lin_far : ∀ (v : ZMod 6) (i : Fin 3), lin v i ≠ (5, 0) := by decide

/-- The runs from the line on which the end `1` pushes (and the end `2`, if `b2`). -/
theorem ends_psh (hS : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {κ a : ZMod 6}
    (h : OneColourCompass.act rule κ (dirVec a) (dirVec a + dirVec a) = some a) (b2 : Bool) (v : ZMod 6)
    {K : Fin 3 → ZMod 6} (h1 : K 1 = κ + (3 + v - a)) (h2 : b2 = true → K 2 = κ + (v - a)) :
    Ends rule big K (5, 0) (psh b2 v) := by
  have ad := big_admitted (lin_start v) (fun i => by
    have := (lin_facts v).2.1 i; simp only [Hex] at *; omega) (b := (5, 0)) (by decide) (lin_far v)
  have es : Ends rule big K (5, 0) (cn fun i => some (lin v i)) := ends_start (hS _ ad) K
  obtain ⟨w1, w2⟩ := ends_push h v K h1
  cases b2 with
  | true =>
    have := es.cons (.two 1 2 (by decide))
    simp only [ap] at this
    rw [w1, w2 (h2 rfl)] at this
    have e : ∀ v, ∀ i, push (5, 0) (push (5, 0) (cn fun i => some (lin v i)) 1 (.toward 0)) 2 (.toward 0) i = psh true v i := by
      decide
    rwa [funext (e v)] at this
  | false =>
    have := es.cons (.one 1)
    simp only [ap] at this
    rw [w1] at this
    have e : ∀ v, ∀ i, push (5, 0) (cn fun i => some (lin v i)) 1 (.toward 0) i = psh false v i := by decide
    rwa [funext (e v)] at this

theorem psh_clear : ∀ (b2 : Bool) (v : ZMod 6) (i : Fin 3) (S : Silbot.Shape), psh b2 v i = some S → Hex 12 S.head := by
  intro b2 v i S h
  have key : ∀ (b2 : Bool) (v : ZMod 6) (i : Fin 3), ∀ S ∈ psh b2 v i, Hex 12 S.head := by decide
  exact key b2 v i S h

theorem psh_stuck : ∀ (v : ZMod 6) (b2 : Bool), (∀ i, push (5, 0) (psh b2 v) 0 .stay i = psh b2 v i) ∧
    (∀ i, push (5, 0) (psh b2 v) 0 (.toward (0 + dirVec v)) i = psh b2 v i) ∧
    (∀ i, push (5, 0) (psh true v) 0 (.toward (0 + dirVec (3 + v))) i = psh true v i) ∧
    (∀ i, push (5, 0) (psh b2 v) 1 .stay i = psh b2 v i) ∧ (∀ i, push (5, 0) (psh b2 v) 2 .stay i = psh b2 v i) := by decide

/-- **Both ends push, and the middle particle is stuck**: nobody can move any more. -/
theorem no_both (hS : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {κ a : ZMod 6}
    (h : OneColourCompass.act rule κ (dirVec a) (dirVec a + dirVec a) = some a) {μ v : ZMod 6}
    (hm : both rule μ v = none ∨ both rule μ v = some v ∨ both rule μ v = some (3 + v)) : False := by
  have es := ends_psh hS h true v (K := ![μ, κ + (3 + v - a), κ + (v - a)]) rfl fun _ => rfl
  have w : ∀ i, wf rule big _ (psh true v) i = dz rule _ (psh true v) i := fun i =>
    wf_clear (rule := rule) (A := big) (K := ![μ, κ + (3 + v - a), κ + (v - a)]) (f := psh true v)
      (i := i) fun S hS => big_clear (psh_clear _ _ _ _ hS)
  obtain ⟨s1, s2, s3, s4, s5⟩ := psh_stuck v true
  have g := es.rest fun i => by
    change push (5, 0) _ i (wf rule big _ _ i) = _
    rw [w i]
    fin_cases i
    · show push (5, 0) _ 0 (aim 0 μ (rule (pview (psh true v) 0 ⟨μ, false⟩)).2) = _
      rw [aim_get]
      unfold both at hm
      rcases hm with hm | hm | hm <;> rw [hm]
      exacts [funext s1, funext s2, funext s3]
    · exact funext s4
    · exact funext s5
  exact absurd (g 0 ⟨0, none⟩ rfl) (by decide)

/-- **One end pushes, and the other two are stuck.** -/
theorem no_one (hS : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {κ a : ZMod 6}
    (h : OneColourCompass.act rule κ (dirVec a) (dirVec a + dirVec a) = some a) {μ β v : ZMod 6}
    (hm : one rule μ v = none ∨ one rule μ v = some v) (ho : other rule β v = none) : False := by
  have es := ends_psh hS h false v (K := ![μ, κ + (3 + v - a), β]) rfl fun h => nomatch h
  have w : ∀ i, wf rule big _ (psh false v) i = dz rule _ (psh false v) i := fun i =>
    wf_clear (rule := rule) (A := big) (K := ![μ, κ + (3 + v - a), β]) (f := psh false v)
      (i := i) fun S hS => big_clear (psh_clear _ _ _ _ hS)
  obtain ⟨s1, s2, -, s4, s5⟩ := psh_stuck v false
  have g := es.rest fun i => by
    change push (5, 0) _ i (wf rule big _ _ i) = _
    rw [w i]
    fin_cases i
    · show push (5, 0) _ 0 (aim 0 μ (rule (pview (psh false v) 0 ⟨μ, false⟩)).2) = _
      rw [aim_get]
      unfold one at hm
      rcases hm with hm | hm <;> rw [hm]
      exacts [funext s1, funext s2]
    · exact funext s4
    · show push (5, 0) _ 2 (aim (dirVec (3 + v)) β (rule (pview (psh false v) 2 ⟨β, false⟩)).2) = _
      rw [aim_get]
      unfold other at ho
      rw [ho]
      exact funext s5
  exact absurd (g 0 ⟨0, none⟩ rfl) (by decide)

end Pushed

/-! ## The rule -/

/-- The nodes within two hops, by directions. -/
def spots : List (ZMod 6 × Option (ZMod 6)) :=
  [(0, none), (1, none), (2, none), (3, none), (4, none), (5, none), (0, some 0), (1, some 1), (2, some 2), (3, some 3),
    (4, some 4), (5, some 5), (0, some 1), (1, some 2), (2, some 3), (3, some 4), (4, some 5), (5, some 0)]

def spot : ZMod 6 × Option (ZMod 6) → Node
  | (d, none) => dirVec d
  | (d, some e) => dirVec d + dirVec e

/-- What the particle reads there, if the picture is rotated by `r`. -/
def read (v : View 1) (r : ZMod 6) : ZMod 6 × Option (ZMod 6) → Cell 1
  | (d, none) => v.near (r + d)
  | (d, some e) => v.far (r + d) (r + e)

/-- Empty `0`, contracted `1`, expanded in direction `d` of the picture `3 + d`, other cells `2`, `9`, `10`. -/
def dig (r : ZMod 6) : Cell 1 → ℕ
  | .empty => 0
  | .contracted _ => 1
  | .expanded _ none => 2
  | .expanded _ (some e) => 3 + (e - r).val
  | .boundary => 9
  | .self => 10

/-- An entry of the table: the two fellows, with what is read there, and the direction of the expansion. -/
structure Ent where
  p : Node × ℕ
  q : Node × ℕ
  d : ZMod 6

/-- **The table**: eight pictures. In the first one, both fellows push from opposite sides; it has a half-turn symmetry,
and only there the rule uses the compass. -/
def tab : List Ent := [
  ⟨((-1, 0), 3), ((1, 0), 6), 5⟩,
  ⟨((-1, 0), 3), ((1, 0), 1), 0⟩,
  ⟨((-1, 0), 8), ((0, -1), 1), 2⟩,
  ⟨((-2, 0), 3), ((-1, 0), 3), 5⟩,
  ⟨((-2, 0), 1), ((-1, 0), 1), 3⟩,
  ⟨((-2, 1), 3), ((-1, 1), 1), 1⟩,
  ⟨((-2, 1), 1), ((-1, 0), 3), 2⟩,
  ⟨((-2, 1), 1), ((-1, 0), 1), 3⟩]

def want (e : Ent) (x : Node) : ℕ := if x = e.p.1 then e.p.2 else if x = e.q.1 then e.q.2 else 0

def fits (v : View 1) (z : ZMod 6 × Ent) : Bool := spots.all fun s => decide (dig z.1 (read v z.1 s) = want z.2 (spot s))

/-- The pictures in all rotations, in the order of the particle's own labels. -/
def pics : List (ZMod 6 × Ent) := dirs.flatMap fun r => tab.map fun e => (r, e)

/-- **The rule**: find a picture, in some rotation, that is the view, and expand as it says; else stay. -/
def rule (v : View 1) : Option (Fin 1) × Silbot.Action :=
  match pics.find? (fits v) with
  | some z => (none, .expand (z.1 + z.2.d))
  | none => (none, .stay)

/-! ## The configurations of a run -/

/-- The next configuration: is somebody dead, its number in the list, rotation, names and shift. -/
structure Wt where
  dead : Bool
  k : ℕ
  g : ZMod 6
  s : ℕ
  v : Node

/-- The configurations with three living particles, up to a shift, a rotation and the names. The first eight are the cycle
of the walk; the others occur once, after a straight start. -/
def lives : List Conf := [
  ![some ⟨(0, 0), none⟩, some ⟨(2, -1), some (1, -1)⟩, some ⟨(3, -1), some (2, -1)⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(1, -1), none⟩, some ⟨(3, -1), some (2, -1)⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(1, -1), none⟩, some ⟨(2, -1), none⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(1, -1), none⟩, some ⟨(2, -1), some (1, -1)⟩],
  ![some ⟨(0, 0), some (0, -1)⟩, some ⟨(1, -1), none⟩, some ⟨(2, -1), some (1, -1)⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(1, 0), none⟩, some ⟨(2, 0), some (1, 0)⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(1, 0), some (0, 0)⟩, some ⟨(2, 0), some (1, 0)⟩],
  ![some ⟨(0, 0), some (-1, 1)⟩, some ⟨(1, 0), some (0, 0)⟩, some ⟨(2, 0), some (1, 0)⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(-1, 0), none⟩, some ⟨(-2, 0), none⟩],
  ![some ⟨(0, 0), some (-1, 0)⟩, some ⟨(-1, 0), none⟩, some ⟨(-2, 0), some (-1, 0)⟩],
  ![some ⟨(0, 0), some (-1, 0)⟩, some ⟨(-1, 0), some (-2, 1)⟩, some ⟨(-2, 0), some (-1, 0)⟩],
  ![some ⟨(0, 0), some (-1, 0)⟩, some ⟨(-2, 1), none⟩, some ⟨(-2, 0), some (-1, 0)⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(-1, 1), none⟩, some ⟨(-1, 0), some (0, 0)⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(-1, 1), some (-2, 1)⟩, some ⟨(-1, 0), some (0, 0)⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(-2, 1), none⟩, some ⟨(-1, 0), some (0, 0)⟩],
  ![some ⟨(0, 0), some (-1, 1)⟩, some ⟨(-2, 1), none⟩, some ⟨(-1, 0), some (0, 0)⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(-1, 0), none⟩, some ⟨(0, -1), some (1, -1)⟩]]

/-- The configurations with a dead particle; the black hole is the origin. -/
def deads : List Conf := [
  ![some ⟨(1, 0), none⟩, some ⟨(2, 0), some (1, 0)⟩, none],
  ![some ⟨(2, -1), some (1, -1)⟩, some ⟨(3, -1), some (2, -1)⟩, none],
  ![some ⟨(1, -1), none⟩, some ⟨(3, -1), some (2, -1)⟩, none],
  ![some ⟨(2, -1), some (1, -1)⟩, some ⟨(1, -1), none⟩, none],
  ![some ⟨(2, -1), some (1, -1)⟩, some ⟨(0, -1), some (1, -1)⟩, none],
  ![some ⟨(1, -1), none⟩, some ⟨(0, -1), some (1, -1)⟩, none],
  ![some ⟨(2, -1), none⟩, some ⟨(1, -1), some (2, -1)⟩, none],
  ![some ⟨(1, -1), none⟩, some ⟨(2, -1), none⟩, none]]

/-- What each particle may decide, over all rotations. -/
def ops : List (Fin 3 → List Silbot.Decision) := [
  ![[.stay], [.stay], [.stay]],
  ![[.stay], [.stay], [.stay]],
  ![[.stay], [.stay], [.toward (1, -1)]],
  ![[.toward (0, -1)], [.stay], [.stay]],
  ![[.stay], [.stay], [.stay]],
  ![[.stay], [.toward (0, 0)], [.stay]],
  ![[.toward (-1, 1)], [.stay], [.stay]],
  ![[.stay], [.stay], [.stay]],
  ![[.toward (-1, 0)], [.stay], [.toward (-1, 0)]],
  ![[.stay], [.toward (-2, 1), .toward (0, -1)], [.stay]],
  ![[.stay], [.stay], [.stay]],
  ![[.stay], [.stay], [.stay]],
  ![[.stay], [.toward (-2, 1)], [.stay]],
  ![[.stay], [.stay], [.stay]],
  ![[.toward (-1, 1)], [.stay], [.stay]],
  ![[.stay], [.stay], [.stay]],
  ![[.stay], [.stay], [.stay]]]

/-- Other nodes that are not the black hole: somebody was there. -/
def avs : List (List Node) := [
  [(1, -1)],
  [(2, -1)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(-1, 0)],
  [(1, 0)],
  [(1, 0)],
  [(-1, 1), (1, 0)],
  [(-1, 1), (1, 0)],
  [(1, -1), (2, -1)]]

/-- The next configurations. -/
def wls : List (List Wt) := [
  [⟨false, 1, 0, 0, (0, 0)⟩, ⟨false, 2, 0, 0, (0, 0)⟩],
  [⟨false, 2, 0, 0, (0, 0)⟩],
  [⟨false, 3, 0, 0, (0, 0)⟩],
  [⟨false, 4, 0, 0, (0, 0)⟩],
  [⟨false, 5, 0, 0, (0, -1)⟩, ⟨true, 0, 0, 4, (0, -1)⟩],
  [⟨false, 6, 0, 0, (0, 0)⟩],
  [⟨false, 7, 0, 0, (0, 0)⟩],
  [⟨false, 0, 0, 0, (-1, 1)⟩, ⟨false, 1, 0, 0, (-1, 1)⟩, ⟨true, 1, 0, 4, (-1, 1)⟩, ⟨true, 2, 0, 4, (-1, 1)⟩],
  [⟨false, 5, 0, 5, (-2, 0)⟩, ⟨false, 5, 3, 0, (0, 0)⟩, ⟨false, 9, 0, 0, (0, 0)⟩],
  [⟨false, 10, 0, 0, (0, 0)⟩, ⟨false, 10, 3, 5, (-2, 0)⟩],
  [⟨false, 3, 0, 4, (-2, 1)⟩, ⟨false, 11, 0, 0, (0, 0)⟩, ⟨false, 12, 0, 0, (-1, 0)⟩, ⟨true, 3, 0, 1, (-2, 1)⟩, ⟨true, 4, 0, 1, (-2, 1)⟩, ⟨true, 5, 0, 1, (-2, 1)⟩],
  [⟨false, 3, 0, 4, (-2, 1)⟩, ⟨false, 12, 0, 0, (-1, 0)⟩],
  [⟨false, 13, 0, 0, (0, 0)⟩],
  [⟨false, 14, 0, 0, (0, 0)⟩, ⟨true, 6, 0, 1, (-2, 1)⟩],
  [⟨false, 15, 0, 0, (0, 0)⟩],
  [⟨false, 2, 3, 3, (0, 0)⟩, ⟨false, 16, 0, 0, (-1, 1)⟩],
  [⟨false, 2, 3, 3, (1, -1)⟩]]

/-- The next configurations after a death. -/
def wds : List (List Wt) := [
  [],
  [⟨true, 2, 0, 0, (0, 0)⟩, ⟨true, 7, 0, 0, (0, 0)⟩],
  [⟨true, 7, 0, 0, (0, 0)⟩],
  [],
  [⟨true, 3, 0, 0, (0, 0)⟩, ⟨true, 5, 0, 0, (0, 0)⟩],
  [],
  [],
  []]

/-- How many steps are left after a death, at most. -/
def rds : List ℕ := [0, 2, 1, 0, 1, 0, 0, 0]

def non : Conf := fun _ => none
def lv (j : ℕ) : Conf := lives.getD j non
def de (k : ℕ) : Conf := deads.getD k non
def op (j : ℕ) : Fin 3 → List Silbot.Decision := ops.getD j fun _ => []
def av (j : ℕ) : List Node := avs.getD j []
def rd (k : ℕ) : ℕ := rds.getD k 0
def nm (s : ℕ) : Fin 3 → Fin 3 := perms.getD s ![0, 1, 2]

theorem nm_mem (s : ℕ) : nm s ∈ perms := by
  unfold nm
  rw [List.getD_eq_getElem?_getD]
  cases h : perms[s]? with
  | none => exact (by decide : (![0, 1, 2] : Fin 3 → Fin 3) ∈ perms)
  | some p => exact List.mem_of_getElem? h

def three : List (Fin 3) := [0, 1, 2]
theorem three_mem (i : Fin 3) : i ∈ three := by revert i; decide

def same (t u : Conf) : Bool := three.all fun i => decide (t i = u i)
theorem same_iff {t u : Conf} : same t u = true ↔ t = u := by
  unfold same
  rw [List.all_eq_true]
  exact ⟨fun h => funext fun i => of_decide_eq_true (h i (three_mem i)), fun h i _ => decide_eq_true (by rw [h])⟩

/-- The nodes of the particles. -/
def hs (t : Conf) : List Node := three.filterMap fun i => (t i).map (·.head)
/-- The targets of the expanded particles. -/
def ts (t : Conf) : List Node := three.filterMap fun i => (t i).bind (·.tail)

theorem hs_mem {t : Conf} {x : Node} : x ∈ hs t ↔ ∃ i S, t i = some S ∧ S.head = x := by
  unfold hs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, -, h⟩
    obtain ⟨S, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨i, S, h1, h2⟩
  · rintro ⟨i, S, h1, h2⟩
    exact ⟨i, three_mem i, by rw [h1]; exact congrArg some h2⟩

theorem ts_mem {t : Conf} {x : Node} {i : Fin 3} {S : Silbot.Shape} (h : t i = some S) (hx : S.tail = some x) : x ∈ ts t :=
  List.mem_filterMap.2 ⟨i, three_mem i, by rw [h]; exact hx⟩

/-- **All results of one piece**, with the particles that take part, for the possible decisions `o`. -/
def outs (x : Node) (t : Conf) (o : Fin 3 → List Silbot.Decision) : List (List (Fin 3) × Conf) :=
  (three.flatMap fun i => (o i).map fun a => ([i], push x t i a)) ++
    three.flatMap fun i => three.flatMap fun k => if i = k then [] else
      (o i).flatMap fun a => (o k).map fun c => ([i, k], push x (push x t i a) k c)

theorem outs_one {x : Node} {t : Conf} {o : Fin 3 → List Silbot.Decision} {i : Fin 3} {a : Silbot.Decision} (ha : a ∈ o i) :
    ([i], push x t i a) ∈ outs x t o :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨i, three_mem i, List.mem_map.2 ⟨a, ha, rfl⟩⟩)

theorem outs_two {x : Node} {t : Conf} {o : Fin 3 → List Silbot.Decision} {i k : Fin 3} {a c : Silbot.Decision} (h : i ≠ k)
    (ha : a ∈ o i) (hc : c ∈ o k) : ([i, k], push x (push x t i a) k c) ∈ outs x t o :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨i, three_mem i, List.mem_flatMap.2 ⟨k, three_mem k, by
    rw [ite_eq_right h]; exact List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨c, hc, rfl⟩⟩⟩⟩)

/-! ## The checks -/

/-- A node far away from all configurations of the list. -/
def far : Node := (50, 50)

/-- `t'` is the configuration of the certificate `w`, and it is later than number `j`. -/
def okW (j : ℕ) (x : Node) (t' : Conf) (w : Wt) : Bool :=
  if w.dead then decide (x ≠ far) && decide (w.k < 8) && decide (w.v = x) && same t' (pl w.g w.v (nm w.s) (de w.k))
  else decide (w.k < 17) && same t' (pl w.g w.v (nm w.s) (lv w.k)) && decide (Hex 4 w.v) &&
    (if j < 8 then decide (w.k < 8 ∧ w.g = 0 ∧ (j : ℤ) < 8 * -w.v.1 + w.k) else decide (w.k < 8 ∨ j < w.k)) &&
    (hs t').all (fun y => decide (y ≠ x) && ((hs (lv j)).contains y || (ts (lv j)).contains y)) &&
    (av w.k).all fun y => (hs t').contains (mI w.g w.v y) || (hs (lv j)).contains (mI w.g w.v y) || (av j).contains (mI w.g w.v y)

/-- The places of the black hole that matter. -/
def xs (j : ℕ) : List Node := far :: (ts (lv j)).filter fun y => !(hs (lv j) ++ av j).contains y

def okL (j : ℕ) : Bool := (xs j).all fun x =>
  ((outs x (lv j) (op j)).all fun z => same z.2 (lv j) || (wls.getD j []).any (okW j x z.2)) &&
    three.any fun i => (outs x (lv j) (op j)).all fun z => !z.1.contains i || !same z.2 (lv j)

def stays : Fin 3 → List Silbot.Decision := fun _ => [.stay]

def okD (k : ℕ) : Bool :=
  ((outs 0 (de k) stays).all fun z => same z.2 (de k) || (wds.getD k []).any fun w =>
    decide (w.k < 8 ∧ w.v = 0 ∧ rd w.k < rd k) && same z.2 (pl w.g 0 (nm w.s) (de w.k))) &&
  ((three.any fun i => (outs 0 (de k) stays).all fun z => !z.1.contains i || !same z.2 (de k)) ||
    (((outs 0 (de k) stays).all fun z => same z.2 (de k)) && !(hs (de k)).isEmpty &&
      (hs (de k)).all fun y => decide (y ≠ 0 ∧ Hex 2 y)))

theorem live_ok : ∀ j < 17, okL j = true := by decide +kernel
theorem dead_ok : ∀ k < 8, okD k = true := by decide +kernel
theorem ops_ok : ∀ j < 17, ∀ i κ, dz rule κ (lv j) i ∈ op j i := by decide +kernel
theorem stay_ok : ∀ k < 8, ∀ i κ, dz rule κ (de k) i ∈ stays i := by decide +kernel

/-- Different particles are at different nodes. -/
def injB (t : Conf) : Bool := three.all fun x => three.all fun y =>
  decide (x = y) || (t x).isNone || decide ((t x).map (·.head) ≠ (t y).map (·.head))

theorem injB_iff {t : Conf} (h : injB t = true) : OneColourFixedOpp.Inj t := fun x y S T hx hy e => by
  have := List.all_eq_true.1 (List.all_eq_true.1 h x (three_mem x)) y (three_mem y)
  rw [hx, hy] at this
  simpa [e] using this

def frm (j : ℕ) : Bool := injB (lv j) && (three.all fun i => (lv j i).isSome) && decide ((lv j 0).map (·.head) = some 0) &&
  !(hs (lv j)).contains far && !(ts (lv j)).contains far

theorem frm_ok : ∀ j < 17, frm j = true := by decide +kernel
theorem de_ok : ∀ k < 8, injB (de k) = true ∧ rd k ≤ 2 := by decide +kernel

/-! ## One piece of a run -/

section Step
variable {A : Area} {K : Fin 3 → ZMod 6} {g : ZMod 6} {v : Node} {σ : Fin 3 → Fin 3} {t : Conf}

/-- Only the places of the particle and its target matter for the black hole. -/
theorem push_free {f : Conf} {i : Fin 3} {a : Silbot.Decision} {x y : Node}
    (h : ∀ S, f i = some S → (S.head ≠ x ∧ S.tail ≠ some x) ∧ S.head ≠ y ∧ S.tail ≠ some y) : push x f i a = push y f i a := by
  unfold push
  cases hS : f i with
  | none => rfl
  | some S =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h S hS
    have key : (mv f S a).head = S.head ∨ S.tail = some (mv f S a).head := by
      obtain ⟨p, c⟩ := S
      cases c with
      | some w => unfold mv; dsimp only; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
      | none =>
        cases a with
        | stay => exact Or.inl rfl
        | toward w => unfold mv; dsimp only; split_ifs <;> exact Or.inl rfl
    have k1 : (mv f S a).head ≠ x := fun e => by
      rcases key with k | k
      · exact h1 (k.symm.trans e)
      · exact h2 (by rw [k, e])
    have k2 : (mv f S a).head ≠ y := fun e => by
      rcases key with k | k
      · exact h3 (k.symm.trans e)
      · exact h4 (by rw [k, e])
    dsimp only
    rw [ite_eq_right k1, ite_eq_right k2]

theorem push_other {f : Conf} {i k : Fin 3} (h : k ≠ i) (x : Node) (a : Silbot.Decision) : push x f i a k = f k := by
  unfold push
  cases f i with
  | none => rfl
  | some S => exact Function.update_of_ne h _ _

theorem pl_inj (hσ : σ ∈ perms) {u : Conf} (h : pl g v σ u = pl g v σ t) : u = t := by
  funext j
  obtain ⟨i, rfl⟩ := perm_surj σ hσ j
  exact Option.map_injective (fun S T h => mS_inj.1 h) (congrFun h i)

/-- **One piece is in the list**: `x` is the place of the black hole, and `x'` may stand for it if no particle is there or
goes there. -/
theorem ap_outs (hσ : σ ∈ perms) (ht : OneColourFixedOpp.Inj t) {o : Fin 3 → List Silbot.Decision}
    (ho : ∀ i κ, dz rule κ t i ∈ o i) (hc : ∀ i S, pl g v σ t i = some S → Clear A S.head) {x x' : Node}
    (hx : x' = x ∨ (x ∉ hs t ∧ x ∉ ts t) ∧ x' ∉ hs t ∧ x' ∉ ts t) (m : Mac) :
    ap rule A K (mI g v x) (pl g v σ t) m = pl g v σ t ∧ (∀ i, ¬ m.Has i) ∨
      ∃ z ∈ outs x' t o, ap rule A K (mI g v x) (pl g v σ t) m = pl g v σ z.2 ∧ ∀ i, m.Has i → σ i ∈ z.1 := by
  have w : ∀ i, wf rule A K (pl g v σ t) i = mD g v (dz rule (K i - g) t (σ i)) := fun i => by
    rw [wf_clear (hc i), ← dz_pl hσ ht, sub_add_cancel]
  have sw : ∀ (f : Conf) i a, f i = t i → push x f i a = push x' f i a := fun f i a hf => by
    rcases hx with rfl | ⟨⟨h1, h2⟩, h3, h4⟩
    · rfl
    · refine push_free fun S hS => ?_
      rw [hf] at hS
      exact ⟨⟨fun e => h1 (hs_mem.2 ⟨i, S, hS, e⟩), fun e => h2 (ts_mem hS e)⟩,
        fun e => h3 (hs_mem.2 ⟨i, S, hS, e⟩), fun e => h4 (ts_mem hS e)⟩
  cases m with
  | nop => exact Or.inl ⟨rfl, fun i h => h⟩
  | one i =>
    refine Or.inr ⟨_, outs_one (x := x') (t := t) (ho (σ i) (K i - g)), ?_, fun l hl => ?_⟩
    · simp only [ap]
      rw [w i, push_pl hσ, sw t _ _ rfl]
    · obtain rfl : l = i := hl
      exact List.mem_singleton_self _
  | two i k h =>
    have h' : σ i ≠ σ k := fun e => h (perm_inj σ hσ _ _ e)
    refine Or.inr ⟨_, outs_two (x := x') (t := t) h' (ho (σ i) (K i - g)) (ho (σ k) (K k - g)), ?_, fun l hl => ?_⟩
    · simp only [ap]
      rw [w i, w k, push_pl hσ, push_pl hσ, sw t _ _ rfl, sw _ (σ k) _ (push_other h'.symm _ _)]
    · rcases (hl : l = i ∨ l = k) with rfl | rfl <;> simp

/-- The potential. In the cycle the group moves one node to the west of the picture in eight steps. -/
def phi (j : ℕ) (g : ZMod 6) (v : Node) : ℤ := 8 * -(R (-g) v).1 + j

/-- A bound for the number of changes that are left, if the area has size `B`. -/
def mL (B : ℤ) (j : ℕ) (g : ZMod 6) (v : Node) : ℕ :=
  if j < 8 then (B - phi j g v).toNat + 3 else (2 * B).toNat + 3 + (17 - j)

/-- The configurations of a run: nobody is dead, and somebody was at the nodes `av`; or somebody is dead, near the
black hole. At most `n` changes are left. -/
def Inv (B : ℤ) (b : Node) (n : ℕ) (f : Conf) : Prop :=
  (∃ j g v σ, j < 17 ∧ σ ∈ perms ∧ f = pl g v σ (lv j) ∧ (∀ y ∈ hs (lv j) ++ av j, mI g v y ≠ b) ∧ mL B j g v ≤ n) ∨
    ∃ k g σ, k < 8 ∧ σ ∈ perms ∧ f = pl g b σ (de k) ∧ rd k ≤ n

theorem mI_back (g : ZMod 6) (v b : Node) : ∃ x, b = mI g v x := ⟨R (-g) (b - v), by
  unfold mI; rw [R_mul, add_neg_cancel, R_zero]; abel⟩

theorem mI_mI (g g' : ZMod 6) (v v' p : Node) : mI (g + g') (mI g v v') p = mI g v (mI g' v' p) := by
  unfold mI; rw [R_add, R_mul, add_assoc]

/-- The potential grows: the bound falls. -/
theorem mL_lt {M : ℤ} {j k : ℕ} {g g' : ZMod 6} {v v' : Node} (hv : Hex M v) (hv' : Hex 4 v') (hj : j < 17)
    (h : if j < 8 then k < 8 ∧ g' = 0 ∧ (j : ℤ) < 8 * -v'.1 + k else k < 8 ∨ j < k) :
    mL (8 * (M + 4) + 9) k (g + g') (mI g v v') < mL (8 * (M + 4) + 9) j g v := by
  have h1 := R_hex hv (-g)
  have h2 : Hex (M + 4) (mI g v v') := hex_plus hv (R_hex hv' g)
  have h3 := R_hex h2 (-(g + g'))
  by_cases hj8 : j < 8
  · rw [ite_eq_left hj8] at h
    obtain ⟨k8, rfl, h⟩ := h
    rw [add_zero] at h3 ⊢
    have e : (R (-g) (mI g v v')).1 = (R (-g) v).1 + v'.1 := by
      unfold mI; rw [R_add, R_mul, neg_add_cancel, R_zero]; rfl
    unfold mL phi
    rw [ite_eq_left hj8, ite_eq_left k8, e]
    simp only [Hex] at h1
    omega
  · rw [ite_eq_right hj8] at h
    unfold mL phi
    rw [ite_eq_right hj8]
    simp only [Hex] at h3
    split_ifs with k8
    · omega
    · omega

/-- **One piece**: nothing changes, or fewer changes are left. And somebody can change the configuration, whoever moves with
it, or the run is over. -/
theorem step {M : ℤ} (hM : ∀ p, A.Has p → Hex M p) {b : Node} {n : ℕ} {f : Conf} (hc : ∀ i S, f i = some S → Clear A S.head)
    (h : Inv (8 * (M + 4) + 9) b n f) :
    (∀ m, ap rule A K b f m = f ∨ ∃ n' < n, Inv (8 * (M + 4) + 9) b n' (ap rule A K b f m)) ∧
      ((∃ i, ∀ m, Mac.Has m i → ap rule A K b f m ≠ f) ∨
        (∀ m, ap rule A K b f m = f) ∧ (∃ i, f i ≠ none) ∧ ∀ i S, f i = some S → InN2 S.head b) := by
  rcases h with ⟨j, g, v, σ, hj, hσ, rfl, hb, hn⟩ | ⟨k, g, σ, hk, hσ, rfl, hn⟩
  · obtain ⟨x0, rfl⟩ := mI_back g v b
    have hb' : ∀ y ∈ hs (lv j) ++ av j, y ≠ x0 := fun y hy e => hb y hy (by rw [e])
    have hf := frm_ok j hj
    simp only [frm, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨f1, -⟩, f3⟩, f4⟩, f5⟩ := hf
    obtain ⟨S0, e0, e0'⟩ := Option.map_eq_some_iff.1 f3
    have hv : Hex M v := by
      obtain ⟨i, hi⟩ := perm_surj σ hσ 0
      have := hc i (mS g v S0) (pl_some.2 (by rw [hi]; exact e0)) 0 (by decide)
      have e : (mS g v S0).head = v := by
        show mI g v S0.head = v
        rw [e0']; unfold mI; rw [OneColourSchedules.R_nil, add_zero]
      rw [e, add_zero] at this
      exact hM _ this
    -- the place that stands for the black hole
    obtain ⟨x, hx, hx1, hx2⟩ : ∃ x ∈ xs j, (x = x0 ∨ (x0 ∉ hs (lv j) ∧ x0 ∉ ts (lv j)) ∧ x ∉ hs (lv j) ∧ x ∉ ts (lv j)) ∧
        (x ≠ far → x = x0) := by
      have h1 : x0 ∉ hs (lv j) := fun h => hb' x0 (List.mem_append_left _ h) rfl
      by_cases h2 : x0 ∈ ts (lv j)
      · refine ⟨x0, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h2, ?_⟩), Or.inl rfl, fun _ => rfl⟩
        simpa using fun h => hb' x0 h rfl
      · exact ⟨far, List.mem_cons_self, Or.inr ⟨⟨h1, h2⟩, f4, f5⟩, fun h => absurd rfl h⟩
    have ok := List.all_eq_true.1 (live_ok j hj) x hx
    rw [Bool.and_eq_true] at ok
    obtain ⟨ok1, ok2⟩ := ok
    have key := ap_outs (A := A) (K := K) hσ (injB_iff f1) (o := op j) (ops_ok j hj) hc hx1
    refine ⟨fun m => ?_, Or.inl ?_⟩
    · rcases key m with ⟨h, -⟩ | ⟨z, hz, h, -⟩
      · exact Or.inl h
      rw [h]
      have oz := List.all_eq_true.1 ok1 z hz
      rw [Bool.or_eq_true] at oz
      rcases oz with oz | oz
      · exact Or.inl (by rw [same_iff.1 oz])
      refine Or.inr ?_
      obtain ⟨w, -, hw⟩ := List.any_eq_true.1 oz
      unfold okW at hw
      split_ifs at hw with hd h8
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hw
        rw [same_iff.1 w4, w3, hx2 w1, pl_pl]
        refine ⟨rd w.k, ?_, Or.inr ⟨w.k, _, _, w2, perm_comp _ hσ _ (nm_mem _), rfl, le_rfl⟩⟩
        have := (de_ok w.k w2).2
        have : 3 ≤ mL (8 * (M + 4) + 9) j g v := by unfold mL; split_ifs <;> omega
        omega
      all_goals
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩ := hw
        have w2 := same_iff.1 w2
        have lt := mL_lt (g := g) (g' := w.g) (k := w.k) hv w3 hj (by simpa only [h8, ite_true, ite_false] using w4)
        refine ⟨_, lt.trans_le hn, Or.inl ⟨w.k, g + w.g, mI g v w.v, _, w1, perm_comp _ hσ _ (nm_mem w.s), ?_, ?_, le_rfl⟩⟩
        · rw [w2, pl_pl]
        have new : ∀ y ∈ hs z.2, y ≠ x0 := fun y hy => by
          have := List.all_eq_true.1 w5 y hy
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
          obtain ⟨a1, a2⟩ := this
          rcases hx1 with rfl | ⟨⟨c1, c2⟩, -, -⟩
          · exact a1
          · rintro rfl
            exact a2.elim c1 c2
        intro y hy
        rw [mI_mI]
        refine fun e => ?_
        have e := mI_inj.1 e
        rcases List.mem_append.1 hy with hy | hy
        · refine new _ ?_ e
          obtain ⟨i, S, hS, rfl⟩ := hs_mem.1 hy
          obtain ⟨l, hl⟩ := perm_surj _ (nm_mem w.s) i
          exact hs_mem.2 ⟨l, mS w.g w.v S, by rw [w2]; exact pl_some.2 (by rw [hl]; exact hS), rfl⟩
        · have := List.all_eq_true.1 w6 y hy
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
          rcases this with (a | a) | a
          · exact new _ a e
          · exact hb' _ (List.mem_append_left _ a) e
          · exact hb' _ (List.mem_append_right _ a) e
    · obtain ⟨i0, -, hi⟩ := List.any_eq_true.1 ok2
      obtain ⟨i, rfl⟩ := perm_surj σ hσ i0
      refine ⟨i, fun m hm => ?_⟩
      rcases key m with ⟨-, h⟩ | ⟨z, hz, h, h'⟩
      · exact absurd hm (h i)
      rw [h]
      intro e
      have := List.all_eq_true.1 hi z hz
      rw [same_iff.2 (pl_inj hσ e)] at this
      simp [h' i hm] at this
  · have ok := dead_ok k hk
    unfold okD at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨ok1, ok2⟩ := ok
    have e0 : mI g b 0 = b := by unfold mI; rw [OneColourSchedules.R_nil, add_zero]
    have key := ap_outs (A := A) (K := K) hσ (injB_iff (de_ok k hk).1) (o := stays) (stay_ok k hk) hc (x := 0) (x' := 0) (Or.inl rfl)
    rw [e0] at key
    refine ⟨fun m => ?_, ?_⟩
    · rcases key m with ⟨h, -⟩ | ⟨z, hz, h, -⟩
      · exact Or.inl h
      rw [h]
      have oz := List.all_eq_true.1 ok1 z hz
      rw [Bool.or_eq_true] at oz
      rcases oz with oz | oz
      · exact Or.inl (by rw [same_iff.1 oz])
      obtain ⟨w, -, hw⟩ := List.any_eq_true.1 oz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨w1, -, w3⟩, w4⟩ := hw
      refine Or.inr ⟨rd w.k, by omega, Or.inr ⟨w.k, g + w.g, _, w1, perm_comp _ hσ _ (nm_mem w.s), ?_, le_rfl⟩⟩
      rw [same_iff.1 w4, pl_pl, e0]
    · rw [Bool.or_eq_true] at ok2
      rcases ok2 with ok2 | ok2
      · obtain ⟨i0, -, hi⟩ := List.any_eq_true.1 ok2
        obtain ⟨i, rfl⟩ := perm_surj σ hσ i0
        refine Or.inl ⟨i, fun m hm => ?_⟩
        rcases key m with ⟨-, h⟩ | ⟨z, hz, h, h'⟩
        · exact absurd hm (h i)
        rw [h]
        intro e
        have := List.all_eq_true.1 hi z hz
        rw [same_iff.2 (pl_inj hσ e)] at this
        simp [h' i hm] at this
      · simp only [Bool.and_eq_true] at ok2
        obtain ⟨⟨a1, a2⟩, a3⟩ := ok2
        refine Or.inr ⟨fun m => ?_, ?_, fun i S hS => ?_⟩
        · rcases key m with ⟨h, -⟩ | ⟨z, hz, h, -⟩
          · exact h
          · rw [h, same_iff.1 (List.all_eq_true.1 a1 z hz)]
        · obtain ⟨y, hy⟩ : ∃ y, y ∈ hs (de k) := by
            cases h : hs (de k) with
            | nil => rw [h] at a2; cases a2
            | cons y l => exact ⟨y, List.mem_cons_self⟩
          obtain ⟨j, S, hS, -⟩ := hs_mem.1 hy
          obtain ⟨i, rfl⟩ := perm_surj σ hσ j
          exact ⟨i, by rw [pl_some.2 hS]; exact fun h => nomatch h⟩
        · obtain ⟨T, hT, rfl⟩ := pl_inv hS
          have := of_decide_eq_true (List.all_eq_true.1 a3 _ (hs_mem.2 ⟨_, T, hT, rfl⟩))
          refine (near_iff.2 ?_).resolve_left fun e => this.1 ?_
          · show Hex 2 (b - (b + R g T.head))
            have h := R_hex this.2 g
            simp only [Hex, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *; omega
          · have e : mI g b 0 = mI g b T.head := e0.trans e
            exact (mI_inj.1 e).symm

/-- **A run of the rule is over some time, near the black hole**, if nobody ever sees the boundary. -/
theorem run_over {M : ℤ} (hM : ∀ p, A.Has p → Hex M p) {b : Node} {f0 : Conf} {ms : ℕ → Mac}
    (hf : ∀ i t, ∃ u ≥ t, (ms u).Has i) (hc : ∀ t i S, sq rule A K b ms f0 t i = some S → Clear A S.head) :
    ∀ n T, Inv (8 * (M + 4) + 9) b n (sq rule A K b ms f0 T) → ∃ t, (∃ i, sq rule A K b ms f0 t i ≠ none) ∧
      (∀ u ≥ t, sq rule A K b ms f0 u = sq rule A K b ms f0 t) ∧ ∀ i S, sq rule A K b ms f0 t i = some S → InN2 S.head b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT
    obtain ⟨h1, h2⟩ := step (K := K) hM (hc T) hT
    rcases h2 with ⟨i, hi⟩ | ⟨h3, h4, h5⟩
    · have go : ∀ d, sq rule A K b ms f0 (T + d) = sq rule A K b ms f0 T ∨
          ∃ u, ∃ n' < n, Inv (8 * (M + 4) + 9) b n' (sq rule A K b ms f0 u) := by
        intro d
        induction d with
        | zero => exact Or.inl rfl
        | succ d id =>
          rcases id with id | id
          · have e : sq rule A K b ms f0 (T + (d + 1)) = ap rule A K b (sq rule A K b ms f0 T) (ms (T + d)) := by
              rw [← id]; rfl
            rcases h1 (ms (T + d)) with h | ⟨n', hn', h⟩
            · exact Or.inl (e.trans h)
            · exact Or.inr ⟨T + (d + 1), n', hn', by rw [e]; exact h⟩
          · exact Or.inr id
      obtain ⟨u, hu, hm⟩ := hf i T
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
      have fin : (∃ u, ∃ n' < n, Inv (8 * (M + 4) + 9) b n' (sq rule A K b ms f0 u)) := by
        rcases go d with h | h
        · rcases go (d + 1) with h' | h'
          · refine absurd ?_ (hi _ hm)
            have e : sq rule A K b ms f0 (T + (d + 1)) = ap rule A K b (sq rule A K b ms f0 (T + d)) (ms (T + d)) := rfl
            rw [h] at e
            exact e.symm.trans h'
          · exact h'
        · exact h
      obtain ⟨u, n', hn', h⟩ := fin
      exact ih n' hn' u h
    · refine ⟨T, h4, fun u hu => ?_, h5⟩
      induction u, hu using Nat.le_induction with
      | base => rfl
      | succ u _ iu => exact (show ap rule A K b (sq rule A K b ms f0 u) (ms u) = _ by rw [iu]; exact h3 _)

end Step

/-- The starts are in the list. -/
theorem starts_ok : (∀ i, (some ⟨gt bt i, none⟩ : Option Silbot.Shape) = pl 0 (-1, 1) (nm 5) (lv 2) i) ∧
    (∀ i, (some ⟨gt st3 i, none⟩ : Option Silbot.Shape) = pl 0 (1, 0) (nm 0) (lv 8) i) ∧ av 2 = [] ∧ av 8 = [] := by decide +kernel

theorem start_inv {w : World} (hw : w.Admitted) (B : ℤ) : ∃ n, Inv B w.hole n (strt w) := by
  obtain ⟨v, d1, d2, p, hp, a1, a2, a3, hs'⟩ := start_shape ⟨hw.distinct, hw.connected, hw.not_delta⟩
  obtain ⟨s1, s2, v1, v2⟩ := starts_ok
  have main : ∀ (c : OneColourBent.Tp) (g : ZMod 6) (q : Fin 3 → Fin 3), q ∈ perms →
      (∀ j, (![dirVec d1, 0, dirVec d2] : Fin 3 → Node) j = R g (gt c (q j))) → ∀ (v' : Node) (s j : ℕ), j < 17 → av j = [] →
      (∀ i, (some ⟨gt c i, none⟩ : Option Silbot.Shape) = pl 0 v' (nm s) (lv j) i) → ∃ n, Inv B w.hole n (strt w) := by
    intro c g q hq hc v' s j hj ha hi
    have e : strt w = pl (g + 0) (mI g v v') (fun i => nm s (q (p i))) (lv j) := by
      rw [← pl_pl (σ := fun i => q (p i)) 0 v' (nm s)]
      funext i
      show some (⟨w.start i, none⟩ : Silbot.Shape) = (pl 0 v' (nm s) (lv j) (q (p i))).map (mS g v)
      rw [← hi, hs' i, hc]; rfl
    refine ⟨_, Or.inl ⟨j, _, _, _, hj, perm_comp _ (perm_comp _ hp _ hq) _ (nm_mem s), e, fun y hy => ?_, le_rfl⟩⟩
    rw [ha, List.append_nil] at hy
    obtain ⟨i, S, hS, rfl⟩ := hs_mem.1 hy
    obtain ⟨l, hl⟩ := perm_surj _ (perm_comp _ (perm_comp _ hp _ hq) _ (nm_mem s)) i
    have := (congrFun e l).trans ((pl_some (S := S)).2 (show lv j (nm s (q (p l))) = some S by rw [hl]; exact hS))
    have : w.start l = mI (g + 0) (mI g v v') S.head := OneColourCompass.hd_eq this
    rw [← this]
    exact hw.start_safe l
  obtain ⟨g, q, hq, h | h⟩ := two_starts d1 d2 a1 a2 a3
  · exact main bt g q hq h _ _ 2 (by decide) v1 s1
  · exact main st3 g q hq h _ _ 8 (by decide) v2 s2

theorem area_box (A : Area) : ∃ M, ∀ p, A.Has p → Hex M p := by
  refine ⟨2 * (|A.x0| + |A.x1| + |A.y0| + |A.y1|), fun p hp => ?_⟩
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := hp
  have := neg_abs_le A.x0; have := le_abs_self A.x1; have := neg_abs_le A.y0; have := le_abs_self A.y1
  have := abs_nonneg A.x0; have := abs_nonneg A.x1; have := abs_nonneg A.y0; have := abs_nonneg A.y1
  simp only [Hex]; omega

/-! ## Facts about the rule -/

theorem rule_push : ∀ κ a, OneColourCompass.act rule κ (dirVec a) (dirVec a + dirVec a) = some a := by decide +kernel
theorem rule_mid : ∀ κ v, OneColourCompass.act rule κ (dirVec v) (dirVec (3 + v)) = none := by decide +kernel
theorem rule_bent : ∀ κ a c, Shp a c → ∀ d ∈ OneColourCompass.act rule κ (dirVec a) (dirVec a + dirVec c), ¬ Leaves a c d := by
  decide +kernel
theorem rule_both : ∀ μ v, both rule μ v = some (v + 1) ∨ both rule μ v = some (v - 1) ∨ both rule μ v = some (v + 2) ∨
    both rule μ v = some (v - 2) := by decide +kernel
theorem rule_one : ∀ μ v, one rule μ v = some (3 + v) := by decide +kernel
theorem rule_compass : rdec rule (fun _ => 0) Un (psh true 0) 0 ⟨0, none⟩ ≠ rdec rule (fun _ => 3) Un (psh true 0) 0 ⟨0, none⟩ := by
  decide +kernel

theorem rule_left : Left rule := by
  refine ⟨fun κ a c d h hd => rule_bent κ a c h d hd, fun μ κ V h => ?_⟩
  obtain ⟨⟨v, hv⟩, -, h2⟩ := h
  have h3 := (h2 v hv _ (rule_push κ (3 + v))).1
  have key : ∀ v : ZMod 6, ¬ (3 + v = 3 + v + 1 ∨ 3 + v = 3 + v - 1) := by decide
  exact key v h3

/-! ## The rule stops at the boundary -/

/-- A run on the hexagon with five nodes on each side, all rotations `0`, one particle after the other. -/
def halts : List Conf := [
  ![some ⟨(0, 0), none⟩, some ⟨(1, 0), none⟩, some ⟨(-1, 0), none⟩],
  ![some ⟨(0, 0), none⟩, some ⟨(1, 0), some (0, 0)⟩, some ⟨(-1, 0), none⟩],
  ![some ⟨(0, 0), some (-1, 0)⟩, some ⟨(1, 0), some (0, 0)⟩, some ⟨(-1, 0), none⟩],
  ![some ⟨(0, 0), some (-1, 0)⟩, some ⟨(1, 0), some (0, 0)⟩, some ⟨(-1, 0), some (-2, 1)⟩],
  ![some ⟨(0, 0), some (-1, 0)⟩, some ⟨(1, 0), some (0, 0)⟩, some ⟨(-2, 1), none⟩],
  ![some ⟨(-1, 0), none⟩, some ⟨(1, 0), some (0, 0)⟩, some ⟨(-2, 1), none⟩],
  ![some ⟨(-1, 0), none⟩, some ⟨(0, 0), none⟩, some ⟨(-2, 1), none⟩],
  ![some ⟨(-1, 0), none⟩, some ⟨(0, 0), some (-1, 0)⟩, some ⟨(-2, 1), none⟩],
  ![some ⟨(-1, 0), none⟩, some ⟨(0, 0), some (-1, 0)⟩, some ⟨(-2, 1), some (-2, 0)⟩],
  ![some ⟨(-1, 0), none⟩, some ⟨(0, 0), some (-1, 0)⟩, some ⟨(-2, 0), none⟩],
  ![some ⟨(-1, 0), some (-2, 0)⟩, some ⟨(0, 0), some (-1, 0)⟩, some ⟨(-2, 0), none⟩],
  ![some ⟨(-1, 0), some (-2, 0)⟩, some ⟨(0, 0), some (-1, 0)⟩, some ⟨(-2, 0), some (-3, 1)⟩],
  ![some ⟨(-1, 0), some (-2, 0)⟩, some ⟨(0, 0), some (-1, 0)⟩, some ⟨(-3, 1), none⟩],
  ![some ⟨(-2, 0), none⟩, some ⟨(0, 0), some (-1, 0)⟩, some ⟨(-3, 1), none⟩],
  ![some ⟨(-2, 0), none⟩, some ⟨(-1, 0), none⟩, some ⟨(-3, 1), none⟩],
  ![some ⟨(-2, 0), none⟩, some ⟨(-1, 0), some (-2, 0)⟩, some ⟨(-3, 1), none⟩]]

def turns : List (Fin 3) := [1, 0, 2, 2, 0, 1, 1, 2, 2, 0, 2, 2, 0, 1, 1]

def halt (n : ℕ) : Conf := halts.getD n non

theorem halt_ok : (∀ n < 15, ∀ i, ap rule (hexa 0 0 2) (fun _ => 0) (-4, 4) (halt n) (.one (turns.getD n 0)) i = halt (n + 1) i) ∧
    (∀ i j, ap rule (hexa 0 0 2) (fun _ => 0) (-4, 4) (halt 15) (.one i) j = halt 15 j) ∧
    (∀ i, (some ⟨lin 0 i, none⟩ : Option Silbot.Shape) = halt 0 i) ∧ (∀ i, (hexa 0 0 2).Has (lin 0 i) ∧ lin 0 i ≠ (-4, 4)) ∧
    halt 15 0 = some ⟨(-2, 0), none⟩ := by decide +kernel

end OneColourPush

/-! ## The theorems -/

open OneColourPush OneColourCompass OneColourSchedules OneColourBent OneColourProximity OneColourFixedOpp OneColourSide Fresh

/-- **Both ends push, and the middle particle is stuck.** Any rule, with or without compass. If an end of the straight
start pushes for some rotation, and the middle particle, pushed from both sides, stays or expands toward an end for some
rotation, then the rule fails on some admitted instance. -/
theorem oneColourPush_both (rl : View 1 → Option (Fin 1) × Silbot.Action) (o : View 1 → Finset (List (ZMod 6)))
    {κ a μ v : ZMod 6} (h : OneColourCompass.act rl κ (dirVec a) (dirVec a + dirVec a) = some a)
    (hm : both rl μ v = none ∨ both rl μ v = some v ∨ both rl μ v = some (3 + v)) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rl o) w := by
  by_contra hn
  push Not at hn
  exact no_both hn h hm

/-- **One end pushes, and the two others are stuck.** The middle particle, pushed from one side, stays or expands toward
the pushing end for some rotation, and the other end then stays for some rotation: the rule fails. -/
theorem oneColourPush_one (rl : View 1 → Option (Fin 1) × Silbot.Action) (o : View 1 → Finset (List (ZMod 6)))
    {κ a μ β v : ZMod 6} (h : OneColourCompass.act rl κ (dirVec a) (dirVec a + dirVec a) = some a)
    (hm : one rl μ v = none ∨ one rl μ v = some v) (ho : other rl β v = none) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rl o) w := by
  by_contra hn
  push Not at hn
  exact no_one hn h hm ho

/-- **A push is answered**: if an end pushes for some rotation, then for all rotations the middle particle goes aside when
both ends push, and when one end pushes, it goes on or aside, or the other end moves. -/
def OneColourPush.Answers (rl : View 1 → Option (Fin 1) × Silbot.Action) : Prop :=
  (∃ κ a, OneColourCompass.act rl κ (dirVec a) (dirVec a + dirVec a) = some a) →
    (∀ μ v, both rl μ v ≠ none ∧ both rl μ v ≠ some v ∧ both rl μ v ≠ some (3 + v)) ∧
      ∀ μ β v, one rl μ v ≠ none ∧ one rl μ v ≠ some v ∨ other rl β v ≠ none

/-- **What is missing for Corollary 2**: the statement for the rules that use the compass, are left by #7516, and answer
each push. -/
theorem oneColourPush_remains : cor2_three_one ↔ ∀ (rl : View 1 → Option (Fin 1) × Silbot.Action)
    (o : View 1 → Finset (List (ZMod 6))), ¬ Free rl → Left rl → Answers rl →
      ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rl o) w := by
  rw [oneColourCompass_remains]
  refine ⟨fun h rl o hf hl _ => h rl o hf hl, fun h rl o hf hl => ?_⟩
  by_cases hA : Answers rl
  · exact h rl o hf hl hA
  unfold Answers at hA
  rw [Classical.not_imp, not_and_or] at hA
  obtain ⟨⟨κ, a, hp⟩, hA | hA⟩ := hA
  · push Not at hA
    obtain ⟨μ, v, hA⟩ := hA
    refine oneColourPush_both rl o hp (μ := μ) (v := v) ?_
    by_cases h1 : both rl μ v = none
    · exact Or.inl h1
    by_cases h2 : both rl μ v = some v
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hA h1 h2))
  · push Not at hA
    obtain ⟨μ, β, v, h1, h2⟩ := hA
    refine oneColourPush_one rl o hp (μ := μ) (β := β) (v := v) ?_ h2
    by_cases h3 : one rl μ v = none
    · exact Or.inl h3
    · exact Or.inr (h1 h3)

/-- **A pushing rule that only the boundary can defeat.** `OneColourPush.rule` (eight pictures) uses the compass, is left by
#7516 and answers each push. In the straight start its middle particle stays and its ends push, for all rotations. On every
admitted instance, for all rotations and every fair schedule of pieces, the run comes to rest with a survivor and all
survivors within two hops of the black hole, or some particle sees the boundary. -/
theorem oneColourPush_boundary : ¬ Free OneColourPush.rule ∧ Left OneColourPush.rule ∧ Answers OneColourPush.rule ∧
    (∀ κ v, OneColourCompass.act OneColourPush.rule κ (dirVec v) (dirVec (3 + v)) = none) ∧
    (∀ κ a, OneColourCompass.act OneColourPush.rule κ (dirVec a) (dirVec a + dirVec a) = some a) ∧
    ∀ w : World, w.Admitted → ∀ (K : Fin 3 → ZMod 6) (ms : ℕ → Mac), (∀ i t, ∃ u ≥ t, (ms u).Has i) →
      (∃ t, (∃ i, sq OneColourPush.rule w.area K w.hole ms (strt w) t i ≠ none) ∧
        (∀ u ≥ t, sq OneColourPush.rule w.area K w.hole ms (strt w) u = sq OneColourPush.rule w.area K w.hole ms (strt w) t) ∧
        ∀ i S, sq OneColourPush.rule w.area K w.hole ms (strt w) t i = some S → InN2 S.head w.hole) ∨
      ∃ t i S, sq OneColourPush.rule w.area K w.hole ms (strt w) t i = some S ∧
        ∃ y, OneColourFixed.Hex 2 y ∧ ¬ w.area.Has (S.head + y) := by
  refine ⟨fun h => rule_compass (h Un _ _ _ _ _), rule_left, fun _ => ⟨fun μ v => ?_, fun μ β v => Or.inl ?_⟩, rule_mid,
    rule_push, fun w hw K ms hf => ?_⟩
  · have key : ∀ v : ZMod 6, (v + 1 ≠ v ∧ v + 1 ≠ 3 + v) ∧ (v - 1 ≠ v ∧ v - 1 ≠ 3 + v) ∧ (v + 2 ≠ v ∧ v + 2 ≠ 3 + v) ∧
      v - 2 ≠ v ∧ v - 2 ≠ 3 + v := by decide
    obtain ⟨k1, k2, k3, k4⟩ := key v
    rcases rule_both μ v with h | h | h | h <;> rw [h] <;> simp_all
  · have key : ∀ v : ZMod 6, 3 + v ≠ v := by decide
    rw [rule_one]
    exact ⟨fun h => (nomatch h), fun h => key v (Option.some.inj h)⟩
  · by_contra hn
    rw [not_or] at hn
    obtain ⟨h1, h2⟩ := hn
    obtain ⟨M, hM⟩ := area_box w.area
    obtain ⟨n, hi⟩ := start_inv hw (8 * (M + 4) + 9)
    refine h1 (run_over (K := K) hM hf (fun t i S hS y hy => ?_) n 0 hi)
    by_contra hy'
    exact h2 ⟨t, i, S, hS, y, hy, hy'⟩

/-- **The rule is no solver**, for any output rule: it has no picture with the boundary, so it stops there. On the hexagon
with five nodes on each side, from a straight start, the run ends with a particle more than two hops from the black hole. -/
theorem oneColourPush_rule_fails (o : View 1 → Finset (List (ZMod 6))) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg OneColourPush.rule o) w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := halt_ok
  have st := lin_start 0
  refine ⟨⟨hexa 0 0 2, (-4, 4), lin 0⟩, ⟨hexa_proper 0 0 (by norm_num), by decide, fun i => (h4 i).1, fun i => (h4 i).2,
    st.distinct, st.connected, st.not_delta⟩, fun hs => ?_⟩
  have e0 : Ends OneColourPush.rule (hexa 0 0 2) (fun _ => 0) (-4, 4) (halt 0) := by
    have := ends_start hs fun _ => 0
    rwa [show strt ⟨hexa 0 0 2, (-4, 4), lin 0⟩ = halt 0 from funext h3] at this
  have e : ∀ n ≤ 15, Ends OneColourPush.rule (hexa 0 0 2) (fun _ => 0) (-4, 4) (halt n) := by
    intro n
    induction n with
    | zero => exact fun _ => e0
    | succ n ih =>
      intro hn
      have := (ih (by omega)).cons (.one (turns.getD n 0))
      rwa [funext (h1 n (by omega))] at this
  have g := (e 15 le_rfl).rest fun i => funext (h2 i)
  exact absurd (hex_of_inN2 (g 0 _ h5)) (by decide)

end MobilityMatters.Survey.BlackHoleSearchAmoebots
