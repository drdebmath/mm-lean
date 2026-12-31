module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourWalkers

@[expose] public section

/-!
# Two colours and the exact goal: which pairs (survivors, black hole) can occur

Hub task #7388 (continues #7382). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
`Walks P` (`TwoColourExact.lean`): a particle that sees nobody and no boundary expands.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; no part of it is proved here |
| not in the source: the survivors' offset determines the hole's offset, by a map that commutes with rotations | `twoColourArrow_table` | PROVED for every algorithm and all colours, for the pairs that `Occurs` describes. Its hypotheses, all in `Ending`: `w` is admitted; `P` solves `w`; the run is admissible and solved from time `t` on; exactly two particles are alive, contracted; the survivor `i` sees no boundary at time `t` (`Clear`, a box of radius 2) and never used its compass in the run (`CompassFree`) |
| not in the source: up to rotation at most three pairs, for walkers | `twoColourArrow_three` | PROVED (CONDITIONAL: `Walks P`, and the hypotheses of `Ending`) |
| not in the source: the same for two named classes of walkers | `twoColourArrow_walkers` | PROVED (CONDITIONAL: `Walks P`; `UsesCompassOnlyOutside P (Shows K)`; two resting survivors, `Resting`; the survivor `i` sees a colour of `K` at each of its looks in the run) |
| not in the source: survivors of equal colour | `twoColourArrow_equal` | PROVED (CONDITIONAL: `Ending` for both survivors, so neither used its compass): the hole is their midpoint |
| not in the source: survivors that still move | `twoColourArrow_moving` | PROVED (CONDITIONAL: `Walks P`; `P` solves both admitted instances; both holes at least `R` from the boundary, `R` depends on `P`; the motion maps one area onto the other; neither survivor uses its compass in the second run) |
| the hypotheses can hold with survivors of different colours | `twoColourArrow_relay` | PROVED, for the rule `relay` in the six worlds `lane d` |
| a class of `twoColourArrow_walkers` contains a walker | `twoColourArrow_class_inhabited` | PROVED for `K` = all colours, by the rule `loner`, which solves nothing |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`.

## The statement

Let two survivors rest, `i` of colour `c` at `p` and `j` of colour `c'` at `p + v`, and let the hole be
`p + h`. A solver has one map `H`, for the two colours, with `h = H v` and `H (spin k v) = spin k (H v)`. So a
two-colour solver has one arrow per offset, and turning the survivors turns the hole. A walker at rest sees
the other survivor (`Resting.near`), so `v` is a rotated copy of `(1,0)`, `(1,1)` or `(2,0)`, and three nodes
`a`, `b`, `d` describe all endings. For `relay` and `v = (2,0)` the third node is `(4,0)`.

Only one of the two survivors has to be compass-free. This covers rules with a *leader*: the particle of
colour 1 may use its compass, and a particle that sees colour 1 does not (`K` = the colour 1). The compass
of the leader then does not change where the hole is, relative to the survivors. The colour that `K` asks
for must be seen from the first look on; a run in which `i` first looks before there is a leader is covered
by `twoColourArrow_table` if these looks do not use the compass either.

## The proof

If `i` never used its compass, the adversary can give it any other rotation, and the run stays the same
(`states_recompass`). So for two endings with survivors that differ by a rotation and a translation, the
compass of `i` can be chosen such that `i` has the same view in both. It then names the same path, and
both names are right (`rest_twin`). For survivors of equal colour the half-turn exchanges them.

What is not covered: a survivor that used its compass, a survivor that sees the boundary at the end, and
survivors at rest that are not contracted.

## Search for a refutation (a guide, not a proof; no certificate was checked)

Programs in ownscratch/lane6/t7388/s, about 13 CPU-minutes. Class: one leader of colour 1, which may use
its compass, and two particles of colour 0, which do not; one particle is enabled at a time; each entry
into a node that is not known to be visited must be named by the two others.
* `gaits.py`: in the plane there are such gaits, 56 for each direction with at most five moves.
* `r3.cpp`, `r4.cpp`: a gait for each of the two directions of a row, the turn at the end of a row, and the
  turn back at the last row, on the 18 proper areas with extents 5 and 6. The rule was also assumed to
  commute with the half-turn. Of the 74 compatible pairs of gaits, 8 had a row end without a turn of the
  chosen length (8 moves), and the other 66 were searched: no table was found. For some of these the search
  was exhausted up to the chosen length, the others ran out of time.
* Not examined: starts, areas with an extent below 5 or above 6, gaits with more than five moves, a way
  back along a wall, rules that do not commute with the half-turn, several particles enabled at a time.
This is no evidence for Theorem 4.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourArrow

open TwoColourExact TwoColourWalkers

/-! ## Rotations of the lattice -/

/-- The rotation about the origin that takes direction `d` to direction `d + k`. -/
def spin (k : ZMod 6) (v : Node) : Node :=
  (v.1 * (dirVec k).1 + v.2 * (dirVec (k + 1)).1, v.1 * (dirVec k).2 + v.2 * (dirVec (k + 1)).2)

theorem spin_dir : ∀ k d : ZMod 6, spin k (dirVec d) = dirVec (d + k) := by decide

theorem spin_add (k : ZMod 6) (u v : Node) : spin k (u + v) = spin k u + spin k v := by
  refine Prod.ext ?_ ?_ <;> simp only [spin, Prod.fst_add, Prod.snd_add] <;> ring

theorem spin_spin (j k : ZMod 6) (v : Node) : spin j (spin k v) = spin (k + j) v := by
  have h1 := spin_dir j k
  have h2 := spin_dir j (k + 1)
  rw [show k + 1 + j = k + j + 1 by ring] at h2
  have a1 := congrArg Prod.fst h1
  have a2 := congrArg Prod.snd h1
  have b1 := congrArg Prod.fst h2
  have b2 := congrArg Prod.snd h2
  simp only [spin] at a1 a2 b1 b2 ⊢
  refine Prod.ext ?_ ?_
  · simp only; linear_combination v.1 * a1 + v.2 * b1
  · simp only; linear_combination v.1 * a2 + v.2 * b2

theorem spin_zero (v : Node) : spin 0 v = v := by
  have h0 : dirVec 0 = (1, 0) := by decide
  have h1 : dirVec 1 = (0, 1) := by decide
  simp [spin, h0, h1]

theorem spin_origin (k : ZMod 6) : spin k 0 = 0 := by simp [spin]

theorem spin_three (v : Node) : spin 3 v = -v := by
  have h0 : dirVec 3 = (-1, 0) := by decide
  have h1 : dirVec (3 + 1) = (0, -1) := by decide
  refine Prod.ext ?_ ?_ <;> simp [spin, h0, h1]

theorem spin_inj (k : ZMod 6) : Function.Injective (spin k) := by
  intro u v h
  have := congrArg (spin (-k)) h
  simpa only [spin_spin, add_neg_cancel, spin_zero] using this

/-- Rotation by `k`, then translation by `b`, with a renaming `π` of the particles. -/
def rigid (k : ZMod 6) (b : Node) (π : Equiv.Perm (Fin 3)) : Motion where
  T x := spin k x + b
  τ := k
  π := π
  add x d := by rw [spin_add, spin_dir]; abel
  inj := fun _ _ h => spin_inj k (add_right_cancel h)

/-! ## What a particle sees far from the boundary -/

/-- The hexagon of radius 4 about `c`. -/
def hexagon (c : Node) : Area := ⟨c.1 - 4, c.1 + 4, c.2 - 4, c.2 + 4, c.1 + c.2 - 4, c.1 + c.2 + 4⟩

theorem hexagon_clear (c : Node) : Clear (hexagon c) c := by
  intro v hv
  simp only [Fresh.Box] at hv
  simp only [Area.Has, hexagon, Prod.fst_add, Prod.snd_add]
  omega

theorem hexagon_rigid (k : ZMod 6) (b c x : Node) :
    (hexagon (spin k c + b)).Has (spin k x + b) ↔ (hexagon c).Has x := by
  have h : ∀ k : ZMod 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  have e0 : dirVec 0 = (1, 0) := by decide
  have e1 : dirVec 1 = (0, 1) := by decide
  have e2 : dirVec 2 = (-1, 1) := by decide
  have e3 : dirVec 3 = (-1, 0) := by decide
  have e4 : dirVec 4 = (0, -1) := by decide
  have e5 : dirVec 5 = (1, -1) := by decide
  have f1 : (0 : ZMod 6) + 1 = 1 := by decide
  have f2 : (1 : ZMod 6) + 1 = 2 := by decide
  have f3 : (2 : ZMod 6) + 1 = 3 := by decide
  have f4 : (3 : ZMod 6) + 1 = 4 := by decide
  have f5 : (4 : ZMod 6) + 1 = 5 := by decide
  have f6 : (5 : ZMod 6) + 1 = 0 := by decide
  rcases h k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Area.Has, hexagon, spin, f1, f2, f3, f4, f5, f6, e0, e1, e2, e3, e4, e5, Prod.fst_add,
      Prod.snd_add] <;> omega

theorem look_clear {c : ℕ} {A A' : Area} {s : Config c} {i : Fin 3} (h : Clear A (s.shape i).head)
    (h' : Clear A' (s.shape i).head) (o : LocalOrientation) : look A s i o = look A' s i o := by
  unfold look cell
  simp only [h.one, h.two, h'.one, h'.two]

theorem candidates_clear (P : Algo) {A A' : Area} {s : Config (P.extra + 1)} {i : Fin 3}
    (h : Clear A (s.shape i).head) (h' : Clear A' (s.shape i).head) (o : LocalOrientation) :
    candidates P A s i o = candidates P A' s i o := by
  unfold candidates
  rw [look_clear h h']

/-! ## A particle that does not use its compass -/

/-- **In this run particle `i` never uses its compass**: whenever it looks, it would take the same
decision with any other rotation of its labels. -/
def CompassFree (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) (i : Fin 3) : Prop :=
  ∀ t, r.ev t = .look i → (states P w r t).cfg.alive i = true → ∀ ρ,
    decision P w.area (states P w r t).cfg i ⟨ρ, false⟩ =
      decision P w.area (states P w r t).cfg i (r.orient i)

/-- The same schedule, with another rotation for particle `i`. -/
def recompass (r : Silbot.Run (Fin 3)) (i : Fin 3) (ρ : ZMod 6) : Silbot.Run (Fin 3) :=
  ⟨r.ev, Function.update r.orient i ⟨ρ, false⟩⟩

section Recompass
variable {P : Algo} {w : World} {r : Silbot.Run (Fin 3)} {i : Fin 3}

/-- The adversary can turn the compass that is not used, and nothing changes. -/
theorem states_recompass (h : CompassFree P w r i) (ρ : ZMod 6) (t : ℕ) :
    states P w (recompass r i ρ) t = states P w r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [states_succ, states_succ, ih]
    change stepS P w (Function.update r.orient i ⟨ρ, false⟩) _ (r.ev t) = _
    cases he : r.ev t with
    | idle => rfl
    | move j => rfl
    | look j =>
      simp only [stepS]
      split_ifs with hj
      · by_cases hij : j = i
        · subst hij
          rw [Function.update_self, h t he hj.1 ρ]
        · rw [Function.update_of_ne hij]
      · rfl

theorem admissible_recompass (h : CompassFree P w r i) (hr : Admissible P w r) (ρ : ZMod 6) :
    Admissible P w (recompass r i ρ) := by
  refine ⟨fun j => ?_, fun t j hj => ?_, hr.2.2⟩
  · change (Function.update r.orient i ⟨ρ, false⟩ j).flip = false
    by_cases hij : j = i
    · subst hij; rw [Function.update_self]
    · rw [Function.update_of_ne hij]; exact hr.1 j
  · rw [states_recompass h] at hj ⊢
    exact hr.2.1 t j hj

/-- Turning the compass of `i` does not make another particle use its own. -/
theorem compassFree_recompass (h : CompassFree P w r i) (ρ : ZMod 6) {j : Fin 3} (hij : j ≠ i)
    (hj : CompassFree P w r j) : CompassFree P w (recompass r i ρ) j := by
  intro t he ha ρ'
  rw [states_recompass h] at ha ⊢
  change _ = decision P w.area _ j (Function.update r.orient i ⟨ρ, false⟩ j)
  rw [Function.update_of_ne hij]
  exact hj t he ha ρ'

end Recompass

/-! ## Resting survivors determine the hole up to a rigid motion -/

/-- **The basic step.** Two runs of a solver end; the survivors of the second run are the survivors of the
first one after a rotation and a translation. If one survivor did not use its compass in the second run,
and sees no boundary at the end, then the second hole is the moved first hole. -/
theorem rest_twin {P : Algo} {w w' : World} (hw : Function.Injective w.start)
    (hw' : Function.Injective w'.start) (hS' : Solves .exact P w') {r r' : Silbot.Run (Fin 3)}
    (hr : Admissible P w r) (hr' : Admissible P w' r') {t t' : ℕ} (h : SolvedFrom .exact P w r t)
    (h' : SolvedFrom .exact P w' r' t') {k : ZMod 6} {b : Node} {π : Equiv.Perm (Fin 3)}
    (tw : TwinC (rigid k b π) (states P w r t).cfg (states P w' r' t').cfg) {i : Fin 3}
    (hi : (states P w r t).cfg.alive i = true) (hf : CompassFree P w' r' (π i))
    (hc : Clear w.area ((states P w r t).cfg.shape i).head)
    (hc' : Clear w'.area ((states P w' r' t').cfg.shape (π i)).head) :
    w'.hole = spin k w.hole + b := by
  have g1 : candidates P w.area _ i (r.orient i) = {w.hole} := h.2.2 i hi
  obtain ⟨T, hT⟩ := hS' _ (admissible_recompass hf hr' ((r.orient i).rot + k))
  have hT := solved_mono hT t'
  have e : (states P w' (recompass r' (π i) ((r.orient i).rot + k)) (T + t')).cfg =
      (states P w' r' t').cfg := by
    rw [states_recompass hf]; exact h'.2.1 _ (by omega)
  have s1 := sound_states (P := P) hw r t
  have s2 := sound_states (P := P) hw' r' t'
  have hi' : (states P w' r' t').cfg.alive (π i) = true := by
    have := (tw i).1
    change (states P w' r' t').cfg.alive (π i) = _ at this
    rw [this, hi]
  have g2 := hT.2.2 (π i) (by rw [e]; exact hi')
  rw [e] at g2
  change candidates P w'.area _ (π i) (Function.update r'.orient (π i) _ (π i)) = {w'.hole} at g2
  rw [Function.update_self] at g2
  have hh : ((states P w' r' t').cfg.shape (π i)).head =
      spin k ((states P w r t).cfg.shape i).head + b := congrArg (fun S : Silbot.Shape => S.head) ((tw i).2 hi).1
  have oi : r.orient i = ⟨(r.orient i).rot, false⟩ := oriented (hr.1 i)
  rw [candidates_clear P hc (hexagon_clear _), oi] at g1
  rw [candidates_clear P hc' (hexagon_clear _), hh] at g2
  have key := candidates_twin (g := rigid k b π) (P := P) (hexagon_rigid k b
    ((states P w r t).cfg.shape i).head) s1 s2 tw hi
    (r.orient i).rot
  change candidates P (hexagon (spin k _ + b)) _ (π i) ⟨(r.orient i).rot + k, false⟩ = _ at key
  rw [g1, g2, Finset.image_singleton] at key
  exact Finset.singleton_injective key

/-- **Two resting survivors**: `P` solves the admitted instance `w`, the admissible run `r` is solved from
time `t` on, and exactly `i` and `j` are alive, contracted, at `p` and `p + v`. The survivor `i` sees no
boundary at the end. -/
structure Resting (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) (t : ℕ) (i j : Fin 3) (p v : Node) :
    Prop where
  admitted : w.Admitted
  solves : Solves .exact P w
  run : Admissible P w r
  solved : SolvedFrom .exact P w r t
  ne : i ≠ j
  alive_i : (states P w r t).cfg.alive i = true
  alive_j : (states P w r t).cfg.alive j = true
  dead : ∀ k, k ≠ i → k ≠ j → (states P w r t).cfg.alive k = false
  at_i : (states P w r t).cfg.shape i = ⟨p, none⟩
  at_j : (states P w r t).cfg.shape j = ⟨p + v, none⟩
  clear : Clear w.area p

/-- **An ending**: two resting survivors, and `i` never used its compass. -/
structure Ending (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) (t : ℕ) (i j : Fin 3) (p v : Node) :
    Prop extends Resting P w r t i j p v where
  free : CompassFree P w r i

/-- **The pair (configuration, hole) occurs**: in some ending the survivor `i` has colour `c`, the other
one has colour `c'` and stands at offset `v` from `i`, and the hole is at offset `h` from `i`. -/
def Occurs (P : Algo) (c c' : Fin (P.extra + 1)) (v h : Node) : Prop :=
  ∃ w r t i j p, Ending P w r t i j p v ∧ (states P w r t).cfg.colour i = c ∧
    (states P w r t).cfg.colour j = c' ∧ w.hole = p + h

theorem perm_two : ∀ i j i' j' : Fin 3, i ≠ j → i' ≠ j' → ∃ π : Equiv.Perm (Fin 3), π i = i' ∧ π j = j' := by
  decide

/-- **Rigidity**: if two pairs occur, with the same colours and with offsets that differ by a rotation,
then the holes differ by the same rotation. -/
theorem Occurs.rigid {P : Algo} {c c' : Fin (P.extra + 1)} {v h h' : Node} {k : ZMod 6}
    (H : Occurs P c c' v h) (H' : Occurs P c c' (spin k v) h') : h' = spin k h := by
  obtain ⟨w, r, t, i, j, p, E, ci, cj, hh⟩ := H
  obtain ⟨w', r', t', i', j', p', E', ci', cj', hh'⟩ := H'
  obtain ⟨π, rfl, rfl⟩ := perm_two i j i' j' E.ne E'.ne
  have tw : TwinC (TwoColourArrow.rigid k (p' - spin k p) π) (states P w r t).cfg
      (states P w' r' t').cfg := by
    intro m
    change (states P w' r' t').cfg.alive (π m) = _ ∧ (_ → (states P w' r' t').cfg.shape (π m) = _ ∧
      (states P w' r' t').cfg.colour (π m) = _)
    by_cases h1 : m = i
    · subst h1
      rw [E.alive_i, E'.alive_i, E.at_i, E'.at_i, ci, ci']
      refine ⟨rfl, fun _ => ⟨?_, rfl⟩⟩
      simp [Motion.sh, TwoColourArrow.rigid]
    by_cases h2 : m = j
    · subst h2
      rw [E.alive_j, E'.alive_j, E.at_j, E'.at_j, cj, cj']
      refine ⟨rfl, fun _ => ⟨?_, rfl⟩⟩
      have hx : p' + spin k v = spin k (p + v) + (p' - spin k p) := by rw [spin_add]; abel
      rw [hx]; rfl
    · rw [E.dead m h1 h2, E'.dead (π m) (π.injective.ne h1) (π.injective.ne h2)]
      exact ⟨rfl, fun h => nomatch h⟩
  have key := rest_twin E.admitted.distinct E'.admitted.distinct E'.solves E.run E'.run E.solved E'.solved tw
    E.alive_i E'.free (by rw [E.at_i]; exact E.clear) (by rw [E'.at_i]; exact E'.clear)
  rw [hh, hh', spin_add] at key
  have : p' + h' = p' + spin k h := key.trans (by abel)
  exact add_left_cancel this

/-! ## A walker at rest sees the other survivor -/

/-- A contracted particle that has no living particle and no boundary in range sees nobody. -/
theorem look_nobody {c : ℕ} {A : Area} {s : Config c} {i : Fin 3}
    (far : ∀ j, s.alive j = true → j ≠ i → ¬ InN2 (s.shape i).head (s.shape j).head)
    (ht : (s.shape i).tail = none) (hA : Clear A (s.shape i).head) (k : ZMod 6) :
    look A s i ⟨k, false⟩ = seesNobody c := by
  have hn : ∀ x, InN2 (s.shape i).head x → s.at x = none := fun x hx =>
    at_none fun j hj he => by
      by_cases hij : j = i
      · subst hij; exact hx.1 he.symm
      · exact far j hj hij (he ▸ hx)
  unfold look seesNobody
  simp only [LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte, View.mk.injEq]
  refine ⟨funext fun d => ?_, funext fun d => funext fun e => ?_, by rw [ht]; rfl⟩
  · have hx : (s.shape i).head + dirVec (k + d) ≠ (s.shape i).head := fun h =>
      Fresh.dirVec_ne _ (by simpa using h)
    simp only [cell, hA.one, not_true_eq_false, ↓reduceIte, hx, hn _ ⟨hx, _, Or.inl rfl⟩]
  · by_cases h0 : dirVec d + dirVec e = 0
    · have hx : (s.shape i).head + dirVec (k + d) + dirVec (k + e) = (s.shape i).head := by
        rw [add_assoc, (Fresh.rot_zero k d e).2 h0, add_zero]
      have := hA.two (k + d) (k + e)
      simp only [cell, this, not_true_eq_false, ↓reduceIte, h0]
      rw [ite_eq_left hx]
    · have hx : (s.shape i).head + dirVec (k + d) + dirVec (k + e) ≠ (s.shape i).head := fun h =>
        h0 ((Fresh.rot_zero k d e).1 (by rw [add_assoc] at h; simpa using h))
      simp only [cell, hA.two, not_true_eq_false, ↓reduceIte, hx, hn _ ⟨hx, _, Or.inr ⟨_, rfl⟩⟩, h0]

/-- In a solved run of a walker, a survivor at rest that sees no boundary has the other one in range. -/
theorem Resting.near {P : Algo} (hW : Walks P) {w : World} {r : Silbot.Run (Fin 3)} {t : ℕ} {i j : Fin 3}
    {p v : Node} (E : Resting P w r t i j p v) : InN2 p (p + v) := by
  by_contra hfar
  have hc := E.solved.2.1
  obtain ⟨u, hu, m, hm, he, hp⟩ := fresh_act E.run (i := i) (t := t) fun u hu => by
    rw [hc u hu]; exact E.alive_i
  have three : ∀ x, (states P w r t).cfg.alive x = true → x = i ∨ x = j := by
    intro x hx
    by_contra hcon
    push Not at hcon
    rw [E.dead x hcon.1 hcon.2] at hx
    exact nomatch hx
  have hl := look_nobody (A := w.area) (s := (states P w r t).cfg) (i := i) (fun x hx hxi => by
      rcases three x hx with rfl | rfl
      · exact absurd rfl hxi
      · rw [E.at_i, E.at_j]; exact hfar) (by rw [E.at_i]) (by rw [E.at_i]; exact E.clear) (r.orient i).rot
  obtain ⟨d, hd⟩ := hW
  have oi : r.orient i = ⟨(r.orient i).rot, false⟩ := oriented (E.run.1 i)
  have hdec : (decision P w.area (states P w r t).cfg i (r.orient i)).2 =
      .toward (p + dirVec ((r.orient i).rot + d)) := by
    rw [oi]
    unfold decision
    rw [hl, E.at_i]
    simp only [↓reduceIte, hd, resolve, LocalOrientation.toGlobal, Bool.false_eq_true, E.clear.one]
  rw [hc u hu] at hp
  have h1 := hc (m + 1) (by omega)
  rw [states_succ, he] at h1
  simp only [stepS, hc m (by omega), E.alive_i, ↓reduceIte, hp] at h1
  have h2 := congrFun (congrArg Config.shape h1) i
  simp only [actS, Function.update_self, hdec] at h2
  have hu' : ¬ Used (states P w r t).cfg p (p + dirVec ((r.orient i).rot + d)) := by
    rintro ⟨x, hx, h⟩
    rcases three x hx with rfl | rfl
    · rw [E.at_i] at h; rcases h with h | h <;> exact nomatch h.2
    · rw [E.at_j] at h; rcases h with h | h <;> exact nomatch h.2
  unfold mvS at h2
  rw [E.at_i] at h2
  simp only at h2
  rw [ite_eq_left ⟨⟨_, rfl⟩, hu'⟩] at h2
  exact nomatch congrArg (fun S : Silbot.Shape => S.tail) h2

/-- Up to rotation there are three offsets in range. -/
theorem three_offsets {p v : Node} (h : InN2 p (p + v)) :
    ∃ k, v = spin k (1, 0) ∨ v = spin k (1, 1) ∨ v = spin k (2, 0) := by
  have h1 : ∀ d, ∃ k, dirVec d = spin k (1, 0) ∨ dirVec d = spin k (1, 1) ∨ dirVec d = spin k (2, 0) := by
    decide
  have h2 : ∀ d e, dirVec d + dirVec e = 0 ∨ ∃ k, dirVec d + dirVec e = spin k (1, 0) ∨
      dirVec d + dirVec e = spin k (1, 1) ∨ dirVec d + dirVec e = spin k (2, 0) := by decide
  obtain ⟨hne, d, h | ⟨e, h⟩⟩ := h
  · rw [add_left_cancel h]; exact h1 d
  · rw [add_assoc] at h
    have hv := add_left_cancel h
    rcases h2 d e with h0 | h0
    · exact absurd (by rw [hv, h0, add_zero]) hne
    · rw [hv]; exact h0

end TwoColourArrow

open TwoColourArrow

/-- **The survivors point at the hole.** For every algorithm and every two colours `c`, `c'` there is one
map `H` that commutes with the rotations, such that in every ending in which the survivor of colour `c` did
not use its compass and the other one has colour `c'` at offset `v`, the hole is at offset `H v`. -/
theorem twoColourArrow_table (P : Algo) (c c' : Fin (P.extra + 1)) :
    ∃ H : Node → Node, (∀ k v, H (spin k v) = spin k (H v)) ∧ ∀ v h, Occurs P c c' v h → h = H v := by
  classical
  let Rel : Node → Node → Prop := fun v h => ∃ k v0 h0, Occurs P c c' v0 h0 ∧ v = spin k v0 ∧ h = spin k h0
  have uniq : ∀ v h h', Rel v h → Rel v h' → h = h' := by
    rintro v h h' ⟨k, v0, h0, o, rfl, rfl⟩ ⟨k', v1, h1, o', e, rfl⟩
    have e1 : v1 = spin (k - k') v0 := by
      have := congrArg (spin (-k')) e
      rw [spin_spin, spin_spin, add_neg_cancel, spin_zero] at this
      rw [← this, sub_eq_add_neg]
    subst e1
    rw [o.rigid o', spin_spin, sub_add_cancel]
  have turn : ∀ k v h, Rel v h → Rel (spin k v) (spin k h) := by
    rintro k v h ⟨k', v0, h0, o, rfl, rfl⟩
    exact ⟨k' + k, v0, h0, o, spin_spin _ _ _, spin_spin _ _ _⟩
  let H : Node → Node := fun v => if h : ∃ h, Rel v h then h.choose else 0
  have hH : ∀ v h, Rel v h → H v = h := by
    intro v h hr
    have hex : ∃ h, Rel v h := ⟨h, hr⟩
    change (if h : ∃ h, Rel v h then h.choose else 0) = h
    rw [dite_eq_left hex]
    exact uniq v _ _ hex.choose_spec hr
  refine ⟨H, fun k v => ?_, fun v h o => (hH v h ⟨0, v, h, o, (spin_zero v).symm, (spin_zero h).symm⟩).symm⟩
  by_cases hv : ∃ h, Rel v h
  · obtain ⟨h, hr⟩ := hv
    rw [hH v h hr, hH _ _ (turn k v h hr)]
  · have hv' : ¬ ∃ h, Rel (spin k v) h := by
      rintro ⟨h, hr⟩
      have := turn (-k) _ _ hr
      rw [spin_spin, add_neg_cancel, spin_zero] at this
      exact hv ⟨_, this⟩
    change (if h : ∃ h, Rel (spin k v) h then h.choose else 0) =
      spin k (if h : ∃ h, Rel v h then h.choose else 0)
    rw [dite_eq_right hv, dite_eq_right hv', spin_origin]

/-- **For walkers three pairs remain, up to rotation.** If a particle that sees nobody walks, then for
every two colours there are three nodes `a`, `b`, `d` such that every ending is a rotated copy of one of
three pictures: the other survivor at `(1,0)` and the hole at `a`, or at `(1,1)` and `b`, or at `(2,0)` and
`d`, seen from the survivor of colour `c`, which did not use its compass. -/
theorem twoColourArrow_three (P : Algo) (hW : TwoColourExact.Walks P) (c c' : Fin (P.extra + 1)) :
    ∃ a b d : Node, ∀ v h, Occurs P c c' v h → ∃ k, (v = spin k (1, 0) ∧ h = spin k a) ∨
      (v = spin k (1, 1) ∧ h = spin k b) ∨ (v = spin k (2, 0) ∧ h = spin k d) := by
  obtain ⟨H, hH, key⟩ := twoColourArrow_table P c c'
  refine ⟨H (1, 0), H (1, 1), H (2, 0), fun v h o => ?_⟩
  have hv := key v h o
  obtain ⟨w, r, t, i, j, p, E, -⟩ := o
  obtain ⟨k, h1 | h1 | h1⟩ := three_offsets (E.toResting.near hW)
  · exact ⟨k, Or.inl ⟨h1, by rw [hv, h1, hH]⟩⟩
  · exact ⟨k, Or.inr (Or.inl ⟨h1, by rw [hv, h1, hH]⟩)⟩
  · exact ⟨k, Or.inr (Or.inr ⟨h1, by rw [hv, h1, hH]⟩)⟩

/-- **Survivors of equal colour, neither of which used its compass**: the hole is their midpoint. No
hypothesis on the rule, on the rotations or on the depth of the hole. -/
theorem twoColourArrow_equal {P : Algo} {w : World} {r : Silbot.Run (Fin 3)} {t : ℕ} {i j : Fin 3}
    {p v : Node} (E : Ending P w r t i j p v) (hq : TwoColourWalkers.Clear w.area (p + v))
    (hj : CompassFree P w r j) (hc : (states P w r t).cfg.colour i = (states P w r t).cfg.colour j) :
    w.hole + w.hole = p + (p + v) := by
  have o1 : Occurs P ((states P w r t).cfg.colour i) ((states P w r t).cfg.colour i) v (w.hole - p) :=
    ⟨w, r, t, i, j, p, E, rfl, hc.symm, by abel⟩
  have o2 : Occurs P ((states P w r t).cfg.colour i) ((states P w r t).cfg.colour i) (spin 3 v)
      (w.hole - (p + v)) := by
    refine ⟨w, r, t, j, i, p + v, ⟨⟨E.admitted, E.solves, E.run, E.solved, E.ne.symm, E.alive_j, E.alive_i,
      fun k h1 h2 => E.dead k h2 h1, E.at_j, ?_, hq⟩, hj⟩, hc.symm, rfl, by abel⟩
    rw [E.at_i, spin_three, add_neg_cancel_right]
  have key := o1.rigid o2
  rw [spin_three] at key
  have e1 := congrArg Prod.fst key
  have e2 := congrArg Prod.snd key
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at e1 e2
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

/-- **Right after the first death, for walkers.** The survivors need not be at rest: if neither uses its
compass in the second run, a moved copy of the survivors has the moved hole, whatever the rotations are.
This is `TwoColourExact.twin_hole` without its hypothesis on the rotations. -/
theorem twoColourArrow_moving (P : Algo) (hW : TwoColourExact.Walks P) :
    ∃ R : ℕ, ∀ (g : TwoColourExact.Motion) (w w' : World), w.Admitted → w'.Admitted →
      Solves .exact P w → Solves .exact P w' → (∀ x, Fresh.Box R (x - w.hole) → w.area.Has x) →
      (∀ x, Fresh.Box R (x - w'.hole) → w'.area.Has x) → (∀ x, w'.area.Has (g.T x) ↔ w.area.Has x) →
      ∀ r r', Admissible P w r → Admissible P w' r' → ∀ t t' k,
      (states P w r t).cfg.alive k = false → TwoColourExact.Twin g (states P w r t) (states P w' r' t') →
      (∀ i, i ≠ k → CompassFree P w' r' (g.π i)) → w'.hole = g.T w.hole := by
  obtain ⟨R, hR⟩ := TwoColourExact.out_bound P
  refine ⟨R + 2, ?_⟩
  intro g w w' hw hw' hS hS' hd hd' hA r r' hr hr' t t' k hk tw hf
  obtain ⟨i, j, hij, hik, hjk⟩ : ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    clear * -
    revert k; decide
  have three : ∀ x, x ≠ k → x = i ∨ x = j := by
    clear * - hij hik hjk
    revert i j k
    decide
  have hne := g.π.injective.ne hij
  have f1 := hf i hik
  have f2 := compassFree_recompass f1 ((r.orient i).rot + g.τ) hne.symm (hf j hjk)
  refine TwoColourExact.twin_hole (g := g) hW hR hd hd' hw.distinct hw'.distinct hS hS' hA hr
    (admissible_recompass f2 (admissible_recompass f1 hr' _) ((r.orient j).rot + g.τ)) (t := t) (t' := t')
    hk (by rw [states_recompass f2, states_recompass f1]; exact tw) fun x hx => ?_
  change Function.update (Function.update r'.orient (g.π i) _) (g.π j) _ (g.π x) = _
  rcases three x hx with rfl | rfl
  · rw [Function.update_of_ne hne, Function.update_self]
  · rw [Function.update_self]

/-! ## Named classes of rules -/

/-- **The class of rules that use the compass only outside `Q`**: a particle whose view satisfies `Q` in
every frame takes the same decision in every frame. -/
def TwoColourArrow.UsesCompassOnlyOutside (P : Algo) (Q : View (P.extra + 1) → Prop) : Prop :=
  ∀ (A : Area) (s : Config (P.extra + 1)) (i : Fin 3), (∀ ρ, Q (look A s i ⟨ρ, false⟩)) →
    ∀ ρ ρ', decision P A s i ⟨ρ, false⟩ = decision P A s i ⟨ρ', false⟩

/-- The view shows a particle of a colour in `K`, contracted or expanded. -/
def TwoColourArrow.Shows {c : ℕ} (K : Fin c → Prop) (v : View c) : Prop :=
  ∃ k, K k ∧ ∃ d e, v.near d = .contracted k ∨ v.far d e = .contracted k ∨
    (∃ y, v.near d = .expanded k y) ∨ ∃ y, v.far d e = .expanded k y

/-- A rule of the class does not use the compass of a particle whose views are all in `Q`. -/
theorem twoColourArrow_class {P : Algo} {Q : View (P.extra + 1) → Prop} (h : UsesCompassOnlyOutside P Q)
    {w : World} {r : Silbot.Run (Fin 3)} (hr : Admissible P w r) {i : Fin 3}
    (hv : ∀ t, r.ev t = .look i → (states P w r t).cfg.alive i = true →
      ∀ ρ, Q (look w.area (states P w r t).cfg i ⟨ρ, false⟩)) : CompassFree P w r i := by
  intro t he ha ρ
  rw [oriented (hr.1 i)]
  exact h _ _ _ (hv t he ha) _ _

/-- **The possible pairs, for two classes of walkers.** `P` walks when it sees nobody, and it uses the
compass only for a particle that sees no colour of `K`. Let the survivor `i` see a colour of `K` at each of
its looks. Then the pair (configuration, hole) is a rotated copy of one of three pairs, which depend only
on `P` and the two colours. For all colours `K` the class is "the compass is used only by a particle that
sees nobody"; for the colour 1 it is "a particle that sees the leader does not use its compass", and the
leader may use its own. -/
theorem twoColourArrow_walkers (P : Algo) (hW : TwoColourExact.Walks P) (K : Fin (P.extra + 1) → Prop)
    (hP : UsesCompassOnlyOutside P (Shows K)) (c c' : Fin (P.extra + 1)) :
    ∃ a b d : Node, ∀ w r t i j p v, Resting P w r t i j p v →
      (states P w r t).cfg.colour i = c → (states P w r t).cfg.colour j = c' →
      (∀ u, r.ev u = .look i → (states P w r u).cfg.alive i = true →
        ∀ ρ, Shows K (look w.area (states P w r u).cfg i ⟨ρ, false⟩)) →
      ∃ k, (v = spin k (1, 0) ∧ w.hole = p + spin k a) ∨ (v = spin k (1, 1) ∧ w.hole = p + spin k b) ∨
        (v = spin k (2, 0) ∧ w.hole = p + spin k d) := by
  obtain ⟨a, b, d, key⟩ := twoColourArrow_three P hW c c'
  refine ⟨a, b, d, fun w r t i j p v E hi hj hv => ?_⟩
  have e : w.hole = p + (w.hole - p) := by abel
  obtain ⟨k, h⟩ := key v (w.hole - p) ⟨w, r, t, i, j, p, ⟨E, twoColourArrow_class hP E.run hv⟩, hi, hj, e⟩
  refine ⟨k, h.imp (fun h => ⟨h.1, ?_⟩) (Or.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩)⟩ <;>
    rw [← h.2, ← e]

/-- The rule "a particle that sees nobody walks, every other one stays". -/
def TwoColourArrow.lonerRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if (∀ d, v.near d = .empty) ∧ ∀ d e, v.far d e = .empty ∨ v.far d e = .self then (none, .expand 0)
  else (none, .stay)

/-- The algorithm with this rule. It names nothing: it only shows that the class is not empty. -/
abbrev TwoColourArrow.loner : Algo := ⟨1, lonerRule, fun _ => ∅⟩

/-- The class "the compass is used only by a particle that sees nobody" contains a walker with two
colours. -/
theorem twoColourArrow_class_inhabited : loner.colours = 2 ∧ TwoColourExact.Walks loner ∧
    UsesCompassOnlyOutside loner (Shows fun _ => True) := by
  refine ⟨rfl, ⟨0, ?_⟩, fun A s i h ρ ρ' => ?_⟩
  · have h3 : (∀ d, (TwoColourExact.seesNobody 2).near d = .empty) ∧
        ∀ d e, (TwoColourExact.seesNobody 2).far d e = .empty ∨ (TwoColourExact.seesNobody 2).far d e = .self := by
      decide
    have h : lonerRule (TwoColourExact.seesNobody 2) = (none, .expand 0) := ite_eq_left h3
    exact congrArg Prod.snd h
  · have stay : ∀ v : View 2, Shows (fun _ => True) v → lonerRule v = (none, .stay) := by
      rintro v ⟨k, -, d, e, h⟩
      refine ite_eq_right ?_
      rintro ⟨h1, h2⟩
      rcases h with h | h | ⟨y, h⟩ | ⟨y, h⟩
      · rw [h1] at h; exact nomatch h
      · rcases h2 d e with h' | h' <;> rw [h'] at h <;> exact nomatch h
      · rw [h1] at h; exact nomatch h
      · rcases h2 d e with h' | h' <;> rw [h'] at h <;> exact nomatch h
    have e1 : loner.rule (look A s i ⟨ρ, false⟩) = (none, .stay) := stay _ (h ρ)
    have e2 : loner.rule (look A s i ⟨ρ', false⟩) = (none, .stay) := stay _ (h ρ')
    unfold decision
    rw [e1, e2]
    rfl

/-! ## The arrow of `relay` -/

namespace TwoColourArrow

open TwoColourExact TwoColourWalkers

theorem relay_inv (d : ZMod 6) {r : Silbot.Run (Fin 3)} (hr : Admissible relay (lane d) r) (t : ℕ) :
    ∃ c a b, TwoColourWalkers.Inv d (states relay (lane d) r t) c a b := by
  induction t with
  | zero =>
    have : ∀ d, SameC (initial relay (lane d)).cfg (cf d 0 0 0) := by decide +kernel
    exact ⟨0, 0, 0, (this d).eq, fun _ => ⟨rfl, rfl⟩, nofun, nofun, nofun⟩
  | succ t ih =>
    obtain ⟨c, a, b, h⟩ := ih
    obtain ⟨c', a', b', h', -⟩ := TwoColourWalkers.inv_step hr.1 h (r.ev t)
    exact ⟨c', a', b', by rw [states_succ]; exact h'⟩

/-- In the worlds `lane d` no particle of `relay` uses its compass. -/
theorem relay_free (d : ZMod 6) {r : Silbot.Run (Fin 3)} (hr : Admissible relay (lane d) r) (i : Fin 3) :
    CompassFree relay (lane d) r i := by
  intro t _ ha ρ
  obtain ⟨c, a, b, h⟩ := relay_inv d hr t
  rw [oriented (hr.1 i)]
  rw [h.cfg] at ha ⊢
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by clear * -; revert i; decide
  · exact (dec_left d c a b ρ h.ok).trans (dec_left d c a b _ h.ok).symm
  · exact (dec_mid d c a b ρ h.ok).trans (dec_mid d c a b _ h.ok).symm
  · have hb := (alive_cf d c a b).2.2.1 ha
    exact (dec_right d c a b ρ h.ok hb).trans (dec_right d c a b _ h.ok hb).symm

end TwoColourArrow

/-- **The hypotheses can hold, with survivors of different colours**: for `relay` the pair "the particle of
colour 1 is two hops away in direction `d`, the hole is four hops away in direction `d`" occurs, for each of
the six directions. So `d = (4,0)` in `twoColourArrow_three` for `relay` and the colours 0, 1. -/
theorem twoColourArrow_relay (d : ZMod 6) :
    Occurs TwoColourWalkers.relay 0 1 (spin d (2, 0)) (spin d (4, 0)) := by
  have hr := exists_admissible TwoColourWalkers.relay (TwoColourWalkers.lane d)
  obtain ⟨t, hs, hc⟩ := TwoColourWalkers.relay_run d hr
  have e1 : ∀ d : ZMod 6, (0 : Node) = -dirVec d - dirVec d + spin d (2, 0) := by decide
  have e2 : ∀ d : ZMod 6, dirVec d + dirVec d = -dirVec d - dirVec d + spin d (4, 0) := by decide
  refine ⟨_, _, t, 0, 1, -dirVec d - dirVec d, ⟨⟨TwoColourWalkers.lane_admitted d,
    fun _ hr => (TwoColourWalkers.relay_run d hr).imp fun _ h => h.1, hr, hs, by decide, by rw [hc]; rfl,
    by rw [hc]; rfl, fun k h0 h1 => ?_, by rw [hc]; rfl, ?_, ?_⟩, relay_free d hr 0⟩, by rw [hc]; rfl,
    by rw [hc]; rfl, e2 d⟩
  · obtain rfl : k = 2 := by clear * - h0 h1; revert k; decide
    rw [hc]; rfl
  · rw [hc, ← e1 d]; rfl
  · intro v hv
    apply Fresh.Box.has
    have h := Fresh.dirVec_le d
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
      Prod.snd_neg] at hv h ⊢
    omega

end MobilityMatters.Survey.BlackHoleSearchAmoebots
