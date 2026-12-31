module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourWalkers

@[expose] public section

/-!
# Two-colour rules whose lone particle stays: what the survivors name, and a class that fails

Hub task #7387 (continues #7377). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), and
rotations fixed for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for rules in which a particle that sees nobody stays | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: a survivor that sees nobody | `twoColourStayers_unseen` | PROVED. Hypotheses: the run is solved; different start nodes; the hole is at least `R` from the boundary |
| not in the source: two survivors with equal rotations see each other | `twoColourStayers_in_sight` | PROVED. Hypotheses: `Final`; equal rotations |
| not in the source: the placement and one colour determine the hole | `twoColourStayers_one_colour` | PROVED. Hypotheses: `Final` for both runs with the same labels `i`, `j` (alive) and `k` (dead); the shapes of `i` and `j` are translates by one vector; same rotation of `j`; same colour of `i` |
| not in the source: a placement stands for at most as many holes as there are colours | `twoColourStayers_few_holes` | PROVED. Hypotheses: `Final` for all runs with the same labels `i`, `j` (alive) and `k` (dead); the shapes of `i` and `j` are translates by one vector; same rotation of `j` |
| not in the source: contracted survivors of equal colour in opposite frames name their midpoint | `twoColourStayers_equal_midpoint` | PROVED. Hypotheses: `Final`; opposite rotations; both contracted; equal colours |
| not in the source: the mirror lemma for stayers without a clash | `twoColourStayers_mirror` | PROVED (CONDITIONAL: a particle that sees nobody stays; `¬ Clashes P`; `w` is admitted and `P` solves it; the run is admissible; every node within 6 of the hole is in the area; area symmetric about the midpoint; at the time considered `k` is dead, `i` and `j` are alive, contracted, of equal colour, in opposite frames, with no decision pending, and neither is on the hole) |
| not in the source: Theorem 4 for a class of stayers | `twoColourStayers_hasty_fails` | PROVED (CONDITIONAL: a particle that sees nobody stays; `Hasty P`; `¬ Clashes P`: three restrictions on the rule that are not in the source) |
| what is left of `twoColourExact_left_stay` | `twoColourStayers_left_iff` | PROVED equivalence; its right side is open |

All of this holds for any number of colours. `Final P R w r t i j k`: `w` is admitted, the hole is at
least `R` from the boundary, the admissible run `r` is solved from `t` on, `i` and `j` live, `k` is dead.
`R` depends on the algorithm only. **No survey row is proved here, and Theorem 4 is not refuted here.**

## The survivors when the hole is far from the boundary

A survivor names one node, and it does not see its own colour. So:
* A survivor that sees nobody is contracted, and the hole is at one displacement from it that the
  algorithm fixes, turned by its rotation. This holds for a lone survivor, and for two survivors that do
  not see each other; the latter needs different rotations.
* For two survivors, the shapes, the rotation of `j` and the colour of `i` give the hole. So for a given
  placement (shapes up to translation, rotation of `j`) there are at most two holes with two colours. If
  the rotation of `i` is also the same and the holes differ, both colours differ.
* Two contracted survivors of equal colour in opposite frames: the hole is their midpoint.

These are necessary conditions. No list of the pairs that a solver reaches is given, and it is not
claimed that each case occurs. They speak about the end of the run, not about the first death.

## Stayers that fail

`Clashes P`: with exactly two living particles, contracted and of equal colour, one of them decides, in
some area and frame, to expand toward the other one or toward the node in the middle between them.
`Hasty P` is the notion of `TwoColourWalkers.lean`: from some admitted start the first particle to act
sees no boundary and expands toward a free node.

Proof of the mirror lemma. The adversary lets the two survivors look together and then move together.
Without a clash the state stays symmetric under the half-turn. If one of them is about to enter the hole,
the other one is about to enter the mirror image `x`. The adversary has two schedules: both go, and the
second one ends alone on `x`; or only the first one goes, and the second one ends alone where it stood.
A particle that sees nobody stays and names one displacement, so it is wrong in one of the two
(`Duo.no_test`). So nobody dies, and the symmetric final state names a node and its mirror image.
For a hasty rule the hole is put on the first node that is entered; the two others have not acted, so
they have equal colours, and in a connected start that node is not their midpoint.

The condition `¬ Clashes P` cannot be dropped from the mirror lemma as a statement about single runs: the
rule `swap` of `TwoColourExact.lean` clashes (`swap_clashes`), and with this clash it breaks the symmetry
and is solved (`twoColourExact_mirror_fails`). The three restrictions of `twoColourStayers_hasty_fails`
can hold together: `timid_stays`, `timid_hasty`, `timid_no_clash`. No solver is exhibited that satisfies
the hypotheses of `twoColourStayers_mirror`, so that lemma may be vacuous for some rules; it is used here
to refute that a rule solves an instance.

Open: stayers that clash, and stayers in which no particle enters a free node before another one has
acted, for example rules that recolour first. No computer search was made for this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourStayers

open TwoColourExact TwoColourWalkers

/-! ## What a survivor at rest can name -/

section Names
variable {c : ℕ}

theorem inN2_box {u x : Node} (h : InN2 u x) : Fresh.Box 2 (x - u) := by
  obtain ⟨-, d, h | ⟨e, h⟩⟩ := h
  · rw [h, add_sub_cancel_left]; exact (dirVec_box d).mono (by norm_num)
  · rw [h, add_assoc, add_sub_cancel_left]; exact (dirVec_box d).add e

/-- A contracted particle with nobody within two hops, and no boundary, has the view `seesNobody`. -/
theorem look_unseen {A : Area} {s : Config c} {i : Fin 3}
    (hun : ∀ j, s.alive j = true → j ≠ i → ¬ InN2 (s.shape i).head (s.shape j).head)
    (ht : (s.shape i).tail = none) (hA : Clear A (s.shape i).head) (k : ZMod 6) :
    look A s i ⟨k, false⟩ = seesNobody c := by
  have hn : ∀ x, InN2 (s.shape i).head x → s.at x = none := fun x hx =>
    at_none fun j hj he => by
      by_cases hji : j = i
      · subst hji; exact hx.1 he.symm
      · exact hun j hj hji (he ▸ hx)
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

/-- At rest an expanded survivor is blocked: somebody stands on its target. -/
theorem rest_blocked {P : Algo} {w : World} {r : Silbot.Run (Fin 3)} (hr : Admissible P w r) {t : ℕ}
    (h : SolvedFrom .exact P w r t) {i : Fin 3} (hi : (states P w r t).cfg.alive i = true) {x : Node}
    (ht : ((states P w r t).cfg.shape i).tail = some x) : Full (states P w r t).cfg x := by
  by_contra hf
  have hc := h.2.1
  obtain ⟨u, hu, he⟩ := (hr.2.2 i t).2
  have hp := (hr.2.1 u i (by rw [hc u hu]; exact hi)).2 he
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hp
  have h1 := hc (u + 1) (by omega)
  rw [states_succ, he] at h1
  simp only [stepS, hc u hu, hi, ↓reduceIte, ha] at h1
  have h2 := congrFun (congrArg Config.shape h1) i
  simp only [actS, Function.update_self] at h2
  unfold mvS at h2
  simp only [ht, hf, ↓reduceIte] at h2
  rw [← h2] at ht
  exact nomatch ht

/-- A survivor that names a hole far from the boundary sees no boundary. -/
theorem clear_of_named {P : Algo} {R : ℕ} (hR : ∀ v, ∀ l ∈ P.out v, l.length ≤ R) {w : World}
    (hd : ∀ x, Fresh.Box (R + 2 : ℕ) (x - w.hole) → w.area.Has x) {s : Config (P.extra + 1)} {i : Fin 3}
    {k : ZMod 6} (h : candidates P w.area s i ⟨k, false⟩ = {w.hole}) :
    Clear w.area (s.shape i).head := by
  intro v hv
  apply hd
  have hm : w.hole ∈ candidates P w.area s i ⟨k, false⟩ := by rw [h]; exact Finset.mem_singleton_self _
  obtain ⟨l, hl, hwl⟩ := Finset.mem_image.1 hm
  rw [Fresh.walk_eq] at hwl
  have hb := walk_box k l
  have hlen := hR _ l hl
  rw [← hwl]
  simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hv hb ⊢
  push_cast
  omega

variable {g : Motion}

/-- What `i` reads in a moved copy of the configuration. Its own colour may differ in the copy. -/
theorem cell_local {A A' : Area} {s s' : Config c} (hs : Sound s) (hs' : Sound s') {i : Fin 3}
    (hal : ∀ m, s'.alive (g.π m) = s.alive m)
    (hsh : ∀ m, s.alive m = true → s'.shape (g.π m) = g.sh (s.shape m))
    (hco : ∀ m, m ≠ i → s.alive m = true → s'.colour (g.π m) = s.colour m) {x : Node}
    (h1 : A.Has x) (h1' : A'.Has (g.T x)) (k : ZMod 6) :
    cell A' s' (g.T (s.shape i).head) ⟨k + g.τ, false⟩ (g.T x) = cell A s (s.shape i).head ⟨k, false⟩ x := by
  unfold cell
  simp only [g.inj.eq_iff, h1, h1', not_true_eq_false, ↓reduceIte]
  by_cases h2 : x = (s.shape i).head
  · simp only [h2, ↓reduceIte]
  simp only [h2, ↓reduceIte]
  by_cases h3 : ∃ j, s.alive j = true ∧ (s.shape j).head = x
  · obtain ⟨j, hj, rfl⟩ := h3
    have hji : j ≠ i := by rintro rfl; exact h2 rfl
    have t2 := hsh j hj
    have t3 := hco j hji hj
    have e : s'.at (g.T (s.shape j).head) = some (g.π j) := by
      have := at_some hs' (j := g.π j) (by rw [hal]; exact hj)
      rwa [t2] at this
    rw [e, at_some hs hj]
    simp only [t2, t3, Motion.sh]
    cases (s.shape j).tail with
    | none => rfl
    | some y => simp only [Option.map_some, g.inj.eq_iff, g.in2, g.dir]
  · push Not at h3
    rw [at_none h3, at_none]
    intro j hj he
    obtain ⟨m, rfl⟩ := g.π.surjective j
    have hm : s.alive m = true := by rw [← hal]; exact hj
    rw [hsh m hm] at he
    exact h3 m hm (g.inj he)

theorem look_local {A A' : Area} {s s' : Config c} (hs : Sound s) (hs' : Sound s') {i : Fin 3}
    (hal : ∀ m, s'.alive (g.π m) = s.alive m)
    (hsh : ∀ m, s.alive m = true → s'.shape (g.π m) = g.sh (s.shape m))
    (hco : ∀ m, m ≠ i → s.alive m = true → s'.colour (g.π m) = s.colour m) (hi : s.alive i = true)
    (hA : Clear A (s.shape i).head) (hA' : Clear A' (g.T (s.shape i).head)) (k : ZMod 6) :
    look A' s' (g.π i) ⟨k + g.τ, false⟩ = look A s i ⟨k, false⟩ := by
  have hS := hsh i hi
  have e1 : ∀ x d, g.T x + dirVec (k + g.τ + d) = g.T (x + dirVec (k + d)) := fun x d => by
    rw [g.add]; congr 2; ring
  have b1 : ∀ d, A'.Has (g.T ((s.shape i).head + dirVec (k + d))) := fun d => by
    rw [g.add]; exact hA'.one _
  have b2 : ∀ d e, A'.Has (g.T ((s.shape i).head + dirVec (k + d) + dirVec (k + e))) := fun d e => by
    rw [g.add, g.add]; exact hA'.two _ _
  unfold look
  simp only [hS, Motion.sh, LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte, e1,
    View.mk.injEq]
  refine ⟨funext fun d => cell_local hs hs' hal hsh hco (hA.one _) (b1 d) k,
    funext fun d => funext fun e => cell_local hs hs' hal hsh hco (hA.two _ _) (b2 d e) k, ?_⟩
  cases (s.shape i).tail with
  | none => rfl
  | some y => exact g.dir _ _ _

/-- **A survivor names the hole from the shapes and the colours of the others.** Two solved runs, both
holes far from the boundary; the survivors of the second are a moved copy of the survivors of the first,
where only the colour of `i` may differ. Then the second hole is the moved first hole. -/
theorem named_motion {P : Algo} {R : ℕ} (hR : ∀ v, ∀ l ∈ P.out v, l.length ≤ R) {w w' : World}
    (hd : ∀ x, Fresh.Box (R + 2 : ℕ) (x - w.hole) → w.area.Has x)
    (hd' : ∀ x, Fresh.Box (R + 2 : ℕ) (x - w'.hole) → w'.area.Has x)
    (hw : Function.Injective w.start) (hw' : Function.Injective w'.start)
    {r r' : Silbot.Run (Fin 3)} (hr : Admissible P w r) {t t' : ℕ}
    (h : SolvedFrom .exact P w r t) (h' : SolvedFrom .exact P w' r' t') {i : Fin 3}
    (hi : (states P w r t).cfg.alive i = true)
    (hal : ∀ m, (states P w' r' t').cfg.alive (g.π m) = (states P w r t).cfg.alive m)
    (hsh : ∀ m, (states P w r t).cfg.alive m = true →
      (states P w' r' t').cfg.shape (g.π m) = g.sh ((states P w r t).cfg.shape m))
    (hco : ∀ m, m ≠ i → (states P w r t).cfg.alive m = true →
      (states P w' r' t').cfg.colour (g.π m) = (states P w r t).cfg.colour m)
    (hO : r'.orient (g.π i) = ⟨(r.orient i).rot + g.τ, false⟩) : w'.hole = g.T w.hole := by
  have hk : r.orient i = ⟨(r.orient i).rot, false⟩ := by rw [← hr.1 i]
  have g1 : candidates P w.area _ i (r.orient i) = {w.hole} := h.2.2 i hi
  have g2 : candidates P w'.area _ (g.π i) (r'.orient (g.π i)) = {w'.hole} :=
    h'.2.2 _ (by rw [hal]; exact hi)
  rw [hk] at g1
  rw [hO] at g2
  have c1 := clear_of_named hR hd g1
  have c2 := clear_of_named hR hd' g2
  have hS := hsh i hi
  rw [hS] at c2
  have hl := look_local (sound_states hw r t) (sound_states hw' r' t') hal hsh hco hi c1 c2
    (r.orient i).rot
  have hm : w.hole ∈ candidates P w.area (states P w r t).cfg i ⟨(r.orient i).rot, false⟩ := by
    rw [g1]; exact Finset.mem_singleton_self _
  obtain ⟨l, hl1, hl2⟩ := Finset.mem_image.1 hm
  have : g.T w.hole ∈ candidates P w'.area (states P w' r' t').cfg (g.π i)
      ⟨(r.orient i).rot + g.τ, false⟩ := by
    refine Finset.mem_image.2 ⟨l, by rw [hl]; exact hl1, ?_⟩
    rw [hS, ← hl2]
    exact g.path _ l _
  rw [g2] at this
  exact (Finset.mem_singleton.1 this).symm

/-- The translation by `v`. -/
def shift (v : Node) : Motion :=
  ⟨fun x => x + v, 0, 1, fun x d => by rw [add_zero]; abel, fun _ _ h => add_right_cancel h⟩

end Names

/-! ## The game from a given state -/

section Game
variable (P : Algo) (w : World) (o : Fin 3 → LocalOrientation)

/-- The states of a run that starts in the state `s`. -/
def go (e : ℕ → Silbot.Event (Fin 3)) (s : State (P.extra + 1)) : ℕ → State (P.extra + 1)
  | 0 => s
  | n + 1 => stepS P w o (go e s n) (e n)

/-- The event respects the order "look, then move" of a living particle. -/
def Legal {c : ℕ} (s : State c) (e : Silbot.Event (Fin 3)) : Prop := ∀ x, s.cfg.alive x = true →
  (e = .look x → s.pending x = none) ∧ (e = .move x → s.pending x ≠ none)

/-- Somebody is alive, and every survivor names the hole. -/
def Named (s : State (P.extra + 1)) : Prop := (∃ x, s.cfg.alive x = true) ∧
  ∀ x, s.cfg.alive x = true → candidates P w.area s.cfg x (o x) = {w.hole}

/-- The algorithm wins from `s`: in every fair legal run the survivors name the hole from some time on. -/
def Good (s : State (P.extra + 1)) : Prop := ∀ e : ℕ → Silbot.Event (Fin 3),
  (∀ n, Legal (go P w o e s n) (e n)) →
  (∀ x t, (∃ u ≥ t, e u = .look x) ∧ ∃ u ≥ t, e u = .move x) →
  ∃ t, ∀ u ≥ t, Named P w o (go P w o e s u)

variable {P w o}

theorem Good.step {s : State (P.extra + 1)} (h : Good P w o s) {a : Silbot.Event (Fin 3)}
    (ha : Legal s a) : Good P w o (stepS P w o s a) := by
  intro e he hf
  let e' : ℕ → Silbot.Event (Fin 3) := fun n => Nat.casesOn n a e
  have hs : ∀ n, go P w o e' s (n + 1) = go P w o e (stepS P w o s a) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [go, ih]; rfl
  have hl : ∀ n, Legal (go P w o e' s n) (e' n) := by
    intro n
    cases n with
    | zero => exact ha
    | succ n => rw [hs]; exact he n
  have hf' : ∀ x t, (∃ u ≥ t, e' u = .look x) ∧ ∃ u ≥ t, e' u = .move x := by
    intro x t
    obtain ⟨⟨a, h1, h2⟩, b, h3, h4⟩ := hf x t
    exact ⟨⟨a + 1, by omega, h2⟩, b + 1, by omega, h4⟩
  obtain ⟨t, ht⟩ := h e' hl hf'
  exact ⟨t, fun u hu => by rw [← hs]; exact ht (u + 1) (by omega)⟩

theorem Good.look {s : State (P.extra + 1)} (h : Good P w o s) {i : Fin 3} (hi : s.pending i = none) :
    Good P w o (stepS P w o s (.look i)) :=
  h.step (by
    intro x _
    refine ⟨fun he => ?_, nofun⟩
    obtain rfl := Silbot.Event.look.inj he
    exact hi)

theorem Good.move {s : State (P.extra + 1)} (h : Good P w o s) {i : Fin 3} {a : Decided (P.extra + 1)}
    (hi : s.pending i = some a) : Good P w o (stepS P w o s (.move i)) :=
  h.step (by
    intro x _
    refine ⟨nofun, fun he => ?_⟩
    obtain rfl := Silbot.Event.move.inj he
    rw [hi]
    exact nofun)

/-- A solver wins from every state of every admissible run. -/
theorem good_states (hS : Solves .exact P w) {r : Silbot.Run (Fin 3)} (hr : Admissible P w r) (t : ℕ) :
    Good P w r.orient (states P w r t) := by
  induction t with
  | zero =>
    intro e he hf
    have hs : ∀ n, states P w ⟨e, r.orient⟩ n = go P w r.orient e (initial P w) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [states_succ, ih]; rfl
    obtain ⟨t, h1, h2, h3⟩ := hS ⟨e, r.orient⟩
      ⟨hr.1, fun n x hx => by rw [hs] at hx ⊢; exact he n x hx, fun x t => hf x t⟩
    refine ⟨t, fun u hu => ?_⟩
    change Named P w r.orient (go P w r.orient e (initial P w) u)
    rw [← hs]
    unfold Named
    rw [h2 u hu]
    exact ⟨h1, h3⟩
  | succ t ih =>
    rw [states_succ]
    exact ih.step fun x hx => hr.2.1 t x hx

/-! ### Rounds -/

theorem three : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ∀ x, x = i ∨ x = j ∨ x = k := by decide

/-- One round: `i` and `j` look, then both move; then `k` looks and moves. -/
def cyc (i j k : Fin 3) (n : ℕ) : Silbot.Event (Fin 3) :=
  if n % 6 = 0 then .look i else if n % 6 = 1 then .look j else if n % 6 = 2 then .move i
  else if n % 6 = 3 then .move j else if n % 6 = 4 then .look k else .move k

theorem cyc_pending {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {s : State (P.extra + 1)}
    (h0 : ∀ x, s.cfg.alive x = true → s.pending x = none) (n : ℕ) (x : Fin 3)
    (hx : (go P w o (cyc i j k) s n).cfg.alive x = true) :
    (go P w o (cyc i j k) s n).pending x = none ↔ ¬ ((x = i ∧ (n % 6 = 1 ∨ n % 6 = 2)) ∨
      (x = j ∧ (n % 6 = 2 ∨ n % 6 = 3)) ∨ (x = k ∧ n % 6 = 5)) := by
  induction n with
  | zero =>
    change s.pending x = none ↔ _
    simpa using h0 x hx
  | succ n ih =>
    have hb := alive_step hx
    rw [go, phase_step hb, ih hb]
    have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases h6 with h | h | h | h | h | h
    · have h1 : (n + 1) % 6 = 1 := by omega
      rcases three hij hik hjk x with rfl | rfl | rfl <;>
        simp [cyc, h, h1, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
    · have h1 : (n + 1) % 6 = 2 := by omega
      rcases three hij hik hjk x with rfl | rfl | rfl <;>
        simp [cyc, h, h1, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
    · have h1 : (n + 1) % 6 = 3 := by omega
      rcases three hij hik hjk x with rfl | rfl | rfl <;>
        simp [cyc, h, h1, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
    · have h1 : (n + 1) % 6 = 4 := by omega
      rcases three hij hik hjk x with rfl | rfl | rfl <;>
        simp [cyc, h, h1, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
    · have h1 : (n + 1) % 6 = 5 := by omega
      rcases three hij hik hjk x with rfl | rfl | rfl <;>
        simp [cyc, h, h1, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
    · have h1 : (n + 1) % 6 = 0 := by omega
      rcases three hij hik hjk x with rfl | rfl | rfl <;>
        simp [cyc, h, h1, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]

theorem Good.cyc {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {s : State (P.extra + 1)}
    (h0 : ∀ x, s.cfg.alive x = true → s.pending x = none) (h : Good P w o s) :
    ∃ t, ∀ u ≥ t, Named P w o (go P w o (TwoColourStayers.cyc i j k) s u) := by
  refine h _ (fun n x hx => ?_) fun x t => ?_
  · rw [Ne, cyc_pending hij hik hjk h0 n x hx]
    have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases h6 with h | h | h | h | h | h <;> rcases three hij hik hjk x with rfl | rfl | rfl <;>
      simp [TwoColourStayers.cyc, h, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
  · have a0 : (6 * t) % 6 = 0 := by omega
    have a1 : (6 * t + 1) % 6 = 1 := by omega
    have a2 : (6 * t + 2) % 6 = 2 := by omega
    have a3 : (6 * t + 3) % 6 = 3 := by omega
    have a4 : (6 * t + 4) % 6 = 4 := by omega
    have a5 : (6 * t + 5) % 6 = 5 := by omega
    rcases three hij hik hjk x with rfl | rfl | rfl
    · exact ⟨⟨6 * t, by omega, by simp [TwoColourStayers.cyc]⟩,
        6 * t + 2, by omega, by simp [TwoColourStayers.cyc, a2]⟩
    · exact ⟨⟨6 * t + 1, by omega, by simp [TwoColourStayers.cyc, a1]⟩,
        6 * t + 3, by omega, by simp [TwoColourStayers.cyc, a3]⟩
    · exact ⟨⟨6 * t + 4, by omega, by simp [TwoColourStayers.cyc, a4]⟩,
        6 * t + 5, by omega, by simp [TwoColourStayers.cyc, a5]⟩

/-! ### One survivor that stays -/

/-- Only `j` is alive; it stands on `q` and has decided at most to stay. -/
structure Lone (j : Fin 3) (q : Node) {c : ℕ} (s : State c) : Prop where
  live : s.cfg.alive j = true
  only : ∀ x, s.cfg.alive x = true → x = j
  pos : s.cfg.shape j = ⟨q, none⟩
  pen : ∀ a, s.pending j = some a → a.2 = .stay

theorem Lone.step (hP : (P.rule (seesNobody _)).2 = .stay) {j : Fin 3} {q : Node}
    (ho : o j = ⟨(o j).rot, false⟩) (hq : Clear w.area q) (hb : q ≠ w.hole) {s : State (P.extra + 1)}
    (h : Lone j q s) (e : Silbot.Event (Fin 3)) : Lone j q (stepS P w o s e) := by
  cases e with
  | idle => exact h
  | look x =>
    simp only [stepS]
    split_ifs with hx
    · obtain rfl := h.only x hx.1
      refine ⟨h.live, h.only, h.pos, fun a ha => ?_⟩
      simp only [Function.update_self, Option.some.injEq] at ha
      have hl : look w.area s.cfg x (o x) = seesNobody _ := by
        rw [ho]
        exact look_unseen (fun m hm hne => absurd (h.only m hm) hne) (by rw [h.pos])
          (by rw [h.pos]; exact hq) _
      rw [← ha]
      simp only [decision, h.pos, ↓reduceIte, hl, hP, resolve]
    · exact h
  | move x =>
    simp only [stepS]
    split_ifs with hx
    · obtain rfl := h.only x hx
      cases hp : s.pending x with
      | none => exact h
      | some a =>
        have hm : mvS s.cfg x a.2 = ⟨q, none⟩ := by
          rw [h.pen a hp]; unfold mvS; simp only [h.pos]
        refine ⟨?_, fun m hm' => ?_, ?_, ?_⟩
        · simp only [actS, hm, Function.update_self]; simpa using hb
        · by_contra hne
          simp only [actS, Function.update_of_ne hne] at hm'
          exact hne (h.only m hm')
        · simp only [actS, hm, Function.update_self]
        · simp
    · exact h

/-- **A lone survivor that stays names one node**, given by its position and its rotation. -/
theorem Lone.names (hP : (P.rule (seesNobody _)).2 = .stay) {j : Fin 3} {q : Node}
    (ho : o j = ⟨(o j).rot, false⟩) (hq : Clear w.area q) (hb : q ≠ w.hole) {s : State (P.extra + 1)}
    (h : Lone j q s) (hp : s.pending j = none) (hg : Good P w o s) :
    (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _), q + Fresh.disp (o j).rot l = w.hole := by
  obtain ⟨i, k, h1, h2, h3⟩ : ∃ i k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    clear * -
    revert j; decide
  obtain ⟨t, ht⟩ := hg.cyc h1 h2 h3 fun x hx => by rw [h.only x hx]; exact hp
  have hL : ∀ n, Lone j q (go P w o (TwoColourStayers.cyc i j k) s n) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact ih.step hP ho hq hb _
  have hn := (ht t le_rfl).2 j (hL t).live
  have hl := hL t
  generalize go P w o (TwoColourStayers.cyc i j k) s t = S at hn hl
  have hv : look w.area S.cfg j (o j) = seesNobody _ := by
    rw [ho]
    exact look_unseen (fun m hm hne => absurd (hl.only m hm) hne) (by rw [hl.pos])
      (by rw [hl.pos]; exact hq) _
  unfold candidates at hn
  rw [hv, hl.pos] at hn
  refine ⟨?_, fun l hl' => ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.image_empty] at hn
    exact absurd hn.symm (Finset.singleton_ne_empty _)
  · have := Finset.mem_image_of_mem (walk (o j) q) hl'
    rw [hn, Finset.mem_singleton, ho, Fresh.walk_eq] at this
    exact this

/-! ### Two survivors -/

/-- `i` and `j` are alive and `k` is not: shapes, colours and pending decisions. -/
structure Duo (i j k : Fin 3) {c : ℕ} (s : State c) (S S' : Silbot.Shape) (u u' : Fin c)
    (b b' : Option (Decided c)) : Prop where
  ai : s.cfg.alive i = true
  aj : s.cfg.alive j = true
  ak : s.cfg.alive k = false
  si : s.cfg.shape i = S
  sj : s.cfg.shape j = S'
  ci : s.cfg.colour i = u
  cj : s.cfg.colour j = u'
  pi : s.pending i = b
  pj : s.pending j = b'

section Duo
variable {i j k : Fin 3} {s : State (P.extra + 1)} {S S' : Silbot.Shape} {u u' : Fin (P.extra + 1)}
  {b b' : Option (Decided (P.extra + 1))}

theorem Duo.swap (h : Duo i j k s S S' u u' b b') : Duo j i k s S' S u' u b' b :=
  ⟨h.aj, h.ai, h.ak, h.sj, h.si, h.cj, h.ci, h.pj, h.pi⟩

theorem Duo.look (hij : i ≠ j) (h : Duo i j k s S S' u u' none b') :
    (stepS P w o s (.look i)).cfg = s.cfg ∧ Duo i j k (stepS P w o s (.look i)) S S' u u'
      (some (decision P w.area s.cfg i (o i))) b' := by
  have e : stepS P w o s (.look i) =
      ⟨s.cfg, Function.update s.pending i (some (decision P w.area s.cfg i (o i)))⟩ := by
    simp only [stepS]; rw [ite_eq_left ⟨h.ai, h.pi⟩]
  rw [e]
  exact ⟨rfl, h.ai, h.aj, h.ak, h.si, h.sj, h.ci, h.cj, Function.update_self ..,
    (Function.update_of_ne hij.symm _ _).trans h.pj⟩

theorem Duo.move_eq {a : Decided (P.extra + 1)} (h : Duo i j k s S S' u u' (some a) b') :
    stepS P w o s (.move i) = ⟨actS s.cfg w.hole i a, Function.update s.pending i none⟩ := by
  simp only [stepS, h.ai, ↓reduceIte, h.pi]

theorem Duo.move (hij : i ≠ j) (hik : i ≠ k) {a : Decided (P.extra + 1)}
    (h : Duo i j k s S S' u u' (some a) b') {T : Silbot.Shape} (hm : mvS s.cfg i a.2 = T)
    (hT : T.head ≠ w.hole) :
    Duo i j k (stepS P w o s (.move i)) T S' (a.1.getD u) u' none b' := by
  rw [h.move_eq]
  constructor
  · simp only [actS, hm, Function.update_self]; simpa using hT
  · simp only [actS, Function.update_of_ne hij.symm]; exact h.aj
  · simp only [actS, Function.update_of_ne hik.symm]; exact h.ak
  · simp only [actS, hm, Function.update_self]
  · simp only [actS, Function.update_of_ne hij.symm]; exact h.sj
  · simp only [actS, Function.update_self, h.ci]
  · simp only [actS, Function.update_of_ne hij.symm]; exact h.cj
  · simp only [Function.update_self]
  · simp only [Function.update_of_ne hij.symm]; exact h.pj

/-- `i` dies: `j` is alone. -/
theorem Duo.die (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a : Decided (P.extra + 1)}
    (h : Duo i j k s S S' u u' (some a) b') {T : Silbot.Shape} (hm : mvS s.cfg i a.2 = T)
    (hT : T.head = w.hole) : (stepS P w o s (.move i)).cfg.alive j = true ∧
      (∀ x, (stepS P w o s (.move i)).cfg.alive x = true → x = j) ∧
      (stepS P w o s (.move i)).cfg.shape j = S' ∧ (stepS P w o s (.move i)).pending j = b' := by
  rw [h.move_eq]
  refine ⟨?_, fun x hx => ?_, ?_, ?_⟩
  · simp only [actS, Function.update_of_ne hij.symm]; exact h.aj
  · rcases three hij hik hjk x with rfl | rfl | rfl
    · simp [actS, hm, hT] at hx
    · rfl
    · simp only [actS, Function.update_of_ne hik.symm] at hx
      rw [h.ak] at hx; exact nomatch hx
  · simp only [actS, Function.update_of_ne hij.symm]; exact h.sj
  · simp only [Function.update_of_ne hij.symm]; exact h.pj

variable {p q x : Node} {t' : Option Node}

theorem Duo.mv_go (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h : Duo i j k s ⟨p, none⟩ ⟨q, t'⟩ u u' b b')
    (hx : ∃ d, x = p + dirVec d) (hpq : p ≠ q) (hn : ¬ (q = x ∧ t' = some p)) :
    mvS s.cfg i (.toward x) = ⟨p, some x⟩ := by
  have hu : ¬ Used s.cfg p x := by
    rintro ⟨m, hm, he⟩
    rcases three hij hik hjk m with rfl | rfl | rfl
    · rw [h.si] at he; rcases he with he | he <;> exact nomatch he.2
    · rw [h.sj] at he
      rcases he with he | he
      · exact hpq he.1.symm
      · exact hn he
    · rw [h.ak] at hm; exact nomatch hm
  unfold mvS
  simp only [h.si]
  rw [ite_eq_left ⟨hx, hu⟩]

theorem Duo.mv_in (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h : Duo i j k s ⟨p, some x⟩ ⟨q, t'⟩ u u' b b')
    (h1 : p ≠ x) (h2 : q ≠ x) (a : Silbot.Decision) : mvS s.cfg i a = ⟨x, none⟩ := by
  have hf : ¬ Full s.cfg x := by
    rintro ⟨m, hm, he⟩
    rcases three hij hik hjk m with rfl | rfl | rfl
    · rw [h.si] at he; exact h1 he
    · rw [h.sj] at he; exact h2 he
    · rw [h.ak] at hm; exact nomatch hm
  unfold mvS
  simp only [h.si, hf, ↓reduceIte]

theorem Duo.mv_stay (h : Duo i j k s ⟨p, none⟩ S' u u' b b') : mvS s.cfg i .stay = ⟨p, none⟩ := by
  unfold mvS; simp only [h.si]

theorem Duo.committed (h : Duo i j k s ⟨p, some x⟩ S' u u' b b') (A : Area) (f : LocalOrientation) :
    decision P A s.cfg i f = (none, .stay) := by
  unfold decision; rw [h.si]; simp

/-- **Two symmetric tests lose.** Both survivors are about to expand, `i` into the hole and `j` toward
another node `x`. If the adversary lets both go, `j` ends alone on `x`; if it lets only `i` go, `j` ends
alone on `q`. A lone survivor that stays cannot name the hole from both nodes. -/
theorem Duo.no_test (hP : (P.rule (seesNobody _)).2 = .stay) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ho : o j = ⟨(o j).rot, false⟩) (hg : Good P w o s)
    (h : Duo i j k s ⟨p, none⟩ ⟨q, none⟩ u u' none none) {c₁ c₂ : Option (Fin (P.extra + 1))}
    (h1 : decision P w.area s.cfg i (o i) = (c₁, .toward w.hole))
    (h2 : decision P w.area s.cfg j (o j) = (c₂, .toward x)) (hb : ∃ d, w.hole = p + dirVec d)
    (hx : ∃ d, x = q + dirVec d) (hpq : p ≠ q) (hq : q ≠ w.hole) (hxb : x ≠ w.hole)
    (cq : Clear w.area q) (cx : Clear w.area x) : False := by
  have nb : ∀ {y z : Node}, (∃ d, z = y + dirVec d) → y ≠ z := by
    rintro y _ ⟨d, rfl⟩ he
    exact Fresh.dirVec_ne d (by simpa using he.symm)
  -- only `i` acts
  have B : (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), q + Fresh.disp (o j).rot l = w.hole := by
    obtain ⟨-, d1⟩ := h.look (w := w) (o := o) hij
    have g1 := hg.look h.pi
    rw [h1] at d1
    have d2 := d1.move (w := w) (o := o) hij hik (d1.mv_go hij hik hjk hb hpq (fun h => nomatch h.2)) (nb hb)
    have g2 := g1.move d1.pi
    obtain ⟨-, d3⟩ := d2.look (w := w) (o := o) hij
    have g3 := g2.look d2.pi
    obtain ⟨e1, e2, e3, e4⟩ := d3.die (w := w) (o := o) hij hik hjk (d3.mv_in hij hik hjk (nb hb) hq _) rfl
    exact Lone.names hP ho cq hq ⟨e1, e2, e3, fun a ha => by rw [e4] at ha; exact nomatch ha⟩ e4
      (g3.move d3.pi)
  -- both act
  have A : (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), x + Fresh.disp (o j).rot l = w.hole := by
    obtain ⟨f1, d1⟩ := h.look (w := w) (o := o) hij
    have g1 := hg.look h.pi
    rw [h1] at d1
    obtain ⟨-, d2⟩ := d1.swap.look (w := w) (o := o) hij.symm
    have g2 := g1.look d1.pj
    rw [f1, h2] at d2
    have d2 := d2.swap
    have d3 := d2.move (w := w) (o := o) hij hik (d2.mv_go hij hik hjk hb hpq (fun h => nomatch h.2)) (nb hb)
    have g3 := g2.move d2.pi
    have d4 := d3.swap.move (w := w) (o := o) hij.symm hjk (d3.swap.mv_go hij.symm hjk hik hx hpq.symm
      (fun h => hq (Option.some.inj h.2).symm)) hq
    have g4 := g3.move d3.pj
    have d4 := d4.swap
    have c1 := d4.committed w.area (o i)
    have c2 := d4.swap.committed w.area (o j)
    obtain ⟨f5, d5⟩ := d4.look (w := w) (o := o) hij
    have g5 := g4.look d4.pi
    obtain ⟨-, d6⟩ := d5.swap.look (w := w) (o := o) hij.symm
    have g6 := g5.look d5.pj
    rw [f5, c2] at d6
    rw [c1] at d6
    have d6 := d6.swap
    obtain ⟨e1, e2, e3, e4⟩ := d6.die (w := w) (o := o) hij hik hjk (d6.mv_in hij hik hjk (nb hb) hq _) rfl
    have g7 := g6.move d6.pi
    have g8 := g7.move e4
    generalize stepS P w o _ (.move i) = z at e1 e2 e3 e4 g8
    have hm : mvS z.cfg j .stay = ⟨x, none⟩ := by
      have hf : ¬ Full z.cfg x := by
        rintro ⟨m, hm, he⟩
        rw [e2 m hm, e3] at he
        exact nb hx he
      unfold mvS
      simp only [e3, hf, ↓reduceIte]
    have hz : stepS P w o z (.move j) = ⟨actS z.cfg w.hole j (none, .stay), Function.update z.pending j none⟩ := by
      simp only [stepS, e1, ↓reduceIte, e4]
    rw [hz] at g8
    refine Lone.names hP ho cx hxb ⟨?_, fun m hm' => ?_, ?_, fun a ha => ?_⟩ ?_ g8
    · simp only [actS, hm, Function.update_self]; simpa using hxb
    · by_contra hne
      simp only [actS, Function.update_of_ne hne] at hm'
      exact hne (e2 m hm')
    · simp only [actS, hm, Function.update_self]
    · simp only [Function.update_self] at ha; exact nomatch ha
    · simp only [Function.update_self]
  obtain ⟨l, hl⟩ := B.1
  exact nb hx (add_right_cancel ((B.2 l hl).trans (A.2 l hl).symm))

end Duo

end Game

/-! ## Two survivors in opposite frames -/

/-- **Clash**: in some configuration with exactly two living particles, both contracted and of the same
colour, one of them decides to expand toward the node of the other one, or toward the node in the middle
between them. -/
def Clashes (P : Algo) : Prop := ∃ (A : Area) (s : Config (P.extra + 1)) (i j : Fin 3) (ρ : ZMod 6)
  (p q x : Node), p ≠ q ∧ s.alive i = true ∧ s.alive j = true ∧ (∀ m, s.alive m = true → m = i ∨ m = j) ∧
  s.shape i = ⟨p, none⟩ ∧ s.shape j = ⟨q, none⟩ ∧ s.colour i = s.colour j ∧
  (decision P A s i ⟨ρ, false⟩).2 = .toward x ∧ (x = q ∨ x + x = p + q)

section Mirror
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {i j k : Fin 3} {σ : Node}

/-- The state is symmetric under the half-turn `x ↦ σ - x`, which exchanges `i` and `j`; nobody is on
the hole or about to enter it. -/
structure Sym (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (i j k : Fin 3) (σ : Node)
    (s : State (P.extra + 1)) : Prop where
  good : Good P w o s
  sound : Sound s.cfg
  duo : ∃ p t u, Duo i j k s ⟨p, t⟩ ⟨σ - p, t.map (σ - ·)⟩ u u none none ∧ p + p ≠ σ ∧ p ≠ w.hole ∧
    σ - p ≠ w.hole ∧ ∀ x, t = some x → (∃ d, x = p + dirVec d) ∧ x ≠ w.hole ∧ σ - x ≠ w.hole ∧
      x + x ≠ σ ∧ x ≠ σ - p

theorem Sym.twin (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {s : State (P.extra + 1)}
    {p : Node} {t : Option Node} {u : Fin (P.extra + 1)} {b b' : Option (Decided (P.extra + 1))}
    (h : Duo i j k s ⟨p, t⟩ ⟨σ - p, t.map (σ - ·)⟩ u u b b') : TwinC (halfTurn σ i j) s.cfg s.cfg := by
  have pk : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm
  intro x
  change s.cfg.alive (Equiv.swap i j x) = _ ∧ (_ → s.cfg.shape (Equiv.swap i j x) = _ ∧
    s.cfg.colour (Equiv.swap i j x) = _)
  rcases three hij hik hjk x with rfl | rfl | rfl
  · rw [Equiv.swap_apply_left, h.ai, h.aj, h.si, h.sj, h.ci, h.cj]
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rw [Equiv.swap_apply_right, h.ai, h.aj, h.si, h.sj, h.ci, h.cj]
    refine ⟨rfl, fun _ => ⟨?_, rfl⟩⟩
    cases t <;> simp [Motion.sh, halfTurn]
  · rw [pk, h.ak]
    exact ⟨rfl, fun h => nomatch h⟩

theorem inN2_of_toward (hP : (P.rule (seesNobody _)).2 = .stay) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {s : State (P.extra + 1)} {p q x : Node} {u u' : Fin (P.extra + 1)}
    {b b' : Option (Decided (P.extra + 1))} (h : Duo i j k s ⟨p, none⟩ ⟨q, none⟩ u u' b b')
    (ho : o i = ⟨(o i).rot, false⟩) (hc : Clear w.area p) {c : Option (Fin (P.extra + 1))}
    (hd : decision P w.area s.cfg i (o i) = (c, .toward x)) : InN2 p q := by
  by_contra hn
  have hl : look w.area s.cfg i (o i) = seesNobody _ := by
    rw [ho]
    refine look_unseen (fun m hm hne => ?_) (by rw [h.si]) (by rw [h.si]; exact hc) _
    rcases three hij hik hjk m with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [h.si, h.sj]; exact hn
    · rw [h.ak] at hm; exact nomatch hm
  have := congrArg Prod.snd hd
  simp only [decision, h.si, ↓reduceIte, hl, hP, resolve] at this
  exact nomatch this

theorem Sym.round (hP : (P.rule (seesNobody _)).2 = .stay) (hC : ¬ Clashes P)
    (hd : ∀ x, Fresh.Box 6 (x - w.hole) → w.area.Has x) (hA : ∀ x, w.area.Has (σ - x) ↔ w.area.Has x)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (oi : o i = ⟨(o i).rot, false⟩)
    (oj : o j = ⟨(o i).rot + 3, false⟩) {s : State (P.extra + 1)} (h : Sym P w o i j k σ s) :
    Sym P w o i j k σ (stepS P w o (stepS P w o (stepS P w o (stepS P w o (stepS P w o (stepS P w o s
      (.look i)) (.look j)) (.move i)) (.move j)) (.look k)) (.move k)) := by
  obtain ⟨hg, hs, p, t, u, hD, h1, h2, h3, h4⟩ := h
  have hpq : p ≠ σ - p := fun he => h1 (eq_sub_iff_add_eq.1 he)
  have oj' : o j = ⟨(o j).rot, false⟩ := by rw [oj]
  have dk : ∀ {z : State (P.extra + 1)}, z.cfg.alive k = false →
      stepS P w o (stepS P w o z (.look k)) (.move k) = z := by
    intro z hz
    have : stepS P w o z (.look k) = z := by simp [stepS, hz]
    rw [this]; simp [stepS, hz]
  have hsnd : ∀ {z : State (P.extra + 1)}, Sound z.cfg → ∀ e, Sound (stepS P w o z e).cfg :=
    fun hz e => hz.step e
  have hde : decision P w.area s.cfg j (o j) = ((decision P w.area s.cfg i (o i)).1,
      (halfTurn σ i j).de (decision P w.area s.cfg i (o i)).2) := by
    have := decision_twin (g := halfTurn σ i j) hA hs hs (Sym.twin hij hik hjk hD) hD.ai (o i).rot
    rw [← oi] at this
    rw [oj, ← this]
    congr 1
    exact (Equiv.swap_apply_left i j).symm
  obtain ⟨f1, d1⟩ := hD.look (w := w) (o := o) hij
  have g1 := hg.look hD.pi
  obtain ⟨-, d2⟩ := d1.swap.look (w := w) (o := o) hij.symm
  have g2 := g1.look d1.pj
  rw [f1, hde] at d2
  have d2 := d2.swap
  have s4 := hsnd (hsnd (hsnd (hsnd hs (.look i)) (.look j)) (.move i)) (.move j)
  obtain ⟨c, a, hca⟩ : ∃ c a, decision P w.area s.cfg i (o i) = (c, a) := ⟨_, _, rfl⟩
  rw [hca] at d2 hde
  cases t with
  | some x =>
    obtain ⟨⟨d, hx⟩, x1, x2, x3, x4⟩ := h4 x rfl
    have hc := hD.committed w.area (o i)
    rw [hca] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    have px : p ≠ x := fun he => Fresh.dirVec_ne d (by rw [← he] at hx; simpa using hx.symm)
    have d3 := d2.move (w := w) (o := o) hij hik (d2.mv_in hij hik hjk px x4.symm _) x1
    have g3 := g2.move d2.pi
    have d4 := d3.swap.move (w := w) (o := o) hij.symm hjk
      (d3.swap.mv_in hij.symm hjk hik (fun he => px (sub_right_injective he))
        (fun he => x3 (eq_sub_iff_add_eq.1 he)) _) x2
    have g4 := g3.move d3.pj
    rw [dk d4.ak]
    exact ⟨g4, s4, x, none, u, d4.swap, x3, x1, x2, fun _ h => nomatch h⟩
  | none =>
    cases a with
    | stay =>
      have d3 := d2.move (w := w) (o := o) hij hik d2.mv_stay h2
      have g3 := g2.move d2.pi
      have d4 := d3.swap.move (w := w) (o := o) hij.symm hjk d3.swap.mv_stay h3
      have g4 := g3.move d3.pj
      rw [dk d4.ak]
      exact ⟨g4, s4, p, none, c.getD u, d4.swap, h1, h2, h3, fun _ h => nomatch h⟩
    | toward x =>
      have hde' : decision P w.area s.cfg j (o j) = (c, .toward (σ - x)) := hde
      have hx : ∃ d, x = p + dirVec d := by
        have := toward_next (congrArg Prod.snd hca); rwa [hD.si] at this
      have hx' : ∃ d, σ - x = σ - p + dirVec d := by
        have := toward_next (congrArg Prod.snd hde'); rwa [hD.sj] at this
      have hcl : x ≠ σ - p ∧ x + x ≠ σ := by
        have hn : ¬ (x = σ - p ∨ x + x = p + (σ - p)) := fun hh => hC ⟨w.area, s.cfg, i, j, (o i).rot, p,
          σ - p, x, hpq, hD.ai, hD.aj, fun m hm => (three hij hik hjk m).imp id fun h => h.resolve_right
            (by rintro rfl; rw [hD.ak] at hm; exact nomatch hm), hD.si, hD.sj, hD.ci.trans hD.cj.symm,
          by rw [← oi, hca], hh⟩
        rw [add_sub_cancel] at hn
        exact not_or.1 hn
      have clr : ∀ y, Fresh.Box 4 (y - w.hole) → Clear w.area y := by
        intro y hy v hv
        apply hd
        simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hy hv ⊢
        omega
      obtain ⟨d, hxd⟩ := hx
      obtain ⟨d', hxd'⟩ := hx'
      have bd := dirVec_box d
      have bd' := dirVec_box d'
      have x1 : x ≠ w.hole := by
        intro he
        have cp : Clear w.area p := clr p (by
          rw [← he, hxd]
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd ⊢; omega)
        have hb := inN2_box (inN2_of_toward hP hij hik hjk hD oi cp hca)
        refine hD.no_test hP hij hik hjk oj' hg (he ▸ hca) hde' ⟨d, he ▸ hxd⟩ ⟨d', hxd'⟩ hpq h3
          (fun h' => hcl.2 ?_) (clr _ ?_) (clr _ ?_)
        · rw [← he] at h'; exact eq_sub_iff_add_eq.1 h'.symm
        · rw [← he, hxd]
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd hb ⊢; omega
        · rw [hxd', ← he, hxd]
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd bd' hb ⊢; omega
      have x2 : σ - x ≠ w.hole := by
        intro he
        have cq : Clear w.area (σ - p) := clr _ (by
          rw [← he, hxd']
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd' ⊢; omega)
        have hb := inN2_box (inN2_of_toward hP hij.symm hjk hik hD.swap oj' cq hde')
        refine hD.swap.no_test hP hij.symm hjk hik oi hg (he ▸ hde') hca ⟨d', he ▸ hxd'⟩ ⟨d, hxd⟩ hpq.symm h2
          x1 (clr _ ?_) (clr _ ?_)
        · rw [← he, hxd']
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd' hb ⊢; omega
        · rw [← he, hxd', hxd]
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd bd' hb ⊢; omega
      have d3 := d2.move (w := w) (o := o) hij hik
        (d2.mv_go hij hik hjk ⟨d, hxd⟩ hpq (fun h => nomatch h.2)) h2
      have g3 := g2.move d2.pi
      have d4 := d3.swap.move (w := w) (o := o) hij.symm hjk
        (d3.swap.mv_go hij.symm hjk hik ⟨d', hxd'⟩ hpq.symm (fun h => hcl.1 (Option.some.inj h.2))) h3
      have g4 := g3.move d3.pj
      rw [dk d4.ak]
      exact ⟨g4, s4, p, some x, c.getD u, d4.swap, h1, h2, h3, fun y hy => by
        cases hy; exact ⟨⟨d, hxd⟩, x1, x2, hcl.2, hcl.1⟩⟩

/-- From a symmetric state the algorithm does not win. -/
theorem Sym.false (hP : (P.rule (seesNobody _)).2 = .stay) (hC : ¬ Clashes P)
    (hd : ∀ x, Fresh.Box 6 (x - w.hole) → w.area.Has x) (hA : ∀ x, w.area.Has (σ - x) ↔ w.area.Has x)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (oi : o i = ⟨(o i).rot, false⟩)
    (oj : o j = ⟨(o i).rot + 3, false⟩) (hb : w.hole + w.hole ≠ σ) {s : State (P.extra + 1)}
    (h : Sym P w o i j k σ s) : False := by
  have h0 : ∀ x, s.cfg.alive x = true → s.pending x = none := by
    obtain ⟨-, -, p, t, u, hD, -⟩ := h
    intro x hx
    rcases three hij hik hjk x with rfl | rfl | rfl
    · exact hD.pi
    · exact hD.pj
    · rw [hD.ak] at hx; exact nomatch hx
  obtain ⟨T, hT⟩ := h.good.cyc hij hik hjk h0
  have hZ : ∀ m, Sym P w o i j k σ (go P w o (cyc i j k) s (6 * m)) := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih =>
      have := ih.round hP hC hd hA hij hik hjk oi oj
      have e0 : cyc i j k (6 * m) = .look i := by simp [cyc]
      have e1 : cyc i j k (6 * m + 1) = .look j := by simp [cyc, show (6 * m + 1) % 6 = 1 by omega]
      have e2 : cyc i j k (6 * m + 2) = .move i := by simp [cyc, show (6 * m + 2) % 6 = 2 by omega]
      have e3 : cyc i j k (6 * m + 3) = .move j := by simp [cyc, show (6 * m + 3) % 6 = 3 by omega]
      have e4 : cyc i j k (6 * m + 4) = .look k := by simp [cyc, show (6 * m + 4) % 6 = 4 by omega]
      have e5 : cyc i j k (6 * m + 5) = .move k := by simp [cyc, show (6 * m + 5) % 6 = 5 by omega]
      rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5] at this
      exact this
  have hN := hT (6 * T) (by omega)
  obtain ⟨-, hs, p, t, u, hD, -⟩ := hZ T
  generalize go P w o (cyc i j k) s (6 * T) = z at hN hs hD
  have n1 := hN.2 i hD.ai
  have n2 := hN.2 j hD.aj
  have := candidates_twin (P := P) (g := halfTurn σ i j) hA hs hs (Sym.twin hij hik hjk hD) hD.ai (o i).rot
  rw [← oi, n1, Finset.image_singleton, show (halfTurn σ i j).π i = j from Equiv.swap_apply_left i j,
    show (halfTurn σ i j).τ = 3 from rfl, ← oj, n2] at this
  have : w.hole = σ - w.hole := Finset.singleton_injective this
  exact hb (eq_sub_iff_add_eq.1 this)

end Mirror

end TwoColourStayers

/-! ## The survivors of a solver, hole far from the boundary -/

/-- Particles `i` and `j` are the survivors of a run that is solved from `t` on, in an admitted world
whose hole is at least `R` away from the boundary. -/
structure TwoColourStayers.Final (P : Algo) (R : ℕ) (w : World) (r : Silbot.Run (Fin 3)) (t : ℕ)
    (i j k : Fin 3) : Prop where
  admitted : w.Admitted
  run : Admissible P w r
  deep : ∀ x, Fresh.Box R (x - w.hole) → w.area.Has x
  solved : SolvedFrom .exact P w r t
  distinct : i ≠ j ∧ i ≠ k ∧ j ≠ k
  live : (states P w r t).cfg.alive i = true ∧ (states P w r t).cfg.alive j = true
  dead : (states P w r t).cfg.alive k = false

/-- **A survivor that sees nobody** is contracted, and the hole is at one fixed displacement from it, in
its own frame. The path `l` depends on the algorithm only. This covers a lone survivor, and two survivors
that do not see each other. Any number of colours. -/
theorem twoColourStayers_unseen (P : Algo) : ∃ (R : ℕ) (l : List (ZMod 6)), ∀ w : World,
    (∀ x, Fresh.Box R (x - w.hole) → w.area.Has x) → ∀ r, Admissible P w r → ∀ t,
    SolvedFrom .exact P w r t → ∀ i, (states P w r t).cfg.alive i = true →
    (∀ j, (states P w r t).cfg.alive j = true → j ≠ i →
      ¬ InN2 ((states P w r t).cfg.shape i).head ((states P w r t).cfg.shape j).head) →
    w.start.Injective → ((states P w r t).cfg.shape i).tail = none ∧
      w.hole = ((states P w r t).cfg.shape i).head + Fresh.disp (r.orient i).rot l := by
  open TwoColourStayers TwoColourExact in
  obtain ⟨R, hR⟩ := out_bound P
  obtain ⟨l, hl⟩ : ∃ l, (P.out (seesNobody _)).Nonempty → l ∈ P.out (seesNobody _) := by
    by_cases h : (P.out (seesNobody (P.extra + 1))).Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  refine ⟨R + 2, l, fun w hd r hr t h i hi hun hw => ?_⟩
  have hs := sound_states (P := P) hw r t
  have ho : r.orient i = ⟨(r.orient i).rot, false⟩ := by rw [← hr.1 i]
  have hn : candidates P w.area _ i (r.orient i) = {w.hole} := h.2.2 i hi
  rw [ho] at hn
  have hc := clear_of_named hR hd hn
  have ht : ((states P w r t).cfg.shape i).tail = none := by
    cases ht : ((states P w r t).cfg.shape i).tail with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨j, hj, he⟩ := rest_blocked hr h hi ht
      obtain ⟨d, hx⟩ := hs.next i x ht
      have hne : x ≠ ((states P w r t).cfg.shape i).head := fun h =>
        Fresh.dirVec_ne d (by rw [hx] at h; simpa using h)
      refine hun j hj (by rintro rfl; exact hne he.symm) ⟨by rw [he]; exact hne, d, Or.inl (by rw [he, hx])⟩
  refine ⟨ht, ?_⟩
  unfold candidates at hn
  rw [look_unseen hun ht hc] at hn
  have hne : (P.out (seesNobody _)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.image_empty] at hn
    exact absurd hn.symm (Finset.singleton_ne_empty _)
  have := Finset.mem_image_of_mem (walk ⟨(r.orient i).rot, false⟩ ((states P w r t).cfg.shape i).head)
    (hl hne)
  rw [hn, Finset.mem_singleton, Fresh.walk_eq] at this
  exact this.symm

/-- **With equal rotations two survivors see each other.** Any number of colours. -/
theorem twoColourStayers_in_sight (P : Algo) : ∃ R : ℕ, ∀ w r t i j k,
    TwoColourStayers.Final P R w r t i j k → (r.orient i).rot = (r.orient j).rot →
    InN2 ((states P w r t).cfg.shape i).head ((states P w r t).cfg.shape j).head := by
  obtain ⟨R, l, h⟩ := twoColourStayers_unseen P
  refine ⟨R, fun w r t i j k hF ho => ?_⟩
  by_contra hn
  obtain ⟨hij, hik, hjk⟩ := hF.distinct
  have sym : ∀ {u v : Node}, InN2 v u → InN2 u v := by
    rintro u v ⟨hne, d, rfl | ⟨e, rfl⟩⟩
    · exact ⟨hne.symm, d + 3, Or.inl (by rw [dirVec_add_three]; abel)⟩
    · exact ⟨hne.symm, d + 3, Or.inr ⟨e + 3, by rw [dirVec_add_three, dirVec_add_three]; abel⟩⟩
  have h1 := (h w hF.deep r hF.run t hF.solved i hF.live.1 (fun m hm hne => ?_) hF.admitted.distinct).2
  · have h2 := (h w hF.deep r hF.run t hF.solved j hF.live.2 (fun m hm hne => ?_) hF.admitted.distinct).2
    · rw [ho] at h1
      exact hij ((TwoColourExact.sound_states hF.admitted.distinct r t).apart i j hF.live.1 hF.live.2
        (add_right_cancel (h1.symm.trans h2)))
    · rcases TwoColourStayers.three hij hik hjk m with rfl | rfl | rfl
      · exact fun h' => hn (sym h')
      · exact absurd rfl hne
      · rw [hF.dead] at hm; exact nomatch hm
  · rcases TwoColourStayers.three hij hik hjk m with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hn
    · rw [hF.dead] at hm; exact nomatch hm

/-- **The placement of two survivors and the colour of one of them determine the hole.** The two pairs of
survivors are translates of each other, `j` has the same rotation in both runs, and `i` the same colour.
Then the holes are translates too. The areas may differ. Any number of colours. -/
theorem twoColourStayers_one_colour (P : Algo) : ∃ R : ℕ, ∀ w w' r r' t t' i j k,
    TwoColourStayers.Final P R w r t i j k → TwoColourStayers.Final P R w' r' t' i j k → ∀ v : Node,
    (states P w' r' t').cfg.shape i = (TwoColourStayers.shift v).sh ((states P w r t).cfg.shape i) →
    (states P w' r' t').cfg.shape j = (TwoColourStayers.shift v).sh ((states P w r t).cfg.shape j) →
    (r'.orient j).rot = (r.orient j).rot →
    (states P w' r' t').cfg.colour i = (states P w r t).cfg.colour i → w'.hole = w.hole + v := by
  obtain ⟨R, hR⟩ := TwoColourExact.out_bound P
  refine ⟨R + 2, fun w w' r r' t t' i j k hF hF' v hi hj ho hc => ?_⟩
  obtain ⟨hij, hik, hjk⟩ := hF.distinct
  have h3 := TwoColourStayers.three hij hik hjk
  refine TwoColourStayers.named_motion (g := TwoColourStayers.shift v) hR hF.deep hF'.deep
    hF.admitted.distinct hF'.admitted.distinct hF.run hF.solved hF'.solved hF.live.2 (fun m => ?_)
    (fun m hm => ?_) (fun m hne hm => ?_) ?_
  · change (states P w' r' t').cfg.alive m = _
    rcases h3 m with rfl | rfl | rfl
    · rw [hF.live.1, hF'.live.1]
    · rw [hF.live.2, hF'.live.2]
    · rw [hF.dead, hF'.dead]
  · change (states P w' r' t').cfg.shape m = _
    rcases h3 m with rfl | rfl | rfl
    · exact hi
    · exact hj
    · rw [hF.dead] at hm; exact nomatch hm
  · change (states P w' r' t').cfg.colour m = _
    rcases h3 m with rfl | rfl | rfl
    · exact hc
    · exact absurd rfl hne
    · rw [hF.dead] at hm; exact nomatch hm
  · change r'.orient j = ⟨(r.orient j).rot + 0, false⟩
    rw [add_zero, ← ho, ← hF'.run.1 j]

/-- **One placement of two survivors stands for at most as many holes as there are colours.** Among
`colours + 1` solved runs whose survivors are translates of each other, with equal rotations of `j`, two
have the hole at the same displacement from `j`. For two colours: at most two holes for each placement. -/
theorem twoColourStayers_few_holes (P : Algo) : ∃ R : ℕ, ∀ (w : Fin (P.colours + 1) → World)
    (r : Fin (P.colours + 1) → Silbot.Run (Fin 3)) (t : Fin (P.colours + 1) → ℕ) (i j k : Fin 3),
    (∀ n, TwoColourStayers.Final P R (w n) (r n) (t n) i j k) →
    (∀ m n, ∃ v : Node, (states P (w n) (r n) (t n)).cfg.shape i =
        (TwoColourStayers.shift v).sh ((states P (w m) (r m) (t m)).cfg.shape i) ∧
      (states P (w n) (r n) (t n)).cfg.shape j =
        (TwoColourStayers.shift v).sh ((states P (w m) (r m) (t m)).cfg.shape j)) →
    (∀ m n, ((r n).orient j).rot = ((r m).orient j).rot) →
    ∃ m n, m ≠ n ∧ (w m).hole - ((states P (w m) (r m) (t m)).cfg.shape j).head =
      (w n).hole - ((states P (w n) (r n) (t n)).cfg.shape j).head := by
  obtain ⟨R, h⟩ := twoColourStayers_one_colour P
  refine ⟨R, fun w r t i j k hF hS hO => ?_⟩
  obtain ⟨m, n, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n => (states P (w n) (r n) (t n)).cfg.colour i) (by
      rw [Fintype.card_fin, Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨v, h1, h2⟩ := hS m n
  refine ⟨m, n, hne, ?_⟩
  rw [h _ _ _ _ _ _ i j k (hF m) (hF n) v h1 h2 (hO m n) he.symm, h2]
  change _ = _ - (_ + v)
  abel

/-- **Survivors of equal colour in opposite frames name their midpoint**, if they are contracted. The area
need not be symmetric. Any number of colours. -/
theorem twoColourStayers_equal_midpoint (P : Algo) : ∃ R : ℕ, ∀ w r t i j k,
    TwoColourStayers.Final P R w r t i j k → (r.orient j).rot = (r.orient i).rot + 3 → ∀ p q : Node,
    (states P w r t).cfg.shape i = ⟨p, none⟩ → (states P w r t).cfg.shape j = ⟨q, none⟩ →
    (states P w r t).cfg.colour i = (states P w r t).cfg.colour j → w.hole + w.hole = p + q := by
  obtain ⟨R, hR⟩ := TwoColourExact.out_bound P
  refine ⟨R + 2, fun w r t i j k hF ho p q hp hq hc => ?_⟩
  obtain ⟨hij, hik, hjk⟩ := hF.distinct
  have tw : TwoColourExact.TwinC (TwoColourExact.halfTurn (p + q) i j) (states P w r t).cfg
      (states P w r t).cfg :=
    TwoColourStayers.Sym.twin (p := p) (t := none) (b := (states P w r t).pending i)
      (b' := (states P w r t).pending j) hij hik hjk
      ⟨hF.live.1, hF.live.2, hF.dead, hp, by rw [hq, add_sub_cancel_left]; rfl, hc, rfl, rfl, rfl⟩
  have := TwoColourStayers.named_motion (g := TwoColourExact.halfTurn (p + q) i j) hR hF.deep hF.deep
    hF.admitted.distinct hF.admitted.distinct hF.run hF.solved hF.solved hF.live.1 (fun m => (tw m).1)
    (fun m hm => ((tw m).2 hm).1) (fun m _ hm => ((tw m).2 hm).2) (by
      change r.orient (Equiv.swap i j i) = _
      rw [Equiv.swap_apply_left]
      have hj : r.orient j = ⟨(r.orient j).rot, false⟩ := by rw [← hF.run.1 j]
      exact hj.trans (by rw [ho]; rfl))
  exact eq_sub_iff_add_eq.1 (show w.hole = p + q - w.hole from this)

/-! ## The mirror lemma for stayers without a clash -/

/-- **The mirror lemma for stayers that do not clash**, any number of colours. A particle that sees nobody
stays, and two particles of equal colour never go for each other or for the node between them. Then two
contracted survivors of equal colour in opposite frames can only solve the instance if the hole is their
midpoint, although they may go on searching and one more particle may die. -/
theorem twoColourStayers_mirror (P : Algo) (hP : (P.rule (TwoColourExact.seesNobody _)).2 = .stay)
    (hC : ¬ TwoColourStayers.Clashes P) (w : World) (hw : w.Admitted) (hS : Solves .exact P w)
    (hd : ∀ x, Fresh.Box 6 (x - w.hole) → w.area.Has x) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {p q : Node} (hA : ∀ x, w.area.Has (p + q - x) ↔ w.area.Has x)
    {r : Silbot.Run (Fin 3)} (hr : Admissible P w r) (ho : (r.orient j).rot = (r.orient i).rot + 3) {t : ℕ}
    (hk : (states P w r t).cfg.alive k = false) (hi : (states P w r t).cfg.alive i = true)
    (hj : (states P w r t).cfg.alive j = true) (hp : (states P w r t).cfg.shape i = ⟨p, none⟩)
    (hq : (states P w r t).cfg.shape j = ⟨q, none⟩)
    (hc : (states P w r t).cfg.colour i = (states P w r t).cfg.colour j)
    (h1 : (states P w r t).pending i = none) (h2 : (states P w r t).pending j = none)
    (hpb : p ≠ w.hole) (hqb : q ≠ w.hole) : w.hole + w.hole = p + q := by
  by_contra hb
  have oi : r.orient i = ⟨(r.orient i).rot, false⟩ := by rw [← hr.1 i]
  have oj : r.orient j = ⟨(r.orient i).rot + 3, false⟩ := by rw [← ho, ← hr.1 j]
  have hs := TwoColourExact.sound_states (P := P) hw.distinct r t
  have hpq : p ≠ q := fun he => hij (hs.apart i j hi hj (by rw [hp, hq, he]))
  have eq : p + q - p = q := add_sub_cancel_left p q
  refine TwoColourStayers.Sym.false (k := k) (σ := p + q) hP hC hd hA hij hik hjk oi oj hb
    ⟨TwoColourStayers.good_states hS hr t, hs, p, none, (states P w r t).cfg.colour i,
      ⟨hi, hj, hk, hp, by rw [hq, eq]; rfl, rfl, hc.symm, h1, h2⟩, fun he => hpq (add_left_cancel he), hpb,
      by rw [eq]; exact hqb, fun _ h => nomatch h⟩

/-- **Hasty stayers without a clash fail**, with any number of colours. -/
theorem twoColourStayers_hasty_fails (P : Algo) (hP : (P.rule (TwoColourExact.seesNobody _)).2 = .stay)
    (hC : ¬ TwoColourStayers.Clashes P) (hH : TwoColourWalkers.Hasty P) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  open TwoColourWalkers TwoColourExact in
  by_contra hcon
  push Not at hcon
  obtain ⟨w, i, ρ, x, hw, hcl, hd, hf⟩ := hH
  obtain ⟨j, k, hjk, hij, hik⟩ : ∃ j k, j ≠ k ∧ i ≠ j ∧ i ≠ k := by
    clear * -
    revert i; decide
  have three := TwoColourStayers.three hij hik hjk
  obtain ⟨m0, b0⟩ := in_box (w.start i)
  obtain ⟨m1, b1⟩ := in_box (w.start j)
  obtain ⟨m2, b2⟩ := in_box (w.start k)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m, Fresh.Box M (w.start m) := by
    refine ⟨m0 + m1 + m2, fun m => ?_⟩
    rcases three m with rfl | rfl | rfl
    · exact b0.mono (by push_cast; omega)
    · exact b1.mono (by push_cast; omega)
    · exact b2.mono (by push_cast; omega)
  obtain ⟨d, hx⟩ := toward_next hd
  change x = w.start i + dirVec d at hx
  have hxb : Fresh.Box (M + 1) x := by rw [hx]; exact (hM i).add d
  let σ := w.start j + w.start k
  let N : ℤ := 6 * M + 40
  have hσ : Fresh.Box (2 * M) σ := by
    have h1 := hM j
    have h2 := hM k
    simp only [Fresh.Box, σ, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    omega
  have room : ∀ y, Fresh.Box (M + 9) y → (OneColourFixedOpp.sy N σ).Has y := by
    intro y hy
    simp only [Fresh.Box] at hy hσ
    simp only [Area.Has, OneColourFixedOpp.sy, N]
    omega
  let w' : World := ⟨OneColourFixedOpp.sy N σ, x, w.start⟩
  have hw' : w'.Admitted :=
    ⟨sy_proper (M := 2 * M) hσ (by simp only [N]; omega), room x (hxb.mono (by omega)),
      fun m => room _ ((hM m).mono (by omega)), fun m => (hf m).symm, hw.distinct, hw.connected,
      hw.not_delta⟩
  have hcl' : Clear w'.area (w.start i) := by
    intro v hv
    apply room
    have h1 := hM i
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at h1 hv ⊢
    omega
  let o : Fin 3 → LocalOrientation := fun m =>
    if m = i then ⟨ρ, false⟩ else if m = k then ⟨3, false⟩ else ⟨0, false⟩
  have oi : o i = ⟨ρ, false⟩ := ite_eq_left rfl
  have oj : o j = ⟨0, false⟩ := by simp only [o, hij.symm, hjk, ↓reduceIte]
  have ok : o k = ⟨3, false⟩ := by simp only [o, hik.symm, ↓reduceIte]
  let p : ℕ → Fin 3 := fun n => if n < 2 then i else ⟨n % 3, Nat.mod_lt _ (by decide)⟩
  have hp : ∀ m n, ∃ l ≥ n, p l = m := by
    intro m n
    refine ⟨3 * (n + 1) + m.val, by omega, ?_⟩
    have := m.isLt
    simp only [p]
    rw [ite_eq_right (by omega)]
    exact Fin.ext (by simp only; omega)
  have hr : Admissible P w' (turns p o) := by
    refine turns_admissible P w' (fun m => ?_) hp
    rcases three m with rfl | rfl | rfl
    · rw [oi]
    · rw [oj]
    · rw [ok]
  have hdec : (decision P w'.area (initial P w').cfg i (o i)).2 = .toward w'.hole := by
    rw [oi, ← hd]
    exact congrArg Prod.snd (decision_clear P (s := (initial P w).cfg) hcl' hcl _)
  obtain ⟨hdead, hrest⟩ := first_death (w := w') (p := p) (o := o) rfl rfl hdec hf
  obtain ⟨j1, j2, j3, j4⟩ := hrest j hij.symm
  obtain ⟨k1, k2, k3, k4⟩ := hrest k hik.symm
  refine no_midpoint hw.distinct hw.connected hij hik hjk (hf i)
    (twoColourStayers_mirror P hP hC w' hw' (hcon w' hw') (fun y hy => room y ?_) hjk hij.symm hik.symm
      (fun y => OneColourFixedOpp.sy_rot N σ y) hr ?_ hdead j1 k1 j2 k2 (j3.trans k3.symm) j4 k4
      (hf j).symm (hf k).symm)
  · change Fresh.Box 6 (y - x) at hy
    simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hy hxb ⊢
    omega
  · change (o k).rot = (o j).rot + 3
    rw [ok, oj]; decide

/-! ## The classes are not empty -/

namespace TwoColourStayers

open TwoColourExact TwoColourWalkers

/-- A hasty stayer without a clash: a particle between two others of colour 0 expands to the side;
everybody else stays. -/
def timidRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if v.near 0 = .contracted 0 ∧ v.near 3 = .contracted 0 then (none, .expand 1) else (none, .stay)

/-- The algorithm with this rule. It names nothing. -/
abbrev timid : Algo := ⟨1, timidRule, fun _ => ∅⟩

theorem timid_stays : (timid.rule (seesNobody _)).2 = .stay := by
  simp [timidRule, seesNobody]

theorem timid_hasty : Hasty timid := by
  have hf : Fresh.Free ((0, 5) : Node) := by decide
  refine ⟨Fresh.line (0, 5), 1, 0, (0, 1), line_admitted hf, fun v hv => ?_, ?_, ?_⟩
  · change Fresh.field.Has ((0, 0) + v)
    simp only [Fresh.Box] at hv
    simp only [Area.Has, Fresh.field, Prod.fst_add, Prod.snd_add]
    omega
  · decide +kernel
  · decide

theorem cell_contracted {c : ℕ} {A : Area} {s : Config c} {u x : Node} {o : LocalOrientation} {a : Fin c}
    (h : cell A s u o x = .contracted a) : x ≠ u ∧ ∃ m, s.alive m = true ∧ (s.shape m).head = x := by
  unfold cell at h
  split_ifs at h with h1 h2
  refine ⟨h2, ?_⟩
  cases ha : s.at x with
  | none => rw [ha] at h; exact nomatch h
  | some m =>
    have := List.find?_some ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨m, this⟩

theorem timid_no_clash : ¬ Clashes timid := by
  rintro ⟨A, s, i, j, ρ, p, q, x, -, hi, hj, hm, si, sj, -, hd, -⟩
  unfold decision at hd
  rw [ite_eq_left (by rw [si])] at hd
  by_cases hv : (look A s i ⟨ρ, false⟩).near 0 = .contracted 0 ∧
      (look A s i ⟨ρ, false⟩).near 3 = .contracted 0
  · obtain ⟨n1, m1, a1, e1⟩ := cell_contracted hv.1
    obtain ⟨n2, m2, a2, e2⟩ := cell_contracted hv.2
    have f1 : m1 = j := (hm m1 a1).resolve_left (by rintro rfl; exact n1 e1.symm)
    have f2 : m2 = j := (hm m2 a2).resolve_left (by rintro rfl; exact n2 e2.symm)
    rw [f1] at e1
    rw [f2, e1] at e2
    have := add_left_cancel e2
    simp only [LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte] at this
    clear * - this
    revert ρ; decide
  · have : (timid.rule (look A s i ⟨ρ, false⟩)).2 = .stay :=
      congrArg Prod.snd (ite_eq_right hv)
    rw [this] at hd
    exact nomatch hd

/-- The rule `swap` of `TwoColourExact.lean` clashes: both survivors go for the node between them. -/
theorem swap_clashes : Clashes swap := by
  refine ⟨Fresh.field, ⟨![⟨(-1, 0), none⟩, ⟨(0, 5), none⟩, ⟨(1, 0), none⟩], ![0, 0, 0], ![true, false, true]⟩,
    0, 2, 0, (-1, 0), (1, 0), (0, 0), by decide, rfl, rfl, by decide, rfl, rfl, rfl, ?_, Or.inr (by decide)⟩
  decide +kernel

end TwoColourStayers

/-- What is left of the case "stay" of Theorem 4: rules in which no particle enters a free node before
another one has acted, and rules that clash. -/
theorem twoColourStayers_left_iff : twoColourExact_left_stay ↔ ∀ P : Algo, P.colours = 2 →
    (P.rule (TwoColourExact.seesNobody _)).2 = .stay →
    (¬ TwoColourWalkers.Hasty P ∨ TwoColourStayers.Clashes P) →
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  refine ⟨fun h P h1 h2 _ => h P h1 h2, fun h P h1 h2 => ?_⟩
  by_cases hC : TwoColourStayers.Clashes P
  · exact h P h1 h2 (Or.inr hC)
  by_cases hH : TwoColourWalkers.Hasty P
  · exact twoColourStayers_hasty_fails P h2 hC hH
  · exact h P h1 h2 (Or.inl hH)

end MobilityMatters.Survey.BlackHoleSearchAmoebots
