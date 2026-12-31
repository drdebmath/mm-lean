module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HframeSq
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Cane
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3SquareShared

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the cases that stay on the square

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §3 p.4 (an occupancy is
gatherable if one algorithm gathers all its placements).  Moved verbatim (hub task #3355) from
`HypercubeUPath3Far.lean` (hub task #1192), so that these sorry-free cases can be imported without
the cases that leave the square (#1211, #1212, #1213); same namespace, so `HypercubeUPath3Far.lean`
imports this file and keeps `path3_bad_far`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8: endpoint stays, centre stays (three robots frozen), every `Q_d` | `far_C0` | PROVED |
| Corollary 1 p.8: endpoint stays, centre onto an endpoint, distance-2 pair stays | `far_D0` | PROVED |
| Corollary 1 p.8: endpoint stays, centre onto an endpoint, distance-2 pair to a midpoint | `far_D1` | PROVED |

The proofs (lassos checked by `decide` on tables) are described in `HypercubeUPath3Far.lean`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3Far

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## 4. Lassos of runs on the square -/

/-- An answer of the rule on the square: `none` stays, `some jb` is `some (if jb then b else a)`. -/
def ansD {d : ℕ} (a b : Fin d) (m : Option Bool) : Option (Fin d) :=
  m.map (fun jb => if jb then b else a)

/-- The destination `w` of a robot at `v` with the frame `frS a b f` on the coded answer `m`. -/
def destOk : Option Bool → Bool → Bool × Bool → Bool × Bool → Bool
  | none, _, v, w => decide (w = v)
  | some jb, f, v, w => decide (relS f v w = (!jb, jb))

/-- One round on the square, staying or moving. -/
theorem step_gen {d k : ℕ} (u : HRule) (y : Wd d) {a b : Fin d} (hab : a ≠ b)
    (c0 : Fin 3 → Bool × Bool) (v0 : Bool × Bool) (m : Option Bool)
    (hmove : u.move d (hview .none (fun r => sqN y a b (c0 r)) (sqN y a b v0) (frS a b false)) =
      ansD a b m)
    (s : Fin k → Bool × Bool) (act : Fin k) (f : Bool) (w : Bool × Bool)
    (s' : Fin k → Bool × Bool)
    (hocc : ∀ q, (∃ r, relS f (s act) (s r) = q) ↔ (∃ r, relS false v0 (c0 r) = q))
    (hw : destOk m f (s act) w = true) (hs' : Function.update s act w = s') :
    (fun r => sqN y a b (s' r)) = Function.update (fun r => sqN y a b (s r)) act
      (hdest (sqN y a b (s act)) (frS a b f) (u.move d (hview .none (fun r => sqN y a b (s r))
        (sqN y a b (s act)) (frS a b f)))) := by
  rw [view_sq_eq y hab s c0 (s act) v0 f false hocc, hmove, ← hs']
  cases m with
  | none =>
    have hw' : w = s act := by simpa [destOk] using hw
    subst hw'
    funext r
    by_cases hr : r = act
    · subst hr; simp [ansD, hdest]
    · simp [Function.update_of_ne hr]
  | some jb =>
    have hw' : relS f (s act) w = (!jb, jb) := by simpa [destOk] using hw
    show _ = Function.update (fun r => sqN y a b (s r)) act
      (hdest (sqN y a b (s act)) (frS a b f) (some (if jb then b else a)))
    rw [hdest_sq y hab _ w f jb hw']
    funext r
    by_cases hr : r = act
    · subst hr; simp
    · simp [Function.update_of_ne hr]

/-- The table conditions of a lasso at the state `i`: the active robot's view is the canonical
view of its class, it moves as the class's answer says, the next state is the update, the next
active robot is the next one, and two robots stand on different corners. -/
abbrev TabOk {k N M : ℕ} (cc : Fin M → Fin 3 → Bool × Bool) (cv : Fin M → Bool × Bool)
    (ans : Fin M → Option Bool) (orb : Fin N → Fin k → Bool × Bool) (nx : Fin N → Fin N)
    (ac : Fin N → Fin k) (cls : Fin N → Fin M) (fl : Fin N → Bool) (i : Fin N) : Prop :=
  (∀ q, (∃ r, relS (fl i) (orb i (ac i)) (orb i r) = q) ↔
      (∃ r, relS false (cv (cls i)) (cc (cls i) r) = q)) ∧
    destOk (ans (cls i)) (fl i) (orb i (ac i)) (orb (nx i) (ac i)) = true ∧
    Function.update (orb i) (ac i) (orb (nx i) (ac i)) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem lasso_never (u : HRule) {d k N M : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {a b : Fin d} (hab : a ≠ b)
    (cc : Fin M → Fin 3 → Bool × Bool) (cv : Fin M → Bool × Bool) (ans : Fin M → Option Bool)
    (hrule : ∀ j, u.move d (hview .none (fun r => sqN y a b (cc j r)) (sqN y a b (cv j))
      (frS a b false)) = ansD a b (ans j))
    (orb : Fin N → Fin k → Bool × Bool) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin M) (fl : Fin N → Bool) (i0 : Fin N) (hac0 : (ac i0).val = 0)
    (htab : ∀ i, TabOk cc cv ans orb nx ac cls fl i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => sqN y a b (orb i0 r)⟩ := by
  have hact : ∀ t, actId k hk t = ac (idxL nx i0 t) := by
    intro t
    induction t with
    | zero =>
      apply Fin.ext
      show 0 % k = (ac i0).val
      rw [hac0, Nat.zero_mod]
    | succ t ih =>
      have h1 := congrArg Fin.val ih
      apply Fin.ext
      show (t + 1) % k = (ac (nx (idxL nx i0 t))).val
      rw [(htab _).2.2.2.1, ← h1]
      exact (Nat.mod_add_mod t k 1).symm
  refine not_solves_of (mkExec hd hk _ u (fun t r => sqN y a b (orb (idxL nx i0 t) r))
    (fun t _ => frS a b (fl (idxL nx i0 t))) rfl (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    exact step_gen u y hab (cc (cls (idxL nx i0 t))) (cv (cls (idxL nx i0 t)))
      (ans (cls (idxL nx i0 t))) (hrule _) (orb (idxL nx i0 t)) (ac (idxL nx i0 t))
      (fl (idxL nx i0 t)) (orb (nx (idxL nx i0 t)) (ac (idxL nx i0 t)))
      (orb (idxL nx i0 (t + 1))) (htab _).1 (htab _).2.1 (htab _).2.2.1
  · obtain ⟨r, hr⟩ := (htab (idxL nx i0 t)).2.2.2.2
    exact hr (sq_inj y hab (v := orb (idxL nx i0 t) r) (w := orb (idxL nx i0 t) (ac (idxL nx i0 t)))
      (hg r _))

/-! ## 5. The canonical views and the three runs -/

/-- Two nodes at distance `2`: `flipR y a` and `flipR y b` (the last entry repeated). -/
def cD : Fin 3 → Bool × Bool := ![(true, false), (false, true), (false, true)]

/-- The view depends only on the occupied nodes. -/
theorem view_occ {d k k' : ℕ} (c : Fin k → Wd d) (c' : Fin k' → Wd d) (p : Wd d)
    (π : Equiv.Perm (Fin d)) (h : ∀ q, (∃ r, c r = q) ↔ (∃ r, c' r = q)) :
    hview .none c p π = hview .none c' p π := by
  funext z
  rw [hviewN, hviewN]
  exact if_congr (h _) rfl rfl

/-- The canonical centre view: the view, without multiplicity detection, of a robot at `y` in the configuration `![flipR y a, y, flipR y b]` with frame `1` equals the view coded by `sqN y a b (cE r)` for the robots, at the corner `(false, false)` (the word `y` itself), with frame `frS a b false`. -/
theorem canC {d : ℕ} (y : Wd d) (a b : Fin d) :
    hview .none ![flipR y a, y, flipR y b] y 1 =
      hview .none (fun r => sqN y a b (cE r)) (sqN y a b (false, false)) (frS a b false) := by
  have h1 : (fun r => sqN y a b (cE r)) = ![flipR y a, y, flipR y b] := by
    funext r
    fin_cases r
    · show sqN y a b (true, false) = flipR y a; exact sq_tf y a b
    · show sqN y a b (false, false) = y; exact sq_ff y a b
    · show sqN y a b (false, true) = flipR y b; exact sq_ft y a b
  rw [h1, sq_ff, frS_false]

/-- The canonical distance-`2` view: the view, without multiplicity detection, of a robot at `flipR y a` in the two-robot configuration `![flipR y a, flipR y b]` with frame `1` equals the view coded by `sqN y a b (cD r)` for the robots, at the corner `(true, false)` (the word `flipR y a`), with frame `frS a b false`. -/
theorem canD {d : ℕ} (y : Wd d) (a b : Fin d) :
    hview .none ![flipR y a, flipR y b] (flipR y a) 1 =
      hview .none (fun r => sqN y a b (cD r)) (sqN y a b (true, false)) (frS a b false) := by
  rw [sq_tf, frS_false]
  apply view_occ
  intro q
  constructor
  · rintro ⟨r, hr⟩
    fin_cases r
    · exact ⟨0, by subst hr; exact sq_tf y a b⟩
    · exact ⟨1, by subst hr; exact sq_ft y a b⟩
  · rintro ⟨r, hr⟩
    fin_cases r
    · exact ⟨0, by subst hr; exact (sq_tf y a b).symm⟩
    · exact ⟨1, by subst hr; exact (sq_ft y a b).symm⟩
    · exact ⟨1, by subst hr; exact (sq_ft y a b).symm⟩

/-- Classes: `0` endpoint, `1` centre (of the path), `2` two nodes at distance `2`. -/
def cc3 : Fin 3 → Fin 3 → Bool × Bool := ![cE, cE, cD]
/-- The representative corner for each of the three classes: class `0` (endpoint) at `(true, false)`, class `1` (centre) at `(false, false)`, and class `2` (two nodes at distance `2`) at `(true, false)`. -/
def cv3 : Fin 3 → Bool × Bool := ![(true, false), (false, false), (true, false)]
/-- The canonical configuration for each of the two classes: both classes use the endpoint configuration `cE`. -/
def cc2 : Fin 2 → Fin 3 → Bool × Bool := ![cE, cE]
/-- The representative corner for each of the two classes: class `0` (endpoint) at `(true, false)` and class `1` (centre) at `(false, false)`. -/
def cv2 : Fin 2 → Bool × Bool := ![(true, false), (false, false)]
/-- The answers for the two classes: `none` for both, so no class moves. -/
def ans1 : Fin 2 → Option Bool := ![none, none]
/-- The answers for the three classes, with `jc` the answer for the centre class: class `0` gives `none`, class `1` gives `some jc`, and class `2` gives `none`. -/
def ans2 (jc : Bool) : Fin 3 → Option Bool := ![none, some jc, none]
/-- The answers for the three classes, with `jc` the answer for the centre class and `jd` the answer for the distance-`2` class: class `0` gives `none`, class `1` gives `some jc`, and class `2` gives `some jd`. -/
def ans3 (jc jd : Bool) : Fin 3 → Option Bool := ![none, some jc, some jd]

/-- The orbit table for the three states: every state lists the same three corners, `![(true, false), (false, false), (false, true)]`, for the three robots. -/
def orb1 : Fin 3 → Fin 3 → Bool × Bool :=
  ![![(true, false), (false, false), (false, true)],
    ![(true, false), (false, false), (false, true)],
    ![(true, false), (false, false), (false, true)]]
/-- The next state for each state: `0` goes to `1`, `1` goes to `2`, and `2` goes to `0`. -/
def nx1 : Fin 3 → Fin 3 := ![1, 2, 0]
/-- The active robot for each state: state `0` activates robot `0`, state `1` activates robot `1`, and state `2` activates robot `2`. -/
def ac1 : Fin 3 → Fin 3 := ![0, 1, 2]
/-- The class of each state: state `0` has class `0`, state `1` has class `1`, and state `2` has class `0`. -/
def cls1 : Fin 3 → Fin 2 := ![0, 1, 0]
def fb1 : Fin 3 → Bool := ![false, false, true]

def orb2 : Fin 4 → Fin 3 → Bool × Bool :=
  ![![(false, false), (true, false), (false, true)],
    ![(true, false), (true, false), (false, true)],
    ![(true, false), (true, false), (false, true)],
    ![(true, false), (true, false), (false, true)]]
def nx2 : Fin 4 → Fin 4 := ![1, 2, 3, 1]
def ac2 : Fin 4 → Fin 3 := ![0, 1, 2, 0]
def cls2 : Fin 4 → Fin 3 := ![1, 2, 2, 2]
def fb2 : Fin 4 → Bool := ![false, false, false, false]

def orb3 : Fin 30 → Fin 5 → Bool × Bool :=
  ![![(false, false), (true, false), (false, true), (true, false), (false, true)],
    ![(true, false), (true, false), (false, true), (true, false), (false, true)],
    ![(true, false), (false, false), (false, true), (true, false), (false, true)],
    ![(true, false), (false, false), (false, true), (true, false), (false, true)],
    ![(true, false), (false, false), (false, true), (true, false), (false, true)],
    ![(true, false), (false, false), (false, true), (true, false), (false, true)],
    ![(true, false), (false, false), (false, true), (true, false), (false, true)],
    ![(true, false), (true, false), (false, true), (true, false), (false, true)],
    ![(true, false), (true, false), (false, false), (true, false), (false, true)],
    ![(true, false), (true, false), (false, false), (true, false), (false, true)],
    ![(true, false), (true, false), (false, false), (true, false), (false, true)],
    ![(true, false), (true, false), (false, false), (true, false), (false, true)],
    ![(true, false), (true, false), (false, false), (true, false), (false, true)],
    ![(true, false), (true, false), (false, true), (true, false), (false, true)],
    ![(true, false), (true, false), (false, true), (false, false), (false, true)],
    ![(true, false), (true, false), (false, true), (false, false), (false, true)],
    ![(true, false), (true, false), (false, true), (false, false), (false, true)],
    ![(true, false), (true, false), (false, true), (false, false), (false, true)],
    ![(true, false), (true, false), (false, true), (false, false), (false, true)],
    ![(true, false), (true, false), (false, true), (true, false), (false, true)],
    ![(true, false), (true, false), (false, true), (true, false), (false, false)],
    ![(true, false), (true, false), (false, true), (true, false), (false, false)],
    ![(true, false), (true, false), (false, true), (true, false), (false, false)],
    ![(true, false), (true, false), (false, true), (true, false), (false, false)],
    ![(true, false), (true, false), (false, true), (true, false), (false, false)],
    ![(true, false), (true, false), (false, true), (true, false), (false, true)],
    ![(false, false), (true, false), (false, true), (true, false), (false, true)],
    ![(false, false), (true, false), (false, true), (true, false), (false, true)],
    ![(false, false), (true, false), (false, true), (true, false), (false, true)],
    ![(false, false), (true, false), (false, true), (true, false), (false, true)]]
def nx3 : Fin 30 → Fin 30 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 0]
def ac3 : Fin 30 → Fin 5 := ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4]
def cls3 : Fin 30 → Fin 3 := ![1, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0]
def fb3 : Fin 30 → Bool := ![false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true]

theorem tab1 : ∀ i, TabOk cc2 cv2 ans1 orb1 nx1 ac1 cls1 fb1 i := by decide

theorem tab2 : ∀ jc : Bool, ∀ i, TabOk cc3 cv3 (ans2 jc) orb2 nx2 ac2 cls2
    (fun i => xor (fb2 i) ((ans2 jc (cls2 i)).getD false)) i := by decide

theorem tab3 : ∀ jc jd : Bool, ∀ i, TabOk cc3 cv3 (ans3 jc jd) orb3 nx3 ac3 cls3
    (fun i => xor (fb3 i) ((ans3 jc jd (cls3 i)).getD false)) i := by decide

/-- The start of a run lies on exactly the three nodes of the path. -/
theorem fin_of {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (u : HRule) (y : Wd d) (a b : Fin d)
    (s : Fin k → Bool × Bool)
    (h1 : ∀ j, s j = (true, false) ∨ s j = (false, false) ∨ s j = (false, true))
    (h2 : ∃ j, s j = (true, false)) (h3 : ∃ j, s j = (false, false))
    (h4 : ∃ j, s j = (false, true))
    (hns : ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => sqN y a b (s r)⟩) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  obtain ⟨m1, m2, m3, m4⟩ := memb y a b s h1 h2 h3 h4
  exact ⟨k, hk, fun r => sqN y a b (s r), m1, m2, m3, m4, hns⟩

/-- **Endpoint and centre stay**: three single robots never move. -/
theorem far_C0 (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Wd d) {a b : Fin d} (hab : a ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  rw [canE] at hE
  rw [canC] at hC
  refine fin_of hd (by norm_num) u y a b (orb1 0) (by decide) (by decide) (by decide)
    (by decide) (lasso_never u hd (by norm_num) y hab cc2 cv2 ans1 ?_ orb1 nx1 ac1 cls1 fb1 0
      rfl tab1)
  intro j
  fin_cases j
  · exact hE
  · exact hC

/-- **Endpoint stays, centre onto an endpoint, the distance-2 pair stays**: the centre robot
joins `x`, then nothing moves. -/
theorem far_D0 (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Wd d) {a b : Fin d} (hab : a ≠ b)
    (jc : Bool)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = ansD a b (some jc))
    (hD : u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  rw [canE] at hE
  rw [canC] at hC
  rw [canD] at hD
  refine fin_of hd (by norm_num) u y a b (orb2 0) (by decide) (by decide) (by decide)
    (by decide) (lasso_never u hd (by norm_num) y hab cc3 cv3 (ans2 jc) ?_ orb2 nx2 ac2 cls2
      (fun i => xor (fb2 i) ((ans2 jc (cls2 i)).getD false)) 0 rfl (tab2 jc))
  intro j
  fin_cases j
  · exact hE
  · exact hC
  · exact hD

/-- **Endpoint stays, centre onto an endpoint, the distance-2 pair to a midpoint**: five robots
with homes `x, x, z, x, z`; at most one is away from home (on `y`), and it is sent home. -/
theorem far_D1 (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Wd d) {a b : Fin d} (hab : a ≠ b)
    (jc jd : Bool)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = ansD a b (some jc))
    (hD : u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = ansD a b (some jd)) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  rw [canE] at hE
  rw [canC] at hC
  rw [canD] at hD
  refine fin_of hd (by norm_num) u y a b (orb3 0) (by decide) (by decide) (by decide)
    (by decide) (lasso_never u hd (by norm_num) y hab cc3 cv3 (ans3 jc jd) ?_ orb3 nx3 ac3 cls3
      (fun i => xor (fb3 i) ((ans3 jc jd (cls3 i)).getD false)) 0 rfl (tab3 jc jd))
  intro j
  fin_cases j
  · exact hE
  · exact hC
  · exact hD

theorem ans_of {d : ℕ} {a b j : Fin d} (h : j = a ∨ j = b) : ∃ jb, some j = ansD a b (some jb) := by
  rcases h with h | h
  · exact ⟨false, by simp [ansD, h]⟩
  · exact ⟨true, by simp [ansD, h]⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3Far
