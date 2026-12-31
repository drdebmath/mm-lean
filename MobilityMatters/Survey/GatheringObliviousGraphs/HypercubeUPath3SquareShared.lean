module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HypercubeRrSched
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HviewNone
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HframeSq
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Cane

@[expose] public section

/-!
# Shared helpers of the three-node-path square cases (`HypercubeUPath3FarSquare`, `HypercubeUPath3Near`)

Declarations that `HypercubeUPath3FarSquare.lean` and `HypercubeUPath3Near.lean` repeated word for
word (hub task #6483): words, views, round-robin executions, and the square spanned at `y` by `a, b`
with its canonical views.  They live in the namespace `HypercubeUPath3Far`, so every name used by
the files that import `HypercubeUPath3FarSquare` is unchanged.  No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helpers of [Cicerone2025Gathering] Corollary 1 p.8 proofs | `flipR` … `memb` | PROVED / DEFINED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3Far

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-! ## 1. Words, views, executions (helpers copied from `HypercubeUPath3Near.lean` §1–3) -/

/-- The words of `Q_d`. -/
abbrev Wd (d : ℕ) := Fin d → Bool

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem hviewN {d k : ℕ} (c : Fin k → Wd d) (p : Wd d) (π : Equiv.Perm (Fin d)) (z : Wd d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 :=
  Shared.HviewNone.hview_none c p π z

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def actId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := Shared.HypercubeRrSched.actId k hk t

open MobilityMatters.Schedule in
/-- The round robin `0, 1, …, k - 1`. -/
def schedId (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) := Shared.HypercubeRrSched.schedId k hk

open MobilityMatters.Schedule in
/-- The round robin `schedId k hk` is an allowed schedule for the hypercube round-robin axes: with `hk : 1 ≤ k`, each round activates exactly the single robot `actId k hk t`, and the activation advances through `0, 1, …, k - 1` cyclically. -/
theorem schedId_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (schedId k hk) :=
  Shared.HypercubeRrSched.schedId_ok k hk

/-- **An execution from a recursion**: positions that follow the rule, one robot per round in
the order `0, 1, …, k - 1`, with the adversary's frames `F`. -/
def mkExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → Wd d) (u : HRule)
    (pos : ℕ → Fin k → Wd d) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (actId k hk t)
      (hdest (pos t (actId k hk t)) (F t (actId k hk t))
        (u.move d (hview .none (pos t) (pos t (actId k hk t)) (F t (actId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := schedId k hk
  frame := F
  start := h0
  sched := schedId_ok k hk
  step_active t j hj := by
    have hj' : j = actId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ actId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- If the execution `e` of the rule `u` on the instance `⟨d, hd, k, hk, st⟩` is never gathered — `¬ Gathered (e.pos t)` for every round `t` — then `u` does not solve that instance. -/
theorem not_solves_of {d k : ℕ} {hd : 1 ≤ d} {hk : 1 ≤ k} {st : Fin k → Wd d} {u : HRule}
    (e : HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u)
    (h : ∀ t, ¬ Gathered (e.pos t)) : ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, st⟩ :=
  fun hs => not_gathers_of_forall h (hs.2 e)

/-! ## 2. The square spanned at `y` by `a, b` -/

/-- The corner `v` of the square spanned at `y` by the coordinates `a, b`. -/
def sqN {d : ℕ} (y : Wd d) (a b : Fin d) (v : Bool × Bool) : Wd d :=
  fun l => xor (y l) (xor (v.1 && decide (l = a)) (v.2 && decide (l = b)))

/-- The adversary's frames: `1` or `swap a b`. -/
def frS {d : ℕ} (a b : Fin d) (f : Bool) : Equiv.Perm (Fin d) :=
  if f then Equiv.swap a b else 1

/-- The coordinates `a, b` of the frame word of the corner `w`, for a robot at the corner `v`
with the frame `frS a b f`. -/
def relS (f : Bool) (v w : Bool × Bool) : Bool × Bool :=
  if f then (xor v.2 w.2, xor v.1 w.1) else (xor v.1 w.1, xor v.2 w.2)

/-- The corner `(false, false)` of the square spanned at `y` by `a` and `b` is the base word `y` itself: neither coordinate is flipped. -/
theorem sq_ff {d : ℕ} (y : Wd d) (a b : Fin d) : sqN y a b (false, false) = y := by
  funext l; simp [sqN]

/-- The corner `(true, false)` of the square spanned at `y` by `a` and `b` flips only coordinate `a`, giving `flipR y a`. -/
theorem sq_tf {d : ℕ} (y : Wd d) (a b : Fin d) : sqN y a b (true, false) = flipR y a := by
  funext l; simp [sqN, flipR]

/-- The corner `(false, true)` of the square spanned at `y` by `a` and `b` flips only coordinate `b`, giving `flipR y b`. -/
theorem sq_ft {d : ℕ} (y : Wd d) (a b : Fin d) : sqN y a b (false, true) = flipR y b := by
  funext l; simp [sqN, flipR]

/-- With the flag `f = false`, the frame `frS a b f` is the identity permutation `1`: no swap of `a` and `b` is applied. -/
theorem frS_false {d : ℕ} (a b : Fin d) : frS a b false = 1 := by simp [frS]

/-- The coding `sqN y a b` is injective in the corner coordinates when `a ≠ b`: if the corners `v` and `w` code to the same word, then `v = w`. -/
theorem sq_inj {d : ℕ} (y : Wd d) {a b : Fin d} (hab : a ≠ b) {v w : Bool × Bool}
    (h : sqN y a b v = sqN y a b w) : v = w := by
  have h1 := congrFun h a
  have h2 := congrFun h b
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  simp [sqN, hab, Ne.symm hab] at h1 h2
  cases v1 <;> cases w1 <;> cases v2 <;> cases w2 <;> simp_all

/-- Pure Boolean `xor` algebra: `xor (xor p q) r = xor p s` holds exactly when `r = xor q s`. -/
theorem bx (p q r s : Bool) : (xor (xor p q) r = xor p s) ↔ r = xor q s := by
  cases p <;> cases q <;> cases r <;> cases s <;> decide

/-- Characterisation of the frame image on the square: with `a ≠ b`, `hframe (sqN y a b v) (frS a b f) z = sqN y a b w` holds exactly when `z` is `false` at every coordinate other than `a` and `b`, and `(z a, z b)` is the relative corner `relS f v w` of `w` seen from `v` under the frame `frS a b f`. -/
theorem hframe_sq {d : ℕ} (y : Wd d) {a b : Fin d} (hab : a ≠ b) (v w : Bool × Bool) (f : Bool)
    (z : Wd d) : hframe (sqN y a b v) (frS a b f) z = sqN y a b w ↔
      (∀ l, l ≠ a → l ≠ b → z l = false) ∧ (z a, z b) = relS f v w :=
  HframeSq.hframe_sq_corner y hab v w f z

/-- The view of a robot at a corner, through `frS a b f`, when every robot is on the square. -/
theorem view_sq {d k : ℕ} (y : Wd d) {a b : Fin d} (hab : a ≠ b) (s : Fin k → Bool × Bool)
    (v : Bool × Bool) (f : Bool) (z : Wd d) :
    hview .none (fun r => sqN y a b (s r)) (sqN y a b v) (frS a b f) z =
      if (∀ l, l ≠ a → l ≠ b → z l = false) ∧ ∃ r, relS f v (s r) = (z a, z b) then 1 else 0 := by
  rw [hviewN]
  have hiff : (∃ r, (fun r => sqN y a b (s r)) r = hframe (sqN y a b v) (frS a b f) z) ↔
      ((∀ l, l ≠ a → l ≠ b → z l = false) ∧ ∃ r, relS f v (s r) = (z a, z b)) := by
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨h0, h1⟩ := (hframe_sq y hab v (s r) f z).mp hr.symm
      exact ⟨h0, r, h1.symm⟩
    · rintro ⟨h0, r, hr⟩
      exact ⟨r, ((hframe_sq y hab v (s r) f z).mpr ⟨h0, hr.symm⟩).symm⟩
  exact if_congr hiff rfl rfl

/-- Two views on the square agree when their sets of differences agree. -/
theorem view_sq_eq {d k k' : ℕ} (y : Wd d) {a b : Fin d} (hab : a ≠ b)
    (s : Fin k → Bool × Bool) (s' : Fin k' → Bool × Bool) (v v' : Bool × Bool) (f f' : Bool)
    (h : ∀ q, (∃ r, relS f v (s r) = q) ↔ (∃ r, relS f' v' (s' r) = q)) :
    hview .none (fun r => sqN y a b (s r)) (sqN y a b v) (frS a b f) =
      hview .none (fun r => sqN y a b (s' r)) (sqN y a b v') (frS a b f') := by
  funext z
  rw [view_sq y hab, view_sq y hab]
  exact if_congr (and_congr Iff.rfl (h _)) rfl rfl

/-- The move `some a` (`jb = false`) or `some b` (`jb = true`) on the square. -/
theorem hdest_sq {d : ℕ} (y : Wd d) {a b : Fin d} (hab : a ≠ b) (v w : Bool × Bool)
    (f jb : Bool) (hw : relS f v w = (!jb, jb)) :
    hdest (sqN y a b v) (frS a b f) (some (if jb then b else a)) = sqN y a b w := by
  show hframe _ _ (unitW _) = _
  rw [hframe_sq y hab]
  refine ⟨fun l h1 h2 => ?_, ?_⟩
  · cases jb <;> simp [unitW, h1, h2]
  · rw [hw]; cases jb <;> simp [unitW, hab, Ne.symm hab]

/-- **One round on the square**: if the active robot's view equals a canonical view on which
the rule answers `some a` or `some b`, it moves to the corner `w`. -/
theorem step_sq {d k k0 : ℕ} (u : HRule) (y : Wd d) {a b : Fin d} (hab : a ≠ b)
    (c0 : Fin k0 → Bool × Bool) (v0 : Bool × Bool) (jb : Bool)
    (hmove : u.move d (hview .none (fun r => sqN y a b (c0 r)) (sqN y a b v0) (frS a b false)) =
      some (if jb then b else a))
    (s : Fin k → Bool × Bool) (act : Fin k) (f : Bool) (w : Bool × Bool)
    (s' : Fin k → Bool × Bool)
    (hocc : ∀ q, (∃ r, relS f (s act) (s r) = q) ↔ (∃ r, relS false v0 (c0 r) = q))
    (hw : relS f (s act) w = (!jb, jb)) (hs' : Function.update s act w = s') :
    (fun r => sqN y a b (s' r)) = Function.update (fun r => sqN y a b (s r)) act
      (hdest (sqN y a b (s act)) (frS a b f) (u.move d (hview .none (fun r => sqN y a b (s r))
        (sqN y a b (s act)) (frS a b f)))) := by
  rw [view_sq_eq y hab s c0 (s act) v0 f false hocc, hmove, hdest_sq y hab _ w f jb hw, ← hs']
  funext r
  by_cases hr : r = act
  · subst hr; simp
  · simp [Function.update_of_ne hr]

/-! ## 3. The canonical views -/

/-- The canonical endpoint configuration `flipR y a, y, flipR y b`. -/
def cE : Fin 3 → Bool × Bool := ![(true, false), (false, false), (false, true)]

/-- The canonical pair `y, flipR y a`. -/
def cA : Fin 2 → Bool × Bool := ![(false, false), (true, false)]

/-- The canonical endpoint view: the view of a robot at `flipR y a` in the endpoint configuration `![flipR y a, y, flipR y b]` with frame `1` equals the view coded by `cE` at corner `(true, false)` through `frS a b false`. -/
theorem canE {d : ℕ} (y : Wd d) (a b : Fin d) :
    hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 =
      hview .none (fun r => sqN y a b (cE r)) (sqN y a b (true, false)) (frS a b false) := by
  exact Cane.canE_corner y a b

/-- The canonical pair view: the view of a robot at `y` in the configuration `![y, flipR y a]` with frame `1` equals the view coded by `cA` at corner `(false, false)` through `frS a b false`. -/
theorem canA {d : ℕ} (y : Wd d) (a b : Fin d) :
    hview .none ![y, flipR y a] y 1 =
      hview .none (fun r => sqN y a b (cA r)) (sqN y a b (false, false)) (frS a b false) := by
  have h1 : (fun r => sqN y a b (cA r)) = ![y, flipR y a] := by
    funext r
    fin_cases r
    · show sqN y a b (false, false) = y; exact sq_ff y a b
    · show sqN y a b (true, false) = flipR y a; exact sq_tf y a b
  rw [h1, sq_ff, frS_false]

/-- If every `s j` is one of the three corners `(true, false)`, `(false, false)` or `(false, true)`, and each of the three corners occurs for some `j`, then the positions `sqN y a b (s j)` all lie in `{flipR y a, y, flipR y b}` and each of those three words occurs. -/
theorem memb {d k : ℕ} (y : Wd d) (a b : Fin d) (s : Fin k → Bool × Bool)
    (h1 : ∀ j, s j = (true, false) ∨ s j = (false, false) ∨ s j = (false, true))
    (h2 : ∃ j, s j = (true, false)) (h3 : ∃ j, s j = (false, false))
    (h4 : ∃ j, s j = (false, true)) :
    (∀ j, sqN y a b (s j) = flipR y a ∨ sqN y a b (s j) = y ∨ sqN y a b (s j) = flipR y b) ∧
    (∃ j, sqN y a b (s j) = flipR y a) ∧ (∃ j, sqN y a b (s j) = y) ∧
    (∃ j, sqN y a b (s j) = flipR y b) := by
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · rcases h1 j with h | h | h <;> rw [h]
    · exact Or.inl (sq_tf y a b)
    · exact Or.inr (Or.inl (sq_ff y a b))
    · exact Or.inr (Or.inr (sq_ft y a b))
  · obtain ⟨j, h⟩ := h2; exact ⟨j, by rw [h, sq_tf]⟩
  · obtain ⟨j, h⟩ := h3; exact ⟨j, by rw [h, sq_ff]⟩
  · obtain ⟨j, h⟩ := h4; exact ⟨j, by rw [h, sq_ft]⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3Far
