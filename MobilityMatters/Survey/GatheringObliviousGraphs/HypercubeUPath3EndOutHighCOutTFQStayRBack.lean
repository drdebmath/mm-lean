module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CbPNe
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre and the star leave, the next leaf stays, the robot at the far node steps back into the cube of a, b, f

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1555
(`path3_bad_endOut_high_cOut_tOut_qStay`, `HypercubeUPath3EndOutHighCOutTFQStay.lean`), split by
the answer `R` of the rule at the view of the robot at `flipR (flipR y a) g` (frame `1`, occupied
`flipR (flipR y a) g`, `flipR y b`, `flipR y f`): here the robot at the far node steps back into the cube of a, b, f.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the far node steps back into the cube of a, b, f | `path3_bad_endOut_high_cOut_tOut_qStay_rBack` | PROVED |

**Proof.** Three single robots `y, x = flipR y a, z = flipR y b`, round-robin order `y, x, z`.
Write `e_S` for `y` with the coordinates `S` flipped.  Round 0: the centre moves to `e_f` (`hC`).
From round 1 on the run is periodic with period 12 (`tabW`, frames `frmW`): in the star
`{e_f, e_a, e_b}` the active robot, at `e_c`, steps out to `e_cg` (`hT` in a frame sending `a` to
`c`); the next two robots stay (`hQ` in a frame sending `b, f, a` to the mover, the other home robot
and the robot outside); the robot outside steps back to `e_c` (`hR` in the frame `σ * swap h g`,
where `σ` is the frame of the star step, so the flipped coordinate is `g`).  The robots `1` and `2`
never meet (their words differ at `a`).  Views are matched with `rb_view_eq`; the positions in the
two frames are compared coordinatewise.  `hA`, `hE` and `4 ≤ d` are not needed.
Helpers of `HypercubeUPath3EndOutHighCOutTFQStayRStay.lean` copied under the prefix `rb`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayRBack

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-! ## Helpers (copied from `HypercubeUPath3EndOutHighCOutT0.lean` under new names) -/

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def rbActId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

/-- The round robin `0, 1, …, k - 1`. -/
def rbSched (k : ℕ) (hk : 1 ≤ k) : MobilityMatters.Schedule.RoundSchedule (Fin k) :=
  fun t => {rbActId k hk t}

/-- The round robin `rbSched k hk` is allowed by the scheduler of `Models.axes_hypercube_rr` with its `order`: it is sequential (exactly one robot is active in each round, and every robot `a` is active in some round) and it is a `RoundRobin`, the activation order being the identity permutation `1`. -/
theorem rbSched_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (rbSched k hk) := by
  show MobilityMatters.Schedule.IsSequential (rbSched k hk) ∧
    RoundRobin (rbSched k hk)
  refine ⟨⟨fun t => ⟨rbActId k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({rbActId k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [rbActId, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({rbActId k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1; ext; simp [rbActId, hj]

/-- An execution from a recursion, one robot per round in the order `0, 1, …, k - 1`. -/
def rbExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → Fin d → Bool) (u : HRule)
    (pos : ℕ → Fin k → Fin d → Bool) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (rbActId k hk t)
      (hdest (pos t (rbActId k hk t)) (F t (rbActId k hk t))
        (u.move d (hview .none (pos t) (pos t (rbActId k hk t)) (F t (rbActId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := rbSched k hk
  frame := F
  start := h0
  sched := rbSched_ok k hk
  step_active t j hj := by
    have hj' : j = rbActId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ rbActId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem rb_hview_none {d k : ℕ} (c : Fin k → Fin d → Bool) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone.hview_none c p π z

/-- The position, in the frame `(p, π)`, of the node `n`. -/
def rbTr {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (n : Fin d → Bool) :
    Fin d → Bool :=
  fun j => xor (p (π j)) (n (π j))

/-- For a robot at the node `p` with frame `π`, a node `n` equals `hframe p π q` exactly when `q` equals `rbTr p π n`: `rbTr` is the inverse of `hframe` in its last argument, so a view node `q` holds the node `n` iff `q = rbTr p π n`. -/
theorem rb_hframe_iff {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (n q : Fin d → Bool) :
    n = hframe p π q ↔ q = rbTr p π n := by
  constructor
  · intro h
    funext j
    have h1 := congrFun h (π j)
    simp only [hframe, Equiv.symm_apply_apply] at h1
    simp only [rbTr]
    revert h1
    cases p (π j) <;> cases q j <;> cases n (π j) <;> simp
  · intro h
    subst h
    funext i
    simp only [hframe, rbTr, Equiv.apply_symm_apply]
    cases p i <;> cases n i <;> simp

/-- Two configurations whose nodes have the same positions in the two frames give the same view. -/
theorem rb_view_eq {d k k' : ℕ} (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool)
    (p p' : Fin d → Bool) (π π' : Equiv.Perm (Fin d))
    (h1 : ∀ r, ∃ r', rbTr p π (c r) = rbTr p' π' (c' r'))
    (h2 : ∀ r', ∃ r, rbTr p' π' (c' r') = rbTr p π (c r)) :
    hview .none c p π = hview .none c' p' π' := by
  funext q
  rw [rb_hview_none, rb_hview_none]
  have e : (∃ r, c r = hframe p π q) ↔ (∃ r', c' r' = hframe p' π' q) := by
    simp only [rb_hframe_iff]
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨r', h⟩ := h1 r
      exact ⟨r', hr.trans h⟩
    · rintro ⟨r', hr⟩
      obtain ⟨r, h⟩ := h2 r'
      exact ⟨r, hr.trans h⟩
  by_cases hz : ∃ r, c r = hframe p π q
  · simp only [hz, e.mp hz, ite_true]
  · have hz' : ¬ ∃ r', c' r' = hframe p' π' q := fun h' => hz (e.mpr h')
    simp only [hz, hz', ite_false]

/-- The robot's own node `p` has the same position `rbTr p π p` in the frame `(p, π)` as `p'` has in the frame `(p', π')`: both are the all-`false` word, whatever the frames. -/
theorem rb_tr_self {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (p' : Fin d → Bool)
    (π' : Equiv.Perm (Fin d)) : rbTr p π p = rbTr p' π' p' := by
  funext j
  simp [rbTr]

/-- If the coordinates `a` and `b` differ (`h : a ≠ b`), the nodes `flipR y a` and `flipR y b` differ. -/
theorem rb_flip_ne {d : ℕ} (y : Fin d → Bool) {a b : Fin d} (h : a ≠ b) : flipR y a ≠ flipR y b :=
  fun h' => by have := congrFun h' a; simp [flipR, h] at this

/-- If `a ≠ b` (`hab`) and `g ≠ a` (`hga`), the node `flipR (flipR y a) g` differs from `flipR y b`. It is a restatement of `Shared.CbPNe.cb_P_ne`. -/
theorem rb_P_ne {d : ℕ} (y : Fin d → Bool) {a b g : Fin d} (hab : a ≠ b) (hga : g ≠ a) :
    flipR (flipR y a) g ≠ flipR y b := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CbPNe.cb_P_ne y hab hga


/-- Flipping the coordinate `c` of the robot's node `p` toggles the position `rbTr (flipR p c) π n j` by `decide (π j = c)` relative to `rbTr p π n j`, at every coordinate `j`. -/
theorem rb_trL {d : ℕ} (p n : Fin d → Bool) (c : Fin d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    rbTr (flipR p c) π n j = xor (decide (π j = c)) (rbTr p π n j) := by
  simp only [rbTr, flipR]
  cases p (π j) <;> cases n (π j) <;> cases decide (π j = c) <;> rfl

/-- Flipping the coordinate `c` of the observed node `n` toggles the position `rbTr p π (flipR n c) j` by `decide (π j = c)` relative to `rbTr p π n j`, at every coordinate `j`. -/
theorem rb_trR {d : ℕ} (p n : Fin d → Bool) (c : Fin d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    rbTr p π (flipR n c) j = xor (rbTr p π n j) (decide (π j = c)) := by
  simp only [rbTr, flipR]
  cases p (π j) <;> cases n (π j) <;> cases decide (π j = c) <;> rfl

/-- The position `rbTr p π p j` of the robot's own node `p` is `false` at every coordinate `j`, in any frame `π`. -/
theorem rb_trS {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    rbTr p π p j = false := by
  simp [rbTr]

/-- A move `some j` in the frame `π` takes the robot from `p` to `hdest p π (some j) = flipR p (π j)`, i.e. `p` with the coordinate `π j` flipped. It is a restatement of `Shared.BoutDestFlip.hdest_some_xor`. -/
theorem rb_hdest {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip.hdest_some_xor p π j

/-- Flipping the same coordinate `c` twice returns the node: `flipR (flipR p c) c = p`. -/
theorem rb_ff {d : ℕ} (p : Fin d → Bool) (c : Fin d) : flipR (flipR p c) c = p := by
  funext l
  simp only [flipR]
  cases p l <;> cases decide (l = c) <;> rfl

/-- One step of a configuration in `Fin 3`: if the rule `u` answers `ans` on the view `hview .none C (C i) π` of robot `i` (`hmv`) and `C'` is `C` with robot `i` moved to `hdest (C i) π ans` (`hup`), then `C'` is `C` with robot `i` moved to `hdest (C i) π (u.move d (hview .none C (C i) π))`, the move the rule actually makes. -/
theorem rb_stepOf {d : ℕ} (u : HRule) (C C' : Fin 3 → Fin d → Bool) (i : Fin 3)
    (π : Equiv.Perm (Fin d)) (ans : Option (Fin d))
    (hmv : u.move d (hview .none C (C i) π) = ans)
    (hup : C' = Function.update C i (hdest (C i) π ans)) :
    C' = Function.update C i (hdest (C i) π (u.move d (hview .none C (C i) π))) := by
  rw [hmv]; exact hup

/-- The star `{e_f, e_a, e_b}` (robots `0, 1, 2`). -/
def stW {d : ℕ} (y : Fin d → Bool) (a b f : Fin d) : Fin 3 → Fin d → Bool :=
  ![flipR y f, flipR y a, flipR y b]

/-- Robot `1` outside, at `e_ag`. -/
def s1W {d : ℕ} (y : Fin d → Bool) (a b f g : Fin d) : Fin 3 → Fin d → Bool :=
  ![flipR y f, flipR (flipR y a) g, flipR y b]

/-- Robot `2` outside, at `e_bg`. -/
def s2W {d : ℕ} (y : Fin d → Bool) (a b f g : Fin d) : Fin 3 → Fin d → Bool :=
  ![flipR y f, flipR y a, flipR (flipR y b) g]

/-- Robot `0` outside, at `e_fg`. -/
def s0W {d : ℕ} (y : Fin d → Bool) (a b f g : Fin d) : Fin 3 → Fin d → Bool :=
  ![flipR (flipR y f) g, flipR y a, flipR y b]

/-- The positions before round `t ≥ 1`, by `t % 12`. -/
def tabW {d : ℕ} (y : Fin d → Bool) (a b f g : Fin d) : ℕ → Fin 3 → Fin d → Bool
  | 1 | 5 | 9 => stW y a b f
  | 2 | 3 | 4 => s1W y a b f g
  | 6 | 7 | 8 => s2W y a b f g
  | _ => s0W y a b f g

/-- The frame of the active robot in round `t ≥ 1`, by `t % 12`. -/
def frmW {d : ℕ} (a b f g h : Fin d) : ℕ → Equiv.Perm (Fin d)
  | 1 | 2 => 1
  | 3 => Equiv.swap b f
  | 4 => Equiv.swap h g
  | 5 => Equiv.swap a b
  | 6 => Equiv.swap a b * Equiv.swap b f
  | 7 => Equiv.swap a b
  | 8 => Equiv.swap a b * Equiv.swap h g
  | 9 => Equiv.swap a f
  | 10 => Equiv.swap a b * Equiv.swap a f
  | 11 => Equiv.swap a f
  | _ => Equiv.swap a f * Equiv.swap h g

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- At the view `R`, the robot at the far node steps back into the cube of a, b, f. -/
theorem path3_bad_endOut_high_cOut_tOut_qStay_rBack (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = none)
    (h : Fin d) (hh : h = a ∨ h = g)
    (hR : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR (flipR y a) g) 1) = some h) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hba : b ≠ a := hab.symm
  have haf : a ≠ f := hfa.symm
  have hbf : b ≠ f := hfb.symm
  have hag : a ≠ g := hga.symm
  have hbg : b ≠ g := hgb.symm
  have hfg : f ≠ g := hgf.symm
  have hk : 1 ≤ 3 := by norm_num
  let st : Fin 3 → Fin d → Bool := ![y, flipR y a, flipR y b]
  -- the views
  have mv00 : u.move d (hview .none st y 1) = some f := by
    refine Eq.trans (congrArg (u.move d) ?_) hC
    apply rb_view_eq <;> intro r <;> fin_cases r <;>
      first
        | exact ⟨0, rfl⟩
        | exact ⟨1, rfl⟩
        | exact ⟨2, rfl⟩
  have mv1 : u.move d (hview .none (stW y a b f) (flipR y a) 1) = some g := by
    refine Eq.trans (congrArg (u.move d) ?_) hT
    apply rb_view_eq <;> intro r <;> fin_cases r <;>
      first
        | (refine ⟨0, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨1, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨2, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
  have mv2 : u.move d (hview .none (s1W y a b f g) (flipR y b) 1) = none := by
    refine Eq.trans (congrArg (u.move d) ?_) hQ
    apply rb_view_eq <;> intro r <;> fin_cases r <;>
      first
        | (refine ⟨0, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨1, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨2, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
  have mv3 : u.move d (hview .none (s1W y a b f g) (flipR y f) (Equiv.swap b f)) = none := by
    refine Eq.trans (congrArg (u.move d) ?_) hQ
    apply rb_view_eq <;> intro r <;> fin_cases r <;>
      first
        | (refine ⟨0, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨1, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨2, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
  have mv4 : u.move d (hview .none (s1W y a b f g) (flipR (flipR y a) g) (Equiv.swap h g)) =
      some h := by
    rcases hh with hh | hh <;> rw [hh] at hR ⊢
    all_goals
      refine Eq.trans (congrArg (u.move d) ?_) hR
      apply rb_view_eq <;> intro r <;> fin_cases r <;>
        first
          | (refine ⟨0, ?_⟩
             funext j
             try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
               Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
               Equiv.Perm.one_apply, Equiv.swap_apply_def]
             all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                     simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
             done)
          | (refine ⟨1, ?_⟩
             funext j
             try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
               Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
               Equiv.Perm.one_apply, Equiv.swap_apply_def]
             all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                     simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
             done)
          | (refine ⟨2, ?_⟩
             funext j
             try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
               Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
               Equiv.Perm.one_apply, Equiv.swap_apply_def]
             all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                     simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
             done)
  have mv5 : u.move d (hview .none (stW y a b f) (flipR y b) (Equiv.swap a b)) = some g := by
    refine Eq.trans (congrArg (u.move d) ?_) hT
    apply rb_view_eq <;> intro r <;> fin_cases r <;>
      first
        | (refine ⟨0, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨1, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨2, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
  have mv6 : u.move d (hview .none (s2W y a b f g) (flipR y f)
      (Equiv.swap a b * Equiv.swap b f)) = none := by
    refine Eq.trans (congrArg (u.move d) ?_) hQ
    apply rb_view_eq <;> intro r <;> fin_cases r <;>
      first
        | (refine ⟨0, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨1, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨2, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
  have mv7 : u.move d (hview .none (s2W y a b f g) (flipR y a) (Equiv.swap a b)) = none := by
    refine Eq.trans (congrArg (u.move d) ?_) hQ
    apply rb_view_eq <;> intro r <;> fin_cases r <;>
      first
        | (refine ⟨0, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨1, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨2, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
  have mv8 : u.move d (hview .none (s2W y a b f g) (flipR (flipR y b) g)
      (Equiv.swap a b * Equiv.swap h g)) = some h := by
    rcases hh with hh | hh <;> rw [hh] at hR ⊢
    all_goals
      refine Eq.trans (congrArg (u.move d) ?_) hR
      apply rb_view_eq <;> intro r <;> fin_cases r <;>
        first
          | (refine ⟨0, ?_⟩
             funext j
             try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
               Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
               Equiv.Perm.one_apply, Equiv.swap_apply_def]
             all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                     simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
             done)
          | (refine ⟨1, ?_⟩
             funext j
             try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
               Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
               Equiv.Perm.one_apply, Equiv.swap_apply_def]
             all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                     simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
             done)
          | (refine ⟨2, ?_⟩
             funext j
             try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
               Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
               Equiv.Perm.one_apply, Equiv.swap_apply_def]
             all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                     simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
             done)
  have mv9 : u.move d (hview .none (stW y a b f) (flipR y f) (Equiv.swap a f)) = some g := by
    refine Eq.trans (congrArg (u.move d) ?_) hT
    apply rb_view_eq <;> intro r <;> fin_cases r <;>
      first
        | (refine ⟨0, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨1, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨2, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
  have mv10 : u.move d (hview .none (s0W y a b f g) (flipR y a)
      (Equiv.swap a b * Equiv.swap a f)) = none := by
    refine Eq.trans (congrArg (u.move d) ?_) hQ
    apply rb_view_eq <;> intro r <;> fin_cases r <;>
      first
        | (refine ⟨0, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨1, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨2, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
  have mv11 : u.move d (hview .none (s0W y a b f g) (flipR y b) (Equiv.swap a f)) = none := by
    refine Eq.trans (congrArg (u.move d) ?_) hQ
    apply rb_view_eq <;> intro r <;> fin_cases r <;>
      first
        | (refine ⟨0, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨1, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
        | (refine ⟨2, ?_⟩
           funext j
           try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
             Equiv.Perm.one_apply, Equiv.swap_apply_def]
           all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
             (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
           done)
  have mv0 : u.move d (hview .none (s0W y a b f g) (flipR (flipR y f) g)
      (Equiv.swap a f * Equiv.swap h g)) = some h := by
    rcases hh with hh | hh <;> rw [hh] at hR ⊢
    all_goals
      refine Eq.trans (congrArg (u.move d) ?_) hR
      apply rb_view_eq <;> intro r <;> fin_cases r <;>
        first
          | (refine ⟨0, ?_⟩
             funext j
             try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
               Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
               Equiv.Perm.one_apply, Equiv.swap_apply_def]
             all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                     simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
             done)
          | (refine ⟨1, ?_⟩
             funext j
             try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
               Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
               Equiv.Perm.one_apply, Equiv.swap_apply_def]
             all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                     simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
             done)
          | (refine ⟨2, ?_⟩
             funext j
             try simp only [stW, s1W, s2W, s0W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
               Matrix.head_cons, Matrix.tail_cons, rb_trL, rb_trR, rb_trS, Equiv.Perm.mul_apply,
               Equiv.Perm.one_apply, Equiv.swap_apply_def]
             all_goals (by_cases h1 : j = a <;> [simp [h1, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
               (by_cases h2 : j = b <;> [simp [h2, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                 (by_cases h3 : j = f <;> [simp [h3, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                   (by_cases h4 : j = g <;> [simp [h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg];
                     simp [h1, h2, h3, h4, hab, hba, hfa, haf, hfb, hbf, hga, hag, hgb, hbg, hgf, hfg]])])])])
             done)
  -- the moves
  have shg : Equiv.swap h g h = g := Equiv.swap_apply_left h g
  have sab : Equiv.swap a b g = g := Equiv.swap_apply_of_ne_of_ne hga hgb
  have saf : Equiv.swap a f g = g := Equiv.swap_apply_of_ne_of_ne hga hgf
  have key : ∀ m, m < 12 → tabW y a b f g ((m + 1) % 12) =
      Function.update (tabW y a b f g m) (rbActId 3 hk m)
        (hdest (tabW y a b f g m (rbActId 3 hk m)) (frmW a b f g h m)
          (u.move d (hview .none (tabW y a b f g m) (tabW y a b f g m (rbActId 3 hk m))
            (frmW a b f g h m)))) := by
    intro m hm
    interval_cases m
    · refine rb_stepOf u (s0W y a b f g) (stW y a b f) 0 (Equiv.swap a f * Equiv.swap h g) _ mv0 ?_
      show stW y a b f = Function.update (s0W y a b f g) 0 (hdest (flipR (flipR y f) g) (Equiv.swap a f * Equiv.swap h g) _)
      rw [rb_hdest, Equiv.Perm.mul_apply, shg, saf, rb_ff]
      funext r; fin_cases r <;> rfl
    · refine rb_stepOf u (stW y a b f) (s1W y a b f g) 1 (1) _ mv1 ?_
      show s1W y a b f g = Function.update (stW y a b f) 1 (hdest (flipR y a) (1) _)
      rw [rb_hdest, Equiv.Perm.one_apply]
      funext r; fin_cases r <;> rfl
    · exact rb_stepOf u (s1W y a b f g) (s1W y a b f g) 2 (1) _ mv2
        (by funext r; fin_cases r <;> rfl)
    · exact rb_stepOf u (s1W y a b f g) (s1W y a b f g) 0 (Equiv.swap b f) _ mv3
        (by funext r; fin_cases r <;> rfl)
    · refine rb_stepOf u (s1W y a b f g) (stW y a b f) 1 (Equiv.swap h g) _ mv4 ?_
      show stW y a b f = Function.update (s1W y a b f g) 1 (hdest (flipR (flipR y a) g) (Equiv.swap h g) _)
      rw [rb_hdest, shg, rb_ff]
      funext r; fin_cases r <;> rfl
    · refine rb_stepOf u (stW y a b f) (s2W y a b f g) 2 (Equiv.swap a b) _ mv5 ?_
      show s2W y a b f g = Function.update (stW y a b f) 2 (hdest (flipR y b) (Equiv.swap a b) _)
      rw [rb_hdest, sab]
      funext r; fin_cases r <;> rfl
    · exact rb_stepOf u (s2W y a b f g) (s2W y a b f g) 0 (Equiv.swap a b * Equiv.swap b f) _ mv6
        (by funext r; fin_cases r <;> rfl)
    · exact rb_stepOf u (s2W y a b f g) (s2W y a b f g) 1 (Equiv.swap a b) _ mv7
        (by funext r; fin_cases r <;> rfl)
    · refine rb_stepOf u (s2W y a b f g) (stW y a b f) 2 (Equiv.swap a b * Equiv.swap h g) _ mv8 ?_
      show stW y a b f = Function.update (s2W y a b f g) 2 (hdest (flipR (flipR y b) g) (Equiv.swap a b * Equiv.swap h g) _)
      rw [rb_hdest, Equiv.Perm.mul_apply, shg, sab, rb_ff]
      funext r; fin_cases r <;> rfl
    · refine rb_stepOf u (stW y a b f) (s0W y a b f g) 0 (Equiv.swap a f) _ mv9 ?_
      show s0W y a b f g = Function.update (stW y a b f) 0 (hdest (flipR y f) (Equiv.swap a f) _)
      rw [rb_hdest, saf]
      funext r; fin_cases r <;> rfl
    · exact rb_stepOf u (s0W y a b f g) (s0W y a b f g) 1 (Equiv.swap a b * Equiv.swap a f) _ mv10
        (by funext r; fin_cases r <;> rfl)
    · exact rb_stepOf u (s0W y a b f g) (s0W y a b f g) 2 (Equiv.swap a f) _ mv11
        (by funext r; fin_cases r <;> rfl)
  let pos : ℕ → Fin 3 → Fin d → Bool := fun t => if t = 0 then st else tabW y a b f g (t % 12)
  let F : ℕ → Fin 3 → Equiv.Perm (Fin d) := fun t _ => if t = 0 then 1 else frmW a b f g h (t % 12)
  have hp : ∀ t, pos (t + 1) = tabW y a b f g ((t + 1) % 12) := fun t => by simp [pos]
  have hF : ∀ t r, F (t + 1) r = frmW a b f g h ((t + 1) % 12) :=
    fun t _ => by simp [F]
  have hstep : ∀ t, pos (t + 1) = Function.update (pos t) (rbActId 3 hk t)
      (hdest (pos t (rbActId 3 hk t)) (F t (rbActId 3 hk t))
        (u.move d (hview .none (pos t) (pos t (rbActId 3 hk t)) (F t (rbActId 3 hk t))))) := by
    intro t
    rcases t with _ | t
    · refine rb_stepOf u st (stW y a b f) 0 1 _ mv00 ?_
      rw [rb_hdest]
      funext r; fin_cases r <;> rfl
    · rw [hp (t + 1), hp t]
      simp only [hF]
      have hact : rbActId 3 hk (t + 1) = rbActId 3 hk ((t + 1) % 12) := by
        apply Fin.ext
        simp only [rbActId]
        omega
      rw [hact, show (t + 1 + 1) % 12 = ((t + 1) % 12 + 1) % 12 by omega]
      exact key _ (Nat.mod_lt _ (by norm_num))
  have n0 : flipR y a ≠ flipR y b := rb_flip_ne y hab
  have n1 : flipR (flipR y a) g ≠ flipR y b := rb_P_ne y hab hga
  have n2 : flipR y a ≠ flipR (flipR y b) g := by
    intro hc
    have h1 := congrFun hc a
    simp [flipR, hab, hag] at h1
  refine ⟨3, hk, st, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · intro hs
    refine not_gathers_of_forall (fun t hg => ?_) (hs.2 (rbExec hd hk st u pos F rfl hstep))
    have h12 : pos t 1 = pos t 2 := hg 1 2
    rcases t with _ | t
    · exact n0 h12
    · rw [hp t] at h12
      have hm : (t + 1) % 12 < 12 := Nat.mod_lt _ (by norm_num)
      generalize (t + 1) % 12 = m at h12 hm
      interval_cases m
      all_goals first
        | exact n0 h12
        | exact n1 h12
        | exact n2 h12

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayRBack
