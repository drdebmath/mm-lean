module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0ViewEq
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = toward the far node

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1454
(`path3_bad_endOut_high_cOut_tCentre`, `HypercubeUPath3EndOutHighCOutTA.lean`), split by the
answer `Q` of the rule at the view reached by three single robots in the order `y, x, z`: the
centre leaves along `f` (`hC`), the leaf `x` moves to the centre `y` (`hT`), the endpoint `z`
leaves along `a` (`hE`); then the robot at `flipR y f` (frame `1`) sees `flipR y f`, its
neighbour `y` and `flipR (flipR y a) b` at distance 3.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the bent view moves toward its far node | `path3_bad_endOut_high_cOut_tCentre_qFar` | PROVED |

**Proof.** Three single robots `R0, R1, R2` at `y, x = flipR y a, z = flipR y b`, round-robin
order `R0, R1, R2`.  Write `[S]` for `y` with the coordinates `S` flipped.  Round 0: `R0` sees the
view of `hC` (frame `1`) and moves to `[f]`.  Then a lasso of period 6 (`qfCfg`, `qfPos`):
`[f],[a],[b]` (R1, frame `1`, view of `hT`, to `[]`); `[f],[],[b]` (R2, a frame `π` with
`π a = b, π b = f, π e = a`, view of `hE`, to `[a,b]`); `[f],[],[a,b]` (R0, frame `swap a g`,
view of `hQ`, to `[a,f]`); then the same three rounds translated by `e_a` (`qf_step_tr`: a
translation of the configuration and of the robot leaves the view unchanged and translates the
destination), which brings back `[f],[a],[b]`.  The robots `R1` (on `[]` or `[a]`) and `R2` (on
`[b]` or `[a,b]`) differ in the coordinate `b` for ever.  `hA` and `4 ≤ d` are not needed.
Helpers of `HypercubeUPath3.lean` §1 copied under the prefix `qf`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQFar

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-! ## Helpers (copied from `HypercubeUPath3.lean` §1 under new names) -/

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def qfActId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

/-- The round robin `0, 1, …, k - 1`. -/
def qfSched (k : ℕ) (hk : 1 ≤ k) : MobilityMatters.Schedule.RoundSchedule (Fin k) :=
  fun t => {qfActId k hk t}

/-- The round robin `qfSched k hk` is a schedule the variant `hypercube_rr` admits
(`axes_hypercube_rr`: sequential scheduler, round-robin order): every round activates exactly one
robot (`{qfActId k hk t}`), every robot `a` is activated again at the round `t * k + a ≥ t`, and
the robot of round `t` is `π (t % k)` for the identity permutation `π = 1`.  Used as the field
`sched` of `qfExec`. -/
theorem qfSched_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (qfSched k hk) := by
  show MobilityMatters.Schedule.IsSequential (qfSched k hk) ∧
    RoundRobin (qfSched k hk)
  refine ⟨⟨fun t => ⟨qfActId k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({qfActId k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [qfActId, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({qfActId k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1; ext; simp [qfActId, hj]

/-- An execution from a recursion, one robot per round in the order `0, 1, …, k - 1`. -/
def qfExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → Fin d → Bool) (u : HRule)
    (pos : ℕ → Fin k → Fin d → Bool) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (qfActId k hk t)
      (hdest (pos t (qfActId k hk t)) (F t (qfActId k hk t))
        (u.move d (hview .none (pos t) (pos t (qfActId k hk t)) (F t (qfActId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := qfSched k hk
  frame := F
  start := h0
  sched := qfSched_ok k hk
  step_active t j hj := by
    have hj' : j = qfActId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ qfActId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem qf_hview_none {d k : ℕ} (c : Fin k → Fin d → Bool) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone.hview_none c p π z

/-- Two configurations with the same occupied nodes give the same view. -/
theorem qf_view_eq {d k k' : ℕ} (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool)
    (p p' : Fin d → Bool) (π π' : Equiv.Perm (Fin d))
    (h : ∀ z, (∃ r, c r = hframe p π z) ↔ (∃ r, c' r = hframe p' π' z)) :
    hview .none c p π = hview .none c' p' π' :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0ViewEq.view_eq c c' p p' π π' h

/-! ## Words, frames and translations -/

/-- The frame word at which a robot at `p` with frame `π` sees the node `o`. -/
def qfW {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (o : Fin d → Bool) :
    Fin d → Bool := fun j => xor (p (π j)) (o (π j))

/-- The node `o` is the frame word `z` of a robot at `p` with frame `π` (`o = hframe p π z`) iff
`z` is the word `qfW p π o` at which that robot sees `o`: `hframe p π` and `qfW p π` are inverse
bijections.  Used by `qf_view_match` to compare views through frame words. -/
theorem qf_frame_iff {d : ℕ} (p o z : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    o = hframe p π z ↔ z = qfW p π o := by
  constructor
  · intro h
    subst h
    funext j
    simp only [qfW, hframe, Equiv.symm_apply_apply]
    cases p (π j) <;> cases z j <;> rfl
  · intro h
    subst h
    funext i
    simp only [qfW, hframe, Equiv.apply_symm_apply]
    cases p i <;> cases o i <;> rfl

/-- Views agree when the frame words of the occupied nodes match both ways. -/
theorem qf_view_match {d : ℕ} (c c' : Fin 3 → Fin d → Bool) (p p' : Fin d → Bool)
    (π π' : Equiv.Perm (Fin d))
    (h1 : ∀ r, ∃ r', qfW p π (c r) = qfW p' π' (c' r'))
    (h2 : ∀ r', ∃ r, qfW p π (c r) = qfW p' π' (c' r')) :
    hview .none c p π = hview .none c' p' π' := by
  apply qf_view_eq
  intro z
  simp only [qf_frame_iff]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨r', h⟩ := h1 r
    exact ⟨r', hr.trans h⟩
  · rintro ⟨r', hr⟩
    obtain ⟨r, h⟩ := h2 r'
    exact ⟨r, hr.trans h.symm⟩

/-- If the permutation `π` sends `x` to `w`, then `π j = w` iff `j = x` (as `decide`s).  Rewrites
the flipped coordinate of `flipR` inside the frame-word computations of the main proof. -/
theorem qf_dp {d : ℕ} {π : Equiv.Perm (Fin d)} {x w : Fin d} (h : π x = w) (j : Fin d) :
    decide (π j = w) = decide (j = x) := by
  subst h
  simp

/-- The answer `some j`, read by a robot at `p` with frame `π`, moves it to `p` with the
coordinate `π j` flipped. -/
theorem qf_hdest_some {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip.hdest_some_xor p π j

/-- Flips of two coordinates commute. -/
theorem qf_flip_comm {d : ℕ} (p : Fin d → Bool) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm.flip_comm p i j

/-- Flipping one coordinate is injective: `flipR p i = flipR q i` iff `p = q`. -/
theorem qf_flip_inj {d : ℕ} (p q : Fin d → Bool) (i : Fin d) : flipR p i = flipR q i ↔ p = q := by
  constructor
  · intro h
    have := congrArg (fun w => flipR w i) h
    simpa only [flipR_flipR] using this
  · rintro rfl; rfl

/-- A robot moved to `flipR p a` with the same frame `π` sees each frame word `z` at the node
`hframe p π z` with the coordinate `a` flipped (translation by `e_a` commutes with the frame). -/
theorem qf_flip_hframe {d : ℕ} (p z : Fin d → Bool) (π : Equiv.Perm (Fin d)) (a : Fin d) :
    hframe (flipR p a) π z = flipR (hframe p π z) a := by
  funext i
  simp only [hframe, flipR]
  cases p i <;> cases z (π.symm i) <;> cases decide (i = a) <;> rfl

/-- A configuration translated by `e_a`. -/
def qfTr {d : ℕ} (a : Fin d) (c : Fin 3 → Fin d → Bool) : Fin 3 → Fin d → Bool :=
  fun r => flipR (c r) a

/-- The configuration translated by `e_a` iff `n` is odd. -/
def qfTrI {d : ℕ} (a : Fin d) (n : ℕ) (c : Fin 3 → Fin d → Bool) : Fin 3 → Fin d → Bool :=
  if n % 2 = 0 then c else qfTr a c

/-- One round: robot `r` with frame `π` acts on `c` and the result is `c'`. -/
def QfStp (u : HRule) {d : ℕ} (c : Fin 3 → Fin d → Bool) (r : Fin 3) (π : Equiv.Perm (Fin d))
    (c' : Fin 3 → Fin d → Bool) : Prop :=
  c' = Function.update c r (hdest (c r) π (u.move d (hview .none c (c r) π)))

/-- Translating the configuration and the robot's node by `e_a` leaves the view (no multiplicity
detection, frame `π`) unchanged. -/
theorem qf_view_tr {d : ℕ} (a : Fin d) (c : Fin 3 → Fin d → Bool) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) : hview .none (qfTr a c) (flipR p a) π = hview .none c p π := by
  apply qf_view_eq
  intro z
  simp only [qfTr, qf_flip_hframe, qf_flip_inj]

/-- Translating the robot's node by `e_a` translates its destination by `e_a`, for every answer
`m` (stay or a coordinate) and frame `π`. -/
theorem qf_hdest_tr {d : ℕ} (a : Fin d) (p : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) : hdest (flipR p a) π m = flipR (hdest p π m) a := by
  cases m with
  | none => rfl
  | some j => exact qf_flip_hframe p _ π a

/-- Translating by `e_a` commutes with moving robot `r` to `v`: the translated robot goes to
`flipR v a`. -/
theorem qf_tr_update {d : ℕ} (a : Fin d) (c : Fin 3 → Fin d → Bool) (r : Fin 3)
    (v : Fin d → Bool) :
    qfTr a (Function.update c r v) = Function.update (qfTr a c) r (flipR v a) := by
  funext r'
  by_cases h : r' = r
  · subst h; simp [qfTr]
  · simp [qfTr, Function.update_of_ne h]

/-- Translating a configuration twice by `e_a` gives it back. -/
theorem qf_tr_tr {d : ℕ} (a : Fin d) (c : Fin 3 → Fin d → Bool) : qfTr a (qfTr a c) = c := by
  funext r
  simp only [qfTr, flipR_flipR]

/-- **Translation invariance of a round.**  If robot `r` with frame `π` turns `c` into `c'`, then
it turns `qfTr a c` into `qfTr a c'` with the same frame (`qf_view_tr`, `qf_hdest_tr`,
`qf_tr_update`).  This lets the three rounds `S0, S1, S2` of the main proof repeat after the
lasso has been translated by `e_a`. -/
theorem qf_step_tr (u : HRule) {d : ℕ} (a : Fin d) {c c' : Fin 3 → Fin d → Bool} {r : Fin 3}
    {π : Equiv.Perm (Fin d)} (h : QfStp u c r π c') : QfStp u (qfTr a c) r π (qfTr a c') := by
  unfold QfStp at *
  rw [h]
  show _ = Function.update (qfTr a c) r (hdest (flipR (c r) a) π
    (u.move d (hview .none (qfTr a c) (flipR (c r) a) π)))
  rw [qf_view_tr, qf_hdest_tr, qf_tr_update]

/-- `qf_step_tr` for the translation `qfTrI a n` (by `e_a` iff `n` is odd). -/
theorem qf_step_trI (u : HRule) {d : ℕ} (a : Fin d) (n : ℕ) {c c' : Fin 3 → Fin d → Bool}
    {r : Fin 3} {π : Equiv.Perm (Fin d)} (h : QfStp u c r π c') :
    QfStp u (qfTrI a n c) r π (qfTrI a n c') := by
  unfold qfTrI
  split_ifs
  · exact h
  · exact qf_step_tr u a h

/-- One more period translates once more: `qfTrI a (n + 1) c = qfTrI a n (qfTr a c)` (two
translations by `e_a` cancel, `qf_tr_tr`). -/
theorem qf_trI_succ {d : ℕ} (a : Fin d) (n : ℕ) (c : Fin 3 → Fin d → Bool) :
    qfTrI a (n + 1) c = qfTrI a n (qfTr a c) := by
  unfold qfTrI
  split_ifs with h1 h2 h2
  · omega
  · exact (qf_tr_tr a c).symm
  · rfl
  · omega

/-- For `a ≠ b`, the translations `qfTrI a n` do not change the coordinate `b` of any robot.
Used to show that robots `1` and `2` differ in the coordinate `b` in every round. -/
theorem qf_trI_b {d : ℕ} (a b : Fin d) (hab : a ≠ b) (n : ℕ) (c : Fin 3 → Fin d → Bool)
    (r : Fin 3) : qfTrI a n c r b = c r b := by
  unfold qfTrI
  split_ifs
  · rfl
  · simp [qfTr, flipR, Ne.symm hab]

/-- A permutation with three prescribed values. -/
theorem qf_perm3 {d : ℕ} (a b e p q r : Fin d) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ π : Equiv.Perm (Fin d), π a = p ∧ π b = q ∧ π e = r := by
  let π1 := Equiv.swap a p
  let π2 := Equiv.swap (π1 b) q
  let π3 := Equiv.swap ((π2 * π1) e) r
  have h1a : π1 a = p := Equiv.swap_apply_left a p
  have hb1 : π1 b ≠ p := fun h => hab (π1.injective (h1a.trans h.symm))
  have h21a : (π2 * π1) a = p := by
    show π2 (π1 a) = p
    rw [h1a]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb1) hpq
  have h21b : (π2 * π1) b = q := Equiv.swap_apply_left _ _
  have he1 : (π2 * π1) e ≠ p := fun h => hae ((π2 * π1).injective (h21a.trans h.symm))
  have he2 : (π2 * π1) e ≠ q := fun h => hbe ((π2 * π1).injective (h21b.trans h.symm))
  refine ⟨π3 * π2 * π1, ?_, ?_, ?_⟩
  · show π3 ((π2 * π1) a) = p
    rw [h21a]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm he1) hpr
  · show π3 ((π2 * π1) b) = q
    rw [h21b]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm he2) hqr
  · show π3 ((π2 * π1) e) = r
    exact Equiv.swap_apply_left _ _

/-- The three configurations of the lasso before translation. -/
def qfCfg {d : ℕ} (y : Fin d → Bool) (a b f : Fin d) (k : ℕ) : Fin 3 → Fin d → Bool :=
  if k = 0 then ![flipR y f, flipR y a, flipR y b]
  else if k = 1 then ![flipR y f, y, flipR y b]
  else ![flipR y f, y, flipR (flipR y a) b]

/-- The positions: the start, then the lasso of period 6. -/
def qfPos {d : ℕ} (y : Fin d → Bool) (a b f : Fin d) : ℕ → Fin 3 → Fin d → Bool
  | 0 => ![y, flipR y a, flipR y b]
  | n + 1 => qfTrI a (n / 3) (qfCfg y a b f (n % 3))

/-- The frames: `1` in round 0, then `swap a g`, `1`, `π` for the robots `0, 1, 2`. -/
def qfFr {d : ℕ} (σ π : Equiv.Perm (Fin d)) : ℕ → Fin 3 → Equiv.Perm (Fin d)
  | 0 => fun _ => 1
  | _ + 1 => ![σ, 1, π]

/-- **The case `Q` = toward the far node** ([Cicerone2025Gathering] Corollary 1 p.8, the `P₃`
occupancy is not gatherable).  For a rule `u` on `Q_d` whose answers at the views of the
three-node path `flipR y a, y, flipR y b` are: the centre leaves the square along `f ∉ {a, b}`
(`hC`), the endpoint leaves along `e ∉ {a, b}` (`hE`), the star leaf `flipR y a` of
`flipR y a, flipR y b, flipR y f` moves to the centre `y` (`hT`), and the robot at `flipR y f`
seeing `y` and `flipR (flipR y a) b` moves along `g ∈ {a, b}` (`hQ`, frame `1`): some placement
(three robots at `y, flipR y a, flipR y b`) of the occupancy `{flipR y a, y, flipR y b}` is not
gathered by `u` under round robin.  The hypotheses `hA` and `4 ≤ d` are not used in the proof. -/
theorem path3_bad_endOut_high_cOut_tCentre_qFar (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (g : Fin d) (hg : g = a ∨ g = b)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some g) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hk : 1 ≤ 3 := by norm_num
  obtain ⟨π, hπa, hπb, hπe⟩ :=
    qf_perm3 a b e b f a hab (Ne.symm hea) (Ne.symm heb) (Ne.symm hfb) (Ne.symm hab) hfa
  let σ : Equiv.Perm (Fin d) := Equiv.swap a g
  have hσg : σ g = a := Equiv.swap_apply_right a g
  -- round 0: the centre leaves along `f`
  have Si : QfStp u (qfPos y a b f 0) 0 1 (qfCfg y a b f 0) := by
    have hv : hview .none (qfPos y a b f 0) y 1 = hview .none ![flipR y a, y, flipR y b] y 1 :=
      qf_view_match _ _ _ _ _ _
        (fun r => by fin_cases r; exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩])
        (fun r => by fin_cases r; exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩])
    show _ = Function.update (qfPos y a b f 0) 0 (hdest y 1 (u.move d (hview .none (qfPos y a b f 0) y 1)))
    rw [hv, hC, qf_hdest_some]
    funext r; fin_cases r <;> rfl
  -- the star: the leaf `[a]` moves to the centre `y`
  have S0 : QfStp u (qfCfg y a b f 0) 1 1 (qfCfg y a b f 1) := by
    have hv : hview .none (qfCfg y a b f 0) (flipR y a) 1 =
        hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1 :=
      qf_view_match _ _ _ _ _ _
        (fun r => by fin_cases r; exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩])
        (fun r => by fin_cases r; exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩])
    show _ = Function.update (qfCfg y a b f 0) 1
      (hdest (flipR y a) 1 (u.move d (hview .none (qfCfg y a b f 0) (flipR y a) 1)))
    rw [hv, hT, qf_hdest_some]
    funext r; fin_cases r
    · rfl
    · exact (flipR_flipR y a).symm
    · rfl
  -- the endpoint `[b]` of the path `[f], [], [b]` leaves along `a` (frame `π`)
  have S1 : QfStp u (qfCfg y a b f 1) 2 π (qfCfg y a b f 2) := by
    have w0 : qfW (flipR y b) π (flipR y f) = qfW (flipR y a) 1 (flipR y b) := by
      funext j
      simp only [qfW, flipR, Equiv.Perm.one_apply, qf_dp hπa, qf_dp hπb]
      cases y (π j) <;> cases y j <;> by_cases h1 : j = a <;> by_cases h2 : j = b <;>
        simp [h1, h2, hab, Ne.symm hab]
    have w1 : qfW (flipR y b) π y = qfW (flipR y a) 1 y := by
      funext j
      simp only [qfW, flipR, Equiv.Perm.one_apply, qf_dp hπa]
      cases y (π j) <;> cases y j <;> by_cases h1 : j = a <;> simp [h1]
    have w2 : qfW (flipR y b) π (flipR y b) = qfW (flipR y a) 1 (flipR y a) := by
      funext j
      simp only [qfW, Bool.xor_self]
    have hv : hview .none (qfCfg y a b f 1) (flipR y b) π =
        hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 :=
      qf_view_match _ _ _ _ _ _
        (fun r => by fin_cases r; exacts [⟨2, w0⟩, ⟨1, w1⟩, ⟨0, w2⟩])
        (fun r => by fin_cases r; exacts [⟨2, w2⟩, ⟨1, w1⟩, ⟨0, w0⟩])
    show _ = Function.update (qfCfg y a b f 1) 2
      (hdest (flipR y b) π (u.move d (hview .none (qfCfg y a b f 1) (flipR y b) π)))
    rw [hv, hE, qf_hdest_some, hπe]
    funext r; fin_cases r
    · rfl
    · rfl
    · exact (qf_flip_comm y b a).symm
  -- the robot at `[f]` sees the view `Q` (frame `swap a g`) and moves to `[a, f]`
  have S2 : QfStp u (qfCfg y a b f 2) 0 σ (qfTr a (qfCfg y a b f 0)) := by
    have hv : u.move d (hview .none (qfCfg y a b f 2) (flipR y f) σ) = some g := by
      rcases hg with rfl | rfl
      · have : σ = 1 := Equiv.swap_self _
        rw [this]; exact hQ
      · rw [← hQ]
        congr 1
        have hσa : σ a = g := Equiv.swap_apply_left a g
        have hσf : σ f = f := Equiv.swap_apply_of_ne_of_ne hfa hfb
        have hc2 : qfCfg y a g f 2 = ![flipR y f, y, flipR (flipR y a) g] := by
          unfold qfCfg; simp
        rw [hc2]
        have w : ∀ r, qfW (flipR y f) σ (![flipR y f, y, flipR (flipR y a) g] r) =
            qfW (flipR y f) 1 (![flipR y f, y, flipR (flipR y a) g] r) := by
          intro r
          fin_cases r
          · show qfW (flipR y f) σ (flipR y f) = qfW (flipR y f) 1 (flipR y f)
            funext j; simp only [qfW, Bool.xor_self]
          · show qfW (flipR y f) σ y = qfW (flipR y f) 1 y
            funext j
            simp only [qfW, flipR, Equiv.Perm.one_apply, qf_dp hσf]
            cases y (σ j) <;> cases y j <;> by_cases h1 : j = f <;> simp [h1]
          · show qfW (flipR y f) σ (flipR (flipR y a) g) =
              qfW (flipR y f) 1 (flipR (flipR y a) g)
            funext j
            simp only [qfW, flipR, Equiv.Perm.one_apply, qf_dp hσf, qf_dp hσa, qf_dp hσg]
            cases y (σ j) <;> cases y j <;> by_cases h1 : j = f <;> by_cases h2 : j = a <;>
              by_cases h3 : j = g <;>
              simp [h1, h2, h3, hfa, hfb, hab, Ne.symm hfa, Ne.symm hfb, Ne.symm hab]
        exact qf_view_match _ _ _ _ _ _ (fun r => ⟨r, w r⟩) (fun r => ⟨r, w r⟩)
    show _ = Function.update (qfCfg y a b f 2) 0
      (hdest (flipR y f) σ (u.move d (hview .none (qfCfg y a b f 2) (flipR y f) σ)))
    rw [hv, qf_hdest_some, hσg]
    funext r; fin_cases r
    · rfl
    · exact flipR_flipR y a
    · exact qf_flip_comm y b a
  -- the execution
  have hS : ∀ t, QfStp u (qfPos y a b f t) (qfActId 3 hk t) (qfFr σ π t (qfActId 3 hk t))
      (qfPos y a b f (t + 1)) := by
    intro t
    cases t with
    | zero => exact Si
    | succ n =>
      have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases h3 with h | h | h
      · have hid : qfActId 3 hk (n + 1) = 1 := Fin.ext (by simp [qfActId]; omega)
        have e1 : qfPos y a b f (n + 1) = qfTrI a (n / 3) (qfCfg y a b f 0) := by
          simp only [qfPos, h]
        have e2 : qfPos y a b f (n + 1 + 1) = qfTrI a (n / 3) (qfCfg y a b f 1) := by
          simp only [qfPos]
          rw [show (n + 1) / 3 = n / 3 by omega, show (n + 1) % 3 = 1 by omega]
        rw [hid, e1, e2]
        exact qf_step_trI u a _ S0
      · have hid : qfActId 3 hk (n + 1) = 2 := Fin.ext (by simp [qfActId]; omega)
        have e1 : qfPos y a b f (n + 1) = qfTrI a (n / 3) (qfCfg y a b f 1) := by
          simp only [qfPos, h]
        have e2 : qfPos y a b f (n + 1 + 1) = qfTrI a (n / 3) (qfCfg y a b f 2) := by
          simp only [qfPos]
          rw [show (n + 1) / 3 = n / 3 by omega, show (n + 1) % 3 = 2 by omega]
        rw [hid, e1, e2]
        exact qf_step_trI u a _ S1
      · have hid : qfActId 3 hk (n + 1) = 0 := Fin.ext (by simp [qfActId]; omega)
        have e1 : qfPos y a b f (n + 1) = qfTrI a (n / 3) (qfCfg y a b f 2) := by
          simp only [qfPos, h]
        have e2 : qfPos y a b f (n + 1 + 1) = qfTrI a (n / 3) (qfTr a (qfCfg y a b f 0)) := by
          simp only [qfPos]
          rw [show (n + 1) / 3 = n / 3 + 1 by omega, show (n + 1) % 3 = 0 by omega,
            qf_trI_succ]
        rw [hid, e1, e2]
        exact qf_step_trI u a _ S2
  -- robots 1 and 2 differ in the coordinate `b`
  have hb1 : ∀ k, qfCfg y a b f k 1 b = y b := by
    intro k
    unfold qfCfg
    split_ifs <;> simp [flipR, Ne.symm hab]
  have hb2 : ∀ k, qfCfg y a b f k 2 b = !y b := by
    intro k
    unfold qfCfg
    split_ifs <;> simp [flipR, Ne.symm hab]
  refine ⟨3, hk, qfPos y a b f 0, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · intro hs
    refine not_gathers_of_forall (fun t hg' => ?_)
      (hs.2 (qfExec hd hk _ u (qfPos y a b f) (qfFr σ π) rfl hS))
    have h12 := congrFun (hg' 1 2) b
    simp only [qfExec] at h12
    cases t with
    | zero =>
      simp [qfPos, flipR, Ne.symm hab] at h12
    | succ n =>
      simp only [qfPos, qf_trI_b a b hab, hb1, hb2] at h12
      cases y b <;> simp at h12

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQFar
