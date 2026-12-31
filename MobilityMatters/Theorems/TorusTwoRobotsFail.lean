module

public import MobilityMatters.Assemble.LuminousTorus

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Two robots cannot explore a torus perpetually (`φ = 2`, FSYNC)

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting file of row proofs.
`two_robots_fail` is used by `Survey/ExplorationLuminous/GeneratedTorusLower.lean` for
`obligation_lb_Darwich2023Torus_torus_fsync_perpetual_phi2_0` and
`obligation_lb_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_0` (and the lower halves of the
agent optimality rows), and, carried to `φ = 1` by `TorusPhi1Reduction`, by `GeneratedTorusPhi1.lean`
for `obligation_lb_Darwich2023Torus_torus_fsync_perpetual_0`, `_chirality_0`;
`TorusThreeOneColourFail` builds on it.  Reachable (root import).

[Darwich2023Torus], Theorem 1, in the torus model of `Assemble/LuminousTorus.lean`: **no
algorithm of at most two robots (any number of colours) explores every admitted torus
perpetually**, with or without chirality (`two_robots_fail`).  For an algorithm with `k` colours
the failing torus is the `N × N` torus with `N = 625 k² + 9` (its sides are at least `2 · 2 + 1`,
so the algorithm admits it).

**The adversary** (`strat`) chooses the frames as a function of the configuration:

* while the two robots are **near** (`Near`: the second robot is within Manhattan distance two
  of the first, so each sees the other or they share a node), the canonical frames;
* when they are **not near**, each robot sees an empty neighbourhood, so every frame realises its
  view; the adversary turns every move into a **horizontal** one, robot 0 to the west and robot 1
  to the east when the horizontal offset `dx` of robot 1 is one of `0, …, 4`, and the opposite
  otherwise (`isoFrame`, `east`).

**Once not near, never near again** (`iso_keep`, `iso_step`): the offset `dx` moves by at most
two per round, towards larger values from `0, …, 4`, towards smaller values otherwise, so it never
enters the window of the Manhattan ball.  The robots then move horizontally only, and stay in two
rows: a node of a third row is never visited again.

**Near for ever** (`near_step`): the offset of the second robot is a vector `o` of the Manhattan
ball, and the round is a function of the relative state `(o, colours)` alone (the views are those
of the plane, `pview`), which ranges over a set of `25 k²` values.  So the relative state repeats
after at most `25 k²` rounds, and from then on the run translates by a fixed vector `V` in every
period.  The nodes visited after that are among `P · N · 25 < N²` nodes (`P ≤ 25 k²` the
period): one node is never visited again.

One robot alone always sees an empty neighbourhood, and the same horizontal frames keep it on
its row (`one_robot_fail`).
-/

namespace MobilityMatters.Theorems.TorusTwoRobotsFail

open MobilityMatters.Assemble.LuminousTorus

/-! ## Plane offsets on the torus -/

/-- The image of a plane offset on the `N × N` torus. -/
def proj (N : ℕ) (x : ℤ × ℤ) : Pos N N := ((x.1 : ZMod N), (x.2 : ZMod N))

lemma shift_eq {N : ℕ} (p : Pos N N) (o : ℤ × ℤ) : shift p o = p + proj N o := rfl

lemma proj_add {N : ℕ} (x y : ℤ × ℤ) : proj N (x + y) = proj N x + proj N y := by
  ext <;> simp [proj]

lemma proj_sub {N : ℕ} (x y : ℤ × ℤ) : proj N (x - y) = proj N x - proj N y := by
  ext <;> simp [proj]

lemma proj_neg {N : ℕ} (x : ℤ × ℤ) : proj N (-x) = - proj N x := by
  ext <;> simp [proj]

@[simp] lemma proj_zero {N : ℕ} : proj N (0 : ℤ × ℤ) = 0 := by
  ext <;> simp [proj]

/-- The offsets in the box of radius `m` (sup norm). -/
def Sm (m : ℤ) (x : ℤ × ℤ) : Prop := -m ≤ x.1 ∧ x.1 ≤ m ∧ -m ≤ x.2 ∧ x.2 ≤ m

/-- The offsets of the Manhattan ball of radius two (linear constraints, for `omega`). -/
def Ball (o : ℤ × ℤ) : Prop :=
  o.1 + o.2 ≤ 2 ∧ o.1 - o.2 ≤ 2 ∧ -o.1 + o.2 ≤ 2 ∧ -o.1 - o.2 ≤ 2

instance (o : ℤ × ℤ) : Decidable (Ball o) := by unfold Ball; infer_instance
instance (m : ℤ) (x : ℤ × ℤ) : Decidable (Sm m x) := by unfold Sm; infer_instance

lemma int_cast_inj {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = (b : ZMod N)) (h1 : a - b < N)
    (h2 : b - a < N) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).1 h
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

/-- **Small offsets are faithful on a large torus.** -/
lemma proj_inj {N : ℕ} (hN : 9 ≤ N) {x y : ℤ × ℤ} (h : proj N x = proj N y)
    (hs : Sm 8 (x - y)) : x = y := by
  simp only [proj, Prod.mk.injEq] at h
  simp only [Sm, Prod.fst_sub, Prod.snd_sub] at hs
  have hN' : (9 : ℤ) ≤ N := by exact_mod_cast hN
  exact Prod.ext (int_cast_inj h.1 (by omega) (by omega)) (int_cast_inj h.2 (by omega) (by omega))

/-! ## Facts about the frames, checked by `decide` -/

/-- Every place of the view stands for a nonzero offset of the Manhattan ball, in every frame;
the node between a far offset and the robot is a nonzero offset of the ball too. -/
lemma act_slot_facts : ∀ g : Fin 8, ∀ i : Fin 12,
    Sm 2 (act g (slot i)) ∧ Ball (act g (slot i)) ∧ act g (slot i) ≠ (0, 0) ∧
      (isFar (act g (slot i)) = true →
        Ball (half (act g (slot i))) ∧ half (act g (slot i)) ≠ (0, 0) ∧
          Sm 1 (half (act g (slot i)))) := by
  decide

/-- A move, in any frame, is a step of length at most one. -/
lemma act_move_small (g : Fin 8) (m : TMove) : Sm 1 (act g m.vec) := by
  cases m with
  | stay => revert g; decide
  | step d => revert g d; decide

/-- The frames that turn a step into a horizontal one: a rotation, so a frame with or without
chirality. -/
def hor (d : Fin 4) (e : Bool) : Fin 8 :=
  match d.val, e with
  | 0, true => 0
  | 0, false => 2
  | 1, true => 3
  | 1, false => 1
  | 2, true => 2
  | 2, false => 0
  | 3, true => 1
  | _, _ => 3

/-- The frame of the adversary for a robot that sees nobody: the move becomes a step to the east
(`e = true`) or to the west. -/
def isoFrame : TMove → Bool → Fin 8
  | .stay, _ => 0
  | .step d, e => hor d e

lemma isoFrame_rot (m : TMove) (e : Bool) : isoFrame m e ∈ rotFrames := by
  cases m with
  | stay => revert e; decide
  | step d => revert d e; decide

lemma isoFrame_mem (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (m : TMove)
    (e : Bool) : isoFrame m e ∈ F := by
  rcases hF with rfl | rfl
  · have := isoFrame_rot m e
    revert this; generalize isoFrame m e = g; revert g; decide
  · exact isoFrame_rot m e

lemma isoFrame_move (m : TMove) (e : Bool) :
    act (isoFrame m e) m.vec = (0, 0) ∨ act (isoFrame m e) m.vec = (if e then 1 else -1, 0) := by
  cases m with
  | stay => revert e; decide
  | step d => revert d e; decide

lemma frames_ne (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) : F ≠ [] := by
  rcases hF with rfl | rfl <;> decide

/-! ## Canonical views depend only on the places of the view -/

lemma viewIn_congr {N1 N2 : ℤ × ℤ → TCell} (h : ∀ g i, N1 (act g (slot i)) = N2 (act g (slot i)))
    (g : Fin 8) : viewIn g N1 = viewIn g N2 := by
  funext i; exact h g i

lemma leastOf_congr {N1 N2 : ℤ × ℤ → TCell} (h : ∀ g i, N1 (act g (slot i)) = N2 (act g (slot i)))
    (l : List (Fin 8)) : leastOf N1 l = leastOf N2 l := by
  have hb : better N1 = better N2 := by
    funext p g; simp only [better, viewIn_congr h]
  cases l with
  | nil => simp only [leastOf, viewIn_congr h]
  | cons g rest => simp only [leastOf, viewIn_congr h, hb]

lemma canonF_congr (F : List (Fin 8)) {N1 N2 : ℤ × ℤ → TCell}
    (h : ∀ g i, N1 (act g (slot i)) = N2 (act g (slot i))) : canonF F N1 = canonF F N2 := by
  simp only [canonF, leastOf_congr h]

lemma canonFrame_congr (F : List (Fin 8)) {N1 N2 : ℤ × ℤ → TCell}
    (h : ∀ g i, N1 (act g (slot i)) = N2 (act g (slot i))) :
    canonFrame F N1 = canonFrame F N2 := by
  simp only [canonFrame, leastOf_congr h]

/-- **A constant neighbourhood is realised by every frame.** -/
lemma viewIn_const (F : List (Fin 8)) (hF : F ≠ []) {Nb : ℤ × ℤ → TCell} {E : TCell}
    (h : ∀ g i, Nb (act g (slot i)) = E) (g : Fin 8) : viewIn g Nb = canonF F Nb := by
  rw [← (canonFrame_spec F hF Nb).2]
  funext i
  simp only [viewIn, h]

/-! ## Two robots: counts and occupation -/

section two

variable {N k : ℕ}

lemma countT_two (c : TConfig N N k 2) (q : Pos N N) (j : Fin k) :
    countT c q j = (if (c 0).pos = q ∧ (c 0).col = j then 1 else 0) +
      (if (c 1).pos = q ∧ (c 1).col = j then 1 else 0) := by
  unfold countT
  rw [Finset.card_filter, Fin.sum_univ_two]

lemma occT_two (c : TConfig N N k 2) (q : Pos N N) : occT c q ↔ (c 0).pos = q ∨ (c 1).pos = q := by
  unfold occT; exact Fin.exists_fin_two

/-- The number of robots of colour `j` on the plane node `x`, for two robots at `q0`, `q1` of
colours `a`, `b`. -/
def pcount (k : ℕ) (q0 q1 : ℤ × ℤ) (a b : Fin k) (x : ℤ × ℤ) (j : Fin k) : ℕ :=
  (if q0 = x ∧ a = j then 1 else 0) + (if q1 = x ∧ b = j then 1 else 0)

/-- What a robot at the plane node `p` sees at the offset `o`, for two robots at `q0`, `q1`. -/
def pcell (k : ℕ) (q0 q1 : ℤ × ℤ) (a b : Fin k) (p : ℤ × ℤ) (o : ℤ × ℤ) : TCell :=
  if isFar o = true ∧ (q0 = p + half o ∨ q1 = p + half o) then .hidden
  else .node (List.ofFn (pcount k q0 q1 a b (p + o)))

lemma half_small {o : ℤ × ℤ} (ho : Sm 2 o) : Sm 1 (half o) := by
  simp only [Sm, half] at *; omega

/-- **The torus neighbourhood is the plane one**, for two robots close to each other on a large
torus. -/
lemma wcell_plane (hN : 9 ≤ N) (c : TConfig N N k 2) (base : Pos N N) (q0 q1 p : ℤ × ℤ)
    (h0 : (c 0).pos = base + proj N q0) (h1 : (c 1).pos = base + proj N q1)
    (hp0 : Sm 4 (q0 - p)) (hp1 : Sm 4 (q1 - p)) (o : ℤ × ℤ) (ho : Sm 2 o) :
    wcell c (base + proj N p) o = pcell k q0 q1 (c 0).col (c 1).col p o := by
  have hh := half_small ho
  have key : ∀ q x : ℤ × ℤ, Sm 8 (q - x) → (base + proj N q = base + proj N x ↔ q = x) := by
    intro q x hs
    constructor
    · intro h; exact proj_inj hN (add_left_cancel h) hs
    · rintro rfl; rfl
  have e1 : shift (base + proj N p) (half o) = base + proj N (p + half o) := by
    rw [shift_eq, proj_add, add_assoc]
  have e2 : shift (base + proj N p) o = base + proj N (p + o) := by
    rw [shift_eq, proj_add, add_assoc]
  have s1 : ∀ q : ℤ × ℤ, Sm 4 (q - p) → Sm 8 (q - (p + half o)) := by
    intro q hq; simp only [Sm, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
  have s2 : ∀ q : ℤ × ℤ, Sm 4 (q - p) → Sm 8 (q - (p + o)) := by
    intro q hq; simp only [Sm, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
  have k0h := key _ _ (s1 _ hp0)
  have k1h := key _ _ (s1 _ hp1)
  have k0o := key _ _ (s2 _ hp0)
  have k1o := key _ _ (s2 _ hp1)
  rw [← h0] at k0h k0o
  rw [← h1] at k1h k1o
  unfold wcell pcell
  rw [e1, e2]
  refine if_congr (and_congr Iff.rfl (by rw [occT_two, k0h, k1h])) rfl ?_
  unfold contentT
  congr 2
  funext j
  rw [countT_two, pcount]
  simp only [k0o, k1o]

end two


/-! ## The plane views of two near robots -/

section plane

variable (F : List (Fin 8)) {k : ℕ} (rule : TView k → Fin k × TMove)

/-- The plane position of robot `i` when robot 0 is at the origin and robot 1 at `o`. -/
def qpos (o : ℤ × ℤ) (i : Fin 2) : ℤ × ℤ := if i = 0 then 0 else o

/-- The neighbourhood of robot `i`, robot 0 at the origin with colour `a`, robot 1 at `o` with
colour `b`. -/
def pnb (o : ℤ × ℤ) (a b : Fin k) (i : Fin 2) : ℤ × ℤ → TCell := pcell k 0 o a b (qpos o i)

/-- The view of robot `i` in the plane. -/
def pview (o : ℤ × ℤ) (a b : Fin k) (i : Fin 2) : TView k :=
  ⟨if i = 0 then a else b, List.ofFn (pcount k 0 o a b (qpos o i)), canonF F (pnb o a b i)⟩

/-- The relative state of two near robots: the offset of robot 1, the two colours. -/
abbrev Rel (k : ℕ) := (ℤ × ℤ) × Fin k × Fin k

/-- The step of robot `i` under the canonical frames, as a function of the relative state. -/
def mvR (r : Rel k) (i : Fin 2) : ℤ × ℤ :=
  act (canonFrame F (pnb r.1 r.2.1 r.2.2 i)) (rule (pview F r.1 r.2.1 r.2.2 i)).2.vec

/-- The new colour of robot `i`, as a function of the relative state. -/
def colR (r : Rel k) (i : Fin 2) : Fin k := (rule (pview F r.1 r.2.1 r.2.2 i)).1

/-- The next relative state. -/
def nxt (r : Rel k) : Rel k := (r.1 + mvR F rule r 1 - mvR F rule r 0, colR F rule r 0, colR F rule r 1)

end plane

/-- The algorithm of two robots with the rule `rule` and the start `start`. -/
def alg2 (k : ℕ) (hk : 0 < k) (rule : TView k → Fin k × TMove)
    (start : ∀ C R : ℕ, TConfig C R k 2) : TorusAlgo :=
  ⟨2, k, by norm_num, hk, rule, start⟩

/-- The algorithm of one robot. -/
def alg1 (k : ℕ) (hk : 0 < k) (rule : TView k → Fin k × TMove)
    (start : ∀ C R : ℕ, TConfig C R k 1) : TorusAlgo :=
  ⟨1, k, by norm_num, hk, rule, start⟩

/-- Robot 1 is **near** robot 0: its offset is in the Manhattan ball of radius two. -/
def Near (N : ℕ) (D : Pos N N) : Prop := ∃ o : ℤ × ℤ, Ball o ∧ D = proj N o

/-- The horizontal offset is one of `0, …, 4`: the adversary then pushes it up. -/
def Inc (N : ℕ) (D : Pos N N) : Prop := ∃ a : ℤ, 0 ≤ a ∧ a ≤ 4 ∧ D.1 = (a : ZMod N)

/-- The offset of robot 1 from robot 0. -/
def dif {N k : ℕ} (c : TConfig N N k 2) : Pos N N := (c 1).pos - (c 0).pos

section near

variable {N k : ℕ} (F : List (Fin 8)) (rule : TView k → Fin k × TMove)

lemma pos_qpos (c : TConfig N N k 2) (o : ℤ × ℤ) (hD : (c 1).pos = (c 0).pos + proj N o)
    (i : Fin 2) : (c i).pos = (c 0).pos + proj N (qpos o i) := by
  fin_cases i
  · simp [qpos]
  · simpa [qpos] using hD

lemma col_qpos (c : TConfig N N k 2) (i : Fin 2) :
    (c i).col = if i = 0 then (c 0).col else (c 1).col := by
  fin_cases i <;> simp

lemma wcell_zero {r : ℕ} (c : TConfig N N k r) (x : Pos N N) :
    wcell c x (0, 0) = .node (contentT c x) := by
  have hf : isFar (0, 0) = false := by decide
  have : ¬ (isFar (0, 0) = true ∧ occT c (shift x (half (0, 0)))) := by simp [hf]
  rw [wcell, if_neg this, shift_eq, show proj N (0, 0) = 0 from proj_zero, add_zero]

lemma pcell_zero (q0 q1 : ℤ × ℤ) (a b : Fin k) (p : ℤ × ℤ) :
    pcell k q0 q1 a b p (0, 0) = .node (List.ofFn (pcount k q0 q1 a b p)) := by
  have : isFar (0, 0) = false := by decide
  simp only [pcell, this]
  simp [Prod.mk_zero_zero]

/-- **The view of a robot near the other is its plane view.** -/
lemma view_near (hN : 9 ≤ N) (c : TConfig N N k 2) (o : ℤ × ℤ) (ho : Ball o)
    (hD : (c 1).pos = (c 0).pos + proj N o) (i : Fin 2) :
    viewT F c i = pview F o (c 0).col (c 1).col i ∧
      canonFrame F (wcell c (c i).pos) = canonFrame F (pnb o (c 0).col (c 1).col i) := by
  have hw : ∀ x : ℤ × ℤ, Sm 2 x → wcell c (c i).pos x = pnb o (c 0).col (c 1).col i x := by
    intro x hx
    rw [pos_qpos c o hD i]
    refine wcell_plane hN c (c 0).pos 0 o (qpos o i) (by simp) hD ?_ ?_ x hx
    · fin_cases i <;> simp [qpos, Sm, Ball] at * <;> omega
    · fin_cases i <;> simp [qpos, Sm, Ball] at * <;> omega
  have hc : ∀ g j, wcell c (c i).pos (act g (slot j)) = pnb o (c 0).col (c 1).col i (act g (slot j)) :=
    fun g j => hw _ (act_slot_facts g j).1
  refine ⟨?_, canonFrame_congr F hc⟩
  have h0 := hw (0, 0) (by decide)
  rw [wcell_zero, pnb, pcell_zero] at h0
  injection h0 with h0
  simp only [viewT, pview, col_qpos c i, h0, canonF_congr F hc, pnb]

/-- **One round of two near robots under the canonical frames** is a function of the relative
state. -/
lemma step_near (hN : 9 ≤ N) (hk : 0 < k) (start : ∀ C R : ℕ, TConfig C R k 2)
    (c : TConfig N N k 2) (o : ℤ × ℤ) (ho : Ball o) (hD : (c 1).pos = (c 0).pos + proj N o) :
    let c' : TConfig N N k 2 :=
      stepT F (alg2 k hk rule start) (fun i => canonFrame F (wcell c (c i).pos)) c
    (c' 0).pos = (c 0).pos + proj N (mvR F rule (o, (c 0).col, (c 1).col) 0) ∧
    (c' 1).pos = (c 0).pos + proj N (o + mvR F rule (o, (c 0).col, (c 1).col) 1) ∧
    (c' 0).col = colR F rule (o, (c 0).col, (c 1).col) 0 ∧
    (c' 1).col = colR F rule (o, (c 0).col, (c 1).col) 1 := by
  intro c'
  have h0 := view_near F hN c o ho hD 0
  have h1 := view_near F hN c o ho hD 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show shift (c 0).pos (act (canonFrame F (wcell c (c 0).pos)) (rule (viewT F c 0)).2.vec) = _
    rw [h0.1, h0.2, shift_eq]; rfl
  · show shift (c 1).pos (act (canonFrame F (wcell c (c 1).pos)) (rule (viewT F c 1)).2.vec) = _
    rw [h1.1, h1.2, shift_eq, hD, proj_add, add_assoc]; rfl
  · show (rule (viewT F c 0)).1 = _
    rw [h0.1]; rfl
  · show (rule (viewT F c 1)).1 = _
    rw [h1.1]; rfl

end near

/-! ## Robots that are not near see nobody -/

section iso

variable {N k : ℕ}

lemma ne_of_notNear (hN : 9 ≤ N) (c : TConfig N N k 2) (hD : ¬ Near N (dif c)) (i m : Fin 2)
    (u : ℤ × ℤ) (hu : Ball u) (hu0 : u ≠ (0, 0)) : (c m).pos ≠ (c i).pos + proj N u := by
  intro h
  fin_cases i <;> fin_cases m
  · apply hu0
    have h' : proj N u = proj N 0 := by
      simp only [proj_zero]; simpa using h.symm
    exact proj_inj hN h' (by simp [Sm, Ball] at *; omega)
  · exact hD ⟨u, hu, by simp only [dif]; simp at h; rw [h]; abel⟩
  · refine hD ⟨-u, by simp [Ball] at *; omega, ?_⟩
    simp only [dif, proj_neg]; simp at h; rw [h]; abel
  · apply hu0
    have h' : proj N u = proj N 0 := by
      simp only [proj_zero]; simpa using h.symm
    exact proj_inj hN h' (by simp [Sm, Ball] at *; omega)

/-- The empty neighbourhood, as a cell. -/
def emptyCell (k : ℕ) : TCell := .node (List.ofFn fun _ : Fin k => 0)

/-- **A robot that is not near the other sees an empty neighbourhood.** -/
lemma wcell_iso (hN : 9 ≤ N) (c : TConfig N N k 2) (hD : ¬ Near N (dif c)) (i : Fin 2)
    (g : Fin 8) (j : Fin 12) : wcell c (c i).pos (act g (slot j)) = emptyCell k := by
  obtain ⟨-, hb, hne, hfar⟩ := act_slot_facts g j
  unfold wcell
  rw [if_neg]
  · unfold contentT emptyCell
    congr 2
    funext q
    rw [countT_two, shift_eq]
    have e0 := ne_of_notNear hN c hD i 0 _ hb hne
    have e1 := ne_of_notNear hN c hD i 1 _ hb hne
    simp [e0, e1]
  · rintro ⟨hf, hocc⟩
    obtain ⟨hb', hne', -⟩ := hfar hf
    rw [occT_two, shift_eq] at hocc
    rcases hocc with h | h
    · exact ne_of_notNear hN c hD i 0 _ hb' hne' h
    · exact ne_of_notNear hN c hD i 1 _ hb' hne' h

/-- **Once not near, never near**, when the horizontal offset moves by `s`, up from `0, …, 4`
and down otherwise, at most two per round. -/
lemma iso_keep (hN : 9 ≤ N) (D : Pos N N) (hD : ¬ Near N D) (s : ℤ)
    (hs : Inc N D → 0 ≤ s ∧ s ≤ 2) (hs' : ¬ Inc N D → -2 ≤ s ∧ s ≤ 0) :
    ¬ Near N (D + proj N (s, 0)) := by
  rintro ⟨o, hb, he⟩
  simp only [proj, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Int.cast_zero, add_zero] at he
  obtain ⟨he1, he2⟩ := he
  have hN' : (9 : ℤ) ≤ N := by exact_mod_cast hN
  by_cases hi : Inc N D
  · obtain ⟨a, ha0, ha4, hda⟩ := hi
    obtain ⟨hs0, hs2⟩ := hs ⟨a, ha0, ha4, hda⟩
    rw [hda] at he1
    have : a + s = o.1 := int_cast_inj (by push_cast; exact he1)
      (by simp [Ball] at hb; omega) (by simp [Ball] at hb; omega)
    exact hD ⟨(a, o.2), by simp [Ball] at hb ⊢; omega, by simp [proj, Prod.ext_iff, hda, he2]⟩
  · obtain ⟨hs0, hs2⟩ := hs' hi
    have hd1 : D.1 = ((o.1 - s : ℤ) : ZMod N) := by push_cast; rw [← he1]; ring
    by_cases hpos : 0 ≤ o.1 - s
    · exact hi ⟨o.1 - s, hpos, by simp [Ball] at hb; omega, hd1⟩
    · exact hD ⟨(o.1 - s, o.2), by simp [Ball] at hb ⊢; omega,
        by simp only [proj, Prod.ext_iff]; exact ⟨hd1, he2⟩⟩

lemma iso_move (m : TMove) (e : Bool) : ∃ δ : ℤ, act (isoFrame m e) m.vec = (δ, 0) ∧
    (e = true → 0 ≤ δ ∧ δ ≤ 1) ∧ (e = false → -1 ≤ δ ∧ δ ≤ 0) := by
  rcases isoFrame_move m e with h | h
  · exact ⟨0, h, by omega, by omega⟩
  · cases e
    · exact ⟨-1, by simpa using h, by simp, by simp⟩
    · exact ⟨1, by simpa using h, by simp, by simp⟩

end iso

/-! ## The adversary -/

section adversary

variable {N k : ℕ} (F : List (Fin 8)) (rule : TView k → Fin k × TMove)

open Classical in
/-- The direction of the horizontal move of robot `i` when the robots are not near. -/
noncomputable def east (c : TConfig N N k 2) (i : Fin 2) : Bool :=
  if i = 0 then !(decide (Inc N (dif c))) else decide (Inc N (dif c))

open Classical in
/-- **The adversary**: canonical frames while the robots are near, horizontal moves otherwise. -/
noncomputable def strat (c : TConfig N N k 2) : Fin 2 → Fin 8 := fun i =>
  if Near N (dif c) then canonFrame F (wcell c (c i).pos)
  else isoFrame (rule (viewT F c i)).2 (east c i)

/-- **The adversary is admissible.** -/
lemma strat_adm (hF : F = allFrames ∨ F = rotFrames) (hN : 9 ≤ N) (c : TConfig N N k 2)
    (i : Fin 2) : strat F rule c i ∈ F ∧
      viewIn (strat F rule c i) (wcell c (c i).pos) = canonF F (wcell c (c i).pos) := by
  unfold strat
  split_ifs with h
  · exact canonFrame_spec F (frames_ne F hF) _
  · exact ⟨isoFrame_mem F hF _ _, viewIn_const F (frames_ne F hF) (wcell_iso hN c h i) _⟩

/-- **The step when the robots are not near**: they stay not near, and on their rows. -/
lemma iso_step (hN : 9 ≤ N) (hk : 0 < k) (start : ∀ C R : ℕ, TConfig C R k 2)
    (c : TConfig N N k 2) (hD : ¬ Near N (dif c)) :
    let c' : TConfig N N k 2 := stepT F (alg2 k hk rule start) (strat F rule c) c
    ¬ Near N (dif c') ∧ (c' 0).pos.2 = (c 0).pos.2 ∧ (c' 1).pos.2 = (c 1).pos.2 := by
  intro c'
  obtain ⟨δ0, h0, h0t, h0f⟩ := iso_move (rule (viewT F c 0)).2 (east c 0)
  obtain ⟨δ1, h1, h1t, h1f⟩ := iso_move (rule (viewT F c 1)).2 (east c 1)
  have hc0 : (c' 0).pos = (c 0).pos + proj N (δ0, 0) := by
    show shift (c 0).pos (act (strat F rule c 0) (rule (viewT F c 0)).2.vec) = _
    rw [shift_eq]; unfold strat; rw [if_neg hD, h0]
  have hc1 : (c' 1).pos = (c 1).pos + proj N (δ1, 0) := by
    show shift (c 1).pos (act (strat F rule c 1) (rule (viewT F c 1)).2.vec) = _
    rw [shift_eq]; unfold strat; rw [if_neg hD, h1]
  refine ⟨?_, ?_, ?_⟩
  · have : dif c' = dif c + proj N (δ1 - δ0, 0) := by
      simp only [dif, hc0, hc1, proj, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub]
      push_cast; constructor <;> ring
    rw [this]
    apply iso_keep hN _ hD
    · intro hi
      have e0 : east c 0 = false := by simp [east, hi]
      have e1 : east c 1 = true := by simp [east, hi]
      have := h0f e0; have := h1t e1; omega
    · intro hi
      have e0 : east c 0 = true := by simp [east, hi]
      have e1 : east c 1 = false := by simp [east, hi]
      have := h0t e0; have := h1f e1; omega
  · rw [hc0]; simp [proj]
  · rw [hc1]; simp [proj]

/-- The run under the adversary. -/
noncomputable def srun (hk : 0 < k) (start : ∀ C R : ℕ, TConfig C R k 2) (N : ℕ) :
    ℕ → TConfig N N k 2
  | 0 => start N N
  | t + 1 => stepT F (alg2 k hk rule start) (strat F rule (srun hk start N t))
      (srun hk start N t)

/-- The scheduler of the adversary. -/
noncomputable def sched (hk : 0 < k) (start : ∀ C R : ℕ, TConfig C R k 2) (N : ℕ) :
    ℕ → Fin 2 → Fin 8 :=
  fun t => strat F rule (srun F rule hk start N t)

lemma runT_sched (hk : 0 < k) (start : ∀ C R : ℕ, TConfig C R k 2) (N : ℕ) :
    ∀ t, runT F (alg2 k hk rule start) N N (sched F rule hk start N) t =
      srun F rule hk start N t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepT F (alg2 k hk rule start) (sched F rule hk start N t)
      (runT F (alg2 k hk rule start) N N (sched F rule hk start N) t) = _
    rw [ih]; rfl

lemma sched_adm (hF : F = allFrames ∨ F = rotFrames) (hN : 9 ≤ N) (hk : 0 < k)
    (start : ∀ C R : ℕ, TConfig C R k 2) :
    AdmissibleT F (alg2 k hk rule start) N N (sched F rule hk start N) := by
  intro t i
  rw [runT_sched]
  exact strat_adm F rule hF hN _ i

end adversary


/-! ## Counting -/

lemma exists_third {N : ℕ} (hN : 9 ≤ N) (y0 y1 : ZMod N) : ∃ y : ZMod N, y ≠ y0 ∧ y ≠ y1 := by
  haveI : NeZero N := ⟨by omega⟩
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (ZMod N)) ⊆ {y0, y1} := by
    intro y _
    by_cases hy : y = y0
    · simp [hy]
    · simp [h y hy]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, ZMod.card] at h1
  have h2 : ({y0, y1} : Finset (ZMod N)).card ≤ 2 := Finset.card_le_two
  omega

lemma nsmul_mod {N : ℕ} (V : ZMod N × ZMod N) (n : ℕ) : n • V = (n % N) • V := by
  ext <;> simp [nsmul_eq_mul, ZMod.natCast_mod]

lemma mvR_small (F : List (Fin 8)) {k : ℕ} (rule : TView k → Fin k × TMove) (r : Rel k)
    (i : Fin 2) : Sm 1 (mvR F rule r i) := act_move_small _ _

/-- The box of radius two. -/
def box : Finset (ℤ × ℤ) := Finset.Icc (-2) 2 ×ˢ Finset.Icc (-2) 2

lemma box_card : box.card = 25 := by rfl

lemma mem_box {x : ℤ × ℤ} (h : Ball x) : x ∈ box := by
  simp only [box, Finset.mem_product, Finset.mem_Icc]; simp only [Ball] at h; omega

/-! ## Two robots fail -/

/-- **Two robots fail on the `N × N` torus, `N ≥ 625 k² + 9`** (`k` colours), under the
adversary `strat`. -/
theorem two_fail (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) {k : ℕ} (hk : 0 < k)
    (rule : TView k → Fin k × TMove) (start : ∀ C R : ℕ, TConfig C R k 2) (N : ℕ)
    (hN : 625 * (k * k) + 9 ≤ N) : ¬ SolvesTorus F (alg2 k hk rule start) N N := by
  rintro ⟨-, hS⟩
  have h9 : 9 ≤ N := le_trans (Nat.le_add_left 9 _) hN
  obtain ⟨-, -, hexp⟩ := hS _ (sched_adm F rule hF h9 hk start)
  simp only [runT_sched] at hexp
  set run := srun F rule hk start N with hrun
  replace hexp : ∀ v T, ∃ t, T ≤ t ∧ ∃ i : Fin 2, (run t i).pos = v := hexp
  have hsucc : ∀ t, run (t + 1) =
      stepT F (alg2 k hk rule start) (strat F rule (run t)) (run t) := fun t => rfl
  by_cases hA : ∃ t0, ¬ Near N (dif (run t0))
  · -- not near once: two rows for ever
    obtain ⟨t0, h0⟩ := hA
    have inv : ∀ n, ¬ Near N (dif (run (t0 + n))) ∧
        (run (t0 + n) 0).pos.2 = (run t0 0).pos.2 ∧ (run (t0 + n) 1).pos.2 = (run t0 1).pos.2 := by
      intro n
      induction n with
      | zero => exact ⟨h0, rfl, rfl⟩
      | succ n ih =>
        have h := iso_step F rule h9 hk start (run (t0 + n)) ih.1
        rw [← add_assoc, hsucc]
        exact ⟨h.1, h.2.1.trans ih.2.1, h.2.2.trans ih.2.2⟩
    obtain ⟨y, hy0, hy1⟩ := exists_third h9 (run t0 0).pos.2 (run t0 1).pos.2
    obtain ⟨t, ht, i, hi⟩ := hexp (0, y) t0
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi2 with rfl | rfl
    · apply hy0; rw [← (inv n).2.1, hi]
    · apply hy1; rw [← (inv n).2.2, hi]
  · -- near for ever: the relative state is periodic
    push Not at hA
    simp only [Near] at hA
    choose o ho hDo using hA
    have hpos1 : ∀ t, (run t 1).pos = (run t 0).pos + proj N (o t) := fun t => by
      rw [← hDo t, dif]; abel
    let rel : ℕ → Rel k := fun t => (o t, (run t 0).col, (run t 1).col)
    have hstep : ∀ t, (run (t + 1) 0).pos = (run t 0).pos + proj N (mvR F rule (rel t) 0) ∧
        rel (t + 1) = nxt F rule (rel t) := by
      intro t
      have hs : strat F rule (run t) = fun i => canonFrame F (wcell (run t) ((run t) i).pos) := by
        funext i; simp only [strat]; rw [if_pos ⟨o t, ho t, hDo t⟩]
      have e : run (t + 1) = stepT F (alg2 k hk rule start)
          (fun i => canonFrame F (wcell (run t) ((run t) i).pos)) (run t) := by
        rw [hsucc]; exact congrArg (fun σ => stepT F (alg2 k hk rule start) σ (run t)) hs
      obtain ⟨e0, e1, e2, e3⟩ := step_near F rule h9 hk start (run t) (o t) (ho t) (hpos1 t)
      rw [← e] at e0 e1 e2 e3
      refine ⟨e0, ?_⟩
      have m0 := mvR_small F rule (rel t) 0
      have m1 := mvR_small F rule (rel t) 1
      have ho' : o (t + 1) = o t + mvR F rule (rel t) 1 - mvR F rule (rel t) 0 := by
        apply proj_inj h9
        · rw [← hDo (t + 1), dif, e0, e1, proj_sub, proj_add]; abel
        · have b1 := ho (t + 1); have b0 := ho t
          simp only [Sm, Ball, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *
          omega
      exact Prod.ext ho' (Prod.ext e2 e3)
    -- the pigeonhole principle on the relative states
    set M := 25 * (k * k) with hM
    let T : Finset (Rel k) := box ×ˢ Finset.univ
    have hT : T.card = M := by
      simp only [T, Finset.card_product, box_card, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
      exact hM.symm
    obtain ⟨x, hx, y, hy, hxy, hrel⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (M + 1)) (t := T) (by simp [hT]) (f := rel)
      (fun t _ => by
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, T, Finset.mem_univ,
          and_true, Finset.coe_univ, Set.mem_univ]
        exact mem_box (ho t))
    obtain ⟨i, j, hij, hjM, hrij⟩ : ∃ i j, i < j ∧ j ≤ M ∧ rel i = rel j := by
      simp only [Finset.mem_range] at hx hy
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · exact ⟨x, y, h, by omega, hrel⟩
      · exact ⟨y, x, h, by omega, hrel.symm⟩
    have hper : ∀ s, rel (i + s) = rel (j + s) := by
      intro s
      induction s with
      | zero => exact hrij
      | succ s ih => rw [← add_assoc, ← add_assoc, (hstep _).2, (hstep _).2, ih]
    set P := j - i with hP
    set V := (run j 0).pos - (run i 0).pos with hV
    have hdrift : ∀ s, (run (j + s) 0).pos = (run (i + s) 0).pos + V := by
      intro s
      induction s with
      | zero => simp [hV]
      | succ s ih =>
        rw [← add_assoc, ← add_assoc, (hstep _).1, (hstep _).1, ih, hper s]; abel
    have hmul : ∀ n s, (run (i + n * P + s) 0).pos = (run (i + s) 0).pos + n • V := by
      intro n
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        have h : i + (n + 1) * P + s = j + (n * P + s) := by rw [Nat.succ_mul]; omega
        rw [h, hdrift, ← add_assoc, ih, succ_nsmul]; abel
    -- the nodes visited after round `i`
    haveI : NeZero N := ⟨by omega⟩
    let Vis : Finset (Pos N N) := ((Finset.range P) ×ˢ ((Finset.range N) ×ˢ box)).image
      (fun z => (run (i + z.1) 0).pos + z.2.1 • V + proj N z.2.2)
    have hcard : Vis.card < N * N := by
      have h1 : Vis.card ≤ P * (N * 25) := by
        refine le_trans Finset.card_image_le ?_
        simp [Finset.card_product, box_card]
      have h2 : P * (N * 25) ≤ M * (N * 25) := Nat.mul_le_mul_right _ (by omega)
      have h3 : M * (N * 25) < N * N := by
        rw [hM]
        have : 625 * (k * k) < N := by omega
        calc 25 * (k * k) * (N * 25) = (625 * (k * k)) * N := by ring
          _ < N * N := Nat.mul_lt_mul_of_pos_right this (by omega)
      omega
    obtain ⟨v, hv⟩ : ∃ v, v ∉ Vis := by
      by_contra h
      push Not at h
      have h1 := Finset.card_le_card (fun v _ => h v : (Finset.univ : Finset (Pos N N)) ⊆ Vis)
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card] at h1
      omega
    obtain ⟨t, ht, m, hm⟩ := hexp v i
    apply hv
    have hP0 : 0 < P := by omega
    have ht' : t = i + (t - i) / P * P + (t - i) % P := by
      have := Nat.div_add_mod' (t - i) P; omega
    have hs : (t - i) % P < P := Nat.mod_lt _ hP0
    have hpos0 : (run t 0).pos = (run (i + (t - i) % P) 0).pos + ((t - i) / P % N) • V := by
      conv_lhs => rw [ht']
      rw [hmul, ← nsmul_mod]
    rw [← hm, Finset.mem_image]
    have hn : (t - i) / P % N < N := Nat.mod_lt _ (by omega)
    have hm2 : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    rcases hm2 with rfl | rfl
    · refine ⟨((t - i) % P, (t - i) / P % N, 0), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨hs, hn, mem_box (by simp [Ball])⟩
      · show (run (i + (t - i) % P) 0).pos + ((t - i) / P % N) • V + proj N 0 = (run t 0).pos
        rw [proj_zero, add_zero, hpos0]
    · refine ⟨((t - i) % P, (t - i) / P % N, o t), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨hs, hn, mem_box (ho t)⟩
      · show (run (i + (t - i) % P) 0).pos + ((t - i) / P % N) • V + proj N (o t) = (run t 1).pos
        rw [hpos1 t, hpos0]

/-! ## One robot fails -/

section one

variable {N k : ℕ} (F : List (Fin 8)) (rule : TView k → Fin k × TMove)

lemma self_ne (hN : 9 ≤ N) (x : Pos N N) (u : ℤ × ℤ) (hu : Ball u) (hu0 : u ≠ (0, 0)) :
    x ≠ x + proj N u := by
  intro h
  apply hu0
  have h' : proj N u = proj N 0 := by
    simp only [proj_zero]; simpa using h.symm
  exact proj_inj hN h' (by simp [Sm, Ball] at *; omega)

lemma wcell_one (hN : 9 ≤ N) (c : TConfig N N k 1) (g : Fin 8) (j : Fin 12) :
    wcell c (c 0).pos (act g (slot j)) = emptyCell k := by
  obtain ⟨-, hb, hne, hfar⟩ := act_slot_facts g j
  unfold wcell
  rw [if_neg]
  · unfold contentT emptyCell
    congr 2
    funext q
    unfold countT
    rw [Finset.card_filter, Fin.sum_univ_one, shift_eq]
    simp [self_ne hN _ _ hb hne]
  · rintro ⟨hf, hocc⟩
    obtain ⟨hb', hne', -⟩ := hfar hf
    unfold occT at hocc
    rw [Fin.exists_fin_one, shift_eq] at hocc
    exact self_ne hN _ _ hb' hne' hocc

/-- The adversary for one robot: every move becomes a step to the east. -/
def strat1 (c : TConfig N N k 1) : Fin 1 → Fin 8 := fun i =>
  isoFrame (rule (viewT F c i)).2 true

/-- The run of one robot under the adversary. -/
def srun1 (hk : 0 < k) (start : ∀ C R : ℕ, TConfig C R k 1) (N : ℕ) : ℕ → TConfig N N k 1
  | 0 => start N N
  | t + 1 => stepT F (alg1 k hk rule start) (strat1 F rule (srun1 hk start N t))
      (srun1 hk start N t)

lemma runT_sched1 (hk : 0 < k) (start : ∀ C R : ℕ, TConfig C R k 1) (N : ℕ) :
    ∀ t, runT F (alg1 k hk rule start) N N (fun t => strat1 F rule (srun1 F rule hk start N t)) t
      = srun1 F rule hk start N t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepT F (alg1 k hk rule start) (strat1 F rule (srun1 F rule hk start N t))
      (runT F (alg1 k hk rule start) N N
        (fun t => strat1 F rule (srun1 F rule hk start N t)) t) = _
    rw [ih]; rfl

/-- **One robot fails on every torus with sides at least nine.** -/
theorem one_fail (hF : F = allFrames ∨ F = rotFrames) (hk : 0 < k)
    (start : ∀ C R : ℕ, TConfig C R k 1) (hN : 9 ≤ N) :
    ¬ SolvesTorus F (alg1 k hk rule start) N N := by
  rintro ⟨-, hS⟩
  have hadm : AdmissibleT F (alg1 k hk rule start) N N
      (fun t => strat1 F rule (srun1 F rule hk start N t)) := by
    intro t i
    rw [runT_sched1]
    fin_cases i
    exact ⟨isoFrame_mem F hF _ _, viewIn_const F (frames_ne F hF) (wcell_one hN _) _⟩
  obtain ⟨-, -, hexp⟩ := hS _ hadm
  simp only [runT_sched1] at hexp
  replace hexp : ∀ v T, ∃ t, T ≤ t ∧ ∃ i : Fin 1, (srun1 F rule hk start N t i).pos = v := hexp
  have hrow : ∀ t, (srun1 F rule hk start N t 0).pos.2 = (start N N 0).pos.2 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨δ, hδ, -⟩ := iso_move (rule (viewT F (srun1 F rule hk start N t) 0)).2 true
      show (shift (srun1 F rule hk start N t 0).pos
        (act (strat1 F rule (srun1 F rule hk start N t) 0)
          (rule (viewT F (srun1 F rule hk start N t) 0)).2.vec)).2 = _
      rw [strat1, hδ, shift_eq]
      simpa [proj] using ih
  obtain ⟨y, hy, -⟩ := exists_third hN (start N N 0).pos.2 (start N N 0).pos.2
  obtain ⟨t, -, i, hi⟩ := hexp (0, y) 0
  obtain rfl : i = 0 := Subsingleton.elim _ _
  apply hy
  rw [← hrow t, hi]

end one

/-! ## The theorem -/

/-- **[Darwich2023Torus], Theorem 1, in the torus model with `φ = 2`: no algorithm of at most two
robots explores every torus perpetually**, with or without chirality (`F` the eight frames or
the four rotations), whatever its number of colours `k`: it fails on the `N × N` torus with
`N = 625 k² + 9`. -/
theorem two_robots_fail (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (alg : TorusAlgo)
    (hr : alg.robots ≤ 2) :
    ¬ SolvesTorus F alg (625 * (alg.colours * alg.colours) + 9)
      (625 * (alg.colours * alg.colours) + 9) := by
  rcases alg with ⟨r, k, hr0, hk, rule, start⟩
  simp only at hr ⊢
  interval_cases r
  · exact one_fail F rule hF hk start (by omega)
  · exact two_fail F hF hk rule start _ le_rfl

end MobilityMatters.Theorems.TorusTwoRobotsFail

#print axioms MobilityMatters.Theorems.TorusTwoRobotsFail.two_robots_fail
