module

public import MobilityMatters.Survey.Gathering.NakaiLineRun
public import MobilityMatters.Survey.Gathering.NakaiLineEval

@[expose] public section

/-!
# Nakai et al., three robots: the mode invariant of the line phase

`proof/gathering-lights-async.md` §8, step 3 (the Lean form of `search/plane-async/nakai_line_inv.py`,
on the one-dimensional model of `NakaiLineRun`).  A run carries a record `Rc` (the mode and its
parameters), updated after every step by `upd`; `LInv s r` constrains every robot's position,
colour, pending outcome and target.  Modes:

* `G g`: all on `g`, every target and pending destination `g`;
* `C1 P Q d` (stage 1 of a cycle on `P < Q`; `d`: dirty, i.e. leftovers of the triangle phase):
  S robots still on the ends, M robots inside, no E;
* `C2 P Q d` (stage 2): no S, E robots still;
* `GPa g`: one E point `g`, S robots on `g`, nobody writes E off `g`;
* `C3a P Q d`: no M, two points, nobody moves, everybody writes S (back to `C1`);
* `C3b L R`, `GPb L R`, `A0 P Q`: three points (the all-E stage, its gathering, a start).

In a clean cycle (`d = false`) every M or E robot that is not moving stands in the shrunk segment
`J = [P + sh, Q - sh]`, `sh = min 1 ((Q - P) / 2)`, and every target lies in `J`: each robot made
one move toward the midpoint, cut at `δ = 1` at the earliest.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

/-! ## Per-robot shapes -/

/-- Robot `i` does not move: its target, if any, is where it stands. -/
def Stat (s : S1) (i : Fin 3) : Prop := ∀ y, s.ph i = .mv y → y = s.x i

/-- The pending outcome of robot `i`, if any, satisfies `Q`. -/
def PendIs (s : S1) (i : Fin 3) (Q : Fin 3 → ℝ → Prop) : Prop := ∀ w d, s.ph i = .pend w d → Q w d

/-- The target of robot `i`, if any, satisfies `Q`. -/
def MvIn (s : S1) (i : Fin 3) (Q : ℝ → Prop) : Prop := ∀ y, s.ph i = .mv y → Q y

/-- The shrink of a clean cycle on `[P, Q]`. -/
noncomputable def sh (P Q : ℝ) : ℝ := min 1 ((Q - P) / 2)

/-- The shrunk segment of a clean cycle. -/
def InJ (P Q z : ℝ) : Prop := P + sh P Q ≤ z ∧ z ≤ Q - sh P Q

/-- The position of an E robot. -/
noncomputable def ePos (s : S1) : ℝ := if h : ∃ i, s.c i = cE then s.x h.choose else 0

/-! ## The modes -/

/-- The record of the line phase. -/
inductive Rc where
  | G (g : ℝ) : Rc
  | A0 (P Q : ℝ) : Rc
  | C1 (P Q : ℝ) (d : Bool) : Rc
  | C2 (P Q : ℝ) (d : Bool) : Rc
  | GPa (g : ℝ) : Rc
  | C3a (P Q : ℝ) (d : Bool) : Rc
  | C3b (L R : ℝ) : Rc
  | GPb (L R : ℝ) : Rc

/-- **G**: gathered and settled. -/
def InvG (g : ℝ) (s : S1) : Prop :=
  ∀ i, s.x i = g ∧ MvIn s i (· = g) ∧ PendIs s i (fun _ d => d = g)

/-- **C1**: stage 1 of a cycle on `P < Q`. -/
structure InvC1 (P Q : ℝ) (dty : Bool) (s : S1) : Prop where
  lt : P < Q
  noE : ∀ i, s.c i ≠ cE
  someS : ∃ i, s.c i = cS
  sPos : ∀ i, s.c i = cS → s.x i = P ∨ s.x i = Q
  sStat : ∀ i, s.c i = cS → Stat s i
  sPend : ∀ i, s.c i = cS → PendIs s i (fun w d => (w = cM ∧ d = (P + Q) / 2) ∨ (w = cS ∧ d = s.x i) ∨
      (w = cE ∧ d = s.x i ∧ ∀ j, s.c j = cS → s.x j = s.x i) ∨
      (dty = true ∧ w = cM ∧ (d = s.x i ∨ d = P ∨ d = Q)))
  inI : ∀ i, P ≤ s.x i ∧ s.x i ≤ Q
  mvI : ∀ i, MvIn s i (fun y => P ≤ y ∧ y ≤ Q)
  mPend : ∀ i, s.c i = cM → PendIs s i (fun w d => w = cM ∧ d = s.x i)
  allS : (∀ i, s.c i = cS) → (∃ i, s.x i = P) ∧ (∃ i, s.x i = Q)
  jM : dty = false → ∀ i, s.c i = cM → (Stat s i → InJ P Q (s.x i)) ∧ MvIn s i (InJ P Q)

/-- **C2**: stage 2 of a cycle on `P < Q`. -/
structure InvC2 (P Q : ℝ) (dty : Bool) (s : S1) : Prop where
  lt : P < Q
  noS : ∀ i, s.c i ≠ cS
  someM : ∃ i, s.c i = cM
  inI : ∀ i, P ≤ s.x i ∧ s.x i ≤ Q
  mvI : ∀ i, MvIn s i (fun y => P ≤ y ∧ y ≤ Q)
  eStat : ∀ i, s.c i = cE → Stat s i
  ePend : ∀ i, s.c i = cE → PendIs s i (fun w d => w = cE ∧ d = s.x i)
  mPend : ∀ i, s.c i = cM → PendIs s i (fun w d => (w = cM ∧ d = s.x i) ∨ (w = cE ∧ d = s.x i) ∨
      (w = cM ∧ ∃ j, s.c j = cE ∧ d = s.x j))
  jA : dty = false → ∀ i, (Stat s i → InJ P Q (s.x i)) ∧ MvIn s i (InJ P Q)

/-- **GPa**: gathering on the E point `g`. -/
structure InvGPa (g : ℝ) (s : S1) : Prop where
  someE : ∃ i, s.c i = cE
  eAt : ∀ i, s.c i = cE → s.x i = g ∧ Stat s i ∧ PendIs s i (fun w d => w = cE ∧ d = g)
  sAt : ∀ i, s.c i = cS → s.x i = g ∧ Stat s i ∧ PendIs s i (fun w d => w = cM ∨ (w ≠ cM ∧ d = g))
  mPend : ∀ i, s.c i = cM → PendIs s i (fun w d => w = cM ∨ (w = cE ∧ d = g ∧ s.x i = g))

/-- **C3a**: back to S on two points, after a cycle on `P < Q`. -/
structure InvC3a (P Q : ℝ) (dty : Bool) (s : S1) : Prop where
  lt : P < Q
  noM : ∀ i, s.c i ≠ cM
  someE : ∃ i, s.c i = cE
  two : (occ1 (cur1 s)).card = 2
  stat : ∀ i, Stat s i
  pend : ∀ i, PendIs s i (fun w d => w ≠ cM ∧ d = s.x i ∧ (s.c i = cS → w = cS))
  inI : ∀ i, P ≤ s.x i ∧ s.x i ≤ Q
  inJ : dty = false → ∀ i, InJ P Q (s.x i)

/-- **C3b**: three points `L < z < R`, all E; the inner robot goes to the midpoint, and the end
robots turn S once it is there. -/
structure InvC3b (L R : ℝ) (s : S1) : Prop where
  lt : L < R
  allE : ∀ i, s.c i = cE
  roles : ∃ j : Fin 3, L < s.x j ∧ s.x j < R ∧ (∀ k, k ≠ j → s.x k = L ∨ s.x k = R) ∧
    (∀ k k', k ≠ j → k' ≠ j → k ≠ k' → s.x k ≠ s.x k') ∧
    MvIn s j (fun y => y ∈ Set.uIcc (s.x j) ((L + R) / 2)) ∧
    PendIs s j (fun w d => w = cE ∧ (d = s.x j ∨ d = (L + R) / 2)) ∧
    ∀ k, k ≠ j → Stat s k ∧ PendIs s k (fun w d => d = s.x k ∧ (w = cE ∨ (w = cS ∧ s.x j = (L + R) / 2)))

/-- The roles in `GPb`: robot `j` shows E on the midpoint; each other robot `k` has its end `o k`
(its origin) and goes E → S → M on it, then (no S left) comes to the midpoint. -/
structure GPbR (L R : ℝ) (s : S1) (j : Fin 3) (o : Fin 3 → ℝ) : Prop where
  ends : ∀ k, k ≠ j → o k = L ∨ o k = R
  dist : ∀ k k', k ≠ j → k' ≠ j → k ≠ k' → o k ≠ o k'
  jE : s.c j = cE
  jx : s.x j = (L + R) / 2
  jStat : Stat s j
  jPend : PendIs s j (fun w d => w = cE ∧ d = (L + R) / 2)
  eR : ∀ k, k ≠ j → s.c k = cE → s.x k = o k ∧ Stat s k ∧
    PendIs s k (fun w d => d = o k ∧ (w = cE ∨ w = cS))
  sR : ∀ k, k ≠ j → s.c k = cS → s.x k = o k ∧ Stat s k ∧
    PendIs s k (fun w d => d = o k ∧ (w = cS ∨ (w = cM ∧ ∀ k', k' ≠ j → s.c k' ≠ cE)))
  mR : ∀ k, k ≠ j → s.c k = cM → s.x k ∈ Set.uIcc (o k) ((L + R) / 2) ∧
    MvIn s k (fun y => y ∈ Set.uIcc (s.x k) ((L + R) / 2)) ∧
    PendIs s k (fun w d => w = cM ∧ (d = s.x k ∨ d = (L + R) / 2)) ∧
    ((s.x k ≠ o k ∨ (∃ y, s.ph k = .mv y ∧ y ≠ s.x k) ∨
        (∃ w, s.ph k = .pend w ((L + R) / 2) ∧ s.x k ≠ (L + R) / 2)) → ∀ k', s.c k' ≠ cS)
  mE : (∃ k, k ≠ j ∧ s.c k = cM) → ∀ k, k ≠ j → s.c k ≠ cE

/-- **GPb**: gathering on the midpoint after the all-E stage (not yet everybody there). -/
structure InvGPb (L R : ℝ) (s : S1) : Prop where
  lt : L < R
  notAll : ¬ ∀ k, s.x k = (L + R) / 2
  roles : ∃ j o, GPbR L R s j o

/-- **A0**: a start on three points `P < z < Q`, all S; the inner robot goes to its nearest end. -/
structure InvA0 (P Q : ℝ) (s : S1) : Prop where
  lt : P < Q
  allS : ∀ i, s.c i = cS
  roles : ∃ j : Fin 3, P < s.x j ∧ s.x j < Q ∧ (∀ k, k ≠ j → s.x k = P ∨ s.x k = Q) ∧
    (∀ k k', k ≠ j → k' ≠ j → k ≠ k' → s.x k ≠ s.x k') ∧
    MvIn s j (fun y => y ∈ Set.uIcc (s.x j) P ∨ y ∈ Set.uIcc (s.x j) Q) ∧
    PendIs s j (fun w d => w = cS ∧ (d = P ∨ d = Q)) ∧
    ∀ k, k ≠ j → Stat s k ∧ PendIs s k (fun w d => w = cS ∧ d = s.x k)

/-- The condition for stage 2 to hand over to `GPa`: one E point, and no M robot off it will
write E. -/
def GPaCond (s : S1) : Prop :=
  (∃ i, s.c i = cE) ∧ (∀ i, s.c i = cE → s.x i = ePos s) ∧
    ∀ i, s.c i = cM → PendIs s i (fun w _ => w = cE → s.x i = ePos s)

/-- **The record after a step** (on the new state). -/
noncomputable def upd (s : S1) : Rc → Rc
  | .G g => .G g
  | .A0 P Q => if ∀ i, s.x i = P ∨ s.x i = Q then .C1 P Q false else .A0 P Q
  | .C1 P Q d => if ∃ i, s.c i = cE then .GPa (ePos s)
      else if ∀ i, s.c i ≠ cS then .C2 P Q d else .C1 P Q d
  | .C2 P Q d => if ∀ i, s.c i ≠ cM then
        (if (occ1 (cur1 s)).card = 1 then .G (s.x 0)
          else if (occ1 (cur1 s)).card = 2 then .C3a P Q d
          else .C3b (lo1 (cur1 s)) (hi1 (cur1 s)))
      else if GPaCond s then .GPa (ePos s) else .C2 P Q d
  | .GPa g => if InvG g s then .G g else .GPa g
  | .C3a P Q d => if ∀ i, s.c i = cS then .C1 (lo1 (cur1 s)) (hi1 (cur1 s)) false else .C3a P Q d
  | .C3b L R => if ∃ i, s.c i = cS then .GPb L R else .C3b L R
  | .GPb L R => if InvG ((L + R) / 2) s then .G ((L + R) / 2) else .GPb L R

/-- **The invariant of the line phase**, mode by mode. -/
def LInv (s : S1) : Rc → Prop
  | .G g => InvG g s
  | .A0 P Q => InvA0 P Q s
  | .C1 P Q d => InvC1 P Q d s
  | .C2 P Q d => InvC2 P Q d s
  | .GPa g => InvGPa g s
  | .C3a P Q d => InvC3a P Q d s
  | .C3b L R => InvC3b L R s
  | .GPb L R => InvGPb L R s

/-! ## The steps, robot by robot -/

variable {s s' : S1} {i : Fin 3}

theorem Look.view (h : Look i s s') :
    s'.x = s.x ∧ s'.c = s.c ∧ (∀ j, j ≠ i → s'.ph j = s.ph j) ∧ s.ph i = .idle ∧
      ∃ b, s'.ph i = .pend (lumi1 (cur1 s) i b).1 (lumi1 (cur1 s) i b).2 := by
  obtain ⟨h0, b, rfl⟩ := h
  exact ⟨rfl, rfl, fun j hj => Function.update_of_ne hj _ _, h0, b, Function.update_self _ _ _⟩

theorem Comp.view (h : Comp i s s') :
    ∃ w d y, s.ph i = .pend w d ∧ Cut (s.x i) d y ∧ s'.x = s.x ∧
      (∀ j, j ≠ i → s'.c j = s.c j ∧ s'.ph j = s.ph j) ∧ s'.c i = w ∧ s'.ph i = .mv y := by
  obtain ⟨w, d, h0, y, hc, rfl⟩ := h
  exact ⟨w, d, y, h0, hc, rfl, fun j hj => ⟨Function.update_of_ne hj _ _, Function.update_of_ne hj _ _⟩,
    Function.update_self _ _ _, Function.update_self _ _ _⟩

theorem Prog.view (h : Prog i s s') :
    ∃ y z, s.ph i = .mv y ∧ z ∈ Set.uIcc (s.x i) y ∧ s'.c = s.c ∧ s'.ph = s.ph ∧
      (∀ j, j ≠ i → s'.x j = s.x j) ∧ s'.x i = z := by
  obtain ⟨y, h0, z, hz, rfl⟩ := h
  exact ⟨y, z, h0, hz, rfl, rfl, fun j hj => Function.update_of_ne hj _ _, Function.update_self _ _ _⟩

theorem Arr.view (h : Arr i s s') :
    ∃ y, s.ph i = .mv y ∧ s'.c = s.c ∧ (∀ j, j ≠ i → s'.x j = s.x j ∧ s'.ph j = s.ph j) ∧
      s'.x i = y ∧ s'.ph i = .idle := by
  obtain ⟨y, h0, rfl⟩ := h
  exact ⟨y, h0, rfl, fun j hj => ⟨Function.update_of_ne hj _ _, Function.update_of_ne hj _ _⟩,
    Function.update_self _ _ _, Function.update_self _ _ _⟩

theorem uIcc_self_eq {x z : ℝ} (h : z ∈ Set.uIcc x x) : z = x := by
  rw [Set.uIcc_self, Set.mem_singleton_iff] at h; exact h

theorem cut_self {x y : ℝ} (h : Cut x x y) : y = x := uIcc_self_eq h.1

/-- A robot that moves only between two points of an interval stays in it. -/
theorem uIcc_sub {P Q x y z : ℝ} (hx : P ≤ x ∧ x ≤ Q) (hy : P ≤ y ∧ y ≤ Q) (hz : z ∈ Set.uIcc x y) :
    P ≤ z ∧ z ≤ Q := by
  rw [Set.mem_uIcc] at hz
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem inJ_sub {P Q x y z : ℝ} (hx : InJ P Q x) (hy : InJ P Q y) (hz : z ∈ Set.uIcc x y) :
    InJ P Q z := uIcc_sub hx hy hz

/-- Positions after a step that moves robot `i` only. -/
theorem stat_frame {s s' : S1} (hc : s'.c = s.c) (hph : ∀ j, s'.ph j = s.ph j ∨ s'.ph j = .idle)
    (j : Fin 3) (h : s'.x j = s.x j) : Stat s j → Stat s' j := by
  intro hs y hy
  rcases hph j with h1 | h1
  · rw [h1] at hy; rw [h, hs y hy]
  · rw [h1] at hy; cases hy

/-! ## The ends of a cycle -/

theorem sh_pos {P Q : ℝ} (h : P < Q) : 0 < sh P Q := lt_min one_pos (by linarith)

theorem sh_le_half (P Q : ℝ) : sh P Q ≤ (Q - P) / 2 := min_le_right _ _

theorem sh_le_one (P Q : ℝ) : sh P Q ≤ 1 := min_le_left _ _

/-- A move from an end toward the midpoint, cut at `δ = 1`, lands in the shrunk segment. -/
theorem cut_inJ {P Q x y : ℝ} (hPQ : P < Q) (hx : x = P ∨ x = Q) (hc : Cut x ((P + Q) / 2) y) :
    InJ P Q y := by
  obtain ⟨hy, hr⟩ := hc
  have h1 := sh_le_half P Q; have h2 := sh_le_one P Q
  rw [Set.mem_uIcc] at hy
  unfold InJ
  rcases hx with rfl | rfl
  · rcases hr with rfl | hr
    · constructor <;> linarith
    · rw [abs_of_nonneg (by rcases hy with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith)] at hr
      rcases hy with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  · rcases hr with rfl | hr
    · constructor <;> linarith
    · rw [abs_of_nonpos (by rcases hy with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith)] at hr
      rcases hy with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith

theorem cut_ne {P Q x y : ℝ} (hPQ : P < Q) (hx : x = P ∨ x = Q) (hc : Cut x ((P + Q) / 2) y) :
    y ≠ x := by
  intro h; subst h
  rcases hc.2 with h | h
  · rcases hx with h1 | h1 <;> rw [h1] at h <;> linarith
  · simp at h; linarith

theorem cut_mem {P Q x d y : ℝ} (hx : P ≤ x ∧ x ≤ Q) (hd : P ≤ d ∧ d ≤ Q) (hc : Cut x d y) :
    P ≤ y ∧ y ≤ Q := uIcc_sub hx hd hc.1

end MobilityMatters.Survey.Gathering.Nakai
