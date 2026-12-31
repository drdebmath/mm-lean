module

public import MobilityMatters.Theorems.GridTwoRobotsGlobal

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# Lemma 4 of the two-robot grid impossibility: the centre

Linkage (audit task 328): class (b), a supporting file of the proof of the generated row
`open_grid_fsync_stop_exploration_luminous_0` (record
`exploration-luminous/grid-fsync-stop/open/content-8c435d4577f0dd7bedda783a6ba979ab7df582ecb97dc8d0c2c9adac23235065`).
`centre` is used by `GridTwoRobotsFail.fails_of_strip`; the file is also imported by
`GridTwoRobotsStripLine`, `GridTwoRobotsSym`, `GridTwoRobotsWindow` and `GridTwoRobotsLocal`.  The
chain ends in `GridTwoRobotsTheorem.open_question_answered` and `agentComplexity_three_grid`.
Reachable (root import).

Lemma 4 of `proof/grid-two-robots.md` §4.1, in the general grid model of Nagahama, Ooshita and
Inoue (`Assemble/LuminousGrid.lean`): any number of colours, frames chosen by the scheduler
among those that realise the canonical view, towers allowed.  The plan is
`proof/grid-two-robots-lemma4-plan.md`.

## The statement (`centre`)

For every algorithm of two robots there is a bound `B` (it depends only on the number of
colours).  Suppose an admissible prefix of the scheduler brings the two robots, at time `t0`,
to nodes at distance at least 3 from every wall and at most 7 from each other.  Then an
admissible scheduler agrees with the prefix up to `t0`, and either

* **(A)** both robots stay for ever in the box of radius `B` around the first robot's node at
  `t0`; or
* **(B)** both robots stay in a band of width `2B` around it (one coordinate) until the first
  time a robot comes nearer than 3 to a wall, and the robots are then within distance 1 of
  each other.

This is the report's Lemma 4 with two changes, both recorded in the plan.  The bound is
existential (`B = 2 · 3k² + 8` for `k` colours), not the report's `L = 2k²`.  Case (2) is
weakened to a band, which is all the counting uses.  The hypothesis is weaker than the
report's (distance 3 from the walls instead of `R = 2L + 10`).

## The proof

* **The view of a pair** (`view_adj`, `view_tower`, `canonG_single`, `canonG_const`): a robot
  of a pair off the boundary sees only the other robot.  The canonical view puts it at place 3
  (an empty node is smaller than an occupied one), so the frames that send place 3 to the other
  robot realise the view.  For a tower, every frame does.  The canonical view is computed on a
  Boolean pattern by `decide`, so it holds for every number of colours.
* **One robot's move** (`pair_frame`, `pair_move`): with the frames `pA` / `pT`, a move "towards
  the other robot" or "away from it" goes along the axis, and a sideways move (or any move out
  of a tower) goes to the side the adversary chooses.
* **The line system** (`ev`, `relStep`, `dsum`): the pair modulo translation is a finite system
  (the colours and the offset `-1, 0, 1` on the axis).  Each state either moves
  deterministically along the axis (`det`), turns or splits (`turn`: one robot leaves the axis,
  the other stays at or moves to the **pivot**), or separates (`iso`).  Pigeonhole
  (`repeat_`, `find_lt`, `dsum_bounded`): the next event comes within `card` steps, and an
  orbit without events either stays within `card` of its start or drifts without bound.
* **The adversary** (`stepW`, `chooseAx`, `Inv`): a witness records the last pivot, the axis,
  the state after the last turn and the rounds since.  At a turn the adversary picks the side
  of the new axis so that the *next* pivot stays in the box of radius `card + 1` around the
  first robot's node (`choose_ok`).  The invariant `Inv` is kept (`inv_step`).
* **The grid** (`sim_setup`, `sim_some`, `sim_none`, `crun`, `csched`): the adversary's frames
  realise the views (`csched_adm`), and while the robots stay at distance 3 from the walls the
  witness describes the run (`crun_match`).  A separation leaves the robots at distance at
  least 2, and Lemma 2 (`pair_freeze`) freezes them.
* **The global argument** (`centre_pair`, `centre`): at the first round where the robots
  separate or come near a wall, Lemma 2 gives case (A), or a band gives case (B).  If there is
  no such round, an infinite stretch without events cannot drift, because the grid is finite,
  so case (A) holds.  Two robots at distance 2 to 7 at `t0` are frozen at once (Lemma 2).
-/

namespace MobilityMatters.Theorems.GridTwoRobotsCentre

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal

lemma lexLt_irrefl : ∀ L : List ℕ, lexLt L L = false
  | [] => rfl
  | a :: as => by simp [lexLt, lexLt_irrefl as]

lemma lexLt_zero_right : ∀ L Z : List ℕ, (∀ z ∈ Z, z = 0) → lexLt L Z = false
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, z :: zs, h => by
    have hz : z = 0 := h z List.mem_cons_self
    subst hz
    have := lexLt_zero_right as zs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [lexLt, this]

lemma lexLt_zero_left : ∀ L : List ℕ, (∃ x ∈ L, x ≠ 0) →
    lexLt (List.replicate L.length 0) L = true
  | [], h => by simp at h
  | a :: as, h => by
    by_cases ha : a = 0
    · subst ha
      have h' : ∃ x ∈ as, x ≠ 0 := by
        obtain ⟨x, hx, hx0⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd rfl hx0
        · exact ⟨x, hx, hx0⟩
      simp [List.replicate_succ, lexLt, lexLt_zero_left as h']
    · simp [List.replicate_succ, lexLt]; omega

def Occ (k : ℕ) (X : GCell) : Prop := ∃ L, X = .node L ∧ L.length = k ∧ ∃ x ∈ L, x ≠ 0

lemma emptyG_eq (k : ℕ) : emptyG k = .node (List.replicate k 0) := by
  simp [emptyG, List.ofFn_const]

lemma occ_facts {k : ℕ} {X : GCell} (h : Occ k X) :
    X ≠ emptyG k ∧ (emptyG k).lt X = true ∧ X.lt (emptyG k) = false := by
  obtain ⟨L, rfl, hl, hx⟩ := h
  rw [emptyG_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    injection h with h
    obtain ⟨x, hx, hx0⟩ := hx
    rw [h] at hx
    exact hx0 (List.eq_of_mem_replicate hx)
  · show lexLt _ _ = true
    rw [← hl]; exact lexLt_zero_left L hx
  · show lexLt _ _ = false
    exact lexLt_zero_right _ _ (fun z hz => List.eq_of_mem_replicate hz)

lemma gcell_lt_irrefl (X : GCell) : X.lt X = false := by
  cases X with
  | wall => rfl
  | node L => exact lexLt_irrefl L

/-! ### The canonical view of a pattern with one occupied neighbour -/

def enc (X : GCell) (k : ℕ) (b : Dir → Bool) : Dir → GCell := fun i => if b i then X else emptyG k

def bLt (x y : Bool) : Bool := !x && y

def nbLtB (a b : Dir → Bool) : Bool :=
  if a 0 != b 0 then bLt (a 0) (b 0)
  else if a 1 != b 1 then bLt (a 1) (b 1)
  else if a 2 != b 2 then bLt (a 2) (b 2)
  else bLt (a 3) (b 3)

def betterB (nb : Dir → Bool) (p : (Dir → Bool) × (Dir → Dir)) (σ : Dir → Dir) :
    (Dir → Bool) × (Dir → Dir) :=
  if nbLtB (fun i => nb (σ i)) p.1 then (fun i => nb (σ i), σ) else p

def leastOfB (nb : Dir → Bool) : List (Dir → Dir) → (Dir → Bool) × (Dir → Dir)
  | [] => (nb, fun i => i)
  | s :: rest => rest.foldl (betterB nb) (fun i => nb (s i), s)

lemma enc_lt {k : ℕ} {X : GCell} (hX : Occ k X) (x y : Bool) :
    (if x then X else emptyG k).lt (if y then X else emptyG k) = bLt x y := by
  obtain ⟨_, h1, h2⟩ := occ_facts hX
  cases x <;> cases y <;> simp [bLt, h1, h2, gcell_lt_irrefl]

lemma enc_bne {k : ℕ} {X : GCell} (hX : Occ k X) (x y : Bool) :
    ((if x then X else emptyG k) != (if y then X else emptyG k)) = (x != y) := by
  obtain ⟨h0, _, _⟩ := occ_facts hX
  cases x <;> cases y <;> simp [h0, Ne.symm h0]

lemma nbLt_enc {k : ℕ} {X : GCell} (hX : Occ k X) (a b : Dir → Bool) :
    nbLtG (enc X k a) (enc X k b) = nbLtB a b := by
  simp only [nbLtG, nbLtB, enc, enc_bne hX, enc_lt hX]

lemma foldl_enc {k : ℕ} {X : GCell} (hX : Occ k X) (nb : Dir → Bool) :
    ∀ (l : List (Dir → Dir)) (best : Dir → Bool) (sb : Dir → Dir),
    l.foldl (betterG (enc X k nb)) (enc X k best, sb) =
      (enc X k (l.foldl (betterB nb) (best, sb)).1, (l.foldl (betterB nb) (best, sb)).2) := by
  intro l
  induction l with
  | nil => intro best sb; rfl
  | cons σ l ih =>
    intro best sb
    have h : betterG (enc X k nb) (enc X k best, sb) σ =
        (enc X k (betterB nb (best, sb) σ).1, (betterB nb (best, sb) σ).2) := by
      unfold betterG betterB
      rw [show permG σ (enc X k nb) = enc X k (fun i => nb (σ i)) from rfl, nbLt_enc hX]
      split <;> rfl
    simp only [List.foldl]
    rw [h]
    exact ih _ _

lemma leastOf_enc {k : ℕ} {X : GCell} (hX : Occ k X) (nb : Dir → Bool) :
    leastOfG (enc X k nb) syms = (enc X k (leastOfB nb syms).1, (leastOfB nb syms).2) := by
  unfold syms
  simp only [leastOfG, leastOfB]
  exact foldl_enc hX nb _ _ _

def single (δ : Dir) : Dir → Bool := fun l => decide (l = δ)

theorem leastB_single : ∀ δ : Dir, (leastOfB (single δ) syms).1 = single 3 := by decide +kernel

lemma canonG_single {k : ℕ} {X : GCell} (hX : Occ k X) (δ : Dir) :
    canonG (enc X k (single δ)) = enc X k (single 3) := by
  unfold canonG; rw [leastOf_enc hX, leastB_single]

lemma canonG_const (Y : GCell) : canonG (fun _ => Y) = fun _ => Y := by
  have key : ∀ (l : List (Dir → Dir)) (p : (Dir → GCell) × (Dir → Dir)), p.1 = (fun _ => Y) →
      (l.foldl (betterG (fun _ => Y)) p).1 = fun _ => Y := by
    intro l
    induction l with
    | nil => intro p hp; exact hp
    | cons σ l ih =>
      intro p hp; apply ih; unfold betterG; split
      · rfl
      · exact hp
  unfold canonG syms; simp only [leastOfG]; exact key _ _ rfl

/-! ### Directions and frames -/

def vec (d : Dir) : ℤ × ℤ :=
  match d.val with
  | 0 => (-1, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | _ => (0, -1)

def dneg (d : Dir) : Dir := ⟨(d.val + 2) % 4, by omega⟩
def perp (d : Dir) : Dir := ⟨(d.val + 1) % 4, by omega⟩

def pickF (P : (Dir → Dir) → Bool) : Dir → Dir := (syms.find? P).getD id

lemma pickF_spec (P : (Dir → Dir) → Bool) (h : ∃ g ∈ syms, P g = true) :
    pickF P ∈ syms ∧ P (pickF P) = true := by
  unfold pickF
  obtain ⟨g, hg, hP⟩ := h
  cases hf : syms.find? P with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd hP (by simpa using hf g hg)
  | some g' =>
    simp only [Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩

/-- The frame for a robot whose other robot is in direction `δ`: it sends the place `3` of the
canonical view to `δ`, and a perpendicular place `dd` to `w`. -/
def pA (δ dd w : Dir) : Dir → Dir :=
  pickF fun g => g 3 == δ && (g dd == w || !(dd.val == 0 || dd.val == 2))

/-- The frame for a robot that sees no other robot around it: it sends `dd` to `w`. -/
def pT (dd w : Dir) : Dir → Dir := pickF fun g => g dd == w

theorem exA : ∀ δ dd w : Dir, (w = perp δ ∨ w = dneg (perp δ)) →
    ∃ g ∈ syms, (g 3 == δ && (g dd == w || !(dd.val == 0 || dd.val == 2))) = true := by
  decide +kernel

theorem exT : ∀ dd w : Dir, ∃ g ∈ syms, (g dd == w) = true := by decide +kernel

theorem syms_one : ∀ g ∈ syms, g 1 = dneg (g 3) := by decide +kernel

theorem syms_inj : ∀ g ∈ syms, ∀ a b : Dir, g a = g b → a = b := by decide +kernel


/-! ### Two robots: contents and views -/

def one (k : ℕ) (a : Fin k) : GCell := .node (List.ofFn fun l : Fin k => if a = l then 1 else 0)
def two (k : ℕ) (a b : Fin k) : GCell :=
  .node (List.ofFn fun l : Fin k => (if a = l then 1 else 0) + (if b = l then 1 else 0))

lemma occ_one (k : ℕ) (a : Fin k) : Occ k (one k a) :=
  ⟨_, rfl, by simp, ⟨1, by simp [List.mem_ofFn], one_ne_zero⟩⟩

lemma two_comm (k : ℕ) (a b : Fin k) : two k a b = two k b a := by
  unfold two; congr 2; funext l; omega

def VA (k : ℕ) (a b : Fin k) : GView k := ⟨a, one k a, enc (one k b) k (single 3)⟩
def VT (k : ℕ) (a b : Fin k) : GView k := ⟨a, two k a b, fun _ => emptyG k⟩

def toZ (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ), (p.2 : ℤ))

/-- The point `b + x · vec v`. -/
def ap (b : ℤ × ℤ) (x : ℤ) (v : Dir) : ℤ × ℤ := (b.1 + x * (vec v).1, b.2 + x * (vec v).2)

lemma ap_ap (b : ℤ × ℤ) (x y : ℤ) (v : Dir) : ap (ap b x v) y v = ap b (x + y) v := by
  simp only [ap]; ext <;> simp <;> ring

lemma ap_zero (b : ℤ × ℤ) (v : Dir) : ap b 0 v = b := by simp [ap]

lemma toZ_inj {p q : ℕ × ℕ} (h : toZ p = toZ q) : p = q := by
  simp only [toZ, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

lemma nbr_off {m n : ℕ} {p : ℕ × ℕ} (hp : OffB m n p) (d : Dir) :
    ∃ q, nbrPos m n p d = some q ∧ toZ q = ap (toZ p) 1 d := by
  obtain ⟨a, b⟩ := p
  simp only [OffB] at hp
  have ha : a ≠ 0 := by omega
  have hb : b ≠ 0 := by omega
  fin_cases d
  · refine ⟨(a - 1, b), ?_, ?_⟩
    · simp [nbrPos, ha]; omega
    · simp [toZ, ap, vec]; omega
  · refine ⟨(a, b + 1), ?_, ?_⟩
    · simp [nbrPos]; omega
    · simp [toZ, ap, vec]
  · refine ⟨(a + 1, b), ?_, ?_⟩
    · simp [nbrPos]; omega
    · simp [toZ, ap, vec]
  · refine ⟨(a, b - 1), ?_, ?_⟩
    · simp [nbrPos, hb]; omega
    · simp [toZ, ap, vec]; omega

lemma vec_inj : ∀ a b : Dir, vec a = vec b → a = b := by decide +kernel

lemma ap_one_ne (Q : ℤ × ℤ) (d : Dir) : ap Q 1 d ≠ Q := by
  fin_cases d <;> simp [ap, vec, Prod.ext_iff]

lemma ap_one_inj (Q : ℤ × ℤ) (d e : Dir) (h : ap Q 1 d = ap Q 1 e) : d = e := by
  apply vec_inj
  simp only [ap, Prod.mk.injEq] at h
  ext <;> omega

section Pair
variable {k r : ℕ} (c : GConfig k r) (i j : Fin r) (hij : i ≠ j) (hall : ∀ x, x = i ∨ x = j)
include hij hall

lemma card_pair (P : Fin r → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin r)).filter P).card =
      (if P i then 1 else 0) + (if P j then 1 else 0) := by
  have hu : (Finset.univ : Finset (Fin r)) = {i, j} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall x
  rw [hu, Finset.filter_insert, Finset.filter_singleton]
  by_cases hi : P i <;> by_cases hj : P j <;> simp [hi, hj, hij]

lemma content_one (q : ℕ × ℕ) (hi : (c i).pos = q) (hj : (c j).pos ≠ q) :
    contentG c q = one k (c i).col := by
  unfold contentG one countG
  congr 2; funext l
  rw [card_pair i j hij hall]
  simp [hi, hj]

lemma content_two (q : ℕ × ℕ) (hi : (c i).pos = q) (hj : (c j).pos = q) :
    contentG c q = two k (c i).col (c j).col := by
  unfold contentG two countG
  congr 2; funext l
  rw [card_pair i j hij hall]
  simp [hi, hj]

lemma content_none (q : ℕ × ℕ) (hi : (c i).pos ≠ q) (hj : (c j).pos ≠ q) :
    contentG c q = emptyG k := by
  apply contentG_free
  intro x; rcases hall x with rfl | rfl <;> assumption

/-- The neighbourhood of robot `i` when robot `j` is on the neighbour in direction `δ`. -/
lemma nbhd_adj {m n : ℕ} (hoff : OffB m n (c i).pos) (δ : Dir)
    (hj : toZ (c j).pos = ap (toZ (c i).pos) 1 δ) :
    nbhdG m n c (c i).pos = enc (one k (c j).col) k (single δ) := by
  funext e
  obtain ⟨q, hq, hqz⟩ := nbr_off hoff e
  unfold nbhdG
  rw [hq]
  simp only [enc, single]
  have hiq : (c i).pos ≠ q := by
    intro h; rw [← h] at hqz; exact ap_one_ne _ e hqz.symm
  by_cases he : e = δ
  · subst he
    have : (c j).pos = q := toZ_inj (hj.trans hqz.symm)
    simp only [decide_true, ite_true]
    exact content_one c j i (Ne.symm hij) (fun x => (hall x).symm) q this hiq
  · have hjq : (c j).pos ≠ q := by
      intro h; rw [h] at hj; exact he (ap_one_inj _ _ _ (hqz.symm.trans hj))
    simp only [he, decide_false]
    exact content_none c i j hij hall q hiq hjq

lemma nbhd_tower {m n : ℕ} (hoff : OffB m n (c i).pos) (hj : (c j).pos = (c i).pos) :
    nbhdG m n c (c i).pos = fun _ => emptyG k := by
  funext e
  obtain ⟨q, hq, hqz⟩ := nbr_off hoff e
  unfold nbhdG
  rw [hq]
  have hiq : (c i).pos ≠ q := by
    intro h; rw [← h] at hqz; exact ap_one_ne _ e hqz.symm
  exact content_none c i j hij hall q hiq (hj ▸ hiq)

lemma view_adj {m n : ℕ} (hoff : OffB m n (c i).pos) (δ : Dir)
    (hj : toZ (c j).pos = ap (toZ (c i).pos) 1 δ) :
    viewG m n c i = VA k (c i).col (c j).col := by
  have hne : (c j).pos ≠ (c i).pos := by
    intro h; rw [h] at hj; exact ap_one_ne _ δ hj.symm
  unfold viewG VA
  rw [nbhd_adj c i j hij hall hoff δ hj, canonG_single (occ_one k _),
    content_one c i j hij hall _ rfl hne]

lemma view_tower {m n : ℕ} (hoff : OffB m n (c i).pos) (hj : (c j).pos = (c i).pos) :
    viewG m n c i = VT k (c i).col (c j).col := by
  unfold viewG VT
  rw [nbhd_tower c i j hij hall hoff hj, canonG_const, content_two c i j hij hall _ rfl hj]

end Pair


/-! ### One robot of a pair: frame and move -/

def dirOf (σ : ℤ) (v : Dir) : Dir := if σ = 1 then v else dneg v

def ddOf : Move → Dir
  | .stay => 0
  | .step d => d

/-- The frame the adversary gives a robot of a pair: `σ` is the position of the other robot on
the axis `v` (`0`: a tower), `w` the perpendicular direction it wants for a sideways move. -/
def frameOf (σ : ℤ) (v : Dir) (mv : Move) (w : Dir) : Dir → Dir :=
  if σ = 0 then pT (ddOf mv) w else pA (dirOf σ v) (ddOf mv) w

/-- The move along the axis (`none`: a sideways move, or any move out of a tower). -/
def lm (σ : ℤ) : Move → Option ℤ
  | .stay => some 0
  | .step dd => if σ = 0 then none else if dd.val = 3 then some σ
      else if dd.val = 1 then some (-σ) else none

def Perp (v w : Dir) : Prop := w = perp v ∨ w = dneg (perp v)

theorem perp_dir : ∀ v w : Dir, (w = perp v ∨ w = dneg (perp v)) →
    (w = perp v ∨ w = dneg (perp v)) ∧ (w = perp (dneg v) ∨ w = dneg (perp (dneg v))) := by
  decide +kernel

lemma ap_dirOf (Q : ℤ × ℤ) (σ : ℤ) (hσ : σ = -1 ∨ σ = 1) (v : Dir) :
    ap Q 1 (dirOf σ v) = ap Q σ v := by
  rcases hσ with rfl | rfl <;> fin_cases v <;> simp [ap, vec, dirOf, dneg]

lemma ap_dneg (Q : ℤ × ℤ) (x : ℤ) (v : Dir) : ap Q x (dneg v) = ap Q (-x) v := by
  fin_cases v <;> simp [ap, vec, dneg]

lemma newPos_off {m n : ℕ} {p : ℕ × ℕ} (hp : OffB m n p) (dd : Dir) (g : Dir → Dir) :
    toZ (newPos m n p (.step dd) g) = ap (toZ p) 1 (g dd) := by
  obtain ⟨q, hq, hqz⟩ := nbr_off hp (g dd)
  simp only [newPos, hq]; exact hqz

lemma pT_spec (dd w : Dir) : pT dd w ∈ syms ∧ pT dd w dd = w := by
  obtain ⟨h1, h2⟩ := pickF_spec _ (exT dd w)
  refine ⟨h1, ?_⟩
  show pickF _ dd = w
  simpa using h2

lemma pA_spec (δ dd w : Dir) (hw : w = perp δ ∨ w = dneg (perp δ)) :
    pA δ dd w ∈ syms ∧ pA δ dd w 3 = δ ∧ ((dd.val = 0 ∨ dd.val = 2) → pA δ dd w dd = w) ∧
      pA δ dd w 1 = dneg δ := by
  obtain ⟨h1, h2⟩ := pickF_spec _ (exA δ dd w hw)
  have h2' : pA δ dd w 3 = δ ∧ (pA δ dd w dd = w ∨ ¬(dd.val = 0 ∨ dd.val = 2)) := by
    simpa [pA] using h2
  refine ⟨h1, h2'.1, fun h => h2'.2.resolve_right (not_not.mpr h), ?_⟩
  exact (syms_one _ h1).trans (congrArg dneg h2'.1)

lemma perp_of_dirOf (σ : ℤ) (v w : Dir) (hw : Perp v w) :
    w = perp (dirOf σ v) ∨ w = dneg (perp (dirOf σ v)) := by
  have h := perp_dir v w hw
  simp only [dirOf]; split
  · exact h.1
  · exact h.2

section Robot
variable {k r : ℕ} (c : GConfig k r) (i j : Fin r) (hij : i ≠ j) (hall : ∀ x, x = i ∨ x = j)
include hij hall

lemma pair_view {m n : ℕ} (hoff : OffB m n (c i).pos) (σ : ℤ) (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1)
    (v : Dir) (hj : toZ (c j).pos = ap (toZ (c i).pos) σ v) :
    viewG m n c i = if σ = 0 then VT k (c i).col (c j).col else VA k (c i).col (c j).col := by
  rcases hσ with rfl | rfl | rfl
  · rw [← ap_dirOf _ _ (Or.inl rfl)] at hj
    simp only [show (-1 : ℤ) ≠ 0 by norm_num, ite_false]
    exact view_adj c i j hij hall hoff _ hj
  · rw [ap_zero] at hj
    simp only [ite_true]
    exact view_tower c i j hij hall hoff (toZ_inj hj)
  · rw [← ap_dirOf _ _ (Or.inr rfl)] at hj
    simp only [show (1 : ℤ) ≠ 0 by norm_num, ite_false]
    exact view_adj c i j hij hall hoff _ hj

lemma pair_frame {m n : ℕ} (hoff : OffB m n (c i).pos) (σ : ℤ) (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1)
    (v w : Dir) (hw : Perp v w) (hj : toZ (c j).pos = ap (toZ (c i).pos) σ v) (mv : Move) :
    frameOf σ v mv w ∈ syms ∧ ∀ l, nbhdG m n c (c i).pos (frameOf σ v mv w l) =
      canonG (nbhdG m n c (c i).pos) l := by
  by_cases h0 : σ = 0
  · subst h0
    rw [ap_zero] at hj
    simp only [frameOf, ite_true]
    refine ⟨(pT_spec _ _).1, fun l => ?_⟩
    rw [nbhd_tower c i j hij hall hoff (toZ_inj hj), canonG_const]
  · have hσ' : σ = -1 ∨ σ = 1 := by omega
    simp only [frameOf, h0, ite_false]
    obtain ⟨hs, h3, -, -⟩ := pA_spec (dirOf σ v) (ddOf mv) w (perp_of_dirOf σ v w hw)
    refine ⟨hs, fun l => ?_⟩
    rw [← ap_dirOf _ _ hσ'] at hj
    rw [nbhd_adj c i j hij hall hoff _ hj, canonG_single (occ_one k _)]
    simp only [enc, single]
    by_cases hl : l = 3
    · subst hl; simp [h3]
    · have : pA (dirOf σ v) (ddOf mv) w l ≠ dirOf σ v := fun h =>
        hl (syms_inj _ hs l 3 (h.trans h3.symm))
      simp [hl, this]

lemma pair_move {m n : ℕ} (hoff : OffB m n (c i).pos) (σ : ℤ) (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1)
    (v w : Dir) (hw : Perp v w) (mv : Move) :
    toZ (newPos m n (c i).pos mv (frameOf σ v mv w)) =
      match lm σ mv with
      | some d => ap (toZ (c i).pos) d v
      | none => ap (toZ (c i).pos) 1 w := by
  cases mv with
  | stay => simp [newPos, lm, ap_zero]
  | step dd =>
    rw [newPos_off hoff]
    by_cases h0 : σ = 0
    · subst h0
      simp only [frameOf, ite_true, lm, ddOf]
      rw [(pT_spec dd w).2]
    · have hσ' : σ = -1 ∨ σ = 1 := by omega
      simp only [frameOf, h0, ite_false, lm, ddOf]
      obtain ⟨hs, h3, hdd, h1⟩ := pA_spec (dirOf σ v) dd w (perp_of_dirOf σ v w hw)
      by_cases e3 : dd.val = 3
      · have : dd = 3 := Fin.ext e3
        subst this
        simp only [show (3 : Dir).val = 3 from rfl, ite_true]
        rw [h3, ap_dirOf _ _ hσ']
      · by_cases e1 : dd.val = 1
        · have : dd = 1 := Fin.ext e1
          subst this
          simp only [show (1 : Dir).val = 1 from rfl, ite_true, show (1 : ℕ) ≠ 3 by norm_num,
            ite_false]
          rw [h1, ap_dneg]
          rcases hσ' with rfl | rfl <;> fin_cases v <;> simp [ap, vec, dirOf, dneg]
        · simp only [e3, e1, ite_false]
          rw [hdd (by omega)]

end Robot


/-! ## The pair on a line: an abstract finite system -/

abbrev St (k : ℕ) := Fin k × Fin k × Fin 3

/-- The position of robot 1 relative to robot 0 on the axis: `-1`, `0` (a tower) or `1`. -/
def rz {k : ℕ} (s : St k) : ℤ := (s.2.2.val : ℤ) - 1

lemma rz_range {k : ℕ} (s : St k) : rz s = -1 ∨ rz s = 0 ∨ rz s = 1 := by
  unfold rz; have := s.2.2.isLt; omega

def mkR (x : ℤ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

lemma rz_mkR {k : ℕ} (a b : Fin k) (x : ℤ) (h1 : -1 ≤ x) (h2 : x ≤ 1) : rz ((a, b, mkR x) : St k) = x := by
  unfold rz mkR; split_ifs <;> simp <;> omega

inductive Ev (k : ℕ) where
  | det (s' : St k) (d : ℤ)
  | turn (b : Bool) (s' : St k)
  | iso

section Line
variable {k : ℕ} (rule : GView k → Fin k × Move)

def view0 (s : St k) : GView k := if rz s = 0 then VT k s.1 s.2.1 else VA k s.1 s.2.1
def view1 (s : St k) : GView k := if rz s = 0 then VT k s.2.1 s.1 else VA k s.2.1 s.1

def act0 (s : St k) : Fin k × Move := rule (view0 s)
def act1 (s : St k) : Fin k × Move := rule (view1 s)

def mv0 (s : St k) : Option ℤ := lm (rz s) (act0 rule s).2
def mv1 (s : St k) : Option ℤ := lm (-rz s) (act1 rule s).2

/-- **The event of a state**: a deterministic move along the axis (`det`, with the new state
and the move of robot 0), a turn or a split (`turn b`: robot 0 leaves the axis if `b`, robot 1
otherwise), or a separation (`iso`). -/
def ev (s : St k) : Ev k :=
  match mv0 rule s, mv1 rule s with
  | some d0, some d1 =>
    if -1 ≤ rz s + d1 - d0 ∧ rz s + d1 - d0 ≤ 1 then
      .det ((act0 rule s).1, (act1 rule s).1, mkR (rz s + d1 - d0)) d0
    else .iso
  | none, some d1 => if rz s + d1 = 0 then .turn true ((act0 rule s).1, (act1 rule s).1, 0) else .iso
  | some d0, none => if d0 = rz s then .turn false ((act0 rule s).1, (act1 rule s).1, 2) else .iso
  | none, none => .iso

def isDet (s : St k) : Bool := match ev rule s with
  | .det _ _ => true
  | _ => false

def relStep (s : St k) : St k := match ev rule s with
  | .det s' _ => s'
  | _ => s

def disp (s : St k) : ℤ := match ev rule s with
  | .det _ d => d
  | _ => 0

def relIter (n : ℕ) (s : St k) : St k := (relStep rule)^[n] s

def dsum (s : St k) : ℕ → ℤ
  | 0 => 0
  | n + 1 => dsum s n + disp rule (relIter rule n s)

def pivotOf (s : St k) (x : ℤ) : ℤ := match ev rule s with
  | .turn false _ => x + rz s
  | _ => x

def HasEv (s : St k) : Prop := ∃ n, isDet rule (relIter rule n s) = false

open Classical in
/-- The position on the axis of the next pivot. -/
noncomputable def kap (s : St k) (x : ℤ) : ℤ :=
  if h : HasEv rule s then
    pivotOf rule (relIter rule (Nat.find h) s) (x + dsum rule s (Nat.find h))
  else 0

lemma relIter_succ (n : ℕ) (s : St k) :
    relIter rule (n + 1) s = relStep rule (relIter rule n s) :=
  Function.iterate_succ_apply' _ _ _

lemma lm_range (σ : ℤ) (mv : Move) (d : ℤ) (h : lm σ mv = some d) : d = 0 ∨ d = σ ∨ d = -σ := by
  cases mv with
  | stay => simp [lm] at h; omega
  | step dd =>
    simp only [lm] at h
    split_ifs at h <;> simp_all

lemma disp_range (s : St k) : -1 ≤ disp rule s ∧ disp rule s ≤ 1 := by
  unfold disp ev
  have hr := rz_range s
  cases h0 : mv0 rule s with
  | none =>
    cases h1 : mv1 rule s with
    | none => simp
    | some d1 => simp only; split_ifs <;> simp
  | some d0 =>
    have := lm_range _ _ _ h0
    cases h1 : mv1 rule s with
    | none => simp only; split_ifs <;> simp
    | some d1 => simp only; split_ifs <;> simp <;> omega

lemma dsum_bound (s : St k) (n : ℕ) : -(n : ℤ) ≤ dsum rule s n ∧ dsum rule s n ≤ n := by
  induction n with
  | zero => simp [dsum]
  | succ n ih =>
    have := disp_range rule (relIter rule n s)
    simp only [dsum]; push_cast; omega

/-- Pigeonhole: the orbit of a state repeats within `card` steps. -/
lemma repeat_ (s : St k) : ∃ i j, i < j ∧ j ≤ Fintype.card (St k) ∧
    relIter rule i s = relIter rule j s := by
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin (Fintype.card (St k) + 1) => relIter rule x.val s) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact ⟨a, b, h, by omega, he⟩
  · exact ⟨b, a, h, by omega, he.symm⟩

lemma relIter_add (a b : ℕ) (s : St k) :
    relIter rule (a + b) s = relIter rule a (relIter rule b s) := by
  unfold relIter; rw [Function.iterate_add_apply]

lemma shift {i j : ℕ} {s : St k} (he : relIter rule i s = relIter rule j s) (q : ℕ) :
    relIter rule (i + q) s = relIter rule (j + q) s := by
  rw [Nat.add_comm i, Nat.add_comm j, relIter_add, relIter_add, he]

lemma reduce {i j : ℕ} {s : St k} (hij : i < j) (he : relIter rule i s = relIter rule j s) :
    ∀ t, ∃ t' < j, relIter rule t s = relIter rule t' s := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < j
    · exact ⟨t, ht, rfl⟩
    · obtain ⟨q, rfl⟩ : ∃ q, t = j + q := ⟨t - j, by omega⟩
      obtain ⟨t', ht', he'⟩ := ih (i + q) (by omega)
      exact ⟨t', ht', (shift rule he q).symm.trans he'⟩

/-- **The first event comes within `card` steps**, if it comes at all. -/
lemma find_lt (s : St k) (h : HasEv rule s) : Nat.find h < Fintype.card (St k) := by
  obtain ⟨i, j, hij, hj, he⟩ := repeat_ rule s
  have hspec := Nat.find_spec h
  obtain ⟨n', hn', he'⟩ := reduce rule hij he (Nat.find h)
  have : Nat.find h ≤ n' := Nat.find_min' h (by rw [← he']; exact hspec)
  omega

lemma dsum_shift {i j : ℕ} {s : St k} (he : relIter rule i s = relIter rule j s) (q : ℕ) :
    dsum rule s (j + q) - dsum rule s (i + q) = dsum rule s j - dsum rule s i := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    simp only [dsum]
    rw [shift rule he q]; linarith

/-- **No drift without bound**: if the displacements of a deterministic orbit stay bounded,
they stay within `card`. -/
lemma dsum_bounded (s : St k) (M : ℤ) (hM : ∀ n, dsum rule s n ≤ M ∧ -M ≤ dsum rule s n) :
    ∀ n, dsum rule s n ≤ Fintype.card (St k) ∧ -(Fintype.card (St k) : ℤ) ≤ dsum rule s n := by
  obtain ⟨i, j, hij, hj, he⟩ := repeat_ rule s
  set Δ := dsum rule s j - dsum rule s i
  have hlin : ∀ q : ℕ, dsum rule s (i + q * (j - i)) = dsum rule s i + q * Δ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 := dsum_shift rule he (q * (j - i))
      have h2 : j + q * (j - i) = i + (q + 1) * (j - i) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [h2] at h1
      push_cast
      linarith
  have hΔ : Δ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hM (i + (M + dsum rule s i + 1).toNat * (j - i))).2
      rw [hlin] at this
      have h3 : ((M + dsum rule s i + 1).toNat : ℤ) ≥ M + dsum rule s i + 1 := Int.self_le_toNat _
      have h5 : ((M + dsum rule s i + 1).toNat : ℤ) * Δ ≤ -((M + dsum rule s i + 1).toNat : ℤ) := by
        nlinarith
      linarith
    · have := (hM (i + (M - dsum rule s i + 1).toNat * (j - i))).1
      rw [hlin] at this
      have h3 : ((M - dsum rule s i + 1).toNat : ℤ) ≥ M - dsum rule s i + 1 := Int.self_le_toNat _
      have h5 : ((M - dsum rule s i + 1).toNat : ℤ) * Δ ≥ ((M - dsum rule s i + 1).toNat : ℤ) := by
        nlinarith
      linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < j
    · have := dsum_bound rule s n; constructor <;> push_cast <;> omega
    · obtain ⟨q, rfl⟩ : ∃ q, n = j + q := ⟨n - j, by omega⟩
      have h1 := dsum_shift rule he q
      have h2 := ih (i + q) (by omega)
      constructor <;> linarith [h2.1, h2.2]

end Line


/-! ## The adversary on the line: witnesses and pivots -/

/-- A **witness**: the pivot `b`, the axis `v`, the state `s0` and the position `x0` of robot 0
right after the last turn, and the number `τ` of deterministic rounds since. -/
structure Wit (k : ℕ) where
  b : ℤ × ℤ
  v : Dir
  s0 : St k
  x0 : ℤ
  τ : ℕ

def boxOK (ρ : ℤ × ℤ) (K : ℤ) (q : ℤ × ℤ) : Prop :=
  -K ≤ q.1 - ρ.1 ∧ q.1 - ρ.1 ≤ K ∧ -K ≤ q.2 - ρ.2 ∧ q.2 - ρ.2 ≤ K

instance (ρ : ℤ × ℤ) (K : ℤ) (q : ℤ × ℤ) : Decidable (boxOK ρ K q) := by
  unfold boxOK; infer_instance

lemma boxOK_ap {ρ P : ℤ × ℤ} {K L x : ℤ} (hP : boxOK ρ K P) (hx : -L ≤ x ∧ x ≤ L) (v : Dir) :
    boxOK ρ (K + L) (ap P x v) := by
  unfold boxOK at *
  fin_cases v <;> simp [ap, vec] <;> omega

lemma boxOK_mono {ρ q : ℤ × ℤ} {K L : ℤ} (h : boxOK ρ K q) (hKL : K ≤ L) : boxOK ρ L q := by
  unfold boxOK at *; omega

section Loop
variable {k : ℕ} (rule : GView k → Fin k × Move) (ρ : ℤ × ℤ) (K : ℤ)

def cur (W : Wit k) : St k := relIter rule W.τ W.s0
def curx (W : Wit k) : ℤ := W.x0 + dsum rule W.s0 W.τ
def P0 (W : Wit k) : ℤ × ℤ := ap W.b (curx rule W) W.v
def P1 (W : Wit k) : ℤ × ℤ := ap W.b (curx rule W + rz (cur rule W)) W.v

def pivotPt (W : Wit k) : ℤ × ℤ := ap W.b (pivotOf rule (cur rule W) (curx rule W)) W.v

/-- The side of the new axis: the one that keeps the next pivot in the box. -/
noncomputable def chooseAx (P : ℤ × ℤ) (s : St k) (x : ℤ) (w : Dir) : Dir :=
  if boxOK ρ K (ap P (kap rule s x) w) then w else dneg w

noncomputable def newAx (W : Wit k) : Dir := match ev rule (cur rule W) with
  | .turn b s' => chooseAx rule ρ K (pivotPt rule W) s' (if b then 1 else 0) (perp W.v)
  | _ => perp W.v

noncomputable def stepW (W : Wit k) : Option (Wit k) := match ev rule (cur rule W) with
  | .det _ _ => some ⟨W.b, W.v, W.s0, W.x0, W.τ + 1⟩
  | .turn b s' => some ⟨pivotPt rule W, newAx rule ρ K W, s', if b then 1 else 0, 0⟩
  | .iso => none

noncomputable def Wseq (W0 : Wit k) : ℕ → Option (Wit k)
  | 0 => some W0
  | u + 1 => (Wseq W0 u).bind (stepW rule ρ K)

/-- The invariant of the witnesses. -/
def Inv (W : Wit k) : Prop :=
  (-1 ≤ W.x0 ∧ W.x0 ≤ 1) ∧ (∀ m < W.τ, isDet rule (relIter rule m W.s0) = true) ∧
    boxOK ρ K W.b ∧ (HasEv rule W.s0 → boxOK ρ K (ap W.b (kap rule W.s0 W.x0) W.v))

lemma kap_bound (s : St k) (x : ℤ) (hx : -1 ≤ x ∧ x ≤ 1) :
    -((Fintype.card (St k) : ℤ) + 1) ≤ kap rule s x ∧ kap rule s x ≤ Fintype.card (St k) + 1 := by
  unfold kap
  split
  · rename_i h
    have h1 := find_lt rule s h
    have h2 := dsum_bound rule s (Nat.find h)
    unfold pivotOf
    have h3 := rz_range (relIter rule (Nat.find h) s)
    split <;> constructor <;> push_cast at * <;> omega
  · constructor <;> omega

lemma choose_ok (P : ℤ × ℤ) (hP : boxOK ρ K P) (s : St k) (x : ℤ)
    (hκ : -K ≤ kap rule s x ∧ kap rule s x ≤ K) (w : Dir) :
    boxOK ρ K (ap P (kap rule s x) (chooseAx rule ρ K P s x w)) := by
  unfold chooseAx
  split
  · assumption
  · rename_i h
    rw [ap_dneg]
    unfold boxOK at *
    fin_cases w <;> simp [ap, vec] at h ⊢ <;> omega

lemma find_eq (W : Wit k) (hdet : ∀ m < W.τ, isDet rule (relIter rule m W.s0) = true)
    (hcur : isDet rule (cur rule W) = false) :
    ∃ h : HasEv rule W.s0, Nat.find h = W.τ := by
  refine ⟨⟨W.τ, hcur⟩, ?_⟩
  apply le_antisymm (Nat.find_min' _ hcur)
  by_contra hlt
  push Not at hlt
  have h1 := hdet _ hlt
  have h2 := Nat.find_spec (⟨W.τ, hcur⟩ : HasEv rule W.s0)
  rw [h1] at h2; exact absurd h2 (by simp)

lemma kap_cur (W : Wit k) (hdet : ∀ m < W.τ, isDet rule (relIter rule m W.s0) = true)
    (hcur : isDet rule (cur rule W) = false) :
    HasEv rule W.s0 ∧ kap rule W.s0 W.x0 = pivotOf rule (cur rule W) (curx rule W) := by
  obtain ⟨h, hf⟩ := find_eq rule W hdet hcur
  refine ⟨h, ?_⟩
  unfold kap
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [hf, cur, curx]

/-- **The invariant is kept** (with `K ≥ card + 1`). -/
lemma inv_step (hK : (Fintype.card (St k) : ℤ) + 1 ≤ K) (W W' : Wit k) (hW : Inv rule ρ K W)
    (hs : stepW rule ρ K W = some W') : Inv rule ρ K W' := by
  obtain ⟨hx, hdet, hb, hkap⟩ := hW
  unfold stepW at hs
  cases he : ev rule (cur rule W) with
  | det s' d =>
    rw [he] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    refine ⟨hx, fun m hm => ?_, hb, hkap⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact hdet m hm
    · show isDet rule (cur rule W) = true
      unfold isDet; rw [he]
  | turn b s' =>
    rw [he] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    have hnd : isDet rule (cur rule W) = false := by unfold isDet; rw [he]
    obtain ⟨hev, hk⟩ := kap_cur rule W hdet hnd
    have hpiv : boxOK ρ K (pivotPt rule W) := by
      unfold pivotPt; rw [← hk]; exact hkap hev
    have hx' : -1 ≤ (if b then (1 : ℤ) else 0) ∧ (if b then (1 : ℤ) else 0) ≤ 1 := by
      split <;> omega
    refine ⟨hx', fun m hm => absurd hm (Nat.not_lt_zero m), hpiv, fun _ => ?_⟩
    have hkb := kap_bound rule s' (if b then (1 : ℤ) else 0) hx'
    have hc := choose_ok rule ρ K (pivotPt rule W) hpiv s' (if b then (1 : ℤ) else 0)
      ⟨by omega, by omega⟩ (perp W.v)
    have hn : newAx rule ρ K W =
        chooseAx rule ρ K (pivotPt rule W) s' (if b then (1 : ℤ) else 0) (perp W.v) := by
      unfold newAx; rw [he]
    show boxOK ρ K (ap (pivotPt rule W) (kap rule s' (if b then (1 : ℤ) else 0))
      (newAx rule ρ K W))
    rw [hn]; exact hc
  | iso => rw [he] at hs; simp at hs

lemma inv_init (hK : (Fintype.card (St k) : ℤ) + 1 ≤ K) (v : Dir) (s0 : St k) :
    Inv rule ρ K ⟨ρ, v, s0, 0, 0⟩ := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun m hm => absurd hm (Nat.not_lt_zero m), ?_, fun _ => ?_⟩
  · show boxOK ρ K ρ
    unfold boxOK; omega
  · show boxOK ρ K (ap ρ (kap rule s0 0) v)
    have := kap_bound rule s0 0 ⟨by norm_num, by norm_num⟩
    have h0 : boxOK ρ 0 ρ := by unfold boxOK; omega
    have := boxOK_ap h0 (L := K) (x := kap rule s0 0) ⟨by omega, by omega⟩ v
    simpa using this

lemma Wseq_inv (hK : (Fintype.card (St k) : ℤ) + 1 ≤ K) (W0 : Wit k) (h0 : Inv rule ρ K W0) :
    ∀ u W, Wseq rule ρ K W0 u = some W → Inv rule ρ K W := by
  intro u
  induction u with
  | zero => intro W h; simp only [Wseq, Option.some.injEq] at h; subst h; exact h0
  | succ u ih =>
    intro W h
    simp only [Wseq] at h
    cases hu : Wseq rule ρ K W0 u with
    | none => rw [hu] at h; simp at h
    | some W1 =>
      rw [hu] at h
      exact inv_step rule ρ K hK W1 W (ih W1 hu) h

/-- **Positions within a stretch that ends**: robot 0 is within `card` of the pivot. -/
lemma curx_bound (W : Wit k) (hW : Inv rule ρ K W) (hev : HasEv rule W.s0) :
    -(Fintype.card (St k) : ℤ) ≤ curx rule W ∧ curx rule W ≤ Fintype.card (St k) := by
  obtain ⟨hx, hdet, -, -⟩ := hW
  have h1 := find_lt rule W.s0 hev
  have h2 : W.τ ≤ Nat.find hev := by
    by_contra hlt; push Not at hlt
    have := hdet _ hlt
    rw [Nat.find_spec hev] at this; exact absurd this (by simp)
  have h3 := dsum_bound rule W.s0 W.τ
  unfold curx
  constructor <;> omega

/-- **A stretch without an event never ends.** -/
lemma Wseq_noev (W0 : Wit k) (u : ℕ) (W : Wit k) (hu : Wseq rule ρ K W0 u = some W)
    (hno : ¬ HasEv rule W.s0) :
    ∀ d, Wseq rule ρ K W0 (u + d) = some ⟨W.b, W.v, W.s0, W.x0, W.τ + d⟩ := by
  intro d
  induction d with
  | zero => simpa using hu
  | succ d ih =>
    rw [← Nat.add_assoc]
    simp only [Wseq, ih, Option.bind_some]
    have hdet : isDet rule (relIter rule (W.τ + d) W.s0) = true := by
      by_contra h; exact hno ⟨_, by simpa using h⟩
    unfold stepW
    unfold isDet at hdet
    split at hdet
    · rename_i s' dd he
      simp only [cur]; rw [he]; rfl
    · simp at hdet

end Loop


/-! ## The adversary in the grid -/

lemma stepG_col (alg : GridAlgo) (m n : ℕ) (σ : Fin alg.robots → Dir → Dir)
    (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) :
    (stepG alg m n σ c i).col = (alg.rule (viewG m n c i)).1 := by
  unfold stepG
  rcases alg.rule (viewG m n c i) with ⟨col, mv⟩
  cases mv with
  | stay => rfl
  | step d =>
    simp only
    cases nbrPos m n (c i).pos (σ i d) <;> rfl

lemma newAx_perp {k : ℕ} (rule : GView k → Fin k × Move) (ρ : ℤ × ℤ) (K : ℤ) (W : Wit k) :
    Perp W.v (newAx rule ρ K W) := by
  unfold newAx
  split
  · unfold chooseAx; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact Or.inl rfl

lemma P1_eq {k : ℕ} (rule : GView k → Fin k × Move) (W : Wit k) :
    P1 rule W = ap (P0 rule W) (rz (cur rule W)) W.v := by
  unfold P1 P0; rw [ap_ap]

section Grid
variable (alg : GridAlgo) (i0 i1 : Fin alg.robots) (ρ : ℤ × ℤ) (K : ℤ)

def Match (c : GConfig alg.colours alg.robots) (W : Wit alg.colours) : Prop :=
  toZ (c i0).pos = P0 alg.rule W ∧ (c i0).col = (cur alg.rule W).1 ∧
    toZ (c i1).pos = P1 alg.rule W ∧ (c i1).col = (cur alg.rule W).2.1

noncomputable def w0 (W : Wit alg.colours) : Dir := match ev alg.rule (cur alg.rule W) with
  | .turn true _ => newAx alg.rule ρ K W
  | _ => perp W.v

noncomputable def w1 (W : Wit alg.colours) : Dir := match ev alg.rule (cur alg.rule W) with
  | .turn false _ => newAx alg.rule ρ K W
  | _ => dneg (perp W.v)

lemma w0_perp (W : Wit alg.colours) : Perp W.v (w0 alg ρ K W) := by
  unfold w0; split
  · exact newAx_perp _ _ _ _
  · exact Or.inl rfl

lemma w1_perp (W : Wit alg.colours) : Perp W.v (w1 alg ρ K W) := by
  unfold w1; split
  · exact newAx_perp _ _ _ _
  · exact Or.inr rfl

/-- **The adversary's frames** for the pair described by the witness `W`. -/
noncomputable def F (W : Wit alg.colours) : Fin alg.robots → Dir → Dir := fun i =>
  if i = i0 then frameOf (rz (cur alg.rule W)) W.v (act0 alg.rule (cur alg.rule W)).2 (w0 alg ρ K W)
  else frameOf (-rz (cur alg.rule W)) W.v (act1 alg.rule (cur alg.rule W)).2 (w1 alg ρ K W)

variable (h01 : i0 ≠ i1) (hall : ∀ x, x = i0 ∨ x = i1)
include h01 hall

lemma sim_setup {m n : ℕ} (c : GConfig alg.colours alg.robots) (W : Wit alg.colours)
    (hM : Match alg i0 i1 c W) (h0 : OffB m n (c i0).pos) (h1 : OffB m n (c i1).pos) :
    (∀ i, F alg i0 ρ K W i ∈ syms ∧ ∀ l, nbhdG m n c (c i).pos (F alg i0 ρ K W i l) =
      canonG (nbhdG m n c (c i).pos) l) ∧
    toZ (stepG alg m n (F alg i0 ρ K W) c i0).pos = (match mv0 alg.rule (cur alg.rule W) with
      | some d => ap (P0 alg.rule W) d W.v
      | none => ap (P0 alg.rule W) 1 (w0 alg ρ K W)) ∧
    toZ (stepG alg m n (F alg i0 ρ K W) c i1).pos = (match mv1 alg.rule (cur alg.rule W) with
      | some d => ap (P1 alg.rule W) d W.v
      | none => ap (P1 alg.rule W) 1 (w1 alg ρ K W)) ∧
    (stepG alg m n (F alg i0 ρ K W) c i0).col = (act0 alg.rule (cur alg.rule W)).1 ∧
    (stepG alg m n (F alg i0 ρ K W) c i1).col = (act1 alg.rule (cur alg.rule W)).1 := by
  obtain ⟨hp0, hc0, hp1, hc1⟩ := hM
  set s := cur alg.rule W with hs
  have hσ := rz_range s
  have hσ' : -rz s = -1 ∨ -rz s = 0 ∨ -rz s = 1 := by omega
  have hall' : ∀ x, x = i1 ∨ x = i0 := fun x => (hall x).symm
  have hj0 : toZ (c i1).pos = ap (toZ (c i0).pos) (rz s) W.v := by
    rw [hp1, hp0, P1_eq]
  have hj1 : toZ (c i0).pos = ap (toZ (c i1).pos) (-rz s) W.v := by
    rw [hj0, ap_ap]; simp [ap_zero]
  have hv0 : viewG m n c i0 = view0 s := by
    rw [pair_view c i0 i1 h01 hall h0 _ hσ W.v hj0, hc0, hc1]; rfl
  have hv1 : viewG m n c i1 = view1 s := by
    rw [pair_view c i1 i0 (Ne.symm h01) hall' h1 _ hσ' W.v hj1, hc0, hc1]
    simp only [view1, neg_eq_zero]
  have hF0 : F alg i0 ρ K W i0 = frameOf (rz s) W.v (act0 alg.rule s).2 (w0 alg ρ K W) := by
    simp [F, hs]
  have hF1 : F alg i0 ρ K W i1 = frameOf (-rz s) W.v (act1 alg.rule s).2 (w1 alg ρ K W) := by
    simp [F, hs, Ne.symm h01]
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · rcases hall i with rfl | rfl
    · rw [hF0]
      exact pair_frame c i i1 h01 hall h0 _ hσ W.v _ (w0_perp alg ρ K W) hj0 _
    · rw [hF1]
      exact pair_frame c i i0 (Ne.symm h01) hall' h1 _ hσ' W.v _ (w1_perp alg ρ K W) hj1 _
  · rw [stepG_pos, hv0, hF0, ← hp0]
    exact pair_move c i0 i1 h01 hall h0 _ hσ W.v _ (w0_perp alg ρ K W) _
  · rw [stepG_pos, hv1, hF1, ← hp1]
    exact pair_move c i1 i0 (Ne.symm h01) hall' h1 _ hσ' W.v _ (w1_perp alg ρ K W) _
  · rw [stepG_col, hv0]; rfl
  · rw [stepG_col, hv1]; rfl

end Grid


/-! ### Inversion of the events -/

section Inv
variable {k : ℕ} (rule : GView k → Fin k × Move) (s : St k)

lemma ev_det {s' : St k} {d : ℤ} (he : ev rule s = .det s' d) :
    ∃ d1, mv0 rule s = some d ∧ mv1 rule s = some d1 ∧ -1 ≤ rz s + d1 - d ∧
      rz s + d1 - d ≤ 1 ∧ s' = ((act0 rule s).1, (act1 rule s).1, mkR (rz s + d1 - d)) := by
  unfold ev at he
  cases h0 : mv0 rule s with
  | none =>
    cases h1 : mv1 rule s <;> simp only [h0, h1] at he <;> (try split_ifs at he) <;> (try simp at he)
  | some d0 =>
    cases h1 : mv1 rule s with
    | none => simp only [h0, h1] at he; split_ifs at he <;> simp at he
    | some d1 =>
      simp only [h0, h1] at he
      split_ifs at he with hc
      · injection he with he1 he2
        subst he1 he2
        exact ⟨d1, rfl, rfl, hc.1, hc.2, rfl⟩

lemma ev_turnT {s' : St k} (he : ev rule s = .turn true s') :
    mv0 rule s = none ∧ ∃ d1, mv1 rule s = some d1 ∧ rz s + d1 = 0 ∧
      s' = ((act0 rule s).1, (act1 rule s).1, 0) := by
  unfold ev at he
  cases h0 : mv0 rule s <;> cases h1 : mv1 rule s <;> simp only [h0, h1] at he <;>
    (try split_ifs at he with hc) <;> simp_all

lemma ev_turnF {s' : St k} (he : ev rule s = .turn false s') :
    mv0 rule s = some (rz s) ∧ mv1 rule s = none ∧
      s' = ((act0 rule s).1, (act1 rule s).1, 2) := by
  unfold ev at he
  cases h0 : mv0 rule s <;> cases h1 : mv1 rule s <;> simp only [h0, h1] at he <;>
    (try split_ifs at he with hc) <;> simp_all

lemma ev_iso (he : ev rule s = .iso) :
    (∃ d0 d1, mv0 rule s = some d0 ∧ mv1 rule s = some d1 ∧
      ¬(-1 ≤ rz s + d1 - d0 ∧ rz s + d1 - d0 ≤ 1)) ∨
    (mv0 rule s = none ∧ ∃ d1, mv1 rule s = some d1 ∧ rz s + d1 ≠ 0) ∨
    (∃ d0, mv0 rule s = some d0 ∧ d0 ≠ rz s ∧ mv1 rule s = none) ∨
    (mv0 rule s = none ∧ mv1 rule s = none) := by
  unfold ev at he
  cases h0 : mv0 rule s <;> cases h1 : mv1 rule s <;> simp only [h0, h1] at he <;>
    (try split_ifs at he with hc) <;> simp_all

lemma mv_range (h : mv0 rule s = some d ∨ mv1 rule s = some d) : d = 0 ∨ d = rz s ∨ d = -rz s := by
  rcases h with h | h
  · exact lm_range _ _ _ h
  · have := lm_range _ _ _ h; omega

end Inv

lemma cur_det {k : ℕ} (rule : GView k → Fin k × Move) (W : Wit k) {s' : St k} {d : ℤ}
    (he : ev rule (cur rule W) = .det s' d) :
    cur rule ⟨W.b, W.v, W.s0, W.x0, W.τ + 1⟩ = s' ∧
      curx rule ⟨W.b, W.v, W.s0, W.x0, W.τ + 1⟩ = curx rule W + d := by
  constructor
  · show relIter rule (W.τ + 1) W.s0 = s'
    rw [relIter_succ]; unfold relStep; rw [show relIter rule W.τ W.s0 = cur rule W from rfl, he]
  · show W.x0 + dsum rule W.s0 (W.τ + 1) = W.x0 + dsum rule W.s0 W.τ + d
    simp only [dsum]
    have : disp rule (relIter rule W.τ W.s0) = d := by
      unfold disp; rw [show relIter rule W.τ W.s0 = cur rule W from rfl, he]
    rw [this]; ring

lemma P0_mk {k : ℕ} (rule : GView k → Fin k × Move) (b : ℤ × ℤ) (v : Dir) (s : St k) (x : ℤ) :
    P0 rule ⟨b, v, s, x, 0⟩ = ap b x v := by simp [P0, curx, dsum]

lemma P1_mk {k : ℕ} (rule : GView k → Fin k × Move) (b : ℤ × ℤ) (v : Dir) (s : St k) (x : ℤ) :
    P1 rule ⟨b, v, s, x, 0⟩ = ap b (x + rz s) v := by simp [P1, curx, cur, dsum, relIter]

section Grid2
variable (alg : GridAlgo) (i0 i1 : Fin alg.robots) (ρ : ℤ × ℤ) (K : ℤ)
  (h01 : i0 ≠ i1) (hall : ∀ x, x = i0 ∨ x = i1)
include h01 hall

/-- **One round of the adversary, while the pair continues.** -/
lemma sim_some {m n : ℕ} (c : GConfig alg.colours alg.robots) (W : Wit alg.colours)
    (hM : Match alg i0 i1 c W) (h0 : OffB m n (c i0).pos) (h1 : OffB m n (c i1).pos)
    (W' : Wit alg.colours) (hs : stepW alg.rule ρ K W = some W') :
    Match alg i0 i1 (stepG alg m n (F alg i0 ρ K W) c) W' := by
  obtain ⟨-, hn0, hn1, hc0, hc1⟩ := sim_setup alg i0 i1 ρ K h01 hall c W hM h0 h1
  rw [P1_eq] at hn1
  unfold stepW at hs
  cases he : ev alg.rule (cur alg.rule W) with
  | det s' d =>
    rw [he] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    obtain ⟨d1, hm0, hm1, hr1, hr2, rfl⟩ := ev_det alg.rule _ he
    obtain ⟨hcur, hcurx⟩ := cur_det alg.rule W he
    rw [hm0] at hn0; rw [hm1] at hn1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hn0]; unfold P0; rw [hcurx]; dsimp only; rw [ap_ap]
    · rw [hc0, hcur]
    · rw [hn1]; unfold P1 P0; rw [hcurx, hcur]; dsimp only
      rw [rz_mkR _ _ _ hr1 hr2, ap_ap, ap_ap]; congr 1; ring
    · rw [hc1, hcur]
  | turn b s' =>
    rw [he] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    cases b with
    | true =>
      obtain ⟨hm0, d1, hm1, hd1, rfl⟩ := ev_turnT alg.rule _ he
      rw [hm0] at hn0; rw [hm1] at hn1
      simp only at hn0 hn1
      have hw0 : w0 alg ρ K W = newAx alg.rule ρ K W := by unfold w0; rw [he]
      have hpiv : pivotPt alg.rule W = P0 alg.rule W := by
        unfold pivotPt pivotOf P0; rw [he]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hn0, hw0, P0_mk, hpiv]; simp
      · rw [hc0]; rfl
      · rw [hn1, P1_mk, hpiv, ap_ap, hd1, ap_zero]; simp [rz, ap_zero]
      · rw [hc1]; rfl
    | false =>
      obtain ⟨hm0, hm1, rfl⟩ := ev_turnF alg.rule _ he
      rw [hm0] at hn0; rw [hm1] at hn1
      simp only at hn0 hn1
      have hw1 : w1 alg ρ K W = newAx alg.rule ρ K W := by unfold w1; rw [he]
      have hpiv : pivotPt alg.rule W = ap (P0 alg.rule W) (rz (cur alg.rule W)) W.v := by
        unfold pivotPt pivotOf P0; rw [he, ap_ap]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hn0, P0_mk, ← hpiv]; simp [ap_zero]
      · rw [hc0]; rfl
      · rw [hn1, hw1, P1_mk, ← hpiv]; simp [rz]
      · rw [hc1]; rfl
  | iso => rw [he] at hs; simp at hs

/-- **A separation**: the robots end at distance at least 2. -/
lemma sim_none {m n : ℕ} (c : GConfig alg.colours alg.robots) (W : Wit alg.colours)
    (hM : Match alg i0 i1 c W) (h0 : OffB m n (c i0).pos) (h1 : OffB m n (c i1).pos)
    (hs : stepW alg.rule ρ K W = none) :
    2 ≤ GridTwoRobotsGlobal.dist (stepG alg m n (F alg i0 ρ K W) c i0).pos (stepG alg m n (F alg i0 ρ K W) c i1).pos := by
  obtain ⟨-, hn0, hn1, -, -⟩ := sim_setup alg i0 i1 ρ K h01 hall c W hM h0 h1
  rw [P1_eq] at hn1
  have he : ev alg.rule (cur alg.rule W) = .iso := by
    unfold stepW at hs
    cases he : ev alg.rule (cur alg.rule W) <;> rw [he] at hs <;> simp_all
  have hw0 : w0 alg ρ K W = perp W.v := by unfold w0; rw [he]
  have hw1 : w1 alg ρ K W = dneg (perp W.v) := by unfold w1; rw [he]
  rw [hw0] at hn0; rw [hw1] at hn1
  have hσ := rz_range (cur alg.rule W)
  generalize (stepG alg m n (F alg i0 ρ K W) c i0).pos = A at hn0 ⊢
  generalize (stepG alg m n (F alg i0 ρ K W) c i1).pos = B at hn1 ⊢
  generalize P0 alg.rule W = P at hn0 hn1
  obtain ⟨a1, a2⟩ := A
  obtain ⟨b1, b2⟩ := B
  simp only [GridTwoRobotsGlobal.dist]
  rcases ev_iso alg.rule _ he with ⟨d0, d1, hm0, hm1, hc⟩ | ⟨hm0, d1, hm1, hc⟩ |
      ⟨d0, hm0, hc, hm1⟩ | ⟨hm0, hm1⟩
  · have r0 := mv_range alg.rule _ (Or.inl hm0)
    have r1 := mv_range alg.rule _ (Or.inr hm1)
    rw [hm0] at hn0; rw [hm1] at hn1; simp only at hn0 hn1
    generalize W.v = v at hn0 hn1
    fin_cases v <;> simp [ap, vec, perp, dneg, toZ, Prod.ext_iff] at hn0 hn1 <;> omega
  · have r1 := mv_range alg.rule _ (Or.inr hm1)
    rw [hm0] at hn0; rw [hm1] at hn1; simp only at hn0 hn1
    generalize W.v = v at hn0 hn1
    fin_cases v <;> simp [ap, vec, perp, dneg, toZ, Prod.ext_iff] at hn0 hn1 <;> omega
  · have r0 := mv_range alg.rule _ (Or.inl hm0)
    rw [hm0] at hn0; rw [hm1] at hn1; simp only at hn0 hn1
    generalize W.v = v at hn0 hn1
    fin_cases v <;> simp [ap, vec, perp, dneg, toZ, Prod.ext_iff] at hn0 hn1 <;> omega
  · rw [hm0] at hn0; rw [hm1] at hn1; simp only at hn0 hn1
    generalize W.v = v at hn0 hn1
    fin_cases v <;> simp [ap, vec, perp, dneg, toZ, Prod.ext_iff] at hn0 hn1 <;> omega

end Grid2


/-! ## The scheduler of the adversary -/

/-- A node at distance at least `d` from every wall. -/
def Far (m n d : ℕ) (p : ℕ × ℕ) : Prop := d ≤ p.1 ∧ p.1 + d < m ∧ d ≤ p.2 ∧ p.2 + d < n

lemma off_of_far {m n d : ℕ} {p : ℕ × ℕ} (h : Far m n d p) (hd : 1 ≤ d) : OffB m n p := by
  unfold Far at h; unfold OffB; omega

lemma dist_newPos (m n : ℕ) (p : ℕ × ℕ) (mv : Move) (g : Dir → Dir) :
    GridTwoRobotsGlobal.dist p (newPos m n p mv g) ≤ 1 := by
  cases mv with
  | stay => simp [newPos, dist_self]
  | step d =>
    simp only [newPos]
    cases h : nbrPos m n p (g d) with
    | none => simp [dist_self]
    | some q => simp only; rw [dist_nbr p q _ h]

lemma dist_stepG (alg : GridAlgo) (m n : ℕ) (σ : Fin alg.robots → Dir → Dir)
    (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) :
    GridTwoRobotsGlobal.dist (c i).pos (stepG alg m n σ c i).pos ≤ 1 := by
  rw [stepG_pos]; exact dist_newPos _ _ _ _ _

section Run
variable (alg : GridAlgo) (i0 i1 : Fin alg.robots) (m n : ℕ)
  (σ0 : ℕ → Fin alg.robots → Dir → Dir) (t0 : ℕ) (ρ : ℤ × ℤ) (K : ℤ) (W0 : Wit alg.colours)

open Classical in
/-- The frames: `σ0` before `t0`, then the adversary's frames while the witness describes the
configuration, and the canonical frames otherwise. -/
noncomputable def schedF (t : ℕ) (c : GConfig alg.colours alg.robots) :
    Fin alg.robots → Dir → Dir :=
  if t < t0 then σ0 t else
    match Wseq alg.rule ρ K W0 (t - t0) with
    | some W => if Match alg i0 i1 c W ∧ OffB m n (c i0).pos ∧ OffB m n (c i1).pos then
        F alg i0 ρ K W else fun i => canonFrameG (nbhdG m n c (c i).pos)
    | none => fun i => canonFrameG (nbhdG m n c (c i).pos)

noncomputable def crun : ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => stepG alg m n (schedF alg i0 i1 m n σ0 t0 ρ K W0 t (crun t)) (crun t)

noncomputable def csched (t : ℕ) : Fin alg.robots → Dir → Dir :=
  schedF alg i0 i1 m n σ0 t0 ρ K W0 t (crun alg i0 i1 m n σ0 t0 ρ K W0 t)

lemma runG_csched : ∀ t, runG alg m n (csched alg i0 i1 m n σ0 t0 ρ K W0) t =
    crun alg i0 i1 m n σ0 t0 ρ K W0 t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepG alg m n (csched alg i0 i1 m n σ0 t0 ρ K W0 t)
      (runG alg m n (csched alg i0 i1 m n σ0 t0 ρ K W0) t) = _
    rw [ih]; rfl

lemma crun_prefix : ∀ t, t ≤ t0 → crun alg i0 i1 m n σ0 t0 ρ K W0 t = runG alg m n σ0 t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    show stepG alg m n (schedF alg i0 i1 m n σ0 t0 ρ K W0 t _) _ = stepG alg m n (σ0 t) _
    rw [ih (by omega)]
    simp only [schedF, show t < t0 by omega, ite_true]

lemma crun_succ_F (u : ℕ) (W : Wit alg.colours) (hW : Wseq alg.rule ρ K W0 u = some W)
    (hM : Match alg i0 i1 (crun alg i0 i1 m n σ0 t0 ρ K W0 (t0 + u)) W)
    (h0 : OffB m n (crun alg i0 i1 m n σ0 t0 ρ K W0 (t0 + u) i0).pos)
    (h1 : OffB m n (crun alg i0 i1 m n σ0 t0 ρ K W0 (t0 + u) i1).pos) :
    crun alg i0 i1 m n σ0 t0 ρ K W0 (t0 + u + 1) =
      stepG alg m n (F alg i0 ρ K W) (crun alg i0 i1 m n σ0 t0 ρ K W0 (t0 + u)) := by
  show stepG alg m n (schedF alg i0 i1 m n σ0 t0 ρ K W0 (t0 + u) _) _ = _
  congr 1
  simp only [schedF, show ¬ (t0 + u < t0) by omega, ite_false, show t0 + u - t0 = u by omega, hW]
  rw [if_pos (show _ ∧ _ ∧ _ from ⟨hM, h0, h1⟩)]

variable (h01 : i0 ≠ i1) (hall : ∀ x, x = i0 ∨ x = i1)
include h01 hall

/-- **The scheduler is admissible.** -/
lemma csched_adm (hσ0 : ∀ t < t0, ∀ i, σ0 t i ∈ syms ∧ ∀ j,
      nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos (σ0 t i j) =
        canonG (nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos) j) :
    AdmissibleG alg m n (csched alg i0 i1 m n σ0 t0 ρ K W0) := by
  intro t i
  rw [runG_csched]
  by_cases ht : t < t0
  · simp only [csched, schedF, ht, ite_true]
    rw [crun_prefix alg i0 i1 m n σ0 t0 ρ K W0 t (by omega)]
    exact hσ0 t ht i
  · simp only [csched, schedF, ht, ite_false]
    cases hw : Wseq alg.rule ρ K W0 (t - t0) with
    | none => exact canonFrameG_spec _
    | some W =>
      simp only
      split_ifs with hc
      · exact (sim_setup alg i0 i1 ρ K h01 hall _ _ hc.1 hc.2.1 hc.2.2).1 i
      · exact canonFrameG_spec _

/-- **The witnesses describe the run** as long as the robots stay far from the walls. -/
lemma crun_match (hM0 : Match alg i0 i1 (crun alg i0 i1 m n σ0 t0 ρ K W0 t0) W0) :
    ∀ u W, Wseq alg.rule ρ K W0 u = some W →
      (∀ u' < u, Far m n 3 (crun alg i0 i1 m n σ0 t0 ρ K W0 (t0 + u') i0).pos ∧
        Far m n 3 (crun alg i0 i1 m n σ0 t0 ρ K W0 (t0 + u') i1).pos) →
      Match alg i0 i1 (crun alg i0 i1 m n σ0 t0 ρ K W0 (t0 + u)) W := by
  intro u
  induction u with
  | zero => intro W hW _; simp only [Wseq, Option.some.injEq] at hW; subst hW; simpa using hM0
  | succ u ih =>
    intro W' hW' hfar
    simp only [Wseq] at hW'
    obtain ⟨W, hW, hs⟩ := Option.bind_eq_some_iff.mp hW'
    have hM := ih W hW (fun u' hu' => hfar u' (by omega))
    obtain ⟨f0, f1⟩ := hfar u (by omega)
    have h0 := off_of_far f0 (by norm_num)
    have h1 := off_of_far f1 (by norm_num)
    rw [← Nat.add_assoc, crun_succ_F alg i0 i1 m n σ0 t0 ρ K W0 u W hW hM h0 h1]
    exact sim_some alg i0 i1 ρ K h01 hall _ W hM h0 h1 W' hs

end Run


/-! ## Geometry for the global argument -/

def cz (j : Bool) (q : ℤ × ℤ) : ℤ := if j then q.2 else q.1

/-- The coordinate that a line along `v` keeps fixed. -/
def jOf (v : Dir) : Bool := decide (v.val % 2 = 0)

def bandOK (ρ : ℤ × ℤ) (B : ℤ) (j : Bool) (q : ℤ × ℤ) : Prop :=
  -B ≤ cz j q - cz j ρ ∧ cz j q - cz j ρ ≤ B

lemma band_of_box {ρ q : ℤ × ℤ} {B : ℤ} (h : boxOK ρ B q) (j : Bool) : bandOK ρ B j q := by
  unfold boxOK at h; unfold bandOK cz; cases j <;> simp <;> omega

lemma band_of_line {ρ b : ℤ × ℤ} {K : ℤ} (h : boxOK ρ K b) (x : ℤ) (v : Dir) :
    bandOK ρ K (jOf v) (ap b x v) := by
  unfold boxOK at h; unfold bandOK cz jOf
  fin_cases v <;> simp [ap, vec] <;> omega

lemma box_step {ρ : ℤ × ℤ} {K : ℤ} {p q : ℕ × ℕ} (h : boxOK ρ K (toZ p))
    (hd : GridTwoRobotsGlobal.dist p q ≤ 1) : boxOK ρ (K + 1) (toZ q) := by
  unfold boxOK toZ at *; unfold GridTwoRobotsGlobal.dist at hd; simp only at *; omega

lemma far_step {m n : ℕ} {p q : ℕ × ℕ} (h : Far m n 3 p)
    (hd : GridTwoRobotsGlobal.dist p q ≤ 1) : Far m n 2 q := by
  unfold Far at *; unfold GridTwoRobotsGlobal.dist at hd; omega

lemma noExc {m n : ℕ} {p q : ℕ × ℕ} (hp : Far m n 2 p) (hq : Far m n 2 q) :
    ¬ InnerCornerException m n p q := by
  unfold InnerCornerException Blocked; unfold Far at hp hq; omega

lemma dist_of_ap {p q : ℕ × ℕ} {σ : ℤ} (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1) {v : Dir}
    (h : toZ q = ap (toZ p) σ v) : GridTwoRobotsGlobal.dist p q ≤ 1 := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  unfold GridTwoRobotsGlobal.dist
  simp only [toZ, ap, Prod.mk.injEq] at h
  fin_cases v <;> simp [vec] at h <;> omega

lemma adj_of_dist {p q : ℕ × ℕ} (h : GridTwoRobotsGlobal.dist p q ≤ 1) :
    toZ q = ap (toZ p) 0 0 ∨ ∃ δ, toZ q = ap (toZ p) 1 δ := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  unfold GridTwoRobotsGlobal.dist at h
  simp only at h
  by_cases h1 : a = c ∧ b = d
  · left; simp [toZ, ap, vec]; omega
  · right
    by_cases h2 : c = a + 1
    · exact ⟨2, by simp [toZ, ap, vec]; omega⟩
    by_cases h3 : c + 1 = a
    · exact ⟨0, by simp [toZ, ap, vec]; omega⟩
    by_cases h4 : d = b + 1
    · exact ⟨1, by simp [toZ, ap, vec]; omega⟩
    · exact ⟨3, by simp [toZ, ap, vec]; omega⟩

lemma x_bound (b : ℤ × ℤ) (v : Dir) (m n : ℕ) : ∃ M : ℤ, ∀ (x : ℤ) (p : ℕ × ℕ),
    p.1 < m → p.2 < n → toZ p = ap b x v → -M ≤ x ∧ x ≤ M := by
  refine ⟨m + n + |b.1| + |b.2|, fun x p h1 h2 h => ?_⟩
  have e1 := le_abs_self b.1; have e2 := neg_abs_le b.1
  have e3 := le_abs_self b.2; have e4 := neg_abs_le b.2
  obtain ⟨p1, p2⟩ := p
  simp only [toZ, ap, Prod.mk.injEq] at h
  simp only at h1 h2
  fin_cases v <;> simp [vec] at h <;> omega

/-! ## The global argument -/

section Global
variable (alg : GridAlgo) (i0 i1 : Fin alg.robots) (h01 : i0 ≠ i1) (hall : ∀ x, x = i0 ∨ x = i1)
  (m n : ℕ) (σ0 : ℕ → Fin alg.robots → Dir → Dir) (t0 : ℕ)
include h01 hall

lemma all_robots (P : Fin alg.robots → Prop) (h0 : P i0) (h1 : P i1) : ∀ i, P i := by
  intro i; rcases hall i with rfl | rfl <;> assumption

/-- **Lemma 4 for a pair** (a tower or two adjacent robots) far from the walls. -/
theorem centre_pair (h2 : alg.robots = 2)
    (hσ0 : ∀ t < t0, ∀ i, σ0 t i ∈ syms ∧ ∀ j,
      nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos (σ0 t i j) =
        canonG (nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos) j)
    (hfar : ∀ i, Far m n 3 (runG alg m n σ0 t0 i).pos)
    (v : Dir) (s0 : St alg.colours)
    (hM0 : Match alg i0 i1 (runG alg m n σ0 t0)
      ⟨toZ (runG alg m n σ0 t0 i0).pos, v, s0, 0, 0⟩) :
    let N : ℤ := Fintype.card (St alg.colours)
    ∃ σ, AdmissibleG alg m n σ ∧ (∀ t, t ≤ t0 → runG alg m n σ t = runG alg m n σ0 t) ∧
      ((∀ t, t0 ≤ t → ∀ i, boxOK (toZ (runG alg m n σ0 t0 i0).pos) (2 * N + 4)
          (toZ (runG alg m n σ t i).pos)) ∨
        (∃ (j : Bool) (t2 : ℕ), t0 ≤ t2 ∧
          (∀ t, t0 ≤ t → t ≤ t2 → ∀ i, bandOK (toZ (runG alg m n σ0 t0 i0).pos) (2 * N + 4) j
            (toZ (runG alg m n σ t i).pos)) ∧
          (∀ t, t0 ≤ t → t < t2 → ∀ i, Far m n 3 (runG alg m n σ t i).pos) ∧
          (∃ i, ¬ Far m n 3 (runG alg m n σ t2 i).pos) ∧
          (∀ i j, GridTwoRobotsGlobal.dist (runG alg m n σ t2 i).pos
            (runG alg m n σ t2 j).pos ≤ 1))) := by
  intro N
  set ρ := toZ (runG alg m n σ0 t0 i0).pos with hρ
  set K : ℤ := N + 1 with hK
  set W0 : Wit alg.colours := ⟨ρ, v, s0, 0, 0⟩ with hW0
  set cr := crun alg i0 i1 m n σ0 t0 ρ K W0 with hcr
  set Wq := Wseq alg.rule ρ K W0 with hWq
  have hKc : (Fintype.card (St alg.colours) : ℤ) + 1 ≤ K := le_refl _
  have hN0 : 0 ≤ N := by positivity
  have hInv : ∀ u W, Wq u = some W → Inv alg.rule ρ K W :=
    Wseq_inv alg.rule ρ K hKc W0 (inv_init alg.rule ρ K hKc v s0)
  have hcr0 : cr t0 = runG alg m n σ0 t0 := crun_prefix alg i0 i1 m n σ0 t0 ρ K W0 t0 le_rfl
  have hM : ∀ u W, Wq u = some W →
      (∀ u' < u, Far m n 3 (cr (t0 + u') i0).pos ∧ Far m n 3 (cr (t0 + u') i1).pos) →
      Match alg i0 i1 (cr (t0 + u)) W :=
    crun_match alg i0 i1 m n σ0 t0 ρ K W0 h01 hall
      (by rw [show crun alg i0 i1 m n σ0 t0 ρ K W0 t0 = runG alg m n σ0 t0 from hcr0]; exact hM0)
  -- positions in a stretch that ends
  have hbox : ∀ u W, Wq u = some W → Match alg i0 i1 (cr (t0 + u)) W → HasEv alg.rule W.s0 →
      ∀ i, boxOK ρ (2 * N + 2) (toZ (cr (t0 + u) i).pos) := by
    intro u W hW hMW hev
    obtain ⟨-, -, hb, -⟩ := hInv u W hW
    have hx := curx_bound alg.rule ρ K W (hInv u W hW) hev
    have hr := rz_range (cur alg.rule W)
    obtain ⟨hp0, -, hp1, -⟩ := hMW
    apply all_robots alg i0 i1 h01 hall
    · rw [hp0]; unfold P0
      have := boxOK_ap hb (L := N) (x := curx alg.rule W) ⟨by omega, by omega⟩ W.v
      exact boxOK_mono this (by omega)
    · rw [hp1]; unfold P1
      have := boxOK_ap hb (L := N + 1) (x := curx alg.rule W + rz (cur alg.rule W))
        ⟨by omega, by omega⟩ W.v
      exact boxOK_mono this (by omega)
  have hadm := csched_adm alg i0 i1 m n σ0 t0 ρ K W0 h01 hall hσ0
  have hrun := runG_csched alg i0 i1 m n σ0 t0 ρ K W0
  have hpre : ∀ t, t ≤ t0 → runG alg m n (csched alg i0 i1 m n σ0 t0 ρ K W0) t =
      runG alg m n σ0 t := fun t ht => by rw [hrun]; exact crun_prefix alg i0 i1 m n σ0 t0 ρ K W0 t ht
  -- the case split
  let Good : ℕ → Prop := fun u => (∃ W, Wq u = some W) ∧ Far m n 3 (cr (t0 + u) i0).pos ∧
    Far m n 3 (cr (t0 + u) i1).pos
  have hG0 : Good 0 := ⟨⟨W0, rfl⟩, by simpa [hcr0] using hfar i0, by simpa [hcr0] using hfar i1⟩
  by_cases hall' : ∀ u, Good u
  · -- Case I: the pair stays far from the walls for ever: a box
    refine ⟨_, hadm, hpre, Or.inl fun t ht i => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = t0 + u := ⟨t - t0, by omega⟩
    rw [hrun]
    obtain ⟨⟨W, hW⟩, -, -⟩ := hall' u
    have hMW := hM u W hW (fun u' _ => ⟨(hall' u').2.1, (hall' u').2.2⟩)
    by_cases hev : HasEv alg.rule W.s0
    · exact boxOK_mono (hbox u W hW hMW hev i) (by omega)
    · -- no event: the stretch is infinite, so it cannot drift
      have hW' := Wseq_noev alg.rule ρ K W0 u W hW hev
      obtain ⟨M, hMb⟩ := x_bound W.b W.v m n
      have hdb : ∀ d, -M ≤ W.x0 + dsum alg.rule W.s0 (W.τ + d) ∧
          W.x0 + dsum alg.rule W.s0 (W.τ + d) ≤ M := by
        intro d
        have hMd := hM (u + d) _ (hW' d) (fun u' _ => ⟨(hall' u').2.1, (hall' u').2.2⟩)
        obtain ⟨f0, -⟩ := hall' (u + d)
        have f0 := (hall' (u + d)).2.1
        unfold Far at f0
        exact hMb _ _ (by omega) (by omega) hMd.1
      obtain ⟨hx, -, hb, -⟩ := hInv u W hW
      have hdb0 := hdb 0
      have hbd : ∀ k', dsum alg.rule W.s0 k' ≤ M + 1 + W.τ ∧ -(M + 1 + W.τ) ≤ dsum alg.rule W.s0 k' := by
        intro k'
        by_cases hk : k' < W.τ
        · have := dsum_bound alg.rule W.s0 k'; constructor <;> push_cast at * <;> omega
        · obtain ⟨d, rfl⟩ : ∃ d, k' = W.τ + d := ⟨k' - W.τ, by omega⟩
          have := hdb d; constructor <;> omega
      have hfin := dsum_bounded alg.rule W.s0 _ hbd W.τ
      have hr := rz_range (cur alg.rule W)
      obtain ⟨hp0, -, hp1, -⟩ := hMW
      revert i
      apply all_robots alg i0 i1 h01 hall
      · rw [hp0]; unfold P0 curx
        exact boxOK_mono (boxOK_ap hb (L := N + 1) ⟨by omega, by omega⟩ W.v) (by omega)
      · rw [hp1]; unfold P1 curx
        exact boxOK_mono (boxOK_ap hb (L := N + 2) ⟨by omega, by omega⟩ W.v) (by omega)
  · -- Case II: a first round `u*` where the pair separates or comes near a wall
    push Not at hall'
    have hex : ∃ u, ¬ Good u := hall'
    classical
    set us := Nat.find hex with hus
    have hgood : ∀ u < us, Good u := fun u hu => by
      have := Nat.find_min hex hu; simpa using this
    have hbad : ¬ Good us := Nat.find_spec hex
    have hus0 : us ≠ 0 := fun h => hbad (h ▸ hG0)
    have hfarlt : ∀ u ≤ us, ∀ u' < u, Far m n 3 (cr (t0 + u') i0).pos ∧
        Far m n 3 (cr (t0 + u') i1).pos := fun u hu u' hu' =>
      ⟨(hgood u' (by omega)).2.1, (hgood u' (by omega)).2.2⟩
    -- every stretch before `us` that ends at `us` or later
    cases hWs : Wq us with
    | none =>
      -- Case IIa: a separation; freeze (Lemma 2)
      obtain ⟨u1, hu1⟩ : ∃ u1, us = u1 + 1 := ⟨us - 1, by omega⟩
      obtain ⟨⟨W1, hW1⟩, f0, f1⟩ := hgood u1 (by omega)
      have hs1 : stepW alg.rule ρ K W1 = none := by
        have h' : Wq (u1 + 1) = (Wq u1).bind (stepW alg.rule ρ K) := rfl
        rw [← hu1, hWs, hW1] at h'
        simpa using h'.symm
      have hM1 := hM u1 W1 hW1 (hfarlt u1 (by omega))
      have o0 := off_of_far f0 (by norm_num)
      have o1 := off_of_far f1 (by norm_num)
      have hstep : cr (t0 + u1 + 1) = stepG alg m n (F alg i0 ρ K W1) (cr (t0 + u1)) :=
        crun_succ_F alg i0 i1 m n σ0 t0 ρ K W0 u1 W1 hW1 hM1 o0 o1
      have hsep : 2 ≤ GridTwoRobotsGlobal.dist (cr (t0 + u1 + 1) i0).pos
          (cr (t0 + u1 + 1) i1).pos := by
        rw [hstep]; exact sim_none alg i0 i1 ρ K h01 hall _ W1 hM1 o0 o1 hs1
      have hd0 : GridTwoRobotsGlobal.dist (cr (t0 + u1) i0).pos (cr (t0 + u1 + 1) i0).pos ≤ 1 := by
        rw [hstep]; exact dist_stepG _ _ _ _ _ _
      have hd1 : GridTwoRobotsGlobal.dist (cr (t0 + u1) i1).pos (cr (t0 + u1 + 1) i1).pos ≤ 1 := by
        rw [hstep]; exact dist_stepG _ _ _ _ _ _
      have g0 := far_step f0 hd0
      have g1 := far_step f1 hd1
      have hm6 : 6 ≤ m := by have := hfar i0; unfold Far at this; omega
      have hn6 : 6 ≤ n := by have := hfar i0; unfold Far at this; omega
      have hrT : runG alg m n (csched alg i0 i1 m n σ0 t0 ρ K W0) (t0 + u1 + 1) =
          cr (t0 + u1 + 1) := hrun _
      rw [← hrT] at hsep g0 g1
      obtain ⟨σ', hσ', hpre', hfrz⟩ := pair_freeze alg h2 m n hm6 hn6 _ (t0 + u1 + 1)
        (fun t _ i => hadm t i) i0 i1 h01
        (off_of_far g0 (by norm_num)) (off_of_far g1 (by norm_num)) hsep (noExc g0 g1)
      -- every stretch before `us` has an event
      have hevs : ∀ u < us, ∀ W, Wq u = some W → HasEv alg.rule W.s0 := by
        intro u hu W hW
        by_contra hno
        have h' := Wseq_noev alg.rule ρ K W0 u W hW hno (us - u)
        rw [show u + (us - u) = us by omega] at h'
        have h'' : Wq us = some _ := h'
        rw [hWs] at h''; exact absurd h'' (by simp)
      have hboxu : ∀ u < us, ∀ i, boxOK ρ (2 * N + 2) (toZ (cr (t0 + u) i).pos) := by
        intro u hu
        obtain ⟨⟨W, hW⟩, -, -⟩ := hgood u hu
        exact hbox u W hW (hM u W hW (hfarlt u (by omega))) (hevs u hu W hW)
      have hTb : ∀ i, boxOK ρ (2 * N + 3) (toZ (cr (t0 + u1 + 1) i).pos) := by
        apply all_robots alg i0 i1 h01 hall
        · exact box_step (hboxu u1 (by omega) i0) hd0
        · exact box_step (hboxu u1 (by omega) i1) hd1
      refine ⟨σ', hσ', fun t ht => (hpre' t (by omega)).trans (hpre t ht), Or.inl fun t ht i => ?_⟩
      by_cases htT : t < t0 + u1 + 1
      · obtain ⟨u, rfl⟩ : ∃ u, t = t0 + u := ⟨t - t0, by omega⟩
        rw [hpre' _ (by omega)]
        have hr' : runG alg m n (csched alg i0 i1 m n σ0 t0 ρ K W0) (t0 + u) = cr (t0 + u) :=
          hrun _
        rw [hr']
        exact boxOK_mono (hboxu u (by omega) i) (by omega)
      · have hTi := hTb i
        rw [← hrT] at hTi
        have := box_step hTi (hfrz t (by omega) i)
        exact boxOK_mono this (by omega)
    | some Ws =>
      -- Case IIb: the pair comes near a wall; a band
      have hnotfar : ¬ (Far m n 3 (cr (t0 + us) i0).pos ∧ Far m n 3 (cr (t0 + us) i1).pos) :=
        fun h => hbad ⟨⟨Ws, hWs⟩, h.1, h.2⟩
      have hMs := hM us Ws hWs (hfarlt us le_rfl)
      have hrs : runG alg m n (csched alg i0 i1 m n σ0 t0 ρ K W0) (t0 + us) = cr (t0 + us) :=
        hrun _
      refine ⟨_, hadm, hpre, Or.inr ⟨jOf Ws.v, t0 + us, by omega, ?_, ?_, ?_, ?_⟩⟩
      · intro t ht htT i
        obtain ⟨u, rfl⟩ : ∃ u, t = t0 + u := ⟨t - t0, by omega⟩
        have hr' : runG alg m n (csched alg i0 i1 m n σ0 t0 ρ K W0) (t0 + u) = cr (t0 + u) :=
          hrun _
        rw [hr']
        obtain ⟨W, hW⟩ : ∃ W, Wq u = some W := by
          by_cases hu : u < us
          · exact (hgood u hu).1
          · exact ⟨Ws, by rw [show u = us by omega]; exact hWs⟩
        have hMW := hM u W hW (hfarlt u (by omega))
        by_cases hev : HasEv alg.rule W.s0
        · exact band_of_box (boxOK_mono (hbox u W hW hMW hev i) (by omega)) _
        · have h' := Wseq_noev alg.rule ρ K W0 u W hW hev (us - u)
          rw [show u + (us - u) = us by omega] at h'
          have h'' : Wq us = some _ := h'
          rw [hWs, Option.some.injEq] at h''
          subst h''
          dsimp only
          obtain ⟨-, -, hb, -⟩ := hInv u W hW
          obtain ⟨hp0, -, hp1, -⟩ := hMW
          revert i
          apply all_robots alg i0 i1 h01 hall
          · rw [hp0]; unfold P0
            have := band_of_line hb (curx alg.rule W) W.v
            unfold bandOK at this ⊢; constructor <;> omega
          · rw [hp1]; unfold P1
            have := band_of_line hb (curx alg.rule W + rz (cur alg.rule W)) W.v
            unfold bandOK at this ⊢; constructor <;> omega
      · intro t ht htT i
        obtain ⟨u, rfl⟩ : ∃ u, t = t0 + u := ⟨t - t0, by omega⟩
        have hr' : runG alg m n (csched alg i0 i1 m n σ0 t0 ρ K W0) (t0 + u) = cr (t0 + u) :=
          hrun _
        rw [hr']
        obtain ⟨-, f0, f1⟩ := hgood u (by omega)
        revert i; exact all_robots alg i0 i1 h01 hall _ f0 f1
      · rw [hrs]
        by_contra hno; push Not at hno
        exact hnotfar ⟨hno i0, hno i1⟩
      · rw [hrs]
        obtain ⟨hp0, -, hp1, -⟩ := hMs
        have h01d : GridTwoRobotsGlobal.dist (cr (t0 + us) i0).pos (cr (t0 + us) i1).pos ≤ 1 :=
          dist_of_ap (rz_range (cur alg.rule Ws)) (by rw [hp1, hp0, P1_eq])
        intro i j
        rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
        · rw [GridTwoRobotsGlobal.dist_self]; omega
        · exact h01d
        · rw [GridTwoRobotsGlobal.dist_comm]; exact h01d
        · rw [GridTwoRobotsGlobal.dist_self]; omega

end Global


lemma far_mono {m n d e : ℕ} {p : ℕ × ℕ} (h : Far m n d p) (hde : e ≤ d) : Far m n e p := by
  unfold Far at *; omega

lemma band_mono {ρ q : ℤ × ℤ} {K L : ℤ} {j : Bool} (h : bandOK ρ K j q) (hKL : K ≤ L) :
    bandOK ρ L j q := by
  unfold bandOK at *; omega

/-- **Lemma 4 of `proof/grid-two-robots.md` (the centre)**, in the general grid model.

For every algorithm of two robots there is a bound `B` (it depends only on the number of
colours) with the following property, on every grid.  Suppose an admissible prefix of the
scheduler brings the two robots, at time `t0`, to nodes at distance at least 3 from every wall
and at distance at most 7 from each other.  Then some admissible scheduler agrees with the
prefix up to `t0`, and with `ρ` the node of the first robot at `t0`:

* **(A)** both robots stay for ever in the box of radius `B` around `ρ`; or
* **(B)** there are a coordinate `j` and a time `t2 ≥ t0` such that, from `t0` to `t2`, the
  coordinate `j` of both robots stays within `B` of that of `ρ` (a band), both robots stay at
  distance at least 3 from every wall before `t2`, some robot is nearer to a wall at `t2`, and
  the robots are then at distance at most 1 from each other. -/
theorem centre (alg : GridAlgo) (h2 : alg.robots = 2) : ∃ B : ℤ, ∀ (m n : ℕ)
    (σ0 : ℕ → Fin alg.robots → Dir → Dir) (t0 : ℕ),
    (∀ t < t0, ∀ i, σ0 t i ∈ syms ∧ ∀ j,
      nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos (σ0 t i j) =
        canonG (nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos) j) →
    (∀ i, Far m n 3 (runG alg m n σ0 t0 i).pos) →
    (∀ i j, GridTwoRobotsGlobal.dist (runG alg m n σ0 t0 i).pos (runG alg m n σ0 t0 j).pos ≤ 7) →
    ∃ σ, AdmissibleG alg m n σ ∧ (∀ t, t ≤ t0 → runG alg m n σ t = runG alg m n σ0 t) ∧
      ∃ ρ : ℕ × ℕ,
        (∀ t, t0 ≤ t → ∀ i, boxOK (toZ ρ) B (toZ (runG alg m n σ t i).pos)) ∨
        (∃ (j : Bool) (t2 : ℕ), t0 ≤ t2 ∧
          (∀ t, t0 ≤ t → t ≤ t2 → ∀ i, bandOK (toZ ρ) B j (toZ (runG alg m n σ t i).pos)) ∧
          (∀ t, t0 ≤ t → t < t2 → ∀ i, Far m n 3 (runG alg m n σ t i).pos) ∧
          (∃ i, ¬ Far m n 3 (runG alg m n σ t2 i).pos) ∧
          (∀ i j, GridTwoRobotsGlobal.dist (runG alg m n σ t2 i).pos
            (runG alg m n σ t2 j).pos ≤ 1)) := by
  set N : ℤ := (Fintype.card (St alg.colours) : ℤ) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨2 * N + 8, ?_⟩
  intro m n σ0 t0 hσ0 hfar hd7
  let i0 : Fin alg.robots := ⟨0, by omega⟩
  let i1 : Fin alg.robots := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hall : ∀ x, x = i0 ∨ x = i1 := by
    intro x
    have := x.2
    rcases (show x.val = 0 ∨ x.val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  by_cases hs : 2 ≤ GridTwoRobotsGlobal.dist (runG alg m n σ0 t0 i0).pos (runG alg m n σ0 t0 i1).pos
  · -- two separated robots: Lemma 2
    have hm6 : 6 ≤ m := by have := hfar i0; unfold Far at this; omega
    have hn6 : 6 ≤ n := by have := hfar i0; unfold Far at this; omega
    obtain ⟨σ, hσ, hpre, hfrz⟩ := pair_freeze alg h2 m n hm6 hn6 σ0 t0 hσ0 i0 i1 h01
      (off_of_far (hfar i0) (by norm_num)) (off_of_far (hfar i1) (by norm_num)) hs
      (noExc (far_mono (hfar i0) (by norm_num)) (far_mono (hfar i1) (by norm_num)))
    refine ⟨σ, hσ, hpre, (runG alg m n σ0 t0 i0).pos, Or.inl fun t ht i => ?_⟩
    have e1 := hfrz t ht i
    have e2 := hd7 i0 i
    unfold boxOK toZ; unfold GridTwoRobotsGlobal.dist at e1 e2; simp only at *; omega
  · push Not at hs
    have hres : ∀ (v : Dir) (s0 : St alg.colours),
        Match alg i0 i1 (runG alg m n σ0 t0) ⟨toZ (runG alg m n σ0 t0 i0).pos, v, s0, 0, 0⟩ → ∃ σ, AdmissibleG alg m n σ ∧
          (∀ t, t ≤ t0 → runG alg m n σ t = runG alg m n σ0 t) ∧ ∃ ρ : ℕ × ℕ,
          (∀ t, t0 ≤ t → ∀ i, boxOK (toZ ρ) (2 * N + 8) (toZ (runG alg m n σ t i).pos)) ∨
          (∃ (j : Bool) (t2 : ℕ), t0 ≤ t2 ∧
            (∀ t, t0 ≤ t → t ≤ t2 → ∀ i, bandOK (toZ ρ) (2 * N + 8) j
              (toZ (runG alg m n σ t i).pos)) ∧
            (∀ t, t0 ≤ t → t < t2 → ∀ i, Far m n 3 (runG alg m n σ t i).pos) ∧
            (∃ i, ¬ Far m n 3 (runG alg m n σ t2 i).pos) ∧
            (∀ i j, GridTwoRobotsGlobal.dist (runG alg m n σ t2 i).pos
              (runG alg m n σ t2 j).pos ≤ 1)) := by
      intro v s0 hM0
      obtain ⟨σ, hσ, hpre, hcase⟩ :=
        centre_pair alg i0 i1 h01 hall m n σ0 t0 h2 hσ0 hfar v s0 hM0
      refine ⟨σ, hσ, hpre, (runG alg m n σ0 t0 i0).pos, ?_⟩
      rcases hcase with hA | ⟨j, t2, ht2, hb, hf, hn, hd⟩
      · exact Or.inl fun t ht i => boxOK_mono (hA t ht i) (by omega)
      · exact Or.inr ⟨j, t2, ht2, fun t h1 h2 i => band_mono (hb t h1 h2 i) (by omega), hf, hn, hd⟩
    rcases adj_of_dist (show GridTwoRobotsGlobal.dist (runG alg m n σ0 t0 i0).pos (runG alg m n σ0 t0 i1).pos ≤ 1 by omega) with
      h | ⟨δ, h⟩
    · -- a tower
      apply hres 0 ((runG alg m n σ0 t0 i0).col, (runG alg m n σ0 t0 i1).col, 1)
      refine ⟨?_, rfl, ?_, rfl⟩
      · rw [P0_mk, ap_zero]
      · rw [P1_mk, h]; simp [rz, ap_zero]
    · -- two adjacent robots
      apply hres δ ((runG alg m n σ0 t0 i0).col, (runG alg m n σ0 t0 i1).col, 2)
      refine ⟨?_, rfl, ?_, rfl⟩
      · rw [P0_mk, ap_zero]
      · rw [P1_mk, h]; simp [rz]

end MobilityMatters.Theorems.GridTwoRobotsCentre

#print axioms MobilityMatters.Theorems.GridTwoRobotsCentre.centre
