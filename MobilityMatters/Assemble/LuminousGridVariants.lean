module

public import MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# The assemblers of `grid-fsync-stop-chirality` and `grid-fsync-stop-phi2`

The survey's variants "Grids, FSYNC, terminating, chirality, `φ = 1`"
(`grid-fsync-stop-chirality`) and "Grids, FSYNC, terminating, no chirality, `φ = 2`"
(`grid-fsync-stop-phi2`), on the model of Nagahama, Ooshita and Inoue (IJNC 2022, §2.2), as
`Model`s.  Instances, algorithms, FSYNC rounds, goal and measures are as in
`Assemble/LuminousGrid.lean`.  The two models differ from it only in the view.

* **Chirality** (§2.2.2: "in case of a common chirality, r obtains four views V1,ν, V1,e, V1,s,
  V1,w"): the canonical view is the least copy of the neighbourhood under the **four
  rotations** (`canonR`).  An admissible scheduler gives every robot a rotation that realises
  it (`AdmissibleC`).  The algorithm is a `GridAlgo` (a rule on the views).
* **`φ = 2`** (§2.2.2, the view `V2,ν` and its rotations and mirror images): the view is the
  contents of the thirteen nodes at Manhattan distance at most two, `⊥` (a wall) for a node that
  does not exist (`nbhd2G`, on the offsets `offs` in the paper's order).  The canonical view is
  the least copy under the eight symmetries acting on the offsets (`hat`, `canon2`).  An
  admissible scheduler gives a symmetry that realises it (`Admissible2G`).  The algorithm is a
  `GridAlgo2` (a rule on the `φ = 2` views).

**The transfer.** The two-colour algorithm of `GridThreeRobotsTwoColoursEvery.lean` is read
on the new view (`twoRule`): take the canonical (eight-symmetry) view of the `φ = 1`
neighbourhood `P` as the robot sees it, apply the rule, and carry the move back through
`canonFrameG P`.  With chirality `P` is the rotation-canonical view; with `φ = 2` it is the
`φ = 1` part of the `φ = 2` view.

* `restrict`: the restriction is well defined, since the frame `ρ` that realises the
  canonical `φ = 2` view shows the `φ = 1` neighbourhood `N` as `perm ρ N`.
* `canon_perm`: the canonical view of `perm ρ N` is that of `N`.  This is proved by an order
  argument (`code`, `canon_min`), not by enumeration.
* `reduce`: the robot moves through the frame `ρ ∘ canonFrame (perm ρ N)`, a symmetry that
  realises the canonical view of `N`.

So every round is a round of the two-colour model under an admissible scheduler
(`stepC_conf`, `step2G_conf`, `inducedFrames`).  The runs are the runs `run4` (`runC_two`,
`run2G_two`), and every grid of the range is explored with termination (`twoAlgoC_solves`,
`twoAlgo2_solves`).  This discharges `result_grid_fsync_stop_chirality` and
`result_grid_fsync_stop_phi2` (at most 3 robots, at most 2 colours, with 3 and 2).
`canonSchedC_admissible` and `canonSched2_admissible` show that admissible schedulers exist.
-/

namespace MobilityMatters.Assemble.LuminousGridVariants

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours
open MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll (nbAt)
open MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery
open MobilityMatters.Assemble.LuminousGrid
  (GCell lexLt GCell.lt nbLtG permG betterG leastOfG canonG canonFrameG GView GBot GConfig
    countG contentG nbhdG GridAlgo GridWorld StartOnGrid)

/-! ## The canonical view does not depend on the frame

The canonical view of the base model is the least copy of the neighbourhood under the eight
symmetries, for the order `nbLt`.  We show that `nbLt` is the order of a numerical code, so
that the canonical view is the copy of least code, and the same for every symmetric copy of
the neighbourhood. -/

/-- The rank of a content in the order `cellLt`. -/
def rank : Cell → ℕ
  | .empty => 0
  | .k1 => 1
  | .k2 => 2
  | .k3 => 3
  | .w1 => 4
  | .wk => 5
  | .wk2 => 6
  | .w2 => 7
  | .w2k => 8
  | .w3 => 9
  | .wall => 10

lemma cell_lt_rank : ∀ x y : Cell, cellLt x y = decide (rank x < rank y) := by decide
lemma cell_bne_rank : ∀ x y : Cell, (x != y) = !(decide (rank x = rank y)) := by decide
lemma rank_lt : ∀ x : Cell, rank x < 11 := by decide
lemma rank_inj : ∀ x y : Cell, rank x = rank y → x = y := by decide

/-- The code of a neighbourhood. -/
def code (a : Dir → Cell) : ℕ :=
  ((rank (a 0) * 11 + rank (a 1)) * 11 + rank (a 2)) * 11 + rank (a 3)

lemma nbLt_code (a b : Dir → Cell) : nbLt a b = decide (code a < code b) := by
  unfold nbLt code
  simp only [cell_bne_rank, cell_lt_rank]
  have := rank_lt (a 0); have := rank_lt (a 1); have := rank_lt (a 2); have := rank_lt (a 3)
  have := rank_lt (b 0); have := rank_lt (b 1); have := rank_lt (b 2); have := rank_lt (b 3)
  generalize rank (a 0) = a0 at *; generalize rank (a 1) = a1 at *
  generalize rank (a 2) = a2 at *; generalize rank (a 3) = a3 at *
  generalize rank (b 0) = b0 at *; generalize rank (b 1) = b1 at *
  generalize rank (b 2) = b2 at *; generalize rank (b 3) = b3 at *
  split_ifs <;> simp_all only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_eq_false',
    decide_eq_true_eq, decide_eq_decide] <;> omega

lemma code_inj {a b : Dir → Cell} (h : code a = code b) : a = b := by
  unfold code at h
  have := rank_lt (a 0); have := rank_lt (a 1); have := rank_lt (a 2); have := rank_lt (a 3)
  have := rank_lt (b 0); have := rank_lt (b 1); have := rank_lt (b 2); have := rank_lt (b 3)
  have h0 : rank (a 0) = rank (b 0) := by omega
  have h1 : rank (a 1) = rank (b 1) := by omega
  have h2 : rank (a 2) = rank (b 2) := by omega
  have h3 : rank (a 3) = rank (b 3) := by omega
  funext d; fin_cases d
  · exact rank_inj _ _ h0
  · exact rank_inj _ _ h1
  · exact rank_inj _ _ h2
  · exact rank_inj _ _ h3

lemma foldl_min (nb : Dir → Cell) : ∀ (l : List (Dir → Dir)) (p : (Dir → Cell) × (Dir → Dir)),
    code (l.foldl (better' nb) p).1 ≤ code p.1 ∧
      ∀ σ ∈ l, code (l.foldl (better' nb) p).1 ≤ code (perm σ nb) := by
  intro l
  induction l with
  | nil => intro p; exact ⟨le_refl _, fun σ h => absurd h List.not_mem_nil⟩
  | cons σ l ih =>
    intro p
    have hb : code (better' nb p σ).1 ≤ code p.1 ∧ code (better' nb p σ).1 ≤ code (perm σ nb) := by
      unfold better' better
      split
      · rename_i h
        rw [nbLt_code] at h
        simp only [decide_eq_true_eq] at h
        exact ⟨le_of_lt h, le_refl _⟩
      · rename_i h
        rw [nbLt_code] at h
        simp only [decide_eq_true_eq, not_lt] at h
        exact ⟨le_refl _, h⟩
    obtain ⟨h1, h2⟩ := ih (better' nb p σ)
    simp only [List.foldl]
    refine ⟨h1.trans hb.1, fun τ hτ => ?_⟩
    rcases List.mem_cons.mp hτ with rfl | hτ
    · exact h1.trans hb.2
    · exact h2 τ hτ

lemma canon_min (nb : Dir → Cell) : ∀ σ ∈ syms, code (canon nb) ≤ code (perm σ nb) := by
  intro σ hσ
  have h := foldl_min nb (syms.tail) (perm (syms.headD id) nb, syms.headD id)
  have hc : canon nb = ((syms.tail).foldl (better' nb) (perm (syms.headD id) nb, syms.headD id)).1 :=
    rfl
  rw [hc]
  rcases List.mem_cons.mp (show σ ∈ (syms.headD id) :: syms.tail from hσ) with rfl | hσ'
  · exact h.1
  · exact h.2 σ hσ'

lemma canon_orbit (nb : Dir → Cell) : canon nb = perm (canonFrame nb) nb :=
  (MobilityMatters.Theorems.GridThreeRobotsThreeColours.nbEq_eq (canonFrame_spec nb).2).symm

lemma syms_comp : ∀ a ∈ syms, ∀ b ∈ syms, (fun j => a (b j)) ∈ syms := by decide +kernel

lemma syms_div : ∀ a ∈ syms, ∀ c ∈ syms, ∃ b ∈ syms, (fun j => a (b j)) = c := by decide +kernel

/-- **The canonical view of a symmetric copy is the canonical view.** -/
theorem canon_perm (nb : Dir → Cell) (ρ : Dir → Dir) (hρ : ρ ∈ syms) :
    canon (perm ρ nb) = canon nb := by
  apply code_inj
  have hs1 := (canonFrame_spec nb).1
  have hs2 := (canonFrame_spec (perm ρ nb)).1
  have e1 := canon_orbit nb
  have e2 := canon_orbit (perm ρ nb)
  apply le_antisymm
  · obtain ⟨b, hb, hbe⟩ := syms_div ρ hρ _ hs1
    have := canon_min (perm ρ nb) b hb
    rw [e1, ← hbe]
    exact this
  · have := canon_min nb _ (syms_comp ρ hρ _ hs2)
    rw [e2]
    exact this

/-- **The reduction.**  If a frame `ρ` (a symmetry) shows the neighbourhood `N` as `perm ρ N`,
then reading the move in the canonical frame of `perm ρ N` and then through `ρ` is reading it
through a symmetry that realises the canonical view of `N`. -/
theorem reduce (N : Dir → Cell) (ρ : Dir → Dir) (hρ : ρ ∈ syms) :
    (fun j => ρ (canonFrame (perm ρ N) j)) ∈ syms ∧
      ∀ j, perm (fun j => ρ (canonFrame (perm ρ N) j)) N j = canon N j := by
  refine ⟨syms_comp ρ hρ _ (canonFrame_spec _).1, fun j => ?_⟩
  have h := canonFrame_frame (perm ρ N) j
  rw [canon_perm N ρ hρ] at h
  exact h


/-! ## The two-colour algorithm read on another view -/

lemma leastOfG_toG2 (nb : Dir → Cell) :
    leastOfG (Gnb2 nb) syms = (Gnb2 (leastOf nb syms).1, (leastOf nb syms).2) := by
  unfold syms
  simp only [leastOfG, leastOf]
  exact foldlG_toG2 nb _ _ _

lemma canonFrameG_toG2 (nb : Dir → Cell) : canonFrameG (Gnb2 nb) = canonFrame nb := by
  unfold canonFrameG canonFrame; rw [leastOfG_toG2]

/-- The two-colour rule read on a neighbourhood `P` shown in some frame: the rule of `twoAlgo`
on the canonical view of `P`, the move carried back to the frame of `P`. -/
def twoRule (own : Fin 2) (self : GCell) (P : Dir → GCell) : Fin 2 × Move :=
  let a := twoAlgo.rule ⟨own, self, canonG P⟩
  (a.1, match a.2 with
    | .stay => .stay
    | .step d => .step (canonFrameG P d))

/-- The robot after its move: the action `a`, the move read through the frame `ρ`. -/
def moveG {k : ℕ} (m n : ℕ) (pos : ℕ × ℕ) (a : Fin k × Move) (ρ : Dir → Dir) : GBot k :=
  match a.2 with
  | .stay => ⟨pos, a.1⟩
  | .step d =>
    match nbrPos m n pos (ρ d) with
    | some q => ⟨q, a.1⟩
    | none => ⟨pos, a.1⟩

/-- **The core of the transfer**: a robot that sees its neighbourhood `N` in the frame `ρ` and
applies `twoRule` makes the move of the two-colour algorithm through the frame
`ρ ∘ canonFrame (perm ρ N)`, a frame that realises the canonical view of `N` (`reduce`). -/
lemma core {m n : ℕ} (c : Config m n) (i : Fin 3) (ρ : Dir → Dir) (hρ : ρ ∈ syms) :
    moveG m n (c i).pos (twoRule (toFin2 (c i).col) (toG2 (contentAt c (c i).pos))
        (Gnb2 (perm ρ (neighbourhood c (c i).pos)))) ρ =
      botG2 (newBot4 m n c i fun d => d.map
        (fun j => ρ (canonFrame (perm ρ (neighbourhood c (c i).pos)) j))) := by
  unfold twoRule
  rw [canonG_toG2, canon_perm _ ρ hρ, canonFrameG_toG2]
  have hv : (⟨toFin2 (c i).col, toG2 (contentAt c (c i).pos),
      Gnb2 (canon (neighbourhood c (c i).pos))⟩ : GView 2) = viewToG2 (viewOf c i) := rfl
  erw [hv]
  simp only [twoAlgo, viewOfG2_toG2]
  unfold newBot4 moveG
  rcases action4 (viewOf c i) with ⟨col, mv⟩
  cases mv with
  | stay => rfl
  | step d =>
    simp only [moveBot, Option.map_some, botG2]
    cases nbrPos m n (c i).pos (ρ (canonFrame (perm ρ (neighbourhood c (c i).pos)) d)) <;> rfl

/-- A frame list keeps the symmetry of the copy it keeps. -/
lemma foldlG_inv_in (S : List (Dir → Dir)) (nb : Dir → GCell) :
    ∀ (l : List (Dir → Dir)), (∀ σ ∈ l, σ ∈ S) →
    ∀ p : (Dir → GCell) × (Dir → Dir), p.2 ∈ S ∧ permG p.2 nb = p.1 →
      (l.foldl (betterG nb) p).2 ∈ S ∧ permG (l.foldl (betterG nb) p).2 nb =
        (l.foldl (betterG nb) p).1 := by
  intro l
  induction l with
  | nil => intro _ p hp; exact hp
  | cons σ l ih =>
    intro hs p hp
    apply ih (fun τ hτ => hs τ (List.mem_cons_of_mem _ hτ))
    unfold betterG
    split
    · exact ⟨hs σ List.mem_cons_self, rfl⟩
    · exact hp

/-! ## `grid-fsync-stop-chirality`: a common chirality

The paper (§2.2.2): "in case of a common chirality, r obtains four views `V1,ν, V1,e, V1,s,
V1,w`" -- the four rotations of its neighbourhood, and not their mirror images.  So the
canonical view is the least copy under the four rotations, and the scheduler's frames are
rotations. -/

/-- The four rotations. -/
def rots : List (Dir → Dir) := [rot 0, rot 1, rot 2, rot 3]

lemma rots_sub : ∀ σ ∈ rots, σ ∈ syms := by decide +kernel

/-- The canonical view under the rotations, and a rotation that realises it. -/
def canonR (nb : Dir → GCell) : Dir → GCell := (leastOfG nb rots).1
def canonFrameR (nb : Dir → GCell) : Dir → Dir := (leastOfG nb rots).2

lemma canonFrameR_spec (nb : Dir → GCell) :
    canonFrameR nb ∈ rots ∧ ∀ j, nb (canonFrameR nb j) = canonR nb j := by
  have h := foldlG_inv_in rots nb (rots.tail) (fun σ hσ => List.mem_of_mem_tail hσ)
    (permG (rots.headD id) nb, rots.headD id) ⟨by simp [rots], rfl⟩
  unfold canonFrameR canonR
  exact ⟨by simpa [leastOfG, rots] using h.1,
    fun j => by simpa [leastOfG, rots, permG] using congrFun h.2 j⟩

/-- The view with a common chirality. -/
def viewR {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) : GView k :=
  ⟨(c i).col, contentG c (c i).pos, canonR (nbhdG m n c (c i).pos)⟩

/-- One FSYNC round with a common chirality, the scheduler giving robot `i` the rotation `σ i`. -/
def stepC (alg : GridAlgo) (m n : ℕ) (σ : Fin alg.robots → Dir → Dir)
    (c : GConfig alg.colours alg.robots) : GConfig alg.colours alg.robots := fun i =>
  moveG m n (c i).pos (alg.rule (viewR m n c i)) (σ i)

def runC (alg : GridAlgo) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) :
    ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => stepC alg m n (σ t) (runC alg m n σ t)

/-- **An admissible scheduler with a common chirality**: its frames are rotations that realise
the canonical views. -/
def AdmissibleC (alg : GridAlgo) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) : Prop :=
  ∀ t i, σ t i ∈ rots ∧ ∀ j,
    nbhdG m n (runC alg m n σ t) (runC alg m n σ t i).pos (σ t i j) =
      canonR (nbhdG m n (runC alg m n σ t) (runC alg m n σ t i).pos) j

def visitedC (alg : GridAlgo) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) (T : ℕ) :
    Finset (ℕ × ℕ) :=
  (Finset.range (T + 1)).biUnion fun t =>
    (Finset.univ : Finset (Fin alg.robots)).image fun i => (runC alg m n σ t i).pos

/-- Terminating exploration with a common chirality. -/
def SolvesC (alg : GridAlgo) (m n : ℕ) : Prop :=
  StartOnGrid alg m n ∧ ∀ σ, AdmissibleC alg m n σ →
    ∃ T, (∀ t, T ≤ t → runC alg m n σ t = runC alg m n σ T) ∧
      allNodes m n ⊆ visitedC alg m n σ T

def crunC (alg : GridAlgo) (m n : ℕ) : ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => stepC alg m n
      (fun i => canonFrameR (nbhdG m n (crunC alg m n t) (crunC alg m n t i).pos)) (crunC alg m n t)

def canonSchedC (alg : GridAlgo) (m n : ℕ) : ℕ → Fin alg.robots → Dir → Dir :=
  fun t i => canonFrameR (nbhdG m n (crunC alg m n t) (crunC alg m n t i).pos)

/-- Every algorithm has an admissible scheduler with a common chirality. -/
theorem canonSchedC_admissible (alg : GridAlgo) (m n : ℕ) :
    AdmissibleC alg m n (canonSchedC alg m n) := by
  have hr : ∀ t, runC alg m n (canonSchedC alg m n) t = crunC alg m n t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show stepC alg m n (canonSchedC alg m n t) (runC alg m n (canonSchedC alg m n) t) = _
      rw [ih]; rfl
  intro t i
  rw [hr]
  exact canonFrameR_spec _

/-- The two-colour algorithm with a common chirality. -/
def twoAlgoC : GridAlgo where
  robots := 3
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := twoRule v.own v.self v.nb
  start m n := confG2 (startAll4 m n)

/-- The frames of the two-colour model that the rotations induce. -/
def inducedFrames {m n : ℕ} (c : Config m n) (σ : Fin 3 → Dir → Dir) : Fin 3 → Dir → Dir :=
  fun i j => σ i (canonFrame (perm (σ i) (neighbourhood c (c i).pos)) j)

lemma stepC_conf {m n : ℕ} (c : Config m n) (σ : Fin 3 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ j, nbhdG m n (confG2 c) (c i).pos (σ i j) =
      canonR (nbhdG m n (confG2 c) (c i).pos) j) :
    stepC twoAlgoC m n σ (confG2 c) = confG2 (stepAdv4 m n (inducedFrames c σ) c) := by
  funext i
  show moveG m n (c i).pos (twoRule (toFin2 (c i).col) (contentG (confG2 c) (c i).pos)
    (canonR (nbhdG m n (confG2 c) (c i).pos))) (σ i) = botG2 (newBot4 m n c i _)
  have hP : canonR (nbhdG m n (confG2 c) (c i).pos) =
      Gnb2 (perm (σ i) (neighbourhood c (c i).pos)) := by
    funext j; rw [← (hσ i).2 j, nbhdG_conf2]; rfl
  rw [hP, contentG_conf2]
  exact core c i (σ i) (rots_sub _ (hσ i).1)

lemma induced_admissible {m n : ℕ} (c : Config m n) (σ : Fin 3 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ syms) :
    ∀ i, inducedFrames c σ i ∈ syms ∧ ∀ j, (perm (inducedFrames c σ i)
      (neighbourhood c (c i).pos)) j = (canon (neighbourhood c (c i).pos)) j :=
  fun i => reduce _ (σ i) (hσ i)

lemma runC_two (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) (σ : ℕ → Fin 3 → Dir → Dir)
    (hσ : AdmissibleC twoAlgoC m n σ) :
    ∀ t, runC twoAlgoC m n σ t = confG2 (run4 m n (startAll4 m n) t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepC twoAlgoC m n (σ t) (runC twoAlgoC m n σ t) = confG2 (step4 m n _)
    have hσt : ∀ i, σ t i ∈ rots ∧ ∀ j,
        nbhdG m n (confG2 (run4 m n (startAll4 m n) t)) (run4 m n (startAll4 m n) t i).pos
          (σ t i j) = canonR (nbhdG m n (confG2 (run4 m n (startAll4 m n) t))
            (run4 m n (startAll4 m n) t i).pos) j := by
      intro i
      have h1 := hσ t i
      rw [ih] at h1
      exact h1
    rw [ih, stepC_conf _ _ hσt, step4_indep m n h t]
    exact induced_admissible _ _ (fun i => rots_sub _ (hσt i).1)

/-- **The two-colour algorithm explores every grid of the range with a common chirality.** -/
theorem twoAlgoC_solves (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    SolvesC twoAlgoC m n := by
  refine ⟨fun i => startAll4_onGrid m n h i, ?_⟩
  intro σ hσ
  obtain ⟨T, hstop, _, hvis⟩ := explores_terminates_every_grid_two_colours m n h
  refine ⟨T, fun t ht => ?_, ?_⟩
  · rw [runC_two m n h σ hσ, runC_two m n h σ hσ, hstop t ht]
  · intro q hq
    have hq4 := hvis hq
    simp only [visited4, Finset.mem_biUnion, Finset.mem_image] at hq4
    obtain ⟨t, ht, i, hi, hpos⟩ := hq4
    simp only [visitedC, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨t, ht, i, hi, ?_⟩
    rw [runC_two m n h σ hσ]
    exact hpos

/-! ## `grid-fsync-stop-phi2`: visibility two

The paper (§2.2.2): with `φ = 2` the view is `(c_r, M_{i-2,j}, M_{i-1,j-1}, M_{i-1,j},
M_{i-1,j+1}, M_{i,j-2}, M_{i,j-1}, M_{i,j}, M_{i,j+1}, M_{i,j+2}, M_{i+1,j-1}, M_{i+1,j},
M_{i+1,j+1}, M_{i+2,j})`: the thirteen nodes at Manhattan distance at most two, with `⊥` for a
node that does not exist, and without a common chirality the robot obtains the eight rotated and
mirrored copies of it.  A view is a function on the offsets (row, column), the symmetries act on
the offsets, and the canonical view is the least copy (in the paper's order of the offsets). -/

/-- The offset of a direction (row, column): north is `(-1, 0)`. -/
def vec (d : Dir) : ℤ × ℤ :=
  if d.val = 0 then (-1, 0) else if d.val = 1 then (0, 1) else if d.val = 2 then (1, 0)
  else (0, -1)

/-- The twelve offsets of the view other than the robot's node, in the paper's order. -/
def offs : List (ℤ × ℤ) :=
  [(-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 1), (0, 2), (1, -1), (1, 0),
    (1, 1), (2, 0)]

/-- The symmetry `σ` of the square, acting on the offsets (it sends `vec d` to `vec (σ d)`). -/
def hat (σ : Dir → Dir) (o : ℤ × ℤ) : ℤ × ℤ :=
  ((-o.1) * (vec (σ 0)).1 + o.2 * (vec (σ 1)).1, (-o.1) * (vec (σ 0)).2 + o.2 * (vec (σ 1)).2)

lemma hat_vec : ∀ σ ∈ syms, ∀ d, hat σ (vec d) = vec (σ d) := by decide +kernel
lemma hat_offs : ∀ σ ∈ syms, ∀ o ∈ offs, hat σ o ∈ offs := by decide +kernel
lemma vec_mem : ∀ d, vec d ∈ offs := by decide

/-- The content of the node `(r, s)` of the grid, or a wall. -/
def cellAt {k rr : ℕ} (m n : ℕ) (c : GConfig k rr) (r s : ℤ) : GCell :=
  if 0 ≤ r ∧ r < m ∧ 0 ≤ s ∧ s < n then contentG c (r.toNat, s.toNat) else .wall

/-- The nodes within distance two of `p`, in the world frame (a function on the offsets). -/
def nbhd2G {k rr : ℕ} (m n : ℕ) (c : GConfig k rr) (p : ℕ × ℕ) : ℤ × ℤ → GCell :=
  fun o => if o ∈ offs then cellAt m n c ((p.1 : ℤ) + o.1) ((p.2 : ℤ) + o.2) else .wall

/-- The lexicographic order of two views, along the offsets. -/
def lexF : List (ℤ × ℤ) → (ℤ × ℤ → GCell) → (ℤ × ℤ → GCell) → Bool
  | [], _, _ => false
  | o :: os, f, g => if f o != g o then (f o).lt (g o) else lexF os f g

def permF (σ : Dir → Dir) (V : ℤ × ℤ → GCell) : ℤ × ℤ → GCell := fun o => V (hat σ o)

def betterF (V : ℤ × ℤ → GCell) (p : (ℤ × ℤ → GCell) × (Dir → Dir)) (σ : Dir → Dir) :
    (ℤ × ℤ → GCell) × (Dir → Dir) :=
  if lexF offs (permF σ V) p.1 then (permF σ V, σ) else p

def leastOfF (V : ℤ × ℤ → GCell) : List (Dir → Dir) → (ℤ × ℤ → GCell) × (Dir → Dir)
  | [] => (V, fun i => i)
  | s :: rest => rest.foldl (betterF V) (permF s V, s)

/-- The canonical `φ = 2` view, and a symmetry that realises it. -/
def canon2 (V : ℤ × ℤ → GCell) : ℤ × ℤ → GCell := (leastOfF V syms).1
def canonFrame2 (V : ℤ × ℤ → GCell) : Dir → Dir := (leastOfF V syms).2

lemma foldlF_inv (V : ℤ × ℤ → GCell) : ∀ (l : List (Dir → Dir)), (∀ σ ∈ l, σ ∈ syms) →
    ∀ p : (ℤ × ℤ → GCell) × (Dir → Dir), p.2 ∈ syms ∧ permF p.2 V = p.1 →
      (l.foldl (betterF V) p).2 ∈ syms ∧ permF (l.foldl (betterF V) p).2 V =
        (l.foldl (betterF V) p).1 := by
  intro l
  induction l with
  | nil => intro _ p hp; exact hp
  | cons σ l ih =>
    intro hs p hp
    apply ih (fun τ hτ => hs τ (List.mem_cons_of_mem _ hτ))
    unfold betterF
    split
    · exact ⟨hs σ List.mem_cons_self, rfl⟩
    · exact hp

lemma canonFrame2_spec (V : ℤ × ℤ → GCell) :
    canonFrame2 V ∈ syms ∧ ∀ o, V (hat (canonFrame2 V) o) = canon2 V o := by
  have h := foldlF_inv V (syms.tail) (fun σ hσ => List.mem_of_mem_tail hσ)
    (permF (syms.headD id) V, syms.headD id) ⟨by simp [syms], rfl⟩
  unfold canonFrame2 canon2
  exact ⟨by simpa [leastOfF, syms] using h.1,
    fun o => by simpa [leastOfF, syms, permF] using congrFun h.2 o⟩

/-- A `φ = 2` view: own colour, the content of its node, the canonical view. -/
structure GView2 (k : ℕ) where
  own : Fin k
  self : GCell
  nbv : ℤ × ℤ → GCell

def view2 {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) : GView2 k :=
  ⟨(c i).col, contentG c (c i).pos, canon2 (nbhd2G m n c (c i).pos)⟩

/-- **An algorithm with `φ = 2`**: a rule table on the `φ = 2` views. -/
structure GridAlgo2 where
  robots : ℕ
  colours : ℕ
  robots_pos : 0 < robots
  colours_pos : 0 < colours
  rule : GView2 colours → Fin colours × Move
  start : ∀ m n : ℕ, GConfig colours robots

def step2G (alg : GridAlgo2) (m n : ℕ) (σ : Fin alg.robots → Dir → Dir)
    (c : GConfig alg.colours alg.robots) : GConfig alg.colours alg.robots := fun i =>
  moveG m n (c i).pos (alg.rule (view2 m n c i)) (σ i)

def run2G (alg : GridAlgo2) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) :
    ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => step2G alg m n (σ t) (run2G alg m n σ t)

/-- **An admissible scheduler with `φ = 2`**: its frames are symmetries that realise the
canonical `φ = 2` views. -/
def Admissible2G (alg : GridAlgo2) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) : Prop :=
  ∀ t i, σ t i ∈ syms ∧ ∀ o ∈ offs,
    nbhd2G m n (run2G alg m n σ t) (run2G alg m n σ t i).pos (hat (σ t i) o) =
      canon2 (nbhd2G m n (run2G alg m n σ t) (run2G alg m n σ t i).pos) o

def visited2G (alg : GridAlgo2) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) (T : ℕ) :
    Finset (ℕ × ℕ) :=
  (Finset.range (T + 1)).biUnion fun t =>
    (Finset.univ : Finset (Fin alg.robots)).image fun i => (run2G alg m n σ t i).pos

/-- The designated start places every robot on a node of the grid. -/
def StartOnGrid2 (alg : GridAlgo2) (m n : ℕ) : Prop :=
  ∀ i, (alg.start m n i).pos.1 < m ∧ (alg.start m n i).pos.2 < n

def Solves2G (alg : GridAlgo2) (m n : ℕ) : Prop :=
  StartOnGrid2 alg m n ∧ ∀ σ, Admissible2G alg m n σ →
    ∃ T, (∀ t, T ≤ t → run2G alg m n σ t = run2G alg m n σ T) ∧
      allNodes m n ⊆ visited2G alg m n σ T

def crun2 (alg : GridAlgo2) (m n : ℕ) : ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => step2G alg m n
      (fun i => canonFrame2 (nbhd2G m n (crun2 alg m n t) (crun2 alg m n t i).pos)) (crun2 alg m n t)

def canonSched2 (alg : GridAlgo2) (m n : ℕ) : ℕ → Fin alg.robots → Dir → Dir :=
  fun t i => canonFrame2 (nbhd2G m n (crun2 alg m n t) (crun2 alg m n t i).pos)

/-- Every algorithm has an admissible scheduler with `φ = 2`. -/
theorem canonSched2_admissible (alg : GridAlgo2) (m n : ℕ) :
    Admissible2G alg m n (canonSched2 alg m n) := by
  have hr : ∀ t, run2G alg m n (canonSched2 alg m n) t = crun2 alg m n t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show step2G alg m n (canonSched2 alg m n t) (run2G alg m n (canonSched2 alg m n) t) = _
      rw [ih]; rfl
  intro t i
  rw [hr]
  exact ⟨(canonFrame2_spec _).1, fun o _ => (canonFrame2_spec _).2 o⟩

/-- The `φ = 1` part of the `φ = 2` neighbourhood is the `φ = 1` neighbourhood. -/
lemma nbhd2G_vec {k rr : ℕ} (m n : ℕ) (c : GConfig k rr) (p : ℕ × ℕ) (d : Dir) :
    nbhd2G m n c p (vec d) = nbhdG m n c p d := by
  obtain ⟨a, b⟩ := p
  have hm := vec_mem d
  unfold nbhd2G nbhdG cellAt
  simp only [hm, ite_true]
  fin_cases d
  · show (if 0 ≤ (a : ℤ) + -1 ∧ (a : ℤ) + -1 < m ∧ 0 ≤ (b : ℤ) + 0 ∧ (b : ℤ) + 0 < n then
        contentG c (((a : ℤ) + -1).toNat, ((b : ℤ) + 0).toNat) else .wall) =
      (match nbrPos m n (a, b) 0 with | none => .wall | some q => contentG c q)
    by_cases ha : a = 0
    · subst ha; simp [nbrPos]
    · have e1 : ((a : ℤ) + -1) = ((a - 1 : ℕ) : ℤ) := by omega
      have e2 : ((b : ℤ) + 0) = ((b : ℕ) : ℤ) := by omega
      rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast]
      by_cases h : a - 1 < m ∧ b < n <;> simp [nbrPos, ha, h]
  · show (if 0 ≤ (a : ℤ) + 0 ∧ (a : ℤ) + 0 < m ∧ 0 ≤ (b : ℤ) + 1 ∧ (b : ℤ) + 1 < n then
        contentG c (((a : ℤ) + 0).toNat, ((b : ℤ) + 1).toNat) else .wall) =
      (match nbrPos m n (a, b) 1 with | none => .wall | some q => contentG c q)
    have e1 : ((a : ℤ) + 0) = ((a : ℕ) : ℤ) := by omega
    have e2 : ((b : ℤ) + 1) = ((b + 1 : ℕ) : ℤ) := by omega
    rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast]
    by_cases h : a < m ∧ b + 1 < n <;> simp [nbrPos, h] <;> omega
  · show (if 0 ≤ (a : ℤ) + 1 ∧ (a : ℤ) + 1 < m ∧ 0 ≤ (b : ℤ) + 0 ∧ (b : ℤ) + 0 < n then
        contentG c (((a : ℤ) + 1).toNat, ((b : ℤ) + 0).toNat) else .wall) =
      (match nbrPos m n (a, b) 2 with | none => .wall | some q => contentG c q)
    have e1 : ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) := by omega
    have e2 : ((b : ℤ) + 0) = ((b : ℕ) : ℤ) := by omega
    rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast]
    by_cases h : a + 1 < m ∧ b < n <;> simp [nbrPos, h] <;> omega
  · show (if 0 ≤ (a : ℤ) + 0 ∧ (a : ℤ) + 0 < m ∧ 0 ≤ (b : ℤ) + -1 ∧ (b : ℤ) + -1 < n then
        contentG c (((a : ℤ) + 0).toNat, ((b : ℤ) + -1).toNat) else .wall) =
      (match nbrPos m n (a, b) 3 with | none => .wall | some q => contentG c q)
    by_cases hb : b = 0
    · subst hb; simp [nbrPos]
    · have e1 : ((a : ℤ) + 0) = ((a : ℕ) : ℤ) := by omega
      have e2 : ((b : ℤ) + -1) = ((b - 1 : ℕ) : ℤ) := by omega
      rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast]
      by_cases h : a < m ∧ b - 1 < n <;> simp [nbrPos, hb, h]

/-- The two-colour algorithm with `φ = 2`: its rule reads the `φ = 1` part of the view. -/
def twoAlgo2 : GridAlgo2 where
  robots := 3
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := twoRule v.own v.self (fun j => v.nbv (vec j))
  start m n := confG2 (startAll4 m n)

/-- **The restriction is well defined**: the `φ = 1` part of the canonical `φ = 2` view is the
`φ = 1` neighbourhood shown in the frame that realises the `φ = 2` view. -/
lemma restrict {m n : ℕ} (c : Config m n) (p : ℕ × ℕ) (ρ : Dir → Dir) (hρ : ρ ∈ syms)
    (hreal : ∀ o ∈ offs, nbhd2G m n (confG2 c) p (hat ρ o) = canon2 (nbhd2G m n (confG2 c) p) o) :
    (fun j => canon2 (nbhd2G m n (confG2 c) p) (vec j)) = Gnb2 (perm ρ (neighbourhood c p)) := by
  funext j
  rw [← hreal (vec j) (vec_mem j), hat_vec ρ hρ j, nbhd2G_vec, nbhdG_conf2]
  rfl

lemma step2G_conf {m n : ℕ} (c : Config m n) (σ : Fin 3 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ syms ∧ ∀ o ∈ offs, nbhd2G m n (confG2 c) (c i).pos (hat (σ i) o) =
      canon2 (nbhd2G m n (confG2 c) (c i).pos) o) :
    step2G twoAlgo2 m n σ (confG2 c) = confG2 (stepAdv4 m n (inducedFrames c σ) c) := by
  funext i
  show moveG m n (c i).pos (twoRule (toFin2 (c i).col) (contentG (confG2 c) (c i).pos)
    (fun j => canon2 (nbhd2G m n (confG2 c) (c i).pos) (vec j))) (σ i) = botG2 (newBot4 m n c i _)
  rw [restrict c (c i).pos (σ i) (hσ i).1 (hσ i).2, contentG_conf2]
  exact core c i (σ i) (hσ i).1

lemma run2G_two (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) (σ : ℕ → Fin 3 → Dir → Dir)
    (hσ : Admissible2G twoAlgo2 m n σ) :
    ∀ t, run2G twoAlgo2 m n σ t = confG2 (run4 m n (startAll4 m n) t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show step2G twoAlgo2 m n (σ t) (run2G twoAlgo2 m n σ t) = confG2 (step4 m n _)
    have hσt : ∀ i, σ t i ∈ syms ∧ ∀ o ∈ offs,
        nbhd2G m n (confG2 (run4 m n (startAll4 m n) t)) (run4 m n (startAll4 m n) t i).pos
          (hat (σ t i) o) = canon2 (nbhd2G m n (confG2 (run4 m n (startAll4 m n) t))
            (run4 m n (startAll4 m n) t i).pos) o := by
      intro i
      have h1 := hσ t i
      rw [ih] at h1
      exact h1
    rw [ih, step2G_conf _ _ hσt, step4_indep m n h t]
    exact induced_admissible _ _ (fun i => (hσt i).1)

/-- **The two-colour algorithm explores every grid of the range with `φ = 2`.** -/
theorem twoAlgo2_solves (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    Solves2G twoAlgo2 m n := by
  refine ⟨fun i => startAll4_onGrid m n h i, ?_⟩
  intro σ hσ
  obtain ⟨T, hstop, _, hvis⟩ := explores_terminates_every_grid_two_colours m n h
  refine ⟨T, fun t ht => ?_, ?_⟩
  · rw [run2G_two m n h σ hσ, run2G_two m n h σ hσ, hstop t ht]
  · intro q hq
    have hq4 := hvis hq
    simp only [visited4, Finset.mem_biUnion, Finset.mem_image] at hq4
    obtain ⟨t, ht, i, hi, hpos⟩ := hq4
    simp only [visited2G, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨t, ht, i, hi, ?_⟩
    rw [run2G_two m n h σ hσ]
    exact hpos

end MobilityMatters.Assemble.LuminousGridVariants

#print axioms MobilityMatters.Assemble.LuminousGridVariants.canon_perm
#print axioms MobilityMatters.Assemble.LuminousGridVariants.canonSchedC_admissible
#print axioms MobilityMatters.Assemble.LuminousGridVariants.canonSched2_admissible
