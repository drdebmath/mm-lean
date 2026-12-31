module

public import MobilityMatters.Assemble.LuminousGridPerpetual

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Two robots with one colour do not explore a grid perpetually (`φ = 2`, chirality)

Linkage (audit task 328): class (a), a proof of generated rows, in the generated model itself
(`Assemble/LuminousGridPerpetual.lean`, `assemblePerpChiralityPhi2` = `model_grid_fsync_perpetual_chirality_phi2`).
The bridge is `Survey/ExplorationLuminous/GeneratedGridPerpetual.lean`: `two_robots_one_colour_fail_R2`
gives `two_le_agents_chirality_phi2` and `two_le_colours_chirality_phi2`, hence
`lb_agents_chirality_phi2` (`obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_0`, record
`exploration-luminous/grid-fsync-perpetual-chirality-phi2/lower_bound/Bramas2023Chirality#7f5a61ed6ef8141c228d8a68a23d990881c35e8d50b7efd5797a28d292dfc930`)
and `lb_colours_chirality_phi2` (`..._phi2_1`, record
`exploration-luminous/grid-fsync-perpetual-chirality-phi2/lower_bound/Bramas2023Chirality#14870b724b14d38ecb3d2a4eb0ca49801acdce851ccdaddc2c4d8b924651cff5`),
and the lower halves of the `φ = 2` optimality rows.  Reachable (root import).

[Bramas2023Chirality], Theorem 2 ("The PFGE problem is not solvable with two robots and only one
color, for any finite visibility range"), for `φ = 2`, in the model of
`Assemble/LuminousGridPerpetual.lean` (towers allowed, transparent robots, a designated start,
the scheduler picks rotations that realise the canonical view).  The instance is the `13 × 13`
grid.

**Phase A** (the paper's Lemmas 1 and 3).  The centre pair is `c₁ = (6, 6)`, `c₂ = (6, 7)`;
the pair `u₁ = (6, 3)`, `u₂ = (6, 2)` is at distance at least three from it.  A robot on one of
these four nodes, at distance more than two from the other robot, sees twelve empty nodes, so
every rotation realises its view: the adversary turns its move to the other node of its pair.
Either, at some round, a robot is on the centre pair and the robots see each other (distance at
most two), or the corner `(0, 0)` or one of `c₁`, `u₁` is never visited again
(`phaseA_fails`).

**Phase B** (the paper's proof of Theorem 2).  From that round on, as long as no robot sees a
wall, the two robots have one colour and views that are rotations of each other by `π`
(`copy2_refl`, `canon2R_refl`), so the rule gives them the same action, and the adversary gives
them opposite frames (`ok_opposite`): the sum of their positions never changes.  When they do
not see each other, each sees twelve empty nodes and the adversary turns them towards each other
(`towardDir`).  So they stay at distance at most four from each other, around a middle at
distance at least five from the walls, and never see a wall (`phaseB_inv`): the corner is never
visited again.
-/

namespace MobilityMatters.Theorems.GridPerpetualTwoOneColour

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig countG contentG)
open MobilityMatters.Assemble.LuminousGridVariants (rots rots_sub moveG vec offs hat hat_offs cellAt)
open MobilityMatters.Assemble.LuminousGridPerpetual

/-! ## Geometry of the `13 × 13` grid -/

/-- The Manhattan distance. -/
def mdist (p q : ℕ × ℕ) : ℕ := (p.1 - q.1) + (q.1 - p.1) + (p.2 - q.2) + (q.2 - p.2)

/-- A node of the `13 × 13` grid that sees no wall at distance two. -/
def Blind (p : ℕ × ℕ) : Prop := 2 ≤ p.1 ∧ p.1 ≤ 10 ∧ 2 ≤ p.2 ∧ p.2 ≤ 10

instance (p : ℕ × ℕ) : Decidable (Blind p) := by unfold Blind; infer_instance

lemma offs_bounds : ∀ o ∈ offs, -2 ≤ o.1 ∧ o.1 ≤ 2 ∧ -2 ≤ o.2 ∧ o.2 ≤ 2 ∧
    o.1 + o.2 ≤ 2 ∧ o.1 - o.2 ≤ 2 ∧ -o.1 + o.2 ≤ 2 ∧ -o.1 - o.2 ≤ 2 ∧ (o.1 ≠ 0 ∨ o.2 ≠ 0) := by
  decide

lemma cellAt_in {k r : ℕ} (m n : ℕ) (c : GConfig k r) (x y : ℤ)
    (h : 0 ≤ x ∧ x < m ∧ 0 ≤ y ∧ y < n) : cellAt m n c x y = contentG c (x.toNat, y.toNat) := by
  simp [cellAt, h]

/-- **A robot alone and blind sees twelve empty nodes**: every robot is on its node or at
distance more than two. -/
lemma free_of_iso {k r : ℕ} (c : GConfig k r) (p : ℕ × ℕ) (hb : Blind p)
    (hiso : ∀ j, (c j).pos = p ∨ 2 < mdist (c j).pos p) :
    ∀ o ∈ offs, cellAt 13 13 c ((p.1 : ℤ) + o.1) ((p.2 : ℤ) + o.2) = emptyG k := by
  intro o ho
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := offs_bounds o ho
  obtain ⟨b1, b2, b3, b4⟩ := hb
  apply cellAt_empty
  · push_cast; omega
  · intro j hj
    rcases hiso j with e | e
    · rw [e] at hj
      simp only [Prod.ext_iff] at hj
      omega
    · rw [hj] at e
      unfold mdist at e
      simp only at e
      omega

/-! ## The symmetry of two robots -/

/-- **A configuration symmetric about `S`** (an involution `τ` of the robots sends every robot
to the mirror image of its node, with the same colour) has the same number of robots of each
colour at mirror nodes. -/
lemma countG_refl {k r : ℕ} (c : GConfig k r) (τ : Fin r → Fin r) (hτ : ∀ i, τ (τ i) = i)
    (S : ℕ × ℕ)
    (hpos : ∀ i, (c (τ i)).pos.1 + (c i).pos.1 = S.1 ∧ (c (τ i)).pos.2 + (c i).pos.2 = S.2)
    (hcol : ∀ i, (c (τ i)).col = (c i).col) (x y : ℕ × ℕ)
    (hxy : x.1 + y.1 = S.1 ∧ x.2 + y.2 = S.2) (j : Fin k) :
    countG c x j = countG c y j := by
  unfold countG
  apply Finset.card_nbij' τ τ
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
    obtain ⟨-, hp, hc⟩ := hi
    refine ⟨Finset.mem_univ _, ?_, by rw [hcol, hc]⟩
    have := hpos i
    rw [hp] at this
    ext <;> omega
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
    obtain ⟨-, hp, hc⟩ := hi
    refine ⟨Finset.mem_univ _, ?_, by rw [hcol, hc]⟩
    have := hpos i
    rw [hp] at this
    ext <;> omega
  · intro i _; exact hτ i
  · intro i _; exact hτ i

lemma contentG_refl {k r : ℕ} (c : GConfig k r) (τ : Fin r → Fin r) (hτ : ∀ i, τ (τ i) = i)
    (S : ℕ × ℕ)
    (hpos : ∀ i, (c (τ i)).pos.1 + (c i).pos.1 = S.1 ∧ (c (τ i)).pos.2 + (c i).pos.2 = S.2)
    (hcol : ∀ i, (c (τ i)).col = (c i).col) (x y : ℕ × ℕ)
    (hxy : x.1 + y.1 = S.1 ∧ x.2 + y.2 = S.2) : contentG c x = contentG c y := by
  unfold contentG
  congr 2
  funext j
  exact countG_refl c τ hτ S hpos hcol x y hxy j

lemma vec_rot2 : ∀ d : Dir, vec (rot 2 d) = (-(vec d).1, -(vec d).2) := by decide

lemma hat_rot2 (ρ : Dir → Dir) (o : ℤ × ℤ) :
    hat (fun j => rot 2 (ρ j)) o = (-(hat ρ o).1, -(hat ρ o).2) := by
  simp only [hat, vec_rot2]
  ext <;> simp <;> ring

/-- **The copy of the mirror robot**: in a configuration symmetric about `S`, two blind robots
`i` and `τ i` see each other's neighbourhood turned by `π`. -/
lemma copy2_refl {k r : ℕ} (c : GConfig k r) (τ : Fin r → Fin r) (hτ : ∀ i, τ (τ i) = i)
    (S : ℕ × ℕ)
    (hpos : ∀ i, (c (τ i)).pos.1 + (c i).pos.1 = S.1 ∧ (c (τ i)).pos.2 + (c i).pos.2 = S.2)
    (hcol : ∀ i, (c (τ i)).col = (c i).col) (i : Fin r) (hbi : Blind (c i).pos)
    (hbt : Blind (c (τ i)).pos) (ρ : Dir → Dir) (hρ : ρ ∈ rots) :
    copy2 13 13 c (c (τ i)).pos ρ = copy2 13 13 c (c i).pos (fun j => rot 2 (ρ j)) := by
  unfold copy2
  apply List.map_congr_left
  intro o ho
  have ho' := hat_offs ρ (rots_sub ρ hρ) o ho
  obtain ⟨h1, h2, h3, h4, -, -, -, -, -⟩ := offs_bounds _ ho'
  obtain ⟨b1, b2, b3, b4⟩ := hbi
  obtain ⟨d1, d2, d3, d4⟩ := hbt
  rw [hat_rot2]
  have hs := hpos i
  rw [cellAt_in 13 13 c _ _ (by push_cast; omega), cellAt_in 13 13 c _ _ (by push_cast; omega)]
  apply contentG_refl c τ hτ S hpos hcol
  simp only
  omega

lemma rot2_rot0 : (fun x => rot 2 (rot 0 x)) = rot 2 := by funext x; revert x; decide
lemma rot2_rot1 : (fun x => rot 2 (rot 1 x)) = rot 3 := by funext x; revert x; decide
lemma rot2_rot2 : (fun x => rot 2 (rot 2 x)) = rot 0 := by funext x; revert x; decide
lemma rot2_rot3 : (fun x => rot 2 (rot 3 x)) = rot 1 := by funext x; revert x; decide
lemma rot2_invol (ρ : Dir → Dir) : (fun x => rot 2 (rot 2 (ρ x))) = ρ := by
  funext x
  generalize ρ x = d
  revert d
  decide

lemma rot_mem (j : Dir) : rot j ∈ rots := rot_mem_rots j

lemma rots_rot2 (ρ : Dir → Dir) (hρ : ρ ∈ rots) : (fun x => rot 2 (ρ x)) ∈ rots := by
  simp only [rots, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl | rfl
  · rw [rot2_rot0]; exact rot_mem 2
  · rw [rot2_rot1]; exact rot_mem 3
  · rw [rot2_rot2]; exact rot_mem 0
  · rw [rot2_rot3]; exact rot_mem 1

/-- **The mirror robot has the same canonical view.** -/
lemma canon2R_refl {k r : ℕ} (c : GConfig k r) (τ : Fin r → Fin r) (hτ : ∀ i, τ (τ i) = i)
    (S : ℕ × ℕ)
    (hpos : ∀ i, (c (τ i)).pos.1 + (c i).pos.1 = S.1 ∧ (c (τ i)).pos.2 + (c i).pos.2 = S.2)
    (hcol : ∀ i, (c (τ i)).col = (c i).col) (i : Fin r) (hbi : Blind (c i).pos)
    (hbt : Blind (c (τ i)).pos) :
    canon2R 13 13 c (c (τ i)).pos = canon2R 13 13 c (c i).pos := by
  unfold canon2R
  rw [copy2_refl c τ hτ S hpos hcol i hbi hbt _ (rot_mem 0),
    copy2_refl c τ hτ S hpos hcol i hbi hbt _ (rot_mem 1),
    copy2_refl c τ hτ S hpos hcol i hbi hbt _ (rot_mem 2),
    copy2_refl c τ hτ S hpos hcol i hbi hbt _ (rot_mem 3),
    rot2_rot0, rot2_rot1, rot2_rot2, rot2_rot3]
  exact min_comm _ _

/-- **Opposite frames are admissible**: if `ρ` realises the canonical view of `i`, then
`rot 2 ∘ ρ` realises the canonical view of its mirror robot. -/
lemma ok_opposite {k r : ℕ} (c : GConfig k r) (τ : Fin r → Fin r) (hτ : ∀ i, τ (τ i) = i)
    (S : ℕ × ℕ)
    (hpos : ∀ i, (c (τ i)).pos.1 + (c i).pos.1 = S.1 ∧ (c (τ i)).pos.2 + (c i).pos.2 = S.2)
    (hcol : ∀ i, (c (τ i)).col = (c i).col) (i : Fin r) (hbi : Blind (c i).pos)
    (hbt : Blind (c (τ i)).pos) (ρ : Dir → Dir) (hρ : OkR2 13 13 c i ρ) :
    OkR2 13 13 c (τ i) (fun x => rot 2 (ρ x)) := by
  refine ⟨rots_rot2 ρ hρ.1, ?_⟩
  rw [copy2_refl c τ hτ S hpos hcol i hbi hbt _ (rots_rot2 ρ hρ.1), rot2_invol, hρ.2,
    canon2R_refl c τ hτ S hpos hcol i hbi hbt]

/-- **The mirror robot has the same view.** -/
lemma view_refl {k r : ℕ} (c : GConfig k r) (τ : Fin r → Fin r) (hτ : ∀ i, τ (τ i) = i)
    (S : ℕ × ℕ)
    (hpos : ∀ i, (c (τ i)).pos.1 + (c i).pos.1 = S.1 ∧ (c (τ i)).pos.2 + (c i).pos.2 = S.2)
    (hcol : ∀ i, (c (τ i)).col = (c i).col) (i : Fin r) (hbi : Blind (c i).pos)
    (hbt : Blind (c (τ i)).pos) :
    viewR2 13 13 c (τ i) = viewR2 13 13 c i := by
  unfold viewR2
  rw [hcol, canon2R_refl c τ hτ S hpos hcol i hbi hbt,
    contentG_refl c τ hτ S hpos hcol (c (τ i)).pos (c i).pos (hpos i)]

/-! ## Moves inside the grid -/

/-- The neighbour of `p` in the direction `e`. -/
def shift (p : ℕ × ℕ) (e : Dir) : ℕ × ℕ :=
  if e.val = 0 then (p.1 - 1, p.2) else if e.val = 1 then (p.1, p.2 + 1)
  else if e.val = 2 then (p.1 + 1, p.2) else (p.1, p.2 - 1)

lemma nbrPos_inner (p : ℕ × ℕ) (h : 1 ≤ p.1 ∧ p.1 ≤ 11 ∧ 1 ≤ p.2 ∧ p.2 ≤ 11) (e : Dir) :
    nbrPos 13 13 p e = some (shift p e) := by
  obtain ⟨a, b⟩ := p
  simp only at h
  have ha : a ≠ 0 := by omega
  have hb : b ≠ 0 := by omega
  fin_cases e <;> simp [nbrPos, shift, ha, hb] <;> omega

/-- The node after a move read in the frame `ρ`. -/
def movePos (p : ℕ × ℕ) (mv : Move) (ρ : Dir → Dir) : ℕ × ℕ :=
  match mv with
  | .stay => p
  | .step d => shift p (ρ d)

lemma moveG_blind {k : ℕ} (p : ℕ × ℕ) (hp : Blind p) (act : Fin k × Move) (ρ : Dir → Dir) :
    (moveG 13 13 p act ρ).pos = movePos p act.2 ρ := by
  obtain ⟨col, mv⟩ := act
  obtain ⟨b1, b2, b3, b4⟩ := hp
  cases mv with
  | stay => rfl
  | step d =>
    simp only [moveG, movePos]
    rw [nbrPos_inner p ⟨by omega, by omega, by omega, by omega⟩]

lemma rot2_vals : rot 2 0 = 2 ∧ rot 2 1 = 3 ∧ rot 2 2 = 0 ∧ rot 2 3 = 1 := by decide

/-- **Opposite moves keep the sum of the nodes**, and change the distance by at most two. -/
lemma pair_move (p q : ℕ × ℕ) (hp : Blind p) (hq : Blind q) (mv : Move) (ρ : Dir → Dir) :
    (movePos p mv ρ).1 + (movePos q mv (fun x => rot 2 (ρ x))).1 = p.1 + q.1 ∧
    (movePos p mv ρ).2 + (movePos q mv (fun x => rot 2 (ρ x))).2 = p.2 + q.2 ∧
    mdist (movePos p mv ρ) (movePos q mv (fun x => rot 2 (ρ x))) ≤ mdist p q + 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := hp
  obtain ⟨d1, d2, d3, d4⟩ := hq
  obtain ⟨r0, r1, r2, r3⟩ := rot2_vals
  cases mv with
  | stay => exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
  | step d =>
    simp only [movePos]
    generalize ρ d = e
    fin_cases e <;> simp [shift, r0, r1, r2, r3, mdist] <;> omega

/-- The direction from `p` towards `q`. -/
def towardDir (p q : ℕ × ℕ) : Dir :=
  if p.1 < q.1 then 2 else if q.1 < p.1 then 0 else if p.2 < q.2 then 1 else 3

/-- **Moving towards each other keeps the sum and does not increase the distance.** -/
lemma toward_move (p q : ℕ × ℕ) (hp : Blind p) (hq : Blind q) (h : 2 < mdist p q) (mv : Move) :
    (movePos p mv (frameFor mv (towardDir p q))).1 +
      (movePos q mv (fun x => rot 2 (frameFor mv (towardDir p q) x))).1 = p.1 + q.1 ∧
    (movePos p mv (frameFor mv (towardDir p q))).2 +
      (movePos q mv (fun x => rot 2 (frameFor mv (towardDir p q) x))).2 = p.2 + q.2 ∧
    mdist (movePos p mv (frameFor mv (towardDir p q)))
      (movePos q mv (fun x => rot 2 (frameFor mv (towardDir p q) x))) ≤ mdist p q := by
  obtain ⟨b1, b2, b3, b4⟩ := hp
  obtain ⟨d1, d2, d3, d4⟩ := hq
  obtain ⟨r0, r1, r2, r3⟩ := rot2_vals
  cases mv with
  | stay => exact ⟨rfl, rfl, le_refl _⟩
  | step d =>
    simp only [movePos, frameFor_step]
    unfold towardDir
    unfold mdist at h
    split_ifs <;> simp [shift, r0, r1, r2, r3, mdist] <;> omega

lemma mdist_comm (p q : ℕ × ℕ) : mdist p q = mdist q p := by unfold mdist; omega

/-! ## The two robots -/

section Two

variable (alg : GridAlgoR2) (a b : Fin alg.robots)

/-- The other robot. -/
def other (i : Fin alg.robots) : Fin alg.robots := if i = a then b else a

/-- The mirror of a robot: the transposition of the two robots. -/
def tau (i : Fin alg.robots) : Fin alg.robots := Equiv.swap a b i

/-- **Phase B**: the frame of robot `a`.  When the robots do not see each other, the move
towards `b`; otherwise a frame that realises the canonical view of `a`. -/
def frameB (c : GConfig alg.colours alg.robots) : Dir → Dir :=
  if 2 < mdist (c a).pos (c b).pos then
    frameFor (alg.rule (viewR2 13 13 c a)).2 (towardDir (c a).pos (c b).pos)
  else canonFrame2R 13 13 c (c a).pos

/-- **The adversary of phase B**: while both robots are blind, opposite frames. -/
def stratB (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) : Dir → Dir :=
  if Blind (c a).pos ∧ Blind (c b).pos then
    (if i = a then frameB alg a b c else fun x => rot 2 (frameB alg a b c x))
  else canonFrame2R 13 13 c (c i).pos

def c1 : ℕ × ℕ := (6, 6)
def c2 : ℕ × ℕ := (6, 7)
def u1 : ℕ × ℕ := (6, 3)
def u2 : ℕ × ℕ := (6, 2)

/-- **The adversary of phase A**: a robot that does not see the other one, on `c₁` or `c₂`
(on `u₁` or `u₂`), is sent to the other node of its pair. -/
def stratA (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) : Dir → Dir :=
  if 2 < mdist (c i).pos (c (other alg a b i)).pos then
    (if (c i).pos = c1 then frameFor (alg.rule (viewR2 13 13 c i)).2 1
    else if (c i).pos = c2 then frameFor (alg.rule (viewR2 13 13 c i)).2 3
    else if (c i).pos = u1 then frameFor (alg.rule (viewR2 13 13 c i)).2 3
    else if (c i).pos = u2 then frameFor (alg.rule (viewR2 13 13 c i)).2 1
    else canonFrame2R 13 13 c (c i).pos)
  else canonFrame2R 13 13 c (c i).pos

variable {alg a b}

lemma tau_invol (i : Fin alg.robots) : tau alg a b (tau alg a b i) = i := Equiv.swap_apply_self _ _ _

lemma tau_a : tau alg a b a = b := Equiv.swap_apply_left _ _
lemma tau_b : tau alg a b b = a := Equiv.swap_apply_right _ _

lemma other_a : other alg a b a = b := by simp [other]
lemma other_b (hab : a ≠ b) : other alg a b b = a := by simp [other, Ne.symm hab]

variable (hab : a ≠ b) (hall : ∀ i, i = a ∨ i = b)
  (hcol1 : ∀ x y : Fin alg.colours, x = y)
include hab hall hcol1

omit hab hcol1 in
/-- The symmetry of a configuration of the two robots, about the sum of their nodes. -/
lemma sym_pos (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) :
    (c (tau alg a b i)).pos.1 + (c i).pos.1 = ((c a).pos.1 + (c b).pos.1, (c a).pos.2 + (c b).pos.2).1 ∧
    (c (tau alg a b i)).pos.2 + (c i).pos.2 = ((c a).pos.1 + (c b).pos.1, (c a).pos.2 + (c b).pos.2).2 := by
  rcases hall i with h | h <;> rw [h]
  · rw [tau_a]; exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩
  · rw [tau_b]; exact ⟨rfl, rfl⟩

omit hab hall in
lemma sym_col (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) :
    (c (tau alg a b i)).col = (c i).col := hcol1 _ _

omit hab in
/-- **The adversary of phase B is admissible.** -/
lemma stratB_ok (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) :
    OkR2 13 13 c i (stratB alg a b c i) := by
  unfold stratB
  split_ifs with hbl hia
  · -- robot `a`
    rw [hia]
    unfold frameB
    split_ifs with hiso
    · refine okR2_of_free 13 13 c _ _ (frameFor_mem _ _) (free_of_iso c _ hbl.1 ?_)
      intro j
      rcases hall j with hj | hj <;> rw [hj]
      · exact Or.inl rfl
      · exact Or.inr (by rw [mdist_comm]; exact hiso)
    · exact canonFrame2R_ok 13 13 c _
  · -- robot `b`
    have hib : i = b := (hall i).resolve_left hia
    rw [hib]
    unfold frameB
    split_ifs with hiso
    · refine okR2_of_free 13 13 c _ _ (rots_rot2 _ (frameFor_mem _ _)) (free_of_iso c _ hbl.2 ?_)
      intro j
      rcases hall j with hj | hj <;> rw [hj]
      · exact Or.inr hiso
      · exact Or.inl rfl
    · have h := ok_opposite c (tau alg a b) tau_invol _ (sym_pos hall c)
        (sym_col hcol1 c) a hbl.1 (by rw [tau_a]; exact hbl.2) _
        (canonFrame2R_ok 13 13 c a)
      rwa [tau_a] at h
  · exact canonFrame2R_ok 13 13 c _

omit hcol1 in
/-- The two robots: the other robot of `i` is at distance more than two, so every robot is on
the node of `i` or at distance more than two. -/
lemma iso_of (c : GConfig alg.colours alg.robots) (i : Fin alg.robots)
    (h : 2 < mdist (c i).pos (c (other alg a b i)).pos) :
    ∀ j, (c j).pos = (c i).pos ∨ 2 < mdist (c j).pos (c i).pos := by
  intro j
  rcases hall i with hi | hi <;> rcases hall j with hj | hj <;> rw [hj] <;> rw [hi] at h ⊢
  · exact Or.inl rfl
  · right; rw [mdist_comm]; rw [other_a] at h; exact h
  · right; rw [mdist_comm]; rw [other_b hab] at h; exact h
  · exact Or.inl rfl

omit hcol1 in
/-- **The adversary of phase A is admissible.** -/
lemma stratA_ok (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) :
    OkR2 13 13 c i (stratA alg a b c i) := by
  unfold stratA
  split_ifs with hiso h1 h2 h3 h4
  · exact okR2_of_free 13 13 c _ _ (frameFor_mem _ _)
      (free_of_iso c _ (by rw [h1]; decide) (iso_of hab hall c i hiso))
  · exact okR2_of_free 13 13 c _ _ (frameFor_mem _ _)
      (free_of_iso c _ (by rw [h2]; decide) (iso_of hab hall c i hiso))
  · exact okR2_of_free 13 13 c _ _ (frameFor_mem _ _)
      (free_of_iso c _ (by rw [h3]; decide) (iso_of hab hall c i hiso))
  · exact okR2_of_free 13 13 c _ _ (frameFor_mem _ _)
      (free_of_iso c _ (by rw [h4]; decide) (iso_of hab hall c i hiso))
  · exact canonFrame2R_ok 13 13 c _
  · exact canonFrame2R_ok 13 13 c _

end Two

/-! ## Phase B: the invariant -/

section PhaseB

variable (alg : GridAlgoR2) (a b : Fin alg.robots)

/-- **The invariant of phase B**: the sum of the nodes of the two robots is `S`, and they are at
distance at most four. -/
def InvB (S : ℕ × ℕ) (c : GConfig alg.colours alg.robots) : Prop :=
  (c a).pos.1 + (c b).pos.1 = S.1 ∧ (c a).pos.2 + (c b).pos.2 = S.2 ∧
    mdist (c a).pos (c b).pos ≤ 4

/-- The sums of the nodes of two robots that see each other with one on the centre pair. -/
def SB (S : ℕ × ℕ) : Prop := 10 ≤ S.1 ∧ S.1 ≤ 14 ∧ 10 ≤ S.2 ∧ S.2 ≤ 16

variable {alg a b}

lemma blind_of_inv (S : ℕ × ℕ) (hS : SB S) (c : GConfig alg.colours alg.robots)
    (h : InvB alg a b S c) : Blind (c a).pos ∧ Blind (c b).pos := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨s1, s2, s3, s4⟩ := hS
  unfold mdist at h3
  unfold Blind
  omega

variable (hab : a ≠ b) (hall : ∀ i, i = a ∨ i = b)
  (hcol1 : ∀ x y : Fin alg.colours, x = y)
include hab hall hcol1

/-- **Phase B keeps the invariant.** -/
lemma stepB_inv (S : ℕ × ℕ) (hS : SB S) (c : GConfig alg.colours alg.robots)
    (h : InvB alg a b S c) : InvB alg a b S (stepR2 alg 13 13 (stratB alg a b c) c) := by
  obtain ⟨hba, hbb⟩ := blind_of_inv S hS c h
  have hview : alg.rule (viewR2 13 13 c b) = alg.rule (viewR2 13 13 c a) := by
    have := view_refl c (tau alg a b) tau_invol _ (sym_pos hall c)
      (sym_col hcol1 c) a hba (by rw [tau_a]; exact hbb)
    rw [tau_a] at this
    rw [this]
  have hsa : stratB alg a b c a = frameB alg a b c := by simp [stratB, hba, hbb]
  have hsb : stratB alg a b c b = fun x => rot 2 (frameB alg a b c x) := by
    simp [stratB, hba, hbb, Ne.symm hab]
  have ea : (stepR2 alg 13 13 (stratB alg a b c) c a).pos =
      movePos (c a).pos (alg.rule (viewR2 13 13 c a)).2 (frameB alg a b c) := by
    show (moveG 13 13 (c a).pos (alg.rule (viewR2 13 13 c a)) (stratB alg a b c a)).pos = _
    rw [hsa, moveG_blind _ hba]
  have eb : (stepR2 alg 13 13 (stratB alg a b c) c b).pos =
      movePos (c b).pos (alg.rule (viewR2 13 13 c a)).2 (fun x => rot 2 (frameB alg a b c x)) := by
    show (moveG 13 13 (c b).pos (alg.rule (viewR2 13 13 c b)) (stratB alg a b c b)).pos = _
    rw [hsb, hview, moveG_blind _ hbb]
  unfold InvB
  rw [ea, eb]
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hiso : 2 < mdist (c a).pos (c b).pos
  · have hf : frameB alg a b c =
        frameFor (alg.rule (viewR2 13 13 c a)).2 (towardDir (c a).pos (c b).pos) := by
      simp [frameB, hiso]
    rw [hf]
    obtain ⟨e1, e2, e3⟩ := toward_move _ _ hba hbb hiso (alg.rule (viewR2 13 13 c a)).2
    omega
  · obtain ⟨e1, e2, e3⟩ := pair_move _ _ hba hbb (alg.rule (viewR2 13 13 c a)).2 (frameB alg a b c)
    omega

end PhaseB

/-! ## Phase A -/

section PhaseA

variable (alg : GridAlgoR2) (a b : Fin alg.robots)

/-- **The end of phase A**: a robot is on the centre pair and the robots see each other. -/
def Good (c : GConfig alg.colours alg.robots) : Prop :=
  ((c a).pos = c1 ∨ (c a).pos = c2 ∨ (c b).pos = c1 ∨ (c b).pos = c2) ∧
    mdist (c a).pos (c b).pos ≤ 2

variable {alg a b}

lemma sb_of_good (c : GConfig alg.colours alg.robots) (h : Good alg a b c) :
    SB ((c a).pos.1 + (c b).pos.1, (c a).pos.2 + (c b).pos.2) := by
  obtain ⟨hc, hd⟩ := h
  unfold mdist at hd
  unfold SB
  simp only [c1, c2, Prod.ext_iff] at hc ⊢
  omega

lemma stratA_c1 (c : GConfig alg.colours alg.robots) (i : Fin alg.robots)
    (hiso : 2 < mdist (c i).pos (c (other alg a b i)).pos) (h : (c i).pos = c1) :
    stratA alg a b c i = frameFor (alg.rule (viewR2 13 13 c i)).2 1 := by
  simp only [stratA, hiso, ite_true]
  simp [h, c1]

lemma stratA_c2 (c : GConfig alg.colours alg.robots) (i : Fin alg.robots)
    (hiso : 2 < mdist (c i).pos (c (other alg a b i)).pos) (h : (c i).pos = c2) :
    stratA alg a b c i = frameFor (alg.rule (viewR2 13 13 c i)).2 3 := by
  simp only [stratA, hiso, ite_true]
  simp [h, c1, c2]

lemma stratA_u1 (c : GConfig alg.colours alg.robots) (i : Fin alg.robots)
    (hiso : 2 < mdist (c i).pos (c (other alg a b i)).pos) (h : (c i).pos = u1) :
    stratA alg a b c i = frameFor (alg.rule (viewR2 13 13 c i)).2 3 := by
  simp only [stratA, hiso, ite_true]
  simp [h, c1, c2, u1]

lemma stratA_u2 (c : GConfig alg.colours alg.robots) (i : Fin alg.robots)
    (hiso : 2 < mdist (c i).pos (c (other alg a b i)).pos) (h : (c i).pos = u2) :
    stratA alg a b c i = frameFor (alg.rule (viewR2 13 13 c i)).2 1 := by
  simp only [stratA, hiso, ite_true]
  simp [h, c1, c2, u1, u2]

/-- A robot on the centre pair that does not see the other robot stays on the centre pair. -/
lemma stepA_c (c : GConfig alg.colours alg.robots) (i : Fin alg.robots)
    (hiso : 2 < mdist (c i).pos (c (other alg a b i)).pos) (h : (c i).pos = c1 ∨ (c i).pos = c2) :
    (stepR2 alg 13 13 (stratA alg a b c) c i).pos = c1 ∨
      (stepR2 alg 13 13 (stratA alg a b c) c i).pos = c2 := by
  show (moveG 13 13 (c i).pos (alg.rule (viewR2 13 13 c i)) (stratA alg a b c i)).pos = _ ∨
    (moveG 13 13 (c i).pos (alg.rule (viewR2 13 13 c i)) (stratA alg a b c i)).pos = _
  rcases h with h | h
  · rw [stratA_c1 c i hiso h, h]
    exact move_from 13 13 c1 c2 1 (by decide) _
  · rw [stratA_c2 c i hiso h, h]
    exact (move_from 13 13 c2 c1 3 (by decide) _).symm

/-- A robot on the pair `u` that does not see the other robot stays on the pair `u`. -/
lemma stepA_u (c : GConfig alg.colours alg.robots) (i : Fin alg.robots)
    (hiso : 2 < mdist (c i).pos (c (other alg a b i)).pos) (h : (c i).pos = u1 ∨ (c i).pos = u2) :
    (stepR2 alg 13 13 (stratA alg a b c) c i).pos = u1 ∨
      (stepR2 alg 13 13 (stratA alg a b c) c i).pos = u2 := by
  show (moveG 13 13 (c i).pos (alg.rule (viewR2 13 13 c i)) (stratA alg a b c i)).pos = _ ∨
    (moveG 13 13 (c i).pos (alg.rule (viewR2 13 13 c i)) (stratA alg a b c i)).pos = _
  rcases h with h | h
  · rw [stratA_u1 c i hiso h, h]
    exact move_from 13 13 u1 u2 3 (by decide) _
  · rw [stratA_u2 c i hiso h, h]
    exact (move_from 13 13 u2 u1 1 (by decide) _).symm

lemma far_cu : ∀ p q : ℕ × ℕ, (p = c1 ∨ p = c2) → (q = u1 ∨ q = u2) → 2 < mdist q p := by
  intro p q hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide

variable (hab : a ≠ b) (hall : ∀ i, i = a ∨ i = b)
include hab hall

lemma other_ne (i : Fin alg.robots) : other alg a b i ≠ i := by
  rcases hall i with h | h <;> rw [h]
  · rw [other_a]; exact Ne.symm hab
  · rw [other_b hab]; exact hab

lemma other_eq (i j : Fin alg.robots) (h : j ≠ i) : other alg a b i = j := by
  rcases hall i with hi | hi <;> rcases hall j with hj | hj
  · exact absurd (hj.trans hi.symm) h
  · rw [hi, hj]; exact other_a
  · rw [hi, hj]; exact other_b hab
  · exact absurd (hj.trans hi.symm) h

lemma good_of_near (c : GConfig alg.colours alg.robots) (i : Fin alg.robots)
    (hc : (c i).pos = c1 ∨ (c i).pos = c2) (hd : ¬ 2 < mdist (c i).pos (c (other alg a b i)).pos) :
    Good alg a b c := by
  rcases hall i with h | h <;> rw [h] at hc hd
  · rw [other_a] at hd
    exact ⟨by tauto, by omega⟩
  · rw [other_b hab, mdist_comm] at hd
    exact ⟨by tauto, by omega⟩

/-- **Phase A fails** if the robots never meet near the centre. -/
lemma phaseA_fails (hng : ∀ t, ¬ Good alg a b (srunR2 alg 13 13 (fun _ => stratA alg a b) t)) :
    ¬ Perpetual 13 13 (srunR2 alg 13 13 (fun _ => stratA alg a b)) := by
  intro hP
  set R := srunR2 alg 13 13 (fun _ => stratA alg a b) with hR
  have hstep : ∀ t, R (t + 1) = stepR2 alg 13 13 (stratA alg a b (R t)) (R t) := fun t => rfl
  obtain ⟨t1, -, j1, hj1⟩ := hP c1 (by decide) 0
  have hC : ∀ s, (R (t1 + s) j1).pos = c1 ∨ (R (t1 + s) j1).pos = c2 := by
    intro s
    induction s with
    | zero => exact Or.inl hj1
    | succ s ih =>
      have hiso : 2 < mdist (R (t1 + s) j1).pos (R (t1 + s) (other alg a b j1)).pos := by
        by_contra hd
        exact hng _ (good_of_near hab hall _ j1 ih hd)
      rw [← add_assoc, hstep]
      exact stepA_c _ j1 hiso ih
  obtain ⟨t2, ht2, j2, hj2⟩ := hP u1 (by decide) t1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht2
  have hne : j2 ≠ j1 := by
    rintro rfl
    rcases hC d with e | e <;> rw [e] at hj2 <;> simp [c1, c2, u1] at hj2
  have ho1 : other alg a b j1 = j2 := other_eq hab hall j1 j2 hne
  have ho2 : other alg a b j2 = j1 := other_eq hab hall j2 j1 (Ne.symm hne)
  have hU : ∀ s, (R (t1 + d + s) j2).pos = u1 ∨ (R (t1 + d + s) j2).pos = u2 := by
    intro s
    induction s with
    | zero => exact Or.inl hj2
    | succ s ih =>
      have hiso : 2 < mdist (R (t1 + d + s) j2).pos (R (t1 + d + s) (other alg a b j2)).pos := by
        rw [ho2]
        have := hC (d + s)
        rw [← add_assoc] at this
        exact far_cu _ _ this ih
      rw [← add_assoc, hstep]
      exact stepA_u _ j2 hiso ih
  obtain ⟨t3, ht3, j, hj⟩ := hP (0, 0) (by decide) (t1 + d)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht3
  by_cases hj1 : j = j1
  · rw [hj1] at hj
    have := hC (d + e)
    rw [← add_assoc] at this
    rcases this with x | x <;> rw [x] at hj <;> simp [c1, c2] at hj
  · have hj2' : j = j2 := by rw [← other_eq hab hall j1 j hj1, ho1]
    rw [hj2'] at hj
    rcases hU e with x | x <;> rw [x] at hj <;> simp [u1, u2] at hj

end PhaseA

/-! ## The theorem -/

/-- **Two robots with one colour do not explore the `13 × 13` grid perpetually** (`φ = 2`,
common chirality; [Bramas2023Chirality], Theorem 2). -/
theorem two_robots_one_colour_fail_R2 (alg : GridAlgoR2) (hr : alg.robots = 2)
    (hk : alg.colours = 1) : ¬ PerpR2 alg 13 13 := by
  rintro ⟨-, hsolve⟩
  let a : Fin alg.robots := ⟨0, by omega⟩
  let b : Fin alg.robots := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hall : ∀ i, i = a ∨ i = b := by
    intro i
    rcases i with ⟨v, hv⟩
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcol1 : ∀ x y : Fin alg.colours, x = y := fun x y => Fin.ext (by omega)
  by_cases hg : ∃ k, Good alg a b (srunR2 alg 13 13 (fun _ => stratA alg a b) k)
  · obtain ⟨k, hgk⟩ := hg
    let T : ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir :=
      fun t c => if t < k then stratA alg a b c else stratB alg a b c
    have hT : ∀ t c i, OkR2 13 13 c i (T t c i) := by
      intro t c i
      by_cases ht : t < k
      · simp only [T, ht, ite_true]; exact stratA_ok hab hall c i
      · simp only [T, ht, ite_false]; exact stratB_ok hall hcol1 c i
    have hP := hsolve _ (admissible_srunR2 alg 13 13 T hT)
    rw [show runR2 alg 13 13 _ = srunR2 alg 13 13 T from funext (runR2_srun alg 13 13 T)] at hP
    have hagree : ∀ t, t ≤ k →
        srunR2 alg 13 13 T t = srunR2 alg 13 13 (fun _ => stratA alg a b) t := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        show stepR2 alg 13 13 (T t (srunR2 alg 13 13 T t)) (srunR2 alg 13 13 T t) =
          stepR2 alg 13 13 (stratA alg a b _) _
        rw [ih (by omega)]
        simp only [T, show t < k by omega, ite_true]
    have hgood : Good alg a b (srunR2 alg 13 13 T k) := by rw [hagree k le_rfl]; exact hgk
    set c0 := srunR2 alg 13 13 T k with hc0
    set S : ℕ × ℕ := ((c0 a).pos.1 + (c0 b).pos.1, (c0 a).pos.2 + (c0 b).pos.2) with hSdef
    have hS : SB S := sb_of_good c0 hgood
    have hinv : ∀ s, InvB alg a b S (srunR2 alg 13 13 T (k + s)) := by
      intro s
      induction s with
      | zero =>
        show InvB alg a b S c0
        exact ⟨rfl, rfl, by have := hgood.2; omega⟩
      | succ s ih =>
        show InvB alg a b S (stepR2 alg 13 13 (T (k + s) (srunR2 alg 13 13 T (k + s)))
          (srunR2 alg 13 13 T (k + s)))
        have hTk : T (k + s) = stratB alg a b := by simp only [T, show ¬ (k + s < k) by omega, ite_false]
        rw [hTk]
        exact stepB_inv hab hall hcol1 S hS _ ih
    obtain ⟨t', ht', j, hj⟩ := hP (0, 0) (by decide) k
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht'
    obtain ⟨hba, hbb⟩ := blind_of_inv S hS _ (hinv s)
    rcases hall j with h | h <;> rw [h] at hj
    · rw [hj] at hba; exact absurd hba.1 (by decide)
    · rw [hj] at hbb; exact absurd hbb.1 (by decide)
  · push Not at hg
    have hP := hsolve _ (admissible_srunR2 alg 13 13 (fun _ => stratA alg a b)
      (fun t c i => stratA_ok hab hall c i))
    rw [show runR2 alg 13 13 _ = srunR2 alg 13 13 (fun _ => stratA alg a b) from
      funext (runR2_srun alg 13 13 _)] at hP
    exact phaseA_fails hab hall hg hP

end MobilityMatters.Theorems.GridPerpetualTwoOneColour

#print axioms MobilityMatters.Theorems.GridPerpetualTwoOneColour.two_robots_one_colour_fail_R2
