module

public import MobilityMatters.Theorems.GridPerpetualTwoColourTableWalk

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# Two robots, two colours, one start for every grid (terminating, FSYNC, `φ = 1`, chirality)

Port of `proof/grid-two-colour-fixed-start.md` (Section 4) to the model
`model_grid_fsync_stop_chirality` (`Assemble/LuminousGridVariants.assembleChirality`).

This file:
* **the rule** `Rw` (the table `tab` of 26 views of Section 4.1 of the report, in the codes of
  `search/grid-two-colour-fixed-start/v3.py`); `Rw_rot4` (kernel): it commutes with the
  rotations, towers included, so the scheduler's rotation never matters;
* **the start** `SStar = ⟨(0,0), 0; (0,1), 1⟩`, the same on every grid, and the algorithm
  `twoColFixed` (two robots, two colours);
* **the glue** to the model: under every admissible scheduler the run of the model is the
  iterate of `nextS` from `SStar` (`runC_iter`); a halting run that occupies every node solves
  terminating exploration (`solvesC_of_halts`);
* **the symmetries**: the quarter turn `sigS` (`nextS_sigma`), the half turn `psiS`, the
  exchange of the robots (`nextS_swap`);
* **tours** and **halting runs** (`Tour`, `Halts`) and their composition;
* **one round, robot by robot**: a robot next to the other robot (`mvR_adj`), a robot that does
  not see the other robot (`mvR_far`), a robot in a tower (`mvR_tow`).

The definitions of the table, the rule, the start and the glue are those of the interface
`search/grid-two-colour-fixed-start/interface.lean`, word for word.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig countG contentG nbhdG GridAlgo
  StartOnGrid)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR viewR stepC runC AdmissibleC moveG
  SolvesC visitedC)
open MobilityMatters.Theorems.GridPerpetualVTwo22 (sig nbr_sig sig_lt)
open MobilityMatters.Theorems.GridPerpetualVOne32 (nb0 nb1 nb2 nb3 nbr_cases ex ex0 ex1 ex2 ex3)
open MobilityMatters.Theorems.GridPerpetualTwoColourTable (Cl cl isR wl ol dn ocOf sideRel cornerOf
  mvMap g4 g4_eta mvMap_rot_comp mvMap_rot0 St toC fc contentG_toC fn nbhdG_toC rots_rot
  moveG_mvMap sigS swap OnG Occ moveG_lt onG_sig sig_inj fc_sig nbr_lt fn_sig rot3_rot1 fc_swap
  onG_swap swap_swap occ_swap psi psi_eq psiS psiS_eq onG_psi psiS_psiS robC e4 gW ex_e4' cl_fc
  nbr_ne nbr_inj' far_of moveG_step moveG_stay)

/-! ## The rule -/

/-- **The table** (`search/grid-two-colour-fixed-start/v3.py`): 26 entries; every other view:
stay, keep the colour.  `(wt, rel, own, oc) ↦ (colour, move code)`: `wt` `0` open, `1` side,
`2` corner; `rel` `0` alone, `1` tower, in the open `2` neighbour, on a side `2` below, `3` left,
`4` right, in a corner `2` on the clockwise neighbour, `3` on the counterclockwise one; move
codes: open `1 … 4` towards the other robot turned by `0 … 3` quarters clockwise, side `1` right,
`2` down, `3` left, corner `1` clockwise, `2` counterclockwise, `0` stay. -/
def tab : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, 0, 0, 0 => some (0, 0)
  | 0, 2, 0, 0 => some (0, 2)
  | 0, 2, 0, 1 => some (0, 2)
  | 0, 2, 1, 0 => some (1, 4)
  | 1, 0, 0, 0 => some (0, 1)
  | 1, 0, 1, 0 => some (1, 3)
  | 1, 1, 0, 1 => some (0, 2)
  | 1, 1, 1, 0 => some (1, 1)
  | 1, 2, 0, 0 => some (0, 1)
  | 1, 2, 1, 0 => some (1, 1)
  | 1, 3, 0, 0 => some (0, 0)
  | 1, 3, 0, 1 => some (0, 1)
  | 1, 3, 1, 0 => some (1, 1)
  | 1, 3, 1, 1 => some (1, 2)
  | 1, 4, 0, 1 => some (1, 1)
  | 1, 4, 1, 0 => some (1, 3)
  | 1, 4, 1, 1 => some (0, 2)
  | 2, 0, 0, 0 => some (1, 2)
  | 2, 0, 1, 0 => some (0, 1)
  | 2, 1, 0, 1 => some (0, 0)
  | 2, 1, 1, 0 => some (1, 0)
  | 2, 2, 0, 0 => some (0, 0)
  | 2, 2, 0, 1 => some (1, 1)
  | 2, 2, 1, 0 => some (1, 0)
  | 2, 3, 1, 0 => some (0, 1)
  | 2, 3, 1, 1 => some (1, 1)
  | _, _, _, _ => none

/-- The action of the table at the view `(wt, rel, own, oc)`, whose frame is anchored at `an`. -/
def act (wt rel : ℕ) (own : Fin 2) (oc : ℕ) (an : Dir) : Fin 2 × Move :=
  match tab wt rel own.val oc with
  | none => (own, .stay)
  | some (c, mv) =>
    (if c = 0 then 0 else 1,
      if mv = 0 then .stay
      else if wt = 0 then (if rel < 2 then .stay else .step (an + dn (mv - 1)))
      else if wt = 1 then .step (an + dn mv)
      else .step (an + dn (mv + 1)))

/-- The colour of the other robot on the robot's own node, if it is there (two robots). -/
def twc (own : Fin 2) : GCell → Option (Fin 2)
  | .wall => none
  | .node l => if l = [2, 0] then some 0 else if l = [0, 2] then some 1
      else if l = [1, 1] then some (if own = 0 then 1 else 0) else none

/-- **The rule** on a neighbourhood, in the frame of the view. -/
def Rw (col : Fin 2) (tow : Option (Fin 2)) (g : Dir → Cl) : Fin 2 × Move :=
  match tow with
  | some oc =>
    match wl g, ol g with
    | [w], [] => act 1 1 col oc.val w
    | [a, b], [] =>
      match cornerOf a b with
      | some w => act 2 1 col oc.val w
      | none => (col, .stay)
    | _, _ => (col, .stay)
  | none =>
    match wl g, ol g with
    | [], [] => act 0 0 col 0 0
    | [], [p] => if g p = .oth then (col, .stay) else act 0 2 col (ocOf (g p)) p
    | [w], [] => act 1 0 col 0 w
    | [w], [p] => if g p = .oth then (col, .stay) else act 1 (sideRel p w) col (ocOf (g p)) w
    | [a, b], [] =>
      match cornerOf a b with
      | some w => act 2 0 col 0 w
      | none => (col, .stay)
    | [a, b], [p] =>
      match cornerOf a b with
      | some w =>
        if g p = .oth then (col, .stay) else act 2 (if p = w + 2 then 2 else 3) col (ocOf (g p)) w
      | none => (col, .stay)
    | _, _ => (col, .stay)

/-- **The rule commutes with the rotations**, towers included (kernel, all cases). -/
lemma Rw_rot4 : ∀ (col : Fin 2) (tow : Option (Fin 2)) (a b c d : Cl) (k : Dir),
    mvMap (rot k) (Rw col tow (fun j => g4 a b c d (rot k j))) = Rw col tow (g4 a b c d) := by
  decide +kernel

lemma Rw_rot (col : Fin 2) (tow : Option (Fin 2)) (g : Dir → Cl) (k : Dir) :
    mvMap (rot k) (Rw col tow (fun j => g (rot k j))) = Rw col tow g := by
  rw [g4_eta g]
  exact Rw_rot4 _ _ _ _ _ _ _

lemma Rw_rot1 (col : Fin 2) (tow : Option (Fin 2)) (g : Dir → Cl) :
    Rw col tow (fun j => g (rot 1 j)) = mvMap (rot 3) (Rw col tow g) := by
  rw [← Rw_rot col tow g 1, mvMap_rot_comp]
  exact (mvMap_rot0 _).symm

/-! ## The step on states, the start, the algorithm -/

/-- The move of a robot on `x` of colour `c` in the state `s`. -/
def mvR (m n : ℕ) (s : St) (x : ℕ × ℕ) (c : Fin 2) : GBot 2 :=
  moveG m n x (Rw c (twc c (fc s x)) (fun d => cl (fn m n s x d))) id

/-- **The step on states.** -/
def nextS (m n : ℕ) (s : St) : St :=
  ⟨(mvR m n s s.p s.a).pos, (mvR m n s s.p s.a).col, (mvR m n s s.q s.b).pos,
    (mvR m n s s.q s.b).col⟩

/-- **The start, the same on every grid**: colour `0` on the north-west corner, colour `1` on
its east neighbour. -/
def SStar : St := ⟨(0, 0), 0, (0, 1), 1⟩

def s0 (_m _n : ℕ) : St := SStar

lemma world_move (m n : ℕ) (pos : ℕ × ℕ) (col : Fin 2) (tow : Option (Fin 2)) (N : Dir → GCell)
    (ρ : Dir → Dir) (hρ : ρ ∈ rots) (hreal : ∀ j, N (ρ j) = canonR N j) :
    moveG m n pos (Rw col tow (fun j => cl (canonR N j))) ρ =
      moveG m n pos (Rw col tow (fun d => cl (N d))) id := by
  have : (fun j => cl (canonR N j)) = fun j => cl (N (ρ j)) := by
    funext j; rw [← hreal j]
  rw [this]
  obtain ⟨k, rfl⟩ := rots_rot hρ
  rw [moveG_mvMap, Rw_rot col tow (fun d => cl (N d)) k]

def wstep (m n : ℕ) (c : GConfig 2 2) : GConfig 2 2 := fun i =>
  moveG m n (c i).pos
    (Rw (c i).col (twc (c i).col (contentG c (c i).pos)) (fun d => cl (nbhdG m n c (c i).pos d))) id

lemma wstep_toC (m n : ℕ) (s : St) : wstep m n (toC s) = toC (nextS m n s) := by
  funext i
  fin_cases i
  · show moveG m n s.p (Rw s.a (twc s.a (contentG (toC s) s.p))
        (fun d => cl (nbhdG m n (toC s) s.p d))) id = _
    rw [contentG_toC, nbhdG_toC]
    rfl
  · show moveG m n s.q (Rw s.b (twc s.b (contentG (toC s) s.q))
        (fun d => cl (nbhdG m n (toC s) s.q d))) id = _
    rw [contentG_toC, nbhdG_toC]
    rfl

/-- **The algorithm**: two robots, two colours, a start that does not depend on the grid. -/
def twoColFixed : GridAlgo where
  robots := 2
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := Rw v.own (twc v.own v.self) (fun j => cl (v.nb j))
  start m n := toC (s0 m n)

lemma stepC_world (m n : ℕ) (σ : Fin twoColFixed.robots → Dir → Dir) (c : GConfig 2 2)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ j, nbhdG m n c (c i).pos (σ i j) = canonR (nbhdG m n c (c i).pos) j) :
    stepC twoColFixed m n σ c = wstep m n c :=
  funext fun i => world_move m n _ _ _ _ _ (hσ i).1 (hσ i).2

/-- **The run is the iterate of `nextS`**, for every admissible scheduler. -/
theorem runC_iter (m n : ℕ) (σ : ℕ → Fin twoColFixed.robots → Dir → Dir)
    (hσ : AdmissibleC twoColFixed m n σ) :
    ∀ t, runC twoColFixed m n σ t = toC ((nextS m n)^[t] (s0 m n)) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hσt := hσ t
    rw [ih] at hσt
    show stepC twoColFixed m n (σ t) (runC twoColFixed m n σ t) = _
    rw [ih, stepC_world m n (σ t) _ hσt, wstep_toC, Function.iterate_succ_apply']

/-- From `s` the run reaches, in `k` rounds, a state that never changes, and every node of `V`
is occupied on the way. -/
def Halts (m n : ℕ) (s : St) (V : ℕ × ℕ → Prop) : Prop :=
  ∃ k, nextS m n ((nextS m n)^[k] s) = (nextS m n)^[k] s ∧
    ∀ v, V v → ∃ i ≤ k, Occ ((nextS m n)^[i] s) v

lemma iter_fixed {m n : ℕ} {u : St} (h : nextS m n u = u) : ∀ j, (nextS m n)^[j] u = u := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, h, ih]

/-- **A halting run that occupies every node solves terminating exploration.** -/
theorem solvesC_of_halts (m n : ℕ) (hon : OnG m n (s0 m n))
    (h : Halts m n (s0 m n) (fun v => v.1 < m ∧ v.2 < n)) : SolvesC twoColFixed m n := by
  obtain ⟨k, hfix, hc⟩ := h
  refine ⟨fun i => ?_, fun σ hσ => ⟨k, fun t ht => ?_, fun u hu => ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hon
    fin_cases i
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  · rw [runC_iter m n σ hσ, runC_iter m n σ hσ, show t = (t - k) + k by omega,
      Function.iterate_add_apply, iter_fixed hfix]
  · obtain ⟨x, y⟩ := u
    have hu' : x < m ∧ y < n := by simpa [allNodes, Finset.mem_product] using hu
    obtain ⟨i, hi, ho⟩ := hc (x, y) hu'
    unfold visitedC
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_image]
    rw [runC_iter m n σ hσ]
    rcases ho with e | e
    · exact ⟨⟨0, by decide⟩, Finset.mem_univ _, e⟩
    · exact ⟨⟨1, by decide⟩, Finset.mem_univ _, e⟩

/-- **The start does not depend on the grid.** -/
theorem start_const (m n : ℕ) : twoColFixed.start m n = toC SStar := rfl

/-! ## The quarter turn, the half turn, the exchange of the robots -/

lemma mvR_sig {A B : ℕ} {s : St} (h : OnG A B s) {x : ℕ × ℕ} (hx1 : x.1 < A) (hx2 : x.2 < B)
    (c : Fin 2) :
    mvR B A (sigS A B s) (sig A B x) c = ⟨sig A B (mvR A B s x c).pos, (mvR A B s x c).col⟩ := by
  unfold mvR
  rw [fc_sig h hx2]
  have hg : (fun d => cl (fn B A (sigS A B s) (sig A B x) d)) =
      fun j => cl (fn A B s x (rot 1 j)) := by
    funext j
    show cl (fn B A (sigS A B s) (sig A B x) j) = cl (fn A B s x (rot 1 j))
    rw [← fn_sig h hx1 hx2 (rot 1 j), rot3_rot1]
  have key : Rw c (twc c (fc s x)) (fun d => cl (fn B A (sigS A B s) (sig A B x) d)) =
      mvMap (rot 3) (Rw c (twc c (fc s x)) (fun d => cl (fn A B s x d))) := by
    rw [hg]; exact Rw_rot1 c _ (fun d => cl (fn A B s x d))
  rw [key]
  generalize Rw c (twc c (fc s x)) (fun d => cl (fn A B s x d)) = t
  obtain ⟨c', mv⟩ := t
  cases mv with
  | stay => rfl
  | step d =>
    simp only [mvMap, moveG, id]
    rw [nbr_sig A B x hx1 hx2]
    cases nbrPos A B x d <;> rfl

/-- **`nextS` commutes with the quarter turn.** -/
theorem nextS_sigma {A B : ℕ} {s : St} (h : OnG A B s) :
    nextS B A (sigS A B s) = sigS A B (nextS A B s) := by
  have h' := h
  obtain ⟨h1, h2, h3, h4⟩ := h'
  unfold nextS sigS
  simp only
  have e1 := mvR_sig h h1 h2 s.a
  have e2 := mvR_sig h h3 h4 s.b
  simp only [sigS] at e1 e2
  rw [e1, e2]

lemma nextS_swap (m n : ℕ) (s : St) : nextS m n (swap s) = swap (nextS m n s) := by
  have hf : fc (swap s) = fc s := funext (fc_swap s)
  have hn : fn m n (swap s) = fn m n s := by
    funext x d; unfold fn; cases nbrPos m n x d <;> simp [hf]
  have hm : mvR m n (swap s) = mvR m n s := by
    funext x c; unfold mvR; rw [hf, hn]
  show nextS m n (swap s) = swap (nextS m n s)
  unfold nextS
  rw [hm]
  rfl

lemma iter_swap (m n k : ℕ) (s : St) : (nextS m n)^[k] (swap s) = swap ((nextS m n)^[k] s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, nextS_swap, ih]

lemma onG_next {m n : ℕ} {s : St} (h : OnG m n s) : OnG m n (nextS m n s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨(moveG_lt h1 h2 _).1, (moveG_lt h1 h2 _).2, (moveG_lt h3 h4 _).1, (moveG_lt h3 h4 _).2⟩

lemma onG_iter {m n : ℕ} {s : St} (h : OnG m n s) (k : ℕ) : OnG m n ((nextS m n)^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact onG_next ih

lemma iter_sigma {A B : ℕ} {s : St} (h : OnG A B s) (k : ℕ) :
    (nextS B A)^[k] (sigS A B s) = sigS A B ((nextS A B)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nextS_sigma (onG_iter h k), Function.iterate_succ_apply']

/-- **`nextS` commutes with the half turn.** -/
theorem nextS_psi {A B : ℕ} {s : St} (h : OnG A B s) :
    nextS A B (psiS A B s) = psiS A B (nextS A B s) := by
  unfold psiS
  rw [nextS_sigma (onG_sig h), nextS_sigma h]

/-! ## Tours

`Tour m n s t V`: from `s`, the run reaches `t` (or `t` with the robots exchanged), and every node
of `V` is occupied on the way. -/

def Tour (m n : ℕ) (s t : St) (V : ℕ × ℕ → Prop) : Prop :=
  ∃ k, ((nextS m n)^[k] s = t ∨ (nextS m n)^[k] s = swap t) ∧
    ∀ v, V v → ∃ i ≤ k, Occ ((nextS m n)^[i] s) v

lemma tour_swap_start {m n : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) :
    Tour m n (swap s) t V := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, ?_, fun v hv' => ?_⟩
  · rw [iter_swap]
    rcases hk with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl rfl
  · obtain ⟨i, hi, ho⟩ := hc v hv'
    exact ⟨i, hi, by rw [iter_swap]; exact occ_swap.mpr ho⟩

lemma tour_swap_end {m n : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) :
    Tour m n s (swap t) V := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, ?_, hc⟩
  rcases hk with e | e
  · exact Or.inr (by rw [e]; rfl)
  · exact Or.inl e

lemma tour_mono {m n : ℕ} {s t : St} {V W : ℕ × ℕ → Prop} (h : Tour m n s t V)
    (hW : ∀ v, W v → V v) : Tour m n s t W := by
  obtain ⟨k, hk, hc⟩ := h
  exact ⟨k, hk, fun v hw => hc v (hW v hw)⟩

lemma tour_trans {m n : ℕ} {s t u : St} {V W : ℕ × ℕ → Prop} (h1 : Tour m n s t V)
    (h2 : Tour m n t u W) : Tour m n s u (fun v => V v ∨ W v) := by
  obtain ⟨k, hk, hc⟩ := h1
  have h2' : Tour m n ((nextS m n)^[k] s) u W := by
    rcases hk with e | e
    · rw [e]; exact h2
    · rw [e]; exact tour_swap_start h2
  obtain ⟨l, hl, hd⟩ := h2'
  refine ⟨l + k, ?_, fun v hvw => ?_⟩
  · rw [Function.iterate_add_apply]; exact hl
  · rcases hvw with hV | hW
    · obtain ⟨i, hi, ho⟩ := hc v hV
      exact ⟨i, by omega, ho⟩
    · obtain ⟨i, hi, ho⟩ := hd v hW
      refine ⟨i + k, by omega, ?_⟩
      rw [Function.iterate_add_apply]; exact ho

lemma tour_refl (m n : ℕ) (s : St) : Tour m n s s (fun v => Occ s v) :=
  ⟨0, Or.inl rfl, fun v hv => ⟨0, le_rfl, hv⟩⟩

lemma tour_cast {m n : ℕ} {s t s' t' : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) (hs : s = s')
    (ht : t = t') : Tour m n s' t' V := by subst hs; subst ht; exact h

/-- A walk through explicit states. -/
lemma tour_walk {m n : ℕ} (st : ℕ → St) (k : ℕ) (h : ∀ i < k, nextS m n (st i) = st (i + 1)) :
    Tour m n (st 0) (st k) (fun v => ∃ i ≤ k, Occ (st i) v) := by
  have hit : ∀ i ≤ k, (nextS m n)^[i] (st 0) = st i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), h i (by omega)]
  refine ⟨k, Or.inl (hit k le_rfl), fun v ⟨i, hi, ho⟩ => ⟨i, hi, ?_⟩⟩
  rw [hit i hi]; exact ho

/-- A walk through explicit states, from an offset. -/
lemma tour_walk' {m n : ℕ} (st : ℕ → St) (a k : ℕ)
    (h : ∀ i, a ≤ i → i < k → nextS m n (st i) = st (i + 1)) (hak : a ≤ k) :
    Tour m n (st a) (st k) (fun v => ∃ i, a ≤ i ∧ i ≤ k ∧ Occ (st i) v) := by
  have := tour_walk (m := m) (n := n) (fun i => st (a + i)) (k - a) (fun i hi => by
    have := h (a + i) (by omega) (by omega)
    rw [this]; rfl)
  simp only [Nat.add_zero, show a + (k - a) = k by omega] at this
  refine tour_mono this (fun v ⟨i, h1, h2, h3⟩ => ⟨i - a, by omega, ?_⟩)
  rw [show a + (i - a) = i by omega]; exact h3

/-- One step. -/
lemma tour_step {m n : ℕ} {s t : St} (h : nextS m n s = t) :
    Tour m n s t (fun v => Occ s v ∨ Occ t v) := by
  refine ⟨1, Or.inl h, fun v hv => ?_⟩
  rcases hv with hv | hv
  · exact ⟨0, by omega, hv⟩
  · exact ⟨1, le_rfl, by rw [Function.iterate_one, h]; exact hv⟩

/-- **Tours are carried by the quarter turn.** -/
theorem tour_sigma {A B : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (hs : OnG A B s) (h : Tour A B s t V) :
    Tour B A (sigS A B s) (sigS A B t) (fun v => ∃ u, V u ∧ sig A B u = v) := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, ?_, fun v ⟨u, hu, hvu⟩ => ?_⟩
  · rw [iter_sigma hs k]
    rcases hk with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨i, hi, ho⟩ := hc u hu
    refine ⟨i, hi, ?_⟩
    rw [iter_sigma hs i, ← hvu]
    rcases ho with e | e
    · left; show sig A B _ = _; rw [e]
    · right; show sig A B _ = _; rw [e]

/-- **Tours are carried by the half turn.** -/
theorem tour_psi {A B : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (hs : OnG A B s) (h : Tour A B s t V) :
    Tour A B (psiS A B s) (psiS A B t) (fun v => ∃ u, V u ∧ psi A B u = v) := by
  have h2 := tour_sigma (onG_sig hs) (tour_sigma hs h)
  refine tour_mono h2 (fun v ⟨u, hu, hv⟩ => ⟨sig A B u, ⟨u, hu, rfl⟩, hv⟩)

/-! ## Halting runs -/

lemma halts_mono {m n : ℕ} {s : St} {V W : ℕ × ℕ → Prop} (h : Halts m n s V)
    (hW : ∀ v, W v → V v) : Halts m n s W := by
  obtain ⟨k, hk, hc⟩ := h
  exact ⟨k, hk, fun v hw => hc v (hW v hw)⟩

lemma halts_swap {m n : ℕ} {s : St} {V : ℕ × ℕ → Prop} (h : Halts m n s V) :
    Halts m n (swap s) V := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, ?_, fun v hv => ?_⟩
  · rw [iter_swap, nextS_swap, hk]
  · obtain ⟨i, hi, ho⟩ := hc v hv
    exact ⟨i, hi, by rw [iter_swap]; exact occ_swap.mpr ho⟩

/-- A tour followed by a halting run. -/
lemma halts_of_tour {m n : ℕ} {s t : St} {V W : ℕ × ℕ → Prop} (h1 : Tour m n s t V)
    (h2 : Halts m n t W) : Halts m n s (fun v => V v ∨ W v) := by
  obtain ⟨k, hk, hc⟩ := h1
  have h2' : Halts m n ((nextS m n)^[k] s) W := by
    rcases hk with e | e
    · rw [e]; exact h2
    · rw [e]; exact halts_swap h2
  obtain ⟨l, hl, hd⟩ := h2'
  refine ⟨l + k, ?_, fun v hvw => ?_⟩
  · rw [Function.iterate_add_apply]; exact hl
  · rcases hvw with hV | hW
    · obtain ⟨i, hi, ho⟩ := hc v hV
      exact ⟨i, by omega, ho⟩
    · obtain ⟨i, hi, ho⟩ := hd v hW
      refine ⟨i + k, by omega, ?_⟩
      rw [Function.iterate_add_apply]; exact ho

/-- A tour into a state that never changes. -/
lemma halts_of_fixed {m n : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (h1 : Tour m n s t V)
    (h2 : nextS m n t = t) : Halts m n s V := by
  obtain ⟨k, hk, hc⟩ := h1
  refine ⟨k, ?_, hc⟩
  rcases hk with e | e
  · rw [e, h2]
  · rw [e, nextS_swap, h2]

/-- **Halting runs are carried by the quarter turn.** -/
theorem halts_sigma {A B : ℕ} {s : St} {V : ℕ × ℕ → Prop} (hs : OnG A B s) (h : Halts A B s V) :
    Halts B A (sigS A B s) (fun v => ∃ u, V u ∧ sig A B u = v) := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, ?_, fun v ⟨u, hu, hvu⟩ => ?_⟩
  · rw [iter_sigma hs k, nextS_sigma (onG_iter hs k), hk]
  · obtain ⟨i, hi, ho⟩ := hc u hu
    refine ⟨i, hi, ?_⟩
    rw [iter_sigma hs i, ← hvu]
    rcases ho with e | e
    · left; show sig A B _ = _; rw [e]
    · right; show sig A B _ = _; rw [e]

/-- **Halting runs are carried by the half turn.** -/
theorem halts_psi {A B : ℕ} {s : St} {V : ℕ × ℕ → Prop} (hs : OnG A B s) (h : Halts A B s V) :
    Halts A B (psiS A B s) (fun v => ∃ u, V u ∧ psi A B u = v) := by
  have h2 := halts_sigma (onG_sig hs) (halts_sigma hs h)
  exact halts_mono h2 (fun v ⟨u, hu, hv⟩ => ⟨sig A B u, ⟨u, hu, rfl⟩, hv⟩)

/-! ## One round, robot by robot -/

lemma twc_one {s : St} {x y : ℕ × ℕ} (hs : (s.p = x ∧ s.q = y) ∨ (s.q = x ∧ s.p = y))
    (hxy : x ≠ y) (c : Fin 2) : twc c (fc s x) = none := by
  obtain ⟨p, a, q, b⟩ := s
  simp only at hs
  unfold fc twc
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [hxy, Ne.symm hxy]

/-- The robot on `x` (colour `c`) sees the other robot (colour `cb`) on its neighbour `y` in the
direction `d0`. -/
lemma mvR_adj {m n : ℕ} {s : St} {x y : ℕ × ℕ} {c cb c' : Fin 2} {d0 : Dir} {e : Dir → Bool}
    {mv : Move}
    (hs : (s.p = x ∧ s.q = y ∧ s.b = cb) ∨ (s.q = x ∧ s.p = y ∧ s.a = cb))
    (hy : nbrPos m n x d0 = some y) (he : ex m n x = e)
    (hR : Rw c none (gW e (some d0) cb) = (c', mv)) :
    mvR m n s x c = moveG m n x (c', mv) id := by
  have hxy : x ≠ y := fun h => nbr_ne hy h.symm
  unfold mvR
  have htw : twc c (fc s x) = none := by
    apply twc_one (y := y) _ hxy
    rcases hs with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hg : (fun d => cl (fn m n s x d)) = gW e (some d0) cb := by
    funext d
    unfold fn gW
    rw [← he]
    cases hz : nbrPos m n x d with
    | none =>
      have : ¬ (some d0 = some d) := by
        intro h; simp only [Option.some.injEq] at h; subst h; rw [hy] at hz; cases hz
      simp [this, ex, hz, cl]
    | some z =>
      simp only
      rw [cl_fc hs (nbr_ne hz) hxy]
      by_cases hzy : z = y
      · subst hzy
        have : d0 = d := nbr_inj' hy hz
        simp [this]
      · have : ¬ (some d0 = some d) := by
          intro h; simp only [Option.some.injEq] at h; subst h; rw [hy] at hz
          exact hzy (Option.some.inj hz).symm
        simp [this, hzy, ex, hz]
  rw [htw, hg, hR]

/-- The robot on `x` (colour `c`) does not see the other robot. -/
lemma mvR_far {m n : ℕ} {s : St} {x y : ℕ × ℕ} {c cb c' : Fin 2} {e : Dir → Bool} {mv : Move}
    (hs : (s.p = x ∧ s.q = y ∧ s.b = cb) ∨ (s.q = x ∧ s.p = y ∧ s.a = cb)) (hxy : x ≠ y)
    (hfar : ∀ d, nbrPos m n x d ≠ some y) (he : ex m n x = e)
    (hR : Rw c none (gW e none 0) = (c', mv)) :
    mvR m n s x c = moveG m n x (c', mv) id := by
  have hR' : Rw c none (gW e none cb) = (c', mv) := by
    rw [← hR]; congr 1
  clear hR
  unfold mvR
  have htw : twc c (fc s x) = none := by
    apply twc_one (y := y) _ hxy
    rcases hs with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hg : (fun d => cl (fn m n s x d)) = gW e none cb := by
    funext d
    unfold fn gW
    rw [← he]
    cases hz : nbrPos m n x d with
    | none => simp [ex, hz, cl]
    | some z =>
      simp only
      rw [cl_fc hs (nbr_ne hz) hxy]
      have hzy : z ≠ y := fun h' => hfar d (by rw [hz, h'])
      simp [hzy, ex, hz]
  rw [htw, hg, hR']

/-- Both robots on `x`: what the robot of colour `c` sees on its own node. -/
lemma twc_tow {s : St} {x : ℕ × ℕ} {c cb : Fin 2}
    (hs : s.p = x ∧ s.q = x ∧ ((s.a = c ∧ s.b = cb) ∨ (s.b = c ∧ s.a = cb))) :
    twc c (fc s x) = some cb := by
  obtain ⟨p, a, q, b⟩ := s
  simp only at hs
  obtain ⟨rfl, rfl, h⟩ := hs
  unfold fc twc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases cb <;> simp at h ⊢

lemma cl_fc_tow {s : St} {x z : ℕ × ℕ} (hs : s.p = x ∧ s.q = x) (hzx : z ≠ x) :
    cl (fc s z) = .emp := by
  obtain ⟨p, a, q, b⟩ := s
  simp only at hs
  obtain ⟨rfl, rfl⟩ := hs
  unfold fc cl
  simp [hzx, Ne.symm hzx]

/-- The robot on `x` (colour `c`) is in a tower with the other robot (colour `cb`). -/
lemma mvR_tow {m n : ℕ} {s : St} {x : ℕ × ℕ} {c cb c' : Fin 2} {e : Dir → Bool} {mv : Move}
    (hs : s.p = x ∧ s.q = x ∧ ((s.a = c ∧ s.b = cb) ∨ (s.b = c ∧ s.a = cb)))
    (he : ex m n x = e) (hR : Rw c (some cb) (gW e none 0) = (c', mv)) :
    mvR m n s x c = moveG m n x (c', mv) id := by
  unfold mvR
  rw [twc_tow hs]
  have hg : (fun d => cl (fn m n s x d)) = gW e none 0 := by
    funext d
    unfold fn gW
    rw [← he]
    cases hz : nbrPos m n x d with
    | none => simp [ex, hz, cl]
    | some z =>
      simp only
      rw [cl_fc_tow ⟨hs.1, hs.2.1⟩ (nbr_ne hz)]
      simp [ex, hz]
  rw [hg, hR]

lemma nextS_mk {m n : ℕ} {x y x' y' : ℕ × ℕ} {a b a' b' : Fin 2}
    (h0 : mvR m n ⟨x, a, y, b⟩ x a = ⟨x', a'⟩) (h1 : mvR m n ⟨x, a, y, b⟩ y b = ⟨y', b'⟩) :
    nextS m n ⟨x, a, y, b⟩ = ⟨x', a', y', b'⟩ := by
  unfold nextS
  simp only
  rw [h0, h1]

end MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed
