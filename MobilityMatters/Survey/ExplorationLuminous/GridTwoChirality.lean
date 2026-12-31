module

public import MobilityMatters.Assemble.LuminousGridVariants

@[expose] public section

/-! Source rule table of Nagahama, Ooshita and Inoue, Algorithm 3.
The sweep and correctness proof are not yet supplied. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot Move)
open MobilityMatters.Assemble.LuminousGrid (GCell GView GridAlgo)
open MobilityMatters.Assemble.LuminousGridVariants (rots)

def g : Fin 3 := 0
def w : Fin 3 := 1
def b : Fin 3 := 2

def empty : GCell := .node [0, 0, 0]
def green : GCell := .node [1, 0, 0]
def white : GCell := .node [0, 1, 0]
def blue : GCell := .node [0, 0, 1]

def vacant (c : GCell) : Bool := c == empty || c == .wall

/-- Rules R1–R10 in the source's view orientation. -/
def sourceRule (v : GView 3) : Option (Fin 3 × Move) := Id.run do
  let N := v.nb 0
  let E := v.nb 1
  let S := v.nb 2
  let W := v.nb 3
  if v.own == w && v.self == white && vacant N && E == empty && vacant S && W == green then
    return some (w, .step 1)
  if v.own == g && v.self == green && vacant N && E == white && vacant S && vacant W then
    return some (g, .step 1)
  if v.own == w && v.self == white && vacant N && E == .wall && S == empty && W == green then
    return some (g, .step 2)
  if v.own == g && v.self == green && N == green && E == .wall && vacant S && W == empty then
    return some (b, .step 3)
  if v.own == g && v.self == green && vacant N && E == .wall && S == green && W == empty then
    return some (g, .step 2)
  if v.own == b && v.self == blue && N == empty && E == green && vacant S && W == empty then
    return some (b, .step 3)
  if v.own == g && v.self == green && N == empty && vacant E && vacant S && W == blue then
    return some (g, .step 3)
  if v.own == b && v.self == blue && N == empty && E == green && S == empty && W == .wall then
    return some (b, .step 2)
  if v.own == b && v.self == blue && N == green && E == empty && vacant S && W == .wall then
    return some (w, .step 1)
  if v.own == g && v.self == green && vacant N && E == empty && S == blue && W == .wall then
    return some (g, .step 2)
  return none

/-- Search the four rotations of the canonical view, returning the action in that view. -/
def sourceOnRotations (v : GView 3) : List (Dir → Dir) → Option (Fin 3 × Move)
  | [] => none
  | ρ :: rest =>
    match sourceRule ⟨v.own, v.self, fun d => v.nb (ρ d)⟩ with
    | none => sourceOnRotations v rest
    | some (c, .stay) => some (c, .stay)
    | some (c, .step d) => some (c, .step (ρ d))

def rule (v : GView 3) : Fin 3 × Move :=
  (sourceOnRotations v rots).getD (v.own, .stay)

/-- The corner start is rotated for the grids whose second dimension is two. -/
def algorithm : GridAlgo where
  robots := 2
  colours := 3
  robots_pos := by decide
  colours_pos := by decide
  rule := rule
  start m n := fun i =>
    if n = 2 ∧ 3 ≤ m then
      if i = 0 then ⟨(0, 1), g⟩ else ⟨(1, 1), w⟩
    else if i = 0 then ⟨(0, 0), g⟩ else ⟨(0, 1), w⟩

/-- Every designated start in the admitted grid range is on the grid. -/
theorem start_on_grid (m n : ℕ)
    (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    MobilityMatters.Assemble.LuminousGrid.StartOnGrid algorithm m n := by
  intro i
  fin_cases i <;> simp only [algorithm, MobilityMatters.Assemble.LuminousGrid.StartOnGrid]
  all_goals split_ifs <;> simp_all <;> omega

/-! ## Sound finite check of the source-rule correspondence

`sourceCase_complete` proves that every view on which a source rule fires is
one of these finitely many cases. The finite check then compares the original
match with every rotated match, including geometrically impossible views.
`canonical_correspondence` carries that equality through the actual first-match
search and every canonical frame selected by the scheduler. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def alt (x : Bool) : GCell := if x then empty else .wall

def sourceCase (r : Fin 10) (x y z : Bool) : GView 3 :=
  match r.val with
  | 0 => ⟨w, white, ![alt x, empty, alt y, green]⟩
  | 1 => ⟨g, green, ![alt x, white, alt y, alt z]⟩
  | 2 => ⟨w, white, ![alt x, .wall, empty, green]⟩
  | 3 => ⟨g, green, ![green, .wall, alt x, empty]⟩
  | 4 => ⟨g, green, ![alt x, .wall, green, empty]⟩
  | 5 => ⟨b, blue, ![empty, green, alt x, empty]⟩
  | 6 => ⟨g, green, ![empty, alt x, alt y, blue]⟩
  | 7 => ⟨b, blue, ![empty, green, empty, .wall]⟩
  | 8 => ⟨b, blue, ![green, empty, alt x, .wall]⟩
  | _ => ⟨g, green, ![alt x, empty, blue, .wall]⟩

def compatible (v : GView 3) (k : Dir) : Prop :=
  match sourceRule v, sourceRule ⟨v.own, v.self, fun j => v.nb (rot k j)⟩ with
  | some (c, .step d), some (c', .step d') => c = c' ∧ d = rot k d'
  | some _, some _ => False
  | _, _ => True

instance (v : GView 3) (k : Dir) : Decidable (compatible v k) := by
  unfold compatible
  split <;> infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma sourceCase_compatible (r : Fin 10) (x y z : Bool) (k : Dir) :
    compatible (sourceCase r x y z) k := by
  fin_cases r <;> cases x <;> cases y <;> cases z <;> fin_cases k <;> decide +kernel

lemma alt_of_vacant {c : GCell} (h : c = empty ∨ c = .wall) : c = alt (c == empty) := by
  rcases h with rfl | rfl <;> decide

lemma view_extensional (v u : GView 3) (h1 : v.own = u.own) (h2 : v.self = u.self)
    (h3 : ∀ d, v.nb d = u.nb d) : v = u := by
  cases v with
  | mk vo vs vn =>
    cases u with
    | mk uo us un =>
      dsimp only at *
      cases h1
      cases h2
      congr 1
      funext d
      exact h3 d

lemma sourceCase_complete (v : GView 3) (a : Fin 3 × Move)
    (ha : sourceRule v = some a) : ∃ r x y z, v = sourceCase r x y z := by
  unfold sourceRule at ha
  dsimp only [Id.run, pure] at ha
  split_ifs at ha with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  all_goals simp only [vacant, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at *
  all_goals try contradiction
  · rcases h1 with ⟨⟨⟨⟨⟨ho, hs⟩, h0⟩, he⟩, h2⟩, h3⟩
    refine ⟨0, (v.nb 0 == empty), (v.nb 2 == empty), false, view_extensional _ _ ?_ ?_ ?_⟩
    · exact ho
    · exact hs
    · intro d
      fin_cases d <;> simp only [sourceCase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> first | assumption | apply alt_of_vacant; assumption
  · rcases h2 with ⟨⟨⟨⟨⟨ho, hs⟩, h0⟩, he⟩, h2⟩, h3⟩
    refine ⟨1, (v.nb 0 == empty), (v.nb 2 == empty), (v.nb 3 == empty), view_extensional _ _ ?_ ?_ ?_⟩
    · exact ho
    · exact hs
    · intro d
      fin_cases d <;> simp only [sourceCase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> first | assumption | apply alt_of_vacant; assumption
  · rcases h3 with ⟨⟨⟨⟨⟨ho, hs⟩, h0⟩, he⟩, h2⟩, h3⟩
    refine ⟨2, (v.nb 0 == empty), false, false, view_extensional _ _ ?_ ?_ ?_⟩
    · exact ho
    · exact hs
    · intro d
      fin_cases d <;> simp only [sourceCase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> first | assumption | apply alt_of_vacant; assumption
  · rcases h4 with ⟨⟨⟨⟨⟨ho, hs⟩, h0⟩, he⟩, h2⟩, h3⟩
    refine ⟨3, (v.nb 2 == empty), false, false, view_extensional _ _ ?_ ?_ ?_⟩
    · exact ho
    · exact hs
    · intro d
      fin_cases d <;> simp only [sourceCase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> first | assumption | apply alt_of_vacant; assumption
  · rcases h5 with ⟨⟨⟨⟨⟨ho, hs⟩, h0⟩, he⟩, h2⟩, h3⟩
    refine ⟨4, (v.nb 0 == empty), false, false, view_extensional _ _ ?_ ?_ ?_⟩
    · exact ho
    · exact hs
    · intro d
      fin_cases d <;> simp only [sourceCase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> first | assumption | apply alt_of_vacant; assumption
  · rcases h6 with ⟨⟨⟨⟨⟨ho, hs⟩, h0⟩, he⟩, h2⟩, h3⟩
    refine ⟨5, (v.nb 2 == empty), false, false, view_extensional _ _ ?_ ?_ ?_⟩
    · exact ho
    · exact hs
    · intro d
      fin_cases d <;> simp only [sourceCase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> first | assumption | apply alt_of_vacant; assumption
  · rcases h7 with ⟨⟨⟨⟨⟨ho, hs⟩, h0⟩, he⟩, h2⟩, h3⟩
    refine ⟨6, (v.nb 1 == empty), (v.nb 2 == empty), false, view_extensional _ _ ?_ ?_ ?_⟩
    · exact ho
    · exact hs
    · intro d
      fin_cases d <;> simp only [sourceCase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> first | assumption | apply alt_of_vacant; assumption
  · rcases h8 with ⟨⟨⟨⟨⟨ho, hs⟩, h0⟩, he⟩, h2⟩, h3⟩
    refine ⟨7, false, false, false, view_extensional _ _ ?_ ?_ ?_⟩
    · exact ho
    · exact hs
    · intro d
      fin_cases d <;> simp only [sourceCase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> first | assumption | apply alt_of_vacant; assumption
  · rcases h9 with ⟨⟨⟨⟨⟨ho, hs⟩, h0⟩, he⟩, h2⟩, h3⟩
    refine ⟨8, (v.nb 2 == empty), false, false, view_extensional _ _ ?_ ?_ ?_⟩
    · exact ho
    · exact hs
    · intro d
      fin_cases d <;> simp only [sourceCase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> first | assumption | apply alt_of_vacant; assumption
  · rcases h10 with ⟨⟨⟨⟨⟨ho, hs⟩, h0⟩, he⟩, h2⟩, h3⟩
    refine ⟨9, (v.nb 0 == empty), false, false, view_extensional _ _ ?_ ?_ ?_⟩
    · exact ho
    · exact hs
    · intro d
      fin_cases d <;> simp only [sourceCase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> first | assumption | apply alt_of_vacant; assumption

lemma source_compatible (v : GView 3) (k : Dir) : compatible v k := by
  cases h : sourceRule v with
  | none => simp [compatible, h]
  | some a =>
    obtain ⟨r, x, y, z, rfl⟩ := sourceCase_complete v a h
    exact sourceCase_compatible r x y z k

lemma rotation_factor (k l : Dir) : ∃ j : Dir, ∀ d : Dir, rot k (rot j d) = rot l d := by
  fin_cases k <;> fin_cases l <;> decide +kernel

lemma source_rotations_coherent (v : GView 3) (k l : Dir) (c c' : Fin 3) (d d' : Dir)
    (hk : sourceRule ⟨v.own, v.self, fun j => v.nb (rot k j)⟩ = some (c, .step d))
    (hl : sourceRule ⟨v.own, v.self, fun j => v.nb (rot l j)⟩ = some (c', .step d')) :
    c = c' ∧ rot k d = rot l d' := by
  obtain ⟨j, hj⟩ := rotation_factor k l
  have hc := source_compatible ⟨v.own, v.self, fun t => v.nb (rot k t)⟩ j
  have heq : (fun t => v.nb (rot k (rot j t))) = (fun t => v.nb (rot l t)) := by
    funext t; rw [hj t]
  simp only [compatible, hk, heq, hl] at hc
  refine ⟨hc.1, ?_⟩
  rw [hc.2, hj]

lemma sourceRule_not_stay (v : GView 3) (c : Fin 3) :
    sourceRule v ≠ some (c, .stay) := by
  unfold sourceRule
  dsimp only [Id.run, pure]
  split_ifs <;> simp

lemma rotation_of_mem (ρ : Dir → Dir) (hρ : ρ ∈ MobilityMatters.Assemble.LuminousGridVariants.rots) :
    ∃ k : Dir, ρ = rot k := by
  simp only [MobilityMatters.Assemble.LuminousGridVariants.rots, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

lemma search_matches (v : GView 3) (k : Dir) (c : Fin 3) (d : Dir)
    (hk : sourceRule ⟨v.own, v.self, fun j => v.nb (rot k j)⟩ = some (c, .step d))
    (l : List (Dir → Dir))
    (hl : ∀ ρ ∈ l, ρ ∈ MobilityMatters.Assemble.LuminousGridVariants.rots)
    (hmem : rot k ∈ l) : sourceOnRotations v l = some (c, .step (rot k d)) := by
  induction l with
  | nil => simp at hmem
  | cons ρ rest ih =>
    have hρ := hl ρ (by simp)
    obtain ⟨j, rfl⟩ := rotation_of_mem ρ hρ
    unfold sourceOnRotations
    cases h : sourceRule ⟨v.own, v.self, fun t => v.nb (rot j t)⟩ with
    | none =>
      simp only [h]
      apply ih
      · intro σ hσ; exact hl σ (by simp [hσ])
      · simp only [List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · rw [heq] at hk; rw [hk] at h; contradiction
        · exact hmem
    | some a =>
      obtain ⟨c', mv⟩ := a
      cases mv with
      | stay => exact False.elim (sourceRule_not_stay _ _ h)
      | step d' =>
        simp only [h]
        obtain ⟨rfl, hd⟩ := source_rotations_coherent v j k c' c d' d h hk
        rw [hd]

lemma rot_mem (k : Dir) : rot k ∈ MobilityMatters.Assemble.LuminousGridVariants.rots := by
  fin_cases k <;> simp [MobilityMatters.Assemble.LuminousGridVariants.rots]

lemma rule_matches (v : GView 3) (k : Dir) (c : Fin 3) (d : Dir)
    (hk : sourceRule ⟨v.own, v.self, fun j => v.nb (rot k j)⟩ = some (c, .step d)) :
    rule v = (c, .step (rot k d)) := by
  unfold rule
  rw [search_matches v k c d hk _ (by intro ρ hρ; exact hρ) (rot_mem k)]
  rfl

lemma canonical_correspondence (v : GView 3) (σ : Dir → Dir)
    (hσ : σ ∈ MobilityMatters.Assemble.LuminousGridVariants.rots)
    (hcan : ∀ j, v.nb (σ j) = MobilityMatters.Assemble.LuminousGridVariants.canonR v.nb j)
    (k : Dir) (c : Fin 3) (d : Dir)
    (hk : sourceRule ⟨v.own, v.self, fun j => v.nb (rot k j)⟩ = some (c, .step d)) :
    ∃ q : Dir,
      rule ⟨v.own, v.self, MobilityMatters.Assemble.LuminousGridVariants.canonR v.nb⟩ =
        (c, .step q) ∧ σ q = rot k d := by
  obtain ⟨i, rfl⟩ := rotation_of_mem σ hσ
  obtain ⟨j, hj⟩ := rotation_factor i k
  refine ⟨rot j d, ?_, hj d⟩
  apply rule_matches _ j c d
  have heq : (fun t => MobilityMatters.Assemble.LuminousGridVariants.canonR v.nb (rot j t)) =
      (fun t => v.nb (rot k t)) := by
    funext t
    rw [← hcan, hj]
  simpa only [heq] using hk

/-! ## The rule on configurations and terminal towers -/

open MobilityMatters.Assemble.LuminousGrid (contentG nbhdG countG)
open MobilityMatters.Assemble.LuminousGridVariants (canonR viewR stepC moveG)

lemma source_not_single (v : GView 3) (hg : v.self ≠ green) (hw : v.self ≠ white)
    (hb : v.self ≠ blue) : sourceRule v = none := by
  unfold sourceRule
  dsimp only [Id.run, pure]
  simp [beq_iff_eq, hg, hw, hb]

lemma rule_not_single (v : GView 3) (hg : v.self ≠ green) (hw : v.self ≠ white)
    (hb : v.self ≠ blue) : rule v = (v.own, .stay) := by
  have hs : ∀ ρ : Dir → Dir, sourceRule ⟨v.own, v.self, fun d => v.nb (ρ d)⟩ = none :=
    fun ρ => source_not_single _ hg hw hb
  simp [rule, sourceOnRotations, rots, hs]

lemma stepC_source (m n : ℕ) (conf : MobilityMatters.Assemble.LuminousGrid.GConfig 3 2) (i : Fin 2) (σ : Fin 2 → Dir → Dir)
    (hσ : σ i ∈ rots)
    (hcan : ∀ j, nbhdG m n conf (conf i).pos (σ i j) = canonR (nbhdG m n conf (conf i).pos) j)
    (k : Dir) (c : Fin 3) (d : Dir)
    (hk : sourceRule ⟨(conf i).col, contentG conf (conf i).pos,
      fun j => nbhdG m n conf (conf i).pos (rot k j)⟩ = some (c, .step d)) :
    stepC algorithm m n σ conf i = moveG m n (conf i).pos (c, .step (rot k d)) id := by
  obtain ⟨q, hq, hd⟩ := canonical_correspondence
    ⟨(conf i).col, contentG conf (conf i).pos, nbhdG m n conf (conf i).pos⟩
    (σ i) hσ hcan k c d hk
  change moveG m n (conf i).pos (rule (viewR m n conf i)) (σ i) = _
  change moveG m n (conf i).pos (rule ⟨(conf i).col, contentG conf (conf i).pos,
    canonR (nbhdG m n conf (conf i).pos)⟩) (σ i) = _
  rw [hq]
  simp [moveG, hd]

lemma tower_contents (conf : MobilityMatters.Assemble.LuminousGrid.GConfig 3 2) (h : (conf 0).pos = (conf 1).pos) :
    ∀ i : Fin 2, contentG conf (conf i).pos ≠ green ∧
      contentG conf (conf i).pos ≠ white ∧ contentG conf (conf i).pos ≠ blue := by
  intro i
  generalize hc0 : (conf 0).col = c0
  generalize hc1 : (conf 1).col = c1
  fin_cases i <;> fin_cases c0 <;> fin_cases c1 <;>
    simp only [contentG, countG, List.ofFn_succ, List.ofFn_zero, Finset.card_filter,
      Fin.sum_univ_two] <;>
    simp [green, white, blue, h, hc0, hc1]

lemma tower_step (m n : ℕ) (conf : MobilityMatters.Assemble.LuminousGrid.GConfig 3 2) (σ : Fin 2 → Dir → Dir)
    (h : (conf 0).pos = (conf 1).pos) : stepC algorithm m n σ conf = conf := by
  funext i
  obtain ⟨hg, hw, hb⟩ := tower_contents conf h i
  have hr := rule_not_single (viewR m n conf i) hg hw hb
  change moveG m n (conf i).pos (rule (viewR m n conf i)) (σ i) = conf i
  rw [hr]
  change (⟨(conf i).pos, (conf i).col⟩ : MobilityMatters.Assemble.LuminousGrid.GBot 3) = conf i
  cases conf i
  rfl

lemma tower_permanent (m n : ℕ) (σ : ℕ → Fin 2 → Dir → Dir) (t : ℕ)
    (h : (MobilityMatters.Assemble.LuminousGridVariants.runC algorithm m n σ t (show Fin algorithm.robots from (0 : Fin 2))).pos =
      (MobilityMatters.Assemble.LuminousGridVariants.runC algorithm m n σ t (show Fin algorithm.robots from (1 : Fin 2))).pos) :
    ∀ s, MobilityMatters.Assemble.LuminousGridVariants.runC algorithm m n σ (t + s) =
      MobilityMatters.Assemble.LuminousGridVariants.runC algorithm m n σ t := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.add_succ]
    change stepC algorithm m n (σ (t + s))
      (MobilityMatters.Assemble.LuminousGridVariants.runC algorithm m n σ (t + s)) = _
    rw [ih]
    exact tower_step m n _ _ h

/-! ## Eastward sweep: one arbitrary scheduler round -/

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (nbrPos)
open MobilityMatters.Assemble.LuminousGrid (GConfig)
set_option linter.unusedVariables false

def eastPair (r j : ℕ) : GConfig 3 2 := fun i =>
  if i = 0 then ⟨(r,j), g⟩ else ⟨(r,j+1), w⟩

lemma eastPair_content (r j : ℕ) (p : ℕ × ℕ) :
    contentG (eastPair r j) p =
      .node [if p = (r,j) then 1 else 0, if p = (r,j+1) then 1 else 0, 0] := by
  simp only [contentG, countG, List.ofFn_succ, List.ofFn_zero, Finset.card_filter, Fin.sum_univ_two]
  simp [eastPair, g, w, eq_comm]

lemma east_green_north (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n) :
    vacant (nbhdG m n (eastPair r j) (r,j) 0) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, empty]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma east_green_south (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n) :
    vacant (nbhdG m n (eastPair r j) (r,j) 2) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, empty]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma east_green_west (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n) :
    vacant (nbhdG m n (eastPair r j) (r,j) 3) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, empty]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma east_green_east (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n) :
    nbhdG m n (eastPair r j) (r,j) 1 = white := by
  simp [nbhdG, nbrPos, eastPair_content, white]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma east_green_self (r j : ℕ) : contentG (eastPair r j) (r,j) = green := by
  simp [eastPair_content, green]

lemma east_white_north (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n) :
    vacant (nbhdG m n (eastPair r j) (r,j+1) 0) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, empty]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma east_white_south (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n) :
    vacant (nbhdG m n (eastPair r j) (r,j+1) 2) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, empty]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma east_white_east (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n) :
    nbhdG m n (eastPair r j) (r,j+1) 1 = empty := by
  simp [nbhdG, nbrPos, eastPair_content, empty]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma east_white_west (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n) :
    nbhdG m n (eastPair r j) (r,j+1) 3 = green := by
  simp [nbhdG, nbrPos, eastPair_content, green]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma east_white_self (r j : ℕ) : contentG (eastPair r j) (r,j+1) = white := by
  simp [eastPair_content, white]

lemma east_source_green (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n) :
    sourceRule ⟨g, contentG (eastPair r j) (r,j), nbhdG m n (eastPair r j) (r,j)⟩ =
      some (g, .step 1) := by
  simp [sourceRule, east_green_self, east_green_north m n r j hr hj,
    east_green_east m n r j hr hj, east_green_south m n r j hr hj,
    east_green_west m n r j hr hj, g, w]

lemma east_source_white (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n) :
    sourceRule ⟨w, contentG (eastPair r j) (r,j+1), nbhdG m n (eastPair r j) (r,j+1)⟩ =
      some (w, .step 1) := by
  simp [sourceRule, east_white_self, east_white_north m n r j hr hj,
    east_white_east m n r j hr hj, east_white_south m n r j hr hj,
    east_white_west m n r j hr hj, g, w]

lemma east_step (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m n (eastPair r j) (eastPair r j i).pos (σ i d) =
      canonR (nbhdG m n (eastPair r j) (eastPair r j i).pos) d) :
    stepC algorithm m n σ (eastPair r j) = eastPair r (j+1) := by
  have hrot : rot 0 = id := by
    funext d; fin_cases d <;> decide
  funext i
  fin_cases i
  · have hk : sourceRule ⟨(eastPair r j 0).col, contentG (eastPair r j) (eastPair r j 0).pos,
        fun t => nbhdG m n (eastPair r j) (eastPair r j 0).pos (rot 0 t)⟩ =
        some (g, .step 1) := by
      simpa [eastPair, hrot] using east_source_green m n r j hr hj
    have hj1 : j + 1 < n := by omega
    exact (stepC_source m n (eastPair r j) 0 σ (hσ 0).1 (hσ 0).2 0 g 1 hk).trans (by
      simp [moveG, eastPair, rot, nbrPos, hr, hj1, algorithm])
  · have hk : sourceRule ⟨(eastPair r j 1).col, contentG (eastPair r j) (eastPair r j 1).pos,
        fun t => nbhdG m n (eastPair r j) (eastPair r j 1).pos (rot 0 t)⟩ =
        some (w, .step 1) := by
      simpa [eastPair, hrot] using east_source_white m n r j hr hj
    exact (stepC_source m n (eastPair r j) 1 σ (hσ 1).1 (hσ 1).2 0 w 1 hk).trans (by
      simp [moveG, eastPair, rot, nbrPos, hr, hj, Nat.add_assoc, algorithm])

open MobilityMatters.Assemble.LuminousGridVariants (runC AdmissibleC)

lemma east_run (m n r j t : ℕ) (hr : r < m) (σ : ℕ → Fin 2 → Dir → Dir)
    (hσ : AdmissibleC algorithm m n σ)
    (hstart : runC algorithm m n σ t = eastPair r j) :
    ∀ s, j + s + 1 < n → runC algorithm m n σ (t+s) = eastPair r (j+s) := by
  intro s
  induction s with
  | zero => intro _; simpa using hstart
  | succ s ih =>
    intro hs
    have hprev : j + s + 1 < n := by omega
    have he := ih hprev
    have hadm := hσ (t+s)
    have hframe : ∀ i, σ (t+s) i ∈ MobilityMatters.Assemble.LuminousGridVariants.rots ∧ ∀ d,
        MobilityMatters.Assemble.LuminousGrid.nbhdG m n (eastPair r (j+s))
          (eastPair r (j+s) i).pos (σ (t+s) i d) =
        MobilityMatters.Assemble.LuminousGridVariants.canonR
          (MobilityMatters.Assemble.LuminousGrid.nbhdG m n (eastPair r (j+s))
            (eastPair r (j+s) i).pos) d := by
      intro i
      have h := hadm i
      rw [he] at h
      exact h
    rw [Nat.add_succ]
    change stepC algorithm m n (σ (t+s)) (runC algorithm m n σ (t+s)) = _
    rw [he]
    have hs2 : j + s + 2 < n := by omega
    have hstep := east_step m n r (j+s) hr hs2 (σ (t+s)) hframe
    convert hstep using 1 <;> congr 1 <;> omega

/-! ## Westward sweep: one arbitrary scheduler round -/

def westPair (r j : ℕ) : GConfig 3 2 := fun i =>
  if i = 0 then ⟨(r,j), b⟩ else ⟨(r,j+1), g⟩

lemma westPair_content (r j : ℕ) (p : ℕ × ℕ) :
    contentG (westPair r j) p =
      .node [if p = (r,j+1) then 1 else 0, 0, if p = (r,j) then 1 else 0] := by
  simp only [contentG, countG, List.ofFn_succ, List.ofFn_zero, Finset.card_filter, Fin.sum_univ_two]
  simp [westPair, g, b, eq_comm]

lemma west_blue_north (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n) :
    nbhdG m n (westPair r j) (r,j) 0 = empty := by
  simp [vacant, nbhdG, nbrPos, westPair_content, empty, green, blue]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma west_blue_east (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n) :
    nbhdG m n (westPair r j) (r,j) 1 = green := by
  simp [vacant, nbhdG, nbrPos, westPair_content, empty, green, blue]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma west_blue_south (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n) :
    vacant (nbhdG m n (westPair r j) (r,j) 2) = true := by
  simp [vacant, nbhdG, nbrPos, westPair_content, empty, green, blue]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma west_blue_west (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n) :
    nbhdG m n (westPair r j) (r,j) 3 = empty := by
  simp [vacant, nbhdG, nbrPos, westPair_content, empty, green, blue]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma west_green_north (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n) :
    nbhdG m n (westPair r j) (r,j+1) 0 = empty := by
  simp [vacant, nbhdG, nbrPos, westPair_content, empty, green, blue]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma west_green_east (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n) :
    vacant (nbhdG m n (westPair r j) (r,j+1) 1) = true := by
  simp [vacant, nbhdG, nbrPos, westPair_content, empty, green, blue]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma west_green_south (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n) :
    vacant (nbhdG m n (westPair r j) (r,j+1) 2) = true := by
  simp [vacant, nbhdG, nbrPos, westPair_content, empty, green, blue]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma west_green_west (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n) :
    nbhdG m n (westPair r j) (r,j+1) 3 = blue := by
  simp [vacant, nbhdG, nbrPos, westPair_content, empty, green, blue]
  repeat' (split_ifs <;> simp_all)
  all_goals try simp_all [Prod.mk.injEq]
  all_goals omega

lemma west_blue_self (r j : ℕ) : contentG (westPair r j) (r,j) = blue := by
  simp [westPair_content, blue]

lemma west_green_self (r j : ℕ) : contentG (westPair r j) (r,j+1) = green := by
  simp [westPair_content, green]

lemma west_source_blue (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n) :
    sourceRule ⟨b, contentG (westPair r j) (r,j), nbhdG m n (westPair r j) (r,j)⟩ =
      some (b, .step 3) := by
  simp [sourceRule, west_blue_self, west_blue_north m n r j hr0 hr hj0 hj,
    west_blue_east m n r j hr0 hr hj0 hj, west_blue_south m n r j hr0 hr hj0 hj,
    west_blue_west m n r j hr0 hr hj0 hj, g, w, b]

lemma west_source_green (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n) :
    sourceRule ⟨g, contentG (westPair r j) (r,j+1), nbhdG m n (westPair r j) (r,j+1)⟩ =
      some (g, .step 3) := by
  have he := west_green_east m n r j hr0 hr hj0 hj
  have hs := west_green_south m n r j hr0 hr hj0 hj
  simp [vacant, empty] at he hs
  simp [sourceRule, west_green_self, west_green_north m n r j hr0 hr hj0 hj,
    west_green_west m n r j hr0 hr hj0 hj, g, w, b, vacant, empty, green, white, blue, he, hs]

lemma west_step (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m) (hj0 : 0 < j) (hj : j + 1 < n)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m n (westPair r j) (westPair r j i).pos (σ i d) =
      canonR (nbhdG m n (westPair r j) (westPair r j i).pos) d) :
    stepC algorithm m n σ (westPair r j) = westPair r (j-1) := by
  have hrot : rot 0 = id := by
    funext d; fin_cases d <;> decide
  have hjne : j ≠ 0 := by omega
  have hj1 : j - 1 + 1 = j := by omega
  have hj2 : j - 1 < n := by omega
  funext i
  fin_cases i
  · have hk : sourceRule ⟨(westPair r j 0).col, contentG (westPair r j) (westPair r j 0).pos,
        fun t => nbhdG m n (westPair r j) (westPair r j 0).pos (rot 0 t)⟩ =
        some (b, .step 3) := by
      simpa [westPair, hrot] using west_source_blue m n r j hr0 hr hj0 hj
    exact (stepC_source m n (westPair r j) 0 σ (hσ 0).1 (hσ 0).2 0 b 3 hk).trans (by
      simp [moveG, westPair, rot, nbrPos, hr, hjne, hj2, algorithm])
  · have hk : sourceRule ⟨(westPair r j 1).col, contentG (westPair r j) (westPair r j 1).pos,
        fun t => nbhdG m n (westPair r j) (westPair r j 1).pos (rot 0 t)⟩ =
        some (g, .step 3) := by
      simpa [westPair, hrot] using west_source_green m n r j hr0 hr hj0 hj
    have hj' : j < n := by omega
    exact (stepC_source m n (westPair r j) 1 σ (hσ 1).1 (hσ 1).2 0 g 3 hk).trans (by
      simp [moveG, westPair, rot, nbrPos, hr, hj', hj1, algorithm])

lemma west_run (m n r j t : ℕ) (hr0 : 0 < r) (hr : r < m) (hj : j + 1 < n)
    (σ : ℕ → Fin 2 → Dir → Dir) (hσ : AdmissibleC algorithm m n σ)
    (hstart : runC algorithm m n σ t = westPair r j) :
    ∀ s, s ≤ j → runC algorithm m n σ (t+s) = westPair r (j-s) := by
  intro s
  induction s with
  | zero => intro _; simpa using hstart
  | succ s ih =>
    intro hs
    have hprev : s ≤ j := by omega
    have he := ih hprev
    have hadm := hσ (t+s)
    have hframe : ∀ i, σ (t+s) i ∈ rots ∧ ∀ d,
        nbhdG m n (westPair r (j-s)) (westPair r (j-s) i).pos (σ (t+s) i d) =
        canonR (nbhdG m n (westPair r (j-s)) (westPair r (j-s) i).pos) d := by
      intro i
      have h := hadm i
      rw [he] at h
      exact h
    rw [Nat.add_succ]
    change stepC algorithm m n (σ (t+s)) (runC algorithm m n σ (t+s)) = _
    rw [he]
    have hpos : 0 < j-s := by omega
    have hbound : j-s+1 < n := by omega
    have hstep := west_step m n r (j-s) hr0 hr hpos hbound (σ (t+s)) hframe
    convert hstep using 1 <;> congr 1 <;> omega

/-! ## The index mismatch at the first turn

The source's physical formation after the first turn has blue and green in
opposite robot indices from `westPair`. This refutes a fixed-index transition
between these two phase representations, not the algorithm itself. -/

def canonical23 : ℕ → GConfig 3 2 :=
  MobilityMatters.Assemble.LuminousGridVariants.crunC algorithm 2 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma turn_order_counterexample :
    (canonical23 3 0).pos = (1,2) ∧ (canonical23 3 0).col = g ∧
    (canonical23 3 1).pos = (1,1) ∧ (canonical23 3 1).col = b ∧
    canonical23 3 ≠ westPair 1 1 := by
  have h : (canonical23 3 0).pos = (1,2) ∧ (canonical23 3 0).col = g ∧
      (canonical23 3 1).pos = (1,1) ∧ (canonical23 3 1).col = b := by decide +kernel
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  intro he
  have hc := congrArg (fun c : MobilityMatters.Assemble.LuminousGrid.GConfig 3 2 => (c 0).col) he
  have hgb : g = b := by simpa [westPair, h.2.1] using hc
  exact (by decide : g ≠ b) hgb

end MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality
