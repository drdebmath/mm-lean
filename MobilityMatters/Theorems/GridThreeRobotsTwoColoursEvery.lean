module

public import MobilityMatters.Assemble.LuminousGrid

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Three robots with two colours explore every grid of the survey's range

Linkage (audit task 328): class (a), a proof of generated rows.  `twoAlgo_solves` is used by
`result_grid_fsync_stop_two` (`GridThreeRobotsTwoColoursEveryClaim.lean`), restated by
`Survey/ExplorationLuminous/GeneratedGrid.lean` (`obligation_Nagahama2022Grid_grid_fsync_stop_1`,
record `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#d8f9298caa494c87e1273a20399530fccca1b79b68e0e38f0b3b2cb180e526ce`), and by the bridges of `Assemble/LuminousGridVariants.lean`:
`result_grid_fsync_stop_chirality` (`..._stop_chirality_1`, record `exploration-luminous/grid-fsync-stop-chirality/result/Nagahama2022Grid#93131907bb943607691e2982d70b212eba44153a008c5407e30fe100c55ff560`) and
`result_grid_fsync_stop_phi2` (`..._stop_phi2_0`, record `exploration-luminous/grid-fsync-stop-phi2/result/Nagahama2022Grid#b13ceb98e34b0971eba4005db70a7fbcf5da0c02c97835092e0d3c159b088ac8`).  Reachable (root import).

One two-colour rule table (`action4`) with a start designated per grid (`startAll4`) explores
**every** grid of the survey's range and terminates, for every scheduler
(`explores_terminates_every_grid_two_colours`): every `m × n` grid with `m ≥ 2`, `n ≥ 3`, and
every `m × 2` grid with `m ≥ 3`.  In the general model of `Assemble/LuminousGrid.lean` this is
`twoAlgo_solves`, and `result_grid_fsync_stop_two` discharges the survey's claim
[Nagahama2022Grid] (at most 5 robots, 2 colours) with 3 robots (moved verbatim on 13 Nov 2026 to
`GridThreeRobotsTwoColoursEveryClaim.lean`, the only declaration here that reads the claims).

* **The table**: the 18 views of `search/grid3/two_colour_3x3.json` (`table18`, checked first),
  then `action2` (the 37 views of the large grids, the 8 strip views, the base rules).
  `table18_new` and `table18_not_strip`: none of the 18 is one of the 37 or of the 8.
* **The large grids and the strips**: the runs never show one of the 18 views (`NoNew`).
  This is proved phase by phase (`gridPhase_noNew` over the phases `GridPhase` of
  `GridThreeRobotsStrips.lean`, `stripPhase_noNew` over `StripPhase`).  Every view is
  computed symbolically by the tactic `nn`.  So the runs are the old ones (`run4_eq_run2`).
  Their transposes have the same views (`viewOf_tr`), so they never show the 18 either.
* **`3 × 3`** (`start3`: two `W` at `(0,0)`, a `W` at `(0,1)`): `check3_eq`, by
  `decide +kernel`, checks three things: the scheduler has no influence on any of the first
  13 rounds (`frameIndep4`), the configuration after 12 rounds is a fixed point, and every node
  is visited.
* **Every scheduler**: `step4_indep`, one round at a time, then `runAdv4_eq_run4`.
-/

namespace MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery

open MobilityMatters.Theorems.GridThreeRobotsTwoColours
open MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll
open MobilityMatters.Theorems.GridThreeRobotsStrips
open MobilityMatters.Theorems.GridThreeRobotsThreeColours
  (swapP trB trC run2_tr viewOf_tr explores_tr mem_visited2_iff)

/-! ## The two-colour table -/

/-- The 18 views of the `3 × 3` extension (`search/grid3/two_colour_3x3.json`, `views3`), as
`(view in the canonical frame, (new colour, move in the canonical frame))`. -/
def table18 : List (View × (Colour × Move)) :=
  [
    ((⟨.W, .w1, nb4 .empty .empty .k2 .wall⟩ : View), (.K, .stay)),
    ((⟨.W, .w1, nb4 .empty .empty .w2 .wall⟩ : View), (.K, (.step 0))),
    ((⟨.W, .w1, nb4 .empty .w2 .wall .wall⟩ : View), (.W, (.step 1))),
    ((⟨.W, .w2, nb4 .empty .empty .empty .k1⟩ : View), (.K, (.step 3))),
    ((⟨.W, .w2, nb4 .empty .empty .k1 .wall⟩ : View), (.W, (.step 0))),
    ((⟨.W, .w2, nb4 .empty .empty .w1 .wall⟩ : View), (.K, (.step 0))),
    ((⟨.W, .w2, nb4 .empty .k1 .wall .wall⟩ : View), (.W, (.step 0))),
    ((⟨.W, .w2, nb4 .empty .w1 .wall .wall⟩ : View), (.K, (.step 1))),
    ((⟨.K, .k1, nb4 .empty .empty .k2 .wall⟩ : View), (.K, (.step 2))),
    ((⟨.K, .k1, nb4 .empty .empty .w2 .wall⟩ : View), (.W, (.step 2))),
    ((⟨.K, .k1, nb4 .empty .k2 .wall .wall⟩ : View), (.K, (.step 0))),
    ((⟨.K, .k1, nb4 .empty .w2 .empty .wall⟩ : View), (.K, .stay)),
    ((⟨.K, .k1, nb4 .empty .w2 .wall .wall⟩ : View), (.K, (.step 1))),
    ((⟨.K, .k2, nb4 .empty .empty .empty .wall⟩ : View), (.W, (.step 1))),
    ((⟨.K, .k2, nb4 .empty .empty .k1 .wall⟩ : View), (.K, (.step 2))),
    ((⟨.K, .k2, nb4 .empty .k1 .wall .wall⟩ : View), (.W, (.step 1))),
    ((⟨.K, .k2, nb4 .empty .w1 .wall .wall⟩ : View), (.K, (.step 0))),
    ((⟨.K, .k3, nb4 .empty .empty .empty .wall⟩ : View), (.K, .stay))]

/-- The rule table: the 18 views first, then the table `action2` (the 37 views of the large
grids, the 8 views of the strips, the rule table of the base file). -/
def action4 (v : View) : Colour × Move :=
  match table18.find? fun e => e.1 == v with
  | some e => e.2
  | none => action2 v

/-- The view is not one of the 18. -/
def notNew (v : View) : Bool := !(table18.any fun e => e.1 == v)

/-- None of the 18 views is one of the 37 views of the large grids. -/
theorem table18_new : (table18.all fun e => !(memView e.1 viewTableViews)) = true := by
  decide +kernel

/-- None of the 18 views is one of the 8 views of the strips. -/
theorem table18_not_strip :
    (table18.all fun e => stripTable.all fun s => !(e.1 == s.1)) = true := by decide +kernel

lemma action4_of_notNew (v : View) (h : notNew v = true) : action4 v = action2 v := by
  have hnone : table18.find? (fun e => e.1 == v) = none := by
    rw [List.find?_eq_none]
    intro e he hbeq
    have h' : (table18.any fun e => e.1 == v) = false := by
      simpa [notNew] using h
    rw [List.any_eq_false] at h'
    exact h' e he hbeq
  unfold action4; rw [hnone]

/-! ## The model with the two-colour table -/

def newBot4 (m n : ℕ) (c : Config m n) (i : Fin 3) (dirf : Option Dir → Option Dir) : Bot :=
  let a := action4 (viewOf c i)
  match a.2 with
  | .stay => moveBot m n (c i) a.1 none
  | .step d => moveBot m n (c i) a.1 (dirf (some d))

def step4 (m n : ℕ) (c : Config m n) : Config m n := fun i =>
  newBot4 m n c i fun d => d.map (canonFrame (neighbourhood c (c i).pos))

def stepAdv4 (m n : ℕ) (σ : Fin 3 → (Dir → Dir)) (c : Config m n) : Config m n := fun i =>
  newBot4 m n c i fun d => d.map (σ i)

def run4 (m n : ℕ) (c₀ : Config m n) : ℕ → Config m n
  | 0 => c₀
  | t + 1 => step4 m n (run4 m n c₀ t)

def runAdv4 (m n : ℕ) (σ : ℕ → Fin 3 → (Dir → Dir)) (c₀ : Config m n) : ℕ → Config m n
  | 0 => c₀
  | t + 1 => stepAdv4 m n (σ t) (runAdv4 m n σ c₀ t)

def visited4 (m n : ℕ) (c₀ : Config m n) (T : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (T + 1)).biUnion fun t =>
    (Finset.univ : Finset (Fin 3)).image fun i => (run4 m n c₀ t i).pos

/-- An admissible scheduler of the run from `c₀`. -/
def Admissible4 (m n : ℕ) (c₀ : Config m n) (σ : ℕ → Fin 3 → (Dir → Dir)) : Prop :=
  ∀ t i, σ t i ∈ syms ∧
    ∀ j, (perm (σ t i) (neighbourhood (run4 m n c₀ t) (run4 m n c₀ t i).pos)) j
      = (canon (neighbourhood (run4 m n c₀ t) (run4 m n c₀ t i).pos)) j

/-- No robot sees one of the 18 views. -/
def NoNew {m n : ℕ} (c : Config m n) : Prop := ∀ i, notNew (viewOf c i) = true

lemma step4_eq {m n : ℕ} (c : Config m n) (h : NoNew c) : step4 m n c = step2 m n c := by
  funext i
  unfold step4 step2 newBot4 newBot2
  rw [action4_of_notNew _ (h i)]; rfl

lemma stepAdv4_eq {m n : ℕ} (σ : Fin 3 → (Dir → Dir)) (c : Config m n) (h : NoNew c) :
    stepAdv4 m n σ c = stepAdv2 m n σ c := by
  funext i
  unfold stepAdv4 stepAdv2 newBot4 newBot2
  rw [action4_of_notNew _ (h i)]; rfl

lemma noNew_tr {m n : ℕ} (c : Config m n) (h : NoNew c) : NoNew (trC c) := fun i => by
  rw [viewOf_tr]; exact h i

lemma run4_eq_run2 {m n : ℕ} (c₀ : Config m n) (h : ∀ t, NoNew (run2 m n c₀ t)) :
    ∀ t, run4 m n c₀ t = run2 m n c₀ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show step4 m n (run4 m n c₀ t) = step2 m n (run2 m n c₀ t)
    rw [ih, step4_eq _ (h t)]

/-! ### Computing the views symbolically -/

lemma viewOf_eq' {m n : ℕ} (c : Config m n) (i : Fin 3) :
    viewOf c i = ⟨(c i).col, contentAt c (c i).pos,
      canon (nb4 (nbAt c (c i).pos 0) (nbAt c (c i).pos 1) (nbAt c (c i).pos 2)
        (nbAt c (c i).pos 3))⟩ := by
  show View.mk _ _ (canon (neighbourhood c (c i).pos)) = _
  rw [neighbourhood_eq]

lemma noNew3 {m n : ℕ} {c : Config m n} (h0 : notNew (viewOf c 0) = true)
    (h1 : notNew (viewOf c 1) = true) (h2 : notNew (viewOf c 2) = true) : NoNew c := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The view of one robot is not one of the 18. -/
macro "nn" : tactic => `(tactic| (
    rw [viewOf_eq']
    simp (disch := omega) only [mk3_0, mk3_1, mk3_2, nbAt, contentAt_mk3, nN_some, nE_some,
      nS_some, nW_some, nN_none, nE_none, nS_none, nW_none, Prod.mk.injEq, natEq_false,
      natEq_true, Nat.add_sub_cancel, false_and, and_false, true_and, and_true, ite_false,
      ite_true]
    decide))

section Grids
variable {m n : ℕ}

lemma nn_d0 (r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrm : r + 2 ≤ m) :
    NoNew (d0 r : Config m n) := by
  unfold d0
  obtain h | h : r + 2 = m ∨ r + 3 ≤ m := by omega
  all_goals exact noNew3 (by nn) (by nn) (by nn)

lemma nn_a0 (r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hr : 1 ≤ r) (hrm : r + 2 ≤ m) :
    NoNew (a0 r : Config m n) := by
  unfold a0
  obtain h | h : r = 1 ∨ 2 ≤ r := by omega
  all_goals obtain h' | h' : r + 2 = m ∨ r + 3 ≤ m := by omega
  all_goals exact noNew3 (by nn) (by nn) (by nn)

lemma nn_h1 (hm : 4 ≤ m) (hn : 3 ≤ n) : NoNew (h1 : Config m n) := by
  unfold h1; exact noNew3 (by nn) (by nn) (by nn)
lemma nn_h2 (hm : 4 ≤ m) (hn : 3 ≤ n) : NoNew (h2 : Config m n) := by
  unfold h2; exact noNew3 (by nn) (by nn) (by nn)
lemma nn_h3 (hm : 4 ≤ m) (hn : 3 ≤ n) : NoNew (h3 : Config m n) := by
  unfold h3; exact noNew3 (by nn) (by nn) (by nn)

lemma nn_desc (x r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n) (hr : 1 ≤ r)
    (hrm : r + 2 ≤ m) : NoNew (desc x r : Config m n) := by
  unfold desc
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals obtain h3 | h3 : r + 2 = m ∨ r + 3 ≤ m := by omega
  all_goals try (exfalso; omega)
  all_goals exact noNew3 (by nn) (by nn) (by nn)

lemma nn_asc (x r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n)
    (hrm : r + 2 ≤ m) : NoNew (asc x r : Config m n) := by
  unfold asc
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals obtain h3 | h3 : r = 0 ∨ 1 ≤ r := by omega
  all_goals obtain h4 | h4 : r + 2 = m ∨ r + 3 ≤ m := by omega
  all_goals try (exfalso; omega)
  all_goals exact noNew3 (by nn) (by nn) (by nn)

lemma nn_tower (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n) :
    NoNew (tower x : Config m n) := by
  unfold tower
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals try (exfalso; omega)
  all_goals exact noNew3 (by nn) (by nn) (by nn)

lemma nn_shift (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 2 ≤ x) (hxn : x < n) :
    NoNew (shift x : Config m n) := by
  unfold shift
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n (by omega) hxn
  all_goals try (exfalso; omega)
  all_goals exact noNew3 (by nn) (by nn) (by nn)

lemma nn_split (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 2 ≤ x) (hxn : x < n) :
    NoNew (split x : Config m n) := by
  unfold split
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n (by omega) hxn
  all_goals try (exfalso; omega)
  all_goals exact noNew3 (by nn) (by nn) (by nn)

lemma nn_fin3 (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hxn : x + 1 = n) :
    NoNew (fin3 x : Config m n) := by
  unfold fin3; exact noNew3 (by nn) (by nn) (by nn)

lemma gridPhase_noNew (hm : 4 ≤ m) (hn : 3 ≤ n) (c : Config m n) (h : GridPhase m n c) :
    NoNew c := by
  rcases h with ⟨r, h1, h2, rfl⟩ | ⟨r, h1, h2, rfl⟩ | rfl | rfl | rfl |
    ⟨x, r, h1, h2, h3, h4, rfl⟩ | ⟨x, r, h1, h2, h3, rfl⟩ | ⟨x, h1, h2, rfl⟩ |
    ⟨x, h1, h2, rfl⟩ | ⟨x, h1, h2, rfl⟩ | ⟨x, h1, rfl⟩
  · exact nn_d0 r hm hn h1 h2
  · exact nn_a0 r hm hn h1 h2
  · exact nn_h1 hm hn
  · exact nn_h2 hm hn
  · exact nn_h3 hm hn
  · exact nn_desc x r hm hn h1 h2 h3 h4
  · exact nn_asc x r hm hn h1 h2 h3
  · exact nn_tower x hm hn h1 h2
  · exact nn_shift x hm hn h1 h2
  · exact nn_split x hm hn h1 h2
  · exact nn_fin3 x hm hn h1

lemma gridPhase_run2 (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ∀ t, GridPhase m n (run2 m n (start m n) t) := by
  intro t
  induction t with
  | zero => exact Or.inl ⟨2, le_refl _, by omega, start_eq⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := gridPhase_step hm hn _ ih
    show GridPhase m n (step2 m n _)
    rw [h1]; exact h2

lemma grid_noNew (hm : 4 ≤ m) (hn : 3 ≤ n) : ∀ t, NoNew (run2 m n (start m n) t) :=
  fun t => gridPhase_noNew hm hn _ (gridPhase_run2 hm hn t)

end Grids

section Strips
variable {m : ℕ}

/-- The configurations of the strip run. -/
def StripPhase (m : ℕ) (c : Config m 2) : Prop :=
  c = stripStart m 2 ∨ c = s1 ∨ (∃ r, r + 2 ≤ m ∧ c = sc4 r) ∨
  (∃ r, 1 ≤ r ∧ r + 2 ≤ m ∧ (c = GridThreeRobotsStrips.sq r ∨ c = sc2 r ∨ c = sc3 r)) ∨ (∃ r, r + 2 = m ∧ c = sfin r)

lemma stripPhase_step (hm : 3 ≤ m) (c : Config m 2) (h : StripPhase m c) :
    StripPhase m (step2 m 2 c) := by
  unfold StripPhase at h ⊢
  rcases h with rfl | rfl | ⟨r, hr, rfl⟩ | ⟨r, h1, h2, rfl | rfl | rfl⟩ | ⟨r, hr, rfl⟩
  · rw [step2_stripStart hm]; exact Or.inr (Or.inl rfl)
  · rw [step2_s1 hm]; exact Or.inr (Or.inr (Or.inl ⟨0, by omega, rfl⟩))
  · rcases (show r + 3 ≤ m ∨ r + 2 = m by omega) with h | h
    · rw [step2_sc4 r hm h]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r + 1, by omega, by omega, Or.inl rfl⟩)))
    · rw [step2_sc4_last r hm h]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, h, rfl⟩)))
  · rw [step2_sq r hm h1 h2]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, h1, h2, Or.inr (Or.inl rfl)⟩)))
  · rw [step2_sc2 r hm h1 h2]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, h1, h2, Or.inr (Or.inr rfl)⟩)))
  · rw [step2_sc3 r hm h1 h2]
    exact Or.inr (Or.inr (Or.inl ⟨r, h2, rfl⟩))
  · rw [step2_sfin r hm hr]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))

lemma stripPhase_noNew (hm : 3 ≤ m) (c : Config m 2) (h : StripPhase m c) : NoNew c := by
  rcases h with rfl | rfl | ⟨r, hr, rfl⟩ | ⟨r, h1, h2, rfl | rfl | rfl⟩ | ⟨r, hr, rfl⟩
  · unfold stripStart; exact noNew3 (by nn) (by nn) (by nn)
  · unfold s1; exact noNew3 (by nn) (by nn) (by nn)
  · unfold sc4
    obtain h | h : r = 0 ∨ 1 ≤ r := by omega
    all_goals obtain h' | h' : r + 2 = m ∨ r + 3 ≤ m := by omega
    all_goals exact noNew3 (by nn) (by nn) (by nn)
  all_goals first
    | (unfold GridThreeRobotsStrips.sq; obtain h' | h' : r + 2 = m ∨ r + 3 ≤ m := by omega
       all_goals exact noNew3 (by nn) (by nn) (by nn))
    | (unfold sc2; obtain h' | h' : r + 2 = m ∨ r + 3 ≤ m := by omega
       all_goals exact noNew3 (by nn) (by nn) (by nn))
    | (unfold sc3; obtain h' | h' : r + 2 = m ∨ r + 3 ≤ m := by omega
       all_goals exact noNew3 (by nn) (by nn) (by nn))
    | (unfold sfin; exact noNew3 (by nn) (by nn) (by nn))

lemma strip_noNew (hm : 3 ≤ m) : ∀ t, NoNew (run2 m 2 (stripStart m 2) t) := by
  have hp : ∀ t, StripPhase m (run2 m 2 (stripStart m 2) t) := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih => exact stripPhase_step hm _ ih
  exact fun t => stripPhase_noNew hm _ (hp t)

end Strips

/-! ## The `3 × 3` grid -/

/-- The start on `3 × 3`: two `W` robots at `(0,0)` and a `W` at `(0,1)`. -/
def start3 : Config 3 3 := mk3 ⟨(0, 0), .W⟩ ⟨(0, 0), .W⟩ ⟨(0, 1), .W⟩

/-- The scheduler has no influence on this round. -/
def frameIndep4 {m n : ℕ} (c : Config m n) : Bool :=
  (List.finRange 3).all fun i => syms.all fun g =>
    !(nbEq (perm g (neighbourhood c (c i).pos)) (canon (neighbourhood c (c i).pos))) ||
      decide (newBot4 m n c i (fun d => d.map g) = step4 m n c i)

lemma stepAdv4_eq_of_frameIndep {m n : ℕ} (c : Config m n) (h : frameIndep4 c = true)
    (σ : Fin 3 → (Dir → Dir)) (hσ : ∀ i, σ i ∈ syms ∧
      ∀ j, (perm (σ i) (neighbourhood c (c i).pos)) j = (canon (neighbourhood c (c i).pos)) j) :
    stepAdv4 m n σ c = step4 m n c := by
  funext i
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hg := List.all_eq_true.mp hi (σ i) (hσ i).1
  have heq : nbEq (perm (σ i) (neighbourhood c (c i).pos))
      (canon (neighbourhood c (c i).pos)) = true := by
    simp only [nbEq, (hσ i).2, beq_self_eq_true, Bool.and_self]
  rw [heq] at hg
  show newBot4 m n c i (fun d => d.map (σ i)) = step4 m n c i
  simpa using hg

/-- The number of rounds of the `3 × 3` run. -/
def T33 : ℕ := 12

/-- The machine check of `3 × 3`. -/
def check3 : Bool :=
  (List.range (T33 + 1)).all (fun t => frameIndep4 (run4 3 3 start3 t)) &&
    decide (step4 3 3 (run4 3 3 start3 T33) = run4 3 3 start3 T33) &&
    decide (allNodes 3 3 ⊆ visited4 3 3 start3 T33)

theorem check3_eq : check3 = true := by decide +kernel


lemma run4_33_fix : ∀ t, T33 ≤ t → run4 3 3 start3 t = run4 3 3 start3 T33 := by
  have hfix : step4 3 3 (run4 3 3 start3 T33) = run4 3 3 start3 T33 := by
    have h := check3_eq
    simp only [check3, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => show step4 3 3 (run4 3 3 start3 t) = _; rw [ih, hfix]

lemma frameIndep4_33 : ∀ t, frameIndep4 (run4 3 3 start3 t) = true := by
  have h := check3_eq
  simp only [check3, Bool.and_eq_true, decide_eq_true_eq] at h
  have hall := List.all_eq_true.mp h.1.1
  intro t
  rcases (show t < T33 + 1 ∨ T33 ≤ t by omega) with ht | ht
  · exact hall t (List.mem_range.mpr ht)
  · rw [run4_33_fix t ht]; exact hall T33 (List.mem_range.mpr (by omega))

/-! ## Every grid -/

/-- What the algorithm achieves from `c₀` on the `m × n` grid. -/
def ExploresTerminates4 (m n : ℕ) (c₀ : Config m n) : Prop :=
  ∃ T, (∀ t, T ≤ t → run4 m n c₀ t = run4 m n c₀ T) ∧
    (∀ σ, Admissible4 m n c₀ σ → ∀ t, T ≤ t → runAdv4 m n σ c₀ t = run4 m n c₀ T) ∧
    allNodes m n ⊆ visited4 m n c₀ T

/-- One round along a run without the 18 views does not depend on the frames. -/
lemma stepAdv4_eq_step4_of {m n : ℕ} (c : Config m n) (h : NoNew c) (σ₀ : Fin 3 → Dir → Dir)
    (hσ : ∀ i, σ₀ i ∈ syms ∧
      ∀ j, (perm (σ₀ i) (neighbourhood c (c i).pos)) j = (canon (neighbourhood c (c i).pos)) j) :
    stepAdv4 m n σ₀ c = step4 m n c := by
  rw [stepAdv4_eq _ _ h, step4_eq _ h]
  exact stepAdv2_eq_step2 c σ₀ (fun i => (hσ i).1) (fun i j => (hσ i).2 j)

lemma runAdv4_eq_run4 {m n : ℕ} (c₀ : Config m n) (hfr : ∀ t (σ₀ : Fin 3 → Dir → Dir),
      (∀ i, σ₀ i ∈ syms ∧ ∀ j, (perm (σ₀ i) (neighbourhood (run4 m n c₀ t)
        (run4 m n c₀ t i).pos)) j = (canon (neighbourhood (run4 m n c₀ t)
        (run4 m n c₀ t i).pos)) j) →
      stepAdv4 m n σ₀ (run4 m n c₀ t) = step4 m n (run4 m n c₀ t))
    (σ : ℕ → Fin 3 → (Dir → Dir)) (hσ : Admissible4 m n c₀ σ) :
    ∀ t, runAdv4 m n σ c₀ t = run4 m n c₀ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepAdv4 m n (σ t) (runAdv4 m n σ c₀ t) = step4 m n (run4 m n c₀ t)
    rw [ih]
    exact hfr t (σ t) (hσ t)

/-- The rounds of a run without the 18 views do not depend on the frames. -/
lemma hfr_of_noNew {m n : ℕ} (c₀ : Config m n) (hnn : ∀ t, NoNew (run2 m n c₀ t)) :
    ∀ t (σ₀ : Fin 3 → Dir → Dir),
      (∀ i, σ₀ i ∈ syms ∧ ∀ j, (perm (σ₀ i) (neighbourhood (run4 m n c₀ t)
        (run4 m n c₀ t i).pos)) j = (canon (neighbourhood (run4 m n c₀ t)
        (run4 m n c₀ t i).pos)) j) →
      stepAdv4 m n σ₀ (run4 m n c₀ t) = step4 m n (run4 m n c₀ t) := by
  intro t σ₀ hσ
  rw [run4_eq_run2 c₀ hnn t] at hσ ⊢
  exact stepAdv4_eq_step4_of _ (hnn t) σ₀ hσ

lemma visited4_eq {m n : ℕ} (c₀ : Config m n) (hnn : ∀ t, NoNew (run2 m n c₀ t)) (T : ℕ) :
    visited4 m n c₀ T = visited2 m n c₀ T := by
  unfold visited4 visited2
  simp only [run4_eq_run2 c₀ hnn]

lemma explores4_of_two {m n : ℕ} (c₀ F : Config m n) (T : ℕ)
    (hstop : ∀ t, T ≤ t → run2 m n c₀ t = F) (hvis : allNodes m n ⊆ visited2 m n c₀ T)
    (hnn : ∀ t, NoNew (run2 m n c₀ t)) : ExploresTerminates4 m n c₀ := by
  have hrun : ∀ t, T ≤ t → run4 m n c₀ t = F := fun t ht => by
    rw [run4_eq_run2 c₀ hnn, hstop t ht]
  refine ⟨T, fun t ht => by rw [hrun t ht, hrun T (le_refl _)], fun σ hσ t ht => ?_,
    by rw [visited4_eq c₀ hnn]; exact hvis⟩
  rw [runAdv4_eq_run4 c₀ (hfr_of_noNew c₀ hnn) σ hσ, hrun t ht, hrun T (le_refl _)]

/-- The designated start of the `m × n` grid. -/
def startAll4 (m n : ℕ) : Config m n :=
  if m = 3 ∧ n = 3 then start3
  else if n = 2 then stripStart m n
  else if 4 ≤ m then start m n
  else if m = 3 then trC (start n m)
  else trC (stripStart n m)

/-- The runs from the designated starts (other than `3 × 3`) never show one of the 18 views. -/
lemma startAll4_noNew (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) (h33 : ¬(m = 3 ∧ n = 3)) :
    ∀ t, NoNew (run2 m n (startAll4 m n) t) := by
  by_cases h2 : n = 2
  · subst h2
    have hs : startAll4 m 2 = stripStart m 2 := by simp [startAll4]
    rw [hs]; exact strip_noNew (by omega)
  by_cases h4 : 4 ≤ m
  · have hs : startAll4 m n = start m n := by simp [startAll4, h33, h2, h4]
    rw [hs]; exact grid_noNew h4 (by omega)
  by_cases h3 : m = 3
  · subst h3
    have hn3 : n ≠ 3 := fun h => h33 ⟨rfl, h⟩
    have hs : startAll4 3 n = trC (start n 3) := by simp [startAll4, hn3, h2]
    rw [hs]
    intro t; rw [run2_tr]; exact noNew_tr _ (grid_noNew (by omega) (le_refl _) t)
  · obtain rfl : m = 2 := by omega
    have hs : startAll4 2 n = trC (stripStart n 2) := by simp [startAll4, h2]
    rw [hs]
    intro t; rw [run2_tr]; exact noNew_tr _ (strip_noNew (by omega) t)

/-- **One round of the runs of `startAll4` does not depend on the frames.** -/
lemma step4_indep (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    ∀ t (σ₀ : Fin 3 → Dir → Dir),
      (∀ i, σ₀ i ∈ syms ∧ ∀ j, (perm (σ₀ i) (neighbourhood (run4 m n (startAll4 m n) t)
        (run4 m n (startAll4 m n) t i).pos)) j = (canon (neighbourhood (run4 m n (startAll4 m n) t)
        (run4 m n (startAll4 m n) t i).pos)) j) →
      stepAdv4 m n σ₀ (run4 m n (startAll4 m n) t) = step4 m n (run4 m n (startAll4 m n) t) := by
  by_cases h33 : m = 3 ∧ n = 3
  · obtain ⟨rfl, rfl⟩ := h33
    have hs : startAll4 3 3 = start3 := by simp [startAll4]
    rw [hs]
    intro t σ₀ hσ
    exact stepAdv4_eq_of_frameIndep _ (frameIndep4_33 t) σ₀ hσ
  · exact hfr_of_noNew _ (startAll4_noNew m n h h33)

/-- **Three robots with two colours explore every grid of the survey's range and terminate, for
every scheduler.**  On every `m × n` grid with `m ≥ 2` and `n ≥ 3`, and on every `m × 2` grid
with `m ≥ 3`, from `startAll4 m n`. -/
theorem explores_terminates_every_grid_two_colours (m n : ℕ)
    (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) : ExploresTerminates4 m n (startAll4 m n) := by
  by_cases h33 : m = 3 ∧ n = 3
  · obtain ⟨rfl, rfl⟩ := h33
    have hs : startAll4 3 3 = start3 := by simp [startAll4]
    rw [hs]
    have hc := check3_eq
    simp only [check3, Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨T33, run4_33_fix, fun σ hσ t ht => ?_, hc.2⟩
    have hfr := step4_indep 3 3 (Or.inl ⟨by omega, le_refl _⟩)
    rw [hs] at hfr
    rw [runAdv4_eq_run4 start3 hfr σ hσ t, run4_33_fix t ht]
  have hnn := startAll4_noNew m n h h33
  by_cases h2 : n = 2
  · subst h2
    have hs : startAll4 m 2 = stripStart m 2 := by simp [startAll4]
    rw [hs] at hnn ⊢
    obtain ⟨T, hstop, hvis⟩ := strip_explores_terminates m (by omega)
    exact explores4_of_two _ _ T hstop hvis hnn
  by_cases h4 : 4 ≤ m
  · have hs : startAll4 m n = start m n := by simp [startAll4, h33, h2, h4]
    rw [hs] at hnn ⊢
    obtain ⟨T, hstop, hvis⟩ := grid_explores_terminates m n h4 (by omega)
    exact explores4_of_two _ _ T hstop hvis hnn
  by_cases h3 : m = 3
  · subst h3
    have hn3 : n ≠ 3 := fun h => h33 ⟨rfl, h⟩
    have hs : startAll4 3 n = trC (start n 3) := by simp [startAll4, hn3, h2]
    rw [hs] at hnn ⊢
    obtain ⟨T, hstop, hvis⟩ := grid_explores_terminates n 3 (by omega) (le_refl _)
    obtain ⟨hstop', hvis'⟩ := explores_tr _ _ T hstop hvis
    exact explores4_of_two _ _ T hstop' hvis' hnn
  · obtain rfl : m = 2 := by omega
    have hs : startAll4 2 n = trC (stripStart n 2) := by simp [startAll4, h2]
    rw [hs] at hnn ⊢
    obtain ⟨T, hstop, hvis⟩ := strip_explores_terminates n (by omega)
    obtain ⟨hstop', hvis'⟩ := explores_tr _ _ T hstop hvis
    exact explores4_of_two _ _ T hstop' hvis' hnn

/-! ## The algorithm in the general model of `Assemble/LuminousGrid.lean` -/

section General
open MobilityMatters.Assemble.LuminousGrid
  (GCell lexLt GCell.lt nbLtG permG betterG leastOfG canonG GView GBot GConfig countG contentG
    nbhdG viewG GridAlgo stepG runG AdmissibleG visitedG SolvesGrid StartOnGrid)

def toFin2 : Colour → Fin 2
  | .W => 0
  | .K => 1

def ofFin2 (j : Fin 2) : Colour := if j = 0 then .W else .K

lemma ofFin2_toFin2 (c : Colour) : ofFin2 (toFin2 c) = c := by cases c <;> rfl

/-- The contents, in the general model: the counts of white and black robots. -/
def toG2 : Cell → GCell
  | .wall => .wall
  | c => .node [c.key.1, c.key.2]

def ofG2 : GCell → Cell
  | .wall => .wall
  | .node [w, k] => cellOf w k
  | .node _ => .wall

lemma ofG2_toG2 : ∀ c : Cell, ofG2 (toG2 c) = c := by decide

lemma toG2_inj {a b : Cell} (h : toG2 a = toG2 b) : a = b := by
  rw [← ofG2_toG2 a, h, ofG2_toG2]

lemma lt_toG2 : ∀ a b : Cell, (toG2 a).lt (toG2 b) = cellLt a b := by decide

lemma bne_toG2 : ∀ a b : Cell, (toG2 a != toG2 b) = (a != b) := by decide

lemma ofCounts_toG2 (w k : ℕ) (h : w + k ≤ 3) : toG2 (Cell.ofCounts w k h) = .node [w, k] := by
  have key : ∀ w < 4, ∀ k < 4, w + k ≤ 3 → toG2 (cellOf w k) = .node [w, k] := by decide
  exact key w (by omega) k (by omega) h

abbrev Gnb2 (nb : Dir → Cell) : Dir → GCell := fun i => toG2 (nb i)

lemma nbLtG_toG2 (a b : Dir → Cell) : nbLtG (Gnb2 a) (Gnb2 b) = nbLt a b := by
  simp only [nbLtG, nbLt, bne_toG2, lt_toG2]

lemma foldlG_toG2 (nb : Dir → Cell) : ∀ (l : List (Dir → Dir)) (best : Dir → Cell)
    (sb : Dir → Dir),
    l.foldl (betterG (Gnb2 nb)) (Gnb2 best, sb) =
      (Gnb2 (l.foldl (better' nb) (best, sb)).1, (l.foldl (better' nb) (best, sb)).2) := by
  intro l
  induction l with
  | nil => intro best sb; rfl
  | cons σ l ih =>
    intro best sb
    have h : betterG (Gnb2 nb) (Gnb2 best, sb) σ =
        (Gnb2 (better' nb (best, sb) σ).1, (better' nb (best, sb) σ).2) := by
      unfold betterG better' better
      rw [show permG σ (Gnb2 nb) = Gnb2 (perm σ nb) from rfl, nbLtG_toG2]
      split <;> rfl
    simp only [List.foldl]
    rw [h]
    exact ih _ _

lemma canonG_toG2 (nb : Dir → Cell) : canonG (Gnb2 nb) = Gnb2 (canon nb) := by
  have h : leastOfG (Gnb2 nb) syms = (Gnb2 (leastOf nb syms).1, (leastOf nb syms).2) := by
    unfold syms
    simp only [leastOfG, leastOf]
    exact foldlG_toG2 nb _ _ _
  unfold canonG canon; rw [h]

def botG2 (b : Bot) : GBot 2 := ⟨b.pos, toFin2 b.col⟩

def confG2 {m n : ℕ} (c : Config m n) : GConfig 2 3 := fun i => botG2 (c i)

lemma contentG_conf2 {m n : ℕ} (c : Config m n) (q : ℕ × ℕ) :
    contentG (confG2 c) q = toG2 (contentAt c q) := by
  have hw : countG (confG2 c) q 0 = (whites c q).card := by
    unfold countG whites
    congr 1
    apply Finset.filter_congr
    intro i _
    simp only [confG2, botG2]
    cases (c i).col <;> simp [toFin2]
  have hk : countG (confG2 c) q 1 = (blacks c q).card := by
    unfold countG blacks
    congr 1
    apply Finset.filter_congr
    intro i _
    simp only [confG2, botG2]
    cases (c i).col <;> simp [toFin2]
  unfold contentG contentAt
  rw [ofCounts_toG2]
  simp only [List.ofFn_succ, List.ofFn_zero]
  show GCell.node [countG (confG2 c) q 0, countG (confG2 c) q 1] = _
  rw [hw, hk]

lemma nbhdG_conf2 {m n : ℕ} (c : Config m n) (p : ℕ × ℕ) :
    nbhdG m n (confG2 c) p = Gnb2 (neighbourhood c p) := by
  funext d
  show (match nbrPos m n p d with
    | none => GCell.wall
    | some q => contentG (confG2 c) q) = toG2 (match nbrPos m n p d with
    | none => Cell.wall
    | some q => contentAt c q)
  cases nbrPos m n p d with
  | none => rfl
  | some q => exact contentG_conf2 c q

def viewToG2 (v : View) : GView 2 := ⟨toFin2 v.own, toG2 v.self, Gnb2 v.nb⟩
def viewOfG2 (v : GView 2) : View := ⟨ofFin2 v.own, ofG2 v.self, fun i => ofG2 (v.nb i)⟩

lemma viewOfG2_toG2 (v : View) : viewOfG2 (viewToG2 v) = v := by
  obtain ⟨o, s, nb⟩ := v
  simp only [viewOfG2, viewToG2, ofFin2_toFin2, ofG2_toG2]

lemma viewG_conf2 {m n : ℕ} (c : Config m n) (i : Fin 3) :
    viewG m n (confG2 c) i = viewToG2 (viewOf c i) := by
  unfold viewG viewToG2
  rw [show (confG2 c i).pos = (c i).pos from rfl, nbhdG_conf2, contentG_conf2, canonG_toG2]
  rfl

/-- **The three-robot, two-colour algorithm** (`action4`, with the start `startAll4`) as an
algorithm of the general model. -/
def twoAlgo : GridAlgo where
  robots := 3
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := (toFin2 (action4 (viewOfG2 v)).1, (action4 (viewOfG2 v)).2)
  start m n := confG2 (startAll4 m n)

lemma stepG_conf2 {m n : ℕ} (σ : Fin 3 → Dir → Dir) (c : Config m n) :
    stepG twoAlgo m n σ (confG2 c) = confG2 (stepAdv4 m n σ c) := by
  funext i
  show (let a := twoAlgo.rule (viewG m n (confG2 c) i)
    match a.2 with
    | .stay => (⟨(confG2 c i).pos, a.1⟩ : GBot 2)
    | .step d =>
      match nbrPos m n (confG2 c i).pos (σ i d) with
      | some q => ⟨q, a.1⟩
      | none => ⟨(confG2 c i).pos, a.1⟩) = botG2 (newBot4 m n c i fun d => d.map (σ i))
  erw [viewG_conf2]
  simp only [twoAlgo, viewOfG2_toG2]
  unfold newBot4
  rcases action4 (viewOf c i) with ⟨col, mv⟩
  cases mv with
  | stay => rfl
  | step d =>
    simp only [moveBot, Option.map_some, confG2, botG2]
    cases nbrPos m n (c i).pos (σ i d) <;> rfl

lemma runG_two (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) (σ : ℕ → Fin 3 → Dir → Dir)
    (hσ : AdmissibleG twoAlgo m n σ) :
    ∀ t, runG twoAlgo m n σ t = confG2 (run4 m n (startAll4 m n) t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepG twoAlgo m n (σ t) (runG twoAlgo m n σ t) = confG2 (step4 m n _)
    rw [ih, stepG_conf2, step4_indep m n h t (σ t)]
    intro i
    obtain ⟨h1, h2⟩ := hσ t i
    refine ⟨h1, fun j => ?_⟩
    have h := h2 j
    rw [ih] at h
    erw [nbhdG_conf2, canonG_toG2] at h
    exact toG2_inj h

/-- The designated starts are on the grid. -/
lemma startAll4_onGrid (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) (i : Fin 3) :
    (startAll4 m n i).pos.1 < m ∧ (startAll4 m n i).pos.2 < n := by
  unfold startAll4
  split_ifs <;> fin_cases i <;>
    simp [start3, stripStart, mk3, start, trC, trB, swapP] <;> omega

/-- **The three-robot, two-colour algorithm solves terminating exploration of every grid of
the survey's range**, in the general model. -/
theorem twoAlgo_solves (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    SolvesGrid twoAlgo m n := by
  refine ⟨fun i => startAll4_onGrid m n h i, ?_⟩
  intro σ hσ
  obtain ⟨T, hstop, _, hvis⟩ := explores_terminates_every_grid_two_colours m n h
  refine ⟨T, fun t ht => ?_, ?_⟩
  · rw [runG_two m n h σ hσ, runG_two m n h σ hσ, hstop t ht]
  · intro q hq
    have hq4 := hvis hq
    simp only [visited4, Finset.mem_biUnion, Finset.mem_image] at hq4
    obtain ⟨t, ht, i, hi, hpos⟩ := hq4
    simp only [visitedG, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨t, ht, i, hi, ?_⟩
    rw [runG_two m n h σ hσ]
    exact hpos

end General

end MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery

#print axioms MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery.explores_terminates_every_grid_two_colours
#print axioms MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery.twoAlgo_solves
#print axioms MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery.check3_eq
