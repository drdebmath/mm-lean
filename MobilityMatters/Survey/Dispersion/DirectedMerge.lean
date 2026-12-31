module

public import MobilityMatters.Survey.Dispersion.DirectedEulerian

@[expose] public section

/-!
# Dispersion on directed graphs in `O(φ k² + m)` rounds from every start, `φ = 0` included (hub task #7406)

**Row.** `Claims.dispersion.obligation_Italiano2022Directed_directed_1` over `model_directed`.  Source bound:
`O(φ k² + m)` rounds and `O(k log (k + Δ))` bits ([Italiano2022Directed] Corollary 2, p. 5), with `φ` the deficiency
(p. 4; the paper writes `d`) and `m` the number of arcs.  `DirectedDeficiency.lean` has `max(φ, 1)` in place of `φ`,
`DirectedEulerian.lean` has `φ = 0` for rooted starts only.  Here: the bound of the source, for every start.

**The program is OURS**, not the paper's (Kwek's exploration, §4, with merging of groups).  **Nothing is merged.**
The memory of the row allows a settled robot to keep one register for every label.  So every unsettled robot runs
its own search, on marks shared by all: on a node with a settled robot it uses (or opens) its own register there; on
a node without one, the robot with the least label settles and the others go on.  The search of a robot is then
the search it would make alone (`rep_step`), and each node it has claimed holds a settled robot, so it cannot claim `k`
nodes unsettled (`card_lt`).  The search is that of `DirectedEulerian`; if it is stuck, which needs `φ ≥ 1`, the
search of `DirectedDeficiency` starts at that node.

| statement | Lean name | status |
|---|---|---|
| many searches on shared marks are independent, for any search rule `F` | `rep_step`, `rep_run` | PROVED |
| if every search alone claims `k` nodes within `T` steps, all robots are dispersed after `T` rounds | `disp_of_solo` | PROVED |
| the numbers and tables of the run come from the searches alone | `ok_run` | PROVED |
| one search: `2 m + k` steps at `φ = 0`, else `3 m + 2 k + 3 φ k²` | `solo_time` | PROVED |
| `φ = 0`, every start: dispersed after at most `3 m` rounds; hypotheses `InstanceOk`, deficiency `0` | `merge_time_zero` | PROVED (by our program) |
| every `φ`, every start: at most `5 m + 3 φ k²` rounds; hypothesis `InstanceOk` | `merge_time` | PROVED (by our program) |
| at most `(4 L + 5) (7 k + 6) + 2 L + 3` bits, `L = log₂ (k + Δ_out)`; hypothesis `InstanceOk` | `merge_bits_le` | PROVED (by our program) |
| the row with the time `O(φ k² + m)`, written out | `Directed1Merge`, `directed1_merge` | PROVED (by our program) |
| the row as generated (restated with this time on 27 Dec 2026) | `obligation_Italiano2022Directed_directed_1_merge` | PROVED (by our program) |
| Corollary 2 for Kwek's exploration itself | — | NOT FORMALISED |

`InstanceOk` (strongly connected, `k ≤ n`, distinct labels below `k + k²`) is the class of the model.
-/

namespace MobilityMatters.Survey.Dispersion.DirectedMerge

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedRows (cycleInst cycleInst_ok deg_pos)
open MobilityMatters.Survey.Dispersion.DirectedTime (hd pick pick_eq pick_none pick_spec)
open MobilityMatters.Survey.Dispersion.DirectedDeficiency (indeg deficiency deficiency_eq_zero_iff
  code code_inj code_lt arcsL arcsL_length arcsL_inj mem_arcsL le_maxOut)

/-! ## Many searches on shared marks -/

section generic
variable {R M : Type}

/-- The table of a settled robot: a register for finitely many labels. -/
def Tab (R : Type) : Type := {f : ℕ → Option R // {l | f l ≠ none}.Finite}

theorem none_fin : {l : ℕ | (fun _ => none : ℕ → Option R) l ≠ none}.Finite :=
  Set.finite_empty.subset fun _ h => absurd rfl h

/-- The empty table. -/
def Tab.nil : Tab R := ⟨fun _ => none, none_fin⟩

/-- A robot: settled with its table, or searching with the memory of its search. -/
inductive St (R M : Type) where
  | st (f : Tab R) : St R M
  | ug (σ : M) : St R M

instance : Nonempty (St R M) := ⟨.st Tab.nil⟩

open Classical in
/-- The table of a function with finite support. -/
noncomputable def mkTab (f : ℕ → Option R) : Tab R :=
  if h : {l | f l ≠ none}.Finite then ⟨f, h⟩ else Tab.nil

theorem mkTab_val {f : ℕ → Option R} (h : {l | f l ≠ none}.Finite) : (mkTab f).1 = f := by
  have e : mkTab f = ⟨f, h⟩ := dite_eq_left h
  rw [e]

/-- The table on a node (`P`: the labels and states there), empty without a settled robot. -/
noncomputable def oc (P : Set (ℕ × St R M)) : ℕ → Option R :=
  match pick (fun f : Tab R => ∃ l, (l, St.st f) ∈ P) with
  | some f => f.1
  | none => fun _ => none

/-- The robot with label `l` goes on: there is a settled robot, or a smaller label. -/
def Goes (P : Set (ℕ × St R M)) (l : ℕ) : Prop := (∃ f l', (l', St.st f) ∈ P) ∨ ∃ q ∈ P, q.1 < l

variable (F : ℕ → Option R → M → R × M × Option ℕ)

/-- The table on the node after the searches present there made one step. -/
noncomputable def upd (d : ℕ) (P : Set (ℕ × St R M)) (l : ℕ) : Option R :=
  match pick (fun σ : M => (l, St.ug σ) ∈ P) with
  | some σ => some (F d (oc P l) σ).1
  | none => oc P l

open Classical in
/-- **The rule**: `F d r σ` is the step of a search with memory `σ` on a node of out-degree `d` with register `r`. -/
noncomputable def act (d : ℕ) (P : Set (ℕ × St R M)) (p : ℕ × St R M) : St R M × Option ℕ :=
  match p.2 with
  | .st _ => (.st (mkTab (upd F d P)), none)
  | .ug σ => if Goes P p.1 then (.ug (F d (oc P p.1) σ).2.1, (F d (oc P p.1) σ).2.2)
      else (.st (mkTab (upd F d P)), none)

theorem act_st (d : ℕ) (P : Set (ℕ × St R M)) (l : ℕ) (f : Tab R) :
    act F d P (l, .st f) = (.st (mkTab (upd F d P)), none) := rfl

theorem act_go (d : ℕ) {P : Set (ℕ × St R M)} {l : ℕ} (σ : M) (h : Goes P l) :
    act F d P (l, .ug σ) = (.ug (F d (oc P l) σ).2.1, (F d (oc P l) σ).2.2) := ite_eq_left h

theorem act_new (d : ℕ) {P : Set (ℕ × St R M)} {l : ℕ} (σ : M) (h : ¬ Goes P l) :
    act F d P (l, .ug σ) = (.st (mkTab (upd F d P)), none) := ite_eq_right h

/-! ### The program and its run -/

section
variable (enc : St R M → ℕ)

/-- The state of a register. -/
noncomputable def dec : ℕ → St R M := Function.invFun enc

/-- The labels and states on the node of a view. -/
def vset (V : DView) : Set (ℕ × St R M) :=
  {p | p = (V.label, dec enc V.own) ∨ ∃ q ∈ V.others, p = (q.1, dec enc q.2)}

/-- **The program** of the rule `F`, whose searches start with the memory `σ₀`. -/
noncomputable def prog (σ₀ : M) : DProgram where
  init := enc (.ug σ₀)
  step V := (enc (act F V.outDeg (vset enc V) (V.label, dec enc V.own)).1,
    (act F V.outDeg (vset enc V) (V.label, dec enc V.own)).2)

end

/-- A configuration: node and state of every robot. -/
abbrev Cf (R M : Type) (k n : ℕ) := Fin k → Fin n × St R M

/-- The labels and states on the node `v`. -/
def PP {k n : ℕ} (lab : Fin k → ℕ) (x : Cf R M k n) (v : Fin n) : Set (ℕ × St R M) :=
  {p | ∃ i, (x i).1 = v ∧ p = (lab i, (x i).2)}

/-- One round. -/
noncomputable def nx {k n : ℕ} (G : DiGraph n) (lab : Fin k → ℕ) (x : Cf R M k n) : Cf R M k n := fun i =>
  (moveBy G (x i).1 (act F (G.deg (x i).1) (PP lab x (x i).1) (lab i, (x i).2)).2,
    (act F (G.deg (x i).1) (PP lab x (x i).1) (lab i, (x i).2)).1)

/-- The run on configurations. -/
noncomputable def tr (σ₀ : M) (w : DInstance) : ℕ → Cf R M w.team w.n
  | 0 => fun i => (w.start i, .ug σ₀)
  | t + 1 => nx F w.G w.labels (tr σ₀ w t)

section
variable {enc : St R M → ℕ} (hinj : Function.Injective enc)
include hinj

theorem dec_enc (s : St R M) : dec enc (enc s) = s := Function.leftInverse_invFun hinj s

theorem vset_view (hop : Bool) (w : DInstance) (x : Cf R M w.team w.n) (i : Fin w.team) :
    vset enc (view hop w (fun i => ((x i).1, enc (x i).2)) i) = PP w.labels x (x i).1 := by
  classical
  ext p
  simp only [vset, view, agentsAt, PP, Set.mem_ofPred_eq, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, Finset.mem_univ, true_and, dec_enc hinj]
  constructor
  · rintro (rfl | ⟨q, ⟨i', ⟨h1, -⟩, rfl⟩, rfl⟩)
    · exact ⟨i, rfl, rfl⟩
    · exact ⟨i', h1, by simp only [dec_enc hinj]⟩
  · rintro ⟨i', h1, rfl⟩
    by_cases hi : i' = i
    · subst hi; exact Or.inl rfl
    · exact Or.inr ⟨_, ⟨i', ⟨h1, fun h => hi (Option.some.inj h)⟩, rfl⟩, by simp only [dec_enc hinj]⟩

/-- **The run of the engine is the run on configurations.** -/
theorem run_eq (σ₀ : M) (hop : Bool) (w : DInstance) :
    ∀ t, run hop (prog F enc σ₀) w t = fun i => ((tr F σ₀ w t i).1, enc (tr F σ₀ w t i).2)
  | 0 => rfl
  | t + 1 => by
    funext i
    show round hop (prog F enc σ₀) w (run hop (prog F enc σ₀) w t) i = _
    rw [run_eq σ₀ hop w t]
    set V := view hop w (fun i => ((tr F σ₀ w t i).1, enc (tr F σ₀ w t i).2)) i with hV
    have h1 : vset enc V = PP w.labels (tr F σ₀ w t) (tr F σ₀ w t i).1 := vset_view hinj hop w (tr F σ₀ w t) i
    have h2 : dec enc V.own = (tr F σ₀ w t i).2 := dec_enc hinj _
    have h3 : (prog F enc σ₀).step V =
        (enc (act F (w.G.deg (tr F σ₀ w t i).1) (PP w.labels (tr F σ₀ w t) (tr F σ₀ w t i).1)
            (w.labels i, (tr F σ₀ w t i).2)).1,
          (act F (w.G.deg (tr F σ₀ w t i).1) (PP w.labels (tr F σ₀ w t) (tr F σ₀ w t i).1)
            (w.labels i, (tr F σ₀ w t i).2)).2) := by
      show (enc (act F V.outDeg (vset enc V) (V.label, dec enc V.own)).1,
        (act F V.outDeg (vset enc V) (V.label, dec enc V.own)).2) = _
      rw [h1, h2]
      rfl
    show (moveBy w.G (tr F σ₀ w t i).1 ((prog F enc σ₀).step V).2, ((prog F enc σ₀).step V).1) = _
    rw [h3]
    rfl

end

/-! ### One search alone -/

/-- A search alone: the registers of the nodes (`none`: not claimed), its node, its memory. -/
structure Solo (R M : Type) (n : ℕ) where
  tab : Fin n → Option R
  y : Fin n
  σ : M

/-- One step of a search alone. -/
def so {n : ℕ} (G : DiGraph n) (X : Solo R M n) : Solo R M n :=
  ⟨Function.update X.tab X.y (some (F (G.deg X.y) (X.tab X.y) X.σ).1),
    moveBy G X.y (F (G.deg X.y) (X.tab X.y) X.σ).2.2, (F (G.deg X.y) (X.tab X.y) X.σ).2.1⟩

/-- The search alone from `s`. -/
def sol {n : ℕ} (σ₀ : M) (G : DiGraph n) (s : Fin n) : ℕ → Solo R M n
  | 0 => ⟨fun _ => none, s, σ₀⟩
  | t + 1 => so F G (sol σ₀ G s t)

open Classical in
/-- The claimed nodes. -/
noncomputable def cl {n : ℕ} (X : Solo R M n) : Finset (Fin n) := Finset.univ.filter fun v => X.tab v ≠ none

theorem mem_cl {n : ℕ} {X : Solo R M n} {v : Fin n} : v ∈ cl X ↔ X.tab v ≠ none := by
  unfold cl
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem cl_so {n : ℕ} (G : DiGraph n) (X : Solo R M n) : cl (so F G X) = insert X.y (cl X) := by
  ext v
  rw [mem_cl, Finset.mem_insert, mem_cl]
  show Function.update X.tab X.y _ v ≠ none ↔ _
  by_cases h : v = X.y
  · rw [h, Function.update_self]
    exact ⟨fun _ => Or.inl rfl, fun _ => Option.some_ne_none _⟩
  · rw [Function.update_of_ne h]
    exact ⟨Or.inr, fun h' => h'.resolve_left h⟩

theorem cl_mono {n : ℕ} (σ₀ : M) (G : DiGraph n) (s : Fin n) {t t' : ℕ} (h : t ≤ t') :
    (cl (sol F σ₀ G s t)).card ≤ (cl (sol F σ₀ G s t')).card := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ t' _ ih =>
    refine ih.trans (Finset.card_le_card ?_)
    show _ ⊆ cl (so F G (sol F σ₀ G s t'))
    rw [cl_so]
    exact Finset.subset_insert _ _

theorem cl_succ {n : ℕ} (σ₀ : M) (G : DiGraph n) (s : Fin n) (t : ℕ) :
    (cl (sol F σ₀ G s (t + 1))).card ≤ (cl (sol F σ₀ G s t)).card + 1 := by
  show (cl (so F G (sol F σ₀ G s t))).card ≤ _
  rw [cl_so]
  exact Finset.card_insert_le _ _

/-! ### The searches do not disturb each other -/

section
variable {F}
variable {k n : ℕ} {G : DiGraph n} {lab : Fin k → ℕ}

variable (lab) in
/-- The configuration `x` shows, for every unsettled robot `i`, the state `X i` of its search alone. -/
structure Rep (x : Cf R M k n) (X : Fin k → Solo R M n) : Prop where
  grp : ∀ i σ, (x i).2 = .ug σ → (x i).1 = (X i).y ∧ σ = (X i).σ
  tabv : ∀ i f j σ, (x i).2 = .st f → (x j).2 = .ug σ → f.1 (lab j) = (X j).tab (x i).1
  own : ∀ j σ v, (x j).2 = .ug σ → (X j).tab v ≠ none → ∃ i f, (x i).1 = v ∧ (x i).2 = .st f
  uniq : ∀ i i' f f', (x i).2 = .st f → (x i').2 = .st f' → (x i).1 = (x i').1 → i = i'

theorem oc_st {x : Cf R M k n} {X : Fin k → Solo R M n} (h : Rep lab x X) {i : Fin k} {f : Tab R}
    (hi : (x i).2 = .st f) : oc (PP lab x (x i).1) = f.1 := by
  have h0 : pick (fun f : Tab R => ∃ l, (l, St.st f) ∈ PP lab x (x i).1) = some f := by
    refine pick_eq ⟨lab i, i, rfl, by rw [hi]⟩ ?_
    rintro f' ⟨l, i', h1, h2⟩
    have h3 : (x i').2 = .st f' := (congrArg Prod.snd h2).symm
    have h4 := h.uniq i' i f' f h3 hi h1
    rw [h4, hi] at h3
    exact (St.st.inj h3).symm
  unfold oc
  simp only [h0]

theorem oc_none {x : Cf R M k n} {v : Fin n} (h : ¬ ∃ i f, (x i).1 = v ∧ (x i).2 = .st f) :
    oc (PP lab x v) = fun _ => none := by
  have h0 : pick (fun f : Tab R => ∃ l, (l, St.st f) ∈ PP lab x v) = none := by
    refine pick_none ?_
    rintro f ⟨l, i, h1, h2⟩
    exact h ⟨i, f, h1, (congrArg Prod.snd h2).symm⟩
  unfold oc
  simp only [h0]

/-- The register of an unsettled robot on `v` is that of its search alone. -/
theorem oc_eq {x : Cf R M k n} {X : Fin k → Solo R M n} (h : Rep lab x X) {j : Fin k} {σ : M}
    (hj : (x j).2 = .ug σ) (v : Fin n) : oc (PP lab x v) (lab j) = (X j).tab v := by
  by_cases ho : ∃ i f, (x i).1 = v ∧ (x i).2 = .st f
  · obtain ⟨i, f, h1, hi⟩ := ho
    rw [← h1, oc_st h hi]
    exact h.tabv i f j σ hi hj
  · rw [oc_none ho]
    show none = (X j).tab v
    by_contra hne
    exact ho (h.own j σ v hj fun e => hne e.symm)

theorem upd_other {x : Cf R M k n} {v : Fin n} {l : ℕ} (d : ℕ) (h : ¬ ∃ σ, (l, St.ug σ) ∈ PP lab x v) :
    upd F d (PP lab x v) l = oc (PP lab x v) l := by
  have h0 : pick (fun σ : M => (l, St.ug σ) ∈ PP lab x v) = none := pick_none fun σ h1 => h ⟨σ, h1⟩
  unfold upd
  simp only [h0]

theorem upd_here (hl : Function.Injective lab) {x : Cf R M k n} {X : Fin k → Solo R M n} (h : Rep lab x X)
    {j : Fin k} {σ : M} (hj : (x j).2 = .ug σ) (d : ℕ) :
    upd F d (PP lab x (x j).1) (lab j) = some (F d ((X j).tab (x j).1) σ).1 := by
  have h0 : pick (fun σ : M => (lab j, St.ug σ) ∈ PP lab x (x j).1) = some σ := by
    refine pick_eq ⟨j, rfl, by rw [hj]⟩ ?_
    rintro σ' ⟨i', -, h2⟩
    have h3 : j = i' := hl (congrArg Prod.fst h2)
    have h4 : (x i').2 = .ug σ' := (congrArg Prod.snd h2).symm
    rw [← h3, hj] at h4
    exact (St.ug.inj h4).symm
  have h1 := oc_eq h hj (x j).1
  unfold upd
  simp only [h0, h1]

theorem upd_away (hl : Function.Injective lab) {x : Cf R M k n} {X : Fin k → Solo R M n} (h : Rep lab x X)
    {j : Fin k} {σ : M} (hj : (x j).2 = .ug σ) (d : ℕ) {v : Fin n} (hv : (x j).1 ≠ v) :
    upd F d (PP lab x v) (lab j) = (X j).tab v := by
  rw [upd_other, oc_eq h hj]
  rintro ⟨σ', i', h1, h2⟩
  have h3 : j = i' := hl (congrArg Prod.fst h2)
  exact hv (by rw [h3]; exact h1)

theorem oc_fin (P : Set (ℕ × St R M)) : {l | oc P l ≠ none}.Finite := by
  unfold oc
  cases pick (fun f : Tab R => ∃ l, (l, St.st f) ∈ P) with
  | none => exact none_fin
  | some f => exact f.2

theorem upd_fin (x : Cf R M k n) (v : Fin n) (d : ℕ) : {l | upd F d (PP lab x v) l ≠ none}.Finite := by
  refine Set.Finite.subset ((oc_fin (PP lab x v)).union (Set.finite_range lab)) fun l hl => ?_
  by_cases h : ∃ σ, (l, St.ug σ) ∈ PP lab x v
  · obtain ⟨σ, i, -, h2⟩ := h
    exact Or.inr ⟨i, (congrArg Prod.fst h2).symm⟩
  · left
    have hl' : upd F d (PP lab x v) l ≠ none := hl
    rw [upd_other d h] at hl'
    exact hl'

theorem nx_st {x : Cf R M k n} {i : Fin k} {f : Tab R} (hi : (x i).2 = .st f) :
    nx F G lab x i = ((x i).1, .st (mkTab (upd F (G.deg (x i).1) (PP lab x (x i).1)))) := by
  unfold nx
  rw [hi, act_st]
  rfl

theorem nx_go {x : Cf R M k n} {i : Fin k} {σ : M} (hi : (x i).2 = .ug σ)
    (h : Goes (PP lab x (x i).1) (lab i)) : nx F G lab x i =
      (moveBy G (x i).1 (F (G.deg (x i).1) (oc (PP lab x (x i).1) (lab i)) σ).2.2,
        .ug (F (G.deg (x i).1) (oc (PP lab x (x i).1) (lab i)) σ).2.1) := by
  unfold nx
  rw [hi, act_go F _ σ h]

theorem nx_new {x : Cf R M k n} {i : Fin k} {σ : M} (hi : (x i).2 = .ug σ)
    (h : ¬ Goes (PP lab x (x i).1) (lab i)) :
    nx F G lab x i = ((x i).1, .st (mkTab (upd F (G.deg (x i).1) (PP lab x (x i).1)))) := by
  unfold nx
  rw [hi, act_new F _ σ h]
  rfl

theorem back_ug {x : Cf R M k n} {i : Fin k} {τ : M} (h : (nx F G lab x i).2 = .ug τ) :
    ∃ σ, (x i).2 = .ug σ ∧ Goes (PP lab x (x i).1) (lab i) := by
  cases hs : (x i).2 with
  | st f => rw [nx_st hs] at h; cases h
  | ug σ =>
    by_cases hg : Goes (PP lab x (x i).1) (lab i)
    · exact ⟨σ, rfl, hg⟩
    · rw [nx_new hs hg] at h; cases h

theorem back_st {x : Cf R M k n} {i : Fin k} {f : Tab R} (h : (nx F G lab x i).2 = .st f) :
    (nx F G lab x i).1 = (x i).1 ∧ f = mkTab (upd F (G.deg (x i).1) (PP lab x (x i).1)) ∧
      ((∃ f', (x i).2 = .st f') ∨ ((∃ σ, (x i).2 = .ug σ) ∧ ¬ Goes (PP lab x (x i).1) (lab i))) := by
  cases hs : (x i).2 with
  | st f' =>
    rw [nx_st hs] at h ⊢
    exact ⟨rfl, (St.st.inj h).symm, Or.inl ⟨f', rfl⟩⟩
  | ug σ =>
    by_cases hg : Goes (PP lab x (x i).1) (lab i)
    · rw [nx_go hs hg] at h; cases h
    · rw [nx_new hs hg] at h ⊢
      exact ⟨rfl, (St.st.inj h).symm, Or.inr ⟨⟨σ, rfl⟩, hg⟩⟩

/-- **One round is one step of every search alone.** -/
theorem rep_step (hl : Function.Injective lab) {x : Cf R M k n} {X : Fin k → Solo R M n} (h : Rep lab x X) :
    Rep lab (nx F G lab x) (fun i => so F G (X i)) := by
  classical
  refine ⟨fun i τ hi => ?_, fun i f j τ hi hj => ?_, fun j τ v hj hne => ?_, fun i i' f f' hi hi' he => ?_⟩
  · obtain ⟨σ, h1, hg⟩ := back_ug hi
    obtain ⟨e1, e2⟩ := h.grp i σ h1
    have e3 := oc_eq h h1 (x i).1
    rw [nx_go h1 hg] at hi ⊢
    have e4 := St.ug.inj hi
    rw [← e4, e3, e2]
    show moveBy G (x i).1 (F (G.deg (x i).1) ((X i).tab (x i).1) (X i).σ).2.2 =
        moveBy G (X i).y (F (G.deg (X i).y) ((X i).tab (X i).y) (X i).σ).2.2 ∧
      (F (G.deg (x i).1) ((X i).tab (x i).1) (X i).σ).2.1 =
        (F (G.deg (X i).y) ((X i).tab (X i).y) (X i).σ).2.1
    rw [e1]
    exact ⟨rfl, rfl⟩
  · obtain ⟨p1, p2, -⟩ := back_st hi
    obtain ⟨σ, h1, -⟩ := back_ug hj
    obtain ⟨e1, e2⟩ := h.grp j σ h1
    rw [p1, p2, mkTab_val (upd_fin x _ _)]
    show _ = Function.update (X j).tab (X j).y
      (some (F (G.deg (X j).y) ((X j).tab (X j).y) (X j).σ).1) (x i).1
    by_cases hv : (x j).1 = (x i).1
    · rw [← hv, upd_here hl h h1, e2, e1, Function.update_self]
    · rw [upd_away hl h h1 _ hv, Function.update_of_ne fun e => hv (e1.trans e.symm)]
  · obtain ⟨σ, h1, -⟩ := back_ug hj
    obtain ⟨e1, -⟩ := h.grp j σ h1
    by_cases ho : ∃ i f, (x i).1 = v ∧ (x i).2 = .st f
    · obtain ⟨i, f, o1, o2⟩ := ho
      refine ⟨i, mkTab (upd F (G.deg (x i).1) (PP lab x (x i).1)), ?_, ?_⟩
      · rw [nx_st o2]; exact o1
      · rw [nx_st o2]
    · have hv : v = (X j).y := by
        by_contra hv
        have hne' : Function.update (X j).tab (X j).y
          (some (F (G.deg (X j).y) ((X j).tab (X j).y) (X j).σ).1) v ≠ none := hne
        rw [Function.update_of_ne hv] at hne'
        exact ho (h.own j σ v h1 hne')
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => (x i).1 = v) lab
        ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, e1.trans hv.symm⟩⟩
      have hi₀ := (Finset.mem_filter.1 hi₀).2
      obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, (x i₀).2 = .ug σ₀ := by
        cases hs : (x i₀).2 with
        | st f => exact absurd ⟨i₀, f, hi₀, hs⟩ ho
        | ug σ₀ => exact ⟨σ₀, rfl⟩
      have hg : ¬ Goes (PP lab x (x i₀).1) (lab i₀) := by
        rintro (⟨f, l', i', h2, h3⟩ | ⟨q, ⟨i', h2, rfl⟩, h3⟩)
        · exact ho ⟨i', f, h2.trans hi₀, (congrArg Prod.snd h3).symm⟩
        · exact absurd (hmin i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.trans hi₀⟩)) (not_le.2 h3)
      refine ⟨i₀, mkTab (upd F (G.deg (x i₀).1) (PP lab x (x i₀).1)), ?_, ?_⟩
      · rw [nx_new hσ₀ hg]; exact hi₀
      · rw [nx_new hσ₀ hg]
  · obtain ⟨p1, -, p2⟩ := back_st hi
    obtain ⟨p1', -, p2'⟩ := back_st hi'
    rw [p1, p1'] at he
    rcases p2 with ⟨g, hg⟩ | ⟨-, hg⟩ <;> rcases p2' with ⟨g', hg'⟩ | ⟨-, hg'⟩
    · exact h.uniq i i' g g' hg hg' he
    · exact absurd (Or.inl ⟨g, lab i, i, he, by rw [hg]⟩) hg'
    · exact absurd (Or.inl ⟨g', lab i', i', he.symm, by rw [hg']⟩) hg
    · have h1 : ¬ lab i' < lab i := fun hlt => hg (Or.inr ⟨(lab i', (x i').2), ⟨i', he.symm, rfl⟩, hlt⟩)
      have h2 : ¬ lab i < lab i' := fun hlt => hg' (Or.inr ⟨(lab i, (x i).2), ⟨i, he, rfl⟩, hlt⟩)
      exact hl (by omega)

/-- **An unsettled robot has claimed fewer than `k` nodes**: each of them has a settled robot. -/
theorem card_lt {x : Cf R M k n} {X : Fin k → Solo R M n} (h : Rep lab x X) {j : Fin k} {σ : M}
    (hj : (x j).2 = .ug σ) : (cl (X j)).card < k := by
  classical
  choose f hf using fun v : {v // v ∈ cl (X j)} => h.own j σ v.1 hj (mem_cl.1 v.2)
  have h1 : Function.Injective f := fun v v' e => by
    obtain ⟨-, h2, -⟩ := hf v
    obtain ⟨-, h3, -⟩ := hf v'
    rw [e, h3] at h2
    exact Subtype.ext h2.symm
  have h2 := Fintype.card_lt_of_injective_of_notMem f h1 (b := j) (by
    rintro ⟨v, hv⟩
    obtain ⟨g, -, h3⟩ := hf v
    rw [hv, hj] at h3
    cases h3)
  simpa using h2

end

/-! ### The run -/

section
variable {F}
variable {σ₀ : M} {w : DInstance}

theorem rep_run (hl : Function.Injective w.labels) :
    ∀ t, Rep w.labels (tr F σ₀ w t) (fun i => sol F σ₀ w.G (w.start i) t)
  | 0 => by
    have h0 : ∀ i f, (tr F σ₀ w 0 i).2 ≠ .st f := fun i f h => by
      have h' : (St.ug σ₀ : St R M) = .st f := h
      cases h'
    refine ⟨fun i σ h => ?_, fun i f _ _ h => absurd h (h0 i f), fun j σ v _ h => absurd rfl h,
      fun i _ f _ h => absurd h (h0 i f)⟩
    have h' : (St.ug σ₀ : St R M) = .ug σ := h
    exact ⟨rfl, (St.ug.inj h').symm⟩
  | t + 1 => rep_step hl (rep_run hl t)

/-- If every search alone claims `k` nodes within `T` steps, all robots are settled after `T` rounds. -/
theorem settled_of_solo (hl : Function.Injective w.labels) {T : ℕ}
    (hT : ∀ s, ∃ t ≤ T, w.team ≤ (cl (sol F σ₀ w.G s t)).card) (i : Fin w.team) :
    ∃ f, (tr F σ₀ w T i).2 = .st f := by
  cases hs : (tr F σ₀ w T i).2 with
  | st f => exact ⟨f, rfl⟩
  | ug σ =>
    have h1 := card_lt (rep_run hl T) hs
    obtain ⟨t, h2, h3⟩ := hT (w.start i)
    have h4 := cl_mono F σ₀ w.G (w.start i) h2
    exact absurd h1 (not_lt.2 (h3.trans h4))

theorem stay_of_settled {T : ℕ} (h : ∀ i, ∃ f, (tr F σ₀ w T i).2 = .st f) :
    ∀ s, (∀ i, ∃ f, (tr F σ₀ w (T + s) i).2 = .st f) ∧ ∀ i, (tr F σ₀ w (T + s) i).1 = (tr F σ₀ w T i).1
  | 0 => ⟨h, fun _ => rfl⟩
  | s + 1 => by
    obtain ⟨h1, h2⟩ := stay_of_settled h s
    have h3 : ∀ i, tr F σ₀ w (T + (s + 1)) i = ((tr F σ₀ w (T + s) i).1, _) := fun i => by
      obtain ⟨f, hf⟩ := h1 i
      exact nx_st hf
    exact ⟨fun i => ⟨_, by rw [h3 i]⟩, fun i => by rw [h3 i]; exact h2 i⟩

/-- **From one search alone to the whole team.** -/
theorem disp_of_solo {enc : St R M → ℕ} (hinj : Function.Injective enc) (hop : Bool)
    (hl : Function.Injective w.labels) {T : ℕ}
    (hT : ∀ s, ∃ t ≤ T, w.team ≤ (cl (sol F σ₀ w.G s t)).card) :
    DTimeBound hop (prog F enc σ₀) w T := by
  have h := settled_of_solo hl hT
  refine ⟨T, le_rfl, fun i i' he => ?_, fun t' ht' i => ?_⟩
  · have he' : (run hop (prog F enc σ₀) w T i).1 = (run hop (prog F enc σ₀) w T i').1 := he
    rw [run_eq F hinj] at he'
    obtain ⟨f, hf⟩ := h i
    obtain ⟨f', hf'⟩ := h i'
    exact (rep_run hl T).uniq i i' f f' hf hf' he'
  · obtain ⟨s, rfl⟩ : ∃ s, t' = T + s := ⟨t' - T, by omega⟩
    rw [run_eq F hinj, run_eq F hinj]
    exact (stay_of_settled h s).2 i

/-- What the states of the run may hold: tables with labels of robots and good registers, and good memories. -/
def Ok {k : ℕ} (lab : Fin k → ℕ) (BR : R → Prop) (BM : M → Prop) : St R M → Prop
  | .st f => ∀ l g, f.1 l = some g → (∃ j, lab j = l) ∧ BR g
  | .ug σ => BM σ

/-- **The states of the run come from the searches alone**, up to the step in which they claim `k` nodes. -/
theorem ok_run (hl : Function.Injective w.labels) {BR : R → Prop} {BM : M → Prop} (h0 : BM σ₀)
    (hB : ∀ s t, (cl (sol F σ₀ w.G s t)).card < w.team →
      (∀ v g, (sol F σ₀ w.G s (t + 1)).tab v = some g → BR g) ∧ BM (sol F σ₀ w.G s (t + 1)).σ) :
    ∀ t i, Ok w.labels BR BM (tr F σ₀ w t i).2
  | 0, _ => h0
  | t + 1, i => by
    have ih := ok_run hl h0 hB t
    have hR := rep_run (F := F) (σ₀ := σ₀) hl t
    cases hs : (tr F σ₀ w (t + 1) i).2 with
    | ug τ =>
      obtain ⟨σ, h1, -⟩ := back_ug (F := F) (G := w.G) (lab := w.labels) (x := tr F σ₀ w t) hs
      have h2 := ((rep_run (F := F) (σ₀ := σ₀) hl (t + 1)).grp i τ hs).2
      show BM τ
      rw [h2]
      exact (hB _ t (card_lt hR h1)).2
    | st f =>
      obtain ⟨-, h1, -⟩ := back_st (F := F) (G := w.G) (lab := w.labels) (x := tr F σ₀ w t) hs
      intro l g hlg
      rw [h1, mkTab_val (upd_fin _ _ _)] at hlg
      generalize (tr F σ₀ w t i).1 = v at hlg
      by_cases hu : ∃ σ, (l, St.ug σ) ∈ PP w.labels (tr F σ₀ w t) v
      · obtain ⟨σ, j, h2, h3⟩ := hu
        have h4 : l = w.labels j := congrArg Prod.fst h3
        have h5 : (tr F σ₀ w t j).2 = .ug σ := (congrArg Prod.snd h3).symm
        obtain ⟨e1, e2⟩ := hR.grp j σ h5
        refine ⟨⟨j, h4.symm⟩, (hB _ t (card_lt hR h5)).1 v g ?_⟩
        rw [h4, ← h2, upd_here hl hR h5] at hlg
        rw [← hlg, ← h2]
        have e3 : ∀ X : Solo R M w.n, (so F w.G X).tab X.y =
          some (F (w.G.deg X.y) (X.tab X.y) X.σ).1 := fun X => Function.update_self _ _ _
        have e4 := e3 (sol F σ₀ w.G (w.start j) t)
        rw [e2, e1]
        exact e4
      · rw [upd_other _ hu] at hlg
        by_cases ho : ∃ i f, (tr F σ₀ w t i).1 = v ∧ (tr F σ₀ w t i).2 = .st f
        · obtain ⟨i', f', o1, o2⟩ := ho
          rw [← o1, oc_st hR o2] at hlg
          have h3 := ih i'
          rw [o2] at h3
          exact h3 l g hlg
        · rw [oc_none ho] at hlg
          cases hlg

end

end generic

/-! ## The search: first `DirectedEulerian`, then `DirectedDeficiency` -/

/-- A register of the first or of the second search. -/
inductive Rg where
  | e (g : DirectedEulerian.NR) : Rg
  | k (g : DirectedDeficiency.NR) : Rg

/-- The memory of the first or of the second search. -/
inductive Mm where
  | e (σ : DirectedEulerian.GR) : Mm
  | k (σ : DirectedDeficiency.GR) : Mm

/-- **One step.**  The first search claims, or moves; when every port was taken twice, the second search starts on
this node.  A register of the first search does not count as a claim of the second. -/
noncomputable def FF (d : ℕ) : Option Rg → Mm → Rg × Mm × Option ℕ
  | none, .e σ => (.e ⟨0, 0, 0, σ.e⟩, .e σ, none)
  | some (.e g), .e σ =>
      if g.cur < d ∨ g.rep < d then
        (.e (DirectedEulerian.gst d g σ).1, .e (DirectedEulerian.gst d g σ).2.1, (DirectedEulerian.gst d g σ).2.2)
      else (.k DirectedDeficiency.NR.root, .k DirectedDeficiency.GR.root, none)
  | some (.k g), .e σ => (.k g, .e σ, none)
  | none, .k σ => (.k (DirectedDeficiency.clm σ).1, .k (DirectedDeficiency.clm σ).2, none)
  | some (.e _), .k σ => (.k (DirectedDeficiency.clm σ).1, .k (DirectedDeficiency.clm σ).2, none)
  | some (.k g), .k σ => (.k (DirectedDeficiency.gst d g σ).1, .k (DirectedDeficiency.gst d g σ).2.1,
      (DirectedDeficiency.gst d g σ).2.2)

/-- The memory at the start. -/
def m₀ : Mm := .e ⟨0, false⟩

section solo
variable {n : ℕ} {G : DiGraph n}

/-! ### The first search -/

/-- `X` is the state `S` of the first search. -/
structure EP (S : DirectedEulerian.SS n) (X : Solo Rg Mm n) : Prop where
  y : X.y = S.y
  σ : X.σ = .e S.σ
  tab : ∀ v, X.tab v = if v ∈ S.V then some (.e (S.reg v)) else none

theorem ep_cl {S : DirectedEulerian.SS n} {X : Solo Rg Mm n} (h : EP S X) : cl X = S.V := by
  ext v
  rw [mem_cl, h.tab v]
  by_cases hv : v ∈ S.V
  · rw [ite_eq_left hv]; exact ⟨fun _ => hv, fun _ => Option.some_ne_none _⟩
  · rw [ite_eq_right hv]; exact ⟨fun h => absurd rfl h, fun h => absurd h hv⟩

theorem ep_step {S : DirectedEulerian.SS n} {X : Solo Rg Mm n} (h : EP S X) (hs : ¬ S.Stuck G) :
    EP (DirectedEulerian.stepS G S) (so FF G X) := by
  obtain ⟨tb, y, σ⟩ := X
  obtain ⟨h1, h2, h3⟩ := h
  replace h1 : y = S.y := h1
  have h2 : σ = .e S.σ := h2
  replace h3 : ∀ v, tb v = if v ∈ S.V then some (.e (S.reg v)) else none := h3
  subst h1
  subst h2
  have hX : so FF G ⟨tb, S.y, .e S.σ⟩ = ⟨Function.update tb S.y (some (FF (G.deg S.y) (tb S.y) (.e S.σ)).1),
    moveBy G S.y (FF (G.deg S.y) (tb S.y) (.e S.σ)).2.2, (FF (G.deg S.y) (tb S.y) (.e S.σ)).2.1⟩ := rfl
  by_cases hy : S.y ∈ S.V
  · have ht : tb S.y = some (.e (S.reg S.y)) := (h3 _).trans (ite_eq_left hy)
    have hc : (S.reg S.y).cur < G.deg S.y ∨ (S.reg S.y).rep < G.deg S.y := by
      by_contra hc
      exact hs ⟨hy, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
    have hF : FF (G.deg S.y) (tb S.y) (.e S.σ) = (.e (DirectedEulerian.gst (G.deg S.y) (S.reg S.y) S.σ).1,
        .e (DirectedEulerian.gst (G.deg S.y) (S.reg S.y) S.σ).2.1,
        (DirectedEulerian.gst (G.deg S.y) (S.reg S.y) S.σ).2.2) := by
      rw [ht]; exact ite_eq_left hc
    have hS : DirectedEulerian.stepS G S =
        ⟨S.V, Function.update S.reg S.y (DirectedEulerian.gst (G.deg S.y) (S.reg S.y) S.σ).1,
          moveBy G S.y (DirectedEulerian.gst (G.deg S.y) (S.reg S.y) S.σ).2.2,
          (DirectedEulerian.gst (G.deg S.y) (S.reg S.y) S.σ).2.1⟩ := ite_eq_left hy
    rw [hX, hF, hS]
    refine ⟨rfl, rfl, fun v => ?_⟩
    show Function.update tb S.y (some (.e (DirectedEulerian.gst (G.deg S.y) (S.reg S.y) S.σ).1)) v =
      if v ∈ S.V then some (.e (Function.update S.reg S.y
        (DirectedEulerian.gst (G.deg S.y) (S.reg S.y) S.σ).1 v)) else none
    by_cases hv : v = S.y
    · rw [hv, Function.update_self, Function.update_self, ite_eq_left hy]
    · rw [Function.update_of_ne hv, Function.update_of_ne hv]; exact h3 v
  · have ht : tb S.y = none := (h3 _).trans (ite_eq_right hy)
    have hF : FF (G.deg S.y) (tb S.y) (.e S.σ) = (.e ⟨0, 0, 0, S.σ.e⟩, .e S.σ, none) := by rw [ht]; rfl
    rw [hX, hF, DirectedEulerian.step_claim G hy]
    refine ⟨rfl, rfl, fun v => ?_⟩
    show Function.update tb S.y (some (.e ⟨0, 0, 0, S.σ.e⟩)) v =
      if v ∈ insert S.y S.V then some (.e (Function.update S.reg S.y ⟨0, 0, 0, S.σ.e⟩ v)) else none
    by_cases hv : v = S.y
    · rw [hv, Function.update_self, Function.update_self, ite_eq_left (Finset.mem_insert_self _ _)]
    · rw [Function.update_of_ne hv, Function.update_of_ne hv, h3 v]
      by_cases hm : v ∈ S.V
      · rw [ite_eq_left hm, ite_eq_left (Finset.mem_insert_of_mem hm)]
      · rw [ite_eq_right hm, ite_eq_right fun h => (Finset.mem_insert.1 h).elim hv hm]

theorem sum_upd (f : DirectedEulerian.NR → ℕ) (reg : Fin n → DirectedEulerian.NR) (y : Fin n)
    (g : DirectedEulerian.NR) :
    ∑ v, f (Function.update reg y g v) + f (reg y) = ∑ v, f (reg v) + f g := by
  have h : ∑ v ∈ Finset.univ.erase y, f (Function.update reg y g v) = ∑ v ∈ Finset.univ.erase y, f (reg v) :=
    Finset.sum_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  have h1 : f (Function.update reg y g y) + ∑ v ∈ Finset.univ.erase y, f (Function.update reg y g v) =
      ∑ v, f (Function.update reg y g v) :=
    Finset.add_sum_erase Finset.univ (fun v => f (Function.update reg y g v)) (Finset.mem_univ y)
  have h2 : f (reg y) + ∑ v ∈ Finset.univ.erase y, f (reg v) = ∑ v, f (reg v) :=
    Finset.add_sum_erase Finset.univ (fun v => f (reg v)) (Finset.mem_univ y)
  rw [Function.update_self, h] at h1
  omega

variable (G) in
/-- What holds of the first search on every graph. -/
structure Lgt (S : DirectedEulerian.SS n) : Prop where
  cz : ∀ v, v ∉ S.V → (S.reg v).cur = 0 ∧ (S.reg v).rep = 0
  cdeg : ∀ v, (S.reg v).cur ≤ G.deg v
  rdeg : ∀ v, (S.reg v).rep ≤ G.deg v
  tpl : ∀ v, (S.reg v).tp ≤ G.deg v
  epl : ∀ v, (S.reg v).ep ≤ S.σ.e
  ec : S.σ.e ≤ ∑ v, (S.reg v).cur

theorem lgt_upd {S S' : DirectedEulerian.SS n} {g : DirectedEulerian.NR} (h : Lgt G S)
    (hr : S'.reg = Function.update S.reg S.y g) (hV : ∀ v ∈ S.V, v ∈ S'.V) (hy : S.y ∈ S'.V)
    (c1 : g.cur ≤ G.deg S.y) (c2 : g.rep ≤ G.deg S.y) (c3 : g.tp ≤ G.deg S.y) (c4 : g.ep ≤ S'.σ.e)
    (he : S.σ.e ≤ S'.σ.e) (hec : S'.σ.e + (S.reg S.y).cur ≤ S.σ.e + g.cur) : Lgt G S' := by
  have hn : ∀ v, v ≠ S.y → S'.reg v = S.reg v := fun v hv => by rw [hr, Function.update_of_ne hv]
  have hs : S'.reg S.y = g := by rw [hr, Function.update_self]
  refine ⟨fun v hv => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
  · have h1 : v ≠ S.y := fun e => hv (by rw [e]; exact hy)
    rw [hn v h1]
    exact h.cz v fun h2 => hv (hV v h2)
  · by_cases hv : v = S.y
    · rw [hv, hs]; exact c1
    · rw [hn v hv]; exact h.cdeg v
  · by_cases hv : v = S.y
    · rw [hv, hs]; exact c2
    · rw [hn v hv]; exact h.rdeg v
  · by_cases hv : v = S.y
    · rw [hv, hs]; exact c3
    · rw [hn v hv]; exact h.tpl v
  · by_cases hv : v = S.y
    · rw [hv, hs]; exact c4
    · rw [hn v hv]; exact (h.epl v).trans he
  · have h1 := sum_upd (fun g => g.cur) S.reg S.y g
    have h2 := h.ec
    rw [hr]
    have h1' : ∑ v, (Function.update S.reg S.y g v).cur + (S.reg S.y).cur = ∑ v, (S.reg v).cur + g.cur := h1
    omega

theorem pot_def (S : DirectedEulerian.SS n) : DirectedEulerian.pot S =
    ∑ v, (S.reg v).cur + ∑ v, (S.reg v).rep + S.V.card := rfl

theorem lgt_step {S : DirectedEulerian.SS n} (h : Lgt G S) (hs : ¬ S.Stuck G) :
    Lgt G (DirectedEulerian.stepS G S) ∧
      DirectedEulerian.pot (DirectedEulerian.stepS G S) = DirectedEulerian.pot S + 1 := by
  have a1 := h.cdeg S.y
  have a2 := h.rdeg S.y
  have a3 := h.tpl S.y
  have a4 := h.epl S.y
  by_cases hy : S.y ∈ S.V
  · by_cases hc : (S.reg S.y).cur < G.deg S.y
    · rw [DirectedEulerian.step_launch G hy hc]
      obtain ⟨g, hg⟩ : ∃ g : DirectedEulerian.NR, g = ⟨(S.reg S.y).cur + 1, (S.reg S.y).rep,
        if (S.reg S.y).ep = DirectedEulerian.Ep S.σ then (S.reg S.y).cur else (S.reg S.y).tp,
        (S.reg S.y).ep⟩ := ⟨_, rfl⟩
      have hr : (DirectedEulerian.launchS G S).reg = Function.update S.reg S.y g := by rw [hg]; rfl
      have g1 : g.cur = (S.reg S.y).cur + 1 := by rw [hg]
      have g2 : g.rep = (S.reg S.y).rep := by rw [hg]
      have g3 : g.tp ≤ G.deg S.y := by
        rw [hg]
        show (if (S.reg S.y).ep = DirectedEulerian.Ep S.σ then (S.reg S.y).cur else (S.reg S.y).tp) ≤ _
        split_ifs <;> omega
      have g4 : g.ep = (S.reg S.y).ep := by rw [hg]
      have hE : (DirectedEulerian.launchS G S).σ.e = DirectedEulerian.Ep S.σ := rfl
      have hE1 := DirectedEulerian.le_Ep S.σ
      have hE2 : DirectedEulerian.Ep S.σ ≤ S.σ.e + 1 := by unfold DirectedEulerian.Ep; split_ifs <;> omega
      refine ⟨lgt_upd h hr (fun v hv => hv) hy (by omega) (by omega) g3 (by omega) (by omega) (by omega), ?_⟩
      have s1 := sum_upd (fun g => g.cur) S.reg S.y g
      have s2 := sum_upd (fun g => g.rep) S.reg S.y g
      have s1' : ∑ v, (Function.update S.reg S.y g v).cur + (S.reg S.y).cur = ∑ v, (S.reg v).cur + g.cur := s1
      have s2' : ∑ v, (Function.update S.reg S.y g v).rep + (S.reg S.y).rep = ∑ v, (S.reg v).rep + g.rep := s2
      have hV : (DirectedEulerian.launchS G S).V = S.V := rfl
      rw [pot_def, pot_def, hr, hV]
      omega
    · by_cases hc' : (S.reg S.y).rep < G.deg S.y
      · rw [DirectedEulerian.step_replay G hy hc hc']
        obtain ⟨g, hg⟩ : ∃ g : DirectedEulerian.NR, g = ⟨(S.reg S.y).cur, (S.reg S.y).rep + 1, (S.reg S.y).tp,
          (S.reg S.y).ep⟩ := ⟨_, rfl⟩
        have hr : (DirectedEulerian.replayS G S).reg = Function.update S.reg S.y g := by rw [hg]; rfl
        have g1 : g.cur = (S.reg S.y).cur := by rw [hg]
        have g2 : g.rep = (S.reg S.y).rep + 1 := by rw [hg]
        have g3 : g.tp = (S.reg S.y).tp := by rw [hg]
        have g4 : g.ep = (S.reg S.y).ep := by rw [hg]
        have hE : (DirectedEulerian.replayS G S).σ.e = S.σ.e := rfl
        refine ⟨lgt_upd h hr (fun v hv => hv) hy (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), ?_⟩
        have s1 := sum_upd (fun g => g.cur) S.reg S.y g
        have s2 := sum_upd (fun g => g.rep) S.reg S.y g
        have s1' : ∑ v, (Function.update S.reg S.y g v).cur + (S.reg S.y).cur = ∑ v, (S.reg v).cur + g.cur := s1
        have s2' : ∑ v, (Function.update S.reg S.y g v).rep + (S.reg S.y).rep = ∑ v, (S.reg v).rep + g.rep := s2
        have hV : (DirectedEulerian.replayS G S).V = S.V := rfl
        rw [pot_def, pot_def, hr, hV]
        omega
      · exact absurd ⟨hy, hc, hc'⟩ hs
  · rw [DirectedEulerian.step_claim G hy]
    obtain ⟨z1, z2⟩ := h.cz _ hy
    obtain ⟨g, hg⟩ : ∃ g : DirectedEulerian.NR, g = ⟨0, 0, 0, S.σ.e⟩ := ⟨_, rfl⟩
    have hr : (DirectedEulerian.claimS S).reg = Function.update S.reg S.y g := by rw [hg]; rfl
    have g1 : g.cur = 0 := by rw [hg]
    have g2 : g.rep = 0 := by rw [hg]
    have g3 : g.tp = 0 := by rw [hg]
    have g4 : g.ep = S.σ.e := by rw [hg]
    have hE : (DirectedEulerian.claimS S).σ.e = S.σ.e := rfl
    refine ⟨lgt_upd h hr (fun v hv => Finset.mem_insert_of_mem hv) (Finset.mem_insert_self _ _) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
    have s1 := sum_upd (fun g => g.cur) S.reg S.y g
    have s2 := sum_upd (fun g => g.rep) S.reg S.y g
    have s1' : ∑ v, (Function.update S.reg S.y g v).cur + (S.reg S.y).cur = ∑ v, (S.reg v).cur + g.cur := s1
    have s2' : ∑ v, (Function.update S.reg S.y g v).rep + (S.reg S.y).rep = ∑ v, (S.reg v).rep + g.rep := s2
    have hV : (DirectedEulerian.claimS S).V.card = S.V.card + 1 := Finset.card_insert_of_notMem hy
    rw [pot_def, pot_def, hr, hV]
    omega

theorem lgt_pot {S : DirectedEulerian.SS n} (h : Lgt G S) :
    DirectedEulerian.pot S ≤ 2 * G.arcs + S.V.card := by
  have h1 : ∑ v, (S.reg v).cur ≤ G.arcs := Finset.sum_le_sum fun v _ => h.cdeg v
  have h2 : ∑ v, (S.reg v).rep ≤ G.arcs := Finset.sum_le_sum fun v _ => h.rdeg v
  rw [pot_def]
  omega

variable (G) in
/-- An Eulerian graph with a port on every node. -/
def Eul : Prop := (∀ v, 0 < G.deg v) ∧ ∀ v, indeg G v = G.deg v

variable (G) in
/-- The first search from `s` after `t` steps. -/
structure ERun (s : Fin n) (t : ℕ) (S : DirectedEulerian.SS n) : Prop where
  ep : EP S (sol FF m₀ G s t)
  lgt : Lgt G S
  pot : DirectedEulerian.pot S = t
  inv : Eul G → S = DirectedEulerian.preS s ∨ ∃ z, DirectedEulerian.Inv G s S z

theorem e_zero (s : Fin n) : ERun G s 0 (DirectedEulerian.preS s) := by
  have hV : (DirectedEulerian.preS s).V = ∅ := rfl
  have hr : ∀ v, (DirectedEulerian.preS s).reg v = ⟨0, 0, 0, 0⟩ := fun _ => rfl
  refine ⟨⟨rfl, rfl, fun v => ?_⟩, ⟨fun v _ => ⟨rfl, rfl⟩, fun v => Nat.zero_le _, fun v => Nat.zero_le _,
    fun v => Nat.zero_le _, fun v => le_rfl, Nat.zero_le _⟩, ?_, fun _ => Or.inl rfl⟩
  · rw [hV, ite_eq_right (Finset.notMem_empty v)]; rfl
  · rw [pot_def, hV, Finset.card_empty, Finset.sum_eq_zero fun v _ => by rw [hr v],
      Finset.sum_eq_zero fun v _ => by rw [hr v]]
    rfl

/-- The first search runs, or it was stuck before. -/
theorem e_run (s : Fin n) : ∀ t, (∃ S, ERun G s t S) ∨ ∃ t₀ < t, ∃ S, ERun G s t₀ S ∧ S.Stuck G
  | 0 => Or.inl ⟨_, e_zero s⟩
  | t + 1 => by
    rcases e_run s t with ⟨S, h⟩ | ⟨t₀, h1, h2⟩
    · by_cases hs : S.Stuck G
      · exact Or.inr ⟨t, Nat.lt_succ_self _, S, h, hs⟩
      · obtain ⟨h3, h4⟩ := lgt_step h.lgt hs
        refine Or.inl ⟨_, ep_step h.ep hs, h3, by rw [h4, h.pot], fun hE => Or.inr ?_⟩
        rcases h.inv hE with h5 | ⟨z, h5⟩
        · rw [h5, DirectedEulerian.pre_step]
          exact ⟨_, DirectedEulerian.inv_init hE.1 s⟩
        · obtain ⟨z', h6, -⟩ := DirectedEulerian.inv_step hE.1 hE.2 h5 hs
          exact ⟨z', h6⟩
    · exact Or.inr ⟨t₀, by omega, h2⟩

/-- **On an Eulerian graph a stuck first search has claimed every node.** -/
theorem e_stuck (hsc : G.StronglyConnected) (hE : Eul G) {s : Fin n} {t : ℕ} {S : DirectedEulerian.SS n}
    (h : ERun G s t S) (hs : S.Stuck G) : S.V.card = n := by
  rcases h.inv hE with h1 | ⟨z, h1⟩
  · have h2 := hs.1
    rw [h1] at h2
    exact absurd h2 (Finset.notMem_empty _)
  · rw [Finset.eq_univ_iff_forall.2 (DirectedEulerian.stuck_all hE.1 hE.2 hsc h1 hs), Finset.card_univ,
      Fintype.card_fin]

/-! ### The second search -/

/-- The numbers of a register of the first search. -/
def EB (B : ℕ) (g : DirectedEulerian.NR) : Prop := g.cur ≤ B ∧ g.rep ≤ B ∧ g.tp ≤ B ∧ g.ep ≤ B

/-- `X` is the state `S` of the second search; the registers left from the first one are at most `B`. -/
structure KP (B : ℕ) (S : DirectedDeficiency.SS n) (X : Solo Rg Mm n) : Prop where
  y : X.y = S.y
  σ : X.σ = .k S.σ
  tin : ∀ v ∈ S.V, X.tab v = some (.k (S.reg v))
  tout : ∀ v, v ∉ S.V → ∀ g, X.tab v ≠ some (.k g)
  old : ∀ v g, X.tab v = some (.e g) → EB B g

theorem kp_cl {B : ℕ} {S : DirectedDeficiency.SS n} {X : Solo Rg Mm n} (h : KP B S X) :
    S.V.card ≤ (cl X).card :=
  Finset.card_le_card fun v hv => mem_cl.2 (by rw [h.tin v hv]; exact Option.some_ne_none _)

theorem kp_start {B : ℕ} {S : DirectedEulerian.SS n} {X : Solo Rg Mm n} (h : EP S X) (hs : S.Stuck G)
    (hB : ∀ v g, X.tab v = some (.e g) → EB B g) : KP B (DirectedDeficiency.initS S.y) (so FF G X) := by
  obtain ⟨tb, y, σ⟩ := X
  obtain ⟨h1, h2, h3⟩ := h
  replace h1 : y = S.y := h1
  have h2 : σ = .e S.σ := h2
  replace h3 : ∀ v, tb v = if v ∈ S.V then some (.e (S.reg v)) else none := h3
  replace hB : ∀ v g, tb v = some (.e g) → EB B g := hB
  subst h1
  subst h2
  obtain ⟨hy, s1, s2⟩ := hs
  have ht : tb S.y = some (.e (S.reg S.y)) := (h3 _).trans (ite_eq_left hy)
  have hF : FF (G.deg S.y) (tb S.y) (.e S.σ) =
      (.k DirectedDeficiency.NR.root, .k DirectedDeficiency.GR.root, none) := by
    rw [ht]; exact ite_eq_right fun h => h.elim s1 s2
  have hX : so FF G ⟨tb, S.y, .e S.σ⟩ = ⟨Function.update tb S.y (some (FF (G.deg S.y) (tb S.y) (.e S.σ)).1),
    moveBy G S.y (FF (G.deg S.y) (tb S.y) (.e S.σ)).2.2, (FF (G.deg S.y) (tb S.y) (.e S.σ)).2.1⟩ := rfl
  have hV : ∀ v, v ∈ (DirectedDeficiency.initS S.y).V ↔ v = S.y := fun v => Finset.mem_singleton
  rw [hX, hF]
  refine ⟨rfl, rfl, fun v hv => ?_, fun v hv g => ?_, fun v g hv => ?_⟩
  · show Function.update tb S.y (some (.k DirectedDeficiency.NR.root)) v = some (.k DirectedDeficiency.NR.root)
    rw [(hV v).1 hv, Function.update_self]
  · show Function.update tb S.y (some (.k DirectedDeficiency.NR.root)) v ≠ _
    rw [Function.update_of_ne fun e => hv ((hV v).2 e), h3 v]
    split_ifs <;> simp
  · have hv' : Function.update tb S.y (some (.k DirectedDeficiency.NR.root)) v = some (.e g) := hv
    by_cases e : v = S.y
    · rw [e, Function.update_self] at hv'
      cases hv'
    · rw [Function.update_of_ne e] at hv'
      exact hB v g hv'

theorem kp_step {B : ℕ} {S : DirectedDeficiency.SS n} {X : Solo Rg Mm n} (h : KP B S X) :
    KP B (DirectedDeficiency.stepS G S) (so FF G X) := by
  obtain ⟨tb, y, σ⟩ := X
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  replace h1 : y = S.y := h1
  have h2 : σ = .k S.σ := h2
  replace h3 : ∀ v ∈ S.V, tb v = some (.k (S.reg v)) := h3
  replace h4 : ∀ v, v ∉ S.V → ∀ g, tb v ≠ some (.k g) := h4
  replace h5 : ∀ v g, tb v = some (.e g) → EB B g := h5
  subst h1
  subst h2
  have hX : so FF G ⟨tb, S.y, .k S.σ⟩ = ⟨Function.update tb S.y (some (FF (G.deg S.y) (tb S.y) (.k S.σ)).1),
    moveBy G S.y (FF (G.deg S.y) (tb S.y) (.k S.σ)).2.2, (FF (G.deg S.y) (tb S.y) (.k S.σ)).2.1⟩ := rfl
  have hold : ∀ (r : DirectedDeficiency.NR) (v : Fin n) (g : DirectedEulerian.NR),
      Function.update tb S.y (some (.k r)) v = some (.e g) → EB B g := by
    intro r v g hv
    by_cases e : v = S.y
    · rw [e, Function.update_self] at hv
      cases hv
    · rw [Function.update_of_ne e] at hv
      exact h5 v g hv
  by_cases hy : S.y ∈ S.V
  · obtain ⟨a, ha⟩ : ∃ a, a = DirectedDeficiency.gst (G.deg S.y) (S.reg S.y) S.σ := ⟨_, rfl⟩
    have hF : FF (G.deg S.y) (tb S.y) (.k S.σ) = (.k a.1, .k a.2.1, a.2.2) := by
      rw [h3 _ hy, ha]; rfl
    have hS : DirectedDeficiency.stepS G S = ⟨S.V, Function.update S.reg S.y a.1, moveBy G S.y a.2.2, a.2.1⟩ := by
      unfold DirectedDeficiency.stepS
      rw [ite_eq_left hy, ha]
    rw [hX, hF, hS]
    refine ⟨rfl, rfl, fun v hv => ?_, fun v hv g => ?_, hold a.1⟩
    · show Function.update tb S.y (some (.k a.1)) v = some (.k (Function.update S.reg S.y a.1 v))
      by_cases e : v = S.y
      · rw [e, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h3 v hv
    · have hv : v ∉ S.V := hv
      show Function.update tb S.y (some (.k a.1)) v ≠ _
      rw [Function.update_of_ne fun e => hv (by rw [e]; exact hy)]
      exact h4 v hv g
  · obtain ⟨a, ha⟩ : ∃ a, a = DirectedDeficiency.clm S.σ := ⟨_, rfl⟩
    have hF : FF (G.deg S.y) (tb S.y) (.k S.σ) = (.k a.1, .k a.2, none) := by
      cases ht : tb S.y with
      | none => rw [ha]; rfl
      | some r =>
        cases r with
        | e g => rw [ha]; rfl
        | k g => exact absurd ht (h4 _ hy g)
    have hS : DirectedDeficiency.stepS G S = ⟨insert S.y S.V, Function.update S.reg S.y a.1, S.y, a.2⟩ := by
      rw [DirectedDeficiency.step_claim hy, ha]; rfl
    rw [hX, hF, hS]
    refine ⟨rfl, rfl, fun v hv => ?_, fun v hv g => ?_, hold a.1⟩
    · show Function.update tb S.y (some (.k a.1)) v = some (.k (Function.update S.reg S.y a.1 v))
      by_cases e : v = S.y
      · rw [e, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact h3 v ((Finset.mem_insert.1 hv).resolve_left e)
    · have hv : v ∉ insert S.y S.V := hv
      show Function.update tb S.y (some (.k a.1)) v ≠ _
      rw [Function.update_of_ne fun e => hv (by rw [e]; exact Finset.mem_insert_self _ _)]
      exact h4 v (fun h => hv (Finset.mem_insert_of_mem h)) g

/-- The ports stored by the second search are at most `D`. -/
def Aux (D : ℕ) (S : DirectedDeficiency.SS n) : Prop := (∀ v, (S.reg v).nxt ≤ D) ∧ S.σ.pp ≤ D

theorem gst_aux {d D : ℕ} {g : DirectedDeficiency.NR} {σ : DirectedDeficiency.GR} (hd : d ≤ D) (h1 : g.nxt ≤ D)
    (h2 : σ.pp ≤ D) (h3 : ∀ a p b, (a, p, b) ∈ σ.E → p ≤ D) :
    (DirectedDeficiency.gst d g σ).1.nxt ≤ D ∧ (DirectedDeficiency.gst d g σ).2.1.pp ≤ D := by
  by_cases hlt : g.cur < d
  · have e : DirectedDeficiency.gst d g σ = _ := ite_eq_left hlt
    rw [e]
    exact ⟨hlt.le.trans hd, hlt.le.trans hd⟩
  · unfold DirectedDeficiency.gst
    rw [ite_eq_right hlt]
    cases hq : pick (DirectedDeficiency.Hop (σ.inc g.num) σ.O g.num) with
    | none => exact ⟨h1, h2⟩
    | some p =>
      obtain ⟨m, b, hp, -⟩ := pick_spec hq
      have hp' : p ≤ D := by
        unfold DirectedDeficiency.GR.inc at hp
        split_ifs at hp
        · exact h3 _ _ _ hp
        · rcases List.mem_cons.1 hp with e | hp
          · have e' : p = σ.pp := congrArg (fun t => t.2.1) e
            rw [e']; exact h2
          · exact h3 _ _ _ hp
      exact ⟨hp', hp'⟩

theorem aux_step {D : ℕ} (hD : ∀ v, G.deg v ≤ D) {S : DirectedDeficiency.SS n} (hI : DirectedDeficiency.Inv G S)
    (h : Aux D S) : Aux D (DirectedDeficiency.stepS G S) := by
  obtain ⟨h1, h2⟩ := h
  by_cases hy : S.y ∈ S.V
  · obtain ⟨a1, a2⟩ := gst_aux (hD S.y) (h1 S.y) h2 fun a p b hab => by
      obtain ⟨u, -, -, h3, -⟩ := hI.snd a p b hab
      exact h3.le.trans ((hI.cdeg u).trans (hD u))
    unfold DirectedDeficiency.stepS
    rw [ite_eq_left hy]
    refine ⟨fun v => ?_, a2⟩
    show (Function.update S.reg S.y (DirectedDeficiency.gst (G.deg S.y) (S.reg S.y) S.σ).1 v).nxt ≤ D
    by_cases hv : v = S.y
    · rw [hv, Function.update_self]; exact a1
    · rw [Function.update_of_ne hv]; exact h1 v
  · rw [DirectedDeficiency.step_claim hy]
    refine ⟨fun v => ?_, Nat.zero_le _⟩
    show (Function.update S.reg S.y (DirectedDeficiency.clm S.σ).1 v).nxt ≤ D
    by_cases hv : v = S.y
    · rw [hv, Function.update_self]; exact Nat.zero_le _
    · rw [Function.update_of_ne hv]; exact h1 v

/-- The second search from step `t₁` on: it runs, or `k ≤ n` nodes were claimed before. -/
theorem k_run {B D k : ℕ} (hD : ∀ v, G.deg v ≤ D) (hdeg : ∀ v, 0 < G.deg v) (hsc : G.StronglyConnected)
    (hkn : k ≤ n) {s z : Fin n} {t₁ : ℕ} (h : KP B (DirectedDeficiency.initS z) (sol FF m₀ G s t₁)) :
    ∀ a, (∃ a' < a, k ≤ (cl (sol FF m₀ G s (t₁ + a'))).card) ∨ ∃ S, KP B S (sol FF m₀ G s (t₁ + a)) ∧
      DirectedDeficiency.Inv G S ∧ DirectedDeficiency.Good G S a ∧ Aux D S
  | 0 => Or.inr ⟨_, h, DirectedDeficiency.inv_init hdeg z, DirectedDeficiency.good_init hdeg z,
      fun _ => Nat.zero_le _, Nat.zero_le _⟩
  | a + 1 => by
    rcases k_run hD hdeg hsc hkn h a with ⟨a', h1, h2⟩ | ⟨S, h1, h2, h3, h4⟩
    · exact Or.inl ⟨a', by omega, h2⟩
    · by_cases hk : k ≤ (cl (sol FF m₀ G s (t₁ + a))).card
      · exact Or.inl ⟨a, Nat.lt_succ_self _, hk⟩
      · have hs : ¬ S.Stuck G := by
          intro hs
          have h5 := DirectedDeficiency.all_claimed_of_stuck hsc h2 hs
          have h6 := kp_cl h1
          rw [Finset.eq_univ_iff_forall.2 h5, Finset.card_univ, Fintype.card_fin] at h6
          exact hk (hkn.trans h6)
        exact Or.inr ⟨_, kp_step h1, DirectedDeficiency.inv_step hdeg h2 hs,
          DirectedDeficiency.good_step hdeg h2 hs h3, aux_step hD h2 h4⟩

/-! ### The time of one search -/

/-- The numbers of the first search are small. -/
theorem e_bdd {D k : ℕ} (hD : ∀ v, G.deg v ≤ D) {S : DirectedEulerian.SS n} {X : Solo Rg Mm n} (h : EP S X)
    (hL : Lgt G S) (hk : S.V.card ≤ k) :
    (∀ v g, X.tab v = some (.e g) → EB (k * D + D) g) ∧ S.σ.e ≤ k * D + D := by
  have he : S.σ.e ≤ k * D := by
    refine hL.ec.trans ?_
    rw [← Finset.sum_subset (f := fun v => (S.reg v).cur) (Finset.subset_univ S.V) fun v _ hv => (hL.cz v hv).1]
    have h3 := Finset.sum_le_card_nsmul S.V (fun v => (S.reg v).cur) D fun v _ => (hL.cdeg v).trans (hD v)
    rw [smul_eq_mul] at h3
    exact h3.trans (Nat.mul_le_mul_right _ hk)
  refine ⟨fun v g hv => ?_, by omega⟩
  rw [h.tab v] at hv
  split_ifs at hv with hm
  have e : S.reg v = g := Rg.e.inj (Option.some.inj hv)
  rw [← e]
  have b1 := (hL.cdeg v).trans (hD v)
  have b2 := (hL.rdeg v).trans (hD v)
  have b3 := (hL.tpl v).trans (hD v)
  have b4 := hL.epl v
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **One search alone claims `k ≤ n` nodes** within `2 m + k` steps at deficiency `0`, and within
`3 m + 2 k + 3 φ k²` steps otherwise. -/
theorem solo_time {k : ℕ} (hsc : G.StronglyConnected) (hdeg : 2 ≤ n → ∀ v, 0 < G.deg v) (hkn : k ≤ n)
    (s : Fin n) :
    (∃ t ≤ 2 * G.arcs + k, k ≤ (cl (sol FF m₀ G s t)).card) ∨
      (1 ≤ deficiency G ∧ ∃ t ≤ 3 * G.arcs + 2 * k + 3 * (deficiency G * k ^ 2),
        k ≤ (cl (sol FF m₀ G s t)).card) := by
  rcases e_run (G := G) s (2 * G.arcs + k) with ⟨S, h⟩ | ⟨t₀, ht₀, S, h, hs⟩
  · left
    refine ⟨_, le_rfl, ?_⟩
    have h1 := lgt_pot h.lgt
    rw [h.pot] at h1
    rw [ep_cl h.ep]
    omega
  · by_cases hk : k ≤ S.V.card
    · exact Or.inl ⟨t₀, ht₀.le, by rw [ep_cl h.ep]; exact hk⟩
    have hpos : 0 < S.V.card := Finset.card_pos.2 ⟨_, hs.1⟩
    have hdeg := hdeg (by omega)
    right
    have hphi : 1 ≤ deficiency G := by
      by_contra h0
      have h1 := e_stuck hsc ⟨hdeg, (deficiency_eq_zero_iff G).1 (by omega)⟩ h hs
      omega
    refine ⟨hphi, ?_⟩
    have hD : ∀ v, G.deg v ≤ G.maxOut := fun v => Finset.le_sup (f := G.deg) (Finset.mem_univ v)
    have hK := kp_start (G := G) h.ep hs (e_bdd hD h.ep h.lgt (not_le.1 hk).le).1
    have hK' : KP _ (DirectedDeficiency.initS S.y) (sol FF m₀ G s (t₀ + 1)) := hK
    have h2 : 1 * k ^ 2 ≤ deficiency G * k ^ 2 := Nat.mul_le_mul_right _ hphi
    rcases k_run hD hdeg hsc hkn hK' (G.arcs + k + (deficiency G + 2) * k ^ 2) with
      ⟨a', h3, h4⟩ | ⟨S', h3, h4, h5, -⟩
    · refine ⟨_, ?_, h4⟩
      rw [Nat.add_mul] at h3
      omega
    · refine ⟨t₀ + 1 + (G.arcs + k + (deficiency G + 2) * k ^ 2), ?_, ?_⟩
      · rw [Nat.add_mul]; omega
      · refine le_trans ?_ (kp_cl h3)
        by_contra hlt
        have h6 := DirectedDeficiency.steps_le h4 h5
        have h7 : ∑ v ∈ S'.V, G.deg v ≤ G.arcs := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have h8 : DirectedDeficiency.phiS G S' ≤ deficiency G :=
          (DirectedDeficiency.phiS_le_def h4).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
        have h9 : S'.V.card ≤ k := by omega
        have h10 : (DirectedDeficiency.phiS G S' + 2) * S'.V.card * S'.V.card ≤ (deficiency G + 2) * k ^ 2 := by
          rw [pow_two, Nat.mul_assoc]
          exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul h9 h9)
        omega

end solo

/-! ## The registers -/

/-- The numbers of a register. -/
def rl : Rg → List ℕ
  | .e g => [0, g.cur, g.rep, g.tp, g.ep]
  | .k g => [1, g.num, g.cur, g.nxt, 0]

theorem rl_length (g : Rg) : (rl g).length = 5 := by cases g <;> rfl

theorem rl_inj {g g' : Rg} (h : rl g = rl g') : g = g' := by
  rcases g with ⟨⟨a, b, c, d⟩⟩ | ⟨⟨a, b, c⟩⟩ <;> rcases g' with ⟨⟨a', b', c', d'⟩⟩ | ⟨⟨a', b', c'⟩⟩
  · simp only [rl, List.cons.injEq, true_and, and_true] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  · simp [rl] at h
  · simp [rl] at h
  · simp only [rl, List.cons.injEq, true_and, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-- The numbers of a memory. -/
def ml : Mm → List ℕ
  | .e σ => [0, σ.e, if σ.md = true then 1 else 0]
  | .k σ => 1 :: σ.c :: σ.pa :: σ.pp :: σ.E.length :: (arcsL σ.E ++ σ.O)

theorem ml_inj {σ σ' : Mm} (h : ml σ = ml σ') : σ = σ' := by
  cases σ with
  | e σ =>
    cases σ' with
    | e σ' =>
      obtain ⟨a, b⟩ := σ
      obtain ⟨a', b'⟩ := σ'
      cases b <;> cases b' <;> simp [ml] at h <;> subst h <;> rfl
    | k σ' =>
      simp only [ml, List.cons.injEq] at h
      exact absurd h.1 (by norm_num)
  | k σ =>
    cases σ' with
    | e σ' =>
      simp only [ml, List.cons.injEq] at h
      exact absurd h.1 (by norm_num)
    | k σ' =>
      obtain ⟨c, E, O, pa, pp⟩ := σ
      obtain ⟨c', E', O', pa', pp'⟩ := σ'
      simp only [ml, List.cons.injEq] at h
      obtain ⟨-, rfl, rfl, rfl, hE, h⟩ := h
      obtain ⟨h1, rfl⟩ := List.append_inj h (by rw [arcsL_length, arcsL_length, hE])
      have h2 := arcsL_inj _ _ h1
      subst h2
      rfl

/-- The entries of a table. -/
noncomputable def prs (f : Tab Rg) : List (ℕ × Rg) :=
  f.2.toFinset.toList.map fun l => (l, (f.1 l).getD (.e ⟨0, 0, 0, 0⟩))

theorem mem_prs {f : Tab Rg} {l : ℕ} {g : Rg} : (l, g) ∈ prs f ↔ f.1 l = some g := by
  unfold prs
  rw [List.mem_map]
  constructor
  · rintro ⟨l', h1, h2⟩
    have h3 : f.1 l' ≠ none := f.2.mem_toFinset.1 (Finset.mem_toList.1 h1)
    obtain ⟨g', hg⟩ := Option.ne_none_iff_exists'.1 h3
    rw [hg] at h2
    have e1 : l' = l := congrArg Prod.fst h2
    have e2 : g' = g := congrArg Prod.snd h2
    rw [← e1, hg, e2]
  · intro h
    refine ⟨l, Finset.mem_toList.2 (f.2.mem_toFinset.2 ?_), ?_⟩
    · show f.1 l ≠ none
      rw [h]; exact Option.some_ne_none g
    · rw [h]; rfl

theorem prs_inj {f f' : Tab Rg} (h : prs f = prs f') : f = f' := by
  refine Subtype.ext (funext fun l => ?_)
  rcases h1 : f.1 l with _ | g
  · rcases h2 : f'.1 l with _ | g
    · rfl
    · have h3 := mem_prs.2 h2
      rw [← h] at h3
      rw [mem_prs.1 h3] at h1
      cases h1
  · have h3 := mem_prs.2 h1
    rw [h] at h3
    exact (mem_prs.1 h3).symm

/-- The numbers of a list of entries. -/
def flT : List (ℕ × Rg) → List ℕ
  | [] => []
  | p :: T => p.1 :: (rl p.2 ++ flT T)

theorem flT_length : ∀ T, (flT T).length = 6 * T.length
  | [] => rfl
  | p :: T => by
    simp only [flT, List.length_cons, List.length_append, rl_length, flT_length T]
    omega

theorem flT_inj : ∀ T T', flT T = flT T' → T = T'
  | [], [], _ => rfl
  | [], p :: T, h => by simp [flT] at h
  | p :: T, [], h => by simp [flT] at h
  | (l, g) :: T, (l', g') :: T', h => by
    simp only [flT, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [rl_length, rl_length])
    rw [rl_inj h1, flT_inj T T' h2]

theorem mem_flT {x : ℕ} : ∀ {T}, x ∈ flT T → ∃ p ∈ T, x = p.1 ∨ x ∈ rl p.2
  | [], h => by simp [flT] at h
  | p :: T, h => by
    simp only [flT, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact ⟨p, List.mem_cons_self, Or.inl h⟩
    · exact ⟨p, List.mem_cons_self, Or.inr h⟩
    · obtain ⟨p', h1, h2⟩ := mem_flT h
      exact ⟨p', List.mem_cons_of_mem _ h1, h2⟩

/-- The numbers of a state. -/
noncomputable def fl : St Rg Mm → List ℕ
  | .st f => 0 :: flT (prs f)
  | .ug σ => 1 :: ml σ

theorem fl_inj {s s' : St Rg Mm} (h : fl s = fl s') : s = s' := by
  cases s with
  | st f =>
    cases s' with
    | st f' =>
      simp only [fl, List.cons.injEq, true_and] at h
      rw [prs_inj (flT_inj _ _ h)]
    | ug σ =>
      simp only [fl, List.cons.injEq] at h
      exact absurd h.1 (by norm_num)
  | ug σ =>
    cases s' with
    | st f' =>
      simp only [fl, List.cons.injEq] at h
      exact absurd h.1 (by norm_num)
    | ug σ' =>
      simp only [fl, List.cons.injEq, true_and] at h
      rw [ml_inj h]

/-- The register of a state. -/
noncomputable def enc (s : St Rg Mm) : ℕ := code (fl s)

theorem enc_inj : Function.Injective enc := fun _ _ h => fl_inj (code_inj _ _ h)

/-- **The program.** -/
noncomputable def mprog : DProgram := prog FF enc m₀

/-- **A state with few labels, small numbers and a short memory has a short register.** -/
theorem enc_lt {k B e : ℕ} {lab : Fin k → ℕ} (h1B : 1 ≤ B) (hlab : ∀ i, lab i ≤ B) (hB : B < 2 ^ e)
    {s : St Rg Mm}
    (h : Ok lab (fun g => ∀ x ∈ rl g, x ≤ B) (fun σ => (∀ x ∈ ml σ, x ≤ B) ∧ (ml σ).length ≤ 7 * k + 5) s) :
    enc s < 2 ^ ((2 * e + 1) * (7 * k + 6)) := by
  classical
  have key : (∀ x ∈ fl s, x ≤ B) ∧ (fl s).length ≤ 7 * k + 6 := by
    cases s with
    | st f =>
      have h : ∀ l g, f.1 l = some g → (∃ j, lab j = l) ∧ ∀ x ∈ rl g, x ≤ B := h
      constructor
      · intro x hx
        simp only [fl, List.mem_cons] at hx
        rcases hx with hx | hx
        · omega
        · obtain ⟨⟨l, g⟩, h1, h2⟩ := mem_flT hx
          obtain ⟨⟨j, h3⟩, h4⟩ := h l g (mem_prs.1 h1)
          rcases h2 with h2 | h2
          · have h2 : x = l := h2
            rw [h2, ← h3]; exact hlab j
          · exact h4 x h2
      · have h1 : (prs f).length ≤ k := by
          unfold prs
          rw [List.length_map, Finset.length_toList]
          have h2 : f.2.toFinset ⊆ Finset.univ.image lab := fun l hl => by
            have h3 : f.1 l ≠ none := f.2.mem_toFinset.1 hl
            obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 h3
            obtain ⟨⟨j, hj⟩, -⟩ := h l g hg
            exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
          refine (Finset.card_le_card h2).trans (Finset.card_image_le.trans ?_)
          rw [Finset.card_univ, Fintype.card_fin]
        simp only [fl, List.length_cons, flT_length]
        omega
    | ug σ =>
      obtain ⟨h1, h2⟩ : (∀ x ∈ ml σ, x ≤ B) ∧ (ml σ).length ≤ 7 * k + 5 := h
      constructor
      · intro x hx
        simp only [fl, List.mem_cons] at hx
        rcases hx with hx | hx
        · omega
        · exact h1 x hx
      · simp only [fl, List.length_cons]
        omega
  exact lt_of_lt_of_le (code_lt _ fun x hx => (key.1 x hx).trans_lt hB)
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ key.2))

/-- **One search alone stores small numbers and short lists**, up to the step in which it claims `k` nodes. -/
theorem solo_bdd {n : ℕ} {G : DiGraph n} {k B D : ℕ} (hD : ∀ v, G.deg v ≤ D) (hB1 : k * D + D ≤ B)
    (hB2 : 2 * k ≤ B) (hsc : G.StronglyConnected) (hdeg : 2 ≤ n → ∀ v, 0 < G.deg v) (hkn : k ≤ n) (s : Fin n)
    (t : ℕ) (hc : (cl (sol FF m₀ G s t)).card < k) :
    (∀ v g, (sol FF m₀ G s (t + 1)).tab v = some g → ∀ x ∈ rl g, x ≤ B) ∧
      (∀ x ∈ ml (sol FF m₀ G s (t + 1)).σ, x ≤ B) ∧ (ml (sol FF m₀ G s (t + 1)).σ).length ≤ 7 * k + 5 := by
  have hc1 := cl_succ FF m₀ G s t
  have hEB : ∀ g, EB (k * D + D) g → ∀ x ∈ rl (.e g), x ≤ B := by
    rintro g ⟨b1, b2, b3, b4⟩ x hx
    simp only [rl, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  rcases e_run (G := G) s (t + 1) with ⟨S, h⟩ | ⟨t₀, ht₀, S, h, hs⟩
  · have hV : S.V.card ≤ k := by rw [← ep_cl h.ep]; omega
    obtain ⟨b1, b2⟩ := e_bdd hD h.ep h.lgt hV
    refine ⟨fun v g hv => ?_, ?_⟩
    · cases g with
      | e g => exact hEB g (b1 v g hv)
      | k g =>
        rw [h.ep.tab v] at hv
        split_ifs at hv
        cases hv
    · rw [h.ep.σ]
      refine ⟨fun x hx => ?_, by simp only [ml, List.length_cons, List.length_nil]; omega⟩
      simp only [ml, List.mem_cons, List.not_mem_nil, or_false] at hx
      have b5 : (if S.σ.md = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
  · have hm := cl_mono FF m₀ G s (Nat.le_of_lt_succ ht₀)
    rw [ep_cl h.ep] at hm
    have hpos : 0 < S.V.card := Finset.card_pos.2 ⟨_, hs.1⟩
    have hdeg := hdeg (by omega)
    have hK := kp_start (G := G) h.ep hs (e_bdd (k := k) hD h.ep h.lgt (by omega)).1
    have hK' : KP _ (DirectedDeficiency.initS S.y) (sol FF m₀ G s (t₀ + 1)) := hK
    obtain ⟨a, rfl⟩ : ∃ a, t = t₀ + a := ⟨t - t₀, by omega⟩
    have hta : t₀ + a + 1 = t₀ + 1 + a := by omega
    rw [hta] at hc1 ⊢
    rcases k_run hD hdeg hsc hkn hK' a with ⟨a', h3, h4⟩ | ⟨S', h3, h4, -, h5, h6⟩
    · have h5 := cl_mono FF m₀ G s (show t₀ + 1 + a' ≤ t₀ + a by omega)
      omega
    · have hV : S'.V.card ≤ k := (kp_cl h3).trans (by omega)
      have hce := h4.c_eq
      refine ⟨fun v g hv => ?_, ?_⟩
      · cases g with
        | e g => exact hEB g (h3.old v g hv)
        | k g =>
          have hvV : v ∈ S'.V := by
            by_contra hvV
            exact h3.tout v hvV g hv
          rw [h3.tin v hvV] at hv
          have e : S'.reg v = g := Rg.k.inj (Option.some.inj hv)
          have b1 := h4.lt v hvV
          have b2 := (h4.cdeg v).trans (hD v)
          have b3 := h5 v
          rw [e] at b1 b2 b3
          intro x hx
          simp only [rl, List.mem_cons, List.not_mem_nil, or_false] at hx
          omega
      · rw [h3.σ]
        have b1 := h4.len
        have b2 := DirectedDeficiency.open_len h4
        have b3 := DirectedDeficiency.pa_lt h4
        constructor
        · intro x hx
          simp only [ml, List.mem_cons, List.mem_append] at hx
          rcases hx with hx | hx | hx | hx | hx | hx | hx
          · omega
          · omega
          · omega
          · omega
          · omega
          · obtain ⟨⟨a₁, p₁, b₁⟩, h7, h8⟩ := mem_arcsL hx
            obtain ⟨u, u1, u2, u3, u4, u5⟩ := h4.snd a₁ p₁ b₁ h7
            have c1 := h4.lt u u1
            have c2 := h4.lt _ u4
            have c3 := (h4.cdeg u).trans (hD u)
            rw [u2] at c1
            rw [u5] at c2
            have h8 : x = a₁ ∨ x = p₁ ∨ x = b₁ := h8
            omega
          · have := DirectedDeficiency.open_lt h4 x hx
            omega
        · simp only [ml, List.length_cons, List.length_append, arcsL_length]
          omega

/-! ## The team -/

/-- One node hosts one robot. -/
theorem time_small {w : DInstance} (hop : Bool) (hw : InstanceOk w) (hn : ¬ 2 ≤ w.n) (T : ℕ) :
    DTimeBound hop mprog w T := by
  have h1 := hw.2.1
  refine ⟨0, Nat.zero_le _, fun i i' _ => ?_, fun t _ i => ?_⟩
  · have := i.isLt
    have := i'.isLt
    exact Fin.ext (by omega)
  · have h2 := (run hop mprog w t i).1.isLt
    have h3 := (run hop mprog w 0 i).1.isLt
    exact Fin.ext (by omega)

theorem team_le_arcs {w : DInstance} (hw : InstanceOk w) (hn : 2 ≤ w.n) : w.team ≤ w.G.arcs := by
  have h2 : ∑ _v : Fin w.n, 1 ≤ ∑ v, w.G.deg v := Finset.sum_le_sum fun v _ => deg_pos hw.1 hn v
  rw [← Finset.card_eq_sum_ones, Finset.card_univ, Fintype.card_fin] at h2
  exact hw.2.1.trans h2

/-- **`φ = 0`, every start**: dispersed after at most `3 m` rounds. -/
theorem merge_time_zero {w : DInstance} (hop : Bool) (hw : InstanceOk w) (h0 : deficiency w.G = 0) :
    DTimeBound hop mprog w (3 * w.G.arcs) := by
  by_cases hn : 2 ≤ w.n
  · have h1 := team_le_arcs hw hn
    refine disp_of_solo enc_inj hop hw.2.2.1 fun s => ?_
    rcases solo_time hw.1 (fun hn v => deg_pos hw.1 hn v) hw.2.1 s with ⟨t, h2, h3⟩ | ⟨h2, -⟩
    · exact ⟨t, by omega, h3⟩
    · omega
  · exact time_small hop hw hn _

/-- **[Italiano2022Directed] Corollary 2, by our program**: dispersed after at most `5 m + 3 φ k²` rounds, from
every start and for every deficiency `φ`. -/
theorem merge_time {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    DTimeBound hop mprog w (5 * w.G.arcs + 3 * (deficiency w.G * w.team ^ 2)) := by
  by_cases hn : 2 ≤ w.n
  · have h1 := team_le_arcs hw hn
    refine disp_of_solo enc_inj hop hw.2.2.1 fun s => ?_
    rcases solo_time hw.1 (fun hn v => deg_pos hw.1 hn v) hw.2.1 s with ⟨t, h2, h3⟩ | ⟨-, t, h2, h3⟩
    · exact ⟨t, by omega, h3⟩
    · exact ⟨t, by omega, h3⟩
  · exact time_small hop hw hn _

/-- **The registers have `O(k log (k + Δ_out))` bits.** -/
theorem merge_mem {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    MemBound hop mprog w ((4 * Nat.log2 (w.team + w.G.maxOut) + 5) * (7 * w.team + 6)) := by
  have hD := le_maxOut w
  have hX : w.team + w.G.maxOut < 2 ^ (Nat.log2 (w.team + w.G.maxOut) + 1) := Nat.lt_log2_self
  have hk := w.hteam
  obtain ⟨hsc, hkn, hl, hlab⟩ := hw
  obtain ⟨B, hBdef⟩ : ∃ B, B = w.team + w.team * w.team + (w.team * w.G.maxOut + w.G.maxOut) := ⟨_, rfl⟩
  have hkk : w.team ≤ w.team * w.team := Nat.le_mul_of_pos_left _ hk
  have hok := ok_run (F := FF) (σ₀ := m₀) (w := w) hl (BR := fun g => ∀ x ∈ rl g, x ≤ B)
    (BM := fun σ => (∀ x ∈ ml σ, x ≤ B) ∧ (ml σ).length ≤ 7 * w.team + 5)
    ⟨fun x hx => by
        have hx' : x ∈ [0, 0, 0] := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        omega,
      by show 3 ≤ _; omega⟩
    (fun s t hc => solo_bdd hD (by omega) (by omega) hsc (fun hn v => deg_pos hsc hn v) hkn s t hc)
  intro t i
  show Nat.size (run hop (prog FF enc m₀) w t i).2 ≤ _
  rw [run_eq FF enc_inj]
  set L := Nat.log2 (w.team + w.G.maxOut)
  have hB : B < 2 ^ (2 * L + 2) := by
    have e : 2 ^ (2 * L + 2) = 2 ^ (L + 1) * 2 ^ (L + 1) := by rw [← pow_add]; congr 1; ring
    have h3 : (w.team + w.G.maxOut + 1) * (w.team + w.G.maxOut + 1) ≤ 2 ^ (L + 1) * 2 ^ (L + 1) :=
      Nat.mul_le_mul hX hX
    have h4 : (w.team + w.G.maxOut + 1) * (w.team + w.G.maxOut + 1) =
        w.team * w.team + 2 * (w.team * w.G.maxOut) + w.G.maxOut * w.G.maxOut + 2 * w.team +
          2 * w.G.maxOut + 1 := by ring
    rw [h4, ← e] at h3
    omega
  have h5 := enc_lt (B := B) (e := 2 * L + 2) (by omega) (fun i => by
    have h6 := hlab i
    rw [pow_two] at h6
    omega) hB (hok t i)
  rw [show 2 * (2 * L + 2) + 1 = 4 * L + 5 by ring] at h5
  exact Nat.size_le.2 h5

/-- **The memory of the program**, identifier included. -/
theorem merge_bits_le {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    dBits hop mprog w ≤ (4 * Nat.log2 (w.team + w.G.maxOut) + 5) * (7 * w.team + 6) +
      (2 * Nat.log2 (w.team + w.G.maxOut) + 3) := by
  classical
  have hB := merge_mem hop hw
  set L := Nat.log2 (w.team + w.G.maxOut)
  have hfind : (if h : ∃ B, MemBound hop mprog w B then Nat.find h else 0) ≤ (4 * L + 5) * (7 * w.team + 6) := by
    rw [dite_eq_left ⟨_, hB⟩]; exact Nat.find_min' _ hB
  have hid : Nat.clog 2 (w.team + w.team ^ 2) ≤ 2 * L + 3 := by
    have h1 := MobilityMatters.Common.clog_add_sq_le w.team
    have h2 : Nat.log2 w.team ≤ L := by
      simp only [L, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    omega
  unfold dBits
  omega

theorem merge_bits_bigO {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    dBits hop mprog w ≤ 100 * (w.team * Nat.log2 (w.team + w.G.maxOut)) + 100 := by
  have h := merge_bits_le hop hw
  have hk := w.hteam
  have hX : w.team + w.G.maxOut < 2 ^ (Nat.log2 (w.team + w.G.maxOut) + 1) := Nat.lt_log2_self
  set L := Nat.log2 (w.team + w.G.maxOut)
  set k := w.team
  have e : (4 * L + 5) * (7 * k + 6) = 28 * (k * L) + 24 * L + 35 * k + 30 := by ring
  rw [e] at h
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · rw [h0] at hX h ⊢
    have h1 : k = 1 := by norm_num at hX; omega
    rw [h1] at h ⊢
    omega
  · have h1 : L ≤ k * L := Nat.le_mul_of_pos_left _ hk
    have h2 : k ≤ k * L := Nat.le_mul_of_pos_right _ h0
    omega

/-! ## The row -/

/-- The time bound of the source: `φ k² + m`. -/
def rowTimeM (w : DInstance) : ℕ := deficiency w.G * w.team ^ 2 + w.G.arcs

/-- **The row `directed_1` with the time bound of its source**, written out: deterministic
dispersion from every start in `O(φ k² + m)` rounds and with `O(k log (k + Δ_out))` bits, at the same time. -/
def Directed1Merge : Prop :=
  ClaimT MobilityMatters.Survey.Dispersion.Models.model_directed .finite .finite
    (.bigO (fun w => MobilityMatters.Survey.Dispersion.Models.model_directed.team w *
      Nat.log2 (MobilityMatters.Survey.Dispersion.Models.model_directed.team w +
        MobilityMatters.Survey.Dispersion.Models.model_directed.degree w)))
    (.bigO (fun w => rowTimeM w))

/-- **The row with the time bound of its source**, by our program. -/
theorem directed1_merge : Directed1Merge := by
  refine ⟨mprog, 0, ⟨cycleInst 1 le_rfl, cycleInst_ok 1 le_rfl, trivial⟩, trivial,
    ⟨100, fun w hw => ?_⟩, ⟨⟨5, fun w hw => ?_⟩, fun w hw => ⟨_, merge_time _ hw.1⟩⟩,
    fun w hw => ⟨?_, _, merge_mem _ hw.1⟩⟩
  · change DInstance at w
    exact merge_bits_bigO (w := w)
      MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop hw.1
  · change DInstance at w
    show dTime _ mprog w ≤ 5 * rowTimeM w + 5
    refine (dTime_le (merge_time _ hw.1)).trans ?_
    unfold rowTimeM
    omega
  · obtain ⟨t, -, ht⟩ := merge_time
      MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop hw.1
    exact ⟨t, ht⟩

/-- **The generated row** `obligation_Italiano2022Directed_directed_1` at its model: `O(φ k² + m)` rounds. -/
theorem obligation_Italiano2022Directed_directed_1_merge :
    Claims.dispersion.obligation_Italiano2022Directed_directed_1_at_model :=
  directed1_merge

end MobilityMatters.Survey.Dispersion.DirectedMerge
