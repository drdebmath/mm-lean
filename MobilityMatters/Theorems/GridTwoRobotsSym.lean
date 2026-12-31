module

public import MobilityMatters.Theorems.GridTwoRobotsCentre

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# Symmetries of the luminous grid model

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting lemma file of the
chain to `GridTwoRobotsTheorem` (row `open_grid_fsync_stop_exploration_luminous_0`), imported by
`GridTwoRobotsPhases`; its well-foundedness lemmas are also used by
`Survey/ExplorationLuminous/GridTwoChiralityRotate.lean`.  Proves no row itself.  Reachable (root
import).

Infrastructure for the strip lemmas (5 and 6) and the assembly of Theorem 1 of
`proof/grid-two-robots.md` §4.1, in the general grid model of Nagahama, Ooshita and Inoue
(`Assemble/LuminousGrid.lean`).

* **The canonical view is invariant under the symmetries of the square** (`canonG_perm`): for
  every neighbourhood whose node contents are count lists of one length (`WF`), and every
  symmetry `g` of the square, `canonG (permG g nb) = canonG nb`.  The canonical view is the
  least of the eight copies (`canonG_min`, `canonG_mem`) for an order that is a strict total
  order on such neighbourhoods (`nbLt_trans`, `nbLt_total`), and the eight copies of
  `permG g nb` are the eight copies of `nb` (`syms_comp`).
* **Transposition** (`trC`, `trS`): on a square `N × N` grid, exchanging rows and columns maps
  the execution of an algorithm from a configuration `c` under a scheduler `σ` to the execution
  from the transposed configuration under the transposed scheduler (`runG_tr`), and keeps
  admissibility (`admissible_tr`).  So everything proved for the north and south walls holds
  for the east and west walls.
* `withStart alg c`: the algorithm `alg` started from the configuration `c`; it lets a phase of
  the adversary start from any configuration.
-/

namespace MobilityMatters.Theorems.GridTwoRobotsSym

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move rot refl)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal
open MobilityMatters.Theorems.GridTwoRobotsCentre (stepG_col)

/-! ## The order on neighbourhoods -/

lemma lexLt_irrefl : ∀ L : List ℕ, lexLt L L = false
  | [] => rfl
  | a :: as => by simp [lexLt, lexLt_irrefl as]

lemma lexLt_trans : ∀ a b c : List ℕ, lexLt a b = true → lexLt b c = true → lexLt a c = true
  | [], _, _, h, _ => by simp [lexLt] at h
  | _ :: _, [], _, h, _ => by simp [lexLt] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLt] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; exact h1
    · left; exact h2
    · right; exact ⟨rfl, lexLt_trans as bs cs h1 h2⟩

lemma lexLt_total : ∀ a b : List ℕ, a.length = b.length → a ≠ b →
    lexLt a b = true ∨ lexLt b a = true
  | [], [], _, h => absurd rfl h
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, hl, hne => by
    simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    rcases lt_trichotomy a b with h | rfl | h
    · left; left; exact h
    · have hne' : as ≠ bs := fun e => hne (by rw [e])
      rcases lexLt_total as bs (by simpa using hl) hne' with h | h
      · left; right; exact ⟨rfl, h⟩
      · right; right; exact ⟨rfl, h⟩
    · right; left; exact h

/-- A cell whose node content is a count list of length `k`. -/
def CellWF (k : ℕ) : GCell → Prop
  | .wall => True
  | .node L => L.length = k

/-- A neighbourhood whose node contents are count lists of length `k`. -/
def WF (k : ℕ) (nb : Dir → GCell) : Prop := ∀ d, CellWF k (nb d)

lemma cell_irrefl (X : GCell) : X.lt X = false := by
  cases X with
  | wall => rfl
  | node L => exact lexLt_irrefl L

lemma cell_trans (X Y Z : GCell) (h1 : X.lt Y = true) (h2 : Y.lt Z = true) : X.lt Z = true := by
  cases X <;> cases Y <;> cases Z <;> simp_all [GCell.lt]
  exact lexLt_trans _ _ _ h1 h2

lemma cell_total {k : ℕ} (X Y : GCell) (hX : CellWF k X) (hY : CellWF k Y) (hne : X ≠ Y) :
    X.lt Y = true ∨ Y.lt X = true := by
  cases X with
  | wall => cases Y with
    | wall => exact absurd rfl hne
    | node b => right; rfl
  | node a => cases Y with
    | wall => left; rfl
    | node b =>
      simp only [CellWF] at hX hY
      have : a ≠ b := fun e => hne (by rw [e])
      exact lexLt_total a b (by omega) this

/-- The order on neighbourhoods, unfolded: lexicographic on the four places. -/
lemma nbLtG_eq (a b : Dir → GCell) : nbLtG a b =
    ((a 0).lt (b 0) || (decide (a 0 = b 0) && ((a 1).lt (b 1) || (decide (a 1 = b 1) &&
      ((a 2).lt (b 2) || (decide (a 2 = b 2) && (a 3).lt (b 3))))))) := by
  unfold nbLtG
  by_cases h0 : a 0 = b 0
  · rw [h0, cell_irrefl]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_true,
      Bool.true_and, Bool.false_or]
    by_cases h1 : a 1 = b 1
    · rw [h1, cell_irrefl]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        Bool.true_and, Bool.false_or]
      by_cases h2 : a 2 = b 2
      · rw [h2, cell_irrefl]; simp
      · simp [h2]
    · simp [h1]
  · simp [h0]

lemma nbLt_irrefl (a : Dir → GCell) : nbLtG a a = false := by
  rw [nbLtG_eq]; simp [cell_irrefl]

lemma nbLt_trans (a b c : Dir → GCell) (h1 : nbLtG a b = true) (h2 : nbLtG b c = true) :
    nbLtG a c = true := by
  rw [nbLtG_eq] at h1 h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  have T := cell_trans
  rcases h1 with h1 | ⟨e0, h1 | ⟨e1, h1 | ⟨e2, h1⟩⟩⟩ <;>
    rcases h2 with h2 | ⟨f0, h2 | ⟨f1, h2 | ⟨f2, h2⟩⟩⟩
  all_goals first
    | (left; exact T _ _ _ h1 h2)
    | (left; rw [← f0]; exact h1)
    | (left; rw [e0]; exact h2)
    | (right; refine ⟨e0.trans f0, ?_⟩; left; exact T _ _ _ h1 h2)
    | (right; refine ⟨e0.trans f0, ?_⟩; left; rw [← f1]; exact h1)
    | (right; refine ⟨e0.trans f0, ?_⟩; left; rw [e1]; exact h2)
    | (right; refine ⟨e0.trans f0, ?_⟩; right; refine ⟨e1.trans f1, ?_⟩; left;
        exact T _ _ _ h1 h2)
    | (right; refine ⟨e0.trans f0, ?_⟩; right; refine ⟨e1.trans f1, ?_⟩; left; rw [← f2];
        exact h1)
    | (right; refine ⟨e0.trans f0, ?_⟩; right; refine ⟨e1.trans f1, ?_⟩; left; rw [e2];
        exact h2)
    | (right; refine ⟨e0.trans f0, ?_⟩; right; refine ⟨e1.trans f1, ?_⟩; right;
        exact ⟨e2.trans f2, T _ _ _ h1 h2⟩)

lemma nbLt_total {k : ℕ} (a b : Dir → GCell) (ha : WF k a) (hb : WF k b)
    (h1 : nbLtG a b = false) (h2 : nbLtG b a = false) : a = b := by
  rw [nbLtG_eq] at h1 h2
  have tot := fun d (h : a d ≠ b d) => cell_total (k := k) (a d) (b d) (ha d) (hb d) h
  have e0 : a 0 = b 0 := by
    by_contra h; rcases tot 0 h with h' | h' <;> simp [h'] at h1 h2
  have e1 : a 1 = b 1 := by
    by_contra h; rcases tot 1 h with h' | h' <;> simp [h', e0, cell_irrefl] at h1 h2
  have e2 : a 2 = b 2 := by
    by_contra h; rcases tot 2 h with h' | h' <;> simp [h', e0, e1, cell_irrefl] at h1 h2
  have e3 : a 3 = b 3 := by
    by_contra h; rcases tot 3 h with h' | h' <;> simp [h', e0, e1, e2, cell_irrefl] at h1 h2
  funext d
  fin_cases d
  · exact e0
  · exact e1
  · exact e2
  · exact e3

/-! ## The canonical view is the least copy -/

lemma foldl_min (nb : Dir → GCell) : ∀ (l : List (Dir → Dir)) (p : (Dir → GCell) × (Dir → Dir))
    (S : List (Dir → GCell)),
    (∀ x ∈ S, nbLtG x p.1 = false) →
    (∀ x ∈ S ++ l.map (fun σ => permG σ nb), nbLtG x (l.foldl (betterG nb) p).1 = false) ∧
      ((l.foldl (betterG nb) p).1 = p.1 ∨ ∃ σ ∈ l, (l.foldl (betterG nb) p).1 = permG σ nb) := by
  intro l
  induction l with
  | nil => intro p S hS; simpa using hS
  | cons σ l ih =>
    intro p S hS
    simp only [List.foldl_cons]
    unfold betterG
    split
    · rename_i hlt
      obtain ⟨h1, h2⟩ := ih (permG σ nb, σ) (S ++ [permG σ nb]) (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · by_contra hc
          have hc' : nbLtG x (permG σ nb) = true := by simpa using hc
          have := nbLt_trans _ _ _ hc' hlt
          rw [hS x hx] at this; exact absurd this (by simp)
        · simp at hx; subst hx; exact nbLt_irrefl _)
      refine ⟨fun x hx => h1 x (by simpa [List.map_cons, List.append_assoc] using hx), ?_⟩
      right
      rcases h2 with h2 | ⟨τ, hτ, h2⟩
      · exact ⟨σ, List.mem_cons_self, h2⟩
      · exact ⟨τ, List.mem_cons_of_mem _ hτ, h2⟩
    · rename_i hlt
      obtain ⟨h1, h2⟩ := ih p (S ++ [permG σ nb]) (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hS x hx
        · simp at hx; subst hx; simpa using hlt)
      refine ⟨fun x hx => h1 x (by simpa [List.map_cons, List.append_assoc] using hx), ?_⟩
      rcases h2 with h2 | ⟨τ, hτ, h2⟩
      · left; exact h2
      · right; exact ⟨τ, List.mem_cons_of_mem _ hτ, h2⟩

/-- The canonical view is no greater than any of the eight copies. -/
lemma canonG_min (nb : Dir → GCell) :
    ∀ σ ∈ syms, nbLtG (permG σ nb) (canonG nb) = false := by
  intro σ hσ
  have h := (foldl_min nb (syms.tail) (permG (rot 0) nb, rot 0) [permG (rot 0) nb]
    (by intro x hx; simp at hx; subst hx; exact nbLt_irrefl _)).1
  have hmem : permG σ nb ∈ [permG (rot 0) nb] ++ syms.tail.map (fun σ => permG σ nb) := by
    have : syms = rot 0 :: syms.tail := rfl
    rw [this] at hσ
    rcases List.mem_cons.mp hσ with rfl | h'
    · simp
    · exact List.mem_append_right _ (List.mem_map_of_mem h')
  exact h _ hmem

/-- The canonical view is one of the eight copies. -/
lemma canonG_mem (nb : Dir → GCell) : ∃ σ ∈ syms, canonG nb = permG σ nb := by
  have h := (foldl_min nb (syms.tail) (permG (rot 0) nb, rot 0) [] (by simp)).2
  have hc : canonG nb = (syms.tail.foldl (betterG nb) (permG (rot 0) nb, rot 0)).1 := rfl
  rcases h with h | ⟨σ, hσ, h⟩
  · exact ⟨rot 0, by simp [syms], by rw [hc, h]⟩
  · exact ⟨σ, List.mem_of_mem_tail hσ, by rw [hc, h]⟩

lemma wf_perm {k : ℕ} {nb : Dir → GCell} (h : WF k nb) (σ : Dir → Dir) : WF k (permG σ nb) :=
  fun d => h (σ d)

/-- The symmetries of the square are closed under composition (as lists of functions). -/
theorem syms_comp : ∀ g ∈ syms, ∀ τ ∈ syms, (fun i => g (τ i)) ∈ syms := by decide +kernel

theorem syms_div : ∀ g ∈ syms, ∀ τ ∈ syms, ∃ ν ∈ syms, ∀ i, g (ν i) = τ i := by decide +kernel

lemma permG_permG (g σ : Dir → Dir) (nb : Dir → GCell) :
    permG σ (permG g nb) = permG (fun i => g (σ i)) nb := rfl

/-- **The canonical view is invariant under the symmetries of the square.** -/
theorem canonG_perm {k : ℕ} (nb : Dir → GCell) (hwf : WF k nb) (g : Dir → Dir) (hg : g ∈ syms) :
    canonG (permG g nb) = canonG nb := by
  obtain ⟨σ1, hσ1, h1⟩ := canonG_mem (permG g nb)
  obtain ⟨σ2, hσ2, h2⟩ := canonG_mem nb
  apply nbLt_total (k := k)
  · rw [h1]; exact wf_perm (wf_perm hwf g) σ1
  · rw [h2]; exact wf_perm hwf σ2
  · rw [h1, permG_permG]; exact canonG_min nb _ (syms_comp g hg σ1 hσ1)
  · -- canonG nb is a copy of permG g nb
    obtain ⟨ν, hν, hν'⟩ := syms_div g hg σ2 hσ2
    have : canonG nb = permG ν (permG g nb) := by
      rw [h2, permG_permG]; funext i; simp only [permG]; rw [hν' i]
    rw [this]; exact canonG_min _ ν hν

/-! ## Well-formed neighbourhoods -/

lemma contentG_wf {k r : ℕ} (c : GConfig k r) (p : ℕ × ℕ) : CellWF k (contentG c p) := by
  simp [contentG, CellWF]

lemma nbhdG_wf {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ) : WF k (nbhdG m n c p) := by
  intro d
  unfold nbhdG
  split
  · trivial
  · exact contentG_wf c _

/-! ## Starting from any configuration -/

/-- The algorithm `alg` started from the configuration `c` (on every grid). -/
def withStart (alg : GridAlgo) (c : GConfig alg.colours alg.robots) : GridAlgo :=
  { alg with start := fun _ _ => c }

/-! ## Transposition of a square grid -/

/-- The transposed node. -/
def trP (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1)

/-- The transposition of the directions: north and west, east and south exchange. -/
def trD : Dir → Dir := refl 3

theorem trD_mem : trD ∈ syms := by decide +kernel
theorem trD_trD : ∀ d : Dir, trD (trD d) = d := by decide +kernel

lemma trP_trP (p : ℕ × ℕ) : trP (trP p) = p := rfl

lemma trP_inj {p q : ℕ × ℕ} (h : trP p = trP q) : p = q := by
  rw [← trP_trP p, h, trP_trP]

theorem trD_vals : trD 0 = 3 ∧ trD 1 = 2 ∧ trD 2 = 1 ∧ trD 3 = 0 := by decide +kernel

lemma nbrPos_tr (N : ℕ) (p : ℕ × ℕ) (d : Dir) :
    nbrPos N N (trP p) d = (nbrPos N N p (trD d)).map trP := by
  obtain ⟨a, b⟩ := p
  obtain ⟨t0, t1, t2, t3⟩ := trD_vals
  fin_cases d
  · show nbrPos N N (b, a) 0 = (nbrPos N N (a, b) (trD 0)).map trP
    rw [t0]
    by_cases hb : b = 0
    · subst hb; simp [nbrPos]
    · simp only [nbrPos, trP]
      simp [hb]
      by_cases h : b - 1 < N ∧ a < N
      · rw [if_pos h, if_pos ⟨h.2, h.1⟩]; rfl
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  · show nbrPos N N (b, a) 1 = (nbrPos N N (a, b) (trD 1)).map trP
    rw [t1]
    simp only [nbrPos, trP]
    simp
    by_cases h : b < N ∧ a + 1 < N
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]; rfl
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  · show nbrPos N N (b, a) 2 = (nbrPos N N (a, b) (trD 2)).map trP
    rw [t2]
    simp only [nbrPos, trP]
    simp
    by_cases h : b + 1 < N ∧ a < N
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]; rfl
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  · show nbrPos N N (b, a) 3 = (nbrPos N N (a, b) (trD 3)).map trP
    rw [t3]
    by_cases ha : a = 0
    · subst ha; simp [nbrPos]
    · simp only [nbrPos, trP]
      simp [ha]
      by_cases h : b < N ∧ a - 1 < N
      · rw [if_pos h, if_pos ⟨h.2, h.1⟩]; rfl
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]

/-- The transposed configuration. -/
def trC {k r : ℕ} (c : GConfig k r) : GConfig k r := fun i => ⟨trP (c i).pos, (c i).col⟩

lemma trC_trC {k r : ℕ} (c : GConfig k r) : trC (trC c) = c := by
  funext i; rfl

lemma countG_tr {k r : ℕ} (c : GConfig k r) (q : ℕ × ℕ) (j : Fin k) :
    countG (trC c) (trP q) j = countG c q j := by
  unfold countG
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [trC]
  exact ⟨fun ⟨h1, h2⟩ => ⟨trP_inj h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩⟩

lemma contentG_tr {k r : ℕ} (c : GConfig k r) (q : ℕ × ℕ) :
    contentG (trC c) (trP q) = contentG c q := by
  unfold contentG
  congr 1
  congr 1
  funext j
  exact countG_tr c q j

lemma nbhdG_tr {k r : ℕ} (N : ℕ) (c : GConfig k r) (p : ℕ × ℕ) :
    nbhdG N N (trC c) (trP p) = permG trD (nbhdG N N c p) := by
  funext d
  simp only [nbhdG, permG]
  rw [nbrPos_tr]
  cases nbrPos N N p (trD d) with
  | none => rfl
  | some q => exact contentG_tr c q

lemma viewG_tr {k r : ℕ} (N : ℕ) (c : GConfig k r) (i : Fin r) :
    viewG N N (trC c) i = viewG N N c i := by
  unfold viewG
  rw [show (trC c i).pos = trP (c i).pos from rfl, contentG_tr, nbhdG_tr,
    canonG_perm _ (nbhdG_wf N N c _) trD trD_mem]
  rfl

/-- The transposed frames. -/
def trF {r : ℕ} (σ : Fin r → Dir → Dir) : Fin r → Dir → Dir := fun i d => trD (σ i d)

lemma gbot_eq {k : ℕ} (a b : GBot k) (h1 : a.pos = b.pos) (h2 : a.col = b.col) : a = b := by
  cases a; cases b; simp_all

lemma newPos_tr (N : ℕ) (p : ℕ × ℕ) (mv : Move) (g : Dir → Dir) :
    newPos N N (trP p) mv (fun d => trD (g d)) = trP (newPos N N p mv g) := by
  cases mv with
  | stay => rfl
  | step d =>
    simp only [newPos]
    rw [nbrPos_tr, trD_trD]
    cases nbrPos N N p (g d) <;> rfl

lemma stepG_tr (alg : GridAlgo) (N : ℕ) (σ : Fin alg.robots → Dir → Dir)
    (c : GConfig alg.colours alg.robots) :
    stepG alg N N (trF σ) (trC c) = trC (stepG alg N N σ c) := by
  funext i
  apply gbot_eq
  · rw [stepG_pos, viewG_tr]
    show newPos N N (trP (c i).pos) _ (fun d => trD (σ i d)) = trP (stepG alg N N σ c i).pos
    rw [newPos_tr, stepG_pos]
  · rw [stepG_col, viewG_tr]
    show _ = (stepG alg N N σ c i).col
    rw [stepG_col]

/-- The transposed scheduler. -/
def trS {r : ℕ} (σ : ℕ → Fin r → Dir → Dir) : ℕ → Fin r → Dir → Dir := fun t => trF (σ t)

/-- **The execution of the transposed configuration is the transposed execution.** -/
theorem runG_tr (alg : GridAlgo) (N : ℕ) (c : GConfig alg.colours alg.robots)
    (σ : ℕ → Fin alg.robots → Dir → Dir) :
    ∀ t, runG (withStart alg (trC c)) N N (trS σ) t = trC (runG (withStart alg c) N N σ t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepG (withStart alg (trC c)) N N (trS σ t) (runG (withStart alg (trC c)) N N (trS σ) t) =
      trC (stepG (withStart alg c) N N (σ t) (runG (withStart alg c) N N σ t))
    rw [ih]
    exact stepG_tr (withStart alg c) N (σ t) _

lemma frame_tr {k r : ℕ} (N : ℕ) (c : GConfig k r) (p : ℕ × ℕ) (g : Dir → Dir) (hg : g ∈ syms)
    (h : ∀ j, nbhdG N N c p (g j) = canonG (nbhdG N N c p) j) :
    (fun d => trD (g d)) ∈ syms ∧
      ∀ j, nbhdG N N (trC c) (trP p) (trD (g j)) = canonG (nbhdG N N (trC c) (trP p)) j := by
  refine ⟨syms_comp trD trD_mem _ hg, fun j => ?_⟩
  rw [nbhdG_tr, canonG_perm _ (nbhdG_wf N N _ _) trD trD_mem]
  simp only [permG, trD_trD]
  exact h j

/-- **The transposed scheduler is admissible.** -/
theorem admissible_tr (alg : GridAlgo) (N : ℕ) (c : GConfig alg.colours alg.robots)
    (σ : ℕ → Fin alg.robots → Dir → Dir) (h : AdmissibleG (withStart alg c) N N σ) :
    AdmissibleG (withStart alg (trC c)) N N (trS σ) := by
  intro t i
  obtain ⟨h1, h2⟩ := h t i
  rw [runG_tr]
  exact frame_tr N (runG (withStart alg c) N N σ t) _ (σ t i) h1 h2

/-- Transposition is an involution on schedulers. -/
lemma trS_trS {r : ℕ} (σ : ℕ → Fin r → Dir → Dir) : trS (trS σ) = σ := by
  funext t i d; simp [trS, trF, trD_trD]

end MobilityMatters.Theorems.GridTwoRobotsSym

#print axioms MobilityMatters.Theorems.GridTwoRobotsSym.canonG_perm
#print axioms MobilityMatters.Theorems.GridTwoRobotsSym.runG_tr
#print axioms MobilityMatters.Theorems.GridTwoRobotsSym.admissible_tr
