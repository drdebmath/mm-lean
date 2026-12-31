module

public import MobilityMatters.Survey.PartitioningPlane.Rows.KEpf.Solver.Events
public import MobilityMatters.Survey.PartitioningPlane.Rows.KEpf.Solver.Balance
public import MobilityMatters.Formalization.Bound.PartitioningPlane.KEpf
public import MobilityMatters.Assemble.Plane.ComposeAdmissible

@[expose] public section

/-!
# The two rows of `k_epf`: one program for each group size (hub task #7084)

[Bhagat2021kCircle] Theorem 4 (p. 23): "If the initial configuration `C(0) ∈ {I1 ∪ I2 ∪ I3 ∪ I4 ∪
I5}` and `C(0)` does not satisfy the unsolvability criterion stated in Theorem 1, then the robots
would eventually solve the k-epf problem under one axis agreement".  The criterion (Theorem 1,
p. 6) is the class `IsI5Odd`; the starts have distinct positions (§6, p. 22).  The two rows ask, for
every group size `g = n / |F| > 0`, for one program that solves every admitted start of that group
size outside the class.  They are proved here **by another program** than the paper's: the rule is
in `Solver/Rule.lean`, the program in `Solver/Events.lean` (`prog`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2021kCircle] Theorem 4 (p. 23), row `obligation_Bhagat2021kCircle_k_epf_0` | `obligation_Bhagat2021kCircle_k_epf_0_at_model_proved` | PROVED (Theorem 4, by another program) |
| no colours are needed, row `obligation_optimal_colours_k_epf` | `obligation_optimal_colours_k_epf_at_model_proved` | PROVED (Theorem 4, by another program) |
| the program solves every admitted start of its group size outside `IsI5Odd` | `solver_solves` | PROVED |
| the class of the rows has an admitted instance for every group size | `class_inhabited` | PROVED |
| an event run of the program is a run of the rule | `exists_arun` | PROVED |
| [Bhagat2021kCircle] Algorithm-k-epf (p. 23), AlgorithmOneAxis (Theorem 2) | -- | NOT FORMALISED |

**Hypotheses.**  Those of the generated model and of the class only: the start is admitted (distinct
positions, distinct fixed points, `|F|` divides `n`, `n ≥ 2`), it is not in `IsI5Odd`, and
`n / |F| = g`.  The runs are the fair ASYNC event runs with stale Looks, non-rigid moves of least
length `1` and frames of the one-axis agreement, chosen anew at every Look; the paper's robots keep
their frames, so the statement covers more runs than the paper's.

**Two lemmas of the paper are false as printed** (read twice against the PDF; argued here by hand,
not in Lean).  Neither shows that the paper's algorithm fails, and nothing here uses them.
* Lemma 1, case 4 (p. 14): the agreed direction of the x-axis can flip.  `k = 1`,
  `F = {(0,10), (0,-20), (20,0), (-20,0)}`, `R = {(10,1), (-9,-3), (1000,0), (-1000,0)}`.  The
  positive side is the right one (§4, condition 3, p. 7: distance `10.05 < 11.40`).  The candidate
  `(10,1)` of the target `(0,10)`, stopped at `(8,2.8)`, is at distance `12.32` from `(20,0)`, so now
  the left side has more progress.
* Lemma 10 (p. 23): a robot inside a circle moves out to it (Algorithm 1, lines 1-6).  `k = 1`,
  `F = {(-9,0), (9,0)}`, `ρ = 3`, `R = {(-8,0), (13,0)}`: the left robot is still moving to `(-6,0)`
  when the right one reaches `(12,0)` and Property 1 starts to hold.
-/

namespace MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver

open Classical
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.Symmetry (northMirror)
open MobilityMatters.Survey.PartitioningPlane.Models

noncomputable section

/-! ## From the event runs of the model to runs of the rule -/

section Generic
variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

/-- The positions of a state. -/
def spos (st : EState sys S) (i : Fin n) : sys.Pos := (st.conf i).1.1

/-- The stop point that a memoryless algorithm fixes at a Look. -/
def gstop (alg : Algorithm sys S) (s₀ : S) (a : sys.Adv) (cf : Fin n → sys.Pos × sys.Light)
    (i : Fin n) : sys.Pos := sys.move a cf i (alg.compute s₀ (sys.look a cf i)).2.2

/-- The stop points of a state: a waiting robot stops where it is. -/
def gtgt (alg : Algorithm sys S) (s₀ : S) (st : EState sys S) (i : Fin n) : sys.Pos :=
  match st.phase i with
  | .idle => spos st i
  | .looked a cf => gstop alg s₀ a cf i
  | .moving y => y

theorem gtgt_congr {s₀ : S} {st st' : EState sys S} {j : Fin n} (h : st'.phase j = st.phase j)
    (hp : spos st' j = spos st j) : gtgt alg s₀ st' j = gtgt alg s₀ st j := by
  unfold gtgt; rw [h, hp]

/-- **One event**: nothing, a move of one robot towards its stop point, or a Look. -/
theorem ev_step {s₀ : S} (hcomp : ∀ s v, alg.compute s v = alg.compute s₀ v) (st : EState sys S)
    (adv : sys.Adv) (ev : Ev n sys.Pos) :
    ((spos (st.run alg paths adv ev) = spos st ∧
        gtgt alg s₀ (st.run alg paths adv ev) = gtgt alg s₀ st) ∨
      (∃ k q, (paths.on (spos st k) (gtgt alg s₀ st k) q ∨ q = gtgt alg s₀ st k) ∧
        spos (st.run alg paths adv ev) = Function.update (spos st) k q ∧
        gtgt alg s₀ (st.run alg paths adv ev) = gtgt alg s₀ st) ∨
      ∃ i, ev = .look i ∧ st.phase i = .idle) ∧
    ∀ i, ev = .look i → st.phase i = .idle → spos st i = gtgt alg s₀ st i ∧
      spos (st.run alg paths adv ev) = spos st ∧
      gtgt alg s₀ (st.run alg paths adv ev) =
        Function.update (gtgt alg s₀ st) i (gstop alg s₀ adv st.seen i) := by
  refine ⟨?_, ?_⟩
  swap
  · rintro i rfl hi
    have hsp : spos (st.run alg paths adv (.look i)) = spos st := by
      funext j; simp only [EState.run, hi, spos]
    refine ⟨by simp only [gtgt, hi], hsp, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [gtgt, EState.run, hi, Function.update_self]
    · rw [Function.update_of_ne hj]
      refine gtgt_congr ?_ (congrFun hsp j)
      simp only [EState.run, hi, Function.update_of_ne hj]
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl ⟨rfl, rfl⟩
  · cases hi : st.phase i with
    | idle => exact Or.inr (Or.inr ⟨i, rfl, hi⟩)
    | looked a cf =>
      have : st.run alg paths adv (.look i) = st := by simp only [EState.run, hi]
      rw [this]; exact Or.inl ⟨rfl, rfl⟩
    | moving y =>
      have : st.run alg paths adv (.look i) = st := by simp only [EState.run, hi]
      rw [this]; exact Or.inl ⟨rfl, rfl⟩
  · cases hi : st.phase i with
    | idle =>
      have : st.run alg paths adv (.compute i) = st := by simp only [EState.run, hi]
      rw [this]; exact Or.inl ⟨rfl, rfl⟩
    | moving y =>
      have : st.run alg paths adv (.compute i) = st := by simp only [EState.run, hi]
      rw [this]; exact Or.inl ⟨rfl, rfl⟩
    | looked a cf =>
      left
      have hsp : spos (st.run alg paths adv (.compute i)) = spos st := by
        funext j
        simp only [EState.run, hi, spos]
        have h1 := Function.update_apply st.conf i
          (((st.conf i).1.1, paths.write (sys.look a cf i) (st.conf i).1.2
              (alg.compute (st.conf i).2 (sys.look a cf i)).2.1),
            (alg.compute (st.conf i).2 (sys.look a cf i)).1) j
        rw [h1]
        split_ifs with hj
        · rw [hj]
        · rfl
      refine ⟨hsp, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        have h2 : (st.run alg paths adv (.compute j)).phase j =
            .moving (sys.move a cf j (alg.compute (st.conf j).2 (sys.look a cf j)).2.2) := by
          simp only [EState.run, hi, Function.update_self]
        unfold gtgt; rw [h2, hi, hcomp]; rfl
      · refine gtgt_congr ?_ (congrFun hsp j)
        simp only [EState.run, hi, Function.update_of_ne hj]
  · cases hi : st.phase i with
    | idle =>
      have : st.run alg paths adv (.progress i q) = st := by simp only [EState.run, hi]
      rw [this]; exact Or.inl ⟨rfl, rfl⟩
    | looked a cf =>
      have : st.run alg paths adv (.progress i q) = st := by simp only [EState.run, hi]
      rw [this]; exact Or.inl ⟨rfl, rfl⟩
    | moving y =>
      by_cases hon : paths.on (st.conf i).1.1 y q
      · right; left
        have hsp : spos (st.run alg paths adv (.progress i q)) = Function.update (spos st) i q := by
          funext j
          simp only [EState.run, hi, hon, ite_true, spos]
          have h1 := Function.update_apply st.conf i ((q, (st.conf i).1.2), (st.conf i).2) j
          rw [h1, Function.update_apply]
          split_ifs with hj <;> rfl
        refine ⟨i, q, Or.inl (by simp only [gtgt, hi]; exact hon), hsp, funext fun j => ?_⟩
        by_cases hj : j = i
        · subst hj
          have h2 : (st.run alg paths adv (.progress j q)).phase j = .moving y := by
            simp only [EState.run, hi, hon, ite_true]
          unfold gtgt; rw [h2, hi]
        · refine gtgt_congr ?_ (by rw [hsp, Function.update_of_ne hj])
          simp only [EState.run, hi, hon, ite_true]
      · have : st.run alg paths adv (.progress i q) = st := by
          simp only [EState.run, hi, hon, ite_false]
        rw [this]; exact Or.inl ⟨rfl, rfl⟩
  · cases hi : st.phase i with
    | idle =>
      have : st.run alg paths adv (.arrive i) = st := by simp only [EState.run, hi]
      rw [this]; exact Or.inl ⟨rfl, rfl⟩
    | looked a cf =>
      have : st.run alg paths adv (.arrive i) = st := by simp only [EState.run, hi]
      rw [this]; exact Or.inl ⟨rfl, rfl⟩
    | moving y =>
      right; left
      have hsp : spos (st.run alg paths adv (.arrive i)) = Function.update (spos st) i y := by
        funext j
        simp only [EState.run, hi, spos]
        have h1 := Function.update_apply st.conf i ((y, (st.conf i).1.2), (st.conf i).2) j
        rw [h1, Function.update_apply]
        split_ifs with hj <;> rfl
      refine ⟨i, y, Or.inr (by simp only [gtgt, hi]), hsp, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        have h2 : (st.run alg paths adv (.arrive j)).phase j = .idle := by
          simp only [EState.run, hi, Function.update_self]
        unfold gtgt; rw [h2, hi, hsp]; exact Function.update_self _ _ _
      · refine gtgt_congr ?_ (by rw [hsp, Function.update_of_ne hj])
        simp only [EState.run, hi, Function.update_of_ne hj]

end Generic

section Engine
variable {n : ℕ} (g : ℕ) (F : Multiset P)

/-- The system of the program. -/
abbrev Sy (n g : ℕ) (F : Multiset P) := PlaneAlgo.system axes_k_epf (((prog g).run n).at F)

/-- The algorithm of the program. -/
abbrev Al (n g : ℕ) (F : Multiset P) := ((prog g).run n).landmarkAlgorithm axes_k_epf F

/-- The stop point that the engine fixes at a Look. -/
def stopAt (a : PlaneAdv n) (cf : Fin n → (Sy n g F).Pos × (Sy n g F).Light) (i : Fin n) : P :=
  gstop (Al n g F) () a cf i

variable {g F}

/-- The positions of a state, as points of the plane. -/
def ppos (st : EState (Sy n g F) (planeState axes_k_epf.memory)) (i : Fin n) : P := spos st i

/-- The stop points of a state. -/
def stgt (st : EState (Sy n g F) (planeState axes_k_epf.memory)) (i : Fin n) : P :=
  gtgt (Al n g F) () st i

/-- **The stop point obeys the rule of the program**, in the global plane. -/
theorem stopAt_rule {a : PlaneAdv n} {i : Fin n}
    (ha : (a.frames i).similarity ∈ Common.Plane.oneAxisFrames)
    (st : EState (Sy n g F) (planeState axes_k_epf.memory)) :
    (∃ z, PR g F.toFinset (Finset.univ.image (ppos st)) (ppos st i) z ∧
        stopAt g F a st.seen i ∈ segment ℝ (ppos st i) z ∧
        (stopAt g F a st.seen i = z ∨ 1 ≤ dist (ppos st i) (stopAt g F a st.seen i))) ∨
      ((∀ z, ¬ PR g F.toFinset (Finset.univ.image (ppos st)) (ppos st i) z) ∧
        stopAt g F a st.seen i = ppos st i) := by
  set fr := a.frames i with hfr
  have hsim := isSim_toLocal ha
  have hFi : (F.map fr.toLocal).toFinset = F.toFinset.image fr.toLocal := by
    ext x; simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_image]
  have hSi : (viewAt fr (ppos st) i).seen = (Finset.univ.image (ppos st)).image fr.toLocal := by
    ext x
    show x ∈ Multiset.toFinset _ ↔ _
    rw [Multiset.mem_toFinset, mem_visiblePositions]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
  have hstop : stopAt g F a st.seen i = stopPoint (ppos st i)
      (fr.toGlobal (if h : ∃ z, PR g (F.map fr.toLocal).toFinset (viewAt fr (ppos st) i).seen
        (viewAt fr (ppos st) i).own z then Classical.choose h
        else (viewAt fr (ppos st) i).own)) (a.travel i) 1 := rfl
  have hiff : ∀ u, PR g (F.map fr.toLocal).toFinset (viewAt fr (ppos st) i).seen
      (viewAt fr (ppos st) i).own u ↔
        PR g F.toFinset (Finset.univ.image (ppos st)) (ppos st i) (fr.toGlobal u) := fun u => by
    rw [hFi, hSi]
    show PR g _ _ (fr.toLocal (ppos st i)) u ↔ _
    conv_lhs => rw [← Frame.toLocal_toGlobal fr u]
    exact PR.sim hsim
  by_cases h : ∃ z, PR g (F.map fr.toLocal).toFinset (viewAt fr (ppos st) i).seen
      (viewAt fr (ppos st) i).own z
  · left
    rw [dite_eq_left h] at hstop
    refine ⟨_, (hiff _).1 (Classical.choose_spec h), ?_, ?_⟩
    · rw [hstop]; exact stopPoint_mem_segment _ _ _ _
    · rw [hstop]; exact stopPoint_reaches_or_far _ _ _ _
  · right
    rw [dite_eq_right h] at hstop
    refine ⟨fun z hz => h ⟨fr.toLocal z, (hiff _).2 (by rw [Frame.toGlobal_toLocal]; exact hz)⟩, ?_⟩
    have h1 : fr.toGlobal (viewAt fr (ppos st) i).own = ppos st i := Frame.toGlobal_toLocal _ _
    rw [h1] at hstop
    have := stopPoint_mem_segment (ppos st i) (ppos st i) (a.travel i) 1
    rw [← hstop] at this
    exact seg_self this

/-- **An event run of the program is a run of the rule in normal coordinates.** -/
theorem exists_arun (hF : F.toFinset.Nonempty)
    (r : LandmarkEventRun axes_k_epf ((prog g).run n) F)
    (hfr : ∀ m i, ((show PlaneAdv n from r.adv m).frames i).similarity ∈
      Common.Plane.oneAxisFrames)
    (hfair : ∀ i T, ∃ t ≥ T, r.Completes t i) {f : P → P} {s : ℝ} (hf : IsSim f s)
    (he : F.toFinset.image f = repr F.toFinset) :
    ∃ R : ARun n (NRule g (repr F.toFinset)) s,
      (∀ t i, R.pos t i = f (r.posAt t i)) ∧ ∀ i, R.tgt 0 i = f (r.posAt 0 i) := by
  have hcomp : ∀ s v, (Al n g F).compute s v = (Al n g F).compute () v := fun _ _ => rfl
  have himg : ∀ p : Fin n → P, (Finset.univ.image p).image f =
      Finset.univ.image (fun i => f (p i)) := fun p => by
    rw [Finset.image_image]; rfl
  have hupd : ∀ (p : Fin n → P) (k : Fin n) (q : P), (fun i => f (Function.update p k q i)) =
      Function.update (fun i => f (p i)) k (f q) := fun p k q => by
    funext i
    by_cases h : i = k
    · subst h; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  have hlk : ∀ t i, ppos (r.state t) i = stgt (r.state t) i →
      ppos (r.state (t + 1)) = ppos (r.state t) →
      stgt (r.state (t + 1)) = Function.update (stgt (r.state t)) i
        (stopAt g F (r.adv t) (r.state t).seen i) →
      LookAt (NRule g (repr F.toFinset)) s (fun j => f (ppos (r.state t) j))
        (fun j => f (stgt (r.state t) j)) (fun j => f (ppos (r.state (t + 1)) j))
        (fun j => f (stgt (r.state (t + 1)) j)) i := by
    intro t i h1 h2 h3
    refine ⟨congrArg f h1, by rw [h2], ?_⟩
    rcases stopAt_rule (hfr t i) (r.state t) with ⟨z, h4, h5, h6⟩ | ⟨h4, h5⟩
    · left
      refine ⟨f z, f (stopAt g F (r.adv t) (r.state t).seen i), ?_, hf.seg h5, ?_, ?_⟩
      · rw [← himg]; exact (PR_iff hF hf he).1 h4
      · refine h6.imp (fun h => by rw [h]) fun h => ?_
        rw [hf.dist]; nlinarith [hf.1]
      · rw [h3, hupd]
    · right
      refine ⟨fun z hz => ?_, ?_⟩
      · obtain ⟨h', -, -, e⟩ := hf.exists_inv
        rw [← himg, ← e z] at hz
        exact h4 _ ((PR_iff hF hf he).2 hz)
      · rw [h3, h5, h1, Function.update_eq_self]
  refine ⟨⟨fun t i => f (ppos (r.state t) i), fun t i => f (stgt (r.state t) i), fun t => ?_,
    fun i T => ?_⟩, fun _ _ => rfl, fun i => rfl⟩
  · have hstep := ev_step (paths := landmarkPaths axes_k_epf ((prog g).run n) F) hcomp
      (r.state t) (r.adv t) (r.ev t)
    rcases hstep.1 with ⟨h1, h2⟩ | ⟨k, q, hq, h1, h2⟩ | ⟨i, h1, h2⟩
    · left
      have h1' : ppos (r.state (t + 1)) = ppos (r.state t) := h1
      have h2' : stgt (r.state (t + 1)) = stgt (r.state t) := h2
      constructor
      · show (fun i => f (ppos (r.state (t + 1)) i)) = _
        rw [h1']
      · show (fun i => f (stgt (r.state (t + 1)) i)) = _
        rw [h2']
    · right; left
      have hq' : (show P from q) ∈ segment ℝ (ppos (r.state t) k) (stgt (r.state t) k) := by
        rcases hq with hq | hq
        · exact hq
        · rw [hq]; exact right_mem_segment ℝ _ _
      have h1' : ppos (r.state (t + 1)) = Function.update (ppos (r.state t)) k (show P from q) := h1
      have h2' : stgt (r.state (t + 1)) = stgt (r.state t) := h2
      refine ⟨k, f q, hf.seg hq', ?_, ?_⟩
      · show (fun i => f (ppos (r.state (t + 1)) i)) = _
        rw [h1']; exact hupd _ _ _
      · show (fun i => f (stgt (r.state (t + 1)) i)) = _
        rw [h2']
    · obtain ⟨h3, h4, h5⟩ := hstep.2 i h1 h2
      exact Or.inr (Or.inr ⟨i, hlk t i h3 h4 h5⟩)
  · obtain ⟨a, -, ha, -, ⟨h1, h2⟩, -⟩ := r.cycle_of_completes (hfair i) T
    obtain ⟨h3, h4, h5⟩ := (ev_step (paths := landmarkPaths axes_k_epf ((prog g).run n) F) hcomp
      (r.state a) (r.adv a) (r.ev a)).2 i h1 h2
    exact ⟨a, ha, hlk a i h3 h4 h5⟩

end Engine

/-! ## The rule is correct in each normal form -/

section Kinds
variable {n : ℕ}

/-- Every point of `N` has exactly `g` robots, and no robot is elsewhere. -/
def GoodN (N : Finset P) (g : ℕ) (p : Fin n → P) : Prop :=
  (∀ q ∈ N, cntAt Finset.univ p q = g) ∧ ∀ k, p k ∈ N

/-- The measure for one fixed point: the robots that will not stand there, and their distances. -/
def oneM (f : P) (δ : ℝ) (t : Fin n → P) : ℕ ×ₗ ℕ :=
  toLex ((Finset.univ.filter fun k => t k ≠ f).card, ⌈(∑ k, dist (t k) f) / δ⌉₊)

theorem oneM_lt {f : P} {δ : ℝ} (hδ : 0 < δ) {t : Fin n → P} {i : Fin n} {w : P} (hx : t i ≠ f)
    (hw : w ∈ segment ℝ (t i) f) (hwz : w = f ∨ δ ≤ dist (t i) w) :
    oneM f δ (Function.update t i w) < oneM f δ t := by
  unfold oneM
  by_cases hwf : w = f
  · refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
    show (Finset.univ.filter fun k => Function.update t i w k ≠ f).card <
      (Finset.univ.filter fun k => t k ≠ f).card
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun l hl => ?_).2 ⟨i, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hl ⊢
      by_cases h : l = i
      · subst h; rw [Function.update_self] at hl; exact absurd hwf hl.2
      · rw [Function.update_of_ne h] at hl; exact hl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    · rw [Finset.mem_filter, Function.update_self]; exact fun h => h.2 hwf
  · refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨?_, ?_⟩)
    · show (Finset.univ.filter fun k => Function.update t i w k ≠ f).card =
        (Finset.univ.filter fun k => t k ≠ f).card
      congr 1
      refine Finset.filter_congr fun l _ => ?_
      by_cases h : l = i
      · subst h; rw [Function.update_self]; exact ⟨fun _ => hx, fun _ => hwf⟩
      · rw [Function.update_of_ne h]
    · refine ceil_step hδ (Finset.sum_nonneg fun _ _ => dist_nonneg) ?_
      rw [sum_update (Finset.mem_univ i) t w (fun q => dist q f)]
      have := dist_add_dist_of_mem_segment hw
      have := hwz.resolve_left hwf
      linarith

/-- One fixed point: every robot goes there. -/
theorem works_one (f : P) {δ : ℝ} (hδ : 0 < δ) :
    Works (n := n) (α := ℕ ×ₗ ℕ) (fun _ x z => x ≠ f ∧ z = f) δ (fun p => ∀ k, p k = f)
      (fun p t m => (∀ k, t k ∈ segment ℝ (p k) f) ∧ m = oneM f δ t) where
  move := by
    rintro p t m ⟨h1, h2⟩ k q hq
    refine ⟨m, le_rfl, fun l => ?_, h2⟩
    by_cases h : l = k
    · subst h; rw [Function.update_self]; exact seg_rest (h1 l) hq
    · rw [Function.update_of_ne h]; exact h1 l
  look := by
    rintro p t m ⟨h1, h2⟩ i z w hi ⟨hx, rfl⟩ hw hwz
    refine ⟨_, ?_, fun l => ?_, rfl⟩
    · rw [h2]; rw [hi] at hx hw hwz; exact oneM_lt hδ hx hw hwz
    · by_cases h : l = i
      · subst h; rw [Function.update_self]; exact hw
      · rw [Function.update_of_ne h]; exact h1 l
  final := by
    intro p t m _ hno k
    by_contra h
    exact hno k f ⟨h, rfl⟩

/-- Asymmetric fixed points: the whole team fills them, as one side. -/
theorem works_side {tg : ℕ → P} {m g : ℕ} (hT : TgOK tg m 1) (hg : 0 < g) (hn : n = g * m)
    {δ : ℝ} (hδ : 0 < δ) :
    Works (n := n) (SideRule tg m g 1) δ
      (fun p => (∀ i < m, cntAt Finset.univ p (tg i) = g) ∧ ∀ k, ∃ i < m, tg i = p k)
      (fun p t M => FillInv Finset.univ p t tg 1 m g δ (fun _ => True) M) where
  move := by
    intro p t m h k q hq
    exact fill_move hT hg trivial (fun _ _ _ _ => trivial) h (by simpa using hn)
      (Finset.mem_univ _) hq
  look := by
    intro p t m h i z w hi hr hw hwz
    exact fill_look hT (Or.inl rfl) hδ h (by simpa using hn) (Finset.mem_univ _) hi hr hw hwz
  final := by
    intro p t m h hno
    have := fill_final hT (Or.inl rfl) h (by simpa using hn) fun i _ z => hno i z
    exact ⟨this.1, fun k => this.2 k (Finset.mem_univ _)⟩

/-- The invariant over symmetric fixed points: side stage, axis stage or balance stage. -/
def SymInv (T : Fix) (g : ℕ) (δ : ℝ) (p t : Fin n → P) (m : ℕ ×ₗ (MM × MM)) : Prop :=
  (∃ M, m = toLex (0, M) ∧ SInv T g p t δ M) ∨ (∃ M, m = toLex (1, M) ∧ TInv T g p t δ M) ∨
    (m = toLex (2, (balM T g δ t, toLex (0, toLex (0, 0)))) ∧ JInv T g p t)

/-- **Symmetric fixed points.** -/
theorem works_sym {T : Fix} {g : ℕ} (hT : FixOK T) (hg : 0 < g) (hn : n = g * (2 * T.m + T.a))
    {δ : ℝ} (hδ : 0 < δ) :
    Works (n := n) (SymRule T g) δ (Good T g) (SymInv T g δ) where
  move := by
    intro p t m h k q hq
    rcases h with ⟨M, rfl, h⟩ | ⟨M, rfl, h⟩ | ⟨rfl, h⟩
    · obtain ⟨M', hM, h'⟩ := h.move hT hg hq
      exact ⟨toLex (0, M'), Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, hM⟩), Or.inl ⟨M', rfl, h'⟩⟩
    · rcases h.move hT hg hq with h' | ⟨M', h'⟩
      · exact ⟨_, le_rfl, Or.inr (Or.inl ⟨M, rfl, h'⟩)⟩
      · exact ⟨toLex (0, M'), Prod.Lex.toLex_le_toLex.2 (Or.inl (by simp)), Or.inl ⟨M', rfl, h'⟩⟩
    · rcases h.move (δ := δ) hT hg hn hq with h' | ⟨M', h'⟩ | ⟨M', h'⟩
      · exact ⟨_, le_rfl, Or.inr (Or.inr ⟨rfl, h'⟩)⟩
      · exact ⟨toLex (0, M'), Prod.Lex.toLex_le_toLex.2 (Or.inl (by simp)), Or.inl ⟨M', rfl, h'⟩⟩
      · exact ⟨toLex (1, M'), Prod.Lex.toLex_le_toLex.2 (Or.inl (by simp)), Or.inr (Or.inl ⟨M', rfl, h'⟩)⟩
  look := by
    intro p t m h i z w hi hr hw hwz
    rcases h with ⟨M, rfl, h⟩ | ⟨M, rfl, h⟩ | ⟨rfl, h⟩
    · obtain ⟨M', hM, h'⟩ := h.look hT hg hδ hi hr hw hwz
      exact ⟨toLex (0, M'), Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hM⟩), Or.inl ⟨M', rfl, h'⟩⟩
    · obtain ⟨M', hM, h'⟩ := h.look hT hδ hi hr hw hwz
      exact ⟨toLex (1, M'), Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hM⟩), Or.inr (Or.inl ⟨M', rfl, h'⟩)⟩
    · rcases h.look hT hg hδ hn hi hr hw hwz with ⟨h', hM⟩ | ⟨M', h'⟩ | ⟨M', h'⟩
      · exact ⟨toLex (2, (balM T g δ (Function.update t i w), toLex (0, toLex (0, 0)))),
          Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.mk_lt_mk.2 (Or.inl ⟨hM, le_rfl⟩)⟩),
          Or.inr (Or.inr ⟨rfl, h'⟩)⟩
      · exact ⟨toLex (0, M'), Prod.Lex.toLex_lt_toLex.2 (Or.inl (by simp)), Or.inl ⟨M', rfl, h'⟩⟩
      · exact ⟨toLex (1, M'), Prod.Lex.toLex_lt_toLex.2 (Or.inl (by simp)), Or.inr (Or.inl ⟨M', rfl, h'⟩)⟩
  final := by
    intro p t m h hno
    rcases h with ⟨M, -, h⟩ | ⟨M, -, h⟩ | ⟨-, h⟩
    · exact h.final hT hg hno
    · exact (h.final hT hno).elim
    · exact h.final hT hg hn hno

/-- When the balance stage sees equal sides and an empty axis, the group size is odd and some
fixed point is on the axis. -/
theorem odd_of_eqv {T : Fix} {g : ℕ} (hg : 0 < g) (hn : n = g * (2 * T.m + T.a)) {p : Fin n → P}
    (hinj : Function.Injective p) (hB : BSee T g p) (hE : Eqv p) : Odd g ∧ 0 < T.a := by
  have h1 := hB.not_ready hg hn hinj hE.1 (Or.inl rfl : Sgn 1)
  have h2 := card_three p
  have h3 : n = 2 * (g * T.m) + T.a * g := by rw [hn]; ring
  have h4 := hE.1; have h5 := hE.2
  unfold AX at h4
  constructor
  · rw [← Nat.not_even_iff_odd]
    intro he
    have h6 : T.a * g = T.a * (g / 2) + T.a * (g / 2) := by
      rw [← mul_add]; congr 1; obtain ⟨r, rfl⟩ := he; omega
    have h7 : low T g = g * T.m + T.a * (g / 2) := by simp [low, he]
    omega
  · rcases Nat.eq_zero_or_pos T.a with h6 | h6
    · exfalso
      rw [h6] at h3
      have h7 : low T g = g * T.m := by simp [low, h6]
      omega
    · exact h6

/-- **Every run of the rule in normal coordinates ends in a partition**, if the start stands apart
and is not in the excluded class. -/
theorem normal_run {N : Finset P} (hN : Nice N) (hne : N.Nonempty) {g : ℕ} (hg : 0 < g)
    (hn : n = g * N.card) {δ : ℝ} (hδ : 0 < δ) (r : ARun n (NRule g N) δ)
    (h0 : r.tgt 0 = r.pos 0) (hinj : Function.Injective (r.pos 0))
    (hex : ¬ (N.image mu = N ∧ Odd g ∧ (∃ q ∈ N, q 0 = 0) ∧ (∀ k, r.pos 0 k 0 ≠ 0) ∧
      ∀ k, ∃ l, r.pos 0 l = mu (r.pos 0 k))) :
    ∃ T, (∀ t ≥ T, r.pos t = r.pos T) ∧ GoodN N g (r.pos T) := by
  by_cases h1 : N.card = 1
  · obtain ⟨f, rfl⟩ := Finset.card_eq_one.1 h1
    have hR : NRule g {f} = fun _ x z => x ≠ f ∧ z = f := by
      funext S x z
      simp only [NRule, Finset.card_singleton, ite_true, Finset.mem_singleton]
    obtain ⟨T, h2, h3⟩ := (hR ▸ works_one f hδ : Works (n := n) (α := ℕ ×ₗ ℕ) (NRule g {f}) δ _ _).converge
      r ⟨fun k => by rw [h0]; exact left_mem_segment ℝ _ _, rfl⟩
    refine ⟨T, h2, fun q hq => ?_, fun k => by rw [h3 k]; exact Finset.mem_singleton_self f⟩
    rw [Finset.mem_singleton.1 hq]
    unfold cntAt
    rw [Finset.filter_true_of_mem fun k _ => h3 k, Finset.card_univ, Fintype.card_fin, hn, h1,
      mul_one]
  have h2 : 2 ≤ N.card := by have := Finset.card_pos.2 hne; omega
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fixOf_spec N
  by_cases h3 : N.image mu = N
  · have hd : ∀ f ∈ N, f 0 = 0 ∨ 2 ≤ |f 0| := by
      rcases hN with h | h | h
      · exact absurd h h1
      · exact h.2.2
      · exact absurd h3 (h.2.1 0)
    have hmemP : ∀ i < (fixOf N).m, (fixOf N).tg i ∈ N ∧ 0 < (fixOf N).tg i 0 := fun i hi => by
      have : (fixOf N).tg i ∈ N.filter fun p => 0 < p 0 :=
        f6 ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
      exact Finset.mem_filter.1 this
    have hmemA : ∀ i < (fixOf N).a, (fixOf N).ax i ∈ N := fun i hi => by
      have : (fixOf N).ax i ∈ N.filter fun p => p 0 = 0 :=
        f5 ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
      exact (Finset.mem_filter.1 this).1
    have hmu : ∀ q ∈ N, mu q ∈ N := fun q hq => h3 ▸ Finset.mem_image_of_mem _ hq
    have hT : FixOK (fixOf N) := ⟨⟨f3, fun i hi => by
      obtain ⟨h4, h5⟩ := hmemP i hi
      rcases hd _ h4 with h6 | h6
      · linarith
      · rw [abs_of_pos h5] at h6; linarith, fun i j h hj => by
      rw [one_mul, one_mul]; exact f4 i j h hj⟩, f1, f2⟩
    have hcard : N.card = 2 * (fixOf N).m + (fixOf N).a := by
      have e1 : (N.filter fun p => 0 < p 0).card = (fixOf N).m := by
        rw [← f6, Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj e
        exact f3 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e
      have e2 : (N.filter fun p => p 0 = 0).card = (fixOf N).a := by
        rw [← f5, Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj e
        exact f2 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e
      have e3 : (N.filter fun p => p 0 < 0).card = (fixOf N).m := by
        rw [← e1, ← Finset.card_image_of_injective _ mu_inj]
        congr 1
        ext q
        rw [mem_image_mu, Finset.mem_filter, Finset.mem_filter, mu_zero]
        constructor
        · rintro ⟨h4, h5⟩; exact ⟨by have := hmu _ h4; rwa [mu_mu] at this, by linarith⟩
        · rintro ⟨h4, h5⟩; exact ⟨hmu _ h4, by linarith⟩
      have e4 := Finset.card_filter_add_card_filter_not (s := N) (fun p => p 0 = 0)
      have e5 := Finset.card_filter_add_card_filter_not (s := N.filter fun p => ¬ p 0 = 0)
        (fun p => 0 < p 0)
      rw [Finset.filter_filter, Finset.filter_filter] at e5
      have e6 : (N.filter fun p => ¬ p 0 = 0 ∧ 0 < p 0) = N.filter fun p => 0 < p 0 :=
        Finset.filter_congr fun p _ => ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
      have e7 : (N.filter fun p => ¬ p 0 = 0 ∧ ¬ 0 < p 0) = N.filter fun p => p 0 < 0 :=
        Finset.filter_congr fun p _ => ⟨fun h => lt_of_le_of_ne (not_lt.1 h.2) h.1,
          fun h => ⟨h.ne, not_lt.2 h.le⟩⟩
      rw [e6, e7] at e5
      omega
    have hR : NRule g N = SymRule (fixOf N) g := by
      funext S x z; unfold NRule; rw [ite_eq_right h1, ite_eq_left h3]
    have hJ : JInv (fixOf N) g (r.pos 0) (r.tgt 0) := by
      refine ⟨hinj, fun hB hE => ?_, Or.inl fun k => by rw [h0]⟩
      by_contra hA
      rw [Finset.not_nonempty_iff_eq_empty] at hA
      obtain ⟨h4, h5⟩ := odd_of_eqv hg (hcard ▸ hn) hinj hB hE
      have h6 : ∀ k, r.pos 0 k 0 ≠ 0 := fun k hk => by
        have : k ∈ AX (r.pos 0) := mem_AX.2 hk
        rw [Finset.card_eq_zero.1 hE.1] at this; simp at this
      refine hex ⟨h3, h4, ⟨_, hmemA 0 h5, f1 0⟩, h6, fun k => ?_⟩
      by_contra h7
      have : r.pos 0 k ∈ Asy (Finset.univ.image (r.pos 0)) := Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), h6 k, fun hm => h7 (by
          obtain ⟨l, -, e⟩ := Finset.mem_image.1 hm; exact ⟨l, e⟩)⟩
      rw [hA] at this; simp at this
    obtain ⟨T, h4, h5⟩ := (hR ▸ works_sym hT hg (hcard ▸ hn) hδ :
      Works (n := n) (NRule g N) δ _ _).converge r (Or.inr (Or.inr ⟨rfl, hJ⟩))
    refine ⟨T, h4, fun q hq => ?_, fun k => ?_⟩
    · rcases lt_trichotomy (q 0) 0 with h6 | h6 | h6
      · have : mu q ∈ N.filter fun p => 0 < p 0 :=
          Finset.mem_filter.2 ⟨hmu q hq, by rw [mu_zero]; linarith⟩
        rw [← f6] at this
        obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
        have := h5.sides (-1) (Or.inr rfl) i (Finset.mem_range.1 hi)
        have e' : (fixOf N).tgs (-1) i = q := by
          unfold Fix.tgs; rw [ite_eq_right (by norm_num), e, mu_mu]
        rwa [e'] at this
      · have : q ∈ N.filter fun p => p 0 = 0 := Finset.mem_filter.2 ⟨hq, h6⟩
        rw [← f5] at this
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 this
        exact h5.axis i (Finset.mem_range.1 hi)
      · have : q ∈ N.filter fun p => 0 < p 0 := Finset.mem_filter.2 ⟨hq, h6⟩
        rw [← f6] at this
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 this
        have := h5.sides 1 (Or.inl rfl) i (Finset.mem_range.1 hi)
        rwa [show (fixOf N).tgs 1 i = (fixOf N).tg i by simp [Fix.tgs]] at this
    · rcases h5.all k with ⟨i, hi, e⟩ | ⟨s, hs, i, hi, e⟩
      · rw [← e]; exact hmemA i hi
      · rw [← e]
        unfold Fix.tgs
        split_ifs
        · exact (hmemP i hi).1
        · exact hmu _ (hmemP i hi).1
  · have hd : ∀ f ∈ N, 2 ≤ f 0 := by
      rcases hN with h | h | h
      · exact absurd h h1
      · exact absurd h.2.1 h3
      · exact h.2.2
    have hall : (N.filter fun p => 0 < p 0) = N :=
      Finset.filter_true_of_mem fun p hp => by linarith [hd p hp]
    rw [hall] at f6
    have hmem : ∀ i < (fixOf N).m, (fixOf N).tg i ∈ N := fun i hi => by
      have := Finset.mem_image_of_mem (fixOf N).tg (Finset.mem_range.2 hi)
      rwa [f6] at this
    have hT : TgOK (fixOf N).tg (fixOf N).m 1 := ⟨f3, fun i hi => by
      rw [one_mul]; exact hd _ (hmem i hi), fun i j h hj => by
      rw [one_mul, one_mul]; exact f4 i j h hj⟩
    have hcard : N.card = (fixOf N).m := by
      conv_lhs => rw [← f6]
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj e
      exact f3 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e
    have hn' : n = g * (fixOf N).m := hcard ▸ hn
    have hR : NRule g N = SideRule (fixOf N).tg (fixOf N).m g 1 := by
      funext S x z; unfold NRule; rw [ite_eq_right h1, ite_eq_right h3]
    obtain ⟨M, hM⟩ := fill_init (I := (Finset.univ : Finset (Fin n))) (p := r.pos 0)
      (tgt := r.tgt 0) (δ := δ) (Rg := fun _ => True) hT hg (by simpa using hn')
      (fun _ _ => trivial) (fun k _ l _ e => hinj e) fun k _ => Or.inl (by rw [h0])
    obtain ⟨T, h4, h5, h6⟩ := (hR ▸ works_side hT hg hn' hδ :
      Works (n := n) (NRule g N) δ _ _).converge r hM
    refine ⟨T, h4, fun q hq => ?_, fun k => ?_⟩
    · rw [← f6] at hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
      exact h5 i (Finset.mem_range.1 hi)
    · obtain ⟨i, hi, e⟩ := h6 k
      rw [← e]; exact hmem i hi

end Kinds

/-! ## The program solves the class -/

/-- The program for the group size `g`, as a program of the model. -/
def solver (g : ℕ) : model_k_epf.Algo :=
  ⟨prog g, parts_k_epf.uniform_admissible axes_k_epf goal_k_epf rfl _⟩

/-- **[Bhagat2021kCircle] Theorem 4 (p. 23), by another program**: the program for the group size
`g` solves every admitted start of that group size outside the excluded class. -/
theorem solver_solves {g : ℕ} (hg : 0 < g) (w : model_k_epf.World) (hw : ¬ IsI5Odd w.1)
    (hgw : w.1.1 / Multiset.card w.1.2.pattern = g) : model_k_epf.Solves (solver g) w := by
  obtain ⟨hteam, -, hinj, hnd, hcpos, hdvd, hnpos⟩ := w.2
  have hsuff : (parts_k_epf.landmarkEvents axes_k_epf).solves w.1.1 ((prog g).run w.1.1) w.1 → 
      model_k_epf.Solves (solver g) w := fun h => by
    refine Eq.mpr (congrArg (fun a => (composeLandmark axes_k_epf goal_k_epf parts_k_epf).Solves a w)
      (uniformRun_of_ok (parts_k_epf.landmarkAdmitsIdle axes_k_epf goal_k_epf none rfl)
        (solver g) hteam)) ?_
    exact (composeLandmark_solves_iff axes_k_epf goal_k_epf parts_k_epf none ⟨rfl, rfl⟩ _ w).2
      ⟨rfl, h⟩
  refine hsuff ?_
  intro hww r d hadm
  obtain ⟨hc0, hfr, ⟨hfin, hcr⟩, hfair, -⟩ := hadm
  have hcr0 : d.crashed = ∅ := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcr)
  have hfair' : ∀ i T, ∃ t ≥ T, r.Completes t i := fun i T =>
    hfair i (by rw [hcr0]; exact Set.notMem_empty i)
      (fun ⟨t, ht⟩ => Bool.false_ne_true ht.1) T
  have hFne : w.1.2.pattern.toFinset.Nonempty := by
    obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.1 hcpos
    exact ⟨q, Multiset.mem_toFinset.2 hq⟩
  obtain ⟨hN, f, s, hf, he⟩ := repr_spec hFne
  obtain ⟨R, hR, hR0⟩ := exists_arun hFne r (fun m i => hfr m i) hfair' hf he
  have hp0 : ∀ i, r.posAt 0 i = w.1.2.start i := fun i => by
    show ((r.c₀ i).1.1 : P) = _; rw [hc0]; rfl
  have hcardF : w.1.2.pattern.toFinset.card = Multiset.card w.1.2.pattern :=
    Multiset.toFinset_card_of_nodup hnd
  have hcardN : (repr w.1.2.pattern.toFinset).card = Multiset.card w.1.2.pattern := by
    conv_lhs => rw [← he]
    rw [Finset.card_image_of_injective _ hf.inj, hcardF]
  have hn : w.1.1 = g * (repr w.1.2.pattern.toFinset).card := by
    rw [hcardN, ← hgw]; exact (Nat.div_mul_cancel hdvd).symm
  have hne : (repr w.1.2.pattern.toFinset).Nonempty := he ▸ hFne.image f
  obtain ⟨T, h1, h2, h3⟩ := normal_run hN hne hg hn hf.1 R
    (funext fun i => by rw [hR0, hR]) (fun a b e => by
      rw [hR, hR, hp0, hp0] at e; exact hinj (hf.inj e)) (by
    rintro ⟨k1, k2, ⟨q, hq, hq0⟩, k3, k4⟩
    apply hw
    obtain ⟨-, e, a, b, hee, h1⟩ := id hf
    have hs := hf.1
    have hes : e * s ≠ 0 := mul_ne_zero (by rcases hee with rfl | rfl <;> norm_num) hs.ne'
    have hcomm : ∀ x, f (northMirror (-a / (e * s)) x) = mu (f x) := fun x => by
      refine pt_ext ?_ ?_
      · rw [mu_zero, (h1 _).1, (h1 _).1]
        show e * s * (2 * (-a / (e * s)) - x 0) + a = -(e * s * x 0 + a)
        have key : e * s * (-a / (e * s)) = -a := by
          rw [mul_comm]; exact div_mul_cancel₀ _ hes
        linear_combination 2 * key
      · rw [mu_one, (h1 _).2, (h1 _).2]; rfl
    have hz : ∀ x : P, x 0 = -a / (e * s) ↔ f x 0 = 0 := fun x => by
      rw [(h1 x).1, eq_div_iff hes]
      constructor <;> intro h <;> linarith
    refine ⟨-a / (e * s), fun i => ?_, ?_, fun i => ?_, ?_, hgw ▸ k2⟩
    · obtain ⟨l, hl⟩ := k4 i
      rw [hR, hR, hp0, hp0, ← hcomm] at hl
      exact ⟨l, hf.inj hl⟩
    · have hminj : Function.Injective (northMirror (-a / (e * s))) := fun x y e' =>
        hf.inj (mu_inj (by rw [← hcomm, ← hcomm, e']))
      refine (Multiset.Nodup.ext (hnd.map hminj) hnd).2 fun x => ?_
      have hsub : ∀ y, y ∈ w.1.2.pattern ↔ f y ∈ repr w.1.2.pattern.toFinset := fun y => by
        rw [← he, Finset.mem_image]
        constructor
        · exact fun hy => ⟨y, Multiset.mem_toFinset.2 hy, rfl⟩
        · rintro ⟨u, hu, e'⟩; rw [← hf.inj e']; exact Multiset.mem_toFinset.1 hu
      have hinv : northMirror (-a / (e * s)) (northMirror (-a / (e * s)) x) = x :=
        hf.inj (by rw [hcomm, hcomm, mu_mu])
      rw [Multiset.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hsub, hcomm, ← k1]; exact Finset.mem_image_of_mem _ ((hsub y).1 hy)
      · intro hx
        refine ⟨northMirror (-a / (e * s)) x, ?_, hinv⟩
        rw [hsub, hcomm, ← k1]; exact Finset.mem_image_of_mem _ ((hsub x).1 hx)
    · have := k3 i
      rw [hR, hp0] at this
      exact fun h => this ((hz _).1 h)
    · rw [← he] at hq
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨y, Multiset.mem_toFinset.1 hy, (hz y).2 hq0⟩)
  show Goal (w.1.2.pattern.toFinset) r.posAt
  refine goal_iff_validPartition.2 ⟨T, ⟨fun i => ?_, fun q hq => ?_⟩, fun t ht => ?_⟩
  · have := h3 i
    rw [hR, ← he] at this
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 this
    rw [← hf.inj e]; exact hy
  · rw [hcardF, hgw]
    refine Eq.trans ?_ (h2 (f q) (he ▸ Finset.mem_image_of_mem _ hq))
    unfold robotsAt cntAt
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR]
    exact ⟨fun h => by rw [h], fun h => hf.inj h⟩
  · funext i
    have := congrFun (h1 t ht) i
    rw [hR, hR] at this
    exact hf.inj this

/-! ## An admitted instance for every group size -/

/-- Two fixed points on no common vertical or horizontal line. -/
def slant : Multiset P := (!₂[0, 0] : P) ::ₘ {(!₂[1, 1] : P)}

/-- The two fixed points of `slant` are distinct. -/
theorem slant_nodup : slant.Nodup := by
  refine Multiset.nodup_cons.2 ⟨fun h => ?_, Multiset.nodup_singleton _⟩
  have := congrArg (fun x : P => x 0) (Multiset.mem_singleton.1 h)
  simp at this

/-- `2 g` robots on a horizontal line and the fixed points `slant`. -/
def slantWorld (g : ℕ) (hg : 0 < g) : model_k_epf.World :=
  ⟨⟨2 * g, ⟨fun i => !₂[(i.val : ℝ), 0], slant⟩⟩, by
    refine ⟨?_, trivial, ?_, slant_nodup, ?_, ?_, ?_⟩
    · show MobilityMatters.Problems.GatherAny (2 * g)
      simp only [MobilityMatters.Problems.GatherAny]; omega
    · intro i j h
      have := congrArg (fun x : P => x 0) h
      simp at this
      exact Fin.ext this
    · simp [slant]
    · simp [slant]
    · show 0 < 2 * g
      omega⟩

/-- `slant` is symmetric about no vertical line, so the instance is outside the excluded class. -/
theorem slant_not (g : ℕ) (hg : 0 < g) : ¬ IsI5Odd (slantWorld g hg).1 := by
  rintro ⟨c, -, hF, -, -, -⟩
  have hF' : slant.map (northMirror c) = slant := hF
  have key : ∀ q ∈ slant, northMirror c q ∈ slant := fun q hq =>
    hF' ▸ Multiset.mem_map_of_mem _ hq
  have hx : ∀ x : P, northMirror c x 0 = 2 * c - x 0 ∧ northMirror c x 1 = x 1 := by
    intro x; constructor <;> simp [northMirror]
  have mem : ∀ q : P, q ∈ slant → q 0 = q 1 := by
    intro q hq
    rcases Multiset.mem_cons.1 hq with rfl | h
    · simp
    · rw [Multiset.mem_singleton.1 h]; simp
  have a := mem _ (key _ (Multiset.mem_cons_self _ _))
  have b := mem _ (key !₂[1, 1] (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))
  rw [(hx _).1, (hx _).2] at a b
  simp at a b
  linarith

/-- **For every group size the class of the rows has an admitted instance**, for every program. -/
theorem class_inhabited (g : ℕ) (hg : 0 < g) (u : model_k_epf.Algo) :
    ∃ w : model_k_epf.World, model_k_epf.admits u w ∧ ¬ IsI5Odd w.1 ∧
      w.1.1 / Multiset.card w.1.2.pattern = g := by
  refine ⟨slantWorld g hg, ?_, slant_not g hg, ?_⟩
  · exact congrArg Sigma.fst (uniformRun_of_ok
      (parts_k_epf.landmarkAdmitsIdle axes_k_epf goal_k_epf none rfl) u (slantWorld g hg).2.1)
  · show 2 * g / Multiset.card slant = g
    simp [slant]

/-! ## The two rows -/

/-- **The result row** `obligation_Bhagat2021kCircle_k_epf_0`. -/
theorem obligation_Bhagat2021kCircle_k_epf_0_at_model_proved :
    Claims.partitioning_plane.obligation_Bhagat2021kCircle_k_epf_0_at_model := by
  rintro ⟨g, hg⟩
  exact ⟨solver g, trivial, fun _ => le_rfl, trivial, trivial, class_inhabited g hg _,
    fun w _ hw => solver_solves hg w hw.1 hw.2⟩

/-- **The optimality row** `obligation_optimal_colours_k_epf`: no colours. -/
theorem obligation_optimal_colours_k_epf_at_model_proved :
    Claims.partitioning_plane.obligation_optimal_colours_k_epf_at_model := by
  rintro ⟨g, hg⟩
  exact ⟨solver g, trivial, fun _ => le_rfl, trivial, trivial, class_inhabited g hg _,
    fun w _ hw => solver_solves hg w hw.1 hw.2⟩

end

end MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver
