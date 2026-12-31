module

public import MobilityMatters.Theorems.TorusTwoRobotsFail

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Three one-colour robots cannot explore a torus perpetually (`φ = 2`, FSYNC, chirality)

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting file of row proofs.
`three_one_colour_fail` is used by `Survey/ExplorationLuminous/GeneratedTorusOneColour.lean` for
`obligation_lb_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1` and
`obligation_optimal_colours_torus_fsync_perpetual_chirality_phi2`, and, carried to `φ = 1` by
`TorusPhi1Reduction`, by `GeneratedTorusPhi1.lean` for the colour lower bounds
`obligation_lb_Darwich2023Torus_torus_fsync_perpetual_1`, `_chirality_1`.  Reachable (root import).

[Darwich2023Torus], Theorem 2, in the torus model of `Assemble/LuminousTorus.lean` with the four
rotations as frames: **no algorithm of three robots with one colour explores every admitted torus
perpetually** (`three_one_colour_fail`): it fails on the `N × N` torus, `N = 2 · 1089³ + 1`
(`bigN`), whatever its rule and its designated start.

**The adversary** (`strat`) gives the canonical frame to a robot that sees another robot; a robot
that sees nobody (`Iso`) has the empty view, which every rotation realises, and the adversary
turns its move into a step to the east in the even rounds and to the west in the odd rounds
(`isoMove`), so it never leaves two adjacent nodes.  The adversary commutes with translations
(`strat_tr`) and depends on the round only through its parity (`strat_par`).

Three cases, at the first round at which one applies:

* **every robot sees nobody** (`AllIso`): with one colour the three views are equal, so the robots
  make the same step and the configuration translates (`step_allIso`, `phaseI`); the steps
  alternate east and west, so every robot stays on two nodes;
* **a good pair** (`Good`): two robots see each other and the third is at Manhattan distance more
  than six from both.  The two robots have the same view and canonical frames that differ by the
  half-turn (`pair_check`, by `decide` on the twelve offsets), so they make opposite steps: their
  midpoint is fixed (`stepII`).  The third robot oscillates.  Either the pair stays in sight for
  ever, and the robots stay within distance four of their nodes, or the pair separates and then
  every robot sees nobody (`phaseII`);
* **otherwise the configuration is tight** (`tight_of`: the robots are within distance sixteen of
  each other).  If it stays tight for ever, the relative state and the parity of the round take
  at most `2 · 1089²` values, the run is periodic up to a translation, and fewer than `N²` nodes
  are visited after the first period (`tight_fail`).

In the first two cases the robots visit at most `3 · 81` nodes from some round on
(`bounded_fail`).
-/

namespace MobilityMatters.Theorems.TorusThreeOneColourFail

open MobilityMatters.Assemble.LuminousTorus MobilityMatters.Theorems.TorusTwoRobotsFail

/-! ## Translations of configurations -/

section translate

variable {N k r : ℕ}

/-- The configuration `c` translated by `v`. -/
def tr (c : TConfig N N k r) (v : Pos N N) : TConfig N N k r :=
  fun i => ⟨(c i).pos + v, (c i).col⟩

@[simp] lemma tr_pos (c : TConfig N N k r) (v : Pos N N) (i : Fin r) :
    (tr c v i).pos = (c i).pos + v := rfl

@[simp] lemma tr_col (c : TConfig N N k r) (v : Pos N N) (i : Fin r) :
    (tr c v i).col = (c i).col := rfl

lemma tr_tr (c : TConfig N N k r) (v w : Pos N N) : tr (tr c v) w = tr c (v + w) := by
  funext i; simp only [tr, add_assoc]

lemma tr_zero (c : TConfig N N k r) : tr c 0 = c := by
  funext i; simp only [tr, add_zero]

lemma countT_tr (c : TConfig N N k r) (v q : Pos N N) (j : Fin k) :
    countT (tr c v) (q + v) j = countT c q j := by
  unfold countT; simp only [tr_pos, tr_col, add_left_inj]

lemma contentT_tr (c : TConfig N N k r) (v q : Pos N N) :
    contentT (tr c v) (q + v) = contentT c q := by
  unfold contentT; congr 1; funext j; exact countT_tr c v q j

lemma occT_tr (c : TConfig N N k r) (v q : Pos N N) : occT (tr c v) (q + v) ↔ occT c q := by
  unfold occT; simp only [tr_pos, add_left_inj]

lemma shift_add (p v : Pos N N) (o : ℤ × ℤ) : shift (p + v) o = shift p o + v := by
  rw [shift_eq, shift_eq]; abel

lemma wcell_tr (c : TConfig N N k r) (v p : Pos N N) :
    wcell (tr c v) (p + v) = wcell c p := by
  funext o
  unfold wcell
  rw [shift_add, shift_add]
  simp only [occT_tr, contentT_tr]

lemma viewT_tr (F : List (Fin 8)) (c : TConfig N N k r) (v : Pos N N) (i : Fin r) :
    viewT F (tr c v) i = viewT F c i := by
  unfold viewT
  rw [tr_pos, tr_col, contentT_tr, wcell_tr]

lemma stepT_tr (F : List (Fin 8)) (alg : TorusAlgo) (σ : Fin alg.robots → Fin 8)
    (c : TConfig N N alg.colours alg.robots) (v : Pos N N) :
    stepT F alg σ (tr c v) = tr (stepT F alg σ c) v := by
  funext i
  show (⟨shift (tr c v i).pos (act (σ i) (alg.rule (viewT F (tr c v) i)).2.vec),
      (alg.rule (viewT F (tr c v) i)).1⟩ : TBot N N alg.colours) =
    ⟨shift (c i).pos (act (σ i) (alg.rule (viewT F c i)).2.vec) + v, (alg.rule (viewT F c i)).1⟩
  rw [viewT_tr, tr_pos, shift_add]

/-- Robot `i` **sees nobody**: no other robot within Manhattan distance two (nor on its node). -/
def Iso (c : TConfig N N k r) (i : Fin r) : Prop :=
  ∀ j, j ≠ i → ∀ u : ℤ × ℤ, Ball u → (c j).pos ≠ (c i).pos + proj N u

/-- Every robot sees nobody. -/
def AllIso (c : TConfig N N k r) : Prop := ∀ i, Iso c i

lemma iso_tr (c : TConfig N N k r) (v : Pos N N) (i : Fin r) : Iso (tr c v) i ↔ Iso c i := by
  have e : ∀ j u, ((c j).pos + v = (c i).pos + v + proj N u) ↔
      ((c j).pos = (c i).pos + proj N u) := by
    intro j u; rw [add_right_comm, add_left_inj]
  unfold Iso; simp only [tr_pos, ne_eq, e]

lemma allIso_tr (c : TConfig N N k r) (v : Pos N N) : AllIso (tr c v) ↔ AllIso c := by
  unfold AllIso; simp only [iso_tr]

/-- **A robot that sees nobody sees an empty neighbourhood.** -/
lemma wcell_isoT (hN : 9 ≤ N) (c : TConfig N N k r) (i : Fin r) (h : Iso c i) (g : Fin 8)
    (j : Fin 12) : wcell c (c i).pos (act g (slot j)) = emptyCell k := by
  obtain ⟨-, hb, hne, hfar⟩ := act_slot_facts g j
  have hnot : ∀ u, Ball u → u ≠ (0, 0) → ∀ m, (c m).pos ≠ (c i).pos + proj N u := by
    intro u hu hu0 m
    by_cases hm : m = i
    · subst hm; exact self_ne hN _ u hu hu0
    · exact h m hm u hu
  unfold wcell
  rw [if_neg]
  · unfold contentT emptyCell
    congr 2
    funext q
    unfold countT
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro m - ⟨hm, -⟩
    rw [shift_eq] at hm
    exact hnot _ hb hne m hm
  · rintro ⟨hf, m, hm⟩
    obtain ⟨hb', hne', -⟩ := hfar hf
    rw [shift_eq] at hm
    exact hnot _ hb' hne' m hm

end translate

/-! ## One colour: the view of a robot that sees nobody -/

section onecolour

variable {N r : ℕ}

lemma contentT_self_iso (c : TConfig N N 1 r) (i : Fin r) (h : Iso c i) :
    contentT c (c i).pos = List.ofFn (fun _ : Fin 1 => 1) := by
  unfold contentT
  congr 1
  funext j
  unfold countT
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, -⟩
    by_contra hmi
    exact h m hmi (0, 0) (by decide) (by rw [hm]; simp [proj])
  · rintro rfl; exact ⟨rfl, Subsingleton.elim _ _⟩

/-- The view of a robot that sees nobody (one colour). -/
def isoView : TView 1 :=
  ⟨0, List.ofFn (fun _ : Fin 1 => 1), canonF rotFrames (fun _ => emptyCell 1)⟩

lemma viewT_iso (hN : 9 ≤ N) (c : TConfig N N 1 r) (i : Fin r) (h : Iso c i) :
    viewT rotFrames c i = isoView := by
  unfold viewT isoView
  rw [contentT_self_iso c i h,
    canonF_congr rotFrames (N2 := fun _ => emptyCell 1) (fun g j => wcell_isoT hN c i h g j)]
  simp only [TView.mk.injEq, and_true]
  exact Subsingleton.elim _ _

end onecolour


/-! ## The adversary -/

/-- The algorithm of three one-colour robots with the rule `rule` and the start `start`. -/
def alg3 (rule : TView 1 → Fin 1 × TMove) (start : ∀ C R : ℕ, TConfig C R 1 3) : TorusAlgo :=
  ⟨3, 1, by norm_num, by norm_num, rule, start⟩

section adversary

variable {N : ℕ} (rule : TView 1 → Fin 1 × TMove) (start : ∀ C R : ℕ, TConfig C R 1 3)

open Classical in
/-- **The adversary**: the canonical frame for a robot that sees another robot; for a robot
that sees nobody, the frame that turns its move into a step to the east in the even rounds and
to the west in the odd rounds. -/
noncomputable def strat (t : ℕ) (c : TConfig N N 1 3) : Fin 3 → Fin 8 := fun i =>
  if Iso c i then isoFrame (rule (viewT rotFrames c i)).2 (decide (t % 2 = 0))
  else canonFrame rotFrames (wcell c (c i).pos)

lemma strat_tr (t : ℕ) (c : TConfig N N 1 3) (v : Pos N N) :
    strat rule t (tr c v) = strat rule t c := by
  funext i
  unfold strat
  simp only [viewT_tr, tr_pos, wcell_tr]
  have e := iso_tr c v i
  by_cases h : Iso c i
  · rw [if_pos (e.2 h), if_pos h]
  · rw [if_neg (mt e.1 h), if_neg h]

lemma stepT_tr3 (σ : Fin 3 → Fin 8) (c : TConfig N N 1 3) (v : Pos N N) :
    stepT rotFrames (alg3 rule start) σ (tr (k := 1) (r := 3) c v) =
      tr (k := 1) (r := 3) (stepT rotFrames (alg3 rule start) σ c) v :=
  stepT_tr rotFrames (alg3 rule start) σ c v

lemma strat_par {t t' : ℕ} (h : t % 2 = t' % 2) (c : TConfig N N 1 3) :
    strat rule t c = strat rule t' c := by
  funext i; unfold strat; simp only [h]

lemma strat_adm (hN : 9 ≤ N) (t : ℕ) (c : TConfig N N 1 3) (i : Fin 3) :
    strat rule t c i ∈ rotFrames ∧
      viewIn (strat rule t c i) (wcell c (c i).pos) = canonF rotFrames (wcell c (c i).pos) := by
  unfold strat
  split_ifs with h
  · exact ⟨isoFrame_rot _ _, viewIn_const rotFrames (by decide) (wcell_isoT hN c i h) _⟩
  · exact canonFrame_spec rotFrames (by decide) _

/-- The run under the adversary. -/
noncomputable def srun (N : ℕ) : ℕ → TConfig N N 1 3
  | 0 => start N N
  | t + 1 => stepT rotFrames (alg3 rule start) (strat rule t (srun N t)) (srun N t)

lemma srun_succ (N t : ℕ) : srun rule start N (t + 1) =
    stepT rotFrames (alg3 rule start) (strat rule t (srun rule start N t))
      (srun rule start N t) := rfl

/-- The scheduler of the adversary. -/
noncomputable def sched (N : ℕ) : ℕ → Fin 3 → Fin 8 :=
  fun t => strat rule t (srun rule start N t)

lemma runT_sched (N : ℕ) :
    ∀ t, runT rotFrames (alg3 rule start) N N (sched rule start N) t = srun rule start N t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepT rotFrames (alg3 rule start) (sched rule start N t)
      (runT rotFrames (alg3 rule start) N N (sched rule start N) t) = _
    rw [ih]; rfl

lemma sched_adm (hN : 9 ≤ N) :
    AdmissibleT rotFrames (alg3 rule start) N N (sched rule start N) := by
  intro t i
  rw [runT_sched]
  exact strat_adm rule hN t _ i

/-! ### The move of a robot that sees nobody -/

/-- The step of a robot that sees nobody in round `t`. -/
def isoMove (t : ℕ) : ℤ × ℤ :=
  act (isoFrame (rule isoView).2 (decide (t % 2 = 0))) (rule isoView).2.vec

lemma isoFrame_cancel (m : TMove) (b : Bool) :
    act (isoFrame m b) m.vec + act (isoFrame m (!b)) m.vec = 0 := by
  cases m with
  | stay => revert b; decide
  | step d => revert d b; decide

lemma isoMove_par {t t' : ℕ} (h : t % 2 = t' % 2) : isoMove rule t = isoMove rule t' := by
  unfold isoMove; rw [h]

lemma isoMove_cancel (t : ℕ) : isoMove rule t + isoMove rule (t + 1) = 0 := by
  have e : decide ((t + 1) % 2 = 0) = !decide (t % 2 = 0) := by
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h' : (t + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (t + 1) % 2 = 0 := by omega
      simp [h, h']
  unfold isoMove; rw [e]; exact isoFrame_cancel _ _

lemma isoMove_small (t : ℕ) :
    (isoMove rule t).2 = 0 ∧ -1 ≤ (isoMove rule t).1 ∧ (isoMove rule t).1 ≤ 1 := by
  unfold isoMove
  rcases isoFrame_move (rule isoView).2 (decide (t % 2 = 0)) with h | h <;> rw [h]
  · simp
  · split_ifs <;> simp

/-- The displacement of a robot that sees nobody, `n` rounds after round `t0`. -/
def W (t0 n : ℕ) : ℤ × ℤ := if n % 2 = 0 then (0, 0) else isoMove rule t0

lemma W_zero (t0 : ℕ) : W rule t0 0 = (0, 0) := by simp [W]

lemma W_succ (t0 n : ℕ) : W rule t0 (n + 1) = W rule t0 n + isoMove rule (t0 + n) := by
  unfold W
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h' : (n + 1) % 2 = 1 := by omega
    rw [if_neg (by omega), if_pos h, isoMove_par rule (show t0 % 2 = (t0 + n) % 2 by omega)]
    simp
  · have h' : (n + 1) % 2 = 0 := by omega
    rw [if_pos h', if_neg (by omega),
      isoMove_par rule (show (t0 + n) % 2 = (t0 + 1) % 2 by omega), isoMove_cancel]
    rfl

lemma W_small (t0 n : ℕ) :
    (W rule t0 n).2 = 0 ∧ -1 ≤ (W rule t0 n).1 ∧ (W rule t0 n).1 ≤ 1 := by
  unfold W
  split_ifs
  · simp
  · exact isoMove_small rule t0

/-! ### Every robot sees nobody: the robots translate together -/

lemma step_allIso (hN : 9 ≤ N) (t : ℕ) (c : TConfig N N 1 3) (h : AllIso c) :
    stepT rotFrames (alg3 rule start) (strat rule t c) c = tr c (proj N (isoMove rule t)) := by
  funext i
  have hv := viewT_iso hN c i (h i)
  have hs : strat rule t c i = isoFrame (rule isoView).2 (decide (t % 2 = 0)) := by
    unfold strat; rw [if_pos (h i), hv]
  show (⟨shift (c i).pos (act (strat rule t c i) (rule (viewT rotFrames c i)).2.vec),
      (rule (viewT rotFrames c i)).1⟩ : TBot N N 1) = ⟨(c i).pos + proj N (isoMove rule t), (c i).col⟩
  rw [hs, hv, shift_eq]
  simp only [TBot.mk.injEq]
  exact ⟨rfl, Subsingleton.elim _ _⟩

lemma phaseI (hN : 9 ≤ N) (T : ℕ) (h : AllIso (srun rule start N T)) :
    ∀ n, srun rule start N (T + n) = tr (srun rule start N T) (proj N (W rule T n)) := by
  intro n
  induction n with
  | zero => rw [W_zero, show ((0, 0) : ℤ × ℤ) = 0 from rfl, proj_zero, tr_zero]; rfl
  | succ n ih =>
    rw [← add_assoc, srun_succ, ih, strat_tr]
    refine (stepT_tr3 rule start _ _ _).trans ?_
    rw [step_allIso rule start hN _ _ h, tr_tr, W_succ, proj_add,
      add_comm (proj N (isoMove rule (T + n)))]

end adversary

/-! ## A run that stays in a bounded region fails -/

/-- The box of radius four. -/
def box4 : Finset (ℤ × ℤ) := Finset.Icc (-4) 4 ×ˢ Finset.Icc (-4) 4

lemma box4_card : box4.card = 81 := by rfl

lemma mem_box4 {x : ℤ × ℤ} (h : Sm 4 x) : x ∈ box4 := by
  simp only [box4, Finset.mem_product, Finset.mem_Icc]; simp only [Sm] at h; omega

/-- **A run whose robots stay, from round `T` on, within distance four of the nodes of round `T`
does not explore** a torus with more than `243` nodes. -/
lemma bounded_fail {N : ℕ} (hN : 16 ≤ N) (run : ℕ → TConfig N N 1 3)
    (hexp : ∀ v : Pos N N, ∀ T, ∃ t, T ≤ t ∧ ∃ i, (run t i).pos = v) (T : ℕ)
    (hb : ∀ n m, ∃ m' z, Sm 4 z ∧ (run (T + n) m).pos = (run T m').pos + proj N z) : False := by
  have : NeZero N := ⟨by omega⟩
  let S : Finset (Pos N N) := ((Finset.univ : Finset (Fin 3)) ×ˢ box4).image
    (fun p => (run T p.1).pos + proj N p.2)
  have hS : S.card < N * N := by
    have h1 : S.card ≤ 3 * 81 := by
      refine le_trans Finset.card_image_le ?_
      simp [Finset.card_product, box4_card]
    have h2 : 16 * 16 ≤ N * N := Nat.mul_le_mul hN hN
    omega
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (fun v _ => h v : (Finset.univ : Finset (Pos N N)) ⊆ S)
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card] at h1
    omega
  obtain ⟨t, ht, m, hm⟩ := hexp v T
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨m', z, hz, hpos⟩ := hb n m
  apply hv
  rw [← hm, hpos, Finset.mem_image]
  exact ⟨(m', z), by simp [mem_box4 hz], rfl⟩


/-! ## Two robots that see each other, the third one far -/

/-- The neighbourhood of a robot at the origin that sees one other robot, at the offset `d`
(one colour). -/
def pairNb (d : ℤ × ℤ) : ℤ × ℤ → TCell := fun o =>
  if isFar o = true ∧ (half o = (0, 0) ∨ half o = d) then .hidden
  else .node (List.ofFn fun _ : Fin 1 => (if o = (0, 0) then 1 else 0) + (if o = d then 1 else 0))

/-- The nonzero offsets of the Manhattan ball of radius two. -/
def ballList : List (ℤ × ℤ) :=
  [(1, 0), (0, 1), (-1, 0), (0, -1), (2, 0), (0, 2), (-2, 0), (0, -2), (1, 1), (-1, 1), (-1, -1),
    (1, -1)]

/-- **The two robots of a pair have the same canonical view, and their canonical frames differ by
the half-turn** (checked by `decide` on the twelve offsets). -/
theorem pair_check : ∀ d ∈ ballList,
    canonF rotFrames (pairNb d) = canonF rotFrames (pairNb (-d)) ∧
    ∀ e : Fin 4, act (canonFrame rotFrames (pairNb (-d))) (slot ⟨e.val, by omega⟩) =
      -act (canonFrame rotFrames (pairNb d)) (slot ⟨e.val, by omega⟩) := by
  decide

lemma mem_ballList {d : ℤ × ℤ} (hd : Ball d) (hd0 : d ≠ (0, 0)) : d ∈ ballList := by
  obtain ⟨x, y⟩ := d
  simp only [Ball] at hd
  have hx1 : -2 ≤ x := by omega
  have hx2 : x ≤ 2 := by omega
  have hy1 : -2 ≤ y := by omega
  have hy2 : y ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> simp_all [ballList]

lemma act_zero : ∀ g : Fin 8, act g (0, 0) = (0, 0) := by decide

/-- The view of a robot of a pair at the offset `d`. -/
def pview (d : ℤ × ℤ) : TView 1 :=
  ⟨0, List.ofFn (fun _ : Fin 1 => 1), canonF rotFrames (pairNb d)⟩

lemma pview_neg {d : ℤ × ℤ} (hd : Ball d) (hd0 : d ≠ (0, 0)) : pview (-d) = pview d := by
  unfold pview; rw [(pair_check d (mem_ballList hd hd0)).1]

lemma move_neg {d : ℤ × ℤ} (hd : Ball d) (hd0 : d ≠ (0, 0)) (m : TMove) :
    act (canonFrame rotFrames (pairNb (-d))) m.vec = -act (canonFrame rotFrames (pairNb d)) m.vec := by
  cases m with
  | stay => simp only [TMove.vec, act_zero]; rfl
  | step e => exact (pair_check d (mem_ballList hd hd0)).2 e

/-- The third robot. -/
def third (a b : Fin 3) : Fin 3 := ⟨(3 - a.val - b.val) % 3, Nat.mod_lt _ (by norm_num)⟩

lemma third_spec : ∀ a b : Fin 3, a ≠ b → third a b ≠ a ∧ third a b ≠ b ∧ third b a = third a b ∧
    ∀ m, m = a ∨ m = b ∨ m = third a b := by decide

section pair

variable {N k : ℕ}

lemma ball_neg {u : ℤ × ℤ} (h : Ball u) : Ball (-u) := by
  simp only [Ball, Prod.fst_neg, Prod.snd_neg] at *; omega

/-- **Which robot is at a node near robot `a`**, when robot `b` is at the offset `d` and the third
robot is far. -/
lemma pair_at (hN : 9 ≤ N) (c : TConfig N N k 3) (a b : Fin 3) (hab : a ≠ b) (d : ℤ × ℤ)
    (hd : Ball d) (hB : (c b).pos = (c a).pos + proj N d)
    (hL : ∀ u, Ball u → (c (third a b)).pos ≠ (c a).pos + proj N u)
    (x : ℤ × ℤ) (hx : Ball x) (m : Fin 3) :
    (c m).pos = (c a).pos + proj N x ↔ (m = a ∧ x = (0, 0)) ∨ (m = b ∧ x = d) := by
  obtain ⟨hla, hlb, -, hcases⟩ := third_spec a b hab
  have inj : ∀ y z : ℤ × ℤ, Ball y → Ball z →
      ((c a).pos + proj N y = (c a).pos + proj N z ↔ y = z) := by
    intro y z hy hz
    constructor
    · intro h; exact proj_inj hN (add_left_cancel h) (by simp [Sm, Ball] at *; omega)
    · rintro rfl; rfl
  rcases hcases m with rfl | rfl | rfl
  · have e : (c m).pos = (c m).pos + proj N x ↔ x = (0, 0) := by
      have := inj (0, 0) x (by decide) hx
      rw [show proj N ((0, 0) : ℤ × ℤ) = 0 from proj_zero, add_zero] at this
      rw [this, eq_comm]
    rw [e]; simp [hab]
  · rw [hB, inj d x hd hx, eq_comm]; simp [Ne.symm hab]
  · constructor
    · intro h; exact absurd h (hL x hx)
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h hla
      · exact absurd h hlb

/-- **The neighbourhood of a robot of a pair**, the third robot far. -/
lemma wcell_pair (hN : 9 ≤ N) (c : TConfig N N 1 3) (a b : Fin 3) (hab : a ≠ b) (d : ℤ × ℤ)
    (hd : Ball d) (hB : (c b).pos = (c a).pos + proj N d)
    (hL : ∀ u, Ball u → (c (third a b)).pos ≠ (c a).pos + proj N u)
    (o : ℤ × ℤ) (ho : Ball o) (hfar : isFar o = true → Ball (half o)) :
    wcell c (c a).pos o = pairNb d o := by
  have hat := pair_at hN c a b hab d hd hB hL
  have hcond : (isFar o = true ∧ occT c (shift (c a).pos (half o))) ↔
      (isFar o = true ∧ (half o = (0, 0) ∨ half o = d)) := by
    constructor
    · rintro ⟨hf, m, hm⟩
      rw [shift_eq, hat _ (hfar hf)] at hm
      rcases hm with ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨hf, Or.inl h⟩
      · exact ⟨hf, Or.inr h⟩
    · rintro ⟨hf, h⟩
      refine ⟨hf, ?_⟩
      rcases h with h | h
      · exact ⟨a, by rw [shift_eq, hat _ (hfar hf)]; exact Or.inl ⟨rfl, h⟩⟩
      · exact ⟨b, by rw [shift_eq, hat _ (hfar hf)]; exact Or.inr ⟨rfl, h⟩⟩
  unfold wcell pairNb
  by_cases hc : isFar o = true ∧ (half o = (0, 0) ∨ half o = d)
  · rw [if_pos (hcond.2 hc), if_pos hc]
  · rw [if_neg (mt hcond.1 hc), if_neg hc]
    unfold contentT
    congr 2
    funext q
    unfold countT
    rw [shift_eq]
    have e : (Finset.univ.filter fun m => (c m).pos = (c a).pos + proj N o ∧ (c m).col = q) =
        (Finset.univ.filter fun m => m = a ∧ o = (0, 0)) ∪
          (Finset.univ.filter fun m => m = b ∧ o = d) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hat o ho,
        Subsingleton.elim (c m).col q, and_true]
    have cnt : ∀ (x : Fin 3) (P : Prop) [Decidable P],
        (Finset.univ.filter fun m => m = x ∧ P).card = if P then 1 else 0 := by
      intro x P _
      by_cases hP : P
      · simp only [hP, and_true, if_true]
        rw [Finset.filter_eq' Finset.univ x]; simp
      · simp [hP]
    rw [e, Finset.card_union_of_disjoint, cnt, cnt]
    · rw [Finset.disjoint_filter]
      rintro m - ⟨h1, -⟩ ⟨h2, -⟩
      exact hab (h1.symm.trans h2)

/-- **The view and the canonical frame of a robot of a pair.** -/
lemma view_pair (hN : 9 ≤ N) (c : TConfig N N 1 3) (a b : Fin 3) (hab : a ≠ b) (d : ℤ × ℤ)
    (hd : Ball d) (hd0 : d ≠ (0, 0)) (hB : (c b).pos = (c a).pos + proj N d)
    (hL : ∀ u, Ball u → (c (third a b)).pos ≠ (c a).pos + proj N u) :
    viewT rotFrames c a = pview d ∧
      canonFrame rotFrames (wcell c (c a).pos) = canonFrame rotFrames (pairNb d) := by
  have hs : ∀ g j, wcell c (c a).pos (act g (slot j)) = pairNb d (act g (slot j)) := by
    intro g j
    obtain ⟨-, hb, -, hfar⟩ := act_slot_facts g j
    exact wcell_pair hN c a b hab d hd hB hL _ hb (fun hf => (hfar hf).1)
  refine ⟨?_, canonFrame_congr rotFrames hs⟩
  have h0 := wcell_pair hN c a b hab d hd hB hL (0, 0) (by decide) (by decide)
  rw [wcell_zero] at h0
  have hp : pairNb d (0, 0) = .node (List.ofFn fun _ : Fin 1 => 1) := by
    unfold pairNb
    have hf : isFar (0, 0) = false := by decide
    rw [if_neg (by rw [hf]; simp)]
    simp [Ne.symm hd0]
  rw [hp] at h0
  injection h0 with h0
  unfold viewT pview
  rw [h0, canonF_congr rotFrames hs]
  simp only [TView.mk.injEq, and_true]
  exact Subsingleton.elim _ _

end pair


/-! ## The pair phase -/

/-- The Manhattan ball of radius `r` (linear constraints, for `omega`). -/
def BallN (r : ℤ) (o : ℤ × ℤ) : Prop :=
  o.1 + o.2 ≤ r ∧ o.1 - o.2 ≤ r ∧ -o.1 + o.2 ≤ r ∧ -o.1 - o.2 ≤ r

instance (r : ℤ) (o : ℤ × ℤ) : Decidable (BallN r o) := by unfold BallN; infer_instance

/-- A move, in any frame, is a step of Manhattan length at most one. -/
lemma act_move_ball (g : Fin 8) (m : TMove) : BallN 1 (act g m.vec) := by
  cases m with
  | stay => revert g; decide
  | step d => revert g d; decide

section phase2

variable {N : ℕ}

/-- The node `L` is at Manhattan distance more than six from the nodes `A` and `B`. -/
def Far (A B L : Pos N N) : Prop := ∀ u, BallN 6 u → L ≠ A + proj N u ∧ L ≠ B + proj N u

/-- **A good pair**: robots `a` and `b` see each other, the third robot is far from both. -/
def Good (c : TConfig N N 1 3) (a b : Fin 3) : Prop :=
  ∃ d, Ball d ∧ (c b).pos = (c a).pos + proj N d ∧ Far (c a).pos (c b).pos (c (third a b)).pos

lemma neg_ne_zero' {d : ℤ × ℤ} (h : d ≠ (0, 0)) : -d ≠ (0, 0) := by
  intro h'
  apply h
  simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at h' ⊢
  omega

lemma sep_symm {p q : Pos N N} (h : ∀ u, Ball u → q ≠ p + proj N u) :
    ∀ u, Ball u → p ≠ q + proj N u := by
  intro u hu e
  apply h (-u) (ball_neg hu)
  rw [e, proj_neg]; abel

/-- **The third robot stays far**: the pair drifts by `α` (half the change of its offset), the
third robot by `w`. -/
lemma far_sep {A0 L0 A B L : Pos N N} {d0 α d w : ℤ × ℤ} (hd0 : Ball d0)
    (hfar : Far A0 (A0 + proj N d0) L0) (hd : BallN 4 d) (hα1 : α.1 * 2 = d0.1 - d.1)
    (hα2 : α.2 * 2 = d0.2 - d.2) (hw : w.2 = 0 ∧ -1 ≤ w.1 ∧ w.1 ≤ 1)
    (hA : A = A0 + proj N α) (hB : B = A0 + proj N (α + d)) (hL : L = L0 + proj N w) :
    ∀ u, Ball u → L ≠ A + proj N u ∧ L ≠ B + proj N u := by
  intro u hu
  constructor
  · intro h
    refine (hfar (α + u - w) ?_).1 ?_
    · simp only [BallN, Ball, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
      omega
    · rw [hL, hA] at h
      rw [eq_sub_of_add_eq h]; simp only [proj_add, proj_sub, proj_neg]; abel
  · intro h
    refine (hfar (-α + u - w) ?_).2 ?_
    · simp only [BallN, Ball, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_neg, Prod.snd_neg] at *
      omega
    · have hv : α + d = d0 + -α := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega
      rw [hL, hB, hv] at h
      rw [eq_sub_of_add_eq h]; simp only [proj_add, proj_sub, proj_neg]; abel

lemma allIso_of_sep {k : ℕ} (c : TConfig N N k 3) (a b : Fin 3) (hab : a ≠ b)
    (h1 : ∀ u, Ball u → (c b).pos ≠ (c a).pos + proj N u)
    (h2 : ∀ u, Ball u → (c (third a b)).pos ≠ (c a).pos + proj N u)
    (h3 : ∀ u, Ball u → (c (third a b)).pos ≠ (c b).pos + proj N u) : AllIso c := by
  obtain ⟨-, -, -, hcases⟩ := third_spec a b hab
  intro i j hji u hu
  rcases hcases i with hi | hi | hi <;> rcases hcases j with hj | hj | hj <;>
    rw [hi, hj] at hji ⊢ <;>
    first
    | exact absurd rfl hji
    | exact h1 u hu
    | exact sep_symm h1 u hu
    | exact h2 u hu
    | exact sep_symm h2 u hu
    | exact h3 u hu
    | exact sep_symm h3 u hu

variable (rule : TView 1 → Fin 1 × TMove) (start : ∀ C R : ℕ, TConfig C R 1 3)

/-- **One round of a good pair**: the two robots step by `μ` and `-μ`, the third robot by the
step of a robot that sees nobody. -/
lemma stepII (hN : 9 ≤ N) (t : ℕ) (c : TConfig N N 1 3)
    (hcolc : ∀ i j, (c i).pos = (c j).pos → i = j)
    (a b : Fin 3) (hab : a ≠ b) (A0 L0 : Pos N N) (d0 : ℤ × ℤ) (hd0 : Ball d0)
    (hfar : Far A0 (A0 + proj N d0) L0) (α d w : ℤ × ℤ) (hd : Ball d)
    (hα1 : α.1 * 2 = d0.1 - d.1) (hα2 : α.2 * 2 = d0.2 - d.2)
    (hw : w.2 = 0 ∧ -1 ≤ w.1 ∧ w.1 ≤ 1)
    (ha : (c a).pos = A0 + proj N α) (hb : (c b).pos = A0 + proj N (α + d))
    (hl : (c (third a b)).pos = L0 + proj N w) :
    ∃ μ : ℤ × ℤ, BallN 1 μ ∧
      (stepT rotFrames (alg3 rule start) (strat rule t c) c a).pos = A0 + proj N (α + μ) ∧
      (stepT rotFrames (alg3 rule start) (strat rule t c) c b).pos =
        A0 + proj N (α + μ + (d - μ - μ)) ∧
      (stepT rotFrames (alg3 rule start) (strat rule t c) c (third a b)).pos =
        L0 + proj N (w + isoMove rule t) := by
  obtain ⟨hla, hlb, hba, hcases⟩ := third_spec a b hab
  have hBd : (c b).pos = (c a).pos + proj N d := by rw [hb, ha, proj_add, add_assoc]
  have hd0' : d ≠ (0, 0) := by
    rintro rfl
    apply hab
    apply hcolc
    rw [hBd]; simp [proj]
  have hsep := far_sep hd0 hfar (show BallN 4 d by simp only [BallN, Ball] at *; omega)
    hα1 hα2 hw ha hb hl
  have hLa : ∀ u, Ball u → (c (third a b)).pos ≠ (c a).pos + proj N u :=
    fun u hu => (hsep u hu).1
  have hLb : ∀ u, Ball u → (c (third a b)).pos ≠ (c b).pos + proj N u :=
    fun u hu => (hsep u hu).2
  have hAB' : (c a).pos = (c b).pos + proj N (-d) := by rw [hBd, proj_neg]; abel
  have hLb' : ∀ u, Ball u → (c (third b a)).pos ≠ (c b).pos + proj N u := by rw [hba]; exact hLb
  obtain ⟨va, fa⟩ := view_pair hN c a b hab d hd hd0' hBd hLa
  obtain ⟨vb, fb⟩ := view_pair hN c b a (Ne.symm hab) (-d) (ball_neg hd) (neg_ne_zero' hd0')
    hAB' hLb'
  have nIa : ¬ Iso c a := fun h => h b (Ne.symm hab) d hd hBd
  have nIb : ¬ Iso c b := fun h => h a hab (-d) (ball_neg hd) hAB'
  have Il : Iso c (third a b) := by
    intro j hj u hu
    rcases hcases j with h | h | h <;> rw [h] at hj ⊢
    · exact sep_symm hLa u hu
    · exact sep_symm hLb u hu
    · exact absurd rfl hj
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = act (canonFrame rotFrames (pairNb d)) (rule (pview d)).2.vec :=
    ⟨_, rfl⟩
  refine ⟨μ, hμ ▸ act_move_ball _ _, ?_, ?_, ?_⟩
  · show shift (c a).pos (act (strat rule t c a) (rule (viewT rotFrames c a)).2.vec) = _
    have hs : strat rule t c a = canonFrame rotFrames (pairNb d) := by
      unfold strat; rw [if_neg nIa, fa]
    rw [hs, va, ← hμ, shift_eq, ha, proj_add, add_assoc]
  · show shift (c b).pos (act (strat rule t c b) (rule (viewT rotFrames c b)).2.vec) = _
    have hs : strat rule t c b = canonFrame rotFrames (pairNb (-d)) := by
      unfold strat; rw [if_neg nIb, fb]
    rw [hs, vb, pview_neg hd hd0', move_neg hd hd0', ← hμ, shift_eq, hb, add_assoc, ← proj_add]
    congr 2; abel
  · show shift (c (third a b)).pos (act (strat rule t c (third a b))
      (rule (viewT rotFrames c (third a b))).2.vec) = _
    have hv := viewT_iso hN c (third a b) Il
    have hs : strat rule t c (third a b) = isoFrame (rule isoView).2 (decide (t % 2 = 0)) := by
      unfold strat; rw [if_pos Il, hv]
    rw [hs, hv, shift_eq, hl, add_assoc, ← proj_add]; rfl

/-- **The pair phase**: from a good pair, either every robot sees nobody at some round, or the
robots stay for ever within distance four of their nodes of the first round. -/
theorem phaseII (hN : 9 ≤ N)
    (hcol : ∀ t i j, (srun rule start N t i).pos = (srun rule start N t j).pos → i = j)
    (t0 : ℕ) (a b : Fin 3) (hab : a ≠ b) (hg : Good (srun rule start N t0) a b) :
    (∃ T, AllIso (srun rule start N T)) ∨
      ∀ n m, ∃ m' z, Sm 4 z ∧
        (srun rule start N (t0 + n) m).pos = (srun rule start N t0 m').pos + proj N z := by
  obtain ⟨d0, hd0, hB0, hfar⟩ := hg
  obtain ⟨hla, hlb, -, hcases⟩ := third_spec a b hab
  rw [hB0] at hfar
  have key : ∀ n, (∃ α d : ℤ × ℤ, Ball d ∧ α.1 * 2 = d0.1 - d.1 ∧ α.2 * 2 = d0.2 - d.2 ∧
      (srun rule start N (t0 + n) a).pos = (srun rule start N t0 a).pos + proj N α ∧
      (srun rule start N (t0 + n) b).pos = (srun rule start N t0 a).pos + proj N (α + d) ∧
      (srun rule start N (t0 + n) (third a b)).pos =
        (srun rule start N t0 (third a b)).pos + proj N (W rule t0 n)) ∨
      ∃ T, AllIso (srun rule start N T) := by
    intro n
    induction n with
    | zero =>
      left
      refine ⟨(0, 0), d0, hd0, by simp, by simp, ?_, ?_, ?_⟩
      · simp [proj]
      · rw [Nat.add_zero, hB0]; simp [proj]
      · rw [W_zero]; simp [proj]
    | succ n ih =>
      rcases ih with ⟨α, d, hd, h1, h2, ha, hb, hl⟩ | h
      · obtain ⟨μ, hμ, ha', hb', hl'⟩ := stepII rule start hN (t0 + n) (srun rule start N (t0 + n))
          (hcol _) a b hab _ _ d0 hd0 hfar α d (W rule t0 n) hd h1 h2 (W_small rule t0 n) ha hb hl
        have ha2 : (srun rule start N (t0 + (n + 1)) a).pos = _ := ha'
        have hb2 : (srun rule start N (t0 + (n + 1)) b).pos = _ := hb'
        have hl2 : (srun rule start N (t0 + (n + 1)) (third a b)).pos =
            (srun rule start N t0 (third a b)).pos + proj N (W rule t0 (n + 1)) := by
          rw [W_succ]; exact hl'
        by_cases hd' : Ball (d - μ - μ)
        · left
          refine ⟨α + μ, d - μ - μ, hd', ?_, ?_, ha2, hb2, hl2⟩
          · simp only [Prod.fst_add, Prod.fst_sub]; omega
          · simp only [Prod.snd_add, Prod.snd_sub]; omega
        · right
          refine ⟨t0 + (n + 1), ?_⟩
          have hd4 : BallN 4 (d - μ - μ) := by
            simp only [BallN, Ball, Sm, Prod.fst_sub, Prod.snd_sub] at *; omega
          have hsep := far_sep hd0 hfar hd4
            (show (α + μ).1 * 2 = d0.1 - (d - μ - μ).1 by
              simp only [Prod.fst_add, Prod.fst_sub]; omega)
            (show (α + μ).2 * 2 = d0.2 - (d - μ - μ).2 by
              simp only [Prod.snd_add, Prod.snd_sub]; omega)
            (W_small rule t0 (n + 1)) ha2 hb2 hl2
          refine allIso_of_sep _ a b hab ?_ (fun u hu => (hsep u hu).1) (fun u hu => (hsep u hu).2)
          intro u hu he
          apply hd'
          rw [hb2, ha2, proj_add, add_assoc] at he
          have := proj_inj (x := d - μ - μ) (y := u) (by omega)
            (add_left_cancel (add_left_cancel he))
            (by simp only [BallN, Ball, Sm, Prod.fst_sub, Prod.snd_sub] at *; omega)
          rw [this]; exact hu
      · right; exact h
  by_cases hT : ∃ T, AllIso (srun rule start N T)
  · left; exact hT
  · right
    intro n m
    rcases key n with ⟨α, d, hd, h1, h2, ha, hb, hl⟩ | h
    · rcases hcases m with h | h | h <;> rw [h]
      · exact ⟨a, α, by simp only [Sm, Ball] at *; omega, ha⟩
      · exact ⟨a, α + d, by
          simp only [Sm, Ball, Prod.fst_add, Prod.snd_add] at *; omega, hb⟩
      · obtain ⟨w1, w2, w3⟩ := W_small rule t0 n
        exact ⟨third a b, W rule t0 n, by simp only [Sm]; omega, hl⟩
    · exact absurd h hT

end phase2


/-! ## The robots stay together: the run is periodic up to a translation -/

section tight

variable {N : ℕ}

/-- **Tight**: robots 1 and 2 are within distance sixteen (sup norm) of robot 0. -/
def Tight (c : TConfig N N 1 3) : Prop :=
  ∃ x y : ℤ × ℤ, Sm 16 x ∧ Sm 16 y ∧ (c 1).pos = (c 0).pos + proj N x ∧
    (c 2).pos = (c 0).pos + proj N y

/-- **A configuration with a robot that sees another robot, and no good pair, is tight.** -/
lemma tight_of (c : TConfig N N 1 3) (h1 : ¬ AllIso c) (h2 : ∀ a b, a ≠ b → ¬ Good c a b) :
    Tight c := by
  unfold AllIso Iso at h1
  push Not at h1
  obtain ⟨i, j, hji, u, hu, hju⟩ := h1
  have hg := h2 i j (Ne.symm hji)
  unfold Good Far at hg
  push Not at hg
  obtain ⟨u', hu', hl⟩ := hg u hu hju
  obtain ⟨-, -, -, hcases⟩ := third_spec i j (Ne.symm hji)
  have hz : ∀ m, ∃ z, Sm 8 z ∧ (c m).pos = (c i).pos + proj N z := by
    intro m
    rcases hcases m with h | h | h <;> rw [h]
    · exact ⟨(0, 0), by decide, by simp [proj]⟩
    · exact ⟨u, by simp only [Sm, Ball] at *; omega, hju⟩
    · by_cases hli : (c (third i j)).pos = (c i).pos + proj N u'
      · exact ⟨u', by simp only [Sm, BallN] at *; omega, hli⟩
      · refine ⟨u + u', by simp only [Sm, Ball, BallN, Prod.fst_add, Prod.snd_add] at *; omega, ?_⟩
        rw [hl hli, hju, proj_add, add_assoc]
  obtain ⟨z0, hz0, e0⟩ := hz 0
  obtain ⟨z1, hz1, e1⟩ := hz 1
  obtain ⟨z2, hz2, e2⟩ := hz 2
  refine ⟨z1 - z0, z2 - z0, by simp only [Sm, Prod.fst_sub, Prod.snd_sub] at *; omega,
    by simp only [Sm, Prod.fst_sub, Prod.snd_sub] at *; omega, ?_, ?_⟩
  · rw [e1, e0, proj_sub]; abel
  · rw [e2, e0, proj_sub]; abel

/-- The box of radius sixteen. -/
def box16 : Finset (ℤ × ℤ) := Finset.Icc (-16) 16 ×ˢ Finset.Icc (-16) 16

lemma box16_card : box16.card = 1089 := by
  simp [box16, Finset.card_product]

lemma mem_box16 {x : ℤ × ℤ} (h : Sm 16 x) : x ∈ box16 := by
  simp only [box16, Finset.mem_product, Finset.mem_Icc]; simp only [Sm] at h; omega

lemma tbot_ext {x y : TBot N N 1} (h : x.pos = y.pos) : x = y := by
  cases x; cases y
  simp only at h
  subst h
  congr
  exact Subsingleton.elim _ _

variable (rule : TView 1 → Fin 1 × TMove) (start : ∀ C R : ℕ, TConfig C R 1 3)

/-- **A run that is tight for ever does not explore** a torus of side more than `2 · 1089³`:
the tight relative states and the parities of the rounds are at most `2 · 1089²`, so the run is
periodic up to a translation, and it visits fewer than `N²` nodes after the first period. -/
theorem tight_fail (hN : 2 * 1089 ^ 3 < N)
    (hexp : ∀ v : Pos N N, ∀ T, ∃ t, T ≤ t ∧ ∃ i, (srun rule start N t i).pos = v)
    (htight : ∀ t, Tight (srun rule start N t)) : False := by
  choose x y hx hy hx1 hy2 using htight
  let rel : ℕ → ((ℤ × ℤ) × (ℤ × ℤ)) × ℕ := fun t => ((x t, y t), t % 2)
  set M := 1089 * 1089 * 2 with hM
  let T : Finset (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ) := (box16 ×ˢ box16) ×ˢ Finset.range 2
  have hT : T.card = M := by
    simp only [T, Finset.card_product, box16_card, Finset.card_range]
    exact hM.symm
  obtain ⟨p, hp, q, hq, hpq, hrel⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (M + 1)) (t := T) (by simp [hT]) (f := rel)
    (fun t _ => by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, T, rel, Finset.mem_range]
      exact ⟨⟨mem_box16 (hx t), mem_box16 (hy t)⟩, Nat.mod_lt _ (by norm_num)⟩)
  obtain ⟨i, j, hij, hjM, hrij⟩ : ∃ i j, i < j ∧ j ≤ M ∧ rel i = rel j := by
    simp only [Finset.mem_range] at hp hq
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · exact ⟨p, q, h, by omega, hrel⟩
    · exact ⟨q, p, h, by omega, hrel.symm⟩
  simp only [rel, Prod.mk.injEq] at hrij
  obtain ⟨⟨hxij, hyij⟩, hpar⟩ := hrij
  set V := (srun rule start N j 0).pos - (srun rule start N i 0).pos with hV
  have hbase : srun rule start N j = tr (srun rule start N i) V := by
    funext m
    apply tbot_ext
    rw [tr_pos]
    fin_cases m
    · show (srun rule start N j 0).pos = (srun rule start N i 0).pos + V
      rw [hV]; abel
    · show (srun rule start N j 1).pos = (srun rule start N i 1).pos + V
      rw [hx1 j, hx1 i, hxij, hV]; abel
    · show (srun rule start N j 2).pos = (srun rule start N i 2).pos + V
      rw [hy2 j, hy2 i, hyij, hV]; abel
  have hper : ∀ s, srun rule start N (j + s) = tr (srun rule start N (i + s)) V := by
    intro s
    induction s with
    | zero => exact hbase
    | succ s ih =>
      rw [← add_assoc, ← add_assoc, srun_succ, srun_succ, ih, strat_tr,
        strat_par rule (show (j + s) % 2 = (i + s) % 2 by omega)]
      exact stepT_tr3 rule start _ _ _
  set P := j - i with hP
  have hmul : ∀ n s, srun rule start N (i + n * P + s) = tr (srun rule start N (i + s)) (n • V) := by
    intro n
    induction n with
    | zero => intro s; simp [tr_zero]
    | succ n ih =>
      intro s
      have h : i + (n + 1) * P + s = j + (n * P + s) := by rw [Nat.succ_mul]; omega
      rw [h, hper, ← add_assoc, ih, tr_tr, succ_nsmul]
  have : NeZero N := ⟨by omega⟩
  let Vis : Finset (Pos N N) := ((Finset.range P) ×ˢ ((Finset.range N) ×ˢ box16)).image
    (fun z => (srun rule start N (i + z.1) 0).pos + z.2.1 • V + proj N z.2.2)
  have hcard : Vis.card < N * N := by
    have h1 : Vis.card ≤ P * (N * 1089) := by
      refine le_trans Finset.card_image_le ?_
      simp [Finset.card_product, box16_card]
    have h2 : P * (N * 1089) ≤ M * (N * 1089) := Nat.mul_le_mul_right _ (by omega)
    have h3 : M * (N * 1089) < N * N := by
      have : M * 1089 < N := by rw [hM]; norm_num at hN ⊢; omega
      calc M * (N * 1089) = (M * 1089) * N := by ring
        _ < N * N := Nat.mul_lt_mul_of_pos_right this (by omega)
    omega
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Vis := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (fun v _ => h v : (Finset.univ : Finset (Pos N N)) ⊆ Vis)
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card] at h1
    omega
  obtain ⟨t, ht, m, hm⟩ := hexp v i
  apply hv
  have hP0 : 0 < P := by omega
  have ht' : t = i + (t - i) / P * P + (t - i) % P := by
    have := Nat.div_add_mod' (t - i) P; omega
  have hs : (t - i) % P < P := Nat.mod_lt _ hP0
  have hn : (t - i) / P % N < N := Nat.mod_lt _ (by omega)
  have hpos : ∀ m', (srun rule start N t m').pos =
      (srun rule start N (i + (t - i) % P) m').pos + ((t - i) / P % N) • V := by
    intro m'
    conv_lhs => rw [ht']
    rw [hmul, tr_pos, ← nsmul_mod]
  rw [← hm, Finset.mem_image]
  fin_cases m
  · refine ⟨((t - i) % P, (t - i) / P % N, 0), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hs, hn, mem_box16 (by decide)⟩
    · show (srun rule start N (i + (t - i) % P) 0).pos + ((t - i) / P % N) • V + proj N 0 =
        (srun rule start N t 0).pos
      rw [proj_zero, add_zero, hpos]
  · refine ⟨((t - i) % P, (t - i) / P % N, x (i + (t - i) % P)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hs, hn, mem_box16 (hx _)⟩
    · show (srun rule start N (i + (t - i) % P) 0).pos + ((t - i) / P % N) • V +
        proj N (x (i + (t - i) % P)) = (srun rule start N t 1).pos
      rw [hpos, hx1]; abel
  · refine ⟨((t - i) % P, (t - i) / P % N, y (i + (t - i) % P)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hs, hn, mem_box16 (hy _)⟩
    · show (srun rule start N (i + (t - i) % P) 0).pos + ((t - i) / P % N) • V +
        proj N (y (i + (t - i) % P)) = (srun rule start N t 2).pos
      rw [hpos, hy2]; abel

end tight

/-! ## Three robots with one colour fail -/

/-- The side of the failing torus. -/
def bigN : ℕ := 2 * 1089 ^ 3 + 1

/-- **Three one-colour robots fail on the `bigN × bigN` torus**, with chirality, under the
adversary `strat`. -/
theorem three_fail (rule : TView 1 → Fin 1 × TMove) (start : ∀ C R : ℕ, TConfig C R 1 3) :
    ¬ SolvesTorus rotFrames (alg3 rule start) bigN bigN := by
  have hN : 2 * 1089 ^ 3 < bigN := by unfold bigN; omega
  have h9 : 9 ≤ bigN := by unfold bigN; norm_num
  have h16 : 16 ≤ bigN := by unfold bigN; norm_num
  rintro ⟨-, hS⟩
  obtain ⟨hcol, -, hexp⟩ := hS _ (sched_adm rule start h9)
  simp only [runT_sched] at hcol hexp
  replace hcol : ∀ t (i j : Fin 3),
      (srun rule start bigN t i).pos = (srun rule start bigN t j).pos → i = j := hcol
  replace hexp : ∀ v : Pos bigN bigN, ∀ T, ∃ t, T ≤ t ∧ ∃ i : Fin 3,
      (srun rule start bigN t i).pos = v := hexp
  have hI : ∀ T, AllIso (srun rule start bigN T) → False := by
    intro T hT
    refine bounded_fail h16 _ hexp T (fun n m => ⟨m, W rule T n, ?_, ?_⟩)
    · obtain ⟨w1, w2, w3⟩ := W_small rule T n
      simp only [Sm]; omega
    · rw [phaseI rule start h9 T hT n]; rfl
  by_cases hA : ∃ t0, AllIso (srun rule start bigN t0) ∨
      ∃ a b, a ≠ b ∧ Good (srun rule start bigN t0) a b
  · obtain ⟨t0, h | ⟨a, b, hab, hg⟩⟩ := hA
    · exact hI t0 h
    · rcases phaseII rule start h9 hcol t0 a b hab hg with ⟨T, hT⟩ | hb
      · exact hI T hT
      · exact bounded_fail h16 _ hexp t0 hb
  · push Not at hA
    exact tight_fail rule start hN hexp (fun t => tight_of _ (hA t).1 (hA t).2)

/-- **[Darwich2023Torus], Theorem 2, in the torus model with `φ = 2` and chirality: three
oblivious robots (one colour) do not explore every torus perpetually** -- the algorithm fails on
the `bigN × bigN` torus, whatever its rule and its designated start. -/
theorem three_one_colour_fail (alg : TorusAlgo) (hr : alg.robots = 3) (hc : alg.colours ≤ 1) :
    ¬ SolvesTorus rotFrames alg bigN bigN := by
  rcases alg with ⟨r, k, hr0, hk, rule, start⟩
  simp only at hr hc
  subst hr
  obtain rfl : k = 1 := by omega
  exact three_fail rule start

end MobilityMatters.Theorems.TorusThreeOneColourFail

#print axioms MobilityMatters.Theorems.TorusThreeOneColourFail.three_one_colour_fail
