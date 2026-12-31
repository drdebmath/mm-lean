module

public import MobilityMatters.Survey.CollisionFreeExploration.PolynomialHitting
public import MobilityMatters.Survey.CollisionFreeExploration.TreeCover
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! A universal word for each phase bound. -/

namespace MobilityMatters.Survey.CollisionFreeExploration.PolynomialSchedule

open PolynomialPotential PolynomialHitting
open MobilityMatters.Assemble.CollisionFree

def block (L : ℕ) : ℕ := 4 * L ^ 3
def repetitions (L : ℕ) : ℕ := (2 * L ^ 2 + 2) * Nat.clog 2 L + 1
def wordLength (L : ℕ) : ℕ := block L * repetitions L

theorem block_size (L : ℕ) (hL : 2 ≤ L) :
    2 * (Fintype.card (Fin (2 * L)) : ℚ) *
      (Fintype.card (Fin L) - 1 : ℕ) ^ 2 ≤ block L := by
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  have hsub : ((L - 1 : ℕ) : ℚ) ≤ L := by exact_mod_cast Nat.sub_le L 1
  have hsquare : ((L - 1 : ℕ) : ℚ) ^ 2 ≤ (L : ℚ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hsub _
  have hm := mul_le_mul_of_nonneg_left hsquare (show (0 : ℚ) ≤ 4 * L by positivity)
  dsimp [block]
  push_cast
  nlinarith

theorem index_count (L : ℕ) :
    Fintype.card (((Fin (2 * L) → Fin L → Fin L) × Fin L × Fin L)) =
      L ^ (2 * L ^ 2 + 2) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← Nat.pow_mul]
  calc
    _ = L ^ (L * (2 * L)) * L ^ 2 := by simp [pow_two]
    _ = L ^ (L * (2 * L) + 2) := (Nat.pow_add ..).symm
    _ = L ^ (2 * L ^ 2 + 2) := by congr 1; ring

theorem index_lt (L : ℕ) :
    Fintype.card (((Fin (2 * L) → Fin L → Fin L) × Fin L × Fin L)) <
      2 ^ repetitions L := by
  rw [index_count]
  have hp := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) L) (2 * L ^ 2 + 2)
  rw [← Nat.pow_mul] at hp
  have hp' : L ^ (2 * L ^ 2 + 2) ≤ 2 ^ ((2 * L ^ 2 + 2) * Nat.clog 2 L) := by
    simpa only [Nat.mul_comm] using hp
  dsimp [repetitions]
  calc
    _ ≤ 2 ^ ((2 * L ^ 2 + 2) * Nat.clog 2 L) := hp'
    _ < 2 ^ ((2 * L ^ 2 + 2) * Nat.clog 2 L + 1) := by
      let k := (2 * L ^ 2 + 2) * Nat.clog 2 L
      change 2 ^ k < 2 ^ (k + 1)
      rw [Nat.pow_succ]
      have hp'' : 0 < 2 ^ k := Nat.pow_pos (by omega)
      omega

theorem exists_universal_word (L : ℕ) (hL : 2 ≤ L) :
    ∃ w : Fin (wordLength L) → Fin (2 * L),
      ∀ step : Fin (2 * L) → Fin L → Fin L,
        (∀ c, Function.Involutive (step c)) → ∀ a x,
          stepReach step a x → ¬ avoids step a (wordLength L) w x := by
  letI : Nonempty (Fin (2 * L)) := ⟨⟨0, by omega⟩⟩
  exact PolynomialHitting.exists_universal_word (block L) (repetitions L)
    (by dsimp [block]; positivity) (block_size L hL) (index_lt L)

noncomputable def polySched : Flow.Sched := fun L =>
  if hL : 2 ≤ L then
    (List.ofFn (Classical.choose (exists_universal_word L hL))).map
      (fun c => TreeCover.cinstr L c.val)
  else []

theorem polySched_ok : Flow.SchedOk polySched := by
  intro L f hf
  by_cases hL : 2 ≤ L
  · simp only [polySched, dif_pos hL, List.mem_map] at hf
    obtain ⟨c, _, rfl⟩ := hf
    exact TreeCover.cinstr_invol _ _
  · simp [polySched, hL] at hf

theorem nstep_cinstr_small (g : CFGraph) (L c : ℕ) (u : Fin g.n) (hu : u.val < L) :
    (Flow.nstep g (TreeCover.cinstr L c) u).val < L := by
  rcases Flow.nstep_spec g (TreeCover.cinstr L c) u with hs | ⟨_, he, _⟩
  · simpa [hs] using hu
  · have hb : TreeCover.cinstr L c (u.val + 1) ≤ L := by
      unfold TreeCover.cinstr
      split_ifs <;> omega
    omega

/-- Pad actual small-label nodes with isolated fixed points up to `L`. -/
def smallStep (g : CFGraph) (L : ℕ) (c : Fin (2 * L)) (x : Fin L) : Fin L :=
  if hx : x.val < g.n then
    let y := Flow.nstep g (TreeCover.cinstr L c.val) ⟨x.val, hx⟩
    if hy : y.val < L then ⟨y.val, hy⟩ else x
  else x

theorem smallStep_actual (g : CFGraph) (L : ℕ) (c : Fin (2 * L))
    (u : Fin g.n) (hu : u.val < L) :
    smallStep g L c ⟨u.val, hu⟩ =
      ⟨(Flow.nstep g (TreeCover.cinstr L c.val) u).val,
        nstep_cinstr_small g L c.val u hu⟩ := by
  have h := nstep_cinstr_small g L c.val u hu
  simp [smallStep, u.isLt, h]

theorem smallStep_ok (g : CFGraph) (hg : g.PortsOk) (L : ℕ) :
    ∀ c, Function.Involutive (smallStep g L c) := by
  intro c x
  by_cases hx : x.val < g.n
  · let u : Fin g.n := ⟨x.val, hx⟩
    have hu : u.val < L := x.isLt
    rw [smallStep_actual g L c u hu]
    rw [smallStep_actual]
    apply Fin.ext
    simpa using congrArg Fin.val (Flow.nstep_nstep g hg (TreeCover.cinstr L c.val)
      (TreeCover.cinstr_invol L c.val) u)
  · simp [smallStep, hx]

theorem smallStep_cross (g : CFGraph) (hg : g.PortsOk) (L : ℕ)
    (u v : Fin g.n) (huv : Flow.hAdj g L u v) :
    ∃ c : Fin (2 * L), smallStep g L c ⟨u.val, huv.1⟩ = ⟨v.val, huv.2.1⟩ := by
  obtain ⟨hu, hv, p, hp, hpv⟩ := huv
  have hne : u ≠ v := fun h => hg.2.1 u p hp (by rw [hpv, h])
  have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
  let c : Fin (2 * L) := ⟨u.val + 1 + (v.val + 1), by omega⟩
  have hc : TreeCover.cinstr L c.val (u.val + 1) = v.val + 1 := by
    dsimp [c, TreeCover.cinstr]
    rw [ite_eq_left (by omega)]
    omega
  have hm := Flow.nstep_moves g (TreeCover.cinstr L c.val) u (by omega :
    TreeCover.cinstr L c.val (u.val + 1) ≠ 0) ⟨p, hp, by rw [hpv, hc]⟩
  refine ⟨c, ?_⟩
  rw [smallStep_actual]
  apply Fin.ext
  simp only
  omega

theorem smallStep_reach (g : CFGraph) (hg : g.PortsOk) (L : ℕ)
    (u v : Fin g.n) (hu : u.val < L)
    (h : Relation.ReflTransGen (Flow.hAdj g L) u v) :
    stepReach (smallStep g L) ⟨u.val, hu⟩ ⟨v.val, Flow.reach_lt hu h⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hy hyz ih =>
    obtain ⟨c, hc⟩ := smallStep_cross g hg L y z hyz
    exact ih.tail ⟨c, hc⟩

theorem stepReach_symm {V A : Type*} (step : A → V → V)
    (hs : ∀ c, Function.Involutive (step c)) {a x : V}
    (h : stepReach step a x) : stepReach step x a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hy hyz ih =>
    obtain ⟨c, hc⟩ := hyz
    have hr : step c z = y := by rw [← hc, hs c]
    exact Relation.ReflTransGen.head ⟨c, hr⟩ ih

/-- Failure to avoid the target supplies a prefix that reaches it. -/
theorem not_avoids_prefix {V A : Type*} (step : A → V → V)
    (a : V) (t : ℕ) (w : Fin t → A) (x : V)
    (h : ¬ avoids step a t w x) :
    ∃ o ≤ t, ((List.ofFn w).take o).foldl (fun y c => step c y) x = a := by
  classical
  induction t generalizing x with
  | zero =>
    have : x = a := by simpa [avoids] using h
    exact ⟨0, by omega, by simpa using this⟩
  | succ t ih =>
    by_cases hx : x = a
    · exact ⟨0, by omega, by simpa using hx⟩
    · have hn : ¬ avoids step a t (Fin.tail w) (step (w 0) x) := by
        simpa [avoids, hx] using h
      obtain ⟨o, ho, he⟩ := ih (Fin.tail w) (step (w 0) x) hn
      refine ⟨o + 1, by omega, ?_⟩
      rw [List.ofFn_succ, List.take_succ_cons, List.foldl_cons]
      exact he

theorem fold_smallStep (g : CFGraph) (L : ℕ) (cs : List (Fin (2 * L)))
    (u : Fin g.n) (hu : u.val < L) :
    (cs.foldl (fun x c => smallStep g L c x) ⟨u.val, hu⟩).val =
      (Flow.applyL g (cs.map (fun c => TreeCover.cinstr L c.val)) u).val := by
  induction cs generalizing u with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons, Flow.applyL_cons]
    rw [smallStep_actual]
    exact ih _ (nstep_cinstr_small g L c.val u hu)

theorem polySched_cov (g : CFGraph) (hg : g.PortsOk) (L : ℕ) :
    Flow.Cov polySched g L := by
  intro ρ hρ v hv
  by_cases hL : 2 ≤ L
  · let w := Classical.choose (exists_universal_word L hL)
    have hw := Classical.choose_spec (exists_universal_word L hL)
    have hvL : v.val < L := Flow.reach_lt hρ hv
    have hr := smallStep_reach g hg L ρ v hρ hv
    have hr' := stepReach_symm (smallStep g L) (smallStep_ok g hg L) hr
    have hn := hw (smallStep g L) (smallStep_ok g hg L) ⟨v.val, hvL⟩ ⟨ρ.val, hρ⟩ hr'
    obtain ⟨o, ho, he⟩ := not_avoids_prefix (smallStep g L) ⟨v.val, hvL⟩ _ w ⟨ρ.val, hρ⟩ hn
    have hfold := fold_smallStep g L ((List.ofFn w).take o) ρ hρ
    have hval : (Flow.applyL g (((List.ofFn w).take o).map
        (fun c => TreeCover.cinstr L c.val)) ρ).val = v.val := by
      rw [← hfold, he]
    refine ⟨o, ?_, ?_⟩
    · simpa [polySched, hL, w] using ho
    · apply Fin.ext
      simpa [polySched, hL, List.map_take, w] using hval
  · have hvL : v.val < L := Flow.reach_lt hρ hv
    have he : ρ = v := Fin.ext (by omega)
    refine ⟨0, by omega, ?_⟩
    simpa [Flow.applyL] using he

theorem polySched_length (L : ℕ) :
    (polySched L).length ≤ 16 * L ^ 5 * Nat.clog 2 L := by
  by_cases hL : 2 ≤ L
  · have hk : 1 ≤ Nat.clog 2 L := Nat.clog_pos (by omega) (by omega)
    have hl : 1 ≤ L ^ 2 := by nlinarith
    have hr : repetitions L ≤ 4 * L ^ 2 * Nat.clog 2 L := by
      dsimp [repetitions]
      nlinarith
    have hm := Nat.mul_le_mul_left (4 * L ^ 3) hr
    have he : (polySched L).length = wordLength L := by simp [polySched, hL]
    rw [he]
    dsimp [wordLength, block] at *
    calc
      4 * L ^ 3 * repetitions L ≤ 4 * L ^ 3 * (4 * L ^ 2 * Nat.clog 2 L) := hm
      _ = 16 * L ^ 5 * Nat.clog 2 L := by ring
  · simp [polySched, hL]

theorem polySched_startOf (J : ℕ) :
    Flow.startOf polySched (J + 1) ≤ 35 * J * (2 ^ J) ^ 5 + 1 := by
  induction J with
  | zero => simp [Flow.startOf, Flow.plen_eq, Flow.bnd, polySched]
  | succ J ih =>
    have hlen := polySched_length (2 ^ (J + 1))
    rw [Nat.clog_pow 2 (J + 1) (by omega)] at hlen
    have hp : 0 < (2 ^ J : ℕ) ^ 5 := by positivity
    have he : (2 ^ (J + 1) : ℕ) ^ 5 = 32 * (2 ^ J) ^ 5 := by
      rw [show (2 : ℕ) ^ (J + 1) = 2 ^ J * 2 from Nat.pow_succ 2 J, mul_pow]
      norm_num
      ring
    rw [he] at hlen
    change Flow.startOf polySched (J + 1) + Flow.plen polySched (J + 1) ≤ _
    rw [Flow.plen_eq, Flow.bnd, he]
    nlinarith

theorem polySched_time (n : ℕ) (hn : 2 ≤ n) :
    Flow.startOf polySched (Flow.jf n + 1) ≤ 2240 * (n ^ 5 * Nat.log2 n) + 1 := by
  have hjpos : 0 < Flow.jf n := by
    by_contra h
    have h0 : Flow.jf n = 0 := by omega
    have hs := Nat.find_spec (Flow.exists_bnd n)
    change n ≤ 2 ^ Flow.jf n at hs
    rw [h0] at hs
    simp at hs
    omega
  have hpow : 2 ^ Flow.jf n < 2 * n := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Flow.jf n ≠ 0)
    have hprev := Nat.find_min (Flow.exists_bnd n) (show j < Flow.jf n by omega)
    change ¬ n ≤ 2 ^ j at hprev
    rw [hj, Nat.pow_succ]
    omega
  have hlog : Flow.jf n ≤ 2 * Nat.log2 n := by
    have hnlog := Nat.lt_pow_succ_log_self (b := 2) (by omega) n
    have hj := Nat.find_min' (Flow.exists_bnd n)
      (show n ≤ Flow.bnd (Nat.log2 n + 1) by
        dsimp [Flow.bnd]
        rw [Nat.log2_eq_log_two]
        omega)
    change Flow.jf n ≤ Nat.log2 n + 1 at hj
    have hl : 0 < Nat.log2 n := by rw [Nat.log2_eq_log_two]; exact Nat.log_pos (by omega) hn
    omega
  have hpow5 : (2 ^ Flow.jf n) ^ 5 ≤ (2 * n) ^ 5 := Nat.pow_le_pow_left hpow.le 5
  have hmul := Nat.mul_le_mul hlog hpow5
  have hs := polySched_startOf (Flow.jf n)
  nlinarith [hmul]

end MobilityMatters.Survey.CollisionFreeExploration.PolynomialSchedule
