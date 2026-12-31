module

public import MobilityMatters.Variants.Dispersion.RootedSweep

/-!
# Arbitrary-start termination of the clockwise settlement rule

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), a project extension with no survey row: the `dispersion/ring` rows need an anonymous unoriented ring and no permanently visible settled flag. Unreachable from the root (allowlisted in `scripts/unreachable_allowlist.txt`).

This module iterates exactly `RootedSweep.step`: synchronous robots with distinct comparable
labels, a shared clockwise orientation, and permanently visible settled flags. Initially settled
robots must occupy distinct nodes; active robots may start anywhere. No memory or novelty claim
is made. Augustine–Moses (2018), Algorithm 1 and Theorem 3, pp. 6–7 supply the settlement idea
and explain why visibility of settled robots matters. Their complete algorithm, stopping
counter, and memory bound are not formalised here.

Source/status: a restricted operational extension specified by the coordinator, not a result of
the paper. The file proves 32 theorems, from `active_self_in_view` to `covers_final_when_k_eq_n`,
the termination results under `n > 0`, `k ≤ n` and initially distinct settled robots. The headline result
is `arbitrary_start_terminates_nk`; dispersion (`terminal_disperse`), permanence
(`stable_after_deadline`) and full coverage when `k = n` (`covers_final_when_k_eq_n`) follow.
The empty node used in the proof means empty of settled robots, and can contain active robots.
-/
@[expose] public section

namespace MobilityMatters.Variants.Dispersion.ArbitrarySweep

open MobilityMatters.Variants.Dispersion.RootedSweep

variable {n k : ℕ}

/-- The configuration after `t` synchronous rounds of `RootedSweep.step`, starting from `c0`. -/
def runFrom (c0 : Config n k) : ℕ → Config n k
  | 0 => c0
  | t + 1 => step (runFrom c0 t)

/-- Distinctness invariant: any two settled robots occupy different nodes (equal positions force equal robots). Active robots are unconstrained. -/
def SettledDistinct (c : Config n k) : Prop :=
  ∀ i j : Fin k, (c i).2 = true → (c j).2 = true → (c i).1 = (c j).1 → i = j

/-- The set of robots whose settled flag is `true` in configuration `c`. -/
def settled (c : Config n k) : Finset (Fin k) :=
  Finset.univ.filter fun i => (c i).2 = true

/-- The set of robots whose settled flag is `false` in configuration `c`. -/
def active (c : Config n k) : Finset (Fin k) :=
  Finset.univ.filter fun i => (c i).2 = false

/-- A robot belongs to `settled c` exactly when its flag in `c` is `true`. -/
@[simp] theorem mem_settled (c : Config n k) (i : Fin k) :
    i ∈ settled c ↔ (c i).2 = true := by simp [settled]

/-- A robot belongs to `active c` exactly when its flag in `c` is `false`. -/
@[simp] theorem mem_active (c : Config n k) (i : Fin k) :
    i ∈ active c ↔ (c i).2 = false := by simp [active]

/-- An active robot sees its own label. -/
theorem active_self_in_view (c : Config n k) (i : Fin k) (hi : (c i).2 = false) :
    i ∈ (observe c i).activeLabels := by simp [observe, hi]

/-- Winners have no settled resident at their node. -/
theorem ruletrue_noresident (c : Config n k) (i : Fin k)
    (h : localRule (observe c i) = true) :
    ∀ j, (c j).1 = (c i).1 → (c j).2 = true → False := by
  have hp : (! (observe c i).settledPresent) = true := (Bool.and_eq_true_iff.mp h).1
  have hn : (observe c i).settledPresent = false := by simpa using hp
  intro j hp hs
  have hr : (observe c i).settledPresent = true := by
    simp only [observe, decide_eq_true_eq]
    exact ⟨j, hp, hs⟩
  rw [hn] at hr
  cases hr

/-- A winner has the least active label in its local view. -/
theorem ruletrue_minimal (c : Config n k) (i : Fin k)
    (h : localRule (observe c i) = true) :
    ∀ j ∈ (observe c i).activeLabels, i.val ≤ j.val := by
  have hh : ∀ j ∈ (observe c i).activeLabels, i ≤ j :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact fun j hj => hh j hj

/-- At most one robot can win at any one node. -/
theorem same_node_winners_equal (c : Config n k) (i j : Fin k)
    (hip : (c i).1 = (c j).1)
    (hi : localRule (observe c i) = true) (hj : localRule (observe c j) = true) : i = j := by
  have hja : (c j).2 = false := Bool.eq_false_iff.mpr (ruletrue_noresident c i hi j hip.symm)
  have hia : (c i).2 = false := Bool.eq_false_iff.mpr (ruletrue_noresident c j hj i hip)
  apply Fin.ext
  exact Nat.le_antisymm (ruletrue_minimal c i hi j (by simp [observe, hip, hja]))
    (ruletrue_minimal c j hj i (by simp [observe, hip, hia]))

/-- Settled flags are absorbing. -/
theorem step_settled_monotone (c : Config n k) (i : Fin k) (hi : (c i).2 = true) :
    (step c i).2 = true := by simp [step, hi]

/-- A new settler cannot occupy an old resident's node. -/
theorem newsettler_no_oldresident (c : Config n k) (i j : Fin k)
    (_hi : (c i).2 = false) (hw : localRule (observe c i) = true)
    (hj : (c j).2 = true) : (c i).1 ≠ (c j).1 := by
  intro hp
  exact ruletrue_noresident c i hw j hp.symm hj

 theorem step_settled_cases (c : Config n k) (i : Fin k) :
    (step c i).2 = true ↔ (c i).2 = true ∨ localRule (observe c i) = true := by
  cases hf : (c i).2 <;> cases hw : localRule (observe c i) <;> simp [step, hf, hw]

 theorem step_settled_position (c : Config n k) (i : Fin k) (h : (step c i).2 = true) :
    (step c i).1 = (c i).1 := by
  cases hf : (c i).2 <;> cases hw : localRule (observe c i) <;> simp_all [step]

/-- Settlement distinctness is preserved by the actual transition. -/
theorem step_preserves_settledDistinct (c : Config n k) (h : SettledDistinct c) :
    SettledDistinct (step c) := by
  intro i j hi hj hp
  rw [step_settled_position c i hi, step_settled_position c j hj] at hp
  rcases (step_settled_cases c i).mp hi with hsi | hwi
  · rcases (step_settled_cases c j).mp hj with hsj | hwj
    · exact h i j hsi hsj hp
    · exact False.elim (ruletrue_noresident c j hwj i hp hsi)
  · rcases (step_settled_cases c j).mp hj with hsj | hwj
    · exact False.elim (ruletrue_noresident c i hwi j hp.symm hsj)
    · exact same_node_winners_equal c i j hp hwi hwj

/-- Execution can restart at any boundary without changing the continuation. -/
theorem runFrom_restart (c0 : Config n k) (t u : ℕ) :
    runFrom c0 (t + u) = runFrom (runFrom c0 t) u := by
  induction u with
  | zero => simp [runFrom]
  | succ u ih => rw [Nat.add_succ, runFrom, ih, runFrom]

/-- Initially distinct settled robots remain distinct. -/
theorem runFrom_settled_mono (c0 : Config n k) (t : ℕ)
    (h0 : SettledDistinct c0) : SettledDistinct (runFrom c0 t) := by
  induction t with
  | zero => exact h0
  | succ t ih => exact step_preserves_settledDistinct _ ih

/-- Settled robots stay at their node in the next round. -/
theorem runFrom_settled_immobile (c0 : Config n k) (t : ℕ) (i : Fin k)
    (hi : (runFrom c0 t i).2 = true) :
    (runFrom c0 (t + 1) i).1 = (runFrom c0 t i).1 := by simp [runFrom, step, hi]

 theorem flag_persists (c0 : Config n k) {t u : ℕ} (htu : t ≤ u) (i : Fin k)
    (hi : (runFrom c0 t i).2 = true) : (runFrom c0 u i).2 = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htu
  induction d with
  | zero => simpa using hi
  | succ d ih => exact step_settled_monotone _ i (ih (by omega))

/-- An active robot was active at each earlier boundary. -/
theorem active_at_later_implies_earlier (c0 : Config n k) {t u : ℕ}
    (htu : t ≤ u) (i : Fin k) (hu : (runFrom c0 u i).2 = false) :
    (runFrom c0 t i).2 = false := by
  apply Bool.eq_false_iff.mpr
  intro hi
  have hh := flag_persists c0 htu i hi
  rw [hu] at hh
  cases hh

/-- A robot active throughout an interval moves clockwise once each round. -/
theorem active_travel_until_settlement (c0 : Config n k) (i : Fin k) (t : ℕ)
    (hactive : ∀ u ≤ t, (runFrom c0 u i).2 = false) :
    (runFrom c0 t i).1 = (c0 i).1 + (t : ZMod n) := by
  induction t with
  | zero => simp [runFrom]
  | succ t ih =>
    have hp := hactive t (by omega)
    have hn := hactive (t+1) (by omega)
    have hw : localRule (observe (runFrom c0 t) i) = false := by
      cases hh : localRule (observe (runFrom c0 t) i) <;> simp_all [runFrom, step]
    have hih := ih (fun u hu => hactive u (by omega))
    calc
      (runFrom c0 (t+1) i).1 = (runFrom c0 t i).1 + 1 := by simp [runFrom, step, hp, hw]
      _ = (c0 i).1 + (t : ZMod n) + 1 := by rw [hih]
      _ = (c0 i).1 + ((t+1 : ℕ) : ZMod n) := by rw [Nat.cast_succ, add_assoc]

/-- A configuration with all flags settled is fixed. -/
theorem allsettled_step_fixed (c : Config n k)
    (h : ∀ i, (c i).2 = true) : step c = c := by
  funext i
  simp [step, h i]

 theorem settled_subset (c0 : Config n k) {t u : ℕ} (h : t ≤ u) :
    settled (runFrom c0 t) ⊆ settled (runFrom c0 u) := by
  intro i hi
  exact (mem_settled _ _).mpr (flag_persists c0 h i ((mem_settled _ _).mp hi))

/-- Settled counts never decrease in one round. -/
theorem settled_count_mono (c : Config n k) :
    (settled c).card ≤ (settled (step c)).card := by
  apply Finset.card_le_card
  intro i hi
  exact (mem_settled _ _).mpr (step_settled_monotone c i ((mem_settled _ _).mp hi))

 theorem active_settled_card (c : Config n k) : (settled c).card + (active c).card = k := by
  have hh := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (p := fun i => (c i).2 = true)
  simpa [settled, active] using hh

/-- An active robot guarantees some node has no settled resident when `k ≤ n`. -/
theorem exists_empty_node_if_active [NeZero n] (c : Config n k) (hkn : k ≤ n)
    (ha : ∃ i, (c i).2 = false) :
    ∃ x : ZMod n, ∀ i, (c i).2 = true → (c i).1 ≠ x := by
  classical
  let occupied := (settled c).image fun i => (c i).1
  obtain ⟨i, hi⟩ := ha
  have hap : 0 < (active c).card := Finset.card_pos.mpr ⟨i, (mem_active c i).mpr hi⟩
  have hsum := active_settled_card c
  have hc : occupied.card < n := lt_of_le_of_lt Finset.card_image_le (by omega)
  have hex : ∃ x : ZMod n, x ∉ occupied := by
    by_contra hnone
    push Not at hnone
    have he : occupied = Finset.univ := Finset.ext fun x => by simp [hnone x]
    rw [he] at hc
    simp only [Finset.card_univ, ZMod.card, lt_self_iff_false] at hc
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, fun j hj hp => hx ?_⟩
  exact Finset.mem_image.mpr ⟨j, (mem_settled c j).mpr hj, hp⟩

/-- The globally least active label wins at a node without a settled resident. -/
theorem least_active_wins_at_empty (c : Config n k) (i : Fin k)
    (_hi : (c i).2 = false) (hleast : ∀ j, (c j).2 = false → i.val ≤ j.val)
    (hempty : ∀ j, (c j).2 = true → (c j).1 ≠ (c i).1) :
    localRule (observe c i) = true := by
  have hres : (observe c i).settledPresent = false := by
    simp only [observe, decide_eq_false_iff_not, not_exists, not_and]
    intro j hp hs
    exact hempty j hs hp
  have hall : ∀ j ∈ (observe c i).activeLabels, i ≤ j := by
    intro j hj
    exact hleast j (Finset.mem_filter.mp hj).2.2
  simp only [localRule, hres, Bool.not_false, Bool.true_and, decide_eq_true_eq]
  exact hall

/-- A clockwise orbit reaches every node in fewer than `n` moves. -/
theorem clockwise_orbit_covers [NeZero n] (x y : ZMod n) :
    ∃ t < n, x + (t : ZMod n) = y := by
  refine ⟨(y - x).val, (y - x).val_lt, ?_⟩
  simp

 theorem settled_forever_position (c0 : Config n k) (t : ℕ) (i : Fin k)
    (hi : (c0 i).2 = true) : (runFrom c0 t i).1 = (c0 i).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runFrom_settled_immobile c0 t i (flag_persists c0 (Nat.zero_le t) i hi), ih]

/-- Without an increase of settled count, every active robot moves clockwise throughout
and every settled robot keeps its complete initial state. This gives the exact configuration. -/
theorem no_progress_configuration (c0 : Config n k) (T : ℕ)
    (hcount : (settled (runFrom c0 T)).card = (settled c0).card) :
    ∀ i, runFrom c0 T i =
      if (c0 i).2 then c0 i else ((c0 i).1 + (T : ZMod n), false) := by
  have hflags : ∀ t ≤ T, ∀ i, (runFrom c0 t i).2 = (c0 i).2 := by
    intro t ht i
    have hle : (settled (runFrom c0 t)).card ≤ (settled c0).card := by
      rw [← hcount]
      exact Finset.card_le_card (settled_subset c0 ht)
    have heq := Finset.eq_of_subset_of_card_le
      (settled_subset c0 (Nat.zero_le t)) hle
    have hm := congrArg (fun s => i ∈ s) heq
    have hb : ((c0 i).2 = true) ↔ ((runFrom c0 t i).2 = true) := by
      simpa [runFrom] using Iff.of_eq hm
    cases h1 : (runFrom c0 t i).2 <;> cases h2 : (c0 i).2 <;> simp_all
  intro i
  cases hi : (c0 i).2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Prod.ext
    · exact active_travel_until_settlement c0 i T (fun u hu => (hflags u hu i).trans hi)
    · exact (hflags T (Nat.le_refl T) i).trans hi
  | true =>
    simp only [↓reduceIte]
    apply Prod.ext
    · exact settled_forever_position c0 T i hi
    · exact hflags T (Nat.le_refl T) i

/-- Some settlement occurs within each block of `n` rounds containing active robots. -/
theorem some_settlement_within_n [NeZero n] (c0 : Config n k) (hkn : k ≤ n)
    (_hd : SettledDistinct c0) (ha : ∃ i, (c0 i).2 = false) :
    ∃ t ≤ n, (settled (runFrom c0 t)).card > (settled c0).card := by
  classical
  by_contra hh
  have heq : ∀ t ≤ n, settled (runFrom c0 t) = settled c0 := by
    intro t ht
    exact (Finset.eq_of_subset_of_card_le (settled_subset c0 (Nat.zero_le t))
      (Nat.le_of_not_gt (fun h => hh ⟨t, ht, h⟩))).symm
  have hflags : ∀ t ≤ n, ∀ i, (runFrom c0 t i).2 = (c0 i).2 := by
    intro t ht i
    have hm := congrArg (fun s => i ∈ s) (heq t ht)
    have hb : ((runFrom c0 t i).2 = true) ↔ ((c0 i).2 = true) := by simpa using Iff.of_eq hm
    cases h1 : (runFrom c0 t i).2 <;> cases h2 : (c0 i).2 <;> simp_all
  have hne : (active c0).Nonempty := by
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, (mem_active _ _).mpr hi⟩
  let i := (active c0).min' hne
  have hi : (c0 i).2 = false := (mem_active _ _).mp (Finset.min'_mem _ hne)
  obtain ⟨x, hx⟩ := exists_empty_node_if_active c0 hkn ha
  obtain ⟨t, ht, hpos⟩ := clockwise_orbit_covers (c0 i).1 x
  have hit : (runFrom c0 t i).2 = false := (hflags t (by omega) i).trans hi
  have htravel := active_travel_until_settlement c0 i t (fun u hu =>
    (hflags u (by omega) i).trans hi)
  have hwin : localRule (observe (runFrom c0 t) i) = true := by
    apply least_active_wins_at_empty _ i hit
    · intro j hj
      have hj0 : (c0 j).2 = false := (hflags t (by omega) j).symm.trans hj
      exact Finset.min'_le _ j ((mem_active _ _).mpr hj0)
    · intro j hj hp
      have hj0 : (c0 j).2 = true := (hflags t (by omega) j).symm.trans hj
      have hpj := settled_forever_position c0 t j hj0
      exact hx j hj0 (hpj.symm.trans (hp.trans (htravel.trans hpos)))
  have hs : (runFrom c0 (t+1) i).2 = true := by simp [runFrom, step, hit, hwin]
  rw [hflags (t+1) (by omega) i, hi] at hs
  cases hs

/-- Each block with active robots strictly reduces their number. -/
theorem progress_strictly_decreases_activecount [NeZero n] (c0 : Config n k) (hkn : k ≤ n)
    (hd : SettledDistinct c0) (ha : ∃ i, (c0 i).2 = false) :
    (active (runFrom c0 n)).card < (active c0).card := by
  obtain ⟨t, ht, hp⟩ := some_settlement_within_n c0 hkn hd ha
  have hm := Finset.card_le_card (settled_subset c0 ht)
  have h0 := active_settled_card c0
  have hn := active_settled_card (runFrom c0 n)
  omega

 theorem allsettled_later (c0 : Config n k) {t u : ℕ} (htu : t ≤ u)
    (h : ∀ i, (runFrom c0 t i).2 = true) : ∀ i, (runFrom c0 u i).2 = true :=
  fun i => flag_persists c0 htu i (h i)

/-- All robots settle by `n` times the initial active count. -/
theorem allsettled_by_n_times_initial_active [NeZero n] (c0 : Config n k) (hkn : k ≤ n)
    (hd : SettledDistinct c0) :
    ∀ i, (runFrom c0 (n * (active c0).card) i).2 = true := by
  have main : ∀ a, ∀ c : Config n k, (active c).card = a → SettledDistinct c →
      ∀ i, (runFrom c (n*a) i).2 = true := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro c hc hd i
      by_cases ha : ∃ j, (c j).2 = false
      · have hlt := progress_strictly_decreases_activecount c hkn hd ha
        have hind := ih (active (runFrom c n)).card (by omega) (runFrom c n) rfl
          (runFrom_settled_mono c n hd)
        have htime : n + n * (active (runFrom c n)).card ≤ n*a := by
          calc n + n * (active (runFrom c n)).card = n * ((active (runFrom c n)).card + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
               _ ≤ n*a := Nat.mul_le_mul_left n (by omega)
        exact allsettled_later c htime (by
          intro j
          rw [runFrom_restart]
          exact hind j) i
      · apply flag_persists c (Nat.zero_le _) i
        exact Bool.eq_true_of_ne_false (fun h => ha ⟨i, h⟩)
  exact main _ c0 rfl hd

/-- Every arbitrary start satisfying the resident invariant terminates by `n*k`. -/
theorem arbitrary_start_terminates_nk [NeZero n] (c0 : Config n k) (hkn : k ≤ n)
    (hd : SettledDistinct c0) : ∀ i, (runFrom c0 (n * k) i).2 = true := by
  have hc : (active c0).card ≤ k := by simpa using Finset.card_le_univ (active c0)
  exact allsettled_later c0 (Nat.mul_le_mul_left n hc)
    (allsettled_by_n_times_initial_active c0 hkn hd)

/-- The terminal placement is dispersed. -/
theorem terminal_disperse [NeZero n] (c0 : Config n k) (hkn : k ≤ n)
    (hd : SettledDistinct c0) :
    Function.Injective (fun i : Fin k => (runFrom c0 (n*k) i).1) := by
  intro i j hp
  exact runFrom_settled_mono c0 (n*k) hd i j
    (arbitrary_start_terminates_nk c0 hkn hd i)
    (arbitrary_start_terminates_nk c0 hkn hd j) hp

/-- Complete configurations remain fixed after the deadline. -/
theorem stable_after_deadline [NeZero n] (c0 : Config n k) (hkn : k ≤ n)
    (hd : SettledDistinct c0) (t : ℕ) (ht : n*k ≤ t) :
    runFrom c0 t = runFrom c0 (n*k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, runFrom, ih (by omega)]
    exact allsettled_step_fixed _ (arbitrary_start_terminates_nk c0 hkn hd)

/-- With `n` robots the terminal placement covers every ring node. -/
theorem covers_final_when_k_eq_n [NeZero n] (c0 : Config n k) (hkn : k ≤ n)
    (hd : SettledDistinct c0) (heq : k = n) :
    Function.Surjective (fun i : Fin k => (runFrom c0 (n*k) i).1) := by
  have hinj := terminal_disperse c0 hkn hd
  have hb : Function.Bijective (fun i : Fin k => (runFrom c0 (n*k) i).1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [heq]⟩
  exact hb.surjective

end MobilityMatters.Variants.Dispersion.ArbitrarySweep
