module

public import MobilityMatters.Survey.Dispersion.CrashGridSqrt.Place
public import Mathlib.Data.Nat.Size
public import MobilityMatters.Survey.Dispersion.Models.CrashGrid
public import MobilityMatters.Assemble.GraphAgents.MemoryFacts
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# Crash-tolerant dispersion on unoriented square grids: the program in the engine

Helper file of hub task 6075 (row `obligation_Banerjee2024UnorientedGrids_crash_grid_0` of the
variant `crash_grid`; the row and all declared deviations are in `Rows/CrashGrid.lean`).  The
algorithm is **not** that of the source ([Banerjee2024UnorientedGrids] Alg. 3, pp. 13-14):
it is an own algorithm with the bounds of its Theorem 12 (p. 17), for at most one crash.

| source | Lean name | status |
|---|---|---|
| the memory is bounded and coded by `O(log n)` bits (own) | `rule_bd`, `dcd_enc`, `bits_NS` | PROVED |
| the running time is `O(√n log n)` rounds (own) | `tend_le` | PROVED |
| the uniform program told `n` | `prog`, `alg` | definition |
| an admitted engine run is a `Run` (engine bridge, no source) | `engine_step`, `toRun` | PROVED |
| goal, time and memory in the engine | `solves`, `time_le`, `bits_le` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridSqrt

open Classical
open MobilityMatters.Graphs.AgentsRound

/-! ## The memory is bounded -/

/-- The numbers of a state are at most `G`. -/
def BdS (G : ℕ) (m : MS) : Prop := m.g ≤ G ∧ m.c ≤ G

/-- The numbers of a memory are bounded. -/
def Bd (T G : ℕ) (d : Dat) : Prop := d.clk ≤ T ∧ BdS G d.st ∧ d.ml ≤ G

section bounds
variable {G : ℕ} {arr : P4 → P4} {J : Fin 256 → Obs} {m : MS} {d : ℕ}

theorem goP_bd (hm : BdS G m) (p : P4) : BdS G (goP arr m p).1 := hm

theorem ringP_bd (hm : BdS G m) : BdS G (ringP d arr J m).1 := by
  unfold ringP; split_ifs <;> exact hm

theorem inwP_bd (hm : BdS G m) : BdS G (inwP d arr J m).1 := by
  unfold inwP; split_ifs <;> exact hm

theorem strP_bd (hm : BdS G m) : BdS G (strP arr J m).1 := by
  unfold strP; split <;> exact hm

variable {C : Finset (ℕ × MS)} (hC : ∀ x ∈ C, x.1 ≤ G ∧ BdS G x.2)
include hC

theorem mn_bd {S : Finset (ℕ × MS)} (hS : S ⊆ C) : mn S ≤ G := by
  by_cases h : S.Nonempty
  · obtain ⟨m, hm⟩ := Run.mn_mem h
    exact (hC _ (hS hm)).1
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp [mn]

theorem dT_bd (hm : BdS G m) (b : ℕ) : BdS G (dT b d arr m C J).1 := by
  unfold dT
  split_ifs with h1 h2
  · exact (hC _ h2.choose_spec.1).2
  · exact ringP_bd hm
  · exact hm

theorem dG_bd (pr : Par) (hm : BdS G m) (u : ℕ) : BdS G (dG pr u d arr m C J).1 := by
  unfold dG
  split_ifs
  · exact ⟨mn_bd hC (Finset.filter_subset _ _), Nat.zero_le _⟩
  · exact hm
  · exact dT_bd hC hm _
  · exact ringP_bd hm
  · exact hm

/-- Every decision keeps the numbers bounded. -/
theorem dec_bd (pr : Par) {lab : ℕ} (hl : lab ≤ G) (hm : BdS G m) (hc : C.card + 1 ≤ G) (τ : ℕ) :
    BdS G (dec pr τ d arr lab m C J).1 := by
  have hr : rk C lab ≤ C.card := Finset.card_le_card (Finset.filter_subset _ _)
  unfold dec
  split_ifs
  · unfold dA
    split_ifs
    · exact ⟨mn_bd hC (Finset.filter_subset _ _), Nat.zero_le _⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact strP_bd hm
    · exact hm
    · exact ⟨hl, Nat.zero_le _⟩
    · exact hm
  · exact dG_bd hC pr hm _
  · unfold dD1
    have := Nat.div_le_self (rk C lab) 3
    split_ifs
    · exact ⟨Nat.zero_le _, by show rk C lab ≤ G; omega⟩
    · exact ⟨Nat.zero_le _, by show 1 + rk C lab / 3 ≤ G; omega⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact hm
  · unfold dW
    split_ifs
    · exact ringP_bd ⟨hm.1, (Nat.sub_le _ _).trans hm.2⟩
    · exact hm
  · unfold dS
    split_ifs
    · exact strP_bd ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact hm
    · exact inwP_bd ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact hm
  · exact dG_bd hC pr hm _
  · unfold dD2
    have := Nat.div_le_self (rk C lab - Nb pr.s) (pr.s - 2)
    split_ifs
    · exact ⟨Nat.zero_le _, by show rk C lab ≤ G; omega⟩
    · exact ⟨Nat.zero_le _, by
        show 1 + (rk C lab - Nb pr.s) / (pr.s - 2) ≤ G; omega⟩
    · exact hm
  · unfold dW
    split_ifs
    · exact ringP_bd ⟨hm.1, (Nat.sub_le _ _).trans hm.2⟩
    · exact hm
  · unfold dF
    split_ifs
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact strP_bd hm
    · exact hm
    · exact inwP_bd ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact hm

end bounds

theorem fwd_st (deg : ℕ) (arr : P4 → P4) (j : Fin 256) (i : Fin 4) (me : Dat) :
    (fwd deg arr j i me).1.st = me.st ∧ (fwd deg arr j i me).1.ml = me.ml := by
  unfold fwd; split_ifs <;> exact ⟨rfl, rfl⟩

theorem wstep_st (deg : ℕ) (arr : P4 → P4) (me : Dat) (O : Multiset (ℕ × Dat)) (j : Fin 256)
    (r : ℕ) : (wstep deg arr me O j r).1.st = me.st ∧ (wstep deg arr me O j r).1.ml = me.ml := by
  unfold wstep
  split
  · exact fwd_st _ _ _ _ _
  · exact fwd_st _ _ _ _ _
  · exact fwd_st _ _ _ _ _
  · exact fwd_st _ _ _ _ _
  all_goals exact ⟨rfl, rfl⟩

/-- **The rule keeps the memory bounded.** -/
theorem rule_bd {pr : Par} {G deg lab : ℕ} {arr : P4 → P4} {me : Dat} {O : Multiset (ℕ × Dat)}
    (hl : lab ≤ G) (hm : Bd pr.tend G me) (hO : ∀ x ∈ O, x.1 ≤ G ∧ Bd pr.tend G x.2)
    (hc : (Cs lab me O).card + 1 ≤ G) : Bd pr.tend G (rule pr deg arr lab me O).1 := by
  have hC : ∀ x ∈ Cs lab me O, x.1 ≤ G ∧ BdS G x.2 := by
    intro x hx
    unfold Cs at hx
    rw [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact ⟨hl, hm.2.1⟩
    · have := hO y (Multiset.mem_filter.1 hy).1
      exact ⟨this.1, this.2.2.1⟩
  unfold rule
  split_ifs with h
  · exact hm
  · refine ⟨by show me.clk + 1 ≤ _; omega, ?_⟩
    show BdS G (core pr deg arr lab me O (me.clk % KK)).1.st ∧
      (core pr deg arr lab me O (me.clk % KK)).1.ml ≤ G
    unfold core
    split_ifs
    · exact ⟨hm.2.1, mn_bd hC subset_rfl⟩
    · exact ⟨dec_bd hC pr hl hm.2.1 hc _, hm.2.2⟩
    · exact hm.2
    · rw [(wstep_st _ _ _ _ _ _).1, (wstep_st _ _ _ _ _ _).2]; exact hm.2

/-! ## The coding -/

/-- The finite memory. -/
abbrev FD (T G : ℕ) : Type :=
  (Fin (T + 1) × Fin (G + 1) × Fin (G + 1) × Fin (G + 1)) ×
    (Kd × Option P4 × Bool × (Fin 4 → Option P4) × (Fin 256 → Obs))

/-- A memory as a finite memory. -/
def toF (T G : ℕ) (d : Dat) : FD T G :=
  ((⟨min d.clk T, by omega⟩, ⟨min d.st.g G, by omega⟩, ⟨min d.st.c G, by omega⟩,
    ⟨min d.ml G, by omega⟩), (d.st.kd, d.st.e, d.mkr, d.stk, d.tr))

/-- The memory of a finite memory. -/
def ofF {T G : ℕ} (x : FD T G) : Dat :=
  ⟨x.1.1, ⟨x.2.1, x.1.2.1, x.2.2.1, x.1.2.2.1⟩, x.1.2.2.2, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

theorem ofF_toF {T G : ℕ} {d : Dat} (h : Bd T G d) : ofF (toF T G d) = d := by
  obtain ⟨clk, ⟨kd, g, e, c⟩, ml, mkr, stk, tr⟩ := d
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  simp only at h1 h2 h3 h4
  simp only [ofF, toF, min_eq_left h1, min_eq_left h2, min_eq_left h3, min_eq_left h4]

/-- The number of memories. -/
noncomputable def NS (T G : ℕ) : ℕ := Fintype.card (FD T G)

/-- The number of values of the part of the memory that does not depend on the grid. -/
noncomputable def K0 : ℕ :=
  Fintype.card (Kd × Option P4 × Bool × (Fin 4 → Option P4) × (Fin 256 → Obs))

theorem card_aux (a b : ℕ) (K : Type) [Fintype K] :
    Fintype.card ((Fin a × Fin b × Fin b × Fin b) × K) = a * (b * (b * b)) * Fintype.card K := by
  simp only [Fintype.card_prod, Fintype.card_fin]

theorem NS_eq (T G : ℕ) : NS T G = (T + 1) * ((G + 1) * ((G + 1) * (G + 1))) * K0 :=
  card_aux (T + 1) (G + 1) _

theorem NS_pos (T G : ℕ) : 1 ≤ NS T G := Fintype.card_pos_iff.2 ⟨toF T G d0⟩

/-- The code of a memory. -/
noncomputable def enc (T G : ℕ) (d : Dat) : Fin (NS T G) := Fintype.equivFin (FD T G) (toF T G d)

/-- The memory of a code. -/
noncomputable def dcd {T G : ℕ} (x : Fin (NS T G)) : Dat := ofF ((Fintype.equivFin (FD T G)).symm x)

theorem dcd_enc {T G : ℕ} {d : Dat} (h : Bd T G d) : dcd (enc T G d) = d := by
  unfold dcd enc; rw [Equiv.symm_apply_apply]; exact ofF_toF h

theorem d0_bd (T G : ℕ) : Bd T G d0 :=
  ⟨Nat.zero_le _, ⟨Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩

/-! ## Arithmetic -/

/-- The parameters of the program told `n`. -/
def par (n : ℕ) : Par := ⟨Nat.sqrt n, Nat.size n⟩

theorem size_le_log (n : ℕ) : Nat.size n ≤ Nat.log2 n + 1 := by
  rw [Nat.size_le, Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by norm_num) n

theorem log_le (n : ℕ) : Nat.log2 n ≤ Nat.sqrt n * Nat.log2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact Nat.le_mul_of_pos_left _ (Nat.sqrt_pos.2 h)

theorem sqrt_le (n : ℕ) : Nat.sqrt n ≤ Nat.sqrt n * Nat.log2 n + 1 := by
  by_cases h : 2 ≤ n
  · have : 1 ≤ Nat.log2 n := by
      rw [Nat.log2_eq_log_two]; exact Nat.log_pos (by norm_num) h
    exact (Nat.le_mul_of_pos_right _ this).trans (Nat.le_succ _)
  · have := Nat.sqrt_le_self n; omega

/-- **The running time** is `O(√n log n)`. -/
theorem tend_le (n : ℕ) : (par n).tend ≤ 100000 * (Nat.sqrt n * Nat.log2 n) + 100000 := by
  have h1 := sqrt_le n
  have h2 : Nat.size n * Nb (Nat.sqrt n) ≤ 4 * (Nat.sqrt n * Nat.log2 n) + 4 * Nat.sqrt n := by
    calc Nat.size n * Nb (Nat.sqrt n) ≤ (Nat.log2 n + 1) * (4 * Nat.sqrt n) :=
          Nat.mul_le_mul (size_le_log n) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = _ := by ring
  have h3 : Nb (Nat.sqrt n) ≤ 4 * Nat.sqrt n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h4 : (par n).tend = 2050 * (2 * Nat.sqrt n + 4 +
      (1 + 2 * (Nat.size n * Nb (Nat.sqrt n)) + Nat.sqrt n) + 1 + Nb (Nat.sqrt n) + Nat.sqrt n +
      (1 + 2 * (Nat.size n * Nb (Nat.sqrt n)) + Nat.sqrt n) + 1 + Nb (Nat.sqrt n) +
        Nat.sqrt n) := rfl
  rw [h4]
  omega

theorem exists_two_pow (c : ℕ) : ∃ a, c ≤ 2 ^ a := ⟨c, Nat.lt_two_pow_self.le⟩

/-- **The memory** is `O(log n)`. -/
theorem bits_NS : ∃ K, ∀ n, Nat.clog 2 (NS (par n).tend (n + 1)) ≤ K * Nat.log2 n + K := by
  obtain ⟨a, ha⟩ := exists_two_pow K0
  refine ⟨a + 40, fun n => ?_⟩
  have hn : n + 2 ≤ 2 ^ (Nat.log2 n + 2) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
    rw [Nat.log2_eq_log_two, pow_succ]
    have h1 : 2 ^ (Nat.log 2 n + 1) ≥ 2 := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := Nat.log 2 n); omega
    simp only [Nat.succ_eq_add_one] at this
    omega
  have ht : (par n).tend + 1 ≤ 2 ^ 18 * ((n + 2) * (n + 2)) := by
    have h1 := tend_le n
    have h2 : Nat.sqrt n * Nat.log2 n ≤ n * n := Nat.mul_le_mul (Nat.sqrt_le_self n) (by
      rw [Nat.log2_eq_log_two]; exact Nat.log_le_self _ _)
    nlinarith
  apply Nat.clog_le_of_le_pow
  rw [NS_eq]
  generalize K0 = c at ha
  calc ((par n).tend + 1) * ((n + 1 + 1) * ((n + 1 + 1) * (n + 1 + 1))) * c
      ≤ (2 ^ 18 * ((n + 2) * (n + 2))) * ((n + 2) * ((n + 2) * (n + 2))) * 2 ^ a := by gcongr
    _ = 2 ^ 18 * (n + 2) ^ 5 * 2 ^ a := by ring
    _ ≤ 2 ^ 18 * (2 ^ (Nat.log2 n + 2)) ^ 5 * 2 ^ a := by gcongr
    _ = 2 ^ (18 + (Nat.log2 n + 2) * 5 + a) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((a + 40) * Nat.log2 n + (a + 40)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        nlinarith [Nat.zero_le (a * Nat.log2 n)]

/-! ## The end of the abstract run -/

namespace Run
variable {pr : Par} {k : ℕ} (R : Run pr k)

/-- After the end nothing changes. -/
theorem after {i : Fin k} (hi : ∀ t, R.al t i) (u : ℕ) :
    R.pos (pr.tend + u) i = R.pos pr.tend i := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have h1 := (R.step (pr.tend + u) i (hi _)).1
    have hc := R.clk_al (hi (pr.tend + u))
    unfold rule at h1
    rw [ite_eq_left (by rw [hc]; omega)] at h1
    exact h1.trans ih

/-- **The run disperses the agents that never crash.** -/
theorem disperses (hs : 2 ≤ pr.s) (hk : k ≤ pr.s * pr.s) (hB : ∀ i, R.lab i < 2 ^ pr.B) :
    (∀ i j, (∀ t, R.al t i) → (∀ t, R.al t j) → i ≠ j → R.pos pr.tend i ≠ R.pos pr.tend j) ∧
      ∀ t, pr.tend ≤ t → ∀ i, (∀ t, R.al t i) → R.pos t i = R.pos pr.tend i := by
  refine ⟨fun i j hi hj hij he => hij ?_, fun t ht i hi => ?_⟩
  · exact R.toM.placed hs hk hB i j (hi _) (hj _) he
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact R.after hi u

end Run

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.EngineMask

/-! ## The square grid with four ports -/

/-- The direction of a neighbour. -/
def dirc {s : ℕ} (x y : V s) : Fin 4 :=
  if y.1.val = x.1.val + 1 then 0 else if x.1.val = y.1.val + 1 then 1
  else if y.2.val = x.2.val + 1 then 2 else 3

theorem dirc_inj {s : ℕ} {x y z : V s} (hy : (gridGraph s s).Adj x y)
    (hz : (gridGraph s s).Adj x z) (h : dirc x y = dirc x z) : y = z := by
  rw [gridGraph_adj_iff] at hy hz
  unfold dirc at h
  apply Prod.ext <;> apply Fin.ext <;> split_ifs at h <;> omega

section grid
variable (w : GraphAgentInstance) {s : ℕ} (φ : w.H ≃g gridGraph s s)
include φ

theorem deg_le4 (v : Fin w.n) : w.G.degree v ≤ 4 := by
  have hD := w.G.degree_le v
  have hadj : ∀ p : Fin (w.G.degree v),
      (gridGraph s s).Adj (φ v) (φ (w.G.nbr v ⟨p.val, by omega⟩)) := fun p =>
    φ.map_adj_iff.2 ((w.compat _ _).2 ⟨_, p.isLt, rfl⟩)
  have := Fintype.card_le_of_injective
    (fun p : Fin (w.G.degree v) => dirc (φ v) (φ (w.G.nbr v ⟨p.val, by omega⟩))) (by
      intro p q h
      have h1 := φ.injective (dirc_inj (hadj p) (hadj q) h)
      by_contra hne
      exact w.G.nbr_inj v _ _ p.isLt q.isLt (fun h => hne (Fin.ext (Fin.mk.inj_iff.1 h))) h1)
  simpa using this

omit φ in
theorem port_lt {v : Fin w.n} {p : P4} (h : p.val < w.G.degree v) : p.val < w.D :=
  lt_of_lt_of_le h (w.G.degree_le v)

/-- **The grid of the instance**, with coordinates and four ports. -/
noncomputable def toGP : GP s where
  G :=
    { degree := fun v => w.G.degree (φ.symm v)
      degree_le := fun v => deg_le4 w φ _
      nbr := fun v p => if h : p.val < w.G.degree (φ.symm v) then
        φ (w.G.nbr (φ.symm v) ⟨p.val, port_lt w h⟩) else v
      nbr_inj := by
        intro v p q hp hq hpq he
        rw [dite_eq_left hp, dite_eq_left hq] at he
        exact w.G.nbr_inj _ _ _ hp hq (fun h => hpq (Fin.ext (Fin.mk.inj_iff.1 h))) (φ.injective he)
      rev := fun v p => if h : p.val < w.G.degree (φ.symm v) then
        ⟨(w.G.rev (φ.symm v) ⟨p.val, port_lt w h⟩).val,
          lt_of_lt_of_le (w.G.rev_valid _ _ h) (deg_le4 w φ _)⟩ else p
      rev_valid := by
        intro v p hp
        rw [dite_eq_left hp, dite_eq_left hp, RelIso.symm_apply_apply]
        exact w.G.rev_valid _ _ hp
      rev_spec := by
        intro v p hp
        have hr := w.G.rev_valid _ ⟨p.val, port_lt w hp⟩ hp
        rw [dite_eq_left hp, dite_eq_left hp]
        have h2 : (w.G.rev (φ.symm v) ⟨p.val, port_lt w hp⟩).val <
            w.G.degree (φ.symm (φ (w.G.nbr (φ.symm v) ⟨p.val, port_lt w hp⟩))) := by
          rw [RelIso.symm_apply_apply]; exact hr
        rw [dite_eq_left h2]
        have h3 := w.G.rev_spec _ ⟨p.val, port_lt w hp⟩ hp
        simp only [RelIso.symm_apply_apply, Fin.eta]
        rw [h3, RelIso.apply_symm_apply] }
  adj := by
    intro u v
    show _ ↔ ∃ p : P4, p.val < w.G.degree (φ.symm u) ∧ (if h : p.val < w.G.degree (φ.symm u) then
        φ (w.G.nbr (φ.symm u) ⟨p.val, port_lt w h⟩) else u) = v
    rw [← φ.symm.map_adj_iff, w.compat]
    constructor
    · rintro ⟨p, hp, h⟩
      refine ⟨⟨p.val, lt_of_lt_of_le hp (deg_le4 w φ _)⟩, hp, ?_⟩
      rw [dite_eq_left hp]
      show φ (w.G.nbr _ p) = v
      rw [h, RelIso.apply_symm_apply]
    · rintro ⟨p, hp, h⟩
      rw [dite_eq_left hp] at h
      exact ⟨_, hp, by rw [← h, RelIso.symm_apply_apply]⟩
  inv := fun v p hp => dite_eq_right hp

end grid

/-! ## The program -/

/-- The arrival ports, for four ports. -/
def arr4 {D : ℕ} (a : Fin D → Fin D) (p : P4) : P4 :=
  if h : p.val < D then ⟨(a ⟨p.val, h⟩).val % 4, Nat.mod_lt _ (by norm_num)⟩ else p

/-- An action through one of four ports. -/
def act4 (D : ℕ) : Option P4 → AgentAct (Fin D)
  | none => .stay
  | some p => if h : p.val < D then .leave ⟨p.val, h⟩ else .stay

/-- The number of memories of the program told `n`. -/
noncomputable abbrev Nn (n : ℕ) : ℕ := NS (par n).tend (n + 1)

/-- The label and the memory of a light. -/
noncomputable def rd {n D : ℕ} (m : GraphAgentMem (Nn n) D Unit) : ℕ × Dat :=
  (m.label.getD 0, dcd m.mem.data)

/-- **The uniform program** told the number `n` of nodes: one state, the coded memory as data, no
register, and the entry port of the engine never used. -/
noncomputable def prog (n : ℕ) : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := Nn n
  hdata := NS_pos _ _
  init := 0
  initLight := fun _ => ⟨⟨none, enc _ _ d0⟩, none, ()⟩
  compute := fun D s v =>
    (s, ⟨⟨none, enc _ _ (rule (par n) v.degree (arr4 v.arrival) (rd v.own).1 (rd v.own).2
        (v.others.map rd)).1⟩, v.own.label, ()⟩,
      act4 D (rule (par n) v.degree (arr4 v.arrival) (rd v.own).1 (rd v.own).2
        (v.others.map rd)).2)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The parts of the model. -/
noncomputable abbrev X : Parts := parts_crash_grid

/-- The algorithm told `n`. -/
noncomputable def alg (n : ℕ) : {u : GraphUniformProgram // X.uniformAdmissible u} :=
  ⟨prog n, fun hc => absurd hc (by
    show ¬ (Communication.local = Communication.none); decide)⟩

/-- The program run by `k` agents. -/
noncomputable abbrev P (n k : ℕ) : GraphAgentProgram := (prog n).runProgram k

/-- An engine execution. -/
abbrev Exec (w : GraphAgentInstance) (n k : ℕ) :=
  RelaxedExecution (graphAgentSystem w (P n k)) ((P n k).toAlgorithm w)

/-! ### Facts of the engine

These are short copies of lemmas of `Survey/Dispersion/GraphFacts.lean` and
`Assemble/GraphAgents/ComposeFacts.lean`, kept here so that the import closure of the row stays
below 60 files. -/

/-- What the engine's look shows of the other agents (`GraphFacts.look_others_some`). -/
theorem look_others_some {w : GraphAgentInstance} (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i a : Fin p.agents) (m : (graphAgentSystem w p).Light) :
    ((graphAgentSystem w p).look env c i).others a = some m ↔
      a ≠ i ∧ (c a).1 = (c i).1 ∧ (c a).2 = m := by
  unfold graphAgentSystem labelledAgentSystem
  dsimp only
  split_ifs with h1 h2 <;> simp_all
  exact Option.some_inj

/-- The least time is below every bound (`Compose.leastTime_le`). -/
theorem leastTime_le' {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {B : a.program.agents = w.team → ℕ → Prop} (h : a.program.agents = w.team) (t : ℕ)
    (ht : B h t) : leastTime B ≤ t := by
  unfold leastTime
  rw [dite_eq_left h, dite_eq_left ⟨t, ht⟩]
  exact Nat.find_min' _ ht

/-- The admitted instances are the well-formed ones (`Compose.composeU_admits`). -/
theorem admits_iff (u : {u : GraphUniformProgram // X.uniformAdmissible u}) (w : GraphAgentInstance) :
    (composeU axes_crash_grid familyGoal false X).admits u w ↔
      X.instanceOk axes_crash_grid w := by
  change (w.team = max 1 w.team ∧ X.instanceOk axes_crash_grid w) ↔ _
  rw [Nat.max_eq_right w.hteam]
  simp

section engine
variable {w : GraphAgentInstance} {n k : ℕ} (e : Exec w n k)

/-- The position. -/
def ePos (t : ℕ) (i : Fin (P n k).agents) : Fin w.n := (e.conf t i).1.1

/-- The light. -/
def eLt (t : ℕ) (i : Fin (P n k).agents) : GraphAgentMem (Nn n) w.D Unit := (e.conf t i).1.2

/-- The engine view before the round's computation. -/
noncomputable def eView (t : ℕ) (i : Fin (P n k).agents) :
    AgentSnap (Fin (P n k).agents) (GraphAgentMem (Nn n) w.D Unit) (Fin w.D) ℕ ℕ :=
  (graphAgentSystem w (P n k)).look (e.adv t) (fun j => (e.conf t j).1) i

/-- The labels and memories of the co-located agents, crashed ones included. -/
noncomputable def eO (t : ℕ) (i : Fin (P n k).agents) : Multiset (ℕ × Dat) :=
  (collapseView (eView e t i)).others.map rd

theorem mem_eO (t : ℕ) (i : Fin (P n k).agents) (m : ℕ × Dat) :
    m ∈ eO e t i ↔ ∃ a, a ≠ i ∧ ePos e t a = ePos e t i ∧ rd (eLt e t a) = m := by
  unfold eO collapseView
  simp only [Multiset.mem_map, Multiset.mem_filterMap, Finset.mem_val, Finset.mem_univ,
    true_and, id]
  constructor
  · rintro ⟨l, ⟨x, ⟨a, ha⟩, hx⟩, rfl⟩
    rw [hx] at ha
    obtain ⟨h1, h2, h3⟩ := (look_others_some (P n k) _ _ i a l).1 ha
    exact ⟨a, h1, h2, congrArg rd h3⟩
  · rintro ⟨a, h1, h2, h3⟩
    exact ⟨_, ⟨_, ⟨a, (look_others_some (P n k) _ _ i a _).2 ⟨h1, h2, rfl⟩⟩, rfl⟩, h3⟩

/-- The rule at the agent `i` in the round `t`. -/
noncomputable def eR (t : ℕ) (i : Fin (P n k).agents) : Dat × Option P4 :=
  rule (par n) (w.G.degree (ePos e t i)) (arr4 ((maskG w.G).rev (ePos e t i)))
    (rd (eLt e t i)).1 (rd (eLt e t i)).2 (eO e t i)

/-- The motion of the engine. -/
def eMv (w : GraphAgentInstance) (v : Fin w.n) : AgentAct (Fin w.D) → Fin w.n
  | .leave p => (maskG w.G).nbr v p
  | _ => v

theorem sys_move (p : GraphAgentProgram) (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w p).move env c i act = eMv w (c i).1 act := by
  cases act <;> rfl

/-- **One engine step is one step of the rule.** -/
theorem engine_step (t : ℕ) (i : Fin (P n k).agents) (hf : e.FollowsStep t i)
    (ha : i ∈ e.sched t) :
    ePos e (t + 1) i = eMv w (ePos e t i) (act4 w.D (eR e t i).2) ∧
      eLt e (t + 1) i = ⟨⟨none, enc _ _ (eR e t i).1⟩, (eLt e t i).label, ()⟩ := by
  unfold RelaxedExecution.FollowsStep at hf
  have hs : e.conf (t + 1) i =
      (((graphAgentSystem w (P n k)).move (e.adv t) (fun j => (e.conf t j).1) i
        (act4 w.D (eR e t i).2),
        (⟨⟨none, enc _ _ (eR e t i).1⟩, (eLt e t i).label, ()⟩ : GraphAgentMem (Nn n) w.D Unit)),
        (e.conf t i).2) := by
    rw [hf, Common.step]
    simp only [ha, ↓reduceIte]
    rfl
  constructor
  · change (e.conf (t + 1) i).1.1 = _
    rw [hs, sys_move]; rfl
  · change (e.conf (t + 1) i).1.2 = _
    rw [hs]

end engine

/-- The motion of the engine in the coordinates of the grid. -/
theorem mv_eq (w : GraphAgentInstance) {s : ℕ} (φ : w.H ≃g gridGraph s s) (v : Fin w.n)
    (o : Option P4) : φ (eMv w v (act4 w.D o)) = mv (toGP w φ) (φ v) o := by
  cases o with
  | none => rfl
  | some p =>
    have h0 : mv (toGP w φ) (φ v) (some p) = if h : p.val < w.G.degree (φ.symm (φ v)) then
        φ (w.G.nbr (φ.symm (φ v)) ⟨p.val, port_lt w h⟩) else φ v := rfl
    rw [h0]
    simp only [RelIso.symm_apply_apply]
    unfold act4
    by_cases h : p.val < w.G.degree v
    · have hD := port_lt w h
      rw [dite_eq_left h]
      simp only [dite_eq_left hD]
      show φ ((maskG w.G).nbr v ⟨p.val, hD⟩) = _
      rw [maskG_nbr _ _ _ h]
    · rw [dite_eq_right h]
      by_cases hD : p.val < w.D
      · simp only [dite_eq_left hD]
        show φ ((maskG w.G).nbr v ⟨p.val, hD⟩) = _
        simp [maskG, h]
      · simp only [dite_eq_right hD]; rfl

/-- The arrival ports of the engine in the coordinates of the grid. -/
theorem rv_eq (w : GraphAgentInstance) {s : ℕ} (φ : w.H ≃g gridGraph s s) (v : Fin w.n) :
    arr4 ((maskG w.G).rev v) = (toGP w φ).rv (φ v) := by
  funext p
  have h0 : (toGP w φ).rv (φ v) p = if h : p.val < w.G.degree (φ.symm (φ v)) then
      ⟨(w.G.rev (φ.symm (φ v)) ⟨p.val, port_lt w h⟩).val,
          lt_of_lt_of_le (w.G.rev_valid _ _ h) (deg_le4 w φ _)⟩ else p := rfl
  rw [h0]
  simp only [RelIso.symm_apply_apply]
  apply Fin.ext
  unfold arr4
  by_cases h : p.val < w.G.degree v
  · have hD := port_lt w h
    have h1 := lt_of_lt_of_le (w.G.rev_valid v ⟨p.val, hD⟩ h) (deg_le4 w φ _)
    rw [dite_eq_left h, dite_eq_left hD]
    show ((maskG w.G).rev v ⟨p.val, hD⟩).val % 4 = (w.G.rev v ⟨p.val, hD⟩).val
    rw [maskG_rev _ _ _ h]
    exact Nat.mod_eq_of_lt h1
  · rw [dite_eq_right h]
    by_cases hD : p.val < w.D
    · rw [dite_eq_left hD]
      simp only [maskG, h, ite_false]
      exact Nat.mod_eq_of_lt p.isLt
    · rw [dite_eq_right hD]

theorem dg_eq' (w : GraphAgentInstance) {s : ℕ} (φ : w.H ≃g gridGraph s s) (v : Fin w.n) :
    (toGP w φ).dg (φ v) = w.G.degree v := by
  show w.G.degree (φ.symm (φ v)) = _
  rw [RelIso.symm_apply_apply]

/-! ## The bridge -/

section bridge
variable {w : GraphAgentInstance} (hw : X.instanceOk axes_crash_grid w)
  (h : (P w.n w.team).agents = w.team) (e : Exec w w.n w.team)

/-- What every configuration satisfies: the label, no entry port, a bounded memory. -/
def Inv (t : ℕ) (i : Fin (P w.n w.team).agents) : Prop :=
  (eLt e t i).label = some (w.labels (Fin.cast h i)) ∧ (eLt e t i).mem.entry = none ∧
    Bd (par w.n).tend (w.n + 1) (rd (eLt e t i)).2

theorem Inv.lab {t : ℕ} {i : Fin (P w.n w.team).agents} (hI : Inv h e t i) :
    (rd (eLt e t i)).1 = w.labels (Fin.cast h i) := by
  unfold rd; rw [hI.1]; rfl

include hw in
theorem lab_lt (i : Fin w.team) : w.labels i < w.team := by
  have h1 : w.labels i < w.team + w.labelBound := hw.2.2.1 i
  have h2 : w.labelBound ≤ 0 := hw.2.2.2.2.2.2.2.2.2.2.2
  omega

include hw in
/-- A step of the rule keeps the invariant, and the coded memory is that of the rule. -/
theorem good_step {t : ℕ} (hI : ∀ i, Inv h e t i) {i : Fin (P w.n w.team).agents}
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    (rd (eLt e (t + 1) i)).2 = (eR e t i).1 ∧ Inv h e (t + 1) i := by
  have hkn : w.team ≤ w.n := hw.1.2
  have hla : ∀ a, (rd (eLt e t a)).1 ≤ w.n + 1 := fun a => by
    rw [(hI a).lab]; have := lab_lt hw (Fin.cast h a); omega
  have hb : Bd (par w.n).tend (w.n + 1) (eR e t i).1 := by
    refine rule_bd (hla i) (hI i).2.2 (fun x hx => ?_) ?_
    · obtain ⟨a, -, -, rfl⟩ := (mem_eO e t i x).1 hx
      exact ⟨hla a, (hI a).2.2⟩
    · have hsub : Cs (rd (eLt e t i)).1 (rd (eLt e t i)).2 (eO e t i) ⊆
          Finset.univ.image (fun a => ((rd (eLt e t a)).1, (rd (eLt e t a)).2.st)) := by
        intro x hx
        unfold Cs at hx
        rw [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_map] at hx
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
        · obtain ⟨a, -, -, rfl⟩ := (mem_eO e t i y).1 (Multiset.mem_filter.1 hy).1
          exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩
      have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin, h] at h1
      omega
  have hs := (engine_step e t i hf ha).2
  have h2 : (rd (eLt e (t + 1) i)).2 = (eR e t i).1 := by
    rw [hs]; exact dcd_enc hb
  refine ⟨h2, ?_, ?_, ?_⟩
  · rw [hs]; exact (hI i).1
  · rw [hs]
  · rw [h2]; exact hb

variable (hsync : ∀ t, e.sched t = Set.univ)
  (h0 : e.conf 0 = X.initialConf w (P w.n w.team) h) (d : CrashData e)
include h0

theorem init_lt (i : Fin (P w.n w.team).agents) : (rd (eLt e 0 i)).2 = d0 ∧ Inv h e 0 i := by
  have h1 : eLt e 0 i = ⟨⟨none, enc _ _ d0⟩, some (w.labels (Fin.cast h i)), ()⟩ := by
    unfold eLt; rw [h0]; rfl
  have h2 : (rd (eLt e 0 i)).2 = d0 := by rw [h1]; exact dcd_enc (d0_bd _ _)
  exact ⟨h2, by rw [h1], by rw [h1], by rw [h2]; exact d0_bd _ _⟩

include hw hsync d

theorem conf_inv (t : ℕ) : ∀ i, Inv h e t i := by
  induction t with
  | zero => exact fun i => (init_lt h e h0 i).2
  | succ t ih =>
    intro i
    by_cases hi : i ∈ d.crashed
    · by_cases ht : t < d.crashAt i
      · exact (good_step hw h e ih ((d.crashes i hi).1 t ht) (by rw [hsync t]; trivial)).2
      · have hh := (d.crashes i hi).2 t (by omega)
        have h1 : eLt e (t + 1) i = eLt e t i := congrArg (fun c => c.1.2) hh
        unfold Inv; rw [h1]; exact ih i
    · exact (good_step hw h e ih (d.correct t i hi) (by rw [hsync t]; trivial)).2

/-- **An admitted engine execution is an abstract run.** -/
noncomputable def toRun (hsub : d.crashed.Subsingleton)
    (φ : w.H ≃g gridGraph (par w.n).s (par w.n).s) : Run (par w.n) (P w.n w.team).agents where
  P := toGP w φ
  lab := fun i => w.labels (Fin.cast h i)
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := hw.2.1
    exact Fin.cast_injective h (hu hab)
  pos := fun t i => φ (ePos e t i)
  lt := fun t i => (rd (eLt e t i)).2
  O := eO e
  hO := by
    intro t i m
    rw [mem_eO]
    have hl : ∀ a, rd (eLt e t a) = (w.labels (Fin.cast h a), (rd (eLt e t a)).2) := fun a =>
      Prod.ext (conf_inv hw h e hsync h0 d t a).lab rfl
    constructor
    · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, h1, congrArg φ h2, by rw [← hl]; exact h3⟩
    · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, h1, φ.injective h2, by rw [hl]; exact h3⟩
  al := fun t i => i ∉ d.crashed ∨ t ≤ d.crashAt i
  al0 := fun i => Or.inr (Nat.zero_le _)
  al_anti := fun t i hi => hi.imp id (fun h => by omega)
  one := by
    intro t t' i j hi hj
    rw [not_or, not_not] at hi hj
    exact hsub hi.1 hj.1
  init := fun i => (init_lt h e h0 i).1
  step := by
    intro t i hi
    have hf : e.FollowsStep t i := by
      by_cases hc : i ∈ d.crashed
      · exact (d.crashes i hc).1 t (by rcases hi with hi | hi
                                       · exact absurd hc hi
                                       · omega)
      · exact d.correct t i hc
    have ha : i ∈ e.sched t := by rw [hsync t]; trivial
    have hI := conf_inv hw h e hsync h0 d t
    have hR : eR e t i = rule (par w.n) ((toGP w φ).dg (φ (ePos e t i)))
        ((toGP w φ).rv (φ (ePos e t i))) (w.labels (Fin.cast h i)) (rd (eLt e t i)).2
          (eO e t i) := by
      unfold eR
      rw [rv_eq w φ, dg_eq' w φ, (hI i).lab]
    rw [← hR]
    refine ⟨?_, (good_step hw h e hI hf ha).1⟩
    rw [(engine_step e t i hf ha).1, mv_eq w φ]
  froz := by
    intro t i hi
    rw [not_or, not_not] at hi
    have hh := (d.crashes i hi.1).2 t (by omega)
    exact ⟨congrArg (fun c => φ c.1.1) hh, congrArg (fun c => (rd c.1.2).2) hh⟩

end bridge

/-! ## The solution -/

/-- The side of the grid is the square root of the told number of nodes. -/
theorem side_eq {w : GraphAgentInstance} (hw : X.instanceOk axes_crash_grid w) :
    w.n = (par w.n).s * (par w.n).s ∧ Nonempty (w.H ≃g gridGraph (par w.n).s (par w.n).s) := by
  obtain ⟨-, side, ⟨φ⟩⟩ : w.H.Connected ∧ ∃ side, Nonempty (w.H ≃g gridGraph side side) :=
    hw.2.2.2.2.2.1
  have hn : w.n = side * side := by
    have := Fintype.card_congr φ.toEquiv
    rwa [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at this
  have hs : side = (par w.n).s := by
    show side = Nat.sqrt w.n
    rw [hn, Nat.sqrt_eq]
  rw [← hs]
  exact ⟨hn, ⟨φ⟩⟩

theorem crash_of_ok {w : GraphAgentInstance} (h : (P w.n w.team).agents = w.team)
    (e : Exec w w.n w.team) (hok : X.execOk axes_crash_grid w h e) :
    ∃ d : CrashData e, d.crashed.Subsingleton ∧
      ∀ i ∈ d.crashed, i ∉ goodTeamOf (p := P w.n w.team) (w := w) := by
  obtain ⟨d, hat, hgood⟩ : ∃ d : CrashData e, AtMostFaulty 1 d.crashed ∧
      ∀ i ∈ d.crashed, i ∉ goodTeamOf (p := P w.n w.team) (w := w) := hok.1
  refine ⟨d, ?_, hgood⟩
  obtain ⟨hfin, hcard⟩ := hat
  exact (Set.ncard_le_one hfin).1 hcard

/-- **Every admitted execution disperses** by the round `tend`. -/
theorem run_final {w : GraphAgentInstance} (hw : X.instanceOk axes_crash_grid w)
    (h : (P w.n w.team).agents = w.team) (e : Exec w w.n w.team)
    (hsync : ∀ t, e.sched t = Set.univ)
    (h0 : e.conf 0 = X.initialConf w (P w.n w.team) h) (hok : X.execOk axes_crash_grid w h e) :
    (∀ a b, a ∈ goodTeamOf (p := P w.n w.team) (w := w) →
        b ∈ goodTeamOf (p := P w.n w.team) (w := w) → a ≠ b →
          ePos e (par w.n).tend a ≠ ePos e (par w.n).tend b) ∧
      ∀ t, (par w.n).tend ≤ t → ∀ a, a ∈ goodTeamOf (p := P w.n w.team) (w := w) →
        ePos e t a = ePos e (par w.n).tend a := by
  obtain ⟨d, hsub, hgood⟩ := crash_of_ok h e hok
  obtain ⟨hn, ⟨φ⟩⟩ := side_eq hw
  have hkn : w.team ≤ w.n := hw.1.2
  by_cases hs : 2 ≤ (par w.n).s
  · obtain ⟨r1, r2⟩ := (toRun hw h e hsync h0 d hsub φ).disperses hs
      (by rw [h, ← hn]; exact hkn) (fun i => by
        have h1 := lab_lt hw (Fin.cast h i)
        have h2 : w.n < 2 ^ Nat.size w.n := Nat.lt_size_self _
        exact (h1.trans_le hkn).trans h2)
    refine ⟨fun a b ha hb hab he => ?_, fun t ht a ha => ?_⟩
    · exact r1 a b (fun _ => Or.inl fun hc => hgood a hc ha)
        (fun _ => Or.inl fun hc => hgood b hc hb) hab (congrArg φ he)
    · exact φ.injective (r2 t ht a (fun _ => Or.inl fun hc => hgood a hc ha))
  · have hn1 : w.n ≤ 1 := by
      have : (par w.n).s ≤ 1 := by omega
      rw [hn]; exact Nat.mul_le_mul this this
    refine ⟨fun a b _ _ hab => absurd (Fin.ext ?_) hab, fun t _ a _ => Fin.ext ?_⟩
    · have := a.isLt; have := b.isLt; omega
    · have := (ePos e t a).isLt; have := (ePos e (par w.n).tend a).isLt; omega

theorem timeBound {w : GraphAgentInstance} (hw : X.instanceOk axes_crash_grid w)
    (h : (P w.n w.team).agents = w.team) :
    X.TimeBound axes_crash_grid
      ((prog w.n).runAlgorithm w.team) w h (par w.n).tend := by
  intro e htime h0 hok
  obtain ⟨hd, hs⟩ := run_final hw h e htime h0 hok
  exact ⟨(par w.n).tend, Nat.le_add_left _ _, hd, hs⟩

/-- **The program told `n` solves dispersion** on every admitted instance with `n` nodes. -/
theorem solves {w : GraphAgentInstance} (hw : X.instanceOk axes_crash_grid w) :
    (composeU axes_crash_grid familyGoal false X).Solves (alg w.n) w := by
  have hag : (P w.n w.team).agents = w.team := Nat.max_eq_right w.hteam
  change X.graphTask axes_crash_grid
    ((prog w.n).runAlgorithm w.team) w _
  refine ⟨hag, ⟨runProgram_silent (prog w.n) (alg w.n).2 w.team,
    ⟨0, by
      rintro _ ⟨r, -, rfl⟩
      exact ((P w.n w.team).regBits_of_not_usesReg rfl r).le⟩⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨hd, hs⟩ := run_final hw h e htime h0 hok
  exact ⟨_, hd, hs⟩

/-- **The time.** -/
theorem time_le {w : GraphAgentInstance} (hw : X.instanceOk axes_crash_grid w) :
    (composeU axes_crash_grid familyGoal false X).time (alg w.n) w ≤ (par w.n).tend ∧
      (composeU axes_crash_grid familyGoal false X).timeBounded (alg w.n) w := by
  have hag : (P w.n w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hT := timeBound hw hag
  exact ⟨leastTime_le' hag _ hT, ⟨hag, _, hT⟩⟩

/-- **The memory**: the code of the memory; the entry port is never used. -/
theorem bits_le {w : GraphAgentInstance} (hw : X.instanceOk axes_crash_grid w) :
    (composeU axes_crash_grid familyGoal false X).bits (alg w.n) w ≤ Nat.clog 2 (Nn w.n) := by
  change X.instanceBits axes_crash_grid w (P w.n w.team) ≤ _
  unfold Parts.instanceBits
  rw [X.registerBits_of_not_usesReg axes_crash_grid w (P w.n w.team) rfl, Nat.add_zero]
  change Nat.clog 2 (X.usedMemory axes_crash_grid w (P w.n w.team)).card ≤ _
  apply Nat.clog_mono_right
  have hinj : Set.InjOn (fun x : Fin (P w.n w.team).states × Fin (P w.n w.team).dataStates ×
      Option (Fin w.D) => x.2.1) (X.usedMemory axes_crash_grid w (P w.n w.team)) := by
    have hnone : ∀ x ∈ X.usedMemory axes_crash_grid w (P w.n w.team), x.2.2 = none := by
      intro x hx
      unfold Parts.usedMemory at hx
      obtain ⟨-, h, e, t, i, hsync, h0, hok, -, rfl⟩ := Finset.mem_filter.1 hx
      obtain ⟨d, -, -⟩ := crash_of_ok h e hok
      exact (conf_inv hw h e hsync h0 d t i).2.1
    rintro ⟨a, b, c⟩ hx ⟨a', b', c'⟩ hy hxy
    have h1 : c = none := hnone _ hx
    have h2 : c' = none := hnone _ hy
    have h3 : b = b' := hxy
    have h4 : a = a' := Subsingleton.elim (α := Fin 1) a a'
    rw [h1, h2, h3, h4]
  have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin (P w.n w.team).dataStates)))
    _ (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rwa [Finset.card_univ, Fintype.card_fin] at this

end MobilityMatters.Survey.Dispersion.CrashGridSqrt
