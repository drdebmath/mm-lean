module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.CompleteRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TgStepMod
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.CompleteRr
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs.CompleteRr

@[expose] public section

/-!
# Rows of `gathering-oblivious-graphs/complete_rr` (hub task #709)

| source | Lean name | status |
|---|---|---|
| [Cicerone2025Gathering] §3 p.4, Theorem 2 p.6 | `obligation_lb_Cicerone2025Gathering_complete_rr_0` | PROVED |
| [Cicerone2025Gathering] Theorem 2 (optimality row, same statement) | `obligation_optimal_time_complete_rr` | PROVED |

Both rows at `instances := Models.occClass_complete_rr` (index `⟨n, S⟩`, the 0/1 occupancy;
engine finding E6): for every occupancy `S` of `K_n` with at least two occupied nodes, no rule
gathers every placement of `S` under round robin without multiplicity detection.  An index with no
instance (`n < 3` or `|S| < 2`) is settled by the inhabitation guard of `MeetsOn`.

**Proof.**  Let `s = |S|`.  Every robot is shown the same view `V` (the occupancy read through a
frame; E4: the adversary picks the frame, which fixes the robot's node): as long as `s` nodes are
occupied, a frame `φ` with `occ ∘ φ = V` and `φ 0 = x` exists for every occupied `x`
(`frame_exists`), and the rule's single answer `r` to `V` is either `0` (stay), an occupied index
or an empty index.
* stay: `s` robots, one per node of `S`; nobody moves.
* empty node: `s` robots, one per node; the moving robot is alone, so it goes to an empty node and
  the occupancy is transported by a swap (`stB`).
* occupied node: `s + 1` robots, the extra one sharing a node; in the round-robin order every
  mover shares its node and goes to the next node of a cyclic list (`posC`), so the occupied set
  stays `S`.
In each case at least two nodes stay occupied forever.  Readings used: E3 (round robin, one cyclic
order), E4 (frames), E6 (occupancy classes).  Inhabited: `⟨3, {0, 1}⟩` (`inhabited3`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RowsCompleteRr

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Occupancy -/

/-- The capped occupancy of `x` under no multiplicity detection: `cap .none (ccount c x)` is `1` exactly when some robot `j` has `c j = x`, and `0` otherwise. Here `c : Fin k → Fin n` gives the positions of the `k` robots on `Fin n`. -/
theorem occ_eq {n k : ℕ} (c : Fin k → Fin n) (x : Fin n) :
    cap .none (ccount c x) = if ∃ j, c j = x then 1 else 0 := by
  show min (ccount c x) 1 = _
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have : 0 < ccount c x :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    omega
  · have : ccount c x = 0 := by
      unfold ccount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      exact h ⟨j, hj⟩
    simp [this]

/-- If the capped occupancy at `y` is `0`, then no robot is at `y`: for every `j : Fin k`, `c j ≠ y`. This is the contrapositive reading of `occ_eq`, with `c` and `y` implicit. -/
theorem occ_zero {n k : ℕ} {c : Fin k → Fin n} {y : Fin n} (h : cap .none (ccount c y) = 0) :
    ∀ j, c j ≠ y := by
  intro j hj
  rw [occ_eq, if_pos ⟨j, hj⟩] at h
  exact absurd h one_ne_zero

/-- If robot `j` is at `x` (`c j = x`), then the capped occupancy at `x` is `1`: with no multiplicity detection, one occupant already saturates the cap. The hypothesis `h` is the only input. -/
theorem occ_one {n k : ℕ} {c : Fin k → Fin n} {j : Fin k} {x : Fin n} (h : c j = x) :
    cap .none (ccount c x) = 1 := by
  rw [occ_eq, if_pos ⟨j, h⟩]

/-- An injective configuration with at least two robots (`2 ≤ k`) is not gathered: `Gathered c` would force `c 0 = c 1`, contradicting `hinj`. Used to rule out gathering in the empty-node case, where the configuration stays injective. -/
theorem inj_not_gathered {n k : ℕ} {c : Fin k → Fin n} (hinj : Function.Injective c)
    (hk : 2 ≤ k) : ¬ Gathered c := fun hg =>
  absurd (hinj (hg ⟨0, by omega⟩ ⟨1, hk⟩)) (by simp)

/-! ## The frames -/

/-- **A frame showing the view `V`** and sending the answer `r` to `y`. -/
theorem frame_exists {n : ℕ} (O : Fin n → ℕ) (o : Fin n) (Φ : Equiv.Perm (Fin n))
    (V : Fin n → ℕ) (hΦ : ∀ i, O (Φ i) = V i) (hV0 : V o = 1) (x y r : Fin n) (hx : O x = 1)
    (hy : (r = o ∧ y = x) ∨ (r ≠ o ∧ y ≠ x ∧ O y = V r)) :
    ∃ F : Equiv.Perm (Fin n), F o = x ∧ (∀ i, O (F i) = V i) ∧ F r = y := by
  obtain ⟨a, ha⟩ : ∃ a, Φ a = x := ⟨Φ.symm x, Φ.apply_symm_apply x⟩
  let φ : Equiv.Perm (Fin n) := (Equiv.swap o a).trans Φ
  have hφo : φ o = x := by
    show Φ (Equiv.swap o a o) = x
    rw [Equiv.swap_apply_left]
    exact ha
  have hVa : V a = 1 := by rw [← hΦ, ha]; exact hx
  have hφV : ∀ i, O (φ i) = V i := by
    intro i
    show O (Φ (Equiv.swap o a i)) = V i
    rw [hΦ, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hVa, hV0]
    · rw [h2, hVa, hV0]
    · rfl
  have hzy : O (φ r) = O y := by
    rcases hy with ⟨hr, hyx⟩ | ⟨-, -, hOy⟩
    · rw [hr, hφo, hyx]
    · rw [hφV, hOy]
  refine ⟨φ.trans (Equiv.swap (φ r) y), ?_, ?_, ?_⟩
  · show Equiv.swap (φ r) y (φ o) = x
    rw [hφo]
    rcases hy with ⟨hr, hyx⟩ | ⟨hr, hyx, -⟩
    · rw [hr, hφo, hyx, Equiv.swap_self, Equiv.refl_apply]
    · apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        apply hr
        apply φ.injective
        rw [hφo]
        exact h.symm
      · exact fun h => hyx h.symm
  · intro i
    show O (Equiv.swap (φ r) y (φ i)) = V i
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [← hzy, ← h1, hφV]
    · rw [hzy, ← h2, hφV]
    · exact hφV i
  · show Equiv.swap (φ r) y (φ r) = y
    exact Equiv.swap_apply_left _ _

/-! ## Executions -/

/-- An instance on `K_n`. -/
def mkI (n : ℕ) (hn : 3 ≤ n) (k : ℕ) (hk : 1 ≤ k) (st : Fin k → Fin n) : CInstance :=
  ⟨n, hn, k, hk, st⟩

/-- The robot of round `t` in the order `0, 1, …, k − 1`. -/
def actK (k : ℕ) (hk : 0 < k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

/-- The singleton schedule that activates only `actK k hk t` at round `t` is allowed by the `complete_rr` axes: it is sequential (each round activates exactly one robot) and round-robin in the cyclic order `0, 1, …, k − 1`, returning to each robot after `k` rounds. Requires `hk : 0 < k`. -/
theorem sched_ok {k : ℕ} (hk : 0 < k) :
    Models.axes_complete_rr.scheduler.allows Models.axes_complete_rr.order
      (fun t => ({actK k hk t} : Set (Fin k))) := by
  show IsSequential _ ∧ RoundRobin _
  refine ⟨⟨fun t => ⟨actK k hk t, rfl⟩, fun a t => ⟨a.val + k * t, ?_, ?_⟩⟩,
    ⟨Equiv.refl _, fun t j hj => ?_⟩⟩
  · nlinarith [a.isLt]
  · show a ∈ ({actK k hk (a.val + k * t)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    show a.val = (a.val + k * t) % k
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  · show ({actK k hk t} : Set (Fin k)) = {j}
    congr 1
    exact Fin.ext hj

/-- Builds a `CExecution` of the rule `u` on the instance `w` from explicit position data: `pos` starts at `w.start` (`h0`), each round `t` only robot `act t` may move (`hidle`), the schedule `fun t => {act t}` is allowed (`hs`), and the mover's next position is given by a frame `F` fixing `w.o` at `pos t (act t)` and sending the rule's answer on the view `cview .none (pos t) F` to `pos (t + 1) (act t)` (`hstep`). The resulting execution `e` satisfies `e.pos = pos`. -/
theorem exec_of {w : CInstance} {u : CRule} (pos : ℕ → Fin w.k → Fin w.n) (act : ℕ → Fin w.k)
    (hs : Models.axes_complete_rr.scheduler.allows Models.axes_complete_rr.order
      (fun t => ({act t} : Set (Fin w.k))))
    (h0 : pos 0 = w.start)
    (hstep : ∀ t, ∃ F : Equiv.Perm (Fin w.n), F w.o = pos t (act t) ∧
      pos (t + 1) (act t) = F (w.idx (u.move w.n (cview .none (pos t) F))))
    (hidle : ∀ t j, j ≠ act t → pos (t + 1) j = pos t j) :
    ∃ e : CExecution Models.axes_complete_rr w u, e.pos = pos := by
  classical
  refine ⟨{ pos := pos
            active := fun t => {act t}
            frame := fun t j => if j = act t then Classical.choose (hstep t)
              else Equiv.swap w.o (pos t j)
            frame_fix := ?_
            start := h0
            step_active := ?_
            step_idle := fun t j hj => hidle t j hj
            sched := hs }, rfl⟩
  · intro t j
    by_cases h : j = act t
    · subst h
      rw [if_pos rfl]
      exact (Classical.choose_spec (hstep t)).1
    · rw [if_neg h]
      exact Equiv.swap_apply_left _ _
  · intro t j hj
    have h : j = act t := hj
    subst h
    rw [if_pos rfl]
    exact (Classical.choose_spec (hstep t)).2

/-! ## The empty-node case: the occupancy moves by swaps -/

/-- The positions and the transported reference frame. -/
def stB {n s : ℕ} (e : Fin s → Fin n) (Φ0 : Equiv.Perm (Fin n)) (act : ℕ → Fin s) (r : Fin n) :
    ℕ → (Fin s → Fin n) × Equiv.Perm (Fin n)
  | 0 => (e, Φ0)
  | t + 1 =>
    ((Function.update (stB e Φ0 act r t).1 (act t) ((stB e Φ0 act r t).2 r)),
      (stB e Φ0 act r t).2.trans
        (Equiv.swap ((stB e Φ0 act r t).1 (act t)) ((stB e Φ0 act r t).2 r)))

/-- For an injective configuration `c` with `y` empty (`hemp : ∀ j, c j ≠ y`), updating robot `a` to `y` hits `Equiv.swap (c a) y v` exactly when `v` was already occupied, i.e. `(∃ j, Function.update c a y j = Equiv.swap (c a) y v) ↔ ∃ j, c j = v`. This is the range comparison behind the swap transport in `stB_inv`. -/
theorem swap_range {k n : ℕ} (c : Fin k → Fin n) (hinj : Function.Injective c) (a : Fin k)
    (y : Fin n) (hemp : ∀ j, c j ≠ y) (v : Fin n) :
    (∃ j, Function.update c a y j = Equiv.swap (c a) y v) ↔ ∃ j, c j = v := by
  have hyx : y ≠ c a := fun h => hemp a h.symm
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    exact ⟨fun _ => ⟨a, rfl⟩, fun _ => ⟨a, by simp⟩⟩
  · subst h2
    constructor
    · rintro ⟨j, hj⟩
      by_cases hja : j = a
      · subst hja
        rw [Function.update_self] at hj
        exact absurd hj hyx
      · rw [Function.update_of_ne hja] at hj
        exact absurd (hinj hj) hja
    · rintro ⟨j, hj⟩
      exact absurd hj (hemp j)
  · constructor
    · rintro ⟨j, hj⟩
      by_cases hja : j = a
      · subst hja
        rw [Function.update_self] at hj
        exact absurd hj.symm h2
      · rw [Function.update_of_ne hja] at hj
        exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      by_cases hja : j = a
      · subst hja
        exact absurd hj.symm h1
      · rw [Function.update_of_ne hja]
        exact hj

/-- The invariant of the swap-transported execution `stB e Φ0 act r`: at every round `t`, the positions `(stB e Φ0 act r t).1` remain injective and the capped occupancy read through the transported frame `(stB e Φ0 act r t).2` still gives the fixed view `V` (`h0` at `t = 0`, `hVr : V r = 0` saying the target index `r` is empty in `V`). The initial configuration `e` is injective (`he`). -/
theorem stB_inv {n s : ℕ} (e : Fin s → Fin n) (Φ0 : Equiv.Perm (Fin n)) (act : ℕ → Fin s)
    (r : Fin n) (V : Fin n → ℕ) (he : Function.Injective e)
    (h0 : ∀ i, cap .none (ccount e (Φ0 i)) = V i) (hVr : V r = 0) (t : ℕ) :
    Function.Injective (stB e Φ0 act r t).1 ∧
      ∀ i, cap .none (ccount (stB e Φ0 act r t).1 ((stB e Φ0 act r t).2 i)) = V i := by
  induction t with
  | zero => exact ⟨he, h0⟩
  | succ t ih =>
    show Function.Injective (Function.update (stB e Φ0 act r t).1 (act t)
        ((stB e Φ0 act r t).2 r)) ∧
      ∀ i, cap .none (ccount (Function.update (stB e Φ0 act r t).1 (act t)
        ((stB e Φ0 act r t).2 r)) (Equiv.swap ((stB e Φ0 act r t).1 (act t))
          ((stB e Φ0 act r t).2 r) ((stB e Φ0 act r t).2 i))) = V i
    generalize stB e Φ0 act r t = p at ih ⊢
    obtain ⟨c, Φ⟩ := p
    obtain ⟨hinj, hΦ⟩ := ih
    simp only at hinj hΦ ⊢
    have hemp : ∀ j, c j ≠ Φ r := occ_zero (by rw [hΦ r]; exact hVr)
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rcases eq_or_ne i (act t) with rfl | hi <;> rcases eq_or_ne j (act t) with h | hj
      · rw [h]
      · rw [Function.update_self, Function.update_of_ne hj] at hij
        exact absurd hij.symm (hemp j)
      · subst h
        rw [Function.update_self, Function.update_of_ne hi] at hij
        exact absurd hij (hemp i)
      · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
        exact hinj hij
    · rw [← hΦ i, occ_eq, occ_eq]
      exact if_congr (swap_range c hinj (act t) (Φ r) hemp (Φ i)) rfl rfl

/-! ## The occupied-node case: a cyclic list with one shared node -/

/-- One step of the division algorithm for `t` modulo `K` (`0 < K`): either `t % K + 1 < K`, in which case the residue increments and the quotient is unchanged, or `t % K + 1 = K`, in which case the residue wraps to `0` and the quotient increments by `1`. -/
theorem step_mod (K t : ℕ) (hK : 0 < K) :
    (t % K + 1 < K ∧ (t + 1) % K = t % K + 1 ∧ (t + 1) / K = t / K) ∨
      (t % K + 1 = K ∧ (t + 1) % K = 0 ∧ (t + 1) / K = t / K + 1) := by
  exact Shared.nat_step_mod K t hK

/-- Successor step in a modulus `s ≥ 2`: `(M + 1) % s ≠ M % s`. With only one residue class (`s = 1`) this would fail, hence the hypothesis `hs : 2 ≤ s`. -/
theorem succ_mod_ne (M s : ℕ) (hs : 2 ≤ s) : (M + 1) % s ≠ M % s := by
  rcases step_mod s M (by omega) with ⟨-, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega

/-- The list index of robot `j` at round `t` (`s + 1` robots). -/
def ixC (s t j : ℕ) : ℕ := t / (s + 1) + j + (if j < t % (s + 1) then 1 else 0)

/-- One round of the cyclic list index `ixC s t j` (for `j < s + 1`): `ixC s (t + 1) j` is `ixC s t j + 1` exactly when `j` is the robot activated at round `t` (`j = t % (s + 1)`), and is unchanged otherwise. -/
theorem ixC_step (s t j : ℕ) (hj : j < s + 1) :
    ixC s (t + 1) j = ixC s t j + (if j = t % (s + 1) then 1 else 0) := by
  unfold ixC
  rcases step_mod (s + 1) t (Nat.succ_pos s) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    (rw [h2, h3]; split_ifs <;> omega)

/-- Between `N` and `N + s` there is a number `c` with residue `i` modulo `s`: `N < c`, `c ≤ N + s` and `c % s = i`, given `hs : 0 < s` and `hi : i < s`. This supplies the hitting index used by `ix_hit`. -/
theorem exists_c (s N i : ℕ) (hs : 0 < s) (hi : i < s) :
    ∃ c, N < c ∧ c ≤ N + s ∧ c % s = i := by
  have hN := Nat.mod_add_div N s
  have hρ := Nat.mod_lt N hs
  by_cases h : N % s < i
  · refine ⟨i + s * (N / s), by omega, by omega, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · refine ⟨i + s * (N / s + 1), ?_, ?_, ?_⟩
    · rw [Nat.mul_add, Nat.mul_one]; omega
    · rw [Nat.mul_add, Nat.mul_one]; omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem ix_hit (s N a i : ℕ) (hs : 0 < s) (hi : i < s) (ha : a < s + 1) :
    ∃ j, j < s + 1 ∧ (N + j + (if j < a then 1 else 0)) % s = i := by
  obtain ⟨c, h1, h2, h3⟩ := exists_c s N i hs hi
  by_cases hca : c - N - 1 < a
  · refine ⟨c - N - 1, by omega, ?_⟩
    rw [if_pos hca, ← h3]
    congr 1
    omega
  · refine ⟨c - N, by omega, ?_⟩
    rw [if_neg (by omega), ← h3]
    congr 1
    omega

/-- The positions: robot `j` on the node `e (ixC s t j mod s)`. -/
def posC {n s : ℕ} (e : Fin s → Fin n) (hs : 0 < s) (t : ℕ) (j : Fin (s + 1)) : Fin n :=
  e ⟨ixC s t j.val % s, Nat.mod_lt _ hs⟩

theorem posC_range {n s : ℕ} (e : Fin s → Fin n) (hs : 0 < s) (t : ℕ) (x : Fin n) :
    (∃ j, posC e hs t j = x) ↔ ∃ i, e i = x := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj, hjv⟩ := ix_hit s (t / (s + 1)) (t % (s + 1)) i.val hs i.isLt
      (Nat.mod_lt _ (Nat.succ_pos s))
    exact ⟨⟨j, hj⟩, congrArg e (Fin.ext hjv)⟩

theorem posC_idle {n s : ℕ} (e : Fin s → Fin n) (hs : 0 < s) (t : ℕ) (j : Fin (s + 1))
    (hj : j ≠ actK (s + 1) (Nat.succ_pos s) t) : posC e hs (t + 1) j = posC e hs t j := by
  have h' : j.val ≠ t % (s + 1) := fun h => hj (Fin.ext h)
  unfold posC
  simp only [ixC_step s t j.val j.isLt, if_neg h', add_zero]

theorem posC_move_ne {n s : ℕ} (e : Fin s → Fin n) (hs : 0 < s) (he : Function.Injective e)
    (hs2 : 2 ≤ s) (t : ℕ) :
    posC e hs (t + 1) (actK (s + 1) (Nat.succ_pos s) t) ≠
      posC e hs t (actK (s + 1) (Nat.succ_pos s) t) := by
  intro h
  have h' : ixC s (t + 1) (actK (s + 1) (Nat.succ_pos s) t).val % s =
      ixC s t (actK (s + 1) (Nat.succ_pos s) t).val % s := congrArg Fin.val (he h)
  rw [ixC_step s t _ (actK (s + 1) (Nat.succ_pos s) t).isLt,
    if_pos (show (actK (s + 1) (Nat.succ_pos s) t).val = t % (s + 1) from rfl)] at h'
  exact succ_mod_ne _ s hs2 h'

/-! ## Every occupancy -/

/-- **[Cicerone2025Gathering] Theorem 2 on one occupancy**: some placement of `S` is not gathered
by the rule. -/
theorem no_rule (u : CRule) (n : ℕ) (hn : 3 ≤ n) (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    ∃ w : CInstance, Models.occClass_complete_rr ⟨n, S⟩ w ∧
      ¬ cSolves Models.axes_complete_rr u w := by
  obtain ⟨s, e, he, hs2, hrange⟩ : ∃ s, ∃ e : Fin s → Fin n, Function.Injective e ∧ 2 ≤ s ∧
      ∀ x, (∃ i, e i = x) ↔ x ∈ S :=
    ⟨S.card, fun i => (S.equivFin.symm i).val,
      fun a b h => S.equivFin.symm.injective (Subtype.ext h), hS,
      fun x => ⟨by rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2,
        fun hx => ⟨S.equivFin ⟨x, hx⟩, by simp⟩⟩⟩
  have hs : 0 < s := by omega
  have hs1 : 1 ≤ s := by omega
  let o : Fin n := ⟨0, by omega⟩
  let x0 : Fin n := e ⟨0, hs⟩
  have hx0 : x0 ∈ S := (hrange x0).1 ⟨_, rfl⟩
  let Φ0 : Equiv.Perm (Fin n) := Equiv.swap o x0
  let OS : Fin n → ℕ := fun x => if x ∈ S then 1 else 0
  let V : Fin n → ℕ := fun i => OS (Φ0 i)
  have hV0 : V o = 1 := by
    show (if Equiv.swap o x0 o ∈ S then 1 else 0) = 1
    rw [Equiv.swap_apply_left, if_pos hx0]
  let r : Fin n := ⟨u.move n V % n, Nat.mod_lt _ (by omega)⟩
  have hocc : ∀ {k : ℕ} (c : Fin k → Fin n), (∀ x, (∃ j, c j = x) ↔ x ∈ S) →
      ∀ x, cap .none (ccount c x) = OS x := by
    intro k c hc x
    rw [occ_eq]
    by_cases hx : x ∈ S
    · rw [if_pos ((hc x).2 hx)]
      exact (if_pos hx).symm
    · rw [if_neg (fun h => hx ((hc x).1 h))]
      exact (if_neg hx).symm
  have hng : ∀ {k : ℕ} (c : Fin k → Fin n), (∀ x, (∃ j, c j = x) ↔ x ∈ S) → ¬ Gathered c := by
    intro k c hc hg
    obtain ⟨j0, hj0⟩ := (hc (e ⟨0, hs⟩)).2 ((hrange _).1 ⟨_, rfl⟩)
    obtain ⟨j1, hj1⟩ := (hc (e ⟨1, by omega⟩)).2 ((hrange _).1 ⟨_, rfl⟩)
    have := he (hj0.symm.trans ((hg j0 j1).trans hj1))
    simp at this
  have hcls : ∀ {k : ℕ} (hk : 1 ≤ k) (st : Fin k → Fin n), (∀ x, (∃ j, st j = x) ↔ x ∈ S) →
      Models.occClass_complete_rr ⟨n, S⟩ (mkI n hn k hk st) := by
    intro k hk st hst
    refine ⟨hS, rfl, Finset.ext fun x => ?_⟩
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, -, hj⟩
      exact (hst x).1 ⟨j, hj⟩
    · intro hx
      obtain ⟨j, hj⟩ := (hst x).2 hx
      exact ⟨j, Finset.mem_univ _, hj⟩
  by_cases hro : r = o
  · -- the rule stays: one robot per node of `S`, nobody moves
    have hstep : ∀ t, ∃ F : Equiv.Perm (Fin n), F o = e (actK s hs t) ∧
        e (actK s hs t) = F ⟨u.move n (cview .none e F) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro t
      obtain ⟨F, hFo, hFV, hFr⟩ := frame_exists (fun x => cap .none (ccount e x)) o Φ0 V
        (fun i => hocc e hrange _) hV0 (e (actK s hs t)) (e (actK s hs t)) r (occ_one rfl)
        (Or.inl ⟨hro, rfl⟩)
      refine ⟨F, hFo, ?_⟩
      rw [show cview .none e F = V from funext fun z => hFV z]
      exact hFr.symm
    refine ⟨mkI n hn s hs1 e, hcls hs1 e hrange, fun hsol => ?_⟩
    obtain ⟨ex, hex⟩ := exec_of (w := mkI n hn s hs1 e) (u := u) (fun _ => e) (actK s hs)
      (sched_ok hs) rfl hstep (fun _ _ _ => rfl)
    exact not_gathers_of_forall (fun t => by rw [hex]; exact hng e hrange) (hsol.2 ex)
  by_cases hV : V r = 0
  · -- the rule goes to an empty node: one robot per node, the occupancy moves by swaps
    let act := actK s hs
    have hinv := stB_inv e Φ0 act r V he (fun i => hocc e hrange _) hV
    have hstep : ∀ t, ∃ F : Equiv.Perm (Fin n), F o = (stB e Φ0 act r t).1 (act t) ∧
        (stB e Φ0 act r (t + 1)).1 (act t) =
          F ⟨u.move n (cview .none (stB e Φ0 act r t).1 F) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro t
      obtain ⟨hinj, hΦ⟩ := hinv t
      have hemp : ∀ j, (stB e Φ0 act r t).1 j ≠ (stB e Φ0 act r t).2 r :=
        occ_zero (by rw [hΦ r]; exact hV)
      obtain ⟨F, hFo, hFV, hFr⟩ := frame_exists
        (fun x => cap .none (ccount (stB e Φ0 act r t).1 x)) o (stB e Φ0 act r t).2 V hΦ hV0
        ((stB e Φ0 act r t).1 (act t)) ((stB e Φ0 act r t).2 r) r (occ_one rfl)
        (Or.inr ⟨hro, fun h => hemp _ h.symm, hΦ r⟩)
      refine ⟨F, hFo, ?_⟩
      rw [show cview .none (stB e Φ0 act r t).1 F = V from funext fun z => hFV z]
      show Function.update _ (act t) _ (act t) = _
      rw [Function.update_self]
      exact hFr.symm
    refine ⟨mkI n hn s hs1 e, hcls hs1 e hrange, fun hsol => ?_⟩
    obtain ⟨ex, hex⟩ := exec_of (w := mkI n hn s hs1 e) (u := u)
      (fun t => (stB e Φ0 act r t).1) act (sched_ok hs) rfl hstep
      (fun t j hj => Function.update_of_ne hj _ _)
    exact not_gathers_of_forall (fun t => by rw [hex]; exact inj_not_gathered (hinv t).1 hs2)
      (hsol.2 ex)
  · -- the rule goes to an occupied node: `s + 1` robots on a cyclic list
    have hV1 : V r = 1 := by
      have h01 : V r = 0 ∨ V r = 1 := by
        show (if Φ0 r ∈ S then 1 else 0) = 0 ∨ (if Φ0 r ∈ S then 1 else 0) = 1
        split_ifs <;> simp
      omega
    have hrC : ∀ t x, (∃ j, posC e hs t j = x) ↔ x ∈ S := fun t x =>
      (posC_range e hs t x).trans (hrange x)
    let act := actK (s + 1) (Nat.succ_pos s)
    have hstep : ∀ t, ∃ F : Equiv.Perm (Fin n), F o = posC e hs t (act t) ∧
        posC e hs (t + 1) (act t) =
          F ⟨u.move n (cview .none (posC e hs t) F) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro t
      have hyS : cap .none (ccount (posC e hs t) (posC e hs (t + 1) (act t))) = V r := by
        rw [hocc _ (hrC t), hV1]
        exact if_pos ((hrC (t + 1) _).1 ⟨_, rfl⟩)
      obtain ⟨F, hFo, hFV, hFr⟩ := frame_exists (fun x => cap .none (ccount (posC e hs t) x)) o
        Φ0 V (fun i => hocc _ (hrC t) _) hV0 (posC e hs t (act t)) (posC e hs (t + 1) (act t)) r
        (occ_one rfl) (Or.inr ⟨hro, posC_move_ne e hs he hs2 t, hyS⟩)
      refine ⟨F, hFo, ?_⟩
      rw [show cview .none (posC e hs t) F = V from funext fun z => hFV z]
      exact hFr.symm
    refine ⟨mkI n hn (s + 1) (by omega) (posC e hs 0), hcls (by omega) _ (hrC 0),
      fun hsol => ?_⟩
    obtain ⟨ex, hex⟩ := exec_of (w := mkI n hn (s + 1) (by omega) (posC e hs 0)) (u := u)
      (fun t => posC e hs t) act (sched_ok (Nat.succ_pos s)) rfl hstep
      (fun t j hj => posC_idle e hs t j hj)
    exact not_gathers_of_forall (fun t => by rw [hex]; exact hng _ (hrC t)) (hsol.2 ex)

/-! ## The rows -/

/-- **[Cicerone2025Gathering] Theorem 2**: no occupancy of `K_n` with at least two occupied
nodes is gatherable under round robin without multiplicity detection. -/
theorem obligation_lb_Cicerone2025Gathering_complete_rr_0 :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2025Gathering_complete_rr_0
      Models.model_complete_rr Models.model_complete_rr_assumptions
      Models.occClass_complete_rr := by
  rintro ⟨n, S⟩
  refine QuestionOnT.of_forall fun u C hin => ?_
  obtain ⟨w0, -, hS, hn0, -⟩ := hin
  have hn : 3 ≤ n := by
    have := w0.three_le
    rw [hn0] at this
    exact this
  obtain ⟨w, hw, hns⟩ := no_rule u n hn S hS
  exact ⟨w, ⟨trivial, trivial⟩, hw, hns⟩

/-- **The optimality row**: the same statement (audit #266). -/
theorem obligation_optimal_time_complete_rr :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_complete_rr
      Models.model_complete_rr Models.model_complete_rr_assumptions
      Models.occClass_complete_rr :=
  fun i => obligation_lb_Cicerone2025Gathering_complete_rr_0 i

/-- The class is inhabited: `K₃`, two robots on nodes `0, 1`. -/
theorem inhabited3 :
    Models.occClass_complete_rr ⟨3, {0, 1}⟩ (mkI 3 le_rfl 2 (by norm_num) ![0, 1]) :=
  ⟨by decide, rfl, by decide⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RowsCompleteRr
