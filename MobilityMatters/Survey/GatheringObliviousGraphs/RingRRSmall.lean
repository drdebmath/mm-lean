module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRV1

@[expose] public section

/-!
# GATHERRING, part 6: the rings of three, four and five nodes (12 Nov 2026)

[Navarra2025Oblivious] Theorem V.1 on the small rings.  Parts 4–5 prove the rings of at least six
nodes; here the rest of the class:

* **the 4-ring** with the start `p` (two robots' nodes opposite): on four nodes the view of `p` is
  symmetric (`2 = −2`), so the first activated robot steps to either middle node and every other
  robot follows within the epoch (`four_p`) — the source's task T5 with the gathering node chosen
  by the first mover;
* **the 5-ring** with two holes of one node and single robots on the pair (the pair merges into
  the shape `p`, `five_pair`), and with four single robots (task T2, then the pair, `five_four`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRSmall

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCyc
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRRule
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRGather

/-! ## 1. The rule on the 4-ring -/

/-- On the 4-ring, when the node at distance `1` in direction `s` is occupied (`true`) and the
node at distance `2` in direction `s` has occupancy `cc`, `grMove n (W s true cc)` steps
`toward s`. -/
theorem rule4_b (n : ℕ) (hn : n = 4) (s cc : Bool) : grMove n (W s true cc) = toward s := by
  subst hn
  cases s <;> cases cc <;> unfold grMove <;> dsimp only
  · rw [if_neg (by unfold O1A occV W sign; decide), if_pos (by unfold O2A occV W sign; decide),
      if_neg (by unfold occV W sign; decide)]; rfl
  · rw [if_neg (by unfold O1A occV W sign; decide), if_neg (by unfold O2A occV W sign; decide),
      if_pos (by unfold O3A occV W sign; decide), if_neg (by unfold occV W sign; decide),
      if_pos (by unfold occV W sign; decide)]; rfl
  · rw [if_neg (by unfold O1A occV W sign; decide), if_pos (by unfold O2A occV W sign; decide),
      if_pos (by unfold occV W sign; decide)]; rfl
  · rw [if_neg (by unfold O1A occV W sign; decide), if_neg (by unfold O2A occV W sign; decide),
      if_pos (by unfold O3A occV W sign; decide), if_pos (by unfold occV W sign; decide)]; rfl

/-- On the 4-ring, when neither the node at distance `1` nor the node at distance `2` in
direction `s` is occupied (`W s false false`), `grMove n` stays. -/
theorem rule4_alone (n : ℕ) (hn : n = 4) (s : Bool) : grMove n (W s false false) = .stay := by
  subst hn
  cases s <;> unfold grMove <;> dsimp only <;>
    rw [if_pos (by unfold O1A occV W sign; decide)]

/-- On the 4-ring, when the node at distance `1` in direction `s` is unoccupied but the node at
distance `2` in direction `s` is occupied (`W s false true`), `grMove n` does not stay. -/
theorem rule4_p (n : ℕ) (hn : n = 4) (s : Bool) : grMove n (W s false true) ≠ .stay := by
  subst hn
  cases s <;> unfold grMove <;> dsimp only <;>
    rw [if_neg (by unfold O1A occV W sign; decide), if_neg (by unfold O2A occV W sign; decide),
      if_neg (by unfold O3A occV W sign; decide), if_pos (by unfold PA occV W sign; decide)] <;>
    split_ifs <;> simp

/-- **The final step, with the gathering node occupied** (any `n`): a robot on `g ∓ 1` steps onto
`g`. -/
theorem final_stepB {n k : ℕ} (mv : (ZMod n → ℕ) → Move)
    (hr : ∀ s cc : Bool, mv (W s true cc) = toward s)
    (c : Fin k → ZMod n) (g : ZMod n) (hc : ∀ l, c l = g - 1 ∨ c l = g ∨ c l = g + 1)
    (j : Fin k) (o : Bool) (hj : c j = g - 1 ∨ c j = g + 1) (hocc : ∃ l, c l = g) :
    c j + sign o * (mv (view .none c (c j) o)).delta = g := by
  have hb : decide (∃ l, c l = g) = true := decide_eq_true hocc
  rcases hj with hj | hj
  · rw [hj, view_left c g hc o ⟨j, hj⟩, hb, hr o _, toward_delta, sign_mul_self]; ring
  · rw [hj, view_right c g hc o ⟨j, hj⟩, hb, hr (!o) _, toward_delta, sign_not, mul_neg,
      sign_mul_self]; ring

/-! ## 2. The 4-ring from the start `p` -/

section four

variable {axes : GatherAxes} {w : RingInstance} {a : RingProgram} (e : Execution axes w a)
  (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active) (halg : a.move = grMove)

include hm hRR halg in
/-- **The 4-ring from `p`**: every robot on `g − 1` or `g + 1`, both occupied; within one epoch
every robot is on the node the first activated robot steps to, for good. -/
theorem four_p (h4 : w.n = 4) (t0 : ℕ) (g : ZMod w.n)
    (hloc : ∀ j, e.pos t0 j = g - 1 ∨ e.pos t0 j = g + 1)
    (hl : ∃ j, e.pos t0 j = g - 1) (hrr : ∃ j, e.pos t0 j = g + 1) :
    ∃ m, ∀ t, t0 + a.robots ≤ t → ∀ j, e.pos t j = m := by
  have hk : 0 < a.robots := by obtain ⟨j, -⟩ := hl; exact Fin.pos j
  set k := a.robots with hkdef
  obtain ⟨π, hπ⟩ := hRR
  have c4 : ((4 : ℕ) : ZMod w.n) = 0 := by rw [ZMod.natCast_eq_zero_iff, h4]
  push_cast at c4
  have hrB : ∀ s cc : Bool, a.move w.n (W s true cc) = toward s := fun s cc => by
    rw [halg]; exact rule4_b w.n h4 s cc
  let τ : Fin k → ℕ := fun j => t0 + ((π.symm j).val + k - t0 % k) % k
  have hτ_lo : ∀ j, t0 ≤ τ j := fun j => Nat.le_add_right _ _
  have hτ_hi : ∀ j, τ j < t0 + k := fun j => by
    have := Nat.mod_lt ((π.symm j).val + k - t0 % k) hk
    show t0 + _ < t0 + k; omega
  have hτ_act : ∀ j, e.active (τ j) = {j} := fun j => by
    rw [hπ (τ j) (π.symm j) (window_hit (π.symm j).isLt), Equiv.apply_symm_apply]
  have hτ_uniq : ∀ t j, t0 ≤ t → t < t0 + k → j ∈ e.active t → t = τ j := fun t j h1 h2 hj => by
    rw [hπ t ⟨t % k, Nat.mod_lt _ hk⟩ rfl, Set.mem_singleton_iff] at hj
    have hv : (π.symm j).val = t % k := by rw [hj, Equiv.symm_apply_apply]
    apply window_unique hk h1 h2 (hτ_lo j) (hτ_hi j)
    rw [show τ j % k = (π.symm j).val from window_hit (π.symm j).isLt, hv]
  have hstep : ∀ t j, j ∈ e.active t → e.pos (t + 1) j =
      e.pos t j + sign (e.orient t j) * (a.move w.n (view .none (e.pos t) (e.pos t j)
        (e.orient t j))).delta := fun t j hj => by
    have := e.step_active t j hj
    unfold dest at this; rw [hm] at this; exact this
  -- the first mover
  set ρ := π ⟨t0 % k, Nat.mod_lt _ hk⟩ with hρdef
  have hρ : e.active t0 = {ρ} := hπ t0 _ rfl
  have hτρ : τ ρ = t0 := (hτ_uniq t0 ρ le_rfl (by omega) (by rw [hρ]; rfl)).symm
  -- every robot is on `g − 1` or `g + 1`, seen as the three nodes around `g`
  have hc0 : ∀ l, e.pos t0 l = g - 1 ∨ e.pos t0 l = g ∨ e.pos t0 l = g + 1 := fun l => by
    rcases hloc l with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hgE : ¬ ∃ l, e.pos t0 l = g := by
    rintro ⟨l, hl'⟩
    rcases hloc l with h | h
    · have : (1 : ZMod w.n) = 0 := by linear_combination h - hl'
      exact (RingRRV1.cne (n := w.n) (d := 1) (by norm_num) (by omega)) (by exact_mod_cast this)
    · have : (1 : ZMod w.n) = 0 := by linear_combination hl' - h
      exact (RingRRV1.cne (n := w.n) (d := 1) (by norm_num) (by omega)) (by exact_mod_cast this)
  have hmove : ∃ m, e.pos (t0 + 1) ρ = m ∧ (m - 1 = g - 1 ∧ m + 1 = g + 1 ∨
      m - 1 = g + 1 ∧ m + 1 = g - 1) := by
    refine ⟨_, rfl, ?_⟩
    rw [hstep t0 ρ (by rw [hρ]; rfl)]
    have hne : ∀ v : ZMod w.n → ℕ, v = W (e.orient t0 ρ) false true ∨
        v = W (!e.orient t0 ρ) false true → Move.delta (n := w.n) (a.move w.n v) = 1 ∨
          Move.delta (n := w.n) (a.move w.n v) = -1 := by
      rintro v (rfl | rfl) <;> rw [halg] <;>
        [have := rule4_p w.n h4 (e.orient t0 ρ); have := rule4_p w.n h4 (!e.orient t0 ρ)] <;>
        revert this <;> cases grMove w.n _ <;> simp [Move.delta]
    have hv : view .none (e.pos t0) (e.pos t0 ρ) (e.orient t0 ρ) = W (e.orient t0 ρ) false true ∨
        view .none (e.pos t0) (e.pos t0 ρ) (e.orient t0 ρ) = W (!e.orient t0 ρ) false true := by
      rcases hloc ρ with h | h
      · left; rw [h, view_left _ g hc0 _ ⟨ρ, h⟩]
        simp only [decide_eq_false hgE, decide_eq_true hrr]
      · right; rw [h, view_right _ g hc0 _ ⟨ρ, h⟩]
        simp only [decide_eq_false hgE, decide_eq_true hl]
    have hs : sign (e.orient t0 ρ) = (1 : ZMod w.n) ∨ sign (e.orient t0 ρ) = (-1 : ZMod w.n) := by
      cases e.orient t0 ρ <;> simp [sign]
    rcases hne _ hv with hd | hd <;> rw [hd] <;> rcases hs with hs | hs <;> rw [hs] <;>
      rcases hloc ρ with h | h <;> rw [h]
    all_goals first
      | (left; constructor <;> first | ring1 | linear_combination c4 |
          linear_combination (-1 : ZMod w.n) * c4)
      | (right; constructor <;> first | ring1 | linear_combination c4 |
          linear_combination (-1 : ZMod w.n) * c4)
  obtain ⟨m, hm1, hmg⟩ := hmove
  have hloc' : ∀ j, e.pos t0 j = m - 1 ∨ e.pos t0 j = m + 1 := fun j => by
    rcases hmg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hloc j
    · exact (hloc j).symm
  -- the window
  have inv : ∀ t, t0 + 1 ≤ t → t ≤ t0 + k → ∀ j, e.pos t j = if τ j < t then m else e.pos t0 j := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _ j
      by_cases hj : j = ρ
      · rw [hj, if_pos (by omega), hm1]
      · have hne : τ j ≠ t0 := fun h => hj (by
          have := hτ_act j; rw [h, hρ] at this
          exact (Set.singleton_eq_singleton_iff.1 this).symm)
        have := hτ_lo j
        rw [if_neg (by omega), e.step_idle t0 j (by rw [hρ]; exact hj)]
    | succ t ht0 ih =>
      intro htk
      have ih' := ih (by omega)
      have hc : ∀ l, e.pos t l = m - 1 ∨ e.pos t l = m ∨ e.pos t l = m + 1 := fun l => by
        rw [ih' l]; split_ifs
        · right; left; rfl
        · rcases hloc' l with h | h
          · left; exact h
          · right; right; exact h
      intro j
      by_cases hj : j ∈ e.active t
      · have htj := hτ_uniq t j (by omega) (by omega) hj
        have hpj : e.pos t j = e.pos t0 j := by rw [ih' j, if_neg (by omega)]
        rw [hstep t j hj, if_pos (by omega)]
        exact final_stepB _ hrB _ m hc j _ (by rw [hpj]; exact hloc' j)
          ⟨ρ, by rw [ih' ρ, if_pos (by omega)]⟩
      · rw [e.step_idle t j hj, ih' j]
        have : τ j ≠ t := fun h => hj (by rw [← h, hτ_act j]; rfl)
        by_cases h1 : τ j < t
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
  refine ⟨m, ?_⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro j; rw [inv (t0 + k) (by omega) le_rfl j, if_pos (hτ_hi j)]
  | succ t _ ih =>
    intro j
    by_cases hj : j ∈ e.active t
    · rw [hstep t j hj, ih j, view_alone (e.pos t) m ih j, halg, rule4_alone w.n h4]
      simp [Move.delta]
    · rw [e.step_idle t j hj, ih j]

end four

/-! ## 3. The rule on the 5-ring: task T2 with a hole of one node -/

open RingRRCheck in
/-- **GATHERRING answers as `HoleRule` asks on the 5-ring** (the island of four nodes and the hole
of one: the inner robots step toward the hole the shorter way, the ends stay). -/
theorem holeRule_five (n : ℕ) (hn5 : n = 5) {k : ℕ} (c : Fin k → ZMod n) (b₀ : ZMod n)
    (D : Fin k → ℤ) (l r : ℤ) (hD : ∀ j, c j = b₀ + (D j : ZMod n))
    (hIs : RingRRIsland.IslI D l r) (hl3 : l + 3 ≤ r) (h2 : r - l + 2 ≤ (n : ℤ))
    (j : Fin k) (o : Bool) :
    ∃ δ, RingRRSplit.dirOK l r (D j) δ ∧
      c j + sign o * (grMove n (view .none c (c j) o)).delta = b₀ + ((D j + δ : ℤ) : ZMod n) := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨nO1, nO2, nO3, nP, hchar0, hnb⟩ := island_facts c b₀ D l r hD hIs hl3 h2
  set H : ℤ := n - (r - l + 1) with hHdef
  have hchar : ∀ y len, HoleA (OccC c) y len ↔ (y = b₀ + ((r + 1 : ℤ) : ZMod n) ∧ len = H.toNat) :=
    fun y len => by rw [hchar0]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  obtain ⟨hOne, hTwo, hNo⟩ := one_char (OccC c) hchar
  obtain ⟨Ap, Am⟩ := hnb j
  have hmj := hIs.mem j
  have hcj := hD j
  obtain ⟨spT, spF, smT, smF⟩ := sign_pm (c j)
  have hB := frame_hole_island c b₀ l r (D j) H hHdef hmj.1 hmj.2 (by omega)
    (fun y len => by rw [hchar0]) o (fun xv len => n + 1 < 2 * xv + len)
  rw [← hcj] at hB
  unfold grMove
  dsimp only
  rw [occV_view, if_neg (by rw [o1_iff]; exact nO1), if_neg (by rw [o2_iff]; exact nO2),
    if_neg (by rw [o3_iff]; exact nO3), if_neg (by rw [p_iff]; exact nP),
    if_neg (by rw [twoHoles_iff]; exact hTwo _),
    if_neg (by rw [oneHole_iff, hOne]; omega),
    if_pos (Or.inr (by rw [oneHole_iff, hOne]; omega))]
  unfold mT2
  dsimp only
  have h6 : ¬ (n = 6 ∧ OneHoleA (fun z => OccC c (c j + sign o * z)) fun l => l = 1) := by
    rintro ⟨h6, -⟩; omega
  by_cases hin : l < D j ∧ D j < r
  · have hboth : OccC c (c j + sign o * 1) ∧ OccC c (c j + sign o * -1) := by
      cases o
      · rw [spF, smF]; exact ⟨Am.2 (by omega), Ap.2 (by omega)⟩
      · rw [spT, smT]; exact ⟨Ap.2 (by omega), Am.2 (by omega)⟩
    rw [if_pos hboth, if_neg (by rw [noHole_iff]; exact hNo), if_neg h6]
    by_cases hb : ∃ x len, HoleA (fun z => OccC c (c j + sign o * z)) x len ∧
        n + 1 < 2 * x.val + len
    · rw [if_pos hb]
      have hb' := hB.1 hb
      cases o
      · change n + 1 < 2 * (D j - l + 1).toNat + H.toNat at hb'
        refine ⟨1, Or.inr ⟨hin.1, hin.2, fun h => by omega, fun _ => rfl, Or.inl rfl⟩, ?_⟩
        rw [hcj]; simp [sign, Move.delta]; ring
      · change n + 1 < 2 * (r + 1 - D j).toNat + H.toNat at hb'
        refine ⟨-1, Or.inr ⟨hin.1, hin.2, fun _ => rfl, fun h => by omega, Or.inr rfl⟩, ?_⟩
        rw [hcj]; simp [sign, Move.delta]; ring
    · rw [if_neg hb]
      have hb' : ¬ _ := fun h => hb (hB.2 h)
      cases o
      · change ¬ (n + 1 < 2 * (D j - l + 1).toNat + H.toNat) at hb'
        refine ⟨-1, Or.inr ⟨hin.1, hin.2, fun _ => rfl, fun h => by omega, Or.inr rfl⟩, ?_⟩
        rw [hcj]; simp [sign, Move.delta]; ring
      · change ¬ (n + 1 < 2 * (r + 1 - D j).toNat + H.toNat) at hb'
        refine ⟨1, Or.inr ⟨hin.1, hin.2, fun h => by omega, fun _ => rfl, Or.inl rfl⟩, ?_⟩
        rw [hcj]; simp [sign, Move.delta]; ring
  · clear hB
    have hnot : ¬ (OccC c (c j + sign o * 1) ∧ OccC c (c j + sign o * -1)) := by
      cases o
      · rw [spF, smF]; rintro ⟨h1, h3⟩; have := Am.1 h1; have := Ap.1 h3; omega
      · rw [spT, smT]; rintro ⟨h1, h3⟩; have := Ap.1 h1; have := Am.1 h3; omega
    rw [if_neg hnot]
    refine ⟨0, Or.inl ⟨by omega, rfl⟩, ?_⟩
    rw [hcj]; simp [Move.delta]

/-- **Two occupied nodes of the 5-ring that are not neighbours are the shape `p`.** -/
theorem pa_five {n : ℕ} (hn5 : n = 5) (O : ZMod n → Prop) (u v : ZMod n) (huv : u ≠ v)
    (h1 : v - u ≠ 1) (h2 : u - v ≠ 1) (hO : ∀ y, O y ↔ y = u ∨ y = v) : PA O := by
  haveI : NeZero n := ⟨by omega⟩
  have c5 : ((5 : ℕ) : ZMod n) = 0 := by rw [ZMod.natCast_eq_zero_iff, hn5]
  push_cast at c5
  have hv := ZMod.val_lt (v - u)
  have hval : ((v - u).val : ZMod n) = v - u := ZMod.natCast_zmod_val _
  have hcases : (v - u).val = 2 ∨ (v - u).val = 3 := by
    have h0 : (v - u).val ≠ 0 := fun h => huv (by
      have := hval; rw [h] at this; push_cast at this; linear_combination this)
    have h1' : (v - u).val ≠ 1 := fun h => h1 (by rw [← hval, h]; push_cast; ring)
    have h4' : (v - u).val ≠ 4 := fun h => h2 (by
      have := hval; rw [h] at this; push_cast at this; linear_combination this - c5)
    omega
  rcases hcases with h | h
  · refine ⟨u + 1, fun y => ?_⟩
    rw [hO]
    have e : v = u + 2 := by have := hval; rw [h] at this; push_cast at this; linear_combination -this
    constructor
    · rintro (rfl | rfl)
      · left; ring
      · right; rw [e]; ring
    · rintro (h' | h')
      · left; rw [h']; ring
      · right; rw [h', e]; ring
  · refine ⟨u - 1, fun y => ?_⟩
    rw [hO]
    have e : v = u - 2 := by
      have := hval; rw [h] at this; push_cast at this; linear_combination c5 - this
    constructor
    · rintro (rfl | rfl)
      · right; ring
      · left; rw [e]; ring
    · rintro (h' | h')
      · right; rw [h', e]; ring
      · left; rw [h']; ring

/-! ## 4. The 5-ring: the pair merges; four single robots -/

/-- On the 5-ring, the cast of an integer `z` to `ZMod n` is nonzero whenever `5` does not
divide `z`. -/
theorem zne5 {n : ℕ} (hn5 : n = 5) (z : ℤ) (hz : ¬ (5 : ℤ) ∣ z) : ((z : ℤ) : ZMod n) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn5] at h
  exact hz (by exact_mod_cast h)

/-- The single node of two holes of one node on the 5-ring does not move. -/
theorem pairZ_single (l r d s₀ : ℤ) (hr : r = l + 3)
    (hs₀ : (d = l + 1 ∧ s₀ = l) ∨ (d = l + 2 ∧ s₀ = r)) : RingRRPair.pairZ l r d s₀ = 0 := by
  unfold RingRRPair.pairZ; rcases hs₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> omega

/-- A robot of the pair steps onto the other node of the pair. -/
theorem pairZ_pair (l r d s₀ x : ℤ) (hr : r = l + 3)
    (hs₀ : (d = l + 1 ∧ s₀ = l) ∨ (d = l + 2 ∧ s₀ = r))
    (hx : l ≤ x ∧ x ≤ r ∧ x ≠ d ∧ x ≠ s₀) :
    l ≤ x + RingRRPair.pairZ l r d x ∧ x + RingRRPair.pairZ l r d x ≤ r ∧
      x + RingRRPair.pairZ l r d x ≠ d ∧ x + RingRRPair.pairZ l r d x ≠ s₀ ∧
      x + RingRRPair.pairZ l r d x ≠ x ∧
      (x + RingRRPair.pairZ l r d x - s₀ = 2 ∨ x + RingRRPair.pairZ l r d x - s₀ = 3 ∨
        x + RingRRPair.pairZ l r d x - s₀ = -2 ∨ x + RingRRPair.pairZ l r d x - s₀ = -3) := by
  unfold RingRRPair.pairZ; rcases hs₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> omega

/-- On the 5-ring, `[l, r]` without the hole `d` and the single node `s₀` is the pair. -/
theorem five_other (l r d s₀ x y q : ℤ) (hr : r = l + 3)
    (hs₀ : (d = l + 1 ∧ s₀ = l) ∨ (d = l + 2 ∧ s₀ = r))
    (hx : l ≤ x ∧ x ≤ r ∧ x ≠ d ∧ x ≠ s₀) (hy : l ≤ y ∧ y ≤ r ∧ y ≠ d ∧ y ≠ s₀)
    (hq : l ≤ q ∧ q ≤ r ∧ q ≠ d ∧ q ≠ s₀) (hxy : x ≠ y) (hqy : q ≠ y) : x = q := by
  omega

section five

variable {axes : GatherAxes} {w : RingInstance} {a : RingProgram} (e : Execution axes w a)
  (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active) (halg : a.move = grMove)

include hm hRR halg in
/-- **The 5-ring, two holes of one node, one robot on each node of the pair**: the first robot of
the pair to move steps onto the other, and the configuration is the shape `p`, within one epoch. -/
theorem five_pair (h5 : w.n = 5) (t1 : ℕ) (b₀ : ZMod w.n) (D : Fin a.robots → ℤ) (l r d s₀ : ℤ)
    (hD : ∀ j, e.pos t1 j = b₀ + (D j : ZMod w.n)) (hT : RingRRPair.TO D l r d)
    (hn : r - l + 2 = (w.n : ℤ)) (hs₀ : (d = l + 1 ∧ s₀ = l) ∨ (d = l + 2 ∧ s₀ = r))
    (hsing : ∀ i j, D i = D j → D i ≠ s₀ → i = j) :
    ∃ t, t1 < t ∧ t ≤ t1 + a.robots ∧ ∃ g a' b', RingRRContract.Inv (e.pos t) g a' b' := by
  haveI : NeZero w.n := ⟨by omega⟩
  have hP : RingRRPair.PairRule (a.move w.n) := by
    rw [halg]; exact RingRRCheck.pairRule_gatherRing _ (by omega)
  have hr3 : r = l + 3 := by omega
  have h22 : ¬ (d = l + 2 ∧ r = d + 2) := by omega
  have hl := hT.hl; have hr := hT.hr
  obtain ⟨π, hπ⟩ := hRR
  -- the two robots of the pair
  obtain ⟨P₁, hP1⟩ : ∃ P₁ : ℤ, (d = l + 1 ∧ P₁ = l + 2) ∨ (d = l + 2 ∧ P₁ = l) := by
    rcases hs₀ with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨l + 2, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨l, Or.inr ⟨h1, rfl⟩⟩
  obtain ⟨i₁, hi₁⟩ := hT.cover P₁ (by omega) (by omega) (by omega)
  obtain ⟨i₂, hi₂⟩ := hT.cover (P₁ + 1) (by omega) (by omega) (by omega)
  have hk : 0 < a.robots := Fin.pos i₁
  have hact : ∀ s, e.active s = {π ⟨s % a.robots, Nat.mod_lt _ hk⟩} := fun s => hπ s _ rfl
  obtain ⟨τ₁, a1, a2, a3, a4⟩ := RingRRContract.rr_window ⟨π, hπ⟩ hk t1 i₁
  obtain ⟨τ₂, b1, b2, b3, b4⟩ := RingRRContract.rr_window ⟨π, hπ⟩ hk t1 i₂
  have off : ∀ j, j ≠ i₁ → j ≠ i₂ → D j = s₀ := by
    intro j h1 h2
    by_contra hne
    have hmj := hT.mem j
    have : D j = P₁ ∨ D j = P₁ + 1 := by omega
    rcases this with h | h
    · exact h1 (hsing j i₁ (by rw [h, hi₁]) hne)
    · exact h2 (hsing j i₂ (by rw [h, hi₂]) hne)
  -- the first robot of the pair to be activated, and its round
  obtain ⟨i, τ, hiτ, hτ1, hτ2, hτm1, hτm2, hiP⟩ : ∃ i τ, e.active τ = {i} ∧ t1 ≤ τ ∧
      τ < t1 + a.robots ∧ τ ≤ τ₁ ∧ τ ≤ τ₂ ∧ (i = i₁ ∨ i = i₂) := by
    have e1 : e.active τ₁ = {i₁} := by
      rw [hact τ₁]; have := a3; rw [hact τ₁, Set.mem_singleton_iff] at this; rw [this]
    have e2 : e.active τ₂ = {i₂} := by
      rw [hact τ₂]; have := b3; rw [hact τ₂, Set.mem_singleton_iff] at this; rw [this]
    by_cases h : τ₁ ≤ τ₂
    · exact ⟨i₁, τ₁, e1, a1, a2, le_rfl, h, Or.inl rfl⟩
    · exact ⟨i₂, τ₂, e2, b1, b2, by omega, le_rfl, Or.inr rfl⟩
  -- nothing moves before `τ`
  have still : ∀ s, t1 ≤ s → s ≤ τ → ∀ j, e.pos s j = e.pos t1 j := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _ j; rfl
    | succ s hs ih =>
      intro hle j
      have ih' := ih (by omega)
      set j₀ := π ⟨s % a.robots, Nat.mod_lt _ hk⟩ with hj₀def
      have hj₀ := hact s
      have hD' : ∀ j, e.pos s j = b₀ + (D j : ZMod w.n) := fun j => by rw [ih' j]; exact hD j
      have hmv := (RingRRPair.pair_step e hm hP s b₀ D l r d hD' hT hn h22 j₀ hj₀).2
      have hne1 : j₀ ≠ i₁ := fun h => by
        have := a4 s hs (by omega) (by rw [hj₀, ← h]; rfl); omega
      have hne2 : j₀ ≠ i₂ := fun h => by
        have := b4 s hs (by omega) (by rw [hj₀, ← h]; rfl); omega
      have hs₀' := off j₀ hne1 hne2
      by_cases hj : j = j₀
      · rw [hj, hmv, hs₀', pairZ_single l r d s₀ hr3 hs₀, add_zero, ← hs₀', ← hD j₀]
      · rw [e.step_idle s j (by rw [hj₀]; exact hj), ih' j]
  -- at `τ`
  have hDτ : ∀ j, e.pos τ j = b₀ + (D j : ZMod w.n) := fun j => by
    rw [still τ hτ1 le_rfl j]; exact hD j
  have hmv := (RingRRPair.pair_step e hm hP τ b₀ D l r d hDτ hT hn h22 i hiτ).2
  have hDi : D i ≠ s₀ ∧ (D i = P₁ ∨ D i = P₁ + 1) := by
    rcases hiP with rfl | rfl
    · exact ⟨by omega, Or.inl hi₁⟩
    · exact ⟨by omega, Or.inr hi₂⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = D i + RingRRPair.pairZ l r d (D i) := ⟨_, rfl⟩
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := pairZ_pair l r d s₀ (D i) hr3 hs₀
    ⟨(hT.mem i).1, (hT.mem i).2.1, (hT.mem i).2.2, hDi.1⟩
  rw [← hqdef] at q1 q2 q3 q4 q5 q6 hmv
  have hpos : ∀ j, e.pos (τ + 1) j = if j = i then b₀ + (q : ZMod w.n) else b₀ + (D j : ZMod w.n) := by
    intro j
    by_cases hj : j = i
    · rw [if_pos hj, hj, hmv]
    · rw [if_neg hj, e.step_idle τ j (by rw [hiτ]; exact hj), hDτ j]
  have hocc : ∀ y, OccC (e.pos (τ + 1)) y ↔ y = b₀ + (s₀ : ZMod w.n) ∨ y = b₀ + (q : ZMod w.n) := by
    intro y
    constructor
    · rintro ⟨j, hj⟩
      rw [hpos j] at hj
      by_cases hji : j = i
      · rw [if_pos hji] at hj; right; exact hj.symm
      · rw [if_neg hji] at hj
        by_cases hjs : D j = s₀
        · left; rw [← hj, hjs]
        · right
          -- the other robot of the pair is on `q`
          have hmj := hT.mem j
          have hmi := hT.mem i
          have hne : D j ≠ D i := fun h => hji (hsing j i h hjs)
          have hq : D j = q := five_other l r d s₀ (D j) (D i) q hr3 hs₀
            ⟨hmj.1, hmj.2.1, hmj.2.2, hjs⟩ ⟨hmi.1, hmi.2.1, hmi.2.2, hDi.1⟩ ⟨q1, q2, q3, q4⟩ hne q5
          rw [← hj, hq]
    · rintro (rfl | rfl)
      · obtain ⟨j, hj⟩ := hT.cover s₀ (by omega) (by omega) (by omega)
        refine ⟨j, ?_⟩
        rw [hpos j, if_neg (fun h => hDi.1 (by rw [← h]; exact hj)), hj]
      · exact ⟨i, by rw [hpos i, if_pos rfl]⟩
  have hPA : PA (OccC (e.pos (τ + 1))) := by
    refine pa_five h5 _ _ _ ?_ ?_ ?_ hocc
    · intro h
      apply zne5 h5 (q - s₀) (by omega)
      push_cast; linear_combination -h
    · intro h
      apply zne5 h5 (q - s₀ - 1) (by omega)
      push_cast; linear_combination h
    · intro h
      apply zne5 h5 (s₀ - q - 1) (by omega)
      push_cast; linear_combination h
  obtain ⟨g, hg⟩ := RingRRShape.inv_of_P (by omega) _ hPA
  exact ⟨τ + 1, by omega, by omega, g, 1, 1, hg⟩

include hm hRR halg in
/-- **The 5-ring with four single robots**: the first inner robot to move steps toward the hole;
then two holes of one node with one robot on each node of the pair; then the shape `p`. -/
theorem five_four (h5 : w.n = 5) (t1 : ℕ) (b₀ : ZMod w.n) (D : Fin a.robots → ℤ) (l : ℤ)
    (hD : ∀ j, e.pos t1 j = b₀ + (D j : ZMod w.n)) (hIs : RingRRIsland.IslI D l (l + 3))
    (hinj : Function.Injective D) :
    ∃ t, t1 < t ∧ t ≤ t1 + 2 * a.robots ∧ ∃ g a' b', RingRRContract.Inv (e.pos t) g a' b' := by
  haveI : NeZero w.n := ⟨by omega⟩
  obtain ⟨π, hπ⟩ := hRR
  obtain ⟨i₁, hi₁⟩ := hIs.cover (l + 1) (by omega) (by omega)
  obtain ⟨i₂, hi₂⟩ := hIs.cover (l + 2) (by omega) (by omega)
  have hk : 0 < a.robots := Fin.pos i₁
  have hact : ∀ s, e.active s = {π ⟨s % a.robots, Nat.mod_lt _ hk⟩} := fun s => hπ s _ rfl
  obtain ⟨τ₁, a1, a2, a3, a4⟩ := RingRRContract.rr_window ⟨π, hπ⟩ hk t1 i₁
  obtain ⟨τ₂, b1, b2, b3, b4⟩ := RingRRContract.rr_window ⟨π, hπ⟩ hk t1 i₂
  have hrule : ∀ (c : Fin a.robots → ZMod w.n), (∀ j, c j = b₀ + (D j : ZMod w.n)) → ∀ j o,
      ∃ δ, RingRRSplit.dirOK l (l + 3) (D j) δ ∧
        c j + sign o * (a.move w.n (view .none c (c j) o)).delta = b₀ + ((D j + δ : ℤ) : ZMod w.n) :=
    fun c hc j o => by
      rw [halg]
      exact holeRule_five w.n h5 c b₀ D l (l + 3) hc hIs (by omega) (by omega) j o
  have hstep : ∀ t j, j ∈ e.active t → e.pos (t + 1) j =
      e.pos t j + sign (e.orient t j) * (a.move w.n (view .none (e.pos t) (e.pos t j)
        (e.orient t j))).delta := fun t j hj => by
    have := e.step_active t j hj
    unfold dest at this; rw [hm] at this; exact this
  obtain ⟨i, τ, hiτ, hτ1, hτ2, hτm1, hτm2, hiP⟩ : ∃ i τ, e.active τ = {i} ∧ t1 ≤ τ ∧
      τ < t1 + a.robots ∧ τ ≤ τ₁ ∧ τ ≤ τ₂ ∧ (i = i₁ ∨ i = i₂) := by
    have e1 : e.active τ₁ = {i₁} := by
      rw [hact τ₁]; have := a3; rw [hact τ₁, Set.mem_singleton_iff] at this; rw [this]
    have e2 : e.active τ₂ = {i₂} := by
      rw [hact τ₂]; have := b3; rw [hact τ₂, Set.mem_singleton_iff] at this; rw [this]
    by_cases h : τ₁ ≤ τ₂
    · exact ⟨i₁, τ₁, e1, a1, a2, le_rfl, h, Or.inl rfl⟩
    · exact ⟨i₂, τ₂, e2, b1, b2, by omega, le_rfl, Or.inr rfl⟩
  have still : ∀ s, t1 ≤ s → s ≤ τ → ∀ j, e.pos s j = e.pos t1 j := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _ j; rfl
    | succ s hs ih =>
      intro hle j
      have ih' := ih (by omega)
      set j₀ := π ⟨s % a.robots, Nat.mod_lt _ hk⟩ with hj₀def
      have hj₀ := hact s
      have hD' : ∀ j, e.pos s j = b₀ + (D j : ZMod w.n) := fun j => by rw [ih' j]; exact hD j
      have hne1 : j₀ ≠ i₁ := fun h => by
        have := a4 s hs (by omega) (by rw [hj₀, ← h]; rfl); omega
      have hne2 : j₀ ≠ i₂ := fun h => by
        have := b4 s hs (by omega) (by rw [hj₀, ← h]; rfl); omega
      have hend : D j₀ = l ∨ D j₀ = l + 3 := by
        have := hIs.mem j₀
        have h1 : D j₀ ≠ l + 1 := fun h => hne1 (hinj (h.trans hi₁.symm))
        have h2 : D j₀ ≠ l + 2 := fun h => hne2 (hinj (h.trans hi₂.symm))
        omega
      by_cases hj : j = j₀
      · rw [hj, hstep s j₀ (by rw [hj₀]; rfl)]
        obtain ⟨δ, hδ, hmv⟩ := hrule (e.pos s) hD' j₀ (e.orient s j₀)
        rw [hmv, hD j₀]
        unfold RingRRSplit.dirOK at hδ
        have : δ = 0 := by omega
        rw [this, add_zero]
      · rw [e.step_idle s j (by rw [hj₀]; exact hj), ih' j]
  have hDτ : ∀ j, e.pos τ j = b₀ + (D j : ZMod w.n) := fun j => by
    rw [still τ hτ1 le_rfl j]; exact hD j
  obtain ⟨δ, hδ, hmv⟩ := hrule (e.pos τ) hDτ i (e.orient τ i)
  have hDi : D i = l + 1 ∨ D i = l + 2 := by
    rcases hiP with rfl | rfl
    · exact Or.inl hi₁
    · exact Or.inr hi₂
  have hδv : (D i = l + 1 ∧ δ = -1) ∨ (D i = l + 2 ∧ δ = 1) := by
    unfold RingRRSplit.dirOK at hδ; omega
  -- the new offsets: two holes of one node, the moved robot on the single node
  set D' : Fin a.robots → ℤ := Function.update D i (D i + δ) with hD'def
  have hpos : ∀ j, e.pos (τ + 1) j = b₀ + (D' j : ZMod w.n) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [hstep τ j (by rw [hiτ]; rfl), hmv, hD'def, Function.update_self]
    · rw [e.step_idle τ j (by rw [hiτ]; exact hj), hDτ j, hD'def, Function.update_of_ne hj]
  have hT : RingRRPair.TO D' l (l + 3) (D i) := by
    refine ⟨by omega, by omega, fun j => ?_, fun x h1 h2 hx => ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [hD'def, Function.update_self]; omega
      · rw [hD'def, Function.update_of_ne hj]
        have := hIs.mem j
        exact ⟨this.1, this.2, fun h => hj (hinj h)⟩
    · by_cases hxq : x = D i + δ
      · exact ⟨i, by rw [hD'def, Function.update_self, hxq]⟩
      · obtain ⟨j, hj⟩ := hIs.cover x h1 h2
        have hji : j ≠ i := fun h => hx (by rw [← hj, h])
        exact ⟨j, by rw [hD'def, Function.update_of_ne hji, hj]⟩
  have hs₀ : (D i = l + 1 ∧ D i + δ = l) ∨ (D i = l + 2 ∧ D i + δ = l + 3) := by omega
  have hsing : ∀ j j', D' j = D' j' → D' j ≠ D i + δ → j = j' := by
    intro j j' h hne
    have hj : j ≠ i := fun hj => hne (by rw [hj, hD'def, Function.update_self])
    have hj' : j' ≠ i := fun hj' => hne (by rw [h, hj', hD'def, Function.update_self])
    rw [hD'def, Function.update_of_ne hj, Function.update_of_ne hj'] at h
    exact hinj h
  obtain ⟨t, c1, c2, c3⟩ := five_pair e hm ⟨π, hπ⟩ halg h5 (τ + 1) b₀ D' l (l + 3) (D i) (D i + δ)
    hpos hT (by rw [h5]; norm_num) (by omega) hsing
  exact ⟨t, by omega, by omega, c3⟩

end five

/-! ## 5. Task T1 on the rings of three to five nodes -/

section occT1

open RingRRAssemble RingRRV1

variable {n : ℕ} [NeZero n]

/-- A duplicate-free list of nodes of an `n`-node ring has length at most `n`, since its
elements are distinct elements of `ZMod n`. -/
theorem nodup_le (l : List (ZMod n)) (h : l.Nodup) : l.length ≤ n := by
  have := h.length_le_card
  simpa [ZMod.card] using this

/-- If `x` satisfies `O` and `y` does not, then `x ≠ y`. -/
theorem ne_of_occ {O : ZMod n → Prop} {x y : ZMod n} (hx : O x) (hy : ¬ O y) : x ≠ y :=
  fun h => hy (h ▸ hx)

/-- Close a `Nodup` goal of an explicit list from the disequalities in context. -/
macro "nodup_close" : tactic => `(tactic| (
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  repeat' constructor
  all_goals first | assumption | exact fun h => (by assumption : _ ≠ _) h.symm))

/-- On a ring with at least three nodes, `1 ≠ 0` in `ZMod n`. -/
theorem c1n (h : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  exact_mod_cast cne (n := n) (d := 1) (by norm_num) (by omega)

/-- On a ring with at least three nodes, `2 ≠ 0` in `ZMod n`. -/
theorem c2n (h : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  exact_mod_cast cne (n := n) (d := 2) (by norm_num) (by omega)

/-- **Task T1 needs five nodes**: two holes have two first nodes and two occupied nodes before
them; on four nodes these are all the nodes, and the configuration is the shape `p`. -/
theorem T1_five_le (h3 : 3 ≤ n) {O : ZMod n → Prop} (hT1 : InT1 O) : 5 ≤ n := by
  obtain ⟨z, hz⟩ := occ_of_T1 hT1
  obtain ⟨u, v, huv, hu, hv⟩ := two_starts_T1 hz hT1
  have e1 := ne_of_occ hu.2 hu.1
  have e2 := ne_of_occ hv.2 hu.1
  have e3 := ne_of_occ hu.2 hv.1
  have e4 := ne_of_occ hv.2 hv.1
  have d1 : u - 1 ≠ v - 1 := fun h => huv (by linear_combination h)
  have h4 : [u, v, u - 1, v - 1].Nodup := by nodup_close
  have hle := nodup_le _ h4
  simp at hle
  by_contra hlt
  have hn : n = 4 := by omega
  -- on four nodes the occupied nodes are `u − 1`, `v − 1`, and `v = u + 2`: the shape `p`
  have all : ∀ y, y = u ∨ y = v ∨ y = u - 1 ∨ y = v - 1 := by
    intro y
    by_contra hc
    push Not at hc
    obtain ⟨f1, f2, f3, f4⟩ := hc
    have h5 : [y, u, v, u - 1, v - 1].Nodup := by nodup_close
    have := nodup_le _ h5
    simp at this; omega
  have c1 := c1n h3
  have c2 := c2n h3
  have hv1 : v - 1 = u + 1 := by
    rcases all (u + 1) with h | h | h | h
    · exact absurd (by linear_combination h : (1 : ZMod n) = 0) c1
    · exact absurd (by rw [← h]; ring : v - 1 = u) e2
    · exact absurd (by linear_combination h : (2 : ZMod n) = 0) c2
    · exact h.symm
  apply hT1.2.2.2.1
  refine ⟨u, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · rcases all y with rfl | rfl | rfl | rfl
    · exact absurd hy hu.1
    · exact absurd hy hv.1
    · left; rfl
    · right; exact hv1
  · rcases hy with rfl | rfl
    · exact hu.2
    · rw [← hv1]; exact hv.2

/-- **Task T1 on the 5-ring is two holes of one node.** -/
theorem T1_five {O : ZMod n → Prop} (hn : n = 5) (hT1 : InT1 O) : TwoOnesA O := by
  obtain ⟨z, hz⟩ := occ_of_T1 hT1
  obtain ⟨u, v, huv, hu, hv⟩ := two_starts_T1 hz hT1
  obtain ⟨lu, hlu⟩ := hole_at_start hz hu
  obtain ⟨lv, hlv⟩ := hole_at_start hz hv
  have d1 : u - 1 ≠ v - 1 := fun h => huv (by linear_combination h)
  have c1 := c1n (n := n) (by omega)
  have c2 := c2n (n := n) (by omega)
  have e1 := ne_of_occ hu.2 hu.1
  have e2 := ne_of_occ hv.2 hu.1
  have e3 := ne_of_occ hu.2 hv.1
  have e4 := ne_of_occ hv.2 hv.1
  -- no third hole
  have hall : ∀ y, Start O y → y = u ∨ y = v := by
    intro y hy
    by_contra hc
    push Not at hc
    obtain ⟨f1, f2⟩ := hc
    have g1 := ne_of_occ hy.2 hy.1
    have g2 := ne_of_occ hu.2 hy.1
    have g3 := ne_of_occ hv.2 hy.1
    have g4 := ne_of_occ hy.2 hu.1
    have g5 := ne_of_occ hy.2 hv.1
    have g6 : y - 1 ≠ u - 1 := fun h => f1 (by linear_combination h)
    have g7 : y - 1 ≠ v - 1 := fun h => f2 (by linear_combination h)
    have h6 : [y, u, v, y - 1, u - 1, v - 1].Nodup := by nodup_close
    have := nodup_le _ h6
    simp at this; omega
  -- a hole of two nodes or more would leave too few nodes
  have big : ∀ x y : ZMod n, ∀ lx : ℕ, Start O x → Start O y → x ≠ y → HoleA O x lx → 2 ≤ lx →
      ∀ ly : ℕ, HoleA O y ly → ly = 1 := by
    intro x y lx hx hy hxy hhx h2 ly hhy
    by_contra hne
    have hl := hhy.1
    have ex1 : ¬ O (x + 1) := by have := hhx.2.2.2.2 1 (by omega); simpa using this
    have ey1 : ¬ O (y + 1) := by have := hhy.2.2.2.2 1 (by omega); simpa using this
    have g1 : x ≠ x + 1 := fun h => c1 (by linear_combination -h)
    have g2 : y ≠ y + 1 := fun h => c1 (by linear_combination -h)
    have g3 : x ≠ x - 1 := fun h => c1 (by linear_combination h)
    have g4 : y ≠ y - 1 := fun h => c1 (by linear_combination h)
    have g5 : x + 1 ≠ x - 1 := fun h => c2 (by linear_combination h)
    have g6 : y + 1 ≠ y - 1 := fun h => c2 (by linear_combination h)
    have g7 : x + 1 ≠ y + 1 := fun h => hxy (by linear_combination h)
    have g8 : x - 1 ≠ y - 1 := fun h => hxy (by linear_combination h)
    have g9 : x ≠ y + 1 := fun h => (ne_of_occ hx.2 hy.1) (by linear_combination h)
    have g10 : y ≠ x + 1 := fun h => (ne_of_occ hy.2 hx.1) (by linear_combination h)
    have g11 := ne_of_occ hx.2 hx.1
    have g12 := ne_of_occ hy.2 hx.1
    have g13 := ne_of_occ hx.2 hy.1
    have g14 := ne_of_occ hy.2 hy.1
    have g15 := ne_of_occ hx.2 ex1
    have g16 := ne_of_occ hy.2 ex1
    have g17 := ne_of_occ hx.2 ey1
    have g18 := ne_of_occ hy.2 ey1
    have h6 : [x, y, x + 1, y + 1, x - 1, y - 1].Nodup := by nodup_close
    have := nodup_le _ h6
    simp at this; omega
  have hT4 := hT1.2.2.2.2.1
  have hlu1 := hlu.1
  have hlv1 := hlv.1
  by_cases h1 : lu = 1
  · subst h1
    by_cases h1' : lv = 1
    · subst h1'; exact exact_two huv hlu hlv hall
    · exact absurd ⟨u, 1, v, lv, hlu, hlv, huv, ⟨rfl, by omega⟩,
        fun y l hy => hall y (start_of_hole hy)⟩ hT4
  · have := big u v lu hu hv huv hlu (by omega) lv hlv
    subst this
    exact absurd ⟨v, 1, u, lu, hlv, hlu, Ne.symm huv, ⟨rfl, by omega⟩,
      fun y l hy => (hall y (start_of_hole hy)).symm⟩ hT4

end occT1

/-! ## 6. Every start of the class on three to five nodes -/

section small

open RingRRAssemble RingRRV1

variable {axes : GatherAxes} {w : RingInstance} {a : RingProgram} (e : Execution axes w a)
  (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active) (halg : a.move = grMove)

include hm hRR halg in
/-- **GATHERRING gathers every start of the class on rings of three to five nodes** within
`7k + 1` rounds. -/
theorem gathers_small (h3 : 3 ≤ w.n) (h5 : w.n ≤ 5) (t₀ : ℕ) (hk : 0 < a.robots)
    (hO1 : ¬ O1A (OccC (e.pos t₀))) (hO3 : ¬ O3A (OccC (e.pos t₀)))
    (hO2 : O2A (OccC (e.pos t₀)) → a.robots = 2) (hfull : ¬ NoHoleA (OccC (e.pos t₀)))
    (hfive : ¬ Models.fiveRingException (e.pos t₀)) :
    ∃ x, ∀ t', t₀ + a.robots * 7 + 1 ≤ t' → ∀ j, e.pos t' j = x := by
  haveI : NeZero w.n := ⟨by omega⟩
  classical
  set A := OccC (e.pos t₀) with hAdef
  have fin_inv : ∀ t₁ g (a' b' : ℤ), t₁ ≤ t₀ + 2 * a.robots →
      RingRRContract.Inv (e.pos t₁) g a' b' →
      ∃ x, ∀ t', t₀ + a.robots * 7 + 1 ≤ t' → ∀ j, e.pos t' j = x := by
    intro t₁ g a' b' h1 hI
    have h5' : 5 ≤ w.n := by
      obtain ⟨D, -, hSH, hab⟩ := hI; have := hSH.ha; have := hSH.hb; omega
    refine ⟨g, fun t' ht' => from_inv e halg hm hRR h5' t₁ g a' b' hI t' ?_⟩
    have : w.n = 5 := by omega
    rw [this]; omega
  by_cases hO2' : O2A A
  · obtain ⟨x, hx⟩ := from_o2 e halg hm hRR h3 (hO2 hO2') t₀ hO2'
    exact ⟨x, fun t' ht' => hx t' (by omega)⟩
  by_cases hP : PA A
  · obtain ⟨x, hxp⟩ := hP
    have hl : ∃ j, e.pos t₀ j = x - 1 := (hxp (x - 1)).2 (Or.inl rfl)
    have hr : ∃ j, e.pos t₀ j = x + 1 := (hxp (x + 1)).2 (Or.inr rfl)
    by_cases h4 : w.n = 4
    · obtain ⟨m, hm'⟩ := four_p e hm hRR halg h4 t₀ x (fun j => (hxp _).1 ⟨j, rfl⟩) hl hr
      exact ⟨m, fun t' ht' => hm' t' (by omega)⟩
    · by_cases hn3 : w.n = 3
      · exfalso
        apply hO2'
        have c3 : ((3 : ℕ) : ZMod w.n) = 0 := by rw [ZMod.natCast_eq_zero_iff, hn3]
        push_cast at c3
        refine ⟨x + 1, fun y => ?_⟩
        rw [hxp]
        constructor
        · rintro (h | h)
          · right; linear_combination h - c3
          · left; exact h
        · rintro (h | h)
          · right; exact h
          · left; linear_combination h + c3
      · obtain ⟨g, hI⟩ := RingRRShape.inv_of_P (by omega) _ ⟨x, hxp⟩
        exact fin_inv t₀ g 1 1 (by omega) hI
  by_cases hT4 : TwoHolesA A (fun l₁ l₂ => l₁ = 1 ∧ 2 ≤ l₂)
  · obtain ⟨g, a', b', hI⟩ := RingRRShape.inv_of_twoHoles _ hk hT4
    exact fin_inv t₀ g a' b' (by omega) hI
  by_cases hT3 : OneHoleA A (fun l => 5 ≤ l)
  · exfalso; obtain ⟨x, len, hx, h5l, -⟩ := hT3; have := hx.2.1; omega
  by_cases hT2 : OneHoleA A (fun l => l ≤ 4)
  · obtain ⟨x, h, hx, hQ, hu⟩ := hT2
    obtain ⟨D, hD, hIs⟩ := RingRRShape.island_of_oneHole _ hk x h hx hu
    have hlt := hx.2.1
    have h1 := hx.1
    by_cases hsmall : (w.n : ℤ) - h - 1 ≤ 2
    · exfalso
      rcases small_island _ _ D _ hD hIs hsmall (by omega) with h' | h' | h'
      · exact hO1 h'
      · exact hO2' h'
      · exact hO3 h'
    · have hn5 : w.n = 5 := by omega
      have hh1 : h = 1 := by omega
      have hr : (w.n : ℤ) - h - 1 = 0 + 3 := by rw [hn5, hh1]; norm_num
      rw [hr] at hIs
      -- four single robots: the empty node is `x`, and `k ≤ 4` by the class
      have hxe : ∀ j, e.pos t₀ j ≠ x := fun j hj => by
        have := hx.2.2.2.2 0 (by omega); simp at this; exact this ⟨j, hj⟩
      have hothers : ∀ y, y ≠ x → ∃ j, e.pos t₀ j = y := by
        intro y hy
        by_contra hc
        push Not at hc
        obtain ⟨x', len', hh', m', hm', hxm⟩ := RingRRShape.empty_in_hole A (e.pos t₀ ⟨0, hk⟩)
          ⟨_, rfl⟩ y (fun ⟨j, hj⟩ => hc j hj)
        have := hu x' len' hh'
        subst this
        have := holeA_len_unique hh' hx
        subst this
        rw [hh1] at hm'
        have : m' = 0 := by omega
        subst this
        exact hy (by simpa using hxm.symm)
      have hk4' : a.robots ≤ 4 := by
        by_contra hc
        exact hfive ⟨hn5, Or.inl ⟨by omega, x, hxe, hothers⟩⟩
      have hcov : ∀ v : Fin 4, ∃ j, D j = (v : ℤ) := fun v =>
        hIs.cover v (by omega) (by have := v.isLt; omega)
      choose f hf using hcov
      have finj : Function.Injective f := fun v₁ v₂ h => by
        have h1 := hf v₁; rw [h, hf v₂] at h1; exact Fin.ext (by exact_mod_cast h1.symm)
      have hk4 : 4 ≤ a.robots := by simpa using Fintype.card_le_of_injective f finj
      have fbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).2 ⟨finj, by simp; omega⟩
      have hinj : Function.Injective D := by
        intro i j hij
        obtain ⟨v₁, rfl⟩ := fbij.2 i
        obtain ⟨v₂, rfl⟩ := fbij.2 j
        rw [hf, hf] at hij
        congr 1; exact Fin.ext (by exact_mod_cast hij)
      obtain ⟨t₁, a1, a2, g, a', b', hI⟩ := five_four e hm hRR halg hn5 t₀ _ D 0 hD hIs hinj
      exact fin_inv t₁ g a' b' (by omega) hI
  -- task T1: on the 5-ring, two holes of one node
  have hT1 : InT1 A := ⟨hO1, hO2', hO3, hP, hT4, hT3, hfull, hT2⟩
  have h5' := T1_five_le h3 hT1
  have hn5 : w.n = 5 := by omega
  have hTO := T1_five hn5 hT1
  obtain ⟨b₀, D, l, r, d, hD, hT, hn⟩ := RingRRShape.to_of_twoOnes _ hk hTO
  have hl := hT.hl; have hrr := hT.hr
  have hr3 : r = l + 3 := by rw [hn5] at hn; push_cast at hn; omega
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℤ, (d = l + 1 ∧ s₀ = l) ∨ (d = l + 2 ∧ s₀ = r) := by
    by_cases hd : d = l + 1
    · exact ⟨l, Or.inl ⟨hd, rfl⟩⟩
    · exact ⟨r, Or.inr ⟨by omega, rfl⟩⟩
  obtain ⟨-, -, -, -, hchar, hne, occ⟩ :=
    RingRRCheck.twoOnes_facts (e.pos t₀) b₀ D l r d hD hT hn (by omega)
  have hsing : ∀ i j, D i = D j → D i ≠ s₀ → i = j := by
    intro i j hij hs
    by_contra hij'
    have hmi := hT.mem i
    -- the node of `i` has an occupied neighbour: the other node of the pair
    obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ : ∃ q : ℤ, l ≤ q ∧ q ≤ r ∧ q ≠ d ∧ q ≠ s₀ ∧
        (q = D i + 1 ∨ q = D i - 1) := by
      rcases hs₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hq : D i = l + 2
        · exact ⟨l + 3, by omega⟩
        · exact ⟨l + 2, by omega⟩
      · by_cases hq : D i = l
        · exact ⟨l + 1, by omega⟩
        · exact ⟨l, by omega⟩
    by_cases hk4 : 4 ≤ a.robots
    · apply hfive
      refine ⟨hn5, Or.inr ⟨hk4, b₀ + ((d : ℤ) : ZMod w.n), b₀ + ((r + 1 : ℤ) : ZMod w.n), hne,
        fun j => ⟨fun h => ?_, fun h => ?_⟩, fun y h1 h2 => ?_, i, j, hij', ?_, ?_⟩⟩
      · have := (occ d (by omega) (by omega)).1 (by rw [← h]; exact ⟨j, rfl⟩); omega
      · have := (occ (r + 1) (by omega) (by omega)).1 (by rw [← h]; exact ⟨j, rfl⟩); omega
      · obtain ⟨v, hv1, hv2, rfl⟩ := win_rep b₀ l y
        have : l ≤ v ∧ v ≤ r ∧ v ≠ d := by
          refine ⟨hv1, ?_, fun h => h1 (by rw [h])⟩
          by_contra hc
          have : v = r + 1 := by rw [hn5] at hv2; push_cast at hv2; omega
          exact h2 (by rw [this])
        exact (occ v (by omega) (by omega)).2 this
      · rw [hD i, hD j, hij]
      · obtain ⟨l', hl'⟩ := (occ q (by omega) (by omega)).2 ⟨hq1, hq2, hq3⟩
        refine ⟨l', ?_⟩
        rw [hl', hD i]
        rcases hq5 with h | h
        · left; rw [h]; push_cast; ring
        · right; rw [h]; push_cast; ring
    · -- three robots on three nodes: no node holds two
      apply hk4
      obtain ⟨r₀, h0⟩ := hT.cover s₀ (by omega) (by omega) (by omega)
      obtain ⟨r₁, h1⟩ := hT.cover q hq1 hq2 hq3
      have hj' : D j ≠ q := by rw [← hij]; rcases hq5 with h | h <;> omega
      have hi' : D i ≠ q := by rcases hq5 with h | h <;> omega
      let g : Fin 4 → Fin a.robots := ![r₀, r₁, i, j]
      have ginj : Function.Injective g := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp [g] at huv ⊢ <;>
          first
          | (subst huv; omega)
          | exact hij' huv
          | exact hij' huv.symm
          | (rw [huv] at h0 h1; omega)
          | (rw [← huv] at h0 h1; omega)
      simpa using Fintype.card_le_of_injective g ginj
  obtain ⟨t₁, a1, a2, g, a', b', hI⟩ :=
    five_pair e hm hRR halg hn5 t₀ b₀ D l r d s₀ hD hT hn hs₀ hsing
  exact fin_inv t₁ g a' b' (by omega) hI

end small

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRSmall
