module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRGather

@[expose] public section

/-!
# GATHERRING on rings under round robin, part 2: the contraction (12 Nov 2026)

[Navarra2025Oblivious] task T4.  The configuration: two islands separated by a hole of size `1`,
the node `g` (the gathering node), and by a hole of size at least `2`.  With integer offsets from
`g`, the occupied nodes are exactly `[−a, −1]` and `[1, b]` (`SH`), `a + b + 3 ≤ n`.  Move `m4`:
a robot next to the big hole and to a robot steps toward that robot — the outer end of an island
of at least two nodes steps inward; every other robot stays (`stepZ`, `ContractRule`).

* One round keeps the shape, with islands no larger (`shape_step`, `inv_step`).
* In one epoch the outer end of an island of at least two nodes empties: round robin activates
  each of its robots once (`rr_window`), each steps inward, and nobody steps onto it
  (`newoff_ne_left`, `newoff_ne_right`, `empties`).  So `a + b` drops by one per epoch.
* When both islands are single nodes, every robot is on `g ± 1`, and the finalization
  (`RingRRGather.final_gathers`) gathers them on `g` within one more epoch (`contract_gathers`):
  every robot is on `g` from round `t0 + k (a + b − 1)` on.

As in part 1, the rule is any rule with the answers of the source at these configurations; the
rule itself is checked against them in part 4.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRContract

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRGather

/-! ## 1. The shape, on offsets -/

/-- The offset `d` is in the left island `[−a, −1]` or the right island `[1, b]`. -/
def InShape (a b d : ℤ) : Prop := (-a ≤ d ∧ d ≤ -1) ∨ (1 ≤ d ∧ d ≤ b)

/-- **The shape of task T4** (or T5 when `a = b = 1`): every offset in the islands, every node
of the islands occupied. -/
structure SH {k : ℕ} (D : Fin k → ℤ) (a b : ℤ) : Prop where
  ha : 1 ≤ a
  hb : 1 ≤ b
  mem : ∀ j, InShape a b (D j)
  cover : ∀ d, InShape a b d → ∃ j, D j = d

/-- **Move `m4`**, on offsets: the outer end of an island of at least two nodes steps inward. -/
def stepZ (a b d : ℤ) : ℤ := if d = -a ∧ 2 ≤ a then 1 else if d = b ∧ 2 ≤ b then -1 else 0

/-- **The rule answers as GATHERRING at the configurations of task T4.** -/
def ContractRule {n : ℕ} (mv : (ZMod n → ℕ) → Move) : Prop :=
  ∀ (k : ℕ) (c : Fin k → ZMod n) (g : ZMod n) (D : Fin k → ℤ) (a b : ℤ),
    (∀ j, c j = g + (D j : ZMod n)) → SH D a b → a + b + 3 ≤ (n : ℤ) → (2 ≤ a ∨ 2 ≤ b) →
    ∀ j o, c j + sign o * (mv (view .none c (c j) o)).delta =
      g + ((D j + stepZ a b (D j) : ℤ) : ZMod n)

/-- **One move keeps the shape**, with islands no larger. -/
theorem shape_step {k : ℕ} (D : Fin k → ℤ) (a b : ℤ) (h : SH D a b) (j : Fin k) :
    ∃ a' b', SH (Function.update D j (D j + stepZ a b (D j))) a' b' ∧ a' ≤ a ∧ b' ≤ b := by
  have hmemj := h.mem j
  unfold InShape at hmemj
  by_cases hL : D j = -a ∧ 2 ≤ a
  · have hs : stepZ a b (D j) = 1 := by simp [stepZ, hL]
    rw [hs]
    by_cases hother : ∃ l, l ≠ j ∧ D l = -a
    · obtain ⟨l, hlj, hl⟩ := hother
      refine ⟨a, b, ⟨h.ha, h.hb, fun i => ?_, fun d hd => ?_⟩, le_rfl, le_rfl⟩
      · by_cases hi : i = j
        · subst hi; rw [Function.update_self]; left; omega
        · rw [Function.update_of_ne hi]; exact h.mem i
      · by_cases hd' : d = -a
        · exact ⟨l, by rw [Function.update_of_ne hlj, hl, hd']⟩
        · obtain ⟨i, hi⟩ := h.cover d hd
          have hij : i ≠ j := fun hij => hd' (by rw [← hi, hij, hL.1])
          exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩
    · push Not at hother
      refine ⟨a - 1, b, ⟨by omega, h.hb, fun i => ?_, fun d hd => ?_⟩, by omega, le_rfl⟩
      · by_cases hi : i = j
        · subst hi; rw [Function.update_self]; left; omega
        · rw [Function.update_of_ne hi]
          have h1 := h.mem i
          have h2 := hother i hi
          unfold InShape at h1 ⊢; omega
      · unfold InShape at hd
        obtain ⟨i, hi⟩ := h.cover d (by unfold InShape; omega)
        have hij : i ≠ j := fun hij => by subst hij; omega
        exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩
  · by_cases hR : D j = b ∧ 2 ≤ b
    · have hs : stepZ a b (D j) = -1 := by unfold stepZ; rw [if_neg hL, if_pos hR]
      rw [hs]
      by_cases hother : ∃ l, l ≠ j ∧ D l = b
      · obtain ⟨l, hlj, hl⟩ := hother
        refine ⟨a, b, ⟨h.ha, h.hb, fun i => ?_, fun d hd => ?_⟩, le_rfl, le_rfl⟩
        · by_cases hi : i = j
          · subst hi; rw [Function.update_self]; right; omega
          · rw [Function.update_of_ne hi]; exact h.mem i
        · by_cases hd' : d = b
          · exact ⟨l, by rw [Function.update_of_ne hlj, hl, hd']⟩
          · obtain ⟨i, hi⟩ := h.cover d hd
            have hij : i ≠ j := fun hij => hd' (by rw [← hi, hij, hR.1])
            exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩
      · push Not at hother
        refine ⟨a, b - 1, ⟨h.ha, by omega, fun i => ?_, fun d hd => ?_⟩, le_rfl, by omega⟩
        · by_cases hi : i = j
          · subst hi; rw [Function.update_self]; right; omega
          · rw [Function.update_of_ne hi]
            have h1 := h.mem i
            have h2 := hother i hi
            unfold InShape at h1 ⊢; omega
        · unfold InShape at hd
          obtain ⟨i, hi⟩ := h.cover d (by unfold InShape; omega)
          have hij : i ≠ j := fun hij => by subst hij; omega
          exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩
    · have hs : stepZ a b (D j) = 0 := by simp [stepZ, hL, hR]
      rw [hs, add_zero, Function.update_eq_self]
      exact ⟨a, b, h, le_rfl, le_rfl⟩

/-- The new offset of a robot is never the outer end `−a₁` of a left island that was at least
two nodes long (and is no longer than `a₁` now). -/
theorem newoff_ne_left (a b a₁ d : ℤ) (hd : InShape a b d) (ha : a ≤ a₁) (h2 : 2 ≤ a₁) :
    d + stepZ a b d ≠ -a₁ := by
  unfold stepZ InShape at *
  split_ifs <;> omega

theorem newoff_ne_right (a b b₁ d : ℤ) (hd : InShape a b d) (hb : b ≤ b₁) (h2 : 2 ≤ b₁) :
    d + stepZ a b d ≠ b₁ := by
  unfold stepZ InShape at *
  split_ifs <;> omega

theorem newoff_in (a b d : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : InShape a b d) :
    -a ≤ d + stepZ a b d ∧ d + stepZ a b d ≤ b := by
  unfold stepZ InShape at *
  split_ifs <;> omega

/-- **Offsets within a stretch shorter than the ring name distinct nodes.** -/
theorem off_unique {n : ℕ} (g : ZMod n) (d d' L R : ℤ) (hLR : L + R < n) (h1 : -L ≤ d)
    (h2 : d ≤ R) (h3 : -L ≤ d') (h4 : d' ≤ R) (h : g + (d : ZMod n) = g + (d' : ZMod n)) :
    d = d' := by
  have h' : (d : ZMod n) = (d' : ZMod n) := add_left_cancel h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h'
  have : d' - d = 0 := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; constructor <;> omega)
  omega

/-! ## 2. Round robin, once more: the activation of a robot in a window -/

theorem rr_window {k : ℕ} {σ : RoundSchedule (Fin k)} (hRR : RoundRobin σ) (hk : 0 < k)
    (t1 : ℕ) (j : Fin k) : ∃ τ, t1 ≤ τ ∧ τ < t1 + k ∧ j ∈ σ τ ∧
      ∀ t, t1 ≤ t → t < t1 + k → j ∈ σ t → t = τ := by
  obtain ⟨π, hπ⟩ := hRR
  refine ⟨t1 + ((π.symm j).val + k - t1 % k) % k, Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · have := Nat.mod_lt ((π.symm j).val + k - t1 % k) hk; omega
  · rw [hπ _ (π.symm j) (window_hit (π.symm j).isLt), Equiv.apply_symm_apply]; rfl
  · intro t h1 h2 hj
    rw [hπ t ⟨t % k, Nat.mod_lt _ hk⟩ rfl, Set.mem_singleton_iff] at hj
    have hv : (π.symm j).val = t % k := by rw [hj, Equiv.symm_apply_apply]
    have := Nat.mod_lt ((π.symm j).val + k - t1 % k) hk
    apply window_unique hk h1 h2 (Nat.le_add_right _ _) (by omega)
    rw [window_hit (π.symm j).isLt, hv]

/-- **A node that no activated robot steps onto during a window is empty at its end.** -/
theorem empties {axes : GatherAxes} {w : RingInstance} {alg : RingProgram}
    (e : Execution axes w alg) (hRR : RoundRobin e.active) (hk : 0 < alg.robots) (t1 : ℕ)
    (L : ZMod w.n)
    (H : ∀ t, t1 ≤ t → t < t1 + alg.robots → ∀ j, j ∈ e.active t → e.pos (t + 1) j ≠ L) :
    ∀ j, e.pos (t1 + alg.robots) j ≠ L := by
  intro j
  obtain ⟨τ, h1, h2, hjτ, huniq⟩ := rr_window hRR hk t1 j
  have hlater : ∀ t, τ + 1 ≤ t → t ≤ t1 + alg.robots → e.pos t j = e.pos (τ + 1) j := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; rfl
    | succ t ht' ih =>
      intro hle
      have hidle : j ∉ e.active t := fun hj => by have := huniq t (by omega) (by omega) hj; omega
      rw [e.step_idle t j hidle, ih (by omega)]
  rw [hlater _ (by omega) le_rfl]
  exact H τ h1 h2 j hjτ

/-! ## 3. The contraction in an execution -/

/-- The configuration has the shape of task T4 (or T5) around `g`. -/
def Inv {n k : ℕ} (c : Fin k → ZMod n) (g : ZMod n) (a b : ℤ) : Prop :=
  ∃ D : Fin k → ℤ, (∀ j, c j = g + (D j : ZMod n)) ∧ SH D a b ∧ a + b + 3 ≤ (n : ℤ)

section exec

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)
  (hC : ContractRule (alg.move w.n)) (g : ZMod w.n)

include hm hRR hC in
/-- **One round of task T4** keeps the shape, with islands no larger; the activated robot moves
by `stepZ`. -/
theorem inv_step (t : ℕ) (a b : ℤ) (hI : Inv (e.pos t) g a b) (hne : 2 ≤ a ∨ 2 ≤ b) :
    ∃ a' b', Inv (e.pos (t + 1)) g a' b' ∧ a' ≤ a ∧ b' ≤ b ∧
      ∀ D : Fin alg.robots → ℤ, (∀ l, e.pos t l = g + (D l : ZMod w.n)) → SH D a b →
        ∀ j, j ∈ e.active t → e.pos (t + 1) j = g + ((D j + stepZ a b (D j) : ℤ) : ZMod w.n) := by
  obtain ⟨D, hD, hSH, hn⟩ := hI
  have hmove : ∀ D' : Fin alg.robots → ℤ, (∀ l, e.pos t l = g + (D' l : ZMod w.n)) → SH D' a b →
      ∀ j, j ∈ e.active t → e.pos (t + 1) j = g + ((D' j + stepZ a b (D' j) : ℤ) : ZMod w.n) := by
    intro D' hD' hSH' j hj
    have := e.step_active t j hj
    unfold dest at this; rw [hm] at this
    rw [this]
    exact hC _ (e.pos t) g D' a b hD' hSH' hn hne j (e.orient t j)
  obtain ⟨π, hπ⟩ := hRR
  have hk : 0 < alg.robots := by
    obtain ⟨d, hd⟩ := hSH.cover (-1) (by unfold InShape; have := hSH.ha; omega)
    exact Fin.pos d
  set j0 : Fin alg.robots := π ⟨t % alg.robots, Nat.mod_lt _ hk⟩
  have hact : e.active t = {j0} := hπ t _ rfl
  obtain ⟨a', b', hSH', ha', hb'⟩ := shape_step D a b hSH j0
  refine ⟨a', b', ⟨Function.update D j0 (D j0 + stepZ a b (D j0)), fun j => ?_, hSH', by omega⟩,
    ha', hb', hmove⟩
  by_cases hj : j = j0
  · subst hj; rw [Function.update_self]; exact hmove D hD hSH _ (by rw [hact]; rfl)
  · rw [Function.update_of_ne hj, e.step_idle t j (by rw [hact]; exact hj)]; exact hD j

include hm hRR hC in
/-- **One epoch of task T4**: either the shape `a = b = 1` is reached within the epoch, or after
it the shape is there with `a + b` smaller. -/
theorem inv_epoch (t1 : ℕ) (a b : ℤ) (hI : Inv (e.pos t1) g a b) (hne : 2 ≤ a ∨ 2 ≤ b) :
    (∃ t', t1 ≤ t' ∧ t' ≤ t1 + alg.robots ∧ Inv (e.pos t') g 1 1) ∨
      ∃ a' b', Inv (e.pos (t1 + alg.robots)) g a' b' ∧ a' + b' < a + b := by
  have hk : 0 < alg.robots := by
    obtain ⟨D, -, hSH, -⟩ := hI
    obtain ⟨d, -⟩ := hSH.cover (-1) (by unfold InShape; have := hSH.ha; omega)
    exact Fin.pos d
  -- along the window
  let Q : ℕ → Prop := fun t => (∃ t', t1 ≤ t' ∧ t' ≤ t ∧ Inv (e.pos t') g 1 1) ∨
    ∃ a' b', Inv (e.pos t) g a' b' ∧ a' ≤ a ∧ b' ≤ b ∧ (2 ≤ a' ∨ 2 ≤ b')
  have hQ : ∀ t, t1 ≤ t → Q t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inr ⟨a, b, hI, le_rfl, le_rfl, hne⟩
    | succ t ht ih =>
      rcases ih with ⟨t', h1, h2, h3⟩ | ⟨a', b', hI', ha', hb', hne'⟩
      · exact Or.inl ⟨t', h1, by omega, h3⟩
      · obtain ⟨a'', b'', hI'', ha'', hb'', -⟩ := inv_step e hm hRR hC g t a' b' hI' hne'
        have h1 : 1 ≤ a'' ∧ 1 ≤ b'' := by
          obtain ⟨_, _, hS, _⟩ := hI''; exact ⟨hS.ha, hS.hb⟩
        by_cases h11 : a'' = 1 ∧ b'' = 1
        · obtain ⟨rfl, rfl⟩ := h11
          exact Or.inl ⟨t + 1, by omega, le_rfl, hI''⟩
        · exact Or.inr ⟨a'', b'', hI'', by omega, by omega, by omega⟩
  by_cases hdone : ∃ t', t1 ≤ t' ∧ t' ≤ t1 + alg.robots ∧ Inv (e.pos t') g 1 1
  · exact Or.inl hdone
  · right
    push Not at hdone
    have hin : ∀ t, t1 ≤ t → t ≤ t1 + alg.robots → ∃ a' b', Inv (e.pos t) g a' b' ∧ a' ≤ a ∧
        b' ≤ b ∧ (2 ≤ a' ∨ 2 ≤ b') := fun t h1 h2 => by
      rcases hQ t h1 with ⟨t', h1', h2', h3'⟩ | h
      · exact absurd h3' (hdone t' h1' (by omega))
      · exact h
    obtain ⟨D0, hD0, hSH0, hn0⟩ := hI
    -- an active robot never lands on the outer end of an island that was at least two long
    have hland : ∀ (Z : ℤ), (∀ a' b' d, InShape a' b' d → a' ≤ a → b' ≤ b →
        d + stepZ a' b' d ≠ Z) → (-a ≤ Z ∧ Z ≤ b) →
        ∀ t, t1 ≤ t → t < t1 + alg.robots → ∀ j, j ∈ e.active t →
          e.pos (t + 1) j ≠ g + (Z : ZMod w.n) := by
      intro Z hZ hZr t h1 h2 j hj heq
      obtain ⟨a', b', ⟨D, hD, hSH, hn⟩, ha', hb', hne'⟩ := hin t h1 (by omega)
      obtain ⟨-, -, -, -, -, hmv⟩ := inv_step e hm hRR hC g t a' b' ⟨D, hD, hSH, hn⟩ hne'
      rw [hmv D hD hSH j hj] at heq
      have hin' := newoff_in a' b' (D j) hSH.ha hSH.hb (hSH.mem j)
      have hj' := hSH.mem j
      unfold InShape at hj'
      exact hZ a' b' (D j) (hSH.mem j) ha' hb'
        (off_unique g _ _ a b (by omega) (by omega) (by omega) hZr.1 hZr.2 heq)
    obtain ⟨a', b', ⟨D, hD, hSH, hn⟩, ha', hb', -⟩ := hin (t1 + alg.robots) (by omega) le_rfl
    refine ⟨a', b', ⟨D, hD, hSH, hn⟩, ?_⟩
    have hA : 2 ≤ a → a' < a := fun h2 => by
      have hempty := empties e hRR hk t1 _ (hland (-a)
        (fun a'' b'' d hd ha'' _ => newoff_ne_left a'' b'' a d hd ha'' h2)
        (by have := hSH0.hb; omega))
      by_contra hlt
      obtain ⟨j, hj⟩ := hSH.cover (-a) (by unfold InShape; left; omega)
      exact hempty j (by rw [hD j, hj])
    have hB : 2 ≤ b → b' < b := fun h2 => by
      have hempty := empties e hRR hk t1 _ (hland b
        (fun a'' b'' d hd _ hb'' => newoff_ne_right a'' b'' b d hd hb'' h2)
        (by have := hSH0.ha; omega))
      by_contra hlt
      obtain ⟨j, hj⟩ := hSH.cover b (by unfold InShape; right; have := hSH.hb; omega)
      exact hempty j (by rw [hD j, hj])
    rcases hne with h | h
    · have := hA h; omega
    · have := hB h; omega

include hm hRR hC in
/-- **Task T4 reaches the shape `a = b = 1`** within `a + b − 2` epochs. -/
theorem contract_reach : ∀ (Φ : ℕ) (t1 : ℕ) (a b : ℤ), a + b ≤ Φ + 2 → Inv (e.pos t1) g a b →
    ∃ t2, t1 ≤ t2 ∧ t2 ≤ t1 + alg.robots * Φ ∧ Inv (e.pos t2) g 1 1 := by
  intro Φ
  induction Φ with
  | zero =>
    intro t1 a b hab hI
    obtain ⟨D, hD, hSH, hn⟩ := hI
    have ha := hSH.ha; have hb := hSH.hb
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
    exact ⟨t1, le_rfl, by omega, D, hD, hSH, hn⟩
  | succ Φ ih =>
    intro t1 a b hab hI
    by_cases h11 : a = 1 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h11; exact ⟨t1, le_rfl, by omega, hI⟩
    · have hne : 2 ≤ a ∨ 2 ≤ b := by
        obtain ⟨_, _, hS, _⟩ := hI; have := hS.ha; have := hS.hb; omega
      rcases inv_epoch e hm hRR hC g t1 a b hI hne with ⟨t', h1, h2, h3⟩ | ⟨a', b', hI', hlt⟩
      · exact ⟨t', h1, by rw [Nat.mul_succ]; omega, h3⟩
      · obtain ⟨t2, h1, h2, h3⟩ := ih (t1 + alg.robots) a' b' (by push_cast at hab ⊢; omega) hI'
        exact ⟨t2, by omega, by rw [Nat.mul_succ]; omega, h3⟩

include hm hRR hC in
/-- **Tasks T4–T8**: from the shape of task T4 at round `t0`, with a rule that answers as
GATHERRING at the configurations of tasks T4–T8, every robot is on `g` from round
`t0 + k (a + b − 1)` on. -/
theorem contract_gathers (hF : FinalRule (alg.move w.n)) (t0 : ℕ) (a b : ℤ)
    (hI : Inv (e.pos t0) g a b) :
    ∀ t, t0 + alg.robots * ((a + b - 2).toNat + 1) ≤ t → ∀ j, e.pos t j = g := by
  obtain ⟨t2, h1, h2, D, hD, hSH, -⟩ :=
    contract_reach e hm hRR hC g (a + b - 2).toNat t0 a b (by omega) hI
  have hloc : ∀ j, e.pos t2 j = g - 1 ∨ e.pos t2 j = g + 1 := fun j => by
    rcases hSH.mem j with h | h
    · left; rw [hD j, show D j = -1 by omega]; push_cast; ring
    · right; rw [hD j, show D j = 1 by omega]; push_cast; ring
  have hl : ∃ j, e.pos t2 j = g - 1 := by
    obtain ⟨j, hj⟩ := hSH.cover (-1) (by unfold InShape; omega)
    exact ⟨j, by rw [hD j, hj]; push_cast; ring⟩
  have hr : ∃ j, e.pos t2 j = g + 1 := by
    obtain ⟨j, hj⟩ := hSH.cover 1 (by unfold InShape; omega)
    exact ⟨j, by rw [hD j, hj]; push_cast; ring⟩
  intro t ht
  apply final_gathers e hm hRR hF t2 g hloc hl hr t
  rw [Nat.mul_succ] at ht; omega

end exec

#print axioms contract_gathers

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRContract
