module

public import MobilityMatters.Survey.Gathering.ByzantineRoundRobinRowModel
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Gathering, variant `byzantine_round_robin`: `ToMax` gathers whenever `n ≥ 4 f²`

Hub task #7285. Source: F. Frei, Y. Sudo, K. Wada, *Byzantine Resilience of Robot Gathering under
Round-Robin Scheduling* ([Frei2026Byzantine], arXiv:2611.22631v1): the model §2 pp. 4–5, Algorithm 1
(`ToMax`) p. 5, Lemma 1 pp. 5–6, Theorem 1 p. 6.

**The program** is the paper's `ToMax` (`toMax`): go to a point of maximum multiplicity; on a tie, to
such a point other than the own one; stay only on the unique one. Ties among the other points
are resolved by a fixed choice on the local view, as Algorithm 1 allows ("any fixed deterministic
rule"). The program does not read the team size or the number of faults.

**The proof** follows the paper, on the sequence of landings. Let `z t` be the point where the robot
active at turn `t` lands. As every robot is active once in `k` turns, the configuration at time
`m + k` is the multiset `z m, …, z (m + k - 1)` (`mult_eq_occ`), so the run is a statement on
windows of length `k` of one sequence (`WindowRun`).

* `WindowRun.unique_after`: after a correct activation its landing point is the unique maximum;
  consecutive correct robots therefore land together (`WindowRun.consec`), the paper's blocks.
* `WindowRun.settled_unique` (Lemma 1): two correct robots that stop moving stop at the same point.
* `WindowRun.block_move`: if `2 f + 1` consecutive correct robots move, everybody gathers.
* `WindowRun.settled_majority`: otherwise more than half of the robots stop moving (the counting
  argument of Theorem 1), and `WindowRun.of_majority` gathers the others at their point.

| Source | Lean declaration | Status |
| --- | --- | --- |
| [Frei2026Byzantine] Algorithm 1 p. 5 | `toMax`, `toMax_spec` | DEFINED, PROVED |
| [Frei2026Byzantine] Lemma 1 pp. 5–6 | `WindowRun.settled_unique` | PROVED |
| [Frei2026Byzantine] Theorem 1 p. 6 | `obligation_Frei2026Byzantine_byzantine_round_robin_0` | PROVED |
| Survey colour optimality (zero colours) | `obligation_optimal_colours_byzantine_round_robin` | PROVED (the lower half is `Nat.zero_le`) |
| [Frei2026Byzantine] Theorems 2 and 3 pp. 7–8 | — | NOT STATED (no row) |

The rows bound no time: "finite" is eventual permanent gathering in every admitted run.
-/

namespace MobilityMatters.Survey.Gathering.RowsByzantineRoundRobin

/-! ## Counting in windows of a sequence -/

section Window

open scoped Classical in
/-- The number of times `s` in `[a, b)` with `Q s`. -/
noncomputable def cnt (Q : ℕ → Prop) (a b : ℕ) : ℕ := ((Finset.Ico a b).filter Q).card

/-- The number of times in `[a, b)` at which the sequence `z` takes the value `p`. -/
noncomputable abbrev occ {α : Type*} (z : ℕ → α) (a b : ℕ) (p : α) : ℕ := cnt (fun s => z s = p) a b

theorem cnt_add (Q : ℕ → Prop) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cnt Q a b + cnt Q b c = cnt Q a c := by
  classical
  unfold cnt
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c))]

theorem cnt_one_pos {Q : ℕ → Prop} {a : ℕ} (h : Q a) : cnt Q a (a + 1) = 1 := by
  classical
  have h1 : (Finset.Ico a (a + 1)).filter Q = {a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, -⟩; omega
    · rintro rfl; exact ⟨by omega, h⟩
  unfold cnt
  rw [h1, Finset.card_singleton]

theorem cnt_one_neg {Q : ℕ → Prop} {a : ℕ} (h : ¬ Q a) : cnt Q a (a + 1) = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hQ
  rw [Finset.mem_Ico] at hx
  have : x = a := by omega
  exact h (this ▸ hQ)

theorem cnt_le (Q : ℕ → Prop) (a b : ℕ) : cnt Q a b ≤ b - a := by
  classical
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (Nat.card_Ico a b).le

/-- Shifting a window of length `k` by one: the time `m` leaves and `m + k` enters. -/
theorem cnt_shift (Q : ℕ → Prop) (k m : ℕ) :
    cnt Q m (m + k) + cnt Q (m + k) (m + k + 1) =
      cnt Q m (m + 1) + cnt Q (m + 1) (m + 1 + k) := by
  have h1 := cnt_add Q (show m ≤ m + k by omega) (show m + k ≤ m + k + 1 by omega)
  have h2 := cnt_add Q (show m ≤ m + 1 by omega) (show m + 1 ≤ m + k + 1 by omega)
  rw [show m + 1 + k = m + k + 1 by omega]
  exact h1.trans h2.symm

theorem occ_two {α : Type*} (z : ℕ → α) {p q : α} (h : p ≠ q) (a b : ℕ) :
    occ z a b p + occ z a b q ≤ b - a := by
  classical
  unfold occ cnt
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun s _ h1 h2 => h (h1.symm.trans h2)), ← Nat.card_Ico a b]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))

theorem cnt_mono {Q R : ℕ → Prop} {a b : ℕ} (h : ∀ s, a ≤ s → s < b → Q s → R s) :
    cnt Q a b ≤ cnt R a b := by
  classical
  unfold cnt
  refine Finset.card_le_card fun s hs => ?_
  rw [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
  exact ⟨hs.1, h s hs.1.1 hs.1.2 hs.2⟩

/-- A window is covered by two predicates that cover its times. -/
theorem le_cnt_add_cnt {Q R : ℕ → Prop} {a b : ℕ} (h : ∀ s, a ≤ s → s < b → Q s ∨ R s) :
    b - a ≤ cnt Q a b + cnt R a b := by
  classical
  unfold cnt
  rw [← Nat.card_Ico a b]
  refine (Finset.card_le_card fun s hs => ?_).trans (Finset.card_union_le _ _)
  have hs' := Finset.mem_Ico.1 hs
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  exact (h s hs'.1 hs'.2).imp (fun h => ⟨hs, h⟩) (fun h => ⟨hs, h⟩)

/-- All the windows of length `k` count a `k`-periodic predicate the same number of times. -/
theorem cnt_periodic {Q : ℕ → Prop} {k : ℕ} (h : ∀ m, Q (m + k) ↔ Q m) (m m' : ℕ) :
    cnt Q m (m + k) = cnt Q m' (m' + k) := by
  have h0 : ∀ m, cnt Q m (m + k) = cnt Q 0 (0 + k) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hs := cnt_shift Q k m
      by_cases hQ : Q m
      · rw [cnt_one_pos hQ, cnt_one_pos ((h m).2 hQ)] at hs; omega
      · rw [cnt_one_neg hQ, cnt_one_neg (fun h' => hQ ((h m).1 h'))] at hs; omega
  rw [h0 m, h0 m']

end Window

/-! ## The sequence of landings of a round-robin run of `ToMax` -/

/-- The landings of a round-robin run of `ToMax` by `k` robots, `byz s` being the turns of the
Byzantine robots: the robot active at time `m + k` stands at `z m` in the configuration
`z m, …, z (m + k - 1)`, and, when it is correct, it lands at a point of maximum multiplicity, at its
own one only if that is the unique one. -/
structure WindowRun {α : Type*} (k : ℕ) (byz : ℕ → Prop) (z : ℕ → α) : Prop where
  period : ∀ m, byz (m + k) ↔ byz m
  max : ∀ m, ¬ byz m → ∀ p, occ z m (m + k) p ≤ occ z m (m + k) (z (m + k))
  strict : ∀ m, ¬ byz m → z (m + k) = z m → ∀ p, p ≠ z (m + k) →
    occ z m (m + k) p < occ z m (m + k) (z (m + k))

/-- The robot of turn `s` stops moving. -/
def Settled {α : Type*} (k : ℕ) (z : ℕ → α) (s : ℕ) : Prop :=
  ∃ p, ∃ T, ∀ t, T ≤ t → t % k = s % k → z t = p

namespace WindowRun

variable {α : Type*} {k : ℕ} {byz : ℕ → Prop} {z : ℕ → α}

theorem byz_mul (W : WindowRun k byz z) (r n : ℕ) : byz (r + n * k) ↔ byz r := by
  induction n with
  | zero => simp
  | succ n ih => rw [show r + (n + 1) * k = r + n * k + k by ring, W.period, ih]

theorem byz_mod (W : WindowRun k byz z) (s : ℕ) : byz (s % k) ↔ byz s := by
  have h := W.byz_mul (s % k) (s / k)
  rw [show s % k + s / k * k = s from Nat.mod_add_div' s k] at h
  exact h.symm

/-- After a correct activation, the landing point is the unique point of maximum multiplicity. -/
theorem unique_after (W : WindowRun k byz z) {m : ℕ} (hm : ¬ byz m) {p : α} (hp : p ≠ z (m + k)) :
    occ z (m + 1) (m + 1 + k) p < occ z (m + 1) (m + 1 + k) (z (m + k)) := by
  have h1 := cnt_shift (fun s => z s = p) k m
  have h2 := cnt_shift (fun s => z s = z (m + k)) k m
  have h3 := W.max m hm p
  rw [cnt_one_neg (Q := fun s => z s = p) (a := m + k) (fun h => hp h.symm)] at h1
  rw [cnt_one_pos (Q := fun s => z s = z (m + k)) (a := m + k) rfl] at h2
  unfold occ at *
  by_cases hs : z (m + k) = z m
  · have h4 := W.strict m hm hs p hp
    unfold occ at h4
    rw [cnt_one_pos (Q := fun s => z s = z (m + k)) (a := m) hs.symm] at h2
    omega
  · rw [cnt_one_neg (Q := fun s => z s = z (m + k)) (a := m) (fun h => hs h.symm)] at h2
    omega

/-- A correct robot goes to a unique point of maximum multiplicity. -/
theorem to_unique (W : WindowRun k byz z) {m : ℕ} (hm : ¬ byz m) {q : α}
    (h : ∀ p, p ≠ q → occ z m (m + k) p < occ z m (m + k) q) : z (m + k) = q := by
  by_contra hne
  have h1 := h _ hne
  have h2 := W.max m hm q
  omega

theorem of_majority (W : WindowRun k byz z) {m : ℕ} (hm : ¬ byz m) {q : α}
    (h : k < 2 * occ z m (m + k) q) : z (m + k) = q := by
  refine W.to_unique hm fun p hp => ?_
  have := occ_two z hp m (m + k)
  omega

/-- Consecutive correct robots land at the same point. -/
theorem consec (W : WindowRun k byz z) {m : ℕ} (hm : ¬ byz m) (hm' : ¬ byz (m + 1)) :
    z (m + 1 + k) = z (m + k) :=
  W.to_unique hm' fun _ hp => W.unique_after hm hp

theorem consec_many (W : WindowRun k byz z) {m n : ℕ} (h : ∀ i, i ≤ n → ¬ byz (m + i)) :
    ∀ i, i ≤ n → z (m + i + k) = z (m + k) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    exact (W.consec (h i (by omega)) (h (i + 1) hi)).trans (ih (by omega))

/-- Once the correct robots stand at one point, they stay there: `2 f < k`. -/
theorem stay (W : WindowRun k byz z) {f : ℕ} (hf : ∀ m, cnt byz m (m + k) ≤ f) (hfk : 2 * f < k)
    {m : ℕ} {p : α} (H : ∀ s, m ≤ s → s < m + k → ¬ byz s → z s = p) :
    ∀ t, m ≤ t → ¬ byz t → z t = p := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht hb
    by_cases h : t < m + k
    · exact H t ht h hb
    · obtain ⟨m1, rfl⟩ : ∃ m1, t = m1 + k := ⟨t - k, by omega⟩
      have hb1 : ¬ byz m1 := fun h' => hb ((W.period m1).2 h')
      apply W.of_majority hb1
      have h1 : m1 + k - m1 ≤ cnt byz m1 (m1 + k) + occ z m1 (m1 + k) p :=
        le_cnt_add_cnt fun s h1 h2 => by
          by_cases hs : byz s
          · exact Or.inl hs
          · exact Or.inr (ih s (by omega) (by omega) hs)
      have h2 := hf m1
      omega

/-- **A move of `2 f + 1` consecutive correct robots gathers everybody** (proof of Theorem 1). -/
theorem block_move (W : WindowRun k byz z) {f : ℕ} (hf : ∀ m, cnt byz m (m + k) ≤ f)
    (hfk : 2 * f < k) {m₀ : ℕ} (hc : ∀ i, i ≤ 2 * f → ¬ byz (m₀ + i))
    (hmove : z (m₀ + k + k) ≠ z (m₀ + k)) :
    ∀ t, m₀ + k + k ≤ t → ¬ byz t → z t = z (m₀ + k + k) := by
  obtain ⟨M, hM⟩ : ∃ M, M = m₀ + k := ⟨_, rfl⟩
  have hcM : ∀ i, i ≤ 2 * f → ¬ byz (M + i) := fun i hi h => hc i hi (by
    rw [hM, show m₀ + k + i = m₀ + i + k by omega] at h
    exact (W.period _).1 h)
  have hold : ∀ i, i ≤ 2 * f → z (M + i) = z M := fun i hi => by
    rw [hM, show m₀ + k + i = m₀ + i + k by omega]
    exact W.consec_many hc i hi
  have hnew := W.consec_many hcM
  rw [← hM] at hmove ⊢
  obtain ⟨p, hp⟩ : ∃ p, p = z (M + k) := ⟨_, rfl⟩
  rw [← hp] at hmove hnew ⊢
  have stepA : ∀ i, i ≤ 2 * f + 1 → ∀ q, q ≠ p →
      occ z (M + i) (M + i + k) q + i ≤ occ z (M + i) (M + i + k) p := by
    intro i
    induction i with
    | zero =>
      intro _ q _
      have := W.max M (hcM 0 (by omega)) q
      rw [← hp] at this
      simpa using this
    | succ i ih =>
      intro hi q hq
      have h0 := ih (by omega) q hq
      have hn := hnew i (by omega)
      have ho := hold i (by omega)
      have h1 := cnt_shift (fun s => z s = q) k (M + i)
      have h2 := cnt_shift (fun s => z s = p) k (M + i)
      rw [cnt_one_neg (Q := fun s => z s = q) (a := M + i + k)
        (fun h => hq (h.symm.trans hn))] at h1
      rw [cnt_one_pos (Q := fun s => z s = p) (a := M + i + k) hn,
        cnt_one_neg (Q := fun s => z s = p) (a := M + i)
          (fun h => hmove (h.symm.trans ho))] at h2
      unfold occ at *
      rw [show M + (i + 1) = M + i + 1 by omega]
      omega
  have stepB : ∀ d, 2 * f + 1 + d ≤ k →
      (∀ q, q ≠ p → occ z (M + (2 * f + 1) + d) (M + (2 * f + 1) + d + k) q + (2 * f + 1) ≤
        occ z (M + (2 * f + 1) + d) (M + (2 * f + 1) + d + k) p +
          2 * cnt byz (M + (2 * f + 1)) (M + (2 * f + 1) + d)) ∧
      ∀ s, M ≤ s → s < M + (2 * f + 1) + d → ¬ byz s → z (s + k) = p := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun q hq => ?_, fun s h1 h2 _ => ?_⟩
      · have := stepA (2 * f + 1) le_rfl q hq
        simp only [Nat.add_zero]
        omega
      · obtain ⟨i, rfl⟩ : ∃ i, s = M + i := ⟨s - M, by omega⟩
        exact hnew i (by omega)
    | succ d ih =>
      intro hd
      obtain ⟨hA, hB⟩ := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, m = M + (2 * f + 1) + d := ⟨_, rfl⟩
      have hb := cnt_add byz (show M + (2 * f + 1) ≤ m by omega) (show m ≤ m + 1 by omega)
      have hbf : cnt byz (M + (2 * f + 1)) m ≤ f := by
        have h1 := cnt_add byz (show M ≤ M + (2 * f + 1) by omega)
          (show M + (2 * f + 1) ≤ m by omega)
        have h2 := cnt_add byz (show M ≤ m by omega) (show m ≤ M + k by omega)
        have h3 := hf M
        omega
      rw [show M + (2 * f + 1) + (d + 1) = m + 1 by omega]
      rw [← hm] at hA hB
      by_cases hbz : byz m
      · rw [cnt_one_pos hbz] at hb
        refine ⟨fun q hq => ?_, fun s h1 h2 h3 => ?_⟩
        · have h0 := hA q hq
          have h1 := cnt_shift (fun s => z s = q) k m
          have h2 := cnt_shift (fun s => z s = p) k m
          have h3 := cnt_le (fun s => z s = q) (m + k) (m + k + 1)
          have h4 := cnt_le (fun s => z s = p) m (m + 1)
          unfold occ at *
          omega
        · refine hB s h1 ?_ h3
          have : s ≠ m := fun h => h3 (h ▸ hbz)
          omega
      · rw [cnt_one_neg hbz] at hb
        have hz : z (m + k) = p := W.to_unique hbz fun q hq => by
          have := hA q hq
          omega
        refine ⟨fun q hq => ?_, fun s h1 h2 h3 => ?_⟩
        · have h0 := hA q hq
          have h1 := cnt_shift (fun s => z s = q) k m
          have h2 := cnt_shift (fun s => z s = p) k m
          have h4 := cnt_le (fun s => z s = p) m (m + 1)
          rw [cnt_one_neg (Q := fun s => z s = q) (a := m + k)
            (fun h => hq (h.symm.trans hz))] at h1
          rw [cnt_one_pos (Q := fun s => z s = p) (a := m + k) hz] at h2
          unfold occ at *
          omega
        · by_cases hs : s = m
          · rw [hs]; exact hz
          · exact hB s h1 (by omega) h3
  refine W.stay hf hfk fun s h1 h2 h3 => ?_
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + k := ⟨s - k, by omega⟩
  exact (stepB (k - (2 * f + 1)) (by omega)).2 s' (by omega) (by omega)
    (fun h => h3 ((W.period _).2 h))

/-- **[Frei2026Byzantine] Lemma 1**: two correct robots that stop moving stop at the same point. -/
theorem settled_unique (W : WindowRun k byz z) (hk : 0 < k) {s₁ s₂ : ℕ} (hs₁ : ¬ byz s₁)
    (hs₂ : ¬ byz s₂) {T : ℕ} {p₁ p₂ : α} (h₁ : ∀ t, T ≤ t → t % k = s₁ % k → z t = p₁)
    (h₂ : ∀ t, T ≤ t → t % k = s₂ % k → z t = p₂) : p₁ = p₂ := by
  by_contra hne
  have hTk : T ≤ T * k := Nat.le_mul_of_pos_right T hk
  have hl₁ : s₁ % k < k := Nat.mod_lt _ hk
  have hl₂ : s₂ % k < k := Nat.mod_lt _ hk
  have hmod : s₁ % k ≠ s₂ % k := fun h => hne (by
    rw [← h₁ (s₁ % k + T * k) (by omega) (by simp), ← h₂ (s₁ % k + T * k) (by omega) (by simp [h])])
  obtain ⟨a, haT, ha⟩ : ∃ a, T ≤ a ∧ a = s₁ % k + T * k := ⟨_, by omega, rfl⟩
  obtain ⟨b, hab, hba, hb⟩ : ∃ b, a < b ∧ b < a + k ∧ b % k = s₂ % k := by
    rcases lt_or_gt_of_ne hmod with h | h
    · exact ⟨s₂ % k + T * k, by omega, by omega, by simp⟩
    · exact ⟨s₂ % k + T * k + k, by omega, by omega, by simp⟩
  have ha' : a % k = s₁ % k := by rw [ha]; simp
  have hbyzA : ∀ r, ¬ byz (a + r * k) := fun r h => hs₁ (by
    rw [W.byz_mul, ← W.byz_mod, ha', W.byz_mod] at h; exact h)
  have hbyzB : ∀ r, ¬ byz (b + r * k) := fun r h => hs₂ (by
    rw [W.byz_mul, ← W.byz_mod, hb, W.byz_mod] at h; exact h)
  have hzA : ∀ r, z (a + r * k) = p₁ := fun r => h₁ _ (by omega) (by simp [ha'])
  have hzB : ∀ r, z (b + r * k) = p₂ := fun r => h₂ _ (by omega) (by simp [hb])
  have key : ∀ r, occ z (a + r * k) (b + r * k) p₁ + r ≤
      occ z (a + r * k) (b + r * k) p₂ + occ z a b p₁ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have ea : a + (r + 1) * k = a + r * k + k := by ring
      have eb : b + (r + 1) * k = b + r * k + k := by ring
      have hza := hzA (r + 1)
      have hzb := hzB (r + 1)
      rw [ea] at hza
      rw [eb] at hzb
      have hA := W.strict _ (hbyzA r) (hza.trans (hzA r).symm) p₂
        (fun h => hne (hza.symm.trans h.symm))
      have hB := W.strict _ (hbyzB r) (hzb.trans (hzB r).symm) p₁
        (fun h => hne (h.trans hzb))
      rw [hza] at hA
      rw [hzb] at hB
      rw [ea, eb]
      have add : ∀ p, occ z (a + r * k) (b + r * k) p + occ z (b + r * k) (b + r * k + k) p =
          occ z (a + r * k) (a + r * k + k) p + occ z (a + r * k + k) (b + r * k + k) p := fun p =>
        (cnt_add _ (by omega) (by omega)).trans (cnt_add _ (by omega) (by omega)).symm
      have e1 := add p₁
      have e2 := add p₂
      omega
  have h1 := key (occ z a b p₁ + (b - a) + 1)
  have h2 := cnt_le (fun s => z s = p₂) (a + (occ z a b p₁ + (b - a) + 1) * k)
    (b + (occ z a b p₁ + (b - a) + 1) * k)
  unfold occ at *
  omega

/-- The robots of consecutive correct turns stop moving together. -/
theorem settled_succ (W : WindowRun k byz z) {s : ℕ} (h : ¬ byz s) (h' : ¬ byz (s + 1)) :
    Settled k z s ↔ Settled k z (s + 1) := by
  have key : ∀ m, k ≤ m → m % k = s % k → z (m + 1) = z m := by
    intro m hm hms
    obtain ⟨m1, rfl⟩ : ∃ m1, m = m1 + k := ⟨m - k, by omega⟩
    rw [Nat.add_mod_right] at hms
    have hb : ¬ byz m1 := by rw [← W.byz_mod, hms, W.byz_mod]; exact h
    have hb' : ¬ byz (m1 + 1) := by
      rw [← W.byz_mod, show (m1 + 1) % k = (s + 1) % k from Nat.ModEq.add_right 1 hms, W.byz_mod]
      exact h'
    have := W.consec hb hb'
    rwa [show m1 + 1 + k = m1 + k + 1 by omega] at this
  constructor
  · rintro ⟨p, T, hT⟩
    refine ⟨p, T + k + 1, fun t ht hts => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have hms : m % k = s % k := Nat.ModEq.add_right_cancel' 1 hts
    rw [key m (by omega) hms]
    exact hT m (by omega) hms
  · rintro ⟨p, T, hT⟩
    refine ⟨p, T + k, fun t ht hts => ?_⟩
    rw [← key t (by omega) hts]
    exact hT (t + 1) (by omega) (Nat.ModEq.add_right 1 hts)

theorem settled_run (W : WindowRun k byz z) {s n : ℕ} (h : ∀ i, i ≤ n → ¬ byz (s + i)) :
    ∀ i, i ≤ n → (Settled k z s ↔ Settled k z (s + i)) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    exact (ih (by omega)).trans (W.settled_succ (h i (by omega)) (h (i + 1) hi))

theorem settled_period (s : ℕ) : Settled k z (s + k) ↔ Settled k z s := by
  unfold Settled
  rw [Nat.add_mod_right]

/-- In a run that does not gather, `2 f + 1` consecutive correct robots stop moving. -/
theorem settled_of_long (W : WindowRun k byz z) (hk : 0 < k) {f : ℕ}
    (hf : ∀ m, cnt byz m (m + k) ≤ f) (hfk : 2 * f < k)
    (hng : ¬ ∃ T, ∃ p, ∀ t, T ≤ t → ¬ byz t → z t = p) {s : ℕ}
    (hc : ∀ i, i ≤ 2 * f → ¬ byz (s + i)) : Settled k z s := by
  have key : ∀ m, m % k = s % k → z (m + k + k) = z (m + k) := by
    intro m hm
    by_contra hmove
    refine hng ⟨_, _, W.block_move hf hfk (fun i hi => ?_) hmove⟩
    rw [← W.byz_mod, show (m + i) % k = (s + i) % k from Nat.ModEq.add_right i hm, W.byz_mod]
    exact hc i hi
  have hr : ∀ n, z (s % k + n * k + k) = z (s % k + k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show s % k + (n + 1) * k + k = s % k + n * k + k + k by ring, key _ (by simp), ih]
  refine ⟨z (s % k + k), k, fun t ht hts => ?_⟩
  have h1 : 1 ≤ t / k := (Nat.one_le_div_iff hk).2 ht
  obtain ⟨n, hn⟩ : ∃ n, t / k = n + 1 := ⟨t / k - 1, by omega⟩
  have h2 := Nat.mod_add_div' t k
  rw [hn, hts] at h2
  rw [← h2, ← hr n]
  congr 1
  ring

/-- **The counting argument of Theorem 1**: in a run that does not gather, with at least one
Byzantine robot, more than half of the robots are correct and stop moving. -/
theorem settled_majority (W : WindowRun k byz z) (hk : 0 < k) {f : ℕ}
    (hf : ∀ m, cnt byz m (m + k) ≤ f) (hfk : 2 * f < k) (h4 : 4 * f ^ 2 ≤ k)
    (hng : ¬ ∃ T, ∃ p, ∀ t, T ≤ t → ¬ byz t → z t = p) {b₀ : ℕ} (hb₀ : byz b₀) (m : ℕ) :
    k < 2 * cnt (fun s => ¬ byz s ∧ Settled k z s) m (m + k) := by
  classical
  rw [cnt_periodic (fun s => by rw [W.period, settled_period]) m (b₀ + 1)]
  obtain ⟨A, hA⟩ : ∃ A, A = b₀ + 1 := ⟨_, rfl⟩
  rw [← hA]
  have hlast : byz (b₀ + k) := (W.period b₀).2 hb₀
  -- the next Byzantine turn
  have hnext : ∀ t, ∃ b, t < A + k → t ≤ b ∧ b < A + k ∧ byz b ∧ ∀ s, t ≤ s → s < b → ¬ byz s := by
    intro t
    by_cases ht : t < A + k
    · have hex : ∃ b, t ≤ b ∧ byz b := ⟨b₀ + k, by omega, hlast⟩
      refine ⟨Nat.find hex, fun _ => ⟨(Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2, ?_⟩⟩
      · have := Nat.find_min' hex ⟨show t ≤ b₀ + k by omega, hlast⟩
        omega
      · intro s h1 h2 h3
        exact Nat.find_min hex h2 ⟨h1, h3⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose nb hnb using hnext
  set I := Finset.Ico A (A + k) with hI
  set B := I.filter byz with hB
  set U := I.filter fun s => ¬ byz s ∧ ¬ Settled k z s with hU
  set S := U.image nb with hS
  set h := cnt (fun s => ¬ byz s ∧ Settled k z s) A (A + k) with hh
  have hBf : B.card ≤ f := by
    have := hf A
    unfold cnt at this
    convert this
  have hB1 : b₀ + k ∈ B := by
    rw [hB, Finset.mem_filter, hI, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hlast⟩
  have hf1 : 1 ≤ f := (Finset.card_pos.2 ⟨_, hB1⟩).trans_le hBf
  have hSB : S ⊆ B := by
    intro b hb
    rw [hS, Finset.mem_image] at hb
    obtain ⟨t, ht, rfl⟩ := hb
    rw [hU, Finset.mem_filter, hI, Finset.mem_Ico] at ht
    obtain ⟨h1, h2, h3, -⟩ := hnb t ht.1.2
    rw [hB, Finset.mem_filter, hI, Finset.mem_Ico]
    exact ⟨⟨by omega, h2⟩, h3⟩
  have hUS : U.card ≤ S.card * (2 * f) := by
    have hsub : U ⊆ S.biUnion fun b => Finset.Ico (b - 2 * f) b := by
      intro t ht
      have ht' := ht
      rw [hU, Finset.mem_filter, hI, Finset.mem_Ico] at ht
      obtain ⟨h1, h2, h3, h5⟩ := hnb t ht.1.2
      rw [Finset.mem_biUnion]
      refine ⟨nb t, Finset.mem_image_of_mem nb ht', ?_⟩
      rw [Finset.mem_Ico]
      have hne : t ≠ nb t := fun h => ht.2.1 (h ▸ h3)
      refine ⟨?_, by omega⟩
      by_contra hlong
      exact ht.2.2 (W.settled_of_long hk hf hfk hng fun i hi => h5 _ (by omega) (by omega))
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_)
    rw [Nat.card_Ico]
    omega
  have hcover : k ≤ B.card + U.card + h := by
    have hIc : I.card = k := by rw [hI, Nat.card_Ico]; omega
    have hh' : h = (I.filter fun s => ¬ byz s ∧ Settled k z s).card := by
      rw [hh]; unfold cnt; congr
    rw [hh']
    refine hIc.symm.le.trans ((Finset.card_le_card (t := B ∪ U ∪ I.filter fun s => ¬ byz s ∧ Settled k z s)
      fun s hs => ?_).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
    rw [Finset.mem_union, Finset.mem_union, hB, hU, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    by_cases h1 : byz s
    · exact Or.inl (Or.inl ⟨hs, h1⟩)
    · by_cases h2 : Settled k z s
      · exact Or.inr ⟨hs, h1, h2⟩
      · exact Or.inl (Or.inr ⟨hs, h1, h2⟩)
  -- some correct robot stops moving
  have hpos : 0 < h := by
    by_contra h0
    have h1 : S.card * (2 * f) ≤ f * (2 * f) :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card hSB).trans hBf)
    nlinarith
  obtain ⟨j, hj⟩ : (I.filter fun s => ¬ byz s ∧ Settled k z s).Nonempty := by
    rw [← Finset.card_pos]
    have hh' : h = (I.filter fun s => ¬ byz s ∧ Settled k z s).card := by
      rw [hh]; unfold cnt; congr
    omega
  rw [Finset.mem_filter, hI, Finset.mem_Ico] at hj
  obtain ⟨hj1, hj2, hj3, hj5⟩ := hnb j hj.1.2
  -- its block contributes no moving robot
  have hnotS : nb j ∉ S := by
    intro hmem
    rw [hS, Finset.mem_image] at hmem
    obtain ⟨t, ht, htj⟩ := hmem
    rw [hU, Finset.mem_filter, hI, Finset.mem_Ico] at ht
    obtain ⟨ht1, ht2, ht3, ht5⟩ := hnb t ht.1.2
    have hjne : j ≠ nb j := fun h => hj.2.1 (h ▸ hj3)
    have htne : t ≠ nb t := fun h => ht.2.1 (h ▸ ht3)
    rcases le_total t j with hle | hle
    · have := W.settled_run (s := t) (n := j - t) (fun i hi => ht5 _ (by omega) (by omega))
        (j - t) le_rfl
      rw [show t + (j - t) = j by omega] at this
      exact ht.2.2 (this.2 hj.2.2)
    · have := W.settled_run (s := j) (n := t - j) (fun i hi => hj5 _ (by omega) (by omega))
        (t - j) le_rfl
      rw [show j + (t - j) = t by omega] at this
      exact ht.2.2 (this.1 hj.2.2)
  have hjB : nb j ∈ B := by
    rw [hB, Finset.mem_filter, hI, Finset.mem_Ico]
    exact ⟨⟨by omega, hj2⟩, hj3⟩
  have hSlt : S.card < B.card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hSB).2 ⟨nb j, hjB, hnotS⟩)
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have h1 : S.card * (2 * (g + 1)) ≤ g * (2 * (g + 1)) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **[Frei2026Byzantine] Theorem 1 on the sequence of landings**: for `4 f² ≤ k`, from some time on
every correct robot lands at one point. -/
theorem gathers (W : WindowRun k byz z) (hk : 0 < k) {f : ℕ}
    (hf : ∀ m, cnt byz m (m + k) ≤ f) (h4 : 4 * f ^ 2 ≤ k) :
    ∃ T, ∃ p, ∀ t, T ≤ t → ¬ byz t → z t = p := by
  have hfk : 2 * f < k := by
    rcases Nat.eq_zero_or_pos f with h | h
    · omega
    · nlinarith
  by_contra hng
  by_cases hex : ∃ b, byz b
  · obtain ⟨b₀, hb₀⟩ := hex
    have hmaj := W.settled_majority hk hf hfk h4 hng hb₀
    obtain ⟨j, hj, hjS⟩ : ∃ j, ¬ byz j ∧ Settled k z j := by
      by_contra hnone
      have h0 : cnt (fun s => ¬ byz s ∧ Settled k z s) 0 (0 + k) = 0 := by
        unfold cnt
        refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun s hs => ?_)
        simp only [Finset.mem_filter] at hs
        exact hnone ⟨s, hs.2⟩
      have := hmaj 0
      omega
    obtain ⟨q, Tq, hq⟩ := hjS
    have hall : ∀ r, ∃ T, ¬ byz r ∧ Settled k z r → ∀ t, T ≤ t → t % k = r % k → z t = q := by
      intro r
      by_cases hr : ¬ byz r ∧ Settled k z r
      · obtain ⟨hr1, p, T, hp⟩ := hr
        refine ⟨T, fun _ => ?_⟩
        have : p = q := W.settled_unique hk hr1 hj (T := T + Tq)
          (fun t ht => hp t (by omega)) (fun t ht => hq t (by omega))
        exact this ▸ hp
      · exact ⟨0, fun h => absurd h hr⟩
    choose T hT using hall
    refine hng ⟨(Finset.range k).sup T + k, q, fun t ht hb => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, t = m + k := ⟨t - k, by omega⟩
    apply W.of_majority (fun h => hb ((W.period m).2 h))
    refine (hmaj m).trans_le (Nat.mul_le_mul_left 2 (cnt_mono fun s hs _ hS => ?_))
    have hl : s % k < k := Nat.mod_lt _ hk
    have hsup : T (s % k) ≤ (Finset.range k).sup T :=
      Finset.le_sup (f := T) (Finset.mem_range.2 hl)
    refine hT (s % k) ⟨fun h => hS.1 ((W.byz_mod s).1 h), ?_⟩ s (by omega) (Nat.mod_mod s k).symm
    have h1 := hS.2
    unfold Settled at h1 ⊢
    rwa [Nat.mod_mod]
  · refine hng ⟨k, z (0 + k), fun t ht _ => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, t = 0 + i + k := ⟨t - k, by omega⟩
    exact W.consec_many (n := i) (fun i _ h => hex ⟨_, h⟩) i le_rfl

end WindowRun

/-! ## From configurations to landings -/

section Robots

variable {α : Type*} {k : ℕ}

open scoped Classical in
/-- The multiplicity of the point `p` in the configuration `c`. -/
noncomputable def mult (c : Fin k → α) (p : α) : ℕ := (Finset.univ.filter fun j => c j = p).card

/-- `y` is a destination of `ToMax` for the robot `i` in the configuration `c`: a point of maximum
multiplicity, and the own point only if it is the unique one. -/
def ToMaxMove (c : Fin k → α) (i : Fin k) (y : α) : Prop :=
  (∀ p, mult c p ≤ mult c y) ∧ (y = c i → ∀ p, p ≠ y → mult c p < mult c y)

/-- The robot active at turn `t` in the cyclic order `π`. -/
def turn (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k := π ⟨t % k, Nat.mod_lt t hk⟩

theorem turn_inj {hk : 0 < k} {π : Equiv.Perm (Fin k)} {s t : ℕ} (h : turn hk π s = turn hk π t) :
    s % k = t % k := by
  have := π.injective h
  exact congrArg Fin.val this

theorem turn_congr {hk : 0 < k} {π : Equiv.Perm (Fin k)} {s t : ℕ} (h : s % k = t % k) :
    turn hk π s = turn hk π t := by
  unfold turn
  congr 1
  exact Fin.ext h

/-- Two turns of the same robot are at least `k` apart. -/
theorem turn_ne {hk : 0 < k} {π : Equiv.Perm (Fin k)} {s t : ℕ} (h1 : s < t) (h2 : t < s + k) :
    turn hk π s ≠ turn hk π t := by
  intro h
  have h3 : k ∣ t - s := (Nat.modEq_iff_dvd' h1.le).1 (turn_inj h)
  have := Nat.le_of_dvd (by omega) h3
  omega

/-- Every robot is active once in every window of `k` turns. -/
theorem exists_turn (hk : 0 < k) (π : Equiv.Perm (Fin k)) (m : ℕ) (i : Fin k) :
    ∃ s, m ≤ s ∧ s < m + k ∧ turn hk π s = i := by
  have h : (π.symm i).val ∈ (Finset.Ico m (m + k)).image (· % k) := by
    rw [Nat.image_Ico_mod]
    exact Finset.mem_range.2 (π.symm i).isLt
  obtain ⟨s, hs, hsi⟩ := Finset.mem_image.1 h
  rw [Finset.mem_Ico] at hs
  refine ⟨s, hs.1, hs.2, ?_⟩
  unfold turn
  rw [show (⟨s % k, Nat.mod_lt s hk⟩ : Fin k) = π.symm i from Fin.ext hsi]
  simp

variable {hk : 0 < k} {π : Equiv.Perm (Fin k)} {pos : ℕ → Fin k → α}

/-- A robot stays where it landed until its next turn. -/
theorem pos_window (hstay : ∀ t i, i ≠ turn hk π t → pos (t + 1) i = pos t i) {m s : ℕ}
    (h1 : m ≤ s) (h2 : s < m + k) : pos (m + k) (turn hk π s) = pos (s + 1) (turn hk π s) := by
  have key : ∀ d, d + 1 ≤ k → pos (s + 1 + d) (turn hk π s) = pos (s + 1) (turn hk π s) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [← ih (by omega)]
      exact hstay (s + 1 + d) _ (turn_ne (by omega) (by omega))
  have := key (m + k - (s + 1)) (by omega)
  rwa [show s + 1 + (m + k - (s + 1)) = m + k by omega] at this

/-- The configuration at time `m + k` is the multiset of the last `k` landings. -/
theorem mult_eq_occ (hstay : ∀ t i, i ≠ turn hk π t → pos (t + 1) i = pos t i) (m : ℕ) (p : α) :
    mult (pos (m + k)) p = occ (fun t => pos (t + 1) (turn hk π t)) m (m + k) p := by
  classical
  unfold mult occ cnt
  symm
  refine Finset.card_bij (fun s _ => turn hk π s) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_Ico] at hs
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (pos_window hstay hs.1.1 hs.1.2).trans hs.2⟩
  · intro s hs t ht hst
    rw [Finset.mem_filter, Finset.mem_Ico] at hs ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact turn_ne h (by omega) hst
    · exact turn_ne h (by omega) hst.symm
  · intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨s, h1, h2, rfl⟩ := exists_turn hk π m i
    refine ⟨s, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨h1, h2⟩, (pos_window hstay h1 h2).symm.trans hi.2⟩

/-- **[Frei2026Byzantine] Theorem 1**, on the positions: in a round-robin run in which the robots
outside `F` follow `ToMax`, and those of `F` land anywhere at their turns, the robots outside `F`
gather at one point and stay there, when `4 |F|² ≤ k`. -/
theorem toMax_gathers (F : Set (Fin k)) (hF : 4 * F.ncard ^ 2 ≤ k)
    (hstay : ∀ t i, i ≠ turn hk π t → pos (t + 1) i = pos t i)
    (hmove : ∀ t, turn hk π t ∉ F →
      ToMaxMove (pos t) (turn hk π t) (pos (t + 1) (turn hk π t))) :
    ∃ T, ∃ p, ∀ t, T ≤ t → ∀ i, i ∉ F → pos t i = p := by
  classical
  have hper : ∀ m, turn hk π (m + k) = turn hk π m := fun m => turn_congr (Nat.add_mod_right m k)
  have W : WindowRun k (fun s => turn hk π s ∈ F) (fun t => pos (t + 1) (turn hk π t)) := by
    refine ⟨fun m => by rw [hper], fun m hm p => ?_, fun m hm hs p hp => ?_⟩
    · rw [← mult_eq_occ hstay, ← mult_eq_occ hstay]
      exact (hmove (m + k) (by rw [hper]; exact hm)).1 p
    · rw [← mult_eq_occ hstay, ← mult_eq_occ hstay]
      refine (hmove (m + k) (by rw [hper]; exact hm)).2 ?_ p hp
      refine hs.trans ?_
      rw [hper]
      exact (pos_window hstay le_rfl (by omega)).symm
  have hcount : ∀ m, cnt (fun s => turn hk π s ∈ F) m (m + k) ≤ F.ncard := by
    intro m
    unfold cnt
    rw [Set.ncard_eq_toFinset_card F F.toFinite]
    refine Finset.card_le_card_of_injOn (turn hk π) (fun s hs => ?_) (fun s hs t ht hst => ?_)
    · have hs' := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
      simpa using hs'
    · have hs' := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).1
      have ht' := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact turn_ne h (by omega) hst
      · exact turn_ne h (by omega) hst.symm
  obtain ⟨T, p, hT⟩ := W.gathers hk hcount hF
  refine ⟨T + k, p, fun t ht i hi => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m + k := ⟨t - k, by omega⟩
  obtain ⟨s, h1, h2, rfl⟩ := exists_turn hk π m i
  rw [pos_window hstay h1 h2]
  exact hT s (by omega) hi

end Robots

/-! ## The program and the rows -/

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.ByzantineRoundRobinModel

noncomputable section

open scoped Classical in
/-- **`ToMax`** ([Frei2026Byzantine] Algorithm 1 p. 5) on a snapshot with multiplicities `S`, centred
at the robot: go to a point of maximum multiplicity other than the own one if there is one (a fixed
choice among them), and stay otherwise. -/
def toMax (S : P →₀ ℕ) : P :=
  if h : ∃ y, y ≠ 0 ∧ ∀ p, S p ≤ S y then h.choose else 0

/-- `ToMax` returns a point of maximum multiplicity, and the own point only when it is the unique
one. -/
theorem toMax_spec (S : P →₀ ℕ) :
    (∀ p, S p ≤ S (toMax S)) ∧ (toMax S = 0 → ∀ p, p ≠ 0 → S p < S 0) := by
  classical
  unfold toMax
  split_ifs with h
  · exact ⟨h.choose_spec.2, fun h0 => absurd h0 h.choose_spec.1⟩
  · obtain ⟨y, hy⟩ : ∃ y, ∀ p, S p ≤ S y := by
      by_cases hS : S.support.Nonempty
      · obtain ⟨y, -, hy⟩ := Finset.exists_max_image S.support S hS
        refine ⟨y, fun p => ?_⟩
        by_cases hp : p ∈ S.support
        · exact hy p hp
        · rw [Finsupp.notMem_support_iff.1 hp]; exact Nat.zero_le _
      · refine ⟨0, fun p => ?_⟩
        have hp : p ∉ S.support := fun hp => hS ⟨p, hp⟩
        rw [Finsupp.notMem_support_iff.1 hp]; exact Nat.zero_le _
    have hy0 : y = 0 := by
      by_contra hne
      exact h ⟨y, hne, hy⟩
    subst hy0
    refine ⟨hy, fun _ p hp => ?_⟩
    refine lt_of_le_of_ne (hy p) fun heq => h ⟨p, hp, fun q => ?_⟩
    rw [heq]; exact hy q

/-- The program reads the multiplicities of its snapshot only. -/
def toMaxCompute (v : planeView .strong .none 1 0) : Unit × Unit × P :=
  ((), (), toMax v.seen)

def toMaxAlgo0 : PlaneAlgo axes 0 where
  c := 1 -- one light state, i.e. no colour
  init := ()
  initLight := ()
  compute := toMaxCompute

def toMaxUniform : PlaneUniformProgram axes :=
  PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo toMaxAlgo0)

/-- `ToMax` as one program for all the teams, admitted by the model. -/
def toMaxAlgo : model_byzantine_round_robin.Algo :=
  (⟨toMaxUniform, (parts boundedFaults).uniform_admissible axes goal rfl toMaxUniform⟩ :
    Compose.UniformAlgo boundedReadings goal)

theorem uniformRun_toMax {k : ℕ} (hk : TeamOk goal.team k) :
    Compose.uniformRun axes goal boundedReadings ((parts boundedFaults).admitsIdle axes goal rfl)
      toMaxAlgo () k =
      ⟨k, toMaxUniform.run k,
        (parts boundedFaults).uniform_admissible axes goal rfl toMaxUniform k hk⟩ := by
  classical
  unfold Compose.uniformRun
  exact dite_eq_left hk

/-- The snapshot shows at the local image of a point its multiplicity. -/
theorem seen_toLocal {k : ℕ} (Fr : Frame) (c : Config k) (i : Fin k) (p : P) :
    Multiset.toFinsupp (visiblePositions .unlimited Fr c i) (Fr.toLocal p) = mult c p := by
  classical
  have hinj : Function.Injective Fr.toLocal := fun x y h => by
    rw [← Fr.toGlobal_toLocal x, h, Fr.toGlobal_toLocal]
  have hv : visibleRobots .unlimited c i = Finset.univ.erase i := by
    ext j
    simp [visibleRobots, Visibility.Sees, SeesUnlimited]
  have hvis : visiblePositions .unlimited Fr c i =
      Finset.univ.val.map fun j => Fr.toLocal (c j) := by
    rw [visiblePositions, hv, Finset.erase_val]
    conv_rhs => rw [← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons]
  have hf : (Finset.univ.filter fun j => c j = p) =
      Finset.univ.filter fun j => Fr.toLocal p = Fr.toLocal (c j) :=
    Finset.filter_congr fun j _ => ⟨fun h => by rw [h], fun h => (hinj h).symm⟩
  have hm : mult c p = (Finset.univ.filter fun j => c j = p).card := by
    unfold mult; congr
  rw [Multiset.toFinsupp_apply, hvis, Multiset.count_map, hm, hf]
  rfl

/-- `ToMax` computed in a frame centred at the robot is a `ToMax` move of the configuration. -/
theorem toMaxMove_frame {k : ℕ} (Fr : Frame) (c : Config k) (i : Fin k) (ho : Fr.origin = c i) :
    ToMaxMove c i
      (Fr.toGlobal (toMax (Multiset.toFinsupp (visiblePositions .unlimited Fr c i)))) := by
  obtain ⟨h1, h2⟩ := toMax_spec (Multiset.toFinsupp (visiblePositions .unlimited Fr c i))
  set y := toMax (Multiset.toFinsupp (visiblePositions .unlimited Fr c i)) with hy
  have hown : Fr.toLocal (c i) = 0 := by
    rw [← ho]; simp [Frame.toLocal]
  have hyloc : Fr.toLocal (Fr.toGlobal y) = y := Fr.toLocal_toGlobal y
  refine ⟨fun p => ?_, fun hyi p hp => ?_⟩
  · rw [← seen_toLocal Fr c i p, ← seen_toLocal Fr c i (Fr.toGlobal y), hyloc]
    exact h1 _
  · have hy0 : y = 0 := by rw [← hyloc, hyi, hown]
    rw [← seen_toLocal Fr c i p, ← seen_toLocal Fr c i (Fr.toGlobal y), hyloc, hy0]
    refine h2 hy0 _ fun h0 => hp ?_
    rw [← Fr.toGlobal_toLocal p, h0, hy0]

/-- An active robot that follows the program makes a `ToMax` move. -/
theorem step_toMaxMove {k : ℕ} {pat : Multiset P} (A : Set (Fin k))
    (adv : (PlaneAlgo.system axes ((toMaxUniform.run k).at pat)).Adv)
    (c : Configuration (PlaneAlgo.system axes ((toMaxUniform.run k).at pat))
      (planeState axes.memory)) (i : Fin k) (hi : i ∈ A)
    (ho : (adv.frames i).origin = (c i).1.1) :
    ToMaxMove (fun j => (c j).1.1) i
      (step _ (PlaneAlgo.algorithm axes ((toMaxUniform.run k).at pat)) A adv c i).1.1 := by
  rw [step_active_position _ _ A adv c hi]
  exact toMaxMove_frame (adv.frames i) (fun j => (c j).1.1) i ho

theorem not_events : ¬ boundedReadings.events :=
  fun h => Assumptions.Model.Scheduler.RoundRobin.eventGuard_iff.mp h.1

/-- **`ToMax` solves every instance of the model**: every team of at least two robots, every start,
every static set of at most `⌊√n⌋/2` Byzantine robots consistent with the run. -/
theorem toMax_solves (w : model_byzantine_round_robin.World) :
    model_byzantine_round_robin.Solves toMaxAlgo w := by
  classical
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hk : TeamOk goal.team k := hwf.1.1
  change (Compose.modelOf axes goal boundedReadings).Solves
    (Compose.uniformRun axes goal boundedReadings
      ((parts boundedFaults).admitsIdle axes goal rfl) toMaxAlgo () k) ⟨⟨k, inst⟩, hwf⟩
  rw [uniformRun_toMax hk]
  refine ⟨rfl, ?_⟩
  simp only [not_events, ↓reduceIte]
  intro h e _h0 hsched hframes _hfaults
  obtain ⟨hk0, π, hπ⟩ := hsched
  change ∀ F : Set (Fin k), AtMostFaulty (budget k) F →
    Assumptions.Model.Faults.ByzantineStatic.Follows e F →
    Survey.Gathering.CorrectGathers (correctRobots F) (fun t i => (e.conf t i).1.1)
  intro F hF hfol
  have hact : ∀ t, turn hk0 π t ∈ e.sched t := fun t => by
    rw [hπ t]; exact Set.mem_singleton _
  obtain ⟨T, p, hT⟩ := toMax_gathers (hk := hk0) (π := π) (pos := fun t i => (e.conf t i).1.1) F
    ((budget_iff k F.ncard).1 hF.2)
    (fun t i hi => hfol.2 t i (by
      rw [hπ t]; exact fun h => hi (Set.mem_singleton_iff.1 h)))
    (fun t ht => by
      have he := congrArg (fun c => c.1.1) (hfol.1 t _ ht)
      have hm := step_toMaxMove (e.sched t) (e.adv t) (e.conf t) _ (hact t)
        (hframes.2 t _ (hact t))
      change ToMaxMove _ _ (e.conf (t + 1) (turn hk0 π t)).1.1
      exact he ▸ hm)
  exact ⟨T, p, fun t ht i hi => hT t ht i (by simpa [correctRobots] using hi)⟩

/-- The non-vacuity witness: four robots at the pairwise distinct points `(0, 0)`, …, `(3, 0)`. The
budget of this team is one Byzantine robot. -/
def worldFour : model_byzantine_round_robin.World :=
  world fun i => EuclideanSpace.single 0 ((i : ℕ) : ℝ)

theorem toMax_admits_four : model_byzantine_round_robin.admits toMaxAlgo worldFour := by
  change (Compose.uniformRun axes goal boundedReadings
    ((parts boundedFaults).admitsIdle axes goal rfl) toMaxAlgo () 4).1 = 4
  rw [uniformRun_toMax team_four]

theorem toMax_colours (w : model_byzantine_round_robin.World) :
    model_byzantine_round_robin.coloursAt toMaxAlgo w ≤ 0 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  change (Compose.modelOf axes goal boundedReadings).colours
    (Compose.uniformRun axes goal boundedReadings
      ((parts boundedFaults).admitsIdle axes goal rfl) toMaxAlgo () k) ≤ 0
  rw [uniformRun_toMax hwf.1.1]
  exact le_of_eq rfl

/-- **Row `obligation_Frei2026Byzantine_byzantine_round_robin_0`** ([Frei2026Byzantine] Theorem 1
p. 6): `ToMax`, one program with no colour and no knowledge of `f`, gathers the correct robots of
every team `n ≥ 2` from every start, for every number `f` of Byzantine robots with `4 f² ≤ n`. -/
theorem obligation_Frei2026Byzantine_byzantine_round_robin_0 :
    Claims.gathering.obligation_Frei2026Byzantine_byzantine_round_robin_0
      model_byzantine_round_robin model_byzantine_round_robin_assumptions :=
  ⟨toMaxAlgo, 0, ⟨worldFour, ⟨toMax_admits_four, trivial⟩⟩,
    fun w _ => toMax_colours w, trivial, trivial, fun w _ => toMax_solves w⟩

/-- **Row `obligation_optimal_colours_byzantine_round_robin`**: colour complexity `0` (the lower
half, `0 ≤ colours`, is trivial). -/
theorem obligation_optimal_colours_byzantine_round_robin :
    Claims.gathering.obligation_optimal_colours_byzantine_round_robin
      model_byzantine_round_robin model_byzantine_round_robin_assumptions :=
  ⟨obligation_Frei2026Byzantine_byzantine_round_robin_0,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end

end MobilityMatters.Survey.Gathering.RowsByzantineRoundRobin
