module

public import MobilityMatters.Formalization.Claims.EnergyDistributionAmoebots.Unfair

@[expose] public section

/-!
# energy-distribution-amoebots / unfair: Daymude2021Energy Theorem 9 lower bound

Proves the audited survey lower bound `Claims.energy_distribution_amoebots.obligation_lb_Daymude2021Energy_unfair_0`
over the opt-in energy layer `MobilityMatters.Matter.Energy` (hub task #6078, following Audit #848).

## Status table

| source | Lean name | status |
|---|---|---|
| [Daymude2021Energy], Theorem 9 (PDF p. 12) | `obligation_lb_Daymude2021Energy_unfair_0` | PROVED |
| Non-vacuity witness for the chosen instance & schedule (Audit #848 open check) | `lineSourcesInstance_nonvacuous` | PROVED |

## Proof outline and declared deviations

* **Declared deviation (from Audit #848 / Claims docstring):** `SolvesIn` reads the stress clause
  on PDF p. 5 of [Daymude2021Energy], whereas the paper's energy-counting proof of Theorem 9 bounds
  the time until every battery is full at once.  Using the line of `n` particles with sources
  `0, …, s - 1`, constant demand `κ`, empty initial batteries, and the fair reverse round-robin
  schedule `n - 1, …, 0` each round (`revOrder`), energy can advance at most one hop per round past
  the rightmost source.  Hence after `T + 1` rounds, every particle `j ≥ s + T + 1` still has
  battery `0 < κ`, forcing `n ≤ s + T + 1` and therefore `(1 / 2) * n ≤ s * (T + 1)` uniformly for
  all `1 ≤ s ≤ n` and all `P : EnergyParams`.
* **Non-vacuity:** `lineSourcesInstance_nonvacuous` lifts `Energy.fill_all` (from a single source
  `0`) into a legal run following the exact schedule `revOrder`, showing that the lower bound is
  non-vacuous for the constructed instance and schedule.
-/

namespace MobilityMatters.Survey.EnergyDistributionAmoebots.RowsUnfair

open MobilityMatters.Matter.Energy

/-- Line instance of `n` particles (`0 – 1 – … – (n - 1)`) with sources `0, …, s - 1` and constant
demand `κ`. -/
def lineSourcesInstance (P : EnergyParams) (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    EnergyInstance n where
  params := P
  adj := lineAdj n
  adj_symm := by
    intro i j h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  adj_irrefl := by
    intro i h
    rcases h with h | h <;> omega
  sources := Finset.univ.filter (fun i : Fin n => i.val < s)
  sources_nonempty := ⟨⟨0, by omega⟩, by simp; omega⟩
  demand := fun _ _ => P.kappa
  demand_nonneg := fun _ _ => P.kappa_pos.le
  demand_le := fun _ _ => le_rfl

/-- `lineSourcesInstance` has exactly `s` sources. -/
theorem lineSourcesInstance_sources_card (P : EnergyParams) (n s : ℕ)
    (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    (lineSourcesInstance P n s hs1 hsn).sources.card = s := by
  simp only [lineSourcesInstance]
  let f : Fin s ↪ Fin n :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩,
     fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  have hmap : Finset.univ.filter (fun i : Fin n => i.val < s) =
      (Finset.univ : Finset (Fin s)).map f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.isLt
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Reverse round-robin schedule: in each round of `n` activations, activates `n - 1, …, 0`. -/
def revOrder (n : ℕ) (hn : 0 < n) (t : ℕ) : Fin n :=
  ⟨n - 1 - t % n, by have := Nat.mod_lt t hn; omega⟩

/-- `revOrder` is fair: every particle is activated infinitely often. -/
theorem revOrder_fair (n : ℕ) (hn : 0 < n) :
    Fair (fun t => idle (revOrder n hn t)) := by
  intro i t
  refine ⟨n * t + (n - 1 - i.val), ?_, ?_⟩
  · nlinarith
  · apply Fin.ext
    simp only [idle, revOrder]
    have hlt : n - 1 - i.val < n := by omega
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    omega

/-- Each block `[k * n, (k + 1) * n)` of a run following `revOrder` covers one asynchronous
round. -/
theorem revOrder_coversRound {n : ℕ} (hn : 0 < n) {r : ℕ → Activation n}
    (hact : ∀ t, (r t).active = revOrder n hn t) (k : ℕ) :
    CoversRound r (k * n) ((k + 1) * n) := by
  intro i
  refine ⟨k * n + (n - 1 - i.val), by omega, ?_, ?_⟩
  · have : (k + 1) * n = k * n + n := by ring
    omega
  · rw [hact]
    apply Fin.ext
    simp only [revOrder]
    have hlt : n - 1 - i.val < n := by omega
    rw [show k * n + (n - 1 - i.val) = n * k + (n - 1 - i.val) by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    omega

/-- `m` consecutive rounds fit in `[k * n, (k + m) * n]`. -/
theorem revOrder_roundsIn {n : ℕ} (hn : 0 < n) {r : ℕ → Activation n}
    (hact : ∀ t, (r t).active = revOrder n hn t) :
    ∀ m k, RoundsIn r m (k * n) ((k + m) * n)
  | 0, k => by simp [RoundsIn]
  | m + 1, k =>
    ⟨(k + 1) * n, revOrder_coversRound hn hact k, by
      rw [show k + (m + 1) = (k + 1) + m by omega]
      exact revOrder_roundsIn hn hact m (k + 1)⟩

/-- A legal activation of a non-source particle with empty battery leaves the configuration
unchanged. -/
theorem step_eq_of_zero_non_source {n : ℕ} {I : EnergyInstance n} {c : EnergyConf n}
    {m : Activation n} (hL : Legal I c m) (h0 : c m.active = 0)
    (hns : m.active ∉ I.sources) : step I c m = c := by
  have hh : m.harvest = 0 := hL.harvest_source hns
  have hsum_le : ∑ j, m.out j ≤ 0 := by
    have := hL.out_le_bat
    linarith
  have hsum : ∑ j, m.out j = 0 := le_antisymm hsum_le hL.sum_out_nonneg
  have hout : ∀ j, m.out j = 0 := by
    intro j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hL.out_nonneg k)).mp hsum j
      (Finset.mem_univ j)
  have hsp : spent I m = 0 := by
    have h1 := spent_nonneg I m
    have h2 := hL.spent_le
    linarith
  funext j
  simp only [step, hout j, hh, hsum, hsp, add_zero, sub_self, ite_self]

/-- Distance wave within round `k`: if particles `j ≥ s + k` are empty at the start of round `k`,
then throughout round `k` every particle `j ≥ s + k + 1` stays empty, and particle `s + k` stays
empty until after it has been activated. -/
theorem round_wave_inner {P : EnergyParams} {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {r : ℕ → Activation n} (hact : ∀ t, (r t).active = revOrder n (by omega) t)
    (hleg : LegalRun (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r)
    (k : ℕ)
    (hk : ∀ j : Fin n, s + k ≤ j.val →
      conf (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r (k * n) j = 0) :
    ∀ m, m ≤ n →
      (∀ j : Fin n, s + k + 1 ≤ j.val →
        conf (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r (k * n + m) j = 0) ∧
      (∀ j : Fin n, j.val = s + k → s + k ≤ n - m →
        conf (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r (k * n + m) j = 0)
  | 0, _ =>
    ⟨fun j hj => hk j (by omega), fun j hj _ => hk j (by omega)⟩
  | m + 1, hm => by
    obtain ⟨ih1, ih2⟩ := round_wave_inner hs1 hsn hact hleg k hk m (by omega)
    set I := lineSourcesInstance P n s hs1 hsn
    set t := k * n + m
    set c := conf I (fun _ => 0) r t
    have hstep_eq : conf I (fun _ => 0) r (k * n + (m + 1)) = step I c (r t) := rfl
    have haval : (r t).active.val = n - 1 - m := by
      rw [hact t]
      simp only [revOrder, t]
      have hmlt : m < n := by omega
      rw [show k * n + m = n * k + m by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hmlt]
    rw [hstep_eq]
    by_cases hge : s + k ≤ (r t).active.val
    · have hns : (r t).active ∉ I.sources := by
        simp only [I, lineSourcesInstance, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hc0 : c (r t).active = 0 := by
        rcases Nat.eq_or_lt_of_le hge with heq | hlt
        · exact ih2 (r t).active heq.symm (by omega)
        · exact ih1 (r t).active (by omega)
      rw [step_eq_of_zero_non_source (hleg t) hc0 hns]
      exact ⟨ih1, fun j hj hnm => ih2 j hj (by omega)⟩
    · refine ⟨?_, ?_⟩
      · intro j hj
        have hjne : j ≠ (r t).active := by
          intro h; rw [h] at hj; omega
        have hnadj : ¬ I.adj (r t).active j := by
          intro hadj
          simp only [I, lineSourcesInstance, lineAdj] at hadj
          rcases hadj with h | h <;> omega
        have hout : (r t).out j = 0 := by
          by_contra hne
          exact hnadj ((hleg t).out_adj j hne)
        simp only [step, hjne, ite_false, add_zero, hout]
        exact ih1 j hj
      · intro j _ hnm
        omega

/-- After `k` full rounds of `revOrder`, every particle `j ≥ s + k` has empty battery. -/
theorem round_wave_outer {P : EnergyParams} {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {r : ℕ → Activation n} (hact : ∀ t, (r t).active = revOrder n (by omega) t)
    (hleg : LegalRun (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r) :
    ∀ k (j : Fin n), s + k ≤ j.val →
      conf (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r (k * n) j = 0
  | 0, _, _ => by simp [conf]
  | k + 1, j, hj => by
    have h := (round_wave_inner hs1 hsn hact hleg k
      (round_wave_outer hs1 hsn hact hleg k) n le_rfl).1 j (by omega)
    simpa [Nat.add_mul, Nat.one_mul] using h

/-- At every activation `t ≤ (T + 1) * n`, every particle `j ≥ s + T + 1` has empty battery. -/
theorem conf_zero_before {P : EnergyParams} {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {r : ℕ → Activation n} (hact : ∀ t, (r t).active = revOrder n (by omega) t)
    (hleg : LegalRun (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r)
    (T t : ℕ) (ht : t ≤ (T + 1) * n) (j : Fin n) (hj : s + T + 1 ≤ j.val) :
    conf (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r t j = 0 := by
  have hn : 0 < n := by omega
  rcases Nat.eq_or_lt_of_le ht with rfl | hlt
  · exact round_wave_outer hs1 hsn hact hleg (T + 1) j (by omega)
  · set k := t / n
    set m := t % n
    have hk : k ≤ T := by
      have : k < T + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hlt
      omega
    have hm : m ≤ n := le_of_lt (Nat.mod_lt t hn)
    have hdiv : k * n + m = t := by
      dsimp only [k, m]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod t n
    rw [← hdiv]
    exact (round_wave_inner hs1 hsn hact hleg k
      (round_wave_outer hs1 hsn hact hleg k) m hm).1 j (by omega)

/-- **Survey lower bound [Daymude2021Energy]**, Theorem 9 (PDF p. 12): uniform `Ω(n / s)` lower
bound on `SolvesIn` with constant `C = 1 / 2`. -/
theorem obligation_lb_Daymude2021Energy_unfair_0 :
    Claims.energy_distribution_amoebots.obligation_lb_Daymude2021Energy_unfair_0 := by
  refine ⟨1 / 2, by linarith, fun P n s hs1 hsn => ?_⟩
  have hn : 0 < n := by omega
  refine ⟨lineSourcesInstance P n s hs1 hsn, rfl, lineSourcesInstance_sources_card P n s hs1 hsn,
    revOrder n hn, revOrder_fair n hn, fun r next T hact hleg hsolves => ?_⟩
  have hle : n ≤ s + T + 1 := by
    by_contra hnot
    have hlt : s + T + 1 < n := Nat.lt_of_not_le hnot
    have hrounds : RoundsIn r (T + 1) 0 ((T + 1) * n) := by
      simpa using revOrder_roundsIn hn hact (T + 1) 0
    obtain ⟨t, _, ht2, hns⟩ := hsolves ⟨n - 1, by omega⟩ 0 ((T + 1) * n) hrounds
    have h0 : conf (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r t ⟨n - 1, by omega⟩ = 0 :=
      conf_zero_before hs1 hsn hact hleg T t ht2 ⟨n - 1, by omega⟩ (by dsimp; omega)
    apply hns
    show conf (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r t ⟨n - 1, by omega⟩ < P.kappa
    rw [h0]
    exact P.kappa_pos
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hTR : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.zero_le T
  have h1 : (s : ℝ) ≤ (s : ℝ) * ((T : ℝ) + 1) := by nlinarith
  have h2 : (T : ℝ) + 1 ≤ (s : ℝ) * ((T : ℝ) + 1) := by nlinarith
  have hn_le : (n : ℝ) ≤ (s : ℝ) + ((T : ℝ) + 1) := by exact_mod_cast hle
  linarith

/-! ## Non-vacuity witness for `lineSourcesInstance` and `revOrder` (Audit #848) -/

/-- Execute one activation `m` at its unique slot in a round of `revOrder`, idling all other
particles in that round, and then continue with `r`. -/
def spliceRound {n : ℕ} (hn : 0 < n) (m : Activation n) (r : ℕ → Activation n) (t : ℕ) :
    Activation n :=
  if t < n then
    if revOrder n hn t = m.active then m else idle (revOrder n hn t)
  else
    r (t - n)

theorem spliceRound_active {n : ℕ} (hn : 0 < n) (m : Activation n) {r : ℕ → Activation n}
    (hr : ∀ t, (r t).active = revOrder n hn t) (t : ℕ) :
    (spliceRound hn m r t).active = revOrder n hn t := by
  unfold spliceRound
  split_ifs with ht hact
  · exact hact.symm
  · rfl
  · rw [hr (t - n)]
    apply Fin.ext
    simp only [revOrder]
    have hge : n ≤ t := Nat.le_of_not_lt ht
    have hmod : (t - n) % n = t % n := by
      have := Nat.sub_add_cancel hge
      conv_rhs => rw [← this]
      rw [Nat.add_mod_right]
    rw [hmod]

theorem conf_spliceRound_le {n : ℕ} (hn : 0 < n) (I : EnergyInstance n) (c : EnergyConf n)
    (m : Activation n) (r : ℕ → Activation n) :
    ∀ t, t ≤ n →
      conf I c (spliceRound hn m r) t =
        if t ≤ n - 1 - m.active.val then c else step I c m
  | 0, _ => by simp [conf]
  | t + 1, ht => by
    have ih := conf_spliceRound_le hn I c m r t (by omega)
    have hlt : t < n := by omega
    have hrev : revOrder n hn t = m.active ↔ t = n - 1 - m.active.val := by
      constructor
      · intro h
        have hv : (revOrder n hn t).val = m.active.val := congrArg Fin.val h
        simp only [revOrder, Nat.mod_eq_of_lt hlt] at hv
        omega
      · intro h
        apply Fin.ext
        simp only [revOrder, Nat.mod_eq_of_lt hlt]
        omega
    show step I (conf I c (spliceRound hn m r) t) (spliceRound hn m r t) = _
    rw [ih]
    unfold spliceRound
    simp only [hlt, ite_true]
    by_cases hslot : t = n - 1 - m.active.val
    · have hrev' : revOrder n hn t = m.active := hrev.mpr hslot
      have hle1 : t ≤ n - 1 - m.active.val := le_of_eq hslot
      have hnot2 : ¬ t + 1 ≤ n - 1 - m.active.val := by omega
      simp only [hle1, hrev', hnot2, ite_true, ite_false]
    · have hrev' : ¬ revOrder n hn t = m.active := fun h => hslot (hrev.mp h)
      simp only [hrev', ite_false, step_idle]
      by_cases hle1 : t ≤ n - 1 - m.active.val
      · have hle2 : t + 1 ≤ n - 1 - m.active.val := by omega
        simp only [hle1, hle2, ite_true]
      · have hnot2 : ¬ t + 1 ≤ n - 1 - m.active.val := by omega
        simp only [hle1, hnot2, ite_false]

theorem conf_spliceRound_ge {n : ℕ} (hn : 0 < n) (I : EnergyInstance n) (c : EnergyConf n)
    (m : Activation n) (r : ℕ → Activation n) :
    ∀ d, conf I c (spliceRound hn m r) (n + d) = conf I (step I c m) r d
  | 0 => by
    have h := conf_spliceRound_le hn I c m r n le_rfl
    have hnot : ¬ n ≤ n - 1 - m.active.val := by omega
    simpa [Nat.add_zero, conf, hnot] using h
  | d + 1 => by
    show step I (conf I c (spliceRound hn m r) (n + d)) (spliceRound hn m r (n + d)) =
      step I (conf I (step I c m) r d) (r d)
    rw [conf_spliceRound_ge hn I c m r d]
    unfold spliceRound
    have hnot : ¬ n + d < n := by omega
    simp only [hnot, ite_false, Nat.add_sub_cancel_left]

/-- Any `ReachIn` path from a bounded configuration lifts to a legal run following `revOrder`
that stays at the target configuration from activation `K * n` onward. -/
theorem reachIn_to_revOrder_run {n : ℕ} (hn : 0 < n) {I : EnergyInstance n} {K : ℕ}
    {c c' : EnergyConf n} (hc : Bounded I c) (hR : ReachIn I K c c') :
    ∃ r : ℕ → Activation n,
      (∀ t, (r t).active = revOrder n hn t) ∧
      LegalRun I c r ∧
      ∀ t, K * n ≤ t → conf I c r t = c' := by
  induction hR with
  | refl s =>
    have hconf : ∀ t, conf I s (fun u => idle (revOrder n hn u)) t = s := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        show step I (conf I s (fun u => idle (revOrder n hn u)) t) (idle (revOrder n hn t)) = s
        rw [ih, step_idle]
    refine ⟨fun t => idle (revOrder n hn t), fun _ => rfl, ?_, fun t _ => hconf t⟩
    intro t
    rw [hconf t]
    exact legal_idle hc _
  | @step K s s' m hL _ ih =>
    have hs1 : Bounded I (step I s m) := step_bounded hc hL
    obtain ⟨r, hact, hleg, hstay⟩ := ih hs1
    refine ⟨spliceRound hn m r, spliceRound_active hn m hact, ?_, ?_⟩
    · intro t
      by_cases ht : t < n
      · rw [conf_spliceRound_le hn I s m r t (le_of_lt ht)]
        unfold spliceRound
        simp only [ht, ite_true]
        by_cases hrev : revOrder n hn t = m.active
        · have hv : (revOrder n hn t).val = m.active.val := congrArg Fin.val hrev
          simp only [revOrder, Nat.mod_eq_of_lt ht] at hv
          have hle : t ≤ n - 1 - m.active.val := by omega
          simp only [hrev, hle, ite_true]
          exact hL
        · simp only [hrev, ite_false]
          split_ifs
          · exact legal_idle hc _
          · exact legal_idle hs1 _
      · have hge : n ≤ t := Nat.le_of_not_lt ht
        obtain ⟨d, rfl⟩ : ∃ d, t = n + d := ⟨t - n, by omega⟩
        rw [conf_spliceRound_ge hn I s m r d]
        unfold spliceRound
        have hnot : ¬ n + d < n := by omega
        simp only [hnot, ite_false, Nat.add_sub_cancel_left]
        exact hleg d
    · intro t hKt
      have hmul : (K + 1) * n = K * n + n := by ring
      have hge : n ≤ t := by omega
      obtain ⟨d, rfl⟩ : ∃ d, t = n + d := ⟨t - n, by omega⟩
      rw [conf_spliceRound_ge hn I s m r d]
      exact hstay d (by omega)

/-- Adding sources preserves `ReachIn`. -/
theorem reachIn_mono_sources {n : ℕ} (I₁ I₂ : EnergyInstance n)
    (hp : I₁.params = I₂.params) (ha : I₁.adj = I₂.adj) (hd : I₁.demand = I₂.demand)
    (hs : I₁.sources ⊆ I₂.sources) {K : ℕ} {c c' : EnergyConf n}
    (hR : ReachIn I₁ K c c') : ReachIn I₂ K c c' := by
  induction hR with
  | refl s => exact ReachIn.refl s
  | @step K s s' m hL _ ih =>
    have hL2 : Legal I₂ s m :=
      { harvest_nonneg := hL.harvest_nonneg
        harvest_le := hp ▸ hL.harvest_le
        harvest_source := fun h => hL.harvest_source (fun hmem => h (hs hmem))
        harvest_room := hp ▸ hL.harvest_room
        out_nonneg := hL.out_nonneg
        out_adj := fun j h => ha ▸ hL.out_adj j h
        out_le_alpha := hp ▸ hL.out_le_alpha
        out_le_bat := hL.out_le_bat
        out_room := fun j hj => hp ▸ hL.out_room j hj
        use_gate := fun a h => hd ▸ hL.use_gate a h }
    have hst : step I₁ s m = step I₂ s m := by
      funext j
      simp only [step, spent, hd]
    rw [hst] at ih
    exact ReachIn.step m hL2 ih

/-- Non-vacuity witness for `lineSourcesInstance` and `revOrder` (closes the open non-vacuity
check of Audit #848): for every `P : EnergyParams` and `1 ≤ s ≤ n`, there exists a legal run
following `revOrder` and a time bound `T` solving `lineSourcesInstance` for every `next`. -/
theorem lineSourcesInstance_nonvacuous (P : EnergyParams) (n s : ℕ)
    (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    ∃ (r : ℕ → Activation n) (T : ℕ),
      (∀ t, (r t).active = revOrder n (by omega) t) ∧
      LegalRun (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r ∧
      ∀ next, SolvesIn (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) r next T := by
  have hn : 0 < n := by omega
  let I₁ : EnergyInstance n :=
    { lineSourcesInstance P n s hs1 hsn with
      sources := {⟨0, hn⟩}
      sources_nonempty := Finset.singleton_nonempty _ }
  obtain ⟨K, _, hR₁⟩ := fill_all (I := I₁) hn rfl rfl
  have hsub : I₁.sources ⊆ (lineSourcesInstance P n s hs1 hsn).sources := by
    intro x hx
    simp only [I₁, Finset.mem_singleton] at hx
    subst hx
    simp only [lineSourcesInstance, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hR : ReachIn (lineSourcesInstance P n s hs1 hsn) K (fun _ => 0) (fun _ => P.kappa) :=
    reachIn_mono_sources I₁ (lineSourcesInstance P n s hs1 hsn) rfl rfl rfl hsub hR₁
  have h0b : Bounded (lineSourcesInstance P n s hs1 hsn) (fun _ => 0) :=
    fun _ => ⟨le_rfl, P.kappa_pos.le⟩
  obtain ⟨r, hact, hleg, hstay⟩ := reachIn_to_revOrder_run hn h0b hR
  refine ⟨r, K * n, hact, hleg, fun next i t₁ t₂ hrounds => ?_⟩
  have hle := RoundsIn.le hn (K * n + 1) t₁ t₂ hrounds
  refine ⟨t₂, by omega, le_rfl, ?_⟩
  unfold Stressed
  rw [hstay t₂ (by omega)]
  exact not_lt.mpr ((lineSourcesInstance P n s hs1 hsn).demand_le i _)

end MobilityMatters.Survey.EnergyDistributionAmoebots.RowsUnfair
