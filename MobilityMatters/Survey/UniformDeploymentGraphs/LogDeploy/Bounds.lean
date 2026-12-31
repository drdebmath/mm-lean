module

public import MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy.Invariant

@[expose] public section

/-!
# `LogDeploy`: time and moves

The time and move bounds of `logDeploy` in the event engine
(`Assemble/UniformDeploymentAsync.lean`), from the invariant `Inv` of every execution
(`LogDeploy/Invariant.lean`).  Write `H` for the homes, `J = finalLap H` for the last circuit
and `E h = elimLap H h` for the circuit in which the agent with home `h` stops being active.

**One potential** (`rho n (E h)`) does both jobs.  It is `0` in `start`, `j n + s + 1` in circuit
`j` after `s` edges, `(E + 1) n` for a follower, `(E + 1) n + s + 1` in the barrier circuit,
`(E + 2) n + s + 1` in the inform walk, `(E + 1) n + (n - s)` in the deployment walk with `s`
edges to go, and `(E + 3) n` once halted (`E n` is written `E * n + …` to keep the arithmetic
linear).  Every service of the agent does not lower it, and a departure raises it by one
(`rho_astep`); it is at most `(E + 3) n` in every reachable configuration (`rho_le`).

* **Moves** (`logDeploy_moveBound`): agent `i` departs at most `(E_i + 3) n` times, and
  `Σ_i (E_i + 1) = Σ_{j ≤ J} |act H j| ≤ 2k` (`sum_card_act_le`), so at most `4 k n` moves.
* **Time** (`logDeploy_timeBound`): a service of a non-halted agent that does not depart halts
  it or leaves it a follower (`astep_stay`).  A leader is never a follower, so after
  `(J + 3) n + 1` services it has halted.  Then no agent is in `start`/`lap` (the barrier clause
  of `Inv`), every follower has its message (`inv_msg`), and every service of a non-halted agent
  raises its potential from `≥ (E + 1) n` towards `(E + 2) n`; after `n` more services every
  agent has halted (`done_of_halted`).  With the split of rounds (`eRoundsBy_split`) and
  `served_count_of_rounds`: the goal holds after `(J + 4) n + 1` rounds (`1` when `k = 1`).
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy

open MobilityMatters.Assemble.UniformDeploymentAsync
open MobilityMatters.Assemble.UniformDeployment (UInstance InstanceOk UDAxes)
open scoped BigOperators

/-! ## Rounds -/

section Rounds

variable (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k)

theorem card_filter_Ico_succ (P : ℕ → Prop) [DecidablePred P] {s t : ℕ} (h : s ≤ t) :
    ((Finset.Ico s (t + 1)).filter P).card =
      ((Finset.Ico s t).filter P).card + if P t then 1 else 0 := by
  rw [Nat.Ico_succ_right_eq_insert_Ico h, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- **The split of rounds**: once `R + m` rounds have ended by `t`, `R` rounds had ended by some
`s ≤ t`, and every agent has been served at least `m` times in `[s, t)`. -/
theorem eRoundsBy_split (R : ℕ) : ∀ m t, ERoundsBy alg w sch (R + m) t →
    ∃ s ≤ t, ERoundsBy alg w sch R s ∧
      ∀ i, m ≤ ((Finset.Ico s t).filter fun u => ServedAt alg w sch u i).card
  | 0, t, h => ⟨t, le_rfl, h, fun _ => Nat.zero_le _⟩
  | m + 1, t, h => by
    have h' : ERoundsBy alg w sch ((R + m) + 1) t := h
    obtain ⟨s', hs't, hR, hall⟩ := h'
    obtain ⟨s, hss', hRs, hcnt⟩ := eRoundsBy_split R m s' hR
    refine ⟨s, hss'.trans hs't, hRs, fun i => ?_⟩
    obtain ⟨u, hu1, hu2, hu3⟩ := hall i
    have hsub : insert u ((Finset.Ico s s').filter fun v => ServedAt alg w sch v i) ⊆
        (Finset.Ico s t).filter fun v => ServedAt alg w sch v i := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hu2⟩, hu3⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
        have := Finset.mem_Ico.mp h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨this.1, by omega⟩, h2⟩
    have hnot : u ∉ (Finset.Ico s s').filter fun v => ServedAt alg w sch v i := by
      intro h; have := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    have := hcnt i
    omega

end Rounds

/-! ## The potential -/

/-- **The potential** of an agent in state `x`, whose home stops being active in circuit `E`. -/
def rho (n E : ℕ) (x : AS) : ℕ :=
  match x.ph with
  | .start => 0
  | .lap => x.j * n + x.r.s + 1
  | .follower => E * n + n
  | .barrier => E * n + n + x.r.s + 1
  | .inform => E * n + 2 * n + x.r.s + 1
  | .deploy => E * n + n + (n - x.r.s)
  | .halt => E * n + 3 * n

section Rho

variable {n k E : ℕ} {x : AS} {v : AView ℕ}

theorem rho_start (hp : x.ph = .start) : rho n E x = 0 := by unfold rho; rw [hp]
theorem rho_lap (hp : x.ph = .lap) : rho n E x = x.j * n + x.r.s + 1 := by unfold rho; rw [hp]
theorem rho_follower (hp : x.ph = .follower) : rho n E x = E * n + n := by unfold rho; rw [hp]
theorem rho_barrier (hp : x.ph = .barrier) : rho n E x = E * n + n + x.r.s + 1 := by
  unfold rho; rw [hp]
theorem rho_inform (hp : x.ph = .inform) : rho n E x = E * n + 2 * n + x.r.s + 1 := by
  unfold rho; rw [hp]
theorem rho_deploy (hp : x.ph = .deploy) : rho n E x = E * n + n + (n - x.r.s) := by
  unfold rho; rw [hp]
theorem rho_halt (hp : x.ph = .halt) : rho n E x = E * n + 3 * n := by unfold rho; rw [hp]

/-- **A step of the program does not lower the potential, and a move raises it by one.** -/
theorem rho_astep (hx : x.ph ≠ .halt)
    (hlap : x.ph = .lap → x.j ≤ E ∧ x.r.s < n) (hbar : x.ph = .barrier → x.r.s < n)
    (hinf : x.ph = .inform → x.r.s < n) (hdep : x.ph = .deploy → x.r.s < n)
    (hy : (astep n k x v).1.ph = .deploy → (astep n k x v).1.r.s < n) :
    rho n E x + (if (astep n k x v).2.2 then 1 else 0) ≤ rho n E (astep n k x v).1 := by
  cases hp : x.ph
  · rw [rho_start hp]
    by_cases hk : k ≤ 1
    · rw [astep_start_one hp hk]; simp
    · rw [astep_start_two hp (by omega)]; simp [rho]
  · obtain ⟨hj, hs⟩ := hlap hp
    have hls := lapStep_s (n := n) x.r v.token v.occupied
    have hjE : x.j * n ≤ E * n := Nat.mul_le_mul_right n hj
    rw [rho_lap hp]
    by_cases hsn : (lapStep n x.r v.token v.occupied).s = n
    · cases hd : decideLap (lapStep n x.r v.token v.occupied)
      · rw [astep_lap_leader hp hsn hd]; simp [rho]; omega
      · rw [astep_lap_next hp hsn hd]; simp [rho, LapRec.fresh, add_mul]; omega
      · rw [astep_lap_follower hp hsn hd]; simp [rho]; omega
    · rw [astep_lap_mid hp hsn]; simp [rho, hls]
  · rw [rho_follower hp]
    cases hi : v.inbox with
    | nil => rw [astep_follower_nil hp hi]; simp [rho_follower hp]
    | cons m l =>
      by_cases hm : m = 0
      · subst hm; rw [astep_follower_zero hp hi]; simp [rho]; omega
      · have hy' := hy
        rw [astep_follower_pos hp hi hm] at hy' ⊢
        have : m < n := hy' rfl
        simp [rho]; omega
  · have hs := hbar hp
    rw [rho_barrier hp]
    by_cases hsn : x.r.s + 1 = n
    · rw [astep_barrier_last hp hsn]; simp [rho]; omega
    · rw [astep_barrier_mid hp hsn]; simp [rho]
  · have hs := hinf hp
    rw [rho_inform hp]
    by_cases ht : v.token = true
    · by_cases hf : x.r.f < x.r.own.2
      · rw [astep_inform_msg hp ht hf]; simp [rho]
      · rw [astep_inform_halt hp ht hf]; simp [rho]; omega
    · rw [astep_inform_skip hp (by simpa using ht)]; simp [rho]
  · have hs := hdep hp
    rw [rho_deploy hp]
    by_cases hs1 : x.r.s ≤ 1
    · rw [astep_deploy_halt hp hs1]; simp [rho]; omega
    · rw [astep_deploy_mid hp hs1]; simp [rho]; omega
  · exact absurd hp hx

/-- **A step that does not move** halts the agent or leaves it a follower. -/
theorem astep_stay (h : (astep n k x v).2.2 = false) :
    (astep n k x v).1.ph = .halt ∨ (astep n k x v).1.ph = .follower := by
  cases hp : x.ph
  · by_cases hk : k ≤ 1
    · rw [astep_start_one hp hk]; simp
    · rw [astep_start_two hp (by omega)] at h; simp at h
  · by_cases hsn : (lapStep n x.r v.token v.occupied).s = n
    · cases hd : decideLap (lapStep n x.r v.token v.occupied)
      · rw [astep_lap_leader hp hsn hd] at h; simp at h
      · rw [astep_lap_next hp hsn hd] at h; simp at h
      · rw [astep_lap_follower hp hsn hd]; simp
    · rw [astep_lap_mid hp hsn] at h; simp at h
  · cases hi : v.inbox with
    | nil => rw [astep_follower_nil hp hi]; simp [hp]
    | cons m l =>
      by_cases hm : m = 0
      · subst hm; rw [astep_follower_zero hp hi]; simp
      · rw [astep_follower_pos hp hi hm] at h; simp at h
  · by_cases hsn : x.r.s + 1 = n
    · rw [astep_barrier_last hp hsn] at h; simp at h
    · rw [astep_barrier_mid hp hsn] at h; simp at h
  · by_cases ht : v.token = true
    · by_cases hf : x.r.f < x.r.own.2
      · rw [astep_inform_msg hp ht hf] at h; simp at h
      · rw [astep_inform_halt hp ht hf]; simp
    · rw [astep_inform_skip hp (by simpa using ht)] at h; simp at h
  · by_cases hs1 : x.r.s ≤ 1
    · rw [astep_deploy_halt hp hs1]; simp
    · rw [astep_deploy_mid hp hs1] at h; simp at h
  · left; simp only [astep, hp]

end Rho

/-! ## The potential along an execution -/

section Run

variable {w : UInstance} (sch : ASchedule w.k)

/-- The circuit in which agent `i` stops being active. -/
noncomputable def eOf (w : UInstance) (i : Fin w.k) : ℕ := elimLap (homes w) (w.start i)

theorem runA_succ_of_sch {u : ℕ} {i : Fin w.k} (hsi : sch u = i) :
    runA logDeploy w sch (u + 1) = event logDeploy w.start (runA logDeploy w sch u) i := by
  show event _ _ _ (sch u) = _; rw [hsi]

theorem absSt_succ_of_not_servedAt {u : ℕ} {i : Fin w.k} (h : ¬ ServedAt logDeploy w sch u i) :
    absSt (runA logDeploy w sch (u + 1)) i = absSt (runA logDeploy w sch u) i := by
  show absSt (event logDeploy w.start (runA logDeploy w sch u) (sch u)) i = _
  by_cases hsi : sch u = i
  · have hns : ¬ Served (runA logDeploy w sch u) i := fun hs => h ⟨hsi, hs⟩
    rw [hsi, event_of_not_served _ hns]
  · exact event_absSt_ne _ (Ne.symm hsi)

theorem halt_succ (hw : InstanceOk w) {u : ℕ} {i : Fin w.k}
    (h : (absSt (runA logDeploy w sch u) i).ph = .halt) :
    (absSt (runA logDeploy w sch (u + 1)) i).ph = .halt := by
  show (absSt (event logDeploy w.start (runA logDeploy w sch u) (sch u)) i).ph = _
  by_cases hsi : sch u = i
  · rw [hsi, event_of_halted (inv_run hw sch u) h]; exact h
  · rw [event_absSt_ne _ (Ne.symm hsi)]; exact h

/-- **Halting is forever.** -/
theorem halt_mono (hw : InstanceOk w) {u u' : ℕ} (hu : u ≤ u') {i : Fin w.k}
    (h : (absSt (runA logDeploy w sch u) i).ph = .halt) :
    (absSt (runA logDeploy w sch u') i).ph = .halt := by
  induction u', hu using Nat.le_induction with
  | base => exact h
  | succ u' _ ih => exact halt_succ sch hw ih

/-- **A service of a non-halted agent** runs the program, and the event is a departure exactly
when the program moves. -/
theorem service (hw : InstanceOk w) {u : ℕ} {i : Fin w.k} (hs : ServedAt logDeploy w sch u i)
    (hnh : (absSt (runA logDeploy w sch u) i).ph ≠ .halt) :
    ∃ v : AView ℕ, absSt (runA logDeploy w sch (u + 1)) i =
        (astep w.n w.k (absSt (runA logDeploy w sch u) i) v).1 ∧
      (Departs logDeploy w sch u ↔
        (astep w.n w.k (absSt (runA logDeploy w sch u) i) v).2.2 = true) := by
  obtain ⟨hsi, hserv⟩ := hs
  obtain ⟨h1, h2⟩ := served_astep hw (inv_run hw sch u) hserv hnh
  have hrun := runA_succ_of_sch sch hsi
  refine ⟨_, by rw [hrun]; exact h1, ?_⟩
  unfold Departs
  rw [hrun, hsi, h2]
  constructor
  · rintro ⟨-, p, hp⟩
    by_contra hb
    rw [ite_eq_right hb] at hp; cases hp
  · intro hb
    exact ⟨hserv, _, ite_eq_left hb⟩

/-- A halted agent does not depart. -/
theorem not_departs_of_halt (hw : InstanceOk w) {u : ℕ} {i : Fin w.k} (hsi : sch u = i)
    (hh : (absSt (runA logDeploy w sch u) i).ph = .halt) : ¬ Departs logDeploy w sch u := by
  rintro ⟨-, p, hp⟩
  rw [runA_succ_of_sch sch hsi, event_of_halted (inv_run hw sch u) hh, hsi,
    sat_halt ((inv_run hw sch u).sat i) hh] at hp
  cases hp

/-- The facts of the invariant that the potential needs. -/
theorem rho_hyps (hw : InstanceOk w) {c : Cfg logDeploy w.n w.k} (hc : Inv w c) (i : Fin w.k) :
    ((absSt c i).ph = .lap → (absSt c i).j ≤ eOf w i ∧ (absSt c i).r.s < w.n) ∧
    ((absSt c i).ph = .barrier → (absSt c i).r.s < w.n) ∧
    ((absSt c i).ph = .inform → (absSt c i).r.s < w.n) ∧
    ((absSt c i).ph = .deploy → 1 ≤ (absSt c i).r.s ∧ (absSt c i).r.s < w.n) := by
  refine ⟨fun hp => ?_, fun hp => (sat_barrier (hc.sat i) hp).2.1, fun hp => ?_,
    fun hp => inv_deploy_bounds hw hc hp⟩
  · obtain ⟨hmem, hj, hs, -⟩ := sat_lap (hc.sat i) hp
    exact ⟨(mem_act_iff (mem_homes i) hj).1 hmem, hs⟩
  · obtain ⟨h1, h2⟩ := inv_inform_s_lt hc hp; omega

/-- **The potential is at most `(E + 3) n`.** -/
theorem rho_le (hw : InstanceOk w) {c : Cfg logDeploy w.n w.k} (hc : Inv w c) (i : Fin w.k) :
    rho w.n (eOf w i) (absSt c i) ≤ eOf w i * w.n + 3 * w.n := by
  obtain ⟨hl, hb, hi, hd⟩ := rho_hyps hw hc i
  cases hp : (absSt c i).ph
  · rw [rho_start hp]; omega
  · obtain ⟨hj, hs⟩ := hl hp
    have := Nat.mul_le_mul_right w.n hj
    rw [rho_lap hp]; omega
  · rw [rho_follower hp]; omega
  · have := hb hp; rw [rho_barrier hp]; omega
  · have := hi hp; rw [rho_inform hp]; omega
  · rw [rho_deploy hp]; omega
  · rw [rho_halt hp]

open Classical in
/-- **A service** does not lower the potential, raises it on a departure, and an agent that does
not depart halts or is a follower. -/
theorem rho_service (hw : InstanceOk w) {u : ℕ} {i : Fin w.k}
    (hs : ServedAt logDeploy w sch u i) (hnh : (absSt (runA logDeploy w sch u) i).ph ≠ .halt) :
    rho w.n (eOf w i) (absSt (runA logDeploy w sch u) i) +
        (if Departs logDeploy w sch u then 1 else 0) ≤
      rho w.n (eOf w i) (absSt (runA logDeploy w sch (u + 1)) i) ∧
    (¬ Departs logDeploy w sch u →
      (absSt (runA logDeploy w sch (u + 1)) i).ph = .halt ∨
        (absSt (runA logDeploy w sch (u + 1)) i).ph = .follower) := by
  obtain ⟨v, hy, hdep⟩ := service sch hw hs hnh
  obtain ⟨hl, hb, hi, hd⟩ := rho_hyps hw (inv_run hw sch u) i
  have hy' : (astep w.n w.k (absSt (runA logDeploy w sch u) i) v).1.ph = .deploy →
      (astep w.n w.k (absSt (runA logDeploy w sch u) i) v).1.r.s < w.n := fun h => by
    rw [← hy] at h ⊢; exact ((rho_hyps hw (inv_run hw sch (u + 1)) i).2.2.2 h).2
  have key := rho_astep (E := eOf w i) hnh hl hb hi (fun h => (hd h).2) hy'
  refine ⟨?_, fun hnd => ?_⟩
  · rw [hy]
    by_cases hD : Departs logDeploy w sch u
    · rw [ite_eq_left hD]; rw [ite_eq_left (hdep.1 hD)] at key; exact key
    · rw [ite_eq_right hD]; omega
  · have hb' : (astep w.n w.k (absSt (runA logDeploy w sch u) i) v).2.2 = false := by
      by_contra h; exact hnd (hdep.2 (by simpa using h))
    rw [hy]; exact astep_stay hb'

open Classical in
/-- **The departures of one agent** are at most its potential. -/
theorem departs_le (hw : InstanceOk w) (i : Fin w.k) : ∀ t,
    (∑ u ∈ Finset.range t, if sch u = i ∧ Departs logDeploy w sch u then 1 else 0) ≤
      rho w.n (eOf w i) (absSt (runA logDeploy w sch t) i)
  | 0 => by simp
  | t + 1 => by
    rw [Finset.sum_range_succ]
    have ih := departs_le hw i t
    by_cases hsv : ServedAt logDeploy w sch t i
    · by_cases hh : (absSt (runA logDeploy w sch t) i).ph = .halt
      · have hD := not_departs_of_halt sch hw hsv.1 hh
        rw [ite_eq_right (fun h => hD h.2)]
        rw [rho_halt hh] at ih
        rw [rho_halt (halt_succ sch hw hh)]
        omega
      · obtain ⟨h1, -⟩ := rho_service sch hw hsv hh
        have : (if sch t = i ∧ Departs logDeploy w sch t then 1 else 0) =
            if Departs logDeploy w sch t then 1 else 0 := by simp [hsv.1]
        omega
    · rw [absSt_succ_of_not_servedAt sch hsv]
      have : ¬ (sch t = i ∧ Departs logDeploy w sch t) := fun ⟨h1, h2⟩ =>
        hsv ⟨h1, by rw [← h1]; exact h2.1⟩
      rw [ite_eq_right this]; omega

/-- **The active circuits of all agents**: `Σ_i (E_i + 1) = Σ_{j ≤ J} |act H j| ≤ 2k`. -/
theorem sum_eOf_le (hw : InstanceOk w) : ∑ i : Fin w.k, (eOf w i + 1) ≤ 2 * w.k := by
  classical
  have := neZero_of hw
  have h1 : ∑ i : Fin w.k, (eOf w i + 1) = ∑ h ∈ homes w, (elimLap (homes w) h + 1) := by
    rw [homes, Finset.sum_image (fun a _ b _ hab => hw.2.2.2 hab)]; rfl
  have h2 : ∀ h ∈ homes w, elimLap (homes w) h + 1 =
      ∑ j ∈ Finset.range (finalLap (homes w) + 1), if h ∈ act (homes w) j then 1 else 0 := by
    intro h hh
    rw [Finset.sum_boole]
    have : (Finset.range (finalLap (homes w) + 1)).filter (fun j => h ∈ act (homes w) j) =
        Finset.range (elimLap (homes w) h + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have hE : elimLap (homes w) h ≤ finalLap (homes w) := elimLap_le
      constructor
      · rintro ⟨hj, hm⟩; have := (mem_act_iff hh (by omega)).1 hm; omega
      · intro hj; exact ⟨by omega, (mem_act_iff hh (by omega)).2 (by omega)⟩
    rw [this, Finset.card_range]; simp
  have h3 : ∀ j ∈ Finset.range (finalLap (homes w) + 1),
      (∑ h ∈ homes w, if h ∈ act (homes w) j then 1 else 0) = (act (homes w) j).card := by
    intro j _
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 (act_subset (homes w) j)]
    simp
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm, Finset.sum_congr rfl h3]
  have := sum_card_act_le (homes_nonempty hw)
  rw [card_homes hw] at this
  exact this

/-- **The moves of `logDeploy`**: at most `4 k n` departures in every execution. -/
theorem logDeploy_moveBound (hw : InstanceOk w) : AMoveBound logDeploy w (4 * w.k * w.n) := by
  classical
  intro sch _ t
  have hsplit : aMovesBy logDeploy w sch t = ∑ i : Fin w.k, ∑ u ∈ Finset.range t,
      (if sch u = i ∧ Departs logDeploy w sch u then 1 else 0) := by
    unfold aMovesBy
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hD : Departs logDeploy w sch u
    · simp [hD]
    · simp [hD]
  rw [hsplit]
  have hsum := sum_eOf_le hw
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  calc _ ≤ ∑ i : Fin w.k, (eOf w i * w.n + 3 * w.n) :=
        Finset.sum_le_sum fun i _ =>
          (departs_le sch hw i t).trans (rho_le hw (inv_run hw sch t) i)
    _ = (∑ i : Fin w.k, eOf w i) * w.n + w.k * (3 * w.n) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp
    _ ≤ 4 * w.k * w.n := by
        have : (∑ i : Fin w.k, eOf w i) * w.n ≤ w.k * w.n := Nat.mul_le_mul_right _ (by omega)
        nlinarith


/-! ## Progress -/

/-- **Progress of one agent**: if from `s₀` on every service of the non-halted agent halts it or
raises `φ`, then at `t` it has halted or `φ` has grown by its number of services in `[s₀, t)`. -/
theorem halt_or_grow (hw : InstanceOk w) (i : Fin w.k) (φ : AS → ℕ) (s₀ : ℕ)
    (hstep : ∀ u, s₀ ≤ u → ServedAt logDeploy w sch u i →
      (absSt (runA logDeploy w sch u) i).ph ≠ .halt →
      (absSt (runA logDeploy w sch (u + 1)) i).ph = .halt ∨
        φ (absSt (runA logDeploy w sch u) i) + 1 ≤ φ (absSt (runA logDeploy w sch (u + 1)) i)) :
    ∀ t, s₀ ≤ t → (absSt (runA logDeploy w sch t) i).ph = .halt ∨
      φ (absSt (runA logDeploy w sch s₀) i) +
          ((Finset.Ico s₀ t).filter fun u => ServedAt logDeploy w sch u i).card ≤
        φ (absSt (runA logDeploy w sch t) i) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => right; simp
  | succ t hst ih =>
    rw [card_filter_Ico_succ _ hst]
    by_cases hh : (absSt (runA logDeploy w sch t) i).ph = .halt
    · exact Or.inl (halt_succ sch hw hh)
    · rcases ih with h | h
      · exact absurd h hh
      · by_cases hsv : ServedAt logDeploy w sch t i
        · rcases hstep t hst hsv hh with h' | h'
          · exact Or.inl h'
          · right; rw [ite_eq_left hsv]; omega
        · right; rw [ite_eq_right hsv, absSt_succ_of_not_servedAt sch hsv]; omega

/-- **A leader halts after `(J + 3) n + 1` services**: every service before it halts is a
departure (a leader is never a follower), and its potential is at most `(J + 3) n`. -/
theorem leader_halted (hw : InstanceOk w) {i : Fin w.k}
    (hL : w.start i ∈ leaders (homes w)) {s : ℕ}
    (hcnt : finalLap (homes w) * w.n + 3 * w.n + 1 ≤
      ((Finset.range s).filter fun u => ServedAt logDeploy w sch u i).card) :
    (absSt (runA logDeploy w sch s) i).ph = .halt := by
  classical
  have hE : eOf w i = finalLap (homes w) := elimLap_leader hL
  have hstep : ∀ u, 0 ≤ u → ServedAt logDeploy w sch u i →
      (absSt (runA logDeploy w sch u) i).ph ≠ .halt →
      (absSt (runA logDeploy w sch (u + 1)) i).ph = .halt ∨
        rho w.n (eOf w i) (absSt (runA logDeploy w sch u) i) + 1 ≤
          rho w.n (eOf w i) (absSt (runA logDeploy w sch (u + 1)) i) := by
    intro u _ hsv hnh
    obtain ⟨h1, h2⟩ := rho_service sch hw hsv hnh
    by_cases hD : Departs logDeploy w sch u
    · right; rw [ite_eq_left hD] at h1; exact h1
    · rcases h2 hD with h | h
      · exact Or.inl h
      · exact absurd hL (inv_follower_not_leader (inv_run hw sch (u + 1)) h).1
  rcases halt_or_grow sch hw i _ 0 hstep s (Nat.zero_le _) with h | h
  · exact h
  · exfalso
    have hle := rho_le hw (inv_run hw sch s) i
    rw [← Finset.range_eq_Ico, show runA logDeploy w sch 0 = initA logDeploy w from rfl,
      absSt_initA, rho_start rfl] at h
    rw [hE] at hle h
    omega

/-- **Once every leader has halted** (`k ≥ 2`), every agent is a follower, deploys, or has
halted: no agent is left in `start`/`lap` (the barrier clause), and the agents in `barrier` and
`inform` are leaders. -/
theorem late_phase (hw : InstanceOk w) {c : Cfg logDeploy w.n w.k} (hc : Inv w c)
    (hk : 2 ≤ w.k) (hL : ∀ a, w.start a ∈ leaders (homes w) → (absSt c a).ph = .halt)
    (i : Fin w.k) :
    (absSt c i).ph = .follower ∨ (absSt c i).ph = .deploy ∨ (absSt c i).ph = .halt := by
  have := neZero_of hw
  obtain ⟨ℓ, hℓ⟩ := leaders_nonempty (homes_nonempty hw)
  obtain ⟨a, ha⟩ := exists_of_mem_homes (leaders_subset hℓ)
  have haL : (absSt c a).ph = .halt := hL a (by rw [ha]; exact hℓ)
  cases hp : (absSt c i).ph
  · exact absurd (Or.inr (Or.inr haL)) (hc.bar hk i a (Or.inl hp))
  · exact absurd (Or.inr (Or.inr haL)) (hc.bar hk i a (Or.inr hp))
  · simp
  · have := hL i (inv_leader_of_barrier_inform hc (Or.inl hp)); rw [hp] at this; cases this
  · have := hL i (inv_leader_of_barrier_inform hc (Or.inr hp)); rw [hp] at this; cases this
  · simp
  · simp

/-- Once every leader has halted, every follower has its message. -/
theorem follower_inbox_ne (hw : InstanceOk w) {c : Cfg logDeploy w.n w.k} (hc : Inv w c)
    (hk : 2 ≤ w.k) (hL : ∀ a, w.start a ∈ leaders (homes w) → (absSt c a).ph = .halt)
    {o : Fin w.k} (hfo : (absSt c o).ph = .follower) : c.inbox o ≠ [] := by
  have := neZero_of hw
  obtain ⟨hlead, -, -, -⟩ := follower_decomp (mem_homes o) (sat_follower (hc.sat o) hfo).1
  obtain ⟨a, ha⟩ := exists_of_mem_homes (leaders_subset hlead)
  exact inv_msg hc hk hfo ha (hL a (by rw [ha]; exact hlead))

/-- **Every agent halts within `n` services after every leader has halted** (`k ≥ 2`): its
potential is at least `(E + 1) n` then, every service raises it until it halts, and it is below
`(E + 2) n` while it has not halted. -/
theorem all_halted (hw : InstanceOk w) (hk : 2 ≤ w.k) {s t : ℕ} (hst : s ≤ t)
    (hL : ∀ a, w.start a ∈ leaders (homes w) → (absSt (runA logDeploy w sch s) a).ph = .halt)
    (i : Fin w.k)
    (hcnt : w.n ≤ ((Finset.Ico s t).filter fun u => ServedAt logDeploy w sch u i).card) :
    (absSt (runA logDeploy w sch t) i).ph = .halt := by
  classical
  have hLu : ∀ u, s ≤ u → ∀ a, w.start a ∈ leaders (homes w) →
      (absSt (runA logDeploy w sch u) a).ph = .halt :=
    fun u hu a ha => halt_mono sch hw hu (hL a ha)
  have hstep : ∀ u, s ≤ u → ServedAt logDeploy w sch u i →
      (absSt (runA logDeploy w sch u) i).ph ≠ .halt →
      (absSt (runA logDeploy w sch (u + 1)) i).ph = .halt ∨
        rho w.n (eOf w i) (absSt (runA logDeploy w sch u) i) + 1 ≤
          rho w.n (eOf w i) (absSt (runA logDeploy w sch (u + 1)) i) := by
    intro u hu hsv hnh
    have hc := inv_run hw sch u
    obtain ⟨h1, h2⟩ := rho_service sch hw hsv hnh
    by_cases hD : Departs logDeploy w sch u
    · right; rw [ite_eq_left hD] at h1; exact h1
    · rcases h2 hD with h | h
      · exact Or.inl h
      · exfalso
        have hrun := runA_succ_of_sch sch hsv.1
        rcases late_phase hw hc hk (hLu u hu) i with hp | hp | hp
        · have hne := follower_inbox_ne hw hc hk (hLu u hu) hp
          rcases (served_follower hw hc hsv.2 hp).2 hne with ⟨hd, -⟩ | hd <;>
            rw [← hrun, h] at hd <;> cases hd
        · obtain ⟨d1, d2⟩ := served_deploy hw hc hsv.2 hp
          rw [← hrun, h] at d1 d2
          by_cases hs1 : (absSt (runA logDeploy w sch u) i).r.s ≤ 1
          · exact absurd (d1 hs1) (by decide)
          · exact absurd (d2 hs1).1 (by decide)
        · exact hnh hp
  rcases halt_or_grow sch hw i _ s hstep t hst with h | h
  · exact h
  · by_contra hnh
    have hn := hw.1
    have hlow : eOf w i * w.n + w.n ≤ rho w.n (eOf w i) (absSt (runA logDeploy w sch s) i) := by
      rcases late_phase hw (inv_run hw sch s) hk hL i with hp | hp | hp
      · rw [rho_follower hp]
      · have := (rho_hyps hw (inv_run hw sch s) i).2.2.2 hp; rw [rho_deploy hp]; omega
      · exact absurd (halt_mono sch hw hst hp) hnh
    have hup : rho w.n (eOf w i) (absSt (runA logDeploy w sch t) i) <
        eOf w i * w.n + 2 * w.n := by
      rcases late_phase hw (inv_run hw sch t) hk (hLu t hst) i with hp | hp | hp
      · rw [rho_follower hp]; omega
      · have := (rho_hyps hw (inv_run hw sch t) i).2.2.2 hp; rw [rho_deploy hp]; omega
      · exact absurd hp hnh
    omega

end Run

/-! ## The time bound -/

/-- **The time of `logDeploy`**: under every fair schedule the goal holds once
`(J + 4) n + 1` rounds have ended (`J = finalLap (homes w)`), one round when `k = 1`. -/
theorem logDeploy_timeBound {w : UInstance} (hw : InstanceOk w) (ax : UDAxes)
    (hax : ax.goal = .exact) :
    ATimeBound ax logDeploy w
      (if w.k = 1 then 1 else (finalLap (homes w) + 4) * w.n + 1) := by
  intro sch _hf t ht
  refine done_of_halted hw (inv_run hw sch t) (fun i => ?_) ax hax
  split_ifs at ht with hk1
  · have hcnt := served_count_of_rounds logDeploy w sch 1 t ht i
    have hstep : ∀ u, 0 ≤ u → ServedAt logDeploy w sch u i →
        (absSt (runA logDeploy w sch u) i).ph ≠ .halt →
        (absSt (runA logDeploy w sch (u + 1)) i).ph = .halt ∨
          (fun _ => 0) (absSt (runA logDeploy w sch u) i) + 1 ≤
            (fun _ => 0) (absSt (runA logDeploy w sch (u + 1)) i) := by
      intro u _ hsv hnh
      left
      have hc := inv_run hw sch u
      have hs : (absSt (runA logDeploy w sch u) i).ph = .start :=
        (inv_k_one hc hk1 i).resolve_right hnh
      obtain ⟨h1, -⟩ := served_astep hw hc hsv.2 hnh
      rw [runA_succ_of_sch sch hsv.1, h1, astep_start_one hs (by omega)]
    rcases halt_or_grow sch hw i (fun _ => 0) 0 hstep t (Nat.zero_le _) with h | h
    · exact h
    · rw [← Finset.range_eq_Ico] at h; omega
  · have hk : 2 ≤ w.k := by have := hw.2.1; omega
    have hT : (finalLap (homes w) + 4) * w.n + 1 =
        (finalLap (homes w) * w.n + 3 * w.n + 1) + w.n := by ring
    rw [hT] at ht
    obtain ⟨s, hst, hR, hcnt⟩ := eRoundsBy_split logDeploy w sch _ w.n t ht
    have hL : ∀ a, w.start a ∈ leaders (homes w) →
        (absSt (runA logDeploy w sch s) a).ph = .halt := fun a ha =>
      leader_halted sch hw ha (served_count_of_rounds logDeploy w sch _ s hR a)
    exact all_halted sch hw hk hst hL i (hcnt i)

/-! ## The measures of the event model -/

section Measures

variable {w : UInstance}

/-- `2 ^ J ≤ k`, so the last circuit is at most `log₂ k`. -/
theorem finalLap_le_log2 (hw : InstanceOk w) : finalLap (homes w) ≤ Nat.log2 w.k := by
  have := neZero_of hw
  have h := two_pow_finalLap_le (homes_nonempty hw)
  rw [card_homes hw] at h
  exact (Nat.le_log2 (by have := hw.2.1; omega)).2 h

/-- **The time of `logDeploy` is `O(n log k)`**: at most `5 n log₂ k + 5` rounds. -/
theorem logDeploy_aTime_le (hw : InstanceOk w) (ax : UDAxes) (hax : ax.goal = .exact) :
    aTime ax logDeploy w ≤ 5 * (w.n * Nat.log2 w.k) + 5 := by
  refine (aTime_le ax logDeploy w (logDeploy_timeBound hw ax hax)).trans ?_
  split_ifs with hk1
  · omega
  · have hk : 2 ≤ w.k := by have := hw.2.1; omega
    have hL1 : 1 ≤ Nat.log2 w.k := (Nat.le_log2 (by omega)).2 (by simpa using hk)
    have hJ := finalLap_le_log2 hw
    have h1 : (finalLap (homes w) + 4) * w.n ≤ (Nat.log2 w.k + 4) * w.n :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (Nat.log2 w.k + 4) * w.n ≤ 5 * (w.n * Nat.log2 w.k) := by nlinarith
    omega

/-- **The moves of `logDeploy` are `O(kn)`**: at most `4 k n`. -/
theorem logDeploy_aMoves_le (hw : InstanceOk w) : aMoves logDeploy w ≤ 4 * (w.k * w.n) := by
  refine (aMoves_le logDeploy w (logDeploy_moveBound hw)).trans (le_of_eq ?_)
  ring

/-- **`logDeploy` solves every well-formed instance** (exact uniform deployment). -/
theorem logDeploy_solves (hw : InstanceOk w) (ax : UDAxes) (hax : ax.goal = .exact) :
    ASolves ax logDeploy w :=
  solves_of_timeBound logDeploy w ax hw (logDeploy_timeBound hw ax hax)

end Measures

end MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy
