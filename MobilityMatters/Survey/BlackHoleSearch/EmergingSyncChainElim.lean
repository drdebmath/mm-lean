module

public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainStep
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainLemmas

@[expose] public section

/-!
# Four agents and the cautious chain movement: the elimination (hub task 449, part B3)

[Kaur2026Black] §3.2, Theorem 3.1, case (i) (p. 23: the walk reaches the black hole and the
prober that enters it is missed by its watcher), for the protocol
`EmergingSyncChainProto.chainProto`: once the black hole has appeared, if it is the node `v_i` or
`v_{i+1}` of the walk at the start of the step `i`, no agent is active two steps later.

| source | Lean name | status |
|---|---|---|
| [Kaur2026Black] Theorem 3.1, case (i) (for this protocol) | `inv_elim` | PROVED |
| the black hole on `v_i` (the back prober dies there) | `front_elim`, `back_elim` | PROVED |
| the black hole on `v_{i+1}` (front pair dies, back pair advances) | `front_run`, `back_run`, `next_core` | PROVED |

The proof does not use `inv_step` (part B2): it follows the run round by round with the
rule `step` (`round_wait`, `round_go`, `round_stop`, derived from `EmergingSyncChainBack.rd_wait`,
`rd_go`, `rd_stop` at the times `t₀ = t = 0` by `rnd_now`, `rnd_never`), every active agent carrying its own
identifier (`ids_ok`), so a watcher finds its prober iff it is active on its node (`find_mate`).
Only the statuses matter here (no agent active), not the correctness of the reports.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainElim

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
open MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto

/- The generic helpers (`step_id`, `res_chain`, `res_dec`, `ids_ok`, `find_unique`, `find_mate`
and the walk lemmas `wk_succ_eq`, `pw_lt`, `pw_ltD`, `entry_lt`, `nbr_entry'`, `nbr_pw`): the one
copy is `EmergingSyncChainLemmas` (hub task 489), re-exported here under the old names. -/
export MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainLemmas (step_id res_chain res_dec
  ids_ok find_unique find_mate wk_succ_eq pw_lt pw_ltD entry_lt nbr_entry' nbr_pw)

/-- The round of `EmergingSyncChainBack` with the black hole present (`t₀ = t = 0`) is the
round with the black hole at `u`. -/
theorem rnd_now {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (c : SConfig V ℕ ℕ D 4) :
    EmergingSyncChainBack.rnd G L u 0 0 c = eround (net G) (some u) (chainProto L D) c := by
  simp [EmergingSyncChainBack.rnd, hole]

/-- The round of `EmergingSyncChainBack` before the appearance (`t₀ = 1`, `t = 0`) is the round
without a black hole. -/
theorem rnd_never {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (c : SConfig V ℕ ℕ D 4) :
    EmergingSyncChainBack.rnd G L u 1 0 c = eround (net G) none (chainProto L D) c := by
  simp [EmergingSyncChainBack.rnd, hole]

/-- One round of an agent that waits (from `EmergingSyncChainBack.rd_wait`, plus the entry). -/
theorem round_wait {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ)
    (u : V) (c : SConfig V ℕ ℕ D 4) (j : Fin 4) (s s1 : EmergingSyncChainProto.St)
    (hh : c.status j = .here) (hs : c.state j = enc s)
    (hstep : EmergingSyncChainProto.step L s (G.degree (c.pos j)) (((c.entry j).map Fin.val).getD 0)
          ((mateIds c j).map (fun m => dec (c.state m))) = (s1, Mv.wait))
    (hp : c.pos j ≠ u) :
    (eround (net G) (some u) (chainProto L D) c).status j = .here ∧
      (eround (net G) (some u) (chainProto L D) c).pos j = c.pos j ∧
      (eround (net G) (some u) (chainProto L D) c).entry j = c.entry j ∧
      (eround (net G) (some u) (chainProto L D) c).state j = enc s1 := by
  -- status, position and state: `EmergingSyncChainBack.rd_wait` at `t₀ = t = 0`
  obtain ⟨h1, h2, h3⟩ := EmergingSyncChainBack.rd_wait G L u 0 0 c j s s1 hh hs hstep
  rw [rnd_now] at h1 h2 h3
  -- the entry port (not stated by `rd_wait`)
  have hr := res_chain G L c j s hs
  rw [hstep] at hr
  have hpm : pmove (net G) (chainProto L D) c j = (c.pos j, c.entry j, .here) := by
    simp only [pmove, hh, hr, ite_true]; simp [toAct, afterN]
  exact ⟨by simpa [hp] using h1, h2, by simp [eround, hpm], h3⟩

/-- One round of an agent that moves through a valid port to a node other than the black hole
(from `EmergingSyncChainBack.rd_go`). -/
theorem round_go {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ)
    (u : V) (c : SConfig V ℕ ℕ D 4) (j : Fin 4) (s s1 : EmergingSyncChainProto.St) (p : ℕ)
    (hh : c.status j = .here) (hs : c.state j = enc s)
    (hstep : EmergingSyncChainProto.step L s (G.degree (c.pos j)) (((c.entry j).map Fin.val).getD 0)
          ((mateIds c j).map (fun m => dec (c.state m))) = (s1, Mv.go p))
    (hpd : p < G.degree (c.pos j)) :
    ∃ hD : p < D,
      (eround (net G) (some u) (chainProto L D) c).pos j = G.nbr (c.pos j) ⟨p, hD⟩ ∧
      (eround (net G) (some u) (chainProto L D) c).entry j = some (G.rev (c.pos j) ⟨p, hD⟩) ∧
      (eround (net G) (some u) (chainProto L D) c).state j = enc s1 ∧
      (G.nbr (c.pos j) ⟨p, hD⟩ ≠ u →
        (eround (net G) (some u) (chainProto L D) c).status j = .here) ∧
      (G.nbr (c.pos j) ⟨p, hD⟩ = u →
        (eround (net G) (some u) (chainProto L D) c).status j = .dead) := by
  obtain ⟨hD, h1, h2, h3, h4⟩ := EmergingSyncChainBack.rd_go G L u 0 0 c j s s1 p hh hs hstep hpd
  rw [rnd_now] at h1 h2 h3 h4
  exact ⟨hD, h1, h2, h3, fun hne => by simpa [hne] using h4, fun heq => by simpa [heq] using h4⟩

/-- One round of an agent that stops with a valid port (from `EmergingSyncChainBack.rd_stop`). -/
theorem round_stop {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ)
    (B : Option V) (c : SConfig V ℕ ℕ D 4) (j : Fin 4) (s s1 : EmergingSyncChainProto.St) (p : ℕ)
    (hh : c.status j = .here) (hs : c.state j = enc s)
    (hstep : EmergingSyncChainProto.step L s (G.degree (c.pos j)) (((c.entry j).map Fin.val).getD 0)
          ((mateIds c j).map (fun m => dec (c.state m))) = (s1, Mv.stop p))
    (hpd : p < G.degree (c.pos j)) :
    (eround (net G) B (chainProto L D) c).status j ≠ .here := by
  cases B with
  | none =>
    obtain ⟨_hD, -, h1⟩ := EmergingSyncChainBack.rd_stop G L (c.pos j) 1 0 c j s p hh hs
      (by rw [hstep]) hpd
    rw [rnd_never] at h1
    rw [h1]; split_ifs <;> simp
  | some u =>
    obtain ⟨_hD, -, h1⟩ := EmergingSyncChainBack.rd_stop G L u 0 0 c j s p hh hs (by rw [hstep]) hpd
    rw [rnd_now] at h1
    rw [h1]; split_ifs <;> simp

/-! ### The rounds of the rule `step` -/


/-- A back watcher waits in the rounds other than `2` and `5`. -/
theorem step_bw_wait (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0)
    (hf : s.front = false) (hid : s.id % 2 = 1) (h2 : (s.t - 1) % 6 ≠ 2)
    (h5 : (s.t - 1) % 6 ≠ 5) :
    EmergingSyncChainProto.step L s deg e ms =
      ({ s with t := s.t + 1, port := s.port }, Mv.wait) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  simp [EmergingSyncChainProto.step, ht, hf, hid', h2, h5]

/-- Front prober, round `0`: towards the back node. -/
theorem step_fp0 (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (hf : s.front = true) (hid : s.id % 2 = 0)
    (h0 : (s.t - 1) % 6 = 0) (P : ℕ) (hP : (if s.t = 1 then e else s.port) = P) :
    EmergingSyncChainProto.step L s deg e ms = ({ s with t := s.t + 1, port := P }, Mv.go P) := by
  subst hP; simp [EmergingSyncChainProto.step, ht, hf, hid, h0]

/-- Front prober, round `1`: back through its entry port. -/
theorem step_fp1 (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (ht1 : s.t ≠ 1) (hf : s.front = true) (hid : s.id % 2 = 0)
    (h1 : (s.t - 1) % 6 = 1) :
    EmergingSyncChainProto.step L s deg e ms =
      ({ s with t := s.t + 1, port := s.port }, Mv.go e) := by
  simp [EmergingSyncChainProto.step, ht, ht1, hf, hid, h1]

/-- Front prober, round `2`: the probe of the next node. -/
theorem step_fp2 (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (ht1 : s.t ≠ 1) (hf : s.front = true) (hid : s.id % 2 = 0)
    (h2 : (s.t - 1) % 6 = 2) :
    EmergingSyncChainProto.step L s deg e ms = ({ s with t := s.t + 1, port := s.port },
      Mv.go ((s.port + bt L ((s.t - 1) / 6 + 1)) % deg)) := by
  simp [EmergingSyncChainProto.step, ht, ht1, hf, hid, h2]

/-- Front watcher, rounds `0, 1, 3`: wait. -/
theorem step_fw_wait (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (hf : s.front = true) (hid : s.id % 2 = 1)
    (h2 : (s.t - 1) % 6 ≠ 2) (h4 : (s.t - 1) % 6 ≠ 4) (h5 : (s.t - 1) % 6 ≠ 5) (P : ℕ)
    (hP : (if s.t = 1 then e else s.port) = P) :
    EmergingSyncChainProto.step L s deg e ms = ({ s with t := s.t + 1, port := P }, Mv.wait) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  subst hP; simp [EmergingSyncChainProto.step, ht, hf, hid', h2, h4, h5]

/-- Front watcher, round `2`, prober present: wait. -/
theorem step_fw2_some (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (ht1 : s.t ≠ 1) (hf : s.front = true) (hid : s.id % 2 = 1)
    (h2 : (s.t - 1) % 6 = 2) (m : EmergingSyncChainProto.St)
    (hm : ms.find? (fun m => decide (m.id = mate s.id)) = some m) :
    EmergingSyncChainProto.step L s deg e ms =
      ({ s with t := s.t + 1, port := s.port }, Mv.wait) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  simp [EmergingSyncChainProto.step, ht, ht1, hf, hid', h2, hm]

/-- Front watcher, round `2`, prober missing: stop. -/
theorem step_fw2_none (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (hf : s.front = true) (hid : s.id % 2 = 1)
    (h2 : (s.t - 1) % 6 = 2) (P : ℕ) (hP : (if s.t = 1 then e else s.port) = P)
    (hm : ms.find? (fun m => decide (m.id = mate s.id)) = none) :
    (EmergingSyncChainProto.step L s deg e ms).2 = Mv.stop P := by
  have hid' : s.id % 2 ≠ 0 := by omega
  have ht1 : s.t ≠ 1 := by omega
  subst hP; simp [EmergingSyncChainProto.step, ht, ht1, hf, hid', h2, hm]

/-- Front watcher, round `4`, prober missing: stop. -/
theorem step_fw4_none (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (ht1 : s.t ≠ 1) (hf : s.front = true) (hid : s.id % 2 = 1)
    (h4 : (s.t - 1) % 6 = 4)
    (hm : ms.find? (fun m => decide (m.id = mate s.id)) = none) :
    (EmergingSyncChainProto.step L s deg e ms).2 =
      Mv.stop ((s.port + bt L ((s.t - 1) / 6 + 1)) % deg) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  simp [EmergingSyncChainProto.step, ht, ht1, hf, hid', h4, hm]

/-- Back prober, rounds `0` and `3`: towards the front node. -/
theorem step_bp0 (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (hf : s.front = false) (hid : s.id % 2 = 0)
    (h0 : (s.t - 1) % 6 = 0 ∨ (s.t - 1) % 6 = 3) :
    EmergingSyncChainProto.step L s deg e ms = ({ s with t := s.t + 1, port := s.port },
      Mv.go s.port) := by
  rcases h0 with h0 | h0 <;> simp [EmergingSyncChainProto.step, ht, hf, hid, h0]

/-- Back prober, round `1`: learn the next port and return. -/
theorem step_bp1 (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (hf : s.front = false) (hid : s.id % 2 = 0)
    (h1 : (s.t - 1) % 6 = 1) :
    EmergingSyncChainProto.step L s deg e ms =
      ({ s with
          t := s.t + 1
          port := s.port
          nport := (e + bt L ((s.t - 1) / 6 + 1)) % deg
          bwd := decide ((e + bt L ((s.t - 1) / 6 + 1)) % deg = e) }, Mv.go e) := by
  simp [EmergingSyncChainProto.step, ht, hf, hid, h1]

/-- Back prober, round `2`: wait. -/
theorem step_bp2 (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (hf : s.front = false) (hid : s.id % 2 = 0)
    (h2 : (s.t - 1) % 6 = 2) :
    EmergingSyncChainProto.step L s deg e ms = ({ s with t := s.t + 1, port := s.port },
      Mv.wait) := by
  simp [EmergingSyncChainProto.step, ht, hf, hid, h2]

/-- Back prober, round `4`: return through the entry port. -/
theorem step_bp4 (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (hf : s.front = false) (hid : s.id % 2 = 0)
    (h4 : (s.t - 1) % 6 = 4) :
    EmergingSyncChainProto.step L s deg e ms = ({ s with t := s.t + 1, port := s.port },
      Mv.go e) := by
  simp [EmergingSyncChainProto.step, ht, hf, hid, h4]

/-- Back prober, round `5` of a forward step: relocate. -/
theorem step_bp5 (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (hf : s.front = false) (hid : s.id % 2 = 0)
    (h5 : (s.t - 1) % 6 = 5) (hb : s.bwd = false) :
    EmergingSyncChainProto.step L s deg e ms = ({ s with t := s.t + 1, port := s.nport },
      Mv.go s.port) := by
  simp [EmergingSyncChainProto.step, ht, hf, hid, h5, hb]

/-- Back watcher, round `2`, prober present: wait. -/
theorem step_bw2_some (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (hf : s.front = false) (hid : s.id % 2 = 1)
    (h2 : (s.t - 1) % 6 = 2) (m : EmergingSyncChainProto.St)
    (hm : ms.find? (fun m => decide (m.id = mate s.id)) = some m) :
    EmergingSyncChainProto.step L s deg e ms = ({ s with t := s.t + 1, port := s.port },
      Mv.wait) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  simp [EmergingSyncChainProto.step, ht, hf, hid', h2, hm]

/-- Back watcher, round `5`, prober present (forward step): relocate. -/
theorem step_bw5_some (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St)
    (ht : s.t ≠ 0) (hf : s.front = false) (hid : s.id % 2 = 1)
    (h5 : (s.t - 1) % 6 = 5) (m : EmergingSyncChainProto.St) (hmb : m.bwd = false)
    (hm : ms.find? (fun m => decide (m.id = mate s.id)) = some m) :
    EmergingSyncChainProto.step L s deg e ms =
      ({ s with t := s.t + 1, port := m.nport, nport := m.nport, bwd := false }, Mv.go s.port) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  simp [EmergingSyncChainProto.step, ht, hf, hid', h5, hm, hmb]



/-! ### The walk -/

/-- The effective port of a front agent at the start of a step. -/
theorem eff_port (j : ℕ) (s : EmergingSyncChainProto.St) (e ei : ℕ) {D : ℕ}
    (en : Option (Fin D)) (he : e = (en.map Fin.val).getD 0) (ht : s.t = tau (j + 1))
    (e1 : ℕ) (h1 : j = 0 → e1 = ei)
    (hc : if j + 1 = 1 then en.map Fin.val = some e1 else s.port = ei) :
    (if s.t = 1 then e else s.port) = ei := by
  by_cases hj : j = 0
  · subst hj
    have : s.t = 1 := by rw [ht]; rfl
    simp only [this, ite_true] at hc ⊢
    rw [he, hc, h1 rfl]; rfl
  · have h1 : s.t ≠ 1 := by rw [ht]; unfold tau; omega
    have h2 : j + 1 ≠ 1 := by omega
    simp only [h1, h2, ite_false] at hc ⊢
    exact hc

/-- **An intact front pair loses its prober when `v_{i+1}` is the black hole** (appeared by
`tau i`, `v_i` safe): the prober dies at `v_{i-1}` (time `tau i + 1`) or at `v_{i+1}` (time
`tau i + 3`) and its watcher stops; neither acts at `tau i + 5`. -/
theorem front_run {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ j : ℕ) (fp fw : Fin 4)
    (hfp : fp.val % 2 = 0) (hfw : fw.val = fp.val + 1)
    (hp : PairOK G h L (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 1))) (j + 1)
      fp fw true)
    (ht : t₀ ≤ tau (j + 1)) (hz : (wk G h L (j + 2)).1 = u) (hy : (wk G h L (j + 1)).1 ≠ u) :
    (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 1) + 5)).status fp ≠ .here ∧
      (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 1) + 5)).status fw ≠ .here := by
  set R := erun (k := 4) (net G) u t₀ h (chainProto L D) with hR
  have hT : tau (j + 1) = 6 * j + 1 := by unfold tau; omega
  have hsucc : ∀ t, tau (j + 1) ≤ t →
      R (t + 1) = eround (net G) (some u) (chainProto L D) (R t) := by
    intro t htt
    have : hole u t₀ (t + 1) = some u := by simp [hole]; omega
    rw [hR, erun, brun_succ, this]
  have hst : ∀ t t', t ≤ t' → ∀ m, (R t).status m ≠ .here → (R t').status m = (R t).status m :=
    fun t t' htt m hm => (brun_not_here_stable _ _ _ _ htt m hm).1
  have hdst : ∀ t t', t ≤ t' → ∀ m, (R t).status m = .dead → (R t').status m = .dead :=
    fun t t' htt m hm => brun_dead_stable _ _ _ _ htt m hm
  have hid := ids_ok G u t₀ h L
  have hmate : fp.val = mate fw.val := by unfold mate; split_ifs <;> omega
  have hfpw : fp ≠ fw := by intro e; rw [e] at hfw; omega
  have hidw2 : fw.val % 2 = 1 := by omega
  obtain ⟨⟨hph, sp, hsp, hidp, htp, hfrp, hposp⟩, ⟨hwh, sw, hsw, hidw, htw, hfrw, hposw⟩⟩ := hp
  simp only [ite_true] at hposp hposw
  set T := tau (j + 1) with hTdef
  set y := (wk G h L (j + 1)).1 with hy_def
  set x := (wk G h L j).1 with hx_def
  set ei := (wk G h L (j + 1)).2 with hei
  have hei_lt : ei < G.degree y := entry_lt G hdeg h L j
  have heiD : ei < D := lt_of_lt_of_le hei_lt (G.degree_le _)
  have hyx : G.nbr y ⟨ei, heiD⟩ = x := nbr_entry' G hdeg h L j heiD
  have hyz : ∀ hD : pw G h L (j + 1) < D, G.nbr y ⟨pw G h L (j + 1), hD⟩ = u := by
    intro hD; rw [← hz]; exact nbr_pw G hdeg h L (j + 1) hD
  -- round `T` (r = 0)
  have hsp0 := step_fp0 L sp (G.degree ((R T).pos fp)) ((((R T).entry fp).map Fin.val).getD 0)
    ((mateIds (R T) fp).map (fun m => dec ((R T).state m))) (by omega) hfrp (by omega)
    (by omega) ei (eff_port j sp _ ei _ rfl htp _ (fun hj => by subst hj; rfl) hposp.2)
  obtain ⟨hD0, hp1pos, hp1ent, hp1s, hp1here, hp1dead⟩ :=
    round_go G L u (R T) fp sp _ ei hph hsp hsp0
    (by rw [hposp.1]; exact hei_lt)
  rw [← hsucc T le_rfl] at hp1pos hp1ent hp1s hp1here hp1dead
  rw [hposp.1, hyx] at hp1pos hp1here hp1dead
  have hsw0 := step_fw_wait L sw (G.degree ((R T).pos fw)) ((((R T).entry fw).map Fin.val).getD 0)
    ((mateIds (R T) fw).map (fun m => dec ((R T).state m))) (by omega) hfrw (by omega)
    (by omega) (by omega) (by omega) ei
    (eff_port j sw _ ei _ rfl htw _ (fun hj => by subst hj; rfl) hposw.2)
  obtain ⟨hw1h, hw1pos, -, hw1s⟩ := round_wait G L u (R T) fw sw _ hwh hsw hsw0
    (by rw [hposw.1]; exact hy)
  rw [← hsucc T le_rfl] at hw1h hw1pos hw1s
  -- the watcher waits in the round `T + 1`
  have hsw1 := step_fw_wait L { sw with t := sw.t + 1, port := ei } (G.degree ((R (T + 1)).pos fw))
    ((((R (T + 1)).entry fw).map Fin.val).getD 0)
    ((mateIds (R (T + 1)) fw).map (fun m => dec ((R (T + 1)).state m))) (by simp)
    (by simpa using hfrw) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) ei
    (by simp; omega)
  obtain ⟨hw2h, hw2pos, -, hw2s⟩ := round_wait G L u (R (T + 1)) fw _ _ hw1h hw1s hsw1
    (by rw [hw1pos, hposw.1]; exact hy)
  rw [← hsucc (T + 1) (by omega)] at hw2h hw2pos hw2s
  by_cases hxu : x = u
  · -- the prober dies at `x` at `T + 1`; the watcher stops in the round `T + 2`
    have hpd := hp1dead hxu
    have hm2 := find_mate (R (T + 2)) (hid (T + 2)) fw fp hmate hfpw
    have hpd2 : (R (T + 2)).status fp = .dead := hdst (T + 1) (T + 2) (by omega) fp hpd
    rw [hpd2] at hm2
    simp only [reduceCtorEq, false_and, ite_false] at hm2
    have hsw2 := step_fw2_none L { { sw with t := sw.t + 1, port := ei } with t :=
      ({ sw with t := sw.t + 1, port := ei } : EmergingSyncChainProto.St).t + 1, port := ei }
      (G.degree ((R (T + 2)).pos fw)) ((((R (T + 2)).entry fw).map Fin.val).getD 0)
      ((mateIds (R (T + 2)) fw).map (fun m => dec ((R (T + 2)).state m))) (by simp)
      (by simpa using hfrw) (by simp; omega) (by simp; omega) ei (by simp)
      (by simpa [hidw] using hm2)
    have hw3 := round_stop G L (some u) (R (T + 2)) fw _ _ ei hw2h hw2s
      (Prod.ext rfl hsw2) (by rw [hw2pos, hw1pos, hposw.1]; exact hei_lt)
    rw [← hsucc (T + 2) (by omega)] at hw3
    refine ⟨?_, ?_⟩
    · rw [hdst (T + 1) (T + 5) (by omega) fp hpd]; simp
    · rw [hst (T + 3) (T + 5) (by omega) fw hw3]; exact hw3
  · -- the prober returns to `y` at `T + 2` and dies at `z` at `T + 3`
    have hp1h := hp1here hxu
    have hrv := G.rev_valid y ⟨ei, heiD⟩ hei_lt
    have hrs := G.rev_spec y ⟨ei, heiD⟩ hei_lt
    rw [hyx] at hrv hrs
    have hsp1 := step_fp1 L { sp with t := sp.t + 1, port := ei } (G.degree ((R (T + 1)).pos fp))
      ((((R (T + 1)).entry fp).map Fin.val).getD 0)
      ((mateIds (R (T + 1)) fp).map (fun m => dec ((R (T + 1)).state m))) (by simp)
      (by simp; omega) (by simpa using hfrp) (by simp; omega) (by simp; omega)
    obtain ⟨hD1, hp2pos, -, hp2s, hp2here, -⟩ := round_go G L u (R (T + 1)) fp _ _ _ hp1h hp1s hsp1
      (by rw [hp1ent, hposp.1, hp1pos]; simpa using hrv)
    rw [← hsucc (T + 1) (by omega)] at hp2pos hp2s hp2here
    have hback : G.nbr ((R (T + 1)).pos fp)
        ⟨(((R (T + 1)).entry fp).map Fin.val).getD 0, hD1⟩ = y := by
      have e1 : (⟨(((R (T + 1)).entry fp).map Fin.val).getD 0, hD1⟩ : Fin D) =
          G.rev y ⟨ei, heiD⟩ := by
        apply Fin.ext
        show (((R (T + 1)).entry fp).map Fin.val).getD 0 = _
        rw [hp1ent, hposp.1]; simp
      rw [e1, hp1pos]; exact hrs
    rw [hback] at hp2pos hp2here
    have hp2h := hp2here hy
    have hw2y : (R (T + 2)).pos fw = y := by rw [hw2pos, hw1pos, hposw.1]
    -- round `T + 2`: the prober goes to `z = u` and dies
    have hdie : ∀ v q (hq : q < D), v = y → q = pw G h L (j + 1) → G.nbr v ⟨q, hq⟩ = u := by
      intro v q hq ev e; subst e; subst ev; exact hyz hq
    have hk2 : (sp.t + 1 + 1 - 1) / 6 + 1 = j + 1 := by omega
    obtain ⟨hD2, hp3pos, -, -, -, hp3dead⟩ := round_go G L u (R (T + 2)) fp _ _ _ hp2h hp2s
      (step_fp2 L _ _ _ _ (by simp) (by simp) (by simpa using hfrp) (by simp; omega)
        (by simp; omega)) (Nat.mod_lt _ (hdeg _))
    rw [← hsucc (T + 2) (by omega)] at hp3dead
    have hpd3 : (R (T + 3)).status fp = .dead := by
      apply hp3dead
      apply hdie _ _ _ hp2pos
      simp only [pw, hp2pos, hk2]
      rfl
    -- the watcher sees its prober at `T + 2`, waits, and stops at `T + 4`
    have hm2 := find_mate (R (T + 2)) (hid (T + 2)) fw fp hmate hfpw
    simp only [hp2h, hp2pos, hw2y, and_self, ite_true] at hm2
    obtain ⟨hw3h, hw3pos, -, hw3s⟩ := round_wait G L u (R (T + 2)) fw _ _ hw2h hw2s
      (step_fw2_some L _ _ _ _ (by simp) (by simp) (by simpa using hfrw) (by simp; omega)
        (by simp; omega) _ (by simpa [hidw] using hm2)) (by rw [hw2y]; exact hy)
    rw [← hsucc (T + 2) (by omega)] at hw3h hw3pos hw3s
    obtain ⟨hw4h, hw4pos, -, hw4s⟩ := round_wait G L u (R (T + 3)) fw _ _ hw3h hw3s
      (step_fw_wait L _ _ _ _ (by simp) (by simpa using hfrw) (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega) ei (by simp)) (by rw [hw3pos, hw2y]; exact hy)
    rw [← hsucc (T + 3) (by omega)] at hw4h hw4pos hw4s
    have hm4 := find_mate (R (T + 4)) (hid (T + 4)) fw fp hmate hfpw
    rw [hdst (T + 3) (T + 4) (by omega) fp hpd3] at hm4
    simp only [reduceCtorEq, false_and, ite_false] at hm4
    have hw5 := round_stop G L (some u) (R (T + 4)) fw _ _ _ hw4h hw4s
      (Prod.ext rfl (step_fw4_none L _ _ _ _ (by simp) (by simp) (by simpa using hfrw)
        (by simp; omega) (by simp; omega) (by simpa [hidw] using hm4))) (Nat.mod_lt _ (hdeg _))
    rw [← hsucc (T + 4) (by omega)] at hw5
    refine ⟨?_, hw5⟩
    rw [hdst (T + 3) (T + 5) (by omega) fp hpd3]; simp

/-- **An intact back pair moves forward when `v_{i+1}` is the black hole** (appeared by `tau i`,
`v_{i-1}` and `v_i` safe): the step is forward, the pair probes `v_i`, relocates there and is the
intact back pair at the start of the step `i + 1`. -/
theorem back_run {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ j : ℕ) (bp bw : Fin 4)
    (hbp : bp.val % 2 = 0) (hbw : bw.val = bp.val + 1)
    (hp : PairOK G h L (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 1))) (j + 1)
      bp bw false)
    (ht : t₀ ≤ tau (j + 1)) (hz : (wk G h L (j + 2)).1 = u) (hy : (wk G h L (j + 1)).1 ≠ u)
    (hx : (wk G h L j).1 ≠ u) :
    PairOK G h L (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 2))) (j + 2)
      bp bw false := by
  set R := erun (k := 4) (net G) u t₀ h (chainProto L D) with hR
  have hT : tau (j + 1) = 6 * j + 1 := by unfold tau; omega
  have hT2 : tau (j + 2) = tau (j + 1) + 6 := by unfold tau; omega
  have hsucc : ∀ t, tau (j + 1) ≤ t →
      R (t + 1) = eround (net G) (some u) (chainProto L D) (R t) := by
    intro t htt
    have : hole u t₀ (t + 1) = some u := by simp [hole]; omega
    rw [hR, erun, brun_succ, this]
  have hid := ids_ok G u t₀ h L
  have hmate : bp.val = mate bw.val := by unfold mate; split_ifs <;> omega
  have hbpw : bp ≠ bw := by intro e; rw [e] at hbw; omega
  have hbw2 : bw.val % 2 = 1 := by omega
  obtain ⟨⟨hph, sp, hsp, hidp, htp, hfrp, hposp⟩, ⟨hwh, sw, hsw, hidw, htw, hfrw, hposw⟩⟩ := hp
  simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at hposp hposw
  rw [hT2]
  set T := tau (j + 1) with hTdef
  set y := (wk G h L (j + 1)).1 with hy_def
  set x := (wk G h L j).1 with hx_def
  set ei := (wk G h L (j + 1)).2 with hei
  have hei_lt : ei < G.degree y := entry_lt G hdeg h L j
  have hpwlt : pw G h L j < G.degree x := pw_lt G hdeg h L j
  have hpw1lt : pw G h L (j + 1) < G.degree y := pw_lt G hdeg h L (j + 1)
  have hxy : ∀ v q (hq : q < D), v = x → q = pw G h L j → G.nbr v ⟨q, hq⟩ = y := by
    intro v q hq ev e; subst ev e; exact nbr_pw G hdeg h L j hq
  have hrev : ∀ v q (hq : q < D), v = x → q = pw G h L j → (G.rev v ⟨q, hq⟩).val = ei := by
    intro v q hq ev e; subst ev e; rw [hei, wk_succ_eq G hdeg h L j hq]
  have hyx : ∀ v q (hq : q < D), v = y → q = ei → G.nbr v ⟨q, hq⟩ = x := by
    intro v q hq ev e; subst ev e; exact nbr_entry' G hdeg h L j hq
  have hfwd : pw G h L (j + 1) ≠ ei := by
    intro e
    have h1 := nbr_pw G hdeg h L (j + 1) (pw_ltD G hdeg h L (j + 1))
    rw [hyx _ _ _ rfl e] at h1
    exact hx (h1.trans hz)
  -- round `T`: the prober crosses to `y`
  obtain ⟨hD0, hp1pos, hp1ent, hp1s, hp1here, -⟩ := round_go G L u (R T) bp _ _ _ hph hsp
    (step_bp0 L _ _ _ _ (by omega) hfrp (by omega) (Or.inl (by omega)))
    (by rw [hposp.1, hposp.2]; exact hpwlt)
  rw [← hsucc T le_rfl] at hp1pos hp1ent hp1s hp1here
  rw [hxy _ _ _ hposp.1 hposp.2] at hp1pos hp1here
  have hp1h := hp1here hy
  have he1 : (((R (T + 1)).entry bp).map Fin.val).getD 0 = ei := by
    rw [hp1ent]; simp only [Option.map_some, Option.getD_some]
    exact hrev _ _ _ hposp.1 hposp.2
  obtain ⟨hw1h, hw1pos, -, hw1s⟩ := round_wait G L u (R T) bw _ _ hwh hsw
    (step_bw_wait L _ _ _ _ (by omega) hfrw (by omega) (by omega) (by omega))
    (by rw [hposw.1]; exact hx)
  rw [← hsucc T le_rfl] at hw1h hw1pos hw1s
  rw [hposw.1] at hw1pos
  -- round `T + 1`: the prober learns `pw (j + 1)` and returns to `x`
  obtain ⟨hD1, hp2pos, hp2ent, hp2s, hp2here, -⟩ := round_go G L u (R (T + 1)) bp _ _ _ hp1h hp1s
    (step_bp1 L _ _ _ _ (by simp) (by simpa using hfrp) (by simpa [hidp] using hbp)
      (by simp; omega))
    (by rw [he1, hp1pos]; exact hei_lt)
  rw [← hsucc (T + 1) (by omega)] at hp2pos hp2ent hp2s hp2here
  rw [hyx _ _ _ hp1pos he1] at hp2pos hp2here
  have hp2h := hp2here hx
  have hk1 : (sp.t + 1 - 1) / 6 + 1 = j + 1 := by omega
  obtain ⟨S2, hS2, hS2id, hS2t, hS2f, hS2port, hS2np, hS2bwd⟩ : ∃ S2 : EmergingSyncChainProto.St,
      (R (T + 2)).state bp = enc S2 ∧ S2.id = bp.val ∧ S2.t = T + 2 ∧ S2.front = false ∧
        S2.port = pw G h L j ∧ S2.nport = pw G h L (j + 1) ∧ S2.bwd = false := by
    refine ⟨_, hp2s, by simp [hidp], by simp [htp], by simp [hfrp], by simp [hposp.2], ?_, ?_⟩
    · simp only [he1, hp1pos, hk1]; rfl
    · simp only [he1, hp1pos, hk1]
      have : (ei + bt L (j + 1)) % G.degree y = pw G h L (j + 1) := rfl
      rw [this]; simp [hfwd]
  obtain ⟨hw2h, hw2pos, -, hw2s⟩ := round_wait G L u (R (T + 1)) bw _ _ hw1h hw1s
    (step_bw_wait L _ _ _ _ (by simp) (by simpa using hfrw) (by simpa [hidw] using hbw2)
      (by simp; omega) (by simp; omega)) (by rw [hw1pos]; exact hx)
  rw [← hsucc (T + 1) (by omega)] at hw2h hw2pos hw2s
  rw [hw1pos] at hw2pos
  -- round `T + 2`: the prober waits at `x`, the watcher sees it
  obtain ⟨hp3h, hp3pos, -, hp3s⟩ := round_wait G L u (R (T + 2)) bp _ _ hp2h hS2
    (step_bp2 L _ _ _ _ (by omega) hS2f (by rw [hS2id]; exact hbp) (by omega))
    (by rw [hp2pos]; exact hx)
  rw [← hsucc (T + 2) (by omega)] at hp3h hp3pos hp3s
  rw [hp2pos] at hp3pos
  have hm2 := find_mate (R (T + 2)) (hid (T + 2)) bw bp hmate hbpw
  simp only [hp2h, hp2pos, hw2pos, and_self, ite_true] at hm2
  obtain ⟨hw3h, hw3pos, -, hw3s⟩ := round_wait G L u (R (T + 2)) bw _ _ hw2h hw2s
    (step_bw2_some L _ _ _ _ (by simp) (by simpa using hfrw) (by simpa [hidw] using hbw2)
      (by simp; omega) _ (by simpa [hidw] using hm2)) (by rw [hw2pos]; exact hx)
  rw [← hsucc (T + 2) (by omega)] at hw3h hw3pos hw3s
  rw [hw2pos] at hw3pos
  -- round `T + 3`: the prober crosses to `y` again
  obtain ⟨hD3, hp4pos, hp4ent, hp4s, hp4here, -⟩ := round_go G L u (R (T + 3)) bp _ _ _ hp3h hp3s
    (step_bp0 L _ _ _ _ (by simp) (by simpa using hS2f) (by simpa [hS2id] using hbp)
      (Or.inr (by simp; omega)))
    (by simp only [hp3pos, hS2port]; exact hpwlt)
  rw [← hsucc (T + 3) (by omega)] at hp4pos hp4ent hp4s hp4here
  rw [hxy _ _ _ hp3pos (by simp [hS2port])] at hp4pos hp4here
  have hp4h := hp4here hy
  have he4 : (((R (T + 4)).entry bp).map Fin.val).getD 0 = ei := by
    rw [hp4ent]; simp only [Option.map_some, Option.getD_some]
    exact hrev _ _ _ hp3pos (by simp [hS2port])
  obtain ⟨hw4h, hw4pos, -, hw4s⟩ := round_wait G L u (R (T + 3)) bw _ _ hw3h hw3s
    (step_bw_wait L _ _ _ _ (by simp) (by simpa using hfrw) (by simpa [hidw] using hbw2)
      (by simp; omega) (by simp; omega)) (by rw [hw3pos]; exact hx)
  rw [← hsucc (T + 3) (by omega)] at hw4h hw4pos hw4s
  rw [hw3pos] at hw4pos
  -- round `T + 4`: the prober returns to `x`
  obtain ⟨hD4, hp5pos, -, hp5s, hp5here, -⟩ := round_go G L u (R (T + 4)) bp _ _ _ hp4h hp4s
    (step_bp4 L _ _ _ _ (by simp) (by simpa using hS2f) (by simpa [hS2id] using hbp)
      (by simp; omega))
    (by rw [he4, hp4pos]; exact hei_lt)
  rw [← hsucc (T + 4) (by omega)] at hp5pos hp5s hp5here
  rw [hyx _ _ _ hp4pos he4] at hp5pos hp5here
  have hp5h := hp5here hx
  obtain ⟨hw5h, hw5pos, -, hw5s⟩ := round_wait G L u (R (T + 4)) bw _ _ hw4h hw4s
    (step_bw_wait L _ _ _ _ (by simp) (by simpa using hfrw) (by simpa [hidw] using hbw2)
      (by simp; omega) (by simp; omega)) (by rw [hw4pos]; exact hx)
  rw [← hsucc (T + 4) (by omega)] at hw5h hw5pos hw5s
  rw [hw4pos] at hw5pos
  -- round `T + 5`: both relocate to `y` with the port `pw (j + 1)`
  have hm5 := find_mate (R (T + 5)) (hid (T + 5)) bw bp hmate hbpw
  simp only [hp5h, hp5pos, hw5pos, and_self, ite_true] at hm5
  have hm5b : (dec ((R (T + 5)).state bp)).bwd = false := by rw [hp5s, dec_enc]; simpa using hS2bwd
  have hm5n : (dec ((R (T + 5)).state bp)).nport = pw G h L (j + 1) := by
    rw [hp5s, dec_enc]; simpa using hS2np
  obtain ⟨hD5, hp6pos, -, hp6s, hp6here, -⟩ := round_go G L u (R (T + 5)) bp _ _ _ hp5h hp5s
    (step_bp5 L _ _ _ _ (by simp) (by simpa using hS2f) (by simpa [hS2id] using hbp)
      (by simp; omega) (by simpa using hS2bwd))
    (by simp only [hp5pos, hS2port]; exact hpwlt)
  rw [← hsucc (T + 5) (by omega)] at hp6pos hp6s hp6here
  rw [hxy _ _ _ hp5pos (by simp [hS2port])] at hp6pos hp6here
  obtain ⟨hD5', hw6pos, -, hw6s, hw6here, -⟩ := round_go G L u (R (T + 5)) bw _ _ _ hw5h hw5s
    (step_bw5_some L _ _ _ _ (by simp) (by simpa using hfrw) (by simpa [hidw] using hbw2)
      (by simp; omega) (dec ((R (T + 5)).state bp)) hm5b (by simpa [hidw] using hm5))
    (by simp only [hw5pos, hposw.2]; exact hpwlt)
  rw [← hsucc (T + 5) (by omega)] at hw6pos hw6s hw6here
  rw [hxy _ _ _ hw5pos (by simp [hposw.2])] at hw6pos hw6here
  have hj : j + 2 - 1 = j + 1 := by omega
  refine ⟨⟨hp6here hy, _, hp6s, by simp [hS2id], by simp [hS2t, hT2], by simpa using hS2f, ?_⟩,
    ⟨hw6here hy, _, hw6s, by simp [hidw], by simp [htw, hT2], by simpa using hfrw, ?_⟩⟩
  · simp only [Bool.false_eq_true, ite_false, hj]
    exact ⟨hp6pos, by simp [hS2np]⟩
  · simp only [Bool.false_eq_true, ite_false, hj]
    exact ⟨hw6pos, by simp [hm5n]⟩

/-- A back watcher whose prober is missing stops in the round `2` of a step. -/
theorem step_bw_stop (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ) (ht : s.t ≠ 0)
    (hf : s.front = false) (hid : s.id % 2 = 1) (h2 : (s.t - 1) % 6 = 2) :
    (EmergingSyncChainProto.step L s deg e []).2 = .stop s.port := by
  have hid' : s.id % 2 ≠ 0 := by omega
  simp [EmergingSyncChainProto.step, ht, hf, hid', h2]

/-- A back watcher off the black hole waits through a round `0`, `1`, `3` or `4` (every round
of a step but `2` and `5`). -/
theorem round_bw_wait {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ)
    (u : V) (c : SConfig V ℕ ℕ D 4) (j : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status j = .here) (hs : c.state j = enc s) (ht : s.t ≠ 0) (hf : s.front = false)
    (hid : s.id % 2 = 1) (h2 : (s.t - 1) % 6 ≠ 2) (h5 : (s.t - 1) % 6 ≠ 5) (hp : c.pos j ≠ u) :
    (eround (net G) (some u) (chainProto L D) c).status j = .here ∧
      (eround (net G) (some u) (chainProto L D) c).pos j = c.pos j ∧
      (eround (net G) (some u) (chainProto L D) c).state j =
        enc { s with t := s.t + 1, port := s.port } := by
  obtain ⟨h1, h2', -, h3⟩ :=
    round_wait G L u c j s _ hh hs (step_bw_wait L s _ _ _ ht hf hid h2 h5) hp
  exact ⟨h1, h2', h3⟩

/-- A back watcher alone among the active agents stops in a round `2`. -/
theorem round_bw_stop {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ)
    (B : Option V) (c : SConfig V ℕ ℕ D 4) (j : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status j = .here) (hs : c.state j = enc s) (ht : s.t ≠ 0) (hf : s.front = false)
    (hid : s.id % 2 = 1) (h2 : (s.t - 1) % 6 = 2) (hport : s.port < G.degree (c.pos j))
    (hoth : ∀ m, m ≠ j → c.status m ≠ .here) :
    (eround (net G) B (chainProto L D) c).status j ≠ .here := by
  have hm : mateIds c j = [] := by
    simp only [mateIds, List.filter_eq_nil_iff, decide_eq_true_eq, not_and]
    intro m _ hmj hmh
    exact absurd hmh (hoth m hmj)
  refine round_stop G L B c j s _ s.port hh hs (Prod.ext rfl ?_) hport
  rw [hm, List.map_nil]
  exact step_bw_stop L s _ _ ht hf hid h2

/-- A back prober whose port leads to the black hole dies in a round `0`. -/
theorem round_bp_die {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ)
    (u : V) (c : SConfig V ℕ ℕ D 4) (j : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status j = .here) (hs : c.state j = enc s) (ht : s.t ≠ 0) (hf : s.front = false)
    (hid : s.id % 2 = 0) (h0 : (s.t - 1) % 6 = 0) (hport : s.port < G.degree (c.pos j))
    (hu : ∀ hD : s.port < D, G.nbr (c.pos j) ⟨s.port, hD⟩ = u) :
    (eround (net G) (some u) (chainProto L D) c).status j = .dead := by
  obtain ⟨hD, -, -, -, -, hdead⟩ :=
    round_go G L u c j s _ s.port hh hs (step_bp0 L s _ _ _ ht hf hid (Or.inl h0)) hport
  exact hdead (hu hD)

/-- The agents of a gone pair do not act. -/
theorem gone_not_here {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (u : V)
    (c : SConfig V ℕ ℕ D 4) (a b : Fin 4) (hg : Gone G u c a b) :
    c.status a ≠ .here ∧ c.status b ≠ .here := by
  obtain ⟨ha, hb⟩ := hg
  refine ⟨by rw [ha]; simp, ?_⟩
  rcases hb with hb | ⟨out, hb, -⟩ <;> rw [hb] <;> simp

/-- An intact front pair is not on the black hole once it has appeared. -/
theorem not_front {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (h u : V)
    (L : List ℕ) (t₀ i : ℕ) (c : SConfig V ℕ ℕ D 4) (a b : Fin 4)
    (h3 : ∀ j, c.status j = .here → t₀ ≤ tau i → c.pos j ≠ u) (ht : t₀ ≤ tau i)
    (hu : (wk G h L i).1 = u) (hp : PairOK G h L c i a b true) : False := by
  obtain ⟨⟨hah, s, -, -, -, -, hpos⟩, -⟩ := hp
  simp only [ite_true] at hpos
  exact h3 a hah ht (hpos.1.trans hu)

/-- **The back pair finds the black hole on the front node**: if the black hole (appeared by
`tau i`) is the front node `v_i`, the other pair does not act and the pair `(a, b)` is the intact
back pair, then no agent acts at `tau i + 3` (the prober dies at `tau i + 1`, the watcher stops in
the round from `tau i + 2`). -/
theorem back_elim {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ i : ℕ) (hi : 1 ≤ i)
    (a b : Fin 4) (ha : a.val % 2 = 0) (hb : b.val % 2 = 1) (hab : a ≠ b)
    (hrest : ∀ m, m ≠ a → m ≠ b →
      (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i)).status m ≠ .here)
    (hp : PairOK G h L (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i)) i a b false)
    (hu : (wk G h L i).1 = u) (ht : t₀ ≤ tau i)
    (hbu : (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i)).pos b ≠ u) :
    ∀ m, (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i + 3)).status m ≠ .here := by
  set R := erun (k := 4) (net G) u t₀ h (chainProto L D) with hR
  set T := tau i with hT
  have hT1 : 1 ≤ T := by rw [hT]; unfold tau; omega
  have hTr : (T - 1) % 6 = 0 := by rw [hT]; unfold tau; omega
  have hsucc : ∀ t, T ≤ t → R (t + 1) = eround (net G) (some u) (chainProto L D) (R t) := by
    intro t htt
    have : hole u t₀ (t + 1) = some u := by simp [hole]; omega
    rw [hR, erun, brun_succ, this]
  have hst : ∀ t t', t ≤ t' → ∀ m, (R t).status m ≠ .here → (R t').status m = (R t).status m :=
    fun t t' htt m hm => (brun_not_here_stable _ _ _ _ htt m hm).1
  have hdst : ∀ t t', t ≤ t' → ∀ m, (R t).status m = .dead → (R t').status m = .dead :=
    fun t t' htt m hm => brun_dead_stable _ _ _ _ htt m hm
  obtain ⟨⟨hah, sa, hsa, hida, hta, hfa, hposa⟩, ⟨hbh, sb, hsb, hidb, htb, hfb, hposb⟩⟩ := hp
  simp only [Bool.false_eq_true, ite_false] at hposa hposb
  -- the prober dies at `T + 1`
  have hport : sa.port < G.degree ((R T).pos a) := by
    rw [hposa.1, hposa.2]; exact Nat.mod_lt _ (hdeg _)
  have hda : (R (T + 1)).status a = .dead := by
    rw [hsucc T le_rfl]
    refine round_bp_die G L u (R T) a sa hah hsa (by omega) hfa (by omega) (by omega) hport ?_
    intro hD
    have := nbr_pw G hdeg h L (i - 1) (by rw [← hposa.2]; exact hD)
    rw [Nat.sub_add_cancel hi, hu] at this
    simp only [hposa.1, hposa.2]
    exact this
  -- the watcher waits two rounds
  have hb1 := round_bw_wait G L u (R T) b sb hbh hsb (by omega) hfb (by omega) (by omega)
    (by omega) hbu
  rw [← hsucc T le_rfl] at hb1
  obtain ⟨hbh1, hbp1, hbs1⟩ := hb1
  have hb2 := round_bw_wait G L u (R (T + 1)) b _ hbh1 hbs1 (by simp) hfb (by simpa using hidb ▸ hb)
    (by simp; omega) (by simp; omega) (by rw [hbp1]; exact hbu)
  rw [← hsucc (T + 1) (by omega)] at hb2
  obtain ⟨hbh2, hbp2, hbs2⟩ := hb2
  -- every other agent is inactive at `T + 2`
  have hoth : ∀ m, m ≠ b → (R (T + 2)).status m ≠ .here := by
    intro m hmb
    by_cases hma : m = a
    · subst hma
      rw [hdst (T + 1) (T + 2) (by omega) m hda]; simp
    · rw [hst T (T + 2) (by omega) m (hrest m hma hmb)]
      exact hrest m hma hmb
  -- the watcher stops in the round from `T + 2`
  have hbs : (R (T + 3)).status b ≠ .here := by
    rw [hsucc (T + 2) (by omega)]
    refine round_bw_stop G L _ (R (T + 2)) b _ hbh2 hbs2 (by simp) hfb
      (by simpa using hidb ▸ hb) (by simp; omega) ?_ hoth
    simp only
    rw [hbp2, hbp1, hposb.1, hposb.2]; exact Nat.mod_lt _ (hdeg _)
  intro m
  by_cases hmb : m = b
  · subst hmb; exact hbs
  · rw [hst (T + 2) (T + 3) (by omega) m (hoth m hmb)]
    exact hoth m hmb

/-- **The black hole on the front node** `v_i` (appeared by `tau i`): no agent acts at
`tau i + 3`. -/
theorem front_elim {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ i : ℕ) (hi : 1 ≤ i)
    (hc : Inv G h L u t₀ i (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i)))
    (ht : t₀ ≤ tau i) (hu : (wk G h L i).1 = u) :
    ∀ m, (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i + 3)).status m ≠ .here := by
  set R := erun (k := 4) (net G) u t₀ h (chainProto L D) with hR
  have hst : ∀ t t', t ≤ t' → ∀ m, (R t).status m ≠ .here → (R t').status m = (R t).status m :=
    fun t t' htt m hm => (brun_not_here_stable _ _ _ _ htt m hm).1
  obtain ⟨-, -, h3, F, h01, h23⟩ := hc
  -- all four inactive at `tau i`
  have hall : (∀ m, (R (tau i)).status m ≠ .here) →
      ∀ m, (R (tau i + 3)).status m ≠ .here := by
    intro hm m
    rw [hst _ _ (by omega) m (hm m)]; exact hm m
  cases F with
  | false =>
    have g01 : Gone G u (R (tau i)) 0 1 :=
      h01.resolve_left fun hp => not_front G h u L t₀ i _ 0 1 h3 ht hu hp
    obtain ⟨n0, n1⟩ := gone_not_here G u _ 0 1 g01
    rcases h23 with hp | g23
    · refine back_elim G hdeg h u L t₀ i hi 2 3 (by decide) (by decide) (by decide) ?_ hp hu ht
        (h3 3 hp.2.1 ht)
      intro m hm2 hm3
      fin_cases m
      · exact n0
      · exact n1
      · exact absurd rfl hm2
      · exact absurd rfl hm3
    · obtain ⟨n2, n3⟩ := gone_not_here G u _ 2 3 g23
      apply hall
      intro m; fin_cases m
      · exact n0
      · exact n1
      · exact n2
      · exact n3
  | true =>
    have g23 : Gone G u (R (tau i)) 2 3 :=
      h23.resolve_left fun hp => not_front G h u L t₀ i _ 2 3 h3 ht hu hp
    obtain ⟨n2, n3⟩ := gone_not_here G u _ 2 3 g23
    rcases h01 with hp | g01
    · refine back_elim G hdeg h u L t₀ i hi 0 1 (by decide) (by decide) (by decide) ?_ hp hu ht
        (h3 1 hp.2.1 ht)
      intro m hm0 hm1
      fin_cases m
      · exact absurd rfl hm0
      · exact absurd rfl hm1
      · exact n2
      · exact n3
    · obtain ⟨n0, n1⟩ := gone_not_here G u _ 0 1 g01
      apply hall
      intro m; fin_cases m
      · exact n0
      · exact n1
      · exact n2
      · exact n3

/-- **The black hole on the next node** `v_{i+1}` (appeared by `tau i`, `v_i` safe): an intact
front pair is gone by `tau i + 5` (`front_run`); an intact back pair moves forward and is the
intact back pair of the step `i + 1` (`back_run`), whose prober enters `v_{i+1}` (`back_elim`); so
no agent acts at `tau (i + 2)`. -/
theorem next_core {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ j : ℕ) (fp fw bp bw : Fin 4)
    (hfp : fp.val % 2 = 0) (hfw : fw.val = fp.val + 1) (hbp : bp.val % 2 = 0)
    (hbw : bw.val = bp.val + 1) (hall : ∀ m, m = fp ∨ m = fw ∨ m = bp ∨ m = bw)
    (h3 : ∀ m, (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 1))).status m = .here →
      t₀ ≤ tau (j + 1) → (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 1))).pos m ≠ u)
    (hF : PairOK G h L (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 1))) (j + 1)
      fp fw true ∨ Gone G u (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 1))) fp fw)
    (hB : PairOK G h L (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 1))) (j + 1)
      bp bw false ∨ Gone G u (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 1))) bp bw)
    (ht : t₀ ≤ tau (j + 1)) (hz : (wk G h L (j + 2)).1 = u) (hy : (wk G h L (j + 1)).1 ≠ u) :
    ∀ m, (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (j + 3))).status m ≠ .here := by
  set R := erun (k := 4) (net G) u t₀ h (chainProto L D) with hR
  have hst : ∀ t t', t ≤ t' → ∀ m, (R t).status m ≠ .here → (R t').status m = (R t).status m :=
    fun t t' htt m hm => (brun_not_here_stable _ _ _ _ htt m hm).1
  have hT2 : tau (j + 2) = tau (j + 1) + 6 := by unfold tau; omega
  have hT3 : tau (j + 3) = tau (j + 2) + 6 := by unfold tau; omega
  -- the front pair does not act from `tau i + 5` on
  have hfront : (R (tau (j + 1) + 5)).status fp ≠ .here ∧
      (R (tau (j + 1) + 5)).status fw ≠ .here := by
    rcases hF with hp | g
    · exact front_run G hdeg h u L t₀ j fp fw hfp hfw hp ht hz hy
    · obtain ⟨n1, n2⟩ := gone_not_here G u _ fp fw g
      exact ⟨by rw [hst _ _ (by omega) fp n1]; exact n1, by rw [hst _ _ (by omega) fw n2]; exact n2⟩
  have hlate : ∀ t, tau (j + 1) + 5 ≤ t → (R t).status fp ≠ .here ∧ (R t).status fw ≠ .here := by
    intro t htt
    exact ⟨by rw [hst _ _ htt fp hfront.1]; exact hfront.1,
      by rw [hst _ _ htt fw hfront.2]; exact hfront.2⟩
  rcases hB with hp | g
  · have hx : (wk G h L j).1 ≠ u := by
      have := h3 bw hp.2.1 ht
      obtain ⟨-, s, -, -, -, -, hpos⟩ := hp.2
      simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at hpos
      rwa [hpos.1] at this
    have hp2 := back_run G hdeg h u L t₀ j bp bw hbp hbw hp ht hz hy hx
    have hbu : (R (tau (j + 2))).pos bw ≠ u := by
      obtain ⟨-, s, -, -, -, -, hpos⟩ := hp2.2
      simp only [Bool.false_eq_true, ite_false, show j + 2 - 1 = j + 1 by omega] at hpos
      rw [hpos.1]; exact hy
    have hrest : ∀ m, m ≠ bp → m ≠ bw → (R (tau (j + 2))).status m ≠ .here := by
      intro m h1 h2
      rcases hall m with rfl | rfl | rfl | rfl
      · exact (hlate _ (by omega)).1
      · exact (hlate _ (by omega)).2
      · exact absurd rfl h1
      · exact absurd rfl h2
    have hne : ∀ m, (R (tau (j + 2) + 3)).status m ≠ .here :=
      back_elim G hdeg h u L t₀ (j + 2) (by omega) bp bw hbp (by omega)
        (by intro e; rw [e] at hbw; omega) hrest hp2 hz (by omega) hbu
    intro m
    rw [hst _ _ (by omega) m (hne m)]; exact hne m
  · obtain ⟨n1, n2⟩ := gone_not_here G u _ bp bw g
    intro m
    have hm : (R (tau (j + 1) + 5)).status m ≠ .here := by
      rcases hall m with rfl | rfl | rfl | rfl
      · exact hfront.1
      · exact hfront.2
      · rw [hst _ _ (by omega) _ n1]; exact n1
      · rw [hst _ _ (by omega) _ n2]; exact n2
    rw [hst _ _ (by omega) m hm]; exact hm

/-- **The black hole is found within two steps once the walk reaches it** ([Kaur2026Black]
Theorem 3.1, case (i), p. 23): if the invariant holds at the start of the step `i`, the black
hole has appeared by then, and it is `v_i` or `v_{i+1}`, then at the start of the step `i + 2`
no agent is active (each pair has lost its prober and its watcher is dead or terminated). -/
theorem inv_elim {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ i : ℕ) (hi : 1 ≤ i)
    (hc : Inv G h L u t₀ i (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i)))
    (ht : t₀ ≤ tau i) (hu : (wk G h L i).1 = u ∨ (wk G h L (i + 1)).1 = u) :
    ∀ j, (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (i + 2))).status j ≠ .here := by
  have _ : NoLoops G := hG
  by_cases hyu : (wk G h L i).1 = u
  · intro j
    have hn := front_elim G hdeg h u L t₀ i hi hc ht hyu j
    have hs := (brun_not_here_stable _ _ _ _
      (show tau i + 3 ≤ tau (i + 2) by unfold tau; omega) j hn).1
    exact fun hj => hn (hs.symm.trans hj)
  · have hz := hu.resolve_left hyu
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    obtain ⟨-, -, h3, F, h01, h23⟩ := hc
    cases F with
    | false =>
      exact next_core G hdeg h u L t₀ k 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        (by intro m; fin_cases m <;> simp) h3 (by simpa using h01) h23 ht hz hyu
    | true =>
      exact next_core G hdeg h u L t₀ k 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
        (by intro m; fin_cases m <;> simp) h3 h23 (by simpa using h01) ht hz hyu

end MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainElim
