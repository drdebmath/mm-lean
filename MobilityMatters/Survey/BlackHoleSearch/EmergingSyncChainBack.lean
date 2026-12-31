module

public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainLemmas

@[expose] public section

/-!
# Four agents and the cautious chain movement: the back pair in one step (hub task 459, part B2b)

[Kaur2026Black] §3.2, Theorem 3.1 (pp. 23-26), for the protocol `EmergingSyncChainProto.chainProto`:
a pair (prober `a`, watcher `b = a + 1`) that is intact in the back at the start `tau i` of the step
`i` (at `x = v_{i-1}`) is, at `tau (i + 1)`, intact again (in the back after a forward step,
`p_i ≠ e_i`, at `y = v_i`; in front after a backward step, at `x = v_{i+1}`) or gone (prober dead,
watcher dead or terminated with a port leading to the black hole); and it is wiped out (both dead)
only if the black hole appears after `tau i`, at `x` (by `tau i + 5` on a forward step) or at `y`
(forward step, from `tau i + 5`).

| source | Lean name | status |
|---|---|---|
| [Kaur2026Black] Theorem 3.1 (the back pair's cases, for this protocol) | `back_pair` | PROVED |
| the rule `step` for a back agent, one round each (prober `r0`-`r5`, watcher wait/check/copy/stop) | `bw_wait_rd`, `bw2_some_rd`, `bw_none_rd`, `bw5f_rd`, `bw5b_rd`, `bp_go_rd`, `bp1_rd`, `bp2_rd`, `bp4_rd`, `bp5f_rd`, `bp5b_rd` | PROVED |
| one round with the black hole appearing at `t₀` (`hole`): wait, move, stop | `rd_wait`, `rd_go`, `rd_stop` | PROVED |
| a backward step returns the walk to `v_{i-1}` with entry port `p_{i-1}` | `bwd_walk` | PROVED |

The proof follows the one pair round by round from `tau i` (a single trace, with a case split on
a death at each arrival); the round machinery (`ids_ok`, `find_mate`, the walk lemmas, `rev_rev`)
is the shared helper file `EmergingSyncChainLemmas` (hub task 489), re-exported here under the
old names. The rounds hold for every time of appearance `t₀`, so the black hole may appear inside
the step.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainBack

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
open MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto

/- The generic helpers (`step_id`, `res_chain`, `res_dec`, `ids_ok`, `find_unique`, `find_mate`
and the walk lemmas below): the one copy is `EmergingSyncChainLemmas` (hub task 489), re-exported
here under the old names (`EmergingSyncChainFront` opens this namespace). -/
export MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainLemmas (step_id res_chain res_dec
  ids_ok find_unique find_mate wk_succ_eq pw_lt pw_ltD entry_lt nbr_entry' nbr_pw rev_rev)

/-- One round of the run with the black hole at `u` from `t₀` (the round ending at `t`). -/
abbrev rnd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) : SConfig V ℕ ℕ D 4 :=
  eround (net G) (hole u t₀ t) (chainProto L D) c

/-- One round of an agent that waits: it dies iff its node is the black hole. -/
theorem rd_wait {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s s1 : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s)
    (hstep : EmergingSyncChainProto.step L s (G.degree (c.pos k)) (((c.entry k).map Fin.val).getD 0)
          ((mateIds c k).map (fun m => dec (c.state m))) = (s1, Mv.wait)) :
    (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hr := res_chain G L c k s hs
  rw [hstep] at hr
  have hpm : pmove (net G) (chainProto L D) c k = (c.pos k, c.entry k, .here) := by
    simp only [pmove, hh, hr, ite_true]; simp [toAct, afterN]
  refine ⟨?_, ?_, ?_⟩
  · show (eround _ _ _ _).status k = _
    rw [eround_here _ _ _ c k hh, hpm]
    unfold hole
    by_cases h1 : t₀ ≤ t
    · by_cases h2 : c.pos k = u
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
    · simp [h1]
  · show (eround _ _ _ _).pos k = _; simp [eround, hpm]
  · show (eround _ _ _ _).state k = _; simp [eround, hh, hr]

/-- One round of an agent that moves through a valid port: it dies iff it arrives on the black
hole. -/
theorem rd_go {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s s1 : EmergingSyncChainProto.St) (p : ℕ)
    (hh : c.status k = .here) (hs : c.state k = enc s)
    (hstep : EmergingSyncChainProto.step L s (G.degree (c.pos k)) (((c.entry k).map Fin.val).getD 0)
          ((mateIds c k).map (fun m => dec (c.state m))) = (s1, Mv.go p))
    (hpd : p < G.degree (c.pos k)) :
    ∃ hD : p < D, (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨p, hD⟩ ∧
      (rnd G L u t₀ t c).entry k = some (G.rev (c.pos k) ⟨p, hD⟩) ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨p, hD⟩ = u then .dead else .here) := by
  have hD : p < D := lt_of_lt_of_le hpd (G.degree_le _)
  have hr := res_chain G L c k s hs
  rw [hstep] at hr
  have hpm : pmove (net G) (chainProto L D) c k =
      (G.nbr (c.pos k) ⟨p, hD⟩, some (G.rev (c.pos k) ⟨p, hD⟩), .here) := by
    simp only [pmove, hh, hr, ite_true]; simp [toAct, afterN, hD, net, hpd]
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · show (eround _ _ _ _).pos k = _; simp [eround, hpm]
  · show (eround _ _ _ _).entry k = _; simp [eround, hpm]
  · show (eround _ _ _ _).state k = _; simp [eround, hh, hr]
  · show (eround _ _ _ _).status k = _
    rw [eround_here _ _ _ c k hh, hpm]
    unfold hole
    by_cases h1 : t₀ ≤ t
    · by_cases h2 : G.nbr (c.pos k) ⟨p, hD⟩ = u
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
    · simp [h1]

/-- One round of an agent that stops with a valid port. -/
theorem rd_stop {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St) (p : ℕ)
    (hh : c.status k = .here) (hs : c.state k = enc s)
    (hstep : (EmergingSyncChainProto.step L s (G.degree (c.pos k))
          (((c.entry k).map Fin.val).getD 0)
          ((mateIds c k).map (fun m => dec (c.state m)))).2 = Mv.stop p)
    (hpd : p < G.degree (c.pos k)) :
    ∃ hD : p < D, (rnd G L u t₀ t c).pos k = c.pos k ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ c.pos k = u then .dead else .done [⟨p, hD⟩]) := by
  have hD : p < D := lt_of_lt_of_le hpd (G.degree_le _)
  have hr := res_chain G L c k s hs
  rw [hstep] at hr
  have hpm : pmove (net G) (chainProto L D) c k = (c.pos k, c.entry k, .done [⟨p, hD⟩]) := by
    simp only [pmove, hh, hr, ite_true]; simp [toAct, afterN, hD]
  refine ⟨hD, ?_, ?_⟩
  · show (eround _ _ _ _).pos k = _; simp [eround, hpm]
  · show (eround _ _ _ _).status k = _
    rw [eround_here _ _ _ c k hh, hpm]
    unfold hole
    by_cases h1 : t₀ ≤ t
    · by_cases h2 : c.pos k = u
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
    · simp [h1]

/-- The fields kept by a round of a back agent. -/
def Keep (s1 s : EmergingSyncChainProto.St) : Prop :=
  s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = s.front ∧ s1.port = s.port ∧ s1.nport = s.nport ∧
    s1.bwd = s.bwd

/-- The view arguments of the rule for the agent `k` in `c`. -/
abbrev vstep {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (c : SConfig V ℕ ℕ D 4)
    (k : Fin 4) (s : EmergingSyncChainProto.St) : EmergingSyncChainProto.St × Mv :=
  EmergingSyncChainProto.step L s (G.degree (c.pos k)) (((c.entry k).map Fin.val).getD 0)
    ((mateIds c k).map (fun m => dec (c.state m)))

/-- The mates found by the watcher `k`. -/
abbrev mfind {V : Type*} [DecidableEq V] {D : ℕ} (c : SConfig V ℕ ℕ D 4) (k : Fin 4) :
    Option EmergingSyncChainProto.St :=
  ((mateIds c k).map (fun m => dec (c.state m))).find? (fun m => decide (m.id = mate k.val))

/-! ### The rounds of a back agent -/

/-- Back watcher, rounds `0, 1, 3, 4`: wait. -/
theorem bw_wait_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (hf : s.front = false)
    (hid : s.id % 2 = 1) (h2 : (s.t - 1) % 6 ≠ 2) (h5 : (s.t - 1) % 6 ≠ 5) :
    ∃ s1, Keep s1 s ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hid' : s.id % 2 ≠ 0 := by omega
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port }, Mv.wait) := by
    simp [vstep, EmergingSyncChainProto.step, ht, hf, hid', h2, h5]
  refine ⟨_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Back watcher, round `2`, prober present: wait. -/
theorem bw2_some_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (hsid : s.id = k.val) (ht : s.t ≠ 0)
    (hf : s.front = false) (hid : s.id % 2 = 1) (h2 : (s.t - 1) % 6 = 2)
    (m : EmergingSyncChainProto.St) (hm : mfind c k = some m) :
    ∃ s1, Keep s1 s ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hid' : s.id % 2 ≠ 0 := by omega
  rw [mfind, ← hsid] at hm
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port }, Mv.wait) := by
    simp [vstep, EmergingSyncChainProto.step, ht, hf, hid', h2, hm]
  refine ⟨_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Back watcher, round `2` or `5`, prober missing: stop with the port towards the front node. -/
theorem bw_none_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (hsid : s.id = k.val) (ht : s.t ≠ 0)
    (hf : s.front = false) (hid : s.id % 2 = 1) (h2 : (s.t - 1) % 6 = 2 ∨ (s.t - 1) % 6 = 5)
    (hm : mfind c k = none) (hpd : s.port < G.degree (c.pos k)) :
    ∃ hD : s.port < D, (rnd G L u t₀ t c).pos k = c.pos k ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ c.pos k = u then .dead else .done [⟨s.port, hD⟩]) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  rw [mfind, ← hsid] at hm
  have hstep : (vstep G L c k s).2 = Mv.stop s.port := by
    rcases h2 with h2 | h2
    · simp [vstep, EmergingSyncChainProto.step, ht, hf, hid', h2, hm]
    · simp [vstep, EmergingSyncChainProto.step, ht, hf, hid', h2, hm]
  exact rd_stop G L u t₀ t c k s _ hh hs hstep hpd

/-- Back watcher, round `5`, prober present on a forward step: relocate with it. -/
theorem bw5f_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (hsid : s.id = k.val) (ht : s.t ≠ 0)
    (hf : s.front = false) (hid : s.id % 2 = 1) (h5 : (s.t - 1) % 6 = 5)
    (m : EmergingSyncChainProto.St) (hm : mfind c k = some m) (hmb : m.bwd = false)
    (hpd : s.port < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : s.port < D, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = false ∧
      s1.port = m.nport ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨s.port, hD⟩ ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨s.port, hD⟩ = u then .dead else .here) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  rw [mfind, ← hsid] at hm
  have hstep : vstep G L c k s =
      ({ s with t := s.t + 1, port := m.nport, nport := m.nport, bwd := false }, Mv.go s.port) := by
    simp [vstep, EmergingSyncChainProto.step, ht, hf, hid', h5, hm, hmb]
  obtain ⟨hD, h1, -, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, ?_, ?_, ?_, h1, h3, h4⟩ <;> first | rfl | exact hf

/-- Back watcher, round `5`, prober present on a backward step: stay, now in front. -/
theorem bw5b_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (hsid : s.id = k.val) (ht : s.t ≠ 0)
    (hf : s.front = false) (hid : s.id % 2 = 1) (h5 : (s.t - 1) % 6 = 5)
    (m : EmergingSyncChainProto.St) (hm : mfind c k = some m) (hmb : m.bwd = true) :
    ∃ s1, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = true ∧ s1.port = s.port ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hid' : s.id % 2 ≠ 0 := by omega
  rw [mfind, ← hsid] at hm
  have hstep : vstep G L c k s =
      ({ s with t := s.t + 1, port := s.port, front := true, bwd := true }, Mv.wait) := by
    simp [vstep, EmergingSyncChainProto.step, ht, hf, hid', h5, hm, hmb]
  refine ⟨_, ?_, ?_, ?_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩ <;> rfl

/-- Back prober, rounds `0` and `3`: towards the front node. -/
theorem bp_go_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (hf : s.front = false)
    (hid : s.id % 2 = 0) (h0 : (s.t - 1) % 6 = 0 ∨ (s.t - 1) % 6 = 3)
    (hpd : s.port < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : s.port < D, Keep s1 s ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨s.port, hD⟩ ∧
      (rnd G L u t₀ t c).entry k = some (G.rev (c.pos k) ⟨s.port, hD⟩) ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨s.port, hD⟩ = u then .dead else .here) := by
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port }, Mv.go s.port) := by
    rcases h0 with h0 | h0 <;> simp [vstep, EmergingSyncChainProto.step, ht, hf, hid, h0]
  obtain ⟨hD, h1, h2, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, h1, h2, h3, h4⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Back prober, round `1`: learn the next port and return through the entry port. -/
theorem bp1_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (hf : s.front = false)
    (hid : s.id % 2 = 0) (h1 : (s.t - 1) % 6 = 1) (e : ℕ)
    (he : ((c.entry k).map Fin.val).getD 0 = e) (hpd : e < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : e < D, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = s.front ∧ s1.port = s.port ∧
      s1.nport = (e + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k) ∧
      s1.bwd = decide ((e + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k) = e) ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨e, hD⟩ ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨e, hD⟩ = u then .dead else .here) := by
  subst he
  have hstep : vstep G L c k s = ({ s with
          t := s.t + 1
          port := s.port
          nport := ((((c.entry k).map Fin.val).getD 0) + bt L ((s.t - 1) / 6 + 1)) %
            G.degree (c.pos k)
          bwd := decide (((((c.entry k).map Fin.val).getD 0) + bt L ((s.t - 1) / 6 + 1)) %
            G.degree (c.pos k) = ((c.entry k).map Fin.val).getD 0) },
        Mv.go (((c.entry k).map Fin.val).getD 0)) := by
    simp [vstep, EmergingSyncChainProto.step, ht, hf, hid, h1]
  obtain ⟨hD, h1, -, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, ?_, ?_, ?_, ?_, ?_, h1, h3, h4⟩ <;> rfl

/-- Back prober, round `2`: wait. -/
theorem bp2_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (hf : s.front = false)
    (hid : s.id % 2 = 0) (h2 : (s.t - 1) % 6 = 2) :
    ∃ s1, Keep s1 s ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port }, Mv.wait) := by
    simp [vstep, EmergingSyncChainProto.step, ht, hf, hid, h2]
  refine ⟨_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Back prober, round `4`: return through the entry port. -/
theorem bp4_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (hf : s.front = false)
    (hid : s.id % 2 = 0) (h4 : (s.t - 1) % 6 = 4) (e : ℕ)
    (he : ((c.entry k).map Fin.val).getD 0 = e) (hpd : e < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : e < D, Keep s1 s ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨e, hD⟩ ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨e, hD⟩ = u then .dead else .here) := by
  subst he
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port },
      Mv.go (((c.entry k).map Fin.val).getD 0)) := by
    simp [vstep, EmergingSyncChainProto.step, ht, hf, hid, h4]
  obtain ⟨hD, h1, -, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, h1, h3, h4⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Back prober, round `5` of a forward step: relocate to the front node. -/
theorem bp5f_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (hf : s.front = false)
    (hid : s.id % 2 = 0) (h5 : (s.t - 1) % 6 = 5) (hb : s.bwd = false)
    (hpd : s.port < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : s.port < D, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = false ∧
      s1.port = s.nport ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨s.port, hD⟩ ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨s.port, hD⟩ = u then .dead else .here) := by
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.nport }, Mv.go s.port) := by
    simp [vstep, EmergingSyncChainProto.step, ht, hf, hid, h5, hb]
  obtain ⟨hD, h1, -, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, ?_, ?_, ?_, h1, h3, h4⟩ <;> first | rfl | exact hf

/-- Back prober, round `5` of a backward step: stay, now in front. -/
theorem bp5b_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (hf : s.front = false)
    (hid : s.id % 2 = 0) (h5 : (s.t - 1) % 6 = 5) (hb : s.bwd = true) :
    ∃ s1, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = true ∧ s1.port = s.port ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hstep : vstep G L c k s =
      ({ s with t := s.t + 1, port := s.port, front := true }, Mv.wait) := by
    simp [vstep, EmergingSyncChainProto.step, ht, hf, hid, h5, hb]
  refine ⟨_, ?_, ?_, ?_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩ <;> rfl

/-! ### The walk -/

/-- On a backward step (`p_{j+1} = e_{j+1}`) the walk returns: `v_{j+2} = v_j` and
`e_{j+2} = p_j`. -/
theorem bwd_walk {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) (hb : pw G h L (j + 1) = (wk G h L (j + 1)).2) :
    (wk G h L (j + 1 + 1)).1 = (wk G h L j).1 ∧ (wk G h L (j + 1 + 1)).2 = pw G h L j := by
  have hpj := pw_lt G hdeg h L j
  have hDj := pw_ltD G hdeg h L j
  have hD1 := pw_ltD G hdeg h L (j + 1)
  have e1 := wk_succ_eq G hdeg h L j hDj
  have e2 := wk_succ_eq G hdeg h L (j + 1) hD1
  have hq : (⟨pw G h L (j + 1), hD1⟩ : Fin D) = G.rev (wk G h L j).1 ⟨pw G h L j, hDj⟩ := by
    apply Fin.ext; show pw G h L (j + 1) = _; rw [hb, e1]
  have hy : (wk G h L (j + 1)).1 = G.nbr (wk G h L j).1 ⟨pw G h L j, hDj⟩ := by rw [e1]
  rw [e2, hq, hy]
  exact ⟨G.rev_spec _ _ hpj, by simp only; rw [rev_rev G _ _ hpj]⟩

/-- **The back pair in one step** ([Kaur2026Black] Theorem 3.1, for `chainProto`): an intact
back pair at `tau i` (its node `v_{i-1}` not the black hole if this has appeared) is intact at
`tau (i + 1)` with the role `p_i = e_i` (front after a backward step), or gone; if both its agents
are dead then the black hole appeared after `tau i`, at `v_{i-1}` (by `tau i + 5` on a forward
step) or at `v_i` (forward step, from `tau i + 5`). -/
theorem back_pair {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ i : ℕ) (hi : 1 ≤ i)
    (a b : Fin 4) (ha : a.val % 2 = 0) (hb : b.val = a.val + 1)
    (hp : PairOK G h L (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i)) i a b false)
    (hx : t₀ ≤ tau i → (wk G h L (i - 1)).1 ≠ u) :
    (PairOK G h L (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (i + 1))) (i + 1) a b
        (decide (pw G h L i = (wk G h L i).2)) ∨
      Gone G u (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (i + 1))) a b) ∧
    ((erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (i + 1))).status a = .dead →
      (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (i + 1))).status b = .dead →
      tau i < t₀ ∧
        ((wk G h L (i - 1)).1 = u ∧ (pw G h L i ≠ (wk G h L i).2 → t₀ ≤ tau i + 5) ∨
          (wk G h L i).1 = u ∧ pw G h L i ≠ (wk G h L i).2 ∧ tau i + 5 ≤ t₀)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hT2 : tau (j + 1 + 1) = tau (j + 1) + 6 := by unfold tau; omega
  rw [hT2]
  simp only [Nat.add_sub_cancel] at hx ⊢
  set R := erun (k := 4) (net G) u t₀ h (chainProto L D) with hR
  have hdst : ∀ t t', t ≤ t' → ∀ m, (R t).status m = .dead → (R t').status m = .dead :=
    fun t t' htt m hm => brun_dead_stable _ _ _ _ htt m hm
  have hst : ∀ t t', t ≤ t' → ∀ m, (R t).status m ≠ .here →
      (R t').status m = (R t).status m ∧ (R t').pos m = (R t).pos m :=
    fun t t' htt m hm => brun_not_here_stable _ _ _ _ htt m hm
  have hid := ids_ok G u t₀ h L
  have hmate : a.val = mate b.val := by unfold mate; split_ifs <;> omega
  have hab : a ≠ b := by intro e; rw [e] at hb; omega
  obtain ⟨⟨hph, sp, hsp, hidp, htp, hfrp, hposp⟩, ⟨hwh, sw, hsw, hidw, htw, hfrw, hposw⟩⟩ := hp
  simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at hposp hposw
  set T := tau (j + 1) with hTdef
  have hT : T = 6 * j + 1 := by rw [hTdef]; unfold tau; omega
  have hs1 : R (T + 1) = rnd G L u t₀ (T + 1) (R T) := rfl
  have hs2 : R (T + 2) = rnd G L u t₀ (T + 2) (R (T + 1)) := rfl
  have hs3 : R (T + 3) = rnd G L u t₀ (T + 3) (R (T + 2)) := rfl
  have hs4 : R (T + 4) = rnd G L u t₀ (T + 4) (R (T + 3)) := rfl
  have hs5 : R (T + 5) = rnd G L u t₀ (T + 5) (R (T + 4)) := rfl
  have hs6 : R (T + 6) = rnd G L u t₀ (T + 6) (R (T + 5)) := rfl
  set x := (wk G h L j).1 with hx_def
  set y := (wk G h L (j + 1)).1 with hy_def
  set ei := (wk G h L (j + 1)).2 with hei
  have hpwlt : pw G h L j < G.degree x := pw_lt G hdeg h L j
  have hpwD : pw G h L j < D := pw_ltD G hdeg h L j
  have hei_lt : ei < G.degree y := entry_lt G hdeg h L j
  have hxy : ∀ v q (hq : q < D), v = x → q = pw G h L j → G.nbr v ⟨q, hq⟩ = y := by
    intro v q hq ev e; subst ev e; exact nbr_pw G hdeg h L j hq
  have hrev : ∀ v q (hq : q < D), v = x → q = pw G h L j → (G.rev v ⟨q, hq⟩).val = ei := by
    intro v q hq ev e; subst ev e; rw [hei, wk_succ_eq G hdeg h L j hq]
  have hyx : ∀ v q (hq : q < D), v = y → q = ei → G.nbr v ⟨q, hq⟩ = x := by
    intro v q hq ev e; subst ev e; exact nbr_entry' G hdeg h L j hq
  have hxney : x ≠ y := by
    intro e
    exact hG x ⟨pw G h L j, hpwD⟩ hpwlt ((nbr_pw G hdeg h L j hpwD).trans e.symm)
  have hfol : follow (net G) x [⟨pw G h L j, hpwD⟩] = some y := by
    show (if pw G h L j < G.degree x then follow (net G) (G.nbr x ⟨pw G h L j, hpwD⟩) []
      else none) = _
    rw [ite_eq_left hpwlt]
    exact congrArg some (nbr_pw G hdeg h L j hpwD)
  -- leaves
  have both : ∀ ka kb, ka ≤ 6 → kb ≤ 6 → (R (T + ka)).status a = .dead →
      (R (T + kb)).status b = .dead →
      (T < t₀ ∧ (x = u ∧ (pw G h L (j + 1) ≠ ei → t₀ ≤ T + 5) ∨
        y = u ∧ pw G h L (j + 1) ≠ ei ∧ T + 5 ≤ t₀)) →
      (PairOK G h L (R (T + 6)) (j + 1 + 1) a b (decide (pw G h L (j + 1) = ei)) ∨
        Gone G u (R (T + 6)) a b) ∧
      ((R (T + 6)).status a = .dead → (R (T + 6)).status b = .dead →
        T < t₀ ∧ (x = u ∧ (pw G h L (j + 1) ≠ ei → t₀ ≤ T + 5) ∨
          y = u ∧ pw G h L (j + 1) ≠ ei ∧ T + 5 ≤ t₀)) := by
    intro ka kb hka hkb hA hB hc
    exact ⟨Or.inr ⟨hdst _ _ (by omega) a hA, Or.inl (hdst _ _ (by omega) b hB)⟩, fun _ _ => hc⟩
  have gone : ∀ ka kb, ka ≤ 6 → kb ≤ 6 → (R (T + ka)).status a = .dead →
      (R (T + kb)).status b = .done [⟨pw G h L j, hpwD⟩] → (R (T + kb)).pos b = x → y = u →
      (PairOK G h L (R (T + 6)) (j + 1 + 1) a b (decide (pw G h L (j + 1) = ei)) ∨
        Gone G u (R (T + 6)) a b) ∧
      ((R (T + 6)).status a = .dead → (R (T + 6)).status b = .dead →
        T < t₀ ∧ (x = u ∧ (pw G h L (j + 1) ≠ ei → t₀ ≤ T + 5) ∨
          y = u ∧ pw G h L (j + 1) ≠ ei ∧ T + 5 ≤ t₀)) := by
    intro ka kb hka hkb hA hB hBp hyu
    have hnh : (R (T + kb)).status b ≠ .here := by rw [hB]; simp
    obtain ⟨e1, e2⟩ := hst _ (T + 6) (by omega) b hnh
    refine ⟨Or.inr ⟨hdst _ _ (by omega) a hA, Or.inr ⟨_, e1.trans hB, ?_⟩⟩, ?_⟩
    · rw [e2, hBp, hfol, hyu]
    · intro _ hd; rw [e1, hB] at hd; cases hd
  have hxT : x = u → T < t₀ := by
    intro e; by_contra hc; exact hx (by omega) e
  -- round `T`
  obtain ⟨W1, hW1, hw1st, hw1pos, hw1s⟩ := bw_wait_rd G L u t₀ (T + 1) (R T) b sw hwh hsw
    (by omega) hfrw (by omega) (by omega) (by omega)
  obtain ⟨P1, hD0, hP1, hp1pos, hp1ent, hp1s, hp1st⟩ := bp_go_rd G L u t₀ (T + 1) (R T) a sp
    hph hsp (by omega) hfrp (by omega) (Or.inl (by omega)) (by rw [hposp.1, hposp.2]; exact hpwlt)
  rw [← hs1] at hw1st hw1pos hw1s hp1pos hp1ent hp1s hp1st
  rw [hposw.1] at hw1st hw1pos
  rw [hxy _ _ _ hposp.1 hposp.2] at hp1pos hp1st
  have he1 : (((R (T + 1)).entry a).map Fin.val).getD 0 = ei := by
    rw [hp1ent]; simp only [Option.map_some, Option.getD_some]
    exact hrev _ _ _ hposp.1 hposp.2
  obtain ⟨h1id, h1t, h1f, h1p, -, -⟩ := hP1
  obtain ⟨g1id, g1t, g1f, g1p, -, -⟩ := hW1
  by_cases hW1d : t₀ ≤ T + 1 ∧ x = u
  · -- the watcher dies at `x` at `T + 1`, the prober at `x` at `T + 2`
    rw [ite_eq_left hW1d] at hw1st
    have hyu : ¬ (t₀ ≤ T + 1 ∧ y = u) := fun h' => hxney (hW1d.2.trans h'.2.symm)
    rw [ite_eq_right hyu] at hp1st
    obtain ⟨P2, hD1, -, -, -, -, -, -, hp2pos, -, hp2st⟩ := bp1_rd G L u t₀ (T + 2) (R (T + 1)) a P1
      hp1st hp1s (by omega) (h1f.trans hfrp) (by omega) (by omega) ei he1 (by rw [hp1pos]; exact hei_lt)
    rw [← hs2] at hp2pos hp2st
    rw [hyx _ _ _ hp1pos rfl, ite_eq_left ⟨by omega, hW1d.2⟩] at hp2st
    exact both 2 1 (by omega) (by omega) hp2st hw1st
      ⟨hxT hW1d.2, Or.inl ⟨hW1d.2, fun _ => by omega⟩⟩
  rw [ite_eq_right hW1d] at hw1st
  by_cases hP1d : t₀ ≤ T + 1 ∧ y = u
  · -- the prober dies at `y` at `T + 1`; the watcher stops in the round from `T + 2`
    rw [ite_eq_left hP1d] at hp1st
    have hxu : x ≠ u := fun e => hxney (e.trans hP1d.2.symm)
    obtain ⟨W2, hW2, hw2st, hw2pos, hw2s⟩ := bw_wait_rd G L u t₀ (T + 2) (R (T + 1)) b W1 hw1st
      hw1s (by omega) (g1f.trans hfrw) (by omega) (by omega) (by omega)
    rw [← hs2] at hw2st hw2pos hw2s
    rw [hw1pos, ite_eq_right (fun h' => hxu h'.2)] at hw2st
    rw [hw1pos] at hw2pos
    obtain ⟨g2id, g2t, g2f, g2p, -, -⟩ := hW2
    have hm2 := find_mate (R (T + 2)) (hid (T + 2)) b a hmate hab
    rw [hdst (T + 1) (T + 2) (by omega) a hp1st] at hm2
    simp only [reduceCtorEq, false_and, ite_false] at hm2
    obtain ⟨hD2, hw3pos, hw3st⟩ := bw_none_rd G L u t₀ (T + 3) (R (T + 2)) b W2 hw2st hw2s
      (by omega) (by omega) (g2f.trans (g1f.trans hfrw)) (by omega) (Or.inl (by omega)) hm2
      (by rw [hw2pos, g2p, g1p, hposw.2]; exact hpwlt)
    rw [← hs3] at hw3pos hw3st
    rw [hw2pos, ite_eq_right (fun h' => hxu h'.2)] at hw3st
    rw [hw2pos] at hw3pos
    have hport : W2.port = pw G h L j := by rw [g2p, g1p, hposw.2]
    have hB : (R (T + 3)).status b = .done [⟨pw G h L j, hpwD⟩] := by
      rw [hw3st]; congr 3
    exact gone 1 3 (by omega) (by omega) hp1st hB hw3pos hP1d.2
  rw [ite_eq_right hP1d] at hp1st
  -- round `T + 1`: the prober learns `p_i` and returns to `x`
  obtain ⟨P2, hD1, h2id, h2t, h2f, h2p, h2n, h2b, hp2pos, hp2s, hp2st⟩ :=
    bp1_rd G L u t₀ (T + 2) (R (T + 1)) a P1 hp1st hp1s (by omega) (h1f.trans hfrp) (by omega)
      (by omega) ei he1 (by rw [hp1pos]; exact hei_lt)
  rw [← hs2] at hp2pos hp2s hp2st
  rw [hyx _ _ _ hp1pos rfl] at hp2pos hp2st
  have hk1 : (P1.t - 1) / 6 + 1 = j + 1 := by omega
  rw [hp1pos, hk1] at h2n h2b
  have hP2n : P2.nport = pw G h L (j + 1) := h2n
  have hP2b : P2.bwd = decide (pw G h L (j + 1) = ei) := h2b
  obtain ⟨W2, hW2, hw2st, hw2pos, hw2s⟩ := bw_wait_rd G L u t₀ (T + 2) (R (T + 1)) b W1 hw1st
    hw1s (by omega) (g1f.trans hfrw) (by omega) (by omega) (by omega)
  rw [← hs2] at hw2st hw2pos hw2s
  rw [hw1pos] at hw2st hw2pos
  obtain ⟨g2id, g2t, g2f, g2p, -, -⟩ := hW2
  by_cases h2d : t₀ ≤ T + 2 ∧ x = u
  · rw [ite_eq_left h2d] at hp2st hw2st
    exact both 2 2 (by omega) (by omega) hp2st hw2st
      ⟨hxT h2d.2, Or.inl ⟨h2d.2, fun _ => by omega⟩⟩
  rw [ite_eq_right h2d] at hp2st hw2st
  -- round `T + 2`: the prober waits, the watcher sees it
  obtain ⟨P3, hP3, hp3st, hp3pos, hp3s⟩ := bp2_rd G L u t₀ (T + 3) (R (T + 2)) a P2 hp2st hp2s
    (by omega) (h2f.trans (h1f.trans hfrp)) (by omega) (by omega)
  have hm2 := find_mate (R (T + 2)) (hid (T + 2)) b a hmate hab
  rw [ite_eq_left ⟨hp2st, hp2pos.trans hw2pos.symm⟩] at hm2
  obtain ⟨W3, hW3, hw3st, hw3pos, hw3s⟩ := bw2_some_rd G L u t₀ (T + 3) (R (T + 2)) b W2 hw2st
    hw2s (by omega) (by omega) (g2f.trans (g1f.trans hfrw)) (by omega) (by omega) _ hm2
  rw [← hs3] at hp3st hp3pos hp3s hw3st hw3pos hw3s
  rw [hp2pos] at hp3st hp3pos
  rw [hw2pos] at hw3st hw3pos
  obtain ⟨h3id, h3t, h3f, h3p, h3n, h3b⟩ := hP3
  obtain ⟨g3id, g3t, g3f, g3p, -, -⟩ := hW3
  by_cases h3d : t₀ ≤ T + 3 ∧ x = u
  · rw [ite_eq_left h3d] at hp3st hw3st
    exact both 3 3 (by omega) (by omega) hp3st hw3st
      ⟨hxT h3d.2, Or.inl ⟨h3d.2, fun _ => by omega⟩⟩
  rw [ite_eq_right h3d] at hp3st hw3st
  -- round `T + 3`: the prober crosses to `y` again
  have hP3port : P3.port = pw G h L j := by rw [h3p, h2p, h1p, hposp.2]
  have hP3f : P3.front = false := h3f.trans (h2f.trans (h1f.trans hfrp))
  obtain ⟨P4, hD3, hP4, hp4pos, hp4ent, hp4s, hp4st⟩ := bp_go_rd G L u t₀ (T + 4) (R (T + 3)) a P3
    hp3st hp3s (by omega) hP3f (by omega) (Or.inr (by omega))
    (by rw [hp3pos, hP3port]; exact hpwlt)
  obtain ⟨W4, hW4, hw4st, hw4pos, hw4s⟩ := bw_wait_rd G L u t₀ (T + 4) (R (T + 3)) b W3 hw3st
    hw3s (by omega) (g3f.trans (g2f.trans (g1f.trans hfrw))) (by omega) (by omega) (by omega)
  rw [← hs4] at hp4pos hp4ent hp4s hp4st hw4st hw4pos hw4s
  rw [hxy _ _ _ hp3pos hP3port] at hp4pos hp4st
  rw [hw3pos] at hw4st hw4pos
  have he4 : (((R (T + 4)).entry a).map Fin.val).getD 0 = ei := by
    rw [hp4ent]; simp only [Option.map_some, Option.getD_some]
    exact hrev _ _ _ hp3pos hP3port
  obtain ⟨h4id, h4t, h4f, h4p, h4n, h4b⟩ := hP4
  obtain ⟨g4id, g4t, g4f, g4p, -, -⟩ := hW4
  have hP4f : P4.front = false := h4f.trans hP3f
  by_cases h4w : t₀ ≤ T + 4 ∧ x = u
  · -- the watcher dies at `T + 4`; the prober returns to `x` and dies at `T + 5`
    rw [ite_eq_left h4w] at hw4st
    have hyu : ¬ (t₀ ≤ T + 4 ∧ y = u) := fun h' => hxney (h4w.2.trans h'.2.symm)
    rw [ite_eq_right hyu] at hp4st
    obtain ⟨P5, hD4, -, hp5pos, -, hp5st⟩ := bp4_rd G L u t₀ (T + 5) (R (T + 4)) a P4 hp4st hp4s
      (by omega) hP4f (by omega) (by omega) ei he4 (by rw [hp4pos]; exact hei_lt)
    rw [← hs5] at hp5pos hp5st
    rw [hyx _ _ _ hp4pos rfl, ite_eq_left ⟨by omega, h4w.2⟩] at hp5st
    exact both 5 4 (by omega) (by omega) hp5st hw4st
      ⟨hxT h4w.2, Or.inl ⟨h4w.2, fun _ => by omega⟩⟩
  rw [ite_eq_right h4w] at hw4st
  have hW4port : W4.port = pw G h L j := by rw [g4p, g3p, g2p, g1p, hposw.2]
  have hW4f : W4.front = false := g4f.trans (g3f.trans (g2f.trans (g1f.trans hfrw)))
  by_cases h4y : t₀ ≤ T + 4 ∧ y = u
  · -- the prober dies at `y` at `T + 4`; the watcher stops in the round from `T + 5`
    rw [ite_eq_left h4y] at hp4st
    have hxu : x ≠ u := fun e => hxney (e.trans h4y.2.symm)
    obtain ⟨W5, hW5, hw5st, hw5pos, hw5s⟩ := bw_wait_rd G L u t₀ (T + 5) (R (T + 4)) b W4 hw4st
      hw4s (by omega) hW4f (by omega) (by omega) (by omega)
    rw [← hs5] at hw5st hw5pos hw5s
    rw [hw4pos, ite_eq_right (fun h' => hxu h'.2)] at hw5st
    rw [hw4pos] at hw5pos
    obtain ⟨g5id, g5t, g5f, g5p, -, -⟩ := hW5
    have hm5 := find_mate (R (T + 5)) (hid (T + 5)) b a hmate hab
    rw [hdst (T + 4) (T + 5) (by omega) a hp4st] at hm5
    simp only [reduceCtorEq, false_and, ite_false] at hm5
    obtain ⟨hD5, hw6pos, hw6st⟩ := bw_none_rd G L u t₀ (T + 6) (R (T + 5)) b W5 hw5st hw5s
      (by omega) (by omega) (g5f.trans hW4f) (by omega) (Or.inr (by omega)) hm5
      (by rw [hw5pos, g5p, hW4port]; exact hpwlt)
    rw [← hs6] at hw6pos hw6st
    rw [hw5pos, ite_eq_right (fun h' => hxu h'.2)] at hw6st
    rw [hw5pos] at hw6pos
    have hport : W5.port = pw G h L j := by rw [g5p, hW4port]
    have hB : (R (T + 6)).status b = .done [⟨pw G h L j, hpwD⟩] := by
      rw [hw6st]; congr 3
    exact gone 4 6 (by omega) (by omega) hp4st hB hw6pos h4y.2
  rw [ite_eq_right h4y] at hp4st
  -- round `T + 4`: the prober returns to `x`
  obtain ⟨P5, hD4, hP5, hp5pos, hp5s, hp5st⟩ := bp4_rd G L u t₀ (T + 5) (R (T + 4)) a P4 hp4st hp4s
    (by omega) hP4f (by omega) (by omega) ei he4 (by rw [hp4pos]; exact hei_lt)
  obtain ⟨W5, hW5, hw5st, hw5pos, hw5s⟩ := bw_wait_rd G L u t₀ (T + 5) (R (T + 4)) b W4 hw4st
    hw4s (by omega) hW4f (by omega) (by omega) (by omega)
  rw [← hs5] at hp5pos hp5s hp5st hw5st hw5pos hw5s
  rw [hyx _ _ _ hp4pos rfl] at hp5pos hp5st
  rw [hw4pos] at hw5st hw5pos
  obtain ⟨h5id, h5t, h5f, h5p, h5n, h5b⟩ := hP5
  obtain ⟨g5id, g5t, g5f, g5p, -, -⟩ := hW5
  by_cases h5d : t₀ ≤ T + 5 ∧ x = u
  · rw [ite_eq_left h5d] at hp5st hw5st
    exact both 5 5 (by omega) (by omega) hp5st hw5st
      ⟨hxT h5d.2, Or.inl ⟨h5d.2, fun _ => by omega⟩⟩
  rw [ite_eq_right h5d] at hp5st hw5st
  -- round `T + 5`
  have hP5f : P5.front = false := h5f.trans hP4f
  have hW5f : W5.front = false := g5f.trans hW4f
  have hP5port : P5.port = pw G h L j := by rw [h5p, h4p, hP3port]
  have hW5port : W5.port = pw G h L j := by rw [g5p, hW4port]
  have hP5n : P5.nport = pw G h L (j + 1) := by rw [h5n, h4n, h3n, hP2n]
  have hP5b : P5.bwd = decide (pw G h L (j + 1) = ei) := by rw [h5b, h4b, h3b, hP2b]
  have hm5 := find_mate (R (T + 5)) (hid (T + 5)) b a hmate hab
  rw [ite_eq_left ⟨hp5st, hp5pos.trans hw5pos.symm⟩, hp5s, dec_enc] at hm5
  have hP5t : P5.t = T + 5 := by omega
  have hW5t : W5.t = T + 5 := by omega
  by_cases hfw : pw G h L (j + 1) = ei
  · -- backward step: both stay at `x`, now in front
    have hbw : P5.bwd = true := by rw [hP5b]; simp [hfw]
    obtain ⟨P6, h6id, h6t, h6f, h6p, hp6st, hp6pos, hp6s⟩ := bp5b_rd G L u t₀ (T + 6) (R (T + 5)) a
      P5 hp5st hp5s (by omega) hP5f (by omega) (by omega) hbw
    obtain ⟨W6, g6id, g6t, g6f, g6p, hw6st, hw6pos, hw6s⟩ := bw5b_rd G L u t₀ (T + 6) (R (T + 5)) b
      W5 hw5st hw5s (by omega) (by omega) hW5f (by omega) (by omega) _ hm5 hbw
    rw [← hs6] at hp6st hp6pos hp6s hw6st hw6pos hw6s
    rw [hp5pos] at hp6st hp6pos
    rw [hw5pos] at hw6st hw6pos
    by_cases h6d : t₀ ≤ T + 6 ∧ x = u
    · rw [ite_eq_left h6d] at hp6st hw6st
      exact both 6 6 (by omega) (by omega) hp6st hw6st
        ⟨hxT h6d.2, Or.inl ⟨h6d.2, fun hne => absurd hfw hne⟩⟩
    rw [ite_eq_right h6d] at hp6st hw6st
    obtain ⟨hz1, hz2⟩ := bwd_walk G hdeg h L j hfw
    have hdec : decide (pw G h L (j + 1) = ei) = true := by simp [hfw]
    rw [hdec]
    refine ⟨Or.inl ⟨⟨hp6st, P6, hp6s, by omega, by rw [hT2]; omega, h6f, ?_⟩,
      ⟨hw6st, W6, hw6s, by omega, by rw [hT2]; omega, g6f, ?_⟩⟩, ?_⟩
    · simp only [ite_true, show j + 1 + 1 ≠ 1 by omega, ite_false]
      exact ⟨hp6pos.trans hz1.symm, by rw [h6p, hP5port, hz2]⟩
    · simp only [ite_true, show j + 1 + 1 ≠ 1 by omega, ite_false]
      exact ⟨hw6pos.trans hz1.symm, by rw [g6p, hW5port, hz2]⟩
    · intro hd; rw [hp6st] at hd; cases hd
  · -- forward step: both relocate to `y`
    have hbw : P5.bwd = false := by rw [hP5b]; simp [hfw]
    obtain ⟨P6, hD5, h6id, h6t, h6f, h6p, hp6pos, hp6s, hp6st⟩ := bp5f_rd G L u t₀ (T + 6)
      (R (T + 5)) a P5 hp5st hp5s (by omega) hP5f (by omega) (by omega) hbw
      (by rw [hp5pos, hP5port]; exact hpwlt)
    obtain ⟨W6, hD5', g6id, g6t, g6f, g6p, hw6pos, hw6s, hw6st⟩ := bw5f_rd G L u t₀ (T + 6)
      (R (T + 5)) b W5 hw5st hw5s (by omega) (by omega) hW5f (by omega) (by omega) _ hm5 hbw
      (by rw [hw5pos, hW5port]; exact hpwlt)
    rw [← hs6] at hp6st hp6pos hp6s hw6st hw6pos hw6s
    rw [hxy _ _ _ hp5pos hP5port] at hp6st hp6pos
    rw [hxy _ _ _ hw5pos hW5port] at hw6st hw6pos
    by_cases h6d : t₀ ≤ T + 6 ∧ y = u
    · rw [ite_eq_left h6d] at hp6st hw6st
      have h4lt : T + 4 < t₀ := by
        by_contra hc; exact h4y ⟨by omega, h6d.2⟩
      exact both 6 6 (by omega) (by omega) hp6st hw6st
        ⟨by omega, Or.inr ⟨h6d.2, hfw, by omega⟩⟩
    rw [ite_eq_right h6d] at hp6st hw6st
    have hdec : decide (pw G h L (j + 1) = ei) = false := by simp [hfw]
    rw [hdec]
    refine ⟨Or.inl ⟨⟨hp6st, P6, hp6s, by omega, by rw [hT2]; omega, h6f, ?_⟩,
      ⟨hw6st, W6, hw6s, by omega, by rw [hT2]; omega, g6f, ?_⟩⟩, ?_⟩
    · simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
      exact ⟨hp6pos, by rw [h6p, hP5n]⟩
    · simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
      exact ⟨hw6pos, by rw [g6p, hP5n]⟩
    · intro hd; rw [hp6st] at hd; cases hd


end MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainBack
