module

public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainBack

@[expose] public section

/-!
# Four agents and the cautious chain movement: the front pair in one step (hub task 459, part B2a)

[Kaur2026Black] §3.2, Theorem 3.1 (pp. 23-26), for the protocol `EmergingSyncChainProto.chainProto`:
a pair (prober `a`, watcher `b = a + 1`) that is intact in front at the start `tau i` of the step `i`
(at `y = v_i`) is, at `tau (i + 1)`, intact again (in front after a forward step, `p_i ≠ e_i`, at
`z = v_{i+1}`; in the back after a backward step, at `y`) or gone (prober dead, watcher dead or
terminated with a port leading to the black hole); and it is wiped out (both dead) only if the black
hole appears after `tau i`, at `y` (by `tau i + 4` on a forward step) or at `z` (forward step, from
`tau i + 4`).

| source | Lean name | status |
|---|---|---|
| [Kaur2026Black] Theorem 3.1 (the front pair's cases, for this protocol) | `front_pair` | PROVED |
| the rule `step` for a front agent, one round each (prober `r0`-`r5`, watcher wait/check/copy/stop) | `fp0_rd`, `fp1_rd`, `fp2_rd`, `fp3_rd`, `fp4f_rd`, `fp4b_rd`, `f5f_rd`, `f5b_rd`, `fw0_rd`, `fw_wait_rd`, `fw2_some_rd`, `fw2_none_rd`, `fw4_none_rd`, `fw4f_rd`, `fw4b_rd` | PROVED |

The proof follows the one pair round by round from `tau i` (a single trace, with a case split on
a death at each arrival), for every time of appearance `t₀`. The generic round lemmas (`rd_wait`,
`rd_go`, `rd_stop`) are imported from the sibling `EmergingSyncChainBack` (hub task 473), and
`ids_ok`, `find_mate` and the walk lemmas from the shared helper file `EmergingSyncChainLemmas`
(hub task 489, re-exported by `EmergingSyncChainBack`); no import cycle.
On the first step (`i = 1`) the front agents take their port from the entry port: the round-`0`
lemmas `fp0_rd`, `fw0_rd` take that port as their hypothesis `hq`
(`if s.t = 1 then entry else s.port`), which `front_pair` discharges from `PairOK`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainFront

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
open MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto

/-! ### The rounds of a front agent -/

open EmergingSyncChainBack in
/-- Front prober, round `0`: towards the back node through the port `q` (the entry port on the
first step). -/
theorem fp0_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (hf : s.front = true)
    (hid : s.id % 2 = 0) (h0 : (s.t - 1) % 6 = 0) (q : ℕ)
    (hq : (if s.t = 1 then ((c.entry k).map Fin.val).getD 0 else s.port) = q)
    (hpd : q < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : q < D, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = s.front ∧ s1.port = q ∧
      s1.nport = s.nport ∧ s1.bwd = s.bwd ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨q, hD⟩ ∧
      (rnd G L u t₀ t c).entry k = some (G.rev (c.pos k) ⟨q, hD⟩) ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨q, hD⟩ = u then .dead else .here) := by
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := q }, Mv.go q) := by
    rw [← hq]
    by_cases h1 : s.t = 1
    · simp [vstep, EmergingSyncChainProto.step, hf, hid, h1]
    · simp [vstep, EmergingSyncChainProto.step, ht, hf, hid, h0, h1]
  obtain ⟨hD, h1, h2, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, ?_, ?_, ?_, ?_, ?_, h1, h2, h3, h4⟩ <;> rfl

open EmergingSyncChainBack in
/-- Front watcher, round `0`: wait, fixing the port `q` (the entry port on the first step). -/
theorem fw0_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (hf : s.front = true)
    (hid : s.id % 2 = 1) (h0 : (s.t - 1) % 6 = 0) (q : ℕ)
    (hq : (if s.t = 1 then ((c.entry k).map Fin.val).getD 0 else s.port) = q) :
    ∃ s1, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = s.front ∧ s1.port = q ∧
      s1.nport = s.nport ∧ s1.bwd = s.bwd ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hid' : s.id % 2 ≠ 0 := by omega
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := q }, Mv.wait) := by
    rw [← hq]
    by_cases h1 : s.t = 1
    · simp [vstep, EmergingSyncChainProto.step, hf, hid', h1]
    · simp [vstep, EmergingSyncChainProto.step, ht, hf, hid', h0, h1]
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩ <;> rfl

open EmergingSyncChainBack in
/-- Front prober, round `1`: return to the front node through the entry port. -/
theorem fp1_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (ht1 : s.t ≠ 1)
    (hf : s.front = true) (hid : s.id % 2 = 0) (h1 : (s.t - 1) % 6 = 1) (e : ℕ)
    (he : ((c.entry k).map Fin.val).getD 0 = e) (hpd : e < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : e < D, Keep s1 s ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨e, hD⟩ ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨e, hD⟩ = u then .dead else .here) := by
  subst he
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port },
      Mv.go (((c.entry k).map Fin.val).getD 0)) := by
    simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid, h1]
  obtain ⟨hD, h1, -, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, h1, h3, h4⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open EmergingSyncChainBack in
/-- Front prober, round `2`: probe the next node through `p_i`. -/
theorem fp2_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (ht1 : s.t ≠ 1)
    (hf : s.front = true) (hid : s.id % 2 = 0) (h2 : (s.t - 1) % 6 = 2) (pn : ℕ)
    (hpn : (s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k) = pn)
    (hpd : pn < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : pn < D, Keep s1 s ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨pn, hD⟩ ∧
      (rnd G L u t₀ t c).entry k = some (G.rev (c.pos k) ⟨pn, hD⟩) ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨pn, hD⟩ = u then .dead else .here) := by
  subst hpn
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port },
      Mv.go ((s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k))) := by
    simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid, h2]
  obtain ⟨hD, h1, h2, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, h1, h2, h3, h4⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open EmergingSyncChainBack in
/-- Front prober, round `3`: learn the entry port `e_{i+1}` and return through it. -/
theorem fp3_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (ht1 : s.t ≠ 1)
    (hf : s.front = true) (hid : s.id % 2 = 0) (h3 : (s.t - 1) % 6 = 3) (e : ℕ)
    (he : ((c.entry k).map Fin.val).getD 0 = e) (hpd : e < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : e < D, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = s.front ∧
      s1.port = s.port ∧ s1.nport = e ∧ s1.bwd = s.bwd ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨e, hD⟩ ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨e, hD⟩ = u then .dead else .here) := by
  subst he
  have hstep : vstep G L c k s =
      ({ s with
          t := s.t + 1
          port := s.port
          nport := ((c.entry k).map Fin.val).getD 0 },
        Mv.go (((c.entry k).map Fin.val).getD 0)) := by
    simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid, h3]
  obtain ⟨hD, h1, -, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, ?_, ?_, ?_, ?_, ?_, h1, h3, h4⟩ <;> rfl

open EmergingSyncChainBack in
/-- Front prober, round `4` of a forward step: relocate through `p_i`. -/
theorem fp4f_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (ht1 : s.t ≠ 1)
    (hf : s.front = true) (hid : s.id % 2 = 0) (h4 : (s.t - 1) % 6 = 4) (pn : ℕ)
    (hpn : (s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k) = pn)
    (hne : pn ≠ s.port) (hpd : pn < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : pn < D, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = s.front ∧
      s1.port = s.port ∧ s1.nport = s.nport ∧ s1.bwd = false ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨pn, hD⟩ ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨pn, hD⟩ = u then .dead else .here) := by
  subst hpn
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port, bwd := false },
      Mv.go ((s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k))) := by
    simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid, h4, hne]
  obtain ⟨hD, h1, -, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, ?_, ?_, ?_, ?_, ?_, h1, h3, h4⟩ <;> rfl

open EmergingSyncChainBack in
/-- Front prober, round `4` of a backward step: stay. -/
theorem fp4b_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (ht1 : s.t ≠ 1)
    (hf : s.front = true) (hid : s.id % 2 = 0) (h4 : (s.t - 1) % 6 = 4)
    (heq : (s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k) = s.port) :
    ∃ s1, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = s.front ∧
      s1.port = s.port ∧ s1.nport = s.nport ∧ s1.bwd = true ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port, bwd := true },
      Mv.wait) := by
    simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid, h4, heq]
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩ <;> rfl

open EmergingSyncChainBack in
/-- Front agent (either), round `5` of a forward step: take the new port, wait. -/
theorem f5f_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0)
    (hf : s.front = true) (h5 : (s.t - 1) % 6 = 5) (hb : s.bwd = false) :
    ∃ s1, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = true ∧ s1.port = s.nport ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.nport }, Mv.wait) := by
    by_cases hid : s.id % 2 = 0
    · simp [vstep, EmergingSyncChainProto.step, ht, hf, hid, h5, hb]
    · simp [vstep, EmergingSyncChainProto.step, ht, hf, hid, h5, hb]
  refine ⟨_, ?_, ?_, ?_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩ <;>
    first | rfl | exact hf

open EmergingSyncChainBack in
/-- Front agent (either), round `5` of a backward step: stay, now in the back. -/
theorem f5b_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0)
    (hf : s.front = true) (h5 : (s.t - 1) % 6 = 5) (hb : s.bwd = true) :
    ∃ s1, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = false ∧ s1.port = s.port ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have ht1 : s.t ≠ 1 := by omega
  have hstep : vstep G L c k s =
      ({ s with t := s.t + 1, port := s.port, front := false }, Mv.wait) := by
    by_cases hid : s.id % 2 = 0
    · simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid, h5, hb]
    · simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid, h5, hb]
  refine ⟨_, ?_, ?_, ?_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩ <;> rfl

open EmergingSyncChainBack in
/-- Front watcher, rounds `1` and `3`: wait. -/
theorem fw_wait_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (ht : s.t ≠ 0) (ht1 : s.t ≠ 1)
    (hf : s.front = true) (hid : s.id % 2 = 1) (hr : (s.t - 1) % 6 = 1 ∨ (s.t - 1) % 6 = 3) :
    ∃ s1, Keep s1 s ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hid' : s.id % 2 ≠ 0 := by omega
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port }, Mv.wait) := by
    rcases hr with hr | hr <;> simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid', hr]
  refine ⟨_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open EmergingSyncChainBack in
/-- Front watcher, round `2`, prober present: wait. -/
theorem fw2_some_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (hsid : s.id = k.val) (ht : s.t ≠ 0)
    (ht1 : s.t ≠ 1) (hf : s.front = true) (hid : s.id % 2 = 1) (h2 : (s.t - 1) % 6 = 2)
    (m : EmergingSyncChainProto.St) (hm : mfind c k = some m) :
    ∃ s1, Keep s1 s ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hid' : s.id % 2 ≠ 0 := by omega
  rw [mfind, ← hsid] at hm
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port }, Mv.wait) := by
    simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid', h2, hm]
  refine ⟨_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open EmergingSyncChainBack in
/-- Front watcher, round `2`, prober missing: stop with the port towards the back node. -/
theorem fw2_none_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (hsid : s.id = k.val) (ht : s.t ≠ 0)
    (ht1 : s.t ≠ 1) (hf : s.front = true) (hid : s.id % 2 = 1) (h2 : (s.t - 1) % 6 = 2)
    (hm : mfind c k = none) (hpd : s.port < G.degree (c.pos k)) :
    ∃ hD : s.port < D, (rnd G L u t₀ t c).pos k = c.pos k ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ c.pos k = u then .dead else .done [⟨s.port, hD⟩]) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  rw [mfind, ← hsid] at hm
  have hstep : (vstep G L c k s).2 = Mv.stop s.port := by
    simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid', h2, hm]
  exact rd_stop G L u t₀ t c k s _ hh hs hstep hpd

open EmergingSyncChainBack in
/-- Front watcher, round `4`, prober missing: stop with the port `p_i` towards the probed node. -/
theorem fw4_none_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (hsid : s.id = k.val) (ht : s.t ≠ 0)
    (ht1 : s.t ≠ 1) (hf : s.front = true) (hid : s.id % 2 = 1) (h4 : (s.t - 1) % 6 = 4)
    (hm : mfind c k = none) (pn : ℕ)
    (hpn : (s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k) = pn)
    (hpd : pn < G.degree (c.pos k)) :
    ∃ hD : pn < D, (rnd G L u t₀ t c).pos k = c.pos k ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ c.pos k = u then .dead else .done [⟨pn, hD⟩]) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  rw [mfind, ← hsid] at hm
  subst hpn
  have hstep : (vstep G L c k s).2 =
      Mv.stop ((s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k)) := by
    simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid', h4, hm]
  exact rd_stop G L u t₀ t c k s _ hh hs hstep hpd

open EmergingSyncChainBack in
/-- Front watcher, round `4`, prober present on a forward step: copy the new port, relocate. -/
theorem fw4f_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (hsid : s.id = k.val) (ht : s.t ≠ 0)
    (ht1 : s.t ≠ 1) (hf : s.front = true) (hid : s.id % 2 = 1) (h4 : (s.t - 1) % 6 = 4)
    (m : EmergingSyncChainProto.St) (hm : mfind c k = some m) (pn : ℕ)
    (hpn : (s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k) = pn)
    (hne : pn ≠ s.port) (hpd : pn < G.degree (c.pos k)) :
    ∃ s1, ∃ hD : pn < D, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = s.front ∧
      s1.port = s.port ∧ s1.nport = m.nport ∧ s1.bwd = false ∧
      (rnd G L u t₀ t c).pos k = G.nbr (c.pos k) ⟨pn, hD⟩ ∧
      (rnd G L u t₀ t c).state k = enc s1 ∧
      (rnd G L u t₀ t c).status k =
        (if t₀ ≤ t ∧ G.nbr (c.pos k) ⟨pn, hD⟩ = u then .dead else .here) := by
  have hid' : s.id % 2 ≠ 0 := by omega
  rw [mfind, ← hsid] at hm
  subst hpn
  have hstep : vstep G L c k s =
      ({ s with t := s.t + 1, port := s.port, bwd := false, nport := m.nport },
        Mv.go ((s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k))) := by
    simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid', h4, hm, hne]
  obtain ⟨hD, h1, -, h3, h4⟩ := rd_go G L u t₀ t c k s _ _ hh hs hstep hpd
  refine ⟨_, hD, ?_, ?_, ?_, ?_, ?_, ?_, h1, h3, h4⟩ <;> rfl

open EmergingSyncChainBack in
/-- Front watcher, round `4`, prober present on a backward step: stay. -/
theorem fw4b_rd {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ) (u : V)
    (t₀ t : ℕ) (c : SConfig V ℕ ℕ D 4) (k : Fin 4) (s : EmergingSyncChainProto.St)
    (hh : c.status k = .here) (hs : c.state k = enc s) (hsid : s.id = k.val) (ht : s.t ≠ 0)
    (ht1 : s.t ≠ 1) (hf : s.front = true) (hid : s.id % 2 = 1) (h4 : (s.t - 1) % 6 = 4)
    (m : EmergingSyncChainProto.St) (hm : mfind c k = some m)
    (heq : (s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree (c.pos k) = s.port) :
    ∃ s1, s1.id = s.id ∧ s1.t = s.t + 1 ∧ s1.front = s.front ∧
      s1.port = s.port ∧ s1.bwd = true ∧
      (rnd G L u t₀ t c).status k = (if t₀ ≤ t ∧ c.pos k = u then .dead else .here) ∧
      (rnd G L u t₀ t c).pos k = c.pos k ∧ (rnd G L u t₀ t c).state k = enc s1 := by
  have hid' : s.id % 2 ≠ 0 := by omega
  rw [mfind, ← hsid] at hm
  have hstep : vstep G L c k s = ({ s with t := s.t + 1, port := s.port, bwd := true },
      Mv.wait) := by
    simp [vstep, EmergingSyncChainProto.step, ht, ht1, hf, hid', h4, hm, heq]
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, rd_wait G L u t₀ t c k s _ hh hs hstep⟩ <;> rfl

/-- **The front pair in one step** ([Kaur2026Black] Theorem 3.1, for `chainProto`): an intact
front pair at `tau i` (its node `v_i` not the black hole if this has appeared) is intact at
`tau (i + 1)` with the role `!(p_i = e_i)`, or gone; if both its agents are dead then the black
hole appeared after `tau i`, at `v_i` (by `tau i + 4` on a forward step) or at `v_{i+1}` (forward
step, from `tau i + 4`). -/
theorem front_pair {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ i : ℕ) (hi : 1 ≤ i)
    (a b : Fin 4) (ha : a.val % 2 = 0) (hb : b.val = a.val + 1)
    (hp : PairOK G h L (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i)) i a b true)
    (hy : t₀ ≤ tau i → (wk G h L i).1 ≠ u) :
    (PairOK G h L (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (i + 1))) (i + 1) a b
        (!decide (pw G h L i = (wk G h L i).2)) ∨
      Gone G u (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (i + 1))) a b) ∧
    ((erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (i + 1))).status a = .dead →
      (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (i + 1))).status b = .dead →
      tau i < t₀ ∧
        ((wk G h L i).1 = u ∧ (pw G h L i ≠ (wk G h L i).2 → t₀ ≤ tau i + 4) ∨
          (wk G h L (i + 1)).1 = u ∧ pw G h L i ≠ (wk G h L i).2 ∧ tau i + 4 ≤ t₀)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hT2 : tau (j + 1 + 1) = tau (j + 1) + 6 := by unfold tau; omega
  rw [hT2]
  set R := erun (k := 4) (net G) u t₀ h (chainProto L D) with hR
  have hdst : ∀ t t', t ≤ t' → ∀ m, (R t).status m = .dead → (R t').status m = .dead :=
    fun t t' htt m hm => brun_dead_stable _ _ _ _ htt m hm
  have hst : ∀ t t', t ≤ t' → ∀ m, (R t).status m ≠ .here →
      (R t').status m = (R t).status m ∧ (R t').pos m = (R t).pos m :=
    fun t t' htt m hm => brun_not_here_stable _ _ _ _ htt m hm
  have hid := EmergingSyncChainBack.ids_ok G u t₀ h L
  have hmate : a.val = mate b.val := by unfold mate; split_ifs <;> omega
  have hab : a ≠ b := by intro e; rw [e] at hb; omega
  obtain ⟨⟨hph, sp, hsp, hidp, htp, hfrp, hposp⟩, ⟨hwh, sw, hsw, hidw, htw, hfrw, hposw⟩⟩ := hp
  simp only [ite_true] at hposp hposw
  set T := tau (j + 1) with hTdef
  have hT : T = 6 * j + 1 := by rw [hTdef]; unfold tau; omega
  have hs1 : R (T + 1) = EmergingSyncChainBack.rnd G L u t₀ (T + 1) (R T) := rfl
  have hs2 : R (T + 2) = EmergingSyncChainBack.rnd G L u t₀ (T + 2) (R (T + 1)) := rfl
  have hs3 : R (T + 3) = EmergingSyncChainBack.rnd G L u t₀ (T + 3) (R (T + 2)) := rfl
  have hs4 : R (T + 4) = EmergingSyncChainBack.rnd G L u t₀ (T + 4) (R (T + 3)) := rfl
  have hs5 : R (T + 5) = EmergingSyncChainBack.rnd G L u t₀ (T + 5) (R (T + 4)) := rfl
  have hs6 : R (T + 6) = EmergingSyncChainBack.rnd G L u t₀ (T + 6) (R (T + 5)) := rfl
  set y := (wk G h L (j + 1)).1 with hy_def
  set ei := (wk G h L (j + 1)).2 with hei
  set z := (wk G h L (j + 1 + 1)).1 with hz_def
  set e2 := (wk G h L (j + 1 + 1)).2 with he2
  set pi := pw G h L (j + 1) with hpi
  have hei_lt : ei < G.degree y := EmergingSyncChainBack.entry_lt G hdeg h L j
  have heiD : ei < D := lt_of_lt_of_le hei_lt (G.degree_le _)
  have hpi_lt : pi < G.degree y := EmergingSyncChainBack.pw_lt G hdeg h L (j + 1)
  have hpiD : pi < D := EmergingSyncChainBack.pw_ltD G hdeg h L (j + 1)
  have he2_lt : e2 < G.degree z := EmergingSyncChainBack.entry_lt G hdeg h L (j + 1)
  set x := G.nbr y ⟨ei, heiD⟩ with hx_def
  set ex := (G.rev y ⟨ei, heiD⟩).val with hex_def
  have hex_lt : ex < G.degree x := G.rev_valid y ⟨ei, heiD⟩ hei_lt
  have hxney : x ≠ y := hG y ⟨ei, heiD⟩ hei_lt
  have hzney : z ≠ y := by
    have := hG y ⟨pi, hpiD⟩ hpi_lt
    rwa [EmergingSyncChainBack.nbr_pw G hdeg h L (j + 1) hpiD] at this
  have hyx : ∀ v q (hq : q < D), v = y → q = ei → G.nbr v ⟨q, hq⟩ = x := by
    intro v q hq ev e; subst ev e; rfl
  have hyex : ∀ v q (hq : q < D), v = y → q = ei → (G.rev v ⟨q, hq⟩).val = ex := by
    intro v q hq ev e; subst ev e; rfl
  have hxy : ∀ v q (hq : q < D), v = x → q = ex → G.nbr v ⟨q, hq⟩ = y := by
    intro v q hq ev e; subst ev e; exact G.rev_spec y ⟨ei, heiD⟩ hei_lt
  have hyz : ∀ v q (hq : q < D), v = y → q = pi → G.nbr v ⟨q, hq⟩ = z := by
    intro v q hq ev e; subst ev e; exact EmergingSyncChainBack.nbr_pw G hdeg h L (j + 1) hq
  have hyze : ∀ v q (hq : q < D), v = y → q = pi → (G.rev v ⟨q, hq⟩).val = e2 := by
    intro v q hq ev e; subst ev e
    rw [he2, EmergingSyncChainBack.wk_succ_eq G hdeg h L (j + 1) hq]
  have hzy : ∀ v q (hq : q < D), v = z → q = e2 → G.nbr v ⟨q, hq⟩ = y := by
    intro v q hq ev e; subst ev e; exact EmergingSyncChainBack.nbr_entry' G hdeg h L (j + 1) hq
  have hfx : follow (net G) y [⟨ei, heiD⟩] = some x := by
    show (if ei < G.degree y then follow (net G) (G.nbr y ⟨ei, heiD⟩) [] else none) = _
    rw [ite_eq_left hei_lt]; rfl
  have hfz : follow (net G) y [⟨pi, hpiD⟩] = some z := by
    show (if pi < G.degree y then follow (net G) (G.nbr y ⟨pi, hpiD⟩) [] else none) = _
    rw [ite_eq_left hpi_lt]
    exact congrArg some (EmergingSyncChainBack.nbr_pw G hdeg h L (j + 1) hpiD)
  have hyT : y = u → T < t₀ := by
    intro e; by_contra hc; exact hy (by omega) e
  have hpn : ∀ (s : EmergingSyncChainProto.St) (v : V), s.port = ei → v = y →
      T + 2 ≤ s.t → s.t ≤ T + 5 →
      (s.port + bt L ((s.t - 1) / 6 + 1)) % G.degree v = pi := by
    intro s v hsp hv h1 h2
    rw [hsp, hv, show (s.t - 1) / 6 + 1 = j + 1 by omega]; rfl
  -- leaves
  have both : ∀ ka kb, ka ≤ 6 → kb ≤ 6 → (R (T + ka)).status a = .dead →
      (R (T + kb)).status b = .dead →
      (T < t₀ ∧ (y = u ∧ (pi ≠ ei → t₀ ≤ T + 4) ∨ z = u ∧ pi ≠ ei ∧ T + 4 ≤ t₀)) →
      (PairOK G h L (R (T + 6)) (j + 1 + 1) a b (!decide (pi = ei)) ∨
        Gone G u (R (T + 6)) a b) ∧
      ((R (T + 6)).status a = .dead → (R (T + 6)).status b = .dead →
        T < t₀ ∧ (y = u ∧ (pi ≠ ei → t₀ ≤ T + 4) ∨ z = u ∧ pi ≠ ei ∧ T + 4 ≤ t₀)) := by
    intro ka kb hka hkb hA hB hc
    exact ⟨Or.inr ⟨hdst _ _ (by omega) a hA, Or.inl (hdst _ _ (by omega) b hB)⟩, fun _ _ => hc⟩
  have gone : ∀ ka kb out, ka ≤ 6 → kb ≤ 6 → (R (T + ka)).status a = .dead →
      (R (T + kb)).status b = .done out → follow (net G) ((R (T + kb)).pos b) out = some u →
      (PairOK G h L (R (T + 6)) (j + 1 + 1) a b (!decide (pi = ei)) ∨
        Gone G u (R (T + 6)) a b) ∧
      ((R (T + 6)).status a = .dead → (R (T + 6)).status b = .dead →
        T < t₀ ∧ (y = u ∧ (pi ≠ ei → t₀ ≤ T + 4) ∨ z = u ∧ pi ≠ ei ∧ T + 4 ≤ t₀)) := by
    intro ka kb out hka hkb hA hB hf
    have hnh : (R (T + kb)).status b ≠ .here := by rw [hB]; simp
    obtain ⟨e1, e2⟩ := hst _ (T + 6) (by omega) b hnh
    refine ⟨Or.inr ⟨hdst _ _ (by omega) a hA, Or.inr ⟨out, e1.trans hB, ?_⟩⟩, ?_⟩
    · rw [e2]; exact hf
    · intro _ hd; rw [e1, hB] at hd; cases hd
  -- the port of round `0`
  have hq0 : ∀ (k : Fin 4) (s : EmergingSyncChainProto.St), s.t = T →
      (if j + 1 = 1 then ((R T).entry k).map Fin.val = some (wk G h L 1).2 else s.port = ei) →
      (if s.t = 1 then (((R T).entry k).map Fin.val).getD 0 else s.port) = ei := by
    intro k s hs hk
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left (show s.t = 1 by omega)]
      rw [ite_eq_left (show 0 + 1 = 1 from rfl)] at hk
      rw [hk]; rfl
    · rw [ite_eq_right (show ¬ s.t = 1 by omega)]
      rwa [ite_eq_right (show ¬ (j + 1 = 1) by omega)] at hk
  -- round `T`: the prober crosses to `x`, the watcher waits
  obtain ⟨P1, hD0, h1id, h1t, h1f, h1p, h1n, h1b, hp1pos, hp1ent, hp1s, hp1st⟩ :=
    fp0_rd G L u t₀ (T + 1) (R T) a sp hph hsp (by omega) hfrp (by omega) (by omega) ei
      (hq0 a sp htp hposp.2) (by rw [hposp.1]; exact hei_lt)
  obtain ⟨W1, g1id, g1t, g1f, g1p, g1n, g1b, hw1st, hw1pos, hw1s⟩ :=
    fw0_rd G L u t₀ (T + 1) (R T) b sw hwh hsw (by omega) hfrw (by omega) (by omega) ei
      (hq0 b sw htw hposw.2)
  rw [← hs1] at hp1pos hp1ent hp1s hp1st hw1st hw1pos hw1s
  have he1 : (((R (T + 1)).entry a).map Fin.val).getD 0 = ex := by
    rw [hp1ent]; simp only [Option.map_some, Option.getD_some]
    exact hyex _ _ _ hposp.1 rfl
  rw [hyx _ _ _ hposp.1 rfl] at hp1pos hp1st
  rw [hposw.1] at hw1st hw1pos
  have hP1f : P1.front = true := h1f.trans hfrp
  have hW1f : W1.front = true := g1f.trans hfrw
  by_cases hP1d : t₀ ≤ T + 1 ∧ x = u
  · -- the prober dies at `x`; the watcher stops in the round from `T + 2`
    rw [ite_eq_left hP1d] at hp1st
    have hyu : y ≠ u := fun e => hxney (hP1d.2.trans e.symm)
    rw [ite_eq_right (fun h' => hyu h'.2)] at hw1st
    obtain ⟨W2, hW2, hw2st, hw2pos, hw2s⟩ := fw_wait_rd G L u t₀ (T + 2) (R (T + 1)) b W1 hw1st
      hw1s (by omega) (by omega) hW1f (by omega) (Or.inl (by omega))
    rw [← hs2] at hw2st hw2pos hw2s
    rw [hw1pos, ite_eq_right (fun h' => hyu h'.2)] at hw2st
    rw [hw1pos] at hw2pos
    obtain ⟨g2id, g2t, g2f, g2p, -, -⟩ := hW2
    have hm2 := EmergingSyncChainBack.find_mate (R (T + 2)) (hid (T + 2)) b a hmate hab
    rw [hdst (T + 1) (T + 2) (by omega) a hp1st] at hm2
    simp only [reduceCtorEq, false_and, ite_false] at hm2
    have hW2p : W2.port = ei := by rw [g2p, g1p]
    obtain ⟨hD2, hw3pos, hw3st⟩ := fw2_none_rd G L u t₀ (T + 3) (R (T + 2)) b W2 hw2st hw2s
      (by omega) (by omega) (by omega) (g2f.trans hW1f) (by omega) (by omega) hm2
      (by rw [hw2pos, hW2p]; exact hei_lt)
    rw [← hs3] at hw3pos hw3st
    rw [hw2pos, ite_eq_right (fun h' => hyu h'.2)] at hw3st
    rw [hw2pos] at hw3pos
    have hB : (R (T + 3)).status b = .done [⟨ei, heiD⟩] := by
      rw [hw3st]; congr 3
    exact gone 1 3 _ (by omega) (by omega) hp1st hB (by rw [hw3pos, hfx, hP1d.2])
  rw [ite_eq_right hP1d] at hp1st
  by_cases hW1d : t₀ ≤ T + 1 ∧ y = u
  · -- the watcher dies at `y`; the prober returns there and dies at `T + 2`
    rw [ite_eq_left hW1d] at hw1st
    obtain ⟨P2, hD1, -, hp2pos, -, hp2st⟩ := fp1_rd G L u t₀ (T + 2) (R (T + 1)) a P1 hp1st hp1s
      (by omega) (by omega) hP1f (by omega) (by omega) ex he1 (by rw [hp1pos]; exact hex_lt)
    rw [← hs2] at hp2pos hp2st
    rw [hxy _ _ _ hp1pos rfl, ite_eq_left ⟨by omega, hW1d.2⟩] at hp2st
    exact both 2 1 (by omega) (by omega) hp2st hw1st
      ⟨hyT hW1d.2, Or.inl ⟨hW1d.2, fun _ => by omega⟩⟩
  rw [ite_eq_right hW1d] at hw1st
  -- round `T + 1`: the prober returns to `y`
  obtain ⟨P2, hD1, hP2, hp2pos, hp2s, hp2st⟩ := fp1_rd G L u t₀ (T + 2) (R (T + 1)) a P1 hp1st
    hp1s (by omega) (by omega) hP1f (by omega) (by omega) ex he1 (by rw [hp1pos]; exact hex_lt)
  obtain ⟨W2, hW2, hw2st, hw2pos, hw2s⟩ := fw_wait_rd G L u t₀ (T + 2) (R (T + 1)) b W1 hw1st
    hw1s (by omega) (by omega) hW1f (by omega) (Or.inl (by omega))
  rw [← hs2] at hp2pos hp2s hp2st hw2st hw2pos hw2s
  rw [hxy _ _ _ hp1pos rfl] at hp2pos hp2st
  rw [hw1pos] at hw2st hw2pos
  obtain ⟨h2id, h2t, h2f, h2p, h2n, h2b⟩ := hP2
  obtain ⟨g2id, g2t, g2f, g2p, g2n, g2b⟩ := hW2
  by_cases h2d : t₀ ≤ T + 2 ∧ y = u
  · rw [ite_eq_left h2d] at hp2st hw2st
    exact both 2 2 (by omega) (by omega) hp2st hw2st
      ⟨hyT h2d.2, Or.inl ⟨h2d.2, fun _ => by omega⟩⟩
  rw [ite_eq_right h2d] at hp2st hw2st
  -- round `T + 2`: the prober probes `z`, the watcher sees it before
  have hP2f : P2.front = true := h2f.trans hP1f
  have hW2f : W2.front = true := g2f.trans hW1f
  have hP2p : P2.port = ei := by rw [h2p, h1p]
  have hW2p : W2.port = ei := by rw [g2p, g1p]
  obtain ⟨P3, hD2, hP3, hp3pos, hp3ent, hp3s, hp3st⟩ := fp2_rd G L u t₀ (T + 3) (R (T + 2)) a P2
    hp2st hp2s (by omega) (by omega) hP2f (by omega) (by omega) pi
    (hpn P2 _ hP2p hp2pos (by omega) (by omega)) (by rw [hp2pos]; exact hpi_lt)
  have hm2 := EmergingSyncChainBack.find_mate (R (T + 2)) (hid (T + 2)) b a hmate hab
  rw [ite_eq_left ⟨hp2st, hp2pos.trans hw2pos.symm⟩] at hm2
  obtain ⟨W3, hW3, hw3st, hw3pos, hw3s⟩ := fw2_some_rd G L u t₀ (T + 3) (R (T + 2)) b W2 hw2st
    hw2s (by omega) (by omega) (by omega) hW2f (by omega) (by omega) _ hm2
  rw [← hs3] at hp3pos hp3ent hp3s hp3st hw3st hw3pos hw3s
  have he3 : (((R (T + 3)).entry a).map Fin.val).getD 0 = e2 := by
    rw [hp3ent]; simp only [Option.map_some, Option.getD_some]
    exact hyze _ _ _ hp2pos rfl
  rw [hyz _ _ _ hp2pos rfl] at hp3pos hp3st
  rw [hw2pos] at hw3st hw3pos
  obtain ⟨h3id, h3t, h3f, h3p, h3n, h3b⟩ := hP3
  obtain ⟨g3id, g3t, g3f, g3p, g3n, g3b⟩ := hW3
  have hP3f : P3.front = true := h3f.trans hP2f
  have hW3f : W3.front = true := g3f.trans hW2f
  by_cases h3w : t₀ ≤ T + 3 ∧ y = u
  · -- the watcher dies at `y`; the prober returns there and dies at `T + 4`
    rw [ite_eq_left h3w] at hw3st
    have hzu : ¬ (t₀ ≤ T + 3 ∧ z = u) := fun h' => hzney (h'.2.trans h3w.2.symm)
    rw [ite_eq_right hzu] at hp3st
    obtain ⟨P4, hD3, -, -, -, -, -, -, hp4pos, -, hp4st⟩ := fp3_rd G L u t₀ (T + 4) (R (T + 3)) a
      P3 hp3st hp3s (by omega) (by omega) hP3f (by omega) (by omega) e2 he3
      (by rw [hp3pos]; exact he2_lt)
    rw [← hs4] at hp4pos hp4st
    rw [hzy _ _ _ hp3pos rfl, ite_eq_left ⟨by omega, h3w.2⟩] at hp4st
    exact both 4 3 (by omega) (by omega) hp4st hw3st
      ⟨hyT h3w.2, Or.inl ⟨h3w.2, fun _ => by omega⟩⟩
  rw [ite_eq_right h3w] at hw3st
  have hW3p : W3.port = ei := by rw [g3p, hW2p]
  by_cases h3z : t₀ ≤ T + 3 ∧ z = u
  · -- the prober dies at `z`; the watcher stops in the round from `T + 4`
    rw [ite_eq_left h3z] at hp3st
    have hyu : y ≠ u := fun e => hzney (h3z.2.trans e.symm)
    obtain ⟨W4, hW4, hw4st, hw4pos, hw4s⟩ := fw_wait_rd G L u t₀ (T + 4) (R (T + 3)) b W3 hw3st
      hw3s (by omega) (by omega) hW3f (by omega) (Or.inr (by omega))
    rw [← hs4] at hw4st hw4pos hw4s
    rw [hw3pos, ite_eq_right (fun h' => hyu h'.2)] at hw4st
    rw [hw3pos] at hw4pos
    obtain ⟨g4id, g4t, g4f, g4p, -, -⟩ := hW4
    have hm4 := EmergingSyncChainBack.find_mate (R (T + 4)) (hid (T + 4)) b a hmate hab
    rw [hdst (T + 3) (T + 4) (by omega) a hp3st] at hm4
    simp only [reduceCtorEq, false_and, ite_false] at hm4
    have hW4p : W4.port = ei := by rw [g4p, hW3p]
    obtain ⟨hD4, hw5pos, hw5st⟩ := fw4_none_rd G L u t₀ (T + 5) (R (T + 4)) b W4 hw4st hw4s
      (by omega) (by omega) (by omega) (g4f.trans hW3f) (by omega) (by omega) hm4 pi
      (hpn W4 _ hW4p hw4pos (by omega) (by omega)) (by rw [hw4pos]; exact hpi_lt)
    rw [← hs5] at hw5pos hw5st
    rw [hw4pos, ite_eq_right (fun h' => hyu h'.2)] at hw5st
    rw [hw4pos] at hw5pos
    have hB : (R (T + 5)).status b = .done [⟨pi, hpiD⟩] := by
      rw [hw5st]
    exact gone 3 5 _ (by omega) (by omega) hp3st hB (by rw [hw5pos, hfz, h3z.2])
  rw [ite_eq_right h3z] at hp3st
  -- round `T + 3`: the prober learns `e_{i+1}` and returns to `y`
  obtain ⟨P4, hD3, h4id, h4t, h4f, h4p, h4n, h4b, hp4pos, hp4s, hp4st⟩ := fp3_rd G L u t₀ (T + 4)
    (R (T + 3)) a P3 hp3st hp3s (by omega) (by omega) hP3f (by omega) (by omega) e2 he3
    (by rw [hp3pos]; exact he2_lt)
  obtain ⟨W4, hW4, hw4st, hw4pos, hw4s⟩ := fw_wait_rd G L u t₀ (T + 4) (R (T + 3)) b W3 hw3st
    hw3s (by omega) (by omega) hW3f (by omega) (Or.inr (by omega))
  rw [← hs4] at hp4pos hp4s hp4st hw4st hw4pos hw4s
  rw [hzy _ _ _ hp3pos rfl] at hp4pos hp4st
  rw [hw3pos] at hw4st hw4pos
  obtain ⟨g4id, g4t, g4f, g4p, g4n, g4b⟩ := hW4
  by_cases h4d : t₀ ≤ T + 4 ∧ y = u
  · rw [ite_eq_left h4d] at hp4st hw4st
    exact both 4 4 (by omega) (by omega) hp4st hw4st
      ⟨hyT h4d.2, Or.inl ⟨h4d.2, fun _ => by omega⟩⟩
  rw [ite_eq_right h4d] at hp4st hw4st
  -- round `T + 4`: relocation (forward) or not (backward)
  have hP4f : P4.front = true := h4f.trans hP3f
  have hW4f : W4.front = true := g4f.trans hW3f
  have hP4p : P4.port = ei := by rw [h4p, h3p, hP2p]
  have hW4p : W4.port = ei := by rw [g4p, hW3p]
  have hP4n : P4.nport = e2 := h4n
  have hm4 := EmergingSyncChainBack.find_mate (R (T + 4)) (hid (T + 4)) b a hmate hab
  rw [ite_eq_left ⟨hp4st, hp4pos.trans hw4pos.symm⟩, hp4s, dec_enc] at hm4
  by_cases hfw : pi = ei
  · -- backward step: both stay at `y`, now in the back
    obtain ⟨P5, h5id, h5t, h5f, h5p, h5n, h5b, hp5st, hp5pos, hp5s⟩ := fp4b_rd G L u t₀ (T + 5)
      (R (T + 4)) a P4 hp4st hp4s (by omega) (by omega) hP4f (by omega) (by omega)
      (by rw [hpn P4 _ hP4p hp4pos (by omega) (by omega), hP4p]; exact hfw)
    obtain ⟨W5, g5id, g5t, g5f, g5p, g5b, hw5st, hw5pos, hw5s⟩ := fw4b_rd G L u t₀ (T + 5)
      (R (T + 4)) b W4 hw4st hw4s (by omega) (by omega) (by omega) hW4f (by omega) (by omega)
      _ hm4 (by rw [hpn W4 _ hW4p hw4pos (by omega) (by omega), hW4p]; exact hfw)
    rw [← hs5] at hp5st hp5pos hp5s hw5st hw5pos hw5s
    rw [hp4pos] at hp5st hp5pos
    rw [hw4pos] at hw5st hw5pos
    by_cases h5d : t₀ ≤ T + 5 ∧ y = u
    · rw [ite_eq_left h5d] at hp5st hw5st
      exact both 5 5 (by omega) (by omega) hp5st hw5st
        ⟨hyT h5d.2, Or.inl ⟨h5d.2, fun hne => absurd hfw hne⟩⟩
    rw [ite_eq_right h5d] at hp5st hw5st
    obtain ⟨P6, h6id, h6t, h6f, h6p, hp6st, hp6pos, hp6s⟩ := f5b_rd G L u t₀ (T + 6) (R (T + 5)) a
      P5 hp5st hp5s (by omega) (h5f.trans hP4f) (by omega) h5b
    obtain ⟨W6, g6id, g6t, g6f, g6p, hw6st, hw6pos, hw6s⟩ := f5b_rd G L u t₀ (T + 6) (R (T + 5)) b
      W5 hw5st hw5s (by omega) (g5f.trans hW4f) (by omega) g5b
    rw [← hs6] at hp6st hp6pos hp6s hw6st hw6pos hw6s
    rw [hp5pos] at hp6st hp6pos
    rw [hw5pos] at hw6st hw6pos
    by_cases h6d : t₀ ≤ T + 6 ∧ y = u
    · rw [ite_eq_left h6d] at hp6st hw6st
      exact both 6 6 (by omega) (by omega) hp6st hw6st
        ⟨hyT h6d.2, Or.inl ⟨h6d.2, fun hne => absurd hfw hne⟩⟩
    rw [ite_eq_right h6d] at hp6st hw6st
    have hdec : (!decide (pi = ei)) = false := by simp [hfw]
    rw [hdec]
    refine ⟨Or.inl ⟨⟨hp6st, P6, hp6s, by omega, by rw [hT2]; omega, h6f, ?_⟩,
      ⟨hw6st, W6, hw6s, by omega, by rw [hT2]; omega, g6f, ?_⟩⟩, ?_⟩
    · simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
      exact ⟨hp6pos, by rw [h6p, h5p, hP4p]; exact hfw.symm⟩
    · simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
      exact ⟨hw6pos, by rw [g6p, g5p, hW4p]; exact hfw.symm⟩
    · intro hd; rw [hp6st] at hd; cases hd
  · -- forward step: both relocate to `z`
    obtain ⟨P5, hD4, h5id, h5t, h5f, h5p, h5n, h5b, hp5pos, hp5s, hp5st⟩ := fp4f_rd G L u t₀
      (T + 5) (R (T + 4)) a P4 hp4st hp4s (by omega) (by omega) hP4f (by omega) (by omega) pi
      (hpn P4 _ hP4p hp4pos (by omega) (by omega)) (by rw [hP4p]; exact hfw)
      (by rw [hp4pos]; exact hpi_lt)
    obtain ⟨W5, hD4', g5id, g5t, g5f, g5p, g5n, g5b, hw5pos, hw5s, hw5st⟩ := fw4f_rd G L u t₀
      (T + 5) (R (T + 4)) b W4 hw4st hw4s (by omega) (by omega) (by omega) hW4f (by omega)
      (by omega) _ hm4 pi (hpn W4 _ hW4p hw4pos (by omega) (by omega)) (by rw [hW4p]; exact hfw)
      (by rw [hw4pos]; exact hpi_lt)
    rw [← hs5] at hp5pos hp5s hp5st hw5pos hw5s hw5st
    rw [hyz _ _ _ hp4pos rfl] at hp5pos hp5st
    rw [hyz _ _ _ hw4pos rfl] at hw5pos hw5st
    have hz3 : z = u → T + 3 < t₀ := fun e => by
      by_contra hc; exact h3z ⟨by omega, e⟩
    by_cases h5d : t₀ ≤ T + 5 ∧ z = u
    · rw [ite_eq_left h5d] at hp5st hw5st
      exact both 5 5 (by omega) (by omega) hp5st hw5st
        ⟨by have := hz3 h5d.2; omega, Or.inr ⟨h5d.2, hfw, by have := hz3 h5d.2; omega⟩⟩
    rw [ite_eq_right h5d] at hp5st hw5st
    obtain ⟨P6, h6id, h6t, h6f, h6p, hp6st, hp6pos, hp6s⟩ := f5f_rd G L u t₀ (T + 6) (R (T + 5)) a
      P5 hp5st hp5s (by omega) (h5f.trans hP4f) (by omega) h5b
    obtain ⟨W6, g6id, g6t, g6f, g6p, hw6st, hw6pos, hw6s⟩ := f5f_rd G L u t₀ (T + 6) (R (T + 5)) b
      W5 hw5st hw5s (by omega) (g5f.trans hW4f) (by omega) g5b
    rw [← hs6] at hp6st hp6pos hp6s hw6st hw6pos hw6s
    rw [hp5pos] at hp6st hp6pos
    rw [hw5pos] at hw6st hw6pos
    by_cases h6d : t₀ ≤ T + 6 ∧ z = u
    · rw [ite_eq_left h6d] at hp6st hw6st
      exact both 6 6 (by omega) (by omega) hp6st hw6st
        ⟨by have := hz3 h6d.2; omega, Or.inr ⟨h6d.2, hfw, by have := hz3 h6d.2; omega⟩⟩
    rw [ite_eq_right h6d] at hp6st hw6st
    have hdec : (!decide (pi = ei)) = true := by simp [hfw]
    rw [hdec]
    refine ⟨Or.inl ⟨⟨hp6st, P6, hp6s, by omega, by rw [hT2]; omega, h6f, ?_⟩,
      ⟨hw6st, W6, hw6s, by omega, by rw [hT2]; omega, g6f, ?_⟩⟩, ?_⟩
    · simp only [ite_true, show j + 1 + 1 ≠ 1 by omega, ite_false]
      exact ⟨hp6pos, by rw [h6p, h5n, hP4n]⟩
    · simp only [ite_true, show j + 1 + 1 ≠ 1 by omega, ite_false]
      exact ⟨hw6pos, by rw [g6p, g5n, hP4n]⟩
    · intro hd; rw [hp6st] at hd; cases hd

end MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainFront
