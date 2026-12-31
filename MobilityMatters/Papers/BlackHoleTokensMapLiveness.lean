module

public import MobilityMatters.Papers.BlackHoleTokensMapProto
public import MobilityMatters.Papers.BlackHoleTokensMapPhaseMoves
public import MobilityMatters.Papers.BlackHoleTokensMapHistLen

@[expose] public section

/-!
# Liveness of the constant-token protocol (hub task 452, piece 4b)

[Flocchini2012PingPong] §4 Theorems 3-4, on [Dobrev2006Searching] §5.  Against every fair
schedule, on a simple 2-connected graph with the black hole `b ≠ h`, the execution of
`BlackHoleTokensMapProto.proto` reaches an instant at which every agent is dead or terminated.
Route: the invariant of piece 4a (`BlackHoleTokensMapInvDesign.InvD`, along every execution by
`BlackHoleTokensMapInvDesign.invD_run`) and a lexicographic measure of one agent: the number of
events it has not adopted (at most `2 log₂ n + 3` are adopted, `BlackHoleTokensMapHistLen.hist_len_le`),
then `2 (6 rho + rk) + (1 in transit)`, where `rho` bounds the moves left in the current phase
(`BlackHoleTokensMapPhaseMoves.rho`, `res_plan`) and `rk` orders the modes.  Every action of an agent
at a node adopts an event, moves, or goes to a later mode (`pg_plan`): the nodes of a route or a
detour are adjacent, so every intended move is made, and a chaser never waits at the end of the
other route (`chase_lt`), because the black hole lies on that route and the chaser is not ahead of
the other agent's marker.  The protocol, the invariant and the measure are our own, not the papers'
(tokens are stackable, see `BlackHoleTokensMapProto`).

| source | Lean | status |
|---|---|---|
| a chaser does not reach the end of the other route | `chase_lt` | PROVED, for our own program |
| every action makes progress | `pg_plan`, `step_progress` | PROVED, for our own program |
| one agent ends | `agent_ends` | PROVED, for our own program |
| every agent ends dead or terminated | `liveness` | PROVED, for our own program |
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapLiveness

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleTokensMapProto

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}

/-! ### Every action makes progress -/

/-- The modes in the reverse order of a phase. -/
def rk {W : Type} (s : St W) : ℕ :=
  match s.mode with
  | .start => 5
  | .fetch => 4
  | .walk => 3
  | .tail => 2
  | .recyc => 1
  | .chase => 0

/-- **Progress of an action**: an event is adopted, or the agent moves, or its mode advances. -/
def Pg {W : Type} (s : St W) (r : St W × Action D) : Prop :=
  s.hist.length < r.1.hist.length ∨ ((∃ p, r.2 = .go p) ∧ rk r.1 = rk s) ∨ rk r.1 < rk s

/-- A move to an adjacent node is made. -/
lemma pg_goto {G : PortGraph V D} {s t : St V} {y : V} (hm : t.mode = s.mode)
    (hc : t.cur = s.cur) (ha : Adj G s.cur y) : Pg s (goto G t y) := by
  obtain ⟨q, hq⟩ := BlackHoleMapLogMoves.portTo_some (hc.symm ▸ ha : Adj G t.cur y)
  simp only [goto, hq]
  exact Or.inr (Or.inl ⟨⟨q, rfl⟩, by simp only [rk, hm]⟩)

/-- An adoption lengthens the history. -/
lemma pg_begin (G : PortGraph V D) (h : V) {s : St V} (t : St V) {H' : List (Fin 2 × ℕ)}
    (fp : Option (List V)) (hl : s.hist.length < H'.length) : Pg s (begin G h t H' fp) := by
  left
  unfold begin
  split_ifs
  · exact hl
  · rcases fp with _ | p <;> simpa using hl

lemma pg_readAdopt (G : PortGraph V D) (h : V) {s t : St V} (hh : t.hist = s.hist) (oc : ℕ)
    (fp : Option (List V)) : Pg s (readAdopt G h t oc fp) := by
  unfold readAdopt
  dsimp only
  apply pg_begin
  split_ifs <;> simp [hh]

/-- Adjacent positions of a route. -/
lemma route_adj {G : PortGraph V D} {h : V} {X Pt : Finset V} {s0 : V} {r : List V}
    (hR : BlackHoleMapLogMoves.RouteOK G h X Pt s0 r) {c : V} {x y : ℕ} (hc : c = r.getD x h)
    (hxy : y = x + 1 ∨ x = y + 1) (hx : x < r.length) (hy : y < r.length) :
    Adj G c (r.getD y h) := by
  subst hc
  rcases hxy with rfl | rfl
  · exact hR.adj x hy
  · exact BlackHoleMapLogMoves.adj_symm (hR.adj y hx)

lemma pg_walk {G : PortGraph V D} {h b : V} {s : St V} (hm : s.mode = .walk)
    (hW : BlackHoleTokensMapInvDesign.WalkOK G h b s.id s) {X Pt : Finset V} {s0 : V}
    (hR : BlackHoleMapLogMoves.RouteOK G h X Pt s0 ((phs G h s.hist).route s.id)) (oc : ℕ) :
    Pg s (walkAct G h s oc) := by
  unfold walkAct
  dsimp only
  split
  · split_ifs
    · exact pg_readAdopt G h rfl oc none
    · right; right; simp [rk, hm]
  · rename_i j hn
    have hj := (BlackHoleTokensMapPhaseMoves.nextNew_spec h hn).2.1
    have haj := (BlackHoleTokensMapPhaseMoves.nextNew_spec h hn).1
    have c0 := fun h0 => (hW.s0 h0).2.1
    have l0 := fun h0 => (hW.s0 h0).2.2.2 j hn
    have c1 := fun h0 => (hW.s1 h0 j hn).2
    have c2 := fun h0 => (hW.s2 h0 j hn).2.2
    have c3 := fun h0 => (hW.s3 h0 j hn).2.2
    have h3 := hW.stg
    simp only [BlackHoleTokensMapInvDesign.rt] at c0 c1 c2 c3
    have em2 := (fr_setM2 h s (code s.hist.length)).1
    have epd := (fr_promote_dropM1 h s).1
    split_ifs with h0 h01 h02 h1 h2 h21 h22 h23 h31
    · exact pg_readAdopt G h rfl oc none
    · exact pg_goto rfl rfl (route_adj hR (c0 h0) (by omega) (by omega) (by omega))
    · have := l0 h0
      exact pg_goto rfl rfl (route_adj hR (c0 h0) (by omega) (by omega) (by omega))
    · exact pg_goto (by simp) em2 (route_adj hR (c1 h1) (by omega) (by omega) (by omega))
    · have := (c2 h2).1
      exact pg_goto rfl rfl (route_adj hR (c2 h2).2 (by omega) (by omega) (by omega))
    · exact pg_readAdopt G h rfl oc _
    · have := (c2 h2).1
      exact pg_goto (by simp) epd (route_adj hR (c2 h2).2 (by omega) (by omega) (by omega))
    · have := (c2 h2).1
      exact pg_goto (by simp) epd (route_adj hR (c2 h2).2 (by omega) (by omega) (by omega))
    · have := c3 (by omega)
      exact pg_goto rfl rfl (route_adj hR this.2 (by omega) (by omega) (by omega))
    · have := c3 (by omega)
      exact pg_goto rfl rfl (route_adj hR this.2 (by omega) (by omega) (by omega))

lemma pg_detour {G : PortGraph V D} {h b : V} {s : St V}
    (hD : BlackHoleTokensMapInvDesign.DetOK G h b s) (atEnd fin : St V → St V)
    (hc : (atEnd s).cur = s.cur) (hm : (atEnd s).mode = s.mode) (hf : rk (fin s) < rk s) :
    Pg s (detourAct G h s atEnd fin) := by
  have h1 := hD.len
  have h2 := hD.off
  have hback : 0 < s.off → Adj G s.cur (s.dpath.getD (s.off - 1) h) := by
    intro h0
    have := hD.adj (s.off - 1) (by omega)
    rw [Nat.sub_add_cancel h0, ← hD.cur] at this
    exact BlackHoleMapLogMoves.adj_symm this
  unfold detourAct
  split_ifs with h0 h01 h02
  · refine pg_goto rfl rfl ?_
    have := hD.adj s.off h01
    rwa [← hD.cur] at this
  · exact pg_goto hm hc (hback (by omega))
  · exact pg_goto rfl rfl (hback h02)
  · exact Or.inr (Or.inr hf)

lemma pg_tail {G : PortGraph V D} {h : V} {s : St V} (hm : s.mode = .tail) {X Pt : Finset V}
    {s0 : V} (hR : BlackHoleMapLogMoves.RouteOK G h X Pt s0 ((phs G h s.hist).route s.id))
    (hc : s.cur = ((phs G h s.hist).route s.id).getD s.a h) (oc : ℕ) :
    Pg s (tailAct G h s oc) := by
  unfold tailAct
  split_ifs with h1
  · exact pg_goto rfl rfl (route_adj hR hc (by omega) (by omega) h1)
  · unfold preChase
    split
    · right; right; simp [rk, hm]
    · split_ifs
      · unfold postChain
        exact pg_begin G h _ none (by simp)
      all_goals (right; right; simp [rk, hm])

lemma pg_chase {G : PortGraph V D} {h : V} {s : St V} {X Pt : Finset V} {s0 : V}
    (hR : BlackHoleMapLogMoves.RouteOK G h X Pt s0
      ((phs G h s.hist).route (BlackHoleRingTwoAgents.oth s.id)))
    (hc : s.cur = ((phs G h s.hist).route (BlackHoleRingTwoAgents.oth s.id)).getD s.a h)
    (hl : s.a + 1 < ((phs G h s.hist).route (BlackHoleRingTwoAgents.oth s.id)).length) (oc : ℕ) :
    Pg s (chaseAct G h s oc) := by
  have hmv : Pg s (goto G { s with a := s.a + 1 }
      (((phs G h s.hist).route (BlackHoleRingTwoAgents.oth s.id)).getD (s.a + 1) h)) :=
    pg_goto rfl rfl (route_adj hR hc (by omega) (by omega) hl)
  unfold chaseAct
  dsimp only
  rw [ite_eq_left hl]
  split
  · split_ifs
    · unfold postNew
      exact pg_begin G h _ none (by simp)
    · exact hmv
  · exact hmv

lemma pg_start (G : PortGraph V D) (h : V) {s : St V} (hm : s.mode = .start) (oc : ℕ) :
    Pg s (startAct G h s oc) := by
  unfold startAct
  split_ifs
  · exact pg_readAdopt G h (by simp) oc none
  · right; right; simp [rk, hm]

/-- The phase of the history of an agent that has not terminated is well formed. -/
lemma phase_ok {G : PortGraph V D} {h b : V} {HG : List (Fin 2 × ℕ)}
    {c : Config V (St V) ℕ D 2} (hI : BlackHoleTokensMapInvDesign.InvH G h b HG c) (i : Fin 2)
    (hnd : ¬ BlackHoleTokensMapInvDesign.IsDone (c.status i)) :
    BlackHoleTokensMapPhases.PDOKw G h (phs G h (c.state i).hist) ∧
      b ∈ (phs G h (c.state i).hist).U := by
  have hOK := (BlackHoleTokensMapInvDesign.phInvT_prefix hI.ph (hI.ag i).pre _ le_rfl).1
  rw [BlackHoleTokensMapInvDesign.pkT_length] at hOK
  exact ⟨hOK.ok ((hI.ag i).live hnd).big, hOK.bU⟩

/-- **A chaser is never at the end of the other route**: the black hole lies on that route, and
the nodes up to the other agent's marker, which the chaser has not passed, are not the black hole. -/
lemma chase_lt {G : PortGraph V D} {h b : V} {HG : List (Fin 2 × ℕ)}
    {c : Config V (St V) ℕ D 2} (hI : BlackHoleTokensMapInvDesign.InvH G h b HG c) (i : Fin 2)
    (hnd : ¬ BlackHoleTokensMapInvDesign.IsDone (c.status i)) (hm : (c.state i).mode = .chase) :
    (c.state i).a + 1 <
      ((phs G h (c.state i).hist).route (BlackHoleRingTwoAgents.oth i)).length := by
  obtain ⟨hP, hbU⟩ := phase_ok hI i hnd
  have hA := hI.ag i
  have hL := hA.live hnd
  have hs := hA.full hnd (Or.inr (Or.inr hm))
  have hw := hA.both hnd (Or.inr hm)
  have hbeh := hA.behind hnd hm
  have hfar := (hL.far (Or.inr (Or.inr hm))).1
  have hbig := hL.big
  have hwn : ¬ BlackHoleTokensMapInvDesign.IsDone (c.status (BlackHoleRingTwoAgents.oth i)) := by
    intro hd
    have := ((hI.ag (BlackHoleRingTwoAgents.oth i)).done hd).2
    rw [hs] at hbig
    omega
  have hLw := (hI.ag (BlackHoleRingTwoAgents.oth i)).live hwn
  have hbp : b ∈ (phs G h (c.state i).hist).part (BlackHoleRingTwoAgents.oth i) := by
    have h01 : b ∈ (phs G h (c.state i).hist).part 0 ∨ b ∈ (phs G h (c.state i).hist).part 1 := by
      simpa [BlackHoleMapLogMoves.PD.U] using hbU
    unfold BlackHoleTokensMapInvDesign.pt at hfar
    rcases BlackHoleRingTwoAgents.fin2_cases 0 i with h0 | h0 <;>
      rcases BlackHoleRingTwoAgents.fin2_cases 1 i with h1 | h1
    · rw [← h0] at h1; exact absurd h1 (by decide)
    · rcases h01 with hh | hh
      · rw [h0] at hh; exact absurd hh hfar
      · rwa [h1] at hh
    · rcases h01 with hh | hh
      · rwa [h0] at hh
      · rw [h1] at hh; exact absurd hh hfar
    · rw [← h0] at h1; exact absurd h1 (by decide)
  have hR := hP.route (BlackHoleRingTwoAgents.oth i)
  obtain ⟨t, ht, htb⟩ := hR.cover b hbp
  by_contra hcon
  have htm : t ≤ BlackHoleTokensMapInvDesign.mk G h (BlackHoleRingTwoAgents.oth i)
      (c.state (BlackHoleRingTwoAgents.oth i)) := by omega
  by_cases hwm : (c.state (BlackHoleRingTwoAgents.oth i)).mode = .walk
  · have := (hLw.walk hwm).safe t htm
    unfold BlackHoleTokensMapInvDesign.rt at this
    rw [hw, ← hs] at this
    exact this htb
  · have h0 : t = 0 := by
      simp only [BlackHoleTokensMapInvDesign.mk, hwm, ite_false] at htm
      omega
    rw [h0, hR.first] at htb
    exact Finset.disjoint_left.mp hP.dEU (htb ▸ hP.hs) hbU

/-- **Every action of an agent at a node makes progress.** -/
lemma pg_plan {G : PortGraph V D} {h b : V} {HG : List (Fin 2 × ℕ)}
    {c : Config V (St V) ℕ D 2} (hI : BlackHoleTokensMapInvDesign.InvH G h b HG c) (i : Fin 2)
    (hnd : ¬ BlackHoleTokensMapInvDesign.IsDone (c.status i)) (oc : ℕ) :
    Pg (c.state i) (plan G h (c.state i) oc) := by
  obtain ⟨hP, -⟩ := phase_ok hI i hnd
  have hL := (hI.ag i).live hnd
  have hid := (hI.ag i).id
  have hlt := chase_lt hI i hnd
  generalize c.state i = s at *
  subst hid
  unfold plan
  split
  · rename_i hm; exact pg_start G h hm oc
  · rename_i hm; exact pg_walk hm (hL.walk hm) (hP.route s.id) oc
  · rename_i hm
    exact pg_detour (hL.det (Or.inl hm)) _ _ (fr_dropM2 h s).1 (by simp) (by simp [rk, hm])
  · rename_i hm; exact pg_tail hm (hP.route s.id) (hL.tail hm).2 oc
  · rename_i hm
    exact pg_detour (hL.det (Or.inr hm)) _ _ (fr_dropBat h s).1 (by simp) (by simp [rk, hm])
  · rename_i hm
    exact pg_chase (hP.route _) (hL.chase hm).2.2 (hlt hm) oc

/-! ### The measure along the execution -/

/-- The agent is dead or has terminated. -/
def Ended (st : Status D) : Prop := st = .dead ∨ ∃ out, st = .done out

/-- One in transit. -/
def bit (st : Status D) : ℕ :=
  match st with
  | .transit _ => 1
  | _ => 0

lemma bit_le (st : Status D) : bit st ≤ 1 := by cases st <;> simp [bit]

/-- **The measure inside a phase.** -/
noncomputable def ms (G : PortGraph V D) (h : V) (s : St V) (st : Status D) : ℕ :=
  2 * (6 * BlackHoleTokensMapPhaseMoves.rho G h s + rk s) + bit st

lemma rk_le {W : Type} (s : St W) : rk s ≤ 5 := by
  unfold rk; split <;> omega

/-- The invariant of piece 4a along every execution. -/
lemma invD_all (G : PortGraph V D) (h b : V) (hG : NoLoops G) (h2 : TwoConnected G)
    (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (t : ℕ) :
    BlackHoleTokensMapInvDesign.InvD G h b (run (net G) b h (proto G h) σ t) :=
  BlackHoleTokensMapInvDesign.invD_run hG h2 hb
    { first := BlackHoleTokensMapInvDesign.walkerFirst hG h2
      start := BlackHoleTokensMapStepRead.stepStart hG h2
      walk0 := BlackHoleTokensMapStepRead.stepWalk0 hG h2
      walk1 := BlackHoleTokensMapStepMove.stepWalk1
      walk2 := BlackHoleTokensMapStepRead.stepWalk2 hG h2
      walk3 := BlackHoleTokensMapStepMove.stepWalk3
      fetch := BlackHoleTokensMapStepMove.stepFetch
      tail := BlackHoleTokensMapStepPost.stepTail hG h2
      recyc := BlackHoleTokensMapStepMove.stepRecyc
      chase := BlackHoleTokensMapStepPost.stepChase hG h2 } σ t

/-- **An instant of an agent that has not ended**: it ends, adopts an event, or lowers the measure
of its phase. -/
lemma step_progress {G : PortGraph V D} {h b : V} {c : Config V (St V) ℕ D 2}
    (hI : BlackHoleTokensMapInvDesign.InvD G h b c) (i : Fin 2) (hn : ¬ Ended (c.status i)) :
    Ended ((step (net G) b (proto G h) c (i, true)).status i) ∨
    (c.state i).hist.length < ((step (net G) b (proto G h) c (i, true)).state i).hist.length ∨
    (((step (net G) b (proto G h) c (i, true)).state i).hist = (c.state i).hist ∧
      ms G h ((step (net G) b (proto G h) c (i, true)).state i)
        ((step (net G) b (proto G h) c (i, true)).status i) < ms G h (c.state i) (c.status i)) := by
  obtain ⟨HG, hI⟩ := hI
  have hnd : ¬ BlackHoleTokensMapInvDesign.IsDone (c.status i) := fun hd => hn (Or.inr hd)
  cases hs : c.status i with
  | here =>
    right
    have hJ := BlackHoleTokensMapPhaseMoves.jh_of G h (c.state i).hist
      (Or.inr ((hI.ag i).live hnd).big)
    set r := plan G h (c.state i) (c.board (c.pos i) - own h (c.state i) (c.state i).cur) with hr
    have hst : (step (net G) b (proto G h) c (i, true)).state i = r.1 := by
      rw [step_here (net G) b (proto G h) c i hs]
      simp [actStep, proto, BlackHoleTokensMapProto.actF, viewOf, hr]
    rw [hst]
    have hres := BlackHoleTokensMapPhaseMoves.res_plan G h (c.state i) hJ
      (c.board (c.pos i) - own h (c.state i) (c.state i).cur)
    have hpg := pg_plan hI i hnd (c.board (c.pos i) - own h (c.state i) (c.state i).cur)
    rw [← hr] at hres hpg
    rcases hres with ⟨hh, hrho⟩ | ⟨hlen, -⟩
    · right
      refine ⟨hh, ?_⟩
      have hb1 := bit_le ((step (net G) b (proto G h) c (i, true)).status i)
      unfold ms
      rcases hpg with hl | ⟨⟨p, hp⟩, hk⟩ | hk
      · rw [hh] at hl; exact absurd hl (lt_irrefl _)
      · rw [hp] at hrho
        simp only [BlackHoleTokensMapPhaseMoves.mv] at hrho
        omega
      · omega
    · exact Or.inl hlen
  | transit p =>
    rw [step_transit (net G) b (proto G h) c i p hs]
    unfold arriveStep
    split_ifs
    · left; left; simp
    · right; right
      refine ⟨rfl, ?_⟩
      simp [ms, bit]
  | dead => exact absurd (Or.inl hs) hn
  | done o => exact absurd (Or.inr ⟨o, hs⟩) hn

/-- Before its next instant nothing changes for an agent. -/
lemma next_instant (G : PortGraph V D) (h b : V) {σ : ℕ → Fin 2 × Bool} (hσ : Fair σ) (i : Fin 2)
    (t : ℕ) : ∃ t', t ≤ t' ∧ σ t' = (i, true) ∧
      (run (net G) b h (proto G h) σ t').state i = (run (net G) b h (proto G h) σ t).state i ∧
      (run (net G) b h (proto G h) σ t').status i =
        (run (net G) b h (proto G h) σ t).status i := by
  classical
  have hex := hσ i t
  obtain ⟨h1, h3⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  refine ⟨Nat.find hex, h1, h3, ?_⟩
  have key : ∀ m, t ≤ m → m ≤ Nat.find hex →
      (run (net G) b h (proto G h) σ m).state i = (run (net G) b h (proto G h) σ t).state i ∧
      (run (net G) b h (proto G h) σ m).status i =
        (run (net G) b h (proto G h) σ t).status i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, rfl⟩
    | succ m hm ih =>
      intro hle
      have hne : σ m ≠ (i, true) := fun hh => hmin m (by omega) ⟨hm, hh⟩
      obtain ⟨e1, e2⟩ := ih (by omega)
      change (step (net G) b (proto G h) (run (net G) b h (proto G h) σ m) (σ m)).state i = _ ∧
        (step (net G) b (proto G h) (run (net G) b h (proto G h) σ m) (σ m)).status i = _
      rcases hσm : σ m with ⟨j, x⟩
      cases x with
      | false => rw [step_false]; exact ⟨e1, e2⟩
      | true =>
        have hij : i ≠ j := by rintro rfl; exact hne hσm
        have ho := step_other (net G) b (proto G h) (run (net G) b h (proto G h) σ m) (j, true) i hij
        exact ⟨ho.2.2.2.trans e1, ho.2.1.trans e2⟩
  exact key _ h1 le_rfl

/-- **Every agent ends.** -/
lemma agent_ends (G : PortGraph V D) (h b : V) (hG : NoLoops G) (h2 : TwoConnected G)
    (hb : b ≠ h) {σ : ℕ → Fin 2 × Bool} (hσ : Fair σ) (i : Fin 2) :
    ∃ T, Ended ((run (net G) b h (proto G h) σ T).status i) := by
  have key : ∀ k n t, 2 * Nat.log2 (Fintype.card V) + 3 -
        ((run (net G) b h (proto G h) σ t).state i).hist.length = k →
      ms G h ((run (net G) b h (proto G h) σ t).state i)
        ((run (net G) b h (proto G h) σ t).status i) = n →
      ∃ T, Ended ((run (net G) b h (proto G h) σ T).status i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro t hk hn
        by_cases hE : Ended ((run (net G) b h (proto G h) σ t).status i)
        · exact ⟨t, hE⟩
        obtain ⟨t', -, hσt, e1, e2⟩ := next_instant G h b hσ i t
        have hp := step_progress (invD_all G h b hG h2 hb σ t') i (by rwa [e2])
        have hrun : step (net G) b (proto G h) (run (net G) b h (proto G h) σ t') (i, true) =
            run (net G) b h (proto G h) σ (t' + 1) := by rw [← hσt]; rfl
        rw [hrun, e1, e2] at hp
        have hcap := BlackHoleTokensMapHistLen.hist_len_le G h b hG h2 hb σ (t' + 1) i
        rcases hp with hd | hl | ⟨hh, hl⟩
        · exact ⟨_, hd⟩
        · exact ihk _ (by omega) _ (t' + 1) rfl rfl
        · exact ihn _ (by omega) (t' + 1) (by rw [hh]; exact hk) rfl
  exact key _ _ 0 rfl rfl

/-- **Liveness**: against a fair schedule, some instant has every agent dead or terminated. -/
theorem liveness (G : PortGraph V D) (h b : V) (hG : NoLoops G) (h2 : TwoConnected G)
    (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (hσ : Fair σ) :
    ∃ T, ∀ i, (run (net G) b h (proto G h) σ T).status i = .dead ∨
      ∃ out, (run (net G) b h (proto G h) σ T).status i = .done out := by
  obtain ⟨T0, h0⟩ := agent_ends G h b hG h2 hb hσ 0
  obtain ⟨T1, h1⟩ := agent_ends G h b hG h2 hb hσ 1
  have hstay : ∀ t t', t ≤ t' → ∀ i, Ended ((run (net G) b h (proto G h) σ t).status i) →
      Ended ((run (net G) b h (proto G h) σ t').status i) := by
    intro t t' htt i hT
    rcases hT with hd | ⟨o, ho⟩
    · exact Or.inl (dead_stable (net G) b (proto G h) h σ htt i hd)
    · exact Or.inr ⟨o, (done_stable (net G) b (proto G h) h σ htt i o ho).1⟩
  refine ⟨max T0 T1, fun i => ?_⟩
  fin_cases i
  · exact hstay _ _ (le_max_left _ _) 0 h0
  · exact hstay _ _ (le_max_right _ _) 1 h1

end MobilityMatters.Papers.BlackHoleTokensMapLiveness
