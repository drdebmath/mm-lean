module

public import MobilityMatters.Papers.BlackHoleTokensMapProto
public import MobilityMatters.Papers.BlackHoleTokensMapSafetyInv
public import MobilityMatters.Papers.BlackHoleTokensMapDiscipline

@[expose] public section

/-!
# Safety of the constant-token protocol (hub task 452, piece 4a)

[Flocchini2012PingPong] §4 Theorems 3-4, on [Dobrev2006Searching] §5.  Along every execution of
`BlackHoleTokensMapProto.proto` on a simple 2-connected graph with the black hole `b ≠ h` (any
schedule, fair or not), some agent is alive, and every agent that has terminated reports a port
path from its node to `b`.  Route: the analogue of `BlackHoleMapLogMoves.InvH` over the phases
`BlackHoleTokensMapPhases.pdT` (invariant `PhInvT`, `phInvT_snoc`): a walker (leapfrog stages,
markers `#1`/`#2` with the code of its phase, persistent frontier), a chaser (checkpoint
induction: a checkpoint without the current-code marker is confirmed), a lagging agent (an
unread batch of the other agent at its marker node; at most two such events, chain rule B2; the
read receipt by recoding, rule RB of the condition-(1) note of 4 Dec 2026), the token layout
(`board = own 0 + own 1`, decoding `oT`, `oS`, `oG` exact), all preserved by every step.

That invariant is `BlackHoleTokensMapSafetyInv.safety_inv` (hub task 2837: some agent alive, every
history satisfies `PhInvT`), proved there from `BlackHoleTokensMapInvDesign.InvD`.  The invariant,
the program with its token codes and the repaired phases are our own, not the papers'; the
deviations from the papers are listed in `BlackHoleTokensMapProto`.  This file derives `safety` from it: every stopping action
comes from `begin` with at most one unexplored node, keeps the agent's node and reports
`portPath` to `tgt` (`plan_ok`); terminated agents keep that record (`outInv_run`, with the layout
invariant `BlackHoleTokensMapDiscipline.inv_run` for `cur = pos`); `b` unexplored makes `tgt = b`
(`tgt_eq`), and 2-connectivity gives a port path (`portPath_ok`).

| source | Lean | status |
|---|---|---|
| some agent survives; every history satisfies the phase invariant | `BlackHoleTokensMapSafetyInv.safety_inv` | PROVED there (hub task 2837), for our own program |
| a stop reports the port path to the target of its phase | `plan_ok`, `outInv_run` | PROVED |
| the reported path is correct; target is `b` | `portPath_ok`, `tgt_eq` | PROVED |
| some agent survives; every output reaches `b` | `safety` | PROVED, for our own program (from `safety_inv`) |
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapSafety

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleTokensMapProto

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}

/-- A port list extended by one existing port. -/
lemma follow_snoc {W : Type} {N : Net W D} : ∀ (x : W) (l : List (Fin D)) (p : Fin D) (y : W),
    follow N x l = some y → p.val < N.degree y → follow N x (l ++ [p]) = some (N.nbr y p)
  | x, [], p, y, h1, hp => by
      simp only [follow, Option.some.injEq] at h1
      subst h1
      simp [follow, hp]
  | x, q :: qs, p, y, h1, hp => by
      simp only [follow] at h1
      split_ifs at h1 with hq
      simp only [List.cons_append, follow, hq, ite_true]
      exact follow_snoc _ qs p y h1 hp

/-- A 2-connected graph is connected by port paths. -/
lemma exists_path {G : PortGraph V D} (h2 : TwoConnected G) (x y : V) :
    ∃ l, follow (net G) x l = some y := by
  obtain ⟨z, hzx, hzy⟩ : ∃ z, z ≠ x ∧ z ≠ y := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset V) ⊆ insert x {y} := fun z _ => by
      by_cases hz : z = x
      · simp [hz]
      · simp [hcon z hz]
    have h3 := Finset.card_insert_le x ({y} : Finset V)
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_singleton, Finset.card_univ] at *
    have := h2.1
    omega
  have hr := h2.2 z x y (Ne.symm hzx) (Ne.symm hzy)
  clear hzy
  induction hr with
  | refl => exact ⟨[], rfl⟩
  | tail _ hbc ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨-, -, p, hp, hpc⟩ := hbc
    exact ⟨l ++ [p], (follow_snoc x l p _ hl hp).trans (by rw [← hpc]; rfl)⟩

open Classical in
/-- The reported port path is correct. -/
lemma portPath_ok {G : PortGraph V D} (h2 : TwoConnected G) (x y : V) :
    follow (net G) x (portPath G x y) = some y := by
  have hp := exists_path h2 x y
  unfold portPath
  rw [dite_eq_left hp]
  exact Classical.choose_spec hp

/-- With `b` the only unexplored node, the reported node is `b`. -/
lemma tgt_eq (G : PortGraph V D) (h b : V) (H : List (Fin 2 × ℕ)) (hb : b ∈ (phs G h H).U)
    (hc : (phs G h H).U.card ≤ 1) : tgt h (phs G h H) = b := by
  have hne : (phs G h H).U.Nonempty := ⟨b, hb⟩
  unfold tgt
  rw [dite_eq_left hne]
  exact Finset.card_le_one.mp hc _ hne.choose_spec _ hb

/-- A stopping action keeps the node and reports the port path to the target of the phase. -/
def StopOK (G : PortGraph V D) (h : V) (s : St V) (r : St V × Action D) : Prop :=
  ∀ out, r.2 = .stop out → r.1.cur = s.cur ∧
    out = portPath G s.cur (tgt h (phs G h r.1.hist)) ∧ (phs G h r.1.hist).U.card ≤ 1

lemma stopOK_of {G : PortGraph V D} {h : V} {s s' : St V} {r : St V × Action D}
    (hc : s'.cur = s.cur) (H : StopOK G h s' r) : StopOK G h s r := by
  intro out ho
  obtain ⟨k1, k2, k3⟩ := H out ho
  refine ⟨k1.trans hc, ?_, k3⟩
  rw [← hc]
  exact k2

lemma stopOK_wait (G : PortGraph V D) (h : V) (s t : St V) : StopOK G h s (t, .wait) := by
  intro out ho
  simp at ho

lemma begin_ok (G : PortGraph V D) (h : V) (s : St V) (H' : List (Fin 2 × ℕ))
    (fp : Option (List V)) : StopOK G h s (begin G h s H' fp) := by
  intro out ho
  unfold begin at ho ⊢
  split_ifs at ho ⊢ with hc
  · simp only [Action.stop.injEq] at ho
    exact ⟨rfl, ho.symm, hc⟩
  · rcases fp with _ | p <;> simp at ho

lemma goto_ok (G : PortGraph V D) (h : V) (s t : St V) (y : V) : StopOK G h s (goto G t y) := by
  intro out ho
  unfold goto at ho
  split at ho <;> simp at ho

lemma cur_setM1 {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM1 s c).cur = s.cur := by
  unfold setM1; split_ifs <;> rfl
lemma cur_setBat {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setBat s c).cur = s.cur := by
  unfold setBat; split_ifs <;> rfl
lemma cur_putS {W : Type} [DecidableEq W] (h : W) (s : St W) : (putS h s).cur = s.cur := by
  unfold putS; split_ifs <;> rfl

lemma readAdopt_ok (G : PortGraph V D) (h : V) (s : St V) (oc : ℕ) (fp : Option (List V)) :
    StopOK G h s (readAdopt G h s oc fp) :=
  stopOK_of rfl (begin_ok G h _ _ _)

lemma postNew_ok (G : PortGraph V D) (h : V) (s : St V) (e : Fin 2 × ℕ) :
    StopOK G h s (postNew G h s e) :=
  stopOK_of (cur_setBat s _) (begin_ok G h _ _ _)

lemma postChain_ok (G : PortGraph V D) (h : V) (s : St V) (e : Fin 2 × ℕ) :
    StopOK G h s (postChain G h s e) :=
  stopOK_of (cur_setBat s _) (begin_ok G h _ _ _)

lemma detour_ok (G : PortGraph V D) (h : V) (s : St V) (atEnd fin : St V → St V) :
    StopOK G h s (detourAct G h s atEnd fin) := by
  unfold detourAct
  split_ifs
  · exact goto_ok G h _ _ _
  · exact goto_ok G h _ _ _
  · exact goto_ok G h _ _ _
  · exact stopOK_wait G h _ _

lemma walk_ok (G : PortGraph V D) (h : V) (s : St V) (oc : ℕ) :
    StopOK G h s (walkAct G h s oc) := by
  unfold walkAct
  dsimp only
  split <;> split_ifs <;>
    first
    | exact readAdopt_ok G h _ _ _
    | exact goto_ok G h _ _ _
    | exact stopOK_wait G h _ _

lemma preChase_ok (G : PortGraph V D) (h : V) (s : St V) (oc : ℕ) :
    StopOK G h s (preChase G h s oc) := by
  unfold preChase
  split <;> (try split_ifs) <;>
    first
    | exact postChain_ok G h _ _
    | exact stopOK_wait G h _ _

lemma tail_ok (G : PortGraph V D) (h : V) (s : St V) (oc : ℕ) :
    StopOK G h s (tailAct G h s oc) := by
  unfold tailAct
  split_ifs
  · exact goto_ok G h _ _ _
  · exact preChase_ok G h _ _

lemma chase_ok (G : PortGraph V D) (h : V) (s : St V) (oc : ℕ) :
    StopOK G h s (chaseAct G h s oc) := by
  unfold chaseAct
  dsimp only
  split <;> (try split_ifs) <;>
    first
    | exact postNew_ok G h _ _
    | exact goto_ok G h _ _ _
    | exact stopOK_wait G h _ _

lemma start_ok (G : PortGraph V D) (h : V) (s : St V) (oc : ℕ) :
    StopOK G h s (startAct G h s oc) := by
  unfold startAct
  split_ifs
  · exact stopOK_of ((cur_setM1 _ _).trans (cur_putS h s)) (readAdopt_ok G h _ _ _)
  · exact stopOK_wait G h _ _

lemma plan_ok (G : PortGraph V D) (h : V) (s : St V) (oc : ℕ) : StopOK G h s (plan G h s oc) := by
  unfold plan
  split
  · exact start_ok G h s oc
  · exact walk_ok G h s oc
  · exact detour_ok G h s _ _
  · exact tail_ok G h s oc
  · exact detour_ok G h s _ _
  · exact chase_ok G h s oc

/-- Terminated agents: their node, their output, and a phase with at most one unexplored node. -/
def OutInv (G : PortGraph V D) (h : V) (c : Config V (St V) ℕ D 2) : Prop :=
  ∀ i out, c.status i = .done out → c.pos i = (c.state i).cur ∧
    out = portPath G (c.state i).cur (tgt h (phs G h (c.state i).hist)) ∧
    (phs G h (c.state i).hist).U.card ≤ 1

lemma afterAct_done {W : Type} {N : Net W D} {x : W} {a : Action D} {out : List (Fin D)}
    (ha : afterAct N x a = .done out) : a = .stop out := by
  cases a with
  | wait => simp [afterAct] at ha
  | go p => simp only [afterAct] at ha; split_ifs at ha
  | stop o => simp only [afterAct, Status.done.injEq] at ha; rw [ha]

lemma outInv_step (G : PortGraph V D) (h b : V) (c : Config V (St V) ℕ D 2)
    (hI : MobilityMatters.Papers.BlackHoleTokensMapDiscipline.Inv G h c) (hO : OutInv G h c)
    (e : Fin 2 × Bool) : OutInv G h (step (net G) b (proto G h) c e) := by
  intro i out ho
  obtain ⟨j, bb⟩ := e
  unfold step at ho ⊢
  by_cases hbb : bb = true
  · subst hbb
    simp only [ite_true] at ho ⊢
    revert ho
    cases hs : c.status j with
    | here =>
      intro ho; dsimp only at ho ⊢
      by_cases hij : i = j
      · subst hij
        have hcur : (c.state i).cur = c.pos i := hI.2.1 i hs
        simp only [actStep, Function.update_self] at ho ⊢
        have hst := afterAct_done ho
        obtain ⟨k1, k2, k3⟩ := plan_ok G h (c.state i)
          (c.board (c.pos i) - own h (c.state i) (c.state i).cur) out hst
        refine ⟨?_, ?_, k3⟩
        · show c.pos i = (plan G h (c.state i)
            (c.board (c.pos i) - own h (c.state i) (c.state i).cur)).1.cur
          rw [k1, hcur]
        · show out = portPath G (plan G h (c.state i)
            (c.board (c.pos i) - own h (c.state i) (c.state i).cur)).1.cur _
          rw [k1]
          exact k2
      · simp only [actStep, Function.update_of_ne hij] at ho ⊢
        exact hO i out ho
    | transit p =>
      intro ho; dsimp only at ho ⊢
      unfold arriveStep at ho ⊢
      by_cases hij : i = j
      · subst hij
        split_ifs at ho ⊢ <;> simp at ho
      · split_ifs at ho ⊢ <;> simp only [Function.update_of_ne hij] at ho ⊢ <;> exact hO i out ho
    | dead => intro ho; dsimp only at ho ⊢; exact hO i out ho
    | done o => intro ho; dsimp only at ho ⊢; exact hO i out ho
  · simp only [hbb] at ho ⊢
    exact hO i out ho

lemma outInv_run (G : PortGraph V D) (h b : V) (σ : ℕ → Fin 2 × Bool) :
    ∀ t, OutInv G h (run (net G) b h (proto G h) σ t)
  | 0 => by
    intro i out ho
    simp [run, init] at ho
  | t + 1 => outInv_step G h b _
      (MobilityMatters.Papers.BlackHoleTokensMapDiscipline.inv_run G h b σ t)
      (outInv_run G h b σ t) (σ t)

/-- **Safety**: at every instant some agent is alive, and every terminated agent's output leads
from its node to the black hole. -/
theorem safety (G : PortGraph V D) (h b : V) (hG : NoLoops G) (h2 : TwoConnected G)
    (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (t : ℕ) :
    (∃ i, Alive (run (net G) b h (proto G h) σ t) i) ∧
    ∀ i out, (run (net G) b h (proto G h) σ t).status i = .done out →
      follow (net G) ((run (net G) b h (proto G h) σ t).pos i) out = some b := by
  obtain ⟨hA, hP⟩ := BlackHoleTokensMapSafetyInv.safety_inv G h b hG h2 hb σ t
  refine ⟨hA, fun i out ho => ?_⟩
  obtain ⟨hpos, hout, hcard⟩ := outInv_run G h b σ t i out ho
  have hbU : b ∈ (phs G h ((run (net G) b h (proto G h) σ t).state i).hist).U := by
    have := (hP i _ le_rfl).1.bU
    simpa [MobilityMatters.Papers.BlackHoleTokensMapPhases.PkT, phs] using this
  rw [hpos, hout, tgt_eq G h b _ hbU hcard]
  exact portPath_ok h2 _ _

end MobilityMatters.Papers.BlackHoleTokensMapSafety
