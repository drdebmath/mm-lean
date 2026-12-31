module

public import MobilityMatters.Papers.BlackHoleEmerging

@[expose] public section

/-!
# Visibility of terminated agents in synchronous black-hole search

Hub task #804 (finding E8 of #172).

Bonnet2026Searching §2, p. 18:3 gives agents the states of their co-located mates; a
destroyed agent disappears (p. 18:4). Finding E8 (#172) is that the older view
filters out terminated agents too. Here terminated agents remain visible. The
round mechanics, including freezing terminated agents, and the all-survivor
explicit goal are those of the existing Lean models. A terminated agent stays
frozen even if a black hole later appears at its node.

| Source | Lean declaration | Status |
| --- | --- | --- |
| Bonnet2026Searching §2, pp. 18:3–4 (E8) | `sviewT`, `erunT` | DEFINED (visibility) |
| E8 comparison | `separating_execution`, `srunT_eq_of_no_done`, `erunT_eq_of_no_done`, `srunT_one` | PROVED |
| E8 comparison | `erunT_flagged`, `esolvesT_flagged` | PROVED |
| `onDeath` is irrelevant; transfer at the default round | `brunT_agree`, `esolvesT_onDeath_iff`, `esolvesT_flagged_default` | PROVED |
| Bonnet2026Searching Theorem 1, p. 18:7 | `two_agents_fail_emerging_T` | PROVED (Lean's all-survivor explicit goal, safe home, rings of size at least 4) |

The paper also rules out implicit termination. This module establishes the explicit
lower bound with the richer view. The size-four case comes from the existing Lean proof. The
paper's argument assumes size at least five. The generated emerging-ring-sync lower bound and
optimal-agent rows currently certify protocols blind to terminated mates. The
one-agent sync-map lower bound has the same runs under either view. The flagged
simulation transfers existing explicit emerging upper bounds at the protocol level, at
the default round: the `onDeath` hook changes only private states of destroyed agents,
so positions, statuses, entries and boards do not depend on it (`brunT_agree`), and
`esolvesT_flagged_default` gives `ESolves P → ESolvesT (flaggedProtocol P)`.
-/

namespace MobilityMatters.Assemble.BlackHole.TerminatedVisibility

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Papers.BlackHoleSyncModel
open MobilityMatters.Papers.BlackHoleEmerging

variable {V : Type*} [DecidableEq V] {S W : Type*} {D k : ℕ}

/-- Other co-located agents that have not been destroyed, in identifier order. -/
def mateIdsT (c : SConfig V S W D k) (i : Fin k) : List (Fin k) :=
  (List.finRange k).filter (fun j => decide (j ≠ i ∧ c.status j ≠ .dead ∧ c.pos j = c.pos i))

/-- The synchronous view with terminated mates visible. -/
def sviewT (N : Net V D) (c : SConfig V S W D k) (i : Fin k) : SView W S D :=
  ⟨N.degree (c.pos i), c.board (c.pos i), c.entry i, (mateIdsT c i).map c.state⟩

def resT (N : Net V D) (P : SProtocol S W D) (c : SConfig V S W D k)
    (i : Fin k) : S × W × Action D :=
  P.act (c.state i) (sviewT N c i)

def moveOfT (N : Net V D) (b : V) (P : SProtocol S W D) (c : SConfig V S W D k)
    (i : Fin k) : V × Option (Fin D) × SStatus D :=
  if c.status i = .here then afterS N b (c.pos i) (c.entry i) (resT N P c i).2.2
  else (c.pos i, c.entry i, c.status i)

/-- Synchronous round for an initial black hole, with the richer view. -/
def roundT (N : Net V D) (b : V) (P : SProtocol S W D) (c : SConfig V S W D k) :
    SConfig V S W D k where
  pos i := (moveOfT N b P c i).1
  entry i := (moveOfT N b P c i).2.1
  status i := (moveOfT N b P c i).2.2
  state i := if c.status i = .here then (resT N P c i).1 else c.state i
  board x := match (writers c x).getLast? with
    | none => c.board x
    | some i => (resT N P c i).2.1

/-- Synchronous execution for an initial black hole, with the richer view. -/
def srunT (N : Net V D) (b h : V) (P : SProtocol S W D) : ℕ → SConfig V S W D k
  | 0 => init P h
  | t + 1 => roundT N b P (srunT N b h P t)

def pmoveT (N : Net V D) (P : SProtocol S W D) (c : SConfig V S W D k)
    (i : Fin k) : V × Option (Fin D) × SStatus D :=
  if c.status i = .here then afterN N (c.pos i) (c.entry i) (resT N P c i).2.2
  else (c.pos i, c.entry i, c.status i)

/-- Emerging-black-hole round with the richer view. The optional update acts only
on the private state of a destroyed agent, which is never seen or used again.
It lets the flagged simulation clear the flag if destruction overrides a stop. -/
def eroundT (N : Net V D) (B : Option V) (P : SProtocol S W D) (c : SConfig V S W D k)
    (onDeath : S → S := id) : SConfig V S W D k where
  pos i := (pmoveT N P c i).1
  entry i := (pmoveT N P c i).2.1
  status i := if c.status i = .here ∧ B = some (pmoveT N P c i).1 then .dead
    else (pmoveT N P c i).2.2
  state i := if c.status i = .here then
    if B = some (pmoveT N P c i).1 then onDeath (resT N P c i).1 else (resT N P c i).1
    else c.state i
  board x := match (writers c x).getLast? with
    | none => c.board x
    | some i => (resT N P c i).2.1

/-- The execution whose black hole in the round ending at time `t` is `H t`. -/
def brunT (N : Net V D) (H : ℕ → Option V) (h : V) (P : SProtocol S W D)
    (t : ℕ) (onDeath : S → S := id) : SConfig V S W D k :=
  match t with
  | 0 => init P h
  | t + 1 => eroundT N (H (t + 1)) P (brunT N H h P t onDeath) onDeath

/-- Execution with the black hole appearing at `u` in round `t₀`. -/
def erunT (N : Net V D) (u : V) (t₀ : ℕ) (h : V) (P : SProtocol S W D)
    (t : ℕ) (onDeath : S → S := id) : SConfig V S W D k :=
  brunT N (hole u t₀) h P t onDeath

/-- The existing explicit all-survivor goal with the richer view. -/
def ESolvesT (G : PortGraph V D) (h : V) (P : SProtocol S W D) (k : ℕ)
    (onDeath : S → S := id) : Prop :=
  0 < k ∧ ∀ u t₀, (u = h → 1 ≤ t₀) →
    ∃ T, SSolved (net G) u (erunT (k := k) (net G) u t₀ h P T onDeath)

/-- The same goal with a safe home base. -/
def ESolvesSafeT (G : PortGraph V D) (h : V) (P : SProtocol S W D) (k : ℕ) : Prop :=
  0 < k ∧ ∀ u t₀, u ≠ h → ∃ T, SSolved (net G) u (erunT (k := k) (net G) u t₀ h P T)

def twoNodes : Net (Fin 2) 1 :=
  ⟨fun _ => 1, fun x _ => if x = 0 then 1 else 0, fun _ _ => 0⟩

def separatingProtocol : SProtocol ℕ Unit 1 where
  init := id
  board0 := ()
  act i v := (i, (), if i = 0 ∨ v.mates.isEmpty = true then .stop [] else .wait)

/-- Agent 0 stops in the first round. In the next round only the old view causes
agent 1 to stop. Both rounds take place on the safe node. -/
theorem separating_execution :
    (srun (k := 2) twoNodes 1 0 separatingProtocol 2).status 1 = .done [] ∧
    (srunT (k := 2) twoNodes 1 0 separatingProtocol 2).status 1 = .here := by
  decide

omit [DecidableEq V] in
private lemma config_eq {c c' : SConfig V S W D k}
    (hp : c.pos = c'.pos) (hs : c.status = c'.status) (he : c.entry = c'.entry)
    (hm : c.state = c'.state) (hb : c.board = c'.board) : c = c' := by
  cases c
  cases c'
  simp_all

private lemma sviewT_eq (N : Net V D) (c : SConfig V S W D k) (i : Fin k)
    (active : ∀ j, j ≠ i → c.status j ≠ .dead → c.status j = .here) :
    sviewT N c i = sview N c i := by
  have hIds : mateIdsT c i = mateIds c i := by
    unfold mateIdsT mateIds
    apply congrArg ((List.finRange k).filter)
    funext j
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · exact fun ⟨hne, halive, hp⟩ => ⟨hne, active j hne halive, hp⟩
    · exact fun ⟨hne, hh, hp⟩ => ⟨hne, by simp [hh], hp⟩
  simp [sviewT, sview, hIds]

private lemma here_of_writer {c : SConfig V S W D k} {x : V} {i : Fin k}
    (hi : (writers c x).getLast? = some i) : c.status i = .here := by
  have hm := List.mem_of_getLast? hi
  simp only [writers, List.mem_filter, decide_eq_true_eq] at hm
  exact hm.2.1

private lemma roundT_eq (N : Net V D) (b : V) (P : SProtocol S W D) (c : SConfig V S W D k)
    (hv : ∀ i, c.status i = .here → sviewT N c i = sview N c i) : roundT N b P c =
      Papers.BlackHoleSyncModel.round N b P c := by
  have hr (i) (hi : c.status i = .here) : resT N P c i = res N P c i := by
    simp [resT, res, hv i hi]
  have hm : moveOfT N b P c = moveOf N b P c := by
    funext i
    by_cases hi : c.status i = .here <;> simp [moveOfT, moveOf, hi, hr i]
  apply config_eq <;> try rfl
  · simp only [roundT, Papers.BlackHoleSyncModel.round, hm]
  · simp only [roundT, Papers.BlackHoleSyncModel.round, hm]
  · simp only [roundT, Papers.BlackHoleSyncModel.round, hm]
  · funext i
    by_cases hi : c.status i = .here <;> simp [roundT, Papers.BlackHoleSyncModel.round, hi, hr i]
  · funext x
    simp only [roundT, Papers.BlackHoleSyncModel.round]
    cases hi : (writers c x).getLast? with
    | none => rfl
    | some i => exact congrArg (fun r => r.2.1) (hr i (here_of_writer hi))

private lemma eroundT_eq (N : Net V D) (B : Option V) (P : SProtocol S W D)
    (c : SConfig V S W D k) (hv : ∀ i, c.status i = .here → sviewT N c i = sview N c i) :
    eroundT N B P c = eround N B P c := by
  have hr (i) (hi : c.status i = .here) : resT N P c i = res N P c i := by
    simp [resT, res, hv i hi]
  have hm : pmoveT N P c = pmove N P c := by
    funext i
    by_cases hi : c.status i = .here <;> simp [pmoveT, pmove, hi, hr i]
  apply config_eq
  · simp only [eroundT, eround, hm]
  · simp only [eroundT, eround, hm]
  · simp only [eroundT, eround, hm]
  · funext i
    by_cases hi : c.status i = .here <;> simp [eroundT, eround, hi, hr i]
  · funext x
    simp only [eroundT, eround]
    cases hi : (writers c x).getLast? with
    | none => rfl
    | some i => exact congrArg (fun r => r.2.1) (hr i (here_of_writer hi))

omit [DecidableEq V] in
private lemma active_of_no_done (c : SConfig V S W D k)
    (h : ∀ i out, c.status i ≠ .done out) (j : Fin k) (hj : c.status j ≠ .dead) :
    c.status j = .here := by
  cases hs : c.status j with
  | here => rfl
  | dead => exact (hj hs).elim
  | done out => exact (h j out hs).elim

/-- Agreement through time `T` when there is no terminated agent before `T`. -/
theorem srunT_eq_of_no_done (N : Net V D) (b h : V) (P : SProtocol S W D) {T : ℕ}
    (hd : ∀ t < T, ∀ i : Fin k, ∀ out, (srun N b h P t).status i ≠ .done out) :
    ∀ t ≤ T, srunT (k := k) N b h P t = srun N b h P t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [srunT, srun, ih (by omega)]
    exact roundT_eq N b P _ fun i _ => sviewT_eq N _ i fun j _ hj =>
      active_of_no_done _ (hd t (by omega)) j hj

/-- The corresponding agreement for an eventually-emerging black hole. -/
theorem erunT_eq_of_no_done (N : Net V D) (u : V) (t₀ : ℕ) (h : V) (P : SProtocol S W D)
    {T : ℕ} (hd : ∀ t < T, ∀ i : Fin k, ∀ out, (erun N u t₀ h P t).status i ≠ .done out) :
    ∀ t ≤ T, erunT (k := k) N u t₀ h P t = erun N u t₀ h P t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    simp only [erunT, erun, brunT, brun] at ih ⊢
    rw [ih (by omega)]
    exact eroundT_eq N _ P _ fun i _ => sviewT_eq N _ i fun j _ hj =>
      active_of_no_done _ (hd t (by omega)) j hj

/-- A one-agent team has no mates under either visibility rule. -/
theorem srunT_one (N : Net V D) (b h : V) (P : SProtocol S W D) (t : ℕ) :
    srunT (k := 1) N b h P t = srun N b h P t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [srunT, srun, ih]
    exact roundT_eq N b P _ fun i _ => sviewT_eq N _ i fun j hji _ =>
      (hji (Subsingleton.elim j i)).elim

def isDone : SStatus D → Bool
  | .done _ => true
  | _ => false

def stops : Action D → Bool
  | .stop _ => true
  | _ => false

/-- Attach the termination flag prescribed by the current status of each agent. -/
def addFlags (c : SConfig V S W D k) : SConfig V (S × Bool) W D k where
  pos := c.pos
  status := c.status
  entry := c.entry
  state i := (c.state i, isDone (c.status i))
  board := c.board

/-- Simulate the old view by discarding flagged mates, leaving their order unchanged. -/
def flaggedProtocol (P : SProtocol S W D) : SProtocol (S × Bool) W D where
  init i := (P.init i, false)
  board0 := P.board0
  act s v :=
    let r := P.act s.1 ⟨v.deg, v.board, v.entry, v.mates.filterMap
      (fun m => if m.2 then none else some m.1)⟩
    ((r.1, stops r.2.2), r.2)

/-- Clear the flag on the private state of a destroyed agent. -/
def clearFlag (s : S × Bool) : S × Bool := (s.1, false)

private lemma filtered_mates (c : SConfig V S W D k) (i : Fin k) :
    ((mateIdsT (addFlags c) i).map (addFlags c).state).filterMap
        (fun m => if m.2 then none else some m.1) = (mateIds c i).map c.state := by
  unfold mateIdsT mateIds
  generalize List.finRange k = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases hji : j = i
    · simpa [hji] using ih
    by_cases hp : c.pos j = c.pos i
    · cases hs : c.status j <;> simp_all [addFlags, isDone]
    · simpa [addFlags, hp] using ih

private lemma flagged_res (N : Net V D) (P : SProtocol S W D) (c : SConfig V S W D k)
    (i : Fin k) :
    resT N (flaggedProtocol P) (addFlags c) i =
      (((res N P c i).1, stops (res N P c i).2.2), (res N P c i).2) := by
  simp only [resT, flaggedProtocol, sviewT, filtered_mates, res, sview]
  rfl

private lemma eroundT_flagged (N : Net V D) (B : Option V) (P : SProtocol S W D)
    (c : SConfig V S W D k) :
    eroundT N B (flaggedProtocol P) (addFlags c) clearFlag = addFlags (eround N B P c) := by
  have hm : pmoveT N (flaggedProtocol P) (addFlags c) = pmove N P c := by
    funext i
    simp only [pmoveT, pmove, flagged_res]
    rfl
  apply config_eq
  · simp only [eroundT, hm]
    rfl
  · simp only [eroundT, hm]
    rfl
  · simp only [eroundT, hm]
    rfl
  · funext i
    simp only [eroundT, hm, flagged_res]
    simp only [addFlags, eround]
    by_cases hi : c.status i = .here
    · by_cases hb : B = some (pmove N P c i).1
      · simp [hi, hb, clearFlag, isDone]
      · simp only [hi, hb, true_and, ↓reduceIte]
        rw [show (pmove N P c i).2.2 = (afterN N (c.pos i) (c.entry i) (res N P c i).2.2).2.2
          by simp [pmove, hi]]
        cases (res N P c i).2.2 with
        | wait => rfl
        | stop out => rfl
        | go p => simp only [afterN, stops]; split <;> rfl
    · simp [hi, pmove]
  · simp only [eroundT, flagged_res]
    rfl

private lemma brunT_flagged (N : Net V D) (H : ℕ → Option V) (h : V) (P : SProtocol S W D)
    (t : ℕ) :
    brunT (k := k) N H h (flaggedProtocol P) t clearFlag = addFlags (brun N H h P t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [brunT, brun, ih, eroundT_flagged]

/-- The flagged run has exactly the old positions, statuses, entries and boards.
Each state pairs the old state with a flag true exactly for status `done`, including
when the black hole overrides an attempted stop. -/
theorem erunT_flagged (N : Net V D) (u : V) (t₀ : ℕ) (h : V) (P : SProtocol S W D) (t : ℕ) :
    erunT (k := k) N u t₀ h (flaggedProtocol P) t clearFlag = addFlags (erun N u t₀ h P t) :=
  brunT_flagged N (hole u t₀) h P t

/-- Forgetting the termination flag recovers every configuration of the old execution. -/
theorem erunT_flagged_projection (N : Net V D) (u : V) (t₀ : ℕ) (h : V)
    (P : SProtocol S W D) (t : ℕ) :
    let c := erunT (k := k) N u t₀ h (flaggedProtocol P) t clearFlag
    SConfig.mk c.pos c.status c.entry (fun i => (c.state i).1) c.board = erun N u t₀ h P t := by
  dsimp only
  rw [erunT_flagged]
  cases erun (k := k) N u t₀ h P t
  rfl

theorem esolvesT_flagged {G : PortGraph V D} {h : V} {P : SProtocol S W D} {k : ℕ}
    (hP : ESolves G h P k) : ESolvesT G h (flaggedProtocol P) k clearFlag := by
  refine ⟨hP.1, fun u t₀ hu => ?_⟩
  obtain ⟨T, hT⟩ := hP.2 u t₀ hu
  exact ⟨T, by rw [erunT_flagged]; exact hT⟩

omit [DecidableEq V] in
/-- Two configurations that agree except on the private states of destroyed agents. -/
def AgreeAlive (c c' : SConfig V S W D k) : Prop :=
  c.pos = c'.pos ∧ c.status = c'.status ∧ c.entry = c'.entry ∧ c.board = c'.board ∧
    ∀ i, c.status i ≠ .dead → c.state i = c'.state i

private lemma resT_agree (N : Net V D) (P : SProtocol S W D) {c c' : SConfig V S W D k}
    (hc : AgreeAlive c c') (i : Fin k) (hi : c.status i ≠ .dead) :
    resT N P c i = resT N P c' i := by
  obtain ⟨hp, hs, he, hb, hm⟩ := hc
  have hids : mateIdsT c i = mateIdsT c' i := by simp only [mateIdsT, hp, hs]
  have hmates : (mateIdsT c i).map c.state = (mateIdsT c' i).map c'.state := by
    rw [← hids]
    apply List.map_congr_left
    intro j hj
    simp only [mateIdsT, List.mem_filter, decide_eq_true_eq] at hj
    exact hm j hj.2.2.1
  unfold resT sviewT
  rw [hm i hi, hmates, hp, he, hb]

private lemma pmoveT_agree (N : Net V D) (P : SProtocol S W D) {c c' : SConfig V S W D k}
    (hc : AgreeAlive c c') : pmoveT N P c = pmoveT N P c' := by
  funext i
  have hs := hc.2.1
  unfold pmoveT
  by_cases hi : c.status i = .here
  · have hi' : c'.status i = .here := by rw [← hs]; exact hi
    simp only [hi, hi', ↓reduceIte, resT_agree N P hc i (by simp [hi]), hc.1, hc.2.2.1]
  · have hi' : ¬ c'.status i = .here := by rw [← hs]; exact hi
    simp only [hi', ↓reduceIte, hc.1, hc.2.2.1, hs]

private lemma eroundT_agree (N : Net V D) (B : Option V) (P : SProtocol S W D)
    {c c' : SConfig V S W D k} (hc : AgreeAlive c c') (f g : S → S) :
    AgreeAlive (eroundT N B P c f) (eroundT N B P c' g) := by
  have hm := pmoveT_agree N P hc
  have hs := hc.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i; simp only [eroundT, hm]
  · funext i; simp only [eroundT, hm, hs]
  · funext i; simp only [eroundT, hm]
  · funext x
    simp only [eroundT]
    have hw : writers c x = writers c' x := by simp only [writers, hs, hc.1]
    rw [hw]
    cases hi : (writers c' x).getLast? with
    | none => exact congrFun hc.2.2.2.1 x
    | some i =>
      have hh := here_of_writer hi
      exact congrArg (fun r => r.2.1) (resT_agree N P hc i (by rw [hs, hh]; simp))
  · intro i hi
    by_cases hh : c.status i = .here
    · have hh' : c'.status i = .here := by rw [← hs]; exact hh
      have hB : ¬ B = some (pmoveT N P c i).1 := fun hB => hi (by simp [eroundT, hh, hB])
      have hB' : ¬ B = some (pmoveT N P c' i).1 := by rw [← hm]; exact hB
      simp only [eroundT, hh, hh', hB, hB', ↓reduceIte, resT_agree N P hc i (by simp [hh])]
    · have hh' : ¬ c'.status i = .here := by rw [← hs]; exact hh
      simp only [eroundT, hh, hh', ↓reduceIte]
      apply hc.2.2.2.2 i
      simpa [eroundT, hh, pmoveT] using hi

/-- **The `onDeath` hook is irrelevant**: runs with two hooks agree on positions,
statuses, entries and boards, and on the states of agents not destroyed. -/
theorem brunT_agree (N : Net V D) (H : ℕ → Option V) (h : V) (P : SProtocol S W D)
    (f g : S → S) (t : ℕ) :
    AgreeAlive (brunT (k := k) N H h P t f) (brunT N H h P t g) := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ t ih => exact eroundT_agree N _ P ih f g

omit [DecidableEq V] in
private lemma ssolved_agree (N : Net V D) (b : V) {c c' : SConfig V S W D k}
    (hc : AgreeAlive c c') : SSolved N b c ↔ SSolved N b c' := by
  simp only [SSolved, hc.1, hc.2.1]

/-- The explicit goal does not depend on the `onDeath` hook. -/
theorem esolvesT_onDeath_iff {G : PortGraph V D} {h : V} {P : SProtocol S W D} {k : ℕ}
    (f : S → S) : ESolvesT G h P k f ↔ ESolvesT G h P k := by
  unfold ESolvesT erunT
  exact and_congr_right fun _ => forall_congr' fun u => forall_congr' fun t₀ =>
    imp_congr_right fun _ => exists_congr fun T =>
      ssolved_agree _ _ (brunT_agree _ _ _ _ f id T)

/-- **Ruling (2) at the default round**: every solver under the old view gives, through
its flagged protocol, a solver under the richer view with the default round. -/
theorem esolvesT_flagged_default {G : PortGraph V D} {h : V} {P : SProtocol S W D} {k : ℕ}
    (hP : ESolves G h P k) : ESolvesT G h (flaggedProtocol P) k :=
  (esolvesT_onDeath_iff clearFlag).1 (esolvesT_flagged hP)

private lemma brunT_not_here (N : Net V D) (H : ℕ → Option V) (h : V) (P : SProtocol S W D)
    (i : Fin k) {t T : ℕ} (ht : t ≤ T) (hi : (brunT N H h P t).status i ≠ .here) :
    (brunT N H h P T).status i = (brunT N H h P t).status i ∧
    (brunT N H h P T).pos i = (brunT N H h P t).pos i := by
  induction T, ht using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ T _ ih =>
    have hT := ih.1 ▸ hi
    simpa [brunT, eroundT, pmoveT, hT] using ih

private lemma brunT_solved_stable (N : Net V D) (H : ℕ → Option V) (h u : V)
    (P : SProtocol S W D) {t T : ℕ} (ht : t ≤ T) (hs : SSolved N u (brunT (k := k) N H h P t)) :
    SSolved N u (brunT (k := k) N H h P T) := by
  have frozen (i : Fin k) : (brunT N H h P t).status i ≠ .here := by
    intro he
    obtain ⟨out, ho, _⟩ := hs.2 i (by simp [he])
    simp [he] at ho
  have stable (i : Fin k) := brunT_not_here N H h P i ht (frozen i)
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨i, hi⟩ := hs.1
    exact ⟨i, by rwa [(stable i).1]⟩
  · rw [(stable i).1] at hi ⊢
    rw [(stable i).2]
    exact hs.2 i hi

private lemma brunT_eq_prefix (N : Net V D) (H H' : ℕ → Option V) (h : V) (P : SProtocol S W D)
    (t : ℕ) (heq : ∀ s, 0 < s → s ≤ t → H s = H' s) :
    brunT (k := k) N H h P t = brunT N H' h P t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [brunT, brunT, heq (t + 1) (by omega) (by omega),
      ih (fun s hs ht => heq s hs (by omega))]

private lemma no_done_without_hole {G : PortGraph V D} {h : V} {P : SProtocol S W D}
    (solves : ESolvesSafeT G h P k) {u v : V} (hu : u ≠ h) (hv : v ≠ h) (huv : u ≠ v)
    (t : ℕ) (i : Fin k) (out : List (Fin D)) :
    (brunT (net G) (fun _ => none) h P t).status i ≠ .done out := by
  intro hd
  have reports (b : V) (hb : b ≠ h) :
      follow (net G) ((brunT (net G) (fun _ => none) h P t).pos i) out = some b := by
    obtain ⟨T, hT⟩ := solves.2 b (t + 1) hb
    have ht : brunT (k := k) (net G) (hole b (t + 1)) h P t =
        brunT (net G) (fun _ => none) h P t :=
      brunT_eq_prefix _ _ _ _ _ _ (fun s _ hst => by simp [hole, show ¬ t + 1 ≤ s by omega])
    have hdone : (brunT (net G) (hole b (t + 1)) h P t).status i = .done out := by
      rwa [ht]
    have hstable := brunT_not_here (net G) (hole b (t + 1)) h P i
      (Nat.le_max_left t T) (by simp [hdone])
    have hsol := brunT_solved_stable (net G) (hole b (t + 1)) h b P (Nat.le_max_right t T) hT
    have hdone' := hstable.1.trans hdone
    obtain ⟨out', he, hf⟩ := hsol.2 i (by simp [hdone'])
    have he' : out' = out := SStatus.done.inj (he.symm.trans hdone')
    simpa only [he', hstable.2, ht] using hf
  exact huv (Option.some.inj ((reports u hu).symm.trans (reports v hv)))

private lemma eroundT_none_of_alive (N : Net V D) (B : Option V) (P : SProtocol S W D)
    (c : SConfig V S W D k) (ha : ∀ i, (eroundT N B P c).status i ≠ .dead) :
    eroundT N B P c = eroundT N none P c := by
  apply config_eq <;> try rfl
  · funext i
    have hk : ¬ (c.status i = .here ∧ B = some (pmoveT N P c i).1) := by
      intro hk
      exact ha i (by simp [eroundT, hk])
    simp [eroundT, hk]
  · simp [eroundT]

private lemma brunT_eq_nohole_of_alive (N : Net V D) (H : ℕ → Option V) (h : V)
    (P : SProtocol S W D) (t : ℕ) (ha : ∀ i : Fin k, (brunT N H h P t).status i ≠ .dead) :
    brunT (k := k) N H h P t = brunT N (fun _ => none) h P t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev (i : Fin k) : (brunT N H h P t).status i ≠ .dead := by
      intro hd
      have hstable := brunT_not_here N H h P i (Nat.le_succ t) (by simp [hd])
      exact ha i (hstable.1.trans hd)
    rw [brunT, brunT, eroundT_none_of_alive N _ P _ ha, ih hprev]

private lemma erunT_eq_of_solves_safe {G : PortGraph V D} {h : V} {P : SProtocol S W D}
    (solves : ESolvesSafeT G h P 2) {u v : V} (hu : u ≠ h) (hv : v ≠ h) (huv : u ≠ v)
    (b : V) (t₀ t : ℕ) :
    erunT (k := 2) (net G) b t₀ h P t = erun (net G) b t₀ h P t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let c := erunT (k := 2) (net G) b t₀ h P t
    change eroundT (net G) (hole b t₀ (t + 1)) P c =
      eround (net G) (hole b t₀ (t + 1)) P (erun (net G) b t₀ h P t)
    rw [← ih]
    refine eroundT_eq _ _ _ _ fun i hi => sviewT_eq _ c i fun j hji hj => ?_
    cases hs : c.status j with
    | here => rfl
    | dead => exact (hj hs).elim
    | done out =>
      have ha (a : Fin 2) : c.status a ≠ .dead := by
        have hval : j.val ≠ i.val := fun he => hji (Fin.ext he)
        have hv' : a.val = i.val ∨ a.val = j.val := by omega
        rcases hv' with he | he
        · simpa only [Fin.ext he, hi] using (show (SStatus.here : SStatus D) ≠ .dead by simp)
        · simpa only [Fin.ext he] using hj
      have hc := brunT_eq_nohole_of_alive (net G) (hole b t₀) h P t ha
      exact (no_done_without_hole solves hu hv huv t j out (by rwa [← hc])).elim

/-- Two agents fail for some safe-home appearance even with terminated mates visible.
A protocol solving every appearance could never stop in a hole-free prefix: the
same stopped agent would then have to report two distinct later appearances.
While both agents are alive, the run is such a prefix. Once one dies the survivor
has no mates. Thus a purported solver would also solve under the old view. -/
theorem two_agents_fail_emerging_T (n : ℕ) (hn : 4 ≤ n) (P : SProtocol S W 2) :
    ¬ ESolvesSafeT (ring n (by omega) 2 le_rfl) 0 P 2 := by
  intro hs
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using (zmod_natCast_ne_zero (n := n) (a := 1) (by omega) (by omega))
  have h2 : (2 : ZMod n) ≠ 0 := by
    simpa using (zmod_natCast_ne_zero (n := n) (a := 2) (by omega) (by omega))
  have h12 : (1 : ZMod n) ≠ 2 := fun he => h1 (by linear_combination -he)
  apply two_agents_fail_emerging_safe n hn P
  refine ⟨hs.1, fun b t₀ hb => ?_⟩
  obtain ⟨T, hT⟩ := hs.2 b t₀ hb
  exact ⟨T, erunT_eq_of_solves_safe hs h1 h2 h12 b t₀ T ▸ hT⟩

end MobilityMatters.Assemble.BlackHole.TerminatedVisibility
