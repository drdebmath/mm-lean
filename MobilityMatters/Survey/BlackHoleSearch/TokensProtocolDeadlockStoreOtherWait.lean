module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.Shared.Sus4wComputeWaitfor

@[expose] public section

/-!
# Dobrev token protocol: an agent whose top frame is `vOther` waits on the centre of its node (hub #3144 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013), Alg. 4 Verify lines 11-12 (p. 36): the informed agent waits in `Sr2` until its centre
is empty; used in the proof of Lemma 17 (p. 44). Piece of the proof of Lemma 17 for
`dobrev_stuck_storerooms_empty` (TokensProtocolDeadlockStore.lean, hub #3144). A reachable invariant
over decoded memories: the only atomic step leaving `vOther` on top of the stack is the wait of
`Fr.vOther` with waiting set `[none]` (a guard `holdReply` gives an empty waiting set).

Proof. A stronger invariant `owvInv` of every decoded reachable memory: each `vOther` frame on the
stack is followed by `home, vH13` (as `vLoop` pushes it), and `sr1 = true` while `vOther` is on the
stack (`vLoop` pushes it only when `sr1 ∧ sr2`; `sr1` is never reset). Every frame preserves it
(`owv_step1`, all 45 frames), hence so do `exec`, `arrive`, `r4auto` (`owv_exec`, `owv_arrive`,
`owv_r4auto`). An atomic step of a frame whose memory has `vOther` on top waits on `[]` or `[none]`
(`owvWF`; moves always carry `[]`). From a memory topped by `vOther`, R4's trigger cannot fire
(`sr1`), and `vOther`, `home`, `vH13` request no token operation (`owv_exec_op`), so the guard
passes (`owv_core_op`) and `holdReply` never keeps a `vOther` state with a non-empty waiting set
(`owv_genRule`). Other agents' steps change neither the agent's state nor its waiting set
(`compute_state`, `owv_compute_waitFor`, `delivered_state`). The `awake` disjunct is not needed.

| source | Lean name | status |
|---|---|---|
| p. 36 Alg. 4 l. 11-12: `vOther` is pushed by `vLoop` above `home, vH13`, only when both storerooms are known (stack invariant) | `owvStkOK`, `owvInv`, `owv_step1`, `owv_exec`, `owv_reachable` | PROVED |
| p. 36 Alg. 4 l. 12: from `vOther` no token operation is requested (guard never fires there) | `owv_exec_op`, `owv_core_op` | PROVED |
| p. 36 Alg. 4 l. 12: the agent in `vOther` waits for the centre | `dobrev_vOther_waits_centre` | PROVED (reachable invariant; the stronger form `waitFor = ∅ ∨ none ∈ waitFor` holds) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-! ## Helpers: a stack-shape invariant of decoded memories -/

/-- Stack shape: every `vOther` frame is followed by `home, vH13` (as pushed by `vLoop`). -/
def owvStkOK : List Fr → Prop
  | [] => True
  | f :: r => (f = Fr.vOther → ∃ r', r = Fr.home :: Fr.vH13 :: r') ∧ owvStkOK r

/-- The memory invariant: stack shape, and `sr1` is set while `vOther` is on the stack. -/
def owvInv (m : Mem) : Prop := owvStkOK m.stk ∧ (Fr.vOther ∈ m.stk → m.sr1 = true)

/-- The memory carried by a frame result. -/
def owvMem : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- An atomic step leaving `vOther` on top waits on nothing or on the centre only. -/
def owvWF : Res → Prop
  | .act _ _ wf m => m.stk.head? = some Fr.vOther → wf = [] ∨ wf = [none]
  | _ => True

/-- The operation requested by a frame result. -/
def owvOp : Res → Option (Bool × Option ℕ)
  | .act o _ _ _ => o
  | _ => none

/-- Invariant and waiting-set property of a frame result. -/
def owvGood (r : Res) : Prop := owvInv (owvMem r) ∧ owvWF r

/-- **One frame keeps the invariant** (Alg. 4 l. 11-12, p. 36). Assumptions: the stack `fr :: m.stk`
(the frame about to run on top of the stack below it) has the shape `owvStkOK`, and if `vOther` occurs
in it then `sr1` is set. Conclusion: the result of `step1` on any view `v` satisfies `owvGood`: its
memory satisfies `owvInv` and, if it is an atomic step leaving `vOther` on top, it waits on `[]` or
`[none]`. Role: the case analysis over all 45 frames on which `owv_exec` rests. -/
theorem owv_step1 (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (hS : owvStkOK (fr :: m.stk)) (hV : Fr.vOther ∈ fr :: m.stk → m.sr1 = true) :
    owvGood (step1 N Δ v m fr) := by
  have hS' : owvStkOK m.stk := hS.2
  have hV' : Fr.vOther ∈ m.stk → m.sr1 = true := fun h => hV (List.mem_cons_of_mem _ h)
  cases fr <;> simp only [step1] <;> (repeat' split) <;>
    simp_all [owvGood, owvInv, owvMem, owvWF, owvStkOK, push, addNode, addQuasi]

/-- **The frame interpreter keeps the invariant.** For every fuel `f` and memory `m` with
`owvInv m`, the result of `exec` (control frames run until an atomic step) satisfies `owvGood`.
By induction on the fuel, from `owv_step1` at each frame. -/
theorem owv_exec (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), owvInv m → owvGood (exec N Δ v f m)
  | 0, m, h => by simp [exec, owvGood, owvMem, owvWF, h]
  | f + 1, m, h => by
    obtain ⟨hS, hV⟩ := h
    simp only [exec]
    split
    · exact ⟨⟨hS, hV⟩, by simp [owvWF]⟩
    · rename_i fr rest hm
      have h1 := owv_step1 N Δ v { m with stk := rest } fr (by simpa [hm] using hS)
        (by simpa [hm] using hV)
      generalize step1 N Δ v { m with stk := rest } fr = r at h1 ⊢
      cases r with
      | ctl m' => exact owv_exec N Δ v f m' h1.1
      | act o a wf m' => exact h1
      | fin g m' => exact h1

/-- Unfolding of `exec` at a control frame: if the top frame `fr` of `m` yields `.ctl m'`, one unit
of fuel runs it and `exec` continues from `m'`. Used to trace `owv_exec_op`. -/
theorem owv_exec_ctl (N Δ : ℕ) (v : NView) (f : ℕ) (m m' : Mem) (fr : Fr) (rest : List Fr)
    (hm : m.stk = fr :: rest) (h : step1 N Δ v { m with stk := rest } fr = .ctl m') :
    exec N Δ v (f + 1) m = exec N Δ v f m' := by
  simp only [exec, hm, h]

/-- Unfolding of `exec` at an atomic frame: if the top frame `fr` of `m` yields `.act o a wf mm`,
`exec` returns that result. Used to trace `owv_exec_op`. -/
theorem owv_exec_act (N Δ : ℕ) (v : NView) (f : ℕ) (m : Mem) (fr : Fr) (rest : List Fr)
    (o : Option (Bool × Option ℕ)) (a : GAct) (wf : List (Option ℕ)) (mm : Mem)
    (hm : m.stk = fr :: rest) (h : step1 N Δ v { m with stk := rest } fr = .act o a wf mm) :
    exec N Δ v (f + 1) m = .act o a wf mm := by
  simp only [exec, hm, h]

/-- The frame `vH13` (Alg. 4 l. 13, p. 36) is atomic and requests no token operation, on every
view and memory. Used by `owv_exec_op`. -/
theorem owv_vH13 (N Δ : ℕ) (v : NView) (m : Mem) :
    ∃ a wf mm, step1 N Δ v m .vH13 = .act none a wf mm := by
  simp only [step1]
  split_ifs
  · exact ⟨_, _, _, rfl⟩
  · split
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩

/-- From a stack `vOther, home, vH13, …` the interpreter requests no token operation. -/
theorem owv_exec_op (N Δ : ℕ) (v : NView) (m : Mem) (r : List Fr)
    (hm : m.stk = Fr.vOther :: Fr.home :: Fr.vH13 :: r) : owvOp (exec N Δ v 256 m) = none := by
  by_cases ht : 0 < tok v none
  · rw [owv_exec_act N Δ v 255 m Fr.vOther _ none .wait [none]
      (push { m with stk := Fr.home :: Fr.vH13 :: r } [.vOther]) hm (by simp [step1, ht])]
    rfl
  · rw [owv_exec_ctl N Δ v 255 m { m with stk := Fr.home :: Fr.vH13 :: r } Fr.vOther _ hm
      (by simp [step1, ht])]
    by_cases htr : m.trace = []
    · 
      rw [owv_exec_ctl N Δ v 254 { m with stk := Fr.home :: Fr.vH13 :: r }
        { m with stk := Fr.vH13 :: r } Fr.home _ rfl (by simp [step1, htr])]
      obtain ⟨a, wf, mm, h3⟩ := owv_vH13 N Δ v { m with stk := r }
      rw [owv_exec_act N Δ v 253 { m with stk := Fr.vH13 :: r } Fr.vH13 r none a wf mm rfl h3]
      rfl
    · obtain ⟨s, t, htr⟩ := List.exists_cons_of_ne_nil htr
      rw [owv_exec_act N Δ v 254 { m with stk := Fr.home :: Fr.vH13 :: r } Fr.home _ none
        (.go s.2) [] (push { m with stk := Fr.vH13 :: r } [.home]) rfl (by simp [step1, htr])]
      rfl

/-- Alias of the shared `arrive_stk` (Shared/Helpers15), kept for
`TokensProtocolDeadlockVOtherShape` (outside cleanup #4635). -/
theorem owv_arrive_stk (v : NView) (m : Mem) : (arrive v m).stk = m.stk := arrive_stk v m

/-- Arrival bookkeeping (`arrive`) leaves the flag `sr1` unchanged. -/
theorem owv_arrive_sr1 (v : NView) (m : Mem) : (arrive v m).sr1 = m.sr1 := by
  unfold arrive; split <;> (try split) <;> rfl

/-- Arrival bookkeeping keeps `owvInv` (it changes neither the stack nor `sr1`). -/
theorem owv_arrive (v : NView) (m : Mem) (h : owvInv m) : owvInv (arrive v m) := by
  unfold owvInv; rw [arrive_stk, owv_arrive_sr1]; exact h

/-- The automatic trigger of rule R4 (p. 35) keeps `owvInv`: when it fires the stack becomes
`[r4go _, r4fin]`, which holds no `vOther`; otherwise the memory is unchanged. -/
theorem owv_r4auto (v : NView) (m : Mem) (h : owvInv m) : owvInv (r4auto v m) := by
  unfold r4auto; split
  · simp [owvInv, owvStkOK]
  · exact h

/-- **The core rule keeps the invariant** (p. 31). Assumption: every memory decoded from the state
`s` satisfies `owvInv`. Conclusion: every memory `m` decoded from the new state of `coreRule`
satisfies `owvInv`, and if `vOther` is on top of `m`, the core reply waits on `[]` or `[none]`.
Combines `owv_arrive`, `owv_r4auto` and `owv_exec`. -/
theorem owv_core (N Δ s : ℕ) (u : NView)
    (hs : ∀ m0, Encodable.decode (α := Mem) s = some m0 → owvInv m0) (m : Mem)
    (hm : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m) :
    owvInv m ∧ (m.stk.head? = some Fr.vOther →
      (coreRule N Δ s u).wf = [] ∨ (coreRule N Δ s u).wf = [none]) := by
  unfold coreRule at hm ⊢
  cases hd : Encodable.decode (α := Mem) s with
  | none => simp [hd] at hm
  | some m0 =>
    have hG := owv_exec N Δ u 256 _ (owv_r4auto u _ (owv_arrive u m0 (hs m0 hd)))
    simp only [hd] at hm ⊢
    generalize exec N Δ u 256 (r4auto u (arrive u m0)) = res at hG hm ⊢
    cases res with
    | act o a wf mm =>
      cases a with
      | wait =>
        simp only [Encodable.encodek, Option.some.injEq] at hm
        subst hm; exact hG
      | go p =>
        by_cases hp : p < u.degree
        · simp only [hp, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hm ⊢
          subst hm; exact hG
        · simp only [hp, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hm ⊢
          subst hm; exact hG
    | ctl mm =>
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm; exact ⟨hG.1, fun _ => Or.inl rfl⟩
    | fin g mm =>
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm; exact ⟨hG.1, fun _ => Or.inl rfl⟩

/-- **No token operation from `vOther`** (Alg. 4 l. 12, p. 36). If the state `s` decodes to a
memory `m0` with `owvInv m0` and `vOther` on top, the core rule requests no operation. The
invariant gives the stack `vOther, home, vH13, …` and `sr1 = true`, so R4's trigger does not fire
(`r4auto` needs `¬ sr1`) and `owv_exec_op` applies. Used for the guard case of `owv_genRule`. -/
theorem owv_core_op (N Δ s : ℕ) (u : NView) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) (hI : owvInv m0)
    (hh : m0.stk.head? = some Fr.vOther) : (coreRule N Δ s u).op = none := by
  obtain ⟨r, hr⟩ : ∃ r, m0.stk = Fr.vOther :: Fr.home :: Fr.vH13 :: r := by
    have h1 := hI.1
    cases hst : m0.stk with
    | nil => simp [hst] at hh
    | cons f t =>
      rw [hst] at hh h1
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      obtain ⟨r', hr'⟩ := h1.1 rfl
      exact ⟨r', by rw [hr']⟩
  have hsr : m0.sr1 = true := hI.2 (by rw [hr]; exact List.mem_cons_self ..)
  have h1 : r4auto u (arrive u m0) = arrive u m0 := by
    simp [r4auto, owv_arrive_sr1, hsr]
  have hop := owv_exec_op N Δ u (arrive u m0) r (by rw [arrive_stk, hr])
  unfold coreRule
  simp only [hd, h1]
  generalize exec N Δ u 256 (arrive u m0) = res at hop ⊢
  cases res with
  | act o a wf mm =>
    simp only [owvOp] at hop
    subst hop
    cases a with
    | wait => rfl
    | go p => by_cases hp : p < u.degree <;> simp [hp]
  | ctl mm => rfl
  | fin g mm => rfl

/-- **The generic rule keeps the invariant**, guard included. Assumption: every memory decoded from
`s` satisfies `owvInv`. Conclusion: every memory decoded from the new state of `genRule` satisfies
`owvInv`, and with `vOther` on top its waiting set is empty or contains the centre `none`. If the
guard passes, from `owv_core`; if it fires, the state is kept and `owv_core_op` shows that the
operation is `none`, so `holdReply` waits on `∅`. -/
theorem owv_genRule (N Δ D s : ℕ) (v : LocalView D)
    (hs : ∀ m0, Encodable.decode (α := Mem) s = some m0 → owvInv m0) (m : Mem)
    (hm : Encodable.decode (α := Mem) (genRule N Δ D s v).state = some m) :
    owvInv m ∧ (m.stk.head? = some Fr.vOther →
      (genRule N Δ D s v).waitFor = ∅ ∨ (none : Place D) ∈ (genRule N Δ D s v).waitFor) := by
  by_cases hg : opOK v (decorate D (coreRule N Δ s (forget v))).operation = true
  · unfold genRule TokensProtocolImplementation.guard at hm ⊢
    simp only [hg, ↓reduceIte] at hm ⊢
    have hc := owv_core N Δ s (forget v) hs m hm
    refine ⟨hc.1, fun hh => ?_⟩
    rcases hc.2 hh with h | h
    · left; simp [decorate, h]
    · right; simp [decorate, h, convPlace]
  · unfold genRule TokensProtocolImplementation.guard at hm ⊢
    simp only [hg] at hm ⊢
    have hm' : Encodable.decode (α := Mem) s = some m := hm
    refine ⟨hs m hm', fun hh => ?_⟩
    have hop := owv_core_op N Δ s (forget v) m hm' (hs m hm') hh
    left
    simp [holdReply, decorate, hop, convOp]

/-- A computational step updates only the waiting set of the selected agent `i`, to the waiting
set of its reply; the other agents keep theirs. Used in the induction of `owv_reachable`. -/
theorem owv_compute_waitFor {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).waitFor = Function.update c.waitFor i a.waitFor :=
  compute_waitFor c i r a

/-- The reachable invariant: every decoded memory satisfies `owvInv`, and one with `vOther` on
top has an empty waiting set or waits on the centre. -/
theorem owv_reachable (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ a m, Encodable.decode (α := Mem) (c.agents.state a) = some m →
      owvInv m ∧ (m.stk.head? = some Fr.vOther →
        c.waitFor a = ∅ ∨ (none : Place w.D) ∈ c.waitFor a) := by
  induction h with
  | initial =>
    intro a m hm
    have h0 : (initial w k (dobrevProtocol w)).agents.state a = Encodable.encode mem0 := rfl
    rw [h0, Encodable.encodek, Option.some.injEq] at hm
    subst hm
    refine ⟨?_, ?_⟩ <;> simp [owvInv, owvStkOK, mem0]
  | @next c _ i _ _ hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      intro j m hm
      rw [compute_state] at hm
      rw [owv_compute_waitFor]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hm ⊢
        exact owv_genRule _ _ _ _ _ (fun m0 h0 => (ih j m0 h0).1) m hm
      · rw [Function.update_of_ne hj] at hm ⊢
        exact ih j m hm
    | arrival _ p tail transit fifo safe r hc ht =>
      intro j m hm
      rw [compute_state] at hm
      rw [owv_compute_waitFor]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hm ⊢
        exact owv_genRule _ _ _ _ _
          (fun m0 h0 => (ih j m0 (by rwa [delivered_state] at h0)).1) m hm
      · rw [Function.update_of_ne hj, delivered_state] at hm
        rw [Function.update_of_ne hj]
        exact ih j m hm
    | death i p tail transit fifo black =>
      intro j m hm
      have hm' : Encodable.decode (α := Mem) (c.agents.state j) = some m := by
        rw [← delivered_state c b i p]; exact hm
      exact ih j m hm'

/-- (Alg. 4 l. 12, p. 36.) In every reachable configuration, an agent whose decoded memory has top
frame `vOther` is awake, has an empty waiting set, or waits on the centre of its node. -/
theorem dobrev_vOther_waits_centre (w : GraphInst) (b : Fin w.n)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c)
    {a : Fin (delta w + 1)} {m : Mem}
    (hdec : Encodable.decode (α := Mem) (c.agents.state a) = some m)
    (hhead : m.stk.head? = some Fr.vOther) :
    c.awake a ∨ c.waitFor a = ∅ ∨ (none : Place w.D) ∈ c.waitFor a :=
  Or.inr ((owv_reachable w b h a m hdec).2 hhead)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
