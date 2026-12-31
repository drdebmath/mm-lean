module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Run

@[expose] public section

/-!
# The K24 program: homes (hub task 2006, contract file (e))

The paper marks homes with home marks (Lemma 12).  Here the home of an agent is read from its
node and its record (`homeAt`):

* a global walker (`gwalk`, `lose`): the root of its DFS stack, i.e. `climb` from its head
  (`headAt`: the node itself in explore mode, the node behind the port back in probe mode);
* a candidate on a visit: the node behind its port back;
* any other agent: the node it stands on.

`KRun.home t i` is the home of the agent `i` in round `t`.  **The home of a settled agent never
changes** (`KRun.home_le`): an agent that has left the dispersion (`init`) never comes back to it
(`KRun.ne_init_le`), and every step of such an agent keeps its home (`step_home`).  The step
facts behind it:

* a visit leaves by a real port (`0 < deg` in the schedule) and comes back by the arrival port
  (`IDDFS.nb_back`);
* **every** step of `IDDFS.rule` keeps the root of the walker's stack (`dfs_climb`);
* the way home of a losing walker keeps it (`retPort_climb`) and ends at it (`retPort_none`);
  a finished walk ends at it (`finished_climb`);
* a walker in probe mode keeps its port back (`RpOK`, `KRun.rpok`), so a walker never becomes a
  non-candidate away from home.

Frozen agents and candidates in slots 0 and 1 stand on their homes (`KRun.pos_eq_home_of_frozen`,
`KRun.pos_eq_home_of_cand`).

| object | Lean name | status |
|---|---|---|
| the home of an agent | `climb`, `headAt`, `homeAt`, `KRun.home` | DEFINED |
| a DFS step keeps the root of the stack | `dfs_climb`, `dfs_rp` | PROVED |
| the way home of a walker | `retPort_climb`, `retPort_none`, `retPort_md`, `finished_climb` | PROVED |
| the step keeps the home | `candStep_home`, `loseStep_home`, `walkStep_home`, `step_home` | PROVED |
| no way back to the dispersion | `step_ne_init`, `KRun.ne_init_le` | PROVED |
| a walker in probe mode has its port back | `step_rpok`, `KRun.rpok` | PROVED |
| **the home never changes** | `KRun.home_succ`, `KRun.home_le` | PROVED |
| frozen agents and candidates in slots 0, 1 are at home | `KRun.pos_eq_home_of_frozen`, `KRun.pos_eq_home_of_cand` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv mv nb_back)

variable {n D k : ℕ}

/-! ## The home of an agent, read from its node and record -/

/-- Follow the ports of a stack from a node, the top first: the root of a DFS stack. -/
def climb (G : PortGraph (Fin n) D) (v : Fin n) : List ℕ → Fin n
  | [] => v
  | p :: l => climb G (nb G v p) l

/-- The head of a DFS walker on `v` with the record `d`: `v` in explore mode, the node behind the
port back in probe mode. -/
def headAt (G : PortGraph (Fin n) D) (v : Fin n) (d : IDDFS.St) : Fin n :=
  if d.md then v
  else match d.rp with
    | some r => nb G v r
    | none => v

/-- **The home** of an agent on `v` with the record `s`. -/
def homeAt (G : PortGraph (Fin n) D) (v : Fin n) (s : St) : Fin n :=
  if s.sts.walk then climb G (headAt G v s.dd) s.dd.stk
  else if s.away then nb G v s.back else v

/-- A walker in probe mode has its port back. -/
def RpOK (s : St) : Prop := s.sts.walk = true → s.dd.md = false → s.dd.rp.isSome = true

theorem rpok_of_nw {s : St} (h : s.sts.walk = false) : RpOK s :=
  fun h' => absurd (h'.symm.trans h) (by decide)

section graph

variable (G : PortGraph (Fin n) D) (v : Fin n)

theorem mv_stay : mv G v .stay = v := rfl

theorem mv_leave (q : ℕ) : mv G v (.leave q) = nb G v q := rfl

theorem homeAt_of {s : St} (h1 : s.sts.walk = false) (h2 : s.away = false) : homeAt G v s = v := by
  simp [homeAt, h1, h2]

theorem homeAt_away {s : St} (h1 : s.sts.walk = false) (h2 : s.away = true) :
    homeAt G v s = nb G v s.back := by
  simp [homeAt, h1, h2]

theorem homeAt_nw {s : St} (h1 : s.sts.walk = false) :
    homeAt G v s = if s.away then nb G v s.back else v := by
  simp [homeAt, h1]

theorem homeAt_walk {s : St} (h1 : s.sts.walk = true) :
    homeAt G v s = climb G (headAt G v s.dd) s.dd.stk := by
  simp [homeAt, h1]

/-! ## The DFS of a walker keeps the root of its stack -/

/-- **Every step of `IDDFS.rule` keeps the root of the walker's stack.** -/
theorem dfs_climb (x : ℕ) (d : IDDFS.St) (O : Multiset (ℕ × IDDFS.St)) :
    climb G (headAt G (mv G v (IDDFS.rule (G.degree v) (rv G v) (x, d) O).2)
        (IDDFS.rule (G.degree v) (rv G v) (x, d) O).1)
        (IDDFS.rule (G.degree v) (rv G v) (x, d) O).1.stk =
      climb G (headAt G v d) d.stk := by
  cases hset : d.set
  · cases hs : IDDFS.sLab O with
    | none =>
      by_cases hc : ∀ a ∈ O, a.2.par = d.par → x < a.1
      · rw [IDDFS.rule_settle (me := (x, d)) hset hs hc]
        rfl
      · rw [IDDFS.rule_wait (me := (x, d)) hset hs hc]
        rfl
    | some y =>
      cases hm : d.md
      · cases hv : d.vis.testBit y
        · rw [IDDFS.rule_new (me := (x, d)) hset hs hm hv]
          cases hr : d.rp with
          | none => simp [IDDFS.newRec, IDDFS.flip, IDDFS.push, headAt, mv_stay, hm, hr]
          | some p => simp [IDDFS.newRec, IDDFS.flip, IDDFS.push, headAt, mv_stay, hm, hr, climb]
        · cases hr : d.rp with
          | none =>
            rw [IDDFS.rule_back_none (me := (x, d)) hset hs hm hv hr]
            rfl
          | some p =>
            rw [IDDFS.rule_back (me := (x, d)) hset hs hm hv hr]
            simp [IDDFS.flip, headAt, mv_leave, hm, hr]
      · by_cases hn : d.nx < G.degree v
        · rw [IDDFS.rule_probe (me := (x, d)) hset hs hm hn]
          simp [IDDFS.flip, headAt, mv_leave, hm, (nb_back G v hn).1]
        · cases hst : d.stk with
          | nil =>
            rw [IDDFS.rule_root (me := (x, d)) hset hs hm hn hst]
            simp [IDDFS.flip, headAt, mv_stay, hm, hst, climb]
          | cons p rest =>
            rw [IDDFS.rule_pop (me := (x, d)) hset hs hm hn hst]
            simp [IDDFS.flip, headAt, mv_leave, hm, hst, climb]
  · rw [IDDFS.rule_settled (me := (x, d)) hset]
    rfl

/-- A step on the way home keeps the root of the stack. -/
theorem retPort_climb {d d' : IDDFS.St} {p : ℕ} (h : retPort d = some (d', p)) :
    climb G (headAt G (nb G v p) d') d'.stk = climb G (headAt G v d) d.stk := by
  cases hm : d.md
  · cases hr : d.rp with
    | none => simp [retPort, hm, hr] at h
    | some r =>
      simp [retPort, hm, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [headAt, hm, hr]
  · cases hst : d.stk with
    | nil => simp [retPort, hm, hst] at h
    | cons q rest =>
      simp [retPort, hm, hst] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [headAt, hm, climb]

/-- The way home ends at the root of the stack. -/
theorem retPort_none {d : IDDFS.St} (h : retPort d = none) (hrp : d.md = false → d.rp.isSome = true) :
    climb G (headAt G v d) d.stk = v := by
  cases hm : d.md
  · have h1 := hrp hm
    cases hr : d.rp with
    | none =>
      rw [hr] at h1
      simp at h1
    | some r => simp [retPort, hm, hr] at h
  · cases hst : d.stk with
    | nil => simp [headAt, hm, climb]
    | cons q rest => simp [retPort, hm, hst] at h

/-- A finished walk is at the root of its stack. -/
theorem finished_climb {deg : ℕ} {d : IDDFS.St} (h : finished deg d = true) :
    climb G (headAt G v d) d.stk = v := by
  simp only [finished, Bool.and_eq_true] at h
  obtain ⟨⟨hm, -⟩, hst⟩ := h
  have hst' : d.stk = [] := by
    cases hs : d.stk with
    | nil => rfl
    | cons a l =>
      rw [hs] at hst
      simp at hst
  simp [headAt, hm, hst', climb]

/-! ## Every step keeps the home -/

/-- **A candidate's step keeps its home.** -/
theorem candStep_home (x : ℕ) (s : St) (O : Multiset (ℕ × St)) (hc : s.sts.cand = true) :
    homeAt G (mv G v (candStep (G.degree v) (rv G v) x s O).2)
      (candStep (G.degree v) (rv G v) x s O).1 = homeAt G v s := by
  have hw : s.sts.walk = false := by
    cases hs : s.sts <;> simp_all [Sts.cand, Sts.walk]
  dsimp only [candStep]
  split_ifs
  all_goals (try dsimp only)
  · rw [mv_leave, homeAt_of G _ (comeBack_walk s _ (atNbr_walk _ x s O hw)) rfl,
      homeAt_away G v hw ‹s.away = true›]
  · rfl
  · have hna : s.away = false := by simpa using ‹¬ s.away = true›
    rw [mv_stay, homeAt_walk G v (s := startWalk x (resident (G.degree v) O s)) rfl,
      homeAt_of G v hw hna]
    rfl
  · rfl
  · have hna : s.away = false := by simpa using ‹¬ s.away = true›
    have hp : s.pos < G.degree v := by assumption
    rw [homeAt_of G v hw hna]
    simp [homeAt, resident, hw, mv_leave, (nb_back G v hp).1]
  · have hna : s.away = false := by simpa using ‹¬ s.away = true›
    rw [homeAt_of G v hw hna]
    simp [homeAt, resident, hna, Sts.walk, mv_stay]
  · have hna : s.away = false := by simpa using ‹¬ s.away = true›
    have hd : 0 < G.degree v := (‹0 < G.degree v ∧ hbit x (s.rd / 3 / G.degree v) = true›).1
    have hp : s.rd / 3 % G.degree v < G.degree v := Nat.mod_lt _ hd
    rw [homeAt_of G v hw hna]
    simp [homeAt, resident, hw, mv_leave, (nb_back G v hp).1]
  · rfl
  · have hna : s.away = false := by simpa using ‹¬ s.away = true›
    rw [mv_stay, homeAt_of G v (candHome_walk (G.degree v) x (resident (G.degree v) O s) O hw)
      (by rw [candHome_away]; exact hna), homeAt_of G v hw hna]

/-- **The way home of a losing walker keeps its home.** -/
theorem loseStep_home (s : St) (hw : s.sts.walk = true) (hrp : RpOK s) :
    homeAt G (mv G v (loseStep s).2) (loseStep s).1 = homeAt G v s := by
  unfold loseStep
  rcases h : retPort s.dd with _ | ⟨d, p⟩
  · dsimp only
    rw [homeAt_walk G v hw, retPort_none G v h (hrp hw)]
    rfl
  · dsimp only
    rw [homeAt_walk G v hw]
    exact (homeAt_walk G _ (s := { s with dd := d }) hw).trans (retPort_climb G v h)

/-- **A global walker's step keeps its home.** -/
theorem walkStep_home (x : ℕ) (s : St) (O : Multiset (ℕ × St)) (hw : s.sts.walk = true)
    (hrp : RpOK s) :
    homeAt G (mv G v (walkStep (G.degree v) (rv G v) x s O).2)
      (walkStep (G.degree v) (rv G v) x s O).1 = homeAt G v s := by
  dsimp only [walkStep]
  split_ifs
  · exact (loseStep_home G v { s with sts := .lose, mx := topMx O } rfl (fun _ => hrp hw)).trans
      ((homeAt_walk G v (s := { s with sts := .lose, mx := topMx O }) rfl).trans
        (homeAt_walk G v hw).symm)
  · rw [homeAt_walk G v hw, finished_climb G v ‹finished (G.degree v) s.dd = true›]
    rfl
  · rcases hi : ident O s with _ | y
    · rfl
    · dsimp only
      have hc := dfs_climb G v x s.dd
        ({(y, ({ set := true } : IDDFS.St))} : Multiset (ℕ × IDDFS.St))
      rcases hr : IDDFS.rule (G.degree v) (rv G v) (x, s.dd)
          ({(y, ({ set := true } : IDDFS.St))} : Multiset (ℕ × IDDFS.St)) with ⟨d, a⟩
      rw [hr] at hc
      rw [homeAt_walk G v hw]
      cases a with
      | leave p =>
        exact (homeAt_walk G _ (s := { s with dd := d, hm := hmOf O p }) hw).trans hc
      | stay =>
        exact (homeAt_walk G _ (s := { s with dd := d, hm := y + 1 }) hw).trans hc
      | terminate =>
        exact (homeAt_walk G _ (s := { s with dd := d, hm := y + 1 }) hw).trans hc

/-- **Every step of an agent out of the dispersion keeps its home.** -/
theorem step_home (me : ℕ × St) (O : Multiset (ℕ × St)) (hni : me.2.sts ≠ .init)
    (hrp : RpOK me.2) :
    homeAt G (mv G v (step (G.degree v) (rv G v) me O).2) (step (G.degree v) (rv G v) me O).1 =
      homeAt G v me.2 := by
  cases hst : me.2.sts with
  | init => exact absurd hst hni
  | survey =>
    have hs : step (G.degree v) (rv G v) me O = candStep (G.degree v) (rv G v) me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs]
    exact candStep_home G v me.1 me.2 O (by rw [hst]; rfl)
  | sched =>
    have hs : step (G.degree v) (rv G v) me O = candStep (G.degree v) (rv G v) me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs]
    exact candStep_home G v me.1 me.2 O (by rw [hst]; rfl)
  | nonc =>
    have hs : step (G.degree v) (rv G v) me O = (resident (G.degree v) O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs]
    rfl
  | lead =>
    have hs : step (G.degree v) (rv G v) me O =
        (if me.1 < (resident (G.degree v) O me.2).mx then
          { resident (G.degree v) O me.2 with sts := .nonc }
         else resident (G.degree v) O me.2, .stay) := by
      unfold step
      rw [hst]
    have hw : me.2.sts.walk = false := by rw [hst]; rfl
    rw [hs]
    split_ifs
    · exact (homeAt_nw G v (s := { resident (G.degree v) O me.2 with sts := .nonc }) rfl).trans
        (homeAt_nw G v hw).symm
    · rfl
  | gwalk =>
    have hs : step (G.degree v) (rv G v) me O =
        if me.2.rd % 3 = 0 then walkStep (G.degree v) (rv G v) me.1 me.2 O
        else (me.2, .stay) := by
      unfold step
      rw [hst]
    have hw : me.2.sts.walk = true := by rw [hst]; rfl
    rw [hs]
    split_ifs
    · exact walkStep_home G v me.1 me.2 O hw hrp
    · rfl
  | lose =>
    have hs : step (G.degree v) (rv G v) me O =
        if me.2.rd % 3 = 0 then loseStep me.2 else (me.2, .stay) := by
      unfold step
      rw [hst]
    have hw : me.2.sts.walk = true := by rw [hst]; rfl
    rw [hs]
    split_ifs
    · exact loseStep_home G v me.2 hw hrp
    · rfl

end graph

/-! ## No way back to the dispersion; the port back of a walker -/

section steps

variable (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St))

theorem atNbr_sts : (atNbr deg x s O).sts = .nonc ∨ (atNbr deg x s O).sts = s.sts := by
  unfold atNbr
  split_ifs
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem candHome_sts : (candHome deg x s O).sts = .nonc ∨ (candHome deg x s O).sts = s.sts := by
  unfold candHome
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem comeBack_sts (t : St) : (comeBack s t).sts = .sched ∨ (comeBack s t).sts = t.sts := by
  unfold comeBack
  split_ifs <;> first
    | exact Or.inl rfl
    | exact Or.inr rfl

theorem candStep_ne_init (h : s.sts ≠ .init) : (candStep deg arr x s O).1.sts ≠ .init := by
  dsimp only [candStep]
  split_ifs
  all_goals (try dsimp only)
  · rcases comeBack_sts s (atNbr deg x s O) with h1 | h1 <;> rw [h1]
    · simp
    · rcases atNbr_sts deg x s O with h2 | h2 <;> rw [h2]
      · simp
      · exact h
  all_goals first
    | exact h
    | (simp [startWalk]; done)
    | (rcases candHome_sts deg x (resident deg O s) O with h2 | h2 <;> rw [h2] <;>
        first | exact h | simp)

theorem loseStep_ne_init (h : s.sts ≠ .init) : (loseStep s).1.sts ≠ .init := by
  unfold loseStep
  split
  · exact h
  · simp

theorem walkStep_ne_init (h : s.sts ≠ .init) : (walkStep deg arr x s O).1.sts ≠ .init := by
  dsimp only [walkStep]
  split_ifs
  · exact loseStep_ne_init _ (by simp)
  · simp
  · split
    · exact h
    · split
      · exact h
      · exact h

/-- A step of the ID-DFS keeps the port back of a walker in probe mode. -/
theorem dfs_rp (d : IDDFS.St) (P : Multiset (ℕ × IDDFS.St))
    (h : d.md = false → d.rp.isSome = true) :
    (IDDFS.rule deg arr (x, d) P).1.md = false → (IDDFS.rule deg arr (x, d) P).1.rp.isSome = true := by
  cases hset : d.set
  · cases hs : IDDFS.sLab P with
    | none =>
      by_cases hc : ∀ a ∈ P, a.2.par = d.par → x < a.1
      · rw [IDDFS.rule_settle (me := (x, d)) hset hs hc]
        exact h
      · rw [IDDFS.rule_wait (me := (x, d)) hset hs hc]
        exact h
    | some y =>
      cases hm : d.md
      · cases hv : d.vis.testBit y
        · rw [IDDFS.rule_new (me := (x, d)) hset hs hm hv]
          intro h'
          simp [IDDFS.newRec] at h'
        · cases hr : d.rp with
          | none =>
            have h1 := h hm
            rw [hr] at h1
            simp at h1
          | some p =>
            rw [IDDFS.rule_back (me := (x, d)) hset hs hm hv hr]
            intro h'
            simp at h'
      · by_cases hn : d.nx < deg
        · rw [IDDFS.rule_probe (me := (x, d)) hset hs hm hn]
          intro _
          rfl
        · cases hst : d.stk with
          | nil =>
            rw [IDDFS.rule_root (me := (x, d)) hset hs hm hn hst]
            intro h'
            simp [IDDFS.flip, hm] at h'
          | cons p rest =>
            rw [IDDFS.rule_pop (me := (x, d)) hset hs hm hn hst]
            intro h'
            simp [IDDFS.flip, hm] at h'
  · rw [IDDFS.rule_settled (me := (x, d)) hset]
    exact h

/-- A step on the way home is in explore mode. -/
theorem retPort_md {d d' : IDDFS.St} {p : ℕ} (h : retPort d = some (d', p)) : d'.md = true := by
  cases hm : d.md
  · cases hr : d.rp with
    | none => simp [retPort, hm, hr] at h
    | some r =>
      simp [retPort, hm, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  · cases hst : d.stk with
    | nil => simp [retPort, hm, hst] at h
    | cons q rest =>
      simp [retPort, hm, hst] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

theorem candStep_rpok (hc : s.sts.cand = true) : RpOK (candStep deg arr x s O).1 := by
  have hw : s.sts.walk = false := by
    cases hs : s.sts <;> simp_all [Sts.cand, Sts.walk]
  dsimp only [candStep]
  split_ifs
  · exact rpok_of_nw (comeBack_walk s _ (atNbr_walk deg x s O hw))
  · exact rpok_of_nw hw
  · intro _ h
    simp [startWalk] at h
  · exact rpok_of_nw hw
  · exact rpok_of_nw hw
  · exact rpok_of_nw rfl
  · exact rpok_of_nw hw
  · exact rpok_of_nw hw
  · exact rpok_of_nw (candHome_walk deg x (resident deg O s) O hw)

theorem loseStep_rpok : RpOK (loseStep s).1 := by
  unfold loseStep
  rcases h : retPort s.dd with _ | ⟨d, p⟩
  · exact rpok_of_nw rfl
  · intro _ hm
    exact absurd ((retPort_md h).symm.trans hm) (by decide)

theorem walkStep_rpok (hw : s.sts.walk = true) (hrp : RpOK s) :
    RpOK (walkStep deg arr x s O).1 := by
  dsimp only [walkStep]
  split_ifs
  · exact loseStep_rpok _
  · exact rpok_of_nw rfl
  · rcases hi : ident O s with _ | y
    · exact hrp
    · dsimp only
      have hd := dfs_rp deg arr x s.dd
        ({(y, ({ set := true } : IDDFS.St))} : Multiset (ℕ × IDDFS.St)) (hrp hw)
      rcases hr : IDDFS.rule deg arr (x, s.dd)
          ({(y, ({ set := true } : IDDFS.St))} : Multiset (ℕ × IDDFS.St)) with ⟨d, a⟩
      rw [hr] at hd
      cases a <;> exact fun _ => hd

end steps

section step

variable (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St))

/-- **No way back to the dispersion.** -/
theorem step_ne_init (h : me.2.sts ≠ .init) : (step deg arr me O).1.sts ≠ .init := by
  cases hst : me.2.sts with
  | init => exact absurd hst h
  | survey =>
    simp only [step, hst]
    exact candStep_ne_init _ _ _ _ _ h
  | sched =>
    simp only [step, hst]
    exact candStep_ne_init _ _ _ _ _ h
  | nonc =>
    simp only [step, hst]
    exact h
  | lead =>
    simp only [step, hst]
    split_ifs
    · simp
    · exact h
  | gwalk =>
    simp only [step, hst]
    split_ifs
    · exact walkStep_ne_init _ _ _ _ _ h
    · exact h
  | lose =>
    simp only [step, hst]
    split_ifs
    · exact loseStep_ne_init _ h
    · exact h

/-- **A step keeps the port back of a walker in probe mode.** -/
theorem step_rpok (h : RpOK me.2) : RpOK (step deg arr me O).1 := by
  cases hst : me.2.sts with
  | init =>
    have hw : me.2.sts.walk = false := by rw [hst]; rfl
    simp only [step, hst]
    split_ifs
    · exact rpok_of_nw (dispStep_walk _ _ _ _ _ hw)
    · exact rpok_of_nw hw
  | survey =>
    simp only [step, hst]
    exact candStep_rpok _ _ _ _ _ (by rw [hst]; rfl)
  | sched =>
    simp only [step, hst]
    exact candStep_rpok _ _ _ _ _ (by rw [hst]; rfl)
  | nonc =>
    have hw : me.2.sts.walk = false := by rw [hst]; rfl
    simp only [step, hst]
    exact rpok_of_nw hw
  | lead =>
    have hw : me.2.sts.walk = false := by rw [hst]; rfl
    simp only [step, hst]
    split_ifs
    · exact rpok_of_nw rfl
    · exact rpok_of_nw hw
  | gwalk =>
    have hw : me.2.sts.walk = true := by rw [hst]; rfl
    simp only [step, hst]
    split_ifs
    · exact walkStep_rpok _ _ _ _ _ hw h
    · exact h
  | lose =>
    simp only [step, hst]
    split_ifs
    · exact loseStep_rpok _
    · exact h

end step

/-! ## Homes in the run -/

namespace KRun

variable (R : KRun n D k)

/-- **The home** of the agent `i` in round `t`. -/
def home (t : ℕ) (i : Fin k) : Fin n := homeAt R.G (R.pos t i) (R.rc t i)

theorem home_eq_pos {t : ℕ} {i : Fin k} (hw : (R.rc t i).sts.walk = false)
    (ha : (R.rc t i).away = false) : R.home t i = R.pos t i :=
  homeAt_of R.G _ hw ha

/-- **A walker in probe mode has its port back**, in every round. -/
theorem rpok : ∀ (t : ℕ) (i : Fin k), RpOK (R.rc t i)
  | 0, i => by
    rw [R.hinit]
    exact rpok_of_nw rfl
  | t + 1, i => by
    rw [R.rc_succ]
    unfold kout
    rw [rule_fst]
    exact step_rpok (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i) (rpok t i)

/-- An agent out of the dispersion stays out of it. -/
theorem ne_init_succ {t : ℕ} {i : Fin k} (h : (R.rc t i).sts ≠ .init) :
    (R.rc (t + 1) i).sts ≠ .init := by
  rw [R.rc_succ]
  unfold kout
  rw [rule_sts]
  exact step_ne_init (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
    (kobs R.lab (R.pos t) (R.rc t) i) h

/-- **An agent out of the dispersion stays out of it** in every later round. -/
theorem ne_init_le {t : ℕ} {i : Fin k} (h : (R.rc t i).sts ≠ .init) :
    ∀ s, t ≤ s → (R.rc s i).sts ≠ .init := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact h
  | succ s _ ih => exact R.ne_init_succ ih

/-- The home of an agent out of the dispersion is the same in the next round. -/
theorem home_succ {t : ℕ} {i : Fin k} (h : (R.rc t i).sts ≠ .init) :
    R.home (t + 1) i = R.home t i := by
  unfold home
  rw [R.rc_succ, R.pos_succ]
  unfold kout
  rw [rule_act, rule_fst]
  exact step_home R.G (R.pos t i) (R.lab i, R.rc t i) (kobs R.lab (R.pos t) (R.rc t) i) h
    (R.rpok t i)

/-- **The home of a settled agent never changes.** -/
theorem home_le {t : ℕ} {i : Fin k} (h : (R.rc t i).sts ≠ .init) :
    ∀ s, t ≤ s → R.home s i = R.home t i := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hts ih => exact (R.home_succ (R.ne_init_le h s hts)).trans ih

/-- A frozen agent (a non-candidate or the leader) stands on its home. -/
theorem pos_eq_home_of_frozen {t : ℕ} {i : Fin k} (hf : Frozen (R.rc t i)) :
    R.pos t i = R.home t i := by
  have hw : (R.rc t i).sts.walk = false := by
    rcases hf with h | h <;> rw [h] <;> rfl
  have hc : (R.rc t i).sts.cand = false := by
    rcases hf with h | h <;> rw [h] <;> rfl
  exact (R.home_eq_pos hw ((R.away_ok t i).away_false hw hc)).symm

/-- A candidate stands on its home in the rounds of slots 0 and 1. -/
theorem pos_eq_home_of_cand {t : ℕ} {i : Fin k} (hc : (R.rc t i).sts.cand = true)
    (hsl : t % 3 ≠ 2) : R.pos t i = R.home t i := by
  have hw : (R.rc t i).sts.walk = false := by
    cases hs : (R.rc t i).sts <;> simp_all [Sts.cand, Sts.walk]
  exact (R.home_eq_pos hw (R.cand_home hc hsl)).symm

end KRun

end MobilityMatters.Survey.LeaderElectionAgents.K24
