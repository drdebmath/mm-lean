module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Home

@[expose] public section

/-!
# The K24 program: node identity, part A (hub task 2006, contract file (e))

The paper identifies nodes by home marks (Lemma 12).  Here a node is identified by the label of
the agent whose home it is: walkers read the owner's label, or the label they carry (`hm`),
which they copy from the owner's neighbour table (`tab`) when they leave a node.  This file
proves the facts of that scheme that need no uniqueness argument:

* **valid ports** (`VPorts`, `KRun.vports`): every port on the stack of a DFS walker (a
  dispersal walker or a global walker) is a real port of the node it is taken at, and so is
  its port back in probe mode; every port a walker leaves by is a real port (`rule_vports`,
  `retPort_vports`);
* **the record of a dispersal walker** (`KRun.init_rec`): empty table, nothing `seen`, its DFS
  record not settled;
* **neighbour tables are truthful** (N2, `KRun.tab_ok`): only a resident at home writes its
  table, from a visitor whose port back is the entry's port (`step_tab`), and that visitor's
  home is behind that port;
* **the identity a walker carries is truthful** (N3, `KRun.hm_ok`): a dispersal walker or
  global walker sets `hm` only in the ways of `HmStep` (`step_hm`): the owner's label, the
  owner's table entry for the port it leaves by, or its own label at the start of its walk.

Homes are unique (N1), and the hand-over of identities to walkers that stand on the home of an
away walker (N4, N5) are proved in `Unique.lean`: these need the uniqueness induction.

| object | Lean name | status |
|---|---|---|
| valid ports of a DFS walker | `VClimb`, `VPorts`, `Dfs` | DEFINED |
| a DFS step keeps valid ports and leaves by a real port | `rule_vports`, `retPort_vports` | PROVED |
| every step keeps valid ports | `step_vports` | PROVED |
| valid ports in every round | `KRun.vports` | PROVED |
| the record of a dispersal walker | `KRun.init_rec` | PROVED |
| reading the co-located agents | `mem_kobs`, `owner_spec`, `ident_cases`, `curHm_cases`, `hmOf_cases`, `KRun.owner_at` | PROVED |
| who writes a table | `resident_tab`, `resident_tab_keep`, `step_tab` | PROVED |
| neighbour tables are truthful (N2, part of Lemma 12) | `KRun.tab_ok` | PROVED |
| how a step sets `hm` | `HmStep`, `step_hm` | DEFINED / PROVED |
| the identity a walker carries is truthful (N3, part of Lemma 12) | `KRun.hm_ok` | PROVED |
| homes unique (N1), hand-over to walkers (N4, N5) | `KRun.home_inj`, `KRun.hm_walk`, `KRun.seen_tab` | PROVED (in `Unique.lean`) |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv mv nb_back)

variable {n D k : ℕ}

/-! ## Valid ports -/

/-- Every port of a stack is a real port of the node it is taken at (the top first). -/
def VClimb (G : PortGraph (Fin n) D) : Fin n → List ℕ → Prop
  | _, [] => True
  | v, p :: l => p < G.degree v ∧ VClimb G (nb G v p) l

/-- **Valid ports** of a DFS walker on `v`: in explore mode the stack is a path of real ports
from `v`; in probe mode the port back is a real port of `v` and the stack a path from the node
behind it, or (at the start) there is no port back and the stack is empty. -/
def VPorts (G : PortGraph (Fin n) D) (v : Fin n) (d : IDDFS.St) : Prop :=
  if d.md then VClimb G v d.stk
  else match d.rp with
    | some r => r < G.degree v ∧ VClimb G (nb G v r) d.stk
    | none => d.stk = []

/-- An agent with a DFS record in use: a dispersal walker or a global walker. -/
def Dfs (s : St) : Prop := s.sts = .init ∨ s.sts.walk = true

section graph

variable (G : PortGraph (Fin n) D) (v : Fin n)

theorem vports_md {d : IDDFS.St} (h : d.md = true) : VPorts G v d ↔ VClimb G v d.stk := by
  simp [VPorts, h]

theorem vports_some {d : IDDFS.St} {r : ℕ} (h : d.md = false) (hr : d.rp = some r) :
    VPorts G v d ↔ r < G.degree v ∧ VClimb G (nb G v r) d.stk := by
  simp [VPorts, h, hr]

theorem vports_none {d : IDDFS.St} (h : d.md = false) (hr : d.rp = none) :
    VPorts G v d ↔ d.stk = [] := by
  simp [VPorts, h, hr]

/-- Valid ports read only the mode, the port back and the stack. -/
theorem vports_congr {d d' : IDDFS.St} (h1 : d'.md = d.md) (h2 : d'.rp = d.rp)
    (h3 : d'.stk = d.stk) : VPorts G v d' ↔ VPorts G v d := by
  simp only [VPorts, h1, h2, h3]

/-- **A step of the ID-DFS rule keeps valid ports, and leaves only by a real port.** -/
theorem rule_vports (x : ℕ) (d : IDDFS.St) (P : Multiset (ℕ × IDDFS.St)) (h : VPorts G v d) :
    VPorts G (mv G v (IDDFS.rule (G.degree v) (rv G v) (x, d) P).2)
      (IDDFS.rule (G.degree v) (rv G v) (x, d) P).1 ∧
    ∀ p, (IDDFS.rule (G.degree v) (rv G v) (x, d) P).2 = .leave p → p < G.degree v := by
  cases hset : d.set
  · cases hs : IDDFS.sLab P with
    | none =>
      by_cases hc : ∀ a ∈ P, a.2.par = d.par → x < a.1
      · rw [IDDFS.rule_settle (me := (x, d)) hset hs hc]
        exact ⟨(vports_congr G v rfl rfl rfl).2 h, fun p hp => by cases hp⟩
      · rw [IDDFS.rule_wait (me := (x, d)) hset hs hc]
        exact ⟨(vports_congr G v rfl rfl rfl).2 h, fun p hp => by cases hp⟩
    | some y =>
      cases hm : d.md
      · cases hv : d.vis.testBit y
        · rw [IDDFS.rule_new (me := (x, d)) hset hs hm hv]
          refine ⟨(vports_md G _ rfl).2 ?_, fun p hp => by cases hp⟩
          show VClimb G v (IDDFS.push d.rp d.stk)
          cases hr : d.rp with
          | none =>
            rw [(vports_none G v hm hr).1 h]
            trivial
          | some r =>
            exact (vports_some G v hm hr).1 h
        · cases hr : d.rp with
          | none =>
            rw [IDDFS.rule_back_none (me := (x, d)) hset hs hm hv hr]
            exact ⟨(vports_congr G v rfl rfl rfl).2 h, fun p hp => by cases hp⟩
          | some r =>
            rw [IDDFS.rule_back (me := (x, d)) hset hs hm hv hr]
            obtain ⟨hr1, hr2⟩ := (vports_some G v hm hr).1 h
            exact ⟨(vports_md G _ rfl).2 hr2, fun p hp => by cases hp; exact hr1⟩
      · have hc : VClimb G v d.stk := (vports_md G v hm).1 h
        by_cases hn : d.nx < G.degree v
        · rw [IDDFS.rule_probe (me := (x, d)) hset hs hm hn]
          refine ⟨(vports_some G _ (r := rv G v d.nx) rfl rfl).2
            ⟨(nb_back G v hn).2, ?_⟩, fun p hp => by cases hp; exact hn⟩
          show VClimb G (nb G (nb G v d.nx) (rv G v d.nx)) d.stk
          rw [(nb_back G v hn).1]
          exact hc
        · cases hst : d.stk with
          | nil =>
            rw [IDDFS.rule_root (me := (x, d)) hset hs hm hn hst]
            exact ⟨(vports_congr G v rfl rfl rfl).2 h, fun p hp => by cases hp⟩
          | cons q rest =>
            rw [IDDFS.rule_pop (me := (x, d)) hset hs hm hn hst]
            rw [hst] at hc
            simp only [VClimb] at hc
            exact ⟨(vports_md G _ (by exact hm)).2 hc.2,
              fun p hp => by cases hp; exact hc.1⟩
  · rw [IDDFS.rule_settled (me := (x, d)) hset]
    exact ⟨(vports_congr G v rfl rfl rfl).2 h, fun p hp => by cases hp⟩

/-- **The way home of a losing walker leaves by a real port and keeps valid ports.** -/
theorem retPort_vports {d d' : IDDFS.St} {p : ℕ} (h : VPorts G v d)
    (h' : retPort d = some (d', p)) : p < G.degree v ∧ VPorts G (nb G v p) d' := by
  unfold retPort at h'
  cases hm : d.md
  · cases hr : d.rp with
    | none => simp [hm, hr] at h'
    | some q =>
      simp [hm, hr] at h'
      obtain ⟨rfl, rfl⟩ := h'
      obtain ⟨hq, hc⟩ := (vports_some G v hm hr).1 h
      exact ⟨hq, (vports_md G _ rfl).2 hc⟩
  · cases hs : d.stk with
    | nil => simp [hm, hs] at h'
    | cons q rest =>
      simp [hm, hs] at h'
      obtain ⟨rfl, rfl⟩ := h'
      have hc := (vports_md G v hm).1 h
      rw [hs] at hc
      simp only [VClimb] at hc
      exact ⟨hc.1, (vports_md G _ rfl).2 hc.2⟩

theorem loseStep_vports (s : St) (h : VPorts G v s.dd) :
    Dfs (loseStep s).1 → VPorts G (mv G v (loseStep s).2) (loseStep s).1.dd := by
  unfold loseStep
  rcases hp : retPort s.dd with _ | ⟨d, p⟩
  · intro hd
    simp [Dfs, Sts.walk] at hd
  · intro _
    exact (retPort_vports G v h hp).2

theorem dispStep_vports (x : ℕ) (s : St) (O : Multiset (ℕ × St)) (h : VPorts G v s.dd) :
    Dfs (dispStep (G.degree v) (rv G v) x s O).1 →
      VPorts G (mv G v (dispStep (G.degree v) (rv G v) x s O).2)
        (dispStep (G.degree v) (rv G v) x s O).1.dd := by
  have hr := (rule_vports G v x s.dd (dispO O s) h).1
  dsimp only [dispStep]
  split_ifs
  · intro hd
    simp [Dfs, Sts.walk] at hd
  · rcases hq : IDDFS.rule (G.degree v) (rv G v) (x, s.dd) (dispO O s) with ⟨d', a⟩
    rw [hq] at hr
    cases a <;> exact fun _ => hr

theorem walkStep_vports (x : ℕ) (s : St) (O : Multiset (ℕ × St)) (h : VPorts G v s.dd) :
    Dfs (walkStep (G.degree v) (rv G v) x s O).1 →
      VPorts G (mv G v (walkStep (G.degree v) (rv G v) x s O).2)
        (walkStep (G.degree v) (rv G v) x s O).1.dd := by
  dsimp only [walkStep]
  split_ifs
  · exact loseStep_vports G v _ h
  · intro hd
    simp [Dfs, Sts.walk] at hd
  · rcases hi : ident O s with _ | y
    · exact fun _ => h
    · dsimp only
      have hr := (rule_vports G v x s.dd
        ({(y, ({ set := true } : IDDFS.St))} : Multiset (ℕ × IDDFS.St)) h).1
      rcases hq : IDDFS.rule (G.degree v) (rv G v) (x, s.dd)
          ({(y, ({ set := true } : IDDFS.St))} : Multiset (ℕ × IDDFS.St)) with ⟨d', a⟩
      rw [hq] at hr
      cases a <;> exact fun _ => hr

end graph

/-! ## The outcomes of a candidate's step -/

section steps

variable (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St))

/-- **A candidate's step** either starts the global walk (at home, in slot 0, staying), or
leaves it a candidate or a non-candidate (no DFS record in use). -/
theorem candStep_out (hc : s.sts.cand = true) :
    (candStep deg arr x s O = (startWalk x (resident deg O s), .stay) ∧ s.away = false ∧
      s.rd % 3 = 0 ∧ allSeen deg s.seen = true) ∨
    ¬ Dfs (candStep deg arr x s O).1 := by
  have hnd : ∀ t : St, (t.sts = .sched ∨ t.sts = .nonc ∨ t.sts = s.sts) → ¬ Dfs t := by
    intro t ht hd
    have hs : s.sts = .survey ∨ s.sts = .sched := by
      cases h : s.sts <;> simp_all [Sts.cand]
    unfold Dfs at hd
    rcases ht with ht | ht | ht <;> rw [ht] at hd
    · simp [Sts.walk] at hd
    · simp [Sts.walk] at hd
    · rcases hs with hs | hs <;> rw [hs] at hd <;> simp [Sts.walk] at hd
  have hcb : ¬ Dfs (comeBack s (atNbr deg x s O)) := by
    rcases comeBack_sts s (atNbr deg x s O) with h1 | h1
    · exact hnd _ (Or.inl h1)
    · rcases atNbr_sts deg x s O with h2 | h2
      · exact hnd _ (Or.inr (Or.inl (h1.trans h2)))
      · exact hnd _ (Or.inr (Or.inr (h1.trans h2)))
  have hch : ¬ Dfs (candHome deg x (resident deg O s) O) := by
    rcases candHome_sts deg x (resident deg O s) O with h1 | h1
    · exact hnd _ (Or.inr (Or.inl h1))
    · exact hnd _ (Or.inr (Or.inr h1))
  dsimp only [candStep]
  split_ifs <;> first
    | exact Or.inr hcb
    | exact Or.inr hch
    | exact Or.inl ⟨rfl, by simpa using ‹¬ s.away = true›, ‹s.rd % 3 = 0›,
        by simpa [resident] using ‹allSeen deg (resident deg O s).seen = true›⟩
    | exact Or.inr (hnd _ (Or.inr (Or.inr rfl)))
    | exact Or.inr (hnd _ (Or.inl rfl))

/-- A dispersal walker that stays one keeps its table and its `seen` bits, and its DFS record
stays unsettled. -/
theorem dispStep_init (h : (dispStep deg arr x s O).1.sts = .init) :
    (dispStep deg arr x s O).1.tab = s.tab ∧ (dispStep deg arr x s O).1.seen = s.seen ∧
      (dispStep deg arr x s O).1.dd.set = false := by
  dsimp only [dispStep] at h ⊢
  split_ifs at h ⊢ with hset
  rcases hq : IDDFS.rule deg arr (x, s.dd) (dispO O s) with ⟨d', a⟩
  rw [hq] at hset
  have hf : d'.set = false := by simpa using hset
  cases a <;> exact ⟨rfl, rfl, hf⟩

end steps

section step

variable (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St))

theorem step_init (h : me.2.sts = .init) (h' : (step deg arr me O).1.sts = .init) :
    (step deg arr me O).1.tab = me.2.tab ∧ (step deg arr me O).1.seen = me.2.seen ∧
      (me.2.dd.set = false → (step deg arr me O).1.dd.set = false) := by
  have hs : step deg arr me O =
      if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay) := by
    unfold step
    rw [h]
  rw [hs] at h' ⊢
  split_ifs at h' ⊢
  · obtain ⟨h1, h2, h3⟩ := dispStep_init deg arr me.1 me.2 O h'
    exact ⟨h1, h2, fun _ => h3⟩
  · exact ⟨rfl, rfl, id⟩

end step

section graph2

variable (G : PortGraph (Fin n) D) (v : Fin n)

theorem candStep_vports (x : ℕ) (s : St) (O : Multiset (ℕ × St)) (hc : s.sts.cand = true) :
    Dfs (candStep (G.degree v) (rv G v) x s O).1 →
      VPorts G (mv G v (candStep (G.degree v) (rv G v) x s O).2)
        (candStep (G.degree v) (rv G v) x s O).1.dd := by
  rcases candStep_out (G.degree v) (rv G v) x s O hc with ⟨he, -⟩ | hn
  · rw [he]
    exact fun _ => (vports_md G _ rfl).2 trivial
  · exact fun hd => absurd hd hn

/-- **Every step keeps valid ports.** -/
theorem step_vports (me : ℕ × St) (O : Multiset (ℕ × St)) (h : Dfs me.2 → VPorts G v me.2.dd) :
    Dfs (step (G.degree v) (rv G v) me O).1 →
      VPorts G (mv G v (step (G.degree v) (rv G v) me O).2)
        (step (G.degree v) (rv G v) me O).1.dd := by
  cases hst : me.2.sts with
  | init =>
    have hv := h (Or.inl hst)
    have hs : step (G.degree v) (rv G v) me O = if me.2.rd % 3 = 0 then
        dispStep (G.degree v) (rv G v) me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs]
    split_ifs
    · exact dispStep_vports G v me.1 me.2 O hv
    · exact fun _ => hv
  | survey =>
    have hs : step (G.degree v) (rv G v) me O = candStep (G.degree v) (rv G v) me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs]
    exact candStep_vports G v me.1 me.2 O (by rw [hst]; rfl)
  | sched =>
    have hs : step (G.degree v) (rv G v) me O = candStep (G.degree v) (rv G v) me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs]
    exact candStep_vports G v me.1 me.2 O (by rw [hst]; rfl)
  | nonc =>
    have hs : step (G.degree v) (rv G v) me O = (resident (G.degree v) O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs]
    intro hd
    simp [Dfs, resident, hst, Sts.walk] at hd
  | lead =>
    have hs : step (G.degree v) (rv G v) me O =
        (if me.1 < (resident (G.degree v) O me.2).mx then
          { resident (G.degree v) O me.2 with sts := .nonc }
         else resident (G.degree v) O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs]
    intro hd
    split_ifs at hd <;> simp [Dfs, resident, hst, Sts.walk] at hd
  | gwalk =>
    have hv := h (Or.inr (by rw [hst]; rfl))
    have hs : step (G.degree v) (rv G v) me O = if me.2.rd % 3 = 0 then
        walkStep (G.degree v) (rv G v) me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs]
    split_ifs
    · exact walkStep_vports G v me.1 me.2 O hv
    · exact fun _ => hv
  | lose =>
    have hv := h (Or.inr (by rw [hst]; rfl))
    have hs : step (G.degree v) (rv G v) me O =
        if me.2.rd % 3 = 0 then loseStep me.2 else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs]
    split_ifs
    · exact loseStep_vports G v me.2 hv
    · exact fun _ => hv

end graph2

/-! ## Reading the co-located agents -/

theorem getD_range_map (deg j : ℕ) (f : ℕ → ℕ) :
    ((List.range deg).map f).getD j 0 = if j < deg then f j else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : j < deg
  · rw [List.getElem?_range h, ite_eq_left h]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega), ite_eq_right h]
    rfl

/-- What a resident records under the port `j`: its old entry, or the label of a visitor whose
port back is `j`. -/
theorem resident_tab {deg : ℕ} {O : Multiset (ℕ × St)} {s : St} {j y : ℕ}
    (h : (resident deg O s).tab.getD j 0 = y + 1) :
    s.tab.getD j 0 = y + 1 ∨ ∃ a ∈ O, isVis a = true ∧ a.2.back = j ∧ a.1 = y := by
  simp only [resident, getD_range_map] at h
  by_cases hj : j < deg
  · rw [ite_eq_left hj] at h
    by_cases h0 : s.tab.getD j 0 = 0
    · rw [ite_eq_left h0] at h
      right
      unfold visLab at h
      by_cases hv : ∃ a ∈ O, isVis a = true ∧ a.2.back = j
      · rw [dite_eq_left hv] at h
        obtain ⟨hm, hv1, hv2⟩ := Classical.choose_spec hv
        exact ⟨_, hm, hv1, hv2, by omega⟩
      · rw [dite_eq_right hv] at h
        omega
    · rw [ite_eq_right h0] at h
      exact Or.inl h
  · rw [ite_eq_right hj] at h
    omega

/-- A known entry of a resident's table is kept. -/
theorem resident_tab_keep {deg : ℕ} {O : Multiset (ℕ × St)} {s : St} {j : ℕ} (hj : j < deg)
    (h : s.tab.getD j 0 ≠ 0) : (resident deg O s).tab.getD j 0 = s.tab.getD j 0 := by
  simp only [resident, getD_range_map, hj, h, ↓reduceIte]

theorem mem_kobs {lab : Fin k → ℕ} {pos : Fin k → Fin n} {rc : Fin k → St} {i : Fin k}
    {a : ℕ × St} :
    a ∈ kobs lab pos rc i ↔ ∃ j, j ≠ i ∧ pos j = pos i ∧ (lab j, rc j) = a := by
  simp [kobs, and_assoc]

theorem owner_spec {O : Multiset (ℕ × St)} {a : ℕ × St} (h : owner O = some a) :
    a ∈ O ∧ isOwner a = true := by
  unfold owner at h
  by_cases hx : ∃ a ∈ O, isOwner a = true
  · rw [dite_eq_left hx] at h
    obtain rfl := Option.some.inj h
    exact Classical.choose_spec hx
  · rw [dite_eq_right hx] at h
    exact absurd h (by simp)

theorem ident_none {O : Multiset (ℕ × St)} {s : St} (ho : owner O = none) :
    ident O s = if s.hm = 0 then none else some (s.hm - 1) := by
  unfold ident
  rw [ho]

theorem ident_some {O : Multiset (ℕ × St)} {s : St} {a : ℕ × St} (ho : owner O = some a) :
    ident O s = some a.1 := by
  unfold ident
  rw [ho]

/-- The identity of a node is an owner's label, or the label the agent carries. -/
theorem ident_cases {O : Multiset (ℕ × St)} {s : St} {y : ℕ} (h : ident O s = some y) :
    (∃ a ∈ O, isOwner a = true ∧ y = a.1) ∨ y + 1 = s.hm := by
  rcases ho : owner O with _ | a
  · rw [ident_none ho] at h
    by_cases h0 : s.hm = 0
    · rw [ite_eq_left h0] at h
      cases h
    · rw [ite_eq_right h0] at h
      cases h
      exact Or.inr (by omega)
  · rw [ident_some ho] at h
    cases h
    exact Or.inl ⟨a, (owner_spec ho).1, (owner_spec ho).2, rfl⟩

theorem curHm_cases (O : Multiset (ℕ × St)) (s : St) :
    curHm O s = 0 ∨ curHm O s = s.hm ∨ ∃ a ∈ O, isOwner a = true ∧ curHm O s = a.1 + 1 := by
  unfold curHm
  rcases ho : owner O with _ | a
  · rw [ident_none ho]
    by_cases h0 : s.hm = 0
    · rw [ite_eq_left h0]
      exact Or.inl rfl
    · rw [ite_eq_right h0]
      exact Or.inr (Or.inl (show s.hm - 1 + 1 = s.hm by omega))
  · rw [ident_some ho]
    exact Or.inr (Or.inr ⟨a, (owner_spec ho).1, (owner_spec ho).2, rfl⟩)

theorem hmOf_cases (O : Multiset (ℕ × St)) (p : ℕ) :
    hmOf O p = 0 ∨ ∃ a ∈ O, isOwner a = true ∧ hmOf O p = a.2.tab.getD p 0 := by
  unfold hmOf
  rcases ho : owner O with _ | a
  · exact Or.inl rfl
  · exact Or.inr ⟨a, (owner_spec ho).1, (owner_spec ho).2, rfl⟩

theorem walk_of_cand {s : St} (h : s.sts.cand = true) : s.sts.walk = false := by
  cases hs : s.sts <;> simp_all [Sts.cand, Sts.walk]

theorem ne_init_of_cand {s : St} (h : s.sts.cand = true) : s.sts ≠ .init := by
  intro e
  rw [e] at h
  exact absurd h (by decide)

theorem walk_of_home {s : St} (h : s.sts.home = true) : s.sts.walk = false := by
  cases hs : s.sts <;> simp_all [Sts.home, Sts.walk]

theorem ne_init_of_home {s : St} (h : s.sts.home = true) : s.sts ≠ .init := by
  intro e
  rw [e] at h
  exact absurd h (by decide)

/-! ## Who writes the tables -/

section tabs

variable (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St))

theorem atNbr_tab : (atNbr deg x s O).tab = s.tab := by
  unfold atNbr
  split_ifs
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl

theorem candHome_tab : (candHome deg x s O).tab = s.tab := by
  unfold candHome
  split_ifs <;> rfl

theorem loseStep_tab : (loseStep s).1.tab = s.tab := by
  unfold loseStep
  split <;> rfl

theorem walkStep_tab : (walkStep deg arr x s O).1.tab = s.tab := by
  dsimp only [walkStep]
  split_ifs
  · exact loseStep_tab _
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem dispStep_tab : (dispStep deg arr x s O).1.tab = s.tab := by
  dsimp only [dispStep]
  split_ifs
  · rfl
  · split <;> rfl

/-- A candidate keeps its table, or records as a resident at home. -/
theorem candStep_tab :
    (candStep deg arr x s O).1.tab = s.tab ∨
      (s.away = false ∧ (candStep deg arr x s O).1.tab = (resident deg O s).tab) := by
  dsimp only [candStep]
  split_ifs <;> first
    | exact Or.inl (atNbr_tab deg x s O)
    | exact Or.inl rfl
    | exact Or.inr ⟨by simpa using ‹¬ s.away = true›, candHome_tab deg x _ O⟩
    | exact Or.inr ⟨by simpa using ‹¬ s.away = true›, rfl⟩

end tabs

section tabstep

variable (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St))

/-- **Only a resident at home writes its table, and only from its visitors.** -/
theorem step_tab {sl : ℕ} (hok : AwayOK sl me.2) {j y : ℕ}
    (h : (step deg arr me O).1.tab.getD j 0 = y + 1) :
    me.2.tab.getD j 0 = y + 1 ∨
      (me.2.sts ≠ .init ∧ me.2.away = false ∧ me.2.sts.walk = false ∧
        ∃ a ∈ O, isVis a = true ∧ a.2.back = j ∧ a.1 = y) := by
  cases hst : me.2.sts with
  | init =>
    have hs : step deg arr me O =
        if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    split_ifs at h
    · rw [dispStep_tab] at h
      exact Or.inl h
    · exact Or.inl h
  | survey =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at h
    rcases candStep_tab deg arr me.1 me.2 O with e | ⟨hna, e⟩
    · rw [e] at h
      exact Or.inl h
    · rw [e] at h
      rcases resident_tab h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨by decide, hna, rfl, h'⟩
  | sched =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at h
    rcases candStep_tab deg arr me.1 me.2 O with e | ⟨hna, e⟩
    · rw [e] at h
      exact Or.inl h
    · rw [e] at h
      rcases resident_tab h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨by decide, hna, rfl, h'⟩
  | nonc =>
    have hna : me.2.away = false := hok.away_false (by rw [hst]; rfl) (by rw [hst]; rfl)
    have hs : step deg arr me O = (resident deg O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    rcases resident_tab h with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨by decide, hna, rfl, h'⟩
  | lead =>
    have hna : me.2.away = false := hok.away_false (by rw [hst]; rfl) (by rw [hst]; rfl)
    have hs : step deg arr me O =
        (if me.1 < (resident deg O me.2).mx then { resident deg O me.2 with sts := .nonc }
         else resident deg O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    have h2 : (resident deg O me.2).tab.getD j 0 = y + 1 := by
      split_ifs at h <;> exact h
    rcases resident_tab h2 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨by decide, hna, rfl, h'⟩
  | gwalk =>
    have hs : step deg arr me O =
        if me.2.rd % 3 = 0 then walkStep deg arr me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    split_ifs at h
    · rw [walkStep_tab] at h
      exact Or.inl h
    · exact Or.inl h
  | lose =>
    have hs : step deg arr me O = if me.2.rd % 3 = 0 then loseStep me.2 else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    split_ifs at h
    · rw [loseStep_tab] at h
      exact Or.inl h
    · exact Or.inl h

end tabstep

/-! ## How `hm` is set -/

/-- **How a step sets `hm`**: cleared; kept while a walker stays; the owner's label while
staying; the owner's table entry for the port the agent leaves by; or the agent's own label
when it starts its walk at home. -/
def HmStep (x : ℕ) (s : St) (O : Multiset (ℕ × St)) (r : St × AgentAct ℕ) : Prop :=
  r.1.hm = 0 ∨
  (r.2 = .stay ∧ r.1.hm = s.hm ∧ (s.sts = .init ∨ s.sts = .gwalk)) ∨
  (r.2 = .stay ∧ ∃ a ∈ O, isOwner a = true ∧ r.1.hm = a.1 + 1) ∨
  (∃ p, r.2 = .leave p ∧ ∃ a ∈ O, isOwner a = true ∧ r.1.hm = a.2.tab.getD p 0) ∨
  (r.2 = .stay ∧ r.1.hm = x + 1 ∧ s.sts.cand = true ∧ s.away = false)

theorem hmStep_cur {x : ℕ} {s s' : St} {O : Multiset (ℕ × St)}
    (hs : s.sts = .init ∨ s.sts = .gwalk) (h : s'.hm = curHm O s) :
    HmStep x s O (s', .stay) := by
  rcases curHm_cases O s with e | e | ⟨a, ha, ho, e⟩
  · exact Or.inl (h.trans e)
  · exact Or.inr (Or.inl ⟨rfl, h.trans e, hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, a, ha, ho, h.trans e⟩))

theorem hmStep_of {x : ℕ} {s s' : St} {O : Multiset (ℕ × St)} {p : ℕ} (h : s'.hm = hmOf O p) :
    HmStep x s O (s', .leave p) := by
  rcases hmOf_cases O p with e | ⟨a, ha, ho, e⟩
  · exact Or.inl (h.trans e)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, rfl, a, ha, ho, h.trans e⟩)))

theorem hmStep_keep {x : ℕ} {s : St} {O : Multiset (ℕ × St)}
    (hs : s.sts = .init ∨ s.sts = .gwalk) : HmStep x s O (s, .stay) :=
  Or.inr (Or.inl ⟨rfl, rfl, hs⟩)

section hms

variable (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St))

theorem loseStep_not_rd (hs : s.sts = .lose) :
    ¬ ((loseStep s).1.sts = .init ∨ (loseStep s).1.sts = .gwalk) := by
  unfold loseStep
  split <;> simp [hs]

theorem dispStep_hm (hs : s.sts = .init) : HmStep x s O (dispStep deg arr x s O) := by
  dsimp only [dispStep]
  split_ifs
  · exact Or.inl rfl
  · rcases hq : IDDFS.rule deg arr (x, s.dd) (dispO O s) with ⟨d', a⟩
    cases a with
    | leave p => exact hmStep_of rfl
    | stay => exact hmStep_cur (Or.inl hs) rfl
    | terminate => exact hmStep_cur (Or.inl hs) rfl

theorem walkStep_hm (hs : s.sts = .gwalk)
    (h : (walkStep deg arr x s O).1.sts = .init ∨ (walkStep deg arr x s O).1.sts = .gwalk) :
    HmStep x s O (walkStep deg arr x s O) := by
  dsimp only [walkStep] at h ⊢
  split_ifs at h ⊢
  · exact absurd h (loseStep_not_rd _ rfl)
  · exact Or.inl rfl
  · rcases hi : ident O s with _ | y
    · exact hmStep_keep (Or.inr hs)
    · have hst : ∀ s' : St, s'.hm = y + 1 → HmStep x s O (s', .stay) := by
        intro s' e
        rcases ident_cases hi with ⟨a, ha, ho, ey⟩ | ey
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, a, ha, ho, e.trans (by rw [ey])⟩))
        · exact Or.inr (Or.inl ⟨rfl, e.trans ey, Or.inr hs⟩)
      dsimp only
      rcases hq : IDDFS.rule deg arr (x, s.dd)
          ({(y, ({ set := true } : IDDFS.St))} : Multiset (ℕ × IDDFS.St)) with ⟨d', a⟩
      cases a with
      | leave p => exact hmStep_of rfl
      | stay => exact hst _ rfl
      | terminate => exact hst _ rfl

theorem candStep_hm (hc : s.sts.cand = true)
    (h : (candStep deg arr x s O).1.sts = .init ∨ (candStep deg arr x s O).1.sts = .gwalk) :
    HmStep x s O (candStep deg arr x s O) := by
  rcases candStep_out deg arr x s O hc with ⟨he, hna, -⟩ | hn
  · rw [he]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hc, hna⟩)))
  · exact absurd (h.elim Or.inl (fun e => Or.inr (by simp [e, Sts.walk]))) hn

end hms

section hmstep

variable (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St))

/-- **Every step of an agent that is a dispersal walker or a global walker afterwards sets
`hm` in one of the ways of `HmStep`.** -/
theorem step_hm (h : (step deg arr me O).1.sts = .init ∨ (step deg arr me O).1.sts = .gwalk) :
    HmStep me.1 me.2 O (step deg arr me O) := by
  cases hst : me.2.sts with
  | init =>
    have hs : step deg arr me O =
        if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs]
    split_ifs
    · exact dispStep_hm deg arr me.1 me.2 O hst
    · exact hmStep_keep (Or.inl hst)
  | survey =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at h ⊢
    exact candStep_hm deg arr me.1 me.2 O (by rw [hst]; rfl) h
  | sched =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at h ⊢
    exact candStep_hm deg arr me.1 me.2 O (by rw [hst]; rfl) h
  | nonc =>
    have hs : step deg arr me O = (resident deg O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    exfalso
    simp [resident, hst] at h
  | lead =>
    have hs : step deg arr me O =
        (if me.1 < (resident deg O me.2).mx then { resident deg O me.2 with sts := .nonc }
         else resident deg O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    exfalso
    split_ifs at h <;> simp [resident, hst] at h
  | gwalk =>
    have hs : step deg arr me O =
        if me.2.rd % 3 = 0 then walkStep deg arr me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h ⊢
    split_ifs at h ⊢
    · exact walkStep_hm deg arr me.1 me.2 O hst h
    · exact hmStep_keep (Or.inr hst)
  | lose =>
    have hs : step deg arr me O = if me.2.rd % 3 = 0 then loseStep me.2 else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    exfalso
    split_ifs at h
    · exact loseStep_not_rd me.2 hst h
    · simp [hst] at h

end hmstep

/-! ## In the run -/

namespace KRun

variable (R : KRun n D k)

/-- **Valid ports in every round**, for every dispersal walker and global walker. -/
theorem vports : ∀ (t : ℕ) (i : Fin k), Dfs (R.rc t i) → VPorts R.G (R.pos t i) (R.rc t i).dd
  | 0, i, _ => by
    rw [R.hinit]
    simp [VPorts]
  | t + 1, i, h => by
    have hs := step_vports R.G (R.pos t i) (R.lab i, R.rc t i) (kobs R.lab (R.pos t) (R.rc t) i)
      (vports t i)
    rw [R.rc_succ] at h
    rw [R.rc_succ, R.pos_succ]
    unfold kout at h ⊢
    rw [rule_fst] at h ⊢
    rw [rule_act]
    exact hs h

/-- **The record of a dispersal walker**: empty table, nothing `seen`, DFS record unsettled. -/
theorem init_rec : ∀ (t : ℕ) (i : Fin k), (R.rc t i).sts = .init →
    (R.rc t i).tab = [] ∧ (R.rc t i).seen = 0 ∧ (R.rc t i).dd.set = false
  | 0, i, _ => by
    rw [R.hinit]
    exact ⟨rfl, rfl, rfl⟩
  | t + 1, i, h => by
    have h0 : (R.rc t i).sts = .init := by
      by_contra hc
      exact R.ne_init_succ hc h
    obtain ⟨a1, a2, a3⟩ := init_rec t i h0
    rw [R.rc_succ] at h ⊢
    unfold kout at h ⊢
    rw [rule_fst] at h ⊢
    obtain ⟨b1, b2, b3⟩ := step_init (R.G.degree (R.pos t i)) (rv R.G (R.pos t i))
      (R.lab i, R.rc t i) (kobs R.lab (R.pos t) (R.rc t) i) h0 h
    exact ⟨b1.trans a1, b2.trans a2, b3 a3⟩

theorem sts_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).sts =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.sts := by
  rw [R.rc_succ]
  unfold kout
  rw [rule_sts]

theorem hm_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).hm =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.hm := by
  rw [R.rc_succ]
  exact (congrArg St.hm (rule_fst _ _ _ _)).trans rfl

theorem tab_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).tab =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.tab := by
  rw [R.rc_succ]
  exact (congrArg St.tab (rule_fst _ _ _ _)).trans rfl

theorem pos_succ' (t : ℕ) (i : Fin k) : R.pos (t + 1) i =
    mv R.G (R.pos t i) (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).2 :=
  R.pos_succ t i

/-- **An owner among the agents co-located with `w`** is an agent out of the dispersion whose
home is `w`'s node. -/
theorem owner_at {t : ℕ} {w : Fin k} {a : ℕ × St} (ha : a ∈ kobs R.lab (R.pos t) (R.rc t) w)
    (ho : isOwner a = true) :
    ∃ o, o ≠ w ∧ R.pos t o = R.pos t w ∧ a = (R.lab o, R.rc t o) ∧ (R.rc t o).sts ≠ .init ∧
      R.home t o = R.pos t w := by
  obtain ⟨o, hne, hpo, rfl⟩ := mem_kobs.1 ha
  have h1 : (R.rc t o).sts.home = true ∧ (R.rc t o).away = false := by
    simpa [isOwner] using ho
  exact ⟨o, hne, hpo, rfl, ne_init_of_home h1.1,
    (R.home_eq_pos (walk_of_home h1.1) h1.2).trans hpo⟩

/-- **Neighbour tables are truthful** (N2): an entry `y + 1` under the port `j` of an agent
out of the dispersion means that the agent labelled `y` is out of the dispersion and has its
home behind the port `j` of that agent's home. -/
theorem tab_ok : ∀ (t : ℕ) (o : Fin k), (R.rc t o).sts ≠ .init → ∀ j y,
    (R.rc t o).tab.getD j 0 = y + 1 →
    ∃ u, (R.rc t u).sts ≠ .init ∧ R.lab u = y ∧ R.home t u = nb R.G (R.home t o) j
  | 0, o, h, _, _, _ => by
    rw [R.hinit] at h
    exact (h rfl).elim
  | t + 1, o, h, j, y, hj => by
    rw [R.tab_succ] at hj
    rcases step_tab (R.G.degree (R.pos t o)) (rv R.G (R.pos t o)) (R.lab o, R.rc t o)
      (kobs R.lab (R.pos t) (R.rc t) o) (R.away_ok t o) hj with
      h1 | ⟨hni, hna, hw, a, ha, hv, hb, hl⟩
    · have h1' : (R.rc t o).tab.getD j 0 = y + 1 := h1
      by_cases h0 : (R.rc t o).sts = .init
      · rw [(R.init_rec t o h0).1] at h1'
        simp at h1'
      · obtain ⟨u, hu, hlu, hh⟩ := tab_ok t o h0 j y h1'
        exact ⟨u, R.ne_init_succ hu, hlu, by rw [R.home_succ hu, R.home_succ h0]; exact hh⟩
    · have hni' : (R.rc t o).sts ≠ .init := hni
      have hna' : (R.rc t o).away = false := hna
      have hw' : (R.rc t o).sts.walk = false := hw
      obtain ⟨u, -, hpu, rfl⟩ := mem_kobs.1 ha
      have hv' : (R.rc t u).sts.cand = true ∧ (R.rc t u).away = true := by
        simpa [isVis] using hv
      have hb' : (R.rc t u).back = j := hb
      have hniu := ne_init_of_cand hv'.1
      refine ⟨u, R.ne_init_succ hniu, hl, ?_⟩
      rw [R.home_succ hniu, R.home_succ hni']
      show homeAt R.G (R.pos t u) (R.rc t u) = nb R.G (homeAt R.G (R.pos t o) (R.rc t o)) j
      rw [homeAt_away R.G _ (walk_of_cand hv'.1) hv'.2, homeAt_of R.G _ hw' hna', hpu, hb']

/-- **The identity a walker carries is truthful** (N3): a dispersal walker or global walker
with `hm = y + 1` stands on the home of the agent labelled `y`, which is out of the
dispersion. -/
theorem hm_ok : ∀ (t : ℕ) (w : Fin k), ((R.rc t w).sts = .init ∨ (R.rc t w).sts = .gwalk) →
    (R.rc t w).hm ≠ 0 →
    ∃ u, (R.rc t u).sts ≠ .init ∧ R.lab u + 1 = (R.rc t w).hm ∧ R.home t u = R.pos t w
  | 0, w, _, h => by
    rw [R.hinit] at h
    exact (h rfl).elim
  | t + 1, w, hr, h => by
    rw [R.sts_succ] at hr
    rw [R.hm_succ] at h ⊢
    rw [R.pos_succ']
    have hs := step_hm (R.G.degree (R.pos t w)) (rv R.G (R.pos t w)) (R.lab w, R.rc t w)
      (kobs R.lab (R.pos t) (R.rc t) w) hr
    generalize step (R.G.degree (R.pos t w)) (rv R.G (R.pos t w)) (R.lab w, R.rc t w)
      (kobs R.lab (R.pos t) (R.rc t) w) = X at hs h ⊢
    rcases hs with h0 | ⟨ha, hk, hrd⟩ | ⟨ha, a, hao, ho, hk⟩ | ⟨p, ha, a, hao, ho, hk⟩ |
      ⟨ha, hk, hc, hna⟩
    · exact absurd h0 h
    · obtain ⟨u, hu, hl, hh⟩ := hm_ok t w hrd (fun e => h (hk.trans e))
      refine ⟨u, R.ne_init_succ hu, hl.trans hk.symm, ?_⟩
      rw [R.home_succ hu, ha]
      exact hh
    · obtain ⟨o, -, -, rfl, hno, hho⟩ := R.owner_at hao ho
      refine ⟨o, R.ne_init_succ hno, hk.symm, ?_⟩
      rw [R.home_succ hno, ha]
      exact hho
    · obtain ⟨o, -, -, rfl, hno, hho⟩ := R.owner_at hao ho
      have hne : (R.rc t o).tab.getD p 0 ≠ 0 := fun e => h (hk.trans e)
      obtain ⟨y, hy⟩ : ∃ y, (R.rc t o).tab.getD p 0 = y + 1 :=
        ⟨(R.rc t o).tab.getD p 0 - 1, by omega⟩
      obtain ⟨u, hu, hl, hh⟩ := R.tab_ok t o hno p y hy
      refine ⟨u, R.ne_init_succ hu, by rw [hl]; exact (hk.trans hy).symm, ?_⟩
      rw [R.home_succ hu, hh, hho, ha]
      rfl
    · have hc' : (R.rc t w).sts.cand = true := hc
      have hniw := ne_init_of_cand hc'
      refine ⟨w, R.ne_init_succ hniw, hk.symm, ?_⟩
      rw [R.home_succ hniw, ha]
      exact R.home_eq_pos (walk_of_cand hc') hna

end KRun

end MobilityMatters.Survey.LeaderElectionAgents.K24
