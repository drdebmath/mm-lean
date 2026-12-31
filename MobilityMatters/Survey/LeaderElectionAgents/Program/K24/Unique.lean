module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Ident

@[expose] public section

/-!
# The K24 program: node identity, part B (hub task 2006, contract file (e))

The rest of the node-identity scheme of `Ident.lean`, which replaces the paper's home marks
(Lemma 12 of [Kshemkalyani2024AgentLE]).  One induction over the rounds (`KRun.uniq`) proves two
facts together:

* **homes are unique** (N1, `KRun.Uniq`, `KRun.home_inj`): two distinct agents out of the
  dispersion never have the same home.  A dispersal walker settles only where it reads no
  identity, and that node is nobody's home (`KRun.no_home`).  Two walkers never settle at the
  same node in the same round: they run in step (`KRun.par_sync`), and only the smallest label
  settles;
* **a reader on the home of an away walker carries its label** (N4, `KRun.HmWalk`,
  `KRun.hm_walk`).  Let `u` be a global walker (`gwalk`, `lose`).  A dispersal walker or global
  walker on the home of `u` has `hm = 1 + label u`.  Either it came from a neighbour of that
  home, or it stood there when `u` left.  Every neighbour of that home is a permanent resident
  whose table names `u` (N5).

Supporting facts, each with its own induction:

* a candidate on a visit stands behind the port it left by (`KRun.visit_ok`);
* a walker has seen every port of its home (`KRun.walk_seen`);
* a seen port leads to a non-candidate whose table has an entry back (`KRun.seen_ok`).  Once
  homes are unique, that entry names the candidate (N5, `KRun.seen_tab`).

The payoff for the walkers is `KRun.ident_home` and `KRun.ident_none_home`.  In slot 0, a reader
on the home of an agent out of the dispersion reads that agent's label as the node's identity.  A
reader that reads no identity stands on nobody's home.

| object | Lean name | status |
|---|---|---|
| a reader of the node's identity | `Reader` | DEFINED |
| how a reader's step sets `hm` | `step_rd_cases` | PROVED |
| what settling needs | `step_init_settle`, `KRun.settle_at` | PROVED |
| dispersal walkers run in step | `KRun.par_sync` | PROVED |
| a candidate on a visit stands behind its port | `KRun.visit_ok` | PROVED |
| a walker has seen every port of its home | `KRun.walk_seen` | PROVED |
| a seen port leads to a non-candidate with an entry back | `KRun.seen_ok` | PROVED |
| homes unique (N1) and the hand-over to readers (N4), jointly | `KRun.Uniq`, `KRun.HmWalk`, `KRun.uniq` | DEFINED / PROVED |
| homes unique (N1, part of Lemma 12) | `KRun.home_inj` | PROVED |
| a reader on an away walker's home carries its label (N4, part of Lemma 12) | `KRun.hm_walk` | PROVED |
| a seen port: the neighbour's table names the candidate (N5, part of Lemma 12) | `KRun.seen_tab` | PROVED |
| a reader in slot 0 reads the identity of its node right | `KRun.ident_home`, `KRun.ident_none_home` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv mv nb_back rv_rv)

variable {n D k : ℕ}

/-! ## Readers and small facts -/

/-- A **reader** of the node's identity: a dispersal walker or a global walker. -/
def Reader (s : St) : Prop := s.sts = .init ∨ s.sts = .gwalk

theorem reader_dfs {s : St} (h : Reader s) : Dfs s :=
  h.elim Or.inl (fun e => Or.inr (by rw [e]; rfl))

theorem nf_of_reader {s : St} (h : Reader s) : ¬ Frozen s := by
  rintro (e | e) <;> rcases h with h | h <;> exact absurd (h.symm.trans e) (by decide)

theorem nf_of_init {s : St} (h : s.sts = .init) : ¬ Frozen s := nf_of_reader (Or.inl h)

theorem nf_of_cand {s : St} (h : s.sts.cand = true) : ¬ Frozen s := by
  rintro (e | e) <;> rw [e] at h <;> exact absurd h (by decide)

theorem ne_init_of_walk {s : St} (h : s.sts.walk = true) : s.sts ≠ .init := by
  intro e
  rw [e] at h
  exact absurd h (by decide)

theorem ne_init_of_nonc {s : St} (h : s.sts = .nonc) : s.sts ≠ .init := by
  rw [h]
  decide

theorem home_of_cand {s : St} (h : s.sts.cand = true) : s.sts.home = true := by
  cases hs : s.sts <;> simp_all [Sts.cand, Sts.home]

theorem home_of_nw {s : St} (h : s.sts ≠ .init) (hw : s.sts.walk = false) :
    s.sts.home = true := by
  cases hs : s.sts <;> simp_all [Sts.home, Sts.walk]

theorem allSeen_bit {deg seen q : ℕ} (h : allSeen deg seen = true) (hq : q < deg) :
    seen.testBit q = true := by
  simp only [allSeen, List.all_eq_true, List.mem_range] at h
  exact h q hq

theorem owner_ne_none {O : Multiset (ℕ × St)} {a : ℕ × St} (ha : a ∈ O)
    (ho : isOwner a = true) : owner O ≠ none := by
  intro h
  unfold owner at h
  rw [dite_eq_left (⟨a, ha, ho⟩ : ∃ a ∈ O, isOwner a = true)] at h
  cases h

theorem ident_none_hm {O : Multiset (ℕ × St)} {s : St} (h : ident O s = none) :
    owner O = none ∧ s.hm = 0 := by
  rcases ho : owner O with _ | a
  · refine ⟨rfl, ?_⟩
    by_contra h0
    rw [ident_none ho, ite_eq_right h0] at h
    cases h
  · rw [ident_some ho] at h
    cases h

theorem curHm_of_ident_none {O : Multiset (ℕ × St)} {s : St} (h : ident O s = none) :
    curHm O s = s.hm := by
  rw [(ident_none_hm h).2]
  unfold curHm
  rw [h]

theorem curHm_of_ident_some {O : Multiset (ℕ × St)} {s : St} {y : ℕ} (h : ident O s = some y) :
    curHm O s = y + 1 := by
  unfold curHm
  rw [h]

theorem curHm_of_none {O : Multiset (ℕ × St)} {s : St} (ho : owner O = none) (h : s.hm ≠ 0) :
    curHm O s = s.hm := by
  have e : ident O s = some (s.hm - 1) := by
    rw [ident_none ho, ite_eq_right h]
  rw [curHm_of_ident_some e]
  omega

theorem curHm_of_some {O : Multiset (ℕ × St)} {s : St} {a : ℕ × St} (ho : owner O = some a) :
    curHm O s = a.1 + 1 :=
  curHm_of_ident_some (ident_some ho)

theorem hmOf_of_some {O : Multiset (ℕ × St)} {a : ℕ × St} {p : ℕ} (ho : owner O = some a) :
    hmOf O p = a.2.tab.getD p 0 := by
  unfold hmOf
  rw [ho]

/-- A resident with a visitor whose port back is `j` (or a known entry `j`) has an entry `j`. -/
theorem resident_tab_ne {deg : ℕ} {O : Multiset (ℕ × St)} {s : St} {j : ℕ} (hj : j < deg)
    (h : (∃ a ∈ O, isVis a = true ∧ a.2.back = j) ∨ s.tab.getD j 0 ≠ 0) :
    (resident deg O s).tab.getD j 0 ≠ 0 := by
  simp only [resident, getD_range_map, hj, ↓reduceIte]
  by_cases h0 : s.tab.getD j 0 = 0
  · rw [ite_eq_left h0]
    unfold visLab
    rcases h with hv | hv
    · rw [dite_eq_left hv]
      exact Nat.succ_ne_zero _
    · exact absurd h0 hv
  · rw [ite_eq_right h0]
    exact h0

/-! ## Parts of a step -/

section steps

variable (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St))

theorem dispStep_seen : (dispStep deg arr x s O).1.seen = s.seen := by
  dsimp only [dispStep]
  split_ifs
  · rfl
  · split <;> rfl

theorem loseStep_seen : (loseStep s).1.seen = s.seen := by
  unfold loseStep
  split <;> rfl

theorem walkStep_seen : (walkStep deg arr x s O).1.seen = s.seen := by
  dsimp only [walkStep]
  split_ifs
  · exact loseStep_seen _
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem candHome_seen : (candHome deg x s O).seen = s.seen := by
  unfold candHome
  split_ifs <;> rfl

/-- On a visit, a bit is `seen` only for the port of the visit, and only when the owner of the
node is a non-candidate. -/
theorem atNbr_seen {q : ℕ} (h : (atNbr deg x s O).seen.testBit q = true) :
    s.seen.testBit q = true ∨ (q = s.op ∧ ∃ a ∈ O, isOwner a = true ∧ a.2.sts = .nonc) := by
  unfold atNbr at h
  split_ifs at h with h1
  · exact Or.inl h
  · rcases ho : owner O with _ | ⟨y, o⟩
    · rw [ho] at h
      exact Or.inl h
    · rw [ho] at h
      dsimp only at h
      split_ifs at h with h2 h3
      · rw [IDDFS.testBit_or_pow] at h
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h'.symm, (y, o), (owner_spec ho).1, (owner_spec ho).2, h2⟩
      · exact Or.inl h
      · exact Or.inl h

theorem candStep_seen {q : ℕ} (h : (candStep deg arr x s O).1.seen.testBit q = true) :
    s.seen.testBit q = true ∨
      (q = s.op ∧ s.away = true ∧ ∃ a ∈ O, isOwner a = true ∧ a.2.sts = .nonc) := by
  dsimp only [candStep] at h
  split_ifs at h with ha
  all_goals first
    | exact (atNbr_seen deg x s O h).elim Or.inl (fun h' => Or.inr ⟨h'.1, ha, h'.2⟩)
    | exact Or.inl h
    | (rw [candHome_seen] at h; exact Or.inl h)

theorem loseStep_cand (hs : s.sts.cand = false) : (loseStep s).1.sts.cand = false := by
  unfold loseStep
  split
  · exact hs
  · rfl

theorem walkStep_cand (hs : s.sts.cand = false) :
    (walkStep deg arr x s O).1.sts.cand = false := by
  dsimp only [walkStep]
  split_ifs
  · exact loseStep_cand _ rfl
  · rfl
  · split
    · exact hs
    · split <;> exact hs

/-- **A candidate away after its step** either did nothing, or left home now by a real port,
recording that port and the port back. -/
theorem candStep_visit (hc' : (candStep deg arr x s O).1.sts.cand = true)
    (ha' : (candStep deg arr x s O).1.away = true) :
    candStep deg arr x s O = (s, .stay) ∨
      (s.away = false ∧ (candStep deg arr x s O).2 = .leave (candStep deg arr x s O).1.op ∧
        (candStep deg arr x s O).1.back = arr (candStep deg arr x s O).1.op ∧
        (candStep deg arr x s O).1.op < deg) := by
  dsimp only [candStep] at hc' ha' ⊢
  split_ifs at hc' ha' ⊢
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨by simpa using ‹¬ s.away = true›, rfl, rfl, ‹(resident deg O s).pos < deg›⟩
    | exact Or.inr ⟨by simpa using ‹¬ s.away = true›, rfl, rfl,
        Nat.mod_lt _ ‹0 < deg ∧ hbit x (s.rd / 3 / deg) = true›.1⟩
    | (exfalso; simp [comeBack] at ha'; done)
    | (exfalso; simp [startWalk, Sts.cand] at hc'; done)
    | (exfalso; simp [resident] at ha'; exact absurd ha' ‹¬ s.away = true›)
    | (exfalso; simp [candHome_away, resident] at ha'; exact absurd ha' ‹¬ s.away = true›)

/-- A dispersal walker that stays one flips its parity bit. -/
theorem dispStep_par (h : (dispStep deg arr x s O).1.sts = .init) :
    (dispStep deg arr x s O).1.dd.par = !s.dd.par := by
  by_cases hset : (IDDFS.rule deg arr (x, s.dd) (dispO O s)).1.set = true
  · exfalso
    dsimp only [dispStep] at h
    rw [ite_eq_left hset] at h
    simp at h
  · have hp := IDDFS.rule_par (deg := deg) (arr := arr) (me := (x, s.dd)) (O := dispO O s)
    dsimp only [dispStep]
    rw [ite_eq_right hset]
    rcases hq : IDDFS.rule deg arr (x, s.dd) (dispO O s) with ⟨d', a⟩
    rw [hq] at hp
    cases a <;> exact hp

/-- **What settling needs**: a dispersal walker settles only where it reads no identity, and
only when its label is the smallest among the co-located dispersal walkers of its parity; it
stays, as a candidate. -/
theorem dispStep_settle (hs : s.sts = .init) (hset0 : s.dd.set = false)
    (h : (dispStep deg arr x s O).1.sts ≠ .init) :
    (dispStep deg arr x s O).2 = .stay ∧ (dispStep deg arr x s O).1.sts = .survey ∧
      (dispStep deg arr x s O).1.away = s.away ∧ ident O s = none ∧
      ∀ a ∈ O, a.2.sts = .init → a.2.dd.par = s.dd.par → x < a.1 := by
  by_cases hset : (IDDFS.rule deg arr (x, s.dd) (dispO O s)).1.set = true
  · obtain ⟨hl, hc, -⟩ :=
      IDDFS.IRun.rule_set_true (me := (x, s.dd)) (O := dispO O s) hset0 hset
    dsimp only [dispStep]
    rw [ite_eq_left hset]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rcases hi : ident O s with _ | y
      · rfl
      · exfalso
        have hm : (y, ({ set := true } : IDDFS.St)) ∈ dispO O s := by
          unfold dispO
          rw [hi]
          exact Multiset.mem_add.2 (Or.inl (Multiset.mem_singleton_self _))
        unfold IDDFS.sLab at hl
        rw [dite_eq_left (⟨_, hm, rfl⟩ : ∃ a ∈ dispO O s, a.2.set = true)] at hl
        cases hl
    · intro a ha hai hp
      have hm : (a.1, a.2.dd) ∈ dispO O s := by
        unfold dispO
        exact Multiset.mem_add.2
          (Or.inr (Multiset.mem_map.2 ⟨a, Multiset.mem_filter.2 ⟨ha, hai⟩, rfl⟩))
      exact hc _ hm hp
  · exfalso
    apply h
    dsimp only [dispStep]
    rw [ite_eq_right hset]
    split <;> exact hs

end steps

/-! ## One step -/

section step

variable (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St))

theorem step_nonc (h : me.2.sts = .nonc) : step deg arr me O = (resident deg O me.2, .stay) := by
  unfold step
  rw [h]

/-- **A walker after the step** was a walker, or is a candidate that starts its walk now. -/
theorem step_walk (h : (step deg arr me O).1.sts.walk = true) :
    me.2.sts.walk = true ∨
      (me.2.sts.cand = true ∧ step deg arr me O = (startWalk me.1 (resident deg O me.2), .stay) ∧
        me.2.away = false ∧ me.2.rd % 3 = 0 ∧ allSeen deg me.2.seen = true) := by
  cases hst : me.2.sts with
  | init =>
    have hs : step deg arr me O =
        if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    exfalso
    split_ifs at h
    · rw [dispStep_walk deg arr me.1 me.2 O (by rw [hst]; rfl)] at h
      exact absurd h (by decide)
    · have h' : me.2.sts.walk = true := h
      rw [hst] at h'
      exact absurd h' (by decide)
  | survey =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at h ⊢
    rcases candStep_out deg arr me.1 me.2 O (by rw [hst]; rfl) with ⟨he, hna, hrd, has⟩ | hn
    · exact Or.inr ⟨rfl, he, hna, hrd, has⟩
    · exact (hn (Or.inr h)).elim
  | sched =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at h ⊢
    rcases candStep_out deg arr me.1 me.2 O (by rw [hst]; rfl) with ⟨he, hna, hrd, has⟩ | hn
    · exact Or.inr ⟨rfl, he, hna, hrd, has⟩
    · exact (hn (Or.inr h)).elim
  | nonc =>
    rw [step_nonc deg arr me O hst] at h
    exfalso
    have h' : me.2.sts.walk = true := h
    rw [hst] at h'
    exact absurd h' (by decide)
  | lead =>
    have hs : step deg arr me O =
        (if me.1 < (resident deg O me.2).mx then { resident deg O me.2 with sts := .nonc }
         else resident deg O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    exfalso
    split_ifs at h
    · exact absurd h (by simp [Sts.walk])
    · have h' : me.2.sts.walk = true := h
      rw [hst] at h'
      exact absurd h' (by decide)
  | gwalk => exact Or.inl rfl
  | lose => exact Or.inl rfl

/-- **A reader after the step that was no reader** is a candidate that starts its walk now. -/
theorem step_start (h : ¬ Reader me.2) (h' : Reader (step deg arr me O).1) :
    me.2.sts.cand = true ∧ step deg arr me O = (startWalk me.1 (resident deg O me.2), .stay) ∧
      me.2.away = false ∧ me.2.rd % 3 = 0 ∧ allSeen deg me.2.seen = true := by
  cases hst : me.2.sts with
  | init => exact (h (Or.inl hst)).elim
  | gwalk => exact (h (Or.inr hst)).elim
  | survey =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at h' ⊢
    rcases candStep_out deg arr me.1 me.2 O (by rw [hst]; rfl) with ⟨he, hna, hrd, has⟩ | hn
    · exact ⟨rfl, he, hna, hrd, has⟩
    · exact (hn (reader_dfs h')).elim
  | sched =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at h' ⊢
    rcases candStep_out deg arr me.1 me.2 O (by rw [hst]; rfl) with ⟨he, hna, hrd, has⟩ | hn
    · exact ⟨rfl, he, hna, hrd, has⟩
    · exact (hn (reader_dfs h')).elim
  | nonc =>
    rw [step_nonc deg arr me O hst] at h'
    exfalso
    simp [Reader, resident, hst] at h'
  | lead =>
    have hs : step deg arr me O =
        (if me.1 < (resident deg O me.2).mx then { resident deg O me.2 with sts := .nonc }
         else resident deg O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h'
    exfalso
    split_ifs at h' <;> simp [Reader, resident, hst] at h'
  | lose =>
    have hs : step deg arr me O = if me.2.rd % 3 = 0 then loseStep me.2 else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h'
    exfalso
    split_ifs at h'
    · exact loseStep_not_rd me.2 hst h'
    · simp [Reader, hst] at h'

/-- A walker's step keeps its `seen` bits. -/
theorem step_walk_seen (h : me.2.sts.walk = true) : (step deg arr me O).1.seen = me.2.seen := by
  cases hst : me.2.sts with
  | gwalk =>
    have hs : step deg arr me O =
        if me.2.rd % 3 = 0 then walkStep deg arr me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs]
    split_ifs
    · exact walkStep_seen deg arr me.1 me.2 O
    · rfl
  | lose =>
    have hs : step deg arr me O = if me.2.rd % 3 = 0 then loseStep me.2 else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs]
    split_ifs
    · exact loseStep_seen me.2
    · rfl
  | init =>
    rw [hst] at h
    exact absurd h (by decide)
  | survey =>
    rw [hst] at h
    exact absurd h (by decide)
  | sched =>
    rw [hst] at h
    exact absurd h (by decide)
  | nonc =>
    rw [hst] at h
    exact absurd h (by decide)
  | lead =>
    rw [hst] at h
    exact absurd h (by decide)

/-- **Where a `seen` bit comes from**: it was there, or the agent is a candidate on a visit by
that port and the owner of the node is a non-candidate. -/
theorem step_seen {q : ℕ} (h : (step deg arr me O).1.seen.testBit q = true) :
    me.2.seen.testBit q = true ∨ (q = me.2.op ∧ me.2.sts.cand = true ∧ me.2.away = true ∧
      ∃ a ∈ O, isOwner a = true ∧ a.2.sts = .nonc) := by
  cases hst : me.2.sts with
  | init =>
    have hs : step deg arr me O =
        if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    split_ifs at h
    · rw [dispStep_seen] at h
      exact Or.inl h
    · exact Or.inl h
  | survey =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at h
    rcases candStep_seen deg arr me.1 me.2 O h with h' | ⟨hq, ha, h'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨hq, rfl, ha, h'⟩
  | sched =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at h
    rcases candStep_seen deg arr me.1 me.2 O h with h' | ⟨hq, ha, h'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨hq, rfl, ha, h'⟩
  | nonc =>
    rw [step_nonc deg arr me O hst] at h
    exact Or.inl h
  | lead =>
    have hs : step deg arr me O =
        (if me.1 < (resident deg O me.2).mx then { resident deg O me.2 with sts := .nonc }
         else resident deg O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    split_ifs at h <;> exact Or.inl h
  | gwalk =>
    have hs : step deg arr me O =
        if me.2.rd % 3 = 0 then walkStep deg arr me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    split_ifs at h
    · rw [walkStep_seen] at h
      exact Or.inl h
    · exact Or.inl h
  | lose =>
    have hs : step deg arr me O = if me.2.rd % 3 = 0 then loseStep me.2 else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h
    split_ifs at h
    · rw [loseStep_seen] at h
      exact Or.inl h
    · exact Or.inl h

/-- **A candidate on a visit after the step** either did nothing, or left home now by a real
port, recording that port and the port back. -/
theorem step_visit {sl : ℕ} (hok : AwayOK sl me.2) (hc : (step deg arr me O).1.sts.cand = true)
    (ha : (step deg arr me O).1.away = true) :
    step deg arr me O = (me.2, .stay) ∨
      (me.2.sts.cand = true ∧ me.2.away = false ∧
        (step deg arr me O).2 = .leave (step deg arr me O).1.op ∧
        (step deg arr me O).1.back = arr (step deg arr me O).1.op ∧
        (step deg arr me O).1.op < deg) := by
  cases hst : me.2.sts with
  | init =>
    exfalso
    have hs : step deg arr me O =
        if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at hc ha
    split_ifs at hc ha
    · rw [dispStep_away, hok.away_false (by rw [hst]; rfl) (by rw [hst]; rfl)] at ha
      exact absurd ha (by decide)
    · have hc' : me.2.sts.cand = true := hc
      rw [hst] at hc'
      exact absurd hc' (by decide)
  | survey =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at hc ha ⊢
    rcases candStep_visit deg arr me.1 me.2 O hc ha with e | ⟨hna, hl, hb, hop⟩
    · exact Or.inl e
    · exact Or.inr ⟨rfl, hna, hl, hb, hop⟩
  | sched =>
    have hs : step deg arr me O = candStep deg arr me.1 me.2 O := by
      unfold step
      rw [hst]
    rw [hs] at hc ha ⊢
    rcases candStep_visit deg arr me.1 me.2 O hc ha with e | ⟨hna, hl, hb, hop⟩
    · exact Or.inl e
    · exact Or.inr ⟨rfl, hna, hl, hb, hop⟩
  | nonc =>
    exfalso
    rw [step_nonc deg arr me O hst] at hc
    have hc' : me.2.sts.cand = true := hc
    rw [hst] at hc'
    exact absurd hc' (by decide)
  | lead =>
    exfalso
    have hs : step deg arr me O =
        (if me.1 < (resident deg O me.2).mx then { resident deg O me.2 with sts := .nonc }
         else resident deg O me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at hc
    split_ifs at hc
    · exact absurd hc (by simp [Sts.cand])
    · have hc' : me.2.sts.cand = true := hc
      rw [hst] at hc'
      exact absurd hc' (by decide)
  | gwalk =>
    exfalso
    have hs : step deg arr me O =
        if me.2.rd % 3 = 0 then walkStep deg arr me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at hc
    split_ifs at hc
    · rw [walkStep_cand deg arr me.1 me.2 O (by rw [hst]; rfl)] at hc
      exact absurd hc (by decide)
    · have hc' : me.2.sts.cand = true := hc
      rw [hst] at hc'
      exact absurd hc' (by decide)
  | lose =>
    exfalso
    have hs : step deg arr me O = if me.2.rd % 3 = 0 then loseStep me.2 else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at hc
    split_ifs at hc
    · rw [loseStep_cand me.2 (by rw [hst]; rfl)] at hc
      exact absurd hc (by decide)
    · have hc' : me.2.sts.cand = true := hc
      rw [hst] at hc'
      exact absurd hc' (by decide)

/-- A dispersal walker that stays one: its parity flips in slot 0, else it is kept. -/
theorem step_init_par (h : me.2.sts = .init) (h' : (step deg arr me O).1.sts = .init) :
    (step deg arr me O).1.dd.par = if me.2.rd % 3 = 0 then !me.2.dd.par else me.2.dd.par := by
  have hs : step deg arr me O =
      if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay) := by
    unfold step
    rw [h]
  rw [hs] at h' ⊢
  split_ifs at h' ⊢
  all_goals first
    | exact dispStep_par deg arr me.1 me.2 O h'
    | rfl

/-- **What settling needs**, for one step of a dispersal walker. -/
theorem step_init_settle (h : me.2.sts = .init) (hset0 : me.2.dd.set = false)
    (h' : (step deg arr me O).1.sts ≠ .init) :
    me.2.rd % 3 = 0 ∧ (step deg arr me O).2 = .stay ∧ (step deg arr me O).1.sts = .survey ∧
      (step deg arr me O).1.away = me.2.away ∧ ident O me.2 = none ∧
      ∀ a ∈ O, a.2.sts = .init → a.2.dd.par = me.2.dd.par → me.1 < a.1 := by
  have hs : step deg arr me O =
      if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay) := by
    unfold step
    rw [h]
  by_cases hr : me.2.rd % 3 = 0
  · rw [hs, ite_eq_left hr] at h' ⊢
    exact ⟨hr, dispStep_settle deg arr me.1 me.2 O h hset0 h'⟩
  · rw [hs, ite_eq_right hr] at h'
    exact absurd h h'

end step

/-! ## How a reader sets `hm` -/

section graph

variable (G : PortGraph (Fin n) D) (v : Fin n)

theorem dispStep_rdc (x : ℕ) (s : St) (O : Multiset (ℕ × St)) (hv : VPorts G v s.dd)
    (h' : Reader (dispStep (G.degree v) (rv G v) x s O).1) :
    ((dispStep (G.degree v) (rv G v) x s O).2 = .stay ∧
      (dispStep (G.degree v) (rv G v) x s O).1.hm = curHm O s) ∨
    (∃ p, (dispStep (G.degree v) (rv G v) x s O).2 = .leave p ∧
      (dispStep (G.degree v) (rv G v) x s O).1.hm = hmOf O p ∧ p < G.degree v) := by
  have hr := (rule_vports G v x s.dd (dispO O s) hv).2
  by_cases hset : (IDDFS.rule (G.degree v) (rv G v) (x, s.dd) (dispO O s)).1.set = true
  · exfalso
    unfold Reader at h'
    dsimp only [dispStep] at h'
    rw [ite_eq_left hset] at h'
    simp at h'
  · dsimp only [dispStep]
    rw [ite_eq_right hset]
    rcases hq : IDDFS.rule (G.degree v) (rv G v) (x, s.dd) (dispO O s) with ⟨d', a⟩
    rw [hq] at hr
    cases a with
    | leave p => exact Or.inr ⟨p, rfl, rfl, hr p rfl⟩
    | stay => exact Or.inl ⟨rfl, rfl⟩
    | terminate => exact Or.inl ⟨rfl, rfl⟩

theorem walkStep_rdc (x : ℕ) (s : St) (O : Multiset (ℕ × St)) (hv : VPorts G v s.dd)
    (h' : Reader (walkStep (G.degree v) (rv G v) x s O).1) :
    ((walkStep (G.degree v) (rv G v) x s O).2 = .stay ∧
      (walkStep (G.degree v) (rv G v) x s O).1.hm = curHm O s) ∨
    (∃ p, (walkStep (G.degree v) (rv G v) x s O).2 = .leave p ∧
      (walkStep (G.degree v) (rv G v) x s O).1.hm = hmOf O p ∧ p < G.degree v) := by
  dsimp only [walkStep] at h' ⊢
  split_ifs at h' ⊢
  · exact absurd h' (loseStep_not_rd _ rfl)
  · exfalso
    simp [Reader] at h'
  · rcases hi : ident O s with _ | y
    · exact Or.inl ⟨rfl, (curHm_of_ident_none hi).symm⟩
    · dsimp only
      have hr := (rule_vports G v x s.dd
        ({(y, ({ set := true } : IDDFS.St))} : Multiset (ℕ × IDDFS.St)) hv).2
      rcases hq : IDDFS.rule (G.degree v) (rv G v) (x, s.dd)
          ({(y, ({ set := true } : IDDFS.St))} : Multiset (ℕ × IDDFS.St)) with ⟨d', a⟩
      rw [hq] at hr
      cases a with
      | leave p => exact Or.inr ⟨p, rfl, rfl, hr p rfl⟩
      | stay => exact Or.inl ⟨rfl, (curHm_of_ident_some hi).symm⟩
      | terminate => exact Or.inl ⟨rfl, (curHm_of_ident_some hi).symm⟩

/-- **How a reader that stays a reader sets `hm`**: kept outside slot 0; the identity of the node
when it stays; the owner's table entry for the port it leaves by, a real port. -/
theorem step_rd_cases (me : ℕ × St) (O : Multiset (ℕ × St)) (h : Reader me.2)
    (hv : VPorts G v me.2.dd) (h' : Reader (step (G.degree v) (rv G v) me O).1) :
    ((step (G.degree v) (rv G v) me O).2 = .stay ∧
      (step (G.degree v) (rv G v) me O).1.hm = me.2.hm ∧ me.2.rd % 3 ≠ 0) ∨
    ((step (G.degree v) (rv G v) me O).2 = .stay ∧
      (step (G.degree v) (rv G v) me O).1.hm = curHm O me.2) ∨
    (∃ p, (step (G.degree v) (rv G v) me O).2 = .leave p ∧
      (step (G.degree v) (rv G v) me O).1.hm = hmOf O p ∧ p < G.degree v) := by
  rcases h with hst | hst
  · have hs : step (G.degree v) (rv G v) me O = if me.2.rd % 3 = 0 then
        dispStep (G.degree v) (rv G v) me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h' ⊢
    by_cases hr : me.2.rd % 3 = 0
    · rw [ite_eq_left hr] at h' ⊢
      exact Or.inr (dispStep_rdc G v me.1 me.2 O hv h')
    · rw [ite_eq_right hr]
      exact Or.inl ⟨rfl, rfl, hr⟩
  · have hs : step (G.degree v) (rv G v) me O = if me.2.rd % 3 = 0 then
        walkStep (G.degree v) (rv G v) me.1 me.2 O else (me.2, .stay) := by
      unfold step
      rw [hst]
    rw [hs] at h' ⊢
    by_cases hr : me.2.rd % 3 = 0
    · rw [ite_eq_left hr] at h' ⊢
      exact Or.inr (walkStep_rdc G v me.1 me.2 O hv h')
    · rw [ite_eq_right hr]
      exact Or.inl ⟨rfl, rfl, hr⟩

end graph

/-! ## In the run -/

namespace KRun

variable (R : KRun n D k)

theorem away_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).away =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.away := by
  rw [R.rc_succ]
  exact (congrArg St.away (rule_fst _ _ _ _)).trans rfl

theorem seen_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).seen =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.seen := by
  rw [R.rc_succ]
  exact (congrArg St.seen (rule_fst _ _ _ _)).trans rfl

theorem op_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).op =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.op := by
  rw [R.rc_succ]
  exact (congrArg St.op (rule_fst _ _ _ _)).trans rfl

theorem back_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).back =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.back := by
  rw [R.rc_succ]
  exact (congrArg St.back (rule_fst _ _ _ _)).trans rfl

theorem dd_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).dd =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.dd := by
  rw [R.rc_succ]
  exact (congrArg St.dd (rule_fst _ _ _ _)).trans rfl

/-- A non-candidate stays one, and records as a resident. -/
theorem nonc_succ {t : ℕ} {o : Fin k} (h : (R.rc t o).sts = .nonc) :
    (R.rc (t + 1) o).sts = .nonc ∧ (R.rc (t + 1) o).tab =
      (resident (R.G.degree (R.pos t o)) (kobs R.lab (R.pos t) (R.rc t) o) (R.rc t o)).tab := by
  have hs := step_nonc (R.G.degree (R.pos t o)) (rv R.G (R.pos t o)) (R.lab o, R.rc t o)
    (kobs R.lab (R.pos t) (R.rc t) o) h
  exact ⟨(R.sts_succ t o).trans ((congrArg (fun r : St × AgentAct ℕ => r.1.sts) hs).trans h),
    (R.tab_succ t o).trans (congrArg (fun r : St × AgentAct ℕ => r.1.tab) hs)⟩

/-- An agent with a home status is at home outside slot 2. -/
theorem home_away_false {t : ℕ} {u : Fin k} (hh : (R.rc t u).sts.home = true) (hsl : t % 3 ≠ 2) :
    (R.rc t u).away = false := by
  cases ha : (R.rc t u).away
  · rfl
  · rcases (R.away_ok t u).1 ha with h' | ⟨-, h'⟩
    · rw [walk_of_home hh] at h'
      exact absurd h' (by decide)
    · exact absurd h' hsl

/-- **A candidate on a visit stands behind the port it left by**, and its port back leads home. -/
theorem visit_ok : ∀ (t : ℕ) (u : Fin k), (R.rc t u).sts.cand = true → (R.rc t u).away = true →
    R.pos t u = nb R.G (R.home t u) (R.rc t u).op ∧
      (R.rc t u).back = rv R.G (R.home t u) (R.rc t u).op ∧
      (R.rc t u).op < R.G.degree (R.home t u)
  | 0, u, hc, _ => by
    rw [R.hinit] at hc
    exact absurd hc (by decide)
  | t + 1, u, hc, ha => by
    rw [R.sts_succ] at hc
    rw [R.away_succ] at ha
    rcases step_visit (R.G.degree (R.pos t u)) (rv R.G (R.pos t u)) (R.lab u, R.rc t u)
        (kobs R.lab (R.pos t) (R.rc t) u) (R.away_ok t u) hc ha with
      e | ⟨hc0, hna, hl, hb, hop⟩
    · have hc1 : (R.rc t u).sts.cand = true := by
        rw [e] at hc
        exact hc
      have ha1 : (R.rc t u).away = true := by
        rw [e] at ha
        exact ha
      have hni := ne_init_of_cand hc1
      have hop1 : (R.rc (t + 1) u).op = (R.rc t u).op :=
        (R.op_succ t u).trans (congrArg (fun r : St × AgentAct ℕ => r.1.op) e)
      have hback : (R.rc (t + 1) u).back = (R.rc t u).back :=
        (R.back_succ t u).trans (congrArg (fun r : St × AgentAct ℕ => r.1.back) e)
      have hpos : R.pos (t + 1) u = R.pos t u :=
        (R.pos_succ' t u).trans
          (congrArg (fun r : St × AgentAct ℕ => mv R.G (R.pos t u) r.2) e)
      rw [R.home_succ hni, hpos, hop1, hback]
      exact visit_ok t u hc1 ha1
    · have hc0' : (R.rc t u).sts.cand = true := hc0
      have hna' : (R.rc t u).away = false := hna
      have hni := ne_init_of_cand hc0'
      rw [R.home_succ hni, R.home_eq_pos (walk_of_cand hc0') hna', R.pos_succ', R.op_succ,
        R.back_succ, hl]
      exact ⟨rfl, hb, hop⟩

/-- **A walker has seen every port of its home.** -/
theorem walk_seen : ∀ (t : ℕ) (u : Fin k), (R.rc t u).sts.walk = true →
    ∀ q, q < R.G.degree (R.home t u) → (R.rc t u).seen.testBit q = true
  | 0, u, hw, _, _ => by
    rw [R.hinit] at hw
    exact absurd hw (by decide)
  | t + 1, u, hw, q, hq => by
    rw [R.sts_succ] at hw
    rcases step_walk (R.G.degree (R.pos t u)) (rv R.G (R.pos t u)) (R.lab u, R.rc t u)
        (kobs R.lab (R.pos t) (R.rc t) u) hw with hw0 | ⟨hc, he, hna, -, has⟩
    · have hw0' : (R.rc t u).sts.walk = true := hw0
      rw [R.home_succ (ne_init_of_walk hw0')] at hq
      rw [R.seen_succ, step_walk_seen (R.G.degree (R.pos t u)) (rv R.G (R.pos t u))
        (R.lab u, R.rc t u) (kobs R.lab (R.pos t) (R.rc t) u) hw0]
      exact walk_seen t u hw0' q hq
    · have hc' : (R.rc t u).sts.cand = true := hc
      have hna' : (R.rc t u).away = false := hna
      rw [R.home_succ (ne_init_of_cand hc'), R.home_eq_pos (walk_of_cand hc') hna'] at hq
      rw [R.seen_succ, he]
      exact allSeen_bit has hq

/-- **A seen port leads to a non-candidate with an entry back**: if a candidate (or a former
candidate) has the bit `q` seen, then `q` is a port of its home, and the agent whose home is
behind `q` is a non-candidate with a table entry for the port back. -/
theorem seen_ok : ∀ (t : ℕ) (u : Fin k), (R.rc t u).sts ≠ .init → ∀ q,
    (R.rc t u).seen.testBit q = true → q < R.G.degree (R.home t u) ∧
      ∃ o, (R.rc t o).sts = .nonc ∧ R.home t o = nb R.G (R.home t u) q ∧
        (R.rc t o).tab.getD (rv R.G (R.home t u) q) 0 ≠ 0
  | 0, u, h, _, _ => by
    rw [R.hinit] at h
    exact (h rfl).elim
  | t + 1, u, _, q, hq => by
    rw [R.seen_succ] at hq
    rcases step_seen (R.G.degree (R.pos t u)) (rv R.G (R.pos t u)) (R.lab u, R.rc t u)
        (kobs R.lab (R.pos t) (R.rc t) u) hq with h1 | ⟨hqe, hc, ha, a, hao, ho, hn⟩
    · have h1' : (R.rc t u).seen.testBit q = true := h1
      by_cases h0 : (R.rc t u).sts = .init
      · rw [(R.init_rec t u h0).2.1] at h1'
        exact absurd h1' (by simp)
      · obtain ⟨hlt, o, hon, hho, htab⟩ := seen_ok t u h0 q h1'
        have hno := ne_init_of_nonc hon
        have hj : rv R.G (R.home t u) q < R.G.degree (R.pos t o) := by
          rw [R.pos_eq_home_of_frozen (Or.inl hon), hho]
          exact (nb_back R.G _ hlt).2
        refine ⟨by rw [R.home_succ h0]; exact hlt, o, (R.nonc_succ hon).1, ?_, ?_⟩
        · rw [R.home_succ hno, R.home_succ h0]
          exact hho
        · rw [R.home_succ h0, (R.nonc_succ hon).2, resident_tab_keep hj htab]
          exact htab
    · have hc' : (R.rc t u).sts.cand = true := hc
      have ha' : (R.rc t u).away = true := ha
      have hqe' : q = (R.rc t u).op := hqe
      subst hqe'
      have hni := ne_init_of_cand hc'
      obtain ⟨hv1, hv2, hv3⟩ := R.visit_ok t u hc' ha'
      obtain ⟨o, hne, hpo, rfl, hno, hho⟩ := R.owner_at hao ho
      have hon : (R.rc t o).sts = .nonc := hn
      rw [R.home_succ hni]
      refine ⟨hv3, o, (R.nonc_succ hon).1, by rw [R.home_succ hno, hho, hv1], ?_⟩
      rw [(R.nonc_succ hon).2]
      apply resident_tab_ne
      · rw [hpo, hv1]
        exact (nb_back R.G _ hv3).2
      · exact Or.inl ⟨(R.lab u, R.rc t u), mem_kobs.2 ⟨u, hne.symm, hpo.symm, rfl⟩,
          by simp [isVis, hc', ha'], hv2⟩

/-- The parity of a dispersal walker in the next round. -/
theorem par_succ {t : ℕ} {i : Fin k} (h0 : (R.rc t i).sts = .init)
    (h1 : (R.rc (t + 1) i).sts = .init) :
    (R.rc (t + 1) i).dd.par = if t % 3 = 0 then !(R.rc t i).dd.par else (R.rc t i).dd.par := by
  have e := step_init_par (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
    (kobs R.lab (R.pos t) (R.rc t) i) h0 ((R.sts_succ t i).symm.trans h1)
  rw [R.dd_succ, e]
  simp only [R.rd_eq t i (nf_of_init h0)]

/-- **Dispersal walkers run in step**: they all show the same parity bit. -/
theorem par_sync : ∀ (t : ℕ) (i j : Fin k), (R.rc t i).sts = .init → (R.rc t j).sts = .init →
    (R.rc t i).dd.par = (R.rc t j).dd.par
  | 0, i, j, _, _ => by rw [R.hinit, R.hinit]
  | t + 1, i, j, hi, hj => by
    have hi0 : (R.rc t i).sts = .init := by
      by_contra hc
      exact R.ne_init_succ hc hi
    have hj0 : (R.rc t j).sts = .init := by
      by_contra hc
      exact R.ne_init_succ hc hj
    rw [R.par_succ hi0 hi, R.par_succ hj0 hj, par_sync t i j hi0 hj0]

/-- **What settling needs**, in the run: slot 0; the new home is the node; no identity read
there; the smallest label among the co-located dispersal walkers of the same parity. -/
theorem settle_at {t : ℕ} {w : Fin k} (h0 : (R.rc t w).sts = .init)
    (h1 : (R.rc (t + 1) w).sts ≠ .init) :
    t % 3 = 0 ∧ R.home (t + 1) w = R.pos t w ∧
      ident (kobs R.lab (R.pos t) (R.rc t) w) (R.rc t w) = none ∧
      ∀ u, u ≠ w → R.pos t u = R.pos t w → (R.rc t u).sts = .init →
        (R.rc t u).dd.par = (R.rc t w).dd.par → R.lab w < R.lab u := by
  obtain ⟨hrd, hst, hsv, haw, hid, hpar⟩ := step_init_settle (R.G.degree (R.pos t w))
    (rv R.G (R.pos t w)) (R.lab w, R.rc t w) (kobs R.lab (R.pos t) (R.rc t) w) h0
    (R.init_rec t w h0).2.2 (fun e => h1 ((R.sts_succ t w).trans e))
  have hna : (R.rc t w).away = false :=
    (R.away_ok t w).away_false (by rw [h0]; rfl) (by rw [h0]; rfl)
  refine ⟨?_, ?_, hid, fun u hne hpu hu hp => hpar _ (mem_kobs.2 ⟨u, hne, hpu, rfl⟩) hu hp⟩
  · have e := R.rd_eq t w (nf_of_init h0)
    have hrd' : (R.rc t w).rd % 3 = 0 := hrd
    omega
  · have hw1 : (R.rc (t + 1) w).sts.walk = false := by
      rw [R.sts_succ, hsv]
      rfl
    have ha1 : (R.rc (t + 1) w).away = false := by
      rw [R.away_succ, haw]
      exact hna
    rw [R.home_eq_pos hw1 ha1, R.pos_succ', hst]
    rfl

/-! ### The joint induction: unique homes (N1) and the hand-over to readers (N4) -/

/-- **Homes are unique** in round `t` (N1). -/
def Uniq (t : ℕ) : Prop :=
  ∀ u w, u ≠ w → (R.rc t u).sts ≠ .init → (R.rc t w).sts ≠ .init → R.home t u ≠ R.home t w

/-- **A reader on the home of an away walker carries its label** in round `t` (N4). -/
def HmWalk (t : ℕ) : Prop :=
  ∀ u w, (R.rc t u).sts.walk = true → Reader (R.rc t w) → R.pos t w = R.home t u →
    (R.rc t w).hm = R.lab u + 1

/-- With unique homes, no owner stands on the home of a walker. -/
theorem owner_walk {t : ℕ} (h1 : R.Uniq t) {u w : Fin k} (hwk : (R.rc t u).sts.walk = true)
    (hu : (R.rc t u).sts ≠ .init) (he : R.home t u = R.pos t w) :
    owner (kobs R.lab (R.pos t) (R.rc t) w) = none := by
  rcases ho : owner (kobs R.lab (R.pos t) (R.rc t) w) with _ | a
  · rfl
  · exfalso
    obtain ⟨o, -, -, rfl, hno, hho⟩ := R.owner_at (owner_spec ho).1 (owner_spec ho).2
    have h2 : (R.rc t o).sts.home = true ∧ (R.rc t o).away = false := by
      simpa [isOwner] using (owner_spec ho).2
    by_cases hou : o = u
    · rw [hou] at h2
      rw [walk_of_home h2.1] at hwk
      exact absurd hwk (by decide)
    · exact h1 o u hou hno hu (hho.trans he.symm)

/-- With unique homes, the owner of the home of `u` is `u`. -/
theorem owner_of_home {t : ℕ} (h1 : R.Uniq t) {u w : Fin k} (hu : (R.rc t u).sts ≠ .init)
    {a : ℕ × St} (ho : owner (kobs R.lab (R.pos t) (R.rc t) w) = some a)
    (he : R.home t u = R.pos t w) : a = (R.lab u, R.rc t u) := by
  obtain ⟨o, -, -, rfl, hno, hho⟩ := R.owner_at (owner_spec ho).1 (owner_spec ho).2
  by_cases hou : o = u
  · rw [hou]
  · exact absurd (hho.trans he.symm) (h1 o u hou hno hu)

/-- **A walker leaving a neighbour of the home of `u` takes `u`'s label**, when `u` has seen
every port of its home and homes are unique. -/
theorem hmOf_home {t : ℕ} (h1 : R.Uniq t) {u w : Fin k} (hniu : (R.rc t u).sts ≠ .init)
    (hseen : ∀ q, q < R.G.degree (R.home t u) → (R.rc t u).seen.testBit q = true)
    (hnw : (R.rc t w).sts ≠ .nonc) {p : ℕ} (hpd : p < R.G.degree (R.pos t w))
    (hp : nb R.G (R.pos t w) p = R.home t u) :
    hmOf (kobs R.lab (R.pos t) (R.rc t) w) p = R.lab u + 1 := by
  have hq : rv R.G (R.pos t w) p < R.G.degree (R.home t u) := by
    rw [← hp]
    exact (nb_back R.G (R.pos t w) hpd).2
  obtain ⟨-, o, hon, hho, htab⟩ := R.seen_ok t u hniu _ (hseen _ hq)
  rw [← hp, (nb_back R.G (R.pos t w) hpd).1] at hho
  rw [← hp, rv_rv R.G (R.pos t w) hpd] at htab
  have hno := ne_init_of_nonc hon
  obtain ⟨y, hy⟩ : ∃ y, (R.rc t o).tab.getD p 0 = y + 1 :=
    ⟨(R.rc t o).tab.getD p 0 - 1, by omega⟩
  obtain ⟨u', hnu', hlu', hhu'⟩ := R.tab_ok t o hno p y hy
  have hu'u : u' = u := by
    by_contra hne
    exact h1 u' u hne hnu' hniu (by rw [hhu', hho, hp])
  have hpo : R.pos t o = R.pos t w := (R.pos_eq_home_of_frozen (Or.inl hon)).trans hho
  have hne : o ≠ w := by
    rintro rfl
    exact hnw hon
  have hmem : (R.lab o, R.rc t o) ∈ kobs R.lab (R.pos t) (R.rc t) w :=
    mem_kobs.2 ⟨o, hne, hpo, rfl⟩
  have hao : (R.rc t o).away = false :=
    (R.away_ok t o).away_false (by rw [hon]; rfl) (by rw [hon]; rfl)
  have hown : isOwner (R.lab o, R.rc t o) = true := by simp [isOwner, Sts.home, hon, hao]
  rcases ho : owner (kobs R.lab (R.pos t) (R.rc t) w) with _ | a
  · exact absurd ho (owner_ne_none hmem hown)
  · rw [hmOf_of_some ho, R.owner_of_home h1 hno ho hho]
    show (R.rc t o).tab.getD p 0 = R.lab u + 1
    rw [hy, ← hlu', hu'u]

/-- **A reader in slot 0 that reads no identity stands on nobody's home**, given N4. -/
theorem no_home {t : ℕ} (h4 : R.HmWalk t) {w : Fin k} (hrd : Reader (R.rc t w))
    (hsl : t % 3 = 0) (hid : ident (kobs R.lab (R.pos t) (R.rc t) w) (R.rc t w) = none)
    (u : Fin k) (hu : (R.rc t u).sts ≠ .init) : R.home t u ≠ R.pos t w := by
  intro he
  obtain ⟨hown, hhm⟩ := ident_none_hm hid
  by_cases hwk : (R.rc t u).sts.walk = true
  · have h' := h4 u w hwk hrd he.symm
    rw [hhm] at h'
    omega
  · have hh : (R.rc t u).sts.home = true := home_of_nw hu (by simpa using hwk)
    have hna := R.home_away_false hh (by omega)
    have hne : u ≠ w := by
      rintro rfl
      rcases hrd with e | e <;> rw [e] at hh <;> exact absurd hh (by decide)
    exact owner_ne_none
      (mem_kobs.2 ⟨u, hne, (R.home_eq_pos (walk_of_home hh) hna).symm.trans he, rfl⟩)
      (by simp [isOwner, hh, hna]) hown

/-- N1 in the next round. -/
theorem n1_succ {t : ℕ} (h1 : R.Uniq t) (h4 : R.HmWalk t) : R.Uniq (t + 1) := by
  intro u w hne hu hw heq
  by_cases hu0 : (R.rc t u).sts = .init
  · obtain ⟨hsl, hhu, hidu, hparu⟩ := R.settle_at hu0 hu
    by_cases hw0 : (R.rc t w).sts = .init
    · obtain ⟨-, hhw, -, hparw⟩ := R.settle_at hw0 hw
      have hp : R.pos t u = R.pos t w := hhu.symm.trans (heq.trans hhw)
      have a1 := hparu w hne.symm hp.symm hw0 (R.par_sync t w u hw0 hu0)
      have a2 := hparw u hne hp hu0 (R.par_sync t u w hu0 hw0)
      omega
    · exact R.no_home h4 (Or.inl hu0) hsl hidu w hw0 (by rw [← R.home_succ hw0, ← heq, hhu])
  · by_cases hw0 : (R.rc t w).sts = .init
    · obtain ⟨hsl, hhw, hidw, -⟩ := R.settle_at hw0 hw
      exact R.no_home h4 (Or.inl hw0) hsl hidw u hu0 (by rw [← R.home_succ hu0, heq, hhw])
    · rw [R.home_succ hu0, R.home_succ hw0] at heq
      exact h1 u w hne hu0 hw0 heq

/-- N4 in the next round. -/
theorem n4_succ {t : ℕ} (h1 : R.Uniq t) (h4 : R.HmWalk t) : R.HmWalk (t + 1) := by
  intro u w hu hw hp
  rw [R.sts_succ] at hu
  have hU : (R.rc t u).sts.walk = true ∨ ((R.rc t u).sts.cand = true ∧
      (R.rc t u).away = false ∧ (R.rc t u).rd % 3 = 0 ∧
      allSeen (R.G.degree (R.pos t u)) (R.rc t u).seen = true) := by
    rcases step_walk (R.G.degree (R.pos t u)) (rv R.G (R.pos t u)) (R.lab u, R.rc t u)
        (kobs R.lab (R.pos t) (R.rc t) u) hu with h | ⟨h2, -, h3, h5, h6⟩
    · exact Or.inl h
    · exact Or.inr ⟨h2, h3, h5, h6⟩
  have hniu : (R.rc t u).sts ≠ .init :=
    hU.elim ne_init_of_walk (fun h => ne_init_of_cand h.1)
  have hseen : ∀ q, q < R.G.degree (R.home t u) → (R.rc t u).seen.testBit q = true := by
    rcases hU with h | ⟨hc, hna, -, has⟩
    · exact R.walk_seen t u h
    · intro q hq
      rw [R.home_eq_pos (walk_of_cand hc) hna] at hq
      exact allSeen_bit has hq
  rw [R.home_succ hniu] at hp
  unfold Reader at hw
  rw [R.sts_succ] at hw
  by_cases hrw : Reader (R.rc t w)
  · have hnw : (R.rc t w).sts ≠ .nonc := by
      rcases hrw with e | e <;> rw [e] <;> decide
    rcases step_rd_cases R.G (R.pos t w) (R.lab w, R.rc t w) (kobs R.lab (R.pos t) (R.rc t) w)
        hrw (R.vports t w (reader_dfs hrw)) hw with
      ⟨hs, hk, hsl⟩ | ⟨hs, hk⟩ | ⟨p, hs, hk, hpd⟩
    · have hp' : R.pos t w = R.home t u := by
        rw [R.pos_succ', hs] at hp
        exact hp
      have hk' : (R.rc (t + 1) w).hm = (R.rc t w).hm := (R.hm_succ t w).trans hk
      rw [hk']
      rcases hU with hw0 | ⟨hc, -, hrd, -⟩
      · exact h4 u w hw0 hrw hp'
      · exfalso
        have e1 := R.rd_eq t u (nf_of_cand hc)
        have e2 := R.rd_eq t w (nf_of_reader hrw)
        have hsl' : (R.rc t w).rd % 3 ≠ 0 := hsl
        omega
    · have hp' : R.pos t w = R.home t u := by
        rw [R.pos_succ', hs] at hp
        exact hp
      have hk' : (R.rc (t + 1) w).hm = curHm (kobs R.lab (R.pos t) (R.rc t) w) (R.rc t w) :=
        (R.hm_succ t w).trans hk
      rw [hk']
      rcases hU with hw0 | ⟨hc, hna, -, -⟩
      · have hh := h4 u w hw0 hrw hp'
        have hh0 : (R.rc t w).hm ≠ 0 := by
          rw [hh]
          exact Nat.succ_ne_zero _
        rw [curHm_of_none (R.owner_walk h1 hw0 hniu hp'.symm) hh0]
        exact hh
      · have hne : u ≠ w := by
          rintro rfl
          rcases hrw with e | e <;> rw [e] at hc <;> exact absurd hc (by decide)
        have hpu : R.pos t u = R.pos t w :=
          (R.home_eq_pos (walk_of_cand hc) hna).symm.trans hp'.symm
        have hmem : (R.lab u, R.rc t u) ∈ kobs R.lab (R.pos t) (R.rc t) w :=
          mem_kobs.2 ⟨u, hne, hpu, rfl⟩
        rcases ho : owner (kobs R.lab (R.pos t) (R.rc t) w) with _ | a
        · exact absurd ho (owner_ne_none hmem (by simp [isOwner, home_of_cand hc, hna]))
        · rw [curHm_of_some ho, R.owner_of_home h1 hniu ho hp'.symm]
    · have hp' : nb R.G (R.pos t w) p = R.home t u := by
        rw [R.pos_succ', hs] at hp
        exact hp
      have hk' : (R.rc (t + 1) w).hm = hmOf (kobs R.lab (R.pos t) (R.rc t) w) p :=
        (R.hm_succ t w).trans hk
      rw [hk']
      exact R.hmOf_home h1 hniu hseen hnw hpd hp'
  · obtain ⟨hc, hs, hna, -, -⟩ := step_start (R.G.degree (R.pos t w)) (rv R.G (R.pos t w))
      (R.lab w, R.rc t w) (kobs R.lab (R.pos t) (R.rc t) w) hrw hw
    have hc' : (R.rc t w).sts.cand = true := hc
    have hna' : (R.rc t w).away = false := hna
    have hp' : R.home t w = R.home t u := by
      rw [R.pos_succ', hs] at hp
      exact (R.home_eq_pos (walk_of_cand hc') hna').trans hp
    have hwu : w = u := by
      by_contra hne
      exact h1 w u hne (ne_init_of_cand hc') hniu hp'
    rw [R.hm_succ, hs]
    show R.lab w + 1 = R.lab u + 1
    rw [hwu]

/-- **Unique homes (N1) and the hand-over to readers (N4) in every round**, by one induction. -/
theorem uniq : ∀ t, R.Uniq t ∧ R.HmWalk t
  | 0 => by
    constructor
    · intro u w _ hu _ _
      rw [R.hinit] at hu
      exact hu rfl
    · intro u w hu _ _
      rw [R.hinit] at hu
      exact absurd hu (by decide)
  | t + 1 => ⟨R.n1_succ (uniq t).1 (uniq t).2, R.n4_succ (uniq t).1 (uniq t).2⟩

/-! ### The facts for the walkers -/

/-- **Homes are unique** (N1): two agents out of the dispersion with the same home are the same
agent. -/
theorem home_inj {t : ℕ} {u w : Fin k} (hu : (R.rc t u).sts ≠ .init)
    (hw : (R.rc t w).sts ≠ .init) (h : R.home t u = R.home t w) : u = w := by
  by_contra hne
  exact (R.uniq t).1 u w hne hu hw h

/-- **A reader on the home of a global walker `u` carries `u`'s label** (N4). -/
theorem hm_walk {t : ℕ} {u w : Fin k} (hu : (R.rc t u).sts.walk = true) (hw : Reader (R.rc t w))
    (h : R.pos t w = R.home t u) : (R.rc t w).hm = R.lab u + 1 :=
  (R.uniq t).2 u w hu hw h

/-- **A seen port** (N5): the bit `q` seen by an agent out of the dispersion is a port of its
home, and the agent whose home is behind `q` is a non-candidate whose table entry for the port
back is that agent's label. -/
theorem seen_tab {t : ℕ} {u : Fin k} (hu : (R.rc t u).sts ≠ .init) {q : ℕ}
    (hq : (R.rc t u).seen.testBit q = true) :
    q < R.G.degree (R.home t u) ∧ ∃ o, (R.rc t o).sts = .nonc ∧
      R.home t o = nb R.G (R.home t u) q ∧
      (R.rc t o).tab.getD (rv R.G (R.home t u) q) 0 = R.lab u + 1 := by
  obtain ⟨hlt, o, hon, hho, htab⟩ := R.seen_ok t u hu q hq
  refine ⟨hlt, o, hon, hho, ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, (R.rc t o).tab.getD (rv R.G (R.home t u) q) 0 = y + 1 :=
    ⟨(R.rc t o).tab.getD (rv R.G (R.home t u) q) 0 - 1, by omega⟩
  obtain ⟨u', hnu', hlu', hhu'⟩ := R.tab_ok t o (ne_init_of_nonc hon) _ y hy
  have hu'u : u' = u := by
    refine R.home_inj hnu' hu ?_
    rw [hhu', hho, (nb_back R.G _ hlt).1]
  rw [hy, ← hlu', hu'u]

/-- **A reader in slot 0 reads the identity of its node right**: on the home of an agent out of
the dispersion, it reads that agent's label. -/
theorem ident_home {t : ℕ} {u w : Fin k} (hrd : Reader (R.rc t w)) (hsl : t % 3 = 0)
    (hu : (R.rc t u).sts ≠ .init) (he : R.home t u = R.pos t w) :
    ident (kobs R.lab (R.pos t) (R.rc t) w) (R.rc t w) = some (R.lab u) := by
  have h1 := (R.uniq t).1
  by_cases hwk : (R.rc t u).sts.walk = true
  · have hhm := (R.uniq t).2 u w hwk hrd he.symm
    rw [ident_none (R.owner_walk h1 hwk hu he), hhm]
    simp
  · have hh : (R.rc t u).sts.home = true := home_of_nw hu (by simpa using hwk)
    have hna := R.home_away_false hh (by omega)
    have hne : u ≠ w := by
      rintro rfl
      rcases hrd with e | e <;> rw [e] at hh <;> exact absurd hh (by decide)
    have hmem : (R.lab u, R.rc t u) ∈ kobs R.lab (R.pos t) (R.rc t) w :=
      mem_kobs.2 ⟨u, hne, (R.home_eq_pos (walk_of_home hh) hna).symm.trans he, rfl⟩
    rcases ho : owner (kobs R.lab (R.pos t) (R.rc t) w) with _ | a
    · exact absurd ho (owner_ne_none hmem (by simp [isOwner, hh, hna]))
    · rw [ident_some ho, R.owner_of_home h1 hu ho he]

/-- **A reader in slot 0 that reads no identity stands on nobody's home** (an unfilled node). -/
theorem ident_none_home {t : ℕ} {w : Fin k} (hrd : Reader (R.rc t w)) (hsl : t % 3 = 0)
    (hid : ident (kobs R.lab (R.pos t) (R.rc t) w) (R.rc t w) = none) (u : Fin k)
    (hu : (R.rc t u).sts ≠ .init) : R.home t u ≠ R.pos t w :=
  R.no_home (R.uniq t).2 hrd hsl hid u hu

end KRun

end MobilityMatters.Survey.LeaderElectionAgents.K24
