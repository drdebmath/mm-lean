module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Disperse

@[expose] public section

/-!
# The K24 program: the candidates (hub task 2006, contract file (g), candidates part)

The candidate phase of the K24 program (`survey`, `sched`; Alg. 2-3 of
[Kshemkalyani2024AgentLE] as changed in `Defs.lean`), Lemmas 5-8.  Moved here from
`Disperse.lean` once this file was granted (coordinator, 19 Dec 2026); nothing was changed in
the move.

**Structural part.**

* **levels** (`lvl`, `KRun.lvl_mono`): a status never goes back (`init`, `survey`, `sched`,
  `gwalk`, then `lose` or `lead`, then `nonc`).  So a candidate was one in every earlier round out
  of the dispersion (`KRun.cand_of_le`), and a finished survey never restarts;
* **`hdeg` is the degree of the home** (`KRun.hdeg_eq`);
* **the survey** (`SurvP`, `KRun.surv_ok`): every port below the survey pointer, and every port
  once the survey is over, leads to a node of degree `≥ hdeg`.  So a candidate past its survey
  sits on a local minimum of the degree (`KRun.sched_min`; the first test of Alg. 2);
* **why a candidate gives up** (`KRun.nonc_witness`): it saw a node of smaller degree, or an agent
  whose home has the same degree and a larger label (gap G1).  So the candidate of smallest key
  never gives up (`KRun.cand_keep`, the core of Lemma 8).

**Liveness.**

* the survey visits one port every three rounds, so every survey is over by
  `TS = TD + 3 ∑ deg + 4` (`KRun.no_survey`);
* **meetings** (Lemma 5, global-time variant): two candidates past their survey on adjacent homes
  of the same degree `d` are not both candidates `3 d (2 (per x + per y) + 1)` rounds later
  (`KRun.meet`, from `hbit_separates`);
* **the start** (Alg. 3): a candidate whose neighbours are all non-candidates starts the global
  walk within `3 d (2 per x + 1) + 4` rounds (`KRun.walk_start`);
* a walker or the leader has seen every port of its home, so no walker or leader is the
  neighbour of a candidate (`KRun.walk_lead_seen`, `KRun.nbr_not_walk`);
* **the time bound**: a candidate past its survey sits on a local minimum, so `d² ≤ ∑ deg`
  (`KRun.sq_le_sum`) and `O(d log n) ⊆ O(m + log² n)`.  No candidate is left in round
  `TC = TS + 24 ∑ deg + 18 per(k + k²)² + 4` (`KRun.no_cand`), with `per (k + k²) = O(log n)`,
  so `TC = O(m)` on a connected graph;
* **somebody walks** (Lemma 7): the largest label among the homes of minimum degree starts the
  global walk by round `TC` (`KRun.some_walk`).

| source | Lean name | status |
|---|---|---|
| statuses never go back | `lvl`, `step_lvl`, `KRun.lvl_mono`, `KRun.cand_of_le`, `KRun.not_survey_of_le` | DEFINED / PROVED |
| `hdeg` is the degree of the home | `KRun.hdeg_eq` | PROVED |
| the survey checks the degree of every neighbour (Alg. 2, first test) | `SurvP`, `candStep_surv`, `KRun.surv_ok`, `KRun.sched_min` | DEFINED / PROVED |
| a candidate gives up only for a smaller key (Alg. 2-3) | `candStep_nonc`, `KRun.nonc_witness` | PROVED |
| the candidate of smallest key never gives up (core of Lemma 8) | `KRun.cand_keep` | PROVED |
| every survey is over by `TS` | `KRun.TS`, `KRun.no_survey` | DEFINED / PROVED |
| adjacent candidates of the same degree meet (Lemma 5, global-time variant) | `KRun.meet_at`, `KRun.meet` | PROVED |
| all neighbours non-candidates: the walk starts (Alg. 3) | `KRun.visit_seen`, `KRun.walk_start` | PROVED |
| a walker or leader has seen every port; none is next to a candidate | `KRun.walk_lead_seen`, `KRun.nbr_not_walk` | PROVED |
| a local minimum of degree `d` has `d² ≤ ∑ deg` (Lemma 6's count) | `KRun.sq_le_sum` | PROVED |
| no candidate is left by `TC = O(m)` (Lemmas 5-7) | `KRun.TC`, `KRun.no_cand`, `KRun.no_cand_le` | DEFINED / PROVED |
| some agent starts the global walk by `TC` (Lemma 7) | `KRun.some_walk` | PROVED |
| after `TC`: every agent a non-candidate, a walker or the leader | `KRun.after_cand`, `KRun.cand_phase` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv mv)

variable {n D k : ℕ}

/-! ## Candidates, structural facts: levels -/

/-- The **level** of a status; a step never lowers it. -/
def lvl : Sts → ℕ
  | .init => 0
  | .survey => 1
  | .sched => 2
  | .gwalk => 3
  | .lose => 4
  | .lead => 4
  | .nonc => 5

theorem one_le_lvl {z : Sts} (h : z ≠ .init) : 1 ≤ lvl z := by
  cases z <;> simp_all [lvl]

theorem cand_of_lvl {a b : Sts} (hab : lvl a ≤ lvl b) (ha : a ≠ .init) (hb : b.cand = true) :
    a.cand = true := by
  revert hab ha hb
  cases a <;> cases b <;> decide

theorem not_survey_of_lvl {a b : Sts} (hab : lvl a ≤ lvl b) (ha : a = .sched) : b ≠ .survey := by
  subst ha
  revert hab
  cases b <;> decide

/-! ## Parts of a candidate's step -/

section cand

variable (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St))

theorem atNbr_hdeg : (atNbr deg x s O).hdeg = s.hdeg := by
  unfold atNbr
  split_ifs
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl

theorem atNbr_po : (atNbr deg x s O).pos = s.pos ∧ (atNbr deg x s O).op = s.op := by
  unfold atNbr
  split_ifs
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split_ifs <;> exact ⟨rfl, rfl⟩

/-- A candidate that stays one on a visit stands on a node of degree at least `hdeg`. -/
theorem atNbr_le (h : (atNbr deg x s O).sts ≠ .nonc) : s.hdeg ≤ deg := by
  by_contra hlt
  apply h
  unfold atNbr
  split_ifs
  all_goals first
    | rfl
    | exact absurd (by omega : s.hdeg ≤ deg) hlt

/-- **Why a visitor gives up**: a node of smaller degree, or a candidate owner of the same degree
and a larger label. -/
theorem atNbr_nonc (hs : s.sts ≠ .nonc) (h : (atNbr deg x s O).sts = .nonc) :
    deg < s.hdeg ∨ ∃ a ∈ O, isOwner a = true ∧ a.2.sts.cand = true ∧ deg = s.hdeg ∧ x < a.1 := by
  unfold atNbr at h
  split_ifs at h with h1
  · exact Or.inl h1
  · rcases ho : owner O with _ | ⟨y, o⟩
    · rw [ho] at h
      exact (hs h).elim
    · rw [ho] at h
      dsimp only at h
      split_ifs at h with h2 h3
      · exact (hs h).elim
      · exact Or.inr ⟨(y, o), (owner_spec ho).1, (owner_spec ho).2, h3.1, h3.2.1, h3.2.2⟩
      · exact (hs h).elim

theorem comeBack_cand {t : St} (h : (comeBack s t).sts.cand = true) : t.sts.cand = true := by
  have h' : (if t.sts = .survey ∧ s.hdeg ≤ s.pos + 1 then Sts.sched else t.sts).cand = true := h
  split_ifs at h' with c
  · simp [c.1, Sts.cand]
  · exact h'

theorem comeBack_pos {t : St} (h : s.sts = .survey) : (comeBack s t).pos = s.pos + 1 := by
  simp [comeBack, h]

theorem comeBack_sched {t : St} (h : (comeBack s t).sts = .sched) (ht : t.sts ≠ .sched) :
    s.hdeg ≤ s.pos + 1 := by
  have h' : (if t.sts = .survey ∧ s.hdeg ≤ s.pos + 1 then Sts.sched else t.sts) = .sched := h
  split_ifs at h' with c
  · exact c.2
  · exact absurd h' ht

/-- The status after a candidate's step: the same, `sched`, `nonc` or `gwalk`. -/
theorem candStep_sts4 : (candStep deg arr x s O).1.sts = s.sts ∨
    (candStep deg arr x s O).1.sts = .sched ∨ (candStep deg arr x s O).1.sts = .nonc ∨
    (candStep deg arr x s O).1.sts = .gwalk := by
  dsimp only [candStep]
  split_ifs
  all_goals (try dsimp only)
  · rcases comeBack_sts s (atNbr deg x s O) with h1 | h1 <;> rw [h1]
    · exact Or.inr (Or.inl rfl)
    · rcases atNbr_sts deg x s O with h2 | h2 <;> rw [h2]
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inr rfl))
    | (rcases candHome_sts deg x (resident deg O s) O with h2 | h2 <;> rw [h2]
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inl rfl)

theorem candStep_hdeg : (candStep deg arr x s O).1.hdeg = s.hdeg := by
  dsimp only [candStep]
  split_ifs
  all_goals (try dsimp only)
  · exact atNbr_hdeg deg x s O
  all_goals first
    | rfl
    | (unfold candHome; split_ifs <;> rfl)

theorem loseStep_sts2 : (loseStep s).1.sts = s.sts ∨ (loseStep s).1.sts = .nonc := by
  unfold loseStep
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem loseStep_hdeg : (loseStep s).1.hdeg = s.hdeg := by
  unfold loseStep
  split <;> rfl

theorem walkStep_sts4 : (walkStep deg arr x s O).1.sts = .lose ∨
    (walkStep deg arr x s O).1.sts = .nonc ∨ (walkStep deg arr x s O).1.sts = .lead ∨
    (walkStep deg arr x s O).1.sts = s.sts := by
  dsimp only [walkStep]
  split_ifs
  · rcases loseStep_sts2 { s with sts := .lose, mx := topMx O } with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · split
    · exact Or.inr (Or.inr (Or.inr rfl))
    · split
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

theorem walkStep_hdeg : (walkStep deg arr x s O).1.hdeg = s.hdeg := by
  dsimp only [walkStep]
  split_ifs
  · exact loseStep_hdeg _
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- Settling: the dispersal walker becomes a surveying candidate at the node, with its survey
pointer at `0` and `hdeg` the degree of the node. -/
theorem dispStep_settled (hs : s.sts = .init) (h : (dispStep deg arr x s O).1.sts ≠ .init) :
    (dispStep deg arr x s O).1.sts = .survey ∧ (dispStep deg arr x s O).1.pos = 0 ∧
      (dispStep deg arr x s O).1.away = s.away ∧ (dispStep deg arr x s O).1.hdeg = deg ∧
      (dispStep deg arr x s O).2 = .stay := by
  by_cases hset : (IDDFS.rule deg arr (x, s.dd) (dispO O s)).1.set = true
  · dsimp only [dispStep]
    rw [ite_eq_left hset]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exfalso
    apply h
    dsimp only [dispStep]
    rw [ite_eq_right hset]
    split <;> exact hs

/-- **The survey so far**, for a candidate whose home has degree `hd` and whose port `p` leads to
a node of degree `f p`: on a survey visit, the port of the visit is the survey pointer; every port
below the pointer, and every port once the survey is over, leads to a node of degree `≥ hdeg`. -/
def SurvP (hd : ℕ) (f : ℕ → ℕ) (s : St) : Prop :=
  (s.sts = .survey → s.away = true → s.op = s.pos) ∧
    ∀ p, p < hd → (p < s.pos ∨ s.sts = .sched) → s.hdeg ≤ f p

/-- **One step keeps the survey invariant** of a candidate that stays one. -/
theorem candStep_surv {hd : ℕ} {f : ℕ → ℕ} (hc : s.sts.cand = true) (hhd : s.hdeg = hd)
    (hdh : s.away = false → deg = hd) (hdv : s.away = true → deg = f s.op)
    (hP : SurvP hd f s) (hc' : (candStep deg arr x s O).1.sts.cand = true) :
    SurvP hd f (candStep deg arr x s O).1 := by
  have hsch : s.sts ≠ .survey → s.sts = .sched := by
    intro hsv
    cases e : s.sts <;> rw [e] at hc hsv <;>
      first | rfl | exact absurd hc (by decide) | exact absurd rfl hsv
  dsimp only [candStep] at hc' ⊢
  split_ifs at hc' ⊢
  all_goals (try dsimp only at hc' ⊢)
  · have ha : s.away = true := ‹s.away = true›
    have hac : (atNbr deg x s O).sts.cand = true := comeBack_cand s hc'
    have hast : (atNbr deg x s O).sts = s.sts := by
      rcases atNbr_sts deg x s O with e | e
      · rw [e] at hac
        exact absurd hac (by decide)
      · exact e
    have hle : s.hdeg ≤ deg := atNbr_le deg x s O (by
      rw [hast]
      intro e
      rw [e] at hc
      exact absurd hc (by decide))
    have hh : (comeBack s (atNbr deg x s O)).hdeg = s.hdeg := atNbr_hdeg deg x s O
    refine ⟨fun _ h => by simp [comeBack] at h, fun p hp hq => ?_⟩
    rw [hh]
    by_cases hsv : s.sts = .survey
    · have hop : s.op = s.pos := hP.1 hsv ha
      have hp1 : p < s.pos + 1 := by
        rcases hq with hq | hq
        · rwa [comeBack_pos s hsv] at hq
        · have := comeBack_sched s hq (by rw [hast, hsv]; decide)
          omega
      rcases Nat.lt_or_ge p s.pos with hlt | hge
      · exact hP.2 p hp (Or.inl hlt)
      · have heq : p = s.op := by omega
        rw [heq, ← hdv ha]
        exact hle
    · exact hP.2 p hp (Or.inr (hsch hsv))
  all_goals first
    | exact hP
    | (exfalso; simp [startWalk, Sts.cand] at hc'; done)
    | (exfalso; simp [Sts.cand] at hc'; done)
    | exact ⟨fun _ _ => rfl, fun p hp hq => hP.2 p hp hq⟩
    | exact ⟨fun h _ => absurd h ‹¬ s.sts = .survey›, fun p hp hq => hP.2 p hp hq⟩
    | exact ⟨fun h => absurd h (by simp), fun p hp _ => hP.2 p hp (Or.inl (by
        have hl : ¬ s.pos < deg := ‹¬ (resident deg O s).pos < deg›
        have := hdh (by simpa using ‹¬ s.away = true›)
        omega))⟩
    | (unfold candHome at hc' ⊢
       split_ifs at hc' ⊢
       · exfalso
         simp [Sts.cand] at hc'
       · exact hP)

/-- **Why a candidate gives up**: on a visit, a node of smaller degree or a candidate owner of
the same degree and a larger label; at home, a visitor whose home has a smaller degree, or the
same degree and a larger label. -/
theorem candStep_nonc (hc : s.sts.cand = true) (h : (candStep deg arr x s O).1.sts = .nonc) :
    (s.away = true ∧ (deg < s.hdeg ∨ ∃ a ∈ O, isOwner a = true ∧ a.2.sts.cand = true ∧
        deg = s.hdeg ∧ x < a.1)) ∨
      (s.away = false ∧ ∃ a ∈ O, isVis a = true ∧ (a.2.hdeg < deg ∨ (a.2.hdeg = deg ∧ x < a.1))) := by
  have hsn : s.sts ≠ .nonc := fun e => by
    rw [e] at hc
    exact absurd hc (by decide)
  dsimp only [candStep] at h
  split_ifs at h
  all_goals (try dsimp only at h)
  · left
    refine ⟨‹s.away = true›, ?_⟩
    have ha : (atNbr deg x s O).sts = .nonc := by
      rcases comeBack_sts s (atNbr deg x s O) with e | e
      · rw [e] at h
        exact absurd h (by decide)
      · rw [e] at h
        exact h
    exact atNbr_nonc deg x s O hsn ha
  all_goals first
    | exact (hsn h).elim
    | (exfalso; simp [startWalk] at h)
    | (right
       unfold candHome at h
       split_ifs at h with hv
       · exact ⟨by simpa using ‹¬ s.away = true›, hv⟩
       · exact (hsn h).elim)

end cand

/-! ## Candidates: one step -/

section step

variable {deg : ℕ} {arr : ℕ → ℕ} {x : ℕ} {s : St} {O : Multiset (ℕ × St)}

theorem step_cand (hc : s.sts.cand = true) : step deg arr (x, s) O = candStep deg arr x s O := by
  cases hst : s.sts <;> rw [hst] at hc <;> simp only [step, hst] <;> exact absurd hc (by decide)

/-- **A step never lowers the level.** -/
theorem step_lvl : lvl s.sts ≤ lvl (step deg arr (x, s) O).1.sts := by
  cases hst : s.sts with
  | init => exact Nat.zero_le _
  | survey =>
    rw [step_cand (by rw [hst]; rfl : s.sts.cand = true)]
    exact one_le_lvl (candStep_ne_init deg arr x s O (by rw [hst]; decide))
  | sched =>
    rw [step_cand (by rw [hst]; rfl : s.sts.cand = true)]
    rcases candStep_sts4 deg arr x s O with h | h | h | h <;> rw [h] <;> simp [lvl, hst]
  | nonc =>
    rw [step_nonc deg arr (x, s) O hst]
    show lvl .nonc ≤ lvl s.sts
    simp [hst]
  | lead =>
    simp only [step, hst]
    split_ifs
    all_goals first
      | (simp [lvl]; done)
      | (show lvl .lead ≤ lvl s.sts; simp [hst])
  | gwalk =>
    simp only [step, hst]
    split_ifs
    all_goals first
      | (rcases walkStep_sts4 deg arr x s O with h | h | h | h <;> rw [h] <;> simp [lvl, hst])
      | (show lvl .gwalk ≤ lvl s.sts; simp [hst])
  | lose =>
    simp only [step, hst]
    split_ifs
    all_goals first
      | (rcases loseStep_sts2 s with h | h <;> rw [h] <;> simp [lvl, hst])
      | (show lvl .lose ≤ lvl s.sts; simp [hst])

/-- Out of the dispersion, a step keeps `hdeg`. -/
theorem step_hdeg (h : s.sts ≠ .init) : (step deg arr (x, s) O).1.hdeg = s.hdeg := by
  cases hst : s.sts with
  | init => exact absurd hst h
  | survey =>
    rw [step_cand (by rw [hst]; rfl : s.sts.cand = true)]
    exact candStep_hdeg deg arr x s O
  | sched =>
    rw [step_cand (by rw [hst]; rfl : s.sts.cand = true)]
    exact candStep_hdeg deg arr x s O
  | nonc =>
    exact (congrArg (fun r : St × AgentAct ℕ => r.1.hdeg)
      (step_nonc deg arr (x, s) O hst)).trans rfl
  | lead =>
    simp only [step, hst]
    split_ifs <;> rfl
  | gwalk =>
    simp only [step, hst]
    split_ifs <;> first | rfl | exact walkStep_hdeg deg arr x s O
  | lose =>
    simp only [step, hst]
    split_ifs <;> first | rfl | exact loseStep_hdeg s

/-- **Settling**, as a step: a surveying candidate with pointer `0` and `hdeg = deg`, staying. -/
theorem step_settled (hs : s.sts = .init) (h : (step deg arr (x, s) O).1.sts ≠ .init) :
    (step deg arr (x, s) O).1.sts = .survey ∧ (step deg arr (x, s) O).1.pos = 0 ∧
      (step deg arr (x, s) O).1.away = s.away ∧ (step deg arr (x, s) O).1.hdeg = deg ∧
      (step deg arr (x, s) O).2 = .stay := by
  have e : step deg arr (x, s) O =
      if s.rd % 3 = 0 then dispStep deg arr x s O else (s, .stay) := by
    simp only [step, hs]
  rw [e] at h ⊢
  split_ifs at h ⊢
  · exact dispStep_settled deg arr x s O hs h
  · exact absurd hs h

end step

/-! ## Candidates in the run -/

namespace KRun

variable (R : KRun n D k)

theorem lvl_succ (t : ℕ) (i : Fin k) : lvl (R.rc t i).sts ≤ lvl (R.rc (t + 1) i).sts := by
  rw [R.sts_succ]
  exact step_lvl

/-- **Levels never go down** in the run. -/
theorem lvl_mono {t s : ℕ} (hts : t ≤ s) (i : Fin k) :
    lvl (R.rc t i).sts ≤ lvl (R.rc s i).sts := by
  induction s, hts using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact ih.trans (R.lvl_succ s i)

/-- A candidate in round `s` was a candidate in every earlier round out of the dispersion. -/
theorem cand_of_le {t s : ℕ} {i : Fin k} (hts : t ≤ s) (h0 : (R.rc t i).sts ≠ .init)
    (hc : (R.rc s i).sts.cand = true) : (R.rc t i).sts.cand = true :=
  cand_of_lvl (R.lvl_mono hts i) h0 hc

/-- Once the survey is over, it never starts again. -/
theorem not_survey_of_le {t s : ℕ} {i : Fin k} (hts : t ≤ s) (h : (R.rc t i).sts = .sched) :
    (R.rc s i).sts ≠ .survey :=
  not_survey_of_lvl (R.lvl_mono hts i) h

theorem hdeg_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).hdeg =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.hdeg := by
  rw [R.rc_succ]
  exact (congrArg St.hdeg (rule_fst _ _ _ _)).trans rfl

theorem spos_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).pos =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.pos := by
  rw [R.rc_succ]
  exact (congrArg St.pos (rule_fst _ _ _ _)).trans rfl

/-- **Settling in the run**: a surveying candidate at home, pointer `0`, `hdeg` the degree of
the node, which it does not leave. -/
theorem settle_succ {t : ℕ} {u : Fin k} (h0 : (R.rc t u).sts = .init)
    (h1 : (R.rc (t + 1) u).sts ≠ .init) :
    (R.rc (t + 1) u).sts = .survey ∧ (R.rc (t + 1) u).pos = 0 ∧ (R.rc (t + 1) u).away = false ∧
      (R.rc (t + 1) u).hdeg = R.G.degree (R.pos t u) ∧ R.pos (t + 1) u = R.pos t u := by
  rw [R.sts_succ] at h1
  obtain ⟨hs1, hp1, ha1, hd1, hst1⟩ := step_settled h0 h1
  refine ⟨(R.sts_succ t u).trans hs1, (R.spos_succ t u).trans hp1, ?_,
    (R.hdeg_succ t u).trans hd1,
    (R.pos_succ' t u).trans (congrArg (mv R.G (R.pos t u)) hst1)⟩
  rw [R.away_succ, ha1]
  exact (R.away_ok t u).away_false (by rw [h0]; rfl) (by rw [h0]; rfl)

/-- **`hdeg` is the degree of the home**, for an agent out of the dispersion. -/
theorem hdeg_eq : ∀ (t : ℕ) (u : Fin k), (R.rc t u).sts ≠ .init →
    (R.rc t u).hdeg = R.G.degree (R.home t u)
  | 0, u, h => by
    rw [R.hinit] at h
    exact (h rfl).elim
  | t + 1, u, h => by
    by_cases h0 : (R.rc t u).sts = .init
    · obtain ⟨hs1, -, ha1, hd1, hp1⟩ := R.settle_succ h0 h
      have hw : (R.rc (t + 1) u).sts.walk = false := by rw [hs1]; rfl
      rw [R.home_eq_pos hw ha1, hd1, hp1]
    · rw [R.hdeg_succ, step_hdeg h0, R.home_succ h0]
      exact hdeg_eq t u h0

/-- **The survey invariant** in every round. -/
theorem surv_ok : ∀ (t : ℕ) (u : Fin k), (R.rc t u).sts.cand = true →
    SurvP (R.G.degree (R.home t u)) (fun p => R.G.degree (nb R.G (R.home t u) p)) (R.rc t u)
  | 0, u, hc => by
    rw [R.hinit] at hc
    exact absurd hc (by decide)
  | t + 1, u, hc => by
    by_cases h0 : (R.rc t u).sts = .init
    · obtain ⟨hs1, hp1, ha1, -, -⟩ := R.settle_succ h0 (ne_init_of_cand hc)
      refine ⟨fun _ ha => ?_, fun p _ hq => ?_⟩
      · rw [ha1] at ha
        exact absurd ha (by decide)
      · rw [hp1, hs1] at hq
        rcases hq with hq | hq
        · exact absurd hq (Nat.not_lt_zero _)
        · exact absurd hq (by decide)
    · have hct : (R.rc t u).sts.cand = true := R.cand_of_le (Nat.le_succ t) h0 hc
      have hP := surv_ok t u hct
      have hw := walk_of_cand hct
      have hc1 : (candStep (R.G.degree (R.pos t u)) (rv R.G (R.pos t u)) (R.lab u) (R.rc t u)
          (kobs R.lab (R.pos t) (R.rc t) u)).1.sts.cand = true := by
        rw [← step_cand hct, ← R.sts_succ]
        exact hc
      have key := candStep_surv (R.G.degree (R.pos t u)) (rv R.G (R.pos t u)) (R.lab u)
        (R.rc t u) (kobs R.lab (R.pos t) (R.rc t) u) hct (R.hdeg_eq t u h0)
        (fun ha => by rw [R.home_eq_pos hw ha]) (fun ha => by rw [(R.visit_ok t u hct ha).1])
        hP hc1
      rw [← step_cand hct] at key
      rw [R.home_succ h0, R.rc_succ]
      unfold kout
      rw [rule_fst]
      exact key

/-- **A candidate past its survey sits on a local minimum of the degree.** -/
theorem sched_min {t : ℕ} {u : Fin k} (hs : (R.rc t u).sts = .sched) (p : ℕ)
    (hp : p < R.G.degree (R.home t u)) :
    R.G.degree (R.home t u) ≤ R.G.degree (nb R.G (R.home t u) p) := by
  have hc : (R.rc t u).sts.cand = true := by rw [hs]; rfl
  have h := (R.surv_ok t u hc).2 p hp (Or.inr hs)
  rwa [R.hdeg_eq t u (ne_init_of_cand hc)] at h

/-- **Why a candidate gives up**, in the run: some node has a smaller degree than its home, or
some agent out of the dispersion has a home of the same degree and a larger label. -/
theorem nonc_witness {t : ℕ} {u : Fin k} (hc : (R.rc t u).sts.cand = true)
    (hn : (R.rc (t + 1) u).sts = .nonc) :
    (∃ v : Fin n, R.G.degree v < R.G.degree (R.home t u)) ∨
      ∃ o, (R.rc t o).sts ≠ .init ∧ R.G.degree (R.home t o) = R.G.degree (R.home t u) ∧
        R.lab u < R.lab o := by
  rw [R.sts_succ, step_cand hc] at hn
  have hd := R.hdeg_eq t u (ne_init_of_cand hc)
  rcases candStep_nonc _ _ _ _ _ hc hn with ⟨-, h1 | ⟨a, hao, ho, -, hdg, hl⟩⟩ |
      ⟨ha, a, hav, hv, hl⟩
  · exact Or.inl ⟨R.pos t u, by rw [← hd]; exact h1⟩
  · obtain ⟨o, -, -, rfl, hno, hho⟩ := R.owner_at hao ho
    refine Or.inr ⟨o, hno, ?_, hl⟩
    rw [hho, hdg, hd]
  · obtain ⟨o, -, -, rfl⟩ := mem_kobs.1 hav
    have hv' : (R.rc t o).sts.cand = true ∧ (R.rc t o).away = true := by simpa [isVis] using hv
    have hno := ne_init_of_cand hv'.1
    have hdo := R.hdeg_eq t o hno
    have hpu : R.pos t u = R.home t u := (R.home_eq_pos (walk_of_cand hc) ha).symm
    rcases hl with hl | ⟨hl1, hl2⟩
    · refine Or.inl ⟨R.home t o, ?_⟩
      rw [← hdo, ← hpu]
      exact hl
    · have hl1' : (R.rc t o).hdeg = R.G.degree (R.pos t u) := hl1
      refine Or.inr ⟨o, hno, ?_, hl2⟩
      rw [← hdo, hl1', hpu]

/-- **The candidate of smallest key never gives up** (core of Lemma 8): if no node has a smaller
degree than its home, and no agent out of the dispersion with a home of the same degree has a
larger label, a candidate does not become a non-candidate. -/
theorem cand_keep {t : ℕ} {u : Fin k} (hc : (R.rc t u).sts.cand = true)
    (hmin : ∀ v : Fin n, R.G.degree (R.home t u) ≤ R.G.degree v)
    (hmax : ∀ o, (R.rc t o).sts ≠ .init →
      R.G.degree (R.home t o) = R.G.degree (R.home t u) → R.lab o ≤ R.lab u) :
    (R.rc (t + 1) u).sts ≠ .nonc := by
  intro hn
  rcases R.nonc_witness hc hn with ⟨v, hv⟩ | ⟨o, ho, hd, hl⟩
  · exact absurd (hmin v) (by omega)
  · exact absurd (hmax o ho hd) (by omega)

end KRun

/-! ## Candidates, liveness: levels and parts of a step -/

theorem survey_of_le {a b : Sts} (hab : lvl a ≤ lvl b) (ha : a ≠ .init) (hb : b = .survey) :
    a = .survey := by
  subst hb
  revert hab ha
  cases a <;> decide

theorem sched_of_lvl {a b c : Sts} (hab : lvl a ≤ lvl b) (hbc : lvl b ≤ lvl c) (ha : a = .sched)
    (hc : c.cand = true) : b = .sched := by
  subst ha
  revert hab hbc hc
  cases b <;> cases c <;> decide

theorem nonc_of_lvl {a b : Sts} (hab : lvl a ≤ lvl b) (ha : a = .nonc) : b = .nonc := by
  subst ha
  revert hab
  cases b <;> decide

section cand2

variable (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St))

/-- **Slot 1, past the survey**: visit the port of the cycle when the block's bit is set, else
stay home. -/
theorem candStep_s1 (hs : s.sts = .sched) (ha : s.away = false) (hr : s.rd % 3 = 1) :
    (candStep deg arr x s O).1.sts = .sched ∧
      ((0 < deg ∧ hbit x (s.rd / 3 / deg) = true) →
        (candStep deg arr x s O).1.away = true ∧ (candStep deg arr x s O).1.op = s.rd / 3 % deg ∧
        (candStep deg arr x s O).2 = .leave (s.rd / 3 % deg)) ∧
      (¬ (0 < deg ∧ hbit x (s.rd / 3 / deg) = true) →
        (candStep deg arr x s O).1.away = false ∧ (candStep deg arr x s O).2 = .stay) := by
  dsimp only [candStep]
  rw [ite_eq_right (show ¬ (s.away = true) by simp [ha]),
    ite_eq_right (show ¬ (s.rd % 3 = 0) by omega), ite_eq_left hr,
    ite_eq_right (show ¬ (s.sts = Sts.survey) by rw [hs]; decide)]
  split_ifs with hb
  · exact ⟨hs, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd hb h⟩
  · exact ⟨hs, fun h => absurd h hb, fun _ => ⟨ha, rfl⟩⟩

/-- **Slot 1, surveying**: a candidate still surveying after the step had a port left, and left
by it. -/
theorem candStep_s1_survey (hs : s.sts = .survey) (ha : s.away = false) (hr : s.rd % 3 = 1)
    (hc' : (candStep deg arr x s O).1.sts = .survey) :
    s.pos < deg ∧ (candStep deg arr x s O).1.away = true ∧
      (candStep deg arr x s O).1.pos = s.pos := by
  dsimp only [candStep] at hc' ⊢
  rw [ite_eq_right (show ¬ (s.away = true) by simp [ha]),
    ite_eq_right (show ¬ (s.rd % 3 = 0) by omega), ite_eq_left hr, ite_eq_left hs] at hc' ⊢
  split_ifs at hc' ⊢ with hp
  exact ⟨hp, rfl, rfl⟩

/-- At home, a step keeps the survey pointer. -/
theorem candStep_pos_home (ha : s.away = false) : (candStep deg arr x s O).1.pos = s.pos := by
  dsimp only [candStep]
  rw [ite_eq_right (show ¬ (s.away = true) by simp [ha])]
  split_ifs
  all_goals first
    | rfl
    | (unfold candHome; split_ifs <;> rfl)

/-- Back from a survey visit, the pointer moves on. -/
theorem candStep_pos_away (ha : s.away = true) (hr : s.rd % 3 = 2) (hs : s.sts = .survey) :
    (candStep deg arr x s O).1.pos = s.pos + 1 := by
  dsimp only [candStep]
  rw [ite_eq_left ha, ite_eq_left hr]
  exact comeBack_pos s hs

/-- **A visitor meets a candidate owner** of its degree and a larger label: it gives up. -/
theorem candStep_vis_nonc {y : ℕ} {o : St} (ha : s.away = true) (hr : s.rd % 3 = 2)
    (hd : deg = s.hdeg) (ho : owner O = some (y, o)) (hoc : o.sts.cand = true) (hxy : x < y) :
    (candStep deg arr x s O).1.sts = .nonc := by
  have hon : o.sts ≠ .nonc := fun e => by
    rw [e] at hoc
    exact absurd hoc (by decide)
  have h1 : (atNbr deg x s O).sts = .nonc := by
    unfold atNbr
    simp [ho, hon, hoc, hxy, hd]
  simp [candStep, ha, hr, comeBack, h1]

/-- **A candidate at home meets a visitor** of its degree and a larger label: it gives up. -/
theorem candStep_home_nonc (ha : s.away = false) (hr : s.rd % 3 = 2)
    (hv : ∃ a ∈ O, isVis a = true ∧ a.2.hdeg = deg ∧ x < a.1) :
    (candStep deg arr x s O).1.sts = .nonc := by
  obtain ⟨a, haO, hva, hda, hxa⟩ := hv
  have h1 : (candHome deg x (resident deg O s) O).sts = .nonc := by
    unfold candHome
    exact (congrArg St.sts (ite_eq_left ⟨a, haO, hva, Or.inr ⟨hda, hxa⟩⟩)).trans rfl
  simp [candStep, ha, hr, h1]

end cand2

namespace KRun

variable (R : KRun n D k)

theorem sched_mid {t1 r T : ℕ} {i : Fin k} (h1 : t1 ≤ r) (h2 : r ≤ T)
    (hs : (R.rc t1 i).sts = .sched) (hc : (R.rc T i).sts.cand = true) : (R.rc r i).sts = .sched :=
  sched_of_lvl (R.lvl_mono h1 i) (R.lvl_mono h2 i) hs hc

theorem nonc_le {t s : ℕ} {i : Fin k} (h : t ≤ s) (hn : (R.rc t i).sts = .nonc) :
    (R.rc s i).sts = .nonc :=
  nonc_of_lvl (R.lvl_mono h i) hn

/-! ### The survey ends -/

/-- A candidate still surveying after a round of slot 1 had a port of its home left. -/
theorem survey_lt {t : ℕ} {u : Fin k} (hr : t % 3 = 1) (h0 : (R.rc t u).sts = .survey)
    (h1 : (R.rc (t + 1) u).sts = .survey) : (R.rc t u).pos < R.G.degree (R.home t u) := by
  have hct : (R.rc t u).sts.cand = true := by rw [h0]; rfl
  have ha0 : (R.rc t u).away = false := R.cand_home hct (by omega)
  have hrd0 : (R.rc t u).rd % 3 = 1 := by rw [R.rd_eq t u (nf_of_cand hct)]; exact hr
  have hs1' : (candStep (R.G.degree (R.pos t u)) (rv R.G (R.pos t u)) (R.lab u) (R.rc t u)
      (kobs R.lab (R.pos t) (R.rc t) u)).1.sts = .survey := by
    rw [← step_cand hct, ← R.sts_succ t u]
    exact h1
  rw [R.home_eq_pos (walk_of_cand hct) ha0]
  exact (candStep_s1_survey _ _ _ _ _ h0 ha0 hrd0 hs1').1

/-- **A survey visit moves the pointer on**: three rounds after slot 1, a candidate still
surveying has its pointer one further. -/
theorem survey_step3 {t : ℕ} {u : Fin k} (hr : t % 3 = 1) (h0 : (R.rc t u).sts = .survey)
    (h3 : (R.rc (t + 1 + 1 + 1) u).sts = .survey) :
    (R.rc (t + 1 + 1 + 1) u).pos = (R.rc t u).pos + 1 := by
  have hni : (R.rc t u).sts ≠ .init := by rw [h0]; decide
  have hs1 : (R.rc (t + 1) u).sts = .survey :=
    survey_of_le (R.lvl_mono (by omega : t + 1 ≤ t + 1 + 1 + 1) u)
      (R.ne_init_le hni _ (by omega)) h3
  have hs2 : (R.rc (t + 1 + 1) u).sts = .survey :=
    survey_of_le (R.lvl_mono (by omega : t + 1 + 1 ≤ t + 1 + 1 + 1) u)
      (R.ne_init_le hni _ (by omega)) h3
  have hc0 : (R.rc t u).sts.cand = true := by rw [h0]; rfl
  have hc1 : (R.rc (t + 1) u).sts.cand = true := by rw [hs1]; rfl
  have hc2 : (R.rc (t + 1 + 1) u).sts.cand = true := by rw [hs2]; rfl
  have ha0 : (R.rc t u).away = false := R.cand_home hc0 (by omega)
  have ha2 : (R.rc (t + 1 + 1) u).away = false := R.cand_home hc2 (by omega)
  have hrd0 : (R.rc t u).rd % 3 = 1 := by rw [R.rd_eq t u (nf_of_cand hc0)]; exact hr
  have hrd1 : (R.rc (t + 1) u).rd % 3 = 2 := by rw [R.rd_eq (t + 1) u (nf_of_cand hc1)]; omega
  have hs1' : (candStep (R.G.degree (R.pos t u)) (rv R.G (R.pos t u)) (R.lab u) (R.rc t u)
      (kobs R.lab (R.pos t) (R.rc t) u)).1.sts = .survey := by
    rw [← step_cand hc0, ← R.sts_succ t u]
    exact hs1
  obtain ⟨-, ha1, hp1⟩ := candStep_s1_survey _ _ _ _ _ h0 ha0 hrd0 hs1'
  have e1 : (R.rc (t + 1) u).pos = (R.rc t u).pos := by
    rw [R.spos_succ t u, step_cand hc0]
    exact hp1
  have ea1 : (R.rc (t + 1) u).away = true := by
    rw [R.away_succ t u, step_cand hc0]
    exact ha1
  have e2 : (R.rc (t + 1 + 1) u).pos = (R.rc (t + 1) u).pos + 1 := by
    rw [R.spos_succ (t + 1) u, step_cand hc1]
    exact candStep_pos_away _ _ _ _ _ ea1 hrd1 hs1
  have e3 : (R.rc (t + 1 + 1 + 1) u).pos = (R.rc (t + 1 + 1) u).pos := by
    rw [R.spos_succ (t + 1 + 1) u, step_cand hc2]
    exact candStep_pos_home _ _ _ _ _ ha2
  omega

/-- Every three rounds of the survey move the pointer on. -/
theorem survey_steps {t0 : ℕ} {u : Fin k} (hr : t0 % 3 = 1) (h0 : (R.rc t0 u).sts ≠ .init) :
    ∀ j, (R.rc (t0 + 3 * j) u).sts = .survey → (R.rc t0 u).pos + j ≤ (R.rc (t0 + 3 * j) u).pos
  | 0, _ => by simp
  | j + 1, h => by
    have e : t0 + 3 * (j + 1) = t0 + 3 * j + 1 + 1 + 1 := by ring
    rw [e] at h ⊢
    have hj : (R.rc (t0 + 3 * j) u).sts = .survey :=
      survey_of_le (R.lvl_mono (by omega : t0 + 3 * j ≤ t0 + 3 * j + 1 + 1 + 1) u)
        (R.ne_init_le h0 _ (by omega)) h
    have ih := survey_steps hr h0 j hj
    have := R.survey_step3 (by omega : (t0 + 3 * j) % 3 = 1) hj h
    omega

/-- The round by which every survey is over. -/
def TS : ℕ := R.TD + 3 * (∑ v, R.G.degree v) + 4

/-- **Every survey is over by round `TS`.** -/
theorem no_survey {t : ℕ} (ht : R.TS ≤ t) (u : Fin k) : (R.rc t u).sts ≠ .survey := by
  intro hs
  have hTD : R.TD % 3 = 0 := Nat.mul_mod_right 3 _
  have hTS : R.TS = R.TD + 3 * (∑ v, R.G.degree v) + 4 := rfl
  have h0 : (R.rc (R.TD + 1) u).sts ≠ .init := R.ne_init_le (R.dispersed u) _ (by omega)
  have hA : (R.rc (R.TD + 1 + 3 * (∑ v, R.G.degree v)) u).sts = .survey :=
    survey_of_le (R.lvl_mono (by omega) u) (R.ne_init_le h0 _ (by omega)) hs
  have hB : (R.rc (R.TD + 1 + 3 * (∑ v, R.G.degree v) + 1) u).sts = .survey :=
    survey_of_le (R.lvl_mono (by omega) u) (R.ne_init_le h0 _ (by omega)) hs
  have hlt := R.survey_lt (by omega) hA hB
  have hge := R.survey_steps (by omega) h0 (∑ v, R.G.degree v) hA
  have hdeg : R.G.degree (R.home (R.TD + 1 + 3 * (∑ v, R.G.degree v)) u) ≤
      ∑ v, R.G.degree v :=
    Finset.single_le_sum (fun v _ => Nat.zero_le (R.G.degree v)) (Finset.mem_univ _)
  omega

/-! ### The meeting schedule -/

/-- **A candidate past its survey in slot 1**: still such a candidate next round; it visits the
port of the cycle when the block's bit is set, else it stays home. -/
theorem sched_s1 {t : ℕ} {u : Fin k} (hr : t % 3 = 1) (hs : (R.rc t u).sts = .sched) :
    (R.rc (t + 1) u).sts = .sched ∧
    ((0 < R.G.degree (R.home t u) ∧ hbit (R.lab u) (t / 3 / R.G.degree (R.home t u)) = true) →
      (R.rc (t + 1) u).away = true ∧ (R.rc (t + 1) u).op = t / 3 % R.G.degree (R.home t u) ∧
        R.pos (t + 1) u = nb R.G (R.home t u) (t / 3 % R.G.degree (R.home t u))) ∧
    (¬ (0 < R.G.degree (R.home t u) ∧ hbit (R.lab u) (t / 3 / R.G.degree (R.home t u)) = true) →
      (R.rc (t + 1) u).away = false) := by
  have hc : (R.rc t u).sts.cand = true := by rw [hs]; rfl
  have ha0 : (R.rc t u).away = false := R.cand_home hc (by omega)
  have hrd : (R.rc t u).rd = t := R.rd_eq t u (nf_of_cand hc)
  have hrd1 : (R.rc t u).rd % 3 = 1 := by rw [hrd]; exact hr
  have hp : R.pos t u = R.home t u := (R.home_eq_pos (walk_of_cand hc) ha0).symm
  obtain ⟨h1, h2, h3⟩ := candStep_s1 (R.G.degree (R.pos t u)) (rv R.G (R.pos t u)) (R.lab u)
    (R.rc t u) (kobs R.lab (R.pos t) (R.rc t) u) hs ha0 hrd1
  refine ⟨by rw [R.sts_succ t u, step_cand hc]; exact h1, fun hb => ?_, fun hb => ?_⟩
  · have hb' : 0 < R.G.degree (R.pos t u) ∧
        hbit (R.lab u) ((R.rc t u).rd / 3 / R.G.degree (R.pos t u)) = true := by
      rw [hrd, hp]
      exact hb
    obtain ⟨e1, e2, e3⟩ := h2 hb'
    refine ⟨by rw [R.away_succ t u, step_cand hc]; exact e1, ?_, ?_⟩
    · rw [R.op_succ t u, step_cand hc, e2, hrd, hp]
    · rw [R.pos_succ' t u, step_cand hc, e3]
      show nb R.G (R.pos t u) ((R.rc t u).rd / 3 % R.G.degree (R.pos t u)) = _
      rw [hrd, hp]
  · have hb' : ¬ (0 < R.G.degree (R.pos t u) ∧
        hbit (R.lab u) ((R.rc t u).rd / 3 / R.G.degree (R.pos t u)) = true) := by
      rw [hrd, hp]
      exact hb
    rw [R.away_succ t u, step_cand hc]
    exact (h3 hb').1

/-- **The owner of a home** is the agent whose home it is, when it is there. -/
theorem owner_eq {t : ℕ} {w o : Fin k} (hne : o ≠ w) (hh : (R.rc t o).sts.home = true)
    (hoa : (R.rc t o).away = false) (hpos : R.pos t w = R.home t o) :
    owner (kobs R.lab (R.pos t) (R.rc t) w) = some (R.lab o, R.rc t o) := by
  have hno := ne_init_of_home hh
  have hpo : R.pos t o = R.home t o := (R.home_eq_pos (walk_of_home hh) hoa).symm
  have hmem : (R.lab o, R.rc t o) ∈ kobs R.lab (R.pos t) (R.rc t) w :=
    mem_kobs.2 ⟨o, hne, hpo.trans hpos.symm, rfl⟩
  have hown : isOwner (R.lab o, R.rc t o) = true := by simp [isOwner, hh, hoa]
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (owner_ne_none hmem hown)
  obtain ⟨hai, haw⟩ := owner_spec ha
  obtain ⟨o', -, -, rfl, hno', hho'⟩ := R.owner_at hai haw
  rw [ha, R.home_inj hno' hno (hho'.trans hpos)]

/-- **A meeting in slot 2**: a candidate visiting the home of a candidate of the same degree,
which is at home; the smaller label gives up. -/
theorem meet_at {t : ℕ} {u o : Fin k} (hr : t % 3 = 2)
    (hu : (R.rc t u).sts.cand = true) (hua : (R.rc t u).away = true)
    (ho : (R.rc t o).sts.cand = true) (hoa : (R.rc t o).away = false)
    (hpos : R.pos t u = R.home t o)
    (hdeg : R.G.degree (R.home t o) = R.G.degree (R.home t u)) :
    (R.lab u < R.lab o → (R.rc (t + 1) u).sts = .nonc) ∧
      (R.lab o < R.lab u → (R.rc (t + 1) o).sts = .nonc) := by
  have hne : o ≠ u := by
    rintro rfl
    rw [hua] at hoa
    exact absurd hoa (by decide)
  have hpo : R.pos t o = R.home t o := (R.home_eq_pos (walk_of_cand ho) hoa).symm
  have hdu := R.hdeg_eq t u (ne_init_of_cand hu)
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · rw [R.sts_succ t u, step_cand hu]
    exact candStep_vis_nonc _ _ _ _ _ hua (by rw [R.rd_eq t u (nf_of_cand hu)]; exact hr)
      (by rw [hpos, hdeg, hdu]) (R.owner_eq hne (home_of_cand ho) hoa hpos) ho hl
  · rw [R.sts_succ t o, step_cand ho]
    exact candStep_home_nonc _ _ _ _ _ hoa (by rw [R.rd_eq t o (nf_of_cand ho)]; exact hr)
      ⟨(R.lab u, R.rc t u), mem_kobs.2 ⟨u, hne.symm, hpos.trans hpo.symm, rfl⟩,
        by simp [isVis, hu, hua],
        by show (R.rc t u).hdeg = R.G.degree (R.pos t o); rw [hdu, ← hdeg, hpo], hl⟩

/-- **One direction of a meeting**: in a block where `v`'s bit is set and `w`'s is not, `v` visits
the home of its neighbour `w` of the same degree while `w` is at home, so one of them gives up;
both cannot still be candidates after that block. -/
theorem meet_dir {t1 T b p d : ℕ} {v w : Fin k}
    (hv : (R.rc t1 v).sts = .sched) (hw : (R.rc t1 w).sts = .sched)
    (hvT : (R.rc T v).sts.cand = true) (hwT : (R.rc T w).sts.cand = true)
    (hd : R.G.degree (R.home t1 v) = d) (hp : p < d)
    (hadj : nb R.G (R.home t1 v) p = R.home t1 w) (hdw : R.G.degree (R.home t1 w) = d)
    (hb1 : t1 ≤ 3 * (p + b * d)) (hb2 : 3 * (p + b * d) + 3 ≤ T)
    (hxv : hbit (R.lab v) b = true) (hxw : hbit (R.lab w) b = false) : False := by
  have hdpos : 0 < d := by omega
  have hvni : (R.rc t1 v).sts ≠ .init := by rw [hv]; decide
  have hwni : (R.rc t1 w).sts ≠ .init := by rw [hw]; decide
  obtain ⟨c, hc⟩ : ∃ c, c = p + b * d := ⟨_, rfl⟩
  rw [← hc] at hb1 hb2
  have hdiv : c / d = b := by
    rw [hc, Nat.add_mul_div_right _ _ hdpos, Nat.div_eq_of_lt hp, Nat.zero_add]
  have hmod : c % d = p := by
    rw [hc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  have hr3 : (3 * c + 1) % 3 = 1 := by omega
  have hrd3 : (3 * c + 1) / 3 = c := by omega
  have hsv : (R.rc (3 * c + 1) v).sts = .sched := R.sched_mid (by omega) (by omega) hv hvT
  have hsw : (R.rc (3 * c + 1) w).sts = .sched := R.sched_mid (by omega) (by omega) hw hwT
  have hhv : R.home (3 * c + 1) v = R.home t1 v := R.home_le hvni _ (by omega)
  have hhw : R.home (3 * c + 1) w = R.home t1 w := R.home_le hwni _ (by omega)
  obtain ⟨hv1, hv2, -⟩ := R.sched_s1 hr3 hsv
  obtain ⟨hw1, -, hw3⟩ := R.sched_s1 hr3 hsw
  rw [hhv, hd, hrd3, hdiv, hmod] at hv2
  rw [hhw, hdw, hrd3, hdiv] at hw3
  obtain ⟨hva, -, hvpos⟩ := hv2 ⟨hdpos, hxv⟩
  have hwa : (R.rc (3 * c + 1 + 1) w).away = false := hw3 (by rw [hxw]; simp)
  have hcv : (R.rc (3 * c + 1 + 1) v).sts.cand = true := by rw [hv1]; rfl
  have hcw : (R.rc (3 * c + 1 + 1) w).sts.cand = true := by rw [hw1]; rfl
  have hhv1 : R.home (3 * c + 1 + 1) v = R.home t1 v := R.home_le hvni _ (by omega)
  have hhw1 : R.home (3 * c + 1 + 1) w = R.home t1 w := R.home_le hwni _ (by omega)
  obtain ⟨m1, m2⟩ := R.meet_at (t := 3 * c + 1 + 1) (by omega) hcv hva hcw hwa
    (by rw [hvpos, hadj, hhw1]) (by rw [hhw1, hhv1, hdw, hd])
  have hne : R.lab v ≠ R.lab w := by
    intro e
    have hvw : v = w := R.hlab e
    subst hvw
    rw [hxv] at hxw
    exact absurd hxw (by decide)
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := R.nonc_le (s := T) (by omega) (m1 hl)
    rw [this] at hvT
    exact absurd hvT (by decide)
  · have := R.nonc_le (s := T) (by omega) (m2 hl)
    rw [this] at hwT
    exact absurd hwT (by decide)

/-- **Neighbours of the same degree meet** (Lemma 5, in the global-time variant): two candidates
past their survey on adjacent homes of the same degree `d` are not both candidates
`3 d (2 (per x + per y) + 1)` rounds later. -/
theorem meet {t1 q : ℕ} {u o : Fin k} (hu : (R.rc t1 u).sts = .sched)
    (ho : (R.rc t1 o).sts = .sched) (hq : q < R.G.degree (R.home t1 u))
    (hadj : nb R.G (R.home t1 u) q = R.home t1 o)
    (hdeg : R.G.degree (R.home t1 o) = R.G.degree (R.home t1 u))
    (huT : (R.rc (t1 + 3 * R.G.degree (R.home t1 u) *
      (2 * (per (R.lab u) + per (R.lab o)) + 1)) u).sts.cand = true)
    (hoT : (R.rc (t1 + 3 * R.G.degree (R.home t1 u) *
      (2 * (per (R.lab u) + per (R.lab o)) + 1)) o).sts.cand = true) : False := by
  obtain ⟨d, hd⟩ : ∃ d, R.G.degree (R.home t1 u) = d := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, per (R.lab u) + per (R.lab o) = P := ⟨_, rfl⟩
  have e4 : 3 * d * (2 * P + 1) = 6 * (P * d) + 3 * d := by ring
  rw [hd, hP, e4] at huT hoT
  have hq' : q < d := by rw [← hd]; exact hq
  have hdpos : 0 < d := by omega
  have hne : R.lab u ≠ R.lab o := by
    intro e
    have huo : u = o := R.hlab e
    subst huo
    exact R.hloop _ q hq hadj
  obtain ⟨b, hb0, hbl, hbne⟩ := hbit_separates hne (t1 / (3 * d) + 1)
  rw [hP] at hbl
  have he : 0 < 3 * d := by omega
  have hlo : t1 < b * (3 * d) := (Nat.div_lt_iff_lt_mul he).1 (by omega)
  have hup : (b + 1) * (3 * d) ≤ (t1 / (3 * d) + 1 + 2 * P) * (3 * d) :=
    Nat.mul_le_mul_right _ (by omega)
  have hY := Nat.div_mul_le_self t1 (3 * d)
  have e1 : b * (3 * d) = 3 * (b * d) := by ring
  have e2 : (b + 1) * (3 * d) = 3 * (b * d) + 3 * d := by ring
  have e3 : (t1 / (3 * d) + 1 + 2 * P) * (3 * d) =
      t1 / (3 * d) * (3 * d) + 3 * d + 6 * (P * d) := by ring
  rw [e1] at hlo
  rw [e2, e3] at hup
  have hdo : R.G.degree (R.home t1 o) = d := hdeg.trans hd
  rcases Bool.eq_false_or_eq_true (hbit (R.lab u) b) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (hbit (R.lab o) b) with h2 | h2
  · exact hbne (h1.trans h2.symm)
  · exact R.meet_dir hu ho huT hoT hd hq' hadj hdo (by omega) (by omega) h1 h2
  · obtain ⟨hb1', hb2'⟩ := IDDFS.nb_back R.G (R.home t1 u) hq
    rw [hadj] at hb1' hb2'
    have hp' : rv R.G (R.home t1 u) q < d := by rw [← hdo]; exact hb2'
    exact R.meet_dir ho hu hoT huT hdo hp' hb1' hd (by omega) (by omega) h2 h1
  · exact hbne (h1.trans h2.symm)

end KRun

section cand3

variable (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St))

/-- A visit keeps the `seen` bits. -/
theorem atNbr_seen_mono {q : ℕ} (h : s.seen.testBit q = true) :
    (atNbr deg x s O).seen.testBit q = true := by
  unfold atNbr
  split_ifs with h1
  · exact h
  · split
    · exact h
    · split_ifs with h2 h3
      · show (s.seen ||| 2 ^ s.op).testBit q = true
        simp [Nat.testBit_or, h]
      · exact h
      · exact h

/-- **A candidate step keeps the `seen` bits.** -/
theorem candStep_seen_mono {q : ℕ} (h : s.seen.testBit q = true) :
    (candStep deg arr x s O).1.seen.testBit q = true := by
  dsimp only [candStep]
  split_ifs
  all_goals first
    | exact atNbr_seen_mono deg x s O h
    | exact h
    | (rw [candHome_seen]; exact h)

/-- **A visit to a non-candidate owner** of a node of degree at least `hdeg` makes the port of
the visit `seen`. -/
theorem candStep_visit_seen {y : ℕ} {o : St} (ha : s.away = true) (hr : s.rd % 3 = 2)
    (hd : s.hdeg ≤ deg) (ho : owner O = some (y, o)) (hon : o.sts = .nonc) :
    (candStep deg arr x s O).1.seen.testBit s.op = true := by
  have h1 : (atNbr deg x s O).seen = s.seen ||| 2 ^ s.op := by
    unfold atNbr
    simp [ho, hon, show ¬ deg < s.hdeg by omega]
  have h2 : (atNbr deg x s O).seen.testBit s.op = true := by
    rw [h1]
    simp [Nat.testBit_or]
  dsimp only [candStep]
  rw [ite_eq_left ha, ite_eq_left hr]
  exact h2

/-- **Slot 0, every port seen**: the candidate starts the global walk. -/
theorem candStep_s0 (ha : s.away = false) (hr : s.rd % 3 = 0)
    (hall : ∀ q, q < deg → s.seen.testBit q = true) :
    (candStep deg arr x s O).1.sts = .gwalk := by
  have hA : allSeen deg (resident deg O s).seen = true := by
    simp only [allSeen, List.all_eq_true, List.mem_range]
    intro p hp
    exact hall p hp
  dsimp only [candStep]
  rw [ite_eq_right (show ¬ (s.away = true) by simp [ha]), ite_eq_left hr, ite_eq_left hA]
  all_goals rfl

end cand3

namespace KRun

variable (R : KRun n D k)

/-! ### The start of the walk -/

/-- A candidate keeps its `seen` bits. -/
theorem seen_le {t q : ℕ} {u : Fin k} (hq : (R.rc t u).seen.testBit q = true)
    (h0 : (R.rc t u).sts ≠ .init) :
    ∀ j, (R.rc (t + j) u).sts.cand = true → (R.rc (t + j) u).seen.testBit q = true
  | 0, _ => hq
  | j + 1, hc => by
    have hcj : (R.rc (t + j) u).sts.cand = true :=
      R.cand_of_le (by omega) (R.ne_init_le h0 _ (by omega)) hc
    rw [← Nat.add_assoc, R.seen_succ, step_cand hcj]
    exact candStep_seen_mono _ _ _ _ _ (seen_le hq h0 j hcj)

/-- A non-candidate at home stays at home. -/
theorem nonc_away {t : ℕ} {o : Fin k} (hon : (R.rc t o).sts = .nonc)
    (ha : (R.rc t o).away = false) : (R.rc (t + 1) o).away = false := by
  rw [R.away_succ, step_nonc (R.G.degree (R.pos t o)) (rv R.G (R.pos t o)) (R.lab o, R.rc t o)
    (kobs R.lab (R.pos t) (R.rc t) o) hon]
  exact ha

/-- **A visit in the schedule to a non-candidate neighbour** makes its port `seen`. -/
theorem visit_seen {c q b d : ℕ} {u o : Fin k} (hs : (R.rc (3 * c + 1) u).sts = .sched)
    (hd : R.G.degree (R.home (3 * c + 1) u) = d) (hq : q < d) (hc : c = q + b * d)
    (hb : hbit (R.lab u) b = true)
    (ho : R.home (3 * c + 1) o = nb R.G (R.home (3 * c + 1) u) q)
    (hon : (R.rc (3 * c + 1) o).sts = .nonc) :
    (R.rc (3 * c + 1 + 1 + 1) u).seen.testBit q = true := by
  have hdpos : 0 < d := by omega
  have hdiv : (3 * c + 1) / 3 / d = b := by
    rw [show (3 * c + 1) / 3 = c by omega, hc, Nat.add_mul_div_right _ _ hdpos,
      Nat.div_eq_of_lt hq, Nat.zero_add]
  have hmod : (3 * c + 1) / 3 % d = q := by
    rw [show (3 * c + 1) / 3 = c by omega, hc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  obtain ⟨hs1, hv, -⟩ := R.sched_s1 (by omega) hs
  rw [hd, hdiv, hmod] at hv
  obtain ⟨ha1, hop1, hpos1⟩ := hv ⟨hdpos, hb⟩
  have hni : (R.rc (3 * c + 1) u).sts ≠ .init := by rw [hs]; decide
  have hno : (R.rc (3 * c + 1) o).sts ≠ .init := by rw [hon]; decide
  have hne : o ≠ u := by
    rintro rfl
    rw [hon] at hs
    exact absurd hs (by decide)
  have hoa0 : (R.rc (3 * c + 1) o).away = false :=
    R.home_away_false (by rw [hon]; rfl) (by omega)
  have hoa1 := R.nonc_away hon hoa0
  have hon1 := (R.nonc_succ hon).1
  have hhu : R.home (3 * c + 1 + 1) u = R.home (3 * c + 1) u := R.home_le hni _ (by omega)
  have hho : R.home (3 * c + 1 + 1) o = R.home (3 * c + 1) o := R.home_le hno _ (by omega)
  have hown := R.owner_eq hne (by rw [hon1]; rfl) hoa1 (by rw [hpos1, hho, ho])
  have hc1 : (R.rc (3 * c + 1 + 1) u).sts.cand = true := by rw [hs1]; rfl
  have hdu := R.hdeg_eq _ u (ne_init_of_cand hc1)
  have hmin := R.sched_min hs q (by rw [hd]; exact hq)
  have key := candStep_visit_seen (R.G.degree (R.pos (3 * c + 1 + 1) u))
    (rv R.G (R.pos (3 * c + 1 + 1) u)) (R.lab u) (R.rc (3 * c + 1 + 1) u)
    (kobs R.lab (R.pos (3 * c + 1 + 1)) (R.rc (3 * c + 1 + 1)) u) ha1
    (by rw [R.rd_eq _ u (nf_of_cand hc1)]; omega)
    (by rw [hdu, hhu, hpos1]; exact hmin) hown hon1
  rw [hop1] at key
  rw [R.seen_succ, step_cand hc1]
  exact key

/-- **Every port seen in slot 0**: a candidate past its survey starts the walk. -/
theorem start_at {t : ℕ} {u : Fin k} (hr : t % 3 = 0) (hs : (R.rc t u).sts = .sched)
    (hall : ∀ q, q < R.G.degree (R.home t u) → (R.rc t u).seen.testBit q = true) :
    (R.rc (t + 1) u).sts = .gwalk := by
  have hc : (R.rc t u).sts.cand = true := by rw [hs]; rfl
  have ha : (R.rc t u).away = false := R.cand_home hc (by omega)
  rw [R.sts_succ, step_cand hc]
  refine candStep_s0 _ _ _ _ _ ha (by rw [R.rd_eq t u (nf_of_cand hc)]; exact hr) ?_
  rw [← R.home_eq_pos (walk_of_cand hc) ha]
  exact hall

/-- **A candidate past its survey whose neighbours are all non-candidates starts the global
walk** within `3 d (2 per x + 1) + 4` rounds (`d` the degree of its home, `x` its label): in a
block whose bit is set it visits every port, and every port becomes `seen`. -/
theorem walk_start {t1 : ℕ} {u : Fin k} (hs : (R.rc t1 u).sts = .sched)
    (hnb : ∀ q, q < R.G.degree (R.home t1 u) →
      ∃ o, R.home t1 o = nb R.G (R.home t1 u) q ∧ (R.rc t1 o).sts = .nonc) :
    (R.rc (t1 + 3 * R.G.degree (R.home t1 u) * (2 * per (R.lab u) + 1) + 4) u).sts.cand =
      false := by
  obtain ⟨d, hd⟩ : ∃ d, R.G.degree (R.home t1 u) = d := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, per (R.lab u) = P := ⟨_, rfl⟩
  rw [hd, hP]
  rw [hd] at hnb
  obtain ⟨T, hT⟩ : ∃ T, t1 + 3 * d * (2 * P + 1) + 4 = T := ⟨_, rfl⟩
  rw [hT]
  cases hcT : (R.rc T u).sts.cand
  · rfl
  exfalso
  have hni : (R.rc t1 u).sts ≠ .init := by rw [hs]; decide
  -- the slot-0 round `Z` by which every port is seen
  obtain ⟨Z, hZ0, hZ1, hZ2, hZs⟩ : ∃ Z, Z % 3 = 0 ∧ t1 ≤ Z ∧ Z + 1 ≤ T ∧
      ∀ q, q < d → (R.rc Z u).seen.testBit q = true := by
    rcases Nat.eq_zero_or_pos d with h0 | hdpos
    · exact ⟨3 * (t1 / 3 + 1), by omega, by omega, by omega, fun q hq => by omega⟩
    · have hPpos : 0 < P := by
        rw [← hP]
        unfold per half
        exact Nat.mul_pos (by norm_num) (Nat.two_pow_pos _)
      obtain ⟨hb1, hb2, hb3⟩ := place hPpos (t1 / (3 * d) + 1)
      obtain ⟨b, hb⟩ : ∃ b, 0 + (P * ((t1 / (3 * d) + 1) / P) + P) = b := ⟨_, rfl⟩
      rw [hb] at hb1 hb2 hb3
      have hbit1 : hbit (R.lab u) b = true := by
        apply hbit_low
        rw [hP, hb3]
        unfold half
        exact Nat.two_pow_pos _
      have he : 0 < 3 * d := by omega
      have hlo : t1 < b * (3 * d) := (Nat.div_lt_iff_lt_mul he).1 (by omega)
      have hup : (b + 1) * (3 * d) ≤ (t1 / (3 * d) + 1 + 2 * P) * (3 * d) :=
        Nat.mul_le_mul_right _ (by omega)
      have hY := Nat.div_mul_le_self t1 (3 * d)
      have e1 : b * (3 * d) = 3 * (b * d) := by ring
      have e2 : (b + 1) * (3 * d) = 3 * (b * d) + 3 * d := by ring
      have e3 : (t1 / (3 * d) + 1 + 2 * P) * (3 * d) =
          t1 / (3 * d) * (3 * d) + 3 * d + 6 * (P * d) := by ring
      have e4 : 3 * d * (2 * P + 1) = 6 * (P * d) + 3 * d := by ring
      rw [e1] at hlo
      rw [e2, e3] at hup
      rw [e4] at hT
      refine ⟨3 * (b * d) + 3 * d, by omega, by omega, by omega, fun q hq => ?_⟩
      obtain ⟨o, ho, hon⟩ := hnb q hq
      have hcq : q + b * d = q + b * d := rfl
      have hle1 : t1 ≤ 3 * (q + b * d) + 1 := by omega
      have hcZ : (R.rc (3 * (b * d) + 3 * d) u).sts.cand = true :=
        R.cand_of_le (by omega) (R.ne_init_le hni _ (by omega)) hcT
      have hsq : (R.rc (3 * (q + b * d) + 1) u).sts = .sched :=
        R.sched_mid hle1 (by omega) hs hcT
      have hno : (R.rc t1 o).sts ≠ .init := by rw [hon]; decide
      have hhu : R.home (3 * (q + b * d) + 1) u = R.home t1 u := R.home_le hni _ hle1
      have hho : R.home (3 * (q + b * d) + 1) o = R.home t1 o := R.home_le hno _ hle1
      have hv := R.visit_seen hsq (by rw [hhu, hd]) hq hcq hbit1 (by rw [hho, hhu, ho])
        (R.nonc_le hle1 hon)
      have hj := R.seen_le hv (R.ne_init_le hni _ (by omega))
        (3 * (b * d) + 3 * d - (3 * (q + b * d) + 3))
        (by rw [show 3 * (q + b * d) + 1 + 1 + 1 + (3 * (b * d) + 3 * d - (3 * (q + b * d) + 3)) =
          3 * (b * d) + 3 * d by omega]; exact hcZ)
      rwa [show 3 * (q + b * d) + 1 + 1 + 1 + (3 * (b * d) + 3 * d - (3 * (q + b * d) + 3)) =
          3 * (b * d) + 3 * d by omega] at hj
  have hsZ : (R.rc Z u).sts = .sched := R.sched_mid hZ1 (by omega) hs hcT
  have hhZ : R.home Z u = R.home t1 u := R.home_le hni _ hZ1
  have hw := R.start_at hZ0 hsZ (by rw [hhZ, hd]; exact hZs)
  have hc1 : (R.rc (Z + 1) u).sts.cand = true :=
    R.cand_of_le hZ2 (by rw [hw]; decide) hcT
  rw [hw] at hc1
  exact absurd hc1 (by decide)

end KRun

theorem sched_of_cand {a : Sts} (hc : a.cand = true) (hn : a ≠ .survey) : a = .sched := by
  revert hc hn
  cases a <;> decide

/-- The period is monotone in the label. -/
theorem per_mono {x y : ℕ} (h : x ≤ y) : per x ≤ per y := by
  unfold per half hexp
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num)
    (Nat.size_le_size (Nat.add_le_add_right (Nat.size_le_size h) 1)))

section step2

variable {deg : ℕ} {arr : ℕ → ℕ} {x : ℕ} {s : St} {O : Multiset (ℕ × St)}

/-- **A leader comes from a walker or a leader**, with its `seen` bits. -/
theorem step_lead (h : (step deg arr (x, s) O).1.sts = .lead) :
    (s.sts = .gwalk ∨ s.sts = .lead) ∧ (step deg arr (x, s) O).1.seen = s.seen := by
  cases hst : s.sts with
  | init =>
    have e := (step_settled hst (by rw [h]; decide)).1
    rw [h] at e
    exact absurd e (by decide)
  | survey =>
    rw [step_cand (by rw [hst]; rfl : s.sts.cand = true)] at h
    rcases candStep_sts4 deg arr x s O with e | e | e | e <;> rw [e] at h <;> simp [hst] at h
  | sched =>
    rw [step_cand (by rw [hst]; rfl : s.sts.cand = true)] at h
    rcases candStep_sts4 deg arr x s O with e | e | e | e <;> rw [e] at h <;> simp [hst] at h
  | nonc =>
    rw [step_nonc deg arr (x, s) O hst] at h
    exact absurd (show s.sts = .lead from h) (by rw [hst]; decide)
  | lead =>
    refine ⟨Or.inr rfl, ?_⟩
    simp only [step, hst]
    split_ifs <;> rfl
  | gwalk =>
    exact ⟨Or.inl rfl, step_walk_seen deg arr (x, s) O (show s.sts.walk = true by rw [hst]; rfl)⟩
  | lose =>
    simp only [step, hst] at h
    split_ifs at h
    · rcases loseStep_sts2 s with e | e <;> rw [e] at h <;> simp [hst] at h
    · simp [hst] at h

end step2

namespace KRun

variable (R : KRun n D k)

/-! ### No candidate is left -/

/-- **A walker or the leader has seen every port of its home.** -/
theorem walk_lead_seen : ∀ (t : ℕ) (u : Fin k),
    ((R.rc t u).sts.walk = true ∨ (R.rc t u).sts = .lead) →
    ∀ q, q < R.G.degree (R.home t u) → (R.rc t u).seen.testBit q = true
  | 0, u, h, _, _ => by
    rw [R.hinit] at h
    rcases h with h | h <;> exact absurd h (by decide)
  | t + 1, u, h, q, hq => by
    rcases h with hw | hl
    · exact R.walk_seen (t + 1) u hw q hq
    · have hl' : (step (R.G.degree (R.pos t u)) (rv R.G (R.pos t u)) (R.lab u, R.rc t u)
          (kobs R.lab (R.pos t) (R.rc t) u)).1.sts = .lead := by
        rw [← R.sts_succ]
        exact hl
      obtain ⟨hp, hs⟩ := step_lead hl'
      have hni : (R.rc t u).sts ≠ .init := by
        rcases hp with e | e <;> rw [e] <;> decide
      rw [R.home_succ hni] at hq
      rw [R.seen_succ, hs]
      refine walk_lead_seen t u ?_ q hq
      rcases hp with e | e
      · exact Or.inl (by rw [e]; rfl)
      · exact Or.inr e

/-- **A candidate has no walker and no leader on a neighbouring home**: such an agent has seen
the port to the candidate's home, so the candidate would be a non-candidate. -/
theorem nbr_not_walk {t q : ℕ} {u o : Fin k} (hc : (R.rc t u).sts.cand = true)
    (hq : q < R.G.degree (R.home t u)) (ho : R.home t o = nb R.G (R.home t u) q)
    (hw : (R.rc t o).sts.walk = true ∨ (R.rc t o).sts = .lead) : False := by
  obtain ⟨hb1, hb2⟩ := IDDFS.nb_back R.G (R.home t u) hq
  rw [← ho] at hb1 hb2
  have hbit := R.walk_lead_seen t o hw _ hb2
  have hno : (R.rc t o).sts ≠ .init := by
    rcases hw with e | e
    · exact ne_init_of_walk e
    · rw [e]
      decide
  obtain ⟨-, w, hwn, hhw, -⟩ := R.seen_ok t o hno _ hbit
  rw [hb1] at hhw
  have hwu : w = u := R.home_inj (ne_init_of_nonc hwn) (ne_init_of_cand hc) hhw
  rw [hwu] at hwn
  rw [hwn] at hc
  exact absurd hc (by decide)

/-- Past the survey, the neighbours of a candidate are candidates past their survey or
non-candidates. -/
theorem nbr_status {t q : ℕ} {u o : Fin k} (ht : R.TS ≤ t) (hc : (R.rc t u).sts.cand = true)
    (hq : q < R.G.degree (R.home t u)) (ho : R.home t o = nb R.G (R.home t u) q) :
    (R.rc t o).sts = .sched ∨ (R.rc t o).sts = .nonc := by
  have hTS : R.TS = R.TD + 3 * (∑ v, R.G.degree v) + 4 := rfl
  have hni : (R.rc t o).sts ≠ .init := R.ne_init_le (R.dispersed o) _ (by omega)
  have hns := R.no_survey ht o
  cases hst : (R.rc t o).sts with
  | init => exact absurd hst hni
  | survey => exact absurd hst hns
  | sched => exact Or.inl rfl
  | nonc => exact Or.inr rfl
  | lead => exact (R.nbr_not_walk hc hq ho (Or.inr hst)).elim
  | gwalk => exact (R.nbr_not_walk hc hq ho (Or.inl (by rw [hst]; rfl))).elim
  | lose => exact (R.nbr_not_walk hc hq ho (Or.inl (by rw [hst]; rfl))).elim

/-- **A local minimum of degree `d` has `d² ≤ ∑ deg`**: its `d` neighbours are distinct, each of
degree at least `d`. -/
theorem sq_le_sum {t : ℕ} {u : Fin k} (hs : (R.rc t u).sts = .sched) :
    R.G.degree (R.home t u) * R.G.degree (R.home t u) ≤ ∑ v, R.G.degree v := by
  have hinj : Set.InjOn (fun q => nb R.G (R.home t u) q)
      (Finset.range (R.G.degree (R.home t u)) : Set ℕ) := by
    intro p hp q hq h
    exact IDDFS.nb_inj R.G (R.home t u) (Finset.mem_range.1 hp) (Finset.mem_range.1 hq) h
  calc R.G.degree (R.home t u) * R.G.degree (R.home t u)
        = ∑ _q ∈ Finset.range (R.G.degree (R.home t u)), R.G.degree (R.home t u) := by simp
    _ ≤ ∑ q ∈ Finset.range (R.G.degree (R.home t u)), R.G.degree (nb R.G (R.home t u) q) :=
        Finset.sum_le_sum fun q hq => R.sched_min hs q (Finset.mem_range.1 hq)
    _ = ∑ v ∈ (Finset.range (R.G.degree (R.home t u))).image (fun q => nb R.G (R.home t u) q),
          R.G.degree v := (Finset.sum_image hinj).symm
    _ ≤ ∑ v, R.G.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem per_lab (a : Fin k) : per (R.lab a) ≤ per (k + k ^ 2) :=
  per_mono (Nat.le_of_lt (R.hlabk a))

/-- The round by which no candidate is left: `TS + O(m + log² k)`. -/
def TC : ℕ := R.TS + 24 * (∑ v, R.G.degree v) + 18 * (per (k + k ^ 2) * per (k + k ^ 2)) + 4

/-- **No candidate is left in round `TC`** (Lemmas 5-7 of [Kshemkalyani2024AgentLE], in the
global-time variant): past its survey a candidate sits on a local minimum of the degree;
neighbours of larger degree are non-candidates, neighbours of the same degree meet it, walkers
and leaders cannot be its neighbours; with every neighbour a non-candidate it starts the walk. -/
theorem no_cand (u : Fin k) : (R.rc R.TC u).sts.cand = false := by
  cases hcT : (R.rc R.TC u).sts.cand
  · rfl
  exfalso
  have hTS : R.TS = R.TD + 3 * (∑ v, R.G.degree v) + 4 := rfl
  have hTC : R.TC = R.TS + 24 * (∑ v, R.G.degree v) +
      18 * (per (k + k ^ 2) * per (k + k ^ 2)) + 4 := rfl
  obtain ⟨S, hS⟩ : ∃ S, ∑ v, R.G.degree v = S := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, per (k + k ^ 2) = B := ⟨_, rfl⟩
  rw [hS, hB] at hTC
  rw [hS] at hTS
  have hni : (R.rc R.TS u).sts ≠ .init := R.ne_init_le (R.dispersed u) _ (by omega)
  have hcS : (R.rc R.TS u).sts.cand = true := R.cand_of_le (by omega) hni hcT
  have hsS : (R.rc R.TS u).sts = .sched := sched_of_cand hcS (R.no_survey le_rfl u)
  obtain ⟨d, hd⟩ : ∃ d, R.G.degree (R.home R.TS u) = d := ⟨_, rfl⟩
  have hdd : d * d ≤ S := by
    rw [← hd, ← hS]
    exact R.sq_le_sum hsS
  have hdS : d ≤ S := le_trans (Nat.le_mul_self d) hdd
  have hPu : per (R.lab u) ≤ B := by
    rw [← hB]
    exact R.per_lab u
  have hdB : d * B ≤ S + B * B := by
    rcases le_total d B with h | h
    · have := Nat.mul_le_mul_right B h
      omega
    · have := Nat.mul_le_mul_left d h
      omega
  have hT1 : R.TS + 3 * d * (4 * B + 1) + 3 * d * (2 * per (R.lab u) + 1) + 4 ≤ R.TC := by
    have e1 : 3 * d * (4 * B + 1) = 12 * (d * B) + 3 * d := by ring
    have e2 : 3 * d * (2 * per (R.lab u) + 1) = 6 * (d * per (R.lab u)) + 3 * d := by ring
    have h3 : d * per (R.lab u) ≤ d * B := Nat.mul_le_mul_left d hPu
    rw [e1, e2]
    omega
  obtain ⟨T1, hT1d⟩ : ∃ T1, R.TS + 3 * d * (4 * B + 1) = T1 := ⟨_, rfl⟩
  rw [hT1d] at hT1
  have hST1 : R.TS ≤ T1 := by omega
  have hhu1 : R.home T1 u = R.home R.TS u := R.home_le hni _ hST1
  have hcT1 : (R.rc T1 u).sts.cand = true := R.cand_of_le (by omega) (R.ne_init_le hni _ hST1) hcT
  have hsT1 : (R.rc T1 u).sts = .sched := R.sched_mid hST1 (by omega) hsS hcT
  have hall : ∀ a, (R.rc R.TS a).sts ≠ .init := fun a => R.ne_init_le (R.dispersed a) _ (by omega)
  have hnb : ∀ q, q < R.G.degree (R.home T1 u) →
      ∃ o, R.home T1 o = nb R.G (R.home T1 u) q ∧ (R.rc T1 o).sts = .nonc := by
    intro q hq1
    have hqd : q < d := by rw [← hd, ← hhu1]; exact hq1
    have hq' : q < R.G.degree (R.home R.TS u) := by rw [hd]; exact hqd
    obtain ⟨o, ho⟩ := (R.home_bij (t := R.TS) hall).2 (nb R.G (R.home R.TS u) q)
    have hno := hall o
    have hho1 : R.home T1 o = R.home R.TS o := R.home_le hno _ hST1
    have ho1 : R.home T1 o = nb R.G (R.home T1 u) q := by rw [hho1, hhu1, ho]
    refine ⟨o, ho1, ?_⟩
    rcases R.nbr_status (le_trans hST1 le_rfl) hcT1 hq1 ho1 with hso1 | hon1
    · exfalso
      have hcoS : (R.rc R.TS o).sts.cand = true := R.cand_of_le hST1 hno (by rw [hso1]; rfl)
      have hsoS : (R.rc R.TS o).sts = .sched := sched_of_cand hcoS (R.no_survey le_rfl o)
      have m1 := R.sched_min hsS q hq'
      obtain ⟨hb1, hb2⟩ := IDDFS.nb_back R.G (R.home R.TS u) hq'
      rw [← ho] at hb1 hb2
      have m2 := R.sched_min hsoS _ hb2
      rw [hb1] at m2
      rw [← ho] at m1
      have hdeq : R.G.degree (R.home R.TS o) = R.G.degree (R.home R.TS u) := le_antisymm m2 m1
      have hpo : per (R.lab o) ≤ B := by
        rw [← hB]
        exact R.per_lab o
      have hle : R.TS + 3 * R.G.degree (R.home R.TS u) *
          (2 * (per (R.lab u) + per (R.lab o)) + 1) ≤ T1 := by
        rw [hd, ← hT1d]
        have e1 : 3 * d * (2 * (per (R.lab u) + per (R.lab o)) + 1) =
            6 * (d * per (R.lab u)) + 6 * (d * per (R.lab o)) + 3 * d := by ring
        have e2 : 3 * d * (4 * B + 1) = 12 * (d * B) + 3 * d := by ring
        have h1 := Nat.mul_le_mul_left d hPu
        have h2 := Nat.mul_le_mul_left d hpo
        rw [e1, e2]
        omega
      exact R.meet hsS hsoS hq' ho.symm hdeq
        (R.cand_of_le hle (R.ne_init_le hni _ (by omega)) hcT1)
        (R.cand_of_le hle (R.ne_init_le hno _ (by omega)) (by rw [hso1]; rfl))
    · exact hon1
  have hw := R.walk_start hsT1 hnb
  rw [hhu1, hd] at hw
  have hc2 := R.cand_of_le (t := T1 + 3 * d * (2 * per (R.lab u) + 1) + 4) (s := R.TC)
    (by omega) (R.ne_init_le hni _ (by omega)) hcT
  rw [hc2] at hw
  exact absurd hw (by decide)

/-- **From round `TC` on, no agent is a candidate.** -/
theorem no_cand_le {t : ℕ} (ht : R.TC ≤ t) (u : Fin k) : (R.rc t u).sts.cand = false := by
  have hTC : R.TC = R.TS + 24 * (∑ v, R.G.degree v) +
      18 * (per (k + k ^ 2) * per (k + k ^ 2)) + 4 := rfl
  have hTS : R.TS = R.TD + 3 * (∑ v, R.G.degree v) + 4 := rfl
  cases hc : (R.rc t u).sts.cand
  · rfl
  have := R.cand_of_le ht (R.ne_init_le (R.dispersed u) _ (by omega)) hc
  rw [R.no_cand u] at this
  exact absurd this (by decide)

/-- Out of the dispersion, the home is the home of round `TD`. -/
theorem home_TD {t : ℕ} {a : Fin k} (h : (R.rc t a).sts ≠ .init) :
    R.home t a = R.home R.TD a := by
  rcases le_total t R.TD with h1 | h1
  · exact (R.home_le h _ h1).symm
  · exact R.home_le (R.dispersed a) _ h1

/-- **Some agent starts the global walk by round `TC`**: the largest label among the homes of
minimum degree never gives up its candidacy (Lemma 7 of [Kshemkalyani2024AgentLE]). -/
theorem some_walk (a0 : Fin k) : ∃ W : Fin k, ∃ t, t ≤ R.TC ∧ (R.rc t W).sts = .gwalk := by
  have hall : ∀ a, (R.rc R.TD a).sts ≠ .init := R.dispersed
  obtain ⟨v0, -, hv0⟩ := Finset.exists_min_image Finset.univ (fun v => R.G.degree v)
    ⟨R.home R.TD a0, Finset.mem_univ _⟩
  obtain ⟨w0, hw0⟩ := (R.home_bij hall).2 v0
  obtain ⟨W, hWS, hWmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun a => R.G.degree (R.home R.TD a) = R.G.degree v0)) R.lab
    ⟨w0, by simp [hw0]⟩
  have hWd : R.G.degree (R.home R.TD W) = R.G.degree v0 := (Finset.mem_filter.1 hWS).2
  have inv : ∀ t, (R.rc t W).sts = .init ∨ (R.rc t W).sts.cand = true ∨
      ∃ t', t' ≤ t ∧ (R.rc t' W).sts = .gwalk := by
    intro t
    induction t with
    | zero => exact Or.inl ((congrArg St.sts (R.hinit W)).trans rfl)
    | succ t ih =>
      rcases ih with h0 | hc | ⟨t', ht', hw⟩
      · by_cases h1 : (R.rc (t + 1) W).sts = .init
        · exact Or.inl h1
        · exact Or.inr (Or.inl (by rw [(R.settle_succ h0 h1).1]; rfl))
      · have hni := ne_init_of_cand hc
        have hk := R.cand_keep hc
          (fun v => by rw [R.home_TD hni, hWd]; exact hv0 v (Finset.mem_univ _))
          (fun o ho hd => by
            rw [R.home_TD ho, R.home_TD hni, hWd] at hd
            exact hWmax o (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩))
        have e := R.sts_succ t W
        rw [step_cand hc] at e
        rcases candStep_sts4 (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W) (R.rc t W)
            (kobs R.lab (R.pos t) (R.rc t) W) with f | f | f | f <;> rw [f] at e
        · exact Or.inr (Or.inl (by rw [e]; exact hc))
        · exact Or.inr (Or.inl (by rw [e]; rfl))
        · exact absurd e hk
        · exact Or.inr (Or.inr ⟨t + 1, le_rfl, e⟩)
      · exact Or.inr (Or.inr ⟨t', by omega, hw⟩)
  have hTC : R.TC = R.TS + 24 * (∑ v, R.G.degree v) +
      18 * (per (k + k ^ 2) * per (k + k ^ 2)) + 4 := rfl
  have hTS : R.TS = R.TD + 3 * (∑ v, R.G.degree v) + 4 := rfl
  rcases inv R.TC with h | h | ⟨t', ht', hw⟩
  · exact absurd h (R.ne_init_le (R.dispersed W) _ (by omega))
  · rw [R.no_cand W] at h
    exact absurd h (by decide)
  · exact ⟨W, t', ht', hw⟩

/-! ### Summary of the candidate phase -/

/-- The dispersion is over before the candidates are. -/
theorem TD_le_TC : R.TD ≤ R.TC := by
  have hTC : R.TC = R.TS + 24 * (∑ v, R.G.degree v) +
      18 * (per (k + k ^ 2) * per (k + k ^ 2)) + 4 := rfl
  have hTS : R.TS = R.TD + 3 * (∑ v, R.G.degree v) + 4 := rfl
  omega

/-- **After round `TC`** every agent is a non-candidate, a global walker (`gwalk`, `lose`) or the
leader. -/
theorem after_cand {t : ℕ} (ht : R.TC ≤ t) (u : Fin k) :
    (R.rc t u).sts = .nonc ∨ (R.rc t u).sts.walk = true ∨ (R.rc t u).sts = .lead := by
  have hni : (R.rc t u).sts ≠ .init := R.ne_init_le (R.dispersed u) _ (le_trans R.TD_le_TC ht)
  have hc := R.no_cand_le ht u
  cases h : (R.rc t u).sts with
  | init => exact absurd h hni
  | survey =>
    rw [h] at hc
    exact absurd hc (by decide)
  | sched =>
    rw [h] at hc
    exact absurd hc (by decide)
  | nonc => exact Or.inl rfl
  | gwalk => exact Or.inr (Or.inl rfl)
  | lose => exact Or.inr (Or.inl rfl)
  | lead => exact Or.inr (Or.inr rfl)

/-- **The candidate phase** (Lemmas 5-8 of [Kshemkalyani2024AgentLE], global-time variant): from
round `TC = O(m)` on there is no candidate, and some agent has started the global walk by then. -/
theorem cand_phase (a0 : Fin k) :
    (∀ t, R.TC ≤ t → ∀ u, (R.rc t u).sts.cand = false) ∧
      ∃ W : Fin k, ∃ t, t ≤ R.TC ∧ (R.rc t W).sts = .gwalk :=
  ⟨fun _ ht u => R.no_cand_le ht u, R.some_walk a0⟩

end KRun

end MobilityMatters.Survey.LeaderElectionAgents.K24
