module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Cand
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.DFS

@[expose] public section

/-!
# The K24 program: the global walk in the run (hub task 2006, contract file (g), I4-I5)

This file proves, from the candidate phase (`Cand.lean`) and the pure DFS of
one walker (`DFS.lean`):

* **the identity map** `KRun.idf`: the label of the agent whose home is a node (homes are a
  bijection from round `TD` on); it is injective, and a walker in slot 0 that reads an identity
  reads `idf` of its node (`KRun.ident_lab`, `KRun.idf_of_home`);
* **the walker's slot-0 step** (`KRun.walk0_lose`, `KRun.walk0_fin`, `KRun.walk0_go`): it loses to
  a larger label; or, the DFS being over, it becomes the leader in place; or it stays a walker,
  keeps `mx`, and its node and DFS record `wst` either stay (a wait at an unfilled node) or move
  by one step `dstep` of the pure DFS with the identity `idf`; from `TD` on there is no wait.
  In slots 1 and 2 nothing changes (`KRun.walk_idle`);
* **the `mx` bound** (`KRun.mx_bound`): every `mx` is `0` or at most the label of an agent that
  has been a global walker by then.

* **every walker follows its pure DFS** (`KRun.on_path`): in each round where it walks, its node and
  record are `dc` at some index, and the DFS was not over before that index; every walker walked
  by `TC` (`KRun.gwalk_early`);
* **the top walker** `Ws` (largest label among the agents that ever walk, `KRun.top_exists`)
  reads nothing larger than its label (`KRun.topMx_le_top`), so it never loses, and it is the
  leader from round `TL ≤ TC + 6 + 6 (∑_v (deg v + 1) + 1)` on (`KRun.top_lead`).

* **every other agent steps down** (`KRun.other_nonc`): the top walker reads at the home `h` of
  any other agent `W` in a slot-0 round `T ≤ TC + 3 + 3 Bd`, and at every neighbour of `h` no later
  (`KRun.top_window`, from the windows of `dfs_run`); the owner of a neighbour of a walker's home
  never walks (`KRun.nbr_never`) and keeps the top label once it has read it (`KRun.mem_top`).
  So `W` is then a non-candidate, a leader that reads the top walker and steps down
  (`KRun.lead_down`), a walker on `h` that reads it and loses, or a walker (or a candidate that
  starts later) that can never come home as the leader (`KRun.no_lead`, Lemma 12 as changed):
  its last move home is from a neighbour of `h` where it loses. A losing walker is home within
  `3 Bd + 3` rounds (`KRun.lose_done`, `KRun.lose_mu`);
* **the election** (`KRun.walk_elect`): from round `TC + 12 + 9 Bd`, `Bd = 2 (∑ (deg + 1) + 1)`,
  the top walker is the leader and every other agent a non-candidate.

| object | Lean name | status |
|---|---|---|
| the identity of a node after the dispersion | `KRun.idf`, `KRun.idf_inj`, `KRun.idf_home`, `KRun.idf_of_home`, `KRun.ident_lab` | PROVED |
| a global walker's step is a step of the pure DFS (or a wait before `TD`, a loss, the declaration) | `KRun.walk_idle`, `KRun.walk0_lose`, `KRun.walk0_fin`, `KRun.walk0_go` | PROVED |
| every `mx` is a walker's label or `0` (part of I4) | `KRun.mx_bound` | PROVED |
| every walker follows its pure DFS; walkers start by `TC` | `KRun.on_path`, `KRun.gwalk_early`, `KRun.gwalk_prev` | PROVED |
| the top walker never loses and is the leader from `TC + O(m)` on (I4, winner's part; Lemma 12 as changed) | `KRun.top_exists`, `KRun.top_succ`, `KRun.top_lead_succ`, `KRun.top_lead` | PROVED |
| a losing walker is home within `3 Bd + 3` rounds | `KRun.lose_done`, `KRun.lose_mu`, `mu_rule`, `mu_retPort` | PROVED |
| the homes of two walkers are not adjacent | `KRun.nbr_never` | PROVED |
| the top walker visits every node and its neighbours by `TC + 3 + 3 Bd` | `KRun.top_window`, `KRun.top_adv`, `KRun.adv_lt` | PROVED |
| every other agent is a non-candidate by `TC + 12 + 9 Bd` (I4 uniqueness, I5; Lemma 12 as changed) | `KRun.no_lead`, `KRun.other_nonc` | PROVED |
| one leader from `TC + O(m)` on, all others non-candidates | `KRun.walk_elect` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv mv)
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)

variable {n D k : ℕ}

/-! ## The parts of a step, for the walk -/

section parts

variable (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St))

theorem atNbr_mx : (atNbr deg x s O).mx = s.mx := by
  unfold atNbr
  split_ifs
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl

theorem candHome_mx : (candHome deg x s O).mx = s.mx := by
  unfold candHome
  split_ifs <;> rfl

theorem dispStep_mx : (dispStep deg arr x s O).1.mx = s.mx := by
  dsimp only [dispStep]
  split_ifs
  · rfl
  · split <;> rfl

theorem loseStep_mx : (loseStep s).1.mx = s.mx := by
  unfold loseStep
  split <;> rfl

/-- A candidate's step raises `mx` only to what it reads, or starts a walk with its own label. -/
theorem candStep_mx : (candStep deg arr x s O).1.mx ≤ max s.mx (topMx O) ∨
    ((candStep deg arr x s O).1.sts = .gwalk ∧ (candStep deg arr x s O).1.mx = x) := by
  dsimp only [candStep]
  split_ifs <;> first
    | exact Or.inr ⟨rfl, rfl⟩
    | exact Or.inl (by simp [comeBack, atNbr_mx, candHome_mx, resident])

theorem walkStep_mx : (walkStep deg arr x s O).1.mx ≤ max s.mx (topMx O) := by
  dsimp only [walkStep]
  split_ifs
  · rw [loseStep_mx]
    exact le_max_right _ _
  · exact le_max_left _ _
  · split
    · exact le_max_left _ _
    · split <;> exact le_max_left _ _

end parts

section step3

variable {deg : ℕ} {arr : ℕ → ℕ} {x : ℕ} {s : St} {O : Multiset (ℕ × St)}

/-- **Every step raises `mx` only to what the agent reads**, except the start of a walk, which
takes the agent's own label. -/
theorem step_mx : (step deg arr (x, s) O).1.mx ≤ max s.mx (topMx O) ∨
    ((step deg arr (x, s) O).1.sts = .gwalk ∧ (step deg arr (x, s) O).1.mx = x) := by
  cases hst : s.sts with
  | init =>
    left
    simp only [step, hst]
    split_ifs
    · rw [dispStep_mx]
      exact le_max_left _ _
    · exact le_max_left _ _
  | survey =>
    simp only [step, hst]
    exact candStep_mx deg arr x s O
  | sched =>
    simp only [step, hst]
    exact candStep_mx deg arr x s O
  | nonc =>
    left
    simp only [step, hst]
    exact le_refl _
  | lead =>
    left
    simp only [step, hst]
    split_ifs <;> exact le_refl _
  | gwalk =>
    left
    simp only [step, hst]
    split_ifs
    · exact walkStep_mx deg arr x s O
    · exact le_max_left _ _
  | lose =>
    left
    simp only [step, hst]
    split_ifs
    · rw [loseStep_mx]
      exact le_max_left _ _
    · exact le_max_left _ _

/-- The step of a global walker: the walker's step in slot 0, nothing otherwise. -/
theorem step_gwalk (h : s.sts = .gwalk) :
    step deg arr (x, s) O = if s.rd % 3 = 0 then walkStep deg arr x s O else (s, .stay) := by
  simp only [step, h]

/-- A walker that loses becomes a losing walker or, at home, a non-candidate. -/
theorem walkStep_lose (hx : x < topMx O) :
    (walkStep deg arr x s O).1.sts = .lose ∨ (walkStep deg arr x s O).1.sts = .nonc := by
  unfold walkStep
  rw [ite_eq_left hx]
  exact loseStep_sts2 _

/-- A walker that does not lose and whose DFS is over becomes the leader in place. -/
theorem walkStep_fin (hx : ¬ x < topMx O) (hf : finished deg s.dd = true) :
    walkStep deg arr x s O = ({ s with sts := .lead, away := false, hm := 0 }, .stay) := by
  unfold walkStep
  rw [ite_eq_right hx, ite_eq_left hf]

/-- A walker that reads no identity waits. -/
theorem walkStep_wait (hx : ¬ x < topMx O) (hf : finished deg s.dd = false)
    (hid : ident O s = none) : walkStep deg arr x s O = (s, .stay) := by
  have hf' : ¬ finished deg s.dd = true := by rw [hf]; decide
  unfold walkStep
  rw [ite_eq_right hx, ite_eq_right hf', hid]

/-- **A walker that reads the identity `y` makes one step of the ID-DFS rule** against `y`. -/
theorem walkStep_go {y : ℕ} (hx : ¬ x < topMx O) (hf : finished deg s.dd = false)
    (hid : ident O s = some y) :
    (walkStep deg arr x s O).1.dd = (IDDFS.rule deg arr (x, s.dd) (idO y)).1 ∧
    (walkStep deg arr x s O).1.sts = s.sts ∧ (walkStep deg arr x s O).1.mx = s.mx ∧
    ∀ {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n),
      mv G v (walkStep deg arr x s O).2 = mv G v (IDDFS.rule deg arr (x, s.dd) (idO y)).2 := by
  have hf' : ¬ finished deg s.dd = true := by rw [hf]; decide
  have e : walkStep deg arr x s O =
      (match (IDDFS.rule deg arr (x, s.dd) (idO y)).2 with
        | .leave p => ({ s with dd := (IDDFS.rule deg arr (x, s.dd) (idO y)).1, hm := hmOf O p },
            .leave p)
        | _ => ({ s with dd := (IDDFS.rule deg arr (x, s.dd) (idO y)).1, hm := y + 1 }, .stay)) := by
    unfold walkStep
    rw [ite_eq_right hx, ite_eq_right hf', hid]
    rfl
  rw [e]
  rcases hr : IDDFS.rule deg arr (x, s.dd) (idO y) with ⟨d, a⟩
  cases a with
  | leave p => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | stay => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | terminate => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

end step3

/-! ## `topMx` -/

/-- A property of numbers that holds at `0` and is kept by `max` holds at `topMx`. -/
theorem topMx_P {P : ℕ → Prop} (h0 : P 0) (hmax : ∀ a b, P a → P b → P (max a b))
    {O : Multiset (ℕ × St)} (h : ∀ a ∈ O, P a.2.mx) : P (topMx O) := by
  unfold topMx
  have key : ∀ S : Multiset ℕ, (∀ c ∈ S, P c) → P S.sup := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intro _; simpa using h0
    | cons a S ih =>
      intro hS
      rw [Multiset.sup_cons]
      exact hmax _ _ (hS a (by simp)) (ih (fun c hc => hS c (by simp [hc])))
  apply key
  intro c hc
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hc
  exact h a ha

/-- An agent reads the `mx` of every co-located agent. -/
theorem le_topMx {O : Multiset (ℕ × St)} {a : ℕ × St} (ha : a ∈ O) : a.2.mx ≤ topMx O :=
  Multiset.le_sup (Multiset.mem_map_of_mem _ ha)

/-! ## The way home of a losing walker, and other pure facts -/

/-- The length of the way home of a DFS record: the stack, and one more step in probe mode. -/
def mu (d : IDDFS.St) : ℕ := d.stk.length + (if d.md then 0 else 1)

/-- One rule step lengthens the way home by at most one. -/
theorem mu_rule (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (d : IDDFS.St) (P : Multiset (ℕ × IDDFS.St)) :
    mu (IDDFS.rule deg arr (x, d) P).1 ≤ mu d + 1 := by
  cases hset : d.set
  · cases hs : IDDFS.sLab P with
    | none =>
      by_cases hc : ∀ a ∈ P, a.2.par = d.par → x < a.1
      · rw [IDDFS.rule_settle (me := (x, d)) hset hs hc]
        exact Nat.le_succ _
      · rw [IDDFS.rule_wait (me := (x, d)) hset hs hc]
        exact Nat.le_succ _
    | some y =>
      cases hm : d.md
      · cases hv : d.vis.testBit y
        · rw [IDDFS.rule_new (me := (x, d)) hset hs hm hv]
          rcases hr : d.rp with _ | r <;>
            simp [mu, IDDFS.flip, IDDFS.newRec, IDDFS.push, hm, hr]
          all_goals omega
        · cases hr : d.rp with
          | none =>
            rw [IDDFS.rule_back_none (me := (x, d)) hset hs hm hv hr]
            exact Nat.le_succ _
          | some r =>
            rw [IDDFS.rule_back (me := (x, d)) hset hs hm hv hr]
            simp [mu, IDDFS.flip, hm]
            omega
      · by_cases hn : d.nx < deg
        · rw [IDDFS.rule_probe (me := (x, d)) hset hs hm hn]
          simp [mu, IDDFS.flip, hm]
        · cases hst : d.stk with
          | nil =>
            rw [IDDFS.rule_root (me := (x, d)) hset hs hm hn hst]
            exact Nat.le_succ _
          | cons q rest =>
            rw [IDDFS.rule_pop (me := (x, d)) hset hs hm hn hst]
            simp [mu, IDDFS.flip, hm, hst]
            omega
  · rw [IDDFS.rule_settled (me := (x, d)) hset]
    exact Nat.le_succ _

/-- A DFS state after `m` steps has a way home of length at most `m`. -/
theorem mu_dc {D : ℕ} (G : PortGraph (Fin n) D) (idf : Fin n → ℕ) (x : ℕ) (h : Fin n) :
    ∀ m, mu (dc G idf x h m).2 ≤ m
  | 0 => by simp [mu, dc, dstart]
  | m + 1 => by
    have e : (dc G idf x h (m + 1)).2 = (IDDFS.rule (G.degree (dc G idf x h m).1)
        (rv G (dc G idf x h m).1) (x, (dc G idf x h m).2) (idO (idf (dc G idf x h m).1))).1 := by
      rw [dc_succ]
      rfl
    rw [e]
    have h1 := mu_rule (G.degree (dc G idf x h m).1) (rv G (dc G idf x h m).1) x
      (dc G idf x h m).2 (idO (idf (dc G idf x h m).1))
    have h2 := mu_dc G idf x h m
    omega

/-- A step home shortens the way home by one. -/
theorem mu_retPort {d d' : IDDFS.St} {p : ℕ} (h : retPort d = some (d', p)) :
    mu d' + 1 = mu d := by
  unfold retPort at h
  cases hm : d.md
  · cases hr : d.rp with
    | none => simp [hm, hr] at h
    | some q =>
      simp [hm, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [mu, hm]
  · cases hs : d.stk with
    | nil => simp [hm, hs] at h
    | cons q rest =>
      simp [hm, hs] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [mu, hm, hs]

theorem mu_loseStep (s : St) : mu (loseStep s).1.dd ≤ mu s.dd := by
  rcases hr : retPort s.dd with _ | ⟨d, p⟩
  · simp [loseStep, hr]
  · have := mu_retPort hr
    simp only [loseStep, hr]
    omega

/-- A walker that loses starts home with a way home no longer than its DFS record's. -/
theorem walkStep_mu {deg : ℕ} {arr : ℕ → ℕ} {x : ℕ} {s : St} {O : Multiset (ℕ × St)}
    (hs : s.sts = .gwalk) (h : (walkStep deg arr x s O).1.sts = .lose) :
    mu (walkStep deg arr x s O).1.dd ≤ mu s.dd := by
  by_cases hx : x < topMx O
  · have e : walkStep deg arr x s O = loseStep { s with sts := .lose, mx := topMx O } := by
      unfold walkStep
      rw [ite_eq_left hx]
    rw [e]
    exact mu_loseStep _
  · cases hf : finished deg s.dd
    · rcases hid : ident O s with _ | y
      · exact (congrArg (fun r => mu r.1.dd) (walkStep_wait (arr := arr) hx hf hid)).le
      · have e := (walkStep_go (arr := arr) hx hf hid).2.1
        rw [e, hs] at h
        exact absurd h (by decide)
    · rw [walkStep_fin hx hf] at h
      simp at h

/-- A candidate's step lowers `mx` only by starting a walk. -/
theorem candStep_mx_ge (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St)) :
    (candStep deg arr x s O).1.sts.walk = false → s.mx ≤ (candStep deg arr x s O).1.mx := by
  dsimp only [candStep]
  split_ifs <;> first
    | (intro _; simp [comeBack, atNbr_mx, candHome_mx, resident]; done)
    | (intro h; simp [startWalk, Sts.walk] at h)

/-- **`mx` never drops** in a step of an agent that neither walks nor leads. -/
theorem step_mx_ge {deg : ℕ} {arr : ℕ → ℕ} {x : ℕ} {s : St} {O : Multiset (ℕ × St)}
    (hs : s.sts.walk = false) (hl : s.sts ≠ .lead)
    (hw : (step deg arr (x, s) O).1.sts.walk = false) : s.mx ≤ (step deg arr (x, s) O).1.mx := by
  cases hst : s.sts with
  | init =>
    simp only [step, hst]
    split_ifs
    · exact (dispStep_mx deg arr x s O).ge
    · exact le_rfl
  | survey =>
    simp only [step, hst] at hw ⊢
    exact candStep_mx_ge deg arr x s O hw
  | sched =>
    simp only [step, hst] at hw ⊢
    exact candStep_mx_ge deg arr x s O hw
  | nonc =>
    simp only [step, hst]
    exact le_max_left _ _
  | lead => exact absurd hst hl
  | gwalk =>
    rw [hst] at hs
    exact absurd hs (by decide)
  | lose =>
    rw [hst] at hs
    exact absurd hs (by decide)

/-- **A resident records what it reads**: a non-candidate, or a candidate at home in slot 0 that
does not start a walk. -/
theorem step_top {deg : ℕ} {arr : ℕ → ℕ} {x : ℕ} {s : St} {O : Multiset (ℕ × St)}
    (hs : s.sts = .nonc ∨ (s.sts.cand = true ∧ s.away = false ∧ s.rd % 3 = 0))
    (hw : (step deg arr (x, s) O).1.sts.walk = false) : topMx O ≤ (step deg arr (x, s) O).1.mx := by
  rcases hs with h | ⟨hc, ha, hr⟩
  · simp only [step, h]
    exact le_max_right _ _
  · have key : (candStep deg arr x s O).1.sts.walk = false →
        topMx O ≤ (candStep deg arr x s O).1.mx := by
      have ha' : ¬ s.away = true := by rw [ha]; decide
      dsimp only [candStep]
      rw [ite_eq_right ha', ite_eq_left hr]
      split_ifs
      · intro h
        exact absurd h (by simp [startWalk, Sts.walk])
      · intro _
        exact le_max_right _ _
    cases hst : s.sts <;> rw [hst] at hc <;> first
      | exact absurd hc (by decide)
      | (simp only [step, hst] at hw ⊢; exact key hw)

/-- A finished DFS never repeats a state before its end. -/
theorem dc_inj {D : ℕ} {G : PortGraph (Fin n) D} {idf : Fin n → ℕ} {x : ℕ} {h : Fin n}
    {J i j : ℕ} (hJ : DFin G (dc G idf x h J)) (hb : ∀ i < J, ¬ DFin G (dc G idf x h i))
    (hij : i < j) (hj : j ≤ J) (e : dc G idf x h i = dc G idf x h j) : False := by
  have e1 : dc G idf x h (J - j + i) = (dstep G idf x)^[J - j] (dc G idf x h i) := by
    unfold dc
    exact Function.iterate_add_apply _ _ _ _
  have e2 : dc G idf x h (J - j + j) = (dstep G idf x)^[J - j] (dc G idf x h j) := by
    unfold dc
    exact Function.iterate_add_apply _ _ _ _
  rw [show J - j + j = J by omega] at e2
  exact hb (J - j + i) (by omega) (by rw [e1, e, ← e2]; exact hJ)

theorem dc_eq {D : ℕ} {G : PortGraph (Fin n) D} {idf : Fin n → ℕ} {x : ℕ} {h : Fin n}
    {J i j : ℕ} (hJ : DFin G (dc G idf x h J)) (hb : ∀ i < J, ¬ DFin G (dc G idf x h i))
    (hi : i ≤ J) (hj : j ≤ J) (e : dc G idf x h i = dc G idf x h j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact (dc_inj hJ hb h1 hj e).elim
  · exact h1
  · exact (dc_inj hJ hb h1 hi e.symm).elim

/-! ## In the run -/

namespace KRun

variable (R : KRun n D k)

theorem mx_succ (t : ℕ) (i : Fin k) : (R.rc (t + 1) i).mx =
    (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i)).1.mx := by
  rw [R.rc_succ]
  exact (congrArg St.mx (rule_fst _ _ _ _)).trans rfl

/-! ### The identity of a node -/

theorem home_TD_surj : Function.Surjective (R.home R.TD) := (R.disperse le_rfl).2.1.2

/-- **The identity of a node**: the label of the agent whose home it is (from round `TD` on). -/
noncomputable def idf (v : Fin n) : ℕ := R.lab (Function.surjInv R.home_TD_surj v)

theorem idf_inj : Function.Injective R.idf := fun _ _ h =>
  Function.injective_surjInv R.home_TD_surj (R.hlab h)

theorem idf_home (u : Fin k) : R.idf (R.home R.TD u) = R.lab u := by
  have h := Function.surjInv_eq R.home_TD_surj (R.home R.TD u)
  have e := (R.disperse le_rfl).2.1.1 h
  unfold idf
  rw [e]

theorem idf_of_home {t : ℕ} {u : Fin k} {v : Fin n} (hu : (R.rc t u).sts ≠ .init)
    (h : R.home t u = v) : R.idf v = R.lab u := by
  rw [← h, R.home_TD hu, R.idf_home]

/-- **An identity read is a label of the agent whose home it is.** -/
theorem ident_lab {t : ℕ} {w : Fin k} {y : ℕ} (hrd : Reader (R.rc t w))
    (hid : ident (kobs R.lab (R.pos t) (R.rc t) w) (R.rc t w) = some y) :
    ∃ u, (R.rc t u).sts ≠ .init ∧ R.home t u = R.pos t w ∧ R.lab u = y := by
  rcases ident_cases hid with ⟨a, ha, hown, hy⟩ | hy
  · obtain ⟨o, -, -, rfl, hno, hho⟩ := R.owner_at ha hown
    exact ⟨o, hno, hho, hy.symm⟩
  · obtain ⟨u, hu, hl, hh⟩ := R.hm_ok t w hrd (by omega)
    exact ⟨u, hu, hh, by omega⟩

/-! ### The walker's step -/

/-- The node and the DFS record of an agent. -/
def wst (t : ℕ) (W : Fin k) : Fin n × IDDFS.St := (R.pos t W, (R.rc t W).dd)

theorem walk_rd {t : ℕ} {W : Fin k} (hw : (R.rc t W).sts = .gwalk) : (R.rc t W).rd = t :=
  R.rd_eq t W (fun hf => by
    unfold Frozen at hf
    rcases hf with e | e <;> rw [hw] at e <;> exact absurd e (by decide))

/-- **In slots 1 and 2 a global walker does nothing.** -/
theorem walk_idle {t : ℕ} {W : Fin k} (hw : (R.rc t W).sts = .gwalk) (hsl : t % 3 ≠ 0) :
    (R.rc (t + 1) W).sts = .gwalk ∧ R.wst (t + 1) W = R.wst t W ∧
      (R.rc (t + 1) W).mx = (R.rc t W).mx := by
  have hr : ¬ (R.rc t W).rd % 3 = 0 := by rw [R.walk_rd hw]; exact hsl
  have hs : step (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W, R.rc t W)
      (kobs R.lab (R.pos t) (R.rc t) W) = (R.rc t W, .stay) := by
    rw [step_gwalk hw, ite_eq_right hr]
  refine ⟨by rw [R.sts_succ, hs]; exact hw, ?_, by rw [R.mx_succ, hs]⟩
  show (R.pos (t + 1) W, (R.rc (t + 1) W).dd) = (R.pos t W, (R.rc t W).dd)
  rw [R.pos_succ', R.dd_succ, hs]
  rfl

theorem step_walk0 {t : ℕ} {W : Fin k} (hw : (R.rc t W).sts = .gwalk) (h0 : t % 3 = 0) :
    step (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W, R.rc t W)
      (kobs R.lab (R.pos t) (R.rc t) W) =
    walkStep (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W) (R.rc t W)
      (kobs R.lab (R.pos t) (R.rc t) W) := by
  have hr : (R.rc t W).rd % 3 = 0 := by rw [R.walk_rd hw]; exact h0
  rw [step_gwalk hw, ite_eq_left hr]

/-- **A walker that reads a larger label loses.** -/
theorem walk0_lose {t : ℕ} {W : Fin k} (hw : (R.rc t W).sts = .gwalk) (h0 : t % 3 = 0)
    (hx : R.lab W < topMx (kobs R.lab (R.pos t) (R.rc t) W)) :
    (R.rc (t + 1) W).sts = .lose ∨ (R.rc (t + 1) W).sts = .nonc := by
  rw [R.sts_succ, R.step_walk0 hw h0]
  exact walkStep_lose hx

/-- **A walker whose DFS is over becomes the leader in place**, unless it loses. -/
theorem walk0_fin {t : ℕ} {W : Fin k} (hw : (R.rc t W).sts = .gwalk) (h0 : t % 3 = 0)
    (hx : ¬ R.lab W < topMx (kobs R.lab (R.pos t) (R.rc t) W)) (hf : DFin R.G (R.wst t W)) :
    (R.rc (t + 1) W).sts = .lead ∧ R.pos (t + 1) W = R.pos t W := by
  have hf' : finished (R.G.degree (R.pos t W)) (R.rc t W).dd = true := hf
  have e := walkStep_fin (arr := rv R.G (R.pos t W)) hx hf'
  refine ⟨?_, ?_⟩
  · rw [R.sts_succ, R.step_walk0 hw h0, e]
  · rw [R.pos_succ', R.step_walk0 hw h0, e]
    rfl

/-- **Otherwise the walker stays a walker** with the same `mx`, and it either waits (only before
`TD`) or makes one step of the pure DFS with the identity `idf`. -/
theorem walk0_go {t : ℕ} {W : Fin k} (hw : (R.rc t W).sts = .gwalk) (h0 : t % 3 = 0)
    (hx : ¬ R.lab W < topMx (kobs R.lab (R.pos t) (R.rc t) W)) (hf : ¬ DFin R.G (R.wst t W)) :
    (R.rc (t + 1) W).sts = .gwalk ∧ (R.rc (t + 1) W).mx = (R.rc t W).mx ∧
      (R.wst (t + 1) W = R.wst t W ∨ R.wst (t + 1) W = dstep R.G R.idf (R.lab W) (R.wst t W)) ∧
      (R.TD ≤ t → R.wst (t + 1) W = dstep R.G R.idf (R.lab W) (R.wst t W)) := by
  have hf' : finished (R.G.degree (R.pos t W)) (R.rc t W).dd = false := by
    cases h : finished (R.G.degree (R.pos t W)) (R.rc t W).dd
    · rfl
    · exact absurd h hf
  have hs := R.step_walk0 hw h0
  rcases hid : ident (kobs R.lab (R.pos t) (R.rc t) W) (R.rc t W) with _ | y
  · have e := walkStep_wait (arr := rv R.G (R.pos t W)) hx hf' hid
    have hsame : R.wst (t + 1) W = R.wst t W := by
      show (R.pos (t + 1) W, (R.rc (t + 1) W).dd) = (R.pos t W, (R.rc t W).dd)
      rw [R.pos_succ', R.dd_succ, hs, e]
      rfl
    refine ⟨by rw [R.sts_succ, hs, e]; exact hw, by rw [R.mx_succ, hs, e], Or.inl hsame,
      fun hT => ?_⟩
    exfalso
    obtain ⟨u, hu⟩ := (R.disperse hT).2.1.2 (R.pos t W)
    exact R.ident_none_home (Or.inr hw) h0 hid u ((R.disperse hT).1 u) hu
  · obtain ⟨u, hu, hhu, hlu⟩ := R.ident_lab (Or.inr hw) hid
    have hy : y = R.idf (R.pos t W) := by rw [← hlu, R.idf_of_home hu hhu]
    obtain ⟨g1, g2, g3, g4⟩ := walkStep_go (arr := rv R.G (R.pos t W)) hx hf' hid
    have hnext : R.wst (t + 1) W = dstep R.G R.idf (R.lab W) (R.wst t W) := by
      show (R.pos (t + 1) W, (R.rc (t + 1) W).dd) =
        (mv R.G (R.pos t W) (dRule R.G R.idf (R.lab W) (R.pos t W) (R.rc t W).dd).2,
          (dRule R.G R.idf (R.lab W) (R.pos t W) (R.rc t W).dd).1)
      rw [R.pos_succ', R.dd_succ, hs, g1, g4, hy]
      rfl
    exact ⟨by rw [R.sts_succ, hs, g2]; exact hw, by rw [R.mx_succ, hs, g3], Or.inr hnext,
      fun _ => hnext⟩

/-! ### The `mx` bound -/

/-- `c` is `0` or at most the label of an agent that has been a global walker by round `t`. -/
def MxB (t c : ℕ) : Prop :=
  c = 0 ∨ ∃ b t', t' ≤ t ∧ (R.rc t' b).sts = .gwalk ∧ c ≤ R.lab b

theorem mxb_le {t c c' : ℕ} (h : R.MxB t c) (hc : c' ≤ c) : R.MxB t c' := by
  rcases h with h | ⟨b, t', h1, h2, h3⟩
  · left; omega
  · exact Or.inr ⟨b, t', h1, h2, le_trans hc h3⟩

theorem mxb_mono {t t' c : ℕ} (h : R.MxB t c) (ht : t ≤ t') : R.MxB t' c := by
  rcases h with h | ⟨b, s, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, s, le_trans h1 ht, h2, h3⟩

theorem mxb_max {t a b : ℕ} (ha : R.MxB t a) (hb : R.MxB t b) : R.MxB t (max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

/-- **The `mx` bound**: every `mx` is `0` or at most the label of an agent that has been a
global walker by then. -/
theorem mx_bound : ∀ (t : ℕ) (a : Fin k), R.MxB t (R.rc t a).mx
  | 0, a => Or.inl (by rw [R.hinit])
  | t + 1, a => by
    have ih := mx_bound t
    rw [R.mx_succ]
    rcases step_mx (deg := R.G.degree (R.pos t a)) (arr := rv R.G (R.pos t a)) (x := R.lab a)
        (s := R.rc t a) (O := kobs R.lab (R.pos t) (R.rc t) a) with h | ⟨hg, hm⟩
    · have htop : R.MxB t (topMx (kobs R.lab (R.pos t) (R.rc t) a)) := by
        refine topMx_P (P := R.MxB t) (Or.inl rfl) (fun _ _ h1 h2 => R.mxb_max h1 h2) ?_
        intro c hc
        obtain ⟨j, -, -, rfl⟩ := mem_kobs.1 hc
        exact ih j
      exact R.mxb_mono (R.mxb_le (R.mxb_max (ih a) htop) h) (Nat.le_succ t)
    · refine Or.inr ⟨a, t + 1, le_rfl, ?_, le_of_eq hm⟩
      rw [R.sts_succ]
      exact hg

/-! ### Who walks, and when -/

/-- A walker that lost never walks again. -/
theorem lose_not_gwalk {t : ℕ} {b : Fin k} (h : (R.rc t b).sts = .lose) :
    (R.rc (t + 1) b).sts ≠ .gwalk := by
  intro h'
  have := R.lvl_succ t b
  rw [h, h'] at this
  exact absurd this (by decide)

/-- **A global walker was one in the round before, or it has just started**: then the start is
before `TC`, the walker stands on its home with the record `startWalk` gives (`dstart`), and its
`mx` is its label. -/
theorem gwalk_prev {t : ℕ} {W : Fin k} (h : (R.rc (t + 1) W).sts = .gwalk) :
    (R.rc t W).sts = .gwalk ∨ (t < R.TC ∧ R.wst (t + 1) W = dstart (R.lab W) (R.home R.TD W) ∧
      (R.rc (t + 1) W).mx = R.lab W) := by
  have hw : (step (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W, R.rc t W)
      (kobs R.lab (R.pos t) (R.rc t) W)).1.sts.walk = true := by
    rw [← R.sts_succ, h]
    rfl
  rcases step_walk _ _ _ _ hw with hw0 | ⟨hc, hst, hna, -, -⟩
  · left
    have hw0' : (R.rc t W).sts.walk = true := hw0
    cases hs : (R.rc t W).sts <;> rw [hs] at hw0' <;> first
      | rfl
      | exact absurd h (R.lose_not_gwalk hs)
      | exact absurd hw0' (by decide)
  · right
    have hc' : (R.rc t W).sts.cand = true := hc
    have hna' : (R.rc t W).away = false := hna
    have hni := ne_init_of_cand hc'
    have hph : R.pos t W = R.home R.TD W :=
      (R.home_eq_pos (walk_of_cand hc') hna').symm.trans (R.home_TD hni)
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      have := R.no_cand_le (not_lt.1 hlt) W
      rw [hc'] at this
      exact absurd this (by decide)
    · show (R.pos (t + 1) W, (R.rc (t + 1) W).dd) =
        (R.home R.TD W, ({ md := true, vis := 2 ^ R.lab W } : IDDFS.St))
      rw [R.pos_succ', R.dd_succ, hst, ← hph]
      rfl
    · rw [R.mx_succ, hst]
      rfl

/-- **A walker follows its pure DFS**: in every round where it is a global walker, its node and
record are `dc` at some index, and the DFS was not over at any smaller index. -/
theorem on_path {W : Fin k} : ∀ t, (R.rc t W).sts = .gwalk →
    ∃ m, R.wst t W = dc R.G R.idf (R.lab W) (R.home R.TD W) m ∧
      ∀ i, i < m → ¬ DFin R.G (dc R.G R.idf (R.lab W) (R.home R.TD W) i)
  | 0, h => by
    rw [R.hinit] at h
    exact absurd h (by decide)
  | t + 1, h => by
    rcases R.gwalk_prev h with hg | ⟨-, hs, -⟩
    · obtain ⟨m, hm, hmi⟩ := on_path t hg
      by_cases h0 : t % 3 = 0
      · by_cases hx : R.lab W < topMx (kobs R.lab (R.pos t) (R.rc t) W)
        · rcases R.walk0_lose hg h0 hx with e | e <;> rw [h] at e <;> exact absurd e (by decide)
        · by_cases hf : DFin R.G (R.wst t W)
          · have e := (R.walk0_fin hg h0 hx hf).1
            rw [h] at e
            exact absurd e (by decide)
          · obtain ⟨-, -, hst, -⟩ := R.walk0_go hg h0 hx hf
            rcases hst with e | e
            · exact ⟨m, e.trans hm, hmi⟩
            · refine ⟨m + 1, by rw [e, hm, dc_succ], fun i hi => ?_⟩
              rcases Nat.lt_or_ge i m with hi' | hi'
              · exact hmi i hi'
              · rw [show i = m by omega, ← hm]
                exact hf
      · exact ⟨m, (R.walk_idle hg h0).2.1.trans hm, hmi⟩
    · exact ⟨0, hs, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

/-- Every global walker already walked by round `TC`. -/
theorem gwalk_early {W : Fin k} : ∀ t, (R.rc t W).sts = .gwalk →
    ∃ t', t' ≤ t ∧ t' ≤ R.TC ∧ (R.rc t' W).sts = .gwalk
  | 0, h => by
    rw [R.hinit] at h
    exact absurd h (by decide)
  | t + 1, h => by
    rcases R.gwalk_prev h with hg | ⟨hlt, -, -⟩
    · obtain ⟨t', h1, h2, h3⟩ := gwalk_early t hg
      exact ⟨t', by omega, h2, h3⟩
    · exact ⟨t + 1, le_rfl, by omega, h⟩

/-- **The top walker**: the agent of largest label among those that ever walk; it walks by
`TC`. -/
theorem top_exists (a0 : Fin k) : ∃ Ws : Fin k, (∃ t, t ≤ R.TC ∧ (R.rc t Ws).sts = .gwalk) ∧
    ∀ b t, (R.rc t b).sts = .gwalk → R.lab b ≤ R.lab Ws := by
  obtain ⟨W, t, -, hW⟩ := R.some_walk a0
  obtain ⟨Ws, hWs, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun b => ∃ t, (R.rc t b).sts = .gwalk)) R.lab
    ⟨W, Finset.mem_filter.2 ⟨Finset.mem_univ _, t, hW⟩⟩
  obtain ⟨t1, ht1⟩ := (Finset.mem_filter.1 hWs).2
  obtain ⟨t', -, h2, h3⟩ := R.gwalk_early t1 ht1
  exact ⟨Ws, ⟨t', h2, h3⟩,
    fun b t hb => hmax b (Finset.mem_filter.2 ⟨Finset.mem_univ _, t, hb⟩)⟩

/-! ### The top walker wins -/

section top

variable {Ws : Fin k} (htop : ∀ b t, (R.rc t b).sts = .gwalk → R.lab b ≤ R.lab Ws)
include htop

/-- Every `mx` is at most the top label. -/
theorem mx_le_top (t : ℕ) (a : Fin k) : (R.rc t a).mx ≤ R.lab Ws := by
  rcases R.mx_bound t a with h | ⟨b, t', -, hg, hle⟩
  · rw [h]
    exact Nat.zero_le _
  · exact hle.trans (htop b t' hg)

/-- Everything an agent reads is at most the top label. -/
theorem topMx_le_top (t : ℕ) (a : Fin k) :
    topMx (kobs R.lab (R.pos t) (R.rc t) a) ≤ R.lab Ws := by
  refine topMx_P (P := fun c => c ≤ R.lab Ws) (Nat.zero_le _) (fun _ _ h1 h2 => max_le h1 h2) ?_
  intro c hc
  obtain ⟨j, -, -, rfl⟩ := mem_kobs.1 hc
  exact R.mx_le_top htop t j

/-- **The top walker, once the leader, stays the leader.** -/
theorem top_lead_succ {t : ℕ} (hl : (R.rc t Ws).sts = .lead) : (R.rc (t + 1) Ws).sts = .lead := by
  have hlt : ¬ R.lab Ws < (resident (R.G.degree (R.pos t Ws)) (kobs R.lab (R.pos t) (R.rc t) Ws)
      (R.rc t Ws)).mx :=
    not_lt.2 (max_le (R.mx_le_top htop t Ws) (R.topMx_le_top htop t Ws))
  rw [R.sts_succ]
  simp only [step, hl]
  rw [ite_eq_right hlt]
  exact hl

/-- **The top walker never loses**: it walks until it is the leader. -/
theorem top_succ {t : ℕ} (h : (R.rc t Ws).sts = .gwalk ∨ (R.rc t Ws).sts = .lead) :
    (R.rc (t + 1) Ws).sts = .gwalk ∨ (R.rc (t + 1) Ws).sts = .lead := by
  have hx : ¬ R.lab Ws < topMx (kobs R.lab (R.pos t) (R.rc t) Ws) :=
    not_lt.2 (R.topMx_le_top htop t Ws)
  rcases h with hg | hl
  · by_cases h0 : t % 3 = 0
    · by_cases hf : DFin R.G (R.wst t Ws)
      · exact Or.inr (R.walk0_fin hg h0 hx hf).1
      · exact Or.inl (R.walk0_go hg h0 hx hf).1
    · exact Or.inl (R.walk_idle hg h0).1
  · exact Or.inr (R.top_lead_succ htop hl)

/-- **The top walker is the leader from round `TL = TC + O(m)` on** (I4, the winner's part):
it walks by `TC`, never loses, makes one step of its DFS in every slot-0 round from `TD` on, and
its DFS is over after at most `2 (∑ (deg + 1) + 1)` steps (`dfs_run`). -/
theorem top_lead (hws : ∃ t, t ≤ R.TC ∧ (R.rc t Ws).sts = .gwalk) :
    ∃ TL, TL ≤ R.TC + 6 + 6 * (∑ v, (R.G.degree v + 1) + 1) ∧
      ∀ t, TL ≤ t → (R.rc t Ws).sts = .lead := by
  obtain ⟨t1, ht1, hg1⟩ := hws
  have hGL : ∀ t, t1 ≤ t → (R.rc t Ws).sts = .gwalk ∨ (R.rc t Ws).sts = .lead := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl hg1
    | succ t _ ih => exact R.top_succ htop ih
  have hll : ∀ t, (R.rc t Ws).sts = .lead → ∀ s, t ≤ s → (R.rc s Ws).sts = .lead := by
    intro t hl s hs
    induction s, hs using Nat.le_induction with
    | base => exact hl
    | succ s _ ih => exact R.top_lead_succ htop ih
  obtain ⟨J, hJ, hJf, -, -, -⟩ := dfs_run R.G R.idf (R.lab Ws) R.idf_inj R.hconn
    (R.home R.TD Ws) (R.idf_home Ws)
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = 3 * (R.TC / 3 + 1) := ⟨_, rfl⟩
  have hs0b : s0 ≤ R.TC + 3 := by omega
  have hTD := R.TD_le_TC
  have claim : ∀ N, (R.rc (s0 + 3 * N) Ws).sts = .lead ∨ ((R.rc (s0 + 3 * N) Ws).sts = .gwalk ∧
      ∃ m, N ≤ m ∧ R.wst (s0 + 3 * N) Ws = dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) m ∧
        ∀ i, i < m → ¬ DFin R.G (dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) i)) := by
    intro N
    induction N with
    | zero =>
      rw [show s0 + 3 * 0 = s0 by omega]
      rcases hGL s0 (by omega) with hg | hl
      · obtain ⟨m, hm, hmi⟩ := R.on_path s0 hg
        exact Or.inr ⟨hg, m, Nat.zero_le _, hm, hmi⟩
      · exact Or.inl hl
    | succ N ih =>
      rw [show s0 + 3 * (N + 1) = s0 + 3 * N + 1 + 1 + 1 by omega]
      obtain ⟨t, ht⟩ : ∃ t, t = s0 + 3 * N := ⟨_, rfl⟩
      rw [← ht] at ih ⊢
      have ht0 : t % 3 = 0 := by omega
      have htd : R.TD ≤ t := by omega
      rcases ih with hl | ⟨hg, m, hNm, hm, hmi⟩
      · exact Or.inl (hll t hl _ (by omega))
      · have hx : ¬ R.lab Ws < topMx (kobs R.lab (R.pos t) (R.rc t) Ws) :=
          not_lt.2 (R.topMx_le_top htop t Ws)
        by_cases hf : DFin R.G (R.wst t Ws)
        · exact Or.inl (hll (t + 1) (R.walk0_fin hg ht0 hx hf).1 _ (by omega))
        · obtain ⟨g1, -, -, g4⟩ := R.walk0_go hg ht0 hx hf
          have hs1 := g4 htd
          have i1 := R.walk_idle g1 (by omega)
          have i2 := R.walk_idle i1.1 (by omega)
          refine Or.inr ⟨i2.1, m + 1, by omega, ?_, fun i hi => ?_⟩
          · rw [i2.2.1, i1.2.1, hs1, hm, dc_succ]
          · rcases Nat.lt_or_ge i m with hi' | hi'
            · exact hmi i hi'
            · rw [show i = m by omega, ← hm]
              exact hf
  rcases claim (J + 1) with hl | ⟨-, m, hm1, -, hmi⟩
  · exact ⟨s0 + 3 * (J + 1), by omega, fun t ht => hll _ hl t ht⟩
  · exact absurd hJf (hmi J (by omega))

end top

/-! ### Statuses over time -/

/-- The bound of `dfs_run` on the length of a DFS. -/
def Bd : ℕ := 2 * (∑ v, (R.G.degree v + 1) + 1)

theorem lvl_eq3 {s : Sts} (h : lvl s = 3) : s = .gwalk := by
  cases s <;> first | rfl | exact absurd h (by decide)

/-- An agent that walks at two rounds walks in between. -/
theorem gwalk_between {t t' t'' : ℕ} {W : Fin k} (h1 : (R.rc t W).sts = .gwalk)
    (h2 : (R.rc t'' W).sts = .gwalk) (ht : t ≤ t') (ht' : t' ≤ t'') :
    (R.rc t' W).sts = .gwalk := by
  have a := R.lvl_mono ht W
  have b := R.lvl_mono ht' W
  rw [h1] at a
  rw [h2] at b
  exact lvl_eq3 (le_antisymm b a)

/-- After a walk, an agent walks, has lost, leads or is a non-candidate. -/
theorem after_walk {t t' : ℕ} {W : Fin k} (h : (R.rc t W).sts = .gwalk) (ht : t ≤ t') :
    (R.rc t' W).sts = .gwalk ∨ (R.rc t' W).sts = .lose ∨ (R.rc t' W).sts = .lead ∨
      (R.rc t' W).sts = .nonc := by
  have a := R.lvl_mono ht W
  rw [h] at a
  cases hs : (R.rc t' W).sts <;> rw [hs] at a <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | exact absurd a (by decide)

/-- **Two walking rounds in a row**: the same `mx`, and the same node and record, or one DFS
step in slot 0, without losing and before the end of the DFS. -/
theorem walk_cont {t : ℕ} {W : Fin k} (hg : (R.rc t W).sts = .gwalk)
    (hg' : (R.rc (t + 1) W).sts = .gwalk) :
    (R.rc (t + 1) W).mx = (R.rc t W).mx ∧ (R.wst (t + 1) W = R.wst t W ∨
      (t % 3 = 0 ∧ ¬ R.lab W < topMx (kobs R.lab (R.pos t) (R.rc t) W) ∧
        ¬ DFin R.G (R.wst t W) ∧ R.wst (t + 1) W = dstep R.G R.idf (R.lab W) (R.wst t W))) := by
  by_cases h0 : t % 3 = 0
  · have hx : ¬ R.lab W < topMx (kobs R.lab (R.pos t) (R.rc t) W) := by
      intro hx
      rcases R.walk0_lose hg h0 hx with e | e <;> rw [hg'] at e <;> exact absurd e (by decide)
    have hf : ¬ DFin R.G (R.wst t W) := by
      intro hf
      have e := (R.walk0_fin hg h0 hx hf).1
      rw [hg'] at e
      exact absurd e (by decide)
    obtain ⟨-, hm, hst, -⟩ := R.walk0_go hg h0 hx hf
    rcases hst with e | e
    · exact ⟨hm, Or.inl e⟩
    · exact ⟨hm, Or.inr ⟨h0, hx, hf, e⟩⟩
  · obtain ⟨-, e, hm⟩ := R.walk_idle hg h0
    exact ⟨hm, Or.inl e⟩

/-- A walker's `mx` is its label. -/
theorem mx_walk {W : Fin k} : ∀ t, (R.rc t W).sts = .gwalk → (R.rc t W).mx = R.lab W
  | 0, h => by
    rw [R.hinit] at h
    exact absurd h (by decide)
  | t + 1, h => by
    rcases R.gwalk_prev h with hg | ⟨-, -, hm⟩
    · exact (R.walk_cont hg h).1.trans (mx_walk t hg)
    · exact hm

/-- A walker that reads no identity in slot 0 waits, before `TD`. -/
theorem walk0_none {t : ℕ} {W : Fin k} (hw : (R.rc t W).sts = .gwalk) (h0 : t % 3 = 0)
    (hid : ident (kobs R.lab (R.pos t) (R.rc t) W) (R.rc t W) = none) : t < R.TD := by
  by_contra hT
  obtain ⟨u, hu⟩ := (R.disperse (not_lt.1 hT)).2.1.2 (R.pos t W)
  exact R.ident_none_home (Or.inr hw) h0 hid u ((R.disperse (not_lt.1 hT)).1 u) hu

theorem walk0_wait {t : ℕ} {W : Fin k} (hw : (R.rc t W).sts = .gwalk) (h0 : t % 3 = 0)
    (hx : ¬ R.lab W < topMx (kobs R.lab (R.pos t) (R.rc t) W)) (hf : ¬ DFin R.G (R.wst t W))
    (hid : ident (kobs R.lab (R.pos t) (R.rc t) W) (R.rc t W) = none) :
    (R.rc (t + 1) W).sts = .gwalk ∧ R.wst (t + 1) W = R.wst t W := by
  have hf' : finished (R.G.degree (R.pos t W)) (R.rc t W).dd = false := by
    cases h : finished (R.G.degree (R.pos t W)) (R.rc t W).dd
    · rfl
    · exact absurd h hf
  have hs := R.step_walk0 hw h0
  have e := walkStep_wait (arr := rv R.G (R.pos t W)) hx hf' hid
  refine ⟨by rw [R.sts_succ, hs, e]; exact hw, ?_⟩
  show (R.pos (t + 1) W, (R.rc (t + 1) W).dd) = (R.pos t W, (R.rc t W).dd)
  rw [R.pos_succ', R.dd_succ, hs, e]
  rfl

theorem walk0_some {t : ℕ} {W : Fin k} {y : ℕ} (hw : (R.rc t W).sts = .gwalk) (h0 : t % 3 = 0)
    (hx : ¬ R.lab W < topMx (kobs R.lab (R.pos t) (R.rc t) W)) (hf : ¬ DFin R.G (R.wst t W))
    (hid : ident (kobs R.lab (R.pos t) (R.rc t) W) (R.rc t W) = some y) :
    (R.rc (t + 1) W).sts = .gwalk ∧ R.wst (t + 1) W = dstep R.G R.idf (R.lab W) (R.wst t W) := by
  have hf' : finished (R.G.degree (R.pos t W)) (R.rc t W).dd = false := by
    cases h : finished (R.G.degree (R.pos t W)) (R.rc t W).dd
    · rfl
    · exact absurd h hf
  have hs := R.step_walk0 hw h0
  obtain ⟨u, hu, hhu, hlu⟩ := R.ident_lab (Or.inr hw) hid
  have hy : y = R.idf (R.pos t W) := by rw [← hlu, R.idf_of_home hu hhu]
  obtain ⟨g1, g2, -, g4⟩ := walkStep_go (arr := rv R.G (R.pos t W)) hx hf' hid
  refine ⟨by rw [R.sts_succ, hs, g2]; exact hw, ?_⟩
  show (R.pos (t + 1) W, (R.rc (t + 1) W).dd) =
    (mv R.G (R.pos t W) (dRule R.G R.idf (R.lab W) (R.pos t W) (R.rc t W).dd).2,
      (dRule R.G R.idf (R.lab W) (R.pos t W) (R.rc t W).dd).1)
  rw [R.pos_succ', R.dd_succ, hs, g1, g4, hy]
  rfl

/-- A walker reaches slot 0 within two rounds, in the same place and state. -/
theorem to_slot0 {t : ℕ} {W : Fin k} (hg : (R.rc t W).sts = .gwalk) :
    ∃ t', t ≤ t' ∧ t' ≤ t + 2 ∧ t' % 3 = 0 ∧ (R.rc t' W).sts = .gwalk ∧
      R.wst t' W = R.wst t W := by
  by_cases h0 : t % 3 = 0
  · exact ⟨t, le_rfl, by omega, h0, hg, rfl⟩
  · obtain ⟨g1, e1, -⟩ := R.walk_idle hg h0
    by_cases h1 : (t + 1) % 3 = 0
    · exact ⟨t + 1, by omega, by omega, h1, g1, e1⟩
    · obtain ⟨g2, e2, -⟩ := R.walk_idle g1 h1
      exact ⟨t + 2, by omega, le_rfl, by omega, g2, e2.trans e1⟩

/-- A walker started its walk, from its home with the start record. -/
theorem start_of {W : Fin k} : ∀ t, (R.rc t W).sts = .gwalk →
    ∃ t0, t0 ≤ t ∧ (R.rc t0 W).sts = .gwalk ∧
      R.wst t0 W = dc R.G R.idf (R.lab W) (R.home R.TD W) 0
  | 0, h => by
    rw [R.hinit] at h
    exact absurd h (by decide)
  | t + 1, h => by
    rcases R.gwalk_prev h with hg | ⟨-, hs, -⟩
    · obtain ⟨t0, a, b, c⟩ := start_of t hg
      exact ⟨t0, by omega, b, c⟩
    · exact ⟨t + 1, le_rfl, h, hs⟩

/-- A walker, a losing walker or a leader has walked. -/
theorem ever_gwalk {W : Fin k} : ∀ t, ((R.rc t W).sts.walk = true ∨ (R.rc t W).sts = .lead) →
    ∃ t', t' ≤ t ∧ (R.rc t' W).sts = .gwalk
  | 0, h => by
    rw [R.hinit] at h
    rcases h with h | h <;> exact absurd h (by decide)
  | t + 1, h => by
    by_cases hg : (R.rc (t + 1) W).sts = .gwalk
    · exact ⟨t + 1, le_rfl, hg⟩
    · have hprev : (R.rc t W).sts.walk = true ∨ (R.rc t W).sts = .lead := by
        rcases h with hw | hl
        · have hw' : (step (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W, R.rc t W)
              (kobs R.lab (R.pos t) (R.rc t) W)).1.sts.walk = true := by
            rw [← R.sts_succ]
            exact hw
          rcases step_walk _ _ _ _ hw' with h1 | ⟨-, hst, -⟩
          · exact Or.inl h1
          · exfalso
            apply hg
            rw [R.sts_succ, hst]
            rfl
        · have hl' : (step (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W, R.rc t W)
              (kobs R.lab (R.pos t) (R.rc t) W)).1.sts = .lead := by
            rw [← R.sts_succ]
            exact hl
          rcases (step_lead hl').1 with e | e
          · exact Or.inl (by rw [e]; rfl)
          · exact Or.inr e
      obtain ⟨t', a, b⟩ := ever_gwalk t hprev
      exact ⟨t', by omega, b⟩

/-- **A declaration**: a walker that becomes the leader does it with its DFS over, on its
home. -/
theorem decl {t : ℕ} {W : Fin k} (hg : (R.rc t W).sts = .gwalk)
    (hl : (R.rc (t + 1) W).sts = .lead) :
    DFin R.G (R.wst t W) ∧ R.pos t W = R.home R.TD W ∧ R.pos (t + 1) W = R.pos t W := by
  have h0 : t % 3 = 0 := by
    by_contra h0
    have e := (R.walk_idle hg h0).1
    rw [hl] at e
    exact absurd e (by decide)
  have hx : ¬ R.lab W < topMx (kobs R.lab (R.pos t) (R.rc t) W) := by
    intro hx
    rcases R.walk0_lose hg h0 hx with e | e <;> rw [hl] at e <;> exact absurd e (by decide)
  have hf : DFin R.G (R.wst t W) := by
    by_contra hf
    have e := (R.walk0_go hg h0 hx hf).1
    rw [hl] at e
    exact absurd e (by decide)
  refine ⟨hf, ?_, (R.walk0_fin hg h0 hx hf).2⟩
  obtain ⟨m, hm, hmi⟩ := R.on_path t hg
  obtain ⟨J, -, hJf, hJh, hJb, -⟩ := dfs_run R.G R.idf (R.lab W) R.idf_inj R.hconn
    (R.home R.TD W) (R.idf_home W)
  have hmJ : m = J := by
    rcases lt_trichotomy m J with h | h | h
    · exact absurd (hm ▸ hf) (hJb m h)
    · exact h
    · exact absurd hJf (hmi J h)
  have : R.pos t W = (R.wst t W).1 := rfl
  rw [this, hm, hmJ, hJh]

/-- **The leader stands on its home.** -/
theorem lead_home {W : Fin k} : ∀ t, (R.rc t W).sts = .lead → R.pos t W = R.home R.TD W
  | 0, h => by
    rw [R.hinit] at h
    exact absurd h (by decide)
  | t + 1, h => by
    have hl' : (step (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W, R.rc t W)
        (kobs R.lab (R.pos t) (R.rc t) W)).1.sts = .lead := by
      rw [← R.sts_succ]
      exact h
    rcases (step_lead hl').1 with hg | hl
    · obtain ⟨-, h1, h2⟩ := R.decl hg h
      exact h2.trans h1
    · exact ((R.frozen_le (Or.inr hl) (t + 1) (Nat.le_succ t)).2).trans (lead_home t hl)

/-- A leader that walked at `t1` declared at some round from `t1` on. -/
theorem lead_from {t1 : ℕ} {W : Fin k} (h1 : (R.rc t1 W).sts = .gwalk) :
    ∀ L, (R.rc L W).sts = .lead → ∃ f, t1 ≤ f ∧ f < L ∧ (R.rc f W).sts = .gwalk ∧
      (R.rc (f + 1) W).sts = .lead
  | 0, h => by
    rw [R.hinit] at h
    exact absurd h (by decide)
  | L + 1, h => by
    have hl' : (step (R.G.degree (R.pos L W)) (rv R.G (R.pos L W)) (R.lab W, R.rc L W)
        (kobs R.lab (R.pos L) (R.rc L) W)).1.sts = .lead := by
      rw [← R.sts_succ]
      exact h
    have hle : t1 ≤ L := by
      by_contra hlt
      have a := R.lvl_mono (show L + 1 ≤ t1 by omega) W
      rw [h, h1] at a
      exact absurd a (by decide)
    rcases (step_lead hl').1 with hg | hl
    · exact ⟨L, hle, Nat.lt_succ_self L, hg, h⟩
    · rcases Nat.eq_or_lt_of_le hle with e | hlt
      · rw [← e, h1] at hl
        exact absurd hl (by decide)
      · obtain ⟨f, h2, h3, h4, h5⟩ := lead_from h1 L hl
        exact ⟨f, h2, by omega, h4, h5⟩

/-- **A walker's home has no loop**: every port leads to a non-candidate's home. -/
theorem nb_ne_home {t : ℕ} {W : Fin k} (hw : (R.rc t W).sts = .gwalk) {q : ℕ}
    (hq : q < R.G.degree (R.home R.TD W)) : nb R.G (R.home R.TD W) q ≠ R.home R.TD W := by
  have hni : (R.rc t W).sts ≠ .init := by rw [hw]; decide
  have hhT := R.home_TD hni
  rw [← hhT] at hq ⊢
  have hbit := R.walk_lead_seen t W (Or.inl (by rw [hw]; rfl)) q hq
  obtain ⟨-, o, hon, hho, -⟩ := R.seen_ok t W hni q hbit
  intro e
  rw [e] at hho
  have : o = W := R.home_inj (ne_init_of_nonc hon) hni hho
  rw [this, hw] at hon
  exact absurd hon (by decide)

/-- With two agents, every home has a port. -/
theorem deg_pos {W W2 : Fin k} (hne : W2 ≠ W) : 0 < R.G.degree (R.home R.TD W) := by
  have hinj := (R.home_bij (t := R.TD) R.dispersed).1
  have hv : R.home R.TD W ≠ R.home R.TD W2 := fun e => hne (hinj e).symm
  rcases (R.hconn (R.home R.TD W) (R.home R.TD W2)).cases_head with e | ⟨c, hc, -⟩
  · exact absurd e hv
  · obtain ⟨q, hq, -⟩ := IDDFS.padj_nb hc
    omega

/-- **A walker that starts leaves its home**: its first DFS step is a probe of port `0`. -/
theorem first_away {t1 f : ℕ} {W : Fin k} (hpos : 0 < R.G.degree (R.home R.TD W))
    (h1 : (R.rc t1 W).sts = .gwalk) (hf : (R.rc f W).sts = .gwalk) (htf : t1 ≤ f)
    (hs : R.wst t1 W = dc R.G R.idf (R.lab W) (R.home R.TD W) 0)
    (hfin : DFin R.G (R.wst f W)) :
    ∃ t, t1 ≤ t ∧ t ≤ f ∧ R.pos t W ≠ R.home R.TD W := by
  have hstep : (dstep R.G R.idf (R.lab W) (dc R.G R.idf (R.lab W) (R.home R.TD W) 0)).1 =
      nb R.G (R.home R.TD W) 0 := by
    show mv R.G (R.home R.TD W) (dRule R.G R.idf (R.lab W) (R.home R.TD W)
      ({ md := true, vis := 2 ^ R.lab W } : IDDFS.St)).2 = _
    rw [dRule_probe R.G R.idf (R.lab W) (v := R.home R.TD W)
      (d := ({ md := true, vis := 2 ^ R.lab W } : IDDFS.St)) rfl rfl hpos]
    rfl
  have key : ∀ t, t1 ≤ t → t ≤ f → R.wst t W = dc R.G R.idf (R.lab W) (R.home R.TD W) 0 ∨
      ∃ t', t1 ≤ t' ∧ t' ≤ t ∧ R.pos t' W ≠ R.home R.TD W := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact Or.inl hs
    | succ t ht ih =>
      intro htf'
      rcases ih (by omega) with e | ⟨t', a, b, c⟩
      · have hg := R.gwalk_between h1 hf ht (by omega)
        have hg' := R.gwalk_between h1 hf (by omega) htf'
        rcases (R.walk_cont hg hg').2 with e' | ⟨-, -, -, e'⟩
        · exact Or.inl (e'.trans e)
        · right
          refine ⟨t + 1, by omega, le_rfl, ?_⟩
          have : R.pos (t + 1) W = (R.wst (t + 1) W).1 := rfl
          rw [this, e', e, hstep]
          exact R.nb_ne_home h1 hpos
      · exact Or.inr ⟨t', a, by omega, c⟩
  rcases key f htf le_rfl with e | ⟨t', a, b, c⟩
  · rw [e] at hfin
    exact absurd hfin (by simp [DFin, dc, dstart, finished, hpos])
  · exact ⟨t', a, b, c⟩

/-- **The index of a walker's DFS never goes back.** -/
theorem idx_mono {W : Fin k} {J t t' c c' : ℕ}
    (hJ : DFin R.G (dc R.G R.idf (R.lab W) (R.home R.TD W) J))
    (hb : ∀ i < J, ¬ DFin R.G (dc R.G R.idf (R.lab W) (R.home R.TD W) i))
    (hg : (R.rc t W).sts = .gwalk) (hg' : (R.rc t' W).sts = .gwalk) (htt : t ≤ t')
    (hc : R.wst t W = dc R.G R.idf (R.lab W) (R.home R.TD W) c) (hcJ : c ≤ J)
    (hc' : R.wst t' W = dc R.G R.idf (R.lab W) (R.home R.TD W) c') (hc'J : c' ≤ J) :
    c ≤ c' := by
  have key : ∀ s, t ≤ s → s ≤ t' → ∃ c'', c ≤ c'' ∧ c'' ≤ J ∧
      R.wst s W = dc R.G R.idf (R.lab W) (R.home R.TD W) c'' := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _; exact ⟨c, le_rfl, hcJ, hc⟩
    | succ s hs ih =>
      intro hs'
      obtain ⟨c'', h1, h2, h3⟩ := ih (by omega)
      have g1 := R.gwalk_between hg hg' hs (by omega)
      have g2 := R.gwalk_between hg hg' (by omega) hs'
      rcases (R.walk_cont g1 g2).2 with e | ⟨-, -, hf, e⟩
      · exact ⟨c'', h1, h2, e.trans h3⟩
      · have hlt : c'' < J := by
          rcases Nat.lt_or_ge c'' J with h | h
          · exact h
          · rw [h3, show c'' = J by omega] at hf
            exact absurd hJ hf
        exact ⟨c'' + 1, by omega, hlt, by rw [e, h3, dc_succ]⟩
  obtain ⟨c'', h1, h2, h3⟩ := key t' htt le_rfl
  have := dc_eq hJ hb h2 hc'J (h3.symm.trans hc')
  omega

/-- Advance rounds come in the order of the indices. -/
theorem adv_le {W : Fin k} {J t t' c c' : ℕ}
    (hJf : DFin R.G (dc R.G R.idf (R.lab W) (R.home R.TD W) J))
    (hJb : ∀ i < J, ¬ DFin R.G (dc R.G R.idf (R.lab W) (R.home R.TD W) i))
    (hg : (R.rc t W).sts = .gwalk) (hc : R.wst t W = dc R.G R.idf (R.lab W) (R.home R.TD W) c)
    (hcJ : c ≤ J) (hg' : (R.rc (t' + 1) W).sts = .gwalk)
    (hc' : R.wst (t' + 1) W = dc R.G R.idf (R.lab W) (R.home R.TD W) (c' + 1))
    (hc'J : c' + 1 ≤ J) (hcc : c ≤ c') : t ≤ t' := by
  by_contra h
  have := R.idx_mono hJf hJb hg' hg (by omega) hc' hc'J hc hcJ
  omega

/-! ### The way home -/

theorem lose_idle {t : ℕ} {W : Fin k} (h : (R.rc t W).sts = .lose) (h0 : t % 3 ≠ 0) :
    (R.rc (t + 1) W).sts = .lose ∧ (R.rc (t + 1) W).dd = (R.rc t W).dd := by
  have hr : ¬ (R.rc t W).rd % 3 = 0 := by
    rw [R.rd_eq t W (fun hf => by
      unfold Frozen at hf
      rcases hf with e | e <;> rw [h] at e <;> exact absurd e (by decide))]
    exact h0
  have hs : step (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W, R.rc t W)
      (kobs R.lab (R.pos t) (R.rc t) W) = (R.rc t W, .stay) := by
    simp only [step, h]
    rw [ite_eq_right hr]
  exact ⟨by rw [R.sts_succ, hs]; exact h, by rw [R.dd_succ, hs]⟩

theorem lose0 {t : ℕ} {W : Fin k} (h : (R.rc t W).sts = .lose) (h0 : t % 3 = 0) :
    (R.rc (t + 1) W).sts = .nonc ∨
      ((R.rc (t + 1) W).sts = .lose ∧ mu (R.rc (t + 1) W).dd + 1 = mu (R.rc t W).dd) := by
  have hr : (R.rc t W).rd % 3 = 0 := by
    rw [R.rd_eq t W (fun hf => by
      unfold Frozen at hf
      rcases hf with e | e <;> rw [h] at e <;> exact absurd e (by decide))]
    exact h0
  have hs : step (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W, R.rc t W)
      (kobs R.lab (R.pos t) (R.rc t) W) = loseStep (R.rc t W) := by
    simp only [step, h]
    rw [ite_eq_left hr]
  rw [R.sts_succ, R.dd_succ, hs]
  rcases hrp : retPort (R.rc t W).dd with _ | ⟨d, p⟩
  · left
    simp [loseStep, hrp]
  · right
    have := mu_retPort hrp
    simp only [loseStep, hrp]
    exact ⟨h, this⟩

theorem lose_slot0 {t : ℕ} {W : Fin k} (h : (R.rc t W).sts = .lose) :
    ∃ t0, t ≤ t0 ∧ t0 ≤ t + 2 ∧ t0 % 3 = 0 ∧ (R.rc t0 W).sts = .lose ∧
      (R.rc t0 W).dd = (R.rc t W).dd := by
  by_cases h0 : t % 3 = 0
  · exact ⟨t, le_rfl, by omega, h0, h, rfl⟩
  · obtain ⟨g1, e1⟩ := R.lose_idle h h0
    by_cases h1 : (t + 1) % 3 = 0
    · exact ⟨t + 1, by omega, by omega, h1, g1, e1⟩
    · obtain ⟨g2, e2⟩ := R.lose_idle g1 h1
      exact ⟨t + 2, by omega, le_rfl, by omega, g2, e2.trans e1⟩

/-- **A losing walker is home within `3 N + 3` rounds**, `N` the length of its way home. -/
theorem lose_done {W : Fin k} : ∀ N t, (R.rc t W).sts = .lose → mu (R.rc t W).dd ≤ N →
    ∃ t', t' ≤ t + 3 * N + 3 ∧ (R.rc t' W).sts = .nonc := by
  intro N
  induction N with
  | zero =>
    intro t h hm
    obtain ⟨t0, a, b, c, d, e⟩ := R.lose_slot0 h
    rcases R.lose0 d c with h1 | ⟨-, h2⟩
    · exact ⟨t0 + 1, by omega, h1⟩
    · exfalso
      rw [e] at h2
      omega
  | succ N ih =>
    intro t h hm
    obtain ⟨t0, a, b, c, d, e⟩ := R.lose_slot0 h
    rcases R.lose0 d c with h1 | ⟨h2, h3⟩
    · exact ⟨t0 + 1, by omega, h1⟩
    · rw [e] at h3
      obtain ⟨t', h4, h5⟩ := ih (t0 + 1) h2 (by omega)
      exact ⟨t', by omega, h5⟩

/-- The way home of a losing walker is at most `Bd`. -/
theorem lose_mu {W : Fin k} : ∀ t, (R.rc t W).sts = .lose → mu (R.rc t W).dd ≤ R.Bd
  | 0, h => by
    rw [R.hinit] at h
    exact absurd h (by decide)
  | t + 1, h => by
    have hw' : (step (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W, R.rc t W)
        (kobs R.lab (R.pos t) (R.rc t) W)).1.sts.walk = true := by
      rw [← R.sts_succ, h]
      rfl
    have hl' : (step (R.G.degree (R.pos t W)) (rv R.G (R.pos t W)) (R.lab W, R.rc t W)
        (kobs R.lab (R.pos t) (R.rc t) W)).1.sts = .lose := by
      rw [← R.sts_succ]
      exact h
    rw [R.dd_succ]
    rcases step_walk _ _ _ _ hw' with h1 | ⟨-, hst, -⟩
    · have h1' : (R.rc t W).sts.walk = true := h1
      cases hs : (R.rc t W).sts with
      | gwalk =>
        obtain ⟨m, hm, hmi⟩ := R.on_path t hs
        obtain ⟨J, hJ, hJf, -, -, -⟩ := dfs_run R.G R.idf (R.lab W) R.idf_inj R.hconn
          (R.home R.TD W) (R.idf_home W)
        have hJB : J ≤ R.Bd := hJ
        have hmJ : m ≤ J := by
          by_contra hlt
          exact hmi J (by omega) hJf
        have h2 : mu (R.rc t W).dd ≤ m := by
          have e : (R.rc t W).dd = (R.wst t W).2 := rfl
          rw [e, hm]
          exact mu_dc _ _ _ _ m
        rw [step_gwalk hs] at hl' ⊢
        split_ifs at hl' ⊢
        · exact (walkStep_mu hs hl').trans (le_trans h2 (by omega))
        · exact le_trans h2 (by omega)
      | lose =>
        have ih := lose_mu t hs
        simp only [step, hs] at hl' ⊢
        split_ifs
        · exact (mu_loseStep _).trans ih
        · exact ih
      | _ =>
        rw [hs] at h1'
        exact absurd h1' (by decide)
    · rw [hst] at hl'
      exact absurd hl' (by simp [startWalk])

/-! ### Neighbours of walkers -/

/-- **Walkers' homes are not adjacent**: the owner of a node next to the home of an agent that
walks or leads at some round never walks and never leads. -/
theorem nbr_never {s : ℕ} {W o : Fin k}
    (hW : (R.rc s W).sts.walk = true ∨ (R.rc s W).sts = .lead)
    {q : ℕ} (hq : q < R.G.degree (R.home R.TD W))
    (ho : R.home R.TD o = nb R.G (R.home R.TD W) q) :
    ∀ t, ¬ ((R.rc t o).sts.walk = true ∨ (R.rc t o).sts = .lead) := by
  have hinj := (R.home_bij (t := R.TD) R.dispersed).1
  have side : ∀ {s : ℕ} {W o : Fin k}, ((R.rc s W).sts.walk = true ∨ (R.rc s W).sts = .lead) →
      ∀ q, q < R.G.degree (R.home R.TD W) → R.home R.TD o = nb R.G (R.home R.TD W) q →
      (R.rc s o).sts = .nonc := by
    intro s W o hW q hq ho
    have hni : (R.rc s W).sts ≠ .init := by
      rcases hW with e | e
      · exact ne_init_of_walk e
      · rw [e]; decide
    have hh := R.home_TD hni
    rw [← hh] at hq
    have hbit := R.walk_lead_seen s W hW q hq
    obtain ⟨-, o', hon, hho, -⟩ := R.seen_ok s W hni q hbit
    rw [R.home_TD (ne_init_of_nonc hon), hh, ← ho] at hho
    rw [← hinj hho]
    exact hon
  intro t ht
  have hno := side hW q hq ho
  obtain ⟨hb1, hb2⟩ := IDDFS.nb_back R.G (R.home R.TD W) hq
  rw [← ho] at hb1 hb2
  have hnW := side ht _ hb2 hb1.symm
  rcases le_total s t with h | h
  · have := R.nonc_le h hno
    rcases ht with e | e <;> rw [this] at e <;> exact absurd e (by decide)
  · have := R.nonc_le h hnW
    rcases hW with e | e <;> rw [this] at e <;> exact absurd e (by decide)

/-- **A leader that reads a larger `mx` steps down.** -/
theorem lead_down {t : ℕ} {W W2 : Fin k} (hl : (R.rc t W).sts = .lead) (hne : W2 ≠ W)
    (hp : R.pos t W2 = R.pos t W) (hlt : R.lab W < (R.rc t W2).mx) :
    (R.rc (t + 1) W).sts = .nonc := by
  have hmem : (R.lab W2, R.rc t W2) ∈ kobs R.lab (R.pos t) (R.rc t) W :=
    mem_kobs.2 ⟨W2, hne, hp, rfl⟩
  have h1 : R.lab W < (resident (R.G.degree (R.pos t W)) (kobs R.lab (R.pos t) (R.rc t) W)
      (R.rc t W)).mx := lt_of_lt_of_le hlt ((le_topMx hmem).trans (le_max_right _ _))
  rw [R.sts_succ]
  simp only [step, hl]
  rw [ite_eq_left h1]

/-! ### The top walker's visits, and the others -/

section top2

variable {Ws : Fin k} (htop : ∀ b t, (R.rc t b).sts = .gwalk → R.lab b ≤ R.lab Ws)
include htop

theorem top_ll {t : ℕ} (hl : (R.rc t Ws).sts = .lead) : ∀ s, t ≤ s → (R.rc s Ws).sts = .lead := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact hl
  | succ s _ ih => exact R.top_lead_succ htop ih

theorem top_GL {t1 : ℕ} (hg1 : (R.rc t1 Ws).sts = .gwalk) :
    ∀ t, t1 ≤ t → (R.rc t Ws).sts = .gwalk ∨ (R.rc t Ws).sts = .lead := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact Or.inl hg1
  | succ t _ ih => exact R.top_succ htop ih

/-- From the first slot-0 round after `TC`, the top walker makes one DFS step every three
rounds, until it is the leader. -/
theorem top_claim (hws : ∃ t, t ≤ R.TC ∧ (R.rc t Ws).sts = .gwalk) (N : ℕ) :
    (R.rc (3 * (R.TC / 3 + 1) + 3 * N) Ws).sts = .lead ∨
      ((R.rc (3 * (R.TC / 3 + 1) + 3 * N) Ws).sts = .gwalk ∧ ∃ m, N ≤ m ∧
        R.wst (3 * (R.TC / 3 + 1) + 3 * N) Ws =
          dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) m ∧
        ∀ i, i < m → ¬ DFin R.G (dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) i)) := by
  obtain ⟨t1, ht1, hg1⟩ := hws
  have hTD := R.TD_le_TC
  induction N with
  | zero =>
    rw [show 3 * (R.TC / 3 + 1) + 3 * 0 = 3 * (R.TC / 3 + 1) by omega]
    rcases R.top_GL htop hg1 (3 * (R.TC / 3 + 1)) (by omega) with hg | hl
    · obtain ⟨m, hm, hmi⟩ := R.on_path _ hg
      exact Or.inr ⟨hg, m, Nat.zero_le _, hm, hmi⟩
    · exact Or.inl hl
  | succ N ih =>
    rw [show 3 * (R.TC / 3 + 1) + 3 * (N + 1) = 3 * (R.TC / 3 + 1) + 3 * N + 1 + 1 + 1 by omega]
    obtain ⟨t, ht⟩ : ∃ t, t = 3 * (R.TC / 3 + 1) + 3 * N := ⟨_, rfl⟩
    rw [← ht] at ih ⊢
    have ht0 : t % 3 = 0 := by omega
    have htd : R.TD ≤ t := by omega
    rcases ih with hl | ⟨hg, m, hNm, hm, hmi⟩
    · exact Or.inl (R.top_ll htop hl _ (by omega))
    · have hx : ¬ R.lab Ws < topMx (kobs R.lab (R.pos t) (R.rc t) Ws) :=
        not_lt.2 (R.topMx_le_top htop t Ws)
      by_cases hf : DFin R.G (R.wst t Ws)
      · exact Or.inl (R.top_ll htop (R.walk0_fin hg ht0 hx hf).1 _ (by omega))
      · obtain ⟨g1, -, -, g4⟩ := R.walk0_go hg ht0 hx hf
        have hs1 := g4 htd
        have i1 := R.walk_idle g1 (by omega)
        have i2 := R.walk_idle i1.1 (by omega)
        refine Or.inr ⟨i2.1, m + 1, by omega, ?_, fun i hi => ?_⟩
        · rw [i2.2.1, i1.2.1, hs1, hm, dc_succ]
        · rcases Nat.lt_or_ge i m with hi' | hi'
          · exact hmi i hi'
          · rw [show i = m by omega, ← hm]
            exact hf

/-- Every index of the top walker's DFS is reached by round `TC + 3 + 3 (index + 1)`. -/
theorem adv_lt (hws : ∃ t, t ≤ R.TC ∧ (R.rc t Ws).sts = .gwalk) {J t c : ℕ}
    (hJf : DFin R.G (dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) J))
    (hJb : ∀ i < J, ¬ DFin R.G (dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) i))
    (hg : (R.rc t Ws).sts = .gwalk)
    (hc : R.wst t Ws = dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) c) (hcJ : c ≤ J) :
    t < 3 * (R.TC / 3 + 1) + 3 * (c + 1) := by
  rcases Nat.lt_or_ge t (3 * (R.TC / 3 + 1) + 3 * (c + 1)) with h | hle
  · exact h
  · exfalso
    rcases R.top_claim htop hws (c + 1) with hl | ⟨hg', m, hm1, hm, hmi⟩
    · have a := R.lvl_mono hle Ws
      rw [hl, hg] at a
      exact absurd a (by decide)
    · have hmJ : m ≤ J := by
        by_contra h'
        exact hmi J (by omega) hJf
      have := R.idx_mono hJf hJb hg' hg hle hm hmJ hc hcJ
      omega

/-- From a slot-0 round at index `c`, the top walker takes the step from `c` (it reads an
identity, and moves to index `c + 1`). -/
theorem top_adv_of_hit {J c : ℕ} (hcJ : c < J)
    (hJb : ∀ i < J, ¬ DFin R.G (dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) i)) :
    ∀ N t, R.TD ≤ t + 3 * N → t % 3 = 0 → (R.rc t Ws).sts = .gwalk →
      R.wst t Ws = dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) c →
      ∃ t', t ≤ t' ∧ t' % 3 = 0 ∧ (R.rc t' Ws).sts = .gwalk ∧
        R.wst t' Ws = dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) c ∧
        (∃ y, ident (kobs R.lab (R.pos t') (R.rc t') Ws) (R.rc t' Ws) = some y) ∧
        (R.rc (t' + 1) Ws).sts = .gwalk ∧
        R.wst (t' + 1) Ws = dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) (c + 1) := by
  intro N
  induction N with
  | zero =>
    intro t hT h0 hg hc
    have hx : ¬ R.lab Ws < topMx (kobs R.lab (R.pos t) (R.rc t) Ws) :=
      not_lt.2 (R.topMx_le_top htop t Ws)
    have hf : ¬ DFin R.G (R.wst t Ws) := by rw [hc]; exact hJb c hcJ
    rcases hid : ident (kobs R.lab (R.pos t) (R.rc t) Ws) (R.rc t Ws) with _ | y
    · exact absurd (R.walk0_none hg h0 hid) (by omega)
    · obtain ⟨g1, g2⟩ := R.walk0_some hg h0 hx hf hid
      exact ⟨t, le_rfl, h0, hg, hc, ⟨y, hid⟩, g1, by rw [g2, hc, dc_succ]⟩
  | succ N ih =>
    intro t hT h0 hg hc
    have hx : ¬ R.lab Ws < topMx (kobs R.lab (R.pos t) (R.rc t) Ws) :=
      not_lt.2 (R.topMx_le_top htop t Ws)
    have hf : ¬ DFin R.G (R.wst t Ws) := by rw [hc]; exact hJb c hcJ
    rcases hid : ident (kobs R.lab (R.pos t) (R.rc t) Ws) (R.rc t Ws) with _ | y
    · obtain ⟨g1, e1⟩ := R.walk0_wait hg h0 hx hf hid
      obtain ⟨g2, e2, -⟩ := R.walk_idle g1 (by omega)
      obtain ⟨g3, e3, -⟩ := R.walk_idle g2 (by omega)
      obtain ⟨t', a, rest⟩ := ih (t + 1 + 1 + 1) (by omega) (by omega) g3
        (e3.trans (e2.trans (e1.trans hc)))
      exact ⟨t', by omega, rest⟩
    · obtain ⟨g1, g2⟩ := R.walk0_some hg h0 hx hf hid
      exact ⟨t, le_rfl, h0, hg, hc, ⟨y, hid⟩, g1, by rw [g2, hc, dc_succ]⟩

/-- **Every step of the top walker's DFS is taken in some slot-0 round**, at a node where it
reads an identity. -/
theorem top_adv {t1 J : ℕ} (hg1 : (R.rc t1 Ws).sts = .gwalk)
    (hJb : ∀ i < J, ¬ DFin R.G (dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) i)) :
    ∀ c, c < J → ∃ t, t % 3 = 0 ∧ (R.rc t Ws).sts = .gwalk ∧
        R.wst t Ws = dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) c ∧
        (∃ y, ident (kobs R.lab (R.pos t) (R.rc t) Ws) (R.rc t Ws) = some y) ∧
        (R.rc (t + 1) Ws).sts = .gwalk ∧
        R.wst (t + 1) Ws = dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) (c + 1) := by
  have hits : ∀ c, c ≤ J → ∃ t, t % 3 = 0 ∧ (R.rc t Ws).sts = .gwalk ∧
      R.wst t Ws = dc R.G R.idf (R.lab Ws) (R.home R.TD Ws) c := by
    intro c
    induction c with
    | zero =>
      intro _
      obtain ⟨t0, -, g0, e0⟩ := R.start_of t1 hg1
      obtain ⟨t', -, -, h0, g', e'⟩ := R.to_slot0 g0
      exact ⟨t', h0, g', e'.trans e0⟩
    | succ c ih =>
      intro hc
      obtain ⟨t, h0, g, e⟩ := ih (by omega)
      obtain ⟨t', -, -, -, -, -, g1, e1⟩ := R.top_adv_of_hit htop (show c < J by omega) hJb
        R.TD t (by omega) h0 g e
      obtain ⟨t'', -, -, h0'', g'', e''⟩ := R.to_slot0 g1
      exact ⟨t'', h0'', g'', e''.trans e1⟩
  intro c hc
  obtain ⟨t, h0, g, e⟩ := hits c hc.le
  obtain ⟨t', -, rest⟩ := R.top_adv_of_hit htop hc hJb R.TD t (by omega) h0 g e
  exact ⟨t', rest⟩

/-- **The top walker's window at a node**: it reads at `v` in a slot-0 round `T` by
`TC + 3 + 3 Bd`, and at every neighbour of `v` in a slot-0 round `≤ T`, each time reading an
identity. -/
theorem top_window (hws : ∃ t, t ≤ R.TC ∧ (R.rc t Ws).sts = .gwalk) {v : Fin n}
    (hv : v ≠ R.home R.TD Ws) :
    ∃ T, T ≤ R.TC + 3 + 3 * R.Bd ∧ T % 3 = 0 ∧ (R.rc T Ws).sts = .gwalk ∧ R.pos T Ws = v ∧
      (∃ y, ident (kobs R.lab (R.pos T) (R.rc T) Ws) (R.rc T Ws) = some y) ∧
      ∀ q, q < R.G.degree v → ∃ r, r ≤ T ∧ r % 3 = 0 ∧ (R.rc r Ws).sts = .gwalk ∧
        R.pos r Ws = nb R.G v q ∧
        ∃ y, ident (kobs R.lab (R.pos r) (R.rc r) Ws) (R.rc r Ws) = some y := by
  obtain ⟨t1, ht1, hg1⟩ := hws
  obtain ⟨J, hJ, hJf, hJh, hJb, hwin⟩ := dfs_run R.G R.idf (R.lab Ws) R.idf_inj R.hconn
    (R.home R.TD Ws) (R.idf_home Ws)
  have hJB : J ≤ R.Bd := hJ
  obtain ⟨a0, a1, -, h1J, -, ha1, hnb⟩ := hwin v
  have ha1J : a1 < J := lt_of_le_of_ne h1J (fun e => hv (by rw [← ha1, e, hJh]))
  obtain ⟨T, hT0, hTg, hTc, hTid, hTg', hTc'⟩ := R.top_adv htop hg1 hJb a1 ha1J
  have hTlt := R.adv_lt htop ⟨t1, ht1, hg1⟩ hJf hJb hTg hTc h1J
  refine ⟨T, by omega, hT0, hTg, ?_, hTid, ?_⟩
  · show (R.wst T Ws).1 = v
    rw [hTc, ha1]
  · intro q hq
    obtain ⟨c, -, hc1, hcv⟩ := hnb q hq
    obtain ⟨r, hr0, hrg, hrc, hrid, -, -⟩ := R.top_adv htop hg1 hJb c (by omega)
    refine ⟨r, R.adv_le hJf hJb hrg hrc (by omega) hTg' hTc' (by omega) hc1, hr0, hrg, ?_, hrid⟩
    show (R.wst r Ws).1 = nb R.G v q
    rw [hrc, hcv]

omit htop in
/-- **What the top walker leaves behind**: once it has read at a node in slot 0, with an owner
that never walks, every later reader there in slot 0 (other than the owner) reads at least its
label. -/
theorem mem_top {r : ℕ} {o : Fin k} (hr0 : r % 3 = 0) (hg : (R.rc r Ws).sts = .gwalk)
    {y : ℕ} (hid : ident (kobs R.lab (R.pos r) (R.rc r) Ws) (R.rc r Ws) = some y)
    (ho : R.home R.TD o = R.pos r Ws)
    (hnw : ∀ t, ¬ ((R.rc t o).sts.walk = true ∨ (R.rc t o).sts = .lead)) :
    ∀ t W, r ≤ t → t % 3 = 0 → W ≠ o → W ≠ Ws → R.pos t W = R.pos r Ws →
      R.lab Ws ≤ topMx (kobs R.lab (R.pos t) (R.rc t) W) := by
  have hinj := (R.home_bij (t := R.TD) R.dispersed).1
  obtain ⟨u, hu, hhu, -⟩ := R.ident_lab (Or.inr hg) hid
  have huo : u = o := hinj ((R.home_TD hu).symm.trans (hhu.trans ho.symm))
  rw [huo] at hu
  have hoWs : o ≠ Ws := fun e => hnw r (Or.inl (by rw [e, hg]; rfl))
  have hnw' : ∀ t, (R.rc t o).sts.walk = false := fun t => by
    cases h : (R.rc t o).sts.walk
    · rfl
    · exact absurd (Or.inl h) (hnw t)
  have hnl : ∀ t, (R.rc t o).sts ≠ .lead := fun t e => hnw t (Or.inr e)
  have hhome : ∀ t, r ≤ t → t % 3 ≠ 2 → R.pos t o = R.pos r Ws := by
    intro t ht hsl
    have hni := R.ne_init_le hu t ht
    have hh := home_of_nw hni (hnw' t)
    rw [← R.home_eq_pos (walk_of_home hh) (R.home_away_false hh hsl), R.home_TD hni, ho]
  have hmx : ∀ t, r + 1 ≤ t → R.lab Ws ≤ (R.rc t o).mx := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [R.mx_succ]
      have hmem : (R.lab Ws, R.rc r Ws) ∈ kobs R.lab (R.pos r) (R.rc r) o :=
        mem_kobs.2 ⟨Ws, hoWs.symm, (hhome r le_rfl (by omega)).symm, rfl⟩
      have hs : (R.rc r o).sts = .nonc ∨ ((R.rc r o).sts.cand = true ∧ (R.rc r o).away = false ∧
          (R.rc r o).rd % 3 = 0) := by
        cases hst : (R.rc r o).sts with
        | nonc => exact Or.inl rfl
        | init => exact absurd hst hu
        | lead => exact absurd hst (hnl r)
        | gwalk =>
          have := hnw' r
          rw [hst] at this
          exact absurd this (by decide)
        | lose =>
          have := hnw' r
          rw [hst] at this
          exact absurd this (by decide)
        | survey =>
          right
          refine ⟨rfl, R.home_away_false (by rw [hst]; rfl) (by omega), ?_⟩
          rw [R.rd_eq r o (fun hf => by
            unfold Frozen at hf
            rcases hf with e | e <;> rw [hst] at e <;> exact absurd e (by decide))]
          exact hr0
        | sched =>
          right
          refine ⟨rfl, R.home_away_false (by rw [hst]; rfl) (by omega), ?_⟩
          rw [R.rd_eq r o (fun hf => by
            unfold Frozen at hf
            rcases hf with e | e <;> rw [hst] at e <;> exact absurd e (by decide))]
          exact hr0
      have hw : (step (R.G.degree (R.pos r o)) (rv R.G (R.pos r o)) (R.lab o, R.rc r o)
          (kobs R.lab (R.pos r) (R.rc r) o)).1.sts.walk = false := by
        rw [← R.sts_succ]
        exact hnw' (r + 1)
      exact (le_of_eq (R.mx_walk r hg).symm).trans ((le_topMx hmem).trans (step_top hs hw))
    | succ t ht ih =>
      rw [R.mx_succ]
      have hw : (step (R.G.degree (R.pos t o)) (rv R.G (R.pos t o)) (R.lab o, R.rc t o)
          (kobs R.lab (R.pos t) (R.rc t) o)).1.sts.walk = false := by
        rw [← R.sts_succ]
        exact hnw' (t + 1)
      exact ih.trans (step_mx_ge (hnw' t) (hnl t) hw)
  intro t W ht ht0 hWo hWs hp
  by_cases e : t = r
  · rw [e] at hp ⊢
    have hmem : (R.lab Ws, R.rc r Ws) ∈ kobs R.lab (R.pos r) (R.rc r) W :=
      mem_kobs.2 ⟨Ws, hWs.symm, hp.symm, rfl⟩
    exact (le_of_eq (R.mx_walk r hg).symm).trans (le_topMx hmem)
  · have hmem : (R.lab o, R.rc t o) ∈ kobs R.lab (R.pos t) (R.rc t) W :=
      mem_kobs.2 ⟨o, hWo.symm, (hhome t ht (by omega)).trans hp.symm, rfl⟩
    exact (hmx t (by omega)).trans (le_topMx hmem)

/-- **A walker that is not on its home after the top walker's visit there never leads**
(Lemma 12 as changed): its way back home passes a neighbour of its home that the top walker
has already marked, and it loses there. -/
theorem no_lead {W : Fin k} (hne : W ≠ Ws) {T t1 : ℕ}
    (hwin : ∀ q, q < R.G.degree (R.home R.TD W) → ∃ r, r ≤ T ∧ r % 3 = 0 ∧
        (R.rc r Ws).sts = .gwalk ∧ R.pos r Ws = nb R.G (R.home R.TD W) q ∧
        ∃ y, ident (kobs R.lab (R.pos r) (R.rc r) Ws) (R.rc r Ws) = some y)
    (hT : T ≤ t1) (h1 : (R.rc t1 W).sts = .gwalk)
    (hst : R.wst t1 W = dc R.G R.idf (R.lab W) (R.home R.TD W) 0 ∨
      R.pos t1 W ≠ R.home R.TD W) :
    ∀ L, t1 < L → (R.rc L W).sts ≠ .lead := by
  intro L hL hl
  have hlab : R.lab W < R.lab Ws := lt_of_le_of_ne (htop W t1 h1) (fun e => hne (R.hlab e))
  obtain ⟨f, hf1, -, hfg, hfl⟩ := R.lead_from h1 L hl
  obtain ⟨hfin, hfh, -⟩ := R.decl hfg hfl
  have haway : ∃ t, t1 ≤ t ∧ t ≤ f ∧ R.pos t W ≠ R.home R.TD W := by
    rcases hst with e | e
    · exact R.first_away (R.deg_pos hne.symm) h1 hfg hf1 e hfin
    · exact ⟨t1, le_rfl, hf1, e⟩
  have hlast : ∀ d t, t + d = f → R.pos t W ≠ R.home R.TD W →
      ∃ g, t ≤ g ∧ g < f ∧ R.pos g W ≠ R.home R.TD W ∧ R.pos (g + 1) W = R.home R.TD W := by
    intro d
    induction d with
    | zero =>
      intro t ht hp
      rw [show t = f by omega] at hp
      exact absurd hfh hp
    | succ d ih =>
      intro t ht hp
      by_cases hp' : R.pos (t + 1) W = R.home R.TD W
      · exact ⟨t, le_rfl, by omega, hp, hp'⟩
      · obtain ⟨g, a, b, c, e⟩ := ih (t + 1) (by omega) hp'
        exact ⟨g, by omega, b, c, e⟩
  obtain ⟨t, ht1, htf, hp⟩ := haway
  obtain ⟨g, hgt, hgf, hgp, hgp'⟩ := hlast (f - t) t (by omega) hp
  have gg := R.gwalk_between h1 hfg (show t1 ≤ g by omega) (show g ≤ f by omega)
  have gg' := R.gwalk_between h1 hfg (show t1 ≤ g + 1 by omega) (show g + 1 ≤ f by omega)
  rcases (R.walk_cont gg gg').2 with e | ⟨hg0, hx, -, e⟩
  · exact hgp (by rw [show R.pos g W = (R.wst g W).1 from rfl, ← e]; exact hgp')
  · have hvp : VPorts R.G (R.pos g W) (R.rc g W).dd := R.vports g W (Or.inr (by rw [gg]; rfl))
    have hport := (rule_vports R.G (R.pos g W) (R.lab W) (R.rc g W).dd
      (idO (R.idf (R.pos g W))) hvp).2
    have hmove : R.pos (g + 1) W = mv R.G (R.pos g W)
        (dRule R.G R.idf (R.lab W) (R.pos g W) (R.rc g W).dd).2 := by
      rw [show R.pos (g + 1) W = (R.wst (g + 1) W).1 from rfl, e]
      rfl
    cases hact : (dRule R.G R.idf (R.lab W) (R.pos g W) (R.rc g W).dd).2 with
    | leave p =>
      have hplt : p < R.G.degree (R.pos g W) := hport p hact
      have hnb : nb R.G (R.pos g W) p = R.home R.TD W := by
        rw [hmove, hact] at hgp'
        exact hgp'
      obtain ⟨hb1, hb2⟩ := IDDFS.nb_back R.G (R.pos g W) hplt
      rw [hnb] at hb1 hb2
      obtain ⟨r, hrT, hr0, hrg, hrp, y, hrid⟩ := hwin _ hb2
      have hrn : R.pos r Ws = R.pos g W := hrp.trans hb1
      obtain ⟨o, ho⟩ := R.home_TD_surj (R.pos g W)
      have hnw := R.nbr_never (Or.inl (by rw [h1]; rfl)) hb2 (ho.trans hb1.symm)
      have hoW : W ≠ o := fun e' => hgp (by rw [← ho, ← e'])
      have hmem := R.mem_top hr0 hrg hrid (ho.trans hrn.symm) hnw g W (by omega) hg0
        hoW hne hrn.symm
      exact hx (lt_of_lt_of_le hlab hmem)
    | _ =>
      rw [hmove, hact] at hgp'
      exact hgp hgp'

/-- **Every other agent is a non-candidate by `TC + 12 + 9 Bd`** (I4 uniqueness, I5). -/
theorem other_nonc (hws : ∃ t, t ≤ R.TC ∧ (R.rc t Ws).sts = .gwalk) {W : Fin k}
    (hne : W ≠ Ws) : ∃ t, t ≤ R.TC + 12 + 9 * R.Bd ∧ (R.rc t W).sts = .nonc := by
  have hinj := (R.home_bij (t := R.TD) R.dispersed).1
  have hv : R.home R.TD W ≠ R.home R.TD Ws := fun e => hne (hinj e)
  obtain ⟨T, hTb, hT0, hTg, hTp, ⟨y, hTid⟩, hwin⟩ := R.top_window htop hws hv
  obtain ⟨u, hu, hhu, -⟩ := R.ident_lab (Or.inr hTg) hTid
  have huW : u = W := hinj ((R.home_TD hu).symm.trans (hhu.trans hTp))
  rw [huW] at hu
  have hlab : ∀ t, (R.rc t W).sts = .gwalk → R.lab W < R.lab Ws :=
    fun t h => lt_of_le_of_ne (htop W t h) (fun e => hne (R.hlab e))
  have hTC := R.TD_le_TC
  have hlose : ∀ t, t ≤ R.TC + 6 + 6 * R.Bd → (R.rc t W).sts = .lose →
      ∃ t', t' ≤ R.TC + 12 + 9 * R.Bd ∧ (R.rc t' W).sts = .nonc := by
    intro t ht h
    obtain ⟨t', h1, h2⟩ := R.lose_done R.Bd t h (R.lose_mu t h)
    exact ⟨t', by omega, h2⟩
  have hscen : ∀ t1, T ≤ t1 → t1 ≤ R.TC + 3 + 3 * R.Bd → (R.rc t1 W).sts = .gwalk →
      (R.wst t1 W = dc R.G R.idf (R.lab W) (R.home R.TD W) 0 ∨
        R.pos t1 W ≠ R.home R.TD W) →
      ∃ t', t' ≤ R.TC + 12 + 9 * R.Bd ∧ (R.rc t' W).sts = .nonc := by
    intro t1 hT1 ht1 h1 hst
    have hnl := R.no_lead htop hne hwin hT1 h1 hst
    obtain ⟨J, hJ, hJf, -, -, -⟩ := dfs_run R.G R.idf (R.lab W) R.idf_inj R.hconn
      (R.home R.TD W) (R.idf_home W)
    have hJB : J ≤ R.Bd := hJ
    obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M, t1 ≤ M ∧ R.TC ≤ M ∧ M ≤ R.TC + 3 + 3 * R.Bd := by
      rcases le_total t1 R.TC with h | h
      · exact ⟨R.TC, h, le_rfl, by omega⟩
      · exact ⟨t1, le_rfl, h, ht1⟩
    have hst3 : ∀ t, t1 ≤ t → (R.rc t W).sts = .gwalk ∨ (R.rc t W).sts = .lose ∨
        (R.rc t W).sts = .nonc := by
      intro t ht
      rcases R.after_walk h1 ht with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · rcases Nat.eq_or_lt_of_le ht with e' | e'
        · rw [← e', h1] at e
          exact absurd e (by decide)
        · exact absurd e (hnl t e')
      · exact Or.inr (Or.inr e)
    have hln : ∀ s s', s ≤ s' → t1 ≤ s → ((R.rc s W).sts = .lose ∨ (R.rc s W).sts = .nonc) →
        (R.rc s' W).sts = .lose ∨ (R.rc s' W).sts = .nonc := by
      intro s s' hss hs h
      rcases hst3 s' (by omega) with e | e | e
      · exfalso
        have a := R.lvl_mono hss W
        rcases h with h | h <;> rw [h, e] at a <;> exact absurd a (by decide)
      · exact Or.inl e
      · exact Or.inr e
    have claim : ∀ N, (R.rc (3 * (M / 3 + 1) + 3 * N) W).sts = .lose ∨
        (R.rc (3 * (M / 3 + 1) + 3 * N) W).sts = .nonc ∨
        ((R.rc (3 * (M / 3 + 1) + 3 * N) W).sts = .gwalk ∧ ∃ m, N ≤ m ∧ m ≤ J ∧
          R.wst (3 * (M / 3 + 1) + 3 * N) W = dc R.G R.idf (R.lab W) (R.home R.TD W) m) := by
      intro N
      induction N with
      | zero =>
        rw [show 3 * (M / 3 + 1) + 3 * 0 = 3 * (M / 3 + 1) by omega]
        rcases hst3 (3 * (M / 3 + 1)) (by omega) with e | e | e
        · obtain ⟨m, hm, hmi⟩ := R.on_path _ e
          have hmJ : m ≤ J := by
            by_contra h'
            exact hmi J (by omega) hJf
          exact Or.inr (Or.inr ⟨e, m, Nat.zero_le _, hmJ, hm⟩)
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      | succ N ih =>
        rw [show 3 * (M / 3 + 1) + 3 * (N + 1) = 3 * (M / 3 + 1) + 3 * N + 1 + 1 + 1 by omega]
        obtain ⟨t, ht⟩ : ∃ t, t = 3 * (M / 3 + 1) + 3 * N := ⟨_, rfl⟩
        rw [← ht] at ih ⊢
        have ht0 : t % 3 = 0 := by omega
        have htd : R.TD ≤ t := by omega
        rcases ih with hl | hn | ⟨hg, m, hNm, hmJ, hm⟩
        · rcases hln t (t + 1 + 1 + 1) (by omega) (by omega) (Or.inl hl) with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        · rcases hln t (t + 1 + 1 + 1) (by omega) (by omega) (Or.inr hn) with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        · by_cases hx : R.lab W < topMx (kobs R.lab (R.pos t) (R.rc t) W)
          · rcases hln (t + 1) (t + 1 + 1 + 1) (by omega) (by omega)
              (R.walk0_lose hg ht0 hx) with e | e
            · exact Or.inl e
            · exact Or.inr (Or.inl e)
          · by_cases hf : DFin R.G (R.wst t W)
            · exact absurd (R.walk0_fin hg ht0 hx hf).1 (hnl (t + 1) (by omega))
            · obtain ⟨g1, -, -, g4⟩ := R.walk0_go hg ht0 hx hf
              have hs1 := g4 htd
              have i1 := R.walk_idle g1 (by omega)
              have i2 := R.walk_idle i1.1 (by omega)
              have hmlt : m < J := by
                rcases Nat.lt_or_ge m J with h' | h'
                · exact h'
                · rw [hm, show m = J by omega] at hf
                  exact absurd hJf hf
              refine Or.inr (Or.inr ⟨i2.1, m + 1, by omega, hmlt, ?_⟩)
              rw [i2.2.1, i1.2.1, hs1, hm, dc_succ]
    rcases claim (J + 1) with e | e | ⟨-, m, hm1, hm2, -⟩
    · obtain ⟨t', h1', h2'⟩ := R.lose_done R.Bd _ e (R.lose_mu _ e)
      exact ⟨t', by omega, h2'⟩
    · exact ⟨_, by omega, e⟩
    · exfalso
      omega
  cases hs : (R.rc T W).sts with
  | init => exact absurd hs hu
  | nonc => exact ⟨T, by omega, hs⟩
  | lose => exact hlose T (by omega) hs
  | lead =>
    obtain ⟨t', -, hg'⟩ := R.ever_gwalk T (Or.inr hs)
    refine ⟨T + 1, by omega, R.lead_down hs hne.symm (hTp.trans (R.lead_home T hs).symm) ?_⟩
    rw [R.mx_walk T hTg]
    exact hlab t' hg'
  | gwalk =>
    by_cases hp : R.pos T W = R.home R.TD W
    · have hmem : (R.lab Ws, R.rc T Ws) ∈ kobs R.lab (R.pos T) (R.rc T) W :=
        mem_kobs.2 ⟨Ws, hne.symm, hTp.trans hp.symm, rfl⟩
      have hx : R.lab W < topMx (kobs R.lab (R.pos T) (R.rc T) W) :=
        lt_of_lt_of_le (hlab T hs) ((le_of_eq (R.mx_walk T hTg).symm).trans (le_topMx hmem))
      rcases R.walk0_lose hs hT0 hx with e | e
      · exact hlose (T + 1) (by omega) e
      · exact ⟨T + 1, by omega, e⟩
    · exact hscen T le_rfl (by omega) hs (Or.inr hp)
  | survey | sched =>
    rcases Nat.lt_or_ge T R.TC with hlt | hge
    · rcases R.after_cand (le_refl R.TC) W with e | e | e
      · exact ⟨R.TC, by omega, e⟩
      all_goals
        obtain ⟨t', ht', hg'⟩ := R.ever_gwalk R.TC (by first | exact Or.inl e | exact Or.inr e)
        have hTt' : T < t' := by
          by_contra h'
          have a := R.lvl_mono (show t' ≤ T by omega) W
          rw [hg', hs] at a
          exact absurd a (by decide)
        obtain ⟨t0, ht0, hg0, he0⟩ := R.start_of t' hg'
        have hTt0 : T < t0 := by
          by_contra h'
          have := R.gwalk_between hg0 hg' (show t0 ≤ T by omega) (show T ≤ t' by omega)
          rw [hs] at this
          exact absurd this (by decide)
        exact hscen t0 (by omega) (by omega) hg0 (Or.inl he0)
    · have hc := R.no_cand_le hge W
      rw [hs] at hc
      exact absurd hc (by decide)

end top2

/-- **The global walk elects one leader** (I4, I5): the top walker is the leader, and every
other agent a non-candidate, from round `TC + 12 + 9 Bd` on, with `Bd = 2 (∑ (deg + 1) + 1)`,
that is `TC + O(m)`. -/
theorem walk_elect (a0 : Fin k) : ∃ Ws : Fin k, ∃ TE, TE ≤ R.TC + 12 + 9 * R.Bd ∧
    ∀ t, TE ≤ t → (R.rc t Ws).sts = .lead ∧ ∀ W, W ≠ Ws → (R.rc t W).sts = .nonc := by
  obtain ⟨Ws, hws, htop⟩ := R.top_exists a0
  obtain ⟨TL, hTL, hl⟩ := R.top_lead htop hws
  have hB : R.Bd = 2 * (∑ v, (R.G.degree v + 1) + 1) := rfl
  refine ⟨Ws, R.TC + 12 + 9 * R.Bd, le_rfl, fun t ht => ⟨hl t (by omega), fun W hW => ?_⟩⟩
  obtain ⟨t', ht', hn⟩ := R.other_nonc htop hws hW
  exact R.nonc_le (by omega) hn

end KRun

end MobilityMatters.Survey.LeaderElectionAgents.K24
