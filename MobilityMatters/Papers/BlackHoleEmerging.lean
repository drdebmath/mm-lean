module

public import MobilityMatters.Papers.BlackHoleSyncModel

@[expose] public section

/-!
# An eventually-emerging black hole, synchronous agents [Bonnet2026Searching]

## The model (§2 of the paper)

The synchronous rounds of `BlackHoleSyncModel` (views with `mates`, whiteboards, the actions
`wait`, `go p`, `stop out`), except that the black hole is not there from the start: it
**appears** at the node `u` at the time `t₀`.  "Agents in node `u` at time `t − 1` that do not
leave `u`, or those arriving on `u` at time `t′ ≥ t`, are killed": in the round from the time `t`
to `t + 1`, an agent that acts (status `here`) dies iff its node at time `t + 1` is `u` and
`t + 1 ≥ t₀` (whether it arrives, waits or stops there).  Dead and terminated agents never
change (a terminated agent is not killed by a black hole appearing later on its node).
"The home base is safe at time `0`": the black hole may appear on `h` only at a time `t₀ ≥ 1`.

* `pmove`: the move of an agent ignoring the black hole; `eround N B P c`: one round with the
  black hole `B : Option V` (`none`: no black hole in this round);
* `brun N H h P`: the execution where `H t` is the black hole of the round that ends at time
  `t`; `erun N u t₀ h P` (`H t = some u` iff `t₀ ≤ t`) and `nrun N h P` (no black hole);
* `erun_zero`: for `t₀ = 0` and `u ≠ h`, `erun` is the execution `srun` with an initial black
  hole;
* `ESolves G h P k`: for every node `u` and every time `t₀` (`t₀ ≥ 1` if `u = h`), some round
  of `erun` is `SSolved`: some agent is alive and every agent alive has terminated with an
  output leading to `u` (explicit termination; it implies the paper's three conditions).
  `ESolvesSafe`: the same with a safe home base (`u ≠ h`), a weaker requirement.

## Results

* `two_agents_fail_emerging_safe`: on the oriented ring of `n ≥ 4` nodes, with home base `0`,
  no protocol with two agents solves the problem, **even with a safe home base**;
  `two_agents_fail_emerging` (the paper's Theorem 1 for `n ≥ 5`, explicit termination).
* `emerging_solver_triangle`: four agents solve the problem on the triangle (non-vacuity).
-/

namespace MobilityMatters.Papers.BlackHoleEmerging

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleSyncModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [DecidableEq V] {S W : Type*} {D k : ℕ}

/-! ## The semantics -/

/-- The effect of an action at the node `x` entered through `e`, ignoring the black hole. -/
def afterN (N : Net V D) (x : V) (e : Option (Fin D)) : Action D → V × Option (Fin D) × SStatus D
  | .wait => (x, e, .here)
  | .go p => if p.val < N.degree x then (N.nbr x p, some (N.rev x p), .here) else (x, e, .here)
  | .stop out => (x, e, .done out)

/-- The move of an agent in a round, ignoring the black hole. -/
def pmove (N : Net V D) (P : SProtocol S W D) (c : SConfig V S W D k) (i : Fin k) :
    V × Option (Fin D) × SStatus D :=
  if c.status i = .here then afterN N (c.pos i) (c.entry i) (res N P c i).2.2
  else (c.pos i, c.entry i, c.status i)

/-- One synchronous round with the black hole `B` (`none`: no black hole in this round): an
agent that acts dies iff its node after the round is the black hole. -/
def eround (N : Net V D) (B : Option V) (P : SProtocol S W D) (c : SConfig V S W D k) :
    SConfig V S W D k where
  pos := fun i => (pmove N P c i).1
  entry := fun i => (pmove N P c i).2.1
  status := fun i =>
    if c.status i = .here ∧ B = some (pmove N P c i).1 then .dead else (pmove N P c i).2.2
  state := fun i => if c.status i = .here then (res N P c i).1 else c.state i
  board := fun x =>
    match (writers c x).getLast? with
    | none => c.board x
    | some i => (res N P c i).2.1

/-- The execution where `H t` is the black hole of the round that ends at the time `t`. -/
def brun (N : Net V D) (H : ℕ → Option V) (h : V) (P : SProtocol S W D) :
    ℕ → SConfig V S W D k
  | 0 => init P h
  | t + 1 => eround N (H (t + 1)) P (brun N H h P t)

/-- The black hole appearing at `u` at the time `t₀`. -/
def hole (u : V) (t₀ t : ℕ) : Option V := if t₀ ≤ t then some u else none

/-- The execution where the black hole appears at the node `u` at the time `t₀`. -/
def erun (N : Net V D) (u : V) (t₀ : ℕ) (h : V) (P : SProtocol S W D) : ℕ → SConfig V S W D k :=
  brun N (hole u t₀) h P

/-- The execution with no black hole. -/
def nrun (N : Net V D) (h : V) (P : SProtocol S W D) : ℕ → SConfig V S W D k :=
  brun N (fun _ => none) h P

/-- **The problem**: for every node `u` and every time `t₀` (`t₀ ≥ 1` if `u` is the home base),
some round of the execution is solved (some agent alive; every agent alive has terminated with
an output leading to `u`). -/
def ESolves (G : PortGraph V D) (h : V) (P : SProtocol S W D) (k : ℕ) : Prop :=
  0 < k ∧ ∀ u t₀, (u = h → 1 ≤ t₀) → ∃ T, SSolved (net G) u (erun (k := k) (net G) u t₀ h P T)

/-- The problem with a safe home base: the black hole never appears at `h`. -/
def ESolvesSafe (G : PortGraph V D) (h : V) (P : SProtocol S W D) (k : ℕ) : Prop :=
  0 < k ∧ ∀ u t₀, u ≠ h → ∃ T, SSolved (net G) u (erun (k := k) (net G) u t₀ h P T)

lemma ESolves.safe {G : PortGraph V D} {h : V} {P : SProtocol S W D} {k : ℕ}
    (hP : ESolves G h P k) : ESolvesSafe G h P k :=
  ⟨hP.1, fun u t₀ hu => hP.2 u t₀ (fun h' => absurd h' hu)⟩

/-! ## Basic facts -/

section Basic

variable (N : Net V D) (P : SProtocol S W D)

lemma pmove_not_here (c : SConfig V S W D k) (i : Fin k) (hi : c.status i ≠ .here) :
    pmove N P c i = (c.pos i, c.entry i, c.status i) := by
  simp [pmove, hi]

lemma eround_not_here (B : Option V) (c : SConfig V S W D k) (i : Fin k)
    (hi : c.status i ≠ .here) :
    (eround N B P c).status i = c.status i ∧ (eround N B P c).pos i = c.pos i := by
  simp [eround, pmove, hi]

lemma eround_here (B : Option V) (c : SConfig V S W D k) (i : Fin k) (hi : c.status i = .here) :
    (eround N B P c).status i =
      (if B = some (pmove N P c i).1 then .dead else (pmove N P c i).2.2) := by
  simp [eround, hi]

lemma eround_dead (B : Option V) (c : SConfig V S W D k) (i : Fin k)
    (hi : c.status i = .dead) : (eround N B P c).status i = .dead := by
  rw [(eround_not_here N P B c i (by rw [hi]; simp)).1, hi]

lemma eround_kill (u : V) (c : SConfig V S W D k) (i : Fin k) (hi : c.status i = .here)
    (hp : (pmove N P c i).1 = u) : (eround N (some u) P c).status i = .dead := by
  rw [eround_here N P _ c i hi, hp]; simp

/-- An agent that acts again after the round acted before it. -/
lemma here_of_eround (B : Option V) (c : SConfig V S W D k) (i : Fin k)
    (hi : (eround N B P c).status i = .here) : c.status i = .here := by
  by_contra h
  rw [(eround_not_here N P B c i h).1] at hi
  exact h hi

/-- The status after a round ignoring the black hole is `here` or `done`. -/
lemma afterN_status (x : V) (e : Option (Fin D)) (a : Action D) :
    (afterN N x e a).2.2 ≠ .dead := by
  cases a with
  | wait => simp [afterN]
  | go p => simp only [afterN]; split_ifs <;> simp
  | stop out => simp [afterN]

/-- A move either stays or follows a valid port. -/
lemma afterN_pos (x : V) (e : Option (Fin D)) (a : Action D) :
    (afterN N x e a).1 = x ∨ ∃ p : Fin D, p.val < N.degree x ∧ (afterN N x e a).1 = N.nbr x p := by
  cases a with
  | wait => simp [afterN]
  | go p => simp only [afterN]; split_ifs with hp
            · exact Or.inr ⟨p, hp, rfl⟩
            · exact Or.inl rfl
  | stop out => simp [afterN]

variable (H : ℕ → Option V) (h : V)

lemma brun_succ (t : ℕ) :
    brun (k := k) N H h P (t + 1) = eround N (H (t + 1)) P (brun N H h P t) := rfl

lemma brun_dead_stable {t t' : ℕ} (htt : t ≤ t') (i : Fin k)
    (hd : (brun (k := k) N H h P t).status i = .dead) :
    (brun (k := k) N H h P t').status i = .dead := by
  induction t', htt using Nat.le_induction with
  | base => exact hd
  | succ t' _ ih => exact eround_dead N P _ _ i ih

lemma brun_not_here_stable {t t' : ℕ} (htt : t ≤ t') (i : Fin k)
    (hd : (brun (k := k) N H h P t).status i ≠ .here) :
    (brun (k := k) N H h P t').status i = (brun (k := k) N H h P t).status i ∧
      (brun (k := k) N H h P t').pos i = (brun (k := k) N H h P t).pos i := by
  induction t', htt using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t' _ ih =>
    have hne : (brun (k := k) N H h P t').status i ≠ .here := by rw [ih.1]; exact hd
    obtain ⟨h1, h2⟩ := eround_not_here N P (H (t' + 1)) _ i hne
    exact ⟨h1.trans ih.1, h2.trans ih.2⟩

lemma brun_here_of_le {t t' : ℕ} (htt : t ≤ t') (i : Fin k)
    (hd : (brun (k := k) N H h P t').status i = .here) :
    (brun (k := k) N H h P t).status i = .here := by
  by_contra hc
  rw [(brun_not_here_stable N P H h htt i hc).1] at hd
  exact hc hd

/-- A solved configuration stays solved: no agent acts any more. -/
lemma brun_solved_stable (b : V) {t t' : ℕ} (htt : t ≤ t')
    (hs : SSolved N b (brun (k := k) N H h P t)) : SSolved N b (brun (k := k) N H h P t') := by
  have hnh : ∀ i, (brun (k := k) N H h P t).status i ≠ .here := by
    intro i hi
    obtain ⟨o, ho, -⟩ := hs.2 i (by rw [hi]; simp)
    rw [hi] at ho; cases ho
  obtain ⟨⟨i, hi⟩, hall⟩ := hs
  refine ⟨⟨i, ?_⟩, fun j hj => ?_⟩
  · rw [(brun_not_here_stable N P H h htt i (hnh i)).1]; exact hi
  · obtain ⟨h1, h2⟩ := brun_not_here_stable N P H h htt j (hnh j)
    rw [h1] at hj ⊢
    rw [h2]
    exact hall j hj

/-- Two black hole schedules give the same execution up to `T` when no agent that acts moves
to the black hole of either schedule before `T`. -/
lemma brun_congr (H' : ℕ → Option V) (T : ℕ)
    (hc : ∀ t < T, ∀ i, (brun (k := k) N H h P t).status i = .here →
      H (t + 1) ≠ some (pmove N P (brun (k := k) N H h P t) i).1 ∧
      H' (t + 1) ≠ some (pmove N P (brun (k := k) N H h P t) i).1) :
    ∀ t ≤ T, brun (k := k) N H h P t = brun (k := k) N H' h P t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [brun_succ, brun_succ, ← ih (by omega)]
    have hst : ∀ i, (eround N (H (t + 1)) P (brun (k := k) N H h P t)).status i =
        (eround N (H' (t + 1)) P (brun (k := k) N H h P t)).status i := by
      intro i
      by_cases hi : (brun (k := k) N H h P t).status i = .here
      · have := hc t (by omega) i hi
        simp [eround, hi, this.1, this.2]
      · simp [eround, hi]
    simp only [eround] at hst ⊢
    congr 1
    funext i; exact hst i

/-- Before the black hole appears, the execution is the one with no black hole. -/
lemma erun_eq_nrun (u : V) (t₀ t : ℕ) (ht : t < t₀) :
    erun (k := k) N u t₀ h P t = nrun N h P t := by
  refine brun_congr N P _ h _ t ?_ t le_rfl
  intro t' ht' i _
  simp [hole, show ¬ t₀ ≤ t' + 1 by omega]

/-- The black hole at `u` changes nothing when no agent that acts moves to `u` after `t₀`. -/
lemma erun_eq_nrun_of (u : V) (t₀ : ℕ)
    (hc : ∀ t, t₀ ≤ t + 1 → ∀ i, (nrun (k := k) N h P t).status i = .here →
      (pmove N P (nrun (k := k) N h P t) i).1 ≠ u) (t : ℕ) :
    erun (k := k) N u t₀ h P t = nrun N h P t := by
  have key : ∀ t, brun (k := k) N (fun _ => none) h P t = brun (k := k) N (hole u t₀) h P t := by
    intro t
    refine brun_congr N P _ h _ t ?_ t le_rfl
    intro t' _ i hi
    refine ⟨by simp, ?_⟩
    simp only [hole]
    split_ifs with h1
    · intro he; exact hc t' h1 i hi (Option.some_injective _ he).symm
    · simp
  exact (key t).symm

end Basic

/-! ## An initial black hole -/

section Initial

variable (N : Net V D) (P : SProtocol S W D)

lemma eround_eq_round (u : V) (c : SConfig V S W D k)
    (hc : ∀ i, c.status i = .here → c.pos i ≠ u) : eround N (some u) P c = BlackHoleSyncModel.round N u P c := by
  have hm : ∀ i, c.status i = .here →
      (pmove N P c i).1 = (moveOf N u P c i).1 ∧ (pmove N P c i).2.1 = (moveOf N u P c i).2.1 ∧
      (if some u = some (pmove N P c i).1 then SStatus.dead else (pmove N P c i).2.2) =
        (moveOf N u P c i).2.2 := by
    intro i hi
    have hx := hc i hi
    simp only [pmove, moveOf, hi, ↓reduceIte]
    generalize (res N P c i).2.2 = a
    cases a with
    | wait => simp [afterN, afterS, Ne.symm hx]
    | go p =>
      simp only [afterN, afterS]
      split_ifs <;> simp_all [eq_comm]
    | stop out => simp [afterN, afterS, Ne.symm hx]
  simp only [eround, BlackHoleSyncModel.round]
  congr 1
  · funext i
    by_cases hi : c.status i = .here
    · exact (hm i hi).1
    · simp [pmove, moveOf, hi]
  · funext i
    by_cases hi : c.status i = .here
    · simp only [hi, true_and]; exact (hm i hi).2.2
    · simp [pmove, moveOf, hi]
  · funext i
    by_cases hi : c.status i = .here
    · exact (hm i hi).2.1
    · simp [pmove, moveOf, hi]

/-- **An initial black hole**: for `t₀ = 0` and `u ≠ h`, the execution is `srun`. -/
theorem erun_zero (u h : V) (hu : u ≠ h) (t : ℕ) :
    erun (k := k) N u 0 h P t = srun N u h P t := by
  have key : ∀ t, erun (k := k) N u 0 h P t = srun N u h P t ∧
      ∀ i, (erun (k := k) N u 0 h P t).status i = .here → (erun (k := k) N u 0 h P t).pos i ≠ u := by
    intro t
    induction t with
    | zero => exact ⟨rfl, fun i _ => by simp [erun, brun, BlackHoleSyncModel.init]; exact Ne.symm hu⟩
    | succ t ih =>
      have e1 : erun (k := k) N u 0 h P (t + 1) =
          eround N (some u) P (erun (k := k) N u 0 h P t) := by
        simp [erun, brun_succ, hole]
      refine ⟨?_, ?_⟩
      · rw [e1, eround_eq_round N P u _ ih.2, ih.1]; rfl
      · intro i hi
        rw [e1] at hi ⊢
        have h0 := here_of_eround N P _ _ i hi
        rw [eround_here N P _ _ i h0] at hi
        split_ifs at hi with h1
        · intro h2; exact h1 (congrArg some h2.symm)
  exact (key t).1

end Initial

/-! ## Two agents never suffice -/

section TwoAgents

variable (N : Net V D) (P : SProtocol S W D)

/-- All four fields of an agent that does not act are unchanged by a round. -/
lemma eround_frozen (B : Option V) (c : SConfig V S W D k) (i : Fin k)
    (hi : c.status i ≠ .here) :
    (eround N B P c).status i = c.status i ∧ (eround N B P c).pos i = c.pos i ∧
      (eround N B P c).entry i = c.entry i ∧ (eround N B P c).state i = c.state i := by
  simp [eround, pmove, hi]

lemma writers_congr (c d : SConfig V S W D k) (x : V)
    (h : ∀ j, (c.status j = .here ∧ c.pos j = x) ↔ (d.status j = .here ∧ d.pos j = x)) :
    writers c x = writers d x := by
  unfold writers
  exact List.filter_congr (fun j _ => decide_eq_decide.mpr (h j))

lemma eround_board_eq (B B' : Option V) (c d : SConfig V S W D k) (x : V)
    (hw : writers c x = writers d x)
    (hr : ∀ i ∈ writers c x, (res N P c i).2.1 = (res N P d i).2.1)
    (hb : c.board x = d.board x) : (eround N B P c).board x = (eround N B' P d).board x := by
  simp only [eround]
  rw [← hw]
  split
  · exact hb
  · rename_i i hi
    exact hr i (List.mem_of_getLast? hi)

/-- The relation between the executions `X` (the black hole appears at `w` when the agent `a`
arrives there from `v`) and `Y` (the black hole appears at `v` one round earlier, killing `a`
at `v`), seen from the other agent `b`: in `X` the agent `a` is dead, or acting at `v` and about
to move to `w`; in `Y` it is dead; `b` is the same in both, not acting at `v`; the whiteboards
agree except at `v`. -/
def Rel (a b : Fin 2) (v w : V) (c d : SConfig V S W D 2) : Prop :=
  (c.status a = .dead ∨ (c.status a = .here ∧ c.pos a = v ∧ (pmove N P c a).1 = w)) ∧
  d.status a = .dead ∧
  c.pos b = d.pos b ∧ c.status b = d.status b ∧ c.entry b = d.entry b ∧ c.state b = d.state b ∧
  (c.status b = .here → c.pos b ≠ v) ∧
  ∀ x, x ≠ v → c.board x = d.board x

lemma fin2_cases {a b : Fin 2} (hab : a ≠ b) (j : Fin 2) : j = a ∨ j = b := by
  have h1 := a.isLt; have h2 := b.isLt; have h3 := j.isLt
  have : a.val ≠ b.val := fun h => hab (Fin.ext h)
  by_cases hj : j.val = a.val
  · exact Or.inl (Fin.ext hj)
  · exact Or.inr (Fin.ext (by omega))

/-- One round preserves the relation, unless `b` dies in one of the two executions. -/
lemma rel_step (a b : Fin 2) (hab : a ≠ b) (v w : V) (c d : SConfig V S W D 2)
    (hR : Rel N P a b v w c d) :
    Rel N P a b v w (eround N (some w) P c) (eround N (some v) P d) ∨
      (eround N (some w) P c).status b = .dead ∨ (eround N (some v) P d).status b = .dead := by
  obtain ⟨ha, hda, hp, hs, he, hst, hbv, hbd⟩ := hR
  have haX : (eround N (some w) P c).status a = .dead := by
    rcases ha with ha | ⟨ha, -, hw⟩
    · exact eround_dead N P _ c a ha
    · exact eround_kill N P w c a ha hw
  have haY : (eround N (some v) P d).status a = .dead := eround_dead N P _ d a hda
  -- `a` acts in `c` only at `v`
  have hav : c.status a = .here → c.pos a = v := by
    intro h1; rcases ha with ha | ⟨-, h2, -⟩
    · rw [ha] at h1; cases h1
    · exact h2
  have hwr : ∀ x, x ≠ v → writers c x = writers d x := by
    intro x hx
    apply writers_congr
    intro j
    rcases fin2_cases hab j with rfl | rfl
    · constructor
      · rintro ⟨h1, h2⟩; exact absurd (h2.symm.trans (hav h1)) hx
      · rintro ⟨h1, -⟩; rw [hda] at h1; cases h1
    · rw [hs, hp]
  have hwb : ∀ x, x ≠ v → ∀ i ∈ writers c x, i = b ∧ c.status b = .here := by
    intro x hx i hi
    simp only [writers, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hi
    rcases fin2_cases hab i with rfl | rfl
    · exact absurd (hi.2.symm.trans (hav hi.1)) hx
    · exact ⟨rfl, hi.1⟩
  by_cases hb : c.status b = .here
  · have hdb : d.status b = .here := hs ▸ hb
    have hpb := hbv hb
    have hmc : mateIds c b = [] := by
      unfold mateIds
      rw [List.filter_eq_nil_iff]
      intro j _
      simp only [decide_eq_true_eq, not_and]
      intro hj h1 h2
      rcases fin2_cases hab j with rfl | rfl
      · exact hpb (h2.symm.trans (hav h1))
      · exact hj rfl
    have hmd : mateIds d b = [] := by
      unfold mateIds
      rw [List.filter_eq_nil_iff]
      intro j _
      simp only [decide_eq_true_eq, not_and]
      intro hj h1 _
      rcases fin2_cases hab j with rfl | rfl
      · rw [hda] at h1; cases h1
      · exact hj rfl
    have hres : res N P c b = res N P d b := by
      simp only [res, sview, hmc, hmd, List.map_nil, hst, he, ← hp, hbd _ hpb]
    have hpm : pmove N P c b = pmove N P d b := by
      simp only [pmove, hb, hdb, ↓reduceIte, hp, he, hres]
    by_cases h1 : (pmove N P c b).1 = w
    · exact Or.inr (Or.inl (eround_kill N P w c b hb h1))
    by_cases h2 : (pmove N P c b).1 = v
    · exact Or.inr (Or.inr (eround_kill N P v d b hdb (hpm ▸ h2)))
    left
    refine ⟨Or.inl haX, haY, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (pmove N P c b).1 = (pmove N P d b).1; rw [hpm]
    · rw [eround_here N P _ c b hb, eround_here N P _ d b hdb, ← hpm]
      simp [Ne.symm h1, Ne.symm h2]
    · show (pmove N P c b).2.1 = (pmove N P d b).2.1; rw [hpm]
    · simp only [eround, hb, hdb, ↓reduceIte, hres]
    · intro _; exact h2
    · intro x hx
      refine eround_board_eq N P _ _ c d x (hwr x hx) ?_ (hbd x hx)
      intro i hi
      obtain ⟨rfl, -⟩ := hwb x hx i hi
      rw [hres]
  · have hdb : d.status b ≠ .here := hs ▸ hb
    obtain ⟨c1, c2, c3, c4⟩ := eround_frozen N P (some w) c b hb
    obtain ⟨d1, d2, d3, d4⟩ := eround_frozen N P (some v) d b hdb
    left
    refine ⟨Or.inl haX, haY, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c2, d2, hp]
    · rw [c1, d1, hs]
    · rw [c3, d3, he]
    · rw [c4, d4, hst]
    · intro h; rw [c1] at h; exact absurd h hb
    · intro x hx
      refine eround_board_eq N P _ _ c d x (hwr x hx) ?_ (hbd x hx)
      intro i hi
      exact absurd (hwb x hx i hi).2 hb

/-- **The core of Theorem 1**: if, in the execution with no black hole, an agent `a` that acts
at `v ≠ h` at the time `s` moves to `w ≠ v`, the problem is not solved in one of two executions:
`X`, the black hole appearing at `w` at `s + 1` (killing `a` on its arrival), and `Y`, the black
hole appearing at `v` at `s` (killing `a` at `v` one round earlier).  The other agent `b` sees
the same in `X` and `Y` as long as it avoids `v` and `w` (the whiteboards differ only at `v`),
it dies in one of them if it enters `v` or `w`, and otherwise it reports the same node in
both. -/
lemma move_fails (h v w : V) (hv : v ≠ h) (hvw : v ≠ w) (a : Fin 2) (s : ℕ)
    (ha : (nrun (k := 2) N h P s).status a = .here) (hpa : (nrun (k := 2) N h P s).pos a = v)
    (hpm : (pmove N P (nrun (k := 2) N h P s) a).1 = w)
    (hX : ∃ T, SSolved N w (erun (k := 2) N w (s + 1) h P T))
    (hY : ∃ T, SSolved N v (erun (k := 2) N v s h P T)) : False := by
  obtain ⟨b, hab⟩ : ∃ b : Fin 2, a ≠ b := ⟨⟨1 - a.val, by omega⟩, fun h => by
    have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := by
    cases s with
    | zero => simp [nrun, brun, BlackHoleSyncModel.init] at hpa; exact absurd hpa.symm hv
    | succ r => exact ⟨r, rfl⟩
  set R := nrun (k := 2) N h P with hRdef
  set X := erun (k := 2) N w (r + 1 + 1) h P with hXdef
  set Y := erun (k := 2) N v (r + 1) h P with hYdef
  have hXs : X (r + 1) = R (r + 1) := erun_eq_nrun N P h w (r + 1 + 1) (r + 1) (by omega)
  have hYr : Y r = R r := erun_eq_nrun N P h v (r + 1) r (by omega)
  have hXsucc : ∀ t, r + 1 ≤ t → X (t + 1) = eround N (some w) P (X t) := by
    intro t ht
    show eround N (hole w (r + 1 + 1) (t + 1)) P (X t) = _
    simp only [hole, show r + 1 + 1 ≤ t + 1 from by omega, ↓reduceIte]
  have hYsucc : ∀ t, r ≤ t → Y (t + 1) = eround N (some v) P (Y t) := by
    intro t ht
    show eround N (hole v (r + 1) (t + 1)) P (Y t) = _
    simp only [hole, show r + 1 ≤ t + 1 from by omega, ↓reduceIte]
  have hRs : R (r + 1) = eround N none P (R r) := rfl
  have har : (R r).status a = .here := brun_here_of_le N P _ h (Nat.le_succ r) a ha
  have hpar : (pmove N P (R r) a).1 = v := hpa
  -- the relation holds from `r + 1` on, unless `b` is dead in `X` or in `Y`
  have good : ∀ m, Rel N P a b v w (X (r + 1 + m)) (Y (r + 1 + m)) ∨
      (X (r + 1 + m)).status b = .dead ∨ (Y (r + 1 + m)).status b = .dead := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero, hXs, hYsucc r le_rfl, hYr, hRs]
      by_cases hk : (R r).status b = .here ∧ (pmove N P (R r) b).1 = v
      · exact Or.inr (Or.inr (eround_kill N P v (R r) b hk.1 hk.2))
      left
      refine ⟨Or.inr ⟨?_, ?_, ?_⟩, eround_kill N P v (R r) a har hpar, rfl, ?_, rfl, rfl, ?_,
        fun _ _ => rfl⟩
      · rw [← hRs]; exact ha
      · rw [← hRs]; exact hpa
      · rw [← hRs]; exact hpm
      · by_cases hb' : (R r).status b = .here
        · have hne : (pmove N P (R r) b).1 ≠ v := fun h => hk ⟨hb', h⟩
          rw [eround_here N P _ _ b hb', eround_here N P _ _ b hb']
          simp [Ne.symm hne]
        · rw [(eround_not_here N P _ _ b hb').1, (eround_not_here N P _ _ b hb').1]
      · intro h1 h2
        exact hk ⟨here_of_eround N P _ _ b h1, h2⟩
    | succ m ih =>
      rw [← Nat.add_assoc, hXsucc _ (by omega), hYsucc _ (by omega)]
      rcases ih with hR | hd | hd
      · exact rel_step N P a b hab v w _ _ hR
      · exact Or.inr (Or.inl (eround_dead N P _ _ b hd))
      · exact Or.inr (Or.inr (eround_dead N P _ _ b hd))
  -- `a` is dead in both from `r + 2` on
  have haX : ∀ m, (X (r + 2 + m)).status a = .dead := by
    intro m
    refine brun_dead_stable N P _ h (Nat.le_add_right _ m) a ?_
    show (X (r + 1 + 1)).status a = .dead
    rw [hXsucc _ le_rfl, hXs]
    exact eround_kill N P w _ a ha hpm
  have haY : ∀ m, (Y (r + 2 + m)).status a = .dead := by
    intro m
    refine brun_dead_stable N P _ h (show r + 1 ≤ r + 2 + m by omega) a ?_
    show (Y (r + 1)).status a = .dead
    rw [hYsucc r le_rfl, hYr]
    exact eround_kill N P v _ a har hpar
  obtain ⟨TX, hTX⟩ := hX
  obtain ⟨TY, hTY⟩ := hY
  have sX : SSolved N w (X (r + 2 + (TX + TY))) :=
    brun_solved_stable N P _ h w (by omega) hTX
  have sY : SSolved N v (Y (r + 2 + (TX + TY))) :=
    brun_solved_stable N P _ h v (by omega) hTY
  have hbX : (X (r + 2 + (TX + TY))).status b ≠ .dead := by
    obtain ⟨⟨i, hi⟩, -⟩ := sX
    rcases fin2_cases hab i with rfl | rfl
    · exact absurd (haX _) hi
    · exact hi
  have hbY : (Y (r + 2 + (TX + TY))).status b ≠ .dead := by
    obtain ⟨⟨i, hi⟩, -⟩ := sY
    rcases fin2_cases hab i with rfl | rfl
    · exact absurd (haY _) hi
    · exact hi
  have hg := good (1 + (TX + TY))
  rw [show r + 1 + (1 + (TX + TY)) = r + 2 + (TX + TY) by omega] at hg
  rcases hg with hR | hd | hd
  · obtain ⟨-, -, hp, hs, -⟩ := hR
    obtain ⟨o, ho, hf⟩ := sX.2 b hbX
    obtain ⟨o', ho', hf'⟩ := sY.2 b hbY
    rw [← hs, ho] at ho'
    cases ho'
    rw [← hp, hf] at hf'
    exact hvw (Option.some_injective _ hf').symm
  · exact hbX hd
  · exact hbY hd

end TwoAgents

section Ring

variable {n : ℕ}

lemma zmod_ne (a : ℕ) (ha : 0 < a) (han : a < n) : ((OfNat.ofNat a : ℕ) : ZMod n) ≠ 0 :=
  zmod_natCast_ne_zero ha han

/-- **Two synchronous agents never suffice, even with a safe home base** (Theorem 1 of
[Bonnet2026Searching], explicit termination): on the oriented ring of `n ≥ 4` nodes with home
base `0`, every protocol with two agents fails for some appearance of the black hole at a node
other than `0`.  (The protocol may depend on `n` and use the whiteboards.)

If both agents terminate in the execution with no black hole, a black hole appearing later at
`1` or at `2` is not detected.  Otherwise some agent acts forever, so some agent moves to `2`
(else a black hole at `2` from the start changes nothing); its last move to `2` comes from `1`
or `3`, both different from `0`, and `move_fails` applies. -/
theorem two_agents_fail_emerging_safe {S W : Type*} (n : ℕ) (hn : 4 ≤ n)
    (P : SProtocol S W 2) : ¬ ESolvesSafe (ring n (by omega) 2 le_rfl) 0 P 2 := by
  rintro ⟨-, hsol⟩
  set N := net (ring n (by omega) 2 le_rfl) with hN
  have h1 : (1 : ZMod n) ≠ 0 := by
    have := zmod_natCast_ne_zero (n := n) (a := 1) (by norm_num) (by omega); simpa using this
  have h2 : (2 : ZMod n) ≠ 0 := by
    have := zmod_natCast_ne_zero (n := n) (a := 2) (by norm_num) (by omega); simpa using this
  have h3 : (3 : ZMod n) ≠ 0 := by
    have := zmod_natCast_ne_zero (n := n) (a := 3) (by norm_num) (by omega); simpa using this
  have h12 : (1 : ZMod n) ≠ 2 := fun h => h1 (by linear_combination -h)
  by_cases hA : ∃ T, ∀ i, (nrun (k := 2) N 0 P T).status i ≠ .here
  · obtain ⟨T, hT⟩ := hA
    have hE : ∀ u t, erun (k := 2) N u (T + 1) 0 P t = nrun N 0 P t := by
      intro u
      refine erun_eq_nrun_of N P 0 u (T + 1) ?_
      intro t ht i hi
      exact absurd (brun_here_of_le N P _ 0 (show T ≤ t by omega) i hi) (hT i)
    obtain ⟨T1, hT1⟩ := hsol 1 (T + 1) h1
    obtain ⟨T2, hT2⟩ := hsol 2 (T + 1) h2
    rw [hE] at hT1 hT2
    have s1 := brun_solved_stable N P _ 0 1 (le_max_left T1 T2) hT1
    have s2 := brun_solved_stable N P _ 0 2 (le_max_right T1 T2) hT2
    obtain ⟨⟨i, hi⟩, hall1⟩ := s1
    obtain ⟨o1, ho1, hf1⟩ := hall1 i hi
    obtain ⟨o2, ho2, hf2⟩ := s2.2 i hi
    rw [ho1] at ho2
    cases ho2
    rw [hf1] at hf2
    exact h12 (Option.some_injective _ hf2)
  · push Not at hA
    have hB : ∃ t i, (nrun (k := 2) N 0 P t).status i = .here ∧
        (pmove N P (nrun (k := 2) N 0 P t) i).1 = 2 := by
      by_contra hc
      push Not at hc
      obtain ⟨T, hT⟩ := hsol 2 0 h2
      rw [erun_eq_nrun_of N P 0 2 0 (fun t _ i hi => hc t i hi)] at hT
      obtain ⟨i, hi⟩ := hA T
      obtain ⟨o, ho, -⟩ := hT.2 i (by rw [hi]; simp)
      rw [hi] at ho; cases ho
    obtain ⟨t, a, -, hpa⟩ := hB
    have harr : ∀ t, (nrun (k := 2) N 0 P t).pos a = 2 → ∃ s,
        (nrun (k := 2) N 0 P s).pos a ≠ 2 ∧ (nrun (k := 2) N 0 P (s + 1)).pos a = 2 := by
      intro t
      induction t with
      | zero => intro h; exact absurd h.symm (by simpa [nrun, brun, BlackHoleSyncModel.init] using h2)
      | succ t ih =>
        intro h
        by_cases ht : (nrun (k := 2) N 0 P t).pos a = 2
        · exact ih ht
        · exact ⟨t, ht, h⟩
    obtain ⟨s, hs1, hs2⟩ := harr (t + 1) hpa
    have hs2' : (pmove N P (nrun (k := 2) N 0 P s) a).1 = 2 := hs2
    have has : (nrun (k := 2) N 0 P s).status a = .here := by
      by_contra hc
      rw [pmove_not_here N P _ a hc] at hs2'
      exact hs1 hs2'
    have hv : (nrun (k := 2) N 0 P s).pos a ≠ 0 := by
      set x := (nrun (k := 2) N 0 P s).pos a
      simp only [pmove, has, ↓reduceIte] at hs2'
      rcases afterN_pos N x _ (res N P _ a).2.2 with h | ⟨p, -, hp⟩
      · rw [h] at hs2'; exact absurd hs2' hs1
      · rw [hp, hN, ring_nbr] at hs2'
        split_ifs at hs2'
        · intro hx; rw [hx] at hs2'; exact h12 (by linear_combination hs2')
        · intro hx; rw [hx] at hs2'; exact h3 (by linear_combination -hs2')
    exact move_fails N P 0 _ 2 hv hs1 a s has rfl hs2' (hsol 2 (s + 1) h2) (hsol _ s hv)

/-- **Theorem 1 of [Bonnet2026Searching]** (explicit termination): two synchronous agents never
suffice on the oriented ring of `n ≥ 5` nodes (in fact `n ≥ 4`, and even with a safe home
base: `two_agents_fail_emerging_safe`). -/
theorem two_agents_fail_emerging {S W : Type*} (n : ℕ) (hn : 5 ≤ n) (P : SProtocol S W 2) :
    ¬ ESolves (ring n (by omega) 2 le_rfl) 0 P 2 :=
  fun hP => two_agents_fail_emerging_safe n (by omega) P hP.safe

end Ring

/-! ## Four agents on the triangle -/

section Triangle

/-- The triangle. -/
abbrev N3 : Net (ZMod 3) 2 := net (ring 3 le_rfl 2 le_rfl)

/-- The port of a leader at the round `m = (t - 1) mod 4` of its period: forward, back, back,
forward. -/
def lport (m : ℕ) : Fin 2 := if m = 0 ∨ m = 3 then 0 else 1

/-- The action of the agent `i` at the time `t`, seeing the states `mates`.  The agents `0, 1`
are followers, the agents `2, 3` their leaders; the pair `{0, 2}` goes to the node `1`, the pair
`{1, 3}` to the node `2` (round `0`).  A leader then moves forward, back, back, forward
(visiting both other nodes every four rounds); its follower waits, and at every odd time
`t ≥ 3` (when the leader should be back) checks that its leader is there: otherwise it
terminates, reporting the node the leader visited last. -/
def plan (i t : ℕ) (mates : List ℕ) : Action 2 :=
  if t = 0 then .go (if i % 2 = 0 then 0 else 1)
  else if i < 2 then
    (if t % 2 = 1 ∧ 3 ≤ t ∧ mates.any (fun s => s % 4 == i + 2) = false then
      .stop [if (t - 1) % 4 = 0 then 1 else 0] else .wait)
  else .go (lport ((t - 1) % 4))

/-- **The protocol on the triangle**: the state of the agent `i` at the time `t` is `4 t + i`;
the whiteboards are not used. -/
def triProtocol : SProtocol ℕ ℕ 2 where
  init := fun i => i
  board0 := 0
  act := fun s v => (s + 4, v.board, plan (s % 4) (s / 4) v.mates)

/-- The node of the pair of the agent `i`. -/
def yN (i : ℕ) : ZMod 3 := if i % 2 = 0 then 1 else 2

/-- The offset of a leader from the node of its pair at the round `m` of its period. -/
def off (m : ℕ) : ZMod 3 := if m = 1 then 1 else if m = 3 then -1 else 0

/-- The planned node of the agent `i` at the time `t`. -/
def path (i t : ℕ) : ZMod 3 :=
  if t = 0 then 0 else if i < 2 then yN i else yN i + off ((t - 1) % 4)

lemma path_step (i t : ℕ) (e : Option (Fin 2)) (mates : List ℕ) :
    (afterN N3 (path i t) e (plan i t mates)).1 = path i (t + 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [plan, path, ↓reduceIte, afterN, N3, net, ring, Nat.add_one_ne_zero]
    unfold yN
    split_ifs <;> simp_all <;> decide
  · have ht' : t + 1 ≠ 0 := by omega
    by_cases hi2 : i < 2
    · simp only [plan, path, Nat.pos_iff_ne_zero.mp ht, ht', hi2, ↓reduceIte]
      split_ifs <;> simp [afterN]
    · simp only [plan, path, Nat.pos_iff_ne_zero.mp ht, ht', hi2, ↓reduceIte, afterN, N3, net,
        ring, Nat.add_sub_cancel]
      have hm : t % 4 = ((t - 1) % 4 + 1) % 4 := by omega
      rw [hm]
      have : (t - 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
      generalize (t - 1) % 4 = m at this ⊢
      generalize yN i = y
      interval_cases m <;> simp [lport, off]
      ring

/-- The execution on the triangle with the black hole appearing at `u` at `t₀`. -/
abbrev XR (u : ZMod 3) (t₀ : ℕ) : ℕ → SConfig (ZMod 3) ℕ ℕ 2 4 := erun N3 u t₀ 0 triProtocol

variable (u : ZMod 3) (t₀ : ℕ)

lemma XR_succ (t : ℕ) : XR u t₀ (t + 1) = eround N3 (hole u t₀ (t + 1)) triProtocol (XR u t₀ t) :=
  rfl

/-- An agent that acts is on its planned node, in its planned state. -/
lemma xr_inv (t : ℕ) (i : Fin 4) (hi : (XR u t₀ t).status i = .here) :
    (XR u t₀ t).pos i = path i t ∧ (XR u t₀ t).state i = 4 * t + i := by
  induction t with
  | zero => simp [XR, erun, brun, BlackHoleSyncModel.init, triProtocol, path]
  | succ t ih =>
    rw [XR_succ] at hi ⊢
    have h0 := here_of_eround N3 triProtocol _ _ i hi
    obtain ⟨hp, hs⟩ := ih h0
    have hres : res N3 triProtocol (XR u t₀ t) i =
        (4 * t + i + 4, (sview N3 (XR u t₀ t) i).board,
          plan i t ((mateIds (XR u t₀ t) i).map (XR u t₀ t).state)) := by
      simp only [res, triProtocol, hs, sview]
      congr 3 <;> omega
    constructor
    · show (pmove N3 triProtocol (XR u t₀ t) i).1 = _
      simp only [pmove, h0, ↓reduceIte, hres, hp]
      exact path_step i t _ _
    · simp only [eround, h0, ↓reduceIte, hres]
      ring

lemma xr_res (t : ℕ) (i : Fin 4) (hi : (XR u t₀ t).status i = .here) :
    res N3 triProtocol (XR u t₀ t) i =
      (4 * t + i + 4, (sview N3 (XR u t₀ t) i).board,
        plan i t ((mateIds (XR u t₀ t) i).map (XR u t₀ t).state)) := by
  simp only [res, triProtocol, (xr_inv u t₀ t i hi).2, sview]
  congr 3 <;> omega

lemma xr_pmove (t : ℕ) (i : Fin 4) (hi : (XR u t₀ t).status i = .here) :
    (pmove N3 triProtocol (XR u t₀ t) i).1 = path i (t + 1) := by
  simp only [pmove, hi, ↓reduceIte, xr_res u t₀ t i hi, (xr_inv u t₀ t i hi).1]
  exact path_step i t _ _

/-- An agent that acts and is planned on `u` after `t₀` dies. -/
lemma xr_kill (t : ℕ) (i : Fin 4) (hi : (XR u t₀ t).status i = .here)
    (hp : path i (t + 1) = u) (ht : t₀ ≤ t + 1) : (XR u t₀ (t + 1)).status i = .dead := by
  rw [XR_succ]
  simp only [hole, ht, ↓reduceIte]
  exact eround_kill N3 triProtocol u _ i hi (by rw [xr_pmove u t₀ t i hi, hp])

/-- An agent dies only on `u`, after `t₀`. -/
lemma xr_death (t : ℕ) (i : Fin 4) (hi : (XR u t₀ t).status i = .here)
    (hd : (XR u t₀ (t + 1)).status i = .dead) : t₀ ≤ t + 1 ∧ path i (t + 1) = u := by
  rw [XR_succ, eround_here N3 triProtocol _ _ i hi] at hd
  split_ifs at hd with h1
  · simp only [hole] at h1
    split_ifs at h1 with h2
    · exact ⟨h2, by rw [← xr_pmove u t₀ t i hi]; exact (Option.some_injective _ h1).symm⟩
  · exact absurd hd (by simp only [pmove, hi, ↓reduceIte]; exact afterN_status N3 _ _ _)

/-- A dead agent died at some round. -/
lemma xr_died (t : ℕ) (i : Fin 4) (hd : (XR u t₀ t).status i = .dead) :
    ∃ t', t' < t ∧ (XR u t₀ t').status i = .here ∧ (XR u t₀ (t' + 1)).status i = .dead := by
  induction t with
  | zero => simp [XR, erun, brun, BlackHoleSyncModel.init] at hd
  | succ t ih =>
    by_cases h : (XR u t₀ t).status i = .dead
    · obtain ⟨t', h1, h2, h3⟩ := ih h
      exact ⟨t', by omega, h2, h3⟩
    · have hh : (XR u t₀ t).status i = .here := by
        by_contra hc
        rw [XR_succ, (eround_not_here N3 triProtocol _ _ i hc).1] at hd
        exact h hd
      exact ⟨t, by omega, hh, hd⟩

/-- A dead agent died on `u`, at a time `≥ t₀` and `≥ 1`. -/
lemma xr_dead_info (t : ℕ) (i : Fin 4) (hd : (XR u t₀ t).status i = .dead) :
    ∃ t', 1 ≤ t' ∧ t' ≤ t ∧ t₀ ≤ t' ∧ path i t' = u ∧ (XR u t₀ t').status i = .dead := by
  obtain ⟨t', h1, h2, h3⟩ := xr_died u t₀ t i hd
  obtain ⟨h4, h5⟩ := xr_death u t₀ t' i h2 h3
  exact ⟨t' + 1, by omega, by omega, h4, h5, h3⟩

/-- A leader never terminates. -/
lemma xr_leader (t : ℕ) (i : Fin 4) (hi : 2 ≤ i.val) (o : List (Fin 2)) :
    (XR u t₀ t).status i ≠ .done o := by
  induction t with
  | zero => simp [XR, erun, brun, BlackHoleSyncModel.init]
  | succ t ih =>
    rw [XR_succ]
    by_cases h : (XR u t₀ t).status i = .here
    · rw [eround_here N3 triProtocol _ _ i h]
      split_ifs
      · simp
      · simp only [pmove, h, ↓reduceIte, xr_res u t₀ t i h, plan, show ¬ i.val < 2 by omega]
        split_ifs <;> simp only [afterN] <;> split_ifs <;> simp
    · rw [(eround_not_here N3 triProtocol _ _ i h).1]; exact ih

lemma xr_leader_dead (t : ℕ) (i : Fin 4) (hi : 2 ≤ i.val) (h : (XR u t₀ t).status i ≠ .here) :
    (XR u t₀ t).status i = .dead := by
  rcases hs : (XR u t₀ t).status i with _ | _ | o
  · exact absurd hs h
  · rfl
  · exact absurd hs (xr_leader u t₀ t i hi o)

/-- The leader of the follower `i`. -/
def lead (i : Fin 4) : Fin 4 := ⟨(i.val + 2) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- At an odd time, a follower sees its leader iff the leader acts. -/
lemma xr_mates (t : ℕ) (ht : t % 2 = 1) (i : Fin 4) (hi : i.val < 2)
    (hh : (XR u t₀ t).status i = .here) :
    ((mateIds (XR u t₀ t) i).map (XR u t₀ t).state).any (fun s => s % 4 == i.val + 2) = true ↔
      (XR u t₀ t).status (lead i) = .here := by
  rw [List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨m, hm, hs⟩
    simp only [mateIds, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hm
    simp only [Function.comp, beq_iff_eq, (xr_inv u t₀ t m hm.2.1).2] at hs
    have : m = lead i := Fin.ext (by simp only [lead]; omega)
    exact this ▸ hm.2.1
  · intro hl
    have hv : (lead i).val = i.val + 2 := by simp only [lead]; omega
    refine ⟨lead i, ?_, ?_⟩
    · simp only [mateIds, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
      refine ⟨fun h => by have := congrArg Fin.val h; simp [lead] at this; omega, hl, ?_⟩
      rw [(xr_inv u t₀ t _ hl).1, (xr_inv u t₀ t i hh).1]
      have hl2 : ¬ (lead i).val < 2 := by rw [hv]; omega
      have hy : yN (lead i).val = yN i.val := by
        rw [hv]; simp only [yN, show (i.val + 2) % 2 = i.val % 2 by omega]
      have ho : off ((t - 1) % 4) = 0 := by
        have : (t - 1) % 4 = 0 ∨ (t - 1) % 4 = 2 := by omega
        rcases this with h | h <;> simp [off, h]
      simp only [path, show t ≠ 0 by omega, hl2, hi, ↓reduceIte, hy, ho, add_zero]
    · simp only [Function.comp, beq_iff_eq]
      rw [(xr_inv u t₀ t _ hl).2, hv]
      omega

lemma lead_val (i : Fin 4) (hi : i.val < 2) : (lead i).val = i.val + 2 := by
  simp only [lead]; omega

/-- A follower whose leader is missing at a check terminates (or dies). -/
lemma xr_stop (t : ℕ) (i : Fin 4) (hi : i.val < 2) (hh : (XR u t₀ t).status i = .here)
    (ht : t % 2 = 1) (t3 : 3 ≤ t) (hl : (XR u t₀ t).status (lead i) ≠ .here) :
    (XR u t₀ (t + 1)).status i ≠ .here := by
  have hany : ((mateIds (XR u t₀ t) i).map (XR u t₀ t).state).any
      (fun s => s % 4 == i.val + 2) = false := by
    rcases h : ((mateIds (XR u t₀ t) i).map (XR u t₀ t).state).any
      (fun s => s % 4 == i.val + 2) with _ | _
    · rfl
    · exact absurd ((xr_mates u t₀ t ht i hi hh).1 h) hl
  rw [XR_succ, eround_here N3 triProtocol _ _ i hh]
  split_ifs
  · simp
  · simp only [pmove, hh, ↓reduceIte, xr_res u t₀ t i hh, plan, show t ≠ 0 by omega, hi, ht,
      t3, hany, and_self, afterN]
    simp

/-- A follower terminates only at a check where its leader is missing, with this output. -/
lemma xr_done (t : ℕ) (i : Fin 4) (hi : i.val < 2) (hh : (XR u t₀ t).status i = .here)
    (o : List (Fin 2)) (hd : (XR u t₀ (t + 1)).status i = .done o) :
    t % 2 = 1 ∧ 3 ≤ t ∧ (XR u t₀ t).status (lead i) ≠ .here ∧
      o = [if (t - 1) % 4 = 0 then 1 else 0] := by
  rw [XR_succ, eround_here N3 triProtocol _ _ i hh] at hd
  split_ifs at hd
  simp only [pmove, hh, ↓reduceIte, xr_res u t₀ t i hh] at hd
  by_cases h0 : t = 0
  · simp only [plan, h0, ↓reduceIte, afterN] at hd
    split_ifs at hd
  by_cases h2 : t % 2 = 1 ∧ 3 ≤ t ∧
      ((mateIds (XR u t₀ t) i).map (XR u t₀ t).state).any (fun s => s % 4 == i.val + 2) = false
  · simp only [plan, h0, hi, h2, and_self, ↓reduceIte, afterN, SStatus.done.injEq] at hd
    refine ⟨h2.1, h2.2.1, fun hl => ?_, hd.symm⟩
    have := (xr_mates u t₀ t h2.1 i hi hh).2 hl
    rw [h2.2.2] at this; cases this
  · simp only [plan, h0, hi, ↓reduceIte, h2, afterN] at hd
    cases hd

lemma follow_one (y : ZMod 3) (p : Fin 2) : follow N3 y [p] = some ((net (ring 3 le_rfl 2 le_rfl)).nbr y p) := by
  simp [follow, N3, net, ring, p.isLt]

/-- **Soundness**: a follower that terminates reports the black hole.  Its leader is dead, and
the follower is alive at its own node, so the leader died at the node it visited since the
previous check. -/
lemma xr_sound (t : ℕ) (i : Fin 4) (hi : i.val < 2) (hh : (XR u t₀ t).status i = .here)
    (o : List (Fin 2)) (hd : (XR u t₀ (t + 1)).status i = .done o) :
    follow N3 (yN i) o = some u := by
  obtain ⟨todd, t3, hnl, rfl⟩ := xr_done u t₀ t i hi hh o hd
  have hlv := lead_val i hi
  have hld := xr_leader_dead u t₀ t (lead i) (by omega) hnl
  obtain ⟨t', h1, h2, h3, h4, h5⟩ := xr_dead_info u t₀ t (lead i) hld
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hyL : yN (lead i).val = yN i := by
    rw [hlv]; simp only [yN, show (i.val + 2) % 2 = i.val % 2 by omega]
  have hl2 : ¬ (lead i).val < 2 := by omega
  have hyu : yN i ≠ u := by
    intro hy
    have hs : (XR u t₀ s).status i = .here := brun_here_of_le N3 triProtocol _ 0 (by omega) i hh
    have := xr_kill u t₀ s i hs (by simp [path, hi, hy]) (by omega)
    rw [hh] at this; cases this
  have hpt : path (lead i) (s + 1) = yN i := by
    have : s % 4 = 0 ∨ s % 4 = 2 := by omega
    simp only [path, Nat.add_one_ne_zero, hl2, ↓reduceIte, Nat.add_sub_cancel, hyL]
    rcases this with h | h <;> simp [off, h]
  have ht' : t' = s := by
    have hne : t' ≠ s + 1 := by rintro rfl; exact hyu (hpt.symm.trans h4)
    by_cases t5 : 5 ≤ s + 1
    · -- the check at `s - 1` found the leader
      have hs1 : (XR u t₀ (s - 1)).status i = .here :=
        brun_here_of_le N3 triProtocol _ 0 (by omega) i hh
      have hl : (XR u t₀ (s - 1)).status (lead i) = .here := by
        by_contra hc
        have := xr_stop u t₀ (s - 1) i hi hs1 (by omega) (by omega) hc
        rw [show s - 1 + 1 = s by omega] at this
        exact this (brun_here_of_le N3 triProtocol _ 0 (by omega) i hh)
      by_contra hc
      have h6 : (XR u t₀ (s - 1)).status (lead i) = .dead :=
        brun_dead_stable N3 triProtocol _ 0 (show t' ≤ s - 1 by omega) (lead i) h5
      rw [hl] at h6; cases h6
    · have : t' ≠ 1 := by
        rintro rfl
        apply hyu
        rw [← h4]
        simp [path, hl2, hyL, off]
      omega
  rw [ht'] at h4
  rw [follow_one, ← h4]
  have : s % 4 = 0 ∨ s % 4 = 2 := by omega
  have hs0 : s ≠ 0 := by omega
  simp only [path, hs0, hl2, ↓reduceIte, hyL, Nat.add_sub_cancel, N3, net, ring]
  rcases this with h | h
  · simp only [h, ↓reduceIte, Fin.isValue, Fin.val_one, one_ne_zero, off,
      show (s - 1) % 4 = 3 by omega]
    norm_num; ring
  · simp only [h, OfNat.ofNat_ne_zero, ↓reduceIte, Fin.isValue, Fin.val_zero, off,
      show (s - 1) % 4 = 1 by omega]

/-- Every four rounds, a leader visits every node. -/
lemma leader_hits (i : Fin 4) (hi : 2 ≤ i.val) :
    ∃ t₁, t₀ < t₁ ∧ t₁ ≤ t₀ + 4 ∧ path i t₁ = u := by
  have key : ∀ m < 4, ∀ z : ZMod 3, off (m % 4) = z ∨ off ((m + 1) % 4) = z ∨
      off ((m + 2) % 4) = z ∨ off ((m + 3) % 4) = z := by decide
  have hp : ∀ d, path i (t₀ + d + 1) = yN i + off ((t₀ % 4 + d) % 4) := by
    intro d
    simp only [path, Nat.add_one_ne_zero, show ¬ i.val < 2 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
    congr 2; omega
  rcases key (t₀ % 4) (Nat.mod_lt _ (by norm_num)) (u - yN i) with h | h | h | h
  · exact ⟨t₀ + 0 + 1, by omega, by omega, (hp 0).trans (by simp only [Nat.add_zero]; rw [h]; ring)⟩
  · exact ⟨t₀ + 1 + 1, by omega, by omega, by rw [hp, h]; ring⟩
  · exact ⟨t₀ + 2 + 1, by omega, by omega, by rw [hp, h]; ring⟩
  · exact ⟨t₀ + 3 + 1, by omega, by omega, by rw [hp, h]; ring⟩

/-- The leaders are dead four rounds after the appearance. -/
lemma leader_dead_late (i : Fin 4) (hi : 2 ≤ i.val) (t : ℕ) (ht : t₀ + 4 ≤ t) :
    (XR u t₀ t).status i = .dead := by
  obtain ⟨t₁, h1, h2, h3⟩ := leader_hits u t₀ i hi
  obtain ⟨s, rfl⟩ : ∃ s, t₁ = s + 1 := ⟨t₁ - 1, by omega⟩
  by_cases hs : (XR u t₀ s).status i = .here
  · exact brun_dead_stable N3 triProtocol _ 0 (by omega) i (xr_kill u t₀ s i hs h3 (by omega))
  · exact brun_dead_stable N3 triProtocol _ 0 (by omega) i (xr_leader_dead u t₀ s i hi hs)

/-- A follower whose node is not `u` never dies. -/
lemma follower_alive (i : Fin 4) (hi : i.val < 2) (hy : yN i ≠ u) (t : ℕ) :
    (XR u t₀ t).status i ≠ .dead := by
  intro hd
  obtain ⟨t', h1, -, -, h4, -⟩ := xr_dead_info u t₀ t i hd
  apply hy
  rw [← h4]
  simp [path, hi, show t' ≠ 0 by omega]

/-- Six rounds after the appearance, no follower acts. -/
lemma follower_not_here (i : Fin 4) (hi : i.val < 2) :
    (XR u t₀ (t₀ + 6)).status i ≠ .here := by
  intro hT
  by_cases hy : yN i = u
  · have h0 : (XR u t₀ t₀).status i = .here := brun_here_of_le N3 triProtocol _ 0 (by omega) i hT
    have h1 : (XR u t₀ (t₀ + 1)).status i = .here :=
      brun_here_of_le N3 triProtocol _ 0 (by omega) i hT
    rw [xr_kill u t₀ t₀ i h0 (by simp [path, hi, hy]) (by omega)] at h1
    cases h1
  · obtain ⟨tc, hc1, hc2, hc3, hc4⟩ : ∃ tc, tc % 2 = 1 ∧ 3 ≤ tc ∧ t₀ + 4 ≤ tc ∧ tc + 1 ≤ t₀ + 6 :=
      if h : t₀ % 2 = 1 then ⟨t₀ + 4, by omega, by omega, by omega, by omega⟩
      else ⟨t₀ + 5, by omega, by omega, by omega, by omega⟩
    have h0 : (XR u t₀ tc).status i = .here := brun_here_of_le N3 triProtocol _ 0 (by omega) i hT
    have hl : (XR u t₀ tc).status (lead i) ≠ .here := by
      rw [leader_dead_late u t₀ (lead i) (by rw [lead_val i hi]; omega) tc hc3]; simp
    exact xr_stop u t₀ tc i hi h0 hc1 hc2 hl (brun_here_of_le N3 triProtocol _ 0 hc4 i hT)

/-- A terminated agent terminated at some round, and has not moved since. -/
lemma xr_done_origin (t : ℕ) (i : Fin 4) (o : List (Fin 2)) (hd : (XR u t₀ t).status i = .done o) :
    ∃ s, (XR u t₀ s).status i = .here ∧ (XR u t₀ (s + 1)).status i = .done o ∧
      (XR u t₀ t).pos i = (XR u t₀ (s + 1)).pos i := by
  induction t with
  | zero => simp [XR, erun, brun, BlackHoleSyncModel.init] at hd
  | succ t ih =>
    by_cases h : (XR u t₀ t).status i = .here
    · exact ⟨t, h, hd, rfl⟩
    · obtain ⟨h1, h2⟩ := eround_not_here N3 triProtocol (hole u t₀ (t + 1)) _ i h
      rw [← XR_succ] at h1 h2
      rw [h1] at hd
      obtain ⟨s, hs1, hs2, hs3⟩ := ih hd
      exact ⟨s, hs1, hs2, h2.trans hs3⟩

end Triangle

/-- **Four synchronous agents solve the problem on the triangle** (non-vacuity of `ESolves`;
even a black hole appearing at the home base at the time `0` is located). -/
theorem emerging_solver_triangle :
    ∃ (k : ℕ) (P : SProtocol ℕ ℕ 2), ESolves (ring 3 le_rfl 2 le_rfl) 0 P k := by
  refine ⟨4, triProtocol, by norm_num, fun u t₀ _ => ⟨t₀ + 6, ?_⟩⟩
  show SSolved N3 u (XR u t₀ (t₀ + 6))
  refine ⟨?_, fun i hi => ?_⟩
  · by_cases hu : u = 1
    · refine ⟨1, follower_alive u t₀ 1 (by decide) ?_ _⟩
      rw [hu]; decide
    · exact ⟨0, follower_alive u t₀ 0 (by decide) (by simpa [yN, eq_comm] using hu) _⟩
  · by_cases hi2 : i.val < 2
    · have hnh := follower_not_here u t₀ i hi2
      rcases hs : (XR u t₀ (t₀ + 6)).status i with _ | _ | o
      · exact absurd hs hnh
      · exact absurd hs hi
      · refine ⟨o, rfl, ?_⟩
        obtain ⟨s, hs1, hs2, hs3⟩ := xr_done_origin u t₀ _ i o hs
        have hpos : (XR u t₀ (t₀ + 6)).pos i = yN i := by
          rw [hs3]
          show (pmove N3 triProtocol (XR u t₀ s) i).1 = _
          rw [xr_pmove u t₀ s i hs1]
          simp [path, hi2]
        rw [hpos]
        exact xr_sound u t₀ s i hi2 hs1 o hs2
    · exact absurd (leader_dead_late u t₀ i (by omega) _ (by omega)) hi

end MobilityMatters.Papers.BlackHoleEmerging
