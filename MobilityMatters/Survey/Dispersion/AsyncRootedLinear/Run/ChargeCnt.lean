module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.GroupRoles

@[expose] public section

/-!
# Runs of `rootedRule`: the joint charge invariant, definitions (hub task 4095 split)

Definitions shared by the pieces of `rootedRule_chargeOk` (`Run/ChargeInv.lean`, hub task 4095): the two
counts (A) `CI.CntA`, (B) `CI.CntB` that give the charge (`CI.chargeOk_of_cnt`, proved in
`Run/ChargeInv.lean`), the auxiliary clauses (B') `CI.BPrime`, Q3 `CI.Q3`, `CI.DecDep`, and their
conjunction `CI.Joint`. They are meant to hold at every round `t ≥ t0` with an unsettled agent
(`CI.Uns`). Simulation (hub task 4095 notes, `ownscratch/lane1/4095/Q3.lean`, 760 runs, k ≤ 22, every
round after the start phase with an unsettled agent): (A), (B), (B'), Q3: 0 violations. The pending
designated member in (B') is needed: with settled witnesses only, (B') fails at k=4, seed 5,
schedule 0, t=27 (ack-to-execute window).

| source | Lean name | status |
|---|---|---|
| (definitions) no anchored helper; counts (A), (B); clauses (B'), Q3, DecDep; their conjunction; an unsettled agent exists | `CI.NoAnch`, `CI.CntA`, `CI.CntB`, `CI.BPrime`, `CI.Q3`, `CI.DecDep`, `CI.Joint`, `CI.Uns` | DEFINED |
| (helper) after the start phase an unsettled agent at `t + 1` was unsettled at `t` | `CI.uns_back` | PROVED |
| (helper) a settled agent or a helper never steps to role `2` (copies of the private helpers of `Run/GroupRoles.lean`) | `CI.walk_role`, `CI.execute_role`, `CI.stepSettled_role`, `CI.stepMember_role`, `CI.step_role13`, `CI.rootedRule_role13` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- No helper is anchored at `c` at round `t`. -/
def CI.NoAnch {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k) :
    Prop :=
  ∀ j, (R.lt t j).mem.data.val = 3 → (decode (R.lt t j).reg).fLab ≠ R.lab c + 2

/-- **Count invariant (A)**: a settled non-root has a parent record, `dep ≤ 1`, and at most one
settled agent with a parent has `dep = 0`. -/
def CI.CntA {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ c, (R.lt t c).mem.data.val = 1 → R.lab c ≠ 0 → 0 < (decode (R.lt t c).reg).par) ∧
  (∀ c, (R.lt t c).mem.data.val = 1 → (decode (R.lt t c).reg).dep ≤ 1) ∧
  (∀ c c', (R.lt t c).mem.data.val = 1 → (R.lt t c').mem.data.val = 1 →
    0 < (decode (R.lt t c).reg).par → 0 < (decode (R.lt t c').reg).par →
    (decode (R.lt t c).reg).dep = 0 → (decode (R.lt t c').reg).dep = 0 → c = c')

/-- **Count invariant (B)**: at most one settled agent with a parent and `dep = 1` has no anchored
helper. -/
def CI.CntB {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ c c', (R.lt t c).mem.data.val = 1 → (R.lt t c').mem.data.val = 1 →
    0 < (decode (R.lt t c).reg).par → 0 < (decode (R.lt t c').reg).par →
    (decode (R.lt t c).reg).dep = 1 → (decode (R.lt t c').reg).dep = 1 →
    CI.NoAnch R t c → CI.NoAnch R t c' → c = c'

/-- **Auxiliary clause (B')**: a settled agent with a parent, `dep = 1` and no anchored helper has a
child `x` anchored back at it (`par x = lab c + 1`, `fLab x = lab c + 2`, `dep x = 0`) that is settled or
is the pending designated member of a forward record in stage `DEC`. -/
def CI.BPrime {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ c, (R.lt t c).mem.data.val = 1 → 0 < (decode (R.lt t c).reg).par →
    (decode (R.lt t c).reg).dep = 1 → CI.NoAnch R t c →
    ∃ x, (decode (R.lt t x).reg).par = R.lab c + 1 ∧ (decode (R.lt t x).reg).fLab = R.lab c + 2 ∧
      (decode (R.lt t x).reg).dep = 0 ∧
      ((R.lt t x).mem.data.val = 1 ∨
        ((R.lt t x).mem.data.val = 2 ∧ (decode (R.lt t x).reg).stage = 4 ∧
          (decode (R.lt t x).reg).mode = 0 ∧ (decode (R.lt t x).reg).dkind = 2 ∧
          (decode (R.lt t x).reg).dnew = R.lab x + 1))

/-- **Auxiliary clause Q3 (Can-Vacate)**: no settled agent with a parent and `dep = 0` has, as its
port-`0` neighbour, the home of a helper whose anchor is itself a helper. -/
def CI.Q3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ y a b (p : Fin D), (R.lt t y).mem.data.val = 1 → 0 < (decode (R.lt t y).reg).par →
    (decode (R.lt t y).reg).dep = 0 → (R.lt t a).mem.data.val = 3 → (R.lt t b).mem.data.val = 3 →
    (decode (R.lt t a).reg).fLab = R.lab b + 2 → p.val = 0 → p.val < R.G.degree (R.pos t y) →
    R.G.nbr (R.pos t y) p ≠ home a

/-- **Auxiliary clause (DecDep)**: while the pending designated member of an acknowledged forward
record waits in stage `DEC`, every settled agent with a parent has `dep = 1`. -/
def CI.DecDep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ m, (R.lt t m).mem.data.val = 2 → (decode (R.lt t m).reg).stage = 4 →
    (decode (R.lt t m).reg).mode = 0 → (decode (R.lt t m).reg).dkind = 2 →
    (decode (R.lt t m).reg).dnew = R.lab m + 1 → TC.Acked R t m →
    ∀ c, (R.lt t c).mem.data.val = 1 → 0 < (decode (R.lt t c).reg).par →
      (decode (R.lt t c).reg).dep = 1

/-- **The joint charge invariant** at round `t` with ghost homes `home`. -/
def CI.Joint {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  CI.CntA R t ∧ CI.CntB R t ∧ CI.BPrime R t ∧ CI.Q3 R t home ∧ CI.DecDep R t

/-- Some agent is unsettled (role `2`) at round `t`. -/
def CI.Uns {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∃ i, (R.lt t i).mem.data.val = 2

/-- `walk` keeps the role (copy of the private `walk_role` of `Run/GroupRoles.lean`). -/
theorem CI.walk_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role := by
  unfold walk
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp

/-- `execute` keeps the role or settles the agent. -/
theorem CI.execute_role (me : View) : (execute me).role = me.role ∨ (execute me).role = 1 := by
  unfold execute
  dsimp only
  split_ifs <;> simp

/-- A settled agent steps to role `1` or `3`. -/
theorem CI.stepSettled_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).role = 1 ∨ (stepSettled deg revN me os).role = 3 := by
  unfold stepSettled
  dsimp only
  split
  · simp
  · split_ifs <;> simp

/-- A group member keeps its role or settles. -/
theorem CI.stepMember_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = me.role ∨ (stepMember deg revN me os).role = 1 := by
  unfold stepMember
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inl (CI.walk_role _ _ _ _)
    | exact CI.execute_role me
    | simp

/-- A settled agent or a helper steps to role `1` or `3`, never to role `2`. -/
theorem CI.step_role13 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : me.role = 1 ∨ me.role = 3) :
    (step deg revN me os).role = 1 ∨ (step deg revN me os).role = 3 := by
  rcases h with h | h
  · unfold step; rw [h]
    rcases CI.stepSettled_role deg revN me os with h1 | h1 <;> simp [h1]
  · unfold step; rw [h]
    rcases CI.stepMember_role deg revN me os with h1 | h1 <;> simp [h1, h]

/-- One activation of `rootedRule` maps role `1` or `3` to role `1` or `3`. -/
theorem CI.rootedRule_role13 {D deg : ℕ} (rv : Fin D → Fin D) (own : AMem rootedDs D)
    (others : Multiset (AMem rootedDs D))
    (h : own.mem.data.val = 1 ∨ own.mem.data.val = 3) :
    (rootedRule D deg rv own others).1.mem.data.val = 1 ∨
      (rootedRule D deg rv own others).1.mem.data.val = 3 := by
  have hs := CI.step_role13 deg (fun q => if h : q < D then (rv ⟨q, h⟩).val else 0) (viewOf own)
    (((others.map toKey).sort (· ≤ ·)).map fromKey) h
  have hfin : ∀ x : ℕ, (x = 1 ∨ x = 3) → (roleFin x).val = x := by
    intro x hx
    unfold roleFin
    rw [dite_eq_left (by unfold rootedDs; omega)]
  show (roleFin _).val = 1 ∨ (roleFin _).val = 3
  rw [hfin _ hs]
  exact hs

/-- **Unsettled agents are never created** after the start phase: an agent of role `2` at `t + 1`
implies one at `t` (settled agents step to role `1`/`3`, members keep their role or settle). -/
theorem CI.uns_back {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → CI.Uns R (t + 1) → CI.Uns R t := by
  rintro t ht ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rcases rootedRule_role_cases R hroot hinit t ht i with h | h | h
  · exfalso
    by_cases ha : i ∈ R.act t
    · have e : (R.lt (t + 1) i).mem.data.val = (rootedRule D (R.G.degree (R.pos t i))
          (R.G.rev (R.pos t i)) (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.mem.data.val := by
        rw [(R.hact t i ha).2]
      rcases CI.rootedRule_role13 (deg := R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
        (coLights (R.pos t) (R.lt t) i) (Or.inl h) with h1 | h1 <;> omega
    · rw [(R.hidle t i ha).2] at hi; omega
  · exact h
  · exfalso
    by_cases ha : i ∈ R.act t
    · have e : (R.lt (t + 1) i).mem.data.val = (rootedRule D (R.G.degree (R.pos t i))
          (R.G.rev (R.pos t i)) (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.mem.data.val := by
        rw [(R.hact t i ha).2]
      rcases CI.rootedRule_role13 (deg := R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
        (coLights (R.pos t) (R.lt t) i) (Or.inr h) with h1 | h1 <;> omega
    · rw [(R.hidle t i ha).2] at hi; omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
