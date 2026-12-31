module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule

@[expose] public section

/-!
# Invariants of the token-head rule at the rest rounds (hub task #2399, piece P1)

The rule is `tkRule` (`TriangleKKMSRule`), an **own variant** of [Kshemkalyani2025NearLinear]
Algorithms 1 to 7 with the helper probing and the levels of [Sudo2024NearLinear].  This file fixes the
definitions of the approved contract of hub task #2399 and proves its first piece: what holds at
the **rest rounds** `rest U = 9 U + 1` (after slot 0 of unit `U`), as long as no token has reached
pass 3 (`Pre R U`).

The proof follows the nine slots of one unit.  Slots 1 to 4 change only the probe fields (`fr`,
`run_probe`); in slot 5 a token leaves its settler (`slot5_node`), in slot 6 it arrives
(`slot6_visitor`, `slot6_home`), in slots 7 and 8 the zombies walk (`run_slot78`), and slot 0 settles
one agent at each occupied node without a settler and resolves the tokens (`slot0_node`).
`TokInv.step` is the one place where tokens are counted: they move, merge into larger ones, and rise.

| source | Lean name | status |
|---|---|---|
| contract of hub task #2399: rest rounds, groups, tokens, phases | `rest`, `Se`, `Zo`, `Hd`, `gp`, `Pre`, `Rest`, `TreeInv`, `Ready`, `Ph` | DEFINED |
| own variant, I1: at a rest round everybody is at the home of a settler, homes differ | `rest_inv` | PROVED |
| own variant, I1: homes stay, groups never decrease | `home_mono` | PROVED |
| own variant, I2: one token for each label, with the largest level of the label | `token_unique` | PROVED |
| own variant, I2: some token has the largest group | `max_token` | PROVED |
| the full invariant (port codes, passes, tokens) and its step over one unit | `Inv`, `inv_rest`, `run_unit` | PROVED |
| dispersion, stored tree, flag and time of [Kshemkalyani2025NearLinear], [Sudo2024NearLinear] | - | NOT STATED here (pieces P2 to P10) |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule

variable {w : GraphAgentInstance} {k : ℕ}

/-! ## Definitions (piece P1) -/

/-- The run starts with zero registers. -/
def Start (R : PhaseRun tkRule w k) : Prop :=
  ∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))
/-- The record of agent `i` in round `t`. -/
def rc (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : St := dec (R.lt t i).reg
/-- The rest round of unit `U`: the round after slot 0. -/
def rest (U : ℕ) : ℕ := 9 * U + 1
/-- `i` is a settler (not frozen). -/
def Se (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : Prop := (rc R t i).role = 2
/-- `i` is a zombie. -/
def Zo (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : Prop := (rc R t i).role = 1
/-- `i` is a settler that holds a token. -/
def Hd (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : Prop := Se R t i ∧ (rc R t i).head = true
/-- The group (level, label) of `i`, ordered lexicographically. -/
def gp (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : ℕ ×ₗ ℕ := toLex ((rc R t i).gl, (rc R t i).gb)
/-- The settler `j` lives behind the port with code `p` of the node of `i`. -/
def Nb (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) (p : ℕ) (j : Fin k) : Prop :=
  p ≤ w.G.degree (R.pos t i) ∧ Se R t j ∧
    ∃ q : Fin w.D, q.val + 1 = p ∧ R.pos t j = w.G.nbr (R.pos t i) q
/-- The code of the port that leads back through the port with code `p` of the node of `i`. -/
def bk (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) (p : ℕ) : ℕ :=
  if h : p - 1 < w.D then (w.G.rev (R.pos t i) ⟨p - 1, h⟩).val + 1 else 0
/-- A token is in pass 3 at the rest round of `U`. -/
def Pass3 (R : PhaseRun tkRule w k) (U : ℕ) : Prop := ∃ h, Hd R (rest U) h ∧ (rc R (rest U) h).pass = 3
/-- No token was in pass 3 before unit `U`. -/
def Pre (R : PhaseRun tkRule w k) (U : ℕ) : Prop := ∀ V < U, ¬ Pass3 R V
/-- No zombie is at the node of `h`. -/
def Lone (R : PhaseRun tkRule w k) (t : ℕ) (h : Fin k) : Prop := ∀ a, Zo R t a → R.pos t a ≠ R.pos t h
/-- A lone token whose next forward node is empty. -/
def Blocked (R : PhaseRun tkRule w k) (t : ℕ) (h : Fin k) : Prop :=
  Hd R t h ∧ Lone R t h ∧ ∃ p, p ≠ 0 ∧ p ≤ w.G.degree (R.pos t h) ∧ tgt (rc R t h) = some (p, true) ∧ ¬ ∃ j, Nb R t h p j
/-- A lone token whose next node is empty or in a larger group. -/
def Stuck (R : PhaseRun tkRule w k) (t : ℕ) (h : Fin k) : Prop :=
  Hd R t h ∧ Lone R t h ∧ ∃ p fw, p ≠ 0 ∧ p ≤ w.G.degree (R.pos t h) ∧
    tgt (rc R t h) = some (p, fw) ∧
    ∀ j, Nb R t h p j → gp R t h < gp R t j
/-- The zombies at the node of the settler `j` are weak, and `j` has no strong grave. -/
def Weak (R : PhaseRun tkRule w k) (t : ℕ) (j : Fin k) : Prop :=
  (rc R t j).grave < (rc R t j).gl ∧
    ∀ a, Zo R t a → R.pos t a = R.pos t j → (rc R t a).lvl < (rc R t j).gl
/-- The phase property `P(i)` at the rest round of `U`. -/
def Ph (R : PhaseRun tkRule w k) (i U : ℕ) : Prop :=
  (∀ a, Zo R (rest U) a → ∀ j, Se R (rest U) j → R.pos (rest U) j = R.pos (rest U) a →
    i < (rc R (rest U) j).gl) ∧
  ∀ h, Hd R (rest U) h → (rc R (rest U) h).gl ≤ i → Stuck R (rest U) h
/-- The parent of `i` is `j`, in the same group. -/
def Up (R : PhaseRun tkRule w k) (t : ℕ) (i j : Fin k) : Prop :=
  Nb R t i (rc R t i).par j ∧ gp R t j = gp R t i

/-- **I1.** The rest configuration. -/
structure Rest (R : PhaseRun tkRule w k) (t : ℕ) : Prop where
  role : ∀ i, Se R t i ∨ Zo R t i
  calm : ∀ i, (rc R t i).clk = t ∧ (rc R t i).tk = false ∧ (rc R t i).away = false ∧
    (rc R t i).frz = false ∧ (rc R t i).dn = false ∧ (rc R t i).xp = 0
  inj : ∀ i j, Se R t i → Se R t j → R.pos t i = R.pos t j → i = j
  host : ∀ i, ∃ j, Se R t j ∧ R.pos t j = R.pos t i

/-- **I3.** Parent and child ports inside the groups. -/
structure TreeInv (R : PhaseRun tkRule w k) (t : ℕ) : Prop where
  par : ∀ i, Se R t i → (rc R t i).par ≠ 0 → ∃ j, Nb R t i (rc R t i).par j ∧ gp R t i ≤ gp R t j
  kid : ∀ i, Se R t i → ∀ q, (rc R t i).kids.testBit q = true → ∃ j, Nb R t i (q + 1) j ∧
    gp R t i ≤ gp R t j ∧ (gp R t j = gp R t i → (rc R t j).par = bk R t i (q + 1))
  depth : ∃ d : Fin k → ℕ, ∀ i j, Se R t i → Up R t i j → d i = d j + 1
  bit : ∀ h i j, Hd R t h → Se R t i → gp R t i = gp R t h → Up R t i j →
    (rc R t j).kids.testBit (bk R t i (rc R t i).par - 1) = true ∨
    ((rc R t h).pass = 1 ∧ (Relation.ReflTransGen (Up R t) h i ∨
      ∃ x, Relation.ReflTransGen (Up R t) h x ∧ (rc R t x).par ≠ 0 ∧ ¬ ∃ y, Up R t x y))

/-- **The finished tree** at the start of pass 3, with the root `i₀`. -/
structure Ready (R : PhaseRun tkRule w k) (U : ℕ) (i₀ : Fin k) : Prop where
  pre : Pre R U
  se : ∀ i, Se R (rest U) i
  head : ∀ i, Hd R (rest U) i ↔ i = i₀
  one : ∀ i, gp R (rest U) i = gp R (rest U) i₀
  pass : (rc R (rest U) i₀).pass = 3
  cur : (rc R (rest U) i₀).cur = nextKid (w.G.degree (R.pos (rest U) i₀)) (rc R (rest U) i₀).kids 0
  bij : Function.Bijective (R.pos (rest U))
  tree : ∃ depth : Fin k → ℕ, ∀ i, (parOf w.D (R.lt (rest U) i) = none ↔ depth i = 0) ∧
    ∀ q, parOf w.D (R.lt (rest U) i) = some q → q.val < w.G.degree (R.pos (rest U) i) ∧
      ∃ j, R.pos (rest U) j = w.G.nbr (R.pos (rest U) i) q ∧ depth i = depth j + 1
  root : ∀ i, parOf w.D (R.lt (rest U) i) = none ↔ i = i₀
  kids : ∀ i (q : Fin w.D), q ∈ kidsOf w.D (R.lt (rest U) i) ↔
    q.val < w.G.degree (R.pos (rest U) i) ∧ ∃ j, R.pos (rest U) j = w.G.nbr (R.pos (rest U) i) q ∧
      parOf w.D (R.lt (rest U) j) = some (w.G.rev (R.pos (rest U) i) q)

/-! ## Reading a run -/

/-- The label never changes. -/
theorem label_eq (R : PhaseRun tkRule w k) : ∀ t i, (R.lt t i).label = some (R.lab i)
  | 0, i => R.label0 i
  | t + 1, i => by rw [(R.hstep t i).2]; exact label_eq R t i

/-- Agent `i` as its node mates read it in round `t`. -/
def ag (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : Ag := (R.lab i, rc R t i)

/-- The list of the agents at the node of `i`. -/
def al (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : List Ag :=
  ags (R.lt t i) (tCoLights (R.pos t) (R.lt t) i)

/-- The agent that the light of `i` shows is `i` with its record. -/
theorem agOf_lt (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : agOf (R.lt t i) = ag R t i := by
  simp [agOf, ag, rc, label_eq]

/-- Agents with the same label are the same agent. -/
theorem ag_inj (R : PhaseRun tkRule w k) {t t' : ℕ} {i j : Fin k}
    (h : (ag R t i).1 = (ag R t' j).1) : i = j := R.hlab h

/-- The lights at a node, the own one included. -/
theorem lights_eq (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) :
    R.lt t i ::ₘ tCoLights (R.pos t) (R.lt t) i =
      (Finset.univ.filter fun a => R.pos t a = R.pos t i).val.map (R.lt t) := by
  have h : (Finset.univ.filter fun a => R.pos t a = R.pos t i) =
      insert i (Finset.univ.filter fun a => a ≠ i ∧ R.pos t a = R.pos t i) := by
    ext a
    by_cases h : a = i <;> simp [h]
  rw [h, Finset.insert_val_of_notMem (by simp), Multiset.map_cons]
  rfl

/-- Agents at one node read the same list. -/
theorem al_congr (R : PhaseRun tkRule w k) {t : ℕ} {i j : Fin k} (h : R.pos t i = R.pos t j) :
    al R t i = al R t j := by
  unfold al ags
  rw [lights_eq, lights_eq, h]

/-- The list at the node of `i` holds exactly the agents of that node. -/
theorem mem_al (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} {a : Ag} :
    a ∈ al R t i ↔ ∃ j, R.pos t j = R.pos t i ∧ a = ag R t j := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_ags h
    rw [lights_eq] at hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨j, by simpa using hj, agOf_lt R t j⟩
  · rintro ⟨j, hj, rfl⟩
    unfold al ags
    rw [lights_eq]
    refine List.mem_map.mpr ⟨Nat.pair (R.lab j) (R.lt t j).reg, ?_, by simp [ag, rc]⟩
    rw [Multiset.mem_sort]
    exact Multiset.mem_map.mpr ⟨R.lt t j, Multiset.mem_map.mpr ⟨j, by simpa using hj, rfl⟩,
      by simp [label_eq]⟩

/-- The port with code `p` of the node `v` leads to `u`. -/
def Lead (w : GraphAgentInstance) (v : Fin w.n) (p : ℕ) (u : Fin w.n) : Prop :=
  p ≠ 0 ∧ p ≤ w.G.degree v ∧ ∃ q : Fin w.D, q.val + 1 = p ∧ w.G.nbr v q = u

/-- A port leads to one node. -/
theorem Lead.unique {v u u' : Fin w.n} {p : ℕ} (h : Lead w v p u) (h' : Lead w v p u') : u = u' := by
  obtain ⟨-, -, q, hq, rfl⟩ := h
  obtain ⟨-, -, q', hq', rfl⟩ := h'
  rw [show q = q' from Fin.ext (by omega)]

/-- A valid port code leads somewhere. -/
theorem exists_lead {v : Fin w.n} {p : ℕ} (h0 : p ≠ 0) (h : p ≤ w.G.degree v) :
    ∃ u, Lead w v p u :=
  ⟨_, h0, h, ⟨p - 1, by have := w.G.degree_le v; omega⟩, by simp only []; omega, rfl⟩

/-- What the rule computes for agent `i` in round `t`. -/
def co (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : St × ℕ :=
  core (w.G.degree (R.pos t i)) (ag R t i) (al R t i)

/-- **One round**: the agent stays with the new record, or goes through its port. -/
theorem step_any (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (hr : (rc R t i).role ≠ 3) :
    (rc R (t + 1) i = (co R t i).1 ∧ R.pos (t + 1) i = R.pos t i ∧
      ¬ ((co R t i).2 ≠ 0 ∧ (co R t i).2 ≤ w.G.degree (R.pos t i))) ∨
    ∃ e, rc R (t + 1) i = { (co R t i).1 with entry := e } ∧
      Lead w (R.pos t i) (co R t i).2 (R.pos (t + 1) i) ∧
      Lead w (R.pos (t + 1) i) e (R.pos t i) := by
  have hs := R.hstep t i
  have hD := w.G.degree_le (R.pos t i)
  have hc : core (w.G.degree (R.pos t i)) (agOf (R.lt t i))
      (ags (R.lt t i) (tCoLights (R.pos t) (R.lt t) i)) = co R t i := by rw [agOf_lt]; rfl
  unfold rc at hr
  simp only [tkRule, hr, ↓reduceIte, hc] at hs
  by_cases h : (co R t i).2 ≠ 0 ∧ (co R t i).2 ≤ w.G.degree (R.pos t i)
  · have h' : (co R t i).2 ≠ 0 ∧ (co R t i).2 ≤ w.G.degree (R.pos t i) ∧
        (co R t i).2 - 1 < w.D := ⟨h.1, h.2, by omega⟩
    rw [dite_eq_left h'] at hs
    right
    have hv : (⟨(co R t i).2 - 1, h'.2.2⟩ : Fin w.D).val < w.G.degree (R.pos t i) := by
      show (co R t i).2 - 1 < _
      omega
    have hp : R.pos (t + 1) i = w.G.nbr (R.pos t i) ⟨(co R t i).2 - 1, h'.2.2⟩ := hs.1
    refine ⟨_, ?_, ⟨h.1, h.2, ⟨(co R t i).2 - 1, h'.2.2⟩, by simp only []; omega, hp.symm⟩,
      ?_, ?_, w.G.rev (R.pos t i) ⟨(co R t i).2 - 1, h'.2.2⟩, rfl, ?_⟩
    · show dec (R.lt (t + 1) i).reg = _
      rw [hs.2]
      exact dec_enc _
    · omega
    · rw [hp]
      exact w.G.rev_valid _ _ hv
    · rw [hp]
      exact w.G.rev_spec _ _ hv
  · rw [dite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)] at hs
    left
    refine ⟨?_, hs.1, h⟩
    show dec (R.lt (t + 1) i).reg = _
    rw [hs.2]
    exact dec_enc _

/-- An agent for which the rule gives port code `0` stays with its new record. -/
theorem step_stay (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (hr : (rc R t i).role ≠ 3) {m : St}
    (h : co R t i = (m, 0)) : rc R (t + 1) i = m ∧ R.pos (t + 1) i = R.pos t i := by
  rcases step_any R hr with ⟨h1, h2, -⟩ | ⟨e, -, h2, -⟩
  · rw [h] at h1
    exact ⟨h1, h2⟩
  · rw [h] at h2
    exact absurd rfl h2.1

/-- An agent for which the rule gives a valid port goes through it and knows the way back. -/
theorem step_go (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (hr : (rc R t i).role ≠ 3) {m : St}
    {p : ℕ} {u : Fin w.n} (h : co R t i = (m, p)) (hl : Lead w (R.pos t i) p u) :
    ∃ e, rc R (t + 1) i = { m with entry := e } ∧ R.pos (t + 1) i = u ∧
      Lead w u e (R.pos t i) := by
  rcases step_any R hr with ⟨-, -, h2⟩ | ⟨e, h1, h2, h3⟩
  · rw [h] at h2
    exact absurd ⟨hl.1, hl.2.1⟩ h2
  · rw [h] at h1 h2
    have := h2.unique hl
    exact ⟨e, h1, this, this ▸ h3⟩

/-! ## Lists of agents -/

/-- Nothing is picked only from the empty list. -/
theorem pick_none {r : Ag → Ag → Bool} {l : List Ag} (h : pick r l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l =>
    unfold pick at h
    split at h <;> simp at h

/-- The picked element has the largest key. -/
theorem pick_max {r : Ag → Ag → Bool} (f : Ag → ℕ ×ₗ ℕ) (hr : ∀ a b, r a b = true ↔ f b < f a) :
    ∀ {l : List Ag} {a : Ag}, pick r l = some a → ∀ x ∈ l, f x ≤ f a
  | [], _, _, x, hx => by simp at hx
  | y :: l, a, h, x, hx => by
    cases hp : pick r l with
    | none =>
      simp only [pick, hp, Option.some.injEq] at h
      rw [pick_none hp] at hx
      simp only [List.mem_singleton] at hx
      rw [hx, h]
    | some b =>
      have ih := pick_max f hr hp
      simp only [pick, hp, Option.some.injEq] at h
      by_cases hc : r b y = true
      · simp only [hc, ↓reduceIte] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ((hr _ _).mp hc).le
        · exact ih x hx
      · simp only [hc] at h
        have h : y = a := h
        subst h
        have hb : f b ≤ f y := not_lt.mp fun hlt => hc ((hr _ _).mpr hlt)
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact (ih x hx).trans hb

/-- `glt` is the lexicographic order. -/
theorem glt_iff {a b c d : ℕ} : glt a b c d = true ↔ toLex (a, b) < toLex (c, d) := by
  simp [glt, Prod.Lex.lt_iff]

/-- `tokGt` compares the carried tokens lexicographically. -/
theorem tokGt_iff (a b : Ag) :
    tokGt a b = true ↔ toLex (b.2.tl, b.2.tb) < toLex (a.2.tl, a.2.tb) := glt_iff

/-- A settler that is at home. -/
def Ho (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : Prop := Se R t i ∧ (rc R t i).away = false

/-- `home` reads: a settler that is not away. -/
theorem home_ag (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} :
    home (ag R t i) = true ↔ Ho R t i := by
  simp [home, isS, ag, Ho, Se]

/-- Without `psi` no settler at the node is at home. -/
theorem psi_none (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (h : psi (al R t i) = none)
    {j : Fin k} (hj : R.pos t j = R.pos t i) : ¬ Ho R t j := fun hh => by
  have := List.find?_eq_none.mp h (ag R t j) ((mem_al R).mpr ⟨j, hj, rfl⟩)
  exact this ((home_ag R).mpr hh)

/-- `psi` finds a settler at home at the node. -/
theorem psi_some (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} {s : Ag}
    (h : psi (al R t i) = some s) : ∃ j, R.pos t j = R.pos t i ∧ s = ag R t j ∧ Ho R t j := by
  obtain ⟨j, hj, rfl⟩ := (mem_al R).mp (psi_mem h)
  exact ⟨j, hj, rfl, (home_ag R).mp (List.find?_some h)⟩

/-- The settler at home that `psi` finds, when homes are different. -/
theorem psi_eq (R : PhaseRun tkRule w k) {t : ℕ} {i j : Fin k} (hj : R.pos t j = R.pos t i)
    (hh : Ho R t j) (hu : ∀ a, R.pos t a = R.pos t j → Ho R t a → a = j) :
    psi (al R t i) = some (ag R t j) := by
  cases h : psi (al R t i) with
  | none => exact absurd hh (psi_none R h hj)
  | some s =>
    obtain ⟨a, ha, rfl, hho⟩ := psi_some R h
    rw [hu a (ha.trans hj.symm) hho]

/-! ## Tokens -/

/-- Agent `i` holds a token (a settler with `head`) or carries one (an agent without a home). -/
def Tkn (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : Prop :=
  Hd R t i ∨ ((rc R t i).role ≤ 1 ∧ (rc R t i).tk = true)

/-- The group of the token of `i`. -/
def tg (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : ℕ ×ₗ ℕ :=
  if (rc R t i).role = 2 then gp R t i else toLex ((rc R t i).tl, (rc R t i).tb)

/-- The token group of a settler is its group. -/
theorem tg_se (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (h : Se R t i) :
    tg R t i = gp R t i := ite_eq_left h

/-- The token group of an agent without a home is the carried one. -/
theorem tg_zo (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (h : (rc R t i).role ≤ 1) :
    tg R t i = toLex ((rc R t i).tl, (rc R t i).tb) := ite_eq_right (by omega)

/-- **I2.** One token for each label; it has the largest level of its label; the labels are those of
settlers; and every group is at most the group of some token. -/
structure TokInv (R : PhaseRun tkRule w k) (t : ℕ) : Prop where
  uniq : ∀ i j, Tkn R t i → Tkn R t j → (ofLex (tg R t i)).2 = (ofLex (tg R t j)).2 → i = j
  dom : ∀ i j, Tkn R t i → Se R t j → (ofLex (gp R t j)).2 = (ofLex (tg R t i)).2 →
    gp R t j ≤ tg R t i
  labS : ∀ j, Se R t j → ∃ a, Se R t a ∧ (ofLex (gp R t j)).2 = R.lab a
  labT : ∀ i, Tkn R t i → ∃ a, Se R t a ∧ (ofLex (tg R t i)).2 = R.lab a
  max : ∀ j, Se R t j → ∃ i, Tkn R t i ∧ gp R t j ≤ tg R t i

/-- A token that is at least as large as every other token. -/
theorem exists_top (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (h : Tkn R t i) :
    ∃ x, Tkn R t x ∧ ∀ y, Tkn R t y → tg R t y ≤ tg R t x := by
  classical
  obtain ⟨x, hx, hm⟩ := Finset.exists_max_image (Finset.univ.filter fun a => Tkn R t a) (tg R t)
    ⟨i, by simpa using h⟩
  exact ⟨x, by simpa using hx, fun y hy => hm y (by simpa using hy)⟩

/-- **One round keeps I2**, when tokens only move, merge into larger ones and rise, new tokens carry
the label of a new settler, and the largest token survives. -/
theorem TokInv.step {R : PhaseRun tkRule w k} {t t' : ℕ} (h : TokInv R t)
    (Dst : Fin k → Fin k → Prop) (hD : ∀ x i j, Dst x i → Dst x j → i = j)
    (hS : ∀ j, Se R t j → Se R t' j)
    (hg : ∀ j, Se R t' j → (Se R t j ∧ gp R t' j = gp R t j) ∨ Hd R t' j)
    (hT : ∀ i, Tkn R t' i → (∃ x, Tkn R t x ∧ Dst x i ∧
        (ofLex (tg R t x)).2 = (ofLex (tg R t' i)).2 ∧ tg R t x ≤ tg R t' i) ∨
      (¬ Se R t i ∧ Se R t' i ∧ (ofLex (tg R t' i)).2 = R.lab i))
    (hM : ∀ x, Tkn R t x → (∀ y, Tkn R t y → tg R t y ≤ tg R t x) →
      (∀ j, Se R t j → gp R t j ≤ tg R t x) → ∃ i, Tkn R t' i ∧ tg R t x ≤ tg R t' i) :
    TokInv R t' := by
  have huniq : ∀ i j, Tkn R t' i → Tkn R t' j →
      (ofLex (tg R t' i)).2 = (ofLex (tg R t' j)).2 → i = j := by
    intro i j hi hj he
    rcases hT i hi with ⟨x, hx, hxi, hxb, -⟩ | ⟨hni, -, hil⟩ <;>
      rcases hT j hj with ⟨y, hy, hyj, hyb, -⟩ | ⟨hnj, -, hjl⟩
    · have := h.uniq x y hx hy (hxb.trans (he.trans hyb.symm))
      subst this
      exact hD x i j hxi hyj
    · obtain ⟨a, ha, hal⟩ := h.labT x hx
      have := R.hlab (hal.symm.trans (hxb.trans (he.trans hjl)))
      exact absurd (this ▸ ha) hnj
    · obtain ⟨a, ha, hal⟩ := h.labT y hy
      have := R.hlab (hal.symm.trans (hyb.trans (he.symm.trans hil)))
      exact absurd (this ▸ ha) hni
    · exact R.hlab (hil.symm.trans (he.trans hjl))
  refine ⟨huniq, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj he
    rcases hg j hj with ⟨hj0, hgj⟩ | hh
    · rw [hgj] at he ⊢
      rcases hT i hi with ⟨x, hx, -, hxb, hle⟩ | ⟨hni, -, hil⟩
      · exact (h.dom x j hx hj0 (he.trans hxb.symm)).trans hle
      · obtain ⟨a, ha, hal⟩ := h.labS j hj0
        have := R.hlab (hal.symm.trans (he.trans hil))
        exact absurd (this ▸ ha) hni
    · rw [← tg_se R hj] at he ⊢
      rw [huniq j i (Or.inl hh) hi he]
  · intro j hj
    rcases hg j hj with ⟨hj0, hgj⟩ | hh
    · obtain ⟨a, ha, hal⟩ := h.labS j hj0
      exact ⟨a, hS a ha, by rw [hgj]; exact hal⟩
    · rw [← tg_se R hj]
      rcases hT j (Or.inl hh) with ⟨x, hx, -, hxb, -⟩ | ⟨-, hs, hl⟩
      · obtain ⟨a, ha, hal⟩ := h.labT x hx
        exact ⟨a, hS a ha, hxb.symm.trans hal⟩
      · exact ⟨j, hs, hl⟩
  · intro i hi
    rcases hT i hi with ⟨x, hx, -, hxb, -⟩ | ⟨-, hs, hl⟩
    · obtain ⟨a, ha, hal⟩ := h.labT x hx
      exact ⟨a, hS a ha, hxb.symm.trans hal⟩
    · exact ⟨i, hs, hl⟩
  · intro j hj
    rcases hg j hj with ⟨hj0, hgj⟩ | hh
    · obtain ⟨i, hi, hle⟩ := h.max j hj0
      obtain ⟨x, hx, hxm⟩ := exists_top R hi
      obtain ⟨i', hi', hle'⟩ := hM x hx hxm fun j' hj' => by
        obtain ⟨y, hy, hly⟩ := h.max j' hj'
        exact hly.trans (hxm y hy)
      exact ⟨i', hi', by rw [hgj]; exact (hle.trans (hxm i hi)).trans hle'⟩
    · exact ⟨j, Or.inl hh, (tg_se R hj).ge⟩

/-- A round in which no token and no group changes keeps I2. -/
theorem TokInv.same {R : PhaseRun tkRule w k} {t t' : ℕ} (h : TokInv R t)
    (hS : ∀ i, Se R t' i ↔ Se R t i) (hg : ∀ i, gp R t' i = gp R t i)
    (hT : ∀ i, Tkn R t' i ↔ Tkn R t i) (ht : ∀ i, Tkn R t i → tg R t' i = tg R t i) :
    TokInv R t' :=
  h.step (fun x i => x = i) (fun _ _ _ h1 h2 => h1.symm.trans h2) (fun j hj => (hS j).mpr hj)
    (fun j hj => Or.inl ⟨(hS j).mp hj, hg j⟩)
    (fun i hi => Or.inl ⟨i, (hT i).mp hi, rfl, by rw [ht i ((hT i).mp hi)],
      (ht i ((hT i).mp hi)).ge⟩)
    (fun x hx _ _ => ⟨x, (hT x).mpr hx, (ht x hx).ge⟩)

/-! ## The full invariant of the rest rounds -/

/-- The stored port codes of a settler at a node of degree `d` are valid. -/
structure Bd (d : ℕ) (s : St) : Prop where
  hlp : s.hlp ≤ d
  nxt : s.nxt ≤ d
  cur : s.cur ≤ d
  par : s.par ≤ d
  chk : s.chk ≤ d

/-- **I1 and I2 with the port codes and the passes**: what one unit needs and gives back. -/
structure Inv (R : PhaseRun tkRule w k) (t : ℕ) : Prop where
  rest : Rest R t
  bd : ∀ i, Se R t i → Bd (w.G.degree (R.pos t i)) (rc R t i)
  ent : ∀ i, Zo R t i → (rc R t i).entry ≤ w.G.degree (R.pos t i)
  pass : ∀ i, Hd R t i → (rc R t i).pass ≤ 3
  tok : TokInv R t

/-- Nobody is frozen under the invariant. -/
theorem Inv.ne3 {R : PhaseRun tkRule w k} {t : ℕ} (h : Inv R t) (i : Fin k) :
    (rc R t i).role ≠ 3 := by
  rcases h.rest.role i with h | h
  · unfold Se at h; omega
  · unfold Zo at h; omega

/-- `isS` reads: a settler. -/
theorem isS_ag (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} :
    isS (ag R t i) = true ↔ Se R t i := by simp [isS, ag, Se]

/-- `awayS` reads: a settler that is away. -/
theorem awayS_ag (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} :
    awayS (ag R t i) = true ↔ Se R t i ∧ (rc R t i).away = true := by simp [awayS, isS, ag, Se]

/-- `isZ` reads: an agent without a home. -/
theorem isZ_ag (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} :
    isZ (ag R t i) = true ↔ (rc R t i).role ≤ 1 := decide_eq_true_iff

/-! ## Slots 1 to 4: the probe frame -/

/-- The record without the fields that the probe (slots 1 to 4) changes. -/
def fr (s : St) : St :=
  { s with
    clk := 0, entry := 0, away := false, hlp := 0, nxt := 0, chk := 0, pdone := false
    hport := 0, xp := 0, xl := 0, xb := 0, found := false }

/-- Reading a field that the probe does not change. -/
theorem fr_get {α : Type*} {s s' : St} (h : fr s = fr s') (f : St → α) (hf : ∀ s, f (fr s) = f s) :
    f s = f s' := by rw [← hf s, h, hf s']

/-- The slots 1 to 4 change only the fields of the probe, and advance the clock. -/
theorem core_fr {deg : ℕ} {me : Ag} {l : List Ag} (h1 : 1 ≤ me.2.clk % 9) (h4 : me.2.clk % 9 ≤ 4) :
    fr (core deg me l).1 = fr me.2 ∧ (core deg me l).1.clk = me.2.clk + 1 := by
  have p2 : fr (prep2 me) = fr me.2 ∧ (prep2 me).clk = me.2.clk + 1 := by
    unfold prep2; split <;> exact ⟨rfl, rfl⟩
  have l2 : fr (leave2 me (prep2 me)).1 = fr me.2 ∧ (leave2 me (prep2 me)).1.clk = me.2.clk + 1 := by
    unfold leave2; split
    · exact p2
    · exact p2
  unfold core
  split
  · omega
  split
  · unfold slot1; split <;> exact ⟨rfl, rfl⟩
  split
  · unfold slot2
    split
    · exact l2
    · split
      · exact l2
      · split
        · split
          · exact p2
          · exact l2
        · split
          · exact p2
          · exact p2
  split
  · unfold slot3
    split
    · exact ⟨rfl, rfl⟩
    · split
      · split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  split
  · unfold slot4
    split
    · split <;> exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  · omega

/-- **The probe frame** from the rest round `T` to the round `t`. -/
structure Pr (R : PhaseRun tkRule w k) (T t : ℕ) : Prop where
  clk : ∀ i, (rc R t i).clk = t
  fr : ∀ i, fr (rc R t i) = fr (rc R T i)
  bd : ∀ i, Se R T i → (rc R t i).hlp ≤ w.G.degree (R.pos T i) ∧
    (rc R t i).nxt ≤ w.G.degree (R.pos T i) ∧ (rc R t i).chk ≤ w.G.degree (R.pos T i)

/-- The probe keeps the roles. -/
theorem Pr.role {R : PhaseRun tkRule w k} {T t : ℕ} (h : Pr R T t) (i : Fin k) :
    (rc R t i).role = (rc R T i).role := fr_get (h.fr i) St.role fun _ => rfl

/-- The probe keeps the heads. -/
theorem Pr.head {R : PhaseRun tkRule w k} {T t : ℕ} (h : Pr R T t) (i : Fin k) :
    (rc R t i).head = (rc R T i).head := fr_get (h.fr i) St.head fun _ => rfl

/-- The probe keeps the groups. -/
theorem Pr.gp {R : PhaseRun tkRule w k} {T t : ℕ} (h : Pr R T t) (i : Fin k) :
    gp R t i = gp R T i := by
  have h1 := fr_get (h.fr i) St.gl fun _ => rfl
  have h2 := fr_get (h.fr i) St.gb fun _ => rfl
  have h1 : (rc R t i).gl = (rc R T i).gl := h1
  have h2 : (rc R t i).gb = (rc R T i).gb := h2
  simp only [TriangleKKMSInv.gp, h1, h2]

/-- The probe frame holds at its start. -/
theorem Inv.pr {R : PhaseRun tkRule w k} {T : ℕ} (h : Inv R T) : Pr R T T :=
  ⟨fun i => (h.rest.calm i).1, fun _ => rfl,
    fun i hi => ⟨(h.bd i hi).hlp, (h.bd i hi).nxt, (h.bd i hi).chk⟩⟩

/-- One slot of the probe keeps the frame, when the port codes stay valid. -/
theorem Pr.succ {R : PhaseRun tkRule w k} {T t : ℕ} (h : Pr R T t) (h1 : 1 ≤ t % 9) (h4 : t % 9 ≤ 4)
    (h3 : ∀ i, (rc R T i).role ≠ 3)
    (hb : ∀ i, Se R T i → (rc R (t + 1) i).hlp ≤ w.G.degree (R.pos T i) ∧
      (rc R (t + 1) i).nxt ≤ w.G.degree (R.pos T i) ∧
      (rc R (t + 1) i).chk ≤ w.G.degree (R.pos T i)) : Pr R T (t + 1) := by
  have key : ∀ i, TriangleKKMSInv.fr (rc R (t + 1) i) = TriangleKKMSInv.fr (rc R T i) ∧
      (rc R (t + 1) i).clk = t + 1 := by
    intro i
    have hc : (ag R t i).2.clk = t := h.clk i
    have hf := core_fr (deg := w.G.degree (R.pos t i)) (me := ag R t i) (l := al R t i)
      (by rw [hc]; exact h1) (by rw [hc]; exact h4)
    rw [hc] at hf
    have hf1 := hf.1.trans (h.fr i)
    rcases step_any R (t := t) (i := i) (by rw [h.role]; exact h3 i) with ⟨e, -, -⟩ | ⟨p, e, -, -⟩
    · rw [e]; exact ⟨hf1, hf.2⟩
    · rw [e]; exact ⟨hf1, hf.2⟩
  exact ⟨fun i => (key i).2, fun i => (key i).1, hb⟩

/-- Where an agent with home `H` is before slot 2. -/
def J2 (w : GraphAgentInstance) (H v : Fin w.n) (s : St) : Prop :=
  (s.role = 1 ∧ v = H ∧ s.away = false ∧ s.entry ≤ w.G.degree v) ∨
  (s.role = 2 ∧ s.away = false ∧ v = H) ∨ (s.role = 2 ∧ s.away = true ∧ Lead w v s.entry H)

/-- Where an agent with home `H` is before slot 3. -/
def J3 (w : GraphAgentInstance) (H v : Fin w.n) (s : St) : Prop :=
  (s.role = 1 ∧ s.away = false ∧ s.entry ≤ w.G.degree v ∧ s.xp = 0 ∧ v = H) ∨
  (s.role = 1 ∧ s.away = false ∧ s.xp ≠ 0 ∧ s.xp ≤ w.G.degree H ∧ Lead w v s.entry H) ∨
  (s.role = 2 ∧ s.away = false ∧ s.xp = 0 ∧ v = H) ∨
  (s.role = 2 ∧ s.away = true ∧ s.xp = 0 ∧ probing s = false ∧ Lead w v s.hport H) ∨
  (s.role = 2 ∧ s.away = true ∧ s.xp ≠ 0 ∧ s.xp ≤ w.G.degree H ∧ probing s = true ∧
    Lead w v s.entry H) ∨
  (s.role = 2 ∧ s.away = true ∧ s.xp ≠ 0 ∧ probing s = false ∧
    ∃ x, s.xp ≤ w.G.degree x ∧ Lead w v s.entry x ∧ Lead w x s.hport H)

/-- Where an agent with home `H` is before slot 4. -/
def J4 (w : GraphAgentInstance) (H v : Fin w.n) (s : St) : Prop :=
  s.xp ≤ w.G.degree v ∧
  ((s.role = 1 ∧ s.away = false ∧ s.entry ≤ w.G.degree v ∧ v = H) ∨
  (s.role = 2 ∧ s.away = false ∧ v = H) ∨
  (s.role = 2 ∧ s.away = true ∧ probing s = true ∧ v = H) ∨
  (s.role = 2 ∧ s.away = true ∧ probing s = false ∧ Lead w v s.hport H))

/-- Everybody is back before slot 5. -/
def J5 (w : GraphAgentInstance) (H v : Fin w.n) (s : St) : Prop :=
  v = H ∧ s.away = false ∧ s.xp = 0 ∧ (s.role = 1 → s.entry ≤ w.G.degree v)

/-- **Slot 1**: the helpers are at the node behind their port, the others at home. -/
theorem run_slot1 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) :
    Pr R T (T + 1) ∧ ∀ i, J2 w (R.pos T i) (R.pos (T + 1) i) (rc R (T + 1) i) := by
  have h3 := hI.ne3
  have key : ∀ i, J2 w (R.pos T i) (R.pos (T + 1) i) (rc R (T + 1) i) ∧
      (rc R (T + 1) i).hlp = (rc R T i).hlp ∧ (rc R (T + 1) i).nxt = (rc R T i).nxt ∧
      (rc R (T + 1) i).chk = (rc R T i).chk := by
    intro i
    obtain ⟨hc, -, ha, -⟩ := hI.rest.calm i
    have hco : co R T i = slot1 (ag R T i) := by
      have : (ag R T i).2.clk % 9 = 1 := by show (rc R T i).clk % 9 = 1; rw [hc]; exact h9
      simp [co, core, this]
    rcases hI.rest.role i with hs | hz
    · by_cases hh : (rc R T i).hlp = 0
      · have : co R T i = (tick (rc R T i), 0) := by
          rw [hco]; unfold slot1; rw [ite_eq_right (fun h => h.2 hh)]; rfl
        obtain ⟨e1, e2⟩ := step_stay R (h3 i) this
        rw [e1, e2]
        exact ⟨Or.inr (Or.inl ⟨hs, ha, rfl⟩), rfl, rfl, rfl⟩
      · have : co R T i = ({ tick (rc R T i) with away := true }, (rc R T i).hlp) := by
          rw [hco]; unfold slot1; rw [ite_eq_left ⟨(isS_ag R).mpr hs, hh⟩]; rfl
        obtain ⟨u, hu⟩ := exists_lead hh (hI.bd i hs).hlp
        obtain ⟨e, e1, e2, e3⟩ := step_go R (h3 i) this hu
        rw [e1, e2]
        exact ⟨Or.inr (Or.inr ⟨hs, rfl, e3⟩), rfl, rfl, rfl⟩
    · have : co R T i = (tick (rc R T i), 0) := by
        rw [hco]; unfold slot1
        rw [ite_eq_right (fun h => by have := (isS_ag R).mp h.1; unfold Se Zo at *; omega)]; rfl
      obtain ⟨e1, e2⟩ := step_stay R (h3 i) this
      rw [e1, e2]
      exact ⟨Or.inl ⟨hz, rfl, ha, hI.ent i hz⟩, rfl, rfl, rfl⟩
  refine ⟨hI.pr.succ (by omega) (by omega) h3 fun i hi => ?_, fun i => (key i).1⟩
  obtain ⟨-, a, b, c⟩ := key i
  rw [a, b, c]
  exact hI.pr.bd i hi

/-- The missing port is one of the checked ports. -/
theorem miss_le (l : List Ag) (s : Ag) : miss l s ≤ s.2.chk := firstMiss_le _ _

/-- The four outcomes of slot 2. -/
theorem slot2_cases (deg : ℕ) (me : Ag) (l : List Ag) :
    slot2 deg me l = leave2 me (prep2 me) ∨
    (∃ s, psi l = some s ∧ home me = true ∧
      slot2 deg me l = ({ prep2 me with pdone := true, nxt := miss l s }, 0)) ∨
    ∃ s, psi l = some s ∧ probing s.2 = true ∧ (isZ me = true ∨ same me s = true) ∧
      (slot2 deg me l = (prep2 me, 0) ∨
        ∃ p, p ≠ 0 ∧ p ≤ deg ∧ slot2 deg me l = ({ prep2 me with
          xp := p, xl := s.2.gl, xb := s.2.gb, found := false
          away := (prep2 me).away || isS me }, p)) := by
  unfold slot2
  split
  · exact Or.inl rfl
  · rename_i s hs
    split
    · exact Or.inl rfl
    · rename_i hp
      have hp' : probing s.2 = true ∧ (isZ me = true ∨ same me s = true) := by
        cases h1 : probing s.2 <;> cases h2 : isZ me <;> cases h3 : same me s <;> simp_all
      split
      · split
        · rename_i hh
          exact Or.inr (Or.inl ⟨s, hs, hh, rfl⟩)
        · exact Or.inl rfl
      · refine Or.inr (Or.inr ⟨s, hs, hp'.1, hp'.2, ?_⟩)
        split
        · rename_i hle
          exact Or.inr ⟨_, by omega, hle, rfl⟩
        · exact Or.inl rfl

/-- **Slot 2**: explorers are one edge away; every settler still knows its way home. -/
theorem run_slot2 (R : PhaseRun tkRule w k) {T t : ℕ} (hI : Inv R T) (h9 : t % 9 = 2)
    (hP : Pr R T t) (hJ : ∀ i, J2 w (R.pos T i) (R.pos t i) (rc R t i)) :
    Pr R T (t + 1) ∧ ∀ i, J3 w (R.pos T i) (R.pos (t + 1) i) (rc R (t + 1) i) := by
  have h3 := hI.ne3
  have hho : ∀ i, Ho R t i → R.pos t i = R.pos T i := by
    intro i hi
    rcases hJ i with h | h | h
    · exact h.2.1
    · exact h.2.2
    · rw [hi.2] at h; simp at h
  have hse : ∀ i, Se R t i ↔ Se R T i := fun i => by unfold Se; rw [hP.role]
  have key : ∀ i, J3 w (R.pos T i) (R.pos (t + 1) i) (rc R (t + 1) i) ∧
      ((rc R (t + 1) i).hlp = (rc R t i).hlp ∨ (rc R (t + 1) i).hlp = 0) ∧
      ((rc R (t + 1) i).nxt = (rc R t i).nxt ∨ (rc R (t + 1) i).nxt ≤ (rc R t i).chk) ∧
      (rc R (t + 1) i).chk = (rc R t i).chk := by
    intro i
    have h3' : (rc R t i).role ≠ 3 := by rw [hP.role]; exact h3 i
    have hco : co R t i = slot2 (w.G.degree (R.pos t i)) (ag R t i) (al R t i) := by
      have : (ag R t i).2.clk % 9 = 2 := by show (rc R t i).clk % 9 = 2; rw [hP.clk]; exact h9
      simp [co, core, this]
    have hcs := slot2_cases (w.G.degree (R.pos t i)) (ag R t i) (al R t i)
    rw [← hco] at hcs
    rcases hJ i with ⟨hz, hpos, haw, hen⟩ | ⟨hs, haw, hpos⟩ | ⟨hs, haw, hl⟩
    · -- a zombie
      have hnS : ¬ Se R t i := by unfold Se; omega
      have hprep : prep2 (ag R t i) = { tick (rc R t i) with xp := 0 } := by
        unfold prep2; rw [ite_eq_right (fun h => hnS ((awayS_ag R).mp h).1)]; rfl
      have hisS : isS (ag R t i) = false := by
        rw [← Bool.not_eq_true, isS_ag]; exact hnS
      have stay : ∀ m : St, co R t i = (m, 0) → m = { tick (rc R t i) with xp := 0 } →
          J3 w (R.pos T i) (R.pos (t + 1) i) (rc R (t + 1) i) ∧
          ((rc R (t + 1) i).hlp = (rc R t i).hlp ∨ (rc R (t + 1) i).hlp = 0) ∧
          ((rc R (t + 1) i).nxt = (rc R t i).nxt ∨ (rc R (t + 1) i).nxt ≤ (rc R t i).chk) ∧
          (rc R (t + 1) i).chk = (rc R t i).chk := by
        intro m hm hmm
        subst hmm
        obtain ⟨e1, e2⟩ := step_stay R h3' hm
        rw [e1, e2]
        exact ⟨Or.inl ⟨hz, haw, hen, rfl, hpos⟩, Or.inl rfl, Or.inl rfl, rfl⟩
      rcases hcs with hc | ⟨s, -, hh, -⟩ | ⟨s, -, -, -, hc | ⟨p, hp0, hpd, hc⟩⟩
      · refine stay _ (hc.trans ?_) hprep
        unfold leave2; rw [ite_eq_right (fun h => hnS ((awayS_ag R).mp h).1)]
      · exact absurd ((home_ag R).mp hh).1 hnS
      · exact stay _ hc hprep
      · obtain ⟨u, hu⟩ := exists_lead hp0 hpd
        obtain ⟨e, e1, e2, e3⟩ := step_go R h3' hc hu
        rw [hprep, hisS] at e1
        rw [e1, e2]
        rw [hpos] at e3 hpd
        exact ⟨Or.inr (Or.inl ⟨hz, by simp [tick, haw], hp0, hpd, e3⟩), Or.inl rfl, Or.inl rfl, rfl⟩
    · -- a settler at home
      have hnA : ¬ awayS (ag R t i) = true := fun h => by
        have := ((awayS_ag R).mp h).2; rw [haw] at this; simp at this
      have hprep : prep2 (ag R t i) = { tick (rc R t i) with xp := 0 } := by
        unfold prep2; rw [ite_eq_right hnA]; rfl
      have hisS : isS (ag R t i) = true := (isS_ag R).mpr hs
      have hown : ∀ s, psi (al R t i) = some s → s = ag R t i := by
        intro s hs'
        obtain ⟨j, hj, rfl, hh⟩ := psi_some R hs'
        rw [hI.rest.inj j i ((hse j).mp hh.1) ((hse i).mp hs)
          ((hho j hh).symm.trans (hj.trans hpos))]
      rcases hcs with hc | ⟨s, hps, hh, hc⟩ | ⟨s, hps, hpr, -, hc | ⟨p, hp0, hpd, hc⟩⟩
      · have hc' : co R t i = ({ tick (rc R t i) with xp := 0 }, 0) := by
          rw [hc]; unfold leave2; rw [ite_eq_right hnA, hprep]
        obtain ⟨e1, e2⟩ := step_stay R h3' hc'
        rw [e1, e2]
        exact ⟨Or.inr (Or.inr (Or.inl ⟨hs, haw, rfl, hpos⟩)), Or.inl rfl, Or.inl rfl, rfl⟩
      · obtain ⟨e1, e2⟩ := step_stay R h3' hc
        have hm := miss_le (al R t i) s
        rw [hown s hps] at hm e1
        rw [hprep] at e1
        rw [e1, e2]
        exact ⟨Or.inr (Or.inr (Or.inl ⟨hs, haw, rfl, hpos⟩)), Or.inl rfl, Or.inr hm, rfl⟩
      · rw [hprep] at hc
        obtain ⟨e1, e2⟩ := step_stay R h3' hc
        rw [e1, e2]
        exact ⟨Or.inr (Or.inr (Or.inl ⟨hs, haw, rfl, hpos⟩)), Or.inl rfl, Or.inl rfl, rfl⟩
      · obtain ⟨u, hu⟩ := exists_lead hp0 hpd
        obtain ⟨e, e1, e2, e3⟩ := step_go R h3' hc hu
        rw [hprep, hisS] at e1
        rw [hown s hps] at hpr
        rw [e1, e2]
        rw [hpos] at e3 hpd
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hs, by simp, hp0, hpd, hpr, e3⟩)))), Or.inl rfl, Or.inl rfl, rfl⟩
    · -- a helper
      have hA : awayS (ag R t i) = true := (awayS_ag R).mpr ⟨hs, haw⟩
      have hprep : prep2 (ag R t i) =
          { tick (rc R t i) with xp := 0, hport := (rc R t i).entry } := by
        unfold prep2; rw [ite_eq_left hA]; rfl
      have hnp : ∀ s, psi (al R t i) = some s → probing s.2 = true →
          (isZ (ag R t i) = true ∨ same (ag R t i) s = true) → probing (rc R t i) = false := by
        intro s hps hpr hsm
        obtain ⟨j, hj, rfl, hh⟩ := psi_some R hps
        have hsm : same (ag R t i) (ag R t j) = true := by
          rcases hsm with h | h
          · have := (isZ_ag R).mp h; unfold Se at *; omega
          · exact h
        by_contra hpi
        have hhi : (rc R t i).head = true := by
          simp only [probing, Bool.not_eq_false, Bool.and_eq_true] at hpi; exact hpi.1.1
        have hhj : (rc R t j).head = true := by
          simp only [probing, Bool.and_eq_true] at hpr; exact hpr.1.1
        have e2 : (rc R t i).gb = (rc R t j).gb := by
          simp only [same, ag, Bool.and_eq_true, beq_iff_eq] at hsm; exact hsm.2
        have hHi : Hd R T i := ⟨(hse i).mp hs, by rw [← hP.head]; exact hhi⟩
        have hHj : Hd R T j := ⟨(hse j).mp hh.1, by rw [← hP.head]; exact hhj⟩
        have := hI.tok.uniq i j (Or.inl hHi) (Or.inl hHj) (by
          rw [tg_se R hHi.1, tg_se R hHj.1, ← hP.gp, ← hP.gp]; exact e2)
        subst this
        rw [hh.2] at haw; simp at haw
      rcases hcs with hc | ⟨s, -, hh, -⟩ | ⟨s, hps, hpr, hsm, hc | ⟨p, hp0, hpd, hc⟩⟩
      · have hc' : co R t i = ({ tick (rc R t i) with
            xp := 0, hport := (rc R t i).entry, hlp := 0, away := false }, (rc R t i).entry) := by
          rw [hc]; unfold leave2; rw [ite_eq_left hA, hprep]
        obtain ⟨e, e1, e2, e3⟩ := step_go R h3' hc' hl
        rw [e1, e2]
        exact ⟨Or.inr (Or.inr (Or.inl ⟨hs, rfl, rfl, rfl⟩)), Or.inr rfl, Or.inl rfl, rfl⟩
      · have := ((home_ag R).mp hh).2; rw [haw] at this; simp at this
      · have hn := hnp s hps hpr hsm
        rw [hprep] at hc
        obtain ⟨e1, e2⟩ := step_stay R h3' hc
        rw [e1, e2]
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, haw, rfl, hn, hl⟩))), Or.inl rfl, Or.inl rfl,
          rfl⟩
      · have hn := hnp s hps hpr hsm
        obtain ⟨u, hu⟩ := exists_lead hp0 hpd
        obtain ⟨e, e1, e2, e3⟩ := step_go R h3' hc hu
        rw [hprep] at e1
        rw [e1, e2]
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hs, by simp [tick, haw], hp0, hn, R.pos t i, hpd, e3, hl⟩)))), Or.inl rfl, Or.inl rfl,
          rfl⟩
  refine ⟨hP.succ (by omega) (by omega) h3 fun i hi => ?_, fun i => (key i).1⟩
  obtain ⟨-, a, b, c⟩ := key i
  obtain ⟨a', b', c'⟩ := hP.bd i hi
  refine ⟨?_, ?_, c ▸ c'⟩
  · rcases a with a | a <;> omega
  · rcases b with b | b <;> omega

/-- The outcomes of slot 3. -/
theorem slot3_cases (me : Ag) (l : List Ag) :
    (me.2.xp ≠ 0 ∧ ∃ f, slot3 me l = ({ tick me.2 with found := f }, me.2.entry)) ∨
    (me.2.xp = 0 ∧ home me = true ∧ ∃ a ∈ l, a.2.xp ≠ 0 ∧
      slot3 me l = ({ tick me.2 with hlp := a.2.entry }, 0)) ∨
    (me.2.xp = 0 ∧ slot3 me l = (tick me.2, 0)) := by
  unfold slot3
  split
  · rename_i h; exact Or.inl ⟨h, _, rfl⟩
  · rename_i h
    have h : me.2.xp = 0 := not_not.mp h
    split
    · rename_i hh
      split
      · rename_i a ha
        have := List.find?_some ha
        simp only [Bool.and_eq_true, bne_iff_ne] at this
        exact Or.inr (Or.inl ⟨h, hh, a, List.mem_of_find?_eq_some ha, this.1, rfl⟩)
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

/-- **Slot 3**: the explorers are back at the node of the head. -/
theorem run_slot3 (R : PhaseRun tkRule w k) {T t : ℕ} (hI : Inv R T) (h9 : t % 9 = 3)
    (hP : Pr R T t) (hJ : ∀ i, J3 w (R.pos T i) (R.pos t i) (rc R t i)) :
    Pr R T (t + 1) ∧ ∀ i, J4 w (R.pos T i) (R.pos (t + 1) i) (rc R (t + 1) i) := by
  have h3 := hI.ne3
  have hent : ∀ a, (rc R t a).xp ≠ 0 → (rc R t a).entry ≤ w.G.degree (R.pos t a) := by
    intro a ha
    rcases hJ a with h | h | h | h | h | h
    · exact absurd h.2.2.2.1 ha
    · exact h.2.2.2.2.2.1
    · exact absurd h.2.2.1 ha
    · exact absurd h.2.2.1 ha
    · exact h.2.2.2.2.2.2.1
    · obtain ⟨-, -, -, -, x, -, h, -⟩ := h; exact h.2.1
  have hho : ∀ i, Ho R t i → R.pos t i = R.pos T i := by
    intro i hi
    have h1 := hi.1
    have h2 := hi.2
    unfold Se at h1
    rcases hJ i with h | h | h | h | h | h
    · omega
    · omega
    · exact h.2.2.2
    all_goals rw [h2] at h; simp at h
  have key : ∀ i, J4 w (R.pos T i) (R.pos (t + 1) i) (rc R (t + 1) i) ∧
      ((rc R (t + 1) i).hlp = (rc R t i).hlp ∨
        (rc R (t + 1) i).hlp ≤ w.G.degree (R.pos T i)) ∧
      (rc R (t + 1) i).nxt = (rc R t i).nxt ∧ (rc R (t + 1) i).chk = (rc R t i).chk := by
    intro i
    have h3' : (rc R t i).role ≠ 3 := by rw [hP.role]; exact h3 i
    have hco : co R t i = slot3 (ag R t i) (al R t i) := by
      have : (ag R t i).2.clk % 9 = 3 := by show (rc R t i).clk % 9 = 3; rw [hP.clk]; exact h9
      simp [co, core, this]
    have hcs := slot3_cases (ag R t i) (al R t i)
    rw [← hco] at hcs
    rcases hcs with ⟨hx, f, hc⟩ | ⟨hx, hh, a, ha, hax, hc⟩ | ⟨hx, hc⟩
    · -- an explorer goes back
      have hx : (rc R t i).xp ≠ 0 := hx
      have go : ∀ x, Lead w (R.pos t i) (rc R t i).entry x → ∃ e, rc R (t + 1) i =
          { tick (rc R t i) with found := f, entry := e } ∧ R.pos (t + 1) i = x ∧
          Lead w x e (R.pos t i) := fun x hl => step_go R h3' hc hl
      rcases hJ i with h | h | h | h | h | h
      · exact absurd h.2.2.2.1 hx
      · obtain ⟨hr, haw, -, hxd, hl⟩ := h
        obtain ⟨e, e1, e2, e3⟩ := go _ hl
        rw [e1, e2]
        exact ⟨⟨hxd, Or.inl ⟨hr, haw, e3.2.1, rfl⟩⟩, Or.inl rfl, rfl, rfl⟩
      · exact absurd h.2.2.1 hx
      · exact absurd h.2.2.1 hx
      · obtain ⟨hr, haw, -, hxd, hpr, hl⟩ := h
        obtain ⟨e, e1, e2, e3⟩ := go _ hl
        rw [e1, e2]
        exact ⟨⟨hxd, Or.inr (Or.inr (Or.inl ⟨hr, haw, hpr, rfl⟩))⟩, Or.inl rfl, rfl, rfl⟩
      · obtain ⟨hr, haw, -, hpr, x, hxd, hl, hl'⟩ := h
        obtain ⟨e, e1, e2, e3⟩ := go _ hl
        rw [e1, e2]
        exact ⟨⟨hxd, Or.inr (Or.inr (Or.inr ⟨hr, haw, hpr, hl'⟩))⟩, Or.inl rfl, rfl, rfl⟩
    · -- a settler at home that will help
      have hh := (home_ag R).mp hh
      obtain ⟨j, hj, rfl⟩ := (mem_al R).mp ha
      have hen := hent j hax
      rw [hj, hho i hh] at hen
      obtain ⟨e1, e2⟩ := step_stay R h3' hc
      rw [e1, e2]
      refine ⟨⟨?_, Or.inr (Or.inl ⟨hh.1, hh.2, hho i hh⟩)⟩, Or.inr hen, rfl, rfl⟩
      show (rc R t i).xp ≤ _
      have hx : (rc R t i).xp = 0 := hx
      omega
    · have hx : (rc R t i).xp = 0 := hx
      obtain ⟨e1, e2⟩ := step_stay R h3' hc
      rw [e1, e2]
      refine ⟨⟨by show (rc R t i).xp ≤ _; omega, ?_⟩, Or.inl rfl, rfl, rfl⟩
      rcases hJ i with h | h | h | h | h | h
      · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
      · exact absurd hx h.2.2.1
      · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.2⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩))
      · exact absurd hx h.2.2.1
      · exact absurd hx h.2.2.1
  refine ⟨hP.succ (by omega) (by omega) h3 fun i hi => ?_, fun i => (key i).1⟩
  obtain ⟨-, a, b, c⟩ := key i
  obtain ⟨a', b', c'⟩ := hP.bd i hi
  refine ⟨?_, b ▸ b', c ▸ c'⟩
  rcases a with a | a <;> omega

/-- The outcomes of slot 4. -/
theorem slot4_cases (deg : ℕ) (me : Ag) (l : List Ag) :
    (isS me = true ∧ probing me.2 = true ∧ ∃ c, c ≤ deg ∧
      (slot4 deg me l = ({ tick me.2 with xp := 0, away := false, chk := c }, 0) ∨
        ∃ b ∈ l, slot4 deg me l =
          ({ tick me.2 with xp := 0, away := false, nxt := b.2.xp, pdone := true, chk := c }, 0))) ∨
    (¬ (isS me = true ∧ probing me.2 = true) ∧ awayS me = true ∧
      slot4 deg me l = ({ tick me.2 with xp := 0, away := false }, me.2.hport)) ∨
    (¬ (isS me = true ∧ probing me.2 = true) ∧ awayS me = false ∧
      slot4 deg me l = ({ tick me.2 with xp := 0 }, 0)) := by
  unfold slot4
  split
  · rename_i h
    refine Or.inl ⟨h.1, h.2,
      min deg (me.2.chk + (l.filter fun a => a.2.xp != 0).length), Nat.min_le_left _ _, ?_⟩
    split
    · exact Or.inl rfl
    · rename_i b hb
      exact Or.inr ⟨b, pick_filter_mem hb, rfl⟩
  · rename_i h
    split
    · rename_i h2; exact Or.inr (Or.inl ⟨h, h2, rfl⟩)
    · rename_i h2; exact Or.inr (Or.inr ⟨h, by simpa using h2, rfl⟩)

/-- **Slot 4**: everybody is at home again. -/
theorem run_slot4 (R : PhaseRun tkRule w k) {T t : ℕ} (hI : Inv R T) (h9 : t % 9 = 4)
    (hP : Pr R T t) (hJ : ∀ i, J4 w (R.pos T i) (R.pos t i) (rc R t i)) :
    Pr R T (t + 1) ∧ ∀ i, J5 w (R.pos T i) (R.pos (t + 1) i) (rc R (t + 1) i) := by
  have h3 := hI.ne3
  have key : ∀ i, J5 w (R.pos T i) (R.pos (t + 1) i) (rc R (t + 1) i) ∧
      (rc R (t + 1) i).hlp = (rc R t i).hlp ∧
      ((rc R (t + 1) i).nxt = (rc R t i).nxt ∨
        (rc R (t + 1) i).nxt ≤ w.G.degree (R.pos T i)) ∧
      ((rc R (t + 1) i).chk = (rc R t i).chk ∨
        (rc R (t + 1) i).chk ≤ w.G.degree (R.pos T i)) := by
    intro i
    have h3' : (rc R t i).role ≠ 3 := by rw [hP.role]; exact h3 i
    have hco : co R t i = slot4 (w.G.degree (R.pos t i)) (ag R t i) (al R t i) := by
      have : (ag R t i).2.clk % 9 = 4 := by show (rc R t i).clk % 9 = 4; rw [hP.clk]; exact h9
      simp [co, core, this]
    have hcs := slot4_cases (w.G.degree (R.pos t i)) (ag R t i) (al R t i)
    rw [← hco] at hcs
    rcases hcs with ⟨hs, hpr, c, hcd, hc⟩ | ⟨hn, haw, hc⟩ | ⟨hn, haw, hc⟩
    · have hs : (rc R t i).role = 2 := (isS_ag R).mp hs
      have hpr : probing (rc R t i) = true := hpr
      have hpos : R.pos t i = R.pos T i := by
        rcases (hJ i).2 with h | h | h | h
        · omega
        · exact h.2.2
        · exact h.2.2.2
        · rw [hpr] at h; simp at h
      rcases hc with hc | ⟨b, hb, hc⟩
      · obtain ⟨e1, e2⟩ := step_stay R h3' hc
        rw [e1, e2]
        refine ⟨⟨hpos, rfl, rfl, fun h => ?_⟩, rfl, Or.inl rfl, Or.inr (hpos ▸ hcd)⟩
        have h : (rc R t i).role = 1 := h
        omega
      · obtain ⟨j, hj, rfl⟩ := (mem_al R).mp hb
        have hxj := (hJ j).1
        rw [hj, hpos] at hxj
        obtain ⟨e1, e2⟩ := step_stay R h3' hc
        rw [e1, e2]
        refine ⟨⟨hpos, rfl, rfl, fun h => ?_⟩, rfl, Or.inr hxj, Or.inr (hpos ▸ hcd)⟩
        have h : (rc R t i).role = 1 := h
        omega
    · obtain ⟨hs, haw⟩ := (awayS_ag R).mp haw
      have hs' : (rc R t i).role = 2 := hs
      have hl : Lead w (R.pos t i) (rc R t i).hport (R.pos T i) := by
        rcases (hJ i).2 with h | h | h | h
        · omega
        · rw [haw] at h; simp at h
        · exact absurd ⟨(isS_ag R).mpr hs, h.2.2.1⟩ hn
        · exact h.2.2.2
      obtain ⟨e, e1, e2, e3⟩ := step_go R h3' hc hl
      rw [e1, e2]
      refine ⟨⟨rfl, rfl, rfl, fun h => ?_⟩, rfl, Or.inl rfl, Or.inl rfl⟩
      have h : (rc R t i).role = 1 := h
      omega
    · have haw : ¬ (Se R t i ∧ (rc R t i).away = true) := fun h => by
        rw [(awayS_ag R).mpr h] at haw; simp at haw
      obtain ⟨e1, e2⟩ := step_stay R h3' hc
      rw [e1, e2]
      refine ⟨?_, rfl, Or.inl rfl, Or.inl rfl⟩
      rcases (hJ i).2 with h | h | h | h
      · exact ⟨h.2.2.2, h.2.1, rfl, fun _ => h.2.2.1⟩
      · exact ⟨h.2.2, h.2.1, rfl, fun h' => by have h' : (rc R t i).role = 1 := h'; omega⟩
      · exact absurd ⟨h.1, h.2.1⟩ haw
      · exact absurd ⟨h.1, h.2.1⟩ haw
  refine ⟨hP.succ (by omega) (by omega) h3 fun i hi => ?_, fun i => (key i).1⟩
  obtain ⟨-, a, b, c⟩ := key i
  obtain ⟨a', b', c'⟩ := hP.bd i hi
  refine ⟨a ▸ a', ?_, ?_⟩
  · rcases b with b | b <;> omega
  · rcases c with c | c <;> omega

/-- **The probe changes only the probe fields**: after slots 1 to 4 everybody is back, and the
invariant holds again. -/
theorem run_probe (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) :
    Inv R (T + 4) ∧ ∀ i, R.pos (T + 4) i = R.pos T i ∧ fr (rc R (T + 4) i) = fr (rc R T i) := by
  obtain ⟨p2, j2⟩ := run_slot1 R hI h9
  obtain ⟨p3, j3⟩ := run_slot2 R hI (by omega) p2 j2
  obtain ⟨p4, j4⟩ := run_slot3 R hI (by omega) p3 j3
  obtain ⟨p5, j5⟩ := run_slot4 R hI (by omega) p4 j4
  have p5 : Pr R T (T + 4) := p5
  have j5 : ∀ i, J5 w (R.pos T i) (R.pos (T + 4) i) (rc R (T + 4) i) := j5
  have hse : ∀ i, Se R (T + 4) i ↔ Se R T i := fun i => by unfold Se; rw [p5.role]
  have hpos : ∀ i, R.pos (T + 4) i = R.pos T i := fun i => (j5 i).1
  have hhd : ∀ i, Hd R (T + 4) i ↔ Hd R T i := fun i => by unfold Hd; rw [hse, p5.head]
  have htk : ∀ i, (rc R (T + 4) i).tk = (rc R T i).tk := fun i => fr_get (p5.fr i) St.tk fun _ => rfl
  refine ⟨⟨⟨fun i => ?_, fun i => ?_, fun i j hi hj h => ?_, fun i => ?_⟩, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, ?_⟩, fun i => ⟨hpos i, p5.fr i⟩⟩
  · rcases hI.rest.role i with h | h
    · exact Or.inl ((hse i).mpr h)
    · right; unfold Zo; rw [p5.role]; exact h
  · obtain ⟨-, h1, -, h2, h3, -⟩ := hI.rest.calm i
    exact ⟨p5.clk i, (htk i).trans h1, (j5 i).2.1, (fr_get (p5.fr i) St.frz fun _ => rfl).trans h2,
      (fr_get (p5.fr i) St.dn fun _ => rfl).trans h3, (j5 i).2.2.1⟩
  · rw [hpos, hpos] at h
    exact hI.rest.inj i j ((hse i).mp hi) ((hse j).mp hj) h
  · obtain ⟨j, hj, h⟩ := hI.rest.host i
    exact ⟨j, (hse j).mpr hj, by rw [hpos, hpos, h]⟩
  · have hi := (hse i).mp hi
    have hb := hI.bd i hi
    obtain ⟨a, b, c⟩ := p5.bd i hi
    rw [hpos]
    exact ⟨a, b, (fr_get (p5.fr i) St.cur fun _ => rfl).le.trans hb.cur,
      (fr_get (p5.fr i) St.par fun _ => rfl).le.trans hb.par, c⟩
  · exact (j5 i).2.2.2 hi
  · exact (fr_get (p5.fr i) St.pass fun _ => rfl).le.trans (hI.pass i ((hhd i).mp hi))
  · refine hI.tok.same hse p5.gp (fun i => ?_) (fun i _ => ?_)
    · unfold Tkn; rw [hhd, p5.role, htk]
    · have h1 : (rc R (T + 4) i).tl = (rc R T i).tl := fr_get (p5.fr i) St.tl fun _ => rfl
      have h2 : (rc R (T + 4) i).tb = (rc R T i).tb := fr_get (p5.fr i) St.tb fun _ => rfl
      simp only [tg, p5.role, p5.gp, h1, h2]

/-! ## The arrival of a token -/

/-- The token `(l, b)` arrives at `m`: a larger group wins, else the token goes on in its own group
or into the larger one. -/
theorem receive_spec (deg : ℕ) (m : St) (l b : ℕ) (fw : Bool) (ps pin : ℕ) :
    (receive deg m l b fw ps pin = m ∧ toLex (l, b) < toLex (m.gl, m.gb)) ∨
    ((receive deg m l b fw ps pin).head = true ∧ (receive deg m l b fw ps pin).gb = b ∧
      toLex (l, b) ≤ toLex ((receive deg m l b fw ps pin).gl, (receive deg m l b fw ps pin).gb) ∧
      toLex (m.gl, m.gb) ≤
        toLex ((receive deg m l b fw ps pin).gl, (receive deg m l b fw ps pin).gb)) := by
  unfold receive
  split
  · rename_i h
    have h := glt_iff.mp h
    split
    · have h1 : toLex (l, b) ≤ toLex (l + 1, b) := Prod.Lex.le_iff.mpr (Or.inl (Nat.lt_succ_self l))
      exact Or.inr ⟨rfl, rfl, h1, h.le.trans h1⟩
    · exact Or.inr ⟨rfl, rfl, le_rfl, h.le⟩
  · rename_i h
    have h := not_lt.mp fun h' => h (glt_iff.mpr h')
    split
    · rename_i h2
      obtain ⟨rfl, rfl⟩ := h2
      split <;> exact Or.inr ⟨rfl, rfl, le_rfl, le_rfl⟩
    · rename_i h2
      refine Or.inl ⟨rfl, lt_of_le_of_ne h fun h' => h2 ?_⟩
      have h' := toLex.injective h'
      simp only [Prod.mk.injEq] at h'
      exact ⟨h'.1.symm, h'.2.symm⟩

/-- The fields that an arriving token does not change. -/
theorem receive_keep (deg : ℕ) (m : St) (l b : ℕ) (fw : Bool) (ps pin : ℕ) :
    (receive deg m l b fw ps pin).role = m.role ∧ (receive deg m l b fw ps pin).clk = m.clk ∧
    (receive deg m l b fw ps pin).entry = m.entry ∧ (receive deg m l b fw ps pin).tk = m.tk ∧
    (receive deg m l b fw ps pin).away = m.away ∧ (receive deg m l b fw ps pin).frz = m.frz ∧
    (receive deg m l b fw ps pin).dn = m.dn ∧ (receive deg m l b fw ps pin).xp = m.xp := by
  unfold receive
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A captured node has valid port codes. -/
theorem Bd.capture {d : ℕ} (m : St) (l b : ℕ) {p : ℕ} (hp : p ≤ d) : Bd d (capture m l b p) :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hp, Nat.zero_le _⟩

/-- The arrival of a token keeps the port codes valid. -/
theorem Bd.receive {d : ℕ} {m : St} (h : Bd d m) (l b : ℕ) (fw : Bool) (ps : ℕ) {pin : ℕ}
    (hp : pin ≤ d) : Bd d (receive d m l b fw ps pin) := by
  unfold TriangleKKMSRule.receive
  split
  · split
    · exact Bd.capture _ _ _ (Nat.zero_le _)
    · exact Bd.capture _ _ _ hp
  · split
    · split
      · exact ⟨h.hlp, Nat.zero_le _, h.cur, h.par, Nat.zero_le _⟩
      · exact ⟨h.hlp, h.nxt, nextKid_le _ _ _, h.par, h.chk⟩
    · exact h

/-- An arriving token of pass at most 2 leaves a head of pass at most 2. -/
theorem receive_pass {deg : ℕ} {m : St} {l b : ℕ} {fw : Bool} {ps pin : ℕ} (hp : ps ≤ 2)
    (hm : m.head = true → m.pass ≤ 2) (h : (receive deg m l b fw ps pin).head = true) :
    (receive deg m l b fw ps pin).pass ≤ 2 := by
  revert h
  unfold receive
  split
  · split <;> exact fun _ => (by decide : 1 ≤ 2)
  · split
    · split <;> exact fun _ => hp
    · exact hm

/-- The next port of a token is a valid port code. -/
theorem tgt_le {d : ℕ} {m : St} (h : Bd d m) {x : ℕ × Bool} (hx : tgt m = some x) : x.1 ≤ d := by
  unfold tgt at hx
  split at hx
  · simp at hx
  · split at hx
    · obtain rfl := Option.some.inj hx
      show tport m ≤ d
      unfold tport
      split
      · exact h.nxt
      · exact h.cur
    · obtain rfl := Option.some.inj hx
      exact h.par

/-! ## Slot 5: the token leaves -/

/-- At a rest-like round every agent is with its settler. -/
theorem Inv.psi {R : PhaseRun tkRule w k} {t : ℕ} (hI : Inv R t) {i j : Fin k} (hj : Se R t j)
    (h : R.pos t j = R.pos t i) : psi (al R t i) = some (ag R t j) :=
  psi_eq R h ⟨hj, (hI.rest.calm j).2.2.1⟩ fun a ha hh => hI.rest.inj a j hh.1 hj ha

/-- **Slot 5 at the node of the settler `j`**: nothing moves; or the zombies carry the token through
its port; or, without zombies, the settler goes itself when its schedule bit allows. -/
theorem slot5_node (R : PhaseRun tkRule w k) {t : ℕ} (hI : Inv R t) (h9 : t % 9 = 5) {j : Fin k}
    (hj : Se R t j) :
    ((∀ i, R.pos t i = R.pos t j → rc R (t + 1) i = tick (rc R t i) ∧
        R.pos (t + 1) i = R.pos t i) ∧
      ((rc R t j).head = true → ∀ x, tgt (rc R t j) = some x → x.1 ≠ 0 →
        (∀ i, Zo R t i → R.pos t i ≠ R.pos t j) ∧ goes (R.lab j) (t / 9) = false)) ∨
    ∃ p fw u, (rc R t j).head = true ∧ tgt (rc R t j) = some (p, fw) ∧ Lead w (R.pos t j) p u ∧
      ((∃ z, Zo R t z ∧ R.pos t z = R.pos t j ∧
          rc R (t + 1) j = { tick (rc R t j) with head := false, nxt := p } ∧
          R.pos (t + 1) j = R.pos t j ∧
          ∀ i, Zo R t i → R.pos t i = R.pos t j → ∃ e,
            rc R (t + 1) i = { (if i = z then take (tick (rc R t i)) (rc R t j) fw
              else tick (rc R t i)) with entry := e } ∧
            R.pos (t + 1) i = u ∧ Lead w u e (R.pos t j)) ∨
        ((∀ i, Zo R t i → R.pos t i ≠ R.pos t j) ∧ ∃ e,
          rc R (t + 1) j = { take (tick (rc R t j)) (rc R t j) fw with
            away := true, outp := p, entry := e } ∧
          R.pos (t + 1) j = u ∧ Lead w u e (R.pos t j))) := by
  have hco : ∀ i, R.pos t i = R.pos t j → co R t i = slot5 (ag R t i) (al R t j) := by
    intro i hi
    have : (ag R t i).2.clk % 9 = 5 := by
      show (rc R t i).clk % 9 = 5; rw [(hI.rest.calm i).1]; exact h9
    rw [← al_congr R hi]
    simp [co, core, this]
  have hpsi := hI.psi hj (rfl : R.pos t j = R.pos t j)
  have still : (∀ i, R.pos t i = R.pos t j → slot5 (ag R t i) (al R t j) = (tick (rc R t i), 0)) →
      ∀ i, R.pos t i = R.pos t j → rc R (t + 1) i = tick (rc R t i) ∧
        R.pos (t + 1) i = R.pos t i :=
    fun h i hi => step_stay R (hI.ne3 i) ((hco i hi).trans (h i hi))
  have tmove : tokenMove (al R t j) = if (rc R t j).head = true then
      match tgt (rc R t j) with
      | none => none
      | some x => if x.1 = 0 then none else some (ag R t j, x) else none := by
    unfold tokenMove; rw [hpsi]; rfl
  by_cases hh : (rc R t j).head = true
  swap
  · refine Or.inl ⟨still fun i hi => ?_, fun h => absurd h hh⟩
    unfold slot5; rw [tmove, ite_eq_right hh]; rfl
  rw [ite_eq_left hh] at tmove
  cases ht : tgt (rc R t j) with
  | none =>
    refine Or.inl ⟨still fun i hi => ?_, fun _ x hx => by simp at hx⟩
    rw [ht] at tmove
    unfold slot5; rw [tmove]; rfl
  | some x =>
    obtain ⟨p, fw⟩ := x
    rw [ht] at tmove
    by_cases hp : p = 0
    · refine Or.inl ⟨still fun i hi => ?_, fun _ x hx hx0 => ?_⟩
      · unfold slot5; rw [tmove]; subst hp; rfl
      · simp only [Option.some.injEq] at hx
        subst hx
        exact absurd hp hx0
    have tmove : tokenMove (al R t j) = some (ag R t j, (p, fw)) := by rw [tmove]; simp [hp]
    obtain ⟨u, hu⟩ := exists_lead hp (tgt_le (hI.bd j hj) ht)
    have hzl : ∀ i, Zo R t i → R.pos t i = R.pos t j → ag R t i ∈ (al R t j).filter isZ := by
      intro i hz hi
      exact List.mem_filter.mpr ⟨(mem_al R).mpr ⟨i, hi, rfl⟩, (isZ_ag R).mpr (le_of_eq hz)⟩
    have hhj : home (ag R t j) = true := (home_ag R).mpr ⟨hj, (hI.rest.calm j).2.2.1⟩
    cases hpk : pick labLt ((al R t j).filter isZ) with
    | some s =>
      have hs := List.mem_filter.mp (pick_mem hpk)
      obtain ⟨z, hz, rfl⟩ := (mem_al R).mp hs.1
      have hzz : Zo R t z := by
        have h1 := (isZ_ag R).mp hs.2
        rcases hI.rest.role z with h | h
        · unfold Se at h; omega
        · exact h
      refine Or.inr ⟨p, fw, u, hh, rfl, hu, Or.inl ⟨z, hzz, hz, ?_⟩⟩
      have hc : co R t j = ({ tick (rc R t j) with head := false, nxt := p }, 0) := by
        rw [hco j rfl]; unfold slot5; rw [tmove]
        show send (ag R t j) (al R t j) (rc R t j) (p, fw) = _
        unfold send; rw [hpk]; simp only [hhj, ↓reduceIte]; rfl
      obtain ⟨e1, e2⟩ := step_stay R (hI.ne3 j) hc
      refine ⟨e1, e2, fun i hi hip => ?_⟩
      have hnh : ¬ home (ag R t i) = true := fun h => by
        have := ((home_ag R).mp h).1; unfold Se Zo at *; omega
      have hzi : isZ (ag R t i) = true := (isZ_ag R).mpr (le_of_eq hi)
      have hc : co R t i = ((if i = z then take (tick (rc R t i)) (rc R t j) fw
              else tick (rc R t i)), p) := by
        rw [hco i hip]; unfold slot5; rw [tmove]
        show send (ag R t i) (al R t j) (rc R t j) (p, fw) = _
        unfold send; rw [hpk]; simp only [hnh, hzi, ↓reduceIte]
        by_cases h : i = z
        · subst h; simp only [↓reduceIte]; rfl
        · have h' : ¬ (ag R t i).1 = (ag R t z).1 := fun h' => h (ag_inj R h')
          simp only [h, h', ↓reduceIte]; rfl
      rw [← hip] at hu ⊢
      exact step_go R (hI.ne3 i) hc hu
    | none =>
      have hno : ∀ i, Zo R t i → R.pos t i ≠ R.pos t j := by
        intro i hz hi
        have := hzl i hz hi
        rw [pick_none hpk] at this
        simp at this
      have hown : ∀ i, R.pos t i = R.pos t j → i = j := by
        intro i hi
        rcases hI.rest.role i with h | h
        · exact hI.rest.inj i j h hj hi
        · exact absurd hi (hno i h)
      cases hg : goes (R.lab j) (t / 9) with
      | true =>
        refine Or.inr ⟨p, fw, u, hh, rfl, hu, Or.inr ⟨hno, ?_⟩⟩
        have hc : co R t j = ({ take (tick (rc R t j)) (rc R t j) fw with
            away := true, outp := p }, p) := by
          rw [hco j rfl]; unfold slot5; rw [tmove]
          show send (ag R t j) (al R t j) (rc R t j) (p, fw) = _
          have hg' : goes (ag R t j).1 ((ag R t j).2.clk / 9) = true := by
            show goes (R.lab j) ((rc R t j).clk / 9) = true
            rw [(hI.rest.calm j).1]; exact hg
          unfold send; rw [hpk]; simp only [hhj, hg', and_self, ↓reduceIte]; rfl
        exact step_go R (hI.ne3 j) hc hu
      | false =>
        refine Or.inl ⟨still fun i hi => ?_, fun _ _ _ _ => ⟨hno, rfl⟩⟩
        rw [hown i hi]
        unfold slot5; rw [tmove]
        show send (ag R t j) (al R t j) (rc R t j) (p, fw) = _
        have hg' : goes (ag R t j).1 ((ag R t j).2.clk / 9) = false := by
          show goes (R.lab j) ((rc R t j).clk / 9) = false
          rw [(hI.rest.calm j).1]; exact hg
        unfold send; rw [hpk]; simp only [hg', Bool.false_eq_true, and_false, ↓reduceIte]; rfl

/-- **Before slot 6**: `T` is the round of slot 5, whose positions are the homes. -/
structure Go (R : PhaseRun tkRule w k) (T t : ℕ) : Prop where
  clk : ∀ i, (rc R t i).clk = t
  role : ∀ i, (rc R t i).role = (rc R T i).role
  gp : ∀ i, gp R t i = gp R T i
  se : ∀ i, Se R T i → (rc R t i).frz = false ∧ (rc R t i).dn = false ∧ (rc R t i).xp = 0 ∧
    ((rc R t i).head = true → (rc R t i).pass ≤ 2) ∧ Bd (w.G.degree (R.pos T i)) (rc R t i) ∧
    (((rc R t i).away = false ∧ (rc R t i).tk = false ∧ R.pos t i = R.pos T i) ∨
      ((rc R t i).away = true ∧ (rc R t i).head = true ∧ (rc R t i).tk = true ∧
        (rc R t i).tl = (rc R t i).gl ∧ (rc R t i).tb = (rc R t i).gb ∧ (rc R t i).tp ≤ 2 ∧
        (rc R t i).outp ≤ w.G.degree (R.pos T i) ∧
        Lead w (R.pos t i) (rc R t i).entry (R.pos T i)))
  zo : ∀ i, Zo R T i → (rc R t i).away = false ∧ (rc R t i).frz = false ∧ (rc R t i).dn = false ∧
    (rc R t i).xp = 0 ∧ ((rc R t i).tk = true → (rc R t i).tp ≤ 2) ∧
    (rc R t i).entry ≤ w.G.degree (R.pos t i)
  inj : ∀ i j, Se R T i → Se R T j → R.pos T i = R.pos T j → i = j
  tok : TokInv R t

/-- The one agent that has the token of the settler `j` after slot 5. -/
theorem slot5_holder (R : PhaseRun tkRule w k) {t : ℕ} (hI : Inv R t) (h9 : t % 9 = 5) {j : Fin k}
    (hj : Se R t j) : ∃ h, R.pos t h = R.pos t j ∧
      (∀ i, R.pos t i = R.pos t j → Tkn R (t + 1) i → i = h ∧ Hd R t j) ∧
      (Hd R t j → Tkn R (t + 1) h ∧ tg R (t + 1) h = gp R t j) := by
  have own : ∀ i, R.pos t i = R.pos t j → Se R t i → i = j := fun i hi h => hI.rest.inj i j h hj hi
  rcases slot5_node R hI h9 hj with ⟨h, -⟩ | ⟨p, fw, u, hh, -, -, h⟩
  · refine ⟨j, rfl, fun i hi ht => ?_, fun hd => ?_⟩
    · unfold Tkn Hd Se at ht
      rw [(h i hi).1] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨-, h2⟩
      · obtain rfl := own i hi h1
        exact ⟨rfl, h1, h2⟩
      · have h2 : (rc R t i).tk = true := h2
        rw [(hI.rest.calm i).2.1] at h2; simp at h2
    · have hs : Se R (t + 1) j := by unfold Se; rw [(h j rfl).1]; exact hj
      refine ⟨Or.inl ⟨hs, by rw [(h j rfl).1]; exact hd.2⟩, ?_⟩
      rw [tg_se R hs]; unfold gp; rw [(h j rfl).1]; rfl
  · rcases h with ⟨z, hz, hzp, e1, -, h⟩ | ⟨hno, e, e1, -⟩
    · refine ⟨z, hzp, fun i hi ht => ⟨?_, hj, hh⟩, fun _ => ?_⟩
      · rcases hI.rest.role i with hs | hzi
        · obtain rfl := own i hi hs
          unfold Tkn Hd Se at ht
          rw [e1] at ht
          rcases ht with ⟨-, h2⟩ | ⟨h1, -⟩
          · simp at h2
          · have h1 : (rc R t i).role ≤ 1 := h1
            unfold Se at hs; omega
        · obtain ⟨e, e2, -⟩ := h i hzi hi
          by_contra hne
          rw [ite_eq_right hne] at e2
          unfold Tkn Hd Se at ht
          rw [e2] at ht
          rcases ht with ⟨h1, -⟩ | ⟨-, h2⟩
          · have h1 : (rc R t i).role = 2 := h1
            unfold Zo at hzi; omega
          · have h2 : (rc R t i).tk = true := h2
            rw [(hI.rest.calm i).2.1] at h2; simp at h2
      · obtain ⟨e, e2, -⟩ := h z hz hzp
        rw [ite_eq_left rfl] at e2
        have hr : (rc R (t + 1) z).role ≤ 1 := by rw [e2]; exact le_of_eq hz
        refine ⟨Or.inr ⟨hr, by rw [e2]; rfl⟩, ?_⟩
        rw [tg_zo R hr, e2]; rfl
    · refine ⟨j, rfl, fun i hi ht => ⟨?_, hj, hh⟩, fun _ => ?_⟩
      · rcases hI.rest.role i with hs | hzi
        · exact own i hi hs
        · exact absurd hi (hno i hzi)
      · have hs : Se R (t + 1) j := by unfold Se; rw [e1]; exact hj
        refine ⟨Or.inl ⟨hs, by rw [e1]; exact hh⟩, ?_⟩
        rw [tg_se R hs]; unfold gp; rw [e1]; rfl

/-- **Slot 5** gives the state before slot 6. -/
theorem run_slot5 (R : PhaseRun tkRule w k) {t : ℕ} (hI : Inv R t) (h9 : t % 9 = 5)
    (hp : ∀ i, Hd R t i → (rc R t i).pass ≤ 2) : Go R t (t + 1) := by
  have clk : ∀ i, (rc R t i).clk = t := fun i => (hI.rest.calm i).1
  have hse : ∀ i, Se R t i → (rc R (t + 1) i).clk = t + 1 ∧ (rc R (t + 1) i).role = 2 ∧
      gp R (t + 1) i = gp R t i ∧ (rc R (t + 1) i).frz = false ∧ (rc R (t + 1) i).dn = false ∧
      (rc R (t + 1) i).xp = 0 ∧ ((rc R (t + 1) i).head = true → (rc R (t + 1) i).pass ≤ 2) ∧
      Bd (w.G.degree (R.pos t i)) (rc R (t + 1) i) ∧
      (((rc R (t + 1) i).away = false ∧ (rc R (t + 1) i).tk = false ∧
          R.pos (t + 1) i = R.pos t i) ∨
        ((rc R (t + 1) i).away = true ∧ (rc R (t + 1) i).head = true ∧
          (rc R (t + 1) i).tk = true ∧ (rc R (t + 1) i).tl = (rc R (t + 1) i).gl ∧
          (rc R (t + 1) i).tb = (rc R (t + 1) i).gb ∧ (rc R (t + 1) i).tp ≤ 2 ∧
          (rc R (t + 1) i).outp ≤ w.G.degree (R.pos t i) ∧
          Lead w (R.pos (t + 1) i) (rc R (t + 1) i).entry (R.pos t i))) := by
    intro i hi
    obtain ⟨hc, htk, haw, hfr, hdn, hxp⟩ := hI.rest.calm i
    have hb := hI.bd i hi
    rcases slot5_node R hI h9 hi with ⟨h, -⟩ | ⟨p, fw, u, hh, ht, hu, h⟩
    · obtain ⟨e1, e2⟩ := h i rfl
      unfold gp
      rw [e1, e2]
      exact ⟨congrArg (· + 1) hc, hi, rfl, hfr, hdn, hxp, fun h => hp i ⟨hi, h⟩,
        ⟨hb.1, hb.2, hb.3, hb.4, hb.5⟩, Or.inl ⟨haw, htk, rfl⟩⟩
    · rcases h with ⟨z, -, -, e1, e2, -⟩ | ⟨-, e, e1, e2, e3⟩
      · unfold gp
        rw [e1, e2]
        exact ⟨congrArg (· + 1) hc, hi, rfl, hfr, hdn, hxp, fun h => by simp at h,
          ⟨hb.1, hu.2.1, hb.3, hb.4, hb.5⟩, Or.inl ⟨haw, htk, rfl⟩⟩
      · unfold gp
        rw [e1, e2]
        exact ⟨congrArg (· + 1) hc, hi, rfl, hfr, hdn, hxp, fun h => hp i ⟨hi, h⟩,
          ⟨hb.1, hb.2, hb.3, hb.4, hb.5⟩,
          Or.inr ⟨rfl, hh, rfl, rfl, rfl, hp i ⟨hi, hh⟩, hu.2.1, e3⟩⟩
  have hzo : ∀ i, Zo R t i → (rc R (t + 1) i).clk = t + 1 ∧ (rc R (t + 1) i).role = 1 ∧
      gp R (t + 1) i = gp R t i ∧ (rc R (t + 1) i).away = false ∧
      (rc R (t + 1) i).frz = false ∧ (rc R (t + 1) i).dn = false ∧ (rc R (t + 1) i).xp = 0 ∧
      ((rc R (t + 1) i).tk = true → (rc R (t + 1) i).tp ≤ 2) ∧
      (rc R (t + 1) i).entry ≤ w.G.degree (R.pos (t + 1) i) := by
    intro i hi
    obtain ⟨hc, htk, haw, hfr, hdn, hxp⟩ := hI.rest.calm i
    obtain ⟨j, hj, hji⟩ := hI.rest.host i
    rcases slot5_node R hI h9 hj with ⟨h, -⟩ | ⟨p, fw, u, hh, ht, hu, h⟩
    · obtain ⟨e1, e2⟩ := h i hji.symm
      unfold gp
      rw [e1, e2]
      refine ⟨congrArg (· + 1) hc, hi, rfl, haw, hfr, hdn, hxp, fun h => ?_, hI.ent i hi⟩
      have h : (rc R t i).tk = true := h
      rw [htk] at h; simp at h
    · rcases h with ⟨z, -, -, -, -, h⟩ | ⟨hno, -⟩
      · obtain ⟨e, e1, e2, e3⟩ := h i hi hji.symm
        unfold gp
        rw [e1, e2]
        by_cases hz : i = z
        · simp only [hz, ↓reduceIte]
          subst hz
          exact ⟨congrArg (· + 1) hc, hi, rfl, haw, hfr, hdn, hxp, fun _ => hp j ⟨hj, hh⟩, e3.2.1⟩
        · simp only [hz, ↓reduceIte]
          refine ⟨congrArg (· + 1) hc, hi, rfl, haw, hfr, hdn, hxp, fun h => ?_, e3.2.1⟩
          have h : (rc R t i).tk = true := h
          rw [htk] at h; simp at h
      · exact absurd hji.symm (hno i hi)
  have hrole : ∀ i, (rc R (t + 1) i).role = (rc R t i).role := fun i => by
    rcases hI.rest.role i with h | h
    · exact (hse i h).2.1.trans (Eq.symm h)
    · exact (hzo i h).2.1.trans (Eq.symm h)
  have hgp : ∀ i, gp R (t + 1) i = gp R t i := fun i => by
    rcases hI.rest.role i with h | h
    · exact (hse i h).2.2.1
    · exact (hzo i h).2.2.1
  refine ⟨fun i => ?_, hrole, hgp, fun i hi => (hse i hi).2.2.2, fun i hi => (hzo i hi).2.2.2,
    hI.rest.inj, ?_⟩
  · rcases hI.rest.role i with h | h
    · exact (hse i h).1
    · exact (hzo i h).1
  have hSe : ∀ i, Se R (t + 1) i ↔ Se R t i := fun i => by unfold Se; rw [hrole]
  refine hI.tok.step (fun x i => Tkn R (t + 1) i ∧ R.pos t i = R.pos t x) ?_
    (fun j hj => (hSe j).mpr hj) (fun j hj => Or.inl ⟨(hSe j).mp hj, hgp j⟩) ?_ ?_
  · rintro x i j ⟨hi, hix⟩ ⟨hj, hjx⟩
    obtain ⟨s, hs, hsx⟩ := hI.rest.host x
    obtain ⟨h, -, h1, -⟩ := slot5_holder R hI h9 hs
    rw [(h1 i (hix.trans hsx.symm) hi).1, (h1 j (hjx.trans hsx.symm) hj).1]
  · intro i hi
    obtain ⟨s, hs, hsi⟩ := hI.rest.host i
    obtain ⟨h, -, h1, h2⟩ := slot5_holder R hI h9 hs
    obtain ⟨rfl, hd⟩ := h1 i hsi.symm hi
    have he : tg R t s = tg R (t + 1) i := (tg_se R hs).trans (h2 hd).2.symm
    exact Or.inl ⟨s, Or.inl hd, ⟨hi, hsi.symm⟩, by rw [he], he.le⟩
  · intro x hx _ _
    have hd : Hd R t x := by
      rcases hx with h | ⟨-, h⟩
      · exact h
      · rw [(hI.rest.calm x).2.1] at h; simp at h
    obtain ⟨h, -, -, h2⟩ := slot5_holder R hI h9 hd.1
    exact ⟨h, (h2 hd).1, ((tg_se R hd.1).trans (h2 hd).2.symm).le⟩

/-! ## Slot 6: the token arrives, everybody goes home -/

/-- **Before the slots 7, 8 and 0**: the settlers are at their homes and hold the tokens, or the
zombies carry them.  With `aw` the settlers are also marked as home. -/
structure Mid (R : PhaseRun tkRule w k) (t : ℕ) (aw : Prop) : Prop where
  clk : ∀ i, (rc R t i).clk = t
  role : ∀ i, (rc R t i).role ≤ 2
  se : ∀ i, Se R t i → (rc R t i).tk = false ∧ (rc R t i).frz = false ∧ (rc R t i).dn = false ∧
    (rc R t i).xp = 0 ∧ ((rc R t i).head = true → (rc R t i).pass ≤ 2) ∧
    Bd (w.G.degree (R.pos t i)) (rc R t i)
  away : aw → ∀ i, Se R t i → (rc R t i).away = false
  zo : ∀ i, (rc R t i).role ≤ 1 → (rc R t i).away = false ∧ (rc R t i).frz = false ∧
    (rc R t i).dn = false ∧ (rc R t i).xp = 0 ∧ ((rc R t i).tk = true → (rc R t i).tp ≤ 2) ∧
    (rc R t i).entry ≤ w.G.degree (R.pos t i)
  inj : ∀ i j, Se R t i → Se R t j → R.pos t i = R.pos t j → i = j
  tok : TokInv R t

/-- Before slot 6 a settler at home is at its home node. -/
theorem Go.ho {R : PhaseRun tkRule w k} {T t : ℕ} (h : Go R T t) {i : Fin k} (hi : Ho R t i) :
    Se R T i ∧ R.pos t i = R.pos T i := by
  have hs : Se R T i := by have := hi.1; unfold Se at *; rw [← h.role]; exact this
  refine ⟨hs, ?_⟩
  rcases (h.se i hs).2.2.2.2.2 with h1 | h1
  · exact h1.2.2
  · rw [hi.2] at h1; simp at h1

/-- Before slot 6 a node has at most one settler at home. -/
theorem Go.ho_unique {R : PhaseRun tkRule w k} {T t : ℕ} (h : Go R T t) {i j : Fin k}
    (hi : Ho R t i) (hj : Ho R t j) (hp : R.pos t i = R.pos t j) : i = j :=
  h.inj i j (h.ho hi).1 (h.ho hj).1 ((h.ho hi).2.symm.trans (hp.trans (h.ho hj).2))

/-- Slot 6 for an agent without a home. -/
theorem slot6_zo (R : PhaseRun tkRule w k) {t : ℕ} (hc : ∀ i, (rc R t i).clk = t) (h9 : t % 9 = 6)
    {i : Fin k} (hi : (rc R t i).role ≤ 1) :
    rc R (t + 1) i = tick (rc R t i) ∧ R.pos (t + 1) i = R.pos t i := by
  have hs : ¬ Se R t i := by unfold Se; omega
  refine step_stay R (by omega) ?_
  have : (ag R t i).2.clk % 9 = 6 := by show (rc R t i).clk % 9 = 6; rw [hc]; exact h9
  have hco : co R t i = slot6 (w.G.degree (R.pos t i)) (ag R t i) (al R t i) := by
    simp [co, core, this]
  rw [hco]; unfold slot6
  rw [ite_eq_right (fun h => hs ((awayS_ag R).mp h).1),
    ite_eq_right (fun h => hs ((home_ag R).mp h).1)]
  rfl

/-- Slot 6 for a visiting settler: it goes home, and keeps its token only at a node without a
settler. -/
theorem slot6_visitor (R : PhaseRun tkRule w k) {T t : ℕ} (hG : Go R T t) (h9 : t % 9 = 6)
    {i : Fin k} (hi : Se R T i) (ha : (rc R t i).away = true) :
    R.pos (t + 1) i = R.pos T i ∧
    (((∀ j, Ho R t j → R.pos t j ≠ R.pos t i) ∧ ∃ e, rc R (t + 1) i =
        { tick (rc R t i) with tk := false, entry := e }) ∨
      ∃ j, Ho R t j ∧ R.pos t j = R.pos t i ∧ ∃ e, rc R (t + 1) i =
        { tick (rc R t i) with
          tk := false, head := false, nxt := (rc R t i).outp
          grave := if dies6 (al R t i) (ag R t j) = true then (rc R t i).gl else (rc R t i).grave
          frz := false, entry := e }) := by
  have hs : Se R t i := by unfold Se; rw [hG.role]; exact hi
  obtain ⟨hfr, -, -, -, -, h | ⟨-, -, -, -, -, htp, -, hl⟩⟩ := hG.se i hi
  · rw [ha] at h; simp at h
  have h3 : (rc R t i).role ≠ 3 := by unfold Se at hs; omega
  have : (ag R t i).2.clk % 9 = 6 := by show (rc R t i).clk % 9 = 6; rw [hG.clk]; exact h9
  have hco : co R t i = slot6 (w.G.degree (R.pos t i)) (ag R t i) (al R t i) := by
    simp [co, core, this]
  unfold slot6 at hco
  rw [ite_eq_left ((awayS_ag R).mpr ⟨hs, ha⟩)] at hco
  cases hps : psi (al R t i) with
  | none =>
    rw [hps] at hco
    obtain ⟨e, e1, e2, -⟩ := step_go R h3 hco hl
    exact ⟨e2, Or.inl ⟨fun j hj hp => psi_none R hps hp hj, e, e1⟩⟩
  | some s =>
    obtain ⟨j, hj, rfl, hh⟩ := psi_some R hps
    rw [hps] at hco
    obtain ⟨e, e1, e2, -⟩ := step_go R h3 hco hl
    refine ⟨e2, Or.inr ⟨j, hh, hj, e, ?_⟩⟩
    rw [e1]
    have h0 : ((rc R t i).frz || ((rc R t i).tp == 3 && !(rc R t i).tf)) = false := by
      have : ((rc R t i).tp == 3) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [hfr, this]; rfl
    show ({ tick (rc R t i) with
          tk := false, head := false, nxt := (rc R t i).outp
          grave := if dies6 (al R t i) (ag R t j) = true then (rc R t i).gl else (rc R t i).grave
          frz := (rc R t i).frz || ((rc R t i).tp == 3 && !(rc R t i).tf), entry := e } : St) = _
    rw [h0]

/-- Slot 6 for a settler at home: the strongest visiting token arrives. -/
theorem slot6_home (R : PhaseRun tkRule w k) {t : ℕ} (hc : ∀ i, (rc R t i).clk = t)
    (h9 : t % 9 = 6) {i : Fin k} (hi : Ho R t i) :
    R.pos (t + 1) i = R.pos t i ∧
    (((∀ b, Se R t b → (rc R t b).away = true → (rc R t b).tk = true → R.pos t b ≠ R.pos t i) ∧
        rc R (t + 1) i = tick (rc R t i)) ∨
      ∃ b, Se R t b ∧ (rc R t b).away = true ∧ (rc R t b).tk = true ∧ R.pos t b = R.pos t i ∧
        (∀ x, Se R t x → (rc R t x).away = true → (rc R t x).tk = true → R.pos t x = R.pos t i →
          toLex ((rc R t x).tl, (rc R t x).tb) ≤ toLex ((rc R t b).tl, (rc R t b).tb)) ∧
        rc R (t + 1) i = receive (w.G.degree (R.pos t i)) (tick (rc R t i)) (rc R t b).tl
          (rc R t b).tb (rc R t b).tf (rc R t b).tp (rc R t b).entry) := by
  have h3 : (rc R t i).role ≠ 3 := by have := hi.1; unfold Se at this; omega
  have : (ag R t i).2.clk % 9 = 6 := by show (rc R t i).clk % 9 = 6; rw [hc]; exact h9
  have hco : co R t i = slot6 (w.G.degree (R.pos t i)) (ag R t i) (al R t i) := by
    simp [co, core, this]
  unfold slot6 at hco
  rw [ite_eq_right (fun h => by have := ((awayS_ag R).mp h).2; rw [hi.2] at this; simp at this),
    ite_eq_left ((home_ag R).mpr hi)] at hco
  have hmem : ∀ x, Se R t x → (rc R t x).away = true → (rc R t x).tk = true →
      R.pos t x = R.pos t i → ag R t x ∈ (al R t i).filter fun a => awayS a && a.2.tk := by
    intro x h1 h2 h3 h4
    refine List.mem_filter.mpr ⟨(mem_al R).mpr ⟨x, h4, rfl⟩, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(awayS_ag R).mpr ⟨h1, h2⟩, h3⟩
  cases hb : best6 (al R t i) with
  | none =>
    rw [hb] at hco
    obtain ⟨e1, e2⟩ := step_stay R h3 hco
    refine ⟨e2, Or.inl ⟨fun x h1 h2 h3 h4 => ?_, e1⟩⟩
    have := hmem x h1 h2 h3 h4
    rw [pick_none hb] at this
    simp at this
  | some b =>
    rw [hb] at hco
    obtain ⟨e1, e2⟩ := step_stay R h3 hco
    have hm := List.mem_filter.mp (pick_mem hb)
    obtain ⟨j, hj, rfl⟩ := (mem_al R).mp hm.1
    have hm2 := hm.2
    rw [Bool.and_eq_true] at hm2
    have h1 := (awayS_ag R).mp hm2.1
    exact ⟨e2, Or.inr ⟨j, h1.1, h1.2, hm2.2, hj, fun x a b c d =>
      pick_max (fun a => toLex (a.2.tl, a.2.tb)) tokGt_iff hb _ (hmem x a b c d), e1⟩⟩

/-- **Slot 6**: every settler is at its home, tokens have merged, no group has decreased. -/
theorem run_slot6 (R : PhaseRun tkRule w k) {T t : ℕ} (hG : Go R T t) (h9 : t % 9 = 6)
    (h2 : ∀ i, Se R T i ∨ Zo R T i) :
    Mid R (t + 1) False ∧ ∀ i, Se R T i → Se R (t + 1) i ∧ R.pos (t + 1) i = R.pos T i ∧
      gp R T i ≤ gp R (t + 1) i := by
  have hSe : ∀ i, Se R t i ↔ Se R T i := fun i => by unfold Se; rw [hG.role]
  -- the settlers
  have hse : ∀ i, Se R T i → (rc R (t + 1) i).clk = t + 1 ∧ (rc R (t + 1) i).role = 2 ∧
      R.pos (t + 1) i = R.pos T i ∧ (rc R (t + 1) i).tk = false ∧ (rc R (t + 1) i).frz = false ∧
      (rc R (t + 1) i).dn = false ∧ (rc R (t + 1) i).xp = 0 ∧
      ((rc R (t + 1) i).head = true → (rc R (t + 1) i).pass ≤ 2) ∧
      Bd (w.G.degree (R.pos T i)) (rc R (t + 1) i) := by
    intro i hi
    have hs := (hSe i).mpr hi
    obtain ⟨hfr, hdn, hxp, hpa, hb, h⟩ := hG.se i hi
    rcases h with ⟨haw, htk, hpos⟩ | ⟨haw, hhd, htk, -, -, -, hout, -⟩
    · obtain ⟨e2, ⟨-, e1⟩ | ⟨b, hbs, hba, hbt, hbp, -, e1⟩⟩ := slot6_home R hG.clk h9 ⟨hs, haw⟩
      · rw [e1, e2]
        exact ⟨congrArg (· + 1) (hG.clk i), hs, hpos, htk, hfr, hdn, hxp, hpa,
          ⟨hb.1, hb.2, hb.3, hb.4, hb.5⟩⟩
      · obtain ⟨-, -, -, -, -, hv⟩ := hG.se b ((hSe b).mp hbs)
        rcases hv with hv | ⟨-, -, -, -, -, htp, -, hl⟩
        · rw [hba] at hv; simp at hv
        have hen := hl.2.1
        rw [hbp, hpos] at hen
        rw [hpos] at e1
        have hb' : Bd (w.G.degree (R.pos T i)) (tick (rc R t i)) :=
          ⟨hb.1, hb.2, hb.3, hb.4, hb.5⟩
        obtain ⟨k1, k2, -, k4, -, k6, k7, k8⟩ := receive_keep (w.G.degree (R.pos T i))
          (tick (rc R t i)) (rc R t b).tl (rc R t b).tb (rc R t b).tf (rc R t b).tp
          (rc R t b).entry
        rw [e1, e2]
        exact ⟨k2.trans (congrArg (· + 1) (hG.clk i)), k1.trans hs, hpos, k4.trans htk,
          k6.trans hfr, k7.trans hdn, k8.trans hxp, receive_pass htp hpa, hb'.receive _ _ _ _ hen⟩
    · obtain ⟨e2, ⟨-, e, e1⟩ | ⟨j, -, -, e, e1⟩⟩ := slot6_visitor R hG h9 hi haw
      · rw [e1, e2]
        exact ⟨congrArg (· + 1) (hG.clk i), hs, rfl, rfl, hfr, hdn, hxp, hpa,
          ⟨hb.1, hb.2, hb.3, hb.4, hb.5⟩⟩
      · rw [e1, e2]
        exact ⟨congrArg (· + 1) (hG.clk i), hs, rfl, rfl, rfl, hdn, hxp, fun h => by simp at h,
          ⟨hb.1, hout, hb.3, hb.4, hb.5⟩⟩
  have hzo : ∀ i, (rc R t i).role ≤ 1 →
      rc R (t + 1) i = tick (rc R t i) ∧ R.pos (t + 1) i = R.pos t i :=
    fun i hi => slot6_zo R hG.clk h9 hi
  have hle : ∀ i, (rc R t i).role ≤ 1 ∨ Se R T i := fun i => by
    rcases h2 i with h | h
    · exact Or.inr h
    · left; rw [hG.role]; exact le_of_eq h
  have hZ : ∀ i, (rc R t i).role ≤ 1 → Zo R T i := fun i h => by
    rcases h2 i with h' | h'
    · rw [hG.role] at h; unfold Se at h'; omega
    · exact h'
  have hSe' : ∀ i, Se R (t + 1) i ↔ Se R T i := by
    intro i
    refine ⟨fun h => ?_, fun h => (hse i h).2.1⟩
    rcases hle i with h' | h'
    · unfold Se at h; rw [(hzo i h').1] at h
      have h : (rc R t i).role = 2 := h
      omega
    · exact h'
  -- the group of a settler, and the token it has afterwards
  have hgrp : ∀ i, Se R T i → gp R t i ≤ gp R (t + 1) i ∧
      (gp R (t + 1) i = gp R t i ∨ Hd R (t + 1) i) := by
    intro i hi
    have hs := (hSe i).mpr hi
    rcases Bool.eq_false_or_eq_true (rc R t i).away with haw | haw
    · obtain ⟨-, ⟨-, e, e1⟩ | ⟨j, -, -, e, e1⟩⟩ := slot6_visitor R hG h9 hi haw
      · have : gp R (t + 1) i = gp R t i := by unfold gp; rw [e1]; rfl
        exact ⟨this.ge, Or.inl this⟩
      · have : gp R (t + 1) i = gp R t i := by unfold gp; rw [e1]; rfl
        exact ⟨this.ge, Or.inl this⟩
    · obtain ⟨-, ⟨-, e1⟩ | ⟨b, -, -, -, -, -, e1⟩⟩ := slot6_home R hG.clk h9 ⟨hs, haw⟩
      · have : gp R (t + 1) i = gp R t i := by unfold gp; rw [e1]; rfl
        exact ⟨this.ge, Or.inl this⟩
      · rcases receive_spec (w.G.degree (R.pos t i)) (tick (rc R t i)) (rc R t b).tl (rc R t b).tb
          (rc R t b).tf (rc R t b).tp (rc R t b).entry with ⟨h, -⟩ | ⟨h1, -, -, h4⟩
        · have : gp R (t + 1) i = gp R t i := by unfold gp; rw [e1, h]; rfl
          exact ⟨this.ge, Or.inl this⟩
        · rw [← e1] at h1 h4
          exact ⟨h4, Or.inr ⟨(hSe' i).mpr hi, h1⟩⟩
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i hi => ?_, fun h => h.elim, fun i hi => ?_,
    fun i j hi hj hp => ?_, ?_⟩, fun i hi => ⟨(hse i hi).2.1, (hse i hi).2.2.1, ?_⟩⟩
  · rcases hle i with h | h
    · rw [(hzo i h).1]; exact congrArg (· + 1) (hG.clk i)
    · exact (hse i h).1
  · rcases hle i with h | h
    · rw [(hzo i h).1]; show (rc R t i).role ≤ 2; omega
    · exact (hse i h).2.1.le
  · have h := hse i ((hSe' i).mp hi)
    rw [h.2.2.1]
    exact h.2.2.2
  · rcases hle i with h | h
    · rw [(hzo i h).1, (hzo i h).2]
      exact hG.zo i (hZ i h)
    · have := (hse i h).2.1
      omega
  · have hi := (hSe' i).mp hi
    have hj := (hSe' j).mp hj
    rw [(hse i hi).2.2.1, (hse j hj).2.2.1] at hp
    exact hG.inj i j hi hj hp
  swap
  · rw [← hG.gp]; exact (hgrp i hi).1
  -- the tokens
  refine hG.tok.step (fun x i => ((rc R t x).away = true ∧ Ho R t i ∧ R.pos t i = R.pos t x) ∨
      (i = x ∧ ¬ ((rc R t x).away = true ∧ ∃ j, Ho R t j ∧ R.pos t j = R.pos t x))) ?_
    (fun j hj => (hSe' j).mpr ((hSe j).mp hj)) ?_ ?_ ?_
  · rintro x i j (⟨a, b, c⟩ | ⟨rfl, b⟩) (⟨a', b', c'⟩ | ⟨rfl, b'⟩)
    · exact hG.ho_unique b b' (c.trans c'.symm)
    · exact absurd ⟨a, i, b, c⟩ b'
    · exact absurd ⟨a', j, b', c'⟩ b
    · rfl
  · intro j hj
    have hj := (hSe' j).mp hj
    rcases (hgrp j hj).2 with h | h
    · exact Or.inl ⟨(hSe j).mpr hj, h⟩
    · exact Or.inr h
  · intro i hi
    left
    rcases hle i with h | h
    · -- a zombie keeps what it carries
      obtain ⟨e1, -⟩ := hzo i h
      have hr : (rc R (t + 1) i).role ≤ 1 := by rw [e1]; exact h
      have ht : (rc R t i).tk = true := by
        rcases hi with ⟨h1, -⟩ | ⟨-, h2⟩
        · unfold Se at h1; omega
        · rw [e1] at h2; exact h2
      have haw : (rc R t i).away = false := by
        exact (hG.zo i (hZ i h)).1
      have he : tg R (t + 1) i = tg R t i := by rw [tg_zo R hr, tg_zo R h, e1]; rfl
      exact ⟨i, Or.inr ⟨h, ht⟩, Or.inr ⟨rfl, fun h' => by rw [haw] at h'; simp at h'⟩,
        by rw [he], he.ge⟩
    · have hs := (hSe i).mpr h
      have hs' := (hSe' i).mpr h
      have hd : Hd R (t + 1) i := by
        rcases hi with h' | ⟨h', -⟩
        · exact h'
        · unfold Se at hs'; omega
      rcases Bool.eq_false_or_eq_true (rc R t i).away with haw | haw
      · obtain ⟨-, ⟨hno, e, e1⟩ | ⟨j, -, -, e, e1⟩⟩ := slot6_visitor R hG h9 h haw
        · have he : tg R (t + 1) i = tg R t i := by
            rw [tg_se R hs, tg_se R hs']; unfold gp; rw [e1]; rfl
          have hd0 : Hd R t i := ⟨hs, by have := hd.2; rw [e1] at this; exact this⟩
          exact ⟨i, Or.inl hd0, Or.inr ⟨rfl, fun ⟨_, j, hj, hp⟩ => hno j hj hp⟩,
            by rw [he], he.ge⟩
        · have := hd.2; rw [e1] at this; simp at this
      · have self : rc R (t + 1) i = tick (rc R t i) → ∃ x, Tkn R t x ∧
            (((rc R t x).away = true ∧ Ho R t i ∧ R.pos t i = R.pos t x) ∨
              (i = x ∧ ¬ ((rc R t x).away = true ∧ ∃ j, Ho R t j ∧ R.pos t j = R.pos t x))) ∧
            (ofLex (tg R t x)).2 = (ofLex (tg R (t + 1) i)).2 ∧ tg R t x ≤ tg R (t + 1) i := by
          intro e1
          have he : tg R (t + 1) i = tg R t i := by
            rw [tg_se R hs, tg_se R hs']; unfold gp; rw [e1]; rfl
          have hd0 : Hd R t i := ⟨hs, by have := hd.2; rw [e1] at this; exact this⟩
          exact ⟨i, Or.inl hd0, Or.inr ⟨rfl, fun h => by rw [haw] at h; simp at h⟩,
            by rw [he], he.ge⟩
        obtain ⟨-, ⟨-, e1⟩ | ⟨b, hbs, hba, hbt, hbp, -, e1⟩⟩ := slot6_home R hG.clk h9 ⟨hs, haw⟩
        · exact self e1
        · rcases receive_spec (w.G.degree (R.pos t i)) (tick (rc R t i)) (rc R t b).tl
            (rc R t b).tb (rc R t b).tf (rc R t b).tp (rc R t b).entry with
            ⟨h', -⟩ | ⟨-, h2', h3', -⟩
          · exact self (e1.trans h')
          · obtain ⟨-, -, -, -, -, hv⟩ := hG.se b ((hSe b).mp hbs)
            rcases hv with hv | ⟨-, hbh, -, htl, htb, -⟩
            · rw [hba] at hv; simp at hv
            rw [← e1] at h2' h3'
            rw [htl, htb] at h3'
            rw [htb] at h2'
            refine ⟨b, Or.inl ⟨hbs, hbh⟩, Or.inl ⟨hba, ⟨hs, haw⟩, hbp.symm⟩, ?_, ?_⟩
            · rw [tg_se R hbs, tg_se R hs']; exact h2'.symm
            · rw [tg_se R hbs, tg_se R hs']; exact h3'
  · intro x hx hmt hms
    rcases hle x with h | h
    · obtain ⟨e1, -⟩ := hzo x h
      have hr : (rc R (t + 1) x).role ≤ 1 := by rw [e1]; exact h
      have ht : (rc R t x).tk = true := by
        rcases hx with ⟨h1, -⟩ | ⟨-, h2⟩
        · unfold Se at h1; omega
        · exact h2
      exact ⟨x, Or.inr ⟨hr, by rw [e1]; exact ht⟩, by rw [tg_zo R hr, tg_zo R h, e1]; exact le_rfl⟩
    · have hs := (hSe x).mpr h
      have hs' := (hSe' x).mpr h
      have hd : Hd R t x := by
        rcases hx with h' | ⟨h', -⟩
        · exact h'
        · unfold Se at hs; omega
      -- a settler at home that gets the best token `b`, not smaller than the largest one
      have get : ∀ j b, Ho R t j → gp R t j ≤ tg R t x →
          tg R t x ≤ toLex ((rc R t b).tl, (rc R t b).tb) →
          rc R (t + 1) j = receive (w.G.degree (R.pos t j)) (tick (rc R t j)) (rc R t b).tl
            (rc R t b).tb (rc R t b).tf (rc R t b).tp (rc R t b).entry →
          ∃ i, Tkn R (t + 1) i ∧ tg R t x ≤ tg R (t + 1) i := by
        intro j b hj hjx hxb e1
        have hj' := (hSe' j).mpr ((hSe j).mp hj.1)
        rcases receive_spec (w.G.degree (R.pos t j)) (tick (rc R t j)) (rc R t b).tl
          (rc R t b).tb (rc R t b).tf (rc R t b).tp (rc R t b).entry with
          ⟨-, h'⟩ | ⟨h1', -, h3', -⟩
        · exact absurd (hjx.trans hxb) (not_le.mpr h')
        · rw [← e1] at h1' h3'
          exact ⟨j, Or.inl ⟨hj', h1'⟩, by rw [tg_se R hj']; exact hxb.trans h3'⟩
      rcases Bool.eq_false_or_eq_true (rc R t x).away with haw | haw
      · obtain ⟨-, -, -, -, -, hv⟩ := hG.se x h
        rcases hv with hv | ⟨-, -, htk, htl, htb, -⟩
        · rw [haw] at hv; simp at hv
        have hxe : tg R t x = toLex ((rc R t x).tl, (rc R t x).tb) := by
          rw [tg_se R hs, htl, htb]; rfl
        obtain ⟨-, ⟨-, e, e1⟩ | ⟨j, hj, hjp, -⟩⟩ := slot6_visitor R hG h9 h haw
        · exact ⟨x, Or.inl ⟨hs', by rw [e1]; exact hd.2⟩, by
            rw [tg_se R hs, tg_se R hs']; exact (hgrp x h).1⟩
        · obtain ⟨-, ⟨hno, -⟩ | ⟨b, -, -, -, -, hbm, e1⟩⟩ := slot6_home R hG.clk h9 hj
          · exact absurd hjp.symm (hno x hs haw htk)
          · exact get j b hj (hms j hj.1) (hxe.le.trans (hbm x hs haw htk hjp.symm)) e1
      · obtain ⟨-, ⟨-, e1⟩ | ⟨b, -, -, -, -, -, e1⟩⟩ := slot6_home R hG.clk h9 ⟨hs, haw⟩
        · exact ⟨x, Or.inl ⟨hs', by rw [e1]; exact hd.2⟩, by
            rw [tg_se R hs, tg_se R hs']; exact (hgrp x h).1⟩
        · refine ⟨x, Or.inl ⟨hs', ?_⟩, by rw [tg_se R hs, tg_se R hs']; exact (hgrp x h).1⟩
          rcases receive_spec (w.G.degree (R.pos t x)) (tick (rc R t x)) (rc R t b).tl
            (rc R t b).tb (rc R t b).tf (rc R t b).tp (rc R t b).entry with
            ⟨h', -⟩ | ⟨h1', -⟩
          · rw [e1, h']; exact hd.2
          · rw [e1]; exact h1'

/-! ## Slots 7 and 8: the zombies without a token walk -/

/-- A settler that does not freeze is marked as home and gives its grave away. -/
theorem settle78_eq {me : Ag} {l : List Ag} (h : me.2.frz = false) :
    settle78 me l = { tick me.2 with
      away := false
      grave := if me.2.head = false ∧ l.any isZ = true then 0 else me.2.grave } := by
  unfold settle78
  rw [ite_eq_right (by rw [h]; simp)]

/-- Slots 7 and 8 change only the level of an agent without a home. -/
theorem slot78_zo {me : Ag} {l : List Ag} (h : isS me = false) :
    ∃ v p, slot78 me l = ({ tick me.2 with lvl := v }, p) := by
  unfold slot78
  rw [ite_eq_right (by rw [h]; simp)]
  split
  · exact ⟨me.2.lvl, 0, rfl⟩
  · split
    · exact ⟨me.2.lvl, 0, rfl⟩
    · exact ⟨_, _, rfl⟩

/-- **Slots 7 and 8** keep homes, groups and tokens. -/
theorem run_slot78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) :
    Mid R (t + 1) True ∧ ∀ i, Se R t i → Se R (t + 1) i ∧ R.pos (t + 1) i = R.pos t i ∧
      gp R (t + 1) i = gp R t i := by
  have hco : ∀ i, co R t i = slot78 (ag R t i) (al R t i) := by
    intro i
    have : (ag R t i).2.clk % 9 = 7 ∨ (ag R t i).2.clk % 9 = 8 := by
      show (rc R t i).clk % 9 = 7 ∨ (rc R t i).clk % 9 = 8
      rw [hM.clk]; exact h9
    rcases this with this | this <;> simp [co, core, this]
  have h3 : ∀ i, (rc R t i).role ≠ 3 := fun i => by have := hM.role i; omega
  have hse : ∀ i, Se R t i → R.pos (t + 1) i = R.pos t i ∧ ∃ g, rc R (t + 1) i =
      { tick (rc R t i) with away := false, grave := g } := by
    intro i hi
    have hc := hco i
    unfold slot78 at hc
    rw [ite_eq_left ((isS_ag R).mpr hi), settle78_eq (hM.se i hi).2.1] at hc
    obtain ⟨e1, e2⟩ := step_stay R (h3 i) hc
    exact ⟨e2, _, e1⟩
  have hzo : ∀ i, (rc R t i).role ≤ 1 → ∃ v e, rc R (t + 1) i =
      { tick (rc R t i) with lvl := v, entry := e } ∧ e ≤ w.G.degree (R.pos (t + 1) i) := by
    intro i hi
    obtain ⟨v, p, h⟩ := slot78_zo (l := al R t i) (me := ag R t i) (by
      rw [← Bool.not_eq_true, isS_ag]; unfold Se; omega)
    rw [← hco] at h
    rcases step_any R (h3 i) with ⟨e1, e2, -⟩ | ⟨e, e1, -, e3⟩
    · rw [h] at e1
      exact ⟨v, (rc R t i).entry, e1, by rw [e2]; exact (hM.zo i hi).2.2.2.2.2⟩
    · rw [h] at e1
      exact ⟨v, e, e1, e3.2.1⟩
  have hle : ∀ i, (rc R t i).role ≤ 1 ∨ Se R t i := fun i => by
    have := hM.role i; unfold Se; omega
  have hrole : ∀ i, (rc R (t + 1) i).role = (rc R t i).role := fun i => by
    rcases hle i with h | h
    · obtain ⟨v, e, e1, -⟩ := hzo i h; rw [e1]; rfl
    · obtain ⟨-, g, e1⟩ := hse i h; rw [e1]; rfl
  have hgp : ∀ i, gp R (t + 1) i = gp R t i := fun i => by
    unfold gp
    rcases hle i with h | h
    · obtain ⟨v, e, e1, -⟩ := hzo i h; rw [e1]; rfl
    · obtain ⟨-, g, e1⟩ := hse i h; rw [e1]; rfl
  have hSe : ∀ i, Se R (t + 1) i ↔ Se R t i := fun i => by unfold Se; rw [hrole]
  refine ⟨⟨fun i => ?_, fun i => by rw [hrole]; exact hM.role i, fun i hi => ?_,
    fun _ i hi => ?_, fun i hi => ?_, fun i j hi hj hp => ?_, ?_⟩,
    fun i hi => ⟨(hSe i).mpr hi, (hse i hi).1, hgp i⟩⟩
  · rcases hle i with h | h
    · obtain ⟨v, e, e1, -⟩ := hzo i h; rw [e1]; exact congrArg (· + 1) (hM.clk i)
    · obtain ⟨-, g, e1⟩ := hse i h; rw [e1]; exact congrArg (· + 1) (hM.clk i)
  · have hi := (hSe i).mp hi
    obtain ⟨e2, g, e1⟩ := hse i hi
    obtain ⟨h1, h2, h3, h4, h5, hb⟩ := hM.se i hi
    rw [e1, e2]
    exact ⟨h1, h2, h3, h4, h5, ⟨hb.1, hb.2, hb.3, hb.4, hb.5⟩⟩
  · obtain ⟨-, g, e1⟩ := hse i ((hSe i).mp hi)
    rw [e1]
  · rw [hrole] at hi
    obtain ⟨v, e, e1, e2⟩ := hzo i hi
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hM.zo i hi
    rw [e1]
    exact ⟨h1, h2, h3, h4, h5, e2⟩
  · have hi := (hSe i).mp hi
    have hj := (hSe j).mp hj
    rw [(hse i hi).1, (hse j hj).1] at hp
    exact hM.inj i j hi hj hp
  · refine hM.tok.same hSe hgp (fun i => ?_) (fun i _ => ?_)
    · unfold Tkn Hd
      rw [hSe, hrole]
      rcases hle i with h | h
      · obtain ⟨v, e, e1, -⟩ := hzo i h; rw [e1]; exact Iff.rfl
      · obtain ⟨-, g, e1⟩ := hse i h; rw [e1]; exact Iff.rfl
    · unfold tg
      rw [hrole, hgp]
      rcases hle i with h | h
      · obtain ⟨v, e, e1, -⟩ := hzo i h; rw [e1]; rfl
      · obtain ⟨-, g, e1⟩ := hse i h; rw [e1]; rfl

/-! ## Slot 0: settle and resolve -/

/-- What slot 0 knows of the settler `o` of the node `v` and of its record `m`, after settling and
after the arrival of the strongest token. -/
structure Own (R : PhaseRun tkRule w k) (t : ℕ) (v : Fin w.n) (o : Fin k) (m : St) : Prop where
  dn : m.dn = false
  frz : m.frz = false
  xp : m.xp = 0
  bd : Bd (w.G.degree v) m
  pass : m.head = true → m.pass ≤ 2
  old : (Se R t o ∧ gp R t o ≤ toLex (m.gl, m.gb)) ∨ ((rc R t o).role ≤ 1 ∧ m.head = true)
  src : m.head = true → (∃ x, R.pos t x = v ∧ Tkn R t x ∧ (ofLex (tg R t x)).2 = m.gb ∧
    tg R t x ≤ toLex (m.gl, m.gb)) ∨ ((rc R t o).role ≤ 1 ∧ m.gb = R.lab o)
  keep : m.head = false → Se R t o ∧ gp R t o = toLex (m.gl, m.gb)
  top : ∀ x, R.pos t x = v → Tkn R t x → (∀ y, Tkn R t y → tg R t y ≤ tg R t x) →
    (∀ j, Se R t j → gp R t j ≤ tg R t x) → m.head = true ∧ tg R t x ≤ toLex (m.gl, m.gb)

/-- The strongest carried token at the node of `i`. -/
theorem best0_spec (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) :
    (best0 (al R t i) = none ∧ ∀ x, R.pos t x = R.pos t i → (rc R t x).role ≤ 1 →
      (rc R t x).tk = false) ∨
    ∃ b, best0 (al R t i) = some (ag R t b) ∧ R.pos t b = R.pos t i ∧ (rc R t b).role ≤ 1 ∧
      (rc R t b).tk = true ∧ ∀ x, R.pos t x = R.pos t i → (rc R t x).role ≤ 1 →
        (rc R t x).tk = true → tg R t x ≤ tg R t b := by
  have hmem : ∀ x, R.pos t x = R.pos t i → (rc R t x).role ≤ 1 → (rc R t x).tk = true →
      ag R t x ∈ (al R t i).filter fun a => isZ a && a.2.tk := by
    intro x h1 h2 h3
    refine List.mem_filter.mpr ⟨(mem_al R).mpr ⟨x, h1, rfl⟩, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(isZ_ag R).mpr h2, h3⟩
  cases hb : best0 (al R t i) with
  | none =>
    refine Or.inl ⟨rfl, fun x h1 h2 => ?_⟩
    by_contra h
    have := hmem x h1 h2 (by simpa using h)
    rw [pick_none hb] at this
    simp at this
  | some b =>
    have hm := List.mem_filter.mp (pick_mem hb)
    obtain ⟨j, hj, rfl⟩ := (mem_al R).mp hm.1
    have hm2 := hm.2
    rw [Bool.and_eq_true] at hm2
    have h1 := (isZ_ag R).mp hm2.1
    refine Or.inr ⟨j, rfl, hj, h1, hm2.2, fun x a b c => ?_⟩
    rw [tg_zo R b, tg_zo R h1]
    exact pick_max (fun a => toLex (a.2.tl, a.2.tb)) tokGt_iff hb _ (hmem x a b c)

/-- **The settler of a node after slot 0** exists, is the old settler if there is one, and holds
the strongest arriving token unless its own group is larger. -/
theorem owner0_spec (R : PhaseRun tkRule w k) {t : ℕ} (hM : Mid R t True) (i : Fin k) :
    ∃ o m, owner0 (w.G.degree (R.pos t i)) (al R t i) = some (R.lab o, m) ∧
      R.pos t o = R.pos t i ∧ (∀ a, R.pos t a = R.pos t i → Se R t a → a = o) ∧
      Own R t (R.pos t i) o m := by
  have hho : ∀ a, Se R t a → Ho R t a := fun a h => ⟨h, hM.away trivial a h⟩
  cases hps : psi (al R t i) with
  | some s =>
    obtain ⟨j, hj, rfl, hh⟩ := psi_some R hps
    have hu : ∀ a, R.pos t a = R.pos t i → Se R t a → a = j := fun a h h' =>
      hM.inj a j h' hh.1 (h.trans hj.symm)
    obtain ⟨-, h2, h3, h4, h5, hb⟩ := hM.se j hh.1
    rcases best0_spec R t i with ⟨hb0, hno⟩ | ⟨b, hb0, hbp, hbr, hbt, hbm⟩
    · refine ⟨j, rc R t j, by unfold owner0; rw [hps, hb0]; rfl, hj, hu,
        ⟨h3, h2, h4, hj ▸ hb, h5, Or.inl ⟨hh.1, le_rfl⟩, fun h => Or.inl ⟨j, hj, Or.inl ⟨hh.1, h⟩, ?_⟩,
          fun _ => ⟨hh.1, rfl⟩, fun x hx ht _ _ => ?_⟩⟩
      · rw [tg_se R hh.1]; exact ⟨rfl, le_rfl⟩
      · rcases ht with ht | ⟨hr, ht⟩
        · obtain rfl := hu x hx ht.1
          exact ⟨ht.2, by rw [tg_se R hh.1]; exact le_rfl⟩
        · rw [hno x hx hr] at ht; simp at ht
    · obtain ⟨-, -, -, -, htp, hen⟩ := hM.zo b hbr
      rw [hbp] at hen
      have hb' : Bd (w.G.degree (R.pos t i)) (rc R t j) := hj ▸ hb
      have hTb : Tkn R t b := Or.inr ⟨hbr, hbt⟩
      refine ⟨j, receive (w.G.degree (R.pos t i)) (rc R t j) (rc R t b).tl (rc R t b).tb
        (rc R t b).tf (rc R t b).tp (rc R t b).entry, by unfold owner0; rw [hps, hb0]; rfl, hj, hu, ?_⟩
      obtain ⟨-, -, -, -, -, k6, k7, k8⟩ := receive_keep (w.G.degree (R.pos t i))
          (rc R t j) (rc R t b).tl (rc R t b).tb (rc R t b).tf (rc R t b).tp (rc R t b).entry
      have hsp := receive_spec (w.G.degree (R.pos t i)) (rc R t j) (rc R t b).tl (rc R t b).tb
          (rc R t b).tf (rc R t b).tp (rc R t b).entry
      have hps' := receive_pass (deg := w.G.degree (R.pos t i)) (m := rc R t j)
        (l := (rc R t b).tl) (b := (rc R t b).tb) (fw := (rc R t b).tf) (pin := (rc R t b).entry)
        (htp hbt) h5
      have hbd := hb'.receive (rc R t b).tl (rc R t b).tb (rc R t b).tf (rc R t b).tp hen
      generalize receive (w.G.degree (R.pos t i)) (rc R t j) (rc R t b).tl (rc R t b).tb
          (rc R t b).tf (rc R t b).tp (rc R t b).entry = m at *
      have htb := tg_zo R hbr
      refine ⟨k7.trans h3, k6.trans h2, k8.trans h4, hbd, hps', ?_, ?_, ?_, ?_⟩
      · rcases hsp with ⟨rfl, -⟩ | ⟨-, -, -, h⟩
        · exact Or.inl ⟨hh.1, le_rfl⟩
        · exact Or.inl ⟨hh.1, h⟩
      · intro hhd
        left
        rcases hsp with ⟨rfl, -⟩ | ⟨-, h1, h2, -⟩
        · exact ⟨j, hj, Or.inl ⟨hh.1, hhd⟩, by rw [tg_se R hh.1]; exact ⟨rfl, le_rfl⟩⟩
        · exact ⟨b, hbp, hTb, by rw [htb]; exact h1.symm, by rw [htb]; exact h2⟩
      · intro hhd
        rcases hsp with ⟨rfl, -⟩ | ⟨h, -⟩
        · exact ⟨hh.1, rfl⟩
        · rw [hhd] at h; simp at h
      · intro x hx ht hmt hms
        have hsx : tg R t x ≤ tg R t b → m.head = true ∧ tg R t x ≤ toLex (m.gl, m.gb) := by
          intro hxb
          rw [htb] at hxb
          rcases hsp with ⟨rfl, h⟩ | ⟨h, -, h2, -⟩
          · exact absurd ((hms j hh.1).trans hxb) (not_le.mpr h)
          · exact ⟨h, hxb.trans h2⟩
        rcases ht with ht | ⟨hr, ht⟩
        · obtain rfl := hu x hx ht.1
          rw [tg_se R hh.1]
          rcases hsp with ⟨rfl, -⟩ | ⟨h, -, -, h2⟩
          · exact ⟨ht.2, le_rfl⟩
          · exact ⟨h, h2⟩
        · exact hsx (hbm x hx hr ht)
  | none =>
    have hns : ∀ a, R.pos t a = R.pos t i → (rc R t a).role ≤ 1 := by
      intro a ha
      have h1 := hM.role a
      have h2 : ¬ Se R t a := fun h => psi_none R hps ha (hho a h)
      unfold Se at h2; omega
    cases hpk : pick (fun x y => glt (lev0 (al R t i) x) x.1 (lev0 (al R t i) y) y.1)
        ((al R t i).filter isZ) with
    | none =>
      have : ag R t i ∈ (al R t i).filter isZ :=
        List.mem_filter.mpr ⟨(mem_al R).mpr ⟨i, rfl, rfl⟩, (isZ_ag R).mpr (hns i rfl)⟩
      rw [pick_none hpk] at this
      simp at this
    | some z =>
      obtain ⟨o, ho, rfl⟩ := (mem_al R).mp (pick_filter_mem hpk)
      have hro := hns o ho
      have hown : owner0 (w.G.degree (R.pos t i)) (al R t i) =
          some (R.lab o, fresh0 (best0 (al R t i)) (R.lab o)) := by
        unfold owner0; rw [hps]
        show (match pick (fun x y => glt (lev0 (al R t i) x) x.1 (lev0 (al R t i) y) y.1)
          ((al R t i).filter isZ) with
          | none => none
          | some z => some (z.1, fresh0 (best0 (al R t i)) z.1)) = _
        rw [hpk]; rfl
      refine ⟨o, fresh0 (best0 (al R t i)) (R.lab o), hown, ho, fun a ha hs => ?_, ?_⟩
      · have := hns a ha; unfold Se at hs; omega
      · rcases best0_spec R t i with ⟨hb0, hno⟩ | ⟨b, hb0, hbp, hbr, hbt, hbm⟩
        · rw [hb0]
          refine ⟨rfl, rfl, rfl, Bd.capture _ _ _ (Nat.zero_le _), fun _ => (show 1 ≤ 2 by decide),
            Or.inr ⟨hro, rfl⟩, fun _ => Or.inr ⟨hro, rfl⟩, fun h => by simp [fresh0, capture] at h,
            fun x hx ht _ _ => ?_⟩
          rcases ht with ht | ⟨hr, ht⟩
          · have h1 := hns x hx
            have h2 := ht.1
            unfold Se at h2; omega
          · rw [hno x hx hr] at ht; simp at ht
        · rw [hb0]
          have hen := (hM.zo b hbr).2.2.2.2.2
          rw [hbp] at hen
          have htb := tg_zo R hbr
          refine ⟨rfl, rfl, rfl, Bd.capture _ _ _ hen, fun _ => (show 1 ≤ 2 by decide),
            Or.inr ⟨hro, rfl⟩, fun _ => Or.inl ⟨b, hbp, Or.inr ⟨hbr, hbt⟩, ?_⟩,
            fun h => by simp [fresh0, capture] at h, fun x hx ht _ _ => ⟨rfl, ?_⟩⟩
          · rw [htb]; exact ⟨rfl, le_rfl⟩
          · rcases ht with ht | ⟨hr, ht⟩
            · have h1 := hns x hx
              have h2 := ht.1
              unfold Se at h2; omega
            · exact (hbm x hx hr ht).trans htb.le

/-- The level-up and the end of a pass. -/
theorem resolve_spec {deg : ℕ} {m : St} {z : Option Ag} (hz : z ≠ none → m.head = true)
    (h1 : m.dn = false) (h2 : m.frz = false) (h3 : m.xp = 0) (h4 : m.head = true → m.pass ≤ 2)
    (hb : Bd deg m) :
    (endpass deg (levelup z m)).dn = false ∧ (endpass deg (levelup z m)).frz = false ∧
    (endpass deg (levelup z m)).xp = 0 ∧ (endpass deg (levelup z m)).head = m.head ∧
    (endpass deg (levelup z m)).gb = m.gb ∧ m.gl ≤ (endpass deg (levelup z m)).gl ∧
    (m.head = false → (endpass deg (levelup z m)).gl = m.gl) ∧
    Bd deg (endpass deg (levelup z m)) ∧
    ((endpass deg (levelup z m)).head = true → (endpass deg (levelup z m)).pass ≤ 3) := by
  have hl : (levelup z m).dn = false ∧ (levelup z m).frz = false ∧ (levelup z m).xp = 0 ∧
      (levelup z m).head = m.head ∧ (levelup z m).gb = m.gb ∧ m.gl ≤ (levelup z m).gl ∧
      (m.head = false → (levelup z m).gl = m.gl) ∧ Bd deg (levelup z m) ∧
      ((levelup z m).head = true → (levelup z m).pass ≤ 2) := by
    cases z with
    | none => exact ⟨h1, h2, h3, rfl, rfl, le_rfl, fun _ => rfl, hb, h4⟩
    | some a =>
      have hh := hz (by simp)
      exact ⟨h1, h2, h3, hh.symm, rfl, Nat.le_succ _, fun h => by rw [hh] at h; simp at h,
        Bd.capture _ _ _ (Nat.zero_le _), fun _ => (by decide : 1 ≤ 2)⟩
  generalize levelup z m = q at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hl
  unfold endpass
  split
  · rename_i h
    have h9 := a9 h.1
    rw [ite_eq_left (by omega)]
    exact ⟨a1, a2, a3, a4, a5, a6, a7, ⟨a8.1, a8.2, nextKid_le _ _ _, a8.4, a8.5⟩,
      fun _ => by show q.pass + 1 ≤ 3; omega⟩
  · exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun h => (a9 h).trans (by decide)⟩

/-- Only a node with a token goes one level up. -/
theorem mate0_head {l : List Ag} {p : Ag} (h : mate0 l p ≠ none) : p.2.head = true := by
  by_contra h'
  exact h (by unfold mate0; rw [ite_eq_right h'])

/-- **Slot 0 at the node of `i`**: one agent `o` is the settler; the others have no home and no
token. -/
theorem slot0_node (R : PhaseRun tkRule w k) {t : ℕ} (hM : Mid R t True) (h9 : t % 9 = 0)
    (i : Fin k) : ∃ o m, owner0 (w.G.degree (R.pos t i)) (al R t i) = some (R.lab o, m) ∧
      R.pos t o = R.pos t i ∧ (∀ a, R.pos t a = R.pos t i → Se R t a → a = o) ∧
      Own R t (R.pos t i) o m ∧
      rc R (t + 1) o = { endpass (w.G.degree (R.pos t i))
          (levelup (mate0 (al R t i) (R.lab o, m)) m) with
        role := 2, clk := t + 1, away := false, tk := false } ∧
      ∀ a, R.pos t a = R.pos t i → a ≠ o → (rc R t a).role ≤ 1 ∧
        rc R (t + 1) a = { tick (rc R t a) with
          role := 1, tk := false
          lvl := if (mate0 (al R t i) (R.lab o, m)).map Prod.fst = some (R.lab a) then 0
            else lev0 (al R t i) (ag R t a) } := by
  obtain ⟨o, m, h1, h2, h3, h4⟩ := owner0_spec R hM i
  have hco : ∀ a, R.pos t a = R.pos t i →
      co R t a = (slot0 (w.G.degree (R.pos t i)) (ag R t a) (al R t i), 0) := by
    intro a ha
    have : (ag R t a).2.clk % 9 = 0 := by show (rc R t a).clk % 9 = 0; rw [hM.clk]; exact h9
    rw [← al_congr R ha, ← ha]
    simp [co, core, this]
  have hr3 : ∀ a, (rc R t a).role ≠ 3 := fun a => by have := hM.role a; omega
  have hdn := (resolve_spec (z := mate0 (al R t i) (R.lab o, m)) (fun h => mate0_head h)
    h4.dn h4.frz h4.xp h4.pass h4.bd).1
  refine ⟨o, m, h1, h2, h3, h4, ?_, fun a ha hne => ?_⟩
  · rw [(step_stay R (hr3 o) (hco o h2)).1]
    unfold slot0
    rw [h1]
    show (if (ag R t o).1 = R.lab o then _ else _) = _
    rw [ite_eq_left (show (ag R t o).1 = R.lab o from rfl), ite_eq_right (by rw [hdn]; simp)]
    show _ = ({ endpass (w.G.degree (R.pos t i)) (levelup (mate0 (al R t i) (R.lab o, m)) m) with
        role := 2, clk := t + 1, away := false, tk := false } : St)
    have : (ag R t o).2.clk = t := hM.clk o
    rw [this]
  · have hra : (rc R t a).role ≤ 1 := by
      have h := hM.role a
      have h' : ¬ Se R t a := fun h => hne (h3 a ha h)
      unfold Se at h'; omega
    refine ⟨hra, ?_⟩
    rw [(step_stay R (hr3 a) (hco a ha)).1]
    unfold slot0
    rw [h1]
    show (if (ag R t a).1 = R.lab o then _ else _) = _
    rw [ite_eq_right (show ¬ (ag R t a).1 = R.lab o from fun h => hne (R.hlab h)), ite_eq_left ((isZ_ag R).mpr hra)]
    rfl

/-- **Slot 0** gives the invariant of a rest round; homes stay and groups do not decrease. -/
theorem run_slot0 (R : PhaseRun tkRule w k) {t : ℕ} (hM : Mid R t True) (h9 : t % 9 = 0) :
    Inv R (t + 1) ∧ ∀ i, Se R t i → Se R (t + 1) i ∧ R.pos (t + 1) i = R.pos t i ∧
      gp R t i ≤ gp R (t + 1) i := by
  have hpos : ∀ a, R.pos (t + 1) a = R.pos t a := by
    intro a
    refine (step_stay R (m := slot0 (w.G.degree (R.pos t a)) (ag R t a) (al R t a))
      (by have := hM.role a; omega) ?_).2
    have : (ag R t a).2.clk % 9 = 0 := by show (rc R t a).clk % 9 = 0; rw [hM.clk]; exact h9
    simp [co, core, this]
  -- the settler of a node and its new record
  have node : ∀ i, ∃ o m, R.pos t o = R.pos t i ∧
      (∀ a, R.pos t a = R.pos t i → Se R (t + 1) a → a = o) ∧
      (∀ a, R.pos t a = R.pos t i → Se R t a → a = o) ∧ Own R t (R.pos t i) o m ∧
      Se R (t + 1) o ∧ (rc R (t + 1) o).head = m.head ∧ (rc R (t + 1) o).gb = m.gb ∧
      toLex (m.gl, m.gb) ≤ gp R (t + 1) o ∧
      (m.head = false → gp R (t + 1) o = toLex (m.gl, m.gb)) ∧
      ((rc R (t + 1) o).clk = t + 1 ∧ (rc R (t + 1) o).tk = false ∧
        (rc R (t + 1) o).away = false ∧ (rc R (t + 1) o).frz = false ∧
        (rc R (t + 1) o).dn = false ∧ (rc R (t + 1) o).xp = 0) ∧
      Bd (w.G.degree (R.pos t i)) (rc R (t + 1) o) ∧
      ((rc R (t + 1) o).head = true → (rc R (t + 1) o).pass ≤ 3) ∧
      ∀ a, R.pos t a = R.pos t i → a ≠ o → Zo R (t + 1) a ∧
        ((rc R (t + 1) a).clk = t + 1 ∧ (rc R (t + 1) a).tk = false ∧
          (rc R (t + 1) a).away = false ∧ (rc R (t + 1) a).frz = false ∧
          (rc R (t + 1) a).dn = false ∧ (rc R (t + 1) a).xp = 0) ∧
        (rc R (t + 1) a).entry ≤ w.G.degree (R.pos t a) := by
    intro i
    obtain ⟨o, m, -, h2, h3, h4, e1, h5⟩ := slot0_node R hM h9 i
    have hoth : ∀ a, R.pos t a = R.pos t i → a ≠ o → Zo R (t + 1) a ∧
        ((rc R (t + 1) a).clk = t + 1 ∧ (rc R (t + 1) a).tk = false ∧
          (rc R (t + 1) a).away = false ∧ (rc R (t + 1) a).frz = false ∧
          (rc R (t + 1) a).dn = false ∧ (rc R (t + 1) a).xp = 0) ∧
        (rc R (t + 1) a).entry ≤ w.G.degree (R.pos t a) := by
      intro a ha hne
      obtain ⟨hr, e⟩ := h5 a ha hne
      obtain ⟨z1, z2, z3, z4, -, z6⟩ := hM.zo a hr
      unfold Zo
      rw [e]
      exact ⟨rfl, ⟨congrArg (· + 1) (hM.clk a), rfl, z1, z2, z3, z4⟩, z6⟩
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
      resolve_spec (z := mate0 (al R t i) (R.lab o, m)) (fun h => mate0_head h)
        h4.dn h4.frz h4.xp h4.pass h4.bd
    refine ⟨o, m, h2, fun a ha hs => ?_, h3, h4, ?_⟩
    · by_contra hne
      have h1 := (hoth a ha hne).1
      unfold Se at hs; unfold Zo at h1; omega
    unfold Se gp
    rw [e1]
    refine ⟨rfl, r4, r5, ?_, fun h => ?_, ⟨rfl, rfl, rfl, r2, r1, r3⟩,
      ⟨r8.1, r8.2, r8.3, r8.4, r8.5⟩, r9, hoth⟩
    · show toLex (m.gl, m.gb) ≤ toLex (_, _)
      rw [r5]
      rcases Nat.eq_or_lt_of_le r6 with h | h
      · rw [← h]
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
    · show toLex (_, _) = toLex (m.gl, m.gb)
      rw [r5, r7 h]
  have hS : ∀ i, Se R t i → Se R (t + 1) i := by
    intro i hi
    obtain ⟨o, m, -, -, h3, -, h5, -⟩ := node i
    rw [h3 i rfl hi]; exact h5
  have hgrp : ∀ i, Se R t i → gp R t i ≤ gp R (t + 1) i := by
    intro i hi
    obtain ⟨o, m, -, -, h3, h4, -, -, -, h8, -⟩ := node i
    obtain rfl := h3 i rfl hi
    rcases h4.old with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.trans h8
    · unfold Se at hi; omega
  have hinj : ∀ i j, Se R (t + 1) i → Se R (t + 1) j → R.pos (t + 1) i = R.pos (t + 1) j →
      i = j := by
    intro i j hi hj hp
    rw [hpos, hpos] at hp
    obtain ⟨o, m, -, h2, -⟩ := node i
    rw [h2 i rfl hi, h2 j hp.symm hj]
  refine ⟨⟨⟨fun i => ?_, fun i => ?_, hinj, fun i => ?_⟩, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, ?_⟩, fun i hi => ⟨hS i hi, hpos i, hgrp i hi⟩⟩
  · obtain ⟨o, m, -, -, -, -, h5, -, -, -, -, -, -, -, h13⟩ := node i
    by_cases h : i = o
    · rw [h]; exact Or.inl h5
    · exact Or.inr (h13 i rfl h).1
  · obtain ⟨o, m, -, -, -, -, -, -, -, -, -, h10, -, -, h13⟩ := node i
    by_cases h : i = o
    · rw [h]; exact h10
    · exact (h13 i rfl h).2.1
  · obtain ⟨o, m, h1, -, -, -, h5, -⟩ := node i
    exact ⟨o, h5, by rw [hpos, hpos, h1]⟩
  · obtain ⟨o, m, -, h2, -, -, -, -, -, -, -, -, h11, -⟩ := node i
    rw [hpos]
    have := h2 i rfl hi
    rw [← this] at h11
    exact h11
  · obtain ⟨o, m, -, -, -, -, h5, -, -, -, -, -, -, -, h13⟩ := node i
    rw [hpos]
    by_cases h : i = o
    · rw [← h] at h5; unfold Se at h5; unfold Zo at hi; omega
    · exact (h13 i rfl h).2.2
  · obtain ⟨o, m, -, h2, -, -, -, -, -, -, -, -, -, h12, -⟩ := node i
    have := h2 i rfl hi.1
    rw [← this] at h12
    exact h12 hi.2
  -- the tokens
  have htk : ∀ i, Tkn R (t + 1) i → Hd R (t + 1) i := by
    intro i hi
    rcases hi with h | ⟨h, h'⟩
    · exact h
    · obtain ⟨o, m, -, -, -, -, -, -, -, -, -, h10, -, -, h13⟩ := node i
      by_cases hio : i = o
      · rw [hio, h10.2.1] at h'; simp at h'
      · rw [(h13 i rfl hio).2.1.2.1] at h'; simp at h'
  refine hM.tok.step (fun x i => Se R (t + 1) i ∧ R.pos t i = R.pos t x) ?_ hS ?_ ?_ ?_
  · rintro x i j ⟨hi, hix⟩ ⟨hj, hjx⟩
    exact hinj i j hi hj (by rw [hpos, hpos, hix, hjx])
  · intro j hj
    obtain ⟨o, m, -, h2, -, h4, -, h6, -, -, h9', -⟩ := node j
    obtain rfl := h2 j rfl hj
    cases hh : m.head with
    | true => exact Or.inr ⟨hj, h6.trans hh⟩
    | false =>
      obtain ⟨a, b⟩ := h4.keep hh
      exact Or.inl ⟨a, (h9' hh).trans b.symm⟩
  · intro i hi
    have hd := htk i hi
    obtain ⟨o, m, -, h2, -, h4, -, h6, h7, h8, -⟩ := node i
    obtain rfl := h2 i rfl hd.1
    rw [tg_se R hd.1]
    rcases h4.src (h6.symm.trans hd.2) with ⟨x, hx, hxt, hxb, hxl⟩ | ⟨hr, hb⟩
    · exact Or.inl ⟨x, hxt, ⟨hd.1, hx.symm⟩, hxb.trans h7.symm, hxl.trans h8⟩
    · refine Or.inr ⟨?_, hd.1, h7.trans hb⟩
      unfold Se; omega
  · intro x hx hmt hms
    obtain ⟨o, m, h1, -, -, h4, h5, h6, -, h8, -⟩ := node x
    obtain ⟨a, b⟩ := h4.top x rfl hx hmt hms
    exact ⟨o, Or.inl ⟨h5, h6.trans a⟩, by rw [tg_se R h5]; exact b.trans h8⟩

/-! ## The units -/

/-- The start round is a round before slot 0. -/
theorem start_mid (R : PhaseRun tkRule w k) (h0 : Start R) : Mid R 0 True := by
  have hr : ∀ i, rc R 0 i = {} := fun i => by
    unfold rc; rw [h0 i]; exact dec_zero
  have hs : ∀ i, ¬ Se R 0 i := fun i h => by unfold Se at h; rw [hr] at h; simp at h
  have ht : ∀ i, ¬ Tkn R 0 i := fun i h => by
    rcases h with h | ⟨-, h⟩
    · exact hs i h.1
    · rw [hr] at h; simp at h
  refine ⟨fun i => by rw [hr], fun i => by rw [hr]; exact Nat.zero_le _,
    fun i h => absurd h (hs i), fun _ i h => absurd h (hs i), fun i _ => ?_,
    fun i _ h => absurd h (hs i), ⟨fun i _ h => absurd h (ht i), fun i _ h => absurd h (ht i),
      fun i h => absurd h (hs i), fun i h => absurd h (ht i), fun i h => absurd h (hs i)⟩⟩
  rw [hr]
  exact ⟨rfl, rfl, rfl, rfl, fun h => by simp at h, Nat.zero_le _⟩

/-- **One unit** from a rest round without a token in pass 3. -/
theorem run_unit (R : PhaseRun tkRule w k) {U : ℕ} (hI : Inv R (rest U)) (hp : ¬ Pass3 R U) :
    Inv R (rest (U + 1)) ∧ ∀ i, Se R (rest U) i → Se R (rest (U + 1)) i ∧
      R.pos (rest (U + 1)) i = R.pos (rest U) i ∧ gp R (rest U) i ≤ gp R (rest (U + 1)) i := by
  have hm : rest U % 9 = 1 := by unfold rest; omega
  obtain ⟨i5, p5⟩ := run_probe R hI hm
  have hse5 : ∀ i, Se R (rest U + 4) i ↔ Se R (rest U) i := fun i => by
    unfold Se; rw [fr_get (p5 i).2 St.role fun _ => rfl]
  have hgp5 : ∀ i, gp R (rest U + 4) i = gp R (rest U) i := fun i => by
    unfold gp
    rw [fr_get (p5 i).2 St.gl fun _ => rfl, fr_get (p5 i).2 St.gb fun _ => rfl]
  have hpass : ∀ i, Hd R (rest U + 4) i → (rc R (rest U + 4) i).pass ≤ 2 := by
    intro i hi
    have hd : Hd R (rest U) i :=
      ⟨(hse5 i).mp hi.1, (fr_get (p5 i).2 St.head fun _ => rfl).symm.trans hi.2⟩
    have h1 := hI.pass i hd
    have h2 : (rc R (rest U) i).pass ≠ 3 := fun h => hp ⟨i, hd, h⟩
    rw [fr_get (p5 i).2 St.pass fun _ => rfl]
    omega
  have g6 := run_slot5 R i5 (by omega) hpass
  obtain ⟨m7, p7⟩ := run_slot6 R g6 (by omega) i5.rest.role
  obtain ⟨m8, p8⟩ := run_slot78 R m7 (Or.inl (by omega))
  obtain ⟨m9, p9⟩ := run_slot78 R m8 (Or.inr (by omega))
  obtain ⟨i10, p10⟩ := run_slot0 R m9 (by omega)
  have e : rest (U + 1) = rest U + 4 + 1 + 1 + 1 + 1 + 1 := by unfold rest; omega
  rw [e]
  refine ⟨i10, fun i hi => ?_⟩
  obtain ⟨a7, b7, c7⟩ := p7 i ((hse5 i).mpr hi)
  obtain ⟨a8, b8, c8⟩ := p8 i a7
  obtain ⟨a9, b9, c9⟩ := p9 i a8
  obtain ⟨a10, b10, c10⟩ := p10 i a9
  refine ⟨a10, by rw [b10, b9, b8, b7, (p5 i).1], ?_⟩
  rw [hgp5, ← c8, ← c9] at c7
  exact c7.trans c10

/-- The full invariant at every rest round before pass 3. -/
theorem inv_rest (R : PhaseRun tkRule w k) (h0 : Start R) : ∀ {U : ℕ}, Pre R U → Inv R (rest U)
  | 0, _ => (run_slot0 R (start_mid R h0) rfl).1
  | U + 1, hU =>
    (run_unit R (inv_rest R h0 fun V hV => hU V (Nat.lt_succ_of_lt hV)) (hU U (Nat.lt_succ_self U))).1

/-! ## P1: slots, homes and groups (I1, I2) -/

/-- **I1**: at a rest round everybody is a settler or a zombie, nobody is under way, homes are
different, and every agent is at the home of a settler. -/
theorem rest_inv (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R U) :
    Rest R (rest U) := (inv_rest R h0 hU).rest

/-- A settler keeps its home, and its group never decreases. -/
theorem home_mono (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {i : Fin k}
    (hi : Se R (rest U) i) : Se R (rest (U + 1)) i ∧ R.pos (rest (U + 1)) i = R.pos (rest U) i ∧
      gp R (rest U) i ≤ gp R (rest (U + 1)) i :=
  (run_unit R (inv_rest R h0 fun V hV => hU V (Nat.lt_succ_of_lt hV)) (hU U (Nat.lt_succ_self U))).2
    i hi

/-- **I2**: one token for each label, with the largest level of its label. -/
theorem token_unique (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R U) {h j : Fin k}
    (hh : Hd R (rest U) h) (hj : Se R (rest U) j)
    (hb : (rc R (rest U) j).gb = (rc R (rest U) h).gb) :
    (rc R (rest U) j).gl ≤ (rc R (rest U) h).gl ∧ (Hd R (rest U) j → j = h) := by
  have hT := (inv_rest R h0 hU).tok
  refine ⟨?_, fun hd => hT.uniq j h (Or.inl hd) (Or.inl hh) ?_⟩
  · have := hT.dom h j (Or.inl hh) hj (by rw [tg_se R hh.1]; exact hb)
    rw [tg_se R hh.1] at this
    rcases Prod.Lex.le_iff.mp this with h1 | h1
    · exact le_of_lt h1
    · exact le_of_eq h1.1
  · rw [tg_se R hj, tg_se R hh.1]; exact hb

/-- **I2**: some token has the largest group of all settlers. -/
theorem max_token (R : PhaseRun tkRule w k) (h0 : Start R) (hn : 2 ≤ w.n) {U : ℕ} (hU : Pre R U) :
    ∃ h, Hd R (rest U) h ∧ ∀ j, Se R (rest U) j → gp R (rest U) j ≤ gp R (rest U) h := by
  have hr := rest_inv R h0 hU
  have hT := (inv_rest R h0 hU).tok
  have hd : ∀ x, Tkn R (rest U) x → Hd R (rest U) x := by
    intro x hx
    rcases hx with h | ⟨-, h⟩
    · exact h
    · rw [(hr.calm x).2.1] at h; simp at h
  obtain ⟨j, hj, -⟩ := hr.host ⟨0, by rw [R.hkn]; omega⟩
  obtain ⟨i, hi, -⟩ := hT.max j hj
  obtain ⟨x, hx, hm⟩ := exists_top R hi
  refine ⟨x, hd x hx, fun j' hj' => ?_⟩
  obtain ⟨y, hy, hle⟩ := hT.max j' hj'
  rw [← tg_se R (hd x hx).1]
  exact hle.trans (hm y hy)

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
