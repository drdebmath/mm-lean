module

public import MobilityMatters.Survey.Dispersion.DirectedTime.Search
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Set.Image

@[expose] public section

/-!
# The stage program for dispersion on directed graphs (hub task #7297)

The program is OURS, not the algorithm of [Italiano2022Directed] §5.  A settled robot stores a mark (the
stage in which its node was claimed), the name of the search that claimed it, and the register `NR` of
`Search.lean`.  An unsettled robot stores a clock (stage `j`, round `τ`), the name of its search, the two
ranks of the search, and the greatest label met.  A robot without a settled robot on its node settles if
its label is the least one (`nrm`).  Then, with `N = 4 ^ (j / 2)`:

* round `0`: the settled robot of every node with unsettled robots becomes the root of a search;
* rounds `1 … N`: every group makes one step of its ranked search, and stops at a node of another search;
* rounds `N + 1 … 4 N`: the robots follow the pointers, which do not change now; in the second `N` rounds
  they record the greatest settled label, in the last `N` rounds they stop at that robot.

| statement | Lean name | status |
|---|---|---|
| the program, and its run as a map on configurations | `prog`, `run_eq` | PROVED |
| the register of round `t` is at most polynomial in `t` and the instance | `bdd_tr`, `enc_lt` | PROVED |
| robots on distinct nodes stay for ever, with constant registers | `tr_static` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.DirectedTime

open MobilityMatters.Assemble.DirectedAgents

/-! ## Choosing the element with a property -/

open Classical in
/-- An element with the property, when there is one. -/
noncomputable def pick {α : Type*} (A : α → Prop) : Option α :=
  if h : ∃ a, A a then some h.choose else none

theorem pick_eq {α : Type*} {A : α → Prop} {a : α} (h : A a) (hu : ∀ b, A b → b = a) :
    pick A = some a := by
  have hex : ∃ a, A a := ⟨a, h⟩
  unfold pick
  rw [dite_eq_left hex, hu _ hex.choose_spec]

theorem pick_none {α : Type*} {A : α → Prop} (h : ∀ a, ¬ A a) : pick A = none := by
  unfold pick
  rw [dite_eq_right (fun ⟨a, ha⟩ => h a ha)]

theorem pick_spec {α : Type*} {A : α → Prop} {a : α} (h : pick A = some a) : A a := by
  unfold pick at h
  split_ifs at h with hex
  have := hex.choose_spec
  rwa [Option.some.inj h] at this

/-! ## The states and the rule -/

/-- The state of a robot: settled (mark, name of the search, register of the node) or unsettled (clock,
name of the search, rank it walks to, least rank met, greatest label met, still searching). -/
inductive St where
  | S (mk r : ℕ) (g : NR) : St
  | U (j τ r t m mx : ℕ) (al : Bool) : St

/-- The state of a settled robot. -/
def St.IsS (s : St) : Prop := ∃ mk r g, s = St.S mk r g

theorem St.isS_or (s : St) : s.IsS ∨ ∃ j τ r t m mx al, s = St.U j τ r t m mx al := by
  cases s with
  | S mk r g => exact Or.inl ⟨mk, r, g, rfl⟩
  | U j τ r t m mx al => exact Or.inr ⟨j, τ, r, t, m, mx, al, rfl⟩

theorem St.not_isS_U {j τ r t m mx : ℕ} {al : Bool} : ¬ (St.U j τ r t m mx al).IsS := by
  rintro ⟨_, _, _, h⟩; cases h

/-- The length of each of the four parts of stage `j`. -/
def NN (j : ℕ) : ℕ := 4 ^ (j / 2)

theorem NN_pos (j : ℕ) : 0 < NN j := Nat.pow_pos (by norm_num)

/-- The clock. -/
def tick (j τ : ℕ) : ℕ × ℕ := if τ < 4 * NN j then (j, τ + 1) else (j + 1, 0)

/-- One step of the search at a claimed node: the register, the two ranks, the port. -/
def gst (d : ℕ) (g : NR) (t m : ℕ) : NR × ℕ × ℕ × Option ℕ :=
  if g.pop = false ∧ g.rk = t then
    if (g.arr m).cur < d then ((g.arr m).launch, t, t, some (g.arr m).cur)
    else if (g.arr m).lo < t then ((g.arr m).popd, t - 1, t - 1, some (g.arr m).lop)
    else (g, t, m, none)
  else (g, t, if g.pop then m else min m g.rk, some g.nxt)

open Classical in
/-- **Settling**: on a node without a settled robot the least label settles (mark `0`: not claimed). -/
noncomputable def nrm (P : Set (ℕ × St)) (p : ℕ × St) : St :=
  if (∃ q ∈ P, q.2.IsS) ∨ ∃ q ∈ P, q.1 < p.1 then p.2 else .S 0 0 (NR.fresh 0)

/-- `x` is the label, mark, name and register of the settled robot. -/
def ResP (P : Set (ℕ × St)) (x : ℕ × ℕ × ℕ × NR) : Prop := (x.1, St.S x.2.1 x.2.2.1 x.2.2.2) ∈ P

/-- `c` is the clock of an unsettled robot. -/
def ClkP (P : Set (ℕ × St)) (c : ℕ × ℕ) : Prop :=
  ∃ l r t m mx al, (l, St.U c.1 c.2 r t m mx al) ∈ P

/-- `a` is the name and the ranks of a group that still searches. -/
def AlP (P : Set (ℕ × St)) (a : ℕ × ℕ × ℕ) : Prop :=
  ∃ l j τ mx, (l, St.U j τ a.1 a.2.1 a.2.2 mx true) ∈ P

/-- `a` is the group that acts: the group of the search that claimed the node, or on a node not claimed in
this stage the group of the least name. -/
def Mv (mk j r : ℕ) (P : Set (ℕ × St)) (a : ℕ × ℕ × ℕ) : Prop :=
  AlP P a ∧ (mk = j + 1 → a.1 = r) ∧ (mk ≠ j + 1 → ∀ b, AlP P b → a.1 ≤ b.1)

/-- The rule of the settled robot with label `l`, when the clock of its node is `(j, τ)`. -/
noncomputable def actS (d : ℕ) (P : Set (ℕ × St)) (l j τ mk r : ℕ) (g : NR) : St :=
  if τ = 0 then .S (j + 1) l (NR.fresh 0)
  else if τ ≤ NN j then
    match pick (Mv mk j r P) with
    | none => .S mk r g
    | some a => if mk = j + 1 then .S mk r (gst d g a.2.1 a.2.2).1
        else .S (j + 1) a.1 (NR.fresh (a.2.1 + 1))
  else .S mk r g

/-- The rule of an unsettled robot; the settled robot of its node is `(l₀, mk, r₀, g)`. -/
noncomputable def actU (d : ℕ) (P : Set (ℕ × St)) (j τ r t m mx : ℕ) (al : Bool)
    (l₀ mk r₀ : ℕ) (g : NR) : St × Option ℕ :=
  if τ = 0 then (.U j 1 l₀ 0 0 0 true, none)
  else if τ ≤ NN j then
    if al = true ∧ pick (Mv mk j r₀ P) = some (r, t, m) then
      if mk = j + 1 then
        (.U j (τ + 1) r (gst d g t m).2.1 (gst d g t m).2.2.1 mx true, (gst d g t m).2.2.2)
      else (.U j (τ + 1) r (t + 1) (t + 1) mx true, none)
    else (.U j (τ + 1) r t m mx false, none)
  else
    (.U (tick j τ).1 (tick j τ).2 r t m
        (if τ ≤ 2 * NN j then 0 else if τ ≤ 3 * NN j then max mx l₀ else mx) al,
      if mk = j + 1 ∧ ¬ (3 * NN j < τ ∧ l₀ = mx) then some g.nxt else none)

/-- **The rule**: `P` is the set of labels and states on the node, `p` the robot itself. -/
noncomputable def act (d : ℕ) (P : Set (ℕ × St)) (p : ℕ × St) : St × Option ℕ :=
  match p.2 with
  | .S mk r g =>
    (match pick (ClkP P) with
      | none => .S mk r g
      | some c => actS d P p.1 c.1 c.2 mk r g, none)
  | .U j τ r t m mx al =>
    match pick (ResP P) with
    | none => (.U j τ r t m mx al, none)
    | some x => actU d P j τ r t m mx al x.1 x.2.1 x.2.2.1 x.2.2.2

/-! ## The coding of a state in one number -/

/-- The register of a state. -/
def enc : St → ℕ
  | .S mk r g => Nat.pair 0 (Nat.pair (Nat.pair (Nat.pair mk r) (Nat.pair g.rk g.cur))
      (Nat.pair (Nat.pair g.nxt g.lo) (Nat.pair g.lop (if g.pop then 1 else 0))))
  | .U j τ r t m mx al => Nat.pair 1 (Nat.pair (Nat.pair (Nat.pair j τ) (Nat.pair r t))
      (Nat.pair (Nat.pair m mx) (Nat.pair (if al then 1 else 0) 0)))

/-- The state of a register. -/
def dec (x : ℕ) : St :=
  let h := x.unpair.2.unpair
  let a := h.1.unpair
  let b := h.2.unpair
  if x.unpair.1 = 0 then
    .S a.1.unpair.1 a.1.unpair.2
      ⟨a.2.unpair.1, a.2.unpair.2, b.1.unpair.1, b.1.unpair.2, b.2.unpair.1,
        decide (b.2.unpair.2 = 1)⟩
  else .U a.1.unpair.1 a.1.unpair.2 a.2.unpair.1 a.2.unpair.2 b.1.unpair.1 b.1.unpair.2
      (decide (b.2.unpair.1 = 1))

theorem dec_enc (s : St) : dec (enc s) = s := by
  cases s with
  | S mk r g =>
    obtain ⟨rk, cur, nxt, lo, lop, pop⟩ := g
    cases pop <;> simp [enc, dec, Nat.unpair_pair]
  | U j τ r t m mx al => cases al <;> simp [enc, dec, Nat.unpair_pair]

/-- Every number stored in the state is at most `B`. -/
def Bdd (B : ℕ) : St → Prop
  | .S mk r g => mk ≤ B ∧ r ≤ B ∧ g.rk ≤ B ∧ g.cur ≤ B ∧ g.nxt ≤ B ∧ g.lo ≤ B ∧ g.lop ≤ B
  | .U j τ r t m mx _ => j ≤ B ∧ τ ≤ B ∧ r ≤ B ∧ t ≤ B ∧ m ≤ B ∧ mx ≤ B

theorem pair_lt_two_pow {a b e : ℕ} (ha : a < 2 ^ e) (hb : b < 2 ^ e) :
    Nat.pair a b < 2 ^ (2 * e) := by
  refine lt_of_lt_of_le (Nat.pair_lt_max_add_one_sq a b) ?_
  have h : max a b + 1 ≤ 2 ^ e := Nat.succ_le_of_lt (max_lt ha hb)
  calc (max a b + 1) ^ 2 ≤ (2 ^ e) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * e) := by rw [← pow_mul, Nat.mul_comm]

/-- **The register of a state with small numbers is small.** -/
theorem enc_lt {B e : ℕ} (he : 1 ≤ e) (hB : B < 2 ^ e) {s : St} (h : Bdd B s) :
    enc s < 2 ^ (16 * e) := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have h1 : ∀ b : Bool, (if b then 1 else 0) < 2 ^ e := fun b => by split_ifs <;> omega
  have h8 : 2 ≤ 2 ^ (2 * (2 * (2 * e))) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h16 : 16 * e = 2 * (2 * (2 * (2 * e))) := by ring
  rw [h16]
  cases s with
  | S mk r g =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
    exact pair_lt_two_pow (by omega) (pair_lt_two_pow
      (pair_lt_two_pow (pair_lt_two_pow (by omega) (by omega)) (pair_lt_two_pow (by omega) (by omega)))
      (pair_lt_two_pow (pair_lt_two_pow (by omega) (by omega)) (pair_lt_two_pow (by omega) (h1 _))))
  | U j τ r t m mx al =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    exact pair_lt_two_pow (by omega) (pair_lt_two_pow
      (pair_lt_two_pow (pair_lt_two_pow (by omega) (by omega)) (pair_lt_two_pow (by omega) (by omega)))
      (pair_lt_two_pow (pair_lt_two_pow (by omega) (by omega)) (pair_lt_two_pow (h1 _) (by omega))))

/-! ## The rule keeps the numbers small -/

theorem Bdd.mono {B C : ℕ} (hBC : B ≤ C) {s : St} (h : Bdd B s) : Bdd C s := by
  cases s with
  | S mk r g =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | U j τ r t m mx al =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The numbers of a node register. -/
def NB (B : ℕ) (g : NR) : Prop := g.rk ≤ B ∧ g.cur ≤ B ∧ g.nxt ≤ B ∧ g.lo ≤ B ∧ g.lop ≤ B

theorem gst_bdd {B d : ℕ} {g : NR} {t m : ℕ} (hg : NB B g) (hd : d ≤ B) (ht : t ≤ B) (hm : m ≤ B) :
    NB B (gst d g t m).1 ∧ (gst d g t m).2.1 ≤ B ∧ (gst d g t m).2.2.1 ≤ B := by
  obtain ⟨a3, a4, a5, a6, a7⟩ := hg
  have harr : NB B (g.arr m) := by
    unfold NR.arr
    split_ifs
    · exact ⟨a3, a4, a5, hm, a5⟩
    · exact ⟨a3, a4, a5, a6, a7⟩
  obtain ⟨b3, b4, b5, b6, b7⟩ := harr
  unfold gst
  split_ifs with h1 h2 h3 h4
  · exact ⟨⟨b3, Nat.succ_le_of_lt (lt_of_lt_of_le h2 hd), b4, b6, b7⟩, ht, ht⟩
  · exact ⟨⟨b3, b4, b7, b6, b7⟩, (Nat.sub_le _ _).trans ht, (Nat.sub_le _ _).trans ht⟩
  · exact ⟨⟨a3, a4, a5, a6, a7⟩, ht, hm⟩
  · exact ⟨⟨a3, a4, a5, a6, a7⟩, ht, hm⟩
  · exact ⟨⟨a3, a4, a5, a6, a7⟩, ht, (min_le_left _ _).trans hm⟩

theorem act_bdd {B d : ℕ} {P : Set (ℕ × St)} (hP : ∀ p ∈ P, p.1 ≤ B ∧ Bdd B p.2) (hd : d ≤ B)
    {p : ℕ × St} (hp : p ∈ P) : Bdd (B + 1) (act d P p).1 := by
  obtain ⟨hl, hs⟩ := hP p hp
  obtain ⟨l, s⟩ := p
  have hfr : ∀ x, x ≤ B + 1 → NB (B + 1) (NR.fresh x) := fun x hx =>
    ⟨hx, Nat.zero_le _, Nat.zero_le _, hx, Nat.zero_le _⟩
  have hal : ∀ {a : ℕ × ℕ × ℕ}, AlP P a → a.1 ≤ B ∧ a.2.1 ≤ B ∧ a.2.2 ≤ B := by
    rintro a ⟨l', j, τ, mx, h⟩
    obtain ⟨-, -, -, h1, h2, h3, -⟩ := hP _ h
    exact ⟨h1, h2, h3⟩
  cases s with
  | S mk r g =>
    have hs' : Bdd (B + 1) (St.S mk r g) := hs.mono (by omega)
    obtain ⟨a1, a2, hg⟩ := hs
    simp only [act]
    cases hc : pick (ClkP P) with
    | none => exact hs'
    | some c =>
      obtain ⟨l', r', t', m', mx', al', h'⟩ := pick_spec hc
      obtain ⟨-, c1, c2, -⟩ := hP _ h'
      have hl' : l ≤ B := hl
      have c1' : c.1 ≤ B := c1
      cases hq : pick (Mv mk c.1 r P) with
      | none =>
        simp only [actS, hq]
        split_ifs with h1 h2
        · exact ⟨by omega, by omega, hfr 0 (by omega)⟩
        · exact hs'
        · exact hs'
      | some a =>
        obtain ⟨b1, b2, b3⟩ := hal (pick_spec hq).1
        simp only [actS, hq]
        split_ifs with h1 h2 h3
        · exact ⟨by omega, by omega, hfr 0 (by omega)⟩
        · obtain ⟨e3, e4, e5, e6, e7⟩ := (gst_bdd (d := d) hg hd b2 b3).1
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨by omega, by omega, hfr _ (by omega)⟩
        · exact hs'
  | U j τ r t m mx al =>
    have hs' : Bdd (B + 1) (St.U j τ r t m mx al) := hs.mono (by omega)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
    simp only [act]
    cases hc : pick (ResP P) with
    | none => exact hs'
    | some x =>
      obtain ⟨l0, mk, r0, g⟩ := x
      obtain ⟨c0, c1, c2, hg⟩ := hP _ (pick_spec (A := ResP P) hc)
      have hg : NB B g := hg
      have c0' : l0 ≤ B := c0
      simp only [actU]
      split_ifs with h1 h2 h3 h4
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · obtain ⟨-, e1, e2⟩ := gst_bdd (d := d) hg hd a4 a5
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      all_goals
        have ht : (tick j τ).1 ≤ B + 1 ∧ (tick j τ).2 ≤ B + 1 := by
          unfold tick
          split_ifs
          · exact ⟨by omega, Nat.succ_le_succ a2⟩
          · exact ⟨Nat.succ_le_succ a1, Nat.zero_le _⟩
        exact ⟨ht.1, ht.2, by omega, by omega, by omega, by omega⟩

/-! ## Configurations -/

/-- A configuration: node and state of every robot. -/
abbrev Cf (k n : ℕ) := Fin k → Fin n × St

section
variable {k n : ℕ} (G : DiGraph n) (lab : Fin k → ℕ)

/-- The labels and states on the node `v`. -/
def PP (x : Cf k n) (v : Fin n) : Set (ℕ × St) := {p | ∃ i, (x i).1 = v ∧ p = (lab i, (x i).2)}

/-- The configuration after settling. -/
noncomputable def nz (x : Cf k n) : Cf k n :=
  fun i => ((x i).1, nrm (PP lab x (x i).1) (lab i, (x i).2))

/-- The rule, applied by every robot. -/
noncomputable def mvR (y : Cf k n) : Cf k n := fun i =>
  (moveBy G (y i).1 (act (G.deg (y i).1) (PP lab y (y i).1) (lab i, (y i).2)).2,
    (act (G.deg (y i).1) (PP lab y (y i).1) (lab i, (y i).2)).1)

/-- One round. -/
noncomputable def nx (x : Cf k n) : Cf k n := mvR G lab (nz lab x)

theorem PP_nz (x : Cf k n) (v : Fin n) :
    PP lab (nz lab x) v = (fun q => (q.1, nrm (PP lab x v) q)) '' PP lab x v := by
  ext p
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : (x i).1 = v := hi
    subst hi'
    exact ⟨_, ⟨i, rfl, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl, rfl⟩, rfl⟩
    exact ⟨i, rfl, rfl⟩

theorem nx_bdd {B : ℕ} (hl : ∀ i, lab i ≤ B) (hd : ∀ v, G.deg v ≤ B) {x : Cf k n}
    (hx : ∀ i, Bdd B (x i).2) (i : Fin k) : Bdd (B + 1) (nx G lab x i).2 := by
  refine act_bdd ?_ (hd _) ⟨i, rfl, rfl⟩
  rintro p ⟨i', -, rfl⟩
  refine ⟨hl i', ?_⟩
  show Bdd B (nrm _ _)
  unfold nrm
  split_ifs
  · exact hx i'
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _⟩

/-- When every robot is settled nothing changes. -/
theorem nx_settled {x : Cf k n} (hx : ∀ i, (x i).2.IsS) : nx G lab x = x := by
  have hz : nz lab x = x := by
    funext i
    refine Prod.ext rfl ?_
    show nrm _ _ = _
    unfold nrm
    rw [ite_eq_left (Or.inl ⟨_, ⟨i, rfl, rfl⟩, hx i⟩)]
  unfold nx
  rw [hz]
  funext i
  have hc : pick (ClkP (PP lab x (x i).1)) = none := by
    refine pick_none ?_
    rintro c ⟨l, r, t, m, mx, al, i', -, h⟩
    have h2 := congrArg Prod.snd h
    have h3 := hx i'
    rw [← h2] at h3
    exact St.not_isS_U h3
  obtain ⟨mk, r, g, hs⟩ := hx i
  unfold mvR
  rw [hs]
  simp only [act, hc]
  exact Prod.ext rfl hs.symm

/-- Robots on distinct nodes settle where they are. -/
theorem nx_injective {x : Cf k n} (hx : Function.Injective fun i => (x i).1) :
    (∀ i, (nx G lab x i).2.IsS) ∧ ∀ i, (nx G lab x i).1 = (x i).1 := by
  have hz : ∀ i, (nz lab x i).2.IsS := by
    intro i
    show (nrm _ _).IsS
    unfold nrm
    split_ifs with h
    · rcases h with ⟨q, ⟨i', hi', rfl⟩, hq⟩ | ⟨q, ⟨i', hi', rfl⟩, hq⟩
      · have : i' = i := hx hi'
        subst this; exact hq
      · have : i' = i := hx hi'
        subst this; exact absurd hq (lt_irrefl _)
    · exact ⟨_, _, _, rfl⟩
  have h2 : mvR G lab (nz lab x) = nz lab x := by
    funext i
    have hc : pick (ClkP (PP lab (nz lab x) (nz lab x i).1)) = none := by
      refine pick_none ?_
      rintro c ⟨l, r, t, m, mx, al, i', -, h⟩
      have h2 := congrArg Prod.snd h
      have h3 := hz i'
      rw [← h2] at h3
      exact St.not_isS_U h3
    obtain ⟨mk, r, g, hs⟩ := hz i
    unfold mvR
    rw [hs]
    simp only [act, hc]
    exact Prod.ext rfl hs.symm
  unfold nx
  rw [h2]
  exact ⟨hz, fun i => rfl⟩

end

/-! ## The program of the engine -/

/-- The labels and states on the node of a view. -/
def vset (V : DView) : Set (ℕ × St) :=
  {p | p = (V.label, dec V.own) ∨ ∃ q ∈ V.others, p = (q.1, dec q.2)}

/-- **The program.** -/
noncomputable def prog : DProgram where
  init := enc (.U 0 0 0 0 0 0 false)
  step V :=
    (enc (act V.outDeg ((fun q => (q.1, nrm (vset V) q)) '' vset V)
        (V.label, nrm (vset V) (V.label, dec V.own))).1,
      (act V.outDeg ((fun q => (q.1, nrm (vset V) q)) '' vset V)
        (V.label, nrm (vset V) (V.label, dec V.own))).2)

/-- The run on configurations. -/
noncomputable def tr (w : DInstance) : ℕ → Cf w.team w.n
  | 0 => fun i => (w.start i, .U 0 0 0 0 0 0 false)
  | t + 1 => nx w.G w.labels (tr w t)

theorem vset_view (hop : Bool) (w : DInstance) (x : Cf w.team w.n) (i : Fin w.team) :
    vset (view hop w (fun i => ((x i).1, enc (x i).2)) i) = PP w.labels x (x i).1 := by
  classical
  ext p
  simp only [vset, view, agentsAt, PP, Set.mem_ofPred_eq, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, Finset.mem_univ, true_and, dec_enc]
  constructor
  · rintro (rfl | ⟨q, ⟨i', ⟨h1, -⟩, rfl⟩, rfl⟩)
    · exact ⟨i, rfl, rfl⟩
    · exact ⟨i', h1, by simp only [dec_enc]⟩
  · rintro ⟨i', h1, rfl⟩
    by_cases hi : i' = i
    · subst hi; exact Or.inl rfl
    · exact Or.inr ⟨_, ⟨i', ⟨h1, fun h => hi (Option.some.inj h)⟩, rfl⟩, by simp only [dec_enc]⟩

/-- **The run of the engine is the run on configurations.** -/
theorem run_eq (hop : Bool) (w : DInstance) :
    ∀ t, run hop prog w t = fun i => ((tr w t i).1, enc (tr w t i).2)
  | 0 => rfl
  | t + 1 => by
    funext i
    show round hop prog w (run hop prog w t) i = _
    rw [run_eq hop w t]
    set V := view hop w (fun i => ((tr w t i).1, enc (tr w t i).2)) i with hV
    have h1 : vset V = PP w.labels (tr w t) (tr w t i).1 := vset_view hop w (tr w t) i
    have h2 : dec V.own = (tr w t i).2 := dec_enc _
    have h3 : prog.step V =
        (enc (act (w.G.deg (tr w t i).1) (PP w.labels (nz w.labels (tr w t)) (tr w t i).1)
            (w.labels i, (nz w.labels (tr w t) i).2)).1,
          (act (w.G.deg (tr w t i).1) (PP w.labels (nz w.labels (tr w t)) (tr w t i).1)
            (w.labels i, (nz w.labels (tr w t) i).2)).2) := by
      show (enc (act V.outDeg ((fun q => (q.1, nrm (vset V) q)) '' vset V)
          (V.label, nrm (vset V) (V.label, dec V.own))).1,
        (act V.outDeg ((fun q => (q.1, nrm (vset V) q)) '' vset V)
          (V.label, nrm (vset V) (V.label, dec V.own))).2) = _
      rw [h1, h2, ← PP_nz]
      rfl
    show (moveBy w.G (tr w t i).1 (prog.step V).2, (prog.step V).1) = _
    rw [h3]
    rfl

/-- The numbers stored in round `t`. -/
theorem bdd_tr (w : DInstance) {B : ℕ} (hl : ∀ i, w.labels i ≤ B) (hd : ∀ v, w.G.deg v ≤ B) :
    ∀ t i, Bdd (B + t) (tr w t i).2
  | 0, i => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | t + 1, i => nx_bdd w.G w.labels (fun i => (hl i).trans (by omega)) (fun v => (hd v).trans (by omega))
      (bdd_tr w hl hd t) i

/-- **From a round with the robots on distinct nodes on**, no robot moves, and after one more round no
register changes. -/
theorem tr_static (w : DInstance) {T : ℕ} (hT : Function.Injective fun i => (tr w T i).1) :
    (∀ s, tr w (T + 1 + s) = tr w (T + 1)) ∧ ∀ i, (tr w (T + 1) i).1 = (tr w T i).1 := by
  obtain ⟨h1, h2⟩ := nx_injective w.G w.labels hT
  refine ⟨fun s => ?_, h2⟩
  induction s with
  | zero => rfl
  | succ s ih =>
    show nx w.G w.labels (tr w (T + 1 + s)) = _
    rw [ih]
    exact nx_settled w.G w.labels h1

end MobilityMatters.Survey.Dispersion.DirectedTime

#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.run_eq
#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.tr_static
