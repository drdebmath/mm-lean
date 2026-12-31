module

public import MobilityMatters.Survey.Dispersion.DirectedDeficiency.Search
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Set.Image
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
# The stage program with registers of `O(k log (k + Δ_out))` bits (hub task #7365)

The program is OURS, not the algorithm of [Italiano2022Directed] §4.  Its frame is the stage program of
`DirectedTime/Program.lean` (hub task #7297); the search inside a stage is the one of `Search.lean`, and the
stages grow more slowly.  A settled robot stores a mark (the stage in which its node was claimed), the name of
the search that claimed it, and the register `NR`.  An unsettled robot stores a clock (stage `j`, round `τ`),
the name of its search, the memory `GR` of the group, and the greatest label met.  A robot without a settled
robot on its node settles if its label is the least one (`nrm`).  Then, with `N = 2 ^ (j / 2)`:

* round `0`: the settled robot of every node with unsettled robots becomes the root of a search;
* rounds `1 … N`: every group makes one step of its search, and stops at a node of another search;
* rounds `N + 1 … 4 N`: the robots follow the pointers, which do not change now; in the second `N` rounds
  they record the greatest settled label, in the last `N` rounds they stop at that robot.

| statement | Lean name | status |
|---|---|---|
| a code of lists: `L` numbers below `2 ^ e` need `(2 e + 1) L` bits | `code_inj`, `code_lt` | PROVED |
| the program, and its run as a map on configurations | `prog`, `run_eq` | PROVED |
| the numbers in the register of round `t` are at most `t` plus those of the instance | `bdd_tr` | PROVED |
| robots on distinct nodes stay for ever, with constant registers | `tr_static` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.DirectedDeficiency

open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedTime (pick pick_eq pick_none pick_spec)

/-! ## The states and the rule -/

/-- The state of a robot: settled (mark, name of the search, register of the node) or unsettled (clock,
name of the search, memory of the group, greatest label met, still searching). -/
inductive St where
  | S (mk r : ℕ) (g : NR) : St
  | U (j τ r : ℕ) (σ : GR) (mx : ℕ) (al : Bool) : St

/-- The state of a settled robot. -/
def St.IsS (s : St) : Prop := ∃ mk r g, s = St.S mk r g

theorem St.isS_or (s : St) : s.IsS ∨ ∃ j τ r σ mx al, s = St.U j τ r σ mx al := by
  cases s with
  | S mk r g => exact Or.inl ⟨mk, r, g, rfl⟩
  | U j τ r σ mx al => exact Or.inr ⟨j, τ, r, σ, mx, al, rfl⟩

theorem St.not_isS_U {j τ r : ℕ} {σ : GR} {mx : ℕ} {al : Bool} : ¬ (St.U j τ r σ mx al).IsS := by
  rintro ⟨_, _, _, h⟩; cases h

/-- The length of each of the four parts of stage `j`. -/
def NN (j : ℕ) : ℕ := 2 ^ (j / 2)

theorem NN_pos (j : ℕ) : 0 < NN j := Nat.pow_pos (by norm_num)

/-- The clock. -/
def tick (j τ : ℕ) : ℕ × ℕ := if τ < 4 * NN j then (j, τ + 1) else (j + 1, 0)

open Classical in
/-- **Settling**: on a node without a settled robot the least label settles (mark `0`: not claimed). -/
noncomputable def nrm (P : Set (ℕ × St)) (p : ℕ × St) : St :=
  if (∃ q ∈ P, q.2.IsS) ∨ ∃ q ∈ P, q.1 < p.1 then p.2 else .S 0 0 NR.root

/-- `x` is the label, mark, name and register of the settled robot. -/
def ResP (P : Set (ℕ × St)) (x : ℕ × ℕ × ℕ × NR) : Prop := (x.1, St.S x.2.1 x.2.2.1 x.2.2.2) ∈ P

/-- `c` is the clock of an unsettled robot. -/
def ClkP (P : Set (ℕ × St)) (c : ℕ × ℕ) : Prop :=
  ∃ l r σ mx al, (l, St.U c.1 c.2 r σ mx al) ∈ P

/-- `a` is the name and the memory of a group that still searches. -/
def AlP (P : Set (ℕ × St)) (a : ℕ × GR) : Prop :=
  ∃ l j τ mx, (l, St.U j τ a.1 a.2 mx true) ∈ P

/-- `a` is the group that acts: the group of the search that claimed the node, or on a node not claimed in
this stage the group of the least name. -/
def Mv (mk j r : ℕ) (P : Set (ℕ × St)) (a : ℕ × GR) : Prop :=
  AlP P a ∧ (mk = j + 1 → a.1 = r) ∧ (mk ≠ j + 1 → ∀ b, AlP P b → a.1 ≤ b.1)

/-- The rule of the settled robot with label `l`, when the clock of its node is `(j, τ)`. -/
noncomputable def actS (d : ℕ) (P : Set (ℕ × St)) (l j τ mk r : ℕ) (g : NR) : St :=
  if τ = 0 then .S (j + 1) l NR.root
  else if τ ≤ NN j then
    match pick (Mv mk j r P) with
    | none => .S mk r g
    | some a => if mk = j + 1 then .S mk r (gst d g a.2).1 else .S (j + 1) a.1 (clm a.2).1
  else .S mk r g

open Classical in
/-- The rule of an unsettled robot; the settled robot of its node is `(l₀, mk, r₀, g)`. -/
noncomputable def actU (d : ℕ) (P : Set (ℕ × St)) (j τ r : ℕ) (σ : GR) (mx : ℕ) (al : Bool)
    (l₀ mk r₀ : ℕ) (g : NR) : St × Option ℕ :=
  if τ = 0 then (.U j 1 l₀ GR.root 0 true, none)
  else if τ ≤ NN j then
    if al = true ∧ pick (Mv mk j r₀ P) = some (r, σ) then
      if mk = j + 1 then (.U j (τ + 1) r (gst d g σ).2.1 mx true, (gst d g σ).2.2)
      else (.U j (τ + 1) r (clm σ).2 mx true, none)
    else (.U j (τ + 1) r GR.root mx false, none)
  else
    (.U (tick j τ).1 (tick j τ).2 r GR.root
        (if τ ≤ 2 * NN j then 0 else if τ ≤ 3 * NN j then max mx l₀ else mx) al,
      if mk = j + 1 ∧ ¬ (3 * NN j < τ ∧ l₀ = mx) then some g.nxt else none)

/-- **The rule**: `P` is the set of labels and states on the node, `p` the robot itself. -/
noncomputable def act (d : ℕ) (P : Set (ℕ × St)) (p : ℕ × St) : St × Option ℕ :=
  match p.2 with
  | .S mk r g =>
    (match pick (ClkP P) with
      | none => .S mk r g
      | some c => actS d P p.1 c.1 c.2 mk r g, none)
  | .U j τ r σ mx al =>
    match pick (ResP P) with
    | none => (.U j τ r σ mx al, none)
    | some x => actU d P j τ r σ mx al x.1 x.2.1 x.2.2.1 x.2.2.2

/-! ## A code of lists of numbers in one number -/

/-- The code of a list: the size of the first number in unary, the number, and the code of the rest. -/
def code : List ℕ → ℕ
  | [] => 0
  | x :: l => 2 ^ Nat.size x * (2 * (x + 2 ^ Nat.size x * code l) + 1)

theorem two_pow_odd : ∀ (a b x y : ℕ), 2 ^ a * (2 * x + 1) = 2 ^ b * (2 * y + 1) → a = b ∧ x = y
  | 0, 0, x, y, h => ⟨rfl, by simp only [pow_zero, Nat.one_mul] at h; omega⟩
  | 0, b + 1, x, y, h => by
    have e : 2 ^ (b + 1) * (2 * y + 1) = 2 * (2 ^ b * (2 * y + 1)) := by ring
    rw [e, pow_zero, Nat.one_mul] at h
    omega
  | a + 1, 0, x, y, h => by
    have e : 2 ^ (a + 1) * (2 * x + 1) = 2 * (2 ^ a * (2 * x + 1)) := by ring
    rw [e, pow_zero, Nat.one_mul] at h
    omega
  | a + 1, b + 1, x, y, h => by
    have e : 2 ^ (b + 1) * (2 * y + 1) = 2 * (2 ^ b * (2 * y + 1)) := by ring
    have e' : 2 ^ (a + 1) * (2 * x + 1) = 2 * (2 ^ a * (2 * x + 1)) := by ring
    rw [e, e'] at h
    obtain ⟨h1, h2⟩ := two_pow_odd a b x y (by omega)
    exact ⟨by omega, h2⟩

theorem code_inj : ∀ l l' : List ℕ, code l = code l' → l = l'
  | [], [], _ => rfl
  | [], x :: l, h => by
    have h1 : 0 < code (x :: l) := Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.succ_pos _)
    rw [← h] at h1
    exact absurd h1 (lt_irrefl _)
  | x :: l, [], h => by
    have h1 : 0 < code (x :: l) := Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.succ_pos _)
    rw [h] at h1
    exact absurd h1 (lt_irrefl _)
  | x :: l, x' :: l', h => by
    obtain ⟨h1, h2⟩ := two_pow_odd _ _ _ _ h
    have hx : x < 2 ^ Nat.size x := Nat.lt_size_self x
    have hx' : x' < 2 ^ Nat.size x' := Nat.lt_size_self x'
    rw [← h1] at h2 hx'
    have h3 : x = x' := by
      have e := congrArg (fun z => z % 2 ^ Nat.size x) h2
      simp only [Nat.add_mul_mod_self_left] at e
      rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at e
    subst h3
    have h4 : code l = code l' :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := Nat.size x) (by norm_num : 0 < 2)) (by omega)
    rw [code_inj l l' h4]

/-- **The size of the code.** -/
theorem code_lt {e : ℕ} : ∀ l : List ℕ, (∀ x ∈ l, x < 2 ^ e) → code l < 2 ^ ((2 * e + 1) * l.length)
  | [], _ => by simp [code]
  | x :: l, h => by
    have ih := code_lt l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hs : Nat.size x ≤ e := Nat.size_le.2 (h x List.mem_cons_self)
    have hx : x < 2 ^ Nat.size x := Nat.lt_size_self x
    set s := Nat.size x with hsdef
    set L := (2 * e + 1) * l.length with hL
    have h1 : x + 2 ^ s * code l + 1 ≤ 2 ^ s * 2 ^ L := by
      have h2 : 2 ^ s * (code l + 1) ≤ 2 ^ s * 2 ^ L := Nat.mul_le_mul_left _ ih
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    have h3 : 2 * (x + 2 ^ s * code l) + 1 < 2 * (2 ^ s * 2 ^ L) := by omega
    have h4 : code (x :: l) < 2 ^ s * (2 * (2 ^ s * 2 ^ L)) :=
      Nat.mul_lt_mul_of_pos_left h3 (Nat.pow_pos (by norm_num))
    have h5 : 2 ^ s * (2 * (2 ^ s * 2 ^ L)) = 2 ^ (2 * s + 1 + L) := by ring
    rw [h5] at h4
    refine lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [List.length_cons, Nat.mul_add, Nat.mul_one, ← hL]
    omega

/-- The numbers of a list of arcs. -/
def arcsL : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | e :: E => e.1 :: e.2.1 :: e.2.2 :: arcsL E

theorem arcsL_length : ∀ E, (arcsL E).length = 3 * E.length
  | [] => rfl
  | e :: E => by simp only [arcsL, List.length_cons, arcsL_length E]; omega

theorem arcsL_inj : ∀ E E', arcsL E = arcsL E' → E = E'
  | [], [], _ => rfl
  | [], e :: E, h => by simp [arcsL] at h
  | e :: E, [], h => by simp [arcsL] at h
  | (a, b, c) :: E, (a', b', c') :: E', h => by
    simp only [arcsL, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    rw [arcsL_inj E E' h]

theorem mem_arcsL {x : ℕ} : ∀ {E}, x ∈ arcsL E → ∃ e ∈ E, x = e.1 ∨ x = e.2.1 ∨ x = e.2.2
  | [], h => by simp [arcsL] at h
  | e :: E, h => by
    simp only [arcsL, List.mem_cons] at h
    rcases h with h | h | h | h
    · exact ⟨e, List.mem_cons_self, Or.inl h⟩
    · exact ⟨e, List.mem_cons_self, Or.inr (Or.inl h)⟩
    · exact ⟨e, List.mem_cons_self, Or.inr (Or.inr h)⟩
    · obtain ⟨e', h1, h2⟩ := mem_arcsL h
      exact ⟨e', List.mem_cons_of_mem _ h1, h2⟩

/-- The numbers of a state. -/
def flt : St → List ℕ
  | .S mk r g => [0, mk, r, g.num, g.cur, g.nxt]
  | .U j τ r σ mx al => 1 :: j :: τ :: r :: mx :: (if al = true then 1 else 0) :: σ.c :: σ.pa :: σ.pp ::
      σ.E.length :: (arcsL σ.E ++ σ.O)

theorem flt_inj {s s' : St} (h : flt s = flt s') : s = s' := by
  cases s with
  | S mk r g =>
    cases s' with
    | S mk' r' g' =>
      obtain ⟨a, b, c⟩ := g
      obtain ⟨a', b', c'⟩ := g'
      simp only [flt, List.cons.injEq] at h
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl, -⟩ := h
      rfl
    | U j' τ' r' σ' mx' al' =>
      simp only [flt, List.cons.injEq] at h
      exact absurd h.1 (by norm_num)
  | U j τ r σ mx al =>
    cases s' with
    | S mk' r' g' =>
      simp only [flt, List.cons.injEq] at h
      exact absurd h.1 (by norm_num)
    | U j' τ' r' σ' mx' al' =>
      obtain ⟨c, E, O, pa, pp⟩ := σ
      obtain ⟨c', E', O', pa', pp'⟩ := σ'
      simp only [flt, List.cons.injEq] at h
      obtain ⟨-, rfl, rfl, rfl, rfl, hal, rfl, rfl, rfl, hE, h⟩ := h
      obtain ⟨h1, rfl⟩ := List.append_inj h (by rw [arcsL_length, arcsL_length, hE])
      have h2 := arcsL_inj _ _ h1
      subst h2
      have h3 : al = al' := by cases al <;> cases al' <;> simp_all
      rw [h3]

/-- The register of a state. -/
def enc (s : St) : ℕ := code (flt s)

theorem enc_inj : Function.Injective enc := fun _ _ h => flt_inj (code_inj _ _ h)

instance : Nonempty St := ⟨.S 0 0 NR.root⟩

/-- The state of a register. -/
noncomputable def dec : ℕ → St := Function.invFun enc

theorem dec_enc (s : St) : dec (enc s) = s := Function.leftInverse_invFun enc_inj s

/-! ## The numbers stay small -/

/-- The numbers of a node register. -/
def NB (B : ℕ) (g : NR) : Prop := g.num ≤ B ∧ g.cur ≤ B ∧ g.nxt ≤ B

/-- The numbers of the memory of a group. -/
def GB (B : ℕ) (σ : GR) : Prop := σ.c ≤ B ∧ σ.pa ≤ B ∧ σ.pp ≤ B ∧ σ.E.length ≤ B ∧
  (∀ e ∈ σ.E, e.1 ≤ B ∧ e.2.1 ≤ B ∧ e.2.2 ≤ B) ∧ ∀ b ∈ σ.O, b ≤ B

/-- Every number stored in the state is at most `B`. -/
def Bdd (B : ℕ) : St → Prop
  | .S mk r g => mk ≤ B ∧ r ≤ B ∧ NB B g
  | .U j τ r σ mx _ => j ≤ B ∧ τ ≤ B ∧ r ≤ B ∧ mx ≤ B ∧ GB B σ

/-- The lists of the state are short. -/
def Sh (L : ℕ) : St → Prop
  | .S _ _ _ => True
  | .U _ _ _ σ _ _ => σ.E.length ≤ 2 * L ∧ σ.O.length ≤ L

/-- **The register of a state with small numbers and short lists.** -/
theorem enc_lt {B e L : ℕ} (hB1 : 1 ≤ B) (hB : B < 2 ^ e) {s : St} (h : Bdd B s) (hL : Sh L s) :
    enc s < 2 ^ ((2 * e + 1) * (7 * L + 10)) := by
  have h1 : ∀ x ∈ flt s, x < 2 ^ e := by
    intro x hx
    refine lt_of_le_of_lt ?_ hB
    cases s with
    | S mk r g =>
      obtain ⟨a1, a2, a3, a4, a5⟩ := h
      simp only [flt, List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    | U j τ r σ mx al =>
      obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, b6⟩ := h
      simp only [flt, List.mem_cons, List.mem_append] at hx
      rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
      · omega
      · omega
      · omega
      · omega
      · omega
      · split_ifs at hx <;> omega
      · omega
      · omega
      · omega
      · omega
      · obtain ⟨e', h1, h2⟩ := mem_arcsL hx
        have := b5 e' h1
        omega
      · exact b6 x hx
  have h2 : (flt s).length ≤ 7 * L + 10 := by
    cases s with
    | S mk r g => simp only [flt, List.length_cons, List.length_nil]; omega
    | U j τ r σ mx al =>
      obtain ⟨c1, c2⟩ := hL
      simp only [flt, List.length_cons, List.length_append, arcsL_length]
      omega
  exact lt_of_lt_of_le (code_lt _ h1) (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h2))

theorem NB.mono {B C : ℕ} (hBC : B ≤ C) {g : NR} (h : NB B g) : NB C g :=
  ⟨h.1.trans hBC, h.2.1.trans hBC, h.2.2.trans hBC⟩

theorem GB.mono {B C : ℕ} (hBC : B ≤ C) {σ : GR} (h : GB B σ) : GB C σ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h
  exact ⟨b1.trans hBC, b2.trans hBC, b3.trans hBC, b4.trans hBC,
    fun e he => ⟨(b5 e he).1.trans hBC, (b5 e he).2.1.trans hBC, (b5 e he).2.2.trans hBC⟩,
    fun b hb => (b6 b hb).trans hBC⟩

theorem Bdd.mono {B C : ℕ} (hBC : B ≤ C) {s : St} (h : Bdd B s) : Bdd C s := by
  cases s with
  | S mk r g =>
    obtain ⟨a1, a2, a3⟩ := h
    exact ⟨a1.trans hBC, a2.trans hBC, NB.mono hBC a3⟩
  | U j τ r σ mx al =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := h
    exact ⟨a1.trans hBC, a2.trans hBC, a3.trans hBC, a4.trans hBC, GB.mono hBC a5⟩

theorem root_NB (B : ℕ) : NB B NR.root := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem root_GB {B : ℕ} (hB : 1 ≤ B) : GB B GR.root := by
  refine ⟨hB, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun e he => ?_, fun b hb => ?_⟩
  · exact absurd he (List.not_mem_nil)
  · have h : b = 0 := by simpa [GR.root] using hb
    omega

theorem inc_GB {B b : ℕ} {σ : GR} (h : GB B σ) (hb : b ≤ B) : (σ.inc b).length ≤ B + 1 ∧
    ∀ e ∈ σ.inc b, e.1 ≤ B ∧ e.2.1 ≤ B ∧ e.2.2 ≤ B := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h
  unfold GR.inc
  split_ifs
  · exact ⟨by omega, b5⟩
  · refine ⟨by rw [List.length_cons]; omega, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨b2, b3, hb⟩
    · exact b5 e he

theorem gst_bdd {B d : ℕ} {g : NR} {σ : GR} (hg : NB B g) (hd : d ≤ B) (hσ : GB B σ) :
    NB B (gst d g σ).1 ∧ GB (B + 1) (gst d g σ).2.1 := by
  obtain ⟨i1, i2⟩ := inc_GB hσ hg.1
  have i3 : ∀ e ∈ σ.inc g.num, e.1 ≤ B + 1 ∧ e.2.1 ≤ B + 1 ∧ e.2.2 ≤ B + 1 := fun e he => by
    have := i2 e he; omega
  obtain ⟨g1, g2, g3⟩ := hg
  have hσ' := hσ
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hσ
  by_cases hlt : g.cur < d
  · have h1 : gst d g σ = _ := ite_eq_left hlt
    rw [h1]
    refine ⟨⟨g1, (Nat.succ_le_of_lt hlt).trans hd, g2⟩, ⟨by show σ.c ≤ _; omega, by show g.num ≤ _; omega,
      by show g.cur ≤ _; omega, i1, i3, fun b hb => ?_⟩⟩
    have hb' : b ∈ if g.cur + 1 = d then σ.O.filter (fun b => b ≠ g.num) else σ.O := hb
    split_ifs at hb'
    · have := b6 b (List.mem_filter.1 hb').1; omega
    · have := b6 b hb'; omega
  · unfold gst
    rw [ite_eq_right hlt]
    cases hq : pick (Hop (σ.inc g.num) σ.O g.num) with
    | none => exact ⟨⟨g1, g2, g3⟩, GB.mono (Nat.le_succ _) hσ'⟩
    | some p =>
      obtain ⟨m, b, hp, -⟩ := pick_spec hq
      have hp' : p ≤ B := (i2 _ hp).2.1
      exact ⟨⟨g1, g2, hp'⟩, ⟨by show σ.c ≤ _; omega, by show g.num ≤ _; omega, by show p ≤ _; omega, i1, i3,
        fun b hb => by have := b6 b hb; omega⟩⟩

theorem clm_bdd {B : ℕ} {σ : GR} (hσ : GB B σ) : NB B (clm σ).1 ∧ GB (B + 1) (clm σ).2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hσ
  refine ⟨⟨b1, Nat.zero_le _, Nat.zero_le _⟩, ⟨Nat.succ_le_succ b1, by show σ.c ≤ _; omega, Nat.zero_le _,
    Nat.succ_le_succ b4, fun e he => ?_, fun b hb => ?_⟩⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨by show σ.pa ≤ _; omega, by show σ.pp ≤ _; omega, by show σ.c ≤ _; omega⟩
    · have := b5 e he; omega
  · rcases List.mem_cons.1 hb with rfl | hb
    · omega
    · have := b6 b hb; omega

theorem act_bdd {B d : ℕ} {P : Set (ℕ × St)} (hP : ∀ p ∈ P, p.1 ≤ B ∧ Bdd B p.2) (hd : d ≤ B)
    {p : ℕ × St} (hp : p ∈ P) : Bdd (B + 1) (act d P p).1 := by
  obtain ⟨hl, hs⟩ := hP p hp
  obtain ⟨l, s⟩ := p
  have hr0 : GB (B + 1) GR.root := root_GB (by omega)
  have hal : ∀ {a : ℕ × GR}, AlP P a → a.1 ≤ B ∧ GB B a.2 := by
    rintro a ⟨l', j, τ, mx, h⟩
    obtain ⟨-, -, -, h1, -, h2⟩ := hP _ h
    exact ⟨h1, h2⟩
  cases s with
  | S mk r g =>
    have hs' : Bdd (B + 1) (St.S mk r g) := hs.mono (by omega)
    obtain ⟨a1, a2, hg⟩ := hs
    simp only [act]
    cases hc : pick (ClkP P) with
    | none => exact hs'
    | some c =>
      obtain ⟨l', r', σ', mx', al', h'⟩ := pick_spec hc
      obtain ⟨-, c1, c2, -⟩ := hP _ h'
      have hl' : l ≤ B := hl
      have c1' : c.1 ≤ B := c1
      cases hq : pick (Mv mk c.1 r P) with
      | none =>
        simp only [actS, hq]
        split_ifs with h1 h2
        · exact ⟨by omega, by omega, root_NB _⟩
        · exact hs'
        · exact hs'
      | some a =>
        obtain ⟨b1, b2⟩ := hal (pick_spec hq).1
        simp only [actS, hq]
        split_ifs with h1 h2 h3
        · exact ⟨by omega, by omega, root_NB _⟩
        · exact ⟨by omega, by omega, NB.mono (Nat.le_succ _) (gst_bdd (d := d) hg hd b2).1⟩
        · exact ⟨by omega, by omega, NB.mono (Nat.le_succ _) (clm_bdd b2).1⟩
        · exact hs'
  | U j τ r σ mx al =>
    have hs' : Bdd (B + 1) (St.U j τ r σ mx al) := hs.mono (by omega)
    obtain ⟨a1, a2, a3, a4, a5⟩ := hs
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
      · exact ⟨by omega, by omega, by omega, by omega, hr0⟩
      · exact ⟨by omega, by omega, by omega, by omega, (gst_bdd (d := d) hg hd a5).2⟩
      · exact ⟨by omega, by omega, by omega, by omega, (clm_bdd a5).2⟩
      · exact ⟨by omega, by omega, by omega, by omega, hr0⟩
      all_goals
        have ht : (tick j τ).1 ≤ B + 1 ∧ (tick j τ).2 ≤ B + 1 := by
          unfold tick
          split_ifs
          · exact ⟨by omega, Nat.succ_le_succ a2⟩
          · exact ⟨Nat.succ_le_succ a1, Nat.zero_le _⟩
        exact ⟨ht.1, ht.2, by omega, by omega, hr0⟩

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
  · exact ⟨Nat.zero_le _, Nat.zero_le _, root_NB _⟩

/-- When every robot is settled nothing changes. -/
theorem mvR_all_settled {y : Cf k n} (hy : ∀ i, (y i).2.IsS) : mvR G lab y = y := by
  funext i
  have hc : pick (ClkP (PP lab y (y i).1)) = none := by
    refine pick_none ?_
    rintro c ⟨l, r, σ, mx, al, i', -, h⟩
    have h2 := congrArg Prod.snd h
    have h3 := hy i'
    rw [← h2] at h3
    exact St.not_isS_U h3
  obtain ⟨mk, r, g, hs⟩ := hy i
  unfold mvR
  rw [hs]
  simp only [act, hc]
  exact Prod.ext rfl hs.symm

theorem nx_settled {x : Cf k n} (hx : ∀ i, (x i).2.IsS) : nx G lab x = x := by
  have hz : nz lab x = x := by
    funext i
    refine Prod.ext rfl ?_
    show nrm _ _ = _
    unfold nrm
    rw [ite_eq_left (Or.inl ⟨_, ⟨i, rfl, rfl⟩, hx i⟩)]
  unfold nx
  rw [hz]
  exact mvR_all_settled G lab hx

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
  unfold nx
  rw [mvR_all_settled G lab hz]
  exact ⟨hz, fun i => rfl⟩

end

/-! ## The program of the engine -/

/-- The labels and states on the node of a view. -/
def vset (V : DView) : Set (ℕ × St) :=
  {p | p = (V.label, dec V.own) ∨ ∃ q ∈ V.others, p = (q.1, dec q.2)}

/-- The state of a robot at the start. -/
def St.start : St := .U 0 0 0 GR.root 0 false

/-- **The program.** -/
noncomputable def prog : DProgram where
  init := enc St.start
  step V :=
    (enc (act V.outDeg ((fun q => (q.1, nrm (vset V) q)) '' vset V)
        (V.label, nrm (vset V) (V.label, dec V.own))).1,
      (act V.outDeg ((fun q => (q.1, nrm (vset V) q)) '' vset V)
        (V.label, nrm (vset V) (V.label, dec V.own))).2)

/-- The run on configurations. -/
noncomputable def tr (w : DInstance) : ℕ → Cf w.team w.n
  | 0 => fun i => (w.start i, St.start)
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
theorem bdd_tr (w : DInstance) {B : ℕ} (hB : 1 ≤ B) (hl : ∀ i, w.labels i ≤ B) (hd : ∀ v, w.G.deg v ≤ B) :
    ∀ t i, Bdd (B + t) (tr w t i).2
  | 0, i => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, root_GB hB⟩
  | t + 1, i => nx_bdd w.G w.labels (fun i => (hl i).trans (by omega)) (fun v => (hd v).trans (by omega))
      (bdd_tr w hB hl hd t) i

/-- **From a round with the robots on distinct nodes on**, no robot moves, and after one more round no
register changes. -/
theorem tr_static (w : DInstance) {T : ℕ} (hT : Function.Injective fun i => (tr w T i).1) :
    (∀ s, tr w (T + 1 + s) = tr w (T + 1)) ∧ (∀ i, (tr w (T + 1) i).2.IsS) ∧
      ∀ i, (tr w (T + 1) i).1 = (tr w T i).1 := by
  obtain ⟨h1, h2⟩ := nx_injective w.G w.labels hT
  refine ⟨fun s => ?_, h1, h2⟩
  induction s with
  | zero => rfl
  | succ s ih =>
    show nx w.G w.labels (tr w (T + 1 + s)) = _
    rw [ih]
    exact nx_settled w.G w.labels h1

end MobilityMatters.Survey.Dispersion.DirectedDeficiency

#print axioms MobilityMatters.Survey.Dispersion.DirectedDeficiency.run_eq
#print axioms MobilityMatters.Survey.Dispersion.DirectedDeficiency.tr_static
