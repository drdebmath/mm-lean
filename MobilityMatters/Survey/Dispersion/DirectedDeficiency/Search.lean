module

public import MobilityMatters.Survey.Dispersion.DirectedDeficiency.Basic
public import MobilityMatters.Survey.Dispersion.DirectedTime.Program
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# One search whose time is bounded by the deficiency (hub task #7365)

The one-search layer of the program of `DirectedDeficiency.lean`.  The program is OURS.  Like the algorithm of
[Italiano2022Directed] §4 (Kwek's exploration) it takes unused arcs as long as there is one at the node of the
group, and else walks along used arcs to a node with an unused arc.

The claimed nodes are numbered in the order of the claims.  The group carries a list `E` of used arcs
(number, port, number).  The arc by which it arrives is added only if `E` does not already lead from its tail
to its head; so `E` leads wherever the used arcs lead, and has at most two arcs per claimed node (`Inv.len`).

A *trail* is a walk along unused arcs between two relocations.  The number `T` of trails is bounded by a
potential: `β v` is the number of trails that ended at `v` minus the number that started there, and `w v`
the number of exhausted nodes when `v` was exhausted (`Core`).

| statement | Lean name | status |
|---|---|---|
| the invariant holds at the root and is kept by every step | `inv_init`, `inv_step` | PROVED |
| the search stops only when every node is claimed | `all_claimed_of_stuck` | PROVED |
| the potential is kept by every step | `good_init`, `good_step` | PROVED |
| `a ≤ Σ_C deg + c + (φ_C + 2) c²` steps with `c` claimed nodes, `φ_C` the excess of in-arcs in `C` | `steps_le` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.DirectedDeficiency

open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedTime (hd hd_port pick pick_spec)

/-! ## Lists of arcs -/

/-- `E` leads from `a` to `b`. -/
abbrev Rch (E : List (ℕ × ℕ × ℕ)) (a b : ℕ) : Prop :=
  Relation.ReflTransGen (fun x y => ∃ p, (x, p, y) ∈ E) a b

/-- `E` leads in `m` arcs from `a` to an element of `O`. -/
inductive Wlk (E : List (ℕ × ℕ × ℕ)) (O : List ℕ) : ℕ → ℕ → Prop
  | base (a : ℕ) : a ∈ O → Wlk E O 0 a
  | step (m a p b : ℕ) : (a, p, b) ∈ E → Wlk E O m b → Wlk E O (m + 1) a

theorem rch_mono {E E' : List (ℕ × ℕ × ℕ)} (h : ∀ x ∈ E, x ∈ E') {a b : ℕ} (hr : Rch E a b) :
    Rch E' a b := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih =>
    obtain ⟨p, hp⟩ := h2
    exact Relation.ReflTransGen.tail ih ⟨p, h _ hp⟩

theorem wlk_mono {E E' : List (ℕ × ℕ × ℕ)} {O : List ℕ} (h : ∀ x ∈ E, x ∈ E') {m a : ℕ}
    (hr : Wlk E O m a) : Wlk E' O m a := by
  induction hr with
  | base a ha => exact Wlk.base a ha
  | step m a p b hp _ ih => exact Wlk.step m a p b (h _ hp) ih

theorem wlk_of_rch {E : List (ℕ × ℕ × ℕ)} {O : List ℕ} {a b : ℕ} (hr : Rch E a b) (hb : b ∈ O) :
    ∃ m, Wlk E O m a := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, Wlk.base _ hb⟩
  | head h1 _ ih =>
    obtain ⟨p, hp⟩ := h1
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, Wlk.step _ _ _ _ hp hm⟩

theorem rch_cons {E : List (ℕ × ℕ × ℕ)} {a₀ p₀ b₀ x z : ℕ} :
    Rch ((a₀, p₀, b₀) :: E) x z ↔ Rch E x z ∨ (Rch E x a₀ ∧ Rch E b₀ z) := by
  have hsub : ∀ e ∈ E, e ∈ (a₀, p₀, b₀) :: E := fun e he => List.mem_cons_of_mem _ he
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail m b _ h2 ih =>
      obtain ⟨p, hp⟩ := h2
      rcases List.mem_cons.1 hp with he | he
      · have e1 : m = a₀ := congrArg (fun t => t.1) he
        have e3 : b = b₀ := congrArg (fun t => t.2.2) he
        rw [e3]
        rw [e1] at ih
        exact Or.inr ⟨ih.elim id fun h => h.1, Relation.ReflTransGen.refl⟩
      · rcases ih with h | ⟨h1, h2⟩
        · exact Or.inl (Relation.ReflTransGen.tail h ⟨p, he⟩)
        · exact Or.inr ⟨h1, Relation.ReflTransGen.tail h2 ⟨p, he⟩⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact rch_mono hsub h
    · exact (Relation.ReflTransGen.tail (rch_mono hsub h1) ⟨p₀, List.mem_cons_self⟩).trans
        (rch_mono hsub h2)

/-- A shortest walk visits different numbers. -/
theorem wlk_short {E : List (ℕ × ℕ × ℕ)} {O : List ℕ} {c m a : ℕ} (h : Wlk E O m a)
    (hE : ∀ x p b, (x, p, b) ∈ E → x < c) (hO : ∀ b ∈ O, b < c) : ∃ m' ≤ c, Wlk E O m' a := by
  classical
  have hex : ∃ m, Wlk E O m a := ⟨m, h⟩
  let L : ℕ → ℕ → Prop := fun i b => Wlk E O i b ∧ ∀ i', Wlk E O i' b → i ≤ i'
  have key : ∀ d i, i + d = Nat.find hex → ∃ b, L i b := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hi' : i = Nat.find hex := hi
      exact ⟨a, by rw [hi']; exact Nat.find_spec hex, fun i' h' => by rw [hi']; exact Nat.find_min' hex h'⟩
    | succ d ih =>
      intro i hi
      obtain ⟨b, h1, h2⟩ := ih (i + 1) (by omega)
      cases h1 with
      | step _ _ p b' hp hw =>
        exact ⟨b', hw, fun i' h' => by have := h2 _ (Wlk.step _ _ _ _ hp h'); omega⟩
  have hlt : ∀ i b, L i b → b < c := by
    rintro i b ⟨h1, -⟩
    cases h1 with
    | base _ hb => exact hO _ hb
    | step _ _ p b' hp _ => exact hE _ _ _ hp
  have key' : ∀ i, ∃ b, i ≤ Nat.find hex → L i b := fun i => by
    by_cases hi : i ≤ Nat.find hex
    · obtain ⟨b, hb⟩ := key (Nat.find hex - i) i (by omega)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using key'
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range (Nat.find hex + 1))
    (t := Finset.range c) f
    (fun i hi => by
      have hi' : i < Nat.find hex + 1 := by simpa using hi
      simpa using hlt i _ (hf i (by omega)))
    (fun i hi i' hi' he => by
      have h1 : i < Nat.find hex + 1 := by simpa using hi
      have h2 : i' < Nat.find hex + 1 := by simpa using hi'
      have h3 := hf i (by omega)
      have h4 := hf i' (by omega)
      have he' : f i = f i' := he
      rw [← he'] at h4
      exact le_antisymm (h3.2 _ h4.1) (h4.2 _ h3.1))
  rw [Finset.card_range, Finset.card_range] at hcard
  exact ⟨Nat.find hex, by omega, Nat.find_spec hex⟩

/-! ## The number of classes of numbers with the same reach -/

open Classical in
/-- The numbers below `c` to which `E` leads from `a`. -/
noncomputable def rs (E : List (ℕ × ℕ × ℕ)) (c a : ℕ) : Finset ℕ := (Finset.range c).filter fun b => Rch E a b

/-- The number of different sets `rs E c a`. -/
noncomputable def cls (E : List (ℕ × ℕ × ℕ)) (c : ℕ) : ℕ := ((Finset.range c).image (rs E c)).card

theorem mem_rs {E : List (ℕ × ℕ × ℕ)} {c a b : ℕ} : b ∈ rs E c a ↔ b < c ∧ Rch E a b := by
  simp [rs]

/-- An arc from the end of the walk back to an old number joins two classes. -/
theorem cls_arr {E : List (ℕ × ℕ × ℕ)} {c a₀ p b₀ : ℕ} (hall : ∀ a < c, Rch E a a₀) (ha : a₀ < c)
    (hb : b₀ < c) (hn : ¬ Rch E a₀ b₀) : cls ((a₀, p, b₀) :: E) c + 1 ≤ cls E c := by
  have hf : ∀ a ∈ Finset.range c, rs ((a₀, p, b₀) :: E) c a = rs E c a ∪ rs E c b₀ := by
    intro a ha'
    ext b
    rw [Finset.mem_union, mem_rs, mem_rs, mem_rs, rch_cons]
    have := hall a (Finset.mem_range.1 ha')
    tauto
  have h1 : (Finset.range c).image (rs ((a₀, p, b₀) :: E) c) =
      ((Finset.range c).image (rs E c)).image fun X => X ∪ rs E c b₀ := by
    rw [Finset.image_image]
    exact Finset.image_congr fun a ha' => hf a (by simpa using ha')
  unfold cls
  rw [h1]
  refine Nat.succ_le_of_lt (lt_of_le_of_ne Finset.card_image_le fun he => hn ?_)
  have hinj := Finset.card_image_iff.1 he
  have h2 : rs E c a₀ = rs E c b₀ := by
    refine hinj (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb))) ?_
    show rs E c a₀ ∪ rs E c b₀ = rs E c b₀ ∪ rs E c b₀
    rw [Finset.union_self]
    refine Finset.union_eq_right.2 fun z hz => ?_
    rw [mem_rs] at hz ⊢
    exact ⟨hz.1, (hall b₀ hb).trans hz.2⟩
  have h3 : b₀ ∈ rs E c b₀ := mem_rs.2 ⟨hb, Relation.ReflTransGen.refl⟩
  rw [← h2] at h3
  exact (mem_rs.1 h3).2

/-- An arc to a new number adds at most one class. -/
theorem cls_new {E : List (ℕ × ℕ × ℕ)} {c a₀ p : ℕ} (hall : ∀ a < c, Rch E a a₀)
    (hE : ∀ x p b, (x, p, b) ∈ E → x < c) : cls ((a₀, p, c) :: E) (c + 1) ≤ cls E c + 1 := by
  have hc : ∀ b, Rch E c b → b = c := by
    intro b h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨x, ⟨q, hq⟩, -⟩
    · exact h.symm
    · exact absurd (hE _ _ _ hq) (lt_irrefl _)
  have hf : ∀ a ∈ Finset.range c, rs ((a₀, p, c) :: E) (c + 1) a = insert c (rs E c a) := by
    intro a ha'
    ext b
    rw [Finset.mem_insert, mem_rs, mem_rs, rch_cons]
    constructor
    · rintro ⟨h1, h2 | ⟨-, h2⟩⟩
      · by_cases hbc : b = c
        · exact Or.inl hbc
        · exact Or.inr ⟨by omega, h2⟩
      · exact Or.inl (hc b h2)
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Nat.lt_succ_self _, Or.inr ⟨hall a (Finset.mem_range.1 ha'), Relation.ReflTransGen.refl⟩⟩
      · exact ⟨by omega, Or.inl h2⟩
  have h1 : (Finset.range c).image (rs ((a₀, p, c) :: E) (c + 1)) =
      ((Finset.range c).image (rs E c)).image fun X => insert c X := by
    rw [Finset.image_image]
    exact Finset.image_congr fun a ha' => hf a (by simpa using ha')
  unfold cls
  rw [Finset.range_add_one, Finset.image_insert, h1]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)

/-! ## The registers and one step -/

/-- What the settled robot of a claimed node stores for the search: the number of the node, the next unused
port, and the port by which the group left last. -/
structure NR where
  num : ℕ
  cur : ℕ
  nxt : ℕ

/-- What the group carries: the number `c` of claimed nodes, the list `E` of arcs, the list `O` of the
numbers of the nodes with an unused port, and the arc of its last move (number of the tail, port). -/
structure GR where
  c : ℕ
  E : List (ℕ × ℕ × ℕ)
  O : List ℕ
  pa : ℕ
  pp : ℕ

/-- The register of the root. -/
def NR.root : NR := ⟨0, 0, 0⟩

/-- The memory of the group at the root. -/
def GR.root : GR := ⟨1, [], [0], 0, 0⟩

open Classical in
/-- The list after the arrival at the node with number `b`. -/
noncomputable def GR.inc (σ : GR) (b : ℕ) : List (ℕ × ℕ × ℕ) :=
  if Rch σ.E σ.pa b then σ.E else (σ.pa, σ.pp, b) :: σ.E

/-- The port `p` leads nearer to an element of `O`. -/
def Hop (E : List (ℕ × ℕ × ℕ)) (O : List ℕ) (a p : ℕ) : Prop :=
  ∃ m b, (a, p, b) ∈ E ∧ Wlk E O m b ∧ ∀ m', Wlk E O m' a → m < m'

/-- One step of the group at a claimed node of out-degree `d`: the register, the memory, the port. -/
noncomputable def gst (d : ℕ) (g : NR) (σ : GR) : NR × GR × Option ℕ :=
  if g.cur < d then
    (⟨g.num, g.cur + 1, g.cur⟩,
      ⟨σ.c, σ.inc g.num, if g.cur + 1 = d then σ.O.filter (fun b => b ≠ g.num) else σ.O, g.num, g.cur⟩,
      some g.cur)
  else
    match pick (Hop (σ.inc g.num) σ.O g.num) with
    | some p => (⟨g.num, g.cur, p⟩, ⟨σ.c, σ.inc g.num, σ.O, g.num, p⟩, some p)
    | none => (g, σ, none)

/-- The claim of a node: its register, and the memory of the group. -/
def clm (σ : GR) : NR × GR := (⟨σ.c, 0, 0⟩, ⟨σ.c + 1, (σ.pa, σ.pp, σ.c) :: σ.E, σ.c :: σ.O, σ.c, 0⟩)

/-- The state of one search: claimed nodes, registers, the node and the memory of the group. -/
structure SS (n : ℕ) where
  V : Finset (Fin n)
  reg : Fin n → NR
  y : Fin n
  σ : GR

section
variable {n : ℕ} (G : DiGraph n)

/-- The start: the root is claimed. -/
def initS (v : Fin n) : SS n := ⟨{v}, fun _ => NR.root, v, GR.root⟩

/-- The arrival at a claimed node is recorded (no move). -/
noncomputable def arrS (S : SS n) : SS n :=
  ⟨S.V, S.reg, S.y, ⟨S.σ.c, S.σ.inc (S.reg S.y).num, S.σ.O, (S.reg S.y).num, 0⟩⟩

/-- The next unused port is taken. -/
def launchS (S : SS n) : SS n :=
  ⟨S.V, Function.update S.reg S.y ⟨(S.reg S.y).num, (S.reg S.y).cur + 1, (S.reg S.y).cur⟩,
    hd G S.y (S.reg S.y).cur,
    ⟨S.σ.c, S.σ.E, if (S.reg S.y).cur + 1 = G.deg S.y then S.σ.O.filter (fun b => b ≠ (S.reg S.y).num)
      else S.σ.O, (S.reg S.y).num, (S.reg S.y).cur⟩⟩

/-- One step of a relocation, by the used port `p`. -/
def hopS (S : SS n) (p : ℕ) : SS n :=
  ⟨S.V, Function.update S.reg S.y ⟨(S.reg S.y).num, (S.reg S.y).cur, p⟩, hd G S.y p,
    ⟨S.σ.c, S.σ.E, S.σ.O, (S.reg S.y).num, p⟩⟩

/-- The node of the group is claimed. -/
def claimS (S : SS n) : SS n :=
  ⟨insert S.y S.V, Function.update S.reg S.y (clm S.σ).1, S.y, (clm S.σ).2⟩

open Classical in
/-- **One step of the search.** -/
noncomputable def stepS (S : SS n) : SS n :=
  if S.y ∈ S.V then
    ⟨S.V, Function.update S.reg S.y (gst (G.deg S.y) (S.reg S.y) S.σ).1,
      moveBy G S.y (gst (G.deg S.y) (S.reg S.y) S.σ).2.2, (gst (G.deg S.y) (S.reg S.y) S.σ).2.1⟩
  else claimS S

/-- Nothing is left to do: no unused port here, and none that `E` leads to. -/
def SS.Stuck (S : SS n) : Prop :=
  S.y ∈ S.V ∧ G.deg S.y ≤ (S.reg S.y).cur ∧
    ¬ ∃ m, Wlk (S.σ.inc (S.reg S.y).num) S.σ.O m (S.reg S.y).num

/-- One step of the pointers `nxt`, up to the node of the group. -/
abbrev Lead (S : SS n) (v w : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S.V ∧ a ≠ S.y ∧ b = hd G a (S.reg a).nxt) v w

/-- **The invariant.** -/
structure Inv (S : SS n) : Prop where
  c_eq : S.σ.c = S.V.card
  lt : ∀ v ∈ S.V, (S.reg v).num < S.σ.c
  inj : ∀ u ∈ S.V, ∀ v ∈ S.V, (S.reg u).num = (S.reg v).num → u = v
  cz : ∀ v, v ∉ S.V → (S.reg v).cur = 0
  cdeg : ∀ v, (S.reg v).cur ≤ G.deg v
  Oid : ∀ b ∈ S.σ.O, ∃ v ∈ S.V, (S.reg v).num = b ∧ (S.reg v).cur < G.deg v
  Oin : ∀ v ∈ S.V, (S.reg v).cur < G.deg v → (S.reg v).num ∈ S.σ.O
  Ond : S.σ.O.Nodup
  snd : ∀ a p b, (a, p, b) ∈ S.σ.E → ∃ u ∈ S.V, (S.reg u).num = a ∧ p < (S.reg u).cur ∧
    hd G u p ∈ S.V ∧ (S.reg (hd G u p)).num = b
  pend : ∃ u ∈ S.V, (S.reg u).num = S.σ.pa ∧
    (u = S.y ∨ (S.σ.pp < (S.reg u).cur ∧ hd G u S.σ.pp = S.y))
  cmp : ∀ u, ∀ p < (S.reg u).cur, (hd G u p = S.y ∧ (S.reg u).num = S.σ.pa) ∨
    (hd G u p ∈ S.V ∧ Rch S.σ.E (S.reg u).num (S.reg (hd G u p)).num)
  rch : ∀ v ∈ S.V, Rch S.σ.E (S.reg v).num S.σ.pa
  len : S.σ.E.length + cls S.σ.E S.σ.c ≤ 2 * S.σ.c
  lead : ∀ v ∈ S.V, Lead G S v S.y

variable {G}

theorem inv_init (hdeg : ∀ v, 0 < G.deg v) (v : Fin n) : Inv G (initS v) := by
  have hV : ∀ u, u ∈ (initS v).V ↔ u = v := fun u => by simp [initS]
  constructor
  · simp [initS, GR.root]
  · intro u _; simp [initS, NR.root, GR.root]
  · intro u hu w hw _; rw [(hV u).1 hu, (hV w).1 hw]
  · intro u _; rfl
  · intro u; exact Nat.zero_le _
  · intro b hb
    have hb' : b = 0 := by simpa [initS, GR.root] using hb
    exact ⟨v, (hV v).2 rfl, hb'.symm, hdeg v⟩
  · intro u _ _; simp [initS, NR.root, GR.root]
  · simp [initS, GR.root]
  · intro a p b h; simp [initS, GR.root] at h
  · exact ⟨v, (hV v).2 rfl, rfl, Or.inl rfl⟩
  · intro u p hp; exact absurd hp (Nat.not_lt_zero _)
  · intro u _; exact Relation.ReflTransGen.refl
  · have h1 : cls ([] : List (ℕ × ℕ × ℕ)) 1 ≤ 1 :=
      Finset.card_image_le.trans (by rw [Finset.card_range])
    show ([] : List (ℕ × ℕ × ℕ)).length + cls [] 1 ≤ 2 * 1
    simp only [List.length_nil]
    omega
  · intro u hu; rw [(hV u).1 hu]; exact Relation.ReflTransGen.refl

/-- Every number below `c` is the number of a claimed node. -/
theorem num_surj {S : SS n} (h : Inv G S) : ∀ a < S.σ.c, ∃ v ∈ S.V, (S.reg v).num = a := by
  have h1 : S.V.image (fun v => (S.reg v).num) = Finset.range S.σ.c := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_range.2 (h.lt v hv)
    · rw [Finset.card_range, h.c_eq, Finset.card_image_of_injOn]
      intro u hu v hv he
      exact h.inj u hu v hv he
  intro a ha
  rw [← Finset.mem_range, ← h1] at ha
  exact Finset.mem_image.1 ha

theorem tail_lt {S : SS n} (h : Inv G S) : ∀ x p b, (x, p, b) ∈ S.σ.E → x < S.σ.c := by
  intro x p b hx
  obtain ⟨u, hu, rfl, -⟩ := h.snd x p b hx
  exact h.lt u hu

theorem open_lt {S : SS n} (h : Inv G S) : ∀ b ∈ S.σ.O, b < S.σ.c := by
  intro b hb
  obtain ⟨u, hu, rfl, -⟩ := h.Oid b hb
  exact h.lt u hu

theorem open_len {S : SS n} (h : Inv G S) : S.σ.O.length ≤ S.σ.c := by
  classical
  rw [← List.toFinset_card_of_nodup h.Ond, ← Finset.card_range S.σ.c]
  exact Finset.card_le_card fun b hb => Finset.mem_range.2 (open_lt h b (List.mem_toFinset.1 hb))

theorem pa_lt {S : SS n} (h : Inv G S) : S.σ.pa < S.σ.c := by
  obtain ⟨u, hu, e, -⟩ := h.pend
  rw [← e]; exact h.lt u hu

theorem all_rch {S : SS n} (h : Inv G S) : ∀ a < S.σ.c, Rch S.σ.E a S.σ.pa := by
  intro a ha
  obtain ⟨v, hv, rfl⟩ := num_surj h a ha
  exact h.rch v hv

/-! ## The steps keep the invariant -/

theorem inc_sub (σ : GR) (b : ℕ) : ∀ x ∈ σ.E, x ∈ σ.inc b := by
  intro x hx
  unfold GR.inc
  split_ifs
  · exact hx
  · exact List.mem_cons_of_mem _ hx

theorem inc_rch (σ : GR) (b : ℕ) : Rch (σ.inc b) σ.pa b := by
  unfold GR.inc
  split_ifs with h
  · exact h
  · exact Relation.ReflTransGen.single ⟨σ.pp, List.mem_cons_self⟩

theorem inv_arr {S : SS n} (h : Inv G S) (hy : S.y ∈ S.V) : Inv G (arrS S) := by
  have hsub := inc_sub S.σ (S.reg S.y).num
  have hpa := inc_rch S.σ (S.reg S.y).num
  refine ⟨h.c_eq, h.lt, h.inj, h.cz, h.cdeg, h.Oid, h.Oin, h.Ond, ?_, ?_, ?_, ?_, ?_, h.lead⟩
  · intro a p b hab
    have hab' : (a, p, b) ∈ S.σ.inc (S.reg S.y).num := hab
    unfold GR.inc at hab'
    split_ifs at hab' with hr
    · exact h.snd a p b hab'
    · rcases List.mem_cons.1 hab' with he | he
      · have e1 : a = S.σ.pa := congrArg (fun t => t.1) he
        have e2 : p = S.σ.pp := congrArg (fun t => t.2.1) he
        have e3 : b = (S.reg S.y).num := congrArg (fun t => t.2.2) he
        obtain ⟨u, hu, e, hc⟩ := h.pend
        rcases hc with rfl | ⟨hc1, hc2⟩
        · exact absurd (by rw [e]) hr
        · exact ⟨u, hu, e.trans e1.symm, by rw [e2]; exact hc1, by rw [e2, hc2]; exact hy,
            by rw [e2, hc2, e3]; rfl⟩
      · exact h.snd a p b he
  · exact ⟨S.y, hy, rfl, Or.inl rfl⟩
  · intro u p hp
    rcases h.cmp u p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [h1]; exact hy
      · show Rch (S.σ.inc (S.reg S.y).num) (S.reg u).num (S.reg (hd G u p)).num
        rw [h1, h2]; exact hpa
    · exact Or.inr ⟨h1, rch_mono hsub h2⟩
  · intro v hv
    exact (rch_mono hsub (h.rch v hv)).trans hpa
  · show (S.σ.inc (S.reg S.y).num).length + cls (S.σ.inc (S.reg S.y).num) S.σ.c ≤ 2 * S.σ.c
    have h0 := h.len
    unfold GR.inc
    split_ifs with hr
    · exact h0
    · have h1 := cls_arr (p := S.σ.pp) (all_rch h) (pa_lt h) (h.lt _ hy) hr
      rw [List.length_cons]
      omega

/-- The pointers still lead to the group when it moves from `y` to `y'`. -/
theorem lead_move {V : Finset (Fin n)} {y y' : Fin n} {f f' : Fin n → Fin n} (hy : y ∈ V)
    (hf : ∀ v, v ≠ y → f' v = f v) (hfy : f' y = y') {v : Fin n}
    (h : Relation.ReflTransGen (fun a b => a ∈ V ∧ a ≠ y ∧ b = f a) v y) :
    Relation.ReflTransGen (fun a b => a ∈ V ∧ a ≠ y' ∧ b = f' a) v y' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    by_cases e : y = y'
    · rw [e]
    · exact Relation.ReflTransGen.single ⟨hy, e, hfy.symm⟩
  | @head a b h1 _ ih =>
    obtain ⟨h1, h2, h3⟩ := h1
    by_cases e : a = y'
    · rw [e]
    · exact Relation.ReflTransGen.head ⟨h1, e, by rw [hf a h2]; exact h3⟩ ih

theorem inv_launch {S : SS n} (h : Inv G S) (hy : S.y ∈ S.V) (hat : S.σ.pa = (S.reg S.y).num)
    (hlt : (S.reg S.y).cur < G.deg S.y) : Inv G (launchS G S) := by
  have hr : ∀ v, v ≠ S.y → (launchS G S).reg v = S.reg v := fun v hv => by
    simp [launchS, Function.update_of_ne hv]
  have hry : (launchS G S).reg S.y = ⟨(S.reg S.y).num, (S.reg S.y).cur + 1, (S.reg S.y).cur⟩ := by
    simp [launchS]
  have hn : ∀ v, ((launchS G S).reg v).num = (S.reg v).num := fun v => by
    by_cases hv : v = S.y
    · subst hv; rw [hry]
    · rw [hr v hv]
  have hc : ∀ v, (S.reg v).cur ≤ ((launchS G S).reg v).cur := fun v => by
    by_cases hv : v = S.y
    · subst hv; rw [hry]; exact Nat.le_succ _
    · rw [hr v hv]
  have hO : (launchS G S).σ.O = if (S.reg S.y).cur + 1 = G.deg S.y then
      S.σ.O.filter (fun b => b ≠ (S.reg S.y).num) else S.σ.O := rfl
  refine ⟨h.c_eq, fun v hv => ?_, fun u hu v hv he => ?_, fun v hv => ?_, fun v => ?_, fun b hb => ?_,
    fun v hv hd => ?_, ?_, fun a p b hab => ?_, ?_, fun u p hp => ?_, fun v hv => ?_, h.len,
    fun v hv => ?_⟩
  · rw [hn]; exact h.lt v hv
  · rw [hn, hn] at he; exact h.inj u hu v hv he
  · have hvy : v ≠ S.y := fun e => hv (e ▸ hy)
    rw [hr v hvy]; exact h.cz v hv
  · by_cases hv : v = S.y
    · subst hv; rw [hry]; exact hlt
    · rw [hr v hv]; exact h.cdeg v
  · rw [hO] at hb
    split_ifs at hb with he
    · obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb
      have hb2 : b ≠ (S.reg S.y).num := by simpa using hb2
      obtain ⟨v, hv, e1, e2⟩ := h.Oid b hb1
      have hvy : v ≠ S.y := fun e => hb2 (by rw [← e1, e])
      exact ⟨v, hv, by rw [hn]; exact e1, by rw [hr v hvy]; exact e2⟩
    · obtain ⟨v, hv, e1, e2⟩ := h.Oid b hb
      refine ⟨v, hv, by rw [hn]; exact e1, ?_⟩
      by_cases hvy : v = S.y
      · subst hvy; rw [hry]; show (S.reg S.y).cur + 1 < _; omega
      · rw [hr v hvy]; exact e2
  · rw [hO, hn]
    by_cases hvy : v = S.y
    · subst hvy
      rw [hry] at hd
      have hd' : (S.reg S.y).cur + 1 < G.deg S.y := hd
      rw [ite_eq_right (by omega)]
      exact h.Oin _ hv hlt
    · rw [hr v hvy] at hd
      have h1 := h.Oin v hv hd
      split_ifs
      · refine List.mem_filter.2 ⟨h1, ?_⟩
        have : (S.reg v).num ≠ (S.reg S.y).num := fun e => hvy (h.inj v hv _ hy e)
        simpa using this
      · exact h1
  · rw [hO]
    split_ifs
    · exact h.Ond.filter _
    · exact h.Ond
  · obtain ⟨u, hu, e1, e2, e3, e4⟩ := h.snd a p b hab
    exact ⟨u, hu, by rw [hn]; exact e1, lt_of_lt_of_le e2 (hc u), e3, by rw [hn]; exact e4⟩
  · refine ⟨S.y, hy, hn _, Or.inr ⟨?_, rfl⟩⟩
    rw [hry]; exact Nat.lt_succ_self _
  · rw [hn, hn]
    have hold : p < (S.reg u).cur → (hd G u p ∈ S.V ∧ Rch S.σ.E (S.reg u).num (S.reg (hd G u p)).num) := by
      intro hp'
      rcases h.cmp u p hp' with ⟨h1, h2⟩ | h1
      · rw [h1, h2, hat]; exact ⟨hy, Relation.ReflTransGen.refl⟩
      · exact h1
    by_cases huy : u = S.y
    · subst huy
      rw [hry] at hp
      have hp' : p < (S.reg S.y).cur + 1 := hp
      by_cases hpc : p = (S.reg S.y).cur
      · subst hpc; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (hold (by omega))
    · rw [hr u huy] at hp
      exact Or.inr (hold hp)
  · rw [hn]
    have := h.rch v hv
    rw [hat] at this
    exact this
  · refine lead_move (f := fun a => hd G a (S.reg a).nxt)
      (f' := fun a => hd G a ((launchS G S).reg a).nxt) hy (fun u hu => ?_) ?_ (h.lead v hv)
    · show hd G u ((launchS G S).reg u).nxt = _
      rw [hr u hu]
    · show hd G S.y ((launchS G S).reg S.y).nxt = _
      rw [hry]; rfl

theorem inv_hop {S : SS n} (h : Inv G S) (hy : S.y ∈ S.V) (hat : S.σ.pa = (S.reg S.y).num)
    {p b : ℕ} (hp : ((S.reg S.y).num, p, b) ∈ S.σ.E) :
    Inv G (hopS G S p) ∧ hd G S.y p ∈ S.V ∧ (S.reg (hd G S.y p)).num = b := by
  have hr : ∀ v, v ≠ S.y → (hopS G S p).reg v = S.reg v := fun v hv => by
    simp [hopS, Function.update_of_ne hv]
  have hry : (hopS G S p).reg S.y = ⟨(S.reg S.y).num, (S.reg S.y).cur, p⟩ := by simp [hopS]
  have hn : ∀ v, ((hopS G S p).reg v).num = (S.reg v).num := fun v => by
    by_cases hv : v = S.y
    · subst hv; rw [hry]
    · rw [hr v hv]
  have hc : ∀ v, ((hopS G S p).reg v).cur = (S.reg v).cur := fun v => by
    by_cases hv : v = S.y
    · subst hv; rw [hry]
    · rw [hr v hv]
  obtain ⟨u₀, hu₀, k1, k2, k3, k4⟩ := h.snd _ _ _ hp
  have hu₀y : u₀ = S.y := h.inj u₀ hu₀ _ hy k1
  subst hu₀y
  refine ⟨⟨h.c_eq, fun v hv => ?_, fun u hu v hv he => ?_, fun v hv => ?_, fun v => ?_, fun b hb => ?_,
    fun v hv hd => ?_, h.Ond, fun a p b hab => ?_, ?_, fun u q hq => ?_, fun v hv => ?_, h.len,
    fun v hv => ?_⟩, k3, k4⟩
  · rw [hn]; exact h.lt v hv
  · rw [hn, hn] at he; exact h.inj u hu v hv he
  · rw [hc]; exact h.cz v hv
  · rw [hc]; exact h.cdeg v
  · obtain ⟨v, hv, e1, e2⟩ := h.Oid b hb
    exact ⟨v, hv, by rw [hn]; exact e1, by rw [hc]; exact e2⟩
  · rw [hc] at hd
    rw [hn]; exact h.Oin v hv hd
  · obtain ⟨u, hu, e1, e2, e3, e4⟩ := h.snd a p b hab
    exact ⟨u, hu, by rw [hn]; exact e1, by rw [hc]; exact e2, e3, by rw [hn]; exact e4⟩
  · exact ⟨S.y, hy, hn _, Or.inr ⟨by rw [hc]; exact k2, rfl⟩⟩
  · rw [hc] at hq
    rw [hn, hn]
    rcases h.cmp u q hq with ⟨h1, h2⟩ | h1
    · rw [h1, h2, hat]; exact Or.inr ⟨hy, Relation.ReflTransGen.refl⟩
    · exact Or.inr h1
  · rw [hn]
    have := h.rch v hv
    rw [hat] at this
    exact this
  · refine lead_move (f := fun a => hd G a (S.reg a).nxt)
      (f' := fun a => hd G a ((hopS G S p).reg a).nxt) hy (fun u hu => ?_) ?_ (h.lead v hv)
    · show hd G u ((hopS G S p).reg u).nxt = _
      rw [hr u hu]
    · show hd G S.y ((hopS G S p).reg S.y).nxt = _
      rw [hry]; rfl

theorem inv_claim (hdeg : ∀ v, 0 < G.deg v) {S : SS n} (h : Inv G S) (hy : S.y ∉ S.V) :
    Inv G (claimS S) := by
  have hne : ∀ v ∈ S.V, v ≠ S.y := fun v hv e => hy (e ▸ hv)
  have hr : ∀ v, v ≠ S.y → (claimS S).reg v = S.reg v := fun v hv => by
    simp [claimS, Function.update_of_ne hv]
  have hry : (claimS S).reg S.y = ⟨S.σ.c, 0, 0⟩ := by simp [claimS, clm]
  have hV : ∀ v, v ∈ (claimS S).V ↔ v = S.y ∨ v ∈ S.V := fun v => by simp [claimS]
  have hC : (claimS S).σ.c = S.σ.c + 1 := rfl
  have hE : (claimS S).σ.E = (S.σ.pa, S.σ.pp, S.σ.c) :: S.σ.E := rfl
  have hO : (claimS S).σ.O = S.σ.c :: S.σ.O := rfl
  have hP : (claimS S).σ.pa = S.σ.c := rfl
  have hsub : ∀ x ∈ S.σ.E, x ∈ (claimS S).σ.E := fun x hx => List.mem_cons_of_mem _ hx
  have hnew : Rch (claimS S).σ.E S.σ.pa S.σ.c :=
    Relation.ReflTransGen.single ⟨S.σ.pp, List.mem_cons_self⟩
  refine ⟨?_, fun v hv => ?_, fun u hu v hv he => ?_, fun v hv => ?_, fun v => ?_, fun b hb => ?_,
    fun v hv hd => ?_, ?_, fun a p b hab => ?_, ?_, fun u p hp => ?_, fun v hv => ?_, ?_,
    fun v hv => ?_⟩
  · rw [hC, h.c_eq]; exact (Finset.card_insert_of_notMem hy).symm
  · rw [hC]
    rcases (hV v).1 hv with rfl | hv
    · rw [hry]; exact Nat.lt_succ_self _
    · rw [hr v (hne v hv)]; exact Nat.lt_succ_of_lt (h.lt v hv)
  · rcases (hV u).1 hu with rfl | hu <;> rcases (hV v).1 hv with rfl | hv
    · rfl
    · rw [hry, hr v (hne v hv)] at he
      have he' : S.σ.c = (S.reg v).num := he
      have := h.lt v hv; omega
    · rw [hry, hr u (hne u hu)] at he
      have he' : (S.reg u).num = S.σ.c := he
      have := h.lt u hu; omega
    · rw [hr u (hne u hu), hr v (hne v hv)] at he
      exact h.inj u hu v hv he
  · have h1 : v ≠ S.y := fun e => hv ((hV v).2 (Or.inl e))
    rw [hr v h1]; exact h.cz v fun h2 => hv ((hV v).2 (Or.inr h2))
  · by_cases hv : v = S.y
    · subst hv; rw [hry]; exact Nat.zero_le _
    · rw [hr v hv]; exact h.cdeg v
  · rw [hO] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨S.y, (hV _).2 (Or.inl rfl), by rw [hry], by rw [hry]; exact hdeg _⟩
    · obtain ⟨v, hv, e1, e2⟩ := h.Oid b hb
      exact ⟨v, (hV _).2 (Or.inr hv), by rw [hr v (hne v hv)]; exact e1,
        by rw [hr v (hne v hv)]; exact e2⟩
  · rw [hO]
    rcases (hV v).1 hv with rfl | hv
    · rw [hry]; exact List.mem_cons_self
    · rw [hr v (hne v hv)] at hd ⊢
      exact List.mem_cons_of_mem _ (h.Oin v hv hd)
  · rw [hO]
    exact List.nodup_cons.2 ⟨fun hb => absurd (open_lt h _ hb) (lt_irrefl _), h.Ond⟩
  · rw [hE] at hab
    rcases List.mem_cons.1 hab with he | he
    · have e1 : a = S.σ.pa := congrArg (fun t => t.1) he
      have e2 : p = S.σ.pp := congrArg (fun t => t.2.1) he
      have e3 : b = S.σ.c := congrArg (fun t => t.2.2) he
      obtain ⟨u, hu, e, hc⟩ := h.pend
      have hc := hc.resolve_left (hne u hu)
      refine ⟨u, (hV _).2 (Or.inr hu), ?_, ?_, ?_, ?_⟩
      · rw [hr u (hne u hu), e, e1]
      · rw [hr u (hne u hu), e2]; exact hc.1
      · rw [e2, hc.2]; exact (hV _).2 (Or.inl rfl)
      · rw [e2, hc.2, hry, e3]
    · obtain ⟨u, hu, e1, e2, e3, e4⟩ := h.snd a p b he
      exact ⟨u, (hV _).2 (Or.inr hu), by rw [hr u (hne u hu)]; exact e1,
        by rw [hr u (hne u hu)]; exact e2, (hV _).2 (Or.inr e3), by rw [hr _ (hne _ e3)]; exact e4⟩
  · exact ⟨S.y, (hV _).2 (Or.inl rfl), by rw [hry, hP], Or.inl rfl⟩
  · have huy : u ≠ S.y := fun e => by
      rw [e, hry] at hp; exact absurd hp (Nat.not_lt_zero _)
    rw [hr u huy] at hp ⊢
    right
    rcases h.cmp u p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, hry, h2]
      exact ⟨(hV _).2 (Or.inl rfl), hnew⟩
    · rw [hr _ (hne _ h1)]
      exact ⟨(hV _).2 (Or.inr h1), rch_mono hsub h2⟩
  · rw [hP]
    rcases (hV v).1 hv with rfl | hv
    · rw [hry]
    · rw [hr v (hne v hv)]
      exact (rch_mono hsub (h.rch v hv)).trans hnew
  · rw [hE, hC, List.length_cons]
    have h1 := cls_new (p := S.σ.pp) (all_rch h) (tail_lt h)
    have h2 := h.len
    omega
  · have hY : (claimS S).y = S.y := rfl
    rcases (hV v).1 hv with rfl | hv
    · exact Relation.ReflTransGen.refl
    · have aux : ∀ z, Lead G S v z → Lead G (claimS S) v z := by
        intro z hz
        induction hz with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ h2 ih =>
          obtain ⟨h3, h4, h5⟩ := h2
          exact Relation.ReflTransGen.tail ih ⟨(hV _).2 (Or.inr h3), h4, by rw [hr _ h4]; exact h5⟩
      exact aux _ (h.lead v hv)

/-! ## The four cases of a step -/

theorem hop_exists {E : List (ℕ × ℕ × ℕ)} {O : List ℕ} {a : ℕ} (ha : a ∉ O) (h : ∃ m, Wlk E O m a) :
    ∃ p, Hop E O a p := by
  classical
  have h1 := Nat.find_spec h
  have h2 : ∀ m', Wlk E O m' a → Nat.find h ≤ m' := fun m' h' => Nat.find_min' h h'
  generalize Nat.find h = m at h1 h2
  cases h1 with
  | base _ hb => exact absurd hb ha
  | step m _ p b hp hw => exact ⟨p, m, b, hp, hw, fun m' h' => h2 m' h'⟩

theorem step_launch {S : SS n} (hy : S.y ∈ S.V) (hlt : (S.reg S.y).cur < G.deg S.y) :
    stepS G S = launchS G (arrS S) := by
  have h1 : gst (G.deg S.y) (S.reg S.y) S.σ = _ := ite_eq_left hlt
  unfold stepS
  rw [ite_eq_left hy, h1]
  rfl

theorem step_hop {S : SS n} (h : Inv G S) (hy : S.y ∈ S.V) (hge : ¬ (S.reg S.y).cur < G.deg S.y)
    (hs : ¬ S.Stuck G) : ∃ p, Hop (arrS S).σ.E (arrS S).σ.O (S.reg S.y).num p ∧
      stepS G S = hopS G (arrS S) p := by
  have hO : (S.reg S.y).num ∉ S.σ.O := fun hb => by
    obtain ⟨v, hv, e1, e2⟩ := h.Oid _ hb
    rw [h.inj v hv _ hy e1] at e2
    exact hge e2
  have hw : ∃ m, Wlk (S.σ.inc (S.reg S.y).num) S.σ.O m (S.reg S.y).num := by
    by_contra hw
    exact hs ⟨hy, not_lt.1 hge, hw⟩
  obtain ⟨p₀, hp₀⟩ := hop_exists hO hw
  cases hq : pick (Hop (S.σ.inc (S.reg S.y).num) S.σ.O (S.reg S.y).num) with
  | none =>
    unfold DirectedTime.pick at hq
    rw [dite_eq_left ⟨p₀, hp₀⟩] at hq
    cases hq
  | some p =>
    refine ⟨p, pick_spec hq, ?_⟩
    have h1 : gst (G.deg S.y) (S.reg S.y) S.σ = (⟨(S.reg S.y).num, (S.reg S.y).cur, p⟩,
        ⟨S.σ.c, S.σ.inc (S.reg S.y).num, S.σ.O, (S.reg S.y).num, p⟩, some p) := by
      unfold gst
      rw [ite_eq_right hge, hq]
    unfold stepS
    rw [ite_eq_left hy, h1]
    rfl

theorem step_claim {S : SS n} (hy : S.y ∉ S.V) : stepS G S = claimS S := by
  unfold stepS
  rw [ite_eq_right hy]

/-- **Every step keeps the invariant.** -/
theorem inv_step (hdeg : ∀ v, 0 < G.deg v) {S : SS n} (h : Inv G S) (hs : ¬ S.Stuck G) :
    Inv G (stepS G S) := by
  by_cases hy : S.y ∈ S.V
  · by_cases hlt : (S.reg S.y).cur < G.deg S.y
    · rw [step_launch hy hlt]
      exact inv_launch (inv_arr h hy) hy rfl hlt
    · obtain ⟨p, ⟨m, b, hp, -⟩, he⟩ := step_hop h hy hlt hs
      rw [he]
      exact (inv_hop (inv_arr h hy) hy rfl hp).1
  · rw [step_claim hy]; exact inv_claim hdeg h hy

/-- **A stuck search has claimed every node.** -/
theorem all_claimed_of_stuck (hsc : G.StronglyConnected) {S : SS n} (h : Inv G S) (hs : S.Stuck G) :
    ∀ v, v ∈ S.V := by
  obtain ⟨hy, -, hw⟩ := hs
  have hI := inv_arr h hy
  have key : ∀ u v, G.Reach u v → (u ∈ S.V ∧ Rch (arrS S).σ.E (S.reg S.y).num (S.reg u).num) →
      v ∈ S.V := by
    intro u v huv
    induction huv with
    | refl v => exact fun h => h.1
    | step v p u _ ih =>
      rintro ⟨h1, h2⟩
      refine ih ?_
      have hcur : p.val < (S.reg v).cur := by
        by_contra hlt
        have h3 : (S.reg v).num ∈ S.σ.O := h.Oin v h1 (by have := p.isLt; omega)
        exact hw (wlk_of_rch h2 h3)
      have h4 := hI.cmp v p.val hcur
      rw [hd_port] at h4
      rcases h4 with ⟨h5, -⟩ | ⟨h5, h6⟩
      · have h5' : G.head v p = S.y := h5
        rw [h5']; exact ⟨hy, Relation.ReflTransGen.refl⟩
      · exact ⟨h5, h2.trans h6⟩
  exact fun v => key S.y v (hsc _ _) ⟨hy, Relation.ReflTransGen.refl⟩

/-- What a step leaves alone. -/
theorem stepS_frame (S : SS n) : (∀ v ∈ S.V, v ∈ (stepS G S).V) ∧
    (∀ v ∈ (stepS G S).V, v = S.y ∨ v ∈ S.V) ∧ ∀ v, v ≠ S.y → (stepS G S).reg v = S.reg v := by
  by_cases hy : S.y ∈ S.V
  · unfold stepS
    rw [ite_eq_left hy]
    exact ⟨fun v hv => hv, fun v hv => Or.inr hv, fun v hv => Function.update_of_ne hv _ _⟩
  · rw [step_claim hy]
    exact ⟨fun v hv => Finset.mem_insert_of_mem hv, fun v hv => Finset.mem_insert.1 hv,
      fun v hv => Function.update_of_ne hv _ _⟩

/-! ## Used arcs -/

variable (G) in
/-- The number of used arcs that end at `v`, when the first `cur u` ports of every node `u` are used. -/
def uin (cur : Fin n → ℕ) (v : Fin n) : ℕ :=
  ∑ u, ∑ p ∈ Finset.range (cur u), if hd G u p = v then 1 else 0

theorem uin_deg (v : Fin n) : uin G G.deg v = indeg G v := by
  unfold uin indeg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun p => if hd G u p = v then 1 else 0) (G.deg u)]
  exact Finset.sum_congr rfl fun p _ => by rw [hd_port]

theorem uin_mono {cur cur' : Fin n → ℕ} (h : ∀ u, cur u ≤ cur' u) (v : Fin n) :
    uin G cur v ≤ uin G cur' v :=
  Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset (Finset.range_mono (h u))

theorem sum_uin (cur : Fin n → ℕ) : ∑ v, uin G cur v = ∑ u, cur u := by
  unfold uin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  simp

theorem uin_launch {cur cur' : Fin n → ℕ} {y : Fin n} (h : ∀ u, cur' u = cur u + if u = y then 1 else 0)
    (v : Fin n) : uin G cur' v = uin G cur v + if v = hd G y (cur y) then 1 else 0 := by
  unfold uin
  have h1 : ∀ u, (∑ p ∈ Finset.range (cur' u), if hd G u p = v then 1 else 0) =
      (∑ p ∈ Finset.range (cur u), if hd G u p = v then 1 else 0) +
        if u = y then (if v = hd G y (cur y) then 1 else 0) else 0 := by
    intro u
    rw [h u]
    by_cases hu : u = y
    · subst hu
      rw [ite_eq_left rfl, ite_eq_left rfl, Finset.sum_range_succ]
      congr 1
      by_cases hv : hd G u (cur u) = v
      · rw [ite_eq_left hv, ite_eq_left hv.symm]
      · rw [ite_eq_right hv, ite_eq_right fun e => hv e.symm]
    · rw [ite_eq_right hu, ite_eq_right hu, Nat.add_zero, Nat.add_zero]
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_add_distrib]
  simp

/-! ## The potential -/

/-- The number of used ports. -/
def cu (S : SS n) (v : Fin n) : ℕ := (S.reg v).cur

variable (G) in
/-- The exhausted nodes. -/
def exh (S : SS n) : Finset (Fin n) := S.V.filter fun v => G.deg v ≤ cu S v

variable (G) in
/-- The weight of a node: the number of exhausted nodes, now or when it was exhausted. -/
def wt (S : SS n) (w : Fin n → ℕ) (v : Fin n) : ℕ := if v ∈ exh G S then w v else (exh G S).card

variable (G) in
/-- The part of the potential that does not depend on the current trail. -/
structure Core (S : SS n) (β : Fin n → ℤ) (w : Fin n → ℕ) (T es : ℕ) : Prop where
  sum0 : ∑ v, β v = 0
  op : ∀ v, v ∉ exh G S → β v ≤ 0
  wlt : ∀ v ∈ exh G S, w v < (exh G S).card
  pot : (T : ℤ) + ∑ v, β v * (wt G S w v : ℤ) ≤ es

/-- The number of steps paid for by `T` trails. -/
def budget (S : SS n) (T : ℕ) : ℕ := ∑ v, cu S v + S.σ.c + T * S.σ.c

variable (G) in
/-- The group is on a trail that started at `x`, when `es` nodes were exhausted. -/
structure Trail (S : SS n) (a : ℕ) (β : Fin n → ℤ) (w : Fin n → ℕ) (T es : ℕ) (x : Fin n) : Prop where
  core : Core G S β w T es
  bal : ∀ v, (uin G (cu S) v : ℤ) - cu S v = β v - (if v = x then 1 else 0) + (if v = S.y then 1 else 0)
  les : es ≤ (exh G S).card
  xw : x ∈ exh G S → es ≤ w x
  time : a ≤ budget S T

variable (G) in
/-- The group walks to a node with an unused port. -/
structure Rest (S : SS n) (a : ℕ) (β : Fin n → ℤ) (w : Fin n → ℕ) (T : ℕ) : Prop where
  core : Core G S β w T (exh G S).card
  bal : ∀ v, (uin G (cu S) v : ℤ) - cu S v = β v
  mem : S.y ∈ S.V
  time : ∃ ρ, Wlk S.σ.E S.σ.O ρ (S.reg S.y).num ∧ a + ρ ≤ budget S T

variable (G) in
/-- `a` steps are paid for. -/
def Good (S : SS n) (a : ℕ) : Prop :=
  (∃ β w T es x, Trail G S a β w T es x) ∨ ∃ β w T, Rest G S a β w T

theorem good_init (hdeg : ∀ v, 0 < G.deg v) (v : Fin n) : Good G (initS v) 0 := by
  have hcu : ∀ u, cu (initS v) u = 0 := fun u => rfl
  have hex : exh G (initS v) = ∅ := by
    unfold exh
    refine Finset.filter_eq_empty_iff.2 fun u _ => ?_
    rw [hcu]; exact not_le.2 (hdeg u)
  refine Or.inr ⟨fun _ => 0, fun _ => 0, 0, ⟨by simp, fun _ _ => le_rfl, fun u hu => ?_, by simp⟩,
    fun u => ?_, Finset.mem_singleton_self _, 0, Wlk.base _ ?_, Nat.zero_le _⟩
  · rw [hex] at hu; exact absurd hu (Finset.notMem_empty _)
  · have : uin G (cu (initS v)) u = 0 := by unfold uin; simp [hcu]
    rw [this, hcu]; rfl
  · show (0 : ℕ) ∈ [0]
    exact List.mem_cons_self

theorem good_arr {S : SS n} {a : ℕ} (h : Good G S a) : Good G (arrS S) a := by
  rcases h with ⟨β, w, T, es, x, h⟩ | ⟨β, w, T, h⟩
  · exact Or.inl ⟨β, w, T, es, x, ⟨⟨h.core.sum0, h.core.op, h.core.wlt, h.core.pot⟩, h.bal, h.les, h.xw,
      h.time⟩⟩
  · obtain ⟨ρ, h1, h2⟩ := h.time
    exact Or.inr ⟨β, w, T, ⟨⟨h.core.sum0, h.core.op, h.core.wlt, h.core.pot⟩, h.bal, h.mem, ρ,
      wlk_mono (inc_sub _ _) h1, h2⟩⟩

/-- A trail starts at a node with an unused port. -/
theorem trail_of_good {S : SS n} {a : ℕ} (h : Good G S a) (hlt : S.y ∈ S.V → cu S S.y < G.deg S.y) :
    ∃ β w T es x, Trail G S a β w T es x := by
  rcases h with h | ⟨β, w, T, h⟩
  · exact h
  · obtain ⟨ρ, -, h2⟩ := h.time
    refine ⟨β, w, T, _, S.y, h.core, fun v => by rw [h.bal]; ring, le_rfl, fun hy => ?_, by omega⟩
    have := (Finset.mem_filter.1 hy).2
    have := hlt h.mem
    omega

/-- A trail ends at an exhausted node. -/
theorem rest_of_good {S : SS n} {a : ℕ} (h : Good G S a) (hy : S.y ∈ exh G S)
    (hw : ∃ ρ ≤ S.σ.c, Wlk S.σ.E S.σ.O ρ (S.reg S.y).num) : ∃ β w T, Rest G S a β w T := by
  rcases h with ⟨β, w, T, es, x, h⟩ | h
  · obtain ⟨ρ, hρ, hw⟩ := hw
    refine ⟨fun v => β v - (if v = x then 1 else 0) + (if v = S.y then 1 else 0), w, T + 1,
      ⟨?_, fun v hv => ?_, h.core.wlt, ?_⟩, h.bal, (Finset.mem_filter.1 hy).1, ρ, hw, ?_⟩
    · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h.core.sum0]
      simp
    · have h1 := h.core.op v hv
      have h2 : v ≠ S.y := fun e => hv (e ▸ hy)
      show β v - (if v = x then 1 else 0) + (if v = S.y then 1 else 0) ≤ 0
      rw [ite_eq_right h2]
      split_ifs <;> linarith
    · have e : ∑ v, (β v - (if v = x then 1 else 0) + (if v = S.y then 1 else 0)) * (wt G S w v : ℤ) =
          ∑ v, β v * (wt G S w v : ℤ) - (wt G S w x : ℤ) + (wt G S w S.y : ℤ) := by
        have e1 : ∀ v, (β v - (if v = x then 1 else 0) + (if v = S.y then 1 else 0)) * (wt G S w v : ℤ) =
            β v * (wt G S w v : ℤ) - (if v = x then (wt G S w v : ℤ) else 0) +
              (if v = S.y then (wt G S w v : ℤ) else 0) := by
          intro v
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp
      show ((T + 1 : ℕ) : ℤ) + ∑ v, (β v - (if v = x then 1 else 0) + (if v = S.y then 1 else 0)) *
        (wt G S w v : ℤ) ≤ ((exh G S).card : ℤ)
      rw [e]
      have h1 := h.core.pot
      have h2 : wt G S w S.y = w S.y := ite_eq_left hy
      have h3 : (w S.y : ℤ) + 1 ≤ (exh G S).card := by exact_mod_cast h.core.wlt _ hy
      have h4 : (es : ℤ) ≤ (exh G S).card := by exact_mod_cast h.les
      have h5 : (es : ℤ) ≤ wt G S w x := by
        by_cases hx : x ∈ exh G S
        · have h6 : wt G S w x = w x := ite_eq_left hx
          rw [h6]; exact_mod_cast h.xw hx
        · have h6 : wt G S w x = (exh G S).card := ite_eq_right hx
          rw [h6]; exact h4
      rw [h2]
      push_cast
      linarith
    · have h1 := h.time
      unfold budget at h1 ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega
  · exact h

theorem good_launch {S : SS n} {a : ℕ} (hy : S.y ∈ S.V) (hlt : cu S S.y < G.deg S.y)
    (h : Good G S a) : Good G (launchS G S) (a + 1) := by
  obtain ⟨β, w, T, es, x, h⟩ := trail_of_good h fun _ => hlt
  have hcu : ∀ u, cu (launchS G S) u = cu S u + if u = S.y then 1 else 0 := by
    intro u
    unfold cu launchS
    by_cases hu : u = S.y
    · subst hu; simp
    · simp [hu]
  have hyx : S.y ∉ exh G S := fun e => absurd (Finset.mem_filter.1 e).2 (not_le.2 hlt)
  have hmem : ∀ v, v ∈ exh G (launchS G S) ↔ v ∈ exh G S ∨ (v = S.y ∧ cu S S.y + 1 = G.deg S.y) := by
    intro v
    have h1 : v ∈ exh G (launchS G S) ↔ v ∈ S.V ∧ G.deg v ≤ cu (launchS G S) v := Finset.mem_filter
    have h2 : v ∈ exh G S ↔ v ∈ S.V ∧ G.deg v ≤ cu S v := Finset.mem_filter
    rw [h1, h2, hcu]
    by_cases hv : v = S.y
    · subst hv
      rw [ite_eq_left rfl]
      constructor
      · rintro ⟨-, h3⟩; exact Or.inr ⟨rfl, by omega⟩
      · rintro (h3 | ⟨-, h3⟩)
        · exact ⟨h3.1, by omega⟩
        · exact ⟨hy, by omega⟩
    · rw [ite_eq_right hv]
      constructor
      · exact fun h3 => Or.inl h3
      · rintro (h3 | ⟨h3, -⟩)
        · exact h3
        · exact absurd h3 hv
  have hbal : ∀ v, (uin G (cu (launchS G S)) v : ℤ) - cu (launchS G S) v =
      β v - (if v = x then 1 else 0) + (if v = (launchS G S).y then 1 else 0) := by
    intro v
    have h1 : (launchS G S).y = hd G S.y (cu S S.y) := rfl
    have h2 := h.bal v
    rw [uin_launch hcu v, hcu v, h1]
    push_cast
    linarith
  have htime : a + 1 ≤ budget (launchS G S) T := by
    have h1 := h.time
    have h2 : ∑ v, cu (launchS G S) v = ∑ v, cu S v + 1 := by
      rw [Finset.sum_congr rfl fun v _ => hcu v, Finset.sum_add_distrib]
      simp
    have h3 : (launchS G S).σ.c = S.σ.c := rfl
    unfold budget at h1 ⊢
    rw [h2, h3]
    omega
  by_cases he : cu S S.y + 1 = G.deg S.y
  · have hex : exh G (launchS G S) = insert S.y (exh G S) := by
      ext v; rw [hmem, Finset.mem_insert]; tauto
    have hcard : (exh G (launchS G S)).card = (exh G S).card + 1 := by
      rw [hex, Finset.card_insert_of_notMem hyx]
    have hw : ∀ v, v ≠ S.y → Function.update w S.y (exh G S).card v = w v := fun v hv =>
      Function.update_of_ne hv _ _
    have hwy : Function.update w S.y (exh G S).card S.y = (exh G S).card := Function.update_self _ _ _
    refine Or.inl ⟨β, Function.update w S.y (exh G S).card, T, es, x,
      ⟨h.core.sum0, fun v hv => h.core.op v fun h1 => hv ((hmem v).2 (Or.inl h1)), fun v hv => ?_, ?_⟩,
      hbal, by rw [hcard]; exact h.les.trans (Nat.le_succ _), fun hx => ?_, htime⟩
    · rw [hcard]
      rcases (hmem v).1 hv with h1 | ⟨h1, -⟩
      · rw [hw v fun e => hyx (e ▸ h1)]; exact Nat.lt_succ_of_lt (h.core.wlt v h1)
      · rw [h1, hwy]; exact Nat.lt_succ_self _
    · refine le_trans (add_le_add_right (Finset.sum_le_sum fun v _ => ?_) _) h.core.pot
      by_cases hvy : v = S.y
      · have h1 : wt G (launchS G S) (Function.update w S.y (exh G S).card) v = (exh G S).card := by
          unfold wt; rw [ite_eq_left ((hmem v).2 (Or.inr ⟨hvy, he⟩)), hvy, hwy]
        have h2 : wt G S w v = (exh G S).card := ite_eq_right (hvy ▸ hyx)
        rw [h1, h2]
      · by_cases hv : v ∈ exh G S
        · have h1 : wt G (launchS G S) (Function.update w S.y (exh G S).card) v = w v := by
            unfold wt; rw [ite_eq_left ((hmem v).2 (Or.inl hv)), hw v hvy]
          have h2 : wt G S w v = w v := ite_eq_left hv
          rw [h1, h2]
        · have h1 : wt G (launchS G S) (Function.update w S.y (exh G S).card) v = (exh G S).card + 1 := by
            unfold wt
            rw [ite_eq_right fun h3 => ((hmem v).1 h3).elim hv fun h4 => hvy h4.1, hcard]
          have h2 : wt G S w v = (exh G S).card := ite_eq_right hv
          rw [h1, h2]
          have h3 := h.core.op v hv
          push_cast
          linarith
    · rcases (hmem x).1 hx with h1 | ⟨h1, -⟩
      · rw [hw x fun e => hyx (e ▸ h1)]; exact h.xw h1
      · rw [h1, hwy]; exact h.les
  · have hex : exh G (launchS G S) = exh G S := by
      ext v; rw [hmem]; tauto
    have hwt : wt G (launchS G S) w = wt G S w := by funext v; unfold wt; rw [hex]
    exact Or.inl ⟨β, w, T, es, x, ⟨h.core.sum0, by rw [hex]; exact h.core.op, by rw [hex]; exact h.core.wlt,
      by rw [hwt]; exact h.core.pot⟩, hbal, by rw [hex]; exact h.les, by rw [hex]; exact h.xw, htime⟩

theorem good_claim (hdeg : ∀ v, 0 < G.deg v) {S : SS n} {a : ℕ} (hI : Inv G S) (hy : S.y ∉ S.V)
    (h : Good G S a) : Good G (claimS S) (a + 1) := by
  obtain ⟨β, w, T, es, x, h⟩ := trail_of_good h fun h => absurd h hy
  have hcu : cu (claimS S) = cu S := by
    funext u
    unfold cu claimS
    by_cases hu : u = S.y
    · subst hu; simp [clm, hI.cz _ hy]
    · simp [Function.update_of_ne hu]
  have hex : exh G (claimS S) = exh G S := by
    ext v
    have h1 : v ∈ exh G (claimS S) ↔ v ∈ insert S.y S.V ∧ G.deg v ≤ cu (claimS S) v := Finset.mem_filter
    have h2 : v ∈ exh G S ↔ v ∈ S.V ∧ G.deg v ≤ cu S v := Finset.mem_filter
    rw [h1, h2, hcu, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h3, h4⟩
      · have h5 : cu S S.y = 0 := hI.cz _ hy
        have := hdeg S.y
        omega
      · exact ⟨h3, h4⟩
    · exact fun h3 => ⟨Or.inr h3.1, h3.2⟩
  have hwt : wt G (claimS S) w = wt G S w := by funext v; unfold wt; rw [hex]
  refine Or.inl ⟨β, w, T, es, x, ⟨h.core.sum0, by rw [hex]; exact h.core.op, by rw [hex]; exact h.core.wlt,
    by rw [hwt]; exact h.core.pot⟩, by rw [hcu]; exact h.bal, by rw [hex]; exact h.les,
    by rw [hex]; exact h.xw, ?_⟩
  have h1 := h.time
  have h3 : (claimS S).σ.c = S.σ.c + 1 := rfl
  unfold budget at h1 ⊢
  rw [hcu, h3, Nat.mul_add, Nat.mul_one]
  omega

theorem good_hop {S : SS n} {a p : ℕ} (hI : Inv G S) (hy : S.y ∈ S.V) (hge : ¬ cu S S.y < G.deg S.y)
    (hat : S.σ.pa = (S.reg S.y).num) (hp : Hop S.σ.E S.σ.O (S.reg S.y).num p) (h : Good G S a) :
    Good G (hopS G S p) (a + 1) := by
  obtain ⟨m, b, hp1, hp2, hp3⟩ := hp
  obtain ⟨-, k1, k2⟩ := inv_hop hI hy hat hp1
  obtain ⟨β, w, T, h⟩ := rest_of_good h (Finset.mem_filter.2 ⟨hy, not_lt.1 hge⟩)
    (wlk_short (Wlk.step _ _ _ _ hp1 hp2) (tail_lt hI) (open_lt hI))
  have hcu : cu (hopS G S p) = cu S := by
    funext u
    unfold cu hopS
    by_cases hu : u = S.y
    · subst hu; simp
    · simp [Function.update_of_ne hu]
  have hnum : ∀ u, ((hopS G S p).reg u).num = (S.reg u).num := by
    intro u
    unfold hopS
    by_cases hu : u = S.y
    · subst hu; simp
    · simp [Function.update_of_ne hu]
  have hex : exh G (hopS G S p) = exh G S := by
    unfold exh; rw [hcu]; rfl
  have hwt : wt G (hopS G S p) w = wt G S w := by funext v; unfold wt; rw [hex]
  obtain ⟨ρ, h1, h2⟩ := h.time
  refine Or.inr ⟨β, w, T, ⟨h.core.sum0, by rw [hex]; exact h.core.op, by rw [hex]; exact h.core.wlt,
    by rw [hwt, hex]; exact h.core.pot⟩, by rw [hcu]; exact h.bal, k1, m, ?_, ?_⟩
  · have h3 : (hopS G S p).y = hd G S.y p := rfl
    rw [hnum, h3, k2]
    exact hp2
  · have h3 := hp3 ρ h1
    have h4 : (hopS G S p).σ.c = S.σ.c := rfl
    unfold budget at h2 ⊢
    rw [hcu, h4]
    omega

/-- **Every step is paid for.** -/
theorem good_step (hdeg : ∀ v, 0 < G.deg v) {S : SS n} {a : ℕ} (hI : Inv G S) (hs : ¬ S.Stuck G)
    (h : Good G S a) : Good G (stepS G S) (a + 1) := by
  by_cases hy : S.y ∈ S.V
  · by_cases hlt : (S.reg S.y).cur < G.deg S.y
    · rw [step_launch hy hlt]
      exact good_launch (S := arrS S) hy hlt (good_arr h)
    · obtain ⟨p, hp, he⟩ := step_hop hI hy hlt hs
      rw [he]
      exact good_hop (inv_arr hI hy) hy hlt rfl hp (good_arr h)
  · rw [step_claim hy]; exact good_claim hdeg hI hy h

/-! ## The bound -/

variable (G) in
/-- The excess of used in-arcs over the out-arcs, on the claimed nodes. -/
def phiS (S : SS n) : ℕ := ∑ v ∈ S.V, (uin G (cu S) v - G.deg v)

theorem core_bound {S : SS n} {β : Fin n → ℤ} {w : Fin n → ℕ} {T es : ℕ} (h : Core G S β w T es)
    (hes : es ≤ (exh G S).card) (x : Fin n)
    (hB : ∀ v ∈ exh G S, β v ≤ ((uin G (cu S) v - G.deg v : ℕ) : ℤ) + if v = x then 1 else 0) :
    T ≤ (phiS G S + 2) * (exh G S).card := by
  set e := (exh G S).card with he
  let F : Fin n → ℤ := fun v => (if v ∈ S.V then ((uin G (cu S) v - G.deg v : ℕ) : ℤ) else 0) +
    if v = x then 1 else 0
  have hF : ∑ v, F v = (phiS G S : ℤ) + 1 := by
    show ∑ v, ((if v ∈ S.V then ((uin G (cu S) v - G.deg v : ℕ) : ℤ) else 0) + if v = x then 1 else 0) = _
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    unfold phiS
    rw [Nat.cast_sum]
    simp
  have hF0 : ∀ v, 0 ≤ F v := by
    intro v
    show 0 ≤ (if v ∈ S.V then ((uin G (cu S) v - G.deg v : ℕ) : ℤ) else 0) + if v = x then 1 else 0
    have h1 : (0 : ℤ) ≤ if v ∈ S.V then ((uin G (cu S) v - G.deg v : ℕ) : ℤ) else 0 := by
      split_ifs
      · exact Int.natCast_nonneg _
      · exact le_rfl
    have h2 : (0 : ℤ) ≤ if v = x then 1 else 0 := by split_ifs <;> norm_num
    linarith
  have h1 : ∀ v, -(F v * e) ≤ β v * (wt G S w v : ℤ) - β v * e := by
    intro v
    by_cases hv : v ∈ exh G S
    · have h2 : wt G S w v = w v := ite_eq_left hv
      have h3 : (w v : ℤ) < e := by exact_mod_cast h.wlt v hv
      have h4 : β v ≤ F v := by
        show β v ≤ (if v ∈ S.V then ((uin G (cu S) v - G.deg v : ℕ) : ℤ) else 0) + if v = x then 1 else 0
        rw [ite_eq_left (Finset.mem_filter.1 hv).1]
        exact hB v hv
      have h5 : (0 : ℤ) ≤ w v := Int.natCast_nonneg _
      rw [h2]
      have h6 : β v * (e - w v) ≤ F v * (e - w v) := mul_le_mul_of_nonneg_right h4 (by linarith)
      have h7 : 0 ≤ F v * w v := mul_nonneg (hF0 v) h5
      nlinarith
    · have h2 : wt G S w v = e := ite_eq_right hv
      rw [h2]
      have h7 : 0 ≤ F v * (e : ℤ) := mul_nonneg (hF0 v) (Int.natCast_nonneg _)
      linarith
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h1 v
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hF, Finset.sum_sub_distrib, ← Finset.sum_mul,
    h.sum0, zero_mul] at h2
  have h3 := h.pot
  have h4 : (es : ℤ) ≤ e := by exact_mod_cast hes
  have h5 : (T : ℤ) ≤ ((phiS G S + 2) * e : ℕ) := by
    push_cast
    linarith
  exact_mod_cast h5

/-- **The step bound** of one search with the claimed set `S.V`. -/
theorem steps_le {S : SS n} {a : ℕ} (hI : Inv G S) (h : Good G S a) :
    a ≤ ∑ v ∈ S.V, G.deg v + S.V.card + (phiS G S + 2) * S.V.card * S.V.card := by
  have hfull : ∀ v ∈ exh G S, (cu S v : ℤ) = G.deg v := fun v hv => by
    have h1 := (Finset.mem_filter.1 hv).2
    have h2 : cu S v ≤ G.deg v := hI.cdeg v
    exact_mod_cast le_antisymm h2 h1
  have hsub : ∀ v, (uin G (cu S) v : ℤ) - G.deg v ≤ ((uin G (cu S) v - G.deg v : ℕ) : ℤ) := fun v => by
    omega
  have key : ∃ T, T ≤ (phiS G S + 2) * (exh G S).card ∧ a ≤ budget S T := by
    rcases h with ⟨β, w, T, es, x, h⟩ | ⟨β, w, T, h⟩
    · refine ⟨T, core_bound h.core h.les x fun v hv => ?_, h.time⟩
      have h1 := h.bal v
      have h2 := hfull v hv
      have h3 := hsub v
      have h4 : (0 : ℤ) ≤ if v = S.y then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · obtain ⟨ρ, -, h2⟩ := h.time
      refine ⟨T, core_bound h.core le_rfl S.y fun v hv => ?_, by omega⟩
      have h1 := h.bal v
      have h2 := hfull v hv
      have h3 := hsub v
      have h4 : (0 : ℤ) ≤ if v = S.y then 1 else 0 := by split_ifs <;> norm_num
      linarith
  obtain ⟨T, h1, h2⟩ := key
  have h3 : ∑ v, cu S v ≤ ∑ v ∈ S.V, G.deg v := by
    rw [← Finset.sum_subset (f := cu S) (Finset.subset_univ S.V) fun v _ hv => hI.cz v hv]
    exact Finset.sum_le_sum fun v _ => hI.cdeg v
  have h4 : (exh G S).card ≤ S.V.card := Finset.card_filter_le _ _
  have h5 : T * S.V.card ≤ (phiS G S + 2) * S.V.card * S.V.card :=
    Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h4))
  unfold budget at h2
  rw [hI.c_eq] at h2
  omega

end

end MobilityMatters.Survey.Dispersion.DirectedDeficiency

#print axioms MobilityMatters.Survey.Dispersion.DirectedDeficiency.inv_step
#print axioms MobilityMatters.Survey.Dispersion.DirectedDeficiency.steps_le
