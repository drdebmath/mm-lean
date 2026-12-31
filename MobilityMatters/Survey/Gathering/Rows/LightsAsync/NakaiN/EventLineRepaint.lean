module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineInner

@[expose] public section

/-!
# Repaint the ends of an endpoints-and-midpoint line from E to S to M

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Lemmas 20–21, pp. 28–29 | `event_line_repaint` | PROVED |

The points are `A`, `m = (2)⁻¹ • (A + B)`, `B`. Invariant (`ElrInv`, preserved by every event
while some end robot is not M): every robot is at `A`, `B` or `m` with stop = position, the
robots at `m` show E, a held Look snapshots the position with destination the position and a
colour that is the robot's own or its successor in E → S → M (E at `m`), all three points stay
occupied, and if some robot shows or holds M then no end robot shows E. Then the support has
ends `{A, B}`, inner point `m` showing only E, and its colours are `{E}`, `{S, E}` or
`{S, M, E}` (`elr_out`): `lumiN` keeps `(E, m)` at `m`, turns an end E into S, an end S into M
exactly when no end shows E, and keeps M. Termination: the rank of a robot's colour and of its
pending colour never decrease (`elr_lev_step`), so they are eventually constant; after that an
idle Look (fairness, `elg_idle_look`) shows that no end robot is E, and then that an end robot
S would turn M, a contradiction (`elr_never`). The first time `U` (`Nat.find`) every end robot
is M satisfies the conclusion (`elr_final`). Event machinery from `EventLineGather` and
`EventLineInner`.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-! ## Colours -/

theorem elr_fin3 : ∀ c : Fin 3, c = cS ∨ c = cM ∨ c = cE := by decide

/-- The colour `c` is `o` or its successor in the order E → S → M. -/
abbrev ElrNext (o c : Fin 3) : Prop := c = o ∨ (o = cE ∧ c = cS) ∨ (o = cS ∧ c = cM)

theorem elr_next_M (c : Fin 3) (h : ElrNext cM c) : c = cM := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem elr_next_E (o : Fin 3) (h : ElrNext o cE) : o = cE := by
  rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact h.symm
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The rank of a colour in the order E → S → M. -/
def elrLev (c : Fin 3) : ℕ := (c.val + 1) % 3

theorem elrLev_le : ∀ c : Fin 3, elrLev c ≤ 2 := by decide

theorem elrLev_inj : ∀ a b : Fin 3, elrLev a = elrLev b → a = b := by decide

theorem elr_lev_mono (o c : Fin 3) (h : ElrNext o c) : elrLev o ≤ elrLev c := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact le_of_eq (congrArg elrLev h.symm)
  · rw [h1, h2]; decide
  · rw [h1, h2]; decide

theorem elr_neq {s t : Finset (Fin 3)} (c : Fin 3) (hs : c ∈ s) (ht : c ∉ t) : ¬ s = t :=
  fun h => ht (by rw [← h]; exact hs)

theorem elr_cs (s : Finset (Fin 3)) (hE : cE ∈ s) :
    (cS ∉ s → cM ∉ s → s = {cE}) ∧ (cS ∈ s → cM ∉ s → s = {cS, cE}) ∧
      (cS ∈ s → cM ∈ s → s = {cS, cM, cE}) := by
  refine ⟨fun hS hM => ?_, fun hS hM => ?_, fun hS hM => ?_⟩
  · ext c
    simp only [Finset.mem_singleton]
    constructor
    · intro hc
      rcases elr_fin3 c with h | h | h
      · rw [h] at hc; exact absurd hc hS
      · rw [h] at hc; exact absurd hc hM
      · exact h
    · intro h; rw [h]; exact hE
  · ext c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hc
      rcases elr_fin3 c with h | h | h
      · exact Or.inl h
      · rw [h] at hc; exact absurd hc hM
      · exact Or.inr h
    · rintro (h | h)
      · rw [h]; exact hS
      · rw [h]; exact hE
  · ext c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro _
      exact elr_fin3 c
    · rintro (h | h | h)
      · rw [h]; exact hS
      · rw [h]; exact hM
      · rw [h]; exact hE

theorem elr_card_ne (s : Finset P) (p : P → Prop) {inst : DecidablePred p} {x y : P}
    (hx : x ∈ s) (hy : y ∈ s) (hpx : p x) (hpy : p y) (hne : x ≠ y) :
    (s.filter p).card ≠ 1 :=
  (Finset.one_lt_card.2 ⟨x, Finset.mem_filter.2 ⟨hx, hpx⟩, y,
    Finset.mem_filter.2 ⟨hy, hpy⟩, hne⟩).ne'

/-! ## The three branches of `lumiN` met on `{A, m, B}` -/

theorem elr_lE (S : Sp) (h : colset S = {cE}) (hk : (pts S).card = 3)
    (hin : ∀ y ∈ innerPts S, y = mid S) (x : P) (o : Fin 3) (tb : Bool) :
    (x ∈ ends S → lumiN S x o tb = (cS, x)) ∧ (x ∉ ends S → lumiN S x o tb = (o, x)) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := eli_ns S h
  have hk1 : ¬ (pts S).card = 1 := by omega
  have hk2 : ¬ (pts S).card = 2 := by omega
  constructor
  · intro hx
    unfold lumiN
    dsimp only
    simp only [n1, n2, n3, n4, n5, ↓reduceIte]
    simp only [h, hk1, hk2, eq_true hin, hx, eq_self, ↓reduceIte]
  · intro hx
    unfold lumiN
    dsimp only
    simp only [n1, n2, n3, n4, n5, ↓reduceIte]
    simp only [h, hk1, hk2, eq_true hin, hx, eq_self, ↓reduceIte]

theorem elr_lSE (S : Sp) (h : colset S = {cS, cE}) (hk : (pts S).card = 3)
    (hin : ∀ y ∈ innerPts S, colsAt S y = {cE}) (x : P) (o : Fin 3) (tb : Bool) :
    lumiN S x o tb = if 1 < num S cE ∧ x ∈ ends S ∧ o = cE then (cS, x)
      else if (∀ y ∈ ends S, colsAt S y = {cS}) ∧ o = cS then (cM, x) else (o, x) := by
  have hE : cE ∈ colset S := by rw [h]; simp
  have n1 : ¬ colset S = {cS} :=
    elr_neq cE hE (by simp only [Finset.mem_singleton]; decide)
  have n2 : ¬ colset S = {cS, cM} :=
    elr_neq cE hE (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide)
  have hk2 : ¬ (pts S).card = 2 := by omega
  unfold lumiN
  dsimp only
  simp only [n1, n2, ↓reduceIte]
  simp only [h, hk2, eq_true hk, eq_true hin, and_self, eq_self, ↓reduceIte]

theorem elr_lSME (S : Sp) (h : colset S = {cS, cM, cE}) (x : P) (o : Fin 3) (tb : Bool)
    (hc : ¬ (((pts S).filter fun y => cS ∈ colsAt S y ∨ cE ∈ colsAt S y).card = 1 ∧ o = cS)) :
    lumiN S x o tb = if (pts S).card = 3 ∧ (∀ y ∈ innerPts S, colsAt S y = {cE}) ∧
        x ∈ ends S ∧ o = cS ∧ (∀ y ∈ ends S, cE ∉ colsAt S y) then (cM, x) else (o, x) := by
  have hS : cS ∈ colset S := by rw [h]; simp
  have hM : cM ∈ colset S := by rw [h]; simp
  have hE : cE ∈ colset S := by rw [h]; simp
  have n1 : ¬ colset S = {cS} :=
    elr_neq cM hM (by simp only [Finset.mem_singleton]; decide)
  have n2 : ¬ colset S = {cS, cM} :=
    elr_neq cE hE (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide)
  have n3 : ¬ colset S = {cS, cE} :=
    elr_neq cM hM (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide)
  have n4 : ¬ colset S = {cM} :=
    elr_neq cS hS (by simp only [Finset.mem_singleton]; decide)
  have n5 : ¬ colset S = {cM, cE} :=
    elr_neq cS hS (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide)
  have n6 : ¬ colset S = {cE} :=
    elr_neq cS hS (by simp only [Finset.mem_singleton]; decide)
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, n5, n6, eq_false hc, eq_self, ↓reduceIte]

/-! ## The invariant -/

/-- The per-robot part of the invariant. -/
abbrev ElrRI {n : ℕ} (A B m : P) (g : NState n) (i : Fin n) : Prop :=
  (g.pos i = A ∨ g.pos i = B ∨ g.pos i = m) ∧ eventStop g i = g.pos i ∧
  (g.pos i = m → g.lt i = cE) ∧
  ∀ τ cf r, g.ph i = .looked τ cf r →
    (cf i).1 = g.pos i ∧ r.2 = g.pos i ∧ ElrNext (g.lt i) r.1 ∧ (g.pos i = m → r.1 = cE)

/-- Some robot shows M or holds an M outcome. -/
abbrev ElrHasM {n : ℕ} (g : NState n) : Prop :=
  ∃ i, g.lt i = cM ∨ ∃ τ cf r, g.ph i = .looked τ cf r ∧ r.1 = cM

/-- The invariant of the repaint phase. -/
abbrev ElrInv {n : ℕ} (A B m : P) (g : NState n) : Prop :=
  (∀ i, ElrRI A B m g i) ∧ (∃ a, g.pos a = A) ∧ (∃ b, g.pos b = B) ∧ (∃ c, g.pos c = m) ∧
    (ElrHasM g → ∀ i, g.lt i = cE → g.pos i = m)

/-- Every end robot is M. -/
def ElrDone {n : ℕ} (m : P) (g : NState n) : Prop := ∀ i, g.pos i ≠ m → g.lt i = cM

/-- What a legal Look outcome looks like under the invariant. -/
abbrev ElrOut {n : ℕ} (m : P) (g : NState n) (i : Fin n) (r : Fin 3 × P) : Prop :=
  r.2 = g.pos i ∧ ElrNext (g.lt i) r.1 ∧ (g.pos i = m → r.1 = cE) ∧
    (r.1 = cM → ∀ k, g.lt k = cE → g.pos k = m) ∧
    (g.pos i ≠ m → g.lt i = cE → r.1 = cS) ∧
    (g.pos i ≠ m → g.lt i = cS → (∀ k, g.lt k = cE → g.pos k = m) → r.1 = cM)

theorem elr_keep_mid {n : ℕ} {A B m : P} {g : NState n} (hI : ElrInv A B m g) {i : Fin n}
    (hpm : g.pos i = m) : ElrOut m g i (g.lt i, g.pos i) := by
  have hlt : g.lt i = cE := (hI.1 i).2.2.1 hpm
  exact ⟨rfl, Or.inl rfl, fun _ => hlt, fun h => absurd (hlt.symm.trans h) (by decide),
    fun h => absurd hpm h, fun h => absurd hpm h⟩

theorem elr_keep_M {n : ℕ} {A B m : P} {g : NState n} (hI : ElrInv A B m g) {i : Fin n}
    (hM : g.lt i = cM) : ElrOut m g i (g.lt i, g.pos i) :=
  ⟨rfl, Or.inl rfl, fun h => (hI.1 i).2.2.1 h, fun _ => hI.2.2.2.2 ⟨i, Or.inl hM⟩,
    fun _ h => absurd (hM.symm.trans h) (by decide),
    fun _ h => absurd (hM.symm.trans h) (by decide)⟩

theorem elr_toS {n : ℕ} {m : P} {g : NState n} {i : Fin n} (hpm : g.pos i ≠ m)
    (hlt : g.lt i = cE) : ElrOut m g i (cS, g.pos i) :=
  ⟨rfl, Or.inr (Or.inl ⟨hlt, rfl⟩), fun h => absurd h hpm,
    fun h => absurd (show cS = cM from h) (by decide), fun _ _ => rfl,
    fun _ h => absurd (hlt.symm.trans h) (by decide)⟩

theorem elr_toM {n : ℕ} {m : P} {g : NState n} {i : Fin n} (hpm : g.pos i ≠ m)
    (hlt : g.lt i = cS) (hno : ∀ k, g.lt k = cE → g.pos k = m) : ElrOut m g i (cM, g.pos i) :=
  ⟨rfl, Or.inr (Or.inr ⟨hlt, rfl⟩), fun h => absurd h hpm, fun _ => hno,
    fun _ h => absurd (h.symm.trans hlt) (by decide), fun _ _ _ => rfl⟩

theorem elr_stayS {n : ℕ} {m : P} {g : NState n} {i : Fin n} (hpm : g.pos i ≠ m)
    (hlt : g.lt i = cS) (hyes : ¬ ∀ k, g.lt k = cE → g.pos k = m) :
    ElrOut m g i (g.lt i, g.pos i) :=
  ⟨rfl, Or.inl rfl, fun h => absurd h hpm, fun h => absurd (hlt.symm.trans h) (by decide),
    fun _ h => absurd (hlt.symm.trans h) (by decide), fun _ _ h => absurd h hyes⟩

/-! ## The support under the invariant -/

/-- The ends of points on a segment containing both its ends. -/
theorem elr_ends {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n}
    (hseg : ∀ k, g.pos k ∈ segment ℝ A B) (ha : ∃ a, g.pos a = A) (hb : ∃ b, g.pos b = B) :
    ends (eventSupport g) = {A, B} := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hApts : A ∈ pts (eventSupport g) := (elg_mem_pts g A).2 ⟨a, ha⟩
  have hBpts : B ∈ pts (eventSupport g) := (elg_mem_pts g B).2 ⟨b, hb⟩
  have hseg' : ∀ z ∈ pts (eventSupport g), z ∈ segment ℝ A B := fun z hz => by
    obtain ⟨k, rfl⟩ := (elg_mem_pts g z).1 hz
    exact hseg k
  ext x
  simp only [ends, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hno⟩
    by_contra hne
    exact hno ⟨A, hApts, B, hBpts, (⟨mem_segment_iff_wbtw.1 (hseg' x hx),
      fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩ : Wbtw ℝ A x B ∧ x ≠ A ∧ x ≠ B)⟩
  · rintro (h | h)
    · rw [h]
      refine ⟨hApts, ?_⟩
      rintro ⟨y, hy, z, hz, hs⟩
      rcases eli_ext hAB (hseg' y hy) (hseg' z hz) (mem_segment_iff_wbtw.2 hs.1) with h1 | h1
      · exact hs.2.1 h1.symm
      · exact hs.2.2 h1.symm
    · rw [h]
      refine ⟨hBpts, ?_⟩
      rintro ⟨y, hy, z, hz, hs⟩
      rcases eli_extB hAB (hseg' y hy) (hseg' z hz) (mem_segment_iff_wbtw.2 hs.1) with h1 | h1
      · exact hs.2.1 h1.symm
      · exact hs.2.2 h1.symm

theorem elr_supp {n : ℕ} {A B m : P} (hAB : A ≠ B) (hm : m = (2 : ℝ)⁻¹ • (A + B))
    {g : NState n} (hI : ElrInv A B m g) :
    pts (eventSupport g) = {A, m, B} ∧ ends (eventSupport g) = {A, B} ∧
      mid (eventSupport g) = m ∧ innerPts (eventSupport g) = {m} ∧
      colsAt (eventSupport g) m = {cE} ∧ Col (pts (eventSupport g)) := by
  obtain ⟨hmA, hmB⟩ : m ≠ A ∧ m ≠ B := by rw [hm]; exact eli_mid_ne hAB
  have hmAB : m ∈ segment ℝ A B := by
    rw [hm]
    refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_add]
  obtain ⟨hR, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, -⟩ := hI
  have hseg : ∀ k, g.pos k ∈ segment ℝ A B := fun k => by
    rcases (hR k).1 with h | h | h
    · rw [h]; exact left_mem_segment ℝ A B
    · rw [h]; exact right_mem_segment ℝ A B
    · rw [h]; exact hmAB
  have hends : ends (eventSupport g) = {A, B} := elr_ends hAB hseg ⟨a, ha⟩ ⟨b, hb⟩
  have hpts : pts (eventSupport g) = {A, m, B} := by
    ext x
    rw [elg_mem_pts]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      rcases (hR k).1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact ⟨a, ha.trans h.symm⟩
      · exact ⟨c, hc.trans h.symm⟩
      · exact ⟨b, hb.trans h.symm⟩
  refine ⟨hpts, hends, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    unfold mid
    rw [hends]
    simp [MobilityMatters.Variants.Gathering.ThreeColourWitness.centre, Finset.card_pair hAB,
      Finset.sum_pair hAB]
  · ext y
    simp only [innerPts, Finset.mem_sdiff, hpts, hends, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with h | h | h
      · exact absurd (Or.inl h) h2
      · exact h
      · exact absurd (Or.inr h) h2
    · intro h
      refine ⟨Or.inr (Or.inl h), ?_⟩
      rintro (h' | h')
      · exact hmA (h.symm.trans h')
      · exact hmB (h.symm.trans h')
  · ext c'
    rw [Finset.mem_singleton, elg_colsAt]
    constructor
    · rintro ⟨k, hk1, rfl⟩
      exact (hR k).2.2.1 hk1
    · intro h
      rw [h]
      exact ⟨c, hc, (hR c).2.2.1 hc⟩
  · apply elg_col_seg (A := A) (B := B)
    intro z hz
    obtain ⟨k, rfl⟩ := (elg_mem_pts g z).1 hz
    exact hseg k

/-- With colours `{S, E}` and no end showing E, both ends show only S. -/
theorem elr_SE_all {n : ℕ} {A B m : P} {g : NState n} (hI : ElrInv A B m g)
    (hcs : colset (eventSupport g) = {cS, cE}) (hends : ends (eventSupport g) = {A, B})
    (hmA : m ≠ A) (hmB : m ≠ B) (hno : ∀ k, g.lt k = cE → g.pos k = m) :
    ∀ y ∈ ends (eventSupport g), colsAt (eventSupport g) y = {cS} := by
  intro y hy
  rw [hends, Finset.mem_insert, Finset.mem_singleton] at hy
  have hym : ∀ k, g.pos k = y → g.pos k ≠ m := fun k hk h' => by
    rcases hy with h | h
    · exact hmA (h'.symm.trans (hk.trans h))
    · exact hmB (h'.symm.trans (hk.trans h))
  have hcol : ∀ k, g.pos k = y → g.lt k = cS := fun k hk => by
    have h := (elg_colset g (g.lt k)).2 ⟨k, rfl⟩
    rw [hcs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact h
    · exact absurd (hno k h) (hym k hk)
  obtain ⟨k0, hk0⟩ : ∃ k, g.pos k = y := by
    rcases hy with h | h
    · obtain ⟨a, ha⟩ := hI.2.1
      exact ⟨a, ha.trans h.symm⟩
    · obtain ⟨b, hb⟩ := hI.2.2.1
      exact ⟨b, hb.trans h.symm⟩
  ext c
  rw [Finset.mem_singleton, elg_colsAt]
  constructor
  · rintro ⟨k, hk1, rfl⟩
    exact hcol k hk1
  · intro h
    rw [h]
    exact ⟨k0, hk0, hcol k0 hk0⟩

/-- If both ends show only S, no end robot is E. -/
theorem elr_SE_noE {n : ℕ} {A B m : P} {g : NState n} (hI : ElrInv A B m g)
    (hends : ends (eventSupport g) = {A, B})
    (hall : ∀ y ∈ ends (eventSupport g), colsAt (eventSupport g) y = {cS}) :
    ∀ k, g.lt k = cE → g.pos k = m := by
  intro k hk
  have hmem : cE ∈ colsAt (eventSupport g) (g.pos k) := (elg_colsAt g _ cE).2 ⟨k, rfl, hk⟩
  rcases (hI.1 k).1 with h | h | h
  · rw [hall (g.pos k) (by rw [hends, h]; simp), Finset.mem_singleton] at hmem
    exact absurd hmem (by decide)
  · rw [hall (g.pos k) (by rw [hends, h]; simp), Finset.mem_singleton] at hmem
    exact absurd hmem (by decide)
  · exact h

/-! ## The legal Look outcomes, by colour set -/

theorem elr_case_E {n : ℕ} {A B m : P} {g : NState n} (hI : ElrInv A B m g) (i : Fin n)
    (b : Bool) (hcs : colset (eventSupport g) = {cE}) (hk : (pts (eventSupport g)).card = 3)
    (hinM : ∀ y ∈ innerPts (eventSupport g), y = mid (eventSupport g))
    (hxe : g.pos i ∈ ends (eventSupport g) ↔ g.pos i ≠ m) :
    ElrOut m g i (lumiN (eventSupport g) (g.pos i) (g.lt i) b) := by
  have hltE : g.lt i = cE := by
    have h := (elg_colset g (g.lt i)).2 ⟨i, rfl⟩
    rw [hcs] at h
    exact Finset.mem_singleton.1 h
  by_cases hpm : g.pos i = m
  · rw [(elr_lE _ hcs hk hinM (g.pos i) (g.lt i) b).2 (fun h => (hxe.1 h) hpm)]
    exact elr_keep_mid hI hpm
  · rw [(elr_lE _ hcs hk hinM (g.pos i) (g.lt i) b).1 (hxe.2 hpm)]
    exact elr_toS hpm hltE

theorem elr_case_SE {n : ℕ} {A B m : P} {g : NState n} (hI : ElrInv A B m g) (i : Fin n)
    (b : Bool) (hcs : colset (eventSupport g) = {cS, cE})
    (hk : (pts (eventSupport g)).card = 3)
    (hinE : ∀ y ∈ innerPts (eventSupport g), colsAt (eventSupport g) y = {cE})
    (hends : ends (eventSupport g) = {A, B}) (hmA : m ≠ A) (hmB : m ≠ B)
    (hmp : m ∈ pts (eventSupport g)) (hmE : cE ∈ colsAt (eventSupport g) m)
    (hxe : g.pos i ∈ ends (eventSupport g) ↔ g.pos i ≠ m) :
    ElrOut m g i (lumiN (eventSupport g) (g.pos i) (g.lt i) b) := by
  have hlt2 : g.lt i = cS ∨ g.lt i = cE := by
    have h := (elg_colset g (g.lt i)).2 ⟨i, rfl⟩
    rw [hcs, Finset.mem_insert, Finset.mem_singleton] at h
    exact h
  rw [elr_lSE _ hcs hk hinE]
  by_cases hpm : g.pos i = m
  · have hx : g.pos i ∉ ends (eventSupport g) := fun h => (hxe.1 h) hpm
    have hlt : g.lt i = cE := (hI.1 i).2.2.1 hpm
    have hoS : ¬ g.lt i = cS := fun h => absurd (hlt.symm.trans h) (by decide)
    simp only [hx, hoS, false_and, and_false, ↓reduceIte]
    exact elr_keep_mid hI hpm
  · have hx : g.pos i ∈ ends (eventSupport g) := hxe.2 hpm
    rcases hlt2 with hlt | hlt
    · have hoE : ¬ g.lt i = cE := fun h => absurd (hlt.symm.trans h) (by decide)
      by_cases hall : ∀ y ∈ ends (eventSupport g), colsAt (eventSupport g) y = {cS}
      · simp only [hoE, and_false, eq_true hall, eq_true hlt, and_self, ↓reduceIte]
        exact elr_toM hpm hlt (elr_SE_noE hI hends hall)
      · simp only [hoE, and_false, hall, false_and, ↓reduceIte]
        exact elr_stayS hpm hlt (fun hno => hall (elr_SE_all hI hcs hends hmA hmB hno))
    · have h1 : 1 < num (eventSupport g) cE := by
        unfold num
        exact Finset.one_lt_card.2 ⟨g.pos i, Finset.mem_filter.2
          ⟨(elg_mem_pts g _).2 ⟨i, rfl⟩, (elg_colsAt g _ _).2 ⟨i, rfl, hlt⟩⟩, m,
          Finset.mem_filter.2 ⟨hmp, hmE⟩, hpm⟩
      simp only [eq_true h1, eq_true hx, eq_true hlt, and_self, ↓reduceIte]
      exact elr_toS hpm hlt

theorem elr_case_SME {n : ℕ} {A B m : P} {g : NState n} (hI : ElrInv A B m g) (i : Fin n)
    (b : Bool) (hcs : colset (eventSupport g) = {cS, cM, cE})
    (hk : (pts (eventSupport g)).card = 3)
    (hinE : ∀ y ∈ innerPts (eventSupport g), colsAt (eventSupport g) y = {cE})
    (hmp : m ∈ pts (eventSupport g)) (hmE : cE ∈ colsAt (eventSupport g) m)
    (hme : m ∉ ends (eventSupport g))
    (hxe : g.pos i ∈ ends (eventSupport g) ↔ g.pos i ≠ m)
    (hno : ∀ k, g.lt k = cE → g.pos k = m) :
    ElrOut m g i (lumiN (eventSupport g) (g.pos i) (g.lt i) b) := by
  by_cases hpm : g.pos i = m
  · have hlt : g.lt i = cE := (hI.1 i).2.2.1 hpm
    have hx : g.pos i ∉ ends (eventSupport g) := fun h => (hxe.1 h) hpm
    rw [elr_lSME _ hcs (g.pos i) (g.lt i) b (fun h => absurd (hlt.symm.trans h.2) (by decide))]
    simp only [hx, false_and, and_false, ↓reduceIte]
    exact elr_keep_mid hI hpm
  · have hx : g.pos i ∈ ends (eventSupport g) := hxe.2 hpm
    rcases elr_fin3 (g.lt i) with hlt | hlt | hlt
    · have hnoE : ∀ y ∈ ends (eventSupport g), cE ∉ colsAt (eventSupport g) y := by
        intro y hy hmem
        obtain ⟨k, hk1, hk2⟩ := (elg_colsAt g y cE).1 hmem
        have h3 := hno k hk2
        exact hme (by rw [← h3, hk1]; exact hy)
      rw [elr_lSME _ hcs (g.pos i) (g.lt i) b (fun h => absurd h.1
        (elr_card_ne _
          (fun y => cS ∈ colsAt (eventSupport g) y ∨ cE ∈ colsAt (eventSupport g) y)
          ((elg_mem_pts g _).2 ⟨i, rfl⟩) hmp (Or.inl ((elg_colsAt g _ _).2 ⟨i, rfl, hlt⟩))
          (Or.inr hmE) hpm))]
      simp only [eq_true hk, eq_true hinE, eq_true hx, eq_true hlt, eq_true hnoE, and_self,
        ↓reduceIte]
      exact elr_toM hpm hlt hno
    · have hoS : ¬ g.lt i = cS := fun h => absurd (hlt.symm.trans h) (by decide)
      rw [elr_lSME _ hcs (g.pos i) (g.lt i) b (fun h => absurd h.2 hoS)]
      simp only [hoS, false_and, and_false, ↓reduceIte]
      exact elr_keep_M hI hlt
    · exact absurd (hno i hlt) hpm

/-- **The legal outcomes** while some end robot is not M. -/
theorem elr_out {n : ℕ} {A B m : P} (hAB : A ≠ B) (hm : m = (2 : ℝ)⁻¹ • (A + B))
    {g : NState n} (hI : ElrInv A B m g) (hnd : ¬ ElrDone m g) (i : Fin n) (b : Bool)
    (r : Fin 3 × P) (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) : ElrOut m g i r := by
  obtain ⟨hpts, hends, hmid, hinner, hcm, hcol⟩ := elr_supp hAB hm hI
  obtain ⟨hmA, hmB⟩ : m ≠ A ∧ m ≠ B := by rw [hm]; exact eli_mid_ne hAB
  unfold Out4 at h
  simp only [hcol, ↓reduceIte] at h
  rw [h]
  have hk : (pts (eventSupport g)).card = 3 := by
    rw [hpts]; exact Finset.card_eq_three.2 ⟨A, m, B, hmA.symm, hAB, hmB, rfl⟩
  have hinM : ∀ y ∈ innerPts (eventSupport g), y = mid (eventSupport g) := by
    intro y hy
    rw [hinner, Finset.mem_singleton] at hy
    rw [hy, hmid]
  have hinE : ∀ y ∈ innerPts (eventSupport g), colsAt (eventSupport g) y = {cE} := by
    intro y hy
    rw [hinner, Finset.mem_singleton] at hy
    rw [hy, hcm]
  have hmp : m ∈ pts (eventSupport g) := by rw [hpts]; simp
  have hmE : cE ∈ colsAt (eventSupport g) m := by rw [hcm]; simp
  have hme : m ∉ ends (eventSupport g) := by
    rw [hends, Finset.mem_insert, Finset.mem_singleton]
    rintro (h' | h')
    · exact hmA h'
    · exact hmB h'
  have hxe : g.pos i ∈ ends (eventSupport g) ↔ g.pos i ≠ m := by
    rw [hends, Finset.mem_insert, Finset.mem_singleton]
    rcases (hI.1 i).1 with h' | h' | h'
    · rw [h']; exact ⟨fun _ => hmA.symm, fun _ => Or.inl rfl⟩
    · rw [h']; exact ⟨fun _ => hmB.symm, fun _ => Or.inr rfl⟩
    · rw [h']
      refine ⟨fun h2 => ?_, fun h2 => absurd rfl h2⟩
      rcases h2 with h2 | h2
      · exact absurd h2 hmA
      · exact absurd h2 hmB
  have hcsE : cE ∈ colset (eventSupport g) := by
    obtain ⟨c, hc⟩ := hI.2.2.2.1
    exact (elg_colset g cE).2 ⟨c, (hI.1 c).2.2.1 hc⟩
  by_cases hM : cM ∈ colset (eventSupport g)
  · have hno : ∀ k, g.lt k = cE → g.pos k = m := by
      obtain ⟨j, hj⟩ := (elg_colset g cM).1 hM
      exact hI.2.2.2.2 ⟨j, Or.inl hj⟩
    have hS : cS ∈ colset (eventSupport g) := by
      obtain ⟨i0, hi0⟩ : ∃ i0, g.pos i0 ≠ m ∧ g.lt i0 ≠ cM := by
        by_contra hc
        exact hnd (fun k hk' => by
          by_contra h'
          exact hc ⟨k, hk', h'⟩)
      refine (elg_colset g cS).2 ⟨i0, ?_⟩
      rcases elr_fin3 (g.lt i0) with h' | h' | h'
      · exact h'
      · exact absurd h' hi0.2
      · exact absurd (hno i0 h') hi0.1
    exact elr_case_SME hI i b ((elr_cs _ hcsE).2.2 hS hM) hk hinE hmp hmE hme hxe hno
  · by_cases hS : cS ∈ colset (eventSupport g)
    · exact elr_case_SE hI i b ((elr_cs _ hcsE).2.1 hS hM) hk hinE hends hmA hmB hmp hmE hxe
    · exact elr_case_E hI i b ((elr_cs _ hcsE).1 hS hM) hk hinM hxe

/-! ## Preservation of the invariant -/

theorem elr_ri_step {n : ℕ} {A B m : P} {g g' : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P} {i : Fin n}
    (hR : ElgR g g' tr out e i) (hI : ElrRI A B m g i)
    (ho : e = .look i → g.ph i = .idle → ElrOut m g i (out i)) :
    ElrRI A B m g' i := by
  obtain ⟨hpos, hstop, hmid, hheld⟩ := hI
  have hp : g'.pos i = g.pos i := eli_pos_keep hR rfl hstop
  have hst : eventStop g' i = g'.pos i := by
    rcases elg_stop_cases hR with h | ⟨he, hidle, h⟩
    · rw [h, hstop, hp]
    · rw [h, (ho he hidle).1, elg_stop_self, hp]
  refine ⟨by rw [hp]; exact hpos, hst, ?_, ?_⟩
  · rcases hR with ⟨_, hl, _⟩ | ⟨_, _, _, hl, _⟩ | ⟨τ, cf, r, hold, _, hl, _⟩ |
      ⟨_, _, _, hl, _⟩ | ⟨_, _, _, hl, _⟩
    · intro h; rw [hl]; exact hmid (hp.symm.trans h)
    · intro h; rw [hl]; exact hmid (hp.symm.trans h)
    · intro h; rw [hl]; exact (hheld τ cf r hold).2.2.2 (hp.symm.trans h)
    · intro h; rw [hl]; exact hmid (hp.symm.trans h)
    · intro h; rw [hl]; exact hmid (hp.symm.trans h)
  · rcases hR with ⟨_, hl, hph⟩ | ⟨he, hidle, _, hl, cf, hcf, hph⟩ |
      ⟨τ, cf, r, hold, _, hl, hph⟩ | ⟨y, hold, _, hl, hph⟩ | ⟨y, hold, _, hl, hph⟩
    · intro τ cf r h
      rw [hph] at h
      rw [hl, hp]
      exact hheld τ cf r h
    · have ho' := ho he hidle
      intro τ' cf' r' h
      rw [hph] at h
      simp only [NPhase.looked.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rw [hl, hp]
      exact ⟨hcf, ho'.1, ho'.2.1, ho'.2.2.1⟩
    · intro τ' cf' r' h
      rw [hph] at h; cases h
    · intro τ' cf' r' h
      rw [hph] at h; cases h
    · intro τ' cf' r' h
      rw [hph] at h; cases h

/-- A robot that is E after an event was E before it. -/
theorem elr_ltE_back {n : ℕ} {A B m : P} {g g' : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P} {i : Fin n}
    (hR : ElgR g g' tr out e i) (hI : ElrRI A B m g i) (h : g'.lt i = cE) : g.lt i = cE := by
  rcases hR with ⟨_, hl, _⟩ | ⟨_, _, _, hl, _⟩ | ⟨τ, cf, r, hold, _, hl, _⟩ |
    ⟨_, _, _, hl, _⟩ | ⟨_, _, _, hl, _⟩
  · rw [← hl]; exact h
  · rw [← hl]; exact h
  · obtain ⟨-, -, hn, -⟩ := hI.2.2.2 τ cf r hold
    rw [hl] at h
    rw [h] at hn
    exact elr_next_E _ hn
  · rw [← hl]; exact h
  · rw [← hl]; exact h

/-- A new M (shown or held) comes from an old one or from a Look that saw no end E. -/
theorem elr_hasM_step {n : ℕ} {m : P} {g g' : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P} {j : Fin n}
    (hR : ElgR g g' tr out e j)
    (ho : e = .look j → g.ph j = .idle → ElrOut m g j (out j))
    (hj : g'.lt j = cM ∨ ∃ τ cf r, g'.ph j = .looked τ cf r ∧ r.1 = cM) :
    ElrHasM g ∨ ∀ k, g.lt k = cE → g.pos k = m := by
  rcases hR with ⟨_, hl, hph⟩ | ⟨he, hidle, _, hl, cf, _, hph⟩ |
    ⟨τ, cf, r, hold, _, hl, hph⟩ | ⟨y, _, _, hl, hph⟩ | ⟨y, _, _, hl, hph⟩
  · left
    rw [hl, hph] at hj
    exact ⟨j, hj⟩
  · rcases hj with h | ⟨τ', cf', r', h, hr⟩
    · left
      rw [hl] at h
      exact ⟨j, Or.inl h⟩
    · right
      rw [hph] at h
      simp only [NPhase.looked.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact (ho he hidle).2.2.2.1 hr
  · rcases hj with h | ⟨τ', cf', r', h, -⟩
    · left
      rw [hl] at h
      exact ⟨j, Or.inr ⟨τ, cf, r, hold, h⟩⟩
    · rw [hph] at h; cases h
  · rcases hj with h | ⟨τ', cf', r', h, -⟩
    · left
      rw [hl] at h
      exact ⟨j, Or.inl h⟩
    · rw [hph] at h; cases h
  · rcases hj with h | ⟨τ', cf', r', h, -⟩
    · left
      rw [hl] at h
      exact ⟨j, Or.inl h⟩
    · rw [hph] at h; cases h

theorem elr_inv_step {n : ℕ} {A B m : P} {g : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P}
    (hI : ElrInv A B m g) (ho : ∀ i, e = .look i → g.ph i = .idle → ElrOut m g i (out i)) :
    ElrInv A B m (eventStep g tr out e) := by
  obtain ⟨hR, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, hG⟩ := hI
  have hkeep : ∀ k, (eventStep g tr out e).pos k = g.pos k := fun k =>
    eli_pos_keep (elg_r_step g tr out e k) rfl (hR k).2.1
  refine ⟨fun i => elr_ri_step (elg_r_step g tr out e i) (hR i) (ho i),
    ⟨a, by rw [hkeep, ha]⟩, ⟨b, by rw [hkeep, hb]⟩, ⟨c, by rw [hkeep, hc]⟩, ?_⟩
  intro hM k hk
  rw [hkeep]
  have hk0 : g.lt k = cE := elr_ltE_back (elg_r_step g tr out e k) (hR k) hk
  obtain ⟨j, hj⟩ := hM
  rcases elr_hasM_step (elg_r_step g tr out e j) (ho j) hj with h | h
  · exact hG h k hk0
  · exact h k hk0

theorem elr_hout {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (hAB : A ≠ B) (hm : m = (2 : ℝ)⁻¹ • (A + B))
    (t : ℕ) (hI : ElrInv A B m (g t)) (hnd : ¬ ElrDone m (g t)) (i : Fin n) :
    ev t = .look i → (g t).ph i = .idle → ElrOut m (g t) i (out t i) := by
  intro he hidle
  obtain ⟨b, hb⟩ := hr.legalLook t i he hidle
  exact elr_out hAB hm hI hnd i b _ hb

/-! ## Monotone colour ranks and termination -/

/-- The colour a robot will show after its pending Compute. -/
def elrEff {n : ℕ} (g : NState n) (i : Fin n) : Fin 3 :=
  match g.ph i with
  | .idle => g.lt i
  | .looked _ _ r => r.1
  | .moving _ => g.lt i

theorem elrEff_idle {n : ℕ} {g : NState n} {i : Fin n} (h : g.ph i = .idle) :
    elrEff g i = g.lt i := by
  unfold elrEff; simp only [h]

theorem elrEff_looked {n : ℕ} {g : NState n} {i : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3}
    {r : Fin 3 × P} (h : g.ph i = .looked τ cf r) : elrEff g i = r.1 := by
  unfold elrEff; simp only [h]

theorem elrEff_moving {n : ℕ} {g : NState n} {i : Fin n} {y : P} (h : g.ph i = .moving y) :
    elrEff g i = g.lt i := by
  unfold elrEff; simp only [h]

theorem elrEff_congr {n : ℕ} {g g' : NState n} {i : Fin n} (hl : g'.lt i = g.lt i)
    (hph : g'.ph i = g.ph i) : elrEff g' i = elrEff g i := by
  rcases h : g.ph i with _ | ⟨τ, cf, r⟩ | y
  · rw [elrEff_idle (hph.trans h), elrEff_idle h, hl]
  · rw [elrEff_looked (hph.trans h), elrEff_looked h]
  · rw [elrEff_moving (hph.trans h), elrEff_moving h, hl]

theorem elr_lev_step {n : ℕ} {A B m : P} {g g' : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P} {i : Fin n}
    (hR : ElgR g g' tr out e i) (hI : ElrRI A B m g i)
    (ho : e = .look i → g.ph i = .idle → ElrOut m g i (out i)) :
    elrLev (g.lt i) ≤ elrLev (g'.lt i) ∧ elrLev (elrEff g i) ≤ elrLev (elrEff g' i) := by
  rcases hR with ⟨_, hl, hph⟩ | ⟨he, hidle, _, hl, cf, _, hph⟩ |
    ⟨τ, cf, r, hold, _, hl, hph⟩ | ⟨y, hold, _, hl, hph⟩ | ⟨y, hold, _, hl, hph⟩
  · rw [hl, elrEff_congr hl hph]
    exact ⟨le_refl _, le_refl _⟩
  · rw [hl, elrEff_idle hidle, elrEff_looked hph]
    exact ⟨le_refl _, elr_lev_mono _ _ (ho he hidle).2.1⟩
  · obtain ⟨-, -, hn, -⟩ := hI.2.2.2 τ cf r hold
    rw [hl, elrEff_looked hold, elrEff_moving hph, hl]
    exact ⟨elr_lev_mono _ _ hn, le_refl _⟩
  · rw [hl, elrEff_moving hold, elrEff_moving hph, hl]
    exact ⟨le_refl _, le_refl _⟩
  · rw [hl, elrEff_moving hold, elrEff_idle hph, hl]
    exact ⟨le_refl _, le_refl _⟩

theorem elr_look_eff {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (t : ℕ)
    (i : Fin n) (he : ev t = .look i) (hidle : (g t).ph i = .idle) :
    elrEff (g t) i = (g t).lt i ∧ elrEff (g (t + 1)) i = (out t i).1 := by
  refine ⟨elrEff_idle hidle, ?_⟩
  have hph : (g (t + 1)).ph i = .looked (tr t i) (eventSnap (g t)) (out t i) := by
    rw [hr.step t, he]
    simp only [eventStep, hidle]
    exact Function.update_self _ _ _
  exact elrEff_looked hph

/-- A bounded monotone sequence of naturals is eventually constant. -/
theorem elr_stab (f : ℕ → ℕ) (T b : ℕ) (hmono : ∀ t, T ≤ t → f t ≤ f (t + 1))
    (hb : ∀ t, f t ≤ b) : ∃ u ≥ T, ∀ t, u ≤ t → f (t + 1) = f t := by
  have hmono' : ∀ u, T ≤ u → ∀ j, f u ≤ f (u + j) := by
    intro u hu j
    induction j with
    | zero => exact le_refl _
    | succ j ih => exact le_trans ih (hmono (u + j) (by omega))
  have key : ∀ N u, T ≤ u → b - f u ≤ N → ∃ v ≥ u, ∀ t, v ≤ t → f (t + 1) = f t := by
    intro N
    induction N with
    | zero =>
      intro u hu hN
      refine ⟨u, le_refl u, fun t ht => ?_⟩
      have h1 := hmono t (by omega)
      have h2 := hb (t + 1)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
      have h3 := hmono' u hu j
      omega
    | succ N ih =>
      intro u hu hN
      by_cases h : ∀ t, u ≤ t → f (t + 1) = f t
      · exact ⟨u, le_refl u, h⟩
      · obtain ⟨t, ht, hne⟩ : ∃ t, u ≤ t ∧ f (t + 1) ≠ f t := by
          by_contra hc
          exact h (fun t ht => by
            by_contra h'
            exact hc ⟨t, ht, h'⟩)
        have h1 := hmono t (by omega)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
        have h3 := hmono' u hu j
        obtain ⟨v, hv, hv'⟩ := ih (u + j + 1) (by omega) (by omega)
        exact ⟨v, by omega, hv'⟩
  obtain ⟨v, hv, hv'⟩ := key b T le_rfl (by omega)
  exact ⟨v, hv, hv'⟩

/-- The phase cannot last forever. -/
theorem elr_never {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (hAB : A ≠ B) (hm : m = (2 : ℝ)⁻¹ • (A + B)) (T : ℕ)
    (hInv : ∀ t, T ≤ t → ElrInv A B m (g t)) (hnd : ∀ t, T ≤ t → ¬ ElrDone m (g t)) :
    False := by
  have hout : ∀ t, T ≤ t → ∀ i, ev t = .look i → (g t).ph i = .idle →
      ElrOut m (g t) i (out t i) := fun t ht i =>
    elr_hout hr hAB hm t (hInv t ht) (hnd t ht) i
  have hlev : ∀ t, T ≤ t → ∀ k, elrLev ((g t).lt k) ≤ elrLev ((g (t + 1)).lt k) ∧
      elrLev (elrEff (g t) k) ≤ elrLev (elrEff (g (t + 1)) k) := fun t ht k =>
    elr_lev_step (elg_R hr t k) ((hInv t ht).1 k) (hout t ht k)
  have hpos : ∀ j k, (g (T + j)).pos k = (g T).pos k := by
    intro j k
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (eli_pos_keep (elg_R hr (T + j) k) rfl ((hInv (T + j) (by omega)).1 k).2.1).trans ih
  have hpos' : ∀ t, T ≤ t → ∀ k, (g t).pos k = (g T).pos k := fun t ht k => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hpos j k
  choose u hu using fun k => elr_stab
    (fun t => elrLev ((g t).lt k) + elrLev (elrEff (g t) k)) T 4
    (fun t ht => by
      show elrLev ((g t).lt k) + elrLev (elrEff (g t) k) ≤
        elrLev ((g (t + 1)).lt k) + elrLev (elrEff (g (t + 1)) k)
      obtain ⟨h1, h2⟩ := hlev t ht k
      omega)
    (fun t => by
      show elrLev ((g t).lt k) + elrLev (elrEff (g t) k) ≤ 4
      have h1 := elrLev_le ((g t).lt k)
      have h2 := elrLev_le (elrEff (g t) k)
      omega)
  obtain ⟨U, hU⟩ : ∃ U, U = T + Finset.univ.sup u := ⟨_, rfl⟩
  have huU : ∀ k, u k ≤ U := fun k => by
    have := Finset.le_sup (f := u) (Finset.mem_univ k)
    omega
  have hTU : T ≤ U := by omega
  have hstep : ∀ t, U ≤ t → ∀ k, (g (t + 1)).lt k = (g t).lt k ∧
      elrEff (g (t + 1)) k = elrEff (g t) k := by
    intro t ht k
    have h1 : elrLev ((g (t + 1)).lt k) + elrLev (elrEff (g (t + 1)) k) =
        elrLev ((g t).lt k) + elrLev (elrEff (g t) k) := (hu k).2 t (le_trans (huU k) ht)
    obtain ⟨h2, h3⟩ := hlev t (by omega) k
    exact ⟨elrLev_inj _ _ (by omega), elrLev_inj _ _ (by omega)⟩
  have hltU : ∀ j k, (g (U + j)).lt k = (g U).lt k := by
    intro j k
    induction j with
    | zero => rfl
    | succ j ih => exact (hstep (U + j) (by omega) k).1.trans ih
  have hlt' : ∀ t, U ≤ t → ∀ k, (g t).lt k = (g U).lt k := fun t ht k => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hltU j k
  have hnoE : ∀ t, U ≤ t → ∀ k, (g t).lt k = cE → (g t).pos k = m := by
    intro t ht k hk
    by_contra hp
    obtain ⟨t1, ht1, he, hidle⟩ := elg_idle_look hr k t
    have ho := hout t1 (by omega) k he hidle
    have hlt1 : (g t1).lt k = cE := by rw [hlt' t1 (by omega), ← hlt' t ht, hk]
    have hp1 : (g t1).pos k ≠ m := by
      rw [hpos' t1 (by omega), ← hpos' t (by omega)]; exact hp
    have hS : (out t1 k).1 = cS := ho.2.2.2.2.1 hp1 hlt1
    obtain ⟨e1, e2⟩ := elr_look_eff hr t1 k he hidle
    have heq := (hstep t1 (by omega) k).2
    rw [e2, e1, hlt1, hS] at heq
    exact absurd heq (by decide)
  obtain ⟨i0, hi0p, hi0l⟩ : ∃ i0, (g U).pos i0 ≠ m ∧ (g U).lt i0 ≠ cM := by
    by_contra hc
    exact hnd U hTU (fun k hk => by
      by_contra h'
      exact hc ⟨k, hk, h'⟩)
  obtain ⟨t1, ht1, he, hidle⟩ := elg_idle_look hr i0 U
  have ho := hout t1 (by omega) i0 he hidle
  have hp1 : (g t1).pos i0 ≠ m := by
    rw [hpos' t1 (by omega), ← hpos' U hTU]; exact hi0p
  obtain ⟨e1, e2⟩ := elr_look_eff hr t1 i0 he hidle
  have heq := (hstep t1 ht1 i0).2
  rw [e2, e1] at heq
  rcases elr_fin3 ((g t1).lt i0) with h | h | h
  · have hM := ho.2.2.2.2.2 hp1 h (hnoE t1 ht1)
    rw [hM, h] at heq
    exact absurd heq (by decide)
  · exact hi0l ((hlt' t1 ht1 i0).symm.trans h)
  · exact hp1 (hnoE t1 ht1 i0 h)

/-! ## Start and end of the phase -/

theorem elr_init {n : ℕ} {A B m : P} {g : NState n} (hE : CleanE g)
    (hpts : eventPoints g = {A, m, B}) : ElrInv A B m g := by
  obtain ⟨-, hQ⟩ := hE
  have hstat : ∀ i, eventStop g i = g.pos i := fun i => by
    have hst := (hQ i).2.1
    unfold Stationary at hst
    rcases hph : g.ph i with _ | ⟨τ, cf, r⟩ | y
    · exact elg_es_idle hph
    · simp only [hph] at hst
      rw [elg_es_looked hph, hst.1, hst.2, elg_stop_self]
    · simp only [hph] at hst
      rw [elg_es_moving hph, hst]
  refine ⟨fun i => ⟨?_, hstat i, fun _ => (hQ i).1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h : g.pos i ∈ eventPoints g := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hpts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · intro τ cf r hph
    have hst := (hQ i).2.1
    unfold Stationary at hst
    simp only [hph] at hst
    have hr1 := (hQ i).2.2 τ cf r hph
    exact ⟨hst.1, hst.2, Or.inl (hr1.trans (hQ i).1.symm), fun _ => hr1⟩
  · have hA : A ∈ Finset.univ.image g.pos := by
      show A ∈ eventPoints g
      rw [hpts]; simp
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hA
    exact ⟨a, ha⟩
  · have hB : B ∈ Finset.univ.image g.pos := by
      show B ∈ eventPoints g
      rw [hpts]; simp
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hB
    exact ⟨b, hb⟩
  · have hm : m ∈ Finset.univ.image g.pos := by
      show m ∈ eventPoints g
      rw [hpts]; simp
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hm
    exact ⟨c, hc⟩
  · rintro ⟨j, hj | ⟨τ, cf, r, hph, hr⟩⟩
    · exact absurd ((hQ j).1.symm.trans hj) (by decide)
    · exact absurd (((hQ j).2.2 τ cf r hph).symm.trans hr) (by decide)

/-- When every end robot is M, the line is at rest with the required colours. -/
theorem elr_final {n : ℕ} {A B m : P} {g : NState n}
    (hI : ElrInv A B m g) (hD : ElrDone m g) :
    eventPoints g = {A, m, B} ∧
      ∀ i, Stationary g i ∧ (∀ τ cf r, g.ph i = .looked τ cf r → r.1 = g.lt i) ∧
        (g.pos i = m → g.lt i = cE) ∧ (g.pos i ≠ m → g.lt i = cM) := by
  obtain ⟨hR, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, -⟩ := hI
  refine ⟨?_, fun i => ⟨?_, ?_, (hR i).2.2.1, hD i⟩⟩
  · ext x
    simp only [eventPoints, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rcases (hR i).1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact ⟨a, ha.trans h.symm⟩
      · exact ⟨c, hc.trans h.symm⟩
      · exact ⟨b, hb.trans h.symm⟩
  · exact eli_stat (fun τ cf r h => ⟨((hR i).2.2.2 τ cf r h).1, ((hR i).2.2.2 τ cf r h).2.1⟩)
      (hR i).2.1
  · intro τ cf r h
    obtain ⟨-, -, hn, hmr⟩ := (hR i).2.2.2 τ cf r h
    by_cases hpm : g.pos i = m
    · rw [hmr hpm, (hR i).2.2.1 hpm]
    · have hl := hD i hpm
      rw [hl] at hn ⊢
      exact elr_next_M _ hn

theorem event_line_repaint {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (T : ℕ) (hE : CleanE (g T)) {A B : P} (hAB : A ≠ B)
    (hpts : eventPoints (g T) = {A, (2 : ℝ)⁻¹ • (A + B), B}) :
    ∃ U ≥ T, eventPoints (g U) = {A, (2 : ℝ)⁻¹ • (A + B), B} ∧
      ∀ i, Stationary (g U) i ∧
        (∀ τ cf r, (g U).ph i = .looked τ cf r → r.1 = (g U).lt i) ∧
        ((g U).pos i = (2 : ℝ)⁻¹ • (A + B) → (g U).lt i = cE) ∧
        ((g U).pos i ≠ (2 : ℝ)⁻¹ • (A + B) → (g U).lt i = cM) := by
  obtain ⟨m, hm⟩ : ∃ m : P, m = (2 : ℝ)⁻¹ • (A + B) := ⟨_, rfl⟩
  rw [← hm] at hpts ⊢
  have h0 : ElrInv A B m (g T) := elr_init hE hpts
  have hstep : ∀ t, ElrInv A B m (g t) → ¬ ElrDone m (g t) → ElrInv A B m (g (t + 1)) := by
    intro t hI hnd
    rw [hr.step t]
    exact elr_inv_step hI (elr_hout hr hAB hm t hI hnd)
  have hex : ∃ k, ElrDone m (g (T + k)) := by
    by_contra hno
    have hnd : ∀ t, T ≤ t → ¬ ElrDone m (g t) := fun t ht hd => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hno ⟨k, hd⟩
    have hInv' : ∀ k, ElrInv A B m (g (T + k)) := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih => exact hstep (T + k) ih (hnd (T + k) (by omega))
    have hInv : ∀ t, T ≤ t → ElrInv A B m (g t) := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hInv' k
    exact elr_never hr hAB hm T hInv hnd
  have hInvU : ∀ k, k ≤ Nat.find hex → ElrInv A B m (g (T + k)) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      exact hstep (T + k) (ih (by omega)) (Nat.find_min hex (by omega))
  obtain ⟨hpU, hiU⟩ := elr_final (hInvU (Nat.find hex) le_rfl) (Nat.find_spec hex)
  exact ⟨T + Nat.find hex, by omega, hpU, hiU⟩

end MobilityMatters.Survey.Gathering.NakaiN
