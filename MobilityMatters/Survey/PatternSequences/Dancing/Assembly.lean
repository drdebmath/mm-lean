module

public import MobilityMatters.Survey.PatternSequences.Dancing.Formation
public import MobilityMatters.Survey.PatternSequences.Dancing.GrayList

@[expose] public section

/-!
# Universal dancing with `k ≥ 4` colours (hub task #6862): [Feletti2026Dancing] Theorem 2

Piece 3, the last one, of the contract on #6843: the counter phases, the reset of a periodic
choreography, the standstill after a finite one, and the assembly of `Theorem2`. The result is
**Theorem 2 by a variant of the paper's algorithm**. The step that forms one pattern is the rule of
`Formation.lean` (#6860) and not the paper's Phases 1 and 2, because the written proof has a gap
there (Sec. 3.4.2, p. 15, and Lemma 7, p. 22; see `DancingSequentialModel.lean`). The theorem that is
proved is the statement `Theorem2` of the accepted model file, unchanged.

**The program** (`danceProg p`, with `k = p + 4` colours). The colours are `p + 1` counter colours
`ctr 0 = off, ..., ctr p`, and three leader colours `cA`, `cB`, `cC`. A robot reads the colours of the
swarm (`newCol`) and, when all three leaders exist, the points (`newPt`).
* *Start.* While `cA` is missing, the robot that acts takes it; then a counter robot takes `cB`, then
  one takes `cC`. All others wait.
* *Formation.* The numbers of robots of each counter colour are a composition of `n - 3` into `p + 1`
  parts. Its place `m` in `grayList (p + 1) (n - 3)` is the number of the current pattern
  (Sec. 2.5, pp. 7-8). The robots follow the rule of `Formation.lean` for the pattern `m`.
* *Counter.* When the pattern stands and is not the last, one robot takes the colour that leads to the
  next composition.
* *Reset* (periodic). When the last pattern stands, `cC` takes `cB`. With two robots of colour `cB` the
  counter robots turn off, and then one of the two takes `cC`: the counter is `0` again.
* *Finite.* When the last pattern stands, nobody acts any more.

One program serves all `n` (it counts the robots it sees). It does not use the least distance of a
move, and it does not read its state. The
conditions that consecutive patterns are not similar and that a periodic word is primitive are not
used. The number of epochs is not bounded here.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| Theorem 2, p. 16 (universal dancing with `k ≥ 4` colours, `q ≤ C(n+k-7, k-4)`, LUMI, SEQ, non-rigid) | `theorem2 : Theorem2` | PROVED (by a variant of the paper's algorithm) |
| the algorithm (Sec. 3, pp. 12-16) | `danceProg` | DEFINED (a variant: other formation step, other choice of leaders) |
| three leaders are chosen | `start_good` | PROVED (for the variant) |
| the current pattern is formed while the counter stands | `leg` | PROVED (for the variant) |
| the counter goes on, or is reset | `next_leg`, `reset_off`, `reset_done` | PROVED (for the variant) |
| after a finite choreography the robots stay still (pp. 6-7) | `still` | PROVED (for the variant) |
| the paper's Phases 1 and 2 and Lemma 7, p. 22 | none | NOT STATED |
| epochs per phase, Lemmas 8-11, p. 23 | none | NOT STATED |
| the generated row (no bound on the length) | `RowFalse.row_false` | refuted in #6863; it is not booked from `theorem2` |
-/

namespace MobilityMatters.Survey.PatternSequences.Dancing.Assembly

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Formalization
open MobilityMatters.Specs (IsSimilarity SimilarTo)
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.PatternSequences.DancingSequentialModel
open MobilityMatters.Survey.PatternSequences.Dancing.Formation
open Classical

noncomputable section

variable {n p : ℕ}

/-! ## The colours -/

/-- The counter colours; `ctr 0` is *off*. -/
def ctr (x : Fin (p + 1)) : Fin (p + 4) := ⟨x.1, by omega⟩

/-- The colour of the first leader. -/
def cA : Fin (p + 4) := ⟨p + 1, by omega⟩

/-- The colour of the second leader. -/
def cB : Fin (p + 4) := ⟨p + 2, by omega⟩

/-- The colour of the third leader. -/
def cC : Fin (p + 4) := ⟨p + 3, by omega⟩

/-- `x` is a counter colour. -/
def IsCtr (x : Fin (p + 4)) : Prop := x.1 < p + 1

/-- Counter values are counter colours. -/
theorem isCtr_ctr (x : Fin (p + 1)) : IsCtr (ctr x) := x.2
/-- `cA` is no counter colour. -/
theorem not_ctr_A : ¬ IsCtr (cA : Fin (p + 4)) := by simp [IsCtr, cA]
/-- `cB` is no counter colour. -/
theorem not_ctr_B : ¬ IsCtr (cB : Fin (p + 4)) := by simp [IsCtr, cB]
/-- `cC` is no counter colour. -/
theorem not_ctr_C : ¬ IsCtr (cC : Fin (p + 4)) := by simp [IsCtr, cC]
/-- `cA` and `cB` differ. -/
theorem AB : (cA : Fin (p + 4)) ≠ cB := by simp [cA, cB]
/-- `cA` and `cC` differ. -/
theorem AC : (cA : Fin (p + 4)) ≠ cC := by simp [cA, cC]
/-- `cB` and `cC` differ. -/
theorem BC : (cB : Fin (p + 4)) ≠ cC := by simp [cB, cC]

/-- A counter colour is no leader colour. -/
theorem IsCtr.ne {x : Fin (p + 4)} (h : IsCtr x) : x ≠ cA ∧ x ≠ cB ∧ x ≠ cC :=
  ⟨fun e => not_ctr_A (e ▸ h), fun e => not_ctr_B (e ▸ h), fun e => not_ctr_C (e ▸ h)⟩

/-- Different counter values have different colours. -/
theorem ctr_inj {x y : Fin (p + 1)} (h : (ctr x : Fin (p + 4)) = ctr y) : x = y :=
  Fin.ext (congrArg (fun z : Fin (p + 4) => z.1) h)

/-! ## The program -/

/-- The counter: how many robots have each counter colour. -/
def comp (W : Multiset (Fin (p + 4))) : Fin (p + 1) → ℕ := fun x => W.count (ctr x)

/-- The value of the counter: the place of the composition in the Gray list. -/
def val (W : Multiset (Fin (p + 4))) : ℕ := (grayList (p + 1) (W.card - 3)).idxOf (comp W)

/-- The next composition of the Gray list. -/
def nxt (W : Multiset (Fin (p + 4))) : Fin (p + 1) → ℕ :=
  (grayList (p + 1) (W.card - 3)).getD (val W + 1) (comp W)

/-- From `x` to `y` one robot changes from the colour `ab.1` to the colour `ab.2`. -/
def IsMove (x y : Fin (p + 1) → ℕ) (ab : Fin (p + 1) × Fin (p + 1)) : Prop :=
  ab.1 ≠ ab.2 ∧ x ab.1 = y ab.1 + 1 ∧ y ab.2 = x ab.2 + 1 ∧
    ∀ i, i ≠ ab.1 → i ≠ ab.2 → y i = x i

/-- The two colours of the change from `x` to `y`. -/
def mv (x y : Fin (p + 1) → ℕ) : Fin (p + 1) × Fin (p + 1) :=
  if h : ∃ ab, IsMove x y ab then choose h else (0, 0)

/-- The two colours are right when `x` and `y` are neighbours in the Gray list. -/
theorem mv_spec {x y : Fin (p + 1) → ℕ} (h : MoveUnit x y) : IsMove x y (mv x y) := by
  have h' : ∃ ab, IsMove x y ab := by
    obtain ⟨a, b, h⟩ := h
    exact ⟨(a, b), h⟩
  unfold mv
  rw [dite_eq_left h']
  exact choose_spec h'

/-- Pattern number `m`. -/
def pat (D : DanceData) (m : ℕ) : Multiset P := if h : m < D.1 then D.2.1 ⟨m, h⟩ else 0

/-- No counter colour but *off* is present. -/
def AllOff (W : Multiset (Fin (p + 4))) : Prop := ∀ x ∈ W, x = cA ∨ x = cB ∨ x = ctr 0

/-- The new colour of a robot of colour `x` when the current pattern stands. -/
def fullCol (D : DanceData) (W : Multiset (Fin (p + 4))) (x : Fin (p + 4)) : Fin (p + 4) :=
  if val W + 1 < D.1 then
    if x = ctr (mv (comp W) (nxt W)).1 then ctr (mv (comp W) (nxt W)).2 else x
  else if D.2.2 = true ∧ x = cC then cB else x

/-- **The new colour** of a robot of colour `x` that sees the colours `W`; `Q` says that the current
pattern stands. -/
def newCol (D : DanceData) (W : Multiset (Fin (p + 4))) (Q : Prop) (x : Fin (p + 4)) :
    Fin (p + 4) :=
  if cA ∈ W then
    if cB ∈ W then
      if cC ∈ W then
        if Q then fullCol D W x else x
      else if 1 < W.count cB then
        if IsCtr x then ctr 0 else if x = cB ∧ AllOff W then cC else x
      else if IsCtr x then cC else x
    else if IsCtr x then cB else x
  else cA

/-- The point of a robot of colour `x`. -/
def ptOf (V : Multiset (P × Fin (p + 4))) (x : Fin (p + 4)) : P :=
  if h : ∃ y, (y, x) ∈ V then choose h else 0

/-- What the formation rule reads, taken from the points and colours seen. -/
def obsOf (V : Multiset (P × Fin (p + 4))) : Obs :=
  ⟨ptOf V cA, ptOf V cB, ptOf V cC, (V.filter fun v => IsCtr v.2).map Prod.fst⟩

/-- The role that a colour gives. -/
def roleOf (x : Fin (p + 4)) : Role :=
  if x = cA then .first else if x = cB then .second else if x = cC then .third else .other

/-- **The target** of a robot of colour `x` at the point `y`. -/
def newPt (D : DanceData) (V : Multiset (P × Fin (p + 4))) (x : Fin (p + 4)) (y : P) : P :=
  if cA ∈ V.map Prod.snd ∧ cB ∈ V.map Prod.snd ∧ cC ∈ V.map Prod.snd then
    dest (pat D (val (V.map Prod.snd))) (obsOf V) (roleOf x) y
  else y

/-- The current pattern stands, as a robot sees it. -/
def Full (D : DanceData) (V : Multiset (P × Fin (p + 4))) : Prop :=
  QuietObs (pat D (val (V.map Prod.snd))) (obsOf V)

/-- The *Compute* step on the points and colours seen, the own colour and the own point. -/
def comput (D : DanceData) (V : Multiset (P × Fin (p + 4))) (x : Fin (p + 4)) (y : P) :
    Fin (p + 4) × P :=
  (newCol D (V.map Prod.snd) (Full D V) x, newPt D V x y)

/-- **The program**, with `p + 4` colours. -/
def danceProg (p : ℕ) : DanceProgram where
  c := p + 4
  init := idleState axes.memory
  off := ctr 0
  compute := fun D v =>
    let v' : LightView .strong (Fin (p + 4)) 0 := v
    (idleState axes.memory,
      comput D (Finsupp.toMultiset v'.othersLights) (v'.ownLight.getD cA) v'.own)

/-- The program is admitted. -/
def danceU (p : ℕ) : Program := ⟨danceProg p, fun _ _ =>
  ⟨lightConstraint_both _, parts.algorithm.holds_of_stateBlind _ (by intro s s' v; rfl)⟩⟩

/-! ## The colours of the swarm -/

/-- The colours of all robots. -/
def cols (l : Fin n → Fin (p + 4)) : Multiset (Fin (p + 4)) := Finset.univ.val.map l

/-- A colour is present when some robot has it. -/
theorem mem_cols {l : Fin n → Fin (p + 4)} {x : Fin (p + 4)} : x ∈ cols l ↔ ∃ j, l j = x := by
  simp [cols]

/-- There are `n` colours, with multiplicity. -/
theorem card_cols (l : Fin n → Fin (p + 4)) : (cols l).card = n := by
  simp [cols]

/-- The number of robots of a colour. -/
theorem count_cols (l : Fin n → Fin (p + 4)) (x : Fin (p + 4)) :
    (cols l).count x = (Finset.univ.filter fun j => x = l j).card := by
  unfold cols
  rw [Multiset.count_map]
  rfl

/-- Two robots have the colour `x`. -/
theorem two_count {l : Fin n → Fin (p + 4)} {x : Fin (p + 4)} :
    1 < (cols l).count x ↔ ∃ i j, i ≠ j ∧ l i = x ∧ l j = x := by
  rw [count_cols, Finset.one_lt_card]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    exact ⟨i, j, h, (Finset.mem_filter.1 hi).2.symm, (Finset.mem_filter.1 hj).2.symm⟩
  · rintro ⟨i, j, h, hi, hj⟩
    exact ⟨i, by simp [hi], j, by simp [hj], h⟩

/-- The numbers of robots of each colour after one robot took another colour. -/
theorem count_change {l l' : Fin n → Fin (p + 4)} {i : Fin n} (ho : ∀ j ≠ i, l' j = l j)
    (x : Fin (p + 4)) : (cols l').count x + (if x = l i then 1 else 0) =
      (cols l).count x + (if x = l' i then 1 else 0) := by
  obtain ⟨R, h1, h2⟩ : ∃ R, cols l = l i ::ₘ R ∧ cols l' = l' i ::ₘ R := by
    refine ⟨((Finset.univ.erase i : Finset (Fin n)).val).map l, ?_, ?_⟩
    · rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val i)]
      rfl
    · have : ((Finset.univ.erase i : Finset (Fin n)).val).map l =
          ((Finset.univ.erase i : Finset (Fin n)).val).map l' :=
        Multiset.map_congr rfl fun j hj => (ho j (Finset.ne_of_mem_erase
          (show j ∈ Finset.univ.erase i from hj))).symm
      rw [this, ← Multiset.map_cons, Finset.erase_val,
        Multiset.cons_erase (Finset.mem_univ_val i)]
      rfl
  rw [h1, h2, Multiset.count_cons, Multiset.count_cons]
  omega

/-! ## One round -/

/-- The points and colours of the swarm in the coordinates `φ`. -/
def sees (φ : P → P) (c : Config n) (l : Fin n → Fin (p + 4)) : Multiset (P × Fin (p + 4)) :=
  Finset.univ.val.map fun j => (φ (c j), l j)

/-- The colours seen do not depend on the frame. -/
theorem sees_cols (φ : P → P) (c : Config n) (l : Fin n → Fin (p + 4)) :
    (sees φ c l).map Prod.snd = cols l := by
  simp [sees, cols, Function.comp_def]

/-- **One round of the program**: robot `i` acts, the others keep point and colour. -/
def Rd (D : DanceData) (c : Config n) (l : Fin n → Fin (p + 4)) (c' : Config n)
    (l' : Fin n → Fin (p + 4)) (i : Fin n) : Prop :=
  (∀ j ≠ i, c' j = c j ∧ l' j = l j) ∧ ∃ φ, IsSimilarity φ ∧
    l' i = newCol D (cols l) (Full D (sees φ c l)) (l i) ∧
    ∃ z, φ z = newPt D (sees φ c l) (l i) (φ (c i)) ∧ Btw (c i) (c' i) z ∧
      (c' i = z ∨ 1 ≤ dist (c i) (c' i))

/-- A round of the engine is a round of the program. -/
theorem rd_of_engine (D : DanceData) (e : PlaneRun axes ((danceProg p).at D n))
    (he : NoFaults e) {T : ℕ} {i : Fin n} (hi : e.sched T = {i}) :
    Rd (p := p) D (pos e T) (col e T) (pos e (T + 1)) (col e (T + 1)) i := by
  obtain ⟨h1, φ, hφ, h2, z, h3, h4⟩ := engine_round (danceProg p) D e he hi
  have hv : Finsupp.toMultiset (Multiset.toFinsupp (sees (p := p) φ (pos e T) (col e T))) =
      sees φ (pos e T) (col e T) := Multiset.toFinsupp_toMultiset _
  have hc : ((danceProg p).compute D (viewAt φ (pos e T) (col e T) i)).2 =
      comput D (sees φ (pos e T) (col e T)) (col e T i) (φ (pos e T i)) := by
    conv_rhs => rw [← hv]
    rfl
  refine ⟨h1, φ, hφ, ?_, z, ?_, h4⟩
  · exact h2.trans ((congrArg Prod.fst hc).trans (congrArg (fun W => newCol (p := p) D W
      (Full (p := p) D (sees (p := p) φ (pos e T) (col e T))) (col e T i))
      (sees_cols (p := p) φ (pos e T) (col e T))))
  · exact h3.trans (congrArg Prod.snd hc)

/-- A run of the program under a fair sequential schedule. -/
structure Run (D : DanceData) (c : ℕ → Config n) (l : ℕ → Fin n → Fin (p + 4))
    (act : ℕ → Fin n) : Prop where
  fair : ∀ i T, ∃ T' ≥ T, act T' = i
  round : ∀ T, Rd D (c T) (l T) (c (T + 1)) (l (T + 1)) (act T)

/-- The colouring does not change when the robot that acts keeps its colour. -/
theorem same {l l' : Fin n → Fin (p + 4)} {i : Fin n} (ho : ∀ j ≠ i, l' j = l j)
    (h : l' i = l i) : l' = l := by
  funext j
  by_cases hj : j = i
  · rw [hj, h]
  · exact ho j hj

/-- **Waiting.** A situation `I` that lasts until `Q` happens, and that turns into `Q` when robot `j`
acts, turns into `Q`. -/
theorem wait {act : ℕ → Fin n} (hf : ∀ i T, ∃ T' ≥ T, act T' = i) {I Q : ℕ → Prop} (j : Fin n)
    {T : ℕ} (h0 : I T) (h1 : ∀ t, I t → act t = j → Q (t + 1))
    (h2 : ∀ t, I t → I (t + 1) ∨ Q (t + 1)) : ∃ T' > T, Q T' := by
  obtain ⟨T', hT, hj⟩ := hf j T
  by_contra H
  push Not at H
  have h : ∀ s, T ≤ s → I s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact h0
    | succ s hs ih => exact (h2 s ih).resolve_right (H _ (by omega))
  exact H (T' + 1) (by omega) (h1 _ (h _ hT) hj)

/-! ## The leaders and the counter -/

/-- The three leaders have the leader colours, the other robots have counter colours. -/
structure Led (L : Leaders n) (l : Fin n → Fin (p + 4)) : Prop where
  a : l L.a = cA
  b : l L.b = cB
  c : l L.c = cC
  rest : ∀ j ∈ L.rest, IsCtr (l j)

/-- The leaders `L` lead and the counter has the value `m`. -/
def Good (L : Leaders n) (m : ℕ) (l : Fin n → Fin (p + 4)) : Prop :=
  Led L l ∧ (grayList (p + 1) (n - 3))[m]? = some (comp (cols l))

/-- Each robot is a leader or not. -/
theorem cases_L (L : Leaders n) (j : Fin n) : j = L.a ∨ j = L.b ∨ j = L.c ∨ j ∈ L.rest := by
  rw [mem_rest]
  tauto

/-- The counter robots are the robots that do not lead. -/
theorem Led.isCtr_iff {L : Leaders n} {l : Fin n → Fin (p + 4)} (h : Led L l) (j : Fin n) :
    IsCtr (l j) ↔ j ∈ L.rest := by
  refine ⟨fun hj => ?_, h.rest j⟩
  rcases cases_L L j with rfl | rfl | rfl | h1
  · rw [h.a] at hj; exact (not_ctr_A hj).elim
  · rw [h.b] at hj; exact (not_ctr_B hj).elim
  · rw [h.c] at hj; exact (not_ctr_C hj).elim
  · exact h1

/-- Only the first leader has the colour `cA`. -/
theorem Led.eq_a {L : Leaders n} {l : Fin n → Fin (p + 4)} (h : Led L l) {j : Fin n}
    (hj : l j = cA) : j = L.a := by
  rcases cases_L L j with h1 | rfl | rfl | h1
  · exact h1
  · exact (AB (hj.symm.trans h.b)).elim
  · exact (AC (hj.symm.trans h.c)).elim
  · exact ((h.rest j h1).ne.1 hj).elim

/-- Only the second leader has the colour `cB`. -/
theorem Led.eq_b {L : Leaders n} {l : Fin n → Fin (p + 4)} (h : Led L l) {j : Fin n}
    (hj : l j = cB) : j = L.b := by
  rcases cases_L L j with rfl | h1 | rfl | h1
  · exact (AB (h.a.symm.trans hj)).elim
  · exact h1
  · exact (BC (hj.symm.trans h.c)).elim
  · exact ((h.rest j h1).ne.2.1 hj).elim

/-- Only the third leader has the colour `cC`. -/
theorem Led.eq_c {L : Leaders n} {l : Fin n → Fin (p + 4)} (h : Led L l) {j : Fin n}
    (hj : l j = cC) : j = L.c := by
  rcases cases_L L j with rfl | rfl | h1 | h1
  · exact (AC (h.a.symm.trans hj)).elim
  · exact (BC (h.b.symm.trans hj)).elim
  · exact h1
  · exact ((h.rest j h1).ne.2.2 hj).elim

/-- The colours give the roles. -/
theorem Led.role {L : Leaders n} {l : Fin n → Fin (p + 4)} (h : Led L l) (j : Fin n) :
    roleOf (l j) = L.role j := by
  rcases cases_L L j with rfl | rfl | rfl | h1
  · rw [role_a, h.a]; simp [roleOf]
  · rw [role_b, h.b]; simp [roleOf, AB.symm]
  · rw [role_c, h.c]; simp [roleOf, AC.symm, BC.symm]
  · rw [role_rest h1]
    obtain ⟨h2, h3, h4⟩ := (h.rest j h1).ne
    simp [roleOf, h2, h3, h4]

/-- The point of the only robot of a colour. -/
theorem ptOf_sees {φ : P → P} {c : Config n} {l : Fin n → Fin (p + 4)} {x : Fin (p + 4)}
    {j : Fin n} (hj : l j = x) (hu : ∀ i, l i = x → i = j) : ptOf (sees φ c l) x = φ (c j) := by
  have h : ∃ y, (y, x) ∈ sees φ c l :=
    ⟨φ (c j), Multiset.mem_map.2 ⟨j, Finset.mem_univ_val j, by rw [hj]⟩⟩
  unfold ptOf
  rw [dite_eq_left h]
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (choose_spec h)
  rw [Prod.mk.injEq] at hi
  rw [← hi.1, hu i hi.2]

/-- **The robots read the leaders off the colours**, in every frame. -/
theorem Led.obs {L : Leaders n} {l : Fin n → Fin (p + 4)} (h : Led L l) (φ : P → P)
    (c : Config n) : obsOf (sees φ c l) = (L.obs c).map φ := by
  have hr : ((sees φ c l).filter fun v => IsCtr v.2).map Prod.fst =
      (L.rest.val.map c).map φ := by
    unfold sees
    rw [Multiset.filter_map, Multiset.map_map, Multiset.map_map]
    have : L.rest = Finset.univ.filter fun j => IsCtr (l j) := by
      ext j
      simp [h.isCtr_iff]
    rw [this]
    rfl
  unfold obsOf
  rw [ptOf_sees h.a fun _ => h.eq_a, ptOf_sees h.b fun _ => h.eq_b,
    ptOf_sees h.c fun _ => h.eq_c, hr]
  rfl

/-- All three leader colours are present. -/
theorem Led.mem {L : Leaders n} {l : Fin n → Fin (p + 4)} (h : Led L l) :
    cA ∈ cols l ∧ cB ∈ cols l ∧ cC ∈ cols l :=
  ⟨mem_cols.2 ⟨_, h.a⟩, mem_cols.2 ⟨_, h.b⟩, mem_cols.2 ⟨_, h.c⟩⟩

/-- The number of robots that are not leaders. -/
theorem card_L (L : Leaders n) : L.rest.card = n - 3 := by
  have h := card_rest L fun _ => 0
  simp only [Leaders.obs, Multiset.card_map, Finset.card_val] at h
  omega

/-- When the robots that are not leaders are off, the counter has the value `0`. -/
theorem good_zero {L : Leaders n} {l : Fin n → Fin (p + 4)} (h : Led L l)
    (h0 : ∀ j ∈ L.rest, l j = ctr 0) : Good L 0 l := by
  refine ⟨h, ?_⟩
  rw [← List.head?_eq_getElem?, head?_grayList (Nat.succ_pos p)]
  congr 1
  funext x
  unfold comp corner
  rw [count_cols, ← card_L L]
  split_ifs with hx
  · have hx' : x = 0 := Fin.ext hx
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hj => by rw [hx', h0 j hj], fun hj => (h.isCtr_iff j).1 (hj ▸ isCtr_ctr x)⟩
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    have h1 := h0 j ((h.isCtr_iff j).1 (hj ▸ isCtr_ctr x))
    exact hx (congrArg Fin.val (ctr_inj (hj.trans h1)))

/-- The robots read the value of the counter. -/
theorem Good.val {L : Leaders n} {m : ℕ} {l : Fin n → Fin (p + 4)} (h : Good L m l) :
    val (cols l) = m := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h.2
  unfold Assembly.val
  rw [card_cols, ← h2]
  exact (nodup_grayList _ _).idxOf_getElem m h1

/-- The robots know the next value. -/
theorem Good.move {L : Leaders n} {m : ℕ} {l : Fin n → Fin (p + 4)} (h : Good L m l)
    (hm : m + 1 < (grayList (p + 1) (n - 3)).length) :
    (grayList (p + 1) (n - 3))[m + 1]? = some (nxt (cols l)) ∧
      IsMove (comp (cols l)) (nxt (cols l)) (mv (comp (cols l)) (nxt (cols l))) := by
  have h1 : nxt (cols l) = (grayList (p + 1) (n - 3))[m + 1] := by
    unfold nxt
    rw [h.val, card_cols]
    simp [List.getD, List.getElem?_eq_getElem hm]
  refine ⟨by rw [h1]; exact List.getElem?_eq_getElem hm, mv_spec ?_⟩
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 h.2
  rw [h1, ← h3]
  exact moveUnit_getElem hm

/-- **A round while the leaders lead** is a round of the formation rule for pattern number `m`, and
the colour of the robot that acts is as `newCol` says. -/
theorem good_round {D : DanceData} {c c' : Config n} {l l' : Fin n → Fin (p + 4)} {i : Fin n}
    {L : Leaders n} {m : ℕ} (hr : Rd D c l c' l' i) (h : Good L m l) :
    Stp (pat D m) L c c' i ∧
      (¬ QuietObs (pat D m) (L.obs c) → l' = l) ∧
      (QuietObs (pat D m) (L.obs c) → c' = c ∧ l' i = fullCol D (cols l) (l i)) := by
  obtain ⟨ho, φ, hφ, hl, z, hz, hb, hs⟩ := hr
  obtain ⟨hA, hB, hC⟩ := h.1.mem
  have hF : Full D (sees φ c l) ↔ QuietObs (pat D m) (L.obs c) := by
    unfold Full
    rw [sees_cols, h.val, h.1.obs, quietObs_im hφ]
  have hS : Stp (pat D m) L c c' i := by
    refine stp_of_dest hφ (fun j hj => (ho j hj).1) (z := z) ?_ hb hs
    rw [hz]
    unfold newPt
    rw [sees_cols, ite_eq_left ⟨hA, hB, hC⟩, h.val, h.1.obs, h.1.role]
  unfold newCol at hl
  rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC] at hl
  refine ⟨hS, fun hq => ?_, fun hq => ⟨stp_quiet hq hS, ?_⟩⟩
  · rw [ite_eq_right (mt hF.1 hq)] at hl
    exact same (fun j hj => (ho j hj).2) hl
  · rw [ite_eq_left (hF.2 hq)] at hl
    exact hl

/-! ## The start -/

/-- Among three robots there is one that differs from two given ones. -/
theorem exists_out (hn : 3 ≤ n) (a b : Fin n) : ∃ j, j ≠ a ∧ j ≠ b := by
  by_contra H
  push Not at H
  have h1 : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := fun j _ => by
    by_cases h : j = a
    · simp [h]
    · simp [H j h]
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_le_two (a := a) (b := b)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- **Three leaders are chosen**, from the start with all lights off. -/
theorem start_good {D : DanceData} {c : ℕ → Config n} {l : ℕ → Fin n → Fin (p + 4)}
    {act : ℕ → Fin n} (hR : Run D c l act) (hn : 3 ≤ n) (h0 : ∀ j, l 0 j = ctr 0) :
    ∃ T L, Good L 0 (l T) := by
  have hoff : IsCtr (ctr 0 : Fin (p + 4)) := isCtr_ctr 0
  -- the first leader
  have s1 : l 1 (act 0) = cA ∧ ∀ j ≠ act 0, l 1 j = ctr 0 := by
    obtain ⟨ho, φ, -, hl, -⟩ := hR.round 0
    refine ⟨?_, fun j hj => ((ho j hj).2).trans (h0 j)⟩
    have hA : cA ∉ cols (l 0) := by
      rw [mem_cols]
      rintro ⟨j, hj⟩
      exact hoff.ne.1 ((h0 j).symm.trans hj)
    unfold newCol at hl
    rwa [ite_eq_right hA] at hl
  -- the second leader
  obtain ⟨j₁, hj₁, -⟩ := exists_out hn (act 0) (act 0)
  obtain ⟨T₂, -, b, hab, ha, hb, h2⟩ : ∃ T > 1, ∃ b, act 0 ≠ b ∧ l T (act 0) = cA ∧ l T b = cB ∧
      ∀ j, j ≠ act 0 → j ≠ b → l T j = ctr 0 := by
    have key : ∀ t, (l t (act 0) = cA ∧ ∀ j ≠ act 0, l t j = ctr 0) →
        (act t = act 0 → l (t + 1) = l t) ∧ (act t ≠ act 0 → act 0 ≠ act t ∧
          l (t + 1) (act 0) = cA ∧ l (t + 1) (act t) = cB ∧
          ∀ j, j ≠ act 0 → j ≠ act t → l (t + 1) j = ctr 0) := by
      rintro t ⟨ha, hr⟩
      obtain ⟨ho, φ, -, hl, -⟩ := hR.round t
      have hB : cB ∉ cols (l t) := by
        rw [mem_cols]
        rintro ⟨j, hj⟩
        by_cases h : j = act 0
        · rw [h, ha] at hj; exact AB hj
        · rw [hr j h] at hj; exact hoff.ne.2.1 hj
      unfold newCol at hl
      rw [ite_eq_left (mem_cols.2 ⟨_, ha⟩), ite_eq_right hB] at hl
      refine ⟨fun h => ?_, fun h => ⟨h.symm, ?_, ?_, fun j h1 h2 => ?_⟩⟩
      · refine same (fun j hj => (ho j hj).2) ?_
        rw [hl, h, ha, ite_eq_right not_ctr_A]
      · rw [(ho _ h.symm).2, ha]
      · rw [hl, hr _ h, ite_eq_left hoff]
      · rw [(ho _ h2).2, hr j h1]
    refine wait hR.fair j₁ (I := fun t => l t (act 0) = cA ∧ ∀ j ≠ act 0, l t j = ctr 0) s1
      (fun t ht hj => ⟨act t, (key t ht).2 (hj ▸ hj₁)⟩) fun t ht => ?_
    by_cases h : act t = act 0
    · left
      rw [(key t ht).1 h]
      exact ht
    · exact Or.inr ⟨act t, (key t ht).2 h⟩
  -- the third leader
  obtain ⟨j₂, hj₂, hj₂'⟩ := exists_out hn (act 0) b
  generalize act 0 = a at *
  have key : ∀ t, (l t a = cA ∧ l t b = cB ∧ ∀ j, j ≠ a → j ≠ b → l t j = ctr 0) →
      ((act t = a ∨ act t = b) → l (t + 1) = l t) ∧
      (act t ≠ a → act t ≠ b → ∃ L, Good L 0 (l (t + 1))) := by
    rintro t ⟨ha, hb, hr⟩
    obtain ⟨ho, φ, -, hl, -⟩ := hR.round t
    have hC : cC ∉ cols (l t) := by
      rw [mem_cols]
      rintro ⟨j, hj⟩
      by_cases h : j = a
      · rw [h, ha] at hj; exact AC hj
      by_cases h' : j = b
      · rw [h', hb] at hj; exact BC hj
      · rw [hr j h h'] at hj; exact hoff.ne.2.2 hj
    have hu : ∀ j, l t j = cB → j = b := by
      intro j hj
      by_contra h'
      by_cases h : j = a
      · rw [h, ha] at hj; exact AB hj
      · rw [hr j h h'] at hj; exact hoff.ne.2.1 hj
    have h2 : ¬ 1 < (cols (l t)).count cB := by
      rw [two_count]
      rintro ⟨i, j, hij, hi, hj⟩
      exact hij ((hu i hi).trans (hu j hj).symm)
    unfold newCol at hl
    rw [ite_eq_left (mem_cols.2 ⟨_, ha⟩), ite_eq_left (mem_cols.2 ⟨_, hb⟩), ite_eq_right hC,
      ite_eq_right h2] at hl
    refine ⟨fun h => same (fun j hj => (ho j hj).2) ?_, fun h h' => ?_⟩
    · rw [hl]
      rcases h with h | h
      · rw [h, ha, ite_eq_right not_ctr_A]
      · rw [h, hb, ite_eq_right not_ctr_B]
    · have hz : ∀ j ∈ (⟨a, b, act t, hab, h.symm, h'.symm⟩ : Leaders n).rest,
          l (t + 1) j = ctr 0 := by
        intro j hj
        obtain ⟨h1, h2, h3⟩ := mem_rest.1 hj
        rw [(ho j h1).2]
        exact hr j h3 h2
      refine ⟨⟨a, b, act t, hab, h.symm, h'.symm⟩, good_zero ⟨?_, ?_, ?_, fun j hj => ?_⟩ hz⟩
      · exact ((ho a h.symm).2).trans ha
      · exact ((ho b h'.symm).2).trans hb
      · show l (t + 1) (act t) = cC
        rw [hl, hr _ h h', ite_eq_left hoff]
      · rw [hz j hj]
        exact hoff
  obtain ⟨T, -, h⟩ := wait hR.fair j₂
    (I := fun t => l t a = cA ∧ l t b = cB ∧ ∀ j, j ≠ a → j ≠ b → l t j = ctr 0)
    (Q := fun t => ∃ L, Good L 0 (l t)) ⟨ha, hb, h2⟩
    (fun t ht hj => (key t ht).2 (hj ▸ hj₂) (hj ▸ hj₂')) fun t ht => by
      by_cases h : act t = a ∨ act t = b
      · left
        rw [(key t ht).1 h]
        exact ht
      · push Not at h
        exact Or.inr ((key t ht).2 h.1 h.2)
  exact ⟨T, h⟩

/-! ## One pattern is formed -/

/-- **The current pattern is formed**, and until then the counter does not change. -/
theorem leg {D : DanceData} {c : ℕ → Config n} {l : ℕ → Fin n → Fin (p + 4)}
    {act : ℕ → Fin n} (hR : Run D c l act) {L : Leaders n} {m T : ℕ} (h : Good L m (l T))
    (hF : (pat D m).card = n) :
    ∃ T' ≥ T, Good L m (l T') ∧ QuietObs (pat D m) (L.obs (c T')) := by
  have key : ∀ s ≥ T, (∀ s', T ≤ s' → s' < s → ¬ QuietObs (pat D m) (L.obs (c s'))) →
      Good L m (l s) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun _ => h
    | succ s hs ih =>
      intro hq
      have h1 := ih fun s' h1 h2 => hq s' h1 (by omega)
      rw [(good_round (hR.round s) h1).2.1 (hq s hs (by omega))]
      exact h1
  by_cases H : ∃ T' ≥ T, QuietObs (pat D m) (L.obs (c T'))
  · obtain ⟨h1, h2⟩ := Nat.find_spec H
    exact ⟨Nat.find H, h1, key _ h1 fun s' h3 h4 h5 => Nat.find_min H h4 ⟨h3, h5⟩, h2⟩
  · push Not at H
    obtain ⟨T', h1, h2, -⟩ := exists_formed (T₀ := T) hF L hR.fair fun s hs _ =>
      (good_round (hR.round s) (key s hs fun s' h1 _ => H s' h1)).1
    exact (H T' h1 h2).elim

/-! ## The reset -/

/-- The reset: the first leader leads, the two others have the colour `cB`. -/
structure Rst (L : Leaders n) (l : Fin n → Fin (p + 4)) : Prop where
  a : l L.a = cA
  b : l L.b = cB
  c : l L.c = cB
  rest : ∀ j ∈ L.rest, IsCtr (l j)

/-- The robots whose counter colour is not off. -/
def lit (L : Leaders n) (l : Fin n → Fin (p + 4)) : Finset (Fin n) :=
  L.rest.filter fun j => l j ≠ ctr 0

/-- The colour of the robot that acts during the reset. -/
theorem rst_col {D : DanceData} {c c' : Config n} {l l' : Fin n → Fin (p + 4)} {i : Fin n}
    {L : Leaders n} (hr : Rd D c l c' l' i) (h : Rst L l) :
    l' i = if IsCtr (l i) then ctr 0 else if l i = cB ∧ AllOff (cols l) then cC else l i := by
  obtain ⟨-, φ, -, hl, -⟩ := hr
  have hC : cC ∉ cols l := by
    rw [mem_cols]
    rintro ⟨j, hj⟩
    rcases cases_L L j with rfl | rfl | rfl | h1
    · exact AC (h.a.symm.trans hj)
    · exact BC (h.b.symm.trans hj)
    · exact BC (h.c.symm.trans hj)
    · exact (h.rest j h1).ne.2.2 hj
  unfold newCol at hl
  rwa [ite_eq_left (mem_cols.2 ⟨_, h.a⟩), ite_eq_left (mem_cols.2 ⟨_, h.b⟩), ite_eq_right hC,
    ite_eq_left (two_count.2 ⟨L.b, L.c, L.bc, h.b, h.c⟩)] at hl

/-- The counter robots are off exactly when none is lit. -/
theorem allOff_iff {L : Leaders n} {l : Fin n → Fin (p + 4)} (h : Rst L l) :
    AllOff (cols l) ↔ lit L l = ∅ := by
  unfold lit
  rw [Finset.filter_eq_empty_iff]
  constructor
  · intro H j hj
    obtain ⟨h1, h2, -⟩ := (h.rest j hj).ne
    exact not_not.2 (((H _ (mem_cols.2 ⟨j, rfl⟩)).resolve_left h1).resolve_left h2)
  · intro H x hx
    obtain ⟨j, rfl⟩ := mem_cols.1 hx
    rcases cases_L L j with rfl | rfl | rfl | h1
    · exact Or.inl h.a
    · exact Or.inr (Or.inl h.b)
    · exact Or.inr (Or.inl h.c)
    · exact Or.inr (Or.inr (not_not.1 (H h1)))

/-- **The counter robots turn off** during the reset. -/
theorem reset_off {D : DanceData} {c : ℕ → Config n} {l : ℕ → Fin n → Fin (p + 4)}
    {act : ℕ → Fin n} (hR : Run D c l act) {L : Leaders n} :
    ∀ (N T : ℕ), (lit L (l T)).card = N → Rst L (l T) →
      ∃ T' ≥ T, Rst L (l T') ∧ lit L (l T') = ∅ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro T hN h
    rcases (lit L (l T)).eq_empty_or_nonempty with h0 | ⟨j, hj⟩
    · exact ⟨T, le_rfl, h, h0⟩
    have key : ∀ t, Rst L (l t) → lit L (l t) = lit L (l T) →
        Rst L (l (t + 1)) ∧ lit L (l (t + 1)) = (lit L (l T)).erase (act t) := by
      intro t h1 h2
      have ho := (hR.round t).1
      have hl := rst_col (hR.round t) h1
      have hne : ¬ AllOff (cols (l t)) := by
        rw [allOff_iff h1, h2]
        exact Finset.ne_empty_of_mem hj
      by_cases hi : act t ∈ L.rest
      · rw [ite_eq_left (h1.rest _ hi)] at hl
        obtain ⟨h3, h4, h5⟩ := mem_rest.1 hi
        refine ⟨⟨?_, ?_, ?_, fun i hi' => ?_⟩, ?_⟩
        · rw [(ho _ h5.symm).2, h1.a]
        · rw [(ho _ h4.symm).2, h1.b]
        · rw [(ho _ h3.symm).2, h1.c]
        · by_cases e : i = act t
          · rw [e, hl]; exact isCtr_ctr 0
          · rw [(ho _ e).2]; exact h1.rest i hi'
        · rw [← h2]
          ext i
          unfold lit
          simp only [Finset.mem_erase, Finset.mem_filter]
          by_cases e : i = act t
          · simp [e, hl]
          · rw [(ho _ e).2]
            simp [e]
      · have hc : ¬ IsCtr (l t (act t)) := by
          rcases cases_L L (act t) with e | e | e | e
          · rw [e, h1.a]; exact not_ctr_A
          · rw [e, h1.b]; exact not_ctr_B
          · rw [e, h1.c]; exact not_ctr_B
          · exact (hi e).elim
        rw [ite_eq_right hc, ite_eq_right fun h => hne h.2] at hl
        rw [same (fun j hj => (ho j hj).2) hl, h2, Finset.erase_eq_of_notMem]
        · exact ⟨h1, rfl⟩
        · exact fun e => hi (Finset.mem_filter.1 e).1
    obtain ⟨T₁, hT, h1, h2⟩ := wait hR.fair j
      (I := fun t => Rst L (l t) ∧ lit L (l t) = lit L (l T))
      (Q := fun t => Rst L (l t) ∧ (lit L (l t)).card < N) ⟨h, rfl⟩
      (fun t ht e => by
        obtain ⟨h1, h2⟩ := key t ht.1 ht.2
        refine ⟨h1, ?_⟩
        rw [h2, e, ← hN]
        exact Finset.card_erase_lt_of_mem hj)
      fun t ht => by
        obtain ⟨h1, h2⟩ := key t ht.1 ht.2
        by_cases e : act t ∈ lit L (l T)
        · refine Or.inr ⟨h1, ?_⟩
          rw [h2, ← hN]
          exact Finset.card_erase_lt_of_mem e
        · refine Or.inl ⟨h1, ?_⟩
          rw [h2, Finset.erase_eq_of_notMem e]
    obtain ⟨T₂, hT₂, h3⟩ := ih _ h2 T₁ rfl h1
    exact ⟨T₂, by omega, h3⟩

/-- **The reset ends** with three leaders and the counter at `0`. -/
theorem reset_done {D : DanceData} {c : ℕ → Config n} {l : ℕ → Fin n → Fin (p + 4)}
    {act : ℕ → Fin n} (hR : Run D c l act) {L : Leaders n} {T : ℕ} (h : Rst L (l T)) :
    ∃ T' > T, ∃ L', Good L' 0 (l T') := by
  obtain ⟨T₁, hT₁, h1, h2⟩ := reset_off hR _ T rfl h
  have key : ∀ t, Rst L (l t) ∧ lit L (l t) = ∅ →
      ((act t = L.b ∨ act t = L.c) → ∃ L', Good L' 0 (l (t + 1))) ∧
      (act t ≠ L.b → act t ≠ L.c → l (t + 1) = l t) := by
    rintro t ⟨h1, h2⟩
    have ho := (hR.round t).1
    have hl := rst_col (hR.round t) h1
    have h0 : ∀ j ∈ L.rest, l t j = ctr 0 := fun j hj =>
      not_not.1 ((Finset.filter_eq_empty_iff.1 h2) hj)
    have hall := (allOff_iff h1).2 h2
    refine ⟨fun h => ?_, fun h h' => ?_⟩
    · rcases h with h | h
      · rw [h, h1.b, ite_eq_right not_ctr_B, ite_eq_left ⟨rfl, hall⟩] at hl
        rw [h] at ho
        have hz : ∀ j ∈ (⟨L.a, L.c, L.b, L.ac, L.ab, L.bc.symm⟩ : Leaders n).rest,
            l (t + 1) j = ctr 0 := by
          intro j hj
          obtain ⟨h3, h4, h5⟩ := mem_rest.1 hj
          rw [(ho j h3).2]
          exact h0 j (mem_rest.2 ⟨h4, h3, h5⟩)
        exact ⟨⟨L.a, L.c, L.b, L.ac, L.ab, L.bc.symm⟩, good_zero ⟨((ho _ L.ab).2).trans h1.a, ((ho _ L.bc.symm).2).trans h1.c, hl,
          fun j hj => by rw [hz j hj]; exact isCtr_ctr 0⟩ hz⟩
      · rw [h, h1.c, ite_eq_right not_ctr_B, ite_eq_left ⟨rfl, hall⟩] at hl
        rw [h] at ho
        have hz : ∀ j ∈ L.rest, l (t + 1) j = ctr 0 := by
          intro j hj
          rw [(ho j (mem_rest.1 hj).1).2]
          exact h0 j hj
        exact ⟨L, good_zero ⟨((ho _ L.ac).2).trans h1.a, ((ho _ L.bc).2).trans h1.b, hl,
          fun j hj => by rw [hz j hj]; exact isCtr_ctr 0⟩ hz⟩
    · refine same (fun j hj => (ho j hj).2) ?_
      rw [hl]
      rcases cases_L L (act t) with e | e | e | e
      · rw [e, h1.a, ite_eq_right not_ctr_A, ite_eq_right fun h => AB h.1]
      · exact (h e).elim
      · exact (h' e).elim
      · rw [h0 _ e, ite_eq_left (isCtr_ctr 0)]
  obtain ⟨T₂, hT₂, h3⟩ := wait hR.fair L.b (I := fun t => Rst L (l t) ∧ lit L (l t) = ∅)
    (Q := fun t => ∃ L', Good L' 0 (l t)) ⟨h1, h2⟩ (fun t ht e => (key t ht).1 (Or.inl e))
    fun t ht => by
      by_cases e : act t = L.b ∨ act t = L.c
      · exact Or.inr ((key t ht).1 e)
      · push Not at e
        left
        rw [(key t ht).2 e.1 e.2]
        exact ht
  exact ⟨T₂, by omega, h3⟩

/-! ## The counter goes on -/

/-- One robot takes the next colour: the counter has the next value. -/
theorem good_succ {L : Leaders n} {m : ℕ} {l l' : Fin n → Fin (p + 4)} {i : Fin n}
    (h : Good L m l) (hm : m + 1 < (grayList (p + 1) (n - 3)).length)
    (ho : ∀ j ≠ i, l' j = l j) (h1 : l i = ctr (mv (comp (cols l)) (nxt (cols l))).1)
    (h2 : l' i = ctr (mv (comp (cols l)) (nxt (cols l))).2) : Good L (m + 1) l' := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := h.move hm
  have hi : i ∈ L.rest := (h.1.isCtr_iff i).1 (h1 ▸ isCtr_ctr _)
  obtain ⟨e1, e2, e3⟩ := mem_rest.1 hi
  refine ⟨⟨?_, ?_, ?_, fun j hj => ?_⟩, ?_⟩
  · rw [ho _ e3.symm, h.1.a]
  · rw [ho _ e2.symm, h.1.b]
  · rw [ho _ e1.symm, h.1.c]
  · by_cases e : j = i
    · rw [e, h2]; exact isCtr_ctr _
    · rw [ho j e]; exact h.1.rest j hj
  · rw [h3]
    congr 1
    generalize mv (comp (cols l)) (nxt (cols l)) = ab at *
    generalize nxt (cols l) = y at *
    funext x
    have h8 := count_change ho (ctr x)
    rw [h1, h2] at h8
    change comp (cols l') x + _ = comp (cols l) x + _ at h8
    by_cases ea : x = ab.1
    · subst ea
      rw [ite_eq_left rfl, ite_eq_right fun e => h4 (ctr_inj e)] at h8
      omega
    by_cases eb : x = ab.2
    · subst eb
      rw [ite_eq_right fun e => ea (ctr_inj e), ite_eq_left rfl] at h8
      omega
    rw [ite_eq_right fun e => ea (ctr_inj e), ite_eq_right fun e => eb (ctr_inj e)] at h8
    rw [h7 x ea eb]
    omega

/-- **From one pattern to the next**: when pattern `m` stands, the counter goes to `m + 1`, or, after
the last pattern of a periodic choreography, back to `0`. -/
theorem next_leg {D : DanceData} {c : ℕ → Config n} {l : ℕ → Fin n → Fin (p + 4)}
    {act : ℕ → Fin n} (hR : Run D c l act) (hq : D.1 ≤ (grayList (p + 1) (n - 3)).length)
    {L : Leaders n} {m T : ℕ} (h : Good L m (l T)) (hQ : QuietObs (pat D m) (L.obs (c T)))
    (hD : m + 1 < D.1 ∨ D.2.2 = true) :
    ∃ T' > T, ∃ L', Good L' (if m + 1 < D.1 then m + 1 else 0) (l T') := by
  by_cases hm : m + 1 < D.1
  · rw [ite_eq_left hm]
    have hm' := lt_of_lt_of_le hm hq
    have key : ∀ t, Good L m (l t) ∧ c t = c T →
        (l t (act t) = ctr (mv (comp (cols (l t))) (nxt (cols (l t)))).1 →
          ∃ L', Good L' (m + 1) (l (t + 1))) ∧
        (l t (act t) ≠ ctr (mv (comp (cols (l t))) (nxt (cols (l t)))).1 →
          l (t + 1) = l t ∧ c (t + 1) = c T) := by
      rintro t ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := (good_round (hR.round t) h1).2.2 (h2 ▸ hQ)
      have ho : ∀ j ≠ act t, l (t + 1) j = l t j := fun j hj => ((hR.round t).1 j hj).2
      unfold fullCol at h4
      rw [h1.val, ite_eq_left hm] at h4
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [ite_eq_left e] at h4
        exact ⟨L, good_succ h1 hm' ho e h4⟩
      · rw [ite_eq_right e] at h4
        exact ⟨same ho h4, h3.trans h2⟩
    obtain ⟨-, -, h5, -⟩ := h.move hm'
    obtain ⟨j, hj⟩ : ∃ j, l T j = ctr (mv (comp (cols (l T))) (nxt (cols (l T)))).1 :=
      mem_cols.1 (Multiset.count_pos.1 (lt_of_lt_of_eq (Nat.succ_pos _) h5.symm))
    refine wait hR.fair j (I := fun t => l t = l T ∧ Good L m (l t) ∧ c t = c T) ⟨rfl, h, rfl⟩
      (fun t ht e => (key t ht.2).1 (by rw [e, ht.1]; exact hj)) fun t ht => ?_
    by_cases e : l t (act t) = ctr (mv (comp (cols (l t))) (nxt (cols (l t)))).1
    · exact Or.inr ((key t ht.2).1 e)
    · obtain ⟨h6, h7⟩ := (key t ht.2).2 e
      left
      rw [h6]
      exact ⟨ht.1, ht.2.1, h7⟩
  · rw [ite_eq_right hm]
    have hp : D.2.2 = true := hD.resolve_left hm
    have key : ∀ t, Good L m (l t) ∧ c t = c T →
        (act t = L.c → Rst L (l (t + 1))) ∧
        (act t ≠ L.c → l (t + 1) = l t ∧ c (t + 1) = c T) := by
      rintro t ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := (good_round (hR.round t) h1).2.2 (h2 ▸ hQ)
      have ho : ∀ j ≠ act t, l (t + 1) j = l t j := fun j hj => ((hR.round t).1 j hj).2
      unfold fullCol at h4
      rw [h1.val, ite_eq_right hm] at h4
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [e] at h4 ho
        rw [ite_eq_left ⟨hp, h1.1.c⟩] at h4
        refine ⟨?_, ?_, h4, fun j hj => ?_⟩
        · rw [ho _ L.ac, h1.1.a]
        · rw [ho _ L.bc, h1.1.b]
        · rw [ho _ (mem_rest.1 hj).1]
          exact h1.1.rest j hj
      · rw [ite_eq_right fun h => e (h1.1.eq_c h.2)] at h4
        exact ⟨same ho h4, h3.trans h2⟩
    obtain ⟨T₁, hT₁, h1⟩ := wait hR.fair L.c (I := fun t => Good L m (l t) ∧ c t = c T)
      (Q := fun t => Rst L (l t)) ⟨h, rfl⟩ (fun t ht e => (key t ht).1 e) fun t ht => by
        by_cases e : act t = L.c
        · exact Or.inr ((key t ht).1 e)
        · obtain ⟨h6, h7⟩ := (key t ht).2 e
          left
          rw [h6]
          exact ⟨ht.1, h7⟩
    obtain ⟨T₂, hT₂, h2⟩ := reset_done hR h1
    exact ⟨T₂, by omega, h2⟩

/-- **After the last pattern of a finite choreography the robots stay still.** -/
theorem still {D : DanceData} {c : ℕ → Config n} {l : ℕ → Fin n → Fin (p + 4)}
    {act : ℕ → Fin n} (hR : Run D c l act) {L : Leaders n} {m T : ℕ} (h : Good L m (l T))
    (hQ : QuietObs (pat D m) (L.obs (c T))) (hm : ¬ m + 1 < D.1) (hD : D.2.2 = false) :
    ∀ t ≥ T, c t = c T := by
  suffices H : ∀ t ≥ T, c t = c T ∧ l t = l T from fun t ht => (H t ht).1
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t _ ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := (good_round (hR.round t) (h2 ▸ h)).2.2 (h1 ▸ hQ)
    unfold fullCol at h4
    rw [h2, h.val, ite_eq_right hm, ite_eq_right (by simp [hD]), ← h2] at h4
    exact ⟨h3.trans h1, (same (fun j hj => ((hR.round t).1 j hj).2) h4).trans h2⟩

/-! ## Theorem 2 -/

/-- **The swarm performs the choreography**, when its length is at most the length of the Gray
list. -/
theorem performs {q : ℕ} (S : Choreography n q) (hn : 3 ≤ n) {c : ℕ → Config n}
    {l : ℕ → Fin n → Fin (p + 4)} {act : ℕ → Fin n} (hR : Run ⟨q, S.pattern, S.periodic⟩ c l act)
    (h0 : ∀ j, l 0 j = ctr 0) (hq : q ≤ (grayList (p + 1) (n - 3)).length) : Performs S c := by
  set D : DanceData := ⟨q, S.pattern, S.periodic⟩ with hDdef
  have hq0 := S.length
  have hpat : ∀ m (h : m < q), pat D m = S.pattern ⟨m, h⟩ := fun m h => dite_eq_left h
  have hcard : ∀ m, m < q → (pat D m).card = n := fun m h => by rw [hpat m h, S.card]
  -- pattern number `i` stands at time `t`
  let St : ℕ → ℕ → Prop := fun i t => (i < q ∨ S.periodic = true) →
    ∃ L : Leaders n, Good L (i % q) (l t) ∧ QuietObs (pat D (i % q)) (L.obs (c t))
  have hs0 : ∃ t, St 0 t := by
    obtain ⟨T, L, h⟩ := start_good hR hn h0
    obtain ⟨T', -, h1⟩ := leg hR h (hcard 0 hq0)
    refine ⟨T', fun _ => ⟨L, ?_⟩⟩
    rw [Nat.zero_mod]
    exact h1
  have hs : ∀ i t, St i t → ∃ t' > t, St (i + 1) t' := by
    intro i t h
    by_cases hi : i + 1 < q ∨ S.periodic = true
    · obtain ⟨L, h1, h2⟩ := h (hi.imp_left fun h => by omega)
      have hmod : (i + 1) % q = if i % q + 1 < q then i % q + 1 else 0 := by
        have h3 := Nat.mod_lt i hq0
        conv_lhs => rw [← Nat.div_add_mod i q, add_assoc, Nat.mul_add_mod]
        split_ifs with h4
        · exact Nat.mod_eq_of_lt h4
        · rw [show i % q + 1 = q by omega, Nat.mod_self]
      have hD : i % q + 1 < D.1 ∨ D.2.2 = true := by
        rcases hi with h3 | h3
        · left
          rw [Nat.mod_eq_of_lt (by omega)]
          exact h3
        · exact Or.inr h3
      obtain ⟨T₁, hT₁, L', h3⟩ := next_leg hR hq h1 h2 hD
      change Good L' (if i % q + 1 < q then i % q + 1 else 0) (l T₁) at h3
      rw [← hmod] at h3
      obtain ⟨T₂, hT₂, h4⟩ := leg hR h3 (hcard _ (Nat.mod_lt _ hq0))
      exact ⟨T₂, by omega, fun _ => ⟨L', h4⟩⟩
    · exact ⟨t + 1, by omega, fun h' => (hi h').elim⟩
  obtain ⟨t₀, ht₀⟩ := hs0
  choose! f hf1 hf2 using hs
  let τ : ℕ → ℕ := fun i => Nat.rec t₀ (fun i t => f i t) i
  have hτ : ∀ i, St i (τ i) := by
    intro i
    induction i with
    | zero => exact ht₀
    | succ i ih => exact hf2 i _ ih
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ fun i => hf1 i _ (hτ i)
  have hsim : ∀ i, (i < q ∨ S.periodic = true) →
      SimilarTo (c (τ i)) (S.pattern ⟨i % q, Nat.mod_lt i hq0⟩) := by
    intro i hi
    obtain ⟨L, -, h2⟩ := hτ i hi
    rw [← hpat]
    exact similar_of_quiet (hcard _ (Nat.mod_lt _ hq0)) h2
  unfold Performs
  split_ifs with hp
  · exact ⟨τ, hmono, fun i => hsim i (Or.inr hp)⟩
  · refine ⟨fun i => τ i.1, fun i j h => hmono h, fun i => ?_, fun t ht => ?_⟩
    · have h := hsim i.1 (Or.inl i.2)
      have e : (⟨i.1 % q, Nat.mod_lt _ hq0⟩ : Fin q) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      rwa [e] at h
    · obtain ⟨L, h1, h2⟩ := hτ (q - 1) (Or.inl (by omega))
      rw [Nat.mod_eq_of_lt (by omega : q - 1 < q)] at h1 h2
      exact still hR h1 h2 (show ¬ q - 1 + 1 < q by omega) (by simpa using hp) t ht

/-- **The program solves every instance of the class of Theorem 2.** -/
theorem danceProg_solves (p : ℕ) (w : DanceWorld) (hw : Class2 (p + 4) w) :
    Solves (danceProg p) w := by
  intro e he
  obtain ⟨hn, hq⟩ := hw
  have hseq : Schedule.IsSequential e.sched := he.2.1
  choose act hact using hseq.1
  have hR : Run (p := p) (data w) (pos e) (col e) act := by
    refine ⟨fun i T => ?_, fun T => rd_of_engine _ e he.2.2.2 (hact T)⟩
    obtain ⟨T', h1, h2⟩ := hseq.2 i T
    rw [hact T'] at h2
    exact ⟨T', h1, (Set.mem_singleton_iff.1 h2).symm⟩
  refine performs (p := p) w.2.2.dance hn hR (fun j => ?_) ?_
  · show (e.conf 0 j).1.2 = _
    rw [he.1]
    rfl
  · rw [length_grayList]
    refine hq.trans (le_of_eq ?_)
    congr 1
    omega

/-- **[Feletti2026Dancing] Theorem 2** (p. 16), by a variant of the paper's algorithm: for every
`k ≥ 4` one program with `k` colours performs every choreography of length at most
`C(n+k-7, k-4)`, for every `n ≥ 3`, every start with all lights off, every fair sequential schedule,
all frames and all non-rigid stops. -/
theorem theorem2 : Theorem2 := by
  intro k hk
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 4 := ⟨k - 4, by omega⟩
  refine ⟨danceU p, trivial, fun _ => le_rfl, trivial, trivial,
    ⟨one (n := 3) (by norm_num) (fun _ => 0) {0, 0, 0} rfl, trivial, le_rfl, ?_⟩,
    fun w _ hw => danceProg_solves p w hw⟩
  show 1 ≤ Nat.choose (3 + (p + 4) - 7) (p + 4 - 4)
  exact Nat.choose_pos (by omega)

end

end MobilityMatters.Survey.PatternSequences.Dancing.Assembly
