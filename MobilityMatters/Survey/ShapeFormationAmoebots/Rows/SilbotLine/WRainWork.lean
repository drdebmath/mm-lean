module

public import MobilityMatters.Survey.ShapeFormationAmoebots.Rows.SilbotLine.WRainDefs
public import MobilityMatters.Survey.ShapeFormationAmoebots.Shared.DupCnPointed
public import MobilityMatters.Survey.ShapeFormationAmoebots.Shared.CnPushRunCommon
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# WRain changes the configuration `O(n²)` times

Hub task #951 (shape-formation-amoebots / silbot-line), split piece 3 (hub task #1982).
[Navarra2023Line] Claim 2 (Limited Dimension, PDF p. 8) and Lemma 1 (`O(n²)` movements, p. 9), read
on the engine's move measure `Silbot.work` (the steps at which the configuration changes: one
expansion or one contraction each).  The bound is uniform: one constant `K = 8` for every admitted
start, every admitted run and every step `t`.

Proof (the paper's box argument, made rigorous).  Write a node in the basis (East, South-East) of the
common frame: its *level* `wq_lv` is its coefficient on East, its *height* `wq_ht` minus its
coefficient on South-East.  A head moves only East (level `+1`) or South-East (height `-1`)
(`run_geometry`), so its abscissa `wq_lv - wq_ht` grows by exactly one at each contraction.
* Pushers (`wq_Push`, `wq_push_run`): a particle expanded toward East, or contracted and holding a
  decision toward East, has another particle expanded onto its head.  WRain expands East only when
  `Pointed` (Algorithm 1, line 3, p. 6; "a pushing-like process by another particle that either
  comes from W or from NW", p. 8), and that pusher cannot contract into the occupied node.
* The eastern side (`wq_lv_mono`, `wq_interval`): the levels of the support (heads and tails) never
  lose a value (an East contraction leaves its node to the pusher's tail; a South-East contraction
  keeps its level), so every level from the start's least level up to a head's level is the level of
  one of the at most `2n` support nodes: a head's level grows by less than `2n` (the paper: the
  eastern side is shifted East at most `n` times, p. 8).
* The floor (`wq_Floor`, `wq_floor_run`): no head goes below the start's lowest row, since a
  South-East decision needs `Lower`, a head one or two rows lower (Claims 1 and 2, p. 8: the
  configuration "never overpasses floor").
* The start (`wq_start_ivt`, `wq_card`): a connected start spans fewer than `2n` levels and rows.
* Counting (`wq_pw_le`, `wq_work_le`): per particle, twice the abscissa plus `[expanded]` grows by
  one at each change of its shape, so its shape changes at most `8n - 3` times, and
  `work ≤ n (8n - 3) ≤ 8n² + 8`.

The argument uses neither fairness nor phasing (the bound holds on every run from a `Start` with a
common frame) nor the connectivity of the run (#1981).  Simulation (worker-9, 29 Nov 2026):
`work ≤ 1.16 n²` on random fair runs, `n ≤ 60`.

| source | statement | status |
|---|---|---|
| Navarra2023Line Claim 2 (p. 8) and Lemma 1 (p. 9), on `Silbot.work` | `work_quadratic` | PROVED (`K = 8`) |
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-! ## Frame coordinates -/

/-- The determinant of the frame's East and South-East (`±1`). -/
def wq_det (o : LocalOrientation) : ℤ :=
  (eDir o).1 * (seDir o).2 - (eDir o).2 * (seDir o).1

/-- The **level** of a node: its coefficient on the frame's East in the basis (East, South-East). -/
def wq_lv (o : LocalOrientation) (x : Node) : ℤ :=
  wq_det o * (x.1 * (seDir o).2 - x.2 * (seDir o).1)

/-- The **height** of a node: minus its coefficient on the frame's South-East. -/
def wq_ht (o : LocalOrientation) (x : Node) : ℤ :=
  wq_det o * ((eDir o).2 * x.1 - (eDir o).1 * x.2)

/-- `wq_lv o` is additive in the node: the level of `x + y` is the sum of the levels of `x` and `y`. -/
private theorem wq_lv_add (o : LocalOrientation) (x y : Node) :
    wq_lv o (x + y) = wq_lv o x + wq_lv o y := by
  unfold wq_lv; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- `wq_ht o` is additive in the node: the height of `x + y` is the sum of the heights of `x` and `y`. -/
private theorem wq_ht_add (o : LocalOrientation) (x y : Node) :
    wq_ht o (x + y) = wq_ht o x + wq_ht o y := by
  unfold wq_ht; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The frame facts, checked on the twelve orientations. -/
private theorem wq_frame (o : LocalOrientation) :
    wq_lv o (eDir o) = 1 ∧ wq_lv o (seDir o) = 0 ∧ wq_ht o (eDir o) = 0 ∧
      wq_ht o (seDir o) = -1 ∧ wq_ht o (dirVec (o.toGlobal 4)) = -1 ∧
      eDir o ≠ seDir o ∧ eDir o ≠ 0 := by
  obtain ⟨r, b⟩ := o
  revert r b
  decide

/-- A lattice step raises the level and the height by at most one. -/
private theorem wq_dir (o : LocalOrientation) (d : ZMod 6) :
    wq_lv o (dirVec d) ≤ 1 ∧ wq_ht o (dirVec d) ≤ 1 := by
  obtain ⟨r, b⟩ := o
  revert r b d
  decide

/-! ## What a look sees -/

/-- The decision WRain takes in the common frame: stay, East (the particle is `Pointed`) or
South-East (it sees `Lower`). -/
private theorem wq_dec (o o' : LocalOrientation) (h : o'.toGlobal = o.toGlobal)
    (s : Silbot.Shape) (v : Silbot.View) :
    Silbot.resolve s o' (wrain v) = .stay ∨
      (Silbot.resolve s o' (wrain v) = .toward (s.head + eDir o) ∧ PointedV v) ∨
      (Silbot.resolve s o' (wrain v) = .toward (s.head + seDir o) ∧ LowerV v) := by
  unfold wrain
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨?_, h2⟩)
    show Silbot.Decision.toward (s.head + dirVec (o'.toGlobal 0)) =
      Silbot.Decision.toward (s.head + dirVec (o.toGlobal 0))
    rw [h]
  · refine Or.inr (Or.inr ⟨?_, h3.2⟩)
    show Silbot.Decision.toward (s.head + dirVec (o'.toGlobal 5)) =
      Silbot.Decision.toward (s.head + dirVec (o.toGlobal 5))
    rw [h]
  · exact Or.inl rfl

/-- A contracted particle that is `Pointed` has another particle expanded onto its head. -/
private theorem wq_pointed {n : ℕ} (c : Fin n → Silbot.Shape) (hv : Silbot.Valid c) (i : Fin n)
    (o' : LocalOrientation) (hc : (c i).tail = none)
    (hp : PointedV (Silbot.look Silbot.lineReading.sensing c i o')) :
    ∃ k, (c k).tail = some (c i).head :=
  dup_pointed c hv i o' hc hp

/-- An occupied reading is a head. -/
private theorem wq_occ {n : ℕ} {c : Fin n → Silbot.Shape} {x : Node}
    (h : Occ (Silbot.cell Silbot.lineReading.sensing c x)) : Silbot.occupiedAt c x := by
  unfold Silbot.cell at h
  split_ifs at h with h1 h2
  · obtain ⟨i, hi, -⟩ := h1
    exact ⟨i, hi⟩
  · exact h2
  all_goals (rcases h with h | h <;> cases h)

/-- An occupied `far d e` reading in particle `i`'s look means the node two lattice steps from its
head, first along `o'.toGlobal d` and then along `o'.toGlobal e`, is occupied in `c`. -/
private theorem wq_far_occ {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o' : LocalOrientation)
    (d e : ZMod 6) (h : Occ ((Silbot.look Silbot.lineReading.sensing c i o').far d e)) :
    Silbot.occupiedAt c ((c i).head + dirVec (o'.toGlobal d) + dirVec (o'.toGlobal e)) := by
  have h' : Occ (if Silbot.lineReading.sensing.twoHop then Silbot.cell Silbot.lineReading.sensing c
      ((c i).head + dirVec (o'.toGlobal d) + dirVec (o'.toGlobal e)) else .hidden) := h
  split_ifs at h'
  · exact wq_occ h'
  · rcases h' with h' | h' <;> cases h'

/-- An occupied `near d` reading in particle `i`'s look means the node one lattice step from its
head, along `o'.toGlobal d`, is occupied in `c`. -/
private theorem wq_near_occ {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o' : LocalOrientation)
    (d : ZMod 6) (h : Occ ((Silbot.look Silbot.lineReading.sensing c i o').near d)) :
    Silbot.occupiedAt c ((c i).head + dirVec (o'.toGlobal d)) :=
  wq_occ (x := (c i).head + dirVec (o'.toGlobal d)) h

/-- `Lower` sees a head at least one row lower. -/
private theorem wq_lower {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n) (o o' : LocalOrientation)
    (h : o'.toGlobal = o.toGlobal) (hl : LowerV (Silbot.look Silbot.lineReading.sensing c i o')) :
    ∃ k, wq_ht o (c k).head + 1 ≤ wq_ht o (c i).head := by
  obtain ⟨-, -, h0, h5, h4, -, -⟩ := wq_frame o
  have e0 : dirVec (o'.toGlobal 0) = eDir o := by unfold eDir; rw [h]
  have e5 : dirVec (o'.toGlobal 5) = seDir o := by unfold seDir; rw [h]
  have e4 : dirVec (o'.toGlobal 4) = dirVec (o.toGlobal 4) := by rw [h]
  rcases hl with hl | hl | hl | hl | hl
  · obtain ⟨k, hk⟩ := wq_far_occ c i o' 5 5 hl
    refine ⟨k, ?_⟩
    rw [hk, e5, wq_ht_add, wq_ht_add, h5]
    omega
  · obtain ⟨k, hk⟩ := wq_far_occ c i o' 5 4 hl
    refine ⟨k, ?_⟩
    rw [hk, e5, e4, wq_ht_add, wq_ht_add, h5, h4]
    omega
  · obtain ⟨k, hk⟩ := wq_far_occ c i o' 5 0 hl
    refine ⟨k, ?_⟩
    rw [hk, e5, e0, wq_ht_add, wq_ht_add, h5, h0]
    omega
  · obtain ⟨k, hk⟩ := wq_near_occ c i o' 5 hl
    refine ⟨k, ?_⟩
    rw [hk, e5, wq_ht_add, h5]
    omega
  · obtain ⟨k, hk⟩ := wq_near_occ c i o' 4 hl
    refine ⟨k, ?_⟩
    rw [hk, e4, wq_ht_add, h4]
    omega

/-! ## One step -/

/-- The three outcomes of a move: nothing, a contraction into the tail, an expansion. -/
private theorem wq_move_cases {n : ℕ} (c : Fin n → Silbot.Shape) (j : Fin n)
    (a : Silbot.Decision) :
    Silbot.moveShape c j a = c j ∨
      (∃ w, (c j).tail = some w ∧ Silbot.moveShape c j a = ⟨w, none⟩) ∨
      (∃ x, (c j).tail = none ∧ a = .toward x ∧
        Silbot.moveShape c j a = ⟨(c j).head, some x⟩) := by
  cases ht : (c j).tail with
  | some w =>
    by_cases hw : Silbot.occupiedAt c w
    · exact Or.inl (Silbot.contract_blocked c j w a ht hw)
    · exact Or.inr (Or.inl ⟨w, rfl, Silbot.contract_forced c j w a ht hw⟩)
  | none =>
    cases a with
    | stay => exact Or.inl (by simp [Silbot.moveShape, ht])
    | toward x =>
      by_cases he : lattice.Adj (c j).head x ∧ ¬ Silbot.edgeOccupied c (c j).head x
      · exact Or.inr (Or.inr ⟨x, rfl, rfl, Silbot.expand_on_free_edge c j x ht he.1 he.2⟩)
      · refine Or.inl ?_
        unfold Silbot.moveShape
        rw [ht]
        exact ite_eq_right he

/-- One step of a run: nothing changes, a look records a decision, or a move updates one particle. -/
private theorem wq_step_eq {n : ℕ} (s : Silbot.State (Fin n)) (ors : Fin n → LocalOrientation)
    (e : Silbot.Event (Fin n)) :
    ((s.step wrain Silbot.lineReading.sensing ors e).shape = s.shape ∧
        (s.step wrain Silbot.lineReading.sensing ors e).pending = s.pending) ∨
      (∃ j, s.pending j = none ∧ (s.step wrain Silbot.lineReading.sensing ors e).shape = s.shape ∧
        (s.step wrain Silbot.lineReading.sensing ors e).pending = Function.update s.pending j
          (some (Silbot.resolve (s.shape j) (ors j)
            (wrain (Silbot.look Silbot.lineReading.sensing s.shape j (ors j)))))) ∨
      (∃ j a, s.pending j = some a ∧
        (s.step wrain Silbot.lineReading.sensing ors e).shape =
          Function.update s.shape j (Silbot.moveShape s.shape j a) ∧
        (s.step wrain Silbot.lineReading.sensing ors e).pending =
          Function.update s.pending j none) :=
  dup_step_eq s ors e

/-! ## Pushers -/

/-- **Pushers**: a particle expanded toward the frame's East, or contracted and holding a decision
toward it, has another particle expanded onto its head. -/
def wq_Push {n : ℕ} (o : LocalOrientation) (s : Silbot.State (Fin n)) : Prop :=
  ∀ i, ((s.shape i).tail = some ((s.shape i).head + eDir o) ∨
      ((s.shape i).tail = none ∧ s.pending i = some (.toward ((s.shape i).head + eDir o)))) →
    ∃ k, (s.shape k).tail = some (s.shape i).head

/-- The pusher property holds at every step of a run (shared proof `dup_push_run`). -/
private theorem wq_push_run (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (o : LocalOrientation) (ho : Framed r o) (t : ℕ) : wq_Push o (st w r t) :=
  dup_push_run w hw r o ho t

/-! ## The floor -/

/-- **The floor**: no head, tail or pending target lies below the height `B`. -/
def wq_Floor {n : ℕ} (o : LocalOrientation) (B : ℤ) (s : Silbot.State (Fin n)) : Prop :=
  ∀ i, B ≤ wq_ht o (s.shape i).head ∧ (∀ x, (s.shape i).tail = some x → B ≤ wq_ht o x) ∧
    (∀ x, s.pending i = some (.toward x) → B ≤ wq_ht o x)

/-- One step preserves the floor `B`: if every orientation `ors i` shares the global frame of `o`
and `s` satisfies `wq_Floor o B`, then so does
`s.step wrain Silbot.lineReading.sensing ors e` for any event `e`. -/
private theorem wq_floor_step {n : ℕ} (o : LocalOrientation) (ors : Fin n → LocalOrientation)
    (hor : ∀ i, (ors i).toGlobal = o.toGlobal) (B : ℤ) (s : Silbot.State (Fin n))
    (e : Silbot.Event (Fin n)) (h : wq_Floor o B s) :
    wq_Floor o B (s.step wrain Silbot.lineReading.sensing ors e) := by
  obtain ⟨-, -, hhE, hhS, -⟩ := wq_frame o
  intro i
  rcases wq_step_eq s ors e with ⟨hsh, hpe⟩ | ⟨j, hpj, hsh, hpe⟩ | ⟨j, a, hpj, hsh, hpe⟩
  · rw [hsh, hpe]
    exact h i
  · rw [hsh, hpe]
    by_cases hij : i = j
    · subst hij
      refine ⟨(h i).1, (h i).2.1, fun x hx => ?_⟩
      rw [Function.update_self] at hx
      rcases wq_dec o (ors i) (hor i) (s.shape i)
          (Silbot.look Silbot.lineReading.sensing s.shape i (ors i)) with hd | ⟨hd, -⟩ | ⟨hd, hl⟩
      · rw [hd] at hx
        cases hx
      · rw [hd] at hx
        cases hx
        rw [wq_ht_add, hhE]
        have := (h i).1
        omega
      · rw [hd] at hx
        cases hx
        obtain ⟨k, hk⟩ := wq_lower s.shape i o (ors i) (hor i) hl
        rw [wq_ht_add, hhS]
        have := (h k).1
        omega
    · rw [Function.update_of_ne hij]
      exact h i
  · rw [hsh, hpe]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, Function.update_self]
      rcases wq_move_cases s.shape i a with hm | ⟨x, hx, hm⟩ | ⟨x, hx, ha, hm⟩ <;> rw [hm]
      · exact ⟨(h i).1, (h i).2.1, fun _ hn => by cases hn⟩
      · exact ⟨(h i).2.1 x hx, (fun _ hn => by cases hn), (fun _ hn => by cases hn)⟩
      · subst ha
        refine ⟨(h i).1, fun y hy => ?_, fun _ hn => by cases hn⟩
        have hxy : x = y := Option.some.inj hy
        rw [← hxy]
        exact (h i).2.2 x hpj
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      exact h i

/-- The floor holds at every step of a run: for a start `w` and a run `r` framed by `o`
(`ho : Framed r o`), if `B` is at most the height of every initial head of `w`, then the state
`st w r t` satisfies `wq_Floor o B` for every `t`. -/
private theorem wq_floor_run (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (o : LocalOrientation) (ho : Framed r o) (B : ℤ)
    (hB : ∀ i, B ≤ wq_ht o (w.init i).head) (t : ℕ) : wq_Floor o B (st w r t) := by
  induction t with
  | zero =>
    intro i
    have h0 : ((st w r 0).shape i).tail = none := hw.2.2.2 i
    have hp0 : (st w r 0).pending i = none := rfl
    refine ⟨hB i, fun x hx => ?_, fun x hx => ?_⟩
    · rw [h0] at hx
      cases hx
    · rw [hp0] at hx
      cases hx
  | succ t ih => exact wq_floor_step o r.orient ho B (st w r t) (r.ev t) ih

/-! ## The eastern side -/

/-- `v` is the level of a node of the support (a head or a tail). -/
def wq_LvIn {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape) (v : ℤ) : Prop :=
  ∃ k, wq_lv o (c k).head = v ∨ ∃ x, (c k).tail = some x ∧ wq_lv o x = v

/-- The levels of the support never lose a value. -/
private theorem wq_lv_mono {n : ℕ} (o : LocalOrientation) (ors : Fin n → LocalOrientation)
    (s : Silbot.State (Fin n)) (e : Silbot.Event (Fin n)) (hg : ∀ i, GoodDir o (s.shape i))
    (hp : wq_Push o s) (v : ℤ) (h : wq_LvIn o s.shape v) :
    wq_LvIn o (s.step wrain Silbot.lineReading.sensing ors e).shape v := by
  obtain ⟨-, hS, -, -, -, -, hE0⟩ := wq_frame o
  rcases wq_step_eq s ors e with ⟨hsh, -⟩ | ⟨j, -, hsh, -⟩ | ⟨j, a, -, hsh, -⟩
  · rw [hsh]
    exact h
  · rw [hsh]
    exact h
  · rw [hsh]
    obtain ⟨k, hk⟩ := h
    by_cases hkj : k = j
    · subst hkj
      rcases wq_move_cases s.shape k a with hm | ⟨x, hx, hm⟩ | ⟨x, hx, -, hm⟩
      · refine ⟨k, ?_⟩
        rw [Function.update_self, hm]
        exact hk
      · rcases hk with hk | ⟨y, hy, hk⟩
        · rcases hg k with hgk | hgk | hgk
          · rw [hgk] at hx
            cases hx
          · obtain ⟨q, hq⟩ := hp k (Or.inl hgk)
            have hqk : q ≠ k := by
              rintro rfl
              rw [hgk] at hq
              exact hE0 (add_left_cancel ((Option.some.inj hq).trans (add_zero _).symm))
            refine ⟨q, Or.inr ⟨(s.shape k).head, ?_, hk⟩⟩
            rw [Function.update_of_ne hqk]
            exact hq
          · refine ⟨k, Or.inl ?_⟩
            rw [Function.update_self, hm]
            rw [hgk] at hx
            have hx' : (s.shape k).head + seDir o = x := Option.some.inj hx
            show wq_lv o x = v
            rw [← hx', wq_lv_add, hS, add_zero]
            exact hk
        · refine ⟨k, Or.inl ?_⟩
          rw [Function.update_self, hm]
          rw [hx] at hy
          have hxy : x = y := Option.some.inj hy
          show wq_lv o x = v
          rw [hxy]
          exact hk
      · rcases hk with hk | ⟨y, hy, hk⟩
        · refine ⟨k, Or.inl ?_⟩
          rw [Function.update_self, hm]
          exact hk
        · rw [hx] at hy
          cases hy
    · refine ⟨k, ?_⟩
      rw [Function.update_of_ne hkj]
      exact hk

/-- Every level from `m` up to a head's level is the level of a support node. -/
private theorem wq_interval (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (o : LocalOrientation) (ho : Framed r o) (m : ℤ)
    (h0 : ∀ i v, m ≤ v → v ≤ wq_lv o (w.init i).head → ∃ k, wq_lv o (w.init k).head = v) :
    ∀ t i v, m ≤ v → v ≤ wq_lv o ((st w r t).shape i).head → wq_LvIn o (st w r t).shape v := by
  obtain ⟨hE, hS, -⟩ := wq_frame o
  intro t
  induction t with
  | zero =>
    intro i v h1 h2
    obtain ⟨k, hk⟩ := h0 i v h1 h2
    exact ⟨k, Or.inl hk⟩
  | succ t ih =>
    intro i v h1 h2
    by_cases hv : v ≤ wq_lv o ((st w r t).shape i).head
    · exact wq_lv_mono o r.orient (st w r t) (r.ev t)
        (fun j => (good_inv w hw.2.2.2 r o ho t j).1) (wq_push_run w hw r o ho t) v
        (ih i v h1 hv)
    · have hstep : wq_lv o ((st w r (t + 1)).shape i).head ≤
          wq_lv o ((st w r t).shape i).head + 1 := by
        rcases (run_geometry w hw.2.2.2 r o ho t i).2.2 with hh | hh | hh
        · have e1 : ((st w r (t + 1)).shape i).head = ((st w r t).shape i).head := hh
          rw [e1]
          omega
        · have e1 : ((st w r (t + 1)).shape i).head = ((st w r t).shape i).head + eDir o := hh
          have e2 := wq_lv_add o ((st w r t).shape i).head (eDir o)
          rw [← e1] at e2
          omega
        · have e1 : ((st w r (t + 1)).shape i).head = ((st w r t).shape i).head + seDir o := hh
          have e2 := wq_lv_add o ((st w r t).shape i).head (seDir o)
          rw [← e1] at e2
          omega
      have hv' : v = wq_lv o ((st w r (t + 1)).shape i).head := by omega
      exact ⟨i, Or.inl hv'.symm⟩

/-! ## Counting -/

/-- How the shape of one particle changes in one step. -/
private theorem wq_change (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (o : LocalOrientation) (ho : Framed r o) (t : ℕ) (i : Fin w.n) :
    shapes w r (t + 1) i = shapes w r t i ∨
      ((shapes w r t i).tail = none ∧ (shapes w r (t + 1) i).head = (shapes w r t i).head ∧
        (shapes w r (t + 1) i).tail ≠ none) ∨
      ((shapes w r t i).tail ≠ none ∧ (shapes w r (t + 1) i).tail = none ∧
        ((shapes w r (t + 1) i).head = (shapes w r t i).head + eDir o ∨
          (shapes w r (t + 1) i).head = (shapes w r t i).head + seDir o)) := by
  have hg : GoodDir o ((st w r t).shape i) := (good_inv w hw.2.2.2 r o ho t i).1
  have e : shapes w r (t + 1) i =
      ((st w r t).step wrain Silbot.lineReading.sensing r.orient (r.ev t)).shape i := rfl
  rw [e]
  rcases wq_step_eq (st w r t) r.orient (r.ev t) with ⟨h1, -⟩ | ⟨j, -, h1, -⟩ | ⟨j, a, -, h1, -⟩
  · exact Or.inl (congrFun h1 i)
  · exact Or.inl (congrFun h1 i)
  · rw [h1]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      rcases wq_move_cases (st w r t).shape i a with hm | ⟨x, hx, hm⟩ | ⟨x, hx, -, hm⟩
      · exact Or.inl hm
      · rw [hm]
        refine Or.inr (Or.inr ⟨?_, rfl, ?_⟩)
        · show ((st w r t).shape i).tail ≠ none
          rw [hx]
          exact Option.some_ne_none x
        · show x = ((st w r t).shape i).head + eDir o ∨ x = ((st w r t).shape i).head + seDir o
          rcases hg with hg | hg | hg
          · rw [hg] at hx
            cases hx
          · rw [hg] at hx
            exact Or.inl (Option.some.inj hx).symm
          · rw [hg] at hx
            exact Or.inr (Option.some.inj hx).symm
      · rw [hm]
        exact Or.inr (Or.inl ⟨hx, rfl, Option.some_ne_none x⟩)
    · exact Or.inl (Function.update_of_ne hij _ _)

/-- The potential of a shape: twice its frame abscissa, plus one when expanded. -/
def wq_phi (o : LocalOrientation) (s : Silbot.Shape) : ℤ :=
  2 * (wq_lv o s.head - wq_ht o s.head) + (if s.tail = none then 0 else 1)

/-- Per particle, every change of shape raises the potential by one. -/
private theorem wq_pw_le (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (o : LocalOrientation) (ho : Framed r o) (i : Fin w.n) (t : ℕ) :
    (∑ u ∈ Finset.range t, (if shapes w r (u + 1) i = shapes w r u i then 0 else 1 : ℤ)) +
      wq_phi o (shapes w r 0 i) ≤ wq_phi o (shapes w r t i) := by
  obtain ⟨hE, hS, hhE, hhS, -⟩ := wq_frame o
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have key : (if shapes w r (t + 1) i = shapes w r t i then 0 else 1 : ℤ) +
        wq_phi o (shapes w r t i) ≤ wq_phi o (shapes w r (t + 1) i) := by
      rcases wq_change w hw r o ho t i with hc | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [hc]
        simp
      · unfold wq_phi
        rw [h2, ite_eq_left h1, ite_eq_right h3]
        split_ifs <;> omega
      · unfold wq_phi
        rw [ite_eq_right h1, ite_eq_left h2]
        rcases h3 with h3 | h3
        · rw [h3, wq_lv_add, wq_ht_add, hE, hhE]
          split_ifs <;> omega
        · rw [h3, wq_lv_add, wq_ht_add, hS, hhS]
          split_ifs <;> omega
    linarith

/-- The work is at most the sum over particles of their changes of shape. -/
private theorem wq_work_le {n : ℕ} (c : ℕ → Fin n → Silbot.Shape) (t : ℕ) :
    (Silbot.work c t : ℤ) ≤
      ∑ i, ∑ u ∈ Finset.range t, (if c (u + 1) i = c u i then 0 else 1 : ℤ) := by
  unfold Silbot.work
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  split_ifs with h
  · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  · obtain ⟨i, hi⟩ : ∃ i, c (u + 1) i ≠ c u i := by
      by_contra hne
      exact h (funext fun i => Classical.byContradiction fun hi => hne ⟨i, hi⟩)
    calc (1 : ℤ) = (if c (u + 1) i = c u i then 0 else 1 : ℤ) := by rw [ite_eq_right hi]
      _ ≤ ∑ j, (if c (u + 1) j = c u j then 0 else 1 : ℤ) :=
        Finset.single_le_sum (f := fun j => (if c (u + 1) j = c u j then 0 else 1 : ℤ))
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)

/-- At most `2n` values come from two families indexed by `n` particles. -/
private theorem wq_card {n : ℕ} (g g' : Fin n → ℤ) (a b : ℤ)
    (h : ∀ v, a ≤ v → v ≤ b → ∃ k, g k = v ∨ g' k = v) : b + 1 - a ≤ 2 * (n : ℤ) := by
  have hsub : Finset.Icc a b ⊆ Finset.univ.image g ∪ Finset.univ.image g' := by
    intro v hv
    rw [Finset.mem_Icc] at hv
    obtain ⟨k, hk | hk⟩ := h v hv.1 hv.2
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Finset.univ.image g) (Finset.univ.image g')
  have h3 : (Finset.univ.image g).card ≤ n := Finset.card_image_le.trans (by simp)
  have h4 : (Finset.univ.image g').card ≤ n := Finset.card_image_le.trans (by simp)
  rw [Int.card_Icc] at h1
  have h5 := Int.self_le_toNat (b + 1 - a)
  omega

/-- Every level between `a` and `b` occurs in the support: if `wq_LvIn o c v` holds for all `v`
with `a ≤ v ≤ b`, then the number of such levels, `b + 1 - a`, is at most `2 * n`, the number
of support nodes (heads and tails) of `c`. -/
private theorem wq_lvin_card {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape) (a b : ℤ)
    (h : ∀ v, a ≤ v → v ≤ b → wq_LvIn o c v) : b + 1 - a ≤ 2 * (n : ℤ) := by
  refine wq_card (fun k => wq_lv o (c k).head) (fun k => wq_lv o ((c k).tail.getD (c k).head))
    a b ?_
  intro v h1 h2
  obtain ⟨k, hk | ⟨x, hx, hk⟩⟩ := h v h1 h2
  · exact ⟨k, Or.inl hk⟩
  · refine ⟨k, Or.inr ?_⟩
    show wq_lv o ((c k).tail.getD (c k).head) = v
    rw [hx, Option.getD_some]
    exact hk

/-! ## The start -/

/-- Along a lattice walk a coordinate that rises by at most one per step takes every intermediate
value. -/
private theorem wq_walk_ivt (S : Set Node) (f : Node → ℤ)
    (hf : ∀ x y, lattice.Adj x y → f y ≤ f x + 1) (c : ℤ) {u v : S}
    (p : (induced S).Walk u v) : f u ≤ c → c ≤ f v → ∃ z ∈ S, f z = c := by
  induction p with
  | @nil x => exact fun h1 h2 => ⟨x, x.2, le_antisymm h1 h2⟩
  | @cons a b d h p ih =>
    intro h1 h2
    by_cases hc : f a = c
    · exact ⟨a, a.2, hc⟩
    · exact ih (by have := hf a b h; omega) h2

/-- On a connected contracted start, such a coordinate takes every value between two heads'. -/
private theorem wq_start_ivt (w : MatterInstance) (hw : Start w) (f : Node → ℤ)
    (hf : ∀ x y, lattice.Adj x y → f y ≤ f x + 1) (i j : Fin w.n) (c : ℤ)
    (h1 : f (w.init j).head ≤ c) (h2 : c ≤ f (w.init i).head) :
    ∃ k, f (w.init k).head = c := by
  have hmem : ∀ k, (w.init k).head ∈ w.occupied := fun k => ⟨k, Amp.mem_occupied_head _⟩
  obtain ⟨p⟩ := SimpleGraph.Connected.preconnected hw.2.1 ⟨_, hmem j⟩ ⟨_, hmem i⟩
  obtain ⟨z, hz, hzc⟩ := wq_walk_ivt w.occupied f hf c p h1 h2
  obtain ⟨k, hk⟩ := hz
  rw [Amp.occupied_of_contracted _ (hw.2.2.2 k), Finset.mem_singleton] at hk
  exact ⟨k, by rw [← hk]; exact hzc⟩

/-- **`O(n²)` work, uniformly**: one constant bounds the work of every admitted run of WRain at
every step by `K n² + K`. -/
theorem work_quadratic : ∃ K : ℕ, ∀ (w : MatterInstance), Start w →
    ∀ (r : Silbot.Run (Fin w.n)), Silbot.Admissible Silbot.lineReading wrain w r →
    ∀ (o : LocalOrientation), Framed r o →
    ∀ t, Silbot.work (shapes w r) t ≤ K * w.n ^ 2 + K := by
  refine ⟨8, fun w hw r _ o ho t => ?_⟩
  have hne : (Finset.univ : Finset (Fin w.n)).Nonempty := ⟨⟨0, hw.1⟩, Finset.mem_univ _⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_min_image Finset.univ (fun i => wq_lv o (w.init i).head) hne
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ (fun i => wq_ht o (w.init i).head) hne
  have hfl : ∀ x y : Node, lattice.Adj x y → wq_lv o y ≤ wq_lv o x + 1 := by
    rintro x y ⟨d, rfl⟩
    rw [wq_lv_add]
    have := (wq_dir o d).1
    omega
  have hfh : ∀ x y : Node, lattice.Adj x y → wq_ht o y ≤ wq_ht o x + 1 := by
    rintro x y ⟨d, rfl⟩
    rw [wq_ht_add]
    have := (wq_dir o d).2
    omega
  have hper : ∀ i, (∑ u ∈ Finset.range t,
      (if shapes w r (u + 1) i = shapes w r u i then 0 else 1 : ℤ)) ≤ 8 * (w.n : ℤ) - 3 := by
    intro i
    have h1 := wq_pw_le w hw r o ho i t
    have h2 : wq_lv o (shapes w r t i).head + 1 - wq_lv o (w.init q).head ≤ 2 * (w.n : ℤ) :=
      wq_lvin_card o (shapes w r t) _ _ (fun v hv1 hv2 =>
        wq_interval w hw r o ho _
          (fun j v' hv1' hv2' => wq_start_ivt w hw (wq_lv o) hfl j q v' hv1' hv2')
          t i v hv1 hv2)
    have h3 : wq_lv o (w.init q).head ≤ wq_lv o (shapes w r 0 i).head :=
      hq i (Finset.mem_univ _)
    have h4 : wq_ht o (w.init p).head ≤ wq_ht o (shapes w r t i).head :=
      (wq_floor_run w hw r o ho _ (fun j => hp j (Finset.mem_univ _)) t i).1
    have h5 : wq_ht o (shapes w r 0 i).head + 1 - wq_ht o (w.init p).head ≤ 2 * (w.n : ℤ) :=
      wq_card (fun k => wq_ht o (w.init k).head) (fun k => wq_ht o (w.init k).head) _ _
        (fun v hv1 hv2 => by
          obtain ⟨k, hk⟩ := wq_start_ivt w hw (wq_ht o) hfh i p v hv1 hv2
          exact ⟨k, Or.inl hk⟩)
    have h6 : wq_phi o (shapes w r t i) ≤
        2 * (wq_lv o (shapes w r t i).head - wq_ht o (shapes w r t i).head) + 1 := by
      unfold wq_phi
      split_ifs <;> omega
    have h7 : wq_phi o (shapes w r 0 i) =
        2 * (wq_lv o (shapes w r 0 i).head - wq_ht o (shapes w r 0 i).head) := by
      have hc : (shapes w r 0 i).tail = none := hw.2.2.2 i
      unfold wq_phi
      rw [ite_eq_left hc, add_zero]
    omega
  have htot := wq_work_le (shapes w r) t
  have hsum : (∑ i : Fin w.n, ∑ u ∈ Finset.range t,
      (if shapes w r (u + 1) i = shapes w r u i then 0 else 1 : ℤ)) ≤
      ∑ _i : Fin w.n, (8 * (w.n : ℤ) - 3) := Finset.sum_le_sum (fun i _ => hper i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn : (0 : ℤ) ≤ (w.n : ℤ) := Nat.cast_nonneg _
  have hfin : (Silbot.work (shapes w r) t : ℤ) ≤ 8 * (w.n : ℤ) ^ 2 + 8 := by nlinarith
  exact_mod_cast hfin

end

end MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain
