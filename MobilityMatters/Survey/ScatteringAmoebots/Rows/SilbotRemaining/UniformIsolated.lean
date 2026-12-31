module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformGeometry
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformCalm

@[expose] public section

/-!
# The uniform SILBOT candidate: an isolated adjacent pair scatters (hub #3147 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #2005 route (notes 11222/11223), candidate of #2017 | `isolated_pair_scatters` | PROVED |

Proof (the route of #3147). Let `g` be the global direction from `i` to `j`. Each end `p` of the
pair has one possible departure `m_p` (its frame is fixed): the response to its single neighbour,
pointing against `g` (`departureAgainstNeighbour`). An end passes through stages 0 (at its base),
1 (expanded along `m_p`) and 2 (contracted at base + `m_p`) only forwards (`iso_stg_step`); after
a departure the two ends are never adjacent again (`iso_sep`, projection on `g` at least 3), so
`k` never sees a head and never moves. Fairness and phasing make some end depart (`iso_start`),
contract (`iso_reach2`, the target is never a head) and then every particle settles
(`iso_settle`); the settled configuration is calm, and `calm_success` concludes.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformCert
open MobilityMatters.Formalization MobilityMatters.Assemble.Matter MobilityMatters.Matter
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-! ## Lattice arithmetic -/

/-- The local port of the global direction `d` in the frame `o`. -/
def isoPort (o : LocalOrientation) (d : ZMod 6) : ZMod 6 :=
  if o.flip then o.rot - d else d - o.rot

/-- `isoPort o d` is the local port of the global direction `d` in frame `o`: applying `o.toGlobal` to it recovers `d`, so `isoPort` inverts `toGlobal`. -/
theorem iso_toGlobal_port (o : LocalOrientation) (d : ZMod 6) : o.toGlobal (isoPort o d) = d := by
  obtain ⟨rot, flip⟩ := o
  revert rot flip d
  decide

/-- The local port with global direction `d` in frame `o` is unique: if `h` says `o.toGlobal a = d`, then `a` is exactly `isoPort o d`. -/
theorem iso_port_unique (o : LocalOrientation) (a d : ZMod 6) (h : o.toGlobal a = d) :
    a = isoPort o d := by
  obtain ⟨rot, flip⟩ := o
  subst h
  revert rot flip a
  decide

/-- The six unit vectors are distinct: if `dirVec a = dirVec b`, then the direction labels `a` and `b` are equal. -/
theorem iso_dirVec_inj (a b : ZMod 6) (h : dirVec a = dirVec b) : a = b := by
  revert a b
  decide

/-- Twice the dot product of any two unit lattice vectors is at most `2` (it is `2` when `d = e`, `1` for neighbours, `0` for directions two apart, and `-2` for opposites). -/
theorem iso_dot_le_two (d e : ZMod 6) :
    SilbotUniformGeometry.latticeDot (dirVec d) (dirVec e) ≤ 2 := by
  revert d e
  decide

/-- Twice the dot product of a unit lattice vector with itself is `2`. -/
theorem iso_dot_self (d : ZMod 6) :
    SilbotUniformGeometry.latticeDot (dirVec d) (dirVec d) = 2 := by
  revert d
  decide

/-- `latticeDot g` is additive in its second argument: the value at `x + y` is the sum of the values at `x` and at `y`. -/
theorem iso_dot_add (g x y : Node) : SilbotUniformGeometry.latticeDot g (x + y) =
    SilbotUniformGeometry.latticeDot g x + SilbotUniformGeometry.latticeDot g y := by
  simp only [SilbotUniformGeometry.latticeDot, Prod.fst_add, Prod.snd_add]
  ring

/-- `latticeDot g` is additive for differences in its second argument: the value at `x - y` is the value at `x` minus the value at `y`. -/
theorem iso_dot_sub (g x y : Node) : SilbotUniformGeometry.latticeDot g (x - y) =
    SilbotUniformGeometry.latticeDot g x - SilbotUniformGeometry.latticeDot g y := by
  simp only [SilbotUniformGeometry.latticeDot, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Negating the first argument negates `latticeDot`: the value for `-g` at `x` is the negation of the value for `g` at `x`. -/
theorem iso_dot_neg (g x : Node) :
    SilbotUniformGeometry.latticeDot (-g) x = - SilbotUniformGeometry.latticeDot g x := by
  simp only [SilbotUniformGeometry.latticeDot, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The projection of the zero node along any `g` is `0`. -/
theorem iso_dot_zero (g : Node) : SilbotUniformGeometry.latticeDot g 0 = 0 := by
  simp [SilbotUniformGeometry.latticeDot]

/-- The one-neighbour departure in every frame. -/
theorem iso_depart (o : LocalOrientation) (a : ZMod 6) :
    SilbotUniformGeometry.latticeDot (dirVec (o.toGlobal a))
      (dirVec (o.toGlobal (SilbotUniformGeometry.response a))) ≤ -1 := by
  obtain ⟨rot, flip⟩ := o
  exact SilbotUniformGeometry.departureAgainstNeighbour rot a flip

/-- A projection of at least 3 on a lattice direction separates two nodes by at least 2. -/
theorem iso_far (d : ZMod 6) (x y : Node)
    (h : 3 ≤ SilbotUniformGeometry.latticeDot (dirVec d) (y - x)) :
    ¬ lattice.Adj x y ∧ x ≠ y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e, rfl⟩
    have h2 := iso_dot_le_two d e
    rw [show x + dirVec e - x = dirVec e by abel] at h
    linarith
  · rintro rfl
    rw [sub_self, iso_dot_zero] at h
    linarith

/-- The pair separation after the departures (`pairProjection`, in node form). -/
theorem iso_sep (d : ZMod 6) (b m b' m' : Node) (hb : b' = b + dirVec d)
    (hm : SilbotUniformGeometry.latticeDot (dirVec d) m ≤ -1)
    (hm' : 1 ≤ SilbotUniformGeometry.latticeDot (dirVec d) m') :
    ¬ lattice.Adj b (b' + m') ∧ ¬ lattice.Adj (b + m) b' ∧ ¬ lattice.Adj (b + m) (b' + m') ∧
      b + m ≠ b' ∧ b + m ≠ b' + m' := by
  subst hb
  have h1 := iso_far d b (b + dirVec d + m') (by
    rw [show b + dirVec d + m' - b = dirVec d + m' by abel, iso_dot_add, iso_dot_self]
    linarith)
  have h2 := iso_far d (b + m) (b + dirVec d) (by
    rw [show b + dirVec d - (b + m) = dirVec d - m by abel, iso_dot_sub, iso_dot_self]
    linarith)
  have h3 := iso_far d (b + m) (b + dirVec d + m') (by
    rw [show b + dirVec d + m' - (b + m) = dirVec d + m' - m by abel, iso_dot_sub, iso_dot_add,
      iso_dot_self]
    linarith)
  exact ⟨h1.1, h2.1, h3.1, h2.2, h3.2⟩

/-- A node at distance at least 3 from `b` is at distance at least 2 from every neighbour of `b`. -/
theorem iso_kfar (b hk : Node) (e : ZMod 6) (h1 : ¬ lattice.Adj hk b)
    (h2 : ∀ z, lattice.Adj hk z → ¬ lattice.Adj z b) :
    ¬ lattice.Adj b hk ∧ ¬ lattice.Adj (b + dirVec e) hk ∧ b + dirVec e ≠ hk := by
  have ha : lattice.Adj b (b + dirVec e) := ⟨e, rfl⟩
  refine ⟨fun h => h1 h.symm, fun h => h2 _ h.symm ha.symm, fun h => ?_⟩
  rw [h] at ha
  exact h1 ha.symm

/-- The geometry of one end `p` of the pair: base `b`, departure `m`, the other end's base `b'`
and departure `m'`, the third particle's node `hk`, and the global direction `d` from `b` to
`b'`. -/
structure IsoGeo (o : LocalOrientation) (b m b' m' hk : Node) (d : ZMod 6) : Prop where
  hb : b' = b + dirVec d
  hm : m = dirVec (o.toGlobal (SilbotUniformGeometry.response (isoPort o d)))
  n1 : ¬ lattice.Adj b hk
  n2 : ¬ lattice.Adj (b + m) hk
  n3 : b + m ≠ hk
  n4 : ¬ lattice.Adj b (b' + m')
  n5 : ¬ lattice.Adj (b + m) b'
  n6 : ¬ lattice.Adj (b + m) (b' + m')
  n7 : b + m ≠ b'
  n8 : b + m ≠ b' + m'

/-- From a geometry record `G : IsoGeo o b m b' m' hk d`, the departure node `b + m` is adjacent to the base `b`, since `G.hm` makes `m` a unit lattice vector. -/
theorem iso_geo_adj {o : LocalOrientation} {b m b' m' hk : Node} {d : ZMod 6}
    (G : IsoGeo o b m b' m' hk d) : lattice.Adj b (b + m) := by
  rw [G.hm]
  exact ⟨_, rfl⟩

/-! ## Views and decisions of the candidate -/

/-- A shape `a : Amp` with `a.tail = none` is contracted: it is the shape with head `a.head` and no tail. -/
theorem iso_amp (a : Amp) (h : a.tail = none) : a = ⟨a.head, none⟩ := by
  cases a
  simp_all

/-- An option `x : Option α` different from `none` is `some a` for some `a : α`. -/
theorem iso_some {α : Type} {x : Option α} (h : x ≠ none) : ∃ a, x = some a := by
  cases x with
  | none => exact absurd rfl h
  | some a => exact ⟨a, rfl⟩

theorem iso_isHead_cell {ι : Type} [DecidableEq ι] (c : ι → Silbot.Shape) (x : Node) :
    SilbotUniformGeometry.isHead (Silbot.cell Silbot.scatteringReading.sensing c x) = true ↔
      Silbot.occupiedAt c x := by
  have hx : Silbot.scatteringReading.sensing.exterior = false := rfl
  unfold Silbot.cell
  by_cases h1 : ∃ i, (c i).head = x ∧ (c i).contracted
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    obtain ⟨i, hi, -⟩ := h1
    exact iff_of_true rfl ⟨i, hi⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : Silbot.occupiedAt c x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact iff_of_true rfl h2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      simp [hx, SilbotUniformGeometry.isHead, h2]

theorem iso_program_single (v : Silbot.View) (a0 : ZMod 6)
    (h : ∀ e, SilbotUniformGeometry.isHead (v.near e) = true ↔ e = a0) :
    SilbotUniformGeometry.program v = .expand (SilbotUniformGeometry.response a0) := by
  unfold SilbotUniformGeometry.program
  simp only
  rw [List.filter_congr (q := fun d : ℕ => decide ((d : ZMod 6) = a0)) (fun x _ => by
    rw [Bool.eq_iff_iff, h, decide_eq_true_iff])]
  clear h
  fin_cases a0 <;> rfl

theorem iso_program_none (v : Silbot.View)
    (h : ∀ e, SilbotUniformGeometry.isHead (v.near e) = false) :
    SilbotUniformGeometry.program v = .stay := by
  unfold SilbotUniformGeometry.program
  simp only
  rw [List.filter_congr (q := fun _ : ℕ => false) (fun x _ => h _)]
  rfl

/-- A particle with no neighbouring head decides `stay`. -/
theorem iso_look_alone {ι : Type} [DecidableEq ι] (c : ι → Silbot.Shape) (p : ι)
    (o : LocalOrientation)
    (h : ∀ y, y ≠ p → ¬ lattice.Adj (c p).head (c y).head) :
    SilbotUniformGeometry.program (Silbot.look Silbot.scatteringReading.sensing c p o) = .stay := by
  apply iso_program_none
  intro e
  rw [Bool.eq_false_iff]
  intro he
  change SilbotUniformGeometry.isHead
    (Silbot.cell Silbot.scatteringReading.sensing c ((c p).neighbour o e)) = true at he
  rw [iso_isHead_cell] at he
  obtain ⟨y, hy⟩ := he
  have hadj := Amp.neighbour_adj (c p) o e
  by_cases hyp : y = p
  · subst hyp
    exact lattice.ne_of_adj hadj hy
  · rw [← hy] at hadj
    exact h y hyp hadj

/-- A particle whose only neighbouring head lies in the global direction `d` expands along the
response of the local port of `d`. -/
theorem iso_look_single {ι : Type} [DecidableEq ι] (c : ι → Silbot.Shape) (p q : ι)
    (o : LocalOrientation) (d : ZMod 6) (hqp : q ≠ p)
    (hq : (c q).head = (c p).head + dirVec d)
    (h : ∀ y, y ≠ p → y ≠ q → ¬ lattice.Adj (c p).head (c y).head) :
    SilbotUniformGeometry.program (Silbot.look Silbot.scatteringReading.sensing c p o) =
      .expand (SilbotUniformGeometry.response (isoPort o d)) := by
  apply iso_program_single
  intro e
  change SilbotUniformGeometry.isHead
    (Silbot.cell Silbot.scatteringReading.sensing c ((c p).neighbour o e)) = true ↔ _
  rw [iso_isHead_cell]
  constructor
  · rintro ⟨y, hy⟩
    have hadj := Amp.neighbour_adj (c p) o e
    by_cases hyp : y = p
    · subst hyp
      exact (lattice.ne_of_adj hadj hy).elim
    by_cases hyq : y = q
    · subst hyq
      rw [hq] at hy
      unfold Amp.neighbour at hy
      exact iso_port_unique o e d (iso_dirVec_inj _ _ (add_left_cancel hy)).symm
    · rw [← hy] at hadj
      exact (h y hyp hyq hadj).elim
  · rintro rfl
    refine ⟨q, ?_⟩
    rw [hq]
    unfold Amp.neighbour
    rw [iso_toGlobal_port]

/-! ## One event -/

theorem iso_step_cases {ι : Type} [DecidableEq ι] (s : Silbot.State ι)
    (o : ι → LocalOrientation) (e : Silbot.Event ι) (p : ι) :
    ((s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).shape p =
        s.shape p ∧
      (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).pending p =
        s.pending p) ∨
    (s.pending p = none ∧
      (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).shape p =
        s.shape p ∧
      (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).pending p =
        some (Silbot.resolve (s.shape p) (o p) (SilbotUniformGeometry.program
          (Silbot.look Silbot.scatteringReading.sensing s.shape p (o p))))) ∨
    (∃ a, s.pending p = some a ∧
      (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).shape p =
        Silbot.moveShape s.shape p a ∧
      (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).pending p =
        none) := by
  cases e with
  | idle => exact Or.inl ⟨rfl, rfl⟩
  | look x =>
    by_cases hx : x = p
    · subst hx
      by_cases hn : s.pending x = none
      · refine Or.inr (Or.inl ⟨hn, ?_, ?_⟩) <;> simp [Silbot.State.step, hn]
      · exact Or.inl (by simp [Silbot.State.step, hn])
    · refine Or.inl ?_
      simp only [Silbot.State.step]
      split_ifs <;> simp [Ne.symm hx]
  | move x =>
    cases ha : s.pending x with
    | none => exact Or.inl (by simp [Silbot.State.step, ha])
    | some a =>
      by_cases hx : x = p
      · subst hx
        exact Or.inr (Or.inr ⟨a, ha, by simp [Silbot.State.step, ha],
          by simp [Silbot.State.step, ha]⟩)
      · refine Or.inl ?_
        simp [Silbot.State.step, ha, Ne.symm hx]

theorem iso_step_move {ι : Type} [DecidableEq ι] (s : Silbot.State ι)
    (o : ι → LocalOrientation) (p : ι) (a : Silbot.Decision) (h : s.pending p = some a) :
    (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o (.move p)).shape p =
        Silbot.moveShape s.shape p a ∧
      (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o
        (.move p)).pending p = none := by
  simp [Silbot.State.step, h]

theorem iso_move_contracted {ι : Type} [DecidableEq ι] (c : ι → Silbot.Shape) (p : ι) (x : Node)
    (hc : c p = ⟨x, none⟩) (a : Silbot.Decision) :
    Silbot.moveShape c p a = c p ∨ ∃ w, a = .toward w ∧ Silbot.moveShape c p a = ⟨x, some w⟩ := by
  unfold Silbot.moveShape
  rw [hc]
  cases a with
  | stay => exact Or.inl rfl
  | toward w =>
    dsimp only
    split_ifs
    · exact Or.inr ⟨w, rfl, rfl⟩
    · exact Or.inl rfl

theorem iso_move_expanded {ι : Type} [DecidableEq ι] (c : ι → Silbot.Shape) (p : ι) (x w : Node)
    (hc : c p = ⟨x, some w⟩) (a : Silbot.Decision) :
    (Silbot.occupiedAt c w → Silbot.moveShape c p a = ⟨x, some w⟩) ∧
      (¬ Silbot.occupiedAt c w → Silbot.moveShape c p a = ⟨w, none⟩) := by
  constructor
  · intro h
    unfold Silbot.moveShape
    rw [hc]
    cases a <;> exact ite_eq_left_of_eq_true _ _ (eq_true h)
  · intro h
    unfold Silbot.moveShape
    rw [hc]
    cases a <;> exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- A contracted particle with no neighbouring head and no pending expansion keeps its shape and
gets no pending expansion. -/
theorem iso_quiet_step {ι : Type} [DecidableEq ι] (s : Silbot.State ι)
    (o : ι → LocalOrientation) (e : Silbot.Event ι) (p : ι) (x : Node)
    (hs : s.shape p = ⟨x, none⟩) (hpd : s.pending p = none ∨ s.pending p = some .stay)
    (hal : ∀ y, y ≠ p → ¬ lattice.Adj (s.shape p).head (s.shape y).head) :
    (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).shape p =
        ⟨x, none⟩ ∧
      ((s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).pending p =
        none ∨
      (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).pending p =
        some .stay) := by
  rcases iso_step_cases s o e p with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨a, ha, h1, h2⟩
  · rw [h1, h2]
    exact ⟨hs, hpd⟩
  · rw [h1, h2, iso_look_alone s.shape p (o p) hal]
    exact ⟨hs, Or.inr rfl⟩
  · have hstay : a = .stay := by
      rcases hpd with h | h
      · rw [h] at ha
        cases ha
      · rw [h] at ha
        exact (Option.some.inj ha).symm
    subst hstay
    rw [h1, h2]
    refine ⟨?_, Or.inl rfl⟩
    rcases iso_move_contracted s.shape p x hs .stay with h | ⟨w', hw, -⟩
    · rw [h, hs]
    · cases hw

/-! ## The stages of an end of the pair -/

/-- Stage 0: at the base, contracted; pending nothing, `stay`, or the departure. -/
def IsoS0 {ι : Type} (s : Silbot.State ι) (p : ι) (b m : Node) : Prop :=
  s.shape p = ⟨b, none⟩ ∧ (s.pending p = none ∨ s.pending p = some .stay ∨
    s.pending p = some (.toward (b + m)))

/-- Stage 1: expanded from the base along the departure. -/
def IsoS1 {ι : Type} (s : Silbot.State ι) (p : ι) (b m : Node) : Prop :=
  s.shape p = ⟨b, some (b + m)⟩

/-- Stage 2: contracted at the departure node; pending nothing or `stay`. -/
def IsoS2 {ι : Type} (s : Silbot.State ι) (p : ι) (b m : Node) : Prop :=
  s.shape p = ⟨b + m, none⟩ ∧ (s.pending p = none ∨ s.pending p = some .stay)

def IsoStg {ι : Type} (s : Silbot.State ι) (p : ι) (b m : Node) : Prop :=
  IsoS0 s p b m ∨ IsoS1 s p b m ∨ IsoS2 s p b m

/-- A particle is settled: contracted, pending nothing or `stay`. -/
def IsoSettled {ι : Type} (s : Silbot.State ι) (p : ι) : Prop :=
  (s.shape p).tail = none ∧ (s.pending p = none ∨ s.pending p = some .stay)

/-- The third particle: fixed at `hk`, pending nothing or `stay`. -/
def IsoFixed {ι : Type} (s : Silbot.State ι) (k : ι) (hk : Node) : Prop :=
  s.shape k = ⟨hk, none⟩ ∧ (s.pending k = none ∨ s.pending k = some .stay)

theorem iso_head {ι : Type} {s : Silbot.State ι} {p : ι} {b m : Node} (h : IsoStg s p b m) :
    (s.shape p).head = b ∨ (IsoS2 s p b m ∧ (s.shape p).head = b + m) := by
  rcases h with h | h | h
  · left
    rw [h.1]
  · left
    have h' : s.shape p = ⟨b, some (b + m)⟩ := h
    rw [h']
  · right
    exact ⟨h, by rw [h.1]⟩

/-- The decisions of an end `p` of the pair. -/
theorem iso_decide {ι : Type} [DecidableEq ι] (s : Silbot.State ι) (o : ι → LocalOrientation)
    (p q k : ι) (hqp : q ≠ p) (hall : ∀ y, y = p ∨ y = q ∨ y = k)
    {b m b' m' hk : Node} {d : ZMod 6} (G : IsoGeo (o p) b m b' m' hk d)
    (hq : IsoStg s q b' m') (hkh : (s.shape k).head = hk) :
    (s.shape p = ⟨b, none⟩ → (s.shape q).head = b' →
      Silbot.resolve (s.shape p) (o p) (SilbotUniformGeometry.program
        (Silbot.look Silbot.scatteringReading.sensing s.shape p (o p))) = .toward (b + m)) ∧
    (s.shape p = ⟨b, none⟩ → IsoS2 s q b' m' →
      Silbot.resolve (s.shape p) (o p) (SilbotUniformGeometry.program
        (Silbot.look Silbot.scatteringReading.sensing s.shape p (o p))) = .stay) ∧
    (s.shape p = ⟨b + m, none⟩ →
      Silbot.resolve (s.shape p) (o p) (SilbotUniformGeometry.program
        (Silbot.look Silbot.scatteringReading.sensing s.shape p (o p))) = .stay) := by
  refine ⟨fun hp hqb => ?_, fun hp hq2 => ?_, fun hp => ?_⟩
  · rw [iso_look_single s.shape p q (o p) d hqp (by rw [hqb, hp]; exact G.hb) ?_]
    · rw [hp, G.hm]
      rfl
    · intro y hyp hyq
      rcases hall y with rfl | rfl | rfl
      · exact absurd rfl hyp
      · exact absurd rfl hyq
      · rw [hkh, hp]
        exact G.n1
  · rw [iso_look_alone s.shape p (o p) ?_]
    · rfl
    · intro y hyp
      rcases hall y with rfl | rfl | rfl
      · exact absurd rfl hyp
      · rw [hp, hq2.1]
        exact G.n4
      · rw [hkh, hp]
        exact G.n1
  · rw [iso_look_alone s.shape p (o p) ?_]
    · rfl
    · intro y hyp
      rcases hall y with rfl | rfl | rfl
      · exact absurd rfl hyp
      · rw [hp]
        rcases iso_head hq with h' | ⟨-, h'⟩
        · rw [h']
          exact G.n5
        · rw [h']
          exact G.n6
      · rw [hkh, hp]
        exact G.n2

/-- One event keeps an end of the pair in its stages, and the stages only advance. -/
theorem iso_stg_step {ι : Type} [DecidableEq ι] (s : Silbot.State ι) (o : ι → LocalOrientation)
    (e : Silbot.Event ι) (p q k : ι) (hqp : q ≠ p) (hall : ∀ y, y = p ∨ y = q ∨ y = k)
    {b m b' m' hk : Node} {d : ZMod 6} (G : IsoGeo (o p) b m b' m' hk d)
    (hp : IsoStg s p b m) (hq : IsoStg s q b' m') (hkh : (s.shape k).head = hk) :
    IsoStg (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e) p b m ∧
    (IsoS1 s p b m ∨ IsoS2 s p b m →
      IsoS1 (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e) p b m ∨
      IsoS2 (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e) p b m) ∧
    (IsoS2 s p b m →
      IsoS2 (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e) p b m) := by
  have D := iso_decide s o p q k hqp hall G hq hkh
  have t2 : IsoS2 s p b m →
      IsoS2 (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e) p b m := by
    intro h
    refine iso_quiet_step s o e p (b + m) h.1 h.2 ?_
    intro y hyp
    rcases hall y with rfl | rfl | rfl
    · exact absurd rfl hyp
    · rw [h.1]
      rcases iso_head hq with h' | ⟨-, h'⟩
      · rw [h']
        exact G.n5
      · rw [h']
        exact G.n6
    · rw [h.1, hkh]
      exact G.n2
  have t1 : IsoS1 s p b m →
      IsoS1 (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e) p b m ∨
      IsoS2 (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e) p b m := by
    intro h
    have h' : s.shape p = ⟨b, some (b + m)⟩ := h
    rcases iso_step_cases s o e p with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨a, -, h1, h2⟩
    · exact Or.inl (h1.trans h')
    · exact Or.inl (h1.trans h')
    · by_cases hocc : Silbot.occupiedAt s.shape (b + m)
      · rw [(iso_move_expanded s.shape p b (b + m) h' a).1 hocc] at h1
        exact Or.inl h1
      · rw [(iso_move_expanded s.shape p b (b + m) h' a).2 hocc] at h1
        exact Or.inr ⟨h1, Or.inl h2⟩
  have t0 : IsoS0 s p b m →
      IsoStg (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e) p b m := by
    rintro ⟨hs, hpd⟩
    rcases iso_step_cases s o e p with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨a, ha, h1, h2⟩
    · exact Or.inl ⟨h1.trans hs, by rw [h2]; exact hpd⟩
    · refine Or.inl ⟨h1.trans hs, ?_⟩
      rw [h2]
      rcases iso_head hq with hqb | ⟨hq2, -⟩
      · rw [D.1 hs hqb]
        exact Or.inr (Or.inr rfl)
      · rw [D.2.1 hs hq2]
        exact Or.inr (Or.inl rfl)
    · rcases iso_move_contracted s.shape p b hs a with hm | ⟨w', rfl, hm⟩
      · exact Or.inl ⟨by rw [h1, hm, hs], Or.inl h2⟩
      · rcases hpd with h | h | h <;> rw [h] at ha
        · cases ha
        · cases ha
        · cases ha
          exact Or.inr (Or.inl (h1.trans hm))
  refine ⟨?_, ?_, t2⟩
  · rcases hp with h | h | h
    · exact t0 h
    · rcases t1 h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inr (t2 h))
  · rintro (h | h)
    · exact t1 h
    · exact Or.inr (t2 h)

/-- An expanded end contracts at its next Move: its target is never a head. -/
theorem iso_prog1 {ι : Type} [DecidableEq ι] (s : Silbot.State ι) (o : ι → LocalOrientation)
    (p q k : ι) (hall : ∀ y, y = p ∨ y = q ∨ y = k)
    {b m b' m' hk : Node} {d : ZMod 6} (G : IsoGeo (o p) b m b' m' hk d)
    (hp1 : IsoS1 s p b m) (hq : IsoStg s q b' m') (hkh : (s.shape k).head = hk)
    (a : Silbot.Decision) (ha : s.pending p = some a) :
    IsoS2 (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o (.move p))
      p b m := by
  have hp1' : s.shape p = ⟨b, some (b + m)⟩ := hp1
  obtain ⟨h1, h2⟩ := iso_step_move s o p a ha
  have hocc : ¬ Silbot.occupiedAt s.shape (b + m) := by
    rintro ⟨y, hy⟩
    rcases hall y with rfl | rfl | rfl
    · rw [hp1'] at hy
      exact lattice.ne_of_adj (iso_geo_adj G) hy
    · rcases iso_head hq with h | ⟨-, h⟩
      · rw [h] at hy
        exact G.n7 hy.symm
      · rw [h] at hy
        exact G.n8 hy.symm
    · rw [hkh] at hy
      exact G.n3 hy.symm
  refine ⟨?_, Or.inl h2⟩
  rw [h1, (iso_move_expanded s.shape p b (b + m) hp1' a).2 hocc]

/-- A contracted end with a pending departure expands at its next Move while nobody is
expanded. -/
theorem iso_prog0 {ι : Type} [DecidableEq ι] (s : Silbot.State ι) (o : ι → LocalOrientation)
    (p q k : ι) (hall : ∀ y, y = p ∨ y = q ∨ y = k)
    {b m b' m' hk : Node} {d : ZMod 6} (G : IsoGeo (o p) b m b' m' hk d)
    (hp : s.shape p = ⟨b, none⟩) (hqt : (s.shape q).tail = none) (hkt : (s.shape k).tail = none)
    (ha : s.pending p = some (.toward (b + m))) :
    (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o (.move p)).shape p =
      ⟨b, some (b + m)⟩ := by
  obtain ⟨h1, -⟩ := iso_step_move s o p _ ha
  rw [h1]
  have hfree : ¬ Silbot.edgeOccupied s.shape b (b + m) := by
    rintro ⟨y, hy⟩
    have ht : (s.shape y).tail = none := by
      rcases hall y with rfl | rfl | rfl
      · rw [hp]
      · exact hqt
      · exact hkt
    unfold Silbot.Uses at hy
    rw [ht] at hy
    simp at hy
  unfold Silbot.moveShape
  rw [hp]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨iso_geo_adj G, hfree⟩)]

/-- While both ends stay at their bases, the pending decision of `p` is nothing or the
departure. -/
theorem iso_pend_step {ι : Type} [DecidableEq ι] (s : Silbot.State ι) (o : ι → LocalOrientation)
    (e : Silbot.Event ι) (p q k : ι) (hqp : q ≠ p) (hall : ∀ y, y = p ∨ y = q ∨ y = k)
    {b m b' m' hk : Node} {d : ZMod 6} (G : IsoGeo (o p) b m b' m' hk d)
    (hp : s.shape p = ⟨b, none⟩) (hqb : (s.shape q).head = b') (hq : IsoStg s q b' m')
    (hkh : (s.shape k).head = hk)
    (hpd : s.pending p = none ∨ s.pending p = some (.toward (b + m))) :
    (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).pending p = none ∨
    (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).pending p =
      some (.toward (b + m)) := by
  rcases iso_step_cases s o e p with ⟨-, h2⟩ | ⟨-, -, h2⟩ | ⟨a, -, -, h2⟩
  · rw [h2]
    exact hpd
  · rw [h2, (iso_decide s o p q k hqp hall G hq hkh).1 hp hqb]
    exact Or.inr rfl
  · rw [h2]
    exact Or.inl rfl

/-- Once an end of the pair has departed, a settled end stays settled. -/
theorem iso_settle_step {ι : Type} [DecidableEq ι] (s : Silbot.State ι)
    (o : ι → LocalOrientation) (e : Silbot.Event ι) (p q k : ι) (hqp : q ≠ p)
    (hall : ∀ y, y = p ∨ y = q ∨ y = k)
    {b m b' m' hk : Node} {d : ZMod 6} (G : IsoGeo (o p) b m b' m' hk d)
    (hp : IsoStg s p b m) (hq : IsoStg s q b' m') (hkh : (s.shape k).head = hk)
    (hS : IsoSettled s p) (hfree : IsoS2 s p b m ∨ IsoS2 s q b' m') :
    IsoSettled (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e) p := by
  have hal : ∀ y, y ≠ p → ¬ lattice.Adj (s.shape p).head (s.shape y).head := by
    intro y hyp
    rcases hp with h | h | h
    · rcases hfree with h2 | h2
      · exfalso
        exact lattice.ne_of_adj (iso_geo_adj G) (congrArg Amp.head (h.1.symm.trans h2.1))
      · rcases hall y with rfl | rfl | rfl
        · exact absurd rfl hyp
        · rw [h.1, h2.1]
          exact G.n4
        · rw [h.1, hkh]
          exact G.n1
    · exfalso
      have h' : s.shape p = ⟨b, some (b + m)⟩ := h
      have ht := hS.1
      rw [h'] at ht
      cases ht
    · rcases hall y with rfl | rfl | rfl
      · exact absurd rfl hyp
      · rw [h.1]
        rcases iso_head hq with h' | ⟨-, h'⟩
        · rw [h']
          exact G.n5
        · rw [h']
          exact G.n6
      · rw [h.1, hkh]
        exact G.n2
  have hx : s.shape p = ⟨(s.shape p).head, none⟩ := iso_amp _ hS.1
  have h := iso_quiet_step s o e p _ hx hS.2 hal
  exact ⟨by rw [h.1], h.2⟩

/-! ## Along the run -/

theorem iso_mono {ι : Type} [DecidableEq ι] (s : ℕ → Silbot.State ι) (o : ι → LocalOrientation)
    (ev : ℕ → Silbot.Event ι)
    (hs : ∀ t, s (t + 1) =
      (s t).step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o (ev t))
    (p q k : ι) (hqp : q ≠ p) (hall : ∀ y, y = p ∨ y = q ∨ y = k)
    {b m b' m' hk : Node} {d : ZMod 6} (G : IsoGeo (o p) b m b' m' hk d)
    (hinv : ∀ t, IsoStg (s t) p b m ∧ IsoStg (s t) q b' m' ∧ ((s t).shape k).head = hk) :
    (∀ t u, t ≤ u → (IsoS1 (s t) p b m ∨ IsoS2 (s t) p b m) →
      (IsoS1 (s u) p b m ∨ IsoS2 (s u) p b m)) ∧
    (∀ t u, t ≤ u → IsoS2 (s t) p b m → IsoS2 (s u) p b m) := by
  have st := fun t => iso_stg_step (s t) o (ev t) p q k hqp hall G (hinv t).1 (hinv t).2.1
    (hinv t).2.2
  constructor
  · intro t u htu h
    induction u, htu using Nat.le_induction with
    | base => exact h
    | succ n _ ih =>
      rw [hs]
      exact (st n).2.1 ih
  · intro t u htu h
    induction u, htu using Nat.le_induction with
    | base => exact h
    | succ n _ ih =>
      rw [hs]
      exact (st n).2.2 ih

theorem iso_reach2 {ι : Type} [DecidableEq ι] (s : ℕ → Silbot.State ι)
    (o : ι → LocalOrientation) (ev : ℕ → Silbot.Event ι)
    (hs : ∀ t, s (t + 1) =
      (s t).step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o (ev t))
    (p q k : ι) (hqp : q ≠ p) (hall : ∀ y, y = p ∨ y = q ∨ y = k)
    {b m b' m' hk : Node} {d : ZMod 6} (G : IsoGeo (o p) b m b' m' hk d)
    (hinv : ∀ t, IsoStg (s t) p b m ∧ IsoStg (s t) q b' m' ∧ ((s t).shape k).head = hk)
    (hmove : ∀ t, ∃ u ≥ t, ev u = .move p)
    (hph : ∀ u, ev u = .move p → (s u).pending p ≠ none)
    (t : ℕ) (h : IsoS1 (s t) p b m ∨ IsoS2 (s t) p b m) : ∃ u ≥ t, IsoS2 (s u) p b m := by
  obtain ⟨u, hu, hev⟩ := hmove t
  rcases (iso_mono s o ev hs p q k hqp hall G hinv).1 t u hu h with h1 | h2
  · obtain ⟨a, ha⟩ := iso_some (hph u hev)
    refine ⟨u + 1, by omega, ?_⟩
    rw [hs, hev]
    exact iso_prog1 (s u) o p q k hall G h1 (hinv u).2.1 (hinv u).2.2 a ha
  · exact ⟨u, hu, h2⟩

theorem iso_settle {ι : Type} [DecidableEq ι] (s : ℕ → Silbot.State ι)
    (o : ι → LocalOrientation) (ev : ℕ → Silbot.Event ι)
    (hs : ∀ t, s (t + 1) =
      (s t).step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o (ev t))
    (p q k : ι) (hqp : q ≠ p) (hall : ∀ y, y = p ∨ y = q ∨ y = k)
    {b m b' m' hk : Node} {d : ZMod 6} (G : IsoGeo (o p) b m b' m' hk d)
    (hinv : ∀ t, IsoStg (s t) p b m ∧ IsoStg (s t) q b' m' ∧ ((s t).shape k).head = hk)
    (hmove : ∀ t, ∃ u ≥ t, ev u = .move p)
    (hph : ∀ u, ev u = .move p → (s u).pending p ≠ none)
    (T : ℕ) (hT : ∀ t ≥ T, IsoS2 (s t) p b m ∨ IsoS2 (s t) q b' m') :
    ∃ u ≥ T, ∀ v ≥ u, IsoSettled (s v) p := by
  have persist : ∀ u, T ≤ u → IsoSettled (s u) p → ∀ v ≥ u, IsoSettled (s v) p := by
    intro u hu h v hv
    induction v, hv using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      rw [hs]
      exact iso_settle_step (s n) o (ev n) p q k hqp hall G (hinv n).1 (hinv n).2.1
        (hinv n).2.2 ih (hT n (le_trans hu hn))
  suffices hex : ∃ u ≥ T, IsoSettled (s u) p by
    obtain ⟨u, hu, h⟩ := hex
    exact ⟨u, hu, persist u hu h⟩
  obtain ⟨u1, hu1, hev1⟩ := hmove T
  obtain ⟨a, ha⟩ := iso_some (hph u1 hev1)
  have hpn : (s (u1 + 1)).pending p = none := by
    rw [hs, hev1]
    exact (iso_step_move (s u1) o p a ha).2
  rcases (hinv (u1 + 1)).1 with h | h | h
  · exact ⟨u1 + 1, by omega, by rw [h.1], Or.inl hpn⟩
  · obtain ⟨u2, hu2, hev2⟩ := hmove (u1 + 1)
    rcases (iso_mono s o ev hs p q k hqp hall G hinv).1 (u1 + 1) u2 hu2 (Or.inl h) with h1 | h2
    · obtain ⟨a2, ha2⟩ := iso_some (hph u2 hev2)
      have h3 : IsoS2 (s (u2 + 1)) p b m := by
        rw [hs, hev2]
        exact iso_prog1 (s u2) o p q k hall G h1 (hinv u2).2.1 (hinv u2).2.2 a2 ha2
      exact ⟨u2 + 1, by omega, by rw [h3.1], h3.2⟩
    · exact ⟨u2, by omega, by rw [h2.1], h2.2⟩
  · exact ⟨u1 + 1, by omega, by rw [h.1], h.2⟩

/-- If both ends stayed at their bases forever, the first Move of `p` would expand it. -/
theorem iso_start {ι : Type} [DecidableEq ι] (s : ℕ → Silbot.State ι)
    (o : ι → LocalOrientation) (ev : ℕ → Silbot.Event ι)
    (hs : ∀ t, s (t + 1) =
      (s t).step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o (ev t))
    (p q k : ι) (hqp : q ≠ p) (hall : ∀ y, y = p ∨ y = q ∨ y = k)
    {b m b' m' hk : Node} {d : ZMod 6} (G : IsoGeo (o p) b m b' m' hk d)
    (hkh : ∀ t, (s t).shape k = ⟨hk, none⟩)
    (H : ∀ t, IsoS0 (s t) p b m ∧ IsoS0 (s t) q b' m')
    (h0 : (s 0).pending p = none) (hmove : ∃ u, ev u = .move p)
    (hph : ∀ u, ev u = .move p → (s u).pending p ≠ none) : False := by
  have pend : ∀ t, (s t).pending p = none ∨ (s t).pending p = some (.toward (b + m)) := by
    intro t
    induction t with
    | zero => exact Or.inl h0
    | succ n ih =>
      rw [hs]
      exact iso_pend_step (s n) o (ev n) p q k hqp hall G (H n).1.1 (by rw [(H n).2.1])
        (Or.inl (H n).2) (by rw [hkh n]) ih
  obtain ⟨u, hu⟩ := hmove
  have ha : (s u).pending p = some (.toward (b + m)) := (pend u).resolve_left (hph u hu)
  have h1 := iso_prog0 (s u) o p q k hall G (H u).1.1 (by rw [(H u).2.1]) (by rw [hkh u]) ha
  have h2 := (H (u + 1)).1.1
  rw [hs, hu, h1] at h2
  simp at h2

/-- Among three particles, non-adjacency of the three pairs gives non-adjacency of all distinct
pairs. -/
theorem iso_pairwise {ι : Type} (p q k : ι) (hall : ∀ y, y = p ∨ y = q ∨ y = k) (f : ι → Node)
    (h1 : ¬ lattice.Adj (f p) (f q)) (h2 : ¬ lattice.Adj (f p) (f k))
    (h3 : ¬ lattice.Adj (f q) (f k)) : ∀ x y, x ≠ y → ¬ lattice.Adj (f x) (f y) := by
  intro x y hxy
  rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact h1
    | exact h2
    | exact h3
    | exact fun h => h1 h.symm
    | exact fun h => h2 h.symm
    | exact fun h => h3 h.symm

theorem isolated_pair_scatters (w : MatterInstance) (hn : w.n = 3)
    (hw : model_silbot.admits SilbotUniformGeometry.program w)
    (i j k : Fin w.n) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hadj : lattice.Adj (w.init i).head (w.init j).head)
    (hfar : ∀ x ∈ [(w.init i).head, (w.init j).head], ¬ lattice.Adj (w.init k).head x ∧
      ∀ z, lattice.Adj (w.init k).head z → ¬ lattice.Adj z x)
    (r : Silbot.Run (Fin w.n))
    (hr : Silbot.Admissible Silbot.scatteringReading SilbotUniformGeometry.program w r) :
    ∃ t, Silbot.successAt Silbot.scatteringReading w (fun u =>
      (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init u).shape) t := by
  have hstep : ∀ t,
      r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init (t + 1) =
      (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init t).step
        SilbotUniformGeometry.program Silbot.scatteringReading.sensing r.orient (r.ev t) :=
    fun t => rfl
  have hfair : Silbot.Fair r := hr.2.2
  have hph : Silbot.Phased r
      (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init) := hr.2.1
  have hcon : ∀ y, (w.init y).tail = none := hw.2.2.2
  have hall : ∀ y, y = i ∨ y = j ∨ y = k := by
    intro y
    by_contra hc
    have h1 : y.val ≠ i.val := fun h => hc (Or.inl (Fin.ext h))
    have h2 : y.val ≠ j.val := fun h => hc (Or.inr (Or.inl (Fin.ext h)))
    have h3 : y.val ≠ k.val := fun h => hc (Or.inr (Or.inr (Fin.ext h)))
    have h4 : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h5 : k.val ≠ i.val := fun h => hki (Fin.ext h)
    have h6 : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    have := y.isLt
    have := i.isLt
    have := j.isLt
    have := k.isLt
    omega
  have hallj : ∀ y, y = j ∨ y = i ∨ y = k := fun y => by
    rcases hall y with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  obtain ⟨d0, hd0⟩ := hadj
  have hfi := hfar (w.init i).head (by simp)
  have hfj := hfar (w.init j).head (by simp)
  set s := r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init
    with hs_def
  set o := r.orient with ho
  set bi := (w.init i).head with hbi_def
  set bj := (w.init j).head with hbj_def
  set hk := (w.init k).head with hk_def
  set mi : Node := dirVec ((o i).toGlobal (SilbotUniformGeometry.response (isoPort (o i) d0)))
    with hmi
  set mj : Node :=
    dirVec ((o j).toGlobal (SilbotUniformGeometry.response (isoPort (o j) (d0 + 3)))) with hmj
  have hDi : SilbotUniformGeometry.latticeDot (dirVec d0) mi ≤ -1 := by
    have h := iso_depart (o i) (isoPort (o i) d0)
    rwa [iso_toGlobal_port] at h
  have hDj' : SilbotUniformGeometry.latticeDot (dirVec (d0 + 3)) mj ≤ -1 := by
    have h := iso_depart (o j) (isoPort (o j) (d0 + 3))
    rwa [iso_toGlobal_port] at h
  have hDj : 1 ≤ SilbotUniformGeometry.latticeDot (dirVec d0) mj := by
    have h := hDj'
    rw [dirVec_add_three, iso_dot_neg] at h
    linarith
  have hDi' : 1 ≤ SilbotUniformGeometry.latticeDot (dirVec (d0 + 3)) mi := by
    rw [dirVec_add_three, iso_dot_neg]
    linarith
  have hbi : bi = bj + dirVec (d0 + 3) := by
    rw [dirVec_add_three, hd0]
    abel
  have si := iso_sep d0 bi mi bj mj hd0 hDi hDj
  have sj := iso_sep (d0 + 3) bj mj bi mi hbi hDj' hDi'
  have ki := iso_kfar bi hk ((o i).toGlobal (SilbotUniformGeometry.response (isoPort (o i) d0)))
    hfi.1 hfi.2
  have kj := iso_kfar bj hk
    ((o j).toGlobal (SilbotUniformGeometry.response (isoPort (o j) (d0 + 3)))) hfj.1 hfj.2
  have Gi : IsoGeo (o i) bi mi bj mj hk d0 :=
    ⟨hd0, rfl, ki.1, ki.2.1, ki.2.2, si.1, si.2.1, si.2.2.1, si.2.2.2.1, si.2.2.2.2⟩
  have Gj : IsoGeo (o j) bj mj bi mi hk (d0 + 3) :=
    ⟨hbi, rfl, kj.1, kj.2.1, kj.2.2, sj.1, sj.2.1, sj.2.2.1, sj.2.2.2.1, sj.2.2.2.2⟩
  have inv : ∀ t, IsoStg (s t) i bi mi ∧ IsoStg (s t) j bj mj ∧ IsoFixed (s t) k hk := by
    intro t
    induction t with
    | zero =>
      have e0 : ∀ y, (s 0).shape y = ⟨(w.init y).head, none⟩ := fun y => iso_amp _ (hcon y)
      exact ⟨Or.inl ⟨e0 i, Or.inl rfl⟩, Or.inl ⟨e0 j, Or.inl rfl⟩, e0 k, Or.inl rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hkh : ((s n).shape k).head = hk := by rw [h3.1]
      rw [hstep]
      refine ⟨(iso_stg_step (s n) o (r.ev n) i j k hij.symm hall Gi h1 h2 hkh).1,
        (iso_stg_step (s n) o (r.ev n) j i k hij hallj Gj h2 h1 hkh).1, ?_⟩
      refine iso_quiet_step (s n) o (r.ev n) k hk h3.1 h3.2 ?_
      intro y hy
      rw [h3.1]
      rcases hall y with h' | h' | h'
      · rw [h']
        rcases iso_head h1 with h'' | ⟨-, h''⟩
        · rw [h'']
          exact fun a => Gi.n1 a.symm
        · rw [h'']
          exact fun a => Gi.n2 a.symm
      · rw [h']
        rcases iso_head h2 with h'' | ⟨-, h''⟩
        · rw [h'']
          exact fun a => Gj.n1 a.symm
        · rw [h'']
          exact fun a => Gj.n2 a.symm
      · exact absurd h' hy
  have invI : ∀ t, IsoStg (s t) i bi mi ∧ IsoStg (s t) j bj mj ∧ ((s t).shape k).head = hk :=
    fun t => ⟨(inv t).1, (inv t).2.1, by rw [(inv t).2.2.1]⟩
  have invJ : ∀ t, IsoStg (s t) j bj mj ∧ IsoStg (s t) i bi mi ∧ ((s t).shape k).head = hk :=
    fun t => ⟨(inv t).2.1, (inv t).1, by rw [(inv t).2.2.1]⟩
  have hmove : ∀ p t, ∃ u ≥ t, r.ev u = .move p := fun p t => (hfair p t).2
  have hphm : ∀ p u, r.ev u = .move p → (s u).pending p ≠ none := fun p u h => (hph u p).2 h
  -- some end of the pair departs
  have hA : ∃ t, (IsoS1 (s t) i bi mi ∨ IsoS2 (s t) i bi mi) ∨
      (IsoS1 (s t) j bj mj ∨ IsoS2 (s t) j bj mj) := by
    by_contra hc
    have H : ∀ t, IsoS0 (s t) i bi mi ∧ IsoS0 (s t) j bj mj := by
      intro t
      refine ⟨?_, ?_⟩
      · rcases (inv t).1 with h | h | h
        · exact h
        · exact absurd ⟨t, Or.inl (Or.inl h)⟩ hc
        · exact absurd ⟨t, Or.inl (Or.inr h)⟩ hc
      · rcases (inv t).2.1 with h | h | h
        · exact h
        · exact absurd ⟨t, Or.inr (Or.inl h)⟩ hc
        · exact absurd ⟨t, Or.inr (Or.inr h)⟩ hc
    obtain ⟨u, -, hu⟩ := hmove i 0
    exact iso_start s o r.ev hstep i j k hij.symm hall Gi (fun t => (inv t).2.2.1) H rfl
      ⟨u, hu⟩ (hphm i)
  -- it reaches its departure node
  have hB : ∃ T, IsoS2 (s T) i bi mi ∨ IsoS2 (s T) j bj mj := by
    obtain ⟨t, h | h⟩ := hA
    · obtain ⟨u, -, hu⟩ := iso_reach2 s o r.ev hstep i j k hij.symm hall Gi invI (hmove i)
        (hphm i) t h
      exact ⟨u, Or.inl hu⟩
    · obtain ⟨u, -, hu⟩ := iso_reach2 s o r.ev hstep j i k hij hallj Gj invJ (hmove j)
        (hphm j) t h
      exact ⟨u, Or.inr hu⟩
  obtain ⟨T, hT⟩ := hB
  have hT' : ∀ t ≥ T, IsoS2 (s t) i bi mi ∨ IsoS2 (s t) j bj mj := by
    intro t ht
    rcases hT with h | h
    · exact Or.inl ((iso_mono s o r.ev hstep i j k hij.symm hall Gi invI).2 T t ht h)
    · exact Or.inr ((iso_mono s o r.ev hstep j i k hij hallj Gj invJ).2 T t ht h)
  -- both ends settle
  obtain ⟨ui, huiT, hui⟩ := iso_settle s o r.ev hstep i j k hij.symm hall Gi invI (hmove i)
    (hphm i) T hT'
  obtain ⟨uj, -, huj⟩ := iso_settle s o r.ev hstep j i k hij hallj Gj invJ (hmove j)
    (hphm j) T (fun t ht => (hT' t ht).symm)
  have hsi := hui (max ui uj) (le_max_left _ _)
  have hsj := huj (max ui uj) (le_max_right _ _)
  have hTU := hT' (max ui uj) (le_trans huiT (le_max_left _ _))
  have hkU := (inv (max ui uj)).2.2
  have hij' : ¬ lattice.Adj ((s (max ui uj)).shape i).head ((s (max ui uj)).shape j).head := by
    rcases hTU with h | h
    · rw [h.1]
      rcases iso_head (inv (max ui uj)).2.1 with h' | ⟨-, h'⟩
      · rw [h']
        exact Gi.n5
      · rw [h']
        exact Gi.n6
    · rw [h.1]
      rcases iso_head (inv (max ui uj)).1 with h' | ⟨-, h'⟩
      · rw [h']
        exact fun a => Gj.n5 a.symm
      · rw [h']
        exact fun a => Gj.n6 a.symm
  have hik' : ¬ lattice.Adj ((s (max ui uj)).shape i).head ((s (max ui uj)).shape k).head := by
    rw [hkU.1]
    rcases iso_head (inv (max ui uj)).1 with h' | ⟨-, h'⟩
    · rw [h']
      exact Gi.n1
    · rw [h']
      exact Gi.n2
  have hjk' : ¬ lattice.Adj ((s (max ui uj)).shape j).head ((s (max ui uj)).shape k).head := by
    rw [hkU.1]
    rcases iso_head (inv (max ui uj)).2.1 with h' | ⟨-, h'⟩
    · rw [h']
      exact Gj.n1
    · rw [h']
      exact Gj.n2
  refine ⟨max ui uj, calm_success w r (max ui uj) ?_ ?_ ?_⟩
  · intro y
    rcases hall y with h | h | h <;> rw [h]
    · exact hsi.1
    · exact hsj.1
    · rw [hkU.1]
      exact rfl
  · exact iso_pairwise i j k hall (fun y => ((s (max ui uj)).shape y).head) hij' hik' hjk'
  · intro y
    rcases hall y with h | h | h <;> rw [h]
    · exact hsi.2
    · exact hsj.2
    · exact hkU.2

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformCert
