module

public import MobilityMatters.Survey.ShapeFormationAmoebots.Rows.SilbotLine.WRainDefs
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# A WRain run with bounded work becomes constant and quiescent

Hub task #951 (shape-formation-amoebots / silbot-line), split piece 4 (hub task #1983).
[Navarra2023Line] Claim 3 (Evolution guarantee, PDF p. 8) under the fair asynchronous scheduler
(`Silbot.Fair`, `Silbot.Phased`).

Proof.  `work` is monotone; bounded, it is eventually constant (`qq_stable`), so the
configuration `C` is constant from some step `T₀`.  After `T₀`, fairness gives every particle a
move; after it, the particle's pending decision is `none` or the decision `qq_dec C r i` taken on
`C` (`qq_pending_step`), and at its next move (fairness, `Phased`) it executes that decision on
`C`.  So `moveShape C i (qq_dec C r i) = C i` for every `i` (`H`).  Then (`qq_final`):
* an expanded particle whose target has no head would contract: every target holds a head;
* if some particle is expanded, take one, `p`, with the largest potential `qq_F` (which grows by
  `1` along the frame's East and South-East, `run_geometry`); the head `q` on its target is
  contracted (larger potential) and pointed (the edge of `p`), and not `Near` (an edge at an empty
  node would belong to an expanded particle whose target is empty); so WRain expands it East, and
  its move expands on a free edge (an edge at `q` toward East would be `q`'s own, or an expansion
  pointing West): impossible;
* all are contracted, and a decision to expand would expand on a free edge: WRain says stay.

| source | statement | status |
|---|---|---|
| Navarra2023Line Claim 3 (p. 8), under `Fair`/`Phased` and bounded work | `eventually_quiet` | PROVED |
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-- A potential that grows by `1` along the frame's East and South-East. -/
def qq_F (o : LocalOrientation) (x : Node) : ℤ :=
  ((dirVec (o.toGlobal 0)).1 * (dirVec (o.toGlobal 2)).2 -
      (dirVec (o.toGlobal 0)).2 * (dirVec (o.toGlobal 2)).1) *
    ((x.1 * (dirVec (o.toGlobal 2)).2 - x.2 * (dirVec (o.toGlobal 2)).1) -
      ((dirVec (o.toGlobal 0)).1 * x.2 - (dirVec (o.toGlobal 0)).2 * x.1))

/-- The potential `qq_F o` is additive: it takes a sum of two nodes to the sum of their potentials. -/
private theorem qq_F_add (o : LocalOrientation) (x y : Node) :
    qq_F o (x + y) = qq_F o x + qq_F o y := by
  unfold qq_F; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- Facts about the frame of `o`: its directions 3 and 2 point West and North-West (the negatives of `eDir o` and `seDir o`), East plus East and East plus South-East are nonzero, and `qq_F` is `1` on both East and South-East. -/
private theorem qq_frame (o : LocalOrientation) :
    dirVec (o.toGlobal 3) = -eDir o ∧ dirVec (o.toGlobal 2) = -seDir o ∧
      eDir o + eDir o ≠ 0 ∧ eDir o + seDir o ≠ 0 ∧
      qq_F o (eDir o) = 1 ∧ qq_F o (seDir o) = 1 := by
  obtain ⟨r, b⟩ := o
  revert r b
  decide

/-- A bounded monotone sequence of naturals is eventually constant. -/
private theorem qq_stable (f : ℕ → ℕ) (hmono : Monotone f) (K : ℕ) (hK : ∀ t, f t ≤ K) :
    ∃ T, ∀ t ≥ T, f t = f T := by
  by_contra h
  push Not at h
  have hgrow : ∀ k, ∃ T, k ≤ f T := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨t, ht, hne⟩ := h T
      have := hmono ht
      exact ⟨t, by omega⟩
  obtain ⟨T, hT⟩ := hgrow (K + 1)
  have := hK T
  omega

/-- The decision WRain takes for particle `i` on the configuration `C`. -/
def qq_dec {n : ℕ} (C : Fin n → Silbot.Shape) (r : Silbot.Run (Fin n)) (i : Fin n) :
    Silbot.Decision :=
  Silbot.resolve (C i) (r.orient i) (wrain (Silbot.look Silbot.lineReading.sensing C i (r.orient i)))

/-- On a configuration `C`, a pending decision stays `none` or the decision taken on `C`. -/
private theorem qq_pending_step (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ)
    (i : Fin w.n) (C : Fin w.n → Silbot.Shape) (hs : (st w r t).shape = C)
    (h : (st w r t).pending i = none ∨ (st w r t).pending i = some (qq_dec C r i)) :
    (st w r (t + 1)).pending i = none ∨ (st w r (t + 1)).pending i = some (qq_dec C r i) := by
  show ((st w r t).step wrain Silbot.lineReading.sensing r.orient (r.ev t)).pending i = none ∨
    ((st w r t).step wrain Silbot.lineReading.sensing r.orient (r.ev t)).pending i =
      some (qq_dec C r i)
  generalize r.ev t = e
  cases e with
  | idle => exact h
  | look j =>
    by_cases hp : (st w r t).pending j = none
    · simp only [Silbot.State.step]
      rw [ite_eq_left hp]
      dsimp only
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, hs]
        exact Or.inr rfl
      · rw [Function.update_of_ne hij]
        exact h
    · simp only [Silbot.State.step]
      rw [ite_eq_right hp]
      exact h
  | move j =>
    rcases hpj : (st w r t).pending j with _ | a
    · simp only [Silbot.State.step, hpj]
      exact h
    · simp only [Silbot.State.step, hpj]
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        exact Or.inl rfl
      · rw [Function.update_of_ne hij]
        exact h

/-- A node whose sensed cell is `.empty` holds the head of no particle of `C`. -/
private theorem qq_cell_empty {n : ℕ} {C : Fin n → Silbot.Shape} {x : Node}
    (h : Silbot.cell Silbot.lineReading.sensing C x = .empty) : ¬ Silbot.occupiedAt C x := by
  intro hx
  unfold Silbot.cell at h
  split_ifs at h

/-- A contracted particle whose move toward an adjacent node leaves it unchanged: the edge is
used. -/
private theorem qq_blocked {n : ℕ} {C : Fin n → Silbot.Shape} {i : Fin n} {x : Node}
    (hci : (C i).contracted) (hm : Silbot.moveShape C i (Silbot.Decision.toward x) = C i)
    (hadj : lattice.Adj (C i).head x) : Silbot.edgeOccupied C (C i).head x := by
  by_contra he
  rw [Silbot.expand_on_free_edge C i x hci hadj he] at hm
  have h2 := congrArg Amp.tail hm
  rw [show (C i).tail = none from hci] at h2
  simp at h2

/-- The view of particle `i` depends on a local orientation only through its global directions: orientations with equal `toGlobal` give equal views. -/
private theorem qq_look_congr {n : ℕ} (C : Fin n → Silbot.Shape) (i : Fin n)
    {o1 o2 : LocalOrientation} (h : o1.toGlobal = o2.toGlobal) :
    Silbot.look Silbot.lineReading.sensing C i o1 = Silbot.look Silbot.lineReading.sensing C i o2 := by
  unfold Silbot.look Amp.neighbour
  rw [h]

/-- The combinatorial end: a configuration on which every particle's WRain move changes nothing
is quiescent. -/
private theorem qq_final {n : ℕ} (C : Fin n → Silbot.Shape) (r : Silbot.Run (Fin n))
    (o : LocalOrientation) (ho : Framed r o)
    (H : ∀ i, Silbot.moveShape C i (qq_dec C r i) = C i)
    (hgood : ∀ i, GoodDir o (C i)) (hvalid : Silbot.Valid C) : Quiet o C := by
  obtain ⟨hf3, hf2, hEE, hES, hF0, hF5⟩ := qq_frame o
  -- every target of an expanded particle holds a head
  have hT : ∀ i x, (C i).tail = some x → Silbot.occupiedAt C x := by
    intro i x hx
    by_contra hno
    have h1 := Silbot.contract_forced C i x (qq_dec C r i) hx hno
    rw [H i] at h1
    have h2 := congrArg Amp.tail h1
    rw [hx] at h2
    simp at h2
  -- so no particle is `Near`
  have hN : ∀ q, ¬ NearV (Silbot.look Silbot.lineReading.sensing C q (r.orient q)) := by
    rintro q ⟨d, hd, e, he⟩
    simp only [Silbot.look] at hd he
    rw [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨r', hr'⟩ := he.2
    have hu := qq_cell_empty hd
    rcases hr' with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hu ⟨r', h1⟩
    · exact hu (hT r' _ h2)
  have hall : ∀ i, (C i).contracted := by
    by_contra hne
    push Not at hne
    obtain ⟨i1, hi1⟩ := hne
    obtain ⟨p, hpE, hpmax⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun i => ¬ (C i).contracted)) (fun i => qq_F o (C i).head)
      ⟨i1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1⟩⟩
    have hpc : ¬ (C p).contracted := (Finset.mem_filter.1 hpE).2
    obtain ⟨wp, hwp⟩ : ∃ wp, (C p).tail = some wp := by
      cases h : (C p).tail with
      | none => exact absurd h hpc
      | some x => exact ⟨x, rfl⟩
    obtain ⟨q, hq⟩ := hT p wp hwp
    have hdir : wp = (C p).head + eDir o ∨ wp = (C p).head + seDir o := by
      rcases hgood p with h | h | h
      · rw [hwp] at h; cases h
      · exact Or.inl (Option.some.inj (hwp.symm.trans h))
      · exact Or.inr (Option.some.inj (hwp.symm.trans h))
    -- the head on the target is contracted
    have hqc : (C q).contracted := by
      by_contra hqc
      have h1 : qq_F o (C q).head ≤ qq_F o (C p).head :=
        hpmax q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hqc⟩)
      rw [hq] at h1
      rcases hdir with h | h <;> rw [h, qq_F_add] at h1 <;> omega
    -- and pointed
    have hP : PointedV (Silbot.look Silbot.lineReading.sensing C q (r.orient q)) := by
      have hpn : ∃ d, (C q).neighbour (r.orient q) d = (C p).head := by
        rcases hdir with h | h
        · refine ⟨3, ?_⟩
          unfold Amp.neighbour
          rw [ho q, hf3, hq, h]
          abel
        · refine ⟨2, ?_⟩
          unfold Amp.neighbour
          rw [ho q, hf2, hq, h]
          abel
      obtain ⟨d, hd⟩ := hpn
      refine ⟨d, ?_⟩
      simp only [Silbot.look, decide_eq_true_eq]
      refine ⟨p, Or.inr ⟨hd.symm, ?_⟩⟩
      rw [hwp, hq]
    have hwq : wrain (Silbot.look Silbot.lineReading.sensing C q (r.orient q)) = .expand 0 := by
      unfold wrain
      rw [ite_eq_right (hN q), ite_eq_left hP]
    have hm := H q
    simp only [qq_dec, hwq, Silbot.resolve] at hm
    obtain ⟨r', hr'⟩ := qq_blocked hqc hm (Amp.neighbour_adj _ _ _)
    have hx : (C q).neighbour (r.orient q) 0 = (C q).head + eDir o := by
      unfold Amp.neighbour eDir
      rw [ho q]
    rw [hx] at hr'
    rcases hr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hrq : r' = q := by
        by_contra hne
        exact (hvalid.2 r' q hne).1 h1
      rw [hrq, show (C q).tail = none from hqc] at h2
      cases h2
    · rcases hgood r' with h | h | h
      · rw [h2] at h; cases h
      · rw [h2, h1] at h
        have h' := Option.some.inj h
        apply hEE
        calc eDir o + eDir o = ((C q).head + eDir o + eDir o) - (C q).head := by abel
          _ = 0 := by rw [← h', sub_self]
      · rw [h2, h1] at h
        have h' := Option.some.inj h
        apply hES
        calc eDir o + seDir o = ((C q).head + eDir o + seDir o) - (C q).head := by abel
          _ = 0 := by rw [← h', sub_self]
  refine ⟨hall, fun i => ?_⟩
  rw [← qq_look_congr C i (ho i)]
  rcases wrain_cases (Silbot.look Silbot.lineReading.sensing C i (r.orient i)) with h | h | h
  · exact h
  all_goals
    exfalso
    have hm := H i
    simp only [qq_dec, h, Silbot.resolve] at hm
    obtain ⟨r', hr'⟩ := qq_blocked (hall i) hm (Amp.neighbour_adj _ _ _)
    rcases hr' with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      rw [show (C r').tail = none from hall r'] at h2 <;> cases h2

/-- **Bounded work forces a quiescent end**: an admitted run of WRain whose work stays bounded has
a step from which its configuration is constant and quiescent. -/
theorem eventually_quiet (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (hr : Silbot.Admissible Silbot.lineReading wrain w r) (o : LocalOrientation)
    (ho : Framed r o) (K : ℕ) (hK : ∀ t, Silbot.work (shapes w r) t ≤ K) :
    ∃ T, (∀ t ≥ T, shapes w r t = shapes w r T) ∧ Quiet o (shapes w r T) := by
  have hfair : Silbot.Fair r := hr.2.2
  have hph : Silbot.Phased r (r.state wrain Silbot.lineReading.sensing w.init) := hr.2.1
  -- the configuration is eventually constant
  have hmono : Monotone (Silbot.work (shapes w r)) := by
    apply monotone_nat_of_le_succ
    intro t
    unfold Silbot.work
    rw [Finset.sum_range_succ]
    exact Nat.le_add_right _ _
  obtain ⟨T0, hT0w⟩ := qq_stable _ hmono K hK
  have hstep : ∀ t ≥ T0, shapes w r (t + 1) = shapes w r t := by
    intro t ht
    have h1 := hT0w (t + 1) (by omega)
    have h2 := hT0w t ht
    unfold Silbot.work at h1 h2
    rw [Finset.sum_range_succ, h2] at h1
    by_contra hne
    simp [hne] at h1
  have hT0 : ∀ t ≥ T0, shapes w r t = shapes w r T0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => exact (hstep t ht).trans ih
  refine ⟨T0, hT0, ?_⟩
  -- every particle's next move after `T₀` executes its decision on the constant configuration
  have H : ∀ i, Silbot.moveShape (shapes w r T0) i (qq_dec (shapes w r T0) r i) =
      shapes w r T0 i := by
    intro i
    obtain ⟨u1, hu1, hev1⟩ := (hfair i T0).2
    have hp1 : (st w r (u1 + 1)).pending i = none := by
      have hne := (hph u1 i).2 hev1
      show ((st w r u1).step wrain Silbot.lineReading.sensing r.orient (r.ev u1)).pending i = none
      rw [hev1]
      rcases hpa : (st w r u1).pending i with _ | a
      · exact absurd hpa hne
      · simp only [Silbot.State.step, hpa, Function.update_self]
    have hinv : ∀ t ≥ u1 + 1, (st w r t).pending i = none ∨
        (st w r t).pending i = some (qq_dec (shapes w r T0) r i) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact Or.inl hp1
      | succ t ht ih => exact qq_pending_step w r t i _ (hT0 t (by omega)) ih
    obtain ⟨u3, hu3, hev3⟩ := (hfair i (u1 + 1)).2
    have hp3 := (hinv u3 hu3).resolve_left ((hph u3 i).2 hev3)
    have hs3 : (st w r (u3 + 1)).shape = Function.update (st w r u3).shape i
        (Silbot.moveShape (st w r u3).shape i (qq_dec (shapes w r T0) r i)) := by
      show ((st w r u3).step wrain Silbot.lineReading.sensing r.orient (r.ev u3)).shape = _
      rw [hev3]
      simp only [Silbot.State.step, hp3]
    have e1 : (st w r (u3 + 1)).shape = shapes w r T0 := hT0 (u3 + 1) (by omega)
    have e2 : (st w r u3).shape = shapes w r T0 := hT0 u3 (by omega)
    rw [e1, e2] at hs3
    have := congrFun hs3 i
    rw [Function.update_self] at this
    exact this.symm
  exact qq_final (shapes w r T0) r o ho H (fun i => (run_geometry w hw.2.2.2 r o ho T0 i).1)
    (Silbot.Run.valid r wrain Silbot.lineReading.sensing hw.2.2.1 T0)

end

end MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain
