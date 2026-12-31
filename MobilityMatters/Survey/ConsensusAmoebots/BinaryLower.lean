module

public import MobilityMatters.Survey.ConsensusAmoebots.ConsensusModel
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Binary consensus by silent particles: time `Omega(n)`

Hub task 6798.  Source: [DiLuna2026Consensus] (`DiLuna2026Consensus.pdf`), Theorem 10 (p. 13), its
Optimality paragraph (p. 15).  Model: `model_binary` of `ConsensusModel.lean`.

| Source | Lean name | Status |
|---|---|---|
| Row `lb_DiLuna2026Consensus_binary_1`: `Omega(n)` epochs (Theorem 10, Optimality, p. 15) | `obligation_lb_DiLuna2026Consensus_binary_1_at_model` | PROVED, on another instance than the source's (see below) |
| The bound on the split line, `n <= 10 * time + 2` | `split_line_lower` | PROVED (our repair) |
| The source's instance: a line, `c1` only at one end (p. 15) | `one_end_line_lower` | PROVED (CONDITIONAL: the algorithm decides 1 on that line) |
| Theorem 10, upper bound (QTBC); `Theta(n)` | `obligation_optimal_time_binary_at_model` in `BinaryQtbc.lean` | PROVED (there) |
| Claim 8 and Corollary 9, four colours | `Claims...obligation_lb_DiLuna2026Consensus_binary_0` | REFUTED in `BinaryThreeColours.lean` (hub task 7366); a conditional bound is in `BinaryColours.lean` |

## The instance is not the source's

The row's precondition is "a line of `n` particles with `c1` only at one end".  **The row is not
proved on that instance.**  The source argues that the particle at the other end must learn that a
`c1` exists.  Definition 6 (p. 7) allows either decision on a mixed start, so an algorithm that
decides 0 there need not inform it.  A witness, *argued and not proved in Lean* (it uses the
correctness of QTBC): QTBC with the roles of `c0` and `c1` exchanged decides 0 whenever some particle
starts with `c0`; on that line, with at least three particles, every particle sees a `c0` within two
hops and the run ends in `O(1)` epochs.

We use the **split line** instead: `m` particles with `c0`, then `m` with `c1`.  Its left end cannot
tell it from the all-`c0` line, nor its right end from the all-`c1` line, for about `m / 5` epochs; if
both have declared by then, they announce different values.  The source's own instance gives the bound
for every algorithm that decides 1 on it (`one_end_line_lower`).

## Proof

The scheduler activates the particles one by one, Look and Move together, once per epoch each, in
decreasing distance from the middle (`farRun`; the source's order).  Particles may move, so the
distance is that of the *position* at the start of the epoch.  The same run is replayed on the
unanimous line.  The particles whose state differs in the two runs stay at coordinate `m - 4 e` or
more after `e` epochs (`front_epoch`, `front_after`): the view has two hops, and each of the two
particles involved moves by at most one node.

## Limits

* No algorithm that solves *every* admitted instance is known in Lean until QTBC is proved (hub task
  6799), so the row is not shown to be non-vacuous.  `split_line_lower` needs only three solved lines.
* The proof of Claim 8 assumes two further colours for the decisions, which this model does not
  require; the bound of four colours is not claimed here.
-/

namespace MobilityMatters.Survey.ConsensusAmoebots

open MobilityMatters MobilityMatters.Matter Formalization
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {q : ℕ}

/-! ## Locality of one activation -/

/-- Particle `k` has the same shape, colour and declaration in both configurations. -/
def Same (s s' : CState ι q) (k : ι) : Prop :=
  s.shape k = s'.shape k ∧ s.colour k = s'.colour k ∧ s.done k = s'.done k

/-- A coordinate that changes by at most one along an edge of the grid. -/
def Lip (ξ : Node → ℤ) : Prop := ∀ y d, |ξ (y + dirVec d) - ξ y| ≤ 1

theorem lip_fst : Lip Prod.fst := by
  intro y d
  fin_cases d <;> simp [dirVec]

theorem lip_neg_fst : Lip (fun y => -y.1) := by
  intro y d
  fin_cases d <;> simp [dirVec]

theorem Lip.adj {ξ : Node → ℤ} (h : Lip ξ) {x y : Node} (hxy : lattice.Adj x y) :
    |ξ y - ξ x| ≤ 1 := by
  obtain ⟨d, rfl⟩ := hxy
  exact h x d

/-- The hypothesis of the locality lemmas: a particle that differs is more than two hops from `i`. -/
def LocalSame (ξ : Node → ℤ) (s s' : CState ι q) (i : ι) : Prop :=
  ∀ k, Same s s' k ∨
    (ξ (s.shape i).head + 2 < ξ (s.shape k).head ∧ ξ (s.shape i).head + 2 < ξ (s'.shape k).head)

omit [DecidableEq ι] in
theorem head_iff {ξ : Node → ℤ} {s s' : CState ι q} {i : ι} (h : LocalSame ξ s s' i) {x : Node}
    (hx : ξ x ≤ ξ (s.shape i).head + 2) (k : ι) :
    (s.shape k).head = x ↔ (s'.shape k).head = x := by
  rcases h k with hs | ⟨h1, h2⟩
  · rw [hs.1]
  · constructor
    · intro e; rw [e] at h1; omega
    · intro e; rw [e] at h2; omega

omit [DecidableEq ι] in
theorem seenAt_congr {ξ : Node → ℤ} {s s' : CState ι q} {i : ι} (h : LocalSame ξ s s' i)
    (hi : Same s s' i) (o : LocalOrientation) {x : Node}
    (hx : ξ x ≤ ξ (s.shape i).head + 2) : seenAt s i o x = seenAt s' i o x := by
  have hP : (fun j => j ≠ i ∧ (s.shape j).head = x) = fun j => j ≠ i ∧ (s'.shape j).head = x := by
    funext j
    rw [head_iff h hx j]
  by_cases hs : ∃ j, j ≠ i ∧ (s.shape j).head = x
  · have hs' : ∃ j, j ≠ i ∧ (s'.shape j).head = x := by
      obtain ⟨j, h1, h2⟩ := hs
      exact ⟨j, h1, (head_iff h hx j).1 h2⟩
    have e : hs.choose = hs'.choose := by
      have : ∀ (Q : ι → Prop) (_ : (fun j => j ≠ i ∧ (s.shape j).head = x) = Q)
          (hQ : ∃ j, Q j), hs.choose = hQ.choose := by
        rintro _ rfl _; rfl
      exact this _ hP hs'
    have hk : Same s s' hs.choose := by
      rcases h hs.choose with hk | ⟨h1, _⟩
      · exact hk
      · rw [hs.choose_spec.2] at h1; omega
    unfold seenAt
    rw [dite_eq_left hs, dite_eq_left hs', ← e, hk.1, hk.2.1, hi.1]
  · have hs' : ¬ ∃ j, j ≠ i ∧ (s'.shape j).head = x := by
      rintro ⟨j, h1, h2⟩
      exact hs ⟨j, h1, (head_iff h hx j).2 h2⟩
    unfold seenAt
    rw [dite_eq_right hs, dite_eq_right hs']

omit [DecidableEq ι] in
theorem cview_congr {ξ : Node → ℤ} (hξ : Lip ξ) {s s' : CState ι q} {i : ι}
    (h : LocalSame ξ s s' i) (hi : Same s s' i) (lumi : Bool) (o : LocalOrientation) :
    cview lumi s i o = cview lumi s' i o := by
  have hn : ∀ d, seenAt s i o ((s.shape i).neighbour o d) =
      seenAt s' i o ((s'.shape i).neighbour o d) := by
    intro d
    rw [← hi.1]
    refine seenAt_congr h hi o ?_
    have := abs_le.1 (hξ (s.shape i).head (o.toGlobal d))
    simp only [Amp.neighbour]; omega
  have hf : ∀ d e, seenAt s i o ((s.shape i).neighbour o d + dirVec (o.toGlobal e)) =
      seenAt s' i o ((s'.shape i).neighbour o d + dirVec (o.toGlobal e)) := by
    intro d e
    rw [← hi.1]
    refine seenAt_congr h hi o ?_
    have h1 := abs_le.1 (hξ (s.shape i).head (o.toGlobal d))
    have h2 := abs_le.1 (hξ ((s.shape i).head + dirVec (o.toGlobal d)) (o.toGlobal e))
    simp only [Amp.neighbour]; omega
  simp only [← hi.1] at hn hf
  unfold cview
  simp only [hn, hf, ← hi.1, ← hi.2.1]

omit [DecidableEq ι] in
theorem occupiedAt_congr {ξ : Node → ℤ} {s s' : CState ι q} {i : ι} (h : LocalSame ξ s s' i)
    {x : Node} (hx : ξ x ≤ ξ (s.shape i).head + 2) :
    occupiedAt s.shape x ↔ occupiedAt s'.shape x :=
  exists_congr fun k => head_iff h hx k

omit [DecidableEq ι] in
theorem edgeOccupied_congr {ξ : Node → ℤ} {s s' : CState ι q} {i : ι} (h : LocalSame ξ s s' i)
    {x y : Node} (hx : ξ x ≤ ξ (s.shape i).head + 2) (hy : ξ y ≤ ξ (s.shape i).head + 2) :
    edgeOccupied s.shape x y ↔ edgeOccupied s'.shape x y := by
  refine exists_congr fun k => ?_
  rcases h k with hs | ⟨h1, h2⟩
  · rw [hs.1]
  · constructor
    · rintro (⟨e, _⟩ | ⟨e, _⟩) <;> rw [e] at h1 <;> omega
    · rintro (⟨e, _⟩ | ⟨e, _⟩) <;> rw [e] at h2 <;> omega

omit [DecidableEq ι] in
theorem nextShape_congr {ξ : Node → ℤ} (hξ : Lip ξ) {s s' : CState ι q} {i : ι}
    (h : LocalSame ξ s s' i) (hi : Same s s' i) (hw : (s.shape i).WellFormed) (m : Mv Node) :
    nextShape s.shape i m = nextShape s'.shape i m := by
  unfold nextShape
  rw [← hi.1]
  cases ht : (s.shape i).tail with
  | none =>
    cases m with
    | stay => rfl
    | back => rfl
    | expand w =>
      by_cases ha : lattice.Adj (s.shape i).head w
      · have := abs_le.1 (hξ.adj ha)
        simp only [edgeOccupied_congr h (x := (s.shape i).head) (y := w) (by omega) (by omega)]
      · simp only [ha, false_and, ite_false]
  | some w =>
    have ha : lattice.Adj (s.shape i).head w := by
      simpa only [Amp.WellFormed, ht] using hw
    have := abs_le.1 (hξ.adj ha)
    cases m with
    | back => rfl
    | stay => simp only [occupiedAt_congr h (x := w) (by omega)]
    | expand _ => simp only [occupiedAt_congr h (x := w) (by omega)]

/-- **Locality.**  An activated particle does the same in two configurations that agree on it and on
everything within two hops of it. -/
theorem act_same {ξ : Node → ℤ} (hξ : Lip ξ) (a : Algo) (lumi : Bool) (o : ι → LocalOrientation)
    {s s' : CState ι a.q} {i : ι} (hp : ∀ k, s.pending k = none) (hp' : ∀ k, s'.pending k = none)
    (h : LocalSame ξ s s' i) (hi : Same s s' i) (hw : (s.shape i).WellFormed) :
    Same (act a lumi o s i) (act a lumi o s' i) i := by
  have hc : chosen a lumi o s i = chosen a lumi o s' i := by
    unfold chosen
    rw [cview_congr hξ h hi lumi (o i), hi.1]
  rw [act_eq a lumi o s i hp, act_eq a lumi o s' i hp', ← hc, ← nextShape_congr hξ h hi hw]
  cases nextShape s.shape i (chosen a lumi o s i).mv with
  | none => exact hi
  | some x => simp [Same, hi.2.1, hi.2.2]

theorem act_other (a : Algo) (lumi : Bool) (o : ι → LocalOrientation) {s : CState ι a.q} {i k : ι}
    (hp : ∀ k, s.pending k = none) (hk : k ≠ i) : Same (act a lumi o s i) s k := by
  rw [act_eq a lumi o s i hp]
  cases nextShape s.shape i (chosen a lumi o s i).mv with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some x => simp [Same, Function.update_of_ne hk]

omit [DecidableEq ι] in
theorem nextShape_spec {c : ι → Amp} {i : ι} {m : Mv Node} {x : Amp}
    (hw : (c i).WellFormed) (h : nextShape c i m = some x) :
    x.WellFormed ∧ (x.head = (c i).head ∨ lattice.Adj (c i).head x.head) := by
  unfold nextShape at h
  cases ht : (c i).tail with
  | none =>
    rw [ht] at h
    cases m with
    | stay => cases h; exact ⟨hw, Or.inl rfl⟩
    | back => cases h; exact ⟨hw, Or.inl rfl⟩
    | expand w =>
      dsimp only at h
      split at h
      · next ha => cases h; exact ⟨ha.1, Or.inl rfl⟩
      · cases h
  | some w =>
    have ha : lattice.Adj (c i).head w := by simpa only [Amp.WellFormed, ht] using hw
    rw [ht] at h
    cases m with
    | back => cases h; exact ⟨trivial, Or.inl rfl⟩
    | stay =>
      dsimp only at h
      cases h
      split
      · exact ⟨hw, Or.inl rfl⟩
      · exact ⟨trivial, Or.inr ha⟩
    | expand _ =>
      dsimp only at h
      cases h
      split
      · exact ⟨hw, Or.inl rfl⟩
      · exact ⟨trivial, Or.inr ha⟩

theorem act_shape (a : Algo) (lumi : Bool) (o : ι → LocalOrientation) {s : CState ι a.q} (i : ι)
    (hp : ∀ k, s.pending k = none) (hw : ∀ k, (s.shape k).WellFormed) :
    (∀ k, ((act a lumi o s i).shape k).WellFormed) ∧
      ∀ ξ, Lip ξ → |ξ ((act a lumi o s i).shape i).head - ξ (s.shape i).head| ≤ 1 := by
  rw [act_eq a lumi o s i hp]
  cases hn : nextShape s.shape i (chosen a lumi o s i).mv with
  | none => exact ⟨hw, fun ξ _ => by simp⟩
  | some x =>
    obtain ⟨h1, h2⟩ := nextShape_spec (hw i) hn
    constructor
    · intro k
      by_cases hk : k = i
      · subst hk; simpa using h1
      · simpa [Function.update_of_ne hk] using hw k
    · intro ξ hξ
      simp only [Function.update_self]
      rcases h2 with e | e
      · rw [e]; simp
      · exact hξ.adj e

/-! ## The front moves by at most four per epoch -/

/-- No pending decision, and every shape is legal. -/
def Rest (s : CState ι q) : Prop := (∀ k, s.pending k = none) ∧ ∀ k, (s.shape k).WellFormed

/-- The coordinate of a particle. -/
abbrev at' (ξ : Node → ℤ) (s : CState ι q) (k : ι) : ℤ := ξ (s.shape k).head

omit [DecidableEq ι] in
theorem Same.at_eq {ξ : Node → ℤ} {s s' : CState ι q} {k : ι} (h : Same s s' k) :
    at' ξ s k = at' ξ s' k := by
  simp only [at', h.1]

/-- During an epoch: `A 0`, `B 0` are the two configurations at its start, and `σ` the order of the
activations. -/
structure Inv (ξ : Node → ℤ) (F : ℤ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A0 B0 A B : CState (Fin n) q) (j : ℕ) : Prop where
  restA : Rest A
  restB : Rest B
  fresh : ∀ k, (∃ i : Fin n, i.val < j ∧ σ i = k) ∨ (Same A A0 k ∧ Same B B0 k)
  driftA : ∀ k, |at' ξ A k - at' ξ A0 k| ≤ 1
  driftB : ∀ k, |at' ξ B k - at' ξ B0 k| ≤ 1
  front : ∀ k, Same A B k ∨ (F ≤ at' ξ A0 k ∧ F ≤ at' ξ B0 k) ∨
    (at' ξ A0 k = at' ξ B0 k ∧ F - 3 ≤ at' ξ A0 k ∧ ∃ i : Fin n, i.val < j ∧ σ i = k)

theorem Inv.step {ξ : Node → ℤ} (hξ : Lip ξ) (a : Algo) (lumi : Bool) {n : ℕ}
    (o : Fin n → LocalOrientation) {F M : ℤ} (hF : F ≤ M) {σ : Equiv.Perm (Fin n)}
    {A0 B0 A B : CState (Fin n) a.q} {j : ℕ} (hj : j < n)
    (ord : ∀ i i' : Fin n, i ≤ i' → |at' ξ A0 (σ i') - M| ≤ |at' ξ A0 (σ i) - M|)
    (h : Inv ξ F σ A0 B0 A B j) :
    Inv ξ F σ A0 B0 (act a lumi o A (σ ⟨j, hj⟩)) (act a lumi o B (σ ⟨j, hj⟩)) (j + 1) := by
  set p := σ ⟨j, hj⟩ with hpdef
  have hA := act_shape a lumi o p h.restA.1 h.restA.2
  have hB := act_shape a lumi o p h.restB.1 h.restB.2
  have hfr : Same A A0 p ∧ Same B B0 p := by
    rcases h.fresh p with ⟨i, hi, e⟩ | e
    · have := σ.injective e
      subst this
      exact absurd hi (lt_irrefl _)
    · exact e
  have pA : at' ξ A p = at' ξ A0 p := hfr.1.at_eq
  have pB : at' ξ B p = at' ξ B0 p := hfr.2.at_eq
  refine ⟨⟨act_pending _ _ _ _ _ h.restA.1, hA.1⟩, ⟨act_pending _ _ _ _ _ h.restB.1, hB.1⟩,
    ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = p
    · exact Or.inl ⟨⟨j, hj⟩, Nat.lt_succ_self j, hk.symm⟩
    · rcases h.fresh k with ⟨i, hi, e⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨i, by omega, e⟩
      · have t1 := act_other a lumi o h.restA.1 hk
        have t2 := act_other a lumi o h.restB.1 hk
        exact Or.inr ⟨⟨t1.1.trans e1.1, t1.2.1.trans e1.2.1, t1.2.2.trans e1.2.2⟩,
          ⟨t2.1.trans e2.1, t2.2.1.trans e2.2.1, t2.2.2.trans e2.2.2⟩⟩
  · intro k
    by_cases hk : k = p
    · subst hk; rw [← pA]; exact hA.2 ξ hξ
    · rw [(act_other a lumi o h.restA.1 hk).at_eq]; exact h.driftA k
  · intro k
    by_cases hk : k = p
    · subst hk; rw [← pB]; exact hB.2 ξ hξ
    · rw [(act_other a lumi o h.restB.1 hk).at_eq]; exact h.driftB k
  · intro k
    by_cases hk : k = p
    · subst hk
      rcases h.front p with hs | hs | ⟨_, _, i, hi, e⟩
      · have e0 : at' ξ A0 p = at' ξ B0 p := by rw [← pA, ← pB]; exact hs.at_eq
        by_cases hlow : F - 3 ≤ at' ξ A0 p
        · exact Or.inr (Or.inr ⟨e0, hlow, ⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩)
        · refine Or.inl (act_same hξ a lumi o h.restA.1 h.restB.1 ?_ hs (h.restA.2 p))
          intro k
          have dA := abs_le.1 (h.driftA k)
          have dB := abs_le.1 (h.driftB k)
          have goalA : at' ξ A p = at' ξ A0 p := pA
          rcases h.front k with hk | hk | ⟨e1, e2, i, hi, e⟩
          · exact Or.inl hk
          · right
            change at' ξ A p + 2 < at' ξ A k ∧ at' ξ A p + 2 < at' ξ B k
            constructor <;> omega
          · right
            change at' ξ A p + 2 < at' ξ A k ∧ at' ξ A p + 2 < at' ξ B k
            have ho := ord i ⟨j, hj⟩ (Fin.le_def.2 hi.le)
            rw [e, ← hpdef, abs_of_nonpos (by omega : at' ξ A0 p - M ≤ 0)] at ho
            rcases le_abs'.1 ho with ho | ho
            · omega
            · constructor <;> omega
      · exact Or.inr (Or.inl hs)
      · have := σ.injective e
        subst this
        exact absurd hi (lt_irrefl _)
    · rcases h.front k with hs | hs | ⟨e1, e2, i, hi, e⟩
      · have t1 := act_other a lumi o h.restA.1 hk
        have t2 := act_other a lumi o h.restB.1 hk
        exact Or.inl ⟨t1.1.trans (hs.1.trans t2.1.symm), t1.2.1.trans (hs.2.1.trans t2.2.1.symm),
          t1.2.2.trans (hs.2.2.trans t2.2.2.symm)⟩
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr ⟨e1, e2, i, by omega, e⟩)

/-- At the start of an epoch: the two configurations agree except at coordinate `F` or more. -/
def Front (ξ : Node → ℤ) (F : ℤ) {n : ℕ} (A B : CState (Fin n) q) : Prop :=
  Rest A ∧ Rest B ∧ ∀ k, Same A B k ∨ (F ≤ at' ξ A k ∧ F ≤ at' ξ B k)

/-- **One epoch.**  If the particles are activated in decreasing distance from `M`, the front moves
by at most four, and every particle by at most one. -/
theorem front_epoch {ξ : Node → ℤ} (hξ : Lip ξ) (a : Algo) (lumi : Bool) {n : ℕ}
    (o : Fin n → LocalOrientation) {F M : ℤ} (hF : F ≤ M) (σ : Equiv.Perm (Fin n))
    (A B : ℕ → CState (Fin n) a.q)
    (hA : ∀ j (hj : j < n), A (j + 1) = act a lumi o (A j) (σ ⟨j, hj⟩))
    (hB : ∀ j (hj : j < n), B (j + 1) = act a lumi o (B j) (σ ⟨j, hj⟩))
    (ord : ∀ i i' : Fin n, i ≤ i' → |at' ξ (A 0) (σ i') - M| ≤ |at' ξ (A 0) (σ i) - M|)
    (h : Front ξ F (A 0) (B 0)) :
    Front ξ (F - 4) (A n) (B n) ∧ ∀ k, |at' ξ (A n) k - at' ξ (A 0) k| ≤ 1 := by
  have key : ∀ j, j ≤ n → Inv ξ F σ (A 0) (B 0) (A j) (B j) j := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨h.1, h.2.1, fun k => Or.inr ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, fun k => by simp,
        fun k => by simp, fun k => (h.2.2 k).imp_right Or.inl⟩
    | succ j ih =>
      intro hj
      rw [hA j hj, hB j hj]
      exact (ih (by omega)).step hξ a lumi o hF hj ord
  have hn := key n le_rfl
  refine ⟨⟨hn.restA, hn.restB, fun k => ?_⟩, hn.driftA⟩
  have dA := abs_le.1 (hn.driftA k)
  have dB := abs_le.1 (hn.driftB k)
  rcases hn.front k with hs | hs | ⟨e1, e2, _⟩
  · exact Or.inl hs
  · right; constructor <;> omega
  · right; constructor <;> omega

/-! ## The scheduler -/

/-- The order of the activations in an epoch that starts in `s`: decreasing distance from `M`. -/
def farFirst (M : ℤ) {n : ℕ} (s : CState (Fin n) q) : Equiv.Perm (Fin n) :=
  Tuple.sort fun k => -|at' Prod.fst s k - M|

theorem farFirst_spec (M : ℤ) {n : ℕ} (s : CState (Fin n) q) (i i' : Fin n) (h : i ≤ i') :
    |at' Prod.fst s (farFirst M s i') - M| ≤ |at' Prod.fst s (farFirst M s i) - M| := by
  have := Tuple.monotone_sort (fun k => -|at' Prod.fst s k - M|) h
  simp only [Function.comp] at this
  exact neg_le_neg_iff.1 this

/-- The first `j` activations of an epoch that starts in `s`. -/
def partEpoch (a : Algo) (lumi : Bool) {n : ℕ} (o : Fin n → LocalOrientation)
    (σ : Equiv.Perm (Fin n)) (s : CState (Fin n) a.q) : ℕ → CState (Fin n) a.q
  | 0 => s
  | j + 1 => if hj : j < n then act a lumi o (partEpoch a lumi o σ s j) (σ ⟨j, hj⟩)
      else partEpoch a lumi o σ s j

/-- The configuration at the start of epoch `e`. -/
def epochStart (a : Algo) (lumi : Bool) (M : ℤ) {n : ℕ} (o : Fin n → LocalOrientation)
    (s : CState (Fin n) a.q) : ℕ → CState (Fin n) a.q
  | 0 => s
  | e + 1 => partEpoch a lumi o (farFirst M (epochStart a lumi M o s e))
      (epochStart a lumi M o s e) n

/-- The frames of an atomic run. -/
abbrev plainFrames (n : ℕ) : Fin n → LocalOrientation := fun _ => ⟨0, false⟩

/-- The order in epoch `e` of the run on `lineWorld n m`. -/
def orderAt (a : Algo) (lumi : Bool) (n m e : ℕ) : Equiv.Perm (Fin n) :=
  farFirst (m : ℤ) (epochStart a lumi (m : ℤ) (plainFrames n) (cinit a (lineWorld n m)) e)

/-- The activated particles, one after another. -/
def actorOf (a : Algo) (lumi : Bool) (n m : ℕ) (hn : 0 < n) (j : ℕ) : Fin n :=
  orderAt a lumi n m (j / n) ⟨j % n, Nat.mod_lt _ hn⟩

theorem actorOf_block (a : Algo) (lumi : Bool) (n m : ℕ) (hn : 0 < n) (e j : ℕ) (hj : j < n) :
    actorOf a lumi n m hn (e * n + j) = orderAt a lumi n m e ⟨j, hj⟩ := by
  have h1 : (e * n + j) / n = e := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
  have h2 : (e * n + j) % n = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [actorOf, h1, h2]

theorem actorOf_all (a : Algo) (lumi : Bool) (n m : ℕ) (hn : 0 < n) (e : ℕ) (i : Fin n) :
    ∃ j, e * n ≤ j ∧ j < (e + 1) * n ∧ actorOf a lumi n m hn j = i := by
  refine ⟨e * n + ((orderAt a lumi n m e).symm i).val, by omega, ?_, ?_⟩
  · have := ((orderAt a lumi n m e).symm i).isLt
    have h2 : (e + 1) * n = e * n + n := by ring
    omega
  · rw [actorOf_block a lumi n m hn e _ (Fin.isLt _)]
    simp

/-- **The run of the lower bound**: in each epoch, the particles in decreasing distance from node `m`
of the line, measured at the start of the epoch on `lineWorld n m`. -/
def farRun (a : Algo) (lumi : Bool) (n m : ℕ) (hn : 0 < n) : Silbot.Run (Fin n) :=
  atomicRun (actorOf a lumi n m hn)

theorem farRun_adm (K : Kind) (a : Algo) (n m m' : ℕ) (hn : 0 < n)
    (hK : K.orient (plainFrames n)) : Adm K a (lineWorld n m') (farRun a K.lumi n m hn) := by
  refine atomicRun_adm K a (lineWorld n m') _ hK fun i t => ?_
  obtain ⟨j, h1, _, h3⟩ := actorOf_all a K.lumi n m hn t i
  exact ⟨j, le_trans (Nat.le_mul_of_pos_right t hn) h1, h3⟩

/-- The configuration of `lineWorld n m'` after `j` activations of `farRun`. -/
def confAt (a : Algo) (lumi : Bool) (n m : ℕ) (hn : 0 < n) (m' j : ℕ) : CState (Fin n) a.q :=
  crun a lumi (lineWorld n m') (farRun a lumi n m hn) (2 * j)

theorem confAt_succ (a : Algo) (lumi : Bool) (n m : ℕ) (hn : 0 < n) (m' e j : ℕ) (hj : j < n) :
    confAt a lumi n m hn m' (e * n + (j + 1)) =
      act a lumi (plainFrames n) (confAt a lumi n m hn m' (e * n + j))
        (orderAt a lumi n m e ⟨j, hj⟩) := by
  rw [← actorOf_block a lumi n m hn e j hj]
  exact crun_atomic_succ a lumi (lineWorld n m') (actorOf a lumi n m hn) (e * n + j)

theorem confAt_epochStart (a : Algo) (lumi : Bool) (n m : ℕ) (hn : 0 < n) (e : ℕ) :
    confAt a lumi n m hn m (e * n) =
      epochStart a lumi (m : ℤ) (plainFrames n) (cinit a (lineWorld n m)) e := by
  induction e with
  | zero => rw [Nat.zero_mul]; rfl
  | succ e ih =>
    have key : ∀ j, j ≤ n → confAt a lumi n m hn m (e * n + j) =
        partEpoch a lumi (plainFrames n) (orderAt a lumi n m e)
          (epochStart a lumi (m : ℤ) (plainFrames n) (cinit a (lineWorld n m)) e) j := by
      intro j
      induction j with
      | zero => intro _; exact ih
      | succ j ihj =>
        intro hj
        rw [confAt_succ a lumi n m hn m e j hj, ihj (by omega), partEpoch, dite_eq_left (by omega)]
    have h2 : (e + 1) * n = e * n + n := by ring
    rw [h2, key n le_rfl]
    rfl

/-! ## The front on the line -/

theorem init_rest (a : Algo) (n m : ℕ) : Rest (cinit a (lineWorld n m)) :=
  ⟨fun _ => rfl, fun _ => trivial⟩

/-- After `e` epochs the front has moved by at most `4 e`, and every particle by at most `e`. -/
theorem front_after {ξ : Node → ℤ} (hξ : Lip ξ) (M : ℤ) (a : Algo) (lumi : Bool) (n m m' : ℕ)
    (hn : 0 < n) (hM : ∀ y : Node, |ξ y - M| = |y.1 - (m : ℤ)|)
    (h0 : Front ξ M (cinit a (lineWorld n m)) (cinit a (lineWorld n m'))) (e : ℕ) :
    Front ξ (M - 4 * e) (confAt a lumi n m hn m (e * n)) (confAt a lumi n m hn m' (e * n)) ∧
      ∀ k, |at' ξ (confAt a lumi n m hn m (e * n)) k - ξ ((k.val : ℤ), 0)| ≤ e := by
  induction e with
  | zero =>
    rw [Nat.zero_mul]
    have e0 : M - 4 * ((0 : ℕ) : ℤ) = M := by simp
    refine ⟨by rw [e0]; exact h0, fun k => ?_⟩
    change |ξ ((k.val : ℤ), 0) - ξ ((k.val : ℤ), 0)| ≤ _
    simp
  | succ e ih =>
    have h2 : (e + 1) * n = e * n + n := by ring
    have step := front_epoch hξ a lumi (plainFrames n) (F := M - 4 * e) (M := M) (by omega)
      (orderAt a lumi n m e) (fun j => confAt a lumi n m hn m (e * n + j))
      (fun j => confAt a lumi n m hn m' (e * n + j))
      (fun j hj => confAt_succ a lumi n m hn m e j hj)
      (fun j hj => confAt_succ a lumi n m hn m' e j hj)
      (fun i i' hi => by
        simp only [Nat.add_zero, at', hM]
        rw [confAt_epochStart]
        exact farFirst_spec (m : ℤ) _ i i' hi) ih.1
    rw [h2]
    refine ⟨?_, fun k => ?_⟩
    · have e1 : M - 4 * ((e + 1 : ℕ) : ℤ) = M - 4 * e - 4 := by push_cast; ring
      rw [e1]
      exact step.1
    · have h3 := abs_le.1 (step.2 k)
      have h4 := abs_le.1 (ih.2 k)
      simp only [Nat.add_zero] at h3
      rw [abs_le]
      push_cast
      constructor <;> omega

/-- For `5 e < m` the left end cannot tell `lineWorld n m` from the all-`c0` line. -/
theorem left_end_same (a : Algo) (lumi : Bool) (n m : ℕ) (hn : 0 < n) (e : ℕ) (he : 5 * e < m) :
    Same (confAt a lumi n m hn m (e * n)) (confAt a lumi n m hn n (e * n)) ⟨0, hn⟩ := by
  have h := front_after lip_fst (m : ℤ) a lumi n m n hn (fun _ => rfl)
    ⟨init_rest a n m, init_rest a n n, fun k => by
      by_cases hk : m ≤ k.val
      · right
        change (m : ℤ) ≤ (k.val : ℤ) ∧ (m : ℤ) ≤ (k.val : ℤ)
        omega
      · left
        have hk' : ¬ n ≤ k.val := Nat.not_le.2 k.isLt
        exact ⟨rfl, by simp [cinit, hk, hk'], rfl⟩⟩ e
  rcases h.1.2.2 ⟨0, hn⟩ with hs | hs
  · exact hs
  · have h2 := abs_le.1 (h.2 ⟨0, hn⟩)
    simp only [Nat.cast_zero] at h2
    omega

/-- For `m + 5 e + 1 < n` the right end cannot tell `lineWorld n m` from the all-`c1` line. -/
theorem right_end_same (a : Algo) (lumi : Bool) (n m : ℕ) (hn : 0 < n) (e : ℕ)
    (he : m + 5 * e + 1 < n) :
    Same (confAt a lumi n m hn m (e * n)) (confAt a lumi n m hn 0 (e * n))
      ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  have h := front_after lip_neg_fst (-(m : ℤ)) a lumi n m 0 hn
    (fun y => by rw [← abs_neg]; congr 1; ring)
    ⟨init_rest a n m, init_rest a n 0, fun k => by
      by_cases hk : m ≤ k.val
      · left
        exact ⟨rfl, by simp [cinit, hk], rfl⟩
      · right
        change -(m : ℤ) ≤ -(k.val : ℤ) ∧ -(m : ℤ) ≤ -(k.val : ℤ)
        omega⟩ e
  rcases h.1.2.2 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ with hs | hs
  · exact hs
  · have h2 := abs_le.1 (h.2 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    have h3 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    simp only [h3] at h2
    omega

/-! ## From the views to the decisions -/

/-- If a particle has declared at time `T` of an admitted run, its colour is a correct decision. -/
theorem declared_colour_ok {K : Kind} {a : Algo} {w : MatterInstance} (hs : CSolves K a w)
    {r : Silbot.Run (Fin w.n)} (hr : Adm K a w r) {T : ℕ} {i : Fin w.n}
    (hd : (crun a K.lumi w r T).done i = true) :
    K.ok w (a.dec ((crun a K.lumi w r T).colour i)) := by
  obtain ⟨hq, t, hall, col, hcol, hok⟩ := hs.2 r hr
  have e : (crun a K.lumi w r T).colour i = col := by
    rcases le_total T t with h | h
    · rw [← hcol i]; exact ((hq T i hd i (Or.inl rfl) t h).2).symm
    · rw [← hcol i]; exact (hq t i (hall i).1 i (Or.inl rfl) T h).2
  rw [e]; exact hok

/-- On a solved line with time bound `b`, after `b` epochs of `farRun` all particles have declared and
show one colour, which is a correct decision. -/
theorem decided_after {K : Kind} {a : Algo} {n m b : ℕ} (hn : 0 < n)
    (hK : K.orient (plainFrames n)) (hs : CSolves K a (lineWorld n m))
    (hb : CBound K a (lineWorld n m) b) :
    ∃ t col, DecidedAt K a (lineWorld n m)
        (crun a K.lumi (lineWorld n m) (farRun a K.lumi n m hn) t) ∧
      ∀ i, (crun a K.lumi (lineWorld n m) (farRun a K.lumi n m hn) t).colour i = col ∧
        (confAt a K.lumi n m hn m (b * n)).done i = true ∧
        (confAt a K.lumi n m hn m (b * n)).colour i = col := by
  have hr := farRun_adm K a n m m hn hK
  obtain ⟨t, hdec, ht⟩ := hb.2 _ hr
  have hle : t ≤ 2 * (b * n) := by
    rcases ht with rfl | ⟨k, hk, u, hu, he⟩
    · exact Nat.zero_le _
    · have h1 := atomicRun_epochs hn _ (actorOf_all a K.lumi n m hn) he
      have h2 := Nat.mul_le_mul_right n hk
      omega
  obtain ⟨hall, col, hcol, hok⟩ := id hdec
  refine ⟨t, col, hdec, fun i => ⟨hcol i, ?_, ?_⟩⟩
  · exact done_mono a K.lumi (lineWorld n m) _ i hle (hall i).1
  · exact (((hs.2 _ hr).1 t i (hall i).1 i (Or.inl rfl) _ hle).2).trans (hcol i)

/-- If the left end declares within `b` epochs and `5 b < m`, the common decision is 0. -/
theorem decides_zero {a : Algo} {n m b : ℕ} (hn : 0 < n)
    (h0 : CSolves binaryKind a (lineWorld n n)) (hb : 5 * b < m) {col : Fin a.q}
    (hd : ∀ i, (confAt a false n m hn m (b * n)).done i = true ∧
      (confAt a false n m hn m (b * n)).colour i = col) : a.dec col = .zero := by
  have hs := left_end_same a false n m hn b hb
  have hr := farRun_adm binaryKind a n m n hn trivial
  have hok := declared_colour_ok h0 hr (T := 2 * (b * n)) (i := ⟨0, hn⟩)
    (hs.2.2.symm.trans (hd _).1)
  have e : (crun a binaryKind.lumi (lineWorld n n) (farRun a binaryKind.lumi n m hn)
      (2 * (b * n))).colour ⟨0, hn⟩ = col := hs.2.1.symm.trans (hd _).2
  rw [e] at hok
  exact hok.2.1 fun i => decide_eq_false (Nat.not_le.2 i.isLt)

/-- If the right end declares within `b` epochs and `m + 5 b + 1 < n`, the common decision is 1. -/
theorem decides_one {a : Algo} {n m b : ℕ} (hn : 0 < n)
    (h1 : CSolves binaryKind a (lineWorld n 0)) (hb : m + 5 * b + 1 < n) {col : Fin a.q}
    (hd : ∀ i, (confAt a false n m hn m (b * n)).done i = true ∧
      (confAt a false n m hn m (b * n)).colour i = col) : a.dec col = .one := by
  have hs := right_end_same a false n m hn b hb
  have hr := farRun_adm binaryKind a n m 0 hn trivial
  have hok := declared_colour_ok h1 hr (T := 2 * (b * n))
    (i := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (hs.2.2.symm.trans (hd _).1)
  have e : (crun a binaryKind.lumi (lineWorld n 0) (farRun a binaryKind.lumi n m hn)
      (2 * (b * n))).colour ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = col :=
    hs.2.1.symm.trans (hd _).2
  rw [e] at hok
  exact hok.2.2 fun i => decide_eq_true (Nat.zero_le _)

/-! ## The lower bounds -/

/-- **The split line** (our repair of the instance of Theorem 10, Optimality, p. 15): `m` particles
with `c0`, then `m` with `c1`.  An algorithm that solves this line and the two unanimous lines of the
same length within `b` epochs has `2 m <= 10 b + 2`. -/
theorem split_line_lower {a : Algo} {m b : ℕ} (hm : 0 < m)
    (h0 : CSolves binaryKind a (lineWorld (2 * m) (2 * m)))
    (h1 : CSolves binaryKind a (lineWorld (2 * m) 0))
    (hs : CSolves binaryKind a (lineWorld (2 * m) m))
    (hb : CBound binaryKind a (lineWorld (2 * m) m) b) : 2 * m ≤ 10 * b + 2 := by
  by_contra hlt
  have hn : 0 < 2 * m := by omega
  obtain ⟨_, col, _, hd⟩ := decided_after hn trivial hs hb
  have e0 := decides_zero hn h0 (by omega : 5 * b < m) fun i => (hd i).2
  have e1 := decides_one hn h1 (by omega : m + 5 * b + 1 < 2 * m) fun i => (hd i).2
  rw [e0] at e1
  cases e1

/-- The algorithm decides 1 on the instance, in every admitted run. -/
def DecidesOne (a : Algo) (w : MatterInstance) : Prop :=
  ∀ r, Adm binaryKind a w r → ∀ t, DecidedAt binaryKind a w (crun a false w r t) →
    ∀ i, a.dec ((crun a false w r t).colour i) = .one

/-- **The source's instance** (Theorem 10, Optimality, p. 15): `n` particles on a line, `c1` only at
one end, activated in decreasing distance from that end.  The bound holds for every algorithm that
decides 1 there, as the source's algorithm QTBC is stated to do. -/
theorem one_end_line_lower {a : Algo} {n b : ℕ} (hn : 2 ≤ n)
    (h0 : CSolves binaryKind a (lineWorld n n))
    (hs : CSolves binaryKind a (lineWorld n (n - 1)))
    (hone : DecidesOne a (lineWorld n (n - 1)))
    (hb : CBound binaryKind a (lineWorld n (n - 1)) b) : n ≤ 5 * b + 1 := by
  by_contra hlt
  have hn' : 0 < n := by omega
  obtain ⟨t, col, hdec, hd⟩ := decided_after hn' trivial hs hb
  have e0 := decides_zero hn' h0 (by omega : 5 * b < n - 1) fun i => (hd i).2
  have e1 := hone _ (farRun_adm binaryKind a n (n - 1) (n - 1) hn' trivial) t hdec ⟨0, hn'⟩
  have e2 := (hd ⟨0, hn'⟩).1
  change (crun a false (lineWorld n (n - 1)) (farRun a false n (n - 1) hn') t).colour _ = col at e2
  rw [show (crun a false (lineWorld n (n - 1)) (farRun a binaryKind.lumi n (n - 1) hn') t).colour
    ⟨0, hn'⟩ = col from e2, e0] at e1
  cases e1

/-- **Row `lb_DiLuna2026Consensus_binary_1`** at `model_binary`: time `Omega(n)`, on the split line. -/
theorem obligation_lb_DiLuna2026Consensus_binary_1_at_model :
    Claims.consensus_amoebots.obligation_lb_DiLuna2026Consensus_binary_1
      model_binary model_binary_assumptions := by
  intro a hsol
  refine ⟨10, by norm_num, fun N => ?_⟩
  have hadm : ∀ m', CAdmits (lineWorld (2 * (N + 1)) m') :=
    fun m' => lineWorld_admits _ m' (by omega)
  refine ⟨lineWorld (2 * (N + 1)) (N + 1), hadm _, ?_, ?_⟩
  · change 2 * (N + 1) ≥ N
    omega
  · by_cases hb : ∃ b, CBound binaryKind a (lineWorld (2 * (N + 1)) (N + 1)) b
    · right
      have ht : model_binary.time a (lineWorld (2 * (N + 1)) (N + 1)) = Nat.find hb := dite_eq_left hb
      rw [ht]
      have := split_line_lower (Nat.succ_pos N) (hsol _ (hadm _)) (hsol _ (hadm _))
        (hsol _ (hadm _)) (Nat.find_spec hb)
      change 2 * (N + 1) ≤ _
      omega
    · exact Or.inl hb

end

end MobilityMatters.Survey.ConsensusAmoebots
