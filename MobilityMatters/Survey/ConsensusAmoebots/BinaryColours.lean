module

public import MobilityMatters.Survey.ConsensusAmoebots.ConsensusModel

@[expose] public section

/-!
# Binary consensus by silent particles: do three colours suffice?

Hub task 6800 (Step-1 contract and ruling of 23 Dec 2026, option B).  Source: [DiLuna2026Consensus]
(`DiLuna2026Consensus.pdf`), Claim 8 and Corollary 9 (p. 10), Definitions 1 (p. 5), 4 (p. 6), 5 and 6
(p. 7).  Model: `model_binary` of `ConsensusModel.lean`, unchanged (FCOM, any frames, back-contraction,
Look and Move separate).

| Source | Lean name | Status |
|---|---|---|
| Claim 8 and Corollary 9, binary: no algorithm with three colours solves every instance | `Claims.consensus_amoebots.obligation_lb_DiLuna2026Consensus_binary_0` | REFUTED at `model_binary`: `binaryThreeColours_refutes` (`BinaryThreeColours.lean`, hub task 7366) |
| The same, for algorithms that end in an initial configuration | `four_colours_of_endsInitial` | PROVED (CONDITIONAL: `EndsInitial` on two particles) |
| The same claim on every single instance (`Needs`, the shape of the row before 23 Dec 2026) | `lb_binary_0_per_instance_false` | its negation PROVED (this refutes that shape, not Claim 8) |
| Two colours solve every admitted instance of two particles (not in the source) | `BinaryColours.pairAlgo_solves`, `pair_condition_needed` | PROVED |
| Claim 8 and Corollary 9, majority | none | NOT STATED |

An admitted instance, a solver and a failing algorithm are in `model_binary_sanity`
(`ConsensusModel.lean`).

## The gap in the source's argument

Claim 8 is argued informally.  The argument takes for granted that the two outcomes need two colours
besides `c0` and `c1`.  It does not consider that positions can carry information: particles may move
to empty nodes (p. 5), and Definition 5 (p. 7) asks for contracted particles at the end, not for a
connected configuration.  `BinaryColours.pairAlgo` uses this.  Its two particles move apart, and "no
neighbour" tells a particle that it has taken part, because an initial configuration of two particles
is connected.

This file shows a gap in the argument, not a refutation of the claim.  Since 27 Dec 2026 the claim with
back-contraction (Corollary 9) is refuted for binary consensus: three colours suffice for every number of
particles (`BinaryThreeColours.tri_solves`, hub task 7366).

## The condition

`EndsInitial` says that every decided configuration satisfies `CAdmits`: contracted, connected, without
holes.  It is a reading, not a clause of Definition 5.  It is suggested by p. 7 (another task should be
able to run afterwards) and by p. 10 (back-contraction is added "to obtain a new initial
configuration").

## Proof of the conditional bound (two particles, `C b` the colour of the value `b`)

1. The unanimous start `b` ends in one colour `f` that stands for `b`, on two neighbouring nodes.  These
   nodes are the start of all instances below (`unanimous_final`).
2. `f` is not `C (!b)`: that start would already be final and would announce `b`.
3. `f` is not `C b` (`final_colour_new`): a particle that sees `C b` would declare at once, also when its
   own colour is `C (!b)`, which it does not see.  In the mixed start the other particle may have looked
   before (`late_still`); quiescence then makes its decision on seeing `C (!b)` harmless, and either the
   unanimous start `!b` ends in `C b`, or two different colours are declared next to each other.
4. So the two final colours differ from each other and from `c0` and `c1`.

The proof uses that a particle does not see its own colour, and that a Look and a Move can overlap.
LUMI particles and atomic activations are not settled here.
-/

namespace MobilityMatters.Survey.ConsensusAmoebots

open MobilityMatters MobilityMatters.Matter Formalization
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open scoped Classical
noncomputable section

/-- The per-instance form of the bound is false at the model: `constAlgo` solves the all-`c0` pair with
two colours.  This refutes that shape only, not Claim 8. -/
theorem lb_binary_0_per_instance_false :
    ¬ Needs model_binary (fun alg _ => model_binary.colours alg) 4 := fun h =>
  h constAlgo (lineWorld 2 2) model_binary_sanity.1.1 (by change 2 < 4; decide) model_binary_sanity.1.2

/-- Every decided configuration is again an initial one (Def. 1): connected, contracted, no hole.  A
reading of pp. 7 and 10, not a clause of Def. 5. -/
def EndsInitial (K : Kind) (a : Algo) (w : MatterInstance) : Prop :=
  ∀ r, Adm K a w r → ∀ t, DecidedAt K a w (crun a K.lumi w r t) →
    CAdmits { w with init := (crun a K.lumi w r t).shape }

namespace BinaryColours

/-! ## Two particles -/

/-- Two particles with shapes `sh` and initial values `g`. -/
abbrev pw (sh : Fin 2 → Amp) (g : Fin 2 → Bool) : MatterInstance :=
  { (lineInstance 1) with n := 2, init := sh, sources := ∅, colour := g }

abbrev fr : Fin 2 → LocalOrientation := fun _ => ⟨0, false⟩

abbrev st {q : ℕ} (sh : Fin 2 → Amp) (col : Fin 2 → Fin q) (D : Fin 2 → Bool) : CState (Fin 2) q :=
  ⟨sh, col, fun _ => none, D⟩

/-- The action of particle `i` when the other one has colour `x`: FCOM, so its own colour is no
argument. -/
def ch (a : Algo) (sh : Fin 2 → Amp) (i : Fin 2) (x : Fin a.q) : Act a.q Node :=
  chosen a false fr (st sh (fun _ => x) (fun _ => false)) i

theorem ch_eq (a : Algo) (s : CState (Fin 2) a.q) (i : Fin 2) (x : Fin a.q)
    (h : ∀ k, k ≠ i → s.colour k = x) : chosen a false fr s i = ch a s.shape i x := by
  have hs : ∀ y, seenAt s i (fr i) y =
      seenAt (st s.shape (fun _ => x) (fun _ => false)) i (fr i) y := by
    intro y
    unfold seenAt
    by_cases hy : ∃ j, j ≠ i ∧ (s.shape j).head = y
    · rw [dite_eq_left hy, dite_eq_left hy, h _ hy.choose_spec.1]
    · rw [dite_eq_right hy, dite_eq_right hy]
  have hv : cview false s i (fr i) =
      cview false (st s.shape (fun _ => x) (fun _ => false)) i (fr i) := by
    simp only [cview, hs]
    rfl
  simp only [ch, chosen, hv]

/-- The action leaves the shape as it is. -/
def Still (a : Algo) (sh : Fin 2 → Amp) (i : Fin 2) (x : Fin a.q) : Prop :=
  nextShape sh i (ch a sh i x).mv = some (sh i)

theorem next_ne_none (a : Algo) {sh : Fin 2 → Amp} (hc : ∀ i, (sh i).tail = none) (i : Fin 2)
    (x : Fin a.q) : nextShape sh i (ch a sh i x).mv ≠ none := by
  have he : ∀ u v, ¬ edgeOccupied sh u v := by
    rintro u v ⟨j, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> rw [hc j] at h <;> cases h
  unfold ch chosen
  cases (a.rule (cview false (st sh (fun _ => x) (fun _ => false)) i (fr i))).mv with
  | stay => simp [resolveMv, nextShape, hc]
  | back => simp [resolveMv, nextShape, hc]
  | expand d =>
    have : lattice.Adj (sh i).head ((sh i).neighbour (fr i) d) := ⟨_, rfl⟩
    simp [resolveMv, nextShape, hc, he, this]

theorem act_st (a : Algo) (sh : Fin 2 → Amp) (col : Fin 2 → Fin a.q) (D : Fin 2 → Bool) (i : Fin 2)
    (x : Fin a.q) (hx : ∀ k, k ≠ i → col k = x) (h : Still a sh i x) :
    act a false fr (st sh col D) i = st sh (Function.update col i ((ch a sh i x).recolour.getD (col i)))
      (Function.update D i (D i || (ch a sh i x).halt)) := by
  rw [act_eq a false fr _ i (fun _ => rfl), ch_eq a _ i x hx]
  have h' : nextShape sh i (ch a sh i x).mv = some (sh i) := h
  simp only [h', Function.update_eq_self]

/-- Conversely, an activation without effect. -/
theorem still_of_act (a : Algo) {s : CState (Fin 2) a.q} (hp : ∀ k, s.pending k = none)
    (hc : ∀ i, (s.shape i).tail = none) (i : Fin 2) (x : Fin a.q) (hx : ∀ k, s.colour k = x)
    (h1 : (act a false fr s i).shape i = s.shape i) (h2 : (act a false fr s i).colour i = x) :
    Still a s.shape i x ∧ (ch a s.shape i x).recolour.getD x = x := by
  rw [act_eq a false fr s i hp, ch_eq a s i x (fun k _ => hx k)] at h1 h2
  unfold Still
  cases hn : nextShape s.shape i (ch a s.shape i x).mv with
  | none => exact absurd hn (next_ne_none a hc i x)
  | some y =>
    rw [hn] at h1 h2
    simp only [Function.update_self, hx] at h1 h2
    exact ⟨by rw [h1], h2⟩

/-- `b` and the other particle in turn. -/
def alt (b : Fin 2) (j : ℕ) : Fin 2 := if j % 2 = 0 then b else b + 1

theorem fin2 (b i : Fin 2) : i = b ∨ i = b + 1 := by revert b i; decide
theorem fin2_ne (b : Fin 2) : b + 1 ≠ b := by revert b; decide
theorem fin2_ne_iff {b i : Fin 2} (h : i ≠ b) : i = b + 1 := (fin2 b i).resolve_left h
theorem fin2_other {i k j : Fin 2} (h : k ≠ i) (h' : j ≠ k) : j = i := by revert i j k; decide
theorem fin2_twice (b : Fin 2) : b + 1 + 1 = b := by revert b; decide

theorem alt_fair (b i : Fin 2) (t : ℕ) : ∃ u ≥ t, alt b u = i := by
  rcases fin2 b i with rfl | rfl
  · exact ⟨2 * t, by omega, by simp [alt]⟩
  · exact ⟨2 * t + 1, by omega, by simp [alt]⟩

abbrev R (b : Fin 2) : Silbot.Run (Fin 2) := atomicRun (alt b)

theorem R_adm (a : Algo) (sh : Fin 2 → Amp) (g : Fin 2 → Bool) (b : Fin 2) :
    Adm binaryKind a (pw sh g) (R b) :=
  atomicRun_adm binaryKind a (pw sh g) (alt b) trivial (fun i t => alt_fair b i t)

/-- A solved run is constant from some time on. -/
theorem final {a : Algo} {w : MatterInstance} (hs : CSolves binaryKind a w)
    {r : Silbot.Run (Fin w.n)} (hr : Adm binaryKind a w r) :
    ∃ T col, binaryOk w (a.dec col) ∧ DecidedAt binaryKind a w (crun a false w r T) ∧
      ∀ u ≥ T, (∀ i, (crun a false w r u).done i = true) ∧
        (crun a false w r u).shape = (crun a false w r T).shape ∧
        ∀ i, (crun a false w r u).colour i = col := by
  obtain ⟨hq, T, hd⟩ := hs.2 r hr
  obtain ⟨col, hcol, hok⟩ := hd.2
  refine ⟨T, col, hok, hd, fun u hu => ⟨fun i => done_mono a false w r i hu (hd.1 i).1, ?_, ?_⟩⟩
  · funext i; exact (hq T i (hd.1 i).1 i (Or.inl rfl) u hu).1
  · intro i; exact (hq T i (hd.1 i).1 i (Or.inl rfl) u hu).2.trans (hcol i)

def C (a : Algo) (b : Bool) : Fin a.q := if b then a.c1 else a.c0
def V (b : Bool) : Verdict := if b then .one else .zero

theorem C_ne (a : Algo) (b : Bool) : C a b ≠ C a (!b) := by
  cases b
  · exact a.ne
  · exact a.ne.symm

theorem V_ne (b : Bool) : V b ≠ V (!b) := by cases b <;> simp [V]

theorem ok_const {w : MatterInstance} {b : Bool} {v : Verdict} (hw : ∀ i, w.colour i = b)
    (h : binaryOk w v) : v = V b := by
  cases b
  · exact h.2.1 hw
  · exact h.2.2 hw

/-- The state after `j` atomic activations, `b` first. -/
abbrev S (a : Algo) (sh : Fin 2 → Amp) (g : Fin 2 → Bool) (b : Fin 2) (j : ℕ) : CState (Fin 2) a.q :=
  crun a false (pw sh g) (R b) (2 * j)

theorem S_zero (a : Algo) (sh g b) : S a sh g b 0 = st sh (fun i => C a (g i)) (fun _ => false) := rfl

theorem S_succ (a : Algo) (sh g b j) : S a sh g b (j + 1) = act a false fr (S a sh g b j) (alt b j) :=
  crun_atomic_succ a false (pw sh g) (alt b) j

/-- Both particles keep colour `x` and their shape when both show `x`. -/
def Fix (a : Algo) (sh : Fin 2 → Amp) (x : Fin a.q) : Prop :=
  ∀ i, Still a sh i x ∧ (ch a sh i x).recolour.getD x = x

theorem const_from {a : Algo} {sh : Fin 2 → Amp} {x : Fin a.q} (hf : Fix a sh x) {g b j0}
    {D : Fin 2 → Bool} (h0 : S a sh g b j0 = st sh (fun _ => x) D) :
    ∀ j ≥ j0, ∃ D', S a sh g b j = st sh (fun _ => x) D' ∧
      ∀ i, D' i = true → D i = true ∨ (ch a sh i x).halt = true := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨D, h0, fun i h => Or.inl h⟩
  | succ j _ ih =>
    obtain ⟨D', h1, h2⟩ := ih
    refine ⟨Function.update D' (alt b j) (D' (alt b j) || (ch a sh (alt b j) x).halt), ?_, ?_⟩
    · rw [S_succ, h1, act_st a sh _ D' _ x (fun _ _ => rfl) (hf _).1, (hf _).2,
        Function.update_eq_self]
    · intro i hi
      by_cases h : i = alt b j
      · subst h
        rw [Function.update_self, Bool.or_eq_true] at hi
        exact hi.elim (h2 _) Or.inr
      · rw [Function.update_of_ne h] at hi
        exact h2 i hi

variable {a : Algo}

theorem adjacent_of_connected {x y : Node} (hxy : x ≠ y) {s : Set Node} (hs : ∀ z, z ∈ s ↔ z = x ∨ z = y)
    (h : ConnectedShape s) : lattice.Adj x y := by
  obtain ⟨p⟩ := h.preconnected ⟨x, (hs x).2 (Or.inl rfl)⟩ ⟨y, (hs y).2 (Or.inr rfl)⟩
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ v _ hadj _ =>
    have hv : lattice.Adj x v.1 := hadj
    rcases (hs v.1).1 v.2 with e | e
    · rw [e] at hv; exact absurd hv (lattice.loopless.irrefl x)
    · rwa [e] at hv

/-- What the argument needs of the final shapes. -/
structure Good (sh : Fin 2 → Amp) : Prop where
  contr : ∀ i, (sh i).tail = none
  adm : ∀ g, CAdmits (pw sh g)

theorem Good.adj {sh : Fin 2 → Amp} (h : Good sh) (i : Fin 2) : Nbr sh i (i + 1) := by
  have h01 : lattice.Adj (sh 0).head (sh 1).head := by
    obtain ⟨_, hv, _, hsc⟩ := h.adm (fun _ => false)
    refine adjacent_of_connected (hv.2 (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide)).1 ?_ hsc.1
    intro z
    change (∃ i : Fin 2, z ∈ (sh i).occupied) ↔ _
    simp [Fin.exists_fin_two, Amp.occupied, h.contr]
  refine ⟨(fin2_ne i).symm, ?_⟩
  rcases fin2 0 i with rfl | rfl
  · exact h01
  · exact h01.symm

/-- If particle `k` is done after its first activation, the final colour is that of both. -/
theorem first_done {sh : Fin 2 → Amp} (hg : Good sh) {g : Fin 2 → Bool}
    (hs : CSolves binaryKind a (pw sh g)) (k : Fin 2) {x : Fin a.q} (hx : C a (g (k + 1)) = x)
    (hst : Still a sh k x) (hh : (ch a sh k x).halt = true) :
    (ch a sh k x).recolour.getD (C a (g k)) = x := by
  have hr := R_adm a sh g k
  have h1 : S a sh g k 1 = _ := (S_succ a sh g k 0).trans ((congrArg (fun s => act a false fr s _)
    (S_zero a sh g k)).trans (act_st a sh _ _ (alt k 0) x (fun j hj => by
      rw [fin2_ne_iff hj]; exact hx) hst))
  have ha : alt k 0 = k := rfl
  rw [ha] at h1
  obtain ⟨T, col, _, _, hT⟩ := final hs hr
  have hd : (S a sh g k 1).done k = true := by rw [h1]; simp [hh]
  have hn : Nbr (S a sh g k 1).shape k (k + 1) := by rw [h1]; exact hg.adj k
  have q1 := ((hs.2 _ hr).1 (2 * 1) k hd k (Or.inl rfl) (max T 2) (le_max_right _ _)).2
  have q2 := ((hs.2 _ hr).1 (2 * 1) k hd (k + 1) (Or.inr hn) (max T 2) (le_max_right _ _)).2
  have e1 := (hT (max T 2) (le_max_left _ _)).2.2 k
  have e2 := (hT (max T 2) (le_max_left _ _)).2.2 (k + 1)
  have c1 : (S a sh g k 1).colour k = (ch a sh k x).recolour.getD (C a (g k)) := by rw [h1]; simp
  have c2 : (S a sh g k 1).colour (k + 1) = x := by
    rw [h1]; simp [hx]
  exact c1.symm.trans (q1.symm.trans (e1.trans (e2.symm.trans (q2.trans c2))))

/-- If the unanimous start `b` on `sh` does not change, every particle declares at its first
activation, and the colour of `b` stands for `b`. -/
theorem fix_start {sh : Fin 2 → Amp} {b : Bool} (hf : Fix a sh (C a b))
    (hs : CSolves binaryKind a (pw sh fun _ => b)) :
    (∀ i, (ch a sh i (C a b)).halt = true) ∧ a.dec (C a b) = V b := by
  obtain ⟨T, col, hok, _, hT⟩ := final hs (R_adm a sh (fun _ => b) 0)
  obtain ⟨D', h1, h2⟩ := const_from hf (S_zero a sh (fun _ => b) 0) T (Nat.zero_le _)
  have h := hT (2 * T) (by omega)
  constructor
  · intro i
    have := h.1 i
    change (S a sh (fun _ => b) 0 T).done i = true at this
    rw [h1] at this
    exact (h2 i this).resolve_left (by simp)
  · have : (S a sh (fun _ => b) 0 T).colour 0 = col := h.2.2 0
    rw [h1] at this
    rw [show C a b = col from this]
    exact ok_const (fun _ => rfl) hok

/-- The overlapping run: `k` looks, `i` looks and moves, `k` moves; then activations in turn. -/
def lateRun (i k : Fin 2) : Silbot.Run (Fin 2) :=
  ⟨fun t => match t with
    | 0 => .look k | 1 => .look i | 2 => .move i | 3 => .move k
    | t + 4 => (R i).ev t, fr⟩

theorem step_look (o) {s : CState (Fin 2) a.q} {i} (h : s.pending i = none) :
    s.step a false o (.look i) =
      ⟨s.shape, s.colour, Function.update s.pending i (some (chosen a false o s i)), s.done⟩ := by
  simp [CState.step, h]

theorem step_move_pending (o) (s : CState (Fin 2) a.q) (i j) :
    (s.step a false o (.move i)).pending j = if j = i then none else s.pending j := by
  simp only [CState.step]
  split
  · next h => by_cases hj : j = i <;> simp [hj, h]
  · split <;> by_cases hj : j = i <;> simp [hj]

theorem late_pending (w : Fin 2 → Amp) (g) (i k : Fin 2) (hik : k ≠ i) :
    let c := crun a false (pw w g) (lateRun i k)
    (c 0).pending k = none ∧ (c 1).pending i = none ∧ (c 2).pending i ≠ none ∧
      (c 3).pending k ≠ none ∧ ∀ j, (c 4).pending j = none := by
  intro c
  have h1 : c 1 = _ := step_look fr (s := c 0) (i := k) rfl
  have p1 : (c 1).pending i = none := by rw [h1]; simp [Function.update_of_ne hik.symm]; rfl
  have h2 : c 2 = _ := step_look fr (s := c 1) (i := i) p1
  have p2 : (c 2).pending k ≠ none := by rw [h2, h1]; simp [Function.update_of_ne hik]
  have p3 : ∀ j, (c 3).pending j = if j = i then none else (c 2).pending j :=
    step_move_pending fr (c 2) i
  have p4 : ∀ j, (c 4).pending j = if j = k then none else (c 3).pending j :=
    step_move_pending fr (c 3) k
  refine ⟨rfl, p1, by rw [h2]; simp, by rw [p3, ite_eq_right hik]; exact p2, fun j => ?_⟩
  rw [p4]
  split
  · rfl
  · next h =>
    have : j = i := fin2_other hik h
    rw [p3, ite_eq_left this]

theorem late_adm (sh : Fin 2 → Amp) (g) (i k : Fin 2) (hik : k ≠ i) :
    Adm binaryKind a (pw sh g) (lateRun i k) := by
  have hR := R_adm a sh g i
  obtain ⟨h0, h1, h2, h3, h4⟩ := late_pending (a := a) sh g i k hik
  have hp : ∀ j m, (crun a false (pw sh g) (lateRun i k) (2 * j + 4)).pending m = none := by
    intro j
    induction j with
    | zero => exact h4
    | succ j ih =>
      have e : crun a false (pw sh g) (lateRun i k) (2 * (j + 1) + 4) =
          act a false fr (crun a false (pw sh g) (lateRun i k) (2 * j + 4)) (alt i j) := by
        change ((crun a false (pw sh g) (lateRun i k) (2 * j + 4)).step a false _
          ((R i).ev (2 * j))).step a false _ ((R i).ev (2 * j + 1)) = _
        rw [atomicRun_even, atomicRun_odd]; rfl
      rw [e]; exact act_pending _ _ _ _ _ ih
  refine ⟨trivial, fun m t => ?_, fun t m => ?_⟩
  · obtain ⟨⟨u, hu, h⟩, ⟨v, hv, h'⟩⟩ := hR.2.1 m t
    exact ⟨⟨u + 4, by omega, h⟩, ⟨v + 4, by omega, h'⟩⟩
  · match t with
    | 0 => exact ⟨fun _ => rfl, fun h => by cases h⟩
    | 1 => exact ⟨fun h => (by cases h; exact h1), fun h => (by cases h)⟩
    | 2 => exact ⟨fun h => (by cases h), fun h => (by cases h; exact h2)⟩
    | 3 => exact ⟨fun h => (by cases h), fun h => (by cases h; exact h3)⟩
    | t + 4 =>
      obtain ⟨j, hj | hj⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
      · subst hj
        refine ⟨fun _ => hp j m, fun h => ?_⟩
        have h' : (R i).ev (2 * j) = .move m := h
        rw [atomicRun_even] at h'; cases h'
      · subst hj
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h' : (R i).ev (2 * j + 1) = .look m := h
          rw [atomicRun_odd] at h'; cases h'
        · have h' : (R i).ev (2 * j + 1) = .move m := h
          rw [atomicRun_odd] at h'
          have hm : alt i j = m := by injection h'
          change ((crun a false (pw sh g) (lateRun i k) (2 * j + 4)).step a false _
            ((R i).ev (2 * j))).pending m ≠ none
          rw [atomicRun_even, hm, step_look _ (hp j m)]
          simp

/-- **The overlap.**  `i` starts with the other value, sees `x` and declares `x`.  A decision that
`k` took before must leave `k` as it is. -/
theorem late_still {sh : Fin 2 → Amp} (hg : Good sh) {g : Fin 2 → Bool}
    (hs : CSolves binaryKind a (pw sh g)) (i : Fin 2) {x y : Fin a.q}
    (hx : C a (g (i + 1)) = x) (hy : C a (g i) = y) (hst : Still a sh i x)
    (hh : (ch a sh i x).halt = true) :
    Still a sh (i + 1) y ∧ (ch a sh (i + 1) y).recolour.getD x = x := by
  have hik := fin2_ne i
  have hr := late_adm (a := a) sh g i (i + 1) hik
  set c := crun a false (pw sh g) (lateRun i (i + 1)) with hc
  have h1 : c 1 = _ := step_look fr (s := c 0) (i := i + 1) rfl
  have e1 : chosen a false fr (c 0) (i + 1) = ch a sh (i + 1) y :=
    ch_eq a (c 0) (i + 1) y (fun j hj => by
      rw [fin2_ne_iff hj, fin2_twice]; exact hy)
  rw [e1] at h1
  have p1 : (c 1).pending i = none := by rw [h1]; simp; rfl
  have h2 : c 2 = _ := step_look fr (s := c 1) (i := i) p1
  have e2 : chosen a false fr (c 1) i = ch a sh i x := by
    have : (c 1).shape = sh := by rw [h1]; rfl
    rw [← this]
    exact ch_eq a (c 1) i x (fun j hj => by rw [fin2_ne_iff hj, h1]; exact hx)
  rw [e2] at h2
  have s2 : (c 2).shape = sh := by rw [h2, h1]; rfl
  have p2 : (c 2).pending i = some (ch a sh i x) := by rw [h2]; simp
  have p2' : (c 2).pending (i + 1) = some (ch a sh (i + 1) y) := by
    rw [h2]; simp only [Function.update_of_ne hik]; rw [h1]; simp
  have c2 : (c 2).colour (i + 1) = x := by rw [h2, h1]; exact hx
  have hst' : nextShape (c 2).shape i (ch a sh i x).mv = some (sh i) := by rw [s2]; exact hst
  have h3 : c 3 = (c 2).step a false fr (.move i) := rfl
  simp only [CState.step, p2, hst'] at h3
  have s3 : (c 3).shape = sh := by rw [h3, s2]; exact Function.update_eq_self _ _
  have d3 : (c 3).done i = true := by rw [h3]; simp [hh]
  have c3 : (c 3).colour (i + 1) = x := by rw [h3]; simp [c2]
  have p3 : (c 3).pending (i + 1) = some (ch a sh (i + 1) y) := by
    rw [h3]; simp [p2']
  have hq := (hs.2 _ hr).1 3 i d3 (i + 1) (Or.inr (by
    change Nbr (c 3).shape i (i + 1); rw [s3]; exact hg.adj i)) 4 (by omega)
  have q1 : (c 4).shape (i + 1) = (c 3).shape (i + 1) := hq.1
  have q2 : (c 4).colour (i + 1) = (c 3).colour (i + 1) := hq.2
  have h4 : c 4 = (c 3).step a false fr (.move (i + 1)) := rfl
  unfold Still
  cases hn : nextShape sh (i + 1) (ch a sh (i + 1) y).mv with
  | none => exact absurd hn (next_ne_none a hg.contr _ _)
  | some z =>
    have hn' : nextShape (c 3).shape (i + 1) (ch a sh (i + 1) y).mv = some z := by rw [s3]; exact hn
    simp only [CState.step, p3, hn'] at h4
    rw [h4, s3] at q1
    rw [h4, c3] at q2
    simp only [Function.update_self] at q1 q2
    exact ⟨by rw [q1], q2⟩

/-- **Core.**  A solver that ends the unanimous start `b` on the adjacent pair `sh` in the colour
`f` does not use an initial colour for it. -/
theorem final_colour_new (hs : ∀ w, CAdmits w → w.n = 2 → CSolves binaryKind a w) {sh : Fin 2 → Amp}
    (hg : Good sh) {b : Bool} {f : Fin a.q} (hf : Fix a sh f) (hv : a.dec f = V b) :
    ∀ b', f ≠ C a b' := by
  have hw := fun g => hs _ (hg.adm g) rfl
  have h1 : f ≠ C a (!b) := by
    rintro rfl
    exact V_ne b (hv.symm.trans (fix_start hf (hw _)).2)
  have h2 : f ≠ C a b := by
    rintro rfl
    have hh := (fix_start hf (hw _)).1
    -- the mixed start: `i` has the other value
    have g1 : ∀ i : Fin 2, (Function.update (fun _ => b) i (!b) : Fin 2 → Bool) i = !b := fun i => by simp
    have g2 : ∀ i : Fin 2, (Function.update (fun _ => b) i (!b) : Fin 2 → Bool) (i + 1) = b :=
      fun i => by simp
    have hl : ∀ i, Still a sh (i + 1) (C a (!b)) ∧
        (ch a sh (i + 1) (C a (!b))).recolour.getD (C a b) = C a b := fun i =>
      late_still hg (hw (Function.update (fun _ => b) i (!b))) i (by rw [g2]) (by rw [g1]) (hf i).1 (hh i)
    have hl' : ∀ i, Still a sh i (C a (!b)) ∧
        (ch a sh i (C a (!b))).recolour.getD (C a b) = C a b := fun i => by
      have := hl (i + 1); rwa [fin2_twice] at this
    by_cases hr : ∀ i, (ch a sh i (C a (!b))).recolour = none
    · have hf' : Fix a sh (C a (!b)) := fun i => ⟨(hl' i).1, by rw [hr i]; rfl⟩
      have hh' := (fix_start hf' (hw _)).1
      have := first_done hg (hw (Function.update (fun _ => b) 0 (!b))) (0 + 1) (x := C a (!b))
        (by rw [fin2_twice, g1]) (hl' _).1 (hh' _)
      rw [hr, g2] at this
      exact C_ne a b this
    · push Not at hr
      obtain ⟨k, hk⟩ := hr
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hk
      have hzx : z = C a b := by have := (hl' k).2; rwa [hz] at this
      subst hzx
      have hik := fin2_ne k
      have hrk : (ch a sh (k + 1) (C a b)).recolour.getD (C a (!b)) = C a b := by
        have := first_done hg (hw (Function.update (fun _ => b) (k + 1) (!b))) (k + 1)
          (x := C a b) (by rw [g2]) (hf _).1 (hh _)
        rwa [g1] at this
      have s1 := S_succ a sh (fun _ => !b) k 0
      rw [S_zero, show alt k 0 = k from rfl, act_st a sh _ _ k (C a (!b)) (fun _ _ => rfl) (hl' k).1, hz,
        Option.getD_some] at s1
      have s2 := S_succ a sh (fun _ => !b) k 1
      rw [s1, show alt k 1 = k + 1 from rfl, act_st a sh _ _ (k + 1) (C a b) (fun j hj => by
        rw [fin2_ne_iff hj, fin2_twice]; simp) (hf _).1, Function.update_of_ne hik, hrk] at s2
      have hcol : Function.update (Function.update (fun _ : Fin 2 => C a (!b)) k (C a b)) (k + 1) (C a b)
          = fun _ => C a b := by
        funext j
        rcases fin2 k j with rfl | rfl
        · simp
        · simp
      rw [hcol] at s2
      obtain ⟨T, col, hok, _, hT⟩ := final (hw fun _ => !b) (R_adm a sh (fun _ => !b) k)
      obtain ⟨D', h3, _⟩ := const_from hf s2 (T + 2) (by omega)
      have hc : (S a sh (fun _ => !b) k (T + 2)).colour 0 = col := (hT (2 * (T + 2)) (by omega)).2.2 0
      rw [h3] at hc
      have hd := ok_const (b := !b) (fun _ => rfl) hok
      rw [← show C a b = col from hc] at hd
      exact V_ne b (hv.symm.trans hd)
  intro b'
  by_cases h : b' = b
  · rw [h]; exact h2
  · rw [show b' = !b by cases b <;> cases b' <;> simp_all]; exact h1

/-- The final configuration of a unanimous pair. -/
theorem unanimous_final (hs : ∀ w, CAdmits w → w.n = 2 → CSolves binaryKind a w)
    (he : ∀ w, CAdmits w → w.n = 2 → EndsInitial binaryKind a w) (b : Bool) :
    ∃ sh f, Good sh ∧ Fix a sh f ∧ a.dec f = V b := by
  let sh0 : Fin 2 → Amp := (lineWorld 2 0).init
  have hw : CAdmits (pw sh0 fun _ => b) := lineWorld_admits 2 0 le_rfl
  have hr := R_adm a sh0 (fun _ => b) 0
  obtain ⟨T, f, hok, hd, hT⟩ := final (hs _ hw rfl) hr
  have hE := he _ hw rfl _ hr T hd
  refine ⟨(crun a false (pw sh0 fun _ => b) (R 0) T).shape, f, ⟨fun i => (hd.1 i).2, fun g => hE⟩, ?_,
    ok_const (fun _ => rfl) hok⟩
  intro i
  obtain ⟨j, hj, hi⟩ := alt_fair 0 i T
  have h1 := hT (2 * j) (by omega)
  have h2 := hT (2 * (j + 1)) (by omega)
  rw [← h1.2.1]
  have e := S_succ a sh0 (fun _ => b) 0 j
  rw [hi] at e
  refine still_of_act a (s := S a sh0 (fun _ => b) 0 j) (crun_atomic_pending a false (pw sh0 fun _ => b) (alt 0) j) ?_ i f
    h1.2.2 ?_ ?_
  · intro k
    change ((crun a false (pw sh0 fun _ => b) (R 0) (2 * j)).shape k).tail = none
    rw [h1.2.1]; exact (hd.1 k).2
  · rw [← e]; exact congrFun (h2.2.1.trans h1.2.1.symm) i
  · rw [← e]; exact h2.2.2 i

/-! ## The pair algorithm: two colours, for two particles that may separate -/

/-- Some visible particle has colour `x`. -/
def SeesColour {q : ℕ} (v : ColView q) (x : Fin q) : Prop :=
  (∃ d z, v.near d = some z ∧ z.colour = x) ∨ ∃ d e z, v.far d e = some z ∧ z.colour = x

/-- A particle on a neighbouring node. -/
def SeesNear {q : ℕ} (v : ColView q) : Prop := ∃ d z, v.near d = some z

/-- The rule of the pair algorithm. -/
def pairRule (v : ColView 2) : Act 2 (ZMod 6) :=
  ⟨if SeesColour v 0 then some 0 else none,
   if v.expanded = true then .stay else
     if h : SeesNear v then .expand (h.choose + 3) else .stay,
   decide (v.expanded = false ∧ ¬ SeesNear v)⟩

theorem pairRule_expanded {v : ColView 2} (hx : v.expanded = true) :
    (pairRule v).mv = .stay ∧ (pairRule v).halt = false := by simp [pairRule, hx]

theorem pairRule_alone {v : ColView 2} (hx : v.expanded = false) (hv : ¬ SeesNear v) :
    (pairRule v).mv = .stay ∧ (pairRule v).halt = true := by simp [pairRule, hx, hv]

theorem pairRule_near {v : ColView 2} (hx : v.expanded = false) (hv : SeesNear v) :
    (pairRule v).mv = .expand (hv.choose + 3) ∧ (pairRule v).halt = false := by
  simp [pairRule, hx, hv]

/-- **The pair algorithm.**  Who sees `c0` takes `c0`.  A contracted particle with a neighbour
expands directly away from it, an expanded one contracts to its target, and a contracted particle
without a neighbour stays and declares. -/
def pairAlgo : Algo where
  q := 2
  c0 := 0
  c1 := 1
  ne := by decide
  dec := fun c => if c = 0 then .zero else .one
  rule := pairRule

theorem toGlobal_surj (o : LocalOrientation) (e : ZMod 6) : ∃ d, o.toGlobal d = e := by
  obtain ⟨r, f⟩ := o
  revert r f e; decide

theorem dirVec_toGlobal_three (o : LocalOrientation) (d : ZMod 6) :
    dirVec (o.toGlobal (d + 3)) = -dirVec (o.toGlobal d) := by
  obtain ⟨r, f⟩ := o
  revert r f d; decide

section Pair

variable {w : MatterInstance}

/-- The start node of `i`. -/
def hm (w : MatterInstance) (i : Fin w.n) : Node := (w.init i).head
/-- The node next to `i` on the side away from `j`. -/
def aw (w : MatterInstance) (i j : Fin w.n) : Node := hm w i + hm w i - hm w j
/-- The colour of an initial value. -/
def iv (b : Bool) : Fin pairAlgo.q := if b then pairAlgo.c1 else pairAlgo.c0
/-- The common final colour: the conjunction of the two values. -/
def fc (w : MatterInstance) (i j : Fin w.n) : Fin pairAlgo.q := iv (w.colour i && w.colour j)

theorem fc_comm (i j : Fin w.n) : fc w i j = fc w j i := by simp [fc, Bool.and_comm]

/-- An admitted pair: two particles, on neighbouring nodes. -/
structure IsPair (w : MatterInstance) : Prop where
  two : w.n = 2
  adj : ∀ i j : Fin w.n, i ≠ j → ∃ D, hm w i = hm w j + dirVec D
  contr : ∀ i, w.init i = ⟨hm w i, none⟩

theorem IsPair.only (h : IsPair w) {i j k : Fin w.n} (hij : i ≠ j) (hk : k ≠ i) : k = j := by
  have := h.two
  have := Fin.val_ne_of_ne hij
  have := Fin.val_ne_of_ne hk
  exact Fin.ext (by omega)

theorem IsPair.other (h : IsPair w) (i : Fin w.n) : ∃ j, i ≠ j := by
  have := h.two
  refine ⟨⟨1 - i.val, by omega⟩, fun e => ?_⟩
  have := congrArg Fin.val e
  simp only at this
  omega

theorem isPair_of_admits (h : CAdmits w) (hn : w.n = 2) : IsPair w := by
  obtain ⟨_, hv, hc, hsc⟩ := h
  have hc' : ∀ i, (w.init i).tail = none := hc
  refine ⟨hn, fun i j hij => ?_, fun i => ?_⟩
  · have : lattice.Adj (w.init j).head (w.init i).head := by
      refine adjacent_of_connected (hv.2 j i hij.symm).1 ?_ hsc.1
      intro z
      change (∃ k : Fin w.n, z ∈ (w.init k).occupied) ↔ _
      constructor
      · rintro ⟨k, hk⟩
        have hk' : z = (w.init k).head := by simpa [Amp.occupied, hc'] using hk
        by_cases e : k = i
        · subst e; exact Or.inr hk'
        · have : k = j := Fin.ext (by
            have := Fin.val_ne_of_ne hij
            have := Fin.val_ne_of_ne e
            omega)
          subst this; exact Or.inl hk'
      · rintro (e | e)
        · exact ⟨j, by simp [Amp.occupied, hc', e]⟩
        · exact ⟨i, by simp [Amp.occupied, hc', e]⟩
    exact this
  · have := hc' i
    cases hh : w.init i
    simp_all [hm]

/-- The nodes of a pair on its line. -/
structure Geo (w : MatterInstance) (i j : Fin w.n) : Prop where
  hh : hm w j ≠ hm w i
  ha : aw w i j ≠ hm w i
  haj : aw w i j ≠ hm w j
  haa : aw w i j ≠ aw w j i
  nah : ∀ d, hm w j ≠ aw w i j + dirVec d
  naa : ∀ d, aw w j i ≠ aw w i j + dirVec d
  nha : ∀ d, aw w j i ≠ hm w i + dirVec d
  adj : ∃ d, aw w i j = hm w i + dirVec d
  vis : ∃ d, hm w j = hm w i + dirVec d
  vis2 : ∃ d e, aw w j i = hm w i + dirVec d + dirVec e

theorem IsPair.geo (h : IsPair w) {i j : Fin w.n} (hij : i ≠ j) : Geo w i j := by
  obtain ⟨D, hD⟩ := h.adj i j hij
  have k1 : ∀ D, dirVec D ≠ 0 := by decide
  have k2 : ∀ D, dirVec D + dirVec D ≠ 0 := by decide
  have k3 : ∀ D, dirVec D + dirVec D + dirVec D ≠ 0 := by decide
  have k4 : ∀ D d, dirVec D + dirVec D + dirVec d ≠ 0 := by decide
  have k5 : ∀ D d, dirVec D + dirVec D + dirVec D + dirVec d ≠ 0 := by decide
  have k6 := dirVec_add_three D
  constructor
  · intro e; exact k1 D (by linear_combination -hD - e)
  · intro e; simp only [aw] at e; exact k1 D (by linear_combination e - hD)
  · intro e; simp only [aw] at e; exact k2 D (by linear_combination e - 2 * hD)
  · intro e; simp only [aw] at e; exact k3 D (by linear_combination e - 3 * hD)
  · intro d e; simp only [aw] at e; exact k4 D d (by linear_combination -e - 2 * hD)
  · intro d e; simp only [aw] at e; exact k5 D d (by linear_combination -e - 3 * hD)
  · intro d e; simp only [aw] at e; exact k4 D d (by linear_combination -e - 2 * hD)
  · exact ⟨D, by simp only [aw]; linear_combination hD⟩
  · exact ⟨D + 3, by rw [k6]; linear_combination -hD⟩
  · exact ⟨D + 3, D + 3, by rw [k6]; simp only [aw]; linear_combination -2 * hD⟩

/-- Where particle `i` is and what it may have decided, `j` being the other one. -/
inductive Loc (w : MatterInstance) (s : CState (Fin w.n) pairAlgo.q) (i j : Fin w.n) : Prop
  | home (hs : s.shape i = ⟨hm w i, none⟩)
      (hc : s.colour i = iv (w.colour i) ∨ s.colour i = fc w i j)
      (hd : s.done i = true → s.colour i = fc w i j ∧ s.shape j = ⟨aw w j i, none⟩)
      (hp : ∀ p, s.pending i = some p → p.recolour.getD (s.colour i) = fc w i j ∧
        ((p.mv = .expand (aw w i j) ∧ p.halt = false ∧ s.done i = false) ∨
          (p.mv = .stay ∧ p.halt = true ∧ s.shape j = ⟨aw w j i, none⟩)))
  | mid (hs : s.shape i = ⟨hm w i, some (aw w i j)⟩) (hc : s.colour i = fc w i j)
      (hd : s.done i = false)
      (hp : ∀ p, s.pending i = some p → p.recolour.getD (s.colour i) = fc w i j ∧
        p.mv = .stay ∧ p.halt = false)
  | away (hs : s.shape i = ⟨aw w i j, none⟩) (hc : s.colour i = fc w i j)
      (hp : ∀ p, s.pending i = some p → p.recolour.getD (s.colour i) = fc w i j ∧
        p.mv = .stay ∧ p.halt = true)

variable {s s' : CState (Fin w.n) pairAlgo.q} {i j : Fin w.n}

theorem Loc.congr (h : Loc w s i j) (h1 : s'.shape i = s.shape i) (h2 : s'.colour i = s.colour i)
    (h3 : s'.pending i = s.pending i) (h4 : s'.done i = s.done i)
    (h5 : s.shape j = ⟨aw w j i, none⟩ → s'.shape j = ⟨aw w j i, none⟩) : Loc w s' i j := by
  cases h with
  | home hs hc hd hp =>
    refine .home (h1.trans hs) (by rwa [h2]) (fun h => ?_) (fun p h => ?_)
    · rw [h4] at h; rw [h2]; exact ⟨(hd h).1, h5 (hd h).2⟩
    · rw [h3] at h; rw [h2, h4]
      exact ⟨(hp p h).1, (hp p h).2.imp id fun e => ⟨e.1, e.2.1, h5 e.2.2⟩⟩
  | mid hs hc hd hp =>
    exact .mid (h1.trans hs) (by rwa [h2]) (by rwa [h4]) (fun p h => by
      rw [h3] at h; rw [h2]; exact hp p h)
  | away hs hc hp =>
    exact .away (h1.trans hs) (by rwa [h2]) (fun p h => by rw [h3] at h; rw [h2]; exact hp p h)

theorem Loc.colour_cases (h : Loc w s i j) :
    s.colour i = iv (w.colour i) ∨ s.colour i = fc w i j := by
  cases h with
  | home _ hc _ _ => exact hc
  | mid _ hc _ _ => exact Or.inr hc
  | away _ hc _ => exact Or.inr hc

theorem Loc.done_colour (h : Loc w s i j) (hd : s.done i = true) : s.colour i = fc w i j := by
  cases h with
  | home _ _ h _ => exact (h hd).1
  | mid _ hc _ _ => exact hc
  | away _ hc _ => exact hc

theorem Loc.head (h : Loc w s i j) :
    (s.shape i).head = hm w i ∨ s.shape i = ⟨aw w i j, none⟩ := by
  cases h with
  | home hs _ _ _ => exact Or.inl (by rw [hs])
  | mid hs _ _ _ => exact Or.inl (by rw [hs])
  | away hs _ _ => exact Or.inr hs

theorem seen_some (h : IsPair w) (hij : i ≠ j) {o : LocalOrientation} {x : Node}
    {z : Seen pairAlgo.q} (hz : seenAt s i o x = some z) :
    (s.shape j).head = x ∧ z.colour = s.colour j := by
  unfold seenAt at hz
  split at hz
  · next hx =>
    have e : hx.choose = j := h.only hij hx.choose_spec.1
    have e2 := hx.choose_spec.2
    simp only [Option.some.injEq] at hz
    subst hz
    rw [e] at e2
    exact ⟨e2, congrArg s.colour e⟩
  · cases hz

theorem seen_of (h : IsPair w) (hij : i ≠ j) {o : LocalOrientation} {x : Node}
    (hx : (s.shape j).head = x) : ∃ z, seenAt s i o x = some z ∧ z.colour = s.colour j := by
  have hx' : ∃ k, k ≠ i ∧ (s.shape k).head = x := ⟨j, hij.symm, hx⟩
  have : ∃ z, seenAt s i o x = some z := by
    unfold seenAt; rw [dite_eq_left hx']; exact ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz, (seen_some h hij hz).2⟩

variable (o : Fin w.n → LocalOrientation)

/-- A recolouring means that the other particle has `c0`. -/
theorem rec_sound (h : IsPair w) (hij : i ≠ j) :
    (chosen pairAlgo false o s i).recolour = none ∨
      (chosen pairAlgo false o s i).recolour = some pairAlgo.c0 ∧ s.colour j = pairAlgo.c0 := by
  by_cases hv : SeesColour (cview false s i (o i)) pairAlgo.c0
  · refine Or.inr ⟨ite_eq_left hv, ?_⟩
    rcases hv with ⟨d, z, hz, hc⟩ | ⟨d, e, z, hz, hc⟩
    · exact (seen_some h hij hz).2.symm.trans hc
    · exact (seen_some h hij hz).2.symm.trans hc
  · exact Or.inl (ite_eq_right hv)

/-- A visible `c0` is taken. -/
theorem rec_complete (h : IsPair w) (hij : i ≠ j)
    (hv : (∃ d, (s.shape j).head = (s.shape i).head + dirVec d) ∨
      ∃ d e, (s.shape j).head = (s.shape i).head + dirVec d + dirVec e)
    (hc : s.colour j = pairAlgo.c0) :
    (chosen pairAlgo false o s i).recolour = some pairAlgo.c0 := by
  refine ite_eq_left ?_
  rcases hv with ⟨d, hd⟩ | ⟨d, e, hd⟩
  · obtain ⟨d', rfl⟩ := toGlobal_surj (o i) d
    obtain ⟨z, hz, hz'⟩ := seen_of (o := o i) h hij hd
    exact Or.inl ⟨d', z, hz, hz'.trans hc⟩
  · obtain ⟨d', rfl⟩ := toGlobal_surj (o i) d
    obtain ⟨e', rfl⟩ := toGlobal_surj (o i) e
    obtain ⟨z, hz, hz'⟩ := seen_of (o := o i) h hij hd
    exact Or.inr ⟨d', e', z, hz, hz'.trans hc⟩

theorem look_expanded (he : (s.shape i).tail ≠ none) :
    (chosen pairAlgo false o s i).mv = .stay ∧ (chosen pairAlgo false o s i).halt = false := by
  have hx : (cview false s i (o i)).expanded = true := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp he
    simp [cview, Amp.expanded, hy]
  exact ⟨congrArg (resolveMv (s.shape i) (o i)) (pairRule_expanded hx).1, (pairRule_expanded hx).2⟩

theorem not_expanded (he : (s.shape i).tail = none) :
    (cview false s i (o i)).expanded = false := by
  simp [cview, Amp.expanded, he]

theorem look_alone (h : IsPair w) (hij : i ≠ j) (he : (s.shape i).tail = none)
    (hn : ∀ d, (s.shape j).head ≠ (s.shape i).head + dirVec d) :
    (chosen pairAlgo false o s i).mv = .stay ∧ (chosen pairAlgo false o s i).halt = true := by
  have hx := not_expanded o he
  have hv : ¬ SeesNear (cview false s i (o i)) := by
    rintro ⟨d, z, hz⟩
    exact hn _ (seen_some h hij hz).1
  exact ⟨congrArg (resolveMv (s.shape i) (o i)) (pairRule_alone hx hv).1, (pairRule_alone hx hv).2⟩

theorem look_near (h : IsPair w) (hij : i ≠ j) (he : (s.shape i).tail = none)
    (hi : (s.shape i).head = hm w i) (hj : (s.shape j).head = hm w j) :
    (chosen pairAlgo false o s i).mv = .expand (aw w i j) ∧
      (chosen pairAlgo false o s i).halt = false := by
  have hx := not_expanded o he
  have hv : SeesNear (cview false s i (o i)) := by
    obtain ⟨d, hd⟩ := (h.geo hij).vis
    obtain ⟨d', rfl⟩ := toGlobal_surj (o i) d
    obtain ⟨z, hz, _⟩ := seen_of (s := s) (o := o i) h hij (hj.trans (hd.trans (by rw [← hi])))
    exact ⟨d', z, hz⟩
  constructor
  · obtain ⟨z, hz⟩ := hv.choose_spec
    have hd : (s.shape j).head = (s.shape i).head + dirVec ((o i).toGlobal hv.choose) :=
      (seen_some h hij hz).1
    have hm' : (chosen pairAlgo false o s i).mv =
        .expand ((s.shape i).head + dirVec ((o i).toGlobal (hv.choose + 3))) :=
      congrArg (resolveMv (s.shape i) (o i)) (pairRule_near hx hv).1
    rw [hm', dirVec_toGlobal_three]
    congr 1
    rw [hi, hj] at hd
    rw [hi]; simp only [aw]
    linear_combination hd
  · exact (pairRule_near hx hv).2

theorem col_other (hj : Loc w s j i) (hc : s.colour i = fc w i j)
    {r : Option (Fin pairAlgo.q)} (hr : r = none ∨ r = some pairAlgo.c0 ∧ s.colour j = pairAlgo.c0) :
    r.getD (s.colour i) = fc w i j := by
  rcases hr with rfl | ⟨rfl, hr⟩
  · exact hc
  · have hh := hj.colour_cases
    rw [hr] at hh
    simp only [Option.getD_some]
    have h01 := pairAlgo.ne
    cases e1 : w.colour i <;> cases e2 : w.colour j <;> simp_all [fc, iv]

theorem col_first (hi : Loc w s i j) (hj : Loc w s j i)
    {r : Option (Fin pairAlgo.q)} (hr : r = none ∨ r = some pairAlgo.c0 ∧ s.colour j = pairAlgo.c0)
    (hr' : s.colour j = pairAlgo.c0 → r = some pairAlgo.c0) :
    r.getD (s.colour i) = fc w i j := by
  have hh := hj.colour_cases
  have hh' := hi.colour_cases
  have h01 := pairAlgo.ne
  rcases hr with rfl | ⟨rfl, hr⟩
  · have hne : s.colour j ≠ pairAlgo.c0 := fun e => by cases hr' e
    simp only [Option.getD_none]
    cases e1 : w.colour i <;> cases e2 : w.colour j <;> simp_all [fc, iv]
  · rw [hr] at hh
    simp only [Option.getD_some]
    cases e1 : w.colour i <;> cases e2 : w.colour j <;> simp_all [fc, iv]

/-- A Look keeps the invariant of the looking particle. -/
theorem look_loc (h : IsPair w) (hij : i ≠ j) (hi : Loc w s i j) (hj : Loc w s j i) :
    Loc w ⟨s.shape, s.colour, Function.update s.pending i (some (chosen pairAlgo false o s i)),
      s.done⟩ i j := by
  have g := h.geo hij
  have hr := rec_sound (s := s) o h hij
  have hi' := hi
  cases hi with
  | home hs hc hd hp =>
    refine .home hs hc hd fun p hp' => ?_
    simp only [Function.update_self, Option.some.injEq] at hp'
    subst hp'
    have ht : (s.shape i).tail = none := by rw [hs]
    have hh : (s.shape i).head = hm w i := by rw [hs]
    rcases hj.head with e | e
    · refine ⟨col_first hi' hj hr (rec_complete o h hij (Or.inl ?_)), Or.inl ?_⟩
      · rw [e, hh]; exact g.vis
      · obtain ⟨m1, m2⟩ := look_near o h hij ht hh e
        refine ⟨m1, m2, ?_⟩
        by_contra hdn
        have := (hd (by simpa using hdn)).2
        rw [this] at e
        exact (h.geo hij.symm).ha e
    · refine ⟨col_first hi' hj hr (rec_complete o h hij (Or.inr ?_)), Or.inr ?_⟩
      · rw [e, hh]; exact g.vis2
      · obtain ⟨m1, m2⟩ := look_alone o h hij ht (by rw [e, hh]; exact g.nha)
        exact ⟨m1, m2, e⟩
  | mid hs hc hd hp =>
    refine .mid hs hc hd fun p hp' => ?_
    simp only [Function.update_self, Option.some.injEq] at hp'
    subst hp'
    exact ⟨col_other hj hc hr, look_expanded o (by rw [hs]; simp)⟩
  | away hs hc hp =>
    refine .away hs hc fun p hp' => ?_
    simp only [Function.update_self, Option.some.injEq] at hp'
    subst hp'
    refine ⟨col_other hj hc hr, look_alone o h hij (by rw [hs]) ?_⟩
    rw [hs]
    rcases hj.head with e | e
    · rw [e]; exact g.nah
    · rw [e]; exact g.naa

/-- How far `i` is on its way. -/
def rk (w : MatterInstance) (i j : Fin w.n) (x : Amp) : ℕ :=
  if x = ⟨hm w i, none⟩ then 0 else if x = ⟨aw w i j, none⟩ then 2 else 1

theorem rk_le (x : Amp) : rk w i j x ≤ 2 := by unfold rk; split_ifs <;> omega

/-- The state after `i` carries out `p` and reaches the shape `x`. -/
abbrev mvd (s : CState (Fin w.n) pairAlgo.q) (i : Fin w.n) (p : Act pairAlgo.q Node) (x : Amp) :
    CState (Fin w.n) pairAlgo.q :=
  ⟨Function.update s.shape i x, Function.update s.colour i (p.recolour.getD (s.colour i)),
    Function.update s.pending i none, Function.update s.done i (s.done i || p.halt)⟩

/-- A Move: the moving particle keeps its invariant and makes progress. -/
theorem move_loc (h : IsPair w) (hij : i ≠ j) (hi : Loc w s i j) (hj : Loc w s j i)
    {p : Act pairAlgo.q Node} (hp0 : s.pending i = some p) :
    ∃ x, nextShape s.shape i p.mv = some x ∧ (s.done i = true → x = s.shape i) ∧
      (s.shape i = ⟨aw w i j, none⟩ → x = ⟨aw w i j, none⟩) ∧ Loc w (mvd s i p x) i j ∧
      rk w i j (s.shape i) ≤ rk w i j x ∧
      ((s.done i || p.halt) = true ∨ rk w i j (s.shape i) < rk w i j x) := by
  have g := h.geo hij
  have pn : ∀ p', (mvd s i p (s.shape i)).pending i = some p' → False := by simp
  cases hi with
  | home hs hc hd hp =>
    obtain ⟨c1, ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩⟩ := hp p hp0
    · have r0 : rk w i j (s.shape i) = 0 := by rw [hs]; simp [rk]
      have r1 : rk w i j ⟨hm w i, some (aw w i j)⟩ = 1 := by simp [rk]
      refine ⟨⟨hm w i, some (aw w i j)⟩, ?_, by simp [m3], ?_, ?_, by omega, Or.inr (by omega)⟩
      · have hadj : lattice.Adj (hm w i) (aw w i j) := g.adj
        have hed : ¬ edgeOccupied s.shape (hm w i) (aw w i j) := by
          rintro ⟨k, hk⟩
          by_cases e : k = i
          · subst e; rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩ <;> rw [hs] at hk <;> cases hk
          · have := h.only hij e
            subst this
            rcases hj.head with e | e
            · rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
              · exact g.hh (e.symm.trans hk)
              · exact g.haj (hk.symm.trans e)
            · rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩ <;> rw [e] at hk <;> cases hk
        rw [m1]
        simp [nextShape, hs, hadj, hed]
      · intro e
        rw [hs] at e
        exact absurd (congrArg Amp.head e).symm g.ha
      · exact .mid (by simp) (by simpa using c1) (by simp [m2, m3]) (by simp)
    · refine ⟨s.shape i, by rw [m1]; simp [nextShape, hs], fun _ => rfl, id, ?_, le_rfl,
        Or.inl (by simp [m2])⟩
      refine .home (by simp [hs]) (Or.inr (by simpa using c1)) (fun _ => ⟨by simpa using c1, ?_⟩)
        (by simp)
      simpa [Function.update_of_ne hij.symm] using m3
  | mid hs hc hd hp =>
    obtain ⟨c1, m1, m2⟩ := hp p hp0
    have r0 : rk w i j (s.shape i) = 1 := by rw [hs]; simp [rk]
    have r1 : rk w i j ⟨aw w i j, none⟩ = 2 := by simp [rk, g.ha]
    refine ⟨⟨aw w i j, none⟩, ?_, by simp [hd], fun _ => rfl, ?_, by omega, Or.inr (by omega)⟩
    · have hoc : ¬ occupiedAt s.shape (aw w i j) := by
        rintro ⟨k, hk⟩
        by_cases e : k = i
        · subst e; rw [hs] at hk; exact g.ha hk.symm
        · have := h.only hij e
          subst this
          rcases hj.head with e | e
          · exact g.haj (hk.symm.trans e)
          · rw [e] at hk; exact g.haa hk.symm
      rw [m1]
      simp [nextShape, hs, hoc]
    · exact .away (by simp) (by simpa using c1) (by simp)
  | away hs hc hp =>
    obtain ⟨c1, m1, m2⟩ := hp p hp0
    refine ⟨s.shape i, by rw [m1]; simp [nextShape, hs], fun _ => rfl, id, ?_, le_rfl,
      Or.inl (by simp [m2])⟩
    exact .away (by simp [hs]) (by simpa using c1) (by simp)

/-- The invariant of the pair. -/
def PInv (w : MatterInstance) (s : CState (Fin w.n) pairAlgo.q) : Prop :=
  ∀ i j, i ≠ j → Loc w s i j

/-- One event keeps the invariant, changes no declared particle, and every Move is progress. -/
theorem pair_step (h : IsPair w) (hI : PInv w s) (e : Event (Fin w.n)) :
    PInv w (s.step pairAlgo false o e) ∧ ∀ i j, i ≠ j →
      (s.done i = true → (s.step pairAlgo false o e).shape i = s.shape i ∧
        (s.step pairAlgo false o e).colour i = s.colour i) ∧
      rk w i j (s.shape i) ≤ rk w i j ((s.step pairAlgo false o e).shape i) ∧
      (e = .move i → s.pending i ≠ none → (s.step pairAlgo false o e).done i = true ∨
        rk w i j (s.shape i) < rk w i j ((s.step pairAlgo false o e).shape i)) := by
  cases e with
  | idle => exact ⟨hI, fun i j _ => ⟨fun _ => ⟨rfl, rfl⟩, le_rfl, fun h => by cases h⟩⟩
  | look k =>
    by_cases hk : s.pending k = none
    · have e : s.step pairAlgo false o (.look k) = ⟨s.shape, s.colour,
        Function.update s.pending k (some (chosen pairAlgo false o s k)), s.done⟩ := by
        simp [CState.step, hk]
      rw [e]
      refine ⟨fun i j hij => ?_, fun i j _ => ⟨fun _ => ⟨rfl, rfl⟩, le_rfl, fun h => by cases h⟩⟩
      by_cases hik : i = k
      · subst hik; exact look_loc o h hij (hI _ _ hij) (hI _ _ hij.symm)
      · exact (hI i j hij).congr rfl rfl (by simp [Function.update_of_ne hik]) rfl id
    · have e : s.step pairAlgo false o (.look k) = s := by simp [CState.step, hk]
      rw [e]
      exact ⟨hI, fun i j _ => ⟨fun _ => ⟨rfl, rfl⟩, le_rfl, fun h => by cases h⟩⟩
  | move k =>
    cases hk : s.pending k with
    | none =>
      have e : s.step pairAlgo false o (.move k) = s := by simp [CState.step, hk]
      rw [e]
      refine ⟨hI, fun i j _ => ⟨fun _ => ⟨rfl, rfl⟩, le_rfl, fun h h' => ?_⟩⟩
      cases h; exact absurd hk h'
    | some p =>
      obtain ⟨l, hkl⟩ := h.other k
      obtain ⟨x, h1, h2, h3, h4, h5, h6⟩ := move_loc h hkl (hI _ _ hkl) (hI _ _ hkl.symm) hk
      have e : s.step pairAlgo false o (.move k) = mvd s k p x := by
        simp only [CState.step, hk, h1]
      rw [e]
      refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
      · by_cases hik : i = k
        · subst hik
          rw [h.only hkl hij.symm]; exact h4
        · have hil := h.only hkl hik
          subst hil
          have hjk := h.only hkl.symm hij.symm
          subst hjk
          refine (hI i j hij).congr ?_ ?_ ?_ ?_ ?_
          · simp [Function.update_of_ne hik]
          · simp [Function.update_of_ne hik]
          · simp [Function.update_of_ne hik]
          · simp [Function.update_of_ne hik]
          · intro e; simpa using h3 e
      · by_cases hik : i = k
        · subst hik
          have := h.only hkl hij.symm
          subst this
          refine ⟨fun hd => ⟨by simpa using h2 hd, ?_⟩, by simpa using h5, fun _ _ => by simpa using h6⟩
          rw [(hI i j hij).done_colour hd]
          exact h4.done_colour (by simp [hd])
        · refine ⟨fun _ => ⟨by simp [Function.update_of_ne hik], by simp [Function.update_of_ne hik]⟩,
            by simp [Function.update_of_ne hik], fun h => ?_⟩
          cases h; exact absurd rfl hik

theorem pair_inv (h : IsPair w) (r : Silbot.Run (Fin w.n)) (t : ℕ) :
    PInv w (crun pairAlgo false w r t) := by
  induction t with
  | zero =>
    intro i j _
    exact .home (h.contr i) (Or.inl rfl) (fun h => by cases h) (fun p h => by cases h)
  | succ t ih => exact (pair_step r.orient h ih (r.ev t)).1

/-- **Two colours suffice for two particles.**  The pair algorithm solves every admitted instance of
two particles, under every admitted run and in all frames. -/
theorem pairAlgo_solves (hw : CAdmits w) (hn : w.n = 2) : CSolves binaryKind pairAlgo w := by
  have h := isPair_of_admits hw hn
  have hpos : 0 < w.n := by omega
  refine ⟨⟨atomicRun fun j => ⟨j % w.n, Nat.mod_lt _ hpos⟩, atomicRun_adm _ _ w _ trivial ?_⟩, ?_⟩
  · intro i t
    refine ⟨w.n * t + i.val, ?_, Fin.ext ?_⟩
    · have := Nat.le_mul_of_pos_left t hpos
      omega
    · change (w.n * t + i.val) % w.n = i.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  intro r hr
  change QuietAfter (crun pairAlgo false w r) ∧
    ∃ t, DecidedAt binaryKind pairAlgo w (crun pairAlgo false w r t)
  have hI := pair_inv h r
  have hS := fun t => (pair_step r.orient h (hI t) (r.ev t)).2
  have hq : ∀ t i, (crun pairAlgo false w r t).done i = true → ∀ u ≥ t,
      (crun pairAlgo false w r u).shape i = (crun pairAlgo false w r t).shape i ∧
      (crun pairAlgo false w r u).colour i = (crun pairAlgo false w r t).colour i := by
    intro t i hd u hu
    obtain ⟨j, hij⟩ := h.other i
    induction u, hu using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ u hu ih =>
      have := (hS u i j hij).1 (done_mono pairAlgo false w r i hu hd)
      exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
  constructor
  · rintro t i hd j (rfl | ⟨hij, hadj⟩) u hu
    · exact hq t j hd u hu
    · exfalso
      obtain ⟨d, hadj⟩ := hadj
      have g := h.geo hij
      have hj := (hI t j i hij.symm).head
      cases hI t i j hij with
      | home hs _ hd' _ =>
        rw [hs, (hd' hd).2] at hadj
        exact g.nha d hadj
      | mid _ _ hd' _ => rw [hd] at hd'; cases hd'
      | away hs _ _ =>
        rw [hs] at hadj
        rcases hj with e | e
        · rw [e] at hadj; exact g.nah d hadj
        · rw [e] at hadj; exact g.naa d hadj
  · have hmono : ∀ i j, i ≠ j → ∀ t, ∀ u ≥ t, rk w i j ((crun pairAlgo false w r t).shape i) ≤
        rk w i j ((crun pairAlgo false w r u).shape i) := by
      intro i j hij t u hu
      induction u, hu using Nat.le_induction with
      | base => exact le_rfl
      | succ u _ ih => exact ih.trans (hS u i j hij).2.1
    have hprog : ∀ i j, i ≠ j → ∀ m, ∃ t, (crun pairAlgo false w r t).done i = true ∨
        m ≤ rk w i j ((crun pairAlgo false w r t).shape i) := by
      intro i j hij m
      induction m with
      | zero => exact ⟨0, Or.inr (Nat.zero_le _)⟩
      | succ m ih =>
        obtain ⟨t, ht | ht⟩ := ih
        · exact ⟨t, Or.inl ht⟩
        · obtain ⟨u, hu, hev⟩ := (hr.2.1 i t).2
          refine ⟨u + 1, ((hS u i j hij).2.2 hev ((hr.2.2 u i).2 hev)).imp id fun hlt => ?_⟩
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ht.trans (hmono i j hij t u hu)) hlt)
    have hdone : ∀ i, ∃ t, (crun pairAlgo false w r t).done i = true := by
      intro i
      obtain ⟨j, hij⟩ := h.other i
      obtain ⟨t, ht | ht⟩ := hprog i j hij 3
      · exact ⟨t, ht⟩
      · have := rk_le (w := w) (i := i) (j := j) ((crun pairAlgo false w r t).shape i)
        omega
    choose f hf using hdone
    have hT : ∀ i, (crun pairAlgo false w r (Finset.univ.sup f)).done i = true := fun i =>
      done_mono pairAlgo false w r i (Finset.le_sup (f := f) (Finset.mem_univ i)) (hf i)
    let a0 : Fin w.n := ⟨0, hpos⟩
    obtain ⟨b0, hab⟩ := h.other a0
    refine ⟨Finset.univ.sup f, fun i => ⟨hT i, ?_⟩, fc w a0 b0, fun i => ?_, ?_⟩
    · obtain ⟨j, hij⟩ := h.other i
      cases hI (Finset.univ.sup f) i j hij with
      | home hs _ _ _ => exact congrArg Amp.tail hs
      | mid _ _ hd' _ => have := hT i; rw [hd'] at this; cases this
      | away hs _ _ => exact congrArg Amp.tail hs
    · by_cases e : i = a0
      · subst e; exact (hI _ _ _ hab).done_colour (hT _)
      · have := h.only hab e
        subst this
        rw [fc_comm]; exact (hI _ _ _ hab.symm).done_colour (hT _)
    · have d0 : pairAlgo.dec pairAlgo.c0 = .zero := rfl
      have d1 : pairAlgo.dec pairAlgo.c1 = .one := rfl
      change binaryOk w _
      refine ⟨?_, fun hc => ?_, fun hc => ?_⟩
      · unfold fc iv; split
        · rw [d1]; simp
        · rw [d0]; simp
      · simp [fc, iv, hc, d0]
      · simp [fc, iv, hc, d1]

end Pair

end BinaryColours

open BinaryColours in
/-- **Claim 8 and Corollary 9 (p. 10), CONDITIONAL.**  An algorithm that solves every admitted
instance of two particles, and every decided configuration of which is again an initial one
(`EndsInitial`), has at least four colours, `c0` and `c1` included.  The source states no such
condition; `pair_condition_needed` shows that on two particles it cannot be dropped. -/
theorem four_colours_of_endsInitial (hs : ∀ w, CAdmits w → w.n = 2 → CSolves binaryKind a w)
    (he : ∀ w, CAdmits w → w.n = 2 → EndsInitial binaryKind a w) : 4 ≤ a.q := by
  obtain ⟨sh, f, g1, g2, g3⟩ := unanimous_final hs he false
  obtain ⟨sh', f', g1', g2', g3'⟩ := unanimous_final hs he true
  have n := final_colour_new hs g1 g2 g3
  have n' := final_colour_new hs g1' g2' g3'
  have hff : f ≠ f' := by rintro rfl; exact V_ne false (g3.symm.trans g3')
  have hcard : ({a.c0, a.c1, f, f'} : Finset (Fin a.q)).card = 4 := by
    have h1 : f ≠ a.c0 := n false
    have h2 : f ≠ a.c1 := n true
    have h3 : f' ≠ a.c0 := n' false
    have h4 : f' ≠ a.c1 := n' true
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hff]
    · simp [h2.symm, h4.symm]
    · simp [a.ne, h1.symm, h3.symm]
  have := Finset.card_le_univ ({a.c0, a.c1, f, f'} : Finset (Fin a.q))
  rwa [hcard, Fintype.card_fin] at this

open BinaryColours in
/-- **The condition is needed on two particles.**  Two colours solve every admitted instance of two
particles, so `four_colours_of_endsInitial` is false without `EndsInitial`.  This says nothing about
three colours for all sizes. -/
theorem pair_condition_needed :
    ∃ a : Algo, a.q = 2 ∧ ∀ w, CAdmits w → w.n = 2 → CSolves binaryKind a w :=
  ⟨pairAlgo, rfl, fun _ hw hn => pairAlgo_solves hw hn⟩

end

end MobilityMatters.Survey.ConsensusAmoebots
