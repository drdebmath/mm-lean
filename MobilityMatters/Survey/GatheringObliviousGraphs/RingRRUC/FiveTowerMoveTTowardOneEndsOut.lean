module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TwoAdjacent

@[expose] public section

/-!
# Five-ring round-robin adversary: three-consecutive ends can step outward, distance-two toward

| source | Lean name | status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, case lemma | `fiveTower_moveT_towardOneEndsOut` | PROVED |

Proof (hub task 1535).  Write `A` for the robots on `0`, `B*` for one robot on `1`, `B'` for the
other robots on `1` and `C` for the robot on `3`.  The round-robin order is `B', C, B*, A`
(classes `0, 1, 2, 3`, sorted by `Tuple.sort`), one fixed permutation for the whole execution.
With `n` the number of activations a robot has had so far (`ta_flips`), its node is
`eo_node class n`: a `B'` stands on `1 - n`, an `A` on `-n`, `C` on `3` and then on `-n`, `B*` on
`1` and then on `3 - n`.  In round `t` of epoch `e = t / k` the supports are (`eo_O`):

* epoch `0`: `{0, 1, 3}` while `B'` and then `C` move (`h1`, then `h3` sends `C` to `4`),
  `{4, 0, 1}` when `B*` moves out to `2` (`he`), `{4, 0, 2}` during the `A` block (`h2`);
* epoch `e ≥ 1`, with the tower on `x = -e`: `{x + 1, x, x + 3}` during the `B'` block (`h2`),
  `{x, x - 2}` when `C` moves toward `B*` (`hd`), `{x, x - 1, x - 2}` when `B*` moves outward
  (`he`), `{x, x - 1, x + 2}` during the `A` block (`h1`/`h2`, here `h2`).

`C` and `B*` never share a node, so no round is gathered.  Neither the centre rule nor the
adjacent two-node rule is read.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views -/

/-- The view `{0, 2, 3}`. -/
def eo_V023 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0
/-- The view `{0, 1, 3}`. -/
def eo_V013 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0
/-- The view `{0, 2, 4}`. -/
def eo_V024 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0
/-- The view `{0, 2}`. -/
def eo_V02 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 2 then 1 else 0
/-- The view `{0, 1, 2}`. -/
def eo_V012 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0
/-- The view `{0, -1, -2}`. -/
def eo_Vm : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0

/-! ## The explicit run -/

/-- The node reached after the first activation, minus the number of activations. -/
def eo_base (c : ℕ) : ZMod 5 := if c = 0 then 1 else if c = 2 then 3 else 0

/-- The node of a robot of class `c` (`0 = B'`, `1 = C`, `2 = B*`, `3 = A`) after `n`
activations. -/
def eo_node (c n : ℕ) : ZMod 5 :=
  if n = 0 then (if c = 0 then 1 else if c = 1 then 3 else if c = 2 then 1 else 0)
  else eo_base c - (n : ZMod 5)

/-- The node of a robot of class `c` in a round of the first epoch (`e0`) or of the epoch
`x`, `b` telling whether it was already activated in this epoch. -/
def eo_val (e0 : Bool) (c : ℕ) (b : Bool) (x : ZMod 5) : ZMod 5 :=
  if e0 then
    (if c = 0 then (if b then 0 else 1) else if c = 1 then (if b then 4 else 3)
      else if c = 2 then (if b then 2 else 1) else (if b then 4 else 0))
  else eo_base c - x - (if b then 1 else 0)

/-- The support in a round where a robot of class `ca` is activated. -/
def eo_O (e0 : Bool) (ca : ℕ) (x y : ZMod 5) : Bool :=
  if e0 then
    (if ca = 0 then decide (y = 0 ∨ y = 1 ∨ y = 3)
     else if ca = 1 then decide (y = 0 ∨ y = 1 ∨ y = 3)
     else if ca = 2 then decide (y = 0 ∨ y = 1 ∨ y = 4)
     else decide (y = 0 ∨ y = 4 ∨ y = 2))
  else
    (if ca = 0 then decide (y = 1 - x ∨ y = -x ∨ y = 3 - x)
     else if ca = 1 then decide (y = -x ∨ y = 3 - x)
     else if ca = 2 then decide (y = -x ∨ y = -x - 1 ∨ y = 3 - x)
     else decide (y = -x ∨ y = -x - 1 ∨ y = 2 - x))

/-- The adversary's orientation for a robot of class `ca`. -/
def eo_or (alg : RingProgram) (ca : ℕ) (e0 : Bool) : Bool :=
  if ca = 0 then !e0
  else if ca = 1 then (if e0 then decide (alg.move 5 eo_V023 = .fwd) else false)
  else if ca = 2 then (if e0 then !decide (alg.move 5 eo_V012 = .bwd)
    else decide (alg.move 5 eo_V012 = .bwd))
  else true

/-- The positions. -/
def eo_pos {k : ℕ} (κ : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ZMod 5 :=
  eo_node (κ j) (ta_flips k (π.symm j).val t)

/-- For a robot class `c < 4` and a count `e` of activations, the node after `e` activations plus one more activation exactly when `P` holds is `eo_val` with first-epoch flag `decide (e = 0)`, activation flag `decide P`, and epoch parameter `(e : ZMod 5)`. This relates the cumulative activation count used by `eo_node` to the epoch representation used by `eo_val`. -/
theorem eo_node_val (c e : ℕ) (hc : c < 4) (P : Prop) [Decidable P] :
    eo_node c (e + if P then 1 else 0) = eo_val (decide (e = 0)) c (decide P) (e : ZMod 5) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · by_cases hP : P
    · rw [ite_eq_left hP, decide_eq_true hP]
      interval_cases c <;> decide
    · rw [ite_eq_right hP, decide_eq_false hP]
      interval_cases c <;> decide
  · have hne : ¬ e = 0 := by omega
    have hne' : ¬ e + (if P then 1 else 0) = 0 := (Nat.add_pos_left he _).ne'
    unfold eo_node eo_val
    rw [ite_eq_right hne', decide_eq_false hne]
    by_cases hP : P
    · rw [ite_eq_left hP, decide_eq_true hP]; push_cast; simp; ring
    · rw [ite_eq_right hP, decide_eq_false hP]; push_cast; simp

/-- The node after `e + 1` activations of a robot of class `c` is the `eo_val` for a later epoch (`false`) with activation flag `true` and epoch parameter `(e : ZMod 5)`: the robot has already been activated in that epoch. -/
theorem eo_node_succ (c e : ℕ) : eo_node c (e + 1) = eo_val false c true (e : ZMod 5) := by
  unfold eo_node eo_val
  rw [ite_eq_right (by omega)]
  push_cast; simp; ring

/-- The value `eo_val e0 cq b x` of a robot of class `cq` lies in the support `eo_O e0 ca x` for the round in which class `ca` is activated, provided `b` records whether `cq` has already been activated in this epoch: `b = true` when `cq < ca`, `b = false` when `ca < cq`, and `b = false` when `cq = ca` and `ca` is `1` or `2`. -/
theorem eo_S1 : ∀ e0 : Bool, ∀ ca : Fin 4, ∀ cq : Fin 4, ∀ b : Bool, ∀ x : ZMod 5,
    ((cq : ℕ) < ca → b = true) → ((ca : ℕ) < cq → b = false) →
    ((cq : ℕ) = ca → ((ca : ℕ) = 1 ∨ (ca : ℕ) = 2) → b = false) →
    eo_O e0 ca x (eo_val e0 cq b x) = true := by decide

/-- Conversely, every node `y` in the support `eo_O e0 ca x` is one of the pre-activation values in the epoch representation: the value of the activated class `ca` with flag `false`, or, for a distinct class `1`, `2` or `3`, that class's value with activation flag `decide (1 < ca)`, `decide (2 < ca)` or `decide (3 < ca)` respectively. -/
theorem eo_S2 : ∀ e0 : Bool, ∀ ca : Fin 4, ∀ x y : ZMod 5, eo_O e0 ca x y = true →
    y = eo_val e0 ca false x ∨ ((ca : ℕ) ≠ 1 ∧ y = eo_val e0 1 (decide (1 < (ca : ℕ))) x) ∨
      ((ca : ℕ) ≠ 2 ∧ y = eo_val e0 2 (decide (2 < (ca : ℕ))) x) ∨
      ((ca : ℕ) ≠ 3 ∧ y = eo_val e0 3 (decide (3 < (ca : ℕ))) x) := by decide

/-- The value of class `1` (`C`) and the value of class `2` (`B*`) never coincide, for either first-epoch flag `e0`, either activation flag `bC` and `bB`, and any epoch parameter `x`. In particular `C` and `B*` never share a node in this run. -/
theorem eo_CB : ∀ e0 bC bB : Bool, ∀ x : ZMod 5, eo_val e0 1 bC x ≠ eo_val e0 2 bB x := by
  decide

/-- If the occupied nodes of the configuration `c` are exactly the support `eo_O e0 ca x` (the hypothesis `hocc`), then the view from node `p` with orientation `o` is the indicator of that support: a relative position `z` is seen occupied exactly when `eo_O e0 ca x (p + sign o * z) = true`. -/
theorem eo_view {k : ℕ} (c : Fin k → ZMod 5) (e0 : Bool) (ca : ℕ) (x : ZMod 5)
    (hocc : ∀ y, (∃ j, c j = y) ↔ eo_O e0 ca x y = true) (p : ZMod 5) (o : Bool) :
    view .none c p o = fun z => if eo_O e0 ca x (p + sign o * z) = true then 1 else 0 := by
  funext z
  show min (count c (p + sign o * z)) 1 = _
  unfold count
  by_cases hv : eo_O e0 ca x (p + sign o * z) = true
  · rw [ite_eq_left hv]
    obtain ⟨j, hj⟩ := (hocc _).2 hv
    have : 0 < (Finset.univ.filter (fun l => c l = p + sign o * z)).card :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega
  · rw [ite_eq_right hv]
    have : (Finset.univ.filter (fun l => c l = p + sign o * z)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _ hl; exact hv ((hocc _).1 ⟨l, hl⟩)
    omega

/-- One activation: the robot of class `ca` goes to its next node. -/
theorem eo_dest (alg : RingProgram)
    (h3 : alg.move 5 eo_V023 ≠ .stay) (h1 : alg.move 5 eo_V013 = .fwd)
    (h2 : alg.move 5 eo_V024 = .bwd) (hd : alg.move 5 eo_V02 = .fwd)
    (he : alg.move 5 eo_V012 = .bwd ∨ alg.move 5 eo_Vm = .fwd)
    (c : Fin alg.robots → ZMod 5) (e0 : Bool) (ca : ℕ) (hca : ca < 4) (x : ZMod 5)
    (hx : e0 = true → x = 0) (j : Fin alg.robots)
    (hcj : c j = eo_val e0 ca false x)
    (hocc : ∀ y, (∃ q, c q = y) ↔ eo_O e0 ca x y = true) :
    dest .none alg c (eo_or alg ca e0) j = eo_val false ca true x := by
  unfold dest
  rw [hcj, eo_view c e0 ca x hocc]
  cases e0 with
  | true =>
    have hx0 := hx rfl
    subst hx0
    interval_cases ca
    · have ho : eo_or alg 0 true = false := rfl
      rw [ho]
      have hv : (fun z => if eo_O true 0 0 (eo_val true 0 false 0 + sign false * z) = true
          then 1 else 0) = eo_V013 := by funext z; revert z; decide
      rw [hv, h1]; decide
    · rcases hmv : alg.move 5 eo_V023 with _ | _ | _
      · exact absurd hmv h3
      · have ho : eo_or alg 1 true = true := by simp [eo_or, hmv]
        rw [ho]
        have hv : (fun z => if eo_O true 1 0 (eo_val true 1 false 0 + sign true * z) = true
            then 1 else 0) = eo_V023 := by funext z; revert z; decide
        rw [hv, hmv]; decide
      · have ho : eo_or alg 1 true = false := by simp [eo_or, hmv]
        rw [ho]
        have hv : (fun z => if eo_O true 1 0 (eo_val true 1 false 0 + sign false * z) = true
            then 1 else 0) = eo_V023 := by funext z; revert z; decide
        rw [hv, hmv]; decide
    · by_cases hb : alg.move 5 eo_V012 = .bwd
      · have ho : eo_or alg 2 true = false := by simp [eo_or, hb]
        rw [ho]
        have hv : (fun z => if eo_O true 2 0 (eo_val true 2 false 0 + sign false * z) = true
            then 1 else 0) = eo_V012 := by funext z; revert z; decide
        rw [hv, hb]; decide
      · have hf : alg.move 5 eo_Vm = .fwd := he.resolve_left hb
        have ho : eo_or alg 2 true = true := by simp [eo_or, hb]
        rw [ho]
        have hv : (fun z => if eo_O true 2 0 (eo_val true 2 false 0 + sign true * z) = true
            then 1 else 0) = eo_Vm := by funext z; revert z; decide
        rw [hv, hf]; decide
    · have ho : eo_or alg 3 true = true := rfl
      rw [ho]
      have hv : (fun z => if eo_O true 3 0 (eo_val true 3 false 0 + sign true * z) = true
          then 1 else 0) = eo_V024 := by funext z; revert z; decide
      rw [hv, h2]; decide
  | false =>
    interval_cases ca
    · have ho : eo_or alg 0 false = true := rfl
      rw [ho]
      have hv : ∀ x' : ZMod 5, (fun z => if eo_O false 0 x' (eo_val false 0 false x' + sign true * z)
          = true then 1 else 0) = eo_V024 := by intro x'; funext z; revert x' z; decide
      have key : ∀ x' : ZMod 5, eo_val false 0 false x' + sign true * (Move.bwd).delta =
          eo_val false 0 true x' := by decide
      rw [hv x, h2]; exact key x
    · have ho : eo_or alg 1 false = false := rfl
      rw [ho]
      have hv : ∀ x' : ZMod 5, (fun z => if eo_O false 1 x' (eo_val false 1 false x' + sign false * z)
          = true then 1 else 0) = eo_V02 := by intro x'; funext z; revert x' z; decide
      have key : ∀ x' : ZMod 5, eo_val false 1 false x' + sign false * (Move.fwd).delta =
          eo_val false 1 true x' := by decide
      rw [hv x, hd]; exact key x
    · by_cases hb : alg.move 5 eo_V012 = .bwd
      · have ho : eo_or alg 2 false = true := by simp [eo_or, hb]
        rw [ho]
        have hv : ∀ x' : ZMod 5, (fun z => if eo_O false 2 x' (eo_val false 2 false x' +
            sign true * z) = true then 1 else 0) = eo_V012 := by
          intro x'; funext z; revert x' z; decide
        have key : ∀ x' : ZMod 5, eo_val false 2 false x' + sign true * (Move.bwd).delta =
            eo_val false 2 true x' := by decide
        rw [hv x, hb]; exact key x
      · have hf : alg.move 5 eo_Vm = .fwd := he.resolve_left hb
        have ho : eo_or alg 2 false = false := by simp [eo_or, hb]
        rw [ho]
        have hv : ∀ x' : ZMod 5, (fun z => if eo_O false 2 x' (eo_val false 2 false x' +
            sign false * z) = true then 1 else 0) = eo_Vm := by
          intro x'; funext z; revert x' z; decide
        have key : ∀ x' : ZMod 5, eo_val false 2 false x' + sign false * (Move.fwd).delta =
            eo_val false 2 true x' := by decide
        rw [hv x, hf]; exact key x
    · have ho : eo_or alg 3 false = true := rfl
      rw [ho]
      have hv : ∀ x' : ZMod 5, (fun z => if eo_O false 3 x' (eo_val false 3 false x' + sign true * z)
          = true then 1 else 0) = eo_V024 := by intro x'; funext z; revert x' z; decide
      have key : ∀ x' : ZMod 5, eo_val false 3 false x' + sign true * (Move.bwd).delta =
          eo_val false 3 true x' := by decide
      rw [hv x, h2]; exact key x

/-! ## The main lemma -/

/-- On a five-node ring with no multiplicity detection (`hm`), a sequential scheduler (`hs`) and round-robin order (`ho`), starting with robots only on nodes `0`, `1` and `3`, at least two robots on `0`, at least one robot on `1` and at least one robot on `3` (`hn`), and with the unique robot on `3` (`hc`), there is an execution that never gathers, provided the program `alg` moves as specified on the views in the hypotheses: `h3` says the move on the view with occupied nodes `0`, `2` and `3` is not `.stay`, `h1` gives `.fwd` on `0`, `1` and `3`, `h2` gives `.bwd` on `0`, `2` and `4`, `hd` gives `.fwd` on `0` and `2`, and `he` gives `.bwd` on `0`, `1` and `2` or `.fwd` on `0`, `-1` and `-2`. -/
theorem fiveTower_moveT_towardOneEndsOut (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hd : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (he : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn3, st⟩
  dsimp only at h5 hn h3 h1 h2 hc hd he ⊢
  subst h5
  set s : Fin alg.robots → ZMod 5 := st alg.robots with hsdef
  obtain ⟨hsall, ⟨iA, iA', hiA, hA, hA'⟩, ⟨jB, hB⟩, ⟨jC, hC⟩⟩ := hn
  have h3' : alg.move 5 eo_V023 ≠ .stay := h3
  have h1' : alg.move 5 eo_V013 = .fwd := h1
  have h2' : alg.move 5 eo_V024 = .bwd := h2
  have hd' : alg.move 5 eo_V02 = .fwd := hd
  have he' : alg.move 5 eo_V012 = .bwd ∨ alg.move 5 eo_Vm = .fwd := he
  have hk0 : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) iA.isLt
  have hk1 : 1 < alg.robots := by
    have := iA.isLt; have := iA'.isLt
    have : iA.val ≠ iA'.val := fun h => hiA (Fin.ext h)
    omega
  classical
  -- the classes `B' = 0`, `C = 1`, `B* = 2`, `A = 3`
  let κ : Fin alg.robots → ℕ := fun j =>
    if s j = 1 ∧ j ≠ jB then 0 else if s j = 3 then 1 else if j = jB then 2 else 3
  have hκ4 : ∀ j, κ j < 4 := fun j => by
    simp only [κ]; split_ifs <;> omega
  have hκ1 : ∀ j, κ j = 1 → j = jC := fun j h => by
    simp only [κ] at h
    split_ifs at h with ha hb <;> first | omega | exact hc _ _ hb hC
  have hκ2 : ∀ j, κ j = 2 → j = jB := fun j h => by
    simp only [κ] at h
    split_ifs at h <;> omega
  have h31 : ¬ (3 : ZMod 5) = 1 := by decide
  have h01 : ¬ (0 : ZMod 5) = 1 := by decide
  have h03 : ¬ (0 : ZMod 5) = 3 := by decide
  have h13 : ¬ (1 : ZMod 5) = 3 := by decide
  have hκC : κ jC = 1 := by
    simp only [κ]
    rw [ite_eq_right (fun h => h31 (hC ▸ h.1)), ite_eq_left hC]
  have hκB : κ jB = 2 := by
    simp [κ, hB, h13]
  have hκA : κ iA = 3 := by
    simp only [κ]
    rw [ite_eq_right (fun h => h01 (hA ▸ h.1)), ite_eq_right (fun h => h03 (hA ▸ h)),
      ite_eq_right (fun h' : iA = jB => by rw [h', hB] at hA; exact h01 hA.symm)]
  have hstart : ∀ j, eo_node (κ j) 0 = s j := by
    intro j
    rcases hsall j with h | h | h
    · have : κ j = 3 := by
        simp only [κ]
        rw [ite_eq_right (fun h' => h01 (h ▸ h'.1)), ite_eq_right (fun h' => h03 (h ▸ h')),
          ite_eq_right (fun h' : j = jB => by rw [h', hB] at h; exact h01 h.symm)]
      rw [this, h]; rfl
    · by_cases hj : j = jB
      · rw [hj, hκB, ← hj, h]; rfl
      · have : κ j = 0 := by simp only [κ]; rw [ite_eq_left ⟨h, hj⟩]
        rw [this, h]; rfl
    · have : κ j = 1 := by
        simp only [κ]; rw [ite_eq_right (fun h' => h31 (h ▸ h'.1)), ite_eq_left h]
      rw [this, h]; rfl
  -- the order `B', C, B*, A`
  let π := Tuple.sort κ
  have hmono : Monotone (κ ∘ π) := Tuple.monotone_sort κ
  have hb : ∀ q (p : Fin alg.robots), κ q ≠ κ (π p) →
      decide ((π.symm q).val < p.val) = decide (κ q < κ (π p)) := by
    intro q p hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hl : (π.symm q).val < p.val := by
        by_contra hge
        have := hmono (show p ≤ π.symm q from Fin.le_def.mpr (by omega))
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        omega
      rw [decide_eq_true hl, decide_eq_true hlt]
    · have hl : ¬ (π.symm q).val < p.val := by
        intro hl
        have := hmono (show π.symm q ≤ p from Fin.le_def.mpr (by omega))
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        omega
      rw [decide_eq_false hl, decide_eq_false (by omega)]
  have hpos : ∀ t q, eo_pos κ π t q = eo_val (decide (t / alg.robots = 0)) (κ q)
      (decide ((π.symm q).val < t % alg.robots)) ((t / alg.robots : ℕ) : ZMod 5) :=
    fun t q => eo_node_val (κ q) (t / alg.robots) (hκ4 q) _
  have hsym : ∀ t, (π.symm (ta_act alg.robots hk0 π t)).val = t % alg.robots := by
    intro t; unfold ta_act; simp
  -- the supports
  have hocc : ∀ t y, (∃ q, eo_pos κ π t q = y) ↔
      eo_O (decide (t / alg.robots = 0)) (κ (ta_act alg.robots hk0 π t))
        ((t / alg.robots : ℕ) : ZMod 5) y = true := by
    intro t y
    have hbt : ∀ q, κ q ≠ κ (ta_act alg.robots hk0 π t) →
        decide ((π.symm q).val < t % alg.robots) = decide (κ q < κ (ta_act alg.robots hk0 π t)) :=
      fun q hq => hb q ⟨t % alg.robots, Nat.mod_lt _ hk0⟩ hq
    constructor
    · rintro ⟨q, rfl⟩
      rw [hpos]
      refine eo_S1 _ ⟨_, hκ4 (ta_act alg.robots hk0 π t)⟩ ⟨κ q, hκ4 q⟩ _ _ ?_ ?_ ?_
      · intro hlt
        have hlt' : κ q < κ (ta_act alg.robots hk0 π t) := hlt
        rw [hbt q (Nat.ne_of_lt hlt')]; exact decide_eq_true hlt'
      · intro hgt
        have hgt' : κ (ta_act alg.robots hk0 π t) < κ q := hgt
        rw [hbt q (Nat.ne_of_gt hgt')]; exact decide_eq_false (by omega)
      · intro heq h12
        have heq' : κ q = κ (ta_act alg.robots hk0 π t) := heq
        have h12' : κ (ta_act alg.robots hk0 π t) = 1 ∨ κ (ta_act alg.robots hk0 π t) = 2 := h12
        have hqa : q = ta_act alg.robots hk0 π t := by
          rcases h12' with h | h
          · rw [hκ1 q (heq'.trans h), hκ1 _ h]
          · rw [hκ2 q (heq'.trans h), hκ2 _ h]
        rw [hqa, hsym]; exact decide_eq_false (lt_irrefl _)
    · intro hy
      rcases eo_S2 _ ⟨_, hκ4 (ta_act alg.robots hk0 π t)⟩ _ _ hy with
        h | ⟨h1, h⟩ | ⟨h2, h⟩ | ⟨h3, h⟩ <;> dsimp only at h
      · refine ⟨ta_act alg.robots hk0 π t, ?_⟩
        rw [hpos, hsym, h, decide_eq_false (lt_irrefl _)]
      · dsimp only at h1
        refine ⟨jC, ?_⟩
        rw [hpos, hbt jC (by rw [hκC]; exact fun e => h1 e.symm), hκC, h]
      · dsimp only at h2
        refine ⟨jB, ?_⟩
        rw [hpos, hbt jB (by rw [hκB]; exact fun e => h2 e.symm), hκB, h]
      · dsimp only at h3
        refine ⟨iA, ?_⟩
        rw [hpos, hbt iA (by rw [hκA]; exact fun e => h3 e.symm), hκA, h]
  -- one activation
  have hstep : ∀ t, eo_pos κ π (t + 1) (ta_act alg.robots hk0 π t) =
      dest .none alg (eo_pos κ π t)
        (eo_or alg (κ (ta_act alg.robots hk0 π t)) (decide (t / alg.robots = 0)))
        (ta_act alg.robots hk0 π t) := by
    intro t
    have hx : decide (t / alg.robots = 0) = true → ((t / alg.robots : ℕ) : ZMod 5) = 0 := by
      intro h; rw [of_decide_eq_true h, Nat.cast_zero]
    have hcj : eo_pos κ π t (ta_act alg.robots hk0 π t) =
        eo_val (decide (t / alg.robots = 0)) (κ (ta_act alg.robots hk0 π t)) false
          ((t / alg.robots : ℕ) : ZMod 5) := by
      rw [hpos, hsym, decide_eq_false (lt_irrefl _)]
    rw [eo_dest alg h3' h1' h2' hd' he' (eo_pos κ π t) _ _ (hκ4 _) _ hx _ hcj (hocc t)]
    unfold eo_pos
    rw [hsym, ta_flips_self _ _ hk1]
    have : ta_flips alg.robots (t % alg.robots) t = t / alg.robots := by
      unfold ta_flips; simp
    rw [this, eo_node_succ]
  have hng : ∀ t, ¬ Gathered (eo_pos κ π t) := by
    intro t hg
    have e := hg jC jB
    rw [hpos, hpos, hκC, hκB] at e
    exact eo_CB _ _ _ _ e
  refine ⟨{ pos := eo_pos κ π
            active := fun t => {ta_act alg.robots hk0 π t}
            orient := fun t j => eo_or alg (κ j) (decide (t / alg.robots = 0))
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := ?_ }, not_gathers_of_forall hng⟩
  · funext j
    show eo_node (κ j) (ta_flips alg.robots (π.symm j).val 0) = s j
    have : ta_flips alg.robots (π.symm j).val 0 = 0 := by unfold ta_flips; simp
    rw [this, hstart]
  · intro t j hj
    have hj' : j = ta_act alg.robots hk0 π t := hj
    subst hj'
    rw [hm]
    exact hstep t
  · intro t j hj
    have hj' : j ≠ ta_act alg.robots hk0 π t := hj
    unfold eo_pos
    rw [ta_flips_other _ _ _ hk1 (π.symm j).isLt
      (fun h => hj' ((Equiv.symm_apply_eq π).mp (Fin.ext h)))]
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨ta_act alg.robots hk0 π t, rfl⟩, fun r t => ?_⟩, ⟨π, fun t r hr => ?_⟩⟩
    · refine ⟨alg.robots * t + (π.symm r).val,
        le_trans (Nat.le_mul_of_pos_left t hk0) (Nat.le_add_right _ _), ?_⟩
      show r = ta_act alg.robots hk0 π _
      unfold ta_act
      refine (Equiv.symm_apply_eq π).mp (Fin.ext ?_)
      show (π.symm r).val = (alg.robots * t + (π.symm r).val) % alg.robots
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (π.symm r).isLt]
    · show ({ta_act alg.robots hk0 π t} : Set (Fin alg.robots)) = {π r}
      unfold ta_act
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk0⟩ : Fin alg.robots) = r from Fin.ext hr]

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
