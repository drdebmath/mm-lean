module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutFrameInjective
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre moves onto an endpoint, the distance-2 pair moves to a midpoint, the pair view {0, e_b} leaves the square

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1483
(`path3_bad_endOut_high_cOnto_dMid`, `HypercubeUPath3EndOutHighCOntoDMid.lean`), split by the
answer `B` of the rule at the pair view `{0, e_b}` (robot at `y`, frame `1`, occupied `y`,
`flipR y b`); `B = none` and `B = some a` are proved there.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, centre onto an endpoint, distance-2 pair to a midpoint, pair view `{0, e_b}` leaves the square | `path3_bad_endOut_high_cOnto_dMid_bOut` | PROVED (a case of the parent `path3_bad_endOut_high_cOnto_dMid`: no rule with these answers gathers every placement of the `P₃` occupancy) |

**Proof.**  Write `x = flipR y a`, `z = flipR y b`.  Three robots start on `y, x, z` and are
activated in this order.  The centre robot joins `z` (answer `C`), the robot on `x` sees the
distance-2 pair `x, z` and moves to the midpoint `y` (answer `D`, the adversary picks the
midpoint), and the robot on `z` sees the pair view `{0, e_b}` and leaves along `g ∉ {a, b}`
(answer `B`).  The placement `z, y, flipR z g` is the start moved by a cube automorphism, so the
epoch repeats for ever (`bout_repeat`) and the robots are never gathered.  The helpers `bout_*`
are local copies of the word, frame and view lemmas of the sibling files.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOntoDMidBOut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- Cancelling a common `xor` with `p` on the left: `xor p x = xor p y` holds exactly when the right-hand bits `x` and `y` are equal. -/
private theorem bout_xor_cancel (p x y : Bool) :
    xor p x = xor p y ↔ x = y := by
  cases p <;> cases x <;> cases y <;> decide

/-- Flipping coordinate `a` twice returns the original word `p`: `flipR` toggles only coordinate `a`, and toggling it twice restores every coordinate. -/
private theorem bout_flip_twice {d : ℕ} (p : Fin d → Bool) (a : Fin d) :
    flipR (flipR p a) a = p := by
  funext i
  change xor (xor (p i) (decide (i = a))) (decide (i = a)) = p i
  cases p i <;> cases decide (i = a) <;> rfl

/-- Flipping coordinate `a` and then `b` gives the same word as flipping `b` and then `a`, for every word `p` and all coordinates `a b`. -/
private theorem bout_flip_comm {d : ℕ} (p : Fin d → Bool) (a b : Fin d) :
    flipR (flipR p a) b = flipR (flipR p b) a := by
  funext i
  change xor (xor (p i) (decide (i = a))) (decide (i = b)) =
    xor (xor (p i) (decide (i = b))) (decide (i = a))
  cases p i <;> cases decide (i = a) <;> cases decide (i = b) <;> rfl

/-- The frame map `hframe p π` is injective: distinct words `q` stay distinct after the frame with anchor `p` and axis permutation `π` is applied. A local copy of the shared `hframe_injective` lemma. -/
private theorem bout_frame_injective {d : ℕ} (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) : Function.Injective (hframe p π) :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutFrameInjective.hframe_injective p π

/-- Composing two frames: applying `hframe q σ` and then `hframe p π` equals applying `hframe p π` to the composition of the inner frame with the composed permutation `σ.trans π`. No hypothesis is needed; the equality holds for all words `p q v` and permutations `π σ`. -/
private theorem bout_frame_comp {d : ℕ} (p q v : Fin d → Bool)
    (π σ : Equiv.Perm (Fin d)) :
    hframe (hframe p π q) (σ.trans π) v = hframe p π (hframe q σ v) := by
  funext i
  change xor (xor (p i) (q (π.symm i))) (v (σ.symm (π.symm i))) =
    xor (p i) (xor (q (π.symm i)) (v (σ.symm (π.symm i))))
  cases p i <;> cases q (π.symm i) <;> cases v (σ.symm (π.symm i)) <;> rfl

/-- A frame carries a coordinate flip along: `hframe p π (flipR q j)` is the word `hframe p π q` flipped at coordinate `π j`, so the flip index `j` is transported by the axis permutation `π`. -/
private theorem bout_frame_flip {d : ℕ} (p q : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hframe p π (flipR q j) = flipR (hframe p π q) (π j) := by
  funext i
  have h : π.symm i = j ↔ i = π j := by
    constructor
    · intro h
      simpa using congrArg (fun k => π k) h
    · intro h
      simpa using congrArg (fun k => π.symm k) h
  have hb : decide (π.symm i = j) = decide (i = π j) := by
    by_cases hi : i = π j
    · simp [hi]
    · have hj : π.symm i ≠ j := fun hj => hi (h.mp hj)
      simp [hi, hj]
  change xor (p i) (xor (q (π.symm i)) (decide (π.symm i = j))) =
    xor (xor (p i) (q (π.symm i))) (decide (i = π j))
  rw [hb]
  cases p i <;> cases q (π.symm i) <;> cases decide (i = π j) <;> rfl

/-- The offset word that makes `bout_anchor` hold: `bout_offset p q π` is the word whose `i`-th coordinate is `xor (q i) (p (π.symm i))`, i.e. the frame difference that sends `p` to `q` under `hframe · π`. -/
def bout_offset {d : ℕ} (p q : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    Fin d → Bool :=
  fun i => xor (q i) (p (π.symm i))

/-- The anchor property of `bout_offset`: the frame with anchor `bout_offset p q π` and permutation `π` sends `p` to `q`. This is the definition of the offset, unwound coordinate by coordinate. -/
private theorem bout_anchor {d : ℕ} (p q : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    hframe (bout_offset p q π) π p = q := by
  funext i
  change xor (xor (q i) (p (π.symm i))) (p (π.symm i)) = q i
  cases q i <;> cases p (π.symm i) <;> rfl

/-- Relative form of `bout_frame_flip` at the anchor: under the frame `hframe (bout_offset p q π) π`, the neighbour `flipR p j` of `p` is carried to the neighbour `flipR q (π j)` of `q`, with the flip index transported by `π`. -/
private theorem bout_relative_flip {d : ℕ} (p q : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hframe (bout_offset p q π) π (flipR p j) = flipR q (π j) := by
  rw [bout_frame_flip, bout_anchor]

/-- The destination for an answer `some j`: from `p` in frame `π`, answering coordinate `j` moves to the neighbour `flipR p (π j)`, with `j` transported by `π`. A local copy of the shared `hdest_some_xor` lemma. -/
private theorem bout_dest_flip {d : ℕ} (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip.hdest_some_xor p π j

/-- Transporting a destination through a frame: `hframe p π` applied to the destination `hdest q σ m` of the answer `m` from `q` in frame `σ` is the destination `hdest (hframe p π q) (σ.trans π) m` from the transported position `hframe p π q` in the composed frame `σ.trans π`. The case `m = none` is by definition; the case `some j` is `bout_frame_comp`. -/
private theorem bout_dest_transport {d : ℕ} (p q : Fin d → Bool)
    (π σ : Equiv.Perm (Fin d)) (m : Option (Fin d)) :
    hframe p π (hdest q σ m) = hdest (hframe p π q) (σ.trans π) m := by
  cases m with
  | none => rfl
  | some j => exact (bout_frame_comp p q (unitW j) π σ).symm

/-- Transporting a no-multiplicity view through a frame: viewing the frame-transported configuration `fun j => hframe p π (c j)` from the transported position `hframe p π q` in the composed frame `σ.trans π` gives the same view as viewing `c` from `q` in frame `σ`. The equality rests on `bout_frame_injective` and `bout_frame_comp`. -/
private theorem bout_view_transport {d k : ℕ} (c : Fin k → Fin d → Bool)
    (p q : Fin d → Bool) (π σ : Equiv.Perm (Fin d)) :
    hview .none (fun j => hframe p π (c j)) (hframe p π q) (σ.trans π) =
      hview .none c q σ := by
  funext v
  have h :
      Finset.univ.filter (fun j => hframe p π (c j) = hframe p π (hframe q σ v)) =
        Finset.univ.filter (fun j => c j = hframe q σ v) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hj => bout_frame_injective p π hj, congrArg (hframe p π)⟩
  simp only [hview, hcount, bout_frame_comp, h]

private theorem bout_count_pos {d k : ℕ} (c : Fin k → Fin d → Bool)
    (v : Fin d → Bool) : 0 < hcount c v ↔ ∃ j, c j = v := by
  simp [hcount, Finset.card_pos, Finset.Nonempty]

private theorem bout_view_support {d k l : ℕ} (c : Fin k → Fin d → Bool)
    (c' : Fin l → Fin d → Bool) (p : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (hs : Set.range c = Set.range c') :
    hview .none c p π = hview .none c' p π := by
  funext v
  have hp : 0 < hcount c (hframe p π v) ↔ 0 < hcount c' (hframe p π v) := by
    rw [bout_count_pos, bout_count_pos]
    change hframe p π v ∈ Set.range c ↔ hframe p π v ∈ Set.range c'
    rw [hs]
  unfold hview
  generalize hcount c (hframe p π v) = m at hp ⊢
  generalize hcount c' (hframe p π v) = n at hp ⊢
  cases m with
  | zero =>
      cases n with
      | zero => rfl
      | succ n => omega
  | succ m =>
      cases n with
      | zero => omega
      | succ n =>
          have hm : 1 ≤ m.succ := Nat.succ_le_succ (Nat.zero_le m)
          have hn : 1 ≤ n.succ := Nat.succ_le_succ (Nat.zero_le n)
          first
          | rfl
          | simp [cap, Nat.min_eq_left hm, Nat.min_eq_right hm,
              Nat.min_eq_left hn, Nat.min_eq_right hn]

private theorem bout_change_frame {d k l : ℕ} (c : Fin k → Fin d → Bool)
    (c' : Fin l → Fin d → Bool) (p q : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (hs : Set.range c' = Set.range (fun j => hframe (bout_offset p q π) π (c j))) :
    hview .none c' q π = hview .none c p 1 := by
  rw [bout_view_support c' (fun j => hframe (bout_offset p q π) π (c j)) q π hs]
  have h := bout_view_transport c (bout_offset p q π) p π 1
  change hview .none (fun j => hframe (bout_offset p q π) π (c j))
    (hframe (bout_offset p q π) π p) π = hview .none c p 1 at h
  rwa [bout_anchor] at h

private theorem bout_map_two {α β : Type*} (f : α → β) (x y : α) :
    (fun i : Fin 2 => f (![x, y] i)) = ![f x, f y] := by
  funext i
  fin_cases i <;> rfl

private theorem bout_map_three {α β : Type*} (f : α → β) (x y z : α) :
    (fun i : Fin 3 => f (![x, y, z] i)) = ![f x, f y, f z] := by
  funext i
  fin_cases i <;> rfl

private theorem bout_mem_two {α : Type*} (x y v : α) :
    v ∈ Set.range (![x, y] : Fin 2 → α) ↔ x = v ∨ y = v := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hx | hy)
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩

private theorem bout_mem_three {α : Type*} (x y z v : α) :
    v ∈ Set.range (![x, y, z] : Fin 3 → α) ↔ x = v ∨ y = v ∨ z = v := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (hx | hy | hz)
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩
    · exact ⟨2, hz⟩

def bout_act (t : ℕ) : Fin 3 :=
  ⟨t % 3, Nat.mod_lt t (by decide)⟩

def bout_next (i : Fin 3) : Fin 3 :=
  bout_act (i.val + 1)

open MobilityMatters.Schedule in
/-- **One epoch repeated under a cube automorphism** (three robots, round robin).  `C i` is the
placement before the `i`-th activation of an epoch, in which robot `i` moves with frame `F i`.
`hstep` says that the activation of robot `i < 2` turns `C i` into `C (i + 1)`, and that the
activation of robot `2` turns `C 2` into the image of `C 0` under the automorphism
`hframe p ρ`.  If in every `C i` two robots stand on different nodes (`hsep`), the rule does not
solve the instance with start `C 0` on `Q_d`: the execution that runs the epoch again and again,
each copy moved by the composed automorphism `chart n`, with the frames moved along, is admitted
by the round-robin scheduler (order `0, 1, 2`) and is never gathered. -/
private theorem bout_repeat (u : HRule) {d : ℕ} (hd : 1 ≤ d)
    (C : Fin 3 → Fin 3 → Fin d → Bool) (F : Fin 3 → Equiv.Perm (Fin d))
    (p : Fin d → Bool) (ρ : Equiv.Perm (Fin d))
    (hstep : ∀ i j : Fin 3,
      (if i = 2 then hframe p ρ (C 0 j) else C (bout_next i) j) =
        if j = i then hdest (C i i) (F i) (u.move d (hview .none (C i) (C i i) (F i)))
        else C i j)
    (hsep : ∀ i : Fin 3, ∃ j l, C i j ≠ C i l) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, C 0⟩ := by
  let chart : ℕ → (Fin d → Bool) × Equiv.Perm (Fin d) :=
    Nat.rec ((fun _ => false), 1) (fun _ q => (hframe q.1 q.2 p, ρ.trans q.2))
  let pos : ℕ → Fin 3 → Fin d → Bool :=
    fun t j => hframe (chart (t / 3)).1 (chart (t / 3)).2 (C (bout_act t) j)
  have hchart (n : ℕ) (v : Fin d → Bool) :
      hframe (chart (n + 1)).1 (chart (n + 1)).2 v =
        hframe (chart n).1 (chart n).2 (hframe p ρ v) :=
    bout_frame_comp (chart n).1 p v (chart n).2 ρ
  have hnext (t : ℕ) (j : Fin 3) :
      pos (t + 1) j = hframe (chart (t / 3)).1 (chart (t / 3)).2
        (if bout_act t = 2 then hframe p ρ (C 0 j) else C (bout_next (bout_act t)) j) := by
    change hframe (chart ((t + 1) / 3)).1 (chart ((t + 1) / 3)).2
      (C (bout_act (t + 1)) j) = _
    by_cases h : bout_act t = 2
    · have hr : t % 3 = 2 := congrArg Fin.val h
      have hdiv : (t + 1) / 3 = t / 3 + 1 := by omega
      have hi : bout_act (t + 1) = 0 := by
        apply Fin.ext
        change (t + 1) % 3 = 0
        omega
      rw [hdiv, hi, if_pos h, hchart]
    · have hr : t % 3 ≠ 2 := fun hr => h (Fin.ext hr)
      have hdiv : (t + 1) / 3 = t / 3 := by omega
      have hi : bout_act (t + 1) = bout_next (bout_act t) := by
        apply Fin.ext
        change (t + 1) % 3 = (t % 3 + 1) % 3
        omega
      rw [hdiv, hi, if_neg h]
  let σ : ℕ → Set (Fin 3) := fun t => {bout_act t}
  have hsched :
      Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order σ := by
    show IsSequential σ ∧ RoundRobin σ
    refine ⟨⟨fun t => ⟨bout_act t, rfl⟩, fun j t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
    · refine ⟨t * 3 + j.val, by omega, ?_⟩
      change j ∈ ({bout_act (t * 3 + j.val)} : Set (Fin 3))
      rw [Set.mem_singleton_iff]
      apply Fin.ext
      change j.val = (t * 3 + j.val) % 3
      have hj := j.isLt
      omega
    · change ({bout_act t} : Set (Fin 3)) = {j}
      rw [show bout_act t = j from Fin.ext hj]
  let E : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, C 0⟩ u :=
    { pos := pos
      active := σ
      frame := fun t _ => (F (bout_act t)).trans (chart (t / 3)).2
      start := by
        funext j i
        change xor false (C 0 j i) = C 0 j i
        cases C 0 j i <;> rfl
      step_active := by
        intro t j hj
        change j ∈ ({bout_act t} : Set (Fin 3)) at hj
        have hj' := Set.mem_singleton_iff.mp hj
        subst j
        rw [hnext, hstep, if_pos rfl]
        let i := bout_act t
        let q := chart (t / 3)
        change hframe q.1 q.2
            (hdest (C i i) (F i) (u.move d (hview .none (C i) (C i i) (F i)))) =
          hdest (hframe q.1 q.2 (C i i)) ((F i).trans q.2)
            (u.move d (hview .none (fun l => hframe q.1 q.2 (C i l))
              (hframe q.1 q.2 (C i i)) ((F i).trans q.2)))
        rw [bout_view_transport]
        exact bout_dest_transport q.1 (C i i) q.2 (F i) _
      step_idle := by
        intro t j hj
        change j ∉ ({bout_act t} : Set (Fin 3)) at hj
        have hj' : j ≠ bout_act t := fun h => hj (Set.mem_singleton_iff.mpr h)
        rw [hnext, hstep, if_neg hj']
      sched := hsched }
  intro hs
  apply not_gathers_of_forall (pos := E.pos) _ (hs.2 E)
  intro t hg
  obtain ⟨j, l, hjl⟩ := hsep (bout_act t)
  have heq : E.pos t j = E.pos t l := by
    first
    | exact hg j l
    | obtain ⟨v, hv⟩ := hg
      exact (hv j).trans (hv l).symm
    | obtain ⟨v, hv⟩ := hg
      exact (hv j).symm.trans (hv l)
    | exact hg (Set.mem_range_self j) (Set.mem_range_self l)
  exact hjl (bout_frame_injective (chart (t / 3)).1 (chart (t / 3)).2 heq)

/-- **Corollary 1 p.8 of [Cicerone2025Gathering], the case where the pair view `{0, e_b}` leaves
the square** (subtask #1600 of #1483).  Let `x = flipR y a` and `z = flipR y b` with `a ≠ b`:
the occupancy `{x, y, z}` is a `P₃` of `Q_d` with centre `y`.  Suppose the rule `u`, read in
frame `1`, answers as follows:
* `hC`: at the centre view (robot on `y`, occupied `x, y, z`) it answers `some a` or `some b`,
  so the centre robot moves onto an endpoint;
* `hD`: at the distance-2 pair view (robot on `x`, occupied `x, z`) it answers `some a` or
  `some b`, so the robot moves to a midpoint of the pair (`y` or `flipR x b`);
* `hB`: at the adjacent pair view `{0, e_b}` (robot on `y`, occupied `y, z`) it answers
  `some g` with `g ≠ a` and `g ≠ b`, so the robot leaves the square spanned by `a, b`.

Then some placement `c` of `k ≥ 1` robots whose occupied nodes are exactly `x, y, z` is not
gathered by `u` under round robin, so `u` does not gather every placement of this occupancy
(gatherability, §3 p.4).  The witness is `k = 3`, `c = ![y, x, z]`.

The hypotheses `hd4`, `e`, `hea`, `heb`, `hA` (the pair view `{0, e_a}` moves onto its partner)
and `hE` (the endpoint robot on `x` leaves the square along `e`) are the case conditions of the
parent `path3_bad_endOut_high_cOnto_dMid`, kept so that the parent applies this lemma directly;
this proof does not use them.  `hd` is the engine's `1 ≤ d`.

**Proof.**  One epoch, order robot `0` (on `y`), `1` (on `x`), `2` (on `z`).  Robot `0` moves to
`z` by `hC` (on the answer `a` the adversary takes the frame `swap a b`, which fixes the view).
Robot `1` sees the pair `x, z` and moves to `y` by `hD` (frame `1` or `swap a b`, both fixing the
view).  Robot `2` on `z` sees `y, z`, which is the pair view `{0, e_b}` moved by a frame, and moves
to `flipR z g` by `hB`.  The new placement `![z, y, flipR z g]` is the start moved by the
automorphism `hframe p ρ` with `ρ = swap b g` followed by `swap a b` (`y ↦ z`, `x ↦ y`,
`z ↦ flipR z g`), so `bout_repeat` repeats the epoch for ever; before every activation two robots
stand on different nodes. -/
theorem path3_bad_endOut_high_cOnto_dMid_bOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some a ∨
      u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some b)
    (hD : u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some a ∨
      u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some b)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b)
    (hB : u.move d (hview .none ![y, flipR y b] y 1) = some g) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let x := flipR y a
  let z := flipR y b
  have hxy : flipR x a = y := bout_flip_twice y a
  have hzy : flipR z b = y := bout_flip_twice y b
  have hyz : y ≠ z := by
    intro h
    have hb := congrFun h b
    change y b = xor (y b) (decide (b = b)) at hb
    cases hbit : y b <;> simp [hbit] at hb
  have hxz : x ≠ z := by
    intro h
    have hb := congrFun h a
    change xor (y a) (decide (a = a)) = xor (y a) (decide (a = b)) at hb
    have heq := (bout_xor_cancel _ _ _).mp hb
    simpa [hab] using heq
  let s : Equiv.Perm (Fin d) := Equiv.swap a b
  have hsa : s a = b := Equiv.swap_apply_left a b
  have hsb : s b = a := Equiv.swap_apply_right a b
  have hcView (π : Equiv.Perm (Fin d))
      (hπ : (π a = a ∧ π b = b) ∨ (π a = b ∧ π b = a)) :
      hview .none ![y, x, z] y π = hview .none ![x, y, z] y 1 := by
    apply bout_change_frame
    change Set.range (![y, x, z] : Fin 3 → Fin d → Bool) =
      Set.range (fun j => hframe (bout_offset y y π) π (![flipR y a, y, flipR y b] j))
    simp only [bout_map_three, bout_anchor, bout_relative_flip]
    ext v
    simp only [bout_mem_three]
    rcases hπ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [ha, hb, x, z] <;> tauto
  obtain ⟨sC, hcStep⟩ : ∃ π : Equiv.Perm (Fin d),
      hdest y π (u.move d (hview .none ![y, x, z] y π)) = z := by
    rcases hC with hc | hc
    · refine ⟨s, ?_⟩
      rw [hcView s (Or.inr ⟨hsa, hsb⟩), hc, bout_dest_flip, hsa]
    · refine ⟨1, ?_⟩
      rw [hcView 1 (Or.inl ⟨rfl, rfl⟩), hc, bout_dest_flip] <;> rfl
  have hzFromX : z = flipR (flipR x a) b := by rw [hxy]
  have hdView (π : Equiv.Perm (Fin d))
      (hπ : (π a = a ∧ π b = b) ∨ (π a = b ∧ π b = a)) :
      hview .none ![z, x, z] x π = hview .none ![x, z] x 1 := by
    have hz : hframe (bout_offset x x π) π z = z := by
      calc
        hframe (bout_offset x x π) π z = flipR (flipR x (π a)) (π b) := by
          rw [hzFromX, bout_frame_flip, bout_relative_flip]
        _ = z := by
          rcases hπ with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simpa only [ha, hb] using hzFromX.symm
          · rw [ha, hb, bout_flip_comm]
            exact hzFromX.symm
    apply bout_change_frame
    rw [bout_map_two, bout_anchor, hz]
    ext v
    simp only [bout_mem_three, bout_mem_two]
    tauto
  obtain ⟨sD, hdStep⟩ : ∃ π : Equiv.Perm (Fin d),
      hdest x π (u.move d (hview .none ![z, x, z] x π)) = y := by
    rcases hD with hd' | hd'
    · refine ⟨1, ?_⟩
      rw [hdView 1 (Or.inl ⟨rfl, rfl⟩), hd', bout_dest_flip] <;> exact hxy
    · refine ⟨s, ?_⟩
      rw [hdView s (Or.inr ⟨hsa, hsb⟩), hd', bout_dest_flip, hsb] <;> exact hxy
  have hbView : hview .none ![z, y, z] z 1 = hview .none ![y, z] y 1 := by
    have hz : hframe (bout_offset y z 1) 1 z = y := by
      change hframe (bout_offset y z 1) 1 (flipR y b) = y
      rw [bout_relative_flip] <;> exact hzy
    apply bout_change_frame
    rw [bout_map_two, bout_anchor, hz]
    ext v
    simp only [bout_mem_three, bout_mem_two]
    tauto
  have hbStep : hdest z 1 (u.move d (hview .none ![z, y, z] z 1)) = flipR z g := by
    rw [hbView, hB, bout_dest_flip] <;> rfl

  -- The next epoch starts at a P₃ with the same robot order and with axes b, g.
  let ρ : Equiv.Perm (Fin d) := (Equiv.swap b g).trans (Equiv.swap a b)
  have hρa : ρ a = b := by
    change Equiv.swap a b (Equiv.swap b g a) = b
    rw [Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hga), Equiv.swap_apply_left]
  have hρb : ρ b = g := by
    change Equiv.swap a b (Equiv.swap b g b) = g
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hga hgb]
  let p := bout_offset y z ρ
  have htY : hframe p ρ y = z := bout_anchor y z ρ
  have htX : hframe p ρ x = y := by
    change hframe (bout_offset y z ρ) ρ (flipR y a) = y
    rw [bout_relative_flip, hρa, hzy]
  have htZ : hframe p ρ z = flipR z g := by
    change hframe (bout_offset y z ρ) ρ (flipR y b) = flipR z g
    rw [bout_relative_flip, hρb]
  let C : Fin 3 → Fin 3 → Fin d → Bool := ![![y, x, z], ![z, x, z], ![z, y, z]]
  let F : Fin 3 → Equiv.Perm (Fin d) := ![sC, sD, 1]
  have hstep (i j : Fin 3) :
      (if i = 2 then hframe p ρ (C 0 j) else C (bout_next i) j) =
        if j = i then hdest (C i i) (F i) (u.move d (hview .none (C i) (C i i) (F i)))
        else C i j := by
    fin_cases i <;> fin_cases j
    · exact hcStep.symm
    · rfl
    · rfl
    · rfl
    · exact hdStep.symm
    · rfl
    · exact htY
    · exact htX
    · exact htZ.trans hbStep.symm
  have hsep (i : Fin 3) : ∃ j l, C i j ≠ C i l := by
    fin_cases i
    · exact ⟨0, 2, hyz⟩
    · exact ⟨1, 0, hxz⟩
    · exact ⟨1, 0, hyz⟩
  refine ⟨3, by decide, C 0, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩,
    bout_repeat u hd C F p ρ hstep hsep⟩
  intro j
  fin_cases j
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOntoDMidBOut
