module

public import MobilityMatters.Formalization.Bound.CollaborativeExploration.TreeAsyncGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeAsyncGlobal
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PolylogGame
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
# A team explores a tree asynchronously in `2 n + O(k D log² k)` moves

Rows `obligation_Cosson2026Polylog_tree_async_global_2` ([Cosson2026Polylog] Theorem 1.1, p. 2,
preprint: `2 n + O(k D log² k)` moves) and `obligation_Cosson2024Potential_tree_async_global_1`
([Cosson2024Potential] Theorem 4.1, p. 18: `2 n + O(k² D)` moves) of the variant `tree_async_global`
of the family `collaborative-exploration` (hub task 6302), over the global view (hub task 362).

**The game.** It is the game of the synchronous row (`Rows/TreeGlobal/Polylog.lean`), in the shared
module `Lemmas/PolylogGame.lean`, where the robots of any set `J` move in a round. All lemmas on the
weighted tree, the targets and the three operations carry over without change. The synchronous step
is replaced by `SInv.mv` with a set `J`.

**The invariant after each activation** (`PolylogGame.SInv`): moves + remaining walks + potential are
at most `2 · visited + k + 13000 k Q² (c [] - 1)`, with `Q = 4 log₂ k + 20`. A robot that is not
activated pays nothing and its budget does not grow. After each round with an active robot the
targets are chosen again (`nrm`), so the next activated robot always finds a useful move.

**The shared map in the lights.** A robot writes, when it is active, the history it read and the
child ports it sees. Histories grow with every round that has an active robot, so the longest history
in the lights is the one of the last such round, and the robots that hold it are the robots that
were active then (`Top`, `lights_spec`). So the program is correct for every fair schedule, also when several
robots are active in one round, as the model's `Solves` asks; the moves are then counted one per
active robot. The history stops when the map is complete, so the registers are bounded over all schedules
(`regBounded`).

**The moves.** While a leaf is left, the state counts the moves (`sA_tm`), and it never counts more
than `bnd w` (`tm_bnd`). A fair schedule has infinitely many moves, so there is a first round `T`
without a leaf; then every node is visited and at most `bnd w` moves were made (`explores`).

| source | Lean name | status |
|---|---|---|
| [Cosson2026Polylog] Theorem 1.1, p. 2 (row `tree_async_global_2`) | `obligation_Cosson2026Polylog_tree_async_global_2_at_model` | PROVED at `measuresAt axes_tree_async_global (by decide) true` |
| [Cosson2024Potential] Theorem 4.1, p. 18 (row `tree_async_global_1`) | `obligation_Cosson2024Potential_tree_async_global_1_at_model` | PROVED at the same measures, from the bound of the first row and `log² k ≤ 4 k` |
| every admitted run is the run of the strategy | `Async.engine_inv` | PROVED |
| at most `2 n + k + 13000 k Q² (D + 2)` moves | `Async.explores` | PROVED |
| the potential strategy of [Cosson2024Potential] itself | none | NOT FORMALISED: the row asks only for a program with the bound |

**Declared deviations.** (1) The moves are the activations until every node is occupied once
(`TeamExploresBy`); the sources end when a robot at each node was activated, a later event. (2) The
strategy differs from [Cosson2026Polylog] in the operations (finite steps in place of a continuous
growth) and in the choice of the targets (a minimum in place of successive repairs). (3) A robot
that is the first to reach its target waits there for one activation; this is charged to its walk.
(4) [Cosson2026Polylog] assumes `k ≥ 2`; the rows and the proof include `k = 1`. (5) The program does
not use the labels of the nodes. The constant `22464001` is not optimised.
**The measures.** The model is assembled with `epochs = true`, so the rows are stated at
`measuresAt … true` (`Assemble/CollaborativeExplorationTree.lean`), as the lower bound of the variant
(`Rows/TreeAsyncGlobalLower.lean`); this is the binding of the
generated `_at_model` statements (`Formalization/Bound/CollaborativeExploration/TreeAsyncGlobal.lean`).
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Rows.Polylog

namespace Async

open MobilityMatters.Survey.CollaborativeExploration.PolylogGame
open MobilityMatters.Assemble.GraphAgents

/-! ## The program -/

/-- **The state of the team `K` after a history** (the last round first): in each round the robots
named in it move. -/
noncomputable def stOf (K : Finset ℕ) : List Rnd → St
  | [] => St.init
  | R :: h => step K (R.image Prod.fst) (stOf K h) (obsOf R)

open Classical in
/-- The history grows until no leaf is left. -/
noncomputable def ext (K : Finset ℕ) (h : List Rnd) (R : Rnd) : List Rnd :=
  if (stOf K h).L = ∅ then h else R :: h

open Classical in
/-- The robots whose register holds the history `h`, with the child ports they saw. -/
noncomputable def rndOf (m : Finset (ℕ × ℕ)) (h : List Rnd) : Rnd :=
  (m.filter fun x => x.2 ≠ 0 ∧ histOf x.2 = h).image fun x => (x.1, lastObs x.2)

/-- `h` is the longest history in the lights `m`. -/
def Top (m : Finset (ℕ × ℕ)) (h : List Rnd) : Prop :=
  (∃ x ∈ m, x.2 ≠ 0 ∧ histOf x.2 = h) ∧
    ∀ x ∈ m, x.2 ≠ 0 → histOf x.2 = h ∨ (histOf x.2).length < h.length

/-- The longest history in the lights is unique: if `Top m h` and `Top m h'` hold for the same lights `m`,
then `h = h'`. -/
theorem Top.unique {m : Finset (ℕ × ℕ)} {h h' : List Rnd} (a : Top m h) (b : Top m h') :
    h = h' := by
  obtain ⟨x, hx, x0, rfl⟩ := a.1
  obtain ⟨y, hy, y0, rfl⟩ := b.1
  rcases b.2 x hx x0 with h1 | h1
  · exact h1
  · rcases a.2 y hy y0 with h2 | h2
    · exact h2.symm
    · omega

open Classical in
/-- The history that the lights `m` of the team describe. -/
noncomputable def histNow (K : Finset ℕ) (m : Finset (ℕ × ℕ)) : List Rnd :=
  if h : ∃ h, Top m h then ext K h.choose (rndOf m h.choose) else []

/-- If `h` is the longest history in the lights `m` (`Top m h`), then `histNow K m` is `h` extended by
`ext K` with the round `rndOf m h`, which the registers holding `h` describe. By the definition of
`ext`, this is `h` itself when `stOf K h` has no leaf left. -/
theorem histNow_top {K : Finset ℕ} {m : Finset (ℕ × ℕ)} {h : List Rnd} (a : Top m h) :
    histNow K m = ext K h (rndOf m h) := by
  have hex : ∃ h, Top m h := ⟨h, a⟩
  unfold histNow
  rw [dite_eq_left hex, hex.choose_spec.unique a]

/-- If every register in the lights `m` is `0`, the empty register, then `histNow K m` is the empty
history. -/
theorem histNow_zero {K : Finset ℕ} {m : Finset (ℕ × ℕ)} (a : ∀ x ∈ m, x.2 = 0) :
    histNow K m = [] := by
  unfold histNow
  rw [dite_eq_right]
  rintro ⟨h, ⟨x, hx, x0, -⟩, -⟩
  exact x0 (a x hx)

open Classical in
/-- **The rule of an active robot** at a node of degree `deg` with arrival ports `ar`, with the label
`l` and the register `n`, that reads the lights `m` of the team: its new register and its port. -/
noncomputable def rule (deg : ℕ) (ar : ℕ → ℕ) (l n : ℕ) (m : Finset (ℕ × ℕ)) : ℕ × Option ℕ :=
  let K := m.image Prod.fst
  let h := histNow K m
  let c := chOf deg (upsOf n)
  if (stOf K h).L = ∅ then (enc (h, c, upsOf n), none)
  else match act K (stOf K h) c l with
    | .dn q => (enc (h, c, ar q :: upsOf n), some q)
    | .stay => (enc (h, c, upsOf n), none)
    | .up => (enc (h, c, (upsOf n).tail), (upsOf n).head?)

/-! ## The run of the team on an instance, for the sets `J t` of the active robots -/

section
variable (w : GraphAgentInstance) (J : ℕ → Finset ℕ)

open Classical in
/-- The history of the run. -/
noncomputable def hA : ℕ → List Rnd
  | 0 => []
  | t + 1 => if J t = ∅ then hA t else ext (Kw w) (hA t)
      ((J t).image fun l => (l, chT w (rt w) ((stOf (Kw w) (hA t)).pos l)))

/-- The state of the team in round `t`. -/
noncomputable def sA (t : ℕ) : St := stOf (Kw w) (hA w J t)

/-- The register of the robot `l` in round `t`. -/
noncomputable def regA (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if l ∈ J t then
      enc (hA w J t, chT w (rt w) ((sA w J t).pos l), upL w (rt w) ((sA w J (t + 1)).pos l))
    else regA l t

/-- The lights of the team in round `t`. -/
noncomputable def mA (t : ℕ) : Finset (ℕ × ℕ) := (Kw w).image fun j => (j, regA w J j t)

/-- The observations of the round `t`. -/
noncomputable def oA (t : ℕ) : ℕ → Finset ℕ :=
  obsOf ((J t).image fun l => (l, chT w (rt w) ((sA w J t).pos l)))

variable {w J}

/-- If no robot is active in round `t` (`J t = ∅`), the history of the run does not change in this
round. -/
theorem hA_none {t : ℕ} (h : J t = ∅) : hA w J (t + 1) = hA w J t := by
  show (if J t = ∅ then _ else _) = _
  exact ite_eq_left h

/-- If the state `sA w J t` has no leaf left (its field `L` is empty), the history of the run does not
change in round `t`, whatever the set `J t` is. -/
theorem hA_closed {t : ℕ} (h : (sA w J t).L = ∅) : hA w J (t + 1) = hA w J t := by
  by_cases h0 : J t = ∅
  · exact hA_none h0
  · show (if J t = ∅ then _ else ext _ _ _) = _
    rw [ite_eq_right h0]
    unfold ext; exact ite_eq_left h

/-- If some robot is active in round `t` and the state `sA w J t` still has a leaf, the history grows
by one round, put first: the pairs of each label `l ∈ J t` and the child ports `chT w (rt w)` at the
position of `l` in round `t`. -/
theorem hA_open {t : ℕ} (h0 : J t ≠ ∅) (h : (sA w J t).L ≠ ∅) : hA w J (t + 1) =
    ((J t).image fun l => (l, chT w (rt w) ((sA w J t).pos l))) :: hA w J t := by
  show (if J t = ∅ then _ else ext _ _ _) = _
  rw [ite_eq_right h0]
  unfold ext; exact ite_eq_right h

/-- If the history is the same in the rounds `t` and `t + 1`, so is the state of the team. -/
theorem sA_same {t : ℕ} (h : hA w J (t + 1) = hA w J t) : sA w J (t + 1) = sA w J t := by
  unfold sA; rw [h]

/-- If some robot is active in round `t` and the state `sA w J t` still has a leaf, the next state is
one `step` of the team `Kw w` from `sA w J t`, in which the robots of `J t` move with the
observations `oA w J t`. -/
theorem sA_open {t : ℕ} (h0 : J t ≠ ∅) (h : (sA w J t).L ≠ ∅) :
    sA w J (t + 1) = step (Kw w) (J t) (sA w J t) (oA w J t) := by
  have : sA w J (t + 1) = stOf (Kw w) (hA w J (t + 1)) := rfl
  rw [this, hA_open h0 h]
  show step (Kw w) (Finset.image Prod.fst _) _ _ = _
  rw [image_fst_pair]; rfl

/-- For every robot `i` active in round `t`, the observation `oA w J t i` is the set of the child ports
`chT w (rt w)` at the position of `i` in round `t`. Nothing is said about the other robots. -/
theorem oA_eq (t : ℕ) : ∀ i ∈ J t, oA w J t i = chT w (rt w) ((sA w J t).pos i) :=
  fun _ hi => obsOf_pair _ (fun l => chT w (rt w) ((sA w J t).pos l)) hi

/-- Each round leaves the state as it is, or it is a step of the active robots. -/
theorem sA_cases (t : ℕ) : hA w J (t + 1) = hA w J t ∧ (J t = ∅ ∨ (sA w J t).L = ∅) ∨
    J t ≠ ∅ ∧ (sA w J t).L ≠ ∅ := by
  by_cases h0 : J t = ∅
  · exact Or.inl ⟨hA_none h0, Or.inl h0⟩
  · by_cases h : (sA w J t).L = ∅
    · exact Or.inl ⟨hA_closed h, Or.inr h⟩
    · exact Or.inr ⟨h0, h⟩

/-- If only robots of the team are ever active (`J t ⊆ Kw w` for every `t`), the state `sA w J t`
satisfies the invariant `Good` in every round `t`, for the child ports `chT w (rt w)` of the instance
and the team `Kw w`. -/
theorem sA_good (hJ : ∀ t, J t ⊆ Kw w) (t : ℕ) : Good (chT w (rt w)) (Kw w) (sA w J t) := by
  induction t with
  | zero => exact Good.init Kw_nonempty
  | succ t ih =>
    rcases sA_cases (w := w) (J := J) t with ⟨h, -⟩ | ⟨h0, h⟩
    · rw [sA_same h]; exact ih
    · rw [sA_open h0 h]; exact ih.step Kw_nonempty (hJ t) (oA_eq t)

/-- A robot that is not active keeps its position. -/
theorem pos_stay {t l : ℕ} (hl : l ∉ J t) : (sA w J (t + 1)).pos l = (sA w J t).pos l := by
  rcases sA_cases (w := w) (J := J) t with ⟨h, -⟩ | ⟨h0, h⟩
  · rw [sA_same h]
  · rw [sA_open h0 h, step_pos h, ite_eq_right hl]

/-- If the robot `l` is active in round `t` and the state `sA w J t` still has a leaf, the position of
`l` in round `t + 1` is its position in round `t` after the move (`npos`) that `act` chooses for `l`
from the state and the child ports at its position. -/
theorem pos_move {t l : ℕ} (hl : l ∈ J t) (h : (sA w J t).L ≠ ∅) : (sA w J (t + 1)).pos l =
    npos ((sA w J t).pos l)
      (act (Kw w) (sA w J t) (chT w (rt w) ((sA w J t).pos l)) l) := by
  rw [sA_open (Finset.ne_empty_of_mem hl) h, step_pos h, ite_eq_left hl, oA_eq t l hl]

/-- The register that a robot `l` active in round `t` holds in round `t + 1` is the code `enc` of three
parts: the history `hA w J t`, the child ports at its position in round `t`, and the ports towards the
root (`upL`) from its position in round `t + 1`. -/
theorem reg_on {t l : ℕ} (hl : l ∈ J t) : regA w J l (t + 1) =
    enc (hA w J t, chT w (rt w) ((sA w J t).pos l), upL w (rt w) ((sA w J (t + 1)).pos l)) := by
  show (if l ∈ J t then _ else _) = _
  exact ite_eq_left hl

/-- If the robot `l` is not active in round `t` (`l ∉ J t`), then its register in round `t + 1` is the register it held in round `t`: an inactive robot writes nothing. -/
theorem reg_off {t l : ℕ} (hl : l ∉ J t) : regA w J l (t + 1) = regA w J l t := by
  show (if l ∈ J t then _ else _) = _
  exact ite_eq_right hl

/-- For every robot `l` and round `t`, the upward-port list decoded from the register `regA w J l t` by `upsOf` is the list of ports towards the root `rt w` from the robot's position `(sA w J t).pos l`. This holds whether or not `l` was active in the preceding round. -/
theorem ups_reg (l t : ℕ) : upsOf (regA w J l t) = upL w (rt w) ((sA w J t).pos l) := by
  induction t with
  | zero => simp [upsOf, regA, dec_zero, sA, hA, stOf, St.init, upL]
  | succ t ih =>
    by_cases hl : l ∈ J t
    · rw [reg_on hl]; simp [upsOf, dec_enc]
    · rw [reg_off hl, pos_stay hl, ih]

/-- A pair `x` belongs to the lights `mA w J t` exactly when it is `(j, regA w J j t)` for some robot `j` of the team `Kw w`. Thus the lights contain one pair per team robot, recording its current register. -/
theorem mem_mA {t : ℕ} {x : ℕ × ℕ} : x ∈ mA w J t ↔ ∃ j ∈ Kw w, (j, regA w J j t) = x :=
  Finset.mem_image

/-- The code `enc p` of any payload `p : Pay` is nonzero. The value `0` is therefore reserved for the empty register, as used by `histNow_zero` and `lights_spec`. -/
theorem enc_ne (p : Pay) : enc p ≠ 0 := by simp [enc]

/-- The lights hold the history: nobody was active yet, or the longest history in the lights is the
one before the last round with an active robot. -/
theorem lights_spec (hJ : ∀ t, J t ⊆ Kw w) (t : ℕ) :
    ((∀ x ∈ mA w J t, x.2 = 0) ∧ hA w J t = []) ∨
      ∃ h, Top (mA w J t) h ∧ ext (Kw w) h (rndOf (mA w J t) h) = hA w J t := by
  classical
  induction t with
  | zero =>
    refine Or.inl ⟨fun x hx => ?_, rfl⟩
    obtain ⟨j, -, rfl⟩ := mem_mA.1 hx; rfl
  | succ t ih =>
    by_cases h0 : J t = ∅
    · have h1 : mA w J (t + 1) = mA w J t :=
        Finset.image_congr fun j _ => by
          show (j, regA w J j (t + 1)) = (j, regA w J j t)
          rw [reg_off (by rw [h0]; exact Finset.notMem_empty _)]
      rw [h1, hA_none h0]; exact ih
    right
    -- an old register holds the present history only when the run is closed
    have old : ∀ j ∈ Kw w, regA w J j t ≠ 0 →
        ((sA w J t).L = ∅ ∧ histOf (regA w J j t) = hA w J t) ∨
          (histOf (regA w J j t)).length < (hA w J t).length := by
      intro j hj hr
      have hm : (j, regA w J j t) ∈ mA w J t := mem_mA.2 ⟨j, hj, rfl⟩
      rcases ih with ⟨h1, -⟩ | ⟨h, h1, h2⟩
      · exact absurd (h1 _ hm) hr
      · by_cases hc : (stOf (Kw w) h).L = ∅
        · have h3 : h = hA w J t := by rw [← h2]; unfold ext; exact (ite_eq_left hc).symm
          subst h3
          rcases h1.2 _ hm hr with h4 | h4
          · exact Or.inl ⟨hc, h4⟩
          · exact Or.inr h4
        · have h3 : (hA w J t).length = h.length + 1 := by
            rw [← h2]; unfold ext; rw [ite_eq_right hc]; rfl
          rcases h1.2 _ hm hr with h4 | h4
          · right; rw [h3, h4]; omega
          · right; rw [h3]; exact h4.trans (Nat.lt_succ_self _)
    have new : ∀ j ∈ J t, histOf (regA w J j (t + 1)) = hA w J t := fun j hj => by
      rw [reg_on hj]; simp [histOf, dec_enc]
    refine ⟨hA w J t, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 h0
      exact ⟨_, mem_mA.2 ⟨j, hJ t hj, rfl⟩, by rw [reg_on hj]; exact enc_ne _, new j hj⟩
    · intro x hx hr
      obtain ⟨j, hj, rfl⟩ := mem_mA.1 hx
      by_cases hjJ : j ∈ J t
      · exact Or.inl (new j hjJ)
      · replace hr : regA w J j (t + 1) ≠ 0 := hr
        show histOf (regA w J j (t + 1)) = _ ∨ (histOf (regA w J j (t + 1))).length < _
        rw [reg_off hjJ] at hr ⊢
        exact (old j hj hr).imp (fun h => h.2) id
    · by_cases hc : (sA w J t).L = ∅
      · rw [hA_closed hc]; unfold ext; exact ite_eq_left hc
      · rw [hA_open h0 hc]
        unfold ext
        rw [ite_eq_right (show ¬ (stOf (Kw w) (hA w J t)).L = ∅ from hc)]
        congr 1
        ext x
        unfold rndOf
        rw [Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨hy, hr, hh⟩ := Finset.mem_filter.1 hy
          obtain ⟨j, hj, rfl⟩ := mem_mA.1 hy
          by_cases hjJ : j ∈ J t
          · refine ⟨j, hjJ, ?_⟩
            show _ = (j, lastObs (regA w J j (t + 1)))
            rw [reg_on hjJ]; simp [lastObs, dec_enc]
          · replace hr : regA w J j (t + 1) ≠ 0 := hr
            replace hh : histOf (regA w J j (t + 1)) = hA w J t := hh
            rw [reg_off hjJ] at hr hh
            rcases old j hj hr with h | h
            · exact absurd h.1 hc
            · rw [hh] at h; exact absurd h (lt_irrefl _)
        · rintro ⟨j, hj, rfl⟩
          refine ⟨(j, regA w J j (t + 1)), Finset.mem_filter.2
            ⟨mem_mA.2 ⟨j, hJ t hj, rfl⟩, ?_, new j hj⟩, ?_⟩
          · show regA w J j (t + 1) ≠ 0
            rw [reg_on hj]; exact enc_ne _
          · show (j, lastObs (regA w J j (t + 1))) = _
            rw [reg_on hj]; simp [lastObs, dec_enc]

/-- If every set of active robots is contained in the team (`J t ⊆ Kw w` for all `t`), then the history decoded from the lights `mA w J t` by `histNow (Kw w)` is the actual history `hA w J t` of the run in round `t`. -/
theorem histNow_mA (hJ : ∀ t, J t ⊆ Kw w) (t : ℕ) :
    histNow (Kw w) (mA w J t) = hA w J t := by
  rcases lights_spec hJ t with ⟨h1, h2⟩ | ⟨h, h1, h2⟩
  · rw [histNow_zero h1, h2]
  · rw [histNow_top h1, h2]

/-- **The rule follows the run**: with the lights of the round `t`, the active robot `l` computes its
register of the round `t + 1` and the port to its next node. -/
theorem rule_spec (hJ : ∀ t, J t ⊆ Kw w) (t : ℕ) {l : ℕ} (hl : l ∈ J t) (ar : ℕ → ℕ)
    (har : ∀ q, ar q = arr w (nodeOf w (rt w) ((sA w J t).pos l)) q) :
    let x := nodeOf w (rt w) ((sA w J t).pos l)
    let out := rule (w.G.degree x) ar l (regA w J l t) (mA w J t)
    out.1 = regA w J l (t + 1) ∧
      nodeOf w (rt w) ((sA w J (t + 1)).pos l) = out.2.elim x (nxt w x) := by
  classical
  intro x out
  have hK : (mA w J t).image Prod.fst = Kw w := by
    unfold mA; rw [Finset.image_image]; exact Finset.image_id
  have hout : out = if (sA w J t).L = ∅ then
      (enc (hA w J t, chT w (rt w) ((sA w J t).pos l), upL w (rt w) ((sA w J t).pos l)), none)
      else match act (Kw w) (sA w J t) (chT w (rt w) ((sA w J t).pos l)) l with
        | .dn q => (enc (hA w J t, chT w (rt w) ((sA w J t).pos l),
            ar q :: upL w (rt w) ((sA w J t).pos l)), some q)
        | .stay => (enc (hA w J t, chT w (rt w) ((sA w J t).pos l),
            upL w (rt w) ((sA w J t).pos l)), none)
        | .up => (enc (hA w J t, chT w (rt w) ((sA w J t).pos l),
            (upL w (rt w) ((sA w J t).pos l)).tail),
            (upL w (rt w) ((sA w J t).pos l)).head?) := by
    show rule _ _ _ _ _ = _
    unfold rule
    simp only [hK, histNow_mA hJ, ups_reg]
    rfl
  rw [reg_on hl]
  by_cases ho : (sA w J t).L = ∅
  · rw [hout, ite_eq_left ho, sA_same (hA_closed ho)]
    exact ⟨rfl, rfl⟩
  · rw [hout, ite_eq_right ho, pos_move hl ho]
    cases ha : act (Kw w) (sA w J t) (chT w (rt w) ((sA w J t).pos l)) l with
    | dn q => simp only [npos, upL, har]; exact ⟨trivial, rfl⟩
    | stay => exact ⟨rfl, rfl⟩
    | up =>
      have hnd := (sA_good hJ t).nd _ ((sA_good hJ t).posv l (hJ t hl))
      show enc _ = enc _ ∧ _
      cases hpp : (sA w J t).pos l with
      | nil => simp [npos, upL, x, hpp]
      | cons q p =>
        rw [hpp] at hnd
        cases hnd with
        | child _ hq =>
          refine ⟨rfl, ?_⟩
          have := (nxt_arr w _ (mem_chT.1 hq).1).2
          simp only [npos, upL, List.tail_cons, List.head?_cons, Option.elim, x, hpp]
          exact this.symm

/-- Every position `p` in the visited set `(sA w J t).vis` was occupied by some robot `l ∈ Kw w` at some round `t' ≤ t`, i.e. `(sA w J t').pos l = p`, provided every set of active robots is contained in the team. -/
theorem sA_visited (t : ℕ) (hJ : ∀ t, J t ⊆ Kw w) :
    ∀ p ∈ (sA w J t).vis, ∃ t' ≤ t, ∃ l ∈ Kw w, (sA w J t').pos l = p := by
  classical
  induction t with
  | zero =>
    intro p hp
    obtain ⟨l, hl⟩ := Kw_nonempty (w := w)
    have : p = [] := by simpa [sA, hA, stOf, St.init] using hp
    exact ⟨0, le_rfl, l, hl, this.symm⟩
  | succ t ih =>
    intro p hp
    have old : p ∈ (sA w J t).vis → ∃ t' ≤ t + 1, ∃ l ∈ Kw w, (sA w J t').pos l = p := fun h => by
      obtain ⟨t', ht, h⟩ := ih p h
      exact ⟨t', by omega, h⟩
    rcases sA_cases (w := w) (J := J) t with ⟨h, -⟩ | ⟨h0, h⟩
    · rw [sA_same h] at hp; exact old hp
    · rw [sA_open h0 h] at hp
      unfold step at hp
      rw [ite_eq_right h, (nrm_frame _ _).2.1] at hp
      rcases Finset.mem_union.1 hp with h' | h'
      · exact old h'
      · obtain ⟨l, hl, h'⟩ := Finset.mem_image.1 h'
        refine ⟨t + 1, le_rfl, l, hJ t hl, ?_⟩
        rw [sA_open h0 h, step_pos h, ite_eq_left hl, ← h']

/-! ## The number of moves -/

/-- The bound on the number of moves. -/
noncomputable def bnd (w : GraphAgentInstance) : ℕ :=
  2 * w.n + w.team + 13000 * (w.team * qq w.team ^ 2 *
    (MobilityMatters.Assemble.CollaborativeExploration.depth w + 2))

/-- If the underlying graph `w.H` is a tree, the labels `w.labels` are injective, and every set of active robots is contained in the team, then the move counter `(sA w J t).tm` is at most `bnd w` in every round `t`. Injectivity is used to count the team by `Kw_card`; the tree hypothesis is used through `tree_chT` in the invariant step. -/
theorem tm_bnd (hw : w.H.IsTree) (hl : Function.Injective w.labels) (hJ : ∀ t, J t ⊆ Kw w)
    (t : ℕ) : (sA w J t).tm ≤ bnd w := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rcases sA_cases (w := w) (J := J) t with ⟨h, -⟩ | ⟨h0, h⟩
    · rw [sA_same h]; exact ih
    · rw [sA_open h0 h]
      have h1 := (sA_good hJ t).step_tm (tree_chT hw) (hJ t) (oA_eq t)
        (by rw [Kw_card hl]; exact ih)
      rw [Kw_card hl] at h1
      exact h1

/-- If some robot is active in round `t` (`J t ≠ ∅`) and the state `sA w J t` still has a leaf (`(sA w J t).L ≠ ∅`), then the move counter grows by exactly the number of active robots: `(sA w J (t + 1)).tm = (sA w J t).tm + (J t).card`. -/
theorem step_tm {t : ℕ} (h0 : J t ≠ ∅) (h : (sA w J t).L ≠ ∅) :
    (sA w J (t + 1)).tm = (sA w J t).tm + (J t).card := by
  rw [sA_open h0 h]
  unfold step
  rw [ite_eq_right h, (nrm_frame _ _).2.2.1]; rfl

/-- **The state counts the moves** while a leaf is left. -/
theorem sA_tm {T : ℕ} (h : ∀ t < T, (sA w J t).L ≠ ∅) :
    (sA w J T).tm = ∑ t ∈ Finset.range T, (J t).card := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih fun t ht => h t (by omega)]
    by_cases h0 : J T = ∅
    · rw [sA_same (hA_none h0), h0]; rfl
    · exact step_tm h0 (h T (Nat.lt_succ_self T))

/-- The length of the history `hA w J t` is at most the move counter `(sA w J t).tm`: a round that lengthens the history by one entry is a round with an active robot, which contributes at least one move. -/
theorem hA_length (t : ℕ) : (hA w J t).length ≤ (sA w J t).tm := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rcases sA_cases (w := w) (J := J) t with ⟨h, -⟩ | ⟨h0, h⟩
    · rw [sA_same h, h]; exact ih
    · rw [step_tm h0 h, hA_open h0 h, List.length_cons]
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
      omega

/-- When robots are active again and again, a round without a leaf comes. -/
theorem exists_closed (hw : w.H.IsTree) (hl : Function.Injective w.labels)
    (hJ : ∀ t, J t ⊆ Kw w) (hf : ∀ t, ∃ t' ≥ t, J t' ≠ ∅) : ∃ T, (sA w J T).L = ∅ := by
  by_contra hcon
  push Not at hcon
  have key : ∀ N, ∃ T, N ≤ ∑ t ∈ Finset.range T, (J t).card := by
    intro N
    induction N with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ N ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨t', ht, h0⟩ := hf T
      refine ⟨t' + 1, ?_⟩
      rw [Finset.sum_range_succ]
      have h1 : ∑ t ∈ Finset.range T, (J t).card ≤ ∑ t ∈ Finset.range t', (J t).card :=
        Finset.sum_le_sum_of_subset (Finset.range_mono ht)
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
      omega
  obtain ⟨T, hT⟩ := key (bnd w + 1)
  have h1 := tm_bnd hw hl hJ T
  rw [sA_tm fun t _ => Finset.nonempty_iff_ne_empty.1 (hcon t)] at h1
  omega

/-! ## The registers are bounded -/

/-- The lists of bounded length over a finite set are finitely many. -/
theorem fin_lists {α : Type*} {S : Set α} (hS : S.Finite) (n : ℕ) :
    {l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ S}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton []).subset ?_
    rintro l ⟨h, -⟩
    exact List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
  | succ n ih =>
    refine ((Set.finite_singleton []).union (Set.Finite.image2 List.cons hS ih)).subset ?_
    rintro l ⟨h, h'⟩
    cases l with
    | nil => exact Or.inl rfl
    | cons a l =>
      refine Or.inr ⟨a, h' a List.mem_cons_self, l, ⟨?_, fun x hx => h' x
        (List.mem_cons_of_mem _ hx)⟩, rfl⟩
      rw [List.length_cons] at h; omega

/-- The possible rounds of a history. -/
def AL (w : GraphAgentInstance) : Finset Rnd :=
  (Kw w ×ˢ (Finset.range w.D).powerset).powerset

/-- For every position `p`, the child ports `chT w (rt w) p` at `p` from the root `rt w` form a subset of `Finset.range w.D`, since each such port is below the degree of its node, which is at most `w.D`. -/
theorem chT_sub (p : List ℕ) : chT w (rt w) p ⊆ Finset.range w.D := fun _ hq =>
  Finset.mem_range.2 ((mem_chT.1 hq).1.trans_le (w.G.degree_le _))

/-- If every set of active robots is contained in the team, then every round `R` occurring in the history `hA w J t` belongs to the finite set `AL w` of possible rounds. This bounds the histories that can occur, using `chT_sub` for the child ports. -/
theorem hA_mem (hJ : ∀ t, J t ⊆ Kw w) (t : ℕ) : ∀ R ∈ hA w J t, R ∈ AL w := by
  induction t with
  | zero => intro R hR; exact absurd hR List.not_mem_nil
  | succ t ih =>
    rcases sA_cases (w := w) (J := J) t with ⟨h, -⟩ | ⟨h0, h⟩
    · rw [h]; exact ih
    · rw [hA_open h0 h]
      intro R hR
      rcases List.mem_cons.1 hR with rfl | hR
      · refine Finset.mem_powerset.2 fun x hx => ?_
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_product.2 ⟨hJ t hl, Finset.mem_powerset.2 (chT_sub _)⟩
      · exact ih R hR

/-- The possible registers of the team, for all schedules. -/
def RG (w : GraphAgentInstance) : Set ℕ :=
  insert 0 (enc '' ({h | h.length ≤ bnd w ∧ ∀ R ∈ h, R ∈ (AL w : Set Rnd)} ×ˢ
    (((Finset.range w.D).powerset : Finset (Finset ℕ)) : Set (Finset ℕ)) ×ˢ
      (upL w (rt w) '' {p | Nd (chT w (rt w)) p})))

/-- If the underlying graph `w.H` is a tree, then the set `RG w` of possible registers of the team is finite. The tree hypothesis makes the set of positions with a node (`Nd (chT w (rt w))`) finite via injectivity of `nodeOf`; the history, child-port and upward-port parts are then bounded by `bnd w`, `w.D` and that finite position set respectively. -/
theorem RG_finite (hw : w.H.IsTree) : (RG w).Finite := by
  have h1 : {p | Nd (chT w (rt w)) p}.Finite :=
    Set.Finite.of_finite_image (f := nodeOf w (rt w)) (Set.toFinite _)
      fun p hp p' hp' h => nodeOf_inj hw hp hp' h
  exact (((fin_lists (Finset.finite_toSet _) _).prod
    ((Finset.finite_toSet _).prod (h1.image _))).image _).insert _

/-- For every label `l` and round `t`, the register `regA w J l t` of the robot `l` belongs to `RG w`, the finite set of possible registers of the team. The hypotheses are that `w.H` is a tree (`hw`), that the labels `w.labels` are injective (`hl`), and that every set `J t` of active robots is contained in `Kw w`, the labels of the team (`hJ`). -/
theorem reg_mem (hw : w.H.IsTree) (hl : Function.Injective w.labels) (hJ : ∀ t, J t ⊆ Kw w)
    (l t : ℕ) : regA w J l t ∈ RG w := by
  induction t with
  | zero => exact Set.mem_insert _ _
  | succ t ih =>
    by_cases h : l ∈ J t
    · rw [reg_on h]
      refine Set.mem_insert_of_mem _ ⟨_, ⟨⟨(hA_length t).trans (tm_bnd hw hl hJ t), hA_mem hJ t⟩,
        Finset.mem_coe.2 (Finset.mem_powerset.2 (chT_sub _)), _, ?_, rfl⟩, rfl⟩
      exact (sA_good hJ (t + 1)).nd _ ((sA_good hJ (t + 1)).posv l (hJ t h))
    · rw [reg_off h]; exact ih

end

/-! ## The program in the engine -/

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Assemble.CollaborativeExploration

/-- **The program**: the tree-mining strategy for any set of active robots, with the shared map in
the lights. -/
noncomputable abbrev polylogAsync : GraphUniformProgram := prog rule

section
variable {w : GraphAgentInstance}
  {e : RelaxedExecution (graphAgentSystem w (polylogAsync.runProgram w.team))
    ((polylogAsync.runProgram w.team).toAlgorithm w)}

open Classical in
/-- The labels of the robots that are active in round `t`. -/
noncomputable def JE (e : RelaxedExecution (graphAgentSystem w (polylogAsync.runProgram w.team))
    ((polylogAsync.runProgram w.team).toAlgorithm w))
    (h : (polylogAsync.runProgram w.team).agents = w.team) (t : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun i => i ∈ e.sched t).image fun i => w.labels (Fin.cast h i)

/-- The labels of the robots active in round `t`, `JE e h t`, form a subset of `Kw w`, the labels of the team. Here `h` identifies the agents of the program `(polylogAsync.runProgram w.team).agents` with `w.team`; no injectivity of the labels is needed. -/
theorem JE_sub (h : (polylogAsync.runProgram w.team).agents = w.team) (t : ℕ) :
    JE e h t ⊆ Kw w := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩

/-- Given that the labels `w.labels` are injective (`hl`) and that the agents of the program are identified with `w.team` (`h`), the map sending an agent index `i : Fin (polylogAsync.runProgram w.team).agents` to its label `w.labels (Fin.cast h i)` is injective. -/
theorem label_inj (hl : Function.Injective w.labels)
    (h : (polylogAsync.runProgram w.team).agents = w.team) :
    Function.Injective fun i : Fin (polylogAsync.runProgram w.team).agents =>
      w.labels (Fin.cast h i) := fun _ _ he => Fin.cast_injective h (hl he)

/-- For an agent index `i` and a round `t`, the label `w.labels (Fin.cast h i)` belongs to `JE e h t`, the labels of the robots active in round `t`, if and only if `i ∈ e.sched t`. This uses injectivity of the labels (`hl`) and the identification of the program's agents with `w.team` (`h`). -/
theorem mem_JE (hl : Function.Injective w.labels)
    (h : (polylogAsync.runProgram w.team).agents = w.team) {t : ℕ}
    {i : Fin (polylogAsync.runProgram w.team).agents} :
    w.labels (Fin.cast h i) ∈ JE e h t ↔ i ∈ e.sched t := by
  classical
  unfold JE
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, he⟩
    rw [← label_inj hl h he]; exact (Finset.mem_filter.1 hj).2
  · exact fun hi => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩

/-- The number of moves `moves (a := polylogAsync.runAlgorithm w.team) e T` made by the run `e` up to round `T` equals the sum over `t ∈ Finset.range T` of `(JE e h t).card`, the number of active robots in each round `t`. Injectivity of the labels (`hl`) and the identification of the program's agents with `w.team` (`h`) are used to count the labels in `JE e h t` by the active indices. -/
theorem JE_card (hl : Function.Injective w.labels)
    (h : (polylogAsync.runProgram w.team).agents = w.team) (T : ℕ) :
    moves (a := polylogAsync.runAlgorithm w.team) e T = ∑ t ∈ Finset.range T, (JE e h t).card := by
  classical
  unfold moves
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold JE
  rw [Finset.card_image_of_injective _ (label_inj hl h), Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by congr

/-- **Every admitted run is the run of the team**: in round `t` each robot is at the node and has
the register that `sA` and `regA` say, for the sets of the active robots of this run. -/
theorem engine_inv (hw : parts_tree_async_global.instanceOk axes_tree_async_global w)
    (h : (polylogAsync.runProgram w.team).agents = w.team)
    (h0 : e.conf 0 = parts_tree_async_global.initialConf w (polylogAsync.runProgram w.team) h)
    (hok : parts_tree_async_global.execOk axes_tree_async_global w h e) (t : ℕ) :
    ∀ i, (e.conf t i).1.1 =
        nodeOf w (rt w) ((sA w (JE e h) t).pos (w.labels (Fin.cast h i))) ∧
      rd (lightE e t i) =
        (w.labels (Fin.cast h i), regA w (JE e h) (w.labels (Fin.cast h i)) t) := by
  classical
  have hnf : NoFaults (e.viewAs true) := hok.1
  have hlab : Function.Injective w.labels := hw.2.1
  have hJ := JE_sub (e := e) h
  induction t with
  | zero =>
    intro i
    have h0i := congrFun h0 i
    have hr : parts_tree_async_global.initial.ok w.start := hw.2.2.2.2.1
    unfold lightE
    rw [h0i]
    exact ⟨hr _ _, rfl⟩
  | succ t ih =>
    intro i
    obtain ⟨p1, p2⟩ := ih i
    by_cases ha : i ∈ e.sched t
    swap
    · have hn : w.labels (Fin.cast h i) ∉ JE e h t := fun h' => ha ((mem_JE hlab h).1 h')
      have hc := engine_idle t i (hnf t i) ha
      rw [pos_stay hn, reg_off hn]
      unfold lightE at p2 ⊢
      rw [hc]; exact ⟨p1, p2⟩
    have hl : w.labels (Fin.cast h i) ∈ JE e h t := (mem_JE hlab h).2 ha
    obtain ⟨s1, s2⟩ := engine_step t i (hnf t i) ha
    have hlights : (Finset.univ.image fun a => rd (lightE e t a)) = mA w (JE e h) t := by
      ext x
      simp only [mA, Kw, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨Fin.cast h a, ((ih a).2).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨Fin.cast h.symm a, (ih _).2⟩
    have hout : outV rule w.D (viewE e t i) =
        rule (w.G.degree (nodeOf w (rt w) ((sA w (JE e h) t).pos (w.labels (Fin.cast h i)))))
          (arr w (nodeOf w (rt w) ((sA w (JE e h) t).pos (w.labels (Fin.cast h i)))))
          (w.labels (Fin.cast h i)) (regA w (JE e h) (w.labels (Fin.cast h i)) t)
          (mA w (JE e h) t) := by
      unfold outV
      rw [lights_viewE, hlights, ← p1]
      have p2' : rd (viewE e t i).own = _ := p2
      rw [p2']
      rfl
    obtain ⟨r1, r2⟩ := rule_spec hJ t hl _ (fun _ => rfl)
    rw [s1, s2, hout, p1, p2]
    exact ⟨r2.symm, by rw [r1]⟩

/-- **Every admitted run explores after at most `bnd w` moves**, for every fair schedule. -/
theorem explores (hw : parts_tree_async_global.instanceOk axes_tree_async_global w)
    (h : (polylogAsync.runProgram w.team).agents = w.team)
    (htime : parts_tree_async_global.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_async_global.initialConf w (polylogAsync.runProgram w.team) h)
    (hok : parts_tree_async_global.execOk axes_tree_async_global w h e) :
    ∃ T, MobilityMatters.Specs.TeamExploresBy (agentPosition e) T ∧
      moves (a := polylogAsync.runAlgorithm w.team) e T ≤ bnd w := by
  classical
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  have hlab : Function.Injective w.labels := hw.2.1
  have hJ := JE_sub (e := e) h
  have hfair : ∀ t, ∃ t' ≥ t, JE e h t' ≠ ∅ := by
    intro t
    obtain ⟨t', ht, ha⟩ := htime (Fin.cast h.symm ⟨0, w.hteam⟩) t
    exact ⟨t', ht, Finset.ne_empty_of_mem ((mem_JE hlab h).2 ha)⟩
  have hex := exists_closed htree hlab hJ hfair
  refine ⟨Nat.find hex, ?_, ?_⟩
  · intro v
    obtain ⟨p, hp, rfl⟩ := nodeOf_surj (r := rt w) htree v
    have hv := (sA_good hJ _).complete Kw_nonempty (Nat.find_spec hex) hp
    obtain ⟨t, ht, l, hl, rfl⟩ := sA_visited _ hJ p hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hl
    exact ⟨t, ht, Fin.cast h.symm a, (engine_inv hw h h0 hok t _).1⟩
  · rw [JE_card hlab h, ← sA_tm fun t ht => Nat.find_min hex ht]
    exact tm_bnd htree hlab hJ _

/-- On a tree of depth `0` the only node is visited at the start. -/
theorem explores_zero (hw : parts_tree_async_global.instanceOk axes_tree_async_global w)
    (h : (polylogAsync.runProgram w.team).agents = w.team)
    (h0 : e.conf 0 = parts_tree_async_global.initialConf w (polylogAsync.runProgram w.team) h)
    (hok : parts_tree_async_global.execOk axes_tree_async_global w h e) (hd : depth w = 0) :
    MobilityMatters.Specs.TeamExploresBy (agentPosition e) 0 := by
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  intro v
  obtain ⟨p, hp, rfl⟩ := nodeOf_surj (r := rt w) htree v
  have h1 := (tree_chT htree).depth p hp
  have hp0 : p = [] := List.length_eq_zero_iff.1 (by omega)
  subst hp0
  exact ⟨0, le_rfl, Fin.cast h.symm ⟨0, w.hteam⟩, (engine_inv hw h h0 hok 0 _).1⟩

end

/-- **The registers are bounded** on every instance, over all schedules: the history stops when the
map is complete. -/
theorem regBounded {w : GraphAgentInstance}
    (hw : parts_tree_async_global.instanceOk axes_tree_async_global w) :
    parts_tree_async_global.RegBoundedOn axes_tree_async_global w
      (polylogAsync.runProgram w.team) := by
  refine (((RG_finite (w := w) hw.2.2.2.2.2.1).image Nat.size).subset ?_).bddAbove
  rintro _ ⟨r, ⟨h, e, t, i, -, h0, hok, -, -, rfl⟩, rfl⟩
  have h1 := congrArg Prod.snd (engine_inv hw h h0 hok t i).2
  refine ⟨_, reg_mem hw.2.2.2.2.2.1 hw.2.1 (JE_sub (e := e) h) (w.labels (Fin.cast h i)) t, ?_⟩
  exact congrArg Nat.size h1.symm

/-- The one-node, one-robot instance `oneInst` is an admitted instance of the variant: `parts_tree_async_global.instanceOk axes_tree_async_global oneInst`. -/
theorem oneInst_ok : parts_tree_async_global.instanceOk axes_tree_async_global oneInst := by
  have hc : (⊥ : SimpleGraph (Fin 1)).Connected :=
    SimpleGraph.connected_iff_exists_forall_reachable _ |>.2
      ⟨0, fun v => by rw [Subsingleton.elim v 0]⟩
  refine ⟨(le_rfl : 1 ≤ 1), fun a b _ => Subsingleton.elim (α := Fin 1) a b,
    fun i => by show 0 < 1 + 0; omega, ⟨le_rfl, le_rfl, fun _ => rfl⟩, fun a b => rfl, ?_,
    fun _ => hc, fun _ _ _ h => h.symm, (by first | exact trivial | exact le_rfl),
    inferInstanceAs (Countable (Fin 1)), rfl, trivial⟩
  exact ⟨hc, SimpleGraph.isAcyclic_bot⟩

/-! ## The rows -/

/-- The program gives every overhead that is, up to a constant, at least `k D Q²` on the trees of
positive depth. -/
theorem overhead (f : GraphAgentInstance → ℕ) (C : ℕ)
    (hf : ∀ w, depth w ≠ 0 → bnd w ≤ 2 * w.n + C * f w + C) :
    MoveOverhead model_tree_async_global (measuresAt axes_tree_async_global (by decide) true)
      f := by
  let ua : parts_tree_async_global.UniformAlgo := ⟨polylogAsync, fun h => absurd h (by decide)⟩
  refine ⟨ua, ⟨oneInst, (composeU_admits _ _ _ _ ua _).2 oneInst_ok⟩, C, ?_⟩
  intro w hadm
  have hw : parts_tree_async_global.instanceOk axes_tree_async_global w :=
    (composeU_admits _ _ _ _ ua _).1 hadm
  have hag : (polylogAsync.runProgram w.team).agents = w.team := Nat.max_eq_right w.hteam
  refine ⟨⟨hag, ⟨fun h => absurd h (by decide), regBounded hw⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h e htime h0 hok => ?_⟩, ?_⟩
  · obtain ⟨T, hT, -⟩ := explores hw h htime h0 hok
    exact ⟨T, hT⟩
  · show moveBound axes_tree_async_global (polylogAsync.runAlgorithm w.team) w hag
      (2 * w.n + C * f w + C)
    intro e htime _ h0 hok
    by_cases hd : depth w = 0
    · refine ⟨0, explores_zero hw hag h0 hok hd, ?_⟩
      have : moves e 0 = 0 := by simp [moves]
      rw [this]; exact Nat.zero_le _
    · obtain ⟨T, hT, hm⟩ := explores hw hag htime h0 hok
      exact ⟨T, hT, hm.trans (hf w hd)⟩

/-- On an instance `w` of positive depth (`hd : depth w ≠ 0`), the move bound `bnd w` is at most `2 * w.n + 22464001 * (w.team * depth w * Nat.log2 (max 2 w.team) ^ 2)`. -/
theorem bnd_le (w : GraphAgentInstance) (hd : depth w ≠ 0) :
    bnd w ≤ 2 * w.n + 22464001 * (w.team * depth w * Nat.log2 (max 2 w.team) ^ 2) := by
  have h0 : 1 ≤ depth w := Nat.one_le_iff_ne_zero.2 hd
  have h1 : 1 ≤ Nat.log2 (max 2 w.team) ^ 2 := Nat.one_le_pow _ _ (one_le_log _)
  have h2 : w.team * qq w.team ^ 2 * (depth w + 2) ≤
      w.team * (576 * Nat.log2 (max 2 w.team) ^ 2) * (3 * depth w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (qq_sq_le _)) (by omega)
  have h3 : w.team * (576 * Nat.log2 (max 2 w.team) ^ 2) * (3 * depth w) =
      1728 * (w.team * depth w * Nat.log2 (max 2 w.team) ^ 2) := by ring
  have h4 : w.team * 1 * 1 ≤ w.team * depth w * Nat.log2 (max 2 w.team) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h0) h1
  unfold bnd
  omega

/-- For every natural number `n`, `n ^ 2 ≤ 2 * 2 ^ n`. -/
theorem sq_le_two_pow (n : ℕ) : n ^ 2 ≤ 2 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> norm_num
    · rw [pow_succ 2 n]; nlinarith

/-- `log² k ≤ 4 k` for a team `k ≥ 1`. -/
theorem log_sq_le {k : ℕ} (hk : 1 ≤ k) : Nat.log2 (max 2 k) ^ 2 ≤ 4 * k := by
  have h1 := sq_le_two_pow (Nat.log2 (max 2 k))
  have h2 : 2 ^ Nat.log2 (max 2 k) ≤ max 2 k := by
    rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self _ (by omega)
  omega

end Async

open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

/-- **Row `obligation_Cosson2026Polylog_tree_async_global_2`** ([Cosson2026Polylog] Theorem 1.1,
p. 2): for every fair schedule that activates one robot at a time, a team of `k` robots explores
every tree with `n` nodes and depth `D` in `2 n + O(k D log² k)` moves. -/
theorem obligation_Cosson2026Polylog_tree_async_global_2_at_model :
    Claims.collaborative_exploration.obligation_Cosson2026Polylog_tree_async_global_2_at_model :=
  Async.overhead (fun w => w.team * depth w * Nat.log2 (max 2 w.team) ^ 2) 22464001
    fun w hd => (Async.bnd_le w hd).trans (Nat.le_add_right _ _)

/-- **Row `obligation_Cosson2024Potential_tree_async_global_1`** ([Cosson2024Potential] Theorem 4.1,
p. 18): `2 n + O(k² D)` moves, from the bound of the row above and `log² k ≤ 4 k`. -/
theorem obligation_Cosson2024Potential_tree_async_global_1_at_model :
    Claims.collaborative_exploration.obligation_Cosson2024Potential_tree_async_global_1_at_model := by
  refine Async.overhead (fun w => w.team ^ 2 * depth w) (22464001 * 4) fun w hd => ?_
  have h1 := Async.bnd_le w hd
  have h2 : w.team * depth w * Nat.log2 (max 2 w.team) ^ 2 ≤ w.team * depth w * (4 * w.team) :=
    Nat.mul_le_mul_left _ (Async.log_sq_le w.hteam)
  have h3 : w.team * depth w * (4 * w.team) = 4 * (w.team ^ 2 * depth w) := by ring
  show Async.bnd w ≤ 2 * w.n + 22464001 * 4 * (w.team ^ 2 * depth w) + 22464001 * 4
  omega

end MobilityMatters.Survey.CollaborativeExploration.Rows.Polylog
