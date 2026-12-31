module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Shared helpers for the hypercube round-robin `P3` star cases (cleanup batch 08)

One copy of the helper statements that were proved, under the prefixes `si_`, `sw_` and `zp_`, in
`HypercubeUPath3StarIn.lean`, `HypercubeUPath3StarSideWSide.lean`,
`HypercubeUPath3StarSideWStayZSidePOnto.lean`, `HypercubeUPath3StarSideWOutTOntoDStay.lean`,
`HypercubeUPath3StarSideWOutTStayXOntoZToward.lean` and `HypercubeUPath3StarSideWOutTTowardXToY.lean`.
The words `SWd`, the flip `flipR` and the round robin `hcubeRR_schedId` that these statements mention
move here with them (they were identical in all six files).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- The words of `Q_d`. -/
abbrev SWd (d : ℕ) := Fin d → Bool

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem hview_none_eq_ite {d k : ℕ} (c : Fin k → SWd d) (p : SWd d) (π : Equiv.Perm (Fin d))
    (z : SWd d) : hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [this]

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def hcubeRR_actId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

open MobilityMatters.Schedule in
/-- The round robin `0, 1, …, k - 1`. -/
def hcubeRR_schedId (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) :=
  fun t => {hcubeRR_actId k hk t}

open MobilityMatters.Schedule in
/-- The round robin `hcubeRR_schedId` is admitted by the scheduler of `hypercube_rr`: it is
sequential (one robot per round, every robot activated infinitely often) and round robin with the
order `1`. -/
theorem hcubeRR_schedId_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (hcubeRR_schedId k hk) := by
  show IsSequential (hcubeRR_schedId k hk) ∧ RoundRobin (hcubeRR_schedId k hk)
  refine ⟨⟨fun t => ⟨hcubeRR_actId k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({hcubeRR_actId k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [hcubeRR_actId, Nat.add_comm (t * k), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt a.isLt]
  · show ({hcubeRR_actId k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1; ext; simp [hcubeRR_actId, hj]

/-- **A never-gathered execution refutes solving**: if some execution `e` of the rule `u` from the
start `st` is not gathered in any round, then `u` does not solve the instance (the second
component of `hSolves` would make `e` gather). -/
theorem not_hSolves_of_never_gathered {d k : ℕ} {hd : 1 ≤ d} {hk : 1 ≤ k} {st : Fin k → SWd d}
    {u : HRule} (e : HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u)
    (h : ∀ t, ¬ Gathered (e.pos t)) : ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, st⟩ :=
  fun hs => not_gathers_of_forall h (hs.2 e)

/-- Boolean identity: masking a coordinatewise xor of three bits by `A, B, E` is the xor of the
two masked words (checked by `decide`). -/
theorem bool_mask_xor3 : ∀ u1 u2 u3 v1 v2 v3 A B E : Bool,
    xor (xor u1 v1 && A) (xor (xor u2 v2 && B) (xor u3 v3 && E)) =
      xor (xor (u1 && A) (xor (u2 && B) (u3 && E))) (xor (v1 && A) (xor (v2 && B) (v3 && E))) := by
  decide

/-- Boolean identity: masking a coordinatewise xor of four bits by `A, B, E, I` is the xor of the
two masked words (checked by `decide`). -/
theorem bool_mask_xor4 : ∀ u1 u2 u3 u4 v1 v2 v3 v4 A B E I : Bool,
    xor (xor u1 v1 && A) (xor (xor u2 v2 && B) (xor (xor u3 v3 && E) (xor u4 v4 && I))) =
      xor (xor (u1 && A) (xor (u2 && B) (xor (u3 && E) (u4 && I))))
        (xor (v1 && A) (xor (v2 && B) (xor (v3 && E) (v4 && I)))) := by
  decide

/-- Boolean identity: the common bit `Y` cancels, `(Y ⊕ A) ⊕ (Y ⊕ B) = A ⊕ B`. -/
theorem bool_xor_xor_cancel_left : ∀ Y A B : Bool, xor (xor Y A) (xor Y B) = xor A B := by
  decide

/-- Boolean cancellation: `Y ⊕ A = Y ⊕ B` gives `A = B`. -/
theorem bool_xor_left_cancel : ∀ Y A B : Bool, xor Y A = xor Y B → A = B := by decide

/-- The frame word of the node `n` for a robot at `p` with the frame `π`: `n` is the node with
frame word `ζ` iff `ζ j = p (π j) ⊕ n (π j)` for every `j`. -/
theorem eq_hframe_iff {d : ℕ} (p n : SWd d) (π : Equiv.Perm (Fin d)) (ζ : SWd d) :
    n = hframe p π ζ ↔ (fun j => xor (p (π j)) (n (π j))) = ζ := by
  constructor
  · rintro rfl
    funext j
    show xor (p (π j)) (xor (p (π j)) (ζ (π.symm (π j)))) = ζ j
    rw [Equiv.symm_apply_apply]
    cases p (π j) <;> cases ζ j <;> rfl
  · rintro rfl
    funext l
    show n l = xor (p l) (xor (p (π (π.symm l))) (n (π (π.symm l))))
    rw [Equiv.apply_symm_apply]
    cases p l <;> cases n l <;> rfl

/-- The unit frame word `e_j` of a robot at `p` with the frame `π` is `p` with the coordinate
`π j` flipped. -/
theorem hframe_unitW_eq_flipR {d : ℕ} (p : SWd d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hframe p π (unitW j) = flipR p (π j) := by
  funext i
  simp [hframe, unitW, flipR, Equiv.symm_apply_eq]

/-! ## The 4-cube toolkit shared by the three `OutT` files

Local words of the 4-cube spanned at `y` by the coordinates `a, b, e, i`; the three files
`HypercubeUPath3StarSideWOutTOntoDStay`, `…StayXOntoZToward` and `…TowardXToY` open this namespace. -/

namespace Cube4

/-- Local words: the coordinates `a, b, e, i`. -/
abbrev SV := Bool × Bool × Bool × Bool

/-- The coordinates of a local word (`0 = a`, `1 = b`, `2 = e`, `3 = i`). -/
def sw_vc (u : SV) : Fin 4 → Bool := ![u.1, u.2.1, u.2.2.1, u.2.2.2]

/-- Coordinatewise xor. -/
def sw_vx (u v : SV) : SV :=
  (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2.1 v.2.2.1, xor u.2.2.2 v.2.2.2)

/-- The unit local words. -/
def sw_unitV : Fin 4 → SV :=
  ![(true, false, false, false), (false, true, false, false), (false, false, true, false),
    (false, false, false, true)]

/-- The four coordinates. -/
def sw_crd {d : ℕ} (a b e i : Fin d) : Fin 4 → Fin d := ![a, b, e, i]

/-- The embedding of a local word (the difference from `y`). -/
def sw_emb {d : ℕ} (a b e i : Fin d) (u : SV) : SWd d :=
  fun l => xor (u.1 && decide (l = a)) (xor (u.2.1 && decide (l = b))
    (xor (u.2.2.1 && decide (l = e)) (u.2.2.2 && decide (l = i))))

/-- The node `v` of the 4-cube spanned at `y` by `a, b, e, i`. -/
def sw_cN {d : ℕ} (y : SWd d) (a b e i : Fin d) (v : SV) : SWd d :=
  fun l => xor (y l) (sw_emb a b e i v l)

/-- The embedding is additive: the embedding of `u ⊕ v` is the xor of the embeddings. -/
theorem sw_emb_vx {d : ℕ} (a b e i : Fin d) (u v : SV) (l : Fin d) :
    sw_emb a b e i (sw_vx u v) l = xor (sw_emb a b e i u l) (sw_emb a b e i v l) :=
  bool_mask_xor4 u.1 u.2.1 u.2.2.1 u.2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 _ _ _ _

end Cube4

end MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08
