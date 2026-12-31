module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HypercubeRrSched
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HviewNone

@[expose] public section

/-!
# Shared helpers for the hypercube round-robin `P3` claw cases (cleanup batch 07)

One copy of the helper statements that were proved, under the same names, in the
`HypercubeUPath3Claw…` files of the cases `ClawOutQLeafRLeafWStay…`, `ClawOutQStayROntoN…`,
`ClawSideQ…` and `ClawStayQLeafR…` (and the flip lemma of `HypercubeUPath3EndOutHighCOutTFQOutRCentreB`).
The words `Wd`, the flip `flipR`, the round robin `actId`/`schedId`, the directions `dir3` with the
frame `sig`, and the automorphism `gG` that these statements mention move here with them (they were
identical in all those files).

| Statement | Lean name | Status |
| --- | --- | --- |
| the round robin `schedId` is allowed by `axes_hypercube_rr` | `schedId_ok` | PROVED |
| the view without multiplicity detection is an occupancy test | `hviewN` | PROVED |
| a never-gathered execution refutes solving | `not_solves_of` | PROVED |
| the destination of a move in the frame `1` | `hdest_one` | PROVED |
| the view depends only on the occupied nodes | `view_occ` | PROVED |
| `sig` sends the direction `dir3 a b e i` to `dir3 a b e (τ i)` | `sig_dir` | PROVED |
| flipping a coordinate twice gives the word back | `flipR_flipR` | PROVED |
| `gG σ s y` is injective | `gG_inj` | PROVED |
| frames follow `gG` | `hframe_gG` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- The words of `Q_d`. -/
abbrev Wd (d : ℕ) := Fin d → Bool

/-- Flipping the same coordinate twice gives the word back. -/
theorem flipR_flipR {d : ℕ} (y : Wd d) (i : Fin d) : flipR (flipR y i) i = y := by
  funext l; simp [flipR]

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem hviewN {d k : ℕ} (c : Fin k → Wd d) (p : Wd d) (π : Equiv.Perm (Fin d)) (z : Wd d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 :=
  Shared.HviewNone.hview_none c p π z

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def actId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := Shared.HypercubeRrSched.actId k hk t

open MobilityMatters.Schedule in
/-- The round robin `0, 1, …, k - 1`. -/
def schedId (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) := Shared.HypercubeRrSched.schedId k hk

open MobilityMatters.Schedule in
/-- The scheduler of `axes_hypercube_rr` allows `schedId`: it is sequential (one robot per round,
every robot active again after any round) and round robin with the identity as the order. -/
theorem schedId_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (schedId k hk) :=
  Shared.HypercubeRrSched.schedId_ok k hk

/-- An execution `e` that is not gathered in any round (`h`) shows that the rule does not solve
the instance. -/
theorem not_solves_of {d k : ℕ} {hd : 1 ≤ d} {hk : 1 ≤ k} {st : Fin k → Wd d} {u : HRule}
    (e : HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u)
    (h : ∀ t, ¬ Gathered (e.pos t)) : ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, st⟩ :=
  fun hs => not_gathers_of_forall h (hs.2 e)

/-- In the identity frame, the answer `some j` moves the robot at `p` along the coordinate `j`. -/
theorem hdest_one {d : ℕ} (p : Wd d) (j : Fin d) : hdest p 1 (some j) = flipR p j := by
  funext l; rfl

/-- Without multiplicity detection the view depends only on the occupied nodes: two configurations
(of possibly different team sizes) with the same occupied nodes give the same view. -/
theorem view_occ {d k k' : ℕ} (c : Fin k → Wd d) (c' : Fin k' → Wd d) (p : Wd d)
    (π : Equiv.Perm (Fin d)) (h : ∀ w, (∃ r, c r = w) ↔ (∃ r, c' r = w)) :
    hview .none c p π = hview .none c' p π := by
  funext z
  rw [hviewN, hviewN]
  exact if_congr (h _) rfl rfl

/-- The directions `a, b, e`. -/
def dir3 {d : ℕ} (a b e : Fin d) : Fin 3 → Fin d := ![a, b, e]

open Classical in
/-- The frame acting on `a, b, e` as `τ` acts on `0, 1, 2`, and fixing the other coordinates. -/
noncomputable def sig {d : ℕ} {a b e : Fin d} (hinj : Function.Injective (dir3 a b e))
    (τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin d) :=
  τ.extendDomain (Equiv.ofInjective _ hinj)

/-- The frame `sig hinj τ` sends the direction `dir3 a b e i` to `dir3 a b e (τ i)`. -/
theorem sig_dir {d : ℕ} {a b e : Fin d} (hinj : Function.Injective (dir3 a b e))
    (τ : Equiv.Perm (Fin 3)) (i : Fin 3) : sig hinj τ (dir3 a b e i) = dir3 a b e (τ i) := by
  have := Equiv.Perm.extendDomain_apply_image τ (Equiv.ofInjective _ hinj) i
  simpa [sig, Equiv.ofInjective_apply] using this

/-- The automorphism `v ↦ s ⊕ σ (y ⊕ v)` of `Q_d` (it sends `y` to `s`). -/
def gG {d : ℕ} (σ : Equiv.Perm (Fin d)) (s y v : Wd d) : Wd d :=
  fun l => xor (s l) (xor (y (σ.symm l)) (v (σ.symm l)))

/-- The automorphism `gG σ s y` is injective. -/
theorem gG_inj {d : ℕ} (σ : Equiv.Perm (Fin d)) (s y : Wd d) {v w : Wd d}
    (h : gG σ s y v = gG σ s y w) : v = w := by
  funext m
  have := congrFun h (σ m)
  simpa [gG] using this

/-- Frames follow the automorphism: the word `z` of the frame `σ * ρ` at `gG σ s y p` is the image
of the word `z` of the frame `ρ` at `p`. -/
theorem hframe_gG {d : ℕ} (σ ρ : Equiv.Perm (Fin d)) (s y p z : Wd d) :
    hframe (gG σ s y p) (σ * ρ) z = gG σ s y (hframe p ρ z) := by
  funext l
  show xor (xor (s l) (xor (y (σ.symm l)) (p (σ.symm l)))) (z (ρ.symm (σ.symm l))) =
    xor (s l) (xor (y (σ.symm l)) (xor (p (σ.symm l)) (z (ρ.symm (σ.symm l)))))
  simp only [Bool.xor_assoc]

end MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07
