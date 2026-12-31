module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# Per-instance, `Ω`, `Θ` and time lower-bound shapes

Split from `Formalization/Framework.lean` on 12 Nov 2026 so that a family depends only on the
shapes it uses; `Framework.lean` imports every part.  A new shape goes into a new small file,
never into `Framework/Core.lean`.
-/

namespace MobilityMatters.Formalization

/-- **A per-instance lower bound on one measure, with the others fixed**: every algorithm
that uses at most `a` agents and at most `c` colours fails in every admitted instance in which
it uses less than `b` of the measure `μ`.  This is the per-instance shape of a bound of the
kind "with `f + 2` robots, one colour does not suffice"; as for `Needs`, the survey's uniform
reading is `QuestionOn` with the bounds `a`, `c` and the bound on `μ` in their slots. -/
def NeedsWith (M : Model) (a c : Bound M.World) (μ : M.Algo → M.World → ℕ) (b : ℕ) : Prop :=
  ∀ alg : M.Algo,
    Bound.holds a (fun _ => M.agents alg) → Bound.holds c (fun _ => M.colours alg) →
    ∀ w : M.World, M.admits alg w → μ alg w < b → ¬ M.Solves alg w

/-- **The Ω-shape of a lower bound of the survey**, on a measure that depends on the
instance (the time, the memory): no algorithm that meets the goal in every instance has
its measure below a fixed fraction of `f` from some size on.  Concretely: for every such
algorithm there is a constant `c > 0` and, for every `N`, an instance `w` of size at
least `N`, **admitted** for the algorithm, on which the measure is at least `f w / c` up to
an additive constant, i.e. `f w ≤ c · μ + c` (repair of 1 November 2026, see
`NeedsOmega.of_admitted`).  (The constant
multiplies the measure, not `f`: with `c` a natural number, `c · f ≤ μ` would force
`μ ≥ f` and claim more than an `Ω`.)

This is the survey's own reading of `Ω(f)`: the bound holds up to a constant, in the worst
case over the instances of the family, and on instances of arbitrarily large size.  The
constant is what makes the shape an `Ω` and not an exact bound: `Ω(n^2)` does not say that
the measure is `n^2`, but that it is at least a fixed positive fraction of `n^2`.  The
size is what makes it a bound on a *family* of instances and not on one instance.

The shape is the one of a *worst-case* bound, and not the eventual one (`∃ c > 0, ∃ N,
∀ w, size w ≥ N → f w ≤ c · μ alg w`), which would ask the bound to hold on every large
instance.  The survey's `Ω(n^2) moves` says that some instances of the family need `n^2`
moves, and not that all of them do. -/
def NeedsOmega (M : Model) (μ : M.Algo → M.World → ℕ) (f : M.World → ℕ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w : M.World, M.admits alg w ∧ M.size w ≥ N ∧
      f w ≤ c * μ alg w + c

/-- **A time lower bound `Ω(f)`** (4 Nov 2026): `NeedsOmega` for the time measure, in which an
algorithm without a uniform time bound on the witness (`¬ M.timeBounded`, time `∞`) meets the
bound.  Before, such an algorithm had the junk time `0`, which falsified every `Ω` time lower
bound under an adversary with unbounded choices (asynchrony, crashes, Byzantine agents). -/
def NeedsOmegaTime (M : Model) (f : M.World → ℕ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w : M.World, M.admits alg w ∧ M.size w ≥ N ∧
      (¬ M.timeBounded alg w ∨ f w ≤ c * M.time alg w + c)

/-- The time `Ω`-shape follows from `NeedsOmega` on the time measure. -/
theorem NeedsOmegaTime.of_needsOmega {M : Model} {f : M.World → ℕ}
    (h : NeedsOmega M (fun alg w => M.time alg w) f) : NeedsOmegaTime M f := by
  intro alg hsol
  obtain ⟨c, hc, hN⟩ := h alg hsol
  exact ⟨c, hc, fun N => let ⟨w, h1, h2, h3⟩ := hN N; ⟨w, h1, h2, Or.inr h3⟩⟩

/-- **A constant time lower bound** (4 Nov 2026): `Needs` for the time measure, an unbounded
time counting as at least any bound. -/
def NeedsTime (M : Model) (b : ℕ) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, M.admits alg w → M.timeBounded alg w →
    M.time alg w < b → ¬ M.Solves alg w

/-- The constant time lower bound follows from `Needs` on the time measure. -/
theorem NeedsTime.of_needs {M : Model} {b : ℕ} (h : Needs M (fun alg w => M.time alg w) b) :
    NeedsTime M b :=
  fun alg w ha _ hlt => h alg w ha hlt

/-- **A worst-case time lower bound** (4 Nov 2026): an algorithm meeting the goal everywhere
takes at least `f w` on some instance -- or has no uniform time bound there. -/
def AtLeastTime (M : Model) (f : M.World → ℕ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) →
    ∃ w : M.World, ¬ M.timeBounded alg w ∨ f w ≤ M.time alg w

/-- The worst-case time lower bound follows from its junk-time form. -/
theorem AtLeastTime.of_le {M : Model} {f : M.World → ℕ}
    (h : ∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, f w ≤ M.time alg w) :
    AtLeastTime M f := by
  intro alg hsol
  obtain ⟨w, hw⟩ := h alg hsol
  exact ⟨w, Or.inr hw⟩

/-- **The repaired Ω-shape follows from an admitted bound without slack.**  The
repair of 1 November 2026 added the additive constant (`f ≤ c · μ + c`, the standard
`Ω`: before it, a one-agent dispersion algorithm of time `0` refuted `Ω(k)` for the
shape alone) and required the witness to be **admitted** (before it, an instance the
algorithm is not run on could serve as the witness). -/
theorem NeedsOmega.of_admitted {M : Model} {μ : M.Algo → M.World → ℕ} {f : M.World → ℕ}
    (h : ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
      ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w : M.World, M.admits alg w ∧ M.size w ≥ N ∧
        f w ≤ c * μ alg w) :
    NeedsOmega M μ f := by
  intro alg hsol
  obtain ⟨c, hc, hw⟩ := h alg hsol
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨w, ha, hs, hf⟩ := hw N
  exact ⟨w, ha, hs, Nat.le_add_right_of_le hf⟩

/-- **The Ω-shape of a lower bound of the survey**, on a measure that does not depend on
the instance (the number of agents, the number of colours): there is a constant `c > 0`
such that an algorithm that meets the goal in an instance `w` needs at least `f w / c` of
the measure in it (`f w ≤ c · μ`).

The measure of the model does not depend on the instance, so the worst-case reading of
`NeedsOmega` cannot be used here: it would say that the number of agents or of colours
grows with the instance, which the model cannot express.  This is the per-instance reading
instead, with the constant of an `Ω`. -/
def NeedsOmegaEach (M : Model) (μ : M.Algo → M.World → ℕ) (f : M.World → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ alg : M.Algo, ∀ w : M.World,
    M.admits alg w → c * μ alg w < f w → ¬ M.Solves alg w

/-- **An exact lower bound is an Ω-bound.**  If every algorithm that meets the goal
everywhere needs at least `f w` on instances of every size, the Ω-shape holds with the
constant `1`.  (The converse fails: `Ω(f)` allows the measure to be any fixed fraction of
`f`.) -/
theorem NeedsOmega.of_exact (M : Model) (μ : M.Algo → M.World → ℕ) (f : M.World → ℕ)
    (h : ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
      ∀ N : ℕ, ∃ w : M.World, M.admits alg w ∧ M.size w ≥ N ∧ f w ≤ μ alg w) :
    NeedsOmega M μ f := by
  intro alg hsol
  refine ⟨1, Nat.zero_lt_one, fun N => ?_⟩
  obtain ⟨w, ha, hw, hle⟩ := h alg hsol N
  exact ⟨w, ha, hw, by omega⟩

/-- **A model in which the Ω-shape is satisfied.**  The instances are the sizes `n`, the
only algorithm meets the goal in every one of them, and it takes `n` rounds in the
instance of size `n`. -/
def linearModel : Model where
  assumptions := []
  World := ℕ
  Algo := Unit
  goal _ _ := True
  Solves _ _ := True
  team _ := 1
  size w := w
  edges _ := 0
  degree _ := 0
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time _ w := w

/-- **The Ω-shape is not vacuous.**  In the model `linearModel` the time of the algorithm is
at least `Ω(n)`, with the constant `1`: the instance of size `n` needs `n` rounds. -/
theorem linearModel_needsOmega :
    NeedsOmega linearModel (fun alg w => linearModel.time alg w) (fun w => w) := by
  intro alg _
  refine ⟨1, Nat.zero_lt_one, fun N => ?_⟩
  refine ⟨N, trivial, le_rfl, ?_⟩
  simp [linearModel]

/-- **The Θ-shape of a tightness of the survey**: the claim of the best result -- with the
bounds `a`, `c`, `b` and `t` on the number of agents, the number of colours, the memory
and the time -- together with the `Ω` lower bound on the measure `μ`.

The survey's `Θ(f)` is exactly this: the measure is `f` up to a constant factor, both
ways.  The upper half is the `O(f)` bound of the result (`Bound.bigO f`) and the lower
half is the `Ω(f)` bound of the survey (`NeedsOmega M μ f`). -/
def ThetaBound (M : Model) (a c b t : Bound M.World) (μ : M.Algo → M.World → ℕ)
    (f : M.World → ℕ) : Prop :=
  Claim M a c b t ∧ NeedsOmega M μ f

/-- **Tightness of the time** (4 Nov 2026): the claim, and the time lower bound read with
unbounded time meeting it (`NeedsOmegaTime`). -/
def ThetaBoundTime (M : Model) (a c b t : Bound M.World) (f : M.World → ℕ) : Prop :=
  Claim M a c b t ∧ NeedsOmegaTime M f

/-- The time tightness follows from `ThetaBound` on the time measure. -/
theorem ThetaBoundTime.of_thetaBound {M : Model} {a c b t : Bound M.World} {f : M.World → ℕ}
    (h : ThetaBound M a c b t (fun alg w => M.time alg w) f) : ThetaBoundTime M a c b t f :=
  ⟨h.1, NeedsOmegaTime.of_needsOmega h.2⟩

/-! ### The Ω-shape of a bound that holds on infinitely many instances -/

/-- **The Ω-shape of a lower bound that the survey states "for infinitely many `n`"**, on a
measure that does not depend on the instance (the number of agents): there is a constant
`c > 0` and, for every `N`, an instance `w` of size at least `N` on which every admitted
algorithm with `c · μ < f w` fails -- while some algorithm with `c · μ < f w` is admitted on
`w` (the smaller values exist on the witness).

This is the faithful reading of "`Ω(log n)` robots, for infinitely many `n`"
([Flocchini2013Ring], Theorem 4.1: the rings of `lcm(1, …, m)` nodes): the bound is a
property of each witness instance (an algorithm built for it fails as well), and of the
witnesses only.  `NeedsOmegaEach` asks for it on **every** instance, which is false as soon as
some instance needs few agents (seventeen robots explore every prime ring of more than
seventeen nodes); `NeedsOmega` is the worst-case reading of a measure that depends on the
instance, and on a constant measure it only says that no algorithm meets the goal everywhere.

*Not trivially true*: the clause `∃ alg, M.admits alg w ∧ c * μ alg w < f w` rules out the
witnesses on which no algorithm below the bound is admitted.  *Not trivially false*: it holds
in `needModel`, in which the instance `n` needs `n` agents (`needModel_needsOmegaOften`), and it
fails in a model in which some algorithm meets the goal everywhere
(`NeedsOmegaOften.not_of_solves_everywhere`). -/
def NeedsOmegaOften (M : Model) (μ : M.Algo → M.World → ℕ) (f : M.World → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w : M.World, N ≤ M.size w ∧
    (∃ alg : M.Algo, M.admits alg w ∧ c * μ alg w < f w) ∧
    ∀ alg : M.Algo, M.admits alg w → c * μ alg w < f w → ¬ M.Solves alg w

/-- **A model in which the instance `n` needs `n` agents**: an algorithm is a team, it meets the
goal in the instance `n` when it has at least `n` agents. -/
def needModel : Model where
  assumptions := []
  World := ℕ
  Algo := ℕ
  goal k n := n ≤ k
  Solves k n := n ≤ k
  team _ := 0
  size n := n
  edges _ := 0
  degree _ := 0
  agents k := k
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0

/-- **The Ω-shape on infinitely many instances is satisfiable**: in `needModel` the number of
agents is `Ω(n)`, with the constant `1`, on every instance of positive size. -/
theorem needModel_needsOmegaOften :
    NeedsOmegaOften needModel (fun alg _ => needModel.agents alg) (fun w => needModel.size w) := by
  refine ⟨1, Nat.one_pos, fun N => ⟨N + 1, ?_, ⟨(0 : ℕ), trivial, ?_⟩, ?_⟩⟩
  · show N ≤ N + 1
    omega
  · show 1 * 0 < N + 1
    omega
  · intro (alg : ℕ) _ hlt hs
    have hlt' : 1 * alg < N + 1 := hlt
    have hs' : N + 1 ≤ alg := hs
    omega

/-- **The Ω-shape on infinitely many instances fails where a solver of bounded measure
exists**: if an algorithm admitted on every instance meets the goal in every instance with a
measure of at most `K`, and `f` grows without bound with the size, then on the large witnesses
the algorithm is below the bound and would have to fail. -/
theorem NeedsOmegaOften.not_of_solves_everywhere {M : Model} {μ : M.Algo → M.World → ℕ}
    {f : M.World → ℕ} (alg : M.Algo) (K : ℕ) (hK : ∀ w, μ alg w ≤ K)
    (hadm : ∀ w, M.admits alg w) (hsol : ∀ w, M.Solves alg w)
    (hf : ∀ B : ℕ, ∃ N : ℕ, ∀ w : M.World, N ≤ M.size w → B < f w) :
    ¬ NeedsOmegaOften M μ f := by
  rintro ⟨c, -, hN⟩
  obtain ⟨N, hNf⟩ := hf (c * K)
  obtain ⟨w, hw, -, hall⟩ := hN N
  have hlt : c * μ alg w < f w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left c (hK w)) (hNf w hw)
  exact hall alg (hadm w) hlt (hsol w)

/-- **`linearModel` has a solver of bounded measure** (one agent meets the goal in every
instance), so the Ω-shape on infinitely many instances fails there for the bound `f = size`. -/
theorem linearModel_not_needsOmegaOften :
    ¬ NeedsOmegaOften linearModel (fun alg _ => linearModel.agents alg)
      (fun w => linearModel.size w) :=
  NeedsOmegaOften.not_of_solves_everywhere () 1 (fun _ => le_rfl) (fun _ => trivial)
    (fun _ => trivial) (fun B => ⟨B + 1, fun w hw => by
      show B < w
      have : B + 1 ≤ w := hw
      omega⟩)

end MobilityMatters.Formalization
