module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# Transfer of claims along resource-preserving model simulations

A `ModelSimulation M N` says that every algorithm of the model `M` can be run as an algorithm
of the model `N`, with explicit maps:

* `alg : M.Algo → N.Algo` turns an algorithm of `M` into one of `N`;
* `world : N.World → M.World` reads an instance of `N` as an instance of `M`.

The obligations are those a `Claim` reads: an instance that the simulating algorithm admits is
read as an instance the source algorithm admits (`admits_pull`); an algorithm that admits some
instance of `M` is simulated by one that admits some instance of `N` (`witness`, the inhabitation
guard of `Claim`); meeting the goal transfers (`solves`); the agents, colours, memory and time
are **preserved exactly** (`agents_eq`, `colours_eq`, `bits_eq`, `time_eq`) and a uniform time
bound transfers (`timeBounded`).  Because the measures are equal, every kind of bound
(`atMost`, `atLeast`, `bigO`, `exact`, `finite`, `impossible`) transfers, read on `N` through
`world` (`Bound.comap`).  No bound is weakened.

This is technique glue: it proves no survey row and gives no row credit.

| source | Lean name | status |
|---|---|---|
| (glue) pulling a bound back along an instance map, and its preservation | `Bound.comap`, `Bound.holds_comap`, `Bound.holds_of_eq`, `Bound.comap_id`, `Bound.comap_comp` | PROVED |
| (glue) a resource-preserving simulation of models | `ModelSimulation` | DEFINED |
| (glue) the time bound of a claim transfers | `ModelSimulation.timeHolds` | PROVED |
| (glue) the transfer theorem for `Claim` | `ModelSimulation.claim_transfer` | PROVED |
| (glue) reverse impossibility: an open question of `N` is one of `M` | `ModelSimulation.question_transfer` | PROVED |
| (glue) identity simulation and its transfer | `ModelSimulation.id`, `ModelSimulation.claim_transfer_id` | PROVED |
| (glue) composition of simulations and two-step transfer | `ModelSimulation.comp`, `ModelSimulation.claim_transfer_comp`, `ModelSimulation.question_transfer_comp` | PROVED |
| (glue) restriction: transfer of `ClaimOn` to the pulled-back class, and simulation into `N.excluding Q` | `ModelSimulation.claimOn_transfer`, `ModelSimulation.claimOn_transfer_of_claim`, `ModelSimulation.toExcluding`, `ModelSimulation.claim_transfer_excluding` | PROVED |
-/

namespace MobilityMatters.Techniques.Transfer

open MobilityMatters.Formalization

/-! ## Pulling bounds back along an instance map -/

/-- A bound on the instances `W`, read on the instances `V` through `g : V → W`: the bounding
functions are composed with `g`; constant bounds are unchanged. -/
def Bound.comap {V W : Type _} (g : V → W) : Bound W → Bound V
  | .atMost f => .atMost (fun v => f (g v))
  | .atLeast f => .atLeast (fun v => f (g v))
  | .bigO f => .bigO (fun v => f (g v))
  | .exact n => .exact n
  | .finite => .finite
  | .impossible => .impossible

/-- **Every kind of bound is preserved** by reading the measure through `g`. -/
theorem Bound.holds_comap {V W : Type _} (g : V → W) {b : Bound W} {μ : W → ℕ}
    (h : b.holds μ) : (Bound.comap g b).holds (fun v => μ (g v)) := by
  cases b with
  | atMost f => exact fun v => h (g v)
  | atLeast f => exact fun v => h (g v)
  | bigO f =>
    obtain ⟨C, hC⟩ := h
    exact ⟨C, fun v => hC (g v)⟩
  | exact n => exact fun v => h (g v)
  | finite => trivial
  | impossible => exact h

/-- A bound holds of equal measures. -/
theorem Bound.holds_of_eq {W : Type _} {b : Bound W} {μ ν : W → ℕ} (h : b.holds μ)
    (e : μ = ν) : b.holds ν := e ▸ h

@[simp] theorem Bound.comap_id {W : Type _} (b : Bound W) : Bound.comap (fun w : W => w) b = b := by
  cases b <;> rfl

theorem Bound.comap_comp {U V W : Type _} (g : V → W) (g' : U → V) (b : Bound W) :
    Bound.comap g' (Bound.comap g b) = Bound.comap (fun u => g (g' u)) b := by
  cases b <;> rfl

/-! ## Simulations of models -/

/-- **A resource-preserving simulation of the model `M` in the model `N`.** -/
structure ModelSimulation (M N : Model) where
  /-- the algorithm of `N` that runs an algorithm of `M` -/
  alg : M.Algo → N.Algo
  /-- an instance of `N`, read as an instance of `M` -/
  world : N.World → M.World
  /-- an instance the simulating algorithm admits is read as one the source algorithm admits -/
  admits_pull : ∀ a w, N.admits (alg a) w → M.admits a (world w)
  /-- the admitted witness: a source algorithm with an admitted instance is simulated by an
  algorithm with an admitted instance -/
  witness : ∀ a, (∃ v, M.admits a v) → ∃ w, N.admits (alg a) w
  /-- correctness: meeting the goal on the read instance means meeting it on the instance -/
  solves : ∀ a w, N.admits (alg a) w → M.Solves a (world w) → N.Solves (alg a) w
  /-- the agents are preserved -/
  agents_eq : ∀ a, N.agents (alg a) = M.agents a
  /-- the colours are preserved -/
  colours_eq : ∀ a, N.colours (alg a) = M.colours a
  /-- the memory is preserved on every instance -/
  bits_eq : ∀ a w, N.bits (alg a) w = M.bits a (world w)
  /-- the time is preserved on every instance -/
  time_eq : ∀ a w, N.time (alg a) w = M.time a (world w)
  /-- a uniform time bound transfers on admitted instances -/
  timeBounded : ∀ a w, N.admits (alg a) w → M.timeBounded a (world w) → N.timeBounded (alg a) w

namespace ModelSimulation

variable {M N P : Model}

/-- The time bound of a claim transfers along a simulation. -/
theorem timeHolds (s : ModelSimulation M N) {t : Bound M.World} {a : M.Algo}
    (h : TimeHolds M t a) : TimeHolds N (Bound.comap s.world t) (s.alg a) := by
  cases t <;>
  first
  | trivial
  | exact ⟨Bound.holds_of_eq (Bound.holds_comap s.world h.1)
        (funext fun w => (s.time_eq a w).symm),
      fun w hw => s.timeBounded a w hw (h.2 _ (s.admits_pull a w hw))⟩

/-- **The transfer theorem.**  A claim of `M` gives the claim of `N` with every bound read
through the instance map; the witness algorithm is the simulating algorithm. -/
theorem claim_transfer (s : ModelSimulation M N) {a c b t : Bound M.World}
    (h : Claim M a c b t) :
    Claim N (Bound.comap s.world a) (Bound.comap s.world c) (Bound.comap s.world b)
      (Bound.comap s.world t) := by
  obtain ⟨alg, ha, hc, hb, ht, hw, hs⟩ := h
  exact ⟨s.alg alg,
    Bound.holds_of_eq (Bound.holds_comap s.world ha) (funext fun _ => (s.agents_eq alg).symm),
    Bound.holds_of_eq (Bound.holds_comap s.world hc) (funext fun _ => (s.colours_eq alg).symm),
    Bound.holds_of_eq (Bound.holds_comap s.world hb) (funext fun w => (s.bits_eq alg w).symm),
    s.timeHolds ht, s.witness alg hw,
    fun w hw' => s.solves alg w hw' (hs _ (s.admits_pull alg w hw'))⟩

/-- **Reverse impossibility.**  If `N` has no algorithm within the pulled-back bounds, neither
has `M`. -/
theorem question_transfer (s : ModelSimulation M N) {a c b t : Bound M.World}
    (h : Question N (Bound.comap s.world a) (Bound.comap s.world c) (Bound.comap s.world b)
      (Bound.comap s.world t)) : Question M a c b t :=
  fun hc => h (s.claim_transfer hc)

/-! ## Identity and composition -/

/-- The identity simulation of a model in itself. -/
protected def id (M : Model) : ModelSimulation M M where
  alg a := a
  world w := w
  admits_pull _ _ h := h
  witness _ h := h
  solves _ _ _ h := h
  agents_eq _ := rfl
  colours_eq _ := rfl
  bits_eq _ _ := rfl
  time_eq _ _ := rfl
  timeBounded _ _ _ h := h

/-- The identity simulation transfers a claim to itself. -/
theorem claim_transfer_id {a c b t : Bound M.World} (h : Claim M a c b t) :
    Claim M a c b t := by
  simpa [ModelSimulation.id] using (ModelSimulation.id M).claim_transfer h

/-- The composition of a simulation of `M` in `N` and one of `N` in `P`. -/
def comp (s : ModelSimulation M N) (s' : ModelSimulation N P) : ModelSimulation M P where
  alg a := s'.alg (s.alg a)
  world w := s.world (s'.world w)
  admits_pull a w hw := s.admits_pull a _ (s'.admits_pull _ w hw)
  witness a h := s'.witness _ (s.witness a h)
  solves a w hw hs := s'.solves _ w hw (s.solves a _ (s'.admits_pull _ w hw) hs)
  agents_eq a := (s'.agents_eq _).trans (s.agents_eq a)
  colours_eq a := (s'.colours_eq _).trans (s.colours_eq a)
  bits_eq a w := (s'.bits_eq _ w).trans (s.bits_eq a _)
  time_eq a w := (s'.time_eq _ w).trans (s.time_eq a _)
  timeBounded a w hw hb := s'.timeBounded _ w hw (s.timeBounded a _ (s'.admits_pull _ w hw) hb)

/-- Transfer along a composition is the two-step transfer. -/
theorem claim_transfer_comp (s : ModelSimulation M N) (s' : ModelSimulation N P)
    {a c b t : Bound M.World} (h : Claim M a c b t) :
    Claim P (Bound.comap s'.world (Bound.comap s.world a))
      (Bound.comap s'.world (Bound.comap s.world c))
      (Bound.comap s'.world (Bound.comap s.world b))
      (Bound.comap s'.world (Bound.comap s.world t)) := by
  simp only [Bound.comap_comp]
  exact (s.comp s').claim_transfer h

/-- Reverse impossibility along a composition. -/
theorem question_transfer_comp (s : ModelSimulation M N) (s' : ModelSimulation N P)
    {a c b t : Bound M.World}
    (h : Question P (Bound.comap s'.world (Bound.comap s.world a))
      (Bound.comap s'.world (Bound.comap s.world c))
      (Bound.comap s'.world (Bound.comap s.world b))
      (Bound.comap s'.world (Bound.comap s.world t))) : Question M a c b t :=
  fun hc => h (s.claim_transfer_comp s' hc)

/-! ## Restriction -/

/-- **Restricted transfer.**  A claim of `M` on the class `Q` gives the claim of `N` on the
pulled-back class, provided an admitted instance of the class is simulated by an admitted
instance whose reading lies in the class. -/
theorem claimOn_transfer (s : ModelSimulation M N) {Q : M.World → Prop} {a c b t : Bound M.World}
    (hQ : ∀ alg v, M.admits alg v → Q v → ∃ w, N.admits (s.alg alg) w ∧ Q (s.world w))
    (h : ClaimOn M Q a c b t) :
    ClaimOn N (fun w => Q (s.world w)) (Bound.comap s.world a) (Bound.comap s.world c)
      (Bound.comap s.world b) (Bound.comap s.world t) := by
  obtain ⟨alg, ha, hc, hb, ht, ⟨v, hv, hQv⟩, hs⟩ := h
  exact ⟨s.alg alg,
    Bound.holds_of_eq (Bound.holds_comap s.world ha) (funext fun _ => (s.agents_eq alg).symm),
    Bound.holds_of_eq (Bound.holds_comap s.world hc) (funext fun _ => (s.colours_eq alg).symm),
    Bound.holds_of_eq (Bound.holds_comap s.world hb) (funext fun w => (s.bits_eq alg w).symm),
    s.timeHolds ht, hQ alg v hv hQv,
    fun w hw hQw => s.solves alg w hw (hs _ (s.admits_pull alg w hw) hQw)⟩

/-- A claim of `M` restricted to a class: the claim of `N` on the pulled-back class. -/
theorem claimOn_transfer_of_claim (s : ModelSimulation M N) {Q : M.World → Prop}
    {a c b t : Bound M.World}
    (hQ : ∀ alg v, M.admits alg v → Q v → ∃ w, N.admits (s.alg alg) w ∧ Q (s.world w))
    (h : Claim M a c b t) (hin : ∀ alg, (∃ v, M.admits alg v) → ∃ v, M.admits alg v ∧ Q v) :
    ClaimOn N (fun w => Q (s.world w)) (Bound.comap s.world a) (Bound.comap s.world c)
      (Bound.comap s.world b) (Bound.comap s.world t) := by
  obtain ⟨alg, ha, hc, hb, ht, hw, hs⟩ := h
  exact s.claimOn_transfer hQ ⟨alg, ha, hc, hb, ht, hin alg hw, fun w hw' _ => hs w hw'⟩

/-- **Restricting the target.**  A simulation of `M` in `N` is one in `N.excluding Q` when each
simulated algorithm with an admitted instance has an admitted instance satisfying `Q`. -/
def toExcluding (s : ModelSimulation M N) (Q : N.Algo → N.World → Prop)
    (hQ : ∀ a, (∃ v, M.admits a v) → ∃ w, N.admits (s.alg a) w ∧ Q (s.alg a) w) :
    ModelSimulation M (N.excluding Q) where
  alg := s.alg
  world := s.world
  admits_pull a w hw := s.admits_pull a w hw.1
  witness a h := hQ a h
  solves a w hw hs := ⟨s.solves a w hw.1 hs, hw.2⟩
  agents_eq := s.agents_eq
  colours_eq := s.colours_eq
  bits_eq := s.bits_eq
  time_eq := s.time_eq
  timeBounded a w hw hb := s.timeBounded a w hw.1 hb

/-- A claim of `M` transfers to the restricted target `N.excluding Q`. -/
theorem claim_transfer_excluding (s : ModelSimulation M N) (Q : N.Algo → N.World → Prop)
    (hQ : ∀ a, (∃ v, M.admits a v) → ∃ w, N.admits (s.alg a) w ∧ Q (s.alg a) w)
    {a c b t : Bound M.World} (h : Claim M a c b t) :
    Claim (N.excluding Q) (Bound.comap s.world a) (Bound.comap s.world c)
      (Bound.comap s.world b) (Bound.comap s.world t) :=
  (s.toExcluding Q hQ).claim_transfer h

end ModelSimulation

end MobilityMatters.Techniques.Transfer

