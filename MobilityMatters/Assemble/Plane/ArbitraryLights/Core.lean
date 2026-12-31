module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-! # Type layer for arbitrary initial lights (moved verbatim from PlaneArbitraryLights). -/

namespace MobilityMatters.Assemble.PlaneArbitraryLights

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane

/-- Initial colours are natural numbers, interpreted in the program's palette. -/
structure LightWorld where
  base : PlaneWorld
  initial : Fin base.1 → ℕ

/-- Read an instance colour in a nonempty palette. Oblivious robots have no light. -/
def lightOfNat (a : LightAccess) (c : ℕ) (fallback : planeLight a c) (n : ℕ) :
    planeLight a c := by
  cases a with
  | none => exact ()
  | own => exact ⟨n % c, Nat.mod_lt _ (Nat.zero_lt_of_lt fallback.isLt)⟩
  | others => exact ⟨n % c, Nat.mod_lt _ (Nat.zero_lt_of_lt fallback.isLt)⟩
  | both => exact ⟨n % c, Nat.mod_lt _ (Nat.zero_lt_of_lt fallback.isLt)⟩

/-- Every external-light colour is representable by the instance. -/
theorem lightOfNat_others (c : ℕ) (fallback x : Fin c) :
    lightOfNat .others c fallback x.val = x := by
  apply Fin.ext
  simp [lightOfNat, Nat.mod_eq_of_lt x.isLt]

/-- Every full-light colour is representable by the instance. -/
theorem lightOfNat_both (c : ℕ) (fallback x : Fin c) :
    lightOfNat .both c fallback x.val = x := by
  apply Fin.ext
  simp [lightOfNat, Nat.mod_eq_of_lt x.isLt]

/-- Every assignment of external-light colours is represented by some instance input. -/
theorem represents_others {k c : ℕ} (fallback : Fin c) (assignment : Fin k → Fin c) :
    ∃ codes : Fin k → ℕ, ∀ i, lightOfNat .others c fallback (codes i) = assignment i :=
  ⟨fun i => (assignment i).val, fun i => lightOfNat_others c fallback (assignment i)⟩

/-- Every assignment of full-light colours is represented by some instance input. -/
theorem represents_both {k c : ℕ} (fallback : Fin c) (assignment : Fin k → Fin c) :
    ∃ codes : Fin k → ℕ, ∀ i, lightOfNat .both c fallback (codes i) = assignment i :=
  ⟨fun i => (assignment i).val, fun i => lightOfNat_both c fallback (assignment i)⟩

/-- The run starts at the instance's positions and independently chosen colours. -/
def initialConf (axes : PlaneAxes) (alg : PlaneAlgo axes k) (w : LightWorld)
    (h : w.base.1 = k) : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory) :=
  fun i => ((w.base.2.start (Fin.cast h.symm i),
    lightOfNat axes.memory.access alg.c alg.initLight (w.initial (Fin.cast h.symm i))), alg.init)


end MobilityMatters.Assemble.PlaneArbitraryLights
