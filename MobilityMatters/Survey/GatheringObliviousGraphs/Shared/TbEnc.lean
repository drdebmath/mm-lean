module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Shared bit/code tables for the hypercube round-robin cube cases

One copy of the bit table `tb`, the encoder `enc` of three bits into a code `0 ... 7`, and the
decoding lemma `tb_enc` that were identical in the eight `HypercubeUPath3ClawSideQ...` files
(`HypercubeUPath3ClawSideQLeafRInnerLassos`, `...QOutPSquareIOnB`, `...QOutPSquareIStay`,
`...QOutPStayIOnB`, `...QOutPStayIStay`, `...QStayPInnerIStayVOnAB`, `...QStayPStayIOnB`,
`...QStayPStayIStay`).  Each file keeps its own local `tb`, `enc` and `tb_enc` names; its `tb_enc`
is now the application `TbEnc.tb_enc` to the definitionally identical local tables.

| Statement | Lean name | Status |
| --- | --- | --- |
| the bits of a code `0 ... 7`: bit `0` is `1`, bit `1` is `2`, bit `2` is `4` | `tb` | DEFINED |
| the code of three bits | `enc` | DEFINED |
| decoding the code of three bits gives the bits back | `tb_enc` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.TbEnc

/-- The bits of a code. -/
def tb : Fin 8 → Fin 3 → Bool :=
  ![![false, false, false], ![true, false, false], ![false, true, false], ![true, true, false],
    ![false, false, true], ![true, false, true], ![false, true, true], ![true, true, true]]

/-- The code of three bits. -/
def enc (v : Fin 3 → Bool) : Fin 8 :=
  ⟨((if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0)) % 8,
    Nat.mod_lt _ (by norm_num)⟩

/-- Decoding the code of three bits gives the bits back (checked on the `8` triples by `decide`). -/
theorem tb_enc : ∀ (v : Fin 3 → Bool) (i : Fin 3), tb (enc v) i = v i := by decide

end MobilityMatters.Survey.GatheringObliviousGraphs.TbEnc
