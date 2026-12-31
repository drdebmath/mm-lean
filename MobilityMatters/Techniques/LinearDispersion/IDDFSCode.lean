module

public import MobilityMatters.Techniques.LinearDispersion.IDDFS
public import Mathlib.Data.Nat.BitIndices

@[expose] public section

/-!
# The record of the ID-DFS walker without the degree bound (hub task 2007, shared with 2006)

`IDDFS.enc D` codes the stack of the walker in base `D + 2`, so its size grows with the degree
bound `D` of the instance (which may exceed `n`), and it keeps the visited labels as a bitmask
(`vis`), which has as many bits as the largest label.  This file gives a code of the same record
that reads neither `D` nor the label space:

* a list of numbers is coded by its largest entry `M` followed by the list in base `M + 2`
  (`lEnc`, `lDec`): self-delimiting, and of `O((length + 1) log M)` bits;
* a bitmask is coded by the list of its bits (`bEnc`, `bDec`, through `Nat.bitIndices`);
* the record is coded field by field with `Nat.pair` (`stEnc`, `stDec`).

Definitions only: the facts (decoding, sizes) are in `IDDFSCodeFacts.lean`.

Moved from `Survey/Dispersion/IDDFSCode.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

namespace MobilityMatters.Survey.Dispersion.IDDFSCode

open MobilityMatters.Survey.Dispersion.IDDFS (St stkEnc stkDec)
open MobilityMatters.Survey.Dispersion.CoverDFS (oe od be bd)

/-- The largest entry of a list (`0` for the empty list). -/
def lmax (l : List ℕ) : ℕ := l.foldr max 0

/-- **A list of numbers**: its largest entry `M`, then the list in base `M + 2`. -/
def lEnc (l : List ℕ) : ℕ := Nat.pair (lmax l) (stkEnc (lmax l) l)

/-- The list a number stands for. -/
def lDec (x : ℕ) : List ℕ := stkDec (Nat.unpair x).1 (Nat.unpair x).2

/-- **A bitmask**, as the list of the indices of its bits. -/
def bEnc (v : ℕ) : ℕ := lEnc v.bitIndices

/-- The bitmask a number stands for. -/
def bDec (x : ℕ) : ℕ := ((lDec x).map (2 ^ ·)).sum

/-- **The record of the walker**, without the degree bound. -/
def stEnc (s : St) : ℕ :=
  Nat.pair (Nat.pair (Nat.pair (be s.set) (be s.par)) (Nat.pair (be s.md) (oe s.rp)))
    (Nat.pair (Nat.pair s.nx (bEnc s.vis)) (lEnc s.stk))

/-- The record a number stands for. -/
def stDec (x : ℕ) : St :=
  let a := (Nat.unpair x).1
  let b := (Nat.unpair x).2
  { set := bd (Nat.unpair (Nat.unpair a).1).1
    par := bd (Nat.unpair (Nat.unpair a).1).2
    md := bd (Nat.unpair (Nat.unpair a).2).1
    rp := od (Nat.unpair (Nat.unpair a).2).2
    nx := (Nat.unpair (Nat.unpair b).1).1
    vis := bDec (Nat.unpair (Nat.unpair b).1).2
    stk := lDec (Nat.unpair b).2 }

/-- The empty list has code `0`. -/
theorem lEnc_nil : lEnc [] = 0 := by
  simp [lEnc, lmax, stkEnc, Nat.pair]

end MobilityMatters.Survey.Dispersion.IDDFSCode
