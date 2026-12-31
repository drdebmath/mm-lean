module

public import MobilityMatters.Survey.Gathering.ThreeColourGeometry
public import Mathlib.Analysis.Convex.Between

@[expose] public section

/-!
# Nakai, Sudo and Wada's three-colour ASYNC gathering, for three robots: the rule

`proof/gathering-lights-async.md` §8.  [Nakai2021Asynchronous] Algorithm 4
(3-color-Gather-in-ASYNC) read on **three robots**, in global coordinates: the outcome (new colour,
destination) of a robot's *Compute* on a snapshot `cf` (positions and colours S = 0, M = 1, E = 2
of the three robots, the robot itself included).

* not on one line (`OnLine`): SIM-for-Unfair (Algorithm 1) around **ElectOneLDS** (Algorithm 2) on a
  triangle: an equilateral triangle → every robot to the centre; otherwise the robot at the far end
  of the **rightmost minimum edge** moves to its right end (chirality: the counter-clockwise order of
  the vertices; edge `i` joins vertex `i` to its counter-clockwise successor, and its right end, seen
  from inside, is vertex `i`; of two consecutive minimum edges only the first in counter-clockwise
  order is contracted);
* on one line: **LUMI-Gather-in-ASYNC** (Algorithm 5), the colour-configuration cases of the
  pseudocode as read in `search/plane-async/nakai_replay.py` (`lumi`).

The pseudocode does not say which endpoint a robot at the exact midpoint takes in `SS+S` (line 8);
the bit `tb` stands for the robot's frame-dependent choice.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters.Plane
open MobilityMatters.Variants.Gathering.ThreeColourWitness

/-- A snapshot of the three robots: positions and colours. -/
abbrev Cf := Fin 3 → P × Fin 3

def cS : Fin 3 := 0
def cM : Fin 3 := 1
def cE : Fin 3 := 2

/-! ## Orientation, the triangle -/

/-- The cross product of two vectors of the plane. -/
def cross (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Twice the signed area of the triangle `a b c` (positive: counter-clockwise). -/
def orient (a b c : P) : ℝ := cross (b - a) (c - a)

/-- The three robots are on one line (possibly on fewer than three points). -/
def OnLine (cf : Cf) : Prop := orient (cf 0).1 (cf 1).1 (cf 2).1 = 0

/-- The counter-clockwise successor of a vertex. -/
noncomputable def nx (cf : Cf) (i : Fin 3) : Fin 3 := if 0 < orient (cf 0).1 (cf 1).1 (cf 2).1 then i + 1 else i - 1

/-- The counter-clockwise predecessor of a vertex. -/
noncomputable def pv (cf : Cf) (i : Fin 3) : Fin 3 := if 0 < orient (cf 0).1 (cf 1).1 (cf 2).1 then i - 1 else i + 1

/-- The length of edge `i` (from vertex `i` to its successor). -/
noncomputable def len (cf : Cf) (i : Fin 3) : ℝ := dist (cf i).1 (cf (nx cf i)).1

/-- Edge `i` is a minimum edge. -/
def IsMinE (cf : Cf) (i : Fin 3) : Prop := ∀ j, len cf i ≤ len cf j

/-- Edge `i` is contracted: a minimum edge whose predecessor is not one. -/
def Chosen (cf : Cf) (i : Fin 3) : Prop := IsMinE cf i ∧ ¬ IsMinE cf (pv cf i)

/-- The triangle is equilateral. -/
def Equi (cf : Cf) : Prop := len cf 0 = len cf 1 ∧ len cf 1 = len cf 2

/-- The centre of the triangle. -/
noncomputable def centroid (cf : Cf) : P := (1 / 3 : ℝ) • ((cf 0).1 + (cf 1).1 + (cf 2).1)

/-- **ElectOneLDS** on a triangle: the destination of robot `i`. -/
noncomputable def electDest (cf : Cf) (i : Fin 3) : P :=
  if Equi cf then centroid cf
  else if Chosen cf (pv cf i) then (cf (pv cf i)).1 else (cf i).1

/-- Some robot shows colour `k`. -/
def Has (cf : Cf) (k : Fin 3) : Prop := ∃ j, (cf j).2 = k

/-- **SIM-for-Unfair around ElectOneLDS** (Algorithm 1). -/
noncomputable def simTri (cf : Cf) (i : Fin 3) : Fin 3 × P :=
  if ¬ Has cf cM ∧ ¬ Has cf cE then
    (if electDest cf i ≠ (cf i).1 then (cM, electDest cf i) else ((cf i).2, (cf i).1))
  else if Has cf cS ∧ ¬ Has cf cE then (cM, (cf i).1)
  else if ¬ Has cf cS ∧ Has cf cM then (cE, (cf i).1)
  else if ¬ Has cf cM then (cS, (cf i).1)
  else ((cf i).2, (cf i).1)

/-! ## The line -/

/-- The occupied points. -/
noncomputable def occ (cf : Cf) : Finset P := Finset.univ.image fun j => (cf j).1

/-- The colours shown at the point `x`. -/
noncomputable def colsAt (cf : Cf) (x : P) : Finset (Fin 3) :=
  (Finset.univ.filter fun j => (cf j).1 = x).image fun j => (cf j).2

/-- The endpoints: occupied points strictly between no two occupied points. -/
noncomputable def ends (cf : Cf) : Finset P :=
  (occ cf).filter fun x => ¬ ∃ y ∈ occ cf, ∃ z ∈ occ cf, Sbtw ℝ y x z

/-- The inner occupied points. -/
noncomputable def innerPts (cf : Cf) : Finset P := occ cf \ ends cf

/-- The midpoint of the segment. -/
noncomputable def mid (cf : Cf) : P := centre (ends cf)

/-- The number of points showing colour `c`. -/
noncomputable def num (cf : Cf) (c : Fin 3) : ℕ := ((occ cf).filter fun x => c ∈ colsAt cf x).card

/-- The colours shown. -/
noncomputable def colset (cf : Cf) : Finset (Fin 3) := Finset.univ.image fun j => (cf j).2

/-- The point showing E (the gathering point, when there is one). -/
noncomputable def pE (cf : Cf) : P := centre ((occ cf).filter fun x => cE ∈ colsAt cf x)

/-- The endpoints nearest to `x`. -/
noncomputable def nearSet (cf : Cf) (x : P) : Finset P :=
  (ends cf).filter fun e => ∀ e' ∈ ends cf, dist x e ≤ dist x e'

/-- **The nearest endpoint** of robot `i`; at a tie (the exact midpoint) the bit `tb` chooses. -/
noncomputable def pn (cf : Cf) (i : Fin 3) (tb : Bool) : P :=
  if h : (nearSet cf (cf i).1).Nonempty then
    (if tb then h.choose else (2 : ℝ) • centre (nearSet cf (cf i).1) - h.choose)
  else (cf i).1

/-- **LUMI-Gather-in-ASYNC** (Algorithm 5) on a line: new colour and destination. -/
noncomputable def lumi (cf : Cf) (i : Fin 3) (tb : Bool) : Fin 3 × P :=
  let own := (cf i).1
  let oc := (cf i).2
  let k := (occ cf).card
  let isEnd := own ∈ ends cf
  if colset cf = {cS} then
    (if k = 1 then (oc, own) else if k = 2 then (cM, mid cf)
      else if isEnd then (oc, own) else (oc, pn cf i tb))
  else if colset cf = {cS, cM} then
    (if num cf cS = 1 then (if oc = cS then (cE, own) else (oc, own))
      else if num cf cS = 2 ∧ (∀ x ∈ occ cf, cS ∈ colsAt cf x → x ∈ ends cf) ∧ oc = cS then
        (cM, mid cf)
      else if 2 ≤ num cf cS ∧ oc = cS then (cM, own)
      else (oc, own))
  else if colset cf = {cS, cE} then
    (if k = 2 then (if oc = cE then (cS, own) else (oc, own))
      else if k = 3 ∧ ∀ x ∈ innerPts cf, colsAt cf x = {cE} then
        (if 1 < num cf cE ∧ isEnd ∧ oc = cE then (cS, own)
          else if (∀ x ∈ ends cf, colsAt cf x = {cS}) ∧ oc = cS then (cM, own)
          else (oc, own))
      else (oc, own))
  else if colset cf = {cM} then (cE, own)
  else if colset cf = {cM, cE} then
    (if num cf cE = 1 ∧ 2 ≤ k then (if own ≠ pE cf then (oc, pE cf) else (oc, own))
      else if oc = cM then (cE, own) else (oc, own))
  else if colset cf = {cE} then
    (if k = 1 then (oc, own) else if k = 2 then (cS, own)
      else if ∀ x ∈ innerPts cf, x = mid cf then (if isEnd then (cS, own) else (oc, own))
      else if isEnd then (oc, own) else (oc, mid cf))
  else
    (if ((occ cf).filter fun x => cS ∈ colsAt cf x ∨ cE ∈ colsAt cf x).card = 1 ∧ oc = cS then
        (cE, own)
      else if k = 3 ∧ (∀ x ∈ innerPts cf, colsAt cf x = {cE}) ∧ isEnd ∧ oc = cS ∧
          (∀ x ∈ ends cf, cE ∉ colsAt cf x) then (cM, own)
      else (oc, own))

/-- **Algorithm 4** (3-color-Gather-in-ASYNC) for three robots: the outcome of robot `i`'s
*Compute* on the snapshot `cf`. -/
noncomputable def out4 (cf : Cf) (i : Fin 3) (tb : Bool) : Fin 3 × P :=
  if OnLine cf then lumi cf i tb else simTri cf i

end MobilityMatters.Survey.Gathering.Nakai
