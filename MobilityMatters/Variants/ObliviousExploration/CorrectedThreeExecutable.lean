module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThree

@[expose] public section

/-!
# Executable representation of the corrected-three program

The finite decoder enumerates bounded gap triples and compares the entire native
view, including malformed and tower views. The canonical rule table is reused.
The pointwise and program equalities below transfer any established property of the
canonical program; they do not establish additional exploration correctness.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (c), not linked to a generated row. It gives an executable decoder equal to `CorrectedThree.program`, and is used only by `Survey.ObliviousExploration.ExecutableRepairedWitness`. Neither module is reachable from the library root; this one is allowlisted in `scripts/unreachable_allowlist.txt`. The generated rows of the corrected program are proved without this file (see `CorrectedThree`).
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable

open MobilityMatters.Assemble.GraphRobots

/-- Compare all `n` native view entries using their natural-number representatives. -/
def sameOnRing (n : ℕ) (v w : RingView n) : Bool :=
  (List.range n).all fun i => decide (v (i : ZMod n) = w (i : ZMod n))

/-- For a positive ring size, the finite comparison is equality of full views. -/
theorem sameOnRing_eq_true_iff {n : ℕ} (hn : 0 < n) (v w : RingView n) :
    sameOnRing n v w = true ↔ v = w := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  constructor
  · intro h
    funext x
    have hall : ∀ i ∈ List.range n, v (i : ZMod n) = w (i : ZMod n) := by
      simpa [sameOnRing] using h
    have hx := hall x.val (List.mem_range.mpr (ZMod.val_lt x))
    simpa using hx
  · intro h
    subst w
    simp [sameOnRing]

open MobilityMatters.Variants.ObliviousExploration.CorrectedThree

/-- A constructive implementation of the canonical three-point reading. -/
def readingExec {n : ℕ} (g : Gaps n) : RingView n :=
  fun x => if x = 0 ∨ x = ((g.first + 1 : ℕ) : ZMod n) ∨
    x = ((g.first + g.middle + 2 : ℕ) : ZMod n) then 1 else 0

/-- The constructive three-point reading `readingExec g` equals the canonical `reading g` for every gap triple `g`; the two definitions agree pointwise on all nodes. -/
theorem readingExec_eq_reading {n : ℕ} (g : Gaps n) : readingExec g = reading g := by
  funext x
  simp only [readingExec, reading]

/-- Enumerate all bounded triples, retaining precisely those with the required total. -/
def gaps (n : ℕ) : List (Gaps n) :=
  (List.range n).flatMap fun a =>
    (List.range n).flatMap fun b =>
      (List.range n).filterMap fun c =>
        if h : a + b + c + 3 = n then some ⟨a, b, c, h⟩ else none

/-- Completeness of the enumeration: every gap triple `g : Gaps n` occurs in the finite list `gaps n`, since its three gaps are below `n` and sum with 3 to `n`. -/
theorem mem_gaps {n : ℕ} (g : Gaps n) : g ∈ gaps n := by
  have ht := g.total
  simp only [gaps, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨g.first, by omega, g.middle, by omega, g.last, by omega, ?_⟩
  simp [ht]

/-- Search the finite triples, comparing every actual node of the view. -/
def decodeExec (n : ℕ) (v : RingView n) : Option (Gaps n) :=
  (gaps n).find? fun g => sameOnRing n (readingExec g) v

/-- For a positive ring size `n`, the executable decoder `decodeExec` returns the same result as the canonical `decode` on every view `v`. If a triple matches the view it is found, otherwise both return `none`. -/
theorem decodeExec_eq_decode {n : ℕ} (hn : 0 < n) (v : RingView n) :
    decodeExec n v = decode n v := by
  classical
  unfold decodeExec
  cases he : (gaps n).find? (fun g => sameOnRing n (readingExec g) v) with
  | none =>
    have hnobody : ¬ ∃ g : Gaps n, reading g = v := by
      rintro ⟨g, hg⟩
      have hf := (List.find?_eq_none.mp he) g (mem_gaps g)
      have : sameOnRing n (readingExec g) v = true :=
        (sameOnRing_eq_true_iff hn _ _).mpr (by simpa [readingExec_eq_reading] using hg)
      simp [this] at hf
    simp [decode, hnobody]
  | some g =>
    have hv : reading g = v := by
      have hfind := List.find?_some he
      have := (sameOnRing_eq_true_iff hn _ _).mp hfind
      simpa [readingExec_eq_reading] using this
    rw [← hv, decode_reading]

/-- Executable wrapper: the canonical table is used directly, never copied. -/
def compute (n : ℕ) (v : RingView n) : RingStep :=
  if n < 10 then .stay else
    match decodeExec n v with
    | none => .stay
    | some g => orientedRule n g.first g.middle g.last

/-- For every ring size `n` and view `v`, the executable `compute` equals `CorrectedThree.compute`. Below size 10 both stay, since the canonical rule is `stay` there; otherwise the decoders agree by `decodeExec_eq_decode`. -/
theorem compute_eq (n : ℕ) (v : RingView n) : compute n v = CorrectedThree.compute n v := by
  by_cases h : n < 10
  · have hr (g : Gaps n) : orientedRule n g.first g.middle g.last = .stay := by
      simp [orientedRule, maximalRule, h, flipStep]
    simp only [compute, h, ite_true, CorrectedThree.compute]
    cases decode n v with
    | none => rfl
    | some g => exact (hr g).symm
  · have hn : 0 < n := by omega
    simp only [compute, h, ite_false, decodeExec_eq_decode hn, CorrectedThree.compute]
    rfl

/-- The executable corrected-three program: three robots, all starting at node 0, using the executable `compute`. -/
def program : ObliviousRingProgram where
  robots := 3
  initPos := fun _ _ _ => 0
  compute := compute

/-- The executable program equals the canonical `CorrectedThree.program`: same robots, same initial positions, and `compute` agrees by `compute_eq`. -/
theorem program_eq : program = CorrectedThree.program := by
  unfold program CorrectedThree.program
  congr 1
  funext n v
  exact compute_eq n v

/-- Every established property of the canonical program transfers unchanged. -/
theorem transfer (P : ObliviousRingProgram → Prop) (h : P CorrectedThree.program) :
    P program := by
  simpa only [program_eq] using h

/-- Regression check of the decoder (formerly a `#guard_msgs`/`#eval` check). -/
example : compute 10 (readingExec (⟨0, 2, 5, rfl⟩ : Gaps 10)) =
    MobilityMatters.Assemble.GraphRobots.RingStep.backward := by decide

/-- Regression check: a uniform view stays. -/
example : compute 10 (fun _ => 2) = MobilityMatters.Assemble.GraphRobots.RingStep.stay := by
  decide

/-- Regression check: the empty ring stays. -/
example : compute 0 (fun _ => 2) = MobilityMatters.Assemble.GraphRobots.RingStep.stay := by
  decide

end MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable
