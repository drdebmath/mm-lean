module

@[expose] public section

/-!
# Soundness of the boolean `walk` check, abstracted over the configuration type

The certificate checkers of `RingRRFive` and `RingRRUC.FullSmall` (3-, 4- and 5-ring) each define a
Boolean `walk` ("no configuration of the next `f` rounds is gathered and every rule answer is
given") and prove that it implies the run is never gathered.  The proof does not depend on the
configuration type, only on the unfolding equation of `walk`, the one-step rule of the run and the
soundness of the partial step.  This file proves it once; each file keeps its own `walk_sound` as a
thin application.

| source | Lean name | status |
| --- | --- | --- |
| shared proof of `walk_sound` (Navarra2025Oblivious, Theorem III.2/III.3 certificates) | `walk_sound_generic` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- **Generic `walk` soundness.**  If `walk (f+1) t c` holds, then `c` is not gathered, the
partial step `stepP t c` is given and `walk f` holds from its result, then no configuration of the
next `f` rounds of `run` is gathered. -/
theorem walk_sound_generic {C : Type} (Gath : C → Prop) (gB : C → Bool)
    (hgB : ∀ c, Gath c → gB c = true) (stepP : Nat → C → Option C) (stepR : Nat → C → C)
    (hstep : ∀ t c c', stepP t c = some c' → stepR t c = c')
    (walk : Nat → Nat → C → Bool)
    (hw : ∀ f t c, walk (f + 1) t c = true →
      gB c = false ∧ ∃ c', stepP t c = some c' ∧ walk f (t + 1) c' = true)
    (run : Nat → C → Nat → C) (hrun0 : ∀ t c, run t c 0 = c)
    (hrunS : ∀ t c i, run t c (i + 1) = run (t + 1) (stepR t c) i) :
    ∀ (f t : Nat) (c : C), walk f t c = true → ∀ i < f, ¬ Gath (run t c i) := by
  intro f
  induction f with
  | zero => intro t c _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ f ih =>
    intro t c h i hi
    obtain ⟨hg, c', hst, hs⟩ := hw f t c h
    cases i with
    | zero =>
      intro hgc
      rw [hrun0] at hgc
      rw [hgB c hgc] at hg; exact Bool.noConfusion hg
    | succ i =>
      rw [hrunS, hstep t c c' hst]
      exact ih (t + 1) c' hs i (by omega)

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
