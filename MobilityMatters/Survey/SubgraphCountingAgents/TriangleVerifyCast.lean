module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastGather
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastBroadcast
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastCorrect
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastBound

@[expose] public section

/-!
# the convergecast/broadcast phase of the verify phase (hub task #2307 split)

[Chand2026Triangle] §IV: for the size guess `N = 2 ^ j`, from build data satisfying `EpInv` and
sound check flags at dispersed homes, convergecast the AND of the flags by depth slots
`d = N, …, 1` (children visit their parent, who counts them), let each root decide, and
broadcast the decision by depth slots `d = 1, …, N`; the verdict is common and a `SpanTree` when
not `none`; exactly `len j` rounds.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV | `exists_castCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyCast

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts

/-- **The convergecast/broadcast phase** ([Chand2026Triangle] §IV): a common verdict, a
`SpanTree` when not `none`, never `none` when every flag is raised. -/
theorem exists_castCert :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ)
      (out : ∀ D, TMem 1 D → Option (Option (Fin D) × ℕ)) (C : ℕ),
      CastCert rule len out C := by
  refine ⟨TriangleCastSlot.castRule, TriangleCastSlot.castLen, TriangleCastSlot.castOut, 128, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      decide
    · have hpow : 1 ≤ j ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hj)
      have hle : 2 ^ j ≤ 2 ^ j * j ^ 2 := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ j) hpow
      unfold TriangleCastSlot.castLen
      omega
  · intro j w k R dat flag hn hbij hinv hchk h0
    obtain ⟨s, hgFrames, hh, hs, hS, hup⟩ := TriangleCastGather.cast_gather_run R dat flag hbij hinv h0
    obtain ⟨final, hbFrames, hhome, hfinal, hcounts, hdown⟩ :=
      TriangleCastBroadcast.cast_broadcast_run R dat s hbij hinv hh hs (fun i => (hS i).2.1)
    have hD := TriangleCastBound.cast_degree_pos w R.hconn hn
    have hmem (t : ℕ) (ht : t ≤ TriangleCastSlot.castLen j) (i : Fin k) :
        Nat.size (R.lt t i).reg ≤ 128 * (w.D * (j + Nat.log2 w.n)) + 128 := by
      have hframe : ∃ m e, TriangleCastSlot.CastFrame R dat t m e ∧ ∀ a, (m a).count ≤ k := by
        by_cases hg : t ≤ 2 * 2 ^ j
        · exact hgFrames t hg
        · obtain ⟨m, e, hf, hc⟩ := hbFrames t (Nat.lt_of_not_ge hg) ht
          exact ⟨m, e, hf, fun a => (hc a).trans_le (hS a).1⟩
      obtain ⟨m, e, hf, hc⟩ := hframe
      rw [hf i]
      change Nat.size (TriangleCastSlot.castReg (MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts.epCode
        (dat i)) t (m i)) ≤ _
      exact TriangleCastBound.cast_register_bound j w.D w.n t _ (m i).count (m i).acc (m i).ok hD hn ht
        ((hc i).trans (Nat.le_of_eq R.hkn))
        (epCode_size_le w (R.pos 0) R.lab dat hinv R.hkn R.hlabk i)
    obtain ⟨hcommon, hcomplete⟩ :=
      TriangleCastCorrect.cast_forest_correct w (R.pos 0) R.lab dat flag (fun i => (s i).acc) (fun i => (final i).ok)
        (fun i => (s i).count) hn R.hconn hbij R.hlab hinv hchk (fun i => (hS i).2.2)
        (by
          intro i L d p hd hlt
          obtain ⟨ha, hc⟩ := hup i L d p hd hlt
          refine ⟨ha, hc.trans ?_⟩
          rfl) hdown
    have hout (i : Fin k) :
        TriangleCastSlot.castOut w.D (R.lt (TriangleCastSlot.castLen j) i) =
          (if (final i).ok then some (TriangleCastSlot.castPar (dat i), (s i).count) else none) := by
      rw [hfinal i, TriangleCastSlot.cast_out_light, hcounts i]
    refine ⟨hmem, fun i => congrFun hhome i, ?_, ?_⟩
    · rcases hcommon with hnone | ⟨htree, hall⟩
      · exact Or.inl (fun i => by simpa [hnone i] using hout i)
      · refine Or.inr ⟨fun i => (dat i).bind (fun x => x.2.2), fun i => (s i).count, htree, ?_⟩
        intro i
        simpa [TriangleCastSlot.castPar, hall i] using hout i
    · intro hf i
      simp [hout, hcomplete hf i]

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyCast
