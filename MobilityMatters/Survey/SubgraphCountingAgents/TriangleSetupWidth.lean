module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleWidthGather
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleWidthBroadcast

@[expose] public section

/-!
# a common ID width by tree convergecast and timed broadcast

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV | `exists_widthCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupWidth

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases

/-- The rules and labels are unchanged when taking a suffix of a synchronous run. -/
def widthSuffix {rule : TRule 1}
    {w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance} {k : ℕ}
    (R : PhaseRun rule w k) (r : ℕ) : PhaseRun rule w k where
  pos t := R.pos (r + t)
  lt t := R.lt (r + t)
  hstep t i := by simpa only [Nat.add_assoc] using R.hstep (r + t) i
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 i := by
    simp only [Nat.add_zero]
    induction r with
    | zero => exact R.label0 i
    | succ t ih =>
      rw [(R.hstep t i).2]
      exact ih
  hkn := R.hkn
  hconn := R.hconn

theorem exists_widthCert :
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ), WidthCert rule ready C := by
  obtain ⟨broadcast, ready, Cb, hstay, hquiet, hbroadcast⟩ :=
    TriangleWidthBroadcast.exists_widthBroadcast
  obtain ⟨gather, Cg, hgather⟩ := TriangleWidthGather.exists_widthGather
  obtain ⟨hdispatch, hgather⟩ := hgather broadcast hstay
  refine ⟨gather broadcast, ready, Cg + Cb, ?_⟩
  intro w k R par nch hn hhome htree hinit
  obtain ⟨r, hr, B, mask, hB, hprefix, hreturn, hpreready, hmask, hports, hreg⟩ :=
    hgather w k R par nch hn hhome htree hinit
  let S := widthSuffix R r
  have hstart : S.pos 0 = R.pos 0 := by
    funext i
    change R.pos (r + 0) i = R.pos 0 i
    simpa only [Nat.add_zero] using hreturn i
  have hSreg : ∀ i, ∃ p : Fin w.D, S.lt 0 i =
      ⟨⟨some p, 0⟩, some (S.lab i),
        2 * Nat.pair (mask i) (if par i = none then Nat.pair B w.n else 0) + 1⟩ := by
    simpa only [S, widthSuffix, Nat.add_zero] using hreg
  obtain ⟨hsBound, s, hs, hsHome, hsQuiet, hsReady⟩ :=
    hbroadcast (gather broadcast) hdispatch w k S par nch B mask hn
      (hstart.symm ▸ hhome) (hstart.symm ▸ htree) hB hmask
      (by simpa only [S, widthSuffix, Nat.add_zero] using hports) hSreg
  refine ⟨?_, r + s, ?_, B, hB, ?_, ?_, ?_⟩
  · intro t i
    have hbound : Nat.size (R.lt t i).reg ≤ Cg * (w.D * Nat.log2 w.n) + Cg ∨
        Nat.size (R.lt t i).reg ≤ Cb * (w.D * Nat.log2 w.n) + Cb := by
      by_cases ht : t ≤ r
      · exact Or.inl (hprefix t ht i)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ t)
        exact Or.inr (hsBound d i)
    rw [Nat.add_mul]
    omega
  · rw [Nat.add_mul]
    omega
  · intro i
    exact (hsHome i).trans (congrFun hstart i)
  · intro t ht i
    by_cases htr : t < r
    · exact hquiet w.D (R.lt t i) (hpreready t htr i)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ t)
      exact hsQuiet d (by omega) i
  · exact hsReady

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupWidth
