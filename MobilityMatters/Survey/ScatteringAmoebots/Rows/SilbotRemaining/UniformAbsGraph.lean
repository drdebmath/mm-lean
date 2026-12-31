module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbstract
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCheck
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsSymm
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCase1
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCase2
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCase3
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCase4
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCase5

@[expose] public section

/-!
# The uniform SILBOT candidate: the abstract Reserve/Commit graph of an interacting start (hub #3150 piece, research core of #2005)

| Source | Lean | Status |
| --- | --- | --- |
| #3150 route, brief (a),(c) | `reach_good`, `reach_rank`, `reach_sink_settled` | PROVED (abstract graph; via the sorry-free #3156 pieces `UniformAbsCheck`, `UniformAbsSymm`, `UniformAbsCase1`–`UniformAbsCase5`) |

`graphOK_all`: a start without an adjacent pair is a sink (`calm_graphOK`); an interacting
start reduces by symmetry (`graphOK_of_normal`) to particle 0 with frame `⟨0, false⟩`,
head 0 at the origin and one of the ten frame pairs of `frameCases`, each proved in one of
the case files.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
open MobilityMatters.Assemble.Matter MobilityMatters.Matter

/-- The abstract graph of every start satisfying the hypotheses of #3156. -/
theorem graphOK_all (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node) (hs : Start h0) :
    GraphOK o h0 := by
  by_cases hi : Interacting h0
  · refine graphOK_of_normal ?_ o h0 hs hi
    intro o h0 ho0 hmem h00 hs hi
    simp only [frameCases, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact graphOK_AA o h0 ho0 h1 h2 h00 hs hi
    · exact graphOK_AB o h0 ho0 h1 h2 h00 hs hi
    · exact graphOK_AC o h0 ho0 h1 h2 h00 hs hi
    · exact graphOK_AD o h0 ho0 h1 h2 h00 hs hi
    · exact graphOK_BB o h0 ho0 h1 h2 h00 hs hi
    · exact graphOK_BC o h0 ho0 h1 h2 h00 hs hi
    · exact graphOK_BD o h0 ho0 h1 h2 h00 hs hi
    · exact graphOK_CC o h0 ho0 h1 h2 h00 hs hi
    · exact graphOK_CD o h0 ho0 h1 h2 h00 hs hi
    · exact graphOK_DD o h0 ho0 h1 h2 h00 hs hi
  · exact calm_graphOK o h0 hs hi

theorem reach_good (n : ℕ) (hn : n = 3) (o : Fin n → LocalOrientation) (h0 : Fin n → Node)
    (hdist : ∀ i j, i ≠ j → h0 i ≠ h0 j)
    (hnear : ∀ i j k : Fin n, i ≠ j → k ≠ i → k ≠ j → lattice.Adj (h0 i) (h0 j) →
      ∃ x ∈ [h0 i, h0 j], lattice.Adj (h0 k) x ∨ ∃ z, lattice.Adj (h0 k) z ∧ lattice.Adj z x)
    (a : AState (Fin n)) (ha : Relation.ReflTransGen (AStep o) ⟨h0, fun _ => none⟩ a) :
    Good a := by
  subst hn
  exact (graphOK_all o h0 ⟨hdist, hnear⟩).1 a ha

theorem reach_rank (n : ℕ) (hn : n = 3) (o : Fin n → LocalOrientation) (h0 : Fin n → Node)
    (hdist : ∀ i j, i ≠ j → h0 i ≠ h0 j)
    (hnear : ∀ i j k : Fin n, i ≠ j → k ≠ i → k ≠ j → lattice.Adj (h0 i) (h0 j) →
      ∃ x ∈ [h0 i, h0 j], lattice.Adj (h0 k) x ∨ ∃ z, lattice.Adj (h0 k) z ∧ lattice.Adj z x) :
    ∃ rank : AState (Fin n) → ℕ, ∀ a b,
      Relation.ReflTransGen (AStep o) ⟨h0, fun _ => none⟩ a → AStep o a b → rank b < rank a := by
  subst hn
  exact (graphOK_all o h0 ⟨hdist, hnear⟩).2.1

theorem reach_sink_settled (n : ℕ) (hn : n = 3) (o : Fin n → LocalOrientation)
    (h0 : Fin n → Node) (hdist : ∀ i j, i ≠ j → h0 i ≠ h0 j)
    (hnear : ∀ i j k : Fin n, i ≠ j → k ≠ i → k ≠ j → lattice.Adj (h0 i) (h0 j) →
      ∃ x ∈ [h0 i, h0 j], lattice.Adj (h0 k) x ∨ ∃ z, lattice.Adj (h0 k) z ∧ lattice.Adj z x)
    (a : AState (Fin n)) (ha : Relation.ReflTransGen (AStep o) ⟨h0, fun _ => none⟩ a)
    (hsink : ∀ b, ¬ AStep o a b) : Settled a := by
  subst hn
  exact (graphOK_all o h0 ⟨hdist, hnear⟩).2.2 a ha hsink

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
