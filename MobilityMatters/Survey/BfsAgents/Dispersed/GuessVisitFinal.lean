module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitPhaseS1
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitFinalS2
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitFinalS3
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitFinalS4

@[expose] public section

/-!
# bfs-agents / dispersed: the last GHS phase of gvProg raises every flag (GuessVisitFinal.lean, gv_final_of) (subtask of hub task 3073)

Proves `GvFinal`: from a good start of an active phase with a single fragment, every flag is raised by the end of the phase.

The proof composes the four stages of the phase ([Chand2025Trees] Alg. 2-6, §4.3), each proved
in its own piece: `gvPhase_s1` (S1: every agent stamped, ids and depths copied down the parent
ports; GuessVisitPhaseS1.lean), `gvFin_s2` (S2: one fragment, no agent opens;
GuessVisitFinalS2.lean), `gvFin_s3` (S3: the convergecast completes at the root below the caps;
GuessVisitFinalS3.lean) and `gvFin_s4` (S4: success decision and broadcast;
GuessVisitFinalS4.lean). Here: the single root `r` of `gvRoots`, the induction on the depth
function of `GvGood` giving every agent the id `labels r` and a depth `< n`, the transport of
`GvPar` along unchanged parent ports, and `GvFrozen` from offset `E4 < Φ` to the end of the phase.
The stage pieces (hub tasks 3194-3197) are proved, so `gv_final_of` uses only standard axioms.
The stub hypothesis `hS : GvStamp` is not needed by this proof (kept as stated).

| source | Lean name | status |
|---|---|---|
| §4.3 aggregation, success | `gv_final_of` | PROVED |
| GvPar along unchanged parent ports | `gvFin_par_congr` | PROVED |
| GvFrozen iterated | `gvFin_frozen` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A parent port read in round `k` is read in every round with the same port. -/
theorem gvFin_par_congr {w : GraphAgentInstance} {L B k k' : ℕ} {i j : Fin w.team}
    (h : (gvSt w L B k' i).par = (gvSt w L B k i).par) (hp : GvPar w L B k i j) :
    GvPar w L B k' i j := by
  obtain ⟨p, h1, h2, h3⟩ := hp
  exact ⟨p, h.trans h1, h2, h3⟩

/-- A raised flag keeps the record for ever (from `GvFrozen`). -/
theorem gvFin_frozen (hF : GvFrozen) (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L)
    (i : Fin w.team) (k : ℕ) (hk : gvOk (gvRun w L B k i) = true) :
    ∀ m, gvRun w L B (k + m) i = gvRun w L B k i := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, (hF w L B hL (k + m) i).2 (by rw [ih]; exact hk), ih]

/-- The last phase: every flag raised. -/
theorem gv_final_of (hF : GvFrozen) (hS : GvStamp) : GvFinal := by
  intro w hw L B hL hfits hK hT hfit ph hph hG hcard i
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  have hroot : ∀ x : Fin w.team, (gvSt w L B (ph * gvPhi B) x).par = none ↔ x = r := by
    intro x
    have := Finset.ext_iff.mp hr x
    simpa [gvRoots] using this
  obtain ⟨dp, hdp⟩ := hG.2
  have h1 := gvPhase_s1 w hw L B hL hfits hK hT hfit ph hph hG
  -- every agent carries the root's label and a depth at most `dp`
  have hk1 : ∀ m, ∀ x : Fin w.team, dp x = m →
      (gvSt w L B (ph * gvPhi B + gvT B) x).fid = w.labels r ∧
      (gvSt w L B (ph * gvPhi B + gvT B) x).dep ≤ dp x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx
      obtain ⟨-, -, -, -, -, -, hpar, -, hnone, hrel⟩ := h1 x
      rcases (hG.1 x).2.2.2.2.2.2 with hn | ⟨j, hj⟩
      · have hxr : x = r := (hroot x).mp hn
        obtain ⟨hf, hd⟩ := hnone (hpar.trans hn)
        exact ⟨by rw [hf, hxr], by omega⟩
      · obtain ⟨hf, hd⟩ := hrel j hj
        have hdj : dp x = dp j + 1 := (hdp x).2 j hj
        obtain ⟨hf', hd'⟩ := ih (dp j) (by omega) j rfl
        exact ⟨hf.symm.trans hf', by omega⟩
  have h2 := gvFin_s2 w hw L B hL hfits hK hT hfit ph hph
    (fun x => by
      obtain ⟨a, b, c, d, e, -, -, f, -, -⟩ := h1 x
      exact ⟨a, b, c, d, e, f⟩)
    (fun x y => by rw [(hk1 _ x rfl).1, (hk1 _ y rfl).1])
  have h3 := gvFin_s3 w hw L B hL hfits hK hT hfit ph hph (fun x => by
    obtain ⟨-, -, -, -, -, -, hpar, -, hnone, hrel⟩ := h1 x
    obtain ⟨a, b, c, d, e, -, par2, dep2, f⟩ := h2 x
    refine ⟨a, b, c, d, e, f, ?_, ?_⟩
    · have := (hk1 _ x rfl).2
      have := (hdp x).1
      omega
    · rcases (hG.1 x).2.2.2.2.2.2 with hn | ⟨j, hj⟩
      · have hn1 := hpar.trans hn
        exact Or.inl ⟨par2.trans hn1, dep2.trans (hnone hn1).2⟩
      · refine Or.inr ⟨j, gvFin_par_congr (par2.trans hpar) hj, ?_⟩
        rw [dep2, (h2 j).2.2.2.2.2.2.2.1]
        exact (hrel j hj).2)
  have h4 := gvFin_s4 w hw L B hL hfits hK hT hfit ph hph r (fun x => by
    obtain ⟨-, -, -, -, -, dst1, hpar, -, hnone, hrel⟩ := h1 x
    obtain ⟨-, -, -, -, -, dst2, par2, dep2, -⟩ := h2 x
    obtain ⟨a, b, c, d, e, dst3, par3, dep3, -⟩ := h3 x
    refine ⟨a, b, c, d, e, by rw [dst3, dst2]; exact dst1, ?_, ?_⟩
    · have := (hk1 _ x rfl).2
      have := (hdp x).1
      omega
    · rcases (hG.1 x).2.2.2.2.2.2 with hn | ⟨j, hj⟩
      · have hn1 := hpar.trans hn
        exact Or.inl ⟨(hroot x).mp hn, par3.trans (par2.trans hn1),
          dep3.trans (dep2.trans (hnone hn1).2)⟩
      · refine Or.inr ⟨j, gvFin_par_congr (par3.trans (par2.trans hpar)) hj, ?_⟩
        rw [dep3, dep2, (h3 j).2.2.2.2.2.2.2.1, (h2 j).2.2.2.2.2.2.2.1]
        exact (hrel j hj).2)
    (by
      obtain ⟨-, -, -, -, -, -, hpar, -, -, -⟩ := h1 r
      obtain ⟨-, -, -, -, -, -, par2, -, -⟩ := h2 r
      obtain ⟨-, -, -, -, -, -, par3, -, hdone⟩ := h3 r
      exact hdone (par3.trans (par2.trans (hpar.trans ((hroot r).mpr rfl)))))
    i
  have hE : gvE4 L B < gvPhi B := by
    simp only [gvFit, gvE5] at hfit
    omega
  have hk : (ph + 1) * gvPhi B = (ph * gvPhi B + gvE4 L B) + (gvPhi B - gvE4 L B) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hk, gvFin_frozen hF w L B hL i (ph * gvPhi B + gvE4 L B) h4 (gvPhi B - gvE4 L B)]
  exact h4

end MobilityMatters.Survey.BfsAgents.DispersedAbs
