module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrLook

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1OffAlign (piece of #3812)

**After the first ready time (`PostQ`), the alignment-*Look* clause (g)/(h)** of an `off`/`mid` robot
([Bhagat2024Fat] §3.4, Lemma 3.8), case S1: the vertical gap exceeds `5`, and every point of another
robot's reservation below `L_p` is not ahead of the move or more than `6` away.

Proof: `PhaseCertArrLook.al_main` at the *Look* itself.  A *Look* changes no colour, so the entrant
clause and clause 8 of `DodgePart` at `t` hold at `t + 1` too, and the window data `AlW` are available.
(22 Dec: the copies `pa_*` of the lemmas of `PhaseCertArrLook` are removed, #3721.)

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4, Lemma 3.8 (case S1, arranged phase) | `align_post` | PROVED (from the prefix certificate `Inv` + `PhaseQ` and `PostQ`) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1OffAlign

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrLook

/-- **The alignment *Look* of an `off`/`mid` robot after the first ready time** (case S1). -/
theorem align_post (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (t : ℕ) (i : Fin k)
    (hcert : ∀ s ≤ t, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (hpost : PostQ r a b t)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked adv cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t i))
    (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    (hcol : colAt r t i = cOff ∨ colAt r t i = cMid)
    (htwo : TwoPiv O ∧ p 1 < pY O) (hsec : p 1 = secY O) (hnboth : ¬ BothPivot O)
    (hsel : AlignSel p O)
    (htgt : tgt r (t + 1) i = flipX σ (upDest p O (alignSide p O) 3)) :
    5 < pY O - secY O ∧
      ∀ j, j ≠ i → ∀ q ∈ res r (t + 1) j, (flipX σ q) 1 < pY O →
        (upDest p O (alignSide p O) 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
            (upDest p O (alignSide p O) 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
          6 < dist (flipX σ q) p := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hS := hS
  have _htgt := htgt
  obtain ⟨x, y, t₀, hxy, ht0, ⟨-, hWin⟩, hH⟩ := hpost
  have hent : Entrants r {x, y} t := by rw [hxy]; exact (hcert t le_rfl).2.1
  -- a *Look* changes no colour
  have hck : ∀ l, colAt r (t + 1) l = colAt r t l := fun l =>
    col_keep r t l (by rw [hev]; intro h; cases h)
  have hent' : Entrants r {x, y} (t + 1) := by
    intro s hs l hl
    rcases Nat.lt_or_eq_of_le hs with h | rfl
    · exact hent s (by omega) l hl
    · rw [hck]; exact hent t le_rfl l hl
  have h8 : ∀ s, t₀ ≤ s → s ≤ t → (∃ l, colAt r s l ∈ dodgeFam) → AlPF r x y s := by
    intro s h0 hs hex
    obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 hs
    exact hD.2.2.2.2.2.2.2 hex
  have W : AlW inst r d x y t₀ t := by
    refine al_mk hadm hH hWin hent' (fun s h0 hs hex => ?_) (fun s hs => (hcert s hs).1)
    rcases Nat.lt_or_eq_of_le hs with h | rfl
    · exact h8 s h0 (by omega) hex
    · obtain ⟨l, hl⟩ := hex
      rw [hck] at hl
      have := h8 t ht0 le_rfl ⟨l, hl⟩
      unfold AlPF
      rw [hck, hck]
      exact this
  obtain ⟨g, -, -⟩ := al_since inst r d hadm i t hev hidle (t + 1)
    (fun v h1 h2 => absurd h1 (by omega)) (t + 1) (by omega) le_rfl
  rw [g] at hph
  cases hph
  have hV : O = flipO σ (viewAt r t i) := hO
  rw [hV, hp] at htwo hsec hsel ⊢
  rw [hV] at hnboth
  refine ⟨?_, fun j hj q hq hqY => ?_⟩
  · exact look_gap r x y t₀ t (hH t ht0 le_rfl).2 hent i σ hcol htwo.1 hsec
  · exact al_main W ht0 i hev hσ hcol htwo.1 htwo.2 hsec hnboth hsel j hj q hq hqY

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1OffAlign
