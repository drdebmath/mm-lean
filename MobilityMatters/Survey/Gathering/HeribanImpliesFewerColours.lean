module

public import MobilityMatters.Survey.Gathering.HeribanTwoLightsSolves

@[expose] public section

/-! Heriban, Défago and Tixeuil's two-colour rendezvous (row 33) bounds the colours by `2`, so it
also meets the survey's looser colour bounds on the same variant: at most four colours
[Das2016Lights] and at most three [Viglietta2013Rendezvous]. Same model, same team class, same
memory and time; only the colour bound is weakened. -/
namespace MobilityMatters.Survey.Gathering.HeribanTwoLights

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- Weakening the colour bound of a team-class claim from `atMost f` to `atMost g`, `f ≤ g`. -/
theorem claimT_colours_mono {M : Model} {a b t : Bound M.World} {f g : M.World → ℕ}
    (hfg : ∀ w, f w ≤ g w) (h : ClaimT M a (Bound.atMost f) b t) :
    ClaimT M a (Bound.atMost g) b t := by
  obtain ⟨alg, C, hin, hc, hb, ht, hs⟩ := h
  exact ⟨alg, C, hin, fun w hw => (hc w hw).trans (hfg w), hb, ht, hs⟩

/-- The survey row for [Das2016Lights] on `model_two_lights`: some program gathers two robots with
full lights in finite time, using at most `4` colours. It is the two-colour claim
`obligation_Heriban2018Optimally_two_lights_2_discharged` with the colour bound weakened by
`claimT_colours_mono`; the algorithm of [Das2016Lights] itself is not formalised here. -/
theorem obligation_Das2016Lights_two_lights_0_discharged :
    Claims.gathering.obligation_Das2016Lights_two_lights_0 model_two_lights
      model_two_lights_assumptions :=
  claimT_colours_mono (fun _ => by norm_num) obligation_Heriban2018Optimally_two_lights_2_discharged

/-- The survey row for [Viglietta2013Rendezvous] on `model_two_lights`: some program gathers two
robots with full lights in finite time, using at most `3` colours. It is the two-colour claim
`obligation_Heriban2018Optimally_two_lights_2_discharged` with the colour bound weakened by
`claimT_colours_mono`; the algorithm of [Viglietta2013Rendezvous] itself is not formalised
here. -/
theorem obligation_Viglietta2013Rendezvous_two_lights_1_discharged :
    Claims.gathering.obligation_Viglietta2013Rendezvous_two_lights_1 model_two_lights
      model_two_lights_assumptions :=
  claimT_colours_mono (fun _ => by norm_num) obligation_Heriban2018Optimally_two_lights_2_discharged

end MobilityMatters.Survey.Gathering.HeribanTwoLights
