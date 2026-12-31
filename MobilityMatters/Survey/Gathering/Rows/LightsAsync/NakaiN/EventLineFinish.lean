module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineInner
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineRepaint
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineGather

@[expose] public section

/-!
# Gather from settled E on one or at least three points

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Lemmas 18–22, pp. 28–29 | `event_line_finish` | PROVED (with `event_line_inner_mid` #2019, `event_line_repaint` #2020, `event_line_gather` #2021) |

One occupied point: the settled E configuration is already gathered at rest (`elf_single`).
At least three points: the inner robots reach the midpoint (Lemmas 18–19), the ends are
repainted E → S → M (Lemmas 20–21), and the M ends gather at the E midpoint (Lemma 22).
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-- A non-rigid stop from a point to itself stays at the point. -/
theorem elf_stop_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- A settled E configuration on one point is gathered at rest. -/
theorem elf_single {n : ℕ} (g : NState n) (hE : CleanE g) (h1 : (eventPoints g).card = 1) :
    GatheredAtRest g := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h1
  have hpos : ∀ i, g.pos i = q := fun i => by
    have hm : g.pos i ∈ eventPoints g := by simp [eventPoints]
    rw [hq] at hm
    exact Finset.mem_singleton.1 hm
  refine ⟨q, fun i => ⟨hpos i, ?_⟩⟩
  have hst := (hE.2 i).2.1
  unfold Stationary at hst
  unfold eventStop
  rcases h : g.ph i with _ | ⟨τ, cf, r⟩ | y <;> simp only [h] at hst ⊢
  · exact hpos i
  · rw [hst.1, hst.2, hpos i]
    exact elf_stop_self q τ 1
  · rw [hst, hpos i]

theorem event_line_finish {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (hn : 3 ≤ n) (T : ℕ)
    (hE : CleanE (g T)) (h2 : (eventPoints (g T)).card ≠ 2) :
    ∃ U ≥ T, GatheredAtRest (g U) := by
  by_cases h1 : (eventPoints (g T)).card = 1
  · exact ⟨T, le_refl T, elf_single (g T) hE h1⟩
  · have h3 : 3 ≤ (eventPoints (g T)).card := by
      have hne : (eventPoints (g T)).Nonempty :=
        ⟨(g T).pos ⟨0, by omega⟩, by simp [eventPoints]⟩
      have := hne.card_pos
      omega
    obtain ⟨U1, hU1, hE1, A, B, hAB, hpts1⟩ := event_line_inner_mid hr T hE h3
    obtain ⟨U2, hU2, hpts2, hready⟩ := event_line_repaint hr U1 hE1 hAB hpts1
    obtain ⟨U3, hU3, hG⟩ := event_line_gather hr U2 hAB hpts2 hready
    exact ⟨U3, by omega, hG⟩

end MobilityMatters.Survey.Gathering.NakaiN
