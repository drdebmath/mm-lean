module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfPrefix
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfHandoff

@[expose] public section

/-!
# ASYNC uniform circle formation: Central phase, pending radial move in a Half-disk set

Subtask of `central_look_or_entry` (AsyncCircleLookCentral). From a frozen, not Regular, not
Pre-regular, Central configuration at `u0`, only the robot `c` at the centre has moved: at `u1` it
has left the centre for the first time, every other robot still stands at its `u0` position with a
singleton path, and the path of `c` lies in the radius `[centre, d]`, where `d` is on `SEC/3` and
co-radial with no other robot (procedure Central, p. 36). Here the configuration at `u1` is
Half-disk, so procedure Half-disk runs while the radial move of `c` is pending
(Flocchini2017Uniform arXiv, Lemma 5.3.6, Half-disk part, pp. 61-63; Lemmas 5.3.4-5.3.5).

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6 (Central then Half-disk), pp. 61-63 | `central_pending_halfDisk_look_or_entry` | PROVED |
-/
namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Lemma 5.3.6 after the Central move starts, when the configuration is Half-disk. -/
theorem central_pending_halfDisk_look_or_entry {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P)
    (pos_mem : ∀ u i, r.posAt u i ∈ path u i)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (frozen : ∀ u, FrozenAt r u ↔ ∀ i, path u i = {r.posAt u i})
    (shrink : ∀ u i, ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle) →
      path (u + 1) i ⊆ path u i)
    (fresh : ∀ u i, (r.state u).phase i = .idle → r.ev u = .look i →
      r.posAt (u + 1) i = r.posAt u i ∧
        ∃ d ∈ genDest W Fs Cr (cfgAt r u) (r.posAt u i),
          path (u + 1) i ⊆ segment ℝ (r.posAt u i) d)
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    (u0 t : ℕ) (hF : FrozenAt r u0)
    (hreg : ¬ IsRegular (cfgAt r u0)) (hpre : ¬ IsPreRegular (cfgAt r u0))
    (hcen : IsCentral (cfgAt r u0))
    (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (c : Fin n) (u1 : ℕ) (h01 : u0 < u1) (h1t : u1 ≤ t) (d : P)
    (hc0 : r.posAt u0 c = center (cfgAt r u0))
    (hd3 : OnSEC3 (cfgAt r u0) d)
    (hdray : ∀ z ∈ cfgAt r u0, z ≠ center (cfgAt r u0) →
      ¬ SameRay ℝ (d - center (cfgAt r u0)) (z - center (cfgAt r u0)))
    (hstill : ∀ s, u0 ≤ s → s ≤ u1 → ∀ j, j ≠ c →
      r.posAt s j = r.posAt u0 j ∧ path s j = {r.posAt u0 j})
    (hcstill : ∀ s, u0 ≤ s → s < u1 → r.posAt s c = center (cfgAt r u0))
    (hmove : r.posAt u1 c ≠ center (cfgAt r u0))
    (hpath : path u1 c ⊆ segment ℝ (center (cfgAt r u0)) d)
    (hhalf : IsHalfDisk (cfgAt r u1)) :
    (∀ i, (r.state t).phase i = .idle → r.ev t = .look i →
        ∀ j, j ≠ i → Disjoint (path (t + 1) i) (path t j)) ∨
      ∃ u ≤ t,
        (¬ IsRegular (cfgAt r u) ∧ ¬ IsPreRegular (cfgAt r u) ∧ ¬ IsCentral (cfgAt r u) ∧
          ¬ IsHalfDisk (cfgAt r u) ∧ ¬ IsCoRadial (cfgAt r u) ∧
          (∀ i, path u i = {r.posAt u i} ∨
            InInt3 (cfgAt r u) (r.posAt u i) ∧ path u i ⊆ {x | InSED3 (cfgAt r u) x}) ∧
          ∀ i j, i ≠ j → ∀ x ∈ path u i, ∀ y ∈ path u j,
            ¬ SameRay ℝ (x - center (cfgAt r u)) (y - center (cfgAt r u))) ∨
        (FrozenAt r u ∧ (IsRegular (cfgAt r u) ∨ IsPreRegular (cfgAt r u))) := by
  clear hF hreg hpre hcen
  let laws : CentralHalfPathLaws r W Fs Cr path :=
    ⟨pos_mem, idle, frozen, shrink, fresh, moving, looked⟩
  have hstart := centralHalf_start hn r path pos_mem idle moving looked u0 u1 h01
    (fun s hs => hD s (hs.trans h1t)) c d hc0 hd3 hdray hstill hcstill hmove hpath hhalf
  change centralHalfSafe r path t ∨ ∃ u ≤ t, centralHalfEntry r path u
  rcases centralHalf_prefix hn r path laws u1 t h1t hD hstart with
    hsafe | ⟨u, hut, _, _, hexit⟩
  · exact Or.inl hsafe
  · exact centralHalf_handoff hn r path laws u t hut hD hexit

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
