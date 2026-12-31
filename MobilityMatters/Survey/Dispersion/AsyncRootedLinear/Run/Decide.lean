module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroInv
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DecideExec

@[expose] public section

/-!
# Runs of `rootedRule`: decision and execution of a probe batch in `O(1)` epochs (hub task 3446 split)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (time of a probe batch), Alg. 2/5, for `rootedRule` | `rootedRule_decide` | PROVED here from `rootedRule_decide_of` (#3533) and the traversal certificate `TC.Cert` (#3722); rests on the open pieces of the certificate's and `DfsStepCases`'s import chains |
| (helper) helper anchor records unique at a `Returned` round | `DD.anchor_unique` | PROVED from `TC.Cert` (`AnchorsOk`, `HomesOk`) |
| (helper) probe jobs in range at a `Returned` round | `DD.jobs_range` | PROVED from `TC.Cert` (`OwnMode`, `JobsOk`) |
| (helper) an unsettled member at a `Returned` round | `DD.unsettled` | PROVED from `TC.Cert` (`UnsOk`) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.

Route (16 Dec 2026): every member evaluates `decideDfs` on its own list `(me :: os).filter isMem`, so
`rootedRule_decide_of` needs three run facts at the `Returned` round: helper anchor records are unique,
jobs are distinct and in range, and an unsettled member exists. The conditional subtasks #3530/#3531
(`AnchorSound`, `hsource`) and #3532 are no longer imported: the three facts are read off the traversal
certificate `TC.Cert R t home disc` (`DSC.cert_of_init`, on every round after the start phase), as in
`TC.cert_msOk` (#3748).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- At a `Returned` round every member is in stage `RET` and mode `0`. -/
theorem DD.stage3 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    (hret : Returned R t) (i : Fin k) (hi : IsMember R t i) :
    (decode (R.lt t i).reg).stage = 3 ∧ (decode (R.lt t i).reg).mode = 0 := by
  obtain ⟨G, h, -, -, -, hst, -⟩ := hret
  exact ⟨(hst i hi).1, (hst i hi).2.2.2⟩

/-- **Anchor records are unique** among helpers, from `AnchorsOk` and `HomesOk` of the certificate. -/
theorem DD.anchor_unique {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc) :
    ∀ i j, IsMember R t i → IsMember R t j → (R.lt t i).mem.data.val = 3 →
      (R.lt t j).mem.data.val = 3 → 2 ≤ (decode (R.lt t i).reg).fLab →
      (decode (R.lt t i).reg).fLab = (decode (R.lt t j).reg).fLab →
      (decode (R.lt t i).reg).aPort = (decode (R.lt t j).reg).aPort → i = j := by
  intro i j _ _ ri rj hf he hp
  have back (v : Fin n) (q : ℕ) (hq : q < R.G.degree v) :
      TC.mvP R.G (TC.mvP R.G v q) (sh_revOf (R.G.rev v) q) = v := by
    have hd := lt_of_lt_of_le hq (R.G.degree_le v)
    let p : Fin D := ⟨q, hd⟩
    simp only [TC.mvP, toAct, sh_revOf, dite_eq_left hd, stepTo]
    rw [dite_eq_left (R.G.rev v p).isLt]
    exact R.G.rev_spec v p hq
  have anchor (c : Fin k) (hc3 : (R.lt t c).mem.data.val = 3)
      (hfc : 2 ≤ (decode (R.lt t c).reg).fLab) :
      ∃ a, R.lab a + 2 = (decode (R.lt t c).reg).fLab ∧
        TC.mvP R.G (home a) (decode (R.lt t c).reg).aPort = home c := by
    obtain ⟨hq, hr, a, _, hl, ha⟩ := (hc.anchors c (Or.inr hc3)).1 hfc
    exact ⟨a, hl, by rw [ha, hr]; exact back _ _ hq⟩
  obtain ⟨x, hx, hxi⟩ := anchor i ri hf
  obtain ⟨y, hy, hyj⟩ := anchor j rj (he ▸ hf)
  obtain rfl : x = y := R.hlab (by omega)
  rw [hp] at hxi
  exact hc.homes.1 i j (Or.inr (Or.inl ri)) (Or.inr (Or.inl rj)) (hxi.symm.trans hyj)

/-- **Jobs in range** of the owner's probe order, from `OwnMode` and `JobsOk` of the certificate. -/
theorem DD.jobs_range {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc)
    (hret : Returned R t) :
    ∀ i o, IsMember R t i → R.lab o = (decode (R.lt t i).reg).head →
      0 < (decode (R.lt t i).reg).job →
      (decode (R.lt t i).reg).job ≤ (probeOrder (R.G.degree (R.pos t i))
        (fun q => if h : q < D then (R.G.rev (R.pos t i) ⟨q, h⟩).val else 0)
        (decode (R.lt t o).reg)).length := by
  intro i o hi hlo hj
  obtain ⟨hs, hm⟩ := DD.stage3 hret i hi
  obtain ⟨o', ho', _, hh⟩ := hc.mode.1 i hi hm
  obtain rfl : o' = o := R.hlab (ho'.trans hlo.symm)
  have homeEq : home o' = R.pos t i := by simpa [TC.baseOf, hs] using hh
  have bound := hc.jobs.2 i o' hi hm (Or.inr (Or.inr hs)) hj hlo
  rw [homeEq] at bound
  exact bound

open Classical in
/-- **An unsettled member** at a `Returned` round, from `UnsOk` of the certificate. -/
theorem DD.unsettled {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc)
    (hret : Returned R t) : ∃ i, IsMember R t i ∧ (R.lt t i).mem.data.val = 2 := by
  have hst3 := DD.stage3 hret
  obtain ⟨G, h, hG, hGpos, -, -, -⟩ := hret
  obtain ⟨i0, hi0'⟩ := Finset.card_pos.mp (hG ▸ hGpos)
  have hi0 : IsMember R t i0 := (Finset.mem_filter.mp hi0').2
  obtain ⟨hs, hm⟩ := hst3 i0 hi0
  obtain ⟨j, hj⟩ := hc.uns.1 i0 hi0 hm (by omega)
  exact ⟨j, Or.inl hj, hj⟩

/-- **Decision and execution** (DFS mode): once the scouts are back, within `E` epochs the
group enters the next barrier or every agent is settled. -/
theorem rootedRule_decide : ∃ E : ℕ, ∀ (n D k : ℕ) (R : ARun rootedDs rootedRule rootedInit n D k),
    (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ t0, InitState R t0 → (∀ u, t0 ≤ u → MacroInv R u) →
    ∀ t, t0 ≤ t → Returned R t → ∀ r, EpochsBy (fun u => R.act (t + u)) E r →
      ∃ t', t < t' ∧ t' ≤ t + r ∧ (AllSettled R t' ∨ (¬ Barrier R (t' - 1) ∧ Barrier R t')) := by
  obtain ⟨E, hE⟩ := rootedRule_decide_of
  refine ⟨E, fun n D k R hroot t0 hinit hinv t ht hret r hr => ?_⟩
  obtain ⟨home, disc, hc⟩ := DSC.cert_of_init R hroot hinit t ht
  exact hE n D k R hroot t0 hinit hinv t ht hret (DD.anchor_unique hc)
    ⟨hc.jobs.1, DD.jobs_range hc hret⟩ (DD.unsettled hc hret) r hr

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
