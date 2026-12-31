module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# A DFS-mode group holds an unsettled agent (piece of hub task 3679)

| source | Lean name | status |
|---|---|---|

While a group member is in mode 0 (DFS) and stage RET (3), some agent has role 2 (unsettled): the
last unsettled agent settles only by a forward decision that switches the group to mode 1
(`mode' := if unsettled.length ≤ 1 then 1 else 0` in `decideDfs`). Cf. #3532/#3667 (at barriers).
Model: fair SSYNC atomic LCM, co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-!
## Proof (hub task 3751, 14 Dec 2026)

The traversal certificate `TC.Cert` (#3722, restub of 14 Dec) holds on every round from the given
start phase (`US.cert_from`, by `TC.cert_init`/`TC.cert_succ`), and its clause `uns` (`TC.UnsOk`,
U1 of #3844) says that a DFS-mode member outside stage `DEC` sees an agent of role `2`.  Member `i`
is in stage RET (`3`), so U1 applies.

| source | Lean name | status |
|---|---|---|
| (helper) the certificate on every round from the given start phase | `US.cert_from` | PROVED (from `TC.cert_init`/`TC.cert_succ`, #3722) |
| [Pattanayak2025OptimalAsync] Alg. 5: a DFS-mode member in stage RET has an unsettled agent | `macroMove_dfsStop_unsettled` | PROVED from `TC.Cert.uns` (#3722, #3844) |
-/

/-- The traversal certificate on every round after the given start phase. -/
theorem US.cert_from {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit0 : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc := by
  classical
  have h0 : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := by
    intro i h0
    have hr := congrArg View.role (hinit0.2 i)
    have hv : (viewOf (R.lt t0 i)).role = (R.lt t0 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, h0⟩
  have hN : Nat.find hex ≤ t0 := Nat.find_min' hex h0
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Run.Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have hall : ∀ t, Nat.find hex ≤ t → ∃ home disc, TC.Cert R t home disc := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit⟩
    | succ t ht ih =>
      obtain ⟨home, disc, h⟩ := ih
      exact ⟨_, _, TC.cert_succ R hroot hinit ht h⟩
  exact fun t ht => hall t (le_trans hN ht)

open Classical in
theorem macroMove_dfsStop_unsettled {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hbasic : ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧
      1 ≤ (R.lt u i).mem.data.val ∧ (R.lt u i).mem.data.val ≤ 3)
    (hgroup : ∀ u, t0 ≤ u → Barrier R u → ∃ G m, (Finset.univ.filter (fun i => IsMember R u i)).card = G ∧ m ≤ 2 ∧
        ∀ i j, IsMember R u i → IsMember R u j →
          (decode (R.lt u i).reg).gsz = G ∧ (decode (R.lt u i).reg).mode = m ∧
          (m = 0 → (decode (R.lt u i).reg).head = (decode (R.lt u j).reg).head) ∧
          (m ≠ 0 → (decode (R.lt u i).reg).carry = (decode (R.lt u j).reg).carry))
    (howner : ∀ u, t0 ≤ u →
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode = 0 →
        ∃ o, R.lab o = (decode (R.lt u i).reg).head ∧ R.pos u o = R.pos u i ∧
          ((R.lt u o).mem.data.val = 1 ∨ IsMember R u o)) ∧
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode ≠ 0 →
        ∃ o, R.pos u o = R.pos u i ∧ (R.lt u o).mem.data.val = 1))
    {t : ℕ} (ht : t0 ≤ t)
    (hprior : ∀ s, t0 ≤ s → s ≤ t → ∀ j, IsMember R s j →
      (decode (R.lt s j).reg).stage = 4 →
      (decode (R.lt s j).reg).dkind ≠ 6 ∧
      ((decode (R.lt s j).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
        ∃ hp : (decode (R.lt s j).reg).dport < D,
          (decode (R.lt s j).reg).dport < R.G.degree (R.pos s j) ∧
            R.G.nbr (R.pos s j) ⟨(decode (R.lt s j).reg).dport, hp⟩ ≠ R.pos s j))
    (i : Fin k) (hmem : IsMember R t i) (hst : (decode (R.lt t i).reg).stage = 3)
    (hmode : (decode (R.lt t i).reg).mode = 0) (o : View)
    (ho : (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).find?
      (fun v => v.lab == (decode (R.lt t i).reg).head && (v.role == 1 || isMem v)) = some o)
    (hcnt : (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [3, 4].contains v.r.stage)).length = (decode (R.lt t i).reg).gsz) :
    ∃ j, (R.lt t j).mem.data.val = 2 := by
  obtain ⟨home, disc, hc⟩ := US.cert_from R hroot hinit t ht
  exact hc.uns.1 i hmem hmode (by omega)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
