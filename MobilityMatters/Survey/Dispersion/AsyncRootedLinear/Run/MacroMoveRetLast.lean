module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.Shared.DupRetlastView
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# A Retrace-down decision leaves through the owner's valid non-loop last-child port

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 2/5/6] (rule verification) | `macroMove_ret_lastPort` | PROVED (from `TC.Cert`, incl. `TC.ParPortOk`; `TC.cert_succ` of #3722 complete) |
| (helper) `TC.Cert` on every round from the given end `t0` of the start phase | `retLast_cert` | PROVED (an application of `TC.cert_from`, `Run/TraversalCertificate.lean`) |
| (helper) a settled view at the node of a member is the light of a settled agent there | `retLast_view` | PROVED |
| (helper) the statement from `TC.Cert` (I1, I3, I4, DiscOk, HomesOk) and the validity of parent ports (`hval`) | `macroMove_ret_lastPort_of` | PROVED (`hval` is supplied by `TC.Cert.port`, `TC.ParPortOk`) |

Piece of hub task 3633 (`macroMove_fresh_retrace`, Run/MacroMoveRetrace.lean). The member `i`
decides in stage `ARR` (`0`) of a Retrace step (mode `1` down, `2` up) at a full group, with
`decideRet o ms mode carry gsz`, `o` the minimum-label settled agent at its node. Route: the last-child port provenance: a settled agent's `last` is `p + 1` for the port `p` of its latest forward decision at its home (Alg. 5 `oreg.last := p + 1`, acknowledged by `stepSettled` or a self-ack, kept by `homeOnly`/`execute`/`clamp`); that forward decision was a stage-DEC member's record at that node, so `hprior` makes `p` valid and non-loop. With `howner`/uniqueness of settled agents, `o` (the minimum-label settled agent at the node) is the node's owner standing at its home.
Model: fair SSYNC atomic LCM, co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The traversal certificate on every round from the given end `t0` of the start phase
(`TC.cert_from`). -/
theorem retLast_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit0 : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc :=
  TC.cert_from R hroot hinit0

/-- A settled view co-located with a member `i` is the light of a settled agent `j` at the node of
`i`. -/
theorem retLast_view {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (i : Fin k) (hmem : IsMember R t i) (o : View)
    (hin : o ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)) (hrole : o.role = 1) :
    ∃ j : Fin k, viewOf (R.lt t j) = o ∧ R.pos t j = R.pos t i ∧ (R.lt t j).mem.data.val = 1 :=
  retlast_view R i hmem o hin hrole

/-- **The statement from the certificate and the validity of the parent ports** (`hval`, the
clause `TC.ParPortOk` of the certificate): the last-child port of a settled agent at the node
of `i` is valid and not a loop. -/
theorem macroMove_ret_lastPort_of {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc)
    (hval : ∀ c a, TC.TreeAg R t c → 0 < (decode (R.lt t c).reg).par →
      R.lab a + 1 = (decode (R.lt t c).reg).par →
      ∃ hq : (decode (R.lt t c).reg).pAt < D, (decode (R.lt t c).reg).pAt < R.G.degree (home a) ∧
        (decode (R.lt t c).reg).pPort = (R.G.rev (home a) ⟨_, hq⟩).val)
    (i : Fin k) (hmem : IsMember R t i) (o : View)
    (hin : o ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)) (hrole : o.role = 1)
    (hlast : 0 < o.r.last) :
    ∃ hp : (o.r.last - 1) < D, (o.r.last - 1) < R.G.degree (R.pos t i) ∧
      R.G.nbr (R.pos t i) ⟨(o.r.last - 1), hp⟩ ≠ R.pos t i := by
  obtain ⟨j, hview, hpos, hj1⟩ := retLast_view R i hmem o hin hrole
  have hreg : o.r = decode (R.lt t j).reg := by rw [← hview]; rfl
  rw [hreg] at hlast ⊢
  have hhome : R.pos t j = home j := hc.tree.1 j hj1
  obtain ⟨c, hct, hcpar, hcpat⟩ := hc.tree.2.2.2.1 j (Or.inl hj1) hlast
  have hpar : 0 < (decode (R.lt t c).reg).par := by omega
  obtain ⟨a, hla, -, hca, -⟩ := hc.tree.2.2.1 c hct hpar
  have haj : a = j := R.hlab (by omega)
  subst haj
  obtain ⟨a', hla', hdisc⟩ := hc.disc.2 c hct hpar
  have haa : a' = a := R.hlab (by omega)
  subst haa
  have hne : home a' ≠ home c := by
    intro he
    have := hc.homes.1 a' c (Or.inl hj1) hct he
    subst this
    omega
  obtain ⟨hq, hdeg, -⟩ := hval c a' hct hpar hla
  have hl : (decode (R.lt t a').reg).last - 1 = (decode (R.lt t c).reg).pAt := by omega
  rw [hl, ← hpos, hhome]
  refine ⟨hq, hdeg, ?_⟩
  have hmv : TC.mvP R.G (home a') (decode (R.lt t c).reg).pAt =
      R.G.nbr (home a') ⟨_, hq⟩ := by simp [TC.mvP, toAct, hq, stepTo]
  rw [← hmv, ← hca]
  exact fun h => hne h.symm

open Classical in
theorem macroMove_ret_lastPort {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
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
    (i : Fin k) (hmem : IsMember R t i) (hst : (decode (R.lt t i).reg).stage = 0)
    (hmode : (decode (R.lt t i).reg).mode ≠ 0) (o : View)
    (ho : ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => v.role == 1)).find? (fun v => v.lab ==
      ((((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => v.role == 1)).map (·.lab)).foldl min ((((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => v.role == 1)).headD (viewOf (R.lt t i))).lab))) = some o)
    (hcnt : (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [0, 4].contains v.r.stage)).length = (decode (R.lt t i).reg).gsz)
    (hm1 : (decode (R.lt t i).reg).mode = 1) (hlast : 0 < o.r.last) :
    ∃ hp : (o.r.last - 1) < D, (o.r.last - 1) < R.G.degree (R.pos t i) ∧
      R.G.nbr (R.pos t i) ⟨(o.r.last - 1), hp⟩ ≠ R.pos t i := by
  obtain ⟨home, disc, hc⟩ := retLast_cert R hroot hinit t ht
  have hin := List.mem_of_find?_eq_some ho
  rw [List.mem_filter] at hin
  exact macroMove_ret_lastPort_of R hc hc.port i hmem o hin.1 (by simpa using hin.2) hlast

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
