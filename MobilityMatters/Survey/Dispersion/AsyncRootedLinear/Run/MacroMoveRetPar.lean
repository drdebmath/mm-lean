module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.Shared.DupRetlastView
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# A Retrace-up decision leaves through the owner's valid non-loop parent port

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 2/5/6] (rule verification) | `macroMove_ret_parPort` | PROVED from `TC.Cert` (`retPar_cert`) and its clause `TC.ParPortOk` |
| (helper) the reverse of a valid port is valid and leads back | `retPar_revPort` | PROVED |
| (helper) `TC.Cert` on every round from the given end `t0` of the start phase | `retPar_cert` | PROVED (an application of `TC.cert_from`, `Run/TraversalCertificate.lean`) |
| (helper) a settled view at the node of a member is the light of a settled agent there | `retPar_view` | PROVED |
| (helper) the statement from `TC.Cert` (I1, I3, DiscOk, HomesOk) and the validity of parent ports (`hval`, supplied by `TC.ParPortOk`) | `macroMove_ret_parPort_of` | PROVED |

Piece of hub task 3633 (`macroMove_fresh_retrace`, Run/MacroMoveRetrace.lean). The member `i`
decides in stage `ARR` (`0`) of a Retrace step (mode `1` down, `2` up) at a full group, with
`decideRet o ms mode carry gsz`, `o` the minimum-label settled agent at its node. Route: the parent port provenance: a settled agent with `par > 0` was created by a forward decision through port `p` (valid, non-loop by `hprior`) with `pPort := revN p`; by `rev_spec`/`rev_valid` `pPort` is valid at its home and leads back to the parent node, which differs from the home. `pPort` is kept by every later activation (`homeOnly`, `execute`, `decideDfs.oreg`, `clamp`).
Finding (#3680, same cause as #3685/#3686): I3 of `TC.OwnTree` alone does not give
`pPort < degree (home c)` (`mvP` through a port `≥ degree` is an arbitrary neighbour); the clause
`TC.ParPortOk` (`pAt < degree (home a)`, `pPort = rev (home a) pAt`), added to `TC.Cert` by #3722,
supplies it as `hval` of `macroMove_ret_parPort_of`.
Model: fair SSYNC atomic LCM, co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The reverse of a valid port `q` of `y` is a valid port of `x = nbr y q`, and leads back to `y`. -/
theorem retPar_revPort {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (x y : Fin n) (pAt pPort : ℕ) (hq : pAt < D) (hdeg : pAt < G.degree y)
    (hrev : pPort = (G.rev y ⟨pAt, hq⟩).val) (hx : x = TC.mvP G y pAt) (hne : y ≠ x) :
    ∃ hp : pPort < D, pPort < G.degree x ∧ G.nbr x ⟨pPort, hp⟩ ≠ x := by
  have hx' : x = G.nbr y ⟨pAt, hq⟩ := by
    rw [hx]; simp [TC.mvP, toAct, hq, stepTo]
  subst hrev
  refine ⟨(G.rev y ⟨pAt, hq⟩).isLt, ?_, ?_⟩
  · rw [hx']; exact G.rev_valid _ _ hdeg
  · have hs := G.rev_spec y ⟨pAt, hq⟩ hdeg
    rw [← hx'] at hs
    rw [hs]; exact hne

/-- The traversal certificate on every round from the given end `t0` of the start phase
(`TC.cert_from`). -/
theorem retPar_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit0 : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc :=
  TC.cert_from R hroot hinit0

/-- A settled view co-located with a member `i` is the light of a settled agent `j` at the node of
`i`. -/
theorem retPar_view {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (i : Fin k) (hmem : IsMember R t i) (o : View)
    (hin : o ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)) (hrole : o.role = 1) :
    ∃ j : Fin k, viewOf (R.lt t j) = o ∧ R.pos t j = R.pos t i ∧ (R.lt t j).mem.data.val = 1 :=
  retlast_view R i hmem o hin hrole

/-- **The statement from the certificate and the validity of the parent ports** (`hval`, the
clause requested for `TC.OwnTree` I3 by #3680): the parent port of a settled agent with a parent at
the node of `i` is valid and not a loop. -/
theorem macroMove_ret_parPort_of {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc)
    (hval : ∀ c a, TC.TreeAg R t c → 0 < (decode (R.lt t c).reg).par →
      R.lab a + 1 = (decode (R.lt t c).reg).par →
      ∃ hq : (decode (R.lt t c).reg).pAt < D, (decode (R.lt t c).reg).pAt < R.G.degree (home a) ∧
        (decode (R.lt t c).reg).pPort = (R.G.rev (home a) ⟨_, hq⟩).val)
    (i : Fin k) (hmem : IsMember R t i) (o : View)
    (hin : o ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)) (hrole : o.role = 1)
    (hpar : 0 < o.r.par) :
    ∃ hp : o.r.pPort < D, o.r.pPort < R.G.degree (R.pos t i) ∧
      R.G.nbr (R.pos t i) ⟨o.r.pPort, hp⟩ ≠ R.pos t i := by
  obtain ⟨j, hview, hpos, hj1⟩ := retPar_view R i hmem o hin hrole
  have hreg : o.r = decode (R.lt t j).reg := by rw [← hview]; rfl
  rw [hreg] at hpar ⊢
  have hhome : R.pos t j = home j := hc.tree.1 j hj1
  have hjt : TC.TreeAg R t j := Or.inl hj1
  obtain ⟨a, hla, hra, hca, -⟩ := hc.tree.2.2.1 j hjt hpar
  obtain ⟨a', hla', hdisc⟩ := hc.disc.2 j hjt hpar
  have haa : a' = a := R.hlab (by omega)
  subst haa
  have hne : home a' ≠ home j := by
    intro he
    have := hc.homes.1 a' j (by rcases hra with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
      hjt he
    subst this
    omega
  obtain ⟨hq, hdeg, hrev⟩ := hval j a' hjt hpar hla
  rw [← hpos, hhome]
  exact retPar_revPort R.G (home j) (home a') _ _ hq hdeg hrev hca hne

open Classical in
theorem macroMove_ret_parPort {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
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
    (hpar : 0 < o.r.par) :
    ∃ hp : o.r.pPort < D, o.r.pPort < R.G.degree (R.pos t i) ∧
      R.G.nbr (R.pos t i) ⟨o.r.pPort, hp⟩ ≠ R.pos t i := by
  obtain ⟨home, disc, hc⟩ := retPar_cert R hroot hinit t ht
  have hmf := List.mem_filter.mp (List.mem_of_find?_eq_some ho)
  have hrole : o.role = 1 := by simpa using hmf.2
  exact macroMove_ret_parPort_of R hc hc.port i hmem o hmf.1 hrole hpar

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
