module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# A DFS backtrack decision leaves through a valid non-loop parent port

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 2/4/5] (rule verification) | `macroMove_dfs_backPort` | PROVED (through `dfsBack_cert` and `TC.cert_succ` of #3722; parent-port validity from `TC.ParPortOk`, the `port` field of `TC.Cert`) |
| (helper) a kind-`3` decision leaves by the owner's `pPort`, the owner has a parent | `dfsBack_kind3` | PROVED |
| (helper) the reverse of a valid port is valid and leads back | `dfsBack_revPort` | PROVED |
| (helper) `TC.Cert` on every round from the given end `t0` of the start phase | `dfsBack_cert` | PROVED (an application of `TC.cert_from`, `Run/TraversalCertificate.lean`) |
| (helper) the statement from `TC.Cert` and the validity of the parent ports (`hval`) | `macroMove_dfs_backPort_of` | PROVED (CONDITIONAL: `hval`) |

Piece of hub task 3632 (`macroMove_fresh_dfs`, Run/MacroMoveDfs.lean). Model: fair SSYNC atomic
LCM, co-located lights only.

Route: the found owner view is the light of the agent `o'` of the head's label (labels injective);
by `TC.OwnMode` I6a its home is the node of `i`; by `TC.OwnTree` I3 its parent `a` has
`home o' = mvP (home a) pAt`; with `pAt` valid at `home a` and `pPort = rev (home a) pAt`
(`TC.ParPortOk`, field `port` of `TC.Cert`) `PortGraph.rev_valid`/`rev_spec` give a valid port back to `home a`, which differs
from `home o'` (`TC.DiscOk`: `a ≠ o'`; `TC.HomesOk`: homes are distinct).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A backtrack decision (kind `3`) leaves through the owner's parent port, and the owner has a parent. -/
theorem dfsBack_kind3 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (h : (decideDfs deg revN o ms G).kind = 3) :
    (decideDfs deg revN o ms G).port = o.r.pPort ∧ 0 < o.r.par := by
  revert h
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;>
    (intro h; first | (simp at h; done) | exact ⟨rfl, by simpa using ‹decide (0 < o.r.par) = true›⟩)

/-- The reverse of a valid port `q` of `y` is a valid port of `x = nbr y q`, and leads back to `y`. -/
theorem dfsBack_revPort {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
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
theorem dfsBack_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit0 : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc :=
  TC.cert_from R hroot hinit0

open Classical in
theorem macroMove_dfs_backPort_of {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc)
    (hval : ∀ c a, TC.TreeAg R t c → 0 < (decode (R.lt t c).reg).par →
      R.lab a + 1 = (decode (R.lt t c).reg).par →
      ∃ hq : (decode (R.lt t c).reg).pAt < D, (decode (R.lt t c).reg).pAt < R.G.degree (home a) ∧
        (decode (R.lt t c).reg).pPort = (R.G.rev (home a) ⟨_, hq⟩).val)
    (i : Fin k) (hmem : IsMember R t i) (hst : (decode (R.lt t i).reg).stage = 3)
    (hmode : (decode (R.lt t i).reg).mode = 0) (o : View)
    (ho : (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).find?
      (fun v => v.lab == (decode (R.lt t i).reg).head && (v.role == 1 || isMem v)) = some o)
    (hkind : (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).kind = 3) :
    ∃ hp : (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).port < D,
      (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).port < R.G.degree (R.pos t i) ∧
        R.G.nbr (R.pos t i) ⟨(decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).port, hp⟩ ≠ R.pos t i := by
  obtain ⟨hport, hpar⟩ := dfsBack_kind3 _ _ _ _ _ hkind
  rw [hport]
  have hl : ∀ j, (viewOf (R.lt t j)).lab = R.lab j := fun j => by
    simp [viewOf, R.label_eq t j]
  -- the view `o` is the light of an agent `o'` with the head's label
  have hfind := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at hfind
  obtain ⟨o', hlab', hview⟩ : ∃ o' : Fin k, R.lab o' = (decode (R.lt t i).reg).head ∧
      viewOf (R.lt t o') = o := by
    rcases List.mem_cons.mp (List.mem_of_find?_eq_some ho) with h | h
    · exact ⟨i, by rw [← hl, ← h]; exact hfind.1, h.symm⟩
    · obtain ⟨m, hm, hmv⟩ := mem_os.mp h
      unfold coLights at hm
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hm
      exact ⟨j, by rw [← hl, hmv]; exact hfind.1, hmv⟩
  have hreg : o.r = decode (R.lt t o').reg := by rw [← hview]; rfl
  rw [hreg] at hpar ⊢
  -- the owner of the head is a tree agent whose home is the node of `i`
  obtain ⟨o'', hlab'', htree, hhome⟩ := hc.mode.1 i hmem hmode
  have hoo : o'' = o' := R.hlab (hlab''.trans hlab'.symm)
  subst hoo
  have hbase : TC.baseOf R t i = R.pos t i := by simp [TC.baseOf, hst]
  rw [hbase] at hhome
  obtain ⟨a, hla, hra, hca, -⟩ := hc.tree.2.2.1 o'' htree hpar
  obtain ⟨a', hla', hdisc⟩ := hc.disc.2 o'' htree hpar
  have haa : a' = a := R.hlab (by omega)
  subst haa
  have hne : home a' ≠ home o'' := by
    intro he
    have := hc.homes.1 a' o'' (by rcases hra with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
      htree he
    subst this
    omega
  obtain ⟨hq, hdeg, hrev⟩ := hval o'' a' htree hpar hla
  rw [← hhome]
  exact dfsBack_revPort R.G (home o'') (home a') _ _ hq hdeg hrev hca hne

open Classical in
theorem macroMove_dfs_backPort {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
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
      (fun v => [3, 4].contains v.r.stage)).length = (decode (R.lt t i).reg).gsz)
    (hkind : (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).kind = 3) :
    ∃ hp : (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).port < D,
      (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).port < R.G.degree (R.pos t i) ∧
        R.G.nbr (R.pos t i) ⟨(decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).port, hp⟩ ≠ R.pos t i := by
  have _hb := hbasic
  have _hg := hgroup
  have _ho := howner
  have _hp := hprior
  have _hc := hcnt
  obtain ⟨home, disc, hc⟩ := dfsBack_cert R hroot hinit t ht
  exact macroMove_dfs_backPort_of R hc hc.port i hmem hst hmode o ho hkind

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
