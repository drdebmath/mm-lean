module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsStopClosedInv

@[expose] public section

/-!
# At the root, a full DFS group sees a closed visited set (piece of hub task 3679)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 2/5] (rule verification) | `macroMove_dfsStop_closed` | PROVED (from `CL.inv_all`, subtask #3752) |

When a full DFS group (stage RET, mode 0) stands at the node of the owner `o` of its head and
`o` is the root (`o.r.par = 0`): the node is visited, the ports of the probe order before
`o.r.ptr` lead to visited nodes, and every other visited node has all its neighbours visited
(it was left by a backtrack, kind 3, only once exhausted). Model: fair SSYNC atomic LCM,
co-located lights only.

Proof: `CL.inv_all` (#3752) gives the traversal certificate and the closed-DFS invariant `CL.Inv`
with the same ghost homes.  The owner `o` found by the member is an agent `b` at the node with the
head's label; `TC.OwnMode` gives `home b = pos t i` and role `1`/`3`, so (1) follows from
`HomesOk`; (2) from `CL.Inv.ptr` (its pending case needs every member in stage `0`/`4`, but `i` is
in stage `3`); (3) every visited node is the home of an owner `c` (`HomesOk`), and if `c` is not
exhausted, `CL.Inv.path` puts `c` on the parent chain of `b`, which is `b` alone as `par = 0`.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

open Classical in
theorem macroMove_dfsStop_closed {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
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
    (hpar : o.r.par = 0) :
    TC.Visited R t (R.pos t i) ∧
    (∀ idx, idx < o.r.ptr →
      idx < (probeOrder (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o.r).length →
      TC.Visited R t (TC.mvP R.G (R.pos t i)
        ((probeOrder (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o.r).getD idx 0))) ∧
    (∀ x, TC.Visited R t x → x ≠ R.pos t i → ∀ q : Fin D, q.val < R.G.degree x →
      TC.Visited R t (R.G.nbr x q)) := by
  classical
  -- the group count `hcnt` is not needed: the closed-DFS invariant holds at every round
  clear hcnt
  obtain ⟨home, disc, hc, hcl⟩ := CL.inv_all R hroot hinit hbasic hgroup howner ht hprior
  have hlab : ∀ a, (viewOf (R.lt t a)).lab = R.lab a := fun a => by
    simp [viewOf, R.label_eq t a]
  have hfind := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at hfind
  obtain ⟨b, hbv, -⟩ : ∃ b, viewOf (R.lt t b) = o ∧ R.pos t b = R.pos t i := by
    rcases List.mem_cons.mp (List.mem_of_find?_eq_some ho) with h | h
    · exact ⟨i, h.symm, rfl⟩
    · obtain ⟨m, hm, hmv⟩ := mem_os.mp h
      unfold coLights at hm
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hm
      exact ⟨a, hmv, (Finset.mem_filter.mp (Finset.mem_val.mp ha)).2.2⟩
  have hbl : R.lab b = (decode (R.lt t i).reg).head := by rw [← hlab b, hbv, hfind.1]
  have hbr : decode (R.lt t b).reg = o.r := by rw [← hbv]; rfl
  have hbase : TC.baseOf R t i = R.pos t i := by simp [TC.baseOf, hst]
  obtain ⟨o', ho'l, -, ho'h⟩ := hc.mode.1 i hmem hmode
  obtain rfl : o' = b := R.hlab (ho'l.trans hbl.symm)
  have hhome : home o' = R.pos t i := ho'h.trans hbase
  have hrole := hc.mode.2.1 i hmem hmode (by omega) o' hbl
  refine ⟨hhome ▸ hc.homes.2.1 o' hrole, fun idx hlt hlen => ?_, fun x hx hne q hq => ?_⟩
  · have h := hcl.ptr o' hrole idx (by rw [hbr]; exact hlt) (by rw [hhome, hbr]; exact hlen)
    rw [hhome, hbr] at h
    rcases h with h | ⟨-, hall⟩
    · exact h
    · rcases hall i hmem with h | h <;> omega
  · obtain ⟨c, hcr, rfl⟩ := hc.homes.2.2.1 x hx
    by_cases hex : CL.Exh R t (home c)
    · exact hex q hq
    · obtain ⟨a, hal, hup⟩ := hcl.path c hcr hex i hmem hmode (by omega)
      obtain rfl : a = o' := R.hlab (hal.trans hbl.symm)
      rcases Relation.ReflTransGen.cases_head hup with h | ⟨y, hy, -⟩
      · exact absurd (h ▸ hhome) hne
      · rw [hbr, hpar] at hy; omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
