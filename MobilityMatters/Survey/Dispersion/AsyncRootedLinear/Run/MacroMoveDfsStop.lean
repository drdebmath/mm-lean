module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsStopClosed
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsStopProbe
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsStopUnsettled

@[expose] public section

/-!
# A DFS decision of a full group is never the stop decision

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 2/4/5] (rule verification) | `macroMove_dfs_noStop` | PROVED (from subtasks #3749, #3750, #3751 and the traversal certificate #3722, all done; standard axioms only) |
| (helper) a stop decision needs the root, an exhausted probe order and resolved probes | `dfsStop_kind6` | PROVED |
| (helper) at the root the probe order holds every port | `dfsStop_mem_order`, `dfsStop_mem_uniq_aux` | PROVED |
| (helper) the traversal certificate at every round after the given start phase | `dfsStop_cert` | PROVED from `TC.cert_init`, `TC.cert_succ` |
| (helper) a neighbour-closed set containing a node is everything (connectivity) | `dfsStop_all` | PROVED |

Piece of hub task 3632 (`macroMove_fresh_dfs`, Run/MacroMoveDfs.lean). Model: fair SSYNC atomic
LCM, co-located lights only.

Proof: a kind-6 decision needs `o.r.par = 0`, `len ≤ ptr + G` and no unresolved probe
(`dfsStop_kind6`). At the root every port is in the probe order; ports of index `< ptr` lead to
visited nodes (#3749), the others were probed in this batch and resolved, so lead to visited nodes
(#3750). Every other visited node is closed (#3749), so by connectivity (`R.hconn`) every node is
visited. The homes of the traversal certificate (`TC.HomesOk`) map the `n` nodes injectively to
agents of role `1`/`3`, while an agent of role `2` exists (#3751): `n < k ≤ n`.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- Membership in the order-preserving deduplication fold: an element lies in the result of folding `l` into `acc` (appending only elements not yet present) iff it lies in `acc` or in `l`. Helper for `dfsStop_mem_order`. -/
theorem dfsStop_mem_uniq_aux (l : List ℕ) : ∀ (acc : List ℕ) (a : ℕ),
    a ∈ l.foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) acc ↔ a ∈ acc ∨ a ∈ l := by
  induction l with
  | nil => intro acc a; simp
  | cons b l ih =>
    intro acc a
    simp only [List.foldl_cons]
    rw [ih]
    split_ifs with h
    · simp only [List.contains_iff_mem] at h
      by_cases hab : a = b
      · subst hab; simp [h]
      · simp [hab]
    · simp [or_assoc]

/-- At the root (`r.par = 0`) the probe order `probeOrder deg revN r` contains every port `p < deg`. Used in `macroMove_dfs_noStop` to show every neighbour port is either already passed (index `< ptr`) or probed in this batch. -/
theorem dfsStop_mem_order (deg : ℕ) (revN : ℕ → ℕ) (r : Reg) (hpar : r.par = 0) (p : ℕ)
    (hp : p < deg) : p ∈ probeOrder deg revN r := by
  unfold probeOrder uniq
  simp only [List.mem_filter, hpar]
  refine ⟨?_, by simp [hp]⟩
  rw [dfsStop_mem_uniq_aux]
  right
  simp [hp]

/-- Inversion of `decideDfs`: a stop decision (kind 6) forces the root (`o.r.par = 0`), an exhausted probe order (`len ≤ ptr + G`), and every member with an active probe job having a resolved probe result. -/
theorem dfsStop_kind6 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (h : (decideDfs deg revN o ms G).kind = 6) :
    o.r.par = 0 ∧ (probeOrder deg revN o.r).length ≤ o.r.ptr + G ∧
      ∀ m ∈ ms, 0 < m.r.job → (resolve ms m).isSome = true := by
  unfold decideDfs at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · rename_i heq
      split at h
      · rename_i h2
        split at h
        · simp at h
        · rename_i h3
          refine ⟨by simpa using h3, h2, ?_⟩
          intro m hm hj
          have h4 := List.map_eq_nil_iff.mp heq
          rw [List.filter_eq_nil_iff] at h4
          have hmem : (m.r.job - 1, resolve ms m) ∈ ms.filterMap
              (fun m => if 0 < m.r.job then some (m.r.job - 1, resolve ms m) else none) :=
            List.mem_filterMap.mpr ⟨m, hm, by simp [hj]⟩
          have h5 := h4 _ hmem
          cases hr : resolve ms m
          · rw [hr] at h5; simp at h5
          · rfl
      · simp at h
    · simp at h

/-- From a rooted start (`InitState` at `t0`) the traversal certificate `TC.Cert` holds for some homes and discovery data at every round `t ≥ t0`. The certificate is established at the first round where every agent's memory is nonzero (`TC.cert_init`) and propagated by `TC.cert_succ`. -/
theorem dfsStop_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {t : ℕ}
    (ht : t0 ≤ t) : ∃ home disc, TC.Cert R t home disc := by
  classical
  have h0 : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := fun i => by
    rcases TC.init_cases R hinit i with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, h0⟩
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit' : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have key : ∀ t, Nat.find hex ≤ t → ∃ home disc, TC.Cert R t home disc := by
    intro t hle
    induction t, hle using Nat.le_induction with
    | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit'⟩
    | succ t ht' ih =>
      obtain ⟨home, disc, h⟩ := ih
      exact ⟨_, _, TC.cert_succ R hroot hinit' ht' h⟩
  exact key t (le_trans (Nat.find_min' hex h0) ht)

/-- Connectivity argument: a set `S` of nodes of the run's graph that contains a node `r` and is closed under neighbours (along ports below the degree) contains every node, by induction on `R.hconn`. -/
theorem dfsStop_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (S : Fin n → Prop)
    (r : Fin n) (hr : S r)
    (hcl : ∀ x, S x → ∀ q : Fin D, q.val < R.G.degree x → S (R.G.nbr x q)) : ∀ x, S x := by
  intro x
  induction R.hconn r x with
  | refl => exact hr
  | tail _ hab ih =>
    obtain ⟨q, hq, rfl⟩ := hab
    exact hcl _ ih q hq

open Classical in
/-- A full group in the DFS phase never decides to stop: the `decideDfs` decision of a group member at stage 3 in mode 0 is not kind 6. Otherwise every node would be visited (`dfsStop_kind6`, closedness, probe and unsettled facts, `dfsStop_all`), and the traversal certificate would inject the `n` nodes into agents of role 1/3 while an agent of role 2 exists, giving `n < k ≤ n`, a contradiction. -/
theorem macroMove_dfs_noStop {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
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
 :
    (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).kind ≠ 6 := by
  intro h6
  obtain ⟨hpar, hlen, hres⟩ := dfsStop_kind6 _ _ _ _ _ h6
  obtain ⟨hv, hlt, hcl⟩ := macroMove_dfsStop_closed R hroot hinit hbasic hgroup howner ht hprior i
    hmem hst hmode o ho hcnt hpar
  have hpr := macroMove_dfsStop_probe R hroot hinit hbasic hgroup howner ht hprior i hmem hst
    hmode o ho hcnt
  obtain ⟨j, hj⟩ := macroMove_dfsStop_unsettled R hroot hinit hbasic hgroup howner ht hprior i
    hmem hst hmode o ho hcnt
  have hnb : ∀ q : Fin D, q.val < R.G.degree (R.pos t i) →
      TC.Visited R t (R.G.nbr (R.pos t i) q) := by
    intro q hq
    have hm : q.val ∈ probeOrder (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o.r :=
      dfsStop_mem_order _ _ _ hpar _ hq
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
    have hg : (probeOrder (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o.r).getD
        idx 0 = q.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]
    have hmv : TC.mvP R.G (R.pos t i) q.val = R.G.nbr (R.pos t i) q := by
      simp [TC.mvP, toAct, q.isLt, stepTo]
    rw [← hmv, ← hg]
    by_cases hp : idx < o.r.ptr
    · exact hlt idx hp hidx
    · obtain ⟨m, hm, hjob, himp⟩ := hpr idx (by omega) (by omega) hidx
      exact himp (hres m hm (by omega))
  have hall : ∀ x, TC.Visited R t x := by
    refine dfsStop_all R _ (R.pos t i) hv (fun x hx q hq => ?_)
    by_cases hxv : x = R.pos t i
    · subst hxv; exact hnb q hq
    · exact hcl x hx hxv q hq
  obtain ⟨home, disc, hc⟩ := dfsStop_cert R hroot hinit ht
  choose f hf using fun x => hc.homes.2.2.1 x (hall x)
  have hinj : Function.Injective f := fun x y hxy => by rw [← (hf x).2, ← (hf y).2, hxy]
  have hnot : j ∉ Set.range f := by
    rintro ⟨x, rfl⟩
    rcases (hf x).1 with h | h <;> omega
  have hcard := Fintype.card_lt_of_injective_of_notMem f hinj hnot
  simp only [Fintype.card_fin] at hcard
  have := R.hkn
  omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
