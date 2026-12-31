module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshCombine
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshAnchor
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshGroup
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshScout

@[expose] public section

/-!
# A DFS forward decision leaves through a valid non-loop probe port

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 2/4/5] (rule verification) | `macroMove_dfs_fwdPort` | PROVED (from `TC.cert_init`/`TC.cert_succ`, `FF.locFacts`, `FF.anchorFacts`, `FF.groupFacts`, `FF.scoutFacts`, `FF.dfs_fresh_target`; standard axioms only, hub build 16 Dec) |
| (helper) a kind-`2` decision leaves by the probe port of an unresolved job | `fwdPort_dfsForward`, `fwdPort_unvisited_job` | PROVED |
| (helper) the certificate from the end of the start phase, `Good` on every round | `fwdPort_cert`, `fwdPort_good` | PROVED |
| (helper) the counted members of the decision are the agents of a full barrier | `fwdPort_card` | PROVED |

Piece of hub task 3632 (`macroMove_fresh_dfs`, Run/MacroMoveDfs.lean). Model: fair SSYNC atomic
LCM, co-located lights only.

Route: the port of a kind-`2` decision is `probeOrder.getD (job - 1) 0` of a member whose probe
did not resolve (`fwdPort_dfsForward`); by `FF.ScoutFacts` this is the member's `jport`, a valid
port (`< degree ≤ D`).  The round is a full barrier (`FF.FullBarrier`: the owner view found is an
agent of the head's label at the node, the counted members are `gsz`), so probe soundness
`FF.dfs_fresh_target` gives that the target is not visited by round `t + 1`.  The node of `i` is
visited: by `TC.OwnMode` the owner of the head is a settled agent or a helper whose home is that
node, and `TC.HomesOk` makes the home of a settled agent or helper visited.  So the port is no loop.
`Good` on the rounds before the start phase ends holds since nobody is in stage `DEC`.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The unresolved probe jobs (entries of the probe order) of the members `ms`. -/
def fwdPortUnvisited (ms : List View) : List ℕ :=
  (((ms.filterMap (fun m => if 0 < m.r.job then some (m.r.job - 1, resolve ms m)
    else none)).filter (fun e => e.2.isNone)).map (·.1))

/-- A kind-`2` decision leaves by the probe port of an unresolved job. -/
theorem fwdPort_dfsForward {deg G : ℕ} {revN : ℕ → ℕ} {o : View} {ms : List View} {d : Dec}
    (hd : decideDfs deg revN o ms G = d) (hk : d.kind = 2) :
    ∃ i ∈ fwdPortUnvisited ms, d.port = (probeOrder deg revN o.r).getD i 0 := by
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst d
    simp at hk
  · split at hd
    · split at hd
      · split at hd <;> subst d <;> simp at hk
      · subst d
        simp at hk
    · rename_i i0 rest hunv
      subst d
      refine ⟨rest.foldl min i0, ?_, rfl⟩
      have hm : rest.foldl min i0 ∈ i0 :: rest := by
        rcases TC.foldl_min_mem rest i0 with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
      simpa only [fwdPortUnvisited, hunv] using hm

theorem fwdPort_unvisited_job {ms : List View} {index : ℕ}
    (hi : index ∈ fwdPortUnvisited ms) :
    ∃ m ∈ ms, 0 < m.r.job ∧ index = m.r.job - 1 ∧ resolve ms m = none := by
  unfold fwdPortUnvisited at hi
  obtain ⟨⟨j, target⟩, ht, hji⟩ := List.mem_map.mp hi
  obtain ⟨ht, htNone⟩ := List.mem_filter.mp ht
  obtain ⟨m, hms, heq⟩ := List.mem_filterMap.mp ht
  split at heq
  · rename_i hjob
    cases heq
    exact ⟨m, hms, hjob, hji.symm, Option.isNone_iff_eq_none.mp htNone⟩
  · contradiction

/-- The certificate on every round from the end `t1 ≤ t0` of the start phase, and `Inv` before. -/
theorem fwdPort_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit0 : InitState R t0) :
    ∃ t1 ≤ t0, (∀ s ≤ t1, Inv R s) ∧ ∀ t, t1 ≤ t → ∃ home disc, TC.Cert R t home disc := by
  classical
  have hz : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := by
    intro i h0
    have hr := congrArg View.role (hinit0.2 i)
    have hv : (viewOf (R.lt t0 i)).role = (R.lt t0 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, hz⟩
  have hle : Nat.find hex ≤ t0 := Nat.find_min' hex hz
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  refine ⟨Nat.find hex, hle, hpre, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit⟩
  | succ t ht ih =>
    obtain ⟨home, disc, h⟩ := ih
    exact ⟨_, _, TC.cert_succ R hroot hinit ht h⟩

/-- `Good` on every round of a run from a rooted start: before the end of the start phase nobody
is in stage `DEC`; afterwards the certificate gives it. -/
theorem fwdPort_good {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit0 : InitState R t0) (s : ℕ) :
    Good R s := by
  obtain ⟨t1, -, hpre, hcert⟩ := fwdPort_cert R hroot hinit0
  rcases le_or_gt s t1 with h | h
  · have hst : ∀ i, (decode (R.lt s i).reg).stage = 0 := by
      intro i
      show (viewOf (R.lt s i)).r.stage = 0
      rcases (hpre s h).2 i with hv | hv
      · rw [hv]
      · rw [hv]; exact tgtView_stage k _
    exact ⟨fun i _ _ hs _ _ => absurd hs (by rw [hst i]; decide),
      fun i _ hs => absurd hs (by rw [hst i]; decide),
      fun i _ hs => absurd hs (by rw [hst i]; decide)⟩
  · obtain ⟨home, disc, hc⟩ := hcert s h.le
    exact TC.good_of_cert hc

open Classical in
/-- The members counted by the decision (own view first, then the co-located views, members in
stage `3`/`4`) are the agents at the node of `i` that are members in stage `3`/`4`. -/
theorem fwdPort_card {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) (hmem : IsMember R t i) (hst : (decode (R.lt t i).reg).stage = 3) :
    (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [3, 4].contains v.r.stage)).length =
    (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
      ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4))).card := by
  have hq : ∀ j, ([3, 4].contains (viewOf (R.lt t j)).r.stage && isMem (viewOf (R.lt t j))) = true ↔
      (((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
        ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4)) := by
    intro j
    simp only [Bool.and_eq_true, TC.isMem_viewOf]
    have : (viewOf (R.lt t j)).r.stage = (decode (R.lt t j).reg).stage := rfl
    rw [this]
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
    exact and_comm
  have hqi : ([3, 4].contains (viewOf (R.lt t i)).r.stage && isMem (viewOf (R.lt t i))) = true :=
    (hq i).mpr ⟨hmem, Or.inl hst⟩
  rw [List.filter_filter, List.filter_cons_of_pos (p := fun v : View => [3, 4].contains v.r.stage && isMem v) hqi, List.length_cons, os_filter_length,
    TC.coLights_filter, Multiset.card_map, Finset.card_val]
  have hS : (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
      ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4))) =
      insert i (Finset.univ.filter (fun a => a ≠ i ∧ R.pos t a = R.pos t i ∧
        ((fun v : View => [3, 4].contains v.r.stage && isMem v) (viewOf (R.lt t a))) = true)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hq]
    by_cases hj : j = i
    · subst hj; simp [hst]; exact hmem
    · simp [hj]
  rw [hS, Finset.card_insert_of_notMem (by simp)]

open Classical in
theorem macroMove_dfs_fwdPort {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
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
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).kind = 2) :
    ∃ hp : (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).port < D,
      (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).port < R.G.degree (R.pos t i) ∧
        R.G.nbr (R.pos t i) ⟨(decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) (decode (R.lt t i).reg).gsz).port, hp⟩ ≠ R.pos t i := by
  -- only the rooted start, the end of the start phase and the found owner are used
  clear hbasic hgroup howner hprior
  have hgood : ∀ s ≤ t, Good R s := fun s _ => fwdPort_good R hroot hinit s
  obtain ⟨t1, ht1, -, hcert⟩ := fwdPort_cert R hroot hinit
  obtain ⟨home, disc, hc⟩ := hcert t (le_trans ht1 ht)
  have hl : ∀ j, (viewOf (R.lt t j)).lab = R.lab j := fun j => by
    simp [viewOf, R.label_eq t j]
  -- every view `i` reads is the light of an agent at its node
  have hviews : ∀ v ∈ (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)),
      ∃ j : Fin k, R.pos t j = R.pos t i ∧ viewOf (R.lt t j) = v := by
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · exact ⟨i, rfl, h.symm⟩
    · obtain ⟨m, hm, hmv⟩ := mem_os.mp h
      unfold coLights at hm
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hm
      exact ⟨j, (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2.2, hmv⟩
  -- the owner view is the light of the agent `o'` of the head's label, at the node of `i`
  have hfind := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at hfind
  obtain ⟨o', hpos', hview⟩ := hviews o (List.mem_of_find?_eq_some ho)
  have hlab' : R.lab o' = (decode (R.lt t i).reg).head := by rw [← hl, hview]; exact hfind.1
  -- by the certificate it is settled or a helper, and the node of `i` is its home, visited
  obtain ⟨o'', hlab'', -, hhome⟩ := hc.mode.1 i hmem hmode
  have hoo : o'' = o' := R.hlab (hlab''.trans hlab'.symm)
  subst hoo
  have hrole := hc.mode.2.1 i hmem hmode (by omega) o'' hlab''
  have hbase : TC.baseOf R t i = R.pos t i := by simp [TC.baseOf, hst]
  rw [hbase] at hhome
  have hvis : FF.Visited R (t + 1) (R.pos t i) := by
    obtain ⟨s, hs, j, hj1, hj2⟩ := hc.homes.2.1 o'' hrole
    exact ⟨s, by omega, j, hj1, hj2.trans hhome⟩
  -- a full barrier
  have hw : FF.FullBarrier R t i := by
    refine ⟨hmem, hst, hmode, ⟨o'', hpos', hlab'', by omega⟩, ?_⟩
    rw [← fwdPort_card R t i hmem hst]
    exact hcnt
  have ho' : FF.ownerOf R t i = some o := ho
  have hsc := FF.scoutFacts R hroot t i hgood hw
  have hnv := FF.dfs_fresh_target R t i hw (FF.locFacts R hroot t hgood)
    (FF.anchorFacts R hroot t i hgood hw) (FF.groupFacts R hroot t i hgood hw) hsc o ho' hkind
  have hdec : FF.decOf R t i o = decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem)
      (decode (R.lt t i).reg).gsz := rfl
  rw [hdec] at hnv
  generalize hd : decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem)
      (decode (R.lt t i).reg).gsz = d at hkind hnv ⊢
  -- the port is the `jport` of a member whose probe did not resolve
  obtain ⟨idx, hidx, hport⟩ := fwdPort_dfsForward hd hkind
  obtain ⟨m, hm, hjob, rfl, -⟩ := fwdPort_unvisited_job hidx
  obtain ⟨hmv, hmem'⟩ := List.mem_filter.mp hm
  obtain ⟨j, -, rfl⟩ := hviews m hmv
  have hjrole : (R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3 :=
    (TC.isMem_viewOf _).mp hmem'
  obtain ⟨hjp, hjdeg, -⟩ := hsc o ho' j hjrole hjob
  have hlt : d.port < R.G.degree (R.pos t i) := by
    rw [hport]; exact hjp ▸ hjdeg
  have hp : d.port < D := lt_of_lt_of_le hlt (R.G.degree_le _)
  refine ⟨hp, hlt, fun heq => hnv ?_⟩
  have hn : FF.nbrN R.G (R.pos t i) d.port = R.G.nbr (R.pos t i) ⟨d.port, hp⟩ := by
    simp [FF.nbrN, toAct, hp, stepTo]
  rw [hn, heq]
  exact hvis

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
