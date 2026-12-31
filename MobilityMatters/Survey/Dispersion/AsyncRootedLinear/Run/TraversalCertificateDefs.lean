module

public import Mathlib.Data.List.Find
public import Mathlib.Data.List.Nodup
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, definitions and initialisation (hub task 3722 split)

The joint DFS record invariant of `rootedRule` ([Pattanayak2025OptimalAsync] Alg. 2-6, Thm 2 p. 19),
stated once for all consumers (#3453, #3517, #3655, #3696, #3702/#3703; design in the hub notes of
#3722, ruling 13 Dec; clauses 11-16 added by the restub ruling of 14 Dec; clause 17 `TC.RootOk`, the
agent of label `0` is settled with `par = 0`, added by the ruling of 14 Dec 17:42 for #3739/#3741;
clauses 18-20 `TC.GrpNode`, `TC.DecKindOk`, `TC.UnsOk` added by the third extension ruling of
14 Dec 19:44 for #3842/#3843/#3844; clauses 21-28 added by the fourth extension ruling of 14 Dec 23:43
for #3742, #3744-#3747, after an inductiveness check).
`TC.Cert R t home disc` is the conjunction of twenty-eight clauses over ghost homes `home` and discovery
stamps `disc`:

* `TC.BasicOk`: team size `k`, no fresh agent, a designated record has kind `2`, `4` or `5`, a
  designated retrace member is a helper;
* `TC.OwnTree` (I1-I5): homes of settled and pending designated agents, parent, last-child and
  previous-sibling records exact on the tree agents (`TC.TreeAg`: settled, helper, designated
  forward);
* `TC.OwnScout` (I7): stack shape of scouts;
* `TC.OwnMode` (I6a, I6b, I10, J1, J2): the owner of the head of a DFS-mode member, the target
  of a recorded DFS move, the owner of a Retrace position and the carried sibling (`TC.CarryOk`);
* `TC.HomesOk`: homes of tree agents are distinct, a node is visited iff it is the home of a settled
  agent or helper, a designated forward member's home is unvisited;
* `TC.DiscOk`: the parent of a tree agent was discovered earlier;
* `TC.AnchorsOk`: anchor records `(fLab, aPort)` and `loop0` of owners are exact;
* `TC.GroupOk`: members agree on `gsz/mode/head/carry` outside stage `DEC`, members in `DEC` too,
  an executed member carries the recorded fields, and the group size is the number of members;
* `TC.JobsOk`: probe jobs are distinct and in range of the owner's probe order;
* `TC.SyncOk`: `Agree` and the acknowledgement: once a member of a DFS decision has executed,
  the owner's `tick` equals the recorded `dtgt`;
* `TC.ParPortOk` (#3680): the parent port of a tree agent is valid at the parent's home and
  `pPort` is the port back;
* `TC.RecOk` (#3739 M1/M2): a designated forward member records its parent from the decision, and
  before the acknowledgement a DFS record equals the owner's recomputation `decideDfs`;
* `TC.DecSyncOk` (#3751 S3/S4): a DFS record is taken in mode `0`; once the owner has acknowledged
  (`TC.Acked`), every member outside `DEC` has executed;
* `TC.DecCountOk` (#3745 B): the members during `DEC` are counted (before the acknowledgement all
  `gsz` members; after it, non-designated in `DEC` plus executed is `dG`);
* `TC.ProbeOk` (#3742/#3744): a returned or decided, not yet acknowledged, probe result is sound
  (`resolve = none`: the probed node is unvisited; `some l`: its owner has label `l`);
* `TC.JobsExact` (#3746): the job of a probing member is `ptr owner + rank + 1` (or `0` past the
  probe order);
* `TC.RootOk` (#3739/#3741, ruling 14 Dec 17:42): the agent of label `0` is settled with `par = 0`.
  It holds at every round after the start phase by `TC.ds_root` (`Run/TCDiscSucc.lean`: `stepInit`
  settles the least label; a settled agent with `par = 0` never vacates, since every vacating
  decision of `decideDfs` needs `0 < par`, and `decideDfs` never writes `par`), so it is a proved
  invariant, not a new assumption.
* `TC.GrpNode` (#3842): before the acknowledgement of a DFS-mode record (kind `1`/`2`/`3`/`6`) every
  member at the node is in DFS mode with the same head, and for kind `6` the members are `gsz`;
* `TC.DecKindOk` (#3843): in `DEC` a DFS-mode member holds kind `1`/`2`/`3`/`6`, a Retrace-mode
  member kind `4`/`5`/`6`, and a kind `4`/`5` record keeps Retrace mode (`dmode ≠ 0`);
* `TC.UnsOk` (#3844): a DFS-mode member outside `DEC` implies an unsettled agent; a DFS record
  keeping DFS mode leaves an unsettled agent, for kind `2` one other than the designee.
  Clauses 18-20 hold at `TC.cert_init` (no member is in `DEC`; every member is unsettled); their
  preservation is stated in the restubbed pieces #3842 (`TC.grp_succ`), #3843 (`TC.deck_succ`) and
  #3844 (`TC.uns_succ`). They were checked by the piece holders' simulations (#3842: 400 runs; #3844:
  400 runs; no violation).

* clauses 21-28 (fourth extension, ruling of 14 Dec 23:43; contract E1-E5 of #3722 and the gaps
  N1-N7 found by the inductiveness check of tirthankar, `ownscratch/lane2/3722/{cert,ind,walk}.py`:
  states satisfying all clauses, reachable and perturbed, on port graphs with at most 3-4 nodes and
  4 agents, stepped under every activation subset, 331047 states, no violation):
  `TC.DesigAnchOk` (E1), `TC.Loop0Ok` (E2), `TC.StopOk` (E3, N1), `TC.RetGrpOk` (E4, N7),
  `TC.RetRecOk`, `TC.ShapeOk` (N2-N5), `TC.DfsPosOk`, `TC.WalkOk` (E5, N6; the static walk
  `TC.swalk` of a scout over the agents `TC.setAt` it meets, and the sound record `TC.PConcl`).
  All hold at `TC.cert_init`: every clause but the first part of `TC.WalkOk` is vacuous at stage `0`,
  and that part is `TC.walk_init` (no helper exists, so a walk resolves only by meeting a settled
  agent at the probed node). Their preservation is stated in the restubbed pieces #3742, #3744-#3747.

Clauses 1-16 were rechecked (14 Dec, #3722) on 2000 simulated runs of an independent Python port of
`rootedRule` (random connected port graphs with self-loops, up to 14 nodes; synchronous,
one-at-a-time, random-half and starving schedules): all dispersed, no violation.

The homes evolve by `TC.nextHome` (settled: its node; pending designated: the target; else kept)
and the stamps by `TC.nextDisc` (a new tree agent gets `t + 1`).  All clauses were checked on 560
simulated runs (graphs up to 30 nodes with loops; synchronous, one-at-a-time, random-half and
starving schedules; `ownscratch/lane1/3722/Check2.lean`), no violation.

This file also holds the order independence of the DFS decision and the acknowledgement
agreement (`TC.decideDfs_perm`, `TC.ack_perm`, `TC.ack_agree`, proved in #3722 before the split).

| source | Lean name | status |
|---|---|---|
| (helpers) minima, probe order, order-free lookups | `TC.foldl_min_perm`, `TC.probeOrder_nodup`, `TC.ehL_perm`, `TC.depthL_perm`, `TC.vacOK_perm`, `TC.findRec_perm`, `TC.resolve_perm` | PROVED |
| [Pattanayak2025OptimalAsync] Alg. 2/4/5, for `rootedRule`: the DFS decision does not depend on the order of the members | `TC.decideDfs_perm` | PROVED |
| the same, Alg. 5: owner and members read the same members; the acknowledgement computes the members' decision | `TC.ack_perm`, `TC.ack_agree` | PROVED |
| (definitions) the clauses, the certificate, the home and stamp updates | `TC.TreeAg`, `TC.OwnTree`, …, `TC.Cert`, `TC.nextHome`, `TC.nextDisc` | DEFINED |
| (helpers) the static walk of a scout: a non-direct record stays non-direct; the first step | `TC.resolve_noHelp`, `TC.walk_rk_ne`, `TC.swalk_rk_ne`, `TC.swalk_stop`, `TC.swalk_first` | PROVED |
| the static walk at the start resolves only at a settled agent | `TC.walk_init` | PROVED |
| the certificate holds after the start phase (`Inv` up to `t0`, `InitState` at `t0`), all twenty-eight clauses | `TC.init_cases`, `TC.cert_init` | PROVED |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem TC.foldl_min_le_init (l : List ℕ) : ∀ a, l.foldl min a ≤ a := by
  induction l with
  | nil => intro a; simp
  | cons x l ih => intro a; simp only [List.foldl]; exact (ih _).trans (min_le_left _ _)

theorem TC.foldl_min_le_mem (l : List ℕ) : ∀ a, ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l with
  | nil => intro a x hx; simp at hx
  | cons y l ih =>
    intro a x hx
    simp only [List.foldl]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (TC.foldl_min_le_init l _).trans (min_le_right _ _)
    · exact ih _ x hx

theorem TC.foldl_min_mem (l : List ℕ) : ∀ a, l.foldl min a = a ∨ l.foldl min a ∈ l := by
  induction l with
  | nil => intro a; simp
  | cons y l ih =>
    intro a
    simp only [List.foldl]
    rcases ih (min a y) with h | h
    · rw [h]
      rcases min_choice a y with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by rw [h']; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The minimum of a list does not depend on its order or on the starting element taken from it. -/
theorem TC.foldl_min_perm {l l' : List ℕ} (hp : l.Perm l') {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l') :
    l.foldl min a = l'.foldl min b := by
  have hm : l.foldl min a ∈ l := by
    rcases TC.foldl_min_mem l a with h | h
    · rw [h]; exact ha
    · exact h
  have hm' : l'.foldl min b ∈ l' := by
    rcases TC.foldl_min_mem l' b with h | h
    · rw [h]; exact hb
    · exact h
  exact le_antisymm (TC.foldl_min_le_mem l a _ (hp.mem_iff.mpr hm'))
    (TC.foldl_min_le_mem l' b _ (hp.mem_iff.mp hm))

theorem TC.uniq_nodup_aux (l : List ℕ) : ∀ acc : List ℕ, acc.Nodup →
    (l.foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) acc).Nodup := by
  induction l with
  | nil => intro acc h; exact h
  | cons x l ih =>
    intro acc h
    simp only [List.foldl]
    apply ih
    split
    · exact h
    · rename_i hx
      have hx' : x ∉ acc := by simpa using hx
      rw [List.nodup_append]
      refine ⟨h, List.nodup_singleton x, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      rintro rfl; exact hx' (hb ▸ ha)

theorem TC.probeOrder_nodup (deg : ℕ) (revN : ℕ → ℕ) (o : Reg) : (probeOrder deg revN o).Nodup := by
  unfold probeOrder uniq
  exact (TC.uniq_nodup_aux _ [] List.nodup_nil).filter _

theorem TC.getD_inj {l : List ℕ} (hl : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : l.getD i 0 = l.getD j 0) : i = j := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj] at h
  exact (hl.getElem_inj_iff).mp (by simpa using h)

theorem TC.ehL_perm {H H' : List View} (hp : H.Perm H') :
    ∀ f ℓ op, ehL H f ℓ op = ehL H' f ℓ op
  | 0, _, _ => rfl
  | f + 1, ℓ, op => by
    simp only [ehL, TC.ehL_perm hp f]
    have : RightCommutative (fun acc (h : View) => max acc (min 3 (1 + ehL H' f h.lab h.r.opn))) :=
      ⟨fun a b c => max_right_comm _ _ _⟩
    exact (hp.filter _).foldl_eq _

theorem TC.depthL_perm {H H' : List View} (hp : H.Perm H')
    (hH : ∀ a ∈ H, ∀ b ∈ H, a.lab = b.lab → a = b) : ∀ f ℓ, depthL H f ℓ = depthL H' f ℓ
  | 0, _ => rfl
  | f + 1, ℓ => by
    simp only [depthL]
    rw [List.find?_eq_find?_of_perm hp (fun x hx y hy => by
      have h1 := hx.2; have h2 := hy.2
      simp only [beq_iff_eq] at h1 h2
      exact hH _ hx.1 _ hy.1 (h1.trans h2.symm))]
    simp only [TC.depthL_perm hp hH f]

theorem TC.vacOK_perm {H H' : List View} (hp : H.Perm H')
    (hH : ∀ a ∈ H, ∀ b ∈ H, a.lab = b.lab → a = b) (ℓ fl : ℕ) (opn : Bool) :
    vacOK H ℓ fl opn = vacOK H' ℓ fl opn := by
  simp only [vacOK, TC.depthL_perm hp hH, TC.ehL_perm hp]

theorem TC.findRec_perm {H H' : List View} (hp : H.Perm H')
    (hH : ∀ a ∈ H, ∀ b ∈ H, 2 ≤ a.r.fLab → a.r.fLab = b.r.fLab → a.r.aPort = b.r.aPort → a = b)
    (a q : ℕ) : findRec H a q = findRec H' a q := by
  unfold findRec
  rw [List.find?_eq_find?_of_perm hp (fun x hx y hy => by
    have h1 := hx.2; have h2 := hy.2
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact hH _ hx.1 _ hy.1 (by omega) (by omega) (by omega))]

/-- The hypotheses on the members `ms` under which `decideDfs` ignores their order: distinct labels,
unique helper anchor records, distinct jobs in range of the owner's probe order. -/
structure TC.MsOk (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) : Prop where
  lab : ∀ a ∈ ms, ∀ b ∈ ms, a.lab = b.lab → a = b
  anch : ∀ a ∈ ms, ∀ b ∈ ms, a.role = 3 → b.role = 3 → 2 ≤ a.r.fLab → a.r.fLab = b.r.fLab →
    a.r.aPort = b.r.aPort → a = b
  job : ∀ a ∈ ms, ∀ b ∈ ms, 0 < a.r.job → a.r.job = b.r.job → a = b
  range : ∀ a ∈ ms, a.r.job ≤ (probeOrder deg revN o.r).length

theorem TC.resolve_perm {ms ms' : List View} (hp : ms.Perm ms')
    (hA : ∀ a ∈ ms, ∀ b ∈ ms, a.role = 3 → b.role = 3 → 2 ≤ a.r.fLab → a.r.fLab = b.r.fLab →
      a.r.aPort = b.r.aPort → a = b) (v : View) : resolve ms v = resolve ms' v := by
  have hf : ∀ a q, findRec (ms.filter (fun h => h.role == 3)) a q =
      findRec (ms'.filter (fun h => h.role == 3)) a q :=
    TC.findRec_perm (hp.filter _) (fun x hx y hy => by
      rw [List.mem_filter, beq_iff_eq] at hx hy
      exact hA x hx.1 y hy.1 hx.2 hy.2)
  simp only [resolve, hf]

/-- **Order independence of the DFS decision** (the core of the acknowledgement agreement): the owner
and every member compute `decideDfs` over the same members in different list orders; under `MsOk`
the result is the same. -/
theorem TC.decideDfs_perm (deg : ℕ) (revN : ℕ → ℕ) (o : View) {ms ms' : List View} (G : ℕ)
    (hp : ms.Perm ms') (hok : TC.MsOk deg revN o ms) :
    decideDfs deg revN o ms G = decideDfs deg revN o ms' G := by
  have hres := TC.resolve_perm hp hok.anch
  have hvac := TC.vacOK_perm (hp.filter (fun h => h.role == 3)) (fun x hx y hy => by
    rw [List.mem_filter] at hx hy; exact hok.lab x hx.1 y hy.1)
  have hPP : (ms.filterMap (fun m : View => if 0 < m.r.job then some (m.r.job - 1, resolve ms' m) else none)).Perm
      (ms'.filterMap (fun m : View => if 0 < m.r.job then some (m.r.job - 1, resolve ms' m) else none)) :=
    hp.filterMap _
  have hmemP : ∀ e ∈ ms.filterMap (fun m : View => if 0 < m.r.job then some (m.r.job - 1, resolve ms' m) else none),
      ∃ m ∈ ms, 0 < m.r.job ∧ e = (m.r.job - 1, resolve ms' m) := by
    intro e he
    obtain ⟨m, hm, hme⟩ := List.mem_filterMap.mp he
    split_ifs at hme with hj
    · exact ⟨m, hm, hj, (Option.some.inj hme).symm⟩
  have hsubP : ∀ c : ℕ, {x | x ∈ ms.filterMap (fun m : View => if 0 < m.r.job then some (m.r.job - 1, resolve ms' m) else none) ∧
      ((probeOrder deg revN o.r).getD x.1 0 == c) = true}.Subsingleton := by
    intro c x hx y hy
    obtain ⟨mx, hmx, hjx, rfl⟩ := hmemP x hx.1
    obtain ⟨my, hmy, hjy, rfl⟩ := hmemP y hy.1
    have h1 := hx.2; have h2 := hy.2
    simp only [beq_iff_eq] at h1 h2
    have hlx := hok.range mx hmx; have hly := hok.range my hmy
    have hidx : mx.r.job - 1 = my.r.job - 1 := TC.getD_inj (TC.probeOrder_nodup deg revN o.r)
      (by omega) (by omega) (h1.trans h2.symm)
    rw [hok.job mx hmx my hmy hjx (by omega)]
  have hU : (ms.filter (fun m : View => m.role == 2)).Perm (ms'.filter (fun m : View => m.role == 2)) :=
    hp.filter _
  have hfind : ∀ c, List.find? (fun e : ℕ × Option ℕ => (probeOrder deg revN o.r).getD e.1 0 == c)
      (ms.filterMap (fun m : View => if 0 < m.r.job then some (m.r.job - 1, resolve ms' m) else none)) =
      List.find? (fun e : ℕ × Option ℕ => (probeOrder deg revN o.r).getD e.1 0 == c)
      (ms'.filterMap (fun m : View => if 0 < m.r.job then some (m.r.job - 1, resolve ms' m) else none)) :=
    fun c => List.find?_eq_find?_of_perm hPP (hsubP c)
  have hpu := (hPP.filter (fun e : ℕ × Option ℕ => e.2.isNone)).map (fun x : ℕ × Option ℕ => x.1)
  unfold decideDfs
  dsimp only
  simp only [hres, hvac, hPP.any_eq, hfind]
  generalize List.map (fun x : ℕ × Option ℕ => x.1) (List.filter (fun e : ℕ × Option ℕ => e.2.isNone)
    (ms.filterMap (fun m : View => if 0 < m.r.job then some (m.r.job - 1, resolve ms' m) else none))) = u at hpu ⊢
  generalize List.map (fun x : ℕ × Option ℕ => x.1) (List.filter (fun e : ℕ × Option ℕ => e.2.isNone)
    (ms'.filterMap (fun m : View => if 0 < m.r.job then some (m.r.job - 1, resolve ms' m) else none))) = u' at hpu ⊢
  generalize List.filter (fun m : View => m.role == 2) ms = U at hU ⊢
  generalize List.filter (fun m : View => m.role == 2) ms' = U' at hU ⊢
  have hlen : U.length = U'.length := hU.length_eq
  have hno : (U.map (·.lab)).foldl min (U.headD ⟨0, 0, {}⟩).lab =
      (U'.map (·.lab)).foldl min (U'.headD ⟨0, 0, {}⟩).lab := by
    rcases U with _ | ⟨a, U⟩ <;> rcases U' with _ | ⟨b, U'⟩
    · rfl
    · exact absurd hU.length_eq (by simp)
    · exact absurd hU.length_eq (by simp)
    · exact TC.foldl_min_perm (hU.map _) (by simp) (by simp)
  simp only [hlen, hno]
  rcases u with _ | ⟨i0, is⟩ <;> rcases u' with _ | ⟨j0, js⟩
  · rfl
  · exact absurd hpu.length_eq (by simp)
  · exact absurd hpu.length_eq (by simp)
  · have hmin : is.foldl min i0 = js.foldl min j0 := by
      have h1 : is.foldl min i0 = (i0 :: is).foldl min i0 := by simp [List.foldl]
      have h2 : js.foldl min j0 = (j0 :: js).foldl min j0 := by simp [List.foldl]
      rw [h1, h2]
      exact TC.foldl_min_perm hpu (by simp) (by simp)
    simp only [hmin]


theorem TC.fromKey_toKey {D : ℕ} (m : AMem rootedDs D) : fromKey (toKey m) = viewOf m := by
  simp [fromKey, toKey, viewOf, Nat.unpair_pair]

theorem TC.osOf_coe {D : ℕ} (others : Multiset (AMem rootedDs D)) :
    ((sh_osOf others : List View) : Multiset View) = others.map viewOf := by
  simp only [sh_osOf]
  rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  congr 1
  funext m
  exact TC.fromKey_toKey m

theorem TC.coLights_filter {n k D : ℕ} (pos : Fin k → Fin n) (L : Fin k → AMem rootedDs D)
    (q : View → Bool) (i : Fin k) :
    ((coLights pos L i).map viewOf).filter (fun v => q v = true) =
      (Finset.univ.filter (fun a => a ≠ i ∧ pos a = pos i ∧ q (viewOf (L a)) = true)).val.map
        (fun a => viewOf (L a)) := by
  unfold coLights
  rw [Multiset.map_map, Multiset.filter_map, Finset.filter_val, Finset.filter_val, Multiset.filter_filter]
  apply congrArg
  apply Multiset.filter_congr
  intro a _
  simp only [Function.comp]
  tauto

theorem TC.coe_filter (l : List View) (q : View → Bool) :
    ((l.filter q : List View) : Multiset View) = (l : Multiset View).filter (fun v => q v = true) := by
  rw [Multiset.filter_coe]; simp

theorem TC.isMem_viewOf {D : ℕ} (m : AMem rootedDs D) :
    isMem (viewOf m) = true ↔ m.mem.data.val = 2 ∨ m.mem.data.val = 3 := by
  simp [isMem, viewOf]

/-- **The owner and a member read the same members** (the list half of `AckAgree`): at a node where
the owner `o` is settled and every member has mode `0` and head `lab o`, the members `ms` that a
member `w` reads (`(me :: os).filter isMem`, = `FF.msOf`) and the group `grp` that the owner reads in `stepSettled` are
permutations of each other. -/
theorem TC.ack_perm {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (w o : Fin k)
    (hpos : R.pos t o = R.pos t w) (hw : (R.lt t w).mem.data.val = 2 ∨ (R.lt t w).mem.data.val = 3)
    (ho : (R.lt t o).mem.data.val = 1)
    (hgrp : ∀ j, R.pos t j = R.pos t w → ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) →
      (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab o) :
    ((viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).filter isMem).Perm ((sh_osOf (coLights (R.pos t) (R.lt t) o)).filter
      (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t o)).lab)) := by
  classical
  rw [← Multiset.coe_eq_coe, TC.coe_filter, TC.coe_filter, ← Multiset.cons_coe,
    TC.osOf_coe, TC.osOf_coe, Multiset.filter_cons_of_pos (p := fun v : View => isMem v = true) _ ((TC.isMem_viewOf _).mpr hw),
    TC.coLights_filter, TC.coLights_filter]
  have hlab : (viewOf (R.lt t o)).lab = R.lab o := by
    simp [viewOf, ARun.label_eq R t o]
  have hS : (Finset.univ.filter (fun a => R.pos t a = R.pos t w ∧ isMem (viewOf (R.lt t a)) = true)) =
      insert w (Finset.univ.filter (fun a => a ≠ w ∧ R.pos t a = R.pos t w ∧
        isMem (viewOf (R.lt t a)) = true)) := by
    ext a
    by_cases haw : a = w
    · subst haw; simp [(TC.isMem_viewOf _).mpr hw]
    · simp [haw]
  have hnot : w ∉ Finset.univ.filter (fun a => a ≠ w ∧ R.pos t a = R.pos t w ∧
      isMem (viewOf (R.lt t a)) = true) := by simp
  have hO : (Finset.univ.filter (fun a => a ≠ o ∧ R.pos t a = R.pos t o ∧
      (isMem (viewOf (R.lt t a)) && (viewOf (R.lt t a)).r.mode == 0 &&
        (viewOf (R.lt t a)).r.head == (viewOf (R.lt t o)).lab) = true)) =
      Finset.univ.filter (fun a => R.pos t a = R.pos t w ∧ isMem (viewOf (R.lt t a)) = true) := by
    apply Finset.filter_congr
    intro a _
    rw [hpos, hlab]
    constructor
    · intro h
      simp only [Bool.and_eq_true] at h
      exact ⟨h.2.1, h.2.2.1.1⟩
    · rintro ⟨hp, hm⟩
      have hm' := (TC.isMem_viewOf _).mp hm
      obtain ⟨h0, hh⟩ := hgrp a hp hm'
      refine ⟨fun hao => ?_, hp, ?_⟩
      · subst hao; omega
      · simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨hm, h0⟩, hh⟩
  rw [hO, hS, Finset.insert_val_of_notMem hnot, Multiset.map_cons]


/-- **The acknowledgement agrees with the members' decision**: at a node where the owner `o` is
settled and every member has mode `0` and head `lab o`, the decision the owner computes in
`stepSettled` from its group equals the one the member `w` computes from its members, whenever
`TC.MsOk` holds for the latter (distinct labels, unique anchors, distinct jobs in range). -/
theorem TC.ack_agree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (w o : Fin k)
    (hpos : R.pos t o = R.pos t w) (hw : (R.lt t w).mem.data.val = 2 ∨ (R.lt t w).mem.data.val = 3)
    (ho : (R.lt t o).mem.data.val = 1)
    (hgrp : ∀ j, R.pos t j = R.pos t w → ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) →
      (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab o)
    (deg : ℕ) (revN : ℕ → ℕ) (G : ℕ)
    (hok : TC.MsOk deg revN (viewOf (R.lt t o))
      ((viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).filter isMem)) :
    decideDfs deg revN (viewOf (R.lt t o))
        ((sh_osOf (coLights (R.pos t) (R.lt t) o)).filter
          (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t o)).lab)) G =
      decideDfs deg revN (viewOf (R.lt t o))
        ((viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).filter isMem) G :=
  (TC.decideDfs_perm deg revN _ G (TC.ack_perm R t w o hpos hw ho hgrp) hok).symm


/-! ## The certificate -/

/-- One move through the port `q`. -/
def TC.mvP {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (v : Fin n)
    (q : ℕ) : Fin n :=
  stepTo G v (toAct D (some q))

/-- The node a scout reaches by walking its stack back. -/
def TC.backTo {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (r : Reg) :
    ℕ → Fin n → Fin n
  | 0, v => v
  | m + 1, v => TC.backTo G r m (TC.mvP G v (getS r (m + 1)))

/-- A designated forward member (decided, not yet executed). -/
def TC.DesigF {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k) :
    Prop :=
  IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧ (decode (R.lt t c).reg).dkind = 2 ∧
    (decode (R.lt t c).reg).dnew = R.lab c + 1

/-- A designated member of a move (forward or retrace), not yet executed. -/
def TC.Pending {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k) :
    Prop :=
  IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧ (decode (R.lt t c).reg).dnew = R.lab c + 1 ∧
    ((decode (R.lt t c).reg).dkind = 2 ∨ (decode (R.lt t c).reg).dkind = 4 ∨
      (decode (R.lt t c).reg).dkind = 5)

/-- An agent of the DFS tree: settled, helper, or designated forward. -/
def TC.TreeAg {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k) :
    Prop :=
  (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3 ∨ TC.DesigF R t c

/-- Where a member belongs: its node, or for a scout (stage `2`) the end of its way back. -/
def TC.baseOf {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    Fin n :=
  if (decode (R.lt t i).reg).stage = 2 then
    TC.backTo R.G (decode (R.lt t i).reg) (decode (R.lt t i).reg).slen (R.pos t i)
  else R.pos t i

/-- The retrace sibling pointer `cy` (mode `2`) at the node owned by `a` names a tree child of `a`. -/
def TC.CarryOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (a : Fin k)
    (m cy : ℕ) : Prop :=
  m = 2 → 0 < cy → ∃ c, TC.TreeAg R t c ∧ (decode (R.lt t c).reg).par = R.lab a + 1 ∧
    (decode (R.lt t c).reg).pAt + 1 = cy

/-- Node `x` is **visited** by round `t`: a settled agent stood on it at a round `s ≤ t`. -/
def TC.Visited {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (x : Fin n) :
    Prop :=
  ∃ s ≤ t, ∃ j, (R.lt s j).mem.data.val = 1 ∧ R.pos s j = x

/-- The `f`-port of an owner record: port `1` when port `0` is a loop, else port `0`. -/
def TC.fPort (r : Reg) : ℕ := if r.loop0 = 1 then 1 else 0

/-- **Basic facts**: team size, no fresh agent, kinds of designated records. -/
def TC.BasicOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i, (decode (R.lt t i).reg).kk = k) ∧ (∀ i, (R.lt t i).mem.data.val ≠ 0) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 →
    (decode (R.lt t i).reg).dnew = R.lab i + 1 →
    (decode (R.lt t i).reg).dkind = 2 ∨ (decode (R.lt t i).reg).dkind = 4 ∨
      (decode (R.lt t i).reg).dkind = 5) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 →
    (decode (R.lt t i).reg).dnew = R.lab i + 1 →
    ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) →
    (R.lt t i).mem.data.val = 3)

/-- **The DFS tree** (I1-I5): homes of settled and pending designated agents; parent, last-child
and previous-sibling records. -/
def TC.OwnTree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  (∀ c, (R.lt t c).mem.data.val = 1 → R.pos t c = home c) ∧
  (∀ c, TC.Pending R t c → home c = TC.mvP R.G (R.pos t c) (decode (R.lt t c).reg).dport) ∧
  (∀ c, TC.TreeAg R t c → 0 < (decode (R.lt t c).reg).par → ∃ a,
    R.lab a + 1 = (decode (R.lt t c).reg).par ∧
    ((R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) ∧
    home c = TC.mvP R.G (home a) (decode (R.lt t c).reg).pAt ∧
    home a = TC.mvP R.G (home c) (decode (R.lt t c).reg).pPort) ∧
  (∀ c, ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
    0 < (decode (R.lt t c).reg).last → ∃ c', TC.TreeAg R t c' ∧
      (decode (R.lt t c').reg).par = R.lab c + 1 ∧
      (decode (R.lt t c').reg).pAt + 1 = (decode (R.lt t c).reg).last) ∧
  (∀ c, TC.TreeAg R t c → 0 < (decode (R.lt t c).reg).sib → ∃ c', TC.TreeAg R t c' ∧
      (decode (R.lt t c').reg).par = (decode (R.lt t c).reg).par ∧
      (decode (R.lt t c').reg).pAt + 1 = (decode (R.lt t c).reg).sib)

/-- **Scouts** (I7): stack shape and a valid probe port. -/
def TC.OwnScout {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 1 →
    (decode (R.lt t i).reg).slen = 0 ∧ (decode (R.lt t i).reg).fs = 0 ∧
    (0 < (decode (R.lt t i).reg).job → (decode (R.lt t i).reg).jport < R.G.degree (R.pos t i))) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 2 →
    ((decode (R.lt t i).reg).wph = 1 ∧ (decode (R.lt t i).reg).slen = 1 ∧
        (decode (R.lt t i).reg).fs = 0) ∨
    ((decode (R.lt t i).reg).wph = 2 ∧
      (((decode (R.lt t i).reg).fs = 1 ∧ (decode (R.lt t i).reg).slen = 2) ∨
        ((decode (R.lt t i).reg).fs = 2 ∧
          ((decode (R.lt t i).reg).slen = 3 ∨ (decode (R.lt t i).reg).slen = 4)))) ∨
    ((decode (R.lt t i).reg).wph = 3 ∧
      (((decode (R.lt t i).reg).fs = 1 ∧ (decode (R.lt t i).reg).slen = 3) ∨
        ((decode (R.lt t i).reg).fs = 2 ∧
          ((decode (R.lt t i).reg).slen = 4 ∨ (decode (R.lt t i).reg).slen = 5)))) ∨
    ((decode (R.lt t i).reg).wph = 4 ∧ 1 ≤ (decode (R.lt t i).reg).slen ∧
      (decode (R.lt t i).reg).slen ≤ 5))

/-- **Modes** (I6a, I6b, I10, J1, J2): the owner of the head of a DFS-mode member; the target of a
recorded DFS move; the owner at a Retrace position and the carried sibling. -/
def TC.OwnMode {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 → ∃ o,
    R.lab o = (decode (R.lt t i).reg).head ∧ TC.TreeAg R t o ∧ home o = TC.baseOf R t i) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 → (decode (R.lt t i).reg).stage ≠ 0 →
    ∀ o, R.lab o = (decode (R.lt t i).reg).head →
      (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 → (decode (R.lt t i).reg).stage = 4 →
    ((decode (R.lt t i).reg).dkind = 2 ∨ (decode (R.lt t i).reg).dkind = 3) → ∃ a,
      R.lab a = (decode (R.lt t i).reg).dhead ∧
      ((decode (R.lt t i).reg).dkind = 2 → (decode (R.lt t i).reg).dnew = R.lab a + 1) ∧
      ((TC.TreeAg R t a ∧ home a = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport) ∨
        ((decode (R.lt t i).reg).dkind = 2 ∧ (R.lt t a).mem.data.val = 2 ∧
          (decode (R.lt t a).reg).stage = 3 ∧ (decode (R.lt t a).reg).mode = 0 ∧
          R.pos t a = R.pos t i))) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode ≠ 0 → (decode (R.lt t i).reg).stage = 0 →
    ∃ a, TC.TreeAg R t a ∧ home a = R.pos t i ∧ ((R.lt t a).mem.data.val = 1 ∨ TC.Pending R t a) ∧
      TC.CarryOk R t a (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode ≠ 0 → (decode (R.lt t i).reg).stage = 4 →
    ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) →
    ∃ a, TC.TreeAg R t a ∧ home a = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport ∧
      ((R.lt t a).mem.data.val = 1 ∨ TC.Pending R t a ∨
        (IsMember R t a ∧ (decode (R.lt t a).reg).stage = 0 ∧
          (decode (R.lt t i).reg).dnew = R.lab a + 1 ∧ R.pos t a = R.pos t i)) ∧
      TC.CarryOk R t a (decode (R.lt t i).reg).dmode (decode (R.lt t i).reg).dcarry)

/-- **Homes**: distinct on tree agents; a node is visited iff it is the home of a settled agent or a
helper; the home of a designated forward member is unvisited. -/
def TC.HomesOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  (∀ c c', TC.TreeAg R t c → TC.TreeAg R t c' → home c = home c' → c = c') ∧
  (∀ c, ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) → TC.Visited R t (home c)) ∧
  (∀ x, TC.Visited R t x → ∃ c,
    ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) ∧ home c = x) ∧
  (∀ c, TC.DesigF R t c → ¬ TC.Visited R t (home c))

/-- **Discovery order**: stamps are at most `t`, and the parent of a tree agent has a smaller stamp. -/
def TC.DiscOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (disc : Fin k → ℕ) : Prop :=
  (∀ c, TC.TreeAg R t c → disc c ≤ t) ∧
  (∀ c, TC.TreeAg R t c → 0 < (decode (R.lt t c).reg).par → ∃ a,
    R.lab a + 1 = (decode (R.lt t c).reg).par ∧ disc a < disc c)

/-- **Anchors** of owners (settled agents and helpers): a record `fLab ≥ 2` names the tree agent
owning the `f`-neighbour of the home, `aPort` is the port back; `loop0 = 1` is a loop at port `0`. -/
def TC.AnchorsOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ c, ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
    (2 ≤ (decode (R.lt t c).reg).fLab →
      TC.fPort (decode (R.lt t c).reg) < R.G.degree (home c) ∧
      (decode (R.lt t c).reg).aPort = sh_revOf (R.G.rev (home c)) (TC.fPort (decode (R.lt t c).reg)) ∧
      ∃ a, TC.TreeAg R t a ∧ R.lab a + 2 = (decode (R.lt t c).reg).fLab ∧
        home a = TC.mvP R.G (home c) (TC.fPort (decode (R.lt t c).reg))) ∧
    ((decode (R.lt t c).reg).loop0 = 1 → 0 < R.G.degree (home c) ∧ TC.mvP R.G (home c) 0 = home c)

open Classical in
/-- **The group**: members agree on `gsz/mode/head/carry` outside stage `DEC` and inside it; a member
out of `DEC` beside one in `DEC` still carries the common fields or has executed (stage `0`, the
recorded fields); with nobody in `DEC` the group size is the number of members. -/
def TC.GroupOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i j, IsMember R t i → IsMember R t j → (decode (R.lt t i).reg).stage ≠ 4 →
    (decode (R.lt t j).reg).stage ≠ 4 →
    (decode (R.lt t i).reg).gsz = (decode (R.lt t j).reg).gsz ∧
    (decode (R.lt t i).reg).mode = (decode (R.lt t j).reg).mode ∧
    ((decode (R.lt t i).reg).mode = 0 → (decode (R.lt t i).reg).head = (decode (R.lt t j).reg).head) ∧
    (decode (R.lt t i).reg).carry = (decode (R.lt t j).reg).carry) ∧
  (∀ i j, IsMember R t i → IsMember R t j → (decode (R.lt t i).reg).stage = 4 →
    (decode (R.lt t j).reg).stage = 4 →
    (decode (R.lt t i).reg).gsz = (decode (R.lt t j).reg).gsz ∧
    (decode (R.lt t i).reg).mode = (decode (R.lt t j).reg).mode ∧
    (decode (R.lt t i).reg).head = (decode (R.lt t j).reg).head ∧
    (decode (R.lt t i).reg).carry = (decode (R.lt t j).reg).carry) ∧
  (∀ i j, IsMember R t i → IsMember R t j → (decode (R.lt t i).reg).stage = 4 →
    (decode (R.lt t j).reg).stage ≠ 4 → (decode (R.lt t i).reg).dkind ≠ 6 →
    ((decode (R.lt t j).reg).gsz = (decode (R.lt t i).reg).gsz ∧
      (decode (R.lt t j).reg).mode = (decode (R.lt t i).reg).mode ∧
      (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head ∧
      (decode (R.lt t j).reg).carry = (decode (R.lt t i).reg).carry) ∨
    ((decode (R.lt t j).reg).stage = 0 ∧
      (decode (R.lt t j).reg).gsz = (decode (R.lt t i).reg).dG ∧
      (decode (R.lt t j).reg).mode = (decode (R.lt t i).reg).dmode ∧
      ((decode (R.lt t j).reg).mode = 0 → (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).dhead) ∧
      (decode (R.lt t j).reg).carry = (decode (R.lt t i).reg).dcarry)) ∧
  ((∀ i, IsMember R t i → (decode (R.lt t i).reg).stage ≠ 4) → ∀ i, IsMember R t i →
    (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t i).reg).gsz)

/-- **Jobs**: distinct, and in range of the probe order of the owner of the head at its home. -/
def TC.JobsOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  (∀ i j, IsMember R t i → IsMember R t j → 0 < (decode (R.lt t i).reg).job →
    (decode (R.lt t i).reg).job = (decode (R.lt t j).reg).job → i = j) ∧
  (∀ i o, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
    ((decode (R.lt t i).reg).stage = 1 ∨ (decode (R.lt t i).reg).stage = 2 ∨
      (decode (R.lt t i).reg).stage = 3) →
    0 < (decode (R.lt t i).reg).job → R.lab o = (decode (R.lt t i).reg).head →
    (decode (R.lt t i).reg).job ≤ (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
      (decode (R.lt t o).reg)).length)

/-- **Decision synchronisation**: `Agree`, and once a member of a DFS decision has executed (a member
out of stages `3`/`4`), the owner of the head has acknowledged (`tick = dtgt`). -/
def TC.SyncOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  Agree R t ∧
  ∀ i o, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode = 0 →
    ((decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3) →
    (∃ j, IsMember R t j ∧ (decode (R.lt t j).reg).stage ≠ 3 ∧ (decode (R.lt t j).reg).stage ≠ 4) →
    R.lab o = (decode (R.lt t i).reg).head → (decode (R.lt t o).reg).tick = (decode (R.lt t i).reg).dtgt

/-! ## Clauses added by the restub ruling of 14 Dec (#3680, #3739, #3742, #3744-#3747, #3751) -/

/-- The members a member `w` reads at its node (`(me :: os).filter isMem` in `stepMember`). -/
noncomputable def TC.msAt {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) : List View :=
  (viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).filter isMem

open Classical in
/-- All members, as views (in some order; `resolve` ignores it under unique anchor records). -/
noncomputable def TC.allMs {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) :
    List View :=
  (Finset.univ.filter (fun j => IsMember R t j)).toList.map (fun j => viewOf (R.lt t j))

/-- The owner of the head of member `i` has **acknowledged** `i`'s record: every agent at `i`'s node
labelled `head`, settled or a member, has `tick = dtgt` (vacuous once the owner has left). -/
def TC.Acked {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    Prop :=
  ∀ o, R.pos t o = R.pos t i → R.lab o = (decode (R.lt t i).reg).head →
    ((R.lt t o).mem.data.val = 1 ∨ IsMember R t o) →
    (decode (R.lt t o).reg).tick = (decode (R.lt t i).reg).dtgt

/-- A member holding a not yet executed DFS record of kind `1`, `2` or `3`. -/
def TC.DfsRec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    Prop :=
  IsMember R t i ∧ (decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).mode = 0 ∧
    ((decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3)

/-- **Parent ports** (#3680, I3 validity): the parent port `pAt` of a tree agent is a valid port at
the home of its parent, and `pPort` is the port of the far end back. -/
def TC.ParPortOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ c a, TC.TreeAg R t c → 0 < (decode (R.lt t c).reg).par →
    R.lab a + 1 = (decode (R.lt t c).reg).par →
    ∃ hq : (decode (R.lt t c).reg).pAt < D, (decode (R.lt t c).reg).pAt < R.G.degree (home a) ∧
      (decode (R.lt t c).reg).pPort = (R.G.rev (home a) ⟨_, hq⟩).val

/-- **Records** (#3739): (M1) a designated forward member has recorded its parent from the
decision (`par = head + 1`, `pAt = dport`, `pPort` the port back, `last = 0`: no child yet, #3739
Cex); (M2) before the owner's
acknowledgement a DFS-mode record equals the decision the owner recomputes from the members at
the node. -/
def TC.RecOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ c, TC.DesigF R t c →
    (decode (R.lt t c).reg).par = (decode (R.lt t c).reg).head + 1 ∧
    (decode (R.lt t c).reg).pAt = (decode (R.lt t c).reg).dport ∧
    (decode (R.lt t c).reg).pPort =
      sh_revOf (R.G.rev (R.pos t c)) (decode (R.lt t c).reg).dport ∧
    (decode (R.lt t c).reg).last = 0) ∧
  (∀ i o, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode = 0 →
    R.pos t o = R.pos t i → R.lab o = (decode (R.lt t i).reg).head →
    ((R.lt t o).mem.data.val = 1 ∨ IsMember R t o) →
    (decode (R.lt t o).reg).tick ≠ (decode (R.lt t i).reg).dtgt →
    decode (R.lt t i).reg = withDec (decode (R.lt t i).reg)
      (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t o))
        (TC.msAt R t i) (decode (R.lt t i).reg).gsz))

/-- **Decisions and execution** (#3751): (S3) a DFS record is held in mode `0`; (S4) once the
owner has acknowledged a DFS record, every member outside `DEC` has executed it (stage `0`, the
recorded group fields). -/
def TC.DecSyncOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 →
    ((decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3) → (decode (R.lt t i).reg).mode = 0) ∧
  (∀ i, TC.DfsRec R t i → TC.Acked R t i → ∀ j, IsMember R t j →
    (decode (R.lt t j).reg).stage ≠ 4 →
    (decode (R.lt t j).reg).stage = 0 ∧
    (decode (R.lt t j).reg).gsz = (decode (R.lt t i).reg).dG ∧
    (decode (R.lt t j).reg).mode = (decode (R.lt t i).reg).dmode ∧
    ((decode (R.lt t j).reg).mode = 0 → (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).dhead) ∧
    (decode (R.lt t j).reg).carry = (decode (R.lt t i).reg).dcarry)

open Classical in
/-- **Counting during `DEC`** (#3745 B): before the acknowledgement of a DFS record the members are
the `gsz` members of the group; after it, the non-designated members still in `DEC` and the members
out of `DEC` (executed) are `dG` together. -/
def TC.DecCountOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, TC.DfsRec R t i →
    (TC.Acked R t i →
      (Finset.univ.filter (fun j => IsMember R t j ∧ (decode (R.lt t j).reg).stage = 4 ∧
          (decode (R.lt t j).reg).dnew ≠ R.lab j + 1)).card +
        (Finset.univ.filter (fun j => IsMember R t j ∧ (decode (R.lt t j).reg).stage ≠ 4)).card =
      (decode (R.lt t i).reg).dG) ∧
    (¬ TC.Acked R t i →
      (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t i).reg).gsz)

/-- **Probe soundness** (#3742, #3744; content of #3549/#3655-#3660): for a DFS-mode member with a
job, returned (stage `3`) or decided and not yet acknowledged (stage `4`), with `x` the neighbour of
the owner's home through the probed port: `resolve = none` means `x` is unvisited, `some l` means
`x` is the home of the settled agent or helper labelled `l`. -/
def TC.ProbeOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ i o, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
    ((decode (R.lt t i).reg).stage = 3 ∨
      ((decode (R.lt t i).reg).stage = 4 ∧ ¬ TC.Acked R t i)) →
    0 < (decode (R.lt t i).reg).job → R.lab o = (decode (R.lt t i).reg).head →
    (resolve (TC.allMs R t) (viewOf (R.lt t i)) = none →
      ¬ TC.Visited R t (TC.mvP R.G (home o)
        ((probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
          (decode (R.lt t o).reg)).getD ((decode (R.lt t i).reg).job - 1) 0))) ∧
    (∀ l, resolve (TC.allMs R t) (viewOf (R.lt t i)) = some l → ∃ a,
      ((R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) ∧ R.lab a = l ∧
      home a = TC.mvP R.G (home o)
        ((probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
          (decode (R.lt t o).reg)).getD ((decode (R.lt t i).reg).job - 1) 0))

open Classical in
/-- **Exact jobs** (#3746): a DFS-mode member in stages `1`-`3` (or in `DEC` before the
acknowledgement) has the job `ptr + rank + 1` of the owner `o` of its head, `rank` the number of
members with a smaller label, or `0` when `ptr + rank` is past the probe order. -/
def TC.JobsExact {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ i o, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
    ((decode (R.lt t i).reg).stage = 1 ∨ (decode (R.lt t i).reg).stage = 2 ∨
      (decode (R.lt t i).reg).stage = 3 ∨
      ((decode (R.lt t i).reg).stage = 4 ∧ ¬ TC.Acked R t i)) →
    R.lab o = (decode (R.lt t i).reg).head →
    ((decode (R.lt t o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab i)).card <
        (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
          (decode (R.lt t o).reg)).length →
      (decode (R.lt t i).reg).job = (decode (R.lt t o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab i)).card + 1) ∧
    ((probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
          (decode (R.lt t o).reg)).length ≤ (decode (R.lt t o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab i)).card →
      (decode (R.lt t i).reg).job = 0)

/-- **The root** (#3739, #3741, ruling 14 Dec 17:42): the agent of label `0` is settled with no
parent (it settles at the root in the start phase, `stepInit`, and a vacating decision needs a
parent, so it never becomes a helper). -/
def TC.RootOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ z, R.lab z = 0 → (R.lt t z).mem.data.val = 1 ∧ (decode (R.lt t z).reg).par = 0

/-! ## Clauses added by the third extension ruling of 14 Dec 19:44 (#3842, #3843, #3844) -/

open Classical in
/-- **The group at the node of an open DFS-mode decision** (#3842): before the acknowledgement of a
DFS-mode record (kind `1`, `2`, `3` or `6`) every member at the node is in DFS mode with the same
head; and before the acknowledgement of a kind-`6` record the members are the `gsz` members of the
group (the `¬ Acked` half of `TC.DecCountOk`, extended to kind `6`). -/
def TC.GrpNode {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i j, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode = 0 →
    ((decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3 ∨ (decode (R.lt t i).reg).dkind = 6) →
    ¬ TC.Acked R t i → IsMember R t j → R.pos t j = R.pos t i →
    (decode (R.lt t j).reg).mode = 0 ∧
      (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode = 0 →
    (decode (R.lt t i).reg).dkind = 6 → ¬ TC.Acked R t i →
    (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t i).reg).gsz)

/-- **Record kinds in `DEC`** (#3843): a DFS-mode member holds a `decideDfs` kind (`1`, `2`, `3`,
`6`), a Retrace-mode member a `decideRet` kind (`4`, `5`, `6`), and a Retrace move (kind `4`/`5`)
stays in Retrace mode (`dmode ≠ 0`). -/
def TC.DecKindOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 →
    ((decode (R.lt t i).reg).mode = 0 →
      (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
        (decode (R.lt t i).reg).dkind = 3 ∨ (decode (R.lt t i).reg).dkind = 6) ∧
    ((decode (R.lt t i).reg).mode ≠ 0 →
      (decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5 ∨
        (decode (R.lt t i).reg).dkind = 6) ∧
    (((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) →
      (decode (R.lt t i).reg).dmode ≠ 0)

/-- **An unsettled agent remains in DFS mode** (#3844): (U1) while a DFS-mode member is outside
`DEC`, some agent is unsettled (role `2`); (U2, the inductive form) a not yet executed DFS record
(kind `1`/`2`/`3`) that keeps DFS mode (`dmode = 0`) leaves an unsettled agent, for kind `2` one
that is not the designee (`decideDfs` sets `mode' = 0` only with at least two unsettled members). -/
def TC.UnsOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 → (decode (R.lt t i).reg).stage ≠ 4 →
    ∃ j, (R.lt t j).mem.data.val = 2) ∧
  (∀ i, TC.DfsRec R t i → (decode (R.lt t i).reg).dmode = 0 → ∃ j, (R.lt t j).mem.data.val = 2 ∧
    ((decode (R.lt t i).reg).dkind = 2 → (decode (R.lt t i).reg).dnew ≠ R.lab j + 1))

/-! ## Clauses added by the fourth extension ruling of 15 Dec (#3742, #3744-#3747)

Found and checked with an inductiveness checker (`ownscratch/lane2/3722/{cert,ind,walk}.py`): on
tiny port graphs (at most 4 nodes, at most 4 agents), states satisfying every clause (reachable states
and perturbed ones) were stepped under every activation subset, and every clause was checked
again one round later. -/

/-- **Designated anchor record** (E1, #3744): a designated forward member has already written the
anchor fields it settles with (`loop0 = 0`; `fLab`/`aPort` name the parent when port `pPort` is
`0` at the target). -/
def TC.DesigAnchOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ c, TC.DesigF R t c →
    (decode (R.lt t c).reg).loop0 = 0 ∧
    (decode (R.lt t c).reg).fLab = (if (decode (R.lt t c).reg).pPort = 0 then
      (decode (R.lt t c).reg).par + 1 else 0) ∧
    (decode (R.lt t c).reg).aPort = (if (decode (R.lt t c).reg).pPort = 0 then
      (decode (R.lt t c).reg).pAt else 0)

/-- **Unrecorded loop** (E2, #3744): an owner with `loop0 = 0` at a node whose port `0` is a loop has
no anchor (`fLab < 2`). -/
def TC.Loop0Ok {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ c, ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
    (decode (R.lt t c).reg).loop0 = 0 → 0 < R.G.degree (home c) →
    TC.mvP R.G (home c) 0 = home c → (decode (R.lt t c).reg).fLab < 2

/-- **Stop records** (E3, #3746, #3747): while a DFS-mode member holds a stop record (kind `6`), every
member is in stage `3` or `4` in DFS mode with the same head, and in stage `4` once the record is
acknowledged. -/
def TC.StopOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 4 → (decode (R.lt t j).reg).mode = 0 →
    (decode (R.lt t j).reg).dkind = 6 → ∀ i, IsMember R t i →
      ((decode (R.lt t i).reg).stage = 3 ∨ (decode (R.lt t i).reg).stage = 4) ∧
      (decode (R.lt t i).reg).mode = 0 ∧
      (decode (R.lt t i).reg).head = (decode (R.lt t j).reg).head ∧
      (TC.Acked R t j → (decode (R.lt t i).reg).stage = 4)

open Classical in
/-- **The Retrace group** (E4, #3745): for a Retrace-mode member `i` holding a Retrace record
(kind `4`, `5` or `6`): (R0) the members in stage `DEC` stand at `i`'s node; (R1) every other member
has executed the record (and stands at its target) or has not decided yet (and stands at `i`'s
node with `i`'s group fields); (R2) the members other than the designated one number `dG`. -/
def TC.RetGrpOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode ≠ 0 →
    ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5 ∨
      (decode (R.lt t i).reg).dkind = 6) →
    (∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 4 → R.pos t j = R.pos t i) ∧
    (∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4 →
      ((decode (R.lt t j).reg).stage = 0 ∧
        (decode (R.lt t j).reg).gsz = (decode (R.lt t i).reg).dG ∧
        (decode (R.lt t j).reg).mode = (decode (R.lt t i).reg).dmode ∧
        (decode (R.lt t j).reg).carry = (decode (R.lt t i).reg).dcarry ∧
        (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).dhead ∧
        R.pos t j = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport) ∨
      ((decode (R.lt t j).reg).stage = 0 ∧
        (decode (R.lt t j).reg).gsz = (decode (R.lt t i).reg).gsz ∧
        (decode (R.lt t j).reg).mode = (decode (R.lt t i).reg).mode ∧
        (decode (R.lt t j).reg).carry = (decode (R.lt t i).reg).carry ∧
        (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head ∧
        R.pos t j = R.pos t i)) ∧
    (Finset.univ.filter (fun j => IsMember R t j ∧
      R.lab j + 1 ≠ (decode (R.lt t i).reg).dnew)).card = (decode (R.lt t i).reg).dG

/-- **Retrace records** (E13, #3745): while some member at its node has not decided, a Retrace-mode
member in stage `DEC` holds the record that `decideRet` computes now from a settled agent of the node. -/
def TC.RetRecOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i o, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode ≠ 0 →
    (∃ j, IsMember R t j ∧ (decode (R.lt t j).reg).stage = 0 ∧ R.pos t j = R.pos t i) →
    R.pos t o = R.pos t i → (R.lt t o).mem.data.val = 1 →
    decRec (decode (R.lt t i).reg) = decRec (withDec (decode (R.lt t i).reg)
      (decideRet (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).mode
        (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz))

/-- **Register shapes** (E6-E9, E11, E12, E15; #3745-#3747): (1) a member in stage `0` has a cleared
scout record; (2) a settled agent and (3) a DFS-mode member have `carry = 0`; (4) a kind-`1` record
keeps the group fields; (5) a DFS-mode record has `dcarry = 0`, `dmode ≤ 1`, and `dmode = 0` unless
its kind is `2`; (6) a Retrace-mode member is in stage `0` or `4`; (7) Retrace-mode members outside
stage `DEC` agree on `head` with every member outside `DEC`; (8) modes are at most `2`. -/
def TC.ShapeOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 0 →
    clearScout (decode (R.lt t i).reg) = decode (R.lt t i).reg) ∧
  (∀ i, (R.lt t i).mem.data.val = 1 → (decode (R.lt t i).reg).carry = 0) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 → (decode (R.lt t i).reg).carry = 0) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).dkind = 1 →
    (decode (R.lt t i).reg).dnew = 0 ∧ (decode (R.lt t i).reg).dG = (decode (R.lt t i).reg).gsz ∧
    (decode (R.lt t i).reg).dmode = (decode (R.lt t i).reg).mode ∧
    (decode (R.lt t i).reg).dhead = (decode (R.lt t i).reg).head ∧
    (decode (R.lt t i).reg).dcarry = (decode (R.lt t i).reg).carry) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode = 0 →
    (decode (R.lt t i).reg).dcarry = 0 ∧ (decode (R.lt t i).reg).dmode ≤ 1 ∧
    ((decode (R.lt t i).reg).dkind ≠ 2 → (decode (R.lt t i).reg).dmode = 0)) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode ≠ 0 →
    (decode (R.lt t i).reg).stage = 0 ∨ (decode (R.lt t i).reg).stage = 4) ∧
  (∀ i j, IsMember R t i → IsMember R t j → (decode (R.lt t i).reg).mode ≠ 0 →
    (decode (R.lt t i).reg).stage ≠ 4 → (decode (R.lt t j).reg).stage ≠ 4 →
    (decode (R.lt t i).reg).head = (decode (R.lt t j).reg).head) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode ≤ 2 ∧
    ((decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).dmode ≤ 2))

/-- **Positions during a DFS record** (E10, E14; #3745): the members in stage `DEC` stand at the
node of the record; once it is acknowledged, every member outside `DEC` has executed it: it stands
at the target (at the node itself for kind `1`) with the new head. -/
def TC.DfsPosOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, TC.DfsRec R t i →
    (∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 4 → R.pos t j = R.pos t i) ∧
    (TC.Acked R t i → ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4 →
      R.pos t j = (if (decode (R.lt t i).reg).dkind = 1 then R.pos t i
        else TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport) ∧
      (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).dhead)

open Classical in
/-- The settled agents a scout meets at node `x`, read on the future tree: the settled agents and the
designated forward members whose home is `x` (as views of role `1`). -/
noncomputable def TC.setAt {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) (x : Fin n) : List View :=
  (Finset.univ.filter (fun j => ((R.lt t j).mem.data.val = 1 ∨ TC.DesigF R t j) ∧ home j = x)).toList.map
    (fun j => (⟨R.lab j, 1, decode (R.lt t j).reg⟩ : View))

/-- **The static walk** of a scout (`walk` of `rootedRule`, iterated `f` times from node `x` with
register `r`, on the agents met by `TC.setAt`); it stops at the way back (`wph = 4`) or when the
scout is home. -/
noncomputable def TC.swalk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : ℕ → Fin n → Reg → Reg
  | 0, _, r => r
  | f + 1, x, r =>
    if r.stage = 2 ∧ r.wph ≠ 4 then
      TC.swalk R t home f
        (stepTo R.G x (toAct D (walk (R.G.degree x) (sh_revOf (R.G.rev x)) ⟨0, 2, r⟩
          (TC.setAt R t home x)).move))
        (walk (R.G.degree x) (sh_revOf (R.G.rev x)) ⟨0, 2, r⟩ (TC.setAt R t home x)).reg
    else r

/-- A probe record `rec` is **sound** for the node `x` (on the future tree): unresolved means `x` is
unvisited and no designated forward member is homed there; resolved to `l` means `x` is the home of
the owner (or designated member) of label `l`. -/
def TC.PConcl {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) (rec : Reg) (x : Fin n) : Prop :=
  (resolve (TC.allMs R t) ⟨0, 2, rec⟩ = none →
    ¬ TC.Visited R t x ∧ ∀ j, TC.DesigF R t j → home j ≠ x) ∧
  (∀ l, resolve (TC.allMs R t) ⟨0, 2, rec⟩ = some l → ∃ a,
    (((R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) ∨ TC.DesigF R t a) ∧
      R.lab a = l ∧ home a = x)

/-- **Scout walks** (E5, #3742; content of #3656/#3658/#3660): (W) the static walk from any node `x`
ends with a sound record for `x`; and for a DFS-mode member with a job `j` (owner `o` of its head,
probed port `q` of the probe order of `o`): it holds the port `q`, and on its walk the bottom of its
stack leads home, the rest of its walk ends with a sound record, and on the way back its record is
already sound. -/
def TC.WalkOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  (∀ x : Fin n, TC.PConcl R t home
    (TC.swalk R t home 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)) x) ∧
  (∀ i o, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
    ((decode (R.lt t i).reg).stage = 1 ∨ (decode (R.lt t i).reg).stage = 2) →
    0 < (decode (R.lt t i).reg).job → R.lab o = (decode (R.lt t i).reg).head →
    (decode (R.lt t i).reg).jport = (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
        (decode (R.lt t o).reg)).getD ((decode (R.lt t i).reg).job - 1) 0 ∧
    ((decode (R.lt t i).reg).stage = 2 →
      getS (decode (R.lt t i).reg) 1 = sh_revOf (R.G.rev (home o)) (decode (R.lt t i).reg).jport ∧
      ((decode (R.lt t i).reg).wph ≠ 4 → TC.PConcl R t home
        (TC.swalk R t home 14 (R.pos t i) (decode (R.lt t i).reg))
        (TC.mvP R.G (home o) (decode (R.lt t i).reg).jport)) ∧
      ((decode (R.lt t i).reg).wph = 4 → TC.PConcl R t home (decode (R.lt t i).reg)
        (TC.mvP R.G (home o) (decode (R.lt t i).reg).jport))))


/-- Without helpers, `resolve` reads only a direct record (`rk = 1`). -/
theorem TC.resolve_noHelp (ms : List View) (v : View) (h : ∀ a ∈ ms, a.role ≠ 3) :
    resolve ms v = if v.r.rk = 1 then some v.r.rLab else none := by
  have hf : ms.filter (fun h => h.role == 3) = [] :=
    List.filter_eq_nil_iff.mpr (fun a ha => by simpa using h a ha)
  unfold resolve
  simp only [hf, findRec, List.find?_nil, Option.map_none, Option.bind_none]
  split <;> simp_all

theorem TC.setS_rk_wph (r : Reg) (i q : ℕ) : (setS r i q).rk = r.rk ∧ (setS r i q).wph = r.wph := by
  unfold setS; split <;> exact ⟨rfl, rfl⟩

/-- A step of the walk with `wph ≠ 1` and `rk ≠ 1` keeps both. -/
theorem TC.walk_rk_ne (deg : ℕ) (revN : ℕ → ℕ) (r : Reg) (os : List View) (h1 : r.wph ≠ 1)
    (h2 : r.rk ≠ 1) :
    (walk deg revN ⟨0, 2, r⟩ os).reg.rk ≠ 1 ∧ (walk deg revN ⟨0, 2, r⟩ os).reg.wph ≠ 1 := by
  have hp : ∀ (r : Reg) q, (push r q).rk = r.rk := fun r q => (TC.setS_rk_wph _ _ _).1
  unfold walk
  rcases Nat.lt_or_ge r.wph 5 with hw | hw
  · interval_cases hw' : r.wph
    · simp only [hw']
      exact ⟨h2, by simp⟩
    · exact absurd rfl h1
    all_goals
      simp only [hw']
      repeat' split
      all_goals simp [hp, h2]
  · obtain ⟨m, hm⟩ : ∃ m, r.wph = m + 5 := ⟨r.wph - 5, by omega⟩
    simp only [hm]
    exact ⟨h2, by omega⟩

theorem TC.swalk_rk_ne {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : ∀ f x r, r.wph ≠ 1 → r.rk ≠ 1 →
      (TC.swalk R t home f x r).rk ≠ 1
  | 0, _, _, _, h2 => h2
  | f + 1, x, r, h1, h2 => by
    unfold TC.swalk
    split
    · have := TC.walk_rk_ne (R.G.degree x) (sh_revOf (R.G.rev x)) r (TC.setAt R t home x) h1 h2
      exact TC.swalk_rk_ne R t home f _ _ this.2 this.1
    · exact h2

theorem TC.swalk_stop {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) (f : ℕ) (x : Fin n) (r : Reg) (h : r.stage ≠ 2) :
    TC.swalk R t home f x r = r := by
  cases f with
  | zero => rfl
  | succ f => unfold TC.swalk; simp [h]

/-- The first step of the static walk from `x`: a settled agent met at `x` gives the record
`rk = 1` of its label and ends the walk; otherwise the record is not direct. -/
theorem TC.swalk_first {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) (x : Fin n) :
    (∃ s : View, s ∈ TC.setAt R t home x ∧ (TC.swalk R t home 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rk = 1 ∧
        (TC.swalk R t home 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rLab = s.lab) ∨
      (TC.setAt R t home x = [] ∧
        (TC.swalk R t home 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rk ≠ 1) := by
  have hrole : ∀ v ∈ TC.setAt R t home x, v.role = 1 := by
    intro v hv
    simp only [TC.setAt, List.mem_map] at hv
    obtain ⟨j, -, rfl⟩ := hv
    rfl
  have hfil : (TC.setAt R t home x).filter (fun v => v.role == 1) = TC.setAt R t home x :=
    List.filter_eq_self.mpr (fun v hv => by simp [hrole v hv])
  show (∃ s : View, s ∈ _ ∧ (TC.swalk R t home (13 + 1) x _).rk = 1 ∧ (TC.swalk R t home (13 + 1) x _).rLab = s.lab) ∨
    (_ ∧ (TC.swalk R t home (13 + 1) x _).rk ≠ 1)
  unfold TC.swalk
  simp only [show ((2 : ℕ) = 2 ∧ (1 : ℕ) ≠ 4) from ⟨rfl, by omega⟩, ite_true]
  cases hS : TC.setAt R t home x with
  | nil =>
    right
    refine ⟨rfl, ?_⟩
    apply TC.swalk_rk_ne
    all_goals
      unfold walk
      simp only [List.filter_nil, List.head?_nil, push]
      split <;> simp_all [(TC.setS_rk_wph _ _ _).1]
  | cons s l =>
    left
    have hs1 : s.role = 1 := hrole s (by rw [hS]; exact List.mem_cons_self ..)
    refine ⟨s, List.mem_cons_self .., ?_⟩
    rw [TC.swalk_stop]
    · unfold walk; simp [hs1, top, getS]
    · unfold walk; simp [hs1, top, getS]

/-- **`WalkOk` at the start**: with no helper, no designated member and every member in stage `0`,
the static walk from `x` resolves directly exactly when it meets a settled agent at `x`. -/
theorem TC.walk_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t0 : ℕ)
    (hst : ∀ i, (decode (R.lt t0 i).reg).stage = 0) (hnot3 : ∀ i, (R.lt t0 i).mem.data.val ≠ 3)
    (hdes : ∀ c, ¬ TC.DesigF R t0 c)
    (hvis : ∀ x, TC.Visited R t0 x → ∃ c,
      ((R.lt t0 c).mem.data.val = 1 ∨ (R.lt t0 c).mem.data.val = 3) ∧ R.pos t0 c = x) :
    TC.WalkOk R t0 (fun i => R.pos t0 i) := by
  classical
  refine ⟨fun x => ?_, fun i o _ _ hs => ?_⟩
  · have hno : ∀ a ∈ TC.allMs R t0, a.role ≠ 3 := by
      intro a ha
      simp only [TC.allMs, List.mem_map] at ha
      obtain ⟨j, -, rfl⟩ := ha
      exact hnot3 j
    have hres := fun v => TC.resolve_noHelp (TC.allMs R t0) v hno
    rcases TC.swalk_first R t0 (fun i => R.pos t0 i) x with ⟨s, hs, hrk, hlab⟩ | ⟨hnil, hrk⟩
    · constructor
      · intro hn
        rw [hres] at hn
        simp [hrk] at hn
      · intro l hl
        rw [hres] at hl
        simp only [hrk, ite_true, Option.some.injEq] at hl
        simp only [TC.setAt, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and] at hs
        obtain ⟨j, ⟨hj, hjx⟩, rfl⟩ := hs
        refine ⟨j, ?_, by rw [← hl, hlab], hjx⟩
        rcases hj with hj | hj
        · exact Or.inl (Or.inl hj)
        · exact Or.inr hj
    · constructor
      · intro _
        refine ⟨fun hv => ?_, fun j hj => absurd hj (hdes j)⟩
        obtain ⟨c, hc, hcx⟩ := hvis x hv
        have hc1 : (R.lt t0 c).mem.data.val = 1 := by
          rcases hc with hc | hc
          · exact hc
          · exact absurd hc (hnot3 c)
        have hm : (⟨R.lab c, 1, decode (R.lt t0 c).reg⟩ : View) ∈
            TC.setAt R t0 (fun i => R.pos t0 i) x := by
          simp only [TC.setAt, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨c, ⟨Or.inl hc1, hcx⟩, rfl⟩
        rw [hnil] at hm
        simp at hm
      · intro l hl
        rw [hres] at hl
        simp [hrk] at hl
  · rcases hs with hs | hs <;> rw [hst] at hs <;> omega

/-! ## Clauses added by the fifth extension ruling of 15 Dec 05:45 (#3745 E/G/H/F, #3746, #3853)

Each fragment posted on 15 Dec (`ownscratch/lane1/3745/Cex28.lean` E, G, H, F;
`ownscratch/lane1/3853/CexRetGrp.lean` (1), (2); `ownscratch/lane2/3746/CexRetStop.lean`) satisfies
the 28 earlier clauses and violates one of these three: E, G and (2) have a move record through a loop
port (`TC.TgtOk`); H and `CexRetStop` have a Retrace stop record naming a designee (`TC.RetStopOk`,
and `TC.RetDesOk`); F and (1) have the designee of a Retrace record at another node (`TC.RetDesOk`).
On every reachable state of the inductiveness checker's runs (`ownscratch/lane1/3722r`, 400 seeds,
at most 4 nodes with loops, at most 4 agents) all three hold. -/

/-- **Move targets** (TG; #3745 E/G, #3853 (2)): a member in stage `DEC` holding a move record (kind
`2`, `3`, `4` or `5`) does not target its own node.  A forward target is unvisited while the node is
visited; backtrack and Retrace-up targets are the parent's home, Retrace-down targets a child's home. -/
def TC.TgtOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 →
    ((decode (R.lt t i).reg).dkind = 2 ∨ (decode (R.lt t i).reg).dkind = 3 ∨ (decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) →
    TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport ≠ R.pos t i

/-- **Retrace stop records** (K6; #3745 H, #3746): a Retrace-mode member holding a stop record (kind
`6`) holds the record `decideRet` writes for it: no designee, DFS mode next, and the group size kept. -/
def TC.RetStopOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode ≠ 0 → (decode (R.lt t i).reg).dkind = 6 →
    (decode (R.lt t i).reg).dnew = 0 ∧ (decode (R.lt t i).reg).dmode = 0 ∧ (decode (R.lt t i).reg).dG = (decode (R.lt t i).reg).gsz

/-- **The Retrace designee** (R1'; #3745 F/H, #3853 (1), #3746): a member designated by a Retrace
record (`lab j + 1 = dnew`) stands at the node of the record until it settles. -/
def TC.RetDesOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i j, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode ≠ 0 →
    ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5 ∨ (decode (R.lt t i).reg).dkind = 6) → IsMember R t j →
    R.lab j + 1 = (decode (R.lt t i).reg).dnew → R.pos t j = R.pos t i

/-- **Helpers have departed** (HD; #3941): every helper (role `3`) has `dep = 1`.  A settled owner
becomes a helper only by vacating, which writes the `oreg` of a kind-`2`/`3` decision (`dep := 1`);
the steps of a helper keep `dep` or set it to `1`, and only the forward designee (an unsettled agent)
resets it.  So the `vac` bit of a helper owner's own decision is `false`. -/
def TC.HelperDepOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ c, (R.lt t c).mem.data.val = 3 → (decode (R.lt t c).reg).dep = 1

/-- **The traversal certificate** at round `t`, with ghost homes `home` and discovery stamps `disc`. -/
structure TC.Cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) (disc : Fin k → ℕ) : Prop where
  basic : TC.BasicOk R t
  tree : TC.OwnTree R t home
  scout : TC.OwnScout R t
  mode : TC.OwnMode R t home
  homes : TC.HomesOk R t home
  disc : TC.DiscOk R t disc
  anchors : TC.AnchorsOk R t home
  group : TC.GroupOk R t
  jobs : TC.JobsOk R t home
  sync : TC.SyncOk R t
  port : TC.ParPortOk R t home
  recd : TC.RecOk R t
  dsync : TC.DecSyncOk R t
  count : TC.DecCountOk R t
  probe : TC.ProbeOk R t home
  jobx : TC.JobsExact R t home
  root : TC.RootOk R t
  grp : TC.GrpNode R t
  deck : TC.DecKindOk R t
  uns : TC.UnsOk R t
  dan : TC.DesigAnchOk R t
  loopz : TC.Loop0Ok R t home
  stop : TC.StopOk R t
  retg : TC.RetGrpOk R t
  retr : TC.RetRecOk R t
  shape : TC.ShapeOk R t
  dpos : TC.DfsPosOk R t
  swk : TC.WalkOk R t home
  tgt : TC.TgtOk R t
  rstop : TC.RetStopOk R t
  rdes : TC.RetDesOk R t
  hdep : TC.HelperDepOk R t

/-- **The executed members of a Retrace record are not its designee** (the #3853 form of R1'): a member
outside `DEC` standing at the target of a Retrace record of kind `4`, `5` or `6` is not designated by
it.  From `TC.RetStopOk` (kind `6`: no designee), `TC.TgtOk` (the target is another node) and
`TC.RetDesOk` (the designee stands at the record's node). -/
theorem TC.retDes_exec {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i j : Fin k)
    (hi : IsMember R t i) (hs : (decode (R.lt t i).reg).stage = 4)
    (hm : (decode (R.lt t i).reg).mode ≠ 0)
    (hk : (decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5 ∨
      (decode (R.lt t i).reg).dkind = 6)
    (hj : IsMember R t j)
    (hpj : R.pos t j = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport) :
    R.lab j + 1 ≠ (decode (R.lt t i).reg).dnew := by
  intro he
  rcases hk with hk | hk | hk
  · exact h.tgt i hi hs (Or.inr (Or.inr (Or.inl hk))) (hpj.symm.trans (h.rdes i j hi hs hm (Or.inl hk) hj he))
  · exact h.tgt i hi hs (Or.inr (Or.inr (Or.inr hk)))
      (hpj.symm.trans (h.rdes i j hi hs hm (Or.inr (Or.inl hk)) hj he))
  · have := (h.rstop i hi hs hm hk).1
    omega

open Classical in
/-- The homes at round `t'`: a settled agent's node, a pending designated agent's target, else kept. -/
noncomputable def TC.nextHome {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t' : ℕ)
    (home : Fin k → Fin n) (c : Fin k) : Fin n :=
  if (R.lt t' c).mem.data.val = 1 then R.pos t' c
  else if TC.Pending R t' c then TC.mvP R.G (R.pos t' c) (decode (R.lt t' c).reg).dport
  else home c

open Classical in
/-- The stamps after round `t`: an agent that joins the tree at `t + 1` is stamped `t + 1`. -/
noncomputable def TC.nextDisc {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (disc : Fin k → ℕ) (c : Fin k) : ℕ :=
  if TC.TreeAg R t c then disc c else t + 1

/-- The lights after the start phase, by label: the agent of label `0` is settled with `kk = k`,
every other agent is a member with `kk = k`, `gsz = k - 1`, `head = 0`. -/
theorem TC.init_cases {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (hinit : InitState R t0) (i : Fin k) :
    (R.lab i = 0 ∧ (R.lt t0 i).mem.data.val = 1 ∧ decode (R.lt t0 i).reg = ({ kk := k } : Reg)) ∨
    (R.lab i ≠ 0 ∧ (R.lt t0 i).mem.data.val = 2 ∧
      decode (R.lt t0 i).reg = ({ kk := k, gsz := k - 1, head := 0 } : Reg)) := by
  have h := hinit.2 i
  have hrole : (R.lt t0 i).mem.data.val = (viewOf (R.lt t0 i)).role := rfl
  have hreg : decode (R.lt t0 i).reg = (viewOf (R.lt t0 i)).r := rfl
  by_cases h0 : R.lab i = 0
  · rw [ite_eq_left h0] at h
    exact Or.inl ⟨h0, by rw [hrole, h], by rw [hreg, h]⟩
  · rw [ite_eq_right h0] at h
    exact Or.inr ⟨h0, by rw [hrole, h], by rw [hreg, h]⟩

/-- **Initialisation**: after the start phase (`Inv` at every earlier round, `InitState` at `t0`) the
certificate holds with every home at the agent's node and all stamps `0`. -/
theorem TC.cert_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hpre : ∀ s ≤ t0, Inv R s)
    (hinit : InitState R t0) :
    TC.Cert R t0 (fun i => R.pos t0 i) (fun _ => 0) := by
  classical
  have hc := TC.init_cases R hinit
  have hF : ∀ i, (decode (R.lt t0 i).reg).kk = k ∧ (decode (R.lt t0 i).reg).stage = 0 ∧
      (decode (R.lt t0 i).reg).par = 0 ∧ (decode (R.lt t0 i).reg).last = 0 ∧
      (decode (R.lt t0 i).reg).sib = 0 ∧ (decode (R.lt t0 i).reg).fLab = 0 ∧
      (decode (R.lt t0 i).reg).loop0 = 0 ∧ (decode (R.lt t0 i).reg).job = 0 ∧
      (decode (R.lt t0 i).reg).mode = 0 ∧ (decode (R.lt t0 i).reg).head = 0 := by
    intro i
    rcases hc i with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hst : ∀ i, (decode (R.lt t0 i).reg).stage = 0 := fun i => (hF i).2.1
  have hrole : ∀ i, (R.lt t0 i).mem.data.val = 1 ∨ (R.lt t0 i).mem.data.val = 2 := by
    intro i
    rcases hc i with ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hnot3 : ∀ i, (R.lt t0 i).mem.data.val ≠ 3 := by
    intro i h; rcases hrole i with h' | h' <;> omega
  have hpos : ∀ i j, R.pos t0 i = R.pos t0 j := by
    intro i j; rw [hinit.1 i, hinit.1 j]; exact hroot i j
  have hmem : ∀ i, IsMember R t0 i ↔ R.lab i ≠ 0 := by
    intro i
    unfold IsMember
    rcases hc i with ⟨h0, h, _⟩ | ⟨h0, h, _⟩
    · rw [h]; simp [h0]
    · rw [h]; simp [h0]
  have hmreg : ∀ i, IsMember R t0 i →
      decode (R.lt t0 i).reg = ({ kk := k, gsz := k - 1, head := 0 } : Reg) := by
    intro i hi
    rcases hc i with ⟨h0, _, _⟩ | ⟨_, _, h⟩
    · exact absurd h0 ((hmem i).mp hi)
    · exact h
  have hdes : ∀ c, ¬ TC.DesigF R t0 c := by
    intro c h; have := h.2.1; rw [hst] at this; omega
  have hset : ∀ c, (R.lt t0 c).mem.data.val = 1 ∨ (R.lt t0 c).mem.data.val = 3 →
      (R.lt t0 c).mem.data.val = 1 := by
    intro c h; rcases h with h | h
    · exact h
    · exact absurd h (hnot3 c)
  have hlab1 : ∀ c, (R.lt t0 c).mem.data.val = 1 → R.lab c = 0 := by
    intro c h
    rcases hc c with ⟨h0, _, _⟩ | ⟨_, h', _⟩
    · exact h0
    · omega
  have htree : ∀ c, TC.TreeAg R t0 c → R.lab c = 0 := by
    intro c h
    rcases h with h | h | h
    · exact hlab1 c h
    · exact absurd h (hnot3 c)
    · exact absurd h (hdes c)
  have hvis : ∀ x, TC.Visited R t0 x → ∃ c,
      ((R.lt t0 c).mem.data.val = 1 ∨ (R.lt t0 c).mem.data.val = 3) ∧ R.pos t0 c = x := by
    intro x hx
    obtain ⟨s, hs, j, hj1, hjx⟩ := hx
    have hinv := hpre s hs
    have hj0 : R.lab j = 0 := by
      have hr : (R.lt s j).mem.data.val = (viewOf (R.lt s j)).role := rfl
      rcases hinv.2 j with h | h
      · rw [hr, h] at hj1; simp at hj1
      · rw [hr, h] at hj1
        by_contra hne
        simp [tgtView, hne] at hj1
    refine ⟨j, ?_, ?_⟩
    · rcases hc j with ⟨_, h, _⟩ | ⟨h0, _, _⟩
      · exact Or.inl h
      · exact absurd hj0 h0
    · rw [hinit.1 j, ← hinv.1 j, hjx]
  refine ⟨?basic, ?tree, ?scout, ?mode, ?homes, ?disc, ?anchors, ?group, ?jobs, ?sync,
    ?port, ?recd, ?dsync, ?count, ?probe, ?jobx, ?root, ?grp, ?deck, ?uns, ?dan, ?loopz, ?stop,
    ?retg, ?retr, ?shape, ?dpos, ?swk, ?tgt, ?rstop, ?rdes, ?hdep⟩
  case basic =>
    refine ⟨fun i => (hF i).1, fun i => ?_, fun i _ hs => ?_, fun i _ hs => ?_⟩
    · rcases hrole i with h | h <;> omega
    · rw [hst] at hs; omega
    · rw [hst] at hs; omega
  case tree =>
    refine ⟨fun c _ => rfl, fun c hp => ?_, fun c _ hp => ?_, fun c _ hp => ?_, fun c _ hp => ?_⟩
    · have := hp.2.1; rw [hst] at this; omega
    · rw [(hF c).2.2.1] at hp; omega
    · rw [(hF c).2.2.2.1] at hp; omega
    · rw [(hF c).2.2.2.2.1] at hp; omega
  case scout =>
    refine ⟨fun i _ hs => ?_, fun i _ hs => ?_⟩
    · rw [hst] at hs; omega
    · rw [hst] at hs; omega
  case mode =>
    refine ⟨fun i _ _ => ?_, fun i _ _ hs => ?_, fun i _ _ hs => ?_, fun i _ hm => ?_,
      fun i _ hm => ?_⟩
    · obtain ⟨z, hz⟩ := exists_lab_zero R i.pos
      refine ⟨z, by rw [hz, (hF i).2.2.2.2.2.2.2.2.2], ?_, ?_⟩
      · left; rcases hc z with ⟨_, h, _⟩ | ⟨h0, _, _⟩
        · exact h
        · exact absurd hz h0
      · simp only [TC.baseOf, hst, show (0 : ℕ) ≠ 2 by omega, ite_false]
        exact hpos z i
    · exact absurd (hst i) hs
    · rw [hst] at hs; omega
    · exact absurd (hF i).2.2.2.2.2.2.2.2.1 hm
    · exact absurd (hF i).2.2.2.2.2.2.2.2.1 hm
  case homes =>
    refine ⟨fun c c' hc1 hc2 _ => R.hlab ((htree c hc1).trans (htree c' hc2).symm),
      fun c h => ⟨t0, le_rfl, c, hset c h, rfl⟩, fun x hx => ?_, fun c h => absurd h (hdes c)⟩
    obtain ⟨s, hs, j, hj1, hjx⟩ := hx
    have hinv := hpre s hs
    have hj0 : R.lab j = 0 := by
      have hr : (R.lt s j).mem.data.val = (viewOf (R.lt s j)).role := rfl
      rcases hinv.2 j with h | h
      · rw [hr, h] at hj1; simp at hj1
      · rw [hr, h] at hj1
        by_contra hne
        simp [tgtView, hne] at hj1
    refine ⟨j, ?_, ?_⟩
    · rcases hc j with ⟨_, h, _⟩ | ⟨h0, _, _⟩
      · exact Or.inl h
      · exact absurd hj0 h0
    · show R.pos t0 j = x
      rw [hinit.1 j, ← hinv.1 j, hjx]
  case disc =>
    refine ⟨fun _ _ => Nat.zero_le _, fun c _ hp => ?_⟩
    rw [(hF c).2.2.1] at hp; omega
  case anchors =>
    intro c _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(hF c).2.2.2.2.2.1] at h; omega
    · rw [(hF c).2.2.2.2.2.2.1] at h; omega
  case group =>
    refine ⟨fun i j hi hj _ _ => ?_, fun i j _ _ hs _ => ?_, fun i j _ _ hs _ _ => ?_,
      fun _ i hi => ?_⟩
    · rw [hmreg i hi, hmreg j hj]
      exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
    · rw [hst] at hs; omega
    · rw [hst] at hs; omega
    · rw [hmreg i hi]
      show _ = k - 1
      have hfil : Finset.univ.filter (fun j => IsMember R t0 j) =
          Finset.univ.filter (fun j => ¬ R.lab j = 0) :=
        Finset.filter_congr (fun j _ => hmem j)
      obtain ⟨z, hz⟩ := exists_lab_zero R i.pos
      have h1 : Finset.univ.filter (fun j => R.lab j = 0) = {z} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => R.hlab (h.trans hz.symm), fun h => h ▸ hz⟩
      have h2 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (fun j => R.lab j = 0)
      rw [h1, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
      rw [hfil]
      omega
  case jobs =>
    refine ⟨fun i _ _ _ hj => ?_, fun i _ _ _ _ hj => ?_⟩
    · rw [(hF i).2.2.2.2.2.2.2.1] at hj; omega
    · rw [(hF i).2.2.2.2.2.2.2.1] at hj; omega
  case sync =>
    refine ⟨fun i _ _ hs => ?_, fun i _ _ hs => ?_⟩
    · rw [hst] at hs; omega
    · rw [hst] at hs; omega
  case port =>
    intro c _ _ hp
    rw [(hF c).2.2.1] at hp; omega
  case recd =>
    refine ⟨fun c h => ?_, fun i _ _ hs => ?_⟩
    · have := h.2.1; rw [hst] at this; omega
    · rw [hst] at hs; omega
  case dsync =>
    refine ⟨fun i _ hs => ?_, fun i hi => ?_⟩
    · rw [hst] at hs; omega
    · have := hi.2.1; rw [hst] at this; omega
  case count =>
    intro i hi
    have := hi.2.1; rw [hst] at this; omega
  case probe =>
    intro i _ _ _ hs
    rcases hs with hs | ⟨hs, -⟩ <;> rw [hst] at hs <;> omega
  case jobx =>
    intro i _ _ _ hs
    rcases hs with hs | hs | hs | ⟨hs, -⟩ <;> rw [hst] at hs <;> omega
  case root =>
    intro z hz
    rcases hc z with ⟨_, h1, hr⟩ | ⟨h0, _, _⟩
    · exact ⟨h1, by rw [hr]⟩
    · exact absurd hz h0
  case grp =>
    refine ⟨fun i _ _ hs => ?_, fun i _ hs => ?_⟩
    · rw [hst] at hs; omega
    · rw [hst] at hs; omega
  case deck =>
    intro i _ hs
    rw [hst] at hs; omega
  case uns =>
    refine ⟨fun i hi _ _ => ?_, fun i hi => ?_⟩
    · refine ⟨i, ?_⟩
      rcases hc i with ⟨h0, _, _⟩ | ⟨_, h, _⟩
      · exact absurd h0 ((hmem i).mp hi)
      · exact h
    · have := hi.2.1; rw [hst] at this; omega
  case dan =>
    intro c h
    exact absurd h (hdes c)
  case loopz =>
    intro c _ _ _ _
    rw [(hF c).2.2.2.2.2.1]; omega
  case stop =>
    intro j _ hs
    rw [hst] at hs; omega
  case retg =>
    intro i _ hs
    rw [hst] at hs; omega
  case retr =>
    intro i o _ hs
    rw [hst] at hs; omega
  case shape =>
    refine ⟨fun i hi _ => ?_, fun i h1 => ?_, fun i hi _ => ?_, fun i _ hs => ?_, fun i _ hs => ?_,
      fun i _ hm => ?_, fun i _ _ _ hm => ?_, fun i _ => ?_⟩
    · rw [hmreg i hi]; try rfl
    · rcases hc i with ⟨_, _, h⟩ | ⟨_, h', _⟩
      · rw [h]
      · omega
    · rw [hmreg i hi]
    · rw [hst] at hs; omega
    · rw [hst] at hs; omega
    · exact absurd (hF i).2.2.2.2.2.2.2.2.1 hm
    · exact absurd (hF i).2.2.2.2.2.2.2.2.1 hm
    · refine ⟨by rw [(hF i).2.2.2.2.2.2.2.2.1]; omega, fun hs => ?_⟩
      rw [hst] at hs; omega
  case dpos =>
    intro i hi
    have := hi.2.1; rw [hst] at this; omega
  case swk => exact TC.walk_init R t0 hst hnot3 hdes hvis
  case tgt =>
    intro i _ hs
    rw [hst] at hs; omega
  case rstop =>
    intro i _ hs
    rw [hst] at hs; omega
  case rdes =>
    intro i j _ hs
    rw [hst] at hs; omega
  case hdep =>
    intro c h3
    exact absurd h3 (hnot3 c)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
