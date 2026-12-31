module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeAck
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCAnchorsSucc

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, part (W) of `WalkOk` after one round (hub task 3986 split)

[Pattanayak2025OptimalAsync] Alg. 4 (probe) and Alg. 5 (vacating), for `rootedRule`: the static scout
walk from every node is sound one round later.  Part (W) of `TC.WalkOk` (clause 28 of `TC.Cert`,
`Run/TraversalCertificateDefs.lean`); consumed by `TC.walk_succ_core` in `Run/TCWalkSucc.lean`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 4-5: static walks sound at round `t + 1` | `TC.walk_succ_W` | PROVED (from `TC.Cert` at `t`, after the start phase) |
| helper: walk step reads only the first settled label | `TC.wk_walk_S` | PROVED |
| helper: static walk depends only on occupant labels | `TC.wk_swalk_congr` | PROVED |
| helper: transfer of a probe conclusion between rounds | `TC.wk_pconcl_transfer` | PROVED |
| helper: ends of an edge (anchor injectivity) | `TC.wk_mvP_rev` | PROVED |
| helper: a helper record names its node | `TC.wk_anchor_home` | PROVED |
| helper: (W) across a quiet round (case Q) | `TC.wk_W_quiet` | PROVED |
| helper: `HomesOk` at `t + 1` (`TC.wk_hs_*`, `TC.wk_homes_succ` are this file's own versions; `TCHomesSucc` states its own `TC.hs_*` and `TC.homes_succ` and applies from here only `TC.wk_hs_msOk`, `TC.wk_hs_role2`, `TC.wk_hs_vis_succ` and `TC.wk_walk_S`) | `TC.wk_hs_*`, `TC.wk_homes_succ` | PROVED |
| helper: an acknowledging owner's group (copy of the prefix of `TC.an_ackS`) | `TC.wk_ackAll` | PROVED |
| helper: the static walk enumerated (at most three records matched) | `TC.wk_trace`, `TC.wk_sw0`..`TC.wk_sw2` | PROVED |
| helper: static (W) from anchors, homes and short helper chains | `TC.wk_concl` | PROVED |
| helper: short helper chains at `t` (from (W) at `t`) | `TC.wk_dep0` | PROVED |
| helper: `loop0 ≤ 1` along runs; no owner anchored at itself | `TC.wk_loop0`, `TC.wk_noSelf` | PROVED |
| helper: a helper keeps its anchor label | `TC.wk_hk` | PROVED |
| Alg. 5 vacating rule: `vacOK` bounds (depth/height) | `TC.wk_vac`, `TC.wk_eh`, `TC.wk_dl1`, `TC.wk_dl2` | PROVED |
| helper: no chain of three helpers at `t + 1`; short chains at `t + 1` | `TC.wk_nochain`, `TC.wk_dep1` | PROVED |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A scout step reads the settled agents only through the label of the first one.
`TC.ps_walk_S` in `TCHomesSucc` is a thin wrapper over this lemma. -/
theorem TC.wk_walk_S (deg : ℕ) (revN : ℕ → ℕ) (l l' ρ ρ' : ℕ) (r : Reg) (os os' : List View)
    (h : ((os.filter (fun v => v.role == 1)).head?).map (·.lab) =
      ((os'.filter (fun v => v.role == 1)).head?).map (·.lab)) :
    (walk deg revN ⟨l, ρ, r⟩ os).reg = (walk deg revN ⟨l', ρ', r⟩ os').reg ∧
    (walk deg revN ⟨l, ρ, r⟩ os).move = (walk deg revN ⟨l', ρ', r⟩ os').move := by
  dsimp only [walk]
  cases h1 : (os.filter (fun v => v.role == 1)).head? <;>
    cases h2 : (os'.filter (fun v => v.role == 1)).head? <;> rw [h1, h2] at h <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
  · simp only []
    repeat' split
    all_goals simp
  · simp only []
    rw [h]
    repeat' split
    all_goals simp

/-- **The static walk depends only on the occupants' labels**: two rounds (and home maps) with the
same first settled label at every node have the same static walks. -/
theorem TC.wk_swalk_congr {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t t' : ℕ)
    (home home' : Fin k → Fin n)
    (hocc : ∀ y, (((TC.setAt R t' home' y).filter (fun v => v.role == 1)).head?).map (·.lab) =
      (((TC.setAt R t home y).filter (fun v => v.role == 1)).head?).map (·.lab)) :
    ∀ f x r, TC.swalk R t' home' f x r = TC.swalk R t home f x r
  | 0, _, _ => rfl
  | f + 1, x, r => by
    obtain ⟨e1, e2⟩ := TC.wk_walk_S (R.G.degree x) (sh_revOf (R.G.rev x)) 0 0 2 2 r _ _ (hocc x)
    simp only [TC.swalk]
    rw [e1, e2, TC.wk_swalk_congr R t t' home home' hocc f]

/-- **Transfer of a probe conclusion** between two rounds: same resolution, no new visited node
outside the homes of designated forward members, no new designated home, owners kept. -/
theorem TC.wk_pconcl_transfer {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t t' : ℕ} {home home' : Fin k → Fin n} (rec : Reg) (x : Fin n)
    (hres : resolve (TC.allMs R t') ⟨0, 2, rec⟩ = resolve (TC.allMs R t) ⟨0, 2, rec⟩)
    (hvis : TC.Visited R t' x → TC.Visited R t x ∨ ∃ c, TC.DesigF R t c ∧ home c = x)
    (hdes : ∀ j, TC.DesigF R t' j → home' j = x → ∃ c, TC.DesigF R t c ∧ home c = x)
    (hown : ∀ a, (((R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) ∨ TC.DesigF R t a) →
      home a = x → ((((R.lt t' a).mem.data.val = 1 ∨ (R.lt t' a).mem.data.val = 3) ∨
        TC.DesigF R t' a) ∧ home' a = x))
    (hP : TC.PConcl R t home rec x) : TC.PConcl R t' home' rec x := by
  refine ⟨fun hn => ?_, fun l hl => ?_⟩
  · rw [hres] at hn
    obtain ⟨hnv, hnd⟩ := hP.1 hn
    refine ⟨fun hv => ?_, fun j hj hjx => ?_⟩
    · rcases hvis hv with hv' | ⟨c, hc, hcx⟩
      · exact hnv hv'
      · exact hnd c hc hcx
    · obtain ⟨c, hc, hcx⟩ := hdes j hj hjx
      exact hnd c hc hcx
  · rw [hres] at hl
    obtain ⟨a, ha, hla, hha⟩ := hP.2 l hl
    exact ⟨a, (hown a ha hha).1, hla, (hown a ha hha).2⟩

/-- **Ends of an edge**: two valid ports leading to the same node, entered there by the same port,
start at the same node (the anchor injectivity behind `findRec`). -/
theorem TC.wk_mvP_rev {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (u v : Fin n) (p q : ℕ) (hp : p < G.degree u) (hq : q < G.degree v)
    (hm : TC.mvP G u p = TC.mvP G v q) (hr : sh_revOf (G.rev u) p = sh_revOf (G.rev v) q) :
    u = v := by
  have hpD : p < D := lt_of_lt_of_le hp (G.degree_le u)
  have hqD : q < D := lt_of_lt_of_le hq (G.degree_le v)
  have hm' : G.nbr u ⟨p, hpD⟩ = G.nbr v ⟨q, hqD⟩ := by
    simpa [TC.mvP, toAct, hpD, hqD, stepTo] using hm
  have hr' : G.rev u ⟨p, hpD⟩ = G.rev v ⟨q, hqD⟩ := by
    apply Fin.ext
    simpa [sh_revOf, hpD, hqD] using hr
  have e1 := G.rev_spec u ⟨p, hpD⟩ hp
  have e2 := G.rev_spec v ⟨q, hqD⟩ hq
  rw [← e1, ← e2, hm', hr']

/-- **A helper record names its node**: under `AnchorsOk`, an owner `c` anchored at the agent `b`
whose anchor port is entered from `v` by the valid port `p` towards `b`'s home has its home at `v`. -/
theorem TC.wk_anchor_home {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} (hA : TC.AnchorsOk R t home) (c b : Fin k)
    (hc : (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3)
    (hf : (decode (R.lt t c).reg).fLab = R.lab b + 2) (v : Fin n) (p : ℕ) (hp : p < R.G.degree v)
    (hap : (decode (R.lt t c).reg).aPort = sh_revOf (R.G.rev v) p)
    (hb : home b = TC.mvP R.G v p) : home c = v := by
  obtain ⟨hfp, hapc, a, -, hla, hha⟩ := (hA c hc).1 (by omega)
  obtain rfl : a = b := R.hlab (by omega)
  exact TC.wk_mvP_rev R.G _ _ _ _ hfp hp (hha.symm.trans hb) (hapc.symm.trans hap)


/-- **`(W)` across a quiet round** (case (Q) of the plan): if every node keeps its first settled
label, resolution is unchanged and visited nodes, designated homes and owners transfer node by
node, the static walks of round `t` stay sound at round `t'`. -/
theorem TC.wk_W_quiet {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t t' : ℕ} {home home' : Fin k → Fin n}
    (hW : ∀ x : Fin n, TC.PConcl R t home
      (TC.swalk R t home 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)) x)
    (hocc : ∀ y, (((TC.setAt R t' home' y).filter (fun v => v.role == 1)).head?).map (·.lab) =
      (((TC.setAt R t home y).filter (fun v => v.role == 1)).head?).map (·.lab))
    (hres : ∀ v, resolve (TC.allMs R t') v = resolve (TC.allMs R t) v)
    (hvis : ∀ x, TC.Visited R t' x → TC.Visited R t x ∨ ∃ c, TC.DesigF R t c ∧ home c = x)
    (hdes : ∀ x j, TC.DesigF R t' j → home' j = x → ∃ c, TC.DesigF R t c ∧ home c = x)
    (hown : ∀ x a, (((R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) ∨
        TC.DesigF R t a) → home a = x →
      ((((R.lt t' a).mem.data.val = 1 ∨ (R.lt t' a).mem.data.val = 3) ∨ TC.DesigF R t' a) ∧
        home' a = x)) :
    ∀ x : Fin n, TC.PConcl R t' home'
      (TC.swalk R t' home' 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)) x := by
  intro x
  rw [TC.wk_swalk_congr R t t' home home' hocc]
  exact TC.wk_pconcl_transfer R _ x (hres _) (hvis x) (hdes x) (hown x) (hW x)

/-! ## Helpers of `TC.walk_succ_W` -/

theorem TC.wk_hs_vis_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (x : Fin n) (hx : TC.Visited R (t + 1) x) :
    TC.Visited R t x ∨ ∃ j, (R.lt (t + 1) j).mem.data.val = 1 ∧ R.pos (t + 1) j = x := by
  obtain ⟨s, hs, j, hj1, hjp⟩ := hx
  by_cases hst : s ≤ t
  · exact Or.inl ⟨s, hst, j, hj1, hjp⟩
  · obtain rfl : s = t + 1 := by omega
    exact Or.inr ⟨j, hj1, hjp⟩

theorem TC.wk_hs_vis_mono {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (x : Fin n) (hx : TC.Visited R t x) : TC.Visited R (t + 1) x := by
  obtain ⟨s, hs, j, hj1, hjp⟩ := hx
  exact ⟨s, by omega, j, hj1, hjp⟩

/-- An unsettled agent never becomes a helper in one round. -/
theorem TC.wk_hs_role2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h2 : (R.lt t c).mem.data.val = 2) : (R.lt (t + 1) c).mem.data.val ≠ 3 := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  by_cases ha : c ∈ R.act t
  · obtain ⟨out, hout, -, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
    have hs : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
    have hv : (viewOf (R.lt t c)).role = 2 := h2
    rcases TC.bs_stepMember_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) with e | e <;>
      rw [hs] at e <;> omega
  · rw [(R.hidle t c ha).2]; omega

/-- The members a member of a deciding group reads are order-free. -/
theorem TC.wk_hs_msOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hcm : IsMember R t c) (hc3 : (decode (R.lt t c).reg).stage = 3)
    (hG : ∀ b, IsMember R t b → R.pos t b = R.pos t c ∧
      ((decode (R.lt t b).reg).stage = 3 ∨ (decode (R.lt t b).reg).stage = 4) ∧
      (decode (R.lt t b).reg).mode = 0 ∧ (decode (R.lt t b).reg).head = (decode (R.lt t c).reg).head)
    (o : Fin k) (hlo : R.lab o = (decode (R.lt t c).reg).head) (hho : home o = R.pos t c)
    (w : Fin k) :
    TC.MsOk (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t o))
      (TC.msAt R t w) := by
  refine ⟨?_, TC.rm_anch R h w, ?_, ?_⟩
  · intro a ha b hb hl
    obtain ⟨y, _, _, rfl⟩ := TC.rm_member_at R t w a ha
    obtain ⟨z, _, _, rfl⟩ := TC.rm_member_at R t w b hb
    rw [TC.rm_lab, TC.rm_lab] at hl
    rw [R.hlab hl]
  · intro a ha b hb hj' he
    obtain ⟨y, hy, _, rfl⟩ := TC.rm_member_at R t w a ha
    obtain ⟨z, hz, _, rfl⟩ := TC.rm_member_at R t w b hb
    rw [h.jobs.1 y z hy hz hj' he]
  · intro a ha
    obtain ⟨y, hy, -, rfl⟩ := TC.rm_member_at R t w a ha
    obtain ⟨-, hsy, hmy, hhy⟩ := hG y hy
    show (decode (R.lt t y).reg).job ≤ (probeOrder (R.G.degree (R.pos t c))
      (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t o).reg)).length
    rw [← hho]
    rcases hsy with h3 | h4
    · by_cases hj : 0 < (decode (R.lt t y).reg).job
      · exact h.jobs.2 y o hy hmy (Or.inr (Or.inr h3)) hj (hlo.trans hhy.symm)
      · omega
    · have hnA : ¬ TC.Acked R t y := TC.rm_notAcked R h c y hcm hc3 hy h4 hmy
      obtain ⟨jx1, jx2⟩ := h.jobx y o hy hmy (Or.inr (Or.inr (Or.inr ⟨h4, hnA⟩)))
        (hlo.trans hhy.symm)
      by_cases hlt : (decode (R.lt t o).reg).ptr +
          (Finset.univ.filter (fun b => IsMember R t b ∧ R.lab b < R.lab y)).card <
          (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
            (decode (R.lt t o).reg)).length
      · have := jx1 hlt; omega
      · have := jx2 (Nat.le_of_not_lt hlt); omega

/-- Every member of a deciding group computes the same DFS decision. -/
theorem TC.wk_hs_same {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hcm : IsMember R t c) (hc3 : (decode (R.lt t c).reg).stage = 3)
    (hG : ∀ b, IsMember R t b → R.pos t b = R.pos t c ∧
      ((decode (R.lt t b).reg).stage = 3 ∨ (decode (R.lt t b).reg).stage = 4) ∧
      (decode (R.lt t b).reg).mode = 0 ∧ (decode (R.lt t b).reg).head = (decode (R.lt t c).reg).head)
    (o : Fin k) (hlo : R.lab o = (decode (R.lt t c).reg).head) (hho : home o = R.pos t c)
    (w : Fin k) (hw : IsMember R t w) (G : ℕ) :
    decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t o))
        (TC.msAt R t w) G =
      decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t o))
        (TC.msAt R t c) G :=
  TC.decideDfs_perm _ _ _ G
    ((TC.ta_perm_all R t w hw (fun j hj => (hG j hj).1.trans (hG w hw).1.symm)).trans
      (TC.ta_perm_all R t c hcm (fun j hj => (hG j hj).1)).symm)
    (TC.wk_hs_msOk R h c hcm hc3 hG o hlo hho w)

set_option maxHeartbeats 1000000 in
open Classical in
/-- **A fresh tree agent**: it decided its own forward designation in stage `RET`, the group is
gathered at the home of the owner of its head, and its target is unvisited (`ProbeOk`). -/
theorem TC.wk_hs_fresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : TC.TreeAg R (t + 1) c) (hn : ¬ TC.TreeAg R t c) :
    IsMember R t c ∧ (decode (R.lt t c).reg).stage = 3 ∧ (decode (R.lt t c).reg).mode = 0 ∧
      ¬ TC.Visited R t (TC.nextHome R (t + 1) home c) ∧
      (∀ b, IsMember R t b → R.pos t b = R.pos t c ∧
        ((decode (R.lt t b).reg).stage = 3 ∨ (decode (R.lt t b).reg).stage = 4) ∧
        (decode (R.lt t b).reg).mode = 0 ∧
        (decode (R.lt t b).reg).head = (decode (R.lt t c).reg).head) ∧
      ∃ o, R.lab o = (decode (R.lt t c).reg).head ∧ home o = R.pos t c ∧
        R.pos t o = R.pos t c ∧ ((R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) ∧
        (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t o))
          (TC.msAt R t c) (decode (R.lt t c).reg).gsz).new = R.lab c + 1 := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  obtain ⟨hD1, hp', -⟩ := TC.tree_fresh R hroot hinit ht h c hc hn
  obtain ⟨hm1, hs1, hk1, hn1⟩ := hD1
  have hm1' : (R.lt (t + 1) c).mem.data.val = 2 ∨ (R.lt (t + 1) c).mem.data.val = 3 := hm1
  have hlabk := R.hlabk c
  have hsc : ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t c
    rw [hkk c] at this
    exact this
  have hnD : ¬ TC.DesigF R t c := fun e => hn (Or.inr (Or.inr e))
  have h2 : (R.lt t c).mem.data.val = 2 := by
    have hn1' : ¬ (R.lt t c).mem.data.val = 1 := fun e => hn (Or.inl e)
    have hn3 : ¬ (R.lt t c).mem.data.val = 3 := fun e => hn (Or.inr (Or.inl e))
    have := hne c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    omega
  have hcm : IsMember R t c := Or.inl h2
  have ha : c ∈ R.act t := by
    by_contra ha
    obtain ⟨_, hl⟩ := R.hidle t c ha
    apply hn
    unfold TC.TreeAg TC.DesigF IsMember at hc ⊢
    rw [hl] at hc
    exact hc
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  obtain ⟨-, -, -, -, -, -, e_stage, e_dkind, e_dnew, e_dport⟩ := TC.tk_fin hdec
  have eV : viewOf (R.lt t c) = ⟨R.lab c, (R.lt t c).mem.data.val, decode (R.lt t c).reg⟩ := by
    simp [viewOf, ARun.label_eq R t c]
  have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
  have hsm : (decode (R.lt t c).reg).stage = 3 ∧ (decode (R.lt t c).reg).mode = 0 := by
    have hM := TC.tk_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep, eV] at hM
    unfold TC.TsM at hM
    dsimp only at hM
    rcases hM with ⟨-, hst, -, -⟩ | hk | ⟨hk, -, -⟩ | ⟨-, -, -, -, -, hdk, -⟩ |
      ⟨-, -, -, -, -, hnd, -⟩ | ⟨hs3, hmode, -⟩ | ⟨h3, -⟩
    · exfalso; rw [e_stage] at hs1; omega
    · exfalso
      subst hk
      have hreg : decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg := by
        rw [hdec]; exact TC.tk_fin_self (hkk c) hsc
      rw [hreg] at hs1 hk1 hn1
      exact hnD ⟨hcm, hs1, hk1, hn1⟩
    · exfalso
      subst hk
      have : (R.lt (t + 1) c).mem.data.val = 1 := hrol
      omega
    · exfalso; rw [e_dkind] at hk1; omega
    · exfalso; rw [e_dkind] at hk1; rw [e_dnew] at hn1; exact hnd ⟨by omega, by omega⟩
    · exact ⟨hs3, hmode⟩
    · exfalso; omega
  obtain ⟨hs3, hmode⟩ := hsm
  have h3v : (viewOf (R.lt t c)).r.stage = 3 := hs3
  have hMv : (viewOf (R.lt t c)).r.mode = 0 := hmode
  obtain ⟨o, hol, -, hho⟩ := h.mode.1 c hcm hmode
  have hbase : TC.baseOf R t c = R.pos t c := by
    unfold TC.baseOf; rw [ite_eq_right (show ¬ (decode (R.lt t c).reg).stage = 2 by omega)]
  rw [hbase] at hho
  have hro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3 :=
    h.mode.2.1 c hcm hmode (by omega) o hol
  have hlov : R.lab o = (viewOf (R.lt t c)).r.head := hol
  have hmsv : (viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).filter isMem =
      TC.msAt R t c := rfl
  have hn1' : ¬ (R.lt (t + 1) c).mem.data.val = 1 := by omega
  have hnh : TC.nextHome R (t + 1) home c =
      TC.mvP R.G (R.pos t c) (decode (R.lt (t + 1) c).reg).dport := by
    unfold TC.nextHome
    rw [ite_eq_right hn1', ite_eq_left (show TC.Pending R (t + 1) c from ⟨hm1, hs1, hn1, Or.inl hk1⟩), hp']
  cases hf : (viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).find?
      (fun v => v.lab == (viewOf (R.lt t c)).r.head && (v.role == 1 || isMem v)) with
  | none =>
    exfalso
    have e := TC.rm_cls3n (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) _ _ h3v hMv hf
    rw [hstep] at e
    have : out.reg.stage = 3 := by rw [e]; exact h3v
    rw [e_stage] at hs1; omega
  | some v =>
    obtain ⟨rfl, hpo⟩ := TC.rm_find_some R t c o _ hlov v hf
    have hcls := TC.rm_cls3 (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) h3v hMv (viewOf (R.lt t o)) hf
    rw [hstep, hmsv] at hcls
    simp only [TC.rm_viewr, TC.rm_lab] at hcls
    rcases hcls with he | ⟨-, hnd, he⟩ | ⟨hlen, hk2, hnw, -, -, hdo⟩
    · exfalso
      have : out.reg.stage = 3 := by rw [he]; exact hs3
      rw [e_stage] at hs1; omega
    · exfalso
      have ek := congrArg (fun o : Out => o.reg.dkind) he
      have en := congrArg (fun o : Out => o.reg.dnew) he
      simp only [withDec] at ek en
      rw [e_dkind] at hk1
      rw [e_dnew] at hn1
      exact hnd ⟨by omega, by omega⟩
    · unfold TC.DecOf at hdo
      obtain ⟨-, -, hdp, -⟩ := hdo
      obtain ⟨hG1a, hG1b⟩ := TC.rm_g1P23 R h c hcm hs3 hmode
      have hG1 : ∀ j, IsMember R t j → ((decode (R.lt t j).reg).stage = 3 ∨
          (decode (R.lt t j).reg).stage = 4) ∧ (decode (R.lt t j).reg).mode = 0 ∧
          (decode (R.lt t j).reg).head = (decode (R.lt t c).reg).head := by
        intro j hj
        refine ⟨?_, (hG1a j hj).1, (hG1a j hj).2⟩
        rcases hG1b with hall | hcard
        · exact hall j hj
        · exact (TC.rm_allDec R t c (Or.inl hs3) hcm (hlen.trans hcard.symm) j hj).2
      obtain ⟨hpj, -⟩ := TC.rm_pos_home R h o _ hol hro hG1
      have hG : ∀ b, IsMember R t b → R.pos t b = R.pos t c ∧
          ((decode (R.lt t b).reg).stage = 3 ∨ (decode (R.lt t b).reg).stage = 4) ∧
          (decode (R.lt t b).reg).mode = 0 ∧
          (decode (R.lt t b).reg).head = (decode (R.lt t c).reg).head :=
        fun b hb => ⟨(hpj b hb).trans (hpj c hcm).symm, hG1 b hb⟩
      obtain ⟨m, hm, hjob, hres, hport⟩ := TC.ta_fwd rfl hk2
      obtain ⟨jm, hjmM, -, rfl⟩ := TC.ta_member_at R t c m hm
      have hperm := TC.ta_perm_all R t c hcm (fun j hj => (hG j hj).1)
      have hres' : resolve (TC.allMs R t) (viewOf (R.lt t jm)) = none := by
        rw [← TC.resolve_perm hperm (TC.ta_anch R h c)]; exact hres
      obtain ⟨hjs, hjm0, hjh⟩ := hG1 jm hjmM
      have hst' : (decode (R.lt t jm).reg).stage = 3 ∨
          ((decode (R.lt t jm).reg).stage = 4 ∧ ¬ TC.Acked R t jm) := by
        rcases hjs with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, TC.rm_notAcked R h c jm hcm hs3 hjmM e hjm0⟩
      have hpr := (h.probe jm o hjmM hjm0 hst' hjob (hol.trans hjh.symm)).1 hres'
      have hdp' : (decode (R.lt (t + 1) c).reg).dport =
          (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
            (viewOf (R.lt t o)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz).port := by
        rw [e_dport, hdp]
        rcases TC.tk_port _ _ _ _ _ hk2 with e | e
        · have := R.G.degree_le (R.pos t c); omega
        · rw [e]; omega
      refine ⟨hcm, hs3, hmode, ?_, hG, o, hol, hho, hpo, hro, hnw.symm⟩
      rw [hnh, hdp', hport]
      rw [hho] at hpr
      exact hpr

/-- **`HomesOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.wk_homes_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.HomesOk R (t + 1) (TC.nextHome R (t + 1) home) := by
  classical
  have keep := fun c hc => TC.tree_keep R hroot hinit ht h c hc
  have fresh := fun c hc hn => TC.wk_hs_fresh R hroot hinit ht h c hc hn
  have nh_self : ∀ j, (R.lt (t + 1) j).mem.data.val = 1 →
      TC.nextHome R (t + 1) home j = R.pos (t + 1) j := by
    intro j hj; unfold TC.nextHome; rw [ite_eq_left hj]
  -- a fresh tree agent is the only designated forward member, old or fresh
  have fr_unique : ∀ c, TC.TreeAg R (t + 1) c → ¬ TC.TreeAg R t c → ∀ j,
      (TC.DesigF R t j ∨ (TC.TreeAg R (t + 1) j ∧ ¬ TC.TreeAg R t j)) → j = c := by
    intro c hc hn j hj
    obtain ⟨hcm, hc3, -, -, hG, o, hlo, hho, hpo, hro, hnew⟩ := fresh c hc hn
    rcases hj with ⟨hjm, hj4, hjk, hjn⟩ | ⟨hj, hjn⟩
    · have hj0 := h.dsync.1 j hjm hj4 (Or.inr (Or.inl hjk))
      have hnA := TC.rm_notAcked R h c j hcm hc3 hjm hj4 hj0
      obtain ⟨hpj, -, -, hjh⟩ := hG j hjm
      have hro2 : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
        rcases hro with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr e)
      have htk : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t j).reg).dtgt := by
        intro heq; apply hnA; intro o' _ hl' _
        obtain rfl : o' = o := R.hlab (hl'.trans (hjh.trans hlo.symm))
        exact heq
      have hM2 := h.recd.2 j o hjm hj4 hj0 (hpo.trans hpj.symm) (hlo.trans hjh.symm) hro2 htk
      have hdn := congrArg Reg.dnew hM2
      simp only [withDec] at hdn
      have hgs : (decode (R.lt t j).reg).gsz = (decode (R.lt t c).reg).gsz := by
        rcases h.group.2.2.1 j c hjm hcm hj4 (by omega) (by omega) with ⟨e, -⟩ | ⟨e, -⟩
        · exact e.symm
        · omega
      rw [hpj, hgs, TC.wk_hs_same R h c hcm hc3 hG o hlo hho j hjm] at hdn
      exact R.hlab (by omega)
    · obtain ⟨hjm, hj3, -, -, -, o', hlo', -, -, -, hnew'⟩ := fresh j hj hjn
      obtain ⟨hpj, -, -, hjh⟩ := hG j hjm
      have eo : o = o' := R.hlab (hlo.trans (hjh.symm.trans hlo'.symm))
      subst eo
      have hgs : (decode (R.lt t j).reg).gsz = (decode (R.lt t c).reg).gsz :=
        (h.group.1 j c hjm hcm (by omega) (by omega)).1
      rw [hpj, hgs, TC.wk_hs_same R h c hcm hc3 hG o hlo hho j hjm] at hnew'
      exact R.hlab (by omega)
  have H1 : ∀ c c', TC.TreeAg R (t + 1) c → TC.TreeAg R (t + 1) c' →
      TC.nextHome R (t + 1) home c = TC.nextHome R (t + 1) home c' → c = c' := by
    have oldfr : ∀ a b, TC.TreeAg R t a → TC.TreeAg R (t + 1) b → ¬ TC.TreeAg R t b →
        TC.nextHome R (t + 1) home a ≠ TC.nextHome R (t + 1) home b := by
      intro a b ha hb hbn he
      obtain ⟨-, -, -, hvis, -⟩ := fresh b hb hbn
      obtain ⟨-, -, -, -, -, -, hnh, -⟩ := keep a ha
      rcases ha with ha1 | ha3 | haD
      · exact hvis (by rw [← he, hnh]; exact h.homes.2.1 a (Or.inl ha1))
      · exact hvis (by rw [← he, hnh]; exact h.homes.2.1 a (Or.inr ha3))
      · have e := fr_unique b hb hbn a (Or.inl haD)
        subst e
        exact hbn (Or.inr (Or.inr haD))
    intro c c' hc hc' he
    by_cases hn : TC.TreeAg R t c <;> by_cases hn' : TC.TreeAg R t c'
    · obtain ⟨-, -, -, -, -, -, k1, -⟩ := keep c hn
      obtain ⟨-, -, -, -, -, -, k2, -⟩ := keep c' hn'
      rw [k1, k2] at he
      exact h.homes.1 c c' hn hn' he
    · exact absurd he (oldfr c c' hn hc' hn')
    · exact absurd he.symm (oldfr c' c hn' hc hn)
    · exact (fr_unique c hc hn c' (Or.inr ⟨hc', hn'⟩)).symm
  refine ⟨H1, ?_, ?_, ?_⟩
  · intro c hc
    rcases hc with h1 | h3
    · rw [nh_self c h1]; exact ⟨t + 1, le_rfl, c, h1, rfl⟩
    · obtain ⟨-, hne, -, -⟩ := h.basic
      have hr : (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3 := by
        have := hne c
        have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
        by_cases h2 : (R.lt t c).mem.data.val = 2
        · exact absurd h3 (TC.wk_hs_role2 R h c h2)
        · omega
      have hT : TC.TreeAg R t c := by
        rcases hr with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      obtain ⟨-, -, -, -, -, -, k7, -⟩ := keep c hT
      rw [k7]
      exact TC.wk_hs_vis_mono R t _ (h.homes.2.1 c hr)
  · intro x hx
    rcases TC.wk_hs_vis_succ R t x hx with hv | ⟨j, hj1, hjp⟩
    · obtain ⟨c, hc, hcx⟩ := h.homes.2.2.1 x hv
      have hT : TC.TreeAg R t c := by
        rcases hc with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      obtain ⟨-, k2, -, -, -, -, k7, -⟩ := keep c hT
      exact ⟨c, k2 hc, k7.trans hcx⟩
    · exact ⟨j, Or.inl hj1, (nh_self j hj1).trans hjp⟩
  · intro c hD hv
    have hvt : ¬ TC.Visited R t (TC.nextHome R (t + 1) home c) := by
      by_cases hn : TC.TreeAg R t c
      · obtain ⟨-, -, -, -, -, -, k7, k8⟩ := keep c hn
        rw [k7]
        exact h.homes.2.2.2 c (k8 hD).1
      · exact (fresh c (Or.inr (Or.inr hD)) hn).2.2.2.1
    rcases TC.wk_hs_vis_succ R t _ hv with hv' | ⟨j, hj1, hjp⟩
    · exact hvt hv'
    · have e := H1 j c (Or.inl hj1) (Or.inr (Or.inr hD)) ((nh_self j hj1).trans hjp)
      subst e
      have hm : (R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3 := hD.1
      omega


open Classical in
/-- At the acknowledgement of a settled owner `c`, every member stands at its node in `DEC`, in
DFS mode with head `c` (the counting prefix of `TC.an_ackS`). -/
theorem TC.wk_ackAll {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (c : Fin k) (hr1 : (R.lt t c).mem.data.val = 1) (g0 : View)
    (hg0 : ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v && v.r.mode == 0 &&
      v.r.head == (viewOf (R.lt t c)).lab)).head? = some g0)
    (hdecs : (((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v &&
      v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz)
    (htick : (viewOf (R.lt t c)).r.tick ≠ g0.r.dtgt) (hg0st : g0.r.stage = 4) :
    (∃ g, IsMember R t g) ∧ ∀ a, IsMember R t a → R.pos t a = R.pos t c ∧
      (decode (R.lt t a).reg).mode = 0 ∧ (decode (R.lt t a).reg).head = R.lab c ∧
      (decode (R.lt t a).reg).stage = 4 := by
  have hg0mem := List.mem_of_mem_head? hg0
  rw [List.mem_filter] at hg0mem
  obtain ⟨g, -, hpos, rfl⟩ := TC.tk_os_mem R t c g0 hg0mem.1
  have hq := hg0mem.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  have hvg : (viewOf (R.lt t g)).r = decode (R.lt t g).reg := rfl
  rw [hvg] at hdecs
  have hlabc : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  have hgM : IsMember R t g := (TC.isMem_viewOf _).mp hq.1.1
  have hgs4 : (decode (R.lt t g).reg).stage = 4 := hg0st
  have hgm0 : (decode (R.lt t g).reg).mode = 0 := hq.1.2
  have hghead : (decode (R.lt t g).reg).head = R.lab c := by rw [← hlabc, ← hq.2]; rfl
  have htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t g).reg).dtgt := htick
  have hnackg : ¬ TC.Acked R t g :=
    TC.ta_notAcked R t g c hpos.symm hghead.symm (Or.inl hr1) htk
  have hrec := h.recd.2 g c hgM hgs4 hgm0 hpos.symm hghead.symm (Or.inl hr1) htk
  rw [hpos] at hrec
  have hXk := TC.ta_kinds (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz
  generalize hX : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz = X at hrec hXk
  have hk : (decode (R.lt t g).reg).dkind = X.kind := congrArg Reg.dkind hrec
  have hcount : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t g).reg).gsz := by
    rcases hXk with h1 | h1 | h1 | h1
    · exact (h.count g ⟨hgM, hgs4, hgm0, Or.inl (hk.trans h1)⟩).2 hnackg
    · exact (h.count g ⟨hgM, hgs4, hgm0, Or.inr (Or.inl (hk.trans h1))⟩).2 hnackg
    · exact (h.count g ⟨hgM, hgs4, hgm0, Or.inr (Or.inr (hk.trans h1))⟩).2 hnackg
    · exact h.grp.2 g hgM hgs4 hgm0 (hk.trans h1) hnackg
  have hS : (Finset.univ.filter (fun a => a ≠ c ∧ R.pos t a = R.pos t c ∧
      ((fun v : View => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab &&
        v.r.stage == 4) (viewOf (R.lt t a))) = true)).card = (decode (R.lt t g).reg).gsz := by
    rw [← hdecs, List.filter_filter, os_filter_length, TC.coLights_filter, Multiset.card_map,
      Finset.card_val]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro a _
    simp only [Bool.and_eq_true]
    exact and_congr_right fun _ => and_congr_right fun _ => and_comm
  have hsub : (Finset.univ.filter (fun a => a ≠ c ∧ R.pos t a = R.pos t c ∧
      ((fun v : View => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab &&
        v.r.stage == 4) (viewOf (R.lt t a))) = true)) ⊆
      Finset.univ.filter (fun a => IsMember R t a) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at ha ⊢
    exact (TC.isMem_viewOf _).mp ha.2.2.1.1.1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hS, hcount])
  have hall : ∀ a, IsMember R t a → R.pos t a = R.pos t c ∧ (decode (R.lt t a).reg).mode = 0 ∧
      (decode (R.lt t a).reg).head = R.lab c ∧ (decode (R.lt t a).reg).stage = 4 := by
    intro a ha
    have hm : a ∈ Finset.univ.filter (fun a => IsMember R t a) := by simpa using ha
    rw [← heq] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq] at hm
    refine ⟨hm.2.1, hm.2.2.1.1.2, ?_, hm.2.2.2⟩
    rw [← hlabc]; exact hm.2.2.1.2
  exact ⟨⟨g, hgM⟩, hall⟩

theorem TC.wk_os_mem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i a : Fin k) (hne : a ≠ i) (hp : R.pos t a = R.pos t i) :
    viewOf (R.lt t a) ∈ sh_osOf (coLights (R.pos t) (R.lt t) i) := by
  apply Multiset.mem_coe.mp
  rw [TC.osOf_coe]
  unfold coLights
  rw [Multiset.map_map]
  exact Multiset.mem_map.mpr ⟨a, Finset.mem_val.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hp⟩), rfl⟩

/-! ### The static walk on abstract data -/

/-- The settled agents a scout sees, from the label of the first one. -/
def TC.wkL (o : Option ℕ) : List View :=
  match o with
  | none => []
  | some l => [⟨l, 1, {}⟩]

/-- A move from `x` by an optional port. -/
def TC.wkMv {V : Type} (mv : V → ℕ → V) (x : V) : Option ℕ → V
  | some q => mv x q
  | none => x

/-- The static walk on abstract data: degrees, reverse ports, moves and first labels. -/
def TC.wkPW {V : Type} (deg : V → ℕ) (rv : V → ℕ → ℕ) (mv : V → ℕ → V) (O : V → Option ℕ) :
    ℕ → V → Reg → Reg
  | 0, _, r => r
  | f + 1, x, r =>
    if r.stage = 2 ∧ r.wph ≠ 4 then
      TC.wkPW deg rv mv O f (TC.wkMv mv x (walk (deg x) (rv x) ⟨0, 2, r⟩ (TC.wkL (O x))).move)
        (walk (deg x) (rv x) ⟨0, 2, r⟩ (TC.wkL (O x))).reg
    else r

theorem TC.wkPW_succ {V : Type} (deg : V → ℕ) (rv : V → ℕ → ℕ) (mv : V → ℕ → V)
    (O : V → Option ℕ) (f : ℕ) (x : V) (r : Reg) :
    TC.wkPW deg rv mv O (f + 1) x r = if r.stage = 2 ∧ r.wph ≠ 4 then
      TC.wkPW deg rv mv O f (TC.wkMv mv x (walk (deg x) (rv x) ⟨0, 2, r⟩ (TC.wkL (O x))).move)
        (walk (deg x) (rv x) ⟨0, 2, r⟩ (TC.wkL (O x))).reg
    else r := rfl

/-- One hop of the walk: port `0` from `x`, or port `1` from the far end `u` of the port-`0` edge
of `x` when that edge enters `u` by port `0` (the walk then assumes a loop). -/
def TC.wkHop {V : Type} (deg : V → ℕ) (rv : V → ℕ → ℕ) (mv : V → ℕ → V) (x u : V) (p : ℕ) :
    Prop :=
  (u = x ∧ p = 0) ∨ (p = 1 ∧ 0 < deg x ∧ mv x 0 = u ∧ rv x 0 = 0)

/-- **The shapes of a static walk**: a settled agent at `x` (`rk = 1`), a record after one or two
`f`-steps (`rk = 2`, `rk = 3`) with the hops taken, or no record. -/
theorem TC.wk_trace {V : Type} (deg : V → ℕ) (rv : V → ℕ → ℕ) (mv : V → ℕ → V)
    (O : V → Option ℕ) (x : V) :
    let res := TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)
    (res.rk = 1 ∧ O x = some res.rLab) ∨
    (res.rk = 2 ∧ ∃ u p, TC.wkHop deg rv mv x u p ∧ p < deg u ∧ O (mv u p) = some res.rLab ∧
      res.rQA = rv u p) ∨
    (res.rk = 3 ∧ ∃ u0 p0, TC.wkHop deg rv mv x u0 p0 ∧ p0 < deg u0 ∧ res.rQM = rv u0 p0 ∧
      ∃ u p, TC.wkHop deg rv mv (mv u0 p0) u p ∧ p < deg u ∧ O (mv u p) = some res.rLab ∧
        res.rQA = rv u p) ∨
    (res.rk ≠ 1 ∧ res.rk ≠ 2 ∧ res.rk ≠ 3) := by
  intro res
  have e : res = TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg) := rfl
  cases hx : O x with
  | some l =>
    left
    simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx] at e
    rw [e]; simp
  | none =>
    by_cases d0 : 1 ≤ deg x
    swap
    · right; right; right
      simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, d0] at e
      rw [e]; simp
    cases hy : O (mv x 0) with
    | some l =>
      right; left
      simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, d0] at e
      rw [e]
      exact ⟨rfl, x, 0, Or.inl ⟨rfl, rfl⟩, d0, hy, rfl⟩
    | none =>
      by_cases lc : rv x 0 = 0
      · by_cases d1 : 2 ≤ deg (mv x 0)
        swap
        · right; right; right
          simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, d0, d1, lc] at e
          rw [e]; simp
        cases hy' : O (mv (mv x 0) 1) with
        | some l =>
          right; left
          simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hy', d0, d1, lc] at e
          rw [e]
          exact ⟨rfl, mv x 0, 1, Or.inr ⟨rfl, d0, rfl, lc⟩, d1, hy', rfl⟩
        | none =>
          by_cases d2 : 1 ≤ deg (mv (mv x 0) 1)
          swap
          · right; right; right
            simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hy', d0, d1, d2, lc] at e
            rw [e]; simp
          cases hw : O (mv (mv (mv x 0) 1) 0) with
          | some l =>
            right; right; left
            simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hy', hw, d0, d1, d2, lc] at e
            rw [e]
            exact ⟨rfl, mv x 0, 1, Or.inr ⟨rfl, d0, rfl, lc⟩, d1, rfl, _, 0, Or.inl ⟨rfl, rfl⟩,
              d2, hw, rfl⟩
          | none =>
            by_cases lc2 : rv (mv (mv x 0) 1) 0 = 0
            swap
            · right; right; right
              simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hy', hw, d0, d1, d2, lc, lc2] at e
              rw [e]; simp
            by_cases d3 : 2 ≤ deg (mv (mv (mv x 0) 1) 0)
            swap
            · right; right; right
              simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hy', hw, d0, d1, d2, d3, lc, lc2] at e
              rw [e]; simp
            cases hz : O (mv (mv (mv (mv x 0) 1) 0) 1) with
            | some l =>
              right; right; left
              simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hy', hw, hz, d0, d1, d2, d3, lc, lc2] at e
              rw [e]
              exact ⟨rfl, mv x 0, 1, Or.inr ⟨rfl, d0, rfl, lc⟩, d1, rfl, _, 1,
                Or.inr ⟨rfl, d2, rfl, lc2⟩, d3, hz, rfl⟩
            | none =>
              right; right; right
              simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hy', hw, hz, d0, d1, d2, d3, lc, lc2] at e
              rw [e]; simp
      · by_cases d2 : 1 ≤ deg (mv x 0)
        swap
        · right; right; right
          simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, d0, d2, lc] at e
          rw [e]; simp
        cases hw : O (mv (mv x 0) 0) with
        | some l =>
          right; right; left
          simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hw, d0, d2, lc] at e
          rw [e]
          exact ⟨rfl, x, 0, Or.inl ⟨rfl, rfl⟩, d0, rfl, _, 0, Or.inl ⟨rfl, rfl⟩, d2, hw, rfl⟩
        | none =>
          by_cases lc2 : rv (mv x 0) 0 = 0
          swap
          · right; right; right
            simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hw, d0, d2, lc, lc2] at e
            rw [e]; simp
          by_cases d3 : 2 ≤ deg (mv (mv x 0) 0)
          swap
          · right; right; right
            simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hw, d0, d2, d3, lc, lc2] at e
            rw [e]; simp
          cases hz : O (mv (mv (mv x 0) 0) 1) with
          | some l =>
            right; right; left
            simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hw, hz, d0, d2, d3, lc, lc2] at e
            rw [e]
            exact ⟨rfl, x, 0, Or.inl ⟨rfl, rfl⟩, d0, rfl, _, 1, Or.inr ⟨rfl, d2, rfl, lc2⟩, d3,
              hz, rfl⟩
          | none =>
            right; right; right
            simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hw, hz, d0, d2, d3, lc, lc2] at e
            rw [e]; simp

theorem TC.wk_sw1 {V : Type} (deg : V → ℕ) (rv : V → ℕ → ℕ) (mv : V → ℕ → V)
    (O : V → Option ℕ) (x : V) (pc l : ℕ) (hx : O x = none)
    (hc : (pc = 0 ∧ 1 ≤ deg x) ∨ (pc = 1 ∧ 2 ≤ deg x ∧ mv x 0 = x ∧ rv x 0 = 0))
    (hz : O (mv x pc) = some l) :
    (TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rk = 2 ∧
    (TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rLab = l ∧
    (TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rQA = rv x pc := by
  rcases hc with ⟨rfl, d0⟩ | ⟨rfl, d1, hl, lc⟩
  · simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hz, d0]
  · have d0 : 1 ≤ deg x := by omega
    simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hz, d0, d1, hl, lc]

theorem TC.wk_sw2 {V : Type} (deg : V → ℕ) (rv : V → ℕ → ℕ) (mv : V → ℕ → V)
    (O : V → Option ℕ) (x : V) (pc pa l : ℕ) (hx : O x = none)
    (hc : (pc = 0 ∧ 1 ≤ deg x) ∨ (pc = 1 ∧ 2 ≤ deg x ∧ mv x 0 = x ∧ rv x 0 = 0))
    (hy : O (mv x pc) = none) (hlc : pc = 0 → rv x 0 ≠ 0)
    (ha : (pa = 0 ∧ 1 ≤ deg (mv x pc)) ∨
      (pa = 1 ∧ 2 ≤ deg (mv x pc) ∧ mv (mv x pc) 0 = mv x pc ∧ rv (mv x pc) 0 = 0))
    (hz : O (mv (mv x pc) pa) = some l) :
    (TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rk = 3 ∧
    (TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rLab = l ∧
    (TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rQA =
      rv (mv x pc) pa ∧
    (TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rQM = rv x pc := by
  rcases hc with ⟨rfl, d0⟩ | ⟨rfl, d1, hl, lc⟩
  · have lc := hlc rfl
    rcases ha with ⟨rfl, e0⟩ | ⟨rfl, e1, el, elc⟩
    · simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hz, d0, e0, lc]
    · have e0 : 1 ≤ deg (mv x 0) := by omega
      simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hz, d0, e0, e1, el, elc, lc]
  · have d0 : 1 ≤ deg x := by omega
    rcases ha with ⟨rfl, e0⟩ | ⟨rfl, e1, el, elc⟩
    · simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hz, d0, d1, hl, lc, e0]
    · have e0 : 1 ≤ deg (mv x 1) := by omega
      simp [TC.wkPW_succ, walk, TC.wkL, top, getS, push, setS, TC.wkMv, b2n, hx, hy, hz, d0, d1, hl, lc, e0, e1, el, elc]
theorem TC.wk_sw0 {V : Type} (deg : V → ℕ) (rv : V → ℕ → ℕ) (mv : V → ℕ → V)
    (O : V → Option ℕ) (x : V) (l : ℕ) (hx : O x = some l) :
    (TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rk = 1 ∧
    (TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)).rLab = l := by
  simp [TC.wkPW_succ, walk, TC.wkL, top, getS, hx]

/-! ### The static walk of a round -/

/-- The label of the first settled agent a scout meets at `x` (on the future tree). -/
noncomputable def TC.wkO {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (H : Fin k → Fin n) (x : Fin n) : Option ℕ :=
  (((TC.setAt R T H x).filter (fun v => v.role == 1)).head?).map (·.lab)

/-- `TC.swalk` is the abstract walk `TC.wkPW` of the round. -/
theorem TC.wk_bridge {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (H : Fin k → Fin n) : ∀ f x r, TC.swalk R T H f x r =
      TC.wkPW R.G.degree (fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G) (TC.wkO R T H) f x r
  | 0, _, _ => rfl
  | f + 1, x, r => by
    have key : ∀ o : Option ℕ,
        o = (((TC.wkL o).filter (fun v => v.role == 1)).head?).map (·.lab) := by
      intro o; cases o <;> rfl
    obtain ⟨e1, e2⟩ := TC.wk_walk_S (R.G.degree x) (sh_revOf (R.G.rev x)) 0 0 2 2 r
      (TC.setAt R T H x) (TC.wkL (TC.wkO R T H x)) (key (TC.wkO R T H x))
    rw [TC.wkPW_succ]
    unfold TC.swalk
    split_ifs
    · rw [e1, e2, TC.wk_bridge R T H f]
      congr 1
      cases (walk (R.G.degree x) (sh_revOf (R.G.rev x)) ⟨0, 2, r⟩
        (TC.wkL (TC.wkO R T H x))).move <;> rfl
    · rfl

/-- A settled agent or designated forward member (an occupant of its home for the walk). -/
def TC.wkOc {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ) (a : Fin k) :
    Prop :=
  (R.lt T a).mem.data.val = 1 ∨ TC.DesigF R T a

/-- **Short helper chains**: the anchor of the helper `c` is an occupant, or a helper whose anchor
is an occupant. -/
def TC.wkDep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ) (c : Fin k) :
    Prop :=
  ∃ a, R.lab a + 2 = (decode (R.lt T c).reg).fLab ∧ (TC.wkOc R T a ∨
    ((R.lt T a).mem.data.val = 3 ∧ ∃ a2, R.lab a2 + 2 = (decode (R.lt T a).reg).fLab ∧
      TC.wkOc R T a2))

theorem TC.wk_O_some {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (H : Fin k → Fin n) (x : Fin n) (l : ℕ) (h : TC.wkO R T H x = some l) :
    ∃ b, TC.wkOc R T b ∧ H b = x ∧ R.lab b = l := by
  classical
  unfold TC.wkO at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have hv2 := (List.mem_filter.mp (List.mem_of_mem_head? hv)).1
  unfold TC.setAt at hv2
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv2
  rw [Finset.mem_toList, Finset.mem_filter] at hj
  exact ⟨j, hj.2.1, hj.2.2, rfl⟩

theorem TC.wk_O_ne {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (H : Fin k → Fin n) (b : Fin k) (hb : TC.wkOc R T b) : TC.wkO R T H (H b) ≠ none := by
  classical
  unfold TC.wkO
  intro hn
  have hm : (⟨R.lab b, 1, decode (R.lt T b).reg⟩ : View) ∈
      (TC.setAt R T H (H b)).filter (fun v => v.role == 1) := by
    refine List.mem_filter.mpr ⟨?_, rfl⟩
    unfold TC.setAt
    exact List.mem_map.mpr ⟨b, Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, rfl⟩), rfl⟩
  cases hh : ((TC.setAt R T H (H b)).filter (fun v => v.role == 1)).head? with
  | none =>
    rw [List.head?_eq_none_iff] at hh
    rw [hh] at hm
    simp at hm
  | some v => rw [hh] at hn; simp at hn

theorem TC.wk_O_eq {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (H : Fin k → Fin n)
    (hinj : ∀ a b, TC.TreeAg R T a → TC.TreeAg R T b → H a = H b → a = b)
    (b : Fin k) (hb : TC.wkOc R T b) : TC.wkO R T H (H b) = some (R.lab b) := by
  cases hO : TC.wkO R T H (H b) with
  | none => exact absurd hO (TC.wk_O_ne R T H b hb)
  | some l =>
    obtain ⟨b', hb', hh, hl⟩ := TC.wk_O_some R T H _ l hO
    have hT : ∀ a, TC.wkOc R T a → TC.TreeAg R T a := by
      intro a ha
      rcases ha with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
    rw [← hl, hinj b' b (hT b' hb') (hT b hb) hh]

theorem TC.wk_view {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (j : Fin k) :
    viewOf (R.lt T j) = ⟨R.lab j, (R.lt T j).mem.data.val, decode (R.lt T j).reg⟩ := by
  simp [viewOf, ARun.label_eq R T j]

theorem TC.wk_find_some {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (a q l : ℕ) (h : findRec ((TC.allMs R T).filter (fun h => h.role == 3)) a q = some l) :
    ∃ j, (R.lt T j).mem.data.val = 3 ∧ R.lab j = l ∧ (decode (R.lt T j).reg).fLab = a + 2 ∧
      (decode (R.lt T j).reg).aPort = q := by
  classical
  unfold findRec at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some hv
  have hm := List.mem_of_find?_eq_some hv
  obtain ⟨hm, h3⟩ := List.mem_filter.mp hm
  unfold TC.allMs at hm
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hm
  rw [TC.wk_view] at hp h3 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hp h3
  exact ⟨j, h3, rfl, hp.1, hp.2⟩

theorem TC.wk_find_ne {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (j : Fin k) (hj : (R.lt T j).mem.data.val = 3) (a q : ℕ)
    (hf : (decode (R.lt T j).reg).fLab = a + 2) (hq : (decode (R.lt T j).reg).aPort = q) :
    findRec ((TC.allMs R T).filter (fun h => h.role == 3)) a q ≠ none := by
  classical
  unfold findRec
  intro hn
  have hm : viewOf (R.lt T j) ∈ (TC.allMs R T).filter (fun h => h.role == 3) := by
    refine List.mem_filter.mpr ⟨?_, by simp [viewOf, hj]⟩
    unfold TC.allMs
    exact List.mem_map.mpr ⟨j, Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hj⟩), rfl⟩
  cases hh : ((TC.allMs R T).filter (fun h => h.role == 3)).find?
      (fun h => h.r.fLab == a + 2 && h.r.aPort == q) with
  | none =>
    have := List.find?_eq_none.mp hh _ hm
    simp [viewOf, hf, hq] at this
  | some v => rw [hh] at hn; simp at hn

theorem TC.wk_res (ms : List View) (r : Reg) :
    resolve ms ⟨0, 2, r⟩ = if r.rk = 1 then some r.rLab else if r.rk = 2 then
      findRec (ms.filter (fun h => h.role == 3)) r.rLab r.rQA else if r.rk = 3 then
      (findRec (ms.filter (fun h => h.role == 3)) r.rLab r.rQA).bind
        (fun c => findRec (ms.filter (fun h => h.role == 3)) c r.rQM) else none := by
  unfold resolve
  dsimp only
  split <;> rename_i h <;> simp_all

theorem TC.wk_back {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (x : Fin n) (q : ℕ) (hq : q < G.degree x) :
    TC.mvP G (TC.mvP G x q) (sh_revOf (G.rev x) q) = x := by
  have hd := lt_of_lt_of_le hq (G.degree_le x)
  let p : Fin D := ⟨q, hd⟩
  simp only [TC.mvP, toAct, sh_revOf, dite_eq_left hd, stepTo]
  rw [dite_eq_left (G.rev x p).isLt]
  exact G.rev_spec x p hq

theorem TC.wk_inj {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (u : Fin n) (p q : ℕ) (hp : p < G.degree u) (hq : q < G.degree u)
    (h : TC.mvP G u p = TC.mvP G u q) : p = q := by
  have hpD : p < D := lt_of_lt_of_le hp (G.degree_le u)
  have hqD : q < D := lt_of_lt_of_le hq (G.degree_le u)
  have hm' : G.nbr u ⟨p, hpD⟩ = G.nbr u ⟨q, hqD⟩ := by
    simpa [TC.mvP, toAct, hpD, hqD, stepTo] using h
  by_contra hne
  exact G.nbr_inj u ⟨p, hpD⟩ ⟨q, hqD⟩ hp hq (fun e => hne (Fin.mk.inj_iff.mp e)) hm'

theorem TC.wk_loopRev {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (x : Fin n) (h0 : 0 < G.degree x) (hl : TC.mvP G x 0 = x) : sh_revOf (G.rev x) 0 = 0 := by
  have hb := TC.wk_back G x 0 h0
  rw [hl] at hb
  have hlt := (TC.an_rev G x 0 h0).1
  rw [hl] at hlt
  exact TC.wk_inj G x _ 0 hlt h0 (hb.trans hl.symm)

/-- **The home of a matched record**: an owner `j` whose anchor record names the agent `b` at the
end of the last hop of a walk from `x` lives at `x`. -/
theorem TC.wk_hopHome {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {T : ℕ}
    {H : Fin k → Fin n} (hA : TC.AnchorsOk R T H) (j b : Fin k)
    (hj : (R.lt T j).mem.data.val = 1 ∨ (R.lt T j).mem.data.val = 3)
    (hf : (decode (R.lt T j).reg).fLab = R.lab b + 2) (x u : Fin n) (p : ℕ)
    (hb : H b = TC.mvP R.G u p) (hq : (decode (R.lt T j).reg).aPort = sh_revOf (R.G.rev u) p)
    (hp : p < R.G.degree u)
    (hop : TC.wkHop R.G.degree (fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G) x u p) :
    H j = x := by
  obtain ⟨hfp, hap, a, -, hla, hha⟩ := (hA j hj).1 (by omega)
  have e : a = b := R.hlab (by omega)
  rw [e] at hha
  have hu : H j = u := TC.wk_mvP_rev R.G _ _ _ _ hfp hp (hha.symm.trans hb) (hap.symm.trans hq)
  rcases hop with ⟨rfl, -⟩ | ⟨rfl, h0, hxu, hrv⟩
  · exact hu
  · by_cases hl : (decode (R.lt T j).reg).loop0 = 1
    · have hloop := ((hA j hj).2 hl).2
      rw [hu] at hloop
      have hbk := TC.wk_back R.G x 0 h0
      have hrv' : sh_revOf (R.G.rev x) 0 = 0 := hrv
      rw [hxu, hrv', hloop] at hbk
      exact hu.trans hbk
    · exfalso
      have hfp0 : TC.fPort (decode (R.lt T j).reg) = 0 := by simp [TC.fPort, hl]
      rw [hfp0, hu] at hha hfp
      have := TC.wk_inj R.G u 0 1 hfp hp (hha.symm.trans hb)
      omega

/-- **Resolved walks are sound** (static): a walk record that resolves to `l` names an owner or a
designated forward member with label `l` whose home is the start node. -/
theorem TC.wk_some {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {T : ℕ}
    {H : Fin k → Fin n} (hA : TC.AnchorsOk R T H) (x : Fin n) (l : ℕ)
    (hres : resolve (TC.allMs R T) ⟨0, 2,
      TC.swalk R T H 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)⟩ = some l) :
    ∃ a, (((R.lt T a).mem.data.val = 1 ∨ (R.lt T a).mem.data.val = 3) ∨ TC.DesigF R T a) ∧
      R.lab a = l ∧ H a = x := by
  rw [TC.wk_bridge, TC.wk_res] at hres
  have ht := TC.wk_trace R.G.degree (fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G)
    (TC.wkO R T H) x
  dsimp only at ht
  generalize TC.wkPW R.G.degree (fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G) (TC.wkO R T H) 14 x
    ({ stage := 2, wph := 1, slen := 1 } : Reg) = W at hres ht
  rcases ht with ⟨h1, hO⟩ | ⟨h2, u, p, hop, hp, hO, hq⟩ |
    ⟨h3, u0, p0, hop0, hp0, hqm, u, p, hop, hp, hO, hq⟩ | ⟨n1, n2, n3⟩
  · rw [ite_eq_left h1] at hres
    obtain ⟨b, hb, hbx, hbl⟩ := TC.wk_O_some R T H x _ hO
    refine ⟨b, ?_, hbl.trans (Option.some.inj hres), hbx⟩
    rcases hb with e | e
    · exact Or.inl (Or.inl e)
    · exact Or.inr e
  · rw [ite_eq_right (show ¬ W.rk = 1 by omega), ite_eq_left h2] at hres
    obtain ⟨j, hj3, hjl, hjf, hjq⟩ := TC.wk_find_some R T _ _ l hres
    obtain ⟨b, -, hbx, hbl⟩ := TC.wk_O_some R T H _ _ hO
    refine ⟨j, Or.inl (Or.inr hj3), hjl, ?_⟩
    exact TC.wk_hopHome R hA j b (Or.inr hj3) (by rw [hjf, hbl]) x u p hbx (hjq.trans hq) hp hop
  · rw [ite_eq_right (show ¬ W.rk = 1 by omega), ite_eq_right (show ¬ W.rk = 2 by omega), ite_eq_left h3] at hres
    obtain ⟨l1, hf1, hf2⟩ := Option.bind_eq_some_iff.mp hres
    obtain ⟨j1, hj13, hj1l, hj1f, hj1q⟩ := TC.wk_find_some R T _ _ l1 hf1
    obtain ⟨j2, hj23, hj2l, hj2f, hj2q⟩ := TC.wk_find_some R T _ _ l hf2
    obtain ⟨b, -, hbx, hbl⟩ := TC.wk_O_some R T H _ _ hO
    have e1 : H j1 = TC.mvP R.G u0 p0 :=
      TC.wk_hopHome R hA j1 b (Or.inr hj13) (by rw [hj1f, hbl]) _ u p hbx (hj1q.trans hq) hp hop
    refine ⟨j2, Or.inl (Or.inr hj23), hj2l, ?_⟩
    exact TC.wk_hopHome R hA j2 j1 (Or.inr hj23) (by rw [hj2f, hj1l]) x u0 p0 e1
      (hj2q.trans hqm) hp0 hop0
  · rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3] at hres
    exact absurd hres (by simp)

theorem TC.wk_not_oc3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {T : ℕ}
    {H : Fin k → Fin n} (hH : TC.HomesOk R T H) (a : Fin k) (h3 : (R.lt T a).mem.data.val = 3) :
    ¬ TC.wkOc R T a := by
  rintro (e | e)
  · omega
  · exact hH.2.2.2 a e (hH.2.1 a (Or.inr h3))

/-- **The walk from the home of a helper resolves** (static): with short helper chains, the walk
from the home of a helper finds a record. -/
theorem TC.wk_found {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {T : ℕ}
    {H : Fin k → Fin n} (hA : TC.AnchorsOk R T H) (hH : TC.HomesOk R T H) (c : Fin k)
    (hc : (R.lt T c).mem.data.val = 3) (hdep : TC.wkDep R T c) :
    resolve (TC.allMs R T) ⟨0, 2,
      TC.swalk R T H 14 (H c) ({ stage := 2, wph := 1, slen := 1 } : Reg)⟩ ≠ none := by
  have hinj := hH.1
  have hOcT : ∀ a, TC.wkOc R T a → TC.TreeAg R T a := by
    intro a ha
    rcases ha with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  have hOn : ∀ a, (R.lt T a).mem.data.val = 3 → TC.wkO R T H (H a) = none := by
    intro a ha
    cases hO : TC.wkO R T H (H a) with
    | none => rfl
    | some l =>
      exfalso
      obtain ⟨b, hb, hbx, -⟩ := TC.wk_O_some R T H _ l hO
      have e := hinj b a (hOcT b hb) (Or.inr (Or.inl ha)) hbx
      rw [e] at hb
      exact TC.wk_not_oc3 R hH a ha hb
  have hpc : ∀ a, (R.lt T a).mem.data.val = 3 → 2 ≤ (decode (R.lt T a).reg).fLab →
      ((TC.fPort (decode (R.lt T a).reg) = 0 ∧ 1 ≤ R.G.degree (H a)) ∨
       (TC.fPort (decode (R.lt T a).reg) = 1 ∧ 2 ≤ R.G.degree (H a) ∧
         TC.mvP R.G (H a) 0 = H a ∧ sh_revOf (R.G.rev (H a)) 0 = 0)) := by
    intro a ha hf
    have hfp := ((hA a (Or.inr ha)).1 hf).1
    by_cases hl : (decode (R.lt T a).reg).loop0 = 1
    · have e : TC.fPort (decode (R.lt T a).reg) = 1 := by simp [TC.fPort, hl]
      obtain ⟨h0, hlp⟩ := (hA a (Or.inr ha)).2 hl
      rw [e] at hfp
      exact Or.inr ⟨e, by omega, hlp, TC.wk_loopRev R.G _ h0 hlp⟩
    · have e : TC.fPort (decode (R.lt T a).reg) = 0 := by simp [TC.fPort, hl]
      rw [e] at hfp
      exact Or.inl ⟨e, by omega⟩
  obtain ⟨a, hla, hda⟩ := hdep
  have hfc : 2 ≤ (decode (R.lt T c).reg).fLab := by omega
  obtain ⟨hfp, hap, a', -, hla', hha'⟩ := (hA c (Or.inr hc)).1 hfc
  have ea : a = a' := R.hlab (by omega)
  subst ea
  have hx := hOn c hc
  rw [TC.wk_bridge, TC.wk_res]
  rcases hda with hOa | ⟨ha3, a2, hla2, hOa2⟩
  · have hz : TC.wkO R T H (TC.mvP R.G (H c) (TC.fPort (decode (R.lt T c).reg))) =
        some (R.lab a) := by
      rw [← hha']; exact TC.wk_O_eq R T H hinj a hOa
    obtain ⟨r2, rL, rQ⟩ := TC.wk_sw1 R.G.degree (fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G)
      (TC.wkO R T H) (H c) _ _ hx (hpc c hc hfc) hz
    generalize TC.wkPW R.G.degree (fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G) (TC.wkO R T H) 14
      (H c) ({ stage := 2, wph := 1, slen := 1 } : Reg) = W at r2 rL rQ ⊢
    rw [ite_eq_right (show ¬ W.rk = 1 by omega), ite_eq_left r2, rL, rQ]
    exact TC.wk_find_ne R T c hc _ _ hla.symm hap
  · have hfa : 2 ≤ (decode (R.lt T a).reg).fLab := by omega
    obtain ⟨hfpa, hapa, a2', -, hla2', hha2'⟩ := (hA a (Or.inr ha3)).1 hfa
    have e2 : a2 = a2' := R.hlab (by omega)
    subst e2
    have hha2o := hha2'
    have hy : TC.wkO R T H (TC.mvP R.G (H c) (TC.fPort (decode (R.lt T c).reg))) = none := by
      rw [← hha']; exact hOn a ha3
    have hlc : TC.fPort (decode (R.lt T c).reg) = 0 → sh_revOf (R.G.rev (H c)) 0 ≠ 0 := by
      intro h0 hr
      have h0d : 0 < R.G.degree (H c) := by rw [h0] at hfp; exact hfp
      have hha0 : H a = TC.mvP R.G (H c) 0 := by rw [hha', h0]
      have hbk := TC.wk_back R.G (H c) 0 h0d
      rw [hr, ← hha0] at hbk
      by_cases hl : (decode (R.lt T a).reg).loop0 = 1
      · have hlp := ((hA a (Or.inr ha3)).2 hl).2
        rw [hlp] at hbk
        have hac := hinj a c (Or.inr (Or.inl ha3)) (Or.inr (Or.inl hc)) hbk
        rw [hac] at hla hla2
        have e3 : a2 = c := R.hlab (by omega)
        rw [e3] at hOa2
        exact TC.wk_not_oc3 R hH c hc hOa2
      · have e : TC.fPort (decode (R.lt T a).reg) = 0 := by simp [TC.fPort, hl]
        rw [e, hbk] at hha2'
        have e3 := hinj a2 c (hOcT a2 hOa2) (Or.inr (Or.inl hc)) hha2'
        rw [e3] at hOa2
        exact TC.wk_not_oc3 R hH c hc hOa2
    have hpa := hpc a ha3 hfa
    rw [hha'] at hpa
    have hz : TC.wkO R T H (TC.mvP R.G (TC.mvP R.G (H c) (TC.fPort (decode (R.lt T c).reg)))
        (TC.fPort (decode (R.lt T a).reg))) = some (R.lab a2) := by
      rw [← hha', ← hha2']; exact TC.wk_O_eq R T H hinj a2 hOa2
    obtain ⟨r3, rL, rQA, rQM⟩ := TC.wk_sw2 R.G.degree (fun y => sh_revOf (R.G.rev y))
      (TC.mvP R.G) (TC.wkO R T H) (H c) _ _ _ hx (hpc c hc hfc) hy hlc hpa hz
    generalize TC.wkPW R.G.degree (fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G) (TC.wkO R T H) 14
      (H c) ({ stage := 2, wph := 1, slen := 1 } : Reg) = W at r3 rL rQA rQM ⊢
    rw [ite_eq_right (show ¬ W.rk = 1 by omega), ite_eq_right (show ¬ W.rk = 2 by omega), ite_eq_left r3, rL, rQA,
      rQM]
    cases hf1 : findRec ((TC.allMs R T).filter (fun h => h.role == 3)) (R.lab a2)
        ((fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G (H c) (TC.fPort (decode (R.lt T c).reg)))
          (TC.fPort (decode (R.lt T a).reg))) with
    | none =>
      exact absurd hf1 (TC.wk_find_ne R T a ha3 _ _ hla2.symm (by rw [hapa, hha']))
    | some l1 =>
      obtain ⟨j1, hj13, hj1l, hj1f, hj1q⟩ := TC.wk_find_some R T _ _ l1 hf1
      obtain ⟨hfp1, hap1, b1, -, hlb1, hhb1⟩ := (hA j1 (Or.inr hj13)).1 (by omega)
      have eb : b1 = a2 := R.hlab (by omega)
      rw [eb] at hhb1
      have hj1 : H j1 = H a := TC.wk_mvP_rev R.G _ _ _ _ hfp1 hfpa (hhb1.symm.trans hha2o)
        (hap1.symm.trans (hj1q.trans (by rw [← hha'])))
      have hj1a := hinj j1 a (Or.inr (Or.inl hj13)) (Or.inr (Or.inl ha3)) hj1
      rw [hj1a] at hj1l
      simp only [Option.bind_some]
      exact TC.wk_find_ne R T c hc _ _ (by rw [← hj1l]; exact hla.symm) hap

theorem TC.wk_occ_res {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {T : ℕ}
    {H : Fin k → Fin n}
    (hinj : ∀ a b, TC.TreeAg R T a → TC.TreeAg R T b → H a = H b → a = b)
    (b : Fin k) (hb : TC.wkOc R T b) :
    resolve (TC.allMs R T) ⟨0, 2,
      TC.swalk R T H 14 (H b) ({ stage := 2, wph := 1, slen := 1 } : Reg)⟩ ≠ none := by
  rw [TC.wk_bridge, TC.wk_res]
  obtain ⟨r1, -⟩ := TC.wk_sw0 R.G.degree (fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G)
    (TC.wkO R T H) (H b) _ (TC.wk_O_eq R T H hinj b hb)
  rw [ite_eq_left r1]
  simp

/-- **`(W)` from the round's facts** (static): anchors, homes and short helper chains make every
static walk sound. -/
theorem TC.wk_concl {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {T : ℕ}
    {H : Fin k → Fin n} (hA : TC.AnchorsOk R T H) (hH : TC.HomesOk R T H)
    (hdep : ∀ c, (R.lt T c).mem.data.val = 3 → TC.wkDep R T c) :
    ∀ x : Fin n, TC.PConcl R T H
      (TC.swalk R T H 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)) x := by
  intro x
  refine ⟨fun hn => ⟨fun hv => ?_, fun j hj hjx => ?_⟩, fun l hl => TC.wk_some R hA x l hl⟩
  · obtain ⟨c, hc, hcx⟩ := hH.2.2.1 x hv
    subst hcx
    rcases hc with h1 | h3
    · exact TC.wk_occ_res R hH.1 c (Or.inl h1) hn
    · exact TC.wk_found R hA hH c h3 (hdep c h3) hn
  · subst hjx
    exact TC.wk_occ_res R hH.1 j (Or.inr hj) hn


/-! ### Short helper chains at round `t` and at round `t + 1` -/

/-- **Short helper chains at `t`** from `(W)` at `t`: the walk from the visited home of a helper
resolves, and the records it matched are the helper's anchor chain. -/
theorem TC.wk_dep0 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : (R.lt t c).mem.data.val = 3) : TC.wkDep R t c := by
  have hv := h.homes.2.1 c (Or.inr hc)
  have hW := h.swk.1 (home c)
  have hne : resolve (TC.allMs R t) ⟨0, 2,
      TC.swalk R t home 14 (home c) ({ stage := 2, wph := 1, slen := 1 } : Reg)⟩ ≠ none :=
    fun hn => (hW.1 hn).1 hv
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨a, ha, hla, hha⟩ := hW.2 l hl
  have hTa : TC.TreeAg R t a := by
    rcases ha with (e | e) | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  have hac := h.homes.1 a c hTa (Or.inr (Or.inl hc)) hha
  rw [hac] at hla
  rw [TC.wk_bridge, TC.wk_res] at hl
  have ht := TC.wk_trace R.G.degree (fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G)
    (TC.wkO R t home) (home c)
  dsimp only at ht
  generalize TC.wkPW R.G.degree (fun y => sh_revOf (R.G.rev y)) (TC.mvP R.G) (TC.wkO R t home) 14
    (home c) ({ stage := 2, wph := 1, slen := 1 } : Reg) = W at hl ht
  rcases ht with ⟨h1, hO⟩ | ⟨h2, u, p, -, -, hO, -⟩ | ⟨h3, -, -, -, -, -, u, p, -, -, hO, -⟩ |
    ⟨n1, n2, n3⟩
  · rw [ite_eq_left h1] at hl
    obtain ⟨b, hb, -, hbl⟩ := TC.wk_O_some R t home _ _ hO
    have hbc : b = c := R.hlab (hbl.trans ((Option.some.inj hl).trans hla.symm))
    rw [hbc] at hb
    exact absurd hb (TC.wk_not_oc3 R h.homes c hc)
  · rw [ite_eq_right (show ¬ W.rk = 1 by omega), ite_eq_left h2] at hl
    obtain ⟨j, -, hjl, hjf, -⟩ := TC.wk_find_some R t _ _ l hl
    have hjc : j = c := R.hlab (hjl.trans hla.symm)
    rw [hjc] at hjf
    obtain ⟨b, hb, -, hbl⟩ := TC.wk_O_some R t home _ _ hO
    exact ⟨b, by omega, Or.inl hb⟩
  · rw [ite_eq_right (show ¬ W.rk = 1 by omega), ite_eq_right (show ¬ W.rk = 2 by omega), ite_eq_left h3] at hl
    obtain ⟨l1, hf1, hf2⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨j1, hj13, hj1l, hj1f, -⟩ := TC.wk_find_some R t _ _ l1 hf1
    obtain ⟨j2, -, hj2l, hj2f, -⟩ := TC.wk_find_some R t _ _ l hf2
    have hjc : j2 = c := R.hlab (hj2l.trans hla.symm)
    rw [hjc] at hj2f
    obtain ⟨b, hb, -, hbl⟩ := TC.wk_O_some R t home _ _ hO
    exact ⟨j1, by omega, Or.inr ⟨hj13, b, by omega, hb⟩⟩
  · rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3] at hl
    exact absurd hl (by simp)

/-- A helper at `t + 1` was a helper or a settled agent at `t`. -/
theorem TC.wk_role3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h3 : (R.lt (t + 1) c).mem.data.val = 3) :
    (R.lt t c).mem.data.val = 3 ∨ (R.lt t c).mem.data.val = 1 := by
  obtain ⟨-, hne, -, -⟩ := h.basic
  have := hne c
  have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
  by_cases h2 : (R.lt t c).mem.data.val = 2
  · exact absurd h3 (TC.wk_hs_role2 R h c h2)
  · omega

/-- One step keeps `loop0 ≤ 1`. -/
theorem TC.wk_step_l0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : me.r.loop0 ≤ 1) : (step deg revN me os).reg.loop0 ≤ 1 := by
  unfold step
  split
  · unfold stepInit
    dsimp only
    split_ifs <;> simp
  · rcases TC.an_settled deg revN me os with hf | ⟨g0, -, -, -, -, hf⟩
    · rw [hf.2.2]; exact h
    · rw [hf.2.2]
      rcases TC.an_dfs deg revN me ((os.filter (fun v => isMem v && v.r.mode == 0 &&
          v.r.head == me.lab))) g0.r.gsz with ⟨e, -⟩ | ⟨-, e, -⟩
      · rw [e]; exact h
      · rw [e]
  · rcases TC.an_stepMember deg revN me os with ⟨hf, -⟩ | ⟨-, -, -, -, e, -⟩ |
      ⟨-, -, -, -, -, -, e⟩
    · rw [hf.2.2]; exact h
    · rw [e]; omega
    · rw [e]
      rcases TC.an_dfs deg revN me ((me :: os).filter isMem) me.r.gsz with ⟨e', -⟩ | ⟨-, e', -⟩
      · rw [e']; exact h
      · rw [e']
  · rcases TC.an_stepMember deg revN me os with ⟨hf, -⟩ | ⟨-, -, -, -, e, -⟩ |
      ⟨-, -, -, -, -, -, e⟩
    · rw [hf.2.2]; exact h
    · rw [e]; omega
    · rw [e]
      rcases TC.an_dfs deg revN me ((me :: os).filter isMem) me.r.gsz with ⟨e', -⟩ | ⟨-, e', -⟩
      · rw [e']; exact h
      · rw [e']
  · exact h

/-- Along a run of `rootedRule`, `loop0 ≤ 1`. -/
theorem TC.wk_loop0 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) :
    ∀ s i, (decode (R.lt s i).reg).loop0 ≤ 1 := by
  intro s
  induction s with
  | zero =>
    intro i
    rw [R.hlt0 i]
    simp [rootedInit, decode_encode]
  | succ s ih =>
    intro i
    by_cases ha : i ∈ R.act s
    · have e := R.hact s i ha
      have hreg := sh_rule_reg (deg := R.G.degree (R.pos s i)) (R.G.rev (R.pos s i)) (R.lt s i)
        (coLights (R.pos s) (R.lt s) i)
      rw [e.2, sh_relabel_reg, hreg, decode_encode, (TC.an_fin rfl).2.2]
      exact le_trans (min_le_left _ _) (TC.wk_step_l0 _ _ _ _ (ih i))
    · rw [(R.hidle s i ha).2]; exact ih i

/-- No owner is anchored at itself (`AnchorsOk`, `Loop0Ok`, `loop0 ≤ 1`). -/
theorem TC.wk_noSelf {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {T : ℕ}
    {H : Fin k → Fin n} (hA : TC.AnchorsOk R T H) (hL : TC.Loop0Ok R T H) (o : Fin k)
    (ho : (R.lt T o).mem.data.val = 1 ∨ (R.lt T o).mem.data.val = 3)
    (hf : (decode (R.lt T o).reg).fLab = R.lab o + 2) : False := by
  obtain ⟨hfp, -, a, -, hla, hha⟩ := (hA o ho).1 (by omega)
  have e : a = o := R.hlab (by omega)
  rw [e] at hha
  by_cases hl : (decode (R.lt T o).reg).loop0 = 1
  · have e1 : TC.fPort (decode (R.lt T o).reg) = 1 := by simp [TC.fPort, hl]
    obtain ⟨h0, hlp⟩ := (hA o ho).2 hl
    rw [e1] at hfp hha
    have := TC.wk_inj R.G (H o) 0 1 h0 hfp (hlp.trans hha)
    omega
  · have hl0 : (decode (R.lt T o).reg).loop0 = 0 := by have := TC.wk_loop0 R T o; omega
    have e0 : TC.fPort (decode (R.lt T o).reg) = 0 := by simp [TC.fPort, hl]
    rw [e0] at hfp hha
    have := hL o ho hl0 hfp hha.symm
    omega

/-- **A helper keeps its anchor label** over a round (it holds a record `fLab ≥ 2`). -/
theorem TC.wk_hk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h3 : (R.lt t c).mem.data.val = 3) (_h3' : (R.lt (t + 1) c).mem.data.val = 3)
    (hf : 2 ≤ (decode (R.lt t c).reg).fLab) :
    (decode (R.lt (t + 1) c).reg).fLab = (decode (R.lt t c).reg).fLab := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  by_cases ha : c ∈ R.act t
  swap
  · rw [(R.hidle t c ha).2]
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  have hfin := (TC.an_fin hdec).1
  have hB : (decode (R.lt t c).reg).fLab ≤ k + D + 8 := by
    have := sh_run_selfOk R t c (decode (R.lt t c).reg).fLab (by simp [Reg.toList])
    rw [hkk c] at this; exact this
  suffices hs : out.reg.fLab = (decode (R.lt t c).reg).fLab by
    rw [hfin, hs]; exact min_eq_left hB
  have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 3 from h3]
  have hM := TC.an_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
  rw [hstep] at hM
  have hlabi : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  rcases hM with ⟨hf', -⟩ | ⟨hro, hs, hdk, hdn, -⟩ | ⟨hs4, hm0, hlh, -, hlen, htk, hreg⟩
  · exact hf'.1
  · exfalso
    obtain ⟨-, -, -, -, -, -, e_stage, e_dkind, e_dnew, -⟩ := TC.tk_fin hdec
    have hlabk := R.hlabk c
    have hD1 : TC.DesigF R (t + 1) c := by
      refine ⟨Or.inr (by rw [hrol, hro]; exact h3), ?_, ?_, ?_⟩
      · rw [e_stage, hs]; exact TC.an_me (by omega)
      · rw [e_dkind, hdk]; exact TC.an_me (by omega)
      · rw [e_dnew, hdn, hlabi]; exact TC.an_me (by omega)
    have hTc : TC.TreeAg R t c := Or.inr (Or.inl h3)
    have hDt := ((TC.tree_keep R hroot hinit ht h c hTc).2.2.2.2.2.2.2 hD1).1
    exact h.homes.2.2.2 c hDt (h.homes.2.1 c (Or.inr h3))
  · have hlh' : R.lab c = (decode (R.lt t c).reg).head := by rw [← hlabi]; exact hlh
    have hms : (viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).filter isMem =
        TC.msAt R t c := rfl
    have hgz : (viewOf (R.lt t c)).r.gsz = (decode (R.lt t c).reg).gsz := rfl
    rw [hms, hgz] at hreg hlen
    have hs4' : (decode (R.lt t c).reg).stage = 4 := hs4
    have hm0' : (decode (R.lt t c).reg).mode = 0 := hm0
    have htk' : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t c).reg).dtgt := htk
    have hA := TC.an_ackH R h c h3 hs4' hm0' hlh' hlen htk'
    rw [hreg]
    have hfv : (viewOf (R.lt t c)).r.fLab = (decode (R.lt t c).reg).fLab := rfl
    have hlrn : TC.lrn (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (TC.msAt R t c) =
        ((viewOf (R.lt t c)).r.fLab, (viewOf (R.lt t c)).r.aPort) := by
      unfold TC.lrn
      have hn0 : ((viewOf (R.lt t c)).r.fLab == 0) = false := by
        rw [hfv]; simp only [beq_eq_false_iff_ne]; omega
      rw [hn0]
      rfl
    rcases TC.an_dfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz with
      ⟨-, -, hX⟩ | ⟨hl0, hl1, -, -⟩
    · rcases hX with hAF | hX | ⟨-, hX⟩
      · exact hAF.1
      · rw [hlrn] at hX; exact (Prod.mk.inj hX).1
      · rw [hlrn] at hX
        split_ifs at hX with hcnd
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
          rw [hfv] at hcnd
          omega
        · exact (Prod.mk.inj hX).1
    · exfalso
      obtain ⟨hd0, hlp⟩ := hA.2.1 hl1
      have := h.loopz c (Or.inr h3) hl0 hd0 hlp
      omega

/-- The vacating decision satisfies `vacOK` for the owner's anchor label. -/
theorem TC.wk_vacOK (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hv : (decideDfs deg revN o ms G).vac = true) :
    ∃ b, vacOK (ms.filter (fun h => h.role == 3)) o.lab
      (decideDfs deg revN o ms G).oreg.fLab b = true := by
  revert hv
  unfold decideDfs
  dsimp only
  split
  · simp
  · split
    · split
      · split
        · intro hv
          exact ⟨false, ((Bool.and_eq_true _ _).mp hv).2⟩
        · simp
      · simp
    · intro hv
      exact ⟨_, ((Bool.and_eq_true _ _).mp hv).2⟩

/-- **A vacating owner**: a settled agent at `t` that is a helper at `t + 1` acknowledged a
vacating decision; its new anchor label passes `vacOK` on the list of all helpers of round `t`,
and every member has it as head. -/
theorem TC.wk_vac {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h1 : (R.lt t c).mem.data.val = 1) (h3' : (R.lt (t + 1) c).mem.data.val = 3) :
    ∃ (hl : List View) (b : Bool), vacOK hl (R.lab c) (decode (R.lt (t + 1) c).reg).fLab b = true ∧
      (∀ v ∈ hl, ∃ j, (R.lt t j).mem.data.val = 3 ∧ v = viewOf (R.lt t j)) ∧
      (∀ j, (R.lt t j).mem.data.val = 3 → viewOf (R.lt t j) ∈ hl) ∧
      (∃ g, IsMember R t g) ∧ (∀ j, IsMember R t j → (decode (R.lt t j).reg).head = R.lab c) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have ha : c ∈ R.act t := by
    by_contra ha
    rw [(R.hidle t c ha).2] at h3'
    omega
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  have hstep : stepSettled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 1 from h1]
  have hlabc : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  have hfin := (TC.an_fin hdec).1
  unfold stepSettled at hstep
  dsimp only at hstep
  split at hstep
  · rw [← hstep] at hrol; rw [hrol] at h3'; simp at h3'
  · rename_i g0 hg0
    split_ifs at hstep with hcnd hv
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcnd
      obtain ⟨⟨hlen, htick⟩, hst⟩ := hcnd
      obtain ⟨⟨g, hg⟩, hall⟩ := TC.wk_ackAll R h c h1 g0 hg0 hlen htick hst
      have hAT := TC.an_ackS R h c h1 g0 hg0 hlen htick hst
      obtain ⟨b, hb⟩ := TC.wk_vacOK _ _ _ _ _ hv
      have hF2 : 2 ≤ (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c)) ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
            (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab))
            g0.r.gsz).oreg.fLab := by
        simp only [vacOK, Bool.and_eq_true, decide_eq_true_eq] at hb
        exact hb.1
      obtain ⟨-, -, a, -, hla, -⟩ := hAT.1 hF2
      have hak := R.hlabk a
      rw [← hstep] at hfin
      simp only [withDec, clearScout] at hfin
      rw [min_eq_left (by omega)] at hfin
      refine ⟨_, b, by rw [hfin, ← hlabc]; exact hb, ?_, ?_, ⟨g, hg⟩,
        fun j hj => (hall j hj).2.2.1⟩
      · intro v hv
        obtain ⟨hv1, hv3⟩ := List.mem_filter.mp hv
        obtain ⟨hv2, -⟩ := List.mem_filter.mp hv1
        obtain ⟨a, -, -, rfl⟩ := TC.tk_os_mem R t c v hv2
        exact ⟨a, by simpa [viewOf] using hv3, rfl⟩
      · intro j hj
        obtain ⟨hp, hm, hh, -⟩ := hall j (Or.inr hj)
        have hjc : j ≠ c := by intro e; rw [e] at hj; omega
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨TC.wk_os_mem R t c j hjc hp, ?_⟩,
          by simp [viewOf, hj]⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨⟨(TC.isMem_viewOf _).mpr (Or.inr hj), hm⟩, ?_⟩
        rw [hlabc]; exact hh
    · rw [← hstep] at hrol; rw [hrol] at h3'; simp at h3'
    · rw [← hstep] at hrol; rw [hrol] at h3'; simp at h3'

theorem TC.wk_foldl_ge (g : View → ℕ) : ∀ (l : List View) (init : ℕ),
    init ≤ l.foldl (fun acc h => max acc (g h)) init ∧
      ∀ v ∈ l, g v ≤ l.foldl (fun acc h => max acc (g h)) init
  | [], init => ⟨le_rfl, by simp⟩
  | a :: l, init => by
    obtain ⟨h1, h2⟩ := TC.wk_foldl_ge g l (max init (g a))
    refine ⟨le_trans (le_max_left _ _) h1, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_trans (le_max_right _ _) h1
    · exact h2 v hv

theorem TC.wk_eh (hl : List View) (f ℓ op : ℕ) (v : View) (hv : v ∈ hl)
    (hf : v.r.fLab = ℓ + 2) : min 3 (1 + ehL hl f v.lab v.r.opn) ≤ ehL hl (f + 1) ℓ op := by
  simp only [ehL]
  exact (TC.wk_foldl_ge (fun h => min 3 (1 + ehL hl f h.lab h.r.opn)) _ op).2 v
    (List.mem_filter.mpr ⟨hv, by simp [hf]⟩)

theorem TC.wk_dl1 (hl : List View) (f ℓ : ℕ) (h : ∃ v ∈ hl, v.lab = ℓ) :
    1 ≤ depthL hl (f + 1) ℓ := by
  simp only [depthL]
  cases hfd : hl.find? (fun h => h.lab == ℓ) with
  | none =>
    exfalso
    obtain ⟨v, hv, hvl⟩ := h
    have := List.find?_eq_none.mp hfd v hv
    simp [hvl] at this
  | some w =>
    dsimp only
    split_ifs <;> omega

theorem TC.wk_dl2 (hl : List View) (f ℓ F0 : ℕ) (hex : ∃ v ∈ hl, v.lab = ℓ)
    (huniq : ∀ v ∈ hl, v.lab = ℓ → v.r.fLab = F0) (hF : 2 ≤ F0)
    (h2 : ∃ v ∈ hl, v.lab = F0 - 2) : 2 ≤ depthL hl (f + 2) ℓ := by
  rw [depthL]
  cases hfd : hl.find? (fun h => h.lab == ℓ) with
  | none =>
    exfalso
    obtain ⟨v, hv, hvl⟩ := hex
    have := List.find?_eq_none.mp hfd v hv
    simp [hvl] at this
  | some w =>
    have hw := List.mem_of_find?_eq_some hfd
    have hwl := List.find?_some hfd
    have hwf := huniq w hw (by simpa using hwl)
    have := TC.wk_dl1 hl f (F0 - 2) h2
    simp only [hwf, ite_eq_left hF]
    omega

/-- Every helper at `t + 1` holds an anchor record. -/
theorem TC.wk_fl2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h3' : (R.lt (t + 1) c).mem.data.val = 3) : 2 ≤ (decode (R.lt (t + 1) c).reg).fLab := by
  rcases TC.wk_role3 R h c h3' with h3 | h1
  · obtain ⟨a, hla, -⟩ := TC.wk_dep0 R h c h3
    rw [TC.wk_hk R hroot hinit ht h c h3 h3' (by omega)]
    omega
  · obtain ⟨hl, b, hv, -⟩ := TC.wk_vac R h c h1 h3'
    simp only [vacOK, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1

/-- **No chain of three helpers at `t + 1`**: from short chains at `t` and the vacating rule. -/
theorem TC.wk_nochain {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c a a2 : Fin k)
    (hc : (R.lt (t + 1) c).mem.data.val = 3) (ha : (R.lt (t + 1) a).mem.data.val = 3)
    (ha2 : (R.lt (t + 1) a2).mem.data.val = 3)
    (hca : (decode (R.lt (t + 1) c).reg).fLab = R.lab a + 2)
    (haa : (decode (R.lt (t + 1) a).reg).fLab = R.lab a2 + 2) : False := by
  have hA' := TC.anchors_succ R hroot hinit ht h
  have hL' := TC.loop0_succ R hroot hinit ht h
  have cls : ∀ x, (R.lt (t + 1) x).mem.data.val = 3 →
      ((R.lt t x).mem.data.val = 3 ∧
        (decode (R.lt (t + 1) x).reg).fLab = (decode (R.lt t x).reg).fLab) ∨
      (R.lt t x).mem.data.val = 1 := by
    intro x hx
    rcases TC.wk_role3 R h x hx with h3 | h1
    · obtain ⟨b, hlb, -⟩ := TC.wk_dep0 R h x h3
      exact Or.inl ⟨h3, TC.wk_hk R hroot hinit ht h x h3 hx (by omega)⟩
    · exact Or.inr h1
  have uniq : ∀ x y, (R.lt t x).mem.data.val = 1 → (R.lt (t + 1) x).mem.data.val = 3 →
      (R.lt t y).mem.data.val = 1 → (R.lt (t + 1) y).mem.data.val = 3 → x = y := by
    intro x y hx hx' hy hy'
    obtain ⟨-, -, -, -, -, ⟨g, hg⟩, hhx⟩ := TC.wk_vac R h x hx hx'
    obtain ⟨-, -, -, -, -, -, hhy⟩ := TC.wk_vac R h y hy hy'
    exact R.hlab ((hhx g hg).symm.trans (hhy g hg))
  have vl : ∀ j, (viewOf (R.lt t j)).lab = R.lab j := fun j => by
    simp [viewOf, ARun.label_eq R t j]
  have vf : ∀ j, (viewOf (R.lt t j)).r.fLab = (decode (R.lt t j).reg).fLab := fun _ => rfl
  have self : ∀ o, (R.lt (t + 1) o).mem.data.val = 3 →
      (decode (R.lt (t + 1) o).reg).fLab = R.lab o + 2 → False :=
    fun o ho hf => TC.wk_noSelf R hA' hL' o (Or.inr ho) hf
  rcases cls c hc with ⟨c3, ec⟩ | c1 <;> rcases cls a ha with ⟨a3, ea⟩ | a1 <;>
    rcases cls a2 ha2 with ⟨a23, ea2⟩ | a21
  · -- no vacating owner: a chain at `t`
    rw [ec] at hca
    rw [ea] at haa
    obtain ⟨b, hlb, hb⟩ := TC.wk_dep0 R h c c3
    have hba : b = a := R.hlab (by omega)
    rw [hba] at hb
    rcases hb with hOc | ⟨-, b2, hlb2, hOb2⟩
    · exact TC.wk_not_oc3 R h.homes a a3 hOc
    · have e2 : b2 = a2 := R.hlab (by omega)
      rw [e2] at hOb2
      exact TC.wk_not_oc3 R h.homes a2 a23 hOb2
  · -- `a2` vacates: `ehL ≥ 2`
    rw [ec] at hca
    rw [ea] at haa
    obtain ⟨hl, bb, hv, -, H2, -⟩ := TC.wk_vac R h a2 a21 ha2
    simp only [vacOK, Bool.and_eq_true, decide_eq_true_eq] at hv
    have e1 : _ ≤ ehL hl 3 _ _ := TC.wk_eh hl 2 (R.lab a2) (b2n bb) _ (H2 a a3) (by rw [vf]; exact haa)
    have e2 : _ ≤ ehL hl 2 _ _ := TC.wk_eh hl 1 (viewOf (R.lt t a)).lab (viewOf (R.lt t a)).r.opn _ (H2 c c3)
      (by rw [vf, vl]; exact hca)
    omega
  · -- `a` vacates: `ehL ≥ 1` and `depthL ≥ 1`
    rw [ec] at hca
    obtain ⟨hl, bb, hv, -, H2, -⟩ := TC.wk_vac R h a a1 ha
    simp only [vacOK, Bool.and_eq_true, decide_eq_true_eq] at hv
    have e1 : _ ≤ ehL hl 3 _ _ := TC.wk_eh hl 2 (R.lab a) (b2n bb) _ (H2 c c3) (by rw [vf]; exact hca)
    have e2 : 1 ≤ depthL hl 3 _ := TC.wk_dl1 hl 2 ((decode (R.lt (t + 1) a).reg).fLab - 2)
      ⟨_, H2 a2 a23, by rw [vl]; omega⟩
    omega
  · -- `a` and `a2` vacate: `a = a2` anchored at itself
    have e := uniq a a2 a1 ha a21 ha2
    rw [← e] at haa
    exact self a ha haa
  · -- `c` vacates: `depthL ≥ 2`
    rw [ea] at haa
    obtain ⟨hl, bb, hv, H1, H2, -⟩ := TC.wk_vac R h c c1 hc
    simp only [vacOK, Bool.and_eq_true, decide_eq_true_eq] at hv
    have e1 : 2 ≤ depthL hl 3 _ := TC.wk_dl2 hl 1 (R.lab a) (decode (R.lt t a).reg).fLab
      ⟨_, H2 a a3, vl a⟩
      (fun v hv hvl => by
        obtain ⟨j, -, rfl⟩ := H1 v hv
        rw [vl] at hvl
        rw [R.hlab hvl]
        exact vf a)
      (by omega) ⟨_, H2 a2 a23, by rw [vl]; omega⟩
    rw [hca] at hv
    simp only [Nat.add_sub_cancel] at hv
    omega
  · -- `c = a2` vacates
    have e := uniq c a2 c1 hc a21 ha2
    rw [ea] at haa
    rw [← e] at haa
    obtain ⟨hl, bb, hv, -, H2, -⟩ := TC.wk_vac R h c c1 hc
    simp only [vacOK, Bool.and_eq_true, decide_eq_true_eq] at hv
    have e1 : _ ≤ ehL hl 3 _ _ := TC.wk_eh hl 2 (R.lab c) (b2n bb) _ (H2 a a3) (by rw [vf]; exact haa)
    have e2 : 1 ≤ depthL hl 3 _ := TC.wk_dl1 hl 2 ((decode (R.lt (t + 1) c).reg).fLab - 2)
      ⟨_, H2 a a3, by rw [vl]; omega⟩
    omega
  · -- `c` and `a` vacate
    have e := uniq c a c1 hc a1 ha
    rw [← e] at hca
    exact self c hc hca
  · have e := uniq c a c1 hc a1 ha
    rw [← e] at hca
    exact self c hc hca

/-- **Short helper chains at `t + 1`**. -/
theorem TC.wk_dep1 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : (R.lt (t + 1) c).mem.data.val = 3) : TC.wkDep R (t + 1) c := by
  have hA' := TC.anchors_succ R hroot hinit ht h
  obtain ⟨-, -, a, haT, hla, -⟩ := (hA' c (Or.inr hc)).1 (TC.wk_fl2 R hroot hinit ht h c hc)
  by_cases hOa : TC.wkOc R (t + 1) a
  · exact ⟨a, hla, Or.inl hOa⟩
  have ha3 : (R.lt (t + 1) a).mem.data.val = 3 := by
    rcases haT with e | e | e
    · exact absurd (Or.inl e) hOa
    · exact e
    · exact absurd (Or.inr e) hOa
  obtain ⟨-, -, a2, ha2T, hla2, -⟩ := (hA' a (Or.inr ha3)).1 (TC.wk_fl2 R hroot hinit ht h a ha3)
  by_cases hOa2 : TC.wkOc R (t + 1) a2
  · exact ⟨a, hla, Or.inr ⟨ha3, a2, hla2, hOa2⟩⟩
  have ha23 : (R.lt (t + 1) a2).mem.data.val = 3 := by
    rcases ha2T with e | e | e
    · exact absurd (Or.inl e) hOa2
    · exact e
    · exact absurd (Or.inr e) hOa2
  exact (TC.wk_nochain R hroot hinit ht h c a a2 hc ha3 ha23 hla.symm hla2.symm).elim

/-- **Part (W) of `WalkOk` after one round**: from the certificate at round `t` (after the start
phase), the static walk from every node `x` is sound for `x` at round `t + 1` with the updated homes
`TC.nextHome`. -/
theorem TC.walk_succ_W {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    ∀ x : Fin n, TC.PConcl R (t + 1) (TC.nextHome R (t + 1) home)
      (TC.swalk R (t + 1) (TC.nextHome R (t + 1) home) 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg))
      x :=
  TC.wk_concl R (TC.anchors_succ R hroot hinit ht h) (TC.wk_homes_succ R hroot hinit ht h)
    (fun c hc => TC.wk_dep1 R hroot hinit ht h c hc)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
