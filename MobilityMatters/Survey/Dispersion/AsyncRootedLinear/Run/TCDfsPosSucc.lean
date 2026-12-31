module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCSyncSucc

@[expose] public section

/-!
# Runs of `rootedRule`: `DfsPosOk` after one round (#3745 piece)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`. Piece of hub task 3745 (`Run/TCGroupSucc.lean`,
part of the round preservation `TC.cert_succ` of the 32-clause certificate `TC.Cert`,
`Run/TraversalCertificateDefs.lean`, fifth extension ruling of 15 Dec 05:45 on #3722).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `DfsPosOk` holds at round `t + 1` | `TC.dfsPos_succ_core` | STATED (this subtask; used by `TC.dfsPos_succ` in `Run/TCGroupSucc.lean`) |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A member in stage `DEC` at `t + 1` stood at the same node at `t`. -/
theorem TC.dp_stay {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : IsMember R (t + 1) x) (hx4 : (decode (R.lt (t + 1) x).reg).stage = 4) :
    R.pos (t + 1) x = R.pos t x := by
  have hx' : (R.lt (t + 1) x).mem.data.val = 2 ∨ (R.lt (t + 1) x).mem.data.val = 3 := hx
  rcases TC.st_orig4 R h x hx hx4 with ⟨h1, -⟩ | ⟨hxm, hx4t, -⟩ | ⟨hxm, hx0, hx3⟩ |
      ⟨hxm, hxm0, hxs0⟩
  · exact (TC.st_srun R h x h1).1
  · rcases TC.rj_mem h x hxm with ⟨-, -, hp⟩ | h1' | ⟨hm0, -⟩ |
        ⟨-, -, -, -, -, -, hs0', -⟩ | ⟨-, hs0, -⟩
    · exact hp
    · omega
    · rcases TC.st_run R h x hxm hm0 (Or.inr hx4t) with ⟨-, -, -, hr⟩ | ⟨-, hp, -⟩
      · omega
      · exact hp
    · omega
    · omega
  · rcases TC.st_run R h x hxm hx0 (Or.inl hx3) with ⟨h4, -⟩ | ⟨-, hp, -⟩
    · omega
    · exact hp
  · rcases TC.rj_mem h x hxm with ⟨-, -, hp⟩ | h1' | ⟨hm0, -⟩ |
        ⟨hs4, -⟩ | ⟨-, -, -, hp, -⟩
    · exact hp
    · omega
    · exact absurd hm0 hxm0
    · omega
    · exact hp

open Classical in
/-- A vacating owner `a`: every member at `t` stands at `a`'s node. -/
theorem TC.dp_vall {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ha1 : (R.lt t a).mem.data.val = 1) (ha3 : (R.lt (t + 1) a).mem.data.val = 3) :
    (∃ g, IsMember R t g) ∧ ∀ b, IsMember R t b → R.pos t b = R.pos t a := by
  obtain ⟨g, hg, hgp, hg0, hgh, hg4, htk, S, hS, hSm⟩ := TC.st_vrun R h a ha1 ha3
  have hnA : ¬ TC.Acked R t g := fun hA' => htk (hA' a hgp.symm hgh.symm (Or.inl ha1))
  have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t g).reg).gsz := by
    rcases (h.deck g hg hg4).1 hg0 with hk | hk | hk | hk
    rotate_left 3
    · exact h.grp.2 g hg hg4 hg0 hk hnA
    all_goals exact (h.count g ⟨hg, hg4, hg0, by omega⟩).2 hnA
  refine ⟨⟨g, hg⟩, fun b hb => ?_⟩
  have hbS := TC.st_sub_all R t S (fun c hc => (hSm c hc).1) (by omega) b hb
  exact (hSm b hbS).2.2

open Classical in
/-- No fresh Retrace decision beside a DFS record: a Retrace member in stage `0` that decides in
round `t` would stand at the target of the (acknowledged, kind-`2`) record with a settled agent
there; the designee's home is that target (`HomesOk`), and otherwise the members at the target are
too few (`DecCountOk`). -/
theorem TC.dp_noRet {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hdr : TC.DfsRec R t i) (b : Fin k) (hb : IsMember R t b)
    (hbm : (decode (R.lt t b).reg).mode ≠ 0) (hbs : (decode (R.lt t b).reg).stage = 0)
    (hb' : IsMember R (t + 1) b) (hb4 : (decode (R.lt (t + 1) b).reg).stage = 4) : False := by
  obtain ⟨him, hi4, hi0, hik⟩ := hdr
  have hb'' : (R.lt (t + 1) b).mem.data.val = 2 ∨ (R.lt (t + 1) b).mem.data.val = 3 := hb'
  obtain ⟨o, ho1, hpo, hcnt⟩ : ∃ o, (R.lt t o).mem.data.val = 1 ∧ R.pos t o = R.pos t b ∧
      (Finset.univ.filter (fun j => R.pos t j = R.pos t b ∧
        (isMem (viewOf (R.lt t j)) && [0, 4].contains (viewOf (R.lt t j)).r.stage) = true)).card =
        (decode (R.lt t b).reg).gsz := by
    rcases TC.rj_mem h b hb with ⟨he, -, -⟩ | h1' | ⟨hm0, -⟩ | ⟨hs4, -⟩ |
        ⟨-, -, -, -, o, ho1, hpo, hcnt, -⟩
    · rw [he] at hb4; omega
    · omega
    · exact absurd hm0 hbm
    · omega
    · exact ⟨o, ho1, hpo, hcnt⟩
  rcases h.group.2.2.1 i b him hb hi4 (by omega) (by omega) with ⟨-, hmd, -, -⟩ |
      ⟨-, hgz, hmd, -, -⟩
  · omega
  obtain ⟨-, -, hdm2⟩ := h.shape.2.2.2.2.1 i him hi4 hi0
  have hk2 : (decode (R.lt t i).reg).dkind = 2 := by
    by_contra hne; have := hdm2 hne; omega
  have hA : TC.Acked R t i := fun o' _ hlo _ =>
    h.sync.2 i o' him hi4 hi0 hik ⟨b, hb, by omega, by omega⟩ hlo
  have hpb : R.pos t b = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport := by
    have := ((h.dpos i ⟨him, hi4, hi0, hik⟩).2 hA b hb (by omega)).1
    rw [ite_eq_right (by omega)] at this
    exact this
  have hTg := h.tgt i him hi4 (Or.inl hk2)
  by_cases hdn : (decode (R.lt t i).reg).dnew = R.lab i + 1
  · have hP : TC.Pending R t i := ⟨him, hi4, hdn, Or.inl hk2⟩
    have hhi := h.tree.2.1 i hP
    have hho := h.tree.1 o ho1
    have e : o = i := h.homes.1 o i (Or.inl ho1) (Or.inr (Or.inr ⟨him, hi4, hk2, hdn⟩))
      (by rw [← hho, hhi, hpo, hpb])
    rw [e] at ho1
    unfold IsMember at him
    omega
  · have memS := TC.rj_memS R t b
    have hsub : Finset.univ.filter (fun j => R.pos t j = R.pos t b ∧
        (isMem (viewOf (R.lt t j)) && [0, 4].contains (viewOf (R.lt t j)).r.stage) = true) ⊆
        Finset.univ.filter (fun j => IsMember R t j ∧ (decode (R.lt t j).reg).stage ≠ 4) := by
      intro c hc
      obtain ⟨hpc, hcm, -⟩ := (memS c).mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm, fun hc4 => ?_⟩
      have := (h.dpos i ⟨him, hi4, hi0, hik⟩).1 c hcm hc4
      exact hTg (hpb.symm.trans (hpc.symm.trans this))
    have hle := Finset.card_le_card hsub
    have hsum := (h.count i ⟨him, hi4, hi0, hik⟩).1 hA
    have hiA : i ∈ Finset.univ.filter (fun j => IsMember R t j ∧
        (decode (R.lt t j).reg).stage = 4 ∧ (decode (R.lt t j).reg).dnew ≠ R.lab j + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨him, hi4, hdn⟩
    have := Finset.card_pos.mpr ⟨i, hiA⟩
    omega

/-- The step `execute` of a member in stage `DEC` that stays a member and leaves stage `DEC`. -/
theorem TC.dp_ex (me : View) (hs : me.r.stage = 4) (hr : (execute me).role ≠ 1)
    (hst : (execute me).reg.stage ≠ 4) :
    (me.r.dkind = 1 ∧ (execute me).move = none ∧ (execute me).reg.head = me.r.head) ∨
    (me.r.dkind ≠ 1 ∧ (execute me).move = some me.r.dport ∧
      (execute me).reg.head = me.r.dhead) := by
  unfold execute at hr hst ⊢
  dsimp only at hr hst ⊢
  split_ifs at hr hst ⊢ with h1 h6 hd
  · left; exact ⟨by simpa using h1, rfl, rfl⟩
  · exact absurd hs hst
  · exact absurd rfl hr
  · right; exact ⟨by simpa using h1, rfl, rfl⟩

/-- A DFS-mode member in stage `DEC` that leaves stage `DEC` in round `t` and stays a member
executed its record: it moves to the target (stays for kind `1`) and takes the new head. -/
theorem TC.dp_exec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (j : Fin k)
    (hjm : IsMember R t j) (hjD : (decode (R.lt t j).reg).stage = 4)
    (hj0 : (decode (R.lt t j).reg).mode = 0)
    (hj : IsMember R (t + 1) j) (hj4 : (decode (R.lt (t + 1) j).reg).stage ≠ 4) :
    R.pos (t + 1) j = (if (decode (R.lt t j).reg).dkind = 1 then R.pos t j
        else TC.mvP R.G (R.pos t j) (decode (R.lt t j).reg).dport) ∧
      (decode (R.lt (t + 1) j).reg).head = (if (decode (R.lt t j).reg).dkind = 1 then
        (decode (R.lt t j).reg).head else (decode (R.lt t j).reg).dhead) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hsc : ∀ x ∈ (decode (R.lt t j).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t j
    rw [hkk j] at this
    exact this
  have bhd : (decode (R.lt t j).reg).head ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have bdh : (decode (R.lt t j).reg).dhead ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  by_cases hact : j ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t j hact
    rw [hl] at hj4; exact absurd hjD hj4
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t j hact (hkk j) (hne j)
  have hstep : stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
      (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out := by
    rw [← hout]
    rcases hjm with h' | h'
    · simp only [step, show (viewOf (R.lt t j)).role = 2 from h']
    · simp only [step, show (viewOf (R.lt t j)).role = 3 from h']
  obtain ⟨-, -, -, ehd, est, -⟩ := TC.st_fin3 hdec
  have hj1' : (R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3 := hj
  rcases TC.st_ex4 (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
      (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j))
      (by simp [viewOf, hjD]) (by simp [viewOf, hj0]) with hx | hx
  swap
  · exfalso; rw [hstep] at hx; apply hj4; rw [est, hx]; omega
  rw [hstep] at hx
  have ev : (viewOf (R.lt t j)).r = decode (R.lt t j).reg := by simp [viewOf]
  have hr1 : (execute (viewOf (R.lt t j))).role ≠ 1 := by
    rw [← hx]; intro e; rw [hrol, e] at hj1'; omega
  have hs4 : (execute (viewOf (R.lt t j))).reg.stage ≠ 4 := by
    rw [← hx]; intro e; apply hj4; rw [est, e]; omega
  rcases TC.dp_ex (viewOf (R.lt t j)) (by simp [viewOf, hjD]) hr1 hs4 with
      ⟨k1, hmv, hh⟩ | ⟨k1, hmv, hh⟩
  · rw [ev] at k1 hh
    rw [ite_eq_left k1, ite_eq_left k1, hpos, hx, hmv, ehd, hx, hh]
    exact ⟨rfl, by omega⟩
  · rw [ev] at k1 hh hmv
    rw [ite_eq_right k1, ite_eq_right k1, hpos, hx, hmv, ehd, hx, hh]
    exact ⟨rfl, by omega⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- A kept DFS record acknowledged at `t + 1`, with a member outside `DEC` at `t + 1`, was already
acknowledged at `t` (the argument of `TC.dsync_succ`). -/
theorem TC.dp_ackT {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (him : IsMember R t i) (hi4 : (decode (R.lt t i).reg).stage = 4)
    (hi0 : (decode (R.lt t i).reg).mode = 0)
    (hik : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3)
    (et : (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt)
    (hA : TC.Acked R (t + 1) i)
    (noAll : (∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 ∧
      (decode (R.lt t b).reg).mode = 0 ∧
      ((decode (R.lt t b).reg).dkind ≠ 6 → ¬ TC.Acked R t b)) → False) :
    TC.Acked R t i := by
  have hdr : TC.DfsRec R t i := ⟨him, hi4, hi0, hik⟩
  by_contra hAt
  rcases TC.st_run R h i him hi0 (Or.inr hi4) with ⟨-, -, hA', -⟩ |
    ⟨-, hip, -, hihd, -, -, -, -⟩
  · exact hAt hA'
  have h34 : ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 3 ∨
      (decode (R.lt t b).reg).stage = 4 := by
    intro b hb
    by_contra hc
    push Not at hc
    apply hAt
    intro o _ hlo _
    exact h.sync.2 i o him hi4 hi0 hik ⟨b, hb, hc.1, hc.2⟩ hlo
  have hAt0 := hAt
  unfold TC.Acked at hAt
  push Not at hAt
  obtain ⟨o, hpo, hlo, hro, hto⟩ := hAt
  have hk6' : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3 ∨ (decode (R.lt t i).reg).dkind = 6 := by omega
  have hS : ∃ g, IsMember R t g ∧ (decode (R.lt t g).reg).stage = 4 ∧ ∃ S : Finset (Fin k),
      S.card = (decode (R.lt t g).reg).gsz ∧
      ∀ b ∈ S, IsMember R t b ∧ (decode (R.lt t b).reg).stage = 4 := by
    rcases hro with ho1 | hom
    · obtain ⟨hp, hr, htk, -⟩ := TC.st_srun R h o ho1
      rcases htk with htk | hS
      · exfalso; apply hto
        have := hA o (by rw [hp, hip]; exact hpo) (by rw [hihd]; exact hlo)
          (by rcases hr with e | e
              · exact Or.inl e
              · right; right; exact e)
        rw [← htk, this, et]
      · exact hS
    · obtain ⟨ho0, hoh⟩ := h.grp.1 i o him hi4 hi0 hk6' hAt0 hom hpo
      have hagO : (decode (R.lt t o).reg).stage = 4 →
          (decode (R.lt t o).reg).dtgt = (decode (R.lt t i).reg).dtgt := by
        intro ho4
        have hag := h.sync.1 o i hom ho4 him hi4
        simp only [decRec, List.cons.injEq, and_true] at hag
        exact hag.2.2.2.1
      rcases TC.st_run R h o hom ho0 (h34 o hom) with ⟨ho4, -, hAo, -⟩ |
        ⟨hro', hpo', -, -, hst', hs3, hs4, hfr⟩
      · exfalso
        have := hAo o rfl (by rw [hoh]; exact hlo) (Or.inr hom)
        exact hto (this.trans (hagO ho4))
      · have back : (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick →
            False := by
          intro htk
          apply hto
          have := hA o (by rw [hpo', hip]; exact hpo) (by rw [hihd]; exact hlo)
            (Or.inr (by unfold IsMember; rw [hro']; exact hom))
          rw [← htk, this, et]
        rcases h34 o hom with ho3 | ho4
        · rcases hst' with h3' | h4'
          · exact absurd (hs3 h3').2 back
          · obtain ⟨-, -, -, -, -, -, htk⟩ := hfr ho3 h4'
            rcases htk with htk | h0l | h2
            · exact absurd htk back
            · exfalso
              have := (h.root o h0l).1
              rcases hom with e | e <;> omega
            · exfalso
              have := h.mode.2.1 i him hi0 (by omega) o hlo
              omega
        · obtain ⟨-, -, -, htk⟩ := hs4 ho4
          rcases htk with htk | ⟨-, S, hS, hSm⟩
          · exact absurd htk back
          · exact ⟨o, hom, ho4, S, hS, hSm⟩
  obtain ⟨g, hg, hg4, S, hS, hSm⟩ := hS
  have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t g).reg).gsz := by
    rw [(h.count i hdr).2 hAt0]
    exact ((h.group.2.1 g i hg him hg4 hi4).1).symm
  apply noAll
  intro b hb
  have hbS := TC.st_sub_all R t S (fun c hc => (hSm c hc).1) (by omega) b hb
  have hb4 := (hSm b hbS).2
  obtain ⟨-, hbm, hbh, -⟩ := h.group.2.1 b i hb him hb4 hi4
  have hag := h.sync.1 b i hb hb4 him hi4
  simp only [decRec, List.cons.injEq, and_true] at hag
  have hbp := (h.dpos i hdr).1 b hb hb4
  refine ⟨hb4, hbm.trans hi0, fun _ hAb => hto ?_⟩
  have := hAb o (by rw [hbp]; exact hpo) (by rw [hbh]; exact hlo) hro
  exact this.trans hag.2.2.2.1

set_option maxHeartbeats 1000000 in
open Classical in
/-- A member that executed an acknowledged DFS record before round `t` (stage `0`) and is outside
`DEC` at `t + 1` kept its register and its node (the argument of `TC.dsync_succ`). -/
theorem TC.dp_keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hdr : TC.DfsRec R t i) (hAt : TC.Acked R t i) (j : Fin k) (hjm : IsMember R t j)
    (hjD : (decode (R.lt t j).reg).stage ≠ 4) (hj4 : (decode (R.lt (t + 1) j).reg).stage ≠ 4) :
    decode (R.lt (t + 1) j).reg = decode (R.lt t j).reg ∧ R.pos (t + 1) j = R.pos t j := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  obtain ⟨him, hi4, hi0, hik⟩ := hdr
  have hsc : ∀ x ∈ (decode (R.lt t j).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t j
    rw [hkk j] at this
    exact this
  have ev : (viewOf (R.lt t j)).r = decode (R.lt t j).reg := by simp [viewOf]
  obtain ⟨hj0s, -, -, hjH, -⟩ := h.dsync.2 i ⟨him, hi4, hi0, hik⟩ hAt j hjm hjD
  by_cases hact : j ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t j hact
    rw [hl]; exact ⟨rfl, hp⟩
  obtain ⟨out, hout, hdec, -, hpos⟩ := TC.tk_bridge R t j hact (hkk j) (hne j)
  have hstep : stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
      (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out := by
    rw [← hout]
    rcases hjm with h' | h'
    · simp only [step, show (viewOf (R.lt t j)).role = 2 from h']
    · simp only [step, show (viewOf (R.lt t j)).role = 3 from h']
  obtain ⟨-, -, -, -, est, -⟩ := TC.st_fin3 hdec
  rcases TC.st_st0 (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
      (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) (by simp [viewOf, hj0s])
    with hx | hx | ⟨hm0, w, hw, hwl, -, hcnt⟩
  · refine ⟨?_, ?_⟩
    · rw [hdec, ← hstep, hx]
      exact TC.tk_fin_self (hkk j) hsc
    · rw [hpos, ← hstep, hx]
      rfl
  · exfalso; rw [hstep] at hx; apply hj4; rw [est, hx]; omega
  exfalso
  rw [ev] at hcnt hm0 hwl
  rw [TC.st_filter2, TC.st_cnt_ms R t j _ (by
      simp only [Bool.and_eq_true]
      exact ⟨(TC.isMem_viewOf _).mpr hjm, by simp [viewOf, hj0s]⟩)] at hcnt
  have hsub : (Finset.univ.filter (fun b => R.pos t b = R.pos t j ∧
      (isMem (viewOf (R.lt t b)) && [0, 1].contains (viewOf (R.lt t b)).r.stage) = true)) ⊆
      Finset.univ.filter (fun b => IsMember R t b ∧ (decode (R.lt t b).reg).stage ≠ 4) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hb ⊢
    refine ⟨(TC.isMem_viewOf _).mp hb.2.1, ?_⟩
    have h2 := hb.2.2
    simp [viewOf] at h2
    omega
  have hle := Finset.card_le_card hsub
  have hdr : TC.DfsRec R t i := ⟨him, hi4, hi0, hik⟩
  have hsum := (h.count i hdr).1 hAt
  have hjG := (h.dsync.2 i hdr hAt j hjm hjD).2.1
  by_cases hdn : (decode (R.lt t i).reg).dnew = R.lab i + 1
  swap
  · have hiA : i ∈ Finset.univ.filter (fun j => IsMember R t j ∧
        (decode (R.lt t j).reg).stage = 4 ∧ (decode (R.lt t j).reg).dnew ≠ R.lab j + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨him, hi4, hdn⟩
    have := Finset.card_pos.mpr ⟨i, hiA⟩
    omega
  have hk2 : (decode (R.lt t i).reg).dkind = 2 := by
    rcases h.basic.2.2.1 i him hi4 hdn with e | e | e <;> omega
  obtain ⟨a, hla, hna, hpos'⟩ := h.mode.2.2.1 i him hi0 hi4 (Or.inl hk2)
  have hai : a = i := R.hlab (by have := hna hk2; omega)
  rw [hai] at hla hpos'
  have hhome : home i = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport := by
    rcases hpos' with ⟨-, e⟩ | ⟨-, -, e, -⟩
    · exact e
    · omega
  have hwa : ∃ c, R.pos t c = R.pos t j ∧ w = viewOf (R.lt t c) := by
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨j, rfl, rfl⟩
    · obtain ⟨c, -, hpc, rfl⟩ := TC.tk_os_mem R t j w hw'
      exact ⟨c, hpc, rfl⟩
  obtain ⟨c, hpc, rfl⟩ := hwa
  have hlc : R.lab c = (decode (R.lt t i).reg).dhead := by
    have e1 : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
    rw [← e1, hwl]; exact hjH hm0
  have hci : c = i := R.hlab (hlc.trans hla.symm)
  rw [hci] at hpc
  obtain ⟨hpj, -⟩ := (h.dpos i hdr).2 hAt j hjm hjD
  rw [ite_eq_right (by omega)] at hpj
  have hhi : home i = R.pos t i := by rw [hhome, ← hpj, hpc]
  obtain ⟨o2, hlo2, hto2, hho2⟩ := h.mode.1 i him hi0
  have hbase : TC.baseOf R t i = R.pos t i := by
    unfold TC.baseOf; rw [ite_eq_right (by omega)]
  have hdes : TC.DesigF R t i := ⟨him, hi4, hk2, hdn⟩
  have hoi : o2 = i := h.homes.1 o2 i hto2 (Or.inr (Or.inr hdes)) (by rw [hho2, hbase, hhi])
  rw [hoi] at hlo2
  obtain ⟨hpar, -⟩ := h.recd.1 i hdes
  obtain ⟨a', ha', hda⟩ := h.disc.2 i (Or.inr (Or.inr hdes)) (by omega)
  have : a' = i := R.hlab (by omega)
  rw [this] at hda
  exact lt_irrefl _ hda

/-- **`DfsPosOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1`. Clause 27. -/
theorem TC.dfsPos_succ_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.DfsPosOk R (t + 1) := by
  classical
  intro i hdr'
  obtain ⟨-, hne, -, -⟩ := h.basic
  obtain ⟨him', hi4', hi0', hik'⟩ := hdr'
  have hpi := TC.dp_stay R h i him' hi4'
  have hmemt : ∀ c, IsMember R (t + 1) c → (R.lt t c).mem.data.val ≠ 1 → IsMember R t c := by
    intro c _ h1
    have := hne c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    unfold IsMember; omega
  have set3 : ∀ c, IsMember R (t + 1) c → (R.lt t c).mem.data.val = 1 →
      (R.lt (t + 1) c).mem.data.val = 3 := by
    intro c hc h1
    have hc' : (R.lt (t + 1) c).mem.data.val = 2 ∨ (R.lt (t + 1) c).mem.data.val = 3 := hc
    obtain ⟨-, hr, -, -⟩ := TC.st_srun R h c h1
    omega
  rcases TC.st_orig4 R h i him' hi4' with ⟨hi1, hi3⟩ | ⟨him, hi4, hrec⟩ | ⟨him, hi0, hi3⟩ |
      ⟨him, hm, hs0⟩
  · -- a vacating owner
    obtain ⟨-, hall⟩ := TC.dp_vall R h i hi1 hi3
    refine ⟨fun j hj hj4 => ?_, fun hA j hj hj4 => ?_⟩
    · rw [TC.dp_stay R h j hj hj4, hpi]
      by_cases hj1 : (R.lt t j).mem.data.val = 1
      · obtain ⟨g, hg, hgp, -⟩ := TC.st_vrun R h j hj1 (set3 j hj hj1)
        rw [← hgp]; exact hall g hg
      · exact hall j (hmemt j hj hj1)
    · exfalso
      obtain ⟨g, hg, hgp, hg0, hgh, hg4, htk, S, hS, hSm⟩ := TC.st_vrun R h i hi1 hi3
      have hnA : ¬ TC.Acked R t g := fun hA' => htk (hA' i hgp.symm hgh.symm (Or.inl hi1))
      have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
          (decode (R.lt t g).reg).gsz := by
        rcases (h.deck g hg hg4).1 hg0 with hk | hk | hk | hk
        rotate_left 3
        · exact h.grp.2 g hg hg4 hg0 hk hnA
        all_goals exact (h.count g ⟨hg, hg4, hg0, by omega⟩).2 hnA
      apply hj4
      apply TC.st_alldec R h _ j hj
      intro b hb
      have hbS := TC.st_sub_all R t S (fun c hc => (hSm c hc).1) (by omega) b hb
      obtain ⟨-, hb4, hbp⟩ := hSm b hbS
      obtain ⟨-, hbm, hbh, -⟩ := h.group.2.1 b g hb hg hb4 hg4
      have hag := h.sync.1 b g hb hb4 hg hg4
      simp only [decRec, List.cons.injEq, and_true] at hag
      refine ⟨hb4, hbm.trans hg0, fun _ hAb => htk ?_⟩
      have := hAb i hbp.symm (by rw [hbh, hgh]) (Or.inl hi1)
      exact this.trans hag.2.2.2.1
  · -- a kept record
    simp only [decRec, List.cons.injEq, and_true] at hrec
    obtain ⟨ek, ep, -, et, -, eh, -, -⟩ := hrec
    have hik : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
        (decode (R.lt t i).reg).dkind = 3 := by rw [← ek]; exact hik'
    have hi0 := h.dsync.1 i him hi4 hik
    have hdr : TC.DfsRec R t i := ⟨him, hi4, hi0, hik⟩
    refine ⟨fun j hj hj4 => ?_, fun hA j hj hj4 => ?_⟩
    · rw [TC.dp_stay R h j hj hj4, hpi]
      rcases TC.st_orig4 R h j hj hj4 with ⟨hj1, hj3⟩ | ⟨hjm, hj4t, -⟩ | ⟨hjm, hj0, hj3⟩ |
          ⟨hjm, hjm0, hjs0⟩
      · obtain ⟨g, hg, hgp, -, -, hg4, -⟩ := TC.st_vrun R h j hj1 hj3
        exact hgp.symm.trans ((h.dpos i hdr).1 g hg hg4)
      · exact (h.dpos i hdr).1 j hjm hj4t
      · obtain ⟨hH1, hH3⟩ := TC.st_fresh0 R h j hjm hj0 hj3 hj4
        have hnA := hH3 i him hi4
        unfold TC.Acked at hnA
        push Not at hnA
        obtain ⟨o, hpo, hlo, -, -⟩ := hnA
        rcases TC.st_run R h j hjm hj0 (Or.inl hj3) with ⟨h4, -⟩ |
          ⟨-, -, -, -, -, -, -, hjfr⟩
        · omega
        obtain ⟨a, hpa, hla, -⟩ := hjfr hj3 hj4
        have hao : a = o := R.hlab (by rw [hla, hlo, (hH1 i him).2.2])
        rw [← hpa, hao, hpo]
      · exact (TC.dp_noRet R h i hdr j hjm hjm0 hjs0 hj hj4).elim
    · have noAll : (∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 ∧
          (decode (R.lt t b).reg).mode = 0 ∧
          ((decode (R.lt t b).reg).dkind ≠ 6 → ¬ TC.Acked R t b)) → False :=
        fun hall => hj4 (TC.st_alldec R h hall j hj)
      have hAt := TC.dp_ackT R h i him hi4 hi0 hik et hA noAll
      by_cases hj1 : (R.lt t j).mem.data.val = 1
      · exfalso
        obtain ⟨-, -, -, h3⟩ := TC.st_srun R h j hj1
        obtain ⟨-, -, -, -, hst, -⟩ := h3 (set3 j hj hj1)
        exact hj4 hst
      have hjm := hmemt j hj hj1
      rw [hpi, ek, ep, eh]
      by_cases hjD : (decode (R.lt t j).reg).stage = 4
      · obtain ⟨-, hjmo, hjh, -⟩ := h.group.2.1 j i hjm him hjD hi4
        have hj0 : (decode (R.lt t j).reg).mode = 0 := hjmo.trans hi0
        have hag := h.sync.1 j i hjm hjD him hi4
        simp only [decRec, List.cons.injEq, and_true] at hag
        obtain ⟨ak, ap, -, -, -, ah, -, -⟩ := hag
        obtain ⟨hp, hh⟩ := TC.dp_exec R h j hjm hjD hj0 hj hj4
        have hpj := (h.dpos i hdr).1 j hjm hjD
        by_cases k1 : (decode (R.lt t i).reg).dkind = 1
        · rw [ite_eq_left (ak.trans k1)] at hp hh
          rw [ite_eq_left k1, hp, hpj, hh, hjh]
          exact ⟨rfl, ((h.shape.2.2.2.1 i him hi4 k1).2.2.2.1).symm⟩
        · rw [ite_eq_right (fun e => k1 (ak.symm.trans e))] at hp hh
          rw [ite_eq_right k1, hp, hpj, hh, ap, ah]
          exact ⟨rfl, rfl⟩
      · obtain ⟨hreg, hpos⟩ := TC.dp_keep R h i hdr hAt j hjm hjD hj4
        rw [hpos, hreg]
        exact (h.dpos i hdr).2 hAt j hjm hjD
  · -- a fresh decision
    refine ⟨fun j hj hj4 => ?_, fun hA => ((TC.st_fresh R h i him hi0 hi3 hi4').1 hA).elim⟩
    rw [TC.dp_stay R h j hj hj4, hpi]
    obtain ⟨hH1, hH3⟩ := TC.st_fresh0 R h i him hi0 hi3 hi4'
    rcases TC.st_run R h i him hi0 (Or.inl hi3) with ⟨h4, -⟩ |
      ⟨-, -, -, -, -, -, -, hifr⟩
    · omega
    obtain ⟨a, hpa, hla, -⟩ := hifr hi3 hi4'
    rcases TC.st_orig4 R h j hj hj4 with ⟨hj1, hj3⟩ | ⟨hjm, hj4t, -⟩ | ⟨hjm, hj0, hj3⟩ |
        ⟨hjm, hjm0, hjs0⟩
    · obtain ⟨-, hvall⟩ := TC.st_vall R h j hj1 hj3
      have haj : a = j := R.hlab (by rw [hla, (hvall i him).2])
      rw [← hpa, haj]
    · have hnA := hH3 j hjm hj4t
      unfold TC.Acked at hnA
      push Not at hnA
      obtain ⟨o, hpo, hlo, -, -⟩ := hnA
      have hao : a = o := R.hlab (by rw [hla, hlo, (hH1 j hjm).2.2])
      rw [← hpa, hao, hpo]
    · rcases TC.st_run R h j hjm hj0 (Or.inl hj3) with ⟨h4, -⟩ |
        ⟨-, -, -, -, -, -, -, hjfr⟩
      · omega
      obtain ⟨a', hpa', hla', -⟩ := hjfr hj3 hj4
      have hfr2 := (TC.st_fresh0 R h j hjm hj0 hj3 hj4).1 i him
      have haa : a = a' := R.hlab (by rw [hla, hla', hfr2.2.2])
      rw [← hpa', ← haa, hpa]
    · have := (hH1 j hjm).1
      omega
  · -- a fresh Retrace decision holds no DFS record
    exfalso
    rcases TC.rj_mem h i him with ⟨he, -, -⟩ | h1' | ⟨hm0, -⟩ | ⟨hs4, -⟩ |
        ⟨-, -, -, -, -, -, -, -, -, hmd, -⟩
    · rw [he] at hi4'; omega
    · unfold IsMember at him'; omega
    · exact hm hm0
    · omega
    · omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
