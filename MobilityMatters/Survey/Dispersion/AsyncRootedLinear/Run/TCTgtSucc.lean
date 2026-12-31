module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCSyncSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeAck

@[expose] public section

/-!
# Runs of `rootedRule`: `TgtOk` after one round (#3745 piece)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`. Piece of hub task 3745 (`Run/TCGroupSucc.lean`,
part of the round preservation `TC.cert_succ` of the 32-clause certificate `TC.Cert`,
`Run/TraversalCertificateDefs.lean`, fifth extension ruling of 15 Dec 05:45 on #3722).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `TgtOk` holds at round `t + 1` | `TC.tgt_succ_core` | PROVED (from `TC.Cert` at round `t`, after the start phase; used by `TC.tgt_succ` in `Run/TCGroupSucc.lean`) |
| (helper) a tree agent is not its own parent (`DiscOk`) | `TC.tg_parSelf` | PROVED |
| (helper) the parent port of a tree agent leaves its home | `TC.tg_par` | PROVED |
| (helper) the port of a tree child leaves the parent's home | `TC.tg_child` | PROVED |
| (helper) a kind-`3` DFS decision leaves by `pPort`, and the owner has a parent | `TC.tg_dfs3` | PROVED |
| (helper) the ports of a Retrace decision | `TC.tg_ret` | PROVED |
| (helper) an entry of the probe order is at most the degree | `TC.tg_po_le` | PROVED |

Cases (`TC.st_orig4`): a vacating owner copies a record held in `DEC` at its node (`TC.st_vrec`, `h.tgt`);
a kept record keeps node and port (`h.tgt`); a fresh DFS decision of kind `2` leaves for an unvisited
node (`ProbeOk`) from a visited one (`HomesOk`), of kind `3` for the parent home (`OwnTree` I3,
`HomesOk`, `DiscOk`); a fresh Retrace decision of kind `4` goes to a child home (I4 via `last`,
`CarryOk` via `carry`), of kind `5` to the parent home.

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A tree agent is not its own parent (`DiscOk`). -/
theorem TC.tg_parSelf {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : TC.TreeAg R t c) (hp : (decode (R.lt t c).reg).par = R.lab c + 1) : False := by
  obtain ⟨a, hla, hd⟩ := h.disc.2 c hc (by omega)
  have e : a = c := R.hlab (by omega)
  rw [e] at hd
  exact lt_irrefl _ hd

/-- The parent port of a tree agent leaves its home. -/
theorem TC.tg_par {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : TC.TreeAg R t c) (hp : 0 < (decode (R.lt t c).reg).par) :
    TC.mvP R.G (home c) (decode (R.lt t c).reg).pPort ≠ home c := by
  intro he
  obtain ⟨a, hla, ha, -, hha⟩ := h.tree.2.2.1 c hc hp
  have hTa : TC.TreeAg R t a := ha.elim Or.inl (fun e => Or.inr (Or.inl e))
  have hac : a = c := h.homes.1 a c hTa hc (hha.trans he)
  rw [hac] at hla
  exact TC.tg_parSelf h c hc hla.symm

/-- The port of a tree child leaves the home of its parent. -/
theorem TC.tg_child {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (o c : Fin k)
    (ho : TC.TreeAg R t o) (hc : TC.TreeAg R t c)
    (hp : (decode (R.lt t c).reg).par = R.lab o + 1) :
    TC.mvP R.G (home o) (decode (R.lt t c).reg).pAt ≠ home o := by
  intro he
  obtain ⟨a, hla, -, hhc, -⟩ := h.tree.2.2.1 c hc (by omega)
  have e : a = o := R.hlab (by omega)
  rw [e] at hhc
  have hco : c = o := h.homes.1 c o hc ho (hhc.trans he)
  rw [hco] at hp hc
  exact TC.tg_parSelf h o hc hp

/-- A kind-`3` DFS decision leaves by the parent port of the owner, which has a parent. -/
theorem TC.tg_dfs3 {deg G : ℕ} {revN : ℕ → ℕ} {o : View} {ms : List View} {d : Dec}
    (hd : decideDfs deg revN o ms G = d) (hk : d.kind = 3) :
    d.port = o.r.pPort ∧ 0 < o.r.par := by
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst d
    simp at hk
  · split at hd
    · split at hd
      · split at hd
        · rename_i hpar
          subst d
          refine ⟨rfl, ?_⟩
          simpa using hpar
        · subst d
          simp at hk
      · subst d
        simp at hk
    · subst d
      simp at hk

/-- The kinds and ports of a Retrace decision: kind `4` leaves by `want - 1` with `0 < want`
(`want` is `last` of the owner in mode `1`, else the carried pointer), kind `5` by the owner's
parent port. -/
theorem TC.tg_ret {o : View} {ms : List View} {mode carry G : ℕ} {d : Dec}
    (hd : decideRet o ms mode carry G = d) :
    (d.kind = 4 ∨ d.kind = 5 ∨ d.kind = 6) ∧
    (d.kind = 4 → 0 < (if mode == 1 then o.r.last else carry) ∧
      d.port = (if mode == 1 then o.r.last else carry) - 1) ∧
    (d.kind = 5 → d.port = o.r.pPort ∧ 0 < o.r.par) := by
  subst hd
  unfold decideRet
  dsimp only
  by_cases hw : 0 < (if mode == 1 then o.r.last else carry)
  · rw [if_pos hw]
    exact ⟨Or.inl rfl, fun _ => ⟨hw, rfl⟩, fun h5 => by simp at h5⟩
  · rw [if_neg hw]
    by_cases hp : (o.r.par == 0) = true
    · rw [if_pos hp]
      exact ⟨Or.inr (Or.inr rfl), fun h4 => by simp at h4, fun h5 => by simp at h5⟩
    · rw [if_neg hp]
      refine ⟨Or.inr (Or.inl rfl), fun h4 => by simp at h4, fun _ => ⟨rfl, ?_⟩⟩
      simp at hp
      omega

/-- An entry of the probe order (or the default `0`) is at most the degree. -/
theorem TC.tg_po_le (deg : ℕ) (revN : ℕ → ℕ) (r : Reg) (j : ℕ) :
    (probeOrder deg revN r).getD j 0 ≤ deg := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : (probeOrder deg revN r)[j]? with
  | none => simp
  | some x =>
    have hm := List.mem_of_getElem? hx
    unfold probeOrder at hm
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
    simp only [Option.getD_some]
    exact hm.2.1.le

/-- **`TgtOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1`. A move record held in `DEC` (kind 2-5) does not target its own node. -/
theorem TC.tgt_succ_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.TgtOk R (t + 1) := by
  classical
  intro i hi' hs' hk'
  have hC : ∀ c, ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 :=
    fun c => TC.rm_bd R h.basic c
  rcases TC.st_orig4 R h i hi' hs' with ⟨h1, h3⟩ | ⟨hi, hs4, hrec⟩ | ⟨hi, hm0, hs3⟩ |
      ⟨hi, hm, hs0⟩
  · -- a vacating owner copies the record of a member in `DEC` at its node
    obtain ⟨g, hg, hpg, -, -, hg4, -⟩ := TC.st_vrun R h i h1 h3
    have hr := TC.st_vrec R h i h1 h3 g hg hg4
    simp only [decRec, List.cons.injEq] at hr
    obtain ⟨ek, ep, -⟩ := hr
    have hp := (TC.st_srun R h i h1).1
    rw [hp, ep, ← hpg]
    exact h.tgt g hg hg4 (by rw [← ek]; exact hk')
  · -- a kept record: the member stays
    have hp : R.pos (t + 1) i = R.pos t i := by
      rcases TC.rj_mem h i hi with ⟨-, -, hp⟩ | h1 | ⟨hm0, -⟩ |
          ⟨-, -, -, -, -, -, hst, -⟩ | ⟨-, hs0, -⟩
      · exact hp
      · exfalso; unfold IsMember at hi'; omega
      · rcases TC.st_run R h i hi hm0 (Or.inr hs4) with ⟨-, -, -, h1 | h0⟩ | ⟨-, hp, -⟩
        · exfalso; unfold IsMember at hi'; omega
        · omega
        · exact hp
      · omega
      · omega
    simp only [decRec, List.cons.injEq] at hrec
    obtain ⟨ek, ep, -⟩ := hrec
    rw [hp, ep]
    exact h.tgt i hi hs4 (by rw [← ek]; exact hk')
  · -- a fresh DFS decision
    obtain ⟨o, hpo, hlo, hro, hcard, hrec⟩ := TC.st_frec R h i hi hm0 hs3 hs'
    obtain ⟨hp, S, hSc, hSb⟩ : R.pos (t + 1) i = R.pos t i ∧ ∃ S : Finset (Fin k),
        S.card = (decode (R.lt t i).reg).gsz ∧
        ∀ b ∈ S, IsMember R t b ∧ R.pos t b = R.pos t i := by
      rcases TC.st_run R h i hi hm0 (Or.inl hs3) with ⟨h4, -⟩ | ⟨-, hp, -, -, -, -, -, hfr⟩
      · omega
      · obtain ⟨-, -, -, -, ⟨S, hSc, hSb⟩, -⟩ := hfr hs3 hs'
        exact ⟨hp, S, hSc, fun b hb => ⟨(hSb b hb).1, (hSb b hb).2.1⟩⟩
    have hall : ∀ j, IsMember R t j → R.pos t j = R.pos t i := by
      have hsub : S ⊆ Finset.univ.filter (fun j => IsMember R t j) := fun b hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hSb b hb).1⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hSc])
      intro j hj
      have hjS : j ∈ S := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact (hSb j hjS).2
    obtain ⟨o2, ho2, hT, hh⟩ := h.mode.1 i hi hm0
    have e : o2 = o := R.hlab (ho2.trans hlo.symm)
    rw [e] at hh hT
    have homeO : home o = R.pos t i := by
      rw [hh]; unfold TC.baseOf; rw [if_neg (by omega)]
    have hro13 := h.mode.2.1 i hi hm0 (by omega) o hlo
    have hvis : TC.Visited R t (R.pos t i) := homeO ▸ h.homes.2.1 o hro13
    have hk := TC.ta_kinds (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz
    generalize hdd : decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz = d at hrec hk
    simp only [decRec, TC.dpj, List.map_cons, List.map_nil, List.cons.injEq] at hrec
    obtain ⟨ek, ep, -⟩ := hrec
    rw [ek] at hk'
    rw [hp, ep]
    rcases hk with k1 | k2 | k3 | k6
    · rw [k1] at hk'; omega
    · -- kind 2: an unvisited neighbour
      obtain ⟨m, hm, hjob, hres, hport⟩ := TC.ta_fwd hdd k2
      obtain ⟨jm, hjmM, -, rfl⟩ := TC.ta_member_at R t i m hm
      obtain ⟨hH1, hH3⟩ := TC.st_fresh0 R h i hi hm0 hs3 hs'
      obtain ⟨hjs, hjm0, hjh⟩ := hH1 jm hjmM
      have hst : (decode (R.lt t jm).reg).stage = 3 ∨
          ((decode (R.lt t jm).reg).stage = 4 ∧ ¬ TC.Acked R t jm) := by
        rcases hjs with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, hH3 jm hjmM e⟩
      have hpr := (h.probe jm o hjmM hjm0 hst hjob (hlo.trans hjh.symm)).1
      have hres' : resolve (TC.allMs R t) (viewOf (R.lt t jm)) = none := by
        rw [← TC.resolve_perm (TC.ta_perm_all R t i hi hall) (TC.ta_anch R h i)]
        exact hres
      have hnv := hpr hres'
      rw [homeO] at hnv
      have hle := TC.tg_po_le (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (decode (R.lt t o).reg) ((decode (R.lt t jm).reg).job - 1)
      have hdeg := R.G.degree_le (R.pos t i)
      have e1 : min d.port (k + D + 8) = d.port :=
        min_eq_left (by rw [hport]; exact le_trans hle (by omega))
      rw [e1, hport]
      intro he
      change ¬ TC.Visited R t (TC.mvP R.G (R.pos t i)
        ((probeOrder (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t o)).r).getD ((viewOf (R.lt t jm)).r.job - 1) 0)) at hnv
      rw [he] at hnv
      exact hnv hvis
    · -- kind 3: the parent home
      obtain ⟨hport, hpar⟩ := TC.tg_dfs3 hdd k3
      have hb := hC o (decode (R.lt t o).reg).pPort (by simp [Reg.toList])
      have e1 : min d.port (k + D + 8) = d.port := min_eq_left (by rw [hport]; exact hb)
      rw [e1, hport, ← homeO]
      exact TC.tg_par h o hT hpar
    · rw [k6] at hk'; omega
  · -- a fresh Retrace decision
    rcases TC.rj_mem h i hi with ⟨he, -, -⟩ | h1 | ⟨hm0, -⟩ | ⟨h4, -⟩ |
        ⟨-, -, -, hp, o, ho1, hpo, -, -, -, hrec⟩
    · rw [he] at hs'; omega
    · exfalso; unfold IsMember at hi'; omega
    · exact absurd hm0 hm
    · omega
    · have homeO : home o = R.pos t i := (h.tree.1 o ho1).symm.trans hpo
      have hT : TC.TreeAg R t o := Or.inl ho1
      generalize hdd : decideRet (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).mode
        (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz = d at hrec
      simp only [decRec, withDec, List.map_cons, List.map_nil, List.cons.injEq] at hrec
      obtain ⟨ek, ep, -⟩ := hrec
      obtain ⟨hk, H4, H5⟩ := TC.tg_ret hdd
      rw [ek] at hk'
      rw [hp, ep]
      rcases hk with hd4 | hd5 | hd6
      · obtain ⟨hw, hport⟩ := H4 hd4
        by_cases hm1 : (decode (R.lt t i).reg).mode = 1
        · simp only [hm1, beq_self_eq_true, if_true] at hw hport
          change 0 < (decode (R.lt t o).reg).last at hw
          change d.port = (decode (R.lt t o).reg).last - 1 at hport
          obtain ⟨c', hc', hpc, hpa⟩ := h.tree.2.2.2.1 o (Or.inl ho1) hw
          have hb := hC o (decode (R.lt t o).reg).last (by simp [Reg.toList])
          have e1 : min d.port (k + D + 8) = d.port := min_eq_left (by rw [hport]; omega)
          rw [e1, hport, ← homeO, show (decode (R.lt t o).reg).last - 1 =
            (decode (R.lt t c').reg).pAt by omega]
          exact TC.tg_child h o c' hT hc' hpc
        · have hm2 : (decode (R.lt t i).reg).mode = 2 := by
            have := (h.shape.2.2.2.2.2.2.2 i hi).1
            omega
          have hne : ((decode (R.lt t i).reg).mode == 1) = false := by rw [hm2]; rfl
          simp only [hne, Bool.false_eq_true, if_false] at hw hport
          obtain ⟨a, ha, hha, -, hca⟩ := h.mode.2.2.2.1 i hi hm hs0
          have hao : a = o := h.homes.1 a o ha hT (hha.trans homeO.symm)
          rw [hao] at hca
          obtain ⟨c', hc', hpc, hpa⟩ := hca hm2 hw
          have hb := hC i (decode (R.lt t i).reg).carry (by simp [Reg.toList])
          have e1 : min d.port (k + D + 8) = d.port := min_eq_left (by rw [hport]; omega)
          rw [e1, hport, ← homeO, show (decode (R.lt t i).reg).carry - 1 =
            (decode (R.lt t c').reg).pAt by omega]
          exact TC.tg_child h o c' hT hc' hpc
      · obtain ⟨hport, hpar⟩ := H5 hd5
        have hb := hC o (decode (R.lt t o).reg).pPort (by simp [Reg.toList])
        have e1 : min d.port (k + D + 8) = d.port := min_eq_left (by rw [hport]; exact hb)
        rw [e1, hport, ← homeO]
        exact TC.tg_par h o hT hpar
      · rw [hd6] at hk'; omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
