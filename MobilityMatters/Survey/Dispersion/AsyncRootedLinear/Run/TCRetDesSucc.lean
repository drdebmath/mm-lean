module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCSyncSucc

@[expose] public section

/-!
# Runs of `rootedRule`: `RetDesOk` after one round (#3745 piece)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`. Piece of hub task 3745 (`Run/TCGroupSucc.lean`,
part of the round preservation `TC.cert_succ` of the 32-clause certificate `TC.Cert`,
`Run/TraversalCertificateDefs.lean`, fifth extension ruling of 15 Dec 05:45 on #3722).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `RetDesOk` holds at round `t + 1` | `TC.retDes_succ_core` | PROVED (from `TC.Cert` at round `t`, after the start phase; used by `TC.retDes_succ` in `Run/TCGroupSucc.lean`) |
| (helper) no DFS-mode `DEC` member beside a Retrace member in stage `0` | `TC.rd_noDfs` | PROVED |

Proof.  `i` (Retrace, `DEC`, kind `4`/`5`/`6` at `t + 1`) was a member at `t` (`TC.rj_set_mem`) and
keeps its node (`TC.rj_mem`).  Kept record: kind `6` names nobody (`RetStopOk`); `j` was a member at
`t` (a settled agent that becomes a helper needs a DFS record beside `i`'s Retrace record, against
`GroupOk`), so `RetDesOk` at `t` puts `j` at `i`'s node.  Fresh record: `decideRet` picks the
designee among the members at `i`'s node (`TC.bs_decideRet_new`, `TC.rm_member_at`, unique labels).
Then `j` keeps its node: it is not in DFS mode (`GroupOk`, `RetGrpOk` with `TgtOk`, `TC.rd_noDfs`), and
it does not execute (it would hold `i`'s record by `Agree` and be its designee, or a stage-`0`
member stands at its node).

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- In a state with a Retrace member `i` in stage `0`, no DFS-mode member in stage `DEC` stands at
`i`'s node: a kind-`1` record keeps the mode (`ShapeOk`), a kind-`2`/`3` record is acknowledged
(`SyncOk`) and `i` then stands at its target (`DfsPosOk`), another node (`TgtOk`); a stop record
keeps every member in stage `3`/`4` (`StopOk`). -/
theorem TC.rd_noDfs {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hs0 : (decode (R.lt t i).reg).stage = 0)
    (hm : (decode (R.lt t i).reg).mode ≠ 0) (g : Fin k) (hg : IsMember R t g)
    (hg4 : (decode (R.lt t g).reg).stage = 4) (hgm : (decode (R.lt t g).reg).mode = 0)
    (hpg : R.pos t g = R.pos t i) : False := by
  have hni : (decode (R.lt t i).reg).stage ≠ 4 := by omega
  have key : ((decode (R.lt t g).reg).dkind = 2 ∨ (decode (R.lt t g).reg).dkind = 3) → False := by
    intro hk
    have hk123 : (decode (R.lt t g).reg).dkind = 1 ∨ (decode (R.lt t g).reg).dkind = 2 ∨
        (decode (R.lt t g).reg).dkind = 3 := Or.inr hk
    have hAck : TC.Acked R t g := fun o _ hl _ =>
      h.sync.2 g o hg hg4 hgm hk123 ⟨i, hi, by omega, by omega⟩ hl
    have hp := ((h.dpos g ⟨hg, hg4, hgm, hk123⟩).2 hAck i hi hni).1
    have hk1 : (decode (R.lt t g).reg).dkind ≠ 1 := by omega
    simp only [hk1, ↓reduceIte] at hp
    exact h.tgt g hg hg4 (by omega) (hp.symm.trans hpg.symm)
  rcases (h.deck g hg hg4).1 hgm with k1 | k2 | k3 | k6
  · rcases h.group.2.2.1 g i hg hi hg4 hni (by omega) with ⟨-, hmd, -, -⟩ | ⟨-, -, hmd, -, -⟩
    · omega
    · have := (h.shape.2.2.2.1 g hg hg4 k1).2.2.1
      omega
  · exact key (Or.inl k2)
  · exact key (Or.inr k3)
  · have := (h.stop g hg hg4 hgm k6 i hi).1
    omega

/-- **`RetDesOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1`. The designee of a Retrace record (kind 4/5/6) stands at the record node. -/
theorem TC.retDes_succ_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.RetDesOk R (t + 1) := by
  intro i j hi' hs' hm' hk' hj' hlab'
  have hmemt : ∀ c, IsMember R (t + 1) c → (R.lt t c).mem.data.val ≠ 1 → IsMember R t c := by
    intro c _ h1
    have := h.basic.2.1 c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    unfold IsMember; omega
  have hi1 : (R.lt t i).mem.data.val ≠ 1 := fun h1 => hm' (TC.rj_set_mem h i h1 hi')
  have hi := hmemt i hi' hi1
  -- `i` keeps its node, and `j` is a member at `t` at `i`'s node
  obtain ⟨hpi, hj, hpj, hcase⟩ : R.pos (t + 1) i = R.pos t i ∧ IsMember R t j ∧
      R.pos t j = R.pos t i ∧
      (((decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).mode ≠ 0 ∧
        ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) ∧
        R.lab j + 1 = (decode (R.lt t i).reg).dnew) ∨
       ((decode (R.lt t i).reg).stage = 0 ∧ (decode (R.lt t i).reg).mode ≠ 0)) := by
    rcases TC.rj_mem h i hi with ⟨he, -, hp⟩ | h1' | ⟨-, hm0⟩ | ⟨-, -, -, -, -, -, hs0, -⟩ |
        ⟨hm0, hs0, -, hp, o, -, -, -, -, -, hrec⟩
    · rw [he] at hs' hm' hk' hlab'
      have hk45 : (decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5 := by
        rcases hk' with k | k | k
        · exact Or.inl k
        · exact Or.inr k
        · have := (h.rstop i hi hs' hm' k).1; omega
      have hj1 : (R.lt t j).mem.data.val ≠ 1 := by
        intro hj1
        have hj3 : (R.lt (t + 1) j).mem.data.val = 3 := by
          obtain ⟨-, hr, -, -⟩ := TC.st_srun R h j hj1
          unfold IsMember at hj'; omega
        obtain ⟨g, hg, -, hgm, -, hg4, -, -⟩ := TC.st_vrun R h j hj1 hj3
        have := (h.group.2.1 g i hg hi hg4 hs').2.1
        omega
      have hj := hmemt j hj' hj1
      exact ⟨hp, hj, h.rdes i j hi hs' hm' (hk45.elim Or.inl (fun k => Or.inr (Or.inl k))) hj hlab',
        Or.inl ⟨hs', hm', hk45, hlab'⟩⟩
    · exfalso; unfold IsMember at hi'; omega
    · exact absurd hm0 hm'
    · omega
    · generalize hd : decideRet (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).mode
        (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz = d at hrec
      simp only [decRec, withDec, List.map_cons, List.map_nil, List.cons.injEq] at hrec
      obtain ⟨-, -, r3, -⟩ := hrec
      have hb := R.hlabk j
      have hdn : d.new = R.lab j + 1 := by
        rw [r3] at hlab'
        omega
      obtain ⟨-, v, hv, -, hvl⟩ := TC.bs_decideRet_new (viewOf (R.lt t o)) (TC.msAt R t i)
        (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz
        (R.lab j) (by rw [hd]; exact hdn)
      obtain ⟨j', hj'm, hpj', rfl⟩ := TC.rm_member_at R t i v hv
      rw [TC.rm_lab] at hvl
      obtain rfl : j' = j := R.hlab hvl
      exact ⟨hp, hj'm, hpj', Or.inr ⟨hs0, hm0⟩⟩
  -- `j` keeps its node
  have hpj' : R.pos (t + 1) j = R.pos t j := by
    rcases TC.rj_mem h j hj with ⟨-, -, hp⟩ | h1' | ⟨hm0, -⟩ |
        ⟨hs4, -, -, hdn, -, -, -, -, -, -, hemp⟩ | ⟨-, -, -, hp, -⟩
    · exact hp
    · exfalso; unfold IsMember at hj'; omega
    · exfalso
      rcases hcase with ⟨his, him, hik, -⟩ | ⟨his, him⟩
      · by_cases hj4 : (decode (R.lt t j).reg).stage = 4
        · have := (h.group.2.1 i j hi hj his hj4).2.1; omega
        · rcases (h.retg i hi his him (hik.elim Or.inl (fun k => Or.inr (Or.inl k)))).2.1 j hj hj4
            with ⟨-, -, -, -, -, hpt⟩ | ⟨-, -, hmd, -, -, -⟩
          · exact h.tgt i hi his (by omega) (hpt.symm.trans hpj)
          · omega
      · by_cases hj4 : (decode (R.lt t j).reg).stage = 4
        · exact TC.rd_noDfs h i hi his him j hj hj4 hm0 hpj
        · have := (h.group.1 i j hi hj (by omega) hj4).2.1; omega
    · exfalso
      rcases hcase with ⟨his, -, -, hil⟩ | ⟨his, him⟩
      · have hag := h.sync.1 i j hi his hj hs4
        simp only [decRec, List.cons.injEq] at hag
        omega
      · by_cases hjm : (decode (R.lt t j).reg).mode = 0
        · exact TC.rd_noDfs h i hi his him j hj hs4 hjm hpj
        · exact hemp hjm i hi hpj.symm his
    · exact hp
  exact hpj'.trans (hpj.trans hpi.symm)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
