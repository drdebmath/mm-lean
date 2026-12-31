module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCSyncSucc

@[expose] public section

/-!
# Runs of `rootedRule`: `RetGrpOk` and `RetRecOk` after one round (#3745 piece)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`. Piece of hub task 3745 (`Run/TCGroupSucc.lean`,
part of the round preservation `TC.cert_succ` of the 32-clause certificate `TC.Cert`,
`Run/TraversalCertificateDefs.lean`, fifth extension ruling of 15 Dec 05:45 on #3722).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `RetGrpOk` holds at round `t + 1` | `TC.retGrp_succ_core` | PROVED (from `TC.Cert` at round `t`, after the start phase; used by `TC.retGrp_succ` in `Run/TCGroupSucc.lean`) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `RetRecOk` holds at round `t + 1` | `TC.retRec_succ_core` | PROVED (from `TC.Cert` at round `t`, after the start phase; used by `TC.retRec_succ` in `Run/TCGroupSucc.lean`) |
| (helper) one round of a Retrace member in stage `0` / in stage `DEC` | `TC.rg_s0`, `TC.rg_s4` | PROVED |
| (helper) a DFS-mode member in stage `0` that cannot count its group keeps its light | `TC.rg_d0` | PROVED |
| (helper) a kept Retrace record keeps `RetGrpOk` | `TC.rg_core` | PROVED |
| (helper) `decideRet` reads only labels, roles, `par` and `pAt` of the members | `TC.rg_dret_proj`, `TC.rg_ms2` | PROVED |

Proof.  A Retrace member `i` in `DEC` at `t + 1` holds a kept record (it was in `DEC` at `t`) or a
fresh one (it decided in stage `0` at `t`, `TC.rj_mem`).
*Kept record* (`TC.rg_core`): by `RetGrpOk` at `t` every member at `t` is in `DEC` at `i`'s node,
executed-type at the target, or undecided at `i`'s node.  A `DEC` member stays, settles as the
designee, or executes to the target with the recorded fields (`TC.rg_s4`); a member in stage `0`
keeps its node and group fields (`TC.rg_s0`), and decides afresh only at `i`'s node (elsewhere
`TC.rj_co` would make `i` the pending designee, against `TC.st_pendR`); an executed-type DFS-mode
member exists only for a stop record (`DecKindOk`), where it cannot count its group and keeps its
light (`TC.rg_d0`, count from `RetGrpOk` and `RetStopOk`).  No settled agent becomes a helper
(`TC.st_vall`, `GroupOk`), so the count of non-designees is unchanged.
*Fresh record*: with a Retrace record `c` at `t`, `i` stands at `c`'s node and the record equals `c`'s
(`TC.st_kr`), so the clause is `c`'s; otherwise every member stands undecided at `i`'s node
(`TC.rj_co`, `TC.st_pendR`, `GroupOk`, `ShapeOk`), and the count follows from `decideRet`'s designee.
*`RetRecOk`*: a member still in stage `0` at `i`'s node at `t + 1` stood there at `t`, so nobody at
the node executes, every member keeps its node, role, `par` and `pAt` (`TC.rg_allStay`), the
settled agent keeps its light (`TC.rg_oview`), and `decideRet` reads the same data
(`TC.rg_ms2`); the record is `RetRecOk` at `t` (kept or `TC.st_kr`), or the fresh decision itself.

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Helpers -/

theorem TC.rg_memOf {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h1 : (R.lt t c).mem.data.val ≠ 1) : IsMember R t c := by
  have := h.basic.2.1 c
  have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
  unfold IsMember; omega

theorem TC.rg_decRec {a b : Reg} (h : decRec a = decRec b) :
    a.dkind = b.dkind ∧ a.dport = b.dport ∧ a.dnew = b.dnew ∧ a.dtgt = b.dtgt ∧ a.dG = b.dG ∧
      a.dhead = b.dhead ∧ a.dmode = b.dmode ∧ a.dcarry = b.dcarry := by
  simpa [decRec] using h

/-- With a Retrace member at `t`, no settled agent becomes a helper in round `t`. -/
theorem TC.rg_novac {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (hcm : (decode (R.lt t c).reg).mode ≠ 0) (j : Fin k)
    (hj : IsMember R (t + 1) j) : IsMember R t j := by
  by_cases hj1 : (R.lt t j).mem.data.val = 1
  · exfalso
    have hj3 : (R.lt (t + 1) j).mem.data.val = 3 := by
      obtain ⟨-, hr, -, -⟩ := TC.st_srun R h j hj1
      unfold IsMember at hj; omega
    obtain ⟨g, hg, -, hgm, -, hg4, -, -⟩ := TC.st_vrun R h j hj1 hj3
    have hc4 := ((TC.st_vall R h j hj1 hj3).2 c hc).1
    have := (h.group.2.1 g c hg hc hg4 hc4).2.1
    omega
  · exact TC.rg_memOf h j hj1

/-- **One round of a Retrace member in stage `0`**: it keeps its role, node and group fields, and
is in stage `0` or `DEC` afterwards. -/
theorem TC.rg_s0 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hm : (decode (R.lt t i).reg).mode ≠ 0)
    (hs0 : (decode (R.lt t i).reg).stage = 0) :
    (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧ R.pos (t + 1) i = R.pos t i ∧
    ((decode (R.lt (t + 1) i).reg).stage = 0 ∨ (decode (R.lt (t + 1) i).reg).stage = 4) ∧
    (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).gsz ∧
    (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode ∧
    (decode (R.lt (t + 1) i).reg).carry = (decode (R.lt t i).reg).carry ∧
    (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧
    (decode (R.lt (t + 1) i).reg).par = (decode (R.lt t i).reg).par ∧
    (decode (R.lt (t + 1) i).reg).pAt = (decode (R.lt t i).reg).pAt := by
  have hsc := TC.rj_bd h i
  have hB : ∀ x ∈ (decode (R.lt t i).reg).toList, min x (k + D + 8) = x :=
    fun x hx => min_eq_left (hsc x hx)
  by_cases ha : i ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t i ha
    rw [hl]
    exact ⟨rfl, hp, Or.inl hs0, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t i ha (h.basic.1 i) (h.basic.2.1 i)
  have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
    rw [← hout]
    rcases hi with h2 | h3
    · simp only [step, show (viewOf (R.lt t i)).role = 2 from h2]
    · simp only [step, show (viewOf (R.lt t i)).role = 3 from h3]
  have ev : (viewOf (R.lt t i)).r = decode (R.lt t i).reg := rfl
  have h2 : (viewOf (R.lt t i)).r.stage ≠ 2 := by rw [ev]; omega
  have hm' : (viewOf (R.lt t i)).r.mode ≠ 0 := by rw [ev]; exact hm
  obtain ⟨fg, fc, fm, fh, fs, -⟩ := TC.st_fin3 hdec
  obtain ⟨fpar, fpat, -⟩ := TC.tk_fin hdec
  rcases TC.rj_ret _ _ (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hm' h2 with
    hk | ⟨-, -, o, -, -, he⟩ | ⟨hs, -, -⟩
  · rw [hstep] at hk
    subst hk
    have e : decode (R.lt (t + 1) i).reg = decode (R.lt t i).reg := by
      rw [hdec]; exact TC.tk_fin_self (h.basic.1 i) hsc
    rw [e]
    exact ⟨hrol, by rw [hpos]; rfl, Or.inl hs0, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hstep] at he
    subst he
    refine ⟨hrol, by rw [hpos]; rfl, Or.inr ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fs]; show min 4 (k + D + 8) = 4; omega
    · rw [fg]; dsimp only [withDec]; rw [ev]
      exact hB (decode (R.lt t i).reg).gsz (by simp [Reg.toList])
    · rw [fm]; dsimp only [withDec]; rw [ev]
      exact hB (decode (R.lt t i).reg).mode (by simp [Reg.toList])
    · rw [fc]; dsimp only [withDec]; rw [ev]
      exact hB (decode (R.lt t i).reg).carry (by simp [Reg.toList])
    · rw [fh]; dsimp only [withDec]; rw [ev]
      exact hB (decode (R.lt t i).reg).head (by simp [Reg.toList])
    · rw [fpar]; dsimp only [withDec]; rw [ev]
      exact hB (decode (R.lt t i).reg).par (by simp [Reg.toList])
    · rw [fpat]; dsimp only [withDec]; rw [ev]
      exact hB (decode (R.lt t i).reg).pAt (by simp [Reg.toList])
  · exfalso; rw [ev] at hs; omega

/-- **One round of a Retrace member in stage `DEC`**: it keeps its light, or (with no member in
stage `0` at its node) it executes a move record: the designee settles, the others arrive at the
target in stage `0` with the recorded group fields. -/
theorem TC.rg_s4 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hm : (decode (R.lt t i).reg).mode ≠ 0)
    (hs4 : (decode (R.lt t i).reg).stage = 4) :
    (decode (R.lt (t + 1) i).reg = decode (R.lt t i).reg ∧
      (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧ R.pos (t + 1) i = R.pos t i) ∨
    ((∀ j, IsMember R t j → R.pos t j = R.pos t i → (decode (R.lt t j).reg).stage ≠ 0) ∧
      (decode (R.lt t i).reg).dkind ≠ 1 ∧ (decode (R.lt t i).reg).dkind ≠ 6 ∧
      R.pos (t + 1) i = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport ∧
      (((R.lt (t + 1) i).mem.data.val = 1 ∧ R.lab i + 1 = (decode (R.lt t i).reg).dnew) ∨
       ((R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧
        R.lab i + 1 ≠ (decode (R.lt t i).reg).dnew ∧
        (decode (R.lt (t + 1) i).reg).stage = 0 ∧
        (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).dG ∧
        (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).dmode ∧
        (decode (R.lt (t + 1) i).reg).carry = (decode (R.lt t i).reg).dcarry ∧
        (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).dhead))) := by
  have hsc := TC.rj_bd h i
  have hB : ∀ x ∈ (decode (R.lt t i).reg).toList, min x (k + D + 8) = x :=
    fun x hx => min_eq_left (hsc x hx)
  by_cases ha : i ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t i ha
    exact Or.inl ⟨by rw [hl], by rw [hl], hp⟩
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t i ha (h.basic.1 i) (h.basic.2.1 i)
  have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
    rw [← hout]
    rcases hi with h2 | h3
    · simp only [step, show (viewOf (R.lt t i)).role = 2 from h2]
    · simp only [step, show (viewOf (R.lt t i)).role = 3 from h3]
  have ev : (viewOf (R.lt t i)).r = decode (R.lt t i).reg := rfl
  have h2 : (viewOf (R.lt t i)).r.stage ≠ 2 := by rw [ev]; omega
  have hm' : (viewOf (R.lt t i)).r.mode ≠ 0 := by rw [ev]; exact hm
  have hkd := (h.deck i hi hs4).2.1 hm
  have hlab := TC.rm_lab R t i
  obtain ⟨fg, fc, fm, fh, fs, -⟩ := TC.st_fin3 hdec
  have keep : out = ⟨(viewOf (R.lt t i)).role, (viewOf (R.lt t i)).r, none⟩ →
      (decode (R.lt (t + 1) i).reg = decode (R.lt t i).reg ∧
        (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧ R.pos (t + 1) i = R.pos t i) := by
    intro hk
    subst hk
    exact ⟨by rw [hdec]; exact TC.tk_fin_self (h.basic.1 i) hsc, hrol, by rw [hpos]; rfl⟩
  rcases TC.rj_ret _ _ (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hm' h2 with
    hk | ⟨hs, -, -⟩ | ⟨-, hemp, hx⟩
  · rw [hstep] at hk; exact Or.inl (keep hk)
  · exfalso; rw [ev] at hs; omega
  · rw [hstep] at hx
    have hall : ∀ j, IsMember R t j → R.pos t j = R.pos t i → (decode (R.lt t j).reg).stage ≠ 0 :=
      fun j hj hpj => TC.rj_empty hemp (viewOf (R.lt t j))
        (List.mem_filter.mpr ⟨TC.rm_mem_view R t i j hpj, (TC.isMem_viewOf _).mpr hj⟩)
    by_cases k6 : (decode (R.lt t i).reg).dkind = 6
    · left
      apply keep
      have k6' : (viewOf (R.lt t i)).r.dkind = 6 := k6
      rw [hx]
      simp [execute, k6']
    have k1 : (decode (R.lt t i).reg).dkind ≠ 1 := by omega
    have k1' : (viewOf (R.lt t i)).r.dkind ≠ 1 := k1
    have k6' : (viewOf (R.lt t i)).r.dkind ≠ 6 := k6
    right
    by_cases hd : R.lab i + 1 = (decode (R.lt t i).reg).dnew
    · have hd' : (viewOf (R.lt t i)).lab + 1 = (viewOf (R.lt t i)).r.dnew := by rw [hlab]; exact hd
      have hx' : out = ⟨1, homeOnly (viewOf (R.lt t i)).r, some (viewOf (R.lt t i)).r.dport⟩ := by
        rw [hx]; simp [execute, k1', k6', hd']
      subst hx'
      exact ⟨hall, k1, k6, by rw [hpos]; rfl, Or.inl ⟨hrol, hd⟩⟩
    · have hd' : ¬ ((viewOf (R.lt t i)).lab + 1 = (viewOf (R.lt t i)).r.dnew) := by
        rw [hlab]; exact hd
      have hx' : out = ⟨(viewOf (R.lt t i)).role, clearDec (clearScout { (viewOf (R.lt t i)).r with
          stage := 0, gsz := (viewOf (R.lt t i)).r.dG, head := (viewOf (R.lt t i)).r.dhead,
          mode := (viewOf (R.lt t i)).r.dmode, carry := (viewOf (R.lt t i)).r.dcarry }),
          some (viewOf (R.lt t i)).r.dport⟩ := by
        rw [hx]; simp [execute, k1', k6', hd']
      subst hx'
      refine ⟨hall, k1, k6, by rw [hpos]; rfl, Or.inr ⟨hrol, hd, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [fs]; show min 0 (k + D + 8) = 0; simp
      · rw [fg]; dsimp only [clearDec, clearScout]; rw [ev]
        exact hB (decode (R.lt t i).reg).dG (by simp [Reg.toList])
      · rw [fm]; dsimp only [clearDec, clearScout]; rw [ev]
        exact hB (decode (R.lt t i).reg).dmode (by simp [Reg.toList])
      · rw [fc]; dsimp only [clearDec, clearScout]; rw [ev]
        exact hB (decode (R.lt t i).reg).dcarry (by simp [Reg.toList])
      · rw [fh]; dsimp only [clearDec, clearScout]; rw [ev]
        exact hB (decode (R.lt t i).reg).dhead (by simp [Reg.toList])

/-- A DFS-mode member in stage `0` whose node does not hold its whole group in stages `0`/`1`
keeps its light. -/
theorem TC.rg_d0 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (j : Fin k)
    (hj : IsMember R t j) (hm : (decode (R.lt t j).reg).mode = 0)
    (hs : (decode (R.lt t j).reg).stage = 0)
    (hc : (Finset.univ.filter (fun j' => R.pos t j' = R.pos t j ∧
      (isMem (viewOf (R.lt t j')) && [0, 1].contains (viewOf (R.lt t j')).r.stage) = true)).card ≠
      (decode (R.lt t j).reg).gsz) :
    decode (R.lt (t + 1) j).reg = decode (R.lt t j).reg ∧
      (R.lt (t + 1) j).mem.data.val = (R.lt t j).mem.data.val ∧ R.pos (t + 1) j = R.pos t j := by
  have hsc := TC.rj_bd h j
  by_cases ha : j ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t j ha
    exact ⟨by rw [hl], by rw [hl], hp⟩
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t j ha (h.basic.1 j) (h.basic.2.1 j)
  have hstep : stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
      (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out := by
    rw [← hout]
    rcases hj with h2 | h3
    · simp only [step, show (viewOf (R.lt t j)).role = 2 from h2]
    · simp only [step, show (viewOf (R.lt t j)).role = 3 from h3]
  have hS : (viewOf (R.lt t j)).r.stage = 0 := hs
  have h0 : (viewOf (R.lt t j)).r.mode = 0 := hm
  rcases TC.st_st0 (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
      (sh_osOf (coLights (R.pos t) (R.lt t) j)) hS with hk | h4 | ⟨-, o, -, -, -, hcnt⟩
  · rw [hstep] at hk
    subst hk
    exact ⟨by rw [hdec]; exact TC.tk_fin_self (h.basic.1 j) hsc, hrol, by rw [hpos]; rfl⟩
  · exact absurd h4 (TC.st_src _ _ _ _ h0 (by omega) (by omega))
  · exfalso
    apply hc
    have hq : (isMem (viewOf (R.lt t j)) && [0, 1].contains (viewOf (R.lt t j)).r.stage) = true := by
      rw [(TC.isMem_viewOf _).mpr hj, hS]; rfl
    rw [List.filter_filter, List.filter_congr
      (fun x _ => Bool.and_comm ([0, 1].contains x.r.stage) (isMem x))] at hcnt
    have hc2 := TC.st_cnt_ms R t j (fun v => isMem v && [0, 1].contains v.r.stage) hq
    rw [hc2] at hcnt
    exact hcnt

/-- An executed-type DFS-mode member of a Retrace stop record keeps its light: the record's member
in `DEC` is missing from its count. -/
theorem TC.rg_e6 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (hs : (decode (R.lt t c).reg).stage = 4)
    (hm : (decode (R.lt t c).reg).mode ≠ 0) (hk6 : (decode (R.lt t c).reg).dkind = 6) (j : Fin k)
    (hj : IsMember R t j) (hmj : (decode (R.lt t j).reg).mode = 0)
    (hs0 : (decode (R.lt t j).reg).stage = 0)
    (hg : (decode (R.lt t j).reg).gsz = (decode (R.lt t c).reg).dG) :
    decode (R.lt (t + 1) j).reg = decode (R.lt t j).reg ∧
      (R.lt (t + 1) j).mem.data.val = (R.lt t j).mem.data.val ∧ R.pos (t + 1) j = R.pos t j := by
  classical
  obtain ⟨hn0, -, -⟩ := h.rstop c hc hs hm hk6
  have hcnt := (h.retg c hc hs hm (Or.inr (Or.inr hk6))).2.2
  apply TC.rg_d0 h j hj hmj hs0
  intro heq
  have hsub : (Finset.univ.filter (fun j' => R.pos t j' = R.pos t j ∧
      (isMem (viewOf (R.lt t j')) && [0, 1].contains (viewOf (R.lt t j')).r.stage) = true)) ⊆
      (Finset.univ.filter (fun j' => IsMember R t j' ∧
        R.lab j' + 1 ≠ (decode (R.lt t c).reg).dnew)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hx ⊢
    exact ⟨(TC.isMem_viewOf _).mp hx.2.1, by omega⟩
  have hss : (Finset.univ.filter (fun j' => R.pos t j' = R.pos t j ∧
      (isMem (viewOf (R.lt t j')) && [0, 1].contains (viewOf (R.lt t j')).r.stage) = true)) ⊂
      (Finset.univ.filter (fun j' => IsMember R t j' ∧
        R.lab j' + 1 ≠ (decode (R.lt t c).reg).dnew)) := by
    refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro _ hx
      have hs' : (viewOf (R.lt t c)).r.stage = 4 := hs
      simp [hs'] at hx
  have := Finset.card_lt_card hss
  omega

/-- A Retrace member in stage `0` that decides in round `t`, beside a Retrace record `c`, stands at
`c`'s node (elsewhere `TC.rj_co` makes `c` the pending designee, against `TC.st_pendR`). -/
theorem TC.rg_fresh_at {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (hs : (decode (R.lt t c).reg).stage = 4)
    (hm : (decode (R.lt t c).reg).mode ≠ 0) (j : Fin k) (hj : IsMember R t j)
    (hmj : (decode (R.lt t j).reg).mode ≠ 0) (hs0 : (decode (R.lt t j).reg).stage = 0)
    (h4 : (decode (R.lt (t + 1) j).reg).stage = 4) : R.pos t j = R.pos t c := by
  by_contra hne
  have hG1 := (h.retg c hc hs hm ((h.deck c hc hs).2.1 hm)).1
  have hF2 : ∀ c', IsMember R t c' → (decode (R.lt t c').reg).stage = 4 →
      (decode (R.lt t c').reg).mode ≠ 0 → R.pos t c' ≠ R.pos t j :=
    fun c' hc' hs' _ he => hne (he.symm.trans (hG1 c' hc' hs'))
  rcases TC.rj_mem h j hj with ⟨e, -, -⟩ | h1 | ⟨hm0, -⟩ | ⟨h4', -⟩ |
      ⟨-, -, -, -, o, ho1, hpo, hcnt, -, -, -⟩
  · rw [e] at h4; omega
  · have := (TC.rg_s0 h j hj hmj hs0).1
    unfold IsMember at hj; omega
  · exact hmj hm0
  · omega
  · rcases TC.rj_co h j hj hs0 hmj hcnt hF2 c hc with ⟨hpc, -⟩ | hP
    · exact hne hpc.symm
    · exact TC.st_pendR R h c hP j hj hmj hs0 hF2 o ho1 hpo

/-- **A member outside `DEC` beside a Retrace record** `c`: it is in stage `0`, keeps its role, node,
`par`, `pAt` and group fields, and if it decides it stands at `c`'s node. -/
theorem TC.rg_nd {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (hs : (decode (R.lt t c).reg).stage = 4)
    (hm : (decode (R.lt t c).reg).mode ≠ 0) (j : Fin k) (hj : IsMember R t j)
    (hj4 : (decode (R.lt t j).reg).stage ≠ 4) :
    (decode (R.lt t j).reg).stage = 0 ∧ IsMember R (t + 1) j ∧ R.pos (t + 1) j = R.pos t j ∧
    (R.lt (t + 1) j).mem.data.val = (R.lt t j).mem.data.val ∧
    (decode (R.lt (t + 1) j).reg).par = (decode (R.lt t j).reg).par ∧
    (decode (R.lt (t + 1) j).reg).pAt = (decode (R.lt t j).reg).pAt ∧
    (decode (R.lt (t + 1) j).reg).gsz = (decode (R.lt t j).reg).gsz ∧
    (decode (R.lt (t + 1) j).reg).mode = (decode (R.lt t j).reg).mode ∧
    (decode (R.lt (t + 1) j).reg).carry = (decode (R.lt t j).reg).carry ∧
    (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t j).reg).head ∧
    ((decode (R.lt (t + 1) j).reg).stage = 0 ∨
      ((decode (R.lt (t + 1) j).reg).stage = 4 ∧ R.pos t j = R.pos t c)) := by
  have hk := (h.deck c hc hs).2.1 hm
  by_cases hmj : (decode (R.lt t j).reg).mode = 0
  · obtain ⟨hs0, hg, hmd⟩ : (decode (R.lt t j).reg).stage = 0 ∧
        (decode (R.lt t j).reg).gsz = (decode (R.lt t c).reg).dG ∧
        (decode (R.lt t j).reg).mode = (decode (R.lt t c).reg).dmode := by
      rcases (h.retg c hc hs hm hk).2.1 j hj hj4 with ⟨a, b, d, -⟩ | ⟨-, -, d, -⟩
      · exact ⟨a, b, d⟩
      · exact absurd (d.symm.trans hmj) hm
    have hk6 : (decode (R.lt t c).reg).dkind = 6 := by
      rcases hk with k4 | k5 | k6
      · exact absurd (hmd.symm.trans hmj) ((h.deck c hc hs).2.2 (Or.inl k4))
      · exact absurd (hmd.symm.trans hmj) ((h.deck c hc hs).2.2 (Or.inr k5))
      · exact k6
    obtain ⟨e, er, ep⟩ := TC.rg_e6 h c hc hs hm hk6 j hj hmj hs0 hg
    refine ⟨hs0, by unfold IsMember; rw [er]; exact hj, ep, er, by rw [e], by rw [e], by rw [e],
      by rw [e], by rw [e], by rw [e], Or.inl (by rw [e]; exact hs0)⟩
  · have hs0 : (decode (R.lt t j).reg).stage = 0 :=
      (h.shape.2.2.2.2.2.1 j hj hmj).resolve_right hj4
    obtain ⟨hr, hp, h04, hg, hmd, hca, hhd, hpa, hpt⟩ := TC.rg_s0 h j hj hmj hs0
    refine ⟨hs0, by unfold IsMember; rw [hr]; exact hj, hp, hr, hpa, hpt, hg, hmd, hca, hhd, ?_⟩
    rcases h04 with h0 | h4
    · exact Or.inl h0
    · exact Or.inr ⟨h4, TC.rg_fresh_at h c hc hs hm j hj hmj hs0 h4⟩

/-- A member that keeps its membership, node, role, `par` and `pAt` for one round. -/
def TC.RgStay {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (j : Fin k) :
    Prop :=
  IsMember R (t + 1) j ∧ R.pos (t + 1) j = R.pos t j ∧
    (R.lt (t + 1) j).mem.data.val = (R.lt t j).mem.data.val ∧
    (decode (R.lt (t + 1) j).reg).par = (decode (R.lt t j).reg).par ∧
    (decode (R.lt (t + 1) j).reg).pAt = (decode (R.lt t j).reg).pAt

/-- With a Retrace record `c` and a member in stage `0` at its node, every member stays. -/
theorem TC.rg_allStay {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (hs : (decode (R.lt t c).reg).stage = 4)
    (hm : (decode (R.lt t c).reg).mode ≠ 0) (z : Fin k) (hz : IsMember R t z)
    (hz0 : (decode (R.lt t z).reg).stage = 0) (hpz : R.pos t z = R.pos t c) :
    ∀ j, IsMember R t j → TC.RgStay R t j := by
  intro j hj
  by_cases hj4 : (decode (R.lt t j).reg).stage = 4
  · have hpj := (h.retg c hc hs hm ((h.deck c hc hs).2.1 hm)).1 j hj hj4
    have hmj : (decode (R.lt t j).reg).mode ≠ 0 := by
      have := (h.group.2.1 j c hj hc hj4 hs).2.1; omega
    rcases TC.rg_s4 h j hj hmj hj4 with ⟨e, er, ep⟩ | ⟨hemp, -⟩
    · exact ⟨by unfold IsMember; rw [er]; exact hj, ep, er, by rw [e], by rw [e]⟩
    · exact absurd hz0 (hemp z hz (hpz.trans hpj.symm))
  · obtain ⟨-, hm', hp, hr, hpa, hpt, -⟩ := TC.rg_nd h c hc hs hm j hj hj4
    exact ⟨hm', hp, hr, hpa, hpt⟩

/-- Beside a Retrace record `c`, a settled agent at `c`'s node one round later was settled there. -/
theorem TC.rg_set0 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (hs : (decode (R.lt t c).reg).stage = 4)
    (hm : (decode (R.lt t c).reg).mode ≠ 0) (o : Fin k)
    (ho1 : (R.lt (t + 1) o).mem.data.val = 1) (hpo : R.pos (t + 1) o = R.pos t c) :
    (R.lt t o).mem.data.val = 1 ∧ R.pos t o = R.pos t c := by
  by_cases h1 : (R.lt t o).mem.data.val = 1
  · exact ⟨h1, (TC.st_srun R h o h1).1.symm.trans hpo⟩
  exfalso
  have hom := TC.rg_memOf h o h1
  by_cases ho4 : (decode (R.lt t o).reg).stage = 4
  · have hpo' := (h.retg c hc hs hm ((h.deck c hc hs).2.1 hm)).1 o hom ho4
    have hmo : (decode (R.lt t o).reg).mode ≠ 0 := by
      have := (h.group.2.1 o c hom hc ho4 hs).2.1; omega
    obtain ⟨a1, a2, -⟩ := TC.rg_decRec (h.sync.1 o c hom ho4 hc hs)
    rcases TC.rg_s4 h o hom hmo ho4 with ⟨-, er, -⟩ | ⟨-, -, hk6, hmv, -⟩
    · unfold IsMember at hom; omega
    · have heq : TC.mvP R.G (R.pos t c) (decode (R.lt t c).reg).dport = R.pos t c := by
        calc TC.mvP R.G (R.pos t c) (decode (R.lt t c).reg).dport
            = TC.mvP R.G (R.pos t o) (decode (R.lt t o).reg).dport := by rw [hpo', a2]
          _ = R.pos (t + 1) o := hmv.symm
          _ = R.pos t c := hpo
      rcases (h.deck c hc hs).2.1 hm with k4 | k5 | k6
      · exact h.tgt c hc hs (Or.inr (Or.inr (Or.inl k4))) heq
      · exact h.tgt c hc hs (Or.inr (Or.inr (Or.inr k5))) heq
      · exact hk6 (a1.trans k6)
  · obtain ⟨-, hm', -⟩ := TC.rg_nd h c hc hs hm o hom ho4
    unfold IsMember at hm'; omega

/-- A settled agent with no DFS-mode member in stage `DEC` at its node keeps its light. -/
theorem TC.rg_oview {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (o : Fin k)
    (ho : (R.lt t o).mem.data.val = 1)
    (hno : ∀ g, IsMember R t g → R.pos t g = R.pos t o → (decode (R.lt t g).reg).stage = 4 →
      (decode (R.lt t g).reg).mode ≠ 0) :
    viewOf (R.lt (t + 1) o) = viewOf (R.lt t o) := by
  have hsc := TC.rj_bd h o
  by_cases ha : o ∈ R.act t
  swap
  · rw [(R.hidle t o ha).2]
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t o ha (h.basic.1 o) (h.basic.2.1 o)
  have hst : stepSettled (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
      (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) =
      ⟨1, (viewOf (R.lt t o)).r, none⟩ := by
    unfold stepSettled
    simp only []
    split
    · rfl
    · rename_i g0 hg
      split_ifs with hc
      all_goals first
        | (exfalso
           have hmm := List.mem_of_mem_head? hg
           rw [List.mem_filter] at hmm
           simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc hmm
           obtain ⟨g, hpg, rfl⟩ := TC.rj_os R t o g0 (List.mem_cons_of_mem _ hmm.1)
           exact hno g ((TC.isMem_viewOf _).mp hmm.2.1.1) hpg hc.2 hmm.2.1.2)
        | rfl
  have hout' : out = ⟨1, (viewOf (R.lt t o)).r, none⟩ := by
    rw [← hout, ← hst]; simp only [step, show (viewOf (R.lt t o)).role = 1 from ho]
  subst hout'
  have e : decode (R.lt (t + 1) o).reg = decode (R.lt t o).reg := by
    rw [hdec]; exact TC.tk_fin_self (h.basic.1 o) hsc
  have hl : (R.lt (t + 1) o).label.getD 0 = (R.lt t o).label.getD 0 :=
    (TC.rm_lab R (t + 1) o).trans (TC.rm_lab R t o).symm
  have hr : (R.lt (t + 1) o).mem.data.val = (R.lt t o).mem.data.val := hrol.trans ho.symm
  unfold viewOf
  rw [hl, e, hr]

/-! ## `decideRet` reads only labels, roles, `par` and `pAt` -/

/-- The part of a view that `decideRet` reads of a member. -/
def TC.rgP (v : View) : View := ⟨v.lab, v.role, { par := v.r.par, pAt := v.r.pAt }⟩

theorem TC.rgP_role (v : View) : (TC.rgP v).role = v.role := rfl
theorem TC.rgP_par (v : View) : (TC.rgP v).r.par = v.r.par := rfl
theorem TC.rgP_pAt (v : View) : (TC.rgP v).r.pAt = v.r.pAt := rfl
theorem TC.rg_vr {D : ℕ} (m : AMem rootedDs D) : (viewOf m).r = decode m.reg := rfl
theorem TC.rg_vrole {D : ℕ} (m : AMem rootedDs D) : (viewOf m).role = m.mem.data.val := rfl

theorem TC.rg_dret_proj (o : View) (ms : List View) (mode carry G : ℕ) :
    decideRet o (ms.map TC.rgP) mode carry G = decideRet o ms mode carry G := by
  unfold decideRet
  simp only [List.filter_map, List.find?_map, Option.map_map, Option.isSome_map]
  rfl

theorem TC.rg_ms {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hi' : IsMember R (t + 1) i)
    (hS : ∀ j, (R.pos (t + 1) j = R.pos (t + 1) i ∧ IsMember R (t + 1) j) ↔
      (R.pos t j = R.pos t i ∧ IsMember R t j))
    (hF : ∀ j, R.pos t j = R.pos t i → IsMember R t j →
      TC.rgP (viewOf (R.lt (t + 1) j)) = TC.rgP (viewOf (R.lt t j)))
    (o : View) (mode carry G : ℕ) :
    decideRet o (TC.msAt R (t + 1) i) mode carry G = decideRet o (TC.msAt R t i) mode carry G := by
  rw [← TC.rg_dret_proj o (TC.msAt R (t + 1) i), ← TC.rg_dret_proj o (TC.msAt R t i)]
  have hp : ((TC.msAt R t i).map TC.rgP).Perm ((TC.msAt R (t + 1) i).map TC.rgP) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe]
    unfold TC.msAt
    rw [TC.rm_local_coe R t i isMem ((TC.isMem_viewOf _).mpr hi),
      TC.rm_local_coe R (t + 1) i isMem ((TC.isMem_viewOf _).mpr hi'), Multiset.map_map,
      Multiset.map_map]
    have hfs : Finset.univ.filter (fun j => R.pos (t + 1) j = R.pos (t + 1) i ∧
        isMem (viewOf (R.lt (t + 1) j)) = true) =
        Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ isMem (viewOf (R.lt t j)) = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, TC.isMem_viewOf]
      exact hS j
    rw [hfs]
    refine Multiset.map_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
      TC.isMem_viewOf] at hj
    exact (hF j hj.1 hj.2).symm
  have hu1 : ∀ v ∈ (TC.msAt R t i).map TC.rgP, ∀ w ∈ (TC.msAt R t i).map TC.rgP,
      v.lab = w.lab → v = w := by
    intro v hv w hw hl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
    obtain ⟨ja, -, -, rfl⟩ := TC.rm_member_at R t i a ha
    obtain ⟨jb, -, -, rfl⟩ := TC.rm_member_at R t i b hb
    have e1 := TC.rm_lab R t ja
    have e2 := TC.rm_lab R t jb
    change (viewOf (R.lt t ja)).lab = (viewOf (R.lt t jb)).lab at hl
    rw [R.hlab (show R.lab ja = R.lab jb by omega)]
  have hu2 : ∀ v ∈ (TC.msAt R t i).map TC.rgP, ∀ w ∈ (TC.msAt R t i).map TC.rgP,
      v.role = 3 → w.role = 3 → 0 < v.r.par → v.r.par = w.r.par → v.r.pAt = w.r.pAt → v = w := by
    intro v hv w hw h3v h3w hpv hpe hae
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
    obtain ⟨ja, -, -, rfl⟩ := TC.rm_member_at R t i a ha
    obtain ⟨jb, -, -, rfl⟩ := TC.rm_member_at R t i b hb
    simp only [TC.rgP_role, TC.rgP_par, TC.rgP_pAt, TC.rg_vr, TC.rg_vrole] at h3v h3w hpv hpe hae
    rw [TC.rj_help_uniq h (c1 := ja) (c2 := jb) h3v h3w hpv hpe hae]
  exact (TC.rj_dret_perm o hp hu1 hu2 mode carry G).symm

/-- When every member stays (`TC.RgStay`) and nobody joins, `decideRet` reads the same members. -/
theorem TC.rg_ms2 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hall : ∀ j, IsMember R t j → TC.RgStay R t j)
    (hnov : ∀ j, IsMember R (t + 1) j → IsMember R t j) (i : Fin k) (hi : IsMember R t i)
    (o : View) (mode carry G : ℕ) :
    decideRet o (TC.msAt R (t + 1) i) mode carry G = decideRet o (TC.msAt R t i) mode carry G := by
  have hpi := (hall i hi).2.1
  apply TC.rg_ms h i hi (hall i hi).1
  · intro j
    constructor
    · rintro ⟨hpj, hj'⟩
      have hj := hnov j hj'
      refine ⟨?_, hj⟩
      rw [← (hall j hj).2.1, hpj, hpi]
    · rintro ⟨hpj, hj⟩
      refine ⟨?_, (hall j hj).1⟩
      rw [(hall j hj).2.1, hpj, hpi]
  · intro j _ hj
    obtain ⟨-, -, hr, hpa, hpt⟩ := hall j hj
    show (⟨(viewOf (R.lt (t + 1) j)).lab, (R.lt (t + 1) j).mem.data.val,
        { par := (decode (R.lt (t + 1) j).reg).par, pAt := (decode (R.lt (t + 1) j).reg).pAt }⟩ :
        View) = ⟨(viewOf (R.lt t j)).lab, (R.lt t j).mem.data.val,
        { par := (decode (R.lt t j).reg).par, pAt := (decode (R.lt t j).reg).pAt }⟩
    rw [TC.rm_lab, TC.rm_lab, hr, hpa, hpt]

/-! ## The designee and the bounds of `decideRet` -/

theorem TC.rg_aux (ms : List View) (G : ℕ) (d : Option View) (hd : ∀ v, d = some v → v ∈ ms) :
    ((d.map (fun v => v.lab + 1)).getD 0 = 0 ∧ (if d.isSome then G - 1 else G) = G) ∨
    ∃ v ∈ ms, (d.map (fun v => v.lab + 1)).getD 0 = v.lab + 1 ∧
      (if d.isSome then G - 1 else G) = G - 1 := by
  cases d with
  | none => left; simp
  | some v => right; exact ⟨v, hd v rfl, by simp, by simp⟩

/-- `decideRet` designates nobody and keeps the group size, or designates a member read and drops
it from the group size. -/
theorem TC.rg_dret_ng (o : View) (ms : List View) (mode carry G : ℕ) :
    ((decideRet o ms mode carry G).new = 0 ∧ (decideRet o ms mode carry G).g' = G) ∨
    ∃ v ∈ ms, (decideRet o ms mode carry G).new = v.lab + 1 ∧
      (decideRet o ms mode carry G).g' = G - 1 := by
  unfold decideRet
  dsimp only
  by_cases h1 : 0 < (if mode == 1 then o.r.last else carry)
  · simp only [h1, ↓reduceIte]
    exact TC.rg_aux ms G _ (fun v hv => (List.mem_filter.mp (List.mem_of_find?_eq_some hv)).1)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (o.r.par == 0) = true
    · simp [h2]
    · simp only [h2]
      exact TC.rg_aux ms G _ (fun v hv => (List.mem_filter.mp (List.mem_of_find?_eq_some hv)).1)

/-- The record of `decideRet` needs no clamp when its inputs are bounded. -/
theorem TC.rg_dret_bd (o : View) (ms : List View) (mode carry G B : ℕ) (r : Reg) (h6 : 6 ≤ B)
    (hl : o.r.last ≤ B) (hc : carry ≤ B) (hp : o.r.pPort ≤ B) (hs : o.r.sib ≤ B) (hG : G ≤ B)
    (hms : ∀ v ∈ ms, v.lab + 1 ≤ B) :
    (decRec (withDec r (decideRet o ms mode carry G))).map (fun x => min x B) =
      decRec (withDec r (decideRet o ms mode carry G)) := by
  apply sh_map_min_self
  have hng := TC.rg_dret_ng o ms mode carry G
  have hnew : (decideRet o ms mode carry G).new ≤ B := by
    rcases hng with ⟨e, -⟩ | ⟨v, hv, e, -⟩
    · omega
    · rw [e]; exact hms v hv
  have hg : (decideRet o ms mode carry G).g' ≤ B := by
    rcases hng with ⟨-, e⟩ | ⟨-, -, -, e⟩ <;> omega
  have hrest : (decideRet o ms mode carry G).kind ≤ B ∧ (decideRet o ms mode carry G).port ≤ B ∧
      (decideRet o ms mode carry G).oreg.tick ≤ B ∧ (decideRet o ms mode carry G).head' ≤ B ∧
      (decideRet o ms mode carry G).mode' ≤ B ∧ (decideRet o ms mode carry G).carry' ≤ B := by
    unfold decideRet
    dsimp only
    split_ifs <;> (try simp) <;> omega
  intro x hx
  simp only [decRec, withDec, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## The Retrace group after one round -/

open Classical in
/-- The body of `RetGrpOk` at round `s` for a record at node `p` with the given fields. -/
def TC.RgB {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (s : ℕ) (p : Fin n)
    (dG dmode dcarry dhead dport dnew gsz mode carry head : ℕ) : Prop :=
  (∀ j, IsMember R s j → (decode (R.lt s j).reg).stage = 4 → R.pos s j = p) ∧
  (∀ j, IsMember R s j → (decode (R.lt s j).reg).stage ≠ 4 →
    ((decode (R.lt s j).reg).stage = 0 ∧
      (decode (R.lt s j).reg).gsz = dG ∧
      (decode (R.lt s j).reg).mode = dmode ∧
      (decode (R.lt s j).reg).carry = dcarry ∧
      (decode (R.lt s j).reg).head = dhead ∧
      R.pos s j = TC.mvP R.G p dport) ∨
    ((decode (R.lt s j).reg).stage = 0 ∧
      (decode (R.lt s j).reg).gsz = gsz ∧
      (decode (R.lt s j).reg).mode = mode ∧
      (decode (R.lt s j).reg).carry = carry ∧
      (decode (R.lt s j).reg).head = head ∧
      R.pos s j = p)) ∧
  (Finset.univ.filter (fun j => IsMember R s j ∧ R.lab j + 1 ≠ dnew)).card = dG

open Classical in
/-- **A kept Retrace record keeps `RetGrpOk`.** -/
theorem TC.rg_core {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (hs : (decode (R.lt t c).reg).stage = 4)
    (hm : (decode (R.lt t c).reg).mode ≠ 0)
    (hk : (decode (R.lt t c).reg).dkind = 4 ∨ (decode (R.lt t c).reg).dkind = 5 ∨
      (decode (R.lt t c).reg).dkind = 6) :
    TC.RgB R (t + 1) (R.pos t c) (decode (R.lt t c).reg).dG (decode (R.lt t c).reg).dmode
      (decode (R.lt t c).reg).dcarry (decode (R.lt t c).reg).dhead (decode (R.lt t c).reg).dport
      (decode (R.lt t c).reg).dnew (decode (R.lt t c).reg).gsz (decode (R.lt t c).reg).mode
      (decode (R.lt t c).reg).carry (decode (R.lt t c).reg).head := by
  obtain ⟨hG1, hG2, hG3⟩ := h.retg c hc hs hm hk
  have hnov := fun j hj => TC.rg_novac h c hc hm j hj
  have key : ∀ j, IsMember R t j →
      ((decode (R.lt (t + 1) j).reg).stage = 4 → IsMember R (t + 1) j →
        R.pos (t + 1) j = R.pos t c) ∧
      ((decode (R.lt (t + 1) j).reg).stage ≠ 4 → IsMember R (t + 1) j →
        ((decode (R.lt (t + 1) j).reg).stage = 0 ∧
          (decode (R.lt (t + 1) j).reg).gsz = (decode (R.lt t c).reg).dG ∧
          (decode (R.lt (t + 1) j).reg).mode = (decode (R.lt t c).reg).dmode ∧
          (decode (R.lt (t + 1) j).reg).carry = (decode (R.lt t c).reg).dcarry ∧
          (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t c).reg).dhead ∧
          R.pos (t + 1) j = TC.mvP R.G (R.pos t c) (decode (R.lt t c).reg).dport) ∨
        ((decode (R.lt (t + 1) j).reg).stage = 0 ∧
          (decode (R.lt (t + 1) j).reg).gsz = (decode (R.lt t c).reg).gsz ∧
          (decode (R.lt (t + 1) j).reg).mode = (decode (R.lt t c).reg).mode ∧
          (decode (R.lt (t + 1) j).reg).carry = (decode (R.lt t c).reg).carry ∧
          (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t c).reg).head ∧
          R.pos (t + 1) j = R.pos t c)) ∧
      (R.lab j + 1 ≠ (decode (R.lt t c).reg).dnew → IsMember R (t + 1) j) := by
    intro j hj
    by_cases hj4 : (decode (R.lt t j).reg).stage = 4
    · have hpj := hG1 j hj hj4
      have hmj : (decode (R.lt t j).reg).mode ≠ 0 := by
        have := (h.group.2.1 j c hj hc hj4 hs).2.1; omega
      obtain ⟨-, a2, a3, -, a5, a6, a7, a8⟩ := TC.rg_decRec (h.sync.1 j c hj hj4 hc hs)
      rcases TC.rg_s4 h j hj hmj hj4 with ⟨e, er, ep⟩ |
          ⟨-, -, -, hmv, ⟨hr1, hdn⟩ | ⟨er, -, hst, hg, hmd, hca, hhd⟩⟩
      · refine ⟨fun _ _ => ep.trans hpj, fun h4 _ => absurd (by rw [e]; exact hj4) h4, fun _ => ?_⟩
        unfold IsMember; rw [er]; exact hj
      · refine ⟨fun _ hm' => ?_, fun _ hm' => ?_, fun hne => absurd (hdn.trans a3) hne⟩ <;>
          (unfold IsMember at hm'; omega)
      · have hmv' : R.pos (t + 1) j = TC.mvP R.G (R.pos t c) (decode (R.lt t c).reg).dport := by
          rw [hmv, hpj, a2]
        refine ⟨fun h4 _ => absurd hst (by omega), fun _ _ => Or.inl ⟨hst, hg.trans a5,
          hmd.trans a7, hca.trans a8, hhd.trans a6, hmv'⟩, fun _ => ?_⟩
        unfold IsMember; rw [er]; exact hj
    · obtain ⟨-, hm', hpj, -, -, -, hg, hmd, hca, hhd, h04⟩ := TC.rg_nd h c hc hs hm j hj hj4
      refine ⟨fun h4 _ => ?_, fun h4 _ => ?_, fun _ => hm'⟩
      · rcases h04 with h0 | ⟨-, hpc⟩
        · omega
        · exact hpj.trans hpc
      · have h0 : (decode (R.lt (t + 1) j).reg).stage = 0 := by
          rcases h04 with h0 | ⟨h4', -⟩
          · exact h0
          · exact absurd h4' h4
        rcases hG2 j hj hj4 with ⟨-, g1, m1, c1, d1, p1⟩ | ⟨-, g1, m1, c1, d1, p1⟩
        · exact Or.inl ⟨h0, hg.trans g1, hmd.trans m1, hca.trans c1, hhd.trans d1, hpj.trans p1⟩
        · exact Or.inr ⟨h0, hg.trans g1, hmd.trans m1, hca.trans c1, hhd.trans d1, hpj.trans p1⟩
  refine ⟨fun j hj' h4 => (key j (hnov j hj')).1 h4 hj',
    fun j hj' h4 => (key j (hnov j hj')).2.1 h4 hj', ?_⟩
  have hcong : Finset.univ.filter (fun j => IsMember R (t + 1) j ∧
      R.lab j + 1 ≠ (decode (R.lt t c).reg).dnew) = Finset.univ.filter (fun j => IsMember R t j ∧
      R.lab j + 1 ≠ (decode (R.lt t c).reg).dnew) :=
    Finset.filter_congr (fun j _ => ⟨fun ⟨a, b⟩ => ⟨hnov j a, b⟩, fun ⟨a, b⟩ => ⟨(key j a).2.2 b, b⟩⟩)
  rw [hcong]
  exact hG3

/-- A Retrace member in stage `0` at the node of a Retrace record `c` holds `c`'s group fields. -/
theorem TC.rg_U {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (hs : (decode (R.lt t c).reg).stage = 4)
    (hm : (decode (R.lt t c).reg).mode ≠ 0) (i : Fin k) (hi : IsMember R t i)
    (hmi : (decode (R.lt t i).reg).mode ≠ 0) (hs0 : (decode (R.lt t i).reg).stage = 0)
    (hpc : R.pos t i = R.pos t c) :
    (decode (R.lt t i).reg).gsz = (decode (R.lt t c).reg).gsz ∧
    (decode (R.lt t i).reg).mode = (decode (R.lt t c).reg).mode ∧
    (decode (R.lt t i).reg).carry = (decode (R.lt t c).reg).carry ∧
    (decode (R.lt t i).reg).head = (decode (R.lt t c).reg).head := by
  have hk := (h.deck c hc hs).2.1 hm
  rcases (h.retg c hc hs hm hk).2.1 i hi (by omega) with ⟨-, -, hmd, -, -, hpt⟩ |
      ⟨-, hg, hmd, hca, hhd, -⟩
  · exfalso
    rcases hk with k4 | k5 | k6
    · exact h.tgt c hc hs (Or.inr (Or.inr (Or.inl k4))) (hpt.symm.trans hpc)
    · exact h.tgt c hc hs (Or.inr (Or.inr (Or.inr k5))) (hpt.symm.trans hpc)
    · have := (h.rstop c hc hs hm k6).2.1; omega
  · exact ⟨hg, hmd, hca, hhd⟩

/-- A fresh Retrace decision with no Retrace record anywhere: every member stands undecided at the
decider's node. -/
theorem TC.rg_hat {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hs0 : (decode (R.lt t i).reg).stage = 0)
    (hm : (decode (R.lt t i).reg).mode ≠ 0)
    (hcnt : (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
      (isMem (viewOf (R.lt t j)) && [0, 4].contains (viewOf (R.lt t j)).r.stage) = true)).card =
      (decode (R.lt t i).reg).gsz)
    (hF1 : ¬ ∃ c, IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧
      (decode (R.lt t c).reg).mode ≠ 0)
    (o : Fin k) (ho1 : (R.lt t o).mem.data.val = 1) (hpo : R.pos t o = R.pos t i) :
    ∀ j, IsMember R t j → R.pos t j = R.pos t i ∧ (decode (R.lt t j).reg).stage = 0 ∧
      (decode (R.lt t j).reg).mode ≠ 0 ∧
      (decode (R.lt t j).reg).gsz = (decode (R.lt t i).reg).gsz ∧
      (decode (R.lt t j).reg).mode = (decode (R.lt t i).reg).mode ∧
      (decode (R.lt t j).reg).carry = (decode (R.lt t i).reg).carry ∧
      (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head := by
  have hF2 : ∀ c, IsMember R t c → (decode (R.lt t c).reg).stage = 4 →
      (decode (R.lt t c).reg).mode ≠ 0 → R.pos t c ≠ R.pos t i :=
    fun c hc hcs hcm _ => hF1 ⟨c, hc, hcs, hcm⟩
  intro j hj
  obtain ⟨hpj, hj4⟩ : R.pos t j = R.pos t i ∧ (decode (R.lt t j).reg).stage ≠ 4 := by
    rcases TC.rj_co h i hi hs0 hm hcnt hF2 j hj with hh | hP
    · exact hh
    · exact (TC.st_pendR R h j hP i hi hm hs0 hF2 o ho1 hpo).elim
  have hi4 : (decode (R.lt t i).reg).stage ≠ 4 := by omega
  obtain ⟨hg, hmd, -, hca⟩ := h.group.1 j i hj hi hj4 hi4
  have hhd := h.shape.2.2.2.2.2.2.1 i j hi hj hm hi4 hj4
  have hmj : (decode (R.lt t j).reg).mode ≠ 0 := by omega
  have hs0j := (h.shape.2.2.2.2.2.1 j hj hmj).resolve_right hj4
  exact ⟨hpj, hs0j, hmj, hg, hmd, hca, hhd.symm⟩

open Classical in
/-- **A first Retrace decision** (no Retrace record at `t`): `RetGrpOk` for the fresh record. -/
theorem TC.rg_f2 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hs0 : (decode (R.lt t i).reg).stage = 0)
    (hm : (decode (R.lt t i).reg).mode ≠ 0)
    (hat : ∀ j, IsMember R t j → R.pos t j = R.pos t i ∧ (decode (R.lt t j).reg).stage = 0 ∧
      (decode (R.lt t j).reg).mode ≠ 0 ∧
      (decode (R.lt t j).reg).gsz = (decode (R.lt t i).reg).gsz ∧
      (decode (R.lt t j).reg).mode = (decode (R.lt t i).reg).mode ∧
      (decode (R.lt t j).reg).carry = (decode (R.lt t i).reg).carry ∧
      (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head)
    (o0 : Fin k)
    (hrec : decRec (decode (R.lt (t + 1) i).reg) =
      (decRec (withDec (decode (R.lt t i).reg) (decideRet (viewOf (R.lt t o0)) (TC.msAt R t i)
        (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry
        (decode (R.lt t i).reg).gsz))).map (fun x => min x (k + D + 8))) :
    TC.RgB R (t + 1) (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dG
      (decode (R.lt (t + 1) i).reg).dmode (decode (R.lt (t + 1) i).reg).dcarry
      (decode (R.lt (t + 1) i).reg).dhead (decode (R.lt (t + 1) i).reg).dport
      (decode (R.lt (t + 1) i).reg).dnew (decode (R.lt (t + 1) i).reg).gsz
      (decode (R.lt (t + 1) i).reg).mode (decode (R.lt (t + 1) i).reg).carry
      (decode (R.lt (t + 1) i).reg).head := by
  obtain ⟨-, hp2, -, hgi, hmdi, hcai, hhdi, -, -⟩ := TC.rg_s0 h i hi hm hs0
  have hnov := fun j hj => TC.rg_novac h i hi hm j hj
  have hmem2 : ∀ j, IsMember R t j → IsMember R (t + 1) j := by
    intro j hj
    obtain ⟨-, hs0j, hmj, -⟩ := hat j hj
    have := (TC.rg_s0 h j hj hmj hs0j).1
    unfold IsMember at hj ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj' _
    have hj := hnov j hj'
    obtain ⟨hpj, hs0j, hmj, -⟩ := hat j hj
    rw [(TC.rg_s0 h j hj hmj hs0j).2.1, hpj, hp2]
  · intro j hj' hj4'
    have hj := hnov j hj'
    obtain ⟨hpj, hs0j, hmj, hgj, hmdj, hcaj, hhdj⟩ := hat j hj
    obtain ⟨-, hpj', h04, hg', hmd', hca', hhd', -, -⟩ := TC.rg_s0 h j hj hmj hs0j
    right
    refine ⟨h04.resolve_right hj4', by rw [hg', hgj, hgi], by rw [hmd', hmdj, hmdi],
      by rw [hca', hcaj, hcai], by rw [hhd', hhdj, hhdi], by rw [hpj', hpj, hp2]⟩
  · have hcard := h.group.2.2.2 (fun j hj => by have := (hat j hj).2.1; omega) i hi
    have hgB : (decode (R.lt t i).reg).gsz ≤ k + D + 8 := TC.rj_bd h i _ (by simp [Reg.toList])
    generalize hd : decideRet (viewOf (R.lt t o0)) (TC.msAt R t i) (decode (R.lt t i).reg).mode
      (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz = d at hrec
    simp only [decRec, withDec, List.map_cons, List.map_nil, List.cons.injEq] at hrec
    obtain ⟨-, -, r3, -, r5, -⟩ := hrec
    rw [r5]
    rcases TC.rg_dret_ng (viewOf (R.lt t o0)) (TC.msAt R t i) (decode (R.lt t i).reg).mode
        (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz with ⟨n0, g0⟩ | ⟨v, hv, nv, gv⟩
    · rw [hd] at n0 g0
      rw [g0, min_eq_left hgB, ← hcard]
      refine congrArg Finset.card (Finset.filter_congr (fun j _ => ?_))
      rw [r3, n0]
      constructor
      · rintro ⟨a, -⟩; exact hnov j a
      · intro a; exact ⟨hmem2 j a, by omega⟩
    · obtain ⟨j0, hj0, -, rfl⟩ := TC.rm_member_at R t i v hv
      rw [hd] at nv gv
      rw [TC.rm_lab] at nv
      have hl0 := R.hlabk j0
      have hj0c : j0 ∈ Finset.univ.filter (fun j => IsMember R t j) := by simp [hj0]
      rw [gv, min_eq_left (by omega), ← hcard, ← Finset.card_erase_of_mem hj0c]
      refine congrArg Finset.card ?_
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      rw [r3, nv, min_eq_left (by omega)]
      constructor
      · rintro ⟨a, b⟩; exact ⟨fun e => b (by rw [e]), hnov j a⟩
      · rintro ⟨a, b⟩; exact ⟨hmem2 j b, fun e => a (R.hlab (by omega))⟩

/-- **`RetGrpOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1`. The Retrace group count and co-location (clause 24). -/
theorem TC.retGrp_succ_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.RetGrpOk R (t + 1) := by
  intro i hi' hs' hm' hk'
  have hi1 : (R.lt t i).mem.data.val ≠ 1 := fun h1 => hm' (TC.rj_set_mem h i h1 hi')
  have hi := TC.rg_memOf h i hi1
  show TC.RgB R (t + 1) (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dG
      (decode (R.lt (t + 1) i).reg).dmode (decode (R.lt (t + 1) i).reg).dcarry
      (decode (R.lt (t + 1) i).reg).dhead (decode (R.lt (t + 1) i).reg).dport
      (decode (R.lt (t + 1) i).reg).dnew (decode (R.lt (t + 1) i).reg).gsz
      (decode (R.lt (t + 1) i).reg).mode (decode (R.lt (t + 1) i).reg).carry
      (decode (R.lt (t + 1) i).reg).head
  rcases TC.rj_mem h i hi with ⟨e, -, hp⟩ | h1' | ⟨-, hm0⟩ | ⟨-, -, -, -, -, -, hs0', -⟩ |
      ⟨hm0, hs0, -, hp, o0, ho01, hpo0, hcnt, -, -, hrec⟩
  · rw [e] at hs' hm' hk' ⊢
    rw [hp]
    exact TC.rg_core h i hi hs' hm' hk'
  · exfalso; unfold IsMember at hi'; omega
  · exact absurd hm0 hm'
  · omega
  · obtain ⟨-, hp2, -, hg, hmd, hca, hhd, -, -⟩ := TC.rg_s0 h i hi hm0 hs0
    by_cases hF1 : ∃ c, IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧
        (decode (R.lt t c).reg).mode ≠ 0
    · obtain ⟨c, hc, hcs, hcm⟩ := hF1
      have hck := (h.deck c hc hcs).2.1 hcm
      have hpc : R.pos t i = R.pos t c := TC.rg_fresh_at h c hc hcs hcm i hi hm0 hs0 hs'
      obtain ⟨u1, u2, u3, u4⟩ := TC.rg_U h c hc hcs hcm i hi hm0 hs0 hpc
      obtain ⟨-, r2, r3, -, r5, r6, r7, r8⟩ :=
        TC.rg_decRec (TC.st_kr R h c hc hcs i ⟨hi, hm0, hs0⟩ hs' hi')
      rw [hp2, hpc, ← r2, ← r3, ← r5, ← r6, ← r7, ← r8, hg, hmd, hca, hhd, u1, u2, u3, u4]
      exact TC.rg_core h c hc hcs hcm hck
    · exact TC.rg_f2 h i hi hs0 hm0 (TC.rg_hat h i hi hs0 hm0 hcnt hF1 o0 ho01 hpo0) o0 hrec

/-- **`RetRecOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1`. A Retrace record is decideRet of the owner at its node (clause 25). -/
theorem TC.retRec_succ_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.RetRecOk R (t + 1) := by
  rintro i o hi' hs' hm' ⟨z', hz'm, hz's, hz'p⟩ hpo' ho1'
  have hi1 : (R.lt t i).mem.data.val ≠ 1 := fun h1 => hm' (TC.rj_set_mem h i h1 hi')
  have hi := TC.rg_memOf h i hi1
  rcases TC.rj_mem h i hi with ⟨e, -, hp⟩ | h1' | ⟨-, hm0⟩ | ⟨-, -, -, -, -, -, hs0', -⟩ |
      ⟨hm0, hs0, -, hp, o0, ho01, hpo0, hcnt, -, -, hrec⟩
  · -- a kept record
    rw [e] at hs' hm'
    have hk := (h.deck i hi hs').2.1 hm'
    have hnov := fun j hj => TC.rg_novac h i hi hm' j hj
    have hzm := hnov z' hz'm
    obtain ⟨hz0, hpz⟩ : (decode (R.lt t z').reg).stage = 0 ∧ R.pos t z' = R.pos t i := by
      by_cases hz4 : (decode (R.lt t z').reg).stage = 4
      · exfalso
        have hpz := (h.retg i hi hs' hm' hk).1 z' hzm hz4
        have hmz : (decode (R.lt t z').reg).mode ≠ 0 := by
          have := (h.group.2.1 z' i hzm hi hz4 hs').2.1; omega
        obtain ⟨a1, a2, -⟩ := TC.rg_decRec (h.sync.1 z' i hzm hz4 hi hs')
        rcases TC.rg_s4 h z' hzm hmz hz4 with ⟨ez, -, -⟩ | ⟨-, -, hk6, hmv, -⟩
        · rw [ez] at hz's; omega
        · have heq : TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport = R.pos t i := by
            calc TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport
                = TC.mvP R.G (R.pos t z') (decode (R.lt t z').reg).dport := by rw [hpz, a2]
              _ = R.pos (t + 1) z' := hmv.symm
              _ = R.pos (t + 1) i := hz'p
              _ = R.pos t i := hp
          rcases hk with k4 | k5 | k6
          · exact h.tgt i hi hs' (Or.inr (Or.inr (Or.inl k4))) heq
          · exact h.tgt i hi hs' (Or.inr (Or.inr (Or.inr k5))) heq
          · exact hk6 (a1.trans k6)
      · obtain ⟨hs0, -, hpz, -⟩ := TC.rg_nd h i hi hs' hm' z' hzm hz4
        exact ⟨hs0, hpz.symm.trans (hz'p.trans hp)⟩
    have hall := TC.rg_allStay h i hi hs' hm' z' hzm hz0 hpz
    obtain ⟨ho1, hpo⟩ := TC.rg_set0 h i hi hs' hm' o ho1' (hpo'.trans hp)
    have hov := TC.rg_oview h o ho1 (fun g hg _ hg4 => by
      have := (h.group.2.1 g i hg hi hg4 hs').2.1; omega)
    rw [e, hov, TC.rg_ms2 h hall hnov i hi]
    exact h.retr i o hi hs' hm' ⟨z', hzm, hz0, hpz⟩ hpo ho1
  · exfalso; unfold IsMember at hi'; omega
  · exact absurd hm0 hm'
  · omega
  · -- a fresh record
    obtain ⟨-, hp2, -, hg, hmd, hca, -, -, -⟩ := TC.rg_s0 h i hi hm0 hs0
    by_cases hF1 : ∃ c, IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧
        (decode (R.lt t c).reg).mode ≠ 0
    · obtain ⟨c, hc, hcs, hcm⟩ := hF1
      have hpc : R.pos t i = R.pos t c := TC.rg_fresh_at h c hc hcs hcm i hi hm0 hs0 hs'
      obtain ⟨u1, u2, u3, -⟩ := TC.rg_U h c hc hcs hcm i hi hm0 hs0 hpc
      have hall := TC.rg_allStay h c hc hcs hcm i hi hs0 hpc
      have hnov := fun j hj => TC.rg_novac h c hc hcm j hj
      obtain ⟨ho1, hpo⟩ := TC.rg_set0 h c hc hcs hcm o ho1' (hpo'.trans (hp.trans hpc))
      have hov := TC.rg_oview h o ho1 (fun g hg _ hg4 => by
        have := (h.group.2.1 g c hg hc hg4 hcs).2.1; omega)
      have hkr := TC.st_kr R h c hc hcs i ⟨hi, hm0, hs0⟩ hs' hi'
      rw [← hkr, TC.rj_withDec_rec _ (decode (R.lt t c).reg), hov, TC.rg_ms2 h hall hnov i hi,
        TC.rj_dret_eq h _ hc hi hpc, hg, hmd, hca, u1, u2, u3]
      exact h.retr c o hc hcs hcm ⟨i, hi, hs0, hpc⟩ hpo ho1
    · have hat := TC.rg_hat h i hi hs0 hm0 hcnt hF1 o0 ho01 hpo0
      have hnov := fun j hj => TC.rg_novac h i hi hm0 j hj
      have hall : ∀ j, IsMember R t j → TC.RgStay R t j := by
        intro j hj
        obtain ⟨-, hs0j, hmj, -⟩ := hat j hj
        obtain ⟨hr, hpj, -, -, -, -, -, hpa, hpt⟩ := TC.rg_s0 h j hj hmj hs0j
        exact ⟨by unfold IsMember; rw [hr]; exact hj, hpj, hr, hpa, hpt⟩
      have ho1 : (R.lt t o).mem.data.val = 1 := by
        by_contra hne
        have hom := TC.rg_memOf h o hne
        have := (hall o hom).2.2.1
        unfold IsMember at hom; omega
      have hpo : R.pos t o = R.pos t i := (TC.st_srun R h o ho1).1.symm.trans (hpo'.trans hp2)
      have hoo : o0 = o := TC.rj_set_uniq h ho01 ho1 (hpo0.trans hpo.symm)
      rw [hoo] at hrec
      have hov := TC.rg_oview h o ho1 (fun g hg _ hg4 => absurd hg4 (by
        have := (hat g hg).2.1; omega))
      have hsc := TC.rj_bd h i
      have hso := TC.rj_bd h o
      rw [hrec, TC.rj_withDec_rec (decode (R.lt (t + 1) i).reg) (decode (R.lt t i).reg), hov,
        TC.rg_ms2 h hall hnov i hi, hg, hmd, hca]
      refine TC.rg_dret_bd _ _ _ _ _ _ _ (by omega)
        (hso (decode (R.lt t o).reg).last (by simp [Reg.toList]))
        (hsc (decode (R.lt t i).reg).carry (by simp [Reg.toList]))
        (hso (decode (R.lt t o).reg).pPort (by simp [Reg.toList]))
        (hso (decode (R.lt t o).reg).sib (by simp [Reg.toList]))
        (hsc (decode (R.lt t i).reg).gsz (by simp [Reg.toList])) ?_
      intro v hv
      obtain ⟨j, -, -, rfl⟩ := TC.rm_member_at R t i v hv
      rw [TC.rm_lab]
      have := R.hlabk j
      omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
