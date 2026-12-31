module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroInv

@[expose] public section

/-!
# Runs of `rootedRule`: one Retrace step in `O(1)` epochs (hub task 3446 split)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (time of a Retrace step), Alg. 6, for `rootedRule` | `rootedRule_retraceStep` | PROVED (with `E = 2`; reads `MacroInv` only as the hypothesis of the statement; the free retrace target comes from the traversal certificate `TC.Cert` via `MO.cert_from` (#3458 route); rests on the open pieces of the `MacroInv` import chain) |
| (helper) a designated retrace helper's target holds no settled agent, from `TC.Cert` (`OwnTree` I1/I2, `HomesOk`, `BasicOk`) | `RS.target_free_cert` | PROVED |
| (helper) owner choice of a member: minimum label among the settled agents at the node | `RS.foldl_min_mem`, `RS.owner_find`, `RS.owner_isSome` | PROVED |
| (helper) the retrace decision (`decideRet`): kind and mode, port and group size are the same for every member, a matching helper designates itself | `RS.prd`, `RS.decideRet_kind`, `RS.decideRet_port`, `RS.decideRet_g`, `RS.decideRet_new` | PROVED |
| (helper) one activation of a Retrace member: decide, wait in `DEC`, execute, wait in `ARR`; a settled agent ignores a Retrace group | `RS.sm_dec`, `RS.sm_wait4`, `RS.sm_exec`, `RS.sm_wait0`, `RS.exec_settle`, `RS.exec_go`, `RS.stepSettled_idle` | PROVED |
| (helper) register bound along every run, `finish` leaves an unchanged register unchanged | `RS.run_regOk`, `RS.finish_self`, `RS.clamp_f`, `RS.finish_f` | PROVED |
| (helper) member states A (`ARR` at `x`), B (`DEC` at `x`), C (arrived at `y`), D (dropped) and the invariant | `RS.Par`, `RS.Setup`, `RS.SA`, `RS.SB`, `RS.SC`, `RS.SD`, `RS.Ph`, `RS.trans_A`, `RS.trans_Bw`, `RS.trans_Bx`, `RS.trans_C`, `RS.mstep`, `RS.ph_step`, `RS.ph_run` | PROVED |
| (helper) no member left at `x`: a barrier is entered or all agents are settled | `RS.finish_step` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.

Proof. Fix the barrier `t`, its node `x`, the members (role `2`/`3`), the group size `G`, the
mode `m ≠ 0` and the carried pointer `c` (clause C2 of `MacroInv R t`), and the settled agent of
minimum label at `x` (clause C4 gives one). Settled agents never act on a group whose mode is not
`0`, so they keep their light and place; every member is in state A (unchanged, `ARR` at `x`),
B (`DEC` at `x`, the decision recorded), C (arrived at the destination `y`, `ARR`, group size
`G'`) or D (settled away from `x`), and while some member is in A all are in A or B (`RS.Ph`).
A member in A counts `G` members in stages `[0, 4]` at `x` and picks the same owner, so it records
`decideRet` with the same kind, port `P` and group size `G'` as every other member; a matching
helper designates itself. A member in B waits while a member is in A; otherwise C5 excludes the
stop decision, C6 makes `P` a valid port to a node `y ≠ x`, and `execute` takes it to `y` (as a
member in C, or settled in D when designated). A member in C waits: while a designated helper is
still at `x` no settled agent stands on `y` (`RS.target_free_cert`), and otherwise fewer than `G'`
members have arrived. So after one epoch no member is in A, after two every member is in C or D;
at the first round with no member at `x` the previous round had a member in `DEC` (no barrier)
and the current one is a barrier at `y` or has every agent settled (`RS.finish_step`). The
register cap `kk + D + 8` of `finish` leaves every recorded field unchanged (`RS.run_regOk`).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem RS.foldl_min_mem : ∀ (l : List ℕ) (a : ℕ), l.foldl min a = a ∨ l.foldl min a ∈ l
  | [], a => Or.inl rfl
  | b :: l, a => by
    rcases RS.foldl_min_mem l (min a b) with h | h
    · simp only [List.foldl_cons, h]
      rcases min_choice a b with h' | h'
      · exact Or.inl h'
      · rw [h']; exact Or.inr (by simp)
    · exact Or.inr (by simp only [List.foldl_cons]; exact List.mem_cons_of_mem _ h)

theorem RS.owner_find (L : List View) (me o : View) (ho : o ∈ L)
    (hmin : ∀ v ∈ L, o.lab ≤ v.lab ∧ (v.lab = o.lab → v = o)) :
    L.find? (fun v => v.lab == (L.map (·.lab)).foldl min ((L.headD me).lab)) = some o := by
  set a := (L.map (·.lab)).foldl min ((L.headD me).lab) with ha
  have h1 : a ≤ o.lab := (foldl_min_le _ _).2 _ (List.mem_map_of_mem ho)
  have hne : L ≠ [] := List.ne_nil_of_mem ho
  have h2 : o.lab ≤ a := by
    rcases RS.foldl_min_mem (L.map (·.lab)) ((L.headD me).lab) with h | h
    · rw [← ha] at h
      rw [h]
      obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil hne
      subst hw
      exact (hmin w (by simp)).1
    · rw [← ha] at h
      obtain ⟨w, hw, hwa⟩ := List.mem_map.mp h
      rw [← hwa]; exact (hmin w hw).1
  have hsome : (L.find? (fun v => v.lab == a)).isSome := by
    rw [List.find?_isSome]; exact ⟨o, ho, by simp; omega⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
  rw [hw]
  have hwm := List.mem_of_find?_eq_some hw
  have hwp := List.find?_some hw
  simp at hwp
  rw [(hmin w hwm).2 (by omega)]

theorem RS.owner_isSome (L : List View) (me : View) (hne : L ≠ []) :
    (L.find? (fun v => v.lab == (L.map (·.lab)).foldl min ((L.headD me).lab))).isSome := by
  rw [List.find?_isSome]
  rcases RS.foldl_min_mem (L.map (·.lab)) ((L.headD me).lab) with h | h
  · obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil hne
    subst hw
    exact ⟨w, by simp, by simp at h ⊢; omega⟩
  · obtain ⟨w, hw, hwa⟩ := List.mem_map.mp h
    exact ⟨w, hw, by simp [hwa]⟩

/-- The helper predicate of a retrace decision. -/
def RS.prd (o : View) (mode carry : ℕ) (h : View) : Bool :=
  if 0 < (if mode == 1 then o.r.last else carry) then
    h.r.par == o.lab + 1 && h.r.pAt == (if mode == 1 then o.r.last else carry) - 1
  else h.lab + 1 == o.r.par

theorem RS.prd_congr (o : View) (mode carry : ℕ) {v w : View} (h1 : v.lab = w.lab)
    (h2 : v.r.par = w.r.par) (h3 : v.r.pAt = w.r.pAt) : RS.prd o mode carry v = RS.prd o mode carry w := by
  simp only [RS.prd, h1, h2, h3]

theorem RS.decideRet_port (o : View) (ms : List View) (mode carry G : ℕ) :
    (decideRet o ms mode carry G).port = (decideRet o [] mode carry G).port := by
  simp only [decideRet]; split_ifs <;> rfl

theorem RS.decideRet_kind (o : View) (ms : List View) (mode carry G : ℕ) :
    ((decideRet o ms mode carry G).kind = 4 ∧ (decideRet o ms mode carry G).mode' = 1) ∨
    ((decideRet o ms mode carry G).kind = 5 ∧ (decideRet o ms mode carry G).mode' = 2) ∨
    (decideRet o ms mode carry G).kind = 6 := by
  simp only [decideRet]; split_ifs <;> simp

theorem RS.find_filter_isSome (p q : View → Bool) (l : List View) :
    ((l.filter q).find? p).isSome = l.any (fun h => q h && p h) := by
  rw [Bool.eq_iff_iff]
  simp only [List.find?_isSome, List.any_eq_true, List.mem_filter, Bool.and_eq_true, and_assoc]

theorem RS.decideRet_g (o : View) (ms : List View) (mode carry G : ℕ) :
    (decideRet o ms mode carry G).g' =
      if ms.any (fun h => h.role == 3 && RS.prd o mode carry h) then G - 1 else G := by
  simp only [decideRet, RS.prd, RS.find_filter_isSome]
  split_ifs <;> simp_all

theorem RS.decideRet_new (o me : View) (rest : List View) (mode carry G : ℕ) (hr : me.role = 3)
    (hp : RS.prd o mode carry me = true) :
    (decideRet o (me :: rest) mode carry G).new = me.lab + 1 := by
  simp only [RS.prd] at hp
  simp only [decideRet]
  split_ifs at hp ⊢ <;> simp_all

theorem RS.stepSettled_idle (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : ∀ v ∈ os, isMem v = true → v.r.mode ≠ 0) : stepSettled deg revN me os = ⟨1, me.r, none⟩ := by
  unfold stepSettled
  simp only
  split
  · rfl
  · rename_i g0 hg
    have hmem := List.mem_filter.mp (List.mem_of_mem_head? hg)
    simp only [Bool.and_eq_true, beq_iff_eq] at hmem
    exact absurd hmem.2.1.2 (h g0 hmem.1 hmem.2.1.1)

theorem RS.sm_dec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (o : View)
    (hst : me.r.stage = 0) (hm : me.r.mode ≠ 0) (ho : o ∈ me :: os) (hor : o.role = 1)
    (hmin : ∀ v ∈ me :: os, v.role = 1 → o.lab ≤ v.lab ∧ (v.lab = o.lab → v = o))
    (hcnt : (((me :: os).filter isMem).filter (fun v => [0, 4].contains v.r.stage)).length =
      me.r.gsz) :
    stepMember deg revN me os = ⟨me.role, withDec me.r (decideRet o ((me :: os).filter isMem)
      me.r.mode me.r.carry me.r.gsz), none⟩ := by
  have hf := RS.owner_find ((me :: os).filter (fun v => v.role == 1)) me o
    (List.mem_filter.mpr ⟨ho, by simp [hor]⟩)
    (fun v hv => by
      have := List.mem_filter.mp hv
      exact hmin v this.1 (by simpa using this.2))
  have h0 : (me.r.mode == 0) = false := by simp [hm]
  simp only [stepMember, h0, hf, hst, hcnt]
  simp

theorem RS.sm_exec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 4) (hm : me.r.mode ≠ 0) (hown : ∃ v ∈ os, v.role = 1)
    (h0 : ∀ v ∈ os, isMem v = true → v.r.stage ≠ 0) :
    stepMember deg revN me os = execute me := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (RS.owner_isSome ((me :: os).filter
    (fun v => v.role == 1)) me (by
      obtain ⟨v, hv, hr⟩ := hown
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hv, by simp [hr]⟩)))
  have hm0 : (me.r.mode == 0) = false := by simp [hm]
  have he : (((me :: os).filter isMem).filter (fun v => [0].contains v.r.stage)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    rcases List.mem_cons.mp (List.mem_filter.mp hv).1 with rfl | hv'
    · simp [hst]
    · simp [h0 v hv' (List.mem_filter.mp hv).2]
  simp only [stepMember, hm0, hw, hst, he]
  simp

theorem RS.sm_wait4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 4) (hm : me.r.mode ≠ 0) (h0 : ∃ v ∈ os, isMem v = true ∧ v.r.stage = 0) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ := by
  have hm0 : (me.r.mode == 0) = false := by simp [hm]
  have he : (((me :: os).filter isMem).filter (fun v => [0].contains v.r.stage)).isEmpty = false := by
    obtain ⟨v, hv, hi, hs⟩ := h0
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨v, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hv, hi⟩,
      by simp [hs]⟩⟩
  simp only [stepMember, hm0, hst, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte]

theorem RS.sm_wait0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 0) (hm : me.r.mode ≠ 0)
    (hw : (∀ v ∈ me :: os, v.role ≠ 1) ∨
      (((me :: os).filter isMem).filter (fun v => [0, 4].contains v.r.stage)).length ≠ me.r.gsz) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ := by
  have hm0 : (me.r.mode == 0) = false := by simp [hm]
  simp only [stepMember, hm0, hst, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rename_i o ho
    rcases hw with hw | hw
    · exfalso
      have := List.mem_filter.mp (List.mem_of_find?_eq_some ho)
      exact hw o this.1 (by simpa using this.2)
    · have hb : ((((me :: os).filter isMem).filter (fun v => [0, 4].contains v.r.stage)).length
          == me.r.gsz) = false := by simpa using hw
      simp only [hb, Bool.false_eq_true, ↓reduceIte]

theorem RS.exec_settle (me : View) (hk : me.r.dkind = 4 ∨ me.r.dkind = 5)
    (hn : me.lab + 1 = me.r.dnew) : execute me = ⟨1, homeOnly me.r, some me.r.dport⟩ := by
  have h1 : (me.r.dkind == 1) = false := by rcases hk with h | h <;> simp [h]
  have h6 : (me.r.dkind == 6) = false := by rcases hk with h | h <;> simp [h]
  simp [execute, h1, h6, hn]

theorem RS.exec_go (me : View) (hk : me.r.dkind = 4 ∨ me.r.dkind = 5)
    (hn : me.lab + 1 ≠ me.r.dnew) : execute me = ⟨me.role, clearDec (clearScout { me.r with
      stage := 0, gsz := me.r.dG, head := me.r.dhead, mode := me.r.dmode,
      carry := me.r.dcarry }), some me.r.dport⟩ := by
  have h1 : (me.r.dkind == 1) = false := by rcases hk with h | h <;> simp [h]
  have h6 : (me.r.dkind == 6) = false := by rcases hk with h | h <;> simp [h]
  simp [execute, h1, h6, hn]

theorem RS.clamp_f (B : ℕ) (r : Reg) :
    (Reg.clamp B r).stage = min r.stage B ∧ (Reg.clamp B r).gsz = min r.gsz B ∧
    (Reg.clamp B r).mode = min r.mode B ∧ (Reg.clamp B r).par = min r.par B ∧
    (Reg.clamp B r).pAt = min r.pAt B ∧ (Reg.clamp B r).dkind = min r.dkind B ∧
    (Reg.clamp B r).dport = min r.dport B ∧ (Reg.clamp B r).dnew = min r.dnew B ∧
    (Reg.clamp B r).dG = min r.dG B ∧ (Reg.clamp B r).dmode = min r.dmode B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem RS.finish_f (D k : ℕ) (r : Reg) :
    (finish D k r).stage = min r.stage (k + D + 8) ∧ (finish D k r).gsz = min r.gsz (k + D + 8) ∧
    (finish D k r).mode = min r.mode (k + D + 8) := by
  obtain ⟨f1, f2, f3, -⟩ := RS.clamp_f (k + D + 8) { r with kk := k }
  exact ⟨f1, f2, f3⟩

theorem RS.finish_self {k D : ℕ} {r : Reg} (hk : r.kk = k) (h : ∀ x ∈ r.toList, x ≤ k + D + 8) :
    finish D k r = r := by
  unfold finish
  have : { r with kk := k } = r := by rw [← hk]
  rw [this]
  exact clamp_eq_self h

/-! ## Run helpers (as in `ProbePhase.lean`) -/

theorem RS.card_coLights_succ_le {n k : ℕ} {L : Type*} (pos : Fin k → Fin n) (lt : Fin k → L)
    (i : Fin k) : Multiset.card (coLights pos lt i) + 1 ≤ k := by
  have hsub : (Finset.univ.filter fun a => a ≠ i ∧ pos a = pos i) ⊆ Finset.univ.erase i := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_erase.2 ⟨ha.1, Finset.mem_univ a⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [coLights, Multiset.card_map, Finset.card_val]
  omega

theorem RS.regOk_of_reg_eq {k D : ℕ} {m m' : AMem rootedDs D} (h : m'.reg = m.reg)
    (hm : RegOk k D m) : RegOk k D m' := by
  unfold RegOk
  rw [h]
  exact hm

theorem RS.run_regOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) :
    ∀ t i, RegOk k D (R.lt t i) := by
  intro t
  induction t with
  | zero =>
    intro i
    exact RS.regOk_of_reg_eq (m := { rootedInit D with label := some (R.lab i) })
      (by rw [R.hlt0 i]) (rootedInit_regOk k D (some (R.lab i)))
  | succ t ih =>
    intro i
    by_cases h : i ∈ R.act t
    · exact RS.regOk_of_reg_eq (by rw [(R.hact t i h).2])
        (rootedRule_regOk (ih i) (RS.card_coLights_succ_le _ _ i))
    · exact RS.regOk_of_reg_eq (by rw [(R.hidle t i h).2]) (ih i)

def RS.revN {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (i : Fin k) :
    ℕ → ℕ :=
  fun q => if h : q < D then (R.G.rev (R.pos u i) ⟨q, h⟩).val else 0

def RS.os {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (i : Fin k) :
    List View :=
  (((coLights (R.pos u) (R.lt u) i).map toKey).sort (· ≤ ·)).map fromKey

def RS.out {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (i : Fin k) : Out :=
  step (R.G.degree (R.pos u i)) (RS.revN R u i) (viewOf (R.lt u i)) (RS.os R u i)

theorem RS.act_eq {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ} {i : Fin k}
    (ha : i ∈ R.act u) (hr0 : (R.lt u i).mem.data.val ≠ 0) (hlt : (RS.out R u i).role < rootedDs) :
    (R.lt (u + 1) i).mem.data.val = (RS.out R u i).role ∧
    decode (R.lt (u + 1) i).reg = finish D (decode (R.lt u i).reg).kk (RS.out R u i).reg ∧
    R.pos (u + 1) i = stepTo R.G (R.pos u i) (toAct D (RS.out R u i).move) := by
  obtain ⟨hp, hl⟩ := R.hact u i ha
  have ht : teamSize (viewOf (R.lt u i))
      ((((coLights (R.pos u) (R.lt u) i).map toKey).sort (· ≤ ·)).map fromKey) =
      (decode (R.lt u i).reg).kk := by
    simp [teamSize, viewOf, hr0]
  refine ⟨?_, ?_, ?_⟩
  · rw [hl]
    simp only [rootedRule]
    exact roleFin_val hlt
  · rw [hl]
    simp only [rootedRule, decode_encode, ht]
    rfl
  · rw [hp]; rfl

theorem RS.viewOf_eq {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ)
    (i : Fin k) :
    viewOf (R.lt u i) = ⟨R.lab i, (R.lt u i).mem.data.val, decode (R.lt u i).reg⟩ := by
  simp [viewOf, R.label_eq]

theorem RS.mem_os' {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ}
    {i : Fin k} {v : View} (hv : v ∈ RS.os R u i) :
    ∃ j, j ≠ i ∧ R.pos u j = R.pos u i ∧ viewOf (R.lt u j) = v := by
  obtain ⟨m, hm, rfl⟩ := mem_os.mp hv
  simp only [coLights, Multiset.mem_map, Finset.mem_val, Finset.mem_filter] at hm
  obtain ⟨j, ⟨-, hj, hp⟩, rfl⟩ := hm
  exact ⟨j, hj, hp, rfl⟩

theorem RS.os_of {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ}
    {i j : Fin k} (hj : j ≠ i) (hp : R.pos u j = R.pos u i) :
    viewOf (R.lt u j) ∈ RS.os R u i := by
  refine mem_os.mpr ⟨R.lt u j, ?_, rfl⟩
  simp only [coLights, Multiset.mem_map, Finset.mem_val, Finset.mem_filter]
  exact ⟨j, ⟨Finset.mem_univ _, hj, hp⟩, rfl⟩

theorem RS.count {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (i : Fin k)
    (P : View → Bool) :
    ((viewOf (R.lt u i) :: RS.os R u i).filter P).length =
      (Finset.univ.filter (fun j => R.pos u j = R.pos u i ∧ P (viewOf (R.lt u j)) = true)).card := by
  have h1 : ((RS.os R u i).filter P).length = (Finset.univ.filter
      (fun j => (j ≠ i ∧ R.pos u j = R.pos u i) ∧ P (viewOf (R.lt u j)) = true)).card := by
    rw [RS.os, os_filter_length, coLights, Multiset.map_map, Multiset.filter_map,
      Multiset.card_map, ← Finset.filter_val, Finset.filter_filter]
    rfl
  set S := Finset.univ.filter (fun j => R.pos u j = R.pos u i ∧ P (viewOf (R.lt u j)) = true)
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun j => j ≠ i)
  have e1 : S.filter (fun j => j ≠ i) = Finset.univ.filter
      (fun j => (j ≠ i ∧ R.pos u j = R.pos u i) ∧ P (viewOf (R.lt u j)) = true) := by
    ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [e1, ← h1] at hc
  rw [List.filter_cons]
  by_cases hP : P (viewOf (R.lt u i)) = true
  · have e2 : S.filter (fun j => ¬ j ≠ i) = {i} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        not_not]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨⟨rfl, hP⟩, rfl⟩
    rw [e2, Finset.card_singleton] at hc
    simp only [hP, ↓reduceIte, List.length_cons]
    omega
  · have e2 : S.filter (fun j => ¬ j ≠ i) = ∅ := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨-, h⟩ rfl; exact hP h
    rw [e2, Finset.card_empty] at hc
    simp only [hP, Bool.false_eq_true, ↓reduceIte]
    omega

theorem RS.isMem_iff {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ)
    (j : Fin k) : isMem (viewOf (R.lt u j)) = true ↔ IsMember R u j := by
  simp [isMem, viewOf, IsMember]

theorem RS.toAct_some {D : ℕ} {q : ℕ} (h : q < D) : toAct D (some q) = .leave ⟨q, h⟩ := by
  simp [toAct, h]

theorem RS.step_member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : me.role = 2 ∨ me.role = 3) : step deg revN me os = stepMember deg revN me os := by
  rcases h with h | h <;> simp [step, h]

theorem RS.step_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : me.role = 1) : step deg revN me os = stepSettled deg revN me os := by
  simp [step, h]

/-- A designated retrace helper's target holds no settled agent: from the traversal certificate
(`OwnTree` I1/I2: a settled agent stands on its home, the home of a pending designee is its target;
`HomesOk`: homes of tree agents are distinct; `BasicOk`: the designee is a helper). -/
theorem RS.target_free_cert {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) (h : Fin k)
    (hhu : IsMember R u h) (d1 : (decode (R.lt u h).reg).stage = 4)
    (hk : (decode (R.lt u h).reg).dkind = 4 ∨ (decode (R.lt u h).reg).dkind = 5)
    (hn : R.lab h + 1 = (decode (R.lt u h).reg).dnew) (j : Fin k)
    (hj : (R.lt u j).mem.data.val = 1) :
    R.pos u j ≠ stepTo R.G (R.pos u h) (toAct D (some (decode (R.lt u h).reg).dport)) := by
  intro he
  have hp : TC.Pending R u h :=
    ⟨hhu, d1, hn.symm, by rcases hk with h' | h' <;> simp [h']⟩
  have h3 : (R.lt u h).mem.data.val = 3 := hc.basic.2.2.2 h hhu d1 hn.symm hk
  have e1 := hc.tree.1 j hj
  have e2 := hc.tree.2.1 h hp
  have hjh := hc.homes.1 j h (Or.inl hj) (Or.inr (Or.inl h3))
    (by rw [← e1, e2]; exact he)
  subst hjh
  omega

/-! ## The Retrace step: parameters, setup, states -/

/-- The data of a Retrace barrier: the node `x`, the destination `y`, the mode `m`, the carried
pointer `c`, the group size `G`, the recorded port `P`, the next group size `G'`, the owner view
`ov` and the owner `o`. -/
structure RS.Par (n k : ℕ) where
  x : Fin n
  y : Fin n
  m : ℕ
  c : ℕ
  G : ℕ
  P : ℕ
  G' : ℕ
  ov : View
  o : Fin k

/-- Agent `j` is a helper matching the retrace decision (it will be dropped). -/
def RS.Match {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (p : RS.Par n k) (j : Fin k) : Prop :=
  (R.lt t j).mem.data.val = 3 ∧ RS.prd p.ov p.m p.c (viewOf (R.lt t j)) = true

open Classical in
/-- The facts fixed at the Retrace barrier `t`. -/
structure RS.Setup {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (p : RS.Par n k) : Prop where
  hroot : ∀ i j, R.pos 0 i = R.pos 0 j
  hinv : ∀ u, t ≤ u → MacroInv R u
  hb : ∀ u, t ≤ u → ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
    (R.lt u j).mem.data.val ≤ 3
  hm0 : p.m ≠ 0
  hm2 : p.m ≤ 2
  hG : (Finset.univ.filter (fun j => IsMember R t j)).card = p.G
  hctx : ∀ i, IsMember R t i → R.pos t i = p.x ∧ (decode (R.lt t i).reg).stage = 0 ∧
    (decode (R.lt t i).reg).mode = p.m ∧ (decode (R.lt t i).reg).carry = p.c ∧
    (decode (R.lt t i).reg).gsz = p.G
  ho1 : (R.lt t p.o).mem.data.val = 1
  hox : R.pos t p.o = p.x
  homin : ∀ j, (R.lt t j).mem.data.val = 1 → R.pos t j = p.x → R.lab p.o ≤ R.lab j
  hov : p.ov = viewOf (R.lt t p.o)
  hG1 : (∃ j, RS.Match R t p j) → p.G' = p.G - 1
  hG2 : (¬ ∃ j, RS.Match R t p j) → p.G' = p.G
  hP : p.P = min (decideRet p.ov [] p.m p.c p.G).port (k + D + 8)
  hy : p.y = if h : p.P < D then R.G.nbr p.x ⟨p.P, h⟩ else p.x

/-- State A: still at `x`, unchanged since the barrier (stage `ARR`). -/
def RS.SA {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (p : RS.Par n k)
    (u : ℕ) (i : Fin k) : Prop :=
  R.pos u i = p.x ∧ (R.lt u i).mem.data.val = (R.lt t i).mem.data.val ∧
    decode (R.lt u i).reg = decode (R.lt t i).reg

/-- The recorded retrace decision of member `i`. -/
def RS.B4 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (p : RS.Par n k)
    (i : Fin k) (r : Reg) : Prop :=
  r.stage = 4 ∧ r.mode = p.m ∧ r.par = (decode (R.lt t i).reg).par ∧
    r.pAt = (decode (R.lt t i).reg).pAt ∧ r.dport = p.P ∧ r.dG = p.G' ∧
    ((r.dkind = 4 ∧ r.dmode = 1) ∨ (r.dkind = 5 ∧ r.dmode = 2) ∨ r.dkind = 6) ∧
    (RS.Match R t p i → r.dnew = R.lab i + 1)

/-- State B: at `x`, the decision recorded (stage `DEC`). -/
def RS.SB {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (p : RS.Par n k)
    (u : ℕ) (i : Fin k) : Prop :=
  R.pos u i = p.x ∧ (R.lt u i).mem.data.val = (R.lt t i).mem.data.val ∧
    RS.B4 R t p i (decode (R.lt u i).reg)

/-- State C: arrived at `y` (stage `ARR`, a retrace mode, group size `G'`), not dropped. -/
def RS.SC {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (p : RS.Par n k)
    (u : ℕ) (i : Fin k) : Prop :=
  R.pos u i = p.y ∧ p.y ≠ p.x ∧ (R.lt u i).mem.data.val = (R.lt t i).mem.data.val ∧
    (decode (R.lt u i).reg).stage = 0 ∧ (decode (R.lt u i).reg).mode ≠ 0 ∧
    (decode (R.lt u i).reg).gsz = p.G' ∧ ¬ RS.Match R t p i

/-- State D: settled away from `x`. -/
def RS.SD {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (_t : ℕ) (p : RS.Par n k)
    (u : ℕ) (i : Fin k) : Prop :=
  (R.lt u i).mem.data.val = 1 ∧ R.pos u i ≠ p.x

/-- The invariant of the Retrace step at round `u`. -/
def RS.Ph {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (p : RS.Par n k)
    (u : ℕ) : Prop :=
  (∀ j, ¬ IsMember R t j → (R.lt u j).mem.data.val = (R.lt t j).mem.data.val ∧
    decode (R.lt u j).reg = decode (R.lt t j).reg ∧ R.pos u j = R.pos t j) ∧
  (∀ i, IsMember R t i → RS.SA R t p u i ∨ RS.SB R t p u i ∨ RS.SC R t p u i ∨ RS.SD R t p u i) ∧
  ((∃ a, IsMember R t a ∧ RS.SA R t p u a) → ∀ i, IsMember R t i → RS.SA R t p u i ∨ RS.SB R t p u i)

/-- Some member is still at `x`. -/
def RS.AtX {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (p : RS.Par n k)
    (u : ℕ) : Prop :=
  ∃ a, IsMember R t a ∧ (RS.SA R t p u a ∨ RS.SB R t p u a)

/-! ## Basic facts -/

theorem RS.role_nm {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) {j : Fin k} (hj : ¬ IsMember R t j) :
    (R.lt t j).mem.data.val = 1 := by
  have := S.hb t le_rfl j; unfold IsMember at hj; omega

theorem RS.mem_u {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {i : Fin k} (hi : IsMember R t i)
    (h : (R.lt u i).mem.data.val = (R.lt t i).mem.data.val) : IsMember R u i := by
  unfold IsMember at hi ⊢; rw [h]; exact hi

theorem RS.mem_of {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hph : RS.Ph R t p u) {j : Fin k}
    (h : IsMember R u j) : IsMember R t j := by
  by_contra hj
  have e := (hph.1 j hj).1
  have := RS.role_nm S hj
  unfold IsMember at h; omega

theorem RS.SA_stage {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) {i : Fin k} (hi : IsMember R t i)
    (h : RS.SA R t p u i) : (decode (R.lt u i).reg).stage = 0 := by
  rw [h.2.2]; exact (S.hctx i hi).2.1

theorem RS.excl {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) {i : Fin k} (hi : IsMember R t i) :
    (RS.SA R t p u i → ¬ RS.SB R t p u i ∧ ¬ RS.SC R t p u i ∧ ¬ RS.SD R t p u i) ∧
    (RS.SB R t p u i → ¬ RS.SC R t p u i ∧ ¬ RS.SD R t p u i) ∧
    (RS.SC R t p u i → ¬ RS.SD R t p u i) := by
  refine ⟨fun hA => ⟨fun hB => ?_, fun hC => ?_, fun hD => ?_⟩, fun hB => ⟨fun hC => ?_,
    fun hD => ?_⟩, fun hC hD => ?_⟩
  · have h1 := RS.SA_stage S hi hA; have h2 := hB.2.2.1; omega
  · exact hC.2.1 (hC.1.symm.trans hA.1)
  · exact hD.2 hA.1
  · exact hC.2.1 (hC.1.symm.trans hB.1)
  · exact hD.2 hB.1
  · have h1 := hC.2.2.1; have h2 := hD.1; unfold IsMember at hi; omega

theorem RS.mode_ne {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hph : RS.Ph R t p u) {a : Fin k}
    (ha : IsMember R u a) : (decode (R.lt u a).reg).mode ≠ 0 := by
  have hat := RS.mem_of S hph ha
  rcases hph.2.1 a hat with h | h | h | h
  · rw [h.2.2, (S.hctx a hat).2.2.1]; exact S.hm0
  · rw [h.2.2.2.1]; exact S.hm0
  · exact h.2.2.2.2.1
  · unfold IsMember at ha; have := h.1; omega

theorem RS.atx {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hph : RS.Ph R t p u) {j : Fin k}
    (hj : IsMember R u j) (hx : R.pos u j = p.x) :
    IsMember R t j ∧ (RS.SA R t p u j ∨ RS.SB R t p u j) := by
  have hjt := RS.mem_of S hph hj
  refine ⟨hjt, ?_⟩
  rcases hph.2.1 j hjt with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (h.1.symm.trans hx) h.2.1
  · exact absurd hx h.2

theorem RS.stay_of {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hu : t ≤ u) {i : Fin k} (ha : i ∈ R.act u)
    (hout : RS.out R u i = ⟨(viewOf (R.lt u i)).role, (viewOf (R.lt u i)).r, none⟩) :
    (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
      decode (R.lt (u + 1) i).reg = decode (R.lt u i).reg ∧ R.pos (u + 1) i = R.pos u i := by
  have hb := S.hb u hu i
  have hlt : (RS.out R u i).role < rootedDs := by
    rw [hout]; show (R.lt u i).mem.data.val < 4; omega
  obtain ⟨e1, e2, e3⟩ := RS.act_eq R ha (by omega) hlt
  rw [hout] at e1 e2 e3
  refine ⟨e1, ?_, e3⟩
  rw [e2, hb.1]
  exact RS.finish_self hb.1 (RS.run_regOk R u i).2.2

theorem RS.settled_step {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hu : t ≤ u) (hph : RS.Ph R t p u) {j : Fin k}
    (hr : (R.lt u j).mem.data.val = 1) (ha : j ∈ R.act u) :
    (R.lt (u + 1) j).mem.data.val = (R.lt u j).mem.data.val ∧
      decode (R.lt (u + 1) j).reg = decode (R.lt u j).reg ∧ R.pos (u + 1) j = R.pos u j := by
  have hno : ∀ v ∈ RS.os R u j, isMem v = true → v.r.mode ≠ 0 := by
    intro v hv hmv
    obtain ⟨a, -, -, rfl⟩ := RS.mem_os' R hv
    exact RS.mode_ne S hph ((RS.isMem_iff R u a).1 hmv)
  apply RS.stay_of S hu ha
  unfold RS.out
  rw [RS.step_settled _ _ _ _ hr, RS.stepSettled_idle _ _ _ _ hno]
  congr 1
  exact hr.symm

/-! ## One activation of a member -/

theorem RS.view_ab {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} {j : Fin k} (h : RS.SA R t p u j ∨ RS.SB R t p u j) :
    R.pos u j = p.x ∧ (R.lt u j).mem.data.val = (R.lt t j).mem.data.val ∧
      RS.prd p.ov p.m p.c (viewOf (R.lt u j)) = RS.prd p.ov p.m p.c (viewOf (R.lt t j)) := by
  rcases h with h | h
  · refine ⟨h.1, h.2.1, ?_⟩
    rw [RS.viewOf_eq, RS.viewOf_eq, h.2.1, h.2.2]
  · refine ⟨h.1, h.2.1, RS.prd_congr _ _ _ (by simp [RS.viewOf_eq]) h.2.2.2.2.1 h.2.2.2.2.2.1⟩

theorem RS.any_iff {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hph : RS.Ph R t p u) {i : Fin k}
    (hall : ∀ j, IsMember R t j → RS.SA R t p u j ∨ RS.SB R t p u j) (hi : IsMember R t i) :
    ((viewOf (R.lt u i) :: RS.os R u i).filter isMem).any
      (fun h => h.role == 3 && RS.prd p.ov p.m p.c h) = true ↔ ∃ j, RS.Match R t p j := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hf⟩
    have hv' := List.mem_filter.mp hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    rcases List.mem_cons.mp hv'.1 with rfl | hv2
    · obtain ⟨-, h2, h3⟩ := RS.view_ab (hall i hi)
      refine ⟨i, ?_, h3 ▸ hf.2⟩
      have : (R.lt u i).mem.data.val = 3 := hf.1
      rw [← h2]; exact this
    · obtain ⟨j, -, -, rfl⟩ := RS.mem_os' R hv2
      have hjm := RS.mem_of S hph ((RS.isMem_iff R u j).1 hv'.2)
      obtain ⟨-, h2, h3⟩ := RS.view_ab (hall j hjm)
      refine ⟨j, ?_, h3 ▸ hf.2⟩
      have : (R.lt u j).mem.data.val = 3 := hf.1
      rw [← h2]; exact this
  · rintro ⟨j, hj3, hjp⟩
    have hjm : IsMember R t j := Or.inr hj3
    obtain ⟨h1, h2, h3⟩ := RS.view_ab (hall j hjm)
    have hmem : viewOf (R.lt u j) ∈ viewOf (R.lt u i) :: RS.os R u i := by
      by_cases hji : j = i
      · rw [hji]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (RS.os_of R hji (by rw [h1, (RS.view_ab (hall i hi)).1]))
    refine ⟨viewOf (R.lt u j), List.mem_filter.mpr ⟨hmem, (RS.isMem_iff R u j).2
      (RS.mem_u hjm h2)⟩, ?_⟩
    have hr3 : (viewOf (R.lt u j)).role = 3 := by
      show (R.lt u j).mem.data.val = 3; rw [h2]; exact hj3
    simp only [hr3, h3, hjp, beq_self_eq_true, Bool.and_self]

theorem RS.G_le {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) : p.G' ≤ p.G ∧ p.G ≤ k := by
  classical
  have h1 : p.G ≤ k := by
    rw [← S.hG]
    exact (Finset.card_filter_le _ _).trans (by simp)
  by_cases h : ∃ j, RS.Match R t p j
  · rw [S.hG1 h]; omega
  · rw [S.hG2 h]; omega

theorem RS.trans_A {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hu : t ≤ u) (hph : RS.Ph R t p u) {i : Fin k}
    (hi : IsMember R t i) (hA : RS.SA R t p u i) (ha : i ∈ R.act u) : RS.SB R t p (u + 1) i := by
  classical
  have hall := hph.2.2 ⟨i, hi, hA⟩
  obtain ⟨hx, hro, hreg⟩ := hA
  obtain ⟨-, cst, cm, cc, cg⟩ := S.hctx i hi
  have hon : ¬ IsMember R t p.o := by unfold IsMember; rw [S.ho1]; omega
  obtain ⟨o1, o2, o3⟩ := hph.1 p.o hon
  have hov : viewOf (R.lt u p.o) = p.ov := by
    rw [S.hov, RS.viewOf_eq, RS.viewOf_eq, o1, o2]
  have hoi : p.o ≠ i := by rintro rfl; exact hon hi
  have hopos : R.pos u p.o = R.pos u i := by rw [o3, S.hox, hx]
  have hoin : p.ov ∈ viewOf (R.lt u i) :: RS.os R u i := by
    rw [← hov]; exact List.mem_cons_of_mem _ (RS.os_of R hoi hopos)
  have hlabo : p.ov.lab = R.lab p.o := by rw [S.hov, RS.viewOf_eq]
  have hmin : ∀ v ∈ viewOf (R.lt u i) :: RS.os R u i, v.role = 1 →
      p.ov.lab ≤ v.lab ∧ (v.lab = p.ov.lab → v = p.ov) := by
    intro v hv hv1
    rcases List.mem_cons.mp hv with rfl | hv
    · exfalso
      have h1 : (R.lt u i).mem.data.val = 1 := hv1
      rw [hro] at h1; unfold IsMember at hi; omega
    · obtain ⟨j, -, hjp, rfl⟩ := RS.mem_os' R hv
      have hj1 : (R.lt u j).mem.data.val = 1 := hv1
      have hjn : ¬ IsMember R t j := by
        intro hjm
        have := (RS.view_ab (hall j hjm)).2.1
        rw [hj1] at this; unfold IsMember at hjm; omega
      obtain ⟨j1, -, j3⟩ := hph.1 j hjn
      have hlabj : (viewOf (R.lt u j)).lab = R.lab j := by rw [RS.viewOf_eq]
      rw [hlabo, hlabj]
      refine ⟨S.homin j (by rw [← j1]; exact hj1) (by rw [← j3, hjp, hx]), fun he => ?_⟩
      rw [R.hlab he]; exact hov
  have hcnt : (((viewOf (R.lt u i) :: RS.os R u i).filter isMem).filter
      (fun v => [0, 4].contains v.r.stage)).length = (viewOf (R.lt u i)).r.gsz := by
    rw [List.filter_filter, RS.count]
    show _ = (decode (R.lt u i).reg).gsz
    rw [hreg, cg, ← S.hG]
    refine congrArg Finset.card (Finset.ext fun j => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩
      simp only [Bool.and_eq_true] at h
      exact RS.mem_of S hph ((RS.isMem_iff R u j).1 h.2)
    · intro hj
      have hab := hall j hj
      refine ⟨by rw [(RS.view_ab hab).1, hx], ?_⟩
      have hm : isMem (viewOf (R.lt u j)) = true :=
        (RS.isMem_iff R u j).2 (RS.mem_u hj (RS.view_ab hab).2.1)
      have hs : (decode (R.lt u j).reg).stage = 0 ∨ (decode (R.lt u j).reg).stage = 4 := by
        rcases hab with h | h
        · exact Or.inl (RS.SA_stage S hj h)
        · exact Or.inr h.2.2.1
      simp only [Bool.and_eq_true, hm, and_true]
      show [0, 4].contains (decode (R.lt u j).reg).stage = true
      rcases hs with h | h <;> simp [h]
  have hst : (viewOf (R.lt u i)).r.stage = 0 := by
    show (decode (R.lt u i).reg).stage = 0; rw [hreg]; exact cst
  have hmd : (viewOf (R.lt u i)).r.mode ≠ 0 := by
    show (decode (R.lt u i).reg).mode ≠ 0; rw [hreg, cm]; exact S.hm0
  have hrole : (R.lt u i).mem.data.val = 2 ∨ (R.lt u i).mem.data.val = 3 := by
    rw [hro]; exact hi
  have hout : RS.out R u i = ⟨(viewOf (R.lt u i)).role, withDec (viewOf (R.lt u i)).r
      (decideRet p.ov ((viewOf (R.lt u i) :: RS.os R u i).filter isMem)
        (viewOf (R.lt u i)).r.mode (viewOf (R.lt u i)).r.carry (viewOf (R.lt u i)).r.gsz),
      none⟩ := by
    unfold RS.out
    rw [RS.step_member _ _ _ _ hrole]
    exact RS.sm_dec _ _ _ _ _ hst hmd hoin (by rw [S.hov]; exact S.ho1) hmin hcnt
  have hvr : (viewOf (R.lt u i)).r = decode (R.lt t i).reg := hreg
  rw [hvr, cm, cc, cg] at hout
  have hb := S.hb u hu i
  have hlt : (RS.out R u i).role < rootedDs := by
    rw [hout]; show (R.lt u i).mem.data.val < 4; omega
  obtain ⟨e1, e2, e3⟩ := RS.act_eq R ha (by omega) hlt
  rw [hout] at e1 e2 e3
  simp only at e1 e2 e3
  rw [hb.1] at e2
  set d := decideRet p.ov ((viewOf (R.lt u i) :: RS.os R u i).filter isMem) p.m p.c p.G with hd
  have hR := (RS.run_regOk R t i).2.2
  obtain ⟨f1, -, f3, f4, f5, f6, f7, f8, f9, f10⟩ :=
    RS.clamp_f (k + D + 8) { withDec (decode (R.lt t i).reg) d with kk := k }
  have hfin : finish D k (withDec (decode (R.lt t i).reg) d) =
      Reg.clamp (k + D + 8) { withDec (decode (R.lt t i).reg) d with kk := k } := rfl
  rw [hfin] at e2
  rw [← e2] at f1 f3 f4 f5 f6 f7 f8 f9 f10
  simp only [withDec] at f1 f3 f4 f5 f6 f7 f8 f9 f10
  have hpar : (decode (R.lt t i).reg).par ≤ k + D + 8 := hR _ (by simp [Reg.toList])
  have hpat : (decode (R.lt t i).reg).pAt ≤ k + D + 8 := hR _ (by simp [Reg.toList])
  have hGk := RS.G_le S
  have hlab := R.hlabk i
  refine ⟨?_, ?_, ?_⟩
  · rw [e3]; exact hx
  · rw [e1]; exact hro
  refine ⟨by rw [f1]; omega, by rw [f3, cm]; have := S.hm2; omega, by rw [f4]; omega,
    by rw [f5]; omega, ?_, ?_, ?_, ?_⟩
  · rw [f7, hd, RS.decideRet_port, S.hP]
  · rw [f9, hd, RS.decideRet_g]
    by_cases hM : ∃ j, RS.Match R t p j
    · rw [ite_eq_left ((RS.any_iff S hph hall hi).2 hM), S.hG1 hM]; omega
    · rw [ite_eq_right (fun h => hM ((RS.any_iff S hph hall hi).1 h)), S.hG2 hM]; omega
  · rw [f6, f10]
    rcases RS.decideRet_kind p.ov ((viewOf (R.lt u i) :: RS.os R u i).filter isMem) p.m p.c p.G
      with h | h | h
    · left; rw [← hd] at h; omega
    · right; left; rw [← hd] at h; omega
    · right; right; rw [← hd] at h; omega
  · intro hM
    rw [f8, hd]
    have hcons : (viewOf (R.lt u i) :: RS.os R u i).filter isMem =
        viewOf (R.lt u i) :: (RS.os R u i).filter isMem :=
      List.filter_cons_of_pos ((RS.isMem_iff R u i).2 (RS.mem_u hi hro))
    have hme : viewOf (R.lt u i) = viewOf (R.lt t i) := by
      rw [RS.viewOf_eq, RS.viewOf_eq, hro, hreg]
    rw [hcons, RS.decideRet_new _ _ _ _ _ _ (by rw [hme]; exact hM.1) (by rw [hme]; exact hM.2)]
    have : (viewOf (R.lt u i)).lab = R.lab i := by rw [RS.viewOf_eq]
    rw [this]; omega

theorem RS.trans_Bw {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hu : t ≤ u) {i : Fin k}
    (hi : IsMember R t i) (hB : RS.SB R t p u i) (ha : i ∈ R.act u)
    (hA : ∃ a, IsMember R t a ∧ RS.SA R t p u a) : RS.SB R t p (u + 1) i := by
  obtain ⟨a, ham, haA⟩ := hA
  have hai : a ≠ i := by rintro rfl; exact ((RS.excl S ham).1 haA).1 hB
  have hpos : R.pos u a = R.pos u i := by rw [haA.1, hB.1]
  have hrole : (R.lt u i).mem.data.val = 2 ∨ (R.lt u i).mem.data.val = 3 := by
    rw [hB.2.1]; exact hi
  have hout : RS.out R u i = ⟨(viewOf (R.lt u i)).role, (viewOf (R.lt u i)).r, none⟩ := by
    unfold RS.out
    rw [RS.step_member _ _ _ _ hrole]
    have hmd : (viewOf (R.lt u i)).r.mode ≠ 0 := by
      show (decode (R.lt u i).reg).mode ≠ 0
      rw [hB.2.2.2.1]; exact S.hm0
    exact RS.sm_wait4 _ _ _ _ hB.2.2.1 hmd ⟨viewOf (R.lt u a), RS.os_of R hai hpos,
      (RS.isMem_iff R u a).2 (RS.mem_u ham haA.2.1), RS.SA_stage S ham haA⟩
  obtain ⟨s1, s2, s3⟩ := RS.stay_of S hu ha hout
  unfold RS.SB at hB ⊢
  rw [s1, s2, s3]; exact hB

theorem RS.trans_Bx {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hu : t ≤ u) (hph : RS.Ph R t p u) {i : Fin k}
    (hi : IsMember R t i) (hB : RS.SB R t p u i) (ha : i ∈ R.act u)
    (hnA : ¬ ∃ a, IsMember R t a ∧ RS.SA R t p u a) :
    RS.SC R t p (u + 1) i ∨ RS.SD R t p (u + 1) i := by
  obtain ⟨hx, hro, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hB
  have hiu : IsMember R u i := RS.mem_u hi hro
  have hinv := S.hinv u hu
  have hk6 : (decode (R.lt u i).reg).dkind ≠ 6 := hinv.2.2.2.2.2.1 i hiu b1
  have hk45 : ((decode (R.lt u i).reg).dkind = 4 ∧ (decode (R.lt u i).reg).dmode = 1) ∨
      ((decode (R.lt u i).reg).dkind = 5 ∧ (decode (R.lt u i).reg).dmode = 2) := by
    rcases b7 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hk6
  have hk : (decode (R.lt u i).reg).dkind = 4 ∨ (decode (R.lt u i).reg).dkind = 5 := by
    rcases hk45 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  obtain ⟨hP, -, hne⟩ := hinv.2.2.2.2.2.2 i hiu b1 (by rcases hk with h | h <;> simp [h])
  have hPD : p.P < D := b5 ▸ hP
  have hy : p.y = R.G.nbr p.x ⟨p.P, hPD⟩ := by rw [S.hy, dite_eq_left hPD]
  have hmove : stepTo R.G (R.pos u i) (toAct D (some (decode (R.lt u i).reg).dport)) = p.y := by
    rw [RS.toAct_some hP, hy]
    simp only [stepTo, hx, b5]
  have hyx : p.y ≠ p.x := by
    rw [← hmove]
    rw [RS.toAct_some hP]
    simp only [stepTo]
    rw [← hx]; exact hne
  have hon : ¬ IsMember R t p.o := by unfold IsMember; rw [S.ho1]; omega
  obtain ⟨o1, -, o3⟩ := hph.1 p.o hon
  have hoi : p.o ≠ i := by rintro rfl; exact hon hi
  have hown : ∃ v ∈ RS.os R u i, v.role = 1 :=
    ⟨viewOf (R.lt u p.o), RS.os_of R hoi (by rw [o3, S.hox, hx]),
      by show (R.lt u p.o).mem.data.val = 1; rw [o1]; exact S.ho1⟩
  have h0 : ∀ v ∈ RS.os R u i, isMem v = true → v.r.stage ≠ 0 := by
    intro v hv hmv
    obtain ⟨j, -, hjp, rfl⟩ := RS.mem_os' R hv
    obtain ⟨hjm, hab⟩ := RS.atx S hph ((RS.isMem_iff R u j).1 hmv) (by rw [hjp, hx])
    rcases hab with h | h
    · exact absurd ⟨j, hjm, h⟩ hnA
    · show (decode (R.lt u j).reg).stage ≠ 0; rw [h.2.2.1]; omega
  have hrole : (R.lt u i).mem.data.val = 2 ∨ (R.lt u i).mem.data.val = 3 := hiu
  have hex : RS.out R u i = execute (viewOf (R.lt u i)) := by
    unfold RS.out
    rw [RS.step_member _ _ _ _ hrole]
    have hmd : (viewOf (R.lt u i)).r.mode ≠ 0 := by
      show (decode (R.lt u i).reg).mode ≠ 0
      rw [b2]; exact S.hm0
    exact RS.sm_exec _ _ _ _ b1 hmd hown h0
  have hb := S.hb u hu i
  have hlabi : (viewOf (R.lt u i)).lab = R.lab i := by rw [RS.viewOf_eq]
  by_cases hn : (viewOf (R.lt u i)).lab + 1 = (viewOf (R.lt u i)).r.dnew
  · right
    have hout := hex.trans (RS.exec_settle _ hk hn)
    have hlt : (RS.out R u i).role < rootedDs := by rw [hout]; show 1 < 4; omega
    obtain ⟨e1, -, e3⟩ := RS.act_eq R ha (by omega) hlt
    rw [hout] at e1 e3
    refine ⟨e1, ?_⟩
    rw [e3]
    show stepTo R.G (R.pos u i) (toAct D (some (decode (R.lt u i).reg).dport)) ≠ p.x
    rw [hmove]; exact hyx
  · left
    have hout := hex.trans (RS.exec_go _ hk hn)
    have hlt : (RS.out R u i).role < rootedDs := by
      rw [hout]; show (R.lt u i).mem.data.val < 4; omega
    obtain ⟨e1, e2, e3⟩ := RS.act_eq R ha (by omega) hlt
    rw [hout] at e1 e2 e3
    simp only at e1 e2 e3
    rw [hb.1] at e2
    have hGk := RS.G_le S
    refine ⟨?_, hyx, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e3]
      show stepTo R.G (R.pos u i) (toAct D (some (decode (R.lt u i).reg).dport)) = p.y
      exact hmove
    · rw [e1]; exact hro
    · rw [e2, (RS.finish_f D k _).1]; simp [clearDec, clearScout]
    · rw [e2, (RS.finish_f D k _).2.2]
      simp only [clearDec, clearScout]
      show min (decode (R.lt u i).reg).dmode (k + D + 8) ≠ 0
      rcases hk45 with h | h <;> omega
    · rw [e2, (RS.finish_f D k _).2.1]
      simp only [clearDec, clearScout]
      show min (decode (R.lt u i).reg).dG (k + D + 8) = p.G'
      rw [b6]; omega
    · intro hM
      apply hn
      rw [hlabi]
      exact (b8 hM).symm

theorem RS.trans_C {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hu : t ≤ u) (hph : RS.Ph R t p u)
    (hX : RS.AtX R t p u) {i : Fin k} (hi : IsMember R t i) (hC : RS.SC R t p u i)
    (ha : i ∈ R.act u) : RS.SC R t p (u + 1) i := by
  classical
  have hC' := hC
  obtain ⟨hy, hyx, hro, c1, c2, c3, c4⟩ := hC'
  have hnA : ¬ ∃ a, IsMember R t a ∧ RS.SA R t p u a := by
    intro hA
    rcases hph.2.2 hA i hi with h | h
    · exact hyx (hy.symm.trans h.1)
    · exact hyx (hy.symm.trans h.1)
  have hw : (∀ v ∈ viewOf (R.lt u i) :: RS.os R u i, v.role ≠ 1) ∨
      (((viewOf (R.lt u i) :: RS.os R u i).filter isMem).filter
        (fun v => [0, 4].contains v.r.stage)).length ≠ (viewOf (R.lt u i)).r.gsz := by
    by_cases hd : ∃ h, RS.Match R t p h ∧ RS.SB R t p u h
    · left
      obtain ⟨h, hM, hhB⟩ := hd
      obtain ⟨hhx, hhro, d1, -, -, -, d5, -, d7, d8⟩ := hhB
      have hhm : IsMember R t h := Or.inr hM.1
      have hhu : IsMember R u h := RS.mem_u hhm hhro
      have hk6 := (S.hinv u hu).2.2.2.2.2.1 h hhu d1
      have hk : (decode (R.lt u h).reg).dkind = 4 ∨ (decode (R.lt u h).reg).dkind = 5 := by
        rcases d7 with h' | h' | h'
        · exact Or.inl h'.1
        · exact Or.inr h'.1
        · exact absurd h' hk6
      obtain ⟨hP, -, -⟩ := (S.hinv u hu).2.2.2.2.2.2 h hhu d1 (by rcases hk with h' | h' <;> simp [h'])
      obtain ⟨home, disc, hcert⟩ := MO.cert_from R S.hroot (t0 := t)
        (fun j => by have := (S.hb t le_rfl j).2.1; omega) u hu
      have hfree := RS.target_free_cert hcert h hhu d1 hk (d8 hM).symm
      have hPD : p.P < D := d5 ▸ hP
      have htg : stepTo R.G (R.pos u h) (toAct D (some (decode (R.lt u h).reg).dport)) = p.y := by
        rw [RS.toAct_some hP, S.hy, dite_eq_left hPD]
        simp only [stepTo, hhx, d5]
      intro v hv hv1
      rcases List.mem_cons.mp hv with rfl | hv
      · have h1 : (R.lt u i).mem.data.val = 1 := hv1
        rw [hro] at h1; unfold IsMember at hi; omega
      · obtain ⟨j, -, hjp, rfl⟩ := RS.mem_os' R hv
        exact hfree j hv1 (by rw [htg, hjp]; exact hy)
    · right
      rw [List.filter_filter, RS.count]
      show _ ≠ (decode (R.lt u i).reg).gsz
      rw [c3]
      set A := Finset.univ.filter (fun j => R.pos u j = R.pos u i ∧
        ([0, 4].contains (viewOf (R.lt u j)).r.stage && isMem (viewOf (R.lt u j))) = true)
        with hAdef
      set Ms := Finset.univ.filter (fun j => IsMember R t j) with hMs
      have hAM : ∀ j ∈ A, j ∈ Ms ∧ R.pos u j = p.y ∧ IsMember R u j := by
        intro j hj
        simp only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hj
        have hju := (RS.isMem_iff R u j).1 hj.2.2
        exact ⟨by simp [hMs, RS.mem_of S hph hju], hj.1.trans hy, hju⟩
      obtain ⟨a, ham, hab⟩ := hX
      have haB : RS.SB R t p u a := hab.resolve_left (fun h => hnA ⟨a, ham, h⟩)
      have haMs : a ∈ Ms := by simp [hMs, ham]
      have haA : a ∉ A := fun h => hyx ((hAM a h).2.1.symm.trans haB.1)
      by_cases hMt : ∃ h, RS.Match R t p h
      · obtain ⟨h, hM⟩ := hMt
        have hhm : IsMember R t h := Or.inr hM.1
        have hhD : RS.SD R t p u h := by
          rcases hph.2.1 h hhm with h1 | h1 | h1 | h1
          · exact absurd ⟨h, hhm, h1⟩ hnA
          · exact absurd ⟨h, hM, h1⟩ hd
          · exact absurd hM h1.2.2.2.2.2.2
          · exact h1
        have hhA : h ∉ A := by
          intro hh
          have := (hAM h hh).2.2
          unfold IsMember at this; have := hhD.1; omega
        have hha : h ≠ a := by rintro rfl; exact ((RS.excl S hhm).2.1 haB).2 hhD
        have hsub : A ⊂ Ms.erase a := by
          rw [Finset.ssubset_iff_of_subset (fun j hj => Finset.mem_erase.mpr
            ⟨fun he => haA (by rw [← he]; exact hj), (hAM j hj).1⟩)]
          exact ⟨h, Finset.mem_erase.mpr ⟨hha, by simp [hMs, hhm]⟩, hhA⟩
        have hc := Finset.card_lt_card hsub
        rw [Finset.card_erase_of_mem haMs, S.hG] at hc
        rw [S.hG1 ⟨h, hM⟩]; omega
      · have hsub : A ⊂ Ms := by
          rw [Finset.ssubset_iff_of_subset (fun j hj => (hAM j hj).1)]
          exact ⟨a, haMs, haA⟩
        have hc := Finset.card_lt_card hsub
        rw [S.hG] at hc
        rw [S.hG2 hMt]; omega
  have hrole : (R.lt u i).mem.data.val = 2 ∨ (R.lt u i).mem.data.val = 3 := by
    rw [hro]; exact hi
  have hout : RS.out R u i = ⟨(viewOf (R.lt u i)).role, (viewOf (R.lt u i)).r, none⟩ := by
    unfold RS.out
    rw [RS.step_member _ _ _ _ hrole]
    exact RS.sm_wait0 _ _ _ _ c1 c2 hw
  obtain ⟨s1, s2, s3⟩ := RS.stay_of S hu ha hout
  unfold RS.SC at hC ⊢
  rw [s1, s2, s3]; exact hC

/-! ## One round of the Retrace step -/

theorem RS.mstep {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hu : t ≤ u) (hph : RS.Ph R t p u)
    (hX : RS.AtX R t p u) {i : Fin k} (hi : IsMember R t i) :
    (RS.SA R t p u i → RS.SA R t p (u + 1) i ∨ RS.SB R t p (u + 1) i) ∧
    (RS.SB R t p u i → RS.SB R t p (u + 1) i ∨ RS.SC R t p (u + 1) i ∨ RS.SD R t p (u + 1) i) ∧
    (RS.SB R t p u i → (∃ a, IsMember R t a ∧ RS.SA R t p u a) → RS.SB R t p (u + 1) i) ∧
    (RS.SC R t p u i → RS.SC R t p (u + 1) i) ∧
    (RS.SD R t p u i → RS.SD R t p (u + 1) i) ∧
    (i ∈ R.act u → RS.SA R t p u i → RS.SB R t p (u + 1) i) ∧
    (i ∈ R.act u → RS.SB R t p u i → (¬ ∃ a, IsMember R t a ∧ RS.SA R t p u a) →
      RS.SC R t p (u + 1) i ∨ RS.SD R t p (u + 1) i) := by
  by_cases ha : i ∈ R.act u
  · have hD : RS.SD R t p u i → RS.SD R t p (u + 1) i := by
      intro hD
      obtain ⟨s1, -, s3⟩ := RS.settled_step S hu hph hD.1 ha
      exact ⟨s1.trans hD.1, by rw [s3]; exact hD.2⟩
    refine ⟨fun h => Or.inr (RS.trans_A S hu hph hi h ha), fun h => ?_,
      fun h hA => RS.trans_Bw S hu hi h ha hA, fun h => RS.trans_C S hu hph hX hi h ha, hD,
      fun _ h => RS.trans_A S hu hph hi h ha, fun _ h hnA => RS.trans_Bx S hu hph hi h ha hnA⟩
    by_cases hA : ∃ a, IsMember R t a ∧ RS.SA R t p u a
    · exact Or.inl (RS.trans_Bw S hu hi h ha hA)
    · exact Or.inr (RS.trans_Bx S hu hph hi h ha hA)
  · obtain ⟨e1, e2⟩ := R.hidle u i ha
    have hA : RS.SA R t p (u + 1) i ↔ RS.SA R t p u i := by simp only [RS.SA, e1, e2]
    have hB : RS.SB R t p (u + 1) i ↔ RS.SB R t p u i := by simp only [RS.SB, e1, e2]
    have hC : RS.SC R t p (u + 1) i ↔ RS.SC R t p u i := by simp only [RS.SC, e1, e2]
    have hD : RS.SD R t p (u + 1) i ↔ RS.SD R t p u i := by simp only [RS.SD, e1, e2]
    rw [hA, hB, hC, hD]
    exact ⟨Or.inl, fun h => Or.inl h, fun h _ => h, id, id, fun h => absurd h ha,
      fun h => absurd h ha⟩

theorem RS.ph_step {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hu : t ≤ u) (hph : RS.Ph R t p u)
    (hX : RS.AtX R t p u) : RS.Ph R t p (u + 1) := by
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun ⟨a, ham, haA⟩ i hi => ?_⟩
  · obtain ⟨j1, j2, j3⟩ := hph.1 j hj
    by_cases ha : j ∈ R.act u
    · obtain ⟨s1, s2, s3⟩ := RS.settled_step S hu hph (j1.trans (RS.role_nm S hj)) ha
      exact ⟨s1.trans j1, s2.trans j2, s3.trans j3⟩
    · obtain ⟨e1, e2⟩ := R.hidle u j ha
      rw [e1, e2]; exact ⟨j1, j2, j3⟩
  · have hm := RS.mstep S hu hph hX hi
    rcases hph.2.1 i hi with h | h | h | h
    · rcases hm.1 h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rcases hm.2.1 h with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
    · exact Or.inr (Or.inr (Or.inl (hm.2.2.2.1 h)))
    · exact Or.inr (Or.inr (Or.inr (hm.2.2.2.2.1 h)))
  · have hma := RS.mstep S hu hph hX ham
    have hex := RS.excl (u := u + 1) S ham
    have haA' : RS.SA R t p u a := by
      rcases hph.2.1 a ham with h | h | h | h
      · exact h
      · rcases hma.2.1 h with h' | h' | h'
        · exact absurd h' (hex.1 haA).1
        · exact absurd h' (hex.1 haA).2.1
        · exact absurd h' (hex.1 haA).2.2
      · exact absurd (hma.2.2.2.1 h) (hex.1 haA).2.1
      · exact absurd (hma.2.2.2.2.1 h) (hex.1 haA).2.2
    have hm := RS.mstep S hu hph hX hi
    rcases hph.2.2 ⟨a, ham, haA'⟩ i hi with h | h
    · exact hm.1 h
    · exact Or.inr (hm.2.2.1 h ⟨a, ham, haA'⟩)

theorem RS.ph_run {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (h0 : RS.Ph R t p t) :
    ∀ m, (∀ u, t ≤ u → u < t + m → RS.AtX R t p u) → RS.Ph R t p (t + m) := by
  intro m
  induction m with
  | zero => intro _; exact h0
  | succ m ih =>
    intro hX
    exact RS.ph_step S (Nat.le_add_right t m) (ih (fun u h1 h2 => hX u h1 (by omega)))
      (hX (t + m) (by omega) (by omega))

/-- The end of the step: when no member is left at `x`, a barrier is entered or all agents are
settled. -/
theorem RS.finish_step {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hu : t ≤ u) (hph : RS.Ph R t p u)
    (hX : RS.AtX R t p u) (hph' : RS.Ph R t p (u + 1)) (hX' : ¬ RS.AtX R t p (u + 1)) :
    AllSettled R (u + 1) ∨ (¬ Barrier R u ∧ Barrier R (u + 1)) := by
  have hnab : ∀ i, IsMember R t i → RS.SC R t p (u + 1) i ∨ RS.SD R t p (u + 1) i := by
    intro i hi
    rcases hph'.2.1 i hi with h | h | h | h
    · exact absurd ⟨i, hi, Or.inl h⟩ hX'
    · exact absurd ⟨i, hi, Or.inr h⟩ hX'
    · exact Or.inl h
    · exact Or.inr h
  have hnb : ¬ Barrier R u := by
    obtain ⟨a, ham, hab⟩ := id hX
    have hma := RS.mstep S hu hph hX ham
    rcases hab with h | h
    · rcases hma.1 h with h' | h'
      · exact absurd ⟨a, ham, Or.inl h'⟩ hX'
      · exact absurd ⟨a, ham, Or.inr h'⟩ hX'
    · intro hbar
      have hau : IsMember R u a := RS.mem_u ham h.2.1
      have := (hbar.2 a a hau hau).2
      rw [h.2.2.1] at this; omega
  by_cases hc : ∃ i, IsMember R t i ∧ RS.SC R t p (u + 1) i
  · right
    refine ⟨hnb, ?_, fun a b ha hb => ?_⟩
    · obtain ⟨i, hi, hC⟩ := hc
      exact ⟨i, RS.mem_u hi hC.2.2.1⟩
    · have hC : ∀ j, IsMember R (u + 1) j → RS.SC R t p (u + 1) j := by
        intro j hj
        have hjt := RS.mem_of S hph' hj
        rcases hnab j hjt with h | h
        · exact h
        · unfold IsMember at hj; have := h.1; omega
      exact ⟨((hC a ha).1).trans ((hC b hb).1).symm, (hC a ha).2.2.2.1⟩
  · left
    intro j
    by_cases hj : IsMember R t j
    · rcases hnab j hj with h | h
      · exact absurd ⟨j, hj, h⟩ hc
      · exact h.1
    · exact ((hph'.1 j hj).1).trans (RS.role_nm S hj)

/-- **One Retrace step**: from a Retrace barrier, within `E` epochs the group enters the next
barrier or every agent is settled. -/
theorem rootedRule_retraceStep : ∃ E : ℕ, ∀ (n D k : ℕ) (R : ARun rootedDs rootedRule rootedInit n D k),
    (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ t0, InitState R t0 → (∀ u, t0 ≤ u → MacroInv R u) →
    ∀ t, t0 ≤ t → Barrier R t → (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode ≠ 0) →
    ∀ r, EpochsBy (fun u => R.act (t + u)) E r →
      ∃ t', t < t' ∧ t' ≤ t + r ∧ (AllSettled R t' ∨ (¬ Barrier R (t' - 1) ∧ Barrier R t')) := by
  classical
  refine ⟨2, fun n D k R hroot t0 hinit hinv t ht hbar hmode r hr => ?_⟩
  obtain ⟨⟨i0, hi0⟩, hbar2⟩ := id hbar
  obtain ⟨G, m, hGc, hm2, hctx⟩ := (hinv t ht).2.2.1 hbar
  have hm0 : m ≠ 0 := by rw [← (hctx i0 i0 hi0 hi0).2.1]; exact hmode i0 hi0
  obtain ⟨o0, ho0p, ho01⟩ := (hinv t ht).2.2.2.2.1 hbar i0 hi0 (hmode i0 hi0)
  obtain ⟨o, hoS, homin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun j => (R.lt t j).mem.data.val = 1 ∧ R.pos t j = R.pos t i0)) R.lab
    ⟨o0, by simp [ho01, ho0p]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hoS
  obtain ⟨c, hc⟩ : ∃ c, (decode (R.lt t i0).reg).carry = c := ⟨_, rfl⟩
  obtain ⟨ov, hov⟩ : ∃ ov, ov = viewOf (R.lt t o) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = min (decideRet ov [] m c G).port (k + D + 8) := ⟨_, rfl⟩
  obtain ⟨G', hG1, hG2⟩ : ∃ G', ((∃ j, (R.lt t j).mem.data.val = 3 ∧
      RS.prd ov m c (viewOf (R.lt t j)) = true) → G' = G - 1) ∧
      ((¬ ∃ j, (R.lt t j).mem.data.val = 3 ∧ RS.prd ov m c (viewOf (R.lt t j)) = true) →
        G' = G) := by
    by_cases h : ∃ j, (R.lt t j).mem.data.val = 3 ∧ RS.prd ov m c (viewOf (R.lt t j)) = true
    · exact ⟨G - 1, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨G, fun h' => absurd h' h, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = if h : P < D then R.G.nbr (R.pos t i0) ⟨P, h⟩ else R.pos t i0 :=
    ⟨_, rfl⟩
  let p : RS.Par n k := ⟨R.pos t i0, y, m, c, G, P, G', ov, o⟩
  have S : RS.Setup R t p :=
    { hroot := hroot
      hinv := fun u hu => hinv u (le_trans ht hu)
      hb := fun u hu => basic_run R hinit u (le_trans ht hu)
      hm0 := hm0
      hm2 := hm2
      hG := hGc
      hctx := fun i hi => ⟨(hbar2 i i0 hi hi0).1, (hbar2 i i0 hi hi0).2,
        (hctx i i0 hi hi0).2.1, ((hctx i i0 hi hi0).2.2.2 hm0).trans hc, (hctx i i0 hi hi0).1⟩
      ho1 := hoS.1
      hox := hoS.2
      homin := fun j h1 h2 => homin j (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2⟩)
      hov := hov
      hG1 := hG1
      hG2 := hG2
      hP := hP
      hy := hy }
  have hPh0 : RS.Ph R t p t := ⟨fun j _ => ⟨rfl, rfl, rfl⟩,
    fun i hi => Or.inl ⟨(S.hctx i hi).1, rfl, rfl⟩, fun _ i hi => Or.inl ⟨(S.hctx i hi).1, rfl, rfl⟩⟩
  by_contra hcon
  have hnd : ∀ m', m' ≤ r + 1 → ∀ u, t ≤ u → u < t + m' → RS.AtX R t p u := by
    intro m'
    induction m' with
    | zero => intro _ u h1 h2; omega
    | succ m' ih =>
      intro hm u h1 h2
      rcases Nat.lt_or_ge u (t + m') with hlt | hge
      · exact ih (by omega) u h1 hlt
      · have hu' : u = t + m' := by omega
        subst hu'
        by_contra hnX
        rcases Nat.eq_zero_or_pos m' with hz | hpos
        · subst hz
          exact hnX ⟨i0, hi0, Or.inl ⟨(S.hctx i0 hi0).1, rfl, rfl⟩⟩
        · obtain ⟨w, rfl⟩ : ∃ w, m' = w + 1 := ⟨m' - 1, by omega⟩
          have hX : ∀ u, t ≤ u → u < t + w → RS.AtX R t p u := fun u a b => ih (by omega) u a (by omega)
          have hPw := RS.ph_run S hPh0 w hX
          have hXw : RS.AtX R t p (t + w) := ih (by omega) (t + w) (by omega) (by omega)
          have hPw1 := RS.ph_step S (by omega) hPw hXw
          have hfin := RS.finish_step S (by omega) hPw hXw hPw1 hnX
          exact hcon ⟨t + w + 1, by omega, by omega, by
            rw [show t + w + 1 - 1 = t + w by omega]; exact hfin⟩
  have hX : ∀ u, t ≤ u → u ≤ t + r → RS.AtX R t p u :=
    fun u h1 h2 => hnd (r + 1) le_rfl u h1 (by omega)
  have hPh : ∀ w, w ≤ r → RS.Ph R t p (t + w) :=
    fun w hw => RS.ph_run S hPh0 w (fun u h1 h2 => hX u h1 (by omega))
  have hms : ∀ w, w < r → ∀ i, IsMember R t i → _ :=
    fun w hw i hi => RS.mstep S (by omega) (hPh w (by omega)) (hX (t + w) (by omega) (by omega)) hi
  -- ¬ SA is preserved, SC ∨ SD is preserved
  have monoA : ∀ i, IsMember R t i → ∀ a b, a ≤ b → b ≤ r →
      ¬ RS.SA R t p (t + a) i → ¬ RS.SA R t p (t + b) i := by
    intro i hi a b hab hbr
    induction b, hab using Nat.le_induction with
    | base => exact id
    | succ b hab ih =>
      intro hna hA
      have hm := hms b (by omega) i hi
      have hex := RS.excl (u := t + b + 1) S hi
      rcases (hPh b (by omega)).2.1 i hi with h | h | h | h
      · exact ih (by omega) hna h
      · rcases hm.2.1 h with h' | h' | h'
        · exact (hex.1 hA).1 h'
        · exact (hex.1 hA).2.1 h'
        · exact (hex.1 hA).2.2 h'
      · exact (hex.1 hA).2.1 (hm.2.2.2.1 h)
      · exact (hex.1 hA).2.2 (hm.2.2.2.2.1 h)
  have monoCD : ∀ i, IsMember R t i → ∀ a b, a ≤ b → b ≤ r →
      (RS.SC R t p (t + a) i ∨ RS.SD R t p (t + a) i) →
      (RS.SC R t p (t + b) i ∨ RS.SD R t p (t + b) i) := by
    intro i hi a b hab hbr
    induction b, hab using Nat.le_induction with
    | base => exact id
    | succ b hab ih =>
      intro h0
      have hm := hms b (by omega) i hi
      rcases ih (by omega) h0 with h | h
      · exact Or.inl (hm.2.2.2.1 h)
      · exact Or.inr (hm.2.2.2.2.1 h)
  obtain ⟨s, hs, ⟨s0, hs0, -, hall1⟩, hall2⟩ := hr
  have E1 : ∀ i, IsMember R t i → ¬ RS.SA R t p (t + s) i := by
    intro i hi
    obtain ⟨u, hu1, hu2, hua⟩ := hall1 i
    have hua' : i ∈ R.act (t + u) := hua
    have hm := hms u (by omega) i hi
    have hn1 : ¬ RS.SA R t p (t + (u + 1)) i := by
      rw [← Nat.add_assoc]
      intro hA
      have hex := RS.excl (u := t + u + 1) S hi
      rcases (hPh u (by omega)).2.1 i hi with h | h | h | h
      · exact (hex.1 hA).1 (hm.2.2.2.2.2.1 hua' h)
      · rcases hm.2.1 h with h' | h' | h'
        · exact (hex.1 hA).1 h'
        · exact (hex.1 hA).2.1 h'
        · exact (hex.1 hA).2.2 h'
      · exact (hex.1 hA).2.1 (hm.2.2.2.1 h)
      · exact (hex.1 hA).2.2 (hm.2.2.2.2.1 h)
    exact monoA i hi (u + 1) s (by omega) (by omega) hn1
  have E2 : ∀ i, IsMember R t i → RS.SC R t p (t + r) i ∨ RS.SD R t p (t + r) i := by
    intro i hi
    obtain ⟨u, hu1, hu2, hua⟩ := hall2 i
    have hua' : i ∈ R.act (t + u) := hua
    have hm := hms u (by omega) i hi
    have hnA : ¬ ∃ a, IsMember R t a ∧ RS.SA R t p (t + u) a :=
      fun ⟨a, ham, h⟩ => monoA a ham s u hu1 (by omega) (E1 a ham) h
    have h1 : RS.SC R t p (t + (u + 1)) i ∨ RS.SD R t p (t + (u + 1)) i := by
      rw [← Nat.add_assoc]
      rcases (hPh u (by omega)).2.1 i hi with h | h | h | h
      · exact absurd ⟨i, hi, h⟩ hnA
      · exact hm.2.2.2.2.2.2 hua' h hnA
      · exact Or.inl (hm.2.2.2.1 h)
      · exact Or.inr (hm.2.2.2.2.1 h)
    exact monoCD i hi (u + 1) r (by omega) le_rfl h1
  obtain ⟨a, ham, hab⟩ := hX (t + r) (by omega) le_rfl
  have hex := RS.excl (u := t + r) S ham
  rcases E2 a ham with h | h
  · rcases hab with h' | h'
    · exact (hex.1 h').2.1 h
    · exact (hex.2.1 h').1 h
  · rcases hab with h' | h'
    · exact (hex.1 h').2.2 h
    · exact (hex.2.1 h').2 h

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
