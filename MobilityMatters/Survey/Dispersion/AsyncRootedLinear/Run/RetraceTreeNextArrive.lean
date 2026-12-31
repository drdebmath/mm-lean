module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceStep

@[expose] public section

/-!
# Runs of `rootedRule`: one Retrace step, operationally (piece of hub task 3704)

Between consecutive Retrace entries `u < v` the members record one `decideRet` decision at the
barrier `u + 1` and execute it; settled agents stay; the members arrive at the child port
`want - 1` (mode `1`) or the parent port (mode `2`, carry `sib`); a settled agent at the new node
was settled or is the matching helper settling back (`homeOnly`).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5/6, Thm 2 p. 19, for `rootedRule` (hub task 4039) | `RT.arrive` | PROVED (Retrace phase `RS.Ph` from `RS.Setup` at `u + 1`, `RS.ph_run`, `RS.finish_step`; the extra decision facts `AR.Ex1`, one round `AR.ex_step`; reads `macroInv_run`) |
| (helpers) member outcomes in Retrace mode, decision fields, designated helper of `decideRet` | `AR.sm_cases`, `AR.out_cases`, `AR.decA`, `AR.fin_f`, `AR.dr_indep`, `AR.dr_pos`, `AR.dr_par`, `AR.dr_par0`, `AR.decideRet_new_mem`, `AR.prd_pos`, `AR.prd_zero`, `AR.Ex1`, `AR.ex_same`, `AR.ex_init`, `AR.ex_step` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The pointer `want` of the Retrace decision taken at the barrier `u + 1` by the members (mode and
carry of member `i`) at the node owned by `o`: the last-child port `+ 1` in mode `1`, the carried
sibling pointer otherwise (`decideRet`, Alg. 6). -/
def RT.want {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (i o : Fin k) :
    ℕ :=
  if (decode (R.lt (u + 1) i).reg).mode = 1 then (decode (R.lt (u + 1) o).reg).last
  else (decode (R.lt (u + 1) i).reg).carry

/-! ## Helpers (hub task 4039) -/

theorem AR.sm_cases (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hm : me.r.mode ≠ 0)
    (hs : me.r.stage ≠ 2) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ ∨
    (me.r.stage = 0 ∧ ∃ d, stepMember deg revN me os = ⟨me.role, withDec me.r d, none⟩) ∨
    (me.r.stage = 4 ∧ stepMember deg revN me os = execute me) := by
  have h2 : (me.r.stage == 2) = false := by simpa using hs
  have h0 : (me.r.mode == 0) = false := by simpa using hm
  unfold stepMember
  simp only [h2, h0, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl ⟨by assumption, _, rfl⟩)
    | exact Or.inr (Or.inr ⟨by assumption, rfl⟩)

theorem AR.exec_six (me : View) (hk : me.r.dkind = 6) : execute me = ⟨me.role, me.r, none⟩ := by
  simp [execute, hk]

theorem AR.clamp_dc (B : ℕ) (r : Reg) :
    (Reg.clamp B r).dcarry = min r.dcarry B ∧ (Reg.clamp B r).carry = min r.carry B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

/-- Fields of `finish`: each is capped at `k + D + 8`. -/
theorem AR.fin_f (D k : ℕ) (r : Reg) :
    (finish D k r).dkind = min r.dkind (k + D + 8) ∧ (finish D k r).dmode = min r.dmode (k + D + 8) ∧
    (finish D k r).dcarry = min r.dcarry (k + D + 8) ∧ (finish D k r).dnew = min r.dnew (k + D + 8) ∧
    (finish D k r).mode = min r.mode (k + D + 8) ∧ (finish D k r).carry = min r.carry (k + D + 8) ∧
    (finish D k r).stage = min r.stage (k + D + 8) := by
  obtain ⟨f1, -, f3, -, -, f6, -, f8, -, f10⟩ := RS.clamp_f (k + D + 8) { r with kk := k }
  obtain ⟨g1, g2⟩ := AR.clamp_dc (k + D + 8) { r with kk := k }
  exact ⟨f6, f10, g1, f8, f3, g2, f1⟩

theorem AR.dr_indep (o : View) (ms : List View) (mode carry G : ℕ) :
    (decideRet o ms mode carry G).kind = (decideRet o [] mode carry G).kind ∧
    (decideRet o ms mode carry G).mode' = (decideRet o [] mode carry G).mode' ∧
    (decideRet o ms mode carry G).carry' = (decideRet o [] mode carry G).carry' := by
  simp only [decideRet]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem AR.dr_pos (o : View) (mode carry G : ℕ)
    (h : 0 < (if mode == 1 then o.r.last else carry)) :
    (decideRet o [] mode carry G).kind = 4 ∧
    (decideRet o [] mode carry G).port = (if mode == 1 then o.r.last else carry) - 1 ∧
    (decideRet o [] mode carry G).mode' = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [decideRet, h, ↓reduceIte]

theorem AR.dr_par0 (o : View) (mode carry G : ℕ)
    (h : (if mode == 1 then o.r.last else carry) = 0) (hp : o.r.par = 0) :
    (decideRet o [] mode carry G).kind = 6 := by
  have h' : ¬ 0 < (if mode == 1 then o.r.last else carry) := by omega
  simp only [decideRet, h', hp, ↓reduceIte, beq_self_eq_true]

theorem AR.dr_par (o : View) (mode carry G : ℕ)
    (h : (if mode == 1 then o.r.last else carry) = 0) (hp : o.r.par ≠ 0) :
    (decideRet o [] mode carry G).kind = 5 ∧ (decideRet o [] mode carry G).port = o.r.pPort ∧
    (decideRet o [] mode carry G).mode' = 2 ∧ (decideRet o [] mode carry G).carry' = o.r.sib := by
  have h' : ¬ 0 < (if mode == 1 then o.r.last else carry) := by omega
  have hb : (o.r.par == 0) = false := by simpa using hp
  simp only [decideRet, h', hb, ↓reduceIte, Bool.false_eq_true, and_self]

theorem AR.getD_eq (f : Option View) (l : ℕ) (h : (f.map (·.lab + 1)).getD 0 = l + 1) :
    ∃ v, f = some v ∧ v.lab = l := by
  cases f with
  | none => simp at h
  | some v => exact ⟨v, rfl, by simpa using h⟩

/-- A designated agent of a Retrace decision is a matching helper of the list. -/
theorem AR.decideRet_new_mem (o : View) (L : List View) (mode carry G l : ℕ)
    (h : (decideRet o L mode carry G).new = l + 1) :
    ∃ v ∈ L, v.role = 3 ∧ RS.prd o mode carry v = true ∧ v.lab = l := by
  by_cases h1 : 0 < (if mode == 1 then o.r.last else carry)
  · simp only [decideRet, h1, ↓reduceIte] at h
    obtain ⟨v, hv, hl⟩ := AR.getD_eq _ l h
    have hm := List.mem_filter.mp (List.mem_of_find?_eq_some hv)
    have hp := List.find?_some hv
    refine ⟨v, hm.1, by simpa using hm.2, ?_, hl⟩
    unfold RS.prd; simp only [h1, ↓reduceIte]; exact hp
  · by_cases hp0 : (o.r.par == 0) = true
    · simp only [decideRet, h1, hp0, ↓reduceIte] at h
      simp at h
    · simp only [decideRet, h1, hp0, ↓reduceIte, Bool.false_eq_true] at h
      obtain ⟨v, hv, hl⟩ := AR.getD_eq _ l h
      have hm := List.mem_filter.mp (List.mem_of_find?_eq_some hv)
      have hp := List.find?_some hv
      refine ⟨v, hm.1, by simpa using hm.2, ?_, hl⟩
      unfold RS.prd; simp only [h1, ↓reduceIte]; exact hp

theorem AR.prd_pos (o : View) (mode carry : ℕ) (v : View)
    (h : 0 < (if mode == 1 then o.r.last else carry)) :
    RS.prd o mode carry v = true ↔
      v.r.par = o.lab + 1 ∧ v.r.pAt = (if mode == 1 then o.r.last else carry) - 1 := by
  unfold RS.prd; simp only [h, ↓reduceIte]; simp

theorem AR.prd_zero (o : View) (mode carry : ℕ) (v : View)
    (h : (if mode == 1 then o.r.last else carry) = 0) :
    RS.prd o mode carry v = true ↔ v.lab + 1 = o.r.par := by
  have h' : ¬ 0 < (if mode == 1 then o.r.last else carry) := by omega
  unfold RS.prd; simp only [h', ↓reduceIte]; simp

/-- The decision of an `ARR` member at `x` (copy of the first half of `RS.trans_A`): the register
after the activation is the recorded `decideRet` of the owner view. -/
theorem AR.decA {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hu : t ≤ u) (hph : RS.Ph R t p u) {i : Fin k}
    (hi : IsMember R t i) (hA : RS.SA R t p u i) (ha : i ∈ R.act u) :
    decode (R.lt (u + 1) i).reg = finish D k (withDec (decode (R.lt t i).reg)
      (decideRet p.ov ((viewOf (R.lt u i) :: RS.os R u i).filter isMem) p.m p.c p.G)) := by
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
  exact e2

/-- The extra facts of the Retrace step at round `w` for member `i`: a recorded decision carries the
kind, mode and carry of `decideRet` and designates only a matching helper; an arrived member has the
decided mode and carry; a dropped member stands on `y` and matches. -/
def AR.Ex1 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (p : RS.Par n k)
    (w : ℕ) (i : Fin k) : Prop :=
  (RS.SB R t p w i →
    (decode (R.lt w i).reg).dkind = min (decideRet p.ov [] p.m p.c p.G).kind (k + D + 8) ∧
    (decode (R.lt w i).reg).dmode = min (decideRet p.ov [] p.m p.c p.G).mode' (k + D + 8) ∧
    (decode (R.lt w i).reg).dcarry = min (decideRet p.ov [] p.m p.c p.G).carry' (k + D + 8) ∧
    ∀ a, (decode (R.lt w i).reg).dnew = R.lab a + 1 → RS.Match R t p a) ∧
  (RS.SC R t p w i →
    (decode (R.lt w i).reg).mode = min (decideRet p.ov [] p.m p.c p.G).mode' (k + D + 8) ∧
    (decode (R.lt w i).reg).carry = min (decideRet p.ov [] p.m p.c p.G).carry' (k + D + 8) ∧
    min (decideRet p.ov [] p.m p.c p.G).kind (k + D + 8) ≠ 6) ∧
  (RS.SD R t p w i → R.pos w i = p.y ∧ RS.Match R t p i)

theorem AR.ex_same {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t w : ℕ}
    {p : RS.Par n k} {i : Fin k}
    (h1 : (R.lt (w + 1) i).mem.data.val = (R.lt w i).mem.data.val)
    (h2 : decode (R.lt (w + 1) i).reg = decode (R.lt w i).reg) (h3 : R.pos (w + 1) i = R.pos w i)
    (hE : AR.Ex1 R t p w i) : AR.Ex1 R t p (w + 1) i := by
  unfold AR.Ex1 RS.SB RS.SC RS.SD RS.B4 at *
  rw [h1, h2, h3]; exact hE

theorem AR.out_cases {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (w : ℕ) (i : Fin k)
    (hrole : (R.lt w i).mem.data.val = 2 ∨ (R.lt w i).mem.data.val = 3)
    (hm : (viewOf (R.lt w i)).r.mode ≠ 0) (hs : (viewOf (R.lt w i)).r.stage ≠ 2) :
    RS.out R w i = ⟨(viewOf (R.lt w i)).role, (viewOf (R.lt w i)).r, none⟩ ∨
    ((viewOf (R.lt w i)).r.stage = 0 ∧ ∃ d, RS.out R w i =
      ⟨(viewOf (R.lt w i)).role, withDec (viewOf (R.lt w i)).r d, none⟩) ∨
    ((viewOf (R.lt w i)).r.stage = 4 ∧ RS.out R w i = execute (viewOf (R.lt w i))) := by
  unfold RS.out
  rw [RS.step_member _ _ _ _ hrole]
  exact AR.sm_cases _ _ _ _ hm hs

theorem AR.ex_init {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) {i : Fin k} (hi : IsMember R t i) : AR.Ex1 R t p t i := by
  have hA : RS.SA R t p t i := ⟨(S.hctx i hi).1, rfl, rfl⟩
  have hex := (RS.excl (u := t) S hi).1 hA
  exact ⟨fun h => absurd h hex.1, fun h => absurd h hex.2.1, fun h => absurd h hex.2.2⟩

/-- One round of the extra facts. -/
theorem AR.ex_step {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t w : ℕ}
    {p : RS.Par n k} (S : RS.Setup R t p) (hw : t ≤ w) (hph : RS.Ph R t p w)
    (hX : RS.AtX R t p w) (hE : ∀ j, IsMember R t j → AR.Ex1 R t p w j) :
    ∀ i, IsMember R t i → AR.Ex1 R t p (w + 1) i := by
  intro i hi
  have hEi := hE i hi
  by_cases ha : i ∈ R.act w
  swap
  · obtain ⟨e1, e2⟩ := R.hidle w i ha
    exact AR.ex_same (by rw [e2]) (by rw [e2]) e1 hEi
  have hm := RS.mstep S hw hph hX hi
  have hb := S.hb w hw i
  have hmi : (R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3 := hi
  rcases hph.2.1 i hi with hA | hB | hC | hD
  · have hB1 := hm.2.2.2.2.2.1 ha hA
    have hex := RS.excl (u := w + 1) S hi
    have hdec := AR.decA S hw hph hi hA ha
    refine ⟨fun _ => ?_, fun hC => absurd hC (hex.2.1 hB1).1, fun hD => absurd hD (hex.2.1 hB1).2⟩
    obtain ⟨f1, f2, f3, f4, -, -, -⟩ := AR.fin_f D k (withDec (decode (R.lt t i).reg)
      (decideRet p.ov ((viewOf (R.lt w i) :: RS.os R w i).filter isMem) p.m p.c p.G))
    rw [← hdec] at f1 f2 f3 f4
    obtain ⟨d1, d2, d3⟩ := AR.dr_indep p.ov ((viewOf (R.lt w i) :: RS.os R w i).filter isMem)
      p.m p.c p.G
    refine ⟨f1.trans (by rw [← d1]; rfl), f2.trans (by rw [← d2]; rfl),
      f3.trans (by rw [← d3]; rfl), fun a hna => ?_⟩
    rw [f4] at hna
    have hla := R.hlabk a
    have hnew : (decideRet p.ov ((viewOf (R.lt w i) :: RS.os R w i).filter isMem) p.m p.c
        p.G).new = R.lab a + 1 := by
      have : (withDec (decode (R.lt t i).reg) (decideRet p.ov
          ((viewOf (R.lt w i) :: RS.os R w i).filter isMem) p.m p.c p.G)).dnew =
          (decideRet p.ov ((viewOf (R.lt w i) :: RS.os R w i).filter isMem) p.m p.c p.G).new :=
        rfl
      omega
    obtain ⟨v, hvL, hv3, hvp, hvl⟩ := AR.decideRet_new_mem _ _ _ _ _ _ hnew
    have hvL' := List.mem_filter.mp hvL
    obtain ⟨b, -, rfl⟩ : ∃ b, R.pos w b = R.pos w i ∧ viewOf (R.lt w b) = v := by
      rcases List.mem_cons.mp hvL'.1 with h | h
      · exact ⟨i, rfl, h.symm⟩
      · obtain ⟨b, -, hbp, hbv⟩ := RS.mem_os' R h
        exact ⟨b, hbp, hbv⟩
    have hbw : IsMember R w b := (RS.isMem_iff R w b).1 hvL'.2
    have hbt := RS.mem_of S hph hbw
    have hall := hph.2.2 ⟨i, hi, hA⟩
    obtain ⟨-, hr, hpr⟩ := RS.view_ab (hall b hbt)
    have hba : b = a := R.hlab (by simpa [RS.viewOf_eq] using hvl)
    subst hba
    refine ⟨?_, hpr ▸ hvp⟩
    have h3 : (R.lt w b).mem.data.val = 3 := hv3
    rw [← hr]; exact h3
  · obtain ⟨hx, hro, b1, b2, -, -, b5, -, -, -⟩ := id hB
    have hrole : (R.lt w i).mem.data.val = 2 ∨ (R.lt w i).mem.data.val = 3 := by rw [hro]; exact hi
    have hmd : (viewOf (R.lt w i)).r.mode ≠ 0 := by
      show (decode (R.lt w i).reg).mode ≠ 0; rw [b2]; exact S.hm0
    have hst4 : (viewOf (R.lt w i)).r.stage = 4 := b1
    rcases AR.out_cases R w i hrole hmd (by rw [hst4]; omega) with hout | ⟨hs0, -⟩ | ⟨-, hex⟩
    · obtain ⟨s1, s2, s3⟩ := RS.stay_of S hw ha hout
      exact AR.ex_same s1 s2 s3 hEi
    · rw [hst4] at hs0; omega
    obtain ⟨k1, k2, k3, k4⟩ := hEi.1 hB
    have hdk : (viewOf (R.lt w i)).r.dkind = 6 ∨ (viewOf (R.lt w i)).r.dkind = 4 ∨
        (viewOf (R.lt w i)).r.dkind = 5 := by
      show (decode (R.lt w i).reg).dkind = 6 ∨ (decode (R.lt w i).reg).dkind = 4 ∨
        (decode (R.lt w i).reg).dkind = 5
      rw [k1]
      rcases RS.decideRet_kind p.ov [] p.m p.c p.G with ⟨h, -⟩ | ⟨h, -⟩ | h <;> rw [h] <;> omega
    rcases hdk with h6 | hk
    · obtain ⟨s1, s2, s3⟩ := RS.stay_of S hw ha (hex.trans (AR.exec_six _ h6))
      exact AR.ex_same s1 s2 s3 hEi
    have hK6 : min (decideRet p.ov [] p.m p.c p.G).kind (k + D + 8) ≠ 6 := by
      rw [← k1]; show (viewOf (R.lt w i)).r.dkind ≠ 6; omega
    by_cases hn : (viewOf (R.lt w i)).lab + 1 = (viewOf (R.lt w i)).r.dnew
    · have hout := hex.trans (RS.exec_settle _ hk hn)
      have hlt : (RS.out R w i).role < rootedDs := by rw [hout]; show 1 < 4; omega
      obtain ⟨e1, -, e3⟩ := RS.act_eq R ha (by omega) hlt
      rw [hout] at e1 e3
      have e1' : (R.lt (w + 1) i).mem.data.val = 1 := e1
      refine ⟨fun hB' => ?_, fun hC' => ?_, fun hD' => ⟨?_, ?_⟩⟩
      · have := hB'.2.1; omega
      · have := hC'.2.2.1; omega
      · by_cases hPD : p.P < D
        · rw [e3, S.hy]
          simp only [hPD, ↓reduceDIte]
          show stepTo R.G (R.pos w i) (toAct D (some (decode (R.lt w i).reg).dport)) = _
          rw [b5, RS.toAct_some hPD]
          simp only [stepTo, hx]
        · exfalso
          apply hD'.2
          rw [e3]
          show stepTo R.G (R.pos w i) (toAct D (some (decode (R.lt w i).reg).dport)) = p.x
          rw [b5]
          simp [toAct, hPD, stepTo, hx]
      · apply k4 i
        have := hn
        simp only [RS.viewOf_eq] at this
        omega
    · have hout := hex.trans (RS.exec_go _ hk hn)
      have hlt : (RS.out R w i).role < rootedDs := by
        rw [hout]; show (R.lt w i).mem.data.val < 4; omega
      obtain ⟨e1, e2, -⟩ := RS.act_eq R ha (by omega) hlt
      rw [hout] at e1 e2
      simp only at e1 e2
      rw [hb.1] at e2
      have e1' : (R.lt (w + 1) i).mem.data.val = (R.lt w i).mem.data.val := e1
      refine ⟨fun hB' => ?_, fun _ => ⟨?_, ?_, hK6⟩, fun hD' => ?_⟩
      · have h := hB'.2.2.1
        rw [e2, (AR.fin_f D k _).2.2.2.2.2.2] at h
        simp [clearDec, clearScout] at h
      · rw [e2, (AR.fin_f D k _).2.2.2.2.1]
        simp only [clearDec, clearScout]
        show min (decode (R.lt w i).reg).dmode (k + D + 8) = _
        rw [k2]; omega
      · rw [e2, (AR.fin_f D k _).2.2.2.2.2.1]
        simp only [clearDec, clearScout]
        show min (decode (R.lt w i).reg).dcarry (k + D + 8) = _
        rw [k3]; omega
      · have := hD'.1; omega
  · have hC1 := hm.2.2.2.1 hC
    have hrole : (R.lt w i).mem.data.val = 2 ∨ (R.lt w i).mem.data.val = 3 := by
      rw [hC.2.2.1]; exact hi
    have hmd : (viewOf (R.lt w i)).r.mode ≠ 0 := hC.2.2.2.2.1
    have hst0 : (viewOf (R.lt w i)).r.stage = 0 := hC.2.2.2.1
    rcases AR.out_cases R w i hrole hmd (by rw [hst0]; omega) with hout | ⟨-, d, hout⟩ | ⟨hs4, -⟩
    · obtain ⟨s1, s2, s3⟩ := RS.stay_of S hw ha hout
      exact AR.ex_same s1 s2 s3 hEi
    · exfalso
      have hlt : (RS.out R w i).role < rootedDs := by
        rw [hout]; show (R.lt w i).mem.data.val < 4; omega
      obtain ⟨-, e2, -⟩ := RS.act_eq R ha (by omega) hlt
      rw [hout] at e2
      simp only at e2
      rw [hb.1] at e2
      have h := hC1.2.2.2.1
      rw [e2, (AR.fin_f D k _).2.2.2.2.2.2] at h
      have h4 : (withDec (viewOf (R.lt w i)).r d).stage = 4 := rfl
      omega
    · rw [hst0] at hs4; omega
  · obtain ⟨s1, s2, s3⟩ := RS.settled_step S hw hph hD.1 ha
    exact AR.ex_same s1 s2 s3 hEi

/-- The Retrace phase from the barrier `u + 1` up to the next entry `v`: at `v + 1` the phase
invariant holds, no member is left at `x`, and the extra facts hold. -/
theorem AR.run {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u v : ℕ}
    {p : RS.Par n k} (S : RS.Setup R (u + 1) p) (huv : u < v)
    (hEv : ¬ Barrier R v ∧ Barrier R (v + 1) ∧
      ∀ i, IsMember R (v + 1) i → (decode (R.lt (v + 1) i).reg).mode ≠ 0)
    (hno : ∀ w, u < w → w < v → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
      ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0))
    {i : Fin k} (hi : IsMember R (u + 1) i) :
    RS.Ph R (u + 1) p (v + 1) ∧ ¬ RS.AtX R (u + 1) p (v + 1) ∧
      ∀ j, IsMember R (u + 1) j → AR.Ex1 R (u + 1) p (v + 1) j := by
  have hPh0 : RS.Ph R (u + 1) p (u + 1) := ⟨fun j _ => ⟨rfl, rfl, rfl⟩,
    fun j hj => Or.inl ⟨(S.hctx j hj).1, rfl, rfl⟩,
    fun _ j hj => Or.inl ⟨(S.hctx j hj).1, rfl, rfl⟩⟩
  have hnotAll : ∀ s, s ≤ v + 1 → ¬ AllSettled R s := by
    intro s hs hall
    obtain ⟨j, hj⟩ := hEv.2.1.1
    have := (allSettled_stable R hall (v + 1) hs).1 j
    unfold IsMember at hj; omega
  -- some member stays at `x` up to round `v`
  have hA : ∀ m', u + 1 + m' ≤ v → ∀ w, u + 1 ≤ w → w ≤ u + 1 + m' → RS.AtX R (u + 1) p w := by
    intro m'
    induction m' with
    | zero =>
      intro _ w h1 h2
      have hw : w = u + 1 := by omega
      subst hw
      exact ⟨i, hi, Or.inl ⟨(S.hctx i hi).1, rfl, rfl⟩⟩
    | succ m' ih =>
      intro hm w h1 h2
      rcases Nat.lt_or_ge w (u + 1 + m' + 1) with hlt | hge
      · exact ih (by omega) w h1 (by omega)
      · have hw : w = u + 1 + m' + 1 := by omega
        subst hw
        by_contra hnX
        have hX' : ∀ w, u + 1 ≤ w → w < u + 1 + m' → RS.AtX R (u + 1) p w :=
          fun w a b => ih (by omega) w a (by omega)
        have hPm := RS.ph_run S hPh0 m' hX'
        have hXm := ih (by omega) (u + 1 + m') (by omega) le_rfl
        have hPm1 := RS.ph_step S (by omega) hPm hXm
        rcases RS.finish_step S (by omega) hPm hXm hPm1 hnX with hall | ⟨hnb, hb1⟩
        · exact hnotAll (u + 1 + m' + 1) (by omega) hall
        · exact hno (u + 1 + m') (by omega) (by omega)
            ⟨hnb, hb1, fun j hj => RS.mode_ne S hPm1 hj⟩
  have hXall : ∀ w, u + 1 ≤ w → w ≤ v → RS.AtX R (u + 1) p w :=
    fun w h1 h2 => hA (v - (u + 1)) (by omega) w h1 (by omega)
  have hPhT : RS.Ph R (u + 1) p (v + 1) := by
    have := RS.ph_run S hPh0 (v - u) (fun w h1 h2 => hXall w h1 (by omega))
    rwa [show u + 1 + (v - u) = v + 1 by omega] at this
  have hPhv : RS.Ph R (u + 1) p v := by
    have := RS.ph_run S hPh0 (v - (u + 1)) (fun w h1 h2 => hXall w h1 (by omega))
    rwa [show u + 1 + (v - (u + 1)) = v by omega] at this
  -- no member is left at `x` at round `v + 1`
  have hnX : ¬ RS.AtX R (u + 1) p (v + 1) := by
    rintro ⟨a, ham, hab⟩
    have hbv1 := hEv.2.1
    have hSA : ∀ j, IsMember R (u + 1) j →
        (RS.SA R (u + 1) p (v + 1) j ∨ RS.SB R (u + 1) p (v + 1) j) →
        RS.SA R (u + 1) p (v + 1) j := by
      intro j hj h
      have hjm : IsMember R (v + 1) j := RS.mem_u hj (RS.view_ab h).2.1
      rcases h with h | h
      · exact h
      · exfalso
        have := (hbv1.2 j j hjm hjm).2
        rw [h.2.2.1] at this; omega
    have haA := hSA a ham hab
    have hall : ∀ j, IsMember R (u + 1) j → RS.SA R (u + 1) p (v + 1) j :=
      fun j hj => hSA j hj (hPhT.2.2 ⟨a, ham, haA⟩ j hj)
    have hallv : ∀ j, IsMember R (u + 1) j → RS.SA R (u + 1) p v j := by
      intro j hj
      have hm := RS.mstep S (by omega) hPhv (hXall v (by omega) le_rfl) hj
      have hex := RS.excl (u := v + 1) S hj
      have hA1 := hall j hj
      rcases hPhv.2.1 j hj with h | h | h | h
      · exact h
      · rcases hm.2.1 h with h' | h' | h'
        · exact absurd h' (hex.1 hA1).1
        · exact absurd h' (hex.1 hA1).2.1
        · exact absurd h' (hex.1 hA1).2.2
      · exact absurd (hm.2.2.2.1 h) (hex.1 hA1).2.1
      · exact absurd (hm.2.2.2.2.1 h) (hex.1 hA1).2.2
    apply hEv.1
    refine ⟨⟨i, RS.mem_u hi (hallv i hi).2.1⟩, fun a b ha hb => ?_⟩
    have hat := RS.mem_of S hPhv ha
    have hbt := RS.mem_of S hPhv hb
    exact ⟨(hallv a hat).1.trans (hallv b hbt).1.symm, RS.SA_stage S hat (hallv a hat)⟩
  -- the extra facts at round `v + 1`
  have hEx : ∀ m', (∀ w, u + 1 ≤ w → w < u + 1 + m' → RS.AtX R (u + 1) p w) →
      ∀ j, IsMember R (u + 1) j → AR.Ex1 R (u + 1) p (u + 1 + m') j := by
    intro m'
    induction m' with
    | zero => intro _ j hj; exact AR.ex_init S hj
    | succ m' ih =>
      intro hX
      exact AR.ex_step (w := u + 1 + m') S (by omega) (RS.ph_run S hPh0 m' (fun w a b => hX w a (by omega)))
        (hX (u + 1 + m') (by omega) (by omega)) (ih (fun w a b => hX w a (by omega)))
  have hExT : ∀ j, IsMember R (u + 1) j → AR.Ex1 R (u + 1) p (v + 1) j := by
    have := hEx (v - u) (fun w h1 h2 => hXall w h1 (by omega))
    rwa [show u + 1 + (v - u) = v + 1 by omega] at this
  exact ⟨hPhT, hnX, hExT⟩

/-- **One Retrace step, operationally.** Between consecutive Retrace entries `u < v` (`u0 ≤ u`),
with `o` the least-label settled agent at the group's node `x` at `u + 1`: settled agents stay
settled and in place; the decision is not the stop decision; with `want > 0` the members arrive at
`nbr x (want - 1)` in mode `1`, with `want = 0` at `nbr x (pPort o)` in mode `2` with carry `sib o`;
a settled agent at the new node at `v + 1` was settled at `u + 1` or is a matching helper, and if a
matching helper exists then one of them is settled at the new node. -/
theorem RT.arrive {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {u0 : ℕ}
    (hu0 : t0 ≤ u0)
    (hE0 : ¬ Barrier R u0 ∧ Barrier R (u0 + 1) ∧
      ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode ≠ 0)
    {u v : ℕ} (hu : u0 ≤ u) (huv : u < v)
    (hEu : ¬ Barrier R u ∧ Barrier R (u + 1) ∧
      ∀ i, IsMember R (u + 1) i → (decode (R.lt (u + 1) i).reg).mode ≠ 0)
    (hEv : ¬ Barrier R v ∧ Barrier R (v + 1) ∧
      ∀ i, IsMember R (v + 1) i → (decode (R.lt (v + 1) i).reg).mode ≠ 0)
    (hno : ∀ w, u < w → w < v → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
      ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0))
    (i o : Fin k) (hi : IsMember R (u + 1) i) (ho1 : (R.lt (u + 1) o).mem.data.val = 1)
    (hox : R.pos (u + 1) o = R.pos (u + 1) i)
    (homin : ∀ a, (R.lt (u + 1) a).mem.data.val = 1 → R.pos (u + 1) a = R.pos (u + 1) i →
      R.lab o ≤ R.lab a) :
    (∀ a, (R.lt (u + 1) a).mem.data.val = 1 →
      (R.lt (v + 1) a).mem.data.val = 1 ∧ R.pos (v + 1) a = R.pos (u + 1) a) ∧
    ((0 < RT.want R u i o ∧ ∃ h : RT.want R u i o - 1 < D, ∀ j, IsMember R (v + 1) j →
        R.pos (v + 1) j = R.G.nbr (R.pos (u + 1) i) ⟨RT.want R u i o - 1, h⟩ ∧
        (decode (R.lt (v + 1) j).reg).mode = 1 ∧
        (∀ a, (R.lt (v + 1) a).mem.data.val = 1 → R.pos (v + 1) a = R.pos (v + 1) j →
          (R.lt (u + 1) a).mem.data.val = 1 ∨
          ((R.lt (u + 1) a).mem.data.val = 3 ∧ (decode (R.lt (u + 1) a).reg).par = R.lab o + 1 ∧
            (decode (R.lt (u + 1) a).reg).pAt = RT.want R u i o - 1)) ∧
        ((∃ a, (R.lt (u + 1) a).mem.data.val = 3 ∧
            (decode (R.lt (u + 1) a).reg).par = R.lab o + 1 ∧
            (decode (R.lt (u + 1) a).reg).pAt = RT.want R u i o - 1) →
          ∃ a, (R.lt (u + 1) a).mem.data.val = 3 ∧
            (decode (R.lt (u + 1) a).reg).par = R.lab o + 1 ∧
            (decode (R.lt (u + 1) a).reg).pAt = RT.want R u i o - 1 ∧
            (R.lt (v + 1) a).mem.data.val = 1 ∧ R.pos (v + 1) a = R.pos (v + 1) j)) ∨
     (RT.want R u i o = 0 ∧ 0 < (decode (R.lt (u + 1) o).reg).par ∧
      ∃ h : (decode (R.lt (u + 1) o).reg).pPort < D, ∀ j, IsMember R (v + 1) j →
        R.pos (v + 1) j = R.G.nbr (R.pos (u + 1) i) ⟨(decode (R.lt (u + 1) o).reg).pPort, h⟩ ∧
        (decode (R.lt (v + 1) j).reg).mode = 2 ∧
        (decode (R.lt (v + 1) j).reg).carry = (decode (R.lt (u + 1) o).reg).sib ∧
        (∀ a, (R.lt (v + 1) a).mem.data.val = 1 → R.pos (v + 1) a = R.pos (v + 1) j →
          (R.lt (u + 1) a).mem.data.val = 1 ∨
          ((R.lt (u + 1) a).mem.data.val = 3 ∧ R.lab a + 1 = (decode (R.lt (u + 1) o).reg).par)) ∧
        ((∃ a, (R.lt (u + 1) a).mem.data.val = 3 ∧
            R.lab a + 1 = (decode (R.lt (u + 1) o).reg).par) →
          ∃ a, (R.lt (u + 1) a).mem.data.val = 3 ∧
            R.lab a + 1 = (decode (R.lt (u + 1) o).reg).par ∧
            (R.lt (v + 1) a).mem.data.val = 1 ∧ R.pos (v + 1) a = R.pos (v + 1) j))) := by
  classical
  have hinv := macroInv_run R hroot hinit
  have hbar := hEu.2.1
  obtain ⟨-, hbar2⟩ := id hbar
  obtain ⟨G, m, hGc, hm2, hctx⟩ := (hinv (u + 1) (by omega)).2.2.1 hbar
  have hmi : (decode (R.lt (u + 1) i).reg).mode = m := (hctx i i hi hi).2.1
  have hm0 : m ≠ 0 := by rw [← hmi]; exact hEu.2.2 i hi
  obtain ⟨c, hc⟩ : ∃ c, (decode (R.lt (u + 1) i).reg).carry = c := ⟨_, rfl⟩
  obtain ⟨ov, hov⟩ : ∃ ov, ov = viewOf (R.lt (u + 1) o) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = min (decideRet ov [] m c G).port (k + D + 8) := ⟨_, rfl⟩
  obtain ⟨G', hG1, hG2⟩ : ∃ G', ((∃ j, (R.lt (u + 1) j).mem.data.val = 3 ∧
      RS.prd ov m c (viewOf (R.lt (u + 1) j)) = true) → G' = G - 1) ∧
      ((¬ ∃ j, (R.lt (u + 1) j).mem.data.val = 3 ∧
        RS.prd ov m c (viewOf (R.lt (u + 1) j)) = true) → G' = G) := by
    by_cases h : ∃ j, (R.lt (u + 1) j).mem.data.val = 3 ∧
        RS.prd ov m c (viewOf (R.lt (u + 1) j)) = true
    · exact ⟨G - 1, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨G, fun h' => absurd h' h, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = if h : P < D then R.G.nbr (R.pos (u + 1) i) ⟨P, h⟩
      else R.pos (u + 1) i := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : RS.Par n k, p = ⟨R.pos (u + 1) i, y, m, c, G, P, G', ov, o⟩ :=
    ⟨_, rfl⟩
  have hpx : p.x = R.pos (u + 1) i := by rw [hp]
  have hpm : p.m = m := by rw [hp]
  have hpc : p.c = c := by rw [hp]
  have hpov : p.ov = ov := by rw [hp]
  have hpG : p.G = G := by rw [hp]
  have S : RS.Setup R (u + 1) p :=
    { hroot := hroot
      hinv := fun w hw => hinv w (by omega)
      hb := fun w hw => basic_run R hinit w (by omega)
      hm0 := by rw [hpm]; exact hm0
      hm2 := by rw [hpm]; exact hm2
      hG := by rw [hpG]; exact hGc
      hctx := fun j hj => by
        rw [hp]
        exact ⟨(hbar2 j i hj hi).1, (hbar2 j i hj hi).2, (hctx j i hj hi).2.1,
          ((hctx j i hj hi).2.2.2 hm0).trans hc, (hctx j i hj hi).1⟩
      ho1 := by rw [hp]; exact ho1
      hox := by rw [hp]; exact hox
      homin := fun j h1 h2 => by rw [hp]; exact homin j h1 (by rw [h2, hpx])
      hov := by rw [hp]; exact hov
      hG1 := fun h => by rw [hp]; exact hG1 (by rw [hp] at h; exact h)
      hG2 := fun h => by rw [hp]; exact hG2 (by rw [hp] at h; exact h)
      hP := by rw [hp]; exact hP
      hy := by rw [hp]; exact hy }
  obtain ⟨hPhT, hnX, hExT⟩ := AR.run S huv hEv hno hi
  have hT : ∀ j, IsMember R (u + 1) j →
      RS.SC R (u + 1) p (v + 1) j ∨ RS.SD R (u + 1) p (v + 1) j := by
    intro j hj
    rcases hPhT.2.1 j hj with h | h | h | h
    · exact absurd ⟨j, hj, Or.inl h⟩ hnX
    · exact absurd ⟨j, hj, Or.inr h⟩ hnX
    · exact Or.inl h
    · exact Or.inr h
  have hmemT : ∀ j, IsMember R (v + 1) j →
      IsMember R (u + 1) j ∧ RS.SC R (u + 1) p (v + 1) j := by
    intro j hj
    have hjt := RS.mem_of S hPhT hj
    refine ⟨hjt, ?_⟩
    rcases hT j hjt with h | h
    · exact h
    · exfalso; unfold IsMember at hj; have := h.1; omega
  have hsetT : ∀ a, (R.lt (v + 1) a).mem.data.val = 1 → R.pos (v + 1) a = p.y →
      (R.lt (u + 1) a).mem.data.val = 1 ∨ RS.Match R (u + 1) p a := by
    intro a h1 _
    by_cases ham : IsMember R (u + 1) a
    · right
      rcases hT a ham with h | h
      · exfalso; have := h.2.2.1; unfold IsMember at ham; omega
      · exact ((hExT a ham).2.2 h).2
    · left; exact RS.role_nm S ham
  have hmatchT : ∀ a, RS.Match R (u + 1) p a →
      (R.lt (v + 1) a).mem.data.val = 1 ∧ R.pos (v + 1) a = p.y := by
    intro a hM
    have ham : IsMember R (u + 1) a := Or.inr hM.1
    rcases hPhT.2.1 a ham with h | h | h | h
    · exact absurd ⟨a, ham, Or.inl h⟩ hnX
    · exact absurd ⟨a, ham, Or.inr h⟩ hnX
    · exact absurd hM h.2.2.2.2.2.2
    · exact ⟨h.1, ((hExT a ham).2.2 h).1⟩
  obtain ⟨j0, hj0⟩ := hEv.2.1.1
  obtain ⟨hj0t, hj0C⟩ := hmemT j0 hj0
  have hK6 := ((hExT j0 hj0t).2.1 hj0C).2.2
  have hPD : p.P < D := by
    by_contra h
    exact hj0C.2.1 (by rw [S.hy]; simp only [h, ↓reduceDIte])
  have hyv : p.y = R.G.nbr (R.pos (u + 1) i) ⟨p.P, hPD⟩ := by
    rw [S.hy]; simp only [hPD, ↓reduceDIte, hpx]
  have hovr : p.ov.r = decode (R.lt (u + 1) o).reg := by rw [hpov, hov]; rfl
  have hovl : p.ov.lab = R.lab o := by rw [hpov, hov, RS.viewOf_eq]
  have hWp : (if p.m == 1 then p.ov.r.last else p.c) = RT.want R u i o := by
    rw [hpm, hovr, hpc, ← hc]
    unfold RT.want
    rw [hmi]
    by_cases h : m = 1
    · subst h; rfl
    · simp [h]
  have hPe0 := S.hP
  refine ⟨fun a ha => ?_, ?_⟩
  · have han : ¬ IsMember R (u + 1) a := by unfold IsMember; omega
    obtain ⟨e1, -, e3⟩ := hPhT.1 a han
    exact ⟨e1.trans ha, e3⟩
  rw [← hWp]
  rcases Nat.eq_zero_or_pos (if p.m == 1 then p.ov.r.last else p.c) with h0 | hpos
  · -- `want = 0`: up to the parent
    have hpar : p.ov.r.par ≠ 0 := fun hp0 =>
      hK6 (by rw [AR.dr_par0 p.ov p.m p.c p.G h0 hp0]; omega)
    obtain ⟨-, dp, dm, dc⟩ := AR.dr_par p.ov p.m p.c p.G h0 hpar
    rw [dp] at hPe0
    have hPe : p.P = p.ov.r.pPort := by omega
    have hpp : (decode (R.lt (u + 1) o).reg).pPort < D := by rw [← hovr, ← hPe]; exact hPD
    have hpp2 : p.P = (decode (R.lt (u + 1) o).reg).pPort := by rw [hPe, hovr]
    have hfin : (⟨p.P, hPD⟩ : Fin D) = ⟨(decode (R.lt (u + 1) o).reg).pPort, hpp⟩ :=
      by simp only [hpp2]
    have hsb : (decode (R.lt (u + 1) o).reg).sib ≤ k + D + 8 :=
      (RS.run_regOk R (u + 1) o).2.2 _ (by simp [Reg.toList])
    right
    refine ⟨h0, by rw [← hovr]; omega, hpp, fun j hj => ?_⟩
    obtain ⟨hjt, hjC⟩ := hmemT j hj
    obtain ⟨em, ec, -⟩ := (hExT j hjt).2.1 hjC
    refine ⟨by rw [hjC.1, hyv, hfin], by rw [em, dm]; omega,
      by rw [ec, dc, hovr]; omega, fun a ha1 hapos => ?_, fun ⟨a, ha3, hapar⟩ => ?_⟩
    · rcases hsetT a ha1 (by rw [hapos, hjC.1]) with h | hM
      · exact Or.inl h
      · refine Or.inr ⟨hM.1, ?_⟩
        have := (AR.prd_zero p.ov p.m p.c _ h0).1 hM.2
        rw [hovr] at this
        simpa [RS.viewOf_eq] using this
    · have hM : RS.Match R (u + 1) p a :=
        ⟨ha3, (AR.prd_zero p.ov p.m p.c _ h0).2 (by rw [hovr]; simpa [RS.viewOf_eq] using hapar)⟩
      obtain ⟨r1, r2⟩ := hmatchT a hM
      exact ⟨a, ha3, hapar, r1, by rw [r2, hjC.1]⟩
  · -- `want > 0`: down to the child at port `want - 1`
    obtain ⟨-, dp, dm⟩ := AR.dr_pos p.ov p.m p.c p.G hpos
    rw [dp] at hPe0
    have hPe : p.P = (if p.m == 1 then p.ov.r.last else p.c) - 1 := by omega
    have hwD : (if p.m == 1 then p.ov.r.last else p.c) - 1 < D := by omega
    have hfin : (⟨p.P, hPD⟩ : Fin D) = ⟨(if p.m == 1 then p.ov.r.last else p.c) - 1, hwD⟩ :=
      Fin.ext hPe
    left
    refine ⟨hpos, hwD, fun j hj => ?_⟩
    obtain ⟨hjt, hjC⟩ := hmemT j hj
    obtain ⟨em, -, -⟩ := (hExT j hjt).2.1 hjC
    refine ⟨by rw [hjC.1, hyv, hfin], by rw [em, dm]; omega, fun a ha1 hapos => ?_,
      fun ⟨a, ha3, hapar, hapat⟩ => ?_⟩
    · rcases hsetT a ha1 (by rw [hapos, hjC.1]) with h | hM
      · exact Or.inl h
      · refine Or.inr ⟨hM.1, ?_⟩
        have := (AR.prd_pos p.ov p.m p.c _ hpos).1 hM.2
        rw [hovl] at this
        exact this
    · have hM : RS.Match R (u + 1) p a :=
        ⟨ha3, (AR.prd_pos p.ov p.m p.c _ hpos).2 ⟨by rw [hovl]; exact hapar, hapat⟩⟩
      obtain ⟨r1, r2⟩ := hmatchT a hM
      exact ⟨a, ha3, hapar, hapat, r1, by rw [r2, hjC.1]⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
