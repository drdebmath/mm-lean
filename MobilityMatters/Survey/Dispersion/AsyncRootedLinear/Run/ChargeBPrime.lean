module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeCnt
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshAnchor
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsStopClosedInv

@[expose] public section

/-!
# Runs of `rootedRule`: clause (B') after one round (hub task 4095 split)

One-round preservation for the joint charge invariant `CI.Joint` (`Run/ChargeCnt.lean`), used by
`CI.inv_all_of_step` and `rootedRule_chargeOk` in `Run/ChargeInv.lean`. Hypotheses: a graph without
self-loops (`hloop`; with `TC.Loop0Ok` it gives `loop0 = 0`), the traversal certificate `TC.Cert` and the
helper chains `FF.ChainOk` at `t`, the whole joint invariant at `t`, and an unsettled agent at `t` and at
`t + 1`. Keep the pending designee: with settled witnesses only the clause fails (k=4, seed 5, schedule 0, t=27). Tools: `CI.vacOK_false_noAnch`-style facts on `vacOK` (Rule.lean l.433), `decideDfs` (l.452-506), the designee record of `stepMember` stage `3`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (cf. Lemma 7 p. 18, Alg. 5): (B') after one round | `CI.bPrime_succ` | PROVED |
| ours: before its first departure an owner holds the dfs group, its anchored helper is its parent, its anchor record is fresh | `BP.At`, `BP.Anc`, `BP.Ret`, `BP.Rec`, `BP.aux_all` | PROVED |
| ours: the first departure of an owner without anchored helper | `BP.core` | PROVED |
| ours: one round of a settled agent; a member that settles; the witness child persists | `BP.ack`, `BP.settle`, `BP.keep` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. Graphs: no self-loops
([Pattanayak2025OptimalAsync] p. 5 "simple graph").
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## The probe order -/

/-- The step of `uniq`. -/
def BP.ustep (acc : List ℕ) (a : ℕ) : List ℕ := if acc.contains a then acc else acc ++ [a]

theorem BP.foldl_ext : ∀ (l acc : List ℕ), ∃ X, l.foldl BP.ustep acc = acc ++ X ∧
    ∀ y ∈ X, y ∈ l ∧ y ∉ acc
  | [], acc => ⟨[], by simp, by simp⟩
  | a :: l, acc => by
    obtain ⟨X, hX, hXm⟩ := BP.foldl_ext l (BP.ustep acc a)
    simp only [List.foldl_cons]
    have hmem : (acc.contains a = true) ↔ a ∈ acc := by simp
    by_cases ha : acc.contains a = true
    · have e : BP.ustep acc a = acc := by simp only [BP.ustep, ite_eq_left ha]
      rw [e] at hX hXm ⊢
      exact ⟨X, hX, fun y hy => ⟨List.mem_cons_of_mem _ (hXm y hy).1, (hXm y hy).2⟩⟩
    · have e : BP.ustep acc a = acc ++ [a] := by simp only [BP.ustep, ite_eq_right ha]
      rw [e] at hX hXm ⊢
      refine ⟨a :: X, by rw [hX]; simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨List.mem_cons_self, fun h => ha (hmem.mpr h)⟩
      · have := hXm y hy
        exact ⟨List.mem_cons_of_mem _ this.1, fun h => this.2 (List.mem_append_left _ h)⟩

/-- **The probe order lists `R0` early** (no loop at port `0`): if a later entry `j ≥ i` is entered by
port `0` from its far end, then entry `i` is port `0` or entered by port `0` too. -/
theorem BP.po_r0 (deg : ℕ) (revN : ℕ → ℕ) (o : Reg) (hl : o.loop0 = 0) {i j : ℕ} (hij : i ≤ j)
    (hj : j < (probeOrder deg revN o).length)
    (hR : revN ((probeOrder deg revN o).getD j 0) = 0) :
    (probeOrder deg revN o).getD i 0 = 0 ∨ revN ((probeOrder deg revN o).getD i 0) = 0 := by
  unfold probeOrder at hj hR ⊢
  simp only [hl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hj hR ⊢
  generalize hA : [0] ++ (List.range deg).filter (fun p => revN p == 0) = A at hj hR ⊢
  obtain ⟨X, hX, hXm⟩ := BP.foldl_ext (List.range deg) (uniq A)
  have hU : uniq (A ++ List.range deg) = uniq A ++ X := by
    rw [← hX]
    show (A ++ List.range deg).foldl BP.ustep [] = _
    rw [List.foldl_append]; rfl
  rw [hU, List.filter_append] at hj hR ⊢
  generalize hP : (fun p => decide (p < deg) && !(decide (0 < o.par) && p == o.pPort)) = P
    at hj hR ⊢
  have h2 : ∀ y ∈ X.filter P, revN y ≠ 0 := by
    intro y hy hr
    obtain ⟨hy1, hy2⟩ := hXm y (List.mem_of_mem_filter hy)
    apply hy2
    unfold uniq
    apply cl_uniq_mem_aux A [] y (Or.inr ?_)
    rw [← hA]
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨hy1, by simpa using hr⟩)
  have h1 : ∀ x ∈ (uniq A).filter P, x = 0 ∨ revN x = 0 := by
    intro x hx
    have hx := List.mem_of_mem_filter hx
    obtain ⟨Y, hY, hYm⟩ := BP.foldl_ext A []
    have e : uniq A = Y := by
      have : uniq A = A.foldl BP.ustep [] := rfl
      rw [this, hY]; rfl
    rw [e] at hx
    have hx := (hYm x hx).1
    rw [← hA] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (by simpa using hx)
    · exact Or.inr (by simpa using (List.mem_filter.mp hx).2)
  generalize (uniq A).filter P = l1 at h1 hj hR ⊢
  generalize X.filter P = l2 at h2 hj hR ⊢
  have hg : ∀ {l : List ℕ} {i : ℕ} (h : i < l.length), l.getD i 0 = l[i] := by
    intro l i h; simp [List.getD_eq_getElem?_getD, h]
  have hj1 : j < l1.length := by
    by_contra hc
    push Not at hc
    have hlt : j - l1.length < l2.length := by simp at hj; omega
    apply h2 _ (List.getElem_mem hlt)
    rw [hg hj, List.getElem_append_right hc] at hR
    exact hR
  rw [hg (by simp; omega), List.getElem_append_left (by omega)]
  exact h1 _ (List.getElem_mem _)

/-- Port `0` is the first probe entry, unless it is the parent port. -/
theorem BP.po_head (deg : ℕ) (revN : ℕ → ℕ) (r : Reg)
    (hl : r.loop0 = 0) (hd : 0 < deg) (hp : 0 < r.par → r.pPort ≠ 0) :
    (probeOrder deg revN r).getD 0 0 = 0 ∧ 0 < (probeOrder deg revN r).length := by
  unfold probeOrder uniq
  have hpre : (if r.loop0 == 1 then [0, 1] else [0]) = [0] := by simp [hl]
  rw [hpre]
  simp only [List.cons_append, List.foldl, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
    List.nil_append]
  obtain ⟨tail, htail⟩ := cl_uniq_head_aux
    ((List.range deg).filter (fun p => revN p == 0) ++ List.range deg) 0 []
  rw [htail]
  have hf : (decide (0 < deg) && !(decide (0 < r.par) && (0 == r.pPort))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨hd, by by_cases h : 0 < r.par; exact Or.inr (hp h).symm; exact Or.inl h⟩
  rw [List.filter_cons_of_pos (p := fun p => decide (p < deg) && !(decide (0 < r.par) && p == r.pPort)) hf]
  exact ⟨rfl, by simp⟩

/-! ## The vacating test and the DFS decision -/

/-- **The vacating test without anchored helpers**: if it fails, the anchor is unknown or the
`f`-depth plus the openness exceeds `2`. -/
theorem BP.vac_false (H : List View) (ℓ fl : ℕ) (opn : Bool)
    (h : ∀ v ∈ H, v.r.fLab ≠ ℓ + 2) (hv : vacOK H ℓ fl opn = false) :
    fl < 2 ∨ 2 < 1 + depthL H 3 (fl - 2) + b2n opn := by
  have e : ehL H 3 ℓ (b2n opn) = b2n opn := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, ehL.eq_2]
    have : H.filter (fun h => h.r.fLab == ℓ + 2) = [] :=
      List.filter_eq_nil_iff.mpr (fun v hv => by simpa using h v hv)
    rw [this]; rfl
  unfold vacOK at hv
  rw [e] at hv
  simpa only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] using hv

theorem BP.depth_none (H : List View) (f ℓ : ℕ) (h : ∀ v ∈ H, v.lab ≠ ℓ) :
    depthL H (f + 1) ℓ = 0 := by
  rw [depthL.eq_2]
  have : H.find? (fun h => h.lab == ℓ) = none :=
    List.find?_eq_none.mpr (fun v hv => by simpa using h v hv)
  rw [this]

/-- The new owner's label of a forward decision (`newOwner` in `decideDfs`). -/
def BP.nu (ms : List View) : ℕ :=
  ((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
    ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab

theorem BP.nu_mem (ms : List View) (hex : ∃ v ∈ ms, v.role = 2) :
    ∃ v ∈ ms, v.role = 2 ∧ BP.nu ms = v.lab := by
  obtain ⟨w, hw, hw2⟩ := hex
  have hwU : w ∈ ms.filter (fun m : View => m.role == 2) :=
    List.mem_filter.mpr ⟨hw, by simpa using hw2⟩
  unfold BP.nu
  generalize hU : ms.filter (fun m : View => m.role == 2) = U at hwU
  cases U with
  | nil => cases hwU
  | cons a U =>
    have key : ∀ v ∈ a :: U, v ∈ ms ∧ v.role = 2 := fun v hv => by
      rw [← hU, List.mem_filter] at hv; exact ⟨hv.1, by simpa using hv.2⟩
    rcases TC.foldl_min_mem ((a :: U).map (·.lab)) ((a :: U).headD ⟨0, 0, {}⟩).lab with e | e
    · exact ⟨a, (key a List.mem_cons_self).1, (key a List.mem_cons_self).2, e⟩
    · obtain ⟨v, hv, hv'⟩ := List.mem_map.mp e
      exact ⟨v, (key v hv).1, (key v hv).2, hv'.symm⟩

/-- A decision that switches to Retrace designates the only unsettled member. -/
theorem BP.mode_one (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hm : (decideDfs deg revN o ms G).mode' ≠ 0) (u : View) (hu : u ∈ ms) (hu2 : u.role = 2) :
    (decideDfs deg revN o ms G).new = u.lab + 1 := by
  have huU : u ∈ ms.filter (fun m : View => m.role == 2) :=
    List.mem_filter.mpr ⟨hu, by simpa using hu2⟩
  have key : (ms.filter (fun m : View => m.role == 2)).length ≤ 1 → BP.nu ms = u.lab := by
    intro hl
    unfold BP.nu
    generalize ms.filter (fun m : View => m.role == 2) = U at huU hl
    match U, huU, hl with
    | [a], huU, _ =>
      rw [List.mem_singleton] at huU
      subst huU; simp
    | a :: b :: U, _, hl => simp at hl
  generalize hd : decideDfs deg revN o ms G = d at hm ⊢
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst hd; exact absurd rfl hm
  · split at hd
    · split at hd
      · split at hd
        · subst hd; exact absurd rfl hm
        · subst hd; exact absurd rfl hm
      · subst hd; exact absurd rfl hm
    · subst hd
      dsimp only at hm ⊢
      by_cases hl : (ms.filter (fun m : View => m.role == 2)).length ≤ 1
      · exact congrArg (· + 1) (key hl)
      · rw [ite_eq_right hl] at hm; exact absurd rfl hm

set_option maxHeartbeats 800000 in
/-- **The branches of the DFS decision** at an owner with a parent and no loop at port `0`. -/
theorem BP.dd (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hl0 : o.r.loop0 = 0) (hpar : 0 < o.r.par)
    (hLF : ¬ ∃ m ∈ ms, 0 < m.r.job ∧ (probeOrder deg revN o.r).getD (m.r.job - 1) 0 = 0 ∧
      resolve ms m = some o.lab) :
    ((∀ m ∈ ms, 0 < m.r.job → resolve ms m ≠ none) ∧ (decideDfs deg revN o ms G).kind = 1 ∧
      (decideDfs deg revN o ms G).vac = false ∧
      (decideDfs deg revN o ms G).oreg.dep = o.r.dep ∧
      (decideDfs deg revN o ms G).oreg.fLab = (TC.lrn deg revN o ms).1) ∨
    ((∀ m ∈ ms, 0 < m.r.job → resolve ms m ≠ none) ∧ (decideDfs deg revN o ms G).kind = 3 ∧
      (decideDfs deg revN o ms G).oreg.dep = 1 ∧
      (decideDfs deg revN o ms G).oreg.fLab = (TC.lrn deg revN o ms).1 ∧
      (decideDfs deg revN o ms G).vac = (o.r.dep == 0 &&
        vacOK (ms.filter (fun h => h.role == 3)) o.lab (TC.lrn deg revN o ms).1 false)) ∨
    (∃ i, (∃ m ∈ ms, 0 < m.r.job ∧ resolve ms m = none ∧ i = m.r.job - 1) ∧
      (∀ m ∈ ms, 0 < m.r.job → resolve ms m = none → i ≤ m.r.job - 1) ∧
      (decideDfs deg revN o ms G).kind = 2 ∧
      (decideDfs deg revN o ms G).port = (probeOrder deg revN o.r).getD i 0 ∧
      (decideDfs deg revN o ms G).new = BP.nu ms + 1 ∧
      (decideDfs deg revN o ms G).oreg.dep = 1 ∧
      ((probeOrder deg revN o.r).getD i 0 = 0 → (TC.lrn deg revN o ms).1 = 1 →
        (decideDfs deg revN o ms G).oreg.fLab = BP.nu ms + 2) ∧
      ((TC.lrn deg revN o ms).1 ≠ 1 →
        (decideDfs deg revN o ms G).oreg.fLab = (TC.lrn deg revN o ms).1) ∧
      ∃ opn : Bool, (opn = true → ∃ j, i ≤ j ∧ j < (probeOrder deg revN o.r).length ∧
          revN ((probeOrder deg revN o.r).getD j 0) = 0) ∧
        (decideDfs deg revN o ms G).vac = (o.r.dep == 0 &&
          vacOK (ms.filter (fun h => h.role == 3)) o.lab
            (decideDfs deg revN o ms G).oreg.fLab opn)) := by
  have hcp : TC.cp o.r = 0 := by unfold TC.cp; simp [hl0]
  generalize hd : decideDfs deg revN o ms G = d
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · rename_i hc
    exfalso; apply hLF
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
    obtain ⟨-, e, he, h1, h2⟩ := hc
    obtain ⟨m, hm, hj, rfl⟩ := TC.an_prb_mem (ms := ms) he
    exact ⟨m, hm, hj, h1, h2⟩
  · have hmemU : ∀ m ∈ ms, 0 < m.r.job → resolve ms m = none →
        m.r.job - 1 ∈ ((TC.prb ms).filter (fun e => e.2.isNone)).map (·.1) := by
      intro m hm hj hr
      refine List.mem_map.mpr ⟨(m.r.job - 1, none), List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      exact List.mem_filterMap.mpr ⟨m, hm, by rw [ite_eq_left hj, hr]⟩
    split at hd
    · rename_i hU
      have hall : ∀ m ∈ ms, 0 < m.r.job → resolve ms m ≠ none := by
        intro m hm hj hr
        have := hmemU m hm hj hr
        unfold TC.prb at this
        rw [hU] at this; cases this
      split at hd
      · rw [ite_eq_left (by simpa using hpar)] at hd
        right; left
        subst hd
        exact ⟨hall, rfl, rfl, rfl, rfl⟩
      · left
        subst hd
        exact ⟨hall, rfl, rfl, rfl, rfl⟩
    · rename_i i0 is hU
      right; right
      have hU' : ((TC.prb ms).filter (fun e => e.2.isNone)).map (·.1) = i0 :: is := hU
      have hle : ∀ x ∈ i0 :: is, is.foldl min i0 ≤ x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact TC.foldl_min_le_init is x
        · exact TC.foldl_min_le_mem is i0 _ h'
      have hmi : is.foldl min i0 ∈ i0 :: is := by
        rcases TC.foldl_min_mem is i0 with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
      refine ⟨is.foldl min i0, ?_, fun m hm hj hr => hle _ (hU' ▸ hmemU m hm hj hr), ?_⟩
      · rw [← hU'] at hmi
        obtain ⟨e, he, heq⟩ := List.mem_map.mp hmi
        obtain ⟨he1, he2⟩ := List.mem_filter.mp he
        obtain ⟨m, hm, hj, rfl⟩ := TC.an_prb_mem he1
        exact ⟨m, hm, hj, Option.isNone_iff_eq_none.mp he2, heq.symm⟩
      · have e1 : d.oreg.fLab = (if ((probeOrder deg revN o.r).getD (is.foldl min i0) 0 == TC.cp o.r &&
            (TC.lrn deg revN o ms).1 == 1) = true then (BP.nu ms + 2,
              revN ((probeOrder deg revN o.r).getD (is.foldl min i0) 0))
            else TC.lrn deg revN o ms).1 := by subst hd; rfl
        refine ⟨by subst hd; rfl, by subst hd; rfl, by subst hd; rfl, by subst hd; rfl, ?_, ?_,
          (List.range (probeOrder deg revN o.r).length).any (fun j =>
            decide (is.foldl min i0 ≤ j) && revN ((probeOrder deg revN o.r).getD j 0) == 0), ?_, ?_⟩
        · intro hp hL
          rw [e1, hcp, hp, hL]; rfl
        · intro hL
          rw [e1, ite_eq_right (by simp [hL])]
        · intro ho
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq] at ho
          obtain ⟨j, h1, h2, h3⟩ := ho
          exact ⟨j, h2, h1, h3⟩
        · subst hd
          dsimp only
          rw [show decide (0 < o.r.par) = true by simpa using hpar, Bool.and_true]

/-! ## Shapes of one step -/

/-- The acknowledgement of a settled agent, with its vacating bit. -/
theorem BP.set_out (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    stepSettled deg revN me os = ⟨1, me.r, none⟩ ∨
    ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
      ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
      me.r.tick ≠ g0.r.dtgt ∧ g0.r.stage = 4 ∧
      (stepSettled deg revN me os).reg.dep = (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg.dep ∧
      (stepSettled deg revN me os).reg.fLab = (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg.fLab ∧
      (((stepSettled deg revN me os).role = 1 ∧ (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).vac =
            false) ∨
        ((stepSettled deg revN me os).role = 3 ∧ (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).vac =
            true)) := by
  unfold stepSettled
  simp only []
  split
  · left; rfl
  · rename_i g0 hg
    split_ifs with hc hv
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, rfl, rfl, Or.inr ⟨rfl, hv⟩⟩
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, rfl, rfl, Or.inl ⟨rfl, by simpa using hv⟩⟩
    · left; rfl

/-- A member keeps its role or executes its record. -/
theorem BP.mem_exec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = me.role ∨ stepMember deg revN me os = execute me := by
  unfold stepMember
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inl (CI.walk_role _ _ _ _)
    | exact Or.inr rfl
    | exact Or.inl rfl

/-- The home fields survive the settling. -/
theorem BP.exec_settle (me : View) (h : (execute me).role ≠ me.role) :
    (execute me).reg = homeOnly me.r := by
  unfold execute at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> first | rfl | exact absurd rfl h

theorem BP.dd_keep (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.dkind = o.r.dkind ∧
    (decideDfs deg revN o ms G).oreg.dnew = o.r.dnew := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

/-- A member that names itself as forward designee did so before, or writes a fresh record with
`dep = 0` and `ptr = 0`. -/
def BP.DM (me : View) (out : Out) : Prop :=
  out.reg.stage = 4 → out.reg.dkind = 2 → out.reg.dnew = me.lab + 1 →
    (me.r.stage = 4 ∧ me.r.dkind = 2 ∧ me.r.dnew = me.lab + 1) ∨
    (out.reg.dep = 0 ∧ out.reg.ptr = 0)

theorem BP.dm_exec (me : View) : BP.DM me (execute me) := by
  intro h1 h2 h3
  have e := (TC.an_exec me).2 h1
  rw [e] at h1 h2 h3
  exact Or.inl ⟨h1, h2, h3⟩

theorem BP.dm_nd (me : View) (d : Dec) (hc : ¬ (d.kind == 2 && me.lab + 1 == d.new) = true) :
    BP.DM me ⟨me.role, withDec me.r d, none⟩ := by
  intro _ h2 h3
  exfalso; apply hc
  change d.kind = 2 at h2
  change d.new = me.lab + 1 at h3
  simp [h2, h3]

theorem BP.dm_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    BP.DM me (stepMember deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact fun h => absurd h (TC.tk_walk_f deg revN me os h2).2.2.2.2
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, h0, beq_iff_eq, h2, ite_true, ite_false]
      split <;> first | (exfalso; omega) | exact fun h1 h2 h3 => Or.inl ⟨h1, h2, h3⟩
    all_goals simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false]
    all_goals split
    all_goals (try split)
    all_goals (try split)
    all_goals first
        | (exfalso; omega)
        | exact fun h1 h2 h3 => Or.inl ⟨h1, h2, h3⟩
        | exact BP.dm_exec _
        | exact BP.dm_nd _ _ ‹_›
        | exact fun _ h2 h3 => Or.inl ⟨hS, (BP.dd_keep _ _ _ _ _).1.symm.trans h2,
            (BP.dd_keep _ _ _ _ _).2.symm.trans h3⟩
        | exact fun _ _ _ => Or.inr ⟨rfl, rfl⟩
        | exact fun h => absurd h (by simp)
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact fun h1 h2 h3 => Or.inl ⟨h1, h2, h3⟩
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact fun h1 h2 h3 => Or.inl ⟨h1, h2, h3⟩
        | exact BP.dm_exec _
        | exact fun _ h2 => absurd h2 (TC.an_ret_kind _ _ _ _ _)

/-! ## One round of an agent along the run -/

theorem BP.dr {r r' : Reg} (e : decRec r = decRec r') :
    r.dkind = r'.dkind ∧ r.dport = r'.dport ∧ r.dnew = r'.dnew ∧ r.dtgt = r'.dtgt ∧
      r.dhead = r'.dhead ∧ r.dmode = r'.dmode := by
  simp only [decRec, List.cons.injEq] at e
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1⟩

theorem BP.dmap {r r' : Reg} {d : Dec} {B : ℕ}
    (e : decRec r' = (decRec (withDec r d)).map (fun x => min x B)) :
    r'.dnew = min d.new B ∧ r'.dtgt = min d.oreg.tick B ∧ r'.dmode = min d.mode' B := by
  simp only [decRec, withDec, List.map_cons, List.map_nil, List.cons.injEq] at e
  exact ⟨e.2.2.1, e.2.2.2.1, e.2.2.2.2.2.2.1⟩

theorem BP.fin {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.dep = min r.dep (k + D + 8) ∧ r'.fLab = min r.fLab (k + D + 8) ∧
    r'.ptr = min r.ptr (k + D + 8) ∧ r'.par = min r.par (k + D + 8) ∧
    r'.pPort = min r.pPort (k + D + 8) ∧ r'.tick = min r.tick (k + D + 8) ∧
    r'.stage = min r.stage (k + D + 8) ∧ r'.dkind = min r.dkind (k + D + 8) ∧
    r'.dnew = min r.dnew (k + D + 8) := by
  subst h; cases r; simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

theorem BP.role {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k) :
    (R.lt t x).mem.data.val = 1 ∨ IsMember R t x := FF.ch_role R h x

theorem BP.wd {r : Reg} {d : Dec} (h : r = withDec r d) :
    r.dkind = d.kind ∧ r.dport = d.port ∧ r.dnew = d.new := by
  generalize h2 : withDec r d = s at h
  subst h; rw [← h2]; exact ⟨rfl, rfl, rfl⟩

theorem BP.hom {D k : ℕ} {r' r : Reg} (h : r' = finish D k (homeOnly r)) (h' : finish D k r = r) :
    r'.dep = r.dep ∧ r'.fLab = r.fLab ∧ r'.ptr = r.ptr ∧ r'.par = r.par ∧ r'.pPort = r.pPort := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := BP.fin h
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := BP.fin h'.symm
  exact ⟨e1.trans s1.symm, e2.trans s2.symm, e3.trans s3.symm, e4.trans s4.symm, e5.trans s5.symm⟩

/-- The data of an acknowledgement by the settled agent `c` in round `t`, read from member `w`. -/
structure BP.Ack {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (c w : Fin k) (d : Dec) : Prop where
  mem : IsMember R t w
  all : ∀ j, IsMember R t j → R.pos t j = R.pos t c ∧ (decode (R.lt t j).reg).stage = 4 ∧
    (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab c ∧
    ¬ TC.Acked R t j
  dec : d = decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
    (TC.msAt R t w) (decode (R.lt t w).reg).gsz
  rcd : ∀ j, IsMember R t j → (decode (R.lt t j).reg).dkind = d.kind ∧
    (decode (R.lt t j).reg).dport = d.port ∧ (decode (R.lt t j).reg).dnew = d.new
  dep : (decode (R.lt (t + 1) c).reg).dep = min d.oreg.dep (k + D + 8)
  flab : (decode (R.lt (t + 1) c).reg).fLab = min d.oreg.fLab (k + D + 8)
  out : ((R.lt (t + 1) c).mem.data.val = 1 ∧ d.vac = false) ∨
    ((R.lt (t + 1) c).mem.data.val = 3 ∧ d.vac = true)

/-- **One round of a settled agent**: its light is kept, or it acknowledges its group. -/
theorem BP.ack {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h1 : (R.lt t c).mem.data.val = 1) :
    ((R.lt (t + 1) c).mem.data.val = 1 ∧
      decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg) ∨ ∃ w d, BP.Ack R t c w d := by
  by_cases ha : c ∈ R.act t
  swap
  · rw [(R.hidle t c ha).2]; exact Or.inl ⟨h1, rfl⟩
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (h.basic.1 c) (h.basic.2.1 c)
  have hstep := (FF.ch_stepS R t c h1).symm.trans hout
  have hS := BP.set_out (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
  rw [hstep] at hS
  rcases hS with hk | ⟨g0, hg0, hlen, htk, hg4, hd1, hd2, hro⟩
  · left
    rw [hk] at hdec hrol
    exact ⟨hrol, hdec.trans (FF.ch_same R h c)⟩
  right
  obtain ⟨w, rfl, hw, hw4, hwm, hwh, hwp, hwt, hall4, hcard, hag⟩ :=
    cl_settled_ack_info R h c h1 g0 hg0 hlen htk hg4
  have hgz : (viewOf (R.lt t w)).r.gsz = (decode (R.lt t w).reg).gsz := rfl
  rw [hgz, hag] at hd1 hd2 hro
  obtain ⟨e1, e2, -⟩ := BP.fin hdec
  have hrec := h.recd.2 w c hw hw4 hwm hwp.symm hwh.symm (Or.inl h1) hwt
  rw [hwp] at hrec
  refine ⟨w, _, ⟨hw, fun j hj => ?_, rfl, fun j hj => ?_, by rw [e1, hd1], by rw [e2, hd2], ?_⟩⟩
  · obtain ⟨hp, h4⟩ := hall4 j hj
    obtain ⟨-, hm, hh, -⟩ := h.group.2.1 w j hw hj hw4 h4
    have hh' := hh.symm.trans hwh
    refine ⟨hp, h4, hm.symm.trans hwm, hh', TC.ta_notAcked R t j c hp.symm hh'.symm (Or.inl h1) ?_⟩
    rw [← (BP.dr (h.sync.1 w j hw hw4 hj h4)).2.2.2.1]; exact hwt
  · obtain ⟨hp, h4⟩ := hall4 j hj
    obtain ⟨a1, a2, a3, -⟩ := BP.dr (h.sync.1 j w hj h4 hw hw4)
    obtain ⟨b1, b2, b3⟩ := BP.wd hrec
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
  · rw [hrol]; exact hro

/-- **A member that settles** executes its record and keeps its home fields. -/
theorem BP.settle {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (h1 : (R.lt (t + 1) c).mem.data.val = 1) :
    (decode (R.lt t c).reg).stage = 4 ∧ (decode (R.lt t c).reg).dnew = R.lab c + 1 ∧
    ((decode (R.lt t c).reg).mode = 0 → TC.Acked R t c) ∧
    (decode (R.lt (t + 1) c).reg).dep = (decode (R.lt t c).reg).dep ∧
    (decode (R.lt (t + 1) c).reg).fLab = (decode (R.lt t c).reg).fLab ∧
    (decode (R.lt (t + 1) c).reg).ptr = (decode (R.lt t c).reg).ptr ∧
    (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
    (decode (R.lt (t + 1) c).reg).pPort = (decode (R.lt t c).reg).pPort := by
  have hne1 : (R.lt (t + 1) c).mem.data.val ≠ (R.lt t c).mem.data.val := by
    rcases hc with e | e <;> omega
  have hR : (decode (R.lt t c).reg).stage = 4 ∧ (decode (R.lt t c).reg).dnew = R.lab c + 1 ∧
      ((decode (R.lt t c).reg).mode = 0 → TC.Acked R t c) := by
    rcases TC.gc_run R h c hc with ⟨hro, -⟩ | ⟨h4, -, hA, -, h3⟩ | ⟨-, -, hro, -⟩ | ⟨-, -, hro, -⟩
    · exact absurd hro hne1
    · rcases h3 with ⟨-, hro, -⟩ | ⟨-, hn, -⟩ | ⟨-, -, hro, -⟩
      · exact absurd hro hne1
      · exact ⟨h4, hn, hA⟩
      · exact absurd hro hne1
    · exact absurd hro hne1
    · exact absurd hro hne1
  have ha : c ∈ R.act t := by
    by_contra hna; exact hne1 (by rw [(R.hidle t c hna).2])
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (h.basic.1 c) (h.basic.2.1 c)
  have hstep := (FF.ch_stepM R t c hc).symm.trans hout
  have hro : out.role ≠ (viewOf (R.lt t c)).role := by rw [← hrol]; exact hne1
  have hreg : out.reg = homeOnly (decode (R.lt t c).reg) := by
    rcases BP.mem_exec (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) with e | e
    · rw [hstep] at e; exact absurd e hro
    · rw [hstep] at e
      rw [e] at hro ⊢
      exact BP.exec_settle _ hro
  rw [hreg] at hdec
  exact ⟨hR.1, hR.2.1, hR.2.2, BP.hom hdec (FF.ch_same R h c)⟩

/-- An unsettled agent that settles was the acknowledged forward designee. -/
theorem BP.settle2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : (R.lt t c).mem.data.val = 2) (h1 : (R.lt (t + 1) c).mem.data.val = 1) :
    TC.DesigF R t c ∧ (decode (R.lt t c).reg).mode = 0 ∧ TC.Acked R t c := by
  obtain ⟨h4, hn, hA, -⟩ := BP.settle R h c (Or.inl hc) h1
  have hk : (decode (R.lt t c).reg).dkind = 2 := by
    rcases h.basic.2.2.1 c (Or.inl hc) h4 hn with e | e
    · exact e
    · have := h.basic.2.2.2 c (Or.inl hc) h4 hn e; omega
  have hm := h.dsync.1 c (Or.inl hc) h4 (Or.inr (Or.inl hk))
  exact ⟨⟨Or.inl hc, h4, hk, hn⟩, hm, hA hm⟩

/-- **A forward designee persists**: it keeps its record, or settles with its home fields. -/
theorem BP.desig {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : TC.DesigF R t x) (hx2 : (R.lt t x).mem.data.val = 2) :
    (R.lt (t + 1) x).mem.data.val = 1 ∨
    ((R.lt (t + 1) x).mem.data.val = 2 ∧ TC.DesigF R (t + 1) x ∧
      decode (R.lt (t + 1) x).reg = decode (R.lt t x).reg) := by
  have hk := TC.tree_keep R hroot hinit ht h x (Or.inr (Or.inr hx))
  rcases hk.1 with e | e | e
  · exact Or.inl e
  · rcases TC.wk_role3 R h x e with e' | e' <;> omega
  · right
    refine ⟨?_, e, (hk.2.2.2.2.2.2.2 e).2.2⟩
    rcases e.1 with e' | e'
    · exact e'
    · rcases TC.wk_role3 R h x e' with e'' | e'' <;> omega

/-- The degree of the home of a tree agent with a parent is positive. -/
theorem BP.deg_pos {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : TC.TreeAg R t c) (hp : 0 < (decode (R.lt t c).reg).par) : 0 < R.G.degree (home c) := by
  obtain ⟨a, hla, -, hh, -⟩ := h.tree.2.2.1 c hc hp
  obtain ⟨-, hq, -⟩ := h.port c a hc hp hla
  have := (TC.an_rev R.G (home a) _ hq).1
  rw [← hh] at this
  omega

theorem BP.noloop {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) (x : Fin n) (q : ℕ)
    (hq : q < R.G.degree x) : TC.mvP R.G x q ≠ x := by
  have hd : q < D := lt_of_lt_of_le hq (R.G.degree_le x)
  have := hloop x ⟨q, hd⟩ hq
  rwa [cl_nbr_eq_mvP] at this

/-- **The probe results of an acknowledged group** are sound. -/
theorem BP.probe {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c w : Fin k) (d : Dec)
    (h1 : (R.lt t c).mem.data.val = 1) (hk : BP.Ack R t c w d) (m : View)
    (hm : m ∈ TC.msAt R t w) (hj : 0 < m.r.job) :
    m.r.job - 1 < (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (decode (R.lt t c).reg)).length ∧
    (resolve (TC.msAt R t w) m = none → ¬ TC.Visited R t (TC.mvP R.G (R.pos t c)
      ((probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (decode (R.lt t c).reg)).getD (m.r.job - 1) 0))) ∧
    (∀ l, resolve (TC.msAt R t w) m = some l → ∃ a,
      ((R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) ∧ R.lab a = l ∧
      home a = TC.mvP R.G (R.pos t c)
        ((probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (decode (R.lt t c).reg)).getD (m.r.job - 1) 0)) := by
  classical
  obtain ⟨j, hjM, -, rfl⟩ := TC.ta_member_at R t w m hm
  obtain ⟨-, h4, hm0, hh, hnA⟩ := hk.all j hjM
  have hhome : home c = R.pos t c := (h.tree.1 c h1).symm
  have hperm := TC.ta_perm_all R t w hk.mem
    (fun a ha => (hk.all a ha).1.trans (hk.all w hk.mem).1.symm)
  rw [TC.resolve_perm hperm (TC.ta_anch R h w)]
  have hj' : 0 < (decode (R.lt t j).reg).job := hj
  have hp := h.probe j c hjM hm0 (Or.inr ⟨h4, hnA⟩) hj' hh.symm
  have hx := h.jobx j c hjM hm0 (Or.inr (Or.inr (Or.inr ⟨h4, hnA⟩))) hh.symm
  rw [hhome] at hp hx
  refine ⟨?_, hp⟩
  show (decode (R.lt t j).reg).job - 1 < _
  by_contra hc
  by_cases hlt : (decode (R.lt t c).reg).ptr +
      (Finset.univ.filter (fun a => IsMember R t a ∧ R.lab a < R.lab j)).card <
      (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (decode (R.lt t c).reg)).length
  · have := hx.1 hlt; omega
  · have := hx.2 (by omega); omega

theorem BP.loop0 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h1 : (R.lt t c).mem.data.val = 1) : (decode (R.lt t c).reg).loop0 = 0 := by
  have hle := TC.wk_loop0 R t c
  by_contra hne
  obtain ⟨hd, hm⟩ := (h.anchors c (Or.inl h1)).2 (by omega)
  exact BP.noloop R hloop _ 0 hd hm

theorem BP.noLF {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c w : Fin k) (d : Dec)
    (h1 : (R.lt t c).mem.data.val = 1) (hk : BP.Ack R t c w d) :
    ¬ ∃ m ∈ TC.msAt R t w, 0 < m.r.job ∧ (probeOrder (R.G.degree (R.pos t c))
      (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c)).r).getD (m.r.job - 1) 0 = 0 ∧
      resolve (TC.msAt R t w) m = some (viewOf (R.lt t c)).lab := by
  rintro ⟨m, hm, hj, hp, hr⟩
  obtain ⟨hlt, -, hs⟩ := BP.probe R h c w d h1 hk m hm hj
  obtain ⟨a, -, hla, hha⟩ := hs _ hr
  rw [FF.ch_lab] at hla
  obtain rfl : a = c := R.hlab hla
  have hq := TC.an_po_lt hlt
  rw [← h.tree.1 a h1] at hha
  exact BP.noloop R hloop _ _ hq hha.symm

/-- **The record of a first departure**: a settled owner with `dep = 0` has an anchor record, or has
not yet probed its port `0`, which is not its parent port. -/
def BP.Rec (r : Reg) : Prop := 2 ≤ r.fLab ∨ (r.fLab = 0 ∧ r.ptr = 0 ∧ r.pPort ≠ 0)

/-- **What the owner learns about its port `0`** before its first departure: the owner of the far
end, or that the far end is unvisited (the first probe entry is then unresolved). -/
theorem BP.learn {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c w : Fin k) (d : Dec)
    (h1 : (R.lt t c).mem.data.val = 1) (hk : BP.Ack R t c w d)
    (hp : 0 < (decode (R.lt t c).reg).par) (hrec : BP.Rec (decode (R.lt t c).reg)) :
    (∃ a, TC.TreeAg R t a ∧ home a = TC.mvP R.G (R.pos t c) 0 ∧
      (TC.lrn (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
        (TC.msAt R t w)).1 = R.lab a + 2) ∨
    ((TC.lrn (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
        (TC.msAt R t w)).1 = 1 ∧
      ∃ m ∈ TC.msAt R t w, 0 < m.r.job ∧ resolve (TC.msAt R t w) m = none ∧ m.r.job - 1 = 0 ∧
        (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (decode (R.lt t c).reg)).getD 0 0 = 0) := by
  classical
  have hhome : home c = R.pos t c := (h.tree.1 c h1).symm
  have hl0 := BP.loop0 R hloop h c h1
  have hcp : TC.cp (viewOf (R.lt t c)).r = 0 := by
    unfold TC.cp
    rw [show (viewOf (R.lt t c)).r.loop0 = 0 from hl0]; rfl
  have hfp : TC.fPort (decode (R.lt t c).reg) = 0 := by unfold TC.fPort; simp [hl0]
  rcases hrec with hf | ⟨hf, hptr, hpp⟩
  · left
    obtain ⟨-, -, a, ha, hla, hha⟩ := (h.anchors c (Or.inl h1)).1 hf
    rw [hfp, hhome] at hha
    refine ⟨a, ha, hha, ?_⟩
    have hne : ((viewOf (R.lt t c)).r.fLab == 0) = false := by
      show ((decode (R.lt t c).reg).fLab == 0) = false
      simp; omega
    unfold TC.lrn
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact hla.symm
  · have hd := BP.deg_pos R h c (Or.inl h1) hp
    rw [hhome] at hd
    obtain ⟨hh0, hlen⟩ := BP.po_head (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (decode (R.lt t c).reg) hl0 hd (fun _ => hpp)
    have hcard : 0 < (Finset.univ.filter (fun j => IsMember R t j)).card :=
      Finset.card_pos.mpr ⟨w, by simpa using hk.mem⟩
    obtain ⟨m, hm, hmj, -⟩ := cl_probe_visited R t h w c hk.mem
      (fun j hj => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hk.all j hj
        exact ⟨a1.trans (hk.all w hk.mem).1.symm, a3, a4, Or.inr ⟨a2, a5⟩⟩)
      (idx := 0) (by omega) (by omega) (by rw [hhome]; exact hlen)
    have hmP : (m.r.job - 1, resolve (TC.msAt R t w) m) ∈ TC.prb (TC.msAt R t w) :=
      List.mem_filterMap.mpr ⟨m, hm, by rw [ite_eq_left (by omega)]⟩
    have hfz : ((viewOf (R.lt t c)).r.fLab == 0) = true := by
      show ((decode (R.lt t c).reg).fLab == 0) = true
      simp [hf]
    have hinj : ∀ m' ∈ TC.msAt R t w, 0 < m'.r.job →
        (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (decode (R.lt t c).reg)).getD (m'.r.job - 1) 0 = 0 → m'.r.job - 1 = 0 := by
      intro m' hm' hj' h0
      exact TC.getD_inj (TC.probeOrder_nodup _ _ _) (BP.probe R h c w d h1 hk m' hm' hj').1 hlen
        (h0.trans hh0.symm)
    unfold TC.lrn
    simp only [hfz, ↓reduceIte, hcp]
    cases hfd : (TC.prb (TC.msAt R t w)).find? (fun e => (probeOrder (R.G.degree (R.pos t c))
        (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c)).r).getD e.1 0 == 0) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hfd _ hmP
      apply this
      rw [hmj]
      exact beq_iff_eq.mpr hh0
    | some e =>
      have he := List.mem_of_find?_eq_some hfd
      have hq := List.find?_some hfd
      simp only [beq_iff_eq] at hq
      obtain ⟨m', hm', hj', rfl⟩ := TC.an_prb_mem he
      have hi := hinj m' hm' hj' hq
      have hpb := BP.probe R h c w d h1 hk m' hm' hj'
      cases hr : resolve (TC.msAt R t w) m' with
      | none => exact Or.inr ⟨rfl, m', hm', hj', hr, hi, hh0⟩
      | some l =>
        left
        obtain ⟨a, ha, hla, hha⟩ := hpb.2.2 l hr
        have hq' : (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (decode (R.lt t c).reg)).getD (m'.r.job - 1) 0 = 0 := hq
        rw [hq'] at hha
        exact ⟨a, TC.ts_tree_of_owner R t a ha, hha, by rw [hla]⟩

theorem BP.mem_ms {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w j : Fin k) (hj : IsMember R t j) (hp : R.pos t j = R.pos t w) :
    viewOf (R.lt t j) ∈ TC.msAt R t w := by
  refine List.mem_filter.mpr ⟨?_, (TC.isMem_viewOf _).mpr hj⟩
  by_cases e : j = w
  · subst e; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (FF.ch_os_mem R t w j e hp)

/-! ## Run invariants before the first departure of an owner -/

theorem BP.rs {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ} {x : Fin k}
    (h : IsMember R (t + 1) x) (hb : TC.BasicOk R t) : IsMember R t x ∨ (R.lt t x).mem.data.val = 1 := by
  have h0 := hb.2.1 x
  have h4 : (R.lt t x).mem.data.val < 4 := (R.lt t x).mem.data.isLt
  revert h; unfold IsMember; omega

/-- A settled agent with a parent and no departure yet. -/
def BP.Y {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (x : Fin k) : Prop :=
  (R.lt t x).mem.data.val = 1 ∧ 0 < (decode (R.lt t x).reg).par ∧ (decode (R.lt t x).reg).dep = 0

/-- The pending forward designee, not yet settled. -/
def BP.F {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (x : Fin k) : Prop :=
  TC.DesigF R t x ∧ (R.lt t x).mem.data.val = 2

/-- The dfs group is with the owner that has not departed yet. -/
def BP.At {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ x, BP.Y R t x → ∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
    ((decode (R.lt t i).reg).stage ≠ 4 → (decode (R.lt t i).reg).head = R.lab x) ∧
    ((decode (R.lt t i).reg).stage = 4 → ((decode (R.lt t i).reg).dkind ≠ 6 → TC.Acked R t i → (decode (R.lt t i).reg).dhead = R.lab x) ∧
      (¬ ((decode (R.lt t i).reg).dkind ≠ 6 ∧ TC.Acked R t i) → (decode (R.lt t i).reg).head = R.lab x))

/-- A helper anchored at an owner that has not departed yet is its parent. -/
def BP.Anc {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ h x, (R.lt t h).mem.data.val = 3 → (decode (R.lt t h).reg).fLab = R.lab x + 2 → (BP.Y R t x ∨ BP.F R t x) → (decode (R.lt t x).reg).par = R.lab h + 1

/-- A returning group has only forward designees unsettled; the last unsettled agent is designated. -/
def BP.Ret {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i u, IsMember R t i → (decode (R.lt t i).reg).mode ≠ 0 → (R.lt t u).mem.data.val = 2 → TC.DesigF R t u) ∧
  (∀ i u, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode = 0 → (decode (R.lt t i).reg).dmode ≠ 0 → (R.lt t u).mem.data.val = 2 →
    (decode (R.lt t i).reg).dnew = R.lab u + 1)

/-- The invariants used for (B'). -/
structure BP.Aux {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop where
  at_ : BP.At R t
  anc : BP.Anc R t
  ret : BP.Ret R t
  des : ∀ x, BP.F R t x → (decode (R.lt t x).reg).dep = 0 ∧ (decode (R.lt t x).reg).ptr = 0
  rc : ∀ x, BP.Y R t x → BP.Rec (decode (R.lt t x).reg)
  dep1 : ∀ x, (R.lt t x).mem.data.val = 1 → (decode (R.lt t x).reg).dep ≤ 1

theorem BP.aux_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hinit : InitState R t) : BP.Aux R t := by
  have hY : ∀ x, ¬ BP.Y R t x := by
    rintro x ⟨h1, hp, -⟩
    rcases TC.init_cases R hinit x with ⟨-, -, e⟩ | ⟨-, e, -⟩
    · rw [e] at hp; exact absurd hp (lt_irrefl 0)
    · omega
  have hM : ∀ i, (decode (R.lt t i).reg).mode = 0 ∧ (decode (R.lt t i).reg).stage = 0 ∧ (decode (R.lt t i).reg).dep = 0 ∧ (R.lt t i).mem.data.val ≠ 3 := by
    intro i
    rcases TC.init_cases R hinit i with ⟨-, e1, e⟩ | ⟨-, e1, e⟩ <;>
      exact ⟨by rw [e], by rw [e], by rw [e], by omega⟩
  refine ⟨fun x hx => absurd hx (hY x), fun h x h3 => absurd h3 (hM h).2.2.2,
    ⟨fun i u _ hm => absurd (hM i).1 hm, fun i u _ h4 => ?_⟩, fun x hx => ?_,
    fun x hx => absurd hx (hY x), fun x _ => by rw [(hM x).2.2.1]; omega⟩
  · rw [(hM i).2.1] at h4; omega
  · have := hx.1.2.1; rw [(hM x).2.1] at this; omega

/-- A helper never settles while its group is in the dfs mode. -/
theorem BP.h_settle {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h3 : (R.lt t c).mem.data.val = 3) (h1 : (R.lt (t + 1) c).mem.data.val = 1) : (decode (R.lt t c).reg).stage = 4 ∧ (decode (R.lt t c).reg).mode ≠ 0 ∧ (decode (R.lt t c).reg).dep = 1 ∧
      (decode (R.lt (t + 1) c).reg).dep = 1 := by
  obtain ⟨h4, hn, -, hd, -⟩ := BP.settle R h c (Or.inr h3) h1
  have hk : (decode (R.lt t c).reg).dkind = 2 ∨ (decode (R.lt t c).reg).dkind = 4 ∨ (decode (R.lt t c).reg).dkind = 5 := h.basic.2.2.1 c (Or.inr h3) h4 hn
  have hd1 := h.hdep c h3
  refine ⟨h4, fun hm => ?_, hd1, hd.trans hd1⟩
  rcases (h.deck c (Or.inr h3) h4).1 hm with e | e | e | e
  · omega
  · exact h.homes.2.2.2 c ⟨Or.inr h3, h4, e, hn⟩ (h.homes.2.1 c (Or.inr h3))
  · omega
  · omega

/-- **The past of an owner without departures**. -/
theorem BP.Yback {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : BP.Y R (t + 1) x) :
    (BP.Y R t x ∧ ((decode (R.lt (t + 1) x).reg) = (decode (R.lt t x).reg) ∨ ∃ w d, BP.Ack R t x w d ∧ d.kind = 1 ∧
      (∀ m ∈ TC.msAt R t w, 0 < m.r.job → resolve (TC.msAt R t w) m ≠ none) ∧
      d.oreg.fLab = (TC.lrn (R.G.degree (R.pos t x)) (sh_revOf (R.G.rev (R.pos t x)))
        (viewOf (R.lt t x)) (TC.msAt R t w)).1)) ∨
    (BP.F R t x ∧ (decode (R.lt t x).reg).mode = 0 ∧ TC.Acked R t x) := by
  obtain ⟨h1, hp, hd⟩ := hx
  have hT := FF.ch_tree_t R hroot hinit ht h x (Or.inl h1)
  have hpar := (TC.tree_keep R hroot hinit ht h x hT).2.2.1
  rw [hpar] at hp
  rcases BP.role h x with e | e | e
  · left
    rcases BP.ack R h x e with ⟨-, er⟩ | ⟨w, d, hk⟩
    · exact ⟨⟨e, hp, er ▸ hd⟩, Or.inl er⟩
    · have hd0 : d.oreg.dep = 0 := by have := hk.dep; rw [hd] at this; omega
      have hdd := BP.dd (R.G.degree (R.pos t x)) (sh_revOf (R.G.rev (R.pos t x)))
        (viewOf (R.lt t x)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz (BP.loop0 R hloop h x e) hp
        (BP.noLF R hloop h x w d e hk)
      rw [← hk.dec] at hdd
      rcases hdd with ⟨a1, a2, -, a4, a5⟩ | ⟨-, -, a3, -⟩ | ⟨i, -, -, -, -, -, a3, -⟩
      · exact ⟨⟨e, hp, a4.symm.trans hd0⟩, Or.inr ⟨w, d, hk, a2, a1, a5⟩⟩
      · omega
      · omega
  · obtain ⟨a, b, c⟩ := BP.settle2 R h x e h1
    exact Or.inr ⟨⟨a, e⟩, b, c⟩
  · have := (BP.h_settle R h x e h1).2.2.2; omega

theorem BP.at_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hA : BP.At R t) :
    BP.At R (t + 1) := by
  intro x hx i hi hm
  rcases BP.Yback R hroot hinit ht hloop h x hx with ⟨hY, hreg⟩ | ⟨⟨hF, h2⟩, hxm, hxA⟩
  · have IH := hA x hY
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · obtain ⟨him, ⟨h4t, g⟩ | ⟨h4t, -, g, hk6, hac, -⟩⟩ := TC.gc_n1 h i hi h4
      · exact g.2.2.1.trans ((IH i him (g.2.1.symm.trans hm)).1 h4t)
      · by_cases hm0 : (decode (R.lt t i).reg).mode = 0
        · exact g.2.2.1.trans (((IH i him hm0).2 h4t).1 hk6 (hac hm0))
        · exfalso
          have hdk := (h.deck i him h4t)
          exact hdk.2.2 (by rcases hdk.2.1 hm0 with e | e | e <;> omega) (g.2.1.symm.trans hm)
    · rcases BP.rs hi h.basic with him | hi1
      · by_cases h4t : (decode (R.lt t i).reg).stage = 4
        · obtain ⟨g, hdr, hpos⟩ := TC.gc_k4 h i him h4t hi h4
          obtain ⟨b1, -, -, b4, b5, -⟩ := BP.dr hdr
          have hm0 : (decode (R.lt t i).reg).mode = 0 := g.2.1.symm.trans hm
          have I := (IH i him hm0).2 h4t
          refine ⟨fun hk6 hAc => ?_, fun hn => ?_⟩
          · rw [b5]
            rw [b1] at hk6
            by_cases hAt : TC.Acked R t i
            · exact I.1 hk6 hAt
            · have hh := I.2 (fun e => hAt e.2)
              have hcon := hAt
              unfold TC.Acked at hcon
              push Not at hcon
              obtain ⟨o, ho1, ho2, ho3, ho4⟩ := hcon
              obtain rfl : o = x := R.hlab (ho2.trans hh)
              have hp' := (TC.gc_srun R h o hY.1).1
              have hnew := hAc o (by rw [hp', hpos, ho1]) (by rw [g.2.2.1]; exact ho2) (Or.inl hx.1)
              rcases hreg with e | ⟨w, d, hk, hk1, -⟩
              · rw [e, b4] at hnew; exact absurd hnew ho4
              · rw [(h.shape.2.2.2.1 i him h4t ((hk.rcd i him).1.trans hk1)).2.2.2.1]
                exact hh
          · rw [g.2.2.1]
            apply I.2
            rintro ⟨q1, q2⟩
            exact hn ⟨by rw [b1]; exact q1,
              TC.js_ackpers R h i him h4t hm0 q2 b4 g.2.2.1 hpos⟩
        · obtain ⟨-, g, -⟩ := TC.gc_f h i him h4t h4
          have hm0 : (decode (R.lt t i).reg).mode = 0 := g.2.1.symm.trans hm
          have hh := (IH i him hm0).1 h4t
          refine ⟨fun _ hAc => ?_, fun _ => g.2.2.1.trans hh⟩
          exfalso
          rcases TC.gc_run R h i him with ⟨-, -, -, -, -, q, -⟩ | ⟨q, -⟩ |
            ⟨-, -, -, hpos, -, -, -, hhd, -, a, ha1, ha2, ha3, -, hdr⟩ | ⟨-, q, -⟩
          · exact h4t (q.mp h4)
          · exact h4t q
          · obtain rfl : a = x := R.hlab (ha2.trans hh)
            have hp' := (TC.gc_srun R h a hY.1).1
            have hnew := hAc a (by rw [hp', hpos, ha1]) (by rw [hhd]; exact ha2) (Or.inl hx.1)
            rw [(BP.dmap hdr).2.1, TC.st_oreg_tick] at hnew
            have hb := (FF.ch_bound R h a).2
            rcases hreg with e | ⟨w, d, hk, -⟩
            · rw [e] at hnew
              change (decode (R.lt t a).reg).tick = min (1 - (decode (R.lt t a).reg).tick) (k + D + 8) at hnew
              omega
            · exact h4t (hk.all i him).2.1
          · exact q hm0
      · exfalso
        rcases BP.ack R h i hi1 with ⟨e, -⟩ | ⟨w, d, hk⟩
        · rcases hi with e' | e' <;> omega
        · obtain ⟨-, w4, wm, wh, wA⟩ := hk.all w hk.mem
          have := ((IH w hk.mem wm).2 w4).2 (fun e => wA e.2)
          obtain rfl : i = x := R.hlab (wh.symm.trans this)
          have := hx.1
          rcases hi with e' | e' <;> omega
  · have hdr : TC.DfsRec R t x := ⟨hF.1, hF.2.1, hxm, Or.inr (Or.inl hF.2.2.1)⟩
    have hdh : (decode (R.lt t x).reg).dhead = R.lab x := by
      obtain ⟨a, ha, hn, -⟩ := h.mode.2.2.1 x hF.1 hxm hF.2.1 (Or.inl hF.2.2.1)
      rw [← ha]
      have := hn hF.2.2.1
      rw [hF.2.2.2] at this
      omega
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · obtain ⟨him, ⟨h4t, g⟩ | ⟨h4t, -, g, -⟩⟩ := TC.gc_n1 h i hi h4
      · exact g.2.2.1.trans (((h.dsync.2 x hdr hxA i him h4t).2.2.2.1
          (g.2.1.symm.trans hm)).trans hdh)
      · exact g.2.2.1.trans ((BP.dr (TC.gc_SS h i x him hF.1 h4t hF.2.1).2).2.2.2.2.1.trans hdh)
    · rcases BP.rs hi h.basic with him | hi1
      · by_cases h4t : (decode (R.lt t i).reg).stage = 4
        · obtain ⟨g, hdri, hpos⟩ := TC.gc_k4 h i him h4t hi h4
          obtain ⟨b1, -, -, -, b5, -⟩ := BP.dr (TC.gc_SS h i x him hF.1 h4t hF.2.1).2
          have hri : TC.DfsRec R t i := ⟨him, h4t, g.2.1.symm.trans hm,
            Or.inr (Or.inl (b1.trans hF.2.2.1))⟩
          have hAi := TC.gc_atr h i x hri hF.1 hF.2.1 hxA
          refine ⟨fun _ _ => (BP.dr hdri).2.2.2.2.1.trans (b5.trans hdh), fun hn => ?_⟩
          exact absurd ⟨by rw [(BP.dr hdri).1, b1, hF.2.2.1]; omega,
            TC.gc_ackP h i hri hAi hi h4⟩ hn
        · exact absurd h4 (TC.gc_nofresh h x hdr hxA i him h4t)
      · exact absurd hi (TC.gc_novac h x hdr hxA i hi1)

/-- An acknowledging owner is the only owner without departures. -/
theorem BP.ack_Y {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hA : BP.At R t) {c w x : Fin k} {d : Dec} (hk : BP.Ack R t c w d) (hx : BP.Y R t x) :
    c = x := by
  obtain ⟨-, w4, wm, wh, wA⟩ := hk.all w hk.mem
  have := ((hA x hx w hk.mem wm).2 w4).2 (fun e => wA e.2)
  exact R.hlab (wh.symm.trans this)

theorem BP.anc_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hC : FF.ChainOk R t) (hA : BP.Aux R t) : BP.Anc R (t + 1) := by
  intro g x hg hf hx
  have hpar : ∀ (_ : TC.TreeAg R t x), (decode (R.lt (t + 1) x).reg).par = (decode (R.lt t x).reg).par :=
    fun hT => (TC.tree_keep R hroot hinit ht h x hT).2.2.1
  rcases TC.wk_role3 R h g hg with g3 | g1
  · have hfk : (decode (R.lt (t + 1) g).reg).fLab = (decode (R.lt t g).reg).fLab := by
      rcases FF.ch_cls R hroot hinit ht h hC.1 g (Or.inr hg) with ⟨-, e, -⟩ | ⟨e, -⟩
      · exact e
      · omega
    rw [hfk] at hf
    rcases hx with hx | ⟨hxF, hx2⟩
    · have hT := FF.ch_tree_t R hroot hinit ht h x (Or.inl hx.1)
      rw [hpar hT]
      rcases BP.Yback R hroot hinit ht hloop h x hx with ⟨hY, -⟩ | ⟨hF, -⟩
      · exact hA.anc g x g3 hf (Or.inl hY)
      · exact hA.anc g x g3 hf (Or.inr hF)
    · obtain ⟨-, -, a, ha, hla, -⟩ := (h.anchors g (Or.inr g3)).1 (by omega)
      obtain rfl : a = x := R.hlab (by omega)
      rw [hpar ha]
      exact hA.anc g a g3 hf (Or.inr ⟨((TC.tree_keep R hroot hinit ht h a ha).2.2.2.2.2.2.2 hxF).1,
        FF.ch_role2 R h a hx2⟩)
  · rcases BP.ack R h g g1 with ⟨e, -⟩ | ⟨w, d, hk⟩
    · omega
    · rcases hx with hx | ⟨hxF, hx2⟩
      · exfalso
        rcases BP.Yback R hroot hinit ht hloop h x hx with ⟨hY, -⟩ | ⟨hF, -, hAc⟩
        · obtain rfl := BP.ack_Y R hA.at_ hk hY
          have := hx.1; omega
        · exact (hk.all x (Or.inl hF.2)).2.2.2.2 hAc
      · have hx2t := FF.ch_role2 R h x hx2
        obtain ⟨-, x4, xm, xh, -⟩ := hk.all x (Or.inl hx2t)
        obtain ⟨-, hdr, -⟩ := TC.gc_k4 h x (Or.inl hx2t) x4 hxF.1 hxF.2.1
        obtain ⟨b1, -, b3, -⟩ := BP.dr hdr
        have hF : TC.DesigF R t x :=
          ⟨Or.inl hx2t, x4, b1.symm.trans hxF.2.2.1, b3.symm.trans hxF.2.2.2⟩
        rw [hpar (Or.inr (Or.inr hF)), (h.recd.1 x hF).1, xh]

theorem BP.ret_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hA : BP.Ret R t) : BP.Ret R (t + 1) := by
  classical
  refine ⟨fun i u hi hm hu => ?_, fun i u hi h4 hm hd hu => ?_⟩
  · have hut := FF.ch_role2 R h u hu
    have hP : ∀ (_ : TC.DesigF R t u), TC.DesigF R (t + 1) u := by
      intro hF
      rcases BP.desig R hroot hinit ht h u hF hut with e | e
      · omega
      · exact e.2.1
    apply hP
    by_cases h4 : (decode (R.lt (t + 1) i).reg).stage = 4
    · rcases TC.gc_n4 h i hi h4 with ⟨c, hc, -, g, -⟩ | ⟨hi', -, g⟩
      · exact hA.1 c u hc (by rw [← g.2.1]; exact hm) hut
      · exact hA.1 i u hi' (by rw [← g.2.1]; exact hm) hut
    · obtain ⟨him, ⟨-, g⟩ | ⟨h4t, -, g, -, hac, -⟩⟩ := TC.gc_n1 h i hi h4
      · exact hA.1 i u him (by rw [← g.2.1]; exact hm) hut
      · have hdm : (decode (R.lt t i).reg).dmode ≠ 0 := by rw [← g.2.1]; exact hm
        by_cases hm0 : (decode (R.lt t i).reg).mode = 0
        · have hdk : (decode (R.lt t i).reg).dkind = 2 := by
            by_contra hne
            exact hdm ((h.shape.2.2.2.2.1 i him h4t hm0).2.2 hne)
          by_cases hu4 : (decode (R.lt t u).reg).stage = 4
          · obtain ⟨b1, -, b3, -⟩ := BP.dr (TC.gc_SS h u i (Or.inl hut) him hu4 h4t).2
            exact ⟨Or.inl hut, hu4, b1.trans hdk, b3.trans (hA.2 i u him h4t hm0 hdm hut)⟩
          · have := (h.dsync.2 i ⟨him, h4t, hm0, Or.inr (Or.inl hdk)⟩ (hac hm0) u (Or.inl hut)
              hu4).2.2.1
            exact hA.1 u u (Or.inl hut) (by rw [this]; exact hdm) hut
        · exact hA.1 i u him hm0 hut
  · have hut := FF.ch_role2 R h u hu
    rcases TC.gc_n4 h i hi h4 with ⟨c, hc, c4, g, hdr⟩ | ⟨him, h4t, g⟩
    · obtain ⟨-, -, b3, -, -, b6⟩ := BP.dr hdr
      rw [b3]
      exact hA.2 c u hc c4 (g.2.1.symm.trans hm) (by rw [← b6]; exact hd) hut
    · have hm0 : (decode (R.lt t i).reg).mode = 0 := g.2.1.symm.trans hm
      rcases TC.gc_run R h i him with ⟨-, -, -, -, -, q, -⟩ | ⟨q, -⟩ |
            ⟨i3, -, -, -, -, -, -, -, -, a, -, -, -, hcard, hdr⟩ | ⟨-, q, -⟩
      · exact absurd (q.mp h4) h4t
      · exact absurd q h4t
      · obtain ⟨e1, -, e3⟩ := BP.dmap hdr
        have htot : (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t i).reg).gsz := by
          by_cases hex : ∃ g, IsMember R t g ∧ (decode (R.lt t g).reg).stage = 4
          · obtain ⟨b, hb, hb4⟩ := hex
            have hG := TC.gc_fresh h i him h4t h4 b hb hb4
            rw [TC.st_count R h i him h4t (by omega) b hb hb4 (hG.2.1.symm.trans hm0)]
            exact hG.1.symm
          · push Not at hex
            exact h.group.2.2.2 hex i him
        have hup : R.pos t u = R.pos t i := by
          have := TC.st_sub_all R t _ (fun b hb => (Finset.mem_filter.mp hb).2.2.1)
            (le_of_eq (htot.trans hcard.symm)) u (Or.inl hut)
          exact (Finset.mem_filter.mp this).2.1
        have hum := BP.mem_ms R t i u (Or.inl hut) hup
        rw [e1, BP.mode_one _ _ _ _ _ (by intro e; rw [e] at e3; omega) _ hum hut, FF.ch_lab]
        have := R.hlabk u
        omega
      · exact absurd hm0 q

theorem BP.des_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hA : ∀ x, BP.F R t x → (decode (R.lt t x).reg).dep = 0 ∧ (decode (R.lt t x).reg).ptr = 0) (x : Fin k) (hx : BP.F R (t + 1) x) :
    (decode (R.lt (t + 1) x).reg).dep = 0 ∧ (decode (R.lt (t + 1) x).reg).ptr = 0 := by
  obtain ⟨hF, h2⟩ := hx
  have h2t := FF.ch_role2 R h x h2
  by_cases hFt : TC.DesigF R t x
  · rw [((TC.tree_keep R hroot hinit ht h x (Or.inr (Or.inr hFt))).2.2.2.2.2.2.2 hF).2.2]
    exact hA x ⟨hFt, h2t⟩
  have ha : x ∈ R.act t := by
    by_contra hna
    apply hFt
    have e := (R.hidle t x hna).2
    obtain ⟨-, a, b, c⟩ := hF
    rw [e] at a b c
    exact ⟨Or.inl h2t, a, b, c⟩
  obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R t x ha (h.basic.1 x) (h.basic.2.1 x)
  have hstep := (FF.ch_stepM R t x (Or.inl h2t)).symm.trans hout
  have hD := BP.dm_step (R.G.degree (R.pos t x)) (sh_revOf (R.G.rev (R.pos t x)))
    (viewOf (R.lt t x)) (sh_osOf (coLights (R.pos t) (R.lt t) x))
  rw [hstep] at hD
  obtain ⟨e1, -, e3, -, -, -, e7, e8, e9⟩ := BP.fin hdec
  obtain ⟨-, a, b, c⟩ := hF
  have hl := R.hlabk x
  have := hD (by omega) (by omega) (by rw [FF.ch_lab]; omega)
  rcases this with ⟨q1, q2, q3⟩ | ⟨q1, q2⟩
  · rw [FF.ch_lab] at q3
    exact absurd ⟨Or.inl h2t, q1, q2, q3⟩ hFt
  · exact ⟨by rw [e1, q1]; omega, by rw [e3, q2]; omega⟩

theorem BP.aux_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hC : FF.ChainOk R t) (hA : BP.Aux R t) : BP.Aux R (t + 1) := by
  refine ⟨BP.at_succ R hroot hinit ht hloop h hA.at_, BP.anc_succ R hroot hinit ht hloop h hC hA,
    BP.ret_succ R hroot hinit ht h hA.ret, BP.des_succ R hroot hinit ht h hA.des, fun x hx => ?_,
    fun x hx => ?_⟩
  · rcases BP.Yback R hroot hinit ht hloop h x hx with ⟨hY, e | ⟨w, d, hk, -, hall, hf⟩⟩ |
      ⟨hF, -⟩
    · rw [e]; exact hA.rc x hY
    · rcases BP.learn R hloop h x w d hY.1 hk hY.2.1 (hA.rc x hY) with ⟨a, -, -, e⟩ |
        ⟨-, m, hm, hj, hr, -⟩
      · left
        rw [hk.flab, hf, e]; omega
      · exact absurd hr (hall m hm hj)
    · obtain ⟨-, -, -, -, c2, c3, c4, c5⟩ := BP.settle R h x (Or.inl hF.2) hx.1
      have hdn := (h.dan x hF.1).2.1
      have hp := (h.recd.1 x hF.1).1
      unfold BP.Rec
      rw [c2, c3, c5, hdn]
      by_cases hpp : (decode (R.lt t x).reg).pPort = 0
      · left; rw [ite_eq_left hpp]; omega
      · right; rw [ite_eq_right hpp]; exact ⟨rfl, (hA.des x hF).2, hpp⟩
  · rcases BP.role h x with e | e | e
    · rcases BP.ack R h x e with ⟨-, er⟩ | ⟨w, d, hk⟩
      · rw [er]; exact hA.dep1 x e
      · have := hA.dep1 x e
        have h2 := TC.hd_oreg (R.G.degree (R.pos t x)) (sh_revOf (R.G.rev (R.pos t x)))
          (viewOf (R.lt t x)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz
        rw [← hk.dec] at h2
        rw [hk.dep]
        rcases h2 with e2 | e2
        · omega
        · change d.oreg.dep = (decode (R.lt t x).reg).dep at e2; omega
    · obtain ⟨-, -, -, c1, -⟩ := BP.settle R h x (Or.inl e) hx
      rw [c1, (hA.des x ⟨(BP.settle2 R h x e hx).1, e⟩).1]; omega
    · rw [(BP.h_settle R h x e hx).2.2.2]

theorem BP.aux_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) :
    ∀ t, t0 ≤ t → FF.ChainOk R t ∧ BP.Aux R t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨FF.ch_init R hinit, BP.aux_init R hinit⟩
  | succ t ht ih =>
    obtain ⟨home, disc, h⟩ := CL.cert_from R hroot hinit t ht
    exact ⟨FF.ch_succ R hroot hinit ht h ih.1, BP.aux_succ R hroot hinit ht hloop h ih.1 ih.2⟩

/-! ## The first departure -/

theorem BP.depth_le (H : List View) (ℓ : ℕ)
    (h : ∀ v ∈ H, v.lab = ℓ → ∀ u ∈ H, 2 ≤ v.r.fLab → u.lab ≠ v.r.fLab - 2)
    (h2 : ∀ v ∈ H, v.lab = ℓ → 2 ≤ v.r.fLab) : depthL H 3 ℓ ≤ 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, depthL.eq_2]
  cases hf : H.find? (fun h => h.lab == ℓ) with
  | none => exact Nat.zero_le _
  | some v =>
    have hv := List.mem_of_find?_eq_some hf
    have hl : v.lab = ℓ := by simpa using List.find?_some hf
    have h2v := h2 v hv hl
    simp only [h2v, ↓reduceIte]
    rw [show (2 : ℕ) = 1 + 1 from rfl, BP.depth_none H 1 _ (fun u hu => h v hv hl u hu h2v)]
    omega

/-- **The first departure of an owner without anchored helper**: while it stays, the group is told to
wait, or a new child is entered through a port whose far port is `0`, beside a helper at the far end
of port `0`. -/
theorem BP.core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hC : FF.ChainOk R t)
    (hQ : CI.Q3 R t home) (c w : Fin k) (d : Dec) (hY : BP.Y R t c) (hrc : BP.Rec (decode (R.lt t c).reg))
    (hk : BP.Ack R t c w d) (hN : CI.NoAnch R t c)
    (hU : CI.Uns R t) :
    (d.vac = false → (d.kind = 1 ∧ d.oreg.dep = 0 ∧
        d.oreg.fLab = (TC.lrn (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c)) (TC.msAt R t w)).1) ∨
      (d.kind = 2 ∧ sh_revOf (R.G.rev (R.pos t c)) d.port = 0 ∧
        d.new = BP.nu (TC.msAt R t w) + 1 ∧
        ∃ a, (R.lt t a).mem.data.val = 3 ∧ home a = TC.mvP R.G (R.pos t c) 0)) ∧
    (d.vac = true → 2 ≤ (decode (R.lt t c).reg).fLab → d.oreg.fLab = (decode (R.lt t c).reg).fLab) := by
  obtain ⟨h1, hp, hd0⟩ := hY
  have hhome : home c = R.pos t c := (h.tree.1 c h1).symm
  have hl0 := BP.loop0 R hloop h c h1
  have hdeg : 0 < R.G.degree (R.pos t c) := by
    have := BP.deg_pos R h c (Or.inl h1) hp
    rwa [hhome] at this
  have hdd := BP.dd (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz hl0 hp (BP.noLF R hloop h c w d h1 hk)
  rw [← hk.dec] at hdd
  have hL := BP.learn R hloop h c w d h1 hk hp hrc
  have hpr := BP.probe R h c w d h1 hk
  have hlr : 2 ≤ (decode (R.lt t c).reg).fLab → (TC.lrn (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t w)).1 = (decode (R.lt t c).reg).fLab := by
    intro h2
    have hne : ((viewOf (R.lt t c)).r.fLab == 0) = false := by
      show ((decode (R.lt t c).reg).fLab == 0) = false
      simp; omega
    unfold TC.lrn
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hd0' : ((viewOf (R.lt t c)).r.dep == 0) = true := by
    show ((decode (R.lt t c).reg).dep == 0) = true
    simp [hd0]
  simp only [hd0', Bool.true_and] at hdd
  generalize hH : (TC.msAt R t w).filter (fun h => h.role == 3) = H at hdd
  have hHm : ∀ v ∈ H, ∃ j, (R.lt t j).mem.data.val = 3 ∧ v.r = (decode (R.lt t j).reg) ∧ v.lab = R.lab j := by
    intro v hv
    rw [← hH] at hv
    obtain ⟨hv1, hv2⟩ := List.mem_filter.mp hv
    obtain ⟨j, -, -, rfl⟩ := TC.ta_member_at R t w v hv1
    exact ⟨j, beq_iff_eq.mp hv2, rfl, FF.ch_lab R t j⟩
  have hHN : ∀ v ∈ H, v.r.fLab ≠ (viewOf (R.lt t c)).lab + 2 := by
    intro v hv
    obtain ⟨j, j3, jr, -⟩ := hHm v hv
    rw [jr, FF.ch_lab]
    exact hN j j3
  -- the depth of the far owner of port `0`
  have hD : ∀ a, home a = TC.mvP R.G (R.pos t c) 0 → depthL H 3 (R.lab a) ≤ 1 ∧
      ((R.lt t a).mem.data.val ≠ 3 → depthL H 3 (R.lab a) = 0) := by
    intro a ha
    refine ⟨BP.depth_le H _ ?_ ?_, fun hna => BP.depth_none H 2 _ ?_⟩
    · intro v hv hl u hu h2 hul
      obtain ⟨j, j3, jr, jl⟩ := hHm v hv
      obtain ⟨b, b3, -, bl⟩ := hHm u hu
      obtain rfl : j = a := R.hlab (jl.symm.trans hl)
      have hD0 : 0 < D := lt_of_lt_of_le hdeg (R.G.degree_le _)
      refine hQ c j b ⟨0, hD0⟩ h1 hp hd0 j3 b3 ?_ rfl hdeg ?_
      · rw [jr] at h2 hul; omega
      · rw [cl_nbr_eq_mvP]; exact ha.symm
    · intro v hv _
      obtain ⟨j, j3, jr, -⟩ := hHm v hv
      rw [jr]; exact hC.1 j j3
    · intro v hv hl
      obtain ⟨j, j3, -, jl⟩ := hHm v hv
      obtain rfl : j = a := R.hlab (jl.symm.trans hl)
      exact hna j3
  rcases hdd with ⟨-, k1, kv, kd, kf⟩ | ⟨hall, -, -, kf, kv⟩ |
    ⟨i, ⟨mi, hmi, hji, hri, rfl⟩, hmin, k2, kp, kn, -, kf1, kf2, opn, hopn, kv⟩
  · exact ⟨fun _ => Or.inl ⟨k1, kd.trans hd0, kf⟩,
      fun hv => absurd (kv.symm.trans hv) (by simp)⟩
  · refine ⟨fun hv => ?_, fun _ h2 => kf.trans (hlr h2)⟩
    exfalso
    rcases hL with ⟨a, -, ha, e⟩ | ⟨-, m, hm, hj, hr, -⟩
    · rcases BP.vac_false H _ _ _ hHN (kv.symm.trans hv) with q | q
      · omega
      · rw [e, Nat.add_sub_cancel] at q
        have := (hD a ha).1
        simp [b2n] at q
        omega
    · exact hall m hm hj hr
  · refine ⟨fun hv => Or.inr ?_, fun _ h2 => ?_⟩
    · have hvf := BP.vac_false H _ _ _ hHN (kv.symm.trans hv)
      have hb1 : b2n opn ≤ 1 := by cases opn <;> simp [b2n]
      rcases hL with ⟨a, haT, ha, e⟩ | ⟨e, m, hm, hj, hr, hj0, hg0⟩
      · rw [kf2 (by omega), e, Nat.add_sub_cancel] at hvf
        obtain ⟨q1, q2⟩ := hD a ha
        rcases hvf with q | q
        · omega
        have ho : opn = true := by
          cases opn
          · simp [b2n] at q; omega
          · rfl
        have ha3 : (R.lt t a).mem.data.val = 3 := by
          by_contra hna
          rw [q2 hna] at q; omega
        refine ⟨k2, ?_, kn, a, ha3, ha⟩
        obtain ⟨j, hij, hjl, hjr⟩ := hopn ho
        rw [kp]
        rcases BP.po_r0 _ _ _ hl0 hij hjl hjr with q0 | q0
        · exfalso
          have q0' : (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
            (decode (R.lt t c).reg)).getD (mi.r.job - 1) 0 = 0 := q0
          have := (hpr mi hmi hji).2.1 hri
          rw [q0', ← ha] at this
          exact this (h.homes.2.1 a (Or.inr ha3))
        · exact q0
      · exfalso
        have hi0 := hmin m hm hj hr
        have hi : mi.r.job - 1 = 0 := by omega
        have e2 := kf1 (by rw [hi]; exact hg0) e
        rw [e2, Nat.add_sub_cancel, BP.depth_none H 2] at hvf
        · omega
        · intro v hv hl
          obtain ⟨j, j3, -, jl⟩ := hHm v hv
          obtain ⟨u0, hu0⟩ := hU
          obtain ⟨u, hu, hu2, hun⟩ := BP.nu_mem (TC.msAt R t w) ⟨_, BP.mem_ms R t w u0 (Or.inl hu0)
            ((hk.all u0 (Or.inl hu0)).1.trans (hk.all w hk.mem).1.symm), hu0⟩
          obtain ⟨y, -, -, rfl⟩ := TC.ta_member_at R t w u hu
          rw [FF.ch_lab] at hun
          obtain rfl : j = y := R.hlab (jl.symm.trans (hl.trans hun))
          have : (R.lt t j).mem.data.val = 2 := hu2
          omega
    · have := hlr h2
      rw [kf2 (by omega), this]

/-- **The witness persists**: a child of `c` with `dep = 0` whose anchor is `c`. -/
theorem BP.keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hC : FF.ChainOk R t)
    (hQ : CI.Q3 R t home) (hA : BP.Aux R t) (hU : CI.Uns R t) (c x : Fin k) (hc : (R.lt t c).mem.data.val = 1)
    (hN' : CI.NoAnch R (t + 1) c) (hp : (decode (R.lt t x).reg).par = R.lab c + 1) (hf : (decode (R.lt t x).reg).fLab = R.lab c + 2)
    (hd : (decode (R.lt t x).reg).dep = 0) (hx : (R.lt t x).mem.data.val = 1 ∨ BP.F R t x) :
    (decode (R.lt (t + 1) x).reg).par = R.lab c + 1 ∧ (decode (R.lt (t + 1) x).reg).fLab = R.lab c + 2 ∧ (decode (R.lt (t + 1) x).reg).dep = 0 ∧
      ((R.lt (t + 1) x).mem.data.val = 1 ∨ BP.F R (t + 1) x) := by
  rcases hx with h1 | ⟨hF, h2⟩
  · rcases BP.ack R h x h1 with ⟨e1, er⟩ | ⟨w, d, hk⟩
    · rw [er]; exact ⟨hp, hf, hd, Or.inl e1⟩
    · have hY : BP.Y R t x := ⟨h1, by omega, hd⟩
      have hpar := (TC.tree_keep R hroot hinit ht h x (Or.inl h1)).2.2.1.trans hp
      have hNx : CI.NoAnch R t x := by
        intro g g3 hg
        have := hA.anc g x g3 hg (Or.inl hY)
        obtain rfl : g = c := R.hlab (by omega)
        omega
      obtain ⟨c1, c2⟩ := BP.core R hloop h hC hQ x w d hY (hA.rc x hY) hk hNx hU
      have hfb := (FF.ch_bound R h x).1
      rcases hk.out with ⟨o1, ov⟩ | ⟨o3, ov⟩
      · rcases c1 ov with ⟨-, kd, kf⟩ | ⟨-, -, -, a, a3, ha⟩
        · have hlr : (TC.lrn (R.G.degree (R.pos t x)) (sh_revOf (R.G.rev (R.pos t x)))
              (viewOf (R.lt t x)) (TC.msAt R t w)).1 = (decode (R.lt t x).reg).fLab := by
            have hne : ((viewOf (R.lt t x)).r.fLab == 0) = false := by
              show ((decode (R.lt t x).reg).fLab == 0) = false
              simp; omega
            unfold TC.lrn
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            rfl
          exact ⟨hpar, by rw [hk.flab, kf, hlr]; omega, by rw [hk.dep, kd]; omega, Or.inl o1⟩
        · exfalso
          obtain ⟨-, -, b, hb, hbl, hbh⟩ := (h.anchors x (Or.inl h1)).1 (by omega)
          have hfp : TC.fPort (decode (R.lt t x).reg) = 0 := by
            unfold TC.fPort; simp [BP.loop0 R hloop h x h1]
          rw [hfp, ← h.tree.1 x h1, ← ha] at hbh
          obtain rfl : b = c := R.hlab (by omega)
          have := h.homes.1 b a hb (Or.inr (Or.inl a3)) hbh
          subst this; omega
      · exfalso
        apply hN' x o3
        rw [hk.flab, c2 ov (by omega)]; omega
  · rcases BP.desig R hroot hinit ht h x hF h2 with e | ⟨e1, e2, e3⟩
    · obtain ⟨-, -, -, s1, s2, -, s4, -⟩ := BP.settle R h x (Or.inl h2) e
      exact ⟨s4.trans hp, s2.trans hf, s1.trans hd, Or.inl e⟩
    · rw [e3]; exact ⟨hp, hf, hd, Or.inr ⟨e2, e1⟩⟩

/-- **(B') after one round**: a settled agent with a parent, `dep = 1` and no anchored helper has a child anchored back at it with `dep = 0`, settled or the pending forward designee in `DEC`. -/
theorem CI.bPrime_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hC : FF.ChainOk R t)
    (hJ : CI.Joint R t home) (hu : CI.Uns R t) (hu' : CI.Uns R (t + 1)) :
    CI.BPrime R (t + 1) := by
  have hA := (BP.aux_all R hroot hinit hloop t ht).2
  obtain ⟨u0, hu0⟩ := hu
  obtain ⟨u1, hu1⟩ := hu'
  have hu1t := FF.ch_role2 R h u1 hu1
  -- no helper settles in this round
  have hH : ∀ g, (R.lt t g).mem.data.val = 3 → (R.lt (t + 1) g).mem.data.val ≠ 1 := by
    intro g g3 g1
    obtain ⟨g4, gm, -⟩ := BP.h_settle R h g g3 g1
    have hF := hA.ret.1 g u1 (Or.inr g3) gm hu1t
    have hm := h.dsync.1 u1 hF.1 hF.2.1 (Or.inr (Or.inl hF.2.2.1))
    exact gm ((h.group.2.1 g u1 (Or.inr g3) hF.1 g4 hF.2.1).2.1.trans hm)
  intro c hc1 hcp hcd hN'
  have hfin : ∀ x, (decode (R.lt t x).reg).par = R.lab c + 1 → (decode (R.lt t x).reg).fLab = R.lab c + 2 → (decode (R.lt t x).reg).dep = 0 →
      ((R.lt t x).mem.data.val = 1 ∨ BP.F R t x) → (R.lt t c).mem.data.val = 1 →
      ∃ x, (decode (R.lt (t + 1) x).reg).par = R.lab c + 1 ∧ (decode (R.lt (t + 1) x).reg).fLab = R.lab c + 2 ∧ (decode (R.lt (t + 1) x).reg).dep = 0 ∧
      ((R.lt (t + 1) x).mem.data.val = 1 ∨ ((R.lt (t + 1) x).mem.data.val = 2 ∧ (decode (R.lt (t + 1) x).reg).stage = 4 ∧ (decode (R.lt (t + 1) x).reg).mode = 0 ∧ (decode (R.lt (t + 1) x).reg).dkind = 2 ∧
          (decode (R.lt (t + 1) x).reg).dnew = R.lab x + 1)) := by
    intro x hp hf hd hx hc
    obtain ⟨a1, a2, a3, a4⟩ :=
      BP.keep R hloop hroot hinit ht h hC hJ.2.2.2.1 hA ⟨u0, hu0⟩ c x hc hN' hp hf hd hx
    refine ⟨x, a1, a2, a3, a4.imp_right ?_⟩
    rintro ⟨⟨hm, b1, b2, b3⟩, b0⟩
    obtain ⟨home', disc', h'⟩ := CL.cert_from R hroot hinit (t + 1) (by omega)
    exact ⟨b0, b1, h'.dsync.1 x hm b1 (Or.inr (Or.inl b2)), b2, b3⟩
  have hT := FF.ch_tree_t R hroot hinit ht h c (Or.inl hc1)
  have hcpt : 0 < (decode (R.lt t c).reg).par := by
    rw [← (TC.tree_keep R hroot hinit ht h c hT).2.2.1]; exact hcp
  have hN : CI.NoAnch R t c := by
    intro g g3 hg
    have g3' : (R.lt (t + 1) g).mem.data.val = 3 := by
      rcases (TC.tree_keep R hroot hinit ht h g (Or.inr (Or.inl g3))).2.1 (Or.inr g3) with e | e
      · exact absurd e (hH g g3)
      · exact e
    apply hN' g g3'
    rcases FF.ch_cls R hroot hinit ht h hC.1 g (Or.inr g3') with ⟨-, e, -⟩ | ⟨e, -⟩
    · rw [e, hg]
    · omega
  rcases BP.role h c with hc | hc | hc
  · by_cases hd1 : (decode (R.lt t c).reg).dep = 1
    · obtain ⟨x, hp, hf, hd, hx⟩ := hJ.2.2.1 c hc hcpt hd1 hN
      exact hfin x hp hf hd (hx.imp_right (fun q => ⟨⟨Or.inl q.1, q.2.1, q.2.2.2⟩, q.1⟩)) hc
    · have hd0 : (decode (R.lt t c).reg).dep = 0 := by have := hA.dep1 c hc; omega
      rcases BP.ack R h c hc with ⟨-, er⟩ | ⟨w, d, hk⟩
      · rw [er] at hcd; omega
      have hY : BP.Y R t c := ⟨hc, hcpt, hd0⟩
      have hv : d.vac = false := by
        rcases hk.out with ⟨-, e⟩ | ⟨e, -⟩
        · exact e
        · omega
      rcases (BP.core R hloop h hC hJ.2.2.2.1 c w d hY (hA.rc c hY) hk hN ⟨u0, hu0⟩).1 hv with
        ⟨-, kd, -⟩ | ⟨k2, kr, kn, -⟩
      · have := hk.dep; rw [kd] at this; omega
      obtain ⟨v, hv1, hv2, hvn⟩ := BP.nu_mem (TC.msAt R t w) ⟨_, BP.mem_ms R t w u0 (Or.inl hu0)
        ((hk.all u0 (Or.inl hu0)).1.trans (hk.all w hk.mem).1.symm), hu0⟩
      obtain ⟨x, hxm, -, rfl⟩ := TC.ta_member_at R t w v hv1
      rw [FF.ch_lab] at hvn
      obtain ⟨xp, x4, -, xh, -⟩ := hk.all x hxm
      obtain ⟨r1, r2, r3⟩ := hk.rcd x hxm
      have hF : TC.DesigF R t x := ⟨hxm, x4, r1.trans k2, by rw [r3, kn, hvn]⟩
      obtain ⟨p1, -, p3, -⟩ := h.recd.1 x hF
      rw [xh] at p1
      rw [xp, r2, kr] at p3
      have hdn := (h.dan x hF).2.1
      rw [ite_eq_left p3, p1] at hdn
      exact hfin x p1 hdn (hA.des x ⟨hF, hv2⟩).1 (Or.inr ⟨hF, hv2⟩) hc
  · exfalso
    have hF := (BP.settle2 R h c hc hc1).1
    have := (BP.settle R h c (Or.inl hc) hc1).2.2.2.1
    rw [(hA.des c ⟨hF, hc⟩).1] at this
    omega
  · exact absurd hc1 (hH c hc)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
