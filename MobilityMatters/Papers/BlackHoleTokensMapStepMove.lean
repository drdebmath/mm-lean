module

public import MobilityMatters.Papers.BlackHoleTokensMapStepRead

@[expose] public section

/-!
# The steps without reading: marker `#2`, the new marker node, the detours (hub task 6935)

The constant-token protocol of `Papers/BlackHoleTokensMapProto.lean` and the invariant `InvD` of
`Papers/BlackHoleTokensMapInvDesign.lean` are **our own (repaired) program and invariant, not the
printed ones**; they follow [Flocchini2012PingPong] §4 (Theorem 3, PDF p. 22; the partition,
PDF p. 21) and [Dobrev2006Searching] §5 (Lemma 5.2, PDF p. 22; Algorithm 3, PDF p. 23; Algorithm 4,
PDF p. 24).  This file proves four of the nine `Step` propositions of the design (hub task 6922,
tasks 3, 5, 6 and 8).  No survey row is booked, and `safety_inv` is not proved here.

In these four actions the agent `i` adopts and posts nothing, and its marker position `mk` does not
change; so the other agent stays current, lagging or last (`keep` of the reading steps, and
`keepDet` for the detours).  In a detour the agent goes along `dpath`, whose nodes are not the
black hole, and back (`detour_cases`).  When the read batch is picked up, both agents have the whole
history, so nobody still has to read it.

| source | Lean | hypotheses | status |
|---|---|---|---|
| walk, stage 1: put marker `#2`, go back (design (C)) | `stepWalk1 : StepWalk1 G h b` | none on `G`, `h`, `b` | PROVED |
| walk, stage 3: to the new marker node (design (C)) | `stepWalk3 : StepWalk3 G h b` | none on `G`, `h`, `b` | PROVED |
| the detour that fetches marker `#2` | `stepFetch : StepFetch G h b` | none on `G`, `h`, `b` | PROVED |
| the detour that fetches the read batch (D2) | `stepRecyc : StepRecyc G h b` | none on `G`, `h`, `b` | PROVED |

`NoLoops G`, `TwoConnected G`, `b ≠ h` and `WalkerFirst` are not used.  Each `Step` proposition
assumes, by its definition, `InvD` of the configuration before the action.
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapStepMove

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleMapLogMoves MobilityMatters.Papers.BlackHoleTokensMapPhases
open MobilityMatters.Papers.BlackHoleTokensMapProto
open MobilityMatters.Papers.BlackHoleTokensMapInvDesign
open MobilityMatters.Papers.BlackHoleTokensMapStepRead
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth oth_ne oth_oth fin2_cases)

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ} {G : PortGraph V D} {h b : V}

/-! ## The cautious walk, stages 1 and 3 -/

/-- The cautious walk in stage 1. -/
lemma walkAct_one {w : St V} {i : Fin 2} (hid : w.id = i) (hst : w.stg = 1) {oc j : ℕ}
    (hj : nextNew h ((phs G h w.hist).route i) ((phs G h w.hist).part i) w.a = some j) :
    walkAct G h w oc = goto G { setM2 w (code w.hist.length) with stg := 2, off := j - w.a }
      (((phs G h w.hist).route i).getD j h) := by
  subst hid
  unfold walkAct
  simp only [hj]
  rw [ite_eq_right (by omega), ite_eq_left hst]

/-- The cautious walk in stage 3. -/
lemma walkAct_three {w : St V} {i : Fin 2} (hid : w.id = i) (hst : w.stg = 3) {oc j : ℕ}
    (hj : nextNew h ((phs G h w.hist).route i) ((phs G h w.hist).part i) w.a = some j) :
    walkAct G h w oc = if w.a + w.off < j then
        goto G { w with off := w.off + 1 } (((phs G h w.hist).route i).getD (w.a + w.off + 1) h)
      else goto G { w with a := j + 1, stg := 0, off := 0 }
        (((phs G h w.hist).route i).getD (j + 1) h) := by
  subst hid
  unfold walkAct
  simp only [hj]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Walk, stage 1, preserves the invariant**: marker `#2` is put on the new node. -/
theorem stepWalk1 : StepWalk1 G h b := by
  refine stepIf_of ?_
  rintro HG i w s sts hP hA hB ⟨hm, hst⟩
  have hL := hA.live here_not_done
  have hW := hL.walk hm
  have hbn : w.cur ≠ b := fun hh => (hL.atb hh).2.2 rfl
  have hmk : mk G h i w = w.a := by simp [mk, hm, hst]
  obtain ⟨hok, hbU⟩ := phase_ok hP hA.pre hL.big
  obtain ⟨j, hj⟩ := hW.ex (by omega)
  obtain ⟨hm2, hc0⟩ := hW.s1 hst j hj
  have hsafe := hW.safe
  have hm1 := hW.m1
  rw [hmk] at hsafe hm1
  simp only [rt, pt, nxt] at hsafe hm1 hc0 hj
  have hn := nextNew_isNew hj
  have hjl := hn.2.1
  have hsj := walk_safe hP hA.pre hL.big hsafe hj
  have hpl : plan G h w (own h s w.cur) = walkAct G h w (own h s w.cur) := by
    unfold plan; rw [hm]
  have hs2 : setM2 w (code w.hist.length) =
      { w with m2 := some (w.cur, code w.hist.length) } := by
    rw [setM2, ite_eq_left (Or.inl hm2)]
  rw [hpl, walkAct_one hA.id hst hj, hs2]
  have hadj : Adj G w.cur (((phs G h w.hist).route i).getD j h) := by
    rw [hc0]; exact adj_symm ((hok.route i).adj _ hjl)
  obtain ⟨p, h1, h3⟩ := goto_adj
    (t := { w with m2 := some (w.cur, code w.hist.length), stg := 2, off := j - w.a }) rfl hadj
  unfold ResOK
  rw [h1, h3]
  have hmk' : ∀ (y : V), mk G h i { w with
      m2 := some (w.cur, code w.hist.length), stg := 2, off := j - w.a, cur := y } = w.a := by
    intro y; simp [mk, hm]
  refine ⟨fun hh => hh, keep hA hB (transit_not_done p) rfl rfl rfl rfl rfl ?_ ?_
    (Or.inl hm) (fun _ => ⟨hm, (hmk' _).trans hmk.symm⟩)
    (fun _ _ => (hmk.trans (hmk' _).symm).le)⟩
  · intro x c y d hx hy
    change w.m1 = _ at hx
    rw [hm1] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx hy
    rw [← hx.1, ← hy.1, hc0]
    intro he
    exact hn.2.2.2 ((mem_take_getD (h := h)).mpr ⟨_, by omega, by omega, he⟩)
  · refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsj j le_rfl),
      fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun _ => ?_,
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
    refine ⟨by simp, hW.alen, hW.ck, by rw [hmk']; exact hm1, fun _ => ⟨j, hj⟩,
      by rw [hmk']; exact hsafe, fun hs => by simp at hs, fun hs => by simp at hs,
      fun _ j' hj' => ?_, fun hs => by simp at hs⟩
    have : j = j' := Option.some.inj (hj.symm.trans hj')
    subst this
    refine ⟨?_, ?_, ?_, ?_⟩
    · change some (w.cur, _) = _
      rw [hc0]; rfl
    · change ((phs G h w.hist).route i).getD (j + 1) h ≠ b
      rw [← hc0]; exact hbn
    · change w.a + (j - w.a) ≤ j
      omega
    · change _ = ((phs G h w.hist).route i).getD (w.a + (j - w.a)) h
      rw [show w.a + (j - w.a) = j by omega]

/-- **Walk, stage 3, preserves the invariant**: the agent goes to its new marker node. -/
theorem stepWalk3 : StepWalk3 G h b := by
  refine stepIf_of ?_
  rintro HG i w s sts hP hA hB ⟨hm, hst⟩
  have hL := hA.live here_not_done
  have hW := hL.walk hm
  obtain ⟨hok, hbU⟩ := phase_ok hP hA.pre hL.big
  obtain ⟨j, hj⟩ := hW.ex (by omega)
  obtain ⟨hm2, ho1, hle, hc0⟩ := hW.s3 hst j hj
  have hsafe := hW.safe
  have hm1 := hW.m1
  simp only [nxt, rt, pt] at hj
  have hmk : mk G h i w = j + 1 := by simp [mk, hm, hst, nxt, rt, pt, hj]
  rw [hmk] at hsafe hm1
  simp only [rt] at hsafe hm1 hc0
  have hn := nextNew_isNew hj
  have hjl := hn.2.1
  have hpl : plan G h w (own h s w.cur) = walkAct G h w (own h s w.cur) := by
    unfold plan; rw [hm]
  rw [hpl, walkAct_three hA.id hst hj]
  split_ifs with hlt
  · -- towards the new marker node
    have hadj : Adj G w.cur (((phs G h w.hist).route i).getD (w.a + w.off + 1) h) := by
      rw [hc0]; exact (hok.route i).adj _ (by omega)
    obtain ⟨p, h1, h3⟩ := goto_adj (t := { w with off := w.off + 1 }) rfl hadj
    unfold ResOK
    rw [h1, h3]
    have hmk' : ∀ (o : ℕ) (y : V), mk G h i { w with off := o, cur := y } = j + 1 := by
      intro o y; simp [mk, hm, hst, nxt, rt, pt, hj]
    refine ⟨fun hh => hh, keep hA hB (transit_not_done p) rfl rfl rfl rfl rfl hA.mm ?_
      (Or.inl hm) (fun _ => ⟨hm, (hmk' _ _).trans hmk.symm⟩)
      (fun _ _ => (hmk.trans (hmk' _ _).symm).le)⟩
    refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsafe _ (by omega)),
      fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun _ => ?_,
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
    refine ⟨hW.stg, hW.alen, hW.ck, by rw [hmk']; exact hm1, fun _ => ⟨j, hj⟩,
      by rw [hmk']; exact hsafe, fun hs => by simp [hst] at hs, fun hs => by simp [hst] at hs,
      fun hs => by simp [hst] at hs, fun _ j' hj' => ?_⟩
    have : j = j' := Option.some.inj (hj.symm.trans hj')
    subst this
    refine ⟨hm2, ?_, ?_, rfl⟩
    · change 1 ≤ w.off + 1
      omega
    · change w.a + (w.off + 1) ≤ j
      omega
  · -- at the new marker node the walk goes on from there
    have haj : w.a + w.off = j := by omega
    have hadj : Adj G w.cur (((phs G h w.hist).route i).getD (j + 1) h) := by
      rw [hc0, haj]; exact (hok.route i).adj _ hjl
    obtain ⟨p, h1, h3⟩ := goto_adj (t := { w with a := j + 1, stg := 0, off := 0 }) rfl hadj
    unfold ResOK
    rw [h1, h3]
    have hmk' : ∀ (y : V), mk G h i { w with a := j + 1, stg := 0, off := 0, cur := y } =
        j + 1 := by
      intro y; simp [mk, hm]
    refine ⟨fun hh => hh, keep hA hB (transit_not_done p) rfl rfl rfl rfl rfl hA.mm ?_
      (Or.inl hm) (fun _ => ⟨hm, (hmk' _).trans hmk.symm⟩)
      (fun _ _ => (hmk.trans (hmk' _).symm).le)⟩
    refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsafe _ le_rfl),
      fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun _ => ?_,
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
    exact ⟨by simp, hjl, Or.inr ⟨by simp, hn.2⟩, by rw [hmk']; exact hm1,
      fun hs => absurd rfl hs, by rw [hmk']; exact hsafe,
      fun _ => ⟨hm2, rfl, fun _ => rfl, fun j' hj' => (nextNew_isNew hj').1⟩,
      fun hs => by simp at hs, fun hs => by simp at hs, fun hs => by simp at hs⟩

/-! ## The detours -/

omit [Fintype V] [DecidableEq V] in
/-- A node of a path is one of its members. -/
lemma getD_mem_path {l : List V} {t : ℕ} (ht : t < l.length) : l.getD t h ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  exact List.getElem_mem ht

/-- **The action of a detour**: one step along the path, out or back; or the turn at the far end;
or the end of the detour, at the start of the path. -/
lemma detour_cases {w : St V} (hD : DetOK G h b w) (atEnd fin : St V → St V)
    (hc : (atEnd w).cur = w.cur) :
    (∃ p o, o + 1 + w.stg ≤ w.dpath.length ∧
      (detourAct G h w atEnd fin).1 = { w with off := o, cur := w.dpath.getD o h } ∧
      afterAct (net G) w.cur (detourAct G h w atEnd fin).2 = .transit p) ∨
    (∃ p o, w.stg = 0 ∧ w.cur = w.dpath.getD (w.dpath.length - 1) h ∧
      o + 2 ≤ w.dpath.length ∧
      (detourAct G h w atEnd fin).1 =
        { atEnd w with stg := 1, off := o, cur := w.dpath.getD o h } ∧
      afterAct (net G) w.cur (detourAct G h w atEnd fin).2 = .transit p) ∨
    (w.stg = 1 ∧ w.cur = w.dpath.getD 0 h ∧ detourAct G h w atEnd fin = (fin w, .wait)) := by
  have hlen := hD.len
  have hstg := hD.stg
  have hoff := hD.off
  have hcur := hD.cur
  have hback : 0 < w.off → Adj G w.cur (w.dpath.getD (w.off - 1) h) := by
    intro h0
    have := hD.adj (w.off - 1) (by omega)
    rw [show w.off - 1 + 1 = w.off by omega, ← hcur] at this
    exact adj_symm this
  unfold detourAct
  by_cases h0 : w.stg = 0
  · rw [ite_eq_left h0]
    by_cases h1 : w.off + 1 < w.dpath.length
    · rw [ite_eq_left h1]
      have hadj : Adj G w.cur (w.dpath.getD (w.off + 1) h) := by
        rw [hcur]; exact hD.adj _ h1
      obtain ⟨p, e1, e2⟩ := goto_adj (t := { w with off := w.off + 1 }) rfl hadj
      exact Or.inl ⟨p, w.off + 1, by omega, e1, e2⟩
    · rw [ite_eq_right h1]
      obtain ⟨p, e1, e2⟩ := goto_adj (t := { atEnd w with stg := 1, off := w.off - 1 }) hc
        (hback (by omega))
      refine Or.inr (Or.inl ⟨p, w.off - 1, h0, ?_, by omega, e1, e2⟩)
      rw [show w.dpath.length - 1 = w.off by omega]
      exact hcur
  · rw [ite_eq_right h0]
    by_cases h1 : 0 < w.off
    · rw [ite_eq_left h1]
      obtain ⟨p, e1, e2⟩ := goto_adj (t := { w with off := w.off - 1 }) rfl (hback h1)
      exact Or.inl ⟨p, w.off - 1, by omega, e1, e2⟩
    · rw [ite_eq_right h1]
      refine Or.inr (Or.inr ⟨by omega, ?_, rfl⟩)
      rw [hcur, show w.off = 0 by omega]

/-- The clauses of a detour after a step along its path. -/
lemma detOK_move {w w' : St V} (hD : DetOK G h b w) (hh : w'.hist = w.hist)
    (hp : w'.dpath = w.dpath) (hs : w'.stg ≤ 1) (ho : w'.off + 1 + w'.stg ≤ w.dpath.length)
    (hc : w'.cur = w.dpath.getD w'.off h) : DetOK G h b w' :=
  ⟨by rw [hp]; exact hD.len, by rw [hp, hh]; exact hD.first, hs, by rw [hp]; exact ho,
    by rw [hp]; exact hc, by rw [hp]; exact hD.adj, by rw [hp]; exact hD.safe⟩

/-- **An action of a detour**: history, counters and marker position stay; the batch stays, or it
is picked up when the other agent has the whole history. -/
lemma keepDet {HG : List (Fin 2 × ℕ)} {i : Fin 2} {w s w' : St V} {sts st' : Status D}
    (hA : AgOK G h b HG i w s .here sts) (hB : AgOK G h b HG (oth i) s w sts .here)
    (hd : ¬ IsDone st') (hid : w'.id = w.id) (hh : w'.hist = w.hist) (hr : w'.rpar = w.rpar)
    (hb : w'.bat = w.bat ∨ (w'.bat = none ∧ s.hist = HG)) (hc : w'.bcnt = w.bcnt)
    (hmm : ∀ x c y d, w'.m1 = some (x, c) → w'.m2 = some (y, d) → x ≠ y)
    (hL : LiveOK G h b i w' st')
    (hm : w'.mode = .walk ∨ w'.mode = .fetch ∨
      ((w'.mode = .recyc ∨ w'.mode = .chase) ∧ w.hist = HG ∧ s.hist = HG))
    (hch : w'.mode = .chase → w'.a ≤ mk G h (oth i) s)
    (hmk : mk G h i w' = mk G h i w) :
    AgOK G h b HG i w' s st' sts ∧ AgOK G h b HG (oth i) s w' sts st' := by
  have hfull : w'.mode = .tail ∨ w'.mode = .recyc ∨ w'.mode = .chase →
      w.hist = HG ∧ s.hist = HG := by
    intro hx
    rcases hm with hm | hm | hm
    · rw [hm] at hx; simp at hx
    · rw [hm] at hx; simp at hx
    · exact hm.2
  refine ⟨⟨hid.trans hA.id, by rw [hh]; exact hA.pre, by rw [hr]; exact hA.rpar, hmm, ?_,
    fun hx => absurd hx hd, fun _ => hL, fun _ hx => by rw [hh]; exact (hfull hx).1,
    fun _ hx => (hfull (Or.inr hx)).2, fun _ hx => hch hx, ?_⟩,
    ⟨hB.id, hB.pre, hB.rpar, hB.mm, hB.bat, hB.done, hB.live, hB.full,
    fun h1 h3 => by rw [hh]; exact hB.both h1 h3, fun h1 h3 => ?_, ?_⟩⟩
  · intro x g hx
    rcases hb with hb | ⟨hb, -⟩
    · rw [hc]; exact hA.bat x g (hb.symm.trans hx)
    · rw [hb] at hx; cases hx
  · rcases hA.sync with hs | hs | hs
    · exact Or.inl (by rw [hc]; exact hs)
    · rcases hb with hb | ⟨-, hb⟩
      · refine Or.inr (Or.inl ⟨by rw [hh]; exact hs.full, hs.lt, ?_, by rw [hc]; exact hs.par,
          hs.mode, hs.ndone, by rw [hb]; exact hs.ev⟩)
        rcases hs.le with hle | hle
        · exact Or.inl hle
        · exact absurd hle.2 here_not_done
      · have := hs.lt
        rw [hb] at this
        omega
    · exact absurd hs.2.1 here_not_done
  · have := hB.behind h1 h3
    rw [oth_oth] at this ⊢
    rw [hmk]
    exact this
  · rcases hB.sync with hs | hs | hs
    · exact Or.inl (by rw [hh, hr]; exact hs)
    · have hw : w'.mode = .start ∨ w'.mode = .walk ∨ w'.mode = .fetch := by
        rcases hm with hm | hm | ⟨-, hm, -⟩
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr hm)
        · have := hs.lt
          rw [hm] at this
          omega
      refine Or.inr (Or.inl ⟨hs.full, by rw [hh]; exact hs.lt, by rw [hh]; exact hs.le,
        by rw [hr]; exact hs.par, hw, hd, ?_⟩)
      have := hs.ev
      simp only [oth_oth, rt, pt, hh, hmk] at this ⊢
      exact this
    · exact Or.inr (Or.inr ⟨by rw [hh]; exact hs.1, hs.2.1, hd, by rw [hr]; exact hs.2.2.2.1,
        by rw [hh]; exact hs.2.2.2.2⟩)

/-- **The detour that fetches marker `#2` preserves the invariant.** -/
theorem stepFetch : StepFetch G h b := by
  refine stepIf_of ?_
  intro HG i w s sts hP hA hB hm
  have hL := hA.live here_not_done
  have hD := hL.det (Or.inl hm)
  obtain ⟨hm1, hF0, hF1⟩ := hL.fetch hm
  obtain ⟨hok, -⟩ := phase_ok hP hA.pre hL.big
  have hmk : mk G h i w = 0 := by simp [mk, hm]
  have hlen := hD.len
  have hsafe : ∀ o, o < w.dpath.length → w.dpath.getD o h ≠ b :=
    fun o ho => hD.safe _ (getD_mem_path ho)
  have hpl : plan G h w (own h s w.cur) = detourAct G h w dropM2
      (fun t => { t with mode := .walk, a := 0, stg := 0, off := 0 }) := by
    unfold plan; rw [hm]
  have hcd : (dropM2 w).cur = w.cur := (fr_dropM2 h w).1
  rw [hpl]
  unfold ResOK
  rcases detour_cases hD dropM2 (fun t => { t with mode := .walk, a := 0, stg := 0, off := 0 }) hcd
    with ⟨p, o, ho, e1, e2⟩ | ⟨p, o, hst, hcur, ho, e1, e2⟩ | ⟨hst, hcur, e⟩
  · -- one step along the path
    rw [e1, e2]
    refine ⟨fun hh => hh, keepDet hA hB (transit_not_done p) rfl rfl rfl (Or.inl rfl) rfl hA.mm ?_
      (Or.inr (Or.inl hm)) (fun hx => by simp [hm] at hx) (by simp [mk, hm])⟩
    exact ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsafe _ (by omega)),
      fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun hm' => by simp [hm] at hm',
      fun _ => detOK_move hD rfl rfl hD.stg ho rfl, fun _ => ⟨hm1, hF0, hF1⟩,
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
  · -- marker `#2` is picked up at the far end
    have hd2 : dropM2 w = { w with m2 := none } := by
      rw [dropM2, ite_eq_left (by rw [(hF0 hst).1, hcur])]
    rw [hd2] at e1
    rw [e1, e2]
    refine ⟨fun hh => hh, keepDet hA hB (transit_not_done p) rfl rfl rfl (Or.inl rfl) rfl
      (fun x c y d _ hx => by cases hx) ?_
      (Or.inr (Or.inl hm)) (fun hx => by simp [hm] at hx) (by simp [mk, hm])⟩
    exact ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsafe _ (by omega)),
      fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun hm' => by simp [hm] at hm',
      fun _ => detOK_move hD rfl rfl le_rfl ho rfl,
      fun _ => ⟨hm1, fun hs => by simp at hs, fun _ => rfl⟩,
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
  · -- back at the marker node: the walk starts
    rw [e]
    have hr0 : ((phs G h w.hist).route i).getD 0 h = w.cur := by
      rw [(hok.route i).first, hcur, hD.first]
    have hbn : w.cur ≠ b := by rw [hcur]; exact hsafe 0 (by omega)
    refine ⟨fun hh => hh, keepDet hA hB here_not_done rfl rfl rfl (Or.inl rfl) rfl hA.mm ?_
      (Or.inl rfl) (fun hx => by simp at hx) (by simp [mk, hm])⟩
    refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc hbn,
      fun hm' => by simp at hm', fun _ => hL.sput (by rw [hm]; decide),
      fun ho _ => hL.own ho (Or.inr (Or.inl hm)), hL.batE, fun _ => ?_,
      fun hm' => by simp at hm', fun hm' => by simp at hm', fun hm' => by simp at hm',
      fun hm' => by simp at hm', fun hm' => by simp at hm', fun hm' => by simp at hm'⟩
    have hmk' : mk G h i { w with mode := .walk, a := 0, stg := 0, off := 0 } = 0 := by simp [mk]
    refine ⟨Nat.zero_le _, (hok.route i).pos, Or.inl rfl, ?_, fun hs => absurd rfl hs, ?_,
      fun _ => ⟨hF1 hst, hr0.symm, fun _ => rfl, fun j _ => Nat.zero_le _⟩,
      fun hs => by simp at hs, fun hs => by simp at hs, fun hs => by simp at hs⟩
    · rw [hmk']
      simp only [rt]
      rw [hr0, hm1, hcur, hD.first]
    · rw [hmk']
      intro u hu
      obtain rfl : u = 0 := by omega
      simp only [rt]
      rw [hr0]; exact hbn

/-- **The detour that fetches the read batch preserves the invariant.** -/
theorem stepRecyc : StepRecyc G h b := by
  refine stepIf_of ?_
  intro HG i w s sts hP hA hB hm
  have hL := hA.live here_not_done
  have hD := hL.det (Or.inr hm)
  have hfar := hL.far (Or.inr (Or.inl hm))
  obtain ⟨hno, hR0, hR1⟩ := hL.recyc hm
  obtain ⟨hok, -⟩ := phase_ok hP hA.pre hL.big
  have hfull := hA.full here_not_done (Or.inr (Or.inl hm))
  have hboth := hA.both here_not_done (Or.inl hm)
  have hlen := hD.len
  have hsafe : ∀ o, o < w.dpath.length → w.dpath.getD o h ≠ b :=
    fun o ho => hD.safe _ (getD_mem_path ho)
  have hpl : plan G h w (own h s w.cur) = detourAct G h w dropBat
      (fun t => { t with mode := .chase, a := 0 }) := by
    unfold plan; rw [hm]
  have hcd : (dropBat w).cur = w.cur := (fr_dropBat h w).1
  rw [hpl]
  unfold ResOK
  rcases detour_cases hD dropBat (fun t => { t with mode := .chase, a := 0 }) hcd
    with ⟨p, o, ho, e1, e2⟩ | ⟨p, o, hst, hcur, ho, e1, e2⟩ | ⟨hst, hcur, e⟩
  · -- one step along the path
    rw [e1, e2]
    refine ⟨fun hh => hh, keepDet hA hB (transit_not_done p) rfl rfl rfl (Or.inl rfl) rfl hA.mm ?_
      (Or.inr (Or.inr ⟨Or.inl hm, hfull, hboth⟩)) (fun hx => by simp [hm] at hx)
      (by simp [mk, hm])⟩
    exact ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsafe _ (by omega)),
      fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun hm' => by simp [hm] at hm',
      fun _ => detOK_move hD rfl rfl hD.stg ho rfl, fun hm' => by simp [hm] at hm',
      fun _ => hfar, fun hm' => by simp [hm] at hm',
      fun _ => ⟨hno, hR0, hR1⟩, fun hm' => by simp [hm] at hm'⟩
  · -- the batch is picked up at the far end
    have hd2 : dropBat w = { w with bat := none } := by
      rw [dropBat, ite_eq_left (by rw [hR0 hst, hcur])]
    rw [hd2] at e1
    rw [e1, e2]
    refine ⟨fun hh => hh, keepDet hA hB (transit_not_done p) rfl rfl rfl (Or.inr ⟨rfl, hboth⟩) rfl
      hA.mm ?_ (Or.inr (Or.inr ⟨Or.inl hm, hfull, hboth⟩)) (fun hx => by simp [hm] at hx)
      (by simp [mk, hm])⟩
    exact ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsafe _ (by omega)),
      fun hm' => by simp [hm] at hm', hL.sput, fun ho _ => absurd ho hno,
      fun x g hx => (by cases hx), fun hm' => by simp [hm] at hm',
      fun _ => detOK_move hD rfl rfl le_rfl ho rfl, fun hm' => by simp [hm] at hm',
      fun _ => hfar, fun hm' => by simp [hm] at hm',
      fun _ => ⟨hno, fun hs => by simp at hs, fun _ => rfl⟩, fun hm' => by simp [hm] at hm'⟩
  · -- back at the end of the own route: the chase starts
    rw [e]
    have hr0 : ((phs G h w.hist).route (oth i)).getD 0 h = w.cur := by
      rw [(hok.route (oth i)).first, hcur, hD.first]
    have hbn : w.cur ≠ b := by rw [hcur]; exact hsafe 0 (by omega)
    refine ⟨fun hh => hh, keepDet hA hB here_not_done rfl rfl rfl (Or.inl rfl) rfl hA.mm ?_
      (Or.inr (Or.inr ⟨Or.inr rfl, hfull, hboth⟩)) (fun _ => Nat.zero_le _) (by simp [mk, hm])⟩
    exact ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc hbn,
      fun hm' => by simp at hm', fun _ => hL.sput (by rw [hm]; decide),
      fun ho _ => absurd ho hno, hL.batE, fun hm' => by simp at hm', fun hm' => by simp at hm',
      fun hm' => by simp at hm', fun _ => hfar, fun hm' => by simp at hm',
      fun hm' => by simp at hm', fun _ => ⟨hR1 hst, (hok.route (oth i)).pos, hr0.symm⟩⟩

end MobilityMatters.Papers.BlackHoleTokensMapStepMove
