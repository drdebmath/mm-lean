module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveRetStop
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsPreorder
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceFreeze

@[expose] public section

/-!
# Runs of `rootedRule`: the Retrace remaining set (hub task 3633), pure layer

[Pattanayak2025OptimalAsync] Thm 2 p. 19, Lemma 8, Alg. 5/6: during Retrace the group walks the DFS
tree in reverse; every helper of the group lies in the part of the tree the reverse traversal can
still enter (`RS.Rem`, Run/MacroMoveRetStop.lean).  This file holds the round-free part of the
argument: how the remaining set changes under one move of `decideRet` (Alg. 6) and across a round
that keeps the tree records (`FZ.rec`, Run/RetraceFreeze.lean), and what a forward decision that
switches to Retrace designates (`decideDfs`, `mode' = 1` iff at most one unsettled member).

* `RR.down`: a move to the child `c` of `a0` at port `want - 1` (kind `4`): the remaining set of `a0`
  without `c` lies in that of `c` in mode `1`.
* `RR.up`: a move to the parent `p` of `a0` with nothing requested below (kind `5`): the remaining set
  of `a0` without `p` lies in that of `p` in mode `2` with sibling pointer `sib a0`.
* `RR.rem_congr`: the remaining set reads only roles `1`/`3` and the `par`/`pAt`/`sib` records.

| source | Lean name | status |
|---|---|---|
| (helpers) closures, record extraction | `RR.rtg`, `RR.recEq`, `RR.recEq2`, `RR.parUniq` | PROVED |
| Alg. 6: kind `5` has nothing requested | `RR.dret5` | PROVED |
| Alg. 5: a switching forward decision designates every unsettled member | `RR.dd_one`, `RR.dd_rec` | PROVED |
| Lemma 8, the remaining set across a frozen round | `RR.rem_congr` | PROVED |
| Lemma 8, one move down / up | `RR.down`, `RR.up` | PROVED |
| Alg. 5: unsettled agents stay in DFS mode and every switching record designates them, on every round; so a Retrace-mode member is a helper | `RR.HR`, `RR.hr_init`, `RR.hr_succ`, `RR.hr_run`, `RR.helper` | PROVED |
| (helper) sibling chain from the child order (moved here from Run/MacroMoveRetrace.lean) | `mr_earlier` | PROVED |
| the DFS tree has one root, on every round | `RR.RootU`, `RR.rootU_init`, `RR.rootU_succ`, `RR.rootU_run` | PROVED |
| Lemma 8 on the tree: below the top agent every owner is an ancestor of it or under an earlier sibling of an ancestor | `RR.anc_up` | PROVED |
| (helper) two tree children at one port are equal | `RR.childEq` | PROVED |
| Lemma 8 along the Retrace phase: the position invariant (stage `0`: remaining set of the agent at the node; stage `4`: of the target) for one round, via `RR.down`/`RR.up`, `TC.rj_dret`, records frozen (`FZ.agent_step`) | `RR.S`, `RR.s_succ` | PROVED |
| Lemma 8: `RS.RetRem` on every round from the first Retrace entry (base by `TC.first_ret_J` + `RR.anc_up`) | `RR.retRem_after` | PROVED |
| Thm 2 p. 19 / Alg. 6: a deciding Retrace group never stops at an exhausted root (before the entry: `FR.nodec`; after: `macroMove_ret_noStop_of`) | `RR.noStop` | PROVED |

Closure: above 60 files (`Run/TraversalCertificate.lean` alone has 60, as for #3453/#3703).  No
`MacroInv` import.  Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Small helpers -/

theorem RR.rtg {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    a = b ∨ Relation.TransGen r a b := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    rcases ih with rfl | h
    · exact Or.inr (Relation.TransGen.single hbc)
    · exact Or.inr (h.tail hbc)

theorem RR.recEq {r r' : Reg} {d : Dec} {B : ℕ}
    (e : decRec r' = (decRec (withDec r d)).map (fun x => min x B)) :
    r'.dkind = min d.kind B ∧ r'.dport = min d.port B ∧ r'.dnew = min d.new B ∧
      r'.dmode = min d.mode' B ∧ r'.dcarry = min d.carry' B := by
  simp only [decRec, withDec, List.map_cons, List.map_nil, List.cons.injEq] at e
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.1⟩

theorem RR.recEq2 {r r' : Reg} (e : decRec r' = decRec r) :
    r'.dkind = r.dkind ∧ r'.dport = r.dport ∧ r'.dnew = r.dnew ∧ r'.dmode = r.dmode ∧
      r'.dcarry = r.dcarry := by
  simp only [decRec, List.cons.injEq] at e
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.1⟩

/-- A settled agent or helper has one tree parent. -/
theorem RR.parUniq {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {a q p : Fin k} (hq : RS.ParOf R t a q) (hp : RS.ParOf R t a p) : q = p :=
  R.hlab (by have e1 := hq.2; have e2 := hp.2; omega)

/-- A kind-`5` Retrace decision has nothing requested below. -/
theorem RR.dret5 (o : View) (ms : List View) (mode carry G : ℕ)
    (h : (decideRet o ms mode carry G).kind = 5) :
    (if mode == 1 then o.r.last else carry) = 0 := by
  unfold decideRet at h
  dsimp only at h
  by_contra hW
  rw [ite_eq_left (Nat.pos_of_ne_zero hW)] at h
  simp at h

/-- A forward decision that switches to Retrace designates every unsettled member. -/
theorem RR.dd_one (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 2) (hm : (decideDfs deg revN o ms G).mode' ≠ 0)
    (v : View) (hv : v ∈ ms) (hv2 : v.role = 2) :
    (decideDfs deg revN o ms G).new = v.lab + 1 := by
  generalize hd : decideDfs deg revN o ms G = d at hk hm ⊢
  have e : d.kind = 2 → d.new = (((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab) + 1 ∧
      d.mode' = (if (ms.filter (fun m : View => m.role == 2)).length ≤ 1 then 1 else 0) := by
    rw [← hd]
    unfold decideDfs
    dsimp only
    split_ifs <;> (try split) <;> (try split_ifs) <;>
      first | (intro _; exact ⟨rfl, rfl⟩) | (intro hk; simp at hk)
  obtain ⟨hn, hmd⟩ := e hk
  rw [hmd] at hm
  have hl : (ms.filter (fun m : View => m.role == 2)).length ≤ 1 := by
    by_contra hc
    rw [ite_eq_right hc] at hm
    exact hm rfl
  have hvU : v ∈ ms.filter (fun m : View => m.role == 2) :=
    List.mem_filter.mpr ⟨hv, by simp [hv2]⟩
  rw [hn]
  generalize ms.filter (fun m : View => m.role == 2) = U at hl hvU ⊢
  rcases U with _ | ⟨u, _ | ⟨u2, us⟩⟩
  · simp at hvU
  · simp only [List.mem_singleton] at hvU
    subst hvU
    simp
  · simp at hl

theorem RR.dd_rec {r r' : Reg} {deg : ℕ} {revN : ℕ → ℕ} {o : View} {ms : List View} {G B : ℕ}
    (hB : 8 ≤ B)
    (e : decRec r' = (decRec (withDec r (decideDfs deg revN o ms G))).map (fun x => min x B))
    (hk : r'.dkind = 2) (hm : r'.dmode ≠ 0) (v : View) (hv : v ∈ ms) (hv2 : v.role = 2) :
    r'.dnew = min (v.lab + 1) B := by
  obtain ⟨ek, -, en, em, -⟩ := RR.recEq e
  have hdk : (decideDfs deg revN o ms G).kind = 2 := by omega
  have hdm : (decideDfs deg revN o ms G).mode' ≠ 0 := by
    intro h0; rw [h0] at em; omega
  rw [en, RR.dd_one deg revN o ms G hdk hdm v hv hv2]

/-! ## The remaining set across one round and one move -/

/-- The remaining set only reads the roles `1`/`3` and the `par`/`pAt`/`sib` records. -/
theorem RR.rem_congr {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {x y : ℕ}
    (hr : ∀ c, ((R.lt y c).mem.data.val = 1 ∨ (R.lt y c).mem.data.val = 3) ↔
      ((R.lt x c).mem.data.val = 1 ∨ (R.lt x c).mem.data.val = 3))
    (hf : ∀ c, FZ.rec (decode (R.lt y c).reg) = FZ.rec (decode (R.lt x c).reg))
    {a : Fin k} {m cy : ℕ} {i : Fin k} (h : RS.Rem R x a m cy i) : RS.Rem R y a m cy i := by
  have hp : ∀ c, (decode (R.lt y c).reg).par = (decode (R.lt x c).reg).par ∧
      (decode (R.lt y c).reg).pAt = (decode (R.lt x c).reg).pAt ∧
      (decode (R.lt y c).reg).sib = (decode (R.lt x c).reg).sib := by
    intro c
    have e := hf c
    simp only [FZ.rec, Prod.mk.injEq] at e
    exact ⟨e.1, e.2.1, e.2.2.2.2⟩
  have e1 : RS.ParOf R y = RS.ParOf R x := by
    funext c b; apply propext; unfold RS.ParOf; rw [hr c, (hp c).1]
  have e2 : RS.SibStep R y = RS.SibStep R x := by
    funext c b; apply propext; unfold RS.SibStep
    rw [hr c, (hp c).1, (hp b).1, (hp c).2.1, (hp b).2.2]
  have e3 : ∀ c, (decode (R.lt y c).reg).pAt = (decode (R.lt x c).reg).pAt := fun c => (hp c).2.1
  unfold RS.Rem RS.FromPort RS.Up RS.Under RS.Desc RS.Earlier
  rw [e1, e2]
  simp only [e3]
  exact h

/-- **A move down** to the child `c` of `a0` (Alg. 6, kind `4`): the remaining set of `a0` without
`c` lies in that of `c` in mode `1`.  In mode `1` every child of `a0` is `c` or an earlier sibling
of it (`h1`, from `RS.ChildChain`); in mode `2` the child at port `cy - 1` is `c` (`h2`). -/
theorem RR.down {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {a0 c i : Fin k} {m cy : ℕ} (cy' : ℕ) (hrem : RS.Rem R t a0 m cy i)
    (hc : RS.ParOf R t c a0)
    (h1 : m = 1 → ∀ y, RS.ParOf R t y a0 → y = c ∨ RS.Earlier R t y c)
    (h2 : m ≠ 1 → ∀ s, RS.ParOf R t s a0 → (decode (R.lt t s).reg).pAt + 1 = cy → s = c) :
    i = c ∨ RS.Rem R t c 1 cy' i := by
  rcases hrem with ⟨hm, hd⟩ | ⟨hm, s, s', hs, hcy, hs', hu⟩ | ⟨z, s, hz, he, hu⟩ | hd
  · obtain ⟨y, hiy, hya⟩ := Relation.TransGen.tail'_iff.mp
      (hd : Relation.TransGen (RS.ParOf R t) i a0)
    rcases h1 hm y hya with rfl | hyc
    · rcases RR.rtg hiy with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl ⟨rfl, e⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, y, Or.inl rfl, hyc, RR.rtg hiy⟩)))
  · have hsc : s = c := h2 hm s hs hcy
    rw [hsc] at hs'
    rcases hs' with e | hes
    · rw [e] at hu
      rcases hu with e' | e'
      · exact Or.inl e'
      · exact Or.inr (Or.inl ⟨rfl, e'⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, s', Or.inl rfl, hes, hu⟩)))
  · have hcz : RS.Desc R t c z := by
      rcases hz with e | hz
      · rw [e]; exact Relation.TransGen.single hc
      · exact Relation.TransGen.head hc (hz : Relation.TransGen (RS.ParOf R t) a0 z)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z, s, Or.inr hcz, he, hu⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (Relation.TransGen.head hc (hd : Relation.TransGen (RS.ParOf R t) a0 i)))))

/-- **A move up** to the parent `p` of `a0` (Alg. 6, kind `5`, nothing requested below): the
remaining set of `a0` without `p` lies in that of `p` in mode `2` with sibling pointer `sib a0`. -/
theorem RR.up {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {a0 p i : Fin k} {m cy : ℕ} (hrem : RS.Rem R t a0 m cy i) (hp : RS.ParOf R t a0 p)
    (h1 : m = 1 → ∀ y, ¬ RS.ParOf R t y a0) (h2 : m ≠ 1 → cy = 0) :
    i = p ∨ RS.Rem R t p 2 (decode (R.lt t a0).reg).sib i := by
  rcases hrem with ⟨hm, hd⟩ | ⟨hm, s, s', hs, hcy, hs', hu⟩ | ⟨x, s, hx, he, hu⟩ | hd
  · obtain ⟨y, -, hya⟩ := Relation.TransGen.tail'_iff.mp
      (hd : Relation.TransGen (RS.ParOf R t) i a0)
    exact absurd hya (h1 hm y)
  · have := h2 hm; omega
  · rcases hx with e | hx
    · rw [e] at he
      obtain ⟨s0, hss0, hs0⟩ := Relation.TransGen.tail'_iff.mp
        (he : Relation.TransGen (RS.SibStep R t) s a0)
      refine Or.inr (Or.inr (Or.inl ⟨by omega, s0, s, ⟨hs0.1, ?_⟩, hs0.2.2.2, RR.rtg hss0, hu⟩))
      rw [hs0.2.2.1]; exact hp.2
    · obtain ⟨q, hq, hqx⟩ := Relation.TransGen.head'_iff.mp
        (hx : Relation.TransGen (RS.ParOf R t) a0 x)
      rw [RR.parUniq hq hp] at hqx
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨x, s, ?_, he, hu⟩)))
      rcases RR.rtg hqx with e | e
      · exact Or.inl e.symm
      · exact Or.inr e
  · obtain ⟨q, hq, hqi⟩ := Relation.TransGen.head'_iff.mp
      (hd : Relation.TransGen (RS.ParOf R t) a0 i)
    rw [RR.parUniq hq hp] at hqi
    rcases RR.rtg hqi with e | e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))

/-! ## Unsettled agents stay in DFS mode and are designated (helpers-only invariant) -/

/-- **The unsettled-agent invariant**: an unsettled agent (role `2`) is in DFS mode, and every
forward record towards Retrace (`FR.B`) designates it.  Consequently a member in Retrace mode is a
helper (role `3`), `RR.helper`. -/
def RR.HR {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (s : ℕ) : Prop :=
  ∀ x, (R.lt s x).mem.data.val = 2 → (decode (R.lt s x).reg).mode = 0 ∧
    ∀ j, IsMember R s j → FR.B R s j → (decode (R.lt s j).reg).dnew = R.lab x + 1

/-- A member in Retrace mode is a helper. -/
theorem RR.helper {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {s : ℕ}
    (hr : RR.HR R s) {i : Fin k} (hi : IsMember R s i) (hm : (decode (R.lt s i).reg).mode ≠ 0) :
    (R.lt s i).mem.data.val = 3 := by
  rcases hi with e | e
  · exact absurd (hr i e).1 hm
  · exact e

/-- An unsettled agent was unsettled one round earlier. -/
theorem RR.r2back {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {s : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R s home disc) (x : Fin k)
    (hx : (R.lt (s + 1) x).mem.data.val = 2) : (R.lt s x).mem.data.val = 2 := by
  rcases FR.role h x with hx1 | hxs
  · obtain ⟨-, hr⟩ := TC.gc_srun R h x hx1
    rcases hr with hr1 | ⟨hr3, -⟩ <;> omega
  · rcases TC.gc_run R h x hxs with ⟨hro, -⟩ | ⟨-, -, -, -, hex⟩ | ⟨-, -, hro, -⟩ |
      ⟨-, -, hro, -⟩
    · omega
    · rcases hex with ⟨-, hro, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, hro, -⟩ <;> omega
    · omega
    · omega

/-- At the end of the start phase every member is in stage `0`, mode `0`. -/
theorem RR.hr_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t1 : ℕ}
    (hinit : InitState R t1) : RR.HR R t1 := by
  have hm : ∀ j, IsMember R t1 j → (decode (R.lt t1 j).reg).mode = 0 ∧
      (decode (R.lt t1 j).reg).stage = 0 := by
    intro j hj
    rcases TC.init_cases R hinit j with ⟨-, e, -⟩ | ⟨-, -, e⟩
    · rcases hj with e' | e' <;> omega
    · rw [e]; exact ⟨rfl, rfl⟩
  intro x hx2
  refine ⟨(hm x (Or.inl hx2)).1, fun j hj hB => ?_⟩
  exfalso
  have := hB.2.1
  have := (hm j hj).2
  omega

open Classical in
/-- **One round of the unsettled-agent invariant** (needs only the certificate at `s` and `s + 1`).
A fresh forward record towards Retrace either copies a kept stage-`DEC` record (`FR.keep4`,
`sync`), or is decided at a node holding every member (`group`), so it designates every unsettled
agent (`RR.dd_rec`). -/
theorem RR.hr_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {s : ℕ}
    {home home' : Fin k → Fin n} {disc disc' : Fin k → ℕ} (h : TC.Cert R s home disc)
    (h' : TC.Cert R (s + 1) home' disc') (hr : RR.HR R s) : RR.HR R (s + 1) := by
  intro x hx2
  have hx0 := RR.r2back h x hx2
  obtain ⟨hxm0, hxB⟩ := hr x hx0
  have hxs : IsMember R s x := Or.inl hx0
  refine ⟨?_, fun j hj hjB => ?_⟩
  · rcases TC.gc_run R h x hxs with ⟨-, -, hmo, -⟩ | ⟨hx4, -, -, -, hex⟩ |
      ⟨-, -, -, -, -, -, hmo, -⟩ | ⟨-, hm, -⟩
    · rw [hmo]; exact hxm0
    · rcases hex with ⟨-, -, -, -, -, hmo, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, hdn, -, -, -, -, hmo, -⟩
      · rw [hmo]; exact hxm0
      · omega
      · rw [hmo]
        by_contra hc
        exact hdn (hxB x hxs ⟨hxm0, hx4, hc⟩)
    · rw [hmo]; exact hxm0
    · exact absurd hxm0 hm
  obtain ⟨hj0', hj4', hjd'⟩ := hjB
  rcases FR.role h j with hj1s | hjs
  · obtain ⟨-, hr'⟩ := TC.gc_srun R h j hj1s
    rcases hr' with hr1 | ⟨-, -, -, -, -, g, hg, -, hg0, -, hg4, -⟩
    · rcases hj with e | e <;> omega
    · have hna : (decode (R.lt s g).reg).dkind ≠ 6 → ¬ TC.Acked R s g := by
        intro hk6 hA
        have hk := (h.deck g hg hg4).1 hg0
        exact TC.gc_novac h g ⟨hg, hg4, hg0, by omega⟩ hA j hj1s hj
      obtain ⟨hg1, -, hg4', hgr⟩ := FR.keep4 h g hg hg4 hg0 hna
      have e := h'.sync.1 j g hj hj4' hg1 hg4'
      rw [hgr] at e
      obtain ⟨-, en, ed⟩ := FR.dr e
      rw [en]
      exact hxB g hg ⟨hg0, hg4, by rw [← ed]; exact hjd'⟩
  rcases TC.gc_run R h j hjs with ⟨-, -, hmo, -, -, hs4, hrec, -⟩ | ⟨-, -, -, -, hex⟩ |
    ⟨hj3, hj0, -, -, -, -, -, -, -, a, -, -, -, hcnt, hrec⟩ | ⟨-, hm, -, -, -, -, hmo, -⟩
  · have h4 := hs4.mp hj4'
    obtain ⟨-, en, ed⟩ := FR.dr (hrec h4)
    rw [en]
    exact hxB j hjs ⟨by rw [← hmo]; exact hj0', h4, by rw [← ed]; exact hjd'⟩
  · exfalso
    rcases hex with ⟨-, -, -, h0, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h0, -⟩
    · omega
    · rcases hj with e | e <;> omega
    · omega
  · obtain ⟨hall, hnA⟩ := TC.st_fresh0 R h j hjs hj0 hj3 hj4'
    by_cases hex4 : ∃ b, IsMember R s b ∧ (decode (R.lt s b).reg).stage = 4
    · obtain ⟨b, hb, hb4⟩ := hex4
      obtain ⟨hb1, -, hb4', hbr⟩ :=
        FR.keep4 h b hb hb4 (hall b hb).2.1 (fun _ => hnA b hb hb4)
      have e := h'.sync.1 j b hj hj4' hb1 hb4'
      rw [hbr] at e
      obtain ⟨-, en, ed⟩ := FR.dr e
      rw [en]
      exact hxB b hb ⟨(hall b hb).2.1, hb4, by rw [← ed]; exact hjd'⟩
    · have hno4 : ∀ b, IsMember R s b → (decode (R.lt s b).reg).stage ≠ 4 :=
        fun b hb hb4 => hex4 ⟨b, hb, hb4⟩
      have hk2 : (decode (R.lt (s + 1) j).reg).dkind = 2 := by
        by_contra hc; exact hjd' ((h'.shape.2.2.2.2.1 j hj hj4' hj0').2.2 hc)
      have hpx : R.pos s x = R.pos s j := by
        have hsub : (Finset.univ.filter (fun z => R.pos s z = R.pos s j ∧ IsMember R s z ∧
            ((decode (R.lt s z).reg).stage = 3 ∨ (decode (R.lt s z).reg).stage = 4))) ⊆
            Finset.univ.filter (fun z => IsMember R s z) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact hz.2.1
        have hc2 := h.group.2.2.2 hno4 j hjs
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hyin : x ∈ Finset.univ.filter (fun z => IsMember R s z) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hxs
        rw [← heq] at hyin
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyin
        exact hyin.1
      have hn := RR.dd_rec (by omega) hrec hk2 hjd' (viewOf (R.lt s x))
        (FR.ms_mem R s hxs hpx) (hx0 : (viewOf (R.lt s x)).role = 2)
      rw [hn, FR.labOf]
      have := R.hlabk x
      omega
  · exact absurd hj0' (by rw [hmo]; exact hm)

/-- **The unsettled-agent invariant on every round** after the start phase (along `TC.co_run`). -/
theorem RR.hr_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → RR.HR R t := by
  classical
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 :=
    ⟨t0, fun i => by rcases TC.init_cases R hinit i with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega⟩
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit1 : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have ht1 : Nat.find hex ≤ t0 := Nat.find_min' hex
    (fun i => by rcases TC.init_cases R hinit i with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega)
  generalize Nat.find hex = t1 at hpre hinit1 ht1
  have key : ∀ m, RR.HR R (t1 + m) := by
    intro m
    induction m with
    | zero => exact RR.hr_init R hinit1
    | succ m ih =>
      exact RR.hr_succ R (TC.co_run R hroot hpre hinit1 m).1
        (TC.co_run R hroot hpre hinit1 (m + 1)).1 ih
  intro t ht
  have := key (t - t1)
  rwa [Nat.add_sub_cancel' (le_trans ht1 ht)] at this

/-! ## The remaining set at the first Retrace entry -/

/-- **The sibling chain** (from the child order of #3703): an owner `c` and a tree agent `x` with the
same parent and `disc c ≤ disc x ≤ N` are equal, or `c` is an earlier sibling of `x` along the `sib`
records. Strong induction on the stamp bound `N` (ChildOrd clauses 1, 4, 5). -/
theorem mr_earlier {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {disc : Fin k → ℕ} (hco : TC.ChildOrd R t disc) (c : Fin k) (hc : TC.Own R t c) :
    ∀ N : ℕ, ∀ x, disc x ≤ N → TC.TreeAg R t x → 0 < (decode (R.lt t x).reg).par →
      (decode (R.lt t c).reg).par = (decode (R.lt t x).reg).par → disc c ≤ disc x →
      x = c ∨ RS.Earlier R t c x := by
  intro N
  induction N with
  | zero =>
    intro x hxN hx _ _ hle
    left
    exact hco.1 x c hx (TC.co_ownTree hc) (by omega)
  | succ N ih =>
    intro x hxN hx hpx hpar hle
    by_cases hxc : x = c
    · exact Or.inl hxc
    have hlt : disc c < disc x := by
      rcases Nat.lt_or_ge (disc c) (disc x) with h1 | h1
      · exact h1
      · exact absurd (hco.1 x c hx (TC.co_ownTree hc) (by omega)) hxc
    by_cases hs : (decode (R.lt t x).reg).sib = 0
    · have := hco.2.2.2.1 x hx hpx hs c hc hpar
      omega
    · obtain ⟨d, hd, hdpar, hdpat, hdlt, hdmax⟩ :=
        hco.2.2.2.2.1 x hx hpx (Nat.pos_of_ne_zero hs)
      have hcd : disc c ≤ disc d := hdmax c hc hpar hlt
      have hstep : RS.SibStep R t d x := by
        unfold RS.SibStep
        exact ⟨hd, hpx, hdpar, hdpat⟩
      have hpd : (decode (R.lt t c).reg).par = (decode (R.lt t d).reg).par := by
        rw [hdpar]; exact hpar
      rcases ih d (by omega) (TC.co_ownTree hd) (by omega) hpd hcd with e | e
      · subst e
        right
        unfold RS.Earlier
        exact Relation.TransGen.single hstep
      · right
        unfold RS.Earlier at e ⊢
        exact Relation.TransGen.tail e hstep

/-- **One root**: two tree agents without a parent record are equal. -/
def RR.RootU {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ c c', TC.TreeAg R t c → TC.TreeAg R t c' → (decode (R.lt t c).reg).par = 0 →
    (decode (R.lt t c').reg).par = 0 → c = c'

theorem RR.rootU_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t1 : ℕ}
    (hinit : InitState R t1) : RR.RootU R t1 := by
  have hc := TC.init_cases R hinit
  have hst : ∀ i, (decode (R.lt t1 i).reg).stage = 0 := by
    intro i
    rcases hc i with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]
  have lab0 : ∀ c, TC.TreeAg R t1 c → R.lab c = 0 := by
    intro c hc'
    rcases hc' with h1 | h3 | hD
    · rcases hc c with ⟨e, -⟩ | ⟨-, e, -⟩
      · exact e
      · omega
    · rcases hc c with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega
    · have := hD.2.1
      have := hst c
      omega
  intro c c' h1 h2 _ _
  exact R.hlab ((lab0 c h1).trans (lab0 c' h2).symm)

theorem RR.rootU_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hr : RR.RootU R t) : RR.RootU R (t + 1) := by
  have key : ∀ x, TC.TreeAg R (t + 1) x → (decode (R.lt (t + 1) x).reg).par = 0 →
      TC.TreeAg R t x ∧ (decode (R.lt t x).reg).par = 0 := by
    intro x hx hx0
    by_cases hxt : TC.TreeAg R t x
    · exact ⟨hxt, by rw [← (TC.tree_keep R hroot hinit ht h x hxt).2.2.1]; exact hx0⟩
    · obtain ⟨-, -, o, -, -, -, hpo, -⟩ := TC.tree_fresh R hroot hinit ht h x hx hxt
      omega
  intro c c' hc hc' h0 h0'
  exact hr c c' (key c hc h0).1 (key c' hc' h0').1 (key c hc h0).2 (key c' hc' h0').2

theorem RR.rootU_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t1 : ℕ} (hpre : ∀ s ≤ t1, Inv R s)
    (hinit : InitState R t1) (m : ℕ) : RR.RootU R (t1 + m) := by
  induction m with
  | zero => exact RR.rootU_init R hinit
  | succ m ih =>
    exact RR.rootU_succ R hroot hinit (Nat.le_add_right t1 m) (TC.co_run R hroot hpre hinit m).1 ih

theorem RR.rtgMono {α : Type*} {r p : α → α → Prop} (hrp : ∀ a b, r a b → p a b) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hrp _ _ hbc)

/-- Without designated forward members every tree agent is an owner. -/
theorem RR.ownOf {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    (hnd : ∀ c, ¬ TC.DesigF R t c) {c : Fin k} (hc : TC.TreeAg R t c) : TC.Own R t c := by
  rcases hc with e | e | hD
  · exact Or.inl e
  · exact Or.inr e
  · exact absurd hD (hnd c)

/-- A parent has a smaller stamp. -/
theorem RR.parDisc {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {c a : Fin k}
    (hca : RS.ParOf R t c a) : disc a < disc c := by
  obtain ⟨a', ha', hlt⟩ := h.disc.2 c (TC.co_ownTree hca.1) (by have := hca.2; omega)
  have : a' = a := R.hlab (by have := hca.2; omega)
  rw [← this]; exact hlt

theorem RR.rtgDisc {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {a b : Fin k}
    (hab : Relation.ReflTransGen (RS.ParOf R t) a b) : disc b ≤ disc a := by
  induction hab with
  | refl => exact le_rfl
  | tail _ hbc ih => have := RR.parDisc h hbc; omega

/-- Every owner has a root ancestor-or-self. -/
theorem RR.root {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    ∀ N, ∀ x, disc x < N → TC.Own R t x → ∃ r, Relation.ReflTransGen (RS.ParOf R t) x r ∧
      TC.Own R t r ∧ (decode (R.lt t r).reg).par = 0 := by
  intro N
  induction N with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ N ih =>
    intro x hx hox
    by_cases hp : (decode (R.lt t x).reg).par = 0
    · exact ⟨x, Relation.ReflTransGen.refl, hox, hp⟩
    · obtain ⟨a, ha, hlt⟩ := h.disc.2 x (TC.co_ownTree hox) (Nat.pos_of_ne_zero hp)
      have hoa := TC.co_parOwn R h x a (TC.co_ownTree hox) (by omega)
      obtain ⟨r, hr, hor, hr0⟩ := ih a (by omega) hoa
      have hxa : RS.ParOf R t x a := ⟨hox, by omega⟩
      exact ⟨r, Relation.ReflTransGen.head hxa hr, hor, hr0⟩

/-- **Lemma 8 at the entry, on the tree**: when the owner `M` has the largest stamp (and nobody is
designated forward), every owner is an ancestor-or-self of `M` or lies in the subtree of an earlier
sibling of an ancestor-or-self of `M` (DFS preorder, one root, child order). -/
theorem RR.anc_up {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hco : TC.ChildOrd R t disc) (hpo : DPO.PreOrd R t disc) (hru : RR.RootU R t)
    (hnd : ∀ c, ¬ TC.DesigF R t c) (M : Fin k) (hM : TC.Own R t M)
    (hMx : ∀ c, TC.TreeAg R t c → disc c ≤ disc M) (y : Fin k) (hy : TC.Own R t y) :
    Relation.ReflTransGen (RS.ParOf R t) M y ∨ RS.Up R t y M := by
  have hTop : ∀ m, DPO.Top R t disc m → m = M := fun m hm =>
    hco.1 m M hm.1 (TC.co_ownTree hM) (le_antisymm (hMx m hm.1) (hm.2 M (TC.co_ownTree hM)))
  have hspine : ∀ c, Relation.ReflTransGen (RS.ParOf R t) M c → DPO.Spine R t disc c := by
    intro c hc m hm
    rw [hTop m hm]
    exact RR.rtgMono (fun a b (hab : RS.ParOf R t a b) =>
      (⟨TC.co_ownTree hab.1, hab.2⟩ : DPO.Par R t a b)) hc
  have hunder : ∀ y c, DPO.Under R t y c → Relation.ReflTransGen (RS.ParOf R t) y c :=
    fun y c hu => RR.rtgMono (fun a b (hab : DPO.Par R t a b) =>
      (⟨RR.ownOf hnd hab.1, hab.2⟩ : RS.ParOf R t a b)) hu
  obtain ⟨r, hMr, hor, hr0⟩ := RR.root h (disc M + 1) M (by omega) hM
  suffices hall : ∀ N, ∀ y, disc y < N → TC.Own R t y →
      Relation.ReflTransGen (RS.ParOf R t) M y ∨ RS.Up R t y M from
    hall _ y (Nat.lt_succ_self _) hy
  intro N
  induction N with
  | zero => intro y hy; exact absurd hy (Nat.not_lt_zero _)
  | succ N ih =>
    intro y hyN hy
    by_cases hp : (decode (R.lt t y).reg).par = 0
    · left
      have := hru y r (TC.co_ownTree hy) (TC.co_ownTree hor) hp hr0
      rw [this]; exact hMr
    obtain ⟨p, hp1, hlt⟩ := h.disc.2 y (TC.co_ownTree hy) (Nat.pos_of_ne_zero hp)
    have hop := TC.co_parOwn R h y p (TC.co_ownTree hy) (by omega)
    have hyp : RS.ParOf R t y p := ⟨hy, by omega⟩
    rcases ih p (by omega) hop with ha | ⟨x, s, hx, hes, hus⟩
    · rcases RR.rtg ha with e | e
      · exfalso
        have := hMx y (TC.co_ownTree hy)
        rw [← e] at hlt
        omega
      obtain ⟨c', hMc, hcp⟩ := Relation.TransGen.tail'_iff.mp e
      by_cases hyc : y = c'
      · left; rw [hyc]; exact hMc
      rcases Nat.lt_or_ge (disc c') (disc y) with hlt2 | hge
      · exfalso
        have hu := hunder y c' (hpo c' y (TC.co_ownTree hcp.1) (hspine c' hMc)
          (TC.co_ownTree hy) hlt2)
        rcases RR.rtg hu with e2 | e2
        · exact hyc e2
        · obtain ⟨q, hq, hqc⟩ := Relation.TransGen.head'_iff.mp e2
          rw [RR.parUniq hq hyp] at hqc
          have h1 := RR.rtgDisc h hqc
          have h2 := RR.parDisc h hcp
          omega
      · rcases mr_earlier R hco y hy (disc c') c' le_rfl (TC.co_ownTree hcp.1)
          (by have := hcp.2; omega) (by rw [hyp.2, hcp.2]) hge with e3 | e3
        · exact absurd e3.symm hyc
        · right
          refine ⟨c', y, ?_, e3, Or.inl rfl⟩
          rcases RR.rtg hMc with e4 | e4
          · exact Or.inl e4.symm
          · exact Or.inr e4
    · right
      refine ⟨x, s, hx, hes, ?_⟩
      rcases hus with e | e
      · right; rw [← e]; exact Relation.TransGen.single hyp
      · right; exact Relation.TransGen.head hyp e

/-! ## The remaining set through the Retrace phase -/

/-- Two tree children of `a` at the same port are equal (homes). -/
theorem RR.childEq {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {s c a : Fin k}
    (hs : RS.ParOf R t s a) (hcT : TC.TreeAg R t c)
    (hcpar : (decode (R.lt t c).reg).par = R.lab a + 1)
    (hpe : (decode (R.lt t s).reg).pAt = (decode (R.lt t c).reg).pAt) : s = c := by
  obtain ⟨a1, hl1, -, hh1, -⟩ := h.tree.2.2.1 s (TC.co_ownTree hs.1) (by have := hs.2; omega)
  obtain ⟨a2, hl2, -, hh2, -⟩ := h.tree.2.2.1 c hcT (by omega)
  have e1 : a1 = a := R.hlab (by have := hs.2; omega)
  have e2 : a2 = a := R.hlab (by omega)
  exact h.homes.1 s c (TC.co_ownTree hs.1) hcT (by rw [hh1, hh2, e1, e2, hpe])

/-- **The Retrace position invariant** (Lemma 8 along the phase), on the ghost homes `home`: a
member in stage `0` lies in the remaining set of the tree agent whose home is its node; a member
holding a move record (kind `4`/`5`) of which it is not the designee lies in the remaining set of
the tree agent at the target, with the recorded mode and sibling pointer. -/
def RR.S {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (x : ℕ)
    (home : Fin k → Fin n) : Prop :=
  (∀ i a, IsMember R x i → (decode (R.lt x i).reg).stage = 0 → TC.TreeAg R x a →
    home a = R.pos x i →
    RS.Rem R x a (decode (R.lt x i).reg).mode (decode (R.lt x i).reg).carry i) ∧
  (∀ i a, IsMember R x i → (decode (R.lt x i).reg).stage = 4 →
    ((decode (R.lt x i).reg).dkind = 4 ∨ (decode (R.lt x i).reg).dkind = 5) →
    (decode (R.lt x i).reg).dnew ≠ R.lab i + 1 → TC.TreeAg R x a →
    home a = TC.mvP R.G (R.pos x i) (decode (R.lt x i).reg).dport →
    RS.Rem R x a (decode (R.lt x i).reg).dmode (decode (R.lt x i).reg).dcarry i)

/-- **One round of the Retrace position invariant** while every member is in Retrace mode. -/
theorem RR.s_succ {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {x : ℕ}
    {home home' : Fin k → Fin n} {disc disc' : Fin k → ℕ} (h : TC.Cert R x home disc)
    (h' : TC.Cert R (x + 1) home' disc') (hco : TC.ChildOrd R x disc) (hhr : RR.HR R x)
    (hall : ∀ j, IsMember R x j → (decode (R.lt x j).reg).mode ≠ 0)
    (hH : ∀ c, TC.TreeAg R x c → home' c = home c) (hS : RR.S R x home) :
    RR.S R (x + 1) home' := by
  have hstep := FZ.agent_step R h hall
  have hcong : ∀ (a : Fin k) (m cy : ℕ) (j : Fin k), RS.Rem R x a m cy j →
      RS.Rem R (x + 1) a m cy j :=
    fun a m cy j hr => RR.rem_congr (fun c => (hstep c).2.1) (fun c => (hstep c).1) hr
  have hnd : ∀ c, ¬ TC.DesigF R x c := fun c hc => by
    have := (h.deck c hc.1 hc.2.1).2.1 (hall c hc.1)
    have := hc.2.2.1
    omega
  have hnd' : ∀ c, ¬ TC.DesigF R (x + 1) c := fun c hc => by
    have := (h'.deck c hc.1 hc.2.1).2.1 ((hstep c).2.2.2 hc.1).2
    have := hc.2.2.1
    omega
  have hTb : ∀ a, TC.TreeAg R (x + 1) a → TC.TreeAg R x a := by
    intro a ha
    have e := (hstep a).2.1
    rcases ha with e1 | e3 | hD
    · rcases e.mp (Or.inl e1) with e' | e'
      · exact Or.inl e'
      · exact Or.inr (Or.inl e')
    · rcases e.mp (Or.inr e3) with e' | e'
      · exact Or.inl e'
      · exact Or.inr (Or.inl e')
    · exact absurd hD (hnd' a)
  have hB : ∀ (c : Fin k) (y : ℕ), y ∈ (decode (R.lt x c).reg).toList → y ≤ k + D + 8 :=
    fun c => TC.rj_bd h c
  refine ⟨fun i a hi h0 ha hha => ?_, fun i a hi h4 hk hdn ha hha => ?_⟩
  · obtain ⟨hix, -⟩ := (hstep i).2.2.2 hi
    have hm := hall i hix
    have hT := hTb a ha
    rw [hH a hT] at hha
    rcases TC.gc_run R h i hix with ⟨-, -, hmo, -, hca, hs4, -, hpos, -, -⟩ |
      ⟨h4x, hk6, -, -, hex⟩ | ⟨-, hm0, -⟩ | ⟨-, -, -, -, hst4, -⟩
    · have hpe : R.pos (x + 1) i = R.pos x i := hpos.resolve_right (fun hc => hm hc.1)
      have hs0 : (decode (R.lt x i).reg).stage = 0 := by
        rcases h.shape.2.2.2.2.2.1 i hix hm with e | e
        · exact e
        · have := hs4.mpr e; omega
      rw [hmo, hca]
      exact hcong _ _ _ _ (hS.1 i a hix hs0 hT (by rw [hha, hpe]))
    · rcases hex with ⟨hk1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, hdn, -, hpos, -, -, hmo, -, hca⟩
      · exfalso; have := (h.deck i hix h4x).2.1 hm; omega
      · exfalso; rcases hi with e | e <;> omega
      · have hk : (decode (R.lt x i).reg).dkind = 4 ∨ (decode (R.lt x i).reg).dkind = 5 := by
          have := (h.deck i hix h4x).2.1 hm
          omega
        rw [hmo, hca]
        exact hcong _ _ _ _ (hS.2 i a hix h4x hk hdn hT (by rw [hha, hpos]))
    · exact absurd hm0 hm
    · omega
  obtain ⟨hix, -⟩ := (hstep i).2.2.2 hi
  have hm := hall i hix
  have hT := hTb a ha
  rw [hH a hT] at hha
  rcases TC.gc_run R h i hix with ⟨-, -, -, -, -, hs4, hrec, hpos, -, -⟩ | ⟨-, -, -, -, hex⟩ |
    ⟨-, hm0, -⟩ | ⟨hS0, -, -, hpe, -, -, -, -, -, o, hpo, ho1, -, hrec⟩
  · have h4x := hs4.mp h4
    obtain ⟨ek, ep, en, em, ec⟩ := RR.recEq2 (hrec h4x)
    have hpe : R.pos (x + 1) i = R.pos x i := hpos.resolve_right (fun hc => hm hc.1)
    rw [em, ec]
    exact hcong _ _ _ _ (hS.2 i a hix h4x (by rw [← ek]; exact hk) (by rw [← en]; exact hdn) hT
      (by rw [hha, hpe, ep]))
  · exfalso
    rcases hex with ⟨-, -, -, h0, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h0, -⟩
    · omega
    · rcases hi with e | e <;> omega
    · omega
  · exact absurd hm0 hm
  -- a fresh Retrace decision at the node of the settled agent `o`
  have hTo : TC.TreeAg R x o := Or.inl ho1
  have hho : home o = R.pos x i := by rw [← h.tree.1 o ho1, hpo]
  have hrem := hS.1 i o hix hS0 hTo hho
  have hi3 : (R.lt x i).mem.data.val = 3 := RR.helper hhr hix hm
  have hiv : viewOf (R.lt x i) ∈ TC.msAt R x i := FR.ms_mem R x hix rfl
  have hlk := R.hlabk i
  have hdr := TC.rj_dret (viewOf (R.lt x o)) (TC.msAt R x i) (decode (R.lt x i).reg).mode
    (decode (R.lt x i).reg).carry (decode (R.lt x i).reg).gsz
  have h5w := RR.dret5 (viewOf (R.lt x o)) (TC.msAt R x i) (decode (R.lt x i).reg).mode
    (decode (R.lt x i).reg).carry (decode (R.lt x i).reg).gsz
  generalize decideRet (viewOf (R.lt x o)) (TC.msAt R x i) (decode (R.lt x i).reg).mode
    (decode (R.lt x i).reg).carry (decode (R.lt x i).reg).gsz = d at hrec hdr h5w
  obtain ⟨ek, ep, en, em, ec⟩ := RR.recEq hrec
  obtain ⟨hk456, hk4, hk5⟩ := hdr
  have hmle := (h.shape.2.2.2.2.2.2.2 i hix).1
  rcases hk456 with hd4 | hd5 | hd6
  · -- kind `4`: down to the child at port `want - 1`
    obtain ⟨hport, hmode', hnew⟩ := hk4 hd4
    have hdm : (decode (R.lt (x + 1) i).reg).dmode = 1 := by rw [em, hmode']; omega
    rw [hdm]
    obtain ⟨c, hcT, hcpar, hcpAt, h1, h2⟩ : ∃ c, TC.TreeAg R x c ∧
        (decode (R.lt x c).reg).par = R.lab o + 1 ∧
        (decode (R.lt x c).reg).pAt = d.port ∧
        ((decode (R.lt x i).reg).mode = 1 → ∀ y, RS.ParOf R x y o → y = c ∨ RS.Earlier R x y c) ∧
        ((decode (R.lt x i).reg).mode ≠ 1 → ∀ s, RS.ParOf R x s o →
          (decode (R.lt x s).reg).pAt + 1 = (decode (R.lt x i).reg).carry → s = c) := by
      by_cases hm1 : (decode (R.lt x i).reg).mode = 1
      · rw [ite_eq_left (by simp [hm1])] at hport
        have hport' : d.port + 1 = (decode (R.lt x o).reg).last := hport
        obtain ⟨c, hcT, hcpar, hcpAt, hcmax⟩ := hco.2.2.1 o (Or.inl ho1) (by omega)
        refine ⟨c, hcT, hcpar, by omega, fun _ y hy => ?_, fun hc => absurd hm1 hc⟩
        rcases mr_earlier R hco y hy.1 (disc c) c le_rfl hcT (by omega)
          (by rw [hy.2, hcpar]) (hcmax y hy.1 hy.2) with e | e
        · exact Or.inl e.symm
        · exact Or.inr e
      · rw [ite_eq_right (by simp [hm1])] at hport
        have hm2 : (decode (R.lt x i).reg).mode = 2 := by omega
        obtain ⟨a2, ha2T, hha2, -, hcar⟩ := h.mode.2.2.2.1 i hix hm hS0
        have ha2 : a2 = o := h.homes.1 a2 o ha2T hTo (by rw [hha2, hho])
        rw [ha2] at hcar
        obtain ⟨c, hcT, hcpar, hcpAt⟩ := hcar hm2 (by omega)
        refine ⟨c, hcT, hcpar, by omega, fun hc => absurd hc hm1, fun _ s hs hsp => ?_⟩
        exact RR.childEq h hs hcT hcpar (by omega)
    have hpd : (decode (R.lt (x + 1) i).reg).dport = d.port := by
      have := hB c (decode (R.lt x c).reg).pAt (by simp [Reg.toList])
      rw [ep]; omega
    have hhc : home c = TC.mvP R.G (home o) (decode (R.lt x c).reg).pAt := by
      obtain ⟨a1, hl1, -, hh1, -⟩ := h.tree.2.2.1 c hcT (by omega)
      rw [hh1, R.hlab (show R.lab a1 = R.lab o by omega)]
    have hac : a = c := h.homes.1 a c hT hcT (by rw [hha, hhc, hho, hpe, hpd, hcpAt])
    rw [hac]
    rcases RR.down (decode (R.lt (x + 1) i).reg).dcarry hrem ⟨RR.ownOf hnd hcT, hcpar⟩ h1 h2 with
      e | hr
    · exfalso
      rw [← e] at hcpar hcpAt
      obtain ⟨v, hv, hv3, hvpar, hvpAt, hvn⟩ := hnew ⟨viewOf (R.lt x i), hiv, hi3,
        by rw [FR.labOf]; exact hcpar, hcpAt⟩
      obtain ⟨z, -, rfl⟩ := FR.ms_inv R x i v hv
      have hzpar : (decode (R.lt x z).reg).par = R.lab o + 1 := by
        rw [← FR.labOf R x o]; exact hvpar
      have hzp : (decode (R.lt x z).reg).pAt = d.port := hvpAt
      have hzi : z = i := TC.rj_help_uniq h hv3 hi3 (by omega) (by omega) (by omega)
      rw [hzi, FR.labOf] at hvn
      omega
    · exact hcong _ _ _ _ hr
  · -- kind `5`: up to the parent, nothing requested below
    obtain ⟨hpar0, hport, hmode', hcarry', hnew⟩ := hk5 hd5
    have hW := h5w hd5
    have hpar0' : 0 < (decode (R.lt x o).reg).par := hpar0
    obtain ⟨p, hlp, hpown, -, hhp⟩ := h.tree.2.2.1 o hTo hpar0'
    have hop : RS.ParOf R x o p := ⟨Or.inl ho1, by omega⟩
    have hpd : (decode (R.lt (x + 1) i).reg).dport = (decode (R.lt x o).reg).pPort := by
      have e : d.port = (decode (R.lt x o).reg).pPort := hport
      have := hB o (decode (R.lt x o).reg).pPort (by simp [Reg.toList])
      rw [ep]; omega
    have hap : a = p := h.homes.1 a p hT (TC.co_ownTree hpown) (by rw [hha, hhp, hho, hpe, hpd])
    rw [hap]
    have hdm : (decode (R.lt (x + 1) i).reg).dmode = 2 := by rw [em, hmode']; omega
    have hdc : (decode (R.lt (x + 1) i).reg).dcarry = (decode (R.lt x o).reg).sib := by
      have e : d.carry' = (decode (R.lt x o).reg).sib := hcarry'
      have := hB o (decode (R.lt x o).reg).sib (by simp [Reg.toList])
      rw [ec]; omega
    rw [hdm, hdc]
    have h1 : (decode (R.lt x i).reg).mode = 1 → ∀ y, ¬ RS.ParOf R x y o := by
      intro hm1 y hy
      rw [ite_eq_left (by simp [hm1])] at hW
      exact hco.2.1 o y (Or.inl ho1) hW hy.1 hy.2
    have h2 : (decode (R.lt x i).reg).mode ≠ 1 → (decode (R.lt x i).reg).carry = 0 := by
      intro hm1
      rw [ite_eq_right (by simp [hm1])] at hW
      exact hW
    rcases RR.up hrem hop h1 h2 with e | hr
    · exfalso
      have hvn := hnew ⟨viewOf (R.lt x i), hiv, hi3, by rw [FR.labOf, e]; exact hlp⟩
      have hvn' : d.new = (decode (R.lt x o).reg).par := hvn
      have hlip : R.lab i = R.lab p := by rw [e]
      omega
    · exact hcong _ _ _ _ hr
  · exfalso
    omega

open Classical in
/-- **`RS.RetRem` from the first Retrace entry on** (Lemma 8): at the entry `u0 + 1` every member
is a helper in mode `1` at the settled agent `M` of largest stamp (`TC.first_ret_J`), and every helper
is an ancestor of `M` or under an earlier sibling of an ancestor of `M` (`RR.anc_up`); the position
invariant `RR.S` then holds on every later round (`RR.s_succ`, records frozen by `RT.freeze`). -/
theorem RR.retRem_after {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {u0 : ℕ}
    (hu0 : t0 ≤ u0)
    (hE0 : ¬ Barrier R u0 ∧ Barrier R (u0 + 1) ∧
      ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode ≠ 0)
    (hfirst : ∀ w, t0 ≤ w → w < u0 → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
      ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0)) :
    ∀ x, u0 + 1 ≤ x → RS.RetRem R x := by
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 :=
    ⟨t0, fun i => by rcases TC.init_cases R hinit i with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega⟩
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit1 : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have ht1 : Nat.find hex ≤ t0 := Nat.find_min' hex
    (fun i => by rcases TC.init_cases R hinit i with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega)
  generalize Nat.find hex = t1 at hpre hinit1 ht1
  have hrun := TC.co_run R hroot hpre hinit1
  have hs : ∀ s, t1 ≤ s → TC.Cert R s (TC.coSeq R t1 (s - t1)).1 (TC.coSeq R t1 (s - t1)).2 ∧
      TC.ChildOrd R s (TC.coSeq R t1 (s - t1)).2 ∧ TC.DesR R s ∧ TC.CoTr R s := by
    intro s hs
    have := hrun (s - t1)
    rw [Nat.add_sub_cancel' hs] at this
    exact this
  have hHn : ∀ s, t1 ≤ s → (TC.coSeq R t1 (s + 1 - t1)).1 =
      TC.nextHome R (s + 1) (TC.coSeq R t1 (s - t1)).1 := by
    intro s hs
    rw [show s + 1 - t1 = (s - t1) + 1 by omega]
    show TC.nextHome R (t1 + (s - t1) + 1) _ = _
    rw [Nat.add_sub_cancel' hs]
  have hDn : ∀ s, t1 ≤ s → (TC.coSeq R t1 (s + 1 - t1)).2 =
      TC.nextDisc R s (TC.coSeq R t1 (s - t1)).2 := by
    intro s hs
    rw [show s + 1 - t1 = (s - t1) + 1 by omega]
    show TC.nextDisc R (t1 + (s - t1)) _ = _
    rw [Nat.add_sub_cancel' hs]
  have hmax : ∀ s, t1 ≤ s → ∀ c, TC.DesigF R s c → ∀ c', TC.TreeAg R s c' →
      (TC.coSeq R t1 (s - t1)).2 c' ≤ (TC.coSeq R t1 (s - t1)).2 c := by
    intro s hs1 c hc c' hc'
    obtain ⟨h, hco, -, -⟩ := hs s hs1
    have hm := (h.recd.1 c hc).1
    obtain ⟨a, ha, hao, -⟩ := h.tree.2.2.1 c (TC.co_desTree hc) (by omega)
    exact (hco.2.2.2.2.2 c a hc hao ha.symm).2 c' hc'
  have hJ := TC.first_ret_J R hroot hinit hu0 hE0 hfirst (fun s => (TC.coSeq R t1 (s - t1)).1)
    (fun s => (TC.coSeq R t1 (s - t1)).2) (fun s h1 _ => (hs s (by omega)).1)
    (fun s h1 _ => hmax s (by omega)) (fun s h1 _ => (hs s (by omega)).2.2.1)
    (fun s h1 _ => hHn s (by omega)) (fun s h1 _ => hDn s (by omega))
  obtain ⟨h, hco, -, -⟩ := hs (u0 + 1) (by omega)
  have hpo : DPO.PreOrd R (u0 + 1) (TC.coSeq R t1 (u0 + 1 - t1)).2 := by
    have := (DPO.run R hroot hpre hinit1 (u0 + 1 - t1)).1
    rw [Nat.add_sub_cancel' (show t1 ≤ u0 + 1 by omega)] at this
    exact this
  have hru : RR.RootU R (u0 + 1) := by
    have := RR.rootU_run R hroot hpre hinit1 (u0 + 1 - t1)
    rw [Nat.add_sub_cancel' (show t1 ≤ u0 + 1 by omega)] at this
    exact this
  have hnd : ∀ c, ¬ TC.DesigF R (u0 + 1) c := by
    intro c hc
    have := (hE0.2.1.2 c c hc.1 hc.1).2
    have := hc.2.1
    omega
  have hS : ∀ x, u0 + 1 ≤ x → RR.S R x (TC.coSeq R t1 (x - t1)).1 := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base =>
      refine ⟨fun i a hi _ ha hha => ?_, fun i a hi h4 => ?_⟩
      · obtain ⟨-, M, hM1, hpM, hMx⟩ := hJ i hi
        have haM : a = M := h.homes.1 a M ha (Or.inl hM1)
          (by rw [hha, ← h.tree.1 M hM1, hpM])
        rw [haM]
        have hi3 := RR.helper (RR.hr_run R hroot hinit (u0 + 1) (by omega)) hi (hE0.2.2 i hi)
        rcases RR.anc_up h hco hpo hru hnd M (Or.inl hM1) hMx i (Or.inr hi3) with ha' | hu
        · rcases RR.rtg ha' with e | e
          · exfalso; rw [e] at hM1; omega
          · exact Or.inr (Or.inr (Or.inr e))
        · exact Or.inr (Or.inr (Or.inl hu))
      · exfalso
        have := (hE0.2.1.2 i i hi hi).2
        omega
    | succ x hx ih =>
      have hc := hs x (by omega)
      have hc' := hs (x + 1) (by omega)
      refine RR.s_succ hc.1 hc'.1 hc.2.1 (RR.hr_run R hroot hinit x (by omega))
        (fun j hj => (RT.freeze R hroot hinit hu0 hE0 x hx j).2.2.2.2.2.2.2 hj)
        (fun c hcT => ?_) ih
      rw [hHn x (by omega)]
      exact (TC.tree_keep R hroot hinit1 (by omega) hc.1 c hcT).2.2.2.2.2.2.1
  intro x hx i o hi _ hst ho hpo'
  exact (hS x hx).1 i o hi hst (Or.inl ho) (by rw [← (hs x (by omega)).1.tree.1 o ho, hpo'])

open Classical in
/-- **No stop in Retrace** (Lemma 8, the statement of #3688 from the invariants): a Retrace-mode
member deciding in stage `0` at a full group never finds the settled agent at an exhausted root.
Before the first Retrace entry no Retrace-mode member reaches a full group (`FR.nodec`); from the
entry on, `RR.retRem_after` and `macroMove_ret_noStop_of`. -/
theorem RR.noStop {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {t : ℕ}
    (ht : t0 ≤ t) (hchain : RS.ChildChain R t) (i : Fin k) (hmem : IsMember R t i)
    (hst : (decode (R.lt t i).reg).stage = 0) (hmode : (decode (R.lt t i).reg).mode ≠ 0)
    (o : View) (hin : o ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i))
    (hrole : o.role = 1)
    (hcnt : (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [0, 4].contains v.r.stage)).length = (decode (R.lt t i).reg).gsz)
    (hwant : (if (decode (R.lt t i).reg).mode == 1 then o.r.last
      else (decode (R.lt t i).reg).carry) = 0) :
    o.r.par ≠ 0 := by
  by_cases hE : ∃ u, t0 ≤ u ∧ u + 1 ≤ t ∧ (¬ Barrier R u ∧ Barrier R (u + 1) ∧
      ∀ j, IsMember R (u + 1) j → (decode (R.lt (u + 1) j).reg).mode ≠ 0)
  · obtain ⟨hu0, hut, hE0⟩ := Nat.find_spec hE
    have hfirst : ∀ w, t0 ≤ w → w < Nat.find hE → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
        ∀ j, IsMember R (w + 1) j → (decode (R.lt (w + 1) j).reg).mode ≠ 0) :=
      fun w hw hlt hc => Nat.find_min hE hlt ⟨hw, by omega, hc⟩
    exact macroMove_ret_noStop_of R (RR.retRem_after R hroot hinit hu0 hE0 hfirst t hut) hchain
      i hmem hst hmode o hin hrole hwant
  · exfalso
    have hfirst : ∀ w, t0 ≤ w → w < t → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
        ∀ j, IsMember R (w + 1) j → (decode (R.lt (w + 1) j).reg).mode ≠ 0) :=
      fun w hw hlt hc => hE ⟨w, hw, by omega, hc⟩
    have hcf := FZ.cert_from R hroot hinit
    let H : ℕ → Fin k → Fin n := fun s =>
      if hs : t0 ≤ s then Classical.choose (hcf s hs) else fun _ => R.pos 0 i
    let Dc : ℕ → Fin k → ℕ := fun s =>
      if hs : t0 ≤ s then Classical.choose (Classical.choose_spec (hcf s hs)) else fun _ => 0
    have hC : ∀ s, t0 ≤ s → TC.Cert R s (H s) (Dc s) := by
      intro s hs
      simp only [H, Dc, dite_eq_left hs]
      exact Classical.choose_spec (Classical.choose_spec (hcf s hs))
    have hnb := FR.norb R hinit hfirst (fun s hs _ => hC s hs)
    have hnr : ∀ s, t0 ≤ s → s ≤ t → FR.NR R s := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => intro _; exact (FR.base R hinit).1
      | succ s hs ih =>
        intro hst'
        exact FR.noret_succ (hC s hs) (hC (s + 1) (by omega)) (ih (by omega))
          (hnb s hs (by omega))
    obtain ⟨a, -, hpa, ha1⟩ := rs_view R i hmem o hin hrole
    exact FR.nodec (hC t ht) (hnr t ht le_rfl) (hnb t ht le_rfl) i hmem hst hmode a hpa ha1
      ((TC.gc_cnt2 R t i 0 4 hmem (Or.inl hst)).symm.trans hcnt)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
