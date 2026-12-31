module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Walk
public import MobilityMatters.Graphs.BoundedPortEncoding
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The K24 program: the size of the registers (hub task 2006, contract item I1)

Every register of a run `KRun` with `k = n` holds `enc` of a record whose fields are bounded
(`Bnd`, `KRun.bnd`):

* the degree of the home, the survey port, the visit port and the port back are at most `n`
  (ports are taken below the degree of a node, `nb_back`, and a degree is at most `n`,
  `degree_le_card`); a candidate away on its survey has `pos < n` (`Bnd.pa`), so the survey
  counter stays at most `n` when it comes back;
* the `seen` mask has bits at most `n`;
* `hm`, `mx` and the table entries are `0` or (`1 +`) a label of an agent;
* the DFS record `dd` (`DB`): stack ports, the port back and the next port are at most `n + 1`, the
  visited bits are labels of agents, and the stack is no longer than the number of visited labels
  below `k + k²` (a popped port is a real port by `KRun.vports`, `Ident.lean`).

The round counter is at most `TE = TC + 12 + 9 Bd`: it grows by at most one a round
(`KRun.rd_le_t`) and is frozen from `TE` on, where every agent is the leader or a non-candidate
(`KRun.walk_elect`, `KRun.rd_frozen`).  With `IDDFSCode.size_lEnc_le` and
`IDDFSCode.size_stEnc_le`, `KRun.reg_le` bounds every register by
`16 · 64 (n + 2) (size (TE + n + (n + n²) + 2) + 1)` bits, and `KRun.TE_le` gives
`TE ≤ 1000 (n + 1)⁴`, so the size is `O(n log n)`.

| source | Lean name | status |
|---|---|---|
| bounded fields of a record, kept by the rule | `Bnd`, `DB`, `rule_db`, `rule_bnd` | PROVED |
| bounded fields in every round | `KRun.bnd` | PROVED |
| the round counter is at most `TE` | `KRun.rd_le_t`, `KRun.rd_le` | PROVED |
| register size (I1, [Kshemkalyani2024AgentLE] `O(n log n)` bits) | `KRun.reg_le`, `KRun.TE_le` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv mv nb_back)
open MobilityMatters.Survey.Dispersion.CoverDFS (be)
open MobilityMatters.Survey.Dispersion.IDDFSCode (lEnc bEnc stEnc)

variable {n D k : ℕ}

/-! ## Bounded records -/

/-- **Bounded DFS record**: ports at most `n` (the next port at most `n + 1`), visited bits in
`L`, a stack no longer than the number of visited labels below `M`. -/
structure DB (n M : ℕ) (L : ℕ → Prop) (d : IDDFS.St) : Prop where
  stk : ∀ p ∈ d.stk, p ≤ n
  rp : ∀ p, d.rp = some p → p ≤ n
  nx : d.nx ≤ n + 1
  vis : ∀ x, d.vis.testBit x = true → L x
  len : d.stk.length ≤ IDDFS.nBits M d.vis

/-- **Bounded record**: ports at most `n`, a surveying candidate away has `pos < n`, `seen` bits
at most `n`, `hm`, `mx` and table entries `0` or (`1 +`) a label in `L`, a table of length at
most `n`, a bounded DFS record. -/
structure Bnd (n M : ℕ) (L : ℕ → Prop) (s : St) : Prop where
  hdeg : s.hdeg ≤ n
  pos : s.pos ≤ n
  pa : s.away = true → s.sts = .survey → s.pos < n
  op : s.op ≤ n
  back : s.back ≤ n
  seen : ∀ x, s.seen.testBit x = true → x ≤ n
  hm : s.hm = 0 ∨ L (s.hm - 1)
  mx : s.mx = 0 ∨ L s.mx
  tabl : s.tab.length ≤ n
  tab : ∀ e ∈ s.tab, e = 0 ∨ L (e - 1)
  dd : DB n M L s.dd

section bounds

variable {M : ℕ} {L : ℕ → Prop}

theorem DB.empty : DB n M L ({} : IDDFS.St) :=
  ⟨fun p hp => by simp at hp, fun p hp => by simp at hp, by simp, fun x hx => by simp at hx,
    by simp⟩

theorem Bnd.empty : Bnd n M L ({} : St) :=
  ⟨by simp, by simp, fun e => by simp at e, by simp, by simp, fun x hx => by simp at hx,
    Or.inl rfl, Or.inl rfl, by simp, fun e he => by simp at he, DB.empty⟩

theorem Bnd.setSts {s : St} {c : Sts} (h : Bnd n M L s) (hc : c ≠ .survey) :
    Bnd n M L { s with sts := c } :=
  ⟨h.hdeg, h.pos, fun _ e => absurd e hc, h.op, h.back, h.seen, h.hm, h.mx, h.tabl, h.tab, h.dd⟩

theorem Bnd.setRd {s : St} (h : Bnd n M L s) (c : ℕ) : Bnd n M L { s with rd := c } :=
  ⟨h.hdeg, h.pos, h.pa, h.op, h.back, h.seen, h.hm, h.mx, h.tabl, h.tab, h.dd⟩

/-- The label `sLab` returns is the label of a co-located agent. -/
theorem sLab_lab {P : Multiset (ℕ × IDDFS.St)} {y : ℕ} (h : IDDFS.sLab P = some y) :
    ∃ a ∈ P, a.1 = y := by
  unfold IDDFS.sLab at h
  split at h
  · rename_i hex
    cases h
    exact ⟨_, (Classical.choose_spec hex).1, rfl⟩
  · cases h

/-- **One step of the ID-DFS rule keeps a DFS record bounded**, when the labels it reads are in
`L` and its ports are valid. -/
theorem rule_db (hL : ∀ x, L x → x < M) (G : PortGraph (Fin n) D) (hdg : ∀ u, G.degree u ≤ n)
    (v : Fin n) (x : ℕ) (d : IDDFS.St) (P : Multiset (ℕ × IDDFS.St)) (hP : ∀ a ∈ P, L a.1)
    (hv : VPorts G v d) (h : DB n M L d) :
    DB n M L (IDDFS.rule (G.degree v) (rv G v) (x, d) P).1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases hset : d.set
  case true =>
    rw [IDDFS.rule_settled (me := (x, d)) hset]
    exact ⟨h1, h2, h3, h4, h5⟩
  case false =>
  rcases hs : IDDFS.sLab P with _ | y
  · by_cases hc : ∀ a ∈ P, a.2.par = d.par → x < a.1
    · rw [IDDFS.rule_settle (me := (x, d)) hset hs hc]
      exact ⟨h1, h2, h3, h4, h5⟩
    · rw [IDDFS.rule_wait (me := (x, d)) hset hs hc]
      exact ⟨h1, h2, h3, h4, h5⟩
  · have hyL : L y := by
      obtain ⟨a, ha, rfl⟩ := sLab_lab hs
      exact hP a ha
    cases hm : d.md
    case true =>
      by_cases hn : d.nx < G.degree v
      · rw [IDDFS.rule_probe (me := (x, d)) hset hs hm hn]
        have hb := (nb_back G v hn).2
        have := hdg (nb G v d.nx)
        have := hdg v
        refine ⟨h1, ?_, ?_, h4, h5⟩
        · intro p hp
          simp only [Option.some.injEq] at hp
          subst hp
          omega
        · show d.nx + 1 ≤ n + 1
          omega
      · rcases hst : d.stk with _ | ⟨p, rest⟩
        · rw [IDDFS.rule_root (me := (x, d)) hset hs hm hn hst]
          exact ⟨h1, h2, h3, h4, h5⟩
        · rw [IDDFS.rule_pop (me := (x, d)) hset hs hm hn hst]
          have hc := (vports_md G v hm).1 hv
          rw [hst] at hc
          have hp : p < G.degree v := hc.1
          have hb := (nb_back G v hp).2
          have := hdg (nb G v p)
          refine ⟨fun q hq => h1 q (by rw [hst]; exact List.mem_cons_of_mem _ hq), h2, ?_, h4, ?_⟩
          · show rv G v p + 1 ≤ n + 1
            omega
          · have := h5
            rw [hst] at this
            show rest.length ≤ IDDFS.nBits M d.vis
            simp only [List.length_cons] at this
            omega
    case false =>
      cases hvb : d.vis.testBit y
      case true =>
        rcases hr : d.rp with _ | p
        · rw [IDDFS.rule_back_none (me := (x, d)) hset hs hm hvb hr]
          exact ⟨h1, h2, h3, h4, h5⟩
        · rw [IDDFS.rule_back (me := (x, d)) hset hs hm hvb hr]
          exact ⟨h1, h2, h3, h4, h5⟩
      case false =>
        rw [IDDFS.rule_new (me := (x, d)) hset hs hm hvb]
        have hyM := hL y hyL
        refine ⟨?_, h2, by simp [IDDFS.newRec], ?_, ?_⟩
        · intro q hq
          simp only [IDDFS.newRec] at hq
          cases hrp : d.rp with
          | none => simp only [hrp, IDDFS.push] at hq; exact h1 q hq
          | some p =>
            simp only [hrp, IDDFS.push, List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact h2 _ hrp
            · exact h1 q hq
        · intro z hz
          simp only [IDDFS.newRec, IDDFS.flip] at hz
          rw [IDDFS.testBit_or_pow] at hz
          rcases Bool.or_eq_true_iff.mp hz with hz | hz
          · exact h4 z hz
          · have : y = z := of_decide_eq_true hz
            subst this
            exact hyL
        · simp only [IDDFS.newRec, IDDFS.flip]
          rw [IDDFS.nBits_or hyM hvb]
          cases hrp : d.rp with
          | none => simp only [IDDFS.push]; omega
          | some p => simp only [IDDFS.push, List.length_cons]; omega

/-- The way home keeps a DFS record bounded. -/
theorem retPort_db {d d' : IDDFS.St} {p : ℕ} (h : DB n M L d)
    (hr : retPort d = some (d', p)) : DB n M L d' := by
  unfold retPort at hr
  split_ifs at hr with hm
  · rcases hs : d.stk with _ | ⟨q, rest⟩
    · rw [hs] at hr
      simp at hr
    · rw [hs] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      refine ⟨fun x hx => h.stk x (by rw [hs]; exact List.mem_cons_of_mem _ hx), h.rp, h.nx,
        h.vis, ?_⟩
      have := h.len
      rw [hs] at this
      simp only [List.length_cons] at this
      show rest.length ≤ IDDFS.nBits M d.vis
      omega
  · rcases hs : d.rp with _ | q
    · rw [hs] at hr
      simp at hr
    · rw [hs] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      exact ⟨h.stk, fun p hp => h.rp p (by rw [hs]; exact hp), h.nx, h.vis, h.len⟩

/-- The supremum of numbers that are `0` or in `L` is `0` or in `L`. -/
theorem sup_or (m : Multiset ℕ) (h : ∀ x ∈ m, x = 0 ∨ L x) : m.sup = 0 ∨ L m.sup := by
  induction m using Multiset.induction_on with
  | empty => exact Or.inl (by simp)
  | cons a m ih =>
    rw [Multiset.sup_cons]
    have ha := h a (by simp)
    have hm := ih (fun x hx => h x (by simp [hx]))
    rcases le_total a m.sup with hle | hle
    · rw [sup_eq_right.mpr hle]; exact hm
    · rw [sup_eq_left.mpr hle]; exact ha

theorem topMx_or {O : Multiset (ℕ × St)} (hO : ∀ a ∈ O, Bnd n M L a.2) :
    topMx O = 0 ∨ L (topMx O) := by
  unfold topMx
  apply sup_or
  intro x hx
  rw [Multiset.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact (hO a ha).mx

theorem getD_or {l : List ℕ} (h : ∀ e ∈ l, e = 0 ∨ L (e - 1)) (j : ℕ) :
    l.getD j 0 = 0 ∨ L (l.getD j 0 - 1) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hj : l[j]? with _ | e
  · exact Or.inl rfl
  · exact h e (List.mem_of_getElem? hj)

section obs

variable {O : Multiset (ℕ × St)} (hO : ∀ a ∈ O, L a.1 ∧ Bnd n M L a.2)
include hO

theorem ident_L {s : St} {y : ℕ} (h : Bnd n M L s) (hi : ident O s = some y) : L y := by
  rcases ident_cases hi with ⟨a, ha, -, rfl⟩ | e
  · exact (hO a ha).1
  · rcases h.hm with h0 | hl
    · omega
    · rw [← e] at hl
      simpa using hl

theorem hmOf_or (p : ℕ) : hmOf O p = 0 ∨ L (hmOf O p - 1) := by
  rcases hmOf_cases O p with h0 | ⟨a, ha, -, e⟩
  · exact Or.inl h0
  · rw [e]
    exact getD_or (hO a ha).2.tab p

theorem curHm_or {s : St} (h : Bnd n M L s) : curHm O s = 0 ∨ L (curHm O s - 1) := by
  rcases curHm_cases O s with h0 | e | ⟨a, ha, -, e⟩
  · exact Or.inl h0
  · rw [e]
    exact h.hm
  · rw [e]
    right
    simpa using (hO a ha).1

theorem resident_bnd {deg : ℕ} (hdn : deg ≤ n) {s : St} (h : Bnd n M L s) :
    Bnd n M L (resident deg O s) := by
  refine ⟨h.hdeg, h.pos, h.pa, h.op, h.back, h.seen, h.hm, ?_, ?_, ?_, h.dd⟩
  · show max s.mx (topMx O) = 0 ∨ L (max s.mx (topMx O))
    rcases le_total s.mx (topMx O) with hle | hle
    · rw [max_eq_right hle]
      exact topMx_or (fun a ha => (hO a ha).2)
    · rw [max_eq_left hle]
      exact h.mx
  · simp only [resident, List.length_map, List.length_range]
    exact hdn
  · intro e he
    simp only [resident, List.mem_map, List.mem_range] at he
    obtain ⟨j, -, rfl⟩ := he
    split_ifs with h0
    · unfold visLab
      by_cases hv : ∃ a ∈ O, isVis a = true ∧ a.2.back = j
      · rw [dite_eq_left hv]
        obtain ⟨hm, -, -⟩ := Classical.choose_spec hv
        right
        simpa using (hO _ hm).1
      · rw [dite_eq_right hv]
        exact Or.inl rfl
    · exact getD_or h.tab j

omit hO in
theorem atNbr_bnd {deg x : ℕ} {s : St} (h : Bnd n M L s) : Bnd n M L (atNbr deg x s O) := by
  unfold atNbr
  split_ifs with h1
  · exact h.setSts (by decide)
  · rcases ho : owner O with _ | ⟨y, o⟩
    · exact h
    · dsimp only
      split_ifs
      · refine ⟨h.hdeg, h.pos, h.pa, h.op, h.back, ?_, h.hm, h.mx, h.tabl, h.tab, h.dd⟩
        intro z hz
        change (s.seen ||| 2 ^ s.op).testBit z = true at hz
        rw [IDDFS.testBit_or_pow] at hz
        rcases Bool.or_eq_true_iff.mp hz with hz | hz
        · exact h.seen z hz
        · have : s.op = z := of_decide_eq_true hz
          rw [← this]
          exact h.op
      · exact h.setSts (by decide)
      · exact h

omit hO in
theorem candHome_bnd {deg x : ℕ} {s : St} (h : Bnd n M L s) :
    Bnd n M L (candHome deg x s O) := by
  unfold candHome
  split_ifs
  · exact h.setSts (by decide)
  · exact h

end obs

theorem comeBack_bnd {s t : St} (hs : Bnd n M L s) (ha : s.away = true) (ht : Bnd n M L t) :
    Bnd n M L (comeBack s t) := by
  refine ⟨ht.hdeg, ?_, fun e => by simp [comeBack] at e, ht.op, ht.back, ht.seen, ht.hm, ht.mx,
    ht.tabl, ht.tab, ht.dd⟩
  show (if s.sts = .survey then s.pos + 1 else s.pos) ≤ n
  split_ifs with h1
  · have := hs.pa ha h1
    omega
  · exact hs.pos

theorem startWalk_bnd {x : ℕ} (hx : L x) {s : St} (h : Bnd n M L s) :
    Bnd n M L (startWalk x s) := by
  refine ⟨h.hdeg, h.pos, fun _ e => by simp [startWalk] at e, h.op, h.back, h.seen,
    Or.inr (by simpa [startWalk] using hx), Or.inr hx, h.tabl, h.tab, ?_⟩
  refine ⟨fun p hp => by simp [startWalk] at hp, fun p hp => by simp [startWalk] at hp,
    by simp [startWalk], ?_, by simp [startWalk]⟩
  intro z hz
  have : z = x := by
    simp [startWalk, Nat.testBit_two_pow] at hz
    omega
  rw [this]
  exact hx

theorem loseStep_bnd {s : St} (h : Bnd n M L s) : Bnd n M L (loseStep s).1 := by
  unfold loseStep
  rcases hr : retPort s.dd with _ | ⟨d, p⟩
  · exact ⟨h.hdeg, h.pos, fun e => by simp at e, h.op, h.back, h.seen, Or.inl rfl, h.mx, h.tabl,
      h.tab, h.dd⟩
  · exact ⟨h.hdeg, h.pos, h.pa, h.op, h.back, h.seen, h.hm, h.mx, h.tabl, h.tab,
      retPort_db h.dd hr⟩

section stepb

variable (hL : ∀ x, L x → x < M) (G : PortGraph (Fin n) D) (hdg : ∀ u, G.degree u ≤ n)
  (v : Fin n) {x : ℕ} {O : Multiset (ℕ × St)} (hO : ∀ a ∈ O, L a.1 ∧ Bnd n M L a.2)
include hL hdg hO

theorem walkStep_bnd {s : St} (hv : VPorts G v s.dd) (h : Bnd n M L s) :
    Bnd n M L (walkStep (G.degree v) (rv G v) x s O).1 := by
  unfold walkStep
  split_ifs with h1 h2
  · apply loseStep_bnd
    exact ⟨h.hdeg, h.pos, fun _ e => by simp at e, h.op, h.back, h.seen, h.hm,
      topMx_or (fun a ha => (hO a ha).2), h.tabl, h.tab, h.dd⟩
  · exact ⟨h.hdeg, h.pos, fun e => by simp at e, h.op, h.back, h.seen, Or.inl rfl, h.mx, h.tabl,
      h.tab, h.dd⟩
  · rcases hi : ident O s with _ | y
    · exact h
    · have hy : L y := ident_L hO h hi
      have hd := rule_db hL G hdg v x s.dd {(y, ({ set := true } : IDDFS.St))}
        (by simpa using hy) hv h.dd
      dsimp only
      split
      · exact ⟨h.hdeg, h.pos, h.pa, h.op, h.back, h.seen, hmOf_or hO _, h.mx, h.tabl, h.tab, hd⟩
      · exact ⟨h.hdeg, h.pos, h.pa, h.op, h.back, h.seen, Or.inr (by simpa using hy), h.mx,
          h.tabl, h.tab, hd⟩

theorem dispStep_bnd (hn : 0 < n) {s : St} (hv : VPorts G v s.dd) (h : Bnd n M L s) :
    Bnd n M L (dispStep (G.degree v) (rv G v) x s O).1 := by
  have hP : ∀ a ∈ dispO O s, L a.1 := by
    intro a ha
    unfold dispO at ha
    rw [Multiset.mem_add] at ha
    rcases ha with ha | ha
    · rcases hi : ident O s with _ | y
      · rw [hi] at ha
        simp at ha
      · rw [hi] at ha
        simp at ha
        subst ha
        exact ident_L hO h hi
    · simp only [Multiset.mem_map, Multiset.mem_filter] at ha
      obtain ⟨b, ⟨hb, -⟩, rfl⟩ := ha
      exact (hO b hb).1
  have hd := rule_db hL G hdg v x s.dd (dispO O s) hP hv h.dd
  unfold dispStep
  dsimp only
  split_ifs with h1
  · exact ⟨hdg v, by simp, fun _ _ => by simpa using hn, h.op, h.back, h.seen, Or.inl rfl, h.mx,
      h.tabl, h.tab, DB.empty⟩
  · split
    · exact ⟨h.hdeg, h.pos, h.pa, h.op, h.back, h.seen, hmOf_or hO _, h.mx, h.tabl, h.tab, hd⟩
    · exact ⟨h.hdeg, h.pos, h.pa, h.op, h.back, h.seen, curHm_or hO h, h.mx, h.tabl, h.tab, hd⟩

omit hL in
theorem candStep_bnd (hx : L x) {s : St} (h : Bnd n M L s) :
    Bnd n M L (candStep (G.degree v) (rv G v) x s O).1 := by
  have hr := resident_bnd hO (hdg v) h
  unfold candStep
  by_cases ha : s.away = true
  · rw [ite_eq_left ha]
    by_cases h2 : s.rd % 3 = 2
    · rw [ite_eq_left h2]
      exact comeBack_bnd h ha (atNbr_bnd h)
    · rw [ite_eq_right h2]
      exact h
  · rw [ite_eq_right ha]
    dsimp only
    by_cases h0 : s.rd % 3 = 0
    · rw [ite_eq_left h0]
      by_cases hs : allSeen (G.degree v) (resident (G.degree v) O s).seen = true
      · rw [ite_eq_left hs]
        exact startWalk_bnd hx hr
      · rw [ite_eq_right hs]
        exact hr
    · rw [ite_eq_right h0]
      by_cases h1 : s.rd % 3 = 1
      · rw [ite_eq_left h1]
        by_cases hsv : s.sts = .survey
        · rw [ite_eq_left hsv]
          by_cases hp : (resident (G.degree v) O s).pos < G.degree v
          · rw [ite_eq_left hp]
            have hb := (nb_back G v hp).2
            have := hdg (nb G v (resident (G.degree v) O s).pos)
            have := hdg v
            refine ⟨hr.hdeg, hr.pos, fun _ _ => ?_, ?_, ?_, hr.seen, hr.hm, hr.mx, hr.tabl,
              hr.tab, hr.dd⟩
            · show (resident (G.degree v) O s).pos < n
              omega
            · show (resident (G.degree v) O s).pos ≤ n
              omega
            · show rv G v (resident (G.degree v) O s).pos ≤ n
              omega
          · rw [ite_eq_right hp]
            exact hr.setSts (by decide)
        · rw [ite_eq_right hsv]
          by_cases hb : 0 < G.degree v ∧ hbit x (s.rd / 3 / G.degree v) = true
          · rw [ite_eq_left hb]
            have hq : s.rd / 3 % G.degree v < G.degree v := Nat.mod_lt _ hb.1
            have hb2 := (nb_back G v hq).2
            have := hdg (nb G v (s.rd / 3 % G.degree v))
            have := hdg v
            refine ⟨hr.hdeg, hr.pos, fun _ e => absurd ?_ hsv, ?_, ?_, hr.seen, hr.hm, hr.mx,
              hr.tabl, hr.tab, hr.dd⟩
            · simpa [resident] using e
            · show s.rd / 3 % G.degree v ≤ n
              omega
            · show rv G v (s.rd / 3 % G.degree v) ≤ n
              omega
          · rw [ite_eq_right hb]
            exact hr
      · rw [ite_eq_right h1]
        exact candHome_bnd hr

/-- **One step keeps a record bounded.** -/
theorem step_bnd (hn : 0 < n) (hx : L x) {s : St} (hv : Dfs s → VPorts G v s.dd)
    (h : Bnd n M L s) : Bnd n M L (step (G.degree v) (rv G v) (x, s) O).1 := by
  cases hst : s.sts with
  | init =>
    simp only [step, hst]
    split_ifs
    · exact dispStep_bnd hL G hdg v hO hn (hv (Or.inl hst)) h
    · exact h
  | survey =>
    simp only [step, hst]
    exact candStep_bnd G hdg v hO hx h
  | sched =>
    simp only [step, hst]
    exact candStep_bnd G hdg v hO hx h
  | nonc =>
    simp only [step, hst]
    exact resident_bnd hO (hdg v) h
  | lead =>
    simp only [step, hst]
    split_ifs
    · exact (resident_bnd hO (hdg v) h).setSts (by decide)
    · exact resident_bnd hO (hdg v) h
  | gwalk =>
    simp only [step, hst]
    split_ifs
    · exact walkStep_bnd hL G hdg v hO (hv (Or.inr (by rw [hst]; rfl))) h
    · exact h
  | lose =>
    simp only [step, hst]
    split_ifs
    · exact loseStep_bnd h
    · exact h

/-- **The rule keeps a record bounded.** -/
theorem rule_bnd (hn : 0 < n) (hx : L x) {s : St} (hv : Dfs s → VPorts G v s.dd)
    (h : Bnd n M L s) : Bnd n M L (rule (G.degree v) (rv G v) (x, s) O).1 := by
  rw [rule_fst]
  exact (step_bnd hL G hdg v hO hn hx hv h).setRd _

end stepb

end bounds

/-! ## The round counter under the rule -/

theorem rule_rd_cases (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St)) :
    (rule deg arr me O).1.rd = me.2.rd ∨ (rule deg arr me O).1.rd = me.2.rd + 1 := by
  unfold rule
  dsimp only
  split_ifs
  · exact Or.inl (step_rd deg arr me O)
  · exact Or.inr rfl

theorem rule_rd_frozen {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × St} {O : Multiset (ℕ × St)}
    (h : Frozen me.2) : (rule deg arr me O).1.rd = me.2.rd := by
  have hf := (step_frozen deg arr me O h).1
  unfold rule
  dsimp only
  split_ifs with hc
  · exact step_rd deg arr me O
  · exact absurd hf hc

/-! ## Sizes -/

theorem size_le_of_le {a Y : ℕ} (h : a ≤ Y) : Nat.size a ≤ Y :=
  Nat.size_le.mpr (lt_of_le_of_lt h Nat.lt_two_pow_self)

theorem bits_len_le {v N : ℕ} (h : ∀ x, v.testBit x = true → x ≤ N) :
    v.bitIndices.length ≤ N + 1 := by
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  calc v.bitIndices.toFinset.card ≤ (Finset.range (N + 1)).card := by
        apply Finset.card_le_card
        intro x hx
        rw [List.mem_toFinset, Nat.mem_bitIndices] at hx
        have := h x hx
        rw [Finset.mem_range]
        omega
    _ = N + 1 := Finset.card_range _

theorem stsE_le (c : Sts) : stsE c ≤ 6 := by
  cases c <;> decide

theorem pow_size_le {y : ℕ} (hy : 0 < y) : 2 ^ Nat.size y ≤ 2 * y := by
  have h0 := Nat.size_pos.mpr hy
  have h1 : Nat.size y - 1 < Nat.size y := by omega
  have h2 : 2 ^ (Nat.size y - 1) ≤ y := Nat.lt_size.mp h1
  have h3 : 2 ^ Nat.size y = 2 * 2 ^ (Nat.size y - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-- The period of the meeting schedule is linear in the label bound. -/
theorem per_le_four (x : ℕ) : per x ≤ 4 * (x + 1) := by
  show 2 * 2 ^ Nat.size (Nat.size x + 1) ≤ 4 * (x + 1)
  have h1 := pow_size_le (y := Nat.size x + 1) (by omega)
  have h2 : Nat.size x ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

/-- The bound of a register: `64 (n + 2) (size (T + n + (n + n²) + 2) + 1)`. -/
def regB (n T : ℕ) : ℕ := 64 * ((n + 2) * (Nat.size (T + n + (n + n ^ 2) + 2) + 1))

/-! ## In the run -/

namespace KRun

variable (R : KRun n D k)

/-- The labels of the agents of a run. -/
def Lb (x : ℕ) : Prop := ∃ a, R.lab a = x

theorem hdg (u : Fin n) : R.G.degree u ≤ n := by
  simpa using degree_le_card R.G u

/-- **Every record of a run is bounded**, with the label bound `k + k²`. -/
theorem bnd : ∀ (t : ℕ) (i : Fin k), Bnd n (k + k ^ 2) R.Lb (R.rc t i)
  | 0, i => by
    rw [R.hinit]
    exact Bnd.empty
  | t + 1, i => by
    rw [R.rc_succ]
    unfold kout
    have hn : 0 < n := (R.pos t i).pos
    refine rule_bnd (fun x hx => ?_) R.G R.hdg (R.pos t i) ?_ hn ⟨i, rfl⟩ (R.vports t i) (bnd t i)
    · obtain ⟨a, rfl⟩ := hx
      exact R.hlabk a
    · intro a ha
      obtain ⟨j, -, -, rfl⟩ := mem_kobs.1 ha
      exact ⟨⟨j, rfl⟩, bnd t j⟩

/-- The round counter grows by at most one a round. -/
theorem rd_le_t : ∀ (t : ℕ) (i : Fin k), (R.rc t i).rd ≤ t
  | 0, i => by
    rw [R.hinit]
  | t + 1, i => by
    have ih := rd_le_t t i
    rw [R.rc_succ]
    unfold kout
    rcases rule_rd_cases (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i) with e | e
    · rw [e]
      show (R.rc t i).rd ≤ t + 1
      omega
    · rw [e]
      show (R.rc t i).rd + 1 ≤ t + 1
      omega

/-- A frozen agent keeps its counter. -/
theorem rd_frozen {t : ℕ} {i : Fin k} (h : Frozen (R.rc t i)) :
    (R.rc (t + 1) i).rd = (R.rc t i).rd := by
  rw [R.rc_succ]
  unfold kout
  exact rule_rd_frozen h

/-- **The round counter is at most `TE = TC + 12 + 9 Bd`.** -/
theorem rd_le (t : ℕ) (i : Fin k) : (R.rc t i).rd ≤ R.TC + 12 + 9 * R.Bd := by
  obtain ⟨Ws, TE, hTE, hall⟩ := R.walk_elect i
  have hfz : ∀ s, TE ≤ s → Frozen (R.rc s i) := fun s hs => by
    by_cases hw : i = Ws
    · subst hw
      exact Or.inr (hall s hs).1
    · exact Or.inl ((hall s hs).2 i hw)
  rcases le_total t TE with h | h
  · exact (R.rd_le_t t i).trans (h.trans hTE)
  · have hc : ∀ s, TE ≤ s → (R.rc s i).rd = (R.rc TE i).rd := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => rfl
      | succ s hs ih => rw [R.rd_frozen (hfz s hs), ih]
    rw [hc t h]
    exact (R.rd_le_t TE i).trans hTE

/-- At most `k` labels are set in a mask of labels. -/
theorem card_lb (v : ℕ) (hv : ∀ x, v.testBit x = true → R.Lb x) :
    v.bitIndices.length ≤ k ∧ ∀ M, IDDFS.nBits M v ≤ k := by
  classical
  have himg : ∀ x, v.testBit x = true → x ∈ Finset.univ.image R.lab := fun x hx => by
    obtain ⟨a, rfl⟩ := hv x hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hcard : (Finset.univ.image R.lab).card ≤ k := Finset.card_image_le.trans (by simp)
  constructor
  · rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
    refine (Finset.card_le_card ?_).trans hcard
    intro x hx
    rw [List.mem_toFinset, Nat.mem_bitIndices] at hx
    exact himg x hx
  · intro M
    unfold IDDFS.nBits
    refine (Finset.card_le_card ?_).trans hcard
    intro x hx
    rw [Finset.mem_filter] at hx
    exact himg x hx.2

/-- **Every register of a run has at most `16 · regB n TE` bits** (I1). -/
theorem reg_le (t : ℕ) (i : Fin k) :
    Nat.size (enc (R.rc t i)) ≤ 16 * regB n (R.TC + 12 + 9 * R.Bd) := by
  have hb := R.bnd t i
  have hrd := R.rd_le t i
  have hk := R.hkn
  have hL : ∀ x, R.Lb x → x < n + n ^ 2 := by
    intro x hx
    obtain ⟨a, rfl⟩ := hx
    have h1 := R.hlabk a
    have h2 : k ^ 2 = n ^ 2 := by rw [hk]
    omega
  set T := R.TC + 12 + 9 * R.Bd with hT
  set s := R.rc t i with hs
  set S := Nat.size (T + n + (n + n ^ 2) + 2) with hS
  set P := (n + 2) * (S + 1) with hPdef
  have hY : regB n T = 64 * P := rfl
  rw [hY]
  have hP1 : n + 2 ≤ P := Nat.le_mul_of_pos_right _ (by omega)
  have hP2 : S + 1 ≤ P := Nat.le_mul_of_pos_left _ (by omega)
  have toY : ∀ a, a ≤ T + n + (n + n ^ 2) + 2 → Nat.size a ≤ 64 * P := fun a ha => by
    have := Nat.size_le_size ha
    omega
  have hhm : s.hm ≤ n + n ^ 2 := by
    rcases hb.hm with h0 | h0
    · omega
    · have := hL _ h0
      omega
  have hmx : s.mx ≤ n + n ^ 2 := by
    rcases hb.mx with h0 | h0
    · omega
    · exact (hL _ h0).le
  have l_sts : Nat.size (stsE s.sts) ≤ 64 * P := toY _ (by have := stsE_le s.sts; omega)
  have l_rd : Nat.size s.rd ≤ 64 * P := toY _ (by omega)
  have l_hdeg : Nat.size s.hdeg ≤ 64 * P := toY _ (by have := hb.hdeg; omega)
  have l_pos : Nat.size s.pos ≤ 64 * P := toY _ (by have := hb.pos; omega)
  have l_op : Nat.size s.op ≤ 64 * P := toY _ (by have := hb.op; omega)
  have l_back : Nat.size s.back ≤ 64 * P := toY _ (by have := hb.back; omega)
  have l_be : Nat.size (be s.away) ≤ 64 * P :=
    toY _ (by have : be s.away ≤ 1 := by cases s.away <;> simp [be]
              omega)
  have l_hm : Nat.size s.hm ≤ 64 * P := toY _ (by omega)
  have l_mx : Nat.size s.mx ≤ 64 * P := toY _ (by omega)
  have hsz2 : Nat.size (n + 2) ≤ S := Nat.size_le_size (by omega)
  have hsz3 : Nat.size (n + n ^ 2 + 2) ≤ S := Nat.size_le_size (by omega)
  have hsz4 : Nat.size (n + (n + n ^ 2) + 2) ≤ S := Nat.size_le_size (by omega)
  have l_seen : Nat.size (bEnc s.seen) ≤ 64 * P := by
    have h1 := IDDFSCode.size_lEnc_le s.seen.bitIndices n
      (fun p hp => hb.seen p (Nat.mem_bitIndices.1 hp))
    have h2 := bits_len_le hb.seen
    have h3 : (s.seen.bitIndices.length + 1) * (Nat.size (n + 2) + 1) ≤ P :=
      Nat.mul_le_mul (by omega) (by omega)
    show Nat.size (lEnc s.seen.bitIndices) ≤ 64 * P
    omega
  have l_tab : Nat.size (lEnc s.tab) ≤ 64 * P := by
    have h1 := IDDFSCode.size_lEnc_le s.tab (n + n ^ 2) (fun e he => by
      rcases hb.tab e he with h0 | h0
      · omega
      · have := hL _ h0
        omega)
    have h3 : (s.tab.length + 1) * (Nat.size (n + n ^ 2 + 2) + 1) ≤ P :=
      Nat.mul_le_mul (by have := hb.tabl; omega) (by omega)
    omega
  have l_dd : Nat.size (stEnc s.dd) ≤ 64 * P := by
    have hc := R.card_lb s.dd.vis hb.dd.vis
    have h1 := IDDFSCode.size_stEnc_le s.dd n (n + n ^ 2) n hb.dd.stk hb.dd.rp hb.dd.nx
      (fun x hx => (hL x (hb.dd.vis x hx)).le) (by have := hc.1; omega)
      (by have := hb.dd.len; have := hc.2 (k + k ^ 2); omega)
    have h3 : (n + 1) * (Nat.size (n + (n + n ^ 2) + 2) + 1) ≤ P :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have e1 := CoverDFS.size_pair_le (B := 64 * P) l_sts l_rd
  have e2 := CoverDFS.size_pair_le (B := 64 * P) l_pos l_op
  have e3 := CoverDFS.size_pair_le (B := 2 * (64 * P)) (le_trans l_hdeg (by omega)) e2
  have e4 := CoverDFS.size_pair_le (B := 4 * (64 * P)) (le_trans e1 (by omega))
    (le_trans e3 (by omega))
  have f1 := CoverDFS.size_pair_le (B := 64 * P) l_be l_back
  have f2 := CoverDFS.size_pair_le (B := 64 * P) l_seen l_hm
  have f3 := CoverDFS.size_pair_le (B := 2 * (64 * P)) f1 f2
  have f4 := CoverDFS.size_pair_le (B := 64 * P) l_tab l_dd
  have f5 := CoverDFS.size_pair_le (B := 2 * (64 * P)) (le_trans l_mx (by omega)) f4
  have f6 := CoverDFS.size_pair_le (B := 4 * (64 * P)) (le_trans f3 (by omega))
    (le_trans f5 (by omega))
  have g := CoverDFS.size_pair_le (B := 8 * (64 * P)) (le_trans e4 (by omega))
    (le_trans f6 (by omega))
  unfold enc
  exact le_trans g (by omega)

/-- **The election time is polynomial**: `TE ≤ 1000 (n + 1)⁴`. -/
theorem TE_le : R.TC + 12 + 9 * R.Bd ≤ 1000 * (n + 1) ^ 4 := by
  have hk := R.hkn
  have hsum : ∑ v, R.G.degree v ≤ n * n := by
    calc ∑ v, R.G.degree v ≤ ∑ _v : Fin n, n := Finset.sum_le_sum (fun v _ => R.hdg v)
      _ = n * n := by simp
  have hBd : R.Bd = 2 * (∑ v, R.G.degree v + n + 1) := by
    show 2 * (∑ v, (R.G.degree v + 1) + 1) = _
    rw [Finset.sum_add_distrib]
    simp
  have hTC : R.TC = R.TS + 24 * (∑ v, R.G.degree v) +
      18 * (per (k + k ^ 2) * per (k + k ^ 2)) + 4 := rfl
  have hTS : R.TS = R.TD + 3 * (∑ v, R.G.degree v) + 4 := rfl
  have hTD : R.TD = 3 * (3 + 4 * (∑ v, R.G.degree v + k + 1)) := rfl
  have hkk : k ^ 2 = n ^ 2 := by rw [hk]
  have hper := per_le_four (k + k ^ 2)
  have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have hnn : n * n = n ^ 2 := by ring
  have hp4 : per (k + k ^ 2) ≤ 4 * (n + 1) ^ 2 := by omega
  have hpp : per (k + k ^ 2) * per (k + k ^ 2) ≤ (4 * (n + 1) ^ 2) * (4 * (n + 1) ^ 2) :=
    Nat.mul_le_mul hp4 hp4
  have h16 : (4 * (n + 1) ^ 2) * (4 * (n + 1) ^ 2) = 16 * (n + 1) ^ 4 := by ring
  have q0 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have q4 : (n + 1) ^ 4 = (n + 1) ^ 2 * (n + 1) ^ 2 := by ring
  have q2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := by
    rw [q4]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

end KRun

end MobilityMatters.Survey.LeaderElectionAgents.K24
