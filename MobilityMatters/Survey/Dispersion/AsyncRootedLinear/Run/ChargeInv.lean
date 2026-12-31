module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeCntA
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeBPrime
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeQ3
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeCntB

@[expose] public section

/-!
# Runs of `rootedRule`: the charge of the settled agents at DFS barriers (hub task 3545 split)

At a barrier after the start phase with an unsettled member, every settled agent (role `1`) has a
helper (role `3`) anchored at it (`fLab = label + 2`), except at most three: the root (label `0`),
the owner of the group's current node, and at most one more agent. `Run/GroupCharge.lean` turns
this into `#settled ≤ #members + 3`.

Simulation (hub task 3545, lane 1, 16 Dec 2026; scratch `ownscratch/lane1/3545/S8.lean`,
`S9.lean`, a copy of `Rule.lean` identical to the library file): simple random graphs with k ≤ 30
under FSYNC, one-at-a-time, random-half and starved schedules, 26954 DFS barriers with an
unsettled member. At every barrier at most ONE settled agent outside the root and the head owner
had no anchored helper. That agent was always a proper ancestor of the head on the `par` chain
(the DFS stack). Its stored `opn` was `0`, and its `f`-neighbour was a helper of `f`-depth `1`.
In 122 of 157 cases at k ≤ 16 the helper was anchored at a settled agent. It stayed at its
forward with `opn = true`: a dependant was still expected.

| source | Lean name | status |
|---|---|---|
| (definition) the charge of the settled agents | `ChargeOk` | DEFINED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. Graphs: no self-loops
(`hloop`; source p. 5 "simple graph"; with loops the charge fails, `Run/ChargeWitness.lean`).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **The charge** at round `t`: apart from the labels `0`, `hd` and `e`, every settled agent has a
helper anchored at it (`fLab = label + 2`). In the runs, `hd` is the owner of the group's current
node and `e` is a proper ancestor of it on the DFS stack. -/
def ChargeOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∃ hd e : ℕ, ∀ i, (R.lt t i).mem.data.val = 1 → R.lab i ≠ 0 → R.lab i ≠ hd → R.lab i ≠ e →
    ∃ j, (R.lt t j).mem.data.val = 3 ∧ (decode (R.lt t j).reg).fLab = R.lab i + 2

/-! ## Helpers for the charge (hub task 4095, retry of 17 Dec)

Pure facts about the probe order and the vacating test, used by the planned all-rounds invariant
(see the notes of #4095).

| source | Lean name | status |
|---|---|---|
| (helper) `uniq` keeps the first block and appends only new elements | `CI.foldl_ext`, `CI.mem_uniq`, `CI.mem_foldl` | PROVED |
| [Pattanayak2025OptimalAsync] Alg. 4 probe order: an entry before an `R0` entry is port `0`/`1` or in `R0` | `CI.probeOrder_r0` | PROVED |
| Alg. 3 (replaced): the vacating test with no anchored helper; `f`-depth of a non-helper | `CI.ehL_noAnch`, `CI.vacOK_false_noAnch`, `CI.depthL_noHelp`, `CI.depthL_le` | PROVED |
| (definitions, moved to `Run/ChargeCnt.lean`) the counts (A), (B), clauses (B'), Q3, DecDep, `CI.Joint` | `CI.CntA`, `CI.CntB`, `CI.Joint`, … | DEFINED there |
| the charge from the two counts; the counts at the end of the start phase | `CI.chargeOk_of_cnt`, `CI.init_settled`, `CI.cntA_init`, `CI.cntB_init` | PROVED |
| the joint invariant at the end of the start phase; certificate and helper chains on every round; the joint invariant on every round with an unsettled agent, from one-round steps | `CI.inv_init`, `CI.joint_all`, `CI.inv_all_of_step` | PROVED |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19: `rootedRule_chargeOk`, from the joint invariant | `rootedRule_chargeOk` | PROVED (subtasks below done; hub build PASSED, standard axioms) |
| one-round preservation of `CI.Joint` (the Q3 step also uses `FF.LfQ` and `CI.q3s_all`, `Run/ChargeQ3S.lean`); unsettled agents never created | `CI.cntA_succ`, `CI.decDep_succ` (`Run/ChargeCntA.lean`), `CI.bPrime_succ` (`Run/ChargeBPrime.lean`), `CI.q3_succ` (`Run/ChargeQ3.lean`), `CI.cntB_succ` (`Run/ChargeCntB.lean`), `CI.uns_back` (`Run/ChargeCnt.lean`) | PROVED (subtasks 4440-4444, 4505) |
-/

/-- The step of `uniq`. -/
def CI.ustep (acc : List ℕ) (a : ℕ) : List ℕ := if acc.contains a then acc else acc ++ [a]

theorem CI.uniq_eq (l : List ℕ) : uniq l = l.foldl CI.ustep [] := rfl

theorem CI.foldl_ext : ∀ (l acc : List ℕ), ∃ X, l.foldl CI.ustep acc = acc ++ X ∧
    ∀ y ∈ X, y ∈ l ∧ y ∉ acc
  | [], acc => ⟨[], by simp, by simp⟩
  | a :: l, acc => by
    obtain ⟨X, hX, hXm⟩ := CI.foldl_ext l (CI.ustep acc a)
    simp only [List.foldl_cons]
    have hmem : (acc.contains a = true) ↔ a ∈ acc := by simp
    by_cases ha : acc.contains a = true
    · have e : CI.ustep acc a = acc := by simp only [CI.ustep, ite_eq_left ha]
      rw [e] at hX hXm ⊢
      exact ⟨X, hX, fun y hy => ⟨List.mem_cons_of_mem _ (hXm y hy).1, (hXm y hy).2⟩⟩
    · have e : CI.ustep acc a = acc ++ [a] := by simp only [CI.ustep, ite_eq_right ha]
      rw [e] at hX hXm ⊢
      refine ⟨a :: X, by rw [hX]; simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨List.mem_cons_self, fun h => ha (hmem.mpr h)⟩
      · have := hXm y hy
        exact ⟨List.mem_cons_of_mem _ this.1, fun h => this.2 (List.mem_append_left _ h)⟩

theorem CI.mem_uniq {l : List ℕ} {x : ℕ} (h : x ∈ uniq l) : x ∈ l := by
  obtain ⟨X, hX, hXm⟩ := CI.foldl_ext l []
  rw [CI.uniq_eq, hX] at h
  exact (hXm x (by simpa using h)).1

theorem CI.mem_foldl : ∀ (l acc : List ℕ) (x : ℕ), x ∈ acc ∨ x ∈ l → x ∈ l.foldl CI.ustep acc
  | [], acc, x, h => by simpa using h
  | a :: l, acc, x, h => by
    simp only [List.foldl_cons]
    apply CI.mem_foldl l
    rcases h with h | h
    · left; unfold CI.ustep; split <;> simp [h]
    · rcases List.mem_cons.mp h with rfl | h
      · left; unfold CI.ustep; split <;> simp_all
      · exact Or.inr h

theorem CI.getD_of_lt {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A list in two blocks: an element of the second block never precedes one of the first. -/
theorem CI.getD_blocks {Q Rr : ℕ → Prop} (l1 l2 : List ℕ) (h1 : ∀ x ∈ l1, Q x)
    (h2 : ∀ y ∈ l2, ¬ Rr y) {i j : ℕ} (hij : i ≤ j) (hj : j < (l1 ++ l2).length)
    (hR : Rr ((l1 ++ l2).getD j 0)) : Q ((l1 ++ l2).getD i 0) := by
  have hj1 : j < l1.length := by
    by_contra hc
    push Not at hc
    have hlt : j - l1.length < l2.length := by simp at hj; omega
    apply h2 _ (List.getElem_mem hlt)
    rw [CI.getD_of_lt hj, List.getElem_append_right hc] at hR
    exact hR
  rw [CI.getD_of_lt (by omega), List.getElem_append_left (by omega)]
  exact h1 _ (List.getElem_mem _)

/-- **The probe order lists `R0` early**: if a later entry `j ≥ i` of the probe order is entered by
port `0` from its far end, then entry `i` is port `0`, port `1`, or entered by port `0` too. -/
theorem CI.probeOrder_r0 (deg : ℕ) (revN : ℕ → ℕ) (o : Reg) {i j : ℕ} (hij : i ≤ j)
    (hj : j < (probeOrder deg revN o).length)
    (hR : revN ((probeOrder deg revN o).getD j 0) = 0) :
    (probeOrder deg revN o).getD i 0 = 0 ∨ (probeOrder deg revN o).getD i 0 = 1 ∨
      revN ((probeOrder deg revN o).getD i 0) = 0 := by
  unfold probeOrder at hj hR ⊢
  simp only at hj hR ⊢
  generalize hpre : (if o.loop0 == 1 then [0, 1] else [0]) = pre at hj hR ⊢
  have hpre' : ∀ x ∈ pre, x = 0 ∨ x = 1 := by
    intro x hx; subst hpre; split at hx <;> simp at hx <;> omega
  generalize hA : pre ++ (List.range deg).filter (fun p => revN p == 0) = A at hj hR ⊢
  obtain ⟨X, hX, hXm⟩ := CI.foldl_ext (List.range deg) (uniq A)
  have hU : uniq (A ++ List.range deg) = uniq A ++ X := by
    rw [CI.uniq_eq, List.foldl_append, ← CI.uniq_eq, hX]
  rw [hU, List.filter_append] at hj hR ⊢
  apply CI.getD_blocks (Q := fun x => x = 0 ∨ x = 1 ∨ revN x = 0) (Rr := fun x => revN x = 0)
    _ _ ?_ ?_ hij hj hR
  · intro x hx
    have hx := CI.mem_uniq (List.mem_of_mem_filter hx)
    rw [← hA] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases hpre' x hx with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (by simpa using (List.mem_filter.mp hx).2))
  · intro y hy hr
    obtain ⟨hy1, hy2⟩ := hXm y (List.mem_of_mem_filter hy)
    apply hy2
    apply CI.mem_foldl A [] y (Or.inr ?_)
    rw [← hA]
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨hy1, by simpa using hr⟩)

/-- With no helper anchored at `ℓ`, the height of `ℓ` is its openness. -/
theorem CI.ehL_noAnch (H : List View) (f ℓ op : ℕ) (h : ∀ v ∈ H, v.r.fLab ≠ ℓ + 2) :
    ehL H (f + 1) ℓ op = op := by
  rw [ehL.eq_2]
  have : H.filter (fun h => h.r.fLab == ℓ + 2) = [] :=
    List.filter_eq_nil_iff.mpr (fun v hv => by simpa using h v hv)
  rw [this]; rfl

/-- **The vacating test without anchored helpers**: it fails iff the anchor is unknown or the
`f`-depth plus the openness exceeds `2`. -/
theorem CI.vacOK_false_noAnch (H : List View) (ℓ fl : ℕ) (opn : Bool)
    (h : ∀ v ∈ H, v.r.fLab ≠ ℓ + 2) :
    vacOK H ℓ fl opn = false ↔ fl < 2 ∨ 2 < 1 + depthL H 3 (fl - 2) + b2n opn := by
  unfold vacOK
  rw [show (3 : ℕ) = 2 + 1 from rfl, CI.ehL_noAnch H 2 ℓ _ h]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]

/-- The `f`-depth of an owner that is not a helper is `0`. -/
theorem CI.depthL_noHelp (H : List View) (f ℓ : ℕ) (h : ∀ v ∈ H, v.lab ≠ ℓ) :
    depthL H (f + 1) ℓ = 0 := by
  rw [depthL.eq_2]
  have : H.find? (fun h => h.lab == ℓ) = none :=
    List.find?_eq_none.mpr (fun v hv => by simpa using h v hv)
  rw [this]

theorem CI.depthL_le (H : List View) : ∀ f ℓ, depthL H f ℓ ≤ 3
  | 0, _ => by simp [depthL]
  | f + 1, ℓ => by
    rw [depthL.eq_2]
    split
    · omega
    · split <;> omega

/-- **The charge from the two counts.** -/
theorem CI.chargeOk_of_cnt {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hA : CI.CntA R t) (hB : CI.CntB R t) : ChargeOk R t := by
  classical
  obtain ⟨hpar, hdep, huA⟩ := hA
  let PA : Fin k → Prop := fun c => (R.lt t c).mem.data.val = 1 ∧
    0 < (decode (R.lt t c).reg).par ∧ (decode (R.lt t c).reg).dep = 0
  let PB : Fin k → Prop := fun c => (R.lt t c).mem.data.val = 1 ∧
    0 < (decode (R.lt t c).reg).par ∧ (decode (R.lt t c).reg).dep = 1 ∧ CI.NoAnch R t c
  refine ⟨if h : ∃ c, PA c then R.lab h.choose else 0,
    if h : ∃ c, PB c then R.lab h.choose else 0, fun i hi h0 hhd he => ?_⟩
  by_contra hno
  have hna : CI.NoAnch R t i := fun j hj hf => hno ⟨j, hj, hf⟩
  have hp := hpar i hi h0
  have hd := hdep i hi
  rcases Nat.lt_or_ge (decode (R.lt t i).reg).dep 1 with hd0 | hd1
  · have hPA : PA i := ⟨hi, hp, by omega⟩
    have hex : ∃ c, PA c := ⟨i, hPA⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)] at hhd
    have hs := hex.choose_spec
    exact hhd (congrArg R.lab (huA i _ hi hs.1 hp hs.2.1 hPA.2.2 hs.2.2))
  · have hPB : PB i := ⟨hi, hp, by omega, hna⟩
    have hex : ∃ c, PB c := ⟨i, hPB⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)] at he
    have hs := hex.choose_spec
    exact he (congrArg R.lab (hB i _ hi hs.1 hp hs.2.1 hPB.2.2.1 hs.2.2.1 hna hs.2.2.2))

/-- At the end of the start phase only the root is settled, with no parent record. -/
theorem CI.init_settled {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (hinit : InitState R t0) (c : Fin k) (hc : (R.lt t0 c).mem.data.val = 1) :
    R.lab c = 0 ∧ decode (R.lt t0 c).reg = { kk := k } := by
  have hrole : (R.lt t0 c).mem.data.val = (viewOf (R.lt t0 c)).role := rfl
  have hreg : decode (R.lt t0 c).reg = (viewOf (R.lt t0 c)).r := rfl
  by_cases h0 : R.lab c = 0
  · refine ⟨h0, ?_⟩
    rw [hreg, hinit.2 c, ite_eq_left h0]
  · exfalso
    rw [hrole, hinit.2 c, ite_eq_right h0] at hc
    simp at hc

theorem CI.cntA_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (hinit : InitState R t0) : CI.CntA R t0 := by
  refine ⟨fun c hc h0 => absurd (CI.init_settled R hinit c hc).1 h0, fun c hc => ?_,
    fun c _ hc _ hp _ _ _ => ?_⟩
  · rw [(CI.init_settled R hinit c hc).2]; simp
  · rw [(CI.init_settled R hinit c hc).2] at hp; simp at hp

theorem CI.cntB_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (hinit : InitState R t0) : CI.CntB R t0 := by
  intro c _ hc _ hp
  rw [(CI.init_settled R hinit c hc).2] at hp; simp at hp

/-- The joint invariant at the end of the start phase, for any ghost homes. -/
theorem CI.inv_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (hinit : InitState R t0) (home : Fin k → Fin n) : CI.Joint R t0 home := by
  have hpar : ∀ c, (R.lt t0 c).mem.data.val = 1 → (decode (R.lt t0 c).reg).par = 0 := by
    intro c hc; rw [(CI.init_settled R hinit c hc).2]
  have hn3 : ∀ a, (R.lt t0 a).mem.data.val ≠ 3 := by
    intro a ha
    rcases TC.init_cases R hinit a with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega
  refine ⟨CI.cntA_init R hinit, CI.cntB_init R hinit, fun c hc hp => ?_,
    fun y a _ _ _ _ _ ha => absurd ha (hn3 a), fun m _ hst => ?_⟩
  · rw [hpar c hc] at hp; omega
  · exfalso
    rcases TC.init_cases R hinit m with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] at hst <;> simp at hst

/-- Certificate and helper chains on every round after an end of the start phase. -/
theorem CI.joint_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∃ t1, t1 ≤ t0 ∧ InitState R t1 ∧
      ∀ t, t1 ≤ t → ∃ home disc, TC.Cert R t home disc ∧ FF.ChainOk R t ∧ FF.LfQ R t home := by
  classical
  have hno0 : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := by
    intro i h0
    rcases TC.init_cases R hinit i with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, hno0⟩
  have hle : Nat.find hex ≤ t0 := Nat.find_min' hex hno0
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
  refine ⟨Nat.find hex, hle, hinit1, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨_, _, TC.cert_init R hroot hpre hinit1, FF.ch_init R hinit1, fun j hj3 => ?_⟩
    exfalso
    rcases TC.init_cases R hinit1 j with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega
  | succ t ht ih =>
    obtain ⟨home, disc, h, hC, hq⟩ := ih
    exact ⟨_, _, TC.cert_succ R hroot hinit1 ht h, FF.ch_succ R hroot hinit1 ht h hC,
      FF.lf_q_succ R hroot hinit1 ht h hq⟩

/-- **The joint invariant on every round with an unsettled agent**, from one-round preservation
(carried alongside the traversal certificate and the helper chains). -/
theorem CI.inv_all_of_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hback : ∀ t, t0 ≤ t → CI.Uns R (t + 1) → CI.Uns R t)
    (hstep : ∀ t, t0 ≤ t → ∀ home disc, TC.Cert R t home disc → FF.ChainOk R t →
      FF.LfQ R t home → CI.Joint R t home → CI.Uns R t → CI.Uns R (t + 1) →
      CI.Joint R (t + 1) (TC.nextHome R (t + 1) home)) :
    ∀ t, t0 ≤ t → CI.Uns R t → ∃ home, CI.Joint R t home := by
  obtain ⟨t1, h10, hinit1, hall⟩ := CI.joint_all R hroot hinit
  have key : ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc ∧ FF.ChainOk R t ∧
      FF.LfQ R t home ∧ (CI.Uns R t → CI.Joint R t home) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨home, disc, h, hC, hq⟩ := hall t0 h10
      exact ⟨home, disc, h, hC, hq, fun _ => CI.inv_init R hinit home⟩
    | succ t ht ih =>
      obtain ⟨home, disc, h, hC, hq, hI⟩ := ih
      refine ⟨_, _, TC.cert_succ R hroot hinit1 (le_trans h10 ht) h,
        FF.ch_succ R hroot hinit1 (le_trans h10 ht) h hC,
        FF.lf_q_succ R hroot hinit1 (le_trans h10 ht) h hq, fun hu => ?_⟩
      have hu0 := hback t ht hu
      exact hstep t ht home disc h hC hq (hI hu0) hu0 hu
  intro t ht hu
  obtain ⟨home, -, -, -, -, hI⟩ := key t ht
  exact ⟨home, hI hu⟩

/-- **The charge holds at DFS barriers**: at a barrier after the start phase with an unsettled
member, on a graph without self-loops, the settled agents outside three labels have anchored
helpers. -/
theorem rootedRule_chargeOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → Barrier R t → (∃ i, (R.lt t i).mem.data.val = 2) → ChargeOk R t := by
  intro t ht _ hu
  obtain ⟨home, hJ⟩ := CI.inv_all_of_step R hroot hinit (CI.uns_back R hroot hinit)
    (fun s hs home disc h hC hq hJ hu0 hu1 =>
      ⟨CI.cntA_succ R hloop hroot hinit hs h hC hJ hu0 hu1,
        CI.cntB_succ R hloop hroot hinit hs h hC hJ hu0 hu1,
        CI.bPrime_succ R hloop hroot hinit hs h hC hJ hu0 hu1,
        CI.q3_succ R hloop hroot hinit hs h hC hJ hq hu0 hu1,
        CI.decDep_succ R hloop hroot hinit hs h hC hJ hu0 hu1⟩) t ht hu
  exact CI.chargeOk_of_cnt R hJ.1 hJ.2.1

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
