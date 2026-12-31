module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate
public import MobilityMatters.Survey.Dispersion.Shared.DupClampEqSelf

@[expose] public section

/-!
# The closed-DFS invariant of `rootedRule` (piece of hub task 3749, for #3679)

| source | Lean name | status |
|---|---|---|
| (definition) probe target, parent chain, exhausted node, the invariant | `CL.tgt`, `CL.Up`, `CL.Exh`, `CL.Inv` | DEFINED |
| (definition) the strengthened invariant and its clauses, the hypotheses of `CL.inv_all` | `CL.start`, `CL.PtrS`, `CL.PathS`, `CL.Path4`, `CL.DesigPar`, `CL.DesigPtr`, `CL.Exh3`, `CL.InvS`, `CL.Hyp` | DEFINED |
| (helper) the strengthened invariant gives `CL.Inv` | `CL.InvS.toInv` | PROVED |
| (helper) the certificate from the given start phase | `CL.cert_from` | PROVED (rests on the open pieces of #3722 through `TC.cert_succ`) |
| (helper) the strengthened invariant after the start phase | `CL.invS_init` | PROVED |
| [Pattanayak2025OptimalAsync Lemma 8, Alg. 2/5] (rule verification): one round keeps `ptr`, `path`, `path4`, `desigPar`, `desigPtr`, `exh3` | `CL.succ_ptr`, `CL.succ_path`, `CL.succ_path4`, `CL.succ_desigPar`, `CL.succ_desigPtr`, `CL.succ_exh3` | PROVED (rests on the open pieces of #3722 through `TC.cert_succ`) |
| (helper) one round keeps the strengthened invariant | `CL.invS_succ` | PROVED |
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 2/5] (rule verification): the invariant on every round after the start phase | `CL.inv_all` | PROVED (rests on the open pieces of #3722 through `TC.cert_succ`) |

The stub invariant `CL.Inv` is not inductive with `TC.Cert` alone (finding of 13 Dec, notes of #3752).
`CL.InvS` strengthens it: the `ptr` exception is tied to the owner's acknowledgement (`idx + 1 = ptr`,
`head d = lab c`, `dtgt d = tick c`); members in stage `DEC` of a DFS decision lie below every
non-exhausted owner from `CL.start` (the designated agent `dhead` once it is a tree agent, else
`head`; `dhead` for a backtrack); a designated forward member has `par = head + 1` and `ptr = 0`;
a backtrack decision exhausts the home of the owner of the head.

`CL.Inv R t home`, with the ghost homes of the traversal certificate `TC.Cert R t home disc`:
`ptr`: every probe-order port of an owner (role `1`/`3`) below its `ptr` leads to a visited node,
except the target of a pending designated forward member while all members are in stage `0`/`4`;
`path`: an owner whose home has an unvisited neighbour lies on the parent chain (`par` records) of
the owner of the head of every DFS-mode member outside stage `DEC`.  Retrace (mode `1`/`2`) never
returns to mode `0`.  Model: fair SSYNC atomic LCM, co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The node reached from `x` through the probe-order index `idx` of the owner record `r`. -/
def CL.tgt {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (x : Fin n)
    (r : Reg) (idx : ℕ) : Fin n :=
  TC.mvP G x ((probeOrder (G.degree x) (sh_revOf (G.rev x)) r).getD idx 0)

/-- `c` lies on the parent chain of `a` (following the `par` records at round `t`). -/
def CL.Up {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (a c : Fin k) :
    Prop :=
  Relation.ReflTransGen (fun x y : Fin k => (decode (R.lt t x).reg).par = R.lab y + 1) a c

/-- Node `x` is **exhausted** at round `t`: every neighbour of `x` is visited. -/
def CL.Exh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (x : Fin n) :
    Prop :=
  ∀ q : Fin D, q.val < R.G.degree x → TC.Visited R t (R.G.nbr x q)

/-- **The closed-DFS invariant** at round `t` (with the ghost homes of the traversal certificate):
(`ptr`) the probe-order ports of an owner below its `ptr` lead to visited nodes, except the target
of a pending designated forward member while every member is in stage `0` or `4` (between the
owner's acknowledgement of a forward decision and the settling of the designated member);
(`path`) an owner whose home is not exhausted lies on the parent chain of the owner of the head of
every DFS-mode member outside stage `DEC`. -/
structure CL.Inv {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop where
  ptr : ∀ c, ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) → ∀ idx,
    idx < (decode (R.lt t c).reg).ptr →
    idx < (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
      (decode (R.lt t c).reg)).length →
    TC.Visited R t (CL.tgt R.G (home c) (decode (R.lt t c).reg) idx) ∨
      ((∃ d, TC.DesigF R t d ∧ home d = CL.tgt R.G (home c) (decode (R.lt t c).reg) idx) ∧
        ∀ j, IsMember R t j →
          (decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 4)
  path : ∀ c, ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
    ¬ CL.Exh R t (home c) → ∀ j, IsMember R t j → (decode (R.lt t j).reg).mode = 0 →
      (decode (R.lt t j).reg).stage ≠ 4 →
      ∃ a, R.lab a = (decode (R.lt t j).reg).head ∧ CL.Up R t a c

/-- (helper) Where the parent chain of a member in stage `DEC` of a DFS decision starts: for a
forward decision the designated agent `dhead` once it is a tree agent (decided or settled), else the
head; for a backtrack the new head `dhead`; otherwise the head. -/
noncomputable def CL.start {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (j : Fin k) : ℕ :=
  open Classical in
  if (decode (R.lt t j).reg).dkind = 2 then
    (if ∃ a, R.lab a = (decode (R.lt t j).reg).dhead ∧ TC.TreeAg R t a
      then (decode (R.lt t j).reg).dhead else (decode (R.lt t j).reg).head)
  else if (decode (R.lt t j).reg).dkind = 3 then (decode (R.lt t j).reg).dhead
  else (decode (R.lt t j).reg).head

/-- (helper) The `ptr` clause with the exception tied to the owner's acknowledgement. -/
def CL.PtrS {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ c, ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) → ∀ idx,
    idx < (decode (R.lt t c).reg).ptr →
    idx < (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
      (decode (R.lt t c).reg)).length →
    TC.Visited R t (CL.tgt R.G (home c) (decode (R.lt t c).reg) idx) ∨
      ((∃ d, TC.DesigF R t d ∧ home d = CL.tgt R.G (home c) (decode (R.lt t c).reg) idx ∧
          idx + 1 = (decode (R.lt t c).reg).ptr ∧ (decode (R.lt t d).reg).head = R.lab c ∧
          (decode (R.lt t d).reg).dtgt = (decode (R.lt t c).reg).tick) ∧
        ∀ j, IsMember R t j →
          (decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 4)

/-- (helper) The `path` clause of `CL.Inv` (members outside stage `DEC`). -/
def CL.PathS {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ c, ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
    ¬ CL.Exh R t (home c) → ∀ j, IsMember R t j → (decode (R.lt t j).reg).mode = 0 →
      (decode (R.lt t j).reg).stage ≠ 4 →
      ∃ a, R.lab a = (decode (R.lt t j).reg).head ∧ CL.Up R t a c

/-- (helper) The `path` clause for members in stage `DEC` of a DFS decision (kinds `1, 2, 3`),
from `CL.start`. -/
def CL.Path4 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ c, ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
    ¬ CL.Exh R t (home c) → ∀ j, IsMember R t j → (decode (R.lt t j).reg).mode = 0 →
      (decode (R.lt t j).reg).stage = 4 →
      ((decode (R.lt t j).reg).dkind = 1 ∨ (decode (R.lt t j).reg).dkind = 2 ∨
        (decode (R.lt t j).reg).dkind = 3) →
      ∃ a, R.lab a = CL.start R t j ∧ CL.Up R t a c

/-- (helper) A designated forward member has written its parent record: `par = head + 1`. -/
def CL.DesigPar {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ d, TC.DesigF R t d → (decode (R.lt t d).reg).par = (decode (R.lt t d).reg).head + 1

/-- (helper) A designated forward member has `ptr = 0`. -/
def CL.DesigPtr {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ d, TC.DesigF R t d → (decode (R.lt t d).reg).ptr = 0

/-- (helper) A backtrack decision (kind `3`) exhausts the home of the owner of the head. -/
def CL.Exh3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ j, IsMember R t j → (decode (R.lt t j).reg).mode = 0 → (decode (R.lt t j).reg).stage = 4 →
    (decode (R.lt t j).reg).dkind = 3 → ∀ o, R.lab o = (decode (R.lt t j).reg).head →
    ((R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) → CL.Exh R t (home o)

/-- (helper) **The strengthened closed-DFS invariant** (finding of 13 Dec, notes of #3752). -/
structure CL.InvS {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop where
  ptr : CL.PtrS R t home
  path : CL.PathS R t home
  path4 : CL.Path4 R t home
  desigPar : CL.DesigPar R t
  desigPtr : CL.DesigPtr R t
  exh3 : CL.Exh3 R t home

/-- (helper) The hypotheses of `CL.inv_all`, with `hprior` up to round `T`. -/
structure CL.Hyp {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t0 T : ℕ) : Prop where
  root : ∀ i j, R.pos 0 i = R.pos 0 j
  init : InitState R t0
  basic : ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧
      1 ≤ (R.lt u i).mem.data.val ∧ (R.lt u i).mem.data.val ≤ 3
  group : ∀ u, t0 ≤ u → Barrier R u → ∃ G m,
      (open Classical in (Finset.univ.filter (fun i => IsMember R u i)).card) = G ∧ m ≤ 2 ∧
        ∀ i j, IsMember R u i → IsMember R u j →
          (decode (R.lt u i).reg).gsz = G ∧ (decode (R.lt u i).reg).mode = m ∧
          (m = 0 → (decode (R.lt u i).reg).head = (decode (R.lt u j).reg).head) ∧
          (m ≠ 0 → (decode (R.lt u i).reg).carry = (decode (R.lt u j).reg).carry)
  owner : ∀ u, t0 ≤ u →
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode = 0 →
        ∃ o, R.lab o = (decode (R.lt u i).reg).head ∧ R.pos u o = R.pos u i ∧
          ((R.lt u o).mem.data.val = 1 ∨ IsMember R u o)) ∧
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode ≠ 0 →
        ∃ o, R.pos u o = R.pos u i ∧ (R.lt u o).mem.data.val = 1)
  prior : ∀ s, t0 ≤ s → s ≤ T → ∀ j, IsMember R s j →
      (decode (R.lt s j).reg).stage = 4 →
      (decode (R.lt s j).reg).dkind ≠ 6 ∧
      ((decode (R.lt s j).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
        ∃ hp : (decode (R.lt s j).reg).dport < D,
          (decode (R.lt s j).reg).dport < R.G.degree (R.pos s j) ∧
            R.G.nbr (R.pos s j) ⟨(decode (R.lt s j).reg).dport, hp⟩ ≠ R.pos s j)

theorem CL.InvS.toInv {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} (h : CL.InvS R t home) : CL.Inv R t home :=
  ⟨fun c hc idx h1 h2 => (h.ptr c hc idx h1 h2).imp_right
      (fun hx => ⟨⟨hx.1.choose, hx.1.choose_spec.1, hx.1.choose_spec.2.1⟩, hx.2⟩), h.path⟩

/-- The traversal certificate on every round after the given start phase. -/
theorem CL.cert_from {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit0 : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc := by
  classical
  have h0 : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := by
    intro i h0
    have hr := congrArg View.role (hinit0.2 i)
    have hv : (viewOf (R.lt t0 i)).role = (R.lt t0 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, h0⟩
  have hN : Nat.find hex ≤ t0 := Nat.find_min' hex h0
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Run.Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have hall : ∀ t, Nat.find hex ≤ t → ∃ home disc, TC.Cert R t home disc := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit⟩
    | succ t ht ih =>
      obtain ⟨home, disc, h⟩ := ih
      exact ⟨_, _, TC.cert_succ R hroot hinit ht h⟩
  exact fun t ht => hall t (le_trans hN ht)

/-- After the start phase every `ptr` is `0`, every member is in stage `ARR` with head `0`, and the
only owner is the agent of label `0`: the strengthened invariant holds for any homes. -/
theorem CL.invS_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (hinit : InitState R t0) (home : Fin k → Fin n) : CL.InvS R t0 home where
  ptr c _ idx h1 _ := by
    exfalso
    rcases TC.init_cases R hinit c with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at h1 <;>
      exact Nat.not_lt_zero _ h1
  path c hc _ j _ _ _ := by
    have hl : R.lab c = 0 := by
      rcases TC.init_cases R hinit c with ⟨h, -, -⟩ | ⟨-, h, -⟩
      · exact h
      · omega
    refine ⟨c, ?_, Relation.ReflTransGen.refl⟩
    rcases TC.init_cases R hinit j with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h, hl]
  path4 _ _ _ j _ _ hst _ := by
    exfalso
    rcases TC.init_cases R hinit j with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at hst <;> simp at hst
  desigPar d hd := by
    exfalso
    have hst := hd.2.1
    rcases TC.init_cases R hinit d with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at hst <;> simp at hst
  desigPtr d hd := by
    exfalso
    have hst := hd.2.1
    rcases TC.init_cases R hinit d with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at hst <;> simp at hst
  exh3 j _ _ hst := by
    exfalso
    rcases TC.init_cases R hinit j with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at hst <;> simp at hst

/-! ## Shared helpers for round preservation -/

theorem cl_clamp_ptr (B : ℕ) (r : Reg) : (Reg.clamp B r).ptr = min r.ptr B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem cl_clamp_loop0 (B : ℕ) (r : Reg) : (Reg.clamp B r).loop0 = min r.loop0 B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem cl_clamp_tick (B : ℕ) (r : Reg) : (Reg.clamp B r).tick = min r.tick B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem cl_clamp_mode (B : ℕ) (r : Reg) : (Reg.clamp B r).mode = min r.mode B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem cl_clamp_head (B : ℕ) (r : Reg) : (Reg.clamp B r).head = min r.head B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem cl_clamp_dhead (B : ℕ) (r : Reg) : (Reg.clamp B r).dhead = min r.dhead B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem cl_clamp_dtgt (B : ℕ) (r : Reg) : (Reg.clamp B r).dtgt = min r.dtgt B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem cl_clamp_dmode (B : ℕ) (r : Reg) : (Reg.clamp B r).dmode = min r.dmode B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem cl_visited_mono {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {x : Fin n} (h : TC.Visited R t x) : TC.Visited R (t + 1) x := by
  obtain ⟨s, hs, j, h1, hp⟩ := h
  exact ⟨s, by omega, j, h1, hp⟩

theorem cl_exh_mono {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {x : Fin n} (h : CL.Exh R t x) : CL.Exh R (t + 1) x :=
  fun q hq => cl_visited_mono (h q hq)

theorem cl_probeOrder_congr (deg : ℕ) (revN : ℕ → ℕ) {r1 r2 : Reg}
    (hl : r1.loop0 = r2.loop0) (hp : r1.par = r2.par) (hpp : r1.pPort = r2.pPort) :
    probeOrder deg revN r1 = probeOrder deg revN r2 := by
  unfold probeOrder
  simp only [hl, hp, hpp]

theorem cl_uniq_mem_aux (l : List ℕ) : ∀ (acc : List ℕ) (x : ℕ), x ∈ acc ∨ x ∈ l →
    x ∈ l.foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) acc := by
  induction l with
  | nil => intro acc x hx; rcases hx with h | h; exact h; simp at h
  | cons y l ih =>
    intro acc x hx
    simp only [List.foldl]
    apply ih
    rcases hx with h | h
    · left
      split_ifs
      · exact h
      · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with rfl | h
      · left
        split_ifs with hc
        · simpa using hc
        · simp
      · right; exact h

theorem cl_mem_probeOrder (deg : ℕ) (revN : ℕ → ℕ) (r : Reg) (q : ℕ)
    (hq : q < deg) (hp : 0 < r.par → q ≠ r.pPort) : q ∈ probeOrder deg revN r := by
  unfold probeOrder uniq
  refine List.mem_filter.mpr ⟨?_, ?_⟩
  · apply cl_uniq_mem_aux
    right
    exact List.mem_append_right _ (List.mem_range.mpr hq)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne]
    refine ⟨hq, ?_⟩
    by_cases hpar : 0 < r.par
    · exact Or.inr (hp hpar)
    · exact Or.inl hpar

theorem cl_uniq_head_aux (l : List ℕ) : ∀ (a : ℕ) (acc : List ℕ),
    ∃ tail, l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) (a :: acc) =
      a :: tail := by
  induction l with
  | nil => intro a acc; exact ⟨acc, rfl⟩
  | cons y l ih =>
    intro a acc
    simp only [List.foldl]
    split_ifs
    · exact ih a acc
    · simpa [List.cons_append] using ih a (acc ++ [y])

theorem cl_probeOrder_head_zero (deg : ℕ) (revN : ℕ → ℕ) (r : Reg)
    (hl : r.loop0 = 1) (hd : 0 < deg) (hp : 0 < r.par → r.pPort ≠ 0) :
    (probeOrder deg revN r).getD 0 0 = 0 := by
  unfold probeOrder uniq
  have hpre : (if r.loop0 == 1 then [0, 1] else [0]) = [0, 1] := by simp [hl]
  rw [hpre]
  simp only [List.cons_append, List.foldl]
  have hstep1 : (if ([0] : List ℕ).contains 1 then [0] else [0] ++ [1]) = [0, 1] := rfl
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.nil_append, hstep1]
  obtain ⟨tail, htail⟩ := cl_uniq_head_aux
    ((List.range deg).filter (fun p => revN p == 0) ++ List.range deg) 0 [1]
  rw [htail]
  have hf : (decide (0 < deg) && !(decide (0 < r.par) && (0 == r.pPort))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨hd, by by_cases h : 0 < r.par; exact Or.inr (hp h).symm; exact Or.inl h⟩
  rw [List.filter_cons_of_pos (p := fun p => decide (p < deg) && !(decide (0 < r.par) && p == r.pPort)) hf]
  rfl

theorem cl_probeOrder_len_le (deg : ℕ) (revN : ℕ → ℕ) (r : Reg) :
    (probeOrder deg revN r).length ≤ deg := by
  classical
  have hsub : (probeOrder deg revN r).toFinset ⊆ Finset.range deg := by
    intro x hx
    have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact Finset.mem_range.mpr hmem.1
  calc (probeOrder deg revN r).length
      = (probeOrder deg revN r).toFinset.card :=
        (List.toFinset_card_of_nodup (TC.probeOrder_nodup deg revN r)).symm
    _ ≤ (Finset.range deg).card := Finset.card_le_card hsub
    _ = deg := Finset.card_range deg

theorem cl_nbr_eq_mvP {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (x : Fin n) (q : Fin D) : G.nbr x q = TC.mvP G x q.val := by
  simp [TC.mvP, toAct, stepTo, q.isLt]

theorem cl_stepMember_role_ne3 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h2 : me.role = 2) : (stepMember deg revN me os).role ≠ 3 := by
  have h := TC.bs_stepMember_role deg revN me os
  omega

/-- Every owner at round `t + 1` was already a tree agent at round `t`. -/
theorem cl_owner_tree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc) (c : Fin k)
    (h13 : (R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3) :
    TC.TreeAg R t c := by
  by_contra hn
  have htr : TC.TreeAg R (t + 1) c := TC.ts_tree_of_owner R (t + 1) c h13
  have hf := (TC.tree_fresh R hroot hinit ht hc c htr hn).1
  have h3 : (R.lt (t + 1) c).mem.data.val = 3 := by
    rcases h13 with h1 | h3
    · rcases hf.1 with h | h <;> omega
    · exact h3
  have h2 : (R.lt t c).mem.data.val = 2 := by
    have hne := hc.basic.2.1 c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    have hn1 : (R.lt t c).mem.data.val ≠ 1 := fun h => hn (Or.inl h)
    have hn3 : (R.lt t c).mem.data.val ≠ 3 := fun h => hn (Or.inr (Or.inl h))
    omega
  by_cases ha : c ∈ R.act t
  · obtain ⟨out, hst, -, hrol, -⟩ := TC.tk_bridge R t c ha (hc.basic.1 c) (hc.basic.2.1 c)
    have hrole : (viewOf (R.lt t c)).role = 2 := h2
    simp only [step, hrole] at hst
    have := cl_stepMember_role_ne3 (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) hrole
    rw [hst] at this
    omega
  · rw [(R.hidle t c ha).2] at h3
    omega

/-- The parent chain `CL.Up` starting at a tree agent is preserved for one round. -/
theorem cl_up_mono {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc) {a c : Fin k}
    (ha : TC.TreeAg R t a) (hup : CL.Up R t a c) : CL.Up R (t + 1) a c := by
  induction hup using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head x y hxy hrest ih =>
    have hpar := (TC.tree_keep R hroot hinit ht hc x ha).2.2.1
    have hpos : 0 < (decode (R.lt t x).reg).par := by omega
    obtain ⟨y', hy'l, hy'o, -, -⟩ := hc.tree.2.2.1 x ha hpos
    obtain rfl : y' = y := R.hlab (by omega)
    exact Relation.ReflTransGen.head (by rw [hpar]; exact hxy)
      (ih (TC.ts_tree_of_owner R t y' hy'o))

/-- Ranks of labels in a finite set cover `0, ..., card - 1`. -/
theorem cl_rank_surj {k : ℕ} (S : Finset (Fin k)) (f : Fin k → ℕ) (hf : Function.Injective f) :
    ∀ r < S.card, ∃ m ∈ S, (S.filter (fun j => f j < f m)).card = r :=
  MobilityMatters.Survey.Dispersion.Shared.rank_surj S f hf

open Classical in
/-- At any round `u` where all members stand at `pos u i` in stage `3` or `4` (not acked) with
mode `0` and head `lab o`, every index `idx` in `[ptr o, ptr o + G)` inside `probeOrder` is the
job of some member in `TC.msAt R u i`, and if `resolve` returns `some`, the target is visited. -/
theorem cl_probe_visited {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hC : TC.Cert R u home disc) (i o : Fin k)
    (hi : IsMember R u i)
    (hall : ∀ j, IsMember R u j → R.pos u j = R.pos u i ∧
      (decode (R.lt u j).reg).mode = 0 ∧ (decode (R.lt u j).reg).head = R.lab o ∧
      ((decode (R.lt u j).reg).stage = 3 ∨
        ((decode (R.lt u j).reg).stage = 4 ∧ ¬ TC.Acked R u j)))
    {idx : ℕ} (h1 : (decode (R.lt u o).reg).ptr ≤ idx)
    (h2 : idx < (decode (R.lt u o).reg).ptr + (Finset.univ.filter (fun j => IsMember R u j)).card)
    (h3 : idx < (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
      (decode (R.lt u o).reg)).length) :
    ∃ m ∈ TC.msAt R u i, m.r.job = idx + 1 ∧
      ((resolve (TC.msAt R u i) m).isSome = true →
        TC.Visited R u (CL.tgt R.G (home o) (decode (R.lt u o).reg) idx)) := by
  obtain ⟨m, hmS, hrank⟩ := cl_rank_surj (Finset.univ.filter (fun j => IsMember R u j)) R.lab
    R.hlab (idx - (decode (R.lt u o).reg).ptr) (by omega)
  rw [Finset.filter_filter] at hrank
  have hm : IsMember R u m := (Finset.mem_filter.mp hmS).2
  obtain ⟨hpm, hmm, hhm, hsm⟩ := hall m hm
  have hjob := (hC.jobx m o hm hmm (Or.inr (Or.inr hsm)) hhm.symm).1
  rw [hrank] at hjob
  have hjob' : (decode (R.lt u m).reg).job = idx + 1 := by
    have := hjob (by omega)
    omega
  have hmL : viewOf (R.lt u m) ∈ TC.msAt R u i := by
    rw [← Multiset.mem_coe]
    unfold TC.msAt
    rw [TC.ta_local_coe R u i isMem ((TC.isMem_viewOf _).mpr hi)]
    exact Multiset.mem_map.mpr ⟨m, Finset.mem_val.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hpm, (TC.isMem_viewOf _).mpr hm⟩), rfl⟩
  refine ⟨viewOf (R.lt u m), hmL, hjob', fun hres => ?_⟩
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hres
  have hperm := TC.ta_perm_all R u i hi (fun j hj => (hall j hj).1)
  have hA := TC.ta_anch R hC i
  rw [TC.resolve_perm hperm hA] at hl
  obtain ⟨b, hb13, -, hbh⟩ := (hC.probe m o hm hmm hsm (by omega) hhm.symm).2 l hl
  rw [hjob', Nat.add_sub_cancel] at hbh
  have hv := hC.homes.2.1 b hb13
  rw [hbh] at hv
  exact hv

/-- `TC.MsOk` holds at `TC.msAt R u i` when all members are in stage `3` or `4` (not acked) with
mode `0` and head `lab o`, and `home o = R.pos u i`. -/
theorem cl_msOk_at {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hC : TC.Cert R u home disc) (i o : Fin k)
    (hhome : home o = R.pos u i)
    (hall : ∀ j, IsMember R u j → R.pos u j = R.pos u i ∧
      (decode (R.lt u j).reg).mode = 0 ∧ (decode (R.lt u j).reg).head = R.lab o ∧
      ((decode (R.lt u j).reg).stage = 3 ∨
        ((decode (R.lt u j).reg).stage = 4 ∧ ¬ TC.Acked R u j))) :
    TC.MsOk (R.G.degree (R.pos u i)) (sh_revOf (R.G.rev (R.pos u i))) (viewOf (R.lt u o))
      (TC.msAt R u i) where
  lab a ha b hb hlab := by
    obtain ⟨ja, -, -, rfl⟩ := TC.ta_member_at R u i a ha
    obtain ⟨jb, -, -, rfl⟩ := TC.ta_member_at R u i b hb
    have h1 : (viewOf (R.lt u ja)).lab = R.lab ja := by simp [viewOf, R.label_eq]
    have h2 : (viewOf (R.lt u jb)).lab = R.lab jb := by simp [viewOf, R.label_eq]
    rw [h1, h2] at hlab
    rw [R.hlab hlab]
  anch := TC.ta_anch R hC i
  job a ha b hb hpos heq := by
    obtain ⟨ja, hja, -, rfl⟩ := TC.ta_member_at R u i a ha
    obtain ⟨jb, hjb, -, rfl⟩ := TC.ta_member_at R u i b hb
    rw [hC.jobs.1 ja jb hja hjb hpos heq]
  range a ha := by
    obtain ⟨ja, hja, -, rfl⟩ := TC.ta_member_at R u i a ha
    obtain ⟨-, hmm, hhm, hsm⟩ := hall ja hja
    have hjx := hC.jobx ja o hja hmm (Or.inr (Or.inr hsm)) hhm.symm
    change (decode (R.lt u ja).reg).job ≤
      (probeOrder (R.G.degree (R.pos u i)) (sh_revOf (R.G.rev (R.pos u i)))
        (decode (R.lt u o).reg)).length
    rw [← hhome]
    by_cases hlt : (decode (R.lt u o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R u j ∧ R.lab j < R.lab ja)).card <
        (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
          (decode (R.lt u o).reg)).length
    · have := hjx.1 hlt; omega
    · have := hjx.2 (by omega); omega

open Classical in
/-- Shared facts when a settled owner `c` triggers acknowledgement in `stepSettled`: the first
member `g0` in `grp` is a member `w` at `pos t c` in stage `4`, every member is at `pos t c` in
stage `4`, `card(members) = gsz w`, and `c`'s `decideDfs` over `grp` agrees with `w`'s over
`TC.msAt R t w`. -/
theorem cl_settled_ack_info {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc) (c : Fin k)
    (h1c : (R.lt t c).mem.data.val = 1) (g0 : View)
    (hg0 : ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
      (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab)).head? = some g0)
    (hdecs_len : (((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
      (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab)).filter
      (fun v => v.r.stage == 4)).length = g0.r.gsz)
    (htk : (decode (R.lt t c).reg).tick ≠ g0.r.dtgt) (hg04 : g0.r.stage = 4) :
    ∃ w, g0 = viewOf (R.lt t w) ∧ IsMember R t w ∧ (decode (R.lt t w).reg).stage = 4 ∧
      (decode (R.lt t w).reg).mode = 0 ∧ (decode (R.lt t w).reg).head = R.lab c ∧
      R.pos t w = R.pos t c ∧ (decode (R.lt t c).reg).tick ≠ (decode (R.lt t w).reg).dtgt ∧
      (∀ j, IsMember R t j → R.pos t j = R.pos t c ∧ (decode (R.lt t j).reg).stage = 4) ∧
      (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t w).reg).gsz ∧
      decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
        ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
          (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab))
        (decode (R.lt t w).reg).gsz =
      decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
        (TC.msAt R t w) (decode (R.lt t w).reg).gsz := by
  have hg0_mem := List.mem_of_head? hg0
  obtain ⟨hg0_os, hg0_p⟩ := List.mem_filter.mp hg0_mem
  obtain ⟨w, -, hwp, rfl⟩ := TC.tk_os_mem R t c g0 hg0_os
  simp only [Bool.and_eq_true, beq_iff_eq] at hg0_p
  have hw : IsMember R t w := (TC.isMem_viewOf _).mp hg0_p.1.1
  have hwm : (decode (R.lt t w).reg).mode = 0 := hg0_p.1.2
  have hwh : (decode (R.lt t w).reg).head = R.lab c := by
    simpa [viewOf, R.label_eq] using hg0_p.2
  have hna_w : ¬ TC.Acked R t w :=
    TC.ta_notAcked R t w c hwp.symm hwh.symm (Or.inl h1c) htk
  have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t w).reg).gsz := by
    rcases (hc.deck w hw hg04).1 hwm with h | h | h | h
    · exact (hc.count w ⟨hw, hg04, hwm, Or.inl h⟩).2 hna_w
    · exact (hc.count w ⟨hw, hg04, hwm, Or.inr (Or.inl h)⟩).2 hna_w
    · exact (hc.count w ⟨hw, hg04, hwm, Or.inr (Or.inr h)⟩).2 hna_w
    · exact hc.grp.2 w hw hg04 hwm h hna_w
  have hall4 : ∀ j, IsMember R t j → R.pos t j = R.pos t c ∧ (decode (R.lt t j).reg).stage = 4 := by
    have hsub : Finset.univ.filter (fun j => j ≠ c ∧ R.pos t j = R.pos t c ∧
        (((viewOf (R.lt t j)).r.stage == 4) &&
          (isMem (viewOf (R.lt t j)) && (viewOf (R.lt t j)).r.mode == 0 &&
            (viewOf (R.lt t j)).r.head == (viewOf (R.lt t c)).lab)) = true) ⊆
        Finset.univ.filter (fun j => IsMember R t j) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at ha ⊢
      exact (TC.isMem_viewOf _).mp ha.2.2.2.1.1
    have hlen_eq : (Finset.univ.filter (fun j => j ≠ c ∧ R.pos t j = R.pos t c ∧
        (((viewOf (R.lt t j)).r.stage == 4) &&
          (isMem (viewOf (R.lt t j)) && (viewOf (R.lt t j)).r.mode == 0 &&
            (viewOf (R.lt t j)).r.head == (viewOf (R.lt t c)).lab)) = true)).card =
        (decode (R.lt t w).reg).gsz := by
      have := congrArg Multiset.card (TC.coLights_filter (R.pos t) (R.lt t)
        (fun v => (v.r.stage == 4) &&
          (isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab)) c)
      rw [← TC.osOf_coe, ← TC.coe_filter, Multiset.coe_card, Multiset.card_map,
        Finset.card_val] at this
      rw [← this, ← List.filter_filter]
      exact hdecs_len
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hlen_eq])
    intro j hj
    have hjS := Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    simp only [Bool.and_eq_true, beq_iff_eq] at hjS
    exact ⟨hjS.2.2.1, hjS.2.2.2.1⟩
  have hgrp_ok : ∀ j, R.pos t j = R.pos t w →
      ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) →
      (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab c := by
    intro j _ hj
    obtain ⟨-, hj4⟩ := hall4 j hj
    obtain ⟨-, hjm, hjh, -⟩ := hc.group.2.1 w j hw hj hg04 hj4
    exact ⟨hjm.symm.trans hwm, hjh.symm.trans hwh⟩
  have hall_m : ∀ j, IsMember R t j → R.pos t j = R.pos t w ∧
      (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab c ∧
      ((decode (R.lt t j).reg).stage = 3 ∨
        ((decode (R.lt t j).reg).stage = 4 ∧ ¬ TC.Acked R t j)) := by
    intro j hj
    obtain ⟨hjp, hj4⟩ := hall4 j hj
    obtain ⟨hjm, hjh⟩ := hgrp_ok j (hjp.trans hwp.symm) hj
    have hdt : (decode (R.lt t j).reg).dtgt = (decode (R.lt t w).reg).dtgt := by
      have hag := hc.sync.1 w j hw hg04 hj hj4
      simp only [decRec, List.cons.injEq] at hag
      exact hag.2.2.2.1.symm
    exact ⟨hjp.trans hwp.symm, hjm, hjh, Or.inr ⟨hj4,
      TC.ta_notAcked R t j c hjp.symm hjh.symm (Or.inl h1c) (by rw [hdt]; exact htk)⟩⟩
  have hhome_c : home c = R.pos t c := (hc.tree.1 c h1c).symm
  have hmsOk : TC.MsOk (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
      ((viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).filter isMem) := by
    have h1 := cl_msOk_at R t hc w c (hhome_c.trans hwp.symm) hall_m
    rw [hwp] at h1
    exact h1
  have hagree := TC.ack_agree R t w c hwp.symm hw h1c hgrp_ok
    (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t w).reg).gsz hmsOk
  exact ⟨w, rfl, hw, hg04, hwm, hwh, hwp, htk, hall4, hcard, hagree⟩

/-! ## Pure step lemmas for `stepSettled` and `stepMember` -/

theorem cl_withDec_fields (r : Reg) (d : Dec) :
    (withDec r d).dkind = d.kind ∧ (withDec r d).dport = d.port ∧
    (withDec r d).dtgt = d.oreg.tick := ⟨rfl, rfl, rfl⟩

theorem cl_decideDfs_oreg_tick (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.tick = 1 - o.r.tick := by
  unfold decideDfs; dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem cl_execute_stage4_eq (me : View) (h4 : (execute me).reg.stage = 4) :
    execute me = ⟨me.role, me.r, none⟩ ∧ me.r.dkind = 6 := by
  unfold execute at h4 ⊢; dsimp only at h4 ⊢
  by_cases h1 : (me.r.dkind == 1) = true
  · simp [h1] at h4
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h4 ⊢
    by_cases h6 : (me.r.dkind == 6) = true
    · exact ⟨by simp [h6], by simpa using h6⟩
    · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h4
      split_ifs at h4 <;> simp [homeOnly, clearDec, clearScout] at h4

theorem cl_execute_stage4_dkind (me : View) (h4 : (execute me).reg.stage = 4) :
    (execute me).reg.dkind = 6 := by
  obtain ⟨heq, hk⟩ := cl_execute_stage4_eq me h4
  rw [heq]; exact hk

theorem cl_decideDfs_oreg_keep (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.stage = o.r.stage ∧
    (decideDfs deg revN o ms G).oreg.mode = o.r.mode ∧
    (decideDfs deg revN o ms G).oreg.head = o.r.head ∧
    (decideDfs deg revN o ms G).oreg.dkind = o.r.dkind ∧
    (decideDfs deg revN o ms G).oreg.dhead = o.r.dhead := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem cl_setS_plt (r : Reg) (i q : ℕ) :
    (setS r i q).ptr = r.ptr ∧ (setS r i q).loop0 = r.loop0 ∧ (setS r i q).tick = r.tick := by
  rcases i with _ | _ | _ | _ | _ | _ | _ <;> exact ⟨rfl, rfl, rfl⟩

theorem cl_walk_plt (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.ptr = me.r.ptr ∧
    (walk deg revN me os).reg.loop0 = me.r.loop0 ∧
    (walk deg revN me os).reg.tick = me.r.tick := by
  unfold walk
  dsimp only
  repeat' (first | split_ifs | split)
  all_goals simp [push, cl_setS_plt]

theorem cl_walk_stage_ne4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 2) : (walk deg revN me os).reg.stage ≠ 4 := by
  have h := (TC.ds_walk_ps deg revN me os hst).2
  omega

theorem cl_execute_plt (me : View) :
    (execute me).reg.ptr = me.r.ptr ∧
    (execute me).reg.loop0 = me.r.loop0 ∧
    (execute me).reg.tick = me.r.tick := by
  unfold execute
  dsimp only
  split_ifs <;> simp [homeOnly, clearDec, clearScout]

theorem cl_stepMember_owner_plt (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h3 : me.role = 3) (hlab0 : me.lab ≠ 0) (hne : ∀ v ∈ os, v.lab ≠ me.lab) :
    ((stepMember deg revN me os).reg.ptr = me.r.ptr ∧
      (stepMember deg revN me os).reg.loop0 = me.r.loop0 ∧
      (stepMember deg revN me os).reg.tick = me.r.tick) ∨
    (me.r.stage = 4 ∧ me.r.mode = 0 ∧ me.lab = me.r.head ∧
      (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz ∧
      me.r.tick ≠ me.r.dtgt ∧
      stepMember deg revN me os =
        ⟨3, (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg, none⟩) := by
  unfold stepMember
  dsimp only
  by_cases hst2 : (me.r.stage == 2) = true
  · simp only [hst2, ↓reduceIte]; exact Or.inl (cl_walk_plt deg revN me os)
  · simp only [hst2, Bool.false_eq_true, ↓reduceIte]
    by_cases hmo0 : (me.r.mode == 0) = true
    · simp only [hmo0, ↓reduceIte]
      split
      · split_ifs <;> exact Or.inl ⟨rfl, rfl, rfl⟩
      · split_ifs
        · exact Or.inl ⟨(cl_setS_plt _ _ _).1, (cl_setS_plt _ _ _).2.1, (cl_setS_plt _ _ _).2.2⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
      · rename_i o hst3 hown
        by_cases hcnt : ((((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length == me.r.gsz) = true
        · simp only [hcnt, ↓reduceIte]
          by_cases hd : ((decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind == 2 &&
              (me.lab + 1 == (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).new)) = true
          · exfalso
            simp only [Bool.and_eq_true, beq_iff_eq] at hd
            obtain ⟨y, hynew, hycase⟩ := TC.ds_decideDfs_new deg revN o ((me :: os).filter isMem) me.r.gsz hd.1
            rcases hycase with rfl | ⟨v, hv, hv2, hvlab⟩
            · omega
            · have hv' := (List.mem_filter.mp hv).1
              rcases List.mem_cons.mp hv' with rfl | hvos
              · omega
              · exact hne v hvos (by omega)
          · rw [if_neg hd]; exact Or.inl ⟨rfl, rfl, rfl⟩
        · rw [if_neg hcnt]; exact Or.inl ⟨rfl, rfl, rfl⟩
      · rename_i o hst4 _
        split_ifs with hack hex
        · right
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hack
          refine ⟨hst4, by simpa using hmo0, hack.1.1.1, hack.1.2, hack.2, ?_⟩
          rw [h3]
        · exact Or.inl (cl_execute_plt me)
        · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inl (cl_execute_plt me)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
    · simp only [hmo0, Bool.false_eq_true, ↓reduceIte]
      split
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · split
        · split_ifs <;> exact Or.inl ⟨rfl, rfl, rfl⟩
        · split_ifs
          · exact Or.inl (cl_execute_plt me)
          · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩

/-- Pure lemma: a role-2 member in stage 4, mode 0 never changes `ptr` in `stepMember`. -/
theorem cl_stepMember_desigF_ptr (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h2 : me.role = 2) (h4 : me.r.stage = 4) (hm0 : me.r.mode = 0) :
    (stepMember deg revN me os).reg.ptr = me.r.ptr := by
  dsimp only [stepMember]
  simp only [h4, hm0, beq_self_eq_true, ↓reduceIte, show (4 == 2) = false by decide,
    Bool.false_eq_true]
  cases (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with
  | none => exact (cl_execute_plt me).1
  | some o =>
    simp only [h2, show (2 == 3) = false by decide, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact (cl_execute_plt me).1
    · rfl

/-- Pure lemma: a member in stage 3, mode 0 never moves and keeps its role in `stepMember`. -/
theorem cl_stepMember_stage3_stay (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h3 : me.r.stage = 3) (hm0 : me.r.mode = 0) :
    (stepMember deg revN me os).move = none ∧ (stepMember deg revN me os).role = me.role := by
  dsimp only [stepMember]
  simp only [h3, hm0, beq_self_eq_true, ↓reduceIte, show (3 == 2) = false by decide,
    Bool.false_eq_true]
  cases (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with
  | none => exact ⟨rfl, rfl⟩
  | some o => simp only; split_ifs <;> exact ⟨rfl, rfl⟩

/-- Pure lemma: a member in stage 4, mode 0 that finds itself as owner with `tick ≠ dtgt` and
fewer than `gsz` members in stage 4 keeps its state and does not move. -/
theorem cl_stepMember_stage4_keep (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h4 : me.r.stage = 4) (hm0 : me.r.mode = 0)
    (hfind : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some me)
    (hlt : (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length < me.r.gsz)
    (htk : me.r.tick ≠ me.r.dtgt) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ := by
  unfold stepMember
  simp only [h4, hm0, beq_self_eq_true, ↓reduceIte, show (4 == 2) = false by decide, hfind,
    Bool.false_eq_true]
  split_ifs with ha hb
  · exfalso
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
    omega
  · exact absurd (by simpa using hb) htk
  · rfl

/-- Pure lemma: the 4 outcome branches of `decideDfs`, with clean membership/minimality facts. -/
theorem cl_decideDfs_branches (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    let d := decideDfs deg revN o ms G
    let order := probeOrder deg revN o.r
    -- Branch 1: loopFound
    (o.r.loop0 = 0 ∧
      (∃ m ∈ ms, 0 < m.r.job ∧ order.getD (m.r.job - 1) 0 = 0 ∧ resolve ms m = some o.lab) ∧
      d.oreg.loop0 = 1 ∧ d.oreg.ptr = 1 ∧ d.oreg.tick = 1 - o.r.tick) ∨
    -- Branch 2: unv = [], len ≤ ptr + G (kind 3 or 6)
    (order.length ≤ o.r.ptr + G ∧
      d.oreg.loop0 = o.r.loop0 ∧ d.oreg.ptr = o.r.ptr ∧ d.oreg.tick = 1 - o.r.tick) ∨
    -- Branch 3: unv = [], ptr + G < len (kind 1 batch)
    ((∀ m ∈ ms, 0 < m.r.job → (resolve ms m).isSome = true) ∧ o.r.ptr + G < order.length ∧
      d.oreg.loop0 = o.r.loop0 ∧ d.oreg.ptr = o.r.ptr + G ∧ d.oreg.tick = 1 - o.r.tick) ∨
    -- Branch 4: unv = i0 :: is (kind 2 forward)
    (∃ i, (∃ m ∈ ms, 0 < m.r.job ∧ resolve ms m = none ∧ i = m.r.job - 1) ∧
      (∀ m ∈ ms, 0 < m.r.job → m.r.job - 1 < i → (resolve ms m).isSome = true) ∧
      d.kind = 2 ∧ d.port = order.getD i 0 ∧
      d.oreg.loop0 = o.r.loop0 ∧ d.oreg.ptr = i + 1 ∧ d.oreg.tick = 1 - o.r.tick) := by
  dsimp only
  unfold decideDfs; dsimp only
  generalize hprobed : ms.filterMap (fun m => if 0 < m.r.job then some (m.r.job - 1, resolve ms m) else none) = probed
  by_cases hlf : (o.r.loop0 == 0 && probed.any (fun e => (probeOrder deg revN o.r).getD e.1 0 == 0 && e.2 == some o.lab)) = true
  · left
    rw [if_pos hlf]
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hlf
    obtain ⟨hl0, ⟨j_idx, res⟩, he, hp0, hres⟩ := hlf
    rw [← hprobed] at he
    obtain ⟨m, hm, hmeq⟩ := List.mem_filterMap.mp he
    split at hmeq
    · rename_i hjp
      cases hmeq
      refine ⟨hl0, ⟨m, hm, hjp, hp0, hres⟩, ?_, ?_, ?_⟩ <;> (split_ifs <;> rfl)
    · cases hmeq
  · rw [if_neg hlf]
    generalize hunv : (probed.filter (fun e => e.2.isNone)).map (·.1) = unv
    cases unv with
    | nil =>
      dsimp only
      by_cases hlen : (probeOrder deg revN o.r).length ≤ o.r.ptr + G
      · right; left
        rw [if_pos hlen]
        by_cases hpar : decide (0 < o.r.par) = true
        · rw [if_pos hpar]; exact ⟨hlen, rfl, rfl, rfl⟩
        · rw [if_neg hpar]; exact ⟨hlen, rfl, rfl, rfl⟩
      · right; right; left
        rw [if_neg hlen]
        refine ⟨fun m hm hjp => ?_, by omega, rfl, rfl, rfl⟩
        cases hr : resolve ms m with
        | some _ => rfl
        | none =>
          exfalso
          have hmem : m.r.job - 1 ∈ ((probed.filter (fun e => e.2.isNone)).map (·.1)) := by
            refine List.mem_map.mpr ⟨(m.r.job - 1, none), List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
            rw [← hprobed]
            refine List.mem_filterMap.mpr ⟨m, hm, ?_⟩
            rw [if_pos hjp, hr]
          rw [hunv] at hmem; cases hmem
    | cons i0 is =>
      right; right; right
      have key : ∀ x ∈ i0 :: is, is.foldl min i0 ≤ x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact TC.foldl_min_le_init is x
        · exact TC.foldl_min_le_mem is i0 _ h'
      refine ⟨is.foldl min i0, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
      · have hi_mem : is.foldl min i0 ∈ i0 :: is := by
          rcases TC.foldl_min_mem is i0 with h | h
          · rw [h]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ h
        rw [← hunv] at hi_mem
        obtain ⟨⟨j_i, res_i⟩, hji_f, hji_eq⟩ := List.mem_map.mp hi_mem
        obtain ⟨hji_p, hji_none⟩ := List.mem_filter.mp hji_f
        rw [← hprobed] at hji_p
        obtain ⟨m, hm, hmeq⟩ := List.mem_filterMap.mp hji_p
        split at hmeq
        · rename_i hjp
          cases hmeq
          exact ⟨m, hm, hjp, Option.isNone_iff_eq_none.mp hji_none, hji_eq.symm⟩
        · cases hmeq
      · intro m hm hjp hlt
        cases hr : resolve ms m with
        | some _ => rfl
        | none =>
          exfalso
          have hmem : m.r.job - 1 ∈ ((probed.filter (fun e => e.2.isNone)).map (·.1)) := by
            refine List.mem_map.mpr ⟨(m.r.job - 1, none), List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
            rw [← hprobed]
            refine List.mem_filterMap.mpr ⟨m, hm, ?_⟩
            rw [if_pos hjp, hr]
          rw [hunv] at hmem
          have := key _ hmem
          omega

/-! ## Clause 1: `CL.succ_desigPtr` -/

theorem CL.succ_desigPtr {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 t : ℕ}
    (H : CL.Hyp R t0 (t + 1)) (ht : t0 ≤ t) {home : Fin k → Fin n} {disc : Fin k → ℕ}
    (hc : TC.Cert R t home disc) (hi : CL.InvS R t home) :
    CL.DesigPtr R (t + 1) := by
  intro d hd
  by_cases htr : TC.TreeAg R t d
  · obtain ⟨hd', -, hreg⟩ := (TC.tree_keep R H.root H.init ht hc d htr).2.2.2.2.2.2.2 hd
    rw [hreg]
    exact hi.desigPtr d hd'
  · have ha : d ∈ R.act t := by
      by_contra hna
      have heq := (R.hidle t d hna).2
      have hd' : TC.DesigF R t d := by
        unfold TC.DesigF IsMember at hd ⊢
        rw [heq] at hd
        exact hd
      exact htr (Or.inr (Or.inr hd'))
    obtain ⟨out, hst, hreg, -, -⟩ := TC.tk_bridge R t d ha (hc.basic.1 d) (hc.basic.2.1 d)
    have h2 : (R.lt t d).mem.data.val = 2 := by
      have hne := hc.basic.2.1 d
      have hlt : (R.lt t d).mem.data.val < 4 := (R.lt t d).mem.data.isLt
      have hn1 : (R.lt t d).mem.data.val ≠ 1 := fun h => htr (Or.inl h)
      have hn3 : (R.lt t d).mem.data.val ≠ 3 := fun h => htr (Or.inr (Or.inl h))
      omega
    have hrole : (viewOf (R.lt t d)).role = 2 := h2
    simp only [step, hrole] at hst
    have hd4 : (decode (R.lt (t + 1) d).reg).stage = 4 := hd.2.1
    have hdk2 : (decode (R.lt (t + 1) d).reg).dkind = 2 := hd.2.2.1
    have hdn : (decode (R.lt (t + 1) d).reg).dnew = R.lab d + 1 := hd.2.2.2
    rw [hreg] at hd4 hdk2 hdn ⊢
    simp only [finish, sh_stage_clamp, TC.bs_clamp_dkind, TC.bs_clamp_dnew, cl_clamp_ptr] at hd4 hdk2 hdn ⊢
    have hlabk := R.hlabk d
    have h4' : out.reg.stage = 4 := by omega
    have hk2' : out.reg.dkind = 2 := by omega
    have hn' : out.reg.dnew = R.lab d + 1 := by omega
    have hnd : ¬ ((decode (R.lt t d).reg).stage = 4 ∧
        (decode (R.lt t d).reg).dkind = 2 ∧
        (decode (R.lt t d).reg).dnew = R.lab d + 1) :=
      fun h => htr (Or.inr (Or.inr ⟨Or.inl h2, h.1, h.2.1, h.2.2⟩))
    have hptr0 : out.reg.ptr = 0 := by
      unfold stepMember at hst; dsimp only at hst
      by_cases hst2 : ((viewOf (R.lt t d)).r.stage == 2) = true
      · simp only [hst2, ↓reduceIte] at hst
        rw [← hst] at h4'
        exact absurd h4' (cl_walk_stage_ne4 _ _ _ _ (by simpa using hst2))
      · simp only [hst2, Bool.false_eq_true, ↓reduceIte] at hst
        by_cases hmo0 : ((viewOf (R.lt t d)).r.mode == 0) = true
        · simp only [hmo0, ↓reduceIte] at hst
          split at hst
          · rename_i _ hst0 _; split_ifs at hst <;> (rw [← hst] at h4'; simp [hst0] at h4')
          · rename_i _ hst1; split_ifs at hst <;> (rw [← hst] at h4'; simp [TC.ds_setS_stage, hst1] at h4')
          · rename_i o hst3 hown
            by_cases hcnt : ((((viewOf (R.lt t d) :: sh_osOf (coLights (R.pos t) (R.lt t) d)).filter isMem).filter
                (fun v => [3, 4].contains v.r.stage)).length == (viewOf (R.lt t d)).r.gsz) = true
            · simp only [hcnt, ↓reduceIte] at hst
              by_cases hdes : ((decideDfs (R.G.degree (R.pos t d)) (sh_revOf (R.G.rev (R.pos t d))) o
                  ((viewOf (R.lt t d) :: sh_osOf (coLights (R.pos t) (R.lt t) d)).filter isMem)
                  (viewOf (R.lt t d)).r.gsz).kind == 2 &&
                  ((viewOf (R.lt t d)).lab + 1 == (decideDfs (R.G.degree (R.pos t d)) (sh_revOf (R.G.rev (R.pos t d))) o
                  ((viewOf (R.lt t d) :: sh_osOf (coLights (R.pos t) (R.lt t) d)).filter isMem)
                  (viewOf (R.lt t d)).r.gsz).new)) = true
              · simp only [hdes, ↓reduceIte] at hst; rw [← hst]
              · simp only [hdes, Bool.false_eq_true, ↓reduceIte] at hst
                exfalso
                rw [← hst] at hk2' hn'
                simp only [withDec] at hk2' hn'
                have hvl : (viewOf (R.lt t d)).lab = R.lab d := by simp [viewOf, R.label_eq]
                simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hdes
                exact hdes hk2' (by rw [hvl]; exact hn'.symm)
            · simp only [hcnt, Bool.false_eq_true, ↓reduceIte] at hst
              rw [← hst] at h4'; simp [hst3] at h4'
          · rename_i o hst4 _
            split_ifs at hst with hack hex
            · simp only [Bool.and_eq_true, beq_iff_eq] at hack; omega
            · rw [← hst] at h4' hk2'
              have := cl_execute_stage4_dkind _ h4'; omega
            · rw [← hst] at hk2' hn'; exact absurd ⟨hst4, hk2', hn'⟩ hnd
          · rw [← hst] at h4' hk2'
            have := cl_execute_stage4_dkind _ h4'; omega
          · rw [← hst] at h4' hk2' hn'; exact absurd ⟨h4', hk2', hn'⟩ hnd
        · simp only [hmo0, Bool.false_eq_true, ↓reduceIte] at hst
          split at hst
          · rw [← hst] at h4' hk2' hn'; exact absurd ⟨h4', hk2', hn'⟩ hnd
          · rename_i o _
            split at hst
            · rename_i hst0
              split_ifs at hst
              · exfalso
                rw [← hst] at hk2'; simp only [withDec] at hk2'
                have hret := TC.ds_decideRet_kind o ((viewOf (R.lt t d) ::
                  sh_osOf (coLights (R.pos t) (R.lt t) d)).filter isMem)
                  (viewOf (R.lt t d)).r.mode (viewOf (R.lt t d)).r.carry (viewOf (R.lt t d)).r.gsz
                omega
              · rw [← hst] at h4'; simp [hst0] at h4'
            · rename_i hst4
              split_ifs at hst
              · rw [← hst] at h4' hk2'
                have := cl_execute_stage4_dkind _ h4'; omega
              · rw [← hst] at hk2' hn'; exact absurd ⟨hst4, hk2', hn'⟩ hnd
            · rw [← hst] at h4' hk2' hn'; exact absurd ⟨h4', hk2', hn'⟩ hnd
    simp [hptr0]

/-! ## Clause 2: `CL.succ_ptr` -/

set_option maxHeartbeats 800000 in
open Classical in
/-- Helper for the owner acknowledgement case of `CL.succ_ptr` (shared between `stepSettled` and
travelling-owner `stepMember`): given an owner `c` at `t` acknowledging with `d = decideDfs ...`,
every `idx < ptr_{t+1} c` satisfies `CL.PtrS`. -/
theorem cl_ptr_ack_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 t : ℕ}
    (H : CL.Hyp R t0 (t + 1)) (ht : t0 ≤ t) {home : Fin k → Fin n} {disc : Fin k → ℕ}
    (hc : TC.Cert R t home disc) (hi : CL.InvS R t home)
    (c w : Fin k) (hc13 : (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3)
    (hhome_c : home c = R.pos t c)
    (hw : IsMember R t w) (hw4 : (decode (R.lt t w).reg).stage = 4)
    (hwm : (decode (R.lt t w).reg).mode = 0) (hwh : (decode (R.lt t w).reg).head = R.lab c)
    (hwp : R.pos t w = R.pos t c) (htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t w).reg).dtgt)
    (hall4 : ∀ j, IsMember R t j → R.pos t j = R.pos t c ∧ (decode (R.lt t j).reg).stage = 4)
    (hcard : (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t w).reg).gsz)
    (hd_eq : (decode (R.lt (t + 1) c).reg).ptr =
        min (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz).oreg.ptr (k + D + 8) ∧
      (decode (R.lt (t + 1) c).reg).loop0 =
        min (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz).oreg.loop0 (k + D + 8) ∧
      (decode (R.lt (t + 1) c).reg).tick =
        min (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz).oreg.tick (k + D + 8))
    {idx : ℕ} (h1 : idx < (decode (R.lt (t + 1) c).reg).ptr)
    (h2 : idx < (probeOrder (R.G.degree (TC.nextHome R (t + 1) home c))
      (sh_revOf (R.G.rev (TC.nextHome R (t + 1) home c))) (decode (R.lt (t + 1) c).reg)).length) :
    TC.Visited R (t + 1) (CL.tgt R.G (TC.nextHome R (t + 1) home c) (decode (R.lt (t + 1) c).reg) idx) ∨
      ((∃ d, TC.DesigF R (t + 1) d ∧
          TC.nextHome R (t + 1) home d =
            CL.tgt R.G (TC.nextHome R (t + 1) home c) (decode (R.lt (t + 1) c).reg) idx ∧
          idx + 1 = (decode (R.lt (t + 1) c).reg).ptr ∧ (decode (R.lt (t + 1) d).reg).head = R.lab c ∧
          (decode (R.lt (t + 1) d).reg).dtgt = (decode (R.lt (t + 1) c).reg).tick) ∧
        ∀ j, IsMember R (t + 1) j →
          (decode (R.lt (t + 1) j).reg).stage = 0 ∨ (decode (R.lt (t + 1) j).reg).stage = 4) := by
  have hc' := TC.cert_succ R H.root H.init ht hc
  have hkeep := TC.tree_keep R H.root H.init ht hc c (TC.ts_tree_of_owner R t c hc13)
  have hnh : TC.nextHome R (t + 1) home c = home c := hkeep.2.2.2.2.2.2.1
  have hpar_eq : (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par := hkeep.2.2.1
  have hpp_eq : (decode (R.lt (t + 1) c).reg).pPort = (decode (R.lt t c).reg).pPort := hkeep.2.2.2.2.1
  rw [hnh] at h2 ⊢
  -- Every member at t is at pos t c, stage 4, mode 0, head = lab c, not Acked
  have hall : ∀ j, IsMember R t j → R.pos t j = R.pos t w ∧
      (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab c ∧
      ((decode (R.lt t j).reg).stage = 3 ∨
        ((decode (R.lt t j).reg).stage = 4 ∧ ¬ TC.Acked R t j)) := by
    intro j hj
    obtain ⟨hjp, hj4⟩ := hall4 j hj
    obtain ⟨-, hjm, hjh, -⟩ := hc.group.2.1 w j hw hj hw4 hj4
    have hdt : (decode (R.lt t j).reg).dtgt = (decode (R.lt t w).reg).dtgt := by
      have hag := hc.sync.1 w j hw hw4 hj hj4
      simp only [decRec, List.cons.injEq] at hag
      exact hag.2.2.2.1.symm
    have hna : ¬ TC.Acked R t j :=
      TC.ta_notAcked R t j c (by rw [hjp]) (by rw [← hjh, hwh])
        (hc13.elim Or.inl (fun h3 => Or.inr (Or.inr h3))) (by rw [hdt]; exact htk)
    exact ⟨hjp.trans hwp.symm, hjm.symm.trans hwm, hjh.symm.trans hwh, Or.inr ⟨hj4, hna⟩⟩
  -- Every old index < ptr_t c is already Visited at t (because tick_t c != dtgt of every member)
  have hold : ∀ j, j < (decode (R.lt t c).reg).ptr →
      j < (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
        (decode (R.lt t c).reg)).length →
      TC.Visited R (t + 1) (CL.tgt R.G (home c) (decode (R.lt t c).reg) j) := by
    intro j hj1 hj2
    rcases hi.ptr c hc13 j hj1 hj2 with hv | ⟨⟨d, hd, -, -, -, hdt⟩, -⟩
    · exact cl_visited_mono hv
    · exfalso
      have hag := hc.sync.1 w d hw hw4 hd.1 hd.2.1
      simp only [decRec, List.cons.injEq] at hag
      omega
  -- w's record at t equals withDec (decideDfs ... (msAt R t w) G)
  have hrec_w : decode (R.lt t w).reg = withDec (decode (R.lt t w).reg)
      (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz) := by
    rw [← hwp]
    exact hc.recd.2 w c hw hw4 hwm hwp.symm hwh.symm
      (hc13.elim Or.inl (fun h3 => Or.inr (Or.inr h3))) htk
  have hsc : ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t c; rw [hc.basic.1 c] at this; exact this
  have hloop_le : (decode (R.lt t c).reg).loop0 ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have hptr_le : (decode (R.lt t c).reg).ptr ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  -- Split using the pure 4-branch lemma `cl_decideDfs_branches`
  rcases cl_decideDfs_branches (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz with
      ⟨-, ⟨m, hm_ms, hjob_pos, hp0, hres_eq⟩, hd_loop, hd_ptr, -⟩ |
      ⟨-, hd_loop, hd_ptr, -⟩ |
      ⟨hall_some, hlt_len, hd_loop, hd_ptr, -⟩ |
      ⟨i, ⟨mi, hmi_ms, hmi_pos, hmi_none, hi_eq⟩, hlt_some, hdk2, hdport, hd_loop, hd_ptr, hd_tk⟩
  · -- Branch 1: loopFound = true
    have hptr1 : (decode (R.lt (t + 1) c).reg).ptr = 1 := by rw [hd_eq.1, hd_ptr]; omega
    have hloop1 : (decode (R.lt (t + 1) c).reg).loop0 = 1 := by rw [hd_eq.2.1, hd_loop]; omega
    have hidx0 : idx = 0 := by omega
    subst hidx0
    obtain ⟨jm, hjm, -, rfl⟩ := TC.ta_member_at R t w m hm_ms
    obtain ⟨-, hjmm, hjmh, hjms⟩ := hall jm hjm
    have hjpos : 0 < (decode (R.lt t jm).reg).job := hjob_pos
    have hjx : (decode (R.lt t jm).reg).job ≤
        (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
          (decode (R.lt t c).reg)).length := by
      have hms := (cl_msOk_at R t hc w c (hhome_c.trans hwp.symm) hall).range (viewOf (R.lt t jm)) hm_ms
      rw [hwp, ← hhome_c] at hms
      exact hms
    have hp0' : (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
        (decode (R.lt t c).reg)).getD ((decode (R.lt t jm).reg).job - 1) 0 = 0 := by
      rw [hhome_c]; exact hp0
    have h0mem : 0 ∈ probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
        (decode (R.lt t c).reg) := by
      have hget := hp0'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hget
      simp only [Option.getD_some] at hget
      rw [← hget]
      exact List.getElem_mem _
    have h0filt := (List.mem_filter.mp h0mem).2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at h0filt
    have hhd0 : (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
        (decode (R.lt (t + 1) c).reg)).getD 0 0 = 0 :=
      cl_probeOrder_head_zero _ _ _ hloop1 h0filt.1 (fun hpar => by
        rw [hpar_eq] at hpar; rw [hpp_eq]
        rcases h0filt.2 with h | h; exact absurd hpar h; exact Ne.symm h)
    have hperm := TC.ta_perm_all R t w hw (fun j hj => (hall j hj).1)
    have hA := TC.ta_anch R hc w
    have hres_all : resolve (TC.allMs R t) (viewOf (R.lt t jm)) = some (R.lab c) := by
      rw [← TC.resolve_perm hperm hA]
      simpa [viewOf, R.label_eq] using hres_eq
    obtain ⟨b, hb13, -, hbh⟩ := (hc.probe jm c hjm hjmm hjms hjpos hjmh.symm).2 (R.lab c) hres_all
    left
    unfold CL.tgt
    rw [hp0'] at hbh
    rw [hhd0, ← hbh]
    exact cl_visited_mono (hc.homes.2.1 b hb13)
  · -- Branch 2: unv = [], len ≤ ptr + G (kind 3 or kind 6): ptr and loop0 unchanged!
    have hloop_eq : (decode (R.lt (t + 1) c).reg).loop0 = (decode (R.lt t c).reg).loop0 := by
      rw [hd_eq.2.1, hd_loop]; exact Nat.min_eq_left hloop_le
    have hptr_eq : (decode (R.lt (t + 1) c).reg).ptr = (decode (R.lt t c).reg).ptr := by
      rw [hd_eq.1, hd_ptr]; exact Nat.min_eq_left hptr_le
    have hpo := cl_probeOrder_congr (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
      hloop_eq hpar_eq hpp_eq
    left
    unfold CL.tgt
    rw [hpo]
    exact hold idx (by omega) (by rw [← hpo]; exact h2)
  · -- Branch 3: unv = [], ptr + G < len (kind 1 batch): ptr := ptr + G, loop0 unchanged!
    have hloop_eq : (decode (R.lt (t + 1) c).reg).loop0 = (decode (R.lt t c).reg).loop0 := by
      rw [hd_eq.2.1, hd_loop]; exact Nat.min_eq_left hloop_le
    have hpo := cl_probeOrder_congr (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
      hloop_eq hpar_eq hpp_eq
    have hlen_le : (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (decode (R.lt t c).reg)).length ≤ D :=
      (cl_probeOrder_len_le _ _ _).trans (R.G.degree_le _)
    have hlt_len' : (decode (R.lt t c).reg).ptr + (decode (R.lt t w).reg).gsz <
        (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (decode (R.lt t c).reg)).length := hlt_len
    have hptr_eq : (decode (R.lt (t + 1) c).reg).ptr =
        (decode (R.lt t c).reg).ptr + (decode (R.lt t w).reg).gsz := by
      rw [hd_eq.1, hd_ptr]; change min ((decode (R.lt t c).reg).ptr + (decode (R.lt t w).reg).gsz) _ = _
      omega
    have h2' : idx < (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
        (decode (R.lt t c).reg)).length := by rw [← hpo]; exact h2
    left
    unfold CL.tgt
    rw [hpo]
    by_cases hlt : idx < (decode (R.lt t c).reg).ptr
    · exact hold idx hlt h2'
    · obtain ⟨m, hm_ms, hmjob, hmv⟩ := cl_probe_visited R t hc w c hw hall
        (by omega) (by rw [hcard]; omega) h2'
      exact cl_visited_mono (hmv (hall_some m hm_ms (by omega)))
  · -- Branch 4: unv = i0 :: is (kind 2 forward): ptr := i + 1, loop0 unchanged!
    have hloop_eq : (decode (R.lt (t + 1) c).reg).loop0 = (decode (R.lt t c).reg).loop0 := by
      rw [hd_eq.2.1, hd_loop]; exact Nat.min_eq_left hloop_le
    have hpo := cl_probeOrder_congr (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
      hloop_eq hpar_eq hpp_eq
    have h2' : idx < (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
        (decode (R.lt t c).reg)).length := by rw [← hpo]; exact h2
    obtain ⟨jmi, hjmi, -, rfl⟩ := TC.ta_member_at R t w mi hmi_ms
    obtain ⟨-, hjmim, hjmih, hjmis⟩ := hall jmi hjmi
    have hmi_pos' : 0 < (decode (R.lt t jmi).reg).job := hmi_pos
    have hi_eq' : i = (decode (R.lt t jmi).reg).job - 1 := hi_eq
    have hi_lt_len : i < (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
        (decode (R.lt t c).reg)).length := by
      have hms := (cl_msOk_at R t hc w c (hhome_c.trans hwp.symm) hall).range
        (viewOf (R.lt t jmi)) hmi_ms
      rw [hwp, ← hhome_c] at hms
      have hms' : (decode (R.lt t jmi).reg).job ≤
          (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
            (decode (R.lt t c).reg)).length := hms
      omega
    have hi_lt_G : i < (decode (R.lt t c).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R t j)).card := by
      have hjx := (hc.jobx jmi c hjmi hjmim (Or.inr (Or.inr hjmis)) hjmih.symm).1
      by_cases hlt' : (decode (R.lt t c).reg).ptr +
          (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab jmi)).card <
          (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
            (decode (R.lt t c).reg)).length
      · have hjeq := hjx hlt'
        have hsub : (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab jmi)).card <
            (Finset.univ.filter (fun j => IsMember R t j)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha => by
            simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩, fun he => by
            have : jmi ∈ Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab jmi) := by
              rw [he]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjmi⟩
            exact lt_irrefl _ (Finset.mem_filter.mp this).2.2⟩)
        omega
      · have h0 := (hc.jobx jmi c hjmi hjmim (Or.inr (Or.inr hjmis)) hjmih.symm).2 (by omega)
        omega
    have hlen_le : (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
        (decode (R.lt t c).reg)).length ≤ D :=
      (cl_probeOrder_len_le _ _ _).trans (R.G.degree_le _)
    have hptr_eq : (decode (R.lt (t + 1) c).reg).ptr = i + 1 := by
      rw [hd_eq.1, hd_ptr]; omega
    have htk_eq : (decode (R.lt (t + 1) c).reg).tick = 1 - (decode (R.lt t c).reg).tick := by
      rw [hd_eq.2.2, hd_tk]; change min (1 - (decode (R.lt t c).reg).tick) _ = _; omega
    by_cases hlt_ptr : idx < (decode (R.lt t c).reg).ptr
    · left
      unfold CL.tgt; rw [hpo]
      exact hold idx hlt_ptr h2'
    · by_cases hlt_i : idx < i
      · left
        unfold CL.tgt; rw [hpo]
        obtain ⟨m, hm_ms, hmjob, hmv⟩ := cl_probe_visited R t hc w c hw hall
          (by omega) (by omega) h2'
        exact cl_visited_mono (hmv (hlt_some m hm_ms (by omega) (by omega)))
      · have hidx_eq : i = idx := by omega
        subst hidx_eq
        have hwk2 : (decode (R.lt t w).reg).dkind = 2 := by
          have h1 := congrArg Reg.dkind hrec_w
          rw [(cl_withDec_fields _ _).1] at h1
          exact h1.trans hdk2
        have hwport : (decode (R.lt t w).reg).dport =
            (probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
              (decode (R.lt t c).reg)).getD i 0 := by
          have h1 := congrArg Reg.dport hrec_w
          rw [(cl_withDec_fields _ _).2.1] at h1
          have h2' := h1.trans hdport
          rw [hhome_c]; exact h2'
        have hwdtgt : (decode (R.lt t w).reg).dtgt = 1 - (decode (R.lt t c).reg).tick := by
          have h1 := congrArg Reg.dtgt hrec_w
          rw [(cl_withDec_fields _ _).2.2] at h1
          exact h1.trans hd_tk
        obtain ⟨d, hdl, -, hd_case⟩ := hc.mode.2.2.1 w hw hwm hw4 (Or.inl hwk2)
        have hdt : TC.TreeAg R t d ∧ home d = CL.tgt R.G (home c) (decode (R.lt t c).reg) i := by
          rcases hd_case with ⟨htr, hhd⟩ | ⟨-, hd2, hd3, -⟩
          · exact ⟨htr, by rw [hhd, hwp, ← hhome_c, hwport]; rfl⟩
          · exfalso; have := (hall4 d (Or.inl hd2)).2; omega
        have hunvis : ¬ TC.Visited R t (CL.tgt R.G (home c) (decode (R.lt t c).reg) i) := by
          have hperm := TC.ta_perm_all R t w hw (fun j hj => (hall j hj).1)
          have hA := TC.ta_anch R hc w
          have hres_all : resolve (TC.allMs R t) (viewOf (R.lt t jmi)) = none := by
            rw [← TC.resolve_perm hperm hA]; exact hmi_none
          have := (hc.probe jmi c hjmi hjmim hjmis hmi_pos' hjmih.symm).1 hres_all
          rw [← hi_eq'] at this; exact this
        have hd_df : TC.DesigF R t d := by
          rcases hdt.1 with h1 | h3 | hdf
          · exact absurd (hdt.2 ▸ hc.homes.2.1 d (Or.inl h1)) hunvis
          · exact absurd (hdt.2 ▸ hc.homes.2.1 d (Or.inr h3)) hunvis
          · exact hdf
        have hd_keep := TC.tree_keep R H.root H.init ht hc d hdt.1
        by_cases hdf' : TC.DesigF R (t + 1) d
        · right
          have hd_reg := (hd_keep.2.2.2.2.2.2.2 hdf').2.2
          have hd_nh := hd_keep.2.2.2.2.2.2.1
          have hd_hd : (decode (R.lt (t + 1) d).reg).head = R.lab c := by
            rw [hd_reg]; exact (hall d hd_df.1).2.2.1
          have hd_dtgt : (decode (R.lt (t + 1) d).reg).dtgt = (decode (R.lt (t + 1) c).reg).tick := by
            rw [hd_reg, htk_eq, ← hwdtgt]
            have hag := hc.sync.1 w d hw hw4 hd_df.1 hd_df.2.1
            simp only [decRec, List.cons.injEq] at hag
            exact hag.2.2.2.1.symm
          refine ⟨⟨d, hdf', ?_, by omega, hd_hd, hd_dtgt⟩, fun j hj => ?_⟩
          · unfold CL.tgt; rw [hd_nh, hpo]; exact hdt.2
          · by_cases hj4 : (decode (R.lt (t + 1) j).reg).stage = 4
            · exact Or.inr hj4
            · left
              have hdm' : (decode (R.lt (t + 1) d).reg).mode = 0 :=
                hc'.dsync.1 d hdf'.1 hdf'.2.1 (Or.inr (Or.inl hdf'.2.2.1))
              have hack' : TC.Acked R (t + 1) d := by
                intro o _ hol _
                obtain rfl : o = c := R.hlab (hol.trans hd_hd)
                exact hd_dtgt.symm
              exact (hc'.dsync.2 d ⟨hdf'.1, hdf'.2.1, hdm', Or.inr (Or.inl hdf'.2.2.1)⟩
                hack' j hj hj4).1
        · left
          have hd13 : (R.lt (t + 1) d).mem.data.val = 1 ∨ (R.lt (t + 1) d).mem.data.val = 3 := by
            rcases hd_keep.1 with h1 | h3 | hdf''
            · exact Or.inl h1
            · exact Or.inr h3
            · exact absurd hdf'' hdf'
          have hv := hc'.homes.2.1 d hd13
          rw [hd_keep.2.2.2.2.2.2.1, hdt.2] at hv
          unfold CL.tgt; rw [hpo]; exact hv

/-- One round keeps the `ptr` clause (batch `ptr += G`, loop found `ptr := 1`, forward
acknowledgement `ptr := i + 1` with the designated target pending, travelling owner). -/
theorem CL.succ_ptr {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 t : ℕ}
    (H : CL.Hyp R t0 (t + 1)) (ht : t0 ≤ t) {home : Fin k → Fin n} {disc : Fin k → ℕ}
    (hc : TC.Cert R t home disc) (hi : CL.InvS R t home) :
    CL.PtrS R (t + 1) (TC.nextHome R (t + 1) home) := by
  classical
  have hc' := TC.cert_succ R H.root H.init ht hc
  intro c hc13' idx h1 h2
  have htr : TC.TreeAg R t c := cl_owner_tree R H.root H.init ht hc c hc13'
  have hkeep := TC.tree_keep R H.root H.init ht hc c htr
  have hnh : TC.nextHome R (t + 1) home c = home c := hkeep.2.2.2.2.2.2.1
  have hpar_eq : (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par := hkeep.2.2.1
  have hpp_eq : (decode (R.lt (t + 1) c).reg).pPort = (decode (R.lt t c).reg).pPort := hkeep.2.2.2.2.1
  by_cases hc13 : (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3
  swap
  · exfalso
    have hdf_t : TC.DesigF R t c := by
      rcases htr with h1 | h3 | hdf
      · exact absurd (Or.inl h1) hc13
      · exact absurd (Or.inr h3) hc13
      · exact hdf
    have hptr0 : (decode (R.lt t c).reg).ptr = 0 := hi.desigPtr c hdf_t
    have hptr0' : (decode (R.lt (t + 1) c).reg).ptr = 0 := by
      by_cases ha : c ∈ R.act t
      · obtain ⟨out, hst, hreg, -, -⟩ := TC.tk_bridge R t c ha (hc.basic.1 c) (hc.basic.2.1 c)
        have h2t : (R.lt t c).mem.data.val = 2 := by
          rcases hdf_t.1 with h | h; exact h; exact absurd (Or.inr h) hc13
        have hrole : (viewOf (R.lt t c)).role = 2 := h2t
        have hplt : out.reg.ptr = (decode (R.lt t c).reg).ptr := by
          simp only [step, hrole] at hst
          rw [← hst]
          exact cl_stepMember_desigF_ptr (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
            (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) hrole hdf_t.2.1
            (hc.dsync.1 c hdf_t.1 hdf_t.2.1 (Or.inr (Or.inl hdf_t.2.2.1)))
        rw [hreg]; simp [finish, cl_clamp_ptr, hplt, hptr0]
      · rw [(R.hidle t c ha).2]; exact hptr0
    omega
  · have hkeep_case : (decode (R.lt (t + 1) c).reg).ptr = (decode (R.lt t c).reg).ptr →
        (decode (R.lt (t + 1) c).reg).loop0 = (decode (R.lt t c).reg).loop0 →
        (decode (R.lt (t + 1) c).reg).tick = (decode (R.lt t c).reg).tick →
        TC.Visited R (t + 1) (CL.tgt R.G (TC.nextHome R (t + 1) home c) (decode (R.lt (t + 1) c).reg) idx) ∨
          ((∃ d, TC.DesigF R (t + 1) d ∧
              TC.nextHome R (t + 1) home d =
                CL.tgt R.G (TC.nextHome R (t + 1) home c) (decode (R.lt (t + 1) c).reg) idx ∧
              idx + 1 = (decode (R.lt (t + 1) c).reg).ptr ∧ (decode (R.lt (t + 1) d).reg).head = R.lab c ∧
              (decode (R.lt (t + 1) d).reg).dtgt = (decode (R.lt (t + 1) c).reg).tick) ∧
            ∀ j, IsMember R (t + 1) j →
              (decode (R.lt (t + 1) j).reg).stage = 0 ∨ (decode (R.lt (t + 1) j).reg).stage = 4) := by
      intro hptr hloop htick
      have hpo := cl_probeOrder_congr (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
        hloop hpar_eq hpp_eq
      rw [hnh] at h2 ⊢
      rcases hi.ptr c hc13 idx (by omega) (by rw [← hpo]; exact h2) with hv | ⟨⟨d, hd, hhd, hi1, hdh, hdt⟩, -⟩
      · left; unfold CL.tgt; rw [hpo]; exact cl_visited_mono hv
      · have hd_keep := TC.tree_keep R H.root H.init ht hc d (Or.inr (Or.inr hd))
        by_cases hdf' : TC.DesigF R (t + 1) d
        · right
          have hd_reg := (hd_keep.2.2.2.2.2.2.2 hdf').2.2
          have hd_hd : (decode (R.lt (t + 1) d).reg).head = R.lab c := by rw [hd_reg]; exact hdh
          have hd_dt : (decode (R.lt (t + 1) d).reg).dtgt = (decode (R.lt (t + 1) c).reg).tick := by
            rw [hd_reg, htick]; exact hdt
          refine ⟨⟨d, hdf', ?_, by omega, hd_hd, hd_dt⟩, fun j hj => ?_⟩
          · unfold CL.tgt; rw [hd_keep.2.2.2.2.2.2.1, hpo]; exact hhd
          · by_cases hj4 : (decode (R.lt (t + 1) j).reg).stage = 4
            · exact Or.inr hj4
            · left
              have hdm' : (decode (R.lt (t + 1) d).reg).mode = 0 :=
                hc'.dsync.1 d hdf'.1 hdf'.2.1 (Or.inr (Or.inl hdf'.2.2.1))
              have hack' : TC.Acked R (t + 1) d := by
                intro o _ hol _
                obtain rfl : o = c := R.hlab (hol.trans hd_hd)
                exact hd_dt.symm
              exact (hc'.dsync.2 d ⟨hdf'.1, hdf'.2.1, hdm', Or.inr (Or.inl hdf'.2.2.1)⟩
                hack' j hj hj4).1
        · left
          have hd13 : (R.lt (t + 1) d).mem.data.val = 1 ∨ (R.lt (t + 1) d).mem.data.val = 3 := by
            rcases hd_keep.1 with h1 | h3 | h'
            · exact Or.inl h1
            · exact Or.inr h3
            · exact absurd h' hdf'
          have hv := hc'.homes.2.1 d hd13
          rw [hd_keep.2.2.2.2.2.2.1, hhd] at hv
          unfold CL.tgt; rw [hpo]; exact hv
    by_cases ha : c ∈ R.act t
    swap
    · have heq := (R.hidle t c ha).2
      exact hkeep_case (by rw [heq]) (by rw [heq]) (by rw [heq])
    · obtain ⟨out, hst, hreg, -, -⟩ := TC.tk_bridge R t c ha (hc.basic.1 c) (hc.basic.2.1 c)
      have hsc : ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
        have := sh_run_selfOk R t c; rw [hc.basic.1 c] at this; exact this
      have hptr_le : (decode (R.lt t c).reg).ptr ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
      have hloop_le : (decode (R.lt t c).reg).loop0 ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
      have htick_le : (decode (R.lt t c).reg).tick ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
      have hkeep_out : out.reg.ptr = (decode (R.lt t c).reg).ptr →
          out.reg.loop0 = (decode (R.lt t c).reg).loop0 →
          out.reg.tick = (decode (R.lt t c).reg).tick →
          TC.Visited R (t + 1) (CL.tgt R.G (TC.nextHome R (t + 1) home c) (decode (R.lt (t + 1) c).reg) idx) ∨
            ((∃ d, TC.DesigF R (t + 1) d ∧
                TC.nextHome R (t + 1) home d =
                  CL.tgt R.G (TC.nextHome R (t + 1) home c) (decode (R.lt (t + 1) c).reg) idx ∧
                idx + 1 = (decode (R.lt (t + 1) c).reg).ptr ∧ (decode (R.lt (t + 1) d).reg).head = R.lab c ∧
                (decode (R.lt (t + 1) d).reg).dtgt = (decode (R.lt (t + 1) c).reg).tick) ∧
              ∀ j, IsMember R (t + 1) j →
                (decode (R.lt (t + 1) j).reg).stage = 0 ∨ (decode (R.lt (t + 1) j).reg).stage = 4) := fun hp hl ht' =>
        hkeep_case (by rw [hreg]; simp [finish, cl_clamp_ptr, hp]; omega)
          (by rw [hreg]; simp [finish, cl_clamp_loop0, hl]; omega)
          (by rw [hreg]; simp [finish, cl_clamp_tick, ht']; omega)
      rcases hc13 with h1t | h3t
      · -- Subcase 1: role_t c = 1 (stepSettled)
        have hrole : (viewOf (R.lt t c)).role = 1 := h1t
        simp only [step, hrole] at hst
        unfold stepSettled at hst; dsimp only at hst
        split at hst
        · exact hkeep_out (by rw [← hst]; rfl) (by rw [← hst]; rfl) (by rw [← hst]; rfl)
        · rename_i g0 hg0
          by_cases hcond : ((((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
              (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab)).filter
              (fun v => v.r.stage == 4)).length == g0.r.gsz &&
              (viewOf (R.lt t c)).r.tick != g0.r.dtgt && g0.r.stage == 4) = true
          · rw [if_pos hcond] at hst
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
            obtain ⟨⟨hdecs_len, htk⟩, hg04⟩ := hcond
            obtain ⟨w, rfl, hw, hw4, hwm, hwh, hwp, htkw, hall4, hcard, hagree⟩ :=
              cl_settled_ack_info R hc c h1t g0 hg0 hdecs_len htk hg04
            have hhome_c : home c = R.pos t c := (hc.tree.1 c h1t).symm
            have hagree' : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
                (viewOf (R.lt t c))
                ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
                  (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab))
                (viewOf (R.lt t w)).r.gsz =
              decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
                (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz := hagree
            have hd_eq : (decode (R.lt (t + 1) c).reg).ptr =
                min (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
                  (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz).oreg.ptr (k + D + 8) ∧
              (decode (R.lt (t + 1) c).reg).loop0 =
                min (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
                  (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz).oreg.loop0 (k + D + 8) ∧
              (decode (R.lt (t + 1) c).reg).tick =
                min (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
                  (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz).oreg.tick (k + D + 8) := by
              rw [hreg]
              simp only [finish, cl_clamp_ptr, cl_clamp_loop0, cl_clamp_tick]
              rw [← hst]
              split_ifs
              all_goals
                simp only [withDec, clearScout]
                rw [hagree']
                exact ⟨rfl, rfl, rfl⟩
            exact cl_ptr_ack_core R H ht hc hi c w (Or.inl h1t) hhome_c hw hw4 hwm hwh hwp htkw
              hall4 hcard hd_eq h1 h2
          · rw [if_neg hcond] at hst
            exact hkeep_out (by rw [← hst]; rfl) (by rw [← hst]; rfl) (by rw [← hst]; rfl)
      · -- Subcase 2: role_t c = 3 (stepMember)
        have hrole : (viewOf (R.lt t c)).role = 3 := h3t
        simp only [step, hrole] at hst
        have hlab0 : (viewOf (R.lt t c)).lab ≠ 0 := by
          intro h0
          have h0' : R.lab c = 0 := by simpa [viewOf, R.label_eq] using h0
          have := (hc.root c h0').1
          omega
        have hne : ∀ v ∈ sh_osOf (coLights (R.pos t) (R.lt t) c), v.lab ≠ (viewOf (R.lt t c)).lab := by
          intro v hv heq
          obtain ⟨a, hac, -, rfl⟩ := TC.tk_os_mem R t c v hv
          simp only [viewOf, R.label_eq] at heq
          exact hac (R.hlab heq)
        rcases cl_stepMember_owner_plt (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
            (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) hrole hlab0 hne with
            ⟨hp, hl, ht'⟩ | ⟨hc4, hcm, hch, hcnt, htk, hout⟩
        · rw [hst] at hp hl ht'
          exact hkeep_out hp hl ht'
        · have hc_mem : IsMember R t c := Or.inr h3t
          have hch' : (decode (R.lt t c).reg).head = R.lab c := by
            simpa [viewOf, R.label_eq] using hch.symm
          have hna_c : ¬ TC.Acked R t c :=
            TC.ta_notAcked R t c c rfl hch'.symm (Or.inr hc_mem) htk
          have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
              (decode (R.lt t c).reg).gsz := by
            rcases (hc.deck c hc_mem hc4).1 hcm with h | h | h | h
            · exact (hc.count c ⟨hc_mem, hc4, hcm, Or.inl h⟩).2 hna_c
            · exact (hc.count c ⟨hc_mem, hc4, hcm, Or.inr (Or.inl h)⟩).2 hna_c
            · exact (hc.count c ⟨hc_mem, hc4, hcm, Or.inr (Or.inr h)⟩).2 hna_c
            · exact hc.grp.2 c hc_mem hc4 hcm h hna_c
          have hall4 := TC.ta_allDec R t c (decode (R.lt t c).reg).gsz hc_mem hc4 hcard hcnt
          have hc4' : (decode (R.lt t c).reg).stage = 4 := hc4
          have hhome_c : home c = R.pos t c := by
            obtain ⟨o', ho', -, hh⟩ := hc.mode.1 c hc_mem hcm
            obtain rfl : o' = c := R.hlab (ho'.trans hch')
            rw [TC.baseOf, if_neg (by omega)] at hh
            exact hh
          have hd_eq : (decode (R.lt (t + 1) c).reg).ptr =
              min (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
                (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz).oreg.ptr (k + D + 8) ∧
            (decode (R.lt (t + 1) c).reg).loop0 =
              min (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
                (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz).oreg.loop0 (k + D + 8) ∧
            (decode (R.lt (t + 1) c).reg).tick =
              min (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
                (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz).oreg.tick (k + D + 8) := by
            rw [hreg, ← hst, hout]
            simp only [finish, cl_clamp_ptr, cl_clamp_loop0, cl_clamp_tick]
            have hms_eq : (viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).filter isMem =
                TC.msAt R t c := rfl
            have hg : (viewOf (R.lt t c)).r.gsz = (decode (R.lt t c).reg).gsz := rfl
            rw [hms_eq, hg]
            exact ⟨rfl, rfl, rfl⟩
          exact cl_ptr_ack_core R H ht hc hi c c (Or.inr h3t) hhome_c hc_mem hc4 hcm hch' rfl htk
            hall4 hcard hd_eq h1 h2

/-! ## Clause 3: `CL.succ_desigPar` -/

/-- One round keeps `par = head + 1` of designated forward members (written at the decision). -/
theorem CL.succ_desigPar {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 t : ℕ}
    (H : CL.Hyp R t0 (t + 1)) (ht : t0 ≤ t) {home : Fin k → Fin n} {disc : Fin k → ℕ}
    (hc : TC.Cert R t home disc) (_hi : CL.InvS R t home) :
    CL.DesigPar R (t + 1) := fun d hd =>
  ((TC.cert_succ R H.root H.init ht hc).recd.1 d hd).1

/-! ## Clause 4: `CL.succ_exh3` -/

theorem cl_stepMember_stage4_cases (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h4 : (stepMember deg revN me os).reg.stage = 4)
    (hm0 : (stepMember deg revN me os).reg.mode = 0)
    (hmem : (stepMember deg revN me os).role = 2 ∨ (stepMember deg revN me os).role = 3) :
    (me.r.stage = 4 ∧ me.r.mode = 0 ∧
      (stepMember deg revN me os).reg.dkind = me.r.dkind ∧
      (stepMember deg revN me os).reg.head = me.r.head ∧
      (stepMember deg revN me os).reg.dhead = me.r.dhead) ∨
    (me.r.stage = 3 ∧ me.r.mode = 0 ∧ (stepMember deg revN me os).reg.head = me.r.head ∧
      ∃ o, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o ∧
        (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length = me.r.gsz ∧
        (stepMember deg revN me os).reg.dkind =
          (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind ∧
        (stepMember deg revN me os).reg.dhead =
          (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).head' ∧
        (stepMember deg revN me os).reg.dtgt = 1 - o.r.tick) := by
  generalize hout : stepMember deg revN me os = out at h4 hm0 hmem ⊢
  unfold stepMember at hout; dsimp only at hout
  by_cases hst2 : (me.r.stage == 2) = true
  · simp only [hst2, ↓reduceIte] at hout
    rw [← hout] at h4
    exact absurd h4 (cl_walk_stage_ne4 _ _ _ _ (by simpa using hst2))
  · simp only [hst2, Bool.false_eq_true, ↓reduceIte] at hout
    by_cases hmo0 : (me.r.mode == 0) = true
    · simp only [hmo0, ↓reduceIte] at hout
      have hme0 : me.r.mode = 0 := by simpa using hmo0
      split at hout
      · rename_i _ hst0 _; split_ifs at hout <;> (rw [← hout] at h4; simp [hst0] at h4)
      · rename_i _ hst1; split_ifs at hout <;> (rw [← hout] at h4; simp [TC.ds_setS_stage, hst1] at h4)
      · rename_i o hst3 hown
        by_cases hcnt : ((((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length == me.r.gsz) = true
        · rw [if_pos hcnt] at hout
          by_cases hdes : ((decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind == 2 &&
              (me.lab + 1 == (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).new)) = true
          · rw [if_pos hdes] at hout; right; rw [← hout]
            exact ⟨hst3, hme0, rfl, o, hown, by simpa using hcnt, rfl, rfl, cl_decideDfs_oreg_tick _ _ _ _ _⟩
          · rw [if_neg hdes] at hout; right; rw [← hout]
            exact ⟨hst3, hme0, rfl, o, hown, by simpa using hcnt, rfl, rfl, cl_decideDfs_oreg_tick _ _ _ _ _⟩
        · rw [if_neg hcnt] at hout; rw [← hout] at h4; simp [hst3] at h4
      · rename_i o hst4 hown
        split_ifs at hout with hack hex
        · left
          rw [← hout]
          have hk := cl_decideDfs_oreg_keep deg revN me ((me :: os).filter isMem) me.r.gsz
          exact ⟨hst4, hme0, hk.2.2.2.1, hk.2.2.1, hk.2.2.2.2⟩
        · left
          rw [← hout] at h4 ⊢
          rw [(cl_execute_stage4_eq me h4).1]
          exact ⟨hst4, hme0, rfl, rfl, rfl⟩
        · left; rw [← hout]; exact ⟨hst4, hme0, rfl, rfl, rfl⟩
      · rename_i hst4 _
        left
        rw [← hout] at h4 ⊢
        rw [(cl_execute_stage4_eq me h4).1]
        exact ⟨hst4, hme0, rfl, rfl, rfl⟩
      · left; rw [← hout] at h4 ⊢; exact ⟨h4, hme0, rfl, rfl, rfl⟩
    · simp only [hmo0, Bool.false_eq_true, ↓reduceIte] at hout
      exfalso
      have hne0 : me.r.mode ≠ 0 := by simpa using hmo0
      split at hout
      · rw [← hout] at hm0; exact hne0 hm0
      · split at hout
        · split_ifs at hout <;> (rw [← hout] at hm0; exact hne0 hm0)
        · split_ifs at hout
          · rw [← hout] at h4 hm0
            rw [(cl_execute_stage4_eq me h4).1] at hm0
            exact hne0 hm0
          · rw [← hout] at hm0; exact hne0 hm0
        · rw [← hout] at hm0; exact hne0 hm0

set_option maxHeartbeats 1600000 in
open Classical in
/-- A fresh stage-3 decider `j` at round `t` cannot already be acknowledged at `t + 1`. -/
theorem cl_fresh_not_acked {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ}
    (hc : TC.Cert R t home disc) (j o : Fin k)
    (hj : IsMember R t j) (hj3 : (decode (R.lt t j).reg).stage = 3)
    (hjm : (decode (R.lt t j).reg).mode = 0) (hjh : (decode (R.lt t j).reg).head = R.lab o)
    (hpo : R.pos t o = R.pos t j) (ho : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o)
    (hpj' : R.pos (t + 1) j = R.pos t j)
    (hjh' : (decode (R.lt (t + 1) j).reg).head = R.lab o)
    (hdt' : (decode (R.lt (t + 1) j).reg).dtgt = 1 - (decode (R.lt t o).reg).tick)
    (hcnt : (((viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j)).filter isMem).filter
      (fun v => [3, 4].contains v.r.stage)).length = (decode (R.lt t j).reg).gsz)
    (hdk_ne6 : ∀ w, IsMember R t w → (decode (R.lt t w).reg).stage = 4 →
      (decode (R.lt t w).reg).dkind ≠ 6) :
    ¬ TC.Acked R (t + 1) j := by
  have hcard : (Finset.univ.filter (fun m => IsMember R t m)).card = (decode (R.lt t j).reg).gsz := by
    by_cases hex : ∃ w, IsMember R t w ∧ (decode (R.lt t w).reg).stage = 4
    · obtain ⟨w, hw, hw4⟩ := hex
      have hk6 := hdk_ne6 w hw hw4
      rcases hc.group.2.2.1 w j hw hj hw4 (by omega) hk6 with ⟨hg, hmo, -, -⟩ | ⟨h0, -⟩
      · have hwm : (decode (R.lt t w).reg).mode = 0 := hmo.symm.trans hjm
        have hdfs : TC.DfsRec R t w := by
          refine ⟨hw, hw4, hwm, ?_⟩
          rcases (hc.deck w hw hw4).1 hwm with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact absurd h hk6
        have hna : ¬ TC.Acked R t w := fun hack => by
          have := (hc.dsync.2 w hdfs hack j hj (by omega)).1; omega
        rw [(hc.count w hdfs).2 hna, hg]
      · omega
    · push Not at hex
      exact hc.group.2.2.2 hex j hj
  have hqi : (fun v : View => [3, 4].contains v.r.stage && isMem v) (viewOf (R.lt t j)) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨by simp [viewOf, hj3], (TC.isMem_viewOf _).mpr hj⟩
  have hall34 : ∀ m, IsMember R t m → R.pos t m = R.pos t j ∧
      ((decode (R.lt t m).reg).stage = 3 ∨ (decode (R.lt t m).reg).stage = 4) := by
    have hsub : Finset.univ.filter (fun m => R.pos t m = R.pos t j ∧
        ([3, 4].contains (viewOf (R.lt t m)).r.stage && isMem (viewOf (R.lt t m))) = true) ⊆
        Finset.univ.filter (fun m => IsMember R t m) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at ha ⊢
      exact (TC.isMem_viewOf _).mp ha.2.2
    have hlen : (Finset.univ.filter (fun m => R.pos t m = R.pos t j ∧
        ([3, 4].contains (viewOf (R.lt t m)).r.stage && isMem (viewOf (R.lt t m))) = true)).card =
        (decode (R.lt t j).reg).gsz := by
      have hc' := congrArg Multiset.card
        (TC.ta_local_coe R t j (fun v : View => [3, 4].contains v.r.stage && isMem v) hqi)
      rw [Multiset.coe_card, Multiset.card_map, Finset.card_val] at hc'
      rw [← hc', ← List.filter_filter]
      exact hcnt
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hlen])
    intro m hm
    have hmS := Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    simp only [Bool.and_eq_true] at hmS
    refine ⟨hmS.2.1, ?_⟩
    simpa [viewOf] using hmS.2.2.1
  have ho_stay : R.pos (t + 1) o = R.pos t o ∧
      (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick ∧
      ((R.lt (t + 1) o).mem.data.val = 1 ∨ IsMember R (t + 1) o) := by
    by_cases hao : o ∈ R.act t
    swap
    · have hid := R.hidle t o hao
      exact ⟨hid.1, by rw [hid.2], by unfold IsMember at ho ⊢; rw [hid.2]; exact ho⟩
    · obtain ⟨out, hst, hreg, hrol, hpos⟩ := TC.tk_bridge R t o hao (hc.basic.1 o) (hc.basic.2.1 o)
      have hsc : ∀ x ∈ (decode (R.lt t o).reg).toList, x ≤ k + D + 8 := by
        have := sh_run_selfOk R t o; rw [hc.basic.1 o] at this; exact this
      have htk_le : (decode (R.lt t o).reg).tick ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
      have ho_stay_from : out.reg.tick = (decode (R.lt t o).reg).tick → out.move = none →
          (out.role = 1 ∨ out.role = 2 ∨ out.role = 3) →
          R.pos (t + 1) o = R.pos t o ∧
          (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick ∧
          ((R.lt (t + 1) o).mem.data.val = 1 ∨ IsMember R (t + 1) o) := by
        intro ht' hm hr'
        refine ⟨by rw [hpos, hm]; rfl,
          by rw [hreg]; simp [finish, cl_clamp_tick, ht']; omega,
          by unfold IsMember; rw [hrol]; exact hr'⟩
      rcases ho with h1o | hmo
      · have hrole : (viewOf (R.lt t o)).role = 1 := h1o
        simp only [step, hrole] at hst
        unfold stepSettled at hst; dsimp only at hst
        split at hst
        · exact ho_stay_from (by rw [← hst]; rfl) (by rw [← hst]) (Or.inl (by rw [← hst]))
        · rename_i g0 hg0
          by_cases hcond : ((((sh_osOf (coLights (R.pos t) (R.lt t) o)).filter
              (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t o)).lab)).filter
              (fun v => v.r.stage == 4)).length == g0.r.gsz &&
              (viewOf (R.lt t o)).r.tick != g0.r.dtgt && g0.r.stage == 4) = true
          · exfalso
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
            obtain ⟨⟨hdecs_len, htk⟩, hg04⟩ := hcond
            obtain ⟨-, -, -, -, -, -, -, -, hall4, -⟩ :=
              cl_settled_ack_info R hc o h1o g0 hg0 hdecs_len htk hg04
            have := (hall4 j hj).2; omega
          · rw [ite_eq_right hcond] at hst
            exact ho_stay_from (by rw [← hst]; rfl) (by rw [← hst]) (Or.inl (by rw [← hst]))
      · have h3o : (R.lt t o).mem.data.val = 3 := by
          rcases hc.mode.2.1 j hj hjm (by omega) o hjh.symm with h1 | h3
          · rcases hmo with h | h <;> omega
          · exact h3
        have hrole : (viewOf (R.lt t o)).role = 3 := h3o
        simp only [step, hrole] at hst
        obtain ⟨-, ho34⟩ := hall34 o hmo
        have homo : (decode (R.lt t o).reg).mode = 0 ∧ (decode (R.lt t o).reg).gsz = (decode (R.lt t j).reg).gsz := by
          rcases ho34 with ho3 | ho4
          · obtain ⟨hg, hm, -⟩ := hc.group.1 j o hj hmo (by omega) (by omega)
            exact ⟨hm.symm.trans hjm, hg.symm⟩
          · rcases hc.group.2.2.1 o j hmo hj ho4 (by omega) (hdk_ne6 o hmo ho4) with ⟨hg, hm, -⟩ | ⟨h0, -⟩
            · exact ⟨hm.symm.trans hjm, hg.symm⟩
            · omega
        rcases ho34 with ho3 | ho4
        · have hlab0 : (viewOf (R.lt t o)).lab ≠ 0 := by
            intro h0; have := (hc.root o (by simpa [viewOf, R.label_eq] using h0)).1; omega
          have hne : ∀ v ∈ sh_osOf (coLights (R.pos t) (R.lt t) o), v.lab ≠ (viewOf (R.lt t o)).lab := by
            intro v hv heq; obtain ⟨a, hao, -, rfl⟩ := TC.tk_os_mem R t o v hv
            simp only [viewOf, R.label_eq] at heq; exact hao (R.hlab heq)
          have hplt := cl_stepMember_owner_plt (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
            (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) hrole hlab0 hne
          have htk' : out.reg.tick = (decode (R.lt t o).reg).tick := by
            rcases hplt with ⟨-, -, ht'⟩ | ⟨h4, -⟩
            · rw [← hst]; exact ht'
            · simp [viewOf] at h4; omega
          have hm' : out.move = none ∧ out.role = 3 := by
            rw [← hst]
            have hst3 := cl_stepMember_stage3_stay (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
              (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) ho3 homo.1
            exact ⟨hst3.1, hst3.2.trans hrole⟩
          exact ho_stay_from htk' hm'.1 (Or.inr (Or.inr hm'.2))
        · have hna_o : ¬ TC.Acked R t o := by
            have hdfs : TC.DfsRec R t o := by
              refine ⟨hmo, ho4, homo.1, ?_⟩
              rcases (hc.deck o hmo ho4).1 homo.1 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact absurd h (hdk_ne6 o hmo ho4)
            exact fun hack => by have := (hc.dsync.2 o hdfs hack j hj (by omega)).1; omega
          have hoh : (decode (R.lt t o).reg).head = R.lab o := by
            rcases hc.group.2.2.1 o j hmo hj ho4 (by omega) (hdk_ne6 o hmo ho4) with ⟨-, -, hh, -⟩ | ⟨h0, -⟩
            · exact hh.symm.trans hjh
            · omega
          have htk_ne : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t o).reg).dtgt := by
            intro heq; apply hna_o
            intro o' _ hol _
            obtain rfl : o' = o := R.hlab (hol.trans hoh)
            exact heq
          have hlt4 : ((TC.msAt R t o).filter (fun v => [4].contains v.r.stage)).length <
              (decode (R.lt t o).reg).gsz := by
            have hq : (fun v : View => isMem v && [4].contains v.r.stage) (viewOf (R.lt t o)) = true := by
              simp only [Bool.and_eq_true]
              exact ⟨(TC.isMem_viewOf _).mpr hmo, by simp [viewOf, ho4]⟩
            have hc4 := congrArg Multiset.card
              (TC.ta_local_coe R t o (fun v : View => isMem v && [4].contains v.r.stage) hq)
            rw [Multiset.coe_card, ← TC.ta_filt4, Multiset.card_map, Finset.card_val] at hc4
            rw [hc4, homo.2, ← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun a ha => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at ha ⊢
              exact (TC.isMem_viewOf _).mp ha.2.1, fun he => ?_⟩
            have hjS := Finset.mem_filter.mp (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
            simp only [Bool.and_eq_true] at hjS
            have : (decode (R.lt t j).reg).stage = 4 := by simpa [viewOf] using hjS.2.2.2
            omega
          have hfind_o : (viewOf (R.lt t o) :: sh_osOf (coLights (R.pos t) (R.lt t) o)).find?
              (fun v => v.lab == (viewOf (R.lt t o)).r.head && (v.role == 1 || isMem v)) =
              some (viewOf (R.lt t o)) := by
            rw [List.find?_cons_of_pos]
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
            exact ⟨by simp [viewOf, R.label_eq, hoh], Or.inr ((TC.isMem_viewOf _).mpr hmo)⟩
          have hkeep_o : out = ⟨3, decode (R.lt t o).reg, none⟩ := by
            rw [← hst, cl_stepMember_stage4_keep (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
              (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) ho4 homo.1 hfind_o hlt4 htk_ne, hrole]
            rfl
          subst hkeep_o
          exact ho_stay_from rfl rfl (Or.inr (Or.inr rfl))
  intro hack
  have htk_eq := hack o (ho_stay.1.trans (hpo.trans hpj'.symm)) hjh'.symm ho_stay.2.2
  rw [ho_stay.2.1, hdt'] at htk_eq
  omega

set_option maxHeartbeats 800000 in
/-- One round keeps the exhaustion of a backtrack decision (at a fresh stage-`RET` decision by
`ptr`, `TC.JobsExact` + `TC.ProbeOk` and the parent port of `TC.OwnTree`). -/
theorem CL.succ_exh3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 t : ℕ}
    (H : CL.Hyp R t0 (t + 1)) (ht : t0 ≤ t) {home : Fin k → Fin n} {disc : Fin k → ℕ}
    (hc : TC.Cert R t home disc) (hi : CL.InvS R t home) :
    CL.Exh3 R (t + 1) (TC.nextHome R (t + 1) home) := by
  classical
  have hc' := TC.cert_succ R H.root H.init ht hc
  have hptr' := CL.succ_ptr R H ht hc hi
  intro j hj hjm hj4 hjk3 o hol ho13
  by_cases hack : TC.Acked R (t + 1) j
  · -- Case 2: Acked at t + 1 => use IH Exh3 at t!
    have htr_o := cl_owner_tree R H.root H.init ht hc o ho13
    have hnh_o := (TC.tree_keep R H.root H.init ht hc o htr_o).2.2.2.2.2.2.1
    by_cases haj : j ∈ R.act t
    swap
    · have hid := (R.hidle t j haj).2
      have hjt : IsMember R t j := by unfold IsMember at hj ⊢; rw [hid] at hj; exact hj
      have hjmt : (decode (R.lt t j).reg).mode = 0 := by rw [← hid]; exact hjm
      have hj4t : (decode (R.lt t j).reg).stage = 4 := by rw [← hid]; exact hj4
      have hjk3t : (decode (R.lt t j).reg).dkind = 3 := by rw [← hid]; exact hjk3
      have holt : R.lab o = (decode (R.lt t j).reg).head := by rw [← hid]; exact hol
      have ho13t := hc.mode.2.1 j hjt hjmt (by omega) o holt
      rw [hnh_o]
      exact cl_exh_mono (hi.exh3 j hjt hjmt hj4t hjk3t o holt ho13t)
    · obtain ⟨out, hst, hreg, hrol, hpos⟩ := TC.tk_bridge R t j haj (hc.basic.1 j) (hc.basic.2.1 j)
      have hsc : ∀ x ∈ (decode (R.lt t j).reg).toList, x ≤ k + D + 8 := by
        have := sh_run_selfOk R t j; rw [hc.basic.1 j] at this; exact this
      have h4' : out.reg.stage = 4 := by
        rw [hreg] at hj4; simp [finish, sh_stage_clamp] at hj4; omega
      have hm0' : out.reg.mode = 0 := by
        rw [hreg] at hjm; simp [finish, cl_clamp_mode] at hjm; omega
      have hk3' : out.reg.dkind = 3 := by
        rw [hreg] at hjk3; simp [finish, TC.bs_clamp_dkind] at hjk3; omega
      have hmem' : out.role = 2 ∨ out.role = 3 := by unfold IsMember at hj; rw [hrol] at hj; exact hj
      rcases (by have := hc.basic.2.1 j; have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt; omega :
          (R.lt t j).mem.data.val = 1 ∨ (R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) with
          h1j | h23j
      · -- j was role 1 (vacating owner in stepSettled)!
        have hrole : (viewOf (R.lt t j)).role = 1 := h1j
        simp only [step, hrole] at hst
        unfold stepSettled at hst; dsimp only at hst
        split at hst
        · rw [← hst] at hmem'; simp at hmem'
        · rename_i g0 hg0
          split_ifs at hst with hcond hvac
          · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
            obtain ⟨⟨hdecs_len, htk⟩, hg04⟩ := hcond
            obtain ⟨w, rfl, hw, hw4, hwm, hwh, hwp, htkw, -, -, hagree⟩ :=
              cl_settled_ack_info R hc j h1j g0 hg0 hdecs_len htk hg04
            have hrec_w := hc.recd.2 w j hw hw4 hwm hwp.symm hwh.symm (Or.inl h1j) htkw
            have hagree' : decideDfs (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
                (viewOf (R.lt t j))
                ((sh_osOf (coLights (R.pos t) (R.lt t) j)).filter
                  (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t j)).lab))
                (viewOf (R.lt t w)).r.gsz =
              decideDfs (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
                (viewOf (R.lt t j)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz := hagree
            have hwk3 : (decode (R.lt t w).reg).dkind = 3 := by
              have h1 := congrArg Reg.dkind hrec_w
              rw [← hst] at hk3'
              simp only [withDec] at h1 hk3'
              rw [hagree', ← hwp] at hk3'
              exact h1.trans hk3'
            have ho_eq : o = j := by
              have hh' : (decode (R.lt (t + 1) j).reg).head = R.lab j := by
                rw [hreg, ← hst]; simp [finish, cl_clamp_head, withDec, viewOf, R.label_eq]
                exact Nat.le_trans (Nat.le_of_lt (R.hlabk j)) (by omega)
              exact R.hlab (hol.trans hh')
            rw [ho_eq] at hnh_o ⊢
            rw [hnh_o]
            exact cl_exh_mono (hi.exh3 w hw hwm hw4 hwk3 j hwh.symm (Or.inl h1j))
          · rw [← hst] at hmem'; simp at hmem'
          · rw [← hst] at hmem'; simp at hmem'
      · -- j was role 2 or 3 (stepMember)
        have hstep : stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
            (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out := by
          rcases h23j with h2 | h3 <;> simp only [step, show (viewOf (R.lt t j)).role = _ from ‹_›] at hst <;> exact hst
        rcases cl_stepMember_stage4_cases _ _ _ _ (hstep ▸ h4') (hstep ▸ hm0') (hstep ▸ hmem') with
            ⟨hj4t, hjmt, hdk_eq, hhd_eq, -⟩ | ⟨hj3t, hjmt, hhd_eq, ov, hov, hcnt, -, -, hdt_eq⟩
        · rw [hstep] at hdk_eq hhd_eq
          have hhd_eq' : out.reg.head = (decode (R.lt t j).reg).head := hhd_eq
          have holt : R.lab o = (decode (R.lt t j).reg).head := by
            have hhd_le : (decode (R.lt t j).reg).head ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
            have h' : (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t j).reg).head := by
              rw [hreg]; simp [finish, cl_clamp_head, hhd_eq']; omega
            exact hol.trans h'
          have hj4t' : (decode (R.lt t j).reg).stage = 4 := hj4t
          have ho13t := hc.mode.2.1 j h23j hjmt (by omega) o holt
          rw [hnh_o]
          exact cl_exh_mono (hi.exh3 j h23j hjmt hj4t (hdk_eq.symm.trans hk3') o holt ho13t)
        · exfalso
          rw [hstep] at hhd_eq hdt_eq
          have hhd_eq' : out.reg.head = (decode (R.lt t j).reg).head := hhd_eq
          have holt : R.lab o = (decode (R.lt t j).reg).head := by
            have hhd_le : (decode (R.lt t j).reg).head ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
            have h' : (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t j).reg).head := by
              rw [hreg]; simp [finish, cl_clamp_head, hhd_eq']; omega
            exact hol.trans h'
          have hov_p := List.find?_some hov
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hov_p
          obtain ⟨o', hpo', rfl⟩ : ∃ o', R.pos t o' = R.pos t j ∧ viewOf (R.lt t o') = ov := by
            rcases List.mem_cons.mp (List.mem_of_find?_eq_some hov) with rfl | hmem_os
            · exact ⟨j, rfl, rfl⟩
            · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t j ov hmem_os
              exact ⟨a, hpa, rfl⟩
          have ho'_eq : o' = o := R.hlab (by simpa [viewOf, R.label_eq, ← holt] using hov_p.1)
          have ho'_eq2 : o = o' := ho'_eq.symm
          subst ho'_eq2
          have ho_role : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o :=
            hov_p.2.imp id (fun hm => (TC.isMem_viewOf _).mp hm)
          have hpj' : R.pos (t + 1) j = R.pos t j := by
            have hmv : out.move = none := by
              rw [← hstep]
              exact (cl_stepMember_stage3_stay _ _ _ _ hj3t hjmt).1
            rw [hpos, hmv]; rfl
          have hdt' : (decode (R.lt (t + 1) j).reg).dtgt = 1 - (decode (R.lt t o).reg).tick := by
            have hvt : (viewOf (R.lt t o)).r.tick = (decode (R.lt t o).reg).tick := rfl
            rw [hreg]; simp [finish, cl_clamp_dtgt, hdt_eq, hvt]; omega
          exact cl_fresh_not_acked R hc j o h23j hj3t hjmt holt.symm hpo' ho_role
            hpj' hol.symm hdt' hcnt (fun w hw hw4 => (H.prior t ht (by omega) w hw hw4).1) hack
  · -- Case 1: ¬ TC.Acked R (t + 1) j (static at t + 1!)
    unfold TC.Acked at hack
    push Not at hack
    obtain ⟨o', hpo', hol', ho'role, htk'⟩ := hack
    obtain rfl : o = o' := (R.hlab (hol'.trans hol.symm)).symm
    have hhome_o : TC.nextHome R (t + 1) home o = R.pos (t + 1) j := by
      obtain ⟨o'', ho'', -, hh⟩ := hc'.mode.1 j hj hjm
      obtain rfl : o'' = o := R.hlab (ho''.trans hol.symm)
      simpa [TC.baseOf, hj4] using hh
    have hrec_j := hc'.recd.2 j o hj hj4 hjm hpo' hol ho'role htk'
    have hall : ∀ m, IsMember R (t + 1) m → R.pos (t + 1) m = R.pos (t + 1) j ∧
        (decode (R.lt (t + 1) m).reg).mode = 0 ∧ (decode (R.lt (t + 1) m).reg).head = R.lab o ∧
        ((decode (R.lt (t + 1) m).reg).stage = 3 ∨
          ((decode (R.lt (t + 1) m).reg).stage = 4 ∧ ¬ TC.Acked R (t + 1) m)) := by
      intro m hm
      have hm34 : (decode (R.lt (t + 1) m).reg).stage = 3 ∨ (decode (R.lt (t + 1) m).reg).stage = 4 := by
        by_contra hne
        push Not at hne
        exact htk' (hc'.sync.2 j o hj hj4 hjm (Or.inr (Or.inr hjk3)) ⟨m, hm, hne.1, hne.2⟩ hol)
      have hmm_hd : (decode (R.lt (t + 1) m).reg).mode = 0 ∧
          (decode (R.lt (t + 1) m).reg).head = R.lab o := by
        rcases hm34 with hm3 | hm4
        · rcases hc'.group.2.2.1 j m hj hm hj4 (by omega) (by omega) with ⟨-, hmo, hhd, -⟩ | ⟨h0, -⟩
          · exact ⟨hmo.trans hjm, hhd.trans hol.symm⟩
          · omega
        · obtain ⟨-, hmo, hhd, -⟩ := hc'.group.2.1 j m hj hm hj4 hm4
          exact ⟨hmo.symm.trans hjm, hhd.symm.trans hol.symm⟩
      have hpm : R.pos (t + 1) m = R.pos (t + 1) j := by
        obtain ⟨o'', ho'', -, hh⟩ := hc'.mode.1 m hm hmm_hd.1
        obtain rfl : o'' = o := R.hlab (ho''.trans hmm_hd.2)
        have hbase : TC.baseOf R (t + 1) m = R.pos (t + 1) m := by
          unfold TC.baseOf; split_ifs with h2; rcases hm34 with h | h <;> omega; rfl
        rw [hbase] at hh
        exact hh.symm.trans hhome_o
      refine ⟨hpm, hmm_hd.1, hmm_hd.2, ?_⟩
      rcases hm34 with hm3 | hm4
      · exact Or.inl hm3
      · right; refine ⟨hm4, TC.ta_notAcked R (t + 1) m o (hpo'.trans hpm.symm) hmm_hd.2.symm ho'role ?_⟩
        have hag := hc'.sync.1 j m hj hj4 hm hm4
        simp only [decRec, List.cons.injEq] at hag
        rw [← hag.2.2.2.1]; exact htk'
    have hcard : (Finset.univ.filter (fun m => IsMember R (t + 1) m)).card =
        (decode (R.lt (t + 1) j).reg).gsz :=
      (hc'.count j ⟨hj, hj4, hjm, Or.inr (Or.inr hjk3)⟩).2 (fun h => htk' (h o hpo' hol ho'role))
    have hdec_info : (∀ m ∈ TC.msAt R (t + 1) j, 0 < m.r.job →
        (resolve (TC.msAt R (t + 1) j) m).isSome = true) ∧
      (probeOrder (R.G.degree (R.pos (t + 1) j)) (sh_revOf (R.G.rev (R.pos (t + 1) j)))
        (decode (R.lt (t + 1) o).reg)).length ≤
        (decode (R.lt (t + 1) o).reg).ptr + (decode (R.lt (t + 1) j).reg).gsz ∧
      0 < (decode (R.lt (t + 1) o).reg).par := by
      have hk3_eq : (decideDfs (R.G.degree (R.pos (t + 1) j)) (sh_revOf (R.G.rev (R.pos (t + 1) j)))
          (viewOf (R.lt (t + 1) o)) (TC.msAt R (t + 1) j) (decode (R.lt (t + 1) j).reg).gsz).kind = 3 := by
        have := congrArg Reg.dkind hrec_j
        simpa [withDec, hjk3] using this.symm
      unfold decideDfs at hk3_eq
      dsimp only at hk3_eq
      split at hk3_eq
      · simp at hk3_eq
      · split at hk3_eq
        · rename_i hunv
          split at hk3_eq
          · rename_i hlen
            split at hk3_eq
            · rename_i hpar
              refine ⟨fun m hm hjp => ?_, hlen, by first | exact hpar | exact of_decide_eq_true hpar⟩
              by_contra hns
              have hnone : (resolve (TC.msAt R (t + 1) j) m).isNone = true := by
                cases h : resolve (TC.msAt R (t + 1) j) m with
                | none => rfl
                | some _ =>
                  exact absurd (show (resolve (TC.msAt R (t + 1) j) m).isSome = true by rw [h]; rfl) hns
              have hmem : m.r.job - 1 ∈ ((TC.msAt R (t + 1) j).filterMap
                  (fun m => if 0 < m.r.job then some (m.r.job - 1, resolve (TC.msAt R (t + 1) j) m) else none)
                  |>.filter (fun e => e.2.isNone)).map (·.1) := by
                refine List.mem_map.mpr ⟨(m.r.job - 1, resolve (TC.msAt R (t + 1) j) m),
                  List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨m, hm, ?_⟩, hnone⟩, rfl⟩
                rw [if_pos hjp]
              rw [hunv] at hmem; simp at hmem
            · simp at hk3_eq
          · simp at hk3_eq
        · simp at hk3_eq
    intro q hq
    rw [cl_nbr_eq_mvP]
    by_cases hqp : q.val = (decode (R.lt (t + 1) o).reg).pPort
    · rw [hqp]
      obtain ⟨a, -, ha13, -, hha⟩ := hc'.tree.2.2.1 o (TC.ts_tree_of_owner R (t + 1) o ho13) hdec_info.2.2
      rw [← hha]
      exact hc'.homes.2.1 a ha13
    · have hmem : q.val ∈ probeOrder (R.G.degree (TC.nextHome R (t + 1) home o))
          (sh_revOf (R.G.rev (TC.nextHome R (t + 1) home o))) (decode (R.lt (t + 1) o).reg) :=
        cl_mem_probeOrder _ _ _ q.val hq (fun _ => hqp)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
      have hget : (probeOrder (R.G.degree (TC.nextHome R (t + 1) home o))
          (sh_revOf (R.G.rev (TC.nextHome R (t + 1) home o)))
          (decode (R.lt (t + 1) o).reg)).getD idx 0 = q.val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
        simpa using hidx_eq
      rw [← hget]
      show TC.Visited R (t + 1) (CL.tgt R.G (TC.nextHome R (t + 1) home o) (decode (R.lt (t + 1) o).reg) idx)
      by_cases hlt : idx < (decode (R.lt (t + 1) o).reg).ptr
      · rcases hptr' o ho13 idx hlt hidx_lt with hv | ⟨⟨d, hd, -⟩, -⟩
        · exact hv
        · exfalso
          have hag := hc'.sync.1 j d hj hj4 hd.1 hd.2.1
          simp only [decRec, List.cons.injEq] at hag
          have := hd.2.2.1
          omega
      · obtain ⟨m, hm_ms, hmjob, hmv⟩ := cl_probe_visited R (t + 1) hc' j o hj hall
          (by omega) (by rw [hcard]; rw [hhome_o] at hidx_lt; omega) hidx_lt
        exact hmv (hdec_info.1 m hm_ms (by omega))

/-! ## Clauses 5 and 6: `CL.succ_path` and `CL.succ_path4` -/

theorem cl_decideDfs_kind3_head (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (h : (decideDfs deg revN o ms G).kind = 3) : (decideDfs deg revN o ms G).head' = o.r.par - 1 := by
  revert h
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

theorem cl_viewOf_r {D : ℕ} (m : AMem rootedDs D) : (viewOf m).r = decode m.reg := rfl

theorem cl_stepMember_non4_cases (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hn4 : (stepMember deg revN me os).reg.stage ≠ 4)
    (hm0 : (stepMember deg revN me os).reg.mode = 0)
    (hmem : (stepMember deg revN me os).role = 2 ∨ (stepMember deg revN me os).role = 3) :
    (me.r.stage ≠ 4 ∧ me.r.mode = 0 ∧ (stepMember deg revN me os).reg.head = me.r.head) ∨
    (me.r.stage = 4 ∧ stepMember deg revN me os = execute me ∧
      (me.r.mode = 0 →
        ((me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = none ∨
         ∃ o, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o ∧
           o.r.tick = me.r.dtgt)) ∧
      ((me.r.dkind = 1 ∧ (stepMember deg revN me os).reg.head = me.r.head) ∨
        (me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧ me.lab + 1 ≠ me.r.dnew ∧
          (stepMember deg revN me os).reg.head = me.r.dhead ∧
          (stepMember deg revN me os).reg.mode = me.r.dmode))) := by
  generalize hout : stepMember deg revN me os = out at hn4 hm0 hmem ⊢
  unfold stepMember at hout; dsimp only at hout
  by_cases hst2 : (me.r.stage == 2) = true
  · simp only [hst2, ↓reduceIte] at hout
    left
    have hs2 : me.r.stage = 2 := by simpa using hst2
    have hw : (walk deg revN me os).reg.mode = me.r.mode ∧ (walk deg revN me os).reg.head = me.r.head := by
      unfold walk; dsimp only
      repeat' (first | split_ifs | split)
      all_goals simp [push]
      all_goals
        rcases me.r.slen with _ | _ | _ | _ | _ | _ <;> exact ⟨rfl, rfl⟩
    rw [← hout] at hm0 ⊢
    exact ⟨by omega, hw.1.symm.trans hm0, hw.2⟩
  · simp only [hst2, Bool.false_eq_true, ↓reduceIte] at hout
    by_cases hmo0 : (me.r.mode == 0) = true
    · simp only [hmo0, ↓reduceIte] at hout
      have hme0 : me.r.mode = 0 := by simpa using hmo0
      split at hout
      · rename_i _ hst0 _
        split_ifs at hout <;> (rw [← hout]; exact Or.inl ⟨by omega, hme0, rfl⟩)
      · rename_i _ hst1
        split_ifs at hout
        · rw [← hout]; left; refine ⟨by omega, hme0, ?_⟩
          simp only [push]; rcases me.r.slen with _ | _ | _ | _ | _ | _ <;> rfl
        · rw [← hout]; exact Or.inl ⟨by omega, hme0, rfl⟩
        · rw [← hout]; exact Or.inl ⟨by omega, hme0, rfl⟩
      · rename_i _ hst3 _
        split_ifs at hout <;> (rw [← hout] at hn4 ⊢; first
          | (exfalso; simp [withDec] at hn4; done)
          | exact Or.inl ⟨by omega, hme0, rfl⟩)
      · rename_i o hst4 hown
        split_ifs at hout with hack hex
        · exfalso
          rw [← hout] at hn4
          have hk := cl_decideDfs_oreg_keep deg revN me ((me :: os).filter isMem) me.r.gsz
          exact hn4 (hk.1.trans hst4)
        · right
          rw [← hout] at hn4 hmem ⊢
          refine ⟨hst4, rfl, fun _ => Or.inr ⟨o, hown, by simpa using hex⟩, ?_⟩
          unfold execute at hn4 hmem ⊢; dsimp only at hn4 hmem ⊢
          split_ifs at hn4 hmem ⊢ with h1 h6 hn
          · exact Or.inl ⟨by simpa using h1, rfl⟩
          · exact absurd hst4 hn4
          · simp at hmem
          · exact Or.inr ⟨by simpa using h1, by simpa using h6, by simpa using hn, rfl, rfl⟩
        · rw [← hout] at hn4; exact absurd hst4 hn4
      · rename_i hst4 hown
        right
        rw [← hout] at hn4 hmem ⊢
        refine ⟨hst4, rfl, fun _ => Or.inl hown, ?_⟩
        unfold execute at hn4 hmem ⊢; dsimp only at hn4 hmem ⊢
        split_ifs at hn4 hmem ⊢ with h1 h6 hn
        · exact Or.inl ⟨by simpa using h1, rfl⟩
        · exact absurd hst4 hn4
        · simp at hmem
        · exact Or.inr ⟨by simpa using h1, by simpa using h6, by simpa using hn, rfl, rfl⟩
      · rw [← hout] at hn4 ⊢; exact Or.inl ⟨hn4, hme0, rfl⟩
    · simp only [hmo0, Bool.false_eq_true, ↓reduceIte] at hout
      have hne0 : me.r.mode ≠ 0 := by simpa using hmo0
      split at hout
      · rw [← hout] at hm0; exact absurd hm0 hne0
      · split at hout
        · split_ifs at hout
          · rw [← hout] at hn4; simp [withDec] at hn4
          · rw [← hout] at hm0; exact absurd hm0 hne0
        · rename_i hst4
          split_ifs at hout
          · right
            rw [← hout] at hn4 hmem ⊢
            refine ⟨hst4, rfl, fun h => absurd h hne0, ?_⟩
            unfold execute at hn4 hmem ⊢; dsimp only at hn4 hmem ⊢
            split_ifs at hn4 hmem ⊢ with h1 h6 hn
            · exact Or.inl ⟨by simpa using h1, rfl⟩
            · exact absurd hst4 hn4
            · simp at hmem
            · exact Or.inr ⟨by simpa using h1, by simpa using h6, by simpa using hn, rfl, rfl⟩
          · rw [← hout] at hm0; exact absurd hm0 hne0
        · rw [← hout] at hm0; exact absurd hm0 hne0

/-- A designated forward member (role `2` at `t`) that becomes an owner at `t + 1` must have
executed at `t`, so its record was already acknowledged at `t`. -/
theorem cl_desigF_settled_acked {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc) (c : Fin k)
    (hdf : TC.DesigF R t c) (h2 : (R.lt t c).mem.data.val = 2)
    (h13 : (R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3) :
    TC.Acked R t c := by
  have hac : c ∈ R.act t := by
    by_contra hna; rw [(R.hidle t c hna).2] at h13; omega
  obtain ⟨out, hst, -, hrol, -⟩ := TC.tk_bridge R t c hac (hc.basic.1 c) (hc.basic.2.1 c)
  have hcm : (decode (R.lt t c).reg).mode = 0 :=
    hc.dsync.1 c hdf.1 hdf.2.1 (Or.inr (Or.inl hdf.2.2.1))
  have hrole : (viewOf (R.lt t c)).role = 2 := h2
  simp only [step, hrole] at hst
  unfold stepMember at hst; dsimp only at hst
  simp only [show (viewOf (R.lt t c)).r.stage = 4 from hdf.2.1,
    show (viewOf (R.lt t c)).r.mode = 0 from hcm,
    beq_self_eq_true, ↓reduceIte, show (4 == 2) = false by decide] at hst
  intro o hpo hol ho_r
  cases hown : (viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).find?
      (fun v => v.lab == (viewOf (R.lt t c)).r.head && (v.role == 1 || isMem v)) with
  | none =>
    exfalso
    have hv_mem : viewOf (R.lt t o) ∈ viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c) := by
      by_cases hoc : o = c
      · subst hoc; exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        rw [← Multiset.mem_coe, TC.osOf_coe]
        exact Multiset.mem_map.mpr ⟨R.lt t o, Multiset.mem_map.mpr
          ⟨o, Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoc, hpo⟩), rfl⟩, rfl⟩
    have hpred : (fun v : View => v.lab == (viewOf (R.lt t c)).r.head && (v.role == 1 || isMem v))
        (viewOf (R.lt t o)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
      exact ⟨by simp [viewOf, R.label_eq, hol], ho_r.imp id (fun hm => (TC.isMem_viewOf _).mpr hm)⟩
    exact absurd hpred (by simpa using List.find?_eq_none.mp hown _ hv_mem)
  | some ov =>
    rw [hown] at hst; try dsimp only at hst
    simp only [hrole, show (2 == 3) = false by decide, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at hst
    by_cases hex : (ov.r.tick == (viewOf (R.lt t c)).r.dtgt) = true
    · have hov_p := List.find?_some hown
      simp only [Bool.and_eq_true, beq_iff_eq] at hov_p
      obtain ⟨o', -, rfl⟩ : ∃ o', R.pos t o' = R.pos t c ∧ viewOf (R.lt t o') = ov := by
        rcases List.mem_cons.mp (List.mem_of_find?_eq_some hown) with rfl | hmem_os
        · exact ⟨c, rfl, rfl⟩
        · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t c ov hmem_os; exact ⟨a, hpa, rfl⟩
      obtain rfl : o' = o := R.hlab (by simpa [viewOf, R.label_eq, ← hol] using hov_p.1)
      exact beq_iff_eq.mp hex
    · rw [ite_eq_right hex] at hst
      rw [← hst] at hrol; simp only [hrole] at hrol; omega

open Classical in
/-- Before the acknowledgement of a kind-`2` DFS record, the target node is unvisited. -/
theorem cl_notAcked_kind2_unvis {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hC : TC.Cert R u home disc) (j : Fin k)
    (hj : IsMember R u j) (hj4 : (decode (R.lt u j).reg).stage = 4)
    (hjm : (decode (R.lt u j).reg).mode = 0) (hjk2 : (decode (R.lt u j).reg).dkind = 2)
    (hna : ¬ TC.Acked R u j) :
    ¬ TC.Visited R u (TC.mvP R.G (R.pos u j) (decode (R.lt u j).reg).dport) := by
  unfold TC.Acked at hna; push Not at hna
  obtain ⟨o, hpo, hol, ho_r, htk⟩ := hna
  have hhome_o : home o = R.pos u j := by
    obtain ⟨o', ho', -, hh⟩ := hC.mode.1 j hj hjm
    obtain rfl : o' = o := R.hlab (ho'.trans hol.symm)
    simpa [TC.baseOf, hj4] using hh
  have hrec := hC.recd.2 j o hj hj4 hjm hpo hol ho_r htk
  have hk2_d : (decideDfs (R.G.degree (R.pos u j)) (sh_revOf (R.G.rev (R.pos u j)))
      (viewOf (R.lt u o)) (TC.msAt R u j) (decode (R.lt u j).reg).gsz).kind = 2 := by
    have := congrArg Reg.dkind hrec; simpa [withDec, hjk2] using this.symm
  obtain ⟨m, hm_ms, hmjob, hmres, hdp⟩ := TC.ta_fwd rfl hk2_d
  have hdport_eq : (decode (R.lt u j).reg).dport =
      (probeOrder (R.G.degree (R.pos u j)) (sh_revOf (R.G.rev (R.pos u j)))
        (decode (R.lt u o).reg)).getD (m.r.job - 1) 0 := by
    have := congrArg Reg.dport hrec; simpa [withDec, hdp, cl_viewOf_r] using this
  have hall : ∀ a, IsMember R u a → R.pos u a = R.pos u j ∧
      (decode (R.lt u a).reg).mode = 0 ∧ (decode (R.lt u a).reg).head = R.lab o ∧
      ((decode (R.lt u a).reg).stage = 3 ∨
        ((decode (R.lt u a).reg).stage = 4 ∧ ¬ TC.Acked R u a)) := by
    intro a ha
    have ha34 : (decode (R.lt u a).reg).stage = 3 ∨ (decode (R.lt u a).reg).stage = 4 := by
      by_contra hne; push Not at hne
      exact htk (hC.sync.2 j o hj hj4 hjm (Or.inr (Or.inl hjk2)) ⟨a, ha, hne.1, hne.2⟩ hol)
    have hamh : (decode (R.lt u a).reg).mode = 0 ∧ (decode (R.lt u a).reg).head = R.lab o := by
      rcases ha34 with ha3 | ha4
      · rcases hC.group.2.2.1 j a hj ha hj4 (by omega) (by omega) with ⟨-, hmo, hhd, -⟩ | ⟨h0, -⟩
        · exact ⟨hmo.trans hjm, hhd.trans hol.symm⟩
        · omega
      · obtain ⟨-, hmo, hhd, -⟩ := hC.group.2.1 j a hj ha hj4 ha4
        exact ⟨hmo.symm.trans hjm, hhd.symm.trans hol.symm⟩
    have hpa : R.pos u a = R.pos u j := by
      obtain ⟨o', ho', -, hh⟩ := hC.mode.1 a ha hamh.1
      obtain rfl : o' = o := R.hlab (ho'.trans hamh.2)
      have hbase : TC.baseOf R u a = R.pos u a := by
        unfold TC.baseOf; split_ifs with h2; rcases ha34 with h | h <;> omega; rfl
      rw [hbase] at hh; exact hh.symm.trans hhome_o
    refine ⟨hpa, hamh.1, hamh.2, ?_⟩
    rcases ha34 with ha3 | ha4
    · exact Or.inl ha3
    · right; refine ⟨ha4, TC.ta_notAcked R u a o (hpo.trans hpa.symm) hamh.2.symm ho_r ?_⟩
      have hag := hC.sync.1 j a hj hj4 ha ha4
      simp only [decRec, List.cons.injEq] at hag
      rw [← hag.2.2.2.1]; exact htk
  obtain ⟨jm, hjm_mem, -, rfl⟩ := TC.ta_member_at R u j m hm_ms
  obtain ⟨-, hjm_m, hjm_h, hjm_s⟩ := hall jm hjm_mem
  have hperm := TC.ta_perm_all R u j hj (fun a ha => (hall a ha).1)
  have hA := TC.ta_anch R hC j
  rw [TC.resolve_perm hperm hA] at hmres
  have hunvis := (hC.probe jm o hjm_mem hjm_m hjm_s hmjob hjm_h.symm).1 hmres
  rwa [hdport_eq, ← hhome_o]

/-- One round keeps the `path` clause outside stage `DEC`. -/
theorem CL.succ_path {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 t : ℕ}
    (H : CL.Hyp R t0 (t + 1)) (ht : t0 ≤ t) {home : Fin k → Fin n} {disc : Fin k → ℕ}
    (hc : TC.Cert R t home disc) (hi : CL.InvS R t home) :
    CL.PathS R (t + 1) (TC.nextHome R (t + 1) home) := by
  classical
  have hc' := TC.cert_succ R H.root H.init ht hc
  intro c hc13' hne' j hj hjm hjn4
  have htr_c := cl_owner_tree R H.root H.init ht hc c hc13'
  have hkeep_c := TC.tree_keep R H.root H.init ht hc c htr_c
  have hnh_c := hkeep_c.2.2.2.2.2.2.1
  have hne_c : ¬ CL.Exh R t (home c) := fun h => hne' (hnh_c.symm ▸ cl_exh_mono h)
  have hj_step : (IsMember R t j ∧ (decode (R.lt t j).reg).stage ≠ 4 ∧
      (decode (R.lt t j).reg).mode = 0 ∧
      (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t j).reg).head) ∨
    (IsMember R t j ∧ (decode (R.lt t j).reg).stage = 4 ∧
      (decode (R.lt t j).reg).mode = 0 ∧ TC.Acked R t j ∧
      (((decode (R.lt t j).reg).dkind = 1 ∧
          (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t j).reg).head) ∨
        (((decode (R.lt t j).reg).dkind = 2 ∨ (decode (R.lt t j).reg).dkind = 3) ∧
          (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t j).reg).dhead))) := by
    by_cases haj : j ∈ R.act t
    swap
    · have hid := (R.hidle t j haj).2
      left
      refine ⟨by unfold IsMember at hj ⊢; rw [hid] at hj; exact hj,
        by rw [← hid]; exact hjn4, by rw [← hid]; exact hjm, by rw [hid]⟩
    · obtain ⟨out, hst, hreg, hrol, -⟩ := TC.tk_bridge R t j haj (hc.basic.1 j) (hc.basic.2.1 j)
      have hsc : ∀ x ∈ (decode (R.lt t j).reg).toList, x ≤ k + D + 8 := by
        have := sh_run_selfOk R t j; rw [hc.basic.1 j] at this; exact this
      have hmem' : out.role = 2 ∨ out.role = 3 := by unfold IsMember at hj; rw [hrol] at hj; exact hj
      have hn4' : out.reg.stage ≠ 4 := by
        intro h4; rw [hreg] at hjn4; apply hjn4
        simp [finish, cl_viewOf_r, sh_stage_clamp, h4] <;> omega
      have hm0' : out.reg.mode = 0 := by
        rw [hreg] at hjm; simp [finish, cl_viewOf_r, cl_clamp_mode] at hjm; omega
      have h23j : IsMember R t j := by
        rcases (by have := hc.basic.2.1 j; have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt; omega :
            (R.lt t j).mem.data.val = 1 ∨ (R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) with
            h1 | h23
        · exfalso
          have hrole : (viewOf (R.lt t j)).role = 1 := h1
          simp only [step, hrole] at hst; unfold stepSettled at hst; dsimp only at hst
          split at hst
          · rw [← hst] at hmem'; simp at hmem'
          · split_ifs at hst
            · rw [← hst] at hn4'; simp [withDec] at hn4'
            · rw [← hst] at hmem'; simp at hmem'
            · rw [← hst] at hmem'; simp at hmem'
        · exact h23
      have hstep : stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
          (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out := by
        rcases h23j with h2 | h3 <;> simp only [step, show (viewOf (R.lt t j)).role = _ from ‹_›] at hst <;> exact hst
      rcases cl_stepMember_non4_cases _ _ _ _ (hstep ▸ hn4') (hstep ▸ hm0') (hstep ▸ hmem') with
          ⟨hjnt, hjmt, hhd⟩ | ⟨hj4t, -, hack_f, hdk⟩ <;> (try simp only [cl_viewOf_r] at hjnt hjmt) <;> (try simp only [cl_viewOf_r] at hj4t hdk)
      · left
        rw [hstep] at hhd
        have hle : (decode (R.lt t j).reg).head ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
        exact ⟨h23j, hjnt, hjmt, by rw [hreg]; simp [finish, cl_viewOf_r, cl_clamp_head, hhd]; omega⟩
      · right
        have hjmt : (decode (R.lt t j).reg).mode = 0 := by
          by_contra hne0
          rcases (hc.deck j h23j hj4t).2.1 hne0 with h4 | h5 | h6
          · rcases hdk with ⟨h1, -⟩ | ⟨-, -, -, -, hdm⟩
            · omega
            · have := (hc.deck j h23j hj4t).2.2 (Or.inl h4); rw [hstep] at hdm; omega
          · rcases hdk with ⟨h1, -⟩ | ⟨-, -, -, -, hdm⟩
            · omega
            · have := (hc.deck j h23j hj4t).2.2 (Or.inr h5); rw [hstep] at hdm; omega
          · rcases hdk with ⟨h1, -⟩ | ⟨-, hne6, -⟩ <;> omega
        have hack_j : TC.Acked R t j := by
          intro o hpo hol ho_r
          rcases hack_f hjmt with hnone | ⟨ov, hov, htk⟩
          · exfalso
            have hv_mem : viewOf (R.lt t o) ∈ viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j) := by
              by_cases hoj : o = j
              · subst hoj; exact List.mem_cons_self
              · apply List.mem_cons_of_mem
                rw [← Multiset.mem_coe, TC.osOf_coe]
                exact Multiset.mem_map.mpr ⟨R.lt t o, Multiset.mem_map.mpr
                  ⟨o, Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoj, hpo⟩), rfl⟩, rfl⟩
            have hpred : (fun v : View => v.lab == (viewOf (R.lt t j)).r.head && (v.role == 1 || isMem v))
                (viewOf (R.lt t o)) = true := by
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
              exact ⟨by simp [viewOf, R.label_eq, hol], ho_r.imp id (fun hm => (TC.isMem_viewOf _).mpr hm)⟩
            exact absurd hpred (by simpa using List.find?_eq_none.mp hnone _ hv_mem)
          · have hov_p := List.find?_some hov
            simp only [Bool.and_eq_true, beq_iff_eq] at hov_p
            obtain ⟨o', -, rfl⟩ : ∃ o', R.pos t o' = R.pos t j ∧ viewOf (R.lt t o') = ov := by
              rcases List.mem_cons.mp (List.mem_of_find?_eq_some hov) with rfl | hmem_os
              · exact ⟨j, rfl, rfl⟩
              · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t j ov hmem_os; exact ⟨a, hpa, rfl⟩
            obtain rfl : o' = o := R.hlab (by simpa [viewOf, R.label_eq, ← hol] using hov_p.1)
            exact htk
        refine ⟨h23j, hj4t, hjmt, hack_j, ?_⟩
        rcases hdk with ⟨h1, hhd⟩ | ⟨hne1, hne6, -, hdh, -⟩
        · rw [hstep] at hhd
          have hle : (decode (R.lt t j).reg).head ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
          exact Or.inl ⟨h1, by rw [hreg]; simp [finish, cl_viewOf_r, cl_clamp_head, hhd]; omega⟩
        · rw [hstep] at hdh
          have hle : (decode (R.lt t j).reg).dhead ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
          have h23 : (decode (R.lt t j).reg).dkind = 2 ∨ (decode (R.lt t j).reg).dkind = 3 := by
            rcases (hc.deck j h23j hj4t).1 hjmt with h | h | h | h <;> omega
          exact Or.inr ⟨h23, by rw [hreg]; simp [finish, cl_viewOf_r, cl_clamp_head, hdh]; omega⟩
  by_cases hc13 : (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3
  · rcases hj_step with ⟨hjt, hjnt, hjmt, hhd⟩ | ⟨hjt, hj4t, hjmt, hack_j, hdk⟩
    · obtain ⟨a, hal, hup⟩ := hi.path c hc13 hne_c j hjt hjmt hjnt
      obtain ⟨a', ha'l, ha't, -⟩ := hc.mode.1 j hjt hjmt
      obtain rfl : a = a' := (R.hlab (ha'l.trans hal.symm)).symm
      exact ⟨a, by rw [hhd]; exact hal, cl_up_mono R H.root H.init ht hc ha't hup⟩
    · rcases hdk with ⟨hk1, hhd⟩ | ⟨hk23, hhd⟩
      · obtain ⟨a, hal, hup⟩ := hi.path4 c hc13 hne_c j hjt hjmt hj4t (Or.inl hk1)
        have hst_eq : CL.start R t j = (decode (R.lt t j).reg).head := by simp [CL.start, hk1]
        rw [hst_eq] at hal
        obtain ⟨a', ha'l, ha't, -⟩ := hc.mode.1 j hjt hjmt
        obtain rfl : a = a' := (R.hlab (ha'l.trans hal.symm)).symm
        exact ⟨a, by rw [hhd]; exact hal, cl_up_mono R H.root H.init ht hc ha't hup⟩
      · rcases hk23 with hk2 | hk3
        · obtain ⟨a, hal, hup⟩ := hi.path4 c hc13 hne_c j hjt hjmt hj4t (Or.inr (Or.inl hk2))
          obtain ⟨d, hdl, -, hd_case⟩ := hc.mode.2.2.1 j hjt hjmt hj4t (Or.inl hk2)
          have hdt : TC.TreeAg R t d := by
            rcases hd_case with ⟨htr, -⟩ | ⟨-, hd2, hd3, -⟩
            · exact htr
            · exfalso
              have := (hc.dsync.2 j ⟨hjt, hj4t, hjmt, Or.inr (Or.inl hk2)⟩ hack_j d (Or.inl hd2) (by omega)).1
              omega
          have hst_eq : CL.start R t j = (decode (R.lt t j).reg).dhead := by
            simp only [CL.start, hk2, ↓reduceIte]
            exact if_pos ⟨d, hdl, hdt⟩
          rw [hst_eq] at hal
          obtain rfl : d = a := R.hlab (hdl.trans hal.symm)
          exact ⟨d, by rw [hhd]; exact hdl, cl_up_mono R H.root H.init ht hc hdt hup⟩
        · obtain ⟨a, hal, hup⟩ := hi.path4 c hc13 hne_c j hjt hjmt hj4t (Or.inr (Or.inr hk3))
          obtain ⟨d, hdl, -, hd_case⟩ := hc.mode.2.2.1 j hjt hjmt hj4t (Or.inr hk3)
          have hdt : TC.TreeAg R t d := by
            rcases hd_case with ⟨htr, -⟩ | ⟨h2, -⟩
            · exact htr
            · omega
          have hst_eq : CL.start R t j = (decode (R.lt t j).reg).dhead := by
            simp [CL.start, hk3]
          rw [hst_eq] at hal
          obtain rfl : d = a := R.hlab (hdl.trans hal.symm)
          exact ⟨d, by rw [hhd]; exact hdl, cl_up_mono R H.root H.init ht hc hdt hup⟩
  · have hdf_c : TC.DesigF R t c := by
      rcases htr_c with h1 | h3 | hdf
      · exact absurd (Or.inl h1) hc13
      · exact absurd (Or.inr h3) hc13
      · exact hdf
    have h2c : (R.lt t c).mem.data.val = 2 := by
      rcases hdf_c.1 with h | h; exact h; exact absurd (Or.inr h) hc13
    have hcm : (decode (R.lt t c).reg).mode = 0 :=
      hc.dsync.1 c hdf_c.1 hdf_c.2.1 (Or.inr (Or.inl hdf_c.2.2.1))
    have hc_dhead : (decode (R.lt t c).reg).dhead = R.lab c := by
      obtain ⟨a, hal, han, -⟩ := hc.mode.2.2.1 c hdf_c.1 hcm hdf_c.2.1 (Or.inl hdf_c.2.2.1)
      have := han hdf_c.2.2.1; have := hdf_c.2.2.2; omega
    have hack_c := cl_desigF_settled_acked R hc c hdf_c h2c hc13'
    refine ⟨c, ?_, Relation.ReflTransGen.refl⟩
    rcases hj_step with ⟨hjt, hjnt, hjmt, hhd⟩ | ⟨hjt, hj4t, hjmt, -, hdk⟩
    · have hds := hc.dsync.2 c ⟨hdf_c.1, hdf_c.2.1, hcm, Or.inr (Or.inl hdf_c.2.2.1)⟩ hack_c j hjt hjnt
      rw [hhd, hds.2.2.2.1 hjmt, hc_dhead]
    · have hag := hc.sync.1 c j hdf_c.1 hdf_c.2.1 hjt hj4t
      simp only [decRec, List.cons.injEq] at hag
      rcases hdk with ⟨hk1, -⟩ | ⟨-, hhd⟩
      · have := hdf_c.2.2.1; omega
      · rw [hhd, ← hag.2.2.2.2.2.1, hc_dhead]

set_option maxHeartbeats 800000 in
/-- One round keeps the `path` clause in stage `DEC`. -/
theorem CL.succ_path4 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 t : ℕ}
    (H : CL.Hyp R t0 (t + 1)) (ht : t0 ≤ t) {home : Fin k → Fin n} {disc : Fin k → ℕ}
    (hc : TC.Cert R t home disc) (hi : CL.InvS R t home) :
    CL.Path4 R (t + 1) (TC.nextHome R (t + 1) home) := by
  classical
  have hc' := TC.cert_succ R H.root H.init ht hc
  have hexh3' := CL.succ_exh3 R H ht hc hi
  intro c hc13' hne' j hj hjm hj4 hjk
  have htr_c := cl_owner_tree R H.root H.init ht hc c hc13'
  have hkeep_c := TC.tree_keep R H.root H.init ht hc c htr_c
  have hnh_c := hkeep_c.2.2.2.2.2.2.1
  have hne_c : ¬ CL.Exh R t (home c) := fun h => hne' (hnh_c.symm ▸ cl_exh_mono h)
  by_cases hc_old : (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3
  · have hfrom4 : ∀ w, IsMember R t w → (decode (R.lt t w).reg).stage = 4 →
        (decode (R.lt t w).reg).mode = 0 →
        (decode (R.lt (t + 1) j).reg).dkind = (decode (R.lt t w).reg).dkind →
        (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t w).reg).head →
        (decode (R.lt (t + 1) j).reg).dhead = (decode (R.lt t w).reg).dhead →
        ∃ a, R.lab a = CL.start R (t + 1) j ∧ CL.Up R (t + 1) a c := by
      intro w hw hw4 hwm hdk hhd hdh
      have hwk : (decode (R.lt t w).reg).dkind = 1 ∨ (decode (R.lt t w).reg).dkind = 2 ∨
          (decode (R.lt t w).reg).dkind = 3 := by omega
      obtain ⟨a, hal, hup⟩ := hi.path4 c hc_old hne_c w hw hwm hw4 hwk
      rcases hjk with hk1 | hk2 | hk3
      · have hst1 : CL.start R t w = (decode (R.lt t w).reg).head := by simp [CL.start, ← hdk, hk1]
        have hst1' : CL.start R (t + 1) j = (decode (R.lt (t + 1) j).reg).head := by simp [CL.start, hk1]
        rw [hst1] at hal; rw [hst1', hhd]
        obtain ⟨a', ha'l, ha't, -⟩ := hc.mode.1 w hw hwm
        obtain rfl : a = a' := (R.hlab (ha'l.trans hal.symm)).symm
        exact ⟨a, hal, cl_up_mono R H.root H.init ht hc ha't hup⟩
      · obtain ⟨d, hdl, -, -⟩ := hc.mode.2.2.1 w hw hwm hw4 (Or.inl (by omega))
        by_cases hdt : TC.TreeAg R t d
        · have hdt' := (TC.tree_keep R H.root H.init ht hc d hdt).1
          have hst2 : CL.start R t w = (decode (R.lt t w).reg).dhead := by
            simp only [CL.start, show (decode (R.lt t w).reg).dkind = 2 by omega, ↓reduceIte]
            exact if_pos ⟨d, hdl, hdt⟩
          have hst2' : CL.start R (t + 1) j = (decode (R.lt (t + 1) j).reg).dhead := by
            simp only [CL.start, hk2, ↓reduceIte]
            exact if_pos ⟨d, hdl.trans hdh.symm, hdt'⟩
          rw [hst2] at hal; rw [hst2', hdh]
          obtain rfl : d = a := R.hlab (hdl.trans hal.symm)
          exact ⟨d, hdl, cl_up_mono R H.root H.init ht hc hdt hup⟩
        · have hst2 : CL.start R t w = (decode (R.lt t w).reg).head := by
            simp only [CL.start, show (decode (R.lt t w).reg).dkind = 2 by omega, ↓reduceIte]
            exact if_neg (fun ⟨a', ha'l, ha't⟩ => hdt (R.hlab (ha'l.trans hdl.symm) ▸ ha't))
          rw [hst2] at hal
          obtain ⟨a', ha'l, ha't, -⟩ := hc.mode.1 w hw hwm
          obtain rfl : a = a' := (R.hlab (ha'l.trans hal.symm)).symm
          have hup' := cl_up_mono R H.root H.init ht hc ha't hup
          by_cases hdt' : TC.TreeAg R (t + 1) d
          · have hfr := TC.tree_fresh R H.root H.init ht hc d hdt' hdt
            have hd_df := hfr.1
            have hd_par := (hc'.recd.1 d hd_df).1
            have hd_hd : (decode (R.lt (t + 1) d).reg).head = R.lab a := by
              obtain ⟨-, -, hhd', -⟩ := hc'.group.2.1 j d hj hd_df.1 hj4 hd_df.2.1
              rw [← hhd', hhd, hal]
            have hst2' : CL.start R (t + 1) j = (decode (R.lt (t + 1) j).reg).dhead := by
              simp only [CL.start, hk2, ↓reduceIte]
              exact if_pos ⟨d, hdl.trans hdh.symm, hdt'⟩
            rw [hst2']
            exact ⟨d, hdl.trans hdh.symm, Relation.ReflTransGen.head (by rw [hd_par, hd_hd]) hup'⟩
          · have hst2' : CL.start R (t + 1) j = (decode (R.lt (t + 1) j).reg).head := by
              simp only [CL.start, hk2, ↓reduceIte]
              exact if_neg (fun ⟨a'', ha''l, ha''t⟩ => hdt' (R.hlab (ha''l.trans (hdl.trans hdh.symm).symm) ▸ ha''t))
            rw [hst2', hhd]
            exact ⟨a, hal, hup'⟩
      · have hst3 : CL.start R t w = (decode (R.lt t w).reg).dhead := by
          simp [CL.start, show (decode (R.lt t w).reg).dkind = 3 by omega]
        have hst3' : CL.start R (t + 1) j = (decode (R.lt (t + 1) j).reg).dhead := by
          simp [CL.start, hk3]
        rw [hst3] at hal; rw [hst3', hdh]
        obtain ⟨d, hdl, -, hd_case⟩ := hc.mode.2.2.1 w hw hwm hw4 (Or.inr (by omega))
        have hdt : TC.TreeAg R t d := by
          rcases hd_case with ⟨htr, -⟩ | ⟨h2, -⟩; exact htr; omega
        obtain rfl : d = a := R.hlab (hdl.trans hal.symm)
        exact ⟨d, hdl, cl_up_mono R H.root H.init ht hc hdt hup⟩
    by_cases haj : j ∈ R.act t
    swap
    · have hid := (R.hidle t j haj).2
      exact hfrom4 j (by unfold IsMember at hj ⊢; rw [hid] at hj; exact hj)
        (by rw [← hid]; exact hj4) (by rw [← hid]; exact hjm)
        (by rw [hid]) (by rw [hid]) (by rw [hid])
    · obtain ⟨out, hst, hreg, hrol, hpos⟩ := TC.tk_bridge R t j haj (hc.basic.1 j) (hc.basic.2.1 j)
      have hsc : ∀ x ∈ (decode (R.lt t j).reg).toList, x ≤ k + D + 8 := by
        have := sh_run_selfOk R t j; rw [hc.basic.1 j] at this; exact this
      have h4' : out.reg.stage = 4 := by rw [hreg] at hj4; simp [finish, cl_viewOf_r, sh_stage_clamp] at hj4; omega
      have hm0' : out.reg.mode = 0 := by rw [hreg] at hjm; simp [finish, cl_viewOf_r, cl_clamp_mode] at hjm; omega
      have hmem' : out.role = 2 ∨ out.role = 3 := by unfold IsMember at hj; rw [hrol] at hj; exact hj
      rcases (by have := hc.basic.2.1 j; have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt; omega :
          (R.lt t j).mem.data.val = 1 ∨ (R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) with
          h1j | h23j
      · -- j vacated from role 1 to role 3! Match a group member w at t!
        have hrole : (viewOf (R.lt t j)).role = 1 := h1j
        simp only [step, hrole] at hst; unfold stepSettled at hst; dsimp only at hst
        split at hst
        · rw [← hst] at hmem'; simp at hmem'
        · rename_i g0 hg0
          split_ifs at hst with hcond hvac
          · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
            obtain ⟨⟨hdecs_len, htk⟩, hg04⟩ := hcond
            obtain ⟨w, rfl, hw, hw4, hwm, hwh, hwp, htkw, -, -, hagree⟩ :=
              cl_settled_ack_info R hc j h1j g0 hg0 hdecs_len htk hg04
            have hrec_w := hc.recd.2 w j hw hw4 hwm hwp.symm hwh.symm (Or.inl h1j) htkw
            have hsc_w : ∀ x ∈ (decode (R.lt t w).reg).toList, x ≤ k + D + 8 := by
              have := sh_run_selfOk R t w; rw [hc.basic.1 w] at this; exact this
            have hagree' : decideDfs (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
                (viewOf (R.lt t j))
                ((sh_osOf (coLights (R.pos t) (R.lt t) j)).filter
                  (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t j)).lab))
                (viewOf (R.lt t w)).r.gsz =
              decideDfs (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
                (viewOf (R.lt t j)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz := hagree
            have hdk_eq : (decode (R.lt (t + 1) j).reg).dkind = (decode (R.lt t w).reg).dkind := by
              have h1 := congrArg Reg.dkind hrec_w
              simp only [withDec] at h1
              have hle : (decode (R.lt t w).reg).dkind ≤ k + D + 8 := hsc_w _ (by simp [Reg.toList])
              rw [hreg, ← hst]; simp only [finish, TC.bs_clamp_dkind, withDec]
              rw [hagree', ← hwp, ← h1]; omega
            have hhd_eq : (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t w).reg).head := by
              rw [hreg, ← hst, hwh]; simp only [finish, cl_clamp_head, withDec, viewOf, R.label_eq, Option.getD_some]
              have := R.hlabk j; omega
            have hdh_eq : (decode (R.lt (t + 1) j).reg).dhead = (decode (R.lt t w).reg).dhead := by
              have h1 := congrArg Reg.dhead hrec_w
              simp only [withDec] at h1
              have hle : (decode (R.lt t w).reg).dhead ≤ k + D + 8 := hsc_w _ (by simp [Reg.toList])
              rw [hreg, ← hst]; simp only [finish, cl_clamp_dhead, withDec]
              rw [hagree', ← hwp, ← h1]; omega
            exact hfrom4 w hw hw4 hwm hdk_eq hhd_eq hdh_eq
          · rw [← hst] at hmem'; simp at hmem'
          · rw [← hst] at hmem'; simp at hmem'
      · have hstep : stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
            (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out := by
          rcases h23j with h2 | h3 <;> simp only [step, show (viewOf (R.lt t j)).role = _ from ‹_›] at hst <;> exact hst
        rcases cl_stepMember_stage4_cases _ _ _ _ (hstep ▸ h4') (hstep ▸ hm0') (hstep ▸ hmem') with
            ⟨hj4t, hjmt, hdk_eq, hhd_eq, hdh_eq⟩ | ⟨hj3t, hjmt, hhd_eq, ov, hov, hcnt, -, -, hdt_eq⟩ <;> (try simp only [cl_viewOf_r] at hj4t hjmt) <;> (try simp only [cl_viewOf_r] at hj3t hjmt)
        · rw [hstep] at hdk_eq hhd_eq hdh_eq
          have h1 : (decode (R.lt t j).reg).dkind ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
          have h2 : (decode (R.lt t j).reg).head ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
          have h3 : (decode (R.lt t j).reg).dhead ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
          exact hfrom4 j h23j hj4t hjmt
            (by rw [hreg]; simp [finish, cl_viewOf_r, TC.bs_clamp_dkind, hdk_eq]; omega)
            (by rw [hreg]; simp [finish, cl_viewOf_r, cl_clamp_head, hhd_eq]; omega)
            (by rw [hreg]; simp [finish, cl_viewOf_r, cl_clamp_dhead, hdh_eq]; omega)
        · rw [hstep] at hhd_eq hdt_eq
          have hhd_le : (decode (R.lt t j).reg).head ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
          have hhd' : (decode (R.lt (t + 1) j).reg).head = (decode (R.lt t j).reg).head := by
            rw [hreg]; simp [finish, cl_viewOf_r, cl_clamp_head, hhd_eq]; omega
          obtain ⟨o, hol, hup_o⟩ := hi.path c hc_old hne_c j h23j hjmt (by omega)
          obtain ⟨o', ho'l, ho't, -⟩ := hc.mode.1 j h23j hjmt
          obtain rfl : o = o' := (R.hlab (ho'l.trans hol.symm)).symm
          have hup_o' := cl_up_mono R H.root H.init ht hc ho't hup_o
          have hov_p := List.find?_some hov
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hov_p
          obtain ⟨o'', hpo'', rfl⟩ : ∃ o'', R.pos t o'' = R.pos t j ∧ viewOf (R.lt t o'') = ov := by
            rcases List.mem_cons.mp (List.mem_of_find?_eq_some hov) with rfl | hmem_os
            · exact ⟨j, rfl, rfl⟩
            · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t j ov hmem_os; exact ⟨a, hpa, rfl⟩
          obtain rfl : o = o'' := by
            have h : o'' = o := R.hlab (by simpa [viewOf, R.label_eq, ← hol] using hov_p.1)
            exact h.symm
          have ho_role : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o :=
            hov_p.2.imp id (fun hm => (TC.isMem_viewOf _).mp hm)
          have hpj' : R.pos (t + 1) j = R.pos t j := by
            have hmv : out.move = none := by
              rw [← hstep]
              exact (cl_stepMember_stage3_stay (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
                (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) hj3t hjmt).1
            rw [hpos, hmv]; rfl
          have hdt' : (decode (R.lt (t + 1) j).reg).dtgt = 1 - (decode (R.lt t o).reg).tick := by
            rw [hreg]; simp [finish, cl_viewOf_r, cl_clamp_dtgt, hdt_eq]; omega
          have hna' : ¬ TC.Acked R (t + 1) j :=
            cl_fresh_not_acked R hc j o h23j hj3t hjmt hol.symm hpo'' ho_role
              hpj' (hhd'.trans hol.symm) hdt' hcnt (fun w hw hw4 => (H.prior t ht (by omega) w hw hw4).1)
          rcases hjk with hk1 | hk2 | hk3
          · have hst1' : CL.start R (t + 1) j = (decode (R.lt (t + 1) j).reg).head := by simp [CL.start, hk1]
            rw [hst1', hhd']
            exact ⟨o, hol, hup_o'⟩
          · obtain ⟨d, hdl, -, hd_case⟩ := hc'.mode.2.2.1 j hj hjm hj4 (Or.inl hk2)
            by_cases hdt' : TC.TreeAg R (t + 1) d
            · have hd_df : TC.DesigF R (t + 1) d := by
                have hunvis := cl_notAcked_kind2_unvis R hc' j hj hj4 hjm hk2 hna'
                rcases hdt' with h1 | h3 | hdf
                · exfalso
                  rcases hd_case with ⟨-, hhd_mv⟩ | ⟨-, hd2, -⟩
                  · exact hunvis (hhd_mv ▸ hc'.homes.2.1 d (Or.inl h1))
                  · omega
                · exfalso
                  rcases hd_case with ⟨-, hhd_mv⟩ | ⟨-, hd2, -⟩
                  · exact hunvis (hhd_mv ▸ hc'.homes.2.1 d (Or.inr h3))
                  · omega
                · exact hdf
              have hd_par := (hc'.recd.1 d hd_df).1
              have hd_hd : (decode (R.lt (t + 1) d).reg).head = R.lab o := by
                obtain ⟨-, -, hhd_d, -⟩ := hc'.group.2.1 j d hj hd_df.1 hj4 hd_df.2.1
                rw [← hhd_d, hhd', hol]
              have hst2' : CL.start R (t + 1) j = (decode (R.lt (t + 1) j).reg).dhead := by
                simp only [CL.start, hk2, ↓reduceIte]
                exact if_pos ⟨d, hdl, hdt'⟩
              rw [hst2']
              exact ⟨d, hdl, Relation.ReflTransGen.head (by rw [hd_par, hd_hd]) hup_o'⟩
            · have hst2' : CL.start R (t + 1) j = (decode (R.lt (t + 1) j).reg).head := by
                simp only [CL.start, hk2, ↓reduceIte]
                exact if_neg (fun ⟨a', ha'l, ha't⟩ => hdt' (R.hlab (ha'l.trans hdl.symm) ▸ ha't))
              rw [hst2', hhd']
              exact ⟨o, hol, hup_o'⟩
          · have ho13' := hc'.mode.2.1 j hj hjm (by omega) o (hol.trans hhd'.symm)
            have hexh_o := hexh3' j hj hjm hj4 hk3 o (hol.trans hhd'.symm) ho13'
            have hne_oc : o ≠ c := fun h => hne' (h ▸ hexh_o)
            rcases Relation.ReflTransGen.cases_head hup_o' with rfl | ⟨p, hp_step, hp_up⟩
            · exact absurd rfl hne_oc
            · unfold TC.Acked at hna'; push Not at hna'
              obtain ⟨o1, hpo1, hol1, ho1r, htk1⟩ := hna'
              obtain rfl : o = o1 := (R.hlab (hol1.trans (hol.trans hhd'.symm).symm)).symm
              have hrec_j := hc'.recd.2 j o hj hj4 hjm hpo1 (hol.trans hhd'.symm) ho1r htk1
              have hdh_eq : (decode (R.lt (t + 1) j).reg).dhead =
                  (decode (R.lt (t + 1) o).reg).par - 1 := by
                have hk3_eq := congrArg Reg.dkind hrec_j
                have hdh_r := congrArg Reg.dhead hrec_j
                simp only [withDec] at hk3_eq hdh_r
                rw [hdh_r]
                exact cl_decideDfs_kind3_head _ _ _ _ _ (by rw [← hk3_eq]; exact hk3)
              have hst3' : CL.start R (t + 1) j = (decode (R.lt (t + 1) j).reg).dhead := by
                simp [CL.start, hk3]
              rw [hst3', hdh_eq, hp_step]
              exact ⟨p, by omega, hp_up⟩
  · have hdf_c : TC.DesigF R t c := by
      rcases htr_c with h1 | h3 | hdf
      · exact absurd (Or.inl h1) hc_old
      · exact absurd (Or.inr h3) hc_old
      · exact hdf
    have hcm : (decode (R.lt t c).reg).mode = 0 :=
      hc.dsync.1 c hdf_c.1 hdf_c.2.1 (Or.inr (Or.inl hdf_c.2.2.1))
    have hc_dhead : (decode (R.lt t c).reg).dhead = R.lab c := by
      obtain ⟨a, hal, han, -⟩ := hc.mode.2.2.1 c hdf_c.1 hcm hdf_c.2.1 (Or.inl hdf_c.2.2.1)
      have := han hdf_c.2.2.1; have := hdf_c.2.2.2; omega
    have h2c : (R.lt t c).mem.data.val = 2 := by
      rcases hdf_c.1 with h | h; exact h; exact absurd (Or.inr h) hc_old
    have hack_c := cl_desigF_settled_acked R hc c hdf_c h2c hc13'
    have hj_kept : IsMember R t j ∧ (decode (R.lt t j).reg).stage = 4 ∧
        (decode (R.lt (t + 1) j).reg).dkind = (decode (R.lt t j).reg).dkind ∧
        (decode (R.lt (t + 1) j).reg).dhead = (decode (R.lt t j).reg).dhead := by
      by_cases haj : j ∈ R.act t
      swap
      · have hid := (R.hidle t j haj).2
        exact ⟨by unfold IsMember at hj ⊢; rw [hid] at hj; exact hj,
          by rw [← hid]; exact hj4, by rw [hid], by rw [hid]⟩
      · obtain ⟨out, hst, hreg, hrol, -⟩ := TC.tk_bridge R t j haj (hc.basic.1 j) (hc.basic.2.1 j)
        have hsc : ∀ x ∈ (decode (R.lt t j).reg).toList, x ≤ k + D + 8 := by
          have := sh_run_selfOk R t j; rw [hc.basic.1 j] at this; exact this
        have h4' : out.reg.stage = 4 := by rw [hreg] at hj4; simp [finish, cl_viewOf_r, sh_stage_clamp] at hj4; omega
        have hm0' : out.reg.mode = 0 := by rw [hreg] at hjm; simp [finish, cl_viewOf_r, cl_clamp_mode] at hjm; omega
        have hmem' : out.role = 2 ∨ out.role = 3 := by unfold IsMember at hj; rw [hrol] at hj; exact hj
        rcases (by have := hc.basic.2.1 j; have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt; omega :
            (R.lt t j).mem.data.val = 1 ∨ (R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) with
            h1j | h23j
        · exfalso
          have hrole : (viewOf (R.lt t j)).role = 1 := h1j
          simp only [step, hrole] at hst; unfold stepSettled at hst; dsimp only at hst
          split at hst
          · rw [← hst] at hmem'; simp at hmem'
          · rename_i g0 hg0
            split_ifs at hst with hcond hvac
            · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
              obtain ⟨⟨hdecs_len, htk⟩, hg04⟩ := hcond
              obtain ⟨w, rfl, hw, hw4, -, hwh, -, htkw, -, -, -⟩ :=
                cl_settled_ack_info R hc j h1j g0 hg0 hdecs_len htk hg04
              obtain ⟨-, -, hch_eq, -⟩ := hc.group.2.1 c w hdf_c.1 hw hdf_c.2.1 hw4
              have hag := hc.sync.1 c w hdf_c.1 hdf_c.2.1 hw hw4
              simp only [decRec, List.cons.injEq] at hag
              have hpc : R.pos t c = R.pos t j := by
                obtain ⟨o', ho', -, hh⟩ := hc.mode.1 c hdf_c.1 hcm
                obtain rfl : j = o' := (R.hlab (ho'.trans (hch_eq.trans hwh))).symm
                have hbase : TC.baseOf R t c = R.pos t c := by simp [TC.baseOf, hdf_c.2.1]
                rw [hbase] at hh
                exact hh.symm.trans (hc.tree.1 j h1j).symm
              have := hack_c j hpc.symm (hch_eq.trans hwh).symm (Or.inl h1j)
              omega
            · rw [← hst] at hmem'; simp at hmem'
            · rw [← hst] at hmem'; simp at hmem'
        · have hstep : stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
              (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out := by
            rcases h23j with h2 | h3 <;> simp only [step, show (viewOf (R.lt t j)).role = _ from ‹_›] at hst <;> exact hst
          rcases cl_stepMember_stage4_cases _ _ _ _ (hstep ▸ h4') (hstep ▸ hm0') (hstep ▸ hmem') with
              ⟨hj4t, -, hdk_eq, -, hdh_eq⟩ | ⟨hj3t, -⟩ <;> (try simp only [cl_viewOf_r] at hj4t) <;> (try simp only [cl_viewOf_r] at hj3t)
          · rw [hstep] at hdk_eq hdh_eq
            have h1 : (decode (R.lt t j).reg).dkind ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
            have h2 : (decode (R.lt t j).reg).dhead ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
            exact ⟨h23j, hj4t,
              by rw [hreg]; simp [finish, cl_viewOf_r, TC.bs_clamp_dkind, hdk_eq]; omega,
              by rw [hreg]; simp [finish, cl_viewOf_r, cl_clamp_dhead, hdh_eq]; omega⟩
          · exfalso
            have := (hc.dsync.2 c ⟨hdf_c.1, hdf_c.2.1, hcm, Or.inr (Or.inl hdf_c.2.2.1)⟩ hack_c j h23j (by omega)).1
            omega
    have hag := hc.sync.1 c j hdf_c.1 hdf_c.2.1 hj_kept.1 hj_kept.2.1
    simp only [decRec, List.cons.injEq] at hag
    have hjk2' : (decode (R.lt (t + 1) j).reg).dkind = 2 := by
      rw [hj_kept.2.2.1, ← hag.1, hdf_c.2.2.1]
    have hjdh' : (decode (R.lt (t + 1) j).reg).dhead = R.lab c := by
      rw [hj_kept.2.2.2, ← hag.2.2.2.2.2.1, hc_dhead]
    have hst_c : CL.start R (t + 1) j = R.lab c := by
      simp only [CL.start, hjk2', ↓reduceIte]
      rw [if_pos ⟨c, hjdh'.symm, TC.ts_tree_of_owner R (t + 1) c hc13'⟩, hjdh']
    exact ⟨c, hst_c.symm, Relation.ReflTransGen.refl⟩

theorem CL.invS_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 t : ℕ}
    (H : CL.Hyp R t0 (t + 1)) (ht : t0 ≤ t) {home : Fin k → Fin n} {disc : Fin k → ℕ}
    (hc : TC.Cert R t home disc) (hi : CL.InvS R t home) :
    CL.InvS R (t + 1) (TC.nextHome R (t + 1) home) :=
  ⟨CL.succ_ptr R H ht hc hi, CL.succ_path R H ht hc hi, CL.succ_path4 R H ht hc hi,
    CL.succ_desigPar R H ht hc hi, CL.succ_desigPtr R H ht hc hi, CL.succ_exh3 R H ht hc hi⟩

open Classical in
/-- **The closed-DFS invariant on every round** after the start phase, jointly with the traversal
certificate (same ghost homes). -/
theorem CL.inv_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hbasic : ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧
      1 ≤ (R.lt u i).mem.data.val ∧ (R.lt u i).mem.data.val ≤ 3)
    (hgroup : ∀ u, t0 ≤ u → Barrier R u → ∃ G m, (Finset.univ.filter (fun i => IsMember R u i)).card = G ∧ m ≤ 2 ∧
        ∀ i j, IsMember R u i → IsMember R u j →
          (decode (R.lt u i).reg).gsz = G ∧ (decode (R.lt u i).reg).mode = m ∧
          (m = 0 → (decode (R.lt u i).reg).head = (decode (R.lt u j).reg).head) ∧
          (m ≠ 0 → (decode (R.lt u i).reg).carry = (decode (R.lt u j).reg).carry))
    (howner : ∀ u, t0 ≤ u →
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode = 0 →
        ∃ o, R.lab o = (decode (R.lt u i).reg).head ∧ R.pos u o = R.pos u i ∧
          ((R.lt u o).mem.data.val = 1 ∨ IsMember R u o)) ∧
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode ≠ 0 →
        ∃ o, R.pos u o = R.pos u i ∧ (R.lt u o).mem.data.val = 1))
    {t : ℕ} (ht : t0 ≤ t)
    (hprior : ∀ s, t0 ≤ s → s ≤ t → ∀ j, IsMember R s j →
      (decode (R.lt s j).reg).stage = 4 →
      (decode (R.lt s j).reg).dkind ≠ 6 ∧
      ((decode (R.lt s j).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
        ∃ hp : (decode (R.lt s j).reg).dport < D,
          (decode (R.lt s j).reg).dport < R.G.degree (R.pos s j) ∧
            R.G.nbr (R.pos s j) ⟨(decode (R.lt s j).reg).dport, hp⟩ ≠ R.pos s j)) :
    ∃ home disc, TC.Cert R t home disc ∧ CL.Inv R t home := by
  obtain ⟨home0, disc0, hc0⟩ := CL.cert_from R hroot hinit t0 le_rfl
  have key : ∀ u, t0 ≤ u → u ≤ t → ∃ home disc, TC.Cert R u home disc ∧ CL.InvS R u home := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => ⟨home0, disc0, hc0, CL.invS_init R hinit home0⟩
    | succ u hu ih =>
      intro hut
      obtain ⟨home, disc, hc, hi⟩ := ih (by omega)
      exact ⟨_, _, TC.cert_succ R hroot hinit hu hc,
        CL.invS_succ R ⟨hroot, hinit, hbasic, hgroup, howner,
          fun s h1 h2 => hprior s h1 (le_trans h2 hut)⟩ hu hc hi⟩
  obtain ⟨home, disc, hc, hi⟩ := key t ht le_rfl
  exact ⟨home, disc, hc, hi.toInv⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
