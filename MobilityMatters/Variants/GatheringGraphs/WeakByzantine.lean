module

public import MobilityMatters.Papers.GatheringModel

@[expose] public section

/-!
# Variant `gathering-graphs/weak-byzantine`: weakly Byzantine agents

Survey (`problems/gathering-graphs.json`): static undirected anonymous port-labelled
networks, synchronous rounds, agents with unique labels, up to `f` weakly Byzantine agents
(they may move arbitrarily and say anything but cannot change their label).  With `n`
unknown, `f + 2` good agents are necessary and sufficient (Dieudonné, Pelc and Peleg 2014);
with `n` known one good agent suffices.

**Model.**  The faithful gathering model `Papers/GatheringModel.lean` (anonymous nodes, local
port numbers, co-located agents exchange everything, adversarial wake-up, open-loop Byzantine
behaviour, termination as a halting state, unlimited memory: the algorithm is quantified over
every memory type).  The generated model `Survey.GatheringGraphs.Models.model_weak_byzantine` is not used here; this
module uses `GatheringModel`
(the other variant of the paper, `byzantine`, proves Theorem 4.7 there).  The networks
`G_{k,m}` are built here (`net`): ports `0 .. 3k-2` are the colours `1 .. 3k-1` of the paper
shifted by one, and `rev v p = p` (symmetric numbering).  The class `C_k` is
`m ≥ 4` even.  The instances allowed (`Allowed`) are those of the proof: distinct start
nodes, distinct labels, all agents woken in round 0, weakly Byzantine, at most `f` Byzantine,
exactly `f + 1` good agents.  Restricting the adversary makes the impossibility stronger.

| source (statement, page) | Lean name | status |
|---|---|---|
| §3, p. 1:16, the networks `G_{k,m}` and the class `C_k` | `net`, `Cfg`, `paperK` | DEFINED (`k` even needed: `partner_surj`) |
| §1.2, p. 1:3-4, weakly Byzantine gathering with termination | `Allowed`, `SolvesClass` (over `GatheringModel.GathersWithTermination`) | DEFINED |
| §3, p. 1:16-17, **Theorem 3.11** (`f + 1` good agents cannot gather with termination in some network of `C_k`, for `k = f+1` or `f+2` even, `f ≥ 1`, any algorithm and memory) | `Cfg.not_solvesClass` (general even `k ≥ f + 1`), `theorem3_11` (paper's `k`) | PROVED, following the paper's proof (executions `E` on `G_{k,4}` and `E'` on `G_{k,4t+2}`, Byzantine agents mimic `E` towards agent 1, `Cfg.agree_le`; far agents cannot reach agent 1 in `t` rounds, `Cfg.far_ne`) |
| non-vacuity of the goal in the model | `single_good_agent_gathers` (one good agent halts at once) | PROVED (the matching algorithm for `f + 2` agents is not formalised) |
| §3, p. 1:13, Theorem 3.6 (`n` known, any number of good agents, `4n⁴·P(n, log L)` rounds) | — | STATED ONLY |
| §3, p. 1:15, Theorem 3.10 (`n` unknown, `f + 2` good agents, polynomial time) | — | STATED ONLY |

**Gaps in the paper's proof (checked against the PDF).**  The proof says a Byzantine agent not
meeting agent 1 goes "to some node different from that occupied by agent 1 but situated in
the same cluster"; moving there needs an edge, which exists inside a cluster (a clique) and
between consecutive clusters; this is `step_exists`, which uses `k` even for the colouring
of the clique.  Nothing else was needed.  The theorem is stated for `f ≥ 1`, as in the paper.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (c), a result in its own model. `theorem3_11` and `Cfg.not_solvesClass` are stated in `Papers.GatheringModel` on the explicit networks `G_{k,m}`, with the restricted adversary `Allowed`. Record `gathering-graphs/weak-byzantine/lower_bound/Dieudonne2014Mischief` (bound `f+2` on the measure `team`) has no generated declaration (catalogue linkage `UNSUPPORTED_OR_COMMENT_ONLY`), because the generated model `Survey.GatheringGraphs.Models.model_weak_byzantine` has no quantity `f`. A bridge needs a fault-budget parameter in the generated model, plus a translation of `GatheringModel.GathersWithTermination` and the open-loop weakly Byzantine agents into that model. The other weak-byzantine rows (`obligation_Dieudonne2014Mischief_weak_byzantine_0`, and `obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1`, proved in `Survey.GatheringGraphs.HiroseImpossibility`) do not use this file. Reachable only from the library root.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace MobilityMatters.Variants.GatheringGraphs.WeakByzantine

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.GatheringModel

/-! ## Arithmetic of the networks `G_{k,m}` -/

/-- Colour `c < k-1` of the edges inside a cluster of `k` nodes (round-robin schedule on
`Z_{k-1} ∪ {∞}`): the partner of node `a`. -/
def partner (k c a : ℕ) : ℕ :=
  if a = k - 1 then c else if a = c then k - 1 else
    if 2 * c + (k - 1) - a < k - 1 then 2 * c + (k - 1) - a
    else if 2 * c + (k - 1) - a < 2 * (k - 1) then 2 * c + (k - 1) - a - (k - 1)
    else 2 * c + (k - 1) - a - 2 * (k - 1)

/-- `r - a` modulo `k`: the colour `r` of the edge between consecutive clusters joins `a` and
`b` when `a + b ≡ r`. -/
def sub (k r a : ℕ) : ℕ := if a ≤ r then r - a else r + k - a

theorem partner_lt {k c a : ℕ} (hk : 2 ≤ k) (hc : c < k - 1) (ha : a < k) :
    partner k c a < k := by
  unfold partner; split_ifs <;> omega

theorem partner_invol {k c a : ℕ} (hk : 2 ≤ k) (hc : c < k - 1) (ha : a < k) :
    partner k c (partner k c a) = a := by
  unfold partner; split_ifs <;> omega

theorem partner_inj {k c c' a : ℕ} (hk : 2 ≤ k) (he : k % 2 = 0) (hc : c < k - 1) (hc' : c' < k - 1)
    (ha : a < k) (h : partner k c a = partner k c' a) : c = c' := by
  unfold partner at h; split_ifs at h <;> omega

theorem partner_surj {k a b : ℕ} (hk : 2 ≤ k) (he : k % 2 = 0) (ha : a < k) (hb : b < k)
    (hab : a ≠ b) : ∃ c, c < k - 1 ∧ partner k c a = b := by
  by_cases h1 : a = k - 1
  · exact ⟨b, by omega, by unfold partner; split_ifs <;> omega⟩
  by_cases h2 : b = k - 1
  · exact ⟨a, by omega, by unfold partner; split_ifs <;> omega⟩
  by_cases h3 : (a + b) % 2 = 0
  · exact ⟨(a + b) / 2, by omega, by unfold partner; split_ifs <;> omega⟩
  · by_cases h4 : a + b < k - 1
    · exact ⟨(a + b + (k - 1)) / 2, by omega, by unfold partner; split_ifs <;> omega⟩
    · exact ⟨(a + b - (k - 1)) / 2, by omega, by unfold partner; split_ifs <;> omega⟩

theorem sub_lt {k r a : ℕ} (hr : r < k) (ha : a < k) : sub k r a < k := by
  unfold sub; split_ifs <;> omega

theorem sub_invol {k r a : ℕ} (hr : r < k) (ha : a < k) : sub k r (sub k r a) = a := by
  unfold sub; split_ifs <;> omega

theorem sub_inj {k r r' a : ℕ} (hr : r < k) (hr' : r' < k) (ha : a < k)
    (h : sub k r a = sub k r' a) : r = r' := by
  unfold sub at h; split_ifs at h <;> omega

/-- The next cluster on the ring of `m` clusters. -/
def succ (m i : ℕ) : ℕ := if i + 1 < m then i + 1 else 0
/-- The previous cluster. -/
def pred (m i : ℕ) : ℕ := if i = 0 then m - 1 else i - 1

/-- The type of a port: `0` inside the cluster, `1` and `2` towards the neighbouring clusters
(the colours `k..2k-1` and `2k..3k-1` of the paper). -/
def ptype (k p : ℕ) : ℕ := if p < k - 1 then 0 else if p < 2 * k - 1 then 1 else 2

/-- The cluster reached through a port of type `t` from cluster `i`: for `i` even, type 1 goes
to `C_{i+1}` and type 2 to `C_{i-1}`; for `i` odd the reverse. -/
def cl (m i t : ℕ) : ℕ :=
  if t = 0 then i else
    if (t = 1 ∧ i % 2 = 0) ∨ (t = 2 ∧ i % 2 = 1) then succ m i else pred m i

/-- The index of the node reached through the port `p` from the node of index `a`. -/
def ix (k a p : ℕ) : ℕ :=
  if p < k - 1 then partner k p a
  else if p < 2 * k - 1 then sub k (p - (k - 1)) a else sub k (p - (2 * k - 1)) a

theorem ptype_le (k p : ℕ) : ptype k p ≤ 2 := by unfold ptype; split_ifs <;> omega

theorem cl_lt {m i : ℕ} (t : ℕ) (hm : 4 ≤ m) (hi : i < m) : cl m i t < m := by
  unfold cl succ pred; split_ifs <;> omega

theorem cl_invol {m i : ℕ} (t : ℕ) (hm : 4 ≤ m) (he : m % 2 = 0) (hi : i < m) (ht : t ≤ 2) :
    cl m (cl m i t) t = i := by
  unfold cl succ pred; split_ifs <;> first | omega | (simp_all <;> omega)

theorem ix_lt {k a p : ℕ} (hk : 2 ≤ k) (ha : a < k) (hp : p < 3 * k - 1) : ix k a p < k := by
  unfold ix
  split_ifs
  · exact partner_lt hk (by assumption) ha
  · exact sub_lt (by omega) ha
  · exact sub_lt (by omega) ha

theorem ix_invol {k a p : ℕ} (hk : 2 ≤ k) (ha : a < k) (hp : p < 3 * k - 1) :
    ix k (ix k a p) p = a := by
  unfold ix
  split_ifs
  · exact partner_invol hk (by assumption) ha
  · exact sub_invol (by omega) ha
  · exact sub_invol (by omega) ha

theorem ix_inj_of_ptype {k a p q : ℕ} (hk : 2 ≤ k) (hke : k % 2 = 0) (ha : a < k) (hp : p < 3 * k - 1)
    (hq : q < 3 * k - 1) (ht : ptype k p = ptype k q) (h : ix k a p = ix k a q) : p = q := by
  unfold ptype at ht
  unfold ix at h
  split_ifs at ht h
  · exact partner_inj hk hke (by omega) (by omega) ha h
  all_goals first
    | omega
    | (have := sub_inj (k := k) (by omega) (by omega) ha h; omega)

theorem cl_ne {m i : ℕ} {t t' : ℕ} (hm : 4 ≤ m) (hi : i < m) (ht : t ≤ 2) (ht' : t' ≤ 2)
    (hne : t ≠ t') : cl m i t ≠ cl m i t' := by
  unfold cl succ pred; split_ifs <;> omega

/-- The network `G_{k,m}` of the paper (§3, p. 1:16): `m` clusters of `k` nodes each, in a
ring; two nodes are adjacent when they are in the same cluster or in consecutive clusters;
port numbers are symmetric (the *colour* of the edge), so `rev v p = p`.  The ports are
`0 .. 3k-2`, i.e. the colours `1 .. 3k-1` shifted by one.  (A node of the paper is `(i, a)`,
cluster `i`, index `a`.) -/
def net (k m : ℕ) (hk : 2 ≤ k) (hke : k % 2 = 0) (hm : 4 ≤ m) (he : m % 2 = 0) :
    PortGraph (Fin m × Fin k) (3 * k - 1) where
  degree _ := 3 * k - 1
  degree_le _ := le_refl _
  nbr v p := (⟨cl m v.1.val (ptype k p.val) , cl_lt _ hm v.1.isLt⟩,
              ⟨ix k v.2.val p.val, ix_lt hk v.2.isLt p.isLt⟩)
  nbr_inj v p q _ _ hpq h := by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    by_cases ht : ptype k p.val = ptype k q.val
    · exact hpq (Fin.ext (ix_inj_of_ptype hk hke v.2.isLt p.isLt q.isLt ht h.2))
    · exact cl_ne hm v.1.isLt (ptype_le _ _) (ptype_le _ _) ht h.1
  rev _ p := p
  rev_valid _ p _ := p.isLt
  rev_spec v p _ := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · exact cl_invol _ hm he v.1.isLt (ptype_le _ _)
    · exact ix_invol hk v.2.isLt p.isLt


/-! ## Local facts about the networks -/

section Local

variable {k : ℕ} (hk : 2 ≤ k) (hke : k % 2 = 0) {m : ℕ} (hm : 4 ≤ m) (he : m % 2 = 0)

theorem cl_parity (t i : ℕ) (hm : 4 ≤ m) (he : m % 2 = 0) (hi : i < m) :
    cl m i t % 2 = if t = 0 then i % 2 else (i + 1) % 2 := by
  unfold cl succ pred; split_ifs <;> omega

/-- Parity of the cluster and index of a node: two nodes related in this way look alike in the
networks `G_{k,4}` and `G_{k,4t+2}` (all the clusters of even index look alike, and all those
of odd index). -/
def Rel {m m' : ℕ} (x : Fin m' × Fin k) (y : Fin m × Fin k) : Prop :=
  x.1.val % 2 = y.1.val % 2 ∧ x.2 = y.2

theorem rel_nbr {m' : ℕ} (hm' : 4 ≤ m') (he' : m' % 2 = 0) {x : Fin m' × Fin k}
    {y : Fin m × Fin k} (h : Rel x y) (p : Fin (3 * k - 1)) :
    Rel ((net k m' hk hke hm' he').nbr x p) ((net k m hk hke hm he).nbr y p) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · show cl m' x.1.val (ptype k p.val) % 2 = cl m y.1.val (ptype k p.val) % 2
    rw [cl_parity _ _ hm' he' x.1.isLt, cl_parity _ _ hm he y.1.isLt]
    split_ifs <;> omega
  · apply Fin.ext
    show ix k x.2.val p.val = ix k y.2.val p.val
    rw [h2]

theorem cl_cases (t i : ℕ) :
    cl m i t = i ∨ cl m i t = succ m i ∨ cl m i t = pred m i := by
  unfold cl; split_ifs <;> simp

/-- Clusters move by at most one per step: the walk displaces the cluster by at most its
length, modulo `m`. -/
theorem walk_displacement (x : Fin m × Fin k) (w : List (Fin (3 * k - 1))) :
    ∃ δ : ℤ, |δ| ≤ w.length ∧
      ((reach (net k m hk hke hm he) x w).1.val : ℤ) ≡ x.1.val + δ [ZMOD m] := by
  induction w generalizing x with
  | nil => exact ⟨0, by simp, by simp [reach]⟩
  | cons p w ih =>
    obtain ⟨δ, hδ, hmod⟩ := ih ((net k m hk hke hm he).nbr x p)
    have hstep : ∃ e : ℤ, |e| ≤ 1 ∧
        (((net k m hk hke hm he).nbr x p).1.val : ℤ) ≡ x.1.val + e [ZMOD m] := by
      have hi := x.1.isLt
      show ∃ e : ℤ, |e| ≤ 1 ∧ ((cl m x.1.val (ptype k p.val) : ℕ) : ℤ) ≡ x.1.val + e [ZMOD m]
      rcases cl_cases (ptype k p.val) x.1.val with h | h | h
      · exact ⟨0, by simp, by rw [h]; simp⟩
      · refine ⟨1, by simp, ?_⟩
        rw [h]; unfold succ
        split_ifs with h1
        · push_cast; exact Int.ModEq.refl _
        · rw [Int.modEq_iff_dvd]; exact ⟨1, by push_cast; omega⟩
      · refine ⟨-1, by simp, ?_⟩
        rw [h]; unfold pred
        split_ifs with h1
        · rw [Int.modEq_iff_dvd]; exact ⟨-1, by omega⟩
        · rw [Int.modEq_iff_dvd]; exact ⟨0, by omega⟩
    obtain ⟨e, he1, hemod⟩ := hstep
    refine ⟨e + δ, ?_, ?_⟩
    · simp only [List.length_cons]; push_cast
      calc |e + δ| ≤ |e| + |δ| := abs_add_le _ _
        _ ≤ _ := by linarith
    · have h2 : ((reach (net k m hk hke hm he) x (p :: w)).1.val : ℤ) ≡
          (((net k m hk hke hm he).nbr x p).1.val : ℤ) + δ [ZMOD m] := hmod
      refine h2.trans ?_
      have := hemod.add_right δ
      simpa [add_assoc] using this


theorem ptype_one {k r : ℕ} (hk : 2 ≤ k) (hr : r < k) : ptype k ((k - 1) + r) = 1 := by
  unfold ptype; split_ifs <;> omega

theorem ptype_two {k r : ℕ} (hk : 2 ≤ k) (hr : r < k) : ptype k ((2 * k - 1) + r) = 2 := by
  unfold ptype; split_ifs <;> omega

theorem ix_one {k r a : ℕ} (hk : 2 ≤ k) (hr : r < k) : ix k a ((k - 1) + r) = sub k r a := by
  unfold ix
  split_ifs <;> first | omega | (congr 1; omega)

theorem ix_two {k r a : ℕ} (hk : 2 ≤ k) : ix k a ((2 * k - 1) + r) = sub k r a := by
  unfold ix
  split_ifs <;> first | omega | (congr 1; omega)

theorem cl_zero {m i : ℕ} : cl m i 0 = i := by simp [cl]

theorem cl_one_even {m i : ℕ} (h : i % 2 = 0) : cl m i 1 = succ m i := by simp [cl, h]
theorem cl_two_even {m i : ℕ} (h : i % 2 = 0) : cl m i 2 = pred m i := by simp [cl, h]
theorem cl_one_odd {m i : ℕ} (h : i % 2 = 1) : cl m i 1 = pred m i := by simp [cl, h]
theorem cl_two_odd {m i : ℕ} (h : i % 2 = 1) : cl m i 2 = succ m i := by simp [cl, h]

theorem port_exists_nat {i a j b : ℕ} (hk : 2 ≤ k) (hke : k % 2 = 0)
    (ha : a < k) (hb : b < k)
    (hj : j = i ∨ j = succ m i ∨ j = pred m i) :
    (i = j ∧ a = b) ∨ ∃ p : ℕ, p < 3 * k - 1 ∧ cl m i (ptype k p) = j ∧ ix k a p = b := by
  by_cases hab : i = j ∧ a = b
  · exact Or.inl hab
  right
  by_cases hij : j = i
  · have hne : a ≠ b := fun h => hab ⟨hij.symm, h⟩
    obtain ⟨c, hc, hcb⟩ := partner_surj hk hke ha hb hne
    refine ⟨c, by omega, ?_, ?_⟩
    · have : ptype k c = 0 := by unfold ptype; simp only [hc, ite_true]
      rw [this, cl_zero, hij]
    · unfold ix; simp only [hc, ite_true]; exact hcb
  · obtain ⟨r, hr, hrab⟩ : ∃ r, r < k ∧ sub k r a = b :=
      ⟨if a + b < k then a + b else a + b - k, by split_ifs <;> omega,
        by unfold sub; split_ifs <;> omega⟩
    have hs : j = succ m i ∨ j = pred m i := by tauto
    rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
    · rcases hs with h | h
      · exact ⟨(k - 1) + r, by omega, by rw [ptype_one hk hr, cl_one_even hev, h], by
          rw [ix_one hk hr, hrab]⟩
      · exact ⟨(2 * k - 1) + r, by omega, by rw [ptype_two hk hr, cl_two_even hev, h], by
          rw [ix_two hk, hrab]⟩
    · rcases hs with h | h
      · exact ⟨(2 * k - 1) + r, by omega, by rw [ptype_two hk hr, cl_two_odd hodd, h], by
          rw [ix_two hk, hrab]⟩
      · exact ⟨(k - 1) + r, by omega, by rw [ptype_one hk hr, cl_one_odd hodd, h], by
          rw [ix_one hk hr, hrab]⟩

end Local


section Local2

variable {k m : ℕ} (hk : 2 ≤ k) (hke : k % 2 = 0) (hm : 4 ≤ m) (he : m % 2 = 0)

theorem succ_pred_ne {i : ℕ} (hm : 4 ≤ m) (hi : i < m) :
    succ m i ≠ pred m i ∧ succ m i ≠ i ∧ pred m i ≠ i := by
  unfold succ pred; split_ifs <;> omega

/-- Between two nodes of the same or of consecutive clusters there is a port to follow (or
the nodes coincide). -/
theorem step_exists (x y : Fin m × Fin k)
    (hj : y.1.val = x.1.val ∨ y.1.val = succ m x.1.val ∨ y.1.val = pred m x.1.val) :
    ∃ o : Option (Fin (3 * k - 1)), reach (net k m hk hke hm he) x o.toList = y := by
  rcases port_exists_nat (m := m) hk hke x.2.isLt y.2.isLt hj with ⟨hc, ha⟩ | ⟨p, hp, hc, hix⟩
  · refine ⟨none, ?_⟩
    simp only [Option.toList_none, reach_nil]
    exact Prod.ext (Fin.ext hc) (Fin.ext ha)
  · refine ⟨some ⟨p, hp⟩, ?_⟩
    simp only [Option.toList_some, reach_cons, reach_nil]
    exact Prod.ext (Fin.ext hc) (Fin.ext hix)

end Local2


/-! ## The two executions of the proof of Theorem 3.11 -/

/-- The parameters of the theorem: `f ≥ 1` Byzantine agents, clusters of `k ≥ f + 1` nodes,
`k` even. -/
structure Cfg where
  k : ℕ
  f : ℕ
  hk : 2 ≤ k
  hke : k % 2 = 0
  hfk : f + 1 ≤ k
  hf : 1 ≤ f

/-- The paper's `k`: `f + 1` if `f` is odd and `f + 2` if `f` is even. -/
def paperK (f : ℕ) : ℕ := if f % 2 = 1 then f + 1 else f + 2

/-- The parameters of the paper for `f ≥ 1`. -/
def paperCfg (f : ℕ) (hf : 1 ≤ f) : Cfg where
  k := paperK f
  f := f
  hk := by unfold paperK; split_ifs <;> omega
  hke := by unfold paperK; split_ifs <;> omega
  hfk := by unfold paperK; split_ifs <;> omega
  hf := hf

noncomputable section

namespace Cfg

variable (C : Cfg)

theorem lt_k {j : ℕ} (hj : j < C.f + 1) : j < C.k := by have := C.hfk; omega

/-- `G_{k,4}`. -/
def GE : PortGraph (Fin 4 × Fin C.k) (3 * C.k - 1) :=
  net C.k 4 C.hk C.hke (le_refl 4) (by norm_num)

/-- `G_{k,4t+2}`. -/
def GF (t : ℕ) (ht : 1 ≤ t) : PortGraph (Fin (4 * t + 2) × Fin C.k) (3 * C.k - 1) :=
  net C.k (4 * t + 2) C.hk C.hke (by omega) (by omega)

/-- An index different from `b` (the index of the node of agent 1), equal to `a` when `a ≠ b`. -/
def altIx (a b : ℕ) : ℕ := if a ≠ b then a else if b = 0 then 1 else 0

theorem altIx_lt {a b : ℕ} (hk : 2 ≤ C.k) (ha : a < C.k) : altIx a b < C.k := by
  unfold altIx; split_ifs <;> omega

theorem altIx_ne {a b : ℕ} : altIx a b ≠ b := by
  unfold altIx; split_ifs <;> omega

variable {Mem : Type} (A : Algo ℕ (3 * C.k - 1) Mem)

/-- The execution `E` of the proof: `G_{k,4}`, `f + 1` good agents with the labels
`1, …, f + 1`, on distinct nodes of the cluster `C₀`, all woken in round 0. -/
def instE : Instance (Fin 4 × Fin C.k) ℕ (3 * C.k - 1) Mem (Fin (C.f + 1)) where
  G := C.GE
  start i := (⟨0, by norm_num⟩, ⟨i.val, C.lt_k i.isLt⟩)
  label i := i.val + 1
  wake _ := some 0
  byz _ := false
  bmove _ _ := none
  bshow _ i := i.val + 1
  bsay _ _ := (none, A.init 0)

/-- Agent 1 (the first agent of `E`). -/
def a0 : Fin (C.f + 1) := ⟨0, by omega⟩

theorem a0_val : C.a0.val = 0 := rfl

/-- The agent `j` of `E`, as an agent of `E'`. -/
def emb (j : Fin (C.f + 1)) : Fin (2 * C.f + 1) := ⟨j.val, by omega⟩

/-- Agent 1 of `E'`. -/
def a0F : Fin (2 * C.f + 1) := ⟨0, by omega⟩

theorem a0F_val : C.a0F.val = 0 := rfl

variable (t : ℕ) (ht : 1 ≤ t)

/-- The node of agent 1 in `E'`: the walk of agent 1 in `E`, followed from its start. -/
def Q (s : ℕ) : Fin (4 * t + 2) × Fin C.k :=
  reach (C.GF t ht) (⟨0, by omega⟩, ⟨0, by have := C.hk; omega⟩)
    ((run A (C.instE A) s).walk C.a0)

/-- Where the Byzantine agent `j` is in round `s` of `E'`: on the node of agent 1 if the
agent `j` is with agent 1 in `E`, else on another node of the same cluster. -/
def P (s : ℕ) (j : Fin (C.f + 1)) : Fin (4 * t + 2) × Fin C.k :=
  if (run A (C.instE A) s).pos j = (run A (C.instE A) s).pos C.a0 then Q C A t ht s
  else ((Q C A t ht s).1,
    ⟨altIx ((run A (C.instE A) s).pos j).2.val (Q C A t ht s).2.val,
      C.altIx_lt C.hk ((run A (C.instE A) s).pos j).2.isLt⟩)

/-- What the agent `j` says in round `s` of `E`. -/
def bsayE (s : ℕ) (j : Fin (C.f + 1)) : Option (Fin (3 * C.k - 1)) × Mem :=
  (newEntry A (C.instE A) s (run A (C.instE A) s) j,
    ((run A (C.instE A) s).mem j).getD (A.init (j.val + 1)))

/-- The port a Byzantine agent takes in round `s` of `E'`: the one leading from `P s j` to
`P (s+1) j` (such a port exists, `P_step`). -/
def bmoveF (s : ℕ) (j : Fin (2 * C.f + 1)) : Option (Fin (3 * C.k - 1)) :=
  if h : j.val < C.f + 1 then
    (if hex : ∃ o : Option (Fin (3 * C.k - 1)),
        reach (C.GF t ht) (P C A t ht s ⟨j.val, h⟩) o.toList = P C A t ht (s + 1) ⟨j.val, h⟩
      then Classical.choose hex else none)
  else none

/-- The execution `E'` of the proof: `G_{k,4t+2}`; agents `1, 2, …, f+1` (indices `0 .. f`) in
the cluster `C₀`, agents `f+2, …, 2f+1` (indices `f+1 .. 2f`) in the cluster `C_{2t+1}`; the
agents `2, …, f+1` are weakly Byzantine and mimic the agents of `E`. -/
def instF : Instance (Fin (4 * t + 2) × Fin C.k) ℕ (3 * C.k - 1) Mem (Fin (2 * C.f + 1)) where
  G := C.GF t ht
  start j := if h : j.val < C.f + 1 then (⟨0, by omega⟩, ⟨j.val, C.lt_k h⟩)
    else (⟨2 * t + 1, by omega⟩, ⟨j.val - (C.f + 1), by have := C.hfk; have := j.isLt; omega⟩)
  label j := j.val + 1
  wake _ := some 0
  byz j := decide (1 ≤ j.val ∧ j.val ≤ C.f)
  bmove s j := bmoveF C A t ht s j
  bshow _ j := j.val + 1
  bsay s j := if h : j.val < C.f + 1 then bsayE C A s ⟨j.val, h⟩ else (none, A.init 0)

end Cfg

end


/-! ## Facts about the executions -/

theorem validPort_const {V : Type} {D : ℕ} (G : PortGraph V D) (hG : ∀ v, G.degree v = D)
    (v : V) (o : Option (Fin D)) : validPort G v o = o := by
  cases o with
  | none => rfl
  | some p => simp [validPort, hG, p.isLt]

theorem moved_eq_port {V L Mem ι : Type} {D : ℕ} [Fintype ι] (A : Algo L D Mem)
    (I : Instance V L D Mem ι) (hG : ∀ v, I.G.degree v = D) (t : ℕ) (s : State V D Mem ι)
    (i : ι) : moved A I t s i = port A I t s i := by
  unfold moved; exact validPort_const I.G hG _ _

noncomputable section

namespace Cfg

variable (C : Cfg) {Mem : Type} (A : Algo ℕ (3 * C.k - 1) Mem) (t : ℕ) (ht : 1 ≤ t)

theorem GE_degree (v) : C.GE.degree v = 3 * C.k - 1 := rfl
theorem GF_degree (v) : (C.GF t ht).degree v = 3 * C.k - 1 := rfl

theorem simE : Simultaneous (C.instE A) := fun _ => rfl
theorem simF : Simultaneous (C.instF A t ht) := fun _ => rfl

theorem instE_byz (i) : (C.instE A).byz i = false := rfl

theorem instF_byz (j : Fin (2 * C.f + 1)) :
    (C.instF A t ht).byz j = true ↔ 1 ≤ j.val ∧ j.val ≤ C.f := by
  simp [instF]

theorem instF_start_far {j : Fin (2 * C.f + 1)} (hj : C.f < j.val) :
    (C.instF A t ht).start j = (⟨2 * t + 1, by omega⟩, ⟨j.val - (C.f + 1), by
      have := C.hfk; have := j.isLt; omega⟩) := by
  have : ¬ j.val ≤ C.f := by omega
  simp [instF, this]

/-- Agent 1 and a far good agent are never at the same node during the first `t` rounds: the
distance between the clusters `C₀` and `C_{2t+1}` is `2t+1` (§3, p. 1:17). -/
theorem far_ne (s : ℕ) (hs : s ≤ t) (j : Fin (2 * C.f + 1)) (hj : C.f < j.val) :
    (run A (C.instF A t ht) s).pos j ≠ Q C A t ht s := by
  intro heq
  have h4 : 4 ≤ 4 * t + 2 := by omega
  have h2 : (4 * t + 2) % 2 = 0 := by omega
  obtain ⟨δ, hδ, hQ⟩ := walk_displacement C.hk C.hke h4 h2
    ((⟨0, by omega⟩ : Fin (4 * t + 2)), (⟨0, by have := C.hk; omega⟩ : Fin C.k))
    ((run A (C.instE A) s).walk C.a0)
  have hlen := walk_length_le A (C.instE A) s C.a0
  have hinv := (run_inv (A := A) (I := C.instF A t ht) s j)
  obtain ⟨δ', hδ', hP⟩ := walk_displacement C.hk C.hke h4 h2 ((C.instF A t ht).start j)
    ((run A (C.instF A t ht) s).walk j)
  have hlen' := walk_length_le A (C.instF A t ht) s j
  have hstart := congrArg (fun x => (x.1.val : ℤ)) (C.instF_start_far A t ht hj)
  simp only at hstart
  have hpos : (run A (C.instF A t ht) s).pos j =
      reach (net C.k (4 * t + 2) C.hk C.hke h4 h2) ((C.instF A t ht).start j)
        ((run A (C.instF A t ht) s).walk j) := hinv.2
  have hQd : Q C A t ht s = reach (net C.k (4 * t + 2) C.hk C.hke h4 h2)
      (⟨0, by omega⟩, ⟨0, by have := C.hk; omega⟩) ((run A (C.instE A) s).walk C.a0) := rfl
  rw [hpos] at heq
  rw [hQd] at heq
  have hv := congrArg (fun x => (x.1.val : ℤ)) heq
  rw [hv] at hP
  have h3 := (hQ.symm.trans hP)
  rw [hstart] at h3
  simp only [Nat.cast_zero, zero_add] at h3
  have h5 := (Int.modEq_iff_dvd.1 h3.symm)
  obtain ⟨c, hc⟩ := h5
  have hδ1 := abs_le.1 hδ
  have hδ2 := abs_le.1 hδ'
  have hl1 : (((run A (C.instE A) s).walk C.a0).length : ℤ) ≤ t := by exact_mod_cast hlen.trans hs
  have hl2 : (((run A (C.instF A t ht) s).walk j).length : ℤ) ≤ t := by
    exact_mod_cast hlen'.trans hs
  push_cast at hc
  rcases le_or_gt c (-1) with hc0 | hc0
  · nlinarith
  · nlinarith


theorem Q_zero : Q C A t ht 0 =
    ((⟨0, by omega⟩ : Fin (4 * t + 2)), (⟨0, by have := C.hk; omega⟩ : Fin C.k)) := by
  simp [Q, run, initState]

theorem Q_succ (s : ℕ) : Q C A t ht (s + 1) =
    reach (C.GF t ht) (Q C A t ht s) (moved A (C.instE A) s (run A (C.instE A) s) C.a0).toList := by
  unfold Q
  rw [← reach_append]; rfl

theorem P_fst (s : ℕ) (j : Fin (C.f + 1)) : (P C A t ht s j).1 = (Q C A t ht s).1 := by
  unfold P; split_ifs <;> rfl

theorem P_eq_Q_iff (s : ℕ) (j : Fin (C.f + 1)) :
    P C A t ht s j = Q C A t ht s ↔
      (run A (C.instE A) s).pos j = (run A (C.instE A) s).pos C.a0 := by
  constructor
  · intro h
    by_contra hne
    have h2 : (P C A t ht s j).2 = (Q C A t ht s).2 := by rw [h]
    unfold P at h2
    simp only [hne, ite_false] at h2
    exact altIx_ne (congrArg Fin.val h2)
  · intro h; unfold P; simp only [h, ite_true]

theorem Q_cluster (s : ℕ) :
    (Q C A t ht (s + 1)).1.val = (Q C A t ht s).1.val ∨
    (Q C A t ht (s + 1)).1.val = succ (4 * t + 2) (Q C A t ht s).1.val ∨
    (Q C A t ht (s + 1)).1.val = pred (4 * t + 2) (Q C A t ht s).1.val := by
  rw [Q_succ]
  cases hm : moved A (C.instE A) s (run A (C.instE A) s) C.a0 with
  | none => left; rfl
  | some p =>
    simp only [Option.toList_some, reach_cons, reach_nil]
    exact cl_cases (ptype C.k p.val) (Q C A t ht s).1.val

theorem P_step (s : ℕ) (j : Fin (C.f + 1)) :
    ∃ o : Option (Fin (3 * C.k - 1)),
      reach (C.GF t ht) (P C A t ht s j) o.toList = P C A t ht (s + 1) j := by
  apply step_exists C.hk C.hke (by omega) (by omega)
  rw [P_fst, P_fst]
  exact Q_cluster C A t ht s

theorem bmove_spec (s : ℕ) (j : Fin (C.f + 1)) :
    reach (C.GF t ht) (P C A t ht s j) (bmoveF C A t ht s (C.emb j)).toList =
      P C A t ht (s + 1) j := by
  have hex := P_step C A t ht s j
  unfold bmoveF
  have h : (C.emb j).val < C.f + 1 := j.isLt
  have hex' : ∃ o : Option (Fin (3 * C.k - 1)),
      reach (C.GF t ht) (P C A t ht s ⟨(C.emb j).val, h⟩) o.toList =
        P C A t ht (s + 1) ⟨(C.emb j).val, h⟩ := hex
  simp only [h, hex', dite_true]
  exact Classical.choose_spec hex'


/-- The statement proved by induction over the rounds: in round `s`, agent 1 of `E'` has the
memory of agent 1 of `E`, stands on the node `Q s`, and the Byzantine agents stand on `P s j`. -/
def Agree (s : ℕ) : Prop :=
  (run A (C.instF A t ht) s).mem C.a0F = (run A (C.instE A) s).mem C.a0 ∧
  (run A (C.instF A t ht) s).pos C.a0F = Q C A t ht s ∧
  ∀ j : Fin (C.f + 1), 1 ≤ j.val →
    (run A (C.instF A t ht) s).pos (C.emb j) = P C A t ht s j

theorem instF_start_near {j : Fin (2 * C.f + 1)} (hj : j.val < C.f + 1) :
    (C.instF A t ht).start j = (⟨0, by omega⟩, ⟨j.val, C.lt_k hj⟩) := by
  have : j.val ≤ C.f := by omega
  simp [instF, this]

theorem agree_zero : Agree C A t ht 0 := by
  refine ⟨by simp [run, initState], ?_, ?_⟩
  · rw [Q_zero]
    change (C.instF A t ht).start C.a0F = _
    rw [instF_start_near C A t ht (by rw [a0F_val]; omega)]
    exact Prod.ext rfl (Fin.ext rfl)
  · intro j hj
    have hne : (run A (C.instE A) 0).pos j ≠ (run A (C.instE A) 0).pos C.a0 := by
      intro h
      change (C.instE A).start j = (C.instE A).start C.a0 at h
      have := congrArg (fun x => x.2.val) h
      have h2 : j.val = 0 := this
      omega
    change (C.instF A t ht).start (C.emb j) = _
    rw [instF_start_near C A t ht (j.isLt)]
    unfold P
    simp only [hne, ite_false]
    have hq : (Q C A t ht 0).2.val = 0 := by rw [Q_zero]
    have hq1 : (Q C A t ht 0).1.val = 0 := by rw [Q_zero]
    have hpj : ((run A (C.instE A) 0).pos j).2.val = j.val := rfl
    refine Prod.ext (Fin.ext hq1.symm) (Fin.ext ?_)
    show j.val = altIx ((run A (C.instE A) 0).pos j).2.val (Q C A t ht 0).2.val
    rw [hpj, hq]
    unfold altIx; split_ifs <;> omega

theorem agree_succ (s : ℕ) (hs : s + 1 ≤ t) (h : Agree C A t ht s) : Agree C A t ht (s + 1) := by
  classical
  obtain ⟨hmem, hpos, hbyz⟩ := h
  have hbF : (C.instF A t ht).byz C.a0F = false := by simp [instF, a0F]
  have hbE : (C.instE A).byz C.a0 = false := rfl
  have hdegF : ∀ v, (C.instF A t ht).G.degree v = 3 * C.k - 1 := fun _ => rfl
  have hdegE : ∀ v, (C.instE A).G.degree v = 3 * C.k - 1 := fun _ => rfl
  -- the port of agent 1
  have hport : port A (C.instF A t ht) s (run A (C.instF A t ht) s) C.a0F =
      port A (C.instE A) s (run A (C.instE A) s) C.a0 := by
    simp [port, hbF, hbE, hmem]
  have hmovedF := moved_eq_port A (C.instF A t ht) hdegF s (run A (C.instF A t ht) s)
  have hmovedE := moved_eq_port A (C.instE A) hdegE s (run A (C.instE A) s)
  -- positions
  have hnpos0 : newPos A (C.instF A t ht) s (run A (C.instF A t ht) s) C.a0F =
      Q C A t ht (s + 1) := by
    unfold newPos
    rw [hpos, hmovedF, hport, ← hmovedE, Q_succ]
    rfl
  have hnent0 : newEntry A (C.instF A t ht) s (run A (C.instF A t ht) s) C.a0F =
      newEntry A (C.instE A) s (run A (C.instE A) s) C.a0 := by
    unfold newEntry
    rw [hmovedF, hport, hmovedE]
    rfl
  have hbyzpos : ∀ j : Fin (C.f + 1), 1 ≤ j.val →
      newPos A (C.instF A t ht) s (run A (C.instF A t ht) s) (C.emb j) =
        P C A t ht (s + 1) j := by
    intro j hj
    have hb : (C.instF A t ht).byz (C.emb j) = true :=
      (C.instF_byz A t ht _).2 ⟨hj, by have := j.isLt; simp [emb]; omega⟩
    unfold newPos
    rw [hbyz j hj, hmovedF]
    have : port A (C.instF A t ht) s (run A (C.instF A t ht) s) (C.emb j) =
        bmoveF C A t ht s (C.emb j) := by unfold port; rw [hb]; rfl
    rw [this]
    exact bmove_spec C A t ht s j
  have hfar : ∀ j : Fin (2 * C.f + 1), C.f < j.val →
      newPos A (C.instF A t ht) s (run A (C.instF A t ht) s) j ≠ Q C A t ht (s + 1) :=
    fun j hj => far_ne C A t ht (s + 1) hs j hj
  have htells : ∀ j : Fin (C.f + 1), 1 ≤ j.val →
      tells A (C.instF A t ht) s (run A (C.instF A t ht) s) (C.emb j) =
        tells A (C.instE A) s (run A (C.instE A) s) j := by
    intro j hj
    have hb : (C.instF A t ht).byz (C.emb j) = true :=
      (C.instF_byz A t ht _).2 ⟨hj, by have := j.isLt; simp [emb]; omega⟩
    have hlt : (C.emb j).val < C.f + 1 := j.isLt
    have hbEj : (C.instE A).byz j = false := rfl
    unfold tells
    rw [hb, hbEj]
    simp only [↓reduceIte, Bool.false_eq_true]
    show ((C.emb j).val + 1, (C.instF A t ht).bsay s (C.emb j)) = _
    have : (C.instF A t ht).bsay s (C.emb j) = bsayE C A s j := by
      show (if h : (C.emb j).val < C.f + 1 then bsayE C A s ⟨(C.emb j).val, h⟩
        else (none, A.init 0)) = _
      simp only [hlt, dite_true]
      rfl
    rw [this]
    rfl
  have hheard : heard A (C.instF A t ht) s (run A (C.instF A t ht) s) C.a0F =
      heard A (C.instE A) s (run A (C.instE A) s) C.a0 := by
    rw [heard_of_simultaneous (C.simF A t ht), heard_of_simultaneous (C.simE A)]
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j', ⟨hne, hp⟩, rfl⟩
      rcases le_or_gt j'.val C.f with hle | hgt
      · have hj1 : 1 ≤ j'.val := by
          rcases Nat.eq_zero_or_pos j'.val with h0 | h0
          · exact absurd (Fin.ext (by simpa [a0F] using h0)) hne
          · exact h0
        let j : Fin (C.f + 1) := ⟨j'.val, by omega⟩
        have hj' : C.emb j = j' := Fin.ext rfl
        refine ⟨j, ⟨?_, ?_⟩, ?_⟩
        · intro hja
          have h0 : j.val = 0 := by rw [hja]; rfl
          have h1 : j'.val = 0 := h0
          omega
        · have h1 := hbyzpos j hj1
          rw [hj', hp, hnpos0] at h1
          exact ((P_eq_Q_iff C A t ht (s + 1) j).1 h1.symm)
        · rw [← htells j hj1, hj']
      · exact absurd (hp.trans hnpos0) (hfar j' hgt)
    · rintro ⟨i, ⟨hne, hp⟩, rfl⟩
      have hi1 : 1 ≤ i.val := by
        rcases Nat.eq_zero_or_pos i.val with h0 | h0
        · exact absurd (Fin.ext (by simpa [a0] using h0)) hne
        · exact h0
      refine ⟨C.emb i, ⟨?_, ?_⟩, htells i hi1⟩
      · intro h0
        have h1 : i.val = 0 := congrArg Fin.val h0
        omega
      · rw [hbyzpos i hi1, hnpos0]
        exact (P_eq_Q_iff C A t ht (s + 1) i).2 hp
  have hperc : percept A (C.instF A t ht) s (run A (C.instF A t ht) s) C.a0F =
      percept A (C.instE A) s (run A (C.instE A) s) C.a0 := by
    simp only [percept, hheard, hnent0]
    rfl
  have hmem' : (run A (C.instF A t ht) (s + 1)).mem C.a0F =
      (run A (C.instE A) (s + 1)).mem C.a0 := by
    show newMem A (C.instF A t ht) s (run A (C.instF A t ht) s) C.a0F =
      newMem A (C.instE A) s (run A (C.instE A) s) C.a0
    unfold newMem
    simp only [hbF, hbE, Bool.false_eq_true, ite_false, hmem, hperc,
      awake_of_simultaneous (C.simF A t ht) s C.a0F hbF,
      awake_of_simultaneous (C.simE A) s C.a0 hbE, ite_true]
    have hl : (C.instF A t ht).label C.a0F = (C.instE A).label C.a0 := rfl
    rw [hl]
  refine ⟨hmem', hnpos0, fun j hj => ?_⟩
  exact hbyzpos j hj


theorem agree_le (s : ℕ) (hs : s ≤ t) : Agree C A t ht s := by
  induction s with
  | zero => exact agree_zero C A t ht
  | succ s ih => exact agree_succ C A t ht s hs (ih (by omega))

end Cfg

end

/-! ## The class of allowed instances and the theorem -/

theorem halted_zero {V Mem ι : Type} {D : ℕ} [Fintype ι] (A : Algo ℕ D Mem)
    (I : Instance V ℕ D Mem ι) (i : ι) : ¬ Halted A (run A I 0) i := by
  simp [Halted, run, initState]

open Classical in
/-- The instances of the lower bound: distinct start nodes, distinct labels, all agents
woken in round 0, weakly Byzantine agents, at most `f` Byzantine agents, exactly `f + 1`
good agents. -/
def Allowed {V Mem ι : Type} {D : ℕ} [Fintype ι] (f : ℕ) (I : Instance V ℕ D Mem ι) : Prop :=
  StartsDistinct I ∧ LabelsDistinct I ∧ Simultaneous I ∧ WeaklyByzantine I ∧ ByzBound I f ∧
    goodCount I = f + 1

noncomputable section

namespace Cfg

variable (C : Cfg) {Mem : Type} (A : Algo ℕ (3 * C.k - 1) Mem)

theorem allowedE : Allowed C.f (C.instE A) := by
  classical
  refine ⟨?_, ?_, fun _ => rfl, (fun _ _ h => by cases h), ?_, ?_⟩
  · intro a b h
    have := congrArg (fun x => x.2.val) h
    exact Fin.ext this
  · intro a b h
    exact Fin.ext (by have : a.val + 1 = b.val + 1 := h; omega)
  · unfold ByzBound
    simp [instE]
  · unfold goodCount
    simp [instE]

theorem byz_card (t : ℕ) (ht : 1 ≤ t) :
    (Finset.univ.filter fun j : Fin (2 * C.f + 1) => (C.instF A t ht).byz j = true).card = C.f := by
  classical
  have : (Finset.univ.filter fun j : Fin (2 * C.f + 1) => (C.instF A t ht).byz j = true).card =
      (Finset.Icc 1 C.f).card := by
    apply Finset.card_bij (fun j _ => j.val)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have := (C.instF_byz A t ht j).1 hj
      simp only [Finset.mem_Icc]; exact this
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (C.instF_byz A t ht _).2 hb
  rw [this]; simp

theorem allowedF (t : ℕ) (ht : 1 ≤ t) : Allowed C.f (C.instF A t ht) := by
  classical
  refine ⟨?_, ?_, fun _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro a b h
    have h' := h
    simp only [instF] at h'
    split_ifs at h' <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h' <;> apply Fin.ext <;> omega
  · intro a b h
    exact Fin.ext (by have : a.val + 1 = b.val + 1 := h; omega)
  · unfold ByzBound; rw [C.byz_card A t ht]
  · unfold goodCount
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * C.f + 1))))
      (fun j => (C.instF A t ht).byz j = true)
    rw [C.byz_card A t ht] at h1
    have h2 : (Finset.univ.filter fun j : Fin (2 * C.f + 1) => (C.instF A t ht).byz j = false) =
        Finset.univ.filter fun j : Fin (2 * C.f + 1) => ¬ (C.instF A t ht).byz j = true := by
      apply Finset.filter_congr; intro j _; simp
    rw [h2]
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega

/-- The class of the lower bound: the algorithm `A` gathers with termination, in every
network `G_{k,m}` (`m ≥ 4` even), every allowed instance. -/
def SolvesClass : Prop :=
  ∀ (m : ℕ) (hm : 4 ≤ m) (he : m % 2 = 0) (ι : Type) [Fintype ι]
    (I : Instance (Fin m × Fin C.k) ℕ (3 * C.k - 1) Mem ι),
    I.G = net C.k m C.hk C.hke hm he → Allowed C.f I → GathersWithTermination A I

/-- **Theorem 3.11** (Dieudonné, Pelc and Peleg, §3, p. 1:16-1:17), for the parameters `C`
(`k` even, `k ≥ f + 1`): no algorithm, whatever its memory, gathers with termination `f + 1`
good agents in the presence of `f` weakly Byzantine agents in every network `G_{k,m}`. -/
theorem not_solvesClass : ¬ C.SolvesClass A := by
  classical
  intro hS
  obtain ⟨τ, v, hv⟩ := hS 4 (by norm_num) rfl (Fin (C.f + 1)) (C.instE A) rfl (C.allowedE A)
  obtain ⟨_, hH, hfirst⟩ := hv C.a0 rfl
  have hτ : 1 ≤ τ := by
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; exact absurd hH (halted_zero A _ _)
    · exact h
  obtain ⟨τ', v', hv'⟩ := hS (4 * τ + 2) (by omega) (by omega) (Fin (2 * C.f + 1))
    (C.instF A τ hτ) rfl (C.allowedF A τ hτ)
  have hb0 : (C.instF A τ hτ).byz C.a0F = false := by simp [instF, a0F]
  obtain ⟨hp0, hH', hfirst'⟩ := hv' C.a0F hb0
  have hHeq : ∀ s ≤ τ, Halted A (run A (C.instF A τ hτ) s) C.a0F ↔
      Halted A (run A (C.instE A) s) C.a0 := by
    intro s hs
    have := (C.agree_le A τ hτ s hs).1
    simp only [Halted, this]
  have hτ' : τ' = τ := by
    apply le_antisymm
    · by_contra hlt
      exact hfirst' τ (not_le.1 hlt) ((hHeq τ le_rfl).2 hH)
    · by_contra hlt
      exact hfirst τ' (not_le.1 hlt) ((hHeq τ' (not_le.1 hlt).le).1 hH')
  let farj : Fin (2 * C.f + 1) := ⟨C.f + 1, by have := C.hf; omega⟩
  have hbfar : (C.instF A τ hτ).byz farj = false := by simp [instF, farj]
  obtain ⟨hpfar, _, _⟩ := hv' farj hbfar
  rw [hτ'] at hp0 hpfar
  have hQ := (C.agree_le A τ hτ τ le_rfl).2.1
  exact far_ne C A τ hτ τ le_rfl farj (by simp [farj]) (by rw [hpfar, ← hp0, hQ])

end Cfg

/-- **Theorem 3.11** with the paper's parameters: for `f ≥ 1` and `k = f + 1` (`f` odd) or
`k = f + 2` (`f` even), `f + 1` good agents cannot gather with termination in all the networks
`G_{k,m}` of the class `C_k`, whatever the algorithm and its memory. -/
theorem theorem3_11 (f : ℕ) (hf : 1 ≤ f) {Mem : Type}
    (A : Algo ℕ (3 * (paperCfg f hf).k - 1) Mem) : ¬ (paperCfg f hf).SolvesClass A :=
  (paperCfg f hf).not_solvesClass A

/-- Non-vacuity: with a single good agent the goal is met in the same model (the program that
halts at once), so the lower bound is not about an unreachable goal. -/
theorem single_good_agent_gathers {V ι : Type} {D : ℕ} [Fintype ι]
    (I : Instance V ℕ D Unit ι) (g : ι) (hone : ∀ i, I.byz i = false → i = g)
    (hg : I.byz g = false) (w : ℕ) (hw : I.wake g = some w) :
    GathersWithTermination (haltAtOnce ℕ D) I :=
  haltAtOnce_gathers I g hone hg w hw

end

end MobilityMatters.Variants.GatheringGraphs.WeakByzantine
