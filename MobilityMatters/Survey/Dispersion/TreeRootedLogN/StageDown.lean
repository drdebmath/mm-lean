module

public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.Tree

@[expose] public section

/-!
# Rooted trees, `k = n`: the down phase of a stage of Rooted-Tree-LogN (subtask of hub task 539)

[Augustine2018Tradeoffs] Alg. 5-7 pp. 11-13 and the proof of Lemma 1 pp. 13-14, for the program
`step` of `Program.lean` (read its module docstring).  `stageNext w c` is one synchronous round
of the configuration `c` (a copy of `absNext` of `Abstract.lean`; `Stage.lean` shows that the
run of its hypothesis `hr` is its iteration).  Stage `s ≥ 1` starts in round `s² + s - 1`
(invariant `StageInv`, `Stage.lean`); `DownInv w root s home ρ c` describes the configuration in
round `ρ = 0, …, s` of the stage (the down phase: the groups of unsettled robots travel from the
root to the nodes of depth `s`); `Stage.lean` derives `DownInv … 0` from `StageInv` with the same
homes (`downInv_zero`), and `StageUp.lean` continues from `DownInv … s`.

| source | Lean name | status |
|---|---|---|
| [Augustine2018Tradeoffs] Alg. 5-7, proof of Lemma 1 pp. 13-14 (down phase, one round) | `downInv_succ` | PROVED |
| the same, its steps: the four kinds of robots, who arrives at a node, every robot after the round | `down_classify`, `down_next_trav_iff`, `down_next_robot`, `down_st_next_two` | PROVED |
| the same: the ports of a group (`groupPort`), frontier and inner nodes | `down_gp_props`, `down_gp_frontier`, `down_gp_inner`, `down_live_child`, `down_live_child_exists`, `down_card_grp` | PROVED |
| counting by label rank; the interval selection of `groupPort` (no paper statement) | `down_card_filter_rank`, `ivPort`, `card_ivPort`, `ivPort_ne_none` | PROVED |
| one round of a frozen or waiting robot, the port graph (no paper statement) | `step_frozen`, `step_wait`, `degree_le_n`, `stageNext_eq` | PROVED |

**How `downInv_succ` goes** (round `ρ < s`, `v` a node of depth `ρ` with `cnt s v > 0`).  The
robots at `v` are: its settled robot (at home since `ρ + 1 ≠ ρ`), the active settled robots of
the children `c` of `v` with `cnt s c > 0` (they are at their parent in round `ρ = depth - 1`; they
store `pap` = the port of `v` towards `c`, distinct for distinct children, and `need = cnt s c`),
and the group: at `v ≠ root` exactly `cnt s v` travellers (`st = 3`), at the root (`ρ = 0`) all
the waiting robots (`st = 1`, at least `cnt s root`).  The rank of a group robot (co-located
robots with `st ∈ {1, 3}` and a smaller label, `hlab`) is a bijection onto `[0, size)`.
`groupPort` sends the ranks in `[S c, S c + cnt s c)` (`S c` the sum over the children of smaller
`pap`) through `pap` of `c`, so exactly `cnt s c` robots arrive at `c` (`cnt_eq_sum`); the ranks
`≥ cnt s root` at the root get `none` and keep waiting.  At the frontier `ρ + 1 = s` the rank `i`
takes the port `i` (root) or `i` or `i + 1` skipping the parent port `pp` of `v` (the only settled
robot of depth `ρ` at `v`), so each child (`card_childPorts`) receives exactly one robot,
`cnt s c = 1` (`cnt_self`).  A traveller leaving `v` by `q` stores `pp = rev v q` and `pap = q`
(`rev_rev`, `SetPorts` at its new node).  Settled robots of depth `ρ + 2` go up through `pp`
(`IsParent`, `upPort_nbr`), those of depth `ρ + 1` go back down through `pap` (`rev_spec`).  Caps
never bind: `K = team = n`, `s ≤` a depth `< n` (`hex`, `dist_lt_n`), ports `< degree ≤ n`.
-/

namespace MobilityMatters.Survey.Dispersion.TreeRootedLogN

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- One synchronous round of the configuration `c` (a copy of `absNext` of `Abstract.lean`):
every robot applies `step` at its node to the labels and records of the co-located robots and
moves through the port it chose. -/
def stageNext (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec) :
    Fin w.team → Fin w.n × Rec := fun i =>
  let out := step (w.G.degree (c i).1)
    (fun q => if h : q < w.D then (w.G.rev (c i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (c i).2
    ((Finset.univ.filter (fun j => j ≠ i ∧ (c j).1 = (c i).1)).val.map
      (fun j => (w.labels j, (c j).2)));
  (match out.2 with
    | some q => if h : q < w.D then w.G.nbr (c i).1 ⟨q, h⟩ else (c i).1
    | none => (c i).1,
    out.1)

/-- The ports stored by a record `R` at the node `h`: `pp` is the parent port of `h` and `pap`
the port of the parent towards `h` (nothing for the root). -/
def SetPorts (w : GraphAgentInstance) (root h : Fin w.n) (R : Rec) : Prop :=
  0 < w.H.dist root h → ∃ p : Fin w.D, p.val = R.pp ∧ p.val < w.G.degree h ∧
    w.H.dist root (w.G.nbr h p) + 1 = w.H.dist root h ∧ (w.G.rev h p).val = R.pap

/-- `x` is the parent of `h`. -/
def IsParent (w : GraphAgentInstance) (root x h : Fin w.n) : Prop :=
  w.H.Adj h x ∧ w.H.dist root x + 1 = w.H.dist root h


/-! ### Helpers (proved) -/

/-- The degree of a node is at most the number of nodes. -/
theorem degree_le_n (w : GraphAgentInstance) (v : Fin w.n) : w.G.degree v ≤ w.n := by
  have hD := w.G.degree_le v
  let f : Fin (w.G.degree v) → Fin w.n := fun p => w.G.nbr v ⟨p.val, by omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hne
    exact w.G.nbr_inj v ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ a.isLt b.isLt
      (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hab
  simpa using Fintype.card_le_of_injective f hf

/-- The node a robot reaches from `v` when it leaves by the port `o` (`none`: it stays). -/
def moveTo (w : GraphAgentInstance) (v : Fin w.n) : Option ℕ → Fin w.n
  | some q => if h : q < w.D then w.G.nbr v ⟨q, h⟩ else v
  | none => v

/-- One round of a robot, from the output of `step`. -/
theorem stageNext_eq (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec) (i : Fin w.team)
    (R' : Rec) (o : Option ℕ)
    (hst : step (w.G.degree (c i).1)
      (fun q => if h : q < w.D then (w.G.rev (c i).1 ⟨q, h⟩).val else 0)
      (w.labels i) (c i).2
      ((Finset.univ.filter (fun j => j ≠ i ∧ (c j).1 = (c i).1)).val.map
        (fun j => (w.labels j, (c j).2))) = (R', o)) :
    stageNext w c i = (moveTo w (c i).1 o, R') := by
  unfold stageNext
  rw [hst]
  cases o <;> rfl

/-- A frozen robot (settled, `need = 0`) keeps its record and stays. -/
theorem step_frozen (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec))
    (h1 : R.st = 2) (h2 : R.need = 0) : step deg arr me R O = (R, none) := by
  unfold step
  rw [if_neg (by omega), if_pos ⟨h1, h2⟩]

/-- A waiting robot outside round `0` of a stage only advances its counters. -/
theorem step_wait (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec))
    (h1 : R.st = 1) (h2 : R.ρ ≠ 0) : step deg arr me R O = (advance R, none) := by
  unfold step
  rw [if_neg (by omega), if_neg (by omega)]
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **The down phase of stage `s`, round `ρ ≤ s`** (configuration `c` in round `s² + s - 1 + ρ`).
`home` are the homes of the settled robots (those of the start of the stage): injective, covering
the nodes of depth `< s`.  A settled robot is frozen at its home (`cnt s = 0`) or active with the
counters `(s, ρ)`, at the parent of its home in round `ρ = depth - 1` and at its home otherwise.
The waiting robots are at the root with the counters `(s, ρ)`; in round `0` there are at least
`cnt s root` of them.  From round `1` on, the other robots travel: counters `(s, ρ)`, at a node
of depth `ρ` whose parent port they store, exactly `cnt s v` of them at each node `v` of depth
`ρ`. -/
def DownInv (w : GraphAgentInstance) (root : Fin w.n) (s : ℕ) (home : Fin w.team → Fin w.n)
    (ρ : ℕ) (c : Fin w.team → Fin w.n × Rec) : Prop :=
  (∀ i j, (c i).2.st = 2 → (c j).2.st = 2 → home i = home j → i = j) ∧
  (∀ v, w.H.dist root v < s → ∃ i, (c i).2.st = 2 ∧ home i = v) ∧
  (ρ = 0 → cnt w root s root ≤ (Finset.univ.filter (fun i => (c i).2.st = 1)).card) ∧
  (1 ≤ ρ → ∀ v, w.H.dist root v = ρ →
      (Finset.univ.filter (fun i => (c i).2.st = 3 ∧ (c i).1 = v)).card = cnt w root s v) ∧
  ∀ i, (c i).2.K = w.team ∧
    (((c i).2.st = 2 ∧ w.H.dist root (home i) < s ∧
        (c i).2.dep = w.H.dist root (home i) ∧ SetPorts w root (home i) (c i).2 ∧
        (c i).2.need = cnt w root s (home i) ∧
        (cnt w root s (home i) = 0 → (c i).1 = home i) ∧
        (0 < cnt w root s (home i) → (c i).2.s = s ∧ (c i).2.ρ = ρ ∧
          (if ρ + 1 = w.H.dist root (home i) then IsParent w root (c i).1 (home i)
            else (c i).1 = home i))) ∨
      ((c i).2.st = 1 ∧ (c i).2.s = s ∧ (c i).2.ρ = ρ ∧ (c i).1 = root) ∨
      (1 ≤ ρ ∧ (c i).2.st = 3 ∧ (c i).2.s = s ∧ (c i).2.ρ = ρ ∧
        w.H.dist root (c i).1 = ρ ∧ SetPorts w root (c i).1 (c i).2))

/-- The rank of `i` in the finset `G` by the key `f`. -/
theorem down_rank_lt_card {ι : Type*} [DecidableEq ι] (G : Finset ι) (f : ι → ℕ) (i : ι) (hi : i ∈ G) :
    (G.filter (fun j => f j < f i)).card < G.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h hi
  simp at this

theorem down_rank_injOn {ι : Type*} [DecidableEq ι] (G : Finset ι) (f : ι → ℕ)
    (hf : Set.InjOn f G) :
    Set.InjOn (fun i => (G.filter (fun j => f j < f i)).card) G := by
  intro a ha b hb hab
  by_contra hne
  have hfne : f a ≠ f b := fun h => hne (hf ha hb h)
  rcases Nat.lt_or_gt_of_ne hfne with h | h
  · have : (G.filter (fun j => f j < f a)) ⊂ (G.filter (fun j => f j < f b)) := by
      refine ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
      · have := hsub (Finset.mem_filter.mpr ⟨ha, h⟩); simp at this
    have := Finset.card_lt_card this
    simp only at hab; omega
  · have : (G.filter (fun j => f j < f b)) ⊂ (G.filter (fun j => f j < f a)) := by
      refine ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
      · have := hsub (Finset.mem_filter.mpr ⟨hb, h⟩); simp at this
    have := Finset.card_lt_card this
    simp only at hab; omega

/-- **Ranks are a bijection onto `range (card G)`**: counting by rank. -/
theorem down_card_filter_rank {ι : Type*} [DecidableEq ι] (G : Finset ι) (f : ι → ℕ)
    (hf : Set.InjOn f G) (P : ℕ → Prop) [DecidablePred P] :
    (G.filter (fun i => P (G.filter (fun j => f j < f i)).card)).card =
      ((Finset.range G.card).filter P).card := by
  set r := fun i => (G.filter (fun j => f j < f i)).card with hr
  have hinj := down_rank_injOn G f hf
  have himg : G.image r = Finset.range G.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (down_rank_lt_card G f i hi)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← himg, Finset.filter_image, Finset.card_image_of_injOn]
  exact hinj.mono (fun x hx => (Finset.mem_filter.mp hx).1)

/-! ### Interval selection -/

/-- The sum of `g` over the elements of `P` below `p`. -/
def ivS (P : Finset ℕ) (g : ℕ → ℕ) (p : ℕ) : ℕ := ∑ x ∈ P.filter (· < p), g x

theorem ivS_add_le (P : Finset ℕ) (g : ℕ → ℕ) {p q : ℕ} (hp : p ∈ P) (hpq : p < q) :
    ivS P g p + g p ≤ ivS P g q := by
  unfold ivS
  have hsub : insert p (P.filter (· < p)) ⊆ P.filter (· < q) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
    rcases hx with rfl | ⟨h1, h2⟩
    · exact ⟨hp, hpq⟩
    · exact ⟨h1, by omega⟩
  have := Finset.sum_le_sum_of_subset (f := g) hsub
  rw [Finset.sum_insert (by simp)] at this
  omega

theorem ivS_add_le_sum (P : Finset ℕ) (g : ℕ → ℕ) {p : ℕ} (hp : p ∈ P) :
    ivS P g p + g p ≤ ∑ x ∈ P, g x := by
  unfold ivS
  have hsub : insert p (P.filter (· < p)) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨h1, _⟩
    · exact hp
    · exact h1
  have := Finset.sum_le_sum_of_subset (f := g) hsub
  rw [Finset.sum_insert (by simp)] at this
  omega

/-- The selected elements of `P` for `k`. -/
def ivSel (P : Finset ℕ) (g : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  P.filter (fun p => ivS P g p ≤ k ∧ k < ivS P g p + g p)

theorem ivSel_sub (P : Finset ℕ) (g : ℕ → ℕ) (k : ℕ) {p q : ℕ} (hp : p ∈ ivSel P g k)
    (hq : q ∈ ivSel P g k) : p = q := by
  simp only [ivSel, Finset.mem_filter] at hp hq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := ivS_add_le P g hp.1 h; omega
  · have := ivS_add_le P g hq.1 h; omega

theorem ivSel_nonempty (P : Finset ℕ) (g : ℕ → ℕ) (k : ℕ) (hk : k < ∑ x ∈ P, g x) :
    ∃ p, p ∈ ivSel P g k := by
  induction P using Finset.induction_on_max generalizing k with
  | empty => simp at hk
  | insert m P hlt ih =>
    have hm : m ∉ P := fun h => lt_irrefl _ (hlt m h)
    have hS : ∀ p ∈ P, ivS (insert m P) g p = ivS P g p := by
      intro p hp
      unfold ivS
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, h2⟩
        · exact absurd (hlt p hp) (by omega)
        · exact ⟨h, h2⟩
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
    have hSm : ivS (insert m P) g m = ∑ x ∈ P, g x := by
      unfold ivS
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, h2⟩
        · omega
        · exact h
      · intro h; exact ⟨Or.inr h, hlt x h⟩
    rw [Finset.sum_insert hm] at hk
    by_cases hk' : k < ∑ x ∈ P, g x
    · obtain ⟨p, hp⟩ := ih k hk'
      simp only [ivSel, Finset.mem_filter] at hp
      refine ⟨p, ?_⟩
      simp only [ivSel, Finset.mem_filter, Finset.mem_insert, hS p hp.1]
      exact ⟨Or.inr hp.1, hp.2⟩
    · refine ⟨m, ?_⟩
      simp only [ivSel, Finset.mem_filter, Finset.mem_insert, hSm]
      exact ⟨by simp, by omega, by omega⟩

/-- The selection as an option. -/
def ivPort (P : Finset ℕ) (g : ℕ → ℕ) (k : ℕ) : Option ℕ :=
  if (ivSel P g k).card = 0 then none else some (∑ p ∈ ivSel P g k, p)

theorem ivPort_eq_some (P : Finset ℕ) (g : ℕ → ℕ) (k q : ℕ) :
    ivPort P g k = some q ↔ q ∈ ivSel P g k := by
  unfold ivPort
  split_ifs with h
  · rw [Finset.card_eq_zero] at h
    simp [h]
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    have hs : ivSel P g k = {p} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => ivSel_sub P g k hx hp, fun hx => hx ▸ hp⟩
    rw [hs]; simp [eq_comm]

theorem ivPort_ne_none (P : Finset ℕ) (g : ℕ → ℕ) (k : ℕ) (hk : k < ∑ x ∈ P, g x) :
    ivPort P g k ≠ none := by
  obtain ⟨p, hp⟩ := ivSel_nonempty P g k hk
  have := (ivPort_eq_some P g k p).mpr hp
  rw [this]; simp

theorem card_ivPort (P : Finset ℕ) (g : ℕ → ℕ) (N q : ℕ) (hN : ∑ x ∈ P, g x ≤ N) :
    ((Finset.range N).filter (fun k => ivPort P g k = some q)).card =
      if q ∈ P then g q else 0 := by
  simp only [ivPort_eq_some, ivSel, Finset.mem_filter]
  split_ifs with hq
  · have hb := ivS_add_le_sum P g hq
    have : (Finset.range N).filter (fun k => q ∈ P ∧ ivS P g q ≤ k ∧ k < ivS P g q + g q) =
        Finset.Ico (ivS P g q) (ivS P g q + g q) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨-, -, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, hq, h1, h2⟩
    rw [this, Nat.card_Ico]; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro k - ⟨h, -⟩; exact hq h


/-! ### One round of a robot of each kind -/

theorem down_cap_of_le {K x : ℕ} (h : x ≤ 3 * K + 3) : cap K x = x := min_eq_left h

theorem down_advance_of_lt (R : Rec) (h : R.ρ < R.s) : advance R = { R with ρ := cap R.K (R.ρ + 1) } := by
  unfold advance
  rw [if_neg (by omega)]

/-- An active settled robot in the down phase. -/
theorem down_step_active (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec))
    (h1 : R.st = 2) (h2 : R.need ≠ 0) (h3 : R.ρ < R.s) (h4 : R.dep < R.s) :
    step deg arr me R O = (advance R, if 2 ≤ R.dep ∧ R.ρ + 2 = R.dep then some R.pp
      else if 1 ≤ R.dep ∧ R.ρ + 1 = R.dep then some R.pap else none) := by
  unfold step
  rw [if_neg (by omega), if_neg (by omega)]
  dsimp only
  rw [if_pos h1]
  split_ifs <;> first | rfl | omega

/-- A robot of a group (a traveller, or a waiting robot in round `0`). -/
theorem down_step_group (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec))
    (hg : (R.st = 3 ∧ R.ρ < R.s) ∨ (R.st = 1 ∧ R.ρ = 0)) :
    step deg arr me R O =
      (match groupPort deg R.s R.ρ
          (Multiset.card (O.filter (fun o => (o.2.st = 1 ∨ o.2.st = 3) ∧ o.1 < me))) O with
        | some q => ({ advance R with st := 3, pp := cap R.K (arr q), pap := cap R.K q }, some q)
        | none => ({ advance R with st := 1 }, none)) := by
  unfold step
  rw [if_neg (by omega), if_neg (by omega)]
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos hg]
  congr 1

/-- `groupPort` reads only the settled robots. -/
theorem down_groupPort_filter (deg s ρ k : ℕ) (O : Multiset (ℕ × Rec)) :
    groupPort deg s ρ k O = groupPort deg s ρ k (O.filter (fun o => o.2.st = 2)) := by
  have key : ∀ (t : ℕ), (O.filter (fun o => o.2.st = 2)).filter
      (fun o => o.2.st = 2 ∧ o.2.dep = t) = O.filter (fun o => o.2.st = 2 ∧ o.2.dep = t) := by
    intro t
    rw [Multiset.filter_filter]
    apply Multiset.filter_congr
    intro x _
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, h.1⟩
  unfold groupPort
  rw [key, key]

/-- Filtering a mapped finset. -/
theorem down_filter_map_val {ι : Type*} (S : Finset ι) (φ : ι → ℕ × Rec) (p : ℕ × Rec → Prop)
    [DecidablePred p] :
    (S.val.map φ).filter p = (S.filter (fun j => p (φ j))).val.map φ := by
  rw [Multiset.filter_map, Finset.filter_val]
  rfl

theorem down_sum_map_val {ι : Type*} (S : Finset ι) (φ : ι → ℕ × Rec) (f : ℕ × Rec → ℕ) :
    ((S.val.map φ).map f).sum = ∑ j ∈ S, f (φ j) := by
  rw [Multiset.map_map]
  rfl

/-! ### The groups and the settled robots at a node -/

/-- The group at `v`: the robots at `v` waiting or travelling. -/
def downGrp (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec) (v : Fin w.n) :
    Finset (Fin w.team) :=
  Finset.univ.filter (fun j => (c j).1 = v ∧ ((c j).2.st = 1 ∨ (c j).2.st = 3))

/-- The labels and records of the settled robots at `v`. -/
def downSetl (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec) (v : Fin w.n) :
    Multiset (ℕ × Rec) :=
  (Finset.univ.filter (fun j => (c j).1 = v ∧ (c j).2.st = 2)).val.map
    (fun j => (w.labels j, (c j).2))

/-- The port of the group robot of rank `k` at `v`. -/
def downGp (w : GraphAgentInstance) (s ρ : ℕ) (c : Fin w.team → Fin w.n × Rec) (v : Fin w.n)
    (k : ℕ) : Option ℕ :=
  groupPort (w.G.degree v) s ρ k (downSetl w c v)

/-- The rank of a robot in the group at its node. -/
def downRank (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec) (i : Fin w.team) : ℕ :=
  ((downGrp w c (c i).1).filter (fun j => w.labels j < w.labels i)).card

/-- The record of a group robot leaving by the port `q` (arrival port `a`). -/
def downTravRec (R : Rec) (a q : ℕ) : Rec := { advance R with st := 3, pp := cap R.K a, pap := cap R.K q }

/-- The record of a group robot that keeps waiting. -/
def downWaitRec (R : Rec) : Rec := { advance R with st := 1 }

/-- The round of a group robot. -/
theorem down_stageNext_group (w : GraphAgentInstance) (s ρ : ℕ) (c : Fin w.team → Fin w.n × Rec)
    (i : Fin w.team) (hs : (c i).2.s = s) (hρ : (c i).2.ρ = ρ)
    (hg : ((c i).2.st = 3 ∧ ρ < s) ∨ ((c i).2.st = 1 ∧ ρ = 0)) :
    stageNext w c i = (moveTo w (c i).1 (downGp w s ρ c (c i).1 (downRank w c i)),
      match downGp w s ρ c (c i).1 (downRank w c i) with
        | some q => downTravRec (c i).2
            (if h : q < w.D then (w.G.rev (c i).1 ⟨q, h⟩).val else 0) q
        | none => downWaitRec (c i).2) := by
  have hst : (c i).2.st ≠ 2 := by omega
  have hO : ((Finset.univ.filter (fun j => j ≠ i ∧ (c j).1 = (c i).1)).val.map
      (fun j => (w.labels j, (c j).2))).filter (fun o => o.2.st = 2) = downSetl w c (c i).1 := by
    rw [down_filter_map_val, Finset.filter_filter]
    unfold downSetl
    congr 2
    apply Finset.filter_congr
    intro j _
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h1⟩, h2⟩
      rintro rfl; exact hst h2
  have hr : Multiset.card (((Finset.univ.filter (fun j => j ≠ i ∧ (c j).1 = (c i).1)).val.map
      (fun j => (w.labels j, (c j).2))).filter
        (fun o => (o.2.st = 1 ∨ o.2.st = 3) ∧ o.1 < w.labels i)) = downRank w c i := by
    rw [down_filter_map_val, Multiset.card_map, ← Finset.card_def, Finset.filter_filter]
    unfold downRank downGrp
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro j _
    constructor
    · rintro ⟨⟨_, h1⟩, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, h1⟩, h2, h3⟩
      rintro rfl; exact lt_irrefl _ h3
  have hg' : ((c i).2.st = 3 ∧ (c i).2.ρ < (c i).2.s) ∨ ((c i).2.st = 1 ∧ (c i).2.ρ = 0) := by
    rw [hs, hρ]; exact hg
  have hstep := down_step_group (w.G.degree (c i).1)
    (fun q => if h : q < w.D then (w.G.rev (c i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (c i).2
    ((Finset.univ.filter (fun j => j ≠ i ∧ (c j).1 = (c i).1)).val.map
        (fun j => (w.labels j, (c j).2))) hg'
  rw [down_groupPort_filter, hO, hr, hs, hρ] at hstep
  unfold downGp
  cases hq : groupPort (w.G.degree (c i).1) s ρ (downRank w c i) (downSetl w c (c i).1) with
  | none =>
    rw [hq] at hstep
    exact stageNext_eq w c i _ none hstep
  | some q =>
    rw [hq] at hstep
    exact stageNext_eq w c i _ (some q) hstep

/-! ### Reading the invariant -/

theorem down_inv_settled {w : GraphAgentInstance} {root : Fin w.n} {s : ℕ} {home : Fin w.team → Fin w.n}
    {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec} (hD : DownInv w root s home ρ c) (i : Fin w.team)
    (h : (c i).2.st = 2) :
    w.H.dist root (home i) < s ∧
        (c i).2.dep = w.H.dist root (home i) ∧ SetPorts w root (home i) (c i).2 ∧
        (c i).2.need = cnt w root s (home i) ∧
        (cnt w root s (home i) = 0 → (c i).1 = home i) ∧
        (0 < cnt w root s (home i) → (c i).2.s = s ∧ (c i).2.ρ = ρ ∧
          (if ρ + 1 = w.H.dist root (home i) then IsParent w root (c i).1 (home i)
            else (c i).1 = home i)) := by
  rcases (hD.2.2.2.2 i).2 with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩
  · exact h2
  · omega
  · omega

theorem down_inv_wait {w : GraphAgentInstance} {root : Fin w.n} {s : ℕ} {home : Fin w.team → Fin w.n}
    {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec} (hD : DownInv w root s home ρ c) (i : Fin w.team)
    (h : (c i).2.st = 1) : (c i).2.s = s ∧ (c i).2.ρ = ρ ∧ (c i).1 = root := by
  rcases (hD.2.2.2.2 i).2 with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h1, -⟩
  · omega
  · exact h2
  · omega

theorem down_inv_trav {w : GraphAgentInstance} {root : Fin w.n} {s : ℕ} {home : Fin w.team → Fin w.n}
    {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec} (hD : DownInv w root s home ρ c) (i : Fin w.team)
    (h : (c i).2.st = 3) : 1 ≤ ρ ∧ (c i).2.s = s ∧ (c i).2.ρ = ρ ∧
        w.H.dist root (c i).1 = ρ ∧ SetPorts w root (c i).1 (c i).2 := by
  rcases (hD.2.2.2.2 i).2 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -, h2⟩
  · omega
  · omega
  · exact ⟨h1, h2⟩

theorem down_inv_st {w : GraphAgentInstance} {root : Fin w.n} {s : ℕ} {home : Fin w.team → Fin w.n}
    {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec} (hD : DownInv w root s home ρ c) (i : Fin w.team) :
    (c i).2.st = 1 ∨ (c i).2.st = 2 ∨ (c i).2.st = 3 := by
  rcases (hD.2.2.2.2 i).2 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩ <;> omega

/-- A parent is reached by the parent port. -/
theorem down_parent_eq (w : GraphAgentInstance) (htree : w.H.IsTree) (root x h : Fin w.n)
    (hx : IsParent w root x h) (p : Fin w.D) (hp : p.val < w.G.degree h)
    (hd : w.H.dist root (w.G.nbr h p) + 1 = w.H.dist root h) : x = w.G.nbr h p :=
  tree_parent_unique htree hx.1.symm (adj_nbr w h p hp).symm hx.2 hd

/-- At the frontier, the count of a node is its number of children. -/
theorem down_cnt_frontier (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n) (s : ℕ)
    (hv : w.H.dist root v + 1 = s) : cnt w root s v = (childPorts w root v).card := by
  rw [cnt_eq_sum w htree root v s (by omega)]
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have := cnt_self w htree root (w.G.nbr v p)
  rwa [hp.2, hv] at this

/-- The size of the group at a node of depth `ρ`. -/
theorem down_card_grp {w : GraphAgentInstance} (htree : w.H.IsTree) {root : Fin w.n} {s : ℕ}
    {home : Fin w.team → Fin w.n} {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec}
    (hD : DownInv w root s home ρ c) (v : Fin w.n) (hv : w.H.dist root v = ρ) :
    cnt w root s v ≤ (downGrp w c v).card ∧ (v ≠ root → (downGrp w c v).card = cnt w root s v) := by
  rcases Nat.eq_zero_or_pos ρ with h0 | h0
  · subst h0
    have hvr : v = root := (dist_eq_zero_iff w htree root v).mp hv
    subst hvr
    have he : downGrp w c v = Finset.univ.filter (fun i => (c i).2.st = 1) := by
      unfold downGrp
      apply Finset.filter_congr
      intro j _
      constructor
      · rintro ⟨-, h | h⟩
        · exact h
        · have := (down_inv_trav hD j h).1; omega
      · intro h; exact ⟨(down_inv_wait hD j h).2.2, Or.inl h⟩
    rw [he]
    exact ⟨hD.2.2.1 rfl, fun h => absurd rfl h⟩
  · have hvr : v ≠ root := fun h => by
      rw [h, SimpleGraph.dist_self] at hv; omega
    have he : downGrp w c v = Finset.univ.filter (fun i => (c i).2.st = 3 ∧ (c i).1 = v) := by
      unfold downGrp
      apply Finset.filter_congr
      intro j _
      constructor
      · rintro ⟨h1, h | h⟩
        · exact absurd ((down_inv_wait hD j h).2.2.symm.trans h1) (Ne.symm hvr)
        · exact ⟨h, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, Or.inr h1⟩
    rw [he, hD.2.2.2.1 h0 v hv]
    exact ⟨le_rfl, fun _ => rfl⟩

/-! ### The port of a group robot -/

/-- At the frontier, the group robots read the parent port of their node. -/
theorem down_gp_frontier {w : GraphAgentInstance} {root : Fin w.n} {s : ℕ}
    {home : Fin w.team → Fin w.n} {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec}
    (hD : DownInv w root s home ρ c) (hρs : ρ + 1 = s) (v : Fin w.n)
    (hv : w.H.dist root v = ρ) :
    ∃ hp : ℕ, (1 ≤ ρ → ∃ p0 : Fin w.D, p0.val = hp ∧ p0.val < w.G.degree v ∧
        w.H.dist root (w.G.nbr v p0) + 1 = w.H.dist root v) ∧
      ∀ k, downGp w s ρ c v k = (if (if 1 ≤ ρ ∧ hp ≤ k then k + 1 else k) < w.G.degree v then
        some (if 1 ≤ ρ ∧ hp ≤ k then k + 1 else k) else none) := by
  refine ⟨(((downSetl w c v).filter (fun o => o.2.st = 2 ∧ o.2.dep = ρ)).map (fun o => o.2.pp)).sum,
    ?_, ?_⟩
  · intro hρ1
    obtain ⟨h, hh, hhv⟩ := hD.2.1 v (by omega)
    have hset : (Finset.univ.filter (fun j => (c j).1 = v ∧ (c j).2.st = 2)).filter
        (fun j => (c j).2.st = 2 ∧ (c j).2.dep = ρ) = {h} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h3⟩
        obtain ⟨-, d, -, -, z, a⟩ := down_inv_settled hD j h2
        have hj : home j = v := by
          by_cases hc : cnt w root s (home j) = 0
          · rw [← z hc]; exact h1
          · obtain ⟨-, -, e⟩ := a (Nat.pos_of_ne_zero hc)
            rw [if_neg (by omega)] at e
            rw [← e]; exact h1
        exact hD.1 j h h2 hh (hj.trans hhv.symm)
      · rintro rfl
        obtain ⟨-, d, -, -, z, a⟩ := down_inv_settled hD j hh
        refine ⟨⟨?_, hh⟩, hh, by rw [d, hhv, hv]⟩
        by_cases hc : cnt w root s (home j) = 0
        · rw [z hc, hhv]
        · obtain ⟨-, -, e⟩ := a (Nat.pos_of_ne_zero hc)
          rw [if_neg (by rw [hhv]; omega)] at e
          rw [e, hhv]
    unfold downSetl
    rw [down_filter_map_val, down_sum_map_val, Finset.filter_filter]
    rw [Finset.filter_filter] at hset
    rw [hset, Finset.sum_singleton]
    obtain ⟨-, -, sp, -⟩ := down_inv_settled hD h hh
    obtain ⟨p, hp1, hp2, hp3, -⟩ := sp (by rw [hhv]; omega)
    rw [hhv] at hp2 hp3
    exact ⟨p, hp1, hp2, hp3⟩
  · intro k
    unfold downGp groupPort
    rw [if_pos hρs]

/-- The image of the elements whose key is in `X ⊆ image`. -/
theorem down_image_filter_mem {ι : Type*} [DecidableEq ι] (C : Finset ι) (a : ι → ℕ) (X : Finset ℕ)
    (hX : X ⊆ C.image a) : (C.filter (fun j => a j ∈ X)).image a = X := by
  ext q
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨-, hj⟩, rfl⟩; exact hj
  · intro hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hX hq)
    exact ⟨j, ⟨hj, hq⟩, rfl⟩

theorem down_image_filter_lt {ι : Type*} [DecidableEq ι] (C : Finset ι) (a : ι → ℕ) (t : ℕ) :
    (C.filter (fun j => a j < t)).image a = (C.image a).filter (· < t) := by
  ext q
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨hj, ht⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, ht⟩
  · rintro ⟨⟨j, hj, rfl⟩, ht⟩; exact ⟨j, ⟨hj, ht⟩, rfl⟩

/-- The live children of `v` (settled robots of depth `ρ + 1` at `v`). -/
theorem down_live_child {w : GraphAgentInstance} (htree : w.H.IsTree) {root : Fin w.n} {s : ℕ}
    {home : Fin w.team → Fin w.n} {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec}
    (hD : DownInv w root s home ρ c) (v : Fin w.n) (hv : w.H.dist root v = ρ) (j : Fin w.team)
    (h1 : (c j).1 = v) (h2 : (c j).2.st = 2) (h3 : (c j).2.dep = ρ + 1) :
    ∃ p : Fin w.D, p ∈ childPorts w root v ∧ 0 < cnt w root s (w.G.nbr v p) ∧
      (c j).2.pap = p.val ∧ (c j).2.need = cnt w root s (w.G.nbr v p) ∧
      home j = w.G.nbr v p := by
  obtain ⟨-, d, sp, nd, z, a⟩ := down_inv_settled hD j h2
  have hc : 0 < cnt w root s (home j) := by
    rcases Nat.eq_zero_or_pos (cnt w root s (home j)) with hc | hc
    · have := z hc; rw [h1] at this; rw [← this, hv] at d; omega
    · exact hc
  obtain ⟨-, -, e⟩ := a hc
  rw [if_pos (by omega), h1] at e
  obtain ⟨p', hp1, hp2, hp3, hp4⟩ := sp (by omega)
  have hpv : v = w.G.nbr (home j) p' := down_parent_eq w htree root v (home j) e p' hp2 hp3
  have hval := w.G.rev_valid (home j) p' hp2
  have hspec := w.G.rev_spec (home j) p' hp2
  rw [← hpv] at hval hspec
  refine ⟨w.G.rev (home j) p', ?_, ?_, ?_, ?_, hspec.symm⟩
  · simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hval, ?_⟩
    rw [hspec]; omega
  · rw [hspec]; exact hc
  · exact hp4.symm
  · rw [hspec]; exact nd

/-- Every child with a positive count has its live robot at `v`. -/
theorem down_live_child_exists {w : GraphAgentInstance} (htree : w.H.IsTree) {root : Fin w.n} {s : ℕ}
    {home : Fin w.team → Fin w.n} {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec}
    (hD : DownInv w root s home ρ c) (hρs : ρ + 1 < s) (v : Fin w.n)
    (hv : w.H.dist root v = ρ) (p : Fin w.D) (hp : p ∈ childPorts w root v)
    (hc : 0 < cnt w root s (w.G.nbr v p)) :
    ∃ j, (c j).1 = v ∧ (c j).2.st = 2 ∧ (c j).2.dep = ρ + 1 ∧ home j = w.G.nbr v p := by
  simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨j, hj, hhj⟩ := hD.2.1 (w.G.nbr v p) (by omega)
  obtain ⟨-, d, -, -, -, a⟩ := down_inv_settled hD j hj
  rw [hhj] at d a
  obtain ⟨-, -, e⟩ := a hc
  rw [if_pos (by omega)] at e
  refine ⟨j, ?_, hj, by omega, hhj⟩
  exact tree_parent_unique htree e.1.symm (adj_nbr w v p hp.1) e.2 (by omega)

/-- Away from the frontier, the group robots split by the needs of the live children. -/
theorem down_gp_inner {w : GraphAgentInstance} (htree : w.H.IsTree) {root : Fin w.n} {s : ℕ}
    {home : Fin w.team → Fin w.n} {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec}
    (hD : DownInv w root s home ρ c) (hρs : ρ + 1 < s) (v : Fin w.n)
    (hv : w.H.dist root v = ρ) (k : ℕ) :
    downGp w s ρ c v k = ivPort (((childPorts w root v).filter
        (fun p => 0 < cnt w root s (w.G.nbr v p))).image Fin.val)
      (fun q => if h : q < w.D then cnt w root s (w.G.nbr v ⟨q, h⟩) else 0) k := by
  set P := ((childPorts w root v).filter (fun p => 0 < cnt w root s (w.G.nbr v p))).image Fin.val
    with hP
  set g : ℕ → ℕ := fun q => if h : q < w.D then cnt w root s (w.G.nbr v ⟨q, h⟩) else 0 with hg
  set C := (Finset.univ.filter (fun j => (c j).1 = v ∧ (c j).2.st = 2)).filter
    (fun j => (c j).2.st = 2 ∧ (c j).2.dep = ρ + 1) with hC
  have memC : ∀ j, j ∈ C ↔ (c j).1 = v ∧ (c j).2.st = 2 ∧ (c j).2.dep = ρ + 1 := by
    intro j
    simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, b⟩, -, d⟩; exact ⟨a, b, d⟩
    · rintro ⟨a, b, d⟩; exact ⟨⟨a, b⟩, b, d⟩
  have K1 : ∀ j ∈ C, (c j).2.pap ∈ P ∧ (c j).2.need = g (c j).2.pap := by
    intro j hj
    obtain ⟨a, b, d⟩ := (memC j).mp hj
    obtain ⟨p, hp, hcp, hpap, hnd, -⟩ := down_live_child htree hD v hv j a b d
    refine ⟨?_, ?_⟩
    · rw [hP, Finset.mem_image]
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hcp⟩, hpap.symm⟩
    · rw [hnd, hpap, hg]
      simp only [p.isLt, dif_pos]
  have K2 : Set.InjOn (fun j => (c j).2.pap) C := by
    intro a ha b hb hab
    obtain ⟨a1, a2, a3⟩ := (memC a).mp ha
    obtain ⟨b1, b2, b3⟩ := (memC b).mp hb
    obtain ⟨p, -, -, hpap, -, ha'⟩ := down_live_child htree hD v hv a a1 a2 a3
    obtain ⟨q, -, -, hqap, -, hb'⟩ := down_live_child htree hD v hv b b1 b2 b3
    have hpq : p = q := Fin.ext (by simp only at hab; omega)
    rw [hpq] at ha'
    exact hD.1 a b a2 b2 (ha'.trans hb'.symm)
  have K3 : C.image (fun j => (c j).2.pap) = P := by
    apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      exact (K1 j hj).1
    · intro q hq
      rw [hP, Finset.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨j, j1, j2, j3, j4⟩ := down_live_child_exists htree hD hρs v hv p hp1 hp2
      have hj : j ∈ C := (memC j).mpr ⟨j1, j2, j3⟩
      obtain ⟨p', hp', -, hpap, -, j5⟩ := down_live_child htree hD v hv j j1 j2 j3
      have hpp : p = p' := by
        by_contra hne
        simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp'
        exact w.G.nbr_inj v p p' hp1.1 hp'.1 hne (j4.symm.trans j5)
      exact Finset.mem_image.mpr ⟨j, hj, by rw [hpap, hpp]⟩
  unfold downGp groupPort
  rw [if_neg (by omega)]
  simp only [downSetl, down_filter_map_val, Multiset.card_map, Multiset.map_map,
    Function.comp_def]
  rw [← hC]
  simp only [← Finset.sum_eq_multiset_sum, ← Finset.card_def]
  have hS : ∀ t, ∑ x ∈ C.filter (fun x => (c x).2.pap < t), (c x).2.need = ivS P g t := by
    intro t
    unfold ivS
    rw [← K3, ← down_image_filter_lt, Finset.sum_image (K2.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    apply Finset.sum_congr rfl
    intro x hx
    exact (K1 x (Finset.mem_filter.mp hx).1).2
  simp only [hS]
  have hT : C.filter (fun x => ivS P g (c x).2.pap ≤ k ∧ k < ivS P g (c x).2.pap + (c x).2.need) =
      C.filter (fun x => (c x).2.pap ∈ ivSel P g k) := by
    apply Finset.filter_congr
    intro x hx
    rw [(K1 x hx).2]
    simp only [ivSel, Finset.mem_filter, (K1 x hx).1, true_and]
  rw [hT]
  have hsub : ivSel P g k ⊆ C.image (fun j => (c j).2.pap) := by
    rw [K3]; exact Finset.filter_subset _ _
  have himg := down_image_filter_mem C (fun j => (c j).2.pap) (ivSel P g k) hsub
  have hinj : Set.InjOn (fun j => (c j).2.pap) (C.filter (fun x => (c x).2.pap ∈ ivSel P g k)) :=
    K2.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hcard : (C.filter (fun x => (c x).2.pap ∈ ivSel P g k)).card = (ivSel P g k).card := by
    rw [← Finset.card_image_of_injOn hinj, himg]
  have hsum : ∑ x ∈ C.filter (fun x => (c x).2.pap ∈ ivSel P g k), (c x).2.pap =
      ∑ q ∈ ivSel P g k, q := by
    have := Finset.sum_image (f := fun q : ℕ => q) hinj
    rw [himg] at this
    exact this.symm
  rw [hcard, hsum]
  rfl

/-- **The ports of a group**: every port taken is a child port; away from the root every group
robot leaves; through the port of each child leave exactly its count. -/
theorem down_gp_props {w : GraphAgentInstance} (htree : w.H.IsTree) {root : Fin w.n} {s : ℕ}
    {home : Fin w.team → Fin w.n} {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec}
    (hD : DownInv w root s home ρ c) (hρ : ρ < s) (v : Fin w.n)
    (hv : w.H.dist root v = ρ) :
    (∀ k q, k < (downGrp w c v).card → downGp w s ρ c v k = some q →
        ∃ p : Fin w.D, p.val = q ∧ p ∈ childPorts w root v) ∧
    (v ≠ root → ∀ k < (downGrp w c v).card, downGp w s ρ c v k ≠ none) ∧
    (∀ p ∈ childPorts w root v, ((Finset.range (downGrp w c v).card).filter
        (fun k => downGp w s ρ c v k = some p.val)).card = cnt w root s (w.G.nbr v p)) := by
  obtain ⟨hN1, hN2⟩ := down_card_grp htree hD v hv
  have hroot : v ≠ root → 1 ≤ ρ := by
    intro h
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · exact absurd ((dist_eq_zero_iff w htree root v).mp (by omega)) h
    · exact h0
  have hchild : ∀ p : Fin w.D, p ∈ childPorts w root v ↔
      p.val < w.G.degree v ∧ w.H.dist root (w.G.nbr v p) = ρ + 1 := by
    intro p
    simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and, hv]
  rcases Nat.lt_or_ge (ρ + 1) s with hρs | hρs
  · -- away from the frontier
    have hF := down_gp_inner htree hD hρs v hv
    set F := (childPorts w root v).filter (fun p => 0 < cnt w root s (w.G.nbr v p)) with hFdef
    set g : ℕ → ℕ := fun q => if h : q < w.D then cnt w root s (w.G.nbr v ⟨q, h⟩) else 0
      with hg
    have hgp : ∀ p : Fin w.D, g p.val = cnt w root s (w.G.nbr v p) := by
      intro p; rw [hg]; simp only [p.isLt, dif_pos]
    have hsum : ∑ q ∈ F.image Fin.val, g q = cnt w root s v := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
      simp only [hgp]
      rw [cnt_eq_sum w htree root v s (by omega), hFdef]
      apply Finset.sum_filter_of_ne
      intro p _ hp
      exact Nat.pos_of_ne_zero hp
    refine ⟨?_, ?_, ?_⟩
    · intro k q _ h
      rw [hF, ivPort_eq_some] at h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact ⟨p, rfl, (Finset.mem_filter.mp hp).1⟩
    · intro hr k hk
      rw [hF]
      apply ivPort_ne_none
      rw [hsum, ← hN2 hr]; exact hk
    · intro p hp
      simp only [hF]
      rw [card_ivPort _ _ _ _ (by rw [hsum]; exact hN1)]
      split_ifs with hin
      · exact hgp p
      · by_contra hne
        exact hin (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, by omega⟩, rfl⟩)
  · -- the frontier
    have hρs' : ρ + 1 = s := by omega
    obtain ⟨hp, hp0, hF⟩ := down_gp_frontier hD hρs' v hv
    have hcf := down_cnt_frontier w htree root v s (by omega)
    have hcc := card_childPorts w htree root v
    refine ⟨?_, ?_, ?_⟩
    · intro k q _ h
      rw [hF] at h
      split_ifs at h with h1 h2 h2
      all_goals
        obtain rfl := Option.some.inj h
        refine ⟨⟨_, lt_of_lt_of_le h2 (w.G.degree_le v)⟩, rfl, (hchild _).mpr ⟨h2, ?_⟩⟩
        rcases adj_dist w htree root v _ (adj_nbr w v ⟨_, lt_of_lt_of_le h2 (w.G.degree_le v)⟩ h2)
          with hd | hd
        · omega
        · rcases Nat.eq_zero_or_pos ρ with h0 | h0
          · omega
          · obtain ⟨p0, hp0v, hp0d, hp0p⟩ := hp0 h0
            have := upPort_unique w htree root v _ p0 h2 hp0d hd.symm hp0p
            have := congrArg Fin.val this
            simp only at this
            omega
    · intro hr k hk
      have h1 := hroot hr
      rw [hN2 hr, hcf, hcc, if_neg hr] at hk
      rw [hF]
      split_ifs <;> (try simp) <;> omega
    · intro p hpc
      have hp1 := (hchild p).mp hpc
      have hc1 : cnt w root s (w.G.nbr v p) = 1 := by
        have := cnt_self w htree root (w.G.nbr v p)
        rwa [hp1.2, hρs'] at this
      rw [hc1, Finset.card_eq_one]
      by_cases hr : v = root
      · have h0 : ρ = 0 := by rw [← hv, hr, SimpleGraph.dist_self]
        rw [hcf, hcc, if_pos hr] at hN1
        subst h0
        refine ⟨p.val, ?_⟩
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hF]
        constructor
        · rintro ⟨-, h⟩
          split_ifs at h with h1 h2 h2 <;> (try simp at h) <;> omega
        · rintro rfl
          refine ⟨by omega, ?_⟩
          split_ifs <;> (try simp) <;> omega
      · have h1 := hroot hr
        obtain ⟨p0, hp0v, hp0d, hp0p⟩ := hp0 h1
        have hne : p.val ≠ hp := by
          intro he
          have : p = p0 := Fin.ext (by omega)
          rw [this] at hp1
          omega
        rw [hN2 hr, hcf, hcc, if_neg hr]
        refine ⟨if p.val < hp then p.val else p.val - 1, ?_⟩
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hF]
        constructor
        · rintro ⟨-, h⟩
          split_ifs at h with a1 a2 a3 <;> (try simp at h) <;> split_ifs <;> omega
        · intro hk
          split_ifs at hk with a1 <;> (subst hk; refine ⟨by omega, ?_⟩; split_ifs <;> (try simp) <;> omega)

/-! ### One round of every robot -/

theorem down_moveTo_fin (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D) :
    moveTo w v (some p.val) = w.G.nbr v p := by
  simp [moveTo, p.isLt]

theorem down_setPorts_congr (w : GraphAgentInstance) (root h : Fin w.n) {R R' : Rec}
    (h1 : R'.pp = R.pp) (h2 : R'.pap = R.pap) (hR : SetPorts w root h R) :
    SetPorts w root h R' := by
  intro hd
  obtain ⟨p, a, b, d, e⟩ := hR hd
  exact ⟨p, a.trans h1.symm, b, d, e.trans h2.symm⟩

/-- The four kinds of robots in a round of the down phase. -/
theorem down_classify {w : GraphAgentInstance} {root : Fin w.n} {s : ℕ}
    {home : Fin w.team → Fin w.n} {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec}
    (hD : DownInv w root s home ρ c) (hρ : ρ < s) (i : Fin w.team) :
    ((c i).2.st = 2 ∧ (c i).2.need = 0 ∧ stageNext w c i = c i) ∨
    ((c i).2.st = 2 ∧ (c i).2.need ≠ 0 ∧ stageNext w c i = (moveTo w (c i).1
        (if 2 ≤ (c i).2.dep ∧ (c i).2.ρ + 2 = (c i).2.dep then some (c i).2.pp
          else if 1 ≤ (c i).2.dep ∧ (c i).2.ρ + 1 = (c i).2.dep then some (c i).2.pap
          else none), advance (c i).2)) ∨
    ((c i).2.st = 1 ∧ ρ ≠ 0 ∧ stageNext w c i = ((c i).1, advance (c i).2)) ∨
    (i ∈ downGrp w c (c i).1 ∧ w.H.dist root (c i).1 = ρ ∧ (c i).2.s = s ∧ (c i).2.ρ = ρ ∧
      stageNext w c i = (moveTo w (c i).1 (downGp w s ρ c (c i).1 (downRank w c i)),
        match downGp w s ρ c (c i).1 (downRank w c i) with
          | some q => downTravRec (c i).2
              (if h : q < w.D then (w.G.rev (c i).1 ⟨q, h⟩).val else 0) q
          | none => downWaitRec (c i).2)) := by
  have hmem : (c i).2.st = 1 ∨ (c i).2.st = 3 → i ∈ downGrp w c (c i).1 := by
    intro h
    simp only [downGrp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  rcases down_inv_st hD i with h | h | h
  · obtain ⟨hs, hr, hpos⟩ := down_inv_wait hD i h
    by_cases h0 : ρ = 0
    · refine Or.inr (Or.inr (Or.inr ⟨hmem (Or.inl h), ?_, hs, hr, ?_⟩))
      · rw [hpos, SimpleGraph.dist_self, h0]
      · exact down_stageNext_group w s ρ c i hs hr (Or.inr ⟨h, h0⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨h, h0, ?_⟩))
      exact stageNext_eq w c i _ none (step_wait _ _ _ _ _ h (by rw [hr]; exact h0))
  · by_cases hn : (c i).2.need = 0
    · refine Or.inl ⟨h, hn, ?_⟩
      exact stageNext_eq w c i _ none (step_frozen _ _ _ _ _ h hn)
    · refine Or.inr (Or.inl ⟨h, hn, ?_⟩)
      obtain ⟨hd, dep, -, nd, -, a⟩ := down_inv_settled hD i h
      obtain ⟨hs, hr, -⟩ := a (by omega)
      exact stageNext_eq w c i _ _ (down_step_active _ _ _ _ _ h hn (by omega) (by omega))
  · obtain ⟨h1, hs, hr, hd, -⟩ := down_inv_trav hD i h
    refine Or.inr (Or.inr (Or.inr ⟨hmem (Or.inr h), hd, hs, hr, ?_⟩))
    exact down_stageNext_group w s ρ c i hs hr (Or.inl ⟨h, hρ⟩)

theorem down_advance_st (R : Rec) : (advance R).st = R.st := (advance_fields R).1

/-- The settled robots stay settled, and nobody settles in the down phase. -/
theorem down_st_next_two {w : GraphAgentInstance} {root : Fin w.n} {s : ℕ}
    {home : Fin w.team → Fin w.n} {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec}
    (hD : DownInv w root s home ρ c) (hρ : ρ < s) (i : Fin w.team) :
    (stageNext w c i).2.st = 2 ↔ (c i).2.st = 2 := by
  rcases down_classify hD hρ i with ⟨h, -, e⟩ | ⟨h, -, e⟩ | ⟨h, -, e⟩ | ⟨hg, -, -, -, e⟩
  · rw [e]
  · rw [e]; simp only [down_advance_st]
  · rw [e]; simp only [down_advance_st, h]
  · rw [e]
    have hst : (c i).2.st = 1 ∨ (c i).2.st = 3 := (Finset.mem_filter.mp hg).2.2
    cases downGp w s ρ c (c i).1 (downRank w c i) with
    | none => simp only [downWaitRec]; omega
    | some q => simp only [downTravRec]; omega

theorem down_rk_lt (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec) (i : Fin w.team)
    (hi : i ∈ downGrp w c (c i).1) : downRank w c i < (downGrp w c (c i).1).card :=
  down_rank_lt_card _ _ i hi

/-- **Who arrives at a node `v'` of depth `ρ + 1`** as a traveller: the group robots at its
parent `v` that leave by the port `q0` towards `v'`. -/
theorem down_next_trav_iff {w : GraphAgentInstance} (htree : w.H.IsTree) {root : Fin w.n} {s : ℕ}
    {home : Fin w.team → Fin w.n} {ρ : ℕ} {c : Fin w.team → Fin w.n × Rec}
    (hD : DownInv w root s home ρ c) (hρ : ρ < s) (v : Fin w.n) (q0 : Fin w.D)
    (hv : w.H.dist root v = ρ) (hq0 : q0 ∈ childPorts w root v) (i : Fin w.team) :
    ((stageNext w c i).2.st = 3 ∧ (stageNext w c i).1 = w.G.nbr v q0) ↔
      (i ∈ downGrp w c v ∧ downGp w s ρ c v (downRank w c i) = some q0.val) := by
  have hq0' := hq0
  simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hq0'
  have notgrp : (c i).2.st = 2 → i ∉ downGrp w c v := by
    intro h hg
    have := (Finset.mem_filter.mp hg).2.2
    omega
  rcases down_classify hD hρ i with ⟨h, -, e⟩ | ⟨h, -, e⟩ | ⟨h, h0, e⟩ | ⟨hg, hd, hs, hr, e⟩
  · rw [e]
    constructor
    · rintro ⟨h3, -⟩; omega
    · rintro ⟨hg, -⟩; exact absurd hg (notgrp h)
  · rw [e]
    simp only [down_advance_st]
    constructor
    · rintro ⟨h3, -⟩; omega
    · rintro ⟨hg, -⟩; exact absurd hg (notgrp h)
  · rw [e]
    simp only [down_advance_st]
    constructor
    · rintro ⟨h3, -⟩; omega
    · rintro ⟨hg, -⟩
      have h1 := (Finset.mem_filter.mp hg).2.1
      have h2 := (down_inv_wait hD i h).2.2
      rw [h1] at h2
      rw [h2, SimpleGraph.dist_self] at hv
      omega
  · obtain ⟨u, hu⟩ : ∃ u, (c i).1 = u := ⟨_, rfl⟩
    have hgu := hg
    rw [hu] at e hd hgu
    have hlt := down_rk_lt w c i hg
    rw [hu] at hlt
    obtain ⟨P1, -, -⟩ := down_gp_props htree hD hρ u hd
    rw [e]
    constructor
    · intro hh
      cases hq : downGp w s ρ c u (downRank w c i) with
      | none =>
        rw [hq] at hh
        simp only [downWaitRec] at hh
        have := (Finset.mem_filter.mp hg).2.2
        omega
      | some q =>
        rw [hq] at hh
        obtain ⟨p, rfl, hp⟩ := P1 _ _ hlt hq
        have hp' := hp
        simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
        rw [down_moveTo_fin] at hh
        have huv : u = v := tree_parent_unique htree (hh.2 ▸ adj_nbr w u p hp'.1)
          (adj_nbr w v q0 hq0'.1) (by rw [← hh.2, hp'.2]) (by rw [hq0'.2])
        subst huv
        refine ⟨hgu, ?_⟩
        have : p = q0 := by
          by_contra hne
          exact w.G.nbr_inj u p q0 hp'.1 hq0'.1 hne hh.2
        rw [hq, this]
    · rintro ⟨hgv, hgp⟩
      have huv : u = v := by
        have := (Finset.mem_filter.mp hgv).2.1
        rw [← hu, this]
      subst huv
      rw [hgp, down_moveTo_fin]
      exact ⟨rfl, rfl⟩

/-- **Every robot after one round of the down phase.** -/
theorem down_next_robot {w : GraphAgentInstance} (htree : w.H.IsTree) (hkn : w.team = w.n)
    {root : Fin w.n} {s : ℕ} {home : Fin w.team → Fin w.n} {ρ : ℕ}
    {c : Fin w.team → Fin w.n × Rec} (hD : DownInv w root s home ρ c) (hρ : ρ < s)
    (hsn : s < w.n) (i : Fin w.team) :
    (stageNext w c i).2.K = w.team ∧
    (((stageNext w c i).2.st = 2 ∧ w.H.dist root (home i) < s ∧
        (stageNext w c i).2.dep = w.H.dist root (home i) ∧
        SetPorts w root (home i) (stageNext w c i).2 ∧
        (stageNext w c i).2.need = cnt w root s (home i) ∧
        (cnt w root s (home i) = 0 → (stageNext w c i).1 = home i) ∧
        (0 < cnt w root s (home i) → (stageNext w c i).2.s = s ∧ (stageNext w c i).2.ρ = ρ + 1 ∧
          (if ρ + 1 + 1 = w.H.dist root (home i) then IsParent w root (stageNext w c i).1 (home i)
            else (stageNext w c i).1 = home i))) ∨
      ((stageNext w c i).2.st = 1 ∧ (stageNext w c i).2.s = s ∧ (stageNext w c i).2.ρ = ρ + 1 ∧
        (stageNext w c i).1 = root) ∨
      (1 ≤ ρ + 1 ∧ (stageNext w c i).2.st = 3 ∧ (stageNext w c i).2.s = s ∧
        (stageNext w c i).2.ρ = ρ + 1 ∧
        w.H.dist root (stageNext w c i).1 = ρ + 1 ∧
        SetPorts w root (stageNext w c i).1 (stageNext w c i).2)) := by
  have hK : (c i).2.K = w.team := (hD.2.2.2.2 i).1
  have hcap : ∀ x, x ≤ w.n → cap (c i).2.K x = x := fun x hx => down_cap_of_le (by omega)
  rcases down_classify hD hρ i with ⟨h, hn, e⟩ | ⟨h, hn, e⟩ | ⟨h, h0, e⟩ | ⟨hg, hd, hs, hr, e⟩
  · -- frozen
    obtain ⟨hdl, dep, sp, nd, z, -⟩ := down_inv_settled hD i h
    rw [e]
    exact ⟨hK, Or.inl ⟨h, hdl, dep, sp, nd, z, fun hc => absurd hc (by omega)⟩⟩
  · -- active settled
    obtain ⟨hdl, dep, sp, nd, z, a⟩ := down_inv_settled hD i h
    have hc : 0 < cnt w root s (home i) := by omega
    obtain ⟨hs, hr, hpos⟩ := a hc
    rw [e, down_advance_of_lt (c i).2 (by omega)]
    dsimp only
    rw [hr, hcap (ρ + 1) (by omega)]
    refine ⟨hK, Or.inl ⟨h, hdl, dep, down_setPorts_congr w root (home i) rfl rfl sp, nd,
      fun hc0 => absurd hc0 (by omega), fun _ => ⟨hs, rfl, ?_⟩⟩⟩
    rw [dep]
    by_cases b1 : 2 ≤ w.H.dist root (home i) ∧ ρ + 2 = w.H.dist root (home i)
    · rw [if_pos b1, if_pos (by omega)]
      rw [if_neg (by omega)] at hpos
      obtain ⟨p, hp1, hp2, hp3, -⟩ := sp (by omega)
      rw [hpos, ← hp1, down_moveTo_fin]
      exact ⟨adj_nbr w (home i) p hp2, hp3⟩
    · rw [if_neg b1]
      by_cases b2 : 1 ≤ w.H.dist root (home i) ∧ ρ + 1 = w.H.dist root (home i)
      · rw [if_pos b2, if_neg (by omega)]
        rw [if_pos b2.2] at hpos
        obtain ⟨p, -, hp2, hp3, hp4⟩ := sp (by omega)
        have hx := down_parent_eq w htree root _ _ hpos p hp2 hp3
        rw [hx, ← hp4, down_moveTo_fin]
        exact w.G.rev_spec (home i) p hp2
      · rw [if_neg b2, if_neg (by omega)]
        rw [if_neg (by omega)] at hpos
        exact hpos
  · -- waiting, round ρ ≥ 1
    obtain ⟨hs, hr, hpos⟩ := down_inv_wait hD i h
    rw [e, down_advance_of_lt (c i).2 (by omega)]
    dsimp only
    rw [hr, hcap (ρ + 1) (by omega)]
    exact ⟨hK, Or.inr (Or.inl ⟨h, hs, by trivial, hpos⟩)⟩
  · -- a group robot
    obtain ⟨u, hu⟩ : ∃ u, (c i).1 = u := ⟨_, rfl⟩
    have hlt := down_rk_lt w c i hg
    rw [hu] at e hd hlt
    obtain ⟨P1, P2, -⟩ := down_gp_props htree hD hρ u hd
    rw [e]
    cases hq : downGp w s ρ c u (downRank w c i) with
    | none =>
      have hur : u = root := by
        by_contra hne
        exact P2 hne _ hlt hq
      simp only [downWaitRec]
      rw [down_advance_of_lt (c i).2 (by omega)]
      dsimp only
      rw [hr, hcap (ρ + 1) (by omega)]
      exact ⟨hK, Or.inr (Or.inl ⟨by trivial, hs, by trivial, hur⟩)⟩
    | some q =>
      obtain ⟨p, rfl, hp⟩ := P1 _ _ hlt hq
      have hp' := hp
      simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      simp only [downTravRec]
      rw [down_advance_of_lt (c i).2 (by omega)]
      dsimp only
      rw [dif_pos p.isLt, Fin.eta, down_moveTo_fin, hr, hcap (ρ + 1) (by omega)]
      have hrv := w.G.rev_valid u p hp'.1
      have hdeg1 := degree_le_n w (w.G.nbr u p)
      have hdeg2 := degree_le_n w u
      rw [hcap _ (by omega), hcap _ (by omega)]
      refine ⟨hK, Or.inr (Or.inr ⟨by omega, by trivial, hs, by trivial, by rw [hp'.2, hd], ?_⟩)⟩
      intro _
      refine ⟨w.G.rev u p, rfl, hrv, ?_, ?_⟩
      · rw [w.G.rev_spec u p hp'.1, hp'.2]
      · rw [rev_rev w u p hp'.1]

/-- **One round of the down phase** (`ρ < s`): the group at each node of depth `ρ` splits among
the children with positive count (by label rank, `groupPort`), one robot per child port at the
frontier `ρ = s - 1`; the settled robots of depth `ρ + 2` come up, those of depth `ρ + 1` go back
down. -/
theorem downInv_succ (w : GraphAgentInstance) (htree : w.H.IsTree)
    (hlab : Function.Injective w.labels) (hkn : w.team = w.n) (root : Fin w.n) (s : ℕ)
    (hs : 1 ≤ s) (hex : ∃ u, s ≤ w.H.dist root u) (home : Fin w.team → Fin w.n) (ρ : ℕ)
    (hρ : ρ < s) (c : Fin w.team → Fin w.n × Rec) (hD : DownInv w root s home ρ c) :
    DownInv w root s home (ρ + 1) (stageNext w c) := by
  obtain ⟨u0, hu0⟩ := hex
  have hsn : s < w.n := lt_of_le_of_lt hu0 (dist_lt_n w htree root u0)
  refine ⟨?_, ?_, ?_, ?_, fun i => down_next_robot htree hkn hD hρ hsn i⟩
  · intro i j hi hj he
    exact hD.1 i j ((down_st_next_two hD hρ i).mp hi) ((down_st_next_two hD hρ j).mp hj) he
  · intro v hv
    obtain ⟨i, hi, hh⟩ := hD.2.1 v hv
    exact ⟨i, (down_st_next_two hD hρ i).mpr hi, hh⟩
  · intro h; omega
  · intro _ v' hv'
    have hne : v' ≠ root := fun h => by rw [h, SimpleGraph.dist_self] at hv'; omega
    obtain ⟨p', hp'1, hp'2⟩ := exists_upPort w htree root v' hne
    have hq0v := w.G.rev_valid v' p' hp'1
    have hspec := w.G.rev_spec v' p' hp'1
    have hdv : w.H.dist root (w.G.nbr v' p') = ρ := by omega
    have hq0 : w.G.rev v' p' ∈ childPorts w root (w.G.nbr v' p') := by
      simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq0v, by rw [hspec]; omega⟩
    have hset : Finset.univ.filter
        (fun i => (stageNext w c i).2.st = 3 ∧ (stageNext w c i).1 = v') =
        (downGrp w c (w.G.nbr v' p')).filter
          (fun i => downGp w s ρ c (w.G.nbr v' p') (downRank w c i) = some (w.G.rev v' p').val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := down_next_trav_iff htree hD hρ (w.G.nbr v' p') (w.G.rev v' p') hdv hq0 i
      rw [hspec] at this
      exact this
    rw [hset]
    have hrk : (downGrp w c (w.G.nbr v' p')).filter
          (fun i => downGp w s ρ c (w.G.nbr v' p') (downRank w c i) = some (w.G.rev v' p').val) =
        (downGrp w c (w.G.nbr v' p')).filter (fun i => downGp w s ρ c (w.G.nbr v' p')
          ((downGrp w c (w.G.nbr v' p')).filter (fun j => w.labels j < w.labels i)).card =
            some (w.G.rev v' p').val) := by
      apply Finset.filter_congr
      intro i hi
      have h1 : (c i).1 = w.G.nbr v' p' := (Finset.mem_filter.mp hi).2.1
      unfold downRank
      rw [h1]
    rw [hrk, down_card_filter_rank _ _ (hlab.injOn)
      (fun k => downGp w s ρ c (w.G.nbr v' p') k = some (w.G.rev v' p').val)]
    rw [(down_gp_props htree hD hρ (w.G.nbr v' p') hdv).2.2 _ hq0, hspec]

end MobilityMatters.Survey.Dispersion.TreeRootedLogN
