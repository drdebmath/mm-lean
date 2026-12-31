module

public import MobilityMatters.Survey.Dispersion.DirectedDeficiency

@[expose] public section

/-!
# Dispersion on Eulerian directed graphs in `O(m)` rounds from rooted starts (hub task #7399)

**Row.** `Claims.dispersion.obligation_Italiano2022Directed_directed_1` over `model_directed`.  Source bounds, with
`φ` the deficiency (p. 4; the paper writes `d`): `O(φ k²)` rounds ([Italiano2022Directed] Theorem 1(a), p. 2) and
`O(φ k² + m)` rounds (Corollary 2, p. 5).  `DirectedDeficiency.lean` has `O(max(φ, 1) k² + m)` for every start.

**Deficiency `0`, rooted starts** (all robots on one node, p. 4): `O(m)` rounds are enough, by one program, with
`O(log (k + Δ_out))` bits, which is less than the `O(k log (k + Δ_out))` of the row.  **This is a partial
result: arbitrary starts at `φ = 0` are OPEN here.**

**The program is OURS**, not the paper's (Kwek's exploration, §4).  The group takes an unused port as long as its
node has one.  At a node without unused ports it takes every port a second time, the special port last.  The
special port of a node is the one by which the group left last during the closed tour in which it claimed the node
(the group numbers the closed tours).  The special ports form a tree towards the root, as in the
proof of the BEST theorem; so a group that is stuck has claimed every node.  Each port is taken at most twice.

**`O(φ k²)` for `φ ≥ 1`** (Theorem 1(a) without the `m` of Corollary 2) is false in the engine's model already at
`φ = 1`, `k = 2`, for every memory: a node with many loops and one other port (`not_max_deficiency_only`).  The
engine's `DiGraph` admits loops and parallel arcs, the paper's graphs `G = (V, E)` (p. 3) read as simple; the
witness here is NOT simple, so this does not refute Theorem 1(a) for simple graphs, which is not settled here.

| statement | Lean name | status |
|---|---|---|
| the invariant holds at the root and is kept by every step | `inv_init`, `inv_step` | PROVED |
| a stuck search has claimed every node (deficiency `0`) | `stuck_all` | PROVED |
| the run of the engine is the search | `run_eq`, `rep_step`, `main_run` | PROVED |
| dispersed after `2 m + k` rounds, and after `3 m` rounds; hypotheses `InstanceOk`, deficiency `0`, rooted start | `rooted_time`, `rooted_time_arcs` | PROVED (by our program) |
| at most `22 L + 28` bits, `L = log₂ (k + Δ_out)`; same hypotheses | `rooted_bits` | PROVED (by our program) |
| `O(max(φ, 1) k²)` rounds are not possible in the model (loops allowed), with any memory | `not_max_deficiency_only` | PROVED |
| `O(m)` at `φ = 0` from arbitrary starts; the row with `O(φ k² + m)` | — | NOT FORMALISED (open) |
| Theorem 1(a) for simple graphs with `φ ≥ 1` | — | NOT FORMALISED (open) |
-/

namespace MobilityMatters.Survey.Dispersion.DirectedEulerian

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedRows
open MobilityMatters.Survey.Dispersion.DirectedTime (hd hd_port pick pick_eq pick_none)
open MobilityMatters.Survey.Dispersion.DirectedDeficiency (indeg deficiency deficiency_eq_zero_iff sum_indeg
  uin uin_deg code code_inj code_lt le_maxOut)

/-! ## Counting arcs by their head -/

section
variable {n : ℕ}

/-- The number of pairs `(u, i)` with `i < c u` that `f` sends to `v`. -/
def cnt (f : Fin n → ℕ → Fin n) (c : Fin n → ℕ) (v : Fin n) : ℕ :=
  ∑ u, ∑ i ∈ Finset.range (c u), if f u i = v then 1 else 0

theorem cnt_congr {f f' : Fin n → ℕ → Fin n} {c c' : Fin n → ℕ} (hc : ∀ u, c' u = c u)
    (hf : ∀ u, ∀ i < c u, f' u i = f u i) (v : Fin n) : cnt f' c' v = cnt f c v := by
  unfold cnt
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hc u]
  exact Finset.sum_congr rfl fun i hi => by rw [hf u i (Finset.mem_range.1 hi)]

theorem cnt_add {f f' : Fin n → ℕ → Fin n} {c c' : Fin n → ℕ} {y : Fin n}
    (hc : ∀ u, c' u = c u + if u = y then 1 else 0) (hf : ∀ u, ∀ i < c' u, f' u i = f u i) (v : Fin n) :
    cnt f' c' v = cnt f c v + if v = f y (c y) then 1 else 0 := by
  have h0 : cnt f' c' v = cnt f c' v := cnt_congr (fun _ => rfl) hf v
  rw [h0]
  unfold cnt
  have h1 : ∀ u, (∑ i ∈ Finset.range (c' u), if f u i = v then 1 else 0) =
      (∑ i ∈ Finset.range (c u), if f u i = v then 1 else 0) +
        if u = y then (if v = f y (c y) then 1 else 0) else 0 := by
    intro u
    rw [hc u]
    by_cases hu : u = y
    · subst hu
      rw [ite_eq_left rfl, ite_eq_left rfl, Finset.sum_range_succ]
      congr 1
      by_cases hv : f u (c u) = v
      · rw [ite_eq_left hv, ite_eq_left hv.symm]
      · rw [ite_eq_right hv, ite_eq_right fun e => hv e.symm]
    · rw [ite_eq_right hu, ite_eq_right hu, Nat.add_zero, Nat.add_zero]
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_add_distrib]
  simp

theorem cnt_mono {f : Fin n → ℕ → Fin n} {c c' : Fin n → ℕ} (h : ∀ u, c u ≤ c' u) (v : Fin n) :
    cnt f c v ≤ cnt f c' v :=
  Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset (Finset.range_mono (h u))

theorem cnt_lt {f : Fin n → ℕ → Fin n} {c c' : Fin n → ℕ} (h : ∀ u, c u ≤ c' u) {v u : Fin n} {i : ℕ}
    (h1 : c u ≤ i) (h2 : i < c' u) (hf : f u i = v) : cnt f c v < cnt f c' v := by
  unfold cnt
  refine Finset.sum_lt_sum
    (fun u _ => Finset.sum_le_sum_of_subset (Finset.range_mono (h u))) ⟨u, Finset.mem_univ _, ?_⟩
  refine Finset.sum_lt_sum_of_subset (Finset.range_mono (h u)) (i := i) (Finset.mem_range.2 h2)
    (fun hi => absurd (Finset.mem_range.1 hi) (not_lt.2 h1)) ?_ (fun _ _ _ => Nat.zero_le _)
  rw [ite_eq_left hf]
  exact Nat.one_pos

/-- The order of the second round of the ports of a node of out-degree `d`: port `tp` last. -/
def sel (d tp i : ℕ) : ℕ := Equiv.swap tp (d - 1) i

theorem sel_lt {d tp i : ℕ} (h : tp < d) (hi : i < d) : sel d tp i < d := by
  unfold sel
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

theorem cnt_full (G : DiGraph n) {tp : Fin n → ℕ} (h : ∀ u, tp u < G.deg u) (v : Fin n) :
    cnt (fun u i => hd G u (sel (G.deg u) (tp u) i)) G.deg v = indeg G v := by
  rw [← uin_deg]
  unfold cnt uin
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_equiv (Equiv.swap (tp u) (G.deg u - 1)) (fun i => ?_) (fun i _ => rfl)
  have := h u
  rw [Finset.mem_range, Finset.mem_range, Equiv.swap_apply_def]
  split_ifs <;> omega

/-! ## Chains -/

theorem rtg_mono {α : Type*} {r r' : α → α → Prop} (h : ∀ a b, r a b → r' a b) {a b : α}
    (hr : Relation.ReflTransGen r a b) : Relation.ReflTransGen r' a b := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.tail ih (h _ _ h2)

/-- A chain can be cut at its first visit of `h`. -/
theorem rtg_cut {α : Type*} {r : α → α → Prop} (h : α) {a w : α} (hr : Relation.ReflTransGen r a w) :
    ∃ w', (w' = w ∨ w' = h) ∧ Relation.ReflTransGen (fun a b => a ≠ h ∧ r a b) a w' := by
  classical
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨w, Or.inl rfl, Relation.ReflTransGen.refl⟩
  | @head a b h1 _ ih =>
    by_cases ha : a = h
    · exact ⟨a, Or.inr ha, Relation.ReflTransGen.refl⟩
    · obtain ⟨w', h2, h3⟩ := ih
      exact ⟨w', h2, Relation.ReflTransGen.head ⟨ha, h1⟩ h3⟩

/-! ## The registers and one step -/

/-- What the settled robot of a claimed node stores: the number of ports taken once, the number of ports
taken twice, the special port, and the number of the tour in which the node was claimed. -/
structure NR where
  cur : ℕ
  rep : ℕ
  tp : ℕ
  ep : ℕ

/-- What the group carries: the number of the tour, and whether its last port was taken the second time. -/
structure GR where
  e : ℕ
  md : Bool

/-- The number of the tour to which an unused port taken now belongs. -/
def Ep (σ : GR) : ℕ := if σ.md = true then σ.e + 1 else σ.e

theorem Ep_true {σ : GR} (h : σ.md = true) : Ep σ = σ.e + 1 := ite_eq_left h

theorem Ep_false {σ : GR} (h : σ.md = false) : Ep σ = σ.e :=
  ite_eq_right (by rw [h]; exact Bool.false_ne_true)

theorem le_Ep (σ : GR) : σ.e ≤ Ep σ := by unfold Ep; split_ifs <;> omega

/-- One step of the group at a claimed node of out-degree `d`: the register, the memory, the port. -/
def gst (d : ℕ) (g : NR) (σ : GR) : NR × GR × Option ℕ :=
  if g.cur < d then
    (⟨g.cur + 1, g.rep, if g.ep = Ep σ then g.cur else g.tp, g.ep⟩, ⟨Ep σ, false⟩, some g.cur)
  else if g.rep < d then (⟨g.cur, g.rep + 1, g.tp, g.ep⟩, ⟨σ.e, true⟩, some (sel d g.tp g.rep))
  else (g, σ, none)

/-- The state of the search: claimed nodes, registers, the node and the memory of the group. -/
structure SS (n : ℕ) where
  V : Finset (Fin n)
  reg : Fin n → NR
  y : Fin n
  σ : GR

/-- The root is claimed. -/
def initS (s : Fin n) : SS n := ⟨{s}, fun _ => ⟨0, 0, 0, 0⟩, s, ⟨0, false⟩⟩

/-- The node of the group is claimed. -/
def claimS (S : SS n) : SS n := ⟨insert S.y S.V, Function.update S.reg S.y ⟨0, 0, 0, S.σ.e⟩, S.y, S.σ⟩

variable (G : DiGraph n)

/-- An unused port is taken. -/
def launchS (S : SS n) : SS n :=
  ⟨S.V, Function.update S.reg S.y ⟨(S.reg S.y).cur + 1, (S.reg S.y).rep,
      if (S.reg S.y).ep = Ep S.σ then (S.reg S.y).cur else (S.reg S.y).tp, (S.reg S.y).ep⟩,
    hd G S.y (S.reg S.y).cur, ⟨Ep S.σ, false⟩⟩

/-- A port is taken for the second time. -/
def replayS (S : SS n) : SS n :=
  ⟨S.V, Function.update S.reg S.y ⟨(S.reg S.y).cur, (S.reg S.y).rep + 1, (S.reg S.y).tp, (S.reg S.y).ep⟩,
    hd G S.y (sel (G.deg S.y) (S.reg S.y).tp (S.reg S.y).rep), ⟨S.σ.e, true⟩⟩

/-- **One step of the search.** -/
def stepS (S : SS n) : SS n :=
  if S.y ∈ S.V then
    ⟨S.V, Function.update S.reg S.y (gst (G.deg S.y) (S.reg S.y) S.σ).1,
      moveBy G S.y (gst (G.deg S.y) (S.reg S.y) S.σ).2.2, (gst (G.deg S.y) (S.reg S.y) S.σ).2.1⟩
  else claimS S

/-- Every port of the node of the group was taken twice. -/
def SS.Stuck (S : SS n) : Prop :=
  S.y ∈ S.V ∧ ¬ (S.reg S.y).cur < G.deg S.y ∧ ¬ (S.reg S.y).rep < G.deg S.y

theorem step_claim {S : SS n} (hy : S.y ∉ S.V) : stepS G S = claimS S := ite_eq_right hy

theorem step_launch {S : SS n} (hy : S.y ∈ S.V) (h : (S.reg S.y).cur < G.deg S.y) :
    stepS G S = launchS G S := by
  have e : gst (G.deg S.y) (S.reg S.y) S.σ = (⟨(S.reg S.y).cur + 1, (S.reg S.y).rep,
      if (S.reg S.y).ep = Ep S.σ then (S.reg S.y).cur else (S.reg S.y).tp, (S.reg S.y).ep⟩,
      ⟨Ep S.σ, false⟩, some (S.reg S.y).cur) := ite_eq_left h
  unfold stepS
  rw [ite_eq_left hy, e]
  rfl

theorem step_replay {S : SS n} (hy : S.y ∈ S.V) (h : ¬ (S.reg S.y).cur < G.deg S.y)
    (h' : (S.reg S.y).rep < G.deg S.y) : stepS G S = replayS G S := by
  have e : gst (G.deg S.y) (S.reg S.y) S.σ =
      (⟨(S.reg S.y).cur, (S.reg S.y).rep + 1, (S.reg S.y).tp, (S.reg S.y).ep⟩, ⟨S.σ.e, true⟩,
        some (sel (G.deg S.y) (S.reg S.y).tp (S.reg S.y).rep)) :=
    (ite_eq_right h).trans (ite_eq_left h')
  unfold stepS
  rw [ite_eq_left hy, e]
  rfl

/-! ## The invariant -/

/-- The ports taken once. -/
def cu (S : SS n) (v : Fin n) : ℕ := (S.reg v).cur

/-- The ports taken twice. -/
def re (S : SS n) (v : Fin n) : ℕ := (S.reg v).rep

/-- The head of the `i`-th port of `u` in the second order. -/
def rr (S : SS n) (u : Fin n) (i : ℕ) : Fin n := hd G u (sel (G.deg u) (S.reg u).tp i)

/-- The special port of a node of an earlier tour. -/
abbrev Pc (s : Fin n) (E : ℕ) (S : SS n) (a b : Fin n) : Prop :=
  a ∈ S.V ∧ a ≠ s ∧ (S.reg a).ep < E ∧ b = hd G a (S.reg a).tp

/-- The special port of a node of the present tour, other than the node of the group. -/
abbrev Ph (s : Fin n) (E : ℕ) (S : SS n) (a b : Fin n) : Prop :=
  a ∈ S.V ∧ a ≠ s ∧ (S.reg a).ep = E ∧ a ≠ S.y ∧ b = hd G a (S.reg a).tp

/-- **The invariant** of a search from `s` whose present tour started at `z`. -/
structure Inv (s : Fin n) (S : SS n) (z : Fin n) : Prop where
  sV : s ∈ S.V
  cz : ∀ v, v ∉ S.V → (S.reg v).cur = 0 ∧ (S.reg v).rep = 0
  cdeg : ∀ v, (S.reg v).cur ≤ G.deg v
  rdeg : ∀ v, (S.reg v).rep ≤ G.deg v
  rc : ∀ v, 0 < (S.reg v).rep → (S.reg v).cur = G.deg v
  tpd : ∀ v, (S.reg v).tp < G.deg v
  epl : ∀ v ∈ S.V, (S.reg v).ep ≤ S.σ.e
  hdV : ∀ v, ∀ p < (S.reg v).cur, hd G v p ∈ S.V ∨ hd G v p = S.y
  yV : S.σ.md = true → S.y ∈ S.V
  zz : S.σ.md = false → z = s ∨ (z ∈ S.V ∧ (S.reg z).ep < Ep S.σ)
  bT : S.σ.md = true → ∀ v, cnt (hd G) (cu S) v = cu S v
  bF : S.σ.md = false → ∀ v, cnt (hd G) (cu S) v + (if v = z then 1 else 0) =
    cu S v + (if v = S.y then 1 else 0)
  bal : ∀ v, cnt (hd G) (cu S) v + cnt (rr G S) (re S) v + (if v = s then 1 else 0) =
    cu S v + re S v + (if v = S.y then 1 else 0)
  ec : S.σ.e ≤ ∑ v, cu S v
  cold : ∀ v ∈ S.V, (S.reg v).ep < Ep S.σ → Relation.ReflTransGen (Pc G s (Ep S.σ) S) v s
  hot : ∀ v ∈ S.V, (S.reg v).ep = Ep S.σ → ∃ w, (w = s ∨ w = S.y ∨ (w ∈ S.V ∧ (S.reg w).ep < Ep S.σ)) ∧
    Relation.ReflTransGen (Ph G s (Ep S.σ) S) v w

/-- The number of steps. -/
def pot (S : SS n) : ℕ := ∑ v, cu S v + ∑ v, re S v + S.V.card

variable {G}

theorem cnt_zero (f : Fin n → ℕ → Fin n) (v : Fin n) : cnt f (fun _ => 0) v = 0 := by
  unfold cnt; simp

theorem inv_init (hdeg : ∀ v, 0 < G.deg v) (s : Fin n) : Inv G s (initS s) s := by
  have hV : ∀ u, u ∈ (initS s).V ↔ u = s := fun u => Finset.mem_singleton
  have h1 : ∀ (f : Fin n → ℕ → Fin n) (v : Fin n), cnt f (cu (initS s)) v = 0 := fun f v => cnt_zero f v
  have h2 : ∀ (f : Fin n → ℕ → Fin n) (v : Fin n), cnt f (re (initS s)) v = 0 := fun f v => cnt_zero f v
  constructor
  · exact (hV s).2 rfl
  · exact fun _ _ => ⟨rfl, rfl⟩
  · exact fun _ => Nat.zero_le _
  · exact fun _ => Nat.zero_le _
  · exact fun _ h => absurd h (lt_irrefl _)
  · exact fun v => hdeg v
  · exact fun _ _ => le_rfl
  · exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  · exact fun _ => (hV s).2 rfl
  · exact fun _ => Or.inl rfl
  · exact fun _ v => h1 _ v
  · intro _ v; rw [h1]; rfl
  · intro v; rw [h1, h2]; rfl
  · exact Nat.zero_le _
  · intro v hv _; rw [(hV v).1 hv]
  · exact fun v hv _ => ⟨v, Or.inl ((hV v).1 hv), Relation.ReflTransGen.refl⟩

theorem pot_init (s : Fin n) : pot (initS s) = 1 := by
  have h1 : ∑ v, cu (initS s) v = 0 := Finset.sum_eq_zero fun _ _ => rfl
  have h2 : ∑ v, re (initS s) v = 0 := Finset.sum_eq_zero fun _ _ => rfl
  have h3 : (initS s).V.card = 1 := Finset.card_singleton s
  unfold pot
  omega

/-! ## The steps keep the invariant -/

theorem inv_claim (hdeg : ∀ v, 0 < G.deg v) {s z : Fin n} {S : SS n} (hI : Inv G s S z) (hy : S.y ∉ S.V) :
    Inv G s (claimS S) z ∧ pot (claimS S) = pot S + 1 := by
  have hmd : S.σ.md = false := by
    cases h : S.σ.md with
    | false => rfl
    | true => exact absurd (hI.yV h) hy
  have hE := Ep_false hmd
  have hne : ∀ v ∈ S.V, v ≠ S.y := fun v hv e => hy (by rw [← e]; exact hv)
  have hR : ∀ v, v ≠ S.y → (claimS S).reg v = S.reg v := fun v h => Function.update_of_ne h _ _
  have hRy : (claimS S).reg S.y = ⟨0, 0, 0, S.σ.e⟩ := Function.update_self _ _ _
  have hV : ∀ v, v ∈ (claimS S).V ↔ v = S.y ∨ v ∈ S.V := fun v => Finset.mem_insert
  have hc : ∀ v, cu (claimS S) v = cu S v := by
    intro v
    unfold cu
    by_cases h : v = S.y
    · rw [h, hRy, (hI.cz _ hy).1]
    · rw [hR v h]
  have hr : ∀ v, re (claimS S) v = re S v := by
    intro v
    unfold re
    by_cases h : v = S.y
    · rw [h, hRy, (hI.cz _ hy).2]
    · rw [hR v h]
  have h1 : ∀ v, cnt (hd G) (cu (claimS S)) v = cnt (hd G) (cu S) v :=
    cnt_congr hc fun _ _ _ => rfl
  have h2 : ∀ v, cnt (rr G (claimS S)) (re (claimS S)) v = cnt (rr G S) (re S) v := by
    refine cnt_congr hr fun u i hi => ?_
    have hu : u ≠ S.y := by
      intro h
      rw [h] at hi
      have : re S S.y = 0 := (hI.cz _ hy).2
      omega
    unfold rr; rw [hR u hu]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hV s).2 (Or.inr hI.sV)
  · intro v hv
    have h3 : v ≠ S.y := fun h => hv ((hV v).2 (Or.inl h))
    rw [hR v h3]
    exact hI.cz v fun h => hv ((hV v).2 (Or.inr h))
  · intro v; exact (hc v).le.trans (hI.cdeg v)
  · intro v; exact (hr v).le.trans (hI.rdeg v)
  · intro v h
    have h' : 0 < re (claimS S) v := h
    rw [hr v] at h'
    exact (hc v).trans (hI.rc v h')
  · intro v
    by_cases h : v = S.y
    · rw [h, hRy]; exact hdeg _
    · rw [hR v h]; exact hI.tpd v
  · intro v hv
    by_cases h : v = S.y
    · rw [h, hRy]; exact Nat.le_refl S.σ.e
    · rw [hR v h]; exact hI.epl v (((hV v).1 hv).resolve_left h)
  · intro v p hp
    have hp' : p < cu (claimS S) v := hp
    rw [hc v] at hp'
    rcases hI.hdV v p hp' with h | h
    · exact Or.inl ((hV _).2 (Or.inr h))
    · exact Or.inr h
  · exact fun _ => (hV _).2 (Or.inl rfl)
  · intro _
    rcases hI.zz hmd with h | ⟨h, h'⟩
    · exact Or.inl h
    · refine Or.inr ⟨(hV z).2 (Or.inr h), ?_⟩
      rw [hR z (hne z h)]; exact h'
  · intro h
    have h' : S.σ.md = true := h
    rw [hmd] at h'
    exact absurd h' Bool.false_ne_true
  · intro _ v; rw [h1, hc]; exact hI.bF hmd v
  · intro v; rw [h1, h2, hc, hr]; exact hI.bal v
  · rw [Finset.sum_congr rfl fun v _ => hc v]; exact hI.ec
  · intro v hv h
    have hvy : v ≠ S.y := by
      intro e
      rw [e, hRy] at h
      have h' : S.σ.e < Ep S.σ := h
      omega
    have hv' := ((hV v).1 hv).resolve_left hvy
    rw [hR v hvy] at h
    refine rtg_mono (fun a b hab => ?_) (hI.cold v hv' h)
    obtain ⟨a1, a2, a3, a4⟩ := hab
    refine ⟨(hV a).2 (Or.inr a1), a2, ?_, ?_⟩
    · rw [hR a (hne a a1)]; exact a3
    · rw [hR a (hne a a1)]; exact a4
  · intro v hv h
    by_cases hvy : v = S.y
    · exact ⟨v, Or.inr (Or.inl hvy), Relation.ReflTransGen.refl⟩
    have hv' := ((hV v).1 hv).resolve_left hvy
    rw [hR v hvy] at h
    obtain ⟨w, hw, hr'⟩ := hI.hot v hv' h
    refine ⟨w, ?_, rtg_mono (fun a b hab => ?_) hr'⟩
    · rcases hw with hw | hw | ⟨hw, hw'⟩
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · refine Or.inr (Or.inr ⟨(hV w).2 (Or.inr hw), ?_⟩)
        rw [hR w (hne w hw)]; exact hw'
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hab
      refine ⟨(hV a).2 (Or.inr a1), a2, ?_, a4, ?_⟩
      · rw [hR a (hne a a1)]; exact a3
      · rw [hR a (hne a a1)]; exact a5
  · have h3 : (claimS S).V.card = S.V.card + 1 := Finset.card_insert_of_notMem hy
    unfold pot
    have e1 : ∑ v, cu (claimS S) v = ∑ v, cu S v := Finset.sum_congr rfl fun v _ => hc v
    have e2 : ∑ v, re (claimS S) v = ∑ v, re S v := Finset.sum_congr rfl fun v _ => hr v
    rw [e1, e2, h3]
    omega

theorem sum_add_one {f f' : Fin n → ℕ} {y : Fin n} (h : ∀ v, f' v = f v + if v = y then 1 else 0) :
    ∑ v, f' v = ∑ v, f v + 1 := by
  rw [Finset.sum_congr rfl fun v _ => h v, Finset.sum_add_distrib]
  simp

theorem inv_launch {s z : Fin n} {S : SS n} (hI : Inv G s S z) (hy : S.y ∈ S.V)
    (hlt : (S.reg S.y).cur < G.deg S.y) :
    Inv G s (launchS G S) (if S.σ.md = true then S.y else z) ∧ pot (launchS G S) = pot S + 1 := by
  have hR : ∀ v, v ≠ S.y → (launchS G S).reg v = S.reg v := fun v h => Function.update_of_ne h _ _
  have hRy : (launchS G S).reg S.y = ⟨(S.reg S.y).cur + 1, (S.reg S.y).rep,
      if (S.reg S.y).ep = Ep S.σ then (S.reg S.y).cur else (S.reg S.y).tp, (S.reg S.y).ep⟩ :=
    Function.update_self _ _ _
  have hE : Ep (launchS G S).σ = Ep S.σ := rfl
  have hc : ∀ v, cu (launchS G S) v = cu S v + if v = S.y then 1 else 0 := by
    intro v
    unfold cu
    by_cases h : v = S.y
    · rw [h, hRy]; simp
    · rw [hR v h, ite_eq_right h, Nat.add_zero]
  have hr : ∀ v, re (launchS G S) v = re S v := by
    intro v
    unfold re
    by_cases h : v = S.y
    · rw [h, hRy]
    · rw [hR v h]
  have hep : ∀ v, ((launchS G S).reg v).ep = (S.reg v).ep := by
    intro v
    by_cases h : v = S.y
    · rw [h, hRy]
    · rw [hR v h]
  have htp : ∀ v, (S.reg v).ep ≠ Ep S.σ → ((launchS G S).reg v).tp = (S.reg v).tp := by
    intro v h'
    by_cases h : v = S.y
    · rw [h] at h'
      rw [h, hRy]; exact ite_eq_right h'
    · rw [hR v h]
  have hle : ∀ v ∈ S.V, (S.reg v).ep ≤ Ep S.σ := fun v hv => (hI.epl v hv).trans (le_Ep _)
  have hr0 : re S S.y = 0 := by
    by_contra h
    have h1 := hI.rc S.y (Nat.pos_of_ne_zero h)
    omega
  have h1 : ∀ v, cnt (hd G) (cu (launchS G S)) v = cnt (hd G) (cu S) v +
      if v = (launchS G S).y then 1 else 0 := cnt_add hc fun _ _ _ => rfl
  have h2 : ∀ v, cnt (rr G (launchS G S)) (re (launchS G S)) v = cnt (rr G S) (re S) v := by
    refine cnt_congr hr fun u i hi => ?_
    have hu : u ≠ S.y := by
      intro h
      rw [h] at hi
      omega
    unfold rr; rw [hR u hu]
  have hs := sum_add_one hc
  refine ⟨⟨hI.sV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    have h3 : v ≠ S.y := fun h => hv (by rw [h]; exact hy)
    rw [hR v h3]
    exact hI.cz v hv
  · intro v
    by_cases h : v = S.y
    · rw [h, hRy]; exact hlt
    · rw [hR v h]; exact hI.cdeg v
  · intro v; exact (hr v).le.trans (hI.rdeg v)
  · intro v h
    have h' : 0 < re (launchS G S) v := h
    rw [hr v] at h'
    have h3 : v ≠ S.y := by
      intro e
      rw [e] at h'
      omega
    rw [hR v h3]; exact hI.rc v h'
  · intro v
    by_cases h : v = S.y
    · rw [h, hRy]
      show (if (S.reg S.y).ep = Ep S.σ then (S.reg S.y).cur else (S.reg S.y).tp) < G.deg S.y
      split_ifs
      · exact hlt
      · exact hI.tpd _
    · rw [hR v h]; exact hI.tpd v
  · intro v hv; rw [hep]; exact hle v hv
  · intro v p hp
    have hp' : p < cu (launchS G S) v := hp
    rw [hc v] at hp'
    have hold : ∀ p < cu S v, hd G v p ∈ S.V := by
      intro p hp
      rcases hI.hdV v p hp with h | h
      · exact h
      · rw [h]; exact hy
    by_cases h : v = S.y
    · rw [ite_eq_left h] at hp'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with h3 | h3
      · exact Or.inl (hold p h3)
      · exact Or.inr (by subst h3; subst h; rfl)
    · rw [ite_eq_right h] at hp'
      exact Or.inl (hold p hp')
  · intro h; exact absurd h Bool.false_ne_true
  · intro _
    rw [hE, hep]
    cases hm : S.σ.md with
    | true =>
      right
      rw [ite_eq_left (rfl : true = true), Ep_true hm]
      exact ⟨hy, Nat.lt_succ_of_le (hI.epl _ hy)⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      exact hI.zz hm
  · intro h; exact absurd h Bool.false_ne_true
  · intro _ v
    rw [h1, hc]
    cases hm : S.σ.md with
    | true =>
      have := hI.bT hm v
      rw [ite_eq_left (rfl : true = true)]
      omega
    | false =>
      have := hI.bF hm v
      rw [ite_eq_right Bool.false_ne_true]
      omega
  · intro v
    rw [h1, h2, hc, hr]
    have := hI.bal v
    omega
  · rw [hs]
    have h3 := hI.ec
    have h4 : (launchS G S).σ.e ≤ S.σ.e + 1 := by
      show Ep S.σ ≤ _
      unfold Ep; split_ifs <;> omega
    omega
  · intro v hv h
    rw [hE, hep] at h
    rw [hE]
    refine rtg_mono (fun a b hab => ?_) (hI.cold v hv h)
    obtain ⟨a1, a2, a3, a4⟩ := hab
    exact ⟨a1, a2, by rw [hep]; exact a3, by rw [htp a (Nat.ne_of_lt a3)]; exact a4⟩
  · intro v hv h
    rw [hE, hep] at h
    rw [hE]
    obtain ⟨w, hw, hr'⟩ := hI.hot v hv h
    let Q : Fin n → Fin n → Prop := fun a b =>
      a ∈ S.V ∧ a ≠ s ∧ (S.reg a).ep = Ep S.σ ∧ b = hd G a ((launchS G S).reg a).tp
    have h3 : Relation.ReflTransGen Q v w := rtg_mono (fun a b hab => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hab
      exact ⟨a1, a2, a3, by rw [hR a a4]; exact a5⟩) hr'
    have h4 : ∃ w, (w = s ∨ w = (launchS G S).y ∨ (w ∈ S.V ∧ (S.reg w).ep < Ep S.σ)) ∧
        Relation.ReflTransGen Q v w := by
      rcases hw with hw | hw | hw
      · exact ⟨w, Or.inl hw, h3⟩
      · by_cases hys : S.y = s
        · exact ⟨w, Or.inl (hw.trans hys), h3⟩
        · rcases Nat.lt_or_eq_of_le (hle _ hy) with h5 | h5
          · exact ⟨w, Or.inr (Or.inr (by rw [hw]; exact ⟨hy, h5⟩)), h3⟩
          · rw [hw] at h3
            refine ⟨(launchS G S).y, Or.inr (Or.inl rfl), Relation.ReflTransGen.tail h3 ⟨hy, hys, h5, ?_⟩⟩
            rw [hRy]
            show hd G S.y (S.reg S.y).cur =
              hd G S.y (if (S.reg S.y).ep = Ep S.σ then (S.reg S.y).cur else (S.reg S.y).tp)
            rw [ite_eq_left h5]
      · exact ⟨w, Or.inr (Or.inr hw), h3⟩
    obtain ⟨w₁, hw₁, h5⟩ := h4
    obtain ⟨w₂, hw₂, h6⟩ := rtg_cut (launchS G S).y h5
    refine ⟨w₂, ?_, rtg_mono (fun a b hab => ?_) h6⟩
    · rcases hw₂ with e | e
      · rw [e, hep]; exact hw₁
      · exact Or.inr (Or.inl e)
    · obtain ⟨a0, a1, a2, a3, a4⟩ := hab
      exact ⟨a1, a2, by rw [hep]; exact a3, a0, a4⟩
  · have h3 : (launchS G S).V = S.V := rfl
    unfold pot
    have e1 : ∑ v, re (launchS G S) v = ∑ v, re S v := Finset.sum_congr rfl fun v _ => hr v
    rw [hs, e1, h3]
    omega

/-- When no unused port is left at the node of the group, the tour is closed. -/
theorem tour_closed (he : ∀ v, indeg G v = G.deg v) {s z : Fin n} {S : SS n} (hI : Inv G s S z)
    (hge : ¬ (S.reg S.y).cur < G.deg S.y) (hm : S.σ.md = false) : S.y = z := by
  by_contra h
  have h1 := hI.bF hm S.y
  rw [ite_eq_right h, ite_eq_left rfl] at h1
  have h2 : cnt (hd G) (cu S) S.y ≤ indeg G S.y := by
    rw [← uin_deg]; exact cnt_mono (c' := G.deg) hI.cdeg _
  rw [he] at h2
  have h3 : cu S S.y = (S.reg S.y).cur := rfl
  omega

theorem inv_replay (he : ∀ v, indeg G v = G.deg v) {s z : Fin n} {S : SS n} (hI : Inv G s S z)
    (hy : S.y ∈ S.V) (hge : ¬ (S.reg S.y).cur < G.deg S.y) (hlt : (S.reg S.y).rep < G.deg S.y) :
    Inv G s (replayS G S) z ∧ pot (replayS G S) = pot S + 1 := by
  have hR : ∀ v, v ≠ S.y → (replayS G S).reg v = S.reg v := fun v h => Function.update_of_ne h _ _
  have hRy : (replayS G S).reg S.y =
      ⟨(S.reg S.y).cur, (S.reg S.y).rep + 1, (S.reg S.y).tp, (S.reg S.y).ep⟩ := Function.update_self _ _ _
  have hE : Ep (replayS G S).σ = S.σ.e + 1 := rfl
  have hr : ∀ v, re (replayS G S) v = re S v + if v = S.y then 1 else 0 := by
    intro v
    unfold re
    by_cases h : v = S.y
    · rw [h, hRy]; simp
    · rw [hR v h, ite_eq_right h, Nat.add_zero]
  have hc : ∀ v, cu (replayS G S) v = cu S v := by
    intro v
    unfold cu
    by_cases h : v = S.y
    · rw [h, hRy]
    · rw [hR v h]
  have hep : ∀ v, ((replayS G S).reg v).ep = (S.reg v).ep := by
    intro v
    by_cases h : v = S.y
    · rw [h, hRy]
    · rw [hR v h]
  have htp : ∀ v, ((replayS G S).reg v).tp = (S.reg v).tp := by
    intro v
    by_cases h : v = S.y
    · rw [h, hRy]
    · rw [hR v h]
  have hcy : (S.reg S.y).cur = G.deg S.y := le_antisymm (hI.cdeg _) (not_lt.1 hge)
  have hold : ∀ v, ∀ p < (S.reg v).cur, hd G v p ∈ S.V := by
    intro v p hp
    rcases hI.hdV v p hp with h | h
    · exact h
    · rw [h]; exact hy
  have h1 : ∀ v, cnt (hd G) (cu (replayS G S)) v = cnt (hd G) (cu S) v := cnt_congr hc fun _ _ _ => rfl
  have h2 : ∀ v, cnt (rr G (replayS G S)) (re (replayS G S)) v = cnt (rr G S) (re S) v +
      if v = (replayS G S).y then 1 else 0 :=
    cnt_add hr fun u i _ => by unfold rr; rw [htp u]
  have hs := sum_add_one hr
  have hyc : S.y = s ∨ (S.reg S.y).ep < Ep S.σ := by
    cases hm : S.σ.md with
    | true => right; rw [Ep_true hm]; exact Nat.lt_succ_of_le (hI.epl _ hy)
    | false =>
      have h3 := hI.zz hm
      rw [← tour_closed he hI hge hm] at h3
      exact h3.imp id And.right
  refine ⟨⟨hI.sV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    have h3 : v ≠ S.y := fun h => hv (by rw [h]; exact hy)
    rw [hR v h3]
    exact hI.cz v hv
  · intro v; exact (hc v).le.trans (hI.cdeg v)
  · intro v
    by_cases h : v = S.y
    · rw [h, hRy]; exact hlt
    · rw [hR v h]; exact hI.rdeg v
  · intro v h
    by_cases h' : v = S.y
    · rw [h', hRy]; exact hcy
    · rw [hR v h'] at h ⊢; exact hI.rc v h
  · intro v; rw [htp]; exact hI.tpd v
  · intro v hv; rw [hep]; exact hI.epl v hv
  · intro v p hp
    have hp' : p < cu (replayS G S) v := hp
    rw [hc v] at hp'
    exact Or.inl (hold v p hp')
  · intro _
    exact hold S.y _ (by rw [hcy]; exact sel_lt (hI.tpd _) hlt)
  · intro h; exact absurd h.symm Bool.false_ne_true
  · intro _ v
    rw [h1, hc]
    cases hm : S.σ.md with
    | true => exact hI.bT hm v
    | false =>
      have h3 := hI.bF hm v
      rw [← tour_closed he hI hge hm] at h3
      omega
  · intro h; exact absurd h.symm Bool.false_ne_true
  · intro v
    rw [h1, h2, hc, hr]
    have := hI.bal v
    omega
  · rw [Finset.sum_congr rfl fun v _ => hc v]; exact hI.ec
  · intro v hv _
    rw [hE]
    have hEl : Ep S.σ ≤ S.σ.e + 1 := by unfold Ep; split_ifs <;> omega
    have hcold : ∀ v ∈ S.V, (S.reg v).ep < Ep S.σ →
        Relation.ReflTransGen (Pc G s (S.σ.e + 1) (replayS G S)) v s := by
      intro v hv h
      refine rtg_mono (fun a b hab => ?_) (hI.cold v hv h)
      obtain ⟨a1, a2, a3, a4⟩ := hab
      exact ⟨a1, a2, by rw [hep]; omega, by rw [htp]; exact a4⟩
    rcases Nat.lt_or_eq_of_le ((hI.epl v hv).trans (le_Ep _)) with h | h
    · exact hcold v hv h
    · obtain ⟨w, hw, hr'⟩ := hI.hot v hv h
      have h3 : Relation.ReflTransGen (Pc G s (S.σ.e + 1) (replayS G S)) v w := by
        refine rtg_mono (fun a b hab => ?_) hr'
        obtain ⟨a1, a2, a3, a4, a5⟩ := hab
        exact ⟨a1, a2, by rw [hep]; exact Nat.lt_succ_of_le (hI.epl a a1), by rw [htp]; exact a5⟩
      have h4 : w = s ∨ (w ∈ S.V ∧ (S.reg w).ep < Ep S.σ) := by
        rcases hw with hw | hw | hw
        · exact Or.inl hw
        · rw [hw]; exact hyc.imp id fun h => ⟨hy, h⟩
        · exact Or.inr hw
      rcases h4 with h4 | ⟨h4, h5⟩
      · rw [h4] at h3; exact h3
      · exact h3.trans (hcold w h4 h5)
  · intro v hv h
    rw [hE, hep] at h
    have := hI.epl v hv
    omega
  · have h3 : (replayS G S).V = S.V := rfl
    unfold pot
    have e1 : ∑ v, cu (replayS G S) v = ∑ v, cu S v := Finset.sum_congr rfl fun v _ => hc v
    rw [hs, e1, h3]
    omega

/-- **Every step keeps the invariant.** -/
theorem inv_step (hdeg : ∀ v, 0 < G.deg v) (he : ∀ v, indeg G v = G.deg v) {s z : Fin n} {S : SS n}
    (hI : Inv G s S z) (hs : ¬ S.Stuck G) :
    ∃ z', Inv G s (stepS G S) z' ∧ pot (stepS G S) = pot S + 1 := by
  by_cases hy : S.y ∈ S.V
  · by_cases h : (S.reg S.y).cur < G.deg S.y
    · rw [step_launch G hy h]; exact ⟨_, inv_launch hI hy h⟩
    · by_cases h' : (S.reg S.y).rep < G.deg S.y
      · rw [step_replay G hy h h']; exact ⟨_, inv_replay he hI hy h h'⟩
      · exact absurd ⟨hy, h, h'⟩ hs
  · rw [step_claim G hy]; exact ⟨_, inv_claim hdeg hI hy⟩

/-- **A stuck search has claimed every node.** -/
theorem stuck_all (hdeg : ∀ v, 0 < G.deg v) (he : ∀ v, indeg G v = G.deg v) (hsc : G.StronglyConnected)
    {s z : Fin n} {S : SS n} (hI : Inv G s S z) (hs : S.Stuck G) : ∀ v, v ∈ S.V := by
  obtain ⟨hy, h1, h2⟩ := hs
  have b1 : ∀ v, cnt (hd G) (cu S) v ≤ G.deg v := by
    intro v
    have h : cnt (hd G) (cu S) v ≤ indeg G v := by
      rw [← uin_deg]; exact cnt_mono (c' := G.deg) hI.cdeg _
    rwa [he] at h
  have b2 : ∀ v, cnt (rr G S) G.deg v = G.deg v := fun v => (cnt_full G hI.tpd v).trans (he v)
  have b3 : ∀ v, cnt (rr G S) (re S) v ≤ G.deg v := fun v => (cnt_mono hI.rdeg v).trans (b2 v).le
  have hcy : cu S S.y = G.deg S.y := le_antisymm (hI.cdeg _) (not_lt.1 h1)
  have hry : re S S.y = G.deg S.y := le_antisymm (hI.rdeg _) (not_lt.1 h2)
  have hys : S.y = s := by
    by_contra h
    have h3 := hI.bal S.y
    rw [ite_eq_right h, ite_eq_left rfl] at h3
    have := b1 S.y
    have := b3 S.y
    omega
  -- a node whose special port leads to a finished node is finished
  have key : ∀ v w, w = hd G v (S.reg v).tp → (re S w = G.deg w ∧ cu S w = G.deg w) →
      re S v = G.deg v ∧ cu S v = G.deg v := by
    rintro v w hw0 ⟨hw, hw'⟩
    have hd0 := hdeg v
    have h3 : re S v = G.deg v := by
      by_contra hne
      have h4 : re S v < G.deg v := lt_of_le_of_ne (hI.rdeg v) hne
      have h5 : rr G S v (G.deg v - 1) = w := by
        rw [hw0]
        exact congrArg (hd G v) (Equiv.swap_apply_right _ _)
      have h6 : cnt (rr G S) (re S) w < cnt (rr G S) G.deg w :=
        cnt_lt hI.rdeg (u := v) (i := G.deg v - 1) (Nat.le_sub_one_of_lt h4) (by omega) h5
      rw [b2] at h6
      have h7 := hI.bal w
      rw [hys] at h7
      have := b1 w
      omega
    exact ⟨h3, hI.rc v (by show 0 < re S v; omega)⟩
  let R : Fin n → Fin n → Prop := fun a b => b = hd G a (S.reg a).tp
  have hchain : ∀ v ∈ S.V, Relation.ReflTransGen R v s := by
    have hcold : ∀ v ∈ S.V, (S.reg v).ep < Ep S.σ → Relation.ReflTransGen R v s := fun v hv h =>
      rtg_mono (fun a b hab => hab.2.2.2) (hI.cold v hv h)
    intro v hv
    rcases Nat.lt_or_eq_of_le ((hI.epl v hv).trans (le_Ep _)) with h | h
    · exact hcold v hv h
    · obtain ⟨w, hw, hr⟩ := hI.hot v hv h
      have h3 : Relation.ReflTransGen R v w := rtg_mono (fun a b hab => hab.2.2.2.2) hr
      rcases hw with hw | hw | ⟨hw, hw'⟩
      · rw [hw] at h3; exact h3
      · rw [hw, hys] at h3; exact h3
      · exact h3.trans (hcold w hw hw')
  have hfin : ∀ v ∈ S.V, re S v = G.deg v ∧ cu S v = G.deg v := by
    intro v hv
    have hr := hchain v hv
    clear hv
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => rw [← hys]; exact ⟨hry, hcy⟩
    | @head a b h3 _ ih => exact key a b h3 ih
  have hreach : ∀ u v, G.Reach u v → u ∈ S.V → v ∈ S.V := by
    intro u v huv
    induction huv with
    | refl v => exact id
    | step v p u _ ih =>
      intro hv
      refine ih ?_
      have h3 : p.val < (S.reg v).cur := by
        have h4 : (S.reg v).cur = G.deg v := (hfin v hv).2
        rw [h4]; exact p.isLt
      have h5 := hI.hdV v p.val h3
      rw [hd_port] at h5
      rcases h5 with h5 | h5
      · exact h5
      · rw [h5]; exact hy
  exact fun v => hreach s v (hsc _ _) hI.sV

theorem pot_le {s z : Fin n} {S : SS n} (hI : Inv G s S z) : pot S ≤ 2 * G.arcs + S.V.card := by
  have h1 : ∑ v, cu S v ≤ G.arcs := Finset.sum_le_sum fun v _ => hI.cdeg v
  have h2 : ∑ v, re S v ≤ G.arcs := Finset.sum_le_sum fun v _ => hI.rdeg v
  unfold pot
  omega

end

/-! ## The program -/

/-- The state of a robot: settled with the register of its node, or in the group. -/
inductive St where
  | st (g : NR) : St
  | ug (σ : GR) : St

/-- `g` is the register of a settled robot. -/
def ResP (P : Set (ℕ × St)) (g : NR) : Prop := ∃ l, (l, St.st g) ∈ P

/-- `σ` is the memory of a robot of the group. -/
def GrpP (P : Set (ℕ × St)) (σ : GR) : Prop := ∃ l, (l, St.ug σ) ∈ P

open Classical in
/-- **The rule**: `P` is the set of labels and states on the node, `p` the robot itself. -/
noncomputable def act (d : ℕ) (P : Set (ℕ × St)) (p : ℕ × St) : St × Option ℕ :=
  match p.2 with
  | .st g =>
    match pick (GrpP P) with
    | none => (.st g, none)
    | some σ => (.st (gst d g σ).1, none)
  | .ug σ =>
    match pick (ResP P) with
    | none => if ∃ q ∈ P, q.1 < p.1 then (.ug σ, none) else (.st ⟨0, 0, 0, σ.e⟩, none)
    | some g => (.ug (gst d g σ).2.1, (gst d g σ).2.2)

/-- The numbers of a state. -/
def flt : St → List ℕ
  | .st g => [0, g.cur, g.rep, g.tp, g.ep]
  | .ug σ => [1, σ.e, if σ.md = true then 1 else 0, 0, 0]

theorem flt_inj {s s' : St} (h : flt s = flt s') : s = s' := by
  rcases s with ⟨⟨a, b, c, d⟩⟩ | ⟨⟨e, m⟩⟩ <;> rcases s' with ⟨⟨a', b', c', d'⟩⟩ | ⟨⟨e', m'⟩⟩
  · simp only [flt, List.cons.injEq, true_and, and_true] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  · simp [flt] at h
  · simp [flt] at h
  · cases m <;> cases m' <;> simp [flt] at h <;> subst h <;> rfl

/-- The register of a state. -/
def enc (s : St) : ℕ := code (flt s)

theorem enc_inj : Function.Injective enc := fun _ _ h => flt_inj (code_inj _ _ h)

theorem St.nonempty : Nonempty St := ⟨.ug ⟨0, false⟩⟩

/-- The state of a register. -/
noncomputable def dec : ℕ → St := @Function.invFun _ _ St.nonempty enc

theorem dec_enc (s : St) : dec (enc s) = s := @Function.leftInverse_invFun _ _ St.nonempty enc enc_inj s

/-- The labels and states on the node of a view. -/
def vset (V : DView) : Set (ℕ × St) :=
  {p | p = (V.label, dec V.own) ∨ ∃ q ∈ V.others, p = (q.1, dec q.2)}

/-- **The program.** -/
noncomputable def prog : DProgram where
  init := enc (.ug ⟨0, false⟩)
  step V := (enc (act V.outDeg (vset V) (V.label, dec V.own)).1,
    (act V.outDeg (vset V) (V.label, dec V.own)).2)

/-- A configuration: node and state of every robot. -/
abbrev Cf (k n : ℕ) := Fin k → Fin n × St

section
variable {k n : ℕ} (G : DiGraph n) (lab : Fin k → ℕ)

/-- The labels and states on the node `v`. -/
def PP (x : Cf k n) (v : Fin n) : Set (ℕ × St) := {p | ∃ i, (x i).1 = v ∧ p = (lab i, (x i).2)}

/-- One round. -/
noncomputable def nx (x : Cf k n) : Cf k n := fun i =>
  (moveBy G (x i).1 (act (G.deg (x i).1) (PP lab x (x i).1) (lab i, (x i).2)).2,
    (act (G.deg (x i).1) (PP lab x (x i).1) (lab i, (x i).2)).1)

end

/-- The run on configurations. -/
noncomputable def tr (w : DInstance) : ℕ → Cf w.team w.n
  | 0 => fun i => (w.start i, .ug ⟨0, false⟩)
  | t + 1 => nx w.G w.labels (tr w t)

theorem vset_view (hop : Bool) (w : DInstance) (x : Cf w.team w.n) (i : Fin w.team) :
    vset (view hop w (fun i => ((x i).1, enc (x i).2)) i) = PP w.labels x (x i).1 := by
  classical
  ext p
  simp only [vset, view, agentsAt, PP, Set.mem_ofPred_eq, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, Finset.mem_univ, true_and, dec_enc]
  constructor
  · rintro (rfl | ⟨q, ⟨i', ⟨h1, -⟩, rfl⟩, rfl⟩)
    · exact ⟨i, rfl, rfl⟩
    · exact ⟨i', h1, by simp only [dec_enc]⟩
  · rintro ⟨i', h1, rfl⟩
    by_cases hi : i' = i
    · subst hi; exact Or.inl rfl
    · exact Or.inr ⟨_, ⟨i', ⟨h1, fun h => hi (Option.some.inj h)⟩, rfl⟩, by simp only [dec_enc]⟩

/-- **The run of the engine is the run on configurations.** -/
theorem run_eq (hop : Bool) (w : DInstance) :
    ∀ t, run hop prog w t = fun i => ((tr w t i).1, enc (tr w t i).2)
  | 0 => rfl
  | t + 1 => by
    funext i
    show round hop prog w (run hop prog w t) i = _
    rw [run_eq hop w t]
    set V := view hop w (fun i => ((tr w t i).1, enc (tr w t i).2)) i with hV
    have h1 : vset V = PP w.labels (tr w t) (tr w t i).1 := vset_view hop w (tr w t) i
    have h2 : dec V.own = (tr w t i).2 := dec_enc _
    have h3 : prog.step V =
        (enc (act (w.G.deg (tr w t i).1) (PP w.labels (tr w t) (tr w t i).1)
            (w.labels i, (tr w t i).2)).1,
          (act (w.G.deg (tr w t i).1) (PP w.labels (tr w t) (tr w t i).1)
            (w.labels i, (tr w t i).2)).2) := by
      show (enc (act V.outDeg (vset V) (V.label, dec V.own)).1,
        (act V.outDeg (vset V) (V.label, dec V.own)).2) = _
      rw [h1, h2]
      rfl
    show (moveBy w.G (tr w t i).1 (prog.step V).2, (prog.step V).1) = _
    rw [h3]
    rfl

/-! ## The run is the search -/

section
variable {k n : ℕ} {G : DiGraph n} {lab : Fin k → ℕ}

/-- The configuration `x` shows the state `S` of the search. -/
structure Rep (x : Cf k n) (S : SS n) : Prop where
  own : ∀ v ∈ S.V, ∃ i, (x i).1 = v ∧ (x i).2 = .st (S.reg v)
  set : ∀ i g, (x i).2 = .st g → (x i).1 ∈ S.V ∧ g = S.reg (x i).1
  uniq : ∀ i i' g g', (x i).2 = .st g → (x i').2 = .st g' → (x i).1 = (x i').1 → i = i'
  grp : ∀ i σ, (x i).2 = .ug σ → (x i).1 = S.y ∧ σ = S.σ

theorem nx_idle {x : Cf k n} {i : Fin k} {g : NR} (hi : (x i).2 = .st g)
    (h : ∀ i' σ, (x i').2 = .ug σ → (x i').1 ≠ (x i).1) : nx G lab x i = x i := by
  have hc : pick (GrpP (PP lab x (x i).1)) = none := by
    refine pick_none ?_
    rintro σ ⟨l, i', h1, h2⟩
    exact h i' σ (congrArg Prod.snd h2).symm h1
  unfold nx
  rw [hi]
  simp only [act, hc]
  exact Prod.ext rfl hi.symm

theorem nx_settled {x : Cf k n} (h : ∀ i, ∃ g, (x i).2 = .st g) : nx G lab x = x := by
  funext i
  obtain ⟨g, hg⟩ := h i
  refine nx_idle hg fun i' σ h1 => ?_
  obtain ⟨g', hg'⟩ := h i'
  rw [hg'] at h1
  cases h1

theorem pick_grp {x : Cf k n} {S : SS n} (h : Rep x S) {j : Fin k} {σ : GR} (hj : (x j).2 = .ug σ) :
    pick (GrpP (PP lab x S.y)) = some S.σ := by
  obtain ⟨h1, h2⟩ := h.grp j σ hj
  refine pick_eq ⟨lab j, j, h1, by rw [hj, h2]⟩ ?_
  rintro σ' ⟨l, i', -, h4⟩
  exact (h.grp i' σ' (congrArg Prod.snd h4).symm).2

theorem nx_st {x : Cf k n} {S : SS n} (h : Rep x S) {j : Fin k} {σ : GR} (hj : (x j).2 = .ug σ) {i : Fin k}
    {g : NR} (hi : (x i).2 = .st g) (hy : (x i).1 = S.y) :
    nx G lab x i = (S.y, .st (gst (G.deg S.y) (S.reg S.y) S.σ).1) := by
  have h1 := (h.set i g hi).2
  rw [hy] at h1
  have hp := pick_grp (lab := lab) h hj
  unfold nx
  rw [hi, hy, h1]
  simp only [act, hp]
  rfl

theorem nx_ug {x : Cf k n} {S : SS n} (h : Rep x S) (hy : S.y ∈ S.V) {i : Fin k} {σ : GR}
    (hi : (x i).2 = .ug σ) : nx G lab x i = (moveBy G S.y (gst (G.deg S.y) (S.reg S.y) S.σ).2.2,
      .ug (gst (G.deg S.y) (S.reg S.y) S.σ).2.1) := by
  obtain ⟨h1, h2⟩ := h.grp i σ hi
  have hp : pick (ResP (PP lab x S.y)) = some (S.reg S.y) := by
    obtain ⟨j, j1, j2⟩ := h.own _ hy
    refine pick_eq ⟨lab j, j, j1, by rw [j2]⟩ ?_
    rintro g ⟨l, i', h3, h4⟩
    have := (h.set i' g (congrArg Prod.snd h4).symm).2
    rwa [h3] at this
  unfold nx
  rw [hi, h1, h2]
  simp only [act, hp]

theorem nx_claim {x : Cf k n} {S : SS n} (h : Rep x S) (hy : S.y ∉ S.V) {i : Fin k} {σ : GR}
    (hi : (x i).2 = .ug σ) :
    ((∃ j σ', (x j).2 = .ug σ' ∧ lab j < lab i) → nx G lab x i = (S.y, .ug S.σ)) ∧
    ((¬ ∃ j σ', (x j).2 = .ug σ' ∧ lab j < lab i) → nx G lab x i = (S.y, .st ⟨0, 0, 0, S.σ.e⟩)) := by
  obtain ⟨h1, h2⟩ := h.grp i σ hi
  have hp : pick (ResP (PP lab x S.y)) = none := by
    refine pick_none ?_
    rintro g ⟨l, i', h3, h4⟩
    have := (h.set i' g (congrArg Prod.snd h4).symm).1
    rw [h3] at this
    exact hy this
  have hq : (∃ q ∈ PP lab x S.y, q.1 < lab i) ↔ ∃ j σ', (x j).2 = .ug σ' ∧ lab j < lab i := by
    constructor
    · rintro ⟨q, ⟨j, j1, rfl⟩, h3⟩
      cases hj : (x j).2 with
      | st g =>
        have h4 := (h.set j g hj).1
        rw [j1] at h4
        exact absurd h4 hy
      | ug σ' => exact ⟨j, σ', hj, h3⟩
    · rintro ⟨j, σ', j1, j2⟩
      exact ⟨_, ⟨j, (h.grp j σ' j1).1, rfl⟩, j2⟩
  constructor
  · intro h3
    have h3' := hq.2 h3
    unfold nx
    rw [hi, h1, h2]
    simp only [act, hp]
    rw [ite_eq_left h3']
    rfl
  · intro h3
    have h3' := fun h => h3 (hq.1 h)
    unfold nx
    rw [hi, h1, h2]
    simp only [act, hp]
    rw [ite_eq_right h3']
    rfl

/-- **One round of the robots is one step of the search.** -/
theorem rep_step (hl : Function.Injective lab) {x : Cf k n} {S : SS n} (h : Rep x S)
    (hu : ∃ i σ, (x i).2 = .ug σ) : Rep (nx G lab x) (stepS G S) := by
  classical
  obtain ⟨j, σ₀, hj⟩ := hu
  have hid : ∀ i g, (x i).2 = .st g → (x i).1 ≠ S.y → nx G lab x i = x i := fun i g hi hy =>
    nx_idle hi fun i' σ h1 e => hy (e.symm.trans (h.grp i' σ h1).1)
  by_cases hy : S.y ∈ S.V
  · obtain ⟨a, ha⟩ : ∃ a, a = gst (G.deg S.y) (S.reg S.y) S.σ := ⟨_, rfl⟩
    have hS : stepS G S = ⟨S.V, Function.update S.reg S.y a.1, moveBy G S.y a.2.2, a.2.1⟩ := by
      rw [ha]; exact ite_eq_left hy
    have hst : ∀ i g, (x i).2 = .st g → (x i).1 = S.y → nx G lab x i = (S.y, .st a.1) := by
      intro i g hi h1
      rw [ha]; exact nx_st h hj hi h1
    have hug : ∀ i σ, (x i).2 = .ug σ → nx G lab x i = (moveBy G S.y a.2.2, .ug a.2.1) := by
      intro i σ hi
      rw [ha]; exact nx_ug h hy hi
    have hback : ∀ i g, (nx G lab x i).2 = .st g → (∃ g', (x i).2 = .st g') ∧ (nx G lab x i).1 = (x i).1 ∧
        g = Function.update S.reg S.y a.1 (x i).1 := by
      intro i g hi
      rcases hs : (x i).2 with g' | σ
      · refine ⟨⟨g', rfl⟩, ?_⟩
        by_cases h1 : (x i).1 = S.y
        · rw [hst i g' hs h1] at hi ⊢
          rw [h1, Function.update_self]
          exact ⟨rfl, (St.st.inj hi).symm⟩
        · rw [hid i g' hs h1] at hi ⊢
          rw [Function.update_of_ne h1]
          exact ⟨rfl, (h.set i g hi).2⟩
      · rw [hug i σ hs] at hi; cases hi
    rw [hS]
    refine ⟨fun v hv => ?_, fun i g hi => ?_, fun i i' g g' hi hi' he => ?_, fun i σ hi => ?_⟩
    · obtain ⟨i, i1, i2⟩ := h.own v hv
      refine ⟨i, ?_⟩
      show (nx G lab x i).1 = v ∧ (nx G lab x i).2 = St.st (Function.update S.reg S.y a.1 v)
      by_cases h1 : v = S.y
      · rw [hst i _ i2 (i1.trans h1), h1, Function.update_self]
        exact ⟨rfl, rfl⟩
      · rw [hid i _ i2 (by rw [i1]; exact h1), Function.update_of_ne h1]
        exact ⟨i1, i2⟩
    · obtain ⟨⟨g', h1⟩, h2, h3⟩ := hback i g hi
      rw [h2]
      exact ⟨(h.set i g' h1).1, h3⟩
    · obtain ⟨⟨g₁, h1⟩, h2, -⟩ := hback i g hi
      obtain ⟨⟨g₂, h3⟩, h4, -⟩ := hback i' g' hi'
      exact h.uniq i i' g₁ g₂ h1 h3 (by rw [← h2, ← h4]; exact he)
    · rcases hs : (x i).2 with g | σ'
      · by_cases h1 : (x i).1 = S.y
        · rw [hst i g hs h1] at hi; cases hi
        · rw [hid i g hs h1, hs] at hi; cases hi
      · rw [hug i σ' hs] at hi ⊢
        exact ⟨rfl, (St.ug.inj hi).symm⟩
  · rw [step_claim G hy]
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => ∃ σ, (x i).2 = .ug σ) lab
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, σ₀, hj⟩⟩
    obtain ⟨σ₁, hi₀⟩ := (Finset.mem_filter.1 hi₀).2
    have hmin : ∀ i σ, (x i).2 = .ug σ → lab i₀ ≤ lab i := fun i σ hi =>
      hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, hi⟩)
    have hz : nx G lab x i₀ = (S.y, .st ⟨0, 0, 0, S.σ.e⟩) := by
      refine (nx_claim h hy hi₀).2 ?_
      rintro ⟨j', σ', h1, h2⟩
      exact absurd (hmin j' σ' h1) (not_le.2 h2)
    have hug : ∀ i σ, (x i).2 = .ug σ → i ≠ i₀ → nx G lab x i = (S.y, .ug S.σ) := by
      intro i σ hi hne
      exact (nx_claim h hy hi).1 ⟨i₀, σ₁, hi₀, lt_of_le_of_ne (hmin i σ hi) fun e => hne (hl e).symm⟩
    have hid' : ∀ i g, (x i).2 = .st g → nx G lab x i = x i ∧ (x i).1 ≠ S.y := by
      intro i g hi
      have h1 : (x i).1 ≠ S.y := fun e => hy (by rw [← e]; exact (h.set i g hi).1)
      exact ⟨hid i g hi h1, h1⟩
    have hback : ∀ i g, (nx G lab x i).2 = .st g → i = i₀ ∨ (x i).2 = .st g := by
      intro i g hi
      rcases hs : (x i).2 with g' | σ
      · right; rw [(hid' i g' hs).1, hs] at hi; exact hi
      · left
        by_contra hne
        rw [hug i σ hs hne] at hi; cases hi
    refine ⟨fun v hv => ?_, fun i g hi => ?_, fun i i' g g' hi hi' he => ?_, fun i σ hi => ?_⟩
    · show ∃ i, (nx G lab x i).1 = v ∧
        (nx G lab x i).2 = St.st (Function.update S.reg S.y ⟨0, 0, 0, S.σ.e⟩ v)
      by_cases h1 : v = S.y
      · refine ⟨i₀, ?_⟩
        rw [hz, h1, Function.update_self]
        exact ⟨rfl, rfl⟩
      · obtain ⟨i, i1, i2⟩ := h.own v ((Finset.mem_insert.1 hv).resolve_left h1)
        refine ⟨i, ?_⟩
        rw [(hid' i _ i2).1, Function.update_of_ne h1]
        exact ⟨i1, i2⟩
    · show (nx G lab x i).1 ∈ insert S.y S.V ∧
        g = Function.update S.reg S.y ⟨0, 0, 0, S.σ.e⟩ (nx G lab x i).1
      rcases hback i g hi with h1 | h1
      · rw [h1, hz] at hi ⊢
        show S.y ∈ insert S.y S.V ∧ g = Function.update S.reg S.y ⟨0, 0, 0, S.σ.e⟩ S.y
        rw [Function.update_self]
        exact ⟨Finset.mem_insert_self _ _, (St.st.inj hi).symm⟩
      · obtain ⟨h2, h3⟩ := hid' i g h1
        rw [h2, Function.update_of_ne h3]
        exact ⟨Finset.mem_insert_of_mem (h.set i g h1).1, (h.set i g h1).2⟩
    · rcases hback i g hi with h1 | h1 <;> rcases hback i' g' hi' with h2 | h2
      · exact h1.trans h2.symm
      · obtain ⟨h3, h4⟩ := hid' i' g' h2
        rw [h1, hz, h3] at he
        exact absurd he.symm h4
      · obtain ⟨h3, h4⟩ := hid' i g h1
        rw [h2, hz, h3] at he
        exact absurd he h4
      · rw [(hid' i g h1).1, (hid' i' g' h2).1] at he
        exact h.uniq i i' g g' h1 h2 he
    · rcases hs : (x i).2 with g | σ'
      · rw [(hid' i g hs).1, hs] at hi; cases hi
      · by_cases h1 : i = i₀
        · rw [h1, hz] at hi; cases hi
        · rw [hug i σ' hs h1] at hi ⊢
          exact ⟨rfl, (St.ug.inj hi).symm⟩

theorem card_le {x : Cf k n} {S : SS n} (h : Rep x S) : S.V.card ≤ k := by
  classical
  choose f hf using fun v : {v // v ∈ S.V} => h.own v.1 v.2
  have h1 : Function.Injective f := fun v v' e => by
    have h2 := (hf v).1
    rw [e, (hf v').1] at h2
    exact Subtype.ext h2.symm
  have := Fintype.card_le_of_injective f h1
  simpa using this

/-- With a robot in the group, fewer than `k` nodes are claimed. -/
theorem card_lt {x : Cf k n} {S : SS n} (h : Rep x S) (hu : ∃ i σ, (x i).2 = .ug σ) : S.V.card < k := by
  classical
  obtain ⟨j, σ, hj⟩ := hu
  choose f hf using fun v : {v // v ∈ S.V} => h.own v.1 v.2
  have h1 : Function.Injective f := fun v v' e => by
    have h2 := (hf v).1
    rw [e, (hf v').1] at h2
    exact Subtype.ext h2.symm
  have h2 := Fintype.card_lt_of_injective_of_notMem f h1 (b := j) (by
    rintro ⟨v, hv⟩
    have h3 := (hf v).2
    rw [hv, hj] at h3
    cases h3)
  simpa using h2

end

/-! ## Rooted starts at deficiency `0` -/

/-- All robots start on one node ([Italiano2022Directed] p. 4, "rooted"). -/
def Rooted (w : DInstance) : Prop := ∀ i j, w.start i = w.start j

/-- The state before the first round. -/
def preS {n : ℕ} (s : Fin n) : SS n := ⟨∅, fun _ => ⟨0, 0, 0, 0⟩, s, ⟨0, false⟩⟩

theorem pre_step {n : ℕ} (G : DiGraph n) (s : Fin n) : stepS G (preS s) = initS s := by
  rw [step_claim G (Finset.notMem_empty _)]
  have h1 : insert s (∅ : Finset (Fin n)) = {s} := by simp
  have h2 : Function.update (fun _ : Fin n => (⟨0, 0, 0, 0⟩ : NR)) s ⟨0, 0, 0, 0⟩ = fun _ => ⟨0, 0, 0, 0⟩ :=
    Function.update_eq_self s _
  show SS.mk (insert s ∅) (Function.update (fun _ : Fin n => (⟨0, 0, 0, 0⟩ : NR)) s ⟨0, 0, 0, 0⟩) s ⟨0, false⟩ =
    SS.mk {s} (fun _ => ⟨0, 0, 0, 0⟩) s ⟨0, false⟩
  rw [h1, h2]

theorem rep_one {w : DInstance} (hl : Function.Injective w.labels) (hr : Rooted w) :
    Rep (tr w 1) (initS (w.start ⟨0, w.hteam⟩)) := by
  rw [← pre_step w.G]
  refine rep_step hl (x := tr w 0) ⟨?_, ?_, ?_, ?_⟩ ⟨⟨0, w.hteam⟩, _, rfl⟩
  · exact fun v hv => absurd hv (Finset.notMem_empty _)
  · intro i g h
    have h' : St.ug ⟨0, false⟩ = St.st g := h
    cases h'
  · intro i _ g _ h
    have h' : St.ug ⟨0, false⟩ = St.st g := h
    cases h'
  · intro i σ h
    have h' : St.ug ⟨0, false⟩ = St.ug σ := h
    exact ⟨hr _ _, (St.ug.inj h').symm⟩

/-- The run from round `1` on: `t` steps in round `t` as long as some robot is in the group. -/
theorem main_run {w : DInstance} (hw : InstanceOk w) (hn : 2 ≤ w.n) (h0 : deficiency w.G = 0) (hr : Rooted w)
    (t : ℕ) : ∃ S z, Rep (tr w (t + 1)) S ∧ Inv w.G (w.start ⟨0, w.hteam⟩) S z ∧
      ((∃ i σ, (tr w (t + 1) i).2 = .ug σ) → pot S = t + 1) := by
  obtain ⟨hsc, hkn, hl, -⟩ := hw
  have hdeg : ∀ v, 0 < w.G.deg v := fun v => deg_pos hsc hn v
  have he := (deficiency_eq_zero_iff w.G).1 h0
  induction t with
  | zero => exact ⟨_, _, rep_one hl hr, inv_init hdeg _, fun _ => pot_init _⟩
  | succ t ih =>
    obtain ⟨S, z, h1, h2, h3⟩ := ih
    by_cases hu : ∃ i σ, (tr w (t + 1) i).2 = .ug σ
    · have hs : ¬ S.Stuck w.G := by
        intro hs
        have h4 := stuck_all hdeg he hsc h2 hs
        have h5 := card_lt h1 hu
        rw [Finset.eq_univ_iff_forall.2 h4, Finset.card_univ, Fintype.card_fin] at h5
        omega
      obtain ⟨z', h4, h5⟩ := inv_step hdeg he h2 hs
      exact ⟨_, z', rep_step hl h1 hu, h4, fun _ => by rw [h5, h3 hu]⟩
    · have h4 : tr w (t + 1 + 1) = tr w (t + 1) := by
        refine nx_settled fun i => ?_
        rcases hs : (tr w (t + 1) i).2 with g | σ
        · exact ⟨g, rfl⟩
        · exact absurd ⟨i, σ, hs⟩ hu
      rw [h4]
      exact ⟨S, z, h1, h2, fun h => absurd h hu⟩

theorem tr_stay {w : DInstance} {T : ℕ} (h : ∀ i, ∃ g, (tr w T i).2 = .st g) : ∀ s, tr w (T + s) = tr w T
  | 0 => rfl
  | s + 1 => by
    show nx w.G w.labels (tr w (T + s)) = _
    rw [tr_stay h s]
    exact nx_settled h

/-- One node hosts one robot. -/
theorem time_small {w : DInstance} (hop : Bool) (hw : InstanceOk w) (hn : ¬ 2 ≤ w.n) (T : ℕ) :
    DTimeBound hop prog w T := by
  have h1 := hw.2.1
  refine ⟨0, Nat.zero_le _, fun i i' _ => ?_, fun t _ i => ?_⟩
  · have := i.isLt
    have := i'.isLt
    exact Fin.ext (by omega)
  · have h2 := (run hop prog w t i).1.isLt
    have h3 := (run hop prog w 0 i).1.isLt
    exact Fin.ext (by omega)

/-- **`2 m + k` rounds from a rooted start on an Eulerian graph.** -/
theorem rooted_time {w : DInstance} (hop : Bool) (hw : InstanceOk w) (h0 : deficiency w.G = 0) (hr : Rooted w) :
    DTimeBound hop prog w (2 * w.G.arcs + w.team) := by
  by_cases hn : 2 ≤ w.n
  · have hk := w.hteam
    obtain ⟨t, ht⟩ : ∃ t, 2 * w.G.arcs + w.team = t + 1 := ⟨2 * w.G.arcs + w.team - 1, by omega⟩
    obtain ⟨S, z, h1, h2, h3⟩ := main_run hw hn h0 hr t
    have h4 : ∀ i, ∃ g, (tr w (t + 1) i).2 = .st g := by
      intro i
      rcases hs : (tr w (t + 1) i).2 with g | σ
      · exact ⟨g, rfl⟩
      · have h5 := h3 ⟨i, σ, hs⟩
        have h6 := card_lt h1 ⟨i, σ, hs⟩
        have h7 := pot_le h2
        omega
    rw [ht]
    refine ⟨t + 1, le_rfl, ?_, fun t' ht' i => ?_⟩
    · intro i i' he
      have he' : (run hop prog w (t + 1) i).1 = (run hop prog w (t + 1) i').1 := he
      rw [run_eq] at he'
      obtain ⟨g, hg⟩ := h4 i
      obtain ⟨g', hg'⟩ := h4 i'
      exact h1.uniq i i' g g' hg hg' he'
    · obtain ⟨s, rfl⟩ : ∃ s, t' = t + 1 + s := ⟨t' - (t + 1), by omega⟩
      rw [run_eq, run_eq]
      show (tr w (t + 1 + s) i).1 = (tr w (t + 1) i).1
      rw [tr_stay h4 s]
  · exact time_small hop hw hn _

/-- **`O(m)` rounds from a rooted start on an Eulerian graph**: at most `3 m`. -/
theorem rooted_time_arcs {w : DInstance} (hop : Bool) (hw : InstanceOk w) (h0 : deficiency w.G = 0)
    (hr : Rooted w) : DTimeBound hop prog w (3 * w.G.arcs) := by
  by_cases hn : 2 ≤ w.n
  · obtain ⟨t, ht, h⟩ := rooted_time hop hw h0 hr
    have h1 : w.n ≤ w.G.arcs := by
      have h2 : ∑ _v : Fin w.n, 1 ≤ ∑ v, w.G.deg v := Finset.sum_le_sum fun v _ => deg_pos hw.1 hn v
      rw [← Finset.card_eq_sum_ones, Finset.card_univ, Fintype.card_fin] at h2
      exact h2
    have h2 := hw.2.1
    exact ⟨t, by omega, h⟩
  · exact time_small hop hw hn _

/-- The states of the run hold small numbers. -/
theorem rooted_flt {w : DInstance} (hw : InstanceOk w) (h0 : deficiency w.G = 0) (hr : Rooted w) (t : ℕ)
    (i : Fin w.team) : ∀ a ∈ flt (tr w t i).2, a ≤ w.G.maxOut + w.team * w.G.maxOut + 1 := by
  have hz : ∀ s : St, s = .ug ⟨0, false⟩ ∨ s = .st ⟨0, 0, 0, 0⟩ → ∀ a ∈ flt s,
      a ≤ w.G.maxOut + w.team * w.G.maxOut + 1 := by
    rintro s (rfl | rfl) a ha
    · simp [flt] at ha; omega
    · simp [flt] at ha; omega
  rcases t with _ | t
  · exact hz _ (Or.inl rfl)
  by_cases hn : 2 ≤ w.n
  · obtain ⟨S, z, h1, h2, -⟩ := main_run hw hn h0 hr t
    have hD := le_maxOut w
    have he : S.σ.e ≤ w.team * w.G.maxOut := by
      refine h2.ec.trans ?_
      rw [← Finset.sum_subset (f := cu S) (Finset.subset_univ S.V) fun v _ hv => (h2.cz v hv).1]
      have h3 := Finset.sum_le_card_nsmul S.V (cu S) w.G.maxOut fun v _ => (h2.cdeg v).trans (hD v)
      rw [smul_eq_mul] at h3
      exact h3.trans (Nat.mul_le_mul_right _ (card_le h1))
    intro a ha
    rcases hs : (tr w (t + 1) i).2 with g | σ
    · rw [hs] at ha
      obtain ⟨h3, h4⟩ := h1.set i g hs
      generalize (tr w (t + 1) i).1 = v at h3 h4
      have b1 := (h2.cdeg v).trans (hD v)
      have b2 := (h2.rdeg v).trans (hD v)
      have b3 := (h2.tpd v).le.trans (hD v)
      have b4 := h2.epl v h3
      rw [h4] at ha
      simp only [flt, List.mem_cons, List.not_mem_nil, or_false] at ha
      omega
    · rw [hs] at ha
      obtain ⟨-, h4⟩ := h1.grp i σ hs
      rw [h4] at ha
      simp only [flt, List.mem_cons, List.not_mem_nil, or_false] at ha
      have b5 : (if S.σ.md = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
  · have h1 := rep_one hw.2.2.1 hr
    have hkn := hw.2.1
    have h2 : ∀ i, (tr w 1 i).2 = .st ⟨0, 0, 0, 0⟩ := by
      intro i
      obtain ⟨j, -, hj⟩ := h1.own (w.start ⟨0, w.hteam⟩) (Finset.mem_singleton_self _)
      have e : i = j := by
        have := i.isLt
        have := j.isLt
        exact Fin.ext (by omega)
      rw [e]; exact hj
    refine hz _ (Or.inr ?_)
    rw [Nat.add_comm t 1, tr_stay (fun i => ⟨_, h2 i⟩) t]
    exact h2 i

/-- **The registers have `O(log (k + Δ_out))` bits.** -/
theorem rooted_mem {w : DInstance} (hop : Bool) (hw : InstanceOk w) (h0 : deficiency w.G = 0) (hr : Rooted w) :
    MemBound hop prog w (20 * Nat.log2 (w.team + w.G.maxOut) + 25) := by
  intro t i
  rw [run_eq]
  have h1 := rooted_flt hw h0 hr t i
  have hX : w.team + w.G.maxOut < 2 ^ (Nat.log2 (w.team + w.G.maxOut) + 1) := Nat.lt_log2_self
  have hk := w.hteam
  set L := Nat.log2 (w.team + w.G.maxOut)
  have h2 : w.G.maxOut + w.team * w.G.maxOut + 1 < 2 ^ (2 * L + 2) := by
    have e : 2 ^ (2 * L + 2) = 2 ^ (L + 1) * 2 ^ (L + 1) := by rw [← pow_add]; congr 1; ring
    have h3 : (w.team + w.G.maxOut + 1) * (w.team + w.G.maxOut + 1) ≤ 2 ^ (L + 1) * 2 ^ (L + 1) :=
      Nat.mul_le_mul hX hX
    have h4 : (w.team + w.G.maxOut + 1) * (w.team + w.G.maxOut + 1) =
        w.team * w.team + 2 * (w.team * w.G.maxOut) + w.G.maxOut * w.G.maxOut + 2 * w.team +
          2 * w.G.maxOut + 1 := by ring
    rw [h4, ← e] at h3
    omega
  have h5 := code_lt (e := 2 * L + 2) (flt (tr w t i).2) fun a ha => (h1 a ha).trans_lt h2
  have h6 : (flt (tr w t i).2).length = 5 := by cases (tr w t i).2 <;> rfl
  rw [h6, show (2 * (2 * L + 2) + 1) * 5 = 20 * L + 25 by ring] at h5
  exact Nat.size_le.2 h5

/-- **The memory of the program**, identifier included. -/
theorem rooted_bits {w : DInstance} (hop : Bool) (hw : InstanceOk w) (h0 : deficiency w.G = 0) (hr : Rooted w) :
    dBits hop prog w ≤ 22 * Nat.log2 (w.team + w.G.maxOut) + 28 := by
  classical
  have hB := rooted_mem hop hw h0 hr
  set L := Nat.log2 (w.team + w.G.maxOut)
  have hfind : (if h : ∃ B, MemBound hop prog w B then Nat.find h else 0) ≤ 20 * L + 25 := by
    rw [dite_eq_left ⟨_, hB⟩]; exact Nat.find_min' _ hB
  have hid : Nat.clog 2 (w.team + w.team ^ 2) ≤ 2 * L + 3 := by
    have h1 := MobilityMatters.Common.clog_add_sq_le w.team
    have h2 : Nat.log2 w.team ≤ L := by
      simp only [L, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    omega
  unfold dBits
  omega

/-! ## `O(φ k²)` rounds without `m`, at deficiency `1` -/

/-- Node `0` has `D + 1` ports; port `q` leads to node `1`, the others are loops.  Node `1` has two ports to
node `0`. -/
def loopG (D q : ℕ) : DiGraph 2 where
  deg v := if v = 0 then D + 1 else 2
  head v p := if v = 0 ∧ p.val = q then 1 else 0

/-- Two robots on node `0`. -/
def loopInst (D q : ℕ) : DInstance := ⟨2, loopG D q, 2, by norm_num, fun _ => 0, fun i => i.val⟩

theorem loop_head_one (D q : ℕ) (p : Fin ((loopG D q).deg 1)) : (loopG D q).head 1 p = 0 := by
  show (if (1 : Fin 2) = 0 ∧ p.val = q then (1 : Fin 2) else 0) = 0
  exact ite_eq_right fun h : (1 : Fin 2) = 0 ∧ p.val = q => absurd h.1 (by decide)

theorem loop_ok {D q : ℕ} (hq : q < D + 1) : InstanceOk (loopInst D q) := by
  have h01 : (loopG D q).Reach 0 1 := by
    refine DiGraph.Reach.step 0 (⟨q, hq⟩ : Fin ((loopG D q).deg 0)) 1 ?_
    have e : (loopG D q).head 0 (⟨q, hq⟩ : Fin ((loopG D q).deg 0)) = 1 := ite_eq_left ⟨rfl, rfl⟩
    rw [e]; exact DiGraph.Reach.refl _
  have h10 : (loopG D q).Reach 1 0 := by
    refine DiGraph.Reach.step 1 (⟨0, Nat.two_pos⟩ : Fin ((loopG D q).deg 1)) 0 ?_
    rw [loop_head_one]; exact DiGraph.Reach.refl _
  refine ⟨?_, le_rfl, fun i i' h => Fin.ext h, fun i => ?_⟩
  · show ∀ u v : Fin 2, (loopG D q).Reach u v
    exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨DiGraph.Reach.refl _, h01⟩,
      Fin.forall_fin_two.2 ⟨h10, DiGraph.Reach.refl _⟩⟩
  · have h : i.val < 2 := i.isLt
    show i.val < 2 + 2 ^ 2
    omega

theorem loop_deficiency {D q : ℕ} (hq : q < D + 1) : deficiency (loopG D q) = 1 := by
  have h1 : indeg (loopG D q) 1 = 1 := by
    unfold indeg
    rw [Fin.sum_univ_two]
    have e1 : (∑ p : Fin ((loopG D q).deg 0), if (loopG D q).head 0 p = 1 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨q, hq⟩ : Fin ((loopG D q).deg 0))]
      · exact ite_eq_left (ite_eq_left ⟨rfl, rfl⟩)
      · intro p _ hp
        have e : (loopG D q).head 0 p = 0 := ite_eq_right fun h => hp (Fin.ext h.2)
        rw [e]; exact ite_eq_right (by decide)
      · exact fun h => absurd (Finset.mem_univ _) h
    have e2 : (∑ p : Fin ((loopG D q).deg 1), if (loopG D q).head 1 p = 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [loop_head_one]; exact ite_eq_right (by decide)
    rw [e1, e2]
  have h2 := sum_indeg (loopG D q)
  have d0 : (loopG D q).deg 0 = D + 1 := rfl
  have d1 : (loopG D q).deg 1 = 2 := rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h1, d0, d1] at h2
  unfold deficiency
  rw [Fin.sum_univ_two, h1, d0, d1]
  omega

/-- The run of `alg` on `loopInst D q`. -/
noncomputable def lrun (alg : DProgram) (D q t : ℕ) : Fin 2 → Fin 2 × ℕ := run false alg (loopInst D q) t

/-- The answer of robot `i` when the pair is in the configuration `c`; it does not depend on `q`. -/
noncomputable def lans (alg : DProgram) (D : ℕ) (c : Fin 2 → Fin 2 × ℕ) (i : Fin 2) : ℕ × Option ℕ :=
  alg.step (view false (loopInst D (D + 1)) c i)

theorem lrun_succ (alg : DProgram) (D q t : ℕ) (i : Fin 2) :
    lrun alg D q (t + 1) i = (moveBy (loopG D q) (lrun alg D q t i).1 (lans alg D (lrun alg D q t) i).2,
      (lans alg D (lrun alg D q t) i).1) := rfl

theorem loop_stay {D q : ℕ} {o : Option ℕ} (h : o ≠ some q ∨ D + 1 ≤ q) : moveBy (loopG D q) 0 o = 0 := by
  cases o with
  | none => rfl
  | some p =>
    show (if h : p < (loopG D q).deg 0 then (loopG D q).head 0 ⟨p, h⟩ else 0) = 0
    by_cases hp : p < (loopG D q).deg 0
    · rw [dite_eq_left hp]
      refine ite_eq_right fun e => ?_
      have e' : p = q := e.2
      have hp' : p < D + 1 := hp
      rcases h with h | h
      · exact h (by rw [e'])
      · omega
    · rw [dite_eq_right hp]

/-- With only loops (`q = D + 1`) both robots stay on node `0`. -/
theorem lrun_ref (alg : DProgram) (D : ℕ) : ∀ t i, (lrun alg D (D + 1) t i).1 = 0
  | 0, _ => rfl
  | t + 1, i => by
    rw [lrun_succ, lrun_ref alg D t i]
    exact loop_stay (Or.inr le_rfl)

/-- As long as nobody names port `q`, the run is the one with only loops. -/
theorem lrun_eq (alg : DProgram) (D q : ℕ) : ∀ t,
    (∀ s < t, ∀ i, (lans alg D (lrun alg D (D + 1) s) i).2 ≠ some q) → lrun alg D q t = lrun alg D (D + 1) t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := lrun_eq alg D q t fun s hs => h s (by omega)
    funext i
    rw [lrun_succ alg D q, lrun_succ alg D (D + 1), ih, lrun_ref, loop_stay (Or.inl (h t (by omega) i)),
      loop_stay (Or.inr le_rfl)]

/-- **Every program needs more than `T` rounds** for some position of the port that leaves node `0`, if
`2 T ≤ D`. -/
theorem loop_lower (alg : DProgram) {D T : ℕ} (hT : 2 * T ≤ D) :
    ∃ q < D + 1, ∀ t, DispersedAt false alg (loopInst D q) t → T + 1 ≤ t := by
  classical
  let U : Finset ℕ := (Finset.range T ×ˢ (Finset.univ : Finset (Fin 2))).image fun x =>
    ((lans alg D (lrun alg D (D + 1) x.1) x.2).2).getD 0
  have hU : U.card < (Finset.range (D + 1)).card := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨q, hq, hqU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨q, Finset.mem_range.1 hq, fun t ht => ?_⟩
  by_contra hlt
  have h1 : lrun alg D q t = lrun alg D (D + 1) t := by
    refine lrun_eq alg D q t fun s hs i e => hqU ?_
    refine Finset.mem_image.2 ⟨(s, i), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_univ _⟩, ?_⟩
    show ((lans alg D (lrun alg D (D + 1) s) i).2).getD 0 = q
    rw [e]; rfl
  have h2 : ∀ i, (lrun alg D q t i).1 = 0 := fun i => by rw [h1]; exact lrun_ref alg D t i
  have h3 : (0 : Fin 2) = 1 := ht.1 ((h2 0).trans (h2 1).symm)
  exact absurd h3 (by decide)

/-- **`O(max(φ, 1) k²)` rounds are not possible in the model**, with any memory: the instances `loopInst` have
`φ = 1` and `k = 2`.  They have loops and parallel arcs, which the model admits and the paper's `G = (V, E)`
does not. -/
theorem not_max_deficiency_only :
    ¬ ClaimT MobilityMatters.Survey.Dispersion.Models.model_directed .finite .finite .finite
      (.bigO (fun w => (fun w : DInstance => max (deficiency w.G) 1 * w.team ^ 2) w)) := by
  rintro ⟨alg, C, -, -, -, ⟨⟨C', ht⟩, -⟩, hs⟩
  obtain ⟨q, hq, hlow⟩ := loop_lower alg (D := 10 * C') (T := 5 * C') (by omega)
  obtain ⟨⟨t, h1⟩, -⟩ := hs (loopInst (10 * C') q) ⟨loop_ok hq, trivial⟩
  have h2 := ht (loopInst (10 * C') q) ⟨loop_ok hq, trivial⟩
  have hb : ∃ T, DTimeBound false alg (loopInst (10 * C') q) T := ⟨t, t, le_rfl, h1⟩
  have h3 := dTime_ge hb hlow
  have h4 : dTime false alg (loopInst (10 * C') q) ≤
      C' * (max (deficiency (loopG (10 * C') q)) 1 * 2 ^ 2) + C' := h2
  have e : max 1 1 * 2 ^ 2 = 4 := by norm_num
  rw [loop_deficiency hq, e] at h4
  omega

end MobilityMatters.Survey.Dispersion.DirectedEulerian

#print axioms MobilityMatters.Survey.Dispersion.DirectedEulerian.rooted_time_arcs
#print axioms MobilityMatters.Survey.Dispersion.DirectedEulerian.rooted_bits
#print axioms MobilityMatters.Survey.Dispersion.DirectedEulerian.not_max_deficiency_only
