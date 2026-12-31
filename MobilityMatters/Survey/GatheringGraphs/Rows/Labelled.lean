module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Formalization.Bound.GatheringGraphs.Labelled
public import MobilityMatters.Graphs.HiddenEdge
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# Gathering in graphs, variant `labelled`: the row of [Pattanayak2026Rendezvous] (hub task #6246)

| Source | Lean name | Status |
|---|---|---|
| [Pattanayak2026Rendezvous] Corollary 3.8 (p. 15), `Ω(n^4 / k^4)` for every team `k ≥ 2` | `obligation_lb_Pattanayak2026Rendezvous_labelled_0` | PROVED at `model_labelled`, every size and every team `k ≥ 2`, constant `6912` |
| the same, for every program (solver or not), with the number of rounds | `exists_hard_instance` | PROVED for the labels `0, …, k - 1` |
| Lemma 3.1 (p. 10): the hidden edge, over `F₂` | `exists_signing`, `exists_light_edge` | PROVED |
| Lemma 3.2 (p. 11), connectivity only, for the graph used here | `gr_conn` | PROVED; the diameter is NOT FORMALISED |
| some algorithm solves `model_labelled` (the row's premise can be met) | none | NOT FORMALISED |

**The graph.** The source joins `k` two-sheet covers of `K_q`, `q = ⌊n/(2k)⌋`, into a ring through
the hidden edges, and pads by a path. The engine shows an agent the reverse port of every incident
edge before it moves, which the source does not, so an edge between the ends of two different
hidden edges could be recognised. Here agent `i` has a private part of three sheets
over `K_q`: the two-sheet cover of its signing (`some 0`, `some 1`) and a plain third sheet
(`none`). The copy of the hidden edge in sheet `1` and the edge below it in the third sheet are
exchanged crosswise, which keeps both port numbers of every edge. Node `0` of every third sheet
gets one more port, to a hub; the hub also has `r` leaves. No agent reaches a third sheet in the
first `T` rounds, so none sees the hub or a leaf. The size is `3 k q + 1 + r`, hence every
`n > 9 k`; for `n ≤ 9 k` the bound `n^4 / k^4` is at most `6561`, a constant.

**What differs from the source.** `q = ⌊(n-1)/(3k)⌋` in place of `⌊n/(2k)⌋`, which changes the
constant only. All agents start simultaneously, on distinct nodes. The labels are `0, …, k - 1`;
the source allows any `k` distinct labels (NOT FORMALISED; the row asks for one instance).
`exists_hard_instance` does not use that the algorithm is a solver, so the bound does not rest on
the row's premise. That solvers exist without knowledge of `n` and without communication is a
result of [Bouchard2023Chatter] (Theorem 4.1), which is not proved here.

The clique ports (`kn`, `bk`) and the counting lemmas of the hidden edge (`edges` to
`exists_signing`) are those of `Graphs/HiddenEdge.lean` (#6344, #6418), shared with
`Survey/Rendezvous/Rows/HiddenEdgeCover.lean`; `exists_light_edge` (one sequence) is local.
-/

namespace MobilityMatters.Survey.GatheringGraphs.RowsLabelled

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Survey.GatheringGraphs.Models
open MobilityMatters.Survey.Rendezvous.Rows.HiddenEdge

/-! ## 2. The hidden edge ([Pattanayak2026Rendezvous] Lemma 3.1) -/

section hide

variable {q : ℕ}

/-- **A light edge** for a sequence with fewer than `|E| β` moves. -/
theorem exists_light_edge (x : ℕ → Fin q) (T β : ℕ) (hT : T < (edges q).card * β) :
    ∃ a ∈ edges q, cnt x T a < β := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ _a ∈ edges q, β ≤ ∑ a ∈ edges q, cnt x T a := Finset.sum_le_sum hcon
  rw [Finset.sum_const, smul_eq_mul] at h1
  have := sum_cnt_le x T
  omega

end hide

/-! ## 3. The graph: a three-sheet part for every agent, a hub and leaves -/

section graph

variable {d k r : ℕ}

/-- The nodes: `((i, s), x)` is the node over `x` in the sheet `s` of the part of agent `i`
(`none` is the third sheet); `inr none` is the hub, `inr (some j)` a leaf. -/
abbrev Node (d k r : ℕ) : Type := ((Fin k × Option (ZMod 2)) × Fin (d + 1)) ⊕ Option (Fin r)

/-- The degrees. -/
def deg : Node d k r → ℕ
  | .inl ((_, s), x) => if s = none ∧ x = 0 then d + 1 else d
  | .inr none => k + r
  | .inr (some _) => 1

/-- The neighbours; `g i x y` moves the sheets of part `i` along the edge `xy`. -/
def nb (g : Fin k → Fin (d + 1) → Fin (d + 1) → Option (ZMod 2) → Option (ZMod 2)) :
    Node d k r → ℕ → Node d k r
  | .inl ((i, s), x), p =>
    if h : p < d then .inl ((i, g i x (kn x ⟨p, h⟩) s), kn x ⟨p, h⟩) else .inr none
  | .inr none, p =>
    if h : p < k then .inl ((⟨p, h⟩, none), 0)
    else if h : p - k < r then .inr (some ⟨p - k, h⟩) else .inr none
  | .inr (some _), _ => .inr none

/-- The reverse ports. -/
def rv : Node d k r → ℕ → ℕ
  | .inl ((i, _), _), p => if p < d then d - 1 - p else i.val
  | .inr none, p => if p < k then d else 0
  | .inr (some j), _ => k + j.val

/-- Every reverse port is below the degree bound of the instance. -/
theorem rv_lt (v : Node d k r) (p : ℕ) : rv v p < d + 1 + k + r := by
  rcases v with ⟨⟨i, s⟩, x⟩ | _ | j
  · show (if p < d then d - 1 - p else i.val) < _
    have := i.isLt
    split_ifs <;> omega
  · show (if p < k then d else 0) < _
    split_ifs <;> omega
  · show k + j.val < _
    have := j.isLt
    omega

/-- The degrees are below the degree bound of the instance. -/
theorem deg_le (v : Node d k r) : deg v ≤ d + 1 + k + r := by
  rcases v with ⟨⟨i, s⟩, x⟩ | _ | j
  · show (if s = none ∧ x = 0 then d + 1 else d) ≤ _
    split_ifs <;> omega
  · show k + r ≤ _
    omega
  · show 1 ≤ _
    omega

/-- Every node of a part has the `d` ports of the clique. -/
theorem le_deg (v : (Fin k × Option (ZMod 2)) × Fin (d + 1)) :
    d ≤ deg (r := r) (.inl v) := by
  show d ≤ if v.1.2 = none ∧ v.2 = 0 then d + 1 else d
  split_ifs <;> omega

variable (g : Fin k → Fin (d + 1) → Fin (d + 1) → Option (ZMod 2) → Option (ZMod 2))

/-- A port of a part leads along the clique. -/
theorem nb_part (i : Fin k) (s : Option (ZMod 2)) (x : Fin (d + 1)) (p : ℕ) (h : p < d) :
    nb (r := r) g (.inl ((i, s), x)) p =
      .inl ((i, g i x (kn x ⟨p, h⟩) s), kn x ⟨p, h⟩) := dite_eq_left h

/-- The extra port of a part leads to the hub. -/
theorem nb_part_hub (i : Fin k) (s : Option (ZMod 2)) (x : Fin (d + 1)) (p : ℕ) (h : ¬ p < d) :
    nb (r := r) g (.inl ((i, s), x)) p = .inr none := dite_eq_right h

/-- A port of the hub leads to a third sheet. -/
theorem nb_hub (p : ℕ) (h : p < k) :
    nb (r := r) g (.inr none) p = .inl ((⟨p, h⟩, none), 0) := dite_eq_left h

/-- A port of the hub leads to a leaf. -/
theorem nb_hub_leaf (p : ℕ) (h : ¬ p < k) (h2 : p - k < r) :
    nb (r := r) g (.inr none) p = .inr (some ⟨p - k, h2⟩) :=
  (dite_eq_right h).trans (dite_eq_left h2)

/-- A valid extra port is port `d` of node `0` in a third sheet. -/
theorem extra_port {i : Fin k} {s : Option (ZMod 2)} {x : Fin (d + 1)} {p : ℕ}
    (hp : p < deg (r := r) (.inl ((i, s), x))) (h : ¬ p < d) : s = none ∧ x = 0 ∧ p = d := by
  have hp : p < if s = none ∧ x = 0 then d + 1 else d := hp
  split_ifs at hp with hs
  · exact ⟨hs.1, hs.2, by omega⟩
  · exact absurd hp h

/-- The two ends of an edge are reached through each other, by valid ports. -/
theorem nb_rv (hg : ∀ i x y f, g i y x (g i x y f) = f) (v : Node d k r) (p : ℕ)
    (hp : p < deg v) : nb g (nb g v p) (rv v p) = v ∧ rv v p < deg (nb g v p) := by
  rcases v with ⟨⟨i, s⟩, x⟩ | _ | j
  · by_cases h : p < d
    · have hq : d - 1 - p < d := by omega
      have h2 : rv (r := r) (.inl ((i, s), x)) p = d - 1 - p := ite_eq_left h
      rw [nb_part g i s x p h, h2]
      refine ⟨?_, ?_⟩
      · rw [nb_part g _ _ _ _ hq]
        have hk : kn (kn x ⟨p, h⟩) ⟨d - 1 - p, hq⟩ = x := kn_bk x ⟨p, h⟩
        rw [hk, hg]
      · exact hq.trans_le (le_deg _)
    · obtain ⟨rfl, rfl, rfl⟩ := extra_port hp h
      have h2 : rv (r := r) (.inl ((i, none), (0 : Fin (p + 1)))) p = i.val := ite_eq_right h
      rw [nb_part_hub g _ _ _ _ h, h2]
      refine ⟨nb_hub g i.val i.isLt, ?_⟩
      show i.val < k + r
      have := i.isLt
      omega
  · have hp : p < k + r := hp
    by_cases h : p < k
    · have h2 : rv (d := d) (k := k) (r := r) (.inr none) p = d := ite_eq_left h
      rw [nb_hub g p h, h2]
      refine ⟨nb_part_hub g _ _ _ _ (lt_irrefl d), ?_⟩
      show d < if (none : Option (ZMod 2)) = none ∧ (0 : Fin (d + 1)) = 0 then d + 1 else d
      rw [ite_eq_left ⟨rfl, rfl⟩]
      omega
    · have h2 : rv (d := d) (k := k) (r := r) (.inr none) p = 0 := ite_eq_right h
      rw [nb_hub_leaf g p h (by omega), h2]
      exact ⟨rfl, Nat.one_pos⟩
  · have := j.isLt
    refine ⟨?_, ?_⟩
    · show nb g (.inr none) (k + j.val) = _
      rw [nb_hub_leaf g _ (by omega) (by omega)]
      congr 2
      exact Fin.ext (by simp)
    · show k + j.val < k + r
      omega

/-- Distinct valid ports lead to distinct nodes. -/
theorem nb_inj (v : Node d k r) (p q : ℕ) (hp : p < deg v) (hq : q < deg v)
    (h : nb g v p = nb g v q) : p = q := by
  rcases v with ⟨⟨i, s⟩, x⟩ | _ | j
  · by_cases h1 : p < d <;> by_cases h2 : q < d
    · rw [nb_part g _ _ _ _ h1, nb_part g _ _ _ _ h2] at h
      exact congrArg Fin.val (kn_inj x (congrArg Prod.snd (Sum.inl.inj h)))
    · rw [nb_part g _ _ _ _ h1, nb_part_hub g _ _ _ _ h2] at h
      exact absurd h Sum.inl_ne_inr
    · rw [nb_part_hub g _ _ _ _ h1, nb_part g _ _ _ _ h2] at h
      exact absurd h Sum.inr_ne_inl
    · exact (extra_port hp h1).2.2.trans (extra_port hq h2).2.2.symm
  · have hp : p < k + r := hp
    have hq : q < k + r := hq
    by_cases h1 : p < k <;> by_cases h2 : q < k
    · rw [nb_hub g _ h1, nb_hub g _ h2] at h
      exact congrArg (fun z => z.1.1.val) (Sum.inl.inj h)
    · rw [nb_hub g _ h1, nb_hub_leaf g _ h2 (by omega)] at h
      exact absurd h Sum.inl_ne_inr
    · rw [nb_hub_leaf g _ h1 (by omega), nb_hub g _ h2] at h
      exact absurd h Sum.inr_ne_inl
    · rw [nb_hub_leaf g _ h1 (by omega), nb_hub_leaf g _ h2 (by omega)] at h
      have := congrArg Fin.val (Option.some.inj (Sum.inr.inj h))
      simp only at this
      omega
  · have hp : p < 1 := hp
    have hq : q < 1 := hq
    omega

/-- A valid port leads to another node. -/
theorem nb_ne (v : Node d k r) (p : ℕ) (hp : p < deg v) : nb g v p ≠ v := by
  intro h
  rcases v with ⟨⟨i, s⟩, x⟩ | _ | j
  · by_cases h1 : p < d
    · rw [nb_part g _ _ _ _ h1] at h
      exact kn_ne x ⟨p, h1⟩ (congrArg Prod.snd (Sum.inl.inj h))
    · rw [nb_part_hub g _ _ _ _ h1] at h
      exact absurd h Sum.inr_ne_inl
  · have hp : p < k + r := hp
    by_cases h1 : p < k
    · rw [nb_hub g _ h1] at h
      exact absurd h Sum.inl_ne_inr
    · rw [nb_hub_leaf g _ h1 (by omega)] at h
      exact absurd (Sum.inr.inj h) (by simp)
  · exact absurd (Sum.inr.inj (show (Sum.inr none : Node d k r) = Sum.inr (some j) from h))
      (by simp)

variable (hg : ∀ i x y f, g i y x (g i x y f) = f) {N : ℕ} (e : Node d k r ≃ Fin N)

/-- The port-labelled graph on `Fin N`. -/
def pg : PortGraph (Fin N) (d + 1 + k + r) where
  degree := fun u => deg (e.symm u)
  degree_le := fun u => deg_le _
  nbr := fun u p => e (nb g (e.symm u) p.val)
  nbr_inj := fun _ _ _ hp hq hpq h => hpq (Fin.ext (nb_inj g _ _ _ hp hq (e.injective h)))
  rev := fun u p => ⟨rv (e.symm u) p.val, rv_lt _ _⟩
  rev_valid := fun u p hp => by
    rw [Equiv.symm_apply_apply]
    exact (nb_rv g hg _ _ hp).2
  rev_spec := fun u p hp => by
    rw [Equiv.symm_apply_apply, (nb_rv g hg _ _ hp).1, Equiv.apply_symm_apply]

/-- The simple graph. -/
def gr : SimpleGraph (Fin N) where
  Adj u w := ∃ p : Fin (d + 1 + k + r), p.val < (pg g hg e).degree u ∧ (pg g hg e).nbr u p = w
  symm := ⟨by
    rintro u w ⟨p, hp, rfl⟩
    exact ⟨_, (pg g hg e).rev_valid u p hp, (pg g hg e).rev_spec u p hp⟩⟩
  loopless := ⟨by
    rintro u ⟨p, hp, h⟩
    refine nb_ne g (e.symm u) p.val hp (e.injective ?_)
    rw [Equiv.apply_symm_apply]
    exact h⟩

/-- A valid port is an edge. -/
theorem gr_link (v : Node d k r) (p : ℕ) (hp : p < deg v) :
    (gr g hg e).Adj (e v) (e (nb g v p)) := by
  refine ⟨⟨p, hp.trans_le (deg_le v)⟩, ?_, ?_⟩
  · show p < deg (e.symm (e v))
    rw [Equiv.symm_apply_apply]; exact hp
  · show e (nb g (e.symm (e v)) p) = _
    rw [Equiv.symm_apply_apply]

/-- The edge over the edge `xy` of the clique, from the sheet `s` of part `i`. -/
theorem gr_link_part (i : Fin k) (s : Option (ZMod 2)) {x y : Fin (d + 1)} (h : x ≠ y) :
    (gr g hg e).Adj (e (.inl ((i, s), x))) (e (.inl ((i, g i x y s), y))) := by
  obtain ⟨p, rfl⟩ := exists_port h
  have := gr_link g hg e (.inl ((i, s), x)) p.val (p.isLt.trans_le (le_deg _))
  rwa [nb_part g i s x p.val p.isLt] at this

/-- **The instance**: agent `i`, with label `i`, starts over the node `0` in the sheet `0` of its
part. -/
noncomputable def inst (hk : 1 ≤ k) : GraphAgentInstance where
  n := N
  D := d + 1 + k + r
  G := pg g hg e
  H := gr g hg e
  hAdj := Classical.decRel _
  compat := fun _ _ => Iff.rfl
  team := k
  hteam := hk
  start := fun i => e (.inl ((i, some 0), 0))
  labels := fun i => i.val
  blackHole := e (.inr none)
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := e (.inr none)

/-- The instance is admitted when the graph is connected. -/
theorem inst_ok (hk : 1 ≤ k) (hc : (gr g hg e).Connected) :
    parts_labelled.instanceOk axes_labelled (inst g hg e hk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · exact Fin.val_injective
  · exact fun i => i.isLt
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · intro i j hij
    exact congrArg (fun z => z.1.1) (Sum.inl.inj (e.injective hij))
  · exact hc
  · intro _; exact hc
  · intro _ u v huv; exact huv.symm
  · exact hk
  · exact inferInstanceAs (Countable (Fin N))

end graph

/-! ## 4. The voltages and the connectivity -/

section volt

variable {d k r : ℕ} (a : Fin k → Sym2 (Fin (d + 1))) (σ : Fin k → Sym2 (Fin (d + 1)) → ZMod 2)

/-- The sheets of part `i`: the two-sheet cover of the signing `σ i` and a third sheet; the copies
of the hidden edge `a i` in sheet `1` and in the third sheet are exchanged crosswise. -/
def volt (i : Fin k) (x y : Fin (d + 1)) : Option (ZMod 2) → Option (ZMod 2)
  | none => if s(x, y) = a i then some 1 else none
  | some s => if s(x, y) = a i ∧ s = 1 then none else some (s + σ i s(x, y))

/-- The voltages are inverse along an edge and its reverse. -/
theorem volt_inv (h0 : ∀ i, σ i (a i) = 0) (i : Fin k) (x y : Fin (d + 1))
    (f : Option (ZMod 2)) : volt a σ i y x (volt a σ i x y f) = f := by
  have hsw : s(y, x) = s(x, y) := Sym2.eq_swap
  have dbl : ∀ z w : ZMod 2, z + w + w = z := by decide
  by_cases ha : s(x, y) = a i
  · rcases f with _ | s
    · simp [volt, hsw, ha]
    · by_cases hs : s = 1
      · simp [volt, hsw, ha, hs]
      · simp [volt, hsw, ha, hs, h0]
  · rcases f with _ | s
    · simp [volt, hsw, ha]
    · simp [volt, hsw, ha, dbl]

/-- **The graph is connected.** -/
theorem gr_conn (hd : 2 ≤ d) (u v : Fin k → Fin (d + 1)) (huv : ∀ i, u i ≠ v i)
    (ha : ∀ i, a i = s(u i, v i)) (hu : ∀ i b, b ∉ off (u i) → σ i b = 0)
    (hone : ∀ i, ∃ b ∈ off (u i), σ i b = 1)
    (hg : ∀ i x y f, volt a σ i y x (volt a σ i x y f) = f) {N : ℕ} (e : Node d k r ≃ Fin N) :
    (gr (volt a σ) hg e).Connected := by
  let R (z w : Node d k r) : Prop := (gr (volt a σ) hg e).Reachable (e z) (e w)
  have rs : ∀ {z w}, R z w → R w z := fun h => h.symm
  have rt : ∀ {z w t}, R z w → R w t → R z t := fun h1 h2 => h1.trans h2
  let P (i : Fin k) (s : Option (ZMod 2)) (x : Fin (d + 1)) : Node d k r := .inl ((i, s), x)
  have link : ∀ i s x y, x ≠ y → R (P i s x) (P i (volt a σ i x y s) y) := fun i s x y h =>
    (gr_link_part (volt a σ) hg e i s h).reachable
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have star : ∀ i x, σ i s(u i, x) = 0 := fun i x =>
    hu i _ (by unfold off; rw [Finset.mem_filter]; rintro ⟨_, h⟩; exact h (Sym2.mem_mk_left _ _))
  have hedge : ∀ i x, x ≠ v i → s(u i, x) ≠ a i := by
    intro i x hx h
    rw [ha] at h
    rcases Sym2.eq_iff.1 h with ⟨_, h3⟩ | ⟨h3, _⟩
    · exact hx h3
    · exact huv i h3
  -- sheet `0`
  have hA : ∀ i x, R (P i (some 0) (u i)) (P i (some 0) x) := by
    intro i x
    by_cases hx : u i = x
    · rw [← hx]
    · have := link i (some 0) _ _ hx
      simpa [volt, star] using this
  -- sheet `1`, without `v`
  have hB : ∀ i x, x ≠ v i → R (P i (some 1) (u i)) (P i (some 1) x) := by
    intro i x hxv
    by_cases hx : u i = x
    · rw [← hx]
    · have := link i (some 1) _ _ hx
      simpa [volt, star, hedge i x hxv] using this
  -- the third sheet, without `v`
  have hN : ∀ i x, x ≠ v i → R (P i none (u i)) (P i none x) := by
    intro i x hxv
    by_cases hx : u i = x
    · rw [← hx]
    · have := link i none _ _ hx
      simpa [volt, hedge i x hxv] using this
  have hNv : ∀ i, R (P i none (u i)) (P i none (v i)) := by
    intro i
    obtain ⟨w, hw⟩ : ∃ w : Fin (d + 1), w ∉ ({u i, v i} : Finset (Fin (d + 1))) := by
      by_contra hcon
      push Not at hcon
      have := Finset.card_le_card (fun x (_ : x ∈ (Finset.univ : Finset (Fin (d + 1)))) => hcon x)
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_le_two (a := u i) (b := v i)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hne : s(w, v i) ≠ a i := by
      intro h
      rw [ha] at h
      rcases Sym2.eq_iff.1 h with ⟨h3, _⟩ | ⟨h3, _⟩
      · exact hw.1 h3
      · exact hw.2 h3
    have := link i none _ _ hw.2
    simp only [volt, ite_eq_right hne] at this
    exact rt (hN i w hw.2) this
  -- the crossed edges
  have hX1 : ∀ i, R (P i none (u i)) (P i (some 1) (v i)) := by
    intro i
    have := link i none _ _ (huv i)
    simpa only [volt, ite_eq_left (ha i).symm] using this
  have hX2 : ∀ i, R (P i none (v i)) (P i (some 1) (u i)) := by
    intro i
    have := link i none _ _ (huv i).symm
    simpa only [volt, ite_eq_left (Sym2.eq_swap.trans (ha i).symm)] using this
  have hB1 : ∀ i x, R (P i none (u i)) (P i (some 1) x) := by
    intro i x
    by_cases hx : x = v i
    · rw [hx]; exact hX1 i
    · exact rt (rt (hNv i) (hX2 i)) (hB i x hx)
  -- sheets `0` and `1`
  have hC : ∀ i, R (P i none (u i)) (P i (some 0) (u i)) := by
    intro i
    obtain ⟨b, hb, hb1⟩ := hone i
    induction b with
    | _ b c =>
      have hbc : b ≠ c := by
        have := (Finset.mem_filter.1 hb).1
        simpa using this
      have := link i (some 0) b c hbc
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp only [volt, h01, and_false, ite_false, hb1, zero_add] at this
      exact rs (rt (rt (hA i b) this) (rs (hB1 i c)))
  have hall : ∀ i s x, R (P i none (u i)) (P i s x) := by
    intro i s x
    rcases s with _ | s
    · by_cases hx : x = v i
      · rw [hx]; exact hNv i
      · exact hN i x hx
    · rcases two s with rfl | rfl
      · exact rt (hC i) (hA i x)
      · exact hB1 i x
  have hroot : ∀ z, R (.inr none) z := by
    rintro (⟨⟨i, s⟩, x⟩ | _ | j)
    · have h1 : R (.inr none) (P i none 0) := by
        have := (gr_link (volt a σ) hg e (.inr none) i.val (by
          show i.val < k + r
          have := i.isLt
          omega)).reachable
        rwa [nb_hub (volt a σ) i.val i.isLt] at this
      exact rt (rt h1 (rs (hall i none 0))) (hall i s x)
    · exact SimpleGraph.Reachable.refl _
    · exact rs (gr_link (volt a σ) hg e (.inr (some j)) 0 Nat.one_pos).reachable
  have : Nonempty (Fin N) := ⟨e (.inr none)⟩
  refine ⟨fun z w => ?_⟩
  have h1 := hroot (e.symm z)
  have h2 := hroot (e.symm w)
  simp only [R, Equiv.apply_symm_apply] at h1 h2
  exact h1.symm.trans h2

end volt

/-! ## 5. The solo sequence of a label ([Pattanayak2026Rendezvous] Lemma 2.2) -/

section solo

variable (d D : ℕ) (p : GraphAgentProgram)

/-- What a lone agent sees at every node of the sheets `0` and `1`. -/
def soloView (l : p.Mem D) : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ where
  entry := l.mem.entry
  degree := d
  arrival := fun q => if h : q.val < d ∧ d - 1 - q.val < D then ⟨d - 1 - q.val, h.2⟩ else q
  own := l
  others := fun _ => none
  board := 0
  extra := 1

/-- The move of an action in the clique. -/
def mvX (x : Fin (d + 1)) : AgentAct (Fin D) → Fin (d + 1)
  | .stay => x
  | .leave q => if h : q.val < d then kn x ⟨q.val, h⟩ else x
  | .terminate => x

/-- The solo run of the label `ℓ`: state, light and node of the clique. -/
noncomputable def solo (ℓ : ℕ) : ℕ → Fin p.states × p.Mem D × Fin (d + 1)
  | 0 => (p.init, ⟨(p.initLight D).mem, some ℓ, (p.initLight D).reg⟩, 0)
  | t + 1 =>
    let o := p.computeFixed D (solo ℓ t).1 (soloView d D p (solo ℓ t).2.1)
    (o.1, o.2.1, mvX d D (solo ℓ t).2.2 o.2.2)

/-- The node of the clique after `t` rounds of the solo run. -/
noncomputable def X (ℓ t : ℕ) : Fin (d + 1) := (solo d D p ℓ t).2.2

end solo

/-! ## 6. The synchronous run -/

section sync

variable {d k r : ℕ} (a : Fin k → Sym2 (Fin (d + 1))) (σ : Fin k → Sym2 (Fin (d + 1)) → ZMod 2)
  (hg : ∀ i x y f, volt a σ i y x (volt a σ i x y f) = f) {N : ℕ} (e : Node d k r ≃ Fin N)
  (hk : 1 ≤ k) (p : GraphAgentProgram) (h : p.agents = (inst (volt a σ) hg e hk).team)

/-- The environment: empty whiteboards. -/
def env0 : (graphAgentSystem (inst (volt a σ) hg e hk) p).Adv := ⟨fun _ => 0, ()⟩

/-- The fully synchronous run. -/
noncomputable def syncConf :
    ℕ → Common.Configuration (graphAgentSystem (inst (volt a σ) hg e hk) p) p.stateType
  | 0 => parts_labelled.initialConf (inst (volt a σ) hg e hk) p h
  | t + 1 => Common.step (graphAgentSystem (inst (volt a σ) hg e hk) p)
      (p.toAlgorithm (inst (volt a σ) hg e hk)) Set.univ (env0 a σ hg e hk p) (syncConf t)

/-- The degree in the sheets `0` and `1`. -/
theorem deg_at (i : Fin k) (s : ZMod 2) (x : Fin (d + 1)) {u : Fin N}
    (hu : u = e (.inl ((i, some s), x))) : (pg (volt a σ) hg e).degree u = d := by
  subst hu
  show deg (e.symm (e _)) = d
  rw [Equiv.symm_apply_apply]
  exact ite_eq_right (fun hh => absurd hh.1 (by simp))

/-- The reverse ports in the sheets `0` and `1`. -/
theorem arrival_at (i : Fin k) (s : ZMod 2) (x : Fin (d + 1)) {u : Fin N}
    (hu : u = e (.inl ((i, some s), x))) :
    (fun q : Fin (d + 1 + k + r) => if q.val < (pg (volt a σ) hg e).degree u then
      (pg (volt a σ) hg e).rev u q else q) =
    fun q => if h : q.val < d ∧ d - 1 - q.val < d + 1 + k + r then ⟨d - 1 - q.val, h.2⟩ else q := by
  funext q
  rw [deg_at a σ hg e i s x hu]
  by_cases hq : q.val < d
  · rw [ite_eq_left hq, dite_eq_left ⟨hq, by omega⟩]
    apply Fin.ext
    show rv (e.symm u) q.val = d - 1 - q.val
    rw [hu, Equiv.symm_apply_apply]
    exact ite_eq_left hq
  · rw [ite_eq_right hq, dite_eq_right (fun hh => hq hh.1)]

/-- An agent that is alone in the sheets `0` and `1` has the solo view. -/
theorem look_alone (c : Fin p.agents → Fin N × p.Mem (d + 1 + k + r)) (j : Fin p.agents)
    (i : Fin k) (s : ZMod 2) (x : Fin (d + 1)) (hu : (c j).1 = e (.inl ((i, some s), x)))
    (hapart : ∀ j', j' ≠ j → (c j').1 ≠ (c j).1) :
    (graphAgentSystem (inst (volt a σ) hg e hk) p).look (env0 a σ hg e hk p) c j =
      soloView d (d + 1 + k + r) p (c j).2 := by
  show AgentSnap.mk _ _ _ _ _ _ _ _ = soloView d (d + 1 + k + r) p (c j).2
  unfold soloView
  congr 1
  · exact deg_at a σ hg e i s x hu
  · exact arrival_at a σ hg e i s x hu
  · funext j'
    split_ifs with h1 h2
    · rfl
    · exact absurd h2 (hapart j' h1)
    · rfl
  · dsimp only
    rw [Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => Classical.byContradiction fun hne => hapart j' hne hj, fun hj => hj ▸ rfl⟩

/-- One move from the sheet `s`, when the agent does not traverse the hidden edge in sheet `1`. -/
theorem move_part (hloop : ∀ i x, σ i s(x, x) = 0)
    (c : Fin p.agents → Fin N × p.Mem (d + 1 + k + r)) (j : Fin p.agents)
    (act : AgentAct (Fin (d + 1 + k + r))) (i : Fin k) (s : ZMod 2) (x : Fin (d + 1))
    (hu : (c j).1 = e (.inl ((i, some s), x)))
    (hs : s(x, mvX d (d + 1 + k + r) x act) = a i → s = 0) :
    ((graphAgentSystem (inst (volt a σ) hg e hk) p).move (env0 a σ hg e hk p) c j act : Fin N) =
      e (.inl ((i, some (s + σ i s(x, mvX d (d + 1 + k + r) x act))),
        mvX d (d + 1 + k + r) x act)) := by
  cases act with
  | stay => show (c j).1 = _; simp [mvX, hu, hloop]
  | terminate => show (c j).1 = _; simp [mvX, hu, hloop]
  | leave q =>
    show (if q.val < (pg (volt a σ) hg e).degree (c j).1 then
      (pg (volt a σ) hg e).nbr (c j).1 q else (c j).1) = _
    rw [deg_at a σ hg e i s x hu]
    by_cases hq : q.val < d
    · have hm : mvX d (d + 1 + k + r) x (.leave q) = kn x ⟨q.val, hq⟩ := dite_eq_left hq
      rw [hm] at hs ⊢
      rw [ite_eq_left hq]
      show e (nb (volt a σ) (e.symm (c j).1) q.val) = _
      rw [hu, Equiv.symm_apply_apply, nb_part _ _ _ _ _ hq]
      have hv : volt a σ i x (kn x ⟨q.val, hq⟩) (some s) =
          some (s + σ i s(x, kn x ⟨q.val, hq⟩)) :=
        ite_eq_right (fun hh => absurd ((hs hh.1).symm.trans hh.2) (by decide))
      rw [hv]
    · have hm : mvX d (d + 1 + k + r) x (.leave q) = x := dite_eq_right hq
      rw [hm, ite_eq_right hq, hu, hloop, add_zero]

/-- **For `T` rounds every agent runs its solo run, in the sheets `0` and `1` of its own part.** -/
theorem sync_solo (hloop : ∀ i x, σ i s(x, x) = 0) (T : ℕ)
    (hz : ∀ i : Fin k, ∀ t < T, tr (X d (d + 1 + k + r) p i.val) t = a i →
      ∑ m ∈ Finset.range t, σ i (tr (X d (d + 1 + k + r) p i.val) m) = 0)
    (t : ℕ) (ht : t ≤ T) (j : Fin p.agents) :
    ((syncConf a σ hg e hk p h t j).1.1 : Fin N) =
        e (.inl ((Fin.cast h j, some (∑ m ∈ Finset.range t,
          σ (Fin.cast h j) (tr (X d (d + 1 + k + r) p j.val) m))),
          X d (d + 1 + k + r) p j.val t)) ∧
      ((syncConf a σ hg e hk p h t j).1.2 : p.Mem (d + 1 + k + r)) =
        (solo d (d + 1 + k + r) p j.val t).2.1 ∧
      (syncConf a σ hg e hk p h t j).2 = (solo d (d + 1 + k + r) p j.val t).1 := by
  induction t generalizing j with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    have ih := ih (by omega)
    have hih := ih j
    set c := syncConf a σ hg e hk p h t with hc
    have hapart : ∀ j', j' ≠ j → (c j').1.1 ≠ (c j).1.1 := by
      intro j' hj' he
      have h1 := e.injective (((ih j').1.symm.trans he).trans hih.1)
      exact hj' (Fin.cast_injective h (congrArg (fun z => z.1.1) (Sum.inl.inj h1)))
    have hcomp : (p.toAlgorithm (inst (volt a σ) hg e hk)).compute (c j).2
        ((graphAgentSystem (inst (volt a σ) hg e hk) p).look (env0 a σ hg e hk p)
          (fun j => (c j).1) j) =
        p.computeFixed (d + 1 + k + r) (solo d (d + 1 + k + r) p j.val t).1
          (soloView d (d + 1 + k + r) p (solo d (d + 1 + k + r) p j.val t).2.1) := by
      rw [look_alone a σ hg e hk p (fun j => (c j).1) j _ _ _ hih.1 hapart, hih.2.1, hih.2.2]
      rfl
    have hpos := Common.step_active_position (graphAgentSystem (inst (volt a σ) hg e hk) p)
      (p.toAlgorithm (inst (volt a σ) hg e hk)) Set.univ (env0 a σ hg e hk p) c (Set.mem_univ j)
    have hlight := Common.step_active_light (graphAgentSystem (inst (volt a σ) hg e hk) p)
      (p.toAlgorithm (inst (volt a σ) hg e hk)) Set.univ (env0 a σ hg e hk p) c (Set.mem_univ j)
    have hst := Common.step_active (graphAgentSystem (inst (volt a σ) hg e hk) p)
      (p.toAlgorithm (inst (volt a σ) hg e hk)) Set.univ (env0 a σ hg e hk p) c (Set.mem_univ j)
    refine ⟨?_, ?_, ?_⟩
    · show ((Common.step _ _ Set.univ (env0 a σ hg e hk p) c j).1.1 : Fin N) = _
      refine hpos.trans ?_
      rw [hcomp, Finset.sum_range_succ]
      exact move_part a σ hg e hk p hloop (fun j => (c j).1) j _ _ _ _ hih.1
        (hz (Fin.cast h j) t (by omega))
    · show (Common.step _ _ Set.univ (env0 a σ hg e hk p) c j).1.2 = _
      rw [hlight]
      exact congrArg (fun o => o.2.1) hcomp
    · show (Common.step _ _ Set.univ (env0 a σ hg e hk p) c j).2 = _
      rw [hst]
      exact congrArg (fun o => o.1) hcomp

/-- **The time on the graph**: with at least two agents, the time exceeds `T` or is unbounded. -/
theorem time_gt (hk2 : 2 ≤ k) (alg : model_labelled.Algo) (hloop : ∀ i x, σ i s(x, x) = 0) (T : ℕ)
    (hz : ∀ i : Fin k, ∀ t < T,
      tr (X d (d + 1 + k + r) (alg.1.runProgram k) i.val) t = a i →
      ∑ m ∈ Finset.range t, σ i (tr (X d (d + 1 + k + r) (alg.1.runProgram k) i.val) m) = 0) :
    ¬ model_labelled.timeBounded alg (inst (volt a σ) hg e hk) ∨
      T < model_labelled.time alg (inst (volt a σ) hg e hk) := by
  set w := inst (volt a σ) hg e hk with hw
  by_cases hb : model_labelled.timeBounded alg w
  · right
    obtain ⟨hteam, hex⟩ : ∃ h : (alg.1.runAlgorithm k).program.agents = w.team, ∃ t,
        parts_labelled.TimeBound axes_labelled (alg.1.runAlgorithm k) w h t := hb
    have hspec : parts_labelled.TimeBound axes_labelled (alg.1.runAlgorithm k) w hteam
        (leastTime (parts_labelled.TimeBound axes_labelled (alg.1.runAlgorithm k) w)) := by
      classical
      unfold leastTime
      rw [dite_eq_left hteam, dite_eq_left hex]
      exact Nat.find_spec hex
    show T < leastTime (parts_labelled.TimeBound axes_labelled (alg.1.runAlgorithm k) w)
    let E : GraphAgentExecution (alg.1.runAlgorithm k) w :=
      { conf := syncConf a σ hg e hk (alg.1.runProgram k) hteam
        sched := fun _ => Set.univ
        adv := fun _ => env0 a σ hg e hk (alg.1.runProgram k) }
    have hfs : IsFSync E.sched := fun _ => rfl
    obtain ⟨t, ht, hmeet⟩ := hspec E hfs rfl
      ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun hs => absurd hs (by decide),
        fun hf => absurd hf (by decide)⟩
    rw [execDelay_of_FSync E hfs, zero_add] at ht
    obtain ⟨v, hv⟩ : Survey.GatheringGraphs.GatheredIn
      (goodTeamOf (p := (alg.1.runAlgorithm k).program) (w := w)) (agentPosition E t) := hmeet
    by_contra hlt
    have hag : (alg.1.runProgram k).agents = k := hteam
    have hS := sync_solo a σ hg e hk (alg.1.runProgram k) hteam hloop T hz t (by omega)
    let j0 : Fin (alg.1.runProgram k).agents := ⟨0, by omega⟩
    let j1 : Fin (alg.1.runProgram k).agents := ⟨1, by omega⟩
    have h0 := hv j0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (by show 0 < k; omega)⟩)
    have h1 := hv j1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (by show 1 < k; omega)⟩)
    have h2 := e.injective ((hS j0).1.symm.trans ((h0.trans h1.symm).trans (hS j1).1))
    have h3 := congrArg (fun z => z.1.1.val) (Sum.inl.inj h2)
    exact absurd h3 (show ¬ (0 = 1) by omega)
  · left; exact hb

end sync

/-! ## 7. The row -/

/-- **[Pattanayak2026Rendezvous] Corollary 3.8, for every program**: for every team `k ≥ 2`, every
`q ≥ 3`, every `r` and every `T < |E| (|E| - (q - 1))`, `|E| = q (q - 1) / 2`, there is an admitted
instance with `k` agents and `3 k q + 1 + r` nodes on which the time is unbounded or more than
`T` rounds. The program need not be a solver. -/
theorem exists_hard_instance (alg : model_labelled.Algo) {k q : ℕ} (hk : 2 ≤ k) (hq : 3 ≤ q)
    (r T : ℕ) (hT : T < (edges q).card * ((edges q).card - (q - 1))) :
    ∃ w, model_labelled.size w = 3 * k * q + 1 + r ∧ model_labelled.team w = k ∧
      model_labelled.admits alg w ∧
      (¬ model_labelled.timeBounded alg w ∨ T < model_labelled.time alg w) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  have key : ∀ i : Fin k, ∃ (u v : Fin (d + 1)) (τ : Sym2 (Fin (d + 1)) → ZMod 2), u ≠ v ∧
      (∀ b, b ∉ off u → τ b = 0) ∧ (∃ b ∈ off u, τ b = 1) ∧
      ∀ t < T, tr (X d (d + 1 + k + r) (alg.1.runProgram k) i.val) t = s(u, v) →
        ∑ m ∈ Finset.range t, τ (tr (X d (d + 1 + k + r) (alg.1.runProgram k) i.val) m) = 0 := by
    intro i
    obtain ⟨a, ha, hx⟩ :=
      exists_light_edge (X d (d + 1 + k + r) (alg.1.runProgram k) i.val) T _ hT
    induction a with
    | _ u v =>
      have huv : u ≠ v := by simpa using ha
      have hoff := card_off u
      obtain ⟨τ, s1, s2, s3⟩ := exists_signing _ T u _ (lt_of_lt_of_eq hx (by omega))
      exact ⟨u, v, τ, huv, s1, s2, s3⟩
  choose u v σ huv h1 h2 h3 using key
  let a : Fin k → Sym2 (Fin (d + 1)) := fun i => s(u i, v i)
  have h0 : ∀ i, σ i (a i) = 0 := fun i => h1 i _ (fun h =>
    (Finset.mem_filter.1 h).2 (Sym2.mem_mk_left _ _))
  have hloop : ∀ i x, σ i s(x, x) = 0 := fun i x => h1 i _ (fun h => by
    have := (Finset.mem_filter.1 h).1
    simp at this)
  have hg := volt_inv a σ h0
  let e : Node d k r ≃ Fin (3 * k * (d + 1) + 1 + r) := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      ZMod.card]
    ring)
  have hk1 : 1 ≤ k := by omega
  have hc := gr_conn a σ (by omega) u v huv (fun _ => rfl) h1 h2 hg e
  exact ⟨inst (volt a σ) hg e hk1, rfl, rfl,
    ⟨(max_eq_right hk1).symm, inst_ok (volt a σ) hg e hk1 hc⟩,
    time_gt a σ hg e hk1 hk alg hloop T h3⟩

/-- `q^4 ≤ 27 |E| (|E| - (q - 1))` for `q ≥ 3`. -/
theorem quartic_le {q : ℕ} (hq : 3 ≤ q) :
    q ^ 4 ≤ 27 * ((edges q).card * ((edges q).card - (q - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  have hs := card_edges (m + 3)
  obtain ⟨β, hβ⟩ : ∃ β, β = (edges (m + 3)).card - (m + 3 - 1) := ⟨_, rfl⟩
  rw [← hβ]
  rw [show m + 3 - 1 = m + 2 by omega] at hs hβ
  have hge : m + 2 ≤ (edges (m + 3)).card := by nlinarith
  have hβ2 : 2 * β = (m + 2) * (m + 1) := by
    have h1 : 2 * β + 2 * (m + 2) = (m + 3) * (m + 2) := by omega
    nlinarith
  have h4 : 4 * ((edges (m + 3)).card * β) = ((m + 3) * (m + 2)) * ((m + 2) * (m + 1)) := by
    rw [← hs, ← hβ2]; ring
  have : 4 * (m + 3) ^ 4 ≤ 27 * (4 * ((edges (m + 3)).card * β)) := by
    rw [h4]; ring_nf; omega
  omega

/-- **[Pattanayak2026Rendezvous] Corollary 3.8**: the `Ω(n⁴ / k⁴)` row at `model_labelled`, for
every size and every team of at least two agents, with the constant `6912`. -/
theorem obligation_lb_Pattanayak2026Rendezvous_labelled_0 :
    Claims.gathering_graphs.obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model := by
  intro alg _
  refine ⟨6912, by norm_num, 2, fun n k hk hex => ?_⟩
  have hk4 : 0 < k ^ 4 := by positivity
  by_cases hn : n ≤ 9 * k
  · obtain ⟨w, hs, ht, hadm, -⟩ := hex
    refine ⟨w, hs, ht, hadm, trivial, Or.inr ?_⟩
    show model_labelled.size w ^ 4 / model_labelled.team w ^ 4 ≤ _
    rw [hs, ht]
    have : n ^ 4 / k ^ 4 ≤ 6561 := Nat.div_le_of_le_mul (by
      calc n ^ 4 ≤ (9 * k) ^ 4 := Nat.pow_le_pow_left hn 4
        _ = k ^ 4 * 6561 := by ring)
    omega
  · have h3k : 0 < 3 * k := by omega
    obtain ⟨q, hq⟩ : ∃ q, q = (n - 1) / (3 * k) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (n - 1) % (3 * k) := ⟨_, rfl⟩
    have hdiv : 3 * k * q + r = n - 1 := by rw [hq, hr]; exact Nat.div_add_mod _ _
    have hrlt : r < 3 * k := by rw [hr]; exact Nat.mod_lt _ h3k
    have hq3 : 3 ≤ q := by
      rw [hq, Nat.le_div_iff_mul_le h3k]; omega
    have hquart := quartic_le hq3
    have hpos : 0 < q ^ 4 := by positivity
    obtain ⟨w, hs, ht, hadm, htime⟩ := exists_hard_instance alg hk hq3 r
      ((edges q).card * ((edges q).card - (q - 1)) - 1) (by omega)
    have hs : model_labelled.size w = n := by rw [hs]; omega
    refine ⟨w, hs, ht, hadm, trivial, htime.imp_right fun htime => ?_⟩
    show model_labelled.size w ^ 4 / model_labelled.team w ^ 4 ≤ _
    rw [hs, ht]
    have hn4 : n ≤ 4 * k * q := by nlinarith
    have : n ^ 4 / k ^ 4 ≤ 256 * q ^ 4 := Nat.div_le_of_le_mul (by
      calc n ^ 4 ≤ (4 * k * q) ^ 4 := Nat.pow_le_pow_left hn4 4
        _ = k ^ 4 * (256 * q ^ 4) := by ring)
    omega

end MobilityMatters.Survey.GatheringGraphs.RowsLabelled
