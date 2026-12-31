module

public import MobilityMatters.Survey.Exploration.TreeLog.Auto
public import MobilityMatters.Survey.Exploration.TreeLog.Displace

@[expose] public section

/-!
# A nontrivial observation period of a tree's tour is half the tour

`per_cases`: if shifting the tour by `0 < h < L` keeps every observation, then `2h = L` and the
shift reverses the dart of some step.  The shift `ψ` on darts commutes with `next` and `revD` and
keeps ports and degrees; the node map `f` it induces is port-preserving, has no fixed node (a fixed
node would fix a dart), hence (`displacement`) swaps the ends of an edge.
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Survey.Exploration.TreePolylog

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- The dart after turning to the next port of the same node. -/
def rot (d : Dart G) : Dart G := next G (revD d)

/-- Rotating a dart `d` by `rot` — going across `d` and back out the next port — stays at the same node `d.1.1`. No hypothesis is needed beyond `d` being a dart of `G`. -/
theorem rot_node (d : Dart G) : (rot d).1.1 = d.1.1 := by
  show G.nbr (G.nbr d.1.1 d.1.2) (G.rev d.1.1 d.1.2) = d.1.1
  exact G.rev_spec _ _ d.2

/-- Rotating a dart `d` by `rot` advances its port from `d.1.2.val` to `(d.1.2.val + 1) % G.degree d.1.1`, keeping the node `d.1.1` fixed as in `rot_node`. -/
theorem rot_port (d : Dart G) : (rot d).1.2.val = (d.1.2.val + 1) % G.degree d.1.1 := by
  show ((G.rev (G.nbr d.1.1 d.1.2) (G.rev d.1.1 d.1.2)).val + 1) %
    G.degree (G.nbr (G.nbr d.1.1 d.1.2) (G.rev d.1.1 d.1.2)) = _
  rw [ChooseNextTree.rev_rev G d.2, G.rev_spec _ _ d.2]

/-- Iterating `rot` `m` times on a dart `d` keeps the node `d.1.1` and advances the port to `(d.1.2.val + m) % G.degree d.1.1`. -/
theorem rot_iter (d : Dart G) (m : ℕ) :
    (rot^[m] d).1.1 = d.1.1 ∧ (rot^[m] d).1.2.val = (d.1.2.val + m) % G.degree d.1.1 := by
  induction m with
  | zero => exact ⟨rfl, (Nat.mod_eq_of_lt d.2).symm⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', rot_node, rot_port, ih.1, ih.2, Nat.mod_add_mod]
    exact ⟨rfl, by ring_nf⟩

section shift

variable [Fintype V] [DecidableEq V] (s : V) (h0 : 0 < G.degree s)
  {H : SimpleGraph V} (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
  (h : ℕ)

/-- The shift of darts by `h` along the tour. -/
noncomputable def ψ (d : Dart G) : Dart G := wk G (dart0 s h0) (idx s h0 d + h)

include ht compat in
theorem ψ_wk (i : ℕ) : ψ s h0 h (wk G (dart0 s h0) i) = wk G (dart0 s h0) (i + h) := by
  unfold ψ
  have hL := tourLen_pos s h0
  rw [idx_eq s h0 ht compat (i := i % tourLen s h0) (Nat.mod_lt _ hL) (wk_mod s h0 i),
    ← wk_mod s h0 (i % tourLen s h0 + h), Nat.mod_add_mod, wk_mod]

include ht compat in
/-- Every dart `d` occurs in the tour from `dart0 s h0`: it is `wk G (dart0 s h0) (idx s h0 d)`. Uses the tree hypothesis `ht` and the compatibility `compat` between `H` and `G`. -/
theorem every_dart (d : Dart G) : d = wk G (dart0 s h0) (idx s h0 d) :=
  (idx_spec s h0 ht compat d).2.symm

include ht compat in
theorem ψ_next (d : Dart G) : ψ s h0 h (next G d) = next G (ψ s h0 h d) := by
  rw [every_dart s h0 ht compat d, ← wk_succ, ψ_wk s h0 ht compat, ψ_wk s h0 ht compat, ← wk_succ,
    show idx s h0 d + 1 + h = idx s h0 d + h + 1 by omega]

variable {h}

include ht compat in
theorem ψ_obs (hP : Per s h0 h) (d : Dart G) : obs (ψ s h0 h d) = obs d := by
  rw [every_dart s h0 ht compat d, ψ_wk s h0 ht compat]; exact (hP _).symm

include ht compat in
theorem ψ_rev (hP : Per s h0 h) (d : Dart G) : ψ s h0 h (revD d) = revD (ψ s h0 h d) := by
  rw [every_dart s h0 ht compat d, ψ_wk s h0 ht compat]
  have hi := (idx_spec s h0 ht compat d).1
  have h1 := wk_μT s h0 ht compat (idx s h0 d + 1)
  rw [Nat.add_sub_cancel] at h1
  rw [← h1, ψ_wk s h0 ht compat]
  have h2 := rev_shift s h0 ht compat hP (idx s h0 d + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h2
  exact h2.symm

include ht compat in
theorem ψ_rot (hP : Per s h0 h) (d : Dart G) : ψ s h0 h (rot d) = rot (ψ s h0 h d) := by
  unfold rot; rw [ψ_next s h0 ht compat, ψ_rev s h0 ht compat hP]

include s h0 ht compat in
/-- Every node `v` has positive degree in `G`. Uses `h0` at the root `s` and, for other nodes, a path in the tree `H` together with `compat` to obtain a port at a neighbour of `v`. -/
theorem deg_pos_all (v : V) : 0 < G.degree v := by
  by_cases hv : v = s
  · rw [hv]; exact h0
  obtain ⟨p⟩ := ht.connected.preconnected v s
  cases p with
  | nil => exact absurd rfl hv
  | cons hadj _ =>
    obtain ⟨q, hq, -⟩ := (compat _ _).1 hadj
    exact lt_of_le_of_lt (Nat.zero_le _) hq

/-- The dart of port `0` at a node. -/
def dv (v : V) (hv : 0 < G.degree v) : Dart G := ⟨(v, ⟨0, lt_of_lt_of_le hv (G.degree_le v)⟩), hv⟩

/-- The node map of the shift. -/
noncomputable def fN (v : V) : V := by
  classical
  exact if hv : 0 < G.degree v then (ψ s h0 h (dv v hv)).1.1 else v

include ht compat in
theorem ψ_dart (hP : Per s h0 h) (d : Dart G) :
    (ψ s h0 h d).1.1 = fN s h0 (h := h) d.1.1 ∧ (ψ s h0 h d).1.2 = d.1.2 := by
  have hv : 0 < G.degree d.1.1 := lt_of_le_of_lt (Nat.zero_le _) d.2
  -- `d` is a rotation of the port-`0` dart of its node
  have hrot : rot^[d.1.2.val] (dv d.1.1 hv) = d := by
    have := rot_iter (dv d.1.1 hv) d.1.2.val
    apply Subtype.ext
    refine Prod.ext this.1 (Fin.ext ?_)
    rw [this.2]; show (0 + d.1.2.val) % G.degree d.1.1 = d.1.2.val
    rw [zero_add, Nat.mod_eq_of_lt d.2]
  have hcomm : ∀ m (x : Dart G), ψ s h0 h (rot^[m] x) = rot^[m] (ψ s h0 h x) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ψ_rot s h0 ht compat hP, ih]
  refine ⟨?_, Fin.ext (congrArg Prod.snd (ψ_obs s h0 ht compat hP d))⟩
  unfold fN
  rw [dif_pos hv]
  conv_lhs => rw [← hrot]
  rw [hcomm, (rot_iter _ _).1]

include ht compat in
/-- Under the period hypothesis `hP : Per s h0 h`, the node map `fN` commutes with moving along a port: for `p : Fin D` with `p.val < G.degree v`, `fN s h0 (h := h) (G.nbr v p) = G.nbr (fN s h0 (h := h) v) p`. Uses `ht` and `compat`. -/
theorem fN_nbr (hP : Per s h0 h) (v : V) (p : Fin D) (hp : p.val < G.degree v) :
    fN s h0 (h := h) (G.nbr v p) = G.nbr (fN s h0 (h := h) v) p := by
  set d : Dart G := ⟨(v, p), hp⟩
  have h1 := (ψ_dart s h0 ht compat hP (revD d)).1
  rw [ψ_rev s h0 ht compat hP] at h1
  have h2 := ψ_dart s h0 ht compat hP d
  change G.nbr (ψ s h0 h d).1.1 (ψ s h0 h d).1.2 = fN s h0 (h := h) (G.nbr v p) at h1
  rw [h2.1, h2.2] at h1
  exact h1.symm

include ht compat in
/-- Under the period hypothesis `hP : Per s h0 h`, the reverse port at `v` is unchanged after applying `fN`: for `p : Fin D` with `p.val < G.degree v`, `G.rev (fN s h0 (h := h) v) p = G.rev v p`. Uses `ht` and `compat`. -/
theorem fN_rev (hP : Per s h0 h) (v : V) (p : Fin D) (hp : p.val < G.degree v) :
    G.rev (fN s h0 (h := h) v) p = G.rev v p := by
  set d : Dart G := ⟨(v, p), hp⟩
  have h1 := (ψ_dart s h0 ht compat hP (revD d)).2
  rw [ψ_rev s h0 ht compat hP] at h1
  have h2 := ψ_dart s h0 ht compat hP d
  have : (revD (ψ s h0 h d)).1.2 = G.rev (ψ s h0 h d).1.1 (ψ s h0 h d).1.2 := rfl
  rw [this, h2.1, h2.2] at h1
  exact h1

include ht compat in
/-- Under the period hypothesis `hP : Per s h0 h`, the node map `fN` preserves degree: `G.degree (fN s h0 (h := h) v) = G.degree v` for every node `v`. Uses `ht` and `compat`. -/
theorem fN_deg (hP : Per s h0 h) (v : V) : G.degree (fN s h0 (h := h) v) = G.degree v := by
  have hv := deg_pos_all s h0 ht compat v
  have h1 := congrArg Prod.fst (ψ_obs s h0 ht compat hP (dv v hv))
  have h2 := (ψ_dart s h0 ht compat hP (dv v hv)).1
  simp only [obs] at h1
  rw [h2] at h1
  exact h1

/-- For natural numbers with `hi : i < L`, `hh : 0 < h` and `hhL : h < L`, shifting `i` forward by the proper nonzero amount `h` and reducing modulo `L` does not return `i`: `(i + h) % L ≠ i`. -/
theorem mod_back {i h L : ℕ} (hi : i < L) (hh : 0 < h) (hhL : h < L) : (i + h) % L ≠ i := by
  intro he
  by_cases h1 : i + h < L
  · rw [Nat.mod_eq_of_lt h1] at he; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega

include ht compat in
/-- Under the period hypothesis `hP : Per s h0 h` and the proper nonzero shift bounds `hh : 0 < h` and `hhL : h < tourLen s h0`, the node map `fN s h0 (h := h)` has no fixed node: `fN s h0 (h := h) v ≠ v` for every `v`. Uses `ht` and `compat`. -/
theorem fN_no_fixed (hP : Per s h0 h) (hh : 0 < h) (hhL : h < tourLen s h0) (v : V) :
    fN s h0 (h := h) v ≠ v := by
  intro hfix
  have hv := deg_pos_all s h0 ht compat v
  set d := dv v hv
  have hd : ψ s h0 h d = d := by
    have := ψ_dart s h0 ht compat hP d
    apply Subtype.ext
    exact Prod.ext (this.1.trans hfix) this.2
  have hi := (idx_spec s h0 ht compat d).1
  rw [every_dart s h0 ht compat d, ψ_wk s h0 ht compat] at hd
  rw [← wk_mod s h0 (idx s h0 d + h)] at hd
  have := wk_inj s h0 (Nat.mod_lt _ (tourLen_pos s h0)) hi hd
  exact mod_back hi hh hhL this

include ht compat in
/-- **A nontrivial observation period is half the tour, and reverses some step.** -/
theorem per_cases (hP : Per s h0 h) (hh : 0 < h) (hhL : h < tourLen s h0) :
    2 * h = tourLen s h0 ∧
      ∃ j < tourLen s h0, wk G (dart0 s h0) (j + h) = revD (wk G (dart0 s h0) j) := by
  obtain ⟨v, c, hc, hfv, hffv⟩ := displacement ht compat s (fN s h0 (h := h))
    (fN_nbr s h0 ht compat hP) (fN_rev s h0 ht compat hP) (fN_deg s h0 ht compat hP)
    (fN_no_fixed s h0 ht compat hP hh hhL)
  have hv := deg_pos_all s h0 ht compat v
  constructor
  · -- the shift twice fixes the port-`0` dart of `v`
    set x := dv v hv
    have hx : ψ s h0 h (ψ s h0 h x) = x := by
      have a1 := ψ_dart s h0 ht compat hP (ψ s h0 h x)
      have a2 := ψ_dart s h0 ht compat hP x
      apply Subtype.ext
      refine Prod.ext ?_ (a1.2.trans a2.2)
      rw [a1.1, a2.1]; exact hffv
    have hi := (idx_spec s h0 ht compat x).1
    rw [every_dart s h0 ht compat x, ψ_wk s h0 ht compat, ψ_wk s h0 ht compat,
      ← wk_mod s h0 (idx s h0 x + h + h)] at hx
    have := wk_inj s h0 (Nat.mod_lt _ (tourLen_pos s h0)) hi hx
    set L := tourLen s h0
    set i := idx s h0 x
    by_contra hne
    rcases Nat.lt_or_ge (i + h + h) L with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at this; omega
    · rcases Nat.lt_or_ge (i + h + h) (2 * L) with h2 | h2
      · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at this; omega
      · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
  · -- the dart `v → f v` is shifted onto its reverse
    set d : Dart G := ⟨(v, c), hc⟩
    have hcr : c = G.rev v c := by
      by_contra hne
      have h1 : G.nbr (fN s h0 (h := h) v) c = v := by
        rw [← fN_nbr s h0 ht compat hP v c hc, ← hfv]; exact hffv
      have h2 : G.nbr (fN s h0 (h := h) v) (G.rev v c) = v := by
        rw [hfv]; exact G.rev_spec v c hc
      have hc' : c.val < G.degree (fN s h0 (h := h) v) := by
        rw [fN_deg s h0 ht compat hP]; exact hc
      have hr' : (G.rev v c).val < G.degree (fN s h0 (h := h) v) := by
        rw [hfv]; exact G.rev_valid v c hc
      exact G.nbr_inj _ _ _ hc' hr' hne (h1.trans h2.symm)
    have hψd : ψ s h0 h d = revD d := by
      have a := ψ_dart s h0 ht compat hP d
      apply Subtype.ext
      show (ψ s h0 h d).1 = (G.nbr v c, G.rev v c)
      exact Prod.ext (a.1.trans hfv) (a.2.trans hcr)
    refine ⟨idx s h0 d, (idx_spec s h0 ht compat d).1, ?_⟩
    rw [← ψ_wk s h0 ht compat, ← every_dart s h0 ht compat d]
    exact hψd

end shift

end MobilityMatters.Survey.Exploration.TreeLog
