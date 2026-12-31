module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents / dispersed: Lemma 5.2: levels are distances from round 2mP on (subtask of hub task 3008)

Proves `LvLive` (LevelBfsDefs.lean) from the pieces `LvShape`, `LvSound`, `LvSlot`, `LvHop`, `LvDegSum`: along a shortest path `r = v₀, …, v_d` the node `vᵢ` has its final level `i` by slot `deg v₀ + … + deg vᵢ₋₁ ≤ 2m`.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] Lemma 5.2 (Alg. 7): levels are the distances from the leader from round `2m · P` on | `lvLive_of` | PROVED (from the pieces `LvSound`, `LvSlot`, `LvHop`, `LvDegSum`, proved in their own files) |
| an admitted instance: connected graph, injective start, `k = n` | `admitted_parts` | PROVED |

Proof: a level equal to the distance never changes (monotone, and bounded below by the
distance, `LvSound`). Along a shortest path, the agent on `vᵢ` reaches level `i` at a slot
`k₁ ≤ σᵢ = deg v₀ + … + deg vᵢ₋₁` with pointer `0` (the slot after its last change, `LvSlot`);
its pointer then walks the ports one per slot (`LvSlot`), reaches the port towards `vᵢ₊₁` by slot
`σᵢ₊₁ - 1`, and `LvHop` gives `vᵢ₊₁` its level `i + 1`. The path nodes are distinct, so
`σ_d ≤ 2m` (`LvDegSum`). `LvShape` is not needed.
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents


/-- [Chand2025Trees] Lemma 5.2 for Alg. 7. -/
theorem lvLive_of (hS : LvShape) (hD : LvSound) (hT : LvSlot) (hH : LvHop) (hG : LvDegSum) : LvLive := by
  clear hS
  intro w hw info hpost i₀ hlead t i ht
  obtain ⟨hc, hinj, hteam⟩ := admitted_parts hw
  obtain ⟨-, -, hedg, ⟨dg, hdg, hdeg, -, -⟩, ⟨L, hL, -, -⟩⟩ := id hpost
  have hP : ∀ a, lvPer (encInfo (info a)) = 4 * L + 4 := fun a => by
    simp only [lvPer, infoLen_encInfo, hL a]
  have hE : ∀ a, lvEnd (encInfo (info a)) = (4 * L + 4) * (2 * instanceEdges w + 2) :=
    fun a => by simp only [lvEnd, hP a, infoEdges_encInfo, hedg a]
  generalize 4 * L + 4 = P at hP hE
  rw [hP i₀, hedg i₀] at ht
  have hsnd := hD w hw info hpost i₀ hlead
  -- a level equal to the distance stays
  have hset : ∀ a t, (lvSt w info t a).lev = w.H.dist (w.start i₀) (w.start a) + 1 →
      ∀ t', t ≤ t' → (lvSt w info t' a).lev = w.H.dist (w.start i₀) (w.start a) + 1 := by
    intro a t h t' htt
    induction t', htt using Nat.le_induction with
    | base => exact h
    | succ n _ ih =>
      obtain ⟨-, -, -, -, -, hmono⟩ := hsnd n a
      obtain ⟨-, -, -, hlow', -, -⟩ := hsnd (n + 1) a
      have h0 : (lvSt w info n a).lev ≠ 0 := by omega
      obtain ⟨h1, h2⟩ := hmono h0
      have := hlow' h1
      omega
  obtain ⟨p, hpath, hlen⟩ := hc.exists_path_of_dist (w.start i₀) (w.start i)
  have hdj : ∀ j ≤ p.length, w.H.dist (w.start i₀) (p.getVert j) = j := by
    intro j hj
    have h1 : w.H.dist (w.start i₀) (p.getVert j) ≤ j := by
      have := SimpleGraph.dist_le (p.take j)
      rwa [SimpleGraph.Walk.take_length, inf_eq_left.mpr hj] at this
    have h2 := SimpleGraph.dist_le (p.drop j)
    rw [SimpleGraph.Walk.drop_length] at h2
    have h3 : w.H.dist (w.start i₀) (w.start i) ≤
        w.H.dist (w.start i₀) (p.getVert j) + w.H.dist (p.getVert j) (w.start i) :=
      hc.dist_triangle
    omega
  have hsurj : ∀ v : Fin w.n, ∃ a, w.start a = v :=
    ((Fintype.bijective_iff_injective_and_card w.start).mpr ⟨hinj, by simp [hteam]⟩).2
  have hsig : ∀ j ≤ p.length,
      ∑ x ∈ Finset.range j, w.G.degree (p.getVert x) ≤ 2 * instanceEdges w := by
    intro j hj
    have hinj' : Set.InjOn p.getVert ↑(Finset.range j) := by
      intro x hx y hy hxy
      have hx' : x < j := by simpa using hx
      have hy' : y < j := by simpa using hy
      exact hpath.getVert_injOn (show x ≤ p.length by omega) (show y ≤ p.length by omega) hxy
    calc ∑ x ∈ Finset.range j, w.G.degree (p.getVert x)
        = ∑ v ∈ (Finset.range j).image p.getVert, w.G.degree v := (Finset.sum_image hinj').symm
      _ ≤ 2 * instanceEdges w := hG w _
  have key : ∀ j ≤ p.length, ∃ a k, w.start a = p.getVert j ∧
      k ≤ ∑ x ∈ Finset.range j, w.G.degree (p.getVert x) ∧
      (lvSt w info (P * k) a).lev = j + 1 ∧ (lvSt w info (P * k) a).ptr = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨i₀, 0, by simp, Nat.zero_le _, ?_, ?_⟩
      · rw [Nat.mul_zero]; exact (hsnd 0 i₀).1 rfl
      · rw [Nat.mul_zero]
        show (lvView (encInfo (info i₀))).ptr = 0
        rw [lvView_encInfo]
        simp [lvInit, encInfo, hlead]
    | succ j ih =>
      intro hj
      obtain ⟨a, k1, ha, hk1, hlev, hptr⟩ := ih (by omega)
      have hdj' := hdj j (by omega)
      have hdj1 := hdj (j + 1) hj
      have hadj := p.adj_getVert_succ (show j < p.length by omega)
      obtain ⟨q, hqd, hqn⟩ := (w.compat _ _).1 hadj
      obtain ⟨b, hb⟩ := hsurj (p.getVert (j + 1))
      have hsj1 : ∑ x ∈ Finset.range (j + 1), w.G.degree (p.getVert x) =
          ∑ x ∈ Finset.range j, w.G.degree (p.getVert x) + w.G.degree (p.getVert j) :=
        Finset.sum_range_succ _ _
      have hSum := hsig (j + 1) hj
      rw [hsj1] at hSum
      have hsa : ∀ t', P * k1 ≤ t' → (lvSt w info t' a).lev = j + 1 := by
        intro t' ht'
        have := hset a (P * k1) (by rw [ha, hdj']; exact hlev) t' ht'
        rwa [ha, hdj'] at this
      have hqdg : q.val < dg := lt_of_lt_of_le hqd (hdeg _)
      have hptrx : ∀ x ≤ q.val, (lvSt w info (P * (k1 + x)) a).ptr = x := by
        intro x
        induction x with
        | zero => intro _; simpa using hptr
        | succ x ihx =>
          intro hx
          have hb1 : P * (k1 + x + 1) ≤ P * (2 * instanceEdges w + 2) :=
            Nat.mul_le_mul le_rfl (by omega)
          have hsl := hT w hw info hpost (k1 + x) a (by rw [hP a, hE a]; exact hb1)
          rw [hP a] at hsl
          have e1 := hsa (P * (k1 + x + 1)) (Nat.mul_le_mul le_rfl (by omega))
          have e2 := hsa (P * (k1 + x)) (Nat.mul_le_mul le_rfl (by omega))
          have := hsl.1 (by rw [e1, e2])
          rw [ihx (by omega), hdg a] at this
          rw [show k1 + (x + 1) = k1 + x + 1 by omega, this]
          omega
      have hb2 : P * (k1 + q.val + 1) ≤ P * (2 * instanceEdges w + 2) :=
        Nat.mul_le_mul le_rfl (by omega)
      have hhop := hH w hw info hpost a b q (k1 + q.val) (by rw [ha]; exact hqd)
        (by rw [ha, hb]; exact hqn) (by rw [hP a, hE a]; exact hb2)
      rw [hP a] at hhop
      have hlq := hsa (P * (k1 + q.val)) (Nat.mul_le_mul le_rfl (by omega))
      obtain ⟨hb0, hble⟩ := hhop (by rw [hlq]; omega) (hptrx q.val le_rfl)
      rw [hlq] at hble
      have hblow := (hsnd (P * (k1 + q.val + 1)) b).2.2.2.1 hb0
      rw [hb, hdj1] at hblow
      have hex : ∃ k, (lvSt w info (P * k) b).lev = j + 1 + 1 := ⟨k1 + q.val + 1, by omega⟩
      have hfle := Nat.find_min' hex
        (show (lvSt w info (P * (k1 + q.val + 1)) b).lev = j + 1 + 1 by omega)
      refine ⟨b, Nat.find hex, hb, ?_, Nat.find_spec hex, ?_⟩
      · rw [hsj1]; omega
      · obtain ⟨k'', hk''⟩ : ∃ k'', Nat.find hex = k'' + 1 := by
          refine Nat.exists_eq_succ_of_ne_zero ?_
          intro h0
          have hs := Nat.find_spec hex
          rw [h0, Nat.mul_zero] at hs
          have := (hsnd 0 b).2.1
          omega
        have hlt : k'' < Nat.find hex := by omega
        have hne := Nat.find_min hex hlt
        have hsl := hT w hw info hpost k'' b
          (by rw [hP b, hE b]; exact Nat.mul_le_mul le_rfl (by omega))
        rw [hP b] at hsl
        rw [hk'']
        apply hsl.2
        rw [← hk'', Nat.find_spec hex]
        exact fun h => hne h.symm
  obtain ⟨a, k, ha, hk, hlev, -⟩ := key p.length le_rfl
  rw [SimpleGraph.Walk.getVert_length] at ha
  have hai : a = i := hinj ha
  subst hai
  have hd : w.H.dist (w.start i₀) (w.start a) = p.length := hlen.symm
  exact hset a (P * k) (by rw [hd]; exact hlev) t
    (le_trans (Nat.mul_le_mul le_rfl (le_trans hk (hsig _ le_rfl))) ht)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
