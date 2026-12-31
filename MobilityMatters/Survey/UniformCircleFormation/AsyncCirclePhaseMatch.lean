module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleMatchingGeometry

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a frozen Regular or Pre-regular swarm reaches the goal

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.3.1 and 5.3.2 p. 57 (with Lemma 5.2.34,
the supporting polygon is unique). Subtask of #963.

**Proof.** Lemma 5.3.1 (`pm_goal_of_frozen_regular`): a frozen Regular configuration is never left,
since every *Look* sees the same Regular set and Algorithm UCF commands staying; its points are the
`n` distinct vertices of a regular `n`-gon, which is the goal. Lemma 5.3.2: from a frozen
Pre-regular configuration (`pm_envelope`, the argument of `preRegular_matching_segment_envelope`
#980 with a sharper conclusion) every robot `i` has a matching vertex `d i` with pairwise disjoint
segments from its position to `d i`; while all robots are on their segments the set stays
Pre-regular with the same marked edges (Lemma 5.2.34, `markedSupporting_edge_unique`), so a *Look*
commands either staying (only if the set is Regular) or exactly `d i`. With `delta = 1` each
completed *Move* reaches `d i` or covers one unit, so the distances to the `d i` reach `0`
(`cautious_reaches_endpoints` with the single stop `0`, fairness through `pc_look_after` and
`pc_arrives` of #1182), unless the run freezes earlier in a Regular set. When all robots stand on
the `d i`, they occupy the `n` vertices of the supporting polygon: a frozen Regular set again.
Fairness `hF` is used; collision freedom `hI` gives distinct robots at every time.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.1 p. 57 (frozen Regular: stationary, goal) | `pm_goal_of_frozen_regular` | PROVED |
| Lemma 5.3.2 p. 57 with Lemma 5.2.34 (exact matching destinations) | `pm_envelope` | PROVED |
| Lemmas 5.3.1-5.3.2 p. 57 | `frozen_matching_goal` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.1: a frozen Regular configuration of a collision-free run is kept for ever, and it
is the goal. -/
theorem pm_goal_of_frozen_regular {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) {T : ℕ}
    (hI : Function.Injective (r.posAt T)) (hz : FrozenAt r T) (hReg : IsRegular (cfgAt r T)) :
    UniformCircleFormation.Goal r.posAt := by
  have hstay : ∀ k, r.posAt (T + k) = r.posAt T ∧ FrozenAt r (T + k) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hz⟩
    | succ k ih =>
      obtain ⟨hp, hf⟩ := ih
      rw [← Nat.add_assoc]
      have hcfg : cfgAt r (T + k) = cfgAt r T := by unfold cfgAt; rw [hp]
      have hfr := (pc_frozen_iff r (T + k)).1 hf
      have key : ∀ i, r.posAt (T + k + 1) i = r.posAt T i ∧
          pcPend r (T + k + 1) i = r.posAt T i := by
        intro i
        by_cases hL : r.ev (T + k) = .look i ∧ (r.state (T + k)).phase i = .idle
        · obtain ⟨hx, -, D, hD, τ, hpend⟩ := pc_look hT r (T + k) i hL.2 hL.1
          rw [hcfg] at hD
          have hgd : genDest W Fs Cr (cfgAt r T) (r.posAt (T + k) i) =
              {r.posAt (T + k) i} := by
            simp [genDest, genStep, hReg, orStay]
          rw [hgd, Set.mem_singleton_iff] at hD
          have hsp := stopPoint_mem_segment (r.posAt (T + k) i) (r.posAt (T + k) i) τ 1
          rw [segment_same, Set.mem_singleton_iff] at hsp
          refine ⟨by rw [hx, hp], ?_⟩
          rw [hpend, hD, hsp, hp]
        · obtain ⟨hpe, hpos⟩ := pc_other r (T + k) i hL
          rw [hfr i, segment_same, Set.mem_singleton_iff] at hpos
          refine ⟨by rw [hpos, hp], by rw [hpe, hfr i, hp]⟩
      exact ⟨funext fun i => (key i).1,
        (pc_frozen_iff r _).2 fun i => by rw [(key i).1, (key i).2]⟩
  obtain ⟨o, ρ, φ, hρ, hS⟩ := hReg
  have hcard : (cfgAt r T).card = n := by
    simp [cfgAt, Finset.card_image_of_injective _ hI]
  rw [hcard] at hS
  have hex : ∀ k : Fin n, ∃ i, r.posAt T i = Specs.ngonVertex o ρ φ k := by
    intro k
    have hk : polyVertex o ρ φ n k ∈ cfgAt r T := by
      rw [hS]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 k.2)
    unfold cfgAt at hk
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hk
    exact ⟨i, hi⟩
  choose g hg using hex
  have hginj : Function.Injective g := fun a b hab =>
    UniformCircleFormation.ngonVertex_injective o hρ (by rw [← hg a, ← hg b, hab])
  show Specs.FormsRegularPolygon r.posAt
  refine ⟨T, o, ρ, φ, Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj), hρ,
    fun k => hg k, fun s hs => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  exact (hstay k).1

/-- The matching phase (Lemma 5.3.2 with Lemma 5.2.34), as in
`preRegular_matching_segment_envelope` (#980) with a sharper conclusion: the matching vertices
`d i` are vertices of one regular `n`-gon, and along the disjoint segments a *Look* commands only
staying or `d i`, and exactly `d i` when the configuration is not Regular. -/
theorem pm_envelope {n : ℕ} (hn : 5 ≤ n)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) (p : Fin n → P)
    (hp : Function.Injective p) (hpre : IsPreRegular (Finset.univ.image p)) :
    ∃ d : Fin n → P,
      (∀ i j, i ≠ j → Disjoint (segment ℝ (p i) (d i)) (segment ℝ (p j) (d j))) ∧
      (∃ (o : P) (ρ φ : ℝ), 0 < ρ ∧ ∀ i, ∃ k < n, d i = polyVertex o ρ φ n k) ∧
      (∀ q : Fin n → P, (∀ i, q i ∈ segment ℝ (p i) (d i)) → ∀ i,
        genDest W Fs Cr (Finset.univ.image q) (q i) ⊆ {q i, d i} ∧
        (¬ IsRegular (Finset.univ.image q) →
          genDest W Fs Cr (Finset.univ.image q) (q i) ⊆ {d i})) := by
  classical
  have hcard : (Finset.univ.image p).card = n := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  obtain ⟨-, o, ρ, φ, m, hsup⟩ := hpre
  have hρ : 0 < ρ := hsup.1
  obtain ⟨h, hh⟩ : Even n := hcard ▸ hsup.2.1
  have hn0 : 0 < n := by omega
  have hn3 : 3 ≤ n := by omega
  have h2n : 2 ∣ n := ⟨h, by omega⟩
  -- the edges of the marking's parity, indexed by `e < h`
  have hpair : ∀ k, k % 2 = m % 2 →
      ((Finset.univ.image p).filter fun x => x ∈ edgeSeg o ρ φ n k).card = 2 := by
    intro k hk
    have := edgePair_of_parity hsup (by omega) k hk
    unfold EdgePair at this
    rw [hcard] at this
    convert this using 3
  have hF1 : ∀ k l (x : P), k < n → l < n → k % 2 = l % 2 → x ∈ edgeSeg o ρ φ n k →
      x ∈ edgeSeg o ρ φ n l → k = l := by
    intro k l x hk hl hkl hxk hxl
    rcases polyEdge_inter o φ hn3 hρ hk hl hxk hxl with
      h1 | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega
  have hEq : ∀ (x : P) e1 e2, e1 < h → e2 < h → x ∈ edgeSeg o ρ φ n (2 * e1 + m % 2) →
      x ∈ edgeSeg o ρ φ n (2 * e2 + m % 2) → e1 = e2 := by
    intro x e1 e2 he1 he2 h1 h2
    have := hF1 _ _ x (by omega) (by omega) (by omega) h1 h2
    omega
  have hmemS : ∀ i, p i ∈ Finset.univ.image p := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  -- every point lies on a marked edge
  have hcover : ∀ i, ∃ e < h, p i ∈ edgeSeg o ρ φ n (2 * e + m % 2) := by
    intro i
    by_contra hno
    push Not at hno
    let F : ℕ → Finset P := fun e =>
      (Finset.univ.image p).filter fun x => x ∈ edgeSeg o ρ φ n (2 * e + m % 2)
    have hdisj : ((Finset.range h : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
      intro e1 he1 e2 he2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [F, Finset.mem_filter] at hx1 hx2
      simp only [Finset.coe_range, Set.mem_Iio] at he1 he2
      exact hne (hEq x e1 e2 he1 he2 hx1.2 hx2.2)
    have hcU : ((Finset.range h).biUnion F).card = n := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun e _ => hpair (2 * e + m % 2)
        (by omega))]
      simp
      omega
    have hsub : (Finset.range h).biUnion F ⊆ (Finset.univ.image p).erase (p i) := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨e, he, hx⟩ := hx
      simp only [F, Finset.mem_filter] at hx
      refine Finset.mem_erase.2 ⟨?_, hx.1⟩
      rintro rfl
      exact hno e (Finset.mem_range.1 he) hx.2
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (hmemS i), hcard, hcU] at this
    omega
  choose e he hpe using hcover
  -- companions
  have hcomp_uniq : ∀ i c k, c ≠ i → p c ∈ edgeSeg o ρ φ n (2 * e i + m % 2) →
      p k ∈ edgeSeg o ρ φ n (2 * e i + m % 2) → k = i ∨ k = c := by
    intro i c k hci hc hk
    by_contra hne
    push Not at hne
    have hsub : ({p i, p c, p k} : Finset P) ⊆
        (Finset.univ.image p).filter fun x => x ∈ edgeSeg o ρ φ n (2 * e i + m % 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨hmemS _, hpe i⟩
      · exact Finset.mem_filter.2 ⟨hmemS _, hc⟩
      · exact Finset.mem_filter.2 ⟨hmemS _, hk⟩
    have h3 : ({p i, p c, p k} : Finset P).card = 3 :=
      Finset.card_eq_three.2 ⟨p i, p c, p k, fun h' => hci (hp h').symm,
        fun h' => hne.1 (hp h').symm, fun h' => hne.2 (hp h').symm, rfl⟩
    have := Finset.card_le_card hsub
    rw [h3, hpair _ (by omega)] at this
    omega
  have hcomp : ∀ i, ∃ c, c ≠ i ∧ p c ∈ edgeSeg o ρ φ n (2 * e i + m % 2) := by
    intro i
    obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.1 (hpair (2 * e i + m % 2) (by omega))
    have ha : a ∈ (Finset.univ.image p).filter fun x => x ∈ edgeSeg o ρ φ n (2 * e i + m % 2) :=
      hE ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ (Finset.univ.image p).filter fun x => x ∈ edgeSeg o ρ φ n (2 * e i + m % 2) :=
      hE ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rw [Finset.mem_filter] at ha hb
    obtain ⟨ka, -, rfl⟩ := Finset.mem_image.1 ha.1
    obtain ⟨kb, -, rfl⟩ := Finset.mem_image.1 hb.1
    by_cases hia : ka = i
    · subst hia
      exact ⟨kb, fun h' => hab (by rw [h']), hb.2⟩
    · exact ⟨ka, hia, ha.2⟩
  choose c hci hpc using hcomp
  have hce : ∀ i, e (c i) = e i := fun i =>
    hEq (p (c i)) _ _ (he (c i)) (he i) (hpe (c i)) (hpc i)
  have hcc : ∀ i, c (c i) = i := by
    intro i
    have h1 := hpc (c i)
    rw [hce i] at h1
    rcases hcomp_uniq i (c i) (c (c i)) (hci i) (hpc i) h1 with h2 | h2
    · exact h2
    · exact absurd h2 (hci (c i))
  -- the endpoints of each robot's edge
  obtain ⟨A, hA⟩ : ∃ A : Fin n → P, A = fun i => polyVertex o ρ φ n (2 * e i + m % 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin n → P, B = fun i => polyVertex o ρ φ n (2 * e i + m % 2 + 1) :=
    ⟨_, rfl⟩
  have hAB : ∀ i, A i ≠ B i := fun i => by
    rw [hA, hB]
    exact polyVertex_succ_ne o φ hn3 hρ _
  have hAc : ∀ i, A (c i) = A i := fun i => by rw [hA]; simp only [hce i]
  have hBc : ∀ i, B (c i) = B i := fun i => by rw [hB]; simp only [hce i]
  have hedge : ∀ i, edgeSeg o ρ φ n (2 * e i + m % 2) = segment ℝ (A i) (B i) := fun i => by
    rw [hA, hB]
  have hpAB : ∀ i, p i ∈ segment ℝ (A i) (B i) := fun i => hedge i ▸ hpe i
  have hcAB : ∀ i, p (c i) ∈ segment ℝ (A i) (B i) := fun i => hedge i ▸ hpc i
  have hpne : ∀ i, p i ≠ p (c i) := fun i h' => hci i (hp h').symm
  obtain ⟨d, hd⟩ : ∃ d : Fin n → P,
      d = fun i => if p (c i) ∈ segment ℝ (p i) (B i) then A i else B i := ⟨_, rfl⟩
  have hcase1 : ∀ i, p (c i) ∈ segment ℝ (p i) (B i) → d i = A i ∧ d (c i) = B i := by
    intro i hci'
    refine ⟨by rw [hd]; dsimp only; rw [ite_eq_left hci'], ?_⟩
    have hn' : p (c (c i)) ∉ segment ℝ (p (c i)) (B (c i)) := by
      rw [hcc i, hBc i]
      intro h'
      exact hpne i (seg_antisymm (hAB i) (hpAB i) (hcAB i) hci' h')
    rw [hd]
    dsimp only
    rw [ite_eq_right hn', hBc i]
  have hcase2 : ∀ i, p (c i) ∉ segment ℝ (p i) (B i) →
      d i = B i ∧ d (c i) = A i ∧ p i ∈ segment ℝ (p (c i)) (B i) := by
    intro i hci'
    have hord := (seg_total (hpAB i) (hcAB i)).resolve_left hci'
    refine ⟨by rw [hd]; dsimp only; rw [ite_eq_right hci'], ?_, hord⟩
    have hy : p (c (c i)) ∈ segment ℝ (p (c i)) (B (c i)) := by
      rw [hcc i, hBc i]
      exact hord
    rw [hd]
    dsimp only
    rw [ite_eq_left hy, hAc i]
  have hdedge : ∀ i, segment ℝ (p i) (d i) ⊆ segment ℝ (A i) (B i) := by
    intro i
    refine (convex_segment _ _).segment_subset (hpAB i) ?_
    rw [hd]
    simp only
    split_ifs
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have hdisj : ∀ i j, i ≠ j → Disjoint (segment ℝ (p i) (d i)) (segment ℝ (p j) (d j)) := by
    intro i j hij
    by_cases hej : e i = e j
    · have hj : j = c i := by
        have h1 := hpe j
        rw [← hej] at h1
        exact (hcomp_uniq i (c i) j (hci i) (hpc i) h1).resolve_left (Ne.symm hij)
      subst hj
      by_cases hcs : p (c i) ∈ segment ℝ (p i) (B i)
      · obtain ⟨h1, h2⟩ := hcase1 i hcs
        rw [h1, h2]
        exact seg_disj (hAB i) (hpAB i) (hcAB i) (hpne i) hcs
      · obtain ⟨h1, h2, h3⟩ := hcase2 i hcs
        rw [h1, h2]
        exact (seg_disj (hAB i) (hcAB i) (hpAB i) (hpne i).symm h3).symm
    · rw [Set.disjoint_left]
      intro z hz1 hz2
      have h1 := hdedge i hz1
      have h2 := hdedge j hz2
      rw [← hedge] at h1 h2
      exact hej (hEq z _ _ (he i) (he j) h1 h2)
  have hdv : ∀ i, ∃ k < n, d i = polyVertex o ρ φ n k := by
    intro i
    have hv : ∀ K, ∃ k < n, polyVertex o ρ φ n K = polyVertex o ρ φ n k :=
      fun K => ⟨K % n, Nat.mod_lt _ hn0, polyVertex_mod o ρ φ hn0 K⟩
    rw [hd]
    dsimp only
    split_ifs
    · obtain ⟨k, hk, hke⟩ := hv (2 * e i + m % 2)
      exact ⟨k, hk, by rw [hA]; exact hke⟩
    · obtain ⟨k, hk, hke⟩ := hv (2 * e i + m % 2 + 1)
      exact ⟨k, hk, by rw [hB]; exact hke⟩
  have hdAB : ∀ i, d i = A i ∨ d i = B i := by
    intro i
    rw [hd]
    dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨d, hdisj, ⟨o, ρ, φ, hρ, hdv⟩, ?_⟩
  intro q hq i
  have hqAB : ∀ k, q k ∈ segment ℝ (A k) (B k) := fun k => hdedge k (hq k)
  have hqe : ∀ k, q k ∈ edgeSeg o ρ φ n (2 * e k + m % 2) := fun k => (hedge k).symm ▸ hqAB k
  have hqinj : Function.Injective q := by
    intro a b hab
    by_contra hne
    exact Set.disjoint_left.1 (hdisj a b hne) (hq a) (hab ▸ hq b)
  have hcard' : (Finset.univ.image q).card = n := by
    rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin]
  -- the polygon still supports the new positions, with the same marking
  have hsup' : IsMarkedSupporting (Finset.univ.image q) o ρ φ m := by
    refine ⟨hρ, by rw [hcard']; exact ⟨h, hh⟩, fun j => ⟨?_, ?_⟩⟩
    · unfold EdgePair
      rw [hcard', polyVertex_mod_succ o ρ φ hn0 (2 * j + m), polyVertex_mod o ρ φ hn0 (2 * j + m)]
      have hl : (2 * j + m) % n < n := Nat.mod_lt _ hn0
      have hlp : (2 * j + m) % n % 2 = m % 2 := by
        rw [Nat.mod_mod_of_dvd _ h2n]
        omega
      obtain ⟨e0, he0, hl0⟩ : ∃ e0 < h, (2 * j + m) % n = 2 * e0 + m % 2 :=
        ⟨((2 * j + m) % n - m % 2) / 2, by omega, by omega⟩
      rw [hl0]
      obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (by rw [hpair (2 * e0 + m % 2) (by omega)]; omega)
      rw [Finset.mem_filter] at hx0
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx0.1
      have hea : e a = e0 := (hEq (p a) _ _ (he a) he0 (hpe a) hx0.2).symm ▸ rfl
      have hea' : e0 = e a := hEq (p a) _ _ he0 (he a) hx0.2 (hpe a)
      subst hea'
      refine Finset.card_eq_two.2 ⟨q a, q (c a), fun h' => hci a (hqinj h').symm, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hxe⟩
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        have hek : e k = e a := hEq (q k) _ _ (he k) (he a) (hqe k) hxe
        have h1 := hpe k
        rw [hek] at h1
        rcases hcomp_uniq a (c a) k (hci a) (hpc a) h1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hqe a⟩
        · refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          have h1 := hqe (c a)
          rw [hce a] at h1
          exact h1
    · unfold EdgeEmpty
      rw [hcard', polyVertex_mod_succ o ρ φ hn0 (2 * j + m + 1),
        polyVertex_mod o ρ φ hn0 (2 * j + m + 1)]
      intro x hx hxo
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      have hl : (2 * j + m + 1) % n < n := Nat.mod_lt _ hn0
      have hlp : (2 * j + m + 1) % n % 2 = (m + 1) % 2 := by
        rw [Nat.mod_mod_of_dvd _ h2n]
        omega
      have hk : 2 * e k + m % 2 < n := by have := he k; omega
      have hsne := polyVertex_succ_ne o φ hn3 hρ ((2 * j + m + 1) % n)
      rcases polyEdge_inter o φ hn3 hρ hk hl (hqe k) (openSegment_subset_segment ℝ _ _ hxo)
        with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · omega
      · rw [h2, left_mem_openSegment_iff] at hxo
        exact hsne hxo
      · rw [h2, h1, right_mem_openSegment_iff] at hxo
        exact hsne hxo
      · have hv : polyVertex o ρ φ n (2 * e k + m % 2) =
            polyVertex o ρ φ n ((2 * j + m + 1) % n + 1) := by
          rw [h1, h2, polyVertex_mod o ρ φ hn0 n, Nat.mod_self]
        rw [h3, hv, right_mem_openSegment_iff] at hxo
        exact hsne hxo
      · rw [h3, left_mem_openSegment_iff] at hxo
        exact hsne hxo
  -- the matching vertex of every robot is still the end of its segment
  have hmatch : ¬ IsRegular (Finset.univ.image q) →
      matchDest (Finset.univ.image q) (q i) ⊆ {d i} := by
    intro hR
    rintro v ⟨o', ρ', φ', m', j', hsup2, hxin, hv, hno⟩
    obtain ⟨j, hj⟩ := markedSupporting_edge_unique (by rw [hcard']; omega) hR hsup' hsup2 j'
    rw [hcard'] at hj hxin hv
    rw [polyVertex_mod_succ o ρ φ hn0 (2 * j + m), polyVertex_mod o ρ φ hn0 (2 * j + m)] at hj
    have hl : (2 * j + m) % n < n := Nat.mod_lt _ hn0
    have hlp : (2 * j + m) % n % 2 = m % 2 := by
      rw [Nat.mod_mod_of_dvd _ h2n]
      omega
    obtain ⟨e0, he0, hl0⟩ : ∃ e0 < h, (2 * j + m) % n = 2 * e0 + m % 2 :=
      ⟨((2 * j + m) % n - m % 2) / 2, by omega, by omega⟩
    rw [hl0] at hj
    have hqi0 : q i ∈ edgeSeg o ρ φ n (2 * e0 + m % 2) := by
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hxin
        exact hxin
      · rw [h1, h2, segment_symm] at hxin
        exact hxin
    have hei : e0 = e i := hEq (q i) _ _ he0 (he i) hqi0 (hqe i)
    subst hei
    have hvAB : v = A i ∨ v = B i := by
      rw [hA, hB]
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv with rfl | rfl
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inr h1
      · exact Or.inl h2
    have hmem : q (c i) ∈ Finset.univ.image q := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hqne : q (c i) ≠ q i := fun h' => hci i (hqinj h')
    by_cases hvd : v = d i
    · exact hvd
    exfalso
    by_cases hcs : p (c i) ∈ segment ℝ (p i) (B i)
    · obtain ⟨h1, h2⟩ := hcase1 i hcs
      have hvB : v = B i := hvAB.resolve_left (fun h' => hvd (h'.trans h1.symm))
      have hqi := hq i
      have hqc := hq (c i)
      rw [h1] at hqi
      rw [h2] at hqc
      have := (seg_keep_order (hAB i) (hpAB i) (hcAB i) hcs hqi hqc).1
      rw [segment_symm, ← hvB] at this
      exact hqne (hno _ hmem this)
    · obtain ⟨h1, h2, h3⟩ := hcase2 i hcs
      have hvA : v = A i := hvAB.resolve_right (fun h' => hvd (h'.trans h1.symm))
      have hqi := hq i
      have hqc := hq (c i)
      rw [h1] at hqi
      rw [h2] at hqc
      have := (seg_keep_order (hAB i) (hcAB i) (hpAB i) h3 hqc hqi).2
      rw [← hvA] at this
      exact hqne (hno _ hmem this)
  have hdin : d i ∈ matchDest (Finset.univ.image q) (q i) := by
    have hY : m ≤ h * m := Nat.le_mul_of_pos_left m (by omega)
    have hX : n * m = 2 * (h * m) := by rw [hh]; ring
    obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, 2 * j0 + m = 2 * e i + m % 2 + n * m :=
      ⟨(2 * e i + m % 2 + n * m - m) / 2, by rw [hX]; generalize h * m = Y at hY; omega⟩
    have hv0 : polyVertex o ρ φ n (2 * j0 + m) = A i := by
      rw [hj0, polyVertex_add_dvd o ρ φ hn0 _ _ (Dvd.intro _ rfl), hA]
    have hv1 : polyVertex o ρ φ n (2 * j0 + m + 1) = B i := by
      rw [show 2 * j0 + m + 1 = 2 * e i + m % 2 + 1 + n * m by omega,
        polyVertex_add_dvd o ρ φ hn0 _ _ (Dvd.intro _ rfl), hB]
    refine ⟨o, ρ, φ, m, j0, hsup', ?_, ?_, ?_⟩
    · rw [hcard', hv0, hv1]
      exact hqAB i
    · rw [hcard', hv0, hv1]
      exact hdAB i
    · intro y hy hyseg
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      by_cases hki : k = i
      · rw [hki]
      · exfalso
        have hsub : segment ℝ (d i) (q i) ⊆ segment ℝ (p i) (d i) :=
          (convex_segment _ _).segment_subset (right_mem_segment ℝ _ _) (hq i)
        exact Set.disjoint_left.1 (hdisj k i hki) (hq k) (hsub hyseg)
  have hP : IsPreRegular (Finset.univ.image q) :=
    ⟨by rw [hcard']; omega, o, ρ, φ, m, hsup'⟩
  have hnreg : ¬ IsRegular (Finset.univ.image q) →
      genDest W Fs Cr (Finset.univ.image q) (q i) ⊆ {d i} := by
    intro hR
    have hst : genStep W Fs Cr (Finset.univ.image q) (q i) =
        matchDest (Finset.univ.image q) (q i) := by
      unfold genStep
      rw [ite_eq_right hR, ite_eq_left hP]
    unfold genDest orStay
    rw [hst, ite_eq_left ⟨d i, hdin⟩]
    exact hmatch hR
  refine ⟨?_, hnreg⟩
  by_cases hR : IsRegular (Finset.univ.image q)
  · have hst : genStep W Fs Cr (Finset.univ.image q) (q i) = {q i} := by
      unfold genStep
      rw [ite_eq_left hR]
    unfold genDest orStay
    rw [hst, ite_eq_left (Set.singleton_nonempty _)]
    exact Set.singleton_subset_iff.2 (Set.mem_insert _ _)
  · exact (hnreg hR).trans (Set.subset_insert _ _)

/-- Lemmas 5.3.1 and 5.3.2: once the swarm of a fair collision-free run is frozen in a Regular or
Pre-regular configuration, it reaches the goal (a Regular configuration, kept for ever). -/
theorem frozen_matching_goal {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t : ℕ} (hz : FrozenAt r t)
    (hP : IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t)) :
    UniformCircleFormation.Goal r.posAt := by
  -- the walker, finish and critical-point contracts and the start are not needed here
  clear hR hC h0
  by_contra hG
  rcases hP with hReg | hPre
  · exact hG (pm_goal_of_frozen_regular hT r (hI t) hz hReg)
  obtain ⟨d, hsep, ⟨o, ρ, φ, hρ, hdv⟩, hcmd⟩ :=
    pm_envelope hn W Fs Cr (r.posAt t) (hI t) hPre
  -- the commands issued on the segments
  have F1 : ∀ v, (∀ k, r.posAt v k ∈ segment ℝ (r.posAt t k) (d k)) → ∀ i D,
      D ∈ genDest W Fs Cr (cfgAt r v) (r.posAt v i) → D = r.posAt v i ∨ D = d i := by
    intro v hv i D hD
    have := (hcmd (r.posAt v) hv i).1 hD
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have F2 : ∀ v, (∀ k, r.posAt v k ∈ segment ℝ (r.posAt t k) (d k)) →
      ¬ IsRegular (cfgAt r v) → ∀ i D,
      D ∈ genDest W Fs Cr (cfgAt r v) (r.posAt v i) → D = d i := by
    intro v hv hnr i D hD
    exact (hcmd (r.posAt v) hv i).2 hnr hD
  -- the track invariant
  have hinv : ∀ k i, r.posAt (t + k) i ∈ segment ℝ (r.posAt t i) (d i) ∧
      pcPend r (t + k) i ∈ segment ℝ (r.posAt (t + k) i) (d i) := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [Nat.add_zero, (pc_frozen_iff r t).1 hz i]
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    | succ k ih =>
      intro i
      rw [← Nat.add_assoc]
      obtain ⟨h1, h2⟩ := ih i
      by_cases hL : r.ev (t + k) = .look i ∧ (r.state (t + k)).phase i = .idle
      · obtain ⟨hx, -, D, hD, τ, hpend⟩ := pc_look hT r (t + k) i hL.2 hL.1
        have hDseg : D ∈ segment ℝ (r.posAt (t + k) i) (d i) := by
          rcases F1 (t + k) (fun j => (ih j).1) i D hD with h | h
          · rw [h]; exact left_mem_segment ℝ _ _
          · rw [h]; exact right_mem_segment ℝ _ _
        rw [hx, hpend]
        exact ⟨h1, (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hDseg
          (stopPoint_mem_segment _ _ _ _)⟩
      · obtain ⟨hpe, hpos⟩ := pc_other r (t + k) i hL
        have hsub : segment ℝ (r.posAt (t + k) i) (d i) ⊆ segment ℝ (r.posAt t i) (d i) :=
          (convex_segment _ _).segment_subset h1 (right_mem_segment ℝ _ _)
        rw [hpe]
        refine ⟨hsub ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h2 hpos), ?_⟩
        exact mem_segment_iff_wbtw.mpr
          ((mem_segment_iff_wbtw.mp h2).trans_left_right (mem_segment_iff_wbtw.mp hpos))
  have henv : ∀ v, t ≤ v → ∀ k, r.posAt v k ∈ segment ℝ (r.posAt t k) (d k) := by
    intro v hv k
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hv
    exact (hinv a k).1
  -- the remaining distances never increase
  have hmono : ∀ i, Antitone (fun s => dist (r.posAt (t + s) i) (d i)) := by
    intro i
    apply antitone_nat_of_succ_le
    intro s
    have h : r.posAt (t + s + 1) i ∈ segment ℝ (r.posAt (t + s) i) (d i) := by
      by_cases hL : r.ev (t + s) = .look i ∧ (r.state (t + s)).phase i = .idle
      · rw [(pc_look hT r (t + s) i hL.2 hL.1).1]
        exact left_mem_segment ℝ _ _
      · exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (hinv s i).2
          (pc_other r (t + s) i hL).2
    have hsum := dist_add_dist_of_mem_segment h
    show dist (r.posAt (t + s + 1) i) (d i) ≤ dist (r.posAt (t + s) i) (d i)
    linarith [dist_nonneg (x := r.posAt (t + s) i) (y := r.posAt (t + s + 1) i)]
  have hmonoA : ∀ u v, t ≤ u → u ≤ v → ∀ i,
      dist (r.posAt v i) (d i) ≤ dist (r.posAt u i) (d i) := by
    intro u v hu huv i
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le huv
    have := hmono i (Nat.le_add_right a b)
    simpa [Nat.add_assoc] using this
  obtain ⟨t', ht'⟩ := cautious_reaches_endpoints (fun _ => ({0} : Finset ℝ))
    (fun s i => dist (r.posAt (t + s) i) (d i)) (fun _ _ => dist_nonneg) hmono (by
      intro s ⟨i0, hi0⟩
      have hi0' : 0 < dist (r.posAt (t + s) i0) (d i0) := hi0
      by_contra H
      have prog : ∀ u, t + s < u → ∀ i,
          dist (r.posAt u i) (d i) < dist (r.posAt (t + s) i) (d i) →
          (dist (r.posAt u i) (d i) + 1 ≤ dist (r.posAt (t + s) i) (d i) ∨
            dist (r.posAt u i) (d i) ∈ ({0} : Finset ℝ)) → False := by
        intro u hu i h1 h2
        apply H
        refine ⟨u - t, by omega, i, ?_⟩
        have hu' : t + (u - t) = u := by omega
        simp only [hu']
        exact ⟨h1, h2⟩
      -- every Look after `t + s` commands staying
      have K1 : ∀ u, t + s ≤ u → ∀ i, r.ev u = .look i → (r.state u).phase i = .idle →
          pcPend r (u + 1) i = r.posAt u i := by
        intro u hu i hev hidle
        obtain ⟨-, hph, D, hD, τ, hpend⟩ := pc_look hT r u i hidle hev
        by_contra hne
        obtain ⟨c, hc, hcpos⟩ := pc_arrives r hF u i hph
        have hsu : t ≤ u := le_trans (Nat.le_add_right _ _) hu
        have hDx : D ≠ r.posAt u i := by
          intro h
          apply hne
          rw [hpend, h]
          have := stopPoint_mem_segment (r.posAt u i) (r.posAt u i) τ 1
          rwa [segment_same, Set.mem_singleton_iff] at this
        have hDd : D = d i := (F1 u (henv u hsu) i D hD).resolve_left hDx
        have hq_seg : pcPend r (u + 1) i ∈ segment ℝ (r.posAt u i) (d i) := by
          rw [hpend, ← hDd]
          exact stopPoint_mem_segment _ _ _ _
        have hsplit := dist_add_dist_of_mem_segment hq_seg
        have hpq : 0 < dist (r.posAt u i) (pcPend r (u + 1) i) := dist_pos.mpr (Ne.symm hne)
        have hmon := hmonoA (t + s) u (Nat.le_add_right _ _) hu i
        apply prog (c + 1) (by omega) i
        · rw [hcpos]; linarith
        · rw [hcpos]
          rcases stopPoint_reaches_or_far (r.posAt u i) D τ 1 with h | h
          · right
            rw [hpend, h, hDd, dist_self]
            exact Finset.mem_singleton_self 0
          · left
            rw [← hpend] at h
            linarith
      -- after its first Look past `t + s` a robot never moves again
      have K3 : ∀ i (L : ℕ), t + s ≤ L → r.ev L = .look i → (r.state L).phase i = .idle →
          ∀ m, r.posAt (L + 1 + m) i = r.posAt L i ∧ pcPend r (L + 1 + m) i = r.posAt L i := by
        intro i L hL hev hid m
        induction m with
        | zero => exact ⟨(pc_look hT r L i hid hev).1, K1 L hL i hev hid⟩
        | succ m ih =>
          obtain ⟨h1, h2⟩ := ih
          rw [show L + 1 + (m + 1) = L + 1 + m + 1 by omega]
          by_cases hlk : r.ev (L + 1 + m) = .look i ∧ (r.state (L + 1 + m)).phase i = .idle
          · have := K1 (L + 1 + m) (by omega) i hlk.1 hlk.2
            exact ⟨(pc_look hT r _ i hlk.2 hlk.1).1.trans h1, this.trans h1⟩
          · obtain ⟨hpe, hpos⟩ := pc_other r (L + 1 + m) i hlk
            rw [h2, h1, segment_same, Set.mem_singleton_iff] at hpos
            exact ⟨hpos, hpe.trans h2⟩
      have K2 : ∀ i, ∃ L, t + s ≤ L ∧ r.ev L = .look i ∧ (r.state L).phase i = .idle :=
        fun i => pc_look_after r hF i (t + s)
      choose L hL using K2
      have hLle : ∀ i, L i + 1 ≤ Finset.univ.sup L + 1 := fun i =>
        Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i))
      obtain ⟨T2, hT2⟩ : ∃ T2, T2 = Finset.univ.sup L + 1 := ⟨_, rfl⟩
      have hconst : ∀ v, T2 ≤ v → r.posAt v = r.posAt T2 := by
        intro v hv
        funext i
        obtain ⟨hL1, hL2, hL3⟩ := hL i
        have hle := hLle i
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show L i + 1 ≤ v by omega)
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show L i + 1 ≤ T2 by omega)
        rw [ha, hb, (K3 i (L i) hL1 hL2 hL3 a).1, (K3 i (L i) hL1 hL2 hL3 b).1]
      have hfrz : FrozenAt r T2 := by
        apply (pc_frozen_iff r T2).2
        intro i
        obtain ⟨hL1, hL2, hL3⟩ := hL i
        have hle := hLle i
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show L i + 1 ≤ T2 by omega)
        rw [hb, (K3 i (L i) hL1 hL2 hL3 b).1, (K3 i (L i) hL1 hL2 hL3 b).2]
      have hT2t : t + s < T2 := by
        have := hLle i0
        have := (hL i0).1
        omega
      have hsT2 : t ≤ T2 := by omega
      -- some robot is still short of its matching vertex at `T2`
      have hpos0 : r.posAt T2 i0 ≠ d i0 := by
        intro heq
        apply prog T2 hT2t i0
        · rw [heq, dist_self]; exact hi0'
        · right
          rw [heq, dist_self]
          exact Finset.mem_singleton_self 0
      by_cases hRT : IsRegular (cfgAt r T2)
      · exact hG (pm_goal_of_frozen_regular hT r (hI T2) hfrz hRT)
      -- its next Look commands a move
      obtain ⟨L', hL'1, hL'2, hL'3⟩ := pc_look_after r hF i0 T2
      have hposL : r.posAt L' = r.posAt T2 := hconst L' hL'1
      have hcfgL : cfgAt r L' = cfgAt r T2 := by unfold cfgAt; rw [hposL]
      have hK1 := K1 L' (by omega) i0 hL'2 hL'3
      obtain ⟨-, -, D, hD, τ, hpend⟩ := pc_look hT r L' i0 hL'3 hL'2
      have hDd : D = d i0 := F2 L' (henv L' (by omega)) (by rw [hcfgL]; exact hRT) i0 D hD
      rw [hposL] at hK1 hpend
      rw [hpend] at hK1
      rcases stopPoint_reaches_or_far (r.posAt T2 i0) D τ 1 with h | h
      · exact hpos0 (hK1.symm.trans (h.trans hDd))
      · rw [hK1, dist_self] at h
        norm_num at h)
  -- every robot stands on its matching vertex: a frozen Regular configuration
  have hat : ∀ i, r.posAt (t + t') i = d i := fun i => dist_eq_zero.mp (ht' i)
  have hfz : FrozenAt r (t + t') := by
    apply (pc_frozen_iff r _).2
    intro i
    have h := (hinv t' i).2
    rw [hat i, segment_same, Set.mem_singleton_iff] at h
    rw [h, hat i]
  have hdinj : Function.Injective d := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.1 (hsep i j hne) (right_mem_segment ℝ _ _)
      (hij ▸ right_mem_segment ℝ _ _)
  have hcfg : cfgAt r (t + t') = Finset.univ.image d := by
    unfold cfgAt
    rw [show r.posAt (t + t') = d from funext hat]
  have hcd : (Finset.univ.image d).card = n := by
    rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, Fintype.card_fin]
  have hreg : IsRegular (cfgAt r (t + t')) := by
    rw [hcfg]
    refine ⟨o, ρ, φ, hρ, ?_⟩
    rw [hcd]
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨k, hk, hke⟩ := hdv i
      rw [hke]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)
    · rw [hcd]
      exact Finset.card_image_le.trans (by rw [Finset.card_range])
  exact hG (pm_goal_of_frozen_regular hT r (hI _) hfz hreg)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
