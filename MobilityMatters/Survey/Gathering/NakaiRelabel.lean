module

public import MobilityMatters.Survey.Gathering.NakaiFrame

@[expose] public section

/-!
# Nakai et al., three robots: the rule does not depend on the labels

`proof/gathering-lights-async.md` §8, step 4.  A robot sees a set of (position, colour) pairs; the
rule `out4` is stated on an indexed snapshot.  ElectOneLDS in label-free form (`fA`: the robot moves
to its counter-clockwise predecessor `B` iff the edge `BA` is a minimum edge and the edge before it
is strictly longer) and **`simTri_perm`**: `simTri` is invariant under relabelling the robots.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters.Plane
open MobilityMatters.Variants.Gathering.ThreeColourWitness

set_option linter.unusedSectionVars false

/-- ElectOneLDS for the robot at `A`, once the counter-clockwise predecessor `B` and successor `C`
are known. -/
noncomputable def gA (A B C : P) : P := if dist B A ≤ dist A C ∧ dist B A < dist C B then B else A

/-- ElectOneLDS for the robot at `A`, the others at `X`, `Y` (in any order). -/
noncomputable def fA (A X Y : P) : P := if 0 < orient X A Y then gA A X Y else gA A Y X

theorem orient_swap13 (p q r : P) : orient r q p = -orient p q r := by
  unfold orient cross; simp only [PiLp.sub_apply]; ring

theorem fA_symm {A X Y : P} (h : orient X A Y ≠ 0) : fA A X Y = fA A Y X := by
  unfold fA
  have e : orient Y A X = -orient X A Y := orient_swap13 X A Y
  rw [e]
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [if_neg (by linarith), if_pos (by linarith)]
  · rw [if_pos h1, if_neg (by linarith)]

theorem orient_cyc (cf : Cf) (i : Fin 3) :
    orient (cf i).1 (cf (i + 1)).1 (cf (i + 2)).1 = orient (cf 0).1 (cf 1).1 (cf 2).1 := by
  fin_cases i
  · rfl
  · exact orient_cycle (cf 0).1 (cf 1).1 (cf 2).1
  · exact (orient_cycle _ _ _).trans (orient_cycle (cf 0).1 (cf 1).1 (cf 2).1)

/-- Chosen, by lengths: the edge is a minimum edge and the previous one is strictly longer. -/
theorem chosen_iff (cf : Cf) (e : Fin 3) :
    Chosen cf e ↔ len cf e ≤ len cf (nx cf e) ∧ len cf e < len cf (pv cf e) := by
  have hall : ∀ j, j = e ∨ j = nx cf e ∨ j = pv cf e := by
    intro j; unfold nx pv; split_ifs <;> revert j e <;> decide
  unfold Chosen IsMinE
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 _, lt_of_not_ge fun h => h2 fun j => ?_⟩
    exact h.trans (h1 j)
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun h => absurd (h e) (not_le.2 h2)⟩
    rcases hall j with rfl | rfl | rfl
    · exact le_rfl
    · exact h1
    · exact h2.le

/-- **ElectOneLDS in label-free form** (non-equilateral triangle). -/
theorem electDest_eq_fA (cf : Cf) (hT : ¬ OnLine cf) (hE : ¬ Equi cf) (i : Fin 3) :
    electDest cf i = fA (cf i).1 (cf (i + 1)).1 (cf (i + 2)).1 := by
  have E : ∀ j : Fin 3, j + 1 + 1 = j + 2 ∧ j + 2 + 1 = j ∧ j - 1 = j + 2 ∧ j + 1 - 1 = j ∧
      j + 2 - 1 = j + 1 := by decide
  obtain ⟨e1, e2, e3, e4, e5⟩ := E i
  have hcyc := orient_cyc cf i
  have hO : orient (cf 0).1 (cf 1).1 (cf 2).1 ≠ 0 := hT
  have hXAY : orient (cf (i + 1)).1 (cf i).1 (cf (i + 2)).1 = -orient (cf 0).1 (cf 1).1 (cf 2).1 := by
    rw [orient_swap12, hcyc]
  unfold electDest fA gA
  rw [if_neg hE, hXAY]
  rcases lt_or_gt_of_ne hO with hneg | hpos
  · -- clockwise labels: the predecessor of `i` is `i + 1`
    have hnx : ∀ j, nx cf j = j - 1 := fun j => by simp only [nx, if_neg (not_lt.2 hneg.le)]
    have hpv : ∀ j, pv cf j = j + 1 := fun j => by simp only [pv, if_neg (not_lt.2 hneg.le)]
    rw [if_pos (show (0 : ℝ) < -orient (cf 0).1 (cf 1).1 (cf 2).1 by linarith)]
    simp only [hpv, chosen_iff, hnx, len, e1, e3, e4, e5]
  · -- counter-clockwise labels: the predecessor of `i` is `i + 2`
    have hnx : ∀ j, nx cf j = j + 1 := fun j => by simp only [nx, if_pos hpos]
    have hpv : ∀ j, pv cf j = j - 1 := fun j => by simp only [pv, if_pos hpos]
    rw [if_neg (show ¬ (0 : ℝ) < -orient (cf 0).1 (cf 1).1 (cf 2).1 by linarith)]
    simp only [hpv, chosen_iff, hnx, len, e1, e2, e3, e5]

/-! ## Relabelling the robots -/

theorem fin3_others : ∀ a x y : Fin 3, x ≠ a → y ≠ a → x ≠ y →
    (x = a + 1 ∧ y = a + 2) ∨ (x = a + 2 ∧ y = a + 1) := by decide

theorem fin3_pair : ∀ a b : Fin 3, a ≠ b →
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨
      (a = 0 ∧ b = 2) := by decide

/-- Equilateral, label-free: all pairwise distances agree. -/
theorem equi_iff_pairs (cf : Cf) : Equi cf ↔ ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
    dist (cf a).1 (cf b).1 = dist (cf c).1 (cf d).1 := by
  rw [equi_iff]
  simp only [dd]
  constructor
  · rintro ⟨h1, h2⟩
    have hp : ∀ a b : Fin 3, a ≠ b → dist (cf a).1 (cf b).1 = dist (cf 0).1 (cf 1).1 := by
      intro a b hab
      rcases fin3_pair a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact h1.symm
      · exact (h1.trans h2).symm
      · exact dist_comm _ _
      · rw [dist_comm]; exact h1.symm
      · rw [dist_comm]; exact (h1.trans h2).symm
    intro a b c d hab hcd; rw [hp a b hab, hp c d hcd]
  · intro h; exact ⟨h 0 1 1 2 (by decide) (by decide), h 1 2 2 0 (by decide) (by decide)⟩

variable {σ : Fin 3 → Fin 3}

theorem equi_perm (cf : Cf) (hσ : Function.Bijective σ) : Equi (fun k => cf (σ k)) ↔ Equi cf := by
  rw [equi_iff_pairs, equi_iff_pairs]
  constructor
  · intro h a b c d hab hcd
    obtain ⟨a', rfl⟩ := hσ.2 a; obtain ⟨b', rfl⟩ := hσ.2 b
    obtain ⟨c', rfl⟩ := hσ.2 c; obtain ⟨d', rfl⟩ := hσ.2 d
    exact h a' b' c' d' (fun e => hab (by rw [e])) (fun e => hcd (by rw [e]))
  · intro h a b c d hab hcd
    exact h _ _ _ _ (fun e => hab (hσ.1 e)) (fun e => hcd (hσ.1 e))

theorem centroid_perm (cf : Cf) (hσ : Function.Bijective σ) : centroid (fun k => cf (σ k)) = centroid cf := by
  unfold centroid
  congr 1
  have := Equiv.sum_comp (Equiv.ofBijective σ hσ) (fun k => (cf k).1)
  simp only [Fin.sum_univ_three, Equiv.ofBijective_apply] at this
  exact this

theorem orient_perm' (cf : Cf) (hσ : Function.Bijective σ) :
    orient (cf (σ 0)).1 (cf (σ 1)).1 (cf (σ 2)).1 = orient (cf 0).1 (cf 1).1 (cf 2).1 ∨
      orient (cf (σ 0)).1 (cf (σ 1)).1 (cf (σ 2)).1 = -orient (cf 0).1 (cf 1).1 (cf 2).1 :=
  orient_perm cf (fun e => absurd (hσ.1 e) (by decide)) (fun e => absurd (hσ.1 e) (by decide))
    (fun e => absurd (hσ.1 e) (by decide))

theorem onLine_perm (cf : Cf) (hσ : Function.Bijective σ) : OnLine (fun k => cf (σ k)) ↔ OnLine cf := by
  unfold OnLine
  rcases orient_perm' cf hσ with h | h <;> simp only [h, neg_eq_zero]

/-- **ElectOneLDS does not depend on the labels.** -/
theorem electDest_perm (cf : Cf) (hσ : Function.Bijective σ) (hT : ¬ OnLine cf) (j : Fin 3) :
    electDest (fun k => cf (σ k)) j = electDest cf (σ j) := by
  by_cases hE : Equi cf
  · unfold electDest
    rw [if_pos ((equi_perm cf hσ).2 hE), if_pos hE, centroid_perm cf hσ]
  · have hT' : ¬ OnLine (fun k => cf (σ k)) := fun h => hT ((onLine_perm cf hσ).1 h)
    rw [electDest_eq_fA _ hT' (fun h => hE ((equi_perm cf hσ).1 h)), electDest_eq_fA cf hT hE]
    have hd : ∀ x y : Fin 3, x ≠ y → σ x ≠ σ y := fun x y h e => h (hσ.1 e)
    have E : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 1 ≠ j + 2 := by decide
    obtain ⟨e1, e2, e3⟩ := E j
    rcases fin3_others (σ j) (σ (j + 1)) (σ (j + 2)) (hd _ _ e1) (hd _ _ e2) (hd _ _ e3) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      apply fA_symm
      obtain ⟨f1, f2, f3⟩ := E (σ j)
      intro h0
      exact hT ((onLine_iff_perm cf f2 (Ne.symm f1) (Ne.symm f3)).2 h0)

theorem has_perm (cf : Cf) (hσ : Function.Bijective σ) (k : Fin 3) :
    Has (fun j => cf (σ j)) k ↔ Has cf k := by
  constructor
  · rintro ⟨j, hj⟩; exact ⟨σ j, hj⟩
  · rintro ⟨j, hj⟩; obtain ⟨j', rfl⟩ := hσ.2 j; exact ⟨j', hj⟩

/-- **SIM around ElectOneLDS does not depend on the labels.** -/
theorem simTri_perm (cf : Cf) (hσ : Function.Bijective σ) (hT : ¬ OnLine cf) (j : Fin 3) :
    simTri (fun k => cf (σ k)) j = simTri cf (σ j) := by
  unfold simTri
  simp only [has_perm cf hσ, electDest_perm cf hσ hT]

/-! ## The set of pairs is all that matters -/

/-- The (position, colour) pairs of a snapshot: what a robot sees (no multiplicity). -/
noncomputable def pairs (cf : Cf) : Finset (P × Fin 3) := Finset.univ.image cf

theorem mem_pairs {cf : Cf} {q : P × Fin 3} : q ∈ pairs cf ↔ ∃ j, cf j = q := by simp [pairs]

theorem occ_eq_pairs (cf : Cf) : occ cf = (pairs cf).image Prod.fst := by
  simp [occ, pairs, Finset.image_image, Function.comp_def]

theorem colsAt_eq_pairs (cf : Cf) (x : P) :
    colsAt cf x = ((pairs cf).filter (fun q => q.1 = x)).image Prod.snd := by
  ext c; simp only [colsAt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_pairs]
  constructor
  · rintro ⟨j, h1, h2⟩; exact ⟨cf j, ⟨⟨j, rfl⟩, h1⟩, h2⟩
  · rintro ⟨q, ⟨⟨j, rfl⟩, h1⟩, h2⟩; exact ⟨j, h1, h2⟩

theorem colset_eq_pairs (cf : Cf) : colset cf = (pairs cf).image Prod.snd := by
  simp [colset, pairs, Finset.image_image, Function.comp_def]

/-- **LUMI-Gather-in-ASYNC reads only the pairs and the robot's own pair.** -/
theorem lumi_congr {cf cf' : Cf} (hp : pairs cf = pairs cf') {i i' : Fin 3} (ho : cf i = cf' i')
    (b : Bool) : lumi cf i b = lumi cf' i' b := by
  have hocc : occ cf = occ cf' := by rw [occ_eq_pairs, occ_eq_pairs, hp]
  have hcols : colsAt cf = colsAt cf' := funext fun x => by rw [colsAt_eq_pairs, colsAt_eq_pairs, hp]
  have hcolset : colset cf = colset cf' := by rw [colset_eq_pairs, colset_eq_pairs, hp]
  have hends : ends cf = ends cf' := by unfold ends; rw [hocc]
  have hinner : innerPts cf = innerPts cf' := by unfold innerPts; rw [hocc, hends]
  have hmid : mid cf = mid cf' := by unfold mid; rw [hends]
  have hnum : num cf = num cf' := funext fun c => by unfold num; rw [hocc, hcols]
  have hpE : pE cf = pE cf' := by unfold pE; rw [hocc, hcols]
  have hnear : nearSet cf = nearSet cf' := funext fun x => by unfold nearSet; rw [hends]
  have hpn : pn cf i b = pn cf' i' b := by unfold pn; simp only [hnear, ho]
  unfold lumi
  simp only [ho, hocc, hcols, hcolset, hends, hinner, hmid, hnum, hpE, hpn]

/-- Two injective... a snapshot with the pairs of an injective one is a relabelling of it. -/
theorem perm_of_pairs {cf cf' : Cf} (hinj : Function.Injective cf) (hp : pairs cf' = pairs cf) :
    ∃ σ : Fin 3 → Fin 3, Function.Bijective σ ∧ ∀ k, cf' k = cf (σ k) := by
  have hex : ∀ k, ∃ j, cf j = cf' k := fun k => mem_pairs.1 (by rw [← hp]; exact mem_pairs.2 ⟨k, rfl⟩)
  choose σ hσ using hex
  have hc : (pairs cf').card = 3 := by
    rw [hp, pairs, Finset.card_image_of_injective _ hinj]; simp
  have hinj' : Function.Injective cf' := by
    have h' : (Finset.univ.image cf').card = (Finset.univ : Finset (Fin 3)).card := by
      rw [← pairs, hc]; simp
    intro a b hab
    exact Finset.injOn_of_card_image_eq h' (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hσi : Function.Injective σ := by
    intro a b h; apply hinj'; rw [← hσ a, ← hσ b, h]
  exact ⟨σ, Finite.injective_iff_bijective.1 hσi, fun k => (hσ k).symm⟩

theorem onLine_of_not_inj {cf : Cf} (h : ¬ Function.Injective fun j => (cf j).1) : OnLine cf := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨a, b, hab, hne⟩ := h
  exact onLine_of_eq cf hne hab

/-- **Collinearity reads only the pairs.** -/
theorem onLine_congr {cf cf' : Cf} (hp : pairs cf' = pairs cf) : OnLine cf' ↔ OnLine cf := by
  by_cases hinj : Function.Injective fun j => (cf j).1
  · have hinj2 : Function.Injective cf := fun a b h => hinj (congrArg Prod.fst h)
    obtain ⟨σ, hσ, hk⟩ := perm_of_pairs hinj2 hp
    have : cf' = fun k => cf (σ k) := funext hk
    rw [this]; exact onLine_perm cf hσ
  · have h1 := onLine_of_not_inj hinj
    refine ⟨fun _ => h1, fun _ => onLine_of_not_inj ?_⟩
    intro hinj'
    apply hinj
    have hocc : occ cf' = occ cf := by rw [occ_eq_pairs, occ_eq_pairs, hp]
    have h3 : (occ cf').card = 3 := by
      unfold occ; rw [Finset.card_image_of_injective _ hinj']; simp
    have h' : (Finset.univ.image fun j => (cf j).1).card = (Finset.univ : Finset (Fin 3)).card := by
      rw [← occ, ← hocc, h3]; simp
    intro a b hab
    exact Finset.injOn_of_card_image_eq h' (Finset.mem_univ a) (Finset.mem_univ b) hab

/-- **The rule reads only the pairs and the robot's own pair** (on a triangle the snapshot is a
relabelling; on a line `lumi` is set-based). -/
theorem out4_congr {cf cf' : Cf} (hp : pairs cf' = pairs cf) {i i' : Fin 3} (ho : cf' i' = cf i)
    (b : Bool) : out4 cf' i' b = out4 cf i b := by
  by_cases hL : OnLine cf
  · rw [out4, if_pos ((onLine_congr hp).2 hL), out4, if_pos hL]
    exact lumi_congr hp ho b
  · have hinj : Function.Injective fun j => (cf j).1 := by
      by_contra h; exact hL (onLine_of_not_inj h)
    have hinj2 : Function.Injective cf := fun a b h => hinj (congrArg Prod.fst h)
    obtain ⟨σ, hσ, hk⟩ := perm_of_pairs hinj2 hp
    have : cf' = fun k => cf (σ k) := funext hk
    have hσi : σ i' = i := hinj2 (by rw [← hk i', ho])
    rw [out4, if_neg (fun h => hL ((onLine_congr hp).1 h)), out4, if_neg hL, this,
      simTri_perm cf hσ hL i', hσi]

end MobilityMatters.Survey.Gathering.Nakai
