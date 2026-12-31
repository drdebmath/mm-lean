module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodRule

@[expose] public section

/-!
# Algorithm Pod certificate: class 1 (the marker rises, then the others join its axis) (hub task 1758, split)

See `PodRule.lean` for the rule, its classes (`podKind`), `podGood` and `podMeasure`
([Flocchini2008Arbitrary] §5.3, Algorithm Pod serialised; design note on hub task 1758).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace Pod

/-- Class `1` is exactly the marker class: `podKind S = 1` holds iff `S` has nonzero width (`wd S ≠ 0`, so the first branch of `podKind` is not taken) and some point `u` is a marker of `S` (`IsMk S u`). -/
theorem podM_kind_one (S : Finset P) :
    podKind S = 1 ↔ wd S ≠ 0 ∧ ∃ u, IsMk S u := by
  constructor
  · intro hk
    have hw : wd S ≠ 0 := by
      intro hz
      simp [podKind, hz] at hk
    refine ⟨hw, ?_⟩
    by_contra hm
    rw [podKind, if_neg hw, if_neg hm] at hk
    split_ifs at hk <;> omega
  · rintro ⟨hw, hm⟩
    simp [podKind, hw, hm]

/-- The lift move of class `1`. If `wd S ≠ 0`, `u` is a marker (`IsMk S u`), and `u` is still below its rise height (`u 1 < ystar S u`), then `podMove F S` chooses `u` (the marker is unique) and sends it vertically to `pt (u 0) (ystar S u)` on its own axis. The pattern `F` plays no part in this branch. -/
theorem podM_lift_move (F : Multiset P) {S : Finset P} {u : P}
    (hw : wd S ≠ 0) (hu : IsMk S u) (hy : u 1 < ystar S u) :
    podMove F S = some (u, pt (u 0) (ystar S u)) := by
  have hm : ∃ v, IsMk S v := ⟨u, hu⟩
  have he : choose hm = u := IsMk_unique (choose_spec hm) hu
  rw [podMove, if_neg hw, dif_pos hm, he, if_pos hy]

/-- The gather move of class `1`. If `wd S ≠ 0`, `u` is a marker (`IsMk S u`) already at or above its rise height (`ystar S u ≤ u 1`, so the lift branch is not taken), and `r` is the next robot to join the marker's axis (`IsGat S u r`), then `podMove F S` chooses `r` and sends it onto `u`'s axis to `pt (u 0) (2 * yB (S.erase r) - u 1)`. The pattern `F` plays no part in this branch. -/
theorem podM_gather_move (F : Multiset P) {S : Finset P} {u r : P}
    (hw : wd S ≠ 0) (hu : IsMk S u) (hy : ystar S u ≤ u 1) (hr : IsGat S u r) :
    podMove F S = some (r, pt (u 0) (2 * yB (S.erase r) - u 1)) := by
  have hm : ∃ v, IsMk S v := ⟨u, hu⟩
  have he : choose hm = u := IsMk_unique (choose_spec hm) hu
  have hg : ∃ v, IsGat S u v := ⟨r, hr⟩
  have hre : choose hg = r := IsGat_unique hu (choose_spec hg) hr
  rw [podMove, if_neg hw, dif_pos hm, he, if_neg (not_lt.mpr hy), dif_pos hg, hre]

/-- The measure in class `1`. If `podKind (Finset.univ.image c) = 1` and `u` is a marker of that image, then `podMeasure F c` is `n + 1` plus the number of positions of the image off `u`'s axis (`p 0 ≠ u 0`), plus `1` while `u 1 < ystar (Finset.univ.image c) u` and `0` otherwise; the chosen marker in `podMeasure` is identified with `u` by uniqueness. The pattern `F` plays no part in this branch. -/
theorem podM_measure_one (F : Multiset P) {n : ℕ} {c : Fin n → P} {u : P}
    (hk : podKind (Finset.univ.image c) = 1) (hu : IsMk (Finset.univ.image c) u) :
    podMeasure F c =
      n + 1 + ((Finset.univ.image c).filter (fun p => p 0 ≠ u 0)).card +
        (if u 1 < ystar (Finset.univ.image c) u then 1 else 0) := by
  have h0 : podKind (Finset.univ.image c) ≠ 0 := by omega
  have hm : ∃ v, IsMk (Finset.univ.image c) v := ⟨u, hu⟩
  rw [podMeasure, if_neg h0, dif_pos hm, IsMk_unique (choose_spec hm) hu]

/-- Reading a single move from `podMove`. If `c` is injective and `podMove F (Finset.univ.image c) = some (c m, d)`, then robot `i`'s target under `podRule` (East bit `true`) is `d` when `i = m` and `c i` (it stays put) otherwise; injectivity of `c` turns `c i = c m` into `i = m`. -/
theorem podM_read {F : Multiset P} {n : ℕ} {c : Fin n → P} {m : Fin n} {d : P}
    (hc : Function.Injective c)
    (hm : podMove F (Finset.univ.image c) = some (c m, d)) (i : Fin n) :
    tgt podRule F c i true = if i = m then d else c i := by
  change podDest F (Finset.univ.image c) (c i) = _
  rw [podDest_of_some hm]
  change (if c i = c m then d else c i) = _
  simp only [hc.eq_iff]

/-- An unfinished intermediate configuration of a single-move batch. Given that every robot's target in `c` is `d` for `m` and its own position otherwise (`hread`), and that `c'` is an intermediate configuration (`BatchInter podRule F c c'`: every robot on the segment to its target and some robot not yet on its target), every `i ≠ m` stays at `c i`, `c' m` lies on the segment from `c m` to `d`, and `c' m ≠ d` (the unfinished robot must be `m`). -/
theorem podM_batch {F : Multiset P} {n : ℕ} {c c' : Fin n → P} {m : Fin n} {d : P}
    (hread : ∀ i, tgt podRule F c i true = if i = m then d else c i)
    (hI : BatchInter podRule F c c') :
    (∀ i, i ≠ m → c' i = c i) ∧ c' m ∈ segment ℝ (c m) d ∧ c' m ≠ d := by
  have hstay : ∀ i, i ≠ m → c' i = c i := by
    intro i hi
    have hs := hI.1 i
    rw [hread i, if_neg hi] at hs
    rcases hs with ⟨a, b, _, _, hab, he⟩
    simpa only [← add_smul, hab, one_smul] using he.symm
  have htarget : tgt podRule F c m true = d := by
    rw [hread m, if_pos (show m = m from rfl)]
  refine ⟨hstay, ?_, ?_⟩
  · simpa only [htarget] using hI.1 m
  · obtain ⟨i, hi⟩ := hI.2
    have him : i = m := by
      by_contra hn
      apply hi
      rw [hread i, if_neg hn]
      exact hstay i hn
    subst i
    simpa only [htarget] using hi

/-- Coordinate form of a segment point. If `q ∈ segment ℝ r d`, then for some coefficient `a` with `0 ≤ a ≤ 1` every coordinate satisfies `q i = a * r i + (1 - a) * d i`; the endpoints are recovered as `a = 0 → q = d` and `a = 1 → q = r`. -/
theorem podM_segment_coeff {r d q : P} (h : q ∈ segment ℝ r d) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      (∀ i : Fin 2, q i = a * r i + (1 - a) * d i) ∧
      (a = 0 → q = d) ∧ (a = 1 → q = r) := by
  rcases h with ⟨a, b, ha, hb, hab, he⟩
  have hbe : b = 1 - a := by linarith
  refine ⟨a, ha, by linarith, ?_, ?_, ?_⟩
  · intro i
    rw [← he]
    have hcoord : (a • r + b • d) i = a * r i + b * d i := by
      simp
    rw [hcoord, hbe]
  · intro haz
    have hb1 : b = 1 := by linarith
    simpa [haz, hb1] using he.symm
  · intro hao
    have hb0 : b = 0 := by linarith
    simpa [hao, hb0] using he.symm

/-- Replacing one value of an injective configuration. If `c` is injective and `c' i = c i` for every `i ≠ m`, then the image of `c'` is the image of `c` with `c m` erased and `c' m` inserted. -/
theorem podM_replace_image {n : ℕ} {c c' : Fin n → P}
    (hc : Function.Injective c) (m : Fin n) (hstay : ∀ i, i ≠ m → c' i = c i) :
    Finset.univ.image c' = insert (c' m) ((Finset.univ.image c).erase (c m)) := by
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = m
    · exact Or.inl (congrArg c' hi)
    · exact Or.inr ⟨fun he => hi (hc ((hstay i hi).symm.trans he)), i, (hstay i hi).symm⟩
  · rintro (rfl | ⟨hn, i, hi⟩)
    · exact ⟨m, rfl⟩
    · have him : i ≠ m := fun e => hn (hi.symm.trans (congrArg c e))
      exact ⟨i, (hstay i him).trans hi⟩

/-- Injectivity is preserved by replacing one value when the new value is fresh. If `c` is injective, `c' i = c i` for every `i ≠ m`, and `c' m ∉ (Finset.univ.image c).erase (c m)`, then `c'` is injective: the only possible collision would involve `m`, and freshness rules it out. -/
theorem podM_replace_inj {n : ℕ} {c c' : Fin n → P}
    (hc : Function.Injective c) (m : Fin n) (hstay : ∀ i, i ≠ m → c' i = c i)
    (hfresh : c' m ∉ (Finset.univ.image c).erase (c m)) : Function.Injective c' := by
  have hsep (i : Fin n) (hi : i ≠ m) : c' m ≠ c' i := by
    intro he
    apply hfresh
    rw [he, hstay i hi]
    exact Finset.mem_erase.mpr
      ⟨fun e => hi (hc e), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  intro i j h
  by_cases hi : i = m
  · subst i
    by_contra hj
    exact hsep j (Ne.symm hj) h
  · by_cases hj : j = m
    · subst j
      exact (hsep i hi h.symm).elim
    · exact hc ((hstay i hi).symm.trans (h.trans (hstay j hj)))

/-- Targets are kept after one replacement. If `c'` is injective, `c' i = c i` for every `i ≠ m`, the targets in `c` are `d` at `m` and the position itself elsewhere (`hread`), and `podMove F (Finset.univ.image c') = some (c' m, d)` (the same mover and target in the new image), then every robot has the same `podRule` target (East bit `true`) in `c'` as in `c`. -/
theorem podM_keep_read {F : Multiset P} {n : ℕ} {c c' : Fin n → P} {m : Fin n} {d : P}
    (hc' : Function.Injective c') (hstay : ∀ i, i ≠ m → c' i = c i)
    (hread : ∀ i, tgt podRule F c i true = if i = m then d else c i)
    (hm : podMove F (Finset.univ.image c') = some (c' m, d)) (i : Fin n) :
    tgt podRule F c' i true = tgt podRule F c i true := by
  rw [podM_read hc' hm i, hread i]
  by_cases hi : i = m
  · simp only [if_pos hi]
  · simp only [if_neg hi, hstay i hi]

/-- Erasing a point that was not already present undoes the insertion: if `q ∉ S`, then `(insert q S).erase q = S`. -/
theorem podM_remove_inserted {S : Finset P} {q : P} (hq : q ∉ S) :
    (insert q S).erase q = S := by
  ext p
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hne, he | hp⟩
    · exact (hne he).elim
    · exact hp
  · intro hp
    exact ⟨fun e => hq (e ▸ hp), Or.inr hp⟩

/-- The width of a nonempty set is positive when it is nonzero: `wd S = xR S - xL S ≥ 0` since `xL S ≤ p 0 ≤ xR S` for any `p ∈ S`, so `wd S ≠ 0` forces `0 < wd S`. -/
theorem podM_width_pos {S : Finset P} (hS : S.Nonempty) (hw : wd S ≠ 0) :
    0 < wd S := by
  obtain ⟨p, hp⟩ := hS
  have hl : xL S ≤ p 0 := lo_le hp 0
  have hr : p 0 ≤ xR S := le_hi hp 0
  exact lt_of_le_of_ne (sub_nonneg.mpr (hl.trans hr)) (Ne.symm hw)

theorem podM_width_of_off {S : Finset P} {u r : P}
    (hu : u ∈ S) (hr : r ∈ S) (hne : r 0 ≠ u 0) : wd S ≠ 0 := by
  intro hw
  change xR S - xL S = 0 at hw
  have hlu : xL S ≤ u 0 := lo_le hu 0
  have hru : u 0 ≤ xR S := le_hi hu 0
  have hlr : xL S ≤ r 0 := lo_le hr 0
  have hrr : r 0 ≤ xR S := le_hi hr 0
  apply hne
  linarith

theorem podM_bounds {S T : Finset P} (hT : T.Nonempty)
    (h : ∀ p ∈ T, xL S ≤ p 0 ∧ p 0 ≤ xR S) : xL S ≤ xL T ∧ xR T ≤ xR S := by
  obtain ⟨l, hl, hel⟩ := exists_lo hT 0
  obtain ⟨r, hr, her⟩ := exists_hi hT 0
  change l 0 = xL T at hel
  change r 0 = xR T at her
  exact ⟨(h l hl).1.trans_eq hel, her.symm.trans_le (h r hr).2⟩

theorem podM_strict_marker {S : Finset P} {u : P} (hu : u ∈ S) (ht : OnTan S u)
    (hw : wd S ≠ 0) (hy : ∀ v ∈ S, v ≠ u → v 1 < u 1) : IsMk S u := by
  have hymax : yT S = u 1 := by
    refine le_antisymm ?_ (show u 1 ≤ yT S from le_hi hu 1)
    obtain ⟨p, hp, he⟩ := exists_hi ⟨u, hu⟩ 1
    have hp' : p 1 ≤ u 1 := by
      by_cases hpu : p = u
      · exact le_of_eq (congrArg (fun v : P => v 1) hpu)
      · exact (hy p hp hpu).le
    exact he.symm.trans_le hp'
  refine ⟨Finset.mem_filter.mpr ⟨hu, hymax.symm⟩, ht, ?_⟩
  intro hm
  have hne : mir (ax S) u ≠ u := by
    intro he
    have hx := congrArg (fun p : P => p 0) he
    simp only [mir, pt_apply0, ax] at hx
    apply hw
    change xR S - xL S = 0
    rcases ht with ht | ht <;> linarith
  exact (ne_of_lt (hy _ hm hne)) (pt_apply1 _ _)

theorem podM_lift_change {S : Finset P} {u q : P} (hu : IsMk S u) (hw : wd S ≠ 0)
    (hx : q 0 = u 0) (hy : u 1 ≤ q 1) :
    let T := insert q (S.erase u)
    q ∉ S.erase u ∧ wd T = wd S ∧ IsMk T q ∧ ystar T q = ystar S u ∧
      T.filter (fun p => p 0 ≠ q 0) = S.filter (fun p => p 0 ≠ u 0) := by
  have huS : u ∈ S := (Finset.mem_filter.mp hu.1).1
  dsimp only
  by_cases hqu : q = u
  · subst q
    rw [Finset.insert_erase huS]
    exact ⟨by simp, rfl, hu, rfl, rfl⟩
  let T := insert q (S.erase u)
  change q ∉ S.erase u ∧ wd T = wd S ∧ IsMk T q ∧ ystar T q = ystar S u ∧
    T.filter (fun p => p 0 ≠ q 0) = S.filter (fun p => p 0 ≠ u 0)
  have htop : u 1 = yT S := (Finset.mem_filter.mp hu.1).2
  have hlt : u 1 < q 1 := lt_of_le_of_ne hy (fun e => hqu (P_ext hx e.symm))
  have hqT : q ∈ T := Finset.mem_insert.mpr (Or.inl rfl)
  have hforward := podM_bounds (S := S) (T := T) ⟨q, hqT⟩ (by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [hx]
      exact ⟨lo_le huS 0, le_hi huS 0⟩
    · exact ⟨lo_le (Finset.mem_erase.mp hp).2 0, le_hi (Finset.mem_erase.mp hp).2 0⟩)
  have hback := podM_bounds (S := T) (T := S) ⟨u, huS⟩ (by
    intro p hp
    by_cases hpu : p = u
    · subst p
      rw [← hx]
      exact ⟨lo_le hqT 0, le_hi hqT 0⟩
    · have hpT : p ∈ T := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hpu, hp⟩))
      exact ⟨lo_le hpT 0, le_hi hpT 0⟩)
  have hL : xL T = xL S := le_antisymm hback.1 hforward.1
  have hR : xR T = xR S := le_antisymm hforward.2 hback.2
  have hwd : wd T = wd S := by unfold wd; rw [hL, hR]
  have hwT : wd T ≠ 0 := by rwa [hwd]
  have ht : OnTan T q := by simpa only [OnTan, hx, hL, hR] using hu.2.1
  have hfresh : q ∉ S.erase u := by
    intro h
    have hb : q 1 ≤ yT S := le_hi (Finset.mem_erase.mp h).2 1
    rw [← htop] at hb
    exact (not_lt_of_ge hb) hlt
  have hmk : IsMk T q := by
    apply podM_strict_marker hqT ht hwT
    intro p hp hpq
    have hpS := (Finset.mem_erase.mp ((Finset.mem_insert.mp hp).resolve_left hpq)).2
    have hb : p 1 ≤ yT S := le_hi hpS 1
    rw [← htop] at hb
    exact hb.trans_lt hlt
  have hstar : ystar T q = ystar S u := by
    unfold ystar
    rw [show T.erase q = S.erase u from podM_remove_inserted hfresh, hwd]
  refine ⟨hfresh, hwd, hmk, hstar, ?_⟩
  ext p
  simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, hx]
  constructor
  · rintro ⟨he | ⟨_, hp⟩, hn⟩
    · subst p
      exact (hn hx).elim
    · exact ⟨hp, hn⟩
  · rintro ⟨hp, hn⟩
    exact ⟨Or.inr ⟨fun e => hn (congrArg (fun v : P => v 0) e), hp⟩, hn⟩

theorem podM_exists_gather {S : Finset P} {u : P} (hu : u ∈ S) (hw : wd S ≠ 0) :
    ∃ r, IsGat S u r := by
  have hex : ∃ v ∈ S, v 0 ≠ u 0 := by
    by_contra hn
    obtain ⟨l, hl, hel⟩ := exists_lo ⟨u, hu⟩ 0
    obtain ⟨r, hr, her⟩ := exists_hi ⟨u, hu⟩ 0
    have hl0 : l 0 = u 0 := by
      by_contra hne
      exact hn ⟨l, hl, hne⟩
    have hr0 : r 0 = u 0 := by
      by_contra hne
      exact hn ⟨r, hr, hne⟩
    change l 0 = xL S at hel
    change r 0 = xR S at her
    apply hw
    change xR S - xL S = 0
    linarith
  obtain ⟨v, hv, hv0⟩ := hex
  let A := S.filter (fun p => p 0 ≠ u 0)
  have hA : A.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, hv0⟩⟩
  let D := A.inf' hA (fun p => |p 0 - u 0|)
  obtain ⟨w, hwA, hwD⟩ := A.exists_mem_eq_inf' hA (fun p => |p 0 - u 0|)
  let B := A.filter (fun p => |p 0 - u 0| = D)
  have hB : B.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hwA, hwD.symm⟩⟩
  obtain ⟨r, hrB, hrY⟩ := exists_hi hB 1
  obtain ⟨hrA, hrD⟩ := Finset.mem_filter.mp hrB
  obtain ⟨hrS, hr0⟩ := Finset.mem_filter.mp hrA
  refine ⟨r, hrS, hr0, ?_⟩
  intro p hp hp0
  have hpA : p ∈ A := Finset.mem_filter.mpr ⟨hp, hp0⟩
  have hpD : D ≤ |p 0 - u 0| := Finset.inf'_le (fun z => |z 0 - u 0|) hpA
  rcases lt_or_eq_of_le hpD with hlt | he
  · exact Or.inl (hrD.trans_lt hlt)
  · have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hpA, he.symm⟩
    exact Or.inr ⟨hrD.trans he, (le_hi hpB 1).trans_eq hrY.symm⟩

theorem podM_third {S : Finset P} {u r : P}
    (ho : Odd S.card) (hu : u ∈ S) (hr : r ∈ S) (hru : r ≠ u) :
    ∃ v ∈ S, v ≠ u ∧ v ≠ r := by
  by_contra h
  have he : S.erase u = {r} := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hpu, hp⟩
      by_contra hpr
      exact h ⟨p, hp, hpu, hpr⟩
    · rintro rfl
      exact ⟨hru, hr⟩
  have hc := Finset.card_erase_of_mem hu
  rw [he, Finset.card_singleton] at hc
  obtain ⟨k, hk⟩ := ho
  omega

theorem podM_gather_levels {S : Finset P} {u r : P} (hu : u ∈ S) (hw : wd S ≠ 0)
    (hr : IsGat S u r) (hy : ystar S u ≤ u 1) (ho : Odd S.card) :
    let d := pt (u 0) (2 * yB (S.erase r) - u 1)
    (∀ p ∈ S.erase r, d 1 < p 1) ∧ d 1 ≤ yT (S.erase u) := by
  have hru : r ≠ u := fun e => hr.2.1 (congrArg (fun p : P => p 0) e)
  obtain ⟨v, hv, hvu, hvr⟩ := podM_third ho hu hr.1 hru
  have ht : v 1 ≤ yT (S.erase u) := le_hi (Finset.mem_erase.mpr ⟨hvu, hv⟩) 1
  have hb : yB (S.erase r) ≤ v 1 := lo_le (Finset.mem_erase.mpr ⟨hvr, hv⟩) 1
  have hwpos := podM_width_pos ⟨u, hu⟩ hw
  unfold ystar at hy
  have hd : (pt (u 0) (2 * yB (S.erase r) - u 1)) 1 < yB (S.erase r) := by
    rw [pt_apply1]
    linarith
  exact ⟨fun _ hp => hd.trans_le (lo_le hp 1), hd.le.trans (hb.trans ht)⟩

theorem podM_gather_inter {S : Finset P} {u r q : P} {a : ℝ} (hr : IsGat S u r)
    (ha : 0 < a) (ha1 : a ≤ 1) (hx : q 0 = u 0 + a * (r 0 - u 0))
    (hstart : a = 1 → q = r) :
    q ∉ S.erase r ∧ IsGat (insert q (S.erase r)) u q := by
  by_cases he : a = 1
  · have hqr := hstart he
    subst q
    rw [Finset.insert_erase hr.1]
    exact ⟨by simp, hr⟩
  have hd : |q 0 - u 0| = a * |r 0 - u 0| := by
    rw [show q 0 - u 0 = a * (r 0 - u 0) by rw [hx]; ring, abs_mul, abs_of_pos ha]
  have hrpos : 0 < |r 0 - u 0| := abs_pos.mpr (sub_ne_zero.mpr hr.2.1)
  have hqpos : 0 < |q 0 - u 0| := hd.symm ▸ mul_pos ha hrpos
  have hq0 : q 0 ≠ u 0 := fun e => (abs_pos.mp hqpos) (sub_eq_zero.mpr e)
  have hlt : |q 0 - u 0| < |r 0 - u 0| := by
    rw [hd, ← one_mul |r 0 - u 0|]
    simpa only [one_mul] using mul_lt_mul_of_pos_right (lt_of_le_of_ne ha1 he) hrpos
  have hnear : ∀ p ∈ S, p 0 ≠ u 0 → |q 0 - u 0| < |p 0 - u 0| := by
    intro p hp hp0
    rcases hr.2.2 p hp hp0 with hp' | ⟨hp', _⟩
    · exact hlt.trans hp'
    · exact hlt.trans_le hp'.le
  refine ⟨?_, ⟨Finset.mem_insert.mpr (Or.inl rfl), hq0, ?_⟩⟩
  · intro hq
    exact (lt_irrefl _) (hnear q (Finset.mem_erase.mp hq).2 hq0)
  · intro p hp hp0
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (hnear p (Finset.mem_erase.mp hp).2 hp0)

theorem podM_gather_wide {S : Finset P} {u r q : P} {a : ℝ} (hu : IsMk S u)
    (hr : IsGat S u r) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : q 0 = u 0 + a * (r 0 - u 0)) (hqy : q 1 ≤ yT (S.erase u))
    (hy : ystar S u ≤ u 1) (hw : wd (insert q (S.erase r)) ≠ 0) :
    IsMk (insert q (S.erase r)) u ∧ ystar (insert q (S.erase r)) u ≤ ystar S u := by
  let T := insert q (S.erase r)
  change wd T ≠ 0 at hw
  have huS : u ∈ S := (Finset.mem_filter.mp hu.1).1
  have hur : u ≠ r := fun e => hr.2.1 (congrArg (fun p : P => p 0) e.symm)
  have huT : u ∈ T := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hur, huS⟩))
  have hb := podM_bounds (S := S) (T := T) ⟨u, huT⟩ (by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have hlu : xL S ≤ u 0 := lo_le huS 0
      have hru : u 0 ≤ xR S := le_hi huS 0
      have hlr : xL S ≤ r 0 := lo_le hr.1 0
      have hrr : r 0 ≤ xR S := le_hi hr.1 0
      rw [hx]
      constructor
      · nlinarith only [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hlu),
          mul_nonneg ha (sub_nonneg.mpr hlr)]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hru),
          mul_nonneg ha (sub_nonneg.mpr hrr)]
    · exact ⟨lo_le (Finset.mem_erase.mp hp).2 0, le_hi (Finset.mem_erase.mp hp).2 0⟩)
  have ht : OnTan T u := by
    rcases hu.2.1 with hl | hr'
    · exact Or.inl (le_antisymm (hl.trans_le hb.1) (lo_le huT 0))
    · exact Or.inr (le_antisymm (le_hi huT 0) (hb.2.trans_eq hr'.symm))
  have hwidth : wd T ≤ wd S := by unfold wd; linarith [hb.1, hb.2]
  have hcap : yT (T.erase u) ≤ yT (S.erase u) := by
    obtain ⟨p, hp, he⟩ := exists_hi (erase_ne hw u) 1
    change p 1 = yT (T.erase u) at he
    rw [← he]
    obtain ⟨hpu, hpT⟩ := Finset.mem_erase.mp hp
    rcases Finset.mem_insert.mp hpT with rfl | hp'
    · exact hqy
    · exact le_hi (Finset.mem_erase.mpr ⟨hpu, (Finset.mem_erase.mp hp').2⟩) 1
  have hstar : ystar T u ≤ ystar S u := add_le_add hcap hwidth
  refine ⟨podM_strict_marker huT ht hw ?_, hstar⟩
  intro p hp hpu
  have hpy : p 1 ≤ yT (T.erase u) := le_hi (Finset.mem_erase.mpr ⟨hpu, hp⟩) 1
  have hpos := podM_width_pos ⟨u, huT⟩ hw
  have htop : yT (T.erase u) + wd T ≤ u 1 := hstar.trans hy
  linarith

theorem podM_gather_filter {S : Finset P} {u r d : P} (hd : d 0 = u 0) :
    (insert d (S.erase r)).filter (fun p => p 0 ≠ u 0) =
      (S.filter (fun p => p 0 ≠ u 0)).erase r := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨he | ⟨hpr, hp⟩, hp0⟩
    · subst p
      exact (hp0 hd).elim
    · exact ⟨hpr, hp, hp0⟩
  · rintro ⟨hpr, hp, hp0⟩
    exact ⟨Or.inr ⟨hpr, hp⟩, hp0⟩

/-- **`keep`, class 1** (the marker rises, then the others join its axis): every unfinished intermediate configuration of
the batch is good and gives every robot its target in `c`. -/
theorem pod_keep_M (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 1) (c' : Fin n → P) (hI : BatchInter podRule F c c') :
    podGood c' ∧ ∀ i, tgt podRule F c' i true = tgt podRule F c i true := by
  let S := Finset.univ.image c
  change podKind S = 1 at hk
  obtain ⟨hw, u, hu⟩ := (podM_kind_one S).mp hk
  have huS : u ∈ S := (Finset.mem_filter.mp hu.1).1
  by_cases hy : u 1 < ystar S u
  · let d := pt (u 0) (ystar S u)
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp huS
    have hmove : podMove F S = some (c m, d) := by
      rw [hm]
      exact podM_lift_move F hw hu hy
    have hread := podM_read hc hmove
    obtain ⟨hstay, hseg, hne⟩ := podM_batch hread hI
    obtain ⟨a, ha, ha1, hcoord, hfinish, _⟩ := podM_segment_coeff hseg
    have hapos : 0 < a := lt_of_le_of_ne ha (fun e => hne (hfinish e.symm))
    have hx : c' m 0 = u 0 := by
      rw [hcoord, hm, show d 0 = u 0 from pt_apply0 _ _]
      ring
    have hylo : u 1 ≤ c' m 1 := by
      rw [hcoord, hm, show d 1 = ystar S u from pt_apply1 _ _]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hy.le)]
    have hyhi : c' m 1 < ystar S u := by
      rw [hcoord, hm, show d 1 = ystar S u from pt_apply1 _ _]
      nlinarith only [mul_pos hapos (sub_pos.mpr hy)]
    obtain ⟨hfresh, hwd, hmk, hstar, _⟩ := podM_lift_change hu hw hx hylo
    have hc' : Function.Injective c' := podM_replace_inj hc m hstay (by simpa only [hm] using hfresh)
    have hT : Finset.univ.image c' = insert (c' m) (S.erase u) := by
      rw [podM_replace_image hc m hstay, hm]
    rw [← hT] at hwd hmk hstar
    have hw' : wd (Finset.univ.image c') ≠ 0 := by rwa [hwd]
    have hk' := (podM_kind_one _).mpr ⟨hw', c' m, hmk⟩
    have hmove' := podM_lift_move F hw' hmk (by rwa [hstar])
    rw [hx, hstar] at hmove'
    exact ⟨⟨hc', by omega⟩, podM_keep_read hc' hstay hread hmove'⟩
  · have hy' := not_lt.mp hy
    have ho : Odd S.card := by
      change Odd (Finset.univ.image c).card
      rw [Finset.card_image_of_injective _ hc]
      simpa [hn] using hodd
    obtain ⟨r, hr⟩ := podM_exists_gather huS hw
    let d := pt (u 0) (2 * yB (S.erase r) - u 1)
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hr.1
    have hmove : podMove F S = some (c m, d) := by
      rw [hm]
      exact podM_gather_move F hw hu hy' hr
    have hread := podM_read hc hmove
    obtain ⟨hstay, hseg, hne⟩ := podM_batch hread hI
    obtain ⟨a, ha, ha1, hcoord, hfinish, hstart⟩ := podM_segment_coeff hseg
    have hapos : 0 < a := lt_of_le_of_ne ha (fun e => hne (hfinish e.symm))
    have hru : r ≠ u := fun e => hr.2.1 (congrArg (fun p : P => p 0) e)
    have hx : c' m 0 = u 0 + a * (r 0 - u 0) := by
      rw [hcoord, hm, show d 0 = u 0 from pt_apply0 _ _]
      ring
    have hry : r 1 ≤ yT (S.erase u) := le_hi (Finset.mem_erase.mpr ⟨hru, hr.1⟩) 1
    have hdy : d 1 ≤ yT (S.erase u) := (podM_gather_levels huS hw hr hy' ho).2
    have hqy : c' m 1 ≤ yT (S.erase u) := by
      rw [hcoord, hm]
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hry),
        mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hdy)]
    obtain ⟨hfresh, hg⟩ := podM_gather_inter hr hapos ha1 hx (fun e => (hstart e).trans hm)
    have huT : u ∈ insert (c' m) (S.erase r) :=
      Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨Ne.symm hru, huS⟩))
    have hw' := podM_width_of_off huT hg.1 hg.2.1
    obtain ⟨hmk, hstar⟩ := podM_gather_wide hu hr ha ha1 hx hqy hy' hw'
    have hErase := podM_remove_inserted hfresh
    have hc' : Function.Injective c' := podM_replace_inj hc m hstay (by simpa only [hm] using hfresh)
    have hT : Finset.univ.image c' = insert (c' m) (S.erase r) := by
      rw [podM_replace_image hc m hstay, hm]
    rw [← hT] at hw' hg hmk hstar hErase
    have hk' := (podM_kind_one _).mpr ⟨hw', u, hmk⟩
    have hmove' := podM_gather_move F hw' hmk (hstar.trans hy') hg
    rw [hErase] at hmove'
    exact ⟨⟨hc', by omega⟩, podM_keep_read hc' hstay hread hmove'⟩

/-- **`next`, class 1** (the marker rises, then the others join its axis): when the batch is done, the configuration is good and of
smaller measure. -/
theorem pod_next_M (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 1) (hmv : ∃ i, tgt podRule F c i true ≠ c i) :
    podGood (fun i => tgt podRule F c i true) ∧
      podMeasure F (fun i => tgt podRule F c i true) < podMeasure F c := by
  let S := Finset.univ.image c
  let c' := fun i => tgt podRule F c i true
  change podKind S = 1 at hk
  change podGood c' ∧ podMeasure F c' < podMeasure F c
  obtain ⟨hw, u, hu⟩ := (podM_kind_one S).mp hk
  have huS : u ∈ S := (Finset.mem_filter.mp hu.1).1
  have hmOld := podM_measure_one F hk hu
  by_cases hy : u 1 < ystar S u
  · let d := pt (u 0) (ystar S u)
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp huS
    have hmove : podMove F S = some (c m, d) := by
      rw [hm]
      exact podM_lift_move F hw hu hy
    have hread := podM_read hc hmove
    have hmd : c' m = d := by
      change tgt podRule F c m true = d
      rw [hread m, if_pos (show m = m from rfl)]
    have hstay (i : Fin n) (hi : i ≠ m) : c' i = c i := by
      simpa only [c', if_neg hi] using hread i
    have hd0 : d 0 = u 0 := pt_apply0 _ _
    have hd1 : d 1 = ystar S u := pt_apply1 _ _
    have hdy : u 1 ≤ d 1 := hd1.symm ▸ hy.le
    obtain ⟨hfresh, hwd, hmk, hstar, hfilter⟩ := podM_lift_change hu hw hd0 hdy
    have hc' : Function.Injective c' := podM_replace_inj hc m hstay (by
      simpa only [hmd, hm] using hfresh)
    have hT : Finset.univ.image c' = insert d (S.erase u) := by
      rw [podM_replace_image hc m hstay, hmd, hm]
    rw [← hT] at hwd hmk hstar hfilter
    have hw' : wd (Finset.univ.image c') ≠ 0 := by rwa [hwd]
    have hk' := (podM_kind_one _).mpr ⟨hw', d, hmk⟩
    have hmNew := podM_measure_one F hk' hmk
    have hno : ¬ d 1 < ystar (Finset.univ.image c') d := by rw [hstar, hd1]; exact lt_irrefl _
    refine ⟨⟨hc', by omega⟩, ?_⟩
    rw [hmNew, hmOld, hfilter, if_neg hno, if_pos hy]
    exact Nat.lt_succ_self (n + 1 + (S.filter (fun p => p 0 ≠ u 0)).card)
  · have hy' := not_lt.mp hy
    have ho : Odd S.card := by
      change Odd (Finset.univ.image c).card
      rw [Finset.card_image_of_injective _ hc]
      simpa [hn] using hodd
    obtain ⟨r, hr⟩ := podM_exists_gather huS hw
    let d := pt (u 0) (2 * yB (S.erase r) - u 1)
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hr.1
    have hmove : podMove F S = some (c m, d) := by
      rw [hm]
      exact podM_gather_move F hw hu hy' hr
    have hread := podM_read hc hmove
    have hmd : c' m = d := by
      change tgt podRule F c m true = d
      rw [hread m, if_pos (show m = m from rfl)]
    have hstay (i : Fin n) (hi : i ≠ m) : c' i = c i := by
      simpa only [c', if_neg hi] using hread i
    have hd0 : d 0 = u 0 := pt_apply0 _ _
    obtain ⟨hbelow, hdy⟩ := podM_gather_levels huS hw hr hy' ho
    have hfresh : d ∉ S.erase r := fun h => (lt_irrefl _) (hbelow d h)
    have hc' : Function.Injective c' := podM_replace_inj hc m hstay (by
      simpa only [hmd, hm] using hfresh)
    have hT : Finset.univ.image c' = insert d (S.erase r) := by
      rw [podM_replace_image hc m hstay, hmd, hm]
    by_cases hw' : wd (Finset.univ.image c') = 0
    · have hk' : podKind (Finset.univ.image c') = 0 := by simp [podKind, hw']
      have hcard : (Finset.univ.image c').card = n := by
        rw [Finset.card_image_of_injective _ hc']
        simp
      have hle : podMeasure F c' ≤ n := by
        rw [podMeasure, if_pos hk']
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hcard
      refine ⟨⟨hc', by omega⟩, ?_⟩
      rw [hmOld]
      omega
    · have hwT : wd (insert d (S.erase r)) ≠ 0 := by rwa [← hT]
      have hx : d 0 = u 0 + 0 * (r 0 - u 0) := by simpa only [zero_mul, add_zero] using hd0
      obtain ⟨hmk, hstar⟩ := podM_gather_wide hu hr le_rfl zero_le_one hx hdy hy' hwT
      have hfilter := podM_gather_filter (S := S) (r := r) hd0
      rw [← hT] at hmk hstar hfilter
      have hk' := (podM_kind_one _).mpr ⟨hw', u, hmk⟩
      have hmNew := podM_measure_one F hk' hmk
      have hrOff : r ∈ S.filter (fun p => p 0 ≠ u 0) := Finset.mem_filter.mpr ⟨hr.1, hr.2.1⟩
      have hpos : 0 < (S.filter (fun p => p 0 ≠ u 0)).card := Finset.card_pos.mpr ⟨r, hrOff⟩
      refine ⟨⟨hc', by omega⟩, ?_⟩
      rw [hmNew, hmOld, hfilter, Finset.card_erase_of_mem hrOff,
        if_neg (not_lt.mpr (hstar.trans hy')), if_neg hy]
      exact Nat.add_lt_add_left (Nat.sub_lt hpos Nat.zero_lt_one) (n + 1)

end Pod

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
