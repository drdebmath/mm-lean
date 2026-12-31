module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB1Sym

@[expose] public section

/-!
# Two least-distance robots of C never face each other across a gap

Subtask of hub task 3027 (FlocchiniTeams/SetUpFixedB1SymTarget.lean), [Flocchini2013Ring]
Lemmas 3.1–3.5, pp. 10–13: type B1, blocks of size ≥ 3, not a single leader.

Proof (`b1t_core`). Let `j` be the last robot of its block, `j1 = j + 1` the first of the next one,
both least-distance robots of `C`, with mirrors `D` behind `j` and `D` ahead of `j1`. Then
`2 (gap j + D) = 0`; `gap j + D = 0` would make `mirror j = j + 1`, so `n` is even and `k` odd.
On indices the reflection is `i ↦ c - i (mod k)`; put `X = c - 2 j`, so `mirror j - j = X` and
`X ≠ 1` (`j ∈ C`). The links give `c ≡ 2 j + 1 (mod s)`. The first robot `r0 = j - (s - 1)` of
the block of `j` is in `C` unless `X = 1 - 2 s`; the last robot `r1 = j + s` of the block of `j1`
is in `C` unless `X = 2 s + 1`. If both are excluded, `2 X = 2`. Otherwise the minimality of
`D` gives `D ≤ ‖2E - D‖` with `E = (s - 1) dmin` (both `r0` and `r1` have that mirror
distance), hence `D ≤ E`; the mirror of `j1` is then a robot of the block of `j1` (the nodes
between them are empty), and the index pattern forces it to be `r1`, so `D = E`, `X = s + 1`,
and the mirror of `j` is `r0`, `X = 1 - s`: again `2 X = 2`. As `k` is odd, `X = 1`, a
contradiction.

| Source item | Lean | Status |
|---|---|---|
| Two least-distance robots of C never face each other across a gap | `b1t_no_facing` | PROVED (`#print axioms`: propext, Classical.choice, Quot.sound) |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- `b1t_no_facing` for a counting function `cnt` with at most one robot per node. -/
theorem b1t_core (n k : ℕ) [NeZero n] (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (cnt : ZMod n → ℕ) (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x : ℕ, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1) (hK : kk n g = k) (hB : kind n g = .B1)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) (h2 : bsize n g 0 ≠ 2)
    (j j1 : ℕ) (hj : j < kk n g) (hj1 : (j + 1) % kk n g = j1)
    (hl : link n g j = false)
    (hC : b1sC n g j = true)
    (hmin : ∀ i < kk n g, b1sC n g i = true → b1sDist n g j ≤ b1sDist n g i)
    (hC1 : b1sC n g j1 = true)
    (hmin1 : ∀ i < kk n g, b1sC n g i = true → b1sDist n g j1 ≤ b1sDist n g i)
    (hδ : ((axis n g : ℕ) : ZMod n) - 2 * ((pj n g j : ℕ) : ZMod n) =
      -((b1sDist n g j : ℕ) : ZMod n))
    (hδ1 : ((axis n g : ℕ) : ZMod n) - 2 * ((pj n g j1 : ℕ) : ZMod n) =
      ((b1sDist n g j1 : ℕ) : ZMod n)) : False := by
  have hn : 0 < n := by omega
  have hK0 : 0 < kk n g := by omega
  have hK2 : 2 ≤ kk n g := by omega
  have : NeZero (kk n g) := ⟨by omega⟩
  have hbs := b1s_kind n g hB
  obtain ⟨hiso0, -⟩ : (∀ i < kk n g, isolated n g i = false) ∧
      ∃ j0 < kk n g, leading n g j0 = false := by
    unfold kind at hB
    split_ifs at hB with c1 c2 c3
    refine ⟨fun i hi => ?_, ?_⟩
    · cases h : isolated n g i
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨i, by simp [robots, hi], h⟩) c1
    · obtain ⟨j, hj, hj'⟩ := List.any_eq_true.mp c2
      exact ⟨j, by simpa [robots] using hj, by simpa using hj'⟩
  have hiso : ∀ u, link n g (u + kk n g - 1) = false → link n g u = true := by
    intro u hu
    have h := hiso0 (u % kk n g) (Nat.mod_lt _ hK0)
    have e1 : link n g (u % kk n g) = link n g u := b1s_link_congr n g _ _ (Nat.mod_mod _ _)
    have e2 : link n g (u % kk n g + kk n g - 1) = link n g (u + kk n g - 1) :=
      b1s_link_congr n g _ _ (b1s_mod_pred _ _ hK0)
    unfold isolated at h
    rw [e1, e2, hu] at h
    simpa using h
  -- the reflection
  obtain ⟨i₁, i₂, hi₁, hi₂, hne, hv⟩ := b1s_two_leaders n g hK0 hL
  have hpne : ((pj n g i₁ : ℕ) : ZMod n) ≠ pj n g i₂ := fun e =>
    hne (b1s_pj_inj n g hK0 _ _ hi₁ hi₂ (b1s_natCast_inj (pj_occupied n g hK0 i₁).1
      (pj_occupied n g hK0 i₂).1 e))
  have hr := b1s_refl n k hc cnt hsum g hg h1 _ _ hpne hv
  have hax := b1s_axis n k hc cnt hsum g hg _ (Nat.mod_lt _ hn) hr
  generalize (pj n g i₁ + pj n g i₂) % n = a0 at hr hax
  rw [hax] at hδ hδ1
  have hmir := b1s_mirror n g cnt hg hK0 a0 hax hr
  have hstep := b1y_mirror_step n g cnt hg hK2 a0 hax hr
  have hphi : ∀ i : ℕ, ((mirror n g i : ℕ) : ZMod (kk n g)) =
      ((mirror n g 0 : ℕ) : ZMod (kk n g)) - i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h := congrArg (fun z : ℕ => (z : ZMod (kk n g))) (hstep i).1
      simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one] at h
      rw [Nat.cast_succ]
      linear_combination h + ih
  generalize ((mirror n g 0 : ℕ) : ZMod (kk n g)) = cc at hphi
  have hdist : ∀ i, b1sDist n g i = b1sNrm ((a0 : ZMod n) - 2 * (pj n g i : ZMod n)) := by
    intro i
    have hm1 := (pj_occupied n g hK0 (mirror n g i)).1
    have hp1 := (pj_occupied n g hK0 i).1
    unfold b1sDist b1sNrm
    rw [b1s_subval n _ _ hm1 hp1, b1s_subval n _ _ hp1 hm1, (hmir i).2]
    congr 2 <;> ring
  -- the link pattern after the broken link `j`
  obtain ⟨hs2, hsK, hpat⟩ := b1y_pattern n g hK0 (bsize n g 0) j hl hiso hbs
  generalize bsize n g 0 = s at hs2 hsK hpat h2 hbs
  have hs3 : 3 ≤ s := by omega
  have hsle : s ≤ kk n g := Nat.le_of_dvd hK0 hsK
  let ψ := ZMod.castHom hsK (ZMod s)
  have hψn : ∀ m : ℕ, ψ (m : ZMod (kk n g)) = (m : ZMod s) := fun m => map_natCast ψ m
  have hs0 : ((s : ℕ) : ZMod s) = 0 := ZMod.natCast_self s
  have hKs : ((kk n g : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hsK
  have hne1 : (1 : ZMod s) ≠ 0 := by
    intro h
    have : ((1 : ℕ) : ZMod s) = 0 := by rw [Nat.cast_one]; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hne2 : (2 : ZMod s) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod s) = 0 := by rw [Nat.cast_ofNat]; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hsmall : ∀ u : ℕ, u + 1 < s → (u : ZMod s) + 1 ≠ 0 := by
    intro u hu h
    have : ((u + 1 : ℕ) : ZMod s) = 0 := by push_cast; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have hcs : ∀ x : ℕ, ((x % kk n g : ℕ) : ZMod s) = (x : ZMod s) := by
    intro x; rw [← hψn, ← hψn, ZMod.natCast_mod]
  have hlk : ∀ x : ℕ, link n g x = false ↔ (x : ZMod s) = (j : ZMod s) := by
    intro x
    obtain ⟨t, ht⟩ : ∃ t, t = ((x : ZMod (kk n g)) - ((j + 1 : ℕ) : ZMod (kk n g))).val :=
      ⟨_, rfl⟩
    have htz : ((t : ℕ) : ZMod (kk n g)) =
        (x : ZMod (kk n g)) - ((j + 1 : ℕ) : ZMod (kk n g)) := by
      rw [ht, ZMod.natCast_zmod_val]
    have hxt : ((j + 1 + t : ℕ) : ZMod (kk n g)) = x := by
      rw [Nat.cast_add, htz]; ring
    rw [← b1y_link_z n g _ _ hxt, hpat t]
    have hts : ((t : ℕ) : ZMod s) = (x : ZMod s) - j - 1 := by
      have := congrArg ψ htz
      rw [hψn, map_sub, hψn, hψn] at this
      rw [this]; push_cast; ring
    constructor
    · intro h
      have h' := (ZMod.natCast_eq_zero_iff (t + 1) s).mpr (Nat.dvd_of_mod_eq_zero h)
      push_cast at h'
      rw [hts] at h'
      linear_combination h'
    · intro h
      apply Nat.mod_eq_zero_of_dvd
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hts, h]; ring
  have hlinkT : ∀ x : ℕ, (x : ZMod s) ≠ j → link n g x = true := by
    intro x hx
    cases h : link n g x with
    | true => rfl
    | false => exact absurd ((hlk x).mp h) hx
  have hblock : ∀ u, u + 1 < s → link n g (j + 1 + u) = true := by
    intro u hu; apply hlinkT; push_cast; intro h; apply hsmall u hu; linear_combination h
  have hgapd : ∀ i, link n g i = true → gap n g i = dmin n g := by
    intro i h; simpa [link] using h
  have hchain : ∀ b m, (∀ u < m, link n g (b + u) = true) → ∀ u ≤ m,
      ((pj n g (b + u) : ℕ) : ZMod n) = pj n g b + u * dmin n g := by
    intro b m h u hu
    induction u with
    | zero => simp
    | succ u ih =>
      rw [← add_assoc, b1s_pj_succ n g hK0, ih (by omega), hgapd _ (h u (by omega))]
      push_cast; ring
  have hψc : ψ cc = 2 * (j : ZMod s) + 1 := by
    have hlm : link n g (mirror n g (j + 1)) = false := by
      unfold link; rw [(hstep j).2]; exact hl
    have h3 := (hlk _).mp hlm
    have h4 := congrArg ψ (hphi (j + 1))
    rw [hψn, map_sub, hψn, h3] at h4
    push_cast at h4
    linear_combination -h4
  -- positions
  have hocc : ∀ i, cnt (pj n g i : ZMod n) ≠ 0 := by
    intro i; have := (pj_occupied n g hK0 i).2; rw [hg] at this; omega
  have hidx : ∀ u v : ℕ, ((pj n g u : ℕ) : ZMod n) = pj n g v →
      (u : ZMod (kk n g)) = v := by
    intro u v h
    have e := b1s_natCast_inj (pj_occupied n g hK0 u).1 (pj_occupied n g hK0 v).1 h
    rw [b1s_pj_congr n g u (u % kk n g) (Nat.mod_mod _ _).symm,
      b1s_pj_congr n g v (v % kk n g) (Nat.mod_mod _ _).symm] at e
    have := b1s_pj_inj n g hK0 _ _ (Nat.mod_lt _ hK0) (Nat.mod_lt _ hK0) e
    exact (ZMod.natCast_eq_natCast_iff' u v _).mpr this
  have hj1K : j1 < kk n g := by rw [← hj1]; exact Nat.mod_lt _ hK0
  have hpj1 : pj n g j1 = pj n g (j + 1) := by
    rw [← hj1]; exact b1s_pj_congr n g _ _ (Nat.mod_mod _ _)
  have hj1Z : ((j1 : ℕ) : ZMod (kk n g)) = ((j + 1 : ℕ) : ZMod (kk n g)) := by
    rw [← hj1, ZMod.natCast_mod]
  have hD1 : b1sDist n g j1 = b1sDist n g j := le_antisymm (hmin1 j hj hC) (hmin j1 hj1K hC1)
  rw [hD1, hpj1] at hδ1
  set D := b1sDist n g j with hDdef
  have hDn : D < n := by
    rw [hDdef]; unfold b1sDist; exact lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ hn)
  have hP1 : ((pj n g (j + 1) : ℕ) : ZMod n) = pj n g j + gap n g j := b1s_pj_succ n g hK0 j
  have hmj : ((pj n g (mirror n g j) : ℕ) : ZMod n) = pj n g j - D := by
    rw [(hmir j).2]; linear_combination hδ
  have hmj1 : ((pj n g (mirror n g j1) : ℕ) : ZMod n) = pj n g (j + 1) + D := by
    rw [(hmir j1).2, hpj1]; linear_combination hδ1
  set X : ZMod (kk n g) := cc - 2 * (j : ZMod (kk n g)) with hXdef
  have hMj : ((mirror n g j : ℕ) : ZMod (kk n g)) - j = X := by rw [hphi, hXdef]; ring
  have hCj := hC
  simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq] at hCj
  have hX1 : X ≠ 1 := by
    intro hx
    apply hCj.1.2
    have e : ((mirror n g j + kk n g - j : ℕ) : ZMod (kk n g)) = ((1 : ℕ) : ZMod (kk n g)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, Nat.cast_one]
      linear_combination hMj.trans hx
    rw [ZMod.natCast_eq_natCast_iff'] at e
    rw [e, Nat.mod_eq_of_lt (by omega)]
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · exfalso; apply hCj.1.1.2
      have e := hidx _ _ (show ((pj n g (mirror n g j) : ℕ) : ZMod n) = pj n g j by
        rw [hmj, h]; simp)
      exact b1s_natCast_inj (hmir j).1 hj e
    · exact h
  have hGD : 2 * ((gap n g j : ZMod n) + (D : ZMod n)) = 0 := by
    linear_combination hδ - hδ1 - 2 * hP1
  -- `n` is even, so `k` is odd
  rcases b1s_two_mul _ hGD with h0 | h0
  · apply hX1
    have e := hidx _ _ (show ((pj n g (mirror n g j) : ℕ) : ZMod n) = pj n g (j + 1) by
      rw [hmj, hP1]; linear_combination -h0)
    rw [← hMj, e]; push_cast; ring
  have h2n : 2 ∣ n := ⟨_, h0⟩
  have hcop : Nat.Coprime 2 (kk n g) := by rw [hK]; exact Nat.Coprime.coprime_dvd_left h2n hc
  have hhalf : ∀ y : ZMod (kk n g), 2 * y = 0 → y = 0 := by
    intro y hy
    have e : ((2 * y.val : ℕ) : ZMod (kk n g)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hy
    rw [ZMod.natCast_eq_zero_iff] at e
    have := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm e)
    rwa [ZMod.natCast_zmod_val] at this
  have hfin : 2 * X = 2 → False := fun h =>
    hX1 (by have := hhalf (X - 1) (by linear_combination h); linear_combination this)
  -- the blocks around the gap
  set E := (s - 1) * dmin n g with hEdef
  have hd0 : 0 < dmin n g := b1s_dmin_pos n g hn hK2
  have hE0 : 0 < E := Nat.mul_pos (by omega) hd0
  have hEd : E = dmin n g * (s - 1) := by rw [hEdef, mul_comm]
  have hpos1 : ∀ u ≤ s - 1, ((pj n g (j + 1 + u) : ℕ) : ZMod n) =
      pj n g (j + 1) + u * dmin n g :=
    hchain (j + 1) (s - 1) (fun u hu => hblock u (by omega))
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = j + kk n g + 1 - s := ⟨_, rfl⟩
  have hr0blk : ∀ u, u + 1 < s → link n g (r0 + u) = true := by
    intro u hu; apply hlinkT
    rw [hr0, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rw [hKs, hs0]
    intro h; apply hsmall u hu; linear_combination h
  have hpr0 : ((pj n g r0 : ℕ) : ZMod n) = pj n g j - E := by
    have := hchain r0 (s - 1) (fun u hu => hr0blk u (by omega)) (s - 1) le_rfl
    rw [show r0 + (s - 1) = j + kk n g by omega, b1s_pj_addK] at this
    rw [this, hEdef, Nat.cast_mul]; ring
  -- the first robot `r0` of the block of `j`
  have hr0C : X + 2 * (s : ZMod (kk n g)) - 2 ≠ -1 →
      D ≤ b1sNrm (2 * (E : ZMod n) - (D : ZMod n)) := by
    intro hx
    set r0' := r0 % kk n g with hr0'
    have hr0'K : r0' < kk n g := Nat.mod_lt _ hK0
    have hr0Z : ((r0' : ℕ) : ZMod (kk n g)) = j + 1 - s := by
      rw [hr0', ZMod.natCast_mod, hr0, Nat.cast_sub (by omega)]
      simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self]; ring
    have hr0s : ((r0' : ℕ) : ZMod s) = j + 1 := by
      rw [hr0', hcs, hr0, Nat.cast_sub (by omega)]
      simp only [Nat.cast_add, Nat.cast_one, hKs, hs0]; ring
    have hbd : link n g r0' ≠ link n g (r0' + kk n g - 1) := by
      have a : link n g r0' = true :=
        hlinkT _ (by rw [hr0s]; intro h; apply hne1; linear_combination h)
      have b : link n g (r0' + kk n g - 1) = false := by
        rw [hlk, Nat.cast_sub (by omega), Nat.cast_add, hr0s, hKs]; push_cast; ring
      rw [a, b]; simp
    have hdiff : ((mirror n g r0' : ℕ) : ZMod (kk n g)) - r0' =
        X + 2 * (s : ZMod (kk n g)) - 2 := by
      rw [hphi, hr0Z, hXdef]; ring
    have hψd : ψ (X + 2 * (s : ZMod (kk n g)) - 2) = -1 := by
      rw [hXdef]; simp only [map_sub, map_add, map_mul, map_ofNat, map_natCast, hψc, hs0]; ring
    have hCr0 : b1sC n g r0' = true := by
      refine b1y_C n g r0' hr0'K (hmir r0').1 hbd ?_ ?_ ?_ <;> rw [hdiff]
      · intro h; rw [h, map_zero] at hψd; exact hne1 (by linear_combination hψd)
      · intro h; rw [h, map_one] at hψd; exact hne2 (by linear_combination hψd)
      · exact hx
    have := hmin r0' hr0'K hCr0
    rw [hdist, b1s_pj_congr n g r0' r0 (Nat.mod_mod _ _), hpr0,
      show (a0 : ZMod n) - 2 * (((pj n g j : ℕ) : ZMod n) - (E : ZMod n)) =
          2 * (E : ZMod n) - (D : ZMod n) by
        linear_combination hδ] at this
    exact this
  -- the last robot `r1` of the block of `j1`
  have hr1C : X - 2 * (s : ZMod (kk n g)) ≠ 1 →
      D ≤ b1sNrm (2 * (E : ZMod n) - (D : ZMod n)) := by
    intro hx
    set r1' := (j + s) % kk n g with hr1'
    have hr1'K : r1' < kk n g := Nat.mod_lt _ hK0
    have hr1Z : ((r1' : ℕ) : ZMod (kk n g)) = j + s := by
      rw [hr1', ZMod.natCast_mod, Nat.cast_add]
    have hr1s : ((r1' : ℕ) : ZMod s) = j := by
      rw [hr1', hcs, Nat.cast_add, hs0, add_zero]
    have hbd : link n g r1' ≠ link n g (r1' + kk n g - 1) := by
      have a : link n g r1' = false := (hlk _).mpr hr1s
      have b : link n g (r1' + kk n g - 1) = true := hlinkT _ (by
        rw [Nat.cast_sub (by omega), Nat.cast_add, hr1s, hKs]; push_cast
        intro h; apply hne1; linear_combination -h)
      rw [a, b]; simp
    have hdiff : ((mirror n g r1' : ℕ) : ZMod (kk n g)) - r1' =
        X - 2 * (s : ZMod (kk n g)) := by
      rw [hphi, hr1Z, hXdef]; ring
    have hψd : ψ (X - 2 * (s : ZMod (kk n g))) = 1 := by
      rw [hXdef]; simp only [map_sub, map_mul, map_ofNat, map_natCast, hψc, hs0]; ring
    have hCr1 : b1sC n g r1' = true := by
      refine b1y_C n g r1' hr1'K (hmir r1').1 hbd ?_ ?_ ?_ <;> rw [hdiff]
      · intro h; rw [h, map_zero] at hψd; exact hne1 hψd.symm
      · exact hx
      · intro h; rw [h, map_neg, map_one] at hψd; exact hne2 (by linear_combination -hψd)
    have := hmin r1' hr1'K hCr1
    have hp : ((pj n g r1' : ℕ) : ZMod n) = pj n g (j + 1) + E := by
      rw [b1s_pj_congr n g r1' (j + 1 + (s - 1))
          (by rw [hr1', Nat.mod_mod, show j + 1 + (s - 1) = j + s by omega]),
        hpos1 (s - 1) le_rfl, hEdef, Nat.cast_mul]
    rw [hdist, hp, show (a0 : ZMod n) - 2 * (((pj n g (j + 1) : ℕ) : ZMod n) + (E : ZMod n)) =
        -(2 * (E : ZMod n) - (D : ZMod n)) by linear_combination hδ1, b1s_nrm_neg] at this
    exact this
  -- both shapes give the same index offset
  have hcaseA : D ≤ b1sNrm (2 * (E : ZMod n) - (D : ZMod n)) → 2 * X = 2 := by
    intro hDE
    have hDleE : D ≤ E := by
      rcases Nat.lt_or_ge E D with hlt | hle
      · exfalso
        rcases le_or_gt (2 * E) D with h | h
        · have e : 2 * (E : ZMod n) - (D : ZMod n) = -((D - 2 * E : ℕ) : ZMod n) := by
            rw [Nat.cast_sub h]; push_cast; ring
          have := b1s_nrm_le (D - 2 * E) (by omega) _ (Or.inr e)
          omega
        · have e : 2 * (E : ZMod n) - (D : ZMod n) = ((2 * E - D : ℕ) : ZMod n) := by
            rw [Nat.cast_sub h.le]; push_cast; ring
          have := b1s_nrm_le (2 * E - D) (by omega) _ (Or.inl e)
          omega
      · exact hle
    have hdm := Nat.div_add_mod D (dmin n g)
    obtain ⟨q, hq⟩ : ∃ q, q = D / dmin n g := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = D % dmin n g := ⟨_, rfl⟩
    rw [← hq, ← hr] at hdm
    have hrlt : r < dmin n g := by rw [hr]; exact Nat.mod_lt _ hd0
    have hrz : r = 0 := by
      by_contra hrne
      have hqs : q + 1 < s := by
        have h3 : dmin n g * q < dmin n g * (s - 1) := by
          have : 0 < r := Nat.pos_of_ne_zero hrne
          linarith
        have := Nat.lt_of_mul_lt_mul_left h3
        omega
      have hlq := hblock q hqs
      have hemp := between_empty n g (j + 1 + q) r (Nat.pos_of_ne_zero hrne)
        (by rw [hgapd _ hlq]; exact hrlt)
      rw [hg, b1s_fw_cast, hpos1 q (by omega)] at hemp
      apply hocc (mirror n g j1)
      rw [hmj1, ← hdm]
      convert hemp using 2
      push_cast; ring
    rw [hrz, add_zero] at hdm
    have hqs : q ≤ s - 1 := by
      have : dmin n g * q ≤ dmin n g * (s - 1) := by linarith
      exact Nat.le_of_mul_le_mul_left this hd0
    have hm := hidx _ _ (show ((pj n g (mirror n g j1) : ℕ) : ZMod n) = pj n g (j + 1 + q) by
      rw [hmj1, hpos1 q hqs, ← hdm]; push_cast; ring)
    rw [hphi, hj1Z] at hm
    have hq1 : q + 1 = s := by
      have h5 := congrArg ψ hm
      simp only [map_sub, map_natCast, hψc] at h5
      push_cast at h5
      have h6 : ((q + 1 : ℕ) : ZMod s) = 0 := by push_cast; linear_combination -h5
      rw [ZMod.natCast_eq_zero_iff] at h6
      have := Nat.le_of_dvd (by omega) h6
      omega
    have hXa : X = (s : ZMod (kk n g)) + 1 := by
      have hqs' : ((q : ℕ) : ZMod (kk n g)) + 1 = s := by rw [← hq1]; push_cast; ring
      rw [hXdef]; push_cast at hm; linear_combination hm + hqs'
    have hDE' : D = E := by rw [← hdm, hEd, show s - 1 = q by omega]
    have hmr := hidx _ _ (show ((pj n g (mirror n g j) : ℕ) : ZMod n) = pj n g r0 by
      rw [hmj, hpr0, hDE'])
    rw [hphi, hr0, Nat.cast_sub (by omega)] at hmr
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hmr
    have hXb : X = 1 - (s : ZMod (kk n g)) := by rw [hXdef]; linear_combination hmr
    linear_combination hXa + hXb
  apply hfin
  by_cases hb0 : X + 2 * (s : ZMod (kk n g)) - 2 = -1
  · by_cases hb1 : X - 2 * (s : ZMod (kk n g)) = 1
    · linear_combination hb0 + hb1
    · exact hcaseA (hr1C hb1)
  · exact hcaseA (hr0C hb0)

/-- Two least-distance robots of `C` never face each other across the gap after a block. -/
theorem b1t_no_facing
    (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2)
    (j j1 : ℕ) (hj : j < kk n (cfgOf c)) (hj1 : (j + 1) % kk n (cfgOf c) = j1)
    (hl : link n (cfgOf c) j = false)
    (hC : b1sC n (cfgOf c) j = true)
    (hmin : ∀ i < kk n (cfgOf c), b1sC n (cfgOf c) i = true →
      b1sDist n (cfgOf c) j ≤ b1sDist n (cfgOf c) i)
    (hC1 : b1sC n (cfgOf c) j1 = true)
    (hmin1 : ∀ i < kk n (cfgOf c), b1sC n (cfgOf c) i = true →
      b1sDist n (cfgOf c) j1 ≤ b1sDist n (cfgOf c) i)
    (hδ : ((axis n (cfgOf c) : ℕ) : ZMod n) - 2 * ((pj n (cfgOf c) j : ℕ) : ZMod n) =
      -((b1sDist n (cfgOf c) j : ℕ) : ZMod n))
    (hδ1 : ((axis n (cfgOf c) : ℕ) : ZMod n) - 2 * ((pj n (cfgOf c) j1 : ℕ) : ZMod n) =
      ((b1sDist n (cfgOf c) j1 : ℕ) : ZMod n)) : False := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hsum : ∑ y : ZMod n, ringCount c y = k := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun j _ => Finset.mem_univ (c j))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have h1 : ∀ y : ZMod n, ringCount c y ≤ 1 := by
    intro y
    have := hfree y.val (ZMod.val_lt y)
    unfold cfgOf at this
    rwa [ZMod.natCast_zmod_val] at this
  exact b1t_core n k hk hkn hc (ringCount c) hsum (cfgOf c) (fun _ => rfl) h1
    (kk_cfgOf n k hn c hfree) hB hL h2 j j1 hj hj1 hl hC hmin hC1 hmin1 hδ hδ1

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
