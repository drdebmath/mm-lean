module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFslaNext

@[expose] public section

/-!
# Five robots in ASYNC, locked symmetric case: a locked symmetric five-point set has b on its target and c off it

Part of `five_link_sym_locked_guard` (hub #1322). Source: Flocchini2017Uniform, proof of
Theorem 5.4.3, pp. 73-75, with §4.1-4.2.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, symmetric locked case (pp. 74-75) | `fsl_locked_angles` | PROVED |
| helper: the same, for the points `a, b, c, c', b'` named apart from the axis | `fsla_core` | PROVED |
| helper: the clockwise angle sequence of a five-point cycle | `fsla_alpha5` | PROVED |
| helper: equality of five-element lists | `fsla_list5` | PROVED |
| helper: clockwise successors read from angles at a fixed point | `fsla_next` (now in `Shared/DupFslaNext`), `fsla_next_wrap` | PROVED |
| helper: a sector condition read from angles at a fixed point | `fsla_sector` | PROVED |
| helper: the footprint of a point of `SEC` is the point | `fsla_foot` | PROVED |

Proof. The clockwise order from `a` is `a, b, c, c', b'` with gaps `β, θ-β, 2π-2θ, θ-β, β`, all
below `π`, so the five angle sequences are the five rotations of that word, and the
counterclockwise sequence of each point is the clockwise sequence of its mirror image. If
`β ≠ 2π/5` the word has no nontrivial rotational period, so `A` is Aperiodic and, the set of
sequences being closed under reversal, Bi-aperiodic; the analogy class of `b` is `{b, b'}`. It is
not a consecutive pair (`a` lies between `b'` and `b`), so it is movable
(`lcl_bi_nonmovable_shape`, Prop. 4.1.18); both points reach their targets and `b` is not
satisfied, so `{b, b'}` is improvable, contradicting the lock. Hence `β = 2π/5`. If moreover
`θ = 4π/5`, all angle sequences coincide, so `A` has a single analogy class, again contradicting
the lock.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise angle sequence of a point of a five-point set, given its clockwise cycle. -/
theorem fsla_alpha5 {S : Finset P} (hcard : S.card = 5) {x0 x1 x2 x3 x4 : P}
    (h0 : cwNext S x0 = x1) (h1 : cwNext S x1 = x2) (h2 : cwNext S x2 = x3)
    (h3 : cwNext S x3 = x4) (h4 : cwNext S x4 = x0) :
    alphaSeq S x0 =
      [theta S x0 x1, theta S x1 x2, theta S x2 x3, theta S x3 x4, theta S x4 x0] := by
  unfold alphaSeq
  rw [List.ofFn_congr hcard]
  simp [List.ofFn_succ, cwSeq, Function.iterate_succ_apply', h0, h1, h2, h3, h4]

/-- Equality of five-element lists, componentwise. -/
theorem fsla_list5 {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℝ} :
    [a1, a2, a3, a4, a5] = [b1, b2, b3, b4, b5] ↔
      a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 := by
  simp

/-- The point `y` with the largest clockwise angle at `e` has `e` as clockwise successor. -/
theorem fsla_next_wrap {S : Finset P} (hC : ¬ IsCoRadial S) {e y : P} (he : e ∈ S)
    (hy : y ∈ S) (hpos : 0 < cw (center S) e y)
    (hmax : ∀ z ∈ S, cw (center S) e z ≤ cw (center S) e y) : cwNext S y = e := by
  have hey : e ≠ y := by
    rintro rfl
    rw [fc_cw_self] at hpos
    exact lt_irrefl _ hpos
  refine fc_next_eq hC (Finset.mem_erase.2 ⟨hey, he⟩) (fun z hz => ?_)
  obtain ⟨hzy, hzS⟩ := Finset.mem_erase.1 hz
  have hz0 : cw (center S) e e < cw (center S) e y := by rw [fc_cw_self]; exact hpos
  rw [mht_cw_lt hz0, fc_cw_self]
  rcases (hmax z hzS).lt_or_eq with h | h
  · rw [mht_cw_lt h]
    linarith [(fc_cw_mem (center S) e z).1]
  · exact absurd (fc_theta_inj hC hzS hy h) hzy

/-- A sector condition read from the clockwise angles at a fixed point `a`. -/
theorem fsla_sector {o a x q : P} {E : Finset P} (hxq : cw o a x ≤ cw o a q)
    (h : ∀ e ∈ E, cw o a q < cw o a e ∨ cw o a e < cw o a x) :
    ∀ e ∈ E, cw o x q < cw o x e := by
  intro e he
  rw [mht_cw_ge hxq]
  rcases h e he with h1 | h1
  · rw [mht_cw_ge (hxq.trans h1.le)]
    linarith
  · rw [mht_cw_lt h1]
    linarith [(fc_cw_mem o a q).2, (fc_cw_mem o a e).1]

/-- The footprint of a point of `SEC` is the point itself. -/
theorem fsla_foot {S : Finset P} (hr : 0 < radius S) {x : P} (hx : OnSEC S x) : foot S x = x := by
  unfold foot
  rw [show dist x (center S) = radius S from hx, div_self hr.ne', one_smul]
  abel

/-- `fsl_locked_angles` for five named points `a, b, c, c', b'` of the set. -/
theorem fsla_core {A : Finset P} (hcard : A.card = 5) (hS : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) {a b c c' b' : P} {β θ : ℝ}
    (hA : A = {a, b, c, c', b'})
    (hb : cw (center A) a b = β) (hc : cw (center A) a c = θ)
    (hc' : cw (center A) a c' = 2 * Real.pi - θ)
    (hb' : cw (center A) a b' = 2 * Real.pi - β)
    (hβ : 0 < β) (hβθ : β < θ) (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi)
    (htb : cw (center A) a (target A b) = 2 * Real.pi / 5)
    (htb' : cw (center A) a (target A b') = 8 * Real.pi / 5)
    (hl : IsLocked A) :
    β = 2 * Real.pi / 5 ∧ θ ≠ 4 * Real.pi / 5 := by
  have hpi := Real.pi_pos
  have hr := ft_radius_pos hS
  have hC := hS.2.1
  have ha0 : cw (center A) a a = 0 := fc_cw_self _ _
  have haA : a ∈ A := by rw [hA]; simp
  have hbA : b ∈ A := by rw [hA]; simp
  have hcA : c ∈ A := by rw [hA]; simp
  have hc'A : c' ∈ A := by rw [hA]; simp
  have hb'A : b' ∈ A := by rw [hA]; simp
  have hmem : ∀ x ∈ A, x = a ∨ x = b ∨ x = c ∨ x = c' ∨ x = b' := by
    intro x hx
    rw [hA] at hx
    simpa using hx
  have hne : ∀ x y : P, cw (center A) a x ≠ cw (center A) a y → x ≠ y :=
    fun x y h e => h (by rw [e])
  have hab : a ≠ b := hne _ _ (by rw [ha0, hb]; intro h; linarith)
  have hab' : a ≠ b' := hne _ _ (by rw [ha0, hb']; intro h; linarith)
  have hcb : c ≠ b := hne _ _ (by rw [hc, hb]; intro h; linarith)
  have hcb' : c ≠ b' := hne _ _ (by rw [hc, hb']; intro h; linarith)
  have hc'b : c' ≠ b := hne _ _ (by rw [hc', hb]; intro h; linarith)
  have hc'b' : c' ≠ b' := hne _ _ (by rw [hc', hb']; intro h; linarith)
  have hbb' : b ≠ b' := hne _ _ (by rw [hb, hb']; intro h; linarith)
  -- the clockwise cycle `a, b, c, c', b'`
  have hnA : cwNext A a = b := fsla_next hC haA hbA (by rw [ha0, hb]; exact hβ) (by
    intro z hz h
    rcases hmem z hz with e | e | e | e | e <;> rw [e] at h ⊢ <;>
      simp only [ha0, hb, hc, hc', hb'] at h ⊢ <;> linarith)
  have hnB : cwNext A b = c := fsla_next hC hbA hcA (by rw [hb, hc]; exact hβθ) (by
    intro z hz h
    rcases hmem z hz with e | e | e | e | e <;> rw [e] at h ⊢ <;>
      simp only [ha0, hb, hc, hc', hb'] at h ⊢ <;> linarith)
  have hnC : cwNext A c = c' := fsla_next hC hcA hc'A (by rw [hc, hc']; linarith) (by
    intro z hz h
    rcases hmem z hz with e | e | e | e | e <;> rw [e] at h ⊢ <;>
      simp only [ha0, hb, hc, hc', hb'] at h ⊢ <;> linarith)
  have hnC' : cwNext A c' = b' := fsla_next hC hc'A hb'A (by rw [hc', hb']; linarith) (by
    intro z hz h
    rcases hmem z hz with e | e | e | e | e <;> rw [e] at h ⊢ <;>
      simp only [ha0, hb, hc, hc', hb'] at h ⊢ <;> linarith)
  have hnB' : cwNext A b' = a := fsla_next_wrap hC haA hb'A (by rw [hb']; linarith) (by
    intro z hz
    rcases hmem z hz with e | e | e | e | e <;> rw [e] <;>
      simp only [ha0, hb, hc, hc', hb'] <;> linarith)
  -- the gaps
  have hne0 : ∀ x ∈ A, x ≠ center A := fun x hx => fc_sec_ne hr (hsec x hx)
  have tab : theta A a b = β := by
    rw [mlg_theta_eq_cw A (hne0 a haA) (hne0 b hbA) (by rw [hb]; linarith), hb]
  have tbc : theta A b c = θ - β := by
    have h := mht_cw_ge (c := center A) (e := a) (p := b) (q := c) (by rw [hb, hc]; linarith)
    rw [hb, hc] at h
    have h2 := mlg_theta_eq_cw A (hne0 b hbA) (hne0 c hcA) (by rw [h]; linarith)
    linarith
  have tcc : theta A c c' = 2 * Real.pi - 2 * θ := by
    have h := mht_cw_ge (c := center A) (e := a) (p := c) (q := c') (by rw [hc, hc']; linarith)
    rw [hc, hc'] at h
    have h2 := mlg_theta_eq_cw A (hne0 c hcA) (hne0 c' hc'A) (by rw [h]; linarith)
    linarith
  have tcb : theta A c' b' = θ - β := by
    have h := mht_cw_ge (c := center A) (e := a) (p := c') (q := b') (by rw [hc', hb']; linarith)
    rw [hc', hb'] at h
    have h2 := mlg_theta_eq_cw A (hne0 c' hc'A) (hne0 b' hb'A) (by rw [h]; linarith)
    linarith
  have tba : theta A b' a = β := by
    have h := mht_cw_lt (c := center A) (e := a) (p := b') (q := a) (by rw [ha0, hb']; linarith)
    rw [ha0, hb'] at h
    have h2 := mlg_theta_eq_cw A (hne0 b' hb'A) (hne0 a haA) (by rw [h]; linarith)
    linarith
  -- the angle sequences
  have hαa : alphaSeq A a = [β, θ - β, 2 * Real.pi - 2 * θ, θ - β, β] := by
    rw [fsla_alpha5 hcard hnA hnB hnC hnC' hnB', tab, tbc, tcc, tcb, tba]
  have hαb : alphaSeq A b = [θ - β, 2 * Real.pi - 2 * θ, θ - β, β, β] := by
    rw [fsla_alpha5 hcard hnB hnC hnC' hnB' hnA, tab, tbc, tcc, tcb, tba]
  have hαc : alphaSeq A c = [2 * Real.pi - 2 * θ, θ - β, β, β, θ - β] := by
    rw [fsla_alpha5 hcard hnC hnC' hnB' hnA hnB, tab, tbc, tcc, tcb, tba]
  have hαc' : alphaSeq A c' = [θ - β, β, β, θ - β, 2 * Real.pi - 2 * θ] := by
    rw [fsla_alpha5 hcard hnC' hnB' hnA hnB hnC, tab, tbc, tcc, tcb, tba]
  have hαb' : alphaSeq A b' = [β, β, θ - β, 2 * Real.pi - 2 * θ, θ - β] := by
    rw [fsla_alpha5 hcard hnB' hnA hnB hnC hnC', tab, tbc, tcc, tcb, tba]
  have hβa : betaSeq A a = alphaSeq A a := by rw [betaSeq, hαa]; rfl
  have hβb : betaSeq A b = alphaSeq A b' := by rw [betaSeq, hαb, hαb']; rfl
  have hβc : betaSeq A c = alphaSeq A c' := by rw [betaSeq, hαc, hαc']; rfl
  have hβc' : betaSeq A c' = alphaSeq A c := by rw [betaSeq, hαc, hαc']; rfl
  have hβb' : betaSeq A b' = alphaSeq A b := by rw [betaSeq, hαb, hαb']; rfl
  have hβ5 : β = 2 * Real.pi / 5 := by
    by_contra hreg
    have hinj : ∀ x ∈ A, ∀ y ∈ A, alphaSeq A x = alphaSeq A y → x = y := by
      intro x hx y hy h
      rcases hmem x hx with ex | ex | ex | ex | ex <;>
        rcases hmem y hy with ey | ey | ey | ey | ey <;> rw [ex, ey] at h ⊢ <;>
        first
        | rfl
        | (exfalso
           simp only [hαa, hαb, hαc, hαc', hαb'] at h
           obtain ⟨h1, h2, h3, h4, h5⟩ := fsla_list5.1 h
           exact hreg (by linarith))
    -- Bi-aperiodic
    have hAp : IsAperiodic A := by
      show (A.image (alphaSeq A)).card = A.card
      exact Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)
    have himg : A.image (betaSeq A) = A.image (alphaSeq A) := by
      ext L
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hmem x hx with e | e | e | e | e <;> rw [e]
        · exact ⟨a, haA, hβa.symm⟩
        · exact ⟨b', hb'A, hβb.symm⟩
        · exact ⟨c', hc'A, hβc.symm⟩
        · exact ⟨c, hcA, hβc'.symm⟩
        · exact ⟨b, hbA, hβb'.symm⟩
      · rintro ⟨x, hx, rfl⟩
        rcases hmem x hx with e | e | e | e | e <;> rw [e]
        · exact ⟨a, haA, hβa⟩
        · exact ⟨b', hb'A, hβb'⟩
        · exact ⟨c', hc'A, hβc'⟩
        · exact ⟨c, hcA, hβc⟩
        · exact ⟨b, hbA, hβb⟩
    have hBi : IsBiAperiodic A := by
      refine ⟨hAp, ?_⟩
      have hne : A.Nonempty := ⟨a, haA⟩
      unfold alphaMin betaMin
      simp only [hne, ↓reduceDIte]
      congr 1
      exact himg.symm
    -- the analogy class of `b`
    have hmuA : mu A a = alphaSeq A a := by unfold mu; rw [hβa, min_self]
    have hmuB : mu A b = min (alphaSeq A b) (alphaSeq A b') := by unfold mu; rw [hβb]
    have hmuB' : mu A b' = min (alphaSeq A b') (alphaSeq A b) := by unfold mu; rw [hβb']
    have hmuC : mu A c = min (alphaSeq A c) (alphaSeq A c') := by unfold mu; rw [hβc]
    have hmuC' : mu A c' = min (alphaSeq A c') (alphaSeq A c) := by unfold mu; rw [hβc']
    have hclass : analogyClass A b = {b, b'} := by
      ext y
      simp only [analogyClass, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hmu⟩
        rcases hmem y hy with e | e | e | e | e <;> rw [e] at hmu ⊢
        · exfalso
          rw [hmuA, hmuB] at hmu
          rcases min_choice (alphaSeq A b) (alphaSeq A b') with h | h <;> rw [h] at hmu
          · exact hab (hinj _ haA _ hbA hmu)
          · exact hab' (hinj _ haA _ hb'A hmu)
        · exact Or.inl rfl
        · exfalso
          rw [hmuC, hmuB] at hmu
          rcases min_choice (alphaSeq A c) (alphaSeq A c') with h | h <;> rw [h] at hmu <;>
            rcases min_choice (alphaSeq A b) (alphaSeq A b') with h' | h' <;> rw [h'] at hmu <;>
            exact absurd (hinj _ (by assumption) _ (by assumption) hmu) (by assumption)
        · exfalso
          rw [hmuC', hmuB] at hmu
          rcases min_choice (alphaSeq A c') (alphaSeq A c) with h | h <;> rw [h] at hmu <;>
            rcases min_choice (alphaSeq A b) (alphaSeq A b') with h' | h' <;> rw [h'] at hmu <;>
            exact absurd (hinj _ (by assumption) _ (by assumption) hmu) (by assumption)
        · exact Or.inr rfl
      · rintro (e | e) <;> rw [e]
        · exact ⟨hbA, rfl⟩
        · exact ⟨hb'A, by rw [hmuB', hmuB, min_comm]⟩
    -- `{b, b'}` is movable: it is not a consecutive pair
    have hmov : IsMovable A {b, b'} := by
      rw [← hclass]
      by_contra hnm
      obtain ⟨hshape, -⟩ := lcl_bi_nonmovable_shape hS hsec hBi hbA hnm
      rw [hclass] at hshape
      rcases hshape with h | ⟨y, -, hcon, h⟩
      · have hm : b' ∈ ({b} : Finset P) := by rw [← h]; simp
        exact hbb' (Finset.mem_singleton.1 hm).symm
      · have hm : b' ∈ ({b, y} : Finset P) := by rw [← h]; simp
        rcases Finset.mem_insert.1 hm with e | e
        · exact hbb' e.symm
        · rw [Finset.mem_singleton] at e
          rw [← e] at hcon
          rcases hcon.2 with e2 | e2
          · rw [hnB] at e2
            exact hcb' e2
          · rw [hnB'] at e2
            exact hab e2
    -- `b` is not satisfied
    have hunsat : ¬ Satisfied A b := by
      intro h
      unfold Satisfied at h
      rw [fsla_foot hr (hsec b hbA)] at h
      have h2 := congrArg (cw (center A) a) h
      rw [hb, htb] at h2
      exact hreg h2
    -- both points reach their targets
    have hrb : Reachable A b (target A b) := by
      unfold Reachable SameSector
      by_cases hle : β ≤ 2 * Real.pi / 5
      · left
        refine fsla_sector (a := a) (by rw [hb, htb]; exact hle) ?_
        intro e he
        obtain ⟨hne, heA⟩ := Finset.mem_erase.1 he
        rcases hmem e heA with h | h | h | h | h <;> rw [h] at hne ⊢ <;>
          simp only [ha0, hb, hc, hc', hb', htb] <;>
          first | exact absurd rfl hne | (left; linarith) | (right; linarith)
      · right
        refine fsla_sector (a := a) (by rw [hb, htb]; linarith) ?_
        intro e he
        obtain ⟨hne, heA⟩ := Finset.mem_erase.1 he
        rcases hmem e heA with h | h | h | h | h <;> rw [h] at hne ⊢ <;>
          simp only [ha0, hb, hc, hc', hb', htb] <;>
          first | exact absurd rfl hne | (left; linarith) | (right; linarith)
    have hrb' : Reachable A b' (target A b') := by
      unfold Reachable SameSector
      by_cases hle : β ≤ 2 * Real.pi / 5
      · right
        refine fsla_sector (a := a) (by rw [hb', htb']; linarith) ?_
        intro e he
        obtain ⟨hne, heA⟩ := Finset.mem_erase.1 he
        rcases hmem e heA with h | h | h | h | h <;> rw [h] at hne ⊢ <;>
          simp only [ha0, hb, hc, hc', hb', htb'] <;>
          first | exact absurd rfl hne | (left; linarith) | (right; linarith)
      · left
        refine fsla_sector (a := a) (by rw [hb', htb']; linarith) ?_
        intro e he
        obtain ⟨hne, heA⟩ := Finset.mem_erase.1 he
        rcases hmem e heA with h | h | h | h | h <;> rw [h] at hne ⊢ <;>
          simp only [ha0, hb, hc, hc', hb', htb'] <;>
          first | exact absurd rfl hne | (left; linarith) | (right; linarith)
    refine hl.2 ⟨{b, b'}, hmov, ⟨b, by simp, hunsat⟩, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with e | e
    · rw [e]
      exact hrb
    · rw [Finset.mem_singleton.1 e]
      exact hrb'
  refine ⟨hβ5, fun hθ5 => ?_⟩
  -- a regular pentagon: one analogy class
  have hall : ∀ x ∈ A, alphaSeq A x = alphaSeq A a := by
    intro x hx
    rcases hmem x hx with e | e | e | e | e <;> rw [e, hαa] <;>
      simp only [hαb, hαc, hαc', hαb'] <;> rw [fsla_list5] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hmu : ∀ x ∈ A, mu A x = mu A a := by
    intro x hx
    unfold mu betaSeq
    rw [hall x hx]
  have h1 := hl.1
  have h2 : numClasses A ≤ 1 := by
    unfold numClasses
    refine Finset.card_le_one.2 ?_
    intro u hu w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
    rw [hmu x hx, hmu y hy]
  omega

theorem fsl_locked_angles {A : Finset P} (hcard : A.card = 5) (hS : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) {v : P} (hv : IsAxis A v) {a b c : P} {β θ : ℝ}
    (hA : A = {a, b, c, reflect (center A) v c, reflect (center A) v b})
    (ha : reflect (center A) v a = a)
    (hb : cw (center A) a b = β) (hc : cw (center A) a c = θ)
    (hc' : cw (center A) a (reflect (center A) v c) = 2 * Real.pi - θ)
    (hb' : cw (center A) a (reflect (center A) v b) = 2 * Real.pi - β)
    (hβ : 0 < β) (hβθ : β < θ) (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi)
    (hta : target A a = a) (hton : ∀ x ∈ A, OnSEC A (target A x))
    (htb : cw (center A) a (target A b) = 2 * Real.pi / 5)
    (htc : cw (center A) a (target A c) = 4 * Real.pi / 5)
    (htc' : cw (center A) a (target A (reflect (center A) v c)) = 6 * Real.pi / 5)
    (htb' : cw (center A) a (target A (reflect (center A) v b)) = 8 * Real.pi / 5)
    (hl : IsLocked A) :
    β = 2 * Real.pi / 5 ∧ θ ≠ 4 * Real.pi / 5 := by
  exact fsla_core hcard hS hsec hA hb hc hc' hb' hβ hβθ hθ1 hθ2 htb htb' hl

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
