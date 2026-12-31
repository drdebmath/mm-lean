module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourEnd

@[expose] public section

/-!
# Uniform circle formation in ASYNC: two consecutive points outside an analogy class (Double-biangular)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.20 pp. 46-47 (the labelling
`(α, β, γ, β)` of a Double-biangular set, classes `{p_{4i}, p_{4i+1}}`, `{p_{4i+2}, p_{4i+3}}`).
Subtask of #1349.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.20 labelling: each class has two cw-consecutive points | `dbf_still_adj` | PROVED |

Proof: let `M` be the class of `z` and `A = α^(z)`. Period 4 makes `α^(cwSeq z k) = A.rotate k`
depend only on `k mod 4`, with four distinct rotations (`p4e_rot`, `dba_rot_ne`); Bi-periodicity
makes `A.reverse = A.rotate r` (as in `p4e_pal`). Equal `μ` forces equal or reversed `α`
(`dba_mu`), so `μ(cwSeq z a) = μ(cwSeq z b)` only if `a ≡ b` or `a ≡ r - b (mod 4)`. For even `r`
the residues `{0, 1, 2}` (`r = 0`) or `{0, 1, 3}` (`r = 2`) give three classes, against
`numClasses S = 2`; for odd `r` the residues `2, 3` (`r = 1`) or `1, 2` (`r = 3`) lie outside `M`.
Added import: AsyncPreRegularCoverPeriodicFourEnd (period-4 helpers `p4e_*`; it imports only
AsyncPreRegularCoverDefs and AsyncCirclePolyEdges). Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- With four distinct shifts, equal rotations have equal shifts modulo 4. -/
theorem dba_rot_ne {A : List ℝ} (h4 : A.rotate 4 = A) (h1 : A.rotate 1 ≠ A)
    (h2 : A.rotate 2 ≠ A) (h3 : A.rotate 3 ≠ A) {a b : ℕ} (h : A.rotate a = A.rotate b) :
    a % 4 = b % 4 := by
  rw [p4e_rot_mod h4 a, p4e_rot_mod h4 b] at h
  by_contra hne
  have ha := Nat.mod_lt a (show 0 < 4 by norm_num)
  have hb := Nat.mod_lt b (show 0 < 4 by norm_num)
  rcases le_total (a % 4) (b % 4) with hab | hab
  · have e := p4e_rot_cancel hab h
    have hd : b % 4 - a % 4 = 1 ∨ b % 4 - a % 4 = 2 ∨ b % 4 - a % 4 = 3 := by omega
    rcases hd with hd | hd | hd <;> rw [hd] at e
    · exact h1 e
    · exact h2 e
    · exact h3 e
  · have e := p4e_rot_cancel hab h.symm
    have hd : a % 4 - b % 4 = 1 ∨ a % 4 - b % 4 = 2 ∨ a % 4 - b % 4 = 3 := by omega
    rcases hd with hd | hd | hd <;> rw [hd] at e
    · exact h1 e
    · exact h2 e
    · exact h3 e

/-- Equal angle sequences `μ` come from equal or reversed sequences `α`. -/
theorem dba_mu {X Y : List ℝ} (h : min X X.reverse = min Y Y.reverse) :
    X = Y ∨ X = Y.reverse := by
  rcases min_choice X X.reverse with hx | hx <;>
    rcases min_choice Y Y.reverse with hy | hy <;> rw [hx, hy] at h
  · exact Or.inl h
  · exact Or.inr h
  · right
    rw [← h, List.reverse_reverse]
  · exact Or.inl (List.reverse_inj.1 h)

/-- In a Double-biangular set, the complement of an analogy class contains a point whose
clockwise successor is also outside the class. -/
theorem dbf_still_adj {S M : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hMS : M ⊆ S) (hMc : ∃ z ∈ S, M = analogyClass S z) :
    ∃ p ∈ S, p ∉ M ∧ cwNext S p ∉ M := by
  have _u := hMS
  have hD : IsDoubleBiangular S := by
    unfold ucfClass at h2
    split_ifs at h2 <;> first | assumption | omega
  obtain ⟨hB, hp, hnc⟩ := hD
  obtain ⟨z, hz, rfl⟩ := hMc
  obtain ⟨A, hAdef⟩ : ∃ A, alphaSeq S z = A := ⟨_, rfl⟩
  have hlen : A.length = S.card := by rw [← hAdef]; exact List.length_ofFn
  obtain ⟨h4, h1, h2', h3⟩ := p4e_rot hC hp hz
  rw [hAdef] at h4 h1 h2' h3
  have hn4 := p4e_per h5 hC hp
  -- Bi-periodicity: the reversed sequence is a rotation (as in `p4e_pal`)
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨z1, hz1, e1⟩ : ∃ z1 ∈ S, alphaSeq S z1 = alphaMin S := by
    have hm := Finset.min'_mem (S.image (alphaSeq S)) (hne.image _)
    obtain ⟨z1, hz1, e⟩ := Finset.mem_image.1 hm
    refine ⟨z1, hz1, ?_⟩
    rw [e, alphaMin, dite_eq_left hne]
  obtain ⟨z2, hz2, e2⟩ : ∃ z2 ∈ S, betaSeq S z2 = betaMin S := by
    have hm := Finset.min'_mem (S.image (betaSeq S)) (hne.image _)
    obtain ⟨z2, hz2, e⟩ := Finset.mem_image.1 hm
    refine ⟨z2, hz2, ?_⟩
    rw [e, betaMin, dite_eq_left hne]
  have e12 : (alphaSeq S z2).reverse = alphaSeq S z1 := by
    have := hB.2
    rw [← e1, ← e2] at this
    exact this.symm
  obtain ⟨i1, -, rfl⟩ := p4e_seq_surj hC hz hz1
  obtain ⟨i2, hi2, rfl⟩ := p4e_seq_surj hC hz hz2
  rw [p4e_alpha_rot hC hz, p4e_alpha_rot hC hz, hAdef, List.reverse_rotate, hlen] at e12
  have hk : S.card - i2 % S.card ≤ S.card := Nat.sub_le _ _
  have hrevj : A.reverse = A.rotate (i1 + (S.card - (S.card - i2 % S.card))) := by
    have e3 := congrArg (fun L : List ℝ => L.rotate (S.card - (S.card - i2 % S.card))) e12
    simp only [List.rotate_rotate] at e3
    rw [Nat.add_sub_cancel' hk] at e3
    rw [← e3]
    have hl' : A.reverse.length = S.card := by rw [List.length_reverse, hlen]
    conv_lhs => rw [← List.rotate_length A.reverse]
    rw [hl']
  obtain ⟨j, hj⟩ : ∃ j, i1 + (S.card - (S.card - i2 % S.card)) = j := ⟨_, rfl⟩
  rw [hj, p4e_rot_mod h4 j] at hrevj
  obtain ⟨r, hr⟩ : ∃ r, j % 4 = r := ⟨_, rfl⟩
  rw [hr] at hrevj
  have hr4 : r < 4 := by rw [← hr]; exact Nat.mod_lt _ (by norm_num)
  -- residues of equal `μ`
  have hal : ∀ a, alphaSeq S (cwSeq S z a) = A.rotate a := fun a => by
    rw [p4e_alpha_rot hC hz, hAdef]
  have hrevrot : ∀ a, (A.rotate a).reverse = A.rotate (r + (S.card - a % S.card)) := by
    intro a
    rw [List.reverse_rotate, hrevj, List.rotate_rotate, hlen]
  have hkey : ∀ a b, b < S.card → mu S (cwSeq S z a) = mu S (cwSeq S z b) →
      a % 4 = b % 4 ∨ a % 4 = (r + (S.card - b)) % 4 := by
    intro a b hb h
    unfold mu betaSeq at h
    rw [hal, hal] at h
    rcases dba_mu h with e | e
    · exact Or.inl (dba_rot_ne h4 h1 h2' h3 e)
    · rw [hrevrot, Nat.mod_eq_of_lt hb] at e
      exact Or.inr (dba_rot_ne h4 h1 h2' h3 e)
  have hdist : ∀ a b, b < S.card → ¬ (a % 4 = b % 4 ∨ a % 4 = (r + (S.card - b)) % 4) →
      mu S (cwSeq S z a) ≠ mu S (cwSeq S z b) := fun a b hb hn he => hn (hkey a b hb he)
  have hthree : ∀ a b c, mu S (cwSeq S z a) ≠ mu S (cwSeq S z b) →
      mu S (cwSeq S z a) ≠ mu S (cwSeq S z c) → mu S (cwSeq S z b) ≠ mu S (cwSeq S z c) →
      False := by
    intro a b c hab hac hbc
    have hsub : ({mu S (cwSeq S z a), mu S (cwSeq S z b), mu S (cwSeq S z c)} :
        Finset (List ℝ)) ⊆ S.image (mu S) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (fc_seq_mem hz _)
    have hc3 : ({mu S (cwSeq S z a), mu S (cwSeq S z b), mu S (cwSeq S z c)} :
        Finset (List ℝ)).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, hab, hac, hbc, rfl⟩
    have hle := Finset.card_le_card hsub
    unfold numClasses at hnc
    omega
  have hout : ∀ a, ¬ (a % 4 = 0 % 4 ∨ a % 4 = (r + (S.card - 0)) % 4) →
      cwSeq S z a ∉ analogyClass S z := by
    intro a ha hm
    exact hdist a 0 (by omega) ha (Finset.mem_filter.1 hm).2
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr' with rfl | rfl | rfl | rfl
  · exact (hthree 2 1 0 (hdist 2 1 (by omega) (by omega)) (hdist 2 0 (by omega) (by omega))
      (hdist 1 0 (by omega) (by omega))).elim
  · refine ⟨cwSeq S z 2, fc_seq_mem hz 2, hout 2 (by omega), ?_⟩
    rw [← fc_seq_succ]
    exact hout 3 (by omega)
  · exact (hthree 3 1 0 (hdist 3 1 (by omega) (by omega)) (hdist 3 0 (by omega) (by omega))
      (hdist 1 0 (by omega) (by omega))).elim
  · refine ⟨cwSeq S z 1, fc_seq_mem hz 1, hout 1 (by omega), ?_⟩
    rw [← fc_seq_succ]
    exact hout 2 (by omega)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
