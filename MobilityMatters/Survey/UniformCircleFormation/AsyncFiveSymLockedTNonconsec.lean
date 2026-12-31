module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases

@[expose] public section

/-!
# Five robots in ASYNC, locked symmetric case: the two relocated points are not consecutive

Part of `five_link_sym_locked_guard` (hub #1322). Source: Flocchini2017Uniform, proof of
Theorem 5.4.3, pp. 73-75, with §4.1-4.2.

Proof: `cwNext T p = c` (clockwise gap θ/2 from `p`, every other point farther) and
`cwNext T p' = a` (gap θ/2 to `a`), both by `fc_next_eq` with the `mht_cw_ge`/`mht_cw_lt`
angle arithmetic; since `c ≠ p'` and `a ≠ p`, neither relocated point follows the other, and
`Consecutive` needs distinct points.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, symmetric locked case (pp. 74-75) | `fsl_T_nonconsec` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem fsl_T_nonconsec {o v a p c : P} {r θ : ℝ} (hr : 0 < r) (hv : v ≠ 0)
    (hao : dist a o = r) (hpo : dist p o = r) (hco : dist c o = r)
    (ha : reflect o v a = a) (hp : cw o a p = θ / 2) (hc : cw o a c = θ)
    (hc' : cw o a (reflect o v c) = 2 * Real.pi - θ)
    (hp' : cw o a (reflect o v p) = 2 * Real.pi - θ / 2)
    (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi)
    {T : Finset P} (hT : T = {a, p, c, reflect o v c, reflect o v p})
    (hcard : T.card = 5) (hval : IsValid T) (hcen : center T = o) (hrad : radius T = r) :
    ∀ x ∈ ({p, reflect o v p} : Finset P), ∀ y ∈ ({p, reflect o v p} : Finset P),
      ¬ Consecutive T x y := by
  have hC : ¬ IsCoRadial T := hval.2.1
  have h0 : cw o a a = 0 := fc_cw_self o a
  have hpi := Real.pi_pos
  have hap : a ≠ p := by
    intro h; have h1 := congrArg (cw o a) h; rw [h0, hp] at h1; linarith
  have hpc : p ≠ c := by
    intro h; have h1 := congrArg (cw o a) h; rw [hc, hp] at h1; linarith
  have hap' : a ≠ reflect o v p := by
    intro h; have h1 := congrArg (cw o a) h; rw [h0, hp'] at h1; linarith
  have hcp' : c ≠ reflect o v p := by
    intro h; have h1 := congrArg (cw o a) h; rw [hc, hp'] at h1; linarith
  have hnp : cwNext T p = c := by
    apply fc_next_eq hC
    · rw [hT]; simp [hpc.symm]
    · intro z hz
      rw [hcen]
      have hcp : cw o p c = θ / 2 := by
        rw [mht_cw_ge (e := a) (by rw [hp, hc]; linarith), hp, hc]; ring
      rw [hcp]
      rw [hT] at hz
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz
      obtain ⟨hzp, hz⟩ := hz
      rcases hz with h | h | h | h | h <;> rw [h]
      · rw [mht_cw_lt (e := a) (by rw [h0, hp]; linarith), h0, hp]; linarith
      · exact (hzp h).elim
      · rw [hcp]
      · rw [mht_cw_ge (e := a) (by rw [hp, hc']; linarith), hp, hc']; linarith
      · rw [mht_cw_ge (e := a) (by rw [hp, hp']; linarith), hp, hp']; linarith
  have hnp' : cwNext T (reflect o v p) = a := by
    apply fc_next_eq hC
    · rw [hT]; simp [hap']
    · intro z hz
      rw [hcen]
      have hpa : cw o (reflect o v p) a = θ / 2 := by
        rw [mht_cw_lt (e := a) (by rw [h0, hp']; linarith), h0, hp']; ring
      rw [hpa]
      rw [hT] at hz
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz
      obtain ⟨hzp, hz⟩ := hz
      rcases hz with h | h | h | h | h <;> rw [h]
      · rw [hpa]
      · rw [mht_cw_lt (e := a) (by rw [hp, hp']; linarith), hp, hp']; linarith
      · rw [mht_cw_lt (e := a) (by rw [hc, hp']; linarith), hc, hp']; linarith
      · rw [mht_cw_lt (e := a) (by rw [hc', hp']; linarith), hc', hp']; linarith
      · exact (hzp h).elim
  intro x hx y hy hcons
  obtain ⟨hxy, h⟩ := hcons
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at hxy h
  · exact hxy rfl
  · rw [hnp, hnp'] at h; rcases h with h | h
    · exact hcp' h
    · exact hap h
  · rw [hnp, hnp'] at h; rcases h with h | h
    · exact hap h
    · exact hcp' h
  · exact hxy rfl

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
