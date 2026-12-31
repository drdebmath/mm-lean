module

public import MobilityMatters.Assemble.UniformDeployment

@[expose] public section

/-!
# Uniform deployment is impossible on 1-interval connected rings when `k ∣ n`

Theorem 1 of [Shibata2022Almost], in the model of `Assemble/UniformDeployment.lean`: on a
1-interval connected ring, if `k` divides `n` (and `2 ≤ k < n`), **no** algorithm deploys
the agents uniformly from a start that is not already uniform -- whatever the algorithm, the
agents' knowledge of `n` and `k`, their memory, chirality, multiplicity detection and
tokens.

The argument is the paper's. Take the run `R` with no missing edge (synchronous); if it
does not succeed we are done. Otherwise let `t` be the last step in which some agent `a`
changes node, from `p` to `p' = p ± 1`. In the final configuration the agents are `n/k ≥ 2`
apart, so no other agent is on `p` or `p'` from step `t + 1` on, and no other agent crosses
the edge `p – p'` in step `t`. In the run `R'` the adversary removes, from step `t` on, the
edge `a` tries to cross. Every other agent sees exactly what it sees in `R` (its node, the
agents there, the tokens there, whether it was blocked) and behaves as in `R`, so it stays
where it ends in `R`; `a` is blocked forever on `p`. The configuration of `R'` from step
`t + 1` on has `a` one edge away from its place in a configuration whose gaps are all `n/k`,
so it is never uniform (`not_uniform_update`), and `R'` never meets the goal.

The theorem holds for every timing (the synchronous schedule is fair) and every direction.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.Impossibility

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment

/-! ## The engine, field by field -/

section Engine

variable (alg : UAlgorithm) (dir : Direction)

theorem next_pos {n k : ℕ} (home : Fin k → ZMod n) (act : Fin k → Bool) (miss : Option (ZMod n))
    (c : Conf n k (Fin (alg.states n k))) (i : Fin k) :
    (c.next alg dir n k home act miss).pos i =
      if (act i && !alg.halted n k (c.st i)) = true then
        moveResult dir miss (c.pos i) (alg.step n k (c.st i) (viewOf home c i)).2
      else c.pos i := rfl

theorem next_st {n k : ℕ} (home : Fin k → ZMod n) (act : Fin k → Bool) (miss : Option (ZMod n))
    (c : Conf n k (Fin (alg.states n k))) (i : Fin k) :
    (c.next alg dir n k home act miss).st i =
      if (act i && !alg.halted n k (c.st i)) = true then
        (alg.step n k (c.st i) (viewOf home c i)).1
      else c.st i := rfl

theorem next_blocked {n k : ℕ} (home : Fin k → ZMod n) (act : Fin k → Bool)
    (miss : Option (ZMod n)) (c : Conf n k (Fin (alg.states n k))) (i : Fin k) :
    (c.next alg dir n k home act miss).blocked i =
      if (act i && !alg.halted n k (c.st i)) = true then
        decide ((alg.step n k (c.st i) (viewOf home c i)).2 ≠ .stay ∧
          moveResult dir miss (c.pos i) (alg.step n k (c.st i) (viewOf home c i)).2 = c.pos i)
      else c.blocked i := rfl

/-- A configuration in which every agent has halted does not change. -/
theorem next_of_halted {n k : ℕ} (home : Fin k → ZMod n) (act : Fin k → Bool)
    (miss : Option (ZMod n)) (c : Conf n k (Fin (alg.states n k)))
    (h : ∀ i, alg.halted n k (c.st i) = true) : c.next alg dir n k home act miss = c := by
  have hl : ∀ i, (act i && !alg.halted n k (c.st i)) = false := fun i => by simp [h i]
  cases c with
  | mk pos st blocked =>
    simp only [Conf.next, Conf.mk.injEq]
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;>
      simp only [hl i, Bool.false_eq_true, ite_false]

/-- Once every agent has halted, the run stays put. -/
theorem run_stable (w : UInstance) (sch : USchedule w.k) (adv : UAdversary alg w.n w.k) (r : ℕ)
    (h : ∀ i, alg.halted w.n w.k ((run alg dir w sch adv r).st i) = true) :
    ∀ s, run alg dir w sch adv (r + s) = run alg dir w sch adv r
  | 0 => rfl
  | s + 1 => by
    show (run alg dir w sch adv (r + s)).next alg dir w.n w.k w.start (sch (r + s))
      (adv (r + s) (run alg dir w sch adv (r + s))) = _
    rw [run_stable w sch adv r h s]
    exact next_of_halted alg dir _ _ _ _ h

end Engine

/-! ## Moves -/

theorem one_ne_zero_zmod {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
  exact absurd (Nat.le_of_dvd one_pos this) (by omega)

/-- A move that leaves the agent in place leaves it in place whatever edge is missing. -/
theorem moveResult_stay_any {n : ℕ} (hn : 2 ≤ n) (dir : Direction) (q : ZMod n) (m : Move)
    (h : moveResult dir none q m = q) (miss : Option (ZMod n)) :
    moveResult dir miss q m = q := by
  have h1 := one_ne_zero_zmod hn
  cases m with
  | stay => rfl
  | cw =>
    exfalso; simp only [moveResult] at h
    exact h1 (by simpa using congrArg (· - q) (show q + 1 = q + 0 by simpa using h))
  | ccw =>
    simp only [moveResult] at h ⊢
    by_cases hd : dir = .directed
    · simp [hd]
    · exfalso
      simp only [hd, false_or, reduceCtorEq, ite_false] at h
      exact h1 (by have := congrArg (fun x => q - x) h; simpa using this)

/-- A natural number `1 ≤ d < n` is not `0` in `ZMod n`. -/
theorem natCast_ne_zero_of_lt {n d : ℕ} (h1 : 1 ≤ d) (h2 : d < n) : (d : ZMod n) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff d n).mp h
  exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

/-! ## The configuration with one agent moved back is not uniform -/

/-- In a uniform configuration whose gaps are all `g = n/k ≥ 2` (here `k ∣ n`), moving one
agent one edge (to a node of the configuration's complement) breaks uniformity. -/
theorem not_uniform_update {n k : ℕ} [NeZero n] (hk2 : 2 ≤ k) (hkn : k < n) (hdvd : k ∣ n)
    (F : Fin k → ZMod n) (hF : Deployed .exact F) (a : Fin k) (p : ZMod n)
    (hp : F a = p + 1 ∨ F a = p - 1) :
    ¬ Deployed .exact (Function.update F a p) := by
  obtain ⟨hFi, hFc, hFu⟩ := hF
  rintro ⟨_, _, hGu⟩
  obtain ⟨m, hm⟩ := hdvd
  have hkpos : 0 < k := by omega
  have hg : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hkpos
  have hg2 : 2 ≤ m := by
    by_contra h
    have : m ≤ 1 := by omega
    have : n ≤ k := by rw [hm]; nlinarith
    omega
  have hgn : m < n := by
    rw [hm]; nlinarith
  have hceil : (n + k - 1) / k = m := by
    rw [hm]
    have : k * m + k - 1 = (k - 1) + k * m := by omega
    rw [this, Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt (by omega)]; simp
  replace hFu : ∀ u ∈ Finset.univ.image F,
      (∀ d : ℕ, 1 ≤ d → d < m → u + (d : ZMod n) ∉ Finset.univ.image F) ∧
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧ u + (d : ZMod n) ∈ Finset.univ.image F) :=
    fun u hu => by have := hFu u hu; rwa [hg, hceil] at this
  replace hGu : ∀ u ∈ Finset.univ.image (Function.update F a p),
      (∀ d : ℕ, 1 ≤ d → d < m → u + (d : ZMod n) ∉ Finset.univ.image (Function.update F a p)) ∧
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧ u + (d : ZMod n) ∈ Finset.univ.image (Function.update F a p)) :=
    fun u hu => by have := hGu u hu; rwa [hg, hceil] at this
  have hFa : F a ∈ Finset.univ.image F := Finset.mem_image_of_mem F (Finset.mem_univ a)
  have hGa : p ∈ Finset.univ.image (Function.update F a p) :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp⟩
  -- the other agents are where `F` puts them
  have hG_of : ∀ x, x ∈ Finset.univ.image (Function.update F a p) → x = p ∨
      ∃ j, j ≠ a ∧ F j = x := by
    intro x hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx
    by_cases hja : j = a
    · left; rw [← hj, hja]; simp
    · right; exact ⟨j, hja, by rw [← hj, Function.update_of_ne hja]⟩
  rcases hp with hp | hp
  · -- `a` should be at `p + 1`; it is at `p`
    obtain ⟨d, hd1, hdg, hdmem⟩ := (hGu p hGa).2
    rcases hG_of _ hdmem with h | ⟨j, hja, hj⟩
    · exact natCast_ne_zero_of_lt (n := n) hd1 (by omega) (by simpa using congrArg (· - p) h)
    · by_cases hd : d = 1
      · subst hd; exact hja (hFi (by rw [hj, hp]; simp))
      · apply (hFu (F a) hFa).1 (d - 1) (by omega) (by omega)
        rw [hp]
        have : p + 1 + ((d - 1 : ℕ) : ZMod n) = p + (d : ZMod n) := by
          rw [Nat.cast_sub hd1]; push_cast; ring
        rw [this, ← hj]; exact Finset.mem_image_of_mem F (Finset.mem_univ j)
  · -- `a` should be at `p - 1`; it is at `p`
    obtain ⟨d0, hd01, hd0g, hd0mem⟩ := (hFu (F a) hFa).2
    have hd0 : d0 = m := by
      by_contra hne
      exact (hFu (F a) hFa).1 d0 hd01 (by omega) hd0mem
    subst hd0
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hd0mem
    have hja : j ≠ a := by
      rintro rfl
      exact natCast_ne_zero_of_lt (n := n) (by omega) hgn
        (by simpa using congrArg (· - F j) hj.symm)
    apply (hGu p hGa).1 (d0 - 1) (by omega) (by omega)
    have : p + ((d0 - 1 : ℕ) : ZMod n) = F a + (d0 : ZMod n) := by
      rw [hp, Nat.cast_sub (by omega : 1 ≤ d0)]; push_cast; ring
    rw [this, ← hj]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Function.update_of_ne hja _ _⟩

/-! ## Theorem 1 -/

/-- The adversary of the second run: from step `t` on, it removes the edge that agent `a`
tries to cross. -/
def blockAdv (alg : UAlgorithm) (w : UInstance) (t : ℕ) (a : Fin w.k) :
    UAdversary alg w.n w.k := fun r c =>
  if r < t then none else
    match (alg.step w.n w.k (c.st a) (viewOf w.start c a)).2 with
    | .stay => none
    | .cw => some (c.pos a)
    | .ccw => some (c.pos a - 1)

/-- **Theorem 1 of [Shibata2022Almost]**: on a 1-interval connected ring with `k ∣ n` and
`2 ≤ k < n`, from a start that is not uniform, no algorithm solves uniform deployment. -/
theorem exact_impossible (ax : UDAxes) (hdyn : ax.dynamics = .oneInterval)
    (hgoal : ax.goal = .exact) (alg : UAlgorithm) (w : UInstance) (hk2 : 2 ≤ w.k)
    (hkn : w.k < w.n) (hdvd : w.k ∣ w.n) (hstart : ¬ Deployed .exact w.start) :
    ¬ USolves ax alg w := by
  rintro ⟨hok, hsol⟩
  have : NeZero w.n := ⟨by have := hok.1; omega⟩
  have hn2 : 2 ≤ w.n := by have := hok.1; omega
  set dir := ax.direction with hdir
  -- the run with no missing edge
  set R := run alg dir w (syncSched w.k) (noAdv alg w.n w.k) with hR
  obtain ⟨T0, hT0⟩ := hsol (syncSched w.k) (noAdv alg w.n w.k) (syncSched_ok ax w.k)
    (noAdv_ok ax alg w.n w.k)
  simp only [Done, hgoal] at hT0
  -- the last step with a move
  set S := (Finset.range T0).filter (fun s => (R (s + 1)).pos ≠ (R s).pos) with hS
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hconst : ∀ s ≤ T0, (R s).pos = w.start := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih =>
        have : s ∉ S := by rw [hemp]; simp
        rw [hS, Finset.mem_filter, not_and, not_not] at this
        rw [this (Finset.mem_range.mpr (by omega)), ih (by omega)]
    exact hstart (by rw [← hconst T0 le_rfl]; exact hT0.1)
  set t := S.max' hSne with ht
  have htS : t ∈ S := Finset.max'_mem S hSne
  rw [hS, Finset.mem_filter, Finset.mem_range] at htS
  obtain ⟨htT0, hmove⟩ := htS
  -- positions are constant from step `t + 1` on
  have hstable : ∀ i, alg.halted w.n w.k ((R T0).st i) = true := hT0.2
  have hlate : ∀ s, (R (T0 + s)) = R T0 := run_stable alg dir w _ _ T0 hstable
  have hconst : ∀ s, t + 1 ≤ s → (R s).pos = (R (t + 1)).pos := by
    intro s hs
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases hst : s + 1 = t + 1
      · rw [hst]
      · have hs' : t + 1 ≤ s := by omega
        rw [← ih hs']
        by_cases hsT : s < T0
        · by_contra hne
          have hmem : s ∈ S := by
            rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨hsT, hne⟩
          have := Finset.le_max' S s hmem
          omega
        · have h1 := hlate (s + 1 - T0)
          have h2 := hlate (s - T0)
          rw [show T0 + (s + 1 - T0) = s + 1 by omega] at h1
          rw [show T0 + (s - T0) = s by omega] at h2
          rw [h1, h2]
  set F := (R (t + 1)).pos with hF
  have hFdep : Deployed .exact F := by
    rw [← hconst T0 (by omega)]; exact hT0.1
  have hFinj : Function.Injective F := hFdep.1
  obtain ⟨m, hm⟩ := hdvd
  have hkpos : 0 < w.k := by omega
  have hg : w.n / w.k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hkpos
  have hg2 : 2 ≤ m := by
    by_contra h
    have : m ≤ 1 := by omega
    have : w.n ≤ w.k := by rw [hm]; nlinarith
    omega
  -- no two agents of `F` are adjacent
  have hFfar : ∀ i j, F i + 1 ≠ F j := by
    intro i j hij
    have hi : F i ∈ Finset.univ.image F := Finset.mem_image_of_mem F (Finset.mem_univ i)
    apply (hFdep.2.2 (F i) hi).1 1 le_rfl (by omega)
    rw [Nat.cast_one, hij]; exact Finset.mem_image_of_mem F (Finset.mem_univ j)
  -- the agent that moves in step `t`
  obtain ⟨a, ha⟩ : ∃ a, (R (t + 1)).pos a ≠ (R t).pos a := by
    by_contra h; push_neg at h; exact hmove (funext h)
  set p := (R t).pos a with hp
  set mv := (alg.step w.n w.k ((R t).st a) (viewOf w.start (R t) a)).2 with hmv
  have hRt1 : (R (t + 1)).pos a =
      if (syncSched w.k t a && !alg.halted w.n w.k ((R t).st a)) = true then
      moveResult dir none p mv else p := next_pos alg dir _ _ _ _ a
  have hlive : (syncSched w.k t a && !alg.halted w.n w.k ((R t).st a)) = true := by
    by_contra hl; rw [if_neg hl] at hRt1; exact ha hRt1
  rw [if_pos hlive] at hRt1
  -- `a` moved one edge, clockwise or counter-clockwise
  have hdirmv : (mv = .cw ∧ F a = p + 1) ∨ (mv = .ccw ∧ dir = .undirected ∧ F a = p - 1) := by
    rw [← hF] at hRt1
    cases hmvc : mv with
    | stay => rw [hmvc] at hRt1; exact absurd hRt1 (by simpa [moveResult, hF] using ha)
    | cw => left; rw [hmvc] at hRt1; simpa [moveResult] using hRt1.symm ▸ rfl
    | ccw =>
      right
      rw [hmvc] at hRt1
      by_cases hd : dir = .directed
      · exfalso; apply ha; rw [← hF, hRt1]; simp [moveResult, hd]
      · refine ⟨rfl, ?_, ?_⟩
        · cases hdd : dir
          · exact absurd hdd hd
          · rfl
        · rw [hRt1]; simp [moveResult, hd]
  have hFa : F a = p + 1 ∨ F a = p - 1 := by
    rcases hdirmv with ⟨-, h⟩ | ⟨-, -, h⟩
    · exact Or.inl h
    · exact Or.inr h
  -- the missing edge of step `t` in the second run
  set e : ZMod w.n := if mv = .cw then p else p - 1 with he
  -- no other agent is on `p` or on `F a` at the end
  have hFb_p : ∀ b, b ≠ a → F b ≠ p := by
    intro b _ hb
    rcases hFa with h | h
    · exact hFfar b a (by rw [hb, h])
    · exact hFfar a b (by rw [hb, h]; ring)
  -- the second run
  set R' := run alg dir w (syncSched w.k) (blockAdv alg w t a) with hR'
  have hsame : ∀ r, r ≤ t → R' r = R r := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      show (R' r).next alg dir w.n w.k w.start (syncSched w.k r)
          (blockAdv alg w t a r (R' r)) = (R r).next alg dir w.n w.k w.start (syncSched w.k r)
          (noAdv alg w.n w.k r (R r))
      rw [ih (by omega)]
      simp only [blockAdv, noAdv, if_pos (show r < t by omega)]
  -- the invariant of the second run from step `t + 1` on
  have hinv : ∀ r, t + 1 ≤ r → (R' r).pos a = p ∧ ∀ b, b ≠ a →
      (R' r).pos b = (R r).pos b ∧ (R' r).st b = (R r).st b ∧
      (R' r).blocked b = (R r).blocked b := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hrt : r = t
      · -- step `t`: `a` is blocked, nobody else notices
        subst hrt
        have hR't : R' t = R t := hsame t le_rfl
        have hmiss : blockAdv alg w t a t (R' t) = some e := by
          simp only [blockAdv, lt_irrefl, ite_false, hR't]
          rw [← hmv, he]
          rcases hdirmv with ⟨h1, -⟩ | ⟨h1, -, -⟩ <;> rw [h1] <;> simp <;> rfl
        refine ⟨?_, fun b hb => ?_⟩
        · show ((R' t).next alg dir w.n w.k w.start (syncSched w.k t)
            (blockAdv alg w t a t (R' t))).pos a = p
          rw [next_pos, hmiss, hR't, if_pos hlive, ← hmv]
          rcases hdirmv with ⟨h1, -⟩ | ⟨h1, -, -⟩ <;> rw [h1, he] <;> simp [moveResult, h1, hp]
        · -- agent `b` crosses an edge other than `e`, or none
          have key : ∀ (m : Move), moveResult dir none ((R t).pos b) m = F b →
              moveResult dir (some e) ((R t).pos b) m = moveResult dir none ((R t).pos b) m := by
            intro m hm
            cases m with
            | stay => rfl
            | cw =>
              have hne : e ≠ (R t).pos b := by
                intro hq
                simp [moveResult] at hm
                rcases hdirmv with ⟨h1, h2⟩ | ⟨h1, -, h2⟩
                · rw [he, if_pos h1] at hq
                  exact hb (hFinj (by rw [← hm, h2, hq]))
                · rw [he, h1, if_neg (by decide)] at hq
                  exact hFfar a b (by rw [← hm, h2, hq])
              simp [moveResult, hne]
            | ccw =>
              by_cases hd : dir = .directed
              · simp [moveResult, hd]
              · have hne : e ≠ (R t).pos b - 1 := by
                  intro hq
                  simp [moveResult, hd] at hm
                  rcases hdirmv with ⟨h1, h2⟩ | ⟨h1, -, h2⟩
                  · rw [he, if_pos h1] at hq
                    exact hFfar b a (by rw [← hm, h2, hq])
                  · rw [he, h1, if_neg (by decide)] at hq
                    exact hb (hFinj (by rw [← hm, h2, hq]))
                simp [moveResult, hd, hne]
          have hFb : F b = (R (t + 1)).pos b := rfl
          rw [show (R (t + 1)).pos b = _ from next_pos alg dir _ _ _ _ b] at hFb
          refine ⟨?_, ?_, ?_⟩
          · show ((R' t).next alg dir w.n w.k w.start (syncSched w.k t)
              (blockAdv alg w t a t (R' t))).pos b = (R (t + 1)).pos b
            rw [next_pos, hmiss, hR't, show (R (t + 1)).pos b = _ from next_pos alg dir _ _ _ _ b]
            split_ifs with hl
            · rw [if_pos hl] at hFb
              exact key _ hFb.symm
            · rfl
          · show ((R' t).next alg dir w.n w.k w.start (syncSched w.k t)
              (blockAdv alg w t a t (R' t))).st b = (R (t + 1)).st b
            rw [next_st, hR't]; rfl
          · show ((R' t).next alg dir w.n w.k w.start (syncSched w.k t)
              (blockAdv alg w t a t (R' t))).blocked b = (R (t + 1)).blocked b
            rw [next_blocked, hmiss, hR't,
              show (R (t + 1)).blocked b = _ from next_blocked alg dir _ _ _ _ b]
            split_ifs with hl
            · rw [if_pos hl] at hFb
              rw [key _ hFb.symm]; rfl
            · rfl
      · -- a later step: `a` stays blocked, the others see what they see in `R`
        have hr' : t + 1 ≤ r := by omega
        obtain ⟨hpa, hbs⟩ := ih hr'
        have hRr : (R r).pos = F := hconst r hr'
        have hRr1 : (R (r + 1)).pos = F := hconst (r + 1) (by omega)
        -- the views of the other agents agree
        have hview : ∀ b, b ≠ a → viewOf w.start (R' r) b = viewOf w.start (R r) b := by
          intro b hb
          obtain ⟨h1, -, h3⟩ := hbs b hb
          simp only [viewOf, h1, h3]
          congr 2
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hj : j = a
          · subst hj
            rw [hpa, hRr]
            constructor
            · intro h; exact absurd h.symm (hFb_p b hb)
            · intro h; exact absurd (hFinj h) hb.symm
          · rw [(hbs j hj).1]
        refine ⟨?_, fun b hb => ?_⟩
        · show ((R' r).next alg dir w.n w.k w.start (syncSched w.k r)
            (blockAdv alg w t a r (R' r))).pos a = p
          rw [next_pos]
          split_ifs with hl
          · simp only [blockAdv, if_neg (show ¬ r < t by omega)]
            cases hc : (alg.step w.n w.k ((R' r).st a) (viewOf w.start (R' r) a)).2 <;>
              simp [moveResult, hpa]
          · exact hpa
        · obtain ⟨h1, h2, h3⟩ := hbs b hb
          -- in `R`, agent `b` stays put
          have hstay : ∀ hl : (syncSched w.k r b && !alg.halted w.n w.k ((R r).st b)) = true,
              moveResult dir none ((R r).pos b)
                (alg.step w.n w.k ((R r).st b) (viewOf w.start (R r) b)).2 = (R r).pos b := by
            intro hl
            have := congrFun hRr1 b
            rw [show (R (r + 1)).pos b = _ from next_pos alg dir _ _ _ _ b, if_pos hl] at this
            exact this.trans (congrFun hRr b).symm
          refine ⟨?_, ?_, ?_⟩
          · show ((R' r).next alg dir w.n w.k w.start (syncSched w.k r)
              (blockAdv alg w t a r (R' r))).pos b = (R (r + 1)).pos b
            rw [next_pos, show (R (r + 1)).pos b = _ from next_pos alg dir _ _ _ _ b, h1, h2,
              hview b hb]
            split_ifs with hl
            · have e1 := moveResult_stay_any hn2 dir _ _ (hstay hl) (blockAdv alg w t a r (R' r))
              have e2 : moveResult dir (noAdv alg w.n w.k r (R r)) ((R r).pos b)
                  (alg.step w.n w.k ((R r).st b) (viewOf w.start (R r) b)).2 = (R r).pos b :=
                hstay hl
              rw [e1, e2]
            · rfl
          · show ((R' r).next alg dir w.n w.k w.start (syncSched w.k r)
              (blockAdv alg w t a r (R' r))).st b = (R (r + 1)).st b
            rw [next_st, show (R (r + 1)).st b = _ from next_st alg dir _ _ _ _ b, h2,
              hview b hb]
          · show ((R' r).next alg dir w.n w.k w.start (syncSched w.k r)
              (blockAdv alg w t a r (R' r))).blocked b = (R (r + 1)).blocked b
            rw [next_blocked, show (R (r + 1)).blocked b = _ from next_blocked alg dir _ _ _ _ b,
              h1, h2, h3, hview b hb]
            split_ifs with hl
            · have e1 := moveResult_stay_any hn2 dir _ _ (hstay hl) (blockAdv alg w t a r (R' r))
              have e2 : moveResult dir (noAdv alg w.n w.k r (R r)) ((R r).pos b)
                  (alg.step w.n w.k ((R r).st b) (viewOf w.start (R r) b)).2 = (R r).pos b :=
                hstay hl
              rw [e1, e2]
            · rfl
  -- the second run never meets the goal
  obtain ⟨T1, hT1⟩ := hsol (syncSched w.k) (blockAdv alg w t a) (syncSched_ok ax w.k)
    (fun h => by rw [hdyn] at h; exact absurd h (by decide))
  simp only [Done, hgoal] at hT1
  by_cases hT1t : T1 ≤ t
  · -- then `R` itself would have halted by step `t`
    have hh : ∀ i, alg.halted w.n w.k ((R T1).st i) = true := by
      intro i
      have := hT1.2 i
      rwa [show run alg dir w (syncSched w.k) (blockAdv alg w t a) T1 = R T1 from
        hsame T1 hT1t] at this
    have := run_stable alg dir w _ _ T1 hh (t - T1)
    have h2 := run_stable alg dir w _ _ T1 hh (t + 1 - T1)
    rw [show T1 + (t - T1) = t by omega] at this
    rw [show T1 + (t + 1 - T1) = t + 1 by omega] at h2
    exact hmove (congrArg Conf.pos (h2.trans this.symm))
  · obtain ⟨hpa, hbs⟩ := hinv T1 (by omega)
    have hpos : (R' T1).pos = Function.update F a p := by
      funext b
      by_cases hb : b = a
      · subst hb; simp [hpa]
      · rw [Function.update_of_ne hb, (hbs b hb).1, hconst T1 (by omega)]
    exact not_uniform_update hk2 hkn ⟨m, hm⟩ F hFdep a p hFa (by rw [← hpos]; exact hT1.1)

end MobilityMatters.Survey.UniformDeploymentGraphs.Impossibility
