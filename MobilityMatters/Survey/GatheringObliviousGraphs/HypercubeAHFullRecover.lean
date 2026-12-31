module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigQb
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigEquiv
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHFullStages

@[expose] public section

/-!
# Algorithm `A_H`: a full bounding sub-cube `Q_b`, `b ≥ 3`, is left within `O(1)` epochs

Source: [Cicerone2025Gathering] §5.2 (Task T8, Tasks T5.i–T5.iii, T2) and the finding
`proof/cicerone2025-hypercube-findings.md` §2 and item 2 (a full sub-cube is reached during runs;
read as Task T8, `core` treats a full `Q_3` the same way, and the run recovers: T8, then T5,
then T2, ending with `b` again and `2 ^ b - 1` nodes).
Subtask of #1175 (`HypercubeAHPhaseB.phaseB_reaches_T1`), which assembles it with
`descent_nonfull` (`HypercubeAHDescent.lean`).

**`full_recovers`**: one constant `C` such that for every round-robin run of the corrected
`A_H` on every `Q_d` and every round `t` at which the occupied set fills its bounding sub-cube
`Q_b` (`|S| = 2 ^ b`), `b ≥ 3`, and is not all of `Q_d`, some round `t + s` with `s ≤ C k` has
dimension `b' ≤ b` and `Q_{b'}` not full.

The run (`C = 5`): in round `t` the active robot, on `v`, leaves `Q_b` along an outside
coordinate `i` (Task T8, `ahFlips_full`) to `w = flip v i`.  If `v` keeps robots (stage A,
failure (a)), its robots join `w` within one epoch (`fr_drain`, T5.a); then (stage B, failure
(b)) the first robot of `w` activated moves inside its side to `flip w c` (`fr_first_mover`,
T5.b); if `w` keeps robots (stage C, failure (c)) they join it within one epoch (T5.c); then
(stage D, T2) the robots of `flip w c` cross `i` onto `Q_b` within one epoch, leaving
`S0.erase v`: dimension `b`, `2 ^ b - 1` nodes.  The moves of each stage are the subtask
lemmas `coreBig_stageA` … `coreBig_stageD` (#1206, `HypercubeAHFullStages.lean`), read through
`ahFlips_eq_coreBig` (#1205, `HypercubeAHBigEquiv.lean`).

| Source | Lean name | Status |
| --- | --- | --- |
| §5.2 Task T8 and T5, findings §2 | `full_recovers` | PROVED (from the lemmas of #1205, #1206) |
| one epoch drains a node (round robin) | `fr_drain`, `fr_first_mover` | PROVED |
| stages D, C, B, A | `fr_reachD`, `fr_reachC`, `fr_reachB`, `fr_reachA` | PROVED (from #1205, #1206) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-- **No move means staying put.**  If `A_H` gives the robot at `q` no coordinate to flip
when the occupied set is `T` (`ahFlips T q = ∅`), its only possible destination is `q` itself:
`ahNext T q = {q}` (the `then` branch of `ahNext`).  Used by `fr_first_mover` and `fr_drain` for
every robot outside the one node allowed to move, so that its activation changes nothing. -/
theorem fr_ahNext_empty {d : ℕ} {T : Finset (W d)} {q : W d} (h : ahFlips T q = ∅) :
    ahNext T q = {q} := by
  unfold ahNext
  rw [ite_eq_left h]

/-- **A single move is forced.**  If `A_H` lets the robot at `q` flip exactly one coordinate `j`
when the occupied set is `T` (`ahFlips T q = {j}`), its only destination is the neighbour
`flip q j`: `ahNext T q = {flip q j}` (the `else` branch of `ahNext`, image of a singleton).
Turns the singleton move sets of the stage lemmas `coreBig_stageA`, `coreBig_stageC` and
`coreBig_stageD` into the hypothesis `hmove` of `fr_drain` in `fr_reachA`, `fr_reachC` and
`fr_reachD`. -/
theorem fr_ahNext_single {d : ℕ} {T : Finset (W d)} {q : W d} {j : Fin d}
    (h : ahFlips T q = {j}) : ahNext T q = {flip q j} := by
  have hne : ahFlips T q ≠ ∅ := by rw [h]; exact Finset.singleton_ne_empty j
  unfold ahNext
  rw [ite_eq_right hne, h, Finset.image_singleton]

/-- **The first robot on `x` to be activated.**  If in `T` only the robots on `x` may move, some
round `u + m`, `m < k`, still has the positions of round `u` and activates a robot on `x`. -/
theorem fr_first_mover {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk)) {T : Finset (W d)} {x : W d} {u : ℕ}
    (hocc : occ (pos u) = T) (hx : x ∈ T)
    (hstay : ∀ q ∈ T, q ≠ x → ahFlips T q = ∅) :
    ∃ m, m < k ∧ pos (u + m) = pos u ∧ pos u (rrAct σ hk (u + m)) = x := by
  classical
  obtain ⟨r, hr⟩ := (mem_occ _ _).1 (show x ∈ occ (pos u) by rw [hocc]; exact hx)
  obtain ⟨t', ht1, ht2, ht3⟩ := rrAct_cover σ hk u r
  have hP : pos u (rrAct σ hk (u + (t' - u))) = x := by
    rw [Nat.add_sub_cancel' ht1, ht3, hr]
  have hex : ∃ m, pos u (rrAct σ hk (u + m)) = x := ⟨t' - u, hP⟩
  have hle := Nat.find_min' hex hP
  have key : ∀ n, n ≤ Nat.find hex → pos (u + n) = pos u := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hpn := ih (by omega)
      have hlt := Nat.find_min hex (show n < Nat.find hex by omega)
      have hmem : pos u (rrAct σ hk (u + n)) ∈ T := by
        rw [← hocc]; exact (mem_occ _ _).2 ⟨_, rfl⟩
      have hl := h.lands (u + n)
      rw [hpn, hocc, fr_ahNext_empty (hstay _ hmem hlt), Finset.mem_singleton] at hl
      funext r'
      show pos (u + n + 1) r' = pos u r'
      by_cases hr' : r' = rrAct σ hk (u + n)
      · rw [hr', hl]
      · rw [h.stays (u + n) r' hr', hpn]
  exact ⟨Nat.find hex, by omega, key _ le_rfl, Nat.find_spec hex⟩

/-- **One epoch drains a node.**  If in `T` only the robots on `x` may move, and they move onto
`y ∈ T`, then within `k` rounds the occupied set is `T.erase x`. -/
theorem fr_drain {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk)) {T : Finset (W d)} {x y : W d} {u : ℕ}
    (hocc : occ (pos u) = T) (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hstay : ∀ q ∈ T, q ≠ x → ahFlips T q = ∅) (hmove : ahNext T x = {y}) :
    ∃ m, m ≤ k ∧ occ (pos (u + m)) = T.erase x := by
  classical
  have key : ∀ n, n ≤ k → (∃ m, m ≤ k ∧ occ (pos (u + m)) = T.erase x) ∨
      (occ (pos (u + n)) = T ∧ ∀ r, pos (u + n) r =
        if pos u r = x ∧ ∃ j, j < n ∧ rrAct σ hk (u + j) = r then y else pos u r) := by
    intro n
    induction n with
    | zero =>
      intro _
      right
      refine ⟨hocc, fun r => ?_⟩
      have hc : ¬ (pos u r = x ∧ ∃ j, j < 0 ∧ rrAct σ hk (u + j) = r) := by
        rintro ⟨_, j, hj, _⟩; exact absurd hj (Nat.not_lt_zero j)
      rw [ite_eq_right hc]
      rfl
    | succ n ih =>
      intro hn
      rcases ih (by omega) with hl | ⟨hT, hf⟩
      · exact Or.inl hl
      · have hfresh : ∀ j, j < n → rrAct σ hk (u + j) ≠ rrAct σ hk (u + n) := by
          intro j hj e
          have := rrAct_window_inj σ hk (s := u) (t := u + j) (t' := u + n) (by omega)
            (by omega) (by omega) (by omega) e
          omega
        have hpa : pos (u + n) (rrAct σ hk (u + n)) = pos u (rrAct σ hk (u + n)) := by
          rw [hf, ite_eq_right]
          rintro ⟨_, j, hj, e⟩
          exact hfresh j hj e
        have hmem : pos u (rrAct σ hk (u + n)) ∈ T := by
          rw [← hocc]; exact (mem_occ _ _).2 ⟨_, rfl⟩
        have hl := h.lands (u + n)
        rw [hT, hpa] at hl
        by_cases hax : pos u (rrAct σ hk (u + n)) = x
        · rw [hax, hmove, Finset.mem_singleton] at hl
          have hf' : ∀ r, pos (u + (n + 1)) r =
              if pos u r = x ∧ ∃ j, j < n + 1 ∧ rrAct σ hk (u + j) = r then y
              else pos u r := by
            intro r
            by_cases hr : r = rrAct σ hk (u + n)
            · subst hr
              rw [ite_eq_left ⟨hax, n, Nat.lt_succ_self n, rfl⟩]
              exact hl
            · show pos (u + n + 1) r = _
              rw [h.stays (u + n) r hr, hf r]
              refine if_congr ?_ rfl rfl
              constructor
              · rintro ⟨h1, j, hj, e⟩; exact ⟨h1, j, by omega, e⟩
              · rintro ⟨h1, j, hj, e⟩
                refine ⟨h1, j, ?_, e⟩
                by_cases hjn : j = n
                · subst hjn; exact absurd e.symm hr
                · omega
          have hstep := h.occ_step (u + n)
          rw [hT, hl, hpa, hax] at hstep
          rw [Finset.insert_eq_of_mem hy,
            Finset.insert_eq_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩)] at hstep
          rcases hstep with e | e
          · exact Or.inr ⟨e, hf'⟩
          · exact Or.inl ⟨n + 1, hn, e⟩
        · rw [fr_ahNext_empty (hstay _ hmem hax), Finset.mem_singleton] at hl
          have hsame : pos (u + n + 1) = pos (u + n) := by
            funext r
            by_cases hr : r = rrAct σ hk (u + n)
            · rw [hr, hl, hpa]
            · exact h.stays (u + n) r hr
          right
          refine ⟨?_, fun r => ?_⟩
          · show occ (pos (u + n + 1)) = T
            rw [hsame, hT]
          · show pos (u + n + 1) r = _
            rw [hsame, hf r]
            refine if_congr ?_ rfl rfl
            constructor
            · rintro ⟨h1, j, hj, e⟩; exact ⟨h1, j, by omega, e⟩
            · rintro ⟨h1, j, hj, e⟩
              refine ⟨h1, j, ?_, e⟩
              by_cases hjn : j = n
              · subst hjn; exact (hax (by rw [e]; exact h1)).elim
              · omega
  rcases key k le_rfl with hl | ⟨hT, hf⟩
  · exact hl
  · exfalso
    obtain ⟨r, hr⟩ := (mem_occ _ _).1 (show x ∈ occ (pos (u + k)) by rw [hT]; exact hx)
    rw [hf r] at hr
    split_ifs at hr with hc
    · exact hxy hr.symm
    · obtain ⟨t', ht1, ht2, ht3⟩ := rrAct_cover σ hk u r
      exact hc ⟨hr, t' - u, by omega, by rw [Nat.add_sub_cancel' ht1, ht3]⟩

/-- **Stage D** (Task T2): the robots of `flip w c` cross `i`; `S0.erase v` within one epoch. -/
theorem fr_reachD {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk)) {S0 : Finset (W d)}
    (h3 : 3 ≤ (free S0).card) (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d}
    (hi : i ∉ free S0) {w : W d} (hv : flip w i ∈ S0) {c : Fin d} (hc : c ∈ free S0) {u : ℕ}
    (hocc : occ (pos u) = insert (flip w c) (S0.erase (flip w i))) :
    ∃ m, m ≤ k ∧ occ (pos (u + m)) = S0.erase (flip w i) := by
  have hic : i ≠ c := fun e => hi (e ▸ hc)
  have hyS : flip (flip w c) i ∈ S0.erase (flip w i) := by
    rw [flip_comm]
    exact Finset.mem_erase.2 ⟨flip_ne _ _, full_flip_mem hfull hv hc⟩
  have hxS : flip w c ∉ S0.erase (flip w i) := by
    intro hx
    exact hi (mem_free_of_flip (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hyS))
  have hxT : flip w c ∈ insert (flip w c) (S0.erase (flip w i)) := Finset.mem_insert_self _ _
  have h4 : 4 ≤ (free (insert (flip w c) (S0.erase (flip w i)))).card :=
    free_stage h3 hfull hi hv (Finset.subset_insert _ _) hxT (flip_apply_ne w hic)
  have hfl : ∀ q ∈ insert (flip w c) (S0.erase (flip w i)),
      ahFlips (insert (flip w c) (S0.erase (flip w i))) q = if q = flip w c then {i} else ∅ :=
    fun q hq => by rw [ahFlips_eq_coreBig h4, coreBig_stageD h3 hfull hi hv hc hq]
  have hst : ∀ q ∈ insert (flip w c) (S0.erase (flip w i)), q ≠ flip w c →
      ahFlips (insert (flip w c) (S0.erase (flip w i))) q = ∅ :=
    fun q hq hqx => by rw [hfl q hq, ite_eq_right hqx]
  have hA : ahFlips (insert (flip w c) (S0.erase (flip w i))) (flip w c) = {i} := by
    rw [hfl _ hxT, ite_eq_left rfl]
  obtain ⟨m, hm, he⟩ := fr_drain h hocc hxT (Finset.mem_insert_of_mem hyS)
    (Ne.symm (flip_ne _ _)) hst (fr_ahNext_single hA)
  exact ⟨m, hm, by rw [he, Finset.erase_insert hxS]⟩

/-- **Stage C** (failure (c), Task T5.c): the robots of `w` join `flip w c`, then stage D. -/
theorem fr_reachC {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk)) {S0 : Finset (W d)}
    (h3 : 3 ≤ (free S0).card) (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d}
    (hi : i ∉ free S0) {w : W d} (hv : flip w i ∈ S0) {c : Fin d} (hc : c ∈ free S0) {u : ℕ}
    (hocc : occ (pos u) = insert (flip w c) (insert w (S0.erase (flip w i)))) :
    ∃ m, m ≤ 2 * k ∧ occ (pos (u + m)) = S0.erase (flip w i) := by
  have hwS : w ∉ S0.erase (flip w i) := fun hw =>
    hi (mem_free_of_flip (Finset.mem_of_mem_erase hw) hv)
  have hwT : w ∈ insert (flip w c) (insert w (S0.erase (flip w i))) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hyT : flip w c ∈ insert (flip w c) (insert w (S0.erase (flip w i))) :=
    Finset.mem_insert_self _ _
  have h4 : 4 ≤ (free (insert (flip w c) (insert w (S0.erase (flip w i))))).card :=
    free_stage h3 hfull hi hv ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      hwT rfl
  have hfl : ∀ q ∈ insert (flip w c) (insert w (S0.erase (flip w i))),
      ahFlips (insert (flip w c) (insert w (S0.erase (flip w i)))) q =
        if q = w then {c} else ∅ :=
    fun q hq => by rw [ahFlips_eq_coreBig h4, coreBig_stageC h3 hfull hi hv hc hq]
  have hst : ∀ q ∈ insert (flip w c) (insert w (S0.erase (flip w i))), q ≠ w →
      ahFlips (insert (flip w c) (insert w (S0.erase (flip w i)))) q = ∅ :=
    fun q hq hqx => by rw [hfl q hq, ite_eq_right hqx]
  have hA : ahFlips (insert (flip w c) (insert w (S0.erase (flip w i)))) w = {c} := by
    rw [hfl _ hwT, ite_eq_left rfl]
  obtain ⟨m, hm, he⟩ := fr_drain h hocc hwT hyT (Ne.symm (flip_ne _ _)) hst
    (fr_ahNext_single hA)
  rw [Finset.erase_insert_of_ne (flip_ne w c), Finset.erase_insert hwS] at he
  obtain ⟨m', hm', he'⟩ := fr_reachD h h3 hfull hi hv hc he
  exact ⟨m + m', by omega, by rw [← Nat.add_assoc]; exact he'⟩

/-- **Stage B** (failure (b), Task T5.b): the first robot of `w` activated moves to some
`flip w c`, `c ∈ free S0`; then stage C or D. -/
theorem fr_reachB {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk)) {S0 : Finset (W d)}
    (h3 : 3 ≤ (free S0).card) (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d}
    (hi : i ∉ free S0) {w : W d} (hv : flip w i ∈ S0) {u : ℕ}
    (hocc : occ (pos u) = insert w (S0.erase (flip w i))) :
    ∃ m, m ≤ 3 * k ∧ occ (pos (u + m)) = S0.erase (flip w i) := by
  have hwS : w ∉ S0.erase (flip w i) := fun hw =>
    hi (mem_free_of_flip (Finset.mem_of_mem_erase hw) hv)
  have hwT : w ∈ insert w (S0.erase (flip w i)) := Finset.mem_insert_self _ _
  have h4 : 4 ≤ (free (insert w (S0.erase (flip w i)))).card :=
    free_stage h3 hfull hi hv (Finset.subset_insert _ _) hwT rfl
  have hfl : ∀ q ∈ insert w (S0.erase (flip w i)),
      ahFlips (insert w (S0.erase (flip w i))) q = if q = w then free S0 else ∅ :=
    fun q hq => by rw [ahFlips_eq_coreBig h4, coreBig_stageB h3 hfull hi hv hq]
  have hst : ∀ q ∈ insert w (S0.erase (flip w i)), q ≠ w →
      ahFlips (insert w (S0.erase (flip w i))) q = ∅ :=
    fun q hq hqx => by rw [hfl q hq, ite_eq_right hqx]
  obtain ⟨m, hm, hpos, hat⟩ := fr_first_mover h hocc hwT hst
  have hl := h.lands (u + m)
  rw [hpos, hocc, hat] at hl
  have hstep := h.occ_step (u + m)
  rw [hpos, hocc, hat] at hstep
  rcases mem_ahNext hl with ⟨he, _⟩ | ⟨c, hc, hq⟩
  · rw [hfl w hwT, ite_eq_left rfl] at he
    rw [he] at h3
    simp at h3
  · rw [hfl w hwT, ite_eq_left rfl] at hc
    rw [hq] at hstep
    rcases hstep with e | e
    · obtain ⟨m', hm', he'⟩ := fr_reachC h h3 hfull hi hv hc e
      refine ⟨m + 1 + m', by omega, ?_⟩
      rw [show u + (m + 1 + m') = u + m + 1 + m' by omega]
      exact he'
    · rw [Finset.erase_insert hwS] at e
      obtain ⟨m', hm', he'⟩ := fr_reachD h h3 hfull hi hv hc e
      refine ⟨m + 1 + m', by omega, ?_⟩
      rw [show u + (m + 1 + m') = u + m + 1 + m' by omega]
      exact he'

/-- **Stage A** (failure (a), Task T5.a): the robots of `v` join `w`, then stage B. -/
theorem fr_reachA {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk)) {S0 : Finset (W d)}
    (h3 : 3 ≤ (free S0).card) (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d}
    (hi : i ∉ free S0) {w : W d} (hv : flip w i ∈ S0) {u : ℕ}
    (hocc : occ (pos u) = insert w S0) :
    ∃ m, m ≤ 4 * k ∧ occ (pos (u + m)) = S0.erase (flip w i) := by
  have hwv : w ≠ flip w i := Ne.symm (flip_ne w i)
  have hvT : flip w i ∈ insert w S0 := Finset.mem_insert_of_mem hv
  have hwT : w ∈ insert w S0 := Finset.mem_insert_self _ _
  have h4 : 4 ≤ (free (insert w S0)).card :=
    free_stage h3 hfull hi hv ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))
      hwT rfl
  have hfl : ∀ q ∈ insert w S0,
      ahFlips (insert w S0) q = if q = flip w i then {i} else ∅ :=
    fun q hq => by rw [ahFlips_eq_coreBig h4, coreBig_stageA h3 hfull hi hv hq]
  have hst : ∀ q ∈ insert w S0, q ≠ flip w i → ahFlips (insert w S0) q = ∅ :=
    fun q hq hqx => by rw [hfl q hq, ite_eq_right hqx]
  have hA : ahFlips (insert w S0) (flip w i) = {i} := by
    rw [hfl _ hvT, ite_eq_left rfl]
  have hmove : ahNext (insert w S0) (flip w i) = {w} := by
    rw [fr_ahNext_single hA, flip_flip]
  obtain ⟨m, hm, he⟩ := fr_drain h hocc hvT hwT (Ne.symm hwv) hst hmove
  rw [Finset.erase_insert_of_ne hwv] at he
  obtain ⟨m', hm', he'⟩ := fr_reachB h h3 hfull hi hv he
  exact ⟨m + m', by omega, by rw [← Nat.add_assoc]; exact he'⟩

/-- The end of the recovery: `Q_b` minus one node, dimension `b`, not full. -/
theorem fr_finish {d : ℕ} {S0 : Finset (W d)} (h3 : 3 ≤ (free S0).card)
    (hfull : S0.card = 2 ^ (free S0).card) {v : W d} (hv : v ∈ S0) :
    (free (S0.erase v)).card ≤ (free S0).card ∧
      (S0.erase v).card < 2 ^ (free (S0.erase v)).card := by
  rw [free_erase_full h3 hfull v, Finset.card_erase_of_mem hv, hfull]
  refine ⟨le_rfl, ?_⟩
  have : 0 < 2 ^ (free S0).card := pow_pos (by norm_num) _
  omega

/-- **A full `Q_b`, `3 ≤ b < d`, becomes a non-full `Q_{b'}`, `b' ≤ b`, within `C` epochs.** -/
theorem full_recovers : ∃ C : ℕ, ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
    3 ≤ (free (occ (pos t))).card → (occ (pos t)).card = 2 ^ (free (occ (pos t))).card →
    occ (pos t) ≠ Finset.univ →
    ∃ s, s ≤ C * k ∧ (free (occ (pos (t + s)))).card ≤ (free (occ (pos t))).card ∧
      (occ (pos (t + s))).card < 2 ^ (free (occ (pos (t + s)))).card := by
  refine ⟨5, ?_⟩
  intro d k σ hk pos h t h3 hfull hne
  have hp : pos t (rrAct σ hk t) ∈ occ (pos t) := (mem_occ _ _).2 ⟨_, rfl⟩
  have hex : ∃ j, j ∉ free (occ (pos t)) := by
    by_contra hno
    push Not at hno
    apply hne
    have hfu : free (occ (pos t)) = Finset.univ := Finset.eq_univ_of_forall hno
    have hu : (Finset.univ : Finset (W d)).card = 2 ^ d := by
      simp [Finset.card_univ, Fintype.card_bool]
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (le_of_eq ?_)
    rw [hu, hfull, hfu, Finset.card_univ, Fintype.card_fin]
  obtain ⟨j0, hj0⟩ := hex
  have hl := h.lands t
  rcases mem_ahNext hl with ⟨he, _⟩ | ⟨i, hiA, hq⟩
  · have hm := (ahFlips_full h3 hfull hp j0).2 hj0
    rw [he] at hm
    simp at hm
  · have hi : i ∉ free (occ (pos t)) := (ahFlips_full h3 hfull hp i).1 hiA
    obtain ⟨w, hw⟩ : ∃ w, flip (pos t (rrAct σ hk t)) i = w := ⟨_, rfl⟩
    have hpw : pos t (rrAct σ hk t) = flip w i := by rw [← hw, flip_flip]
    have hv : flip w i ∈ occ (pos t) := by rw [← hpw]; exact hp
    have hstep := h.occ_step t
    rw [hq, hw, hpw] at hstep
    rcases hstep with e | e
    · obtain ⟨m, hm, he⟩ := fr_reachA h h3 hfull hi hv e
      refine ⟨1 + m, by omega, ?_⟩
      rw [show t + (1 + m) = t + 1 + m by omega, he]
      exact fr_finish h3 hfull hv
    · obtain ⟨m, hm, he⟩ := fr_reachB h h3 hfull hi hv e
      refine ⟨1 + m, by omega, ?_⟩
      rw [show t + (1 + m) = t + 1 + m by omega, he]
      exact fr_finish h3 hfull hv

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
