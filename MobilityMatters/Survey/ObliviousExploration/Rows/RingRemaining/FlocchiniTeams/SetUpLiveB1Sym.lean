module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Aperiodic
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpB1Sym

@[expose] public section

/-!
# type B1, blocks of size other than 2, several leaders: a player exists [Flocchini2013Ring pp.8-9]

Subtask of hub task 2419 (FlocchiniTeams/SetUpLive.lean, `setup_has_player`); hub task 2575.
[Flocchini2013Ring] Algorithmica 65(3) 2013, §3.2 pp.8-9 (Set-Up type B1).

Branch 3 of `playersB1` needs a robot in `C` (a border robot whose mirror is neither itself nor an
index neighbour); the least mirror distance over `C` is then attained (`b1y_foldr_min_mem`).

* Not one leader: two leaders `x ≠ y` with equal views; the configuration is symmetric about
  `pj x + pj y` (`b1s_refl`, aperiodicity), that is the computed `axis` (`b1s_axis`) and
  `mirror x = y`.
* The reflection reverses the robots (`b1y_mirror_step`: the nodes between the mirrors of `i + 1`
  and `i` are empty, so they are consecutive with the same gap); hence `mirror i ≡ c - i (mod k)`
  and the links are symmetric.
* Some link is broken (`b1y_exists_false`, `gcd(n, k) = 1`). With no isolated robot and all blocks
  of size `s` (`s ≥ 3`), the links from a broken one `e` follow the pattern
  `link (e + 1 + t) = false ↔ s ∣ t + 1`, and `s ∣ k` (`b1y_pattern`).
* The symmetry of the links gives `c ≡ 2e + 1 (mod s)`. The first robot `e + 1` of the next block
  is in `C` unless `c - 2(e + 1) ≡ -1 (mod k)`; then its last robot `e + s` is in `C` unless
  `k ∣ 2s`, i.e. `k = s` or `k = 2s`. In that case every block contains `x` or `y` (`b1y_bwdRun`
  computes `firstOf`), so every block is leading, against type B1.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| Type B1, blocks of size other than 2, not exactly one leader: some robot is a Set-Up player | `setup_player_B1_sym` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- If `P u` holds for every `u < t` and `P t` fails, with `t < K`, then the maximal initial run of `P` in `List.range K` (the `takeWhile`) has length exactly `t`. -/
theorem b1y_run_eq (P : ℕ → Bool) (K t : ℕ) (ht : t < K) (h : ∀ u < t, P u = true)
    (hf : P t = false) : ((List.range K).takeWhile P).length = t := by
  rcases Nat.lt_trichotomy ((List.range K).takeWhile P).length t with h1 | h1 | h1
  · have := b1s_run_stop P K (by omega)
    rw [h _ h1] at this; exact absurd this (by simp)
  · exact h1
  · have := b1s_run_get P K t h1
    rw [hf] at this; exact absurd this (by simp)

/-- The minimum of a nonempty list of naturals, all at most `n`, computed as `l.foldr min n`, is a member of the list. -/
theorem b1y_foldr_min_mem (n : ℕ) : ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, x ≤ n) →
    l.foldr min n ∈ l
  | [], h, _ => absurd rfl h
  | a :: l, _, hl => by
    simp only [List.foldr_cons]
    by_cases hl0 : l = []
    · subst hl0
      simp only [List.foldr_nil, List.mem_singleton]
      exact min_eq_left (hl a (by simp))
    · have ih := b1y_foldr_min_mem n l hl0 (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      rcases min_choice a (l.foldr min n) with e | e
      · rw [e]; simp
      · rw [e]; exact List.mem_cons_of_mem _ ih

/-- For `0 < K` and `u < K`, stepping forward from `u` by `(i % K + K - u) % K` and reducing mod `K` lands on `i % K`: every residue is reached from `u`. -/
theorem b1y_cover (K u i : ℕ) (hK : 0 < K) (hu : u < K) :
    (u + (i % K + K - u) % K) % K = i % K := by
  have hi := Nat.mod_lt i hK
  rcases Nat.lt_or_ge (i % K) u with h | h
  · rw [Nat.mod_eq_of_lt (show i % K + K - u < K by omega),
      show u + (i % K + K - u) = i % K + K by omega, Nat.add_mod_right, Nat.mod_mod]
  · rw [show i % K + K - u = (i % K - u) + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i % K - u < K by omega), show u + (i % K - u) = i % K by omega,
      Nat.mod_mod]

/-- The link bit `link n g` depends only on the residue mod `kk n g`: if the casts of `a` and `b` agree in `ZMod (kk n g)`, then `link n g a = link n g b`. -/
theorem b1y_link_z (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : (a : ZMod (kk n g)) = b) :
    link n g a = link n g b :=
  b1s_link_congr n g a b ((ZMod.natCast_eq_natCast_iff' a b _).mp h)

/-- With `gcd(n, k) = 1` some link is broken. -/
theorem b1y_exists_false (n k : ℕ) [NeZero n] (hc : Nat.Coprime n k) (g : ℕ → ℕ)
    (hK : kk n g = k) (hk2 : 2 ≤ k) : ∃ e < kk n g, link n g e = false := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hK0 : 0 < kk n g := by omega
  by_contra hcon
  have hall : ∀ r, gap n g r = dmin n g := by
    intro r
    have h : link n g (r % kk n g) = true := by
      cases hh : link n g (r % kk n g) with
      | true => rfl
      | false => exact absurd ⟨_, Nat.mod_lt _ hK0, hh⟩ hcon
    rw [b1s_link_congr n g _ r (Nat.mod_mod _ _)] at h
    simpa [link] using h
  have chain : ∀ t : ℕ, ((pj n g t : ℕ) : ZMod n) = pj n g 0 + t * dmin n g := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [b1s_pj_succ n g hK0, ih, hall]; push_cast; ring
  have e := chain (kk n g)
  have e0 : pj n g (kk n g) = pj n g 0 := by simpa using b1s_pj_addK n g 0
  rw [e0] at e
  have h0 : ((kk n g * dmin n g : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -e
  rw [ZMod.natCast_eq_zero_iff, hK] at h0
  have hd : n ∣ dmin n g := Nat.Coprime.dvd_of_dvd_mul_left hc h0
  have hpos := b1s_dmin_pos n g hn (by omega)
  have hlt : dmin n g < n := by rw [← hall 0]; exact Nat.mod_lt _ hn
  exact absurd (Nat.le_of_dvd hpos hd) (by omega)

/-- One block step of the link pattern. Assume `kk n g > 0`, a broken link `e`, no isolated robot (`hiso`: a broken link just before `u` forces `link u = true`), and every block of size `s`. If the link at `e + m * s` is broken, then `2 ≤ s`, the next `s - 1` links after `e + 1 + m * s` are all intact, and the link at `e + (m + 1) * s` is broken again. -/
theorem b1y_step (n : ℕ) (g : ℕ → ℕ) (hK0 : 0 < kk n g) (s e : ℕ) (he : link n g e = false)
    (hiso : ∀ u, link n g (u + kk n g - 1) = false → link n g u = true)
    (hbs : ∀ i < kk n g, bsize n g i = s) (m : ℕ) (hm : link n g (e + m * s) = false) :
    2 ≤ s ∧ (∀ r < s - 1, link n g (e + 1 + m * s + r) = true) ∧
      link n g (e + (m + 1) * s) = false := by
  obtain ⟨u, hu⟩ : ∃ u, u = (e + 1 + m * s) % kk n g := ⟨_, rfl⟩
  have huK : u < kk n g := by rw [hu]; exact Nat.mod_lt _ hK0
  have hcong : ∀ r, link n g (u + r) = link n g (e + 1 + m * s + r) := fun r =>
    b1s_link_congr n g _ _ (by rw [hu, Nat.mod_add_mod])
  have hprev : link n g (u + kk n g - 1) = false := by
    rw [b1s_link_congr n g _ (e + m * s) ?_]
    · exact hm
    rw [hu, b1s_mod_pred _ _ hK0, show e + 1 + m * s + kk n g - 1 = e + m * s + kk n g by omega,
      Nat.add_mod_right]
  have hlu : link n g u = true := hiso u hprev
  have hb0 : bwdRun n g u = 0 := by
    unfold bwdRun
    apply b1s_takeWhile_zero _ hK0
    show link n g (u + kk n g - 1 - 0) = false
    rw [Nat.sub_zero]; exact hprev
  have hbsu := hbs u huK
  unfold bsize at hbsu
  rw [hb0] at hbsu
  have hle := b1s_run_le (fun t => link n g (u + t)) (kk n g)
  have hlt : fwdRun n g u < kk n g := by
    rcases Nat.lt_or_ge (fwdRun n g u) (kk n g) with h | h
    · exact h
    · exfalso
      have hall : ∀ t < kk n g, link n g (u + t) = true := fun t ht =>
        b1s_run_get (fun t => link n g (u + t)) (kk n g) t (by unfold fwdRun at h; omega)
      have := hall _ (Nat.mod_lt (e % kk n g + kk n g - u) hK0)
      rw [b1s_link_congr n g _ e (by rw [b1y_cover _ _ _ hK0 huK])] at this
      rw [he] at this; exact absurd this (by simp)
  have hstop : link n g (u + fwdRun n g u) = false :=
    b1s_run_stop (fun t => link n g (u + t)) (kk n g) hlt
  have hrun : ∀ r < fwdRun n g u, link n g (u + r) = true := fun r hr =>
    b1s_run_get (fun t => link n g (u + t)) (kk n g) r hr
  have hf1 : 1 ≤ fwdRun n g u := by
    rcases Nat.eq_zero_or_pos (fwdRun n g u) with h | h
    · rw [h, Nat.add_zero, hlu] at hstop; exact absurd hstop (by simp)
    · exact h
  have hfs : fwdRun n g u = s - 1 := by omega
  refine ⟨by omega, fun r hr => ?_, ?_⟩
  · rw [← hcong]; exact hrun r (by omega)
  · have hms : (m + 1) * s = m * s + s := by ring
    rw [show e + (m + 1) * s = e + 1 + m * s + (s - 1) by omega, ← hcong, ← hfs]
    exact hstop

/-- Link pattern from a broken link `e`, under the hypotheses of `b1y_step` (no isolated robot, all blocks of size `s`). Then `2 ≤ s`, `s ∣ kk n g`, and for every `t`, `link n g (e + 1 + t)` is broken exactly when `s ∣ t + 1`. -/
theorem b1y_pattern (n : ℕ) (g : ℕ → ℕ) (hK0 : 0 < kk n g) (s e : ℕ) (he : link n g e = false)
    (hiso : ∀ u, link n g (u + kk n g - 1) = false → link n g u = true)
    (hbs : ∀ i < kk n g, bsize n g i = s) :
    2 ≤ s ∧ s ∣ kk n g ∧ ∀ t, (link n g (e + 1 + t) = false ↔ (t + 1) % s = 0) := by
  have hall : ∀ m, link n g (e + m * s) = false := by
    intro m
    induction m with
    | zero => simpa using he
    | succ m ih => exact (b1y_step n g hK0 s e he hiso hbs m ih).2.2
  have hs2 := (b1y_step n g hK0 s e he hiso hbs 0 (hall 0)).1
  have hpat : ∀ t, (link n g (e + 1 + t) = false ↔ (t + 1) % s = 0) := by
    intro t
    have hdm := Nat.mod_add_div t s
    have hr := Nat.mod_lt t (by omega : 0 < s)
    obtain ⟨-, hrun, hend⟩ := b1y_step n g hK0 s e he hiso hbs (t / s) (hall (t / s))
    have hcm : t / s * s = s * (t / s) := mul_comm _ _
    rcases Nat.lt_or_ge (t % s) (s - 1) with h | h
    · have e1 := hrun (t % s) h
      rw [show e + 1 + t / s * s + t % s = e + 1 + t by omega] at e1
      rw [e1]
      simp only [Bool.true_eq_false, false_iff]
      rw [show t + 1 = (t % s + 1) + s * (t / s) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · have hms : (t / s + 1) * s = s * (t / s) + s := by ring
      rw [show e + 1 + t = e + (t / s + 1) * s by omega, hend]
      simp only [true_iff]
      rw [show t + 1 = s * (t / s + 1) by rw [mul_add, mul_one]; omega, Nat.mul_mod_right]
  refine ⟨hs2, ?_, hpat⟩
  have := (hpat (kk n g - 1)).mp (by
    rw [show e + 1 + (kk n g - 1) = e + kk n g by omega,
      b1s_link_congr n g _ e (Nat.add_mod_right _ _)]
    exact he)
  rw [Nat.sub_add_cancel hK0] at this
  exact Nat.dvd_of_mod_eq_zero this

/-- The reflection reverses the order of the robots. -/
theorem b1y_mirror_step (n : ℕ) [NeZero n] (g : ℕ → ℕ) (cnt : ZMod n → ℕ)
    (hg : ∀ x : ℕ, g x = cnt x) (hK2 : 2 ≤ kk n g) (a0 : ℕ) (hax : axis n g = a0)
    (hr : ∀ y, cnt ((a0 : ZMod n) - y) = cnt y) (i : ℕ) :
    (mirror n g (i + 1) + 1) % kk n g = mirror n g i ∧
      gap n g (mirror n g (i + 1)) = gap n g i := by
  have hK0 : 0 < kk n g := by omega
  have hmir := b1s_mirror n g cnt hg hK0 a0 hax hr
  obtain ⟨hm1, hp1⟩ := hmir (i + 1)
  obtain ⟨hm0, hp0⟩ := hmir i
  generalize mirror n g (i + 1) = m at hm1 hp1 ⊢
  generalize mirror n g i = mi at hm0 hp0 ⊢
  have hocc : ∀ x, cnt (pj n g x : ZMod n) ≠ 0 := by
    intro x; have := (pj_occupied n g hK0 x).2; rw [hg] at this; omega
  have hsucc := b1s_pj_succ n g hK0 i
  have hpos : (pj n g mi : ZMod n) = pj n g m + gap n g i := by
    rw [hp0, hp1, hsucc]; ring
  have hemp : ∀ t, 0 < t → t < gap n g i → cnt ((pj n g m : ZMod n) + t) = 0 := by
    intro t ht0 ht
    have h := between_empty n g i (gap n g i - t) (by omega) (by omega)
    rw [hg, b1s_fw_cast] at h
    have h2 := hr ((pj n g i : ZMod n) + ((gap n g i - t : ℕ) : ZMod n))
    rw [h] at h2
    rw [show (pj n g m : ZMod n) + t = a0 - ((pj n g i : ZMod n) + ((gap n g i - t : ℕ) : ZMod n))
      by rw [hp1, hsucc, Nat.cast_sub ht.le]; ring]
    exact h2
  have hgi := gap_pos n g hK2 i
  have hgm := gap_pos n g hK2 m
  have hgap : gap n g m = gap n g i := by
    rcases Nat.lt_trichotomy (gap n g m) (gap n g i) with h | h | h
    · exfalso
      have := hemp (gap n g m) hgm h
      rw [← b1s_pj_succ n g hK0 m] at this
      exact hocc _ this
    · exact h
    · exfalso
      have := between_empty n g m (gap n g i) hgi h
      rw [hg, b1s_fw_cast, ← hpos] at this
      exact hocc _ this
  refine ⟨?_, hgap⟩
  have e1 : ((pj n g (m + 1) : ℕ) : ZMod n) = pj n g mi := by
    rw [b1s_pj_succ n g hK0, hgap, hpos]
  have e2 := b1s_natCast_inj (pj_occupied n g hK0 _).1 (pj_occupied n g hK0 _).1 e1
  rw [b1s_pj_congr n g (m + 1) ((m + 1) % kk n g) (Nat.mod_mod _ _).symm] at e2
  exact b1s_pj_inj n g hK0 _ _ (Nat.mod_lt _ hK0) hm0 e2

/-- Sufficient condition for membership in `C`. For a robot `j < kk n g` whose mirror is also `< kk n g`, with `link j` different from the link just before it (a border robot), if `mirror j - j` is none of `0`, `1`, `-1` in `ZMod (kk n g)` (the mirror is neither itself nor an index neighbour), then `b1sC n g j = true`. -/
theorem b1y_C (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (hj : j < kk n g) (hm : mirror n g j < kk n g)
    (hb : link n g j ≠ link n g (j + kk n g - 1))
    (h0 : ((mirror n g j : ℕ) : ZMod (kk n g)) - j ≠ 0)
    (h1 : ((mirror n g j : ℕ) : ZMod (kk n g)) - j ≠ 1)
    (h2 : ((mirror n g j : ℕ) : ZMod (kk n g)) - j ≠ -1) : b1sC n g j = true := by
  have hc : ((mirror n g j + kk n g - j : ℕ) : ZMod (kk n g)) = mirror n g j - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨hb, ?_⟩, ?_⟩, ?_⟩
  · intro e; apply h0; rw [e, sub_self]
  · intro e; apply h1
    rw [← hc, ← ZMod.natCast_mod (mirror n g j + kk n g - j), e, Nat.cast_one]
  · intro e; apply h2
    rw [← hc, ← ZMod.natCast_mod (mirror n g j + kk n g - j), e, Nat.cast_sub (by omega),
      ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- Backward run length in the periodic link pattern. Given a broken link `e`, block size `s` with `1 ≤ s ≤ kk n g`, and the pattern `link (e + 1 + t) = false ↔ (t + 1) % s = 0`, the backward run `bwdRun` at node index `(e + 1 + t) % kk n g` equals `t % s`: the position of that robot within its block. -/
theorem b1y_bwdRun (n : ℕ) (g : ℕ → ℕ) (hK0 : 0 < kk n g) (s e : ℕ)
    (he : link n g e = false) (hs1 : 1 ≤ s) (hsK : s ≤ kk n g)
    (hpat : ∀ t, (link n g (e + 1 + t) = false ↔ (t + 1) % s = 0)) (t : ℕ) :
    bwdRun n g ((e + 1 + t) % kk n g) = t % s := by
  unfold bwdRun
  have hts := Nat.mod_lt t (by omega : 0 < s)
  have hle := Nat.mod_le t s
  have hdm := Nat.mod_add_div t s
  have hjK := Nat.mod_lt (e + 1 + t) hK0
  apply b1y_run_eq _ _ _ (by omega)
  · intro u hu
    show link n g ((e + 1 + t) % kk n g + kk n g - 1 - u) = true
    rw [b1s_link_congr n g _ (e + 1 + (t - u - 1)) ?_]
    · cases h : link n g (e + 1 + (t - u - 1)) with
      | true => rfl
      | false =>
        have := (hpat _).mp h
        rw [show t - u - 1 + 1 = (t % s - u) + s * (t / s) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at this
        omega
    · rw [show (e + 1 + t) % kk n g + kk n g - 1 - u =
          (e + 1 + t) % kk n g + (kk n g - 1 - u) by omega,
        Nat.mod_add_mod, show e + 1 + t + (kk n g - 1 - u) = e + 1 + (t - u - 1) + kk n g by omega,
        Nat.add_mod_right]
  · show link n g ((e + 1 + t) % kk n g + kk n g - 1 - t % s) = false
    rcases Nat.lt_or_ge (t % s) t with h | h
    · rw [b1s_link_congr n g _ (e + 1 + (t - t % s - 1)) ?_]
      · apply (hpat _).mpr
        rw [show t - t % s - 1 + 1 = s * (t / s) by omega, Nat.mul_mod_right]
      · rw [show (e + 1 + t) % kk n g + kk n g - 1 - t % s =
            (e + 1 + t) % kk n g + (kk n g - 1 - t % s) by omega,
          Nat.mod_add_mod, show e + 1 + t + (kk n g - 1 - t % s) =
            e + 1 + (t - t % s - 1) + kk n g by omega,
          Nat.add_mod_right]
    · rw [b1s_link_congr n g _ e ?_]
      · exact he
      · rw [show (e + 1 + t) % kk n g + kk n g - 1 - t % s =
            (e + 1 + t) % kk n g + (kk n g - 1 - t % s) by omega,
          Nat.mod_add_mod, show e + 1 + t + (kk n g - 1 - t % s) = e + kk n g by omega,
          Nat.add_mod_right]

/-- Index arithmetic: for `e, i < K`, the offset `t = (i + (K - 1 - e)) % K` satisfies `(e + 1 + t) % K = i`, so every robot index `i` is `e + 1 + t` for a unique offset `t < K`. -/
theorem b1y_t (K e i : ℕ) (he : e < K) (hi : i < K) :
    (e + 1 + (i + (K - 1 - e)) % K) % K = i := by
  rw [Nat.add_mod_mod, show e + 1 + (i + (K - 1 - e)) = i + K by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hi]

/-- Core of the B1 symmetric case. With `17 ≤ k < n`, `gcd(n, k) = 1`, at most one robot per node (`cnt ≤ 1`, `kk n g = k`), type B1, a number of leaders other than one, and first block size other than 2, some robot `j < kk n g` lies in `C` (`b1sC n g j = true`). The proof takes two leaders that are mirror images, derives the link pattern and `c ≡ 2e + 1 (mod s)`, and shows that the first or last robot of the block after a broken link is in `C`; the leftover case `k ∣ 2s` would make every block leading, contradicting type B1. -/
theorem b1y_core (n k : ℕ) [NeZero n] (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (cnt : ZMod n → ℕ) (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x : ℕ, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1) (hK : kk n g = k) (hB : kind n g = .B1)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) (h2 : bsize n g 0 ≠ 2) :
    ∃ j < kk n g, b1sC n g j = true := by
  have hn : 0 < n := by omega
  have hK0 : 0 < kk n g := by omega
  have hK2 : 2 ≤ kk n g := by omega
  have : NeZero (kk n g) := ⟨by omega⟩
  have hbs := b1s_kind n g hB
  obtain ⟨hiso0, j0, hj0, hlead0⟩ : (∀ i < kk n g, isolated n g i = false) ∧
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
  -- two leaders, mirror of each other
  obtain ⟨x, hx, hmax⟩ := b1s_exists_max (rview n g) (robots n g) (by
    unfold robots
    intro h
    have := congrArg List.length h
    simp at this
    omega)
  have hxK : x < kk n g := by simpa [robots] using hx
  have hlx : leader n g x = true := List.all_eq_true.mpr (fun y hy => hmax y hy)
  have hxL : x ∈ (robots n g).filter (leader n g) := List.mem_filter.mpr ⟨hx, hlx⟩
  have hnd : ((robots n g).filter (leader n g)).Nodup := List.Nodup.filter _ List.nodup_range
  obtain ⟨y, hyL, hyx⟩ : ∃ y ∈ (robots n g).filter (leader n g), y ≠ x := by
    by_contra hcon
    push Not at hcon
    have h1 := List.eq_replicate_iff.mpr ⟨rfl, hcon⟩
    have h2 : ((robots n g).filter (leader n g)).length ≤ 1 := by
      have := hnd
      rw [h1] at this
      exact List.nodup_replicate.mp this
    have h3 := List.length_pos_of_mem hxL
    omega
  have hy := List.mem_filter.mp hyL
  have hyK : y < kk n g := by simpa [robots] using hy.1
  have hly : leader n g y = true := hy.2
  have v1 : lexLe (rview n g y) (rview n g x) = true := hmax y hy.1
  have v2 : lexLe (rview n g x) (rview n g y) = true := List.all_eq_true.mp hy.2 x hx
  have hv : rview n g x = rview n g y := b1s_lexLe_antisymm _ _ v2 v1
  have hpne : ((pj n g x : ℕ) : ZMod n) ≠ pj n g y := fun e =>
    hyx (b1s_pj_inj n g hK0 _ _ hxK hyK (b1s_natCast_inj (pj_occupied n g hK0 x).1
      (pj_occupied n g hK0 y).1 e)).symm
  have hr := b1s_refl n k hc cnt hsum g hg h1 _ _ hpne hv
  have hax := b1s_axis n k hc cnt hsum g hg _ (Nat.mod_lt _ hn) hr
  have hmir := b1s_mirror n g cnt hg hK0 _ hax hr
  have hmxy : mirror n g x = y := by
    apply b1s_pj_inj n g hK0 _ _ (hmir x).1 hyK
    apply b1s_natCast_inj (pj_occupied n g hK0 _).1 (pj_occupied n g hK0 _).1
    rw [(hmir x).2, ZMod.natCast_mod, Nat.cast_add]; ring
  have hstep := b1y_mirror_step n g cnt hg hK2 _ hax hr
  -- mirror on indices: `i ↦ c - i`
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
  generalize ((mirror n g 0 : ℕ) : ZMod (kk n g)) = c at hphi
  -- the link pattern
  obtain ⟨e, heK, he⟩ := b1y_exists_false n k hc g hK (by omega)
  obtain ⟨hs2, hsK, hpat⟩ := b1y_pattern n g hK0 (bsize n g 0) e he hiso hbs
  generalize bsize n g 0 = s at hs2 hsK hpat h2 hbs
  have hs3 : 3 ≤ s := by omega
  have hsle : s ≤ kk n g := Nat.le_of_dvd hK0 hsK
  have hles : link n g (e + s) = false := by
    have := (hpat (s - 1)).mpr (by rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
    rwa [show e + 1 + (s - 1) = e + s by omega] at this
  -- reduction mod `s`
  let ψ := ZMod.castHom hsK (ZMod s)
  have hψn : ∀ m : ℕ, ψ (m : ZMod (kk n g)) = (m : ZMod s) := fun m => map_natCast ψ m
  have hs0 : ((s : ℕ) : ZMod s) = 0 := ZMod.natCast_self s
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
  -- the symmetry of the links gives `c ≡ 2e + 1 (mod s)`
  have hsym : ψ c - 2 * (e : ZMod s) - 1 = 0 := by
    have hlk : link n g (mirror n g (e + s + 1)) = false := by
      unfold link; rw [(hstep (e + s)).2]; exact hles
    obtain ⟨t', ht'⟩ : ∃ t', t' = (((mirror n g (e + s + 1) : ℕ) : ZMod (kk n g)) -
        ((e + 1 : ℕ) : ZMod (kk n g))).val := ⟨_, rfl⟩
    have hc' : ((e + 1 + t' : ℕ) : ZMod (kk n g)) = mirror n g (e + s + 1) := by
      rw [Nat.cast_add, ht', ZMod.natCast_zmod_val]; ring
    rw [← b1y_link_z n g _ _ hc'] at hlk
    have h3 := (hpat t').mp hlk
    have h4 : ((t' + 1 : ℕ) : ZMod s) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h3
    have h5 : ((t' : ℕ) : ZMod (kk n g)) = c - ((e + s + 1 : ℕ) : ZMod (kk n g)) -
        ((e + 1 : ℕ) : ZMod (kk n g)) := by
      rw [ht', ZMod.natCast_zmod_val, hphi]
    have h6 := congrArg ψ h5
    rw [hψn, map_sub, map_sub, hψn, hψn] at h6
    push_cast at h4 h6
    rw [hs0] at h6
    linear_combination h4 - h6
  -- the first robot of the block after `e`
  obtain ⟨j, hj⟩ : ∃ j, j = (e + 1) % kk n g := ⟨_, rfl⟩
  have hjK : j < kk n g := by rw [hj]; exact Nat.mod_lt _ hK0
  have hjz : ((j : ℕ) : ZMod (kk n g)) = ((e + 1 : ℕ) : ZMod (kk n g)) := by
    rw [hj, ZMod.natCast_mod]
  have hbj : link n g j ≠ link n g (j + kk n g - 1) := by
    have a : link n g j = true := by
      rw [hj, b1s_link_congr n g _ (e + 1 + 0) (by simp)]
      cases h : link n g (e + 1 + 0) with
      | true => rfl
      | false =>
        have := (hpat 0).mp h
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at this
        exact absurd this (by norm_num)
    have b : link n g (j + kk n g - 1) = false := by
      rw [hj, b1s_link_congr n g _ e ?_]
      · exact he
      rw [b1s_mod_pred _ _ hK0, show e + 1 + kk n g - 1 = e + kk n g by omega, Nat.add_mod_right]
    rw [a, b]; simp
  have hdj : ((mirror n g j : ℕ) : ZMod (kk n g)) - j = c - 2 * ((e + 1 : ℕ) : ZMod (kk n g)) := by
    rw [hphi, hjz]; ring
  have hψd : ψ (c - 2 * ((e + 1 : ℕ) : ZMod (kk n g))) = -1 := by
    rw [map_sub, map_mul, hψn, map_ofNat]; push_cast; linear_combination hsym
  by_cases hd0 : c - 2 * ((e + 1 : ℕ) : ZMod (kk n g)) ≠ -1
  · refine ⟨j, hjK, b1y_C n g j hjK (hmir j).1 hbj ?_ ?_ ?_⟩
    · rw [hdj]; intro h; rw [h, map_zero] at hψd
      exact hne1 (by linear_combination hψd)
    · rw [hdj]; intro h; rw [h, map_one] at hψd
      exact hne2 (by linear_combination hψd)
    · rw [hdj]; exact hd0
  push Not at hd0
  -- the last robot of that block
  obtain ⟨j', hj'⟩ : ∃ j', j' = (e + s) % kk n g := ⟨_, rfl⟩
  have hj'K : j' < kk n g := by rw [hj']; exact Nat.mod_lt _ hK0
  have hj'z : ((j' : ℕ) : ZMod (kk n g)) = ((e + s : ℕ) : ZMod (kk n g)) := by
    rw [hj', ZMod.natCast_mod]
  have hbj' : link n g j' ≠ link n g (j' + kk n g - 1) := by
    have a : link n g j' = false := by
      rw [hj', b1s_link_congr n g _ (e + s) (Nat.mod_mod _ _)]; exact hles
    have b : link n g (j' + kk n g - 1) = true := by
      rw [hj', b1s_link_congr n g _ (e + 1 + (s - 2)) ?_]
      · cases h : link n g (e + 1 + (s - 2)) with
        | true => rfl
        | false =>
          have := (hpat _).mp h
          rw [show s - 2 + 1 = s - 1 by omega, Nat.mod_eq_of_lt (by omega)] at this
          omega
      rw [b1s_mod_pred _ _ hK0, show e + s + kk n g - 1 = e + 1 + (s - 2) + kk n g by omega,
        Nat.add_mod_right]
    rw [a, b]; simp
  have hdj' : ((mirror n g j' : ℕ) : ZMod (kk n g)) - j' = 1 - 2 * ((s : ℕ) : ZMod (kk n g)) := by
    rw [hphi, hj'z]; push_cast at hd0 ⊢; linear_combination hd0
  have hψs : ψ (1 - 2 * ((s : ℕ) : ZMod (kk n g))) = 1 := by
    rw [map_sub, map_mul, hψn, map_ofNat, map_one, hs0]; ring
  by_cases hd1 : 1 - 2 * ((s : ℕ) : ZMod (kk n g)) ≠ 1
  · refine ⟨j', hj'K, b1y_C n g j' hj'K (hmir j').1 hbj' ?_ ?_ ?_⟩
    · rw [hdj']; intro h; rw [h, map_zero] at hψs; exact hne1 hψs.symm
    · rw [hdj']; exact hd1
    · rw [hdj']; intro h; rw [h, map_neg, map_one] at hψs
      exact hne2 (by linear_combination -hψs)
  push Not at hd1
  -- the remaining case: `k ∣ 2 s`, so `k = s` or `k = 2 s`; every block has a leader
  exfalso
  have h2s : kk n g ∣ 2 * s := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; linear_combination -hd1
  have hKs : kk n g = s ∨ kk n g = 2 * s := by
    obtain ⟨q, hq⟩ := hsK
    have hle2 := Nat.le_of_dvd (by omega) h2s
    rcases q with _ | _ | _ | q
    · simp at hq; omega
    · left; simpa using hq
    · right; rw [hq]; ring
    · exfalso
      have : s * (q + 1 + 1 + 1) = s * q + 3 * s := by ring
      have : 0 ≤ s * q := Nat.zero_le _
      omega
  have hnl : ∀ j' < kk n g, leader n g j' = true → firstOf n g j' ≠ firstOf n g j0 := by
    intro j' hj' hl' e'
    unfold leading at hlead0
    have := List.any_eq_false.mp hlead0 j' (List.mem_range.mpr hj')
    simp [e', hiso0 j' hj', hl'] at this
  have hfo : ∀ t < kk n g, ((firstOf n g ((e + 1 + t) % kk n g) : ℕ) : ZMod (kk n g)) =
      ((e + 1 + (if t < s then 0 else s) : ℕ) : ZMod (kk n g)) := by
    intro t ht
    have hb := b1y_bwdRun n g hK0 s e he (by omega) hsle hpat t
    unfold firstOf
    rw [hb, ZMod.natCast_mod, Nat.cast_sub (by have := Nat.mod_lt t (by omega : 0 < s); omega),
      Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]; push_cast; ring
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
  have hfoK : ∀ i, firstOf n g i < kk n g := fun i => Nat.mod_lt _ hK0
  -- the coordinates of `x`, `y`, `j0`
  set tx := (x + (kk n g - 1 - e)) % kk n g with htx
  set ty := (y + (kk n g - 1 - e)) % kk n g with hty
  set tj := (j0 + (kk n g - 1 - e)) % kk n g with htj
  have htxK : tx < kk n g := Nat.mod_lt _ hK0
  have htyK : ty < kk n g := Nat.mod_lt _ hK0
  have htjK : tj < kk n g := Nat.mod_lt _ hK0
  have ex := b1y_t (kk n g) e x heK hxK
  have ey := b1y_t (kk n g) e y heK hyK
  have ej := b1y_t (kk n g) e j0 heK hj0
  rw [← htx] at ex; rw [← hty] at ey; rw [← htj] at ej
  have hxy : (kk n g) ∣ tx + ty + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have a := congrArg (fun z : ℕ => (z : ZMod (kk n g))) ex
    have b := congrArg (fun z : ℕ => (z : ZMod (kk n g))) ey
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one] at a b
    have hcy := hphi x
    rw [hmxy] at hcy
    push_cast at hd0 ⊢
    linear_combination a + b + hcy + hd0
  have hsum1 : tx + ty + 1 = kk n g := by
    obtain ⟨q, hq⟩ := hxy
    rcases q with _ | _ | q
    · simp at hq
    · simpa using hq
    · have : kk n g * (q + 1 + 1) = kk n g * q + 2 * kk n g := by ring
      have : 0 ≤ kk n g * q := Nat.zero_le _
      omega
  have fx := hfo tx htxK
  have fy := hfo ty htyK
  have fj := hfo tj htjK
  rw [ex] at fx; rw [ey] at fy; rw [ej] at fj
  have hcase : ((tx < s) ↔ (tj < s)) ∨ ((ty < s) ↔ (tj < s)) := by
    by_cases a : tx < s <;> by_cases b : tj < s <;> by_cases d : ty < s <;> simp [a, b, d] <;>
      omega
  rcases hcase with h | h
  · apply hnl x hxK hlx
    apply b1s_natCast_inj (hfoK x) (hfoK j0)
    rw [fx, fj]; simp only [h]
  · apply hnl y hyK hly
    apply b1s_natCast_inj (hfoK y) (hfoK j0)
    rw [fy, fj]; simp only [h]

/-- Type B1, blocks of size other than 2, not exactly one leader: some robot is a Set-Up player. -/
theorem setup_player_B1_sym (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1)
    (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2) :
    ∃ i : Fin k, ∃ y < n, ((c i).val, y) ∈ setupPlayers n (cfgOf c) := by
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
  have hK := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n (cfgOf c) := by omega
  obtain ⟨j, hj, hC⟩ := b1y_core n k hk hkn hc (ringCount c) hsum (cfgOf c) (fun _ => rfl) h1
    hK hB hL h2
  -- the least mirror distance is attained in `C`
  have hjC : j ∈ (robots n (cfgOf c)).filter (b1sC n (cfgOf c)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj, hC⟩
  have hmin := b1y_foldr_min_mem n
    (((robots n (cfgOf c)).filter (b1sC n (cfgOf c))).map (b1sDist n (cfgOf c)))
    (by intro h; have := List.map_eq_nil_iff.mp h; rw [this] at hjC; simp at hjC)
    (by
      intro z hz
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hz
      unfold b1sDist
      exact le_trans (min_le_left _ _) (Nat.mod_lt _ hn).le)
  obtain ⟨jm, hjm, hdm⟩ := List.mem_map.mp hmin
  have hmem : (pj n (cfgOf c) jm, outward n (cfgOf c) jm) ∈ playersB1 n (cfgOf c) := by
    unfold playersB1
    simp only [hL, h2, ↓reduceIte]
    exact List.mem_map.mpr ⟨jm, List.mem_filter.mpr ⟨hjm, beq_iff_eq.mpr hdm⟩, rfl⟩
  obtain ⟨hlt, hpos⟩ := pj_occupied n (cfgOf c) hK0 jm
  obtain ⟨i, hci⟩ : ∃ i : Fin k, (c i).val = pj n (cfgOf c) jm := by
    generalize pj n (cfgOf c) jm = z at hlt hpos ⊢
    unfold cfgOf ringCount at hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]⟩
  refine ⟨i, outward n (cfgOf c) jm, ?_, ?_⟩
  · unfold outward bw fw; split <;> exact Nat.mod_lt _ hn
  rw [hci]
  unfold setupPlayers
  rw [hB]
  exact hmem

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
