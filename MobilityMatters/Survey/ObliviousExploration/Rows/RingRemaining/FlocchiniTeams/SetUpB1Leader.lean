module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Aperiodic
public import MobilityMatters.Survey.ObliviousExploration.Shared.TakewhileGetCommon

@[expose] public section

/-!
# Set-Up type B1: a leader is a border robot of its block

Subtask of hub task 2403 (FlocchiniTeams/SetUpSafeB1.lean, `playersB1_safe`). [Flocchini2013Ring]
Algorithmica 65(3) 2013, Section 3.2 pp.8-12 (Set-Up types, p.9).

Proof. The configuration is 0/1-valued, so a sequence reads the occupancy itself. With interdistance
`1` a link is a gap of `1`, so `link i` gives `pj (i+1) = pj i + 1` (`chain_fw`, `chain_bw`). Not
every gap is `1`: otherwise `pj (j + kk) = pj j + kk (mod n)` with `0 < kk < n`
(`not_all_links`), so both runs of robot `j` are shorter than `kk`. If robot `j` were linked on
both sides (runs `F, B ≥ 1`), its forward sequence is `1^(F+1) 0 …` and its backward sequence
`1^(B+1) 0 …`; robot `j-1` reads `1^(F+2)` forward and robot `j+1` reads `1^(B+2)` backward, so
whichever sequence is the view of `j`, a neighbour's view is strictly larger (`lexLe_false`,
`lexLe_trans`, `lexLe_vmax_left/right`): `j` is not a leader. The type B1 hypothesis, coprimality
and `j < kk` are not needed (`leader_not_interior` holds for every 0/1 configuration with
`0 < kk < n` and interdistance `1`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| an interior robot is not a leader (interdistance 1) | `LeaderBorderB1.leader_not_interior` | PROVED | propext, Classical.choice, Quot.sound |
| leader linked forward is not linked backward (dmin = 1) | `leader_border_B1` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Transitivity of `lexLe`: `lexLe l m = true` and `lexLe m p = true` give `lexLe l p = true`. Used in `LeaderBorderB1.leader_not_interior` to chain a forward or backward sequence below `vmax` of a neighbour and then below the leader view. -/
theorem LeaderBorderB1.lexLe_trans : ∀ l m p : List ℕ, lexLe l m = true → lexLe m p = true → lexLe l p = true :=
  lexLe_trans_common

/-- Strict witness for `lexLe`: if `A` and `X` agree on positions `i < m`, and at position `m` `A` reads `1` while `X` reads `0`, then `lexLe A X = false` (`A` is strictly larger). Used twice in `LeaderBorderB1.leader_not_interior`, to show that a neighbour of the leader reads one more `1` in the forward (resp. backward) sequence. -/
theorem LeaderBorderB1.lexLe_false : ∀ (m : ℕ) (A X : List ℕ), (∀ i < m, A[i]? = X[i]?) → A[m]? = some 1 →
    X[m]? = some 0 → lexLe A X = false
  | 0, [], _, _, hA, _ => by simp at hA
  | 0, _ :: _, [], _, _, hX => by simp at hX
  | 0, a :: A, x :: X, _, hA, hX => by
    simp at hA hX; subst hA; subst hX; simp [lexLe]
  | m + 1, [], _, _, hA, _ => by simp at hA
  | m + 1, _ :: _, [], _, _, hX => by simp at hX
  | m + 1, a :: A, x :: X, h, hA, hX => by
    have h0 : a = x := by simpa using h 0 (by omega)
    subst h0
    have ih := lexLe_false m A X (fun i hi => by simpa using h (i + 1) (by omega))
      (by simpa using hA) (by simpa using hX)
    simp [lexLe, ih]

/-- The left list is `lexLe`-below `vmax l m`, the larger of the two sequences (the view). Used in `LeaderBorderB1.leader_not_interior` when the view of the leader is its forward sequence; `LeaderBorderB1.lexLe_vmax_right` is the symmetric statement. -/
theorem LeaderBorderB1.lexLe_vmax_left (l m : List ℕ) : lexLe l (vmax l m) = true := by
  unfold vmax; split
  · assumption
  · exact lexLe_refl l

theorem LeaderBorderB1.lexLe_vmax_right (l m : List ℕ) : lexLe m (vmax l m) = true := by
  unfold vmax; split
  · exact lexLe_refl m
  · rename_i h; exact fb_lexLe_total l m (by simpa using h)

theorem LeaderBorderB1.takeWhile_get (p : ℕ → Bool) : ∀ (l : List ℕ) (i : ℕ), i < (l.takeWhile p).length →
    ∃ x, l[i]? = some x ∧ p x = true := takeWhile_get_common p

theorem LeaderBorderB1.takeWhile_stop (p : ℕ → Bool) : ∀ (l : List ℕ), (l.takeWhile p).length < l.length →
    ∃ x, l[(l.takeWhile p).length]? = some x ∧ p x = false
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at h ⊢
      obtain ⟨x, hx, hpx⟩ := takeWhile_stop p l (by simpa using h)
      exact ⟨x, by simpa using hx, hpx⟩
    · rw [List.takeWhile_cons_of_neg ha]
      exact ⟨a, rfl, by simpa using ha⟩

theorem LeaderBorderB1.run_le (p : ℕ → Bool) (K : ℕ) : ((List.range K).takeWhile p).length ≤ K := by
  simpa using (List.takeWhile_sublist p (l := List.range K)).length_le

theorem LeaderBorderB1.run_get (p : ℕ → Bool) (K t : ℕ) (ht : t < ((List.range K).takeWhile p).length) :
    p t = true := by
  obtain ⟨x, hx, hp⟩ := takeWhile_get p (List.range K) t ht
  have htK : t < K := lt_of_lt_of_le ht (run_le p K)
  rw [List.getElem?_range htK] at hx
  cases hx; exact hp

theorem LeaderBorderB1.run_stop (p : ℕ → Bool) (K : ℕ) (h : ((List.range K).takeWhile p).length < K) :
    p ((List.range K).takeWhile p).length = false := by
  obtain ⟨x, hx, hp⟩ := takeWhile_stop p (List.range K) (by simpa using h)
  rw [List.getElem?_range h] at hx
  cases hx; exact hp

theorem LeaderBorderB1.fw_fw (n : ℕ) (x a b : ℕ) : fw n (fw n x a) b = fw n x (a + b) := by
  unfold fw; rw [Nat.mod_add_mod, Nat.add_assoc]

theorem LeaderBorderB1.bw_fw (n : ℕ) (y s : ℕ) (hs : s < n) : bw n (fw n y s) s = y % n := by
  unfold bw fw
  rw [Nat.mod_eq_of_lt hs]
  have : (y + s) % n + n - s = (y + s) % n + (n - s) := by omega
  rw [this, Nat.mod_add_mod, show y + s + (n - s) = y + n by omega, Nat.add_mod_right]

theorem LeaderBorderB1.pj_succ (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (r : ℕ) :
    pj n g (r + 1) = fw n (pj n g r) (gap n g r) := by
  have ha := pj_occupied n g hK r
  have hb := pj_occupied n g hK (r + 1)
  unfold fw gap
  rw [Nat.add_mod_mod, show pj n g r + (pj n g (r + 1) + n - pj n g r) = pj n g (r + 1) + n by
    omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb.1]

theorem LeaderBorderB1.pj_addK (n : ℕ) (g : ℕ → ℕ) (x : ℕ) : pj n g (x + kk n g) = pj n g x := by
  unfold pj; rw [Nat.add_mod_right]

theorem LeaderBorderB1.link_addK (n : ℕ) (g : ℕ → ℕ) (x : ℕ) : link n g (x + kk n g) = link n g x := by
  unfold link gap
  rw [pj_addK, show x + kk n g + 1 = (x + 1) + kk n g by omega, pj_addK]

theorem LeaderBorderB1.rview_mod (n : ℕ) (g : ℕ → ℕ) (x : ℕ) : rview n g (x % kk n g) = rview n g x := by
  unfold rview pj; rw [Nat.mod_mod]

theorem LeaderBorderB1.gap_one (n : ℕ) (g : ℕ → ℕ) (hd : dmin n g = 1) (r : ℕ) (h : link n g r = true) : gap n g r = 1 := by
  simpa [link, hd] using h

theorem LeaderBorderB1.gap_two (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hd : dmin n g = 1) (r : ℕ) (h : link n g r = false) :
    2 ≤ gap n g r := by
  have h1 := dmin_le_gap n g hK r
  have h2 : gap n g r ≠ 1 := by intro e; simp [link, e, hd] at h
  omega

theorem LeaderBorderB1.chain_fw (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hd : dmin n g = 1) (i m : ℕ)
    (h : ∀ s < m, link n g (i + s) = true) :
    ∀ t ≤ m, pj n g (i + t) = fw n (pj n g i) t := by
  intro t
  induction t with
  | zero => intro _; simp [fw, Nat.mod_eq_of_lt (pj_occupied n g hK i).1]
  | succ t ih =>
    intro ht
    rw [← Nat.add_assoc, pj_succ n g hK, gap_one n g hd _ (h t (by omega)), ih (by omega),
      fw_fw]

theorem LeaderBorderB1.chain_bw (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hd : dmin n g = 1) (i m : ℕ) (hm : m ≤ kk n g)
    (h : ∀ s < m, link n g (i + kk n g - 1 - s) = true) :
    ∀ t ≤ m, fw n (pj n g (i + kk n g - t)) t = pj n g i := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.sub_zero, pj_addK]
    simp [fw, Nat.mod_eq_of_lt (pj_occupied n g hK i).1]
  | succ t ih =>
    intro ht
    have e := pj_succ n g hK (i + kk n g - 1 - t)
    rw [gap_one n g hd _ (h t (by omega)),
      show i + kk n g - 1 - t + 1 = i + kk n g - t by omega] at e
    rw [show i + kk n g - (t + 1) = i + kk n g - 1 - t by omega, Nat.add_comm t 1, ← fw_fw,
      ← e, ih (by omega)]

theorem LeaderBorderB1.not_all_links (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hkn : kk n g < n) (hd : dmin n g = 1) (i : ℕ)
    (h : ∀ s < kk n g, link n g (i + s) = true) : False := by
  have e := chain_fw n g hK hd i (kk n g) h (kk n g) le_rfl
  rw [pj_addK] at e
  have hp := (pj_occupied n g hK i).1
  unfold fw at e
  rcases Nat.lt_or_ge (pj n g i + kk n g) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at e; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at e; omega

/-- An interior robot (linked on both sides) is never a leader, when not every gap is `1`. -/
theorem LeaderBorderB1.leader_not_interior (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hkn : kk n g < n)
    (hfree : ∀ x < n, g x ≤ 1) (hd : dmin n g = 1) (j : ℕ) (hl : leader n g j = true)
    (hlink : link n g j = true) (hb : link n g (j + kk n g - 1) = true) : False := by
  have hn : 0 < n := by omega
  have hlead : ∀ j', lexLe (rview n g j') (rview n g j) = true := by
    intro j'
    rw [← rview_mod n g j']
    unfold leader at hl
    rw [List.all_eq_true] at hl
    exact hl _ (List.mem_range.mpr (Nat.mod_lt _ hK))
  have occ1 : ∀ i, g (pj n g i) = 1 := fun i => by
    have h1 := pj_occupied n g hK i
    have h2 := hfree _ h1.1
    omega
  have sF : ∀ x t, t < n → (seqF n g x)[t]? = some (g (fw n x t)) := by
    intro x t ht
    have h1 := hfree _ (Nat.mod_lt (x + t) hn)
    simp only [seqF, List.getElem?_map, List.getElem?_range ht, Option.map_some]
    congr 1
    unfold fw at h1 ⊢
    omega
  have sB : ∀ x t, t < n → (seqB n g x)[t]? = some (g (bw n x t)) := by
    intro x t ht
    have h1 := hfree _ (Nat.mod_lt (x + n - t % n) hn)
    simp only [seqB, List.getElem?_map, List.getElem?_range ht, Option.map_some]
    congr 1
    unfold bw at h1 ⊢
    omega
  -- the forward run
  have hFle : fwdRun n g j ≤ kk n g := run_le (fun t => link n g (j + t)) (kk n g)
  have hF1 : ∀ t < fwdRun n g j, link n g (j + t) = true := fun t ht =>
    run_get (fun t => link n g (j + t)) (kk n g) t ht
  have hFlt : fwdRun n g j < kk n g := by
    by_contra hc
    exact not_all_links n g hK hkn hd j (fun s hs => hF1 s (by omega))
  have hF2 : link n g (j + fwdRun n g j) = false :=
    run_stop (fun t => link n g (j + t)) (kk n g) hFlt
  -- the backward run
  have hBle : bwdRun n g j ≤ kk n g := run_le (fun t => link n g (j + kk n g - 1 - t)) (kk n g)
  have hB1 : ∀ t < bwdRun n g j, link n g (j + kk n g - 1 - t) = true := fun t ht =>
    run_get (fun t => link n g (j + kk n g - 1 - t)) (kk n g) t ht
  have hBlt : bwdRun n g j < kk n g := by
    by_contra hc
    refine not_all_links n g hK hkn hd j (fun s hs => ?_)
    have := hB1 (kk n g - 1 - s) (by omega)
    rwa [show j + kk n g - 1 - (kk n g - 1 - s) = j + s by omega] at this
  have hB2 : link n g (j + kk n g - 1 - bwdRun n g j) = false :=
    run_stop (fun t => link n g (j + kk n g - 1 - t)) (kk n g) hBlt
  set F := fwdRun n g j with hFdef
  set B := bwdRun n g j with hBdef
  have cj := chain_fw n g hK hd j F hF1
  have bj := chain_bw n g hK hd j B (by omega) hB1
  cases hcase : lexLe (seqF n g (pj n g j)) (seqB n g (pj n g j)) with
  | false =>
    -- the view of `j` is its forward sequence; robot `j - 1` reads one more `1` forward
    have hX : rview n g j = seqF n g (pj n g j) := by
      simp only [rview, viewAt, vmax, hcase]; rfl
    have hi : ∀ s < F + 1, link n g (j + kk n g - 1 + s) = true := by
      intro s hs
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simpa using hb
      · rw [show j + kk n g - 1 + s = j + (s - 1) + kk n g by omega, link_addK]
        exact hF1 _ (by omega)
    have ci := chain_fw n g hK hd (j + kk n g - 1) (F + 1) hi
    have hfalse : lexLe (seqF n g (pj n g (j + kk n g - 1))) (seqF n g (pj n g j)) = false := by
      apply lexLe_false (F + 1)
      · intro t ht
        rw [sF _ _ (by omega), sF _ _ (by omega), ← ci t (by omega), ← cj t (by omega), occ1,
          occ1]
      · rw [sF _ _ (by omega), ← ci (F + 1) le_rfl, occ1]
      · rw [sF _ _ (by omega), ← fw_fw, ← cj F le_rfl]
        have := gap_two n g hK hd _ hF2
        rw [between_empty n g (j + F) 1 (by omega) (by omega)]
    have hl' := hlead (j + kk n g - 1)
    have hv : rview n g (j + kk n g - 1) =
        vmax (seqF n g (pj n g (j + kk n g - 1))) (seqB n g (pj n g (j + kk n g - 1))) := rfl
    rw [hX, hv] at hl'
    have htrue := lexLe_trans _ _ _ (lexLe_vmax_left _ _) hl'
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  | true =>
    -- the view of `j` is its backward sequence; robot `j + 1` reads one more `1` backward
    have hX : rview n g j = seqB n g (pj n g j) := by
      simp only [rview, viewAt, vmax, hcase]; rfl
    have hi : ∀ s < B + 1, link n g (j + 1 + kk n g - 1 - s) = true := by
      intro s hs
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · rw [show j + 1 + kk n g - 1 - 0 = j + kk n g by omega, link_addK]; exact hlink
      · rw [show j + 1 + kk n g - 1 - s = j + kk n g - 1 - (s - 1) by omega]
        exact hB1 _ (by omega)
    have ci := chain_bw n g hK hd (j + 1) (B + 1) (by omega) hi
    have bwi : ∀ t ≤ B + 1, bw n (pj n g (j + 1)) t = pj n g (j + 1 + kk n g - t) := by
      intro t ht
      rw [← ci t ht, bw_fw n _ _ (by omega),
        Nat.mod_eq_of_lt (pj_occupied n g hK _).1]
    have bwj : ∀ t ≤ B, bw n (pj n g j) t = pj n g (j + kk n g - t) := by
      intro t ht
      rw [← bj t ht, bw_fw n _ _ (by omega), Nat.mod_eq_of_lt (pj_occupied n g hK _).1]
    have hfalse : lexLe (seqB n g (pj n g (j + 1))) (seqB n g (pj n g j)) = false := by
      apply lexLe_false (B + 1)
      · intro t ht
        rw [sB _ _ (by omega), sB _ _ (by omega), bwi t (by omega), bwj t (by omega), occ1,
          occ1]
      · rw [sB _ _ (by omega), bwi (B + 1) le_rfl, occ1]
      · rw [sB _ _ (by omega)]
        have h2 := gap_two n g hK hd _ hB2
        set r := j + kk n g - 1 - B with hr
        have hy := between_empty n g r (gap n g r - 1) (by omega) (by omega)
        have e := pj_succ n g hK r
        rw [show gap n g r = (gap n g r - 1) + 1 by omega, ← fw_fw,
          show r + 1 = j + kk n g - B by omega] at e
        have e2 := bj B le_rfl
        rw [e, fw_fw, Nat.add_comm 1 B] at e2
        have hlt : fw n (pj n g r) (gap n g r - 1) < n := Nat.mod_lt _ hn
        rw [← e2, bw_fw n _ _ (by omega), Nat.mod_eq_of_lt hlt, hy]
    have hl' := hlead (j + 1)
    have hv : rview n g (j + 1) =
        vmax (seqF n g (pj n g (j + 1))) (seqB n g (pj n g (j + 1))) := rfl
    rw [hX, hv] at hl'
    have htrue := lexLe_trans _ _ _ (lexLe_vmax_right _ _) hl'
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- In a type-B1 configuration with interdistance 1, a leader linked forward is not linked
backward: every leader is a border robot of its block. -/
theorem leader_border_B1 (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .B1)
    (j : ℕ) (hj : j < kk n (cfgOf c)) (hl : leader n (cfgOf c) j = true)
    (hd : dmin n (cfgOf c) = 1) (hlink : link n (cfgOf c) j = true) :
    link n (cfgOf c) (j + kk n (cfgOf c) - 1) = false := by
  -- type B1, coprimality and `j < kk` are not needed: an interior robot is never a leader
  clear hc hK hj
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k (by omega) c hfree
  cases h : link n (cfgOf c) (j + kk n (cfgOf c) - 1)
  · rfl
  · exact (LeaderBorderB1.leader_not_interior n (cfgOf c) (by omega) (by omega) hfree hd j hl hlink h).elim

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
