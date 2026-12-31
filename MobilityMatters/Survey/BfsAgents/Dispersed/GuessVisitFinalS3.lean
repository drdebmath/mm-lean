module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccessCast
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccessOk

@[expose] public section

/-!
# bfs-agents / dispersed: the convergecast S3 completes at every root below the caps (GuessVisitFinalS3.lean, gvFin_s3) (piece of hub task 3178)

Proves `gvFin_s3`: when at offset `E2` every agent is stamped `ph + 1`, closed, of depth `< n`, and a root of depth `0` or one hop (`GvPar`) below an agent of depth one less, the convergecast `S3` ends (offset `E3`) with every root `done`, not open, `cnt < B` and `sdeg < B * B`; stamps, depths, parents and decision stamps are kept.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §4.3 aggregation (S3 convergecast) | `gvFin_s3` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- `S3` keeps the decision stamp. -/
theorem gvFinS3_s3_dst (d l : ℕ) (x : GvState) (kids : Multiset (WithTop ℕ × GvState)) :
    (gvS3 d l x kids).dst = x.dst := by
  unfold gvS3; split_ifs <;> rfl

/-- One receiving round of `S3`: `done` needs all visiting children `done`, and then the
subtree is closed when the agent and its `done` children are. -/
theorem gvFinS3_s3 (d l : ℕ) (x : GvState) (kids : Multiset (WithTop ℕ × GvState))
    (hlo : x.lopen = false) (ha : ∀ k ∈ kids, k.2.done = true → k.2.aopen = false) :
    ((gvS3 d l x kids).done = true → (gvS3 d l x kids).aopen = false) ∧
    ((∀ k ∈ kids, k.2.done = true) → (gvS3 d l x kids).done = true) := by
  by_cases hk : ∀ k ∈ kids, k.2.done = true
  · unfold gvS3
    rw [ite_eq_left hk]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    have hP : ∀ k ∈ kids, k.2.aopen = false := fun k hk' => ha k hk' (hk k hk')
    show (x.lopen || !decide (∀ k ∈ kids, k.2.aopen = false)) = false
    rw [hlo, decide_eq_true hP]
    rfl
  · unfold gvS3
    rw [ite_eq_right hk]
    exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => absurd h hk⟩

/-- `S3` keeps the decision stamp, for every agent. -/
theorem gvFinS3_dst (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (hfit : gvFit L B)
    (k : ℕ) (hP : k / gvPhi B < gvP B) (h1 : gvE2 L B ≤ k % gvPhi B)
    (h2 : k % gvPhi B < gvE3 L B) (i : Fin w.team) :
    (gvSt w L B (k + 1) i).dst = (gvSt w L B k i).dst := by
  by_cases h : w.labels i < 2 ^ L ∧ (gvSt w L B k i).ok = false
  · obtain ⟨hc, hL', hB', hst⟩ := gvCast_act w L B hL hfit k hP i h.1 h.2
    have hs := gvCast_stage_s3 (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i)
      (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i)
      (by rw [hc, hB', hL']; exact h1) (by rw [hc, hB', hL']; exact h2)
    rw [hst]
    dsimp only
    rw [hs]
    split_ifs
    · exact gvFinS3_s3_dst _ _ _ _
    · rfl
  · rw [gvCast_frz w L B hL k i h]

/-- A visiting stamped child is an agent at the meeting node that moved. -/
theorem gvFinS3_kid (w : GraphAgentInstance) (L B t st : ℕ) (y : Fin w.team)
    (k : WithTop ℕ × GvState) (hk : k ∈ gvKids L st (vObs gvProg w (gvRun w L B t) y)) :
    ∃ j : Fin w.team, vLoc gvProg w (gvRun w L B t) j = vLoc gvProg w (gvRun w L B t) y ∧
      (vArr gvProg w (gvRun w L B t) j).isSome = true ∧ k.2 = gvSt w L B t j := by
  have hm : k.2 ∈ (gvKids L st (vObs gvProg w (gvRun w L B t) y)).map Prod.snd :=
    Multiset.mem_map_of_mem _ hk
  rw [gvCast_kids w L B t st y] at hm
  obtain ⟨j, hj, hjk⟩ := Multiset.mem_map.mp hm
  have hj' := (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2
  exact ⟨j, hj'.1.2, hj'.2.1.1, hjk.symm⟩

/-- The liveness invariant of `S3` in macro round `t`, `s` rounds into `S3` of phase `ph`:
the fields are kept, a `done` agent is closed, and an agent of depth `d` (read at `E2`) is
`done` from `s = 2n - d` on. -/
def GvFinS3Inv (w : GraphAgentInstance) (L B ph t s : ℕ) : Prop :=
  ∀ y : Fin w.team,
    (gvSt w L B t y).fst = ph + 1 ∧
    (gvSt w L B t y).dep = (gvSt w L B (ph * gvPhi B + gvE2 L B) y).dep ∧
    (gvSt w L B t y).par = (gvSt w L B (ph * gvPhi B + gvE2 L B) y).par ∧
    (gvSt w L B t y).lopen = false ∧
    (gvSt w L B t y).dst = (gvSt w L B (ph * gvPhi B + gvE2 L B) y).dst ∧
    ((gvSt w L B t y).done = true → (gvSt w L B t y).aopen = false) ∧
    (2 * w.n ≤ s + (gvSt w L B (ph * gvPhi B + gvE2 L B) y).dep →
      (gvSt w L B t y).done = true)

/-- One round of `S3` keeps the liveness invariant. -/
theorem gvFinS3_step (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ) (hL : 0 < L)
    (hfits : Fits w L) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B)
    (hX : ∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B + gvE2 L B) i).par = none ∨
      ∃ j, GvPar w L B (ph * gvPhi B + gvE2 L B) i j ∧
        (gvSt w L B (ph * gvPhi B + gvE2 L B) j).dep + 1 =
          (gvSt w L B (ph * gvPhi B + gvE2 L B) i).dep)
    (s t : ℕ) (hs : s < gvT B) (ht : t = ph * gvPhi B + (gvE2 L B + s))
    (ih : GvFinS3Inv w L B ph t s) : GvFinS3Inv w L B ph (t + 1) (s + 1) := by
  classical
  have hinj : Function.Injective w.start := by
    obtain ⟨⟨-, -, -, -, hinit, -, -⟩, -⟩ := hw
    exact hinit
  have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
  have hE : gvE2 L B + gvT B + gvT B + 2 * L < gvPhi B := by
    have h := hfit; unfold gvFit gvE5 gvE4 gvE3 at h; omega
  obtain ⟨hq, hr⟩ := gvCast_dm hΦ ph (gvE2 L B + s) (by omega)
  rw [← ht] at hq hr
  have hP : t / gvPhi B < gvP B := by rw [hq]; exact hph
  have hw1 : gvE2 L B ≤ t % gvPhi B := by rw [hr]; omega
  have hw2 : t % gvPhi B < gvE3 L B := by rw [hr]; unfold gvE3; omega
  have hok : ∀ j, (gvSt w L B t j).ok = false := fun j =>
    gvSucc_ok w L B hL hfit t j (by rw [hr]; unfold gvE3; omega) (by rw [hq]; exact (ih j).1)
  have hkeep := gvCast_s3_fields w L B hL hfit t hP hw1 hw2
  have hdst := gvFinS3_dst w L B hL hfit t hP hw1 hw2
  have hA : ∀ j, gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B t j) =
      if (gvSt w L B t j).dep % 2 = s % 2 then (gvSt w L B t j).par else none := by
    intro j
    have hj := (ih j).1
    obtain ⟨hc, hL', hB', -⟩ := gvCast_act w L B hL hfit t hP j (hfits j) (hok j)
    have hon : gvOn (gvSt w L B t j) = true := by simp [gvOn, hB', hc, hfit, hP, hL']
    have h := gvCast_act_s3 (w.G.degree (w.start j)) (w.labels j) (gvSt w L B t j)
      (by rw [hL']; exact hfits j) (hok j) hon (by rw [hc, hB', hL']; exact hw1)
      (by rw [hc, hB', hL']; exact hw2)
    rw [hc, hB', hL', hq, hr, Nat.add_sub_cancel_left] at h
    show gvAct _ _ (gvSt w L B t j) = _
    rw [h]
    by_cases hp : (gvSt w L B t j).dep % 2 = s % 2
    · rw [ite_eq_left ⟨hj, hp⟩, ite_eq_left hp]
    · rw [ite_eq_right (fun h' => hp h'.2), ite_eq_right hp]
  unfold GvFinS3Inv at ih ⊢
  intro y
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih y
  obtain ⟨k1, -, k3, k4, k5⟩ := hkeep y
  refine ⟨k1.trans i1, k3.trans i2, k4.trans i3, k5.trans i4, (hdst y).trans i5, ?_⟩
  obtain ⟨hcy, hLy, hBy, hsty⟩ := gvCast_act w L B hL hfit t hP y (hfits y) (hok y)
  have hs3 := gvCast_stage_s3 (w.G.degree (w.start y)) (w.labels y) (gvSt w L B t y)
    (vArr gvProg w (gvRun w L B t) y) (vObs gvProg w (gvRun w L B t) y)
    (by rw [hcy, hBy, hLy]; exact hw1) (by rw [hcy, hBy, hLy]; exact hw2)
  rw [hcy, hBy, hLy, hq, hr, Nat.add_sub_cancel_left] at hs3
  by_cases hcond : vArr gvProg w (gvRun w L B t) y = none ∧
      ((gvSt w L B t y).dep + 1) % 2 = s % 2
  · -- a receiving round
    rw [ite_eq_left ⟨hcond.1, i1, hcond.2⟩] at hs3
    have hvy : vPort gvProg w (gvRun w L B t) y = none := by
      have h := hcond.1
      simpa [vArr] using h
    have hlocy : vLoc gvProg w (gvRun w L B t) y = w.start y := by simp [vLoc, hvy]
    have hkid : ∀ k ∈ gvKids L (ph + 1) (vObs gvProg w (gvRun w L B t) y),
        ∃ j, k.2 = gvSt w L B t j ∧
          (gvSt w L B (ph * gvPhi B + gvE2 L B) y).dep + 1 =
            (gvSt w L B (ph * gvPhi B + gvE2 L B) j).dep := by
      intro k hk
      obtain ⟨j, hloc, hsome, hkj⟩ := gvFinS3_kid w L B t (ph + 1) y k hk
      refine ⟨j, hkj, ?_⟩
      cases hvp : vPort gvProg w (gvRun w L B t) j with
      | none => simp [vArr, hvp] at hsome
      | some p =>
        obtain ⟨h1, -⟩ := gvStamp_vPort w _ j p hvp
        rw [hA j] at h1
        split_ifs at h1
        have hn : w.G.nbr (w.start j) p = w.start y := by
          rw [← hlocy, ← hloc]; simp [vLoc, hvp]
        have hpX : (gvSt w L B (ph * gvPhi B + gvE2 L B) j).par = some p.val := by
          rw [← (ih j).2.2.1]; exact h1
        rcases hX j with hn0 | ⟨j', ⟨p', hp', -, hn'⟩, hd'⟩
        · rw [hn0] at hpX; cases hpX
        · have hpp : p' = p := by rw [hpX] at hp'; exact Fin.ext (Option.some.inj hp').symm
          subst hpp
          have hjy : j' = y := hinj (hn'.symm.trans hn)
          rw [hjy] at hd'
          exact hd'
    rw [hsty, hs3]
    have hS := gvFinS3_s3 (w.G.degree (w.start y)) (w.labels y) (gvSt w L B t y)
      (gvKids L (ph + 1) (vObs gvProg w (gvRun w L B t) y)) i4
      (fun k hk hd => by
        obtain ⟨j, hkj, -⟩ := hkid k hk
        rw [hkj] at hd ⊢
        exact (ih j).2.2.2.2.2.1 hd)
    refine ⟨hS.1, fun hn => hS.2 (fun k hk => ?_)⟩
    obtain ⟨j, hkj, hdj⟩ := hkid k hk
    rw [hkj]
    exact (ih j).2.2.2.2.2.2 (by omega)
  · -- not a receiving round: the state is kept
    rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.2⟩)] at hs3
    rw [hsty, hs3]
    refine ⟨i6, fun hn => i7 ?_⟩
    by_contra hlt
    apply hcond
    have hpar' : ((gvSt w L B t y).dep + 1) % 2 = s % 2 := by rw [i2]; omega
    refine ⟨?_, hpar'⟩
    have hA' := hA y
    rw [ite_eq_right (by omega)] at hA'
    simp [vArr, vPort, hA']

/-- Stage `S3`: the convergecast completes at every root, below the caps. -/
theorem gvFin_s3 (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ) (hL : 0 < L)
    (hfits : Fits w L) (hK : maxDeg w ≤ gvK L B) (hT : 2 * w.n + 2 ≤ gvT B) (hfit : gvFit L B)
    (ph : ℕ) (hph : ph < gvP B)
    (h2 : ∀ i : Fin w.team,
      (gvSt w L B (ph * gvPhi B + gvE2 L B) i).ok = false ∧
      (gvSt w L B (ph * gvPhi B + gvE2 L B) i).L = L ∧
      (gvSt w L B (ph * gvPhi B + gvE2 L B) i).B = B ∧
      (gvSt w L B (ph * gvPhi B + gvE2 L B) i).clk = ph * gvPhi B + gvE2 L B ∧
      (gvSt w L B (ph * gvPhi B + gvE2 L B) i).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + gvE2 L B) i).lopen = false ∧
      (gvSt w L B (ph * gvPhi B + gvE2 L B) i).dep < w.n ∧
      (((gvSt w L B (ph * gvPhi B + gvE2 L B) i).par = none ∧
          (gvSt w L B (ph * gvPhi B + gvE2 L B) i).dep = 0) ∨
        ∃ j, GvPar w L B (ph * gvPhi B + gvE2 L B) i j ∧
          (gvSt w L B (ph * gvPhi B + gvE2 L B) j).dep + 1 =
            (gvSt w L B (ph * gvPhi B + gvE2 L B) i).dep))
    (i : Fin w.team) :
    (gvSt w L B (ph * gvPhi B + gvE3 L B) i).ok = false ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) i).L = L ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) i).B = B ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) i).clk = ph * gvPhi B + gvE3 L B ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fst = ph + 1 ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) i).dst = (gvSt w L B (ph * gvPhi B + gvE2 L B) i).dst ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) i).par = (gvSt w L B (ph * gvPhi B + gvE2 L B) i).par ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) i).dep = (gvSt w L B (ph * gvPhi B + gvE2 L B) i).dep ∧
    ((gvSt w L B (ph * gvPhi B + gvE3 L B) i).par = none →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).done = true ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).aopen = false ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).cnt < B ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).sdeg < B * B) := by
  classical
  have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
  have hE : gvE2 L B + gvT B + gvT B + 2 * L < gvPhi B := by
    have h := hfit; unfold gvFit gvE5 gvE4 gvE3 at h; omega
  have hX : ∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B + gvE2 L B) i).par = none ∨
      ∃ j, GvPar w L B (ph * gvPhi B + gvE2 L B) i j ∧
        (gvSt w L B (ph * gvPhi B + gvE2 L B) j).dep + 1 =
          (gvSt w L B (ph * gvPhi B + gvE2 L B) i).dep := fun i => by
    rcases (h2 i).2.2.2.2.2.2.2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h
  have hInv : ∀ s, s ≤ gvT B → GvFinS3Inv w L B ph (ph * gvPhi B + (gvE2 L B + s)) s := by
    intro s
    induction s with
    | zero =>
      intro _ y
      rw [Nat.add_zero]
      obtain ⟨hok, -, -, -, hfst, hlo, hdep, -⟩ := h2 y
      refine ⟨hfst, rfl, rfl, hlo, rfl, fun hd => ?_, fun hn => by omega⟩
      rw [gvCast_done0 w L B hL hfit ph hph y hfst hok] at hd
      exact absurd hd Bool.false_ne_true
    | succ s ihs =>
      intro hs
      have h := gvFinS3_step w hw L B hL hfits hfit ph hph hX s _ (by omega) rfl (ihs (by omega))
      have he : ph * gvPhi B + (gvE2 L B + (s + 1)) = ph * gvPhi B + (gvE2 L B + s) + 1 := by
        omega
      rw [he]; exact h
  have he : ph * gvPhi B + gvE3 L B = ph * gvPhi B + (gvE2 L B + gvT B) := rfl
  have hI := hInv (gvT B) le_rfl i
  rw [← he] at hI
  obtain ⟨f1, f2, f3, -, f5, f6, f7⟩ := hI
  obtain ⟨hq, hm⟩ := gvCast_dm hΦ ph (gvE3 L B) (by unfold gvE3; omega)
  have hok : (gvSt w L B (ph * gvPhi B + gvE3 L B) i).ok = false :=
    gvSucc_ok w L B hL hfit _ i (le_of_eq hm) (by rw [hq]; exact f1)
  obtain ⟨hc, hL', hB', -⟩ :=
    gvCast_act w L B hL hfit _ (by rw [hq]; exact hph) i (hfits i) hok
  refine ⟨hok, hL', hB', hc, f1, f5, f3, f2, fun _ => ?_⟩
  have hd : (gvSt w L B (ph * gvPhi B + gvE3 L B) i).done = true := f7 (by omega)
  obtain ⟨U, -, -, -, hcnt, hsd, -, -, -⟩ := gvSucc_cast gv_stamp w hw L B hL hfit ph hph
    (fun k j => gvSucc_ok w L B hL hfit k j) i f1 hd
  have hTB : gvT B ≤ B := by
    unfold gvT gvPhi
    exact (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have hKB : gvK L B ≤ B := by
    unfold gvK gvPhi
    exact (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have hnB : w.n < B := by omega
  have hU : U.card ≤ w.n := by
    have h1 := Finset.card_le_univ U
    rw [Fintype.card_fin] at h1
    have h3 := hw.2
    omega
  have hdeg : ∀ v, w.G.degree v ≤ maxDeg w := fun v =>
    Finset.le_sup (f := fun v => w.G.degree v) (Finset.mem_univ v)
  have hsum : ∑ j ∈ U, w.G.degree (w.start j) ≤ U.card * maxDeg w := by
    calc ∑ j ∈ U, w.G.degree (w.start j) ≤ ∑ _j ∈ U, maxDeg w :=
          Finset.sum_le_sum fun j _ => hdeg _
      _ = U.card * maxDeg w := by rw [Finset.sum_const, smul_eq_mul]
  have hm1 : U.card * maxDeg w ≤ w.n * B := Nat.mul_le_mul hU (hK.trans hKB)
  have hm2 : w.n * B < B * B := Nat.mul_lt_mul_of_pos_right hnB (by omega)
  refine ⟨hd, f6 hd, ?_, ?_⟩
  · rw [hcnt]; exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  · rw [hsd]; exact lt_of_le_of_lt (min_le_right _ _) (by omega)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
