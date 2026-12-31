module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreRound

@[expose] public section

/-!
# the walker steps are read off the configuration [Flocchini2013Ring Sec. 3.4]

Subtask of hub task 3041 (FlocchiniTeams/ExploreMoveUnique.lean, `ex_players_unique`,
[Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3-3.4 pp.15-18, Thm 3.3). See the brief.

Proof.  Write `C = applyMoves D done`.  The walkers start on distinct nodes, each holding a robot
in `C` (`exus_starts`, the method of `ex_starts_le`: a border robot is no Tower-Creation source).
Every walker `i` lives in the gap after a block end `m` (`xs_spec`): after `t` steps,
`1 ≤ t ≤ length`, it stands at offset `t` (forward) or `gap m - t` (backward), strictly inside
the gap, on a node empty in `D` and in `C`, which no walker move leaves.  Then the step count `s`
of walker `i` is the least `t` with `exusP t`: "`t = 0` and `C ≤ g` at the start", or "`t ≥ 1` and
the node `t` steps along is occupied in `g`" (`exus_char`).  Indeed at `s` the walker itself is
counted (at its start, its zero move in and out cancel); for `t < s` the start has lost its walker
(no other walker move ends on a robot of `D`), and a passed node `t ≥ 1` receives no walker move:
by `xs_unique` such a walker belongs to gap `m`; with the same direction it has the same start,
hence is walker `i`; with the opposite direction (even `k`, both lengths `≤ gap m / 2`) its offset
is out of reach while walker `i` has not finished; for odd `k` there is one walker.  Two readings
with the same origin and moves therefore agree index by index (`exu_steps`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| two towers-completed readings with the same origin and moves have the same walker steps | `exu_steps` | PROVED | propext, Classical.choice, Quot.sound |
| the step count of a walker is the least `t` with `exusP` | `exus_char` | PROVED | propext, Classical.choice, Quot.sound |
| walker starts distinct and occupied after the Tower-Creation moves | `exus_starts` | PROVED | propext, Classical.choice, Quot.sound |
| zero steps stay on the start node | `exus_step0` | PROVED | propext |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Zero steps stay on the start node. -/
theorem exus_step0 (n x : ℕ) (b : Bool) (hx : x < n) : stepFrom n x 0 b = x := by
  unfold stepFrom fw bw
  split_ifs
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hx]
  · rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- The walkers start on distinct nodes, each holding a robot after the Tower-Creation moves
(the method of `ex_starts_le`, for any selection of Tower-Creation moves). -/
theorem exus_starts (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (hD : IsFinal n D) (hsub : done.Sublist (tcPlayers n D))
    (hsum : (∑ z ∈ Finset.range n, D z) = k) :
    ((walkers n D done).map Prod.fst).Nodup ∧
      ∀ w ∈ walkers n D done, 1 ≤ applyMoves D done w.1 := by
  obtain ⟨hKk, hd, hl1, hl2, hbig, hone⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
  have hb9 : ∀ f ∈ firsts n D, 9 ≤ bsize n D f := fun f hf => by have := hbig f hf; omega
  have hpos : ∀ f, 0 < bsize n D f := fun f => by unfold bsize; omega
  have hlen : ∀ f, (blockNodes n D f).length = bsize n D f := fun f => by simp [blockNodes]
  have hborder : ∀ f ∈ firsts n D, ∀ a, (a = 0 ∨ a = bsize n D f - 1) →
      1 ≤ applyMoves D done (pj n D (f + a)) := by
    intro f hf a ha
    have hocc : 0 < D (pj n D (f + a)) := ((tcr_mem_occ n D _).mp (tcr_pj_mem n D _ hK0)).2
    have hge := txc_am_ge D done (pj n D (f + a)) (by
      intro q hq he
      obtain ⟨f', s, t, hfK', hfl', -, hq1, -, hs, -, -, hsh⟩ :=
        tg_shape n k hk hkn hc D hsum hD q (hsub.subset hq)
      have hf' : f' ∈ firsts n D := exc_mem_firsts n D m0 hm0 f' hfK' hfl'
      rw [hq1] at he
      have hf9 := hb9 f hf
      obtain ⟨rfl, h2⟩ := txc_off_eq n D hK m0 hm0 f' f s a hf' hf hs (by omega)
        (txc_pj_mod n D hK0 _ _ he)
      omega)
    omega
  have hdist : ∀ f ∈ firsts n D, ∀ f' ∈ firsts n D, ∀ a b, a < bsize n D f →
      b < bsize n D f' → (f ≠ f' ∨ a ≠ b) → pj n D (f + a) ≠ pj n D (f' + b) := by
    intro f hf f' hf' a b ha hb hne he
    obtain ⟨h1, h2⟩ := txc_off_eq n D hK m0 hm0 f f' a b hf hf' ha hb (txc_pj_mod n D hK0 _ _ he)
    rcases hne with h | h
    · exact h h1
    · exact h h2
  have hstart : ∀ w ∈ walkers n D done, ∃ f ∈ firsts n D,
      w.1 = pj n D f ∨ w.1 = pj n D (f + (bsize n D f - 1)) := by
    intro w hw
    by_cases ho : kk n D % 2 = 1
    · exact es_walkers_odd n D done ho hl1 w hw
    · exact txc_walkers n D done ho w hw
  have hnodup : ((walkers n D done).map Prod.fst).Nodup := by
    by_cases ho : kk n D % 2 = 1
    · have h1 := es_walkers_odd_length n D done ho
      match h : walkers n D done, h1 with
      | [w], _ => simp
    · have hpw : (firsts n D).Nodup := by
        unfold firsts robots; exact List.nodup_range.filter _
      rcases (show (firsts n D).length = 1 ∨ (firsts n D).length = 2 by omega) with h1 | h2
      · obtain ⟨f, hl⟩ : ∃ f, firsts n D = [f] := by
          match h : firsts n D, h1 with
          | [f], _ => exact ⟨f, rfl⟩
        have hf : f ∈ firsts n D := by rw [hl]; simp
        have hf9 := hb9 f hf
        have e : (walkers n D done).map Prod.fst =
            [(blockNodes n D f).getD ((blockNodes n D f).length - 1) 0,
              (blockNodes n D f).getD 0 0] := by
          unfold walkers
          simp only [ho, ↓reduceIte, hl]
          simp [List.range_succ]
        rw [e, hlen, exc_block_getD n D f (bsize n D f - 1) (by omega),
          exc_block_getD n D f 0 (by omega)]
        simpa using hdist f hf f hf _ 0 (by omega) (by omega) (Or.inr (by omega))
      · obtain ⟨f1, f2, hl⟩ : ∃ f1 f2, firsts n D = [f1, f2] := by
          match h : firsts n D, h2 with
          | [f1, f2], _ => exact ⟨f1, f2, rfl⟩
        have hf1 : f1 ∈ firsts n D := by rw [hl]; simp
        have hf2 : f2 ∈ firsts n D := by rw [hl]; simp
        have h12 : f1 ≠ f2 := by have := hpw; rw [hl] at this; simpa using this
        have q1 := hb9 f1 hf1
        have q2 := hb9 f2 hf2
        have e : (walkers n D done).map Prod.fst =
            [(blockNodes n D f1).getD ((blockNodes n D f1).length - 1) 0,
              (blockNodes n D f2).getD 0 0,
              (blockNodes n D f2).getD ((blockNodes n D f2).length - 1) 0,
              (blockNodes n D f1).getD 0 0] := by
          unfold walkers
          simp only [ho, ↓reduceIte, hl]
          simp [List.range_succ]
        rw [e, hlen, hlen, exc_block_getD n D f1 (bsize n D f1 - 1) (by omega),
          exc_block_getD n D f1 0 (by omega),
          exc_block_getD n D f2 (bsize n D f2 - 1) (by omega), exc_block_getD n D f2 0 (by omega)]
        have x12 := hdist f1 hf1 f2 hf2 (bsize n D f1 - 1) 0 (by omega) (by omega) (Or.inl h12)
        have x13 := hdist f1 hf1 f2 hf2 (bsize n D f1 - 1) (bsize n D f2 - 1) (by omega)
          (by omega) (Or.inl h12)
        have x14 := hdist f1 hf1 f1 hf1 (bsize n D f1 - 1) 0 (by omega) (by omega)
          (Or.inr (by omega))
        have x23 := hdist f2 hf2 f2 hf2 0 (bsize n D f2 - 1) (by omega) (by omega)
          (Or.inr (by omega))
        have x24 := hdist f2 hf2 f1 hf1 0 0 (by omega) (by omega) (Or.inl h12.symm)
        have x34 := hdist f2 hf2 f1 hf1 (bsize n D f2 - 1) 0 (by omega) (by omega)
          (Or.inl h12.symm)
        simp only [Nat.add_zero] at x12 x14 x23 x24 x34
        simp [List.nodup_cons, x12, x13, x14, x23, x24, x34]
  refine ⟨hnodup, ?_⟩
  intro w hw
  obtain ⟨f, hf, h | h⟩ := hstart w hw
  · have := hborder f hf 0 (Or.inl rfl)
    rw [Nat.add_zero, ← h] at this
    exact this
  · have := hborder f hf _ (Or.inr rfl)
    rw [← h] at this
    exact this

/-- The reading of walker `w` at step count `t`: for `t = 0` its start node holds at least the
robots of the towers-completed configuration `C`, for `t ≥ 1` the node `t` steps along is occupied. -/
def exusP (n : ℕ) (g C : ℕ → ℕ) (w : ℕ × ℕ × Bool) (t : ℕ) : Prop :=
  (t = 0 ∧ C w.1 ≤ g w.1) ∨ (0 < t ∧ 0 < g (stepFrom n w.1 t w.2.2))

/-- The step count of a walker is the least `t` with `exusP`. -/
theorem exus_char (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ)
    (hDsum : ∑ z ∈ Finset.range n, D z = k) (hex : EXFrom n g D done steps)
    (i : ℕ) (hi : i < (walkers n D done).length) (w : ℕ × ℕ × Bool) (s : ℕ)
    (hw : (walkers n D done).getD i (0, 0, true) = w) (hs : steps.getD i 0 = s) :
    exusP n g (applyMoves D done) w s ∧ ∀ t < s, ¬ exusP n g (applyMoves D done) w t := by
  have hn : 0 < n := by omega
  obtain ⟨hD, hsel, -, hlen, hle, hsame⟩ := hex
  obtain ⟨hKk, hd, hl1, hl2, hbig, -⟩ := final_blocks n k hk hkn hc D hDsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  have hsub : ∀ q ∈ done, q ∈ tcPlayers n D := fun q hq => hsel.1.subset hq
  obtain ⟨hnodup, hC1⟩ := exus_starts n k hk hkn hc D done hD hsel.1 hDsum
  -- `applyMoves D done` vanishes where `D` does
  have hA0 : ∀ y, D y = 0 → applyMoves D done y = 0 := by
    intro y hy
    have hnil : (done.filter fun q => q.2 == y) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hqy
      have h1 := (tg_adj n k hk hkn hc D hDsum hD q (hsub q hq)).2.2.2
      have e : q.2 = y := by simpa using hqy
      rw [e, hy] at h1
      omega
    rw [xs_am, hnil, hy]
    simp
  -- the walker moves leave distinct nodes
  have hfstWM : (walkerMoves n (walkers n D done) steps).map Prod.fst =
      (walkers n D done).map Prod.fst := by
    unfold walkerMoves
    rw [List.map_map]
    have e : (Prod.fst ∘ fun q : (ℕ × ℕ × Bool) × ℕ => (q.1.1, stepFrom n q.1.1 q.2 q.1.2.2)) =
        Prod.fst ∘ Prod.fst := rfl
    rw [e, ← List.map_map, List.map_fst_zip (by omega)]
  have hWMnd : ((walkerMoves n (walkers n D done) steps).map Prod.fst).Nodup := by
    rw [hfstWM]; exact hnodup
  have hWlen : (walkerMoves n (walkers n D done) steps).length = (walkers n D done).length :=
    er_wm_length n _ steps hlen
  -- the walker moves, by index
  have hmemWM : ∀ q ∈ walkerMoves n (walkers n D done) steps, ∃ j < (walkers n D done).length,
      q = (((walkers n D done).getD j (0, 0, true)).1, erCur n (walkers n D done) steps j) := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hj' : j < (walkers n D done).length := by rw [← hWlen]; exact hj
    refine ⟨j, hj', ?_⟩
    rw [← er_wm_getD n _ steps hlen j hj', exc_getD _ _ _ hj]
  have hWMmem : ∀ j < (walkers n D done).length,
      (((walkers n D done).getD j (0, 0, true)).1, erCur n (walkers n D done) steps j) ∈
        walkerMoves n (walkers n D done) steps := by
    intro j hj
    rw [← er_wm_getD n _ steps hlen j hj, exc_getD _ _ _ (by rw [hWlen]; exact hj)]
    exact List.getElem_mem _
  -- the starts are robots of `D`, at distinct indices
  have hstD : ∀ j < (walkers n D done).length,
      0 < D ((walkers n D done).getD j (0, 0, true)).1 ∧
        ((walkers n D done).getD j (0, 0, true)).1 < n := by
    intro j hj
    obtain ⟨m, -, hdir, -⟩ := xs_spec n k hk hkn hc D done hD hDsum j hj
    rcases hdir with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;>
      exact ⟨(pj_occupied n D hK0 _).2, (pj_occupied n D hK0 _).1⟩
  have hinj : ∀ j j', j < (walkers n D done).length → j' < (walkers n D done).length →
      ((walkers n D done).getD j (0, 0, true)).1 = ((walkers n D done).getD j' (0, 0, true)).1 →
        j = j' := by
    intro j j' hj hj' h
    rw [exc_getD _ _ _ hj, exc_getD _ _ _ hj'] at h
    have h2 : ((walkers n D done).map Prod.fst)[j]'(by simpa using hj) =
        ((walkers n D done).map Prod.fst)[j']'(by simpa using hj') := by
      simpa using h
    exact (hnodup.getElem_inj_iff).1 h2
  -- no walker move leaves a node empty in `D`
  have hout0 : ∀ x, D x = 0 →
      ((walkerMoves n (walkers n D done) steps).filter fun q => q.1 == x) = [] := by
    intro x hx
    apply List.filter_eq_nil_iff.mpr
    intro q hq hqe
    obtain ⟨j, hj, rfl⟩ := hmemWM q hq
    have e : ((walkers n D done).getD j (0, 0, true)).1 = x := by simpa using hqe
    have := (hstD j hj).1
    rw [e, hx] at this
    omega
  -- every walker lives in the gap after a block end
  have hgeo : ∀ j < (walkers n D done).length, ∃ m, link n D m = false ∧
      ((((walkers n D done).getD j (0, 0, true)).2.2 = true ∧
          ((walkers n D done).getD j (0, 0, true)).1 = pj n D m) ∨
        (((walkers n D done).getD j (0, 0, true)).2.2 = false ∧
          ((walkers n D done).getD j (0, 0, true)).1 = pj n D (m + 1))) ∧
      ((walkers n D done).getD j (0, 0, true)).2.1 + 1 ≤ gap n D m ∧
      (kk n D % 2 = 0 → 2 * ((walkers n D done).getD j (0, 0, true)).2.1 ≤ gap n D m) ∧
      ∀ t, t ≤ gap n D m → stepFrom n ((walkers n D done).getD j (0, 0, true)).1 t
          ((walkers n D done).getD j (0, 0, true)).2.2 =
        fw n (pj n D m)
          (if ((walkers n D done).getD j (0, 0, true)).2.2 then t else gap n D m - t) := by
    intro j hj
    obtain ⟨m, hm, hdir, hl1', hl2'⟩ := xs_spec n k hk hkn hc D done hD hDsum j hj
    have hgl := exc_gap_le n D hK m
    refine ⟨m, hm, hdir, hl1', hl2', ?_⟩
    intro t ht
    rcases hdir with ⟨hdt, hst⟩ | ⟨hdf, hst⟩
    · simp only [stepFrom, hdt, hst, ↓reduceIte]
    · simp only [stepFrom, hdf, hst, Bool.false_eq_true, ↓reduceIte]
      rw [← exc_fw_gap n D hK0 m]
      exact xs_bw_fw n _ _ _ ht (by omega)
  have hoffb : ∀ (c : Bool) (G t : ℕ), 0 < t → t < G →
      0 < (if c = true then t else G - t) ∧ (if c = true then t else G - t) < G := by
    intro c G t h1 h2; split_ifs <;> omega
  -- the walker `i`
  obtain ⟨a, len, b⟩ := w
  obtain ⟨m, hm, hdir, hlg, hev, hpos⟩ := hgeo i hi
  rw [hw] at hdir hlg hev hpos
  dsimp only at hdir hlg hev hpos
  have hsl : s ≤ len := by have := hle i; rw [hw, hs] at this; exact this
  have hDa : 0 < D a ∧ a < n := by have := hstD i hi; rw [hw] at this; exact this
  have hmi : (a, stepFrom n a s b) ∈ walkerMoves n (walkers n D done) steps := by
    have := hWMmem i hi; unfold erCur at this; rw [hw, hs] at this; exact this
  have hwmem : (a, len, b) ∈ walkers n D done := by
    rw [← hw, exc_getD _ _ _ hi]; exact List.getElem_mem _
  have hCa : 1 ≤ applyMoves D done a := hC1 _ hwmem
  have hout1 := es_filter_le_one Prod.fst a (walkerMoves n (walkers n D done) steps) hWMnd
  unfold exusP
  dsimp only
  constructor
  · rcases Nat.eq_zero_or_pos s with h0 | hs1
    · left
      refine ⟨h0, ?_⟩
      have hin : 0 < ((walkerMoves n (walkers n D done) steps).filter fun q => q.2 == a).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hmi, by simp [h0, exus_step0 n a b hDa.2]⟩)
      rw [hsame a hDa.2, xs_am (applyMoves D done)]
      omega
    · right
      refine ⟨hs1, ?_⟩
      obtain ⟨ho0, hog⟩ := hoffb b (gap n D m) s hs1 (by omega)
      have hDx : D (stepFrom n a s b) = 0 := by
        rw [hpos s (by omega)]; exact between_empty n D m _ ho0 hog
      have hxn := er_stepFrom_lt n a s b hn
      have hin : 0 < ((walkerMoves n (walkers n D done) steps).filter
          fun q => q.2 == stepFrom n a s b).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hmi, by simp⟩)
      rw [hsame _ hxn, xs_am (applyMoves D done), hout0 _ hDx]
      simp only [List.length_nil, Nat.sub_zero]
      omega
  · intro t hts hP
    rcases hP with ⟨rfl, hle'⟩ | ⟨ht0, hgpos⟩
    · -- the walker has left its start: one robot fewer there
      obtain ⟨ho0, hog⟩ := hoffb b (gap n D m) s hts (by omega)
      have hDy : D (stepFrom n a s b) = 0 := by
        rw [hpos s (by omega)]; exact between_empty n D m _ ho0 hog
      have hin : ((walkerMoves n (walkers n D done) steps).filter fun q => q.2 == a) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq hqe
        obtain ⟨j, hj, rfl⟩ := hmemWM q hq
        have e : stepFrom n ((walkers n D done).getD j (0, 0, true)).1 (steps.getD j 0)
            ((walkers n D done).getD j (0, 0, true)).2.2 = a := by
          simpa [erCur] using hqe
        rcases Nat.eq_zero_or_pos (steps.getD j 0) with hj0 | hj1
        · rw [hj0, exus_step0 _ _ _ (hstD j hj).2] at e
          have hij := hinj j i hj hi (by rw [e, hw])
          subst hij
          rw [hs] at hj0
          omega
        · obtain ⟨m', -, -, hlg', -, hpos'⟩ := hgeo j hj
          have hlej := hle j
          obtain ⟨ho0', hog'⟩ := hoffb ((walkers n D done).getD j (0, 0, true)).2.2
            (gap n D m') (steps.getD j 0) hj1 (by omega)
          have hz := between_empty n D m' _ ho0' hog'
          rw [← hpos' _ (by omega), e] at hz
          omega
      have hout : 0 < ((walkerMoves n (walkers n D done) steps).filter fun q => q.1 == a).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hmi, by simp⟩)
      rw [hsame a hDa.2, xs_am (applyMoves D done), hin] at hle'
      simp only [List.length_nil, Nat.add_zero] at hle'
      omega
    · -- a node the walker has passed is empty
      obtain ⟨ho0, hog⟩ := hoffb b (gap n D m) t ht0 (by omega)
      have hDy : D (stepFrom n a t b) = 0 := by
        rw [hpos t (by omega)]; exact between_empty n D m _ ho0 hog
      have hyn := er_stepFrom_lt n a t b hn
      have hin : ((walkerMoves n (walkers n D done) steps).filter
          fun q => q.2 == stepFrom n a t b) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq hqe
        obtain ⟨j, hj, rfl⟩ := hmemWM q hq
        have e : stepFrom n ((walkers n D done).getD j (0, 0, true)).1 (steps.getD j 0)
            ((walkers n D done).getD j (0, 0, true)).2.2 = stepFrom n a t b := by
          simpa [erCur] using hqe
        rcases Nat.eq_zero_or_pos (steps.getD j 0) with hj0 | hj1
        · rw [hj0, exus_step0 _ _ _ (hstD j hj).2] at e
          have := (hstD j hj).1
          rw [e, hDy] at this
          omega
        · obtain ⟨m', hm', hdir', hlg', hev', hpos'⟩ := hgeo j hj
          have hlej := hle j
          obtain ⟨ho0', hog'⟩ := hoffb ((walkers n D done).getD j (0, 0, true)).2.2
            (gap n D m') (steps.getD j 0) hj1 (by omega)
          rw [hpos' _ (by omega), hpos t (by omega)] at e
          obtain ⟨hoo, hmm⟩ := xs_unique n D hK m' m _ _ hog' hog e
          have hP : pj n D m' = pj n D m := exc_pj_congr n D _ _ hmm
          have hP1 : pj n D (m' + 1) = pj n D (m + 1) :=
            exc_pj_congr n D _ _ (by rw [Nat.add_mod, hmm, ← Nat.add_mod])
          have hG : gap n D m' = gap n D m := by rw [← gap_mod n D m', hmm, gap_mod]
          by_cases hij : j = i
          · subst hij
            rw [hw, hs] at hoo hlej
            dsimp only at hoo hlej
            split_ifs at hoo <;> omega
          · have hne : ((walkers n D done).getD j (0, 0, true)).1 ≠ a := fun h =>
              hij (hinj j i hj hi (by rw [h, hw]))
            have hev2 : kk n D % 2 = 0 := by
              by_contra hodd
              have h1 := es_walkers_odd_length n D done (by omega)
              omega
            have hl_i := hev hev2
            have hl_j := hev' hev2
            rcases hdir with ⟨hb, ha⟩ | ⟨hb, ha⟩ <;>
              rcases hdir' with ⟨hb', ha'⟩ | ⟨hb', ha'⟩
            · exact hne (by rw [ha', hP, ha])
            · rw [hb, hb', ite_eq_right (by decide : ¬ (false = true)),
                ite_eq_left (rfl : true = true)] at hoo
              omega
            · rw [hb, hb', ite_eq_left (rfl : true = true),
                ite_eq_right (by decide : ¬ (false = true))] at hoo
              omega
            · exact hne (by rw [ha', hP1, ha])
      rw [hsame _ hyn, xs_am (applyMoves D done), hin, hout0 _ hDy, hA0 _ hDy] at hgpos
      simp at hgpos

/-- Two towers-completed readings with the same origin and moves have the same walker steps.

Hypotheses: `17 ≤ k < n`, `n` coprime to `k`, `D` a final configuration with `k` robots in total, and `done` the Tower-Creation moves already made. Both `hex` and `hex'` are `EXFrom n g D done` readings, with step lists `steps` and `steps'`. Result: `steps = steps'`. Proof: both lists have the length of `walkers n D done`; at each index `exus_char` makes the walker step count the least `t` satisfying `exusP`, so the two counts coincide by trichotomy. -/
theorem exu_steps (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps steps' : List ℕ)
    (hDsum : ∑ z ∈ Finset.range n, D z = k)
    (hex : EXFrom n g D done steps) (hex' : EXFrom n g D done steps') :
    steps = steps' := by
  have hlen := hex.2.2.2.1
  have hlen' := hex'.2.2.2.1
  apply List.ext_getElem (by rw [hlen, hlen'])
  intro i h1 h2
  have hi : i < (walkers n D done).length := hlen ▸ h1
  rw [← exc_getD steps 0 i h1, ← exc_getD steps' 0 i h2]
  obtain ⟨P1, N1⟩ := exus_char n k hk hkn hc g D done steps hDsum hex i hi _ _ rfl rfl
  obtain ⟨P2, N2⟩ := exus_char n k hk hkn hc g D done steps' hDsum hex' i hi _ _ rfl rfl
  rcases lt_trichotomy (steps.getD i 0) (steps'.getD i 0) with h | h | h
  · exact absurd P1 (N2 _ h)
  · exact h
  · exact absurd P2 (N1 _ h)

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
