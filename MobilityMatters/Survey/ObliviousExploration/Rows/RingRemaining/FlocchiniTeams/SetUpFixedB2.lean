module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpStep
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB2

@[expose] public section


/-!
# Fixed-interdistance progress of type B2

Subtask of hub task 2422, [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13, in atomic rounds.

Proof with `s = b2s` (the least block size). A robot that moves is a type-B2 player
(`moveOf_spec`, `b2_mem_players`): it borders a least block and steps one node toward a
neighbouring block of size `b2S`, and `b2s < b2S` (`b2_no_bigger`). Robots of larger blocks stay,
and no mover lands inside a link of a larger block (`hgapE` in the proof), so the links of such a
block survive with the same interdistance: `fxb2_chain` carries the block forward through the list
of occupied nodes of the new configuration, using `fxb2_succ` (occupied `x` and `x + d` with empty
nodes between them are consecutive robots at gap `d`). Hence `fxb2_bsize_ge` (clause 2). For
clause 3 take a mover: if its gap to the larger block was `dmin + 1` it joins that block (size
`≥ b2S + 1`); otherwise it is isolated (`fxb2_gap_gt`, `fxb2_gap_gt_bwd`), the configuration is
of type A, and its neighbouring block of size `≥ b2S` is an eligible target
(`fxb2_target_fwd`, `fxb2_target_bwd`). Both directions of the move are treated.

| Source item | Lean | Status |
|---|---|---|
| Fixed-interdistance progress of type B2 | `fixed_setup_B2` | PROVED |
| Consecutive robots from empty nodes between them | `fxb2_succ` | PROVED |
| Larger blocks keep their size | `fxb2_bsize_ge` (via `fxb2_chain`) | PROVED |
| Isolation from empty neighbourhoods | `fxb2_gap_gt`, `fxb2_gap_gt_bwd` | PROVED |

`#print axioms fixed_setup_B2`: `propext`, `Classical.choice`, `Quot.sound` only. This file has
no `sorry`. The helper `fxb2_succ` may serve the other fixed-progress files (A, B1One, B1Sym).
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-! ### Runs of `true` values -/

/-- A true prefix of `p` of length `a` within the first `K` entries gives `a ≤ b2tw p K`,
where `b2tw p K` is the length of the initial run of `true` values of `p` on `List.range K`.
The hypotheses are `a ≤ K` and `p t = true` for every `t < a`. -/
theorem fxb2_tw_ge : ∀ (K : ℕ) (p : ℕ → Bool) (a : ℕ), a ≤ K → (∀ t < a, p t = true) →
    a ≤ b2tw p K := by
  intro K
  induction K with
  | zero => intro p a ha _; omega
  | succ K ih =>
    intro p a ha h
    rw [b2tw_succ]
    rcases a with _ | a
    · omega
    · rw [ite_eq_left (h 0 (by omega))]
      have := ih (fun t => p (t + 1)) a (by omega) (fun t ht => h (t + 1) (by omega))
      omega

/-- Every index below `b2tw p K` lies in the initial run of `true` values of `p` on
`List.range K`, so `p t = true` whenever `t < b2tw p K`. -/
theorem fxb2_tw_prefix : ∀ (K : ℕ) (p : ℕ → Bool) (t : ℕ), t < b2tw p K → p t = true := by
  intro K
  induction K with
  | zero => intro p t h; simp [b2tw] at h
  | succ K ih =>
    intro p t h
    rw [b2tw_succ] at h
    split_ifs at h with h0
    · rcases t with _ | t
      · exact h0
      · exact ih (fun t => p (t + 1)) t (by omega)
    · omega

/-- The initial true prefix of `p` on `List.range K` cannot exceed `K` entries,
since `b2tw p K` is the length of a sublist of `List.range K`. -/
theorem fxb2_tw_le (p : ℕ → Bool) (K : ℕ) : b2tw p K ≤ K := by
  unfold b2tw
  exact (List.takeWhile_sublist p).length_le.trans (by simp)

/-! ### Positions in the list of occupied nodes -/

/-- The position of an occupied node `x` in the list of occupied nodes `occ n g`.
From `hx : x < n` and `hg : 0 < g x`, `x` occurs in `occ n g`; its index
`(occ n g).idxOf x` is below `kk n g` and `pj n g` at that index returns `x`. -/
theorem fxb2_pj_idx (n : ℕ) (g : ℕ → ℕ) (x : ℕ) (hx : x < n) (hg : 0 < g x) :
    pj n g ((occ n g).idxOf x) = x ∧ (occ n g).idxOf x < kk n g := by
  have hm : x ∈ occ n g := (mem_occ n g x).mpr ⟨hx, hg⟩
  have hlt : (occ n g).idxOf x < kk n g := List.idxOf_lt_length_of_mem hm
  refine ⟨?_, hlt⟩
  unfold pj
  rw [Nat.mod_eq_of_lt hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some]
  exact List.getElem_idxOf hlt

/-- Old name of `exc_pj_congr`, for files outside the scope of hub task 4638. -/
alias fxb2_pj_congr := exc_pj_congr

/-- Adding one to both sides preserves equality of remainders modulo `K`:
`a % K = b % K` implies `(a + 1) % K = (b + 1) % K`. -/
theorem fxb2_succ_mod (K a b : ℕ) (h : a % K = b % K) : (a + 1) % K = (b + 1) % K := by
  rw [Nat.add_mod a, h, ← Nat.add_mod]

/-- The predecessor modulo `K`: if `0 < K` and `a % K = (b + 1) % K`, then stepping
back one place from `a` modulo `K`, written `(a + K - 1) % K`, gives `b % K`. -/
theorem fxb2_pred_mod (K a b : ℕ) (hK : 0 < K) (h : a % K = (b + 1) % K) :
    (a + K - 1) % K = b % K := by
  have e1 : a + K - 1 = a + (K - 1) := by omega
  have e2 : b + 1 + (K - 1) = b + K := by omega
  rw [e1, ← Nat.mod_add_mod, h, Nat.mod_add_mod, e2, Nat.add_mod_right]

/-- Two forward steps compose: stepping `a` nodes forward from `x` and then `b`
more nodes forward is the same as stepping `a + b` nodes forward from `x`,
where `fw n x t = (x + t) % n`. -/
theorem fxb2_fw_fw (n x a b : ℕ) : fw n (fw n x a) b = fw n x (a + b) := by
  unfold fw; rw [Nat.mod_add_mod, Nat.add_assoc]

/-- The unique node below `n` representing a sum in `ZMod n`: with `0 < n`,
`y < n`, and `(y : ZMod n) = (p : ZMod n) + (u : ZMod n)`, `y` is the forward
step `fw n p u = (p + u) % n` from `p` by `u` nodes. -/
theorem fxb2_node (n : ℕ) (hn : 0 < n) (y p u : ℕ) (hy : y < n)
    (h : (y : ZMod n) = (p : ZMod n) + (u : ZMod n)) : y = fw n p u :=
  eq_of_cast_eq hy (Nat.mod_lt _ hn) (by rw [cast_fw]; exact h)

/-- Occupied `x` and `x + d` with empty nodes between them are consecutive robots. -/
theorem fxb2_succ (n : ℕ) (g : ℕ → ℕ) (hk2 : 2 ≤ kk n g) (x d : ℕ) (hx : x < n) (hgx : 0 < g x)
    (hd0 : 0 < d) (hemp : ∀ t, 0 < t → t < d → g (fw n x t) = 0) (hy : 0 < g (fw n x d)) :
    gap n g ((occ n g).idxOf x) = d ∧ pj n g ((occ n g).idxOf x + 1) = fw n x d := by
  obtain ⟨hpj, -⟩ := fxb2_pj_idx n g x hx hgx
  have hK : 0 < kk n g := by omega
  have hG0 := gap_pos n g hk2 ((occ n g).idxOf x)
  have hfw := b2_fw_gap n g hK ((occ n g).idxOf x)
  rw [hpj] at hfw
  have hocc := (pj_occupied n g hK ((occ n g).idxOf x + 1)).2
  have hGd : gap n g ((occ n g).idxOf x) = d := by
    rcases lt_trichotomy (gap n g ((occ n g).idxOf x)) d with h | h | h
    · have := hemp _ hG0 h; rw [hfw] at this; omega
    · exact h
    · have := between_empty n g ((occ n g).idxOf x) d hd0 h; rw [hpj] at this; omega
  exact ⟨hGd, by rw [← hfw, hGd]⟩

/-- Empty nodes after `x` up to `x + D`: the gap after `x` exceeds `D`. -/
theorem fxb2_gap_gt (n : ℕ) (g : ℕ → ℕ) (hk2 : 2 ≤ kk n g) (x D : ℕ) (hx : x < n)
    (hgx : 0 < g x) (hemp : ∀ t, 0 < t → t ≤ D → g (fw n x t) = 0) :
    D < gap n g ((occ n g).idxOf x) := by
  obtain ⟨hpj, -⟩ := fxb2_pj_idx n g x hx hgx
  have hK : 0 < kk n g := by omega
  have hG0 := gap_pos n g hk2 ((occ n g).idxOf x)
  have hfw := b2_fw_gap n g hK ((occ n g).idxOf x)
  rw [hpj] at hfw
  have hocc := (pj_occupied n g hK ((occ n g).idxOf x + 1)).2
  by_contra h
  have := hemp _ hG0 (by omega)
  rw [hfw] at this; omega

/-- Empty nodes before `x` down to `x - D`: the gap before `x` exceeds `D`. -/
theorem fxb2_gap_gt_bwd (n : ℕ) (g : ℕ → ℕ) (hk2 : 2 ≤ kk n g) (x D : ℕ) (hx : x < n)
    (hgx : 0 < g x)
    (hemp : ∀ t, 0 < t → t ≤ D → ∀ y < n, (y : ZMod n) = (x : ZMod n) - (t : ZMod n) → g y = 0) :
    D < gap n g ((occ n g).idxOf x + kk n g - 1) := by
  obtain ⟨hpj, -⟩ := fxb2_pj_idx n g x hx hgx
  have hK : 0 < kk n g := by omega
  have hG0 := gap_pos n g hk2 ((occ n g).idxOf x + kk n g - 1)
  have hfw := b2_fw_gap n g hK ((occ n g).idxOf x + kk n g - 1)
  have e : pj n g ((occ n g).idxOf x + kk n g - 1 + 1) = x := by
    rw [exc_pj_congr n g _ ((occ n g).idxOf x) (by
      rw [show (occ n g).idxOf x + kk n g - 1 + 1 = (occ n g).idxOf x + kk n g by omega,
        Nat.add_mod_right])]
    exact hpj
  rw [e] at hfw
  have hp := pj_occupied n g hK ((occ n g).idxOf x + kk n g - 1)
  by_contra h
  have hc := congrArg (fun y : ℕ => (y : ZMod n)) hfw
  simp only [cast_fw] at hc
  have := hemp _ hG0 (by omega) _ hp.1 (by rw [← hc]; ring)
  omega

/-- Robot `j` is isolated when neither neighbouring link holds: `h1` says the
forward link `link n g j` is `false`, and `h2` says the backward link
`link n g (j + kk n g - 1)` is `false`. Then `isolated n g j = true`. -/
theorem fxb2_iso (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (h1 : link n g j = false)
    (h2 : link n g (j + kk n g - 1) = false) : isolated n g j = true := by
  simp [isolated, h1, h2]

/-- A robot in a block of size at least `2` is not isolated: `2 ≤ bsize n g j`
means at least one neighbouring link holds, so `isolated n g j = false`. -/
theorem fxb2_not_iso (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (h : 2 ≤ bsize n g j) :
    isolated n g j = false := by
  cases h1 : link n g j
  · cases h2 : link n g (j + kk n g - 1)
    · exfalso
      have e1 : fwdRun n g j = 0 := by
        rw [b2_fwdRun_eq]; exact b2tw_zero _ _ (by simpa using h1)
      have e2 : bwdRun n g j = 0 := by
        rw [b2_bwdRun_eq]; exact b2tw_zero _ _ (by simpa using h2)
      unfold bsize at h; omega
    · simp [isolated, h1, h2]
  · simp [isolated, h1]

/-- A gap strictly larger than the interdistance `dmin n g` is not a link:
`link n g j` is `gap n g j == dmin n g`, so `dmin n g < gap n g j` gives
`link n g j = false`. -/
theorem fxb2_link_false (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (h : dmin n g < gap n g j) :
    link n g j = false := by
  simp only [link, beq_eq_false_iff_ne]; omega

/-- A configuration with an isolated robot is of type A: from `hj : j < kk n g`
(so `j` is among the robots) and `isolated n g j = true`, `kind n g = .A`,
the first case of the definition of `kind`. -/
theorem fxb2_kind_A (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (hj : j < kk n g) (h : isolated n g j = true) :
    kind n g = .A := by
  unfold kind
  rw [ite_eq_left (List.any_eq_true.mpr ⟨j, by simpa [robots] using hj, h⟩)]

theorem fxb2_target_fwd (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (hj : j < kk n g)
    (hi : isolated n g j = true) (hn1 : isolated n g (j + 1) = false) :
    bsize n g (j + 1) ≤ fixedATargetSize n g := by
  unfold fixedATargetSize
  apply b2_le_foldr_max
  refine List.mem_map.mpr ⟨(bsize n g (j + 1), gap n g j, fw n (pj n g j) 1), ?_, rfl⟩
  unfold fixedACandidates
  refine List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr ⟨by simpa [robots] using hj, hi⟩, ?_⟩
  simp [nbIso, hn1]

theorem fxb2_target_bwd (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (hj : j < kk n g)
    (hi : isolated n g j = true) (hn1 : isolated n g (j + kk n g - 1) = false) :
    bsize n g (j + kk n g - 1) ≤ fixedATargetSize n g := by
  unfold fixedATargetSize
  apply b2_le_foldr_max
  refine List.mem_map.mpr ⟨(bsize n g (j + kk n g - 1), gap n g (j + kk n g - 1),
    bw n (pj n g j) 1), ?_, rfl⟩
  unfold fixedACandidates
  refine List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr ⟨by simpa [robots] using hj, hi⟩, ?_⟩
  simp [nbIso, hn1]

theorem fxb2_const (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (f : ℕ) (hf : link n g f = false)
    (a m : ℕ) (hl : ∀ v < m, link n g (a + v) = true) :
    ∀ u ≤ m, bsize n g (a + u) = bsize n g a := by
  intro u
  induction u with
  | zero => intro _; rfl
  | succ u ih =>
    intro hu
    rw [← ih (by omega), ← Nat.add_assoc]
    exact b2_step n g hK f hf (a + u) (hl u (by omega))

/-! ### Blocks that keep their robots -/

/-- The setting of a round: blocks above size `s` stay where they are, and the nodes inside
their links stay empty. -/
structure FxB2Ctx (n : ℕ) (g g' : ℕ → ℕ) (s : ℕ) : Prop where
  hn : 0 < n
  hk2 : 2 ≤ kk n g
  hkk : kk n g' = kk n g
  hf : ∃ f, link n g f = false
  hd : dmin n g' = dmin n g
  hocc : ∀ a, s < bsize n g a → 0 < g' (pj n g a)
  hemp : ∀ j, link n g j = true → s < bsize n g j → ∀ u, 0 < u → u < dmin n g →
    g' (fw n (pj n g j) u) = 0

theorem fxb2_chain {n : ℕ} {g g' : ℕ → ℕ} {s : ℕ} (X : FxB2Ctx n g g' s)
    (a m : ℕ) (ha : s < bsize n g a) (hl : ∀ v < m, link n g (a + v) = true) :
    ∀ u ≤ m, pj n g' ((occ n g').idxOf (pj n g a) + u) = pj n g (a + u) ∧
      (u < m → link n g' ((occ n g').idxOf (pj n g a) + u) = true) := by
  have hK : 0 < kk n g := by have := X.hk2; omega
  have hK' : 0 < kk n g' := by rw [X.hkk]; exact hK
  have hk2' : 2 ≤ kk n g' := by rw [X.hkk]; exact X.hk2
  obtain ⟨f, hf⟩ := X.hf
  have hconst := fxb2_const n g hK f hf a m hl
  have hdpos := b2_dmin_pos n g X.hn X.hk2
  have base : pj n g' ((occ n g').idxOf (pj n g a)) = pj n g a :=
    (fxb2_pj_idx n g' _ (pj_occupied n g hK a).1 (X.hocc a ha)).1
  have step : ∀ u < m, pj n g' ((occ n g').idxOf (pj n g a) + u) = pj n g (a + u) →
      pj n g' ((occ n g').idxOf (pj n g a) + u + 1) = pj n g (a + u + 1) ∧
        link n g' ((occ n g').idxOf (pj n g a) + u) = true := by
    intro u hu ih
    have hsu : s < bsize n g (a + u) := by rw [hconst u hu.le]; exact ha
    have hsu1 : s < bsize n g (a + u + 1) := by rw [Nat.add_assoc, hconst (u + 1) hu]; exact ha
    have hgap : gap n g (a + u) = dmin n g := by simpa [link] using hl u hu
    have hfw := b2_fw_gap n g hK (a + u)
    rw [hgap] at hfw
    obtain ⟨hg1, hg2⟩ := fxb2_succ n g' hk2' (pj n g (a + u)) (dmin n g)
      (pj_occupied n g hK _).1 (X.hocc _ hsu) hdpos
      (fun t ht0 ht => X.hemp _ (hl u hu) hsu t ht0 ht) (by rw [hfw]; exact X.hocc _ hsu1)
    have hJ : pj n g' ((occ n g').idxOf (pj n g (a + u))) = pj n g (a + u) :=
      (fxb2_pj_idx n g' _ (pj_occupied n g hK _).1 (X.hocc _ hsu)).1
    have hm := b2_pj_inj n g' hK' _ _ (hJ.trans ih.symm)
    refine ⟨?_, ?_⟩
    · rw [exc_pj_congr n g' _ _ (fxb2_succ_mod _ _ _ hm.symm), hg2, hfw]
    · rw [exc_link_congr n g' _ _ hm.symm]
      simp [link, hg1, X.hd]
  have hpos : ∀ u ≤ m, pj n g' ((occ n g').idxOf (pj n g a) + u) = pj n g (a + u) := by
    intro u
    induction u with
    | zero => intro _; exact base
    | succ u ih =>
      intro hu
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact (step u (by omega) (ih (by omega))).1
  intro u hu
  exact ⟨hpos u hu, fun h => (step u h (hpos u hu)).2⟩

theorem fxb2_fwd_links {n : ℕ} {g g' : ℕ → ℕ} {s : ℕ} (X : FxB2Ctx n g g' s) (a : ℕ)
    (ha : s < bsize n g a) :
    ∀ v < fwdRun n g a, link n g' ((occ n g').idxOf (pj n g a) + v) = true := by
  intro v hv
  have hl : ∀ v < fwdRun n g a, link n g (a + v) = true := fun v hv =>
    fxb2_tw_prefix _ (fun t => link n g (a + t)) v hv
  exact (fxb2_chain X a (fwdRun n g a) ha hl v hv.le).2 hv

theorem fxb2_bwd_links {n : ℕ} {g g' : ℕ → ℕ} {s : ℕ} (X : FxB2Ctx n g g' s) (a : ℕ)
    (ha : s < bsize n g a) :
    ∀ t < bwdRun n g a, link n g' ((occ n g').idxOf (pj n g a) + kk n g' - 1 - t) = true := by
  have hK : 0 < kk n g := by have := X.hk2; omega
  have hK' : 0 < kk n g' := by rw [X.hkk]; exact hK
  obtain ⟨f, hf⟩ := X.hf
  have hrK : bwdRun n g a ≤ kk n g :=
    fxb2_tw_le (fun t => link n g (a + kk n g - 1 - t)) (kk n g)
  have hl : ∀ v < bwdRun n g a, link n g (a + kk n g - bwdRun n g a + v) = true := by
    intro v hv
    have : link n g (a + kk n g - 1 - (bwdRun n g a - 1 - v)) = true :=
      fxb2_tw_prefix _ (fun t => link n g (a + kk n g - 1 - t)) (bwdRun n g a - 1 - v)
        (show bwdRun n g a - 1 - v < bwdRun n g a by omega)
    rwa [show a + kk n g - 1 - (bwdRun n g a - 1 - v) = a + kk n g - bwdRun n g a + v by omega]
      at this
  have hconst := fxb2_const n g hK f hf _ _ hl
  have he : a + kk n g - bwdRun n g a + bwdRun n g a = a + kk n g := by omega
  have hs0 : s < bsize n g (a + kk n g - bwdRun n g a) := by
    rw [← hconst _ le_rfl, he, b2_bsize_congr n g (a + kk n g) a (Nat.add_mod_right _ _)]
    exact ha
  have hch := fxb2_chain X _ _ hs0 hl
  have h1 : pj n g' ((occ n g').idxOf (pj n g (a + kk n g - bwdRun n g a)) + bwdRun n g a) =
      pj n g a := by
    rw [(hch _ le_rfl).1, he]; exact exc_pj_congr n g _ _ (Nat.add_mod_right _ _)
  have base : pj n g' ((occ n g').idxOf (pj n g a)) = pj n g a :=
    (fxb2_pj_idx n g' _ (pj_occupied n g hK a).1 (X.hocc a ha)).1
  have hcong := b2_pj_inj n g' hK' _ _ (h1.trans base.symm)
  intro t ht
  have hrK' : bwdRun n g a ≤ kk n g' := by rw [X.hkk]; exact hrK
  have e : ((occ n g').idxOf (pj n g a) + kk n g' - 1 - t) % kk n g' =
      ((occ n g').idxOf (pj n g (a + kk n g - bwdRun n g a)) + (bwdRun n g a - 1 - t)) %
        kk n g' := by
    have e1 : (occ n g').idxOf (pj n g (a + kk n g - bwdRun n g a)) + (bwdRun n g a - 1 - t) +
        kk n g' = ((occ n g').idxOf (pj n g (a + kk n g - bwdRun n g a)) + bwdRun n g a) +
          (kk n g' - 1 - t) := by omega
    have e2 : (occ n g').idxOf (pj n g a) + kk n g' - 1 - t =
        (occ n g').idxOf (pj n g a) + (kk n g' - 1 - t) := by omega
    rw [← Nat.add_mod_right ((occ n g').idxOf (pj n g (a + kk n g - bwdRun n g a)) +
      (bwdRun n g a - 1 - t)), e1, ← Nat.mod_add_mod, hcong, Nat.mod_add_mod, e2]
  rw [exc_link_congr n g' _ _ e]
  exact (hch _ (by omega)).2 (by omega)

/-- A block above size `s` keeps at least its size. -/
theorem fxb2_bsize_ge {n : ℕ} {g g' : ℕ → ℕ} {s : ℕ} (X : FxB2Ctx n g g' s) (a : ℕ)
    (ha : s < bsize n g a) :
    bsize n g a ≤ bsize n g' ((occ n g').idxOf (pj n g a)) := by
  have h1 : fwdRun n g a ≤ fwdRun n g' ((occ n g').idxOf (pj n g a)) := by
    rw [b2_fwdRun_eq n g' _]
    exact fxb2_tw_ge _ _ _
      (by rw [X.hkk]; exact fxb2_tw_le (fun t => link n g (a + t)) (kk n g))
      (fxb2_fwd_links X a ha)
  have h2 : bwdRun n g a ≤ bwdRun n g' ((occ n g').idxOf (pj n g a)) := by
    rw [b2_bwdRun_eq n g' _]
    exact fxb2_tw_ge _ _ _
      (by rw [X.hkk]; exact fxb2_tw_le (fun t => link n g (a + kk n g - 1 - t)) (kk n g))
      (fxb2_bwd_links X a ha)
  unfold bsize; omega


theorem fixed_setup_B2 (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hne : c' ≠ c)
    (hB : kind n (cfgOf c) = .B2) :
    ∃ s, FixedSetupTransfer s c c' := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k hn c hr.free
  have hkk' : kk n (cfgOf c') = k := kk_cfgOf n k hn c' hr.freeNext
  have hK0 : 0 < kk n (cfgOf c) := by omega
  have hk2 : 2 ≤ kk n (cfgOf c) := by omega
  have hk2' : 2 ≤ kk n (cfgOf c') := by omega
  have hinj := injective_of_free c hr.free
  obtain ⟨f, hf⟩ := b2_exists_false n (cfgOf c) hB
  have hpos : ∀ i, 0 < cfgOf c (c i).val := fun i => by
    unfold cfgOf ringCount; rw [ZMod.natCast_zmod_val]; exact Finset.card_pos.mpr ⟨i, by simp⟩
  have hpos' : ∀ i, 0 < cfgOf c' (c' i).val := fun i => by
    unfold cfgOf ringCount; rw [ZMod.natCast_zmod_val]; exact Finset.card_pos.mpr ⟨i, by simp⟩
  have hval : ∀ x, x < n → 0 < cfgOf c x → ∃ i, (c i).val = x := fun x hx h => by
    obtain ⟨i, hi⟩ := b2m_exists_robot n k c x h
    exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hx]⟩
  have hval' : ∀ x, x < n → 0 < cfgOf c' x → ∃ i, (c' i).val = x := fun x hx h => by
    obtain ⟨i, hi⟩ := b2m_exists_robot n k c' x h
    exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hx]⟩
  -- a robot that moves is a type-B2 player stepping out of a least block
  have hmv : ∀ i, c' i ≠ c i → ∃ j < kk n (cfgOf c),
      bsize n (cfgOf c) j = b2s n (cfgOf c) ∧ (c i).val = pj n (cfgOf c) j ∧
      ((link n (cfgOf c) j = false ∧ bsize n (cfgOf c) (j + 1) = b2S n (cfgOf c) ∧
          (c' i).val = fw n (pj n (cfgOf c) j) 1) ∨
        (link n (cfgOf c) (j + kk n (cfgOf c) - 1) = false ∧
          bsize n (cfgOf c) (j + kk n (cfgOf c) - 1) = b2S n (cfgOf c) ∧
          (c' i).val = bw n (pj n (cfgOf c) j) 1)) := by
    intro i hne'
    rcases hr.step i with h | ⟨b, h⟩
    · exact absurd h hne'
    · rw [h] at hne' ⊢
      have hp := (moveOf_spec n k hk hkn hc c
        (fun x hx => le_trans (hr.free x hx) (by omega)) i b).2 hne'
      unfold PlaysAt at hp
      rw [ite_eq_left hr.free] at hp
      unfold setupPlayers at hp
      rw [hB] at hp
      obtain ⟨j, e, hj, hjs, he, heS, hx, hy⟩ := b2_mem_players n (cfgOf c) _ _ hp
      refine ⟨j, hj, hjs, hx, ?_⟩
      rcases b2_mem_nbBlk n (cfgOf c) j e he with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
      · exact Or.inl ⟨b2_link_of_last n (cfgOf c) hK0 f hf j hl, heS, hy⟩
      · exact Or.inr ⟨b2_link_of_first n (cfgOf c) hK0 f hf j hl, heS, hy⟩
  have hstay : ∀ a, b2s n (cfgOf c) < bsize n (cfgOf c) a → ∀ i,
      (c i).val = pj n (cfgOf c) a → c' i = c i := by
    intro a ha i hi
    by_contra hne'
    obtain ⟨j', -, hjs', hx', -⟩ := hmv i hne'
    have hm := b2_pj_inj n (cfgOf c) hK0 a j' (hi.symm.trans hx')
    rw [b2_bsize_congr n (cfgOf c) a j' hm, hjs'] at ha
    exact lt_irrefl _ ha
  have hocc : ∀ a, b2s n (cfgOf c) < bsize n (cfgOf c) a →
      0 < cfgOf c' (pj n (cfgOf c) a) := by
    intro a ha
    obtain ⟨i, hi⟩ := hval _ (pj_occupied n (cfgOf c) hK0 a).1 (pj_occupied n (cfgOf c) hK0 a).2
    have h1 := hpos' i
    rw [hstay a ha i hi, hi] at h1
    exact h1
  -- what can occupy a node after the round
  have hland : ∀ y < n, 0 < cfgOf c' y → (∃ i, (c i).val = y ∧ c' i = c i) ∨
      ∃ j < kk n (cfgOf c), bsize n (cfgOf c) j = b2s n (cfgOf c) ∧
        ((link n (cfgOf c) j = false ∧ (y : ZMod n) = (pj n (cfgOf c) j : ZMod n) + 1) ∨
         (link n (cfgOf c) (j + kk n (cfgOf c) - 1) = false ∧
           (y : ZMod n) = (pj n (cfgOf c) j : ZMod n) - 1)) := by
    intro y hy hgy
    obtain ⟨i, hi⟩ := hval' y hy hgy
    by_cases hm : c' i = c i
    · exact Or.inl ⟨i, by rw [← hm]; exact hi, hm⟩
    · obtain ⟨j, hj, hjs, -, hcase⟩ := hmv i hm
      right
      refine ⟨j, hj, hjs, ?_⟩
      have hyc : (y : ZMod n) = (((c' i).val : ℕ) : ZMod n) := by rw [hi]
      rcases hcase with ⟨hl, -, he⟩ | ⟨hl, -, he⟩
      · exact Or.inl ⟨hl, by rw [hyc, he, cast_fw, Nat.cast_one]⟩
      · exact Or.inr ⟨hl, by rw [hyc, he, cast_bw n _ _ hn, Nat.cast_one]⟩
  -- the inside of a gap stays empty, except next to a mover's own block
  have hgapE : ∀ j u, 0 < u → u < gap n (cfgOf c) j →
      (u = 1 → b2s n (cfgOf c) < bsize n (cfgOf c) j ∨ link n (cfgOf c) j = true) →
      (u + 1 = gap n (cfgOf c) j →
        b2s n (cfgOf c) < bsize n (cfgOf c) (j + 1) ∨ link n (cfgOf c) j = true) →
      cfgOf c' (fw n (pj n (cfgOf c) j) u) = 0 := by
    intro j u hu0 hug h1 h2
    by_contra hne'
    have hlt : fw n (pj n (cfgOf c) j) u < n := Nat.mod_lt _ hn
    have hem := between_empty n (cfgOf c) j u hu0 hug
    have hxj := pj_occupied n (cfgOf c) hK0 j
    rcases hland _ hlt (Nat.pos_of_ne_zero hne') with ⟨i, hi, -⟩ | ⟨j', -, hjs', hc'⟩
    · have := hpos i; rw [hi] at this; omega
    · have hxj' := pj_occupied n (cfgOf c) hK0 j'
      rcases hc' with ⟨hl', he⟩ | ⟨hl', he⟩
      · rw [cast_fw] at he
        rcases Nat.lt_or_ge 1 u with hu1 | hu1
        · have e : pj n (cfgOf c) j' = fw n (pj n (cfgOf c) j) (u - 1) :=
            fxb2_node n hn _ _ _ hxj'.1 (by
              push_cast [Nat.cast_sub (show 1 ≤ u by omega)]; linear_combination -he)
          have := between_empty n (cfgOf c) j (u - 1) (by omega) (by omega)
          rw [← e] at this; omega
        · have hu : u = 1 := by omega
          subst hu
          have e : pj n (cfgOf c) j' = pj n (cfgOf c) j :=
            eq_of_cast_eq hxj'.1 hxj.1 (by push_cast at he; linear_combination -he)
          have hm := b2_pj_inj n (cfgOf c) hK0 _ _ e
          rcases h1 rfl with h | h
          · rw [← b2_bsize_congr n (cfgOf c) _ _ hm, hjs'] at h; exact lt_irrefl _ h
          · rw [exc_link_congr n (cfgOf c) _ _ hm, h] at hl'; exact absurd hl' (by simp)
      · rw [cast_fw] at he
        have e : pj n (cfgOf c) j' = fw n (pj n (cfgOf c) j) (u + 1) :=
          fxb2_node n hn _ _ _ hxj'.1 (by push_cast; linear_combination -he)
        rcases Nat.lt_or_ge (u + 1) (gap n (cfgOf c) j) with hu1 | hu1
        · have := between_empty n (cfgOf c) j (u + 1) (by omega) hu1
          rw [← e] at this; omega
        · have hu : u + 1 = gap n (cfgOf c) j := by omega
          rw [hu, b2_fw_gap n (cfgOf c) hK0 j] at e
          have hm := b2_pj_inj n (cfgOf c) hK0 _ _ e
          rcases h2 hu with h | h
          · rw [← b2_bsize_congr n (cfgOf c) _ _ hm, hjs'] at h; exact lt_irrefl _ h
          · rw [exc_link_congr n (cfgOf c) _ j (fxb2_pred_mod _ _ _ hK0 hm), h] at hl'
            exact absurd hl' (by simp)
  have X : FxB2Ctx n (cfgOf c) (cfgOf c') (b2s n (cfgOf c)) :=
    { hn := hn, hk2 := hk2, hkk := by rw [hkk, hkk'], hf := ⟨f, hf⟩, hd := hr.sameDistance,
      hocc := hocc,
      hemp := fun j hl hsj u hu0 hud => by
        have hgap : gap n (cfgOf c) j = dmin n (cfgOf c) := by simpa [link] using hl
        exact hgapE j u hu0 (by omega) (fun _ => Or.inl hsj) (fun _ => Or.inr hl) }
  have hs1 : 1 ≤ b2s n (cfgOf c) := by
    unfold b2s
    exact one_le_foldr_min n (by omega) _ (fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; unfold bsize; omega)
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hne
  obtain ⟨j, hj, hjs, hx, hcase⟩ := hmv i0 hi0
  have hxn := pj_occupied n (cfgOf c) hK0 j
  have hfb : fixedBlockSize c i0 = b2s n (cfgOf c) := by
    have h := fxb2_pj_idx n (cfgOf c) _ (ZMod.val_lt _) (hpos i0)
    show bsize n (cfgOf c) ((occ n (cfgOf c)).idxOf (c i0).val) = _
    rw [b2_bsize_congr n (cfgOf c) _ j (b2_pj_inj n (cfgOf c) hK0 _ _ (h.1.trans hx)), hjs]
  have hiso := b2m_not_iso n (cfgOf c) hB j hj
  have hdpos := b2_dmin_pos n (cfgOf c) hn hk2
  have hd := hr.sameDistance
  have hSs : b2s n (cfgOf c) < b2S n (cfgOf c) := by
    have hle : ∀ q, bsize n (cfgOf c) q = b2S n (cfgOf c) →
        b2s n (cfgOf c) < b2S n (cfgOf c) := by
      intro q hq
      have h1 := b2_s_le n (cfgOf c) hK0 q
      rcases Nat.lt_or_ge (b2s n (cfgOf c)) (b2S n (cfgOf c)) with h | h
      · exact h
      · exact (b2_no_bigger n (cfgOf c) hK0 hB f hf (by omega) j hj hjs).elim
    rcases hcase with ⟨-, hq, -⟩ | ⟨-, hq, -⟩
    · exact hle _ hq
    · exact hle _ hq
  have hstayer : ∀ i, (c i).val = pj n (cfgOf c) j → c' i = c i → False := by
    intro i hi hci
    have : i = i0 := hinj (ZMod.val_injective n (hi.trans hx.symm))
    subst this; exact hi0 hci
  refine ⟨b2s n (cfgOf c), hs1, ?_, ?_⟩
  · intro i hi
    have hp := fxb2_pj_idx n (cfgOf c) _ (ZMod.val_lt _) (hpos i)
    have hi' : b2s n (cfgOf c) < bsize n (cfgOf c) ((occ n (cfgOf c)).idxOf (c i).val) := hi
    have hst := hstay _ hi' i hp.1.symm
    have hge := fxb2_bsize_ge X _ hi'
    rw [hp.1] at hge
    show bsize n (cfgOf c) ((occ n (cfgOf c)).idxOf (c i).val) ≤
      bsize n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i).val)
    rw [hst]; exact hge
  rcases hcase with ⟨hl, hjS, hy⟩ | ⟨hl, hjS, hy⟩
  · -- the mover steps forward, toward block `j + 1`
    have hlp : link n (cfgOf c) (j + kk n (cfgOf c) - 1) = true := by
      cases h : link n (cfgOf c) (j + kk n (cfgOf c) - 1)
      · rw [fxb2_iso n (cfgOf c) j hl h] at hiso; exact absurd hiso (by simp)
      · rfl
    have hGne : gap n (cfgOf c) j ≠ dmin n (cfgOf c) := by simpa [link] using hl
    have hGge := dmin_le_gap n (cfgOf c) hK0 j
    have hy1 : pj n (cfgOf c) (j + 1) = fw n (pj n (cfgOf c) j) (gap n (cfgOf c) j) :=
      (b2_fw_gap n (cfgOf c) hK0 j).symm
    have hS1 : b2s n (cfgOf c) < bsize n (cfgOf c) (j + 1) := by rw [hjS]; exact hSs
    have hyocc := hocc _ hS1
    have hzn : (c' i0).val < n := ZMod.val_lt _
    have hzocc := hpos' i0
    have hzz : ∀ t, fw n (c' i0).val t = fw n (pj n (cfgOf c) j) (1 + t) := fun t => by
      rw [hy, fxb2_fw_fw]
    have hint : ∀ u, 1 < u → u < gap n (cfgOf c) j →
        cfgOf c' (fw n (pj n (cfgOf c) j) u) = 0 :=
      fun u hu1 huG => hgapE j u (by omega) huG (fun h => absurd h (by omega))
        (fun _ => Or.inl hS1)
    obtain ⟨hgz, hpz⟩ := fxb2_succ n (cfgOf c') hk2' (c' i0).val (gap n (cfgOf c) j - 1) hzn
      hzocc (by omega) (fun t ht0 ht => by rw [hzz]; exact hint _ (by omega) (by omega))
      (by rw [hzz, show 1 + (gap n (cfgOf c) j - 1) = gap n (cfgOf c) j by omega, ← hy1]
          exact hyocc)
    have hm'lt := (fxb2_pj_idx n (cfgOf c') _ hzn hzocc).2
    have hy'p := (fxb2_pj_idx n (cfgOf c') _ (pj_occupied n (cfgOf c) hK0 (j + 1)).1 hyocc).1
    have hmy : ((occ n (cfgOf c')).idxOf (c' i0).val + 1) % kk n (cfgOf c') =
        ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j + 1))) % kk n (cfgOf c') :=
      b2_pj_inj n (cfgOf c') (by omega) _ _ (by
        rw [hpz, hzz, show 1 + (gap n (cfgOf c) j - 1) = gap n (cfgOf c) j by omega, hy'p, hy1])
    have hbig := fxb2_bsize_ge X _ hS1
    rcases Nat.lt_or_ge (dmin n (cfgOf c) + 1) (gap n (cfgOf c) j) with hG | hG
    · -- the mover is isolated: type A with a target of size at least `b2S`
      right
      have hfwd : dmin n (cfgOf c') <
          gap n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val) := by
        rw [hgz, hd]; omega
      have hbwd : dmin n (cfgOf c') <
          gap n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1) := by
        rw [hd]
        apply fxb2_gap_gt_bwd n (cfgOf c') hk2' _ _ hzn hzocc
        intro t ht0 htd w hw hwe
        have hzc : (((c' i0).val : ℕ) : ZMod n) = (pj n (cfgOf c) j : ZMod n) + 1 := by
          rw [hy, cast_fw, Nat.cast_one]
        have hpn := pj_occupied n (cfgOf c) hK0 (j + kk n (cfgOf c) - 1)
        have hgp : gap n (cfgOf c) (j + kk n (cfgOf c) - 1) = dmin n (cfgOf c) := by
          simpa [link] using hlp
        have hpx : fw n (pj n (cfgOf c) (j + kk n (cfgOf c) - 1)) (dmin n (cfgOf c)) =
            pj n (cfgOf c) j := by
          rw [← hgp, b2_fw_gap n (cfgOf c) hK0]
          exact exc_pj_congr n (cfgOf c) _ _ (by
            rw [show j + kk n (cfgOf c) - 1 + 1 = j + kk n (cfgOf c) by omega, Nat.add_mod_right])
        have hxc : (pj n (cfgOf c) j : ZMod n) =
            (pj n (cfgOf c) (j + kk n (cfgOf c) - 1) : ZMod n) + (dmin n (cfgOf c) : ZMod n) := by
          rw [← hpx, cast_fw]
        rcases Nat.lt_or_ge 1 t with ht1 | ht1
        · have hw' : w = fw n (pj n (cfgOf c) (j + kk n (cfgOf c) - 1))
              (dmin n (cfgOf c) + 1 - t) :=
            fxb2_node n hn _ _ _ hw (by
              rw [hwe, hzc, hxc]
              push_cast [Nat.cast_sub (show t ≤ dmin n (cfgOf c) + 1 by omega)]; ring)
          rw [hw']
          exact hgapE _ _ (by omega) (by omega) (fun _ => Or.inr hlp) (fun _ => Or.inr hlp)
        · have hwx : w = pj n (cfgOf c) j := eq_of_cast_eq hw hxn.1 (by
            rw [hwe, hzc, show t = 1 by omega]; push_cast; ring)
          rw [hwx]
          by_contra hne'
          rcases hland _ hxn.1 (Nat.pos_of_ne_zero hne') with ⟨i, hi, hci⟩ | ⟨j', -, -, hc'⟩
          · exact hstayer i hi hci
          · have hpj' := pj_occupied n (cfgOf c) hK0 j'
            rcases hc' with ⟨hl', he⟩ | ⟨-, he⟩
            · rcases Nat.lt_or_ge 1 (dmin n (cfgOf c)) with hd1 | hd1
              · have e : pj n (cfgOf c) j' = fw n (pj n (cfgOf c) (j + kk n (cfgOf c) - 1))
                    (dmin n (cfgOf c) - 1) :=
                  fxb2_node n hn _ _ _ hpj'.1 (by
                    push_cast [Nat.cast_sub (show 1 ≤ dmin n (cfgOf c) by omega)]
                    linear_combination -he + hxc)
                have := between_empty n (cfgOf c) (j + kk n (cfgOf c) - 1) (dmin n (cfgOf c) - 1)
                  (by omega) (by omega)
                rw [← e] at this; omega
              · have hd1' : dmin n (cfgOf c) = 1 := by omega
                have e : pj n (cfgOf c) j' = pj n (cfgOf c) (j + kk n (cfgOf c) - 1) :=
                  eq_of_cast_eq hpj'.1 hpn.1 (by
                    rw [hd1'] at hxc; push_cast at hxc; linear_combination -he + hxc)
                have hm := b2_pj_inj n (cfgOf c) hK0 _ _ e
                rw [exc_link_congr n (cfgOf c) _ _ hm, hlp] at hl'
                exact absurd hl' (by simp)
            · have e : pj n (cfgOf c) j' = fw n (pj n (cfgOf c) j) 1 :=
                fxb2_node n hn _ _ _ hpj'.1 (by push_cast; linear_combination -he)
              have := between_empty n (cfgOf c) j 1 (by omega) (by omega)
              rw [← e] at this; omega
      have hiso' := fxb2_iso n (cfgOf c') _ (fxb2_link_false n (cfgOf c') _ hfwd)
        (fxb2_link_false n (cfgOf c') _ hbwd)
      refine ⟨fxb2_kind_A n (cfgOf c') _ hm'lt hiso', ?_⟩
      have hbs : bsize n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val + 1) =
          bsize n (cfgOf c') ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j + 1))) :=
        b2_bsize_congr n (cfgOf c') _ _ hmy
      have ht := fxb2_target_fwd n (cfgOf c') _ hm'lt hiso'
        (fxb2_not_iso n (cfgOf c') _ (by rw [hbs]; omega))
      rw [hbs] at ht
      omega
    · -- the mover joins block `j + 1`
      left
      refine ⟨i0, hfb.le, ?_⟩
      have hgd : gap n (cfgOf c) j = dmin n (cfgOf c) + 1 := by omega
      have hfr : fwdRun n (cfgOf c) (j + 1) = b2S n (cfgOf c) - 1 := by
        have hb : bwdRun n (cfgOf c) (j + 1) = 0 := by
          rw [b2_bwdRun_eq]; apply b2tw_zero
          show link n (cfgOf c) (j + 1 + kk n (cfgOf c) - 1 - 0) = false
          rw [exc_link_congr n (cfgOf c) _ j (by
            rw [show j + 1 + kk n (cfgOf c) - 1 - 0 = j + kk n (cfgOf c) by omega,
              Nat.add_mod_right])]
          exact hl
        have := hjS; unfold bsize at this; omega
      have hflt : fwdRun n (cfgOf c) (j + 1) < kk n (cfgOf c) :=
        b2tw_lt _ _ (b2_some_false n (cfgOf c) hK0 f hf (j + 1))
      have hlinks := fxb2_fwd_links X _ hS1
      have hrun : b2S n (cfgOf c) ≤
          fwdRun n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val) := by
        rw [b2_fwdRun_eq]
        apply fxb2_tw_ge _ _ _ (by omega)
        intro t ht
        show link n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val + t) = true
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0
          simp [link, hgz, hd, hgd]
        · rw [exc_link_congr n (cfgOf c') _
            ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j + 1)) + (t - 1)) (by
            rw [show (occ n (cfgOf c')).idxOf (c' i0).val + t =
              ((occ n (cfgOf c')).idxOf (c' i0).val + 1) + (t - 1) by omega,
              Nat.add_mod, hmy, ← Nat.add_mod])]
          exact hlinks _ (by omega)
      show b2s n (cfgOf c) < bsize n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val)
      unfold bsize; omega
  · -- the mover steps backward, toward block `j - 1`
    have hlj : link n (cfgOf c) j = true := by
      cases h : link n (cfgOf c) j
      · rw [fxb2_iso n (cfgOf c) j h hl] at hiso; exact absurd hiso (by simp)
      · rfl
    have hgj : gap n (cfgOf c) j = dmin n (cfgOf c) := by simpa [link] using hlj
    have hGne : gap n (cfgOf c) (j + kk n (cfgOf c) - 1) ≠ dmin n (cfgOf c) := by
      simpa [link] using hl
    have hGge := dmin_le_gap n (cfgOf c) hK0 (j + kk n (cfgOf c) - 1)
    have hpx : fw n (pj n (cfgOf c) (j + kk n (cfgOf c) - 1))
        (gap n (cfgOf c) (j + kk n (cfgOf c) - 1)) = pj n (cfgOf c) j := by
      rw [b2_fw_gap n (cfgOf c) hK0]
      exact exc_pj_congr n (cfgOf c) _ _ (by
        rw [show j + kk n (cfgOf c) - 1 + 1 = j + kk n (cfgOf c) by omega, Nat.add_mod_right])
    have hxc : (pj n (cfgOf c) j : ZMod n) =
        (pj n (cfgOf c) (j + kk n (cfgOf c) - 1) : ZMod n) +
          (gap n (cfgOf c) (j + kk n (cfgOf c) - 1) : ZMod n) := by
      rw [← hpx, cast_fw]
    have hpn := pj_occupied n (cfgOf c) hK0 (j + kk n (cfgOf c) - 1)
    have hzn : (c' i0).val < n := ZMod.val_lt _
    have hzocc := hpos' i0
    have hzc : (((c' i0).val : ℕ) : ZMod n) = (pj n (cfgOf c) j : ZMod n) - 1 := by
      rw [hy, cast_bw n _ _ hn, Nat.cast_one]
    have hzfw : (c' i0).val = fw n (pj n (cfgOf c) (j + kk n (cfgOf c) - 1))
        (gap n (cfgOf c) (j + kk n (cfgOf c) - 1) - 1) :=
      fxb2_node n hn _ _ _ hzn (by
        rw [hzc, hxc]
        push_cast [Nat.cast_sub (show 1 ≤ gap n (cfgOf c) (j + kk n (cfgOf c) - 1) by omega)]
        ring)
    have hS1 : b2s n (cfgOf c) < bsize n (cfgOf c) (j + kk n (cfgOf c) - 1) := by
      rw [hjS]; exact hSs
    have hpocc := hocc _ hS1
    have hint : ∀ u, 0 < u → u < gap n (cfgOf c) (j + kk n (cfgOf c) - 1) - 1 →
        cfgOf c' (fw n (pj n (cfgOf c) (j + kk n (cfgOf c) - 1)) u) = 0 :=
      fun u hu0 hu => hgapE _ u hu0 (by omega) (fun _ => Or.inl hS1)
        (fun h => absurd h (by omega))
    obtain ⟨hgp', hpp'⟩ := fxb2_succ n (cfgOf c') hk2' _
      (gap n (cfgOf c) (j + kk n (cfgOf c) - 1) - 1) hpn.1 hpocc (by omega) hint
      (by rw [← hzfw]; exact hzocc)
    rw [← hzfw] at hpp'
    have hz'lt := (fxb2_pj_idx n (cfgOf c') _ hzn hzocc).2
    have hz'p := (fxb2_pj_idx n (cfgOf c') _ hzn hzocc).1
    have hmz : ((occ n (cfgOf c')).idxOf (c' i0).val) % kk n (cfgOf c') =
        ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j + kk n (cfgOf c) - 1)) + 1) %
          kk n (cfgOf c') :=
      b2_pj_inj n (cfgOf c') (by omega) _ _ (hz'p.trans hpp'.symm)
    have hpred := fxb2_pred_mod _ _ _ (by omega) hmz
    have hbig := fxb2_bsize_ge X _ hS1
    rcases Nat.lt_or_ge (dmin n (cfgOf c) + 1) (gap n (cfgOf c) (j + kk n (cfgOf c) - 1))
      with hG | hG
    · -- the mover is isolated: type A with a target of size at least `b2S`
      right
      have hbwd : dmin n (cfgOf c') <
          gap n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1) := by
        rw [hd]
        apply fxb2_gap_gt_bwd n (cfgOf c') hk2' _ _ hzn hzocc
        intro t ht0 htd w hw hwe
        have hw' : w = fw n (pj n (cfgOf c) (j + kk n (cfgOf c) - 1))
            (gap n (cfgOf c) (j + kk n (cfgOf c) - 1) - 1 - t) :=
          fxb2_node n hn _ _ _ hw (by
            rw [hwe, hzc, hxc]
            push_cast [Nat.cast_sub (show t ≤ gap n (cfgOf c) (j + kk n (cfgOf c) - 1) - 1 by omega),
              Nat.cast_sub (show 1 ≤ gap n (cfgOf c) (j + kk n (cfgOf c) - 1) by omega)]
            ring)
        rw [hw']
        exact hint _ (by omega) (by omega)
      have hfwd : dmin n (cfgOf c') <
          gap n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val) := by
        rw [hd]
        apply fxb2_gap_gt n (cfgOf c') hk2' _ _ hzn hzocc
        intro t ht0 htd
        have hwc : ((fw n (c' i0).val t : ℕ) : ZMod n) =
            (pj n (cfgOf c) j : ZMod n) + ((t - 1 : ℕ) : ZMod n) := by
          rw [cast_fw, hzc]; push_cast [Nat.cast_sub (show 1 ≤ t by omega)]; ring
        rcases Nat.lt_or_ge 1 t with ht1 | ht1
        · rw [fxb2_node n hn (fw n (c' i0).val t) _ _ (Nat.mod_lt _ hn) hwc]
          exact hgapE j (t - 1) (by omega) (by omega) (fun _ => Or.inr hlj) (fun _ => Or.inr hlj)
        · have hwx : fw n (c' i0).val t = pj n (cfgOf c) j :=
            eq_of_cast_eq (Nat.mod_lt _ hn) hxn.1 (by rw [hwc, show t - 1 = 0 by omega]; simp)
          rw [hwx]
          by_contra hne'
          rcases hland _ hxn.1 (Nat.pos_of_ne_zero hne') with ⟨i, hi, hci⟩ | ⟨j', -, -, hc'⟩
          · exact hstayer i hi hci
          · have hpj' := pj_occupied n (cfgOf c) hK0 j'
            rcases hc' with ⟨-, he⟩ | ⟨hl', he⟩
            · have e : pj n (cfgOf c) j' = (c' i0).val :=
                eq_of_cast_eq hpj'.1 hzn (by rw [hzc]; linear_combination -he)
              rw [hzfw] at e
              have := between_empty n (cfgOf c) (j + kk n (cfgOf c) - 1)
                (gap n (cfgOf c) (j + kk n (cfgOf c) - 1) - 1) (by omega) (by omega)
              rw [← e] at this; omega
            · have e : pj n (cfgOf c) j' = fw n (pj n (cfgOf c) j) 1 :=
                fxb2_node n hn _ _ _ hpj'.1 (by push_cast; linear_combination -he)
              rcases Nat.lt_or_ge 1 (dmin n (cfgOf c)) with hd1 | hd1
              · have := between_empty n (cfgOf c) j 1 (by omega) (by omega)
                rw [← e] at this; omega
              · have e2 : pj n (cfgOf c) j' = pj n (cfgOf c) (j + 1) := by
                  rw [e, ← b2_fw_gap n (cfgOf c) hK0 j, hgj,
                    show dmin n (cfgOf c) = 1 by omega]
                have hm := b2_pj_inj n (cfgOf c) hK0 _ _ e2
                rw [exc_link_congr n (cfgOf c) _ j (fxb2_pred_mod _ _ _ hK0 hm), hlj] at hl'
                exact absurd hl' (by simp)
      have hiso' := fxb2_iso n (cfgOf c') _ (fxb2_link_false n (cfgOf c') _ hfwd)
        (fxb2_link_false n (cfgOf c') _ hbwd)
      refine ⟨fxb2_kind_A n (cfgOf c') _ hz'lt hiso', ?_⟩
      have hbs : bsize n (cfgOf c')
            ((occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1) =
          bsize n (cfgOf c')
            ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j + kk n (cfgOf c) - 1))) :=
        b2_bsize_congr n (cfgOf c') _ _ hpred
      have ht := fxb2_target_bwd n (cfgOf c') _ hz'lt hiso'
        (fxb2_not_iso n (cfgOf c') _ (by rw [hbs]; omega))
      rw [hbs] at ht
      omega
    · -- the mover joins block `j - 1`
      left
      refine ⟨i0, hfb.le, ?_⟩
      have hgd : gap n (cfgOf c) (j + kk n (cfgOf c) - 1) = dmin n (cfgOf c) + 1 := by omega
      have hbr : bwdRun n (cfgOf c) (j + kk n (cfgOf c) - 1) = b2S n (cfgOf c) - 1 := by
        have hf0 : fwdRun n (cfgOf c) (j + kk n (cfgOf c) - 1) = 0 := by
          rw [b2_fwdRun_eq]; apply b2tw_zero; simpa using hl
        have := hjS; unfold bsize at this; omega
      have hblt : bwdRun n (cfgOf c) (j + kk n (cfgOf c) - 1) < kk n (cfgOf c) :=
        b2tw_lt _ _ (b2_some_false_bwd n (cfgOf c) hK0 f hf _)
      have hlinks := fxb2_bwd_links X _ hS1
      have hrun : b2S n (cfgOf c) ≤
          bwdRun n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val) := by
        rw [b2_bwdRun_eq]
        apply fxb2_tw_ge _ _ _ (by omega)
        intro t ht
        show link n (cfgOf c')
          ((occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1 - t) = true
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0
          rw [Nat.sub_zero, exc_link_congr n (cfgOf c') _ _ hpred]
          simp [link, hgp', hd, hgd]
        · rw [exc_link_congr n (cfgOf c') _
            ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j + kk n (cfgOf c) - 1)) +
              kk n (cfgOf c') - 1 - (t - 1)) (by
            rw [show (occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1 - t =
              (occ n (cfgOf c')).idxOf (c' i0).val + (kk n (cfgOf c') - 1 - t) by omega,
              ← Nat.mod_add_mod, hmz, Nat.mod_add_mod,
              show (occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j + kk n (cfgOf c) - 1)) + 1 +
                  (kk n (cfgOf c') - 1 - t) =
                (occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j + kk n (cfgOf c) - 1)) +
                  kk n (cfgOf c') - 1 - (t - 1) by omega])]
          exact hlinks _ (by omega)
      show b2s n (cfgOf c) < bsize n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val)
      unfold bsize; omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
