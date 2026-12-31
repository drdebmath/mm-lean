module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LeaderDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents / dispersed: the doubling wrapper of the leader election (subtask of hub task 3006)

Proves `LeaderPhaseExists` (Phases.lean) from `BlockBound` and `GuessSpec` (LeaderDefs.lean):
the doubling blocks on the global clock ([Chand2025Trees] Thm 4.7 without a known `λ`).

The wrapper `wStep` keeps the record `wEnc t k x = ⟨0, t, k, x⟩` (global clock `t`, block `k`,
inner record `x`) and, at the end of a block, either the `done` record `⟨1, y⟩` (when the inner
rule reports `ok y`) or the start of the next block. At the first round of block `k` the inner
record is read as `encGuess (guessLen k) (blockLen C k)` (`wEff`), so every block restarts the
election of `GuessSpec` from the start nodes; co-located agents are read through the same view
(all share the clock). The phase ends at `T = blockStart C (k* + 1)` for the first successful
block `k*`, which is at most the block `k` of `BlockBound` (labels below `n + n²` fit `guessLen k`
when `n ≤ 2^k`; `Δ ≤ n` by `nbr_inj`; `guessLen k ≤ 6 log₂ n + 18` from `k ≤ 3 log₂ n + 8`, the cap
of the ok clause of `GuessSpec`).

| source | Lean name | status |
|---|---|---|
| the wrapper rule | `wStep`, `wEnc`, `wEff`, `wRec`, `wDone`, `wInfo` | definitions |
| one round simulates the inner rule (shift lemma) | `wStep_next`, `wInv_next`, `wInv_mid`, `wInv_end`, `wInv_iter`, `wInv_end_run` | PROVED |
| all failed blocks restart from home | `wInv_start` | PROVED |
| schedule arithmetic | `block_decomp`, `blockStart_mono`, `two_pow_le_blockStart` | PROVED |
| record sizes | `size_pair_le'`, `size_wEnc`, `size_done`, `size_le_cube` | PROVED |
| `Δ ≤ n`, `Δ ≤ D`, labels fit `guessLen k` | `maxDeg_le_n`, `maxDeg_le_D`, `fits_of_le` | PROVED |
| [Chand2025Trees] Thm 4.7 without `λ` (doubling) | `leaderPhase_of_guess` | PROVED (from `BlockBound` and `GuessSpec`) |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-! ## The records of the wrapper -/

/-- A running record: clock `t`, block `k`, inner record `x` (tag `0`). -/
def wEnc (t k x : ℕ) : ℕ := Nat.pair 0 (Nat.pair t (Nat.pair k x))

/-- The clock of a running record. -/
def wClk (r : ℕ) : ℕ := r.unpair.2.unpair.1
/-- The block of a running record. -/
def wBlk (r : ℕ) : ℕ := r.unpair.2.unpair.2.unpair.1
/-- The inner record of a running record. -/
def wIn (r : ℕ) : ℕ := r.unpair.2.unpair.2.unpair.2

/-- Helper `wEnc_tag` of the doubling wrapper. -/
@[simp] theorem wEnc_tag (t k x : ℕ) : (wEnc t k x).unpair.1 = 0 := by simp [wEnc]
/-- Helper `wClk_enc` of the doubling wrapper. -/
@[simp] theorem wClk_enc (t k x : ℕ) : wClk (wEnc t k x) = t := by simp [wEnc, wClk]
/-- Helper `wBlk_enc` of the doubling wrapper. -/
@[simp] theorem wBlk_enc (t k x : ℕ) : wBlk (wEnc t k x) = k := by simp [wEnc, wBlk]
/-- Helper `wIn_enc` of the doubling wrapper. -/
@[simp] theorem wIn_enc (t k x : ℕ) : wIn (wEnc t k x) = x := by simp [wEnc, wIn]

/-- Helper `wEnc_zero` of the doubling wrapper. -/
theorem wEnc_zero : wEnc 0 0 0 = 0 := by decide

/-- The inner record an agent runs on: the start record of its block at the block start. -/
def wEff (C r : ℕ) : ℕ :=
  if wClk r = blockStart C (wBlk r) then encGuess (guessLen (wBlk r)) (blockLen C (wBlk r))
  else wIn r

/-- The next record from the old record `r` and the new inner record `y`: at the end of a block,
`done` (tag `1`) when `ok y`, else the start of the next block. -/
def wRec (ok : ℕ → Bool) (C r y : ℕ) : ℕ :=
  if wClk r + 1 = blockStart C (wBlk r + 1) then
    (if ok y then Nat.pair 1 y else wEnc (wClk r + 1) (wBlk r + 1) 0)
  else wEnc (wClk r + 1) (wBlk r) y

/-- **The doubling wrapper** of the rule `g`. -/
def wStep (g : Step) (ok : ℕ → Bool) (C : ℕ) : Step := fun d arr l r obs =>
  if r.unpair.1 = 0 then
    (wRec ok C r (g d arr l (wEff C r) (obs.map fun p => (p.1, wEff C p.2))).1,
      (g d arr l (wEff C r) (obs.map fun p => (p.1, wEff C p.2))).2)
  else (r, none)

/-- The phase is over (tag not `0`). -/
def wDone (r : ℕ) : Bool := decide (r.unpair.1 ≠ 0)

/-- The information of a `done` record. -/
def wInfo (info : ℕ → LeaderInfo) (r : ℕ) : LeaderInfo := info r.unpair.2

/-! ## One round of the wrapper -/

/-- Helper `absObs_map` of the doubling wrapper. -/
theorem absObs_map (w : GraphAgentInstance) (c gc : Fin w.team → Fin w.n × ℕ) (f : ℕ → ℕ)
    (hpos : ∀ j, (c j).1 = (gc j).1) (hf : ∀ j, f (c j).2 = (gc j).2) (i : Fin w.team) :
    (absObs w c i).map (fun p => (p.1, f p.2)) = absObs w gc i := by
  simp only [absObs, Multiset.map_map, Function.comp_def, hf, hpos]

/-- Helper `wStep_next` of the doubling wrapper. -/
theorem wStep_next (g : Step) (ok : ℕ → Bool) (C : ℕ) (w : GraphAgentInstance)
    (c gc : Fin w.team → Fin w.n × ℕ) (htag : ∀ j, (c j).2.unpair.1 = 0)
    (hpos : ∀ j, (c j).1 = (gc j).1) (heff : ∀ j, wEff C (c j).2 = (gc j).2) (i : Fin w.team) :
    absNext (wStep g ok C) w c i = ((absNext g w gc i).1, wRec ok C (c i).2 (absNext g w gc i).2) := by
  have hobs := absObs_map w c gc (wEff C) hpos heff i
  simp only [absNext, wStep, htag i, ite_true, heff i, hobs, hpos i]

/-- The run of `g` in block `k` from its start record. -/
def gconf (g : Step) (C : ℕ) (w : GraphAgentInstance) (k s : ℕ) : Fin w.team → Fin w.n × ℕ :=
  runFrom g w (homeConf w fun _ => encGuess (guessLen k) (blockLen C k)) s

/-- Round `s` of block `k`: the wrapper simulates `gconf`. -/
def WInv (g : Step) (C : ℕ) (w : GraphAgentInstance) (k s : ℕ) (c : Fin w.team → Fin w.n × ℕ) :
    Prop :=
  ∀ i, c i = ((gconf g C w k s i).1,
    wEnc (blockStart C k + s) k (if s = 0 then 0 else (gconf g C w k s i).2))

/-- Helper `blockStart_succ` of the doubling wrapper. -/
theorem blockStart_succ (C k : ℕ) : blockStart C (k + 1) = blockStart C k + blockLen C k := rfl

/-- Helper `wInv_eff` of the doubling wrapper. -/
theorem wInv_eff {g : Step} {C : ℕ} {w : GraphAgentInstance} {k s : ℕ}
    {c : Fin w.team → Fin w.n × ℕ} (h : WInv g C w k s c) (j : Fin w.team) :
    wEff C (c j).2 = (gconf g C w k s j).2 := by
  rw [h j]
  simp only [wEff, wClk_enc, wBlk_enc, wIn_enc]
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp [gconf, runFrom, homeConf]
  · have h1 : ¬ (blockStart C k + s = blockStart C k) := by omega
    have h2 : ¬ (s = 0) := by omega
    simp only [h1, h2, ite_false]

/-- Helper `wInv_next` of the doubling wrapper. -/
theorem wInv_next {g : Step} {ok : ℕ → Bool} {C : ℕ} {w : GraphAgentInstance} {k s : ℕ}
    {c : Fin w.team → Fin w.n × ℕ} (h : WInv g C w k s c) (i : Fin w.team) :
    absNext (wStep g ok C) w c i = ((gconf g C w k (s + 1) i).1,
      wRec ok C (wEnc (blockStart C k + s) k (if s = 0 then 0 else (gconf g C w k s i).2))
        (gconf g C w k (s + 1) i).2) := by
  rw [wStep_next g ok C w c (gconf g C w k s) (fun j => by rw [h j]; simp)
    (fun j => by rw [h j]) (wInv_eff h) i, h i]
  rfl

/-- Helper `wInv_mid` of the doubling wrapper. -/
theorem wInv_mid {g : Step} {ok : ℕ → Bool} {C : ℕ} {w : GraphAgentInstance} {k s : ℕ}
    {c : Fin w.team → Fin w.n × ℕ} (h : WInv g C w k s c) (hs : s + 1 < blockLen C k) :
    WInv g C w k (s + 1) (fun i => absNext (wStep g ok C) w c i) := by
  intro i
  show absNext (wStep g ok C) w c i = _
  rw [wInv_next h i]
  have h1 : ¬ (blockStart C k + s + 1 = blockStart C (k + 1)) := by
    rw [blockStart_succ]; omega
  simp only [wRec, wClk_enc, wBlk_enc, h1, ite_false, Nat.add_one_ne_zero]
  rfl

/-- Helper `wInv_end` of the doubling wrapper. -/
theorem wInv_end {g : Step} {ok : ℕ → Bool} {C : ℕ} {w : GraphAgentInstance} {k s : ℕ}
    {c : Fin w.team → Fin w.n × ℕ} (h : WInv g C w k s c) (hs : s + 1 = blockLen C k)
    (i : Fin w.team) :
    absNext (wStep g ok C) w c i = ((gconf g C w k (s + 1) i).1,
      if ok (gconf g C w k (s + 1) i).2 then Nat.pair 1 (gconf g C w k (s + 1) i).2
      else wEnc (blockStart C (k + 1)) (k + 1) 0) := by
  rw [wInv_next h i]
  have h1 : blockStart C k + s + 1 = blockStart C (k + 1) := by rw [blockStart_succ]; omega
  simp only [wRec, wClk_enc, wBlk_enc, h1, ite_true]

/-- Helper `wInv_iter` of the doubling wrapper. -/
theorem wInv_iter (g : Step) (ok : ℕ → Bool) (C : ℕ) (w : GraphAgentInstance)
    (c0 : Fin w.team → Fin w.n × ℕ) (k : ℕ)
    (h0 : WInv g C w k 0 (runFrom (wStep g ok C) w c0 (blockStart C k))) :
    ∀ s, s < blockLen C k → WInv g C w k s (runFrom (wStep g ok C) w c0 (blockStart C k + s))
  | 0, _ => h0
  | s + 1, hs => wInv_mid (wInv_iter g ok C w c0 k h0 s (by omega)) hs

/-- Helper `wInv_end_run` of the doubling wrapper. -/
theorem wInv_end_run (g : Step) (ok : ℕ → Bool) (C : ℕ) (w : GraphAgentInstance)
    (c0 : Fin w.team → Fin w.n × ℕ) (k : ℕ)
    (h0 : WInv g C w k 0 (runFrom (wStep g ok C) w c0 (blockStart C k))) (i : Fin w.team) :
    runFrom (wStep g ok C) w c0 (blockStart C (k + 1)) i =
      ((gconf g C w k (blockLen C k) i).1,
        if ok (gconf g C w k (blockLen C k) i).2 then Nat.pair 1 (gconf g C w k (blockLen C k) i).2
        else wEnc (blockStart C (k + 1)) (k + 1) 0) := by
  obtain ⟨b, hb⟩ : ∃ b, blockLen C k = b + 1 := ⟨blockLen C k - 1, by have := blockLen_pos C k; omega⟩
  have hI := wInv_iter g ok C w c0 k h0 b (by omega)
  have hrun : runFrom (wStep g ok C) w c0 (blockStart C (k + 1)) =
      runFrom (wStep g ok C) w c0 (blockStart C k + b + 1) := by
    rw [blockStart_succ, hb]; rfl
  rw [hrun, hb]
  exact wInv_end (ok := ok) hI hb.symm i

/-- Helper `wInv_start` of the doubling wrapper. -/
theorem wInv_start (g : Step) (ok : ℕ → Bool) (C : ℕ) (w : GraphAgentInstance)
    (hhome : ∀ k i, (gconf g C w k (blockLen C k) i).1 = w.start i) :
    ∀ k, (∀ k' < k, ∀ i, ok (gconf g C w k' (blockLen C k') i).2 = false) →
      WInv g C w k 0 (runFrom (wStep g ok C) w (homeConf w fun _ => 0) (blockStart C k))
  | 0, _ => fun i => by
    show (w.start i, 0) = (w.start i, wEnc 0 0 0)
    rw [wEnc_zero]
  | k + 1, hf => by
    have h0 := wInv_start g ok C w hhome k (fun k' hk' => hf k' (by omega))
    intro i
    rw [wInv_end_run g ok C w _ k h0 i, hf k (by omega) i, hhome k i]
    rfl

/-! ## Arithmetic of the schedule -/

/-- Helper `block_decomp` of the doubling wrapper. -/
theorem block_decomp (C : ℕ) : ∀ K t, t < blockStart C (K + 1) →
    ∃ k ≤ K, ∃ s < blockLen C k, t = blockStart C k + s
  | 0, t, ht => ⟨0, le_rfl, t, by simpa [blockStart] using ht, by simp [blockStart]⟩
  | K + 1, t, ht => by
    by_cases h : t < blockStart C (K + 1)
    · obtain ⟨k, hk, s, hs, rfl⟩ := block_decomp C K t h
      exact ⟨k, by omega, s, hs, rfl⟩
    · refine ⟨K + 1, le_rfl, t - blockStart C (K + 1), ?_, by omega⟩
      rw [blockStart_succ C (K + 1)] at ht
      omega

/-- Helper `blockStart_mono` of the doubling wrapper. -/
theorem blockStart_mono (C : ℕ) {k k' : ℕ} (h : k ≤ k') : blockStart C k ≤ blockStart C k' :=
  (monotone_nat_of_le_succ fun k => by rw [blockStart_succ]; omega) h

/-- Helper `blockLen_le` of the doubling wrapper. -/
theorem blockLen_le (C k : ℕ) : blockLen C k ≤ blockStart C (k + 1) := by
  rw [blockStart_succ]; omega

/-- Helper `two_pow_le_blockStart` of the doubling wrapper. -/
theorem two_pow_le_blockStart {C : ℕ} (hC : 1 ≤ C) (k : ℕ) : 2 ^ k ≤ blockStart C (k + 1) := by
  rw [blockStart_succ]
  unfold blockLen
  have : 2 ^ k ≤ C * 2 ^ k := Nat.le_mul_of_pos_left _ hC
  omega

/-- Helper `size_pair_le'` of the doubling wrapper. -/
theorem size_pair_le' (a b : ℕ) : Nat.size (Nat.pair a b) ≤ 2 * (Nat.size a + Nat.size b) := by
  rw [Nat.size_le]
  have ha : a < 2 ^ (Nat.size a + Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : b < 2 ^ (Nat.size a + Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm : max a b + 1 ≤ 2 ^ (Nat.size a + Nat.size b) := by have := max_lt ha hb; omega
  calc Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
    _ ≤ (2 ^ (Nat.size a + Nat.size b)) ^ 2 := Nat.pow_le_pow_left hm 2
    _ = 2 ^ (2 * (Nat.size a + Nat.size b)) := by rw [← pow_mul, mul_comm]

/-- Helper `size_wEnc` of the doubling wrapper. -/
theorem size_wEnc (t k x : ℕ) :
    Nat.size (wEnc t k x) ≤ 4 * Nat.size t + 8 * Nat.size k + 8 * Nat.size x := by
  unfold wEnc
  have h1 := size_pair_le' 0 (Nat.pair t (Nat.pair k x))
  have h2 := size_pair_le' t (Nat.pair k x)
  have h3 := size_pair_le' k x
  simp only [Nat.size_zero] at h1
  omega

/-- Helper `size_done` of the doubling wrapper. -/
theorem size_done (y : ℕ) : Nat.size (Nat.pair 1 y) ≤ 2 + 2 * Nat.size y := by
  have := size_pair_le' 1 y
  simp only [Nat.size_one] at this
  omega

/-- Helper `size_le_cube` of the doubling wrapper. -/
theorem size_le_cube {x A n : ℕ} (hn : 1 ≤ n) (hx : x ≤ A * (n * n * n)) :
    Nat.size x ≤ Nat.size A + 3 * (Nat.log2 n + 1) := by
  rw [Nat.size_le]
  have hA : A < 2 ^ Nat.size A := Nat.lt_size_self A
  have hn' : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h3 : n * n * n ≤ 2 ^ (3 * (Nat.log2 n + 1)) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hn'.le hn'.le) hn'.le
    calc n * n * n ≤ _ := this
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hpos : 0 < n * n * n := by positivity
  calc x ≤ A * (n * n * n) := hx
    _ < 2 ^ Nat.size A * (n * n * n) := Nat.mul_lt_mul_of_pos_right hA hpos
    _ ≤ 2 ^ Nat.size A * 2 ^ (3 * (Nat.log2 n + 1)) := Nat.mul_le_mul_left _ h3
    _ = _ := (pow_add _ _ _).symm

/-! ## Facts of the graph -/

/-- Helper `maxDeg_le_n` of the doubling wrapper. -/
theorem maxDeg_le_n (w : GraphAgentInstance) : maxDeg w ≤ w.n :=
  Finset.sup_le fun v _ => degree_le_n w v

/-- Helper `maxDeg_le_D` of the doubling wrapper. -/
theorem maxDeg_le_D (w : GraphAgentInstance) : maxDeg w ≤ w.D :=
  Finset.sup_le fun v _ => w.G.degree_le v

/-- Helper `fits_of_le` of the doubling wrapper. -/
theorem fits_of_le {w : GraphAgentInstance} (hw : Admitted w) {k : ℕ} (hk : w.n ≤ 2 ^ k) :
    Fits w (guessLen k) := by
  intro i
  have hl : w.labels i < w.team + w.labelBound := hw.1.2.2.1 i
  have hb : w.labelBound ≤ w.team ^ 2 := hw.1.2.2.2.2.2.2.2.2.2.2.2
  rw [hw.2] at hl hb
  have hsq : w.n * w.n ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hk hk
  have ha : 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.le_mul_self _
  have he : 2 ^ guessLen k = 4 * (2 ^ k * 2 ^ k) := by
    unfold guessLen; rw [show 2 * k + 2 = k + k + 2 by ring, pow_add, pow_add]; ring
  rw [he, pow_two] at *
  omega

/-! ## The wrapper meets `LeaderPhaseExists` -/

/-- **The doubling wrapper**: running the election of `GuessSpec` in the blocks of the schedule
(block `k`: guess `guessLen k`, budget `blockLen C k`, from round `blockStart C k`) until the first
block that reports success gives a terminating leader election without `λ`. -/
theorem leaderPhase_of_guess (hB : BlockBound) (hG : GuessSpec) : LeaderPhaseExists := by
  classical
  obtain ⟨g, ok, ginfo, Cg, hg⟩ := hG
  obtain ⟨C', hC'⟩ := hB (Cg + 1)
  refine ⟨wStep g ok (Cg + 1), wDone, wInfo ginfo,
    24 * (Cg + 1) * Nat.size (3 * C') + 4 * (24 * (Cg + 1)) + C', fun w hw => ?_⟩
  set C1 := Cg + 1 with hC1
  set A := 24 * (Cg + 1) with hA
  set sA := Nat.size (3 * C') with hsA
  have hn : 1 ≤ w.n := hw.2 ▸ w.hteam
  have i0 : Fin w.team := ⟨0, w.hteam⟩
  obtain ⟨kB, hkB2, hkBlen, hkBend, hkBlog⟩ := hC' w.n (maxDeg w) hn (maxDeg_le_n w)
  -- the guess of block `kB` meets the cap of the ok clause: `2 kB + 2 ≤ 6 log₂ n + 18`
  have hcap : guessLen kB ≤ 6 * Nat.log2 (instanceSize w) + 18 := by
    show guessLen kB ≤ 6 * Nat.log2 w.n + 18
    unfold guessLen; omega
  have hspec := fun k => hg w hw (guessLen k) (blockLen C1 k) (by unfold guessLen; omega)
    (by unfold blockLen; omega)
  have hsucc : ∃ k, ∃ i, ok (gconf g C1 w k (blockLen C1 k) i).2 = true := by
    refine ⟨kB, i0, (hspec kB).2.2.2.1 (fits_of_le hw hkB2) hcap ?_ i0⟩
    refine le_trans ?_ hkBlen
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  set K := Nat.find hsucc with hK
  have hKs : ∃ i, ok (gconf g C1 w K (blockLen C1 K) i).2 = true := Nat.find_spec hsucc
  have hKle : K ≤ kB := Nat.find_min' hsucc ⟨i0, (hspec kB).2.2.2.1 (fits_of_le hw hkB2) hcap
    (le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)) hkBlen) i0⟩
  have hfail : ∀ k' < K, ∀ i, ok (gconf g C1 w k' (blockLen C1 k') i).2 = false := by
    intro k' hk' i
    have := Nat.find_min hsucc hk'
    simp only [not_exists, Bool.not_eq_true] at this
    exact this i
  have hhome : ∀ k i, (gconf g C1 w k (blockLen C1 k) i).1 = w.start i := fun k => (hspec k).1
  have hall : ∀ i, ok (gconf g C1 w K (blockLen C1 K) i).2 = true := by
    intro i
    obtain ⟨j, hj⟩ := hKs
    exact ((hspec K).2.1 i j).trans hj
  have hmid : ∀ k ≤ K, ∀ s < blockLen C1 k, WInv g C1 w k s
      (runFrom (wStep g ok C1) w (homeConf w fun _ => 0) (blockStart C1 k + s)) :=
    fun k hk s hs => wInv_iter g ok C1 w _ k
      (wInv_start g ok C1 w hhome k fun k' hk' => hfail k' (by omega)) s hs
  have hT : ∀ i, runFrom (wStep g ok C1) w (homeConf w fun _ => 0) (blockStart C1 (K + 1)) i =
      (w.start i, Nat.pair 1 (gconf g C1 w K (blockLen C1 K) i).2) := by
    intro i
    rw [wInv_end_run g ok C1 w _ K (wInv_start g ok C1 w hhome K hfail) i, hall i, hhome K i]
    rfl
  -- the time bound
  have hTle : blockStart C1 (K + 1) ≤ C' * (w.n * (Nat.log2 w.n) + maxDeg w * (Nat.log2 w.n) ^ 2) + C' :=
    le_trans (blockStart_mono C1 (by omega)) hkBend
  have hln : (Nat.log2 w.n) ≤ w.n := le_trans Nat.lt_two_pow_self.le (Nat.log2_self_le (by omega))
  have hcube : blockStart C1 (K + 1) ≤ 3 * C' * (w.n * w.n * w.n) := by
    have e1 : w.n * (Nat.log2 w.n) ≤ w.n * w.n * w.n :=
      le_trans (Nat.mul_le_mul_left w.n hln) (Nat.le_mul_of_pos_right _ hn)
    have e2 : maxDeg w * (Nat.log2 w.n) ^ 2 ≤ w.n * w.n * w.n := by
      rw [pow_two, mul_assoc]
      exact Nat.mul_le_mul (maxDeg_le_n w) (Nat.mul_le_mul hln hln)
    have e3 : 1 ≤ w.n * w.n * w.n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have f1 := Nat.mul_le_mul_left C' (Nat.add_le_add e1 e2)
    have f2 := Nat.mul_le_mul_left C' e3
    have f3 : C' * (w.n * w.n * w.n + w.n * w.n * w.n) + C' * (w.n * w.n * w.n) =
        3 * C' * (w.n * w.n * w.n) := by ring
    omega
  have hSle : (Nat.size (blockStart C1 (K + 1))) ≤ sA + 3 * ((Nat.log2 w.n) + 1) := size_le_cube hn hcube
  have hKS : K < (Nat.size (blockStart C1 (K + 1))) := Nat.lt_size.2 (two_pow_le_blockStart (by omega) K)
  have hinner : ∀ k ≤ K, ∀ s ≤ blockLen C1 k, ∀ i,
      Nat.size (gconf g C1 w k s i).2 ≤ Cg * ((Nat.log2 w.n) + 3 * (Nat.size (blockStart C1 (K + 1))) + 2) + Cg := by
    intro k hk s hs i
    have h := (hspec k).2.2.2.2 s hs i
    have hb : Nat.size (blockLen C1 k) ≤ (Nat.size (blockStart C1 (K + 1))) :=
      Nat.size_le_size (le_trans (blockLen_le C1 k) (blockStart_mono C1 (by omega)))
    have : Nat.log2 w.n + guessLen k + Nat.size (blockLen C1 k) ≤ (Nat.log2 w.n) + 3 * (Nat.size (blockStart C1 (K + 1))) + 2 := by
      unfold guessLen; omega
    exact le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left Cg this) Cg)
  have hfin : A * ((Nat.size (blockStart C1 (K + 1))) + (Nat.log2 w.n) + 1) ≤
      (A * sA + 4 * A + C') * Nat.log2 w.n + (A * sA + 4 * A + C') := by
    have h1 : A * ((Nat.size (blockStart C1 (K + 1))) + (Nat.log2 w.n) + 1) ≤ A * (sA + 4 * (Nat.log2 w.n) + 4) := Nat.mul_le_mul_left A (by omega)
    have h2 : A * (sA + 4 * (Nat.log2 w.n) + 4) = A * sA + 4 * (A * (Nat.log2 w.n)) + 4 * A := by ring
    have h3 : (A * sA + 4 * A + C') * (Nat.log2 w.n) = A * sA * (Nat.log2 w.n) + 4 * (A * (Nat.log2 w.n)) + C' * (Nat.log2 w.n) := by ring
    omega
  have e1 : A * ((Nat.size (blockStart C1 (K + 1))) + (Nat.log2 w.n) + 1) = 24 * (Cg * (Nat.size (blockStart C1 (K + 1)))) + 24 * (Nat.size (blockStart C1 (K + 1))) +
      24 * (Cg * (Nat.log2 w.n)) + 24 * (Nat.log2 w.n) + 24 * Cg + 24 := by rw [hA]; ring
  have e2 : Cg * ((Nat.log2 w.n) + 3 * (Nat.size (blockStart C1 (K + 1))) + 2) = Cg * (Nat.log2 w.n) + 3 * (Cg * (Nat.size (blockStart C1 (K + 1)))) + 2 * Cg := by ring
  refine ⟨blockStart C1 (K + 1), ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- time
    have hD := maxDeg_le_D w
    have g1 : C' * (w.n * (Nat.log2 w.n) + maxDeg w * (Nat.log2 w.n) ^ 2) + C' ≤ C' * (w.n * (Nat.log2 w.n) + w.D * (Nat.log2 w.n) ^ 2) + C' :=
      Nat.add_le_add_right (Nat.mul_le_mul_left C' (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hD) _)) _
    have g2 : C' * (w.n * (Nat.log2 w.n) + w.D * (Nat.log2 w.n) ^ 2) + C' ≤
        (A * sA + 4 * A + C') * (w.n * (Nat.log2 w.n) + w.D * (Nat.log2 w.n) ^ 2) + (A * sA + 4 * A + C') :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
    exact le_trans hTle (le_trans g1 g2)
  · intro t ht i
    obtain ⟨k, hk, s, hs, rfl⟩ := block_decomp C1 K t ht
    rw [hmid k hk s hs i]
    simp [wDone]
  · intro i
    rw [hT i]
    simp [wDone]
  · intro i
    rw [hT i]
  · simp only [hT, wInfo, Nat.unpair_pair]
    exact (hspec K).2.2.1 ⟨i0, hall i0⟩
  · intro t ht i
    rcases lt_or_eq_of_le ht with ht | rfl
    · obtain ⟨k, hk, s, hs, rfl⟩ := block_decomp C1 K t ht
      rw [hmid k hk s hs i]
      have h1 := size_wEnc (blockStart C1 k + s) k
        (if s = 0 then 0 else (gconf g C1 w k s i).2)
      have h2 : Nat.size (blockStart C1 k + s) ≤ (Nat.size (blockStart C1 (K + 1))) := Nat.size_le_size ht.le
      have h3 : Nat.size k ≤ (Nat.size (blockStart C1 (K + 1))) := le_trans (Nat.size_le.2 Nat.lt_two_pow_self) (by omega)
      have h4 : Nat.size (if s = 0 then 0 else (gconf g C1 w k s i).2) ≤
          Cg * ((Nat.log2 w.n) + 3 * (Nat.size (blockStart C1 (K + 1))) + 2) + Cg := by
        split_ifs
        · simp
        · exact hinner k hk s hs.le i
      show Nat.size (wEnc (blockStart C1 k + s) k _) ≤ _
      omega
    · rw [hT i]
      have h1 := size_done (gconf g C1 w K (blockLen C1 K) i).2
      have h4 := hinner K le_rfl (blockLen C1 K) le_rfl i
      show Nat.size (Nat.pair 1 _) ≤ _
      omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
