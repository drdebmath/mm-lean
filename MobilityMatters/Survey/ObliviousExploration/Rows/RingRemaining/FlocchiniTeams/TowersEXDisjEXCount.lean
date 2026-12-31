module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersGeometry

@[expose] public section

/-!
# An Exploration configuration for even k keeps its inner towers

Hub task 2929 (subtask of 2899).  [Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3-3.4
pp.15-18 (Tower-Creation p.15, Exploration pp.17-18).

Proof.  Let `E` be the no-towers-final origin and `other` the completed selection
(`tcRest n E other = []`).  Every target `q.2` of a move of `other` is a tower of `g`: it holds a
robot of `E` (`tg_adj`), it is no source of a Tower-Creation move (`tc_target_ne_source`), so
`applyMoves E other` adds a robot there (`txc_am_gain`); it lies at offset `t` with
`1 ≤ t ≤ size - 2` in a block of size `≥ 9` (`tg_shape`), while the walkers of the even branch start
at the border robots of the blocks (offsets `0` and `size - 1`, `txc_walkers`), so the walker moves
remove nothing there (`txc_am_ge`).  The targets are distinct (`tg_target_src`), so there are at
least `other.length` towers.  Since `tcRest = []`, every Tower-Creation source is a source of
`other` (`txc_mem` lists the pairs of each block), and sources in distinct blocks or at distinct
offsets are distinct nodes (`txc_off_eq`, from `tt_off_lt`).  By `final_blocks` there are one or two
blocks.  One block has all `k` robots, even size, two sources.  Two blocks give one source each; when
`k % 4 = 0` they are disjoint runs of robot indices, so their sizes add to at most `k`, each is
`k / 2` (even), and each gives two sources: four towers.

| Source | Lean | Status | `#print axioms` |
|---|---|---|---|
| Flocchini2013Ring §3.3–3.4 | `tde_ex_count` | PROVED | propext, Classical.choice, Quot.sound |
| the Tower-Creation pairs of a block are players | `txc_mem` | PROVED | propext, Classical.choice, Quot.sound |
| the walkers start at border robots (even branch) | `txc_walkers` | PROVED | propext, Classical.choice, Quot.sound |
| robot indices in blocks are determined by block and offset | `txc_off_eq` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams


/-- If no move of `mv` leaves node `x` (every source `q.1 ≠ x`), then `applyMoves g mv x` is at least `g x`: nothing is removed at `x`. Used in `tde_ex_count` with the walker moves, whose sources are border robots and so differ from the target node. -/
theorem txc_am_ge (g : ℕ → ℕ) (mv : List (ℕ × ℕ)) (x : ℕ) (h : ∀ q ∈ mv, q.1 ≠ x) :
    g x ≤ applyMoves g mv x := by
  unfold applyMoves
  have : (mv.filter fun q => q.1 == x) = [] :=
    List.filter_eq_nil_iff.mpr (fun q hq => by simpa using h q hq)
  rw [this]; simp

/-- If some move `q ∈ mv` ends at `x` (`q.2 = x`) and no move leaves `x`, then `applyMoves g mv x` is at least `g x + 1`: a robot arrives and none leaves. Used in `tde_ex_count` to show that each target of `other` is a tower. -/
theorem txc_am_gain (g : ℕ → ℕ) (mv : List (ℕ × ℕ)) (x : ℕ) (q : ℕ × ℕ) (hq : q ∈ mv)
    (hqx : q.2 = x) (h : ∀ q ∈ mv, q.1 ≠ x) : g x + 1 ≤ applyMoves g mv x := by
  unfold applyMoves
  have : (mv.filter fun q => q.1 == x) = [] :=
    List.filter_eq_nil_iff.mpr (fun q hq => by simpa using h q hq)
  rw [this]
  have : 0 < (mv.filter fun q => q.2 == x).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hq, by simpa using hqx⟩)
  simp; omega

/-- When `0 < kk n g`, equal projections `pj n g x = pj n g y` force `x % kk n g = y % kk n g`: reduce both indices mod `kk n g` (`exc_pj_congr`) and apply injectivity of `pj` on `[0, kk n g)` (`fb_pj_inj`). Used with `txc_off_eq` in `tde_ex_count`. -/
theorem txc_pj_mod (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (x y : ℕ) (h : pj n g x = pj n g y) :
    x % kk n g = y % kk n g := by
  have hx := exc_pj_congr n g (x % kk n g) x (Nat.mod_mod _ _)
  have hy := exc_pj_congr n g (y % kk n g) y (Nat.mod_mod _ _)
  exact fb_pj_inj n g hK _ _ (Nat.mod_lt _ hK) (Nat.mod_lt _ hK) (by rw [hx, hy, h])

/-- Robot indices in blocks are determined by block and offset: for first robots `f, f'` in `firsts n g` (with `2 ≤ kk n g` and a non-linked `m0`) and offsets `a < bsize f`, `b < bsize f'`, equality `(f + a) % kk = (f' + b) % kk` gives `f = f'` and `a = b`. The offsets agree by `tt_off_lt` applied in both directions, then the firsts agree after cancelling `a`. Used in `tde_ex_count` (`hdist`, `hsz`, walker case). -/
theorem txc_off_eq (n : ℕ) (g : ℕ → ℕ) (hK : 2 ≤ kk n g) (m0 : ℕ) (hm0 : link n g m0 = false)
    (f f' a b : ℕ) (hf : f ∈ firsts n g) (hf' : f' ∈ firsts n g) (ha : a < bsize n g f)
    (hb : b < bsize n g f') (h : (f + a) % kk n g = (f' + b) % kk n g) : f = f' ∧ a = b := by
  obtain ⟨hfK, hfl, r, -, hbs, hall, -⟩ := fb_first_data n g hK m0 hm0 f hf
  obtain ⟨hfK', hfl', r', -, hbs', hall', -⟩ := fb_first_data n g hK m0 hm0 f' hf'
  have hab : a = b := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact tt_off_lt n g (by omega) f f' a b hfl (fun t ht => hall' t (by omega)) h hlt
    · exact tt_off_lt n g (by omega) f' f b a hfl' (fun t ht => hall t (by omega)) h.symm hlt
  subst hab
  refine ⟨?_, rfl⟩
  have h2 : f % kk n g = f' % kk n g := Nat.ModEq.add_right_cancel' a h
  rwa [Nat.mod_eq_of_lt hfK, Nat.mod_eq_of_lt hfK'] at h2

/-- Tower-Creation pairs of a block `f ∈ firsts n g`: for odd `bsize`, some pair with source the middle node (offset `bsize / 2`) lies in `tcPlayers n g` (the second component depends on the `lexLe` view comparison); for even `bsize`, the pairs at offsets `(bsize/2 - 1, bsize/2 - 2)` and `(bsize/2, bsize/2 + 1)` both lie in `tcPlayers n g`. Used in `tde_ex_count` (`hsrcOdd`, `hsrcEv`). -/
theorem txc_mem (n : ℕ) (g : ℕ → ℕ) (f : ℕ) (hf : f ∈ firsts n g) :
    (bsize n g f % 2 = 1 →
      ∃ y, ((blockNodes n g f).getD (bsize n g f / 2) 0, y) ∈ tcPlayers n g) ∧
    (bsize n g f % 2 = 0 →
      ((blockNodes n g f).getD (bsize n g f / 2 - 1) 0,
        (blockNodes n g f).getD (bsize n g f / 2 - 2) 0) ∈ tcPlayers n g ∧
      ((blockNodes n g f).getD (bsize n g f / 2) 0,
        (blockNodes n g f).getD (bsize n g f / 2 + 1) 0) ∈ tcPlayers n g) := by
  have hlen : (blockNodes n g f).length = bsize n g f := by simp [blockNodes]
  unfold tcPlayers
  constructor
  · intro hm
    by_cases h : lexLe (viewAt n g ((blockNodes n g f).getD (bsize n g f / 2 + 1) 0))
        (viewAt n g ((blockNodes n g f).getD (bsize n g f / 2 - 1) 0)) = true
    · refine ⟨(blockNodes n g f).getD (bsize n g f / 2 - 1) 0,
        List.mem_flatMap.mpr ⟨f, hf, ?_⟩⟩
      dsimp only
      rw [hlen]
      simp only [hm, ↓reduceIte]
      refine List.mem_append.mpr (Or.inl ?_)
      simp only [h, ↓reduceIte]
      exact List.mem_singleton.mpr rfl
    · have h' := fb_lexLe_total _ _ (Bool.eq_false_iff.mpr h)
      refine ⟨(blockNodes n g f).getD (bsize n g f / 2 + 1) 0,
        List.mem_flatMap.mpr ⟨f, hf, ?_⟩⟩
      dsimp only
      rw [hlen]
      simp only [hm, ↓reduceIte]
      refine List.mem_append.mpr (Or.inr ?_)
      simp only [h', ↓reduceIte]
      exact List.mem_singleton.mpr rfl
  · intro hm
    constructor <;>
    · refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
      dsimp only
      have hm' : ¬ (bsize n g f % 2 = 1) := by omega
      rw [hlen]
      simp only [hm', ↓reduceIte]
      simp

theorem txc_walkers (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) (hev : ¬ kk n g % 2 = 1)
    (w : ℕ × ℕ × Bool) (hw : w ∈ walkers n g done) :
    ∃ f ∈ firsts n g, w.1 = pj n g f ∨ w.1 = pj n g (f + (bsize n g f - 1)) := by
  unfold walkers at hw
  simp only [hev, ↓reduceIte] at hw
  rw [List.mem_flatMap] at hw
  obtain ⟨i, hi, hw⟩ := hw
  rw [List.mem_range] at hi
  have hmem : ∀ j < (firsts n g).length, (firsts n g).getD j 0 ∈ firsts n g := by
    intro j hj
    rw [exc_getD _ _ _ hj]
    exact List.getElem_mem hj
  have hpos : ∀ f, 0 < bsize n g f := fun f => by unfold bsize; omega
  have hlen : ∀ f, (blockNodes n g f).length = bsize n g f := fun f => by simp [blockNodes]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine ⟨_, hmem i hi, Or.inr ?_⟩
    dsimp only
    rw [hlen, exc_block_getD n g _ _ (by have := hpos ((firsts n g).getD i 0); omega)]
  · refine ⟨_, hmem ((i + 1) % (firsts n g).length) (Nat.mod_lt _ (by omega)), Or.inl ?_⟩
    dsimp only
    rw [exc_block_getD n g _ _ (hpos _), Nat.add_zero]

theorem tde_ex_count (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g E : ℕ → ℕ) (other : List (ℕ × ℕ)) (steps : List ℕ)
    (hEsum : ∑ x ∈ Finset.range n, E x = k) (hEX : EXFrom n g E other steps)
    (hev : k % 2 = 0) :
    2 ≤ ((List.range n).filter fun x => decide (2 ≤ g x)).length ∧
      (k % 4 = 0 → (firsts n E).length = 2 → 4 ≤ ((List.range n).filter fun x => decide (2 ≤ g x)).length) := by
  obtain ⟨hE, ⟨hsub, hnd⟩, hrest, -, -, hg⟩ := hEX
  obtain ⟨hKk, hd, hl1, hl2, hbig, -⟩ := final_blocks n k hk hkn hc E hEsum hE
  have hK : 2 ≤ kk n E := by omega
  have hK0 : 0 < kk n E := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n E hK (by omega) hd
  have hb9 : ∀ f ∈ firsts n E, 9 ≤ bsize n E f := fun f hf => by have := hbig f hf; omega
  have hpos : ∀ f, 0 < bsize n E f := fun f => by unfold bsize; omega
  have hpl : ∀ p ∈ other, p ∈ tcPlayers n E := fun p hp => hsub.subset hp
  -- every Tower-Creation source is moved by `other`
  have hsrc : ∀ p ∈ tcPlayers n E, p.1 ∈ other.map Prod.fst := by
    intro p hp
    have := List.filter_eq_nil_iff.mp hrest _ hp
    simpa using this
  -- every target of `other` is a tower of `g`
  have hT : ∀ q ∈ other, q.2 < n ∧ 2 ≤ g q.2 := by
    intro q hq
    obtain ⟨-, hq2n, -, hq0⟩ := tg_adj n k hk hkn hc E hEsum hE q (hpl q hq)
    obtain ⟨f', s, t, hfK', hfl', -, -, hq2, -, ht, h9, hoff⟩ :=
      tg_shape n k hk hkn hc E hEsum hE q (hpl q hq)
    have hf' : f' ∈ firsts n E := exc_mem_firsts n E m0 hm0 f' hfK' hfl'
    have ht1 : 1 ≤ t ∧ t + 2 ≤ bsize n E f' := by omega
    refine ⟨hq2n, ?_⟩
    rw [hg q.2 hq2n]
    refine le_trans ?_ (txc_am_ge _ _ _ ?_)
    · have := txc_am_gain E other q.2 q hq rfl (fun p hp =>
        (tc_target_ne_source n k hk hkn hc E hEsum hE p q (hpl p hp) (hpl q hq)).symm)
      omega
    · intro p hp he
      unfold walkerMoves at hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      dsimp only at he
      obtain ⟨f, hf, h | h⟩ := txc_walkers n E other (by omega) a.1 (List.of_mem_zip ha).1
      · rw [h, hq2] at he
        have := txc_off_eq n E hK m0 hm0 f f' 0 t hf hf' (hpos f) (by omega)
          (by simpa using txc_pj_mod n E hK0 _ _ he)
        omega
      · rw [h, hq2] at he
        obtain ⟨rfl, h2⟩ := txc_off_eq n E hK m0 hm0 f f' _ t hf hf'
          (by have := hpos f; omega) (by omega) (txc_pj_mod n E hK0 _ _ he)
        omega
  -- counting
  have hndT : (other.map Prod.snd).Nodup := by
    refine List.Nodup.map_on ?_ (List.Nodup.of_map Prod.fst hnd)
    intro a ha b hb hab
    exact Prod.ext (tg_target_src n k hk hkn hc E hEsum hE a b (hpl a ha) (hpl b hb) hab) hab
  have hcount : other.length ≤ ((List.range n).filter fun x => decide (2 ≤ g x)).length := by
    have := (hndT.subperm (l₂ := (List.range n).filter fun x => decide (2 ≤ g x)) (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact hT q hq)).length_le
    simpa using this
  have hS : ∀ S : List ℕ, S.Nodup → (∀ x ∈ S, x ∈ other.map Prod.fst) →
      S.length ≤ other.length := by
    intro S hS h
    have := (hS.subperm h).length_le
    simpa using this
  have hdist : ∀ f ∈ firsts n E, ∀ f' ∈ firsts n E, ∀ a b, a < bsize n E f →
      b < bsize n E f' → (f ≠ f' ∨ a ≠ b) → pj n E (f + a) ≠ pj n E (f' + b) := by
    intro f hf f' hf' a b ha hb hne he
    obtain ⟨h1, h2⟩ := txc_off_eq n E hK m0 hm0 f f' a b hf hf' ha hb (txc_pj_mod n E hK0 _ _ he)
    rcases hne with h | h
    · exact h h1
    · exact h h2
  have hsrcOdd : ∀ f ∈ firsts n E, bsize n E f % 2 = 1 →
      pj n E (f + bsize n E f / 2) ∈ other.map Prod.fst := by
    intro f hf hm
    obtain ⟨y, hy⟩ := (txc_mem n E f hf).1 hm
    have := hsrc _ hy
    dsimp only at this
    rwa [exc_block_getD n E f _ (by have := hb9 f hf; omega)] at this
  have hsrcEv : ∀ f ∈ firsts n E, bsize n E f % 2 = 0 →
      pj n E (f + (bsize n E f / 2 - 1)) ∈ other.map Prod.fst ∧
        pj n E (f + bsize n E f / 2) ∈ other.map Prod.fst := by
    intro f hf hm
    have h9 := hb9 f hf
    obtain ⟨h1, h2⟩ := (txc_mem n E f hf).2 hm
    have a1 := hsrc _ h1
    have a2 := hsrc _ h2
    dsimp only at a1 a2
    rw [exc_block_getD n E f _ (by omega)] at a1
    rw [exc_block_getD n E f _ (by omega)] at a2
    exact ⟨a1, a2⟩
  have hpw : (firsts n E).Nodup := by
    unfold firsts robots; exact List.nodup_range.filter _
  rcases (show (firsts n E).length = 1 ∨ (firsts n E).length = 2 by omega) with h1 | h2
  · obtain ⟨f, hl⟩ : ∃ f, firsts n E = [f] := by
      match h : firsts n E, h1 with
      | [f], _ => exact ⟨f, rfl⟩
    have hf : f ∈ firsts n E := by rw [hl]; simp
    obtain ⟨hfK, -, r, hr, hbs, -, hfalse⟩ := fb_first_data n E hK m0 hm0 f hf
    have hnx : (f + r + 1) % kk n E = f := by
      have := exc_next_first n E (f + r) hK0 hfalse; rw [hl] at this; simpa using this
    have hm1 := exc_mod2 (f + r + 1) (kk n E) (by omega)
    have hbk : bsize n E f = k := by omega
    obtain ⟨a1, a2⟩ := hsrcEv f hf (by omega)
    have hL := hS [pj n E (f + (bsize n E f / 2 - 1)), pj n E (f + bsize n E f / 2)]
      (by simpa using hdist f hf f hf _ _ (by omega) (by omega) (Or.inr (by omega)))
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    simp only [List.length_cons, List.length_nil] at hL
    exact ⟨by omega, fun _ h => by omega⟩
  · obtain ⟨f1, f2, hl⟩ : ∃ f1 f2, firsts n E = [f1, f2] := by
      match h : firsts n E, h2 with
      | [f1, f2], _ => exact ⟨f1, f2, rfl⟩
    have hf1 : f1 ∈ firsts n E := by rw [hl]; simp
    have hf2 : f2 ∈ firsts n E := by rw [hl]; simp
    have h12 : f1 ≠ f2 := by have := hpw; rw [hl] at this; simpa using this
    have hone : ∀ f ∈ firsts n E, ∃ a, a < bsize n E f ∧ pj n E (f + a) ∈ other.map Prod.fst := by
      intro f hf
      have h9 := hb9 f hf
      rcases Nat.mod_two_eq_zero_or_one (bsize n E f) with hm | hm
      · exact ⟨_, by omega, (hsrcEv f hf hm).2⟩
      · exact ⟨_, by omega, hsrcOdd f hf hm⟩
    obtain ⟨a1, ha1, s1⟩ := hone f1 hf1
    obtain ⟨a2, ha2, s2⟩ := hone f2 hf2
    have hL2 := hS [pj n E (f1 + a1), pj n E (f2 + a2)]
      (by simpa using hdist f1 hf1 f2 hf2 a1 a2 ha1 ha2 (Or.inl h12))
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    simp only [List.length_cons, List.length_nil] at hL2
    refine ⟨by omega, fun h4 _ => ?_⟩
    -- the two blocks hold `k / 2` robots each
    have hsz : bsize n E f1 + bsize n E f2 ≤ k := by
      have hnd2 : ((List.range (bsize n E f1)).map (fun a => (f1 + a) % kk n E) ++
          (List.range (bsize n E f2)).map (fun b => (f2 + b) % kk n E)).Nodup := by
        refine List.Nodup.append ?_ ?_ ?_
        · exact List.Nodup.map_on (fun a ha b hb h => (txc_off_eq n E hK m0 hm0 f1 f1 a b hf1 hf1
            (List.mem_range.mp ha) (List.mem_range.mp hb) h).2) List.nodup_range
        · exact List.Nodup.map_on (fun a ha b hb h => (txc_off_eq n E hK m0 hm0 f2 f2 a b hf2 hf2
            (List.mem_range.mp ha) (List.mem_range.mp hb) h).2) List.nodup_range
        · intro x hx1 hx2
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨b, hb, hab⟩ := List.mem_map.mp hx2
          exact h12 (txc_off_eq n E hK m0 hm0 f1 f2 a b hf1 hf2 (List.mem_range.mp ha)
            (List.mem_range.mp hb) hab.symm).1
      have := (hnd2.subperm (l₂ := List.range (kk n E)) (by
        intro x hx
        rw [List.mem_append] at hx
        rw [List.mem_range]
        rcases hx with hx | hx <;> obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx <;>
          exact Nat.mod_lt _ hK0)).length_le
      simp only [List.length_append, List.length_map, List.length_range] at this
      omega
    have hb1 := hbig f1 hf1
    have hb2 := hbig f2 hf2
    have q9a := hb9 f1 hf1
    have q9b := hb9 f2 hf2
    have e1 : bsize n E f1 % 2 = 0 := by omega
    have e2 : bsize n E f2 % 2 = 0 := by omega
    obtain ⟨c1, d1⟩ := hsrcEv f1 hf1 e1
    obtain ⟨c2, d2⟩ := hsrcEv f2 hf2 e2
    have x12 := hdist f1 hf1 f1 hf1 (bsize n E f1 / 2 - 1) (bsize n E f1 / 2) (by omega)
      (by omega) (Or.inr (by omega))
    have x13 := hdist f1 hf1 f2 hf2 (bsize n E f1 / 2 - 1) (bsize n E f2 / 2 - 1) (by omega)
      (by omega) (Or.inl h12)
    have x14 := hdist f1 hf1 f2 hf2 (bsize n E f1 / 2 - 1) (bsize n E f2 / 2) (by omega)
      (by omega) (Or.inl h12)
    have x23 := hdist f1 hf1 f2 hf2 (bsize n E f1 / 2) (bsize n E f2 / 2 - 1) (by omega)
      (by omega) (Or.inl h12)
    have x24 := hdist f1 hf1 f2 hf2 (bsize n E f1 / 2) (bsize n E f2 / 2) (by omega)
      (by omega) (Or.inl h12)
    have x34 := hdist f2 hf2 f2 hf2 (bsize n E f2 / 2 - 1) (bsize n E f2 / 2) (by omega)
      (by omega) (Or.inr (by omega))
    have hL4 := hS [pj n E (f1 + (bsize n E f1 / 2 - 1)), pj n E (f1 + bsize n E f1 / 2),
        pj n E (f2 + (bsize n E f2 / 2 - 1)), pj n E (f2 + bsize n E f2 / 2)]
      (by simp [List.nodup_cons, x12, x13, x14, x23, x24, x34])
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    simp only [List.length_cons, List.length_nil] at hL4
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
