module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersTargets

@[expose] public section

/-!
# A one-block Exploration configuration for even k has a tower followed by k/2-2 occupied nodes

Hub task 2930 (subtask of 2899).  [Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3-3.4
pp.15-18 (Tower-Creation, Exploration).

Proof.  By `final_blocks` the no-towers-final `E` has `k` robots and interdistance `1`; with one
block `f` that block holds all `k` robots (the next first after its last robot is `f` again), on
the consecutive nodes `P + t`, `t < k` (`exc_run_pos`, `P` the node of robot `f`).  Its size `k` is
even, so its Tower-Creation pairs are `(P + (k/2-1), P + (k/2-2))` and `(P + k/2, P + (k/2+1))`
(`tt_shape`).  Since `tcRest = []`, the selection `other` moves the robot on `P + k/2`, by the second
pair, so `P + (k/2+1)`, which is no source, gains a robot: a tower in `applyMoves E other`.  The
two walkers of the even branch (`A = B` = the block) start on `P + (k-1)` and `P`.  A node that is
not the source of a move keeps its robots (`teo_am_ge`), so the tower `x = P + (k/2+1)` and the
nodes `x + i = P + (k/2+1+i)`, `i < k/2-2` (offsets in `k/2+1 .. k-2`: no source, no walker start)
keep at least their robots in `g`.

| Source | Lean | Status | `#print axioms` |
|---|---|---|---|
| Flocchini2013Ring §3.3–3.4 | `tde_ex_one` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- A node that is no source of the moves keeps at least its robots. -/
theorem teo_am_ge (g : ℕ → ℕ) (mv : List (ℕ × ℕ)) (x : ℕ) (h : ∀ q ∈ mv, q.1 ≠ x) :
    g x ≤ applyMoves g mv x := by
  unfold applyMoves
  have : (mv.filter fun q => q.1 == x) = [] :=
    List.filter_eq_nil_iff.mpr (fun q hq => by simpa using h q hq)
  rw [this]; simp

/-- A node that is no source and the target of some move gains a robot. -/
theorem teo_am_gain (g : ℕ → ℕ) (mv : List (ℕ × ℕ)) (x : ℕ) (q : ℕ × ℕ) (hq : q ∈ mv)
    (hqx : q.2 = x) (h : ∀ q ∈ mv, q.1 ≠ x) : g x + 1 ≤ applyMoves g mv x := by
  unfold applyMoves
  have : (mv.filter fun q => q.1 == x) = [] :=
    List.filter_eq_nil_iff.mpr (fun q hq => by simpa using h q hq)
  rw [this]
  have : 0 < (mv.filter fun q => q.2 == x).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hq, by simpa using hqx⟩)
  simp; omega

/-- `fw n P` is injective on offsets below `n`: for `P < n` and `a, b < n`, `fw n P a = fw n P b` forces `a = b`. Both sides are `(P + _) % n`, and `exc_mod2` bounds each by `P + _` and `n`. Used in `tde_ex_one` to show the offsets of the pair nodes, the sources and the walkers coincide only when equal. -/
theorem teo_fw_inj (n P a b : ℕ) (hP : P < n) (ha : a < n) (hb : b < n)
    (h : fw n P a = fw n P b) : a = b := by
  unfold fw at h
  have := exc_mod2 (P + a) n (by omega)
  have := exc_mod2 (P + b) n (by omega)
  omega

/-- Moving `a` steps clockwise from `P` and then `i` more steps equals moving `a + i` steps from `P`: `fw n (fw n P a) i = fw n P (a + i)`. No hypothesis is needed (`Nat.mod_add_mod`). Used in `tde_ex_one` to rewrite the run `fw n x i` from the tower `x = fw n P (k/2+1)` as an offset of `P`. -/
theorem teo_fw_add (n P a i : ℕ) : fw n (fw n P a) i = fw n P (a + i) := by
  unfold fw; rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Exploration with an even number `k >= 17` of robots, `n` coprime to `k`, `k < n`, and a no-towers-final `E` with a single block (`(firsts n E).length = 1`): the Exploration result `g` has a node `x` with at least two robots followed, clockwise (`fw`) or counterclockwise (`bw`), by `k/2 - 2` occupied nodes. The proof takes the Tower-Creation pair `(P + k/2, P + k/2 + 1)` from `other`, which makes `x = P + k/2 + 1` a tower, and shows the nodes beyond it keep their robots. Used in `tc_partial_ex_disjoint` (TowersEXDisjoint.lean). -/
theorem tde_ex_one (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g E : ℕ → ℕ) (other : List (ℕ × ℕ)) (steps : List ℕ)
    (hEsum : ∑ x ∈ Finset.range n, E x = k) (hEX : EXFrom n g E other steps)
    (hev : k % 2 = 0) (h1 : (firsts n E).length = 1) :
    ∃ x < n, 2 ≤ g x ∧
      ((∀ i < k / 2 - 2, 0 < g (fw n x i)) ∨ (∀ i < k / 2 - 2, 0 < g (bw n x i))) := by
  obtain ⟨hE, ⟨hsub, -⟩, hrest, -, -, hg⟩ := hEX
  obtain ⟨hKk, hd, -, -, -, -⟩ := final_blocks n k hk hkn hc E hEsum hE
  have hK : 2 ≤ kk n E := by omega
  have hK0 : 0 < kk n E := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n E hK (by omega) hd
  obtain ⟨f, hl⟩ : ∃ f, firsts n E = [f] := by
    match h : firsts n E, h1 with
    | [f], _ => exact ⟨f, rfl⟩
  have hf : f ∈ firsts n E := by rw [hl]; simp
  obtain ⟨hfK, -, r, hr, hbs, hall, hfalse⟩ := fb_first_data n E hK m0 hm0 f hf
  have hnx : (f + r + 1) % kk n E = f := by
    have := exc_next_first n E (f + r) hK0 hfalse; rw [hl] at this; simpa using this
  have hm1 := exc_mod2 (f + r + 1) (kk n E) (by omega)
  have hbk : bsize n E f = k := by omega
  set P := pj n E f with hPdef
  have hPn : P < n := (pj_occupied n E hK0 f).1
  have hrun : ∀ t ≤ r, pj n E (f + t) = fw n P t :=
    exc_run_pos n E hK (by omega) f r hall
  have hblk : ∀ t < k, (blockNodes n E f).getD t 0 = fw n P t := by
    intro t ht
    rw [exc_block_getD n E f t (by omega), hrun t (by omega)]
  have hocc : ∀ t < k, 0 < E (fw n P t) := by
    intro t ht
    rw [← hrun t (by omega)]
    exact (pj_occupied n E hK0 _).2
  -- the Tower-Creation pairs
  have hshape : ∀ p ∈ tcPlayers n E,
      (p.1 = fw n P (k / 2 - 1) ∧ p.2 = fw n P (k / 2 - 2)) ∨
        (p.1 = fw n P (k / 2) ∧ p.2 = fw n P (k / 2 + 1)) := by
    intro p hp
    obtain ⟨f', hf', h⟩ := tt_shape n E p hp
    have : f' = f := by rw [hl] at hf'; simpa using hf'
    subst this
    rw [hbk] at h
    rcases h with ⟨hodd, -⟩ | ⟨-, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · omega
    · left
      rw [ha, hb, hblk _ (by omega), hblk _ (by omega)]
      exact ⟨rfl, rfl⟩
    · right
      rw [ha, hb, hblk _ (by omega), hblk _ (by omega)]
      exact ⟨rfl, rfl⟩
  have hp2 : (fw n P (k / 2), fw n P (k / 2 + 1)) ∈ tcPlayers n E := by
    unfold tcPlayers
    rw [hl]
    have hlen : (blockNodes n E f).length = k := by simp [blockNodes, hbk]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hlen]
    have hm : (k % 2 = 1) = False := by simp; omega
    simp only [hm, ↓reduceIte]
    rw [hblk (k / 2) (by omega), hblk (k / 2 + 1) (by omega)]
    simp
  -- the moved pair is in `other`
  obtain ⟨q, hq, hq1⟩ : ∃ q ∈ other, q.1 = fw n P (k / 2) := by
    have := List.filter_eq_nil_iff.mp hrest _ hp2
    simp only [Bool.not_eq_true', List.contains_eq_any_beq] at this
    simp only [Bool.not_eq_false, List.any_eq_true, List.mem_map, beq_iff_eq] at this
    obtain ⟨a, ⟨q, hq, rfl⟩, he⟩ := this
    exact ⟨q, hq, he.symm⟩
  have hq2 : q.2 = fw n P (k / 2 + 1) := by
    rcases hshape q (hsub.subset hq) with ⟨ha, -⟩ | ⟨-, hb⟩
    · rw [hq1] at ha
      have := teo_fw_inj n P _ _ hPn (by omega) (by omega) ha
      omega
    · exact hb
  have hsrc : ∀ q ∈ other, q.1 = fw n P (k / 2 - 1) ∨ q.1 = fw n P (k / 2) := by
    intro q hq
    rcases hshape q (hsub.subset hq) with ⟨ha, -⟩ | ⟨ha, -⟩
    · exact Or.inl ha
    · exact Or.inr ha
  -- the walkers
  have hW : ∀ w ∈ walkers n E other, w.1 = fw n P (k - 1) ∨ w.1 = fw n P 0 := by
    intro w hw
    have hlen : (blockNodes n E f).length = k := by simp [blockNodes, hbk]
    unfold walkers at hw
    have hm : (kk n E % 2 = 1) = False := by simp; omega
    simp only [hm, ↓reduceIte, hl] at hw
    simp only [List.length_singleton] at hw
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · left
      show (blockNodes n E f).getD ((blockNodes n E f).length - 1) 0 = _
      rw [hlen]; exact hblk (k - 1) (by omega)
    · right
      show (blockNodes n E ([f].getD ((0 + 1) % 1) 0)).getD 0 0 = _
      rw [show [f].getD ((0 + 1) % 1) 0 = f from rfl]; exact hblk 0 (by omega)
  have hWM : ∀ q ∈ walkerMoves n (walkers n E other) steps,
      q.1 = fw n P (k - 1) ∨ q.1 = fw n P 0 := by
    intro q hq
    unfold walkerMoves at hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    exact hW _ (List.of_mem_zip ha).1
  -- every offset strictly inside, outside the sources, keeps its robots
  have hkeep : ∀ t < k, t ≠ k / 2 - 1 → t ≠ k / 2 → t ≠ k - 1 → t ≠ 0 →
      E (fw n P t) ≤ g (fw n P t) := by
    intro t ht h1 h2 h3 h4
    rw [hg (fw n P t) (Nat.mod_lt _ (by omega))]
    refine le_trans (teo_am_ge E other _ ?_) (teo_am_ge _ _ _ ?_)
    · intro q hq he
      rcases hsrc q hq with h | h <;> rw [h] at he <;>
        have := teo_fw_inj n P _ _ hPn (by omega) (by omega) he <;> omega
    · intro q hq he
      rcases hWM q hq with h | h <;> rw [h] at he <;>
        have := teo_fw_inj n P _ _ hPn (by omega) (by omega) he <;> omega
  refine ⟨fw n P (k / 2 + 1), Nat.mod_lt _ (by omega), ?_, Or.inl ?_⟩
  · rw [hg (fw n P (k / 2 + 1)) (Nat.mod_lt _ (by omega))]
    have h0 := hocc (k / 2 + 1) (by omega)
    refine le_trans ?_ (teo_am_ge _ _ _ ?_)
    · have := teo_am_gain E other _ q hq hq2 (by
        intro q hq he
        rcases hsrc q hq with h | h <;> rw [h] at he <;>
          have := teo_fw_inj n P _ _ hPn (by omega) (by omega) he <;> omega)
      omega
    · intro q hq he
      rcases hWM q hq with h | h <;> rw [h] at he <;>
        have := teo_fw_inj n P _ _ hPn (by omega) (by omega) he <;> omega
  · intro i hi
    rw [teo_fw_add]
    exact lt_of_lt_of_le (hocc _ (by omega))
      (hkeep _ (by omega) (by omega) (by omega) (by omega) (by omega))

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
