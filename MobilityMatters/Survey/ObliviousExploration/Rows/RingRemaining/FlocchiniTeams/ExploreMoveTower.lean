module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXMass

@[expose] public section

/-!
# A towers-completed configuration has a tower

Subtask of hub task 2495 (FlocchiniTeams/ExploreMove.lean, `ex_moveOf`, [Flocchini2013Ring] Thm 3.3,
Section 3.4 pp.17-18). See the brief.

Proof.  Even `k`: an Exploration configuration keeps at least two inner towers of its origin
(`tde_ex_count`, hub #2929).  Odd `k`: by `final_blocks` the no-towers-final origin `D` has one
block, of all `k` robots (odd size).  Its centre is the source of a Tower-Creation pair
(`txc_mem`); since `tcRest = []` the selection `done` moves the centre, by some pair `q`.  The
target `q.2` holds a robot of `D` and is no source (`tg_adj`, `tc_target_ne_source`), so it gains a
robot (`txc_am_gain`); it lies at an offset `1 ≤ t ≤ size - 2` of the block (`tg_shape`), while the
single walker of the odd branch starts at offset `0` or `size - 1` (`tem_walkers_odd`,
`txc_off_eq`), so the walker move removes nothing there (`txc_am_ge`): `g q.2 ≥ 2`
([Flocchini2013Ring] p.15: the centre of an odd block joins a neighbour; pp.17-18: the walkers are
border robots).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| every EXFrom reading of a k-robot configuration has a node with two robots ([Flocchini2013Ring] §3.3–3.4, Thm 3.3) | `ex_has_tower` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Towers-completed configurations have a tower ([Flocchini2013Ring] Thm 3.3, Sections 3.3-3.4, pp.17-18).

Hypotheses: `17 ≤ k < n`, `Nat.Coprime n k`; `g` is a configuration of `k` robots on the ring of `n` nodes (`hsum`); `EXFrom n g D done steps` reads `g` as an Exploration configuration obtained from the origin `D`, which also holds `k` robots (`hDsum`).

Result: not every node of `g` holds at most one robot, i.e. some node has at least two robots.

Proof. Odd `k`: the origin has a single block of all `k` robots (`final_blocks`); its centre is a Tower-Creation source moved by `done`, its target gains a robot, and the single walker starts at a block border, so it removes nothing there: `g q.2 ≥ 2`. Even `k`: `tde_ex_count` gives at least two inner towers of the origin. -/
theorem ex_has_tower (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (hex : EXFrom n g D done steps)
    (hDsum : (∑ z ∈ Finset.range n, D z) = k) :
    ¬ ∀ z < n, g z ≤ 1 := by
  intro hle
  by_cases hodd : k % 2 = 1
  · obtain ⟨hE, ⟨hsub, -⟩, hrest, -, -, hg⟩ := hex
    obtain ⟨hKk, hd, -, -, -, hone⟩ := final_blocks n k hk hkn hc D hDsum hE
    have hK : 2 ≤ kk n D := by omega
    have hK0 : 0 < kk n D := by omega
    obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
    have hpos : ∀ f, 0 < bsize n D f := fun f => by unfold bsize; omega
    have hpl : ∀ p ∈ done, p ∈ tcPlayers n D := fun p hp => hsub.subset hp
    obtain ⟨f, hl⟩ : ∃ f, firsts n D = [f] := by
      have h1 := hone hodd
      match h : firsts n D, h1 with
      | [f], _ => exact ⟨f, rfl⟩
    have hf : f ∈ firsts n D := by rw [hl]; simp
    obtain ⟨hfK, -, r, hr, hbs, -, hfalse⟩ := fb_first_data n D hK m0 hm0 f hf
    have hnx : (f + r + 1) % kk n D = f := by
      have := exc_next_first n D (f + r) hK0 hfalse; rw [hl] at this; simpa using this
    have hm1 := exc_mod2 (f + r + 1) (kk n D) (by omega)
    have hbk : bsize n D f = kk n D := by omega
    -- every Tower-Creation source is moved by `done`
    have hsrc : ∀ p ∈ tcPlayers n D, p.1 ∈ done.map Prod.fst := by
      intro p hp
      have := List.filter_eq_nil_iff.mp hrest _ hp
      simpa using this
    obtain ⟨y, hy⟩ := (txc_mem n D f hf).1 (by omega)
    obtain ⟨q, hq, -⟩ := List.mem_map.mp (hsrc _ hy)
    obtain ⟨-, hq2n, -, -⟩ := tg_adj n k hk hkn hc D hDsum hE q (hpl q hq)
    obtain ⟨f', s, t, hfK', hfl', -, -, hq2, -, ht, h9, hoff⟩ :=
      tg_shape n k hk hkn hc D hDsum hE q (hpl q hq)
    have hf' : f' ∈ firsts n D := exc_mem_firsts n D m0 hm0 f' hfK' hfl'
    have ht1 : 1 ≤ t ∧ t + 2 ≤ bsize n D f' := by omega
    have htw : 2 ≤ g q.2 := by
      rw [hg q.2 hq2n]
      refine le_trans ?_ (txc_am_ge _ _ _ ?_)
      · have := txc_am_gain D done q.2 q hq rfl (fun p hp =>
          (tc_target_ne_source n k hk hkn hc D hDsum hE p q (hpl p hp) (hpl q hq)).symm)
        have h0 : 0 < D q.2 := (tg_adj n k hk hkn hc D hDsum hE q (hpl q hq)).2.2.2
        omega
      · intro p hp he
        unfold walkerMoves at hp
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        dsimp only at he
        obtain ⟨w, hw, hw1⟩ := tem_walkers_odd n D done (by omega)
        rw [hw] at ha
        have haw : a.1 = w := by
          have := (List.of_mem_zip ha).1
          simpa using this
        rw [haw] at he
        have hf0 : (firsts n D).getD 0 0 = f := by simp [hl]
        rw [hf0] at hw1
        rcases hw1 with h | h
        · rw [h, hq2] at he
          have := txc_off_eq n D hK m0 hm0 f f' 0 t hf hf' (hpos f) (by omega)
            (by simpa using txc_pj_mod n D hK0 _ _ he)
          omega
        · rw [h, hq2] at he
          obtain ⟨rfl, h2⟩ := txc_off_eq n D hK m0 hm0 f f' _ t hf hf'
            (by have := hpos f; omega) (by omega) (txc_pj_mod n D hK0 _ _ he)
          omega
    have := hle q.2 hq2n
    omega
  · have hev : k % 2 = 0 := by omega
    obtain ⟨h2, -⟩ := tde_ex_count n k hk hkn hc g D done steps hDsum hex hev
    have hnil : ((List.range n).filter fun x => decide (2 ≤ g x)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have := hle x (List.mem_range.mp hx)
      simp only [decide_eq_true_eq]
      omega
    rw [hnil] at h2
    simp at h2

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
