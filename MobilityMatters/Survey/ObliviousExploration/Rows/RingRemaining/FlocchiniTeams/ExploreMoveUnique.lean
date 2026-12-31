module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersOrigin
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXMass
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreMoveCap
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreUniqueFacts
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreUniqueOrigin
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreUniqueSteps

@[expose] public section

/-!
# Two towers-completed readings give the same walker players

Subtask of hub task 2495 (FlocchiniTeams/ExploreMove.lean, `ex_moveOf`, [Flocchini2013Ring] Thm 3.3,
Section 3.4 pp.17-18). See the brief.

Proof ([Flocchini2013Ring] p.17: the origin is read back from the towers).  The second origin `D'`
also holds `k` robots (`tc_ex_origin_mass`, with at most two robots per node, `ex_cap`).  In a
towers-completed configuration the towers are the targets of the Tower-Creation moves, their sources
are empty and the far side of each tower is occupied (`exu_facts`, #3065), so the two move lists have
the same members (`exu_sub`, `to_sub` for towers with an occupied neighbour: two finished walkers
may also meet on a tower, whose neighbours are both empty).  A complete set of Tower-Creation moves fixes
the no-towers-final origin (`exu_origin`, #3066), so `D = D'` on the ring, the walkers are the same
(`exu_walkers_congr`) and so are the towers-completed configurations.  The second reading is then a
reading of the first origin, and the walker steps are read off `g` (`exu_steps`, #3067).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| the walker players of one EXFrom reading are walker players of every other reading | `ex_players_unique` | PROVED (from `exu_facts` #3065, `exu_origin` #3066, `exu_steps` #3067 and `ex_cap` #3042, all proved) | propext, Classical.choice, Quot.sound |
| the walkers read only the ring and the members of the moves | `exu_walkers_congr` | PROVED | propext, Classical.choice, Quot.sound |
| `applyMoves` at a node reads only that node | `exu_apply_congr` | PROVED | propext |
| `to_sub` for any tower predicate read off `g` | `exu_sub` | PROVED | propext |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The walkers read only the nodes `0, …, n - 1` of the origin and the members of `done`. -/
theorem exu_walkers_congr (n : ℕ) (D D' : ℕ → ℕ) (h : SameOn n D D')
    (done done' : List (ℕ × ℕ)) (hm : ∀ q, q ∈ done ↔ q ∈ done') :
    walkers n D done = walkers n D' done' := by
  have ho : occ n D = occ n D' := by
    unfold occ
    apply List.filter_congr
    intro z hz
    rw [h z (List.mem_range.mp hz)]
  have hk : kk n D = kk n D' := by simp [kk, ho]
  have hp : pj n D = pj n D' := by funext j; simp [pj, ho, hk]
  have hgap : gap n D = gap n D' := by funext j; simp [gap, hp]
  have hd : dmin n D = dmin n D' := by simp [dmin, hk, hgap]
  have hl : link n D = link n D' := by funext j; simp [link, hgap, hd]
  have hf : fwdRun n D = fwdRun n D' := by funext j; simp [fwdRun, hk, hl]
  have hb : bwdRun n D = bwdRun n D' := by funext j; simp [bwdRun, hk, hl]
  have hs : bsize n D = bsize n D' := by funext j; simp [bsize, hb, hf]
  have hfirst : firstOf n D = firstOf n D' := by funext j; simp [firstOf, hk, hb]
  have hfs : firsts n D = firsts n D' := by simp [firsts, robots, hk, hfirst]
  have hbl : blockNodes n D = blockNodes n D' := by funext f; simp [blockNodes, hs, hp]
  have hcont : ∀ q, done.contains q = done'.contains q := by
    intro q
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact hm q
  simp only [walkers, hk, hfs, hbl, hcont]

/-- `applyMoves` at a node reads the configuration only at that node. -/
theorem exu_apply_congr (A B : ℕ → ℕ) (mv : List (ℕ × ℕ)) (x : ℕ) (h : A x = B x) :
    applyMoves A mv x = applyMoves B mv x := by
  unfold applyMoves; rw [h]

/-- `to_sub` for any tower predicate `P` read off `g` (here: a tower with an occupied neighbour,
`exu_facts` item (1); coordinator restub of #3065, 7 Dec 2026). -/
theorem exu_sub (n : ℕ) (g : ℕ → ℕ) (P : ℕ → Prop) (done other : List (ℕ × ℕ))
    (A1 : ∀ x < n, (P x ↔ ∃ s, (s, x) ∈ done))
    (A3 : ∀ q ∈ done, ∃ o, ((q.1 = fw n q.2 1 ∧ o = bw n q.2 1) ∨
      (q.1 = bw n q.2 1 ∧ o = fw n q.2 1)) ∧ 0 < g o)
    (B1 : ∀ x < n, (P x ↔ ∃ s, (s, x) ∈ other))
    (B2 : ∀ q ∈ other, g q.1 = 0)
    (B3 : ∀ q ∈ other, ∃ o, ((q.1 = fw n q.2 1 ∧ o = bw n q.2 1) ∨
      (q.1 = bw n q.2 1 ∧ o = fw n q.2 1)) ∧ 0 < g o)
    (hlt : ∀ q ∈ other, q.2 < n) :
    ∀ q ∈ other, q ∈ done := by
  rintro ⟨a, b⟩ hq
  have hb : b < n := hlt _ hq
  obtain ⟨s, hs⟩ := (A1 b hb).1 ((B1 b hb).2 ⟨a, hq⟩)
  obtain ⟨o, ho, hgo⟩ := A3 _ hs
  obtain ⟨o', ho', -⟩ := B3 _ hq
  have hz : g a = 0 := B2 _ hq
  dsimp only at ho ho'
  have hsa : a = s := by
    rcases ho with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases ho' with ⟨e3, -⟩ | ⟨e3, -⟩
    · rw [e1, e3]
    · exfalso; rw [e3, ← e2] at hz; omega
    · exfalso; rw [e3, ← e2] at hz; omega
    · rw [e1, e3]
  subst hsa
  exact hs

/-- Two towers-completed readings give the same walker players ([Flocchini2013Ring] Thm 3.3, Section 3.4, pp.17-18).
Hypotheses: `17 ≤ k < n` with `n` and `k` coprime, `g` holds `k` robots on the ring, and `EXFrom n g D done steps` and `EXFrom n g D' done' steps'` are two readings of `g`, where the first origin `D` also holds `k` robots (the second then does too, by `tc_ex_origin_mass`).
Result: every walker player `(x, y)` of the second reading `walkers n D' done'` with `steps'` is a walker player of the first reading `walkers n D done` with `steps`.
Proof: the Tower-Creation move lists have the same members (`exu_facts`, `exu_sub`), so the origins agree on the ring (`exu_origin`), the walkers agree (`exu_walkers_congr`), and the walker steps are read off `g` (`exu_steps`). -/
theorem ex_players_unique (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (hex : EXFrom n g D done steps)
    (hDsum : (∑ z ∈ Finset.range n, D z) = k)
    (D' : ℕ → ℕ) (done' : List (ℕ × ℕ)) (steps' : List ℕ) (hex' : EXFrom n g D' done' steps')
    (x y : ℕ) (h : (x, y) ∈ walkerPlayers n (walkers n D' done') steps') :
    (x, y) ∈ walkerPlayers n (walkers n D done) steps := by
  have hn : 0 < n := by omega
  -- the second origin also holds `k` robots
  have hDsum' : (∑ z ∈ Finset.range n, D' z) = k :=
    tc_ex_origin_mass n k hk hkn g D' done' steps' hsum
      (ex_cap n k hk hkn hc g hsum D done steps hex hDsum) hex'
  -- the Tower-Creation moves are read off `g`
  obtain ⟨A1, A2, A3⟩ := exu_facts n k hk hkn hc g D done steps hDsum hex
  obtain ⟨B1, B2, B3⟩ := exu_facts n k hk hkn hc g D' done' steps' hDsum' hex'
  obtain ⟨hD, hsel, hrest, hlen, hle, hsame⟩ := hex
  obtain ⟨hD', hsel', hrest', hlen', hle', hsame'⟩ := hex'
  have hmem : ∀ q, q ∈ done ↔ q ∈ done' := fun q =>
    ⟨exu_sub n g (fun x => g x = 2 ∧ (0 < g (fw n x 1) ∨ 0 < g (bw n x 1))) done' done B1 B3 A1 A2 A3
      (fun q hq => (tg_adj n k hk hkn hc D hDsum hD q (hsel.1.subset hq)).2.1) q,
     exu_sub n g (fun x => g x = 2 ∧ (0 < g (fw n x 1) ∨ 0 < g (bw n x 1))) done done' A1 A3 B1 B2 B3
      (fun q hq => (tg_adj n k hk hkn hc D' hDsum' hD' q (hsel'.1.subset hq)).2.1) q⟩
  have hperm : done.Perm done' :=
    (List.perm_ext_iff_of_nodup (List.Nodup.of_map Prod.fst hsel.2)
      (List.Nodup.of_map Prod.fst hsel'.2)).2 hmem
  -- the origins agree, hence so do the walkers and the towers-completed configurations
  have hDD : SameOn n D D' :=
    exu_origin n k hk hkn hc D D' hD hD' hDsum hDsum' done done' hsel hsel' hrest hrest' hmem
  have hW : walkers n D done = walkers n D' done' := exu_walkers_congr n D D' hDD done done' hmem
  have hC : ∀ z < n, applyMoves D done z = applyMoves D' done' z := by
    intro z hz
    unfold applyMoves
    rw [hDD z hz, (hperm.filter (fun q => q.2 == z)).length_eq,
      (hperm.filter (fun q => q.1 == z)).length_eq]
  -- the second reading, moved onto the first origin
  have hex2 : EXFrom n g D done steps' := by
    refine ⟨hD, hsel, hrest, hW ▸ hlen', hW ▸ hle', ?_⟩
    intro z hz
    rw [hsame' z hz, hW]
    exact exu_apply_congr _ _ _ z (hC z hz).symm
  have hex1 : EXFrom n g D done steps := ⟨hD, hsel, hrest, hlen, hle, hsame⟩
  have hst : steps = steps' := exu_steps n k hk hkn hc g D done steps steps' hDsum hex1 hex2
  rw [hst, hW]
  exact h

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
