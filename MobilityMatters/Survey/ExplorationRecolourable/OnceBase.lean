module

public import MobilityMatters.Survey.ExplorationRecolourable.ViewAgentRuns

@[expose] public section

/-!
# Once-colourable nodes: what the variants `once` and `once-known-n` share (hub task #6813)

HAND-WRITTEN.  Moved from `Once.lean` (hub task #6795) with names, namespace, statements and proofs
unchanged, so that `OnceKnownN.lean` does not import the proof file of another row.  No row of the survey
is stated here.  The source is [Bockenhauer2023Inports] (arXiv version).

| Source | Lean name | Status |
|---|---|---|
| p. 5: a rule from the colour of the node and the colours of its neighbours; only uncoloured nodes are coloured | `Once.UniformAgent` | DEFINED |
| p. 6: the colours used on a graph, `c₀` counted here | `Once.used`, `Once.used_isGreatest` | DEFINED; it is a true maximum: PROVED |
| Algorithm 2, p. 10: DepthFirstSearch | `Once.dfs` | DEFINED |
| Thm 3, p. 12: DepthFirstSearch is correct with at most `n` colours (`c₀` included) | `Once.dfs_explores`, `Once.dfs_used_le` | PROVED |
| its invariant, and at most `2(n-1)` moves (ours) | `Once.DfsInv.step`, `Once.dfs_runsWithin` | PROVED |
| the view on a numbered graph; one move of the adversary; different colours are used colours | `Once.view_congr`, `Once.reach_next`, `Once.le_used_of_reach` | PROVED |
| an agent with two colours (ours) | `Once.starAgent`, `Once.star_used_le` | DEFINED; at most two colours: PROVED |
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization OnceTrees

namespace Once

/-! ## The model -/

/-- one uniform rule; the colours are the natural numbers, `0` is uncoloured -/
def UniformAgent := {a : ViewAgent ℕ // a.init = 0 ∧ a.Once ∧ NeverStays a}

/-- the colours seen on the nodes in a configuration, with `0` -/
def palette {w : GraphWorld} (c : ViewAgent.Conf ℕ w) : Finset ℕ :=
  insert 0 (Finset.univ.image c.col)

/-- the numbers of colours (with `c₀`) at the ends of the runs, over all adversaries -/
def usedSet (a : ViewAgent ℕ) (w : GraphWorld) : Set ℕ :=
  {k | ∃ ρ T, a.IsRun w ρ T ∧ k = (palette (ρ T)).card}

/-- the colours used on the instance, against the worst adversary -/
noncomputable def used (a : ViewAgent ℕ) (w : GraphWorld) : ℕ := sSup (usedSet a w)

theorem usedSet_le (a : ViewAgent ℕ) (w : GraphWorld) : ∀ k ∈ usedSet a w, k ≤ w.n + 1 := by
  rintro k ⟨ρ, T, -, rfl⟩
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact Finset.card_image_le.trans (by simp)

/-- `used` is a true maximum, never a junk value. -/
theorem used_isGreatest (a : ViewAgent ℕ) (w : GraphWorld) :
    IsGreatest (usedSet a w) (used a w) :=
  ⟨Nat.sSup_mem ⟨_, fun _ => a.start w, 0, ⟨rfl, fun t ht => by omega⟩, rfl⟩
    ⟨_, usedSet_le a w⟩, fun _ hk => le_csSup ⟨_, usedSet_le a w⟩ hk⟩

/-! ## Theorem 3: DepthFirstSearch -/

/-- **The rule of DepthFirstSearch** ([Bockenhauer2023Inports] Algorithm 2, p. 10); `0` is the
uncoloured state.  At a node without neighbours, that is on the one-node graph, it stops. -/
def dfsRule (c : ℕ) (M : Multiset ℕ) : ℕ × ViewAct ℕ :=
  if M = 0 then (c, .stop)
  else if c = 0 ∧ 0 ∉ M then (M.sup, .move M.sup)
  else
    let k := if c = 0 then M.sup + 1 else c
    if 0 ∈ M then (k, .move 0) else if k - 1 ∈ M then (k, .move (k - 1)) else (k, .stop)

/-- **DepthFirstSearch** -/
def dfs : UniformAgent := ⟨⟨0, dfsRule⟩, rfl, by
  intro c M hc
  have hc : c ≠ 0 := hc
  simp only [dfsRule, hc, false_and, ite_false]; split_ifs <;> rfl, by
  intro c M
  simp only [dfsRule]; split_ifs <;> simp⟩

/-- the visited nodes: the coloured ones and the node of the agent -/
def visited {w : GraphWorld} (c : ViewAgent.Conf ℕ w) : Finset (Fin w.n) :=
  Finset.univ.filter fun v => c.col v ≠ 0 ∨ v = c.pos

/-- **The invariant of DepthFirstSearch** after `t` moves: `s 1, …, s k` is the path from the start
to the node of the agent (the stack of the search). -/
structure DfsInv (w : GraphWorld) (t : ℕ) (c : ViewAgent.Conf ℕ w) (s : ℕ → Fin w.n) (k : ℕ) :
    Prop where
  /-- the path is not empty -/
  one : 1 ≤ k
  /-- it begins at the start -/
  bot : s 1 = w.start
  /-- it ends at the agent -/
  top : s k = c.pos
  /-- it is a path of the graph -/
  adj : ∀ i, 1 ≤ i → i < k → w.G.Adj (s i) (s (i + 1))
  /-- its nodes before the last have the colours `1, …, k-1` -/
  col : ∀ i, 1 ≤ i → i < k → c.col (s i) = i
  /-- its last node is uncoloured or has colour `k` -/
  pos : c.col c.pos = 0 ∨ c.col c.pos = k
  /-- a coloured node off the path has no uncoloured neighbour, and its colour is at least the number
  of every node of the path adjacent to it -/
  fin : ∀ v, c.col v ≠ 0 → (∃ i, 1 ≤ i ∧ i ≤ k ∧ s i = v) ∨
    ((∀ u, w.G.Adj v u → c.col u ≠ 0) ∧ ∀ i, 1 ≤ i → i ≤ k → w.G.Adj v (s i) → i ≤ c.col v)
  /-- the number of moves -/
  moves : t + k + 1 = 2 * (visited c).card
  /-- when all nodes are coloured, two of them have the same colour -/
  rep : (∃ v, c.col v = 0) ∨ ∃ u v, u ≠ v ∧ c.col u = c.col v

theorem dfsInv_start (w : GraphWorld) :
    DfsInv w 0 (dfs.1.start w) (fun _ => w.start) 1 where
  one := le_rfl
  bot := rfl
  top := rfl
  adj i h1 h2 := by omega
  col i h1 h2 := by omega
  pos := Or.inl rfl
  fin v h := (h rfl).elim
  moves := by
    have : visited (dfs.1.start w) = {w.start} := by
      ext v
      simp only [visited, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => h.resolve_left fun h' => h' rfl, Or.inr⟩
    rw [this]; rfl
  rep := Or.inl ⟨w.start, rfl⟩

/-- the colours of the neighbours of the agent -/
theorem DfsInv.nbr {w : GraphWorld} {t : ℕ} {c : ViewAgent.Conf ℕ w} {s : ℕ → Fin w.n} {k : ℕ}
    (h : DfsInv w t c s k) {u : Fin w.n} (hu : w.G.Adj c.pos u) :
    c.col u = 0 ∨ (∃ i, 1 ≤ i ∧ i < k ∧ s i = u ∧ c.col u = i) ∨
      (c.col c.pos ≠ 0 ∧ k ≤ c.col u) := by
  by_cases h0 : c.col u = 0
  · exact Or.inl h0
  · rcases h.fin u h0 with ⟨i, h1, h2, rfl⟩ | ⟨h1, h2⟩
    · rcases h2.lt_or_eq with h2 | rfl
      · exact Or.inr (Or.inl ⟨i, h1, h2, rfl, h.col i h1 h2⟩)
      · rw [h.top] at hu; exact (w.G.loopless.irrefl _ hu).elim
    · exact Or.inr (Or.inr ⟨h1 _ hu.symm, h2 k h.one le_rfl (h.top ▸ hu.symm)⟩)

/-- **What DepthFirstSearch does** in a configuration that satisfies the invariant. -/
theorem DfsInv.act {w : GraphWorld} {t : ℕ} {c : ViewAgent.Conf ℕ w} {s : ℕ → Fin w.n} {k : ℕ}
    (h : DfsInv w t c s k) :
    (0 ∈ ViewAgent.nbrs c ∧ dfs.1.act c = (k, .move 0)) ∨
    (0 ∉ ViewAgent.nbrs c ∧ 2 ≤ k ∧ (dfs.1.act c).2 = .move (k - 1) ∧ k - 1 ∈ ViewAgent.nbrs c ∧
      ((c.col c.pos = 0 ∧ (dfs.1.act c).1 = k - 1) ∨ (c.col c.pos = k ∧ (dfs.1.act c).1 = k))) ∨
    (0 ∉ ViewAgent.nbrs c ∧ k = 1 ∧ (dfs.1.act c).2 = .stop ∧
      (ViewAgent.nbrs c = 0 ∨ c.col c.pos ≠ 0)) := by
  have hact : dfs.1.act c = dfsRule (c.col c.pos) (ViewAgent.nbrs c) := rfl
  rw [hact]
  have hone := h.one
  have hpred : 2 ≤ k → k - 1 ∈ ViewAgent.nbrs c := fun hk => by
    refine ViewAgent.mem_nbrs.2 ⟨s (k - 1), ?_, h.col _ (by omega) (by omega)⟩
    have := h.adj (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega, h.top] at this
    exact this.symm
  have hmem : ∀ m ∈ ViewAgent.nbrs c, m = 0 ∨ m < k ∨ (c.col c.pos ≠ 0 ∧ k ≤ m) := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := ViewAgent.mem_nbrs.1 hm
    rcases h.nbr hu with h | ⟨i, h1, h2, h3, h4⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr h)
  have hsup : c.col c.pos = 0 → (ViewAgent.nbrs c).sup = k - 1 := fun h0 => by
    refine le_antisymm (Multiset.sup_le.2 fun m hm => ?_) ?_
    · rcases hmem m hm with h | h | h
      · omega
      · omega
      · exact (h.1 h0).elim
    · by_cases hk : 2 ≤ k
      · exact Multiset.le_sup (hpred hk)
      · omega
  have hpos := h.pos
  generalize ViewAgent.nbrs c = M at *
  generalize c.col c.pos = x at *
  by_cases hM : (0 : ℕ) ∈ M
  · left
    have hM0 : M ≠ 0 := fun h => by rw [h] at hM; exact Multiset.notMem_zero _ hM
    refine ⟨hM, ?_⟩
    have hk : (if x = 0 then M.sup + 1 else x) = k := by
      split_ifs with hx
      · rw [hsup hx]; omega
      · omega
    simp only [dfsRule, hM0, hM, not_true, and_false, ite_false, ite_true, hk]
  · right
    by_cases hk : 2 ≤ k
    · left
      have hp := hpred hk
      have hM0 : M ≠ 0 := fun h => by rw [h] at hp; exact Multiset.notMem_zero _ hp
      refine ⟨hM, hk, ?_⟩
      by_cases hx : x = 0
      · simp only [dfsRule, hM0, hM, hx, not_false_eq_true, and_self, ite_false, ite_true, hsup hx,
          hp, true_and]
        simp
      · obtain rfl : x = k := by omega
        simp only [dfsRule, hM0, hM, hx, hp, false_and, ite_false, ite_true, and_self, true_and]
        simp
    · right
      obtain rfl : k = 1 := by omega
      refine ⟨hM, rfl, ?_⟩
      by_cases hM0 : M = 0
      · exact ⟨by simp only [dfsRule, hM0, ite_true], Or.inl hM0⟩
      · have hx : x ≠ 0 := fun hx => by
          obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hM0
          rcases hmem m hm with h | h | h
          · exact hM (h ▸ hm)
          · exact hM ((by omega : m = 0) ▸ hm)
          · exact h.1 hx
        obtain rfl : x = 1 := by omega
        refine ⟨?_, Or.inr hx⟩
        simp only [dfsRule, hM0, hM, hx, false_and, ite_false, Nat.sub_self]

/-- **The invariant is kept by every move**, whatever the adversary chooses. -/
theorem DfsInv.step {w : GraphWorld} {t : ℕ} {c c' : ViewAgent.Conf ℕ w} {s : ℕ → Fin w.n} {k : ℕ}
    (h : DfsInv w t c s k) (hs : dfs.1.Step c c') : ∃ s' k', DfsInv w (t + 1) c' s' k' := by
  have hone := h.one
  cases hs with
  | stay h' => exact (dfs.2.2.2 _ _ h').elim
  | @move d u hd hu hcu =>
    have hup : u ≠ c.pos := fun e => w.G.loopless.irrefl _ (e ▸ hu)
    have hne : ∀ v, v ≠ c.pos → Function.update c.col c.pos (dfs.1.act c).1 v = c.col v :=
      fun v hv => Function.update_of_ne hv _ _
    have hself : Function.update c.col c.pos (dfs.1.act c).1 c.pos = (dfs.1.act c).1 :=
      Function.update_self _ _ _
    -- the nodes of the path before the last are not the node of the agent, or it has their colour
    have hold : ∀ i, 1 ≤ i → i < k → s i ≠ c.pos := fun i h1 h2 e => by
      have := h.col i h1 h2
      rw [e] at this
      rcases h.pos with h | h <;> omega
    rcases h.act with ⟨h0, ha⟩ | ⟨h0, hk, ha, -, hcase⟩ | ⟨-, -, ha, -⟩
    · -- forward to an uncoloured node
      rw [ha] at hd hne hself ⊢
      simp only at hd hne hself ⊢
      injection hd with hd
      subst hd
      generalize hg : Function.update c.col c.pos k = g at *
      have hk0 : ∀ v, c.col v ≠ 0 → g v ≠ 0 := fun v hv => by
        by_cases e : v = c.pos
        · rw [e, hself]; omega
        · rw [hne v e]; exact hv
      have hs' : ∀ i, i ≤ k → Function.update s (k + 1) u i = s i := fun i hi =>
        Function.update_of_ne (by omega) _ _
      have hst : Function.update s (k + 1) u (k + 1) = u := Function.update_self _ _ _
      refine ⟨Function.update s (k + 1) u, k + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hs' 1 hone]; exact h.bot
      · exact hst
      · intro i h1 h2
        by_cases hik : i = k
        · subst hik; rw [hs' i le_rfl, hst, h.top]; exact hu
        · rw [hs' i (by omega), hs' (i + 1) (by omega)]; exact h.adj i h1 (by omega)
      · intro i h1 h2
        show g _ = i
        rw [hs' i (by omega)]
        by_cases hik : i = k
        · subst hik; rw [h.top]; exact hself
        · rw [hne _ (hold i h1 (by omega))]; exact h.col i h1 (by omega)
      · left; show g u = 0; rw [hne u hup]; exact hcu
      · intro v hv
        change g v ≠ 0 at hv
        by_cases e : v = c.pos
        · exact Or.inl ⟨k, hone, by omega, by rw [hs' k le_rfl, h.top, e]⟩
        · rw [hne v e] at hv
          rcases h.fin v hv with ⟨i, h1, h2, h3⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨i, h1, by omega, by rw [hs' i h2]; exact h3⟩
          · refine Or.inr ⟨fun x hx => hk0 x (h1 x hx), fun i hi1 hi2 hadj => ?_⟩
            show i ≤ g v
            rw [hne v e]
            by_cases hik : i = k + 1
            · subst hik; rw [hst] at hadj; exact (h1 u hadj hcu).elim
            · rw [hs' i (by omega)] at hadj; exact h2 i hi1 (by omega) hadj
      · have : visited (⟨u, g⟩ : ViewAgent.Conf ℕ w) = insert u (visited c) := by
          ext v
          simp only [visited, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases e : v = c.pos
          · rw [e, hself]; exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => Or.inl (by omega)⟩
          · rw [hne v e]; tauto
        rw [this, Finset.card_insert_of_notMem]
        · have := h.moves; omega
        · simp only [visited, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not]
          exact ⟨hcu, hup⟩
      · exact Or.inl ⟨u, by show g u = 0; rw [hne u hup]; exact hcu⟩
    · -- back to the previous node
      rw [ha] at hd
      injection hd with hd
      have hall : ∀ v, w.G.Adj c.pos v → c.col v ≠ 0 := fun v hv e =>
        h0 (ViewAgent.mem_nbrs.2 ⟨v, hv, e⟩)
      have huk : u = s (k - 1) := by
        rcases h.nbr hu with h' | ⟨i, h1, h2, h3, h4⟩ | h'
        · omega
        · rw [← h3, show i = k - 1 by omega]
        · omega
      have hm1 : k - 1 ≤ (dfs.1.act c).1 := by omega
      have hkeep : c.col c.pos ≠ 0 → (dfs.1.act c).1 = c.col c.pos := by omega
      have hrep : c.col c.pos = 0 → (dfs.1.act c).1 = c.col u := by omega
      generalize (dfs.1.act c).1 = m at *
      generalize hg : Function.update c.col c.pos m = g at *
      have hk0 : ∀ v, c.col v ≠ 0 → g v ≠ 0 := fun v hv => by
        by_cases e : v = c.pos
        · rw [e, hself]; omega
        · rw [hne v e]; exact hv
      refine ⟨s, k - 1, ?_, h.bot, huk.symm, fun i h1 h2 => h.adj i h1 (by omega),
        fun i h1 h2 => ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · show g (s i) = i
        rw [hne _ (hold i h1 (by omega))]; exact h.col i h1 (by omega)
      · right; show g u = k - 1; rw [hne u hup]; omega
      · intro v hv
        change g v ≠ 0 at hv
        by_cases e : v = c.pos
        · refine Or.inr ⟨fun x hx => hk0 x (hall x (e ▸ hx)), fun i _ hi2 _ => ?_⟩
          show i ≤ g v
          rw [e, hself]; omega
        · rw [hne v e] at hv
          rcases h.fin v hv with ⟨i, h1, h2, h3⟩ | ⟨h1, h2⟩
          · refine Or.inl ⟨i, h1, ?_, h3⟩
            by_contra hik
            obtain rfl : i = k := by omega
            exact e (h3.symm.trans h.top)
          · refine Or.inr ⟨fun x hx => hk0 x (h1 x hx), fun i hi1 hi2 hadj => ?_⟩
            show i ≤ g v
            rw [hne v e]; exact h2 i hi1 (by omega) hadj
      · have : visited (⟨u, g⟩ : ViewAgent.Conf ℕ w) = visited c := by
          ext v
          simp only [visited, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases e : v = c.pos
          · rw [e, hself]; exact ⟨fun _ => Or.inr rfl, fun _ => Or.inl (by omega)⟩
          · rw [hne v e]
            constructor
            · rintro (h | rfl)
              · exact Or.inl h
              · exact Or.inl (by omega)
            · rintro (h | h)
              · exact Or.inl h
              · exact (e h).elim
        rw [this]
        have := h.moves; omega
      · by_cases hx : c.col c.pos = 0
        · refine Or.inr ⟨c.pos, u, hup.symm, ?_⟩
          show g c.pos = g u
          rw [hself, hne u hup]; exact hrep hx
        · have hgc : g = c.col := by
            funext v
            by_cases e : v = c.pos
            · rw [e, hself]; exact hkeep hx
            · exact hne v e
          show (∃ v, g v = 0) ∨ ∃ x y, x ≠ y ∧ g x = g y
          rw [hgc]; exact h.rep
    · rw [ha] at hd; cases hd

theorem dfsInv_run {w : GraphWorld} {ρ : ℕ → ViewAgent.Conf ℕ w} {T : ℕ}
    (hρ : dfs.1.IsRun w ρ T) : ∀ t ≤ T, ∃ s k, DfsInv w t (ρ t) s k := by
  intro t
  induction t with
  | zero => intro _; rw [hρ.1]; exact ⟨_, _, dfsInv_start w⟩
  | succ t ih =>
    intro ht
    obtain ⟨s, k, h⟩ := ih (by omega)
    exact h.step (hρ.2 t (by omega))

/-- **Every run of DepthFirstSearch has at most `2(n-1)` moves** (ours: the paper assumes that a run
ends and does not analyse the time). -/
theorem dfs_runsWithin (w : GraphWorld) : dfs.1.RunsWithin w (2 * (w.n - 1)) := by
  intro ρ T hρ
  obtain ⟨s, k, h⟩ := dfsInv_run hρ T le_rfl
  have h1 := h.moves
  have h2 := h.one
  have h3 : (visited (ρ T)).card ≤ w.n := (Finset.card_le_univ _).trans (by simp)
  omega

/-- **The end of a run of DepthFirstSearch**: the agent stops, at the start, and every node is
visited. -/
theorem DfsInv.at_end {w : GraphWorld} {t : ℕ} {c : ViewAgent.Conf ℕ w} {s : ℕ → Fin w.n} {k : ℕ}
    (h : DfsInv w t c s k) (hend : ¬ ∃ c', dfs.1.Step c c') :
    dfs.1.Stops c ∧ c.pos = w.start ∧ ∀ v, c.col v ≠ 0 ∨ v = c.pos := by
  have hend := (ViewAgent.no_step_iff _ _).1 hend
  have hblock : ∀ d, (dfs.1.act c).2 = .move d → d ∈ ViewAgent.nbrs c → False := by
    intro d h1 h2
    rcases hend with h | ⟨e, h3, h4⟩
    · rw [ViewAgent.Stops, h1] at h; cases h
    · rw [h1] at h3; cases h3; exact h4 h2
  rcases h.act with ⟨h0, ha⟩ | ⟨-, -, ha, hm, -⟩ | ⟨h0, hk, ha, hcase⟩
  · exact (hblock 0 (by rw [ha]) h0).elim
  · exact (hblock _ ha hm).elim
  · subst hk
    refine ⟨ha, h.top.symm.trans h.bot, fun v => ?_⟩
    have hreach := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (w.conn.preconnected c.pos v)
    rcases hcase with hM | hx
    · right
      rcases Relation.ReflTransGen.cases_head hreach with e | ⟨u, hu, -⟩
      · exact e.symm
      · have : c.col u ∈ ViewAgent.nbrs c := ViewAgent.mem_nbrs.2 ⟨u, hu, rfl⟩
        rw [hM] at this
        exact (Multiset.notMem_zero _ this).elim
    · left
      induction hreach with
      | refl => exact hx
      | @tail x y _ hxy ih =>
        rcases h.fin x ih with ⟨i, h1, h2, h3⟩ | ⟨h1, -⟩
        · obtain rfl : i = 1 := by omega
          rw [h.top] at h3
          subst h3
          exact fun e => h0 (ViewAgent.mem_nbrs.2 ⟨y, hxy, e⟩)
        · exact h1 y hxy

/-- DepthFirstSearch is correct on every graph. -/
theorem dfs_explores (w : GraphWorld) : dfs.1.ExploresReturn w := by
  refine ⟨(dfs_runsWithin w).no_infinite, fun ρ T hρ hend => ?_⟩
  obtain ⟨s, k, h⟩ := dfsInv_run hρ T le_rfl
  obtain ⟨h1, h2, h3⟩ := h.at_end hend
  refine ⟨h1, h2, fun v => ?_⟩
  rcases h3 v with h | rfl
  · exact visited_of_coloured hρ v T le_rfl h
  · exact ⟨T, le_rfl, rfl⟩

/-- DepthFirstSearch uses at most `n` colours, `0` included. -/
theorem dfs_used_le (w : GraphWorld) : used dfs.1 w ≤ w.n := by
  obtain ⟨ρ, T, hρ, hk⟩ := (used_isGreatest dfs.1 w).1
  rw [hk]
  obtain ⟨s, k, h⟩ := dfsInv_run hρ T le_rfl
  have hle : (Finset.univ.image (ρ T).col).card ≤ w.n := Finset.card_image_le.trans (by simp)
  rcases h.rep with ⟨v, hv⟩ | ⟨u, v, huv, e⟩
  · rw [palette, Finset.insert_eq_of_mem (Finset.mem_image.2 ⟨v, Finset.mem_univ _, hv⟩)]
    exact hle
  · refine (Finset.card_insert_le _ _).trans ?_
    have hlt : (Finset.univ.image (ρ T).col).card ≠ (Finset.univ : Finset (Fin w.n)).card :=
      fun hc => huv (Finset.card_image_iff.1 hc (Finset.mem_coe.2 (Finset.mem_univ _))
        (Finset.mem_coe.2 (Finset.mem_univ _)) e)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    omega

/-! ## The view on a numbered graph, and one move of the adversary -/

variable {a : ViewAgent ℕ}

/-- The view depends on the colours of the neighbours only. -/
theorem view_congr (G : NumGraph) {g g' : ℕ → ℕ} {p : ℕ}
    (h : ∀ u, u < G.N → G.Adj p u → g u = g' u) : G.view g p = G.view g' p := by
  classical
  refine Multiset.map_congr rfl fun u hu => ?_
  have := Finset.mem_filter.1 (Finset.mem_val.symm ▸ hu)
  exact h u (Finset.mem_range.1 this.1) this.2

/-- the view with two neighbours -/
theorem view_two (G : NumGraph) (g : ℕ → ℕ) {p : ℕ} (u v : ℕ) (huv : u ≠ v)
    (h : ∀ z, (z < G.N ∧ G.Adj p z) ↔ z = u ∨ z = v) :
    G.view g p = (([g u, g v] : List ℕ) : Multiset ℕ) :=
  G.view_eq g [u, v] (by simpa using huv) (fun z => by rw [h z]; simp)

/-- the view with three neighbours -/
theorem view_three (G : NumGraph) (g : ℕ → ℕ) {p : ℕ} (u v x : ℕ) (huv : u ≠ v) (hux : u ≠ x)
    (hvx : v ≠ x) (h : ∀ z, (z < G.N ∧ G.Adj p z) ↔ z = u ∨ z = v ∨ z = x) :
    G.view g p = (([g u, g v, g x] : List ℕ) : Multiset ℕ) :=
  G.view_eq g [u, v, x] (by simp [huv, hux, hvx]) (fun z => by rw [h z]; simp)

theorem canGo_mk {G : NumGraph} {p q : ℕ} {g : ℕ → ℕ} {H : Set ℕ} (h1 : q < G.N)
    (h2 : G.Adj p q) (h3 : (a.rule (g p) (G.view g p)).2 = .move (g q)) :
    G.CanGo a ⟨p, g, H⟩ q := ⟨h1, h2, h3⟩

/-- One move of the adversary, with the new colouring spelt out. -/
theorem reach_next (h0 : a.init = 0) (honce : a.Once) {G : NumGraph} {p q : ℕ} {g : ℕ → ℕ}
    {H : Set ℕ} (hr : G.Reach a ⟨p, g, H⟩) (hq : G.CanGo a ⟨p, g, H⟩ q) :
    ∃ g', G.Reach a ⟨q, g', insert q H⟩ ∧ g' p = (a.rule (g p) (G.view g p)).1 ∧
      (∀ u, u ≠ p → g' u = g u) ∧ (g p ≠ 0 → g' p = g p) :=
  ⟨_, hr.next hq, Function.update_self _ _ _, fun _ hu => Function.update_of_ne hu _ _,
    fun hg => (Function.update_self _ _ _).trans (honce _ _ (h0 ▸ hg))⟩

/-- A run that gives different colours to all nodes uses as many colours as there are nodes. -/
theorem le_used_of_reach {a : ViewAgent ℕ} {G : NumGraph} {x : NumGraph.St ℕ} (hr : G.Reach a x)
    (hx : ∀ u < G.N, ∀ v < G.N, x.col u = x.col v → u = v) : G.N ≤ used a G.world := by
  obtain ⟨ρ, T, hρ, hT, -⟩ := hr.run
  refine le_trans ?_ (le_csSup ⟨_, usedSet_le a G.world⟩ ⟨ρ, T, hρ, rfl⟩)
  have hinj : Function.Injective (ρ T).col := by
    rw [hT]
    exact fun u v e => Fin.ext (hx u.1 u.2 v.1 v.2 e)
  refine le_trans ?_ (Finset.card_le_card (Finset.subset_insert _ _))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  exact (Fintype.card_fin G.N).ge

/-! ## The agent with two colours -/

/-- the rule of an agent with two colours: colour with `1`, go to an uncoloured neighbour if there is
one, come back from a node without one, and otherwise stop -/
def starRule (c : ℕ) (M : Multiset ℕ) : ℕ × ViewAct ℕ :=
  (if c = 0 then 1 else c, if 0 ∈ M then .move 0 else if c = 0 then .move 1 else .stop)

/-- the agent of `starRule` -/
def starAgent : UniformAgent := ⟨⟨0, starRule⟩, rfl,
  fun c M hc => by have hc : c ≠ 0 := hc; simp [starRule, hc],
  fun c M => by simp only [starRule]; split_ifs <;> simp⟩

/-- it writes no colour but `1` -/
theorem star_colours (w : GraphWorld) {ρ : ℕ → ViewAgent.Conf ℕ w} {T : ℕ}
    (h : starAgent.1.IsRun w ρ T) : ∀ t ≤ T, ∀ v, (ρ t).col v ≤ 1 := by
  intro t
  induction t with
  | zero => intro _ v; rw [h.1]; exact Nat.zero_le _
  | succ t ih =>
    intro ht v
    have hs := h.2 t (by omega)
    have ih := ih (by omega)
    have key : Function.update (ρ t).col (ρ t).pos (starAgent.1.act (ρ t)).1 v ≤ 1 := by
      by_cases hv : v = (ρ t).pos
      · subst hv
        rw [Function.update_self]
        have := ih (ρ t).pos
        show (if (ρ t).col (ρ t).pos = 0 then 1 else (ρ t).col (ρ t).pos) ≤ 1
        split_ifs <;> omega
      · rw [Function.update_of_ne hv]; exact ih v
    generalize ρ (t + 1) = c' at hs
    cases hs with
    | move _ _ _ => exact key
    | stay _ => exact key

/-- it uses at most two colours, `0` included -/
theorem star_used_le (w : GraphWorld) : used starAgent.1 w ≤ 2 := by
  obtain ⟨ρ, T, h, hk⟩ := (used_isGreatest starAgent.1 w).1
  rw [hk]
  calc (palette (ρ T)).card ≤ ({0, 1} : Finset ℕ).card := Finset.card_le_card fun x hx => by
        rcases Finset.mem_insert.1 hx with h' | h'
        · simp [h']
        · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h'
          have := star_colours w h T le_rfl v
          simp; omega
    _ = 2 := rfl

end Once

end MobilityMatters.Survey.ExplorationRecolourable
