module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.BipartiteAlgo

@[expose] public section

/-!
# Collision-free exploration of bipartite graphs: the dart phase

Hub task 493 (split), lemma file of the family `collision-free-exploration`, for the row
`obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0` ([Das2025Collisionfree]
§2.3, Theorem 2.3, p. 30: both agents run ExploreUniversal(n) from adjacent nodes in the same
rounds). The algorithm `BipartiteAlgo.bipAlgo` is in `Lemmas/BipartiteAlgo.lean`; this file
shows that two agents synchronised in one round on adjacent nodes follow the dart word
`word n` letter by letter, never share a node, visit every node, and stop together.

| Source | Lean declaration | Status |
| --- | --- | --- |
| Das2025Collisionfree, Thm 2.3, phase 3, pp. 29-31 | `dart_phase` | PROVED (CONDITIONAL: the stated adjacent-node `Synced` hypotheses) |
| Same phase, execution of ExploreUniversal(n) | `synced_dart_prefix`, `synced_dart_run` | PROVED from `Synced` and a valid initial port |
| Fixed `dartAct` rule | `dartAt_succ`, `dartAt_stop` | PROVED |

The protocol represents the universal exploration sequence by cross and turn letters:
a cross moves both agents, while a turn keeps both on their nodes and changes their ports.
Thus the two bipartition colours remain different even in turn rounds. The bound here is
exactly the word length plus its final stop round; polynomial length is supplied by
`word_spec`, not by a new counting argument. Placement and reaching `Synced` are the
separate tasks 503 and 504; this phase does not use their unproved statements.

-/

namespace MobilityMatters.Survey.CollisionFreeExploration.BipartiteAlgo

open MobilityMatters.Assemble.CollisionFree

/-- The actual run is ready to execute letter `k` from dart `x`: awake, active, on the
correct node, with the port recovered from memory or the entry port and the matching action. -/
def DartAt (w : CFInstance) (i : Fin w.k) (r k : ℕ) (x : Fin w.g.n × ℕ) : Prop :=
  w.wake i ≤ r ∧ (run ax bipAlgo w r i).stopped = false ∧
    pos ax bipAlgo w r i = x.1 ∧ ∃ e : Option ℕ,
      e.getD ((run ax bipAlgo w r i).entry.getD 0) = x.2 ∧
      machine (word w.g.n) w.g.n ((run ax bipAlgo w r i).hist ++
        [viewAt ax bipAlgo w (pos ax bipAlgo w r) i (run ax bipAlgo w r i).entry]) =
      dartAct (word w.g.n) k e
        (viewAt ax bipAlgo w (pos ax bipAlgo w r) i (run ax bipAlgo w r i).entry)

/-- One engine round executes exactly one valid cross or turn and records the next port. -/
theorem dartAt_succ (w : CFInstance) (i : Fin w.k) (r k : ℕ) (x : Fin w.g.n × ℕ)
    (h : DartAt w i r k x) (hx : x.2 < w.g.deg x.1)
    (c : Option ℕ) (hc : (word w.g.n)[k]? = some c) :
    DartAt w i (r + 1) (k + 1) (DartUXS.dartStep w.g c x) := by
  obtain ⟨ha, hs, hp, e, he, hm⟩ := h
  have hr := run_succ_of_awake ax bipAlgo w r i ha hs
  have hact : bipAlgo.act (know ax w i) ((run ax bipAlgo w r i).hist ++
      [viewAt ax bipAlgo w (pos ax bipAlgo w r) i (run ax bipAlgo w r i).entry]) =
      (dartAct (word w.g.n) k e
        (viewAt ax bipAlgo w (pos ax bipAlgo w r) i (run ax bipAlgo w r i).entry)).2 := by
    change (machine (word w.g.n) w.g.n _).2 = _
    rw [hm]
  rw [hact] at hr
  have hpos : (run ax bipAlgo w r i).pos = x.1 := hp
  have ve : (viewAt ax bipAlgo w (pos ax bipAlgo w r) i
      (run ax bipAlgo w r i).entry).entry = (run ax bipAlgo w r i).entry := rfl
  have vd : (viewAt ax bipAlgo w (pos ax bipAlgo w r) i
      (run ax bipAlgo w r i).entry).deg = w.g.deg (pos ax bipAlgo w r i) := rfl
  cases c with
  | none =>
    simp only [dartAct, hc, ve, he] at hr
    have hh : (machine (word w.g.n) w.g.n (run ax bipAlgo w (r + 1) i).hist).1 =
        Mem.dart (k + 1) none := by
      rw [hr]
      simp only [applyAct]
      rw [hm]
      simp only [dartAct, hc]
    refine ⟨by omega, ?_, ?_, none, ?_, ?_⟩
    · rw [hr]; rfl
    · change (run ax bipAlgo w (r+1) i).pos = _
      rw [hr]
      simp only [applyAct, CFGraph.after, hpos, DartUXS.dartStep, hx, ↓reduceIte] 
    · rw [hr]
      simp only [Option.getD_none, applyAct, hpos, hx, ↓reduceIte, Option.getD_some,
        DartUXS.dartStep]
    · rw [machine_snoc, hh]; rfl
  | some a =>
    simp only [dartAct, hc, ve, he] at hr
    have hh : (machine (word w.g.n) w.g.n (run ax bipAlgo w (r + 1) i).hist).1 =
        Mem.dart (k + 1) (some ((a + w.g.deg x.1 - x.2) % w.g.deg x.1)) := by
      rw [hr]
      simp only [applyAct]
      rw [hm]
      simp only [dartAct, hc, ve, vd, he, hp]
    refine ⟨by omega, ?_, ?_, some ((a + w.g.deg x.1 - x.2) % w.g.deg x.1), ?_, ?_⟩
    · rw [hr]; rfl
    · change (run ax bipAlgo w (r+1) i).pos = _
      rw [hr]
      simp only [applyAct, hpos, DartUXS.dartStep, hx, ↓reduceIte]
    · simp only [Option.getD_some, DartUXS.dartStep, hx, ↓reduceIte]
    · rw [machine_snoc, hh]; rfl

/-- Appending letters continues the same dart walk. -/
theorem dartWalk_append (g : CFGraph) (xs ys : List (Option ℕ)) (x : Fin g.n × ℕ) :
    DartUXS.dartWalk g (xs ++ ys) x = DartUXS.dartWalk g ys (DartUXS.dartWalk g xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, DartUXS.dartWalk, ih]

/-- A synchronised agent follows every prefix, with a valid current port. -/
theorem synced_dart_prefix (w : CFInstance) (hg : w.g.PortsOk) (t : ℕ) (i : Fin w.k)
    (hs : Synced w t i) (hd : 0 < w.g.deg (pos ax bipAlgo w t i)) :
    ∀ s, s ≤ (word w.g.n).length →
      let x := DartUXS.dartWalk w.g ((word w.g.n).take s) (pos ax bipAlgo w t i, 0)
      x.2 < w.g.deg x.1 ∧ DartAt w i (t + s) s x := by
  intro s
  induction s with
  | zero =>
    intro _
    simp only [List.take_zero, DartUXS.dartWalk, Nat.add_zero]
    exact ⟨hd, hs.1, hs.2.1, rfl, some 0, rfl, hs.2.2⟩
  | succ s ih =>
    intro hle
    obtain ⟨hv, ha⟩ := ih (by omega)
    have hlt : s < (word w.g.n).length := by omega
    have hstep := dartAt_succ w i (t + s) s _ ha hv (word w.g.n)[s]
      (List.getElem?_eq_getElem hlt)
    have hvalid := (DartUXS.dartStep_valid w.g hg (word w.g.n)[s] _ hv).1
    simpa only [List.take_succ_eq_append_getElem hlt, dartWalk_append,
      DartUXS.dartWalk, Nat.add_assoc] using And.intro hvalid hstep

/-- When the word is exhausted the next round stops the agent without moving it. -/
theorem dartAt_stop (w : CFInstance) (i : Fin w.k) (r k : ℕ) (x : Fin w.g.n × ℕ)
    (h : DartAt w i r k x) (hk : (word w.g.n)[k]? = none) :
    (run ax bipAlgo w (r + 1) i).stopped = true ∧ pos ax bipAlgo w (r + 1) i = x.1 := by
  obtain ⟨ha, hs, hp, e, _, hm⟩ := h
  have hr := run_succ_of_awake ax bipAlgo w r i ha hs
  have hact : bipAlgo.act (know ax w i) ((run ax bipAlgo w r i).hist ++
      [viewAt ax bipAlgo w (pos ax bipAlgo w r) i (run ax bipAlgo w r i).entry]) = .stop := by
    change (machine (word w.g.n) w.g.n _).2 = _
    rw [hm]
    simp only [dartAct, hk]
  rw [hact] at hr
  constructor
  · rw [hr]; rfl
  · change (run ax bipAlgo w (r + 1) i).pos = _
    rw [hr]
    exact hp

/-- The engine positions agree with all dart prefixes, including after termination. -/
theorem synced_dart_run (w : CFInstance) (hg : w.g.PortsOk) (t : ℕ) (i : Fin w.k)
    (hs : Synced w t i) (hd : 0 < w.g.deg (pos ax bipAlgo w t i)) :
    (∀ s, pos ax bipAlgo w (t + s) i =
      (DartUXS.dartWalk w.g ((word w.g.n).take s) (pos ax bipAlgo w t i, 0)).1) ∧
    (run ax bipAlgo w (t + (word w.g.n).length + 1) i).stopped = true := by
  have hp := synced_dart_prefix w hg t i hs hd
  have hf := dartAt_stop w i (t + (word w.g.n).length) (word w.g.n).length _
    (hp _ le_rfl).2 (List.getElem?_eq_none le_rfl)
  refine ⟨?_, hf.1⟩
  intro s
  by_cases hle : s ≤ (word w.g.n).length
  · exact (hp s hle).2.2.2.1
  · have he : t + s = t + (word w.g.n).length + 1 + (s - ((word w.g.n).length + 1)) := by omega
    have hr := run_add_of_stopped ax bipAlgo w _ i hf.1 (s - ((word w.g.n).length + 1))
    have hpos : pos ax bipAlgo w (t + s) i =
        pos ax bipAlgo w (t + (word w.g.n).length + 1) i := by
      unfold pos
      rw [he, hr]
    rw [hpos, hf.2]
    rw [List.take_of_length_le (by omega : (word w.g.n).length ≤ s), List.take_length]

/-- **The dart phase**: two agents synchronised in round `t` on adjacent nodes follow the dart
word `word n` in the same rounds; they never share a node from round `t` on (the two walks stay
on the two sides of the bipartition, `DartUXS.dartWalk_apart`), every node is visited (the
word is universal, `word_spec`), and both have stopped `|word n| + 1` rounds after `t`. -/
theorem dart_phase (w : CFInstance) (hw : WellFormed ax w) (a b : Fin w.k) (hab : a ≠ b)
    (t : ℕ) (hadj : ∃ p, p < w.g.deg (pos ax bipAlgo w t a) ∧
        w.g.nbr (pos ax bipAlgo w t a) p = pos ax bipAlgo w t b)
    (hs : ∀ i, Synced w t i) :
    (∀ s, ∀ i j : Fin w.k, i ≠ j → pos ax bipAlgo w (t + s) i ≠ pos ax bipAlgo w (t + s) j) ∧
      (∀ v : Fin w.g.n, ∃ s i, pos ax bipAlgo w (t + s) i = v) ∧
      ∀ i, (run ax bipAlgo w (t + (word w.g.n).length + 1) i).stopped = true := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have cases_agent : ∀ i : Fin w.k, i = a ∨ i = b := by
    intro i
    by_cases hi : i = a
    · exact Or.inl hi
    · right
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      have hii := i.isLt
      have hia : i.val ≠ a.val := fun h => hi (Fin.ext h)
      have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
      omega
  obtain ⟨p, hp, he⟩ := hadj
  have hda : 0 < w.g.deg (pos ax bipAlgo w t a) := by omega
  have hdb : 0 < w.g.deg (pos ax bipAlgo w t b) := by
    have h := (hw.1.1 _ _ hp).1
    rw [he] at h
    omega
  have hd : ∀ i, 0 < w.g.deg (pos ax bipAlgo w t i) := by
    intro i
    rcases cases_agent i with rfl | rfl
    · exact hda
    · exact hdb
  have hr := fun i => synced_dart_run w hw.1 t i (hs i) (hd i)
  obtain ⟨col, hcol⟩ := hw.2.2.2.2.2.2
  have habcol : col (pos ax bipAlgo w t a) ≠ col (pos ax bipAlgo w t b) := by
    rw [← he]
    exact (hcol _ _ hp).symm
  have hcols : ∀ i j : Fin w.k, i ≠ j →
      col (pos ax bipAlgo w t i) ≠ col (pos ax bipAlgo w t j) := by
    intro i j hij
    rcases cases_agent i with rfl | rfl <;> rcases cases_agent j with rfl | rfl
    · exact False.elim (hij rfl)
    · exact habcol
    · exact habcol.symm
    · exact False.elim (hij rfl)
  refine ⟨?_, ?_, fun i => (hr i).2⟩
  · intro s i j hij
    rw [(hr i).1 s, (hr j).1 s]
    exact DartUXS.dartWalk_apart w.g hw.1 col hcol (word w.g.n)
      (pos ax bipAlgo w t i, 0) (pos ax bipAlgo w t j, 0) (hd i) (hd j) (hcols i j hij) s
  · intro v
    obtain ⟨_, _, _, hu⟩ := word_spec
    obtain ⟨s, _, hv⟩ := hu w.g hw.1 hw.2.1 (pos ax bipAlgo w t a) v
    exact ⟨s, a, ((hr a).1 s).trans hv⟩


end MobilityMatters.Survey.CollisionFreeExploration.BipartiteAlgo
