module

public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentRanks
public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentPotential

@[expose] public section

/-!
# Trace accounting: late stages delay every agent

Item 6 of the dependency table of `proof/silent-tree-lower-design.md` (§3.5, §4.5).

* `probe_delay`: if a stage is late for a label (the continued child has dummy rank at least
  `q`) and the agent of that label reaches the continued child by the deadline, then it spends
  at least `k` rounds between its first arrivals at the stage's main node and at the continued
  child (in fact `2q + 1 = k + 2`, `probe_delay_strong`).  The dummy run of the prefix and the
  actual run coincide until that arrival (`dummyPos_eq_hardPos`), so the `q` slots ranked
  earlier were actually visited before; they are leaves, and visiting `q` distinct leaves of a
  node costs two rounds each (`gap_card`).
* `no_lastMain_before_deadline`: if every label has at least `s` late stages, no agent reaches
  the last main node through the deadline `k s · s - 1`: the first arrivals at the main nodes
  are strictly increasing, and the late stages alone add up to `k · s`.
* `misses_before`: so in the canonical execution of the actual model on the hard instance
  the team has not covered the tree at any round `t < k · s`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeSilentDelay

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentAdversary
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentHardTree
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentRanks
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentPotential

/-- The walk `pos` is at `v` at the round `t`, for the first time. -/
def FirstAt {V : Type} (pos : ℕ → V) (v : V) (t : ℕ) : Prop :=
  pos t = v ∧ ∀ r < t, pos r ≠ v

/-- The isolated position of the agent of label `i` on the completed tree of `σ`. -/
noncomputable def hardPos (u : GraphUniformProgram) (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (i : Fin (k s)) (t : ℕ) : Node s :=
  (soloRun (u := u) (hardGraph s σ hs) (hardLab s) (root s) i.val t).1.1

/-- The isolated position `hardPos` is the first component of the local run on the port data `asLocalPorts` of the completed tree (via `localRun_asLocalPorts`); used by `dummyPos_eq_hardPos`. -/
theorem hardPos_eq_local (u : GraphUniformProgram) (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (i : Fin (k s)) (t : ℕ) :
    hardPos u s σ hs i t =
      (localRun (u := u) (asLocalPorts (hardGraph s σ hs) (hardLab s)) (root s) i.val t).1.1 := by
  rw [localRun_asLocalPorts]; rfl

/-- At round `0` the isolated agent is at the root; used in `no_lastMain_before_deadline` and `probe_delay_strong`. -/
theorem hardPos_zero (u : GraphUniformProgram) (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (i : Fin (k s)) : hardPos u s σ hs i 0 = root s := rfl

/-- In one round the isolated agent stays or moves through one port of `hardNbr`; used in `probe_delay_strong` and `no_lastMain_before_deadline`. -/
theorem hardPos_step (u : GraphUniformProgram) (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (i : Fin (k s)) (t : ℕ) :
    hardPos u s σ hs i (t+1) = hardPos u s σ hs i t ∨
      ∃ p, hardPos u s σ hs i (t+1) = hardNbr s σ hs (hardPos u s σ hs i t) p := by
  simp only [hardPos_eq_local]
  exact localRun_succ_pos _ _ _ _

/-- **The prefix lemma.**  Until the agent first arrives at the continued child of the stage
`j`, its run on the dummy of the prefix `σ|j` equals its run on the completed tree. -/
theorem dummyPos_eq_hardPos (u : GraphUniformProgram) (s : ℕ) (hs : 1 ≤ s) (σ : Word s)
    (j : Fin (m s)) (i : Fin (k s)) (t : ℕ)
    (havoid : ∀ r < t, hardPos u s σ hs i r ≠ mainAfter s σ j) :
    dummyPos u s ((List.ofFn σ).take j.val) i t = hardPos u s σ hs i t := by
  have hlen := length_take_ofFn s σ j
  have h := localRun_eq_of_match (u := u) (frontierPorts s ((List.ofFn σ).take j.val) hs)
    (asLocalPorts (hardGraph s σ hs) (hardLab s)) (root s) (mainAfter s σ j) i.val
    (fun v => level s v ≤ j.val + 1) (by rw [level_root]; omega)
    (fun v p hv => by
      have := frontierPorts_closed s _ hs (by rw [hlen]; exact j.isLt) v p
        (by rw [hlen]; exact hv)
      rw [hlen] at this; exact this)
    (fun v hv hz => frontierPorts_match s hs σ j v hv hz) t
    (fun r hr => by rw [← hardPos_eq_local]; exact havoid r hr)
  unfold dummyPos
  rw [dite_eq_left hs, h, hardPos_eq_local]

/-- The frontier slot `c` of the prefix `(List.ofFn σ).take j` is the slot child `(j, c)`; used in `probe_delay_strong`. -/
theorem frontier_take (s : ℕ) (σ : Word s) (j : Fin (m s)) (c : Choice s) :
    TreeSilentRanks.frontier s ((List.ofFn σ).take j.val) c = Sum.inr (Sum.inl (j, c)) := by
  have hlen := length_take_ofFn s σ j
  unfold TreeSilentRanks.frontier
  rw [dite_eq_left (by rw [hlen]; exact j.isLt)]
  congr 3
  exact Fin.ext hlen

/-- **Leaf excursions cost two rounds each.**  Times strictly after `a`, at least two
before `b`, and pairwise at least two apart are at most `(b - a - 1) / 2` in number. -/
theorem gap_card (T : Finset ℕ) (a b : ℕ) (hlo : ∀ x ∈ T, a < x) (hhi : ∀ x ∈ T, x + 2 ≤ b)
    (hgap : ∀ x ∈ T, ∀ y ∈ T, x < y → x + 2 ≤ y) : T.card ≤ (b - a - 1) / 2 := by
  have h := Finset.card_le_card_of_injOn (fun x => (x - a - 1) / 2)
    (t := Finset.range ((b - a - 1) / 2))
    (fun x hx => by
      have h1 := hlo x hx
      have h2 := hhi x hx
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun x hx y hy hxy => by
      simp only at hxy
      rcases lt_trichotomy x y with h | h | h
      · have := hgap x hx y hy h; have := hlo x hx; omega
      · exact h
      · have := hgap y hy x hx h; have := hlo y hy; omega)
  simpa using h

/-- **The charging lemma, strong form**: a late stage costs at least `2q + 1` rounds between
the first arrival at its main node and the first arrival at its continued child. -/
theorem probe_delay_strong (u : GraphUniformProgram) (s : ℕ) (hs : 1 ≤ s)
    (σ : Word s) (j : Fin (m s)) (i : Fin (k s)) (τ τ' : ℕ)
    (hfirst : FirstAt (hardPos u s σ hs i) (mainBefore s σ j) τ)
    (hnext : FirstAt (hardPos u s σ hs i) (mainAfter s σ j) τ')
    (hbound : τ' ≤ deadline s)
    (hlate : q s ≤ (probeRanks u s ((List.ofFn σ).take j.val) i (σ j)).val) :
    τ + 2 * q s + 1 ≤ τ' := by
  classical
  set p := (List.ofFn σ).take j.val with hp
  set pos := hardPos u s σ hs i with hpos
  have hlen : p.length = j.val := length_take_ofFn s σ j
  have hlenm : p.length < m s := by rw [hlen]; exact j.isLt
  have hfront : ∀ c, TreeSilentRanks.frontier s p c = Sum.inr (Sum.inl (j, c)) :=
    frontier_take s σ j
  -- the dummy run and the actual run agree up to the arrival at the continued child
  have hdum : ∀ r ≤ τ', dummyPos u s p i r = pos r := fun r hr =>
    dummyPos_eq_hardPos u s hs σ j i r (fun r' hr' => hnext.2 r' (by omega))
  -- the continued child is seen by the dummy no later than `τ'`
  have hz : dummyFirst u s p i (σ j) ≤ τ' := by
    apply dummyFirst_le_of_visit u s p i (σ j) τ' hlenm hbound
    rw [hdum τ' le_rfl, hfront]; exact hnext.1
  have hseen : dummyFirst u s p i (σ j) ≤ deadline s := hz.trans hbound
  have hpred := probeRanks_predecessors u s p i (σ j) hseen hlate
  set A := Finset.univ.filter fun c' : Choice s =>
    dummyFirst u s p i c' < dummyFirst u s p i (σ j) with hA
  -- every slot ranked earlier is a side leaf, actually visited at its dummy first-visit time
  have hvisit : ∀ c' ∈ A, c' ≠ σ j ∧ dummyFirst u s p i c' < τ' ∧
      pos (dummyFirst u s p i c') = Sum.inr (Sum.inl (j, c')) := by
    intro c' hc'
    have hlt : dummyFirst u s p i c' < dummyFirst u s p i (σ j) := (Finset.mem_filter.mp hc').2
    refine ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, by omega, ?_⟩
    rw [← hdum _ (by omega), dummyFirst_spec u s p i c' (by omega), hfront]
  set T := A.image (dummyFirst u s p i) with hT
  have hinj : Set.InjOn (dummyFirst u s p i) ↑A := by
    intro c₁ h₁ c₂ h₂ he
    have v1 := (hvisit c₁ h₁).2.2
    have v2 := (hvisit c₂ h₂).2.2
    rw [he, v2] at v1
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at v1
    exact v1.symm
  have hcard : T.card = A.card := Finset.card_image_of_injOn hinj
  have hstep : ∀ t, pos (t+1) = pos t ∨ ∃ p, pos (t+1) = hardNbr s σ hs (pos t) p :=
    hardPos_step u s σ hs i
  have h0 : ∀ c', ¬ (fun y => y = (Sum.inr (Sum.inl (j, c')) : Node s)) (pos 0) := by
    intro c' h
    simp only [hpos, hardPos_zero, root] at h
    cases h
  have hmb_ne : ∀ c', mainBefore s σ j ≠ Sum.inr (Sum.inl (j, c')) := by
    intro c' h
    have hl := congrArg (level s) h
    rw [level_mainBefore] at hl
    change j.val = j.val + 1 at hl
    omega
  -- after a side leaf, the next position is the leaf or its parent
  have hnextleaf : ∀ c', c' ≠ σ j → ∀ x, pos x = Sum.inr (Sum.inl (j, c')) →
      pos (x+1) = Sum.inr (Sum.inl (j, c')) ∨ pos (x+1) = mainBefore s σ j := by
    intro c' hc' x hx
    rcases hstep x with h | ⟨p', h⟩
    · left; rw [h, hx]
    · rw [h, hx]; exact leaf_nbr s σ hs j c' hc' p'
  have hTmem : ∀ x ∈ T, ∃ c' ∈ A, dummyFirst u s p i c' = x := by
    intro x hx
    exact Finset.mem_image.mp hx
  have hlo : ∀ x ∈ T, τ < x := by
    intro x hx
    obtain ⟨c', hc', rfl⟩ := hTmem x hx
    obtain ⟨hne, -, hv⟩ := hvisit c' hc'
    by_contra hle
    have hle := Nat.le_of_not_lt hle
    obtain ⟨t'', ht'', he⟩ := enter_through (hardNbr s σ hs) pos hstep
      (fun y => y = Sum.inr (Sum.inl (j, c'))) (fun y => y = mainBefore s σ j) (h0 c')
      (fun w p' hw hx => leaf_entry s σ hs j c' hne w p' hw hx) _ hv
    exact hfirst.2 t'' (by omega) he
  have hhi : ∀ x ∈ T, x + 2 ≤ τ' := by
    intro x hx
    obtain ⟨c', hc', rfl⟩ := hTmem x hx
    obtain ⟨hne, hlt, hv⟩ := hvisit c' hc'
    by_contra hcon
    have he : dummyFirst u s p i c' + 1 = τ' := by omega
    rcases hnextleaf c' hne _ hv with h | h
    · rw [he, hnext.1] at h
      simp only [mainAfter, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
      exact hne h.symm
    · rw [he, hnext.1] at h
      have hl := congrArg (level s) h
      rw [level_mainAfter, level_mainBefore] at hl
      omega
  have hgap : ∀ x ∈ T, ∀ y ∈ T, x < y → x + 2 ≤ y := by
    intro x hx y hy hxy
    obtain ⟨c₁, h₁, rfl⟩ := hTmem x hx
    obtain ⟨c₂, h₂, rfl⟩ := hTmem y hy
    obtain ⟨hne1, -, hv1⟩ := hvisit c₁ h₁
    obtain ⟨-, -, hv2⟩ := hvisit c₂ h₂
    by_contra hcon
    have he : dummyFirst u s p i c₁ + 1 = dummyFirst u s p i c₂ := by omega
    rcases hnextleaf c₁ hne1 _ hv1 with h | h
    · rw [he, hv2] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
      subst h
      omega
    · rw [he, hv2] at h
      exact hmb_ne c₂ h.symm
  have hc := gap_card T τ τ' hlo hhi hgap
  have hq : 1 ≤ q s := by simp [q]
  omega

/-- **The charging lemma** (design §4.5): a late stage reached by the deadline costs at
least `k` rounds. -/
theorem probe_delay (u : GraphUniformProgram) (s : ℕ) (hs : 1 ≤ s)
    (σ : Word s) (j : Fin (m s)) (i : Fin (k s)) (τ τ' : ℕ)
    (hfirst : FirstAt (hardPos u s σ hs i) (mainBefore s σ j) τ)
    (hnext : FirstAt (hardPos u s σ hs i) (mainAfter s σ j) τ')
    (hbound : τ' ≤ deadline s)
    (hlate : q s ≤ (probeRanks u s ((List.ofFn σ).take j.val) i (σ j)).val) :
    k s ≤ τ' - τ := by
  have h := probe_delay_strong u s hs σ j i τ τ' hfirst hnext hbound hlate
  have hk : k s = 2 * q s - 1 := by simp only [k, q]; omega
  omega

/-! ## The main branch -/

/-- The main node at level `j` (`v_j` of the design), for `j ≤ m`. -/
def mainNode (s : ℕ) (σ : Word s) (j : ℕ) : Node s :=
  if j = 0 then root s
  else if h' : j - 1 < m s then mainAfter s σ ⟨j - 1, h'⟩ else root s

/-- The main node at level `j.val` is the stage's node `mainBefore` (the parent of its continued child); used in `no_lastMain_before_deadline`. -/
theorem mainNode_before (s : ℕ) (σ : Word s) (j : Fin (m s)) :
    mainNode s σ j.val = mainBefore s σ j := by
  unfold mainNode mainBefore
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj, dite_eq_left hj]
  · rw [ite_eq_right hj, dite_eq_right hj, dite_eq_left (by omega)]
    rfl

/-- The main node at level `j.val + 1` is the continued child `mainAfter` of stage `j`; used in `no_lastMain_before_deadline`. -/
theorem mainNode_after (s : ℕ) (σ : Word s) (j : Fin (m s)) :
    mainNode s σ (j.val + 1) = mainAfter s σ j := by
  unfold mainNode
  rw [ite_eq_right (by omega), dite_eq_left (by simp only [Nat.add_sub_cancel]; exact j.isLt)]
  rfl

/-- For `1 ≤ s`, the last main node `lastMain` is the main node at level `m s`; used in `no_lastMain_before_deadline`. -/
theorem lastMain_eq (s : ℕ) (σ : Word s) (hs : 1 ≤ s) :
    lastMain s σ hs = mainNode s σ (m s) := by
  have hm : 0 < m s := by simp [m]; omega
  have h := mainNode_after s σ ⟨m s - 1, by omega⟩
  simp only [Nat.sub_add_cancel hm] at h
  rw [h]
  rfl

/-- **No agent reaches the last main node through the deadline**, when every label has at
least `s` late stages. -/
theorem no_lastMain_before_deadline (u : GraphUniformProgram)
    (s : ℕ) (hs : 8 ≤ s) (hs1 : 1 ≤ s) (σ : Word s)
    (hlate : ∀ i, s ≤ lateCount (q s) (probeRanks u s) σ i) :
    ∀ (i : Fin (k s)) (t : ℕ), t ≤ deadline s →
      hardPos u s σ hs1 i t ≠ lastMain s σ hs1 := by
  classical
  intro i t ht hlast
  set pos := hardPos u s σ hs1 i with hpos
  have hstep : ∀ t, pos (t+1) = pos t ∨ ∃ p, pos (t+1) = hardNbr s σ hs1 (pos t) p :=
    hardPos_step u s σ hs1 i
  have hm : 0 < m s := by simp [m]; omega
  -- a first arrival at `v_{j+1}` comes after an arrival at `v_j`
  have hback : ∀ (jj : Fin (m s)) (t' : ℕ), pos t' = mainAfter s σ jj →
      ∃ t'' < t', pos t'' = mainBefore s σ jj := by
    intro jj t' hv
    exact enter_through (hardNbr s σ hs1) pos hstep (Below s σ jj)
      (fun y => y = mainBefore s σ jj) (root_not_below s σ jj)
      (fun w p hw hx => subtree_entry s σ hs1 jj w p hw hx) t' (Or.inl hv)
  -- every main node is reached by the round `t`
  have hreach : ∀ d, d ≤ m s → ∃ t' ≤ t, pos t' = mainNode s σ (m s - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨t, le_rfl, ?_⟩
      rw [Nat.sub_zero, ← lastMain_eq]
      exact hlast
    | succ d ih =>
      intro hd
      obtain ⟨t', ht', hv⟩ := ih (by omega)
      let jj : Fin (m s) := ⟨m s - (d+1), by omega⟩
      have hv' : pos t' = mainAfter s σ jj := by
        rw [hv, ← mainNode_after]
        congr 1
        simp only [jj]
        omega
      obtain ⟨t'', ht'', he⟩ := hback jj t' hv'
      exact ⟨t'', by omega, by rw [he, ← mainNode_before]⟩
  have hreach' : ∀ j ≤ m s, ∃ t' ≤ t, pos t' = mainNode s σ j := fun j hj => by
    obtain ⟨t', ht', h⟩ := hreach (m s - j) (by omega)
    rw [show m s - (m s - j) = j by omega] at h
    exact ⟨t', ht', h⟩
  have hex : ∀ j ≤ m s, ∃ t', pos t' = mainNode s σ j := fun j hj => by
    obtain ⟨t', -, h⟩ := hreach' j hj
    exact ⟨t', h⟩
  -- the first arrival times
  let τ : ℕ → ℕ := fun j => if h : ∃ t', pos t' = mainNode s σ j then Nat.find h else 0
  have hτ : ∀ j ≤ m s, FirstAt pos (mainNode s σ j) (τ j) := by
    intro j hj
    have h := hex j hj
    simp only [τ, dite_eq_left h]
    exact ⟨Nat.find_spec h, fun r hr => Nat.find_min h hr⟩
  have hτle : ∀ j ≤ m s, τ j ≤ t := by
    intro j hj
    obtain ⟨t', ht', hv⟩ := hreach' j hj
    have h := hex j hj
    simp only [τ, dite_eq_left h]
    exact (Nat.find_min' h hv).trans ht'
  have hτ0 : τ 0 = 0 := by
    by_contra h
    exact (hτ 0 (Nat.zero_le _)).2 0 (by omega) (by simp [hpos, hardPos_zero, mainNode])
  have hτmono : ∀ j < m s, τ j < τ (j+1) := by
    intro j hj
    let jj : Fin (m s) := ⟨j, hj⟩
    have hv := (hτ (j+1) (by omega)).1
    rw [show j + 1 = jj.val + 1 from rfl, mainNode_after] at hv
    obtain ⟨t'', ht'', he⟩ := hback jj _ hv
    rw [← mainNode_before] at he
    have : τ j ≤ t'' := by
      by_contra hcon
      have hcon := Nat.lt_of_not_le hcon
      exact (hτ j (by omega)).2 t'' hcon he
    exact lt_of_le_of_lt this ht''
  -- a late stage costs `k` rounds
  have hdelay : ∀ j : Fin (m s),
      q s ≤ (probeRanks u s ((List.ofFn σ).take j.val) i (σ j)).val →
      k s ≤ τ (j.val + 1) - τ j.val := by
    intro j hl
    apply probe_delay u s hs1 σ j i
    · rw [← mainNode_before]; exact hτ j.val (by omega)
    · rw [← mainNode_after]; exact hτ (j.val + 1) j.isLt
    · exact (hτle _ j.isLt).trans ht
    · exact hl
  -- telescoping
  have htel : ∀ J ≤ m s, ∑ j ∈ Finset.range J, (τ (j+1) - τ j) = τ J := by
    intro J
    induction J with
    | zero => intro _; simp [hτ0]
    | succ J ih =>
      intro hJ
      rw [Finset.sum_range_succ, ih (by omega)]
      have := hτmono J (by omega)
      omega
  have hsum : k s * lateCount (q s) (probeRanks u s) σ i ≤
      ∑ j : Fin (m s), (τ (j.val + 1) - τ j.val) := by
    unfold lateCount
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    split_ifs with h
    · simpa using hdelay j h
    · simp
  rw [Fin.sum_univ_eq_sum_range (fun j => τ (j+1) - τ j), htel (m s) le_rfl] at hsum
  have hl := Nat.mul_le_mul_left (k s) (hlate i)
  have hτm := hτle (m s) le_rfl
  have hks : 1 ≤ k s * s := Nat.mul_pos (by simp [k]) (by omega)
  unfold deadline at ht
  omega

/-! ## Back to the canonical execution of the model -/

/-- The isolated run on the coded graph of the instance is the coded isolated run on `Node s`. -/
theorem soloRun_coded (u : GraphUniformProgram) (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (r : Node s) (l t : ℕ) :
    mapLocal (nodeEquiv s) (soloRun (u := u) (hardGraph s σ hs) (hardLab s) r l t) =
      soloRun (codedGraph s σ hs)
        (fun v => if (hardWorld s σ hs).labelsVisible then some ((hardWorld s σ hs).nodeLabel v)
          else none) (nodeEquiv s r) l t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change mapLocal _ (soloStep _ _ _) = soloStep _ _ (soloRun _ _ _ _ t)
    rw [← ih]
    apply soloStep_transport
    · simp [codedGraph]
    · simp [codedGraph]
    · intro p; simp [codedGraph]
    · rfl

/-- **The team misses the last main node before `k · s`** in the canonical execution of the
actual model on the hard instance. -/
theorem misses_before (u : GraphUniformProgram) (hu : CountBlind u)
    (s : ℕ) (hs : 8 ≤ s) (hs1 : 1 ≤ s) (σ : Word s)
    (hlate : ∀ i, s ≤ lateCount (q s) (probeRanks u s) σ i) :
    ∀ t < k s * s,
      ¬ (partsOf ax collaborativeExplorationGoal).holdsAt
          (canonical u (hardWorld s σ hs1)) t := by
  intro t ht hgoal
  change MobilityMatters.Specs.TeamExploresBy
    (agentPosition (canonical u (hardWorld s σ hs1))) t at hgoal
  obtain ⟨t', ht', a, ha⟩ := hgoal (nodeEquiv s (lastMain s σ hs1))
  have hsolo := canonical_eq_solo hu (hardWorld s σ hs1) t' a
  change ((canonical u (hardWorld s σ hs1)).conf t' a).1.1 = _ at ha
  rw [hsolo] at ha
  let i : Fin (k s) := Fin.cast (Nat.max_eq_right (hardWorld s σ hs1).hteam) a
  have hcoded := soloRun_coded u s σ hs1 (root s) i.val t'
  change (soloRun (codedGraph s σ hs1)
    (fun v => if (hardWorld s σ hs1).labelsVisible then some ((hardWorld s σ hs1).nodeLabel v)
      else none) (nodeEquiv s (root s)) i.val t').1.1 = _ at ha
  rw [← hcoded] at ha
  change nodeEquiv s (hardPos u s σ hs1 i t') = nodeEquiv s (lastMain s σ hs1) at ha
  exact no_lastMain_before_deadline u s hs hs1 σ hlate i t' (by unfold deadline; omega)
    ((nodeEquiv s).injective ha)

end MobilityMatters.Survey.CollaborativeExploration.TreeSilentDelay
