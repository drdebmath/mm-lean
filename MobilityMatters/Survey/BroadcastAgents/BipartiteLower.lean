module

public import MobilityMatters.Survey.BroadcastAgents.Confine
public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicBipartite
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicBipartite

@[expose] public section

/-!
# Row 14: fewer than `n - 3` agents fail on `K_{3,q}` ([Das2026Broadcast], Lemma 6.3)

The graph is the complete bipartite graph `K_{3,q}`, `q = N + 3`, on the nodes `0, …, N + 5`:
the side `P = {0, 1, 2}` and the side `Q = {3, …, N + 5}` (`bipG`).  The nodes are split into
three regions (`reg`), as in the source's proof of Lemma 6.3:

* `X = {0, 3}`: the source agent and one hole beside it (`v1` of the source);
* `Y = {1, 4}`: two holes, one on each side (`v2`, `v3`);
* `Z`: every other node, `n - 4` of them, with every ignorant agent and at least one hole (`v4`),
  since the team is at most `n - 4`.

In every round the adversary (`bipAdv`) opens the edges of `K_{3,q}` inside the three regions,
and the edges between **bridge** nodes: the nodes of `Y`, the hole `e` of `X` and a hole `z` of
`Z` (`cutBip`).  Each region is connected (`X` and `Y` are edges, `Z` is a star around the node
`2`), `e` and `z` are joined to the node of `Y` on the other side, so the snapshot is a connected
spanning subgraph of `K_{3,q}` (`cutBip_connected`).  Every edge between two regions joins two
bridge nodes, which are holes, so no agent changes region (`Confine.region_next`): the source
agent stays in `X`, every ignorant agent in `Z`, and nobody meets the source agent
(`bip_inv_next`).  The source's adversary renames `v1` and `v4` every round; here they are
chosen afresh from the state (`eOf`, `zOf`).

The start (`bipStart`): the source agent on `0`, the ignorant agent `a` on `a + 4`.

Non-vacuity: `holeProgram` solves `K_{3,q}` with `n - 3` agents (`hole_solves`, at most three
holes on a bipartite graph), at every size of the shape (`lb_bipartite_worst_nonvacuous`).
-/

namespace MobilityMatters.Survey.BroadcastAgents.BipartiteLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents
open MobilityMatters.Survey.BroadcastAgents.Models
open MobilityMatters.Survey.BroadcastAgents.HoleProgram
open MobilityMatters.Survey.BroadcastAgents.Confine

variable {N : ℕ}

/-! ## The graph `K_{3,q}` and its regions -/

/-- The side of a node: `P = {0, 1, 2}` or `Q`. -/
def side (v : Fin (N + 6)) : Bool := decide (v.val < 3)

/-- `K_{3,N+3}`: two nodes are adjacent when they are on different sides. -/
def bipG (N : ℕ) : SimpleGraph (Fin (N + 6)) where
  Adj u v := side u ≠ side v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- The region of a node: `0` for `X = {0, 3}`, `1` for `Y = {1, 4}`, `2` for `Z`. -/
def reg (v : Fin (N + 6)) : ℕ :=
  if v.val = 0 ∨ v.val = 3 then 0 else if v.val = 1 ∨ v.val = 4 then 1 else 2

theorem reg_cases (v : Fin (N + 6)) :
    (reg v = 0 ∧ (v.val = 0 ∨ v.val = 3)) ∨ (reg v = 1 ∧ (v.val = 1 ∨ v.val = 4)) ∨
      (reg v = 2 ∧ v.val ≠ 0 ∧ v.val ≠ 1 ∧ v.val ≠ 3 ∧ v.val ≠ 4) := by
  unfold reg
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr (Or.inl ⟨rfl, h2⟩)
  · exact Or.inr (Or.inr ⟨rfl, by omega⟩)

theorem reg_zero_iff (v : Fin (N + 6)) : reg v = 0 ↔ (v.val = 0 ∨ v.val = 3) := by
  rcases reg_cases v with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> omega

theorem reg_one_iff (v : Fin (N + 6)) : reg v = 1 ↔ (v.val = 1 ∨ v.val = 4) := by
  rcases reg_cases v with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> omega

theorem reg_two_iff (v : Fin (N + 6)) :
    reg v = 2 ↔ (v.val ≠ 0 ∧ v.val ≠ 1 ∧ v.val ≠ 3 ∧ v.val ≠ 4) := by
  rcases reg_cases v with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> omega

theorem reg_two_of_five (v : Fin (N + 6)) (h : 5 ≤ v.val) : reg v = 2 :=
  (reg_two_iff v).2 (by omega)

/-- A **bridge** node: a node of `Y`, the hole `e` of `X`, or the hole `z` of `Z`. -/
def Brid (e z v : Fin (N + 6)) : Prop := reg v = 1 ∨ v = e ∨ v = z

/-- **The snapshot of the adversary**: the edges of `K_{3,q}` inside a region, and between two
bridge nodes. -/
def cutBip (N : ℕ) (e z : Fin (N + 6)) : SimpleGraph (Fin (N + 6)) where
  Adj u v := (bipG N).Adj u v ∧ (reg u = reg v ∨ (Brid e z u ∧ Brid e z v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm And.symm⟩⟩
  loopless := ⟨fun _ h => (bipG N).loopless.irrefl _ h.1⟩

theorem cutBip_le (e z : Fin (N + 6)) : cutBip N e z ≤ bipG N := fun _ _ h => h.1

theorem bipG_adj_of {u v : Fin (N + 6)} (h : u.val < 3 ↔ ¬ v.val < 3) : (bipG N).Adj u v := by
  change decide (u.val < 3) ≠ decide (v.val < 3)
  by_cases hu : u.val < 3 <;> simp [hu, h.mp, (not_congr h).mp]

theorem cutBip_adj {e z u v : Fin (N + 6)} (h1 : (bipG N).Adj u v)
    (h2 : reg u = reg v ∨ (Brid e z u ∧ Brid e z v)) : (cutBip N e z).Adj u v := ⟨h1, h2⟩

/-- The nodes `0, …, 4`. -/
def nd (N i : ℕ) (hi : i < 5) : Fin (N + 6) := ⟨i, by omega⟩

/-- **The snapshot is connected** when `e` is in `X` and `z` in `Z`: every node reaches the
node `1`. -/
theorem cutBip_connected {e z : Fin (N + 6)} (he : reg e = 0) (hz : reg z = 2) :
    (cutBip N e z).Connected := by
  have y1 : reg (nd N 1 (by norm_num)) = 1 := (reg_one_iff _).2 (Or.inl rfl)
  have y4 : reg (nd N 4 (by norm_num)) = 1 := (reg_one_iff _).2 (Or.inr rfl)
  have c2 : reg (nd N 2 (by norm_num)) = 2 := (reg_two_iff _).2 (by simp [nd])
  -- `4 — 1`
  have h41 : (cutBip N e z).Reachable (nd N 4 (by norm_num)) (nd N 1 (by norm_num)) :=
    (cutBip_adj (bipG_adj_of (by simp [nd])) (Or.inl (y4.trans y1.symm))).reachable
  -- a bridge node of `P` reaches `4`, a bridge node of `Q` reaches `1`
  have hbr : ∀ v, Brid e z v → v.val ≠ 1 → v.val ≠ 4 →
      (cutBip N e z).Reachable v (nd N 1 (by norm_num)) := by
    intro v hv h1 h4
    by_cases hP : v.val < 3
    · refine (SimpleGraph.Adj.reachable ?_).trans h41
      exact cutBip_adj (bipG_adj_of (by simp [nd, hP])) (Or.inr ⟨hv, Or.inl y4⟩)
    · exact (cutBip_adj (bipG_adj_of (by simp [nd, hP])) (Or.inr ⟨hv, Or.inl y1⟩)).reachable
  have he' := (reg_zero_iff e).1 he
  have hz' := (reg_two_iff z).1 hz
  have hreach : ∀ u, (cutBip N e z).Reachable u (nd N 1 (by norm_num)) := by
    intro u
    rcases reg_cases u with ⟨hu, hu'⟩ | ⟨hu, hu'⟩ | ⟨hu, hu'⟩
    · -- `u ∈ X`: `u = e`, or `u — e`
      have hee : (cutBip N e z).Reachable e (nd N 1 (by norm_num)) :=
        hbr e (Or.inr (Or.inl rfl)) (by omega) (by omega)
      by_cases hue : u = e
      · rw [hue]; exact hee
      · have hv : u.val ≠ e.val := fun h => hue (Fin.ext h)
        refine (cutBip_adj (bipG_adj_of ?_) (Or.inl (hu.trans he.symm))).reachable.trans hee
        omega
    · rcases hu' with h | h
      · have : u = nd N 1 (by norm_num) := Fin.ext h
        rw [this]
      · have : u = nd N 4 (by norm_num) := Fin.ext h
        rw [this]; exact h41
    · -- `u ∈ Z`: `u` and `z` reach the centre `2` of the star `Z`
      have hc : ∀ v, reg v = 2 → (cutBip N e z).Reachable v (nd N 2 (by norm_num)) := by
        intro v hv
        by_cases hv2 : v.val = 2
        · have : v = nd N 2 (by norm_num) := Fin.ext hv2
          rw [this]
        · have hv' := (reg_two_iff v).1 hv
          exact (cutBip_adj (bipG_adj_of (by simp [nd]; omega))
            (Or.inl (hv.trans c2.symm))).reachable
      have hzz : (cutBip N e z).Reachable z (nd N 1 (by norm_num)) :=
        hbr z (Or.inr (Or.inr rfl)) hz'.2.1 hz'.2.2.2
      exact (hc u hu).trans ((hc z hz).symm.trans hzz)
  exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

theorem bipG_connected : (bipG N).Connected :=
  (cutBip_connected (e := nd N 0 (by norm_num)) (z := nd N 2 (by norm_num))
    ((reg_zero_iff _).2 (Or.inl rfl)) ((reg_two_iff _).2 (by simp [nd]))).mono (cutBip_le _ _)

theorem bipG_bipartite : ∃ c : Fin (N + 6) → Bool, ∀ u v, (bipG N).Adj u v → c u ≠ c v :=
  ⟨side, fun _ _ h => h⟩

/-! ## The adversary -/

/-- The hole of `X` (the node `0` when there is none). -/
noncomputable def eOf {k : ℕ} (s : BState (N + 6) k) : Fin (N + 6) := by
  classical
  exact if h : ∃ e : Fin (N + 6), reg e = 0 ∧ IsHole s.pos e then h.choose
    else nd N 0 (by norm_num)

/-- A hole of `Z` (the node `2` when there is none). -/
noncomputable def zOf {k : ℕ} (s : BState (N + 6) k) : Fin (N + 6) := by
  classical
  exact if h : ∃ z : Fin (N + 6), reg z = 2 ∧ IsHole s.pos z then h.choose
    else nd N 2 (by norm_num)

theorem eOf_reg {k : ℕ} (s : BState (N + 6) k) : reg (eOf s) = 0 := by
  classical
  unfold eOf
  split_ifs with h
  · exact h.choose_spec.1
  · exact (reg_zero_iff _).2 (Or.inl rfl)

theorem zOf_reg {k : ℕ} (s : BState (N + 6) k) : reg (zOf s) = 2 := by
  classical
  unfold zOf
  split_ifs with h
  · exact h.choose_spec.1
  · exact (reg_two_iff _).2 (by simp [nd])

/-- **The adversary of Lemma 6.3**: the regions, and the bridge edges at the holes `eOf s` and
`zOf s`. -/
noncomputable def bipAdv (N k : ℕ) : BAdversary (N + 6) k := fun s => cutBip N (eOf s) (zOf s)

theorem bipAdv_ok (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval) (k : ℕ) :
    AdvOk ax (bipG N) (bipAdv N k) :=
  advOk_of ax hdyn _ (fun _ => cutBip_le _ _)
    (fun s => cutBip_connected (eOf_reg s) (zOf_reg s))

/-- **The invariant**: the source agent is in `X`, every other agent is in `Z` and ignorant. -/
def BipInv {k : ℕ} (src : Fin k) (s : BState (N + 6) k) : Prop :=
  reg (s.pos src) = 0 ∧ ∀ a, a ≠ src → ¬ s.informed a ∧ reg (s.pos a) = 2

/-- **`X` has a hole**: the node of `X` that is not the source agent's. -/
theorem exists_e {k : ℕ} (src : Fin k) (s : BState (N + 6) k) (hs : BipInv src s) :
    ∃ e : Fin (N + 6), reg e = 0 ∧ IsHole s.pos e := by
  have hsrc := (reg_zero_iff _).1 hs.1
  have hother : ∀ e : Fin (N + 6), reg e = 0 → e.val ≠ (s.pos src).val → IsHole s.pos e := by
    intro e he hne a ha
    by_cases has : a = src
    · subst has; exact hne (congrArg Fin.val ha).symm
    · have := (hs.2 a has).2
      rw [ha, he] at this
      exact absurd this (by norm_num)
  rcases hsrc with h | h
  · exact ⟨nd N 3 (by norm_num), (reg_zero_iff _).2 (Or.inr rfl),
      hother _ ((reg_zero_iff _).2 (Or.inr rfl)) (by simp [nd, h])⟩
  · exact ⟨nd N 0 (by norm_num), (reg_zero_iff _).2 (Or.inl rfl),
      hother _ ((reg_zero_iff _).2 (Or.inl rfl)) (by simp [nd, h])⟩

/-- The `N + 2` nodes `2, 5, 6, …, N + 5` of `Z`. -/
def zNode (i : Fin (N + 2)) : Fin (N + 6) :=
  ⟨if i.val = 0 then 2 else i.val + 4, by split_ifs <;> omega⟩

theorem zNode_injective : Function.Injective (zNode (N := N)) := by
  intro i j h
  have h' := congrArg Fin.val h
  simp only [zNode] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

theorem zNode_reg (i : Fin (N + 2)) : reg (zNode i) = 2 := by
  rw [reg_two_iff]
  simp only [zNode]
  split_ifs <;> omega

/-- **`Z` has a hole** while the team is at most `n - 4`: `Z` has `n - 4` nodes and holds the
`k - 1` ignorant agents only. -/
theorem exists_z {k : ℕ} (hk : k ≤ N + 2) (src : Fin k) (s : BState (N + 6) k)
    (hs : BipInv src s) : ∃ z : Fin (N + 6), reg z = 2 ∧ IsHole s.pos z := by
  classical
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (Fin (N + 6)),
      A = (Finset.univ.filter fun a : Fin k => a ≠ src).image s.pos := ⟨_, rfl⟩
  have hA : A.card ≤ k - 1 := by
    rw [hAdef]
    calc ((Finset.univ.filter fun a : Fin k => a ≠ src).image s.pos).card
        ≤ (Finset.univ.filter fun a : Fin k => a ≠ src).card := Finset.card_image_le
      _ = k - 1 := by rw [Finset.filter_ne' Finset.univ src, Finset.card_erase_of_mem
          (Finset.mem_univ _)]; simp
  have hT : (Finset.univ.image (zNode (N := N))).card = N + 2 := by
    rw [Finset.card_image_of_injective _ zNode_injective]; simp
  have hdiff : 1 ≤ (Finset.univ.image (zNode (N := N)) \ A).card := by
    have := Finset.le_card_sdiff A (Finset.univ.image (zNode (N := N)))
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hdiff
  rw [Finset.mem_sdiff, Finset.mem_image] at hv
  obtain ⟨⟨i, -, rfl⟩, hvA⟩ := hv
  refine ⟨zNode i, zNode_reg i, fun a ha => ?_⟩
  by_cases has : a = src
  · subst has
    have := hs.1
    rw [ha, zNode_reg] at this
    exact absurd this (by norm_num)
  · exact hvA (by rw [hAdef]; exact Finset.mem_image.mpr ⟨a, by simpa using has, ha⟩)

/-- **One round keeps the invariant**: every edge of the snapshot between two regions joins two
holes, so no agent changes region, and the source agent meets nobody. -/
theorem bip_inv_next (alg : BAlgorithm) (hk : alg.agents ≤ N + 2) (src : Fin alg.agents)
    (s : BState (N + 6) alg.agents) (hs : BipInv src s) :
    BipInv src (s.next alg (bipG N) (bipAdv N alg.agents s)) := by
  classical
  have he : IsHole s.pos (eOf s) := by
    have h := exists_e src s hs
    unfold eOf; rw [dite_eq_left h]; exact h.choose_spec.2
  have hz : IsHole s.pos (zOf s) := by
    have h := exists_z hk src s hs
    unfold zOf; rw [dite_eq_left h]; exact h.choose_spec.2
  have hY : ∀ v, reg v = 1 → IsHole s.pos v := by
    intro v hv a ha
    by_cases has : a = src
    · subst has; have := hs.1; rw [ha, hv] at this; exact absurd this (by norm_num)
    · have := (hs.2 a has).2; rw [ha, hv] at this; exact absurd this (by norm_num)
  have hH : ∀ u v, (cutBip N (eOf s) (zOf s)).Adj u v → reg u ≠ reg v → IsHole s.pos u := by
    rintro u v ⟨-, h | ⟨hu, -⟩⟩ hne
    · exact absurd h hne
    · rcases hu with hu | rfl | rfl
      · exact hY u hu
      · exact he
      · exact hz
  have hreg := region_next alg (bipG N) _ s reg hH
  have hsrc : reg ((s.next alg (bipG N) (bipAdv N alg.agents s)).pos src) = 0 := by
    rw [show bipAdv N alg.agents s = cutBip N (eOf s) (zOf s) from rfl, hreg]; exact hs.1
  refine ⟨hsrc, fun a ha => ⟨?_, ?_⟩⟩
  · refine informed_next_of_sep alg (bipG N) _ s src reg (fun b hb => (hs.2 b hb).1)
      (fun b hb => ?_) a ha
    rw [hsrc, show bipAdv N alg.agents s = cutBip N (eOf s) (zOf s) from rfl, hreg,
      (hs.2 b hb).2]
    norm_num
  · rw [show bipAdv N alg.agents s = cutBip N (eOf s) (zOf s) from rfl, hreg]
    exact (hs.2 a ha).2

/-! ## The instance and the lower bound -/

/-- The start of Lemma 6.3: the source agent on `0` (in `X`), the ignorant agent `a` on `a + 4`
(in `Z`); the nodes `3` (in `X`), `1`, `4` (`Y`) and at least one node of `Z` are holes. -/
def bipStart (N k : ℕ) (hk : k ≤ N + 2) (a : Fin k) : Fin (N + 6) :=
  ⟨if a.val = 0 then 0 else a.val + 4, by split_ifs <;> omega⟩

theorem bipStart_val_zero (N k : ℕ) (hk : k ≤ N + 2) (x : Fin k) (hx : x.val = 0) :
    (bipStart N k hk x).val = 0 := by
  simp [bipStart, hx]

theorem bipStart_val_pos (N k : ℕ) (hk : k ≤ N + 2) (x : Fin k) (hx : x.val ≠ 0) :
    (bipStart N k hk x).val = x.val + 4 := by
  simp [bipStart, hx]

theorem bipStart_injective (N k : ℕ) (hk : k ≤ N + 2) : Function.Injective (bipStart N k hk) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [bipStart] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

/-- `K_{3,N+3}` with `k ≤ n - 4` agents from the start of Lemma 6.3. -/
def bipInstance (N k : ℕ) (hk : k ≤ N + 2) : BInstance :=
  ⟨N + 6, bipG N, k, bipStart N k hk⟩

theorem bipInstance_ok (ax : BroadcastAxes) (htop : ax.topology = .bipartite) (N k : ℕ)
    (hk : k ≤ N + 2) (h2 : 2 ≤ k) : InstanceOk ax (bipInstance N k hk) := by
  refine ⟨bipG_connected, ?_, h2, bipStart_injective N k hk⟩
  rw [htop]; exact bipG_bipartite

/-- **[Das2026Broadcast], Lemma 6.3, on any variant with 1-interval dynamics**: on `K_{3,N+3}`
from the start of the lemma, no algorithm with at most `n - 4` agents solves the instance. -/
theorem bip_lower (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval) (alg : BAlgorithm)
    (N k : ℕ) (hk : k ≤ N + 2) : ¬ BSolves ax alg (bipInstance N k hk) := by
  rintro ⟨-, hteam, hall⟩
  have h2 := alg.two_le
  have hk' : alg.agents ≤ N + 2 := by rw [hteam]; exact hk
  let src : Fin alg.agents := ⟨0, by omega⟩
  let a1 : Fin alg.agents := ⟨1, by omega⟩
  obtain ⟨r, hr⟩ := hall (bipAdv N alg.agents) (bipAdv_ok ax hdyn _)
  refine never_broadcast alg (bipG N) _ (bipAdv N alg.agents) (BipInv src) ?_
    (fun s hs => bip_inv_next alg hk' src s hs)
    (fun s hs hb => (hs.2 a1 (fun h => absurd (congrArg Fin.val h) (by simp [src, a1]))).1
      (hb a1)) r hr
  refine ⟨(reg_zero_iff _).2 (Or.inl ?_), fun a ha => ⟨?_, ?_⟩⟩
  · exact bipStart_val_zero N k hk (Fin.cast hteam src) rfl
  · show ¬ (a.val = 0)
    exact fun h => ha (Fin.ext h)
  · have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have hv : ((initState (startOf alg (bipInstance N k hk) hteam)).pos a).val = a.val + 4 :=
      bipStart_val_pos N k hk (Fin.cast hteam a) ha0
    exact reg_two_of_five _ ((show 5 ≤ a.val + 4 by omega).trans_eq hv.symm)

/-- **Row 14, as generated** (`NeedsAgentsWorst`, `f = n - 3`): at every size `N + 6`, every
admitted team below `n - 3` has `K_{3,N+3}` with that team and the start of Lemma 6.3, which
every program fails. -/
theorem lb_bipartite_worst :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_bipartite_0
      model_dynamic_bipartite model_dynamic_bipartite_assumptions := by
  intro N
  refine ⟨N + 6, by omega, ⟨bipInstance N 2 (by omega), rfl, fun u => ?_, ?_⟩, ?_⟩
  · exact (assembleT_admits _ _ _ _).2 (bipInstance_ok _ rfl _ _ _ le_rfl)
  · change 2 < N + 6 - 3
    omega
  · intro w hn hadm hlt
    have hn' : w.n = N + 6 := hn
    have hlt' : w.team < w.n - 3 := hlt
    have h2 : 2 ≤ w.team := ((assembleT_admits _ _ _ _).1 (hadm holeProgram)).2.2.1
    refine ⟨bipInstance N w.team (by omega), rfl, rfl, fun u => ?_, fun u hs => ?_⟩
    · exact (assembleT_admits _ _ _ _).2 (bipInstance_ok _ rfl _ _ _ h2)
    · change BSolves axes_dynamic_bipartite (u.runAlgorithm w.team) (bipInstance N w.team _) at hs
      exact bip_lower axes_dynamic_bipartite rfl _ _ _ _ hs

/-- `K_{3,N+3}` with the threshold team `n - 3` on the nodes `0, …, n - 4`. -/
def bipFull (N : ℕ) : BInstance := ⟨N + 6, bipG N, N + 3, Fin.castLE (by omega)⟩

/-- **Row 14 is not vacuous**: at every size of the shape, `holeProgram` solves `K_{3,N+3}` with
the threshold team `n - 3` (at most three holes on a bipartite graph, row 13). -/
theorem lb_bipartite_worst_nonvacuous (N : ℕ) :
    ∃ u w, model_dynamic_bipartite.admits u w ∧ model_dynamic_bipartite.size w = N + 6 ∧
      model_dynamic_bipartite.team w = model_dynamic_bipartite.size w - 3 ∧
      model_dynamic_bipartite.Solves u w := by
  have hok : InstanceOk axes_dynamic_bipartite (bipFull N) :=
    ⟨bipG_connected, bipG_bipartite, by change 2 ≤ N + 3; omega,
      Fin.castLE_injective (show N + 3 ≤ N + 6 by omega)⟩
  refine ⟨holeProgram, bipFull N, (assembleT_admits _ _ _ _).2 hok, rfl, rfl, ?_⟩
  exact hole_solves axes_dynamic_bipartite _ hok
    (Or.inr ⟨by change N + 6 ≤ N + 3 + 3; omega, bipG_bipartite⟩)

end MobilityMatters.Survey.BroadcastAgents.BipartiteLower
