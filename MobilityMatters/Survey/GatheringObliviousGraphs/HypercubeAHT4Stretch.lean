module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigEquiv
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T4Lands

@[expose] public section

/-!
# Algorithm `A_H`, Task T4: it lasts `O(1)` epochs at fixed `b`

Source: [Cicerone2025Gathering] §5.2 Task T4, Lemma 5, proof of Thm 4 pp.18-19.
Subtask of #1320 (`HypercubeAHDescentT4.descent_T4`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5 (T4 stretch), Thm 4 p.18 | `t4_stretch` (with `C = 2`) | PROVED |

Proof (`C = 2`).  At fixed `b` in T4 every move lands on an occupied node (`st4_lands`), so the
occupied set `S` only shrinks, `free S` and `mx S` stay constant (`st4_window`), `L0` only
shrinks and the `D`-side of a surviving `L0` cut keeps all its nodes (`st4_L0_anti`).
* `st4_const_false`: `S` cannot stay constant for an epoch.  A node `p` with a move and the
  largest number of `L2` cuts having `p` on their `S`-side receives no robot (a move across an
  `L2` cut lowers that number, `(i, s)` and `(i, !s)` are never both in `L1`), and each of its
  robots leaves when activated.  Movers exist (`st4_exists_mover`: the `S`-side of an `L2`
  cut has an empty node of `Q_b`, else `x ↦ flip x i` would give `oD ≤ oS`).
* `st4_after_change`: after a node `a` empties, T4 at the same `b` cannot last another epoch.
  `a` lies on the `S`-side of every later `L0` cut.  For `(j, t) ∈ L2` at the end of the epoch,
  if `oS ≥ 3` the node `flip a j` is occupied (`L3 = ∅`), never empties (the `D`-side of a
  surviving `L0` cut), is a mover (its neighbour `a` is empty, on the `S`-side of another `L2`
  cut), and can only be fed from `a` or across a cut with `a` on its `D`-side: impossible.  If
  `oS ≤ 2`, after the emptying `oS ≤ 1`, so `S` is constant for an epoch: `st4_const_false`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- Task T4 at `b` free coordinates. -/
abbrev St4At {d : ℕ} (b : ℕ) (S : Finset (W d)) : Prop :=
  (free S).card = b ∧ 4 ≤ (free S).card ∧ S.card < 2 ^ (free S).card ∧ (L1 S).Nonempty ∧
    2 ≤ (L2 S).card ∧ L3 S = ∅

/-- A T4 move lands on an occupied node across a cut of `L2`. -/
theorem st4_lands {d : ℕ} {S : Finset (W d)} {p q : W d} (h4 : 4 ≤ (free S).card)
    (hL1 : (L1 S).Nonempty) (hL2 : 2 ≤ (L2 S).card)
    (hL3 : L3 S = ∅) (hp : p ∈ S) (hq : q ∈ ahNext S p) :
    q = p ∨ ∃ i s, (i, s) ∈ L2 S ∧ p i = s ∧ q = flip p i ∧ q ∈ S :=
  Shared.t4_lands h4 hL1 hL2 hL3 hp hq

/-- A T4 move: from the `S`-side of an `L2` cut with an empty `S`-side neighbour in `Q_b`. -/
theorem st4_mover {d : ℕ} {S : Finset (W d)} (h4 : 4 ≤ (free S).card) (hL1 : (L1 S).Nonempty)
    (hL2 : 2 ≤ (L2 S).card) (hL3 : L3 S = ∅) {p : W d} {i k : Fin d} {s : Bool}
    (hs : (i, s) ∈ L2 S) (hps : p i = s) (hq : inQb S (flip p k)) (hqs : flip p k i = s)
    (hqS : flip p k ∉ S) : (ahFlips S p).Nonempty := by
  refine ⟨i, ?_⟩
  rw [ahFlips_eq_coreBig h4]
  have hL2n : (L2 S).Nonempty := Finset.card_pos.1 (by omega)
  have hL3n : ¬ (L3 S).Nonempty := by rw [hL3]; exact Finset.not_nonempty_empty
  have hne1 : (L2 S).card ≠ 1 := by omega
  simp only [coreBig, hL1, hL2n, hne1, hL3n, ite_true, ite_false, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨s, hs, hps, k, hq, hqs, hqS⟩

/-- A robot with a move leaves its node. -/
theorem st4_not_mem_self {d : ℕ} {S : Finset (W d)} {p : W d} (h : (ahFlips S p).Nonempty) :
    p ∉ ahNext S p := fun hp => by
  rcases mem_ahNext hp with ⟨he, -⟩ | ⟨i, -, e⟩
  · rw [he] at h; exact Finset.not_nonempty_empty h
  · exact flip_ne p i e.symm

/-- A robot that changed node had a move. -/
theorem st4_moved {d : ℕ} {S : Finset (W d)} {p q : W d} (hq : q ∈ ahNext S p) (hne : q ≠ p) :
    (ahFlips S p).Nonempty := by
  rcases mem_ahNext hq with ⟨-, e⟩ | ⟨i, hi, -⟩
  · exact absurd e hne
  · exact ⟨i, hi⟩

/-- **Occupied nodes lie in `Q_b`.**  A node `x ∈ S` satisfies `inQb S x`: on every coordinate
`i ∉ free S` it agrees with every `v ∈ S` (otherwise `x, v` would make `i` free).  Role: in
`st4_exists_mover` (the injection `x ↦ flip x i` and the mover's empty neighbour stay in `Q_b`)
and in `st4_after_change` (the emptied node `a` is still in the bounding sub-cube at round `w`). -/
theorem st4_inQb_mem {d : ℕ} {S : Finset (W d)} {x : W d} (hx : x ∈ S) : inQb S x := by
  intro i hi v hv
  by_contra hne
  exact hi (by
    simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hx, v, hv, hne⟩)

/-- **`Q_b` is closed under flipping a free coordinate.**  If `inQb S x` and `m ∈ free S`, then
`inQb S (flip x m)`: a coordinate `i ∉ free S` differs from `m`, so `flip x m i = x i`.  Role: in
`st4_exists_mover`, with `st4_inQb_mem`, for the flips along the `L2` coordinate `i` and along
the free coordinate `m` where the chosen node `p` differs from the empty node `w`. -/
theorem st4_inQb_flip {d : ℕ} {S : Finset (W d)} {x : W d} (hx : inQb S x) {m : Fin d}
    (hm : m ∈ free S) : inQb S (flip x m) := by
  intro i hi v hv
  have him : i ≠ m := fun e => hi (e ▸ hm)
  rw [flip_apply_ne _ him]
  exact hx i hi v hv

/-- **Both sides of a free coordinate are occupied.**  If `i ∈ free S`, then for each `s : Bool`
some `v ∈ S` has `v i = s` (two nodes of `S` differ at `i`, and one of the two values is `s`).
Role: in `st4_exists_mover` it gives a node on the `S`-side of the `L2` cut `(i, s)`; in
`st4_after_change` (case `oS ≤ 2`) a node on the `S`-side of the `L0` cut `(j, t)`. -/
theorem st4_side {d : ℕ} {S : Finset (W d)} {i : Fin d} (hi : i ∈ free S) (s : Bool) :
    ∃ v ∈ S, v i = s := by
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨u, hu, v, hv, e⟩ := hi
  by_cases h : u i = s
  · exact ⟨u, hu, h⟩
  · refine ⟨v, hv, ?_⟩
    have key : ∀ x y z : Bool, x ≠ y → x ≠ z → y = z := by decide
    exact key _ _ _ e h

/-- **The two sides of a cut partition `S`.**  For every pair `pr = (i, s)` (free or not, with
no T4 hypothesis), `oS S pr + oD S pr = S.card`, since the filters `v i = s` and `v i ≠ s` are
complementary.  Role: in `st4_lt_of_L0`, to turn `oD = mx` on two cuts into equal `oS`. -/
theorem st4_oS_add_oD {d : ℕ} (S : Finset (W d)) (pr : Fin d × Bool) :
    oS S pr + oD S pr = S.card := by
  unfold oS oD
  exact Finset.card_filter_add_card_filter_not _

/-- `(j, x)` and `(j, y)` are never both in `L1` unless `x = y`. -/
theorem st4_L1_coord {d : ℕ} {S : Finset (W d)} {j : Fin d} {x y : Bool} (hx : (j, x) ∈ L1 S)
    (hy : (j, y) ∈ L1 S) : x = y := by
  by_contra hxy
  have e1 : oS S (j, y) = oD S (j, x) := by
    unfold oS oD
    congr 1
    apply Finset.filter_congr
    intro v _
    cases x <;> cases y <;> simp_all
  have e2 : oD S (j, y) = oS S (j, x) := by
    unfold oS oD
    congr 1
    apply Finset.filter_congr
    intro v _
    cases x <;> cases y <;> simp_all
  have h1 : oS S (j, x) < oD S (j, x) := (Finset.mem_filter.1 hx).2
  have h2 : oS S (j, y) < oD S (j, y) := (Finset.mem_filter.1 hy).2
  omega

/-- When `L1` is nonempty, every cut of `L0` has fewer `S`-side nodes. -/
theorem st4_lt_of_L0 {d : ℕ} {S : Finset (W d)} (hL1 : (L1 S).Nonempty) {pr : Fin d × Bool}
    (hpr : pr ∈ L0 S) : oS S pr < oD S pr := by
  obtain ⟨x, hx⟩ := hL1
  have hx1 : oS S x < oD S x := (Finset.mem_filter.1 hx).2
  have hx0 : oD S x = mx S := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
  have hp0 : oD S pr = mx S := (Finset.mem_filter.1 hpr).2
  have := st4_oS_add_oD S x
  have := st4_oS_add_oD S pr
  omega

/-- **Movers exist in T4.** -/
theorem st4_exists_mover {d : ℕ} {S : Finset (W d)} (h4 : 4 ≤ (free S).card) (hL1 : (L1 S).Nonempty)
    (hL2 : 2 ≤ (L2 S).card) (hL3 : L3 S = ∅) : ∃ p ∈ S, (ahFlips S p).Nonempty := by
  classical
  obtain ⟨⟨i, s⟩, hs⟩ : (L2 S).Nonempty := Finset.card_pos.1 (by omega)
  have hs1 : (i, s) ∈ L1 S := (Finset.mem_filter.1 hs).1
  have hlt : oS S (i, s) < oD S (i, s) := (Finset.mem_filter.1 hs1).2
  have hi : i ∈ free S :=
    (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hs1).1).1).1
  have key2 : ∀ a c : Bool, a ≠ c → (!a) = c := by decide
  obtain ⟨w, hwQ, hws, hwS⟩ : ∃ w, inQb S w ∧ w i = s ∧ w ∉ S := by
    by_contra hno
    push Not at hno
    have hle : oD S (i, s) ≤ oS S (i, s) := by
      unfold oS oD
      apply Finset.card_le_card_of_injOn (fun x => flip x i)
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        refine ⟨hno _ (st4_inQb_flip (st4_inQb_mem hx.1) hi) ?_, ?_⟩ <;>
          rw [flip_apply_self] <;> exact key2 _ _ hx.2
      · intro x _ y _ e
        have := congrArg (fun z => flip z i) e
        simpa using this
    omega
  obtain ⟨v0, hv0, hv0s⟩ := st4_side hi s
  obtain ⟨p, hpT, hpmin⟩ := Finset.exists_min_image (S.filter (fun v => v i = s))
    (fun v => (Finset.univ.filter (fun m => v m ≠ w m)).card)
    ⟨v0, Finset.mem_filter.2 ⟨hv0, hv0s⟩⟩
  obtain ⟨hpS, hps⟩ := Finset.mem_filter.1 hpT
  have hpw : p ≠ w := fun e => hwS (e ▸ hpS)
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hpw
  have hmi : m ≠ i := fun e => hm (by rw [e, hps, hws])
  have hmfree : m ∈ free S := by
    by_contra hn
    exact hm (hwQ m hn p hpS).symm
  have hflip : flip p m ∉ S := by
    intro hin
    have hT : flip p m ∈ S.filter (fun v => v i = s) :=
      Finset.mem_filter.2 ⟨hin, by rw [flip_apply_ne _ hmi.symm]; exact hps⟩
    have hle := hpmin _ hT
    apply absurd hle
    apply not_le.2
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, fun hx => ?_⟩
      have : flip p m m ≠ w m := (Finset.mem_filter.1 hx).2
      rw [flip_apply_self] at this
      exact this (key2 _ _ hm)
    · intro m' hm'
      have h' : flip p m m' ≠ w m' := (Finset.mem_filter.1 hm').2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_cases hmm : m' = m
      · subst hmm
        rw [flip_apply_self] at h'
        exact absurd (key2 _ _ hm) h'
      · rwa [flip_apply_ne _ hmm] at h'
  exact ⟨p, hpS, st4_mover h4 hL1 hL2 hL3 hs hps (st4_inQb_flip (st4_inQb_mem hpS) hmfree)
    (by rw [flip_apply_ne _ hmi.symm]; exact hps) hflip⟩

/-- **One T4 step**: `S` shrinks, and unless it is unchanged the `D`-side of a cut of `L2`
keeps all its nodes. -/
theorem st4_step {d : ℕ} {k : ℕ} {act : ℕ → Fin k} {pos : ℕ → Fin k → W d} (h : IsRun pos act)
    (u : ℕ) (h4 : 4 ≤ (free (occ (pos u))).card) (hL1 : (L1 (occ (pos u))).Nonempty)
    (hL2 : 2 ≤ (L2 (occ (pos u))).card) (hL3 : L3 (occ (pos u)) = ∅) :
    occ (pos (u + 1)) ⊆ occ (pos u) ∧ (occ (pos (u + 1)) = occ (pos u) ∨
      ∃ i s, (i, s) ∈ L2 (occ (pos u)) ∧
        ∀ x ∈ occ (pos u), x i ≠ s → x ∈ occ (pos (u + 1))) := by
  have hp : pos u (act u) ∈ occ (pos u) := (mem_occ _ _).2 ⟨_, rfl⟩
  have hl := h.lands u
  have hstep := h.occ_step u
  have herase : ∀ x ∈ occ (pos u), x ≠ pos u (act u) → x ∈ occ (pos (u + 1)) := by
    intro x hx hne
    rcases hstep with e | e <;> rw [e] <;> simp [hx, hne]
  have hqmem : pos (u + 1) (act u) ∈ occ (pos u) := by
    rcases st4_lands h4 hL1 hL2 hL3 hp hl with e | ⟨_, _, _, _, _, hqS⟩
    · rw [e]; exact hp
    · exact hqS
  have hsub : occ (pos (u + 1)) ⊆ occ (pos u) := by
    rcases hstep with e | e <;> rw [e]
    · exact Finset.insert_subset_iff.2 ⟨hqmem, Finset.Subset.refl _⟩
    · exact Finset.insert_subset_iff.2 ⟨hqmem, Finset.erase_subset _ _⟩
  refine ⟨hsub, ?_⟩
  rcases st4_lands h4 hL1 hL2 hL3 hp hl with e | ⟨i, s, hs, hps, -, -⟩
  · left
    apply Finset.Subset.antisymm hsub
    intro x hx
    by_cases hxp : x = pos u (act u)
    · rw [hxp, ← e]
      rcases hstep with e' | e' <;> rw [e'] <;> exact Finset.mem_insert_self _ _
    · exact herase x hx hxp
  · right
    exact ⟨i, s, hs, fun x hx hxs => herase x hx (fun e => hxs (by rw [e, hps]))⟩

/-- `mx` is unchanged by a T4 step at fixed `b`. -/
theorem st4_mx_eq {d : ℕ} {S S' : Finset (W d)} (hsub : S' ⊆ S) (hfree : free S' = free S)
    (hx : S' = S ∨ ∃ i s, (i, s) ∈ L2 S ∧ ∀ x ∈ S, x i ≠ s → x ∈ S') : mx S' = mx S := by
  have hpairs : pairs S' = pairs S := by unfold pairs; rw [hfree]
  have hle : mx S' ≤ mx S := by
    unfold mx
    rw [hpairs]
    apply Finset.sup_le
    intro pr hpr
    have h1 : oD S' pr ≤ oD S pr := Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    exact le_trans h1 (Finset.le_sup (f := oD S) hpr)
  rcases hx with e | ⟨i, s, hs, hD⟩
  · rw [e]
  · apply le_antisymm hle
    have h0 : (i, s) ∈ L0 S := (Finset.mem_filter.1 hs).1 |> fun h => (Finset.mem_filter.1 h).1
    have hmx : oD S (i, s) = mx S := (Finset.mem_filter.1 h0).2
    have hpr : (i, s) ∈ pairs S' := by rw [hpairs]; exact (Finset.mem_filter.1 h0).1
    have h2 : oD S (i, s) ≤ oD S' (i, s) := by
      unfold oD
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hD x hx1 hx2, hx2⟩
    have h3 : oD S' (i, s) ≤ mx S' := Finset.le_sup (f := oD S') hpr
    omega

/-- **A T4 window at fixed `b`**: `S` shrinks, `free S` and `mx S` are constant. -/
theorem st4_window {d : ℕ} {k : ℕ} {act : ℕ → Fin k} {pos : ℕ → Fin k → W d} (h : IsRun pos act)
    {b a c : ℕ} (hT : ∀ u, a ≤ u → u ≤ c → St4At b (occ (pos u))) {u : ℕ} (hau : a ≤ u) :
    ∀ v, u ≤ v → v ≤ c → occ (pos v) ⊆ occ (pos u) ∧
      free (occ (pos v)) = free (occ (pos u)) ∧ mx (occ (pos v)) = mx (occ (pos u)) := by
  intro v huv
  induction v, huv using Nat.le_induction with
  | base => intro _; exact ⟨Finset.Subset.refl _, rfl, rfl⟩
  | succ v hv ih =>
    intro hvc
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    obtain ⟨hb, h4, -, hL1, hL2, hL3⟩ := hT v (by omega) (by omega)
    obtain ⟨hb', -, -, -, -, -⟩ := hT (v + 1) (by omega) hvc
    obtain ⟨hsub, hx⟩ := st4_step h v h4 hL1 hL2 hL3
    have hfree : free (occ (pos (v + 1))) = free (occ (pos v)) :=
      Finset.eq_of_subset_of_card_le (free_mono hsub) (by omega)
    exact ⟨hsub.trans ih1, hfree.trans ih2, (st4_mx_eq hsub hfree hx).trans ih3⟩

/-- In a T4 window at fixed `b`, `L0` only shrinks, and the `D`-side of a surviving `L0` cut
keeps all its nodes. -/
theorem st4_L0_anti {d : ℕ} {k : ℕ} {act : ℕ → Fin k} {pos : ℕ → Fin k → W d} (h : IsRun pos act)
    {b a c : ℕ} (hT : ∀ u, a ≤ u → u ≤ c → St4At b (occ (pos u))) {u v : ℕ} (hau : a ≤ u)
    (huv : u ≤ v) (hvc : v ≤ c) {pr : Fin d × Bool} (hpr : pr ∈ L0 (occ (pos v))) :
    pr ∈ L0 (occ (pos u)) ∧ ∀ y ∈ occ (pos u), y pr.1 ≠ pr.2 → y ∈ occ (pos v) := by
  obtain ⟨hsub, hfree, hmx⟩ := st4_window h hT hau v huv hvc
  have hp1 : pr ∈ pairs (occ (pos v)) := (Finset.mem_filter.1 hpr).1
  have hp2 : oD (occ (pos v)) pr = mx (occ (pos v)) := (Finset.mem_filter.1 hpr).2
  have hpairs : pairs (occ (pos v)) = pairs (occ (pos u)) := by unfold pairs; rw [hfree]
  have hle1 : oD (occ (pos v)) pr ≤ oD (occ (pos u)) pr :=
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have hp1' : pr ∈ pairs (occ (pos u)) := by rw [← hpairs]; exact hp1
  have hle2 : oD (occ (pos u)) pr ≤ mx (occ (pos u)) :=
    Finset.le_sup (f := oD (occ (pos u))) hp1'
  have heq : oD (occ (pos u)) pr = oD (occ (pos v)) pr := by omega
  refine ⟨Finset.mem_filter.2 ⟨hp1', by omega⟩, fun y hy hys => ?_⟩
  have hfeq : (occ (pos v)).filter (fun x => x pr.1 ≠ pr.2) =
      (occ (pos u)).filter (fun x => x pr.1 ≠ pr.2) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hsub) heq.le
  have : y ∈ (occ (pos u)).filter (fun x => x pr.1 ≠ pr.2) := Finset.mem_filter.2 ⟨hy, hys⟩
  rw [← hfeq] at this
  exact (Finset.mem_filter.1 this).1

/-- **`S` changes within every epoch of T4.** -/
theorem st4_const_false {d : ℕ} {k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk)) {S : Finset (W d)}
    (h4 : 4 ≤ (free S).card) (hL1 : (L1 S).Nonempty) (hL2 : 2 ≤ (L2 S).card)
    (hL3 : L3 S = ∅) {τ : ℕ} (hc : ∀ u, τ ≤ u → u ≤ τ + k → occ (pos u) = S) : False := by
  classical
  obtain ⟨p0, hp0, hp0n⟩ := st4_exists_mover h4 hL1 hL2 hL3
  obtain ⟨p, hpM, hpmax⟩ := Finset.exists_max_image
    (S.filter (fun q => (ahFlips S q).Nonempty))
    (fun q => ((L2 S).filter (fun x => q x.1 = x.2)).card)
    ⟨p0, Finset.mem_filter.2 ⟨hp0, hp0n⟩⟩
  have hpS : p ∈ S := (Finset.mem_filter.1 hpM).1
  have hpn : (ahFlips S p).Nonempty := (Finset.mem_filter.1 hpM).2
  have hpT : p ∈ occ (pos (τ + k)) := by rw [hc _ (by omega) le_rfl]; exact hpS
  obtain ⟨r, hr⟩ := (mem_occ _ _).1 hpT
  obtain ⟨w, hw1, hw2, hw⟩ := rrAct_cover σ hk τ r
  have hidle : pos (τ + k) r = pos (w + 1) r := h.idle (by omega) r (fun u h1 h2 e => by
    have := rrAct_window_inj σ hk (s := τ) (t := u) (t' := w) (by omega) (by omega)
      (by omega) (by omega) (e.trans hw.symm)
    omega)
  have hl := h.lands w
  have hSw : occ (pos w) = S := hc w (by omega) (by omega)
  rw [hw, hSw, ← hidle, hr] at hl
  obtain ⟨q, hq⟩ : ∃ q, pos w r = q := ⟨_, rfl⟩
  rw [hq] at hl
  have hqS : q ∈ S := by rw [← hSw, ← hq]; exact (mem_occ _ _).2 ⟨r, rfl⟩
  by_cases hqp : q = p
  · rw [hqp] at hl; exact st4_not_mem_self hpn hl
  · have hqn := st4_moved hl (Ne.symm hqp)
    rcases st4_lands h4 hL1 hL2 hL3 hqS hl with e | ⟨l, u, hlu, hql, hpq, -⟩
    · exact hqp e.symm
    · have hle : ((L2 S).filter (fun x => q x.1 = x.2)).card ≤
          ((L2 S).filter (fun x => p x.1 = x.2)).card :=
        hpmax q (Finset.mem_filter.2 ⟨hqS, hqn⟩)
      apply absurd hle
      apply not_le.2
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(l, u), Finset.mem_filter.2 ⟨hlu, hql⟩, fun hx => ?_⟩
        have : p l = u := (Finset.mem_filter.1 hx).2
        rw [hpq, flip_apply_self, hql] at this
        cases u <;> simp at this
      · intro x hx
        have hx1 : x ∈ L2 S := (Finset.mem_filter.1 hx).1
        have hx2 : p x.1 = x.2 := (Finset.mem_filter.1 hx).2
        refine Finset.mem_filter.2 ⟨hx1, ?_⟩
        by_cases hxl : x.1 = l
        · exfalso
          obtain ⟨x1, x2⟩ := x
          simp only at hxl hx2
          rw [hxl] at hx1 hx2
          have e1 := st4_L1_coord (Finset.mem_filter.1 hlu).1 (Finset.mem_filter.1 hx1).1
          rw [hpq, flip_apply_self, hql, ← e1] at hx2
          cases u <;> simp at hx2
        · rw [hpq, flip_apply_ne _ hxl] at hx2
          exact hx2

/-- **After a node empties, T4 at the same `b` does not last another epoch.** -/
theorem st4_after_change {d : ℕ} {k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk)) {b τ : ℕ}
    (hT : ∀ u, τ ≤ u → u ≤ τ + 1 + k → St4At b (occ (pos u)))
    (hch : occ (pos (τ + 1)) ≠ occ (pos τ)) : False := by
  classical
  obtain ⟨hsub1, -, -⟩ := st4_window h hT (le_refl τ) (τ + 1) (by omega) (by omega)
  obtain ⟨a, haτ, ha1⟩ : ∃ a ∈ occ (pos τ), a ∉ occ (pos (τ + 1)) := by
    by_contra hno
    push Not at hno
    exact hch (Finset.Subset.antisymm hsub1 hno)
  -- `a` is on the `S`-side of every later cut of `L0`
  have hside : ∀ v, τ + 1 ≤ v → v ≤ τ + 1 + k → ∀ pr ∈ L0 (occ (pos v)), a pr.1 = pr.2 := by
    intro v h1 h2 pr hpr
    have h01 := (st4_L0_anti h hT (by omega : τ ≤ τ + 1) h1 h2 hpr).1
    by_contra hne
    exact ha1 ((st4_L0_anti h hT (le_refl τ) (by omega : τ ≤ τ + 1) (by omega) h01).2 a haτ hne)
  obtain ⟨-, -, -, -, hL2T, -⟩ := hT (τ + 1 + k) (by omega) le_rfl
  obtain ⟨⟨j, t⟩, hjt⟩ : (L2 (occ (pos (τ + 1 + k)))).Nonempty := Finset.card_pos.1 (by omega)
  have hjt0 : (j, t) ∈ L0 (occ (pos (τ + 1 + k))) :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 hjt).1).1
  have haj : a j = t := hside _ (by omega) le_rfl _ hjt0
  obtain ⟨-, -, -, hL1τ, -, hL3τ⟩ := hT τ le_rfl (by omega)
  have hjt0τ : (j, t) ∈ L0 (occ (pos τ)) :=
    (st4_L0_anti h hT le_rfl (by omega) le_rfl hjt0).1
  have hlt : oS (occ (pos (τ + 1))) (j, t) < oS (occ (pos τ)) (j, t) :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ hsub1)).2
      ⟨a, Finset.mem_filter.2 ⟨haτ, haj⟩, fun hx => ha1 (Finset.mem_filter.1 hx).1⟩)
  by_cases h3 : 3 ≤ oS (occ (pos τ)) (j, t)
  · have hjt1 : (j, t) ∈ L1 (occ (pos τ)) :=
      Finset.mem_filter.2 ⟨hjt0τ, st4_lt_of_L0 hL1τ hjt0τ⟩
    have hjt2 : (j, t) ∈ L2 (occ (pos τ)) := by
      refine Finset.mem_filter.2 ⟨hjt1, ?_⟩
      rintro (⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩) <;> omega
    have hpτ : flip a j ∈ occ (pos τ) := by
      by_contra hn
      have : (j, t) ∈ L3 (occ (pos τ)) := Finset.mem_filter.2 ⟨hjt2, a, haτ, haj, hn⟩
      rw [hL3τ] at this
      exact Finset.notMem_empty _ this
    have hpT : flip a j ∈ occ (pos (τ + 1 + k)) :=
      (st4_L0_anti h hT le_rfl (by omega) le_rfl hjt0).2 _ hpτ
        (by show flip a j j ≠ t; rw [flip_apply_self, haj]; cases t <;> simp)
    obtain ⟨r, hr⟩ := (mem_occ _ _).1 hpT
    obtain ⟨w, hw1, hw2, hw⟩ := rrAct_cover σ hk (τ + 1) r
    have hidle : pos (τ + 1 + k) r = pos (w + 1) r := h.idle (by omega) r (fun u h1 h2 e => by
      have := rrAct_window_inj σ hk (s := τ + 1) (t := u) (t' := w) (by omega) (by omega)
        (by omega) (by omega) (e.trans hw.symm)
      omega)
    have hl := h.lands w
    rw [hw, ← hidle, hr] at hl
    obtain ⟨-, h4w, -, hL1w, hL2w, hL3w⟩ := hT w (by omega) (by omega)
    have hsubw : occ (pos w) ⊆ occ (pos (τ + 1)) :=
      (st4_window h hT (by omega : τ ≤ τ + 1) w (by omega) (by omega)).1
    obtain ⟨hsubwτ, hfreew, -⟩ := st4_window h hT (le_refl τ) w (by omega) (by omega)
    have haw : a ∉ occ (pos w) := fun hin => ha1 (hsubw hin)
    have hqS : pos w r ∈ occ (pos w) := (mem_occ _ _).2 ⟨r, rfl⟩
    by_cases hqp : pos w r = flip a j
    · rw [hqp] at hl
      obtain ⟨x1, hx1, x2, hx2, hx12⟩ :=
        Finset.one_lt_card.1 (by omega : 1 < (L2 (occ (pos w))).card)
      have hex : ∃ m v, (m, v) ∈ L2 (occ (pos w)) ∧ m ≠ j := by
        by_cases e1 : x1.1 = j
        · refine ⟨x2.1, x2.2, hx2, fun e2 => hx12 ?_⟩
          have := st4_L1_coord (j := j) (x := x1.2) (y := x2.2)
            (by rw [← e1]; exact (Finset.mem_filter.1 hx1).1)
            (by rw [← e2]; exact (Finset.mem_filter.1 hx2).1)
          exact Prod.ext (e1.trans e2.symm) this
        · exact ⟨x1.1, x1.2, hx1, e1⟩
      obtain ⟨m, v, hmv, hmj⟩ := hex
      have hmv0 : (m, v) ∈ L0 (occ (pos w)) := (Finset.mem_filter.1 (Finset.mem_filter.1 hmv).1).1
      have hav : a m = v := hside w (by omega) (by omega) _ hmv0
      have haQ : inQb (occ (pos w)) a := by
        intro i hi y hy
        rw [hfreew] at hi
        exact st4_inQb_mem haτ i hi y (hsubwτ hy)
      have hmover := st4_mover h4w hL1w hL2w hL3w (p := flip a j) (k := j) hmv
        (by rw [flip_apply_ne _ hmj]; exact hav) (by rw [flip_flip]; exact haQ)
        (by rw [flip_flip]; exact hav) (by rw [flip_flip]; exact haw)
      exact st4_not_mem_self hmover hl
    · rcases st4_lands h4w hL1w hL2w hL3w hqS hl with e | ⟨l, u, hlu, hql, hpq, -⟩
      · exact hqp e.symm
      · by_cases hlj : l = j
        · rw [hlj] at hpq
          apply haw
          have : a = pos w r := by
            have := congrArg (fun z => flip z j) hpq
            simpa only [flip_flip] using this
          rw [this]
          exact hqS
        · have hlu0 : (l, u) ∈ L0 (occ (pos w)) :=
            (Finset.mem_filter.1 (Finset.mem_filter.1 hlu).1).1
          have hal : a l = u := hside w (by omega) (by omega) _ hlu0
          have : flip a j l = flip (pos w r) l l := by rw [hpq]
          rw [flip_apply_ne _ hlj, flip_apply_self, hql, hal] at this
          cases u <;> simp at this
  · push Not at h3
    have hconst : ∀ u, τ + 1 ≤ u → u ≤ τ + 1 + k → occ (pos u) = occ (pos (τ + 1)) := by
      intro u h1 h2
      have hsu := (st4_window h hT (by omega : τ ≤ τ + 1) u h1 h2).1
      apply Finset.Subset.antisymm hsu
      intro x hx
      have hjt0u : (j, t) ∈ L0 (occ (pos u)) :=
        (st4_L0_anti h hT (by omega : τ ≤ u) h2 le_rfl hjt0).1
      by_cases hxj : x j = t
      · have hjfree : j ∈ free (occ (pos u)) :=
          (Finset.mem_product.1 (Finset.mem_filter.1 hjt0u).1).1
        obtain ⟨y, hy, hyj⟩ := st4_side hjfree t
        have hcard : ((occ (pos (τ + 1))).filter (fun v => v j = t)).card ≤ 1 := by
          have : oS (occ (pos (τ + 1))) (j, t) ≤ 1 := by omega
          exact this
        have hyx : y = x := Finset.card_le_one.1 hcard y
          (Finset.mem_filter.2 ⟨hsu hy, hyj⟩) x (Finset.mem_filter.2 ⟨hx, hxj⟩)
        rw [← hyx]
        exact hy
      · exact (st4_L0_anti h hT (by omega : τ ≤ τ + 1) h1 h2 hjt0u).2 x hx hxj
    obtain ⟨-, h41, -, hL11, hL21, hL31⟩ := hT (τ + 1) (by omega) (by omega)
    exact st4_const_false h h41 hL11 hL21 hL31 (τ := τ + 1) hconst

/-- **Task T4 does not last `C` epochs at fixed `b`.** -/
theorem t4_stretch : ∃ C : ℕ, ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
    ¬ ∀ u, u ≤ C * k →
      ((free (occ (pos (t + u)))).card = (free (occ (pos t))).card ∧
        4 ≤ (free (occ (pos (t + u)))).card ∧
        (occ (pos (t + u))).card < 2 ^ (free (occ (pos (t + u)))).card ∧
        (L1 (occ (pos (t + u)))).Nonempty ∧ 2 ≤ (L2 (occ (pos (t + u)))).card ∧
        L3 (occ (pos (t + u))) = ∅) := by
  refine ⟨2, ?_⟩
  intro d k σ hk pos h t hall
  classical
  have hT : ∀ u, t ≤ u → u ≤ t + 2 * k →
      St4At (free (occ (pos t))).card (occ (pos u)) := by
    intro u h1 h2
    have := hall (u - t) (by omega)
    rw [show t + (u - t) = u by omega] at this
    exact this
  by_cases hc : ∀ u, t ≤ u → u ≤ t + k → occ (pos u) = occ (pos t)
  · obtain ⟨-, h4, -, hL1, hL2, hL3⟩ := hT t le_rfl (by omega)
    exact st4_const_false h h4 hL1 hL2 hL3 hc
  · obtain ⟨τ, hτ1, hτ2, hτ⟩ : ∃ τ, t ≤ τ ∧ τ < t + k ∧ occ (pos (τ + 1)) ≠ occ (pos τ) := by
      by_contra hno
      push Not at hno
      apply hc
      intro u h1 h2
      induction u, h1 using Nat.le_induction with
      | base => rfl
      | succ u hu ih => rw [hno u hu (by omega), ih (by omega)]
    exact st4_after_change h (τ := τ) (fun u h1 h2 => hT u (by omega) (by omega)) hτ

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
