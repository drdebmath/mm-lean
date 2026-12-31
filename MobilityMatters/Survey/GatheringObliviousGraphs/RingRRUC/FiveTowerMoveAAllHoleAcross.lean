module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HolenearSpinstepCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AwaaBackward
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AwaaGroupBefore
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AwaaGroupOrder
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, the pair robots step away: case AllHoleAcross

Piece of hub task 1404 (`RingRRUC.fiveTower_moveA`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` moves (the adversary picks the side).
Case: no robot of a four-node configuration can stay; ends can move into the hole, inners can move across.
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The round-robin order lists the robots group by group (shared proof:
`Shared.group_order`). -/
theorem ahac_group_order {k : ℕ} (g : Fin k → Fin 3) :
    ∃ π : Equiv.Perm (Fin k), ∀ i j, g (π i) < g (π j) → i < j :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.group_order g

/-- Rank comparison for a round-robin order `π` that lists robots group by group (`hπ`, with groups given by `g`). For robots `j` and `a` in different groups (`hne : g j ≠ g a`), the position of `j` in the order, `(π.symm j).val`, is smaller than that of `a` exactly when `g j < g a`. Shared proof: `Shared.group_before`. -/
theorem ahac_group_before {k : ℕ} (g : Fin k → Fin 3) (π : Equiv.Perm (Fin k))
    (hπ : ∀ i j, g (π i) < g (π j) → i < j)
    {j a : Fin k} (hne : g j ≠ g a) :
    (π.symm j).val < (π.symm a).val ↔ g j < g a :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.group_before g π hπ hne

/-- The start node of group `a : Fin 3` on the `n`-ring: group `0` sits on node `0`, group `1` on node `3`, group `2` on node `1`. -/
def ahac_base (n : ℕ) (a : Fin 3) : ZMod n :=
  if a = 0 then 0 else if a = 1 then 3 else 1

/-- On the 5-ring (`hn : n = 5`) the three start nodes `0`, `1`, `3` are pairwise distinct: `1 ≠ 0`, `3 ≠ 0` and `1 ≠ 3` in `ZMod n`. -/
theorem ahac_nodes {n : ℕ} (hn : n = 5) :
    (1 : ZMod n) ≠ 0 ∧ (3 : ZMod n) ≠ 0 ∧ (1 : ZMod n) ≠ 3 := by
  subst n
  decide

/-- On the 5-ring (`hn : n = 5`), for every group `a` and offset `d : ZMod n`: `d` is `1` or `3` exactly when some other group `b ≠ a` lies at offset `d` from `a`, where the node of `b` is `ahac_base n b`, lowered by one if `b < a` (the robots of an earlier group have already stepped back once), and the node of `a` is `ahac_base n a`. -/
theorem ahac_other_groups {n : ℕ} (hn : n = 5) :
    ∀ (a : Fin 3) (d : ZMod n), (d = 1 ∨ d = 3) ↔
      ∃ b : Fin 3, b ≠ a ∧
        ahac_base n b - (if b < a then 1 else 0) - ahac_base n a = d := by
  subst n
  decide

/-- The offsets `d` (measured from the active robot) at which a robot is seen: `0`, `1` and `3` always, and `-1` only when a robot of the active robot's group has already moved (`moved = true`). -/
abbrev ahac_seen {n : ℕ} (moved : Bool) (d : ZMod n) : Prop :=
  d = 0 ∨ d = 1 ∨ d = 3 ∨ (d = -1 ∧ moved = true)

/-- The view of the active robot as a 0/1 indicator on `ZMod n`, indexed by `moved` and the orientation bit `o`: the occupied offsets are `{0,1,3}` for `(false, true)`, `{0,2,4}` for `(false, false)`, `{0,1,2,4}` for `(true, false)` and `{0,1,3,4}` for `(true, true)`. -/
def ahac_view_code {n : ℕ} : Bool → Bool → (ZMod n → ℕ)
  | false, true => fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0
  | false, false => fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0
  | true, false => fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0
  | true, true => fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0

/-- On the 5-ring (`hn : n = 5`), for every `moved`, orientation `o`, position `p` and node `z`, the indicator of `ahac_seen moved` read at offset `p + sign o * z - p` equals `ahac_view_code moved o z`; i.e. the oriented view of the active robot is given by the table `ahac_view_code`. -/
theorem ahac_view_table {n : ℕ} (hn : n = 5) :
    ∀ (moved o : Bool) (p z : ZMod n),
      (if ahac_seen moved (p + sign o * z - p) then 1 else 0) =
        ahac_view_code moved o z := by
  subst n
  decide

/-- A backward step on the 5-ring (shared proof: `Shared.five_ring_backward`). -/
theorem ahac_backward {n : ℕ} (hn : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (j : Fin alg.robots) (p : ZMod n) (hp : c j = p)
    (o : Bool) (V : ZMod n → ℕ) (hV : view .none c p o = V)
    (ha : (o = true ∧ alg.move n V = .bwd) ∨ (o = false ∧ alg.move n V = .fwd)) :
    dest .none alg c o j = p - 1 :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.five_ring_backward hn alg c j p hp o V hV ha

/-- The robot activated at round `t` (with `hk : 0 < k`): the one at position `t % k` of the round-robin order `π`. -/
def ahac_turn {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

/-- The robot `ahac_turn hk π t` has position `t % k` in the round-robin order: `(π.symm (ahac_turn hk π t)).val = t % k`. -/
theorem ahac_turn_rank {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) :
    (π.symm (ahac_turn hk π t)).val = t % k := by
  simp only [ahac_turn, Equiv.symm_apply_apply]

/-- A robot `j` is the robot activated at round `t` exactly when its position in the order is `t % k`: `j = ahac_turn hk π t ↔ (π.symm j).val = t % k`. -/
theorem ahac_turn_iff {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) :
    j = ahac_turn hk π t ↔ (π.symm j).val = t % k := by
  constructor
  · rintro rfl
    exact ahac_turn_rank hk π t
  · intro h
    have he : π.symm j = (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) := Fin.ext h
    simpa only [ahac_turn, Equiv.apply_symm_apply] using congrArg (fun i => π i) he

/-- The sequential round-robin schedule of `k` robots for the order `π`: at round `t` the activated set is the singleton `{ahac_turn hk π t}`. -/
def ahac_schedule (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    ℕ → Set (Fin k) :=
  fun t => {ahac_turn hk π t}

/-- If the axes are sequential (`hs`) with round-robin order (`ho`), then `ahac_schedule k hk π` is allowed by the scheduler: every robot is activated infinitely often, and the activation order is the fixed cyclic order `π`. -/
theorem ahac_schedule_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (ahac_schedule k hk π) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.rr_schedule_allows axes hs ho k hk π

def ahac_shift (n k : ℕ) : ℕ → ZMod n :=
  Nat.rec 0 (fun t s => if t % k + 1 = k then s + 1 else s)

def ahac_pos {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) : ZMod n :=
  s j - ahac_shift n k t - (if (π.symm j).val < t % k then 1 else 0)

theorem ahac_pos_step {n k : ℕ} (s : Fin k → ZMod n) (hk : 0 < k) (hk1 : 1 < k)
    (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    ahac_pos s π (t + 1) j =
      if j = ahac_turn hk π t then ahac_pos s π t j - 1 else ahac_pos s π t j := by
  have hr := Nat.mod_lt t hk
  have hj := (π.symm j).isLt
  have hmod : (t + 1) % k = (t % k + 1) % k := by
    rw [Nat.add_mod t 1 k, Nat.mod_eq_of_lt hk1]
  have hshift : ahac_shift n k (t + 1) =
      if t % k + 1 = k then ahac_shift n k t + 1 else ahac_shift n k t := rfl
  simp only [ahac_pos, hshift, ahac_turn_iff hk π t j]
  by_cases hw : t % k + 1 = k
  · have hnext : (t + 1) % k = 0 := by rw [hmod, hw, Nat.mod_self]
    have hzero : ¬ (π.symm j).val < 0 := by omega
    rw [if_pos hw, hnext]
    by_cases he : (π.symm j).val = t % k
    · have hb : ¬ (π.symm j).val < t % k := by omega
      simp only [if_neg hzero, if_neg hb, if_pos he, sub_zero] <;> ring
    · have hb : (π.symm j).val < t % k := by omega
      simp only [if_neg hzero, if_pos hb, if_neg he, sub_zero] <;> ring
  · have hnext : (t + 1) % k = t % k + 1 :=
      hmod.trans (Nat.mod_eq_of_lt (by omega))
    rw [if_neg hw, hnext]
    by_cases he : (π.symm j).val = t % k
    · have hb : (π.symm j).val < t % k + 1 := by omega
      have hn : ¬ (π.symm j).val < t % k := by omega
      simp only [if_pos hb, if_neg hn, if_pos he, sub_zero]
    · have hb : (π.symm j).val < t % k + 1 ↔ (π.symm j).val < t % k := by omega
      simp only [hb, if_neg he]

theorem ahac_occupied {n k : ℕ} (h5 : n = 5) (g : Fin k → Fin 3)
    (hsurj : Function.Surjective g) (c : Fin k → ZMod n) (a : Fin k)
    (rank : Fin k → ℕ) (cut : ℕ) (moved : Bool)
    (hmoved : moved = true ↔ ∃ j, g j = g a ∧ rank j < cut)
    (hsame : ∀ j, g j = g a → c j - c a = if rank j < cut then -1 else 0)
    (hother : ∀ j, g j ≠ g a → c j - c a =
      ahac_base n (g j) - (if g j < g a then 1 else 0) - ahac_base n (g a)) :
    ∀ x, ahac_seen moved (x - c a) ↔ ∃ j, c j = x := by
  have hcancel (j : Fin k) (x : ZMod n) (h : c j - c a = x - c a) : c j = x := by
    simpa only [sub_add_cancel] using congrArg (fun z : ZMod n => z + c a) h
  have hpair (x : ZMod n) (hx : x - c a = 1 ∨ x - c a = 3) : ∃ j, c j = x := by
    obtain ⟨b, hb, hd⟩ := (ahac_other_groups h5 (g a) (x - c a)).1 hx
    obtain ⟨j, hj⟩ := hsurj b
    have hne : g j ≠ g a := by rwa [hj]
    exact ⟨j, hcancel j x (by rw [hother j hne, hj, hd])⟩
  intro x
  unfold ahac_seen
  constructor
  · rintro (hx | hx | hx | ⟨hx, hb⟩)
    · exact ⟨a, hcancel a x ((sub_self _).trans hx.symm)⟩
    · exact hpair x (Or.inl hx)
    · exact hpair x (Or.inr hx)
    · obtain ⟨j, hj, hjt⟩ := hmoved.mp hb
      exact ⟨j, hcancel j x (by rw [hsame j hj, if_pos hjt, hx])⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : g j = g a
    · by_cases hb : rank j < cut
      · exact Or.inr (Or.inr (Or.inr
          ⟨(hsame j hj).trans (if_pos hb), hmoved.mpr ⟨j, hj, hb⟩⟩))
      · exact Or.inl ((hsame j hj).trans (if_neg hb))
    · rcases (ahac_other_groups h5 (g a) (c j - c a)).2
          ⟨g j, hj, (hother j hj).symm⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))

theorem ahac_round_occupied {n k : ℕ} (h5 : n = 5) (s : Fin k → ZMod n)
    (g : Fin k → Fin 3) (hsurj : Function.Surjective g)
    (hb : ∀ j, ahac_base n (g j) = s j) (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (hπ : ∀ i j, g (π i) < g (π j) → i < j) (t : ℕ) (moved : Bool)
    (hmoved : moved = true ↔
      ∃ j, g j = g (ahac_turn hk π t) ∧ (π.symm j).val < t % k) :
    ∀ x, ahac_seen moved (x - ahac_pos s π t (ahac_turn hk π t)) ↔
      ∃ j, ahac_pos s π t j = x := by
  let a := ahac_turn hk π t
  have ha : (π.symm a).val = t % k := ahac_turn_rank hk π t
  have hstay : ¬ (π.symm a).val < t % k := by
    rw [ha]
    exact lt_irrefl _
  refine ahac_occupied h5 g hsurj (ahac_pos s π t) a
    (fun j => (π.symm j).val) (t % k) moved hmoved ?_ ?_
  · intro j hj
    simp only [ahac_pos, if_neg hstay, sub_zero, ← hb, hj]
    by_cases hjt : (π.symm j).val < t % k
    · simp only [if_pos hjt] <;> ring
    · simp only [if_neg hjt, sub_zero, sub_self]
  · intro j hj
    have hbefore : (π.symm j).val < t % k ↔ g j < g a := by
      rw [← ha]
      exact ahac_group_before g π hπ hj
    simp only [ahac_pos, if_neg hstay, sub_zero, ← hb, hbefore]
    ring

theorem ahac_legal_step {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots) (moved : Bool)
    (hseen : ∀ x, ahac_seen moved (x - c a) ↔ ∃ j, c j = x)
    (h1 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hX : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) :
    (∃ o, dest .none alg c o a = c a - 1) ∧ ¬ Gathered c := by
  have hv (o : Bool) : view .none c (c a) o = ahac_view_code moved o := by
    let P (x : ZMod n) : Prop := ahac_seen moved (x - c a)
    letI : DecidablePred P := fun x =>
      inferInstanceAs (Decidable (ahac_seen moved (x - c a)))
    rw [tower5_view_indicator c P hseen (c a) o]
    funext z
    exact ahac_view_table h5 moved o (c a) z
  constructor
  · cases moved
    · refine ⟨true, ahac_backward h5 alg c a (c a) rfl true _ (hv true)
        (Or.inl ⟨rfl, ?_⟩)⟩
      simpa only [ahac_view_code] using h1
    · rcases hX with hf | hb
      · refine ⟨false, ahac_backward h5 alg c a (c a) rfl false _ (hv false)
          (Or.inr ⟨rfl, ?_⟩)⟩
        simpa only [ahac_view_code] using hf
      · refine ⟨true, ahac_backward h5 alg c a (c a) rfl true _ (hv true)
          (Or.inl ⟨rfl, ?_⟩)⟩
        simpa only [ahac_view_code] using hb
  · intro hg
    have hd : (c a + 1) - c a = (1 : ZMod n) := by ring
    obtain ⟨j, hj⟩ := (hseen (c a + 1)).1 (Or.inr (Or.inl hd))
    have he : c a + 1 = c a := hj.symm.trans (hg j a)
    exact (ahac_nodes h5).1 (hd.symm.trans (by rw [he, sub_self]))

theorem ahac_execution (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots) (hk1 : 1 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots))
    (hround : ∀ t,
      (∃ o, dest .none alg (ahac_pos (w.start alg.robots) π t) o (ahac_turn hk π t) =
        ahac_pos (w.start alg.robots) π t (ahac_turn hk π t) - 1) ∧
      ¬ Gathered (ahac_pos (w.start alg.robots) π t)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  let pos := ahac_pos (w.start alg.robots) π
  let turn := ahac_turn hk π
  have hstep (t : ℕ) (j : Fin alg.robots) :
      pos (t + 1) j = if j = turn t then pos t j - 1 else pos t j :=
    ahac_pos_step (w.start alg.robots) hk hk1 π t j
  have hmove (t : ℕ) : ∃ o, dest .none alg (pos t) o (turn t) = pos t (turn t) - 1 :=
    (hround t).1
  choose orient horient using hmove
  refine ⟨⟨pos, ahac_schedule alg.robots hk π, fun t _ => orient t, ?_, ?_, ?_,
    ahac_schedule_allows axes hs ho alg.robots hk π⟩, ?_⟩
  · funext j
    simp [pos, ahac_pos, ahac_shift]
  · intro t j hj
    change j ∈ ({turn t} : Set (Fin alg.robots)) at hj
    have he : j = turn t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm, hstep, if_pos rfl]
    exact (horient t).symm
  · intro t j hj
    change j ∉ ({turn t} : Set (Fin alg.robots)) at hj
    have he : j ≠ turn t := by simpa only [Set.mem_singleton_iff] using hj
    rw [hstep, if_neg he]
  · exact not_gathers_of_forall (fun t => (hround t).2)

/-- **The 5-ring tower start, the pair robots step away: AllHoleAcross** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_moveA_allHoleAcross
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hH : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hX : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨i0, j0, hij, hi0, _⟩, ⟨i1, hi1⟩, ⟨i3, hi3⟩⟩ := hn
  obtain ⟨hne10, hne30, hne13⟩ := ahac_nodes h5
  have hk1 : 1 < alg.robots := by
    have hi := i0.isLt
    have hj := j0.isLt
    by_contra! h
    apply hij
    apply Fin.ext
    omega
  have hk : 0 < alg.robots := by omega
  -- Activate the robots from original nodes 0, 3, and 1 in that order in every cycle.
  let g (j : Fin alg.robots) : Fin 3 :=
    if w.start alg.robots j = 0 then 0 else if w.start alg.robots j = 3 then 1 else 2
  have hg0 (j) (h : w.start alg.robots j = 0) : g j = 0 := by simp [g, h]
  have hg3 (j) (h : w.start alg.robots j = 3) : g j = 1 := by simp [g, h, hne30]
  have hg1 (j) (h : w.start alg.robots j = 1) : g j = 2 := by simp [g, h, hne10, hne13]
  have hbase (j) : ahac_base w.n (g j) = w.start alg.robots j := by
    rcases hall j with h | h | h
    · rw [hg0 j h, h] <;> rfl
    · rw [hg1 j h, h] <;> rfl
    · rw [hg3 j h, h] <;> rfl
  have hsurj : Function.Surjective g := by
    intro a
    fin_cases a
    · exact ⟨i0, hg0 i0 hi0⟩
    · exact ⟨i3, hg3 i3 hi3⟩
    · exact ⟨i1, hg1 i1 hi1⟩
  obtain ⟨π, hπ⟩ := ahac_group_order g
  refine ahac_execution axes hm hs ho alg w hk hk1 π ?_
  intro t
  obtain ⟨moved, hmoved⟩ := tower5_exists_flag
    (∃ j, g j = g (ahac_turn hk π t) ∧ (π.symm j).val < t % alg.robots)
  exact ahac_legal_step h5 alg (ahac_pos (w.start alg.robots) π t) (ahac_turn hk π t)
    moved (ahac_round_occupied h5 (w.start alg.robots) g hsurj hbase hk π hπ t moved hmoved)
    h1 hX

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
