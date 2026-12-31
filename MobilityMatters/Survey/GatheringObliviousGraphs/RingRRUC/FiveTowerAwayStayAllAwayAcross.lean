module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HolenearSpinstepCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AwaaBackward
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AwaaGroupBefore
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AwaaGroupOrder
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, the pair robots step away: case AllAwayAcross

Piece of hub task 1401 (`RingRRUC.fiveTower_awayStay`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` stays (the robot on `3`, and any robot later seeing `V3`, does not move).
Case: no robot of a four-node configuration can stay; ends only away from the hole, inners can move across.
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.

## The adversary (hub task 1463)

The round-robin order lists the robots of node `0` (group A), then those of node `1` (group B),
then those of node `3` (group C).  In even rounds the robots of A and C each step back by one
node (A: `V1` and then the inner view `F2m`/`F2p` across; C likewise) while B sees `V3` and
stays; in odd rounds B steps back and A, C see `V3` and stay.  After two rounds the start
configuration recurs rotated by `-1`.  Closed form (`awaa_pos`): round `R = 2u + q`, slot
`r`, robot of group `g` with rank `σ`:
`pos = base g - u - [g ≠ B ∧ q = 1] - [q = par g ∧ σ < r]`.
Every configuration reached has three or four occupied nodes, so no robot gathers.  The
four-node hypotheses `hE1`, `hE2`, `hI1`, `hI2` and `h2` are not needed: ends are never
activated, and the inner move across is given by `hX`.

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3 (p.5), this case | `fiveTower_awayStay_allAwayAcross` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The round-robin order lists the robots group by group (shared proof:
`Shared.group_order`). -/
theorem awaa_group_order {k : ℕ} (g : Fin k → Fin 3) :
    ∃ π : Equiv.Perm (Fin k), ∀ i j, g (π i) < g (π j) → i < j :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.group_order g

/-- For robots `j` and `a` in different groups (`hne`), the rank of `j` in the group order `π` is below the rank of `a` exactly when the group `g j` is below the group `g a`. This uses that `hπ` lists the groups of `π` in increasing order. -/
theorem awaa_group_before {k : ℕ} (g : Fin k → Fin 3) (π : Equiv.Perm (Fin k))
    (hπ : ∀ i j, g (π i) < g (π j) → i < j)
    {j a : Fin k} (hne : g j ≠ g a) :
    (π.symm j).val < (π.symm a).val ↔ g j < g a :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.group_before g π hπ hne


/-- The starting node of group `a` on an `n`-ring: group `0` starts at `0`, group `1` starts at `1`, and every other group (`a = 2`) starts at `3`. -/
def awaa_base (n : ℕ) (a : Fin 3) : ZMod n :=
  if a = 0 then 0 else if a = 1 then 1 else 3

/-- The parity flag of group `a`: `true` exactly for group `1` (the group starting at node `1`), and `false` for groups `0` and `2`. -/
def awaa_par (a : Fin 3) : Bool := decide (a = 1)

/-- A correction in `ZMod n` from the flags `q`, `p` and `f`: it contributes `1` when `p = false` and `q = true`, and another `1` when `q = p` and `f = true` (each contribution is `0` otherwise), and adds the two contributions. -/
def awaa_ec {n : ℕ} (q p f : Bool) : ZMod n :=
  (if p = false ∧ q = true then 1 else 0) + (if q = p ∧ f = true then 1 else 0)

/-- The offset, under round parity `q`, of a robot of group `b` relative to a robot of group `a`: the difference of their starting nodes `awaa_base n b - awaa_base n a`, corrected by `awaa_ec q (awaa_par b) (decide (b < a))` for the `b`-group robot and by `awaa_ec q (awaa_par a) false` for the `a`-group robot. -/
def awaa_off {n : ℕ} (q : Bool) (a b : Fin 3) : ZMod n :=
  awaa_base n b - awaa_base n a - awaa_ec q (awaa_par b) (decide (b < a)) +
    awaa_ec q (awaa_par a) false

/-- The offsets to robots in other groups, given the flag `mv`: when `mv = true` the offsets are `1` or `3`, and when `mv = false` they are `2` or `3`. -/
abbrev awaa_far {n : ℕ} (mv : Bool) (d : ZMod n) : Prop :=
  (mv = true ∧ (d = 1 ∨ d = 3)) ∨ (mv = false ∧ (d = 2 ∨ d = 3))

/-- On the `5`-ring (`hn : n = 5`), the offset `3` is nonzero in `ZMod n`. -/
theorem awaa_nodes {n : ℕ} (hn : n = 5) : (3 : ZMod n) ≠ 0 := by
  subst n
  decide

/-- On the `5`-ring (`hn : n = 5`), for every parity `q`, group `a` and offset `d`, `d` is a far offset for the flag `decide (q = awaa_par a)` exactly when `d` is the offset `awaa_off q a b` of some group `b` different from `a`. -/
theorem awaa_other_groups {n : ℕ} (hn : n = 5) :
    ∀ (q : Bool) (a : Fin 3) (d : ZMod n),
      awaa_far (decide (q = awaa_par a)) d ↔ ∃ b : Fin 3, b ≠ a ∧ awaa_off q a b = d := by
  subst n
  decide

/-- The offsets, given the flags `mv` and `moved`, that the active robot sees occupied: `0` for itself, the far offsets `awaa_far mv d` for robots in other groups, and `-1` when `mv = true` and `moved = true` for a robot of the same group that has already stepped back. -/
abbrev awaa_seen {n : ℕ} (mv moved : Bool) (d : ZMod n) : Prop :=
  d = 0 ∨ awaa_far mv d ∨ (mv = true ∧ d = -1 ∧ moved = true)

/-- The view indicator, as a function of the offset `z`, for the flags `mv`, `moved` and orientation `o`, given by the table: `(true, false, true)` marks `{0, 1, 3}`, `(true, false, false)` marks `{0, 2, 4}`, `(true, true, false)` marks `{0, 1, 2, 4}`, `(true, true, true)` marks `{0, 1, 3, 4}`, and every case with `mv = false` marks `{0, 2, 3}`; marked offsets give `1` and all others give `0`. -/
def awaa_code {n : ℕ} : Bool → Bool → Bool → (ZMod n → ℕ)
  | true, false, true => fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0
  | true, false, false => fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0
  | true, true, false => fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0
  | true, true, true => fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0
  | false, _, _ => fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0

/-- On the `5`-ring (`hn : n = 5`), for every `mv`, `moved`, `o`, reference node `p` and offset `z`, the indicator of `awaa_seen mv moved (p + sign o * z - p)` at `z` equals the table entry `awaa_code mv moved o z`. -/
theorem awaa_view_table {n : ℕ} (hn : n = 5) :
    ∀ (mv moved o : Bool) (p z : ZMod n),
      (if awaa_seen mv moved (p + sign o * z - p) then 1 else 0) = awaa_code mv moved o z := by
  subst n
  decide

/-- A backward step on the 5-ring (shared proof: `Shared.five_ring_backward`). -/
theorem awaa_backward {n : ℕ} (hn : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (j : Fin alg.robots) (p : ZMod n) (hp : c j = p)
    (o : Bool) (V : ZMod n → ℕ) (hV : view .none c p o = V)
    (ha : (o = true ∧ alg.move n V = .bwd) ∨ (o = false ∧ alg.move n V = .fwd)) :
    dest .none alg c o j = p - 1 :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.five_ring_backward hn alg c j p hp o V hV ha

/-- The robot activated at time `t` in the round-robin order `π`: `π` applied to the slot `t % k`, so the activations cycle through the robots in the order given by `π`. -/
def awaa_turn {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

theorem awaa_turn_rank {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) :
    (π.symm (awaa_turn hk π t)).val = t % k := by
  simp only [awaa_turn, Equiv.symm_apply_apply]

theorem awaa_turn_iff {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) :
    j = awaa_turn hk π t ↔ (π.symm j).val = t % k := by
  constructor
  · rintro rfl
    exact awaa_turn_rank hk π t
  · intro h
    have he : π.symm j = (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) := Fin.ext h
    simpa only [awaa_turn, Equiv.apply_symm_apply] using congrArg (fun i => π i) he

def awaa_schedule (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    ℕ → Set (Fin k) :=
  fun t => {awaa_turn hk π t}

theorem awaa_schedule_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (awaa_schedule k hk π) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.rr_schedule_allows axes hs ho k hk π


def awaa_rnd (k : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun t R => if t % k + 1 = k then R + 1 else R)

def awaa_q (k t : ℕ) : Bool := decide (awaa_rnd k t % 2 = 1)

def awaa_pos {n k : ℕ} (g : Fin k → Fin 3) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) : ZMod n :=
  awaa_base n (g j) - ((awaa_rnd k t / 2 : ℕ) : ZMod n) -
    awaa_ec (awaa_q k t) (awaa_par (g j)) (decide ((π.symm j).val < t % k))

theorem awaa_pos_step {n k : ℕ} (g : Fin k → Fin 3) (hk : 0 < k) (hk1 : 1 < k)
    (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    awaa_pos (n := n) g π (t + 1) j =
      if j = awaa_turn hk π t ∧ awaa_q k t = awaa_par (g j) then awaa_pos g π t j - 1
      else awaa_pos g π t j := by
  have hr := Nat.mod_lt t hk
  have hj := (π.symm j).isLt
  have hmod : (t + 1) % k = (t % k + 1) % k := by
    rw [Nat.add_mod t 1 k, Nat.mod_eq_of_lt hk1]
  have hR : awaa_rnd k (t + 1) =
      if t % k + 1 = k then awaa_rnd k t + 1 else awaa_rnd k t := rfl
  simp only [awaa_pos, awaa_q, awaa_turn_iff hk π t j]
  generalize awaa_par (g j) = p
  generalize awaa_base n (g j) = b
  by_cases hw : t % k + 1 = k
  · have hnext : (t + 1) % k = 0 := by rw [hmod, hw, Nat.mod_self]
    rw [hR, ite_eq_left hw, hnext]
    have hσ : (π.symm j).val = t % k ∨ (π.symm j).val < t % k := by omega
    generalize awaa_rnd k t = R
    rcases Nat.mod_two_eq_zero_or_one R with hq | hq
    · have h1 : (R + 1) / 2 = R / 2 := by omega
      have h2 : (R + 1) % 2 = 1 := by omega
      rw [h1, h2, hq]
      rcases hσ with hσ | hσ
      · cases p <;> simp [awaa_ec, hσ]
      · have hσ' : (π.symm j).val ≠ t % k := Nat.ne_of_lt hσ
        cases p <;> simp [awaa_ec, hσ, hσ']
    · have h1 : (R + 1) / 2 = R / 2 + 1 := by omega
      have h2 : (R + 1) % 2 = 0 := by omega
      rw [h1, h2, hq]
      rcases hσ with hσ | hσ
      · cases p <;> simp [awaa_ec, hσ] <;> ring
      · have hσ' : (π.symm j).val ≠ t % k := Nat.ne_of_lt hσ
        cases p <;> simp [awaa_ec, hσ, hσ'] <;> ring
  · have hnext : (t + 1) % k = t % k + 1 :=
      hmod.trans (Nat.mod_eq_of_lt (by omega))
    rw [hR, ite_eq_right hw, hnext]
    generalize awaa_rnd k t = R
    have hσ : (π.symm j).val = t % k ∨ (π.symm j).val < t % k ∨ t % k < (π.symm j).val := by
      omega
    rcases hσ with hσ | hσ | hσ
    · rcases Nat.mod_two_eq_zero_or_one R with hq | hq <;> rw [hq] <;> cases p <;>
        simp [awaa_ec, hσ]
    · have h1 : (π.symm j).val < t % k + 1 := by omega
      have h2 : (π.symm j).val ≠ t % k := by omega
      simp [h1, hσ, h2]
    · have h1 : ¬ (π.symm j).val < t % k + 1 := by omega
      have h2 : (π.symm j).val ≠ t % k := by omega
      have h3 : ¬ (π.symm j).val < t % k := by omega
      simp [h1, h3, h2]

theorem awaa_occupied {n k : ℕ} (h5 : n = 5) (g : Fin k → Fin 3)
    (hsurj : Function.Surjective g) (c : Fin k → ZMod n) (a : Fin k)
    (q : Bool) (rank : Fin k → ℕ) (cut : ℕ) (moved : Bool)
    (hmoved : moved = true ↔ ∃ j, g j = g a ∧ rank j < cut)
    (hsame : ∀ j, g j = g a → c j - c a =
      if decide (q = awaa_par (g a)) = true ∧ rank j < cut then -1 else 0)
    (hother : ∀ j, g j ≠ g a → c j - c a = awaa_off q (g a) (g j)) :
    ∀ x, awaa_seen (decide (q = awaa_par (g a))) moved (x - c a) ↔ ∃ j, c j = x := by
  have hcancel (j : Fin k) (x : ZMod n) (h : c j - c a = x - c a) : c j = x := by
    simpa only [sub_add_cancel] using congrArg (fun z : ZMod n => z + c a) h
  intro x
  unfold awaa_seen
  constructor
  · rintro (hx | hx | ⟨hmv, hx, hb⟩)
    · exact ⟨a, hcancel a x ((sub_self _).trans hx.symm)⟩
    · obtain ⟨b, hb, hd⟩ := (awaa_other_groups h5 q (g a) (x - c a)).1 hx
      obtain ⟨j, hj⟩ := hsurj b
      have hne : g j ≠ g a := by rwa [hj]
      exact ⟨j, hcancel j x (by rw [hother j hne, hj, hd])⟩
    · obtain ⟨j, hj, hjt⟩ := hmoved.mp hb
      exact ⟨j, hcancel j x (by rw [hsame j hj, ite_eq_left ⟨hmv, hjt⟩, hx])⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : g j = g a
    · by_cases hb : decide (q = awaa_par (g a)) = true ∧ rank j < cut
      · exact Or.inr (Or.inr
          ⟨hb.1, (hsame j hj).trans (ite_eq_left hb), hmoved.mpr ⟨j, hj, hb.2⟩⟩)
      · exact Or.inl ((hsame j hj).trans (ite_eq_right hb))
    · exact Or.inr (Or.inl ((awaa_other_groups h5 q (g a) (c j - c a)).2
          ⟨g j, hj, (hother j hj).symm⟩))

theorem awaa_round_occupied {n k : ℕ} (h5 : n = 5)
    (g : Fin k → Fin 3) (hsurj : Function.Surjective g) (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (hπ : ∀ i j, g (π i) < g (π j) → i < j) (t : ℕ) (moved : Bool)
    (hmoved : moved = true ↔
      ∃ j, g j = g (awaa_turn hk π t) ∧ (π.symm j).val < t % k) :
    ∀ x, awaa_seen (decide (awaa_q k t = awaa_par (g (awaa_turn hk π t)))) moved
        (x - awaa_pos (n := n) g π t (awaa_turn hk π t)) ↔
      ∃ j, awaa_pos g π t j = x := by
  let a := awaa_turn hk π t
  have ha : (π.symm a).val = t % k := awaa_turn_rank hk π t
  have hstay : ¬ (π.symm a).val < t % k := by
    rw [ha]
    exact lt_irrefl _
  refine awaa_occupied h5 g hsurj (awaa_pos g π t) a (awaa_q k t)
    (fun j => (π.symm j).val) (t % k) moved hmoved ?_ ?_
  · intro j hj
    simp only [awaa_pos, hstay, hj, decide_false]
    generalize awaa_q k t = q
    generalize awaa_par (g a) = p
    by_cases hjt : (π.symm j).val < t % k
    · cases q <;> cases p <;> simp [awaa_ec, hjt]
    · cases q <;> cases p <;> simp [awaa_ec, hjt]
  · intro j hj
    have hbefore : (π.symm j).val < t % k ↔ g j < g a := by
      rw [← ha]
      exact awaa_group_before g π hπ hj
    simp only [awaa_pos, awaa_off, hstay, decide_false]
    rw [decide_eq_decide.mpr hbefore]
    ring

theorem awaa_legal_step {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots) (mv moved : Bool)
    (hseen : ∀ x, awaa_seen mv moved (x - c a) ↔ ∃ j, c j = x)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hX : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) :
    (∃ o, dest .none alg c o a = if mv = true then c a - 1 else c a) ∧ ¬ Gathered c := by
  have hv (o : Bool) : view .none c (c a) o = awaa_code mv moved o := by
    let P (x : ZMod n) : Prop := awaa_seen mv moved (x - c a)
    let _inst : DecidablePred P := fun x =>
      inferInstanceAs (Decidable (awaa_seen mv moved (x - c a)))
    rw [tower5_view_indicator c P hseen (c a) o]
    funext z
    exact awaa_view_table h5 mv moved o (c a) z
  constructor
  · cases mv
    · refine ⟨true, ?_⟩
      simp only [dest, hv true, Bool.false_eq_true, ite_false]
      cases moved <;> simp [awaa_code, h3, Move.delta]
    · simp only [ite_true]
      cases moved
      · refine ⟨true, awaa_backward h5 alg c a (c a) rfl true _ (hv true)
          (Or.inl ⟨rfl, ?_⟩)⟩
        simpa only [awaa_code] using h1
      · rcases hX with hf | hb
        · refine ⟨false, awaa_backward h5 alg c a (c a) rfl false _ (hv false)
            (Or.inr ⟨rfl, ?_⟩)⟩
          simpa only [awaa_code] using hf
        · refine ⟨true, awaa_backward h5 alg c a (c a) rfl true _ (hv true)
            (Or.inl ⟨rfl, ?_⟩)⟩
          simpa only [awaa_code] using hb
  · intro hg
    have hd : (c a + 3) - c a = (3 : ZMod n) := by ring
    have h3s : awaa_seen mv moved ((c a + 3) - c a) := by
      rw [hd]
      refine Or.inr (Or.inl ?_)
      cases mv
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
    obtain ⟨j, hj⟩ := (hseen (c a + 3)).1 h3s
    have he : c a + 3 = c a := hj.symm.trans (hg j a)
    exact awaa_nodes h5 (hd.symm.trans (by rw [he, sub_self]))

theorem awaa_execution (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) (pos : ℕ → Fin alg.robots → ZMod w.n)
    (hstart : pos 0 = w.start alg.robots)
    (hidle : ∀ t j, j ≠ awaa_turn hk π t → pos (t + 1) j = pos t j)
    (hact : ∀ t, ∃ o, dest .none alg (pos t) o (awaa_turn hk π t) =
      pos (t + 1) (awaa_turn hk π t))
    (hng : ∀ t, ¬ Gathered (pos t)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  choose orient horient using hact
  refine ⟨⟨pos, awaa_schedule alg.robots hk π, fun t _ => orient t, hstart, ?_, ?_,
    awaa_schedule_allows axes hs ho alg.robots hk π⟩, ?_⟩
  · intro t j hj
    change j ∈ ({awaa_turn hk π t} : Set (Fin alg.robots)) at hj
    have he : j = awaa_turn hk π t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm]
    exact (horient t).symm
  · intro t j hj
    change j ∉ ({awaa_turn hk π t} : Set (Fin alg.robots)) at hj
    have he : j ≠ awaa_turn hk π t := by simpa only [Set.mem_singleton_iff] using hj
    exact hidle t j he
  · exact not_gathers_of_forall hng

/-- **The 5-ring tower start, the robot on 3 stays, the pair robots step away: AllAwayAcross** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_awayStay_allAwayAcross
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hX : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  -- The four-node end views and `V2` are never needed by this adversary.
  have _unused : _ ∧ _ ∧ _ ∧ _ ∧ _ := And.intro h2 (And.intro hE1 (And.intro hE2 (And.intro hI1 hI2)))
  obtain ⟨hall, ⟨i0, j0, hij, hi0, _⟩, ⟨i1, hi1⟩, ⟨i3, hi3⟩⟩ := hn
  have hne : (1 : ZMod w.n) ≠ 0 ∧ (3 : ZMod w.n) ≠ 0 ∧ (1 : ZMod w.n) ≠ 3 := by
    rw [h5]; decide
  obtain ⟨hne10, hne30, hne13⟩ := hne
  have hk1 : 1 < alg.robots := by
    have hi := i0.isLt
    have hj := j0.isLt
    by_contra! h
    apply hij
    apply Fin.ext
    omega
  have hk : 0 < alg.robots := by omega
  -- Groups: A = node 0, B = node 1, C = node 3, activated in that order in every round.
  let g (j : Fin alg.robots) : Fin 3 :=
    if w.start alg.robots j = 0 then 0 else if w.start alg.robots j = 1 then 1 else 2
  have hg0 (j) (h : w.start alg.robots j = 0) : g j = 0 := by simp [g, h]
  have hg1 (j) (h : w.start alg.robots j = 1) : g j = 1 := by simp [g, h, hne10]
  have hg3 (j) (h : w.start alg.robots j = 3) : g j = 2 := by simp [g, h, hne30, hne13.symm]
  have hbase (j) : awaa_base w.n (g j) = w.start alg.robots j := by
    rcases hall j with h | h | h
    · rw [hg0 j h, h]; rfl
    · rw [hg1 j h, h]; rfl
    · rw [hg3 j h, h]; rfl
  have hsurj : Function.Surjective g := by
    intro a
    fin_cases a
    · exact ⟨i0, hg0 i0 hi0⟩
    · exact ⟨i1, hg1 i1 hi1⟩
    · exact ⟨i3, hg3 i3 hi3⟩
  obtain ⟨π, hπ⟩ := awaa_group_order g
  refine awaa_execution axes hm hs ho alg w hk π (awaa_pos g π) ?_ ?_ ?_ ?_
  · funext j
    have h0 : awaa_rnd alg.robots 0 = 0 := rfl
    simp [awaa_pos, awaa_q, h0, awaa_ec, hbase]
  · intro t j hj
    rw [awaa_pos_step g hk hk1 π t j, ite_eq_right (fun h => hj h.1)]
  · intro t
    obtain ⟨moved, hmoved⟩ := tower5_exists_flag
      (∃ j, g j = g (awaa_turn hk π t) ∧ (π.symm j).val < t % alg.robots)
    obtain ⟨⟨o, ho'⟩, _⟩ := awaa_legal_step h5 alg (awaa_pos g π t) (awaa_turn hk π t) _ moved
      (awaa_round_occupied h5 g hsurj hk π hπ t moved hmoved) (h5 ▸ h3) (h5 ▸ h1) (h5 ▸ hX)
    refine ⟨o, ?_⟩
    rw [ho', awaa_pos_step g hk hk1 π t (awaa_turn hk π t)]
    by_cases hc : awaa_q alg.robots t = awaa_par (g (awaa_turn hk π t))
    · simp [hc]
    · simp [hc]
  · intro t
    obtain ⟨moved, hmoved⟩ := tower5_exists_flag
      (∃ j, g j = g (awaa_turn hk π t) ∧ (π.symm j).val < t % alg.robots)
    exact (awaa_legal_step h5 alg (awaa_pos g π t) (awaa_turn hk π t) _ moved
      (awaa_round_occupied h5 g hsurj hk π hπ t moved hmoved) (h5 ▸ h3) (h5 ▸ h1) (h5 ▸ hX)).2

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
