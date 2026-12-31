module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Awntick
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Awnorder

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, the pair robots step away: case AllAwayNear

Piece of hub task 1401 (`RingRRUC.fiveTower_awayStay`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` stays (the robot on `3`, and any robot later seeing `V3`, does not move).
Case: no robot of a four-node configuration can stay; ends only away from the hole, inners only near.
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ### The adversary

The round-robin order lists the `T` robots on `0`, then the robots on `1` (up to index `N`),
then the robots on `3` (`2 ≤ T < N < k`).  Time is cut into macro steps of `k + 1` rounds;
in macro step `q` the robot of index `i` has offset `o ≡ i - q (mod k)`, and the robots are
activated in the order of their offsets `0, …, k - 1`, then the robot of offset `0` once more.
At the start of macro step `q` the configuration is the shape `{q, q+1, q+3}`: offsets `< P`
on `q` (`P = T` for `q = 0`, `N - 1` afterwards), offsets `< N` on `q + 1`, the rest on `q + 3`.
During the macro step: offset `0` steps `q → q + 4` (view `V1`), the other robots of `q` step
to `q + 1` (view `F2m`), the robots of `q + 1` stay (view `V3`), the first robot of `q + 3`
steps to `q + 2` (view `V1`), the others to `q + 4` (view `F2m`), and the extra activation of
offset `0` (on `q + 4`) sees `V3` and stays.  The result is the shape `{q+1, q+2, q+4}` of macro
step `q + 1`.  Only the views `V1`, `V3`, `F2m` occur (hypotheses `h1`, `h3`, `hI2`); every
configuration has three or four occupied nodes, so the robots never gather.

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Theorem III.3, p.5 (this case of the 5-ring tower start) | `fiveTower_awayStay_allAwayNear` | PROVED |
-/

/-- The offset, in macro step `q`, of the robot of index `i` among `k` robots: `(i + (k - 1) * q) % k`, i.e. the residue `o` with `o ≡ i - q (mod k)`. As `q` increases by one, the offset decreases by one modulo `k` (see `awnOff_succ`). -/
def awnOff (k q i : ℕ) : ℕ := (i + (k - 1) * q) % k

/-- With `0 < k`, the offset `awnOff k q i` of robot `i` in macro step `q` is a residue modulo `k`, hence `< k`. -/
private theorem awnOff_lt {k : ℕ} (hk : 0 < k) (q i : ℕ) : awnOff k q i < k := Nat.mod_lt _ hk

/-- The defining congruence of `awnOff`: with `0 < k`, adding the macro step `q` to the offset of robot `i` recovers `i` modulo `k`, i.e. `awnOff k q i ≡ i - q (mod k)`. -/
private theorem awnOff_spec {k : ℕ} (hk : 0 < k) (q i : ℕ) :
    (awnOff k q i + q) % k = i % k := by
  unfold awnOff
  have h1 : i + (k - 1) * q + q = i + k * q := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [Nat.mod_add_mod, h1, Nat.add_mul_mod_self_left]

/-- Uniqueness of the offset: with `0 < k`, if `o < k` and `o` satisfies the same congruence as `awnOff k q i` (namely `(o + q) % k = i % k`), then `awnOff k q i = o`. -/
private theorem awnOff_eq {k : ℕ} (hk : 0 < k) (q i o : ℕ) (ho : o < k)
    (h : (o + q) % k = i % k) : awnOff k q i = o := by
  have h2 : (awnOff k q i + q) % k = (o + q) % k := (awnOff_spec hk q i).trans h.symm
  have h3 : awnOff k q i % k = o % k := Nat.ModEq.add_right_cancel' q h2
  rwa [Nat.mod_eq_of_lt (awnOff_lt hk q i), Nat.mod_eq_of_lt ho] at h3

/-- The offset of robot `i` in the next macro step: it wraps from `0` to `k - 1` and otherwise decreases by one, reflecting `o ≡ i - q (mod k)`. -/
private theorem awnOff_succ {k : ℕ} (hk : 0 < k) (q i : ℕ) :
    awnOff k (q + 1) i = if awnOff k q i = 0 then k - 1 else awnOff k q i - 1 := by
  have hs := awnOff_spec hk q i
  have hl := awnOff_lt hk q i
  apply awnOff_eq hk
  · split_ifs <;> omega
  · split_ifs with h0
    · rw [h0, Nat.zero_add] at hs
      rw [show k - 1 + (q + 1) = q + k * 1 by omega, Nat.add_mul_mod_self_left, hs]
    · rw [show awnOff k q i - 1 + (q + 1) = awnOff k q i + q by omega, hs]

/-- The offset at absolute time `t`: writing `t` as macro step `t / (k + 1)` with within-step position `t % (k + 1)`, the offset of the robot indexed by `t % k` is `t % (k + 1) % k` — the within-step position reduced modulo `k`. -/
private theorem awnOff_time {k : ℕ} (hk : 0 < k) (t : ℕ) :
    awnOff k (t / (k + 1)) (t % k) = t % (k + 1) % k := by
  apply awnOff_eq hk _ _ _ (Nat.mod_lt _ hk)
  have ht : t = t % (k + 1) + t / (k + 1) + k * (t / (k + 1)) := by
    have := Nat.mod_add_div t (k + 1)
    rw [← this]
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < k + 1), Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.mod_mod]
    ring
  rw [Nat.mod_add_mod, Nat.mod_mod]
  conv_rhs => rw [ht]
  rw [Nat.add_mul_mod_self_left]

/-- Division and remainder for `t = r + k * q`: with `0 < k` and `r < k`, `t / k = q` and `t % k = r`. -/
private theorem awnDivMod {k q r t : ℕ} (hk : 0 < k) (hr : r < k)
    (ht : t = r + k * q) : t / k = q ∧ t % k = r :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.tick_div_mod hk hr ht

/-- One step of the counter `t ↦ t + 1` modulo `k` (with `0 < k`): either the quotient `t / k` stays the same and the remainder increases by one, or the remainder wraps from `k - 1` to `0` and the quotient increases by one. -/
private theorem awnTick (k t : ℕ) (hk : 0 < k) :
    ((t + 1) / k = t / k ∧ (t + 1) % k = t % k + 1) ∨
    ((t + 1) / k = t / k + 1 ∧ (t + 1) % k = 0 ∧ t % k + 1 = k) :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.tick_step k t hk

/-- Sorting by a key: for any `g : Fin k → ℕ` there is a permutation `e` of `Fin k` that is strictly order-preserving in values — `g i < g j` implies `(e i).val < (e j).val`. -/
private theorem awnOrder {k : ℕ} (g : Fin k → ℕ) :
    ∃ e : Equiv.Perm (Fin k), ∀ i j, g i < g j → (e i).val < (e j).val :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.exists_perm_val_lt_of_lt g

/-- Rank of `j` under the order-preserving permutation `e` (hypothesis `he`): `(e j).val` is less than the number of indices `i` with `G i ≤ c` if and only if `G j ≤ c`. -/
private theorem awnRank {k : ℕ} (G : Fin k → ℕ) (e : Equiv.Perm (Fin k))
    (he : ∀ i j, G i < G j → (e i).val < (e j).val) (c : ℕ) (j : Fin k) :
    (e j).val < (Finset.univ.filter (fun i => G i ≤ c)).card ↔ G j ≤ c := by
  constructor
  · intro h
    by_contra hc
    have hle : (Finset.univ.filter (fun i => G i ≤ c)).card ≤
        (Finset.range (e j).val).card := by
      apply Finset.card_le_card_of_injOn (fun i => (e i).val)
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          Finset.mem_filter] at hi
        simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio]
        exact he i j (by omega)
      · intro x _ y _ hxy
        exact e.injective (Fin.ext hxy)
    rw [Finset.card_range] at hle
    omega
  · intro hc
    have hjk := (e j).isLt
    have hle : (Finset.range ((e j).val + 1)).card ≤
        (Finset.univ.filter (fun i => G i ≤ c)).card := by
      apply Finset.card_le_card_of_injOn (fun x => if hx : x < k then e.symm ⟨x, hx⟩ else j)
      · intro x hx
        simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range] at hx
        have hxk : x < k := by omega
        simp only [dif_pos hxk, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq]
        by_contra hlt
        have := he j (e.symm ⟨x, hxk⟩) (by omega)
        simp only [Equiv.apply_symm_apply] at this
        omega
      · intro x hx y hy hxy
        simp only [Finset.coe_range, Set.mem_Iio] at hx hy
        have hxk : x < k := by omega
        have hyk : y < k := by omega
        simp only [dif_pos hxk, dif_pos hyk] at hxy
        have := congrArg Fin.val (e.symm.injective hxy)
        simpa using this
    rw [Finset.card_range] at hle
    omega

/-- The node (shifted by the macro step) of a robot of offset `o` that has moved. -/
def awnAct {n : ℕ} (N o : ℕ) : ZMod n :=
  if o = 0 then 4 else if o < N then 1 else if o = N then 2 else 4

/-- The node (shifted by the macro step) of a robot of offset `o` that has not moved yet. -/
def awnUn {n : ℕ} (P N o : ℕ) : ZMod n :=
  if o < P then 0 else if o < N then 1 else 3

/-- The shifted node of the robot of offset `o` after `s` activations within the current macro step: `awnAct N o` (its destination) if `o < s`, i.e. it has already been activated, and `awnUn P N o` (its starting node of the macro step) otherwise. -/
def awnB {n : ℕ} (P N o s : ℕ) : ZMod n :=
  if o < s then awnAct N o else awnUn P N o

/-- The number `P` of offsets on the first occupied node at the start of macro step `q`: `T` in the initial macro step `q = 0`, and `N - 1` in every later macro step. -/
def awnP (T N q : ℕ) : ℕ := if q = 0 then T else N - 1

def awnPos {n k : ℕ} (e : Equiv.Perm (Fin k)) (T N t : ℕ) (j : Fin k) : ZMod n :=
  ((t / (k + 1) : ℕ) : ZMod n) +
    awnB (awnP T N (t / (k + 1))) N (awnOff k (t / (k + 1)) (e j).val) (t % (k + 1))

def awnR {k : ℕ} (hk : 0 < k) (e : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  e.symm ⟨t % k, Nat.mod_lt t hk⟩

private theorem awnOff_R {k : ℕ} (hk : 0 < k) (e : Equiv.Perm (Fin k)) (t : ℕ) :
    awnOff k (t / (k + 1)) (e (awnR hk e t)).val = t % (k + 1) % k := by
  simp only [awnR, Equiv.apply_symm_apply]
  exact awnOff_time hk t

private theorem awnOff_witness {k : ℕ} (hk : 0 < k) (e : Equiv.Perm (Fin k)) (q o : ℕ)
    (ho : o < k) : awnOff k q (e (e.symm ⟨(o + q) % k, Nat.mod_lt _ hk⟩)).val = o := by
  simp only [Equiv.apply_symm_apply]
  exact awnOff_eq hk q _ o ho (Nat.mod_mod _ _).symm

private theorem awnOff_inj {k : ℕ} (hk : 0 < k) (e : Equiv.Perm (Fin k)) (q : ℕ)
    (i j : Fin k) (h : awnOff k q (e i).val = awnOff k q (e j).val) : i = j := by
  have h1 := awnOff_spec hk q (e i).val
  have h2 := awnOff_spec hk q (e j).val
  rw [h] at h1
  rw [h1, Nat.mod_eq_of_lt (e i).isLt, Nat.mod_eq_of_lt (e j).isLt] at h2
  exact e.injective (Fin.ext h2)

/-- The occupied nodes, shifted back by the macro step. -/
private theorem awnOcc {n k : ℕ} (hk : 0 < k) (e : Equiv.Perm (Fin k)) (T N t : ℕ)
    (x : ZMod n) :
    (∃ o, o < k ∧ awnB (awnP T N (t / (k + 1))) N o (t % (k + 1)) =
      x - ((t / (k + 1) : ℕ) : ZMod n)) ↔ ∃ j, awnPos (n := n) e T N t j = x := by
  constructor
  · rintro ⟨o, ho, h⟩
    refine ⟨e.symm ⟨(o + t / (k + 1)) % k, Nat.mod_lt _ hk⟩, ?_⟩
    unfold awnPos
    rw [awnOff_witness hk e _ o ho, h]
    ring
  · rintro ⟨j, rfl⟩
    refine ⟨awnOff k (t / (k + 1)) (e j).val, awnOff_lt hk _ _, ?_⟩
    unfold awnPos
    ring

private theorem awnSet0 {n : ℕ} (P N k s : ℕ) (hP : 2 ≤ P) (hPN : P < N) (hNk : N < k)
    (hs : s = 0) (y : ZMod n) :
    (∃ o, o < k ∧ awnB P N o s = y) ↔ (y = 0 ∨ y = 1 ∨ y = 3) := by
  constructor
  · rintro ⟨o, ho, rfl⟩
    unfold awnB awnAct awnUn
    split_ifs <;> first | (exfalso; omega) | simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, by unfold awnB awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨N - 1, by omega, by unfold awnB awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨k - 1, by omega, by unfold awnB awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩

private theorem awnSet1 {n : ℕ} (P N k s : ℕ) (hP : 2 ≤ P) (hPN : P < N) (hNk : N < k)
    (hs0 : 0 < s) (hs : s < P) (y : ZMod n) :
    (∃ o, o < k ∧ awnB P N o s = y) ↔ (y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 4) := by
  constructor
  · rintro ⟨o, ho, rfl⟩
    unfold awnB awnAct awnUn
    split_ifs <;> first | (exfalso; omega) | simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨s, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨N - 1, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨k - 1, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨0, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩

private theorem awnSet2 {n : ℕ} (P N k s : ℕ) (hP : 2 ≤ P) (hPN : P < N) (hNk : N < k)
    (hs0 : P ≤ s) (hs : s ≤ N) (y : ZMod n) :
    (∃ o, o < k ∧ awnB P N o s = y) ↔ (y = 1 ∨ y = 3 ∨ y = 4) := by
  constructor
  · rintro ⟨o, ho, rfl⟩
    unfold awnB awnAct awnUn
    split_ifs <;> first | (exfalso; omega) | simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨k - 1, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨0, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩

private theorem awnSet4 {n : ℕ} (P N k s : ℕ) (hP : 2 ≤ P) (hPN : P < N) (hNk : N < k)
    (hs0 : N < s) (hs : s < k) (y : ZMod n) :
    (∃ o, o < k ∧ awnB P N o s = y) ↔ (y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4) := by
  constructor
  · rintro ⟨o, ho, rfl⟩
    unfold awnB awnAct awnUn
    split_ifs <;> first | (exfalso; omega) | simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨N, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨k - 1, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨0, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩

private theorem awnSet5 {n : ℕ} (P N k s : ℕ) (hP : 2 ≤ P) (hPN : P < N) (hNk : N < k)
    (hs : s = k) (y : ZMod n) :
    (∃ o, o < k ∧ awnB P N o s = y) ↔ (y = 1 ∨ y = 2 ∨ y = 4) := by
  constructor
  · rintro ⟨o, ho, rfl⟩
    unfold awnB awnAct awnUn
    split_ifs <;> first | (exfalso; omega) | simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨N, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact ⟨0, by omega, by
        unfold awnB awnAct awnUn; split_ifs <;> first | rfl | (exfalso; omega)⟩

/-- One activation, in a phase whose occupied nodes (shifted back by `q`) are `Q`. -/
private theorem awnPhase {n : ℕ} (alg : RingProgram) (e : Equiv.Perm (Fin alg.robots))
    (hk : 0 < alg.robots) (T N t : ℕ) (r : Fin alg.robots) (Q : ZMod n → Prop) [DecidablePred Q]
    (hQ : ∀ y, (∃ o, o < alg.robots ∧
      awnB (awnP T N (t / (alg.robots + 1))) N o (t % (alg.robots + 1)) = y) ↔ Q y)
    (b b' : ZMod n)
    (hr : awnPos e T N t r = ((t / (alg.robots + 1) : ℕ) : ZMod n) + b)
    (V : ZMod n → ℕ) (hV : ∀ z, (if Q (b + z) then 1 else 0) = V z) (m : Move)
    (hm : alg.move n V = m) (hb : b + m.delta = b') :
    dest .none alg (awnPos e T N t) true r = ((t / (alg.robots + 1) : ℕ) : ZMod n) + b' := by
  have hocc : ∀ x, Q (x - ((t / (alg.robots + 1) : ℕ) : ZMod n)) ↔
      ∃ j, awnPos (n := n) e T N t j = x := fun x =>
    ((hQ _).symm).trans (awnOcc hk e T N t x)
  have hview : view .none (awnPos (n := n) e T N t) (awnPos e T N t r) true = V := by
    rw [tower5_view_indicator _ _ hocc, hr]
    funext z
    rw [← hV z]
    congr 2
    simp only [sign, if_true, one_mul]
    ring
  unfold dest
  rw [hview, hm, hr, ← hb, show (sign true : ZMod n) = 1 from rfl, one_mul, add_assoc]

/-- The extra activation of a macro step changes nothing, and the configuration is that of
the next macro step. -/
private theorem awnTrans {n k : ℕ} (hk : 0 < k) (e : Equiv.Perm (Fin k)) (T N : ℕ)
    (hTN : T < N) (hNk : N < k) (t : ℕ) (hs : t % (k + 1) = k) (j : Fin k) :
    awnPos (n := n) e T N (t + 1) j = awnPos e T N t j := by
  have hq : (t + 1) / (k + 1) = t / (k + 1) + 1 ∧ (t + 1) % (k + 1) = 0 := by
    have := Nat.mod_lt (t + 1) (show 0 < k + 1 by omega)
    rcases awnTick (k + 1) t (by omega) with ⟨_, h⟩ | ⟨h1, h2, _⟩
    · omega
    · exact ⟨h1, h2⟩
  unfold awnPos
  rw [hq.1, hq.2, hs, awnOff_succ hk]
  have hl := awnOff_lt hk (t / (k + 1)) (e j).val
  generalize awnOff k (t / (k + 1)) (e j).val = o at hl ⊢
  have hP : awnP T N (t / (k + 1) + 1) = N - 1 := by simp [awnP]
  rw [hP]
  push_cast
  by_cases h0 : o = 0
  · rw [if_pos h0]
    unfold awnB awnAct awnUn
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [if_neg h0]
    unfold awnB awnAct awnUn
    split_ifs <;> first | (exfalso; omega) | ring

/-- The robots that are not activated keep their nodes. -/
private theorem awnIdle {n k : ℕ} (hk : 0 < k) (e : Equiv.Perm (Fin k)) (T N : ℕ)
    (hTN : T < N) (hNk : N < k) (t : ℕ) (j : Fin k) (hj : j ≠ awnR hk e t) :
    awnPos (n := n) e T N (t + 1) j = awnPos e T N t j := by
  rcases awnTick (k + 1) t (by omega) with ⟨h1, h2⟩ | ⟨_, _, h3⟩
  · have hsk : t % (k + 1) < k := by
      have := Nat.mod_lt (t + 1) (by omega : 0 < k + 1)
      omega
    have hne : awnOff k (t / (k + 1)) (e j).val ≠ t % (k + 1) := by
      intro h
      apply hj
      apply awnOff_inj hk e (t / (k + 1))
      rw [h, awnOff_R hk e t, Nat.mod_eq_of_lt hsk]
    unfold awnPos
    rw [h1, h2]
    unfold awnB
    by_cases hlt : awnOff k (t / (k + 1)) (e j).val < t % (k + 1)
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg (by omega)]
  · exact awnTrans hk e T N hTN hNk t (by omega) j

/-- The activated robot moves as the closed form says. -/
private theorem awnStep {n : ℕ} (h5 : n = 5) (alg : RingProgram) (hk : 0 < alg.robots)
    (e : Equiv.Perm (Fin alg.robots)) (T N : ℕ) (hT : 2 ≤ T) (hTN : T < N)
    (hNk : N < alg.robots)
    (hV3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (hV1 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hF : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (t : ℕ) :
    dest .none alg (awnPos (n := n) e T N t) true (awnR hk e t) =
      awnPos e T N (t + 1) (awnR hk e t) := by
  subst h5
  set r := awnR hk e t with hrdef
  have hoff := awnOff_R hk e t
  rw [← hrdef] at hoff
  set q := t / (alg.robots + 1) with hqdef
  set s := t % (alg.robots + 1) with hsdef
  have hsk : s ≤ alg.robots := by
    have := Nat.mod_lt t (by omega : 0 < alg.robots + 1)
    omega
  have hP2 : 2 ≤ awnP T N q := by unfold awnP; split_ifs <;> omega
  have hPN : awnP T N q < N := by unfold awnP; split_ifs <;> omega
  set P := awnP T N q with hPdef
  have hposr : awnPos (n := 5) e T N t r = (q : ZMod 5) + awnB P N (s % alg.robots) s := by
    unfold awnPos
    rw [← hqdef, ← hsdef, hoff]
  rcases Nat.lt_or_ge s alg.robots with hlt | hge
  · have hsm : s % alg.robots = s := Nat.mod_eq_of_lt hlt
    rw [hsm] at hposr
    have hnext : awnPos (n := 5) e T N (t + 1) r = (q : ZMod 5) + awnAct N s := by
      rcases awnTick (alg.robots + 1) t (by omega) with ⟨h1, h2⟩ | ⟨_, _, h3⟩
      · unfold awnPos
        rw [h1, h2, ← hqdef, ← hsdef, hoff, hsm, ← hPdef]
        unfold awnB
        rw [if_pos (by omega)]
      · omega
    rw [hnext]
    have hb : awnB (n := 5) P N s s = awnUn P N s := by unfold awnB; rw [if_neg (lt_irrefl s)]
    rw [hb] at hposr
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · refine awnPhase alg e hk T N t r (fun y => y = 0 ∨ y = 1 ∨ y = 3)
        (fun y => awnSet0 P N alg.robots s hP2 hPN hNk h0 y) 0 4 ?_ _ (by decide) _ hV1 (by decide)
        |>.trans ?_
      · rw [hposr]
        unfold awnUn
        rw [if_pos (by omega)]
      · unfold awnAct
        rw [if_pos h0]
    rcases Nat.lt_or_ge s P with h1 | h1
    · refine awnPhase alg e hk T N t r (fun y => y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 4)
        (fun y => awnSet1 P N alg.robots s hP2 hPN hNk hpos h1 y) 0 1 ?_ _ (by decide) _ hF (by decide)
        |>.trans ?_
      · rw [hposr]
        unfold awnUn
        rw [if_pos h1]
      · unfold awnAct
        rw [if_neg (by omega), if_pos (by omega)]
    rcases Nat.lt_or_ge s N with h2 | h2
    · refine awnPhase alg e hk T N t r (fun y => y = 1 ∨ y = 3 ∨ y = 4)
        (fun y => awnSet2 P N alg.robots s hP2 hPN hNk h1 h2.le y) 1 1 ?_ _ (by decide) _ hV3
        (by decide) |>.trans ?_
      · rw [hposr]
        unfold awnUn
        rw [if_neg (by omega), if_pos h2]
      · unfold awnAct
        rw [if_neg (by omega), if_pos h2]
    rcases Nat.lt_or_ge N s with h3 | h3
    · refine awnPhase alg e hk T N t r (fun y => y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4)
        (fun y => awnSet4 P N alg.robots s hP2 hPN hNk h3 hlt y) 3 4 ?_ _ (by decide) _ hF
        (by decide) |>.trans ?_
      · rw [hposr]
        unfold awnUn
        rw [if_neg (by omega), if_neg (by omega)]
      · unfold awnAct
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · have hsN : s = N := le_antisymm h3 h2
      refine awnPhase alg e hk T N t r (fun y => y = 1 ∨ y = 3 ∨ y = 4)
        (fun y => awnSet2 P N alg.robots s hP2 hPN hNk h1 h3 y) 3 2 ?_ _ (by decide) _ hV1
        (by decide) |>.trans ?_
      · rw [hposr]
        unfold awnUn
        rw [if_neg (by omega), if_neg (by omega)]
      · unfold awnAct
        rw [if_neg (by omega), if_neg (by omega), if_pos hsN]
  · have hsk' : s = alg.robots := le_antisymm hsk hge
    have hsm : s % alg.robots = 0 := by rw [hsk', Nat.mod_self]
    rw [hsm] at hposr
    rw [awnTrans hk e T N hTN hNk t hsk' r]
    have hb : awnB (n := 5) P N 0 s = 4 := by
      unfold awnB awnAct
      rw [if_pos (by omega), if_pos rfl]
    rw [hb] at hposr
    refine awnPhase alg e hk T N t r (fun y => y = 1 ∨ y = 2 ∨ y = 4)
      (fun y => awnSet5 P N alg.robots s hP2 hPN hNk hsk' y) 4 4 hposr _ (by decide) _ hV3
      (by decide) |>.trans ?_
    exact hposr.symm

/-- The robots of offsets `1` and `k - 1` are never on one node. -/
private theorem awnApart {n : ℕ} (h5 : n = 5) {k : ℕ} (hk : 0 < k) (e : Equiv.Perm (Fin k))
    (T N : ℕ) (hT : 2 ≤ T) (hTN : T < N) (hNk : N < k) (t : ℕ) :
    ¬ Gathered (awnPos (n := n) e T N t) := by
  subst h5
  intro hg
  have h := hg (e.symm ⟨(1 + (t / (k + 1))) % k, Nat.mod_lt _ hk⟩) (e.symm ⟨(k - 1 + (t / (k + 1))) % k, Nat.mod_lt _ hk⟩)
  unfold awnPos at h
  rw [awnOff_witness hk e (t / (k + 1)) 1 (by omega), awnOff_witness hk e (t / (k + 1)) (k - 1) (by omega)] at h
  have h' := add_left_cancel h
  have hP2 : 2 ≤ awnP T N (t / (k + 1)) := by unfold awnP; split_ifs <;> omega
  have hPN : awnP T N (t / (k + 1)) < N := by unfold awnP; split_ifs <;> omega
  have hsk : t % (k + 1) ≤ k := by
    have := Nat.mod_lt t (by omega : 0 < k + 1)
    omega
  revert h'
  unfold awnB awnAct awnUn
  split_ifs <;> first | (exfalso; omega) | decide

/-- **The 5-ring tower start, the robot on 3 stays, the pair robots step away: AllAwayNear** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_awayStay_allAwayNear
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨hall, ⟨a, i0, hai, ha, hi0⟩, ⟨a₁, ha₁⟩, ⟨a₃, ha₃⟩⟩ := hn
  have hd : (0 : ZMod w.n) ≠ 1 ∧ (0 : ZMod w.n) ≠ 3 ∧ (1 : ZMod w.n) ≠ 3 := by
    rw [h5]; decide
  obtain ⟨n01, n03, n13⟩ := hd
  let G : Fin alg.robots → ℕ := fun j =>
    if w.start alg.robots j = 0 then 0 else if w.start alg.robots j = 1 then 1 else 2
  obtain ⟨e, he⟩ := awnOrder G
  set T := (Finset.univ.filter (fun i => G i ≤ 0)).card with hTdef
  set N := (Finset.univ.filter (fun i => G i ≤ 1)).card with hNdef
  have hT' : ∀ j, (e j).val < T ↔ w.start alg.robots j = 0 := by
    intro j
    rw [hTdef, awnRank G e he 0 j]
    simp only [G]
    split_ifs with h0 h1 <;> simp [h0]
  have hN' : ∀ j, (e j).val < N ↔ (w.start alg.robots j = 0 ∨ w.start alg.robots j = 1) := by
    intro j
    rw [hNdef, awnRank G e he 1 j]
    simp only [G]
    split_ifs with h0 h1 <;> simp [h0, h1]
  have hT : 2 ≤ T := by
    have h1' := (hT' a).2 ha
    have h2' := (hT' i0).2 hi0
    have : (e a).val ≠ (e i0).val := fun h => hai (e.injective (Fin.ext h))
    omega
  have hTN : T < N := by
    have h1' : ¬ (e a₁).val < T := fun h => n01 (((hT' a₁).1 h).symm.trans ha₁ |>.symm.symm ▸ by
      rw [← (hT' a₁).1 h, ha₁])
    have h2' := (hN' a₁).2 (Or.inr ha₁)
    omega
  have hNk : N < alg.robots := by
    have h1' : ¬ (e a₃).val < N := by
      rw [hN' a₃, ha₃]
      rintro (h | h)
      · exact n03 h.symm
      · exact n13 h.symm
    have := (e a₃).isLt
    omega
  have hk : 0 < alg.robots := by omega
  let active : ℕ → Set (Fin alg.robots) := fun t => {awnR hk e t}
  have hsched : axes.scheduler.allows axes.order active := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, e.symm, fun t j htj => ?_⟩
    · intro a t
      let t' := (e a).val + alg.robots * t
      have hmul : t ≤ alg.robots * t := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right t (show 1 ≤ alg.robots from hk)
      have hge : t ≤ t' := by dsimp [t']; omega
      have hmod : t' % alg.robots = (e a).val := (awnDivMod hk (e a).isLt rfl).2
      have hidx : (⟨t' % alg.robots, Nat.mod_lt t' hk⟩ : Fin alg.robots) = e a :=
        Fin.ext hmod
      refine ⟨t', hge, ?_⟩
      simp only [active, awnR, hidx, Equiv.symm_apply_apply, Set.mem_singleton_iff]
    · have hj : (⟨t % alg.robots, Nat.mod_lt t hk⟩ : Fin alg.robots) = j := Fin.ext htj
      simp only [active, awnR, hj]
  have hstart : awnPos (n := w.n) e T N 0 = w.start alg.robots := by
    funext j
    unfold awnPos
    have hoff : awnOff alg.robots 0 (e j).val = (e j).val := by
      unfold awnOff
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (e j).isLt]
    rw [Nat.zero_div, Nat.zero_mod, hoff, Nat.cast_zero, zero_add]
    have hP : awnP T N 0 = T := by simp [awnP]
    rw [hP]
    unfold awnB awnUn
    rw [if_neg (Nat.not_lt_zero _)]
    by_cases hj0 : (e j).val < T
    · rw [if_pos hj0, (hT' j).1 hj0]
    · rw [if_neg hj0]
      have hs0 : w.start alg.robots j ≠ 0 := fun h => hj0 ((hT' j).2 h)
      by_cases hj1 : (e j).val < N
      · rw [if_pos hj1]
        rcases (hN' j).1 hj1 with h | h
        · exact absurd h hs0
        · exact h.symm
      · rw [if_neg hj1]
        rcases hall j with h | h | h
        · exact absurd h hs0
        · exact absurd ((hN' j).2 (Or.inr h)) hj1
        · exact h.symm
  refine ⟨⟨awnPos (n := w.n) e T N, active, fun _ _ => true, hstart, ?_, ?_, hsched⟩, ?_⟩
  · intro t j hj
    have hjr : j = awnR hk e t := by simpa only [active, Set.mem_singleton_iff] using hj
    subst hjr
    rw [hm]
    exact (awnStep h5 alg hk e T N hT hTN hNk h3 h1 hI2 t).symm
  · intro t j hj
    have hjr : j ≠ awnR hk e t := by simpa only [active, Set.mem_singleton_iff] using hj
    exact awnIdle hk e T N hTN hNk t j hjr
  · exact not_gathers_of_forall (awnApart h5 hk e T N hT hTN hNk)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
