module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, EndAway: StayDistOut

| Source | Lean name | Status |
|---|---|---|
| Navarra2025Oblivious, Theorems III.2–III.3, pp. 4–5 | `fiveTower_moveA_endAway_StayDistOut` | PROVED (CONDITIONAL: the stated movement case) |

Fix the round-robin order at round zero. The adversary normally keeps at least three
nodes occupied. A singleton centre may leave only two nodes, at distance two.
The adversary sends it to the next robot's node, where the next robot's outward
step restores a third occupied node. This invariant applies from the given start.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The good-support predicate for a set `s` of occupied nodes relative to a centre `p`. It holds when `s` has at least three nodes, or when `s` is exactly the two nodes `{p, p + 2}` or `{p, p - 2}` and `company` holds. The `company` hypothesis records that the centre is not alone. -/
def sdoGood (s : Finset (ZMod 5)) (p : ZMod 5) (company : Prop) : Prop :=
  3 ≤ s.card ∨ ((s = {p, p + 2} ∨ s = {p, p - 2}) ∧ company)

/-- The movement rules used for the local views of a five-node ring. For each listed support `s`, it constrains the `forward` move in the `true` orientation and the `backward` move in the `false` orientation: on `{0, 1, 2}` or `{0, 3, 4}` at least one of the two moves is `stay`; on `{0, 1, 4}` the two moves agree and are not `stay`; on `{0, 1, 3}` `forward` is `bwd`; on `{0, 2, 4}` `forward` is `fwd`; on `{0, 2, 3}` `forward` is not `stay`; on `{0, 2}` `forward` is `bwd`; and on `{0, 3}` `forward` is `fwd`. -/
def sdoRules (s : Finset (ZMod 5)) (forward backward : Move) : Prop :=
  ((s = {0, 1, 2} ∨ s = {0, 3, 4}) → forward = .stay ∨ backward = .stay) ∧
  (s = {0, 1, 4} → forward = backward ∧ forward ≠ .stay) ∧
  (s = {0, 1, 3} → forward = .bwd) ∧
  (s = {0, 2, 4} → forward = .fwd) ∧
  (s = {0, 2, 3} → forward ≠ .stay) ∧
  (s = {0, 2} → forward = .bwd) ∧
  (s = {0, 3} → forward = .fwd)

/-- Enumerates the three-node supports containing `0` in `ZMod 5`. Assuming `h0 : 0 ∈ s` and `hc : s.card = 3`, the set `s` is one of `{0, 1, 2}`, `{0, 3, 4}`, `{0, 1, 4}`, `{0, 1, 3}`, `{0, 2, 4}` or `{0, 2, 3}`. -/
private theorem sdoThreeCases (s : Finset (ZMod 5)) (h0 : 0 ∈ s) (hc : s.card = 3) :
    s = {0, 1, 2} ∨ s = {0, 3, 4} ∨ s = {0, 1, 4} ∨
      s = {0, 1, 3} ∨ s = {0, 2, 4} ∨ s = {0, 2, 3} := by
  have hs : s ∈ ((Finset.univ : Finset (ZMod 5)).powersetCard 3).filter (0 ∈ ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, h0⟩
  have hlist : ((Finset.univ : Finset (ZMod 5)).powersetCard 3).filter (0 ∈ ·) =
      {{0, 1, 2}, {0, 3, 4}, {0, 1, 4}, {0, 1, 3}, {0, 2, 4}, {0, 2, 3}} := by decide
  simpa only [hlist, Finset.mem_insert, Finset.mem_singleton] using hs

/-- Work in offsets from the active robot. The set `r` tracks the other robots. -/
private theorem sdoGeometry (r : Finset (ZMod 5)) (q : ZMod 5) (forward backward : Move)
    (hq : q ∈ r) (hrules : sdoRules (insert 0 r) forward backward)
    (hgood : sdoGood (insert 0 r) 0 (0 ∈ r)) :
    ∃ o : Bool, let d := sign o * (if o then forward else backward).delta
                sdoGood (insert d r) q (d = q) := by
  by_cases hlarge : 4 ≤ (insert 0 r).card
  · have h₁ := Finset.card_insert_le (0 : ZMod 5) r
    have h₂ : r.card ≤ (insert (forward.delta : ZMod 5) r).card :=
      Finset.card_le_card (Finset.subset_insert _ _)
    have hcard : 3 ≤ (insert (forward.delta : ZMod 5) r).card := by omega
    exact ⟨true, Or.inl (by simpa [sign] using hcard)⟩
  rcases hgood with hc | ⟨hp, h0⟩
  · have hthree : (insert 0 r).card = 3 := by omega
    have hcases := sdoThreeCases (insert 0 r) (Finset.mem_insert_self _ _) hthree
    have hr : r = insert 0 r ∨ r = (insert 0 r).erase 0 := by
      by_cases h : 0 ∈ r
      · exact Or.inl (Finset.insert_eq_of_mem h).symm
      · exact Or.inr (by simp [h])
    rcases hcases with h | h | h | h | h | h
    all_goals rw [h] at hr hrules
    all_goals clear h hthree hc hlarge
    all_goals rcases hr with rfl | rfl
    -- Only the six local three-node views remain. Check the two possible
    -- supports of the other robots and the destinations in each view.
    all_goals revert q hrules
    all_goals cases forward <;> cases backward <;> unfold sdoRules sdoGood <;> decide
  · -- The active robot has company and steps out along the longer arc.
    rw [Finset.insert_eq_of_mem h0] at hp hrules
    simp only [zero_add, zero_sub] at hp
    rcases hp with h | h
    · subst r
      have hd := hrules.2.2.2.2.2.1 rfl
      exact ⟨true, Or.inl (by simp only [hd, ite_true]; decide)⟩
    · have hp3 : (-(2 : ZMod 5)) = 3 := by decide
      rw [hp3] at h
      subst r
      have hd := hrules.2.2.2.2.2.2 rfl
      exact ⟨true, Or.inl (by simp only [hd, ite_true]; decide)⟩

/-- The support of a configuration `c : Fin k → ZMod 5`: the finset of nodes occupied by at least one robot, given as the image of `Finset.univ` under `c`. -/
def sdoSupport {k : ℕ} (c : Fin k → ZMod 5) : Finset (ZMod 5) :=
  Finset.univ.image c

/-- Membership in the support of `c`: a node `x` lies in `sdoSupport c` exactly when some robot `i` is at `x`, that is, `c i = x`. -/
private theorem sdoSupport_mem {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} :
    x ∈ sdoSupport c ↔ ∃ i, c i = x := by simp [sdoSupport]

/-- Translating every node of `s` by `-p` preserves goodness. The translated set `s.image (fun y => y - p)` is good relative to the shifted centre `x - p` under the same `company` exactly when `s` is good relative to `x`. -/
private theorem sdoTranslate (s : Finset (ZMod 5)) (x p : ZMod 5) (company : Prop) :
    sdoGood (s.image (fun y => y - p)) (x - p) company ↔ sdoGood s x company := by
  have hinj : Function.Injective (fun y : ZMod 5 => y - p) := fun _ _ h => sub_left_inj.mp h
  have hplus : x + 2 - p = x - p + 2 := by abel
  have hminus : x - 2 - p = x - p - 2 := by abel
  have hp : ({x, x + 2} : Finset (ZMod 5)).image (fun y => y - p) = {x - p, x - p + 2} := by
    simp [Finset.image_insert, hplus]
  have hm : ({x, x - 2} : Finset (ZMod 5)).image (fun y => y - p) = {x - p, x - p - 2} := by
    simp [Finset.image_insert, hminus]
  simp only [sdoGood, Finset.card_image_of_injective _ hinj, ← hp, ← hm, Finset.image_inj hinj]

/-- How the shifted support changes when robot `i` moves to `y`. After shifting by `-p`, the support of `Function.update c i y` is the insertion of the shifted new position `y - p` into the shifted positions of all robots other than `i` (indexed by `Finset.univ.erase i`). -/
private theorem sdoUpdate {k : ℕ} (c : Fin k → ZMod 5) (i : Fin k) (y p : ZMod 5) :
    (sdoSupport (Function.update c i y)).image (fun x => x - p) =
      insert (y - p) ((Finset.univ.erase i).image (fun j => c j - p)) := by
  ext x
  simp only [sdoSupport, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
    Function.comp_apply, Finset.mem_insert, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst j
      exact Or.inl (by simpa using hj.symm)
    · exact Or.inr ⟨j, h, by simpa [Function.update_of_ne h] using hj⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, by simp⟩
    · exact ⟨j, by simp [Function.update_of_ne hj]⟩

/-- The frame view of a support `s` in orientation `o`: a function sending a relative offset `z` to `1` when `sign o * z` lies in `s`, and to `0` otherwise. With `o = false` the sign reflects the offsets. -/
def sdoFrame (s : Finset (ZMod 5)) (o : Bool) : ZMod 5 → ℕ :=
  fun z => if sign o * z ∈ s then 1 else 0

/-- The view of the configuration `c` from position `p` in orientation `o` (with no multiplicity information) is the frame view `sdoFrame` of the support of `c` shifted by `-p`. -/
private theorem sdoView {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) (o : Bool) :
    view .none c p o = sdoFrame ((sdoSupport c).image (fun x => x - p)) o := by
  funext z
  have hmem : sign o * z ∈ (sdoSupport c).image (fun x => x - p) ↔
      ∃ i, c i = p + sign o * z := by
    simp only [sdoSupport, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, sub_eq_iff_eq_add]
    rw [add_comm (sign o * z) p]
  simp only [view, cap, sdoFrame, hmem]
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    exact Nat.min_eq_right (Finset.card_pos.mpr ⟨i, by simp [hi]⟩)
  · rename_i h
    have hz : count c (p + sign o * z) = 0 := by
      apply Finset.card_eq_zero.mpr
      simp only [Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
      exact fun i hi => h ⟨i, hi⟩
    simp [hz]

/-- In the `true` orientation the sign is the identity, so `sdoFrame s true` is simply the indicator of membership in `s`: it sends `z` to `1` when `z ∈ s` and to `0` otherwise. -/
private theorem sdoFrameTrue (s : Finset (ZMod 5)) :
    sdoFrame s true = fun z => if z ∈ s then 1 else 0 := by
  funext z
  simp [sdoFrame, sign]

/-- Reflection identities for the frame views: the `false`-orientation frame of `{0, 1, 2}` equals the `true`-orientation frame of `{0, 3, 4}` and vice versa, and the `false`- and `true`-orientation frames of `{0, 1, 4}` coincide. These record that reflecting the offsets exchanges the two three-node views. -/
private theorem sdoReflect :
    sdoFrame {0, 1, 2} false = sdoFrame {0, 3, 4} true ∧
    sdoFrame {0, 3, 4} false = sdoFrame {0, 1, 2} true ∧
    sdoFrame {0, 1, 4} false = sdoFrame {0, 1, 4} true := by
  refine ⟨funext ?_, funext ?_, funext ?_⟩ <;> decide

/-- The invariant for a configuration `c` at the distinguished robot `i`: the support of `c` is good relative to the centre `c i`, where `company` means some other robot `j ≠ i` shares the same node, `c j = c i`. -/
def sdoInvariant {k : ℕ} (c : Fin k → ZMod 5) (i : Fin k) : Prop :=
  sdoGood (sdoSupport c) (c i) (∃ j, j ≠ i ∧ c j = c i)

private theorem sdoStep (alg : RingProgram)
    (hrules : ∀ s, sdoRules s (alg.move 5 (sdoFrame s true)) (alg.move 5 (sdoFrame s false)))
    (c : Fin alg.robots → ZMod 5) (i j : Fin alg.robots) (hji : j ≠ i)
    (hinv : sdoInvariant c i) :
    ∃ o, sdoInvariant (Function.update c i (dest .none alg c o i)) j := by
  let p := c i
  let r := (Finset.univ.erase i).image (fun a => c a - p)
  let q := c j - p
  have hq : q ∈ r := Finset.mem_image.mpr ⟨j, by simp [hji], rfl⟩
  have hs : (sdoSupport c).image (fun x => x - p) = insert 0 r := by
    simpa [p, r, Function.update_eq_self] using sdoUpdate c i (c i) p
  have hc : 0 ∈ r ↔ ∃ a, a ≠ i ∧ c a = c i := by
    simp [r, p, Finset.mem_image, sub_eq_zero]
  have hlocal := (sdoTranslate (sdoSupport c) (c i) p _).2 hinv
  change sdoGood _ (p - p) _ at hlocal
  rw [hs, sub_self, ← hc] at hlocal
  obtain ⟨o, ho⟩ := sdoGeometry r q _ _ hq (hrules _) hlocal
  let y := dest .none alg c o i
  have hy : y - p = sign o * (if o then alg.move 5 (sdoFrame (insert 0 r) true)
      else alg.move 5 (sdoFrame (insert 0 r) false)).delta := by
    dsimp only [y, dest]
    rw [sdoView, hs]
    change p + _ - p = _
    rw [add_sub_cancel_left]
    cases o <;> rfl
  have hj : Function.update c i y j = c j := Function.update_of_ne hji _ _
  refine ⟨o, ?_⟩
  unfold sdoInvariant
  apply (sdoTranslate _ _ p _).1
  rw [sdoUpdate, hj]
  dsimp only at ho
  rw [← hy] at ho
  rcases ho with h | ⟨h, hmeet⟩
  · exact Or.inl h
  · refine Or.inr ⟨h, i, Ne.symm hji, ?_⟩
    rw [Function.update_self]
    exact sub_left_inj.mp hmeet

private theorem sdoNotGathered {k : ℕ} (c : Fin k → ZMod 5) (i : Fin k)
    (hi : sdoInvariant c i) : ¬ Gathered c := by
  intro hg
  have hs : sdoSupport c = {c i} := by
    ext x
    simp only [sdoSupport_mem, Finset.mem_singleton]
    exact ⟨fun ⟨j, hj⟩ => hj.symm.trans (hg j i), fun hx => ⟨i, hx.symm⟩⟩
  rcases hi with h | ⟨h | h, _⟩
  · simp [hs] at h
  · have hp : c i + 2 ∈ sdoSupport c := by simp [h]
    have hn : ∀ x : ZMod 5, x + 2 ≠ x := by decide
    exact hn (c i) (by simpa [hs] using hp)
  · have hp : c i - 2 ∈ sdoSupport c := by simp [h]
    have hn : ∀ x : ZMod 5, x - 2 ≠ x := by decide
    exact hn (c i) (by simpa [hs] using hp)

theorem fiveTower_moveA_endAway_StayDistOut
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceStay : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay))
    (hctrMoves : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hdistOut : (alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .bwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = 3 then 1 else 0) = .fwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnmin, start⟩
  change n = 5 at h5
  subst n
  obtain ⟨hall, ⟨r, _, _, hr, _⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := hn
  have hrv : r ≠ v := by
    intro he
    subst v
    rw [hr] at hv
    exact (by decide : (0 : ZMod 5) ≠ 1) hv
  have hk₂ : 1 < alg.robots := by
    by_contra! hk
    apply hrv
    apply Fin.ext
    have hrlt := r.isLt
    have hvlt := v.isLt
    omega
  have hk : 0 < alg.robots := by omega
  have hrules : ∀ s, sdoRules s (alg.move 5 (sdoFrame s true)) (alg.move 5 (sdoFrame s false)) := by
    intro s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (rfl | rfl)
      · rw [sdoReflect.1]
        simpa only [sdoFrameTrue, Finset.mem_insert, Finset.mem_singleton] using hceStay
      · rw [sdoReflect.2.1]
        simpa only [sdoFrameTrue, Finset.mem_insert, Finset.mem_singleton] using hceStay.symm
    · rintro rfl
      rw [sdoReflect.2.2]
      exact ⟨rfl, by simpa only [sdoFrameTrue, Finset.mem_insert, Finset.mem_singleton] using hctrMoves⟩
    · rintro rfl
      simpa only [sdoFrameTrue, Finset.mem_insert, Finset.mem_singleton] using h1
    · rintro rfl
      simpa only [sdoFrameTrue, Finset.mem_insert, Finset.mem_singleton] using h2
    · rintro rfl
      simpa only [sdoFrameTrue, Finset.mem_insert, Finset.mem_singleton] using h3
    · rintro rfl
      simpa only [sdoFrameTrue, Finset.mem_insert, Finset.mem_singleton] using hdistOut.1
    · rintro rfl
      simpa only [sdoFrameTrue, Finset.mem_insert, Finset.mem_singleton] using hdistOut.2
  let act (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt t hk⟩
  have hnext (t : ℕ) : act (t + 1) ≠ act t := by
    intro h
    have he := congrArg Fin.val h
    change (t + 1) % alg.robots = t % alg.robots at he
    rw [Nat.add_mod, Nat.mod_eq_of_lt hk₂] at he
    have ht := Nat.mod_lt t hk
    by_cases hlt : t % alg.robots + 1 < alg.robots
    · rw [Nat.mod_eq_of_lt hlt] at he
      omega
    · have hwrap : t % alg.robots + 1 = alg.robots := by omega
      rw [hwrap, Nat.mod_self] at he
      omega
  let pick (t : ℕ) (c : Fin alg.robots → ZMod 5) : Bool :=
    if h : ∃ o, sdoInvariant (Function.update c (act t) (dest .none alg c o (act t)))
        (act (t + 1)) then Classical.choose h else true
  let pos : ℕ → Fin alg.robots → ZMod 5 := fun t =>
    Nat.rec (start alg.robots) (fun t c => Function.update c (act t)
      (dest .none alg c (pick t c) (act t))) t
  have hpos (t : ℕ) : pos (t + 1) =
      Function.update (pos t) (act t) (dest .none alg (pos t) (pick t (pos t)) (act t)) := rfl
  have hinv (t : ℕ) : sdoInvariant (pos t) (act t) := by
    induction t with
    | zero =>
      have hs : sdoSupport (start alg.robots) = {0, 1, 3} := by
        ext x
        simp only [sdoSupport_mem, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl⟩
          exact hall a
        · rintro (rfl | rfl | rfl)
          exacts [⟨r, hr⟩, ⟨v, hv⟩, ⟨w, hw⟩]
      apply Or.inl
      change 3 ≤ (sdoSupport (start alg.robots)).card
      rw [hs]
      decide
    | succ t ht =>
      have he := sdoStep alg hrules (pos t) (act t) (act (t + 1)) (hnext t) ht
      rw [hpos]
      dsimp only [pick]
      rw [dite_eq_left he]
      exact Classical.choose_spec he
  refine ⟨⟨pos, rrSchedule alg.robots hk, fun t _ => pick t (pos t), rfl, ?_, ?_, ?_⟩,
    not_gathers_of_forall (fun t => sdoNotGathered _ _ (hinv t))⟩
  · intro t i hi
    change i ∈ ({act t} : Set (Fin alg.robots)) at hi
    obtain rfl := Set.mem_singleton_iff.mp hi
    rw [hpos, hm, Function.update_self]
  · intro t i hi
    change i ∉ ({act t} : Set (Fin alg.robots)) at hi
    rw [hpos, Function.update_of_ne (fun h => hi (Set.mem_singleton_iff.mpr h))]
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨act t, rfl⟩, rrSchedule_fair _ _⟩, Equiv.refl _, ?_⟩
    intro t i hi
    have he : act t = i := Fin.ext hi
    change ({act t} : Set (Fin alg.robots)) = {i}
    rw [he]

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
