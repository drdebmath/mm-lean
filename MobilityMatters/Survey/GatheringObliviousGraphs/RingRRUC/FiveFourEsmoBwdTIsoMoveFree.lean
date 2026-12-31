module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay, inner robots step out, I' bwd: the pair views agree and move (`P1 = P2 ≠ stay`: a pair robot can step onto its partner or away), and the isolated view `{0,2,3}` moves

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_esmoBwdT_isoMoveFree` → PROVED (CONDITIONAL: the move hypotheses of this case; accepted with #1374, Lean 54df89c6f).
Piece of hub task #1476 (`RingRRUC.fiveFour_esmoBwdT`, itself a piece of #1397
`fiveFour_endStayMiddleOut`).  Endpoints stay, the inner view `hole at -2` steps to the nearer
endpoint, the other-orientation inner view `hole at 2` steps to the other inner node; the pair views agree and move (`P1 = P2 ≠ stay`: a pair robot can step onto its partner or away), and the isolated view `{0,2,3}` moves.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ### Proof (helpers)

**The adversary** is order-free (any round-robin order works, here `rrSchedule`).  Its invariant
set: relative to some empty node `y`, either the occupied nodes are the four nodes other than `y`
(any multiplicities), or they are `y + 1`, `y + 3`, `y + 4` (the split configuration: the isolated
node `y + 1` and the pair `y + 3, y + 4`), the isolated node holds at least two robots and so does
one of the pair nodes.
* Four-node configuration: an endpoint robot takes the frame with the hole behind it and stays; an
  inner robot that shares its node takes the frame with the hole at `+2` and steps to the other
  inner node; an inner robot alone on its node steps to its nearer endpoint (frame hole at `-2`) or
  to the other inner node (frame hole at `+2`): since `k ≥ 5`, one of the other three nodes holds
  two robots, and one of the two choices gives a split configuration in the invariant.
* Split configuration: a pair robot sees `P1` in one orientation and `P2` in the other; both views
  make the same move, which is not `stay`, so the adversary can send it away from its partner.  If
  it shares its node, the four-node configuration results; if it is alone, its partner's node holds
  two robots and the result is again a split configuration in the invariant.  The isolated robot
  shares its node, so its move gives a four-node configuration.
The check is finite (`imf_abs4`, `imf_absS`, by `decide` over the occupancy pattern, the robot's
offset, which nodes hold two robots, the frame and the two moves).  Three or four occupied nodes are
never gathered.

| Source | Lean | Status |
| --- | --- | --- |
| Navarra2025Oblivious Cor. III.1 (pp. 5–6), this case | `fiveFour_esmoBwdT_isoMoveFree` | PROVED (CONDITIONAL: the move hypotheses of this case) |
-/

/-- The occupancy pattern relative to the hole `y`: all nodes but `0` (`b = false`), or the split
configuration `1, 3, 4` (`b = true`). -/
def imfPat (b : Bool) (a : ZMod 5) : Bool :=
  if b then decide (a = 1) || decide (a = 3) || decide (a = 4) else !decide (a = 0)

/-- Which offsets hold at least two robots. -/
def imfTw (t1 t2 t3 t4 : Bool) (a : ZMod 5) : Bool :=
  (decide (a = 1) && t1) || (decide (a = 2) && t2) || (decide (a = 3) && t3) ||
    (decide (a = 4) && t4)

/-- The occupancy after the robot at offset `a0` moves to offset `d`; `m`: another robot stays at `a0`. -/
def imfNew (b m : Bool) (a0 d a : ZMod 5) : Bool :=
  decide (a = d) || (!decide (a = a0) && imfPat b a) || (decide (a = a0) && m)

/-- Offsets known to hold at least two robots after the move (a lower bound). -/
def imfMu (b : Bool) (T : ZMod 5 → Bool) (a0 d a : ZMod 5) : Bool :=
  (decide (a = d) && !decide (a = a0) && imfPat b a) ||
    ((!decide (a = a0) && T a) || (decide (a = a0) && decide (d = a0) && T a))

/-- An occupancy with known towers (relative to some origin) is in the invariant set. -/
abbrev imfInv (R Mu : ZMod 5 → Bool) : Prop :=
  ∃ y : ZMod 5, ∃ b : Bool, (∀ a, R (y + a) = imfPat b a) ∧
    (b = true → Mu (y + 1) = true ∧ (Mu (y + 3) = true ∨ Mu (y + 4) = true))

/-- Moving the robot at offset `a0` to `d` keeps the invariant. -/
abbrev imfGood (b : Bool) (T : ZMod 5 → Bool) (a0 d : ZMod 5) : Prop :=
  imfInv (imfNew b (T a0) a0 d) (imfMu b T a0 d)

/-- The view of the robot at offset `a0` with orientation `o`, as an occupancy pattern. -/
def imfView (b : Bool) (a0 : ZMod 5) (o : Bool) (z : ZMod 5) : ℕ :=
  if imfPat b (a0 + sign o * z) then 1 else 0

/-- A non-`stay` displacement. -/
def imfSg (s : Bool) : ZMod 5 := if s then 1 else -1

set_option synthInstance.maxSize 1024 in
/-- **The finite check, four-node configuration.** -/
private theorem imf_abs4 : ∀ t1 t2 t3 t4 : Bool, (t1 || t2 || t3 || t4) = true →
    ∀ a0 : ZMod 5, imfPat false a0 = true → ∃ o : Bool,
      ((∀ z : ZMod 5, imfView false a0 o z = if z = -1 then 0 else 1) ∧
        imfGood false (imfTw t1 t2 t3 t4) a0 (a0 + sign o * 0)) ∨
      ((∀ z : ZMod 5, imfView false a0 o z = if z = -2 then 0 else 1) ∧
        imfGood false (imfTw t1 t2 t3 t4) a0 (a0 + sign o * (-1))) ∨
      ((∀ z : ZMod 5, imfView false a0 o z = if z = 2 then 0 else 1) ∧
        imfGood false (imfTw t1 t2 t3 t4) a0 (a0 + sign o * (-1))) := by
  decide

set_option synthInstance.maxSize 1024 in
/-- **The finite check, split configuration.** -/
private theorem imf_absS : ∀ sP sv t3 t4 : Bool, (t3 || t4) = true →
    ∀ a0 : ZMod 5, imfPat true a0 = true → ∃ o : Bool,
      ((∀ z : ZMod 5, imfView true a0 o z = if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧
        imfGood true (imfTw true false t3 t4) a0 (a0 + sign o * imfSg sP)) ∨
      ((∀ z : ZMod 5, imfView true a0 o z = if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
        imfGood true (imfTw true false t3 t4) a0 (a0 + sign o * imfSg sP)) ∨
      ((∀ z : ZMod 5, imfView true a0 o z = if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ∧
        imfGood true (imfTw true false t3 t4) a0 (a0 + sign o * imfSg sv)) := by
  decide

/-- The values of `imfTw t1 t2 t3 t4` at the five offsets: `false` at `0` and `t1`, `t2`, `t3`, `t4` at `1`, `2`, `3`, `4` respectively. This lets callers read off which offsets hold at least two robots. -/
private theorem imf_tw : ∀ t1 t2 t3 t4 : Bool, imfTw t1 t2 t3 t4 0 = false ∧
    imfTw t1 t2 t3 t4 1 = t1 ∧ imfTw t1 t2 t3 t4 2 = t2 ∧ imfTw t1 t2 t3 t4 3 = t3 ∧
    imfTw t1 t2 t3 t4 4 = t4 := by
  decide

/-- Every offset `a : ZMod 5` is one of `0`, `1`, `2`, `3` or `4`. Used to case-split an offset into the five concrete values. -/
private theorem imf_cases : ∀ a : ZMod 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
  decide

/-- Two distinct robots on node `x`. -/
def imfTower {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) : Prop :=
  ∃ i l, i ≠ l ∧ c i = x ∧ c l = x

/-- The invariant on a configuration. -/
def imfInvC {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ y : ZMod 5, ∃ b : Bool, (∀ a, (∃ i, c i = y + a) ↔ imfPat b a = true) ∧
    (b = true → imfTower c (y + 1) ∧ (imfTower c (y + 3) ∨ imfTower c (y + 4)))

/-- The view of a robot at `y + a0` with orientation `o` is `imfView b a0 o`, given that `hR` says a node `y + a` is occupied exactly when `imfPat b a = true`. Thus the view is `1` at relative offset `z` exactly when the node at offset `a0 + sign o * z` is in the pattern `b`. -/
private theorem imf_view {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ imfPat b a = true) (a0 : ZMod 5) (o : Bool) :
    view .none c (y + a0) o = imfView b a0 o := by
  funext z
  have h := hR (a0 + sign o * z)
  rw [← add_assoc] at h
  simp only [view, cap, imfView]
  by_cases hz : imfPat b (a0 + sign o * z) = true
  · obtain ⟨i, hi⟩ := h.2 hz
    have hpos : 0 < count c (y + a0 + sign o * z) :=
      Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    simp only [hz, ↓reduceIte]
    omega
  · have hzero : count c (y + a0 + sign o * z) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hz (h.1 ⟨i, (Finset.mem_filter.mp hi).2⟩)
    simp only [hz, hzero, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- After robot `j`, currently at `y + a0` by `hp`, moves to `y + d`, a node `y + x` is occupied exactly when `imfNew b (decide (exists i, i != j and c i = c j)) a0 d x = true`: the destination `d` is occupied, a node other than `a0` keeps the pattern `b`, and `a0` itself stays occupied only when another robot was already there. -/
private theorem imf_new {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ imfPat b a = true) (j : Fin k) (a0 d : ZMod 5)
    (hp : c j = y + a0) (x : ZMod 5) :
    (∃ i, Function.update c j (y + d) i = y + x) ↔
      imfNew b (decide (∃ i, i ≠ j ∧ c i = c j)) a0 d x = true := by
  have hupd : (∃ i, Function.update c j (y + d) i = y + x) ↔
      y + d = y + x ∨ ∃ i, i ≠ j ∧ c i = y + x := by
    constructor
    · rintro ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at hi
        exact Or.inl hi
      · rw [Function.update_of_ne hij] at hi
        exact Or.inr ⟨i, hij, hi⟩
    · rintro (h | ⟨i, hij, hi⟩)
      · exact ⟨j, by rw [Function.update_self, h]⟩
      · exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩
  rw [hupd]
  have hdx : y + d = y + x ↔ x = d := ⟨fun h => (add_left_cancel h).symm, fun h => by rw [h]⟩
  rw [hdx]
  by_cases hxa : x = a0
  · subst hxa
    rw [← hp]
    by_cases hxd : x = d <;> simp [imfNew, hxd]
  · have hother : (∃ i, i ≠ j ∧ c i = y + x) ↔ ∃ i, c i = y + x := by
      constructor
      · rintro ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, fun e => hxa ?_, hi⟩
        subst e
        exact add_left_cancel (hi.symm.trans hp)
    rw [hother, hR]
    by_cases hxd : x = d <;> simp [imfNew, hxd, hxa]

/-- If `hx : imfMu b T a0 d x = true`, then `y + x` holds a tower (two distinct robots) in the configuration after robot `j` moves from `y + a0` to `y + d`. Here `T` marks offsets known to hold towers before the move (`hT`), and `imfMu` is the lower bound on towers after the move: `d` is a new tower when it was already occupied and distinct from `a0`, offsets other than `a0` keep their towers, and `a0` keeps its tower when the move is a stay (`d = a0`). -/
private theorem imf_mu {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ imfPat b a = true) (T : ZMod 5 → Bool)
    (hT : ∀ a, T a = true → imfTower c (y + a)) (j : Fin k) (a0 d : ZMod 5)
    (hp : c j = y + a0) (x : ZMod 5) (hx : imfMu b T a0 d x = true) :
    imfTower (Function.update c j (y + d)) (y + x) := by
  simp only [imfMu, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hx
  have hne : ∀ m, c m = y + x → x ≠ a0 → m ≠ j := fun m hm hxa e =>
    hxa (add_left_cancel ((hm.symm.trans (congrArg c e)).trans hp))
  rcases hx with ⟨⟨hxd, hxa⟩, hpat⟩ | ⟨hxa, hTx⟩ | ⟨⟨_, hda⟩, hTx⟩
  · obtain ⟨i, hi⟩ := (hR x).2 hpat
    have hij : i ≠ j := hne i hi hxa
    exact ⟨i, j, hij, by rw [Function.update_of_ne hij, hi],
      by rw [Function.update_self, hxd]⟩
  · obtain ⟨i, l, hil, hi, hl⟩ := hT x hTx
    exact ⟨i, l, hil, by rw [Function.update_of_ne (hne i hi hxa), hi],
      by rw [Function.update_of_ne (hne l hl hxa), hl]⟩
  · have hc : Function.update c j (y + d) = c := by
      rw [hda, ← hp]
      exact Function.update_eq_self j c
    rw [hc]
    exact hT x hTx

/-- Moving robot `j` from `c j` by displacement `sign o * δ` preserves the invariant `imfInvC`, provided `hm` records whether another robot shares `j`'s node and `hG` says the move is good for the pattern-based invariant `imfGood b T a0 (a0 + sign o * δ)`. The new invariant is witnessed by `y + y'` and the new pattern flag from `hG`. -/
private theorem imf_finish {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ imfPat b a = true) (T : ZMod 5 → Bool)
    (hT : ∀ a, T a = true → imfTower c (y + a)) (j : Fin k) (a0 : ZMod 5)
    (hp : c j = y + a0) (hm : T a0 = decide (∃ i, i ≠ j ∧ c i = c j))
    (o : Bool) (δ : ZMod 5) (hG : imfGood b T a0 (a0 + sign o * δ)) :
    imfInvC (Function.update c j (c j + sign o * δ)) := by
  obtain ⟨y', b', hR', hM'⟩ := hG
  have hd : c j + sign o * δ = y + (a0 + sign o * δ) := by rw [hp, add_assoc]
  have hmu := imf_mu c y b hR T hT j a0 (a0 + sign o * δ) hp
  refine ⟨y + y', b', fun a => ?_, fun hb' => ?_⟩
  · rw [hd, add_assoc, imf_new c y b hR j a0 _ hp, ← hm, hR']
  · obtain ⟨h1, h34⟩ := hM' hb'
    rw [hd, add_assoc, add_assoc, add_assoc]
    exact ⟨hmu _ h1, h34.imp (hmu _) (hmu _)⟩

/-- For a move `mv ≠ .stay`, its displacement `(mv.delta : ZMod 5)` is `1` when `mv = .fwd` and `-1` otherwise, i.e. `imfSg (decide (mv = .fwd))`. -/
private theorem imf_delta (mv : Move) (h : mv ≠ .stay) :
    (mv.delta : ZMod 5) = imfSg (decide (mv = .fwd)) := by
  cases mv
  · exact absurd rfl h
  · decide
  · decide

/-- `imfTower c (c j)` — two distinct robots on robot `j`'s node — holds exactly when some other robot `i ≠ j` is on the same node, `c i = c j`. -/
private theorem imf_tower_iff {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) :
    imfTower c (c j) ↔ ∃ i, i ≠ j ∧ c i = c j := by
  constructor
  · rintro ⟨i, l, hil, hi, hl⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨l, fun e => hil e.symm, hl⟩
    · exact ⟨i, hij, hi⟩
  · rintro ⟨i, hij, hi⟩
    exact ⟨i, j, hij, hi, rfl⟩

/-- One round-robin step preserves the invariant: if `alg` has at least five robots and its moves on the four-node views are `stay` (hole at `-1`), `bwd` (hole at `-2`), and `bwd` (hole at `2`), and if the two split pair views agree on the same displacement `imfSg sP` while the isolated view `{0, 2, 3}` moves by `imfSg sv`, then from any configuration `c` satisfying `imfInvC`, some orientation `o` keeps `Function.update c j (dest .none alg c o j)` in `imfInvC` for the activated robot `j`. -/
private theorem imf_step (alg : RingProgram) (hk : 5 ≤ alg.robots) (sP sv : Bool)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move 5 (fun z => if z = 2 then 0 else 1) = .bwd)
    (hP1 : ((alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0)).delta : ZMod 5) =
      imfSg sP)
    (hP2 : ((alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0)).delta : ZMod 5) =
      imfSg sP)
    (hV : ((alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0)).delta : ZMod 5) =
      imfSg sv)
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) (hc : imfInvC c) :
    ∃ o, imfInvC (Function.update c j (dest .none alg c o j)) := by
  classical
  obtain ⟨y, b, hR, hM⟩ := hc
  have hp : c j = y + (c j - y) := by abel
  have ha0 : imfPat b (c j - y) = true := (hR _).1 ⟨j, hp⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ZMod 5 → Bool, T = fun a => decide (imfTower c (y + a)) := ⟨_, rfl⟩
  have hT : ∀ a, T a = true → imfTower c (y + a) := fun a h => by
    rw [hTdef] at h
    exact of_decide_eq_true h
  have hTt : ∀ a, imfTower c (y + a) → T a = true := fun a h => by
    rw [hTdef]
    exact decide_eq_true h
  have hm : T (c j - y) = decide (∃ i, i ≠ j ∧ c i = c j) := by
    have hiff : imfTower c (y + (c j - y)) ↔ ∃ i, i ≠ j ∧ c i = c j := by
      rw [← hp]
      exact imf_tower_iff c j
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun h => hiff.1 (hT _ h), fun h => hTt _ (hiff.2 h)⟩
  have hT0 : ∀ a, imfPat b a = false → T a = false := fun a ha => by
    cases hTa : T a
    · rfl
    · exfalso
      obtain ⟨i, _, _, hi, _⟩ := hT a hTa
      have h' := (hR a).1 ⟨i, hi⟩
      rw [ha] at h'
      exact Bool.false_ne_true h'
  have h00 : T 0 = false := hT0 0 (by cases b <;> decide)
  have hTw : T = imfTw (T 1) (T 2) (T 3) (T 4) := by
    funext a
    obtain ⟨e0, e1, e2, e3, e4⟩ := imf_tw (T 1) (T 2) (T 3) (T 4)
    rcases imf_cases a with rfl | rfl | rfl | rfl | rfl
    · rw [e0, h00]
    · rw [e1]
    · rw [e2]
    · rw [e3]
    · rw [e4]
  have hview (o : Bool) : view .none c (c j) o = imfView b (c j - y) o := by
    have := imf_view c y b hR (c j - y) o
    rwa [← hp] at this
  have fin (o : Bool) (f : ZMod 5 → ℕ) (mv : Move) (δ : ZMod 5)
      (hf : ∀ z, imfView b (c j - y) o z = f z)
      (hmv : alg.move 5 f = mv) (hδ : (mv.delta : ZMod 5) = δ)
      (hG : imfGood b T (c j - y) (c j - y + sign o * δ)) :
      ∃ o, imfInvC (Function.update c j (dest .none alg c o j)) := by
    refine ⟨o, ?_⟩
    have hd : dest .none alg c o j = c j + sign o * δ := by
      have hfv : view .none c (c j) o = f := (hview o).trans (funext hf)
      simp only [dest, hfv, hmv, hδ]
    rw [hd]
    exact imf_finish c y b hR T hT j _ hp hm o δ hG
  cases b
  · have hy : ∀ i, c i ≠ y := fun i hi => by
      have h' := (hR 0).1 ⟨i, by rw [add_zero]; exact hi⟩
      exact absurd h' (by decide)
    obtain ⟨a, ha⟩ : ∃ a, T a = true := by
      by_contra hno
      simp only [not_exists] at hno
      have hinj : Function.Injective c := by
        intro i l hil
        by_contra hne
        exact hno (c i - y) (hTt _ ⟨i, l, hne, by abel, by rw [← hil]; abel⟩)
      have hsub : Finset.univ.image c ⊆ Finset.univ.erase y := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_erase.2 ⟨hy i, Finset.mem_univ _⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hcard
      omega
    have hany : (T 1 || T 2 || T 3 || T 4) = true := by
      rcases imf_cases a with rfl | rfl | rfl | rfl | rfl
      · rw [h00] at ha
        exact absurd ha Bool.false_ne_true
      all_goals simp [ha]
    obtain ⟨o, hcase⟩ := imf_abs4 (T 1) (T 2) (T 3) (T 4) hany (c j - y) ha0
    rw [← hTw] at hcase
    rcases hcase with ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hf, hG⟩
    · exact fin o _ _ _ hf h0 rfl hG
    · exact fin o _ _ _ hf h1 rfl hG
    · exact fin o _ _ _ hf h2 rfl hG
  · have ht2 : T 2 = false := hT0 2 (by decide)
    obtain ⟨h1t, h34⟩ := hM rfl
    have ht1 : T 1 = true := hTt 1 h1t
    have ht34 : (T 3 || T 4) = true := by
      rcases h34 with h | h
      · simp [hTt 3 h]
      · simp [hTt 4 h]
    have hTw' : T = imfTw true false (T 3) (T 4) := hTw.trans (by rw [ht1, ht2])
    obtain ⟨o, hcase⟩ := imf_absS sP sv (T 3) (T 4) ht34 (c j - y) ha0
    rw [← hTw'] at hcase
    rcases hcase with ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hf, hG⟩
    · exact fin o _ _ _ hf rfl hP1 hG
    · exact fin o _ _ _ hf rfl hP2 hG
    · exact fin o _ _ _ hf rfl hV hG

/-- A configuration satisfying `imfInvC` is never gathered: nodes `y + 1` and `y + (-1)` are both occupied in either pattern (`b = false` or `b = true`), and they are distinct nodes, so the robots there cannot all be on one node. -/
private theorem imf_not_gathered {k : ℕ} (c : Fin k → ZMod 5) (hc : imfInvC c) :
    ¬ Gathered c := by
  intro hg
  obtain ⟨y, b, hR, _⟩ := hc
  obtain ⟨i, hi⟩ := (hR 1).2 (by cases b <;> decide)
  obtain ⟨l, hl⟩ := (hR (-1)).2 (by cases b <;> decide)
  have h := hg i l
  rw [hi, hl] at h
  exact absurd (add_left_cancel h) (by decide)

/-- Endpoints stay, inner robots step out (I' to the other inner node); the pair views agree and move (`P1 = P2 ≠ stay`: a pair robot can step onto its partner or away), and the isolated view `{0,2,3}` moves. -/
theorem fiveFour_esmoBwdT_isoMoveFree (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) = .bwd)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hF : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0))
    (hns : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ≠ .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  obtain ⟨y, hy, hcov⟩ := hc
  have hF' : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) =
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) := hF
  have hns' : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ≠ .stay := hns
  have hV' : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay := hV
  have hP1 := imf_delta _ hns'
  have hP2 : ((alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0)).delta : ZMod 5) =
      imfSg (decide (alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)) := by
    rw [← hF']
    exact hP1
  have hVd := imf_delta _ hV'
  have hstart : imfInvC (s alg.robots) := by
    refine ⟨y, false, fun a => ?_, fun e => absurd e (by decide)⟩
    have hpat : imfPat false a = true ↔ a ≠ 0 := by
      revert a
      decide
    rw [hpat]
    constructor
    · rintro ⟨i, hi⟩ ha
      subst ha
      exact hy i (by rw [add_zero] at hi; exact hi)
    · intro ha
      exact hcov _ (fun h => ha (add_left_cancel (h.trans (add_zero y).symm)))
  have hk0 : 0 < alg.robots := by omega
  have hstep := imf_step alg hk _ _ h0 h1 h2 hP1 hP2 hVd
  let active := rrSchedule alg.robots hk0
  let index : ℕ → Fin alg.robots := fun t => ⟨t % alg.robots, Nat.mod_lt t hk0⟩
  let orient (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) : Bool :=
    if h : imfInvC c then Classical.choose (hstep c j h) else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (s alg.robots) (fun t c =>
      Function.update c (index t) (dest .none alg c (orient c (index t)) (index t)))
  have hpos (t : ℕ) : pos (t + 1) = Function.update (pos t) (index t)
      (dest .none alg (pos t) (orient (pos t) (index t)) (index t)) := rfl
  have hinv : ∀ t, imfInvC (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      rw [hpos]
      simp only [orient, dite_eq_left ih]
      exact Classical.choose_spec (hstep (pos t) (index t) ih)
  have hact (t : ℕ) (j : Fin alg.robots) : j ∈ active t ↔ j = index t :=
    Set.mem_singleton_iff
  have hrr : RoundRobin active := by
    refine ⟨Equiv.refl _, fun t j ht => ?_⟩
    change ({index t} : Set (Fin alg.robots)) = {j}
    rw [show index t = j from Fin.ext ht]
  refine ⟨{
    pos := pos
    active := active
    orient := fun t => orient (pos t)
    start := rfl
    step_active := ?_
    step_idle := ?_
    sched := by
      rw [hs, ho]
      exact ⟨⟨fun t => ⟨index t, rfl⟩, rrSchedule_fair _ hk0⟩, hrr⟩ }, ?_⟩
  · intro t j hj
    have hj' := (hact t j).1 hj
    subst j
    rw [hpos, Function.update_self, hm]
  · intro t j hj
    rw [hpos, Function.update_of_ne (fun e => hj ((hact t j).2 e))]
  · exact not_gathers_of_forall (fun t => imf_not_gathered _ (hinv t))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
