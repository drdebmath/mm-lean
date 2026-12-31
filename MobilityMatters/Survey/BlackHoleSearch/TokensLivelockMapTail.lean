module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockExAfterTail

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43): after the port places freeze, an agent's map changes only finitely often

Piece of hub #3211 (`dobrev_explore_tail`, Lemmas 13–14, p. 43, TCS 472 (2013) 28–45
[Dobrev2013Tokens]), per agent; #3211 takes the maximum over the finitely many agents.

| Source | Lean name | Status |
|---|---|---|
| map changes of one frame: Alg. 2, Alg. 3 l. 18–23, R4 (p. 35) | `resMem`, `step1_map_cases` | PROVED |
| Lemma 14 (p. 43): after the port places freeze, an agent's map changes only finitely often | `dobrev_map_tail_agent` | PROVED |
| (helper) a lexicographic potential `(sS, aS, wS)` that no frame other than the take of a cautious step (`cs2`) increases, and that drops at every map change | `sS`, `aS`, `wS`, `Dec`, `step1_dec`, `exec_goodM`, `core_dec`, `rule_dec`, `step_dec` | PROVED |

Protocol `TokensProtocolImplementation.dobrevProtocol w` (hub #16 as repaired by #3112), native
semantics of `TokenPlaces.lean`. Standard axioms only. The reachable invariant `XI` (stack shape,
port bounds of cautious steps, of β and of the map), `PortOp`, `chosen_change` and
`eventually_const` come from the sibling `TokensLivelockExAfterTail` (Lemma 13).

## How the proof goes

The map changes only in `ini0` on an empty map, `exCand` with no candidate left (`addNode`),
`exAfter` with the flag set (`addQuasi`) and `r4fin` (`resetMap`) (`step1_map_cases`). The
potential of a memory is the triple, ordered lexicographically:
* `sS` = 1 until both storerooms are known safe, then 0 (`sr1`, `sr2` are never cleared; only
  `r4fin` and the take of a cautious step set them);
* `aS` = number of `exStart` frames that can still open an Explore without a new cautious step:
  not right below `cs0`/`cs1`/`cs2`, and on top of the stack only if `abort` is clear (Alg. 3 l. 1–2,
  R1 p. 32);
* `wS` = sum of frame weights: `ini0`, `ini1` weigh 1 while the map is empty; `exCand`, `exAfter`
  weigh `2c+1` and `exBeta`, `bGo`, `bChk` weigh `2c+2` (`c` = candidates left, Alg. 3 l. 4–23);
  the Verify frames weigh 1 (Alg. 4); `r4fin` weighs 1 once both storerooms are known (its R4
  triggers from `r4auto` and `grab3` need an unknown storeroom, and then `sS` pays for it).
Every frame other than `cs2` does not increase the triple and every map change decreases it
(`step1_dec`); `r4auto` does not increase it. After the freeze (`hother`) the take of `cs2` on a
port (below `D` by `XI`) would change a port place, so it never happens (`chosen_change`). Hence
from the freeze on the potential of agent `i` never increases and drops at every map change; its
three components become constant one after the other (`eventually_const`), and from then on the
map never changes.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockMapTail
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- The memory of a frame result. -/
def resMem : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- One control frame changes the map only in Initialize on an empty map (Alg. 2), at the end of
the candidate list (`addNode`, Alg. 3 l. 23), in the quasi-safe bookkeeping (`addQuasi`,
Alg. 3 l. 18–21) or in the R4 reset (`resetMap`, p. 35). -/
theorem step1_map_cases (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) :
    (resMem (step1 N Δ v m fr)).map = m.map ∨
    (fr = .ini0 ∧ m.map = []) ∨
    (fr = .exCand ∧ m.ex.cands = [] ∧ (resMem (step1 N Δ v m fr)).map = (addNode m).map) ∨
    (fr = .exAfter ∧ m.flag = true ∧ (resMem (step1 N Δ v m fr)).map = (addQuasi m).map) ∨
    (fr = .r4fin ∧ (resMem (step1 N Δ v m fr)).map = resetMap m.map) := by
  cases fr <;> simp only [step1] <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all [resMem, push, addNode, addQuasi]

/-! ## The potential -/

/-- `exStart` frames. -/
def isEx : Fr → Bool
  | .exStart _ _ => true
  | _ => false

/-- Number of `exStart` frames not right below a pending cautious step; the flag is the
blocking status of the position (for the top of the stack: the abort flag). -/
def cnt : Bool → List Fr → ℕ
  | _, [] => 0
  | bk, F :: R => (if isEx F = true ∧ bk = false then 1 else 0) +
      cnt (TokensLivelockExAfterTail.Blk F) R

/-- 1 on an empty map. -/
def empL (mp : List NodeRec) : ℕ := if mp.isEmpty then 1 else 0

/-- 1 once both storerooms are known safe. -/
def flB (a b : Bool) : ℕ := if a = true ∧ b = true then 1 else 0

/-- Frame weights (`c` candidates left, `e` empty map, `f` both storerooms known). -/
def wt (c e f : ℕ) : Fr → ℕ
  | .ini0 | .ini1 _ => e
  | .exCand | .exAfter => 2 * c + 1
  | .exBeta | .bGo _ _ | .bChk _ => 2 * c + 2
  | .vStart | .vH | .vSr | .vSrWait | .vLoop | .vH13 | .vFwd _ | .vBack _ => 1
  | .r4fin => f
  | _ => 0

/-- First component: a storeroom is not yet known safe. -/
def sS (m : Mem) : ℕ := 1 - flB m.sr1 m.sr2
/-- Second component: `exStart` frames that can open an Explore. -/
def aS (m : Mem) : ℕ := cnt m.abort m.stk
/-- Third component: the frame weights. -/
def wS (m : Mem) : ℕ := (m.stk.map (wt m.ex.cands.length (empL m.map) (flB m.sr1 m.sr2))).sum

/-- Lexicographically not larger. -/
def LEp (m m' : Mem) : Prop :=
  sS m' < sS m ∨ (sS m' = sS m ∧ (aS m' < aS m ∨ (aS m' = aS m ∧ wS m' ≤ wS m)))
/-- Lexicographically smaller. -/
def LTp (m m' : Mem) : Prop :=
  sS m' < sS m ∨ (sS m' = sS m ∧ (aS m' < aS m ∨ (aS m' = aS m ∧ wS m' < wS m)))
/-- The potential does not increase, and drops when the map changes. -/
def Dec (m m' : Mem) : Prop := LEp m m' ∧ (m'.map ≠ m.map → LTp m m')

/-- `Dec` is reflexive: a memory that does not change keeps its potential `(sS, aS, wS)` and its
map. Used for the frames, steps and agents that leave the memory of agent `i` untouched. -/
theorem dec_refl (m : Mem) : Dec m m := by
  refine ⟨Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩, fun h => absurd rfl h⟩

/-- `Dec` is transitive: two consecutive memory changes, each not increasing the potential and
each dropping it when the map changes, compose to one such change (if the map changes overall,
it changes in one of the two parts). Chains the frames of one `exec` run (`goodM_trans`) and the
pre-processing `r4auto ∘ arrive` with the run (`core_dec`). -/
theorem dec_trans {m m' m'' : Mem} (h1 : Dec m m') (h2 : Dec m' m'') : Dec m m'' := by
  obtain ⟨l1, s1⟩ := h1
  obtain ⟨l2, s2⟩ := h2
  unfold LEp at l1 l2
  refine ⟨by unfold LEp; omega, fun h => ?_⟩
  unfold LTp at *
  by_cases hm : m'.map = m.map
  · have := s2 (by rw [hm]; exact h)
    omega
  · have := s1 hm
    omega

/-- A blocked position never counts more `exStart` frames than an unblocked one: `cnt b R ≤
cnt false R`. Bounds `aS` when the top frame is popped and its blocking status passes to `R`. -/
theorem cnt_le (b : Bool) : ∀ R : List Fr, cnt b R ≤ cnt false R
  | [] => le_rfl
  | F :: R => by
    cases b
    · exact le_rfl
    · simp only [cnt]
      split_ifs <;> simp_all

/-- The storeroom indicator `flB` is at most 1, so `sS = 1 - flB` is 0 or 1. -/
theorem flB_le (a b : Bool) : flB a b ≤ 1 := by
  unfold flB; split <;> omega

/-- Both storerooms known safe: the indicator is 1. -/
@[simp] theorem flB_tt : flB true true = 1 := rfl
/-- `Sr1` not known safe: the indicator is 0. -/
@[simp] theorem flB_false (b : Bool) : flB false b = 0 := rfl

/-- The empty map has empty-map indicator 1. -/
@[simp] theorem empL_nil : empL [] = 1 := rfl
/-- A nonempty map has empty-map indicator 0. -/
@[simp] theorem empL_cons (a : NodeRec) (l : List NodeRec) : empL (a :: l) = 0 := rfl

/-- After `addNode` appends a node (Alg. 3 l. 23) the map is nonempty: indicator 0. -/
theorem empL_append_single (l : List NodeRec) (a : NodeRec) : empL (l ++ [a]) = 0 := by
  cases l <;> rfl

/-- Setting a port entry (`setPort`, used by `addNode` and `addQuasi`) keeps the map empty or
nonempty, so the empty-map indicator is unchanged. -/
@[simp] theorem empL_setPort (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) :
    empL (setPort mp x p val) = empL mp := by
  unfold setPort
  cases mp with
  | nil => simp
  | cons a l => cases x <;> simp [List.set]

/-- Frame weights are monotone in the three parameters (candidates left, empty-map indicator,
storeroom indicator). -/
theorem wt_mono {c c' e e' f f' : ℕ} (hc : c' ≤ c) (he : e' ≤ e) (hf : f' ≤ f) (F : Fr) :
    wt c' e' f' F ≤ wt c e f F := by
  cases F <;> simp only [wt] <;> omega

/-- The sum of frame weights over a stack is monotone in the three parameters (`wt_mono` frame by
frame); used in `step1_dec` to compare `wS` before and after a frame. -/
theorem wsum_mono {c c' e e' f f' : ℕ} (hc : c' ≤ c) (he : e' ≤ e) (hf : f' ≤ f) :
    ∀ R : List Fr, (R.map (wt c' e' f')).sum ≤ (R.map (wt c e f)).sum
  | [] => le_rfl
  | F :: R => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (wt_mono hc he hf F) (wsum_mono hc he hf R)

/-! ## One frame -/

open TokensLivelockExAfterTail in
/-- **One frame**, other than the take of a cautious step, does not increase the potential and
decreases it when it changes the map. -/
theorem step1_dec (N Δ : ℕ) (v : NView) (M : Mem) (F : Fr) (R : List Fr) (hM : M.stk = F :: R)
    (hF : ∀ l ini, F ≠ .cs2 l ini) :
    Dec M (resM (step1 N Δ v { M with stk := R } F)) := by
  have c1 := cnt_le true R
  have c2 := cnt_le M.abort R
  have f1 := flB_le M.sr1 M.sr2
  have hwA := wsum_mono (c := M.ex.cands.length) (c' := M.ex.cands.length) (e := empL M.map)
    (e' := 0) (f := flB M.sr1 M.sr2) (f' := flB M.sr1 M.sr2) le_rfl (Nat.zero_le _) le_rfl R
  have hwE := wsum_mono (c := M.ex.cands.length) (c' := M.ex.cands.length) (e := 1)
    (e' := 0) (f := flB M.sr1 M.sr2) (f' := flB M.sr1 M.sr2) le_rfl (Nat.zero_le _) le_rfl R
  cases F
  case cs2 l ini => exact absurd rfl (hF l ini)
  case exCand =>
    simp only [step1]
    split
    · rename_i hc
      simp_all [Dec, LEp, LTp, resM, aS, wS, sS, cnt, wt, isEx, Blk, addNode,
        empL_append_single]
      omega
    · rename_i x rest hc
      have hwC := wsum_mono (c := rest.length + 1) (c' := rest.length) (e := empL M.map)
        (e' := empL M.map) (f := flB M.sr1 M.sr2) (f' := flB M.sr1 M.sr2) (by omega) le_rfl
        le_rfl R
      simp_all [Dec, LEp, LTp, resM, push, aS, wS, sS, cnt, wt, isEx, Blk]
      omega
  case grab3 =>
    cases h1 : M.sr1 <;> cases h2 : M.sr2 <;>
      (simp only [step1]; (repeat' split) <;>
        simp_all [Dec, LEp, LTp, resM, push, aS, wS, sS, cnt, wt, isEx, Blk, primP, flB] <;>
        omega)
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [Dec, LEp, LTp, resM, push, aS, wS, sS, cnt, wt, isEx, Blk, addQuasi] <;> omega)

/-! ## The frame interpreter, the core rule, the guarded rule -/

open TokensLivelockExAfterTail in
/-- The invariant is kept, and either a port operation is issued or the potential behaves. -/
def GoodM (D : ℕ) (m : Mem) (r : Res) : Prop :=
  XI D (resM r) ∧ (PortOp D r ∨ Dec m (resM r))

open TokensLivelockExAfterTail in
/-- A result whose memory is the starting memory `m` is good for `m` when `XI D m` holds (the
potential is unchanged, `dec_refl`). -/
theorem goodM_refl (D : ℕ) (m : Mem) (h : XI D m) (r : Res) (hr : resM r = m) :
    GoodM D m r := by
  rw [GoodM, hr]; exact ⟨h, Or.inr (dec_refl m)⟩

open TokensLivelockExAfterTail in
/-- A control frame (`.ctl m'`, no port operation possible) good for `m`, followed by a result
good for `m'`, gives a result good for `m` (`dec_trans`). -/
theorem goodM_trans {D : ℕ} {m m' : Mem} {r : Res} (h1 : GoodM D m (.ctl m'))
    (h2 : GoodM D m' r) : GoodM D m r := by
  obtain ⟨-, hp1⟩ := h1
  rcases hp1 with hp1 | hd1
  · exact absurd hp1 (by simp [PortOp])
  obtain ⟨hX, hp2⟩ := h2
  refine ⟨hX, ?_⟩
  rcases hp2 with hp2 | hd2
  · exact Or.inl hp2
  · exact Or.inr (dec_trans hd1 hd2)

open TokensLivelockExAfterTail in
/-- One frame on a memory satisfying `XI D` is good: `XI` is kept (`step1_xi`, Lemma 13 sibling);
the take of a cautious step `cs2 l` issues a port operation on port `l < D` (by `XI`, `PortOp`),
and every other frame satisfies `Dec` (`step1_dec`). Needs `2 ≤ D`, `v.degree ≤ D` and the entry
port below `D`. -/
theorem frame_goodM (N Δ D : ℕ) (v : NView) (hD : 2 ≤ D) (hvd : v.degree ≤ D)
    (hve : entryN v < D) (m : Mem) (fr : Fr) (rest : List Fr) (hst : m.stk = fr :: rest)
    (h : XI D m) : GoodM D m (step1 N Δ v { m with stk := rest } fr) := by
  refine ⟨step1_xi N Δ D v hD hvd hve m fr rest hst h, ?_⟩
  by_cases hc : ∃ l ini, fr = .cs2 l ini
  · obtain ⟨l, ini, rfl⟩ := hc
    left
    have hp := h.2.2.2
    rw [hst, ps_cons] at hp
    have hl : l < D := hp.1
    simp [step1, PortOp, hl]
  · push Not at hc
    exact Or.inr (step1_dec N Δ v m fr rest hst hc)

open TokensLivelockExAfterTail in
/-- **The frame interpreter** `exec` (any fuel) from a memory with `XI D` returns a good result:
`XI` is kept, and either a port operation is issued or the potential behaves (`Dec`). Induction
on the fuel, chaining control frames with `goodM_trans`. -/
theorem exec_goodM (N Δ D : ℕ) (v : NView) (hD : 2 ≤ D) (hvd : v.degree ≤ D)
    (hve : entryN v < D) : ∀ f m, XI D m → GoodM D m (exec N Δ v f m) := by
  intro f
  induction f with
  | zero => intro m h; exact goodM_refl D m h _ rfl
  | succ f ih =>
    intro m h
    simp only [exec]
    split
    · exact goodM_refl D m h _ rfl
    · rename_i fr rest hst
      have hG := frame_goodM N Δ D v hD hvd hve m fr rest hst h
      cases hr : step1 N Δ v { m with stk := rest } fr with
      | ctl m' =>
        rw [hr] at hG
        exact goodM_trans hG (ih m' hG.1)
      | act o a wf m' => rw [hr] at hG; exact hG
      | fin g m' => rw [hr] at hG; exact hG

/-- Arrival bookkeeping (`arrive`) leaves the storeroom flags `sr1`, `sr2` unchanged. -/
theorem arrive_sr (u : NView) (m : Mem) :
    (arrive u m).sr1 = m.sr1 ∧ (arrive u m).sr2 = m.sr2 := by
  unfold arrive
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

open TokensLivelockExAfterTail in
/-- The pre-processing of a computational step, `arrive` then the automatic R4 trigger `r4auto`
(p. 35), satisfies `Dec`. When R4 fires the stack becomes `[r4go _, r4fin]`, which can raise
`wS` by the weight of `r4fin`; but R4 needs `Sr1` not known safe, so that weight is 0 and `aS`
does not grow; the map is unchanged (`arrive_eqs`). -/
theorem pre_dec (u : NView) (m : Mem) : Dec m (r4auto u (arrive u m)) := by
  obtain ⟨e1, e2, e3, e4⟩ := arrive_eqs u m
  obtain ⟨s1, s2⟩ := arrive_sr u m
  unfold r4auto
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hs : m.sr1 = false := s1 ▸ h.1.1.2
    have hA := Nat.zero_le (cnt m.abort m.stk)
    simp [Dec, LEp, LTp, sS, aS, wS, cnt, wt, isEx, Blk, e3, s1, s2, hs]
    omega
  · simp [Dec, LEp, LTp, sS, aS, wS, e1, e2, e3, e4, s1, s2]

open TokensLivelockExAfterTail in
/-- **The core rule** (p. 31) from a decoded memory `m0` with `XI D m0`: the new state decodes to
a memory `m2` with `XI D m2`, and either the rule requests a token operation on a port `l < D`
or `Dec m0 m2`. Combines `pre_good`, `pre_dec` and `exec_goodM` (256 frames). -/
theorem core_dec (N Δ D s : ℕ) (u : NView) (hD : 2 ≤ D) (hvd : u.degree ≤ D)
    (hve : entryN u < D) (m0 : Mem) (hm0 : Encodable.decode (α := Mem) s = some m0)
    (hX : XI D m0) :
    ∃ m2, Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m2 ∧ XI D m2 ∧
      ((∃ bb l, l < D ∧ (coreRule N Δ s u).op = some (bb, some l)) ∨ Dec m0 m2) := by
  have hX1 := (pre_good D u m0 hX).1
  have hP1 := pre_dec u m0
  have hG := exec_goodM N Δ D u hD hvd hve 256 _ hX1
  have key : ∀ r : Res, GoodM D (r4auto u (arrive u m0)) r →
      XI D (resM r) ∧ (PortOp D r ∨ Dec m0 (resM r)) := by
    rintro r ⟨hx, hp⟩
    refine ⟨hx, ?_⟩
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (dec_trans hP1 hp)
  have hK := key _ hG
  unfold coreRule
  rw [hm0]
  dsimp only
  obtain ⟨hXr, hPr⟩ := hK
  split
  · rename_i o a wf m' hr
    rw [hr] at hXr hPr
    have hop : (∃ bb l, l < D ∧ o = some (bb, some l)) ∨ Dec m0 m' := by
      rcases hPr with hp | hp
      · exact Or.inl (portOp_act hp)
      · exact Or.inr hp
    cases a with
    | wait =>
      dsimp only
      refine ⟨m', Encodable.encodek _, hXr, ?_⟩
      rcases hop with ⟨bb, l, hl, rfl⟩ | hp
      · exact Or.inl ⟨bb, l, hl, rfl⟩
      · exact Or.inr hp
    | go p =>
      dsimp only
      split
      · refine ⟨{ m' with pending := some p }, Encodable.encodek _, hXr, ?_⟩
        rcases hop with ⟨bb, l, hl, rfl⟩ | hp
        · exact Or.inl ⟨bb, l, hl, rfl⟩
        · exact Or.inr hp
      · refine ⟨m', Encodable.encodek _, hXr, ?_⟩
        rcases hop with ⟨bb, l, hl, rfl⟩ | hp
        · exact Or.inl ⟨bb, l, hl, rfl⟩
        · exact Or.inr hp
  · rename_i g m' hr
    rw [hr] at hXr hPr
    refine ⟨m', Encodable.encodek _, hXr, ?_⟩
    rcases hPr with hp | hp
    · exact absurd hp (by simp [PortOp])
    · exact Or.inr hp
  · rename_i m' hr
    rw [hr] at hXr hPr
    refine ⟨m', Encodable.encodek _, hXr, ?_⟩
    rcases hPr with hp | hp
    · exact absurd hp (by simp [PortOp])
    · exact Or.inr hp

open TokensLivelockExAfterTail in
/-- **The protocol's rule** (`dobrevProtocol w`, core rule behind the legality guard) from a
decoded memory `m0` with `XI w.D m0` on a view of degree `≤ w.D`: the new state decodes to `m2`,
and either the reply's operation is on a port `q : Fin w.D` or `Dec m0 m2`. When the guard fires
the state is kept (`dec_refl`). -/
theorem rule_dec (w : GraphInst) (s : ℕ) (v : LocalView w.D) (hvd : v.degree ≤ w.D) (m0 : Mem)
    (hm0 : Encodable.decode (α := Mem) s = some m0) (hX : XI w.D m0) :
    ∃ m2, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m2 ∧
      ((∃ (bb : Bool) (q : Fin w.D), ((dobrevProtocol w).rule s v).operation = some (bb, some q)) ∨
        Dec m0 m2) := by
  have hD := two_le_D w
  have hve : entryN (forget v) < w.D := by
    unfold entryN forget
    cases he : v.entry with
    | none => simp only [Option.map_none]; omega
    | some e => simp only [Option.map_some]; exact e.isLt
  change ∃ m2, Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m2 ∧
      ((∃ (bb : Bool) (q : Fin w.D), (genRule w.n (delta w) w.D s v).operation = some (bb, some q)) ∨
        Dec m0 m2)
  unfold genRule TokensProtocolImplementation.guard
  split
  · obtain ⟨m2, h1, -, h3⟩ := core_dec w.n (delta w) w.D s (forget v) hD hvd hve m0 hm0 hX
    refine ⟨m2, h1, ?_⟩
    rcases h3 with ⟨bb, l, hl, ho⟩ | h3
    · left
      refine ⟨bb, ⟨l, hl⟩, ?_⟩
      show convOp w.D (coreRule w.n (delta w) s (forget v)).op = _
      rw [ho]; simp [convOp, convPlace, hl]
    · exact Or.inr h3
  · exact ⟨m0, hm0, Or.inr (dec_refl m0)⟩

/-! ## One native step after the freeze -/

open TokensLivelockExAfterTail in
/-- **One step after the freeze**: the potential of agent `i` does not increase, and it drops
when the map of agent `i` changes. -/
theorem step_dec (w : GraphInst) (b : Fin w.n) {c d : Configuration w (delta w + 1)}
    {j : Fin (delta w + 1)} {dth : Bool} (hR : Reachable b (dobrevProtocol w) c)
    (hst : Step b (dobrevProtocol w) c d j dth)
    (hfz : ∀ z : Fin w.n × Place w.D, z ≠ (w.h, none) →
      d.resources.places z = c.resources.places z)
    (i : Fin (delta w + 1)) (m0 : Mem)
    (hm0 : Encodable.decode (α := Mem) (c.agents.state i) = some m0) :
    ∃ m2, Encodable.decode (α := Mem) (d.agents.state i) = some m2 ∧ Dec m0 m2 := by
  have hX := reach_xi w b hR i m0 hm0
  cases hst with
  | delay => exact ⟨m0, hm0, dec_refl m0⟩
  | node _ r en hc ht =>
    rw [compute_state]
    by_cases hj : i = j
    · subst hj
      rw [Function.update_self]
      obtain ⟨m2, h1, h3⟩ := rule_dec w _ (localView c i) (localView_degree_le c i) m0 hm0 hX
      refine ⟨m2, h1, ?_⟩
      rcases h3 with ⟨bb, q, hop⟩ | h3
      · exfalso
        rw [hop] at hc
        have hz := hfz (c.agents.pos i, some q) (by simp)
        rw [compute_resources] at hz
        exact chosen_change hc hz
      · exact h3
    · rw [Function.update_of_ne hj]; exact ⟨m0, hm0, dec_refl m0⟩
  | arrival _ p tail transit fifo safe r hc ht =>
    rw [compute_state]
    by_cases hj : i = j
    · subst hj
      rw [Function.update_self]
      have hm0' : Encodable.decode (α := Mem) ((delivered c b i p).agents.state i) = some m0 := by
        rw [delivered_state]; exact hm0
      obtain ⟨m2, h1, h3⟩ := rule_dec w _ (localView (delivered c b i p) i)
        (localView_degree_le _ i) m0 hm0' hX
      refine ⟨m2, h1, ?_⟩
      rcases h3 with ⟨bb, q, hop⟩ | h3
      · exfalso
        rw [hop] at hc
        have hz := hfz (w.G.nbr (c.agents.pos i) p, some q) (by simp)
        rw [compute_resources] at hz
        exact chosen_change hc hz
      · exact h3
    · rw [Function.update_of_ne hj, delivered_state]
      exact ⟨m0, hm0, dec_refl m0⟩
  | death _ p tail transit fifo black =>
    refine ⟨m0, ?_, dec_refl m0⟩
    show Encodable.decode (α := Mem) ((delivered c b j p).agents.state i) = some m0
    rw [delivered_state]; exact hm0

/-- **Lemma 14 (p. 43), per agent** [Dobrev2013Tokens]: in an execution of `dobrevProtocol w`
with black hole `b ≠ w.h` under the scheduler, if from some time on no place other than the
homebase centre `(w.h, none)` changes its token count (`hother`, the freeze), then for every
agent `i` there is a time after which its decoded map never changes in a step. The potential
`(sS, aS, wS)` never increases after the freeze (`step_dec`) and drops at every map change, so
its components become constant in turn (`eventually_const`). `hb` and `hs` are not used by
the proof; they record the setting of #3211. -/
theorem dobrev_map_tail_agent (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (hother : ∃ T, ∀ t, T ≤ t → ∀ z : Fin w.n × Place w.D, z ≠ (w.h, none) →
      (e.config (t+1)).resources.places z = (e.config t).resources.places z)
    (i : Fin (delta w + 1)) :
    ∃ T, ∀ t, T ≤ t → ∀ m m',
      Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m →
      Encodable.decode (α := Mem) ((e.config (t+1)).agents.state i) = some m' →
      m'.map = m.map := by
  have _hb := hb
  have _hs := hs
  obtain ⟨T, hT⟩ := hother
  have hcod : ∀ t, ∃ m, Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m := by
    intro t
    obtain ⟨m, hm⟩ := dobrev_states_coded w b (execution_reachable e t) i
    exact ⟨m, by rw [hm, Encodable.encodek]⟩
  let mt : ℕ → Mem := fun t =>
    (Encodable.decode (α := Mem) ((e.config t).agents.state i)).getD mem0
  have hmt : ∀ t, Encodable.decode (α := Mem) ((e.config t).agents.state i) = some (mt t) := by
    intro t
    obtain ⟨m, hm⟩ := hcod t
    simp only [mt, hm, Option.getD_some]
  have hD : ∀ t, T ≤ t → Dec (mt t) (mt (t + 1)) := by
    intro t ht
    obtain ⟨m2, h2, hd⟩ := step_dec w b (execution_reachable e t) (e.next t) (hT t ht) i (mt t)
      (hmt t)
    rw [hmt (t + 1)] at h2
    cases h2
    exact hd
  obtain ⟨T1, hT1, h1⟩ := TokensLivelockExAfterTail.eventually_const (fun t => sS (mt t))
    (sS (mt T)) T le_rfl (fun t ht => by
      have := (hD t ht).1
      unfold LEp at this
      omega)
  obtain ⟨T2, hT2, h2⟩ := TokensLivelockExAfterTail.eventually_const (fun t => aS (mt t))
    (aS (mt T1)) T1 le_rfl (fun t ht => by
      have := (hD t (by omega)).1
      have h1t := h1 t ht
      unfold LEp at this
      omega)
  obtain ⟨T3, hT3, h3⟩ := TokensLivelockExAfterTail.eventually_const (fun t => wS (mt t))
    (wS (mt T2)) T2 le_rfl (fun t ht => by
      have := (hD t (by omega)).1
      have h1t := h1 t (by omega)
      have h2t := h2 t ht
      unfold LEp at this
      omega)
  refine ⟨T3, fun t ht m m' hm hm' => ?_⟩
  rw [hmt t] at hm
  cases hm
  rw [hmt (t + 1)] at hm'
  cases hm'
  by_contra hne
  have hlt := (hD t (by omega)).2 hne
  have h1t := h1 t (by omega)
  have h2t := h2 t (by omega)
  have h3t := h3 t ht
  unfold LTp at hlt
  omega

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockMapTail
