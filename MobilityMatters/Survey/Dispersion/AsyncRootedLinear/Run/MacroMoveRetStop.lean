module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.Shared.DupRetlastView
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# A Retrace decision of a non-empty group is never the stop decision

| source | Lean name | status |
|---|---|---|
| (definitions) Retrace remaining set, child chain | `RS.ParOf`, `RS.SibStep`, `RS.Desc`, `RS.Earlier`, `RS.Under`, `RS.Up`, `RS.FromPort`, `RS.Rem`, `RS.ChildChain`, `RS.RetRem` | DEFINED |
| (helper) first and last step of a transitive closure | `rs_tg_first`, `rs_tg_last` | PROVED |
| (helper) a settled view at the node of a member is the light of a settled agent there | `rs_view` | PROVED |
| (helper) an agent with `par = 0` and nothing requested has an empty remaining set | `rs_rem_root` | PROVED (from `RS.ChildChain`) |
| (helper) the statement from `RS.RetRem` and `RS.ChildChain` at round `t` | `macroMove_ret_noStop_of` | PROVED (CONDITIONAL: `RS.RetRem R t`, `RS.ChildChain R t`) |

Piece of hub task 3633 (`macroMove_fresh_retrace`, Run/MacroMoveRetrace.lean). The member `i`
decides in stage `ARR` (`0`) of a Retrace step (mode `1` down, `2` up) at a full group, with
`decideRet o ms mode carry gsz`, `o` the minimum-label settled agent at its node. Route: the reverse-tree traversal invariant (Lemma 8; Run/RetraceTree*, hub #3615): at a root with no requested child (mode 1) or sibling (mode 2) the reverse traversal has visited every node, so every helper has been dropped at its home and the group is empty; a member deciding there contradicts `hmem`.

Reduction (proved): `o` is the light of a settled agent `j` at the node of `i` (`rs_view`); `RS.RetRem`
puts `i` in `RS.Rem R t j mode carry`; with `par j = 0` and nothing requested, `rs_rem_root` empties it:
the ancestors and earlier siblings of `j` need `par j > 0`, the child at port `last j - 1` (mode `1`)
needs `last j > 0` by `RS.ChildChain`, the sibling at port `carry - 1` needs `carry > 0`.  This file
does not prove the two invariants on every round (`RS.ChildChain`: Alg. 5 last/sib writes; `RS.RetRem`:
Lemma 8): `RS.ChildChain` on every round is `mr_childChain_all` (Run/MacroMoveRetrace.lean),
`RS.RetRem` from the first Retrace entry on is `RR.retRem_after` (Run/RetraceRemaining.lean), and
`RR.noStop` combines them.
Model: fair SSYNC atomic LCM, co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- `c` is a settled agent or helper recording `a` as its parent. -/
def RS.ParOf {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c a : Fin k) :
    Prop :=
  ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) ∧
    (decode (R.lt t c).reg).par = R.lab a + 1

/-- `s` (settled or helper) is the previous sibling of `x`. -/
def RS.SibStep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (s x : Fin k) :
    Prop :=
  ((R.lt t s).mem.data.val = 1 ∨ (R.lt t s).mem.data.val = 3) ∧
    0 < (decode (R.lt t x).reg).par ∧
    (decode (R.lt t s).reg).par = (decode (R.lt t x).reg).par ∧
    (decode (R.lt t s).reg).pAt + 1 = (decode (R.lt t x).reg).sib

/-- `c` is a strict descendant of `a`. -/
def RS.Desc {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c a : Fin k) :
    Prop :=
  Relation.TransGen (RS.ParOf R t) c a

/-- `s` is an earlier sibling of `x`. -/
def RS.Earlier {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (s x : Fin k) :
    Prop :=
  Relation.TransGen (RS.SibStep R t) s x

/-- `c` is in the subtree of `s`. -/
def RS.Under {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c s : Fin k) :
    Prop :=
  c = s ∨ RS.Desc R t c s

/-- `c` is in the subtree of an earlier sibling of `a` or of an ancestor of `a`. -/
def RS.Up {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c a : Fin k) :
    Prop :=
  ∃ x s, (x = a ∨ RS.Desc R t a x) ∧ RS.Earlier R t s x ∧ RS.Under R t c s

/-- `c` is in the subtree of the child of `a` at port `cy - 1` or of an earlier sibling of it. -/
def RS.FromPort {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c a : Fin k)
    (cy : ℕ) : Prop :=
  ∃ s s', RS.ParOf R t s a ∧ (decode (R.lt t s).reg).pAt + 1 = cy ∧
    (s' = s ∨ RS.Earlier R t s' s) ∧ RS.Under R t c s'

/-- The part of the tree the reverse traversal at the node of `a` (mode `m`, sibling pointer `cy`)
may still enter. -/
def RS.Rem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (a : Fin k)
    (m cy : ℕ) (c : Fin k) : Prop :=
  (m = 1 ∧ RS.Desc R t c a) ∨ (m ≠ 1 ∧ RS.FromPort R t c a cy) ∨ RS.Up R t c a ∨ RS.Desc R t a c

/-- Every tree child of `a` is the child at the last-child port of `a` or an earlier sibling of it. -/
def RS.ChildChain {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ c a, RS.ParOf R t c a → ∃ c', (decode (R.lt t c').reg).par = R.lab a + 1 ∧
    (decode (R.lt t c').reg).pAt + 1 = (decode (R.lt t a).reg).last ∧
    (c' = c ∨ RS.Earlier R t c c')

/-- Every member in stage `ARR` of a Retrace step lies in the remaining set of the settled agent at
its node. -/
def RS.RetRem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i o, IsMember R t i → (decode (R.lt t i).reg).mode ≠ 0 → (decode (R.lt t i).reg).stage = 0 →
    (R.lt t o).mem.data.val = 1 → R.pos t o = R.pos t i →
    RS.Rem R t o (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry i

theorem rs_tg_first {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.TransGen r a b) :
    ∃ c, r a c := by
  induction h with
  | single h => exact ⟨_, h⟩
  | tail _ _ ih => exact ih

theorem rs_tg_last {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.TransGen r a b) :
    ∃ c, r c b := by
  cases h with
  | single h => exact ⟨_, h⟩
  | tail _ h => exact ⟨_, h⟩

/-- A settled view co-located with a member `i` is the light of a settled agent at the node of `i`
(the shared `retlast_view` of Shared/DupRetlastView.lean). -/
theorem rs_view {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (i : Fin k) (hmem : IsMember R t i) (o : View)
    (hin : o ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)) (hrole : o.role = 1) :
    ∃ j : Fin k, viewOf (R.lt t j) = o ∧ R.pos t j = R.pos t i ∧ (R.lt t j).mem.data.val = 1 :=
  retlast_view R i hmem o hin hrole

/-- **The root has nothing left**: an agent `o` with no parent record lies in no remaining set
whose requested child (mode `1`, `last o = 0`) or sibling (otherwise, `cy = 0`) is absent. -/
theorem rs_rem_root {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hchain : RS.ChildChain R t) (o i : Fin k) (m cy : ℕ)
    (hpar : (decode (R.lt t o).reg).par = 0)
    (hwant : (if m = 1 then (decode (R.lt t o).reg).last else cy) = 0)
    (hrem : RS.Rem R t o m cy i) : False := by
  rcases hrem with ⟨hm, hd⟩ | ⟨hm, s, s', hs, hcy, -, -⟩ | ⟨x, s, hx, he, -⟩ | hd
  · obtain ⟨y, hy⟩ := rs_tg_last hd
    obtain ⟨c', -, hc', -⟩ := hchain y o hy
    rw [ite_cond_eq_true _ _ (eq_true hm)] at hwant
    omega
  · rw [ite_cond_eq_false _ _ (eq_false hm)] at hwant
    omega
  · rcases hx with rfl | hd
    · obtain ⟨y, hy⟩ := rs_tg_last he
      have := hy.2.1
      omega
    · obtain ⟨z, hz⟩ := rs_tg_first hd
      have := hz.2
      omega
  · obtain ⟨z, hz⟩ := rs_tg_first hd
    have := hz.2
    omega

/-- **The statement from the two invariants** at round `t`: the Retrace remaining set
(`RS.RetRem`, Lemma 8) and the child chain (`RS.ChildChain`, Alg. 5). -/
theorem macroMove_ret_noStop_of {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hrem : RS.RetRem R t) (hchain : RS.ChildChain R t)
    (i : Fin k) (hmem : IsMember R t i) (hst : (decode (R.lt t i).reg).stage = 0)
    (hmode : (decode (R.lt t i).reg).mode ≠ 0) (o : View)
    (hin : o ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)) (hrole : o.role = 1)
    (hwant : (if (decode (R.lt t i).reg).mode == 1 then o.r.last else (decode (R.lt t i).reg).carry) = 0) :
    o.r.par ≠ 0 := by
  obtain ⟨j, hview, hpos, hj1⟩ := rs_view R i hmem o hin hrole
  have hreg : o.r = decode (R.lt t j).reg := by rw [← hview]; rfl
  intro hpar
  rw [hreg] at hpar hwant
  refine rs_rem_root R hchain j i _ _ hpar ?_ (hrem i j hmem hmode hst hj1 hpos)
  by_cases hm : (decode (R.lt t i).reg).mode = 1
  · simpa [hm] using hwant
  · simpa [hm] using hwant

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
