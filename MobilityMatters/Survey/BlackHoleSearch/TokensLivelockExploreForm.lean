module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyForm
public import MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterHalts
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockIniRank

@[expose] public section

/-!
# Dobrev et al. (2013), Alg. 1, 3, 5, 7 and R1 (pp. 32–37): the stack of an agent inside Explore

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 1
(p. 32), R1 cautious step (p. 32), Alg. 3 Explore (p. 34), Alg. 4 Verify (p. 36), Alg. 5
Grab-Token (p. 36), Alg. 7 Wake-Up (p. 37). Piece of hub #3306
(`TokensLivelockExploreRank.dobrev_explore_rank`, Lemma 13 p. 43).

On every reachable configuration the decoded memory `m` of every agent satisfies `EShape w.D m`:
`mainLoop` is the bottom frame; no Wake-Up/Grab-Token frame sits on a stack with a main-scan frame
`scan _ _ false`; the ports of the frames `cs1`, `cs2` are below `w.D`; the flag `abort` is set on
an Explore stack only when `exStart` or `bChk` is on top (the frames that read it, directly below
`cs0`); and an Explore stack without Wake-Up/Grab-Token frames is one of the forms of `EGram`
(Explore frame directly above `mainLoop`, `exCand` under `bBack`, the cautious step `cs0`–`cs3`
above `exStart`/`bChk`, the waiting cycle `cyc`/`bWait` above `bGo`, a Verify segment above
`exAfter`), with `j < β.length` for `bChk j`.

| Source | Lean name | Status |
|---|---|---|
| Alg. 3 / Alg. 5 / Alg. 7 frames | `isEx`, `isWG` | DEFINED |
| stack forms | `CsF`, `BgF`, `BeF`, `EGram`, `EShape` | DEFINED |
| memory facts carried through the interpreter | `csT`, `topAb`, `Aux`, `ResOK`, `MapB`, `frOK`, `DB`, `Inv` | DEFINED |
| one frame / `exec` keep `Aux` and clear `abort` | `step_aux`, `exec_aux` | PROVED |
| one frame / `exec` keep the port bounds | `step_db`, `exec_db` | PROVED |
| the invariant on reachable configurations | `reachable_inv` | PROVED |
| Alg. 1–7, R1: the stack forms on reachable configurations | `dobrev_explore_form` | PROVED |

Proof outline. `Inv w.D m` (the grammar `TokensInterpreterHalts.Good`, `Aux`, `abort = false`
and `DB`) holds for the initial memory and is kept by arrival, the R4 trigger (`start_inv`) and
every run of the interpreter that stops (`exec_aux`, `exec_db`, with `dobrev_exec_stops`), hence
by the guarded rule (`rule_inv`) and on every reachable configuration (`reachable_inv`). From
`Inv`: `good_ml` gives the bottom `mainLoop`, `good_wg` the Wake-Up/Grab-Token clause, `DB` the
`cs1`/`cs2` port bound, `abort = false` makes the `abort` clause vacuous, and `egram_of` reads
the Explore forms off `Good` and `Aux`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockExploreForm
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- Explore frames (Alg. 3, p. 34). -/
def isEx : Fr → Bool
  | .exStart _ _ | .exBeta | .bGo _ _ | .bChk _ | .bBack => true
  | _ => false

/-- Wake-Up (Alg. 7) and Grab-Token (Alg. 5) frames. -/
def isWG : Fr → Bool
  | .wk0 | .wk1 | .grab0 | .grab1 | .grab2 | .grab3 => true
  | _ => false

/-- What may lie above `exStart` or `bChk`: the cautious step R1 (p. 32) after its last
Wake-Up/Grab-Token frame has left. -/
def CsF : List Fr → Prop
  | [] | [.cs0 _ false] | [.cs1 _ false] | [.cs2 _ false] | [.home, .route _, .cs3 _]
  | [.route _, .cs3 _] | [.cs3 _] => True
  | _ => False

/-- What may lie above `bGo`: the waiting cycle (Alg. 3 l. 6–8). -/
def BgF : List Fr → Prop
  | [] | [.cyc false _ _, .bWait _, .cyc true _ _] | [.bWait _, .cyc true _ _]
  | [.cyc true _ _] => True
  | _ => False

/-- What may lie above `exBeta`: the walk to the storeroom (Alg. 3 l. 3). -/
def BeF : List Fr → Prop
  | [] | [.home, .route _] | [.route _] => True
  | _ => False

/-- The forms of an Explore stack without Wake-Up/Grab-Token frames. -/
def EGram (m : Mem) : Prop :=
  ∃ T : List Fr,
    (CsF T ∧ ∃ u l1, m.stk = T ++ [.exStart u l1, .mainLoop]) ∨
    (CsF T ∧ ∃ j, m.stk = T ++ [.bChk j, .mainLoop] ∧ j < m.ex.beta.length) ∨
    (BeF T ∧ m.stk = T ++ [.exBeta, .mainLoop]) ∨
    (BgF T ∧ ∃ j lp, m.stk = T ++ [.bGo j lp, .mainLoop]) ∨
    m.stk = [.bBack, .exCand, .mainLoop] ∨ m.stk = [.exCand, .mainLoop] ∨
    (TokensLivelockVerifyForm.VForm T ∧ m.stk = T ++ [.exAfter, .mainLoop])

/-- The stack invariant of a stored memory, for the port bound `D`. -/
def EShape (D : ℕ) (m : Mem) : Prop :=
  (∀ A B, m.stk = A ++ Fr.mainLoop :: B → B = []) ∧
  (m.stk.any isWG = true → ∀ x h, Fr.scan x h false ∉ m.stk) ∧
  (∀ l ini, Fr.cs1 l ini ∈ m.stk ∨ Fr.cs2 l ini ∈ m.stk → l < D) ∧
  (m.abort = true → m.stk.any isEx = true →
    (∃ u l1 s, m.stk = .exStart u l1 :: s) ∨ ∃ j s, m.stk = .bChk j :: s) ∧
  ((m.stk.any isEx = true ∨ Fr.exAfter ∈ m.stk ∨ Fr.exCand ∈ m.stk) →
    m.stk.any isWG = false → EGram m)

/-- The flag `ini` of a cautious-step frame (`true` only during Initialize). -/
def csT : Fr → Bool
  | .cs0 _ b | .cs1 _ b | .cs2 _ b => b
  | _ => false

/-- Top frames that read the flag `abort` (directly below `cs0`). -/
def topAb : List Fr → Bool
  | .ini1 _ :: _ | .exStart _ _ :: _ | .bChk _ :: _ => true
  | _ => false

/-- Memory facts carried with the stack `s`: `abort` only below a reading frame, the index of
`bChk` inside β, and no Initialize cautious step on an Explore stack. -/
def Aux (m : Mem) (s : List Fr) : Prop :=
  (m.abort = true → topAb s = true) ∧ (∀ j, Fr.bChk j ∈ s → j < m.ex.beta.length) ∧
  (s.any csT = true → s.any isEx = false)

/-- What one frame must deliver: `Aux`, and `abort` cleared at an atomic result. -/
def ResOK : Res → Prop
  | .ctl m' => Aux m' m'.stk
  | .act _ _ _ m' => Aux m' m'.stk ∧ m'.abort = false
  | .fin _ m' => Aux m' m'.stk ∧ m'.abort = false

/-- Map records with degree and parent ports below the port bound `D`. -/
def MapB (D : ℕ) (mp : List NodeRec) : Prop :=
  ∀ nd ∈ mp, nd.deg ≤ D ∧ nd.par.2.1 < D ∧ nd.par.2.2 < D

/-- Port parameters of frames that lead to a cautious step. -/
def frOK (D : ℕ) : Fr → Prop
  | .cs0 l _ | .cs1 l _ | .cs2 l _ | .exStart _ l => l < D
  | _ => True

/-- Every port the memory may hand to a cautious step is below `D`. -/
def DB (D : ℕ) (m : Mem) (s : List Fr) : Prop :=
  MapB D m.map ∧ (∀ t ∈ m.ex.beta, t.1 < D) ∧ m.ex.l1 < D ∧ m.ex.l2 < D ∧ m.ex.dv ≤ D ∧
    ∀ f ∈ s, frOK D f

/-- The map record read at any index `x` has degree at most `D` and parent ports below `D`: an
index inside the map gives a record of `mp` (`MapB`), an index outside gives the default record
(degree `0`, parent ports `0`, below `D` by `0 < D`). -/
theorem nodeAt_bound {D : ℕ} {mp : List NodeRec} (hm : MapB D mp) (hD : 0 < D) (x : ℕ) :
    (nodeAt mp x).deg ≤ D ∧ (nodeAt mp x).par.2.1 < D ∧ (nodeAt mp x).par.2.2 < D := by
  unfold nodeAt
  rw [List.getD_eq_getElem?_getD]
  cases h : mp[x]? with
  | none => exact ⟨Nat.zero_le _, hD, hD⟩
  | some nd => exact hm nd (List.mem_of_getElem? h)

/-- Setting one port entry of a map record (`setPort`) keeps `MapB`: degree and parent of the
changed record are those of `nodeAt mp x` (`nodeAt_bound`). -/
theorem mapB_setPort {D : ℕ} {mp : List NodeRec} (hm : MapB D mp) (hD : 0 < D) (x p : ℕ)
    (val : ℕ × ℕ × ℕ) : MapB D (setPort mp x p val) := by
  intro nd hnd
  unfold setPort at hnd
  rcases List.mem_or_eq_of_mem_set hnd with h | rfl
  · exact hm _ h
  · exact nodeAt_bound hm hD x

/-- Adding a new node to the map (`addNode`, Alg. 3: the explored node reached by the cautious
step) keeps `MapB` when its degree `dv` is at most `D` and its parent ports `l1`, `l2` are below
`D`. -/
theorem mapB_addNode {D : ℕ} (m : Mem) (hm : MapB D m.map) (hD : 0 < D) (hdv : m.ex.dv ≤ D)
    (hl1 : m.ex.l1 < D) (hl2 : m.ex.l2 < D) : MapB D (addNode m).map := by
  intro nd hnd
  simp only [addNode, List.mem_append, List.mem_singleton] at hnd
  rcases hnd with h | rfl
  · exact mapB_setPort hm hD _ _ _ nd h
  · exact ⟨hdv, hl1, hl2⟩

/-- Recording a quasi-safe edge (`addQuasi`, two `setPort` updates) keeps `MapB`. -/
theorem mapB_addQuasi {D : ℕ} (m : Mem) (hm : MapB D m.map) (hD : 0 < D) :
    MapB D (addQuasi m).map :=
  mapB_setPort (mapB_setPort hm hD _ _ _) hD _ _ _

/-- Resetting the map to its homebase record (`resetMap`) keeps `MapB`: the degree is the
old homebase degree, the parent ports are `0 < D`. -/
theorem mapB_resetMap {D : ℕ} {mp : List NodeRec} (hm : MapB D mp) (hD : 0 < D) :
    MapB D (resetMap mp) := by
  cases mp with
  | nil => intro nd hnd; simp [resetMap] at hnd
  | cons nd0 r =>
    intro nd hnd
    simp only [resetMap, List.mem_singleton] at hnd
    subst hnd
    exact ⟨(hm nd0 List.mem_cons_self).1, hD, hD⟩

/-- Every (outgoing, incoming) port pair of a safe-tree path `pathSteps mp f x` is below `D`:
each pair is the parent pair of a record read with `nodeAt` (`nodeAt_bound`). Induction on the
fuel `f`. -/
theorem pathSteps_bound {D : ℕ} {mp : List NodeRec} (hm : MapB D mp) (hD : 0 < D) :
    ∀ f x, ∀ t ∈ pathSteps mp f x, t.1 < D ∧ t.2 < D
  | 0, x => by simp [pathSteps]
  | f + 1, x => by
    intro t ht
    simp only [pathSteps] at ht
    split at ht
    · simp at ht
    · simp only [List.mem_append, List.mem_singleton] at ht
      rcases ht with h | rfl
      · exact pathSteps_bound hm hD f _ t h
      · exact ⟨(nodeAt_bound hm hD x).2.1, (nodeAt_bound hm hD x).2.2⟩

/-- Every outgoing port of the sequence β (`mkBeta`, p. 33) is below `D`, given the storeroom
port `prim`, the entry port `e` and the explored port `l1` below `D`; the safe-tree parts follow
from `pathSteps_bound` (both components, since the return part is reversed). -/
theorem mkBeta_bound {D : ℕ} {mp : List NodeRec} (hm : MapB D mp) (hD : 0 < D)
    {prim e u l1 l2 w : ℕ} (hp : prim < D) (he : e < D) (hl1 : l1 < D) :
    ∀ t ∈ mkBeta mp prim e u l1 l2 w, t.1 < D := by
  intro t ht
  simp only [mkBeta, List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at ht
  rcases ht with (((rfl | h) | rfl) | ⟨s, hs, rfl⟩) | rfl
  · exact he
  · exact (pathSteps_bound hm hD _ _ t h).1
  · exact hl1
  · exact (pathSteps_bound hm hD _ _ s hs).2
  · exact hp

/-- The primary storeroom port is `0` or `1`. -/
theorem primP_le (m : Mem) : primP m ≤ 1 := by
  unfold primP; split <;> simp

/-- The port read at position `j` of β with default `(0, 0)` is below `D` when every port of β
is (the default port `0` by `0 < D`). -/
theorem getD_bound {D : ℕ} {beta : List (ℕ × ℕ)} (hb : ∀ t ∈ beta, t.1 < D) (hD : 0 < D) (j : ℕ) :
    (beta.getD j (0, 0)).1 < D := by
  rw [List.getD_eq_getElem?_getD]
  cases h : beta[j]? with
  | none => exact hD
  | some t => exact hb t (List.mem_of_getElem? h)

/-- A port found by `find?` in `List.range n` is below `n` (used for the scan of Alg. 1, which
searches the ports below the recorded degree). -/
theorem find_range_lt {n p : ℕ} {P : ℕ → Bool} (h : (List.range n).find? P = some p) : p < n := by
  have := List.mem_of_find?_eq_some h
  simpa using this

open TokensInterpreterHalts in
/-- The invariant of a stored memory. -/
def Inv (D : ℕ) (m : Mem) : Prop := Good m.stk ∧ Aux m m.stk ∧ m.abort = false ∧ DB D m m.stk

open TokensInterpreterHalts in
/-- `step_aux` for the frames of group `0` (`home`, `route`). -/
theorem step_aux0 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 0)
    (hg : Good (f :: m.stk)) (ha : Aux m (f :: m.stk)) : ResOK (step1 N Δ v m f) := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx, HomeCtx, RouteCtx, IsW, IsT, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1] <;>
    repeat' split
  all_goals simp_all [ResOK, Aux, topAb, csT, isEx, push]

open TokensInterpreterHalts in
/-- `step_aux` for the frames of group `1` (Grab-Token `grab0`–`grab3`, Wake-Up `wk0`, `wk1`). -/
theorem step_aux1 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 1)
    (hg : Good (f :: m.stk)) (ha : Aux m (f :: m.stk)) : ResOK (step1 N Δ v m f) := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx, IsW, IsX, IsT, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1] <;>
    repeat' split
  all_goals simp_all [ResOK, Aux, topAb, csT, isEx, push]

open TokensInterpreterHalts in
/-- `step_aux` for the frames of group `2` (`mainLoop`, `scan`, `ini0`, `ini1`, the cautious
step `cs0`–`cs3`, `exStart`, `bChk`, `r4fin`). -/
theorem step_aux2 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 2)
    (hg : Good (f :: m.stk)) (ha : Aux m (f :: m.stk)) : ResOK (step1 N Δ v m f) := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1, Bool.false_eq_true, ↓reduceIte] <;>
    repeat' split
  all_goals simp_all [ResOK, Aux, topAb, csT, isEx, push]

open TokensInterpreterHalts in
/-- `step_aux` for the frames of group `3` (all other frames: β walk, Verify, Suspend, R4). -/
theorem step_aux3 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 3)
    (hg : Good (f :: m.stk)) (ha : Aux m (f :: m.stk)) : ResOK (step1 N Δ v m f) := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1, Bool.false_eq_true, ↓reduceIte] <;>
    repeat' split
  all_goals simp_all [ResOK, Aux, topAb, csT, isEx, push, addNode, addQuasi]

open TokensInterpreterHalts in
/-- One frame keeps `Aux` and clears `abort` at an atomic result. -/
theorem step_aux (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr)
    (hg : Good (f :: m.stk)) (ha : Aux m (f :: m.stk)) : ResOK (step1 N Δ v m f) := by
  have : grp f = 0 ∨ grp f = 1 ∨ grp f = 2 ∨ grp f = 3 := by
    cases f <;> simp [grp]
  rcases this with h | h | h | h
  · exact step_aux0 N Δ v m f h hg ha
  · exact step_aux1 N Δ v m f h hg ha
  · exact step_aux2 N Δ v m f h hg ha
  · exact step_aux3 N Δ v m f h hg ha

open TokensInterpreterHalts in
/-- The interpreter, when it stops at an atomic frame, keeps `Aux` and leaves `abort` cleared. -/
theorem exec_aux (N Δ : ℕ) (v : NView) :
    ∀ (n : ℕ) (m : Mem), Good m.stk → Aux m m.stk → ExecStops N Δ v n m →
      Aux (resMem (exec N Δ v n m)) (resMem (exec N Δ v n m)).stk ∧
        (resMem (exec N Δ v n m)).abort = false
  | 0, m, _, _, hs => by simp only [ExecStops] at hs
  | n + 1, m, hg, ha, hs => by
    cases hst : m.stk with
    | nil => simp only [ExecStops, hst] at hs
    | cons fr rest =>
      simp only [exec, hst]
      simp only [ExecStops, hst] at hs
      have hg' : Good (fr :: ({ m with stk := rest } : Mem).stk) := hst ▸ hg
      have ha' : Aux { m with stk := rest } (fr :: ({ m with stk := rest } : Mem).stk) := by
        rw [hst] at ha; exact ha
      have hstep := step_aux N Δ v _ fr hg' ha'
      have hgood := good_step N Δ v _ fr hg'
      generalize step1 N Δ v { m with stk := rest } fr = r at hstep hgood hs ⊢
      cases r with
      | ctl m' => exact exec_aux N Δ v n m' hgood hstep hs
      | act o a wf m' => exact hstep
      | fin g m' => exact hstep

/-- One frame keeps every port of a coming cautious step below `D`, on a view with degree and
entry port below `D` (`2 ≤ D`: the storeroom ports `0`, `1`). -/
theorem step_db (N Δ D : ℕ) (v : NView) (m : Mem) (f : Fr) (hD : 2 ≤ D)
    (hv : v.degree ≤ D) (he : entryN v < D) (h : DB D m (f :: m.stk)) :
    DB D (TokensInterpreterHalts.resMem (step1 N Δ v m f))
      (TokensInterpreterHalts.resMem (step1 N Δ v m f)).stk := by
  have hD0 : 0 < D := by omega
  obtain ⟨hm, hb, hl1, hl2, hdv, hs⟩ := h
  have hf : frOK D f := hs f List.mem_cons_self
  replace hs : ∀ g ∈ m.stk, frOK D g := fun g hg => hs g (List.mem_cons_of_mem _ hg)
  cases f <;> simp only [step1] <;> (repeat' split) <;>
    simp only [DB, push, TokensInterpreterHalts.resMem, addNode, addQuasi, List.cons_append,
      List.nil_append, List.forall_mem_cons] <;>
    (repeat' apply And.intro) <;>
    first
      | assumption
      | trivial
      | exact getD_bound hb hD0 _
      | exact mkBeta_bound hm hD0 (lt_of_le_of_lt (primP_le _) (by omega)) he hl1
      | exact mapB_addNode m hm hD0 hdv hl1 hl2
      | exact mapB_addQuasi m hm hD0
      | exact mapB_resetMap hm hD0
      | (intro nd hnd; simp at hnd; subst hnd; exact ⟨hv, hD0, hD0⟩)
      | (simp only [frOK]; omega)
      | (intro g hg; simp at hg)
      | (simp only [frOK]
         exact lt_of_lt_of_le (find_range_lt (by assumption)) (nodeAt_bound hm hD0 _).1)

/-- The interpreter keeps every port of a coming cautious step below `D` (`step_db` along the
control frames), on a view with degree and entry port below `D`, for any fuel. -/
theorem exec_db (N Δ D : ℕ) (v : NView) (hD : 2 ≤ D) (hv : v.degree ≤ D) (he : entryN v < D) :
    ∀ (n : ℕ) (m : Mem), DB D m m.stk →
      DB D (TokensInterpreterHalts.resMem (exec N Δ v n m))
        (TokensInterpreterHalts.resMem (exec N Δ v n m)).stk
  | 0, m, h => by simp only [exec, TokensInterpreterHalts.resMem]; exact h
  | n + 1, m, h => by
    cases hst : m.stk with
    | nil => simp only [exec, hst, TokensInterpreterHalts.resMem]; rw [hst] at h; exact h
    | cons fr rest =>
      simp only [exec, hst]
      have h1 : DB D { m with stk := rest } (fr :: ({ m with stk := rest } : Mem).stk) := by
        rw [hst] at h; exact h
      have h2 := step_db N Δ D v _ fr hD hv he h1
      generalize step1 N Δ v { m with stk := rest } fr = r at h2 ⊢
      cases r with
      | ctl m' => exact exec_db N Δ D v hD hv he n m' h2
      | act o a wf m' => exact h2
      | fin g m' => exact h2

/-- The entry port of a forgotten real view is below the port bound (`0` when there is no
entry, by `0 < D`). -/
theorem entryN_forget_lt {D : ℕ} (hD : 0 < D) (v : LocalView D) : entryN (forget v) < D := by
  unfold entryN forget
  cases h : v.entry with
  | none => simpa using hD
  | some e => simp

open TokensInterpreterHalts in
/-- Arrival bookkeeping and the R4 trigger keep the invariant (the stack only through R4). -/
theorem start_inv (D : ℕ) (v : NView) (m0 : Mem) (h : Inv D m0) :
    Good (r4auto v (arrive v m0)).stk ∧ Aux (r4auto v (arrive v m0)) (r4auto v (arrive v m0)).stk ∧
      DB D (r4auto v (arrive v m0)) (r4auto v (arrive v m0)).stk := by
  obtain ⟨hg, ha, hab, hp⟩ := h
  have e1 : (arrive v m0).stk = m0.stk := TokensInterpreterHalts.arrive_stk v m0
  have e2 : (arrive v m0).abort = m0.abort ∧ (arrive v m0).ex = m0.ex ∧
      (arrive v m0).map = m0.map := by
    unfold arrive; split <;> (try split) <;> simp
  unfold r4auto
  split
  · refine ⟨by simp [Good, Ctx], ?_, ?_⟩
    · simp [Aux, topAb, csT, isEx, e2.1, hab]
    · obtain ⟨hm, hb, hl1, hl2, hdv, -⟩ := hp
      simp only [DB, e2.2.1, e2.2.2]
      exact ⟨hm, hb, hl1, hl2, hdv, by simp [frOK]⟩
  · rw [e1]
    refine ⟨hg, ?_, ?_⟩
    · simp only [Aux, e2.1, e2.2.1]
      exact ha
    · simp only [DB, e2.2.1, e2.2.2]
      exact hp

open TokensInterpreterHalts in
/-- **The guarded rule keeps the invariant**, at a step whose interpreter stops (hub #3181). -/
theorem rule_inv (w : GraphInst) (s : ℕ) (v : LocalView w.D) (hv : v.degree ≤ w.D)
    (hs : ∀ m : Mem, Encodable.decode (α := Mem) s = some m → Inv w.D m)
    (hstop : ∀ m0 : Mem, Encodable.decode (α := Mem) s = some m0 →
      ExecStops w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0))) :
    ∀ m : Mem, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m →
      Inv w.D m := by
  change ∀ m : Mem, Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m →
    Inv w.D m
  unfold genRule TokensProtocolImplementation.guard
  split
  · show ∀ m : Mem, Encodable.decode (α := Mem) (coreRule w.n (delta w) s (forget v)).state =
      some m → Inv w.D m
    unfold coreRule
    split
    · exact hs
    · rename_i m0 h0
      obtain ⟨hg0, ha0, hp0⟩ := start_inv w.D (forget v) m0 (hs m0 h0)
      have hx := exec_aux w.n (delta w) (forget v) 256 _ hg0 ha0 (hstop m0 h0)
      have hgd := good_exec w.n (delta w) (forget v) 256 _ hg0
      have hpp := exec_db w.n (delta w) w.D (forget v) (TokensLivelockIniRank.two_le_D w) hv
        (entryN_forget_lt (by have := TokensLivelockIniRank.two_le_D w; omega) v) 256 _ hp0
      have key : Inv w.D (resMem (exec w.n (delta w) (forget v) 256
          (r4auto (forget v) (arrive (forget v) m0)))) := ⟨hgd, hx.1, hx.2, hpp⟩
      split
      · rename_i o a wf m' he
        rw [he] at key
        split
        · intro m hm
          simp only [Encodable.encodek, Option.some.injEq] at hm
          subst hm; exact key
        · split
          · intro m hm
            simp only [Encodable.encodek, Option.some.injEq] at hm
            subst hm; exact key
          · intro m hm
            simp only [Encodable.encodek, Option.some.injEq] at hm
            subst hm; exact key
      · rename_i g m' he
        rw [he] at key
        intro m hm
        simp only [Encodable.encodek, Option.some.injEq] at hm
        subst hm; exact key
      · rename_i m' he
        rw [he] at key
        intro m hm
        simp only [Encodable.encodek, Option.some.injEq] at hm
        subst hm; exact key
  · exact hs

open TokensInterpreterHalts in
/-- **On every reachable configuration** every decoded memory satisfies the invariant: the stack
grammar `Good` (hub #3181), `Aux`, `abort` cleared (the interpreter stops, `dobrev_exec_stops`)
and every port of a coming cautious step below `w.D` (`DB`). -/
theorem reachable_inv (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (hc : Reachable b (dobrevProtocol w) c) :
    ∀ i (m : Mem), Encodable.decode (α := Mem) (c.agents.state i) = some m → Inv w.D m := by
  induction hc with
  | initial =>
    intro i m hm
    have h0 : Encodable.decode (α := Mem) (Encodable.encode mem0) = some m := hm
    rw [Encodable.encodek] at h0
    cases h0
    refine ⟨by simp [mem0, Good, Ctx], ?_, rfl, ?_⟩
    · simp [mem0, Aux, topAb, csT, isEx]
    · refine ⟨fun nd hnd => by simp [mem0] at hnd, fun t ht => by simp [mem0] at ht, ?_, ?_, ?_, ?_⟩
      all_goals simp [mem0, frOK]
      all_goals (have := TokensLivelockIniRank.two_le_D w; omega)
  | @next c _ i _ hr hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
        exact rule_inv w _ _ (localView_degree_le c j) (ih j)
          ((dobrev_exec_stops w b hb hr).1 j en)
      · rw [Function.update_of_ne hj]; exact ih j
    | arrival _ p tail transit fifo safe r hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
        exact rule_inv w _ _ (localView_degree_le _ j)
          (by rw [delivered_state]; exact ih j)
          ((dobrev_exec_stops w b hb hr).2 j p tail transit fifo safe)
      · rw [Function.update_of_ne hj, delivered_state]; exact ih j
    | death i p tail transit fifo black =>
      intro j
      show ∀ m : Mem, Encodable.decode (α := Mem) ((delivered c b i p).agents.state j) = some m →
        Inv w.D m
      rw [delivered_state]; exact ih j

/-- If `mainLoop` does not occur in a stack except possibly as its last frame, every occurrence
of `mainLoop` is the bottom frame. -/
theorem ml_of_dropLast {s : List Fr} (h : Fr.mainLoop ∉ s.dropLast) :
    ∀ A B, s = A ++ Fr.mainLoop :: B → B = [] := by
  intro A B hs
  subst hs
  cases B with
  | nil => rfl
  | cons b B =>
    exfalso; apply h
    rw [List.dropLast_append_cons, List.dropLast_cons_cons]
    simp

open TokensInterpreterHalts in
/-- On a stack with the grammar `Good`, `mainLoop` occurs only as the bottom frame. -/
theorem good_ml (s : List Fr) (hg : Good s) : Fr.mainLoop ∉ s.dropLast := by
  obtain ⟨f, r, rfl⟩ : ∃ f r, s = f :: r := by
    cases s with
    | nil => exact hg.elim
    | cons f r => exact ⟨f, r, rfl⟩
  cases f <;> simp only [Good, Ctx, HomeCtx, RouteCtx, IsW, IsX, IsT, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;> simp

open TokensInterpreterHalts in
/-- On a stack with the grammar `Good`, a Wake-Up/Grab-Token frame never shares the stack with a
main-scan frame `scan _ _ false`. -/
theorem good_wg (s : List Fr) (hg : Good s) :
    s.any isWG = true → ∀ x h, Fr.scan x h false ∉ s := by
  obtain ⟨f, r, rfl⟩ : ∃ f r, s = f :: r := by
    cases s with
    | nil => exact hg.elim
    | cons f r => exact ⟨f, r, rfl⟩
  cases f <;> simp only [Good, Ctx, HomeCtx, RouteCtx, IsW, IsX, IsT, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;> simp [isWG]

open TokensInterpreterHalts in
/-- From `Good` and `Aux`, an Explore stack (an Explore frame, `exAfter` or `exCand` on it) with
no Wake-Up/Grab-Token frame has one of the forms of `EGram`; `Aux` supplies the index bound of
`bChk` and rules out Initialize cautious steps (`ini = true`) on an Explore stack. -/
theorem egram_of (m : Mem) (hg : Good m.stk) (ha : Aux m m.stk) :
    (m.stk.any isEx = true ∨ Fr.exAfter ∈ m.stk ∨ Fr.exCand ∈ m.stk) →
      m.stk.any isWG = false → EGram m := by
  obtain ⟨_, hbc, hcs⟩ := ha
  intro h1 h2
  obtain ⟨f, r, hfr⟩ : ∃ f r, m.stk = f :: r := by
    cases h : m.stk with
    | nil => rw [h] at hg; exact hg.elim
    | cons f r => exact ⟨f, r, rfl⟩
  unfold EGram
  rw [hfr] at hg hbc hcs h1 h2 ⊢
  cases f <;> simp only [Good, Ctx, HomeCtx, RouteCtx, IsW, IsX, IsT, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;> (try casesm* Bool) <;>
    (try simp [isEx, isWG, csT] at h1 h2 hcs) <;>
    first
      | exact ⟨[], Or.inl ⟨trivial, _, _, rfl⟩⟩
      | exact ⟨[.cs0 _ false], Or.inl ⟨trivial, _, _, rfl⟩⟩
      | exact ⟨[.cs1 _ false], Or.inl ⟨trivial, _, _, rfl⟩⟩
      | exact ⟨[.cs2 _ false], Or.inl ⟨trivial, _, _, rfl⟩⟩
      | exact ⟨[.home, .route _, .cs3 _], Or.inl ⟨trivial, _, _, rfl⟩⟩
      | exact ⟨[.route _, .cs3 _], Or.inl ⟨trivial, _, _, rfl⟩⟩
      | exact ⟨[.cs3 _], Or.inl ⟨trivial, _, _, rfl⟩⟩
      | exact ⟨[], Or.inr (Or.inl ⟨trivial, _, rfl, hbc _ (by simp)⟩)⟩
      | exact ⟨[.cs0 _ false], Or.inr (Or.inl ⟨trivial, _, rfl, hbc _ (by simp)⟩)⟩
      | exact ⟨[.cs1 _ false], Or.inr (Or.inl ⟨trivial, _, rfl, hbc _ (by simp)⟩)⟩
      | exact ⟨[.cs2 _ false], Or.inr (Or.inl ⟨trivial, _, rfl, hbc _ (by simp)⟩)⟩
      | exact ⟨[.home, .route _, .cs3 _], Or.inr (Or.inl ⟨trivial, _, rfl, hbc _ (by simp)⟩)⟩
      | exact ⟨[.route _, .cs3 _], Or.inr (Or.inl ⟨trivial, _, rfl, hbc _ (by simp)⟩)⟩
      | exact ⟨[.cs3 _], Or.inr (Or.inl ⟨trivial, _, rfl, hbc _ (by simp)⟩)⟩
      | exact ⟨[], Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))⟩
      | exact ⟨[.home, .route _], Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))⟩
      | exact ⟨[.route _], Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))⟩
      | exact ⟨[], Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, _, _, rfl⟩)))⟩
      | exact ⟨[.cyc false _ _, .bWait _, .cyc true _ _],
          Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, _, _, rfl⟩)))⟩
      | exact ⟨[.bWait _, .cyc true _ _], Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, _, _, rfl⟩)))⟩
      | exact ⟨[.cyc true _ _], Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, _, _, rfl⟩)))⟩
      | exact ⟨[], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      | exact ⟨[], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
      | exact ⟨[], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.vStart], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.home, .vH], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.vH], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.vSr], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.vSrWait], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.route _, .vLoop], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.vLoop], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.home, .route _, .vOther, .home, .vH13],
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.route _, .vOther, .home, .vH13],
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.vOther, .home, .vH13], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.home, .vH13], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.vH13], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.vFwd _], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩
      | exact ⟨[.vBack _], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))))⟩

/-- **The Explore stack forms** on every reachable configuration (Alg. 1–7, R1, pp. 32–37). -/
theorem dobrev_explore_form (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (hc : Reachable b (dobrevProtocol w) c)
    (i : Fin (delta w + 1)) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m) : EShape w.D m := by
  obtain ⟨hg, ha, hab, hp⟩ := reachable_inv w b hb hc i m hm
  refine ⟨ml_of_dropLast (good_ml _ hg), good_wg _ hg, ?_, ?_, egram_of m hg ha⟩
  · intro l ini hl
    rcases hl with hl | hl
    · exact hp.2.2.2.2.2 _ hl
    · exact hp.2.2.2.2.2 _ hl
  · intro h
    rw [hab] at h
    exact absurd h (by simp)

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockExploreForm


