module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15

@[expose] public section

/-!
# Alg. 1, 3–4 (pp. 32–36): a stack invariant of one agent for the Verify put budget

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45.
Split of hub #3245. The invariant `VPInv` of an agent's memory: the "level" frames
(main loop, Initialize, the non-progress traversal `scan … false`, `exStart` and the Explore
anchors `exCand exBeta bGo bChk exAfter`) form one of the patterns of Alg. 1/3 (at most one
Explore, directly above the main loop); β is non-empty while a candidate test or Verify runs;
`vBack` frames only on top; an R4 stack (with `r4fin`) holds only R4, Grab-Token, Wake-Up and
walking frames; the port `(u, l1)` of the running Explore (and the port of a pending `exStart`)
is an untagged port of a map node; `exStart` lies directly below a cautious-step frame only;
map nodes have `deg` ports.

Hub #3294: all six statements PROVED (axioms propext, Classical.choice, Quot.sound). One
lemma per frame (`s_<frame>` for the invariant, `c_<frame>` for the top facts); the generic
push lemmas `pushI`/`pushS`/`pushT`, `popMap` (map changes only in `addNode`/`addQuasi` after
an Explore level frame, whose stack below holds only the main loop as level frame), `iniMap`
(Initialize from an empty map), `r4stk`, `mainStk` (R4 resets).

| Source | Lean name | Status |
|---|---|---|
| Alg. 1–7 frame structure (pp. 32–37), initial memory | `vpInv_mem0` | PROVED |
| one control frame preserves the invariant | `step1_inv` | PROVED |
| after a control step the top is not a fresh `exStart` nor `vBack 0` | `step1_ctl_top` | PROVED |
| arrival bookkeeping and the R4 trigger preserve it | `arrive_inv`, `r4auto_inv` | PROVED |
| the protocol's rule preserves it | `vpInv_rule` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyPutInv
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation
open scoped Classical

/-- Level frames: main loop, Initialize, the exploring traversal, `exStart`, Explore anchors. -/
def isLevel : Fr → Bool
  | .mainLoop => true
  | .ini0 => true
  | .ini1 _ => true
  | .scan _ _ prog => !prog
  | .exStart _ _ => true
  | .exCand => true
  | .exBeta => true
  | .bGo _ _ => true
  | .bChk _ => true
  | .exAfter => true
  | _ => false

/-- The anchor frames of a running Explore (Alg. 3). -/
def isAnchor : Fr → Bool
  | .exCand => true
  | .exBeta => true
  | .bGo _ _ => true
  | .bChk _ => true
  | .exAfter => true
  | _ => false

/-- Level frames that sit directly above the main loop. -/
def isMid : Fr → Bool
  | .scan _ _ prog => !prog
  | .exStart _ _ => true
  | f => isAnchor f

/-- The allowed sequences of level frames (top to bottom). -/
def LevelsOK : List Fr → Prop
  | [] => True
  | [.mainLoop] => True
  | [.ini0] => True
  | [.ini1 _] => True
  | [f, .mainLoop] => isMid f = true
  | _ => False

/-- Frames of a candidate test or of Verify (they need a non-empty β). -/
def isVF : Fr → Bool
  | .bGo _ _ => true
  | .bChk _ => true
  | .vStart => true
  | .vH => true
  | .vSr => true
  | .vSrWait => true
  | .vLoop => true
  | .vOther => true
  | .vH13 => true
  | .vFwd _ => true
  | .vBack _ => true
  | _ => false

/-- True exactly for a `vBack` frame, the Verify return frame. Every other frame is false. The `VPInv.vback` clause uses this to forbid `vBack` frames below the top of the stack. -/
def isVBack : Fr → Bool
  | .vBack _ => true
  | _ => false

/-- Frames that may appear in a stack holding `r4fin`. -/
def isR4 : Fr → Bool
  | .r4go _ => true
  | .r4take => true
  | .r4grab _ => true
  | .r4wake _ => true
  | .r4fin => true
  | .home => true
  | .route _ => true
  | .grab0 => true
  | .grab1 => true
  | .grab2 => true
  | .grab3 => true
  | .wk0 => true
  | .wk1 => true
  | _ => false

/-- True exactly for the cautious-step frames `cs0`, `cs1`, `cs2` and `cs3`. Every other frame is false. The `NBok` condition uses this to require a cautious-step frame directly above each `exStart` frame. -/
def isCs : Fr → Bool
  | .cs0 _ _ => true
  | .cs1 _ _ => true
  | .cs2 _ _ => true
  | .cs3 _ => true
  | _ => false

/-- True exactly for an `exStart` frame, which carries the map node `x` and port `p` of a pending Explore. Every other frame is false. The `VPInv.exStart` clause bounds this `x` and `p` and requires the port to be untagged, and `NBok` uses this test. -/
def isExStart : Fr → Bool
  | .exStart _ _ => true
  | _ => false

/-- Every `exStart` frame lies directly below a cautious-step frame (or on top). -/
def NBok : List Fr → Prop
  | a :: b :: rest => (isExStart b = true → isCs a = true) ∧ NBok (b :: rest)
  | _ => True

/-- The stack invariant of an agent's memory. -/
structure VPInv (m : Mem) : Prop where
  levels : LevelsOK (m.stk.filter isLevel)
  beta : (∃ f ∈ m.stk, isVF f = true) → m.ex.beta ≠ []
  vback : ∀ f ∈ m.stk.tail, isVBack f = false
  r4 : Fr.r4fin ∈ m.stk → ∀ f ∈ m.stk, isR4 f = true
  exStart : ∀ x p, Fr.exStart x p ∈ m.stk →
    x < m.map.length ∧ p < (nodeAt m.map x).deg ∧ portTag m.map x p = 0
  scan : ∀ x, Fr.scan x true false ∈ m.stk → x < m.map.length
  anchor : (∃ f ∈ m.stk, isAnchor f = true) →
    m.ex.u < m.map.length ∧ m.ex.l1 < (nodeAt m.map m.ex.u).deg ∧
      portTag m.map m.ex.u m.ex.l1 = 0
  nb : NBok m.stk
  shape : ∀ nd ∈ m.map, nd.ports.length = nd.deg

/-- The invariant for the memory produced by one frame. -/
def ResInv : Res → Prop
  | .act _ _ _ m => VPInv m
  | .ctl m => VPInv m
  | .fin _ m => VPInv m

/-! ## Helper lemmas -/

/-- A characterization of `LevelsOK` for a list `L` of level frames. It holds exactly when `L` is empty, a single `mainLoop`, a single `ini0`, a single `ini1 x`, or a pair `[f, mainLoop]` with `isMid f = true`. In particular, at most one non-main-loop level frame occurs, directly above the main loop. -/
theorem levels_char (L : List Fr) : LevelsOK L ↔ (L = [] ∨ L = [Fr.mainLoop] ∨ L = [Fr.ini0] ∨
    (∃ x, L = [Fr.ini1 x]) ∨ ∃ f, isMid f = true ∧ L = [f, Fr.mainLoop]) := by
  unfold LevelsOK
  split <;> simp_all

/-- Every frame that can sit directly above the main loop is a level frame. The hypothesis `isMid f = true` means `f` is a non-progressing `scan`, an `exStart`, or an anchor frame, and each of these is classified as a level frame by `isLevel`. -/
theorem isMid_level {f : Fr} (h : isMid f = true) : isLevel f = true := by
  cases f <;> simp_all [isMid, isAnchor, isLevel]

/-- Every Explore anchor frame is a level frame. The hypothesis `isAnchor f = true` means `f` is `exCand`, `exBeta`, a `bGo`, a `bChk` or `exAfter`, and each of these is classified as a level frame by `isLevel`. -/
theorem isAnchor_level {f : Fr} (h : isAnchor f = true) : isLevel f = true := by
  cases f <;> simp_all [isAnchor, isLevel]

/-- If the level frames of `fr :: s` form a legal sequence (`LevelsOK`) and the top frame `fr` is a mid frame (`isMid fr = true`), then the level frames of the stack below it are exactly `[mainLoop]`. The hypothesis `hfr` rules out the empty and singleton patterns, leaving only the pair pattern of `levels_char`. -/
theorem rest_levels {fr : Fr} {s : List Fr} (H : LevelsOK ((fr :: s).filter isLevel))
    (hfr : isMid fr = true) : s.filter isLevel = [Fr.mainLoop] := by
  rw [List.filter_cons_of_pos (isMid_level hfr), levels_char] at H
  rcases H with h | h | h | ⟨x, h⟩ | ⟨f, _, h⟩
  · simp at h
  · obtain ⟨rfl, -⟩ := List.cons.inj h; simp [isMid, isAnchor] at hfr
  · obtain ⟨rfl, -⟩ := List.cons.inj h; simp [isMid, isAnchor] at hfr
  · obtain ⟨rfl, -⟩ := List.cons.inj h; simp [isMid, isAnchor] at hfr
  · exact (List.cons.inj h).2

/-- Dropping the top frame preserves the `NBok` property. Given `NBok (a :: s)`, the conclusion `NBok s` is vacuous when `s` is empty and otherwise is the second component of the defining conjunction for a two-frame head, which concerns only frames from `s` onward. -/
theorem nb_tail {a : Fr} {s : List Fr} (h : NBok (a :: s)) : NBok s := by
  cases s with
  | nil => trivial
  | cons b t => exact h.2

/-- A prefix of a stack satisfying `NBok` also satisfies `NBok`. Every adjacent pair checked in `a` is also an adjacent pair in `a ++ b`, so the hypothesis on the concatenation implies the required condition, and the tail is handled inductively. -/
theorem nb_prefix : ∀ (a b : List Fr), NBok (a ++ b) → NBok a
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: y :: t, b, h => ⟨h.1, nb_prefix (y :: t) b h.2⟩

/-- Glue two `NBok` stacks at a shared frame `g`. If `a ++ [g]` satisfies `NBok` and `g :: r` satisfies `NBok`, then the joined stack `a ++ g :: r` satisfies `NBok`: pairs inside `a` and the boundary pair into `g` come from the first hypothesis, and pairs from `g` onward come from the second. -/
theorem nb_app : ∀ (a : List Fr) (g : Fr) (r : List Fr), NBok (a ++ [g]) → NBok (g :: r) →
    NBok (a ++ g :: r)
  | [], _, _, _, h2 => h2
  | [_], _, _, h1, h2 => ⟨h1.1, h2⟩
  | _ :: y :: t, g, r, h1, h2 => ⟨h1.1, nb_app (y :: t) g r h1.2 h2⟩

/-- Frame-only side conditions of a push. -/
def PK (fr : Fr) (fs : List Fr) : Prop :=
  (∀ R : List Fr, LevelsOK ([fr].filter isLevel ++ R) → LevelsOK (fs.filter isLevel ++ R)) ∧
  (∀ f ∈ fs.tail, isVBack f = false) ∧ (isR4 fr = true → ∀ f ∈ fs, isR4 f = true) ∧
  Fr.r4fin ∉ fs ∧ (∀ g, NBok [fr, g] → NBok (fs ++ [g]))

/-- Frame-only side conditions of a push that keeps the Explore registers. -/
def PS (fr : Fr) (fs : List Fr) : Prop :=
  PK fr fs ∧ (∀ f ∈ fs, isVF f = true → isVF fr = true) ∧
  (∀ f ∈ fs, isAnchor f = true → isAnchor fr = true) ∧
  (∀ f ∈ fs, isExStart f = false) ∧ (∀ x, Fr.scan x true false ∉ fs)

/-- The invariant `VPInv` depends only on the stack, the map and the Explore registers of a memory. If `m` satisfies `VPInv` (`h`) and `m'` has the same stack (`hs : m'.stk = m.stk`), the same map (`hmap : m'.map = m.map`) and the same Explore registers (`hex : m'.ex = m.ex`), then `m'` satisfies `VPInv` as well: each clause is transported unchanged along these equalities. -/
theorem vp_congr {m m' : Mem} (h : VPInv m) (hs : m'.stk = m.stk) (hmap : m'.map = m.map)
    (hex : m'.ex = m.ex) : VPInv m' := by
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hs, hmap, hex]) <;> assumption

/-- The general push: the new stack is `fs` on top of the stack below the frame. -/
theorem pushI {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk }) {m' : Mem}
    {fs : List Fr} (hs : m'.stk = fs ++ m.stk) (hmap : m'.map = m.map) (hpk : PK fr fs)
    (hvf : (∃ f ∈ m'.stk, isVF f = true) → m'.ex.beta ≠ [])
    (hA : (∃ f ∈ m'.stk, isAnchor f = true) → m'.ex.u < m.map.length ∧
      m'.ex.l1 < (nodeAt m.map m'.ex.u).deg ∧ portTag m.map m'.ex.u m'.ex.l1 = 0)
    (hex : ∀ x p, Fr.exStart x p ∈ fs →
      x < m.map.length ∧ p < (nodeAt m.map x).deg ∧ portTag m.map x p = 0)
    (hsc : ∀ x, Fr.scan x true false ∈ fs → x < m.map.length) : VPInv m' := by
  obtain ⟨hlev, hvb, hr4, hnr4, hnb⟩ := hpk
  refine ⟨?_, hvf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, List.filter_append]
    apply hlev
    have e : (fr :: m.stk).filter isLevel = [fr].filter isLevel ++ m.stk.filter isLevel := by
      rw [← List.filter_append]; rfl
    rw [← e]; exact H.levels
  · intro f hf
    rw [hs] at hf
    cases fs with
    | nil => exact H.vback f (List.mem_of_mem_tail hf)
    | cons a t =>
      rcases List.mem_append.1 hf with h | h
      · exact hvb f h
      · exact H.vback f h
  · intro h4 f hf
    rw [hs] at h4 hf
    rcases List.mem_append.1 h4 with h | h
    · exact absurd h hnr4
    · have hall := H.r4 (List.mem_cons_of_mem _ h)
      rcases List.mem_append.1 hf with h' | h'
      · exact hr4 (hall fr List.mem_cons_self) f h'
      · exact hall f (List.mem_cons_of_mem _ h')
  · intro x p h
    rw [hs] at h; rw [hmap]
    rcases List.mem_append.1 h with h | h
    · exact hex x p h
    · exact H.exStart x p (List.mem_cons_of_mem _ h)
  · intro x h
    rw [hs] at h; rw [hmap]
    rcases List.mem_append.1 h with h | h
    · exact hsc x h
    · exact H.scan x (List.mem_cons_of_mem _ h)
  · intro h; rw [hmap]; exact hA h
  · rw [hs]
    rcases hst : m.stk with _ | ⟨g, r⟩
    · rw [List.append_nil]
      exact nb_prefix fs [Fr.mainLoop] (hnb Fr.mainLoop ⟨fun h => by simp [isExStart] at h, trivial⟩)
    · have hN : NBok (fr :: g :: r) := by rw [← hst]; exact H.nb
      exact nb_app fs g r (hnb g ⟨hN.1, trivial⟩) hN.2
  · rw [hmap]; exact H.shape

/-- A push that keeps the map and the registers `beta`, `u`, `l1`. -/
theorem pushS {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk }) {m' : Mem}
    {fs : List Fr} (hs : m'.stk = fs ++ m.stk) (hmap : m'.map = m.map)
    (hb : m'.ex.beta = m.ex.beta) (hu : m'.ex.u = m.ex.u) (hl : m'.ex.l1 = m.ex.l1)
    (hps : PS fr fs) : VPInv m' := by
  obtain ⟨hpk, hvf, hanc, hes, hsc⟩ := hps
  refine pushI H hs hmap hpk ?_ ?_ ?_ ?_
  · rintro ⟨f, hf, hv⟩
    rw [hb]
    rw [hs] at hf
    rcases List.mem_append.1 hf with h | h
    · exact H.beta ⟨fr, List.mem_cons_self, hvf f h hv⟩
    · exact H.beta ⟨f, List.mem_cons_of_mem _ h, hv⟩
  · rintro ⟨f, hf, hv⟩
    rw [hu, hl]
    rw [hs] at hf
    rcases List.mem_append.1 hf with h | h
    · exact H.anchor ⟨fr, List.mem_cons_self, hanc f h hv⟩
    · exact H.anchor ⟨f, List.mem_cons_of_mem _ h, hv⟩
  · intro x p h; have := hes _ h; simp [isExStart] at this
  · intro x h; exact absurd h (hsc x)

/-- Popping an Explore level frame whose map changes (`addNode`, `addQuasi`). -/
theorem popMap {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk })
    (hfr : isMid fr = true) {m' : Mem} (hs : m'.stk = m.stk) (hex : m'.ex = m.ex)
    (hsh : ∀ nd ∈ m'.map, nd.ports.length = nd.deg) : VPInv m' := by
  have hL := rest_levels H.levels hfr
  have hno : ∀ g ∈ m.stk, isLevel g = true → g = Fr.mainLoop := fun g hg hl => by
    have : g ∈ m.stk.filter isLevel := List.mem_filter.2 ⟨hg, hl⟩
    rw [hL] at this; simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsh⟩
  · rw [hs, hL]; trivial
  · rw [hs, hex]; rintro ⟨f, hf, hv⟩; exact H.beta ⟨f, List.mem_cons_of_mem _ hf, hv⟩
  · rw [hs]; intro f hf; exact H.vback f (List.mem_of_mem_tail hf)
  · rw [hs]; intro h f hf; exact H.r4 (List.mem_cons_of_mem _ h) f (List.mem_cons_of_mem _ hf)
  · intro x p h; rw [hs] at h; exact absurd (hno _ h rfl) (by simp)
  · intro x h; rw [hs] at h; exact absurd (hno _ h rfl) (by simp)
  · rintro ⟨f, hf, ha⟩; rw [hs] at hf
    have := hno f hf (isAnchor_level ha); subst this; simp [isAnchor] at ha
  · rw [hs]; exact nb_tail H.nb

/-- Initialize builds the map at H from an empty map. -/
theorem iniMap {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk }) (h0 : m.map = [])
    (nd : NodeRec) (hnd : nd.ports.length = nd.deg) :
    VPInv { m with stk := fr :: m.stk, map := [nd] } := by
  refine ⟨H.levels, H.beta, H.vback, H.r4, ?_, ?_, ?_, H.nb, ?_⟩
  · intro x p h; have := (H.exStart x p h).1; simp [h0] at this
  · intro x h; have := H.scan x h; simp [h0] at this
  · intro h; have := (H.anchor h).1; simp [h0] at this
  · intro n hn; simp at hn; subst hn; exact hnd

/-- An R4 stack is invariant. The hypothesis `hsh` is the `VPInv.shape` clause for `m`, and
`hg` says the top frame `g` is an `r4go` or an `r4wake` frame (either value of `b`). The
conclusion is `VPInv` for the memory obtained from `m` by replacing its stack with
`[g, Fr.r4fin]`: neither frame is a level frame, so `LevelsOK` holds vacuously, every frame
is an R4 frame, and the other clauses hold vacuously. -/
theorem r4stk {m : Mem} (hsh : ∀ nd ∈ m.map, nd.ports.length = nd.deg) {g : Fr} (b : Bool)
    (hg : g = Fr.r4go b ∨ g = Fr.r4wake b) : VPInv { m with stk := [g, Fr.r4fin] } := by
  rcases hg with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsh⟩ <;>
    simp [LevelsOK, isLevel, isVF, isVBack, isR4, isAnchor, NBok, isExStart, List.filter_cons, List.filter_nil]

/-- The bare main loop is invariant. The hypotheses `hs` and `hsh` say the stack of `m` is
exactly `[Fr.mainLoop]` and every node of `m.map` has `ports.length = deg` (the
`VPInv.shape` clause). The conclusion is `VPInv m`: the level pattern is the single
`mainLoop`, and all other clauses hold vacuously. -/
theorem mainStk {m : Mem} (hs : m.stk = [Fr.mainLoop])
    (hsh : ∀ nd ∈ m.map, nd.ports.length = nd.deg) : VPInv m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsh⟩ <;>
    simp [hs, LevelsOK, isLevel, isVF, isVBack, isR4, isAnchor, NBok, isExStart, List.filter_cons, List.filter_nil]

/-- Looking up a node preserves the shape property. If every node of `mp` has
`ports.length = deg`, then so does `nodeAt mp x = mp.getD x default`, for any `x`: either
`x` is in range and the looked-up node is one of `mp`, or it falls back to `default`, whose
degree and port list are both empty. -/
theorem nodeAt_shape {mp : List NodeRec} (h : ∀ nd ∈ mp, nd.ports.length = nd.deg) (x : ℕ) :
    (nodeAt mp x).ports.length = (nodeAt mp x).deg := by
  unfold nodeAt
  rw [List.getD_eq_getElem?_getD]
  cases hx : mp[x]? with
  | none => rfl
  | some nd => exact h nd (List.mem_of_getElem? hx)

/-- Updating one port preserves the shape property. If every node of `mp` has
`ports.length = deg`, then every node of `setPort mp x p val` does too: `setPort` only
replaces the node at `x` by a copy whose `ports` list has the entry at `p` replaced, which
leaves its length unchanged, and leaves every other node untouched. -/
theorem setPort_shape {mp : List NodeRec} (h : ∀ nd ∈ mp, nd.ports.length = nd.deg)
    (x p : ℕ) (val : ℕ × ℕ × ℕ) : ∀ nd ∈ setPort mp x p val, nd.ports.length = nd.deg := by
  intro nd hnd
  rcases List.mem_or_eq_of_mem_set hnd with h1 | h1
  · exact h nd h1
  · subst h1
    simp only [List.length_set]; exact nodeAt_shape h x

/-- Adding a node preserves the shape property. If every node of `m.map` has
`ports.length = deg`, then so does every node of `(addNode m).map`: `addNode` tags the port
`e.l1` of the node at `e.u` with `setPort` (preserved by `setPort_shape`) and appends a new
node whose degree is `e.dv` and whose `ports` are built from `List.replicate e.dv`, hence of
length `e.dv`. -/
theorem addNode_shape {m : Mem} (h : ∀ nd ∈ m.map, nd.ports.length = nd.deg) :
    ∀ nd ∈ (addNode m).map, nd.ports.length = nd.deg := by
  intro nd hnd
  simp only [addNode, List.mem_append, List.mem_singleton] at hnd
  rcases hnd with h1 | h1
  · exact setPort_shape h _ _ _ nd h1
  · subst h1; simp

/-- Adding a quasi-node preserves the shape property. If every node of `m.map` has
`ports.length = deg`, then so does every node of `(addQuasi m).map`, since `addQuasi` only
applies `setPort` twice (tagging `e.l1` at `e.u` and `e.l2` at `e.w`), and `setPort_shape`
preserves the property at each step. -/
theorem addQuasi_shape {m : Mem} (h : ∀ nd ∈ m.map, nd.ports.length = nd.deg) :
    ∀ nd ∈ (addQuasi m).map, nd.ports.length = nd.deg :=
  setPort_shape (setPort_shape h _ _ _) _ _ _

/-- Resetting the map preserves the shape property, for any input map. `resetMap []` is
`[]`, so there is nothing to check; `resetMap (nd :: _)` is the singleton list of a fresh
node of degree `nd.deg` whose `ports` are `List.replicate nd.deg (0, 0, 0)`, hence of length
`nd.deg`. -/
theorem resetMap_shape (mp : List NodeRec) :
    ∀ nd ∈ resetMap mp, nd.ports.length = nd.deg := by
  cases mp with
  | nil => intro nd hnd; simp [resetMap] at hnd
  | cons a t => intro nd hnd; simp only [resetMap, List.mem_singleton] at hnd; subst hnd; simp

/-! ## The theorems -/

/-- The initial memory satisfies the invariant. `mem0` uses the defaults: an empty map, the
stack `[Fr.ini0]` and the default Explore context, so the level pattern is the single
`ini0` and the remaining `VPInv` clauses hold vacuously or by the defaults. -/
theorem vpInv_mem0 : VPInv mem0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mem0, LevelsOK, isLevel, isVF, isVBack, isR4, isAnchor, NBok, isExStart, List.filter_cons, List.filter_nil]

/-- One control step from `mainLoop` preserves the invariant. The hypothesis `H` is
`VPInv` for the memory obtained from `m` by pushing `Fr.mainLoop` on `m.stk`. The
conclusion is `ResInv (step1 N Δ v m Fr.mainLoop)`: whichever result `step1` returns for
the parameters `N`, `Δ` and view `v` (an action, a control step or a finish), the resulting
memory satisfies `VPInv`. -/
theorem s_mainLoop (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.mainLoop :: m.stk }) : ResInv (step1 N Δ v m Fr.mainLoop) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One control step from `home` preserves the invariant. The hypothesis `H` is
`VPInv` for the memory obtained from `m` by pushing `Fr.home` on `m.stk`. The conclusion
is `ResInv (step1 N Δ v m Fr.home)`: whichever result `step1` returns for the parameters
`N`, `Δ` and view `v` (an action, a control step or a finish), the resulting memory
satisfies `VPInv`. -/
theorem s_home (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.home :: m.stk }) : ResInv (step1 N Δ v m Fr.home) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One control step from `route ps` preserves the invariant. The hypothesis `H` is
`VPInv` for the memory obtained from `m` by pushing `Fr.route ps` on `m.stk`. The
conclusion is `ResInv (step1 N Δ v m (Fr.route ps))`: whichever result `step1` returns for
the parameters `N`, `Δ` and view `v` (an action, a control step or a finish), the resulting
memory satisfies `VPInv`. -/
theorem s_route (N Δ : ℕ) (v : NView) (m : Mem) (ps : List ℕ)
    (H : VPInv { m with stk := (Fr.route ps) :: m.stk }) : ResInv (step1 N Δ v m (Fr.route ps)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One control step from `ini1 x` preserves the invariant. The hypothesis `H` is
`VPInv` for the memory obtained from `m` by pushing `Fr.ini1 x` on `m.stk`. The conclusion
is `ResInv (step1 N Δ v m (Fr.ini1 x))`: whichever result `step1` returns for the
parameters `N`, `Δ` and view `v` (an action, a control step or a finish), the resulting
memory satisfies `VPInv`. -/
theorem s_ini1 (N Δ : ℕ) (v : NView) (m : Mem) (x : ℕ)
    (H : VPInv { m with stk := (Fr.ini1 x) :: m.stk }) : ResInv (step1 N Δ v m (Fr.ini1 x)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the cautious-step frame `Fr.cs0 l ini` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.cs0 l ini` pushed on top of `m.stk`; `l` and `ini` are the frame parameters, with `ini` marking an initialising cautious step. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_cs0 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool)
    (H : VPInv { m with stk := (Fr.cs0 l ini) :: m.stk }) : ResInv (step1 N Δ v m (Fr.cs0 l ini)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the cautious-step frame `Fr.cs1 l ini` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.cs1 l ini` pushed on top of `m.stk`; `l` and `ini` are the frame parameters, with `ini` marking an initialising cautious step. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_cs1 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool)
    (H : VPInv { m with stk := (Fr.cs1 l ini) :: m.stk }) : ResInv (step1 N Δ v m (Fr.cs1 l ini)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the cautious-step frame `Fr.cs2 l ini` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.cs2 l ini` pushed on top of `m.stk`; `l` and `ini` are the frame parameters, with `ini` marking an initialising cautious step. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_cs2 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool)
    (H : VPInv { m with stk := (Fr.cs2 l ini) :: m.stk }) : ResInv (step1 N Δ v m (Fr.cs2 l ini)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the cautious-step frame `Fr.cs3 l` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.cs3 l` pushed on top of `m.stk`, where `l` is the frame parameter. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_cs3 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ)
    (H : VPInv { m with stk := (Fr.cs3 l) :: m.stk }) : ResInv (step1 N Δ v m (Fr.cs3 l)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Explore anchor frame `Fr.exCand` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.exCand` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_exCand (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.exCand :: m.stk }) : ResInv (step1 N Δ v m Fr.exCand) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Explore anchor frame `Fr.bGo j lp` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.bGo j lp` pushed on top of `m.stk`; `j` and `lp` are the frame parameters. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_bGo (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ) (lp : ℕ)
    (H : VPInv { m with stk := (Fr.bGo j lp) :: m.stk }) : ResInv (step1 N Δ v m (Fr.bGo j lp)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Explore anchor frame `Fr.bChk j` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.bChk j` pushed on top of `m.stk`, where `j` is the frame parameter. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_bChk (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ)
    (H : VPInv { m with stk := (Fr.bChk j) :: m.stk }) : ResInv (step1 N Δ v m (Fr.bChk j)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the frame `Fr.cyc fwd j left` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.cyc fwd j left` pushed on top of `m.stk`; `fwd` selects the direction, and `j` and `left` are the frame parameters. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_cyc (N Δ : ℕ) (v : NView) (m : Mem) (fwd : Bool) (j : ℕ) (left : ℕ)
    (H : VPInv { m with stk := (Fr.cyc fwd j left) :: m.stk }) : ResInv (step1 N Δ v m (Fr.cyc fwd j left)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the frame `Fr.bWait o` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.bWait o` pushed on top of `m.stk`, where `o` is the frame parameter. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_bWait (N Δ : ℕ) (v : NView) (m : Mem) (o : ℕ)
    (H : VPInv { m with stk := (Fr.bWait o) :: m.stk }) : ResInv (step1 N Δ v m (Fr.bWait o)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the frame `Fr.bBack` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.bBack` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_bBack (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.bBack :: m.stk }) : ResInv (step1 N Δ v m Fr.bBack) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Explore anchor frame `Fr.exAfter` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.exAfter` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_exAfter (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.exAfter :: m.stk }) : ResInv (step1 N Δ v m Fr.exAfter) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Verify frame `Fr.vStart` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.vStart` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_vStart (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vStart :: m.stk }) : ResInv (step1 N Δ v m Fr.vStart) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Verify frame `Fr.vH` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.vH` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_vH (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vH :: m.stk }) : ResInv (step1 N Δ v m Fr.vH) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Verify frame `Fr.vSr` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.vSr` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_vSr (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vSr :: m.stk }) : ResInv (step1 N Δ v m Fr.vSr) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Verify frame `Fr.vSrWait` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.vSrWait` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_vSrWait (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vSrWait :: m.stk }) : ResInv (step1 N Δ v m Fr.vSrWait) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Verify frame `Fr.vLoop` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.vLoop` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_vLoop (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vLoop :: m.stk }) : ResInv (step1 N Δ v m Fr.vLoop) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Verify frame `Fr.vOther` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.vOther` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_vOther (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vOther :: m.stk }) : ResInv (step1 N Δ v m Fr.vOther) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Verify frame `Fr.vH13` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.vH13` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_vH13 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vH13 :: m.stk }) : ResInv (step1 N Δ v m Fr.vH13) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Verify frame `Fr.vFwd j` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.vFwd j` pushed on top of `m.stk`, where `j` is the frame parameter. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_vFwd (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ)
    (H : VPInv { m with stk := (Fr.vFwd j) :: m.stk }) : ResInv (step1 N Δ v m (Fr.vFwd j)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Verify frame `Fr.vBack j` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.vBack j` pushed on top of `m.stk`, where `j` is the frame parameter. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_vBack (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ)
    (H : VPInv { m with stk := (Fr.vBack j) :: m.stk }) : ResInv (step1 N Δ v m (Fr.vBack j)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Grab-Token frame `Fr.grab0` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.grab0` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_grab0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.grab0 :: m.stk }) : ResInv (step1 N Δ v m Fr.grab0) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Grab-Token frame `Fr.grab1` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.grab1` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_grab1 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.grab1 :: m.stk }) : ResInv (step1 N Δ v m Fr.grab1) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Grab-Token frame `Fr.grab2` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.grab2` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_grab2 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.grab2 :: m.stk }) : ResInv (step1 N Δ v m Fr.grab2) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Grab-Token frame `Fr.grab3` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.grab3` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_grab3 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.grab3 :: m.stk }) : ResInv (step1 N Δ v m Fr.grab3) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Suspend frame `Fr.sus0` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.sus0` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_sus0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus0 :: m.stk }) : ResInv (step1 N Δ v m Fr.sus0) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Suspend frame `Fr.sus1` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.sus1` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_sus1 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus1 :: m.stk }) : ResInv (step1 N Δ v m Fr.sus1) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Suspend frame `Fr.sus2` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.sus2` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_sus2 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus2 :: m.stk }) : ResInv (step1 N Δ v m Fr.sus2) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Suspend frame `Fr.sus3` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.sus3` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_sus3 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus3 :: m.stk }) : ResInv (step1 N Δ v m Fr.sus3) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Suspend frame `Fr.sus4` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.sus4` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_sus4 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus4 :: m.stk }) : ResInv (step1 N Δ v m Fr.sus4) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Suspend frame `Fr.sus5` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.sus5` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_sus5 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus5 :: m.stk }) : ResInv (step1 N Δ v m Fr.sus5) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Wake-Up frame `Fr.wk0` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.wk0` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_wk0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.wk0 :: m.stk }) : ResInv (step1 N Δ v m Fr.wk0) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the Wake-Up frame `Fr.wk1` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.wk1` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_wk1 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.wk1 :: m.stk }) : ResInv (step1 N Δ v m Fr.wk1) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the R4 frame `Fr.r4go wake` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.r4go wake` pushed on top of `m.stk`, where `wake` is the R4 frame's flag. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_r4go (N Δ : ℕ) (v : NView) (m : Mem) (wake : Bool)
    (H : VPInv { m with stk := (Fr.r4go wake) :: m.stk }) : ResInv (step1 N Δ v m (Fr.r4go wake)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `step1` from the R4 frame `Fr.r4take` preserves the invariant. The hypothesis `H` gives `VPInv` for the memory `m` with `Fr.r4take` pushed on top of `m.stk`. The conclusion is `ResInv` of the resulting `Res`, i.e. `VPInv` of the memory in every action, control and finish case. -/
theorem s_r4take (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.r4take :: m.stk }) : ResInv (step1 N Δ v m Fr.r4take) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `r4grab wake` step preserves the invariant. `H` says `m`, with the frame `Fr.r4grab wake` pushed on top of `m.stk`, satisfies `VPInv`; the conclusion is `ResInv (step1 N Δ v m (Fr.r4grab wake))`, i.e. the memory produced by the step — whether an action, a control step or a finishing step — again satisfies `VPInv`. -/
theorem s_r4grab (N Δ : ℕ) (v : NView) (m : Mem) (wake : Bool)
    (H : VPInv { m with stk := (Fr.r4grab wake) :: m.stk }) : ResInv (step1 N Δ v m (Fr.r4grab wake)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `r4wake wake` step preserves the invariant. `H` says `m`, with the frame `Fr.r4wake wake` pushed on top of `m.stk`, satisfies `VPInv`; the conclusion is `ResInv (step1 N Δ v m (Fr.r4wake wake))`, i.e. the memory produced by the step — whether an action, a control step or a finishing step — again satisfies `VPInv`. -/
theorem s_r4wake (N Δ : ℕ) (v : NView) (m : Mem) (wake : Bool)
    (H : VPInv { m with stk := (Fr.r4wake wake) :: m.stk }) : ResInv (step1 N Δ v m (Fr.r4wake wake)) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)

/-- One `r4fin` step preserves the invariant. `H` says `m`, with the frame `Fr.r4fin` pushed on top of `m.stk`, satisfies `VPInv`; the conclusion is `ResInv (step1 N Δ v m Fr.r4fin)`, i.e. the memory produced by the step — whether an action, a control step or a finishing step — again satisfies `VPInv`. -/
theorem s_r4fin (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.r4fin :: m.stk }) : ResInv (step1 N Δ v m Fr.r4fin) := by
  simp only [step1]
  (repeat' split) <;> (try simp only [ResInv]) <;> first
    | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    | exact popMap H rfl rfl rfl (addNode_shape H.shape)
    | exact popMap H rfl rfl rfl (addQuasi_shape H.shape)
    | exact r4stk H.shape _ (Or.inl rfl)
    | exact r4stk H.shape _ (Or.inr rfl)
    | exact mainStk rfl (resetMap_shape _)


/-- A push with explicit `exStart`/`scan` side conditions. -/
def PT (fr : Fr) (fs : List Fr) : Prop :=
  PK fr fs ∧ (∀ f ∈ fs, isVF f = true → isVF fr = true) ∧
  (∀ f ∈ fs, isAnchor f = true → isAnchor fr = true)

/-- A push preserving the invariant when the Explore registers are unchanged. `H` gives `VPInv` for `fr` on top of `m.stk`; `hs` places the new stack `fs` on top of `m.stk` and `hmap` keeps the map. The hypotheses `hb`, `hu` and `hl` keep `m'.ex.beta`, `m'.ex.u` and `m'.ex.l1` equal to those of `m`; `hpt` is the `PT fr fs` frame-only condition (`PK fr fs`, plus every `isVF` or `isAnchor` frame in `fs` being reflected by `fr`); `hex` bounds each `Fr.exStart x p` in `fs` against `m.map`, and `hsc` bounds each `Fr.scan x true false` in `fs`. The conclusion is `VPInv m'`. -/
theorem pushT {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk }) {m' : Mem}
    {fs : List Fr} (hs : m'.stk = fs ++ m.stk) (hmap : m'.map = m.map)
    (hb : m'.ex.beta = m.ex.beta) (hu : m'.ex.u = m.ex.u) (hl : m'.ex.l1 = m.ex.l1)
    (hpt : PT fr fs)
    (hex : ∀ x p, Fr.exStart x p ∈ fs →
      x < m.map.length ∧ p < (nodeAt m.map x).deg ∧ portTag m.map x p = 0)
    (hsc : ∀ x, Fr.scan x true false ∈ fs → x < m.map.length) : VPInv m' := by
  obtain ⟨hpk, hvf, hanc⟩ := hpt
  refine pushI H hs hmap hpk ?_ ?_ hex hsc
  · rintro ⟨f, hf, hv⟩
    rw [hb]
    rw [hs] at hf
    rcases List.mem_append.1 hf with h | h
    · exact H.beta ⟨fr, List.mem_cons_self, hvf f h hv⟩
    · exact H.beta ⟨f, List.mem_cons_of_mem _ h, hv⟩
  · rintro ⟨f, hf, hv⟩
    rw [hu, hl]
    rw [hs] at hf
    rcases List.mem_append.1 hf with h | h
    · exact H.anchor ⟨fr, List.mem_cons_self, hanc f h hv⟩
    · exact H.anchor ⟨f, List.mem_cons_of_mem _ h, hv⟩

/-- One `scan x here prog` step preserves the invariant. `H` says `m`, with the frame `Fr.scan x here prog` pushed on top of `m.stk`, satisfies `VPInv`; the conclusion is `ResInv (step1 N Δ v m (Fr.scan x here prog))`, i.e. the memory produced by the step — whether an action, a control step or a finishing step — again satisfies `VPInv`. -/
theorem s_scan (N Δ : ℕ) (v : NView) (m : Mem) (x : ℕ) (here prog : Bool)
    (H : VPInv { m with stk := (Fr.scan x here prog) :: m.stk }) :
    ResInv (step1 N Δ v m (Fr.scan x here prog)) := by
  cases here
  · simp only [step1, Bool.not_false, ↓reduceIte]
    split
    · cases prog <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (try split) <;>
        simp only [ResInv] <;> first
        | exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
        | exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    · rename_i hx
      simp only [ResInv]
      cases prog
      · exact pushT H rfl rfl rfl rfl rfl (by simp [PT, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil]) (by simp)
          (fun y hy => by simp at hy; omega)
      · exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
  · simp only [step1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i p hp
      have hp1 : p < (nodeAt m.map x).deg := List.mem_range.mp (List.mem_of_find?_eq_some hp)
      have hp2 := List.find?_some hp
      simp only [decide_eq_true_eq] at hp2
      cases prog
      · simp only [Bool.false_eq_true, ↓reduceIte, ResInv]
        exact pushT H rfl rfl rfl rfl rfl (by simp [PT, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
          (fun y q hy => by
            simp at hy
            obtain ⟨rfl, rfl⟩ := hy
            exact ⟨H.scan y List.mem_cons_self, hp1, hp2.1⟩) (by simp)
      · simp only [↓reduceIte, ResInv]
        exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
    · cases prog <;> simp only [ResInv] <;> exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])

/-- One `ini0` step preserves the invariant. `H` says `m`, with the frame `Fr.ini0` pushed on top of `m.stk`, satisfies `VPInv`; the conclusion is `ResInv (step1 N Δ v m Fr.ini0)`, i.e. the memory produced by the step — whether an action, a control step or a finishing step — again satisfies `VPInv`. -/
theorem s_ini0 (N Δ : ℕ) (v : NView) (m : Mem)
    (H : VPInv { m with stk := Fr.ini0 :: m.stk }) : ResInv (step1 N Δ v m Fr.ini0) := by
  simp only [step1]
  by_cases h0 : m.map.isEmpty = true
  · have hm0 : m.map = [] := List.isEmpty_iff.1 h0
    have H1 := iniMap H hm0 ⟨v.degree, List.replicate v.degree (0, 0, 0), (0, 0, 0)⟩ (by simp)
    simp only [h0, ↓reduceIte]
    split <;> simp only [ResInv] <;>
      exact pushS (m := { m with map := [⟨v.degree, List.replicate v.degree (0, 0, 0),
        (0, 0, 0)⟩] }) (fr := Fr.ini0) H1 rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
  · simp only [h0, ↓reduceIte, Bool.false_eq_true]
    split <;> simp only [ResInv] <;> exact pushS H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])

/-- One `exStart u l1` step preserves the invariant. `H` says `m`, with the frame `Fr.exStart u l1` pushed on top of `m.stk`, satisfies `VPInv`; the conclusion is `ResInv (step1 N Δ v m (Fr.exStart u l1))`, i.e. the memory produced by the step — whether an action, a control step or a finishing step — again satisfies `VPInv`. -/
theorem s_exStart (N Δ : ℕ) (v : NView) (m : Mem) (u l1 : ℕ)
    (H : VPInv { m with stk := (Fr.exStart u l1) :: m.stk }) :
    ResInv (step1 N Δ v m (Fr.exStart u l1)) := by
  simp only [step1]
  split
  · simp only [ResInv]; exact pushS (fs := []) H rfl rfl rfl rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil])
  · simp only [ResInv]
    refine pushI H rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil]) ?_ (fun _ => H.exStart u l1 List.mem_cons_self)
      (by simp) (by simp)
    rintro ⟨f, hf, hv⟩
    have hf' : f = Fr.exCand ∨ f ∈ m.stk := by simpa [push] using hf
    rcases hf' with rfl | hf'
    · simp [isVF] at hv
    · exact H.beta ⟨f, List.mem_cons_of_mem _ hf', hv⟩

/-- One `exBeta` step preserves the invariant. `H` says `m`, with the frame `Fr.exBeta` pushed on top of `m.stk`, satisfies `VPInv`; the conclusion is `ResInv (step1 N Δ v m Fr.exBeta)`, i.e. the memory produced by the step — whether an action, a control step or a finishing step — again satisfies `VPInv`. -/
theorem s_exBeta (N Δ : ℕ) (v : NView) (m : Mem)
    (H : VPInv { m with stk := Fr.exBeta :: m.stk }) : ResInv (step1 N Δ v m Fr.exBeta) := by
  simp only [step1, ResInv]
  exact pushI H rfl rfl (by simp [PS, PK, levels_char, isLevel, isMid, isAnchor, isVBack, isR4, NBok, isExStart, isCs, isVF, List.filter_cons, List.filter_nil]) (fun _ => by simp [push, mkBeta])
    (fun _ => H.anchor ⟨_, List.mem_cons_self, rfl⟩) (by simp) (by simp)

/-- One control-frame step preserves the invariant, for every frame `fr`. The hypothesis `h` says `m`, with `fr` pushed on top of `m.stk`, satisfies `VPInv`; the conclusion is `ResInv (step1 N Δ v m fr)`, i.e. the memory produced by the step — whether an action, a control step or a finishing step — again satisfies `VPInv`. This dispatches on `fr` to the one-frame lemmas `s_<frame>`. -/
theorem step1_inv (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (h : VPInv { m with stk := fr :: m.stk }) : ResInv (step1 N Δ v m fr) := by
  cases fr
  case mainLoop  => exact s_mainLoop N Δ v m  h
  case home  => exact s_home N Δ v m  h
  case route ps => exact s_route N Δ v m ps h
  case scan x here prog => exact s_scan N Δ v m x here prog h
  case ini0  => exact s_ini0 N Δ v m  h
  case ini1 x => exact s_ini1 N Δ v m x h
  case cs0 l ini => exact s_cs0 N Δ v m l ini h
  case cs1 l ini => exact s_cs1 N Δ v m l ini h
  case cs2 l ini => exact s_cs2 N Δ v m l ini h
  case cs3 l => exact s_cs3 N Δ v m l h
  case exStart u l1 => exact s_exStart N Δ v m u l1 h
  case exCand  => exact s_exCand N Δ v m  h
  case exBeta  => exact s_exBeta N Δ v m  h
  case bGo j lp => exact s_bGo N Δ v m j lp h
  case bChk j => exact s_bChk N Δ v m j h
  case cyc fwd j left => exact s_cyc N Δ v m fwd j left h
  case bWait o => exact s_bWait N Δ v m o h
  case bBack  => exact s_bBack N Δ v m  h
  case exAfter  => exact s_exAfter N Δ v m  h
  case vStart  => exact s_vStart N Δ v m  h
  case vH  => exact s_vH N Δ v m  h
  case vSr  => exact s_vSr N Δ v m  h
  case vSrWait  => exact s_vSrWait N Δ v m  h
  case vLoop  => exact s_vLoop N Δ v m  h
  case vOther  => exact s_vOther N Δ v m  h
  case vH13  => exact s_vH13 N Δ v m  h
  case vFwd j => exact s_vFwd N Δ v m j h
  case vBack j => exact s_vBack N Δ v m j h
  case grab0  => exact s_grab0 N Δ v m  h
  case grab1  => exact s_grab1 N Δ v m  h
  case grab2  => exact s_grab2 N Δ v m  h
  case grab3  => exact s_grab3 N Δ v m  h
  case sus0  => exact s_sus0 N Δ v m  h
  case sus1  => exact s_sus1 N Δ v m  h
  case sus2  => exact s_sus2 N Δ v m  h
  case sus3  => exact s_sus3 N Δ v m  h
  case sus4  => exact s_sus4 N Δ v m  h
  case sus5  => exact s_sus5 N Δ v m  h
  case wk0  => exact s_wk0 N Δ v m  h
  case wk1  => exact s_wk1 N Δ v m  h
  case r4go wake => exact s_r4go N Δ v m wake h
  case r4take  => exact s_r4take N Δ v m  h
  case r4grab wake => exact s_r4grab N Δ v m wake h
  case r4wake wake => exact s_r4wake N Δ v m wake h
  case r4fin  => exact s_r4fin N Δ v m  h

/-- The top-of-stack facts after a control step. -/
def CT (m' : Mem) : Prop :=
  (∀ x p rest, m'.stk = Fr.exStart x p :: rest → m'.abort = true) ∧
    ∀ rest, m'.stk ≠ Fr.vBack 0 :: rest

/-- Under `VPInv` for `fr` on top of `m.stk`, no `vBack 0` frame occurs below the top: for every tail `r`, `m.stk ≠ Fr.vBack 0 :: r`. This is the `vback` clause of `H`, which forbids `vBack` frames in the tail of the stack. -/
theorem noVB_of {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk }) :
    ∀ r, m.stk ≠ Fr.vBack 0 :: r := fun r hr => by
  have := H.vback (Fr.vBack 0) (by show Fr.vBack 0 ∈ m.stk; rw [hr]; exact List.mem_cons_self)
  simp [isVBack] at this

/-- If `fr` is not a cautious-step frame (`hcs : isCs fr = false`) and `H` gives `VPInv` for `fr` on top of `m.stk`, then no `exStart` frame sits directly below `fr`: for all `x p r`, `m.stk ≠ Fr.exStart x p :: r`. This follows from the `nb` clause of `H` (`NBok`), which requires every `exStart` frame to lie directly below a cautious-step frame. -/
theorem noEx_of {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk })
    (hcs : isCs fr = false) : ∀ x p r, m.stk ≠ Fr.exStart x p :: r := fun x p r hr => by
  have hN : NBok (fr :: Fr.exStart x p :: r) := by rw [← hr]; exact H.nb
  have := hN.1 rfl
  rw [hcs] at this; exact absurd this (by simp)

/-- The top-of-stack facts after a control step of `mainLoop`. `H` gives `VPInv` for `Fr.mainLoop` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_mainLoop (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.mainLoop :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.mainLoop = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.home`. `H` gives `VPInv` for `Fr.home` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_home (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.home :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.home = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.route ps`. `H` gives `VPInv` for `Fr.route ps` (with port list `ps`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_route (N Δ : ℕ) (v : NView) (m : Mem) (ps : List ℕ)
    (H : VPInv { m with stk := (Fr.route ps) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.route ps) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.scan x here prog`. `H` gives `VPInv` for `Fr.scan x here prog` (with `x`, `here` and `prog`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_scan (N Δ : ℕ) (v : NView) (m : Mem) (x : ℕ) (here : Bool) (prog : Bool)
    (H : VPInv { m with stk := (Fr.scan x here prog) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.scan x here prog) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.ini0`. `H` gives `VPInv` for `Fr.ini0` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_ini0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.ini0 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.ini0 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.ini1 x`. `H` gives `VPInv` for `Fr.ini1 x` (with `x`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_ini1 (N Δ : ℕ) (v : NView) (m : Mem) (x : ℕ)
    (H : VPInv { m with stk := (Fr.ini1 x) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.ini1 x) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.cs0 l ini`. `H` gives `VPInv` for `Fr.cs0 l ini` (with `l` and `ini`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_cs0 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool)
    (H : VPInv { m with stk := (Fr.cs0 l ini) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.cs0 l ini) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.cs1 l ini`. `H` gives `VPInv` for `Fr.cs1 l ini` (with `l` and `ini`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_cs1 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool)
    (H : VPInv { m with stk := (Fr.cs1 l ini) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.cs1 l ini) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.cs2 l ini`. `H` gives `VPInv` for `Fr.cs2 l ini` (with `l` and `ini`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_cs2 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool)
    (H : VPInv { m with stk := (Fr.cs2 l ini) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.cs2 l ini) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.cs3 l`. `H` gives `VPInv` for `Fr.cs3 l` (with `l`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_cs3 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ)
    (H : VPInv { m with stk := (Fr.cs3 l) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.cs3 l) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.exStart u l1`. `H` gives `VPInv` for `Fr.exStart u l1` (with `u` and `l1`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_exStart (N Δ : ℕ) (v : NView) (m : Mem) (u : ℕ) (l1 : ℕ)
    (H : VPInv { m with stk := (Fr.exStart u l1) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.exStart u l1) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.exCand`. `H` gives `VPInv` for `Fr.exCand` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_exCand (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.exCand :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.exCand = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.exBeta`. `H` gives `VPInv` for `Fr.exBeta` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_exBeta (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.exBeta :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.exBeta = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.bGo j lp`. `H` gives `VPInv` for `Fr.bGo j lp` (with `j` and `lp`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_bGo (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ) (lp : ℕ)
    (H : VPInv { m with stk := (Fr.bGo j lp) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.bGo j lp) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.bChk j`. `H` gives `VPInv` for `Fr.bChk j` (with `j`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_bChk (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ)
    (H : VPInv { m with stk := (Fr.bChk j) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.bChk j) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.cyc fwd j left`. `H` gives `VPInv` for `Fr.cyc fwd j left` (with `fwd`, `j` and `left`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_cyc (N Δ : ℕ) (v : NView) (m : Mem) (fwd : Bool) (j : ℕ) (left : ℕ)
    (H : VPInv { m with stk := (Fr.cyc fwd j left) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.cyc fwd j left) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.bWait o`. `H` gives `VPInv` for `Fr.bWait o` (with `o`) on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_bWait (N Δ : ℕ) (v : NView) (m : Mem) (o : ℕ)
    (H : VPInv { m with stk := (Fr.bWait o) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.bWait o) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.bBack`. `H` gives `VPInv` for `Fr.bBack` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_bBack (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.bBack :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.bBack = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.exAfter`. `H` gives `VPInv` for `Fr.exAfter` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_exAfter (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.exAfter :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.exAfter = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.vStart`. `H` gives `VPInv` for `Fr.vStart` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_vStart (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vStart :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.vStart = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.vH`. `H` gives `VPInv` for `Fr.vH` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_vH (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vH :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.vH = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.vSr`. `H` gives `VPInv` for `Fr.vSr` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_vSr (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vSr :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.vSr = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.vSrWait`. `H` gives `VPInv` for `Fr.vSrWait` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_vSrWait (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vSrWait :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.vSrWait = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.vLoop`. `H` gives `VPInv` for `Fr.vLoop` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_vLoop (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vLoop :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.vLoop = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.vOther`. `H` gives `VPInv` for `Fr.vOther` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_vOther (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vOther :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.vOther = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.vH13`. `H` gives `VPInv` for `Fr.vH13` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_vH13 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vH13 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.vH13 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.vFwd j` (with `j`). `H` gives `VPInv` for `Fr.vFwd j` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_vFwd (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ)
    (H : VPInv { m with stk := (Fr.vFwd j) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.vFwd j) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.vBack j` (with `j`). `H` gives `VPInv` for `Fr.vBack j` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_vBack (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ)
    (H : VPInv { m with stk := (Fr.vBack j) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.vBack j) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.grab0`. `H` gives `VPInv` for `Fr.grab0` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_grab0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.grab0 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.grab0 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.grab1`. `H` gives `VPInv` for `Fr.grab1` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_grab1 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.grab1 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.grab1 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.grab2`. `H` gives `VPInv` for `Fr.grab2` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_grab2 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.grab2 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.grab2 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.grab3`. `H` gives `VPInv` for `Fr.grab3` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_grab3 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.grab3 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.grab3 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.sus0`. `H` gives `VPInv` for `Fr.sus0` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_sus0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus0 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.sus0 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.sus1`. `H` gives `VPInv` for `Fr.sus1` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_sus1 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus1 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.sus1 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.sus2`. `H` gives `VPInv` for `Fr.sus2` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_sus2 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus2 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.sus2 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.sus3`. `H` gives `VPInv` for `Fr.sus3` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_sus3 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus3 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.sus3 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

/-- The top-of-stack facts after a control step of `Fr.sus4`. `H` gives `VPInv` for `Fr.sus4` on top of `m.stk`, and `hc` says the step is a control step producing `m'`; the conclusion is `CT m'`: if `m'.stk` is headed by an `exStart` frame then `m'.abort = true`, and `m'.stk` is never headed by `Fr.vBack 0`. -/
theorem c_sus4 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus4 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.sus4 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

theorem c_sus5 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.sus5 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.sus5 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

theorem c_wk0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.wk0 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.wk0 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

theorem c_wk1 (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.wk1 :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.wk1 = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

theorem c_r4go (N Δ : ℕ) (v : NView) (m : Mem) (wake : Bool)
    (H : VPInv { m with stk := (Fr.r4go wake) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.r4go wake) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

theorem c_r4take (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.r4take :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.r4take = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

theorem c_r4grab (N Δ : ℕ) (v : NView) (m : Mem) (wake : Bool)
    (H : VPInv { m with stk := (Fr.r4grab wake) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.r4grab wake) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

theorem c_r4wake (N Δ : ℕ) (v : NView) (m : Mem) (wake : Bool)
    (H : VPInv { m with stk := (Fr.r4wake wake) :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m (Fr.r4wake wake) = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

theorem c_r4fin (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.r4fin :: m.stk }) (m' : Mem)
    (hc : step1 N Δ v m Fr.r4fin = .ctl m') : CT m' := by
  simp only [step1] at hc
  (repeat' split at hc) <;> first
    | (cases hc; done)
    | (cases hc; exact ⟨fun _ _ _ _ => rfl, fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun x p r hh => absurd hh (noEx_of H rfl x p r), fun r hh => noVB_of H r hh⟩)
    | (cases hc; exact ⟨fun _ _ _ hh => by simp [push] at hh, fun _ hh => by
        simp [push] at hh <;> exact H.beta ⟨_, List.mem_cons_self, rfl⟩ hh.1⟩)

theorem step1_ctl_top (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (h : VPInv { m with stk := fr :: m.stk }) (m' : Mem) (hc : step1 N Δ v m fr = .ctl m') :
    (∀ x p rest, m'.stk = Fr.exStart x p :: rest → m'.abort = true) ∧
    ∀ rest, m'.stk ≠ Fr.vBack 0 :: rest := by
  show CT m'
  cases fr
  case mainLoop  => exact c_mainLoop N Δ v m  h m' hc
  case home  => exact c_home N Δ v m  h m' hc
  case route ps => exact c_route N Δ v m ps h m' hc
  case scan x here prog => exact c_scan N Δ v m x here prog h m' hc
  case ini0  => exact c_ini0 N Δ v m  h m' hc
  case ini1 x => exact c_ini1 N Δ v m x h m' hc
  case cs0 l ini => exact c_cs0 N Δ v m l ini h m' hc
  case cs1 l ini => exact c_cs1 N Δ v m l ini h m' hc
  case cs2 l ini => exact c_cs2 N Δ v m l ini h m' hc
  case cs3 l => exact c_cs3 N Δ v m l h m' hc
  case exStart u l1 => exact c_exStart N Δ v m u l1 h m' hc
  case exCand  => exact c_exCand N Δ v m  h m' hc
  case exBeta  => exact c_exBeta N Δ v m  h m' hc
  case bGo j lp => exact c_bGo N Δ v m j lp h m' hc
  case bChk j => exact c_bChk N Δ v m j h m' hc
  case cyc fwd j left => exact c_cyc N Δ v m fwd j left h m' hc
  case bWait o => exact c_bWait N Δ v m o h m' hc
  case bBack  => exact c_bBack N Δ v m  h m' hc
  case exAfter  => exact c_exAfter N Δ v m  h m' hc
  case vStart  => exact c_vStart N Δ v m  h m' hc
  case vH  => exact c_vH N Δ v m  h m' hc
  case vSr  => exact c_vSr N Δ v m  h m' hc
  case vSrWait  => exact c_vSrWait N Δ v m  h m' hc
  case vLoop  => exact c_vLoop N Δ v m  h m' hc
  case vOther  => exact c_vOther N Δ v m  h m' hc
  case vH13  => exact c_vH13 N Δ v m  h m' hc
  case vFwd j => exact c_vFwd N Δ v m j h m' hc
  case vBack j => exact c_vBack N Δ v m j h m' hc
  case grab0  => exact c_grab0 N Δ v m  h m' hc
  case grab1  => exact c_grab1 N Δ v m  h m' hc
  case grab2  => exact c_grab2 N Δ v m  h m' hc
  case grab3  => exact c_grab3 N Δ v m  h m' hc
  case sus0  => exact c_sus0 N Δ v m  h m' hc
  case sus1  => exact c_sus1 N Δ v m  h m' hc
  case sus2  => exact c_sus2 N Δ v m  h m' hc
  case sus3  => exact c_sus3 N Δ v m  h m' hc
  case sus4  => exact c_sus4 N Δ v m  h m' hc
  case sus5  => exact c_sus5 N Δ v m  h m' hc
  case wk0  => exact c_wk0 N Δ v m  h m' hc
  case wk1  => exact c_wk1 N Δ v m  h m' hc
  case r4go wake => exact c_r4go N Δ v m wake h m' hc
  case r4take  => exact c_r4take N Δ v m  h m' hc
  case r4grab wake => exact c_r4grab N Δ v m wake h m' hc
  case r4wake wake => exact c_r4wake N Δ v m wake h m' hc
  case r4fin  => exact c_r4fin N Δ v m  h m' hc

theorem exec_inv (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), VPInv m → ResInv (exec N Δ v f m)
  | 0, m, h => by
    simp only [exec]
    exact h
  | f + 1, m, h => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact h
    · have H : VPInv { ({ m with stk := rest } : Mem) with stk := fr :: rest } :=
        vp_congr h hs.symm rfl rfl
      have h1 := step1_inv N Δ v { m with stk := rest } fr H
      dsimp only
      rcases hr : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [hr] at h1; exact h1
      · rw [hr] at h1
        exact exec_inv N Δ v f m' h1
      · rw [hr] at h1; exact h1

theorem arrive_inv (u : NView) (m : Mem) (h : VPInv m) : VPInv (arrive u m) := by
  unfold arrive
  split
  · exact h
  · split
    · exact vp_congr h rfl rfl rfl
    · exact vp_congr h rfl rfl rfl

theorem r4auto_inv (u : NView) (m : Mem) (h : VPInv m) : VPInv (r4auto u m) := by
  unfold r4auto
  split
  · exact r4stk h.shape _ (Or.inl rfl)
  · exact h

theorem decode_encode_inv {x m' : Mem} (hx : VPInv x)
    (he : Encodable.decode (α := Mem) (Encodable.encode x) = some m') : VPInv m' := by
  rw [Encodable.encodek] at he
  cases he
  exact hx

theorem coreRule_inv (N Δ s : ℕ) (u : NView) (m : Mem)
    (hm : Encodable.decode (α := Mem) s = some m) (hI : VPInv m) (m' : Mem)
    (hm' : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m') : VPInv m' := by
  have hE := exec_inv N Δ u 256 _ (r4auto_inv u _ (arrive_inv u m hI))
  rw [coreRule_of_decode N Δ s u m hm] at hm'
  rcases h1 : exec N Δ u 256 (r4auto u (arrive u m)) with ⟨o, a, wf, m''⟩ | m'' | ⟨g, m''⟩
  · rw [h1] at hm' hE
    cases a with
    | wait => exact decode_encode_inv hE hm'
    | go p =>
      dsimp only at hm'
      split at hm'
      · dsimp only at hm'
        exact decode_encode_inv (x := { m'' with pending := some p }) (vp_congr hE rfl rfl rfl) hm'
      · dsimp only at hm'
        exact decode_encode_inv hE hm'
  · rw [h1] at hm' hE; exact decode_encode_inv hE hm'
  · rw [h1] at hm' hE; exact decode_encode_inv hE hm'

theorem vpInv_rule (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m m' : Mem)
    (hm : Encodable.decode (α := Mem) s = some m) (hI : VPInv m)
    (hm' : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m') :
    VPInv m' := by
  change Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m' at hm'
  unfold genRule TokensProtocolImplementation.guard at hm'
  split at hm'
  · exact coreRule_inv w.n (delta w) s (forget v) m hm hI m' hm'
  · simp only [holdReply] at hm'
    rw [hm] at hm'
    cases hm'
    exact hI
end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyPutInv
