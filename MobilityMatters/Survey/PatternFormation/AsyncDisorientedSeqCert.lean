module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedChoice

@[expose] public section

/-!
# Certificates for pattern-formation rules that move one robot at a time

Infrastructure for [Cicerone2019Asynchronous] Thm 1 (§1.2 p.4) and Thm 2 (§6 p.11-12) in
`model_async_disoriented`.  Moved without change from `AsyncDisorientedManySet.lean`,
`AsyncDisorientedManySeq.lean` and `AsyncDisorientedManyRule.lean`, so that three robots
(`AsyncDisorientedThreeRule.lean`) do not depend on the case of at least four robots.

`SetCert` is about target sets `T S x` that commute with every frame change, `SeqCert` about a rule
`D` read in the frame of each robot.  Both say: in a good configuration at most one robot must move;
on its way it keeps its target and the others stay; on arrival a measure has decreased.

| statement | Lean name | status |
| --- | --- | --- |
| frame-equivariant target sets; the two certificates | `IsFrameEquivariantSet`, `SetCert`, `SeqCert` | DEFINED |
| the rule that picks one target; its targets over all frames | `setTargetRule`; `tgt_setTargetRule_sub`, `tgt_setTargetRule_eq` | DEFINED; PROVED |
| a `SetCert` gives a `SeqCert` | `seq_of_set` | PROVED |
| a `SeqCert` gives a `ChoiceCert` | `choice_of_seq` (with `seq_inter`, `update_of_others`) | PROVED |
| a `ChoiceCert` depends on the rule only through its value at the pattern | `choiceCert_transfer`, `tgt_congr` | PROVED |

The only rule here is `setTargetRule`, which picks a point of a given target set.  Whether a certificate
exists for a pattern is the content of the files above.
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule

open MobilityMatters.Plane

/-- A target-set map **commutes with every frame change** (every similarity of the plane,
reflections included). -/
def IsFrameEquivariantSet (T : Multiset P → P → Set P) : Prop :=
  ∀ (Fr : Frame) (S : Multiset P) (x : P),
    T (S.map Fr.toLocal) (Fr.toLocal x) = Fr.toLocal '' T S x

/-- A **single-mover certificate for the target sets `T`**: `SeqCert` with `Tgt D F c i`
replaced by `T (strongSnapshot c) (c i)`. -/
structure SetCert (T : Multiset P → P → Set P) (F : Multiset P) (k : ℕ) where
  Good : Config k → Prop
  measure : Config k → ℕ
  start : ∀ c : Config k, Function.Injective c → IsLeaderConfig c → Good c
  stay : ∀ c, Good c → ∀ i, c i ∈ T (strongSnapshot c) (c i) →
    T (strongSnapshot c) (c i) = {c i}
  final : ∀ c, Good c → (∀ i, T (strongSnapshot c) (c i) = {c i}) →
    MobilityMatters.Specs.SimilarTo c F
  single : ∀ c, Good c → ∀ m, c m ∉ T (strongSnapshot c) (c m) → ∀ j, j ≠ m →
    T (strongSnapshot c) (c j) = {c j}
  keep : ∀ c, Good c → ∀ m, c m ∉ T (strongSnapshot c) (c m) →
    ∀ g ∈ T (strongSnapshot c) (c m), ∀ z ∈ segment ℝ (c m) g, z ≠ c m → z ≠ g →
      T (strongSnapshot (Function.update c m z)) z = {g} ∧
        ∀ j, j ≠ m → T (strongSnapshot (Function.update c m z)) (c j) = {c j}
  next : ∀ c, Good c → ∀ m, c m ∉ T (strongSnapshot c) (c m) →
    ∀ g ∈ T (strongSnapshot c) (c m),
      Good (Function.update c m g) ∧ measure (Function.update c m g) < measure c

/-- A **single-mover certificate** for the rule `D`, the pattern `F` and `k` robots: in a good
configuration at most one robot `m` moves; on its way to the target `g` it chose among its
targets, `m` keeps `g` as only target and the others keep staying; on arrival the configuration
is good again with a smaller measure. -/
structure SeqCert (D : GlobalRule) (F : Multiset P) (k : ℕ) where
  Good : Config k → Prop
  measure : Config k → ℕ
  start : ∀ c : Config k, Function.Injective c → IsLeaderConfig c → Good c
  stay : ∀ c, Good c → ∀ i, c i ∈ Tgt D F c i → Tgt D F c i = {c i}
  final : ∀ c, Good c → (∀ i, Tgt D F c i = {c i}) → MobilityMatters.Specs.SimilarTo c F
  single : ∀ c, Good c → ∀ m, c m ∉ Tgt D F c m → ∀ j, j ≠ m → Tgt D F c j = {c j}
  keep : ∀ c, Good c → ∀ m, c m ∉ Tgt D F c m → ∀ g ∈ Tgt D F c m, ∀ z ∈ segment ℝ (c m) g,
    z ≠ c m → z ≠ g →
      Tgt D F (Function.update c m z) m = {g} ∧
        ∀ j, j ≠ m → Tgt D F (Function.update c m z) j = {c j}
  next : ∀ c, Good c → ∀ m, c m ∉ Tgt D F c m → ∀ g ∈ Tgt D F c m,
    Good (Function.update c m g) ∧ measure (Function.update c m g) < measure c

open Classical in
/-- The rule that picks one target of `T` (or stays when `T S x` is empty). -/
noncomputable def setTargetRule (T : Multiset P → P → Set P) : GlobalRule := fun _ S x =>
  if h : (T S x).Nonempty then h.some else x

/-- The targets of `setTargetRule T` over all frames lie in `T`. -/
theorem tgt_setTargetRule_sub (T : Multiset P → P → Set P) (hT : IsFrameEquivariantSet T)
    (hne : ∀ S x, (T S x).Nonempty) (F : Multiset P) {k : ℕ} (c : Config k) (i : Fin k) :
    Tgt (setTargetRule T) F c i ⊆ T (strongSnapshot c) (c i) := by
  rintro y ⟨Fr, rfl⟩
  have hn := hne ((strongSnapshot c).map Fr.toLocal) (Fr.toLocal (c i))
  have hm : hn.some ∈ Fr.toLocal '' T (strongSnapshot c) (c i) :=
    (hT Fr (strongSnapshot c) (c i)).subset hn.some_mem
  obtain ⟨w, hw, hw'⟩ := hm
  unfold readAt setTargetRule
  rw [dite_eq_left_of_eq_true (eq_true hn), ← hw', Frame.toGlobal_toLocal]
  exact hw

/-- A singleton target set gives a singleton set of targets over all frames. -/
theorem tgt_setTargetRule_eq (T : Multiset P → P → Set P) (hT : IsFrameEquivariantSet T)
    (hne : ∀ S x, (T S x).Nonempty) (F : Multiset P) {k : ℕ} (c : Config k) (i : Fin k) (a : P)
    (h : T (strongSnapshot c) (c i) = {a}) : Tgt (setTargetRule T) F c i = {a} := by
  have hsub := tgt_setTargetRule_sub T hT hne F c i
  rw [h] at hsub
  have h0 := readAt_mem_tgt (setTargetRule T) F c i choiceFrame0
  have ha : readAt (setTargetRule T) F (strongSnapshot c) (c i) choiceFrame0 = a := hsub h0
  refine Set.eq_singleton_iff_unique_mem.2 ⟨ha ▸ h0, fun y hy => hsub hy⟩

/-- **The frame-free certificate gives a single-mover certificate** for `setTargetRule T`. -/
noncomputable def seq_of_set (T : Multiset P → P → Set P) (hT : IsFrameEquivariantSet T)
    (hne : ∀ S x, (T S x).Nonempty) (F : Multiset P) (k : ℕ) (C : SetCert T F k) :
    SeqCert (setTargetRule T) F k := by
  have hmv : ∀ c, C.Good c → ∀ m, c m ∉ Tgt (setTargetRule T) F c m →
      c m ∉ T (strongSnapshot c) (c m) := by
    intro c hc m hm h
    apply hm
    rw [tgt_setTargetRule_eq T hT hne F c m _ (C.stay c hc m h)]
    exact Set.mem_singleton _
  exact
  { Good := C.Good
    measure := C.measure
    start := C.start
    stay := fun c hc i hi =>
      tgt_setTargetRule_eq T hT hne F c i (c i)
        (C.stay c hc i (tgt_setTargetRule_sub T hT hne F c i hi))
    final := fun c hc h => C.final c hc fun i =>
      C.stay c hc i (tgt_setTargetRule_sub T hT hne F c i (by rw [h i]; exact Set.mem_singleton _))
    single := fun c hc m hm j hj =>
      tgt_setTargetRule_eq T hT hne F c j _ (C.single c hc m (hmv c hc m hm) j hj)
    keep := fun c hc m hm g hg z hz h1 h2 => by
      obtain ⟨ha, hb⟩ := C.keep c hc m (hmv c hc m hm) g
        (tgt_setTargetRule_sub T hT hne F c m hg) z hz h1 h2
      refine ⟨tgt_setTargetRule_eq T hT hne F _ m g (by rw [Function.update_self]; exact ha),
        fun j hj => tgt_setTargetRule_eq T hT hne F _ j (c j) ?_⟩
      rw [Function.update_of_ne hj]
      exact hb j hj
    next := fun c hc m hm g hg =>
      C.next c hc m (hmv c hc m hm) g (tgt_setTargetRule_sub T hT hne F c m hg) }

/-- Two rules that agree on the pattern `F` have the same targets. -/
theorem tgt_congr {D D' : GlobalRule} {F : Multiset P} (h : D F = D' F) {k : ℕ}
    (c : Config k) (i : Fin k) : Tgt D F c i = Tgt D' F c i := by
  unfold Tgt readAt
  rw [h]

/-- A choice certificate depends on the rule only through its value at the pattern. -/
noncomputable def choiceCert_transfer {D D' : GlobalRule} {F : Multiset P} {k : ℕ}
    (h : D F = D' F) (C : ChoiceCert D' F k) : ChoiceCert D F k :=
  have hT : ∀ (c : Config k) i, Tgt D F c i = Tgt D' F c i := fun c i => tgt_congr h c i
  have hI : ∀ c g c' : Config k, ChoiceIntermediate D F c g c' → ChoiceIntermediate D' F c g c' :=
    fun c g c' hci => by
      obtain ⟨h1, h2, h3⟩ := hci
      exact ⟨fun i => hT c i ▸ h1 i, h2, h3⟩
  { Good := C.Good, measure := C.measure, start := C.start
    stay := fun c hc i hi => by
      rw [hT] at hi ⊢; exact C.stay c hc i hi
    final := fun c hc hs => C.final c hc (fun i => by rw [← hT]; exact hs i)
    keepStill := fun c hc g c' hci i hi => by
      rw [hT, hT]; exact C.keepStill c hc g c' (hI _ _ _ hci) i hi
    keepMoved := fun c hc g c' hci i hi => by
      rw [hT]; exact C.keepMoved c hc g c' (hI _ _ _ hci) i hi
    next := fun c hc g hg hne => C.next c hc g (fun i => by rw [← hT]; exact hg i) hne }

/-- In a batch of a single-mover certificate, nothing has moved, or only the mover `m` has
left its position and has not reached its chosen target. -/
theorem seq_inter {D : GlobalRule} {F : Multiset P} {k : ℕ} (S : SeqCert D F k)
    {c g c' : Config k} (hc : S.Good c) (hci : ChoiceIntermediate D F c g c') :
    (∀ j, c' j = c j) ∨ ∃ m, c m ∉ Tgt D F c m ∧ c' m ≠ c m ∧ c' m ≠ g m ∧
      ∀ j, j ≠ m → c' j = c j ∧ g j = c j := by
  obtain ⟨hg, hs, ⟨i0, hi0⟩⟩ := hci
  by_cases hall : ∀ j, c j ∈ Tgt D F c j
  · left
    intro j
    have ht := S.stay c hc j (hall j)
    have hgj : g j = c j := by have := hg j; rw [ht] at this; exact this
    have := hs j
    rw [hgj, segment_same] at this
    exact this
  · obtain ⟨m, hm⟩ := not_forall.mp hall
    have hoth : ∀ j, j ≠ m → c' j = c j ∧ g j = c j := fun j hj => by
      have ht := S.single c hc m hm j hj
      have hgj : g j = c j := by have := hg j; rw [ht] at this; exact this
      refine ⟨?_, hgj⟩
      have := hs j
      rw [hgj, segment_same] at this
      exact this
    by_cases hcm : c' m = c m
    · left
      intro j
      by_cases hj : j = m
      · subst hj; exact hcm
      · exact (hoth j hj).1
    · right
      refine ⟨m, hm, hcm, ?_, hoth⟩
      intro hgm
      apply hi0
      by_cases hj : i0 = m
      · subst hj; exact hgm
      · rw [(hoth i0 hj).1, (hoth i0 hj).2]

/-- The configuration of a batch with only the mover `m` displaced. -/
theorem update_of_others {k : ℕ} {c c' : Config k} {m : Fin k}
    (h : ∀ j, j ≠ m → c' j = c j) : c' = Function.update c m (c' m) := by
  funext j
  by_cases hj : j = m
  · subst hj; simp
  · rw [Function.update_of_ne hj, h j hj]

/-- **A single-mover certificate is a choice certificate.** -/
noncomputable def choice_of_seq {D : GlobalRule} {F : Multiset P} {k : ℕ} (S : SeqCert D F k) :
    ChoiceCert D F k where
  Good := S.Good
  measure := S.measure
  start := S.start
  stay := S.stay
  final := S.final
  keepStill := by
    intro c hc g c' hci i hi
    have hg := hci.1
    have hs := hci.2.1
    rcases seq_inter S hc hci with hall | ⟨m, hm, hcm, hgm, hoth⟩
    · have : c' = c := funext hall
      subst this; rfl
    · have him : i ≠ m := fun h => hcm (h ▸ hi)
      have hc' := update_of_others (fun j hj => (hoth j hj).1)
      rw [hc', (S.keep c hc m hm (g m) (hg m) (c' m) (hs m) hcm hgm).2 i him,
        S.single c hc m hm i him]
  keepMoved := by
    intro c hc g c' hci i hi
    have hg := hci.1
    have hs := hci.2.1
    rcases seq_inter S hc hci with hall | ⟨m, hm, hcm, hgm, hoth⟩
    · exact absurd (hall i) hi
    · have him : i = m := by
        by_contra h; exact hi (hoth i h).1
      subst him
      have hc' := update_of_others (fun j hj => (hoth j hj).1)
      rw [hc']
      exact (S.keep c hc i hm (g i) (hg i) (c' i) (hs i) hcm hgm).1
  next := by
    intro c hc g hg hne
    by_cases hall : ∀ j, c j ∈ Tgt D F c j
    · exfalso
      obtain ⟨i, hi⟩ := hne
      apply hi
      have ht := S.stay c hc i (hall i)
      have := hg i; rw [ht] at this; exact this
    · obtain ⟨m, hm⟩ := not_forall.mp hall
      have hoth : ∀ j, j ≠ m → g j = c j := fun j hj => by
        have ht := S.single c hc m hm j hj
        have := hg j; rw [ht] at this; exact this
      have hg' := update_of_others hoth
      rw [hg']
      exact S.next c hc m hm (g m) (hg m)

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule
