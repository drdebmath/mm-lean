module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Hypercubes, round robin: a P3, star leaf beside a leaf, `w` stays in `Q1`; the robot at `z` stays and the robot at `p` moves onto `z` (along `a`)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1518 (`path3_bad_starSideWStay`, `HypercubeUPath3StarSideWStay.lean`).  Path
`x = flipR y a`, `y`, `z = flipR y b`; the endpoint stays (`hE`), the centre moves along
`e ∉ {a, b}` (`hC`), a leaf of the nice star `x, z, w = flipR y e` moves along `b` or `e` (`hL`),
which gives `Q1 = {p = flipR (flipR y a) b, z, w}` (`p, z` adjacent, `z, w` at distance 2, `p, w` at
distance 3); the robot at `w` in `Q1` stays (`hW`).  `hZ` (`hP`) is the rule's answer for the robot at
`z` (at `p`) in `Q1`, frame `1`: the robot at `z` stays and the robot at `p` moves onto `z` (along `a`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_starSideWStayZStayPOnto` | STATED ONLY (stub) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWStayZStayPOnto

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- The type of words of length `d` over `Bool`: a word is a coordinate function `Fin d → Bool`, i.e. a node of the `d`-dimensional cube. -/
abbrev poWord (d : ℕ) := Fin d → Bool

/-- Flipping coordinate `i` of the word `p` changes the value at `i` itself: `(flipR p i) i = !(p i)`. No hypothesis is needed. -/
theorem poFlipAt {d} (p : poWord d) (i : Fin d) : flipR p i i = !(p i) := by
  cases h : p i <;> simp [flipR, h]

/-- Flipping coordinate `i` of the word `p` leaves every other coordinate unchanged: if `l ≠ i`, then `(flipR p i) l = p l`. -/
theorem poFlipAway {d} (p : poWord d) {i l : Fin d} (h : l ≠ i) :
    flipR p i l = p l := by
  cases hl : p l <;> simp [flipR, h, hl]

/-- Flipping coordinate `i` of the word `p` twice returns `p`: `flipR (flipR p i) i = p`. -/
theorem poFlipBack {d} (p : poWord d) (i : Fin d) : flipR (flipR p i) i = p := by
  funext l
  by_cases h : l = i
  · subst l
    rw [poFlipAt, poFlipAt]
    cases p i <;> rfl
  · rw [poFlipAway _ h, poFlipAway _ h]

/-- Flips at distinct or equal coordinates commute: flipping `i` and then `j` gives the same word as flipping `j` and then `i`, for any `i j : Fin d`. -/
theorem poFlipComm {d} (p : poWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  unfold flipR
  cases p l <;> cases decide (l = i) <;> cases decide (l = j) <;> rfl

/-- Flipping coordinate `i` always changes the word: `p ≠ flipR p i`, since the two words differ at coordinate `i`. -/
theorem poFlipNe {d} (p : poWord d) (i : Fin d) : p ≠ flipR p i := by
  intro h
  have hi := congrFun h i
  rw [poFlipAt] at hi
  generalize p i = v at hi
  cases v <;> contradiction

/-- For any offset word `x` and coordinate permutation `π`, the framing map `hframe x π` is injective: distinct words `v` and `w` have distinct framed words `hframe x π v` and `hframe x π w`. -/
theorem poFrameInj {d} (x : poWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe x π) := by
  intro v w h
  funext i
  have hi := congrFun h (π i)
  simp only [hframe, Equiv.symm_apply_apply] at hi
  generalize x (π i) = a at hi
  generalize v i = b at hi ⊢
  generalize w i = c at hi ⊢
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

/-- Framing composes: framing `z` by `p` with `σ` and then framing the result by `x` with `π` is the same as framing `z` by `p` with `σ` first and then framing that result by `x` with `π` under the composed permutation `π * σ`; that is, `hframe (hframe x π p) (π * σ) z = hframe x π (hframe p σ z)`. -/
theorem poFrameComp {d} (x p z : poWord d) (π σ : Equiv.Perm (Fin d)) :
    hframe (hframe x π p) (π * σ) z = hframe x π (hframe p σ z) := by
  funext i
  change xor (xor (x i) (p (π.symm i))) (z (σ.symm (π.symm i))) =
    xor (x i) (xor (p (π.symm i)) (z (σ.symm (π.symm i))))
  cases x i <;> cases p (π.symm i) <;> cases z (σ.symm (π.symm i)) <;> rfl

/-- The offset word that anchors `p` to `q` under the permutation `π`: its coordinate `i` is `xor (q i) (p (π.symm i))`. See `poAnchorAt` for the framing identity this definition makes hold. -/
def poAnchor {d} (p q : poWord d) (π : Equiv.Perm (Fin d)) : poWord d :=
  fun i => xor (q i) (p (π.symm i))

/-- Framing `p` by `π` with the anchor `poAnchor p q π` as offset gives exactly `q`: `hframe (poAnchor p q π) π p = q`. -/
theorem poAnchorAt {d} (p q : poWord d) (π : Equiv.Perm (Fin d)) :
    hframe (poAnchor p q π) π p = q := by
  funext i
  change xor (xor (q i) (p (π.symm i))) (p (π.symm i)) = q i
  cases q i <;> cases p (π.symm i) <;> rfl

/-- Framing `p` with the identically `false` offset word and the identity permutation `1` leaves `p` unchanged: `hframe (fun _ => false) 1 p = p`. -/
theorem poFrameId {d} (p : poWord d) : hframe (fun _ => false) 1 p = p := by
  funext i
  change xor false (p i) = p i
  cases p i <;> rfl

/-- A move answering frame coordinate `i` under the permutation `π` sends the word `p` to the word obtained by flipping coordinate `π i` of `p`: `hdest p π (some i) = flipR p (π i)`. -/
theorem poDestFlip {d} (p : poWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext l
  have h : π.symm l = i ↔ l = π i := ⟨fun h => by
    rw [← h, Equiv.apply_symm_apply], fun h => by rw [h, Equiv.symm_apply_apply]⟩
  change xor (p l) (decide (π.symm l = i)) = xor (p l) (decide (l = π i))
  simp only [h]

/-- With the identity permutation `1`, a move answering coordinate `i` sends the word `p` to the word obtained by flipping coordinate `i` of `p`: `hdest p 1 (some i) = flipR p i`. No hypothesis is needed. -/
theorem poDestOne {d} (p : poWord d) (i : Fin d) :
    hdest p 1 (some i) = flipR p i := by
  rw [poDestFlip]
  rfl

/-- Destinations commute with framing: for any offset word `x`, words `p`, permutations `π` and `σ`, and move `m : Option (Fin d)`, framing the word `p` by `x` with `π` and then taking the `m`-destination under `π * σ` gives the same word as taking the `m`-destination of `p` under `σ` and then framing it by `x` with `π`. -/
theorem poDestComp {d} (x p : poWord d) (π σ : Equiv.Perm (Fin d)) (m : Option (Fin d)) :
    hdest (hframe x π p) (π * σ) m = hframe x π (hdest p σ m) := by
  cases m with
  | none => rfl
  | some i => exact poFrameComp x p (unitW i) π σ

/-- Framing commutes with flipping a coordinate: framing the word obtained by flipping coordinate `i` of `p` by `x` with `π` equals flipping coordinate `π i` of the framed word `hframe x π p`. No hypothesis is needed. -/
theorem poFrameFlip {d} (x p : poWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hframe x π (flipR p i) = flipR (hframe x π p) (π i) := by
  have h := poDestComp x p π 1 (some i)
  rw [mul_one, poDestFlip, poDestOne] at h
  exact h.symm

/-- If `a ≠ b` and `i ≠ j`, there is a permutation `π` of `Fin d` sending `a` to `i` and `b` to `j`: `π a = i` and `π b = j`. The two distinctness hypotheses `hab` and `hij` are what make the two prescribed values assignable. -/
theorem poTwoCoords {d} {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j := by
  let f := Equiv.swap a i
  have ha : f a = i := Equiv.swap_apply_left a i
  have hb : f b ≠ i := fun h => hab (f.injective (ha.trans h.symm))
  let g := Equiv.swap (f b) j
  refine ⟨g * f, ?_, ?_⟩
  · change g (f a) = i
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hb.symm hij
  · change g (f b) = j
    exact Equiv.swap_apply_left (f b) j

/-- The `.none` view of the triple `c` at the base word `p` under `π`, evaluated at the word `v`, is `1` exactly when some entry `c i` equals the framed word `hframe p π v`, and `0` otherwise. No hypothesis is needed. -/
theorem poViewNone {d} (c : Fin 3 → poWord d) (p : poWord d)
    (π : Equiv.Perm (Fin d)) (v : poWord d) :
    hview .none c p π v = if ∃ i, c i = hframe p π v then 1 else 0 := by
  show min (hcount c (hframe p π v)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π v)).card :=
      Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    omega
  · have he : Finset.univ.filter (fun j => c j = hframe p π v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun i _ hi => h ⟨i, hi⟩)
    simp [he]

/-- If the triples `c` and `s` contain the same words, in the sense that for every `v`, `v` occurs among the entries of `c` if and only if it occurs among the entries of `s` (`h`), then their `.none` views at the same base word `p` and permutation `π` are equal as functions of the evaluated word. -/
theorem poViewEq {d} (c s : Fin 3 → poWord d) (p : poWord d) (π : Equiv.Perm (Fin d))
    (h : ∀ v, (∃ i, c i = v) ↔ ∃ i, s i = v) :
    hview .none c p π = hview .none s p π := by
  funext v
  rw [poViewNone, poViewNone]
  exact if_congr (h _) rfl rfl

/-- Framing the triple `c` pointwise by `x` with `π`, framing the base word `p` by `x` with `π`, and using the composed permutation `π * σ` gives the same `.none` view as the unframed triple `c` at `p` under `σ`. No hypothesis is needed. -/
theorem poViewComp {d} (c : Fin 3 → poWord d) (x p : poWord d) (π σ : Equiv.Perm (Fin d)) :
    hview .none (fun i => hframe x π (c i)) (hframe x π p) (π * σ) =
      hview .none c p σ := by
  funext v
  rw [poViewNone, poViewNone, poFrameComp]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, poFrameInj x π hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, congrArg (hframe x π) hi⟩

/-- A value `v` occurs among the three entries of the vector `![p, q, r]` if and only if `v` equals one of `p`, `q` or `r`. No hypothesis is needed. -/
theorem poInVec {α : Type*} (p q r v : α) :
    (∃ i : Fin 3, (![p, q, r] : Fin 3 → α) i = v) ↔ p = v ∨ q = v ∨ r = v := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- Applying a function `f` pointwise to the vector `![p, q, r]` gives the vector of the three images `![f p, f q, f r]`. No hypothesis is needed. -/
theorem poMapVec {α β : Type*} (f : α → β) (p q r : α) :
    (fun i : Fin 3 => f ((![p, q, r] : Fin 3 → α) i)) = ![f p, f q, f r] := by
  funext i
  fin_cases i <;> rfl

/-- Rotating the triple `c` by the word `q` drops the first entry `c 0` and shifts the remaining entries down: the result has `c 1` at index `0`, `c 2` at index `1`, and `q` at index `2`. -/
abbrev poRotate {d} (c : Fin 3 → poWord d) (q : poWord d) : Fin 3 → poWord d :=
  ![c 1, c 2, q]

/-- The target word for the rule `u`, the triple `c` and the permutation `π` is the destination from the first entry `c 0` under `π` of the move that `u` answers in dimension `d` to the `.none` view of `c` at `c 0` under `π`. -/
def poTarget {d} (u : HRule) (c : Fin 3 → poWord d) (π : Equiv.Perm (Fin d)) : poWord d :=
  hdest (c 0) π (u.move d (hview .none c (c 0) π))

/-- A step of the rule `u` from the triple `c` to the triple `s` holds when there is a permutation `π` of `Fin d` such that `s` is the rotation of `c` by the target word `poTarget u c π`: the first entry drops out and the target word enters at index `2`. -/
def poStep {d} (u : HRule) (c s : Fin 3 → poWord d) : Prop :=
  ∃ π : Equiv.Perm (Fin d), s = poRotate c (poTarget u c π)

theorem poRead {d} (u : HRule) (c s : Fin 3 → poWord d)
    (x p : poWord d) (π : Equiv.Perm (Fin d)) (m : Option (Fin d))
    (hp : s 0 = hframe x π p)
    (hc : ∀ v, (∃ i, s i = v) ↔ ∃ i, hframe x π (c i) = v)
    (hm : u.move d (hview .none c p 1) = m) :
    poTarget u s π = hframe x π (hdest p 1 m) := by
  have hv := poViewComp c x p π 1
  rw [mul_one] at hv
  unfold poTarget
  rw [hp, poViewEq s (fun i => hframe x π (c i)) _ _ hc, hv, hm]
  simpa only [mul_one] using poDestComp x p π 1 m

theorem poDirect {d} (u : HRule) (c s : Fin 3 → poWord d) (m : Option (Fin d))
    (hc : ∀ v, (∃ i, s i = v) ↔ ∃ i, c i = v)
    (hm : u.move d (hview .none c (s 0) 1) = m) :
    poStep u s (poRotate s (hdest (s 0) 1 m)) := by
  refine ⟨1, ?_⟩
  rw [poTarget, poViewEq s c _ _ hc, hm]

theorem poStepComp {d} (u : HRule) {c s : Fin 3 → poWord d}
    (x : poWord d) (π : Equiv.Perm (Fin d)) (h : poStep u c s) :
    poStep u (fun i => hframe x π (c i)) (fun i => hframe x π (s i)) := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨π * σ, ?_⟩
  have ht : poTarget u (fun i => hframe x π (c i)) (π * σ) =
      hframe x π (poTarget u c σ) := by
    unfold poTarget
    rw [poViewComp, poDestComp]
  rw [ht]
  exact poMapVec (hframe x π) _ _ _

def poActive (t : ℕ) : Fin 3 := ⟨t % 3, by omega⟩

def poIndex (t : ℕ) (i : Fin 3) : Fin 3 := ⟨(i.val + 2 * t) % 3, by omega⟩

open MobilityMatters.Schedule in
theorem poSchedule :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({poActive t} : Set (Fin 3))) := by
  show IsSequential (fun t => ({poActive t} : Set (Fin 3))) ∧
    RoundRobin (fun t => ({poActive t} : Set (Fin 3)))
  refine ⟨⟨fun t => ⟨poActive t, rfl⟩, fun i t => ?_⟩, ⟨1, fun t i hi => ?_⟩⟩
  · refine ⟨3 * t + i.val, by omega, Set.mem_singleton_iff.mpr (Fin.ext ?_)⟩
    change i.val = (3 * t + i.val) % 3
    have := i.isLt
    omega
  · have he : poActive t = i := Fin.ext hi
    change ({poActive t} : Set (Fin 3)) = {i}
    rw [he]

theorem poRun {d} (hd : 1 ≤ d) (u : HRule) (c : Fin 3 → poWord d)
    (P : (Fin 3 → poWord d) → Prop) (h0 : P c)
    (hn : ∀ s, P s → ¬ Gathered s)
    (hs : ∀ s, P s → ∃ s', poStep u s s' ∧ P s') :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  classical
  let next (s : Fin 3 → poWord d) := if h : P s then Classical.choose (hs s h) else s
  have hnext (s) (h : P s) : poStep u s (next s) ∧ P (next s) := by
    simpa only [next, dite_eq_left h] using Classical.choose_spec (hs s h)
  let s : ℕ → Fin 3 → poWord d := Nat.rec c (fun _ q => next q)
  have hp (t : ℕ) : P (s t) := by
    induction t with
    | zero => exact h0
    | succ t ih => exact (hnext _ ih).2
  have hstep (t : ℕ) : poStep u (s t) (s (t + 1)) := (hnext _ (hp t)).1
  let π (t : ℕ) := Classical.choose (hstep t)
  have hrow (t : ℕ) : s (t + 1) = poRotate (s t) (poTarget u (s t) (π t)) :=
    Classical.choose_spec (hstep t)
  have hzero (t : ℕ) : poIndex t (poActive t) = 0 := by
    apply Fin.ext
    change (t % 3 + 2 * t) % 3 = 0
    omega
  have htwo (t : ℕ) : poIndex (t + 1) (poActive t) = 2 := by
    apply Fin.ext
    change (t % 3 + 2 * (t + 1)) % 3 = 2
    omega
  let E : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u := {
    pos := fun t i => s t (poIndex t i)
    active := fun t => {poActive t}
    frame := fun t _ => π t
    start := by
      funext i
      have hi : poIndex 0 i = i := by
        apply Fin.ext
        change (i.val + 2 * 0) % 3 = i.val
        have hi3 : i.val < 3 := i.isLt
        omega
      exact congrArg c hi
    step_active := by
      intro t i hi
      have he : i = poActive t := hi
      subst i
      change s (t + 1) (poIndex (t + 1) (poActive t)) =
        hdest (s t (poIndex t (poActive t))) (π t)
          (u.move d (hview .none (fun j => s t (poIndex t j))
            (s t (poIndex t (poActive t))) (π t)))
      rw [htwo, hzero, hrow]
      change poTarget u (s t) (π t) = _
      unfold poTarget
      have hv : hview .none (fun j => s t (poIndex t j)) (s t 0) (π t) =
          hview .none (s t) (s t 0) (π t) := by
        apply poViewEq
        intro v
        constructor
        · rintro ⟨j, hj⟩
          exact ⟨poIndex t j, hj⟩
        · rintro ⟨j, hj⟩
          let i : Fin 3 := ⟨(j.val + t) % 3, by omega⟩
          have hi : poIndex t i = j := by
            apply Fin.ext
            change ((j.val + t) % 3 + 2 * t) % 3 = j.val
            have := j.isLt
            omega
          exact ⟨i, by rw [hi]; exact hj⟩
      rw [hv]
    step_idle := by
      intro t i hi
      have hne : i.val ≠ t % 3 := fun h => hi (Set.mem_singleton_iff.mpr (Fin.ext h))
      have hi3 : i.val < 3 := i.isLt
      have hidx : (poIndex t i = 1 ∧ poIndex (t + 1) i = 0) ∨
          (poIndex t i = 2 ∧ poIndex (t + 1) i = 1) := by
        by_cases h : (i.val + 2 * t) % 3 = 1
        · exact Or.inl ⟨Fin.ext h, Fin.ext (show (i.val + 2 * (t + 1)) % 3 = 0 by omega)⟩
        · exact Or.inr ⟨Fin.ext (show (i.val + 2 * t) % 3 = 2 by omega),
            Fin.ext (show (i.val + 2 * (t + 1)) % 3 = 1 by omega)⟩
      change s (t + 1) (poIndex (t + 1) i) = s t (poIndex t i)
      rcases hidx with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h', hrow] <;> rfl
    sched := poSchedule }
  intro hg
  apply not_gathers_of_forall (pos := E.pos) _ (hg.2 E)
  intro t ht
  apply hn (s t) (hp t)
  intro j k
  have index_surj (l : Fin 3) : ∃ i, poIndex t i = l := by
    refine ⟨⟨(l.val + t) % 3, by omega⟩, Fin.ext ?_⟩
    change ((l.val + t) % 3 + 2 * t) % 3 = l.val
    have := l.isLt
    omega
  obtain ⟨i, hi⟩ := index_surj j
  obtain ⟨l, hl⟩ := index_surj k
  have hij : s t (poIndex t i) = s t (poIndex t l) := ht i l
  simpa only [hi, hl] using hij

theorem poNotGather {d} {s : Fin 3 → poWord d} {i j : Fin 3} (h : s i ≠ s j) :
    ¬ Gathered s := by
  exact fun hg => h (hg i j)

theorem poOrbitRun {d n} (hd : 1 ≤ d) (u : HRule) (C : Fin n → Fin 3 → poWord d)
    (i0 : Fin n) (hn : ∀ i, ¬ Gathered (C i))
    (hs : ∀ i, ∃ j x π, poStep u (C i) (fun r => hframe x π (C j r))) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, C i0⟩ := by
  let P (s : Fin 3 → poWord d) := ∃ i x π, s = fun r => hframe x π (C i r)
  apply poRun hd u (C i0) P
  · exact ⟨i0, fun _ => false, 1, funext fun _ => (poFrameId _).symm⟩
  · rintro s ⟨i, x, π, rfl⟩ hg
    exact hn i (fun r r' => poFrameInj x π (hg r r'))
  · rintro s ⟨i, x, π, rfl⟩
    obtain ⟨j, q, σ, hj⟩ := hs i
    refine ⟨_, poStepComp u x π hj, j, hframe x π q, π * σ, ?_⟩
    funext r
    exact (poFrameComp x q (C j r) π σ).symm

theorem poEndpoint {d} (u : HRule) (y v : poWord d) {a b i k : Fin d}
    (hab : a ≠ b) (hik : i ≠ k)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (s : Fin 3 → poWord d) (h0 : s 0 = flipR v i)
    (hs : ∀ q, (∃ j, s j = q) ↔ flipR v i = q ∨ v = q ∨ flipR v k = q) :
    poStep u s (poRotate s (s 0)) := by
  obtain ⟨π, ha, hb⟩ := poTwoCoords hab hik
  let x := poAnchor y v π
  have hv : hframe x π y = v := poAnchorAt y v π
  have ha' : hframe x π (flipR y a) = flipR v i := by rw [poFrameFlip, hv, ha]
  have hb' : hframe x π (flipR y b) = flipR v k := by rw [poFrameFlip, hv, hb]
  refine ⟨π, ?_⟩
  have ht := poRead u ![flipR y a, y, flipR y b] s x (flipR y a) π none
    (h0.trans ha'.symm) (fun q => ?_) hE
  · change poTarget u s π = hframe x π (flipR y a) at ht
    rw [ha', ← h0] at ht
    rw [ht]
  · have hmap := poMapVec (hframe x π) (flipR y a) y (flipR y b)
    rw [ha', hv, hb'] at hmap
    change (∃ j, s j = q) ↔ ∃ j, (fun r => hframe x π
      ((![flipR y a, y, flipR y b] : Fin 3 → poWord d) r)) j = q
    rw [hmap, poInVec]
    exact hs q

def poNear {d} (p q : poWord d) : Prop := p = q ∨ ∃ i, q = flipR p i

theorem poNearSymm {d} {p q : poWord d} (h : poNear p q) : poNear q p := by
  rcases h with h | ⟨i, rfl⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨i, (poFlipBack p i).symm⟩

theorem poTwoDiff {d} {p q : poWord d} {i j : Fin d} (hij : i ≠ j)
    (hi : p i ≠ q i) (hj : p j ≠ q j) : ¬ poNear p q := by
  rintro (h | ⟨l, rfl⟩)
  · exact hi (congrFun h i)
  · by_cases h : i = l
    · have h' : j ≠ l := fun hjl => hij (h.trans hjl.symm)
      exact hj (poFlipAway p h').symm
    · exact hi (poFlipAway p h).symm

theorem poAdjacentCommon {d} {v q : poWord d} {k : Fin d}
    (hv : poNear v q) (hw : poNear (flipR v k) q) :
    q = v ∨ q = flipR v k := by
  rcases hv with h | ⟨l, rfl⟩
  · exact Or.inl h.symm
  · by_cases h : l = k
    · exact Or.inr (congrArg (flipR v) h)
    · exfalso
      have hkl : k ≠ l := Ne.symm h
      refine (poTwoDiff hkl ?_ ?_) hw
      · rw [poFlipAt, poFlipAway v hkl]
        cases v k <;> decide
      · rw [poFlipAway v h, poFlipAt]
        cases v l <;> decide

theorem poFarPair {d} (p q : poWord d) {i k : Fin d} (hik : i ≠ k)
    (hi : q i = p i) (hk : q k = p k) :
    ¬ poNear (flipR (flipR p i) k) q := by
  apply poTwoDiff hik
  · rw [poFlipAway _ hik, poFlipAt, hi]
    cases p i <;> decide
  · rw [poFlipAt, poFlipAway p hik.symm, hk]
    cases p k <;> decide

def poSafe {d} (s : Fin 3 → poWord d) : Prop :=
  ¬ (poNear (s 0) (s 1) ∧ poNear (s 0) (s 2) ∧ poNear (s 1) (s 2))

theorem poSafeNotGather {d} {s : Fin 3 → poWord d} (h : poSafe s) : ¬ Gathered s := by
  intro hg
  exact h ⟨Or.inl (hg 0 1), Or.inl (hg 0 2), Or.inl (hg 1 2)⟩

theorem poRotateSafe {d} {s : Fin 3 → poWord d} (h : poSafe s) : poSafe (poRotate s (s 0)) :=
  fun hh => h ⟨poNearSymm hh.2.1, poNearSymm hh.2.2, hh.1⟩

theorem poPairOut {d} (u : HRule) (r p : poWord d) {b e i k : Fin d}
    (hbe : b ≠ e) (hik : i ≠ k) (m : Option (Fin d))
    (hb : m ≠ some b) (he : m ≠ some e)
    (hm : u.move d (hview .none ![r, flipR (flipR r b) e, r] r 1) = m) :
    ∃ s', poStep u ![p, flipR (flipR p i) k, flipR (flipR p i) k] s' ∧ poSafe s' := by
  let v := flipR (flipR p i) k
  let w := flipR (flipR r b) e
  obtain ⟨π, hπb, hπe⟩ := poTwoCoords hbe hik
  let x := poAnchor r p π
  have hr : hframe x π r = p := poAnchorAt r p π
  have hw : hframe x π w = v := by
    change hframe x π (flipR (flipR r b) e) = v
    rw [poFrameFlip, poFrameFlip, hr, hπb, hπe]
  let q := hframe x π (hdest r 1 m)
  have ht : poTarget u ![p, v, v] π = q := by
    apply poRead u ![r, w, r] ![p, v, v] x r π m hr.symm _ hm
    intro l
    have hmap := poMapVec (hframe x π) r w r
    rw [hr, hw] at hmap
    change (∃ j : Fin 3, (![p, v, v] : Fin 3 → poWord d) j = l) ↔
      ∃ j, (fun l => hframe x π ((![r, w, r] : Fin 3 → poWord d) l)) j = l
    rw [hmap, poInVec, poInVec]
    tauto
  have hq : q i = p i ∧ q k = p k := by
    cases h : m with
    | none =>
      have hqp : q = p := by simp only [q, h, hdest, hr]
      rw [hqp]
      exact ⟨rfl, rfl⟩
    | some l =>
      have hli : i ≠ π l := fun h' => hb (h.trans (congrArg some (π.injective (h'.symm.trans hπb.symm))))
      have hlk : k ≠ π l := fun h' => he (h.trans (congrArg some (π.injective (h'.symm.trans hπe.symm))))
      have hqp : q = flipR p (π l) := by
        change hframe x π (hdest r 1 m) = _
        rw [h, poDestOne, poFrameFlip, hr]
      rw [hqp]
      exact ⟨poFlipAway p hli, poFlipAway p hlk⟩
  exact ⟨![v, v, q], ⟨π, by rw [ht]; rfl⟩, fun h => poFarPair p q hik hq.1 hq.2 h.2.1⟩

theorem poSafeStep {d} (u : HRule) (y r : poWord d) {a b e : Fin d}
    (hab : a ≠ b) (hbe : b ≠ e)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (m : Option (Fin d)) (hb : m ≠ some b) (he : m ≠ some e)
    (hm : u.move d (hview .none ![r, flipR (flipR r b) e, r] r 1) = m)
    (p v w : poWord d) (hs : poSafe ![p, v, w]) :
    ∃ s', poStep u ![p, v, w] s' ∧ poSafe s' := by
  classical
  let q := poTarget u ![p, v, w] 1
  by_cases hq : poSafe ![v, w, q]
  · exact ⟨_, ⟨1, rfl⟩, hq⟩
  have hnear : poNear v w ∧ poNear v q ∧ poNear w q := by
    by_contra h
    exact hq h
  have hqp : q ≠ p := by
    intro h
    rw [h] at hnear
    exact hs ⟨poNearSymm hnear.2.1, poNearSymm hnear.2.2, hnear.1⟩
  have hflip : ∃ i, q = flipR p i := by
    change hdest p 1 (u.move d (hview .none ![p, v, w] p 1)) ≠ p at hqp
    change ∃ i, hdest p 1 (u.move d (hview .none ![p, v, w] p 1)) = flipR p i
    generalize u.move d (hview .none ![p, v, w] p 1) = answer at hqp ⊢
    cases answer with
    | none => exact (hqp rfl).elim
    | some i => exact ⟨i, poDestOne p i⟩
  obtain ⟨i, hi⟩ := hflip
  have hp : p = flipR q i := by rw [hi, poFlipBack]
  rcases hnear.1 with hvw | ⟨k, hw⟩
  · subst w
    have hf : ¬ poNear p v := fun h => hs ⟨h, h, Or.inl rfl⟩
    rcases hnear.2.1 with hv | ⟨k, hk⟩
    · exact (hf (Or.inr ⟨i, hv.trans hi⟩)).elim
    · have hv : v = flipR (flipR p i) k := by rw [← hi, hk, poFlipBack]
      have hik : i ≠ k := by
        intro h
        subst k
        exact hf (Or.inl ((hv.trans (poFlipBack p i)).symm))
      subst v
      exact poPairOut u r p hbe hik m hb he hm
  · have hcases := poAdjacentCommon hnear.2.1 (hw ▸ hnear.2.2)
    rcases hcases with hqv | hqw
    · have hpi : p = flipR v i := hp.trans (congrArg (fun q => flipR q i) hqv)
      have hik : i ≠ k := by
        intro h
        subst k
        have hpw : p = w := hpi.trans hw.symm
        exact hs ⟨poNearSymm (hpw ▸ hnear.1), Or.inl hpw, hnear.1⟩
      refine ⟨_, poEndpoint u y v hab hik hE ![p, v, w] hpi ?_, poRotateSafe hs⟩
      intro l
      rw [poInVec, ← hpi, ← hw]
    · have hqw' : q = w := hqw.trans hw.symm
      have hpi : p = flipR w i := hp.trans (congrArg (fun q => flipR q i) hqw')
      have hv : v = flipR w k := by rw [hw, poFlipBack]
      have hik : i ≠ k := by
        intro h
        subst k
        have hpv : p = v := hpi.trans hv.symm
        exact hs ⟨Or.inl hpv, hpv.symm ▸ hnear.1, hnear.1⟩
      refine ⟨_, poEndpoint u y w hab hik hE ![p, v, w] hpi ?_, poRotateSafe hs⟩
      intro l
      rw [poInVec, ← hpi, ← hv]
      tauto

/-- Case of `path3_bad_starSideWStay`: the robot at `z` stays and the robot at `p` moves onto `z` (along `a`). -/
theorem path3_bad_starSideWStayZStayPOnto (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (j : Fin d) (hj : j = b ∨ j = e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some j)
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = none)
    (hZ : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y b) 1) = none)
    (hP : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR (flipR y a) b) 1) = some a) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The execution avoids configurations supported on an adjacent pair.
  have _adjacentPairAnswer := hA
  let x := flipR y a
  let z := flipR y b
  let w := flipR y e
  let p := flipR x b
  have hzw : flipR (flipR z b) e = w := by
    change flipR (flipR (flipR y b) b) e = flipR y e
    rw [poFlipBack]
  have hpa : flipR p a = z := by
    change flipR (flipR (flipR y a) b) a = flipR y b
    rw [poFlipComm (flipR y a) b a, poFlipBack]
  let m := u.move d (hview .none ![z, w, z] z 1)
  have hm : u.move d (hview .none ![z, w, z] z 1) = m := rfl
  refine ⟨3, by decide, ![y, x, z], ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro i
    fin_cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  by_cases hin : m = some b ∨ m = some e
  · -- An inward move at the distance-two pair restores a path with permuted axes.
    have h01 : poStep u ![y, x, z] ![x, z, w] := by
      have hh := poDirect u ![x, y, z] ![y, x, z] (some e)
        (by intro v; simp only [poInVec]; tauto) hC
      rw [poDestOne] at hh
      exact hh
    have h12 : poStep u ![x, z, w] ![z, w, p] := by
      rcases hj with hjb | hje
      · have hh := poDirect u ![x, z, w] ![x, z, w] (some b) (fun _ => Iff.rfl) (hL.trans (congrArg some hjb))
        rw [poDestOne] at hh
        exact hh
      · let π := Equiv.swap b e
        let t := poAnchor y y π
        have hy : hframe t π y = y := poAnchorAt y y π
        have hx : hframe t π x = x := by
          change hframe t π (flipR y a) = flipR y a
          rw [poFrameFlip, hy]
          exact congrArg (flipR y) (Equiv.swap_apply_of_ne_of_ne hab hea.symm)
        have hz : hframe t π z = w := by
          change hframe t π (flipR y b) = flipR y e
          rw [poFrameFlip, hy]
          exact congrArg (flipR y) (Equiv.swap_apply_left b e)
        have hw : hframe t π w = z := by
          change hframe t π (flipR y e) = flipR y b
          rw [poFrameFlip, hy]
          exact congrArg (flipR y) (Equiv.swap_apply_right b e)
        have ht := poRead u ![x, z, w] ![x, z, w] t x π (some e) hx.symm (by
          intro v
          have hh := poMapVec (hframe t π) x z w
          rw [hx, hz, hw] at hh
          change (∃ i : Fin 3, (![x, z, w] : Fin 3 → poWord d) i = v) ↔
            ∃ i, (fun r => hframe t π ((![x, z, w] : Fin 3 → poWord d) r)) i = v
          rw [hh, poInVec, poInVec]
          tauto) (hL.trans (congrArg some hje))
        have hp : hframe t π (hdest x 1 (some e)) = p := by
          rw [poDestOne, poFrameFlip, hx]
          exact congrArg (flipR x) (Equiv.swap_apply_right b e)
        exact ⟨π, by rw [ht, hp]; rfl⟩
    have h23 : poStep u ![z, w, p] ![w, p, z] :=
      poDirect u ![p, z, w] ![z, w, p] none (by intro v; simp only [poInVec]; tauto) hZ
    have h34 : poStep u ![w, p, z] ![p, z, w] :=
      poDirect u ![p, z, w] ![w, p, z] none (by intro v; simp only [poInVec]; tauto) hW
    have h45 : poStep u ![p, z, w] ![z, w, z] := by
      have hh := poDirect u ![p, z, w] ![p, z, w] (some a) (fun _ => Iff.rfl) hP
      change poStep u ![p, z, w] ![z, w, hdest p 1 (some a)] at hh
      simpa only [poDestOne, hpa] using hh
    have h56 : poStep u ![z, w, z] ![w, z, y] := by
      rcases hin with hb | he
      · have hh := poDirect u ![z, w, z] ![z, w, z] (some b) (fun _ => Iff.rfl) (hm.trans hb)
        change poStep u ![z, w, z] ![w, z, hdest z 1 (some b)] at hh
        simpa only [poDestOne, show flipR z b = y from poFlipBack y b] using hh
      · let π := Equiv.swap b e
        let t := poAnchor z z π
        have hz : hframe t π z = z := poAnchorAt z z π
        have hw : hframe t π w = w := by
          rw [← hzw, poFrameFlip, poFrameFlip, hz]
          change flipR (flipR z (Equiv.swap b e b)) (Equiv.swap b e e) = flipR (flipR z b) e
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right, poFlipComm]
        have ht := poRead u ![z, w, z] ![z, w, z] t z π (some e) hz.symm (by
          intro v
          have hh := poMapVec (hframe t π) z w z
          rw [hz, hw] at hh
          change (∃ i : Fin 3, (![z, w, z] : Fin 3 → poWord d) i = v) ↔
            ∃ i, (fun r => hframe t π ((![z, w, z] : Fin 3 → poWord d) r)) i = v
          rw [hh]) (hm.trans he)
        have hy : hframe t π (hdest z 1 (some e)) = y := by
          rw [poDestOne, poFrameFlip, hz]
          change flipR z (Equiv.swap b e e) = y
          rw [Equiv.swap_apply_right]
          exact poFlipBack y b
        exact ⟨π, by rw [ht, hy]; rfl⟩
    have h67 : poStep u ![w, z, y] ![z, y, w] :=
      poEndpoint u y y hab heb hE ![w, z, y] rfl
        (by intro v; rw [poInVec]; change (w = v ∨ z = v ∨ y = v) ↔ _; tauto)
    have h78 : poStep u ![z, y, w] ![y, w, z] :=
      poEndpoint u y y hab heb.symm hE ![z, y, w] rfl (poInVec z y w)
    let C : Fin 8 → Fin 3 → poWord d :=
      ![![y, x, z], ![x, z, w], ![z, w, p], ![w, p, z],
        ![p, z, w], ![z, w, z], ![w, z, y], ![z, y, w]]
    have hzwn : z ≠ w := fun hh => poFarPair z z heb.symm rfl rfl (Or.inl (hzw.trans hh.symm))
    apply poOrbitRun hd u C 0
    · intro i
      fin_cases i
      · exact poNotGather (i := 0) (j := 2) (poFlipNe y b)
      · exact poNotGather (i := 1) (j := 2) hzwn
      · exact poNotGather (i := 0) (j := 1) hzwn
      · exact poNotGather (i := 2) (j := 0) hzwn
      · exact poNotGather (i := 1) (j := 2) hzwn
      · exact poNotGather (i := 0) (j := 1) hzwn
      · exact poNotGather (i := 1) (j := 0) hzwn
      · exact poNotGather (i := 0) (j := 2) hzwn
    · have hid (i : Fin 8) : (fun r => hframe (fun _ => false) 1 (C i r)) = C i :=
        funext fun _ => poFrameId _
      intro i
      fin_cases i
      · exact ⟨1, fun _ => false, 1, (hid 1).symm ▸ h01⟩
      · exact ⟨2, fun _ => false, 1, (hid 2).symm ▸ h12⟩
      · exact ⟨3, fun _ => false, 1, (hid 3).symm ▸ h23⟩
      · exact ⟨4, fun _ => false, 1, (hid 4).symm ▸ h34⟩
      · exact ⟨5, fun _ => false, 1, (hid 5).symm ▸ h45⟩
      · exact ⟨6, fun _ => false, 1, (hid 6).symm ▸ h56⟩
      · exact ⟨7, fun _ => false, 1, (hid 7).symm ▸ h67⟩
      · let π := Equiv.swap a e
        let t := poAnchor y y π
        have hy : hframe t π y = y := poAnchorAt y y π
        have hx : hframe t π x = w := by
          change hframe t π (flipR y a) = flipR y e
          rw [poFrameFlip, hy]
          exact congrArg (flipR y) (Equiv.swap_apply_left a e)
        have hz : hframe t π z = z := by
          change hframe t π (flipR y b) = flipR y b
          rw [poFrameFlip, hy]
          exact congrArg (flipR y) (Equiv.swap_apply_of_ne_of_ne hab.symm heb.symm)
        refine ⟨0, t, π, ?_⟩
        change poStep u ![z, y, w] (fun r => hframe t π ((![y, x, z] : Fin 3 → poWord d) r))
        rw [poMapVec, hy, hx, hz]
        exact h78
  · -- At least one pair stays at distance two or more under the adversarial choices.
    have hstart : poSafe ![y, x, z] := by
      intro hs
      have hz' : z = flipR (flipR x a) b := by
        change flipR y b = flipR (flipR (flipR y a) a) b
        rw [poFlipBack]
      exact poFarPair x x hab rfl rfl (hz' ▸ poNearSymm hs.2.2)
    refine poRun hd u ![y, x, z] poSafe hstart (fun _ => poSafeNotGather) ?_
    intro s hs
    have hvec : s = ![s 0, s 1, s 2] := by
      funext i
      fin_cases i <;> rfl
    have hsm : poSafe ![s 0, s 1, s 2] := hvec ▸ hs
    have hh := poSafeStep u y z hab heb.symm hE m
      (fun h => hin (Or.inl h)) (fun h => hin (Or.inr h)) (by simpa only [hzw] using hm)
      (s 0) (s 1) (s 2) hsm
    obtain ⟨s', hstep, hs'⟩ := hh
    exact ⟨s', hvec.symm ▸ hstep, hs'⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWStayZStayPOnto

