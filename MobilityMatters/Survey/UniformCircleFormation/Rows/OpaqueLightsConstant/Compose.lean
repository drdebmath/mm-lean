module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Contract

@[expose] public section

/-!
# UCF, opaque robots with lights, ASYNC: phases compose and branch (hub task #6287)

| Source | Lean name | Status |
|---|---|---|
| [Feletti2024Optimal] sect. 7 (the phases one after the other) | `Solvable.comp` | PROVED |
| [Feletti2024Optimal] sect. 5 p. 10 ("each robot changes its color accordingly (without moving)" to the class of the configuration) | `Solvable.branch` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

open MobilityMatters.Plane
open MobilityMatters.Assemble.PlaneEvents

noncomputable section

variable {n : ℕ} {C D : Type}

/-! ## Recolouring a run -/

/-- Recolour a phase. -/
def APh.map (g : C → D) : APh C → APh D
  | .idle => .idle
  | .pend c y => .pend (g c) y
  | .move y => .move y

/-- Recolour a state. -/
def ASt.map (g : C → D) (s : ASt n C) : ASt n D := ⟨s.pos, g ∘ s.col, fun i => (s.ph i).map g⟩

/-- Recolouring by `g` sends a phase to `.idle` exactly when the phase already was `.idle`;
`g` does not act on `.idle`. -/
theorem APh.map_idle {g : C → D} {p : APh C} : p.map g = .idle ↔ p = .idle := by
  cases p <;> simp [APh.map]

/-- Recolouring by `g` sends a phase to `.move y` exactly when the phase already was `.move y`;
the destination `y` is unchanged by `g`. -/
theorem APh.map_move {g : C → D} {p : APh C} {y : P} : p.map g = .move y ↔ p = .move y := by
  cases p <;> simp [APh.map]

/-- The view of robot `i` after recolouring every colour by `g` is the view before
recolouring, with each entry `(x.1, x.2)` replaced by `(x.1, g x.2)`: the relative local
positions are unchanged and only the colours are recoloured. -/
theorem lview_map (g : C → D) (f : Frame) (pos : Config n) (col : Fin n → C) (i : Fin n) :
    lview f pos (g ∘ col) i = by
      classical exact (lview f pos col i).image (fun x => (x.1, g x.2)) := by
  classical
  simp only [lview, Finset.image_image]
  rfl

/-- Recolouring a phase function by `g` commutes with updating it at robot `i` to `p`:
recolouring `Function.update ph i p` gives `Function.update (fun j => (ph j).map g) i (p.map g)`. -/
theorem map_update (g : C → D) (ph : Fin n → APh C) (i : Fin n) (p : APh C) : by
    classical exact (fun j => (Function.update ph i p j).map g) =
      Function.update (fun j => (ph j).map g) i (p.map g) := by
  classical
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- A recoloured step is a step of the recoloured rule. -/
theorem map_next (g : C → D) (R : Rule C) (R' : Rule D) (f : Fin n → Frame) (s : ASt n C)
    (e : Ev n P)
    (h : ∀ i, e = .look i → s.ph i = .idle →
      out R' (f i) (s.map g) i = (g (out R (f i) s i).1, (out R (f i) s i).2)) :
    (s.map g).next R' f e = (s.next R f e).map g := by
  classical
  cases e with
  | idle => rfl
  | look i =>
    cases hp : s.ph i with
    | idle =>
      have hp' : (s.map g).ph i = .idle := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp', h i rfl hp]
      exact congrArg (ASt.mk s.pos (g ∘ s.col)) (map_update g s.ph i (.pend _ _)).symm
    | pend c y =>
      have hp' : (s.map g).ph i = .pend (g c) y := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
    | move y =>
      have hp' : (s.map g).ph i = .move y := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
  | compute i =>
    cases hp : s.ph i with
    | idle =>
      have hp' : (s.map g).ph i = .idle := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
    | pend c y =>
      have hp' : (s.map g).ph i = .pend (g c) y := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
      exact congrArg₂ (ASt.mk s.pos) (Function.comp_update g s.col i c).symm
        (map_update g s.ph i (.move y)).symm
    | move y =>
      have hp' : (s.map g).ph i = .move y := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
  | progress i q =>
    cases hp : s.ph i with
    | idle =>
      have hp' : (s.map g).ph i = .idle := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
    | pend c y =>
      have hp' : (s.map g).ph i = .pend (g c) y := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
    | move y =>
      have hp' : (s.map g).ph i = .move y := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
      change (if q ∈ segment ℝ (s.pos i) y then _ else _) = _
      split_ifs <;> rfl
  | arrive i =>
    cases hp : s.ph i with
    | idle =>
      have hp' : (s.map g).ph i = .idle := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
    | pend c y =>
      have hp' : (s.map g).ph i = .pend (g c) y := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
    | move y =>
      have hp' : (s.map g).ph i = .move y := congrArg (APh.map g) hp
      simp only [ASt.next, hp, hp']
      exact congrArg (ASt.mk (Function.update s.pos i y) (g ∘ s.col))
        (map_update g s.ph i .idle).symm

/-- Every shown and every pending colour satisfies `p`. -/
def Good (p : C → Prop) (s : ASt n C) : Prop :=
  ∀ i, p (s.col i) ∧ ∀ c y, s.ph i = .pend c y → p c

/-- `Good p` is preserved by one step `s.next R f e`. The hypothesis `h` says every shown
and pending colour of `s` satisfies `p`; `ho` supplies `p` for the new colour `(out R (f i) s i).1`
that a `.look i` from `.idle` stores as pending. Other events only expose colours already
present in `s`. -/
theorem Good.next {p : C → Prop} {R : Rule C} {f : Fin n → Frame} {s : ASt n C} (h : Good p s)
    (ho : ∀ i, s.ph i = .idle → p (out R (f i) s i).1) (e : Ev n P) : Good p (s.next R f e) := by
  classical
  cases e with
  | idle => exact h
  | look i =>
    cases hp : s.ph i with
    | idle =>
      simp only [ASt.next, hp]
      intro j
      refine ⟨(h j).1, fun c y hc => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, APh.pend.injEq] at hc
        rw [← hc.1]
        exact ho j hp
      · simp only [ne_eq, hj, not_false_eq_true, Function.update_of_ne] at hc
        exact (h j).2 c y hc
    | _ => simpa only [ASt.next, hp] using h
  | compute i =>
    cases hp : s.ph i with
    | pend c y =>
      simp only [ASt.next, hp]
      intro j
      by_cases hj : j = i
      · subst hj
        exact ⟨by simpa using (h j).2 c y hp, fun c y hc => by simp at hc⟩
      · simpa [hj] using h j
    | _ => simpa only [ASt.next, hp] using h
  | progress i q =>
    cases hp : s.ph i with
    | move y =>
      simp only [ASt.next, hp]
      split_ifs
      · exact h
      · exact h
    | _ => simpa only [ASt.next, hp] using h
  | arrive i =>
    cases hp : s.ph i with
    | move y =>
      simp only [ASt.next, hp]
      intro j
      by_cases hj : j = i
      · subst hj
        exact ⟨(h j).1, fun c y hc => by simp at hc⟩
      · simpa [hj] using h j
    | _ => simpa only [ASt.next, hp] using h

/-- A run whose colours stay good is a run of the recoloured rule. -/
theorem arun_map (g : C → D) (R : Rule C) (R' : Rule D) (f : Fin n → Frame) (p : C → Prop)
    (ho : ∀ s : ASt n C, Good p s → ∀ i, p (out R (f i) s i).1 ∧
      out R' (f i) (s.map g) i = (g (out R (f i) s i).1, (out R (f i) s i).2))
    (s₀ : ASt n C) (h₀ : Good p s₀) (ev : ℕ → Ev n P) (t : ℕ) :
    Good p (arun R f s₀ ev t) ∧
      (arun R f s₀ ev t).map g = arun R' f (s₀.map g) ev t := by
  induction t with
  | zero => exact ⟨h₀, rfl⟩
  | succ t ih =>
    refine ⟨ih.1.next (fun i _ => (ho _ ih.1 i).1) _, ?_⟩
    change ((arun R f s₀ ev t).next R f (ev t)).map g = (arun R' f (s₀.map g) ev t).next R' f (ev t)
    rw [← ih.2]
    exact (map_next g R R' f _ _ fun i _ _ => (ho _ ih.1 i).2).symm

/-- A run of length `d + t` is the run of length `d` from `s₀`, followed by a run of
length `t` from the state reached at time `d`, under the shifted events `ev (d + k)`. -/
theorem arun_add (R : Rule C) (f : Fin n → Frame) (s₀ : ASt n C) (ev : ℕ → Ev n P) (d t : ℕ) :
    arun R f s₀ ev (d + t) = arun R f (arun R f s₀ ev d) (fun k => ev (d + k)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (arun R f s₀ ev (d + t)).next R f (ev (d + t)) = _
    rw [ih]
    rfl

/-! ## Epochs -/

/-- Epochs are read off the events and the kinds of the phases, from the time `d` on. -/
theorem AEpochs.transfer {σ : ℕ → ASt n C} {σ' : ℕ → ASt n D} {ev ev' : ℕ → Ev n P} (d : ℕ)
    {T : ℕ} (h : ∀ t, d ≤ t → t < T → ev' (t - d) = ev t ∧ ∀ i,
      ((σ t).ph i = .idle → (σ' (t - d)).ph i = .idle) ∧
      ∀ y, (σ t).ph i = .move y → (σ' (t - d)).ph i = .move y) :
    ∀ {m s : ℕ}, d ≤ s → AEpochs σ ev m s T → AEpochs σ' ev' m (s - d) (T - d)
  | 0, _, _, he => Nat.sub_le_sub_right he d
  | m + 1, s, hs, ⟨u, ⟨hsu, hu⟩, hrest⟩ => by
    have hle : ∀ {m s : ℕ}, AEpochs σ ev m s T → s ≤ T := by
      intro m
      induction m with
      | zero => exact fun h => h
      | succ m ih => rintro s ⟨u, hu, hr⟩; exact hu.1.trans (ih hr)
    have huT := hle hrest
    refine ⟨u - d, ⟨Nat.sub_le_sub_right hsu d, fun i => ?_⟩,
      AEpochs.transfer d h (hs.trans hsu) hrest⟩
    obtain ⟨a, b, h1, h2, h3, ⟨h4, h5⟩, h6, y, h7⟩ := hu i
    have ha := h a (hs.trans h1) (by omega)
    have hb := h b (hs.trans (h1.trans h2)) (by omega)
    exact ⟨a - d, b - d, by omega, by omega, by omega, ⟨ha.1.trans h4, (ha.2 i).1 h5⟩,
      hb.1.trans h6, y, (hb.2 i).2 y h7⟩

/-- `m + k` epochs from `s` to `t` split at some intermediate time `u`: the first `m`
epochs run from `s` to `u` and the remaining `k` epochs run from `u` to `t`. -/
theorem AEpochs.split {σ : ℕ → ASt n C} {ev : ℕ → Ev n P} {k : ℕ} :
    ∀ {m s t : ℕ}, AEpochs σ ev (m + k) s t → ∃ u, AEpochs σ ev m s u ∧ AEpochs σ ev k u t
  | 0, s, _, h => ⟨s, le_rfl, by simpa using h⟩
  | m + 1, s, t, h => by
    rw [Nat.add_right_comm] at h
    obtain ⟨u, hu, hr⟩ := h
    obtain ⟨v, h1, h2⟩ := AEpochs.split hr
    exact ⟨v, ⟨u, hu, h1⟩, h2⟩

/-- Weakening the epoch count by one: `m + 1` epochs from `s` to `t` yield `m` epochs
from the same `s` to the same `t`. -/
theorem AEpochs.pred {σ : ℕ → ASt n C} {ev : ℕ → Ev n P} :
    ∀ {m s t : ℕ}, AEpochs σ ev (m + 1) s t → AEpochs σ ev m s t
  | 0, _, _, ⟨_, hu, hr⟩ => hu.1.trans hr
  | _ + 1, _, _, ⟨u, hu, hr⟩ => ⟨u, hu, AEpochs.pred hr⟩

/-- Weakening the epoch count: if `m ≤ m'` and the interval from `s` to `t` contains
`m'` epochs, it also contains `m` epochs. -/
theorem AEpochs.mono {σ : ℕ → ASt n C} {ev : ℕ → Ev n P} {m m' s t : ℕ} (hm : m ≤ m')
    (h : AEpochs σ ev m' s t) : AEpochs σ ev m s t := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- Epochs only run forward in time: `AEpochs σ ev m s t` implies `s ≤ t`. -/
theorem AEpochs.le {σ : ℕ → ASt n C} {ev : ℕ → Ev n P} {m s t : ℕ} (h : AEpochs σ ev m s t) :
    s ≤ t := h.mono (Nat.zero_le _)

/-! ## A run that a phase takes over at the time `d` -/

/-- From a quiet time `d` on, a run with good colours is a run of the phase `R'`. -/
theorem takeover {Pre Post : Cfg} {R : Rule C} {R' : Rule D} {a' b' : D} {K : ℕ}
    (hS : Spec R' a' b' K Pre Post) (hn : 3 ≤ n) (g : C → D) (f : Fin n → Frame) (p : C → Prop)
    (ho : ∀ s : ASt n C, Good p s → ∀ i, p (out R (f i) s i).1 ∧
      out R' (f i) (s.map g) i = (g (out R (f i) s i).1, (out R (f i) s i).2))
    (s₀ : ASt n C) (ev : ℕ → Ev n P) (d : ℕ) (hg : Good p (arun R f s₀ ev d))
    (hq : Quiet a' ((arun R f s₀ ev d).map g)) (hpre : Pre n (arun R f s₀ ev d).pos) :
    (∀ t, d ≤ t → Good p (arun R f s₀ ev t)) ∧
    (∀ t, d ≤ t → ∀ i, g ((arun R f s₀ ev t).col i) = b' →
      (∀ j, SeesOpaque (arun R f s₀ ev t).pos i j → g ((arun R f s₀ ev t).col j) = b') →
      Quiet b' ((arun R f s₀ ev t).map g) ∧ Post n (arun R f s₀ ev t).pos) ∧
    (∀ s T, d ≤ s → AEpochs (arun R f s₀ ev) ev K s T →
      ∀ i, g ((arun R f s₀ ev T).col i) = b') := by
  have key := arun_map g R R' f p ho _ hg (fun k => ev (d + k))
  have hst : ∀ t, d ≤ t → arun R f s₀ ev t =
      arun R f (arun R f s₀ ev d) (fun k => ev (d + k)) (t - d) := fun t ht => by
    rw [← arun_add, Nat.add_sub_cancel' ht]
  have hmap : ∀ t, d ≤ t → (arun R f s₀ ev t).map g =
      arun R' f ((arun R f s₀ ev d).map g) (fun k => ev (d + k)) (t - d) := fun t ht => by
    rw [hst t ht]; exact (key _).2
  refine ⟨fun t ht => by rw [hst t ht]; exact (key _).1, fun t ht i hi hv => ?_,
    fun s T hs hE i => ?_⟩
  · have := hS.exit n hn f _ (fun k => ev (d + k)) hq hpre (t - d) i
      (by rw [← hmap t ht]; exact hi) (by rw [← hmap t ht]; exact hv)
    rw [← hmap t ht] at this
    exact this
  · have hT : d ≤ T := hs.trans hE.le
    have := hS.reach n hn f _ (fun k => ev (d + k)) hq hpre (s - d) (T - d)
      (hE.transfer d (fun t ht _ => ⟨by simp only [Nat.add_sub_cancel' ht], fun i => ?_⟩) hs) i
    · rw [← hmap T hT] at this
      exact this
    · rw [← hmap t ht]
      exact ⟨fun h => APh.map_idle.mpr h, fun y h => APh.map_move.mpr h⟩

/-! ## Sequential composition -/

/-- The colours of the second phase, with the last colour of the first one read as its first. -/
def toSnd (a₂ : D) : C ⊕ D → D
  | .inl _ => a₂
  | .inr d => d

/-- The colours of the first phase. -/
def toFst (a₁ : C) : C ⊕ D → C
  | .inl c => c
  | .inr _ => a₁

/-- The colours of the second part of a composed run. -/
def Snd (b₁ : C) (x : C ⊕ D) : Prop := x = .inl b₁ ∨ ∃ d, x = .inr d

open Classical in
/-- First `R₁`; a robot that has finished it and sees only finished robots, or robots of the second
phase, follows `R₂`. -/
def compRule (R₁ : Rule C) (R₂ : Rule D) (a₁ b₁ : C) (a₂ : D) : Rule (C ⊕ D)
  | .inl c, V =>
    if c = b₁ ∧ ∀ x ∈ V, Snd b₁ x.2 then
      let o := R₂ a₂ (V.image fun x => (x.1, toSnd a₂ x.2))
      (.inr o.1, o.2)
    else
      let o := R₁ c (V.image fun x => (x.1, toFst a₁ x.2))
      (.inl o.1, o.2)
  | .inr d, V =>
    let o := R₂ d (V.image fun x => (x.1, toSnd a₂ x.2))
    (.inr o.1, o.2)

/-- Robot `j` appears in the view of robot `i` as `(loc f (pos j - pos i), col j)` when
`j = i` or `j` is visibly seen by `i` (`SeesOpaque pos i j`). -/
theorem self_mem_lview (f : Frame) (pos : Config n) (col : Fin n → C) (i j : Fin n)
    (h : j = i ∨ SeesOpaque pos i j) : (loc f (pos j - pos i), col j) ∈ lview f pos col i := by
  classical
  exact Finset.mem_image.mpr ⟨j, by simpa using h, rfl⟩

/-- If `q` holds of every robot's colour `col j`, then it holds of the colour `x.2` of
every entry `x` in the view of robot `i`. -/
theorem forall_lview {q : C → Prop} (f : Frame) (pos : Config n) (col : Fin n → C) (i : Fin n)
    (h : ∀ j, q (col j)) : ∀ x ∈ lview f pos col i, q x.2 := by
  classical
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact h j

/-- **Phases compose.** -/
theorem Solvable.comp {Pre Mid Post : Cfg} (h₁ : Solvable Pre Mid) (h₂ : Solvable Mid Post) :
    Solvable Pre Post := by
  classical
  obtain ⟨C, _, R₁, a₁, b₁, K₁, S₁⟩ := h₁
  obtain ⟨D, _, R₂, a₂, b₂, K₂, S₂⟩ := h₂
  let R := compRule R₁ R₂ a₁ b₁ a₂
  -- the first part of a run
  have first : ∀ n, 3 ≤ n → ∀ (f : Fin n → Frame) (s₀ : ASt n (C ⊕ D)) (ev : ℕ → Ev n P),
      Quiet (.inl a₁) s₀ → Pre n s₀.pos → ∃ s₁ : ASt n C, Quiet a₁ s₁ ∧ Pre n s₁.pos ∧
        ∀ t, (∀ u < t, ¬ ∀ i, (arun R₁ f s₁ ev u).col i = b₁) →
          arun R f s₀ ev t = (arun R₁ f s₁ ev t).map Sum.inl := by
    intro n hn f s₀ ev hq hpre
    let s₁ : ASt n C := s₀.map (toFst a₁)
    have hs₁ : s₁.map Sum.inl = s₀ := by
      rcases s₀ with ⟨pos, col, ph⟩
      simp only [s₁, ASt.map, ASt.mk.injEq, true_and]
      constructor
      · funext i
        have := (hq i).1
        simp only at this
        simp [this, toFst]
      · funext i
        rcases (hq i).2 with h | h | h <;> simp only at h <;> simp [h, APh.map, toFst]
    have hq₁ : Quiet a₁ s₁ := fun i => by
      refine ⟨by simp [s₁, ASt.map, (hq i).1, toFst], ?_⟩
      rcases (hq i).2 with h | h | h
      · exact Or.inl (by simp [s₁, ASt.map, h, APh.map])
      · exact Or.inr (Or.inl (by simp [s₁, ASt.map, h, APh.map, toFst]))
      · exact Or.inr (Or.inr (by simp [s₁, ASt.map, h, APh.map]))
    refine ⟨s₁, hq₁, hpre, fun t => ?_⟩
    induction t with
    | zero => exact fun _ => hs₁.symm
    | succ t ih =>
      intro hu
      change (arun R f s₀ ev t).next R f (ev t) = ((arun R₁ f s₁ ev t).next R₁ f (ev t)).map Sum.inl
      rw [ih fun u hut => hu u (by omega)]
      refine map_next _ _ _ _ _ _ fun i _ _ => ?_
      set s := arun R₁ f s₁ ev t with hs
      have hV : (lview (f i) s.pos (Sum.inl ∘ s.col : Fin n → C ⊕ D) i).image
          (fun x => (x.1, toFst a₁ x.2)) = lview (f i) s.pos s.col i := by
        rw [← lview_map (toFst a₁)]
        rfl
      have hno : ¬ (s.col i = b₁ ∧
          ∀ x ∈ lview (f i) s.pos (Sum.inl ∘ s.col : Fin n → C ⊕ D) i, Snd b₁ x.2) := by
        rintro ⟨hi, hv⟩
        refine hu t (Nat.lt_succ_self t) fun j => ((S₁.exit n hn f s₁ ev hq₁ hpre t i hi
          fun j hj => ?_).1 j).1
        rcases hv _ (self_mem_lview (f i) s.pos (Sum.inl ∘ s.col) i j (Or.inr hj)) with h | ⟨d, h⟩
        · exact Sum.inl.inj h
        · cases h
      change compRule R₁ R₂ a₁ b₁ a₂ (Sum.inl (s.col i))
        (lview (f i) s.pos (Sum.inl ∘ s.col) i) = _
      simp only [compRule]
      rw [ite_eq_right hno, hV]
      rfl
  -- the second part of a run
  have second : ∀ {n : ℕ} (f : Fin n → Frame) (s : ASt n (C ⊕ D)), Good (Snd b₁) s → ∀ i,
      Snd b₁ (out R (f i) s i).1 ∧ out R₂ (f i) (s.map (toSnd a₂)) i =
        (toSnd a₂ (out R (f i) s i).1, (out R (f i) s i).2) := by
    intro n f s hg i
    have hV : lview (f i) s.pos (toSnd a₂ ∘ s.col) i =
        (lview (f i) s.pos s.col i).image (fun x => (x.1, toSnd a₂ x.2)) := lview_map _ _ _ _ _
    have hv : ∀ x ∈ lview (f i) s.pos s.col i, Snd b₁ x.2 := by
      exact forall_lview (f i) s.pos s.col i fun j => (hg j).1
    have hR : out R (f i) s i = (.inr (R₂ (toSnd a₂ (s.col i))
        ((lview (f i) s.pos s.col i).image (fun x => (x.1, toSnd a₂ x.2)))).1,
        (R₂ (toSnd a₂ (s.col i))
        ((lview (f i) s.pos s.col i).image (fun x => (x.1, toSnd a₂ x.2)))).2) := by
      change compRule R₁ R₂ a₁ b₁ a₂ (s.col i) _ = _
      rcases (hg i).1 with h | ⟨d, h⟩
      · rw [h]
        exact ite_eq_left ⟨rfl, hv⟩
      · rw [h]; rfl
    rw [hR]
    refine ⟨Or.inr ⟨_, rfl⟩, ?_⟩
    change R₂ (toSnd a₂ (s.col i)) (lview (f i) s.pos (toSnd a₂ ∘ s.col) i) = _
    rw [hV]
    rfl
  -- the hand-over
  have hand : ∀ n, 3 ≤ n → ∀ (f : Fin n → Frame) (s₀ : ASt n (C ⊕ D)) (ev : ℕ → Ev n P),
      Quiet (.inl a₁) s₀ → Pre n s₀.pos → ∀ t,
      ((∀ i, ∃ c, (arun R f s₀ ev t).col i = .inl c) ∧
        ∀ s, ¬ AEpochs (arun R f s₀ ev) ev K₁ s t) ∨
      ∃ d ≤ t, Good (Snd b₁) (arun R f s₀ ev d) ∧
        Quiet a₂ ((arun R f s₀ ev d).map (toSnd a₂)) ∧ Mid n (arun R f s₀ ev d).pos := by
    intro n hn f s₀ ev hq hpre t
    obtain ⟨s₁, hq₁, hpre₁, hrun⟩ := first n hn f s₀ ev hq hpre
    by_cases hex : ∃ d ≤ t, ∀ i, (arun R₁ f s₁ ev d).col i = b₁
    · right
      have hex' : ∃ d, ∀ i, (arun R₁ f s₁ ev d).col i = b₁ := hex.imp fun _ h => h.2
      obtain ⟨d', hd', hall'⟩ := hex
      refine ⟨Nat.find hex', (Nat.find_min' hex' hall').trans hd', ?_⟩
      have hall := Nat.find_spec hex'
      have heq := hrun (Nat.find hex') fun u hu => Nat.find_min hex' hu
      obtain ⟨hQ, hM⟩ := S₁.exit n hn f s₁ ev hq₁ hpre₁ _ ⟨0, by omega⟩ (hall _) fun j _ => hall j
      rw [heq]
      refine ⟨fun i => ⟨Or.inl (congrArg Sum.inl (hall i)), fun c y hc => ?_⟩, fun i => ⟨rfl, ?_⟩,
        hM⟩
      · rcases (hQ i).2 with h | h | h <;> simp only [ASt.map, h, APh.map] at hc <;> cases hc
        exact Or.inl rfl
      · rcases (hQ i).2 with h | h | h
        · exact Or.inl (by simp [ASt.map, h, APh.map])
        · exact Or.inr (Or.inl (by simp [ASt.map, h, APh.map, toSnd]))
        · exact Or.inr (Or.inr (by simp [ASt.map, h, APh.map]))
    · left
      push Not at hex
      have heq : ∀ u ≤ t, arun R f s₀ ev u = (arun R₁ f s₁ ev u).map Sum.inl := fun u hu =>
        hrun u fun v hv h => by
          obtain ⟨i, hi⟩ := hex v (by omega)
          exact hi (h i)
      refine ⟨fun i => ⟨_, by rw [heq t le_rfl]; rfl⟩, fun s hE => ?_⟩
      obtain ⟨i, hi⟩ := hex t le_rfl
      refine hi (S₁.reach n hn f s₁ ev hq₁ hpre₁ s t ?_ i)
      refine hE.transfer (σ' := arun R₁ f s₁ ev) (ev' := ev) 0 (fun u _ hu => ⟨rfl, fun j => ?_⟩)
        (Nat.zero_le s)
      rw [heq u hu.le]
      exact ⟨fun h => APh.map_idle.mp h, fun y h => APh.map_move.mp h⟩
  refine ⟨C ⊕ D, inferInstance, R, .inl a₁, .inr b₂, K₁ + K₂, ⟨by simp, fun V => ?_, ?_, ?_⟩⟩
  · change ((.inr (R₂ b₂ _).1, (R₂ b₂ _).2) : (C ⊕ D) × P) = _
    rw [S₂.stay]
  · intro n hn f s₀ ev hq hpre t i hi hv
    rcases hand n hn f s₀ ev hq hpre t with ⟨h, _⟩ | ⟨d, hd, hg, hQ, hM⟩
    · obtain ⟨c, hc⟩ := h i
      rw [hc] at hi
      cases hi
    · obtain ⟨hG, hE, _⟩ := takeover S₂ hn (toSnd a₂) f (Snd b₁) (second f) s₀ ev d hg hQ hM
      obtain ⟨hq', hp'⟩ := hE t hd i (by rw [hi]; rfl) fun j hj => by rw [hv j hj]; rfl
      have back : ∀ x : C ⊕ D, Snd b₁ x → toSnd a₂ x = b₂ → x = .inr b₂ := by
        rintro x (rfl | ⟨d, rfl⟩) hx
        · exact absurd hx S₂.ne
        · exact congrArg Sum.inr hx
      refine ⟨fun j => ⟨back _ (hG t hd j).1 (hq' j).1, ?_⟩, hp'⟩
      have hj := (hq' j).2
      cases hph : (arun R f s₀ ev t).ph j with
      | idle => exact Or.inl rfl
      | pend c y =>
        simp only [ASt.map, hph, APh.map, reduceCtorEq, APh.pend.injEq, false_or, or_false] at hj
        exact Or.inr (Or.inl (by rw [back c ((hG t hd j).2 c y hph) hj.1, hj.2]))
      | move y =>
        simp only [ASt.map, hph, APh.map, reduceCtorEq, false_or, APh.move.injEq] at hj
        exact Or.inr (Or.inr (by rw [hj]))
  · intro n hn f s₀ ev hq hpre s T hE i
    obtain ⟨u, hE₁, hE₂⟩ := hE.split
    rcases hand n hn f s₀ ev hq hpre u with ⟨_, h⟩ | ⟨d, hd, hg, hQ, hM⟩
    · exact absurd hE₁ (h s)
    · obtain ⟨hG, _, hR⟩ := takeover S₂ hn (toSnd a₂) f (Snd b₁) (second f) s₀ ev d hg hQ hM
      have hx := hR u T hd hE₂ i
      rcases (hG T (hd.trans hE₂.le) i).1 with h | ⟨e, h⟩
      · rw [h] at hx; exact absurd hx S₂.ne
      · rw [h] at hx ⊢; exact congrArg Sum.inr hx

/-- A phase may ask for more and give less. -/
theorem Solvable.mono {Pre Pre' Post Post' : Cfg} (h : Solvable Pre Post)
    (h₁ : ∀ n, 3 ≤ n → ∀ c, Pre' n c → Pre n c) (h₂ : ∀ n, 3 ≤ n → ∀ c, Post n c → Post' n c) :
    Solvable Pre' Post' := by
  obtain ⟨C, i, R, a, b, K, S⟩ := h
  exact ⟨C, i, R, a, b, K, S.ne, S.stay,
    fun n hn f s₀ ev hq hp t i hi hv =>
      (S.exit n hn f s₀ ev hq (h₁ n hn _ hp) t i hi hv).imp_right (h₂ n hn _),
    fun n hn f s₀ ev hq hp => S.reach n hn f s₀ ev hq (h₁ n hn _ hp)⟩

/-! ## Branching on what every robot sees -/

theorem glo_zero (f : Frame) : glo f 0 = 0 := by
  ext k
  simp [glo]

/-- What one event does to one robot. -/
theorem next_robot (R : Rule C) (f : Fin n → Frame) (s : ASt n C) (e : Ev n P) (i : Fin n) :
    ((s.next R f e).col i = s.col i ∧ (s.next R f e).ph i = s.ph i ∧
      ((s.next R f e).pos i = s.pos i ∨
        ∃ y, s.ph i = .move y ∧ (s.next R f e).pos i ∈ segment ℝ (s.pos i) y)) ∨
    (e = .look i ∧ s.ph i = .idle ∧ (s.next R f e).col i = s.col i ∧
      (s.next R f e).pos i = s.pos i ∧ (s.next R f e).ph i =
        .pend (out R (f i) s i).1 (s.pos i + glo (f i) (out R (f i) s i).2)) ∨
    (∃ c y, s.ph i = .pend c y ∧ (s.next R f e).col i = c ∧ (s.next R f e).pos i = s.pos i ∧
      (s.next R f e).ph i = .move y) ∨
    (∃ y, s.ph i = .move y ∧ (s.next R f e).col i = s.col i ∧ (s.next R f e).pos i = y ∧
      (s.next R f e).ph i = .idle) := by
  classical
  cases e with
  | idle => exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  | look j =>
    cases hp : s.ph j with
    | idle =>
      by_cases hj : i = j
      · subst hj
        exact Or.inr (Or.inl ⟨rfl, hp, by simp [ASt.next, hp], by simp [ASt.next, hp],
          by simp [ASt.next, hp]⟩)
      · exact Or.inl (by simp [ASt.next, hp, hj])
    | _ => exact Or.inl (by simp [ASt.next, hp])
  | compute j =>
    cases hp : s.ph j with
    | pend c y =>
      by_cases hj : i = j
      · subst hj
        exact Or.inr (Or.inr (Or.inl ⟨c, y, hp, by simp [ASt.next, hp], by simp [ASt.next, hp],
          by simp [ASt.next, hp]⟩))
      · exact Or.inl (by simp [ASt.next, hp, hj])
    | _ => exact Or.inl (by simp [ASt.next, hp])
  | progress j q =>
    cases hp : s.ph j with
    | move y =>
      by_cases hq : q ∈ segment ℝ (s.pos j) y
      · by_cases hj : i = j
        · subst hj
          exact Or.inl ⟨by simp [ASt.next, hp, hq], by simp [ASt.next, hp, hq],
            Or.inr ⟨y, hp, by simp [ASt.next, hp, hq]⟩⟩
        · exact Or.inl (by simp [ASt.next, hp, hj, hq])
      · exact Or.inl (by simp [ASt.next, hp, hq])
    | _ => exact Or.inl (by simp [ASt.next, hp])
  | arrive j =>
    cases hp : s.ph j with
    | move y =>
      by_cases hj : i = j
      · subst hj
        exact Or.inr (Or.inr (Or.inr ⟨y, hp, by simp [ASt.next, hp], by simp [ASt.next, hp],
          by simp [ASt.next, hp]⟩))
      · exact Or.inl (by simp [ASt.next, hp, hj])
    | _ => exact Or.inl (by simp [ASt.next, hp])

/-- After one epoch no robot shows `ini`, if the rule never answers `ini`. -/
theorem gone {R : Rule C} {ini : C} (hR : ∀ x V, (R x V).1 ≠ ini) (f : Fin n → Frame)
    (s₀ : ASt n C) (ev : ℕ → Ev n P) {s u : ℕ} (h : AEpoch (arun R f s₀ ev) ev s u) (i : Fin n) :
    (arun R f s₀ ev u).col i ≠ ini := by
  obtain ⟨a, b, -, hab, hbu, ⟨hea, hpa⟩, -, y, hpb⟩ := h.2 i
  have J : ∀ t, a + 1 ≤ t → (∀ c y, (arun R f s₀ ev t).ph i = .pend c y → c ≠ ini) ∧
      ((arun R f s₀ ev t).col i = ini → ∃ c y, (arun R f s₀ ev t).ph i = .pend c y) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have hp : (arun R f s₀ ev (a + 1)).ph i = .pend (out R (f i) (arun R f s₀ ev a) i).1
          ((arun R f s₀ ev a).pos i + glo (f i) (out R (f i) (arun R f s₀ ev a) i).2) := by
        simp [arun, hea, ASt.next, hpa]
      rw [hp]
      refine ⟨fun c y hc => ?_, fun _ => ⟨_, _, rfl⟩⟩
      cases hc
      exact hR _ _
    | succ t _ ih =>
      change (∀ c y, ((arun R f s₀ ev t).next R f (ev t)).ph i = _ → _) ∧
        (((arun R f s₀ ev t).next R f (ev t)).col i = _ →
          ∃ c y, ((arun R f s₀ ev t).next R f (ev t)).ph i = _)
      rcases next_robot R f (arun R f s₀ ev t) (ev t) i with ⟨h1, h2, _⟩ | ⟨_, _, _, _, h2⟩ |
        ⟨c, y, h0, h1, _, h2⟩ | ⟨y, h0, h1, _, h2⟩
      · rw [h1, h2]; exact ih
      · rw [h2]
        refine ⟨fun c y hc => ?_, fun _ => ⟨_, _, rfl⟩⟩
        cases hc
        exact hR _ _
      · rw [h1, h2]
        exact ⟨fun c y hc => (by cases hc), fun hc => absurd hc (ih.1 c y h0)⟩
      · rw [h1, h2]
        refine ⟨fun c y hc => (by cases hc), fun hc => ?_⟩
        obtain ⟨c, z, hz⟩ := ih.2 hc
        rw [h0] at hz
        cases hz
  have hab' : a + 1 ≤ b := by
    rcases Nat.lt_or_ge a b with h | h
    · exact h
    · have : a = b := le_antisymm hab h
      subst this
      rw [hpa] at hpb
      cases hpb
  have G : ∀ t, b ≤ t → (∀ c y, (arun R f s₀ ev t).ph i = .pend c y → c ≠ ini) ∧
      (arun R f s₀ ev t).col i ≠ ini := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine ⟨(J b hab').1, fun hc => ?_⟩
      obtain ⟨c, z, hz⟩ := (J b hab').2 hc
      rw [hpb] at hz
      cases hz
    | succ t _ ih =>
      change (∀ c y, ((arun R f s₀ ev t).next R f (ev t)).ph i = _ → _) ∧
        ((arun R f s₀ ev t).next R f (ev t)).col i ≠ _
      rcases next_robot R f (arun R f s₀ ev t) (ev t) i with ⟨h1, h2, _⟩ | ⟨_, _, h1, _, h2⟩ |
        ⟨c, y, h0, h1, _, h2⟩ | ⟨y, h0, h1, _, h2⟩
      · rw [h1, h2]; exact ih
      · rw [h1, h2]
        refine ⟨fun c y hc => ?_, ih.2⟩
        cases hc
        exact hR _ _
      · rw [h1, h2]
        exact ⟨fun c y hc => (by cases hc), ih.1 c y h0⟩
      · rw [h1, h2]
        exact ⟨fun c y hc => (by cases hc), ih.2⟩
  exact (G u hbu.le).2

/-- One branch: from the quiet colour `ini` every robot tags itself with the first colour of the
phase `S`, waits until no robot shows `ini`, and then follows `S`. -/
theorem branch_core {E : Type} {R : Rule E} {R₁ : Rule C} {a b : C} {K : ℕ} {Pre Post : Cfg}
    (S : Spec R₁ a b K Pre Post) (ini : E) (enc : C → E) (dec : E → C)
    (hde : ∀ c, dec (enc c) = c) (hne : ∀ c, enc c ≠ ini) (hR : ∀ x V, (R x V).1 ≠ ini)
    (hrun : ∀ c (V : Finset (P × E)) (W : Finset (P × C)), (∀ x ∈ V, ∃ c, x.2 = enc c) →
      (∀ y, y ∈ W ↔ ∃ x ∈ V, (x.1, dec x.2) = y) →
      R (enc c) V = (enc (R₁ c W).1, (R₁ c W).2))
    (hwait : ∀ V : Finset (P × E), (∃ x ∈ V, x.2 = ini) → R (enc a) V = (enc a, 0))
    (hn : 3 ≤ n) (f : Fin n → Frame) (s₀ : ASt n E) (ev : ℕ → Ev n P) (hq : Quiet ini s₀)
    (hpre : Pre n s₀.pos) (hvis : ∀ i j, j = i ∨ SeesOpaque s₀.pos i j)
    (hini : ∀ i col, R ini (lview (f i) s₀.pos col i) = (enc a, 0)) :
    (∀ t i, (arun R f s₀ ev t).col i = enc b →
      (∀ j, SeesOpaque (arun R f s₀ ev t).pos i j → (arun R f s₀ ev t).col j = enc b) →
      Quiet (enc b) (arun R f s₀ ev t) ∧ Post n (arun R f s₀ ev t).pos) ∧
    ∀ s T, AEpochs (arun R f s₀ ev) ev (K + 1) s T → ∀ i, (arun R f s₀ ev T).col i = enc b := by
  classical
  let Inv : ASt n E → Prop := fun s => s.pos = s₀.pos ∧ ∀ i, (s.col i = ini ∨ s.col i = enc a) ∧
    (s.ph i = .idle ∨ (s.col i = ini ∧ s.ph i = .pend ini (s₀.pos i)) ∨
      s.ph i = .pend (enc a) (s₀.pos i) ∨ s.ph i = .move (s₀.pos i))
  have step : ∀ s, Inv s → (∃ j, s.col j = ini) → ∀ e, Inv (s.next R f e) := by
    rintro s ⟨hpos, hs⟩ ⟨j, hj⟩ e
    have hout : ∀ i, out R (f i) s i = (enc a, 0) := by
      intro i
      unfold out
      rcases (hs i).1 with h | h
      · rw [h, hpos]; exact hini i _
      · rw [h]
        exact hwait _ ⟨_, self_mem_lview (f i) s.pos s.col i j (by rw [hpos]; exact hvis i j), hj⟩
    have hp : ∀ i, (s.next R f e).pos i = s₀.pos i := by
      intro i
      rcases next_robot R f s e i with ⟨_, _, h | ⟨y, h0, h⟩⟩ | ⟨_, _, _, h, _⟩ |
        ⟨c, y, _, _, h, _⟩ | ⟨y, h0, _, h, _⟩
      · rw [h, hpos]
      · rcases (hs i).2 with h' | ⟨_, h'⟩ | h' | h' <;> rw [h'] at h0 <;> cases h0
        rw [hpos, segment_same] at h
        exact h
      · rw [h, hpos]
      · rw [h, hpos]
      · rcases (hs i).2 with h' | ⟨_, h'⟩ | h' | h' <;> rw [h'] at h0 <;> cases h0
        exact h
    refine ⟨funext hp, fun i => ?_⟩
    rcases next_robot R f s e i with ⟨h1, h2, _⟩ | ⟨_, _, h1, _, h2⟩ |
      ⟨c, y, h0, h1, _, h2⟩ | ⟨y, h0, h1, _, h2⟩
    · rw [h1, h2]; exact hs i
    · rw [h1, h2, hout i]
      exact ⟨(hs i).1, Or.inr (Or.inr (Or.inl (by simp [glo_zero, hpos])))⟩
    · rw [h1, h2]
      rcases (hs i).2 with h' | ⟨_, h'⟩ | h' | h' <;> rw [h'] at h0 <;> cases h0
      · exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨Or.inr rfl, Or.inr (Or.inr (Or.inr rfl))⟩
    · rw [h1, h2]
      exact ⟨(hs i).1, Or.inl rfl⟩
  have stage : ∀ t, Inv (arun R f s₀ ev t) ∨
      ∃ d ≤ t, Inv (arun R f s₀ ev d) ∧ ∀ i, (arun R f s₀ ev d).col i ≠ ini := by
    intro t
    induction t with
    | zero =>
      refine Or.inl ⟨rfl, fun i => ⟨Or.inl (hq i).1, ?_⟩⟩
      rcases (hq i).2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨(hq i).1, h⟩)
      · exact Or.inr (Or.inr (Or.inr h))
    | succ t ih =>
      rcases ih with h | ⟨d, hd, h⟩
      · by_cases hex : ∃ j, (arun R f s₀ ev t).col j = ini
        · exact Or.inl (step _ h hex _)
        · exact Or.inr ⟨t, t.le_succ, h, fun i hi => hex ⟨i, hi⟩⟩
      · exact Or.inr ⟨d, hd.trans t.le_succ, h⟩
  have ho : ∀ s : ASt n E, Good (fun x => ∃ c, x = enc c) s → ∀ i,
      (∃ c, (out R (f i) s i).1 = enc c) ∧
      out R₁ (f i) (s.map dec) i = (dec (out R (f i) s i).1, (out R (f i) s i).2) := by
    intro s hg i
    obtain ⟨c, hc⟩ := (hg i).1
    have hr := hrun c (lview (f i) s.pos s.col i) (lview (f i) s.pos (dec ∘ s.col) i)
      (forall_lview (q := fun x => ∃ c, x = enc c) (f i) s.pos s.col i fun j => (hg j).1)
      (fun y => by rw [lview_map, Finset.mem_image])
    have hr' := (show out R (f i) s i = R (enc c) (lview (f i) s.pos s.col i) by
      unfold out; rw [hc]).trans hr
    rw [hr']
    refine ⟨⟨_, rfl⟩, ?_⟩
    simp only [hde]
    unfold out
    change R₁ (dec (s.col i)) (lview (f i) s.pos (dec ∘ s.col) i) = _
    rw [hc, hde]
  have take := fun (d : ℕ) (h : Inv (arun R f s₀ ev d))
      (h' : ∀ i, (arun R f s₀ ev d).col i ≠ ini) =>
    takeover S hn dec f (fun x => ∃ c, x = enc c) ho s₀ ev d
      (fun i => ⟨⟨a, ((h.2 i).1.resolve_left (h' i))⟩, fun c y hc => by
        rcases (h.2 i).2 with h1 | ⟨h1, _⟩ | h1 | h1
        · rw [h1] at hc; cases hc
        · exact absurd h1 (h' i)
        · rw [h1] at hc; cases hc; exact ⟨a, rfl⟩
        · rw [h1] at hc; cases hc⟩)
      (fun i => by
        refine ⟨by simp [ASt.map, (h.2 i).1.resolve_left (h' i), hde], ?_⟩
        have hp : (arun R f s₀ ev d).pos i = s₀.pos i := congrFun h.1 i
        rcases (h.2 i).2 with h1 | ⟨h1, _⟩ | h1 | h1
        · exact Or.inl (by simp [ASt.map, h1, APh.map])
        · exact absurd h1 (h' i)
        · exact Or.inr (Or.inl (by simp [ASt.map, h1, APh.map, hde, hp]))
        · exact Or.inr (Or.inr (by simp [ASt.map, h1, APh.map, hp])))
      (by rw [h.1]; exact hpre)
  have back : ∀ x : E, (∃ c, x = enc c) → dec x = b → x = enc b := by
    rintro x ⟨c, rfl⟩ h
    rw [hde] at h
    rw [h]
  constructor
  · intro t i hi hv
    rcases stage t with h | ⟨d, hd, h, h'⟩
    · rcases (h.2 i).1 with h1 | h1
      · exact absurd (hi.symm.trans h1) (hne b)
      · have := congrArg dec (hi.symm.trans h1)
        rw [hde, hde] at this
        exact absurd this.symm S.ne
    · obtain ⟨hG, hE, _⟩ := take d h h'
      obtain ⟨hq', hp'⟩ := hE t hd i (by rw [hi, hde]) fun j hj => by rw [hv j hj, hde]
      refine ⟨fun j => ⟨back _ (hG t hd j).1 (hq' j).1, ?_⟩, hp'⟩
      have hj := (hq' j).2
      cases hph : (arun R f s₀ ev t).ph j with
      | idle => exact Or.inl rfl
      | pend c y =>
        simp only [ASt.map, hph, APh.map, reduceCtorEq, APh.pend.injEq, false_or, or_false] at hj
        exact Or.inr (Or.inl (by rw [back c ((hG t hd j).2 c y hph) hj.1, hj.2]))
      | move y =>
        simp only [ASt.map, hph, APh.map, reduceCtorEq, false_or, APh.move.injEq] at hj
        exact Or.inr (Or.inr (by rw [hj]))
  · intro s T hE i
    obtain ⟨u, hu, hr⟩ := hE
    have hgone := gone hR f s₀ ev hu
    obtain ⟨d, hd, h, h'⟩ : ∃ d ≤ u, Inv (arun R f s₀ ev d) ∧
        ∀ i, (arun R f s₀ ev d).col i ≠ ini := by
      rcases stage u with h | h
      · exact ⟨u, le_rfl, h, hgone⟩
      · exact h
    obtain ⟨hG, _, hR'⟩ := take d h h'
    exact back _ (hG T (hd.trans hr.le) i).1 (hR' u T hd hr i)

/-- The colours of a branching solver: undecided, finished, or a colour of one of the branches. -/
inductive BC (C D : Type) where
  | ini | fin
  | fst (c : C)
  | snd (d : D)
  deriving Fintype

/-- Read a colour in the first branch. -/
def BC.toC (b : C) : BC C D → C
  | .fst c => c
  | _ => b

/-- Read a colour in the second branch. -/
def BC.toD (b : D) : BC C D → D
  | .snd d => d
  | _ => b

open Classical in
/-- Show a colour of the first branch; its last colour is `fin`. -/
def BC.ofC (b c : C) : BC C D := if c = b then .fin else .fst c

open Classical in
/-- Show a colour of the second branch; its last colour is `fin`. -/
def BC.ofD (b d : D) : BC C D := if d = b then .fin else .snd d

open Classical in
/-- An undecided robot evaluates `cl` on what it sees and tags itself; a tagged robot waits while it
sees an undecided one, and then follows the rule of its branch. -/
def branchRule (cl : Finset P → Prop) (R₁ : Rule C) (R₂ : Rule D) (a₁ b₁ : C) (a₂ b₂ : D) :
    Rule (BC C D)
  | .ini, V => if cl (V.image Prod.fst) then (.ofC b₁ a₁, 0) else (.ofD b₂ a₂, 0)
  | .fin, _ => (.fin, 0)
  | .fst c, V => if ∃ x ∈ V, x.2 = .ini then (.fst c, 0) else
      let o := R₁ c (V.image fun x => (x.1, x.2.toC b₁))
      (.ofC b₁ o.1, o.2)
  | .snd d, V => if ∃ x ∈ V, x.2 = .ini then (.snd d, 0) else
      let o := R₂ d (V.image fun x => (x.1, x.2.toD b₂))
      (.ofD b₂ o.1, o.2)

open Classical in
/-- **Phases branch** on a property `cl` of the set of occupied points that no frame changes, if
every robot sees every robot. -/
theorem Solvable.branch (cl : Finset P → Prop)
    (hcl : ∀ (f : Frame) (o : P) (S : Finset P), cl (S.image fun x => loc f (x - o)) ↔ cl S)
    {Pre Post : Cfg} (hvis : ∀ n (c : Config n), Pre n c → ∀ i j, j = i ∨ SeesOpaque c i j)
    (h₁ : Solvable (fun n c => Pre n c ∧ cl (pts c)) Post)
    (h₂ : Solvable (fun n c => Pre n c ∧ ¬ cl (pts c)) Post) : Solvable Pre Post := by
  obtain ⟨C, _, R₁, a₁, b₁, K₁, S₁⟩ := h₁
  obtain ⟨D, _, R₂, a₂, b₂, K₂, S₂⟩ := h₂
  let R := branchRule cl R₁ R₂ a₁ b₁ a₂ b₂
  have hC : ∀ c, (BC.ofC b₁ c : BC C D) ≠ .ini := fun c => by unfold BC.ofC; split_ifs <;> simp
  have hD : ∀ d, (BC.ofD b₂ d : BC C D) ≠ .ini := fun d => by unfold BC.ofD; split_ifs <;> simp
  have hR : ∀ x V, (R x V).1 ≠ .ini := by
    intro x V
    cases x with
    | ini => simp only [R, branchRule]; split_ifs; exacts [hC _, hD _]
    | fin => simp [R, branchRule]
    | fst c => simp only [R, branchRule]; split_ifs; exacts [by simp, hC _]
    | snd d => simp only [R, branchRule]; split_ifs; exacts [by simp, hD _]
  have hsee : ∀ {n : ℕ} (c : Config n), Pre n c → ∀ (f : Frame) (col : Fin n → BC C D) i,
      (cl ((lview f c col i).image Prod.fst) ↔ cl (pts c)) := by
    intro n c hc f col i
    rw [← hcl f (c i) (pts c)]
    have : (lview f c col i).image Prod.fst = (pts c).image fun x => loc f (x - c i) := by
      ext y
      simp only [lview, pts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨j, _, rfl⟩, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨_, ⟨j, hvis n c hc i j, rfl⟩, rfl⟩
    rw [this]
  have core₁ := fun {n : ℕ} (hn : 3 ≤ n) (f : Fin n → Frame) (s₀ : ASt n (BC C D))
      (ev : ℕ → Ev n P) (hq : Quiet .ini s₀) (hp : Pre n s₀.pos) (hc : cl (pts s₀.pos)) =>
    branch_core (R := R) S₁ .ini (BC.ofC b₁) (BC.toC b₁)
      (fun c => by unfold BC.ofC; split_ifs with h; exacts [h.symm, rfl]) hC hR
      (fun c V W hV hW => by
        have hno : ¬ ∃ x ∈ V, x.2 = .ini := by
          rintro ⟨x, hx, h⟩
          obtain ⟨c, hc⟩ := hV x hx
          exact hC c (hc.symm.trans h)
        by_cases h : c = b₁
        · subst h
          rw [S₁.stay]
          simp [BC.ofC, R, branchRule]
        · have hW' : W = V.image fun x => (x.1, x.2.toC b₁) := by
            ext y; rw [hW, Finset.mem_image]
          have : (BC.ofC b₁ c : BC C D) = .fst c := by simp [BC.ofC, h]
          rw [this, hW']
          exact ite_eq_right hno)
      (fun V hV => by
        have : (BC.ofC b₁ a₁ : BC C D) = .fst a₁ := by simp [BC.ofC, S₁.ne]
        rw [this]
        exact ite_eq_left hV)
      hn f s₀ ev hq ⟨hp, hc⟩ (hvis n _ hp)
      (fun i col => ite_eq_left ((hsee _ hp (f i) col i).mpr hc))
  have core₂ := fun {n : ℕ} (hn : 3 ≤ n) (f : Fin n → Frame) (s₀ : ASt n (BC C D))
      (ev : ℕ → Ev n P) (hq : Quiet .ini s₀) (hp : Pre n s₀.pos) (hc : ¬ cl (pts s₀.pos)) =>
    branch_core (R := R) S₂ .ini (BC.ofD b₂) (BC.toD b₂)
      (fun c => by unfold BC.ofD; split_ifs with h; exacts [h.symm, rfl]) hD hR
      (fun c V W hV hW => by
        have hno : ¬ ∃ x ∈ V, x.2 = .ini := by
          rintro ⟨x, hx, h⟩
          obtain ⟨c, hc⟩ := hV x hx
          exact hD c (hc.symm.trans h)
        by_cases h : c = b₂
        · subst h
          rw [S₂.stay]
          simp [BC.ofD, R, branchRule]
        · have hW' : W = V.image fun x => (x.1, x.2.toD b₂) := by
            ext y; rw [hW, Finset.mem_image]
          have : (BC.ofD b₂ c : BC C D) = .snd c := by simp [BC.ofD, h]
          rw [this, hW']
          exact ite_eq_right hno)
      (fun V hV => by
        have : (BC.ofD b₂ a₂ : BC C D) = .snd a₂ := by simp [BC.ofD, S₂.ne]
        rw [this]
        exact ite_eq_left hV)
      hn f s₀ ev hq ⟨hp, hc⟩ (hvis n _ hp)
      (fun i col => ite_eq_right (mt (hsee _ hp (f i) col i).mp hc))
  have e₁ : (BC.ofC b₁ b₁ : BC C D) = .fin := by simp [BC.ofC]
  have e₂ : (BC.ofD b₂ b₂ : BC C D) = .fin := by simp [BC.ofD]
  refine ⟨BC C D, inferInstance, R, .ini, .fin, K₁ + K₂ + 1, ⟨by simp, fun V => rfl, ?_, ?_⟩⟩
  · intro n hn f s₀ ev hq hp
    by_cases hc : cl (pts s₀.pos)
    · have := (core₁ hn f s₀ ev hq hp hc).1
      rwa [e₁] at this
    · have := (core₂ hn f s₀ ev hq hp hc).1
      rwa [e₂] at this
  · intro n hn f s₀ ev hq hp s T hE
    have hlast : ∀ {k}, k ≤ K₁ + K₂ + 1 → ∃ s', AEpochs (arun R f s₀ ev) ev k s' T := by
      intro k hk
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
      rw [hm] at hE
      obtain ⟨u, _, h⟩ := hE.split
      exact ⟨u, h⟩
    by_cases hc : cl (pts s₀.pos)
    · obtain ⟨s', h⟩ := hlast (k := K₁ + 1) (by omega)
      have := (core₁ hn f s₀ ev hq hp hc).2 s' T h
      rwa [e₁] at this
    · obtain ⟨s', h⟩ := hlast (k := K₂ + 1) (by omega)
      have := (core₂ hn f s₀ ev hq hp hc).2 s' T h
      rwa [e₂] at this

end

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant
