module

public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoRule
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPairProgress

@[expose] public section

/-!
# [Bose2020Fat] Phase 2 for the repaired program: step and progress while the eyes decide

Hub task 6975 (piece of 6931).  The rule `phaseTwoRule` is our own (`BoseFat/TwoPhaseTwoRule`), not the
printed Algorithm 3; no survey row is booked here.

*Step.*  While the eyes decide nobody moves, so `Geo` is kept and only lights change: one event lets one
robot compute `Round.table` or take the light it holds.  Three events leave the invariant: the second
eye turns `move` (the walk starts), an eye turns `switchOff`, or the robot on the axis turns `switchOff`.

*Progress.*  Lights only advance.  No eye stays `terminal`, then nobody stays `interior`; then the next
column decides: with a robot on the axis both eyes turn `symmetry` and that robot `switchOff`; a
symmetric column gives two `failed` eyes, `ready` ends and two `move` eyes; otherwise the eye on the
side of the outermost unmatched robot turns `switchOff`.  Each contradicts `EyeInv`.

| Source | Lean declarations | Status |
| --- | --- | --- |
| lights of `Round.EyeInv` for both eyes at once (ours) | `Round.EyeLits` | DEFINED (our invariant) |
| obligation 4 of `TwoPhaseTwoRule` (ours; cf. Bose2020Fat Thm 6 pp.14-15) | `eyeStep` | PROVED (CONDITIONAL: `EyeLook`, the *Look* table, task 6972) |
| obligation 7 of `TwoPhaseTwoRule` (ours; cf. Bose2020Fat Thm 6 pp.14-15) | `eyeProgress` | PROVED (CONDITIONAL: `EyeLook`, the *Look* table, task 6972) |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-! ## The next column -/

private theorem clash {x a b : Fin 10} (h1 : x = a) (h2 : x = b) (h : a ≠ b := by decide) : False :=
  h (h1.symm.trans h2)

private theorem Round.Eyes.swap {n : ℕ} {R : Round n}
    {e f : Fin n} (h : R.Eyes e f) : R.Eyes f e :=
  h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩

private theorem Round.Eyes.only {n : ℕ} {R : Round n}
    {e f e' f' : Fin n} (h : R.Eyes e f) (h' : R.Eyes e' f') :
    (e' = e ∧ f' = f) ∨ (e' = f ∧ f' = e) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem Round.Geo.eyes {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (G : R.Geo F rule g) {e f : Fin n} (h : R.Eyes e f) :
    e ∈ R.D ∧ f ∈ R.D ∧ e ≠ f ∧ g.pos e 1 = R.X ∧ g.pos f 1 = R.X ∧
      R.p e 0 + R.p f 0 = 2 * R.L ∧ R.p e 0 ≠ R.L := by
  have h1 := G.below
  have h2 := G.mirror
  have hne : R.a ≠ R.b := fun he => by rw [← he] at h2; linarith
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨G.memA, G.memB, hne, G.eyeA, G.eyeB, h2, h1.ne⟩
  · exact ⟨G.memB, G.memA, hne.symm, G.eyeB, G.eyeA, by linarith, fun h => by linarith⟩

private theorem Round.Heavy.not_balanced {n : ℕ} {R : Round n}
    {e : Fin n} (h : R.Heavy e) : ¬ R.Balanced := fun hB => by
  obtain ⟨-, i, hi, -⟩ := h; exact hB.2 i hi

/-- Not both eyes are on the side of the outermost unmatched robot. -/
private theorem Round.Heavy.not_both {n : ℕ} {R : Round n}
    {e f : Fin n} (hm : R.p e 0 + R.p f 0 = 2 * R.L)
    (he : R.Heavy e) (hf : R.Heavy f) : False := by
  obtain ⟨-, i, hi, h1, h2⟩ := he
  obtain ⟨-, j, hj, h3, h4⟩ := hf
  have ha := le_antisymm (h4 i hi) (h2 j hj)
  have e1 : R.p f 0 - R.L = -(R.p e 0 - R.L) := by linarith
  rw [e1] at h3
  rcases abs_eq_abs.1 ha with h | h
  · rw [h] at h1; linarith
  · exact hi.2 j hj.1 (by linarith)

/-- The two ends of the next column. -/
private theorem Round.Geo.column {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (G : R.Geo F rule g) : ∃ r s, R.IsEnd r ∧ R.IsEnd s ∧
    (∀ j, R.Next j → R.p r 0 ≤ R.p j 0) ∧ ∀ j, R.Next j → R.p j 0 ≤ R.p s 0 := by
  obtain ⟨i, hi⟩ := G.exists_out
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => i ∉ R.D)
    (fun i => R.p i 1) ⟨i, by simpa using hi⟩
  have hN : R.Next m := ⟨by simpa using hm, fun j hj => hmin j (by simpa using hj)⟩
  have hne : (Finset.univ.filter fun i => R.Next i).Nonempty := ⟨m, by simpa using hN⟩
  obtain ⟨r, hr, hr'⟩ := Finset.exists_min_image _ (fun i => R.p i 0) hne
  obtain ⟨s, hs, hs'⟩ := Finset.exists_max_image _ (fun i => R.p i 0) hne
  have h1 : ∀ j, R.Next j → R.p r 0 ≤ R.p j 0 := fun j hj => hr' j (by simpa using hj)
  have h2 : ∀ j, R.Next j → R.p j 0 ≤ R.p s 0 := fun j hj => hs' j (by simpa using hj)
  exact ⟨r, s, ⟨by simpa using hr, Or.inr h1⟩, ⟨by simpa using hs, Or.inl h2⟩, h1, h2⟩

/-- If nobody is on the axis and the next column is not symmetric, one eye is chosen. -/
private theorem Round.Geo.exists_heavy {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (G : R.Geo F rule g) (hA : ¬ R.OnAxis)
    (hB : ¬ R.Balanced) : ∃ e f, R.Eyes e f ∧ R.Heavy e := by
  have hex : ∃ i, R.Unmatched i := by
    by_contra h; push Not at h; exact hB ⟨hA, h⟩
  obtain ⟨i, hi⟩ := hex
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => R.Unmatched i)
    (fun i => |R.p i 0 - R.L|) ⟨i, by simpa using hi⟩
  have hm' : R.Unmatched m := by simpa using hm
  have hmax' : ∀ j, R.Unmatched j → |R.p j 0 - R.L| ≤ |R.p m 0 - R.L| := fun j hj =>
    hmax j (by simpa using hj)
  have h1 := G.below
  have h2 := G.mirror
  rcases lt_or_gt_of_ne (fun h => hA ⟨m, hm'.1, h⟩ : R.p m 0 ≠ R.L) with h | h
  · exact ⟨R.a, R.b, Or.inl ⟨rfl, rfl⟩, hA, m, hm',
      mul_pos_of_neg_of_neg (by linarith) (by linarith), hmax'⟩
  · exact ⟨R.b, R.a, Or.inr ⟨rfl, rfl⟩, hA, m, hm', mul_pos (by linarith) (by linarith), hmax'⟩

/-- The robots outside `D` are far to the right of the eyes. -/
private theorem Round.Geo.far_out {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (G : R.Geo F rule g) (hn : F.card = n) {i : Fin n}
    (hi : i ∉ R.D) : R.X + pairGap F + 3 < R.p i 1 := by
  have h := G.room i hi
  have hd : R.D.card < n := by
    simpa using Finset.card_lt_univ_of_notMem hi
  have hn0 : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h1 : (R.D.card : ℝ) + 1 ≤ n := by exact_mod_cast hd
  have h2 : (R.D.card : ℝ) / n < 1 := by rw [div_lt_one hn0]; linarith
  have e : (1 + 1 / (n : ℝ)) * (R.D.card : ℝ) = R.D.card + R.D.card / n := by ring
  rw [hn, e] at h
  unfold gapD at h
  rw [hn] at h
  linarith

private theorem Round.Geo.in_le {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (G : R.Geo F rule g) (hF : 0 < F.card) {i : Fin n}
    (hi : i ∈ R.D) : g.pos i 1 ≤ R.X ∧ (g.pos i 1 = R.X → i = R.a ∨ i = R.b) := by
  have hC := two_lt_pairGap hF
  by_cases ha : i = R.a
  · subst ha; exact ⟨G.eyeA.le, fun _ => Or.inl rfl⟩
  by_cases hb : i = R.b
  · subst hb; exact ⟨G.eyeB.le, fun _ => Or.inr rfl⟩
  have := (G.old i hi ha hb).1
  exact ⟨by linarith, fun h => by linarith⟩

/-- `Geo` in a state with the same positions. -/
private theorem Round.Geo.still {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (G : R.Geo F rule g) {g' : GS n (Fin 10)}
    (hp : ∀ j, g'.pos j = g.pos j) (hf : Fresh g') (hd : ∀ j, heldDest rule g' j = g.pos j)
    (ho : ∀ i ∈ R.D, i ≠ R.a → i ≠ R.b → g'.lt i = move ∧ heldLight rule g' i = move) :
    R.Geo F rule g' := by
  have hpe : g'.pos = g.pos := funext hp
  refine ⟨hpe ▸ G.fat, hf, G.fatStart, G.noMirror, G.memA, G.memB, G.below, G.mirror, ?_, G.paired,
    ?_, ?_, ?_, ?_, ?_, G.room⟩
  · rw [hpe]; exact G.height
  · rw [hpe]; exact G.eyeA
  · rw [hpe]; exact G.eyeB
  · intro i hi ha hb
    obtain ⟨h1, h2⟩ := ho i hi ha hb
    rw [hpe]; exact ⟨(G.old i hi ha hb).1, h1, h2, hd i⟩
  · rw [hpe]; exact G.gaps
  · rw [hpe]; exact G.prev

/-! ## The lights while the eyes decide -/

/-- The part of `Round.EyeInv` about the present lights `l` and the lights `H` after the pending
*Compute*, written for both eyes at once. -/
structure Round.EyeLits {n : ℕ} (R : Round n) (l H : Fin n → Fin 10) : Prop where
  old : ∀ i ∈ R.D, i ≠ R.a → i ≠ R.b → l i = move ∧ H i = move
  lights : ∀ e f, R.Eyes e f → (l e = terminal ∧ (H e = terminal ∨ H e = ready)) ∨
    (l e = ready ∧ (H e = ready ∨ H e = symmetry ∨ H e = failed ∨ H e = switchOff)) ∨
    (l e = symmetry ∧ H e = symmetry) ∨ (l e = failed ∧ (H e = failed ∨ H e = move)) ∨
    (l e = move ∧ H e = move)
  first : ∀ e f, R.Eyes e f → l e = terminal → ∀ i ∈ R.D, i = R.a ∨ i = R.b
  axis : ∀ e f, R.Eyes e f → H e = symmetry →
    R.OnAxis ∧ (∀ i, R.Next i → l i = off) ∧ l f ≠ terminal
  balanced : ∀ e f, R.Eyes e f → H e = failed →
    R.Balanced ∧ (∀ i, R.Next i → l i ≠ interior) ∧ l f ≠ terminal
  go : ∀ e f, R.Eyes e f → H e = move →
    R.Balanced ∧ (∀ i, R.Next i → l i ≠ interior) ∧ ∀ i, R.IsEnd i → l i = ready
  elected : ∀ e f, R.Eyes e f → H e = switchOff →
    R.Heavy e ∧ (∀ i, R.Next i → l i = off) ∧ l f = ready
  out : ∀ i, i ∉ R.D → (l i = off ∧ (H i = off ∨ H i = ready ∨ H i = switchOff)) ∨
    (l i = interior ∧ (H i = interior ∨ H i = off)) ∨ (l i = ready ∧ H i = ready)
  ends : ∀ i, i ∉ R.D → l i = ready ∨ H i = ready →
    R.IsEnd i ∧ ∀ e f, R.Eyes e f → l e = failed ∨ l e = move
  inter : ∀ i, i ∉ R.D → l i = interior → R.Next i ∧ ∀ j ∈ R.D, j = R.a ∨ j = R.b
  middle : ∀ i, i ∉ R.D → H i = switchOff →
    R.Next i ∧ R.p i 0 = R.L ∧ ∀ e f, R.Eyes e f → l e = symmetry
  start : (∀ e f, R.Eyes e f → l e = terminal) → ∃ col : Fin 10, (col = off ∨ col = interior) ∧
    ∀ i, i ∉ R.D → l i = (if R.Next i then col else off) ∧ H i = l i
  notBoth : ∀ e f, R.Eyes e f → l e = move → l f = move → False

private theorem Round.eyes_all {n : ℕ} {R : Round n}
    {Q : Fin n → Prop} :
    (∀ e f, R.Eyes e f → Q e) ↔ Q R.a ∧ Q R.b := by
  constructor
  · exact fun h => ⟨h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ e f (⟨rfl, -⟩ | ⟨rfl, -⟩)
    exacts [h1, h2]

private theorem Round.EyeInv.lits {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeInv F rule g) : R.EyeLits g.lt (heldLight rule g) where
  old i hi ha hb := ⟨(h.geo.old i hi ha hb).2.1, (h.geo.old i hi ha hb).2.2.1⟩
  lights e f hef := (h.eye e f hef).lights
  first e f hef := (h.eye e f hef).first
  axis e f hef := (h.eye e f hef).axis
  balanced e f hef := (h.eye e f hef).balanced
  go e f hef := (h.eye e f hef).go
  elected e f hef := (h.eye e f hef).elected
  out := h.out
  ends i hi hr := ⟨(h.ends i hi hr).1,
    (R.eyes_all (Q := fun e => g.lt e = failed ∨ g.lt e = move)).2 (h.ends i hi hr).2⟩
  inter := h.inter
  middle i hi hr := ⟨(h.middle i hi hr).1, (h.middle i hi hr).2.1,
    (R.eyes_all (Q := fun e => g.lt e = symmetry)).2 (h.middle i hi hr).2.2⟩
  start ht := h.start (ht _ _ (Or.inl ⟨rfl, rfl⟩)) (ht _ _ (Or.inr ⟨rfl, rfl⟩))
  notBoth e f hef h1 h2 := by
    rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h.notBoth ⟨h1, h2⟩, h.notBoth ⟨h2, h1⟩]

private theorem Round.EyeLits.eyeInv {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)}
    (h : R.EyeLits g.lt (heldLight rule g))
    (G : R.Geo F rule g) (hd : ∀ j, heldDest rule g j = g.pos j)
    (hp : ∀ i, i ∉ R.D → g.pos i = R.p i) : R.EyeInv F rule g where
  geo := G
  eye e f hef := ⟨hd e, h.lights e f hef, h.first e f hef, h.axis e f hef, h.balanced e f hef,
    h.go e f hef, h.elected e f hef⟩
  rest i hi := ⟨hp i hi, (hd i).trans (hp i hi)⟩
  out := h.out
  ends i hi hr := ⟨(h.ends i hi hr).1,
    (R.eyes_all (Q := fun e => g.lt e = failed ∨ g.lt e = move)).1 (h.ends i hi hr).2⟩
  inter := h.inter
  middle i hi hr := ⟨(h.middle i hi hr).1, (h.middle i hi hr).2.1,
    (R.eyes_all (Q := fun e => g.lt e = symmetry)).1 (h.middle i hi hr).2.2⟩
  start h1 h2 := h.start ((R.eyes_all (Q := fun e => g.lt e = terminal)).2 ⟨h1, h2⟩)
  notBoth hb := h.notBoth _ _ (Or.inl ⟨rfl, rfl⟩) hb.1 hb.2

/-- Only the lights of the eye `e` change. -/
private theorem Round.EyeLits.set_eye {n : ℕ} {R : Round n} {l H l' H' : Fin n → Fin 10}
    (h : R.EyeLits l H) {e f : Fin n} (hef : R.Eyes e f)
    (hD : ∀ e f, R.Eyes e f → e ∈ R.D ∧ e ≠ f)
    (ho : ∀ j, j ≠ e → l' j = l j ∧ H' j = H j)
    (c1 : (l' e = terminal ∧ (H' e = terminal ∨ H' e = ready)) ∨
      (l' e = ready ∧ (H' e = ready ∨ H' e = symmetry ∨ H' e = failed ∨ H' e = switchOff)) ∨
      (l' e = symmetry ∧ H' e = symmetry) ∨ (l' e = failed ∧ (H' e = failed ∨ H' e = move)) ∨
      (l' e = move ∧ H' e = move))
    (c2 : l' e = terminal → l e = terminal)
    (c3 : H' e = symmetry → R.OnAxis ∧ (∀ i, R.Next i → l i = off) ∧ l f ≠ terminal)
    (c4 : H' e = failed → R.Balanced ∧ (∀ i, R.Next i → l i ≠ interior) ∧ l f ≠ terminal)
    (c5 : H' e = move →
      R.Balanced ∧ (∀ i, R.Next i → l i ≠ interior) ∧ ∀ i, R.IsEnd i → l i = ready)
    (c6 : H' e = switchOff → R.Heavy e ∧ (∀ i, R.Next i → l i = off) ∧ l f = ready)
    (c7 : H f = switchOff → l' e = ready)
    (c8 : l e = failed ∨ l e = move → l' e = failed ∨ l' e = move)
    (c9 : l e = symmetry → l' e = symmetry)
    (c10 : l' e = move → l f = move → False) : R.EyeLits l' H' := by
  have hfe := hef.swap
  have he := (hD e f hef).1
  have hfne : f ≠ e := (hD f e hfe).2
  obtain ⟨hf1, hf2⟩ := ho f hfne
  have hout : ∀ i, i ∉ R.D → l' i = l i ∧ H' i = H i := fun i hi => ho i fun h => hi (h ▸ he)
  have hN : ∀ i, R.Next i → l' i = l i := fun i hi => (hout i hi.1).1
  have hoff : (∀ i, R.Next i → l i = off) → ∀ i, R.Next i → l' i = off :=
    fun h i hi => (hN i hi).trans (h i hi)
  have hint : (∀ i, R.Next i → l i ≠ interior) → ∀ i, R.Next i → l' i ≠ interior :=
    fun h i hi => by rw [hN i hi]; exact h i hi
  constructor
  · intro i hi ha hb
    have hie : i ≠ e := by rcases hef with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    rw [(ho i hie).1, (ho i hie).2]; exact h.old i hi ha hb
  · intro e' f' h'
    rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact c1
    · rw [hf1, hf2]; exact h.lights _ _ h'
  · intro e' f' h' ht
    rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.first _ _ h' (c2 ht)
    · rw [hf1] at ht; exact h.first _ _ h' ht
  · intro e' f' h' ht
    rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a1, a2, a3⟩ := c3 ht
      exact ⟨a1, hoff a2, by rw [hf1]; exact a3⟩
    · rw [hf2] at ht
      obtain ⟨a1, a2, a3⟩ := h.axis _ _ h' ht
      exact ⟨a1, hoff a2, fun h => a3 (c2 h)⟩
  · intro e' f' h' ht
    rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a1, a2, a3⟩ := c4 ht
      exact ⟨a1, hint a2, by rw [hf1]; exact a3⟩
    · rw [hf2] at ht
      obtain ⟨a1, a2, a3⟩ := h.balanced _ _ h' ht
      exact ⟨a1, hint a2, fun h => a3 (c2 h)⟩
  · intro e' f' h' ht
    have : R.Balanced ∧ (∀ i, R.Next i → l i ≠ interior) ∧ ∀ i, R.IsEnd i → l i = ready := by
      rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact c5 ht
      · rw [hf2] at ht; exact h.go _ _ h' ht
    exact ⟨this.1, hint this.2.1, fun i hi => (hN i hi.1).trans (this.2.2 i hi)⟩
  · intro e' f' h' ht
    rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a1, a2, a3⟩ := c6 ht
      exact ⟨a1, hoff a2, hf1.trans a3⟩
    · rw [hf2] at ht
      obtain ⟨a1, a2, a3⟩ := h.elected _ _ h' ht
      exact ⟨a1, hoff a2, c7 ht⟩
  · intro i hi; rw [(hout i hi).1, (hout i hi).2]; exact h.out i hi
  · intro i hi hr
    rw [(hout i hi).1, (hout i hi).2] at hr
    obtain ⟨a1, a2⟩ := h.ends i hi hr
    refine ⟨a1, fun e' f' h' => ?_⟩
    rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact c8 (a2 _ _ h')
    · rw [hf1]; exact a2 _ _ h'
  · intro i hi hr
    rw [(hout i hi).1] at hr; exact h.inter i hi hr
  · intro i hi hr
    rw [(hout i hi).2] at hr
    obtain ⟨a0, a1, a2⟩ := h.middle i hi hr
    refine ⟨a0, a1, fun e' f' h' => ?_⟩
    rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact c9 (a2 _ _ h')
    · rw [hf1]; exact a2 _ _ h'
  · intro ht
    obtain ⟨col, hc, hi⟩ := h.start fun e' f' h' => by
      rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact c2 (ht _ _ h')
      · rw [← hf1]; exact ht _ _ h'
    exact ⟨col, hc, fun i hD => by rw [(hout i hD).1, (hout i hD).2]; exact hi i hD⟩
  · intro e' f' h' h1 h2
    rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hf1] at h2; exact c10 h1 h2
    · rw [hf1] at h1; exact c10 h2 h1

/-- Only the lights of the robot `i` outside `D` change. -/
private theorem Round.EyeLits.set_out {n : ℕ} {R : Round n} {l H l' H' : Fin n → Fin 10}
    (h : R.EyeLits l H) {i : Fin n} (hi : i ∉ R.D)
    (hD : ∀ e f, R.Eyes e f → e ∈ R.D ∧ e ≠ f)
    (ho : ∀ j, j ≠ i → l' j = l j ∧ H' j = H j)
    (c1 : (l' i = off ∧ (H' i = off ∨ H' i = ready ∨ H' i = switchOff)) ∨
      (l' i = interior ∧ (H' i = interior ∨ H' i = off)) ∨ (l' i = ready ∧ H' i = ready))
    (c2 : l' i = ready ∨ H' i = ready →
      R.IsEnd i ∧ ∀ e f, R.Eyes e f → l e = failed ∨ l e = move)
    (c3 : l' i = interior → l i = interior)
    (c4 : H' i = switchOff → R.Next i ∧ R.p i 0 = R.L ∧ ∀ e f, R.Eyes e f → l e = symmetry)
    (c5 : (∀ e f, R.Eyes e f → l e = terminal) → l' i = l i ∧ H' i = H i)
    (c6 : ∀ e f, R.Eyes e f → H e = symmetry ∨ H e = switchOff → l i = off → l' i = off)
    (c7 : l i = ready → l' i = ready) : R.EyeLits l' H' := by
  have hin : ∀ j ∈ R.D, l' j = l j ∧ H' j = H j := fun j hj => ho j fun h => hi (h ▸ hj)
  have hE : ∀ e f, R.Eyes e f → l' e = l e ∧ H' e = H e := fun e f hef => hin e (hD e f hef).1
  have hoff : ∀ e f, R.Eyes e f → H e = symmetry ∨ H e = switchOff →
      (∀ j, R.Next j → l j = off) → ∀ j, R.Next j → l' j = off := fun e f hef hs h j hj => by
    by_cases hji : j = i
    · subst hji; exact c6 e f hef hs (h j hj)
    · rw [(ho j hji).1]; exact h j hj
  have hint : (∀ j, R.Next j → l j ≠ interior) → ∀ j, R.Next j → l' j ≠ interior :=
    fun h j hj => by
      by_cases hji : j = i
      · subst hji; exact fun hc => h j hj (c3 hc)
      · rw [(ho j hji).1]; exact h j hj
  constructor
  · intro j hj ha hb; rw [(hin j hj).1, (hin j hj).2]; exact h.old j hj ha hb
  · intro e f hef; rw [(hE e f hef).1, (hE e f hef).2]; exact h.lights e f hef
  · intro e f hef; rw [(hE e f hef).1]; exact h.first e f hef
  · intro e f hef ht
    rw [(hE e f hef).2] at ht
    obtain ⟨a1, a2, a3⟩ := h.axis e f hef ht
    exact ⟨a1, hoff e f hef (Or.inl ht) a2, by rw [(hE f e hef.swap).1]; exact a3⟩
  · intro e f hef ht
    rw [(hE e f hef).2] at ht
    obtain ⟨a1, a2, a3⟩ := h.balanced e f hef ht
    exact ⟨a1, hint a2, by rw [(hE f e hef.swap).1]; exact a3⟩
  · intro e f hef ht
    rw [(hE e f hef).2] at ht
    obtain ⟨a1, a2, a3⟩ := h.go e f hef ht
    refine ⟨a1, hint a2, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; exact c7 (a3 j hj)
    · rw [(ho j hji).1]; exact a3 j hj
  · intro e f hef ht
    rw [(hE e f hef).2] at ht
    obtain ⟨a1, a2, a3⟩ := h.elected e f hef ht
    exact ⟨a1, hoff e f hef (Or.inr ht) a2, by rw [(hE f e hef.swap).1]; exact a3⟩
  · intro j hj
    by_cases hji : j = i
    · subst hji; exact c1
    · rw [(ho j hji).1, (ho j hji).2]; exact h.out j hj
  · intro j hj hr
    have : R.IsEnd j ∧ ∀ e f, R.Eyes e f → l e = failed ∨ l e = move := by
      by_cases hji : j = i
      · subst hji; exact c2 hr
      · rw [(ho j hji).1, (ho j hji).2] at hr; exact h.ends j hj hr
    exact ⟨this.1, fun e f hef => by rw [(hE e f hef).1]; exact this.2 e f hef⟩
  · intro j hj hr
    by_cases hji : j = i
    · subst hji; exact h.inter j hj (c3 hr)
    · rw [(ho j hji).1] at hr; exact h.inter j hj hr
  · intro j hj hr
    have : R.Next j ∧ R.p j 0 = R.L ∧ ∀ e f, R.Eyes e f → l e = symmetry := by
      by_cases hji : j = i
      · subst hji; exact c4 hr
      · rw [(ho j hji).2] at hr; exact h.middle j hj hr
    exact ⟨this.1, this.2.1, fun e f hef => by rw [(hE e f hef).1]; exact this.2.2 e f hef⟩
  · intro ht
    have ht' : ∀ e f, R.Eyes e f → l e = terminal := fun e f hef => by
      rw [← (hE e f hef).1]; exact ht e f hef
    obtain ⟨col, hc, hs⟩ := h.start ht'
    refine ⟨col, hc, fun j hj => ?_⟩
    have : l' j = l j ∧ H' j = H j := by
      by_cases hji : j = i
      · subst hji; exact c5 ht'
      · exact ho j hji
    rw [this.1, this.2]; exact hs j hj
  · intro e f hef; rw [(hE e f hef).1, (hE f e hef.swap).1]; exact h.notBoth e f hef

/-- A *Look* of an eye. -/
private theorem Round.EyeLits.look_eye {n : ℕ} {R : Round n} {g : GS n (Fin 10)}
    {H l' H' : Fin n → Fin 10}
    (h : R.EyeLits g.lt H) {e f : Fin n} (hef : R.Eyes e f)
    (hD : ∀ e f, R.Eyes e f → e ∈ R.D ∧ e ≠ f)
    (ho : ∀ j, j ≠ e → l' j = g.lt j ∧ H' j = H j) (hi : H e = g.lt e) (h1 : l' e = g.lt e)
    (h2 : H' e = R.table g e) : R.EyeLits l' H' := by
  have heD := (hD e f hef).1
  have hfe := hef.swap
  -- what the table can give
  have key : ((g.lt e = terminal ∧ (H' e = terminal ∨ H' e = ready)) ∨
      (g.lt e = ready ∧ (H' e = ready ∨ H' e = symmetry ∨ H' e = failed ∨ H' e = switchOff)) ∨
      (g.lt e = symmetry ∧ H' e = symmetry) ∨ (g.lt e = failed ∧ (H' e = failed ∨ H' e = move)) ∨
      (g.lt e = move ∧ H' e = move)) ∧
    (H' e = symmetry → R.OnAxis ∧ (∀ i, R.Next i → g.lt i = off) ∧ g.lt f ≠ terminal) ∧
    (H' e = failed → R.Balanced ∧ (∀ i, R.Next i → g.lt i ≠ interior) ∧ g.lt f ≠ terminal) ∧
    (H' e = move →
      R.Balanced ∧ (∀ i, R.Next i → g.lt i ≠ interior) ∧ ∀ i, R.IsEnd i → g.lt i = ready) ∧
    (H' e = switchOff → R.Heavy e ∧ (∀ i, R.Next i → g.lt i = off) ∧ g.lt f = ready) := by
    by_cases hk : H' e = g.lt e
    · rw [hk.trans hi.symm]
      exact ⟨h.lights e f hef, h.axis e f hef, h.balanced e f hef, h.go e f hef,
        h.elected e f hef⟩
    unfold Round.table at h2
    rw [ite_eq_left heD] at h2
    split_ifs at h2 with t1 t2 t3 t4 t5 t6 t7 t8
    · exact ⟨Or.inl ⟨t1, Or.inr h2⟩, fun h => (clash h2 h).elim, fun h => (clash h2 h).elim,
        fun h => (clash h2 h).elim, fun h => (clash h2 h).elim⟩
    · have hfl := t3.1 f hef
      refine ⟨Or.inr (Or.inl ⟨t2, Or.inr (Or.inl h2)⟩), fun _ => ⟨t4, t3.2, fun ht => ?_⟩,
        fun h => (clash h2 h).elim, fun h => (clash h2 h).elim, fun h => (clash h2 h).elim⟩
      rcases hfl with hx | hx | hx <;> exact clash hx ht
    · have hfl := t3.1 f hef
      refine ⟨Or.inr (Or.inl ⟨t2, Or.inr (Or.inr (Or.inl h2))⟩), fun h => (clash h2 h).elim,
        fun _ => ⟨t5, fun i hi hc => clash (t3.2 i hi) hc, fun ht => ?_⟩,
        fun h => (clash h2 h).elim, fun h => (clash h2 h).elim⟩
      rcases hfl with hx | hx | hx <;> exact clash hx ht
    · refine ⟨Or.inr (Or.inl ⟨t2, Or.inr (Or.inr (Or.inr h2))⟩), fun h => (clash h2 h).elim,
        fun h => (clash h2 h).elim, fun h => (clash h2 h).elim, fun _ => ⟨t6, t3.2, ?_⟩⟩
      rcases t3.1 f hef with hx | hx | hx
      · exact hx
      · rcases h.lights f e hfe with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact (clash hx a).elim
        · exact (clash hx a).elim
        · exact absurd (h.axis f e hfe b).1 t4
        · exact (clash hx a).elim
        · exact (clash hx a).elim
      · rcases h.lights f e hfe with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b | b⟩ | ⟨a, b⟩
        · exact (clash hx a).elim
        · exact (clash hx a).elim
        · exact (clash hx a).elim
        · exact absurd (h.balanced f e hfe b).1 t5
        · exact absurd (h.go f e hfe b).1 t5
        · exact (clash hx a).elim
    · exact absurd (h2.trans t2.symm) hk
    · exact absurd (h2.trans t2.symm) hk
    · have hb := h.balanced e f hef (hi.trans t7)
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨t7, Or.inr h2⟩))), fun h => (clash h2 h).elim,
        fun h => (clash h2 h).elim, fun _ => ⟨hb.1, hb.2.1, t8⟩, fun h => (clash h2 h).elim⟩
    · exact absurd (h2.trans t7.symm) hk
    · exact absurd h2 hk
  obtain ⟨k1, k3, k4, k5, k6⟩ := key
  refine h.set_eye hef hD ho (by rw [h1]; exact k1) (fun h => h1 ▸ h) k3 k4 k5 k6
    (fun hs => h1.trans (h.elected f e hfe hs).2.2) (fun h => by rw [h1]; exact h)
    (fun h => h1.trans h) fun hm hf => h.notBoth e f hef (h1 ▸ hm) hf

/-- An eye takes its new light. -/
private theorem Round.EyeLits.take_eye {n : ℕ} {R : Round n} {l H l' H' : Fin n → Fin 10}
    (h : R.EyeLits l H) {e f : Fin n} (hef : R.Eyes e f)
    (hD : ∀ e f, R.Eyes e f → e ∈ R.D ∧ e ≠ f)
    (ho : ∀ j, j ≠ e → l' j = l j ∧ H' j = H j) (h1 : l' e = H e) (h2 : H' e = H e)
    (hs : H e ≠ switchOff) (hm : H e = move → l f = move → False) : R.EyeLits l' H' := by
  have hfe := hef.swap
  have hl := h.lights e f hef
  refine h.set_eye hef hD ho ?_ ?_ (by rw [h2]; exact h.axis e f hef)
    (by rw [h2]; exact h.balanced e f hef) (by rw [h2]; exact h.go e f hef)
    (by rw [h2]; exact h.elected e f hef) ?_ ?_ ?_ (by rw [h1]; exact hm)
  · rw [h1, h2]
    rcases hl with ⟨a, b | b⟩ | ⟨a, b | b | b | b⟩ | ⟨a, b⟩ | ⟨a, b | b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨b, Or.inl b⟩
    · exact Or.inr (Or.inl ⟨b, Or.inl b⟩)
    · exact Or.inr (Or.inl ⟨b, Or.inl b⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, b⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, Or.inl b⟩)))
    · exact absurd b hs
    · exact Or.inr (Or.inr (Or.inl ⟨b, b⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, Or.inl b⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, b⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, b⟩)))
  · rw [h1]; intro ht
    rcases hl with ⟨a, b | b⟩ | ⟨a, b | b | b | b⟩ | ⟨a, b⟩ | ⟨a, b | b⟩ | ⟨a, b⟩
    · exact a
    all_goals exact (clash b ht).elim
  · intro hsf
    obtain ⟨a1, a2, a3⟩ := h.elected f e hfe hsf
    rw [h1]
    rcases hl with ⟨a, b⟩ | ⟨a, b | b | b | b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact (clash a a3).elim
    · exact b
    · exact absurd (h.axis e f hef b).1 a1.1
    · exact absurd (h.balanced e f hef b).1 a1.not_balanced
    · exact absurd b hs
    · exact (clash a a3).elim
    · exact (clash a a3).elim
    · exact (clash a a3).elim
  · rw [h1]
    rintro (hx | hx) <;> rcases hl with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    all_goals first
      | exact (clash hx a).elim
      | exact b
      | exact Or.inr b
  · rw [h1]; intro hx
    rcases hl with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    all_goals first
      | exact (clash hx a).elim
      | exact b

/-- A *Look* of a robot outside `D`. -/
private theorem Round.EyeLits.look_out {n : ℕ} {R : Round n} {g : GS n (Fin 10)}
    {H l' H' : Fin n → Fin 10}
    (h : R.EyeLits g.lt H) {i : Fin n} (hiD : i ∉ R.D)
    (hD : ∀ e f, R.Eyes e f → e ∈ R.D ∧ e ≠ f)
    (ho : ∀ j, j ≠ i → l' j = g.lt j ∧ H' j = H j) (hi : H i = g.lt i) (h1 : l' i = g.lt i)
    (h2 : H' i = R.table g i) : R.EyeLits l' H' := by
  have hab : R.Eyes R.a R.b := Or.inl ⟨rfl, rfl⟩
  have hba : R.Eyes R.b R.a := Or.inr ⟨rfl, rfl⟩
  have key : ((g.lt i = off ∧ (H' i = off ∨ H' i = ready ∨ H' i = switchOff)) ∨
      (g.lt i = interior ∧ (H' i = interior ∨ H' i = off)) ∨ (g.lt i = ready ∧ H' i = ready)) ∧
    (g.lt i = ready ∨ H' i = ready →
      R.IsEnd i ∧ ∀ e f, R.Eyes e f → g.lt e = failed ∨ g.lt e = move) ∧
    (H' i = switchOff → R.Next i ∧ R.p i 0 = R.L ∧ ∀ e f, R.Eyes e f → g.lt e = symmetry) ∧
    ((∀ e f, R.Eyes e f → g.lt e = terminal) → H' i = H i) := by
    by_cases hk : H' i = g.lt i
    · rw [hk.trans hi.symm]
      exact ⟨h.out i hiD, h.ends i hiD, h.middle i hiD, fun _ => rfl⟩
    unfold Round.table at h2
    rw [ite_eq_right hiD] at h2
    split_ifs at h2 with t1 t2 t3 t4 t5
    · exact absurd (h2.trans t1.symm) hk
    · exact ⟨Or.inr (Or.inl ⟨t1, Or.inr h2⟩),
        fun h => h.elim (fun h => (clash t1 h).elim) fun h => (clash h2 h).elim,
        fun h => (clash h2 h).elim, fun ht => absurd ⟨ht _ _ hab, ht _ _ hba⟩ t2⟩
    · exact ⟨Or.inl ⟨t3, Or.inr (Or.inl h2)⟩, fun _ => ⟨t4.1,
        (R.eyes_all (Q := fun e => g.lt e = failed ∨ g.lt e = move)).2
          ⟨Or.inl t4.2.1, Or.inl t4.2.2⟩⟩,
        fun h => (clash h2 h).elim, fun ht => (clash t4.2.1 (ht _ _ hab)).elim⟩
    · exact ⟨Or.inl ⟨t3, Or.inr (Or.inr h2)⟩,
        fun h => h.elim (fun h => (clash t3 h).elim) fun h => (clash h2 h).elim,
        fun _ => ⟨t5.1, t5.2.1, (R.eyes_all (Q := fun e => g.lt e = symmetry)).2 t5.2.2⟩,
        fun ht => (clash t5.2.2.1 (ht _ _ hab)).elim⟩
    · exact absurd (h2.trans t3.symm) hk
    · exact absurd h2 hk
  obtain ⟨k1, k2, k3, k4⟩ := key
  exact h.set_out hiD hD ho (by rw [h1]; exact k1) (by rw [h1]; exact k2) (fun h => h1 ▸ h) k3
    (fun ht => ⟨h1, k4 ht⟩) (fun _ _ _ _ h => h1.trans h) fun h => h1.trans h

/-- A robot outside `D` takes its new light. -/
private theorem Round.EyeLits.take_out {n : ℕ} {R : Round n} {l H l' H' : Fin n → Fin 10}
    (h : R.EyeLits l H) {i : Fin n} (hiD : i ∉ R.D)
    (hD : ∀ e f, R.Eyes e f → e ∈ R.D ∧ e ≠ f)
    (ho : ∀ j, j ≠ i → l' j = l j ∧ H' j = H j) (h1 : l' i = H i) (h2 : H' i = H i)
    (hs : H i ≠ switchOff) : R.EyeLits l' H' := by
  have hl := h.out i hiD
  refine h.set_out hiD hD ho ?_ ?_ ?_ (by rw [h2]; exact h.middle i hiD) ?_ ?_ ?_
  · rw [h1, h2]
    rcases hl with ⟨a, b | b | b⟩ | ⟨a, b | b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨b, Or.inl b⟩
    · exact Or.inr (Or.inr ⟨b, b⟩)
    · exact absurd b hs
    · exact Or.inr (Or.inl ⟨b, Or.inl b⟩)
    · exact Or.inl ⟨b, Or.inl b⟩
    · exact Or.inr (Or.inr ⟨b, b⟩)
  · rw [h1, h2]; exact fun hr => h.ends i hiD (Or.inr (hr.elim id id))
  · rw [h1]; intro hx
    rcases hl with ⟨a, b | b | b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    all_goals first
      | exact a
      | exact (clash b hx).elim
  · intro ht
    obtain ⟨col, -, hc⟩ := h.start ht
    exact ⟨h1.trans (hc i hiD).2, h2⟩
  · intro e f hef hes ha
    rw [h1]
    rcases hl with ⟨a, b | b | b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact b
    · have hx := (h.ends i hiD (Or.inr b)).2 e f hef
      exfalso
      rcases h.lights e f hef with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d | d⟩ | ⟨c, d⟩
      · exact hx.elim (clash c) (clash c)
      · exact hx.elim (clash c) (clash c)
      · exact hx.elim (clash c) (clash c)
      · exact hes.elim (clash d) (clash d)
      · exact hes.elim (clash d) (clash d)
      · exact hes.elim (clash d) (clash d)
    · exact absurd b hs
    · exact (clash a ha).elim
    · exact (clash a ha).elim
  · rw [h1]; intro hx
    rcases hl with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact (clash a hx).elim
    · exact (clash a hx).elim
    · exact b

/-! ## The exits -/

/-- **A `switchOff` robot `e` appears**: an eye, or the robot on the axis. -/
private theorem Round.Geo.switchInv {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g g' : GS n (Fin 10)}
    (G : R.Geo F rule g) (hn : F.card = n)
    (hrest : ∀ i, i ∉ R.D → g.pos i = R.p i)
    (hp : ∀ j, g'.pos j = g.pos j) (hf : Fresh g') (hd : ∀ j, heldDest rule g' j = g.pos j)
    {e m : Fin n} {o : Origin n} (h1 : g'.lt e = switchOff) (h2 : heldLight rule g' e = switchOff)
    (hin : ∀ i ∈ R.D, i ≠ e → (g'.lt i = move ∧ heldLight rule g' i = move) ∨
      ((i = R.a ∨ i = R.b) ∧ (g'.lt i = ready ∨ g'.lt i = symmetry) ∧
        heldLight rule g' i = g'.lt i))
    (hout : ∀ i, i ∉ R.D → i ≠ e → g'.lt i = off ∧ heldLight rule g' i = off)
    (hm : m ∈ R.D) (hme : m ≠ e) (he : R.X ≤ g.pos e 1) (hfit : o.Fits F g.pos e R.X)
    (hst : o.AtStart R.X (g.pos e)) (hlv : o.Leaves F g.pos R.X (g.pos e) (g.pos e)) :
    SwitchInv F rule g.pos e R.X o g' := by
  have hF : 0 < F.card := by rw [hn]; exact e.pos
  have hC := two_lt_pairGap hF
  have hpe : g'.pos = g.pos := funext hp
  have hfar : ∀ i, i ∉ R.D → R.X + pairGap F + 3 < g.pos i 1 := fun i hi => by
    rw [hrest i hi]; exact G.far_out hn hi
  have hmem : ∀ i, g.pos i 1 ≤ R.X → i ∈ R.D := fun i hi => by
    by_contra h; linarith [hfar i h]
  have hnot : ∀ i, R.X < g.pos i 1 → i ∉ R.D := fun i hi h => by linarith [(G.in_le hF h).1]
  have hinoff : ∀ i ∈ R.D, i ≠ e → g'.lt i ≠ off ∧ heldLight rule g' i ≠ off := fun i hi hie => by
    rcases hin i hi hie with ⟨a, b⟩ | ⟨-, a | a, b⟩
    · exact ⟨fun h => clash a h, fun h => clash b h⟩
    · exact ⟨fun h => clash a h, fun h => clash (b.trans a) h⟩
    · exact ⟨fun h => clash a h, fun h => clash (b.trans a) h⟩
  refine ⟨hpe ▸ G.fat, hf, hfit, h1, fun i _ => ⟨hp i, hd i⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hie
    by_cases hi : i ∈ R.D
    · rcases hin i hi hie with ⟨a, b⟩ | ⟨-, a, b⟩
      · exact Or.inr (Or.inl ⟨a, Or.inl b⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inl b⟩)
    · exact Or.inl (hout i hi hie)
  · exact fun i hie hx => ⟨hfar i (hnot i hx), (hout i (hnot i hx) hie).1⟩
  · intro i j _ _ hij hj
    exact G.gaps i (hmem i (hij.le.trans hj)) j (hmem j hj) hij
  · rcases G.prev with H | ⟨i, hiD, hi⟩
    · left
      intro i hie
      by_cases hiD : i ∈ R.D
      · rcases H i hiD with h | h
        · rw [h]; exact G.eyeA.ge
        · rw [h]; exact G.eyeB.ge
      · linarith [hfar i hiD]
    · right
      exact ⟨i, fun h => by rw [h] at hi; linarith, hi⟩
  · intro i j hie hje hi hj
    rw [hd e] at hj
    have hiD : i ∈ R.D := by by_contra h; exact hi (hout i h hie).1
    linarith [(G.in_le hF hiD).1]
  · intro i hie hi hmin
    exfalso
    have hiD : i ∈ R.D := hmem i ((hmin m hme).trans (G.in_le hF hm).1)
    exact hi.elim (hinoff i hiD hie).1 (hinoff i hiD hie).2
  · rintro i ⟨hie, hi⟩
    have hx : g.pos i 1 = R.X := by
      by_cases hiD : i ∈ R.D
      · rcases hin i hiD hie with ⟨a, -⟩ | ⟨a | a, -⟩
        · exact (hi.elim (clash a) (clash a)).elim
        · rw [a]; exact G.eyeA
        · rw [a]; exact G.eyeB
      · exact (hi.elim (clash (hout i hiD hie).1) (clash (hout i hiD hie).1)).elim
    exact ⟨hx, by rw [hp e]; exact hst, by rw [hd e, hp e], h2⟩
  · refine Or.inr ⟨h2, Or.inr ?_⟩
    rw [hp e, hd e]; exact hlv

/-- **The walk starts** when the second eye turns `move`. -/
private theorem Round.Geo.walkInv {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g' : GS n (Fin 10)}
    (G : R.Geo F rule g') (hn : F.card = n)
    (hrest : ∀ i, i ∉ R.D → g'.pos i = R.p i) (hd : ∀ j, heldDest rule g' j = g'.pos j)
    (heye : ∀ e f, R.Eyes e f → g'.lt e = move ∧ heldLight rule g' e = move)
    (hB : R.Balanced) (hend : ∀ i, R.IsEnd i → g'.lt i = ready ∧ heldLight rule g' i = ready)
    (hoff : ∀ i, i ∉ R.D → ¬ R.IsEnd i → g'.lt i = off ∧ heldLight rule g' i = off) :
    ∃ r s, R.WalkInv F rule r s g' := by
  obtain ⟨r, s, hr, hs, hlo, hhi⟩ := G.column
  have hsum : R.p r 0 + R.p s 0 = 2 * R.L := by
    have h1 := hB.2 r
    have h2 := hB.2 s
    unfold Round.Unmatched at h1 h2
    push Not at h1 h2
    obtain ⟨j, hj, h1⟩ := h1 hr.1
    obtain ⟨k, hk, h2⟩ := h2 hs.1
    linarith [hlo k hk, hhi j hj]
  have hlow : R.p r 0 < R.L :=
    lt_of_le_of_ne (by linarith [hlo s hs.1]) fun h => hB.1 ⟨r, hr.1, h⟩
  have hsame : ∀ i j, R.Next i → R.Next j → R.p i 0 = R.p j 0 → i = j := fun i j hi hj h =>
    G.fatStart.injective (ext2 h (le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)))
  have hrs : ∀ i, R.IsEnd i → i = r ∨ i = s := fun i hi => by
    rcases hi.2 with h | h
    · exact Or.inr (hsame i s hi.1 hs.1 (le_antisymm (hhi i hi.1) (h s hs.1)))
    · exact Or.inl (hsame i r hi.1 hr.1 (le_antisymm (h r hr.1) (hlo i hi.1)))
  refine ⟨r, s, ⟨G, ?_, hB, hr, hs, hlow, hsum, ?_, ?_⟩, ?_⟩
  · rintro e (rfl | rfl)
    · exact ⟨(heye _ _ (Or.inl ⟨rfl, rfl⟩)).1, (heye _ _ (Or.inl ⟨rfl, rfl⟩)).2, hd _⟩
    · exact ⟨(heye _ _ (Or.inr ⟨rfl, rfl⟩)).1, (heye _ _ (Or.inr ⟨rfl, rfl⟩)).2, hd _⟩
  · intro q hq
    have hqe : R.IsEnd q := by rcases hq with rfl | rfl <;> assumption
    have hfar := G.far_out hn hqe.1.1
    rw [hd q, hrest q hqe.1.1]
    exact ⟨(hend q hqe).1, (hend q hqe).2, rfl, by linarith, le_rfl, le_rfl⟩
  · intro i hi hir his
    have hne : ¬ R.IsEnd i := fun h => (hrs i h).elim hir his
    exact ⟨hrest i hi, (hd i).trans (hrest i hi), hoff i hi hne⟩
  · rintro ⟨h, -⟩
    have hfar := G.far_out hn hr.1.1
    rw [hrest r hr.1.1] at h; linarith

/-! ## One event -/

/-- Nobody moves while the eyes decide. -/
private theorem Round.EyeInv.dest {n : ℕ} {F : Multiset P} {R : Round n}
    {rule : Rule n} {g : GS n (Fin 10)} (h : R.EyeInv F rule g)
    (j : Fin n) : heldDest rule g j = g.pos j := by
  by_cases hD : j ∈ R.D
  · by_cases ha : j = R.a
    · exact (h.eye j R.b (Or.inl ⟨ha, rfl⟩)).dest
    by_cases hb : j = R.b
    · exact (h.eye j R.a (Or.inr ⟨hb, rfl⟩)).dest
    exact (h.geo.old j hD ha hb).2.2.2
  · exact (h.rest j hD).2.trans (h.rest j hD).1.symm

/-- **One event while the eyes decide**: nobody moves, and at most one robot changes its lights; it
computes `Round.table`, or it takes the light that it holds. -/
private theorem EyeLook.effect {n : ℕ} {s2 : PatternRule} {F : Multiset P} {R : Round n}
    (hL : EyeLook) (hn : F.card = n) (h3 : 3 ≤ n) {g : GS n (Fin 10)}
    {fr : Fin n → Frame} {tr : Fin n → ℝ} {ev : Ev n P} (hfr : ∀ i, UnitFrame (fr i))
    (h : R.EyeInv F (ruleTwo s2 F n) g) {g' : GS n (Fin 10)}
    (hg : g' = eventTwo (ruleTwo s2 F n) g fr tr ev) :
    (∀ j, g'.pos j = g.pos j) ∧ (∀ j, heldDest (ruleTwo s2 F n) g' j = g.pos j) ∧
    (g' = g ∨ ∃ i,
      (∀ j, j ≠ i → g'.lt j = g.lt j ∧
        heldLight (ruleTwo s2 F n) g' j = heldLight (ruleTwo s2 F n) g j) ∧
      ((heldLight (ruleTwo s2 F n) g i = g.lt i ∧ g'.lt i = g.lt i ∧
          heldLight (ruleTwo s2 F n) g' i = R.table g i) ∨
        (g'.lt i = heldLight (ruleTwo s2 F n) g i ∧
          heldLight (ruleTwo s2 F n) g' i = heldLight (ruleTwo s2 F n) g i))) := by
  have hc := event_cases (ruleTwo s2 F n) h.geo.fresh fr tr ev
  rw [← hg] at hc
  rcases hc with he | ⟨i, ho, hi⟩
  · rw [he]; exact ⟨fun _ => rfl, h.dest, Or.inl rfl⟩
  · have hpi : g'.pos i = g.pos i ∧ heldDest (ruleTwo s2 F n) g' i = g.pos i := by
      rcases hi with ⟨-, a1, -, -, a4⟩ | ⟨-, -, a3, a4⟩
      · exact ⟨a1, a4.trans (hL s2 F n hn h3 R g (fr i) i (hfr i) h).2⟩
      · rw [h.dest i, segment_same, Set.mem_singleton_iff] at a3
        rw [a3, segment_same, Set.mem_singleton_iff] at a4
        exact ⟨a4, a3⟩
    refine ⟨fun j => ?_, fun j => ?_, Or.inr ⟨i, fun j hj => ⟨(ho j hj).2.1, (ho j hj).2.2.1⟩, ?_⟩⟩
    · by_cases hj : j = i
      · subst hj; exact hpi.1
      · exact (ho j hj).1
    · by_cases hj : j = i
      · subst hj; exact hpi.2
      · exact (ho j hj).2.2.2.trans (h.dest j)
    · rcases hi with ⟨a0, -, a2, a3, -⟩ | ⟨a1, a2, -, -⟩
      · exact Or.inl ⟨by simp only [heldLight, a0], a2,
          a3.trans (hL s2 F n hn h3 R g (fr i) i (hfr i) h).1⟩
      · exact Or.inr ⟨a1, a2⟩


/-- **Obligation 4** of `TwoPhaseTwoRule` from the *Looks*: one event keeps `EyeInv`, starts the walk, or
gives a `switchOff` robot. -/
theorem eyeStep (hL : EyeLook) : EyeStep := by
  intro s2 F n hn h3 R g fr tr ev hfr h
  have G := h.geo
  have hrest : ∀ i, i ∉ R.D → g.pos i = R.p i := fun i hi => (h.rest i hi).1
  have Q := h.lits
  obtain ⟨hp, hd, hc⟩ := hL.effect (tr := tr) (ev := ev) hn h3 hfr h rfl
  have hf : Fresh (eventTwo (ruleTwo s2 F n) g fr tr ev) := fresh_gstep G.fresh _ _ _
  generalize eventTwo (ruleTwo s2 F n) g fr tr ev = g' at hp hd hc hf ⊢
  have hpe : g'.pos = g.pos := funext hp
  have hd' : ∀ j, heldDest (ruleTwo s2 F n) g' j = g'.pos j := fun j => (hd j).trans (hp j).symm
  have hrest' : ∀ i, i ∉ R.D → g'.pos i = R.p i := fun i hi => (hp i).trans (hrest i hi)
  have hsw : SweptFree .touchAllowed g.pos g'.pos := by
    refine swept_of_one G.fat ⟨0, by omega⟩ (fun j _ => hp j) fun j hj x hx => ?_
    rw [hp, segment_same, Set.mem_singleton_iff] at hx
    subst hx; exact G.fat _ _ (Ne.symm hj)
  refine ⟨hsw, ?_⟩
  have hD : ∀ e f, R.Eyes e f → e ∈ R.D ∧ e ≠ f := fun e f hef =>
    ⟨(G.eyes hef).1, (G.eyes hef).2.2.1⟩
  have fin : R.EyeLits g'.lt (heldLight (ruleTwo s2 F n) g') →
      R.EyeInv F (ruleTwo s2 F n) g' := fun q =>
    q.eyeInv (G.still hp hf hd q.old) hd' hrest'
  rcases hc with rfl | ⟨i, ho, hi⟩
  · exact Or.inl h
  by_cases hiD : i ∈ R.D
  · by_cases hey : ∃ f, R.Eyes i f
    · obtain ⟨f, hef⟩ := hey
      have hfe := hef.swap
      have hfi : f ≠ i := (hD f i hfe).2
      rcases hi with ⟨a0, a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inl (fin (Q.look_eye hef hD ho a0 a1 a2))
      by_cases hs : heldLight (ruleTwo s2 F n) g i = switchOff
      · -- the eye is chosen
        obtain ⟨hh, hoff, hfr'⟩ := Q.elected i f hef hs
        have hii : g.lt i = ready := by
          rcases Q.lights i f hef with ⟨a, b | b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b | b⟩ | ⟨a, b⟩
          · exact (clash hs b).elim
          · exact (clash hs b).elim
          · exact a
          all_goals exact (clash hs b).elim
        obtain ⟨-, hfD, -, hx1, hx2, hsum, hne⟩ := G.eyes hef
        have hHf : heldLight (ruleTwo s2 F n) g f = ready := by
          rcases Q.lights f i hfe with ⟨a, b⟩ | ⟨a, b | b | b | b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact (clash hfr' a).elim
          · exact b
          · exact absurd (Q.axis f i hfe b).1 hh.1
          · exact absurd (Q.balanced f i hfe b).1 hh.not_balanced
          · exact (hh.not_both hsum (Q.elected f i hfe b).1).elim
          all_goals exact (clash hfr' a).elim
        have only : ∀ j, j = R.a ∨ j = R.b → j ≠ i → j = f := fun j hj hji => by
          rcases hef with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hj with hj | hj
          · exact absurd (hj.trans e1.symm) hji
          · exact hj.trans e2.symm
          · exact hj.trans e2.symm
          · exact absurd (hj.trans e1.symm) hji
        have hF : 0 < F.card := by omega
        refine Or.inr (Or.inr ⟨g.pos, i, R.X, .mate f, G.switchInv hn hrest hp hf hd (m := f)
          (a1.trans hs) (a2.trans hs) (fun j hj hji => ?_) (fun j hj hji => ?_) hfD hfi hx1.ge
          ⟨hfi, hx2, fun j hji hj => ?_⟩ hx1 ⟨hx1, hx1, ?_⟩⟩)
        · rw [(ho j hji).1, (ho j hji).2]
          by_cases hab : j = R.a ∨ j = R.b
          · have := only j hab hji
            subst this
            exact Or.inr ⟨hab, Or.inl hfr', hHf.trans hfr'.symm⟩
          · push Not at hab
            exact Or.inl (Q.old j hj hab.1 hab.2)
        · rw [(ho j hji).1, (ho j hji).2]
          rcases Q.out j hj with ⟨a, b | b | b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact ⟨a, b⟩
          · exact (((Q.ends j hj (Or.inr b)).2 i f hef).elim (clash hii) (clash hii)).elim
          · exact (clash hii ((Q.middle j hj b).2.2 i f hef)).elim
          · exact (clash a (hoff j (Q.inter j hj a).1)).elim
          · exact (((Q.ends j hj (Or.inr b)).2 i f hef).elim (clash hii) (clash hii)).elim
        · by_cases hjD : j ∈ R.D
          · exact only j ((G.in_le hF hjD).2 hj) hji
          · have := G.far_out hn hjD
            have hC := two_lt_pairGap hF
            rw [hrest j hjD] at hj; linarith
        · rw [G.height i, G.height f]
          rcases lt_or_gt_of_ne hne with h1 | h1
          · exact Or.inr ⟨by linarith, le_rfl⟩
          · exact Or.inl ⟨by linarith, le_rfl⟩
      by_cases hm : heldLight (ruleTwo s2 F n) g i = move ∧ g.lt f = move
      · -- the walk starts
        obtain ⟨hB, hint, hend⟩ := Q.go i f hef hm.1
        have hHf : heldLight (ruleTwo s2 F n) g f = move := by
          rcases Q.lights f i hfe with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact (clash hm.2 a).elim
          · exact (clash hm.2 a).elim
          · exact (clash hm.2 a).elim
          · exact (clash hm.2 a).elim
          · exact b
        have hO : ∀ j, j ∉ R.D → g'.lt j = g.lt j ∧
            heldLight (ruleTwo s2 F n) g' j = heldLight (ruleTwo s2 F n) g j := fun j hj =>
          ho j fun h => hj (h ▸ hiD)
        have G' : R.Geo F (ruleTwo s2 F n) g' := G.still hp hf hd fun j hj ha hb => by
          have hji : j ≠ i := by rcases hef with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
          rw [(ho j hji).1, (ho j hji).2]; exact Q.old j hj ha hb
        refine Or.inr (Or.inl (G'.walkInv hn hrest' hd' (fun e' f' h' => ?_) hB
          (fun j hj => ?_) fun j hj hje => ?_))
        · rcases hef.only h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a1.trans hm.1, a2.trans hm.1⟩
          · exact ⟨(ho _ hfi).1.trans hm.2, (ho _ hfi).2.trans hHf⟩
        · rw [(hO j hj.1.1).1, (hO j hj.1.1).2]
          have hr := hend j hj
          rcases Q.out j hj.1.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact (clash hr a).elim
          · exact (clash hr a).elim
          · exact ⟨a, b⟩
        · rw [(hO j hj).1, (hO j hj).2]
          rcases Q.out j hj with ⟨a, b | b | b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact ⟨a, b⟩
          · exact absurd (Q.ends j hj (Or.inr b)).1 hje
          · exact (clash hm.2 ((Q.middle j hj b).2.2 f i hfe)).elim
          · exact absurd a (hint j (Q.inter j hj a).1)
          · exact absurd (Q.ends j hj (Or.inr b)).1 hje
      · exact Or.inl (fin (Q.take_eye hef hD ho a1 a2 hs fun x y => hm ⟨x, y⟩))
    · -- a robot that is already paired off
      have ha : i ≠ R.a := fun e => hey ⟨R.b, Or.inl ⟨e, rfl⟩⟩
      have hb : i ≠ R.b := fun e => hey ⟨R.a, Or.inr ⟨e, rfl⟩⟩
      obtain ⟨m1, m2⟩ := Q.old i hiD ha hb
      have ht : R.table g i = move := by
        unfold Round.table
        rw [ite_eq_left hiD, m1, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      have e : g'.lt i = g.lt i ∧
          heldLight (ruleTwo s2 F n) g' i = heldLight (ruleTwo s2 F n) g i := by
        rcases hi with ⟨-, a1, a2⟩ | ⟨a1, a2⟩
        · exact ⟨a1, a2.trans (ht.trans m2.symm)⟩
        · exact ⟨a1.trans (m2.trans m1.symm), a2⟩
      have e1 : g'.lt = g.lt := funext fun j => by
        by_cases hj : j = i
        · subst hj; exact e.1
        · exact (ho j hj).1
      have e2 : heldLight (ruleTwo s2 F n) g' = heldLight (ruleTwo s2 F n) g := funext fun j => by
        by_cases hj : j = i
        · subst hj; exact e.2
        · exact (ho j hj).2
      exact Or.inl (fin (by rw [e1, e2]; exact Q))
  · rcases hi with ⟨a0, a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl (fin (Q.look_out hiD hD ho a0 a1 a2))
    by_cases hs : heldLight (ruleTwo s2 F n) g i = switchOff
    · -- the robot on the axis is chosen
      obtain ⟨hN, hL', hsy⟩ := Q.middle i hiD hs
      have hF : 0 < F.card := by omega
      have hC := two_lt_pairGap hF
      have hsH : ∀ e f, R.Eyes e f → heldLight (ruleTwo s2 F n) g e = symmetry := fun e f hef => by
        have hl := hsy e f hef
        rcases Q.lights e f hef with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact (clash hl a).elim
        · exact (clash hl a).elim
        · exact b
        · exact (clash hl a).elim
        · exact (clash hl a).elim
      have hab : R.Eyes R.a R.b := Or.inl ⟨rfl, rfl⟩
      have hba : R.Eyes R.b R.a := Or.inr ⟨rfl, rfl⟩
      have hoff := (Q.axis _ _ hab (hsH _ _ hab)).2.1
      have hai : R.a ≠ i := fun e => hiD (e ▸ G.memA)
      have hbi : R.b ≠ i := fun e => hiD (e ▸ G.memB)
      have hfar := G.far_out hn hiD
      have hi1 : g.pos i 1 = R.p i 1 := by rw [hrest i hiD]
      have hi0 : g.pos i 0 = R.L := (G.height i).trans hL'
      refine Or.inr (Or.inr ⟨g.pos, i, R.X, .axis R.a R.b R.L (R.p i 1),
        G.switchInv hn hrest hp hf hd (m := R.a) (a1.trans hs) (a2.trans hs) (fun j hj hji => ?_)
          (fun j hj hji => ?_) G.memA hai (by linarith)
          ⟨hai, hbi, G.eyeA, G.eyeB, by rw [G.height]; exact G.below,
            by rw [G.height, G.height]; exact G.mirror, fun j hji hj => ?_, hfar,
            fun j hji hj => ?_⟩
          ⟨hi0, hi1⟩ (Or.inl ⟨hi0, hi0, by linarith, le_rfl, hi1.le⟩)⟩)
      · rw [(ho j hji).1, (ho j hji).2]
        by_cases ha : j = R.a
        · subst ha
          exact Or.inr ⟨Or.inl rfl, Or.inr (hsy _ _ hab), (hsH _ _ hab).trans (hsy _ _ hab).symm⟩
        by_cases hb : j = R.b
        · subst hb
          exact Or.inr ⟨Or.inr rfl, Or.inr (hsy _ _ hba), (hsH _ _ hba).trans (hsy _ _ hba).symm⟩
        exact Or.inl (Q.old j hj ha hb)
      · rw [(ho j hji).1, (ho j hji).2]
        have hla := hsy _ _ hab
        rcases Q.out j hj with ⟨a, b | b | b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨a, b⟩
        · exact (((Q.ends j hj (Or.inr b)).2 _ _ hab).elim (clash hla) (clash hla)).elim
        · obtain ⟨hNj, hLj, -⟩ := Q.middle j hj b
          exact absurd (G.fatStart.injective (ext2 (hLj.trans hL'.symm)
            (le_antisymm (hNj.2 i hiD) (hN.2 j hj)))) hji
        · exact (clash a (hoff j (Q.inter j hj a).1)).elim
        · exact (((Q.ends j hj (Or.inr b)).2 _ _ hab).elim (clash hla) (clash hla)).elim
      · by_cases hjD : j ∈ R.D
        · exact (G.in_le hF hjD).2 hj
        · have := G.far_out hn hjD
          rw [hrest j hjD] at hj; linarith
      · by_cases hjD : j ∈ R.D
        · linarith [(G.in_le hF hjD).1]
        · rw [hrest j hjD]; exact hN.2 j hjD
    · exact Or.inl (fin (Q.take_out hiD hD ho a1 a2 hs))

/-- **Obligation 7** of `TwoPhaseTwoRule` from the *Looks*: the eyes end their round. -/
theorem eyeProgress (hL : EyeLook) : EyeProgress := by
  intro s2 F n hn h3 R g fr tr ev hR hfr h
  have Q := fun t => (h t).lits
  have G := (h 0).geo
  have hab : R.Eyes R.a R.b := Or.inl ⟨rfl, rfl⟩
  have hba : R.Eyes R.b R.a := Or.inr ⟨rfl, rfl⟩
  have hED : ∀ e f, R.Eyes e f → e ∈ R.D := fun e f hef => (G.eyes hef).1
  -- one event keeps a light or puts the held one
  have hnext : ∀ t i, (g (t + 1)).lt i = (g t).lt i ∨
      (g (t + 1)).lt i = heldLight (ruleTwo s2 F n) (g t) i := fun t i => by
    obtain ⟨-, -, hc | ⟨j, ho, hj⟩⟩ := hL.effect hn h3 (hfr t) (h t) (hR.step t)
    · exact Or.inl (by rw [hc])
    · by_cases hij : i = j
      · subst hij
        exact hj.elim (fun hj => Or.inl hj.2.1) fun hj => Or.inr hj.1
      · exact Or.inl (ho i hij).1
  -- a property of the light of `i` that events keep and the table gives is reached for ever
  have settle : ∀ (i : Fin n) (S : Fin 10 → Prop) (T : ℕ),
      (∀ t, S ((g t).lt i) → S (heldLight (ruleTwo s2 F n) (g t) i)) →
      (∀ t ≥ T, ¬ S ((g t).lt i) → S (R.table (g t) i)) →
      ∃ T' ≥ T, ∀ t ≥ T', S ((g t).lt i) := by
    intro i S T hkeep hlook
    have hstay : ∀ k, S ((g k).lt i) → ∀ t ≥ k, S ((g t).lt i) := fun k hk t ht => by
      induction t, ht using Nat.le_induction with
      | base => exact hk
      | succ t _ ih =>
        rcases hnext t i with h1 | h1
        · rw [h1]; exact ih
        · rw [h1]; exact hkeep t ih
    obtain ⟨k, hk, hidle, hev⟩ := next_look hR i T
    by_cases hS : S ((g k).lt i)
    · exact ⟨k, hk, hstay k hS⟩
    · obtain ⟨⟨c, hc, hlt⟩, -⟩ := cycle hR hidle hev
      have ht : (g c).lt i = R.table (g k) i :=
        hlt.trans (hL s2 F n hn h3 R (g k) (fr k i) i (hfr k i) (h k)).1
      exact ⟨c, hk.trans hc.le, hstay c (by rw [ht]; exact hlook k hk hS)⟩
  have all : ∀ (S : Fin n → ℕ → Prop) (T : ℕ), (∀ i, ∃ T' ≥ T, ∀ t ≥ T', S i t) →
      ∃ T' ≥ T, ∀ t ≥ T', ∀ i, S i t := fun S T hS => by
    choose τ h1 h2 using hS
    exact ⟨max T (Finset.univ.sup τ), le_max_left _ _, fun t ht i => h2 i t
      ((Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans ht))⟩
  -- no eye stays `terminal`
  obtain ⟨T1, -, hT1⟩ := all (fun e t => (∃ f, R.Eyes e f) → (g t).lt e ≠ terminal) 0 fun e => by
    by_cases hey : ∃ f, R.Eyes e f
    swap; · exact ⟨0, le_rfl, fun _ _ h => absurd h hey⟩
    obtain ⟨f, hef⟩ := hey
    obtain ⟨T', h1, h2⟩ := settle e (fun x => x ≠ terminal) 0 (fun t ht hc => by
        rcases (Q t).lights e f hef with ⟨a, b⟩ | ⟨a, b | b | b | b⟩ | ⟨a, b⟩ | ⟨a, b | b⟩ | ⟨a, b⟩
        · exact ht a
        all_goals exact clash b hc) fun t _ ht => by
      rw [not_not] at ht
      unfold Round.table
      rw [ite_eq_left (hED e f hef), ite_eq_left ht]; decide
    exact ⟨T', h1, fun t ht _ => h2 t ht⟩
  -- nobody stays `interior`
  obtain ⟨T2, h12, hT2⟩ := all (fun i t => i ∉ R.D → (g t).lt i ≠ interior) T1 fun i => by
    by_cases hi : i ∈ R.D
    · exact ⟨T1, le_rfl, fun _ _ h => absurd hi h⟩
    obtain ⟨T', h1, h2⟩ := settle i (fun x => x ≠ interior) T1 (fun t ht hc => by
        rcases (Q t).out i hi with ⟨a, b | b | b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact clash b hc
        · exact clash b hc
        · exact clash b hc
        · exact ht a
        · exact clash b hc) fun t htT ht => by
      rw [not_not] at ht
      unfold Round.table
      rw [ite_eq_right hi, ite_eq_left ht, ite_eq_right fun hc => hT1 t htT R.a ⟨_, hab⟩ hc.1]; decide
    exact ⟨T', h1, fun t ht _ => h2 t ht⟩
  -- as long as some eye is neither `failed` nor `move`, the next column is `off`
  have hoff : ∀ t ≥ T2, ∀ e f, R.Eyes e f → ¬ ((g t).lt e = failed ∨ (g t).lt e = move) →
      R.AllOff (g t) := fun t ht e f hef hne i hi => by
    rcases (Q t).out i hi.1 with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
    · exact a
    · exact absurd a (hT2 t ht i hi.1)
    · exact absurd (((Q t).ends i hi.1 (Or.inl a)).2 e f hef) hne
  have hbal : ∀ t e f, R.Eyes e f → (g t).lt e = failed ∨ (g t).lt e = move → R.Balanced :=
    fun t e f hef hx => by
      rcases (Q t).lights e f hef with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b | b⟩ | ⟨a, b⟩
      · exact (hx.elim (clash a) (clash a)).elim
      · exact (hx.elim (clash a) (clash a)).elim
      · exact (hx.elim (clash a) (clash a)).elim
      · exact ((Q t).balanced e f hef b).1
      · exact ((Q t).go e f hef b).1
      · exact ((Q t).go e f hef b).1
  have hsym : ∀ t e f, R.Eyes e f → (g t).lt e = symmetry → R.OnAxis := fun t e f hef hx => by
    rcases (Q t).lights e f hef with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact (clash hx a).elim
    · exact (clash hx a).elim
    · exact ((Q t).axis e f hef b).1
    · exact (clash hx a).elim
    · exact (clash hx a).elim
  -- the lights of an eye from `T1` on
  have h5 : ∀ t ≥ T1, ∀ e f, R.Eyes e f → (g t).lt e = ready ∨ (g t).lt e = symmetry ∨
      (g t).lt e = failed ∨ (g t).lt e = move := fun t ht e f hef => by
    rcases (Q t).lights e f hef with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact absurd a (hT1 t ht e ⟨f, hef⟩)
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr a))
  by_cases hA : R.OnAxis
  · -- somebody is on the axis
    have hnf : ∀ t e f, R.Eyes e f → ¬ ((g t).lt e = failed ∨ (g t).lt e = move) :=
      fun t e f hef hx => (hbal t e f hef hx).1 hA
    obtain ⟨T3, h23, hT3⟩ := all (fun e t => (∃ f, R.Eyes e f) → (g t).lt e = symmetry) T2
      fun e => by
        by_cases hey : ∃ f, R.Eyes e f
        swap; · exact ⟨T2, le_rfl, fun _ _ h => absurd h hey⟩
        obtain ⟨f, hef⟩ := hey
        obtain ⟨T', h1, h2⟩ := settle e (fun x => x = symmetry) T2 (fun t ht => by
            rcases (Q t).lights e f hef with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact (clash ht a).elim
            · exact (clash ht a).elim
            · exact b
            · exact (clash ht a).elim
            · exact (clash ht a).elim) fun t htT ht => by
          have hr : (g t).lt e = ready := by
            rcases h5 t (h12.trans htT) e f hef with a | a | a
            · exact a
            · exact absurd a ht
            · exact absurd a (hnf t e f hef)
          have hm : ∀ f', R.Eyes e f' → (g t).lt f' = ready ∨ (g t).lt f' = symmetry ∨
              (g t).lt f' = failed := fun f' h' => by
            rcases h5 t (h12.trans htT) f' e h'.swap with a | a | a | a
            · exact Or.inl a
            · exact Or.inr (Or.inl a)
            · exact Or.inr (Or.inr a)
            · exact absurd (Or.inr a) (hnf t f' e h'.swap)
          unfold Round.table
          rw [ite_eq_left (hED e f hef), ite_eq_right (hT1 t (h12.trans htT) e ⟨f, hef⟩), ite_eq_left hr,
            ite_eq_left ⟨hm, hoff t htT e f hef (hnf t e f hef)⟩, ite_eq_left hA]
        exact ⟨T', h1, fun t ht _ => h2 t ht⟩
    obtain ⟨m, hm, hmL⟩ := hA
    have hoffm : ∀ t ≥ T3, (g t).lt m = off := fun t ht =>
      hoff t (h23.trans ht) R.a R.b hab (hnf t _ _ hab) m hm
    obtain ⟨T4, h34, hT4⟩ := settle m (fun x => x = switchOff) T3 (fun t ht => by
        rcases (Q t).out m hm.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> exact (clash ht a).elim)
      fun t ht _ => by
        have hsa := hT3 t ht R.a ⟨_, hab⟩
        have hsb := hT3 t ht R.b ⟨_, hba⟩
        unfold Round.table
        rw [ite_eq_right hm.1, ite_eq_right fun hc => clash (hoffm t ht) hc, ite_eq_left (hoffm t ht),
          ite_eq_right fun hc => clash hsa hc.2.1, ite_eq_left ⟨hm, hmL, hsa, hsb⟩]
    exact clash (hT4 T4 le_rfl) (hoffm T4 h34)
  by_cases hB : R.Balanced
  · -- the next column is symmetric
    obtain ⟨r, -, hr, -⟩ := G.column
    have hgo : ∀ t e f, R.Eyes e f → (g t).lt e = move → ∀ i, R.IsEnd i → (g t).lt i = ready :=
      fun t e f hef hx => by
        rcases (Q t).lights e f hef with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact (clash hx a).elim
        · exact (clash hx a).elim
        · exact (clash hx a).elim
        · exact (clash hx a).elim
        · exact ((Q t).go e f hef b).2.2
    obtain ⟨T3, h23, hT3⟩ := all (fun e t => (∃ f, R.Eyes e f) →
        (g t).lt e = failed ∨ (g t).lt e = move) T2 fun e => by
      by_cases hey : ∃ f, R.Eyes e f
      swap; · exact ⟨T2, le_rfl, fun _ _ h => absurd h hey⟩
      obtain ⟨f, hef⟩ := hey
      obtain ⟨T', h1, h2⟩ := settle e (fun x => x = failed ∨ x = move) T2 (fun t ht => by
          rcases (Q t).lights e f hef with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact (ht.elim (clash a) (clash a)).elim
          · exact (ht.elim (clash a) (clash a)).elim
          · exact (ht.elim (clash a) (clash a)).elim
          · exact b
          · exact Or.inr b) fun t htT ht => by
        have hr' : (g t).lt e = ready := by
          rcases h5 t (h12.trans htT) e f hef with a | a | a
          · exact a
          · exact absurd (hsym t e f hef a) hA
          · exact absurd a ht
        have hm : ∀ f', R.Eyes e f' → (g t).lt f' = ready ∨ (g t).lt f' = symmetry ∨
            (g t).lt f' = failed := fun f' h' => by
          rcases h5 t (h12.trans htT) f' e h'.swap with a | a | a | a
          · exact Or.inl a
          · exact Or.inr (Or.inl a)
          · exact Or.inr (Or.inr a)
          · exact absurd (((Q t).ends r hr.1.1
              (Or.inl (hgo t f' e h'.swap a r hr))).2 e f hef) ht
        refine Or.inl ?_
        unfold Round.table
        rw [ite_eq_left (hED e f hef), ite_eq_right (hT1 t (h12.trans htT) e ⟨f, hef⟩), ite_eq_left hr',
          ite_eq_left ⟨hm, hoff t htT e f hef ht⟩, ite_eq_right hA, ite_eq_left hB]
      exact ⟨T', h1, fun t ht _ => h2 t ht⟩
    obtain ⟨T4, h34, hT4⟩ := all (fun i t => R.IsEnd i → (g t).lt i = ready) T3 fun i => by
      by_cases hi : R.IsEnd i
      swap; · exact ⟨T3, le_rfl, fun _ _ h => absurd h hi⟩
      obtain ⟨T', h1, h2⟩ := settle i (fun x => x = ready) T3 (fun t ht => by
          rcases (Q t).out i hi.1.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact (clash ht a).elim
          · exact (clash ht a).elim
          · exact b) fun t htT ht => by
        have ho : (g t).lt i = off := by
          rcases (Q t).out i hi.1.1 with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
          · exact a
          · exact absurd a (hT2 t (h23.trans htT) i hi.1.1)
          · exact absurd a ht
        have hfl : ∀ e f, R.Eyes e f → (g t).lt e = failed := fun e f hef =>
          (hT3 t htT e ⟨f, hef⟩).resolve_right fun hx => ht (hgo t e f hef hx i hi)
        unfold Round.table
        rw [ite_eq_right hi.1.1, ite_eq_right fun hc => clash ho hc, ite_eq_left ho,
          ite_eq_left ⟨hi, hfl _ _ hab, hfl _ _ hba⟩]
      exact ⟨T', h1, fun t ht _ => h2 t ht⟩
    obtain ⟨T5, -, hT5⟩ := all (fun e t => (∃ f, R.Eyes e f) → (g t).lt e = move) T4 fun e => by
      by_cases hey : ∃ f, R.Eyes e f
      swap; · exact ⟨T4, le_rfl, fun _ _ h => absurd h hey⟩
      obtain ⟨f, hef⟩ := hey
      obtain ⟨T', h1, h2⟩ := settle e (fun x => x = move) T4 (fun t ht => by
          rcases (Q t).lights e f hef with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact (clash ht a).elim
          · exact (clash ht a).elim
          · exact (clash ht a).elim
          · exact (clash ht a).elim
          · exact b) fun t htT ht => by
        have hx : (g t).lt e = failed :=
          (hT3 t (h34.trans htT) e ⟨f, hef⟩).resolve_right ht
        unfold Round.table
        rw [ite_eq_left (hED e f hef), ite_eq_right fun hc => clash hx hc, ite_eq_right fun hc => clash hx hc,
          ite_eq_left hx, ite_eq_left (hT4 t htT)]
      exact ⟨T', h1, fun t ht _ => h2 t ht⟩
    exact (h T5).notBoth ⟨hT5 T5 le_rfl _ ⟨_, hab⟩, hT5 T5 le_rfl _ ⟨_, hba⟩⟩
  · -- one eye is chosen
    obtain ⟨e, f, hef, hH⟩ := G.exists_heavy hA hB
    have hrd : ∀ t ≥ T1, ∀ e f, R.Eyes e f → (g t).lt e = ready := fun t ht e f hef => by
      rcases h5 t ht e f hef with a | a | a
      · exact a
      · exact absurd (hsym t e f hef a) hA
      · exact absurd (hbal t e f hef a) hB
    obtain ⟨T3, h23, hT3⟩ := settle e (fun x => x = switchOff) T2 (fun t ht => by
        rcases (Q t).lights e f hef with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
          exact (clash ht a).elim) fun t htT _ => by
      have hr := hrd t (h12.trans htT) e f hef
      unfold Round.table
      rw [ite_eq_left (hED e f hef), ite_eq_right (hT1 t (h12.trans htT) e ⟨f, hef⟩), ite_eq_left hr,
        ite_eq_left ⟨fun f' h' => Or.inl (hrd t (h12.trans htT) f' e h'.swap),
          hoff t htT e f hef fun hx => hx.elim (clash hr) (clash hr)⟩,
        ite_eq_right hA, ite_eq_right hB, ite_eq_left hH]
    exact clash (hT3 T3 le_rfl) (hrd T3 (h12.trans h23) e f hef)

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
