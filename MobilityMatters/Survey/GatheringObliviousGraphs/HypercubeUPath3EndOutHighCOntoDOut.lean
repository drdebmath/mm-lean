module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Doutviewbit
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupDoutrangetwo
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre moves onto an endpoint, the distance-2 pair leaves the square

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1448
(`path3_bad_endOut_high_cOnto`, `HypercubeUPath3EndOutHighCOnto.lean`), split by the answer `D` of
the rule at the distance-2 pair reached when the centre robot joins an endpoint: robot at
`flipR y a`, frame `1`, occupied `flipR y a`, `flipR y b` (the centre `y` empty).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the centre moves onto an endpoint, the distance-2 pair leaves the square | `path3_bad_endOut_high_cOnto_dOut` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOntoDOut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Two words are `dOutFar` when they differ in two distinct coordinates (shared `outFar`). -/
abbrev dOutFar {d : ℕ} (p q : Fin d → Bool) : Prop :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar.outFar p q

/-- `dOutFar` is symmetric: if `p` and `q` differ in two distinct coordinates, then so do `q` and `p`, with the same witnessing indices `i` and `j`. -/
private theorem dOutFarSymm {d : ℕ} {p q : Fin d → Bool} (h : dOutFar p q) :
    dOutFar q p := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, hi.symm, hj.symm⟩

/-- No word is `dOutFar` from itself: a coordinate cannot differ from itself, so the two distinct witnessing indices required by `dOutFar p p` cannot exist. -/
private theorem dOutFarIrrefl {d : ℕ} (p : Fin d → Bool) : ¬ dOutFar p p := by
  rintro ⟨i, j, hij, hi, hj⟩
  exact hi rfl

/-- Flipping a single coordinate of `p`, at `i`, gives a word that is not `dOutFar` from `p`: any two coordinates where the flipped word differs from `p` would both have to be `i`, contradicting their distinctness. -/
private theorem dOutFarFlip {d : ℕ} (p : Fin d → Bool) (i : Fin d) :
    ¬ dOutFar (flipR p i) p :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar.outFar_flip p i

/-- If `p` and `q` are not `dOutFar`, they differ in at most one coordinate, so either `p = q` or `p` is obtained from `q` by flipping exactly one coordinate `i`, i.e. `p = flipR q i`. -/
private theorem dOutEqOrFlip {d : ℕ} {p q : Fin d → Bool} (h : ¬ dOutFar p q) :
    p = q ∨ ∃ i, p = flipR q i :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar.out_eq_or_flip h

/-- For distinct coordinates `i ≠ j`, the two neighbours `flipR p i` and `flipR p j` of `p` are `dOutFar`: they differ at `i` and at `j`. -/
private theorem dOutFarNeighbors {d : ℕ} (p : Fin d → Bool) {i j : Fin d}
    (hij : i ≠ j) : dOutFar (flipR p i) (flipR p j) := by
  refine ⟨i, j, hij, ?_, ?_⟩
  · rw [flipR_self, flipR_of_ne p hij]
    cases p i <;> decide
  · rw [flipR_of_ne p hij.symm, flipR_self]
    cases p j <;> decide

/-- Flipping `p` at `n` and flipping `p` first at `i` and then at `j`, with `i`, `j`, `n` pairwise distinct in the stated senses (`i ≠ j`, `i ≠ n`, `j ≠ n`), yields two words that are `dOutFar`, witnessed by the coordinates `i` and `j`. -/
private theorem dOutFarAfterFlip {d : ℕ} (p : Fin d → Bool) {i j n : Fin d}
    (hij : i ≠ j) (hin : i ≠ n) (hjn : j ≠ n) :
    dOutFar (flipR p n) (flipR (flipR p i) j) := by
  refine ⟨i, j, hij, ?_, ?_⟩
  · rw [flipR_of_ne p hin, flipR_of_ne _ hij, flipR_self]
    cases p i <;> decide
  · rw [flipR_of_ne p hjn, flipR_self, flipR_of_ne p hij.symm]
    cases p j <;> decide

/-- The destination `hdest p π (some j)` of a robot at `p` whose rule answer is `some j` in frame `π` is the word obtained from `p` by flipping the coordinate `π j`. -/
private theorem dOutDest {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip.hdest_some_xor p π j

private theorem dOutViewBit {d k : ℕ} (c : Fin k → (Fin d → Bool)) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Doutviewbit.hview_none_bit c p π z

private theorem dOutViewMarks {d k : ℕ} {c : Fin k → (Fin d → Bool)}
    {p : Fin d → Bool} {π : Equiv.Perm (Fin d)} {a b : Fin d} (mid : Prop)
    (hr : ∀ w, (∃ r, c r = w) ↔
      w = p ∨ (mid ∧ w = flipR p (π a)) ∨ w = flipR (flipR p (π a)) (π b))
    (z : Fin d → Bool) :
    (∃ r, c r = hframe p π z) ↔
      z = (fun _ => false) ∨ (mid ∧ z = unitW a) ∨ z = flipR (unitW a) b :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar.out_view_marks mid hr z

private theorem dOutSameView {d k l : ℕ} {c : Fin k → (Fin d → Bool)}
    {c' : Fin l → (Fin d → Bool)} {p p' : Fin d → Bool}
    {π π' : Equiv.Perm (Fin d)} {a b : Fin d} {mid : Prop}
    (hr : ∀ w, (∃ r, c r = w) ↔
      w = p ∨ (mid ∧ w = flipR p (π a)) ∨ w = flipR (flipR p (π a)) (π b))
    (hr' : ∀ w, (∃ r, c' r = w) ↔
      w = p' ∨ (mid ∧ w = flipR p' (π' a)) ∨ w = flipR (flipR p' (π' a)) (π' b)) :
    hview .none c p π = hview .none c' p' π' := by
  funext z
  have h := (dOutViewMarks mid hr z).trans (dOutViewMarks mid hr' z).symm
  rw [dOutViewBit c p π z, dOutViewBit c' p' π' z]
  exact if_congr h rfl rfl

private theorem dOutRangeTwo {α : Type*} (x y w : α) :
    (∃ r : Fin 2, (![x, y] : Fin 2 → α) r = w) ↔ w = x ∨ w = y :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupDoutrangetwo.range_two x y w

private theorem dOutRangeThree {α : Type*} (x y z w : α) :
    (∃ r : Fin 3, (![x, y, z] : Fin 3 → α) r = w) ↔ w = x ∨ w = y ∨ w = z :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupDoutrangetwo.range_three x y z w

def dOutSpread {d k : ℕ} (c : Fin k → (Fin d → Bool)) : Prop :=
  ∃ r l, dOutFar (c r) (c l)

def dOutAdvance {d k : ℕ} (u : HRule) (c : Fin k → (Fin d → Bool))
    (r : Fin k) (π : Equiv.Perm (Fin d)) : Fin k → (Fin d → Bool) :=
  Function.update c r (hdest (c r) π (u.move d (hview .none c (c r) π)))

private theorem dOutPreserve {d k : ℕ} (u : HRule) (y : Fin d → Bool)
    (a b e g : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hga : g ≠ a) (hgb : g ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hD : u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some g)
    (c : Fin k → (Fin d → Bool)) (r : Fin k) (hc : dOutSpread c) :
    ∃ π : Equiv.Perm (Fin d), dOutSpread (dOutAdvance u c r π) := by
  classical
  let c₁ := dOutAdvance u c r 1
  by_cases h₁ : dOutSpread c₁
  · exact ⟨1, h₁⟩
  have hbad (l m : Fin k) : ¬ dOutFar (c₁ l) (c₁ m) :=
    fun h => h₁ ⟨l, m, h⟩
  have hidle (l : Fin k) (hl : l ≠ r) : c₁ l = c l := by
    simp only [c₁, dOutAdvance, Function.update_of_ne hl]
  obtain ⟨l, hl, hfar⟩ : ∃ l, l ≠ r ∧ dOutFar (c r) (c l) := by
    obtain ⟨m, n, hmn⟩ := hc
    by_cases hm : m = r
    · subst m
      refine ⟨n, ?_, hmn⟩
      rintro rfl
      exact dOutFarIrrefl _ hmn
    · by_cases hn : n = r
      · subst n
        exact ⟨m, hm, dOutFarSymm hmn⟩
      · exact False.elim (hbad m n (by rwa [hidle m hm, hidle n hn]))
  let p := c r
  let s := hdest p 1 (u.move d (hview .none c p 1))
  have hactive : c₁ r = s := by
    simp only [c₁, dOutAdvance, Function.update_self, s, p]
  have hsfar : ¬ dOutFar (c l) s := by
    simpa only [hidle l hl, hactive] using hbad l r
  obtain ⟨i, hsi⟩ : ∃ i, s = flipR p i := by
    cases hmove : u.move d (hview .none c p 1) with
    | none =>
      have hs : s = p := by simp only [s, hmove, hdest]
      exact False.elim (hsfar (by rw [hs]; exact dOutFarSymm hfar))
    | some i =>
      refine ⟨i, ?_⟩
      change hdest p 1 (u.move d (hview .none c p 1)) = flipR p i
      rw [hmove, dOutDest] <;> rfl
  rcases dOutEqOrFlip hsfar with hls | ⟨j, hqj⟩
  · exact False.elim (dOutFarFlip p i (by
      simpa only [hls, hsi] using dOutFarSymm hfar))
  have hq : c l = flipR (flipR p i) j := by
    simpa only [hsi] using hqj
  have hij : i ≠ j := by
    intro he
    subst j
    have heq : c l = p := hq.trans (flipR_flipR p i)
    exact dOutFarIrrefl p (by simpa only [heq] using hfar)
  have hidleRange (m : Fin k) (hm : m ≠ r) : c m = s ∨ c m = c l := by
    have hms : ¬ dOutFar (c m) s := by
      simpa only [hidle m hm, hactive] using hbad m r
    rcases dOutEqOrFlip hms with he | ⟨n, hn⟩
    · exact Or.inl he
    · by_cases hnj : n = j
      · rw [hnj] at hn
        exact Or.inr (hn.trans hqj.symm)
      · exfalso
        apply hbad m l
        rw [hidle m hm, hidle l hl, hn, hqj]
        exact dOutFarNeighbors s hnj
  obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
  have hsπ : flipR p (π a) = s := by simpa only [ha] using hsi.symm
  have hqπ : flipR (flipR p (π a)) (π b) = c l := by
    simpa only [ha, hb] using hq.symm
  obtain ⟨n, hna, hnb, hn⟩ :
      ∃ n, n ≠ a ∧ n ≠ b ∧ u.move d (hview .none c p π) = some n := by
    by_cases hmid : ∃ m, m ≠ r ∧ c m = s
    · have hr (w : Fin d → Bool) : (∃ m, c m = w) ↔ w = p ∨ w = s ∨ w = c l := by
        constructor
        · rintro ⟨m, rfl⟩
          by_cases hm : m = r
          · exact Or.inl (congrArg c hm)
          · exact Or.inr (hidleRange m hm)
        · rintro (rfl | rfl | rfl)
          · exact ⟨r, rfl⟩
          · obtain ⟨m, _, hm⟩ := hmid
            exact ⟨m, hm⟩
          · exact ⟨l, rfl⟩
      have hv : hview .none c p π = hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
        apply dOutSameView (a := a) (b := b) (mid := True)
        · intro w
          rw [hqπ, hsπ]
          simpa only [true_and] using hr w
        · intro w
          change _ ↔ w = flipR y a ∨ (True ∧ w = flipR (flipR y a) a) ∨
            w = flipR (flipR (flipR y a) a) b
          simpa only [true_and, flipR_flipR] using dOutRangeThree (flipR y a) y (flipR y b) w
      exact ⟨e, hea, heb, by simpa only [hv] using hE⟩
    · have hr (w : Fin d → Bool) : (∃ m, c m = w) ↔ w = p ∨ w = c l := by
        constructor
        · rintro ⟨m, rfl⟩
          by_cases hm : m = r
          · exact Or.inl (congrArg c hm)
          · exact Or.inr ((hidleRange m hm).resolve_left (fun he => hmid ⟨m, hm, he⟩))
        · rintro (rfl | rfl)
          · exact ⟨r, rfl⟩
          · exact ⟨l, rfl⟩
      have hv : hview .none c p π = hview .none ![flipR y a, flipR y b] (flipR y a) 1 := by
        apply dOutSameView (a := a) (b := b) (mid := False)
        · intro w
          rw [hqπ]
          simpa only [false_and, false_or] using hr w
        · intro w
          change _ ↔ w = flipR y a ∨ (False ∧ w = flipR (flipR y a) a) ∨
            w = flipR (flipR (flipR y a) a) b
          simpa only [false_and, false_or, flipR_flipR] using dOutRangeTwo (flipR y a) (flipR y b) w
      exact ⟨g, hga, hgb, by simpa only [hv] using hD⟩
  have hin : i ≠ π n := fun h => hna (π.injective (h.symm.trans ha.symm))
  have hjn : j ≠ π n := fun h => hnb (π.injective (h.symm.trans hb.symm))
  refine ⟨π, r, l, ?_⟩
  simp only [dOutAdvance, Function.update_self, Function.update_of_ne hl]
  change dOutFar (hdest p π (u.move d (hview .none c p π))) (c l)
  rw [hn, dOutDest, hq]
  exact dOutFarAfterFlip p hij hin hjn

def dOutTurn (t : ℕ) : Fin 3 :=
  ⟨t % 3, Nat.mod_lt _ (by decide)⟩

open MobilityMatters.Schedule in
private theorem dOutScheduleOk :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({dOutTurn t} : Set (Fin 3))) := by
  show IsSequential (fun t => ({dOutTurn t} : Set (Fin 3))) ∧
    RoundRobin (fun t => ({dOutTurn t} : Set (Fin 3)))
  refine ⟨⟨fun t => ⟨dOutTurn t, rfl⟩, fun j t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨3 * t + j.val, by omega, ?_⟩
    show j ∈ ({dOutTurn (3 * t + j.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change j.val = (3 * t + j.val) % 3
    have hj := j.isLt
    omega
  · show ({dOutTurn t} : Set (Fin 3)) = {(1 : Equiv.Perm (Fin 3)) j}
    congr 1
    exact Fin.ext hj

/-- The robot of the distance-2 pair leaves the square, along `g ∉ {a, b}`. -/
theorem path3_bad_endOut_high_cOnto_dOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some a ∨
      u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some b)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b)
    (hD : u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some g) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  classical
  have hk : 1 ≤ (3 : ℕ) := by decide
  let c : Fin 3 → (Fin d → Bool) := ![flipR y a, y, flipR y b]
  have hstart : dOutSpread c := ⟨0, 2, dOutFarNeighbors y hab⟩
  have good (p : Fin 3 → (Fin d → Bool)) (r : Fin 3) (hp : dOutSpread p) :
      ∃ π : Equiv.Perm (Fin d), dOutSpread (dOutAdvance u p r π) :=
    dOutPreserve u y a b e g hab hea heb hga hgb hE hD p r hp
  let frameFor (p : Fin 3 → (Fin d → Bool)) (r : Fin 3) : Equiv.Perm (Fin d) :=
    if hp : dOutSpread p then Classical.choose (good p r hp) else 1
  let pos : ℕ → Fin 3 → (Fin d → Bool) :=
    Nat.rec c (fun t p => dOutAdvance u p (dOutTurn t) (frameFor p (dOutTurn t)))
  have hstep (t : ℕ) :
      pos (t + 1) = dOutAdvance u (pos t) (dOutTurn t) (frameFor (pos t) (dOutTurn t)) := rfl
  have hpos (t : ℕ) : dOutSpread (pos t) := by
    induction t with
    | zero => exact hstart
    | succ t ih =>
      rw [hstep t]
      simpa only [frameFor, dif_pos ih] using Classical.choose_spec (good (pos t) (dOutTurn t) ih)
  refine ⟨3, hk, c, ?_, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro hsol
    let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, hk, c⟩ u :=
      { pos := pos
        active := fun t => {dOutTurn t}
        frame := fun t _ => frameFor (pos t) (dOutTurn t)
        start := rfl
        step_active := by
          intro t j hj
          change j ∈ ({dOutTurn t} : Set (Fin 3)) at hj
          have he : j = dOutTurn t := Set.mem_singleton_iff.mp hj
          subst j
          change pos (t + 1) (dOutTurn t) =
            hdest (pos t (dOutTurn t)) (frameFor (pos t) (dOutTurn t))
              (u.move d (hview .none (pos t) (pos t (dOutTurn t)) (frameFor (pos t) (dOutTurn t))))
          simp only [hstep t, dOutAdvance, Function.update_self]
        step_idle := by
          intro t j hj
          change j ∉ ({dOutTurn t} : Set (Fin 3)) at hj
          have he : j ≠ dOutTurn t := fun h => hj (Set.mem_singleton_iff.mpr h)
          change pos (t + 1) j = pos t j
          simp only [hstep t, dOutAdvance, Function.update_of_ne he]
        sched := dOutScheduleOk }
    have hnever (t : ℕ) : ¬ Gathered (pos t) := by
      intro hg
      obtain ⟨i, j, hij⟩ := hpos t
      have he : pos t i = pos t j := hg i j
      exact dOutFarIrrefl _ (by simpa only [he] using hij)
    exact (not_gathers_of_forall hnever) (hsol.2 run)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOntoDOut
