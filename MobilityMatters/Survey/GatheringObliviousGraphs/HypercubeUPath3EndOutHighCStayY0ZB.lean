module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers09

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre stays twice, the endpoint `flipR y b` then moves onto the centre

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1493
(`path3_bad_endOut_high_cStay_yStay`, `HypercubeUPath3EndOutHighCStayY0.lean`), split by the
answer `Z` of the rule at the other endpoint `flipR y b` (frame `1`) in `Q1`: occupied
`flipR (flipR y a) e`, `y`, `flipR y b`; relative occupancy of `flipR y b` is `{0, b, a+b+e}`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, `Z` zOnto | `path3_bad_endOut_high_cStay_yStay_zOnto` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayY0ZB

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A word of length `d`: a function assigning a `Bool` coordinate to each `i : Fin d`. -/
abbrev WordZB (d : ℕ) := Fin d → Bool
/-- A frame on dimension `d`: a permutation `Equiv.Perm (Fin d)` of the coordinates. -/
abbrev FrameZB (d : ℕ) := Equiv.Perm (Fin d)

/-- Flipping the word `p` at the coordinate `i` negates the coordinate at `i` itself. -/
private theorem flipAtZB {d : ℕ} (p : WordZB d) (i : Fin d) :
    flipR p i i = !(p i) := by
  cases h : p i <;> simp [flipR, h]

/-- If `h : j ≠ i`, flipping the word `p` at `i` leaves the coordinate at `j` unchanged. -/
private theorem flipOffZB {d : ℕ} (p : WordZB d) {i j : Fin d} (h : j ≠ i) :
    flipR p i j = p j := by
  cases hp : p j <;> simp [flipR, hp, h]

/-- Flipping the word `p` at `i` and then flipping the result at `i` again restores `p`. -/
private theorem flipBackZB {d : ℕ} (p : WordZB d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext j
  by_cases h : j = i
  · subst j
    rw [flipAtZB, flipAtZB]
    cases p i <;> rfl
  · simp only [flipOffZB _ h]

/-- Flipping the word `p` at `i` and then at `j` gives the same word as flipping at `j` and then at `i`. -/
private theorem flipCommZB {d : ℕ} (p : WordZB d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  unfold flipR
  cases p l <;> cases decide (l = i) <;> cases decide (l = j) <;> rfl

/-- The words `p` and `q` are separated when there are distinct coordinates `i` and `j` at which they differ: `i ≠ j`, `p i ≠ q i`, and `p j ≠ q j`. -/
def separatedZB {d : ℕ} (p q : WordZB d) : Prop :=
  ∃ i j : Fin d, i ≠ j ∧ p i ≠ q i ∧ p j ≠ q j

/-- Separation is symmetric: from `h : separatedZB p q` it follows that `separatedZB q p`, witnessed by the same distinct coordinates. -/
private theorem sepSymZB {d : ℕ} {p q : WordZB d} (h : separatedZB p q) :
    separatedZB q p := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, Ne.symm hi, Ne.symm hj⟩

/-- A word `p` is not separated from itself, since no coordinate differs from itself. -/
private theorem sepReflZB {d : ℕ} (p : WordZB d) : ¬ separatedZB p p := by
  rintro ⟨_, _, _, hi, _⟩
  exact hi rfl

/-- If `h : i ≠ j`, then `p` and the word obtained by flipping `p` at `i` and then at `j` are separated, witnessed by the coordinates `i` and `j`. -/
private theorem sepDoubleZB {d : ℕ} (p : WordZB d) {i j : Fin d} (h : i ≠ j) :
    separatedZB p (flipR (flipR p i) j) := by
  refine ⟨i, j, h, ?_, ?_⟩
  · rw [flipOffZB _ h, flipAtZB]
    cases p i <;> decide
  · rw [flipAtZB, flipOffZB _ (Ne.symm h)]
    cases p j <;> decide

/-- If `h : i ≠ j`, then the words obtained by flipping `p` at `i` and at `j` are separated, witnessed by the coordinates `i` and `j`. -/
private theorem sepForkZB {d : ℕ} (p : WordZB d) {i j : Fin d} (h : i ≠ j) :
    separatedZB (flipR p i) (flipR p j) := by
  refine ⟨i, j, h, ?_, ?_⟩
  · rw [flipAtZB, flipOffZB _ h]
    cases p i <;> decide
  · rw [flipOffZB _ (Ne.symm h), flipAtZB]
    cases p j <;> decide

/-- A word `p` is not separated from the word obtained by flipping `p` at the single coordinate `i`, since the two words differ in at most that one coordinate. -/
private theorem sepSingleZB {d : ℕ} (p : WordZB d) (i : Fin d) :
    ¬ separatedZB p (flipR p i) := by
  rintro ⟨j, l, hjl, hj, hl⟩
  by_cases h : j = i
  · subst j
    exact hl (flipOffZB p (Ne.symm hjl)).symm
  · exact hj (flipOffZB p h).symm

/-- If `h : ¬ separatedZB p q`, then `p` and `q` differ in at most one coordinate: either `p = q`, or there is a coordinate `i` with `q = flipR p i`. -/
private theorem eqOrFlipZB {d : ℕ} {p q : WordZB d} (h : ¬ separatedZB p q) :
    p = q ∨ ∃ i, q = flipR p i := by
  classical
  by_cases heq : p = q
  · exact Or.inl heq
  right
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
    by_contra hn
    exact heq (funext fun j => by
      by_contra hj
      exact hn ⟨j, hj⟩)
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    rw [flipAtZB]
    cases hp : p i <;> cases hq : q i <;> simp_all
  · rw [flipOffZB _ hj]
    by_contra hn
    exact h ⟨i, j, Ne.symm hj, hi, Ne.symm hn⟩

/-- Framing preserves separation: if `h : separatedZB p q`, then `hframe s π p` and `hframe s π q` are separated, with the witnessing coordinates sent by `π`. -/
private theorem frameSepZB {d : ℕ} (s : WordZB d) (π : FrameZB d)
    {p q : WordZB d} (h : separatedZB p q) :
    separatedZB (hframe s π p) (hframe s π q) := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  refine ⟨π i, π j, fun he => hij (π.injective he), ?_, ?_⟩
  · intro he
    apply hi
    apply Helpers09.xor_cancel_left (s (π i))
    simpa only [hframe, Equiv.symm_apply_apply] using he
  · intro he
    apply hj
    apply Helpers09.xor_cancel_left (s (π j))
    simpa only [hframe, Equiv.symm_apply_apply] using he

/-- The coordinate `j` is the preimage of `i` under `π` exactly when `i = π j`: `π.symm i = j` if and only if `i = π j`. -/
private theorem inverseEqZB {d : ℕ} (π : FrameZB d) (i j : Fin d) :
    π.symm i = j ↔ i = π j := by
  constructor
  · intro h
    simpa only [Equiv.apply_symm_apply] using congrArg π h
  · intro h
    simpa only [Equiv.symm_apply_apply] using congrArg π.symm h

/-- Framing commutes with flipping, up to `π`: framing `flipR p j` through `s` and `π` gives `flipR (hframe s π p) (π j)`, so the flipped coordinate `j` becomes `π j` in the framed word. -/
private theorem frameFlipZB {d : ℕ} (s p : WordZB d) (π : FrameZB d) (j : Fin d) :
    hframe s π (flipR p j) = flipR (hframe s π p) (π j) := by
  funext i
  simp only [hframe, flipR, inverseEqZB]
  cases s i <;> cases p (π.symm i) <;> cases decide (i = π j) <;> rfl

/-- Frames compose: framing `z` through the offset `hframe s π p` and the composed frame `f.trans π` equals framing `z` through `p` and `f` and then framing the result through `s` and `π`: `hframe (hframe s π p) (f.trans π) z = hframe s π (hframe p f z)`. -/
private theorem frameCompZB {d : ℕ} (s p : WordZB d) (π f : FrameZB d) (z : WordZB d) :
    hframe (hframe s π p) (f.trans π) z = hframe s π (hframe p f z) := by
  funext i
  change xor (xor (s i) (p (π.symm i))) (z (f.symm (π.symm i))) =
    xor (s i) (xor (p (π.symm i)) (z (f.symm (π.symm i))))
  cases s i <;> cases p (π.symm i) <;> cases z (f.symm (π.symm i)) <;> rfl

/-- The word obtained from `p` by xor-ing, at each coordinate `i`, the coordinate `y (π.symm i)` of `y` pulled back along `π.symm`: `shiftZB y p π i = xor (p i) (y (π.symm i))`. -/
def shiftZB {d : ℕ} (y p : WordZB d) (π : FrameZB d) : WordZB d :=
  fun i => xor (p i) (y (π.symm i))

/-- Framing `y` through `shiftZB y p π` and `π` recovers `p`: `hframe (shiftZB y p π) π y = p`, since the xor with `y (π.symm i)` is applied twice at each coordinate. -/
private theorem shiftAtZB {d : ℕ} (y p : WordZB d) (π : FrameZB d) :
    hframe (shiftZB y p π) π y = p := by
  funext i
  change xor (xor (p i) (y (π.symm i))) (y (π.symm i)) = p i
  cases p i <;> cases y (π.symm i) <;> rfl

/-- Any two distinct source coordinates can be sent to any two distinct target coordinates: from `hab : a ≠ b` and `hij : i ≠ j` there is a frame `π` with `π a = i` and `π b = j`. -/
private theorem framePairZB {d : ℕ} {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ π : FrameZB d, π a = i ∧ π b = j := by
  let σ := Equiv.swap a i
  have ha : σ a = i := Equiv.swap_apply_left a i
  have hb : i ≠ σ b := by
    intro h
    exact hab (σ.injective (ha.trans h))
  refine ⟨σ.trans (Equiv.swap (σ b) j), ?_, ?_⟩
  · change Equiv.swap (σ b) j (σ a) = i
    rw [ha, Equiv.swap_apply_of_ne_of_ne hb hij]
  · exact Equiv.swap_apply_left (σ b) j

/-- Moving by the frame coordinate `i` flips the corresponding original coordinate: `hdest p f (some i) = flipR p (f i)`. -/
private theorem destFlipZB {d : ℕ} (p : WordZB d) (f : FrameZB d) (i : Fin d) :
    hdest p f (some i) = flipR p (f i) := by
  funext j
  simp only [hdest, hframe, unitW, flipR, inverseEqZB]

/-- The destination of the rule `u` for a robot at `p` with team `c` and frame `f`: the rule reads the view `hview .none c p f` (no multiplicity detection) and returns a frame coordinate, which `hdest p f` turns into a word. -/
abbrev moveZB {d k : ℕ} (u : HRule) (c : Fin k → WordZB d)
    (p : WordZB d) (f : FrameZB d) : WordZB d :=
  hdest p f (u.move d (hview .none c p f))

/-- The view depends only on which words are occupied: if `h` says that for every word `w`, `w` occurs among `c` if and only if it occurs among `c'`, then `hview .none c p f = hview .none c' p f` for the same `p` and `f`. -/
private theorem viewOccZB {d k l : ℕ} (c : Fin k → WordZB d) (c' : Fin l → WordZB d)
    (p : WordZB d) (f : FrameZB d)
    (h : ∀ w, (∃ i, c i = w) ↔ ∃ i, c' i = w) :
    hview .none c p f = hview .none c' p f := by
  funext z
  rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite]
  exact if_congr (h _) rfl rfl

/-- Consequently, the destination `moveZB` depends only on the occupied words: under the same occupancy equivalence `h` as in `viewOccZB`, `moveZB u c p f = moveZB u c' p f` for the same rule `u`, position `p` and frame `f`. -/
private theorem moveOccZB {d k l : ℕ} (u : HRule)
    (c : Fin k → WordZB d) (c' : Fin l → WordZB d) (p : WordZB d) (f : FrameZB d)
    (h : ∀ w, (∃ i, c i = w) ↔ ∃ i, c' i = w) :
    moveZB u c p f = moveZB u c' p f := by
  unfold moveZB
  rw [viewOccZB c c' p f h]

private theorem moveFrameZB {d k : ℕ} (u : HRule) (c : Fin k → WordZB d)
    (p : WordZB d) (f : FrameZB d) (s : WordZB d) (π : FrameZB d) :
    moveZB u (fun i => hframe s π (c i)) (hframe s π p) (f.trans π) =
      hframe s π (moveZB u c p f) := by
  have hv : hview .none (fun i => hframe s π (c i)) (hframe s π p) (f.trans π) =
      hview .none c p f := by
    funext z
    rw [Helpers09.hview_none_eq_ite, Helpers09.hview_none_eq_ite, frameCompZB]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Helpers09.hframe_inj s π hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, congrArg (hframe s π) hi⟩
  unfold moveZB
  rw [hv]
  cases u.move d (hview .none c p f) with
  | none => rfl
  | some j => exact frameCompZB s p π f (unitW j)

private theorem triOccZB {d : ℕ} (p q r w : WordZB d) :
    (∃ i : Fin 3, (![p, q, r] : Fin 3 → WordZB d) i = w) ↔
      p = w ∨ q = w ∨ r = w := by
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

def goodZB {d k : ℕ} (c : Fin k → WordZB d) : Prop :=
  ∃ i j, separatedZB (c i) (c j)

private theorem goodTriZB {d : ℕ} (p q r : WordZB d) :
    goodZB ![p, q, r] ↔ separatedZB p q ∨ separatedZB p r ∨ separatedZB q r := by
  constructor
  · rintro ⟨i, j, h⟩
    fin_cases i <;> fin_cases j
    · exact (sepReflZB p h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (sepSymZB h)
    · exact (sepReflZB q h).elim
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (sepSymZB h))
    · exact Or.inr (Or.inr (sepSymZB h))
    · exact (sepReflZB r h).elim
  · rintro (h | h | h)
    · exact ⟨0, 1, h⟩
    · exact ⟨0, 2, h⟩
    · exact ⟨1, 2, h⟩

private theorem goodApartZB {d k : ℕ} {c : Fin k → WordZB d} (h : goodZB c) :
    ¬ Gathered c := by
  rintro hg
  obtain ⟨i, j, hsep⟩ := h
  obtain ⟨a, _, _, ha, _⟩ := hsep
  exact ha (congrFun (hg i j) a)

private theorem endpointSafeZB {d : ℕ} (u : HRule) (y : WordZB d)
    {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    {p q r : WordZB d} {i j : Fin d} (hij : i ≠ j)
    (hp : p = flipR q i) (hr : r = flipR q j) :
    ∃ f, separatedZB (moveZB u ![p, q, r] p f) q := by
  obtain ⟨π, ha, hb⟩ := framePairZB hab hij
  let s := shiftZB y q π
  have hq : hframe s π y = q := shiftAtZB y q π
  have hp' : hframe s π (flipR y a) = p := by rw [frameFlipZB, hq, ha, ← hp]
  have hr' : hframe s π (flipR y b) = r := by rw [frameFlipZB, hq, hb, ← hr]
  let c : Fin 3 → WordZB d := ![flipR y a, y, flipR y b]
  have hc : (fun l => hframe s π (c l)) = ![p, q, r] := by
    funext l
    fin_cases l
    · exact hp'
    · exact hq
    · exact hr'
  have hm : moveZB u c (flipR y a) 1 = flipR (flipR y a) e := by
    change hdest (flipR y a) 1 (u.move d (hview .none c (flipR y a) 1)) = _
    rw [hE, destFlipZB]
    rfl
  have ht := moveFrameZB u c (flipR y a) 1 s π
  rw [hc, hp', hm] at ht
  refine ⟨(1 : FrameZB d).trans π, ?_⟩
  rw [ht, ← hq]
  exact frameSepZB s π (sepSymZB (sepDoubleZB y (Ne.symm hea)))

private theorem pairSafeZB {d : ℕ} (u : HRule) (y : WordZB d)
    {a e : Fin d} (hae : a ≠ e)
    (hD : separatedZB (moveZB u ![flipR (flipR y a) e, y, y] y 1)
      (flipR (flipR y a) e))
    {p q : WordZB d} {i j : Fin d} (hij : i ≠ j)
    (hq : q = flipR (flipR p i) j) :
    ∃ f, separatedZB (moveZB u ![p, q, q] p f) q := by
  obtain ⟨π, ha, he⟩ := framePairZB hae hij
  let s := shiftZB y p π
  have hp' : hframe s π y = p := shiftAtZB y p π
  have hq' : hframe s π (flipR (flipR y a) e) = q := by
    rw [frameFlipZB, frameFlipZB, hp', ha, he, ← hq]
  let c : Fin 3 → WordZB d := ![flipR (flipR y a) e, y, y]
  have hc : (fun l => hframe s π (c l)) = ![q, p, p] := by
    funext l
    fin_cases l
    · exact hq'
    · exact hp'
    · exact hp'
  have ht := moveFrameZB u c y 1 s π
  rw [hc, hp'] at ht
  have ho : moveZB u ![p, q, q] p ((1 : FrameZB d).trans π) =
      moveZB u ![q, p, p] p ((1 : FrameZB d).trans π) := by
    apply moveOccZB
    intro w
    simp only [triOccZB]
    tauto
  have hsep := frameSepZB s π hD
  change separatedZB (hframe s π (moveZB u c y 1)) (hframe s π (flipR (flipR y a) e)) at hsep
  rw [← ht, hq'] at hsep
  refine ⟨(1 : FrameZB d).trans π, ?_⟩
  rw [ho]
  exact hsep

private theorem tripleSafeZB {d : ℕ} (u : HRule) (y : WordZB d) {a b e : Fin d}
    (hab : a ≠ b) (hea : e ≠ a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hD : separatedZB (moveZB u ![flipR (flipR y a) e, y, y] y 1)
      (flipR (flipR y a) e))
    (p q r : WordZB d) (h : goodZB ![p, q, r]) :
    ∃ f, goodZB ![moveZB u ![p, q, r] p f, q, r] := by
  classical
  have hg := (goodTriZB p q r).mp h
  by_cases hqr : q = r
  · subst r
    have hpq : separatedZB p q := by
      rcases hg with hpq | hpq | hqq
      · exact hpq
      · exact hpq
      · exact (sepReflZB q hqq).elim
    by_cases he : ∃ i j : Fin d, i ≠ j ∧ q = flipR (flipR p i) j
    · obtain ⟨i, j, hij, hq⟩ := he
      obtain ⟨f, hf⟩ := pairSafeZB u y (Ne.symm hea) hD hij hq
      exact ⟨f, (goodTriZB _ _ _).mpr (Or.inl hf)⟩
    refine ⟨1, (goodTriZB _ _ _).mpr (Or.inl ?_)⟩
    change separatedZB (hdest p 1 (u.move d (hview .none ![p, q, q] p 1))) q
    cases u.move d (hview .none ![p, q, q] p 1) with
    | none => exact hpq
    | some i =>
      rw [destFlipZB]
      change separatedZB (flipR p i) q
      by_contra hn
      rcases eqOrFlipZB hn with hh | ⟨j, hh⟩
      · exact sepSingleZB p i (hh.symm ▸ hpq)
      · by_cases hij : i = j
        · subst j
          rw [flipBackZB] at hh
          exact sepReflZB p (hh ▸ hpq)
        · exact he ⟨i, j, hij, hh⟩
  by_cases hsep : separatedZB q r
  · exact ⟨1, (goodTriZB _ _ _).mpr (Or.inr (Or.inr hsep))⟩
  have hr : ∃ j, r = flipR q j := (eqOrFlipZB hsep).resolve_left hqr
  obtain ⟨j, hr⟩ := hr
  have hpq : p ≠ q := by
    intro hh
    subst p
    exact hg.elim (sepReflZB q) (fun hs => hs.elim hsep hsep)
  have hpr : p ≠ r := by
    intro hh
    subst p
    rcases hg with hs | hs | hs
    · exact hsep (sepSymZB hs)
    · exact sepReflZB r hs
    · exact hsep hs
  by_cases hp : ∃ i, p = flipR q i
  · obtain ⟨i, hi⟩ := hp
    have hij : i ≠ j := by
      intro hh
      subst i
      exact hpr (hi.trans hr.symm)
    obtain ⟨f, hf⟩ := endpointSafeZB u y hab hea hE hij hi hr
    exact ⟨f, (goodTriZB _ _ _).mpr (Or.inl hf)⟩
  by_cases hp' : ∃ i, p = flipR r i
  · obtain ⟨i, hi⟩ := hp'
    have hq : q = flipR r j := by rw [hr, flipBackZB]
    have hij : i ≠ j := by
      intro hh
      subst i
      exact hpq (hi.trans hq.symm)
    obtain ⟨f, hf⟩ := endpointSafeZB u y hab hea hE hij hi hq
    have ho : moveZB u ![p, q, r] p f = moveZB u ![p, r, q] p f := by
      apply moveOccZB
      intro w
      simp only [triOccZB]
      tauto
    exact ⟨f, (goodTriZB _ _ _).mpr (Or.inr (Or.inl (ho.symm ▸ hf)))⟩
  let w := moveZB u ![p, q, r] p 1
  have hw : w ≠ q ∧ w ≠ r := by
    change hdest p 1 (u.move d (hview .none ![p, q, r] p 1)) ≠ q ∧
      hdest p 1 (u.move d (hview .none ![p, q, r] p 1)) ≠ r
    cases u.move d (hview .none ![p, q, r] p 1) with
    | none => exact ⟨hpq, hpr⟩
    | some i =>
      simp only [destFlipZB]
      change flipR p i ≠ q ∧ flipR p i ≠ r
      constructor
      · intro hh
        exact hp ⟨i, by rw [← hh, flipBackZB]⟩
      · intro hh
        exact hp' ⟨i, by rw [← hh, flipBackZB]⟩
  refine ⟨1, (goodTriZB _ _ _).mpr ?_⟩
  by_cases hh : separatedZB w q
  · exact Or.inl hh
  obtain ⟨i, hi⟩ := (eqOrFlipZB (fun hs => hh (sepSymZB hs))).resolve_left (Ne.symm hw.1)
  have hij : i ≠ j := by
    intro he
    subst i
    exact hw.2 (hi.trans hr.symm)
  refine Or.inr (Or.inl ?_)
  change separatedZB w r
  rw [hi, hr]
  exact sepForkZB q hij

def activeZB (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

def scheduleZB (t : ℕ) : Set (Fin 3) := {activeZB t}

private theorem scheduleOkZB :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order scheduleZB := by
  have hsingle (t : ℕ) : ∃ j : Fin 3, scheduleZB t = {j} :=
    ⟨activeZB t, rfl⟩
  have hnext (j : Fin 3) (t : ℕ) : ∃ s, t < s ∧ j ∈ scheduleZB s := by
    refine ⟨(t + 1) * 3 + j.val, by omega, ?_⟩
    change j ∈ ({activeZB ((t + 1) * 3 + j.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change j.val = ((t + 1) * 3 + j.val) % 3
    have hj := j.isLt
    omega
  have hfair (j : Fin 3) (t : ℕ) : ∃ s, t ≤ s ∧ j ∈ scheduleZB s := by
    obtain ⟨s, hs, hj⟩ := hnext j t
    exact ⟨s, Nat.le_of_lt hs, hj⟩
  have hrr : RoundRobin scheduleZB := by
    refine ⟨(1 : Equiv.Perm (Fin 3)), ?_⟩
    intro t
    first
    | rfl
    | intro j hj
      have he : activeZB t = j := by
        apply Fin.ext
        change t % 3 = j.val
        omega
      first
      | change ({activeZB t} : Set (Fin 3)) = {j}
        rw [he]
      | simp [scheduleZB, he]
  simp only [Models.axes_hypercube_rr, Scheduler.allows]
  repeat'
    first
    | exact hrr
    | exact hsingle
    | exact hfair
    | exact hnext
    | exact fun t j => hfair j t
    | exact fun t j => hnext j t
    | exact fun t => ⟨activeZB t, rfl⟩
    | exact True.intro
    | apply And.intro

def stepZB {d : ℕ} (u : HRule) (c : Fin 3 → WordZB d)
    (i : Fin 3) (f : FrameZB d) : Fin 3 → WordZB d :=
  Function.update c i (moveZB u c (c i) f)

private theorem runBadZB {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (c : Fin 3 → WordZB d) (pos : ℕ → Fin 3 → WordZB d) (f : ℕ → FrameZB d)
    (h0 : pos 0 = c) (hs : ∀ t, pos (t + 1) = stepZB u (pos t) (activeZB t) (f t))
    (hg : ∀ t, ¬ Gathered (pos t)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  let ex : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u :=
    { pos := pos
      active := scheduleZB
      frame := fun t _ => f t
      start := h0
      step_active := by
        intro t j hj
        have he : j = activeZB t := hj
        subst j
        rw [hs, stepZB, Function.update_self]
        rfl
      step_idle := by
        intro t j hj
        have he : j ≠ activeZB t := hj
        rw [hs, stepZB]
        exact Function.update_of_ne he _ _
      sched := scheduleOkZB }
  intro hsolves
  exact not_gathers_of_forall hg (hsolves.2 ex)

private theorem reindexOccZB {d : ℕ} (c : Fin 3 → WordZB d)
    (σ : Equiv.Perm (Fin 3)) (w : WordZB d) :
    (∃ i, c i = w) ↔ ∃ i, c (σ i) = w := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨σ.symm i, by simpa only [Equiv.apply_symm_apply] using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨σ i, hi⟩

private theorem goodOccZB {d : ℕ} {c c' : Fin 3 → WordZB d}
    (h : ∀ w, (∃ i, c i = w) ↔ ∃ i, c' i = w) (hg : goodZB c) :
    goodZB c' := by
  obtain ⟨i, j, hij⟩ := hg
  obtain ⟨i', hi⟩ := (h (c i)).mp ⟨i, rfl⟩
  obtain ⟨j', hj⟩ := (h (c j)).mp ⟨j, rfl⟩
  exact ⟨i', j', by rwa [hi, hj]⟩

private theorem safeStepZB {d : ℕ} (u : HRule)
    (h : ∀ p q r : WordZB d, goodZB ![p, q, r] →
      ∃ f, goodZB ![moveZB u ![p, q, r] p f, q, r])
    (c : Fin 3 → WordZB d) (i : Fin 3) (hg : goodZB c) :
    ∃ f, goodZB (stepZB u c i f) := by
  let σ := Equiv.swap (0 : Fin 3) i
  have hi : σ 0 = i := Equiv.swap_apply_left 0 i
  let p := c (σ 0)
  let q := c (σ 1)
  let r := c (σ 2)
  have hc : (fun j => c (σ j)) = ![p, q, r] := by
    funext j
    fin_cases j <;> rfl
  have ho : ∀ w, (∃ j, c j = w) ↔ ∃ j, (![p, q, r] : Fin 3 → WordZB d) j = w := by
    intro w
    rw [← hc]
    exact reindexOccZB c σ w
  obtain ⟨f, hf⟩ := h p q r (goodOccZB ho hg)
  let w := moveZB u ![p, q, r] p f
  have hm : moveZB u c (c i) f = w := by
    change moveZB u c (c i) f = moveZB u ![p, q, r] (c (σ 0)) f
    rw [hi]
    exact moveOccZB u c _ _ f ho
  have hc' : (fun j => stepZB u c i f (σ j)) = ![w, q, r] := by
    funext j
    fin_cases j
    · change stepZB u c i f (σ 0) = w
      rw [hi, stepZB, Function.update_self, hm]
    · change stepZB u c i f (σ 1) = c (σ 1)
      have hn : σ 1 ≠ i := fun he => (by decide : (1 : Fin 3) ≠ 0)
        (σ.injective (he.trans hi.symm))
      exact Function.update_of_ne hn _ _
    · change stepZB u c i f (σ 2) = c (σ 2)
      have hn : σ 2 ≠ i := fun he => (by decide : (2 : Fin 3) ≠ 0)
        (σ.injective (he.trans hi.symm))
      exact Function.update_of_ne hn _ _
  refine ⟨f, goodOccZB (fun v => ?_) hf⟩
  rw [← hc']
  exact (reindexOccZB (stepZB u c i f) σ v).symm

private theorem invariantRunZB {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (c : Fin 3 → WordZB d) (hc : goodZB c)
    (h : ∀ p q r : WordZB d, goodZB ![p, q, r] →
      ∃ f, goodZB ![moveZB u ![p, q, r] p f, q, r]) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  classical
  have he (c' : Fin 3 → WordZB d) (i : Fin 3) :
      ∃ f, goodZB c' → goodZB (stepZB u c' i f) := by
    by_cases hg : goodZB c'
    · obtain ⟨f, hf⟩ := safeStepZB u h c' i hg
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun hh => (hg hh).elim⟩
  let f (c' : Fin 3 → WordZB d) (i : Fin 3) := Classical.choose (he c' i)
  let pos : ℕ → Fin 3 → WordZB d :=
    Nat.rec (motive := fun _ => Fin 3 → WordZB d) c
      (fun t c' => stepZB u c' (activeZB t) (f c' (activeZB t)))
  refine runBadZB hd u c pos (fun t => f (pos t) (activeZB t)) rfl (fun _ => rfl) ?_
  have hg : ∀ t, goodZB (pos t) := by
    intro t
    induction t with
    | zero => exact hc
    | succ t ih => exact Classical.choose_spec (he (pos t) (activeZB t)) ih
  exact fun t => goodApartZB (hg t)

private theorem stepFrameZB {d : ℕ} (u : HRule) (c : Fin 3 → WordZB d)
    (i : Fin 3) (f : FrameZB d) (s : WordZB d) (π : FrameZB d) :
    stepZB u (fun j => hframe s π (c j)) i (f.trans π) =
      fun j => hframe s π (stepZB u c i f j) := by
  unfold stepZB
  rw [moveFrameZB]
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

def iterateFrameZB {d : ℕ} (s : WordZB d) (π : FrameZB d) :
    ℕ → WordZB d × FrameZB d
  | 0 => (fun _ => false, 1)
  | n + 1 =>
    let g := iterateFrameZB s π n
    (hframe g.1 g.2 s, π.trans g.2)

private theorem repeatThreeZB {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (c0 c1 c2 : Fin 3 → WordZB d) (f0 f1 f2 : FrameZB d) (s : WordZB d) (π : FrameZB d)
    (h0 : stepZB u c0 0 f0 = c1) (h1 : stepZB u c1 1 f1 = c2)
    (h2 : stepZB u c2 2 f2 = fun j => hframe s π (c0 j))
    (hg0 : goodZB c0) (hg1 : goodZB c1) (hg2 : goodZB c2) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c0⟩ := by
  let cs : Fin 3 → Fin 3 → WordZB d := ![c0, c1, c2]
  let fs : Fin 3 → FrameZB d := ![f0, f1, f2]
  let g := iterateFrameZB s π
  let pos (t : ℕ) (j : Fin 3) :=
    hframe (g (t / 3)).1 (g (t / 3)).2 (cs (activeZB t) j)
  let f (t : ℕ) := (fs (activeZB t)).trans (g (t / 3)).2
  refine runBadZB hd u c0 pos f ?_ ?_ ?_
  · funext j i
    change xor false (c0 j i) = c0 j i
    cases c0 j i <;> rfl
  · intro t
    dsimp only [pos, f]
    rw [stepFrameZB]
    have hm : t % 3 = (activeZB t).val := rfl
    generalize hi : activeZB t = i at hm ⊢
    fin_cases i
    · change t % 3 = 0 at hm
      have hn : activeZB (t + 1) = 1 := Fin.ext (by
        change (t + 1) % 3 = 1
        omega)
      have hq : (t + 1) / 3 = t / 3 := by omega
      rw [hn, hq]
      change (fun j => hframe (g (t / 3)).1 (g (t / 3)).2 (c1 j)) =
        fun j => hframe (g (t / 3)).1 (g (t / 3)).2 (stepZB u c0 0 f0 j)
      rw [h0]
    · change t % 3 = 1 at hm
      have hn : activeZB (t + 1) = 2 := Fin.ext (by
        change (t + 1) % 3 = 2
        omega)
      have hq : (t + 1) / 3 = t / 3 := by omega
      rw [hn, hq]
      change (fun j => hframe (g (t / 3)).1 (g (t / 3)).2 (c2 j)) =
        fun j => hframe (g (t / 3)).1 (g (t / 3)).2 (stepZB u c1 1 f1 j)
      rw [h1]
    · change t % 3 = 2 at hm
      have hn : activeZB (t + 1) = 0 := Fin.ext (by
        change (t + 1) % 3 = 0
        omega)
      have hq : (t + 1) / 3 = t / 3 + 1 := by omega
      rw [hn, hq]
      change (fun j => hframe (g (t / 3 + 1)).1 (g (t / 3 + 1)).2 (c0 j)) =
        fun j => hframe (g (t / 3)).1 (g (t / 3)).2 (stepZB u c2 2 f2 j)
      rw [h2]
      funext j
      exact frameCompZB (g (t / 3)).1 s (g (t / 3)).2 π (c0 j)
  · intro t hg
    have hc : ∀ i, goodZB (cs i) := by
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
      · exact hg2
    obtain ⟨i, j, hij⟩ := hc (activeZB t)
    exact goodApartZB ⟨i, j, frameSepZB (g (t / 3)).1 (g (t / 3)).2 hij⟩ hg

/-- After the endpoint leaves along `e` and the centre stays, endpoint `flipR y b` then moves onto the centre. -/
theorem path3_bad_endOut_high_cStay_yStay_zOnto (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = none)
    (hY : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] y 1) = none)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let x := flipR y a
  let z := flipR y b
  let w := flipR x e
  let c0 : Fin 3 → WordZB d := ![x, z, y]
  let c1 : Fin 3 → WordZB d := ![w, z, y]
  let c2 : Fin 3 → WordZB d := ![w, y, y]
  refine ⟨3, by decide, c0, ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have hg0 : goodZB c0 := ⟨0, 1, sepForkZB y hab⟩
  have hwy : separatedZB w y := sepSymZB (sepDoubleZB y (Ne.symm hea))
  have hg1 : goodZB c1 := ⟨0, 2, hwy⟩
  have hg2 : goodZB c2 := ⟨0, 2, hwy⟩
  let m := u.move d (hview .none c2 y 1)
  by_cases hmid : m = some a ∨ m = some e
  · have hm0 : moveZB u c0 x 1 = w := by
      have ho : moveZB u c0 x 1 = moveZB u ![x, y, z] x 1 := by
        apply moveOccZB
        intro v
        simp only [c0, triOccZB]
        tauto
      rw [ho]
      change hdest x 1 (u.move d (hview .none ![flipR y a, y, flipR y b] x 1)) = w
      rw [hE, destFlipZB]
      rfl
    have hm1 : moveZB u c1 z 1 = y := by
      have ho : moveZB u c1 z 1 = moveZB u ![w, y, z] z 1 := by
        apply moveOccZB
        intro v
        simp only [c1, triOccZB]
        tauto
      rw [ho]
      change hdest z 1 (u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] z 1)) = y
      rw [hZ, destFlipZB]
      exact flipBackZB y b
    have hs0 : stepZB u c0 0 1 = c1 := by
      change Function.update c0 0 (moveZB u c0 x 1) = c1
      rw [hm0]
      funext j
      fin_cases j
      · exact Function.update_self 0 w c0
      · exact Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0) _ _
      · exact Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0) _ _
    have hs1 : stepZB u c1 1 1 = c2 := by
      change Function.update c1 1 (moveZB u c1 z 1) = c2
      rw [hm1]
      funext j
      fin_cases j
      · exact Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1) _ _
      · exact Function.update_self 1 y c1
      · exact Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1) _ _
    obtain ⟨f, hf⟩ : ∃ f, moveZB u c2 y f = x := by
      rcases hmid with hm | hm
      · refine ⟨1, ?_⟩
        change hdest y 1 m = x
        rw [hm, destFlipZB]
        rfl
      · let τ := Equiv.swap a e
        let v := shiftZB y y τ
        have hy : hframe v τ y = y := shiftAtZB y y τ
        have ha : τ a = e := Equiv.swap_apply_left a e
        have he : τ e = a := Equiv.swap_apply_right a e
        have hw : hframe v τ w = w := by
          change hframe v τ (flipR (flipR y a) e) = flipR (flipR y a) e
          rw [frameFlipZB, frameFlipZB, hy, ha, he, flipCommZB y e a]
        have hc : (fun j => hframe v τ (c2 j)) = c2 := by
          funext j
          fin_cases j
          · exact hw
          · exact hy
          · exact hy
        have hm' : moveZB u c2 y 1 = flipR y e := by
          change hdest y 1 m = flipR y e
          rw [hm, destFlipZB]
          rfl
        have ht := moveFrameZB u c2 y 1 v τ
        rw [hc, hy, hm', frameFlipZB, hy, he] at ht
        exact ⟨(1 : FrameZB d).trans τ, ht⟩
    let π := (Equiv.swap a e).trans (Equiv.swap a b)
    let s := shiftZB y x π
    have ha : π a = e := by
      change Equiv.swap a b (Equiv.swap a e a) = e
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hea heb]
    have hb : π b = a := by
      change Equiv.swap a b (Equiv.swap a e b) = a
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm heb), Equiv.swap_apply_right]
    have hy : hframe s π y = x := shiftAtZB y x π
    have hx : hframe s π x = w := by
      change hframe s π (flipR y a) = flipR x e
      rw [frameFlipZB, hy, ha]
    have hz : hframe s π z = y := by
      change hframe s π (flipR y b) = y
      rw [frameFlipZB, hy, hb]
      exact flipBackZB y a
    have hs2 : stepZB u c2 2 f = fun j => hframe s π (c0 j) := by
      change Function.update c2 2 (moveZB u c2 y f) = _
      rw [hf]
      funext j
      fin_cases j
      · calc
          Function.update c2 2 x 0 = w :=
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2) _ _
          _ = hframe s π x := hx.symm
      · calc
          Function.update c2 2 x 1 = y :=
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2) _ _
          _ = hframe s π z := hz.symm
      · calc
          Function.update c2 2 x 2 = x := Function.update_self 2 x c2
          _ = hframe s π y := hy.symm
    exact repeatThreeZB hd u c0 c1 c2 1 1 f s π hs0 hs1 hs2 hg0 hg1 hg2
  · have hD : separatedZB (moveZB u c2 y 1) w := by
      change separatedZB (hdest y 1 m) w
      cases hm : m with
      | none => exact sepSymZB hwy
      | some i =>
        have hia : i ≠ a := fun hi => hmid (Or.inl (hm.trans (congrArg some hi)))
        have hie : i ≠ e := fun hi => hmid (Or.inr (hm.trans (congrArg some hi)))
        rw [destFlipZB]
        change separatedZB (flipR y i) (flipR (flipR y a) e)
        refine ⟨a, e, Ne.symm hea, ?_, ?_⟩
        · rw [flipOffZB _ (Ne.symm hia), flipOffZB _ (Ne.symm hea), flipAtZB]
          cases y a <;> decide
        · rw [flipOffZB _ (Ne.symm hie), flipAtZB, flipOffZB _ hea]
          cases y e <;> decide
    exact invariantRunZB hd u c0 hg0 (tripleSafeZB u y hab hea hE hD)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayY0ZB
