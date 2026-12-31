module

public import MobilityMatters.Survey.Gathering.NakaiLinePres3

@[expose] public section

/-!
# Nakai et al., three robots: the line invariant along a run, and the rank of the record

`proof/gathering-lights-async.md` §8, step 3.  `pres_all`: every step keeps `LInv` (with the updated
record).  `rank`: a natural number that never grows along a run and drops at every hand-over (a
clean cycle `C1 → C2 → C3a → C1` shrinks the segment by at least `2δ = 2`; a dirty one does not grow
it, and the next cycle is clean).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

variable {s s' : S1}

/-- The record `.G g` (everything on the point `g`) is final: `upd s` leaves it unchanged for every
state `s`. -/
theorem upd_G_eq (g : ℝ) (s : S1) : upd s (.G g) = .G g := rfl

/-- **The line invariant is kept by every step.** -/
theorem pres_all {r : Rc} (h : LInv s r) (hs : Step1 s s') : LInv s' (upd s' r) := by
  cases r with
  | G g => exact pres_G h hs
  | A0 P Q => exact pres_A0 h hs
  | C1 P Q d => exact pres_C1 h hs
  | C2 P Q d => exact pres_C2 h hs
  | GPa g =>
    show LInv s' (if InvG g s' then .G g else .GPa g)
    have h' := pres_GPa h hs
    split_ifs with hG
    · exact hG
    · exact h'
  | C3a P Q d => exact pres_C3a h hs
  | C3b L R => exact pres_C3b h hs
  | GPb L R => exact pres_GPb h hs

/-! ## Along a run -/

/-- The record along a run. -/
noncomputable def recL (s : ℕ → S1) (r₀ : Rc) : ℕ → Rc
  | 0 => r₀
  | t + 1 => upd (s (t + 1)) (recL s r₀ t)

/-- Along a run `s` whose first state satisfies the line invariant for the record `r₀`, the state at
every time `t` satisfies it for the record `recL s r₀ t`. This is `pres_all` iterated; used in
`rec_eventually_const`. -/
theorem linv_all {s : ℕ → S1} (hR : IsRun1 s) {r₀ : Rc} (h0 : LInv (s 0) r₀) :
    ∀ t, LInv (s t) (recL s r₀ t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact pres_all ih (hR.step t)

/-! ## The rank -/

/-- The size of a cycle on `[P, Q]` (one more when dirty). -/
noncomputable def cyc (P Q : ℝ) (d : Bool) : ℕ := ⌈Q - P⌉₊ + if d then 1 else 0

/-- **The rank of a record.** -/
noncomputable def rank : Rc → ℕ
  | .G _ => 0
  | .GPa _ => 1
  | .GPb _ _ => 1
  | .C3b _ _ => 2
  | .C3a P Q d => 3 + 10 * cyc P Q d
  | .C2 P Q d => 4 + 10 * cyc P Q d
  | .C1 P Q d => 5 + 10 * cyc P Q d
  | .A0 P Q => 6 + 10 * cyc P Q false

/-- In stage 1 and 3 nobody... (positions are kept by a step of `C3a`). -/
theorem C3a_x {P Q : ℝ} {d : Bool} (h : InvC3a P Q d s) (hs : Step1 s s') : s'.x = s.x := by
  rcases hs with rfl | ⟨i, hL | hC | hP | hA⟩
  · rfl
  · exact hL.view.1
  · obtain ⟨-, -, -, -, -, hx, -⟩ := hC.view; exact hx
  · rw [prog_stat hP (h.stat i)]
  · exact (arr_stat hA (h.stat i)).1

/-- The new cycle after `C3a` is shorter. -/
theorem rank_C3a {P Q : ℝ} {d : Bool} (h : InvC3a P Q d s) (hs : Step1 s s')
    (hS : ∀ i, s'.c i = cS) :
    5 + 10 * cyc (lo1 (cur1 s')) (hi1 (cur1 s')) false < 3 + 10 * cyc P Q d := by
  have hx := C3a_x h hs
  have hocc : ∀ z ∈ occ1 (cur1 s'), P ≤ z ∧ z ≤ Q ∧ (d = false → InJ P Q z) := by
    intro z hz
    obtain ⟨k, rfl⟩ := mem_occ1_iff.1 hz
    show P ≤ s'.x k ∧ s'.x k ≤ Q ∧ (d = false → InJ P Q (s'.x k))
    rw [hx]; exact ⟨(h.inI k).1, (h.inI k).2, fun hd => h.inJ hd k⟩
  obtain ⟨hlo1, hlo2, hloJ⟩ := hocc _ (lo1_mem (cur1 s'))
  obtain ⟨hhi1, hhi2, hhiJ⟩ := hocc _ (hi1_mem (cur1 s'))
  have htwo : (occ1 (cur1 s')).card = 2 := by
    have e : occ1 (cur1 s') = occ1 (cur1 s) := by simp [occ1, cur1, hx]
    rw [e]; exact h.two
  have hlt := (two_pts htwo).1
  unfold cyc
  cases d with
  | true =>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have : ⌈hi1 (cur1 s') - lo1 (cur1 s')⌉₊ ≤ ⌈Q - P⌉₊ := Nat.ceil_mono (by linarith)
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    obtain ⟨a1, a2⟩ := hloJ rfl; obtain ⟨b1, b2⟩ := hhiJ rfl
    have hsh : sh P Q = 1 := by
      unfold sh
      by_contra hne
      have : min 1 ((Q - P) / 2) = (Q - P) / 2 := by
        rcases min_choice 1 ((Q - P) / 2) with e | e
        · exact absurd e hne
        · exact e
      rw [show sh P Q = (Q - P) / 2 from this] at a1 b2
      linarith
    rw [hsh] at a1 b2
    have h2 : (2 : ℝ) ≤ Q - P := by linarith
    have e1 : ⌈hi1 (cur1 s') - lo1 (cur1 s')⌉₊ ≤ ⌈(Q - P) - 2⌉₊ := Nat.ceil_mono (by linarith)
    have e2 : ⌈(Q - P) - 2⌉₊ + 2 = ⌈Q - P⌉₊ := by
      have := Nat.ceil_add_natCast (show (0 : ℝ) ≤ (Q - P) - 2 by linarith) 2
      push_cast at this; rw [show Q - P - 2 + 2 = Q - P by ring] at this; omega
    omega

/-- **The rank drops at every hand-over.** -/
theorem rank_step {r : Rc} (h : LInv s r) (hs : Step1 s s') :
    upd s' r = r ∨ rank (upd s' r) < rank r := by
  cases r with
  | G g => exact Or.inl rfl
  | A0 P Q =>
    show (if _ then _ else _) = _ ∨ rank (if _ then _ else _) < _
    split_ifs
    · right; show 5 + 10 * cyc P Q false < 6 + 10 * cyc P Q false; omega
    · left; rfl
  | C1 P Q d =>
    show (if _ then _ else _) = _ ∨ rank (if _ then _ else _) < _
    split_ifs
    · right; show 1 < 5 + 10 * cyc P Q d; omega
    · right; show 4 + 10 * cyc P Q d < 5 + 10 * cyc P Q d; omega
    · left; rfl
  | C2 P Q d =>
    show (if _ then _ else _) = _ ∨ rank (if _ then _ else _) < _
    split_ifs
    · right; show 0 < 4 + 10 * cyc P Q d; omega
    · right; show 3 + 10 * cyc P Q d < 4 + 10 * cyc P Q d; omega
    · right; show 2 < 4 + 10 * cyc P Q d; omega
    · right; show 1 < 4 + 10 * cyc P Q d; omega
    · left; rfl
  | GPa g =>
    show (if _ then _ else _) = _ ∨ rank (if _ then _ else _) < _
    split_ifs
    · right; show 0 < 1; omega
    · left; rfl
  | C3a P Q d =>
    show (if _ then _ else _) = _ ∨ rank (if _ then _ else _) < _
    split_ifs with hS
    · right; exact rank_C3a h hs hS
    · left; rfl
  | C3b L R =>
    show (if _ then _ else _) = _ ∨ rank (if _ then _ else _) < _
    split_ifs
    · right; show 1 < 2; omega
    · left; rfl
  | GPb L R =>
    show (if _ then _ else _) = _ ∨ rank (if _ then _ else _) < _
    split_ifs
    · right; show 0 < 1; omega
    · left; rfl

/-- A non-increasing sequence of naturals is eventually constant. -/
theorem nat_eventually_const (f : ℕ → ℕ) (hf : ∀ t, f (t + 1) ≤ f t) :
    ∃ T, ∀ t ≥ T, f t = f T := by
  have hex : ∃ n, ∃ t, f t = n := ⟨f 0, 0, rfl⟩
  obtain ⟨T, hT⟩ := Nat.find_spec hex
  have hmono : ∀ k t, f (t + k) ≤ f t := by
    intro k; induction k with
    | zero => intro t; rfl
    | succ k ih => intro t; exact (hf (t + k)).trans (ih t)
  refine ⟨T, fun t ht => le_antisymm ?_ ?_⟩
  · have := hmono (t - T) T; rwa [show T + (t - T) = t by omega] at this
  · rw [hT]; exact Nat.find_min' hex ⟨t, rfl⟩

/-- **The record of a run is eventually constant.** -/
theorem rec_eventually_const {s : ℕ → S1} (hR : IsRun1 s) {r₀ : Rc} (h0 : LInv (s 0) r₀) :
    ∃ T, ∀ t ≥ T, recL s r₀ t = recL s r₀ T := by
  have hinv := linv_all hR h0
  have hstep : ∀ t, recL s r₀ (t + 1) = recL s r₀ t ∨ rank (recL s r₀ (t + 1)) < rank (recL s r₀ t) :=
    fun t => rank_step (hinv t) (hR.step t)
  obtain ⟨T, hT⟩ := nat_eventually_const (fun t => rank (recL s r₀ t)) (fun t => by
    rcases hstep t with e | e
    · show rank _ ≤ rank _; rw [e]
    · exact e.le)
  refine ⟨T, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rcases hstep t with e | e
    · rw [e, ih]
    · exfalso
      have h1 := hT (t + 1) (by omega); have h2 := hT t ht
      have : rank (recL s r₀ (t + 1)) = rank (recL s r₀ t) := h1.trans h2.symm
      omega

end MobilityMatters.Survey.Gathering.Nakai
