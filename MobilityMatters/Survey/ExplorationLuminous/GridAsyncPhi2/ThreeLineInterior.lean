module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.ThreeLineLocal
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Uniform confinement on an unbounded line

| Source | Lean name | Status |
| --- | --- | --- |
| Model-specific argument for Bramas2026AsyncGrid, Theorem 3 (PDF p. 9), audit #240 | `lineInteriorThree` | PROVED (hub task 611; interior adversary obligation, uniform bound B = 63, uses `lineSeparatedThree` from #610) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-- One adversary round for three robots: activation set and frames. -/
structure TliRound where
  act : Finset (Fin 3)
  frame : Fin 3 → Bool
  ne : act.Nonempty

/-- One round on the unbounded line. -/
noncomputable def tliStep (rule : LineRule) (X : Fin 3 → ℤ) (r : TliRound) : Fin 3 → ℤ :=
  fun i => if i ∈ r.act then lineTick Set.univ rule X (r.frame i) i else X i

/-- A finite list of rounds. -/
noncomputable def tliRun (rule : LineRule) (X : Fin 3 → ℤ) (l : List TliRound) : Fin 3 → ℤ :=
  l.foldl (tliStep rule) X

/-- A translation or reflection of the line together with a relabelling. -/
structure TliSym where
  neg : Bool
  c : ℤ
  perm : Equiv.Perm (Fin 3)

/-- The isometry of the line. -/
def TliSym.f (g : TliSym) (p : ℤ) : ℤ := if g.neg then g.c - p else g.c + p

/-- Action on configurations. -/
def TliSym.act (g : TliSym) (X : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => g.f (X (g.perm i))

/-- Action on rounds: relabel, and reverse the frames under a reflection. -/
def TliSym.actR (g : TliSym) (r : TliRound) : TliRound where
  act := Finset.univ.filter (fun i => g.perm i ∈ r.act)
  frame := fun i => xor (r.frame (g.perm i)) g.neg
  ne := by
    obtain ⟨j, hj⟩ := r.ne
    exact ⟨g.perm.symm j, by simp [hj]⟩

/-- Composition of symmetries. -/
def TliSym.comp (g h : TliSym) : TliSym := ⟨xor g.neg h.neg, g.f h.c, h.perm * g.perm⟩

theorem TliSym.comp_act (g h : TliSym) (X : Fin 3 → ℤ) :
    (g.comp h).act X = g.act (h.act X) := by
  funext i
  simp only [TliSym.act, TliSym.comp, TliSym.f, Equiv.Perm.mul_apply]
  rcases g with ⟨gn, gc, gp⟩
  rcases h with ⟨hn, hc, hp⟩
  cases gn <;> cases hn <;> simp <;> ring

/-- Orientation of an offset. -/
def tliOr (b : Bool) (d : ℤ) : ℤ := if b then -d else d

/-- Visible offsets. -/
def tliVis (X : Fin 3 → ℤ) (i : Fin 3) (b : Bool) : Set ℤ :=
  {d | abs d ≤ 2 ∧ X i + tliOr b d ∈ (Set.univ : Set ℤ)}

open Classical in
/-- Counts seen by a robot. -/
noncomputable def tliCnt (X : Fin 3 → ℤ) (i : Fin 3) (b : Bool) : ℤ → ℕ := fun d =>
  (Finset.univ.filter (fun j => d ∈ tliVis X i b ∧ X j = X i + tliOr b d)).card

open Classical in
theorem tli_tick_def (rule : LineRule) (X : Fin 3 → ℤ) (b : Bool) (i : Fin 3) :
    lineTick Set.univ rule X b i =
      if (rule (tliVis X i b) (tliCnt X i b) = 1 ∨ rule (tliVis X i b) (tliCnt X i b) = -1) ∧
          rule (tliVis X i b) (tliCnt X i b) ∈ tliVis X i b
        then X i + tliOr b (rule (tliVis X i b) (tliCnt X i b)) else X i := by
  simp only [lineTick, tliVis, tliOr]
  congr
  all_goals (funext d; simp only [tliCnt, tliVis, tliOr]; congr)

theorem tli_vis (X : Fin 3 → ℤ) (i : Fin 3) (b : Bool) : tliVis X i b = {d | abs d ≤ 2} := by
  ext d; simp [tliVis]

theorem tli_tick_cases (rule : LineRule) (X : Fin 3 → ℤ) (b : Bool) (i : Fin 3) :
    lineTick Set.univ rule X b i = X i - 1 ∨ lineTick Set.univ rule X b i = X i ∨
      lineTick Set.univ rule X b i = X i + 1 := by
  rw [tli_tick_def]
  split_ifs with h
  · rcases h with ⟨h1 | h1, _⟩ <;> rw [h1] <;> cases b <;> simp [tliOr] <;> omega
  · simp

theorem tli_tick_same (rule : LineRule) (X : Fin 3 → ℤ) (b : Bool) (i j : Fin 3)
    (h : X i = X j) : lineTick Set.univ rule X b i = lineTick Set.univ rule X b j := by
  unfold lineTick
  simp only [h]

theorem tli_cnt_act (g : TliSym) (X : Fin 3 → ℤ) (b : Bool) (i : Fin 3) :
    tliCnt (g.act X) i (xor b g.neg) = tliCnt X (g.perm i) b := by
  funext d
  unfold tliCnt
  apply Finset.card_equiv g.perm
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tli_vis, Set.mem_ofPred_eq,
    TliSym.act, TliSym.f, tliOr]
  cases b <;> cases g.neg <;> simp <;> intro _ <;> constructor <;> intro h <;> linarith

theorem tli_tick_act (rule : LineRule) (g : TliSym) (X : Fin 3 → ℤ) (b : Bool) (i : Fin 3) :
    lineTick Set.univ rule (g.act X) (xor b g.neg) i =
      g.f (lineTick Set.univ rule X b (g.perm i)) := by
  rw [tli_tick_def, tli_tick_def, tli_cnt_act, tli_vis, tli_vis]
  split_ifs with h
  · simp only [TliSym.act, TliSym.f, tliOr]
    cases b <;> cases g.neg <;> simp <;> ring
  · rfl

theorem tli_step_act (rule : LineRule) (g : TliSym) (X : Fin 3 → ℤ) (r : TliRound) :
    tliStep rule (g.act X) (g.actR r) = g.act (tliStep rule X r) := by
  funext i
  simp only [tliStep, TliSym.actR, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · rw [tli_tick_act]; simp [TliSym.act, tliStep, h]
  · simp [TliSym.act, tliStep, h]

theorem tli_run_act (rule : LineRule) (g : TliSym) (X : Fin 3 → ℤ) (l : List TliRound) :
    tliRun rule (g.act X) (l.map g.actR) = g.act (tliRun rule X l) := by
  induction l generalizing X with
  | nil => rfl
  | cons r l ih =>
    simp only [tliRun, List.map_cons, List.foldl_cons] at ih ⊢
    rw [tli_step_act, ih]

theorem tli_run_append (rule : LineRule) (X : Fin 3 → ℤ) (l m : List TliRound) :
    tliRun rule X (l ++ m) = tliRun rule (tliRun rule X l) m := by
  simp [tliRun, List.foldl_append]

theorem tli_step_near (rule : LineRule) (X : Fin 3 → ℤ) (r : TliRound) (i : Fin 3) :
    X i - 1 ≤ tliStep rule X r i ∧ tliStep rule X r i ≤ X i + 1 := by
  unfold tliStep
  split_ifs
  · rcases tli_tick_cases rule X (r.frame i) i with h | h | h <;> rw [h] <;> omega
  · omega

theorem tli_run_near (rule : LineRule) (l : List TliRound) (X : Fin 3 → ℤ) (lo hi : ℤ)
    (hX : ∀ i, lo ≤ X i ∧ X i ≤ hi) :
    ∀ i, lo - l.length ≤ tliRun rule X l i ∧ tliRun rule X l i ≤ hi + l.length := by
  induction l generalizing X lo hi with
  | nil => intro i; simpa [tliRun] using hX i
  | cons r l ih =>
    intro i
    have h1 : ∀ i, lo - 1 ≤ tliStep rule X r i ∧ tliStep rule X r i ≤ hi + 1 := by
      intro j
      have := tli_step_near rule X r j
      have := hX j
      constructor <;> linarith
    have := ih (tliStep rule X r) (lo - 1) (hi + 1) h1 i
    simp only [tliRun, List.foldl_cons, List.length_cons] at this ⊢
    push_cast
    constructor <;> linarith [this.1, this.2]


/-- A uniform confinement property of a start. -/
def TliGood (rule : LineRule) (B : ℕ) (X : Fin 3 → ℤ) : Prop :=
  ∀ lo hi : ℤ, (∀ i, lo ≤ X i ∧ X i ≤ hi) →
    ∃ run : LineRun Set.univ rule X, ∀ t i, lo - (B : ℤ) ≤ run.pos t i ∧ run.pos t i ≤ hi + (B : ℤ)

theorem tli_good_mono {rule : LineRule} {B B' : ℕ} {X : Fin 3 → ℤ} (h : B ≤ B')
    (hg : TliGood rule B X) : TliGood rule B' X := by
  intro lo hi hX
  obtain ⟨run, hrun⟩ := hg lo hi hX
  refine ⟨run, fun t i => ?_⟩
  have := hrun t i
  have hB : (B : ℤ) ≤ B' := by exact_mod_cast h
  constructor <;> linarith [this.1, this.2]

theorem tli_run_step_eq {rule : LineRule} {X : Fin 3 → ℤ} (run : LineRun Set.univ rule X) (t : ℕ) :
    run.pos (t + 1) = tliStep rule (run.pos t) ⟨run.active t, run.backward t, run.nonempty t⟩ :=
  funext (run.step t)

/-- Transport of a run by a symmetry. -/
noncomputable def tliRunAct (rule : LineRule) (g : TliSym) {X : Fin 3 → ℤ}
    (run : LineRun Set.univ rule X) : LineRun Set.univ rule (g.act X) where
  pos t := g.act (run.pos t)
  active t := Finset.univ.filter (fun i => g.perm i ∈ run.active t)
  backward t i := xor (run.backward t (g.perm i)) g.neg
  initial := by rw [run.initial]
  valid _ _ := Set.mem_univ _
  nonempty t := by
    obtain ⟨j, hj⟩ := run.nonempty t
    exact ⟨g.perm.symm j, by simp [hj]⟩
  step t i := by
    have h := congrFun (tli_step_act rule g (run.pos t) ⟨run.active t, run.backward t, run.nonempty t⟩) i
    show g.act (run.pos (t + 1)) i = _
    rw [tli_run_step_eq run t, ← h]
    rfl
  fair i t := by
    obtain ⟨u, hu, hi⟩ := run.fair (g.perm i) t
    exact ⟨u, hu, by simp [hi]⟩

theorem tli_good_act {rule : LineRule} {B : ℕ} {X : Fin 3 → ℤ} (g : TliSym)
    (hg : TliGood rule B X) : TliGood rule B (g.act X) := by
  intro lo hi hX
  have hX' : ∀ j, (if g.neg then g.c - hi else lo - g.c) ≤ X j ∧
      X j ≤ (if g.neg then g.c - lo else hi - g.c) := by
    intro j
    have := hX (g.perm.symm j)
    simp only [TliSym.act, TliSym.f, Equiv.apply_symm_apply] at this
    split_ifs at this ⊢ <;> constructor <;> linarith [this.1, this.2]
  obtain ⟨run, hrun⟩ := hg _ _ hX'
  refine ⟨tliRunAct rule g run, fun t i => ?_⟩
  have := hrun t (g.perm i)
  show lo - (B : ℤ) ≤ g.f (run.pos t (g.perm i)) ∧ g.f (run.pos t (g.perm i)) ≤ hi + (B : ℤ)
  simp only [TliSym.f]
  split_ifs at this ⊢ <;> constructor <;> linarith [this.1, this.2]

/-- Prefix a run by one round. -/
noncomputable def tliRunCons (rule : LineRule) (X : Fin 3 → ℤ) (r : TliRound)
    (run : LineRun Set.univ rule (tliStep rule X r)) : LineRun Set.univ rule X where
  pos t := match t with
    | 0 => X
    | t + 1 => run.pos t
  active t := match t with
    | 0 => r.act
    | t + 1 => run.active t
  backward t := match t with
    | 0 => r.frame
    | t + 1 => run.backward t
  initial := rfl
  valid _ _ := Set.mem_univ _
  nonempty t := match t with
    | 0 => r.ne
    | t + 1 => run.nonempty t
  step t i := match t with
    | 0 => by
      show run.pos 0 i = _
      rw [run.initial]; rfl
    | t + 1 => run.step t i
  fair i t := by
    obtain ⟨u, hu, hi⟩ := run.fair i t
    exact ⟨u + 1, by omega, hi⟩

theorem tli_good_cons {rule : LineRule} {B : ℕ} {X : Fin 3 → ℤ} (r : TliRound)
    (hg : TliGood rule B (tliStep rule X r)) : TliGood rule (B + 1) X := by
  intro lo hi hX
  have hY : ∀ i, lo - 1 ≤ tliStep rule X r i ∧ tliStep rule X r i ≤ hi + 1 := by
    intro i
    have := tli_step_near rule X r i
    have := hX i
    constructor <;> linarith
  obtain ⟨run, hrun⟩ := hg _ _ hY
  refine ⟨tliRunCons rule X r run, fun t i => ?_⟩
  push_cast
  cases t with
  | zero =>
    have := hX i
    show lo - ((B : ℤ) + 1) ≤ X i ∧ X i ≤ hi + ((B : ℤ) + 1)
    constructor <;> linarith [this.1, this.2]
  | succ t =>
    have := hrun t i
    show lo - ((B : ℤ) + 1) ≤ run.pos t i ∧ run.pos t i ≤ hi + ((B : ℤ) + 1)
    constructor <;> linarith [this.1, this.2]

theorem tli_good_path {rule : LineRule} {B : ℕ} (l : List TliRound) :
    ∀ {X : Fin 3 → ℤ}, TliGood rule B (tliRun rule X l) → TliGood rule (B + l.length) X := by
  induction l with
  | nil => intro X h; simpa [tliRun] using h
  | cons r l ih =>
    intro X h
    have := tli_good_cons r (ih (X := tliStep rule X r) h)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using this

/-- A visibility gap of at least three nodes. -/
def TliSep (X : Fin 3 → ℤ) : Prop :=
  ∃ cut : ℤ, (∀ i, X i ≤ cut ∨ cut + 3 ≤ X i) ∧ (∃ i, X i ≤ cut) ∧ (∃ i, cut + 3 ≤ X i)

theorem tli_good_sep {rule : LineRule} {X : Fin 3 → ℤ} (h : TliSep X) : TliGood rule 2 X := by
  intro lo hi hX
  obtain ⟨cut, hgap, hl, hr⟩ := h
  obtain ⟨run, hrun⟩ := lineSeparatedThree rule X lo hi cut hX hgap hl hr
  exact ⟨run, fun t i => by simpa using hrun t i⟩

/-- Runs from an infinite sequence of rounds. -/
noncomputable def tliTraj (rule : LineRule) (X : Fin 3 → ℤ) (rs : ℕ → TliRound) :
    ℕ → Fin 3 → ℤ
  | 0 => X
  | t + 1 => tliStep rule (tliTraj rule X rs t) (rs t)

/-- The run of a fair sequence of rounds. -/
noncomputable def tliMkRun (rule : LineRule) (X : Fin 3 → ℤ) (rs : ℕ → TliRound)
    (hfair : ∀ i t, ∃ u ≥ t, i ∈ (rs u).act) : LineRun Set.univ rule X where
  pos := tliTraj rule X rs
  active t := (rs t).act
  backward t := (rs t).frame
  initial := rfl
  valid _ _ := Set.mem_univ _
  nonempty t := (rs t).ne
  step _ _ := rfl
  fair := hfair

/-- A default round. -/
def tliAll (b : Fin 3 → Bool) : TliRound := ⟨Finset.univ, b, Finset.univ_nonempty⟩

theorem tli_periodic (rule : LineRule) (X : Fin 3 → ℤ) (g : TliSym) (l : List TliRound)
    (hL : 0 < l.length) (hend : tliRun rule X l = g.act X) (hcov : ∀ i, ∃ r ∈ l, i ∈ r.act)
    (a b : ℤ)
    (hin : ∀ j ≤ l.length, ∀ i, a ≤ tliRun rule X (l.take j) i ∧ tliRun rule X (l.take j) i ≤ b)
    (hinv : ∀ p, a ≤ p → p ≤ b → a ≤ g.f p ∧ g.f p ≤ b) :
    ∃ run : LineRun Set.univ rule X, ∀ t i, a ≤ run.pos t i ∧ run.pos t i ≤ b := by
  set L := l.length with hLdef
  let d0 := tliAll (fun _ => false)
  let rs : ℕ → TliRound := fun t => g.actR^[t / L] (l.getD (t % L) d0)
  have hrs : ∀ q r, r < L → rs (q * L + r) = g.actR^[q] (l.getD r d0) := by
    intro q r hr
    have h1 : (q * L + r) / L = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr, Nat.zero_add]
    have h2 : (q * L + r) % L = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    simp only [rs, h1, h2]
  have hiter : ∀ n Y r, tliStep rule (g.act^[n] Y) (g.actR^[n] r) = g.act^[n] (tliStep rule Y r) := by
    intro n
    induction n with
    | zero => intro Y r; rfl
    | succ n ih =>
      intro Y r
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', tli_step_act, ih]
  have htake : ∀ r, r < L →
      tliRun rule X (l.take (r + 1)) = tliStep rule (tliRun rule X (l.take r)) (l.getD r d0) := by
    intro r hr
    rw [List.take_add_one, tli_run_append, List.getElem?_eq_getElem hr, List.getD_eq_getElem _ _ hr]
    rfl
  have hstepr : ∀ q r, r < L → tliTraj rule X rs (q * L + r) = g.act^[q] (tliRun rule X (l.take r)) →
      tliTraj rule X rs (q * L + (r + 1)) = g.act^[q] (tliRun rule X (l.take (r + 1))) := by
    intro q r hr h
    rw [← Nat.add_assoc]
    show tliStep rule (tliTraj rule X rs (q * L + r)) (rs (q * L + r)) = _
    rw [h, hrs q r hr, hiter, htake r hr]
  have hpos : ∀ q r, r ≤ L → tliTraj rule X rs (q * L + r) = g.act^[q] (tliRun rule X (l.take r)) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      induction r with
      | zero => simp [tliTraj, tliRun]
      | succ r ihr => exact hstepr 0 r (by omega) (ihr (by omega))
    | succ q ihq =>
      intro r hr
      induction r with
      | zero =>
        have := ihq L le_rfl
        rw [List.take_length, hend] at this
        rw [Nat.add_zero, Nat.succ_mul, this, Function.iterate_succ_apply]
        simp [tliRun]
      | succ r ihr => exact hstepr (q + 1) r (by omega) (ihr (by omega))
  have hact_in : ∀ n (Y : Fin 3 → ℤ), (∀ i, a ≤ Y i ∧ Y i ≤ b) → ∀ i, a ≤ (g.act^[n] Y) i ∧ (g.act^[n] Y) i ≤ b := by
    intro n
    induction n with
    | zero => intro Y hY; simpa using hY
    | succ n ih =>
      intro Y hY i
      rw [Function.iterate_succ_apply']
      have := ih Y hY (g.perm i)
      exact hinv _ this.1 this.2
  have hpull : ∀ n i, ∃ j, ∀ r : TliRound, j ∈ r.act → i ∈ (g.actR^[n] r).act := by
    intro n
    induction n with
    | zero => intro i; exact ⟨i, fun r h => h⟩
    | succ n ih =>
      intro i
      obtain ⟨j, hj⟩ := ih (g.perm i)
      refine ⟨j, fun r h => ?_⟩
      rw [Function.iterate_succ_apply']
      simp [TliSym.actR, hj r h]
  have hfair : ∀ i t, ∃ u ≥ t, i ∈ (rs u).act := by
    intro i t
    obtain ⟨j, hj⟩ := hpull (t / L + 1) i
    obtain ⟨r, hrl, hjr⟩ := hcov j
    obtain ⟨n, hn, hnr⟩ := List.mem_iff_getElem.mp hrl
    refine ⟨(t / L + 1) * L + n, ?_, ?_⟩
    · have h1 := Nat.div_add_mod' t L
      have h2 := Nat.mod_lt t hL
      have h3 : (t / L + 1) * L = t / L * L + L := by ring
      rw [h3]
      omega
    · rw [hrs _ _ hn, List.getD_eq_getElem _ _ hn, hnr]
      exact hj r hjr
  refine ⟨tliMkRun rule X rs hfair, fun t i => ?_⟩
  show a ≤ tliTraj rule X rs t i ∧ tliTraj rule X rs t i ≤ b
  have ht := Nat.div_add_mod' t L
  have hmod := Nat.mod_lt t hL
  rw [← ht, hpos _ _ hmod.le]
  exact hact_in _ _ (hin _ hmod.le) i

theorem tli_periodic_good (rule : LineRule) (X : Fin 3 → ℤ) (hX0 : X 0 = 0)
    (hX : ∀ i, 0 ≤ X i ∧ X i ≤ 4) (g : TliSym) (hg : g.neg = true ∨ (g.neg = false ∧ g.c = 0))
    (l : List TliRound) (hcov : ∀ i, ∃ r ∈ l, i ∈ r.act) (hend : tliRun rule X l = g.act X) :
    TliGood rule (3 * l.length + 4) X := by
  have hL : 0 < l.length := by
    obtain ⟨r, hr, _⟩ := hcov 0
    exact List.length_pos_of_mem hr
  set L := l.length with hLdef
  have hin : ∀ j ≤ L, ∀ i, -(L : ℤ) ≤ tliRun rule X (l.take j) i ∧ tliRun rule X (l.take j) i ≤ 4 + L := by
    intro j hj i
    have h := tli_run_near rule (l.take j) X 0 4 hX i
    have hlen : ((l.take j).length : ℤ) ≤ L := by
      have : (l.take j).length ≤ L := by rw [List.length_take]; omega
      exact_mod_cast this
    constructor <;> linarith [h.1, h.2]
  intro lo hi hXlh
  have hlo : lo ≤ 0 := by have := hXlh 0; rw [hX0] at this; exact this.1
  have hhi : 0 ≤ hi := by have := hXlh 0; rw [hX0] at this; exact this.2
  rcases hg with hneg | ⟨hneg, hc⟩
  · have hc : -(L : ℤ) ≤ g.c ∧ g.c ≤ 4 + L := by
      have h := tli_run_near rule l X 0 4 hX (g.perm.symm 0)
      rw [hend] at h
      simp only [TliSym.act, TliSym.f, hneg, Equiv.apply_symm_apply, hX0, ite_true, sub_zero,
        zero_sub, ← hLdef] at h
      constructor <;> linarith [h.1, h.2]
    obtain ⟨run, hrun⟩ := tli_periodic rule X g l hL hend hcov (g.c - (2 * L + 4)) (2 * L + 4)
      (fun j hj i => by
        have := hin j hj i
        constructor <;> linarith [this.1, this.2])
      (fun p h1 h2 => by
        simp only [TliSym.f, hneg, ite_true]
        constructor <;> linarith)
    refine ⟨run, fun t i => ?_⟩
    have := hrun t i
    push_cast
    constructor <;> linarith [this.1, this.2]
  · obtain ⟨run, hrun⟩ := tli_periodic rule X g l hL hend hcov (-(L : ℤ)) (4 + L)
      (fun j hj i => hin j hj i)
      (fun p h1 h2 => by
        simp only [TliSym.f, hneg, hc]
        constructor <;> simp <;> linarith)
    refine ⟨run, fun t i => ?_⟩
    have := hrun t i
    push_cast
    constructor <;> linarith [this.1, this.2]


/-- The connected shape with gaps `a` and `b`, leftmost robot at `0`. -/
def tliN (a b : ℤ) : Fin 3 → ℤ := ![0, a, a + b]

theorem tli_N0 (a b : ℤ) : tliN a b 0 = 0 := rfl
theorem tli_N1 (a b : ℤ) : tliN a b 1 = a := rfl
theorem tli_N2 (a b : ℤ) : tliN a b 2 = a + b := rfl

theorem tli_classify (X : Fin 3 → ℤ) :
    TliSep X ∨ ∃ (g : TliSym) (a b : ℤ), 0 ≤ a ∧ a ≤ b ∧ b ≤ 2 ∧ X = g.act (tliN a b) := by
  obtain ⟨σ, hm⟩ : ∃ σ : Equiv.Perm (Fin 3), Monotone (X ∘ σ) := ⟨_, Tuple.monotone_sort X⟩
  have h01 : X (σ 0) ≤ X (σ 1) := hm (show (0 : Fin 3) ≤ 1 by decide)
  have h12 : X (σ 1) ≤ X (σ 2) := hm (show (1 : Fin 3) ≤ 2 by decide)
  have hall : ∀ i, ∃ k, σ k = i := fun i => ⟨σ.symm i, by simp⟩
  by_cases ha : X (σ 0) + 3 ≤ X (σ 1)
  · left
    refine ⟨X (σ 0), fun i => ?_, ⟨σ 0, le_rfl⟩, ⟨σ 1, ha⟩⟩
    obtain ⟨k, rfl⟩ := hall i
    fin_cases k
    · left; exact le_rfl
    · right; exact ha
    · right; simp only [Fin.reduceFinMk]; linarith
  by_cases hb : X (σ 1) + 3 ≤ X (σ 2)
  · left
    refine ⟨X (σ 1), fun i => ?_, ⟨σ 0, h01⟩, ⟨σ 2, hb⟩⟩
    obtain ⟨k, rfl⟩ := hall i
    fin_cases k
    · left; exact h01
    · left; exact le_rfl
    · right; exact hb
  right
  by_cases hab : X (σ 1) - X (σ 0) ≤ X (σ 2) - X (σ 1)
  · refine ⟨⟨false, X (σ 0), σ.symm⟩, X (σ 1) - X (σ 0), X (σ 2) - X (σ 1),
      by linarith, hab, by linarith, ?_⟩
    funext i
    obtain ⟨k, rfl⟩ := hall i
    fin_cases k <;> simp [TliSym.act, TliSym.f, tliN]
  · refine ⟨⟨true, X (σ 2), (Equiv.swap 0 2) * σ.symm⟩, X (σ 2) - X (σ 1), X (σ 1) - X (σ 0),
      by linarith, by linarith, by linarith, ?_⟩
    funext i
    obtain ⟨k, rfl⟩ := hall i
    fin_cases k <;> simp [TliSym.act, TliSym.f, tliN, Equiv.swap_apply_of_ne_of_ne]

/-- Reaching a symmetric shape within `n` rounds. -/
def TliReach (rule : LineRule) (X : Fin 3 → ℤ) (n : ℕ) : Prop :=
  ∃ (τ : ℤ) (h : TliSym) (l : List TliRound), 0 ≤ τ ∧ τ ≤ 2 ∧ l.length ≤ n ∧
    tliRun rule X l = h.act (tliN τ τ)

theorem tli_reach_mono {rule : LineRule} {X : Fin 3 → ℤ} {n m : ℕ} (h : n ≤ m)
    (hr : TliReach rule X n) : TliReach rule X m := by
  obtain ⟨τ, g, l, h0, h2, hl, he⟩ := hr
  exact ⟨τ, g, l, h0, h2, le_trans hl h, he⟩

theorem tli_reach_act {rule : LineRule} {X : Fin 3 → ℤ} {n : ℕ} (g : TliSym)
    (hr : TliReach rule X n) : TliReach rule (g.act X) n := by
  obtain ⟨τ, h, l, h0, h2, hl, he⟩ := hr
  refine ⟨τ, g.comp h, l.map g.actR, h0, h2, by simpa using hl, ?_⟩
  rw [tli_run_act, he, TliSym.comp_act]

theorem tli_reach_cons {rule : LineRule} {X : Fin 3 → ℤ} {n : ℕ} (r : TliRound)
    (hr : TliReach rule (tliStep rule X r) n) : TliReach rule X (n + 1) := by
  obtain ⟨τ, h, l, h0, h2, hl, he⟩ := hr
  exact ⟨τ, h, r :: l, h0, h2, by simp; omega, he⟩

theorem tli_reach_one {rule : LineRule} {X : Fin 3 → ℤ} (r : TliRound) (τ : ℤ) (g : TliSym)
    (h0 : 0 ≤ τ) (h2 : τ ≤ 2) (he : tliStep rule X r = g.act (tliN τ τ)) :
    TliReach rule X 1 :=
  ⟨τ, g, [r], h0, h2, le_rfl, he⟩

/-- Single and tower activations. -/
def tliOne (k : Fin 3) (b : Bool) : TliRound := ⟨{k}, fun _ => b, Finset.singleton_nonempty k⟩
def tliTwo (b : Bool) : TliRound := ⟨{0, 1}, fun _ => b, Finset.insert_nonempty _ _⟩

theorem tli_tc (rule : LineRule) (X : Fin 3 → ℤ) (b : Bool) (i : Fin 3) {v : ℤ} (h : X i = v) :
    lineTick Set.univ rule X b i = v - 1 ∨ lineTick Set.univ rule X b i = v ∨
      lineTick Set.univ rule X b i = v + 1 := by
  rw [← h]; exact tli_tick_cases rule X b i

theorem tli_t1_cases (rule : LineRule) :
    TliReach rule (tliN 0 1) 1 ∨ TliGood rule 7 (tliN 0 1) ∨
      (∀ b, lineTick Set.univ rule (tliN 0 1) b 0 = 0 ∧ lineTick Set.univ rule (tliN 0 1) b 2 = 2) := by
  have h10 : ∀ b, lineTick Set.univ rule (tliN 0 1) b 1 = lineTick Set.univ rule (tliN 0 1) b 0 :=
    fun b => tli_tick_same rule _ b 1 0 rfl
  by_cases h1 : ∃ b, lineTick Set.univ rule (tliN 0 1) b 0 = 1
  · obtain ⟨b, hb⟩ := h1
    left
    refine tli_reach_one (tliTwo b) 0 ⟨false, 1, 1⟩ le_rfl (by norm_num) ?_
    funext i
    fin_cases i <;> simp [tliStep, tliTwo, TliSym.act, TliSym.f, hb, h10, tli_N0, tli_N1, tli_N2]
  by_cases h2 : ∃ b, lineTick Set.univ rule (tliN 0 1) b 0 = -1
  · obtain ⟨b, hb⟩ := h2
    left
    refine tli_reach_one (tliOne 0 b) 1 ⟨false, -1, 1⟩ (by norm_num) (by norm_num) ?_
    funext i
    fin_cases i <;> simp [tliStep, tliOne, TliSym.act, TliSym.f, hb, tli_N0, tli_N1, tli_N2]
  by_cases h3 : ∃ b, lineTick Set.univ rule (tliN 0 1) b 2 = 0
  · obtain ⟨b, hb⟩ := h3
    left
    refine tli_reach_one (tliOne 2 b) 0 ⟨false, 0, 1⟩ le_rfl (by norm_num) ?_
    funext i
    fin_cases i <;> simp [tliStep, tliOne, TliSym.act, TliSym.f, hb, tli_N0, tli_N1, tli_N2]
  push Not at h1 h2 h3
  have h0 : ∀ b, lineTick Set.univ rule (tliN 0 1) b 0 = 0 := by
    intro b
    rcases tli_tc rule (tliN 0 1) b 0 (tli_N0 0 1) with h | h | h
    · exact absurd (by simpa using h) (h2 b)
    · exact h
    · exact absurd (by simpa using h) (h1 b)
  by_cases h4 : ∃ b, lineTick Set.univ rule (tliN 0 1) b 2 = 1
  · obtain ⟨b, hb⟩ := h4
    right; left
    have := tli_periodic_good rule (tliN 0 1) rfl
      (fun i => by fin_cases i <;> simp [tliN]) ⟨false, 0, 1⟩ (Or.inr ⟨rfl, rfl⟩)
      [tliAll (fun _ => b)] (fun i => ⟨_, List.mem_singleton_self _, Finset.mem_univ i⟩) ?_
    · simpa using this
    · funext i
      fin_cases i <;> simp [tliRun, tliStep, tliAll, TliSym.act, TliSym.f, hb, h0, h10,
        tli_N0, tli_N1, tli_N2]
  push Not at h4
  right; right
  intro b
  refine ⟨h0 b, ?_⟩
  rcases tli_tc rule (tliN 0 1) b 2 (tli_N2 0 1) with h | h | h
  · exact absurd (by simpa using h) (h3 b)
  · exact absurd (by simpa using h) (h4 b)
  · simpa using h


theorem tli_t2_cases (rule : LineRule) :
    TliReach rule (tliN 0 2) 1 ∨ TliGood rule 7 (tliN 0 2) ∨
      (∀ b, lineTick Set.univ rule (tliN 0 2) b 0 = 0 ∧ lineTick Set.univ rule (tliN 0 2) b 2 = 1) := by
  have h10 : ∀ b, lineTick Set.univ rule (tliN 0 2) b 1 = lineTick Set.univ rule (tliN 0 2) b 0 :=
    fun b => tli_tick_same rule _ b 1 0 rfl
  by_cases h1 : ∃ b, lineTick Set.univ rule (tliN 0 2) b 0 = 1
  · obtain ⟨b, hb⟩ := h1
    left
    refine tli_reach_one (tliOne 0 b) 1 ⟨false, 0, Equiv.swap 0 1⟩ (by norm_num) (by norm_num) ?_
    funext i
    fin_cases i <;> simp [tliStep, tliOne, TliSym.act, TliSym.f, hb, tli_N0, tli_N1, tli_N2,
      Equiv.swap_apply_of_ne_of_ne]
  by_cases h2 : ∃ b, lineTick Set.univ rule (tliN 0 2) b 0 = -1
  · obtain ⟨b, hb⟩ := h2
    right; left
    have hZ : tliStep rule (tliN 0 2) (tliTwo b) = ![-1, -1, 2] := by
      funext i
      fin_cases i <;> simp [tliStep, tliTwo, hb, h10, tli_N2]
    have hS : TliSep (tliStep rule (tliN 0 2) (tliTwo b)) := by
      rw [hZ]
      exact ⟨-1, fun i => by fin_cases i <;> simp, ⟨0, by simp⟩, ⟨2, by simp⟩⟩
    exact tli_good_mono (by norm_num) (tli_good_cons _ (tli_good_sep hS))
  by_cases h3 : ∃ b, lineTick Set.univ rule (tliN 0 2) b 2 = 3
  · obtain ⟨b, hb⟩ := h3
    right; left
    have hZ : tliStep rule (tliN 0 2) (tliOne 2 b) = ![0, 0, 3] := by
      funext i
      fin_cases i <;> simp [tliStep, tliOne, hb, tli_N0, tli_N1]
    have hS : TliSep (tliStep rule (tliN 0 2) (tliOne 2 b)) := by
      rw [hZ]
      exact ⟨0, fun i => by fin_cases i <;> simp, ⟨0, by simp⟩, ⟨2, by simp⟩⟩
    exact tli_good_mono (by norm_num) (tli_good_cons _ (tli_good_sep hS))
  push Not at h1 h2 h3
  have h0 : ∀ b, lineTick Set.univ rule (tliN 0 2) b 0 = 0 := by
    intro b
    rcases tli_tc rule (tliN 0 2) b 0 (tli_N0 0 2) with h | h | h
    · exact absurd (by simpa using h) (h2 b)
    · exact h
    · exact absurd (by simpa using h) (h1 b)
  by_cases h4 : ∃ b, lineTick Set.univ rule (tliN 0 2) b 2 = 2
  · obtain ⟨b, hb⟩ := h4
    right; left
    have := tli_periodic_good rule (tliN 0 2) rfl
      (fun i => by fin_cases i <;> simp [tliN]) ⟨false, 0, 1⟩ (Or.inr ⟨rfl, rfl⟩)
      [tliAll (fun _ => b)] (fun i => ⟨_, List.mem_singleton_self _, Finset.mem_univ i⟩) ?_
    · simpa using this
    · funext i
      fin_cases i <;> simp [tliRun, tliStep, tliAll, TliSym.act, TliSym.f, hb, h0, h10,
        tli_N0, tli_N1, tli_N2]
  push Not at h4
  right; right
  intro b
  refine ⟨h0 b, ?_⟩
  rcases tli_tc rule (tliN 0 2) b 2 (tli_N2 0 2) with h | h | h
  · simpa using h
  · exact absurd (by simpa using h) (h4 b)
  · exact absurd (by simpa using h) (h3 b)

/-- The all-active round with forward frames. -/
def tliR0 : TliRound := tliAll (fun _ => false)

theorem tli_t1_to_t2 (rule : LineRule)
    (H : ∀ b, lineTick Set.univ rule (tliN 0 1) b 0 = 0 ∧ lineTick Set.univ rule (tliN 0 1) b 2 = 2) :
    tliStep rule (tliN 0 1) tliR0 = tliN 0 2 := by
  have h10 : ∀ b, lineTick Set.univ rule (tliN 0 1) b 1 = lineTick Set.univ rule (tliN 0 1) b 0 :=
    fun b => tli_tick_same rule _ b 1 0 rfl
  funext i
  fin_cases i <;> simp [tliStep, tliR0, tliAll, h10, (H false).1, (H false).2, tli_N0, tli_N1, tli_N2]

theorem tli_t2_to_t1 (rule : LineRule)
    (H : ∀ b, lineTick Set.univ rule (tliN 0 2) b 0 = 0 ∧ lineTick Set.univ rule (tliN 0 2) b 2 = 1) :
    tliStep rule (tliN 0 2) tliR0 = tliN 0 1 := by
  have h10 : ∀ b, lineTick Set.univ rule (tliN 0 2) b 1 = lineTick Set.univ rule (tliN 0 2) b 0 :=
    fun b => tli_tick_same rule _ b 1 0 rfl
  funext i
  fin_cases i <;> simp [tliStep, tliR0, tliAll, h10, (H false).1, (H false).2, tli_N0, tli_N1, tli_N2]

theorem tli_cover_R0 : ∀ i, ∃ r ∈ [tliR0, tliR0], i ∈ r.act :=
  fun i => ⟨tliR0, by simp, Finset.mem_univ i⟩

theorem tli_t1_recover (rule : LineRule) :
    TliReach rule (tliN 0 1) 2 ∨ TliGood rule 12 (tliN 0 1) := by
  rcases tli_t1_cases rule with h | h | H1
  · exact Or.inl (tli_reach_mono (by norm_num) h)
  · exact Or.inr (tli_good_mono (by norm_num) h)
  have e1 := tli_t1_to_t2 rule H1
  rcases tli_t2_cases rule with h | h | H2
  · left; rw [← e1] at h; exact tli_reach_cons _ h
  · right; rw [← e1] at h; exact tli_good_mono (by norm_num) (tli_good_cons _ h)
  have e2 := tli_t2_to_t1 rule H2
  right
  have := tli_periodic_good rule (tliN 0 1) rfl (fun i => by fin_cases i <;> simp [tliN])
    ⟨false, 0, 1⟩ (Or.inr ⟨rfl, rfl⟩) [tliR0, tliR0] tli_cover_R0 ?_
  · exact tli_good_mono (by norm_num) this
  · have : tliRun rule (tliN 0 1) [tliR0, tliR0] = tliN 0 1 := by
      simp only [tliRun, List.foldl_cons, List.foldl_nil]
      rw [e1, e2]
    rw [this]
    funext i; simp [TliSym.act, TliSym.f]

theorem tli_t2_recover (rule : LineRule) :
    TliReach rule (tliN 0 2) 2 ∨ TliGood rule 12 (tliN 0 2) := by
  rcases tli_t2_cases rule with h | h | H2
  · exact Or.inl (tli_reach_mono (by norm_num) h)
  · exact Or.inr (tli_good_mono (by norm_num) h)
  have e2 := tli_t2_to_t1 rule H2
  rcases tli_t1_cases rule with h | h | H1
  · left; rw [← e2] at h; exact tli_reach_cons _ h
  · right; rw [← e2] at h; exact tli_good_mono (by norm_num) (tli_good_cons _ h)
  have e1 := tli_t1_to_t2 rule H1
  right
  have := tli_periodic_good rule (tliN 0 2) rfl (fun i => by fin_cases i <;> simp [tliN])
    ⟨false, 0, 1⟩ (Or.inr ⟨rfl, rfl⟩) [tliR0, tliR0] tli_cover_R0 ?_
  · exact tli_good_mono (by norm_num) this
  · have : tliRun rule (tliN 0 2) [tliR0, tliR0] = tliN 0 2 := by
      simp only [tliRun, List.foldl_cons, List.foldl_nil]
      rw [e2, e1]
    rw [this]
    funext i; simp [TliSym.act, TliSym.f]

theorem tli_a_recover (rule : LineRule) :
    TliReach rule (tliN 1 2) 3 ∨ TliGood rule 13 (tliN 1 2) := by
  by_cases h1 : ∃ b, lineTick Set.univ rule (tliN 1 2) b 2 = 2
  · obtain ⟨b, hb⟩ := h1
    left
    refine tli_reach_mono (by norm_num) (tli_reach_one (tliOne 2 b) 1 ⟨false, 0, 1⟩
      (by norm_num) (by norm_num) ?_)
    funext i
    fin_cases i <;> simp [tliStep, tliOne, TliSym.act, TliSym.f, hb, tli_N0, tli_N1, tli_N2]
  by_cases h2 : ∃ b, lineTick Set.univ rule (tliN 1 2) b 2 = 4
  · obtain ⟨b, hb⟩ := h2
    right
    have hZ : tliStep rule (tliN 1 2) (tliOne 2 b) = ![0, 1, 4] := by
      funext i
      fin_cases i <;> simp [tliStep, tliOne, hb, tli_N0, tli_N1]
    have hS : TliSep (tliStep rule (tliN 1 2) (tliOne 2 b)) := by
      rw [hZ]
      exact ⟨1, fun i => by fin_cases i <;> simp, ⟨0, by simp⟩, ⟨2, by simp⟩⟩
    exact tli_good_mono (by norm_num) (tli_good_cons _ (tli_good_sep hS))
  by_cases h3 : ∃ b, lineTick Set.univ rule (tliN 1 2) b 0 = -1
  · obtain ⟨b, hb⟩ := h3
    left
    refine tli_reach_mono (by norm_num) (tli_reach_one (tliOne 0 b) 2 ⟨false, -1, 1⟩
      (by norm_num) (by norm_num) ?_)
    funext i
    fin_cases i <;> simp [tliStep, tliOne, TliSym.act, TliSym.f, hb, tli_N0, tli_N1, tli_N2]
  by_cases h4 : ∃ b, lineTick Set.univ rule (tliN 1 2) b 1 = 0
  · obtain ⟨b, hb⟩ := h4
    right
    have hZ : tliStep rule (tliN 1 2) (tliOne 1 b) = ![0, 0, 3] := by
      funext i
      fin_cases i <;> simp [tliStep, tliOne, hb, tli_N0, tli_N2]
    have hS : TliSep (tliStep rule (tliN 1 2) (tliOne 1 b)) := by
      rw [hZ]
      exact ⟨0, fun i => by fin_cases i <;> simp, ⟨0, by simp⟩, ⟨2, by simp⟩⟩
    exact tli_good_mono (by norm_num) (tli_good_cons _ (tli_good_sep hS))
  by_cases h5 : ∃ b, lineTick Set.univ rule (tliN 1 2) b 0 = 1
  · obtain ⟨b, hb⟩ := h5
    have hZ : tliStep rule (tliN 1 2) (tliOne 0 b) = TliSym.act ⟨false, 1, 1⟩ (tliN 0 2) := by
      funext i
      fin_cases i <;> simp [tliStep, tliOne, TliSym.act, TliSym.f, hb, tli_N0, tli_N1, tli_N2]
    rcases tli_t2_recover rule with h | h
    · left
      have := tli_reach_act ⟨false, 1, 1⟩ h
      rw [← hZ] at this
      exact tli_reach_cons _ this
    · right
      have := tli_good_act ⟨false, 1, 1⟩ h
      rw [← hZ] at this
      exact tli_good_cons _ this
  push Not at h1 h2 h3 h4 h5
  have e2 : ∀ b, lineTick Set.univ rule (tliN 1 2) b 2 = 3 := by
    intro b
    rcases tli_tc rule (tliN 1 2) b 2 (tli_N2 1 2) with h | h | h
    · exact absurd (by simpa using h) (h1 b)
    · simpa using h
    · exact absurd (by simpa using h) (h2 b)
  have e0 : ∀ b, lineTick Set.univ rule (tliN 1 2) b 0 = 0 := by
    intro b
    rcases tli_tc rule (tliN 1 2) b 0 (tli_N0 1 2) with h | h | h
    · exact absurd (by simpa using h) (h3 b)
    · exact h
    · exact absurd (by simpa using h) (h5 b)
  right
  by_cases h6 : ∃ b, lineTick Set.univ rule (tliN 1 2) b 1 = 1
  · obtain ⟨b, hb⟩ := h6
    have := tli_periodic_good rule (tliN 1 2) rfl
      (fun i => by fin_cases i <;> simp [tliN]) ⟨false, 0, 1⟩ (Or.inr ⟨rfl, rfl⟩)
      [tliAll (fun _ => b)] (fun i => ⟨_, List.mem_singleton_self _, Finset.mem_univ i⟩) ?_
    · exact tli_good_mono (by norm_num) this
    · funext i
      fin_cases i <;> simp [tliRun, tliStep, tliAll, TliSym.act, TliSym.f, hb, e0, e2,
        tli_N0, tli_N1, tli_N2]
  push Not at h6
  have e1 : lineTick Set.univ rule (tliN 1 2) false 1 = 2 := by
    rcases tli_tc rule (tliN 1 2) false 1 (tli_N1 1 2) with h | h | h
    · exact absurd (by simpa using h) (h4 false)
    · exact absurd h (h6 false)
    · simpa using h
  have := tli_periodic_good rule (tliN 1 2) rfl
    (fun i => by fin_cases i <;> simp [tliN]) ⟨true, 3, Equiv.swap 0 2⟩ (Or.inl rfl)
    [tliR0] (fun i => ⟨_, List.mem_singleton_self _, Finset.mem_univ i⟩) ?_
  · exact tli_good_mono (by norm_num) this
  · funext i
    fin_cases i <;> simp [tliRun, tliStep, tliR0, tliAll, TliSym.act, TliSym.f, e0, e1, e2,
      tli_N0, tli_N1, tli_N2, Equiv.swap_apply_of_ne_of_ne]

theorem tli_asym_recover (rule : LineRule) (a b : ℤ) (h0 : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) :
    TliReach rule (tliN a b) 3 ∨ TliGood rule 13 (tliN a b) := by
  have ha : a ≤ 1 := by omega
  interval_cases a <;> interval_cases b
  · rcases tli_t1_recover rule with h | h
    · exact Or.inl (tli_reach_mono (by norm_num) h)
    · exact Or.inr (tli_good_mono (by norm_num) h)
  · rcases tli_t2_recover rule with h | h
    · exact Or.inl (tli_reach_mono (by norm_num) h)
    · exact Or.inr (tli_good_mono (by norm_num) h)
  · exact tli_a_recover rule


/-- A covering round list from one symmetric shape to an image of another. -/
def TliCyc (rule : LineRule) (n : ℕ) (τ τ' : ℤ) : Prop :=
  ∃ (g : TliSym) (l : List TliRound), l.length ≤ n ∧ (∀ i, ∃ r ∈ l, i ∈ r.act) ∧
    tliRun rule (tliN τ τ) l = g.act (tliN τ' τ')

theorem tli_cyc_trans {rule : LineRule} {n m : ℕ} {τ τ' τ'' : ℤ} (h1 : TliCyc rule n τ τ')
    (h2 : TliCyc rule m τ' τ'') : TliCyc rule (n + m) τ τ'' := by
  obtain ⟨g, l1, hl1, hc1, he1⟩ := h1
  obtain ⟨h, l2, hl2, _, he2⟩ := h2
  refine ⟨g.comp h, l1 ++ l2.map g.actR, by simp; omega, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, hi⟩ := hc1 i
    exact ⟨r, List.mem_append_left _ hr, hi⟩
  · rw [tli_run_append, he1, tli_run_act, he2, TliSym.comp_act]

theorem tli_sym_self (τ : ℤ) :
    TliSym.act ⟨true, 2 * τ, Equiv.swap 0 2⟩ (tliN τ τ) = tliN τ τ := by
  funext i
  fin_cases i <;> simp [TliSym.act, TliSym.f, tliN, Equiv.swap_apply_of_ne_of_ne] <;> ring

theorem tli_cyc_self {rule : LineRule} {n : ℕ} {τ : ℤ} (h0 : 0 ≤ τ) (h2 : τ ≤ 2)
    (h : TliCyc rule n τ τ) : TliGood rule (3 * n + 4) (tliN τ τ) := by
  obtain ⟨g, l, hl, hc, he⟩ := h
  have hX : ∀ i, 0 ≤ tliN τ τ i ∧ tliN τ τ i ≤ 4 := by
    intro i; fin_cases i <;> simp [tliN] <;> omega
  have key : TliGood rule (3 * l.length + 4) (tliN τ τ) := by
    cases hg : g.neg
    · have he' : tliRun rule (tliN τ τ) l =
          (g.comp ⟨true, 2 * τ, Equiv.swap 0 2⟩).act (tliN τ τ) := by
        rw [TliSym.comp_act, tli_sym_self, he]
      exact tli_periodic_good rule _ rfl hX _ (Or.inl (by simp [TliSym.comp, hg])) l hc he'
    · exact tli_periodic_good rule _ rfl hX g (Or.inl hg) l hc he
  exact tli_good_mono (by omega) key

theorem tli_cyc_good {rule : LineRule} {n B : ℕ} {τ τ' : ℤ} (h : TliCyc rule n τ τ')
    (hg : TliGood rule B (tliN τ' τ')) : TliGood rule (B + n) (tliN τ τ) := by
  obtain ⟨g, l, hl, _, he⟩ := h
  have := tli_good_act g hg
  rw [← he] at this
  exact tli_good_mono (by omega) (tli_good_path l this)

theorem tli_sym_step (rule : LineRule) (τ : ℤ) (_h0 : 0 ≤ τ) (_h2 : τ ≤ 2) :
    TliGood rule 14 (tliN τ τ) ∨ ∃ τ', 0 ≤ τ' ∧ τ' ≤ 2 ∧ TliCyc rule 4 τ τ' := by
  rcases tli_classify (tliStep rule (tliN τ τ) tliR0) with hs | ⟨g, a, b, ha, hab, hb, hZ⟩
  · exact Or.inl (tli_good_mono (by norm_num) (tli_good_cons _ (tli_good_sep hs)))
  rcases eq_or_lt_of_le hab with rfl | hlt
  · right
    exact ⟨a, ha, hb, g, [tliR0], by simp, fun i => ⟨tliR0, by simp, Finset.mem_univ i⟩, hZ⟩
  rcases tli_asym_recover rule a b ha hlt hb with ⟨τ', h, l, h0', h2', hl, he⟩ | hG
  · right
    refine ⟨τ', h0', h2', g.comp h, tliR0 :: l.map g.actR, by simp; omega,
      fun i => ⟨tliR0, by simp, Finset.mem_univ i⟩, ?_⟩
    show tliRun rule (tliStep rule (tliN τ τ) tliR0) (l.map g.actR) = _
    rw [hZ, tli_run_act, he, TliSym.comp_act]
  · left
    have := tli_good_act g hG
    rw [← hZ] at this
    exact tli_good_cons _ this

theorem tli_sym_good (rule : LineRule) (τ : ℤ) (h0 : 0 ≤ τ) (h2 : τ ≤ 2) :
    TliGood rule 60 (tliN τ τ) := by
  have S := tli_sym_step rule
  rcases S τ h0 h2 with G | ⟨τ1, a1, b1, C01⟩
  · exact tli_good_mono (by norm_num) G
  by_cases e10 : τ1 = τ
  · subst e10
    exact tli_good_mono (by norm_num) (tli_cyc_self h0 h2 C01)
  rcases S τ1 a1 b1 with G1 | ⟨τ2, a2, b2, C12⟩
  · exact tli_good_mono (by norm_num) (tli_cyc_good C01 G1)
  by_cases e21 : τ2 = τ1
  · subst e21
    exact tli_good_mono (by norm_num) (tli_cyc_good C01 (tli_cyc_self a1 b1 C12))
  by_cases e20 : τ2 = τ
  · subst e20
    exact tli_good_mono (by norm_num) (tli_cyc_self h0 h2 (tli_cyc_trans C01 C12))
  rcases S τ2 a2 b2 with G2 | ⟨τ3, a3, b3, C23⟩
  · exact tli_good_mono (by norm_num) (tli_cyc_good C01 (tli_cyc_good C12 G2))
  by_cases e32 : τ3 = τ2
  · subst e32
    exact tli_good_mono (by norm_num)
      (tli_cyc_good C01 (tli_cyc_good C12 (tli_cyc_self a2 b2 C23)))
  by_cases e31 : τ3 = τ1
  · subst e31
    exact tli_good_mono (by norm_num) (tli_cyc_good C01 (tli_cyc_self a1 b1 (tli_cyc_trans C12 C23)))
  by_cases e30 : τ3 = τ
  · subst e30
    exact tli_good_mono (by norm_num)
      (tli_cyc_self h0 h2 (tli_cyc_trans (tli_cyc_trans C01 C12) C23))
  exfalso
  omega

theorem tli_canon_good (rule : LineRule) (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    TliGood rule 63 (tliN a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact tli_good_mono (by norm_num) (tli_sym_good rule a ha hb)
  rcases tli_asym_recover rule a b ha hlt hb with ⟨τ, h, l, h0, h2, hl, he⟩ | hG
  · have := tli_good_act h (tli_sym_good rule τ h0 h2)
    rw [← he] at this
    exact tli_good_mono (by omega) (tli_good_path l this)
  · exact tli_good_mono (by norm_num) hG


/-- Every wall-free triple has a fair run within a uniformly enlarged initial interval. -/
theorem lineInteriorThree :
    ∃ B : ℕ, ∀ (rule : LineRule) (start : Fin 3 → ℤ) (lo hi : ℤ),
      (∀ i, lo ≤ start i ∧ start i ≤ hi) →
      ∃ run : LineRun Set.univ rule start,
        ∀ t i, lo - (B : ℤ) ≤ run.pos t i ∧ run.pos t i ≤ hi + (B : ℤ) := by
  refine ⟨63, fun rule start lo hi hull => ?_⟩
  rcases tli_classify start with hs | ⟨g, a, b, ha, hab, hb, rfl⟩
  · obtain ⟨run, hrun⟩ := tli_good_sep (rule := rule) hs lo hi hull
    refine ⟨run, fun t i => ?_⟩
    have := hrun t i
    push_cast at this ⊢
    constructor <;> linarith [this.1, this.2]
  · exact tli_good_act g (tli_canon_good rule a b ha hab hb) lo hi hull

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
