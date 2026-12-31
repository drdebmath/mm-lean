module

public import MobilityMatters.Survey.Exploration.TreeLog.Oracle

@[expose] public section

/-!
# A small language of bounded loops, and its compilation to flat code

`VERIFY(q)` is written in a structured language over a store of `NV` numbers: assignments,
queries (`ans k b m`), sequencing, conditionals and loops `for x = 1..q`.  Every stored number is
clamped to `capq q = 4q + 4` (assignments) or is an answer (queries): the store stays small by
construction.  The big-step semantics `eval` is a total function; `compile` produces a flat
instruction list run by `fstep` (program counter and store), and `compile_correct` says the flat
run reaches the end of the code with the store `eval c st`.
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

/-- The number of variables. -/
abbrev NV : ℕ := 32

/-- The store. -/
abbrev Store : Type := Fin NV → ℕ

/-- The clamp of stored numbers. -/
def capq (q : ℕ) : ℕ := 4 * q + 4

/-- The commands. -/
inductive Cmd where
  | asgn (x : Fin NV) (e : ℕ → Store → ℕ)
  | qry (xd xp : Fin NV) (k b m : ℕ → Store → ℕ)
  | seq (c₁ c₂ : Cmd)
  | ite (c : ℕ → Store → Bool) (c₁ c₂ : Cmd)
  | loop (x : Fin NV) (body : Cmd)

/-- The iterations of a loop body. -/
def loopIt (f : Store → Store) (x : Fin NV) : ℕ → Store → Store
  | 0, st => st
  | i + 1, st => f (Function.update (loopIt f x i st) x (i + 1))

/-- The answer of a query, with clamped arguments. -/
def qans (ans : Ans) (q : ℕ) (k b m : ℕ) : ℕ × ℕ := ans (min k (capq q)) (min b 1) (min m (capq q))

/-- **The semantics.** -/
def eval (ans : Ans) (q : ℕ) : Cmd → Store → Store
  | .asgn x e, st => Function.update st x (min (e q st) (capq q))
  | .qry xd xp k b m, st =>
    Function.update (Function.update st xd (qans ans q (k q st) (b q st) (m q st)).1) xp
      (qans ans q (k q st) (b q st) (m q st)).2
  | .seq c₁ c₂, st => eval ans q c₂ (eval ans q c₁ st)
  | .ite c c₁ c₂, st => if c q st then eval ans q c₁ st else eval ans q c₂ st
  | .loop x body, st => Function.update (loopIt (eval ans q body) x q st) x (q + 1)

/-- The variables a command writes. -/
def writes : Cmd → Fin NV → Bool
  | .asgn x _, y => decide (y = x)
  | .qry xd xp _ _ _, y => decide (y = xd) || decide (y = xp)
  | .seq c₁ c₂, y => writes c₁ y || writes c₂ y
  | .ite _ c₁ c₂, y => writes c₁ y || writes c₂ y
  | .loop x body, y => decide (y = x) || writes body y

/-- Loop bodies do not write their counter. -/
def wf : Cmd → Bool
  | .asgn _ _ => true
  | .qry _ _ _ _ _ => true
  | .seq c₁ c₂ => wf c₁ && wf c₂
  | .ite _ c₁ c₂ => wf c₁ && wf c₂
  | .loop x body => !writes body x && wf body

/-- If the body `f` preserves variable `y` and `y` is not the counter `x`, then every iteration `loopIt f x i` preserves `y`. Used in `eval_frame` for loops. -/
theorem loopIt_frame (f : Store → Store) (x y : Fin NV) (hxy : y ≠ x)
    (hf : ∀ st, f st y = st y) : ∀ i st, loopIt f x i st y = st y := by
  intro i
  induction i with
  | zero => intro st; rfl
  | succ i ih =>
    intro st
    show f _ y = _
    rw [hf, Function.update_of_ne hxy, ih]

/-- **Frame**: a command keeps the variables it does not write. -/
theorem eval_frame (ans : Ans) (q : ℕ) : ∀ (c : Cmd) (y : Fin NV), writes c y = false →
    ∀ st, eval ans q c st y = st y := by
  intro c
  induction c with
  | asgn x e =>
    intro y hy st
    simp only [writes, decide_eq_false_iff_not] at hy
    exact Function.update_of_ne hy _ _
  | qry xd xp k b m =>
    intro y hy st
    simp only [writes, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hy
    show Function.update (Function.update st xd _) xp _ y = st y
    rw [Function.update_of_ne hy.2, Function.update_of_ne hy.1]
  | seq c₁ c₂ ih₁ ih₂ =>
    intro y hy st
    simp only [writes, Bool.or_eq_false_iff] at hy
    show eval ans q c₂ (eval ans q c₁ st) y = st y
    rw [ih₂ y hy.2, ih₁ y hy.1]
  | ite c c₁ c₂ ih₁ ih₂ =>
    intro y hy st
    simp only [writes, Bool.or_eq_false_iff] at hy
    show (if c q st then eval ans q c₁ st else eval ans q c₂ st) y = st y
    split_ifs
    · exact ih₁ y hy.1 st
    · exact ih₂ y hy.2 st
  | loop x body ih =>
    intro y hy st
    simp only [writes, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hy
    show Function.update (loopIt (eval ans q body) x q st) x (q + 1) y = st y
    rw [Function.update_of_ne hy.1]
    exact loopIt_frame _ x y hy.1 (ih y hy.2) q st

/-- The counter of a loop body. -/
theorem loopIt_ctr (f : Store → Store) (x : Fin NV) (hf : ∀ st, f st x = st x) (i : ℕ)
    (st : Store) : loopIt f x (i + 1) st x = i + 1 := by
  show f _ x = _
  rw [hf, Function.update_self]

/-- **Loop invariants.** -/
theorem loopIt_inv (f : Store → Store) (x : Fin NV) (Inv : ℕ → Store → Prop) (st : Store)
    (h0 : Inv 0 st) (n : ℕ)
    (hs : ∀ i < n, ∀ S, Inv i S → Inv (i + 1) (f (Function.update S x (i + 1)))) :
    Inv n (loopIt f x n st) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact hs n (by omega) _ (ih (fun i hi S hS => hs i (by omega) S hS))

/-! ## Flat code -/

/-- The instructions. -/
inductive Ins where
  | asgn (x : Fin NV) (e : ℕ → Store → ℕ)
  | qry (xd xp : Fin NV) (k b m : ℕ → Store → ℕ)
  /-- continue if the condition holds, else jump -/
  | jz (c : ℕ → Store → Bool) (t : ℕ)
  | jmp (t : ℕ)

/-- The length of the code of a command. -/
def len : Cmd → ℕ
  | .asgn _ _ => 1
  | .qry _ _ _ _ _ => 1
  | .seq c₁ c₂ => len c₁ + len c₂
  | .ite _ c₁ c₂ => len c₁ + len c₂ + 2
  | .loop _ body => len body + 4

/-- **The compiler**, placing the code at `b`. -/
def compile : Cmd → ℕ → List Ins
  | .asgn x e, _ => [.asgn x e]
  | .qry xd xp k b m, _ => [.qry xd xp k b m]
  | .seq c₁ c₂, b => compile c₁ b ++ compile c₂ (b + len c₁)
  | .ite c c₁ c₂, b =>
    [.jz c (b + len c₁ + 2)] ++ compile c₁ (b + 1) ++ [.jmp (b + len c₁ + len c₂ + 2)] ++
      compile c₂ (b + len c₁ + 2)
  | .loop x body, b =>
    [.asgn x (fun _ _ => 1), .jz (fun q st => decide (st x ≤ q)) (b + len body + 4)] ++
      compile body (b + 2) ++ [.asgn x (fun _ st => st x + 1), .jmp (b + 1)]

/-- The compiled code of `c` has length `len c`, whatever the placement `b`. Used in `compile_correct` to locate sub-blocks. -/
theorem compile_length : ∀ (c : Cmd) (b : ℕ), (compile c b).length = len c := by
  intro c
  induction c with
  | asgn => intro; rfl
  | qry => intro; rfl
  | seq c₁ c₂ ih₁ ih₂ => intro b; simp [compile, len, ih₁, ih₂]
  | ite c c₁ c₂ ih₁ ih₂ => intro b; simp [compile, len, ih₁, ih₂]; try omega
  | loop x body ih => intro b; simp [compile, len, ih]; try omega

/-- **One step of the flat machine** (`ans` answers the queries). -/
def fstep (code : List Ins) (ans : Ans) (q : ℕ) (c : ℕ × Store) : ℕ × Store :=
  match code[c.1]? with
  | none => c
  | some (.asgn x e) => (c.1 + 1, Function.update c.2 x (min (e q c.2) (capq q)))
  | some (.qry xd xp k b m) =>
    (c.1 + 1, Function.update (Function.update c.2 xd (qans ans q (k q c.2) (b q c.2) (m q c.2)).1)
      xp (qans ans q (k q c.2) (b q c.2) (m q c.2)).2)
  | some (.jz cd t) => if cd q c.2 then (c.1 + 1, c.2) else (t, c.2)
  | some (.jmp t) => (t, c.2)

/-- The code `l` sits at `b` in `code`. -/
def At (code : List Ins) (b : ℕ) (l : List Ins) : Prop := ∀ i < l.length, code[b + i]? = l[i]?

/-- If `l₁ ++ l₂` sits at `b` in `code`, then `l₁` sits at `b` and `l₂` at `b + l₁.length`. Used in `compile_correct`. -/
theorem At_append {code : List Ins} {b : ℕ} {l₁ l₂ : List Ins} (h : At code b (l₁ ++ l₂)) :
    At code b l₁ ∧ At code (b + l₁.length) l₂ := by
  constructor
  · intro i hi
    have := h i (by simp; omega)
    rw [this, List.getElem?_append_left hi]
  · intro i hi
    have := h (l₁.length + i) (by simp; omega)
    rw [← Nat.add_assoc] at this
    rw [this, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Read an instruction of a placed block: for `i < l.length`, `code[b + i]? = l[i]?`. Used in `compile_correct`. -/
theorem At_get {code : List Ins} {b : ℕ} {l : List Ins} (h : At code b l) (i : ℕ) (hi : i < l.length) :
    code[b + i]? = l[i]? := h i hi

/-- `At_get` with the position given as any `j` equal to `b + i`. Used in `compile_correct`. -/
theorem At_get' {code : List Ins} {b : ℕ} {l : List Ins} (h : At code b l) (i : ℕ)
    (hi : i < l.length) (j : ℕ) (hj : b + i = j) : code[j]? = l[i]? := hj ▸ h i hi

/-- Reachability by iterating `f` is transitive: if `y` is reached from `x` and `z` from `y`, then `z` is reached from `x` (iteration counts add). Used in `compile_correct`. -/
theorem iter_trans {α : Type*} (f : α → α) {x y z : α} (h₁ : ∃ j, f^[j] x = y)
    (h₂ : ∃ j, f^[j] y = z) : ∃ j, f^[j] x = z := by
  obtain ⟨j₁, h₁⟩ := h₁
  obtain ⟨j₂, h₂⟩ := h₂
  exact ⟨j₂ + j₁, by rw [Function.iterate_add_apply, h₁, h₂]⟩

/-- A single step `f x = y` is a reachability witness with one iteration. Used in `compile_correct`. -/
theorem iter_one {α : Type*} (f : α → α) {x y : α} (h : f x = y) : ∃ j, f^[j] x = y := ⟨1, h⟩

/-- The clamp `capq q = 4q + 4` is at least `q + 1`. -/
theorem capq_pos (q : ℕ) : q + 1 ≤ capq q := by unfold capq; omega

/-- **Compiler correctness.** -/
theorem compile_correct (code : List Ins) (ans : Ans) (q : ℕ) : ∀ (c : Cmd) (b : ℕ) (st : Store),
    wf c = true → At code b (compile c b) →
    ∃ j, (fstep code ans q)^[j] (b, st) = (b + len c, eval ans q c st) := by
  intro c
  induction c with
  | asgn x e =>
    intro b st _ hA
    have h := At_get hA 0 (by simp [compile])
    simp only [Nat.add_zero] at h
    refine iter_one _ ?_
    unfold fstep
    rw [h]; rfl
  | qry xd xp k bb m =>
    intro b st _ hA
    have h := At_get hA 0 (by simp [compile])
    simp only [Nat.add_zero] at h
    refine iter_one _ ?_
    unfold fstep
    rw [h]; rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    intro b st hw hA
    simp only [wf, Bool.and_eq_true] at hw
    obtain ⟨hA₁, hA₂⟩ := At_append hA
    rw [compile_length] at hA₂
    refine iter_trans _ (ih₁ b st hw.1 hA₁) ?_
    have := ih₂ (b + len c₁) (eval ans q c₁ st) hw.2 hA₂
    rw [show b + len c₁ + len c₂ = b + len (.seq c₁ c₂) by simp [len]; omega] at this
    exact this
  | ite cd c₁ c₂ ih₁ ih₂ =>
    intro b st hw hA
    simp only [wf, Bool.and_eq_true] at hw
    simp only [compile] at hA
    obtain ⟨hA', hA₂⟩ := At_append hA
    obtain ⟨hA'', -⟩ := At_append hA'
    obtain ⟨-, hA₁⟩ := At_append hA''
    have hz := At_get' hA 0 (by simp) b (by omega)
    have hj := At_get' hA (len c₁ + 1) (by simp [compile_length]) (b + 1 + len c₁)
      (by omega)
    have hA₁' : At code (b + 1) (compile c₁ (b + 1)) := by
      have e : b + [Ins.jz cd (b + len c₁ + 2)].length = b + 1 := by simp
      rw [e] at hA₁; exact hA₁
    have hA₂' : At code (b + len c₁ + 2) (compile c₂ (b + len c₁ + 2)) := by
      have e : b + ([Ins.jz cd (b + len c₁ + 2)] ++ compile c₁ (b + 1) ++
          [Ins.jmp (b + len c₁ + len c₂ + 2)]).length = b + len c₁ + 2 := by
        simp [compile_length]; omega
      rw [e] at hA₂; exact hA₂
    simp only [List.append_assoc, List.singleton_append, List.getElem?_cons_zero] at hz
    rw [List.getElem?_append_left (by simp [compile_length])] at hj
    rw [List.getElem?_append_right (by simp [compile_length]),
      show len c₁ + 1 - ([Ins.jz cd (b + len c₁ + 2)] ++ compile c₁ (b + 1)).length = 0 by
        simp [compile_length]] at hj
    simp only [List.getElem?_cons_zero] at hj
    by_cases hc : cd q st = true
    · refine iter_trans _ (iter_one _ (y := (b + 1, st)) ?_) ?_
      · unfold fstep; rw [hz]; simp [hc]
      refine iter_trans _ (ih₁ (b + 1) st hw.1 hA₁') ?_
      refine iter_one _ ?_
      unfold fstep
      rw [hj]
      show (b + len c₁ + len c₂ + 2, eval ans q c₁ st) = (b + len (.ite cd c₁ c₂), _)
      simp only [eval, hc, ite_true, len]
      congr 1; omega
    · refine iter_trans _ (iter_one _ (y := (b + len c₁ + 2, st)) ?_) ?_
      · unfold fstep; rw [hz]; simp [hc]
      have := ih₂ (b + len c₁ + 2) st hw.2 hA₂'
      rw [show b + len c₁ + 2 + len c₂ = b + len (.ite cd c₁ c₂) by simp [len]; omega] at this
      simp only [eval, hc]
      exact this
  | loop x body ih =>
    intro b st hw hA
    simp only [wf, Bool.and_eq_true, Bool.not_eq_true'] at hw
    simp only [compile] at hA
    obtain ⟨hA', -⟩ := At_append hA
    obtain ⟨-, hB⟩ := At_append hA'
    have hB' : At code (b + 2) (compile body (b + 2)) := by
      have e : b + [Ins.asgn x (fun _ _ => 1), Ins.jz (fun q st => decide (st x ≤ q))
          (b + len body + 4)].length = b + 2 := by simp
      rw [e] at hB; exact hB
    have h0 := At_get' hA 0 (by simp) b (by omega)
    have h1 := At_get' hA 1 (by simp) (b + 1) (by omega)
    have hi := At_get' hA (len body + 2) (by simp [compile_length]) (b + 2 + len body) (by omega)
    have hjp := At_get' hA (len body + 3) (by simp [compile_length]) (b + 2 + len body + 1)
      (by omega)
    simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1
    rw [List.getElem?_append_right (by simp [compile_length]),
      show len body + 2 - ([Ins.asgn x (fun _ _ => 1), Ins.jz (fun q st => decide (st x ≤ q))
          (b + len body + 4)] ++ compile body (b + 2)).length = 0 by
        simp [compile_length]] at hi
    rw [List.getElem?_append_right (by simp [compile_length]),
      show len body + 3 - ([Ins.asgn x (fun _ _ => 1), Ins.jz (fun q st => decide (st x ≤ q))
          (b + len body + 4)] ++ compile body (b + 2)).length = 1 by
        simp [compile_length]] at hjp
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hi hjp
    have hfx : ∀ S, eval ans q body S x = S x := fun S => eval_frame ans q body x hw.1 S
    -- the loop states
    set S : ℕ → Store := fun i => Function.update (loopIt (eval ans q body) x i st) x (i + 1)
    have hstart : fstep code ans q (b, st) = (b + 1, S 0) := by
      unfold fstep; rw [h0]
      show (b + 1, Function.update st x (min 1 (capq q))) = (b + 1, Function.update st x 1)
      rw [min_eq_left (by unfold capq; omega)]
    have hiter : ∀ i, i < q → ∃ j, (fstep code ans q)^[j] (b + 1, S i) = (b + 1, S (i + 1)) := by
      intro i hiq
      have hSx : S i x = i + 1 := Function.update_self _ _ _
      refine iter_trans _ (iter_one _ (y := (b + 2, S i)) ?_) ?_
      · unfold fstep; rw [h1]; simp [hSx]; omega
      refine iter_trans _ (ih (b + 2) (S i) hw.2 hB') ?_
      have hE : eval ans q body (S i) = loopIt (eval ans q body) x (i + 1) st := rfl
      refine iter_trans _ (iter_one _ (y := (b + 2 + len body + 1, S (i + 1))) ?_) (iter_one _ ?_)
      · unfold fstep
        rw [hi]
        dsimp only
        rw [hfx, hSx, min_eq_left (by unfold capq; omega), hE]
      · unfold fstep
        rw [hjp]
    have hall : ∀ i, i ≤ q → ∃ j, (fstep code ans q)^[j] (b + 1, S 0) = (b + 1, S i) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨0, rfl⟩
      | succ i ihi => intro hi; exact iter_trans _ (ihi (by omega)) (hiter i (by omega))
    refine iter_trans _ (iter_one _ hstart) (iter_trans _ (hall q le_rfl) (iter_one _ ?_))
    have hSx : S q x = q + 1 := Function.update_self _ _ _
    unfold fstep; rw [h1]
    simp only [hSx, show ¬ (q + 1 ≤ q) by omega, decide_false]
    show (b + len body + 4, S q) = (b + len (.loop x body), eval ans q (.loop x body) st)
    rfl

end MobilityMatters.Survey.Exploration.TreeLog
