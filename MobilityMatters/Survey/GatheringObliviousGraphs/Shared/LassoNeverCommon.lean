module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TbEnc
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd8
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd8Inj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HdestGg
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ViewGg

@[expose] public section

/-!
# A lasso of states on the cube of `y` is a run that is never gathered (shared)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9.
The six files `HypercubeUPath3ClawSideQ{OutPSquare,OutPStay,StayPStay}I{OnB,Stay}` each proved
`lasso_never` for their own canonical tables `cc6, cv6, cd6`; the proof uses these tables only through
the hypotheses `hrule` and `htab`.  Here it is proved once with the three tables as parameters.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, shared step | `lasso_never_gen` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.LassoNeverCommon

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.TbEnc (tb enc tb_enc)
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok not_solves_of dir3 sig gG)

/-- **An execution from a recursion**: positions that follow the rule, one robot per round in
the order `0, 1, …, k - 1`, with the adversary's frames `F`. -/
def mkExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → Wd d) (u : HRule)
    (pos : ℕ → Fin k → Wd d) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (actId k hk t)
      (hdest (pos t (actId k hk t)) (F t (actId k hk t))
        (u.move d (hview .none (pos t) (pos t (actId k hk t)) (F t (actId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := schedId k hk
  frame := F
  start := h0
  sched := schedId_ok k hk
  step_active t j hj := by
    have hj' : j = actId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ actId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- The sum of two codes. -/
def cmb (m n : Fin 8) : Fin 8 := enc (fun i => xor (tb m i) (tb n i))

/-- The action of `τ` on the codes (bit `j` goes to bit `τ j`). -/
def hatT (τ : Equiv.Perm (Fin 3)) (n : Fin 8) : Fin 8 := enc (fun i => tb n (τ.symm i))

/-- The offset of a code on a coordinate. -/
def bB {d : ℕ} (a b e : Fin d) (n : Fin 8) (l : Fin d) : Bool :=
  xor (decide (l = a) && tb n 0) (xor (decide (l = b) && tb n 1) (decide (l = e) && tb n 2))

/-- The node of code `n`: `y` with the coordinates of the bits of `n` flipped. -/
def nd8 {d : ℕ} (y : Wd d) (a b e : Fin d) (n : Fin 8) : Wd d := fun l => xor (y l) (bB a b e n l)

/-- Codes with the same bits are equal (checked by `decide`). -/
theorem tb_inj : ∀ n n' : Fin 8, (∀ j, tb n j = tb n' j) → n = n' := by decide

/-- The six permutations of `0, 1, 2`. -/
def permT : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2]

/-- The automorphism of the cube on codes: `n ↦ m ⊕ τ n`. -/
def gC (p : Fin 6) (m n : Fin 8) : Fin 8 := cmb m (hatT (permT p) n)

/-- Distinct codes give distinct nodes (the directions `a, b, e` are distinct). -/
theorem nd8_inj {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) :
    Function.Injective (nd8 y a b e) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Nd8Inj.nd8_inj_gen tb tb_inj y hab hea heb

/-- The automorphism of index `p` and translation `m` acts on the codes as `gC p m`. -/
theorem g_nd8C {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (p : Fin 6) (m n : Fin 8) :
    gG (sig hinj (permT p)) (nd8 y a b e m) y (nd8 y a b e n) = nd8 y a b e (gC p m n) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.GNd8.g_nd8_gen tb enc tb_enc y hab hea heb
    hinj (permT p) m n

/-- The table conditions of a lasso at the state `i`, for the canonical tables `cc cv cd`. -/
abbrev TabOk {k N : ℕ} (cc : Fin 6 → Fin 4 → Fin 8) (cv cd : Fin 6 → Fin 8)
    (orb : Fin N → Fin k → Fin 8) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 6) (pm : Fin N → Fin 6) (tr : Fin N → Fin 8) (i : Fin N) : Prop :=
  (∀ n, (∃ r, orb i r = n) ↔ (∃ r, gC (pm i) (tr i) (cc (cls i) r) = n)) ∧
    orb i (ac i) = gC (pm i) (tr i) (cv (cls i)) ∧
    Function.update (orb i) (ac i) (gC (pm i) (tr i) (cd (cls i))) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered**, for any canonical
tables `cc cv cd`. -/
theorem lasso_never_gen (cc : Fin 6 → Fin 4 → Fin 8) (cv cd : Fin 6 → Fin 8)
    (u : HRule) {d k N : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (ρ : Fin 6 → Equiv.Perm (Fin d))
    (hrule : ∀ j, hdest (nd8 y a b e (cv j)) (ρ j) (u.move d (hview .none
      (fun r => nd8 y a b e (cc j r)) (nd8 y a b e (cv j)) (ρ j))) = nd8 y a b e (cd j))
    (orb : Fin N → Fin k → Fin 8) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 6) (pm : Fin N → Fin 6) (tr : Fin N → Fin 8) (i0 : Fin N)
    (hac0 : (ac i0).val = 0) (htab : ∀ i, TabOk cc cv cd orb nx ac cls pm tr i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => nd8 y a b e (orb i0 r)⟩ := by
  have hact : ∀ t, actId k hk t = ac (idxL nx i0 t) := by
    intro t
    induction t with
    | zero =>
      apply Fin.ext
      show 0 % k = (ac i0).val
      rw [hac0, Nat.zero_mod]
    | succ t ih =>
      have h1 := congrArg Fin.val ih
      apply Fin.ext
      show (t + 1) % k = (ac (nx (idxL nx i0 t))).val
      rw [(htab _).2.2.2.1, ← h1]
      exact (Nat.mod_add_mod t k 1).symm
  refine not_solves_of (mkExec hd hk _ u (fun t r => nd8 y a b e (orb (idxL nx i0 t) r))
    (fun t _ => sig hinj (permT (pm (idxL nx i0 t))) * ρ (cls (idxL nx i0 t))) rfl
    (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    obtain ⟨h1, h2, h3, -, -⟩ := htab (idxL nx i0 t)
    set i := idxL nx i0 t with hi
    show (fun r => nd8 y a b e (orb (nx i) r)) = _
    set p := pm i
    set cl := cls i
    set m := tr i
    have hp : nd8 y a b e (orb i (ac i)) =
        gG (sig hinj (permT p)) (nd8 y a b e m) y (nd8 y a b e (cv cl)) := by
      rw [h2, g_nd8C y hab hea heb]
    have hocc : ∀ w, (∃ r, nd8 y a b e (orb i r) = w) ↔
        (∃ r, gG (sig hinj (permT p)) (nd8 y a b e m) y (nd8 y a b e (cc cl r)) = w) := by
      intro w
      simp only [g_nd8C y hab hea heb]
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 (orb i r)).mp ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 _).mpr ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
    show _ = Function.update (fun r => nd8 y a b e (orb i r)) (ac i)
      (hdest (nd8 y a b e (orb i (ac i))) (sig hinj (permT p) * ρ cl)
        (u.move d (hview .none (fun r => nd8 y a b e (orb i r)) (nd8 y a b e (orb i (ac i)))
          (sig hinj (permT p) * ρ cl))))
    rw [hp, ViewGg.view_gG_gen (sig hinj (permT p)) (ρ cl) (nd8 y a b e m) y
      (fun r => nd8 y a b e (cc cl r)) _ _ hocc, HdestGg.hdest_gG_gen, hrule cl,
      g_nd8C y hab hea heb, ← h3]
    funext r
    by_cases hr : r = ac i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  · obtain ⟨r, hr⟩ := (htab (idxL nx i0 t)).2.2.2.2
    exact hr (nd8_inj y hab hea heb (hg r _))

end MobilityMatters.Survey.GatheringObliviousGraphs.LassoNeverCommon
