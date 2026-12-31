module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CbPNe
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre and the star leave, the next leaf stays, the robot at the far node stays

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1555
(`path3_bad_endOut_high_cOut_tOut_qStay`, `HypercubeUPath3EndOutHighCOutTFQStay.lean`), split by
the answer `R` of the rule at the view of the robot at `flipR (flipR y a) g` (frame `1`, occupied
`flipR (flipR y a) g`, `flipR y b`, `flipR y f`): here the robot at the far node stays.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the far node stays | `path3_bad_endOut_high_cOut_tOut_qStay_rStay` | PROVED |

**Proof.** Three single robots `y, x = flipR y a, z = flipR y b`, round-robin order `y, x, z`,
frames `1`.  Round 0: the centre `y` sees the view of `hC` and moves to `w = flipR y f`.  Round 1:
`x` sees the view of `hT` and moves to `P = flipR x g`.  From round 2 on the occupied nodes
`P, z, w` are frozen: `z` (frame `1`) sees the view of `hQ`, `w` (frame `swap b f`) sees that same
view (the words `rsTr` of the three nodes agree up to a permutation of the robots), `P` (frame `1`)
sees the view of `hR`; all stay.  Robots `1` and `2` never meet (`x ≠ z`, `P ≠ z`).  `hA`, `hE` and
`4 ≤ d` are not needed.  Helpers of `HypercubeUPath3EndOutHighCOutT0.lean` copied under the prefix
`rs`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayRStay

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-! ## Helpers (copied from `HypercubeUPath3EndOutHighCOutT0.lean` under new names) -/

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def rsActId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

/-- The round robin `0, 1, …, k - 1`. -/
def rsSched (k : ℕ) (hk : 1 ≤ k) : MobilityMatters.Schedule.RoundSchedule (Fin k) :=
  fun t => {rsActId k hk t}

/-- **The round robin `rsSched k hk` is a schedule of the variant `hypercube_rr`**: the
scheduler `sequential` with the order `round-robin` allows it.  It is sequential (round `t`
activates exactly the one robot `rsActId k hk t = t % k`, and every robot `a` is active again in
the round `t * k + a ≥ t`, for every `t`), and it is a `RoundRobin` whose cyclic order is the
identity permutation `1` (robot `j` is activated in the rounds `t` with `t % k = j`).  Used as
the field `sched` of `rsExec`. -/
theorem rsSched_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (rsSched k hk) := by
  show MobilityMatters.Schedule.IsSequential (rsSched k hk) ∧
    RoundRobin (rsSched k hk)
  refine ⟨⟨fun t => ⟨rsActId k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({rsActId k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [rsActId, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({rsActId k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1; ext; simp [rsActId, hj]

/-- An execution from a recursion, one robot per round in the order `0, 1, …, k - 1`. -/
def rsExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → Fin d → Bool) (u : HRule)
    (pos : ℕ → Fin k → Fin d → Bool) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (rsActId k hk t)
      (hdest (pos t (rsActId k hk t)) (F t (rsActId k hk t))
        (u.move d (hview .none (pos t) (pos t (rsActId k hk t)) (F t (rsActId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := rsSched k hk
  frame := F
  start := h0
  sched := rsSched_ok k hk
  step_active t j hj := by
    have hj' : j = rsActId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ rsActId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem rs_hview_none {d k : ℕ} (c : Fin k → Fin d → Bool) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone.hview_none c p π z

/-- The position, in the frame `(p, π)`, of the node `n`. -/
def rsTr {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (n : Fin d → Bool) :
    Fin d → Bool :=
  fun j => xor (p (π j)) (n (π j))

/-- **`rsTr` inverts the frame**: the node `n` is the word `q` of the frame `(p, π)`
(`n = hframe p π q`, i.e. `n = p ⊕ π q`) iff `q` is the position `rsTr p π n` of `n` in that
frame.  Rewrites the occupancy test of the view in `rs_view_eq`. -/
theorem rs_hframe_iff {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (n q : Fin d → Bool) :
    n = hframe p π q ↔ q = rsTr p π n := by
  constructor
  · intro h
    funext j
    have h1 := congrFun h (π j)
    simp only [hframe, Equiv.symm_apply_apply] at h1
    simp only [rsTr]
    revert h1
    cases p (π j) <;> cases q j <;> cases n (π j) <;> simp
  · intro h
    subst h
    funext i
    simp only [hframe, rsTr, Equiv.apply_symm_apply]
    cases p i <;> cases n i <;> simp

/-- Two configurations whose nodes have the same positions in the two frames give the same view. -/
theorem rs_view_eq {d k k' : ℕ} (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool)
    (p p' : Fin d → Bool) (π π' : Equiv.Perm (Fin d))
    (h1 : ∀ r, ∃ r', rsTr p π (c r) = rsTr p' π' (c' r'))
    (h2 : ∀ r', ∃ r, rsTr p' π' (c' r') = rsTr p π (c r)) :
    hview .none c p π = hview .none c' p' π' := by
  funext q
  rw [rs_hview_none, rs_hview_none]
  have e : (∃ r, c r = hframe p π q) ↔ (∃ r', c' r' = hframe p' π' q) := by
    simp only [rs_hframe_iff]
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨r', h⟩ := h1 r
      exact ⟨r', hr.trans h⟩
    · rintro ⟨r', hr⟩
      obtain ⟨r, h⟩ := h2 r'
      exact ⟨r, hr.trans h⟩
  by_cases hz : ∃ r, c r = hframe p π q
  · simp only [hz, e.mp hz, ite_true]
  · have hz' : ¬ ∃ r', c' r' = hframe p' π' q := fun h' => hz (e.mpr h')
    simp only [hz, hz', ite_false]

/-- **A robot sees its own node at the origin**: in every frame `(p, π)` the position of `p`
itself is the zero word, so it agrees with the position of `p'` in any other frame `(p', π')`.
Matches the observer's own node in the view comparisons of `hQ0`. -/
theorem rs_tr_self {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (p' : Fin d → Bool)
    (π' : Equiv.Perm (Fin d)) : rsTr p π p = rsTr p' π' p' := by
  funext j
  simp [rsTr]

/-- **Position of one neighbour of `y` seen from another**: in the frame of the node
`flipR y c` with the permutation `π`, the node `flipR y e` sits at the word whose coordinate `j`
is `[π j = c] xor [π j = e]` (the zero word if `c = e`, else the word with the two coordinates
`π⁻¹ c`, `π⁻¹ e`). -/
theorem rs_trF1 {d : ℕ} (y : Fin d → Bool) (c e : Fin d) (π : Equiv.Perm (Fin d)) :
    rsTr (flipR y c) π (flipR y e) = fun j => xor (decide (π j = c)) (decide (π j = e)) := by
  funext j
  simp only [rsTr, flipR]
  cases y (π j) <;> cases decide (π j = c) <;> cases decide (π j = e) <;> simp

/-- **Position of the far node `P = flipR (flipR y a) g` seen from a neighbour of `y`**: in the
frame of `flipR y c` with the permutation `π`, coordinate `j` of the position of `P` is
`[π j = c] xor [π j = a] xor [π j = g]`. -/
theorem rs_trF2 {d : ℕ} (y : Fin d → Bool) (a g c : Fin d) (π : Equiv.Perm (Fin d)) :
    rsTr (flipR y c) π (flipR (flipR y a) g) =
      fun j => xor (decide (π j = c)) (xor (decide (π j = a)) (decide (π j = g))) := by
  funext j
  simp only [rsTr, flipR]
  cases y (π j) <;> cases decide (π j = c) <;> cases decide (π j = a) <;>
    cases decide (π j = g) <;> simp

/-- **The robots at `w = flipR y f` and `z = flipR y b` see each other alike**: for `b ≠ f`,
the position of `z` in the frame of `w` with the permutation `swap b f` equals the position of
`w` in the frame of `z` with the identity.  One of the three matchings that give the robot at
`w` (frame `swap b f`) the same view as the robot at `z` (frame `1`, answer `hQ`) in `hQ0`. -/
theorem rs_trW {d : ℕ} (y : Fin d → Bool) (b f : Fin d) (hbf : b ≠ f) :
    rsTr (flipR y f) (Equiv.swap b f) (flipR y b) = rsTr (flipR y b) 1 (flipR y f) := by
  have hfb : f ≠ b := hbf.symm
  rw [rs_trF1, rs_trF1]
  funext j
  by_cases hjb : j = b <;> by_cases hjf : j = f <;> simp_all [Equiv.swap_apply_def]

/-- **The far node `P = flipR (flipR y a) g` is seen alike from `w` and `z`**: when `a, b, f, g`
are pairwise distinct (`a ≠ b`, `f ∉ {a, b}`, `g ∉ {a, b, f}`), the position of `P` in the frame
of `w = flipR y f` with the permutation `swap b f` equals its position in the frame of
`z = flipR y b` with the identity (the swap exchanges the coordinates `b` and `f` and fixes `a`
and `g`).  Used in `hQ0`. -/
theorem rs_trP {d : ℕ} (y : Fin d → Bool) (a b f g : Fin d) (hab : a ≠ b) (hfa : f ≠ a)
    (hfb : f ≠ b) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) :
    rsTr (flipR y f) (Equiv.swap b f) (flipR (flipR y a) g) =
      rsTr (flipR y b) 1 (flipR (flipR y a) g) := by
  have hbf : b ≠ f := hfb.symm
  have hba : b ≠ a := hab.symm
  have haf : a ≠ f := hfa.symm
  have hag : a ≠ g := hga.symm
  have hbg : b ≠ g := hgb.symm
  have hfg : f ≠ g := hgf.symm
  rw [rs_trF2, rs_trF2]
  funext j
  by_cases hjb : j = b <;> by_cases hjf : j = f <;> simp_all [Equiv.swap_apply_def] <;>
    first
      | rfl
      | (congr 1 <;> exact decide_eq_decide.mpr Iff.rfl)
      | convert rfl

/-- **A move in the identity frame**: the answer `some g` read in the frame `(p, 1)` sends the
robot at `p` to the neighbour `flipR p g`.  Gives the moves of rounds `0` (`y` to `w = flipR y f`)
and `1` (`x` to `P = flipR x g`). -/
theorem rs_hdest_one {d : ℕ} (p : Fin d → Bool) (g : Fin d) : hdest p 1 (some g) = flipR p g := by
  funext j
  first
    | rfl
    | simp [hdest, hframe, unitW, flipR]

/-- **Distinct coordinates give distinct neighbours**: for `a ≠ b`, `flipR y a ≠ flipR y b`
(they differ at the coordinate `a`).  Shows that robots `1` (at `x = flipR y a`) and `2` (at
`z = flipR y b`) are apart in rounds `0` and `1`. -/
theorem rs_flip_ne {d : ℕ} (y : Fin d → Bool) {a b : Fin d} (h : a ≠ b) : flipR y a ≠ flipR y b :=
  fun h' => by have := congrFun h' a; simp [flipR, h] at this

/-- **The far node is not `z`**: for `a ≠ b` and `g ≠ a`, `flipR (flipR y a) g ≠ flipR y b`
(they differ at the coordinate `a`).  Shows that robots `1` (at `P`) and `2` (at `z`) are apart
from round `2` on. -/
theorem rs_P_ne {d : ℕ} (y : Fin d → Bool) {a b g : Fin d} (hab : a ≠ b) (hga : g ≠ a) :
    flipR (flipR y a) g ≠ flipR y b := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CbPNe.cb_P_ne y hab hga

/-- At the view `R`, the robot at the far node stays. -/
theorem path3_bad_endOut_high_cOut_tOut_qStay_rStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = none)
    (hR : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR (flipR y a) g) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hk : 1 ≤ 3 := by norm_num
  let x := flipR y a
  let z := flipR y b
  let w := flipR y f
  let st : Fin 3 → Fin d → Bool := ![y, x, z]
  let st1 : Fin 3 → Fin d → Bool := ![w, x, z]
  let st2 : Fin 3 → Fin d → Bool := ![w, flipR x g, z]
  let Fr : Fin 3 → Equiv.Perm (Fin d) := ![Equiv.swap b f, 1, 1]
  -- round 0: the centre leaves
  have hC' : u.move d (hview .none st y 1) = some f := by
    refine Eq.trans (congrArg (u.move d) ?_) hC
    apply rs_view_eq
    · intro r; fin_cases r
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    · intro r; fin_cases r
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
  -- round 1: the leaf `x` leaves
  have hT1 : u.move d (hview .none st1 x 1) = some g := by
    refine Eq.trans (congrArg (u.move d) ?_) hT
    apply rs_view_eq
    · intro r; fin_cases r
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro r; fin_cases r
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
  -- the frozen occupancy `{P, z, w}`
  have hQ0 : u.move d (hview .none st2 w (Equiv.swap b f)) = none := by
    refine Eq.trans (congrArg (u.move d) ?_) hQ
    apply rs_view_eq
    · intro r; fin_cases r
      · exact ⟨1, rs_tr_self _ _ _ _⟩
      · exact ⟨0, rs_trP y a b f g hab hfa hfb hga hgb hgf⟩
      · exact ⟨2, rs_trW y b f (Ne.symm hfb)⟩
    · intro r; fin_cases r
      · exact ⟨1, (rs_trP y a b f g hab hfa hfb hga hgb hgf).symm⟩
      · exact ⟨0, rs_tr_self _ _ _ _⟩
      · exact ⟨2, (rs_trW y b f (Ne.symm hfb)).symm⟩
  have hR1 : u.move d (hview .none st2 (flipR x g) 1) = none := by
    refine Eq.trans (congrArg (u.move d) ?_) hR
    apply rs_view_eq
    · intro r; fin_cases r
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro r; fin_cases r
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
  have hQ2 : u.move d (hview .none st2 z 1) = none := by
    refine Eq.trans (congrArg (u.move d) ?_) hQ
    apply rs_view_eq
    · intro r; fin_cases r
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro r; fin_cases r
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
  have hS : ∀ r : Fin 3, u.move d (hview .none st2 (st2 r) (Fr r)) = none := by
    intro r; fin_cases r
    · exact hQ0
    · exact hR1
    · exact hQ2
  let pos : ℕ → Fin 3 → Fin d → Bool := fun t => if t = 0 then st else if t = 1 then st1 else st2
  let F : ℕ → Fin 3 → Equiv.Perm (Fin d) := fun t r => if t < 2 then 1 else Fr r
  have p2 : ∀ n, 2 ≤ n → pos n = st2 := by
    intro n hn
    show (if n = 0 then st else if n = 1 then st1 else st2) = st2
    rw [if_neg (by omega), if_neg (by omega)]
  have F2 : ∀ n, 2 ≤ n → F n = Fr := by
    intro n hn
    funext r
    show (if n < 2 then (1 : Equiv.Perm (Fin d)) else Fr r) = Fr r
    rw [if_neg (by omega)]
  have a0 : rsActId 3 hk 0 = 0 := rfl
  have a1 : rsActId 3 hk 1 = 1 := rfl
  have hstep : ∀ t, pos (t + 1) = Function.update (pos t) (rsActId 3 hk t)
      (hdest (pos t (rsActId 3 hk t)) (F t (rsActId 3 hk t))
        (u.move d (hview .none (pos t) (pos t (rsActId 3 hk t)) (F t (rsActId 3 hk t))))) := by
    intro t
    by_cases h0 : t = 0
    · subst h0
      rw [a0]
      have hm : u.move d (hview .none (pos 0) (pos 0 0) (F 0 0)) = some f := hC'
      rw [hm]
      funext r j
      fin_cases r
      · exact (congrFun (rs_hdest_one y f) j).symm
      · rfl
      · rfl
    · by_cases h1 : t = 1
      · subst h1
        rw [a1]
        have hm : u.move d (hview .none (pos 1) (pos 1 1) (F 1 1)) = some g := hT1
        rw [hm]
        funext r j
        fin_cases r
        · rfl
        · exact (congrFun (rs_hdest_one x g) j).symm
        · rfl
      · have ht : 2 ≤ t := by omega
        rw [p2 (t + 1) (by omega), p2 t ht, F2 t ht, hS (rsActId 3 hk t)]
        show st2 = Function.update st2 _ (st2 _)
        rw [Function.update_eq_self]
  refine ⟨3, hk, st, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · intro hs
    refine not_gathers_of_forall (fun t hg => ?_) (hs.2 (rsExec hd hk st u pos F rfl hstep))
    have h12 : pos t 1 = pos t 2 := hg 1 2
    by_cases h0 : t = 0
    · subst h0
      exact rs_flip_ne y hab h12
    · by_cases h1 : t = 1
      · subst h1
        exact rs_flip_ne y hab h12
      · rw [p2 t (by omega)] at h12
        exact rs_P_ne y hab hga h12

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayRStay
