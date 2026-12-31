module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TwoAdjacent

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay and inner nodes move inward

| Source | Lean | Status |
|---|---|---|
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6) | `fiveFour_esmiInnerTower` | PROVED (CONDITIONAL: the move hypotheses `h0`, `h1` and the tower hypothesis of this case) |

Case where an inner node starts with a tower (piece of hub task #1396), under no multiplicity
detection and round robin, for every team `k ≥ 5` and every multiplicity of the start.

Relative to the hole `y` the endpoints are `y + 1`, `y + 4` and the inner nodes `y + 2`,
`y + 3 = y + 2 + 1`.  **The adversary** orients the robots on `y + 1`, `y + 2` with `+1` and the
others with `-1` (`esit_o`).  While the hole is the only empty node, an endpoint robot then sees
`[1, 1, 1, 1, 0]` with the hole behind it and stays (`h0`), and an inner robot sees the hole at
`-2` and steps to the other inner node (`h1`) (`esit_abs`, a finite check; `esit_dest`).
The order is one fixed cyclic permutation starting with three inner robots `a, b, d`: `a, d` the
two robots of the tower, `b` a robot on the other inner node (`ta_perm_three`).  Every inner robot
stands on the inner node of parity `start bit + activations` (`esit_F`, `esit_run`), and in every
round two consecutive robots of `a, b, d` stand on different inner nodes (`esit_split`, the
argument of `ta_posF_split`), so both inner nodes, both endpoints and only them stay occupied
(`esit_hole`), and the configuration is never gathered (`esit_ng`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Finite facts on `ZMod 5` for every hole `y`: the nodes `y+1`, `y+2`, `y+2+1` are different from `y` and pairwise different, `y-2 = y+2+1`, and the endpoint `y+4` differs from both inner nodes. Proved by `decide`. -/
theorem esit_facts : ∀ y : ZMod 5, y + 1 ≠ y ∧ y + 2 ≠ y ∧ y + 2 + 1 ≠ y ∧ y + 1 ≠ y + 2 ∧
    y + 1 ≠ y + 2 + 1 ∧ y + 2 ≠ y + 2 + 1 ∧ y - 2 = y + 2 + 1 ∧ y + 4 ≠ y + 2 ∧
    y + 4 ≠ y + 2 + 1 := by
  decide

/-- Every node `q` of the 5-ring other than the hole `y` is an endpoint `y+1` or `y+4`, or an inner node `y+2` or `y+2+1`. Proved by `decide`. -/
theorem esit_cases : ∀ y q : ZMod 5, q ≠ y →
    q = y + 1 ∨ q = y + 2 ∨ q = y + 2 + 1 ∨ q = y + 4 := by
  decide

/-- The adversary's orientation of a robot on `p`: `+1` on `y + 1`, `y + 2`, else `-1`. -/
def esit_o (y p : ZMod 5) : Bool := decide (p = y + 1 ∨ p = y + 2)

/-- Where a robot on `p` goes: the inner robots swap inner nodes, the endpoints stay. -/
def esit_nx (y p : ZMod 5) : ZMod 5 :=
  if p = y + 2 then y + 2 + 1 else if p = y + 2 + 1 then y + 2 else p

/-- `p` is an inner node. -/
abbrev esit_in (y p : ZMod 5) : Prop := p = y + 2 ∨ p = y + 2 + 1

/-- The hole `y` is the only empty node. -/
def esit_Hole {k : ℕ} (y : ZMod 5) (c : Fin k → ZMod 5) : Prop :=
  (∀ l, c l ≠ y) ∧ ∀ x, x ≠ y → ∃ l, c l = x

/-- **The finite check** of the views and moves of the adversary's orientation. -/
theorem esit_abs : ∀ y p : ZMod 5, p ≠ y →
    ((∀ z : ZMod 5, (if p + sign (esit_o y p) * z = y then 0 else 1 : ℕ) =
        if z = -1 then 0 else 1) ∧ p + sign (esit_o y p) * 0 = esit_nx y p) ∨
    ((∀ z : ZMod 5, (if p + sign (esit_o y p) * z = y then 0 else 1 : ℕ) =
        if z = -2 then 0 else 1) ∧ p + sign (esit_o y p) * 1 = esit_nx y p) := by
  decide

/-- While the hole `y` is the only empty node (`esit_Hole y c`), the view of a robot on `p` with orientation `o`, without multiplicity detection, is `0` at the offset `z` where `p + sign o * z = y` and `1` elsewhere. -/
theorem esit_view {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (hc : esit_Hole y c) (p : ZMod 5)
    (o : Bool) : view .none c p o = fun z => if p + sign o * z = y then 0 else 1 := by
  funext z
  simp only [view, cap_none_eq, count_eq_zero_iff]
  by_cases h : p + sign o * z = y
  · rw [ite_eq_left h, ite_eq_left]
    intro l hl
    exact hc.1 l (hl.trans h)
  · rw [ite_eq_right h, ite_eq_right]
    obtain ⟨l, hl⟩ := hc.2 _ h
    exact fun hall => hall l hl

/-- Under `esit_Hole y c` and the move hypotheses `h0` (view `[1,1,1,1,0]` with the hole behind: stay) and `h1` (hole at `-2`: step forward), the destination of robot `j` under the adversary orientation `esit_o` is `esit_nx y (c j)`: endpoints stay, inner robots swap inner nodes. Uses `esit_abs` and `esit_view`. -/
theorem esit_dest (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (y : ZMod 5)
    (hc : esit_Hole y c)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd) (j : Fin alg.robots) :
    dest .none alg c (esit_o y (c j)) j = esit_nx y (c j) := by
  rcases esit_abs y (c j) (hc.1 j) with ⟨hv, hd⟩ | ⟨hv, hd⟩
  · have hv' : view .none c (c j) (esit_o y (c j)) = fun z => if z = -1 then 0 else 1 := by
      rw [esit_view c y hc]; exact funext hv
    unfold dest; rw [hv', h0]; exact hd
  · have hv' : view .none c (c j) (esit_o y (c j)) = fun z => if z = -2 then 0 else 1 := by
      rw [esit_view c y hc]; exact funext hv
    unfold dest; rw [hv', h1]; exact hd

/-- For a robot on an inner node `p` (`p = y+2` or `p = y+2+1`, the two being different by `hx`), `esit_nx y p` is the other inner node `ta_oth (y+2) p`, which links this case to the parity machinery of `TwoAdjacent`. -/
theorem esit_nx_oth (y p : ZMod 5) (hx : y + 2 ≠ y + 2 + 1) (h : p = y + 2 ∨ p = y + 2 + 1) :
    esit_nx y p = ta_oth (y + 2) p := by
  unfold esit_nx ta_oth
  rcases h with h | h
  · rw [ite_eq_left h, ite_eq_left h]
  · have h' : p ≠ y + 2 := by rw [h]; exact hx.symm
    rw [ite_eq_right h', ite_eq_left h, ite_eq_right h']

theorem esit_posF_cases {k : ℕ} (x : ZMod 5) (β : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (t : ℕ)
    (l : Fin k) : ta_posF x β π t l = x ∨ ta_posF x β π t l = x + 1 :=
  ta_node_cases x _

theorem esit_two {α : Type} {x x' u v q : α} (hu : u = x ∨ u = x') (hv : v = x ∨ v = x')
    (huv : u ≠ v) (hq : q = x ∨ q = x') : q = u ∨ q = v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl huv

/-- **The parity argument** (as `ta_posF_split`, naming the robots): in every round two of the
first three robots of the order, consecutive in it, stand on different nodes. -/
theorem esit_split {k : ℕ} (hk : 3 ≤ k) {x : ZMod 5} (hx : x ≠ x + 1) (β : Fin k → ℕ)
    (hβ : ∀ j, β j ≤ 1) (π : Equiv.Perm (Fin k)) (a b d : Fin k)
    (ha : π ⟨0, by omega⟩ = a) (hb : π ⟨1, by omega⟩ = b) (hd : π ⟨2, by omega⟩ = d)
    (had : β a = β d) (hab : β a ≠ β b) (t : ℕ) :
    ta_posF x β π t a ≠ ta_posF x β π t b ∨ ta_posF x β π t b ≠ ta_posF x β π t d := by
  have e0 : (π.symm a).val = 0 := by rw [← ha, Equiv.symm_apply_apply]
  have e1 : (π.symm b).val = 1 := by rw [← hb, Equiv.symm_apply_apply]
  have e2 : (π.symm d).val = 2 := by rw [← hd, Equiv.symm_apply_apply]
  have := hβ a; have := hβ b; have := hβ d
  by_cases hr : t % k = 1
  · right
    unfold ta_posF
    refine ta_node_ne hx ?_
    rw [e1, e2]; unfold ta_flips; split_ifs <;> omega
  · left
    unfold ta_posF
    refine ta_node_ne hx ?_
    rw [e0, e1]; unfold ta_flips; split_ifs <;> omega

/-- The explicit run: inner robots flip by parity, endpoint robots stay. -/
def esit_F {k : ℕ} (y : ZMod 5) (s0 : Fin k → ZMod 5) (π : Equiv.Perm (Fin k)) (t : ℕ)
    (l : Fin k) : ZMod 5 :=
  if esit_in y (s0 l) then ta_posF (y + 2) (ta_bit (y + 2) s0) π t l else s0 l

/-- The run of the program under the adversary: round robin in the order `π`. -/
def esit_pos (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (y : ZMod 5) (c0 : Fin alg.robots → ZMod 5) : ℕ → Fin alg.robots → ZMod 5
  | 0 => c0
  | t + 1 => Function.update (esit_pos alg hk π y c0 t) (ta_act alg.robots hk π t)
      (dest .none alg (esit_pos alg hk π y c0 t)
        (esit_o y (esit_pos alg hk π y c0 t (ta_act alg.robots hk π t)))
        (ta_act alg.robots hk π t))

theorem esit_pos_succ (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (y : ZMod 5) (c0 : Fin alg.robots → ZMod 5) (t : ℕ) :
    esit_pos alg hk π y c0 (t + 1) = Function.update (esit_pos alg hk π y c0 t)
      (ta_act alg.robots hk π t)
      (dest .none alg (esit_pos alg hk π y c0 t)
        (esit_o y (esit_pos alg hk π y c0 t (ta_act alg.robots hk π t)))
        (ta_act alg.robots hk π t)) := rfl

theorem esit_F0 {k : ℕ} (y : ZMod 5) (s0 : Fin k → ZMod 5) (π : Equiv.Perm (Fin k)) :
    esit_F y s0 π 0 = s0 := by
  have hx : y + 2 ≠ y + 2 + 1 := (esit_facts y).2.2.2.2.2.1
  funext l
  unfold esit_F
  split_ifs with hin
  · unfold ta_posF ta_flips
    simp only [Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, ite_false, add_zero]
    unfold ta_node ta_bit
    rcases hin with h | h
    · rw [ite_eq_left h, ite_eq_left (by norm_num : 0 % 2 = 0)]; exact h.symm
    · rw [ite_eq_right (show s0 l ≠ y + 2 by rw [h]; exact hx.symm)]
      rw [ite_eq_right (by norm_num : ¬ 1 % 2 = 0)]; exact h.symm
  · rfl

theorem esit_run (alg : RingProgram) (hk : 3 ≤ alg.robots) (hk0 : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) (y : ZMod 5) (s0 : Fin alg.robots → ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd)
    (hF : ∀ t, esit_Hole y (esit_F y s0 π t)) (hF0 : esit_F y s0 π 0 = s0) :
    ∀ t, esit_pos alg hk0 π y s0 t = esit_F y s0 π t := by
  have hx : y + 2 ≠ y + 2 + 1 := (esit_facts y).2.2.2.2.2.1
  intro t
  induction t with
  | zero => exact hF0.symm
  | succ t ih =>
    rw [esit_pos_succ, ih, esit_dest alg _ y (hF t) h0 h1]
    funext l
    by_cases hl : l = ta_act alg.robots hk0 π t
    · subst hl
      rw [Function.update_self]
      unfold esit_F
      split_ifs with hin
      · rw [esit_nx_oth y _ hx (esit_posF_cases _ _ _ _ _)]
        unfold ta_posF ta_act
        simp only [Equiv.symm_apply_apply]
        rw [ta_flips_self _ _ (by omega), ← add_assoc, ta_node_succ hx]
      · unfold esit_nx
        rw [ite_eq_right (fun h => hin (Or.inl h)), ite_eq_right (fun h => hin (Or.inr h))]
    · rw [Function.update_of_ne hl]
      unfold esit_F
      split_ifs with hin
      · unfold ta_posF
        rw [ta_flips_other _ _ _ (by omega) (π.symm l).isLt
          (fun h => hl ((Equiv.symm_apply_eq π).mp (Fin.ext h)))]
      · rfl

theorem esit_hole {k : ℕ} (y : ZMod 5) (s0 : Fin k → ZMod 5) (hy : ∀ j, s0 j ≠ y)
    (hcov : ∀ x, x ≠ y → ∃ j, s0 j = x) (π : Equiv.Perm (Fin k)) (a b d : Fin k)
    (hia : esit_in y (s0 a)) (hib : esit_in y (s0 b)) (hid : esit_in y (s0 d))
    (hsplit : ∀ t, ta_posF (y + 2) (ta_bit (y + 2) s0) π t a ≠
        ta_posF (y + 2) (ta_bit (y + 2) s0) π t b ∨
      ta_posF (y + 2) (ta_bit (y + 2) s0) π t b ≠ ta_posF (y + 2) (ta_bit (y + 2) s0) π t d)
    (t : ℕ) : esit_Hole y (esit_F y s0 π t) := by
  obtain ⟨-, f2, f3, f12, f13, -, -, f42, f43⟩ := esit_facts y
  have hFin : ∀ l, esit_in y (s0 l) →
      esit_F y s0 π t l = ta_posF (y + 2) (ta_bit (y + 2) s0) π t l :=
    fun l h => ite_eq_left h
  refine ⟨fun l => ?_, fun q hq => ?_⟩
  · by_cases h : esit_in y (s0 l)
    · rw [hFin l h]
      rcases esit_posF_cases (y + 2) (ta_bit (y + 2) s0) π t l with e | e <;> rw [e]
      · exact f2
      · exact f3
    · unfold esit_F; rw [ite_eq_right h]; exact hy l
  · have hinner : ∀ q', esit_in y q' → ∃ l, esit_F y s0 π t l = q' := by
      intro q' hq'
      rcases hsplit t with h | h
      · rcases esit_two (esit_posF_cases _ _ _ _ a) (esit_posF_cases _ _ _ _ b) h hq' with e | e
        · exact ⟨a, by rw [hFin a hia, e]⟩
        · exact ⟨b, by rw [hFin b hib, e]⟩
      · rcases esit_two (esit_posF_cases _ _ _ _ b) (esit_posF_cases _ _ _ _ d) h hq' with e | e
        · exact ⟨b, by rw [hFin b hib, e]⟩
        · exact ⟨d, by rw [hFin d hid, e]⟩
    have hend : ∀ q', q' ≠ y → ¬ esit_in y q' → ∃ l, esit_F y s0 π t l = q' := by
      intro q' hq' hn
      obtain ⟨l, hl⟩ := hcov q' hq'
      refine ⟨l, ?_⟩
      unfold esit_F
      rw [ite_eq_right (by rw [hl]; exact hn), hl]
    rcases esit_cases y q hq with e | e | e | e
    · exact hend q hq (by rw [e]; exact fun h => h.elim f12 f13)
    · exact hinner q (Or.inl e)
    · exact hinner q (Or.inr e)
    · exact hend q hq (by rw [e]; exact fun h => h.elim f42 f43)

theorem esit_ng {k : ℕ} (y : ZMod 5) (c : Fin k → ZMod 5) (hc : esit_Hole y c) :
    ¬ Gathered c := by
  obtain ⟨f1, f2, -, f12, -⟩ := esit_facts y
  obtain ⟨l1, e1⟩ := hc.2 _ f1
  obtain ⟨l2, e2⟩ := hc.2 _ f2
  intro hg
  exact f12 (e1.symm.trans ((hg l1 l2).trans e2))

theorem esit_core (alg : RingProgram) (hk : 5 ≤ alg.robots) (hk0 : 0 < alg.robots)
    (s0 : Fin alg.robots → ZMod 5) (y : ZMod 5) (hy : ∀ j, s0 j ≠ y)
    (hcov : ∀ x, x ≠ y → ∃ j, s0 j = x)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd)
    (htower : ∃ i j, i ≠ j ∧ (s0 i = y + 2 ∨ s0 i = y - 2) ∧ s0 i = s0 j) :
    ∃ π : Equiv.Perm (Fin alg.robots), ∀ t, ¬ Gathered (esit_pos alg hk0 π y s0 t) := by
  obtain ⟨-, f2, f3, -, -, hx, fm2, -⟩ := esit_facts y
  have h3 : 3 ≤ alg.robots := by omega
  obtain ⟨i, j, hij, hi, hji⟩ := htower
  have hii : esit_in y (s0 i) := hi.imp id (fun h => h.trans fm2)
  have hij' : esit_in y (s0 j) := by rw [← hji]; exact hii
  obtain ⟨b, hbi, hib, hβ⟩ : ∃ b, s0 b ≠ s0 i ∧ esit_in y (s0 b) ∧
      ta_bit (y + 2) s0 i ≠ ta_bit (y + 2) s0 b := by
    rcases hii with h | h
    · obtain ⟨b, hb⟩ := hcov (y + 2 + 1) f3
      refine ⟨b, by rw [hb, h]; exact hx.symm, Or.inr hb, ?_⟩
      unfold ta_bit
      rw [ite_eq_left h, ite_eq_right (by rw [hb]; exact hx.symm)]
      omega
    · obtain ⟨b, hb⟩ := hcov (y + 2) f2
      refine ⟨b, by rw [hb, h]; exact hx, Or.inl hb, ?_⟩
      unfold ta_bit
      rw [ite_eq_right (by rw [h]; exact hx.symm), ite_eq_left hb]
      omega
  have hib' : i ≠ b := fun e => hbi (by rw [e])
  have hjb : j ≠ b := fun e => hbi (by rw [← e, hji])
  obtain ⟨π, hπa, hπb, hπd⟩ := ta_perm_three h3 i b j hib' hij hjb.symm
  have hβij : ta_bit (y + 2) s0 i = ta_bit (y + 2) s0 j := by unfold ta_bit; rw [hji]
  have hsplit := esit_split h3 hx (ta_bit (y + 2) s0) (ta_bit_le (y + 2) s0) π i b j
    hπa hπb hπd hβij hβ
  have hF := esit_hole y s0 hy hcov π i b j hii hib hij' hsplit
  refine ⟨π, fun t => ?_⟩
  rw [esit_run alg h3 hk0 π y s0 h0 h1 hF (esit_F0 y s0 π) t]
  exact esit_ng y _ (hF t)

theorem fiveFour_esmiInnerTower (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (y : ZMod w.n) (hy : ∀ j, w.start alg.robots j ≠ y)
    (hcov : ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd)
    (htower : ∃ i j, i ≠ j ∧
      (w.start alg.robots i = y + 2 ∨ w.start alg.robots i = y - 2) ∧
      w.start alg.robots i = w.start alg.robots j) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  have hk0 : 0 < alg.robots := by omega
  obtain ⟨π, hπ⟩ := esit_core alg hk hk0 (s alg.robots) y hy hcov h0 h1 htower
  refine ⟨{ pos := esit_pos alg hk0 π y (s alg.robots)
            active := fun t => {ta_act alg.robots hk0 π t}
            orient := fun t j => esit_o y (esit_pos alg hk0 π y (s alg.robots) t j)
            start := rfl
            step_active := ?_
            step_idle := ?_
            sched := ?_ },
    not_gathers_of_forall hπ⟩
  · intro t j hj
    have hj' : j = ta_act alg.robots hk0 π t := hj
    subst hj'
    rw [hm, esit_pos_succ, Function.update_self]
  · intro t j hj
    have hj' : j ≠ ta_act alg.robots hk0 π t := hj
    rw [esit_pos_succ, Function.update_of_ne hj']
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨ta_act alg.robots hk0 π t, rfl⟩, fun r t => ?_⟩, ⟨π, fun t r hr => ?_⟩⟩
    · refine ⟨alg.robots * t + (π.symm r).val,
        le_trans (Nat.le_mul_of_pos_left t hk0) (Nat.le_add_right _ _), ?_⟩
      show r = ta_act alg.robots hk0 π _
      unfold ta_act
      refine (Equiv.symm_apply_eq π).mp (Fin.ext ?_)
      show (π.symm r).val = (alg.robots * t + (π.symm r).val) % alg.robots
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (π.symm r).isLt]
    · show ({ta_act alg.robots hk0 π t} : Set (Fin alg.robots)) = {π r}
      unfold ta_act
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk0⟩ : Fin alg.robots) = r from Fin.ext hr]

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

