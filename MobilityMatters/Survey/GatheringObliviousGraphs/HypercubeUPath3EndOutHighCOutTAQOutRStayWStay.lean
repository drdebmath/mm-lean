module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutFrameInjective
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = fresh g, R = stay, W stays

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1607
(`path3_bad_endOut_high_cOut_tCentre_qOut_rStay`, `HypercubeUPath3EndOutHighCOutTAQOutRStay.lean`), split by the answer `W` of
the rule at the view of the robot at `flipR (flipR y a) b` (frame `1`) after the opening of #1492
(three single robots, RR order `y, x, z`: the centre to `flipR y f`, the leaf `x` to `y`, the
endpoint `z` to `flipR (flipR y a) b`, the robot at `flipR y f` along the fresh `g`) and the robot
at `y` staying (`hR`).  The configuration is `flipR (flipR y f) g`, `y`, `flipR (flipR y a) b`:
`y` is at distance 2 from both others, which are at distance 4.  Branch: the robot at `flipR (flipR y a) b` stays (`hW`); with `hR` every robot of the configuration `{flipR (flipR y f) g, y, flipR (flipR y a) b}` stays (the robot at `flipR (flipR y f) g` sees the same view as the one at `flipR (flipR y a) b` through the frame exchanging `a`,`b` with `f`,`g`), so the three single robots are frozen and never gathered.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, R = stay, W stays | `path3_bad_endOut_high_cOut_tCentre_qOut_rStay_w_stay` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWStay

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Flips of two coordinates commute. -/
theorem wStay_flip_comm {d : ℕ} (p : Fin d → Bool) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm.flip_comm p i j

/-- Flipping `i`, then `j`, then `i` and `j` again gives the word back: used for the node
`y` seen from `flipR (flipR y a) b` (frame `1`) and from `flipR (flipR y f) g` (frame `τ`). -/
theorem wStay_undo_two {d : ℕ} (p : Fin d → Bool) (i j : Fin d) :
    flipR (flipR (flipR (flipR p i) j) i) j = p := by
  rw [wStay_flip_comm (flipR p i) j i, flipR_flipR, flipR_flipR]

/-- The frame `hframe p π` sends the flip of the frame coordinate `i` to the flip of the
node coordinate `π i`: the frame is an automorphism of `Q_d` carrying frame edges along `i`
to node edges along `π i`. -/
theorem wStay_frame_flip {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (z : Fin d → Bool) (i : Fin d) :
    hframe p π (flipR z i) = flipR (hframe p π z) (π i) := by
  funext l
  have heq : π.symm l = i ↔ l = π i := by
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using congrArg (fun j => π j) h
    · intro h
      simpa only [Equiv.symm_apply_apply] using congrArg (fun j => π.symm j) h
  simp only [hframe, flipR, heq]
  cases (p l) <;> cases (z (π.symm l)) <;> cases (decide (l = π i)) <;> rfl

/-- The frame `hframe p π` is injective on the words of `Q_d`. -/
theorem wStay_frame_injective {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe p π) :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutFrameInjective.hframe_injective p π

/-- The answer `some i` read in the frame `π` moves the robot at `p` along the coordinate
`π i`. -/
theorem wStay_dest {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  have hu : unitW i = flipR (fun _ => false) i := by
    funext l
    by_cases hl : l = i <;> simp [unitW, flipR, hl]
  rw [hdest, hu, wStay_frame_flip, hframe_zero]

/-- Without multiplicity detection the view is the occupancy indicator: `1` at the frame
word `z` exactly when some robot stands on its node `hframe p π z`, else `0`. -/
theorem wStay_view_none {d k : ℕ} (c : Fin k → (Fin d → Bool)) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ j, c j = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have : 0 < (Finset.univ.filter (fun r => c r = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega
  · have hempty : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun j _ hj => h ⟨j, hj⟩)
    simp [hempty]

/-- Some robot of the three-robot configuration `![v₀, v₁, v₂]` stands on `x` iff one of
`v₀, v₁, v₂` is `x`. -/
theorem wStay_three_exists {X : Type*} (v₀ v₁ v₂ x : X) :
    (∃ j : Fin 3, (![v₀, v₁, v₂] : Fin 3 → X) j = x) ↔
      v₀ = x ∨ v₁ = x ∨ v₂ = x := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl (by simpa using hj)
    · exact Or.inr (Or.inl (by simpa using hj))
    · exact Or.inr (Or.inr (by simpa using hj))
  · rintro (h | h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩

/-- **The view depends only on the occupied set, read through the frame.** If the frame
`(p, π)` sees the three nodes as the words `v₂, v₁, v₀` and the frame `(q, σ)` sees its three
nodes as `v₀, v₁, v₂`, the two views agree (the order of the robots is forgotten). Used for
the equal views `hvE` (the robot at `flipR y b`, frame `σ`, sees the view of `hE`) and `hvW`
(the robot at `flipR (flipR y f) g`, frame `τ`, sees the view of `hW`). -/
theorem wStay_view_reverse {d : ℕ} (p q : Fin d → Bool)
    (π σ : Equiv.Perm (Fin d)) (v₀ v₁ v₂ : Fin d → Bool) :
    hview .none ![hframe p π v₂, hframe p π v₁, hframe p π v₀] p π =
      hview .none ![hframe q σ v₀, hframe q σ v₁, hframe q σ v₂] q σ := by
  funext z
  simp only [wStay_view_none, wStay_three_exists, (wStay_frame_injective p π).eq_iff,
    (wStay_frame_injective q σ).eq_iff, or_assoc, or_left_comm, or_comm]

/-- The robot activated at round `t` in the round-robin order `0, 1, 2` (`t mod 3`): robot `0`
starts at the centre `y`, robot `1` at the leaf `flipR y a`, robot `2` at the endpoint
`flipR y b`. -/
def wStay_index (t : ℕ) : Fin 3 :=
  ⟨t % 3, Nat.mod_lt _ (by decide)⟩

/-- The adversary's schedule: at round `t` only the robot `wStay_index t` is active. -/
def wStay_active (t : ℕ) : Set (Fin 3) :=
  {wStay_index t}

open MobilityMatters.Schedule in
/-- The schedule `wStay_active` is admitted by the variant `hypercube_rr`: it is sequential
(one robot per round, every robot activated infinitely often) and round robin with the fixed
cyclic order of the identity permutation. -/
theorem wStay_sched :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order wStay_active := by
  show IsSequential wStay_active ∧ RoundRobin wStay_active
  refine ⟨⟨fun t => ⟨wStay_index t, rfl⟩, fun j t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * 3 + j.val, by omega, ?_⟩
    rw [wStay_active, Set.mem_singleton_iff]
    apply Fin.ext
    change j.val = (t * 3 + j.val) % 3
    rw [Nat.add_comm (t * 3), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  · have hi : wStay_index t = (1 : Equiv.Perm (Fin 3)) j := Fin.ext hj
    exact congrArg (fun i : Fin 3 => ({i} : Set (Fin 3))) hi

/-- **Corollary 1 p.8 of [Cicerone2025Gathering], branch R = stay, W stays** (dimension at
least 4): if the rule gives the answers `hC`, `hT`, `hE`, `hQ`, `hR` and `hW` below, some
placement of the occupancy `{flipR y a, y, flipR y b}` (a `P₃` with centre `y`) is never
gathered under round robin.

Hypotheses and their roles:
* `hd`: `1 ≤ d`, the dimension condition of `HInstance`; `hd4 : 4 ≤ d` records the branch of
  the parent #1607 (dimension at least 4) and is not used in this proof.
* `hab`, `hea`, `heb`, `hfa`, `hfb`, `hga`, `hgb`, `hgf`: the coordinates `a, b` of the square
  and the answers `e`, `f`, `g` are as distinct as the parent's branch says; they build the
  frames `σ` (with `σ a = b`, `σ b = f`, `σ e = a`) and `τ` (exchanging `a, b` with `f, g`) and
  separate the nodes of the run.
* `hA`: the answer at the view of a two-robot `P₂`, carried from the parent's statement; not
  used in this proof.
* `hC` (the centre `y` of `{flipR y a, y, flipR y b}` leaves along the fresh `f`), `hT` (in
  `{flipR y a, flipR y b, flipR y f}` the robot at `flipR y a` moves along `a` onto `y`), `hE`
  (the endpoint answer `e`, applied through `σ` to the robot at `flipR y b`, moves it along `a`),
  `hQ` (the robot at `flipR y f` leaves along the fresh `g`), `hR` and `hW` (in the final
  configuration the robot at `y` and the robot at `flipR (flipR y a) b` stay).

Proof: one robot on each node, round-robin order `y, flipR y a, flipR y b` (`wStay_sched`).
Rounds 0-3 follow `hC`, `hT`, `hE`, `hQ`; from round 4 on the configuration
`{flipR (flipR y f) g, y, flipR (flipR y a) b}` is frozen (`hR`, `hW`, and `hW` again for the
robot at `flipR (flipR y f) g` through `τ`, `hvW`). Robots `0` and `1` never share a node, so
the run is never gathered and the rule does not solve this placement. -/
theorem path3_bad_endOut_high_cOut_tCentre_qOut_rStay_w_stay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some g)
    (hR : u.move d (hview .none ![flipR (flipR y f) g, y, flipR (flipR y a) b] y 1) = none)
    (hW : u.move d (hview .none ![flipR (flipR y f) g, y, flipR (flipR y a) b] (flipR (flipR y a) b) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let A := flipR y a
  let B := flipR y b
  let F := flipR y f
  let AB := flipR A b
  let FG := flipR F g
  let o : Fin d → Bool := fun _ => false
  let oa := flipR o a
  let oab := flipR oa b
  let oabfg := flipR (flipR oab f) g

  let s : Equiv.Perm (Fin d) := (Equiv.swap a b).trans (Equiv.swap a f)
  have hsa : s a = b := by
    simp [s, Equiv.trans_apply, Equiv.swap_apply_def, hab.symm, hfb.symm]
  have hsb : s b = f := by
    simp [s, Equiv.trans_apply, Equiv.swap_apply_def, hab.symm]
  have hseb : s e ≠ b := fun h => hea (s.injective (h.trans hsa.symm))
  have hsef : s e ≠ f := fun h => heb (s.injective (h.trans hsb.symm))
  let σ : Equiv.Perm (Fin d) := s.trans (Equiv.swap (s e) a)
  have hσa : σ a = b := by
    simp [σ, Equiv.trans_apply, hsa, Equiv.swap_apply_def, hseb.symm, hab.symm]
  have hσb : σ b = f := by
    simp [σ, Equiv.trans_apply, hsb, Equiv.swap_apply_def, hsef.symm, hfa]
  have hσe : σ e = a := by
    simp [σ, Equiv.trans_apply, Equiv.swap_apply_def]

  have hAo : hframe A 1 o = A := hframe_zero A 1
  have hAoa : hframe A 1 oa = y := by
    change hframe A 1 (flipR o a) = y
    rw [wStay_frame_flip, hAo]
    exact flipR_flipR y a
  have hAoab : hframe A 1 oab = B := by
    change hframe A 1 (flipR oa b) = B
    rw [wStay_frame_flip, hAoa] <;> rfl
  have hBo : hframe B σ o = B := hframe_zero B σ
  have hBoa : hframe B σ oa = y := by
    change hframe B σ (flipR o a) = y
    rw [wStay_frame_flip, hBo, hσa]
    exact flipR_flipR y b
  have hBoab : hframe B σ oab = F := by
    change hframe B σ (flipR oa b) = F
    rw [wStay_frame_flip, hBoa, hσb]
  have hvE : hview .none ![F, y, B] B σ = hview .none ![A, y, B] A 1 := by
    simpa only [hAo, hAoa, hAoab, hBo, hBoa, hBoab] using
      wStay_view_reverse B A σ 1 o oa oab

  let τ : Equiv.Perm (Fin d) := (Equiv.swap a f).trans (Equiv.swap b g)
  have hτ : τ a = f ∧ τ b = g ∧ τ f = a ∧ τ g = b := by
    simp [τ, Equiv.trans_apply, Equiv.swap_apply_def, hab, hab.symm, hfa, hfa.symm,
      hfb, hfb.symm, hga, hga.symm, hgb, hgb.symm, hgf, hgf.symm]
  obtain ⟨hτa, hτb, hτf, hτg⟩ := hτ
  have hABo : hframe AB 1 o = AB := hframe_zero AB 1
  have hABoab : hframe AB 1 oab = y := by
    change hframe AB 1 (flipR (flipR o a) b) = y
    rw [wStay_frame_flip, wStay_frame_flip, hABo]
    exact wStay_undo_two y a b
  have hABoabfg : hframe AB 1 oabfg = FG := by
    change hframe AB 1 (flipR (flipR oab f) g) = FG
    rw [wStay_frame_flip, wStay_frame_flip, hABoab] <;> rfl
  have hFGo : hframe FG τ o = FG := hframe_zero FG τ
  have hFGoab : hframe FG τ oab = y := by
    change hframe FG τ (flipR (flipR o a) b) = y
    rw [wStay_frame_flip, wStay_frame_flip, hFGo, hτa, hτb]
    exact wStay_undo_two y f g
  have hFGoabfg : hframe FG τ oabfg = AB := by
    change hframe FG τ (flipR (flipR oab f) g) = AB
    rw [wStay_frame_flip, wStay_frame_flip, hFGoab, hτf, hτg]
  have hvW : hview .none ![FG, y, AB] FG τ = hview .none ![FG, y, AB] AB 1 := by
    simpa only [hABo, hABoab, hABoabfg, hFGo, hFGoab, hFGoabfg] using
      wStay_view_reverse FG AB τ 1 oabfg oab o

  have hvC : hview .none ![y, A, B] y 1 = hview .none ![A, y, B] y 1 := by
    funext z
    simp only [wStay_view_none, wStay_three_exists, or_assoc, or_left_comm, or_comm]
  have hvT : hview .none ![F, A, B] A 1 = hview .none ![A, B, F] A 1 := by
    funext z
    simp only [wStay_view_none, wStay_three_exists, or_assoc, or_left_comm, or_comm]

  let pos : ℕ → Fin 3 → (Fin d → Bool) := fun t =>
    match t with
    | 0 => ![y, A, B]
    | 1 => ![F, A, B]
    | 2 => ![F, y, B]
    | 3 => ![F, y, AB]
    | _ => ![FG, y, AB]
  let frames : ℕ → Fin 3 → Equiv.Perm (Fin d) := fun t j =>
    match t with
    | 0 => 1
    | 1 => 1
    | 2 => σ
    | 3 => 1
    | _ => if j = 0 then τ else 1
  have hstay (j : Fin 3) :
      let c : Fin 3 → (Fin d → Bool) := ![FG, y, AB]
      let π := if j = 0 then τ else 1
      c j = hdest (c j) π (u.move d (hview .none c (c j) π)) := by
    fin_cases j
    · change FG = hdest FG τ (u.move d (hview .none ![FG, y, AB] FG τ))
      rw [hvW, hW] <;> rfl
    · change y = hdest y 1 (u.move d (hview .none ![FG, y, AB] y 1))
      rw [hR] <;> rfl
    · change AB = hdest AB 1 (u.move d (hview .none ![FG, y, AB] AB 1))
      rw [hW] <;> rfl
  have hstep (t : ℕ) :
      pos (t + 1) (wStay_index t) =
        hdest (pos t (wStay_index t)) (frames t (wStay_index t))
          (u.move d (hview .none (pos t) (pos t (wStay_index t)) (frames t (wStay_index t)))) := by
    rcases t with _ | t
    · change F = hdest y 1 (u.move d (hview .none ![y, A, B] y 1))
      rw [hvC, hC, wStay_dest] <;> rfl
    rcases t with _ | t
    · change y = hdest A 1 (u.move d (hview .none ![F, A, B] A 1))
      rw [hvT, hT, wStay_dest]
      exact (flipR_flipR y a).symm
    rcases t with _ | t
    · change AB = hdest B σ (u.move d (hview .none ![F, y, B] B σ))
      rw [hvE, hE, wStay_dest, hσe]
      exact wStay_flip_comm y a b
    rcases t with _ | t
    · change FG = hdest F 1 (u.move d (hview .none ![F, y, AB] F 1))
      rw [hQ, wStay_dest] <;> rfl
    exact hstay (wStay_index (t + 4))
  have hidle (t : ℕ) (j : Fin 3) (hj : j ∉ wStay_active t) :
      pos (t + 1) j = pos t j := by
    have hn : j ≠ wStay_index t := by
      simpa only [wStay_active, Set.mem_singleton_iff] using hj
    rcases t with _ | t
    · fin_cases j <;> first | rfl | exact (hn rfl).elim
    rcases t with _ | t
    · fin_cases j <;> first | rfl | exact (hn rfl).elim
    rcases t with _ | t
    · fin_cases j <;> first | rfl | exact (hn rfl).elim
    rcases t with _ | t
    · fin_cases j <;> first | rfl | exact (hn rfl).elim
    rfl

  have hne₀ : y ≠ A := by
    intro h
    have hi := congrFun h a
    cases hy : y a <;> simp [A, flipR, hy] at hi
  have hne₁ : F ≠ A := by
    intro h
    have hi := congrFun h a
    cases hy : y a <;> simp [F, A, flipR, hfa.symm, hy] at hi
  have hne₂ : F ≠ y := by
    intro h
    have hi := congrFun h f
    cases hy : y f <;> simp [F, flipR, hy] at hi
  have hne₄ : FG ≠ y := by
    intro h
    have hi := congrFun h f
    cases hy : y f <;> simp [FG, F, flipR, hgf.symm, hy] at hi
  have hdiff (t : ℕ) : pos t 0 ≠ pos t 1 := by
    rcases t with _ | t
    · exact hne₀
    rcases t with _ | t
    · exact hne₁
    rcases t with _ | t
    · exact hne₂
    rcases t with _ | t
    · exact hne₂
    exact hne₄
  have hnever : ¬ Gathers pos := not_gathers_of_forall (fun t ht => by
    exact hdiff t (ht 0 1))

  let w : HInstance := ⟨d, hd, 3, by decide, pos 0⟩
  refine ⟨3, by decide, pos 0, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · change ¬ hSolves Models.axes_hypercube_rr u w
    intro hs
    let run : HExecution Models.axes_hypercube_rr w u :=
      { pos := pos
        active := wStay_active
        frame := frames
        start := rfl
        step_active := by
          intro t j hj
          have heq : j = wStay_index t := by
            simpa only [wStay_active, Set.mem_singleton_iff] using hj
          subst j
          exact hstep t
        step_idle := hidle
        sched := wStay_sched }
    exact hnever (hs.2 run)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWStay
