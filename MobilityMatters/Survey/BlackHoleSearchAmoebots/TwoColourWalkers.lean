module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourFixed
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourExact

@[expose] public section

/-!
# Two colours and the exact goal: rules whose lone particle walks

Hub task #7382 (continues #7377). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), and
rotations fixed for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
`Walks P` (`TwoColourExact.lean`): a particle that sees nobody and no boundary expands.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY |
| not in the source: Theorem 4 for *hasty* walkers, any number of colours | `twoColourWalkers_hasty_fails` | PROVED (CONDITIONAL: `Walks P` and `Hasty P`, two restrictions on the rule) |
| not in the source: which pairs (configuration, hole) occur for survivors of *different* colours | - | NOT FORMALISED. `relay` is one example; `twoColourWalkers_hasty_fails` uses survivors of equal colour |
| both hypotheses can hold together | `TwoColourWalkers.rusher_walks`, `TwoColourWalkers.rusher_hasty` | PROVED |
| what is left of Theorem 4 for walkers: the rules that are not hasty | `twoColourWalkers_left_iff` | PROVED equivalence; the right-hand side is open |
| not in the source: a walker with two colours that solves instances with the hole far from the boundary, in every admissible run | `twoColourWalkers_relay` | PROVED for the six worlds `lane d`; no other hypothesis |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`.

## Hasty walkers fail

`Hasty P`: from some admitted start, some particle that is the first to act, and that sees no boundary,
decides in some frame to expand toward a node that is free. Then the adversary puts the hole on that
node, in a large rhombus that is symmetric about the midpoint of the two others, and gives these two
opposite frames. The first particle dies before the others have acted. They have equal colours, so by
`twoColourExact_walker_mirror` the hole is their midpoint. In a connected start a free node is never the
midpoint of two particles (`no_midpoint`, by parity). Remark, not stated in Lean: the own colour is not in
the view, so a particle that acts alone repeats its first decision. Hence, far from the boundary, in a
walker that solves every admitted instance no particle enters a new node before another one has acted.

## The walker `relay`

The start is a straight line along direction `d`, the hole is the next node after the last particle. The
middle particle takes colour 1. Then each end goes one hop away from it; one end dies, the other one
stops two hops from the middle. The survivors have different colours, and each one names the node two
hops beyond the particle of colour 1, seen from the one of colour 0 (`cf d 1 2 2`). All schedules and all
rotations are covered. `relay` is no algorithm for the problem: it is shown to solve these six worlds only.

Consequences:
* A walker can solve an instance whose hole is more than `4 + 2` hops from the boundary, where `4` bounds
  the paths in its output. So the hypotheses on the rule and the world in `twoColourExact_walker_mirror`
  and `twoColourExact_walker_determined` can hold. The mirror lemma also needs survivors of equal colour;
  in the runs of `relay` the survivors have different colours, so its other hypotheses are not met here.
* Survivors of different colours form an arrow, and one rule can use this arrow in all six directions.
  The proof of Theorem 4 (p. 6) infers from the colours of the survivors that "the exploration should
  always proceed in the same way, toward a fixed direction". For one rule and different starts this does
  not follow from the colours alone. This is a remark on that step; it does not refute the theorem.

## What was tried for the open part (a guide, not a proof)

Computer search, about 13 CPU-minutes, ownscratch/lane2/t7382; no certificate was checked.
* `s.cpp`, `d.cpp`: rule tables in the plane, all frames, with the condition that the survivors determine
  the hole. No table and no contradiction within the time limits.
* `e.cpp`: the same when only a particle that sees colour 0 alone may use its compass. A table passes all
  tests up to the first death, so the first death alone gives no contradiction for the tests made.
* `g.cpp`, `h.cpp`: gaits of period one hop with three or four moves, one particle enabled at a time, the
  same in all six directions, where the two others always point at the node that is entered. Up to
  mirror image and exchange of the colours one gait was found with three moves (rear 0, front 1, third 1),
  and no two of the gaits found are compatible. So a sweep of this kind cannot store the side of its next
  turn in the gait. A rule that uses the compass of the one particle of colour 1 is not excluded.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourWalkers

open TwoColourExact

/-! ## Runs made of atomic turns -/

/-- The run in which particle `p n` looks and moves in the `n`-th turn. -/
def turns (p : ℕ → Fin 3) (o : Fin 3 → LocalOrientation) : Silbot.Run (Fin 3) :=
  ⟨fun t => if t % 2 = 0 then .look (p (t / 2)) else .move (p (t / 2)), o⟩

theorem turns_pending (P : Algo) (w : World) (p : ℕ → Fin 3) (o : Fin 3 → LocalOrientation) (t : ℕ)
    (i : Fin 3) (ha : (states P w (turns p o) t).cfg.alive i = true) :
    (states P w (turns p o) t).pending i = none ↔ ¬ (t % 2 = 1 ∧ p (t / 2) = i) := by
  induction t with
  | zero => simp [states, initial]
  | succ t ih =>
    have hb := alive_back (P := P) (w := w) (r := turns p o) (t := t) 1 ha
    rw [states_succ, phase_step hb, ih hb]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have he : (turns p o).ev t = .look (p (t / 2)) := by simp [turns, ht]
      have h1 : (t + 1) % 2 = 1 := by omega
      have h2 : (t + 1) / 2 = t / 2 := by omega
      simp [he, ht, h1, h2]
    · have he : (turns p o).ev t = .move (p (t / 2)) := by simp [turns, ht]
      have h1 : (t + 1) % 2 = 0 := by omega
      simp only [he, ht, h1, Silbot.Event.move.injEq]
      simp [em]

theorem turns_admissible (P : Algo) (w : World) {p : ℕ → Fin 3} {o : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (hp : ∀ i n, ∃ m ≥ n, p m = i) : Admissible P w (turns p o) := by
  refine ⟨ho, fun t i ha => ⟨fun he => ?_, fun he => ?_⟩, fun i t => ?_⟩
  · rw [turns_pending P w p o t i ha]
    rintro ⟨h, -⟩
    simp [turns, h] at he
  · rw [Ne, turns_pending P w p o t i ha, not_not]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · simp [turns, ht] at he
    · exact ⟨ht, by simpa [turns, ht] using he⟩
  · obtain ⟨m, hm, h⟩ := hp i t
    refine ⟨⟨2 * m, by omega, ?_⟩, 2 * m + 1, by omega, ?_⟩
    · simp [turns, h]
    · have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp [turns, h1, h2, h]

/-! ## A particle that enters a free node from the start -/

theorem dirVec_box (d : ZMod 6) : Fresh.Box 1 (dirVec d) := Fresh.dirVec_le d

/-- No boundary is within two hops of `u`. -/
def Clear (A : Area) (u : Node) : Prop := ∀ v, Fresh.Box 2 v → A.Has (u + v)

theorem Clear.one {A : Area} {u : Node} (h : Clear A u) (d : ZMod 6) : A.Has (u + dirVec d) :=
  h _ ((dirVec_box d).mono (by norm_num))

theorem Clear.two {A : Area} {u : Node} (h : Clear A u) (d e : ZMod 6) :
    A.Has (u + dirVec d + dirVec e) := by
  rw [add_assoc]
  exact h _ (((dirVec_box d).add e).mono (by norm_num))

/-- Without a boundary in range the decision does not depend on the area. -/
theorem decision_clear (P : Algo) {A A' : Area} {s : Config (P.extra + 1)} {i : Fin 3}
    (h : Clear A (s.shape i).head) (h' : Clear A' (s.shape i).head) (o : LocalOrientation) :
    decision P A s i o = decision P A' s i o := by
  have hl : look A s i o = look A' s i o := by
    unfold look cell
    simp only [h.one, h.two, h'.one, h'.two]
  unfold decision
  rw [hl]
  congr 2
  cases (P.rule (look A' s i o)).2 with
  | stay => rfl
  | expand d => simp only [resolve, h.one, h'.one, ↓reduceIte]

theorem toward_next {P : Algo} {A : Area} {s : Config (P.extra + 1)} {i : Fin 3} {o : LocalOrientation}
    {x : Node} (h : (decision P A s i o).2 = .toward x) : ∃ d, x = (s.shape i).head + dirVec d := by
  unfold decision at h
  split_ifs at h
  cases ha : (P.rule (look A s i o)).2 with
  | stay => rw [ha] at h; exact nomatch h
  | expand d =>
    rw [ha] at h
    simp only [resolve] at h
    split_ifs at h
    exact ⟨_, (Silbot.Decision.toward.inj h).symm⟩

/-- **Hasty rules**: from some admitted start, some particle that is the first to act and sees no
boundary decides, in some frame, to expand toward a free node. -/
def Hasty (P : Algo) : Prop := ∃ (w : World) (i : Fin 3) (ρ : ZMod 6) (x : Node), w.Admitted ∧
  Clear w.area (w.start i) ∧ (decision P w.area (initial P w).cfg i ⟨ρ, false⟩).2 = .toward x ∧
  ∀ j, x ≠ w.start j

/-- In a connected start the free nodes are not the midpoint of two particles. -/
theorem no_midpoint {s : Fin 3 → Node} (hs : Function.Injective s) (hc : ConnectedShape (Set.range s))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Node} (hx : x ≠ s i) :
    x + x ≠ s j + s k := by
  have three : ∀ m, m = i ∨ m = j ∨ m = k := by
    clear * - hij hik hjk
    revert i j k
    decide
  have : Nontrivial (Set.range s) :=
    ⟨⟨s j, j, rfl⟩, ⟨s k, k, rfl⟩, fun h => hjk (hs (Subtype.ext_iff.1 h))⟩
  have nb : ∀ m, ∃ n d, s n = s m + dirVec d := by
    intro m
    obtain ⟨⟨_, n, rfl⟩, d, h⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨s m, m, rfl⟩
    exact ⟨n, d, h⟩
  have odd : ∀ d, (dirVec d).1 % 2 ≠ 0 ∨ (dirVec d).2 % 2 ≠ 0 := by decide
  have two : ∀ d e, ((dirVec d).1 + (dirVec e).1) % 2 = 0 → ((dirVec d).2 + (dirVec e).2) % 2 = 0 →
      dirVec d = dirVec e ∨ dirVec d + dirVec e = 0 := by decide
  have self : ∀ m d, s m ≠ s m + dirVec d := fun m d h => Fresh.dirVec_ne d (by simpa using h.symm)
  intro h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2
  obtain ⟨n, d, hn⟩ := nb j
  obtain ⟨m, e, hm⟩ := nb k
  have n1 := congrArg Prod.fst hn
  have n2 := congrArg Prod.snd hn
  have m1 := congrArg Prod.fst hm
  have m2 := congrArg Prod.snd hm
  simp only [Prod.fst_add, Prod.snd_add] at n1 n2 m1 m2
  have od := odd d
  have oe := odd e
  rcases three n with rfl | rfl | rfl
  · rcases three m with rfl | rfl | rfl
    · rcases two d e (by omega) (by omega) with h0 | h0
      · exact hjk (hs (add_right_cancel (hn.symm.trans (hm.trans (by rw [h0])))))
      · have z1 := congrArg Prod.fst h0
        have z2 := congrArg Prod.snd h0
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at z1 z2
        exact hx (Prod.ext (by omega) (by omega))
    · omega
    · exact self _ _ hm
  · exact self _ _ hn
  · omega

/-- The rhombus `sy N σ` is proper and contains a large box, wherever `σ` is. -/
theorem sy_proper {N M : ℤ} {σ : Node} (hσ : Fresh.Box M σ) (hN : 3 * M + 20 ≤ N) :
    (OneColourFixedOpp.sy N σ).Proper := by
  simp only [Fresh.Box] at hσ
  open OneColourFixedOpp in
  refine ⟨⟨by simp only [sy]; omega, by simp only [sy]; omega, by simp only [sy]; omega⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Or.inr (Finset.two_lt_card_iff.2 ⟨(-N, 0), (-N, 1), (-N, 2),
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      by simp, by simp, by simp⟩)
  · exact Or.inr (Finset.two_lt_card_iff.2 ⟨(N + σ.1, 0), (N + σ.1, 1), (N + σ.1, 2),
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      by simp, by simp, by simp⟩)
  · exact Or.inr (Finset.two_lt_card_iff.2 ⟨(0, -N), (1, -N), (2, -N),
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      by simp, by simp, by simp⟩)
  · exact Or.inr (Finset.two_lt_card_iff.2 ⟨(0, N + σ.2), (1, N + σ.2), (2, N + σ.2),
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      by simp, by simp, by simp⟩)
  · refine Or.inl (Finset.card_eq_one.2 ⟨(-N, -N), ?_⟩)
    ext ⟨x, y⟩
    rw [Finset.mem_filter, Area.mem_nodes, Finset.mem_singleton]
    simp only [Area.Has, sy, Prod.mk.injEq]
    omega
  · refine Or.inl (Finset.card_eq_one.2 ⟨(N + σ.1, N + σ.2), ?_⟩)
    ext ⟨x, y⟩
    rw [Finset.mem_filter, Area.mem_nodes, Finset.mem_singleton]
    simp only [Area.Has, sy, Prod.mk.injEq]
    omega

theorem in_box (v : Node) : ∃ m : ℕ, Fresh.Box m v :=
  ⟨v.1.natAbs + v.2.natAbs, by simp only [Fresh.Box]; omega⟩

/-- Two turns of particle `i` from the start take it to the hole; the others have not acted. -/
theorem first_death {P : Algo} {w : World} {p : ℕ → Fin 3} {o : Fin 3 → LocalOrientation} {i : Fin 3}
    (h0 : p 0 = i) (h1 : p 1 = i) (hd : (decision P w.area (initial P w).cfg i (o i)).2 = .toward w.hole)
    (hf : ∀ j, w.hole ≠ w.start j) :
    (states P w (turns p o) 4).cfg.alive i = false ∧ ∀ j, j ≠ i →
      (states P w (turns p o) 4).cfg.alive j = true ∧
      (states P w (turns p o) 4).cfg.shape j = ⟨w.start j, none⟩ ∧
      (states P w (turns p o) 4).cfg.colour j = 0 ∧ (states P w (turns p o) 4).pending j = none := by
  obtain ⟨d, hx⟩ := toward_next hd
  have e0 : (turns p o).ev 0 = .look i := by simp [turns, h0]
  have e1 : (turns p o).ev 1 = .move i := by simp [turns, h0]
  have e2 : (turns p o).ev 2 = .look i := by simp [turns, h1]
  have e3 : (turns p o).ev 3 = .move i := by simp [turns, h1]
  obtain ⟨c, a, hca⟩ : ∃ c a, decision P w.area (initial P w).cfg i (o i) = (c, a) := ⟨_, _, rfl⟩
  rw [hca] at hd
  simp only at hd
  subst hd
  have s1 : states P w (turns p o) 1 =
      ⟨(initial P w).cfg, Function.update (fun _ => none) i (some (c, .toward w.hole))⟩ := by
    rw [states_succ, e0]
    simp only [stepS]
    rw [ite_eq_left ⟨rfl, rfl⟩]
    change State.mk _ (Function.update _ i (some (decision P w.area (initial P w).cfg i (o i)))) = _
    rw [hca]; rfl
  have m1 : mvS (initial P w).cfg i (.toward w.hole) = ⟨w.start i, some w.hole⟩ := by
    have hu : ¬ Used (initial P w).cfg (w.start i) w.hole := by
      rintro ⟨j, -, h | h⟩ <;> exact nomatch h.2
    change (if (∃ d, w.hole = w.start i + dirVec d) ∧ ¬ Used (initial P w).cfg (w.start i) w.hole
      then _ else _) = _
    rw [ite_eq_left ⟨⟨d, hx⟩, hu⟩]; rfl
  have s2 : states P w (turns p o) 2 = ⟨actS (initial P w).cfg w.hole i (c, .toward w.hole),
      fun _ => none⟩ := by
    rw [states_succ, s1, e1]
    simp only [stepS, Function.update_self]
    rw [ite_eq_left (show (initial P w).cfg.alive i = true from rfl)]
    simp only [State.mk.injEq, true_and]
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  generalize hS : actS (initial P w).cfg w.hole i (c, .toward w.hole) = S at s2
  have a1 : ∀ j, S.alive j = true := by
    intro j
    rw [← hS]
    by_cases hj : j = i
    · subst hj; simp only [actS, m1, Function.update_self]; simpa using (hf j).symm
    · simp only [actS, Function.update_of_ne hj]; rfl
  have a2 : S.shape i = ⟨w.start i, some w.hole⟩ := by rw [← hS]; simp only [actS, m1, Function.update_self]
  have a3 : ∀ j, j ≠ i → S.shape j = ⟨w.start j, none⟩ ∧ S.colour j = 0 := by
    intro j hj
    rw [← hS]; simp only [actS, Function.update_of_ne hj]; exact ⟨rfl, rfl⟩
  have s3 : states P w (turns p o) 3 = ⟨S, Function.update (fun _ => none) i (some (none, .stay))⟩ := by
    rw [states_succ, s2, e2]
    simp only [stepS]
    rw [ite_eq_left ⟨a1 i, trivial⟩]
    have : decision P w.area S i (o i) = (none, .stay) := by
      unfold decision; rw [a2]; simp
    change State.mk _ (Function.update _ i (some (decision P w.area S i (o i)))) = _
    rw [this]
  have m2 : mvS S i .stay = ⟨w.hole, none⟩ := by
    have hn : ¬ Full S w.hole := by
      rintro ⟨j, -, h⟩
      by_cases hj : j = i
      · subst hj; rw [a2] at h; exact hf j h.symm
      · rw [(a3 j hj).1] at h; exact hf j h.symm
    unfold mvS
    rw [a2]
    simp only [hn, ↓reduceIte]
  have s4 : states P w (turns p o) 4 = ⟨actS S w.hole i (none, .stay), fun _ => none⟩ := by
    rw [states_succ, s3, e3]
    simp only [stepS, Function.update_self]
    rw [ite_eq_left (a1 i)]
    simp only [State.mk.injEq, true_and]
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [s4]
  refine ⟨by simp only [actS, m2, Function.update_self]; simp, fun j hj => ?_⟩
  simp only [actS, Function.update_of_ne hj]
  exact ⟨a1 j, (a3 j hj).1, (a3 j hj).2, trivial⟩

end TwoColourWalkers

/-- **Hasty walkers fail**, with any number of colours. -/
theorem twoColourWalkers_hasty_fails (P : Algo) (hW : TwoColourExact.Walks P)
    (hH : TwoColourWalkers.Hasty P) : ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  open TwoColourWalkers TwoColourExact in
  by_contra hcon
  push Not at hcon
  obtain ⟨w, i, ρ, x, hw, hcl, hd, hf⟩ := hH
  obtain ⟨R, key⟩ := twoColourExact_walker_mirror P hW
  obtain ⟨j, k, hjk, hij, hik⟩ : ∃ j k, j ≠ k ∧ i ≠ j ∧ i ≠ k := by
    clear * -
    revert i; decide
  obtain ⟨m0, b0⟩ := in_box (w.start i)
  obtain ⟨m1, b1⟩ := in_box (w.start j)
  obtain ⟨m2, b2⟩ := in_box (w.start k)
  have three : ∀ m, m = i ∨ m = j ∨ m = k := by
    clear * - hij hik hjk
    revert i j k
    decide
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m, Fresh.Box M (w.start m) := by
    refine ⟨m0 + m1 + m2, fun m => ?_⟩
    rcases three m with rfl | rfl | rfl
    · exact b0.mono (by push_cast; omega)
    · exact b1.mono (by push_cast; omega)
    · exact b2.mono (by push_cast; omega)
  obtain ⟨d, hx⟩ := toward_next hd
  change x = w.start i + dirVec d at hx
  have hxb : Fresh.Box (M + 1) x := by rw [hx]; exact (hM i).add d
  let σ := w.start j + w.start k
  let N : ℤ := 6 * M + R + 40
  have hσ : Fresh.Box (2 * M) σ := by
    have h1 := hM j
    have h2 := hM k
    simp only [Fresh.Box, σ, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    omega
  have room : ∀ y, Fresh.Box (M + R + 3) y → (OneColourFixedOpp.sy N σ).Has y := by
    intro y hy
    simp only [Fresh.Box] at hy hσ
    simp only [Area.Has, OneColourFixedOpp.sy, N]
    omega
  let w' : World := ⟨OneColourFixedOpp.sy N σ, x, w.start⟩
  have hw' : w'.Admitted :=
    ⟨sy_proper (M := 2 * M) hσ (by simp only [N]; omega), room x (hxb.mono (by omega)),
      fun m => room _ ((hM m).mono (by omega)), fun m => (hf m).symm, hw.distinct, hw.connected,
      hw.not_delta⟩
  have hcl' : Clear w'.area (w.start i) := by
    intro v hv
    apply room
    have h1 := hM i
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at h1 hv ⊢
    omega
  let o : Fin 3 → LocalOrientation := fun m =>
    if m = i then ⟨ρ, false⟩ else if m = k then ⟨3, false⟩ else ⟨0, false⟩
  have oi : o i = ⟨ρ, false⟩ := ite_eq_left rfl
  have oj : o j = ⟨0, false⟩ := by simp only [o, hij.symm, hjk, ↓reduceIte]
  have ok : o k = ⟨3, false⟩ := by simp only [o, hik.symm, ↓reduceIte]
  let p : ℕ → Fin 3 := fun n => if n < 2 then i else ⟨n % 3, Nat.mod_lt _ (by decide)⟩
  have hp : ∀ m n, ∃ l ≥ n, p l = m := by
    intro m n
    refine ⟨3 * (n + 1) + m.val, by omega, ?_⟩
    have := m.isLt
    simp only [p]
    rw [ite_eq_right (by omega)]
    exact Fin.ext (by simp only; omega)
  have hr : Admissible P w' (turns p o) := by
    refine turns_admissible P w' (fun m => ?_) hp
    rcases three m with rfl | rfl | rfl
    · rw [oi]
    · rw [oj]
    · rw [ok]
  have hdec : (decision P w'.area (initial P w').cfg i (o i)).2 = .toward w'.hole := by
    rw [oi, ← hd]
    exact congrArg Prod.snd (decision_clear P (s := (initial P w).cfg) hcl' hcl _)
  obtain ⟨hdead, hrest⟩ := first_death (w := w') (p := p) (o := o) rfl rfl hdec hf
  obtain ⟨j1, j2, j3, j4⟩ := hrest j hij.symm
  obtain ⟨k1, k2, k3, k4⟩ := hrest k hik.symm
  refine no_midpoint hw.distinct hw.connected hij hik hjk (hf i)
    (key w' hw' (hcon w' hw') (fun y hy => room y ?_) j k i hjk hij.symm hik.symm (w.start j) (w.start k)
      (fun y => OneColourFixedOpp.sy_rot N σ y) (turns p o) hr ?_ 4 hdead j1 k1 j2 k2 (j3.trans k3.symm) j4 k4)
  · change Fresh.Box R (y - x) at hy
    simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hy hxb ⊢
    omega
  · change (o k).rot = (o j).rot + 3
    rw [ok, oj]; decide

namespace TwoColourWalkers

open TwoColourExact

/-- The rule "expand in direction 0, whatever you see" is a hasty walker: the hypotheses can hold. -/
def rusher : Algo := ⟨1, fun _ => (none, .expand 0), fun _ => ∅⟩

theorem rusher_walks : Walks rusher := ⟨0, rfl⟩

theorem rusher_hasty : Hasty rusher := by
  have hf : Fresh.Free ((0, 5) : Node) := by decide
  refine ⟨Fresh.line (0, 5), 2, 0, (2, 0), line_admitted hf, fun v hv => ?_, ?_, ?_⟩
  · apply Fresh.Box.has
    have : (Fresh.line (0, 5)).start 2 = (1, 0) := rfl
    rw [this]
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at hv ⊢
    omega
  · decide +kernel
  · decide

/-! ## A walker with two colours that solves an instance -/

/-- The movement rule. The first line acts next to a contracted particle of colour 1: go away from it.
The second line acts between two contracted particles of colour 0: take colour 1. A particle that sees
nobody walks. -/
def relayRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  match dirs.find? fun a => decide (v.near a = .contracted 1) with
  | some a => (none, .expand (a + 3))
  | none =>
    if ∃ a, v.near a = .contracted 0 ∧ v.near (a + 3) = .contracted 0 then (some 1, .stay)
    else if (∀ d, v.near d = .empty) ∧ ∀ d e, v.far d e = .empty ∨ v.far d e = .self then
      (none, .expand 0)
    else (none, .stay)

/-- The output rule: the arrow from the particle of colour 0 to the one of colour 1, two hops long, is
prolonged by two hops. -/
def relayOut (v : View 2) : Finset (List (ZMod 6)) :=
  match dirs.find? fun a => decide (v.far a a = .contracted 1) with
  | some a => {[a, a, a, a]}
  | none =>
    match dirs.find? fun a => decide (v.far a a = .contracted 0) with
    | some a => {[a + 3, a + 3]}
    | none => ∅

/-- **The walker `relay`**, with two colours. -/
abbrev relay : Algo := ⟨1, relayRule, relayOut⟩

theorem relay_colours : relay.colours = 2 := rfl

theorem relay_walks : Walks relay := by
  have h1 : (dirs.find? fun a => decide ((seesNobody 2).near a = .contracted 1)) = none := by decide
  have h2 : ¬ ∃ a, (seesNobody 2).near a = .contracted 0 ∧ (seesNobody 2).near (a + 3) = .contracted 0 := by
    decide
  have h3 : (∀ d, (seesNobody 2).near d = .empty) ∧
      ∀ d e, (seesNobody 2).far d e = .empty ∨ (seesNobody 2).far d e = .self := by decide
  have h : relayRule (seesNobody 2) = (none, .expand 0) := by
    unfold relayRule
    rw [h1]
    simp only
    rw [ite_eq_right h2, ite_eq_left h3]
  exact ⟨0, congrArg Prod.snd h⟩

theorem relay_short (v : View 2) : ∀ l ∈ relay.out v, l.length ≤ 4 := by
  intro l hl
  change l ∈ relayOut v at hl
  unfold relayOut at hl
  split at hl
  · rw [Finset.mem_singleton.1 hl]; rfl
  · split at hl
    · rw [Finset.mem_singleton.1 hl]; simp
    · exact absurd hl (Finset.notMem_empty _)

/-- A straight start along direction `d` in the centre of the rhombus with 25 nodes on each side; the
hole is the next node after the last particle. -/
def lane (d : ZMod 6) : World :=
  ⟨Fresh.field, dirVec d + dirVec d, ![-dirVec d, 0, dirVec d]⟩

theorem star_connected {s : Fin 3 → Node} (h0 : lattice.Adj (s 1) (s 0)) (h2 : lattice.Adj (s 1) (s 2)) :
    ConnectedShape (Set.range s) := by
  have a0 : (induced (Set.range s)).Adj ⟨s 1, 1, rfl⟩ ⟨s 0, 0, rfl⟩ := h0
  have a2 : (induced (Set.range s)).Adj ⟨s 1, 1, rfl⟩ ⟨s 2, 2, rfl⟩ := h2
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨s 1, 1, rfl⟩, ?_⟩
  rintro ⟨_, ⟨i, rfl⟩⟩
  fin_cases i
  · exact a0.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact a2.reachable

theorem lane_admitted (d : ZMod 6) : (lane d).Admitted := by
  refine ⟨field_proper, ?_, ?_, ?_, ?_, star_connected ⟨d + 3, ?_⟩ ⟨d, ?_⟩, fun h => ?_⟩
  · revert d; decide
  · revert d; decide
  · revert d; decide
  · revert d; decide
  · revert d; decide
  · revert d; decide
  · obtain ⟨e, he⟩ := h 0 2 (by decide)
    clear h
    revert d e; decide

/-- The hole is far from the boundary: more than `4 + 2` hops, where `4` bounds the paths of `relay`. -/
theorem lane_deep (d : ZMod 6) : ∀ x, Fresh.Box 10 (x - (lane d).hole) → (lane d).area.Has x := by
  intro x hx
  have h := Fresh.dirVec_le d
  apply Fresh.Box.has
  change Fresh.Box 10 (x - (dirVec d + dirVec d)) at hx
  simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hx ⊢
  omega

/-- The configurations: `c` is the colour of the middle particle; each end is at its start (0),
expanded away from the middle (1), or two hops from the middle (2), where the last particle is dead. -/
def cf (d : ZMod 6) (c : Fin 2) (a b : Fin 3) : Config 2 :=
  ⟨![![⟨-dirVec d, none⟩, ⟨-dirVec d, some (-dirVec d - dirVec d)⟩, ⟨-dirVec d - dirVec d, none⟩] a, ⟨0, none⟩,
    ![⟨dirVec d, none⟩, ⟨dirVec d, some (dirVec d + dirVec d)⟩, ⟨dirVec d + dirVec d, none⟩] b],
    ![0, c, 0], ![true, true, decide (b ≠ 2)]⟩

/-- The ends wait for the middle. -/
def Ok (c : Fin 2) (a b : Fin 3) : Prop := c = 0 → a = 0 ∧ b = 0

instance (c : Fin 2) (a b : Fin 3) : Decidable (Ok c a b) := by unfold Ok; infer_instance

/-- An end that executes "stay": an expanded one contracts. -/
def nS (a : Fin 3) : Fin 3 := if a = 1 then 2 else a
/-- An end that executes "expand away". -/
def nT (a : Fin 3) : Fin 3 := if a = 0 then 1 else 2

theorem dec_mid : ∀ (d : ZMod 6) (c : Fin 2) (a b : Fin 3) (ρ : ZMod 6), Ok c a b →
    decision relay Fresh.field (cf d c a b) 1 ⟨ρ, false⟩ =
      if a = 0 ∧ b = 0 then (some 1, .stay) else (none, .stay) := by decide +kernel

theorem dec_left : ∀ (d : ZMod 6) (c : Fin 2) (a b : Fin 3) (ρ : ZMod 6), Ok c a b →
    decision relay Fresh.field (cf d c a b) 0 ⟨ρ, false⟩ =
      if c = 1 ∧ a = 0 then (none, .toward (-dirVec d - dirVec d)) else (none, .stay) := by decide +kernel

theorem dec_right : ∀ (d : ZMod 6) (c : Fin 2) (a b : Fin 3) (ρ : ZMod 6), Ok c a b → b ≠ 2 →
    decision relay Fresh.field (cf d c a b) 2 ⟨ρ, false⟩ =
      if c = 1 ∧ b = 0 then (none, .toward (dirVec d + dirVec d)) else (none, .stay) := by decide +kernel

theorem act_mid : ∀ (d : ZMod 6) (c : Fin 2) (a b : Fin 3), Ok c a b →
    SameC (actS (cf d c a b) (dirVec d + dirVec d) 1 (some 1, .stay)) (cf d 1 a b) ∧
    SameC (actS (cf d c a b) (dirVec d + dirVec d) 1 (none, .stay)) (cf d c a b) := by decide +kernel

theorem act_left : ∀ (d : ZMod 6) (c : Fin 2) (a b : Fin 3), Ok c a b →
    SameC (actS (cf d c a b) (dirVec d + dirVec d) 0 (none, .stay)) (cf d c (nS a) b) ∧
    SameC (actS (cf d c a b) (dirVec d + dirVec d) 0 (none, .toward (-dirVec d - dirVec d)))
      (cf d c (nT a) b) := by decide +kernel

theorem act_right : ∀ (d : ZMod 6) (c : Fin 2) (a b : Fin 3), Ok c a b → b ≠ 2 →
    SameC (actS (cf d c a b) (dirVec d + dirVec d) 2 (none, .stay)) (cf d c a (nS b)) ∧
    SameC (actS (cf d c a b) (dirVec d + dirVec d) 2 (none, .toward (dirVec d + dirVec d)))
      (cf d c a (nT b)) := by decide +kernel

/-- What is known about a state: the configuration and the decisions that can be pending. -/
structure Inv (d : ZMod 6) (s : State 2) (c : Fin 2) (a b : Fin 3) : Prop where
  cfg : s.cfg = cf d c a b
  ok : Ok c a b
  mid : ∀ x, s.pending 1 = some x → x = (some 1, .stay) ∨ x = (none, .stay)
  left : ∀ x, s.pending 0 = some x → x = (none, .stay) ∨ (c = 1 ∧ x = (none, .toward (-dirVec d - dirVec d)))
  right : ∀ x, s.pending 2 = some x → x = (none, .stay) ∨ (c = 1 ∧ x = (none, .toward (dirVec d + dirVec d)))

theorem alive_cf (d : ZMod 6) (c : Fin 2) (a b : Fin 3) :
    (cf d c a b).alive 0 = true ∧ (cf d c a b).alive 1 = true ∧ ((cf d c a b).alive 2 = true ↔ b ≠ 2) :=
  ⟨rfl, rfl, by change decide (b ≠ 2) = true ↔ _; simp⟩

/-- Every event keeps the invariant, and no phase goes back. An executed decision has its effect. -/
theorem inv_step {d : ZMod 6} {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {s : State 2}
    {c : Fin 2} {a b : Fin 3} (h : Inv d s c a b) (e : Silbot.Event (Fin 3)) :
    ∃ c' a' b', Inv d (stepS relay (lane d) o s e) c' a' b' ∧ c ≤ c' ∧ a ≤ a' ∧ b ≤ b' ∧
      (e = .move 1 → s.pending 1 = some (some 1, .stay) → c' = 1) ∧
      (e = .move 0 → ∀ x, s.pending 0 = some x → (x.2 = .stay → a' = nS a) ∧ (x.2 ≠ .stay → a' = nT a)) ∧
      (e = .move 2 → b ≠ 2 → ∀ x, s.pending 2 = some x →
        (x.2 = .stay → b' = nS b) ∧ (x.2 ≠ .stay → b' = nT b)) := by
  obtain ⟨C, pend⟩ := s
  obtain ⟨hc, hok, hm, hl, hr⟩ := h
  simp only at hc hm hl hr
  subst hc
  have or : ∀ i, o i = ⟨(o i).rot, false⟩ := fun i => oriented (ho i)
  have sS : ∀ a : Fin 3, a ≤ nS a := by decide
  have sT : ∀ a : Fin 3, a ≤ nT a := by decide
  have k1 : ∀ c : Fin 2, c ≤ 1 := by decide
  cases e with
  | idle => exact ⟨c, a, b, ⟨rfl, hok, hm, hl, hr⟩, le_rfl, le_rfl, le_rfl, nofun, nofun, nofun⟩
  | look i =>
    refine ⟨c, a, b, ?_, le_rfl, le_rfl, le_rfl, nofun, nofun, nofun⟩
    simp only [stepS]
    split_ifs with hi
    swap
    · exact ⟨rfl, hok, hm, hl, hr⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by clear * -; revert i; decide
    · have hd : decision relay (lane d).area (cf d c a b) 0 (o 0) =
          if c = 1 ∧ a = 0 then (none, .toward (-dirVec d - dirVec d)) else (none, .stay) := by
        rw [or 0]; exact dec_left d c a b _ hok
      refine ⟨rfl, hok, fun x hx => hm x (by simpa using hx), fun x hx => ?_,
        fun x hx => hr x (by simpa using hx)⟩
      simp only [Function.update_self, Option.some.injEq] at hx
      rw [← hx, hd]
      split_ifs with h1
      · exact Or.inr ⟨h1.1, rfl⟩
      · exact Or.inl rfl
    · have hd : decision relay (lane d).area (cf d c a b) 1 (o 1) =
          if a = 0 ∧ b = 0 then (some 1, .stay) else (none, .stay) := by
        rw [or 1]; exact dec_mid d c a b _ hok
      refine ⟨rfl, hok, fun x hx => ?_, fun x hx => hl x (by simpa using hx),
        fun x hx => hr x (by simpa using hx)⟩
      simp only [Function.update_self, Option.some.injEq] at hx
      rw [← hx, hd]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have hd : decision relay (lane d).area (cf d c a b) 2 (o 2) =
          if c = 1 ∧ b = 0 then (none, .toward (dirVec d + dirVec d)) else (none, .stay) := by
        rw [or 2]; exact dec_right d c a b _ hok ((alive_cf d c a b).2.2.1 hi.1)
      refine ⟨rfl, hok, fun x hx => hm x (by simpa using hx), fun x hx => hl x (by simpa using hx),
        fun x hx => ?_⟩
      simp only [Function.update_self, Option.some.injEq] at hx
      rw [← hx, hd]
      split_ifs with h1
      · exact Or.inr ⟨h1.1, rfl⟩
      · exact Or.inl rfl
  | move i =>
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by clear * -; revert i; decide
    · simp only [stepS, (alive_cf d c a b).1, ↓reduceIte]
      cases hp : pend 0 with
      | none => exact ⟨c, a, b, ⟨rfl, hok, hm, hl, hr⟩, le_rfl, le_rfl, le_rfl, nofun, nofun, nofun⟩
      | some x =>
        have hA := act_left d c a b hok
        rcases hl x hp with rfl | ⟨h1, rfl⟩
        · refine ⟨c, nS a, b, ⟨hA.1.eq, fun h => ?_, fun x hx => hm x (by simpa using hx),
            fun x hx => by simp at hx, fun x hx => hr x (by simpa using hx)⟩, le_rfl, sS a, le_rfl, nofun,
            fun _ x hx => ?_, nofun⟩
          · obtain ⟨rfl, rfl⟩ := hok h; exact ⟨rfl, rfl⟩
          · obtain rfl := Option.some.inj hx; exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
        · refine ⟨c, nT a, b, ⟨hA.2.eq, fun h => ?_, fun x hx => hm x (by simpa using hx),
            fun x hx => by simp at hx, fun x hx => hr x (by simpa using hx)⟩, le_rfl, sT a, le_rfl, nofun,
            fun _ x hx => ?_, nofun⟩
          · rw [h1] at h; exact absurd h (by decide)
          · obtain rfl := Option.some.inj hx; exact ⟨nofun, fun _ => rfl⟩
    · simp only [stepS, (alive_cf d c a b).2.1, ↓reduceIte]
      cases hp : pend 1 with
      | none => exact ⟨c, a, b, ⟨rfl, hok, hm, hl, hr⟩, le_rfl, le_rfl, le_rfl, nofun, nofun, nofun⟩
      | some x =>
        have hA := act_mid d c a b hok
        have up : ∀ x y, pend 0 = some x → x = (none, .stay) ∨ (c = 1 ∧ x = y) →
          x = (none, .stay) ∨ ((1 : Fin 2) = 1 ∧ x = y) := fun x y _ h => h.imp id fun h => ⟨rfl, h.2⟩
        rcases hm x hp with rfl | rfl
        · refine ⟨1, a, b, ⟨hA.1.eq, fun h => absurd h (by decide), fun x hx => by simp at hx,
            fun x hx => ?_, fun x hx => ?_⟩, k1 c, le_rfl, le_rfl, fun _ _ => rfl, nofun, nofun⟩
          · exact (hl x (by simpa using hx)).imp id fun h => ⟨rfl, h.2⟩
          · exact (hr x (by simpa using hx)).imp id fun h => ⟨rfl, h.2⟩
        · exact ⟨c, a, b, ⟨hA.2.eq, hok, fun x hx => by simp at hx, fun x hx => hl x (by simpa using hx),
            fun x hx => hr x (by simpa using hx)⟩, le_rfl, le_rfl, le_rfl,
            fun _ h => by simp at h, nofun, nofun⟩
    · by_cases hb : b = 2
      · have hd : ¬ (cf d c a b).alive 2 = true := fun h => (alive_cf d c a b).2.2.1 h hb
        simp only [stepS, hd]
        exact ⟨c, a, b, ⟨rfl, hok, hm, hl, hr⟩, le_rfl, le_rfl, le_rfl, nofun, nofun, fun _ h => absurd hb h⟩
      simp only [stepS, (alive_cf d c a b).2.2.2 hb, ↓reduceIte]
      cases hp : pend 2 with
      | none => exact ⟨c, a, b, ⟨rfl, hok, hm, hl, hr⟩, le_rfl, le_rfl, le_rfl, nofun, nofun, nofun⟩
      | some x =>
        have hA := act_right d c a b hok hb
        rcases hr x hp with rfl | ⟨h1, rfl⟩
        · refine ⟨c, a, nS b, ⟨hA.1.eq, fun h => ?_, fun x hx => hm x (by simpa using hx),
            fun x hx => hl x (by simpa using hx), fun x hx => by simp at hx⟩, le_rfl, le_rfl, sS b, nofun,
            nofun, fun _ _ x hx => ?_⟩
          · obtain ⟨rfl, rfl⟩ := hok h; exact ⟨rfl, rfl⟩
          · obtain rfl := Option.some.inj hx; exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
        · refine ⟨c, a, nT b, ⟨hA.2.eq, fun h => ?_, fun x hx => hm x (by simpa using hx),
            fun x hx => hl x (by simpa using hx), fun x hx => by simp at hx⟩, le_rfl, le_rfl, sT b, nofun,
            nofun, fun _ _ x hx => ?_⟩
          · rw [h1] at h; exact absurd h (by decide)
          · obtain rfl := Option.some.inj hx; exact ⟨nofun, fun _ => rfl⟩

/-- A particle that stays alive executes, after any time, a decision that it took after that time. -/
theorem fresh_act {P : Algo} {w : World} {r : Silbot.Run (Fin 3)} (hr : Admissible P w r) {i : Fin 3}
    {t : ℕ} (ha : ∀ u ≥ t, (states P w r u).cfg.alive i = true) : ∃ u ≥ t, ∃ v ≥ u, r.ev v = .move i ∧
      (states P w r v).pending i = some (decision P w.area (states P w r u).cfg i (r.orient i)) := by
  classical
  obtain ⟨u, hu, he⟩ := (hr.2.2 i t).1
  have hp := (hr.2.1 u i (ha u hu)).1 he
  have hdec : (states P w r (u + 1)).pending i =
      some (decision P w.area (states P w r u).cfg i (r.orient i)) := by
    rw [states_succ, he]
    simp only [stepS, ha u hu, hp, and_self, ↓reduceIte, Function.update_self]
  have hex : ∃ n, r.ev (u + 1 + n) = .move i := by
    obtain ⟨v, hv, h⟩ := (hr.2.2 i (u + 1)).2
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hv
    exact ⟨n, h⟩
  exact ⟨u, hu, u + 1 + Nat.find hex, by omega, Nat.find_spec hex,
    waits hdec (Nat.find hex) fun m hm => Nat.find_min hex hm⟩

theorem names_hole : ∀ (d ρ : ZMod 6) (i : Fin 3), (cf d 1 2 2).alive i = true →
    candidates relay Fresh.field (cf d 1 2 2) i ⟨ρ, false⟩ = {dirVec d + dirVec d} := by decide +kernel

/-- **`relay` solves the world `lane d` in every admissible run**, and the run ends in `cf d 1 2 2`. -/
theorem relay_run (d : ZMod 6) {r : Silbot.Run (Fin 3)} (hr : Admissible relay (lane d) r) :
    ∃ t, SolvedFrom .exact relay (lane d) r t ∧ (states relay (lane d) r t).cfg = cf d 1 2 2 := by
  classical
  have h0 : Inv d (states relay (lane d) r 0) 0 0 0 := by
    have : ∀ d, SameC (initial relay (lane d)).cfg (cf d 0 0 0) := by decide +kernel
    exact ⟨(this d).eq, fun _ => ⟨rfl, rfl⟩, nofun, nofun, nofun⟩
  -- the phases along the run
  let S := Fin 2 × Fin 3 × Fin 3
  let I : ℕ → S → Prop := fun t p => Inv d (states relay (lane d) r t) p.1 p.2.1 p.2.2
  have next : ∀ t (p : S), I t p → ∃ q : S, I (t + 1) q ∧ p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2 ∧
      (r.ev t = .move 1 → (states relay (lane d) r t).pending 1 = some (some 1, .stay) → q.1 = 1) ∧
      (r.ev t = .move 0 → ∀ x, (states relay (lane d) r t).pending 0 = some x →
        (x.2 = .stay → q.2.1 = nS p.2.1) ∧ (x.2 ≠ .stay → q.2.1 = nT p.2.1)) ∧
      (r.ev t = .move 2 → p.2.2 ≠ 2 → ∀ x, (states relay (lane d) r t).pending 2 = some x →
        (x.2 = .stay → q.2.2 = nS p.2.2) ∧ (x.2 ≠ .stay → q.2.2 = nT p.2.2)) := by
    intro t p hp
    obtain ⟨c, a, b, h1, h2⟩ := inv_step hr.1 hp (r.ev t)
    refine ⟨(c, a, b), ?_, h2⟩
    change Inv d (states relay (lane d) r (t + 1)) c a b
    rw [states_succ]; exact h1
  let f : ∀ t, {p : S // I t p} := fun t => Nat.rec ⟨(0, 0, 0), h0⟩
    (fun t p => ⟨(next t p.1 p.2).choose, (next t p.1 p.2).choose_spec.1⟩) t
  have fs : ∀ t, _ := fun t => (next t (f t).1 (f t).2).choose_spec.2
  change ∀ t, (f t).1.1 ≤ (f (t + 1)).1.1 ∧ (f t).1.2.1 ≤ (f (t + 1)).1.2.1 ∧
    (f t).1.2.2 ≤ (f (t + 1)).1.2.2 ∧ _ at fs
  have mc : Monotone fun t => (f t).1.1 := monotone_nat_of_le_succ fun t => (fs t).1
  have ma : Monotone fun t => (f t).1.2.1 := monotone_nat_of_le_succ fun t => (fs t).2.1
  have mb : Monotone fun t => (f t).1.2.2 := monotone_nat_of_le_succ fun t => (fs t).2.2.1
  have hcf : ∀ t, (states relay (lane d) r t).cfg = cf d (f t).1.1 (f t).1.2.1 (f t).1.2.2 :=
    fun t => (f t).2.cfg
  have or : ∀ i, r.orient i = ⟨(r.orient i).rot, false⟩ := fun i => oriented (hr.1 i)
  have c01 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  have ge1 : ∀ c : Fin 2, 1 ≤ c → c = 1 := by decide
  have ge2 : ∀ a : Fin 3, 2 ≤ a → a = 2 := by decide
  -- the middle particle takes colour 1
  obtain ⟨T1, hT1⟩ : ∃ t, (f t).1.1 = 1 := by
    obtain ⟨u, -, v, -, he, hp⟩ := fresh_act hr (i := 1) (t := 0) fun u _ => by rw [hcf u]; rfl
    rcases c01 (f u).1.1 with hc | hc
    · refine ⟨v + 1, (fs v).2.2.2.1 he (hp.trans (congrArg some ?_))⟩
      obtain ⟨h1, h2⟩ := (f u).2.ok hc
      rw [hcf u, or 1]
      refine (dec_mid d _ _ _ _ (f u).2.ok).trans ?_
      rw [ite_eq_left ⟨h1, h2⟩]
    · exact ⟨u, hc⟩
  have hc1 : ∀ t ≥ T1, (f t).1.1 = 1 := fun t ht => ge1 _ (hT1 ▸ mc ht)
  have big : ∀ a : Fin 3, 1 ≤ nT a ∧ (1 ≤ a → 2 ≤ nS a ∧ 2 ≤ nT a) ∧ (a ≠ 0 → 1 ≤ a) := by decide
  -- the left end arrives
  obtain ⟨T2, hT2⟩ : ∃ t, 1 ≤ (f t).1.2.1 := by
    obtain ⟨u, hu, v, -, he, hp⟩ := fresh_act hr (i := 0) (t := T1) fun u _ => by rw [hcf u]; rfl
    by_cases ha : (f u).1.2.1 = 0
    · refine ⟨v + 1, ?_⟩
      have h1 := ((fs v).2.2.2.2.1 he _ hp).2 (by
        rw [hcf u, or 0]
        change (decision relay Fresh.field _ 0 _).2 ≠ _
        rw [dec_left d _ _ _ _ (f u).2.ok, ite_eq_left ⟨hc1 u hu, ha⟩]
        exact nofun)
      rw [h1]; exact (big _).1
    · exact ⟨u, (big _).2.2 ha⟩
  obtain ⟨T3, hT3⟩ : ∃ t, 2 ≤ (f t).1.2.1 := by
    obtain ⟨u, hu, v, hv, he, hp⟩ := fresh_act hr (i := 0) (t := T2) fun u _ => by rw [hcf u]; rfl
    have h1 := (fs v).2.2.2.2.1 he _ hp
    have h2 := (big _).2.1 (hT2.trans (ma (hu.trans hv)))
    refine ⟨v + 1, ?_⟩
    by_cases hx : (decision relay (lane d).area (states relay (lane d) r u).cfg 0 (r.orient 0)).2 = .stay
    · rw [h1.1 hx]; exact h2.1
    · rw [h1.2 hx]; exact h2.2
  -- the right end dies
  obtain ⟨T5, hT5⟩ : ∃ t, (f t).1.2.2 = 2 := by
    by_contra hcon
    push Not at hcon
    have hal : ∀ u, (states relay (lane d) r u).cfg.alive 2 = true := fun u => by
      rw [hcf u]; exact (alive_cf d _ _ _).2.2.2 (hcon u)
    obtain ⟨T4, hT4⟩ : ∃ t, 1 ≤ (f t).1.2.2 := by
      obtain ⟨u, hu, v, -, he, hp⟩ := fresh_act hr (i := 2) (t := T1) fun u _ => hal u
      by_cases ha : (f u).1.2.2 = 0
      · refine ⟨v + 1, ?_⟩
        have h1 := ((fs v).2.2.2.2.2 he (hcon v) _ hp).2 (by
          rw [hcf u, or 2]
          change (decision relay Fresh.field _ 2 _).2 ≠ _
          rw [dec_right d _ _ _ _ (f u).2.ok (hcon u), ite_eq_left ⟨hc1 u hu, ha⟩]
          exact nofun)
        rw [h1]; exact (big _).1
      · exact ⟨u, (big _).2.2 ha⟩
    obtain ⟨u, hu, v, hv, he, hp⟩ := fresh_act hr (i := 2) (t := T4) fun u _ => hal u
    have h1 := (fs v).2.2.2.2.2 he (hcon v) _ hp
    have h2 := (big _).2.1 (hT4.trans (mb (hu.trans hv)))
    refine hcon (v + 1) (ge2 _ ?_)
    by_cases hx : (decision relay (lane d).area (states relay (lane d) r u).cfg 2 (r.orient 2)).2 = .stay
    · rw [h1.1 hx]; exact h2.1
    · rw [h1.2 hx]; exact h2.2
  have fin : ∀ t ≥ T1 + T3 + T5, (states relay (lane d) r t).cfg = cf d 1 2 2 := by
    intro t ht
    have h2 : (f t).1.2.1 = 2 := ge2 _ (hT3.trans (ma (show T3 ≤ t by omega)))
    have h3 : (f t).1.2.2 = 2 := ge2 _ (hT5.ge.trans (mb (show T5 ≤ t by omega)))
    rw [hcf t, hc1 t (by omega), h2, h3]
  refine ⟨T1 + T3 + T5, ⟨⟨0, by rw [fin _ le_rfl]; rfl⟩, fun u hu => (fin u hu).trans (fin _ le_rfl).symm,
    fun i hi => ?_⟩, fin _ le_rfl⟩
  rw [fin _ le_rfl] at hi ⊢
  rw [or i]
  exact names_hole d _ i hi

end TwoColourWalkers

/-- **A walker with two colours that solves instances deep inside the area.** -/
theorem twoColourWalkers_relay : TwoColourWalkers.relay.colours = 2 ∧ TwoColourExact.Walks TwoColourWalkers.relay ∧
    (∀ v, ∀ l ∈ TwoColourWalkers.relay.out v, l.length ≤ 4) ∧ ∀ d : ZMod 6,
      (TwoColourWalkers.lane d).Admitted ∧
      (∀ x, Fresh.Box 10 (x - (TwoColourWalkers.lane d).hole) → (TwoColourWalkers.lane d).area.Has x) ∧
      Solves .exact TwoColourWalkers.relay (TwoColourWalkers.lane d) ∧
      ∀ r, Admissible TwoColourWalkers.relay (TwoColourWalkers.lane d) r →
        ∃ t, (states TwoColourWalkers.relay (TwoColourWalkers.lane d) r t).cfg = TwoColourWalkers.cf d 1 2 2 :=
  ⟨rfl, TwoColourWalkers.relay_walks, TwoColourWalkers.relay_short, fun d =>
    ⟨TwoColourWalkers.lane_admitted d, TwoColourWalkers.lane_deep d,
      fun _ hr => (TwoColourWalkers.relay_run d hr).imp fun _ h => h.1,
      fun _ hr => (TwoColourWalkers.relay_run d hr).imp fun _ h => h.2⟩⟩

/-- **What is left of `twoColourExact_left_walk`**: only rules that are not hasty. -/
theorem twoColourWalkers_left_iff : twoColourExact_left_walk ↔ ∀ P : Algo, P.colours = 2 →
    TwoColourExact.Walks P → ¬ TwoColourWalkers.Hasty P → ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  refine ⟨fun h P hP hW _ => h P hP hW, fun h P hP hW => ?_⟩
  by_cases hH : TwoColourWalkers.Hasty P
  · exact twoColourWalkers_hasty_fails P hW hH
  · exact h P hP hW hH

end MobilityMatters.Survey.BlackHoleSearchAmoebots
