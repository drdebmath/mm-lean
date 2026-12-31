module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoJoin
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoFinish
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: the head enters a half emptied leaf

Hub task #7138, obligation **V** (`EventStmt`) of the plan in TwoPlan.lean (#7110), for the second design of
`compact_skyline` (#1765). **Our own schedule, not the printed one** of [Michail2019Transformation]
Theorem 19 (p. 32). The idea of moving modules as holes inside a thick body is that of Akitaya, Fekete,
Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2.

## Proof (it differs from rule 4 of TwoPlan.lean)

The leaf `w` is filled from the **root** `r`, not from the block `a` on which it hangs. No hole comes to
rest on the `enter_leaf` route (holes at rest do not change); on the `join_enter` route a hole at rest in
the new leaf is released (`release`).
1. 4803 macro rounds: no hole is nearer than 4803 to the root (`flow_many`). They may change `w`. If `w` is
   full now, it becomes the root (`Ok.reroot`). If it has left the body, it joins again and is filled in the
   usual way (`join_enter`).
2. Else let `m ≤ 1600` be the number of cells missing in `w`. A large body has `m` full blocks at distance at
   most 4800 from the root and pairwise at distance at least 3 (`pick`). If a full block is far from the root,
   then there is one at every smaller distance (`pred_full`): take the distances 0, 3, 6, .... If not, the
   full blocks are at least 14400, and 1600 of them agree modulo 3 in both coordinates; a path of the tree is not
   shorter than the distance in the plane.
3. The root gives a module to `w` by `FillAt` of TwoFill.lean, which asks nothing of the content of `w`, so the
   order of the filling from `a` does not matter. The hole walks through full blocks to the middle of one of
   the chosen blocks (`carry`). This is repeated `m` times (`fill_all`). The states in between are not states
   of the plan, and no macro round is needed there.
4. Now `w` is full, and the holes keep the distances that `Ok.gap` wants. So `w` becomes the root
   (`enter_leaf`). On this route the holes at rest did not change, hence `Tidy`; the `join_enter` route
   obtains `Tidy` by releasing a hole at rest in the new leaf (`release`).

The count: a body with few full blocks has few modules that are not alive, since a block outside the body
has at least as many holes as dead modules (`cores_many`).

## Status

| source | Lean name | status |
|---|---|---|
| obligation V as named in TwoPlan.lean (own) | `eventStmt` | PROVED (no hypothesis; `Flow` (proved by `flowStmt`, TwoFlow.lean) and the premises of `Event` are inside the statement `EventStmt`; `N = 115200000`) |
| a half emptied leaf next to the root becomes the root (own) | `Evt.enter_leaf` | PROVED (premises: `FillAt c`, supplied by `fillStmt` in TwoFill.lean; `Ok σ`, `Tidy σ`, `14400 ≤ (Cores σ).ncard`, `Clear 4803 σ`, `Step σ.al σ.r al' w`, `w ∈ σ.T`, `¬ Full σ w`) |
| a new block next to the root becomes the root (own) | `Evt.join_enter` | PROVED (premises: `FlowAt K`, supplied by `flowStmt` in TwoFlow.lean; `Ok σ`, `Tidy σ`, `Mass 4788 σ`, `Clear 3 σ`, `Step σ.al σ.r al' w`, `w ∉ σ.T`) |
| a hole goes from the root to a full block (own) | `Evt.carry` | PROVED |
| many modules that are not alive give many full blocks (own) | `Evt.cores_many` | PROVED (premises: `Ok σ`, `Mass (8000 * k) σ`) |

`Flow` is proved by `flowStmt` in TwoFlow.lean (#7137). No row of the survey is booked. No computer search was run.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

open MobilityMatters.Assemble.Matter.Centralised.Parallel

namespace Evt

/-! ## Two more spots -/

/-- A spot where a hole stops for a moment. -/
def tri (b : Cell) : Cell := (40 * b.1 + 12, 40 * b.2 + 12)

/-- The spot of the root that gives the modules. -/
def cue (b : Cell) : Cell := (40 * b.1 + 32, 40 * b.2 + 32)

theorem tri_mem_spots (b : Cell) : tri b ∈ spots b :=
  ⟨3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by simp [tri]⟩

theorem cue_mem_spots (b : Cell) : cue b ∈ spots b :=
  ⟨8, 8, by norm_num, by norm_num, by norm_num, by norm_num, by simp [cue]⟩

theorem spot_mem_body {b p : Cell} (h : p ∈ spots b) : p ∈ body b := by
  obtain ⟨i, j, h1, h2, h3, h4, rfl⟩ := h
  simp only [body, blk, Set.mem_ofPred_eq]
  omega

theorem tri_ne_cue (a b : Cell) : tri a ≠ cue b := fun h => by
  have h1 : 40 * a.1 + 12 = 40 * b.1 + 32 := congrArg Prod.fst h
  omega

theorem mid_ne_cue (a b : Cell) : mid a ≠ cue b := fun h => by
  have h1 : 40 * a.1 + 20 = 40 * b.1 + 32 := congrArg Prod.fst h
  omega

theorem mid_ne_tri (a b : Cell) : mid a ≠ tri b := fun h => by
  have h1 : 40 * a.1 + 20 = 40 * b.1 + 12 := congrArg Prod.fst h
  omega

/-- A block stays thick if one spot of some block is emptied and other cells are filled. -/
theorem thick_of {S S' : Set Cell} {a b t : Cell} (h : Thick S b) (ht : t ∈ spots a)
    (hS : ∀ x ∈ S, x ≠ t → x ∈ S') : Thick S' b := by
  intro x hx
  by_cases hxt : x = t
  · subst hxt
    obtain rfl := blk_unique (spot_mem_body ht).1 hx.1.1
    exact ht
  · exact h ⟨hx.1, fun h1 => hx.2 (hS x h1 hxt)⟩

/-! ## A hole goes from the root to a full block -/

/-- **The way of a hole**: `V` is a set of thick blocks, each with a neighbour in `V` that is nearer to `r`. -/
theorem carry {V : Set Cell} {r : Cell} {δ : Cell → ℕ} (h0 : ∀ b ∈ V, δ b = 0 → b = r)
    (hp : ∀ d, ∀ b ∈ V, δ b = d + 1 → ∃ b' ∈ V, grid.Adj b' b ∧ δ b' = d) {S : Set Cell}
    (hS : ∀ b ∈ V, Thick S b) (ht : ∀ b ∈ V, tri b ∈ S) {p : Cell} (hps : p ∈ spots r) (hpS : p ∉ S) :
    ∀ (d : ℕ), ∀ b ∈ V, δ b = d → ∀ q ∈ spots b, q ∈ S →
      LocalRun (152 * (d + 1)) Set.univ S (insert p (S \ {q})) := by
  intro d
  induction d with
  | zero =>
    intro b hb hd q hq hqS
    have e := h0 b hb hd
    subst e
    exact ((hopAt S b b p q (Or.inl rfl) (hS b hb) (hS b hb) hps hpS hq hqS).window
      (Set.subset_univ _)).mono (by omega)
  | succ d ih =>
    intro b hb hd q hq hqS
    obtain ⟨b', hb', hadj, hd'⟩ := hp d b hb hd
    have h1 := ih b' hb' hd' (tri b') (tri_mem_spots b') (ht b' hb')
    have hqt : q ≠ tri b' := fun he => hadj.ne
      (blk_unique (spot_mem_body (tri_mem_spots b')).1 (he ▸ (spot_mem_body hq).1))
    have hpt : p ≠ tri b' := fun he => hpS (he ▸ ht b' hb')
    have hpq : p ≠ q := fun he => hpS (he ▸ hqS)
    have hth : ∀ c ∈ V, Thick (insert p (S \ {tri b'})) c := fun c hc =>
      thick_of (hS c hc) (tri_mem_spots b') fun x hx hxt => Or.inr ⟨hx, hxt⟩
    have h2 := (hopAt (insert p (S \ {tri b'})) b' b (tri b') q (Or.inr hadj) (hth b' hb') (hth b hb)
      (tri_mem_spots b') (by rintro (he | he); exacts [hpt he.symm, he.2 rfl]) hq
      (Or.inr ⟨hqS, hqt⟩)).window (Set.subset_univ _)
    have e : insert (tri b') (insert p (S \ {tri b'}) \ {q}) = insert p (S \ {q}) := by
      ext x
      constructor
      · rintro (h3 | ⟨h3 | ⟨h3, -⟩, h5⟩)
        · rw [h3]
          exact Or.inr ⟨ht b' hb', fun h4 => hqt h4.symm⟩
        · exact Or.inl h3
        · exact Or.inr ⟨h3, h5⟩
      · rintro (h3 | ⟨h3, h5⟩)
        · rw [h3]
          exact Or.inr ⟨Or.inl rfl, hpq⟩
        · by_cases h4 : x = tri b'
          · exact Or.inl h4
          · exact Or.inr ⟨Or.inr ⟨h3, h4⟩, h5⟩
    rw [e] at h2
    exact (h1.append h2).mono (by omega)

/-- **The root fills the block `w`**, and the holes go to the middles of the blocks in `B`. -/
theorem fill_all {c : ℕ} (hF : FillAt c) {V : Set Cell} {r w : Cell} {δ : Cell → ℕ}
    (h0 : ∀ b ∈ V, δ b = 0 → b = r)
    (hp : ∀ d, ∀ b ∈ V, δ b = d + 1 → ∃ b' ∈ V, grid.Adj b' b ∧ δ b' = d) (hr : r ∈ V)
    (hrw : grid.Adj r w) (hw : w ∉ V) (D : ℕ) (B : Finset Cell) : ∀ S : Set Cell,
    (∀ b ∈ V, Thick S b) → (∀ b ∈ V, tri b ∈ S) → cue r ∈ S →
    (∀ b ∈ B, b ∈ V ∧ δ b ≤ D ∧ mid b ∈ S) → (body w \ S).ncard = B.card →
    LocalRun (B.card * (c + 152 * (D + 1))) Set.univ S ((S ∪ body w) \ {x | ∃ b ∈ B, x = mid b}) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro S _ _ _ _ hn
    have h1 : body w \ S = ∅ :=
      (Set.ncard_eq_zero (((blk_finite w).subset fun p hp => hp.1).subset Set.sdiff_subset)).1 (by simpa using hn)
    have h2 : (S ∪ body w) \ {x | ∃ b ∈ (∅ : Finset Cell), x = mid b} = S := by
      ext x
      constructor
      · rintro ⟨h3 | h3, -⟩
        · exact h3
        · exact Set.sdiff_eq_empty.1 h1 h3
      · refine fun h3 => ⟨Or.inl h3, ?_⟩
        rintro ⟨b, hb, -⟩
        exact absurd hb (Finset.notMem_empty b)
    rw [h2]
    exact LocalRun.idle _ _ _
  | insert b B hbB ih =>
    intro S hS ht hc hB hn
    rw [Finset.card_insert_of_notMem hbB] at hn ⊢
    obtain ⟨hbV, hbD, hbS⟩ := hB b (Finset.mem_insert_self _ _)
    have hbw : mid b ∉ body w := fun h => hw (blk_unique (mid_mem_body b).1 h.1 ▸ hbV)
    have hne : (body w \ S).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      rw [h, Set.ncard_empty] at hn
      omega
    obtain ⟨y, ⟨hyw, hyS⟩, hrun⟩ := hF S r w (cue r) hrw (hS r hr) (cue_mem_spots r) hc hne
    have hym : y ≠ mid b := fun h => hbw (h ▸ hyw)
    have hyc : y ≠ cue r := fun h => hyS (h ▸ hc)
    have h1 := carry (S := insert y (S \ {cue r})) (p := cue r) h0 hp
      (fun a ha => thick_of (hS a ha) (cue_mem_spots r) fun x hx hxt => Or.inr ⟨hx, hxt⟩)
      (fun a ha => Or.inr ⟨ht a ha, tri_ne_cue a r⟩) (cue_mem_spots r)
      (by rintro (he | he); exacts [hyc he.symm, he.2 rfl]) (δ b) b hbV rfl (mid b) (mid_mem_spots b)
      (Or.inr ⟨hbS, mid_ne_cue b r⟩)
    have e : insert (cue r) (insert y (S \ {cue r}) \ {mid b}) = insert y (S \ {mid b}) := by
      ext x
      constructor
      · rintro (h3 | ⟨h3 | ⟨h3, -⟩, h5⟩)
        · rw [h3]
          exact Or.inr ⟨hc, fun h4 => mid_ne_cue b r h4.symm⟩
        · exact Or.inl h3
        · exact Or.inr ⟨h3, h5⟩
      · rintro (h3 | ⟨h3, h5⟩)
        · rw [h3]
          exact Or.inr ⟨Or.inl rfl, hym⟩
        · by_cases h4 : x = cue r
          · exact Or.inl h4
          · exact Or.inr ⟨Or.inr ⟨h3, h4⟩, h5⟩
    rw [e] at h1
    have h2 := ih (insert y (S \ {mid b}))
      (fun a ha => thick_of (hS a ha) (mid_mem_spots b) fun x hx hxt => Or.inr ⟨hx, hxt⟩)
      (fun a ha => Or.inr ⟨ht a ha, fun h => mid_ne_tri b a (Eq.symm h)⟩)
      (Or.inr ⟨hc, fun h => mid_ne_cue b r (Eq.symm h)⟩)
      (fun a ha => by
        obtain ⟨h3, h4, h5⟩ := hB a (Finset.mem_insert_of_mem ha)
        exact ⟨h3, h4, Or.inr ⟨h5, fun h => hbB (mid_inj h ▸ ha)⟩⟩)
      (by
        have h3 : body w \ insert y (S \ {mid b}) = (body w \ S) \ {y} := by
          ext x
          constructor
          · rintro ⟨h4, h5⟩
            refine ⟨⟨h4, fun h6 => h5 (Or.inr ⟨h6, fun h7 => hbw ?_⟩)⟩, fun h6 => h5 (Or.inl h6)⟩
            rw [← show x = mid b from h7]
            exact h4
          · rintro ⟨⟨h4, h5⟩, h6⟩
            exact ⟨h4, fun h7 => h7.elim h6 fun h8 => h5 h8.1⟩
        have h4 : y ∈ body w \ S := ⟨hyw, hyS⟩
        rw [h3, Set.ncard_sdiff_singleton_of_mem h4, hn]
        omega)
    have e2 : (insert y (S \ {mid b}) ∪ body w) \ {x | ∃ a ∈ B, x = mid a} =
        (S ∪ body w) \ {x | ∃ a ∈ insert b B, x = mid a} := by
      ext x
      constructor
      · rintro ⟨h3, h4⟩
        constructor
        · rcases h3 with (h3 | h3) | h3
          · rw [h3]; exact Or.inr hyw
          · exact Or.inl h3.1
          · exact Or.inr h3
        · rintro ⟨a, ha, he⟩
          rcases Finset.mem_insert.1 ha with hab | ha
          · rw [hab] at he
            rcases h3 with (h3 | h3) | h3
            · exact hym (h3.symm.trans he)
            · exact h3.2 he
            · exact hbw (he ▸ h3)
          · exact h4 ⟨a, ha, he⟩
      · rintro ⟨h3, h4⟩
        refine ⟨?_, fun ⟨a, ha, he⟩ => h4 ⟨a, Finset.mem_insert_of_mem ha, he⟩⟩
        rcases h3 with h3 | h3
        · exact Or.inl (Or.inr ⟨h3, fun he => h4 ⟨b, Finset.mem_insert_self _ _, he⟩⟩)
        · exact Or.inr h3
    rw [e2] at h2
    refine ((hrun.window (Set.subset_univ _)).append (h1.append h2)).mono ?_
    have h3 : 152 * (δ b + 1) ≤ 152 * (D + 1) := Nat.mul_le_mul_left _ (by omega)
    have h4 : (B.card + 1) * (c + 152 * (D + 1)) = B.card * (c + 152 * (D + 1)) + (c + 152 * (D + 1)) := by
      ring
    omega

/-! ## Distances in the tree -/

theorem adj_cases {a b : Cell} (h : grid.Adj a b) :
    (b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1)) ∨ (b.2 = a.2 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1)) := by
  obtain ⟨u, hu, rfl⟩ := h
  have hu := mem_unit4_iff.1 hu
  simp only [Prod.fst_add, Prod.snd_add]
  omega

theorem dist_tri {G : SimpleGraph Cell} {a b c : Cell} (h1 : G.Reachable a b) (h2 : G.Reachable b c) :
    G.dist a c ≤ G.dist a b + G.dist b c := by
  obtain ⟨p, hp⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
  have := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append] at this
  omega

theorem dist_pred {G : SimpleGraph Cell} {r b : Cell} {d : ℕ} (hr : G.Reachable r b)
    (hd : G.dist r b = d + 1) : ∃ x, G.Adj x b ∧ G.dist r x = d := by
  have key : ∀ q : G.Walk b r, q.length = d + 1 → ∃ x, G.Adj x b ∧ G.dist r x = d := by
    intro q hq
    cases q with
    | nil => simp at hq
    | @cons _ x _ hadj q' =>
      rw [SimpleGraph.Walk.length_cons] at hq
      refine ⟨x, hadj.symm, ?_⟩
      have h1 := SimpleGraph.dist_le q'.reverse
      rw [SimpleGraph.Walk.length_reverse] at h1
      have h2 := dist_tri q'.reachable.symm hadj.symm.reachable
      have h3 : G.dist x b ≤ 1 := SimpleGraph.dist_le hadj.symm.toWalk
      omega
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact key p.reverse (by rw [SimpleGraph.Walk.length_reverse, hp, hd])

/-- A walk in the tree is not shorter than the distance in the plane. -/
theorem walk_le {G : SimpleGraph Cell} (hG : ∀ x y, G.Adj x y → grid.Adj x y) {x y : Cell} (p : G.Walk x y) :
    x.1 - y.1 ≤ p.length ∧ y.1 - x.1 ≤ p.length ∧ x.2 - y.2 ≤ p.length ∧ y.2 - x.2 ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have h1 := adj_cases (hG _ _ h)
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    omega

/-- The full blocks of the body. -/
def Cores (σ : St) : Set Cell := {b | b ∈ σ.T ∧ Full σ b}

/-- **Full blocks are linked by full blocks**: a leaf is no passage. -/
theorem pred_full {σ : St} (h : Ok σ) {b : Cell} (hb : b ∈ Cores σ) {d : ℕ}
    (hd : σ.H.dist σ.r b = d + 1) : ∃ b' ∈ Cores σ, σ.H.Adj b' b ∧ σ.H.dist σ.r b' = d := by
  obtain ⟨x, hx, hxd⟩ := dist_pred (h.reach b hb.1) hd
  have hxT := (h.edge _ _ hx).1
  by_cases hf : Full σ x
  · exact ⟨x, ⟨hxT, hf⟩, hx, hxd⟩
  · exfalso
    rcases h.part x hxT with h1 | ⟨a, m, y, j, hl, -⟩
    · exact hf h1
    · rcases d with _ | d
      · have h1 := (h.reach x hxT).dist_eq_zero_iff.1 hxd
        exact hf (h1 ▸ h.rootFull)
      · obtain ⟨x', h1, h2⟩ := dist_pred (h.reach x hxT) hxd
        have h3 : x' = b := (hl.2 x' h1).trans (hl.2 b hx.symm).symm
        rw [h3] at h2
        omega

theorem cores_finite {σ : St} (h : Ok σ) : (Cores σ).Finite := by
  refine Set.Finite.of_finite_image (f := mid) (h.fin.subset ?_) fun a _ b _ he => mid_inj he
  rintro _ ⟨b, hb, rfl⟩
  exact hb.2 (mid_mem_body b)

/-- **Blocks for the holes**: `n` full blocks near the root and pairwise at distance at least 3. -/
theorem pick {σ : St} (h : Ok σ) (hV : 14400 ≤ (Cores σ).ncard) {n : ℕ} (hn : n ≤ 1600) :
    ∃ B : Finset Cell, B.card = n ∧ (∀ b ∈ B, b ∈ Cores σ ∧ σ.H.dist σ.r b ≤ 4800) ∧
      ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → 3 ≤ σ.H.dist b b' := by
  classical
  have hre : ∀ a ∈ Cores σ, ∀ b ∈ Cores σ, σ.H.Reachable a b := fun a ha b hb =>
    (h.reach a ha.1).symm.trans (h.reach b hb.1)
  by_cases hfar : ∃ b ∈ Cores σ, 4800 ≤ σ.H.dist σ.r b
  · obtain ⟨b, hb, hbd⟩ := hfar
    have lev : ∀ (e : ℕ), ∀ b ∈ Cores σ, σ.H.dist σ.r b = e → ∀ d ≤ e,
        ∃ x ∈ Cores σ, σ.H.dist σ.r x = d := by
      intro e
      induction e with
      | zero => exact fun b hb he d hd => ⟨b, hb, by omega⟩
      | succ e ih =>
        intro b hb he d hd
        rcases Nat.lt_or_eq_of_le hd with h1 | h1
        · obtain ⟨b', h2, -, h3⟩ := pred_full h hb he
          exact ih b' h2 h3 d (by omega)
        · exact ⟨b, hb, by omega⟩
    have h1 : ∀ i : Fin n, ∃ x ∈ Cores σ, σ.H.dist σ.r x = 3 * i.1 := fun i =>
      lev _ b hb rfl _ (by have := i.2; omega)
    choose f hf1 hf2 using h1
    have hinj : Function.Injective f := fun i j hij => by
      have h2 := hf2 i
      rw [hij, hf2 j] at h2
      exact Fin.ext (by omega)
    refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro b hb
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨hf1 i, by have := hf2 i; have := i.2; omega⟩
    · intro b hb b' hb' hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb'
      have hij : i.1 ≠ j.1 := fun he => hne (congrArg f (Fin.ext he))
      have h2 := dist_tri (h.reach _ (hf1 i).1) (hre _ (hf1 i) _ (hf1 j))
      have h3 := dist_tri (h.reach _ (hf1 j).1) (hre _ (hf1 j) _ (hf1 i))
      rw [SimpleGraph.dist_comm (u := f j) (v := f i)] at h3
      rw [hf2, hf2] at h2 h3
      omega
  · have hnear : ∀ b ∈ Cores σ, σ.H.dist σ.r b ≤ 4800 := fun b hb => by
      by_contra h1
      exact hfar ⟨b, hb, by omega⟩
    have hF := cores_finite h
    let col : Cell → ℤ × ℤ := fun b => (b.1 % 3, b.2 % 3)
    have h1 : ∀ a ∈ hF.toFinset, col a ∈ (Finset.Icc (0 : ℤ) 2) ×ˢ (Finset.Icc (0 : ℤ) 2) := by
      intro a _
      simp only [col, Finset.mem_product, Finset.mem_Icc]
      omega
    have h2 : ((Finset.Icc (0 : ℤ) 2) ×ˢ (Finset.Icc (0 : ℤ) 2)).card * 1600 ≤ hF.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ hF, Finset.card_product, Int.card_Icc]
      exact hV
    obtain ⟨z, -, hz⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to h1
      ⟨((0 : ℤ), (0 : ℤ)), by simp⟩ h2
    obtain ⟨B, hB, hBn⟩ := Finset.exists_subset_card_eq (hn.trans hz)
    have hB' : ∀ b ∈ B, b ∈ Cores σ ∧ col b = z := fun b hb => by
      have := Finset.mem_filter.1 (hB hb)
      exact ⟨hF.mem_toFinset.1 this.1, this.2⟩
    refine ⟨B, hBn, fun b hb => ⟨(hB' b hb).1, hnear b (hB' b hb).1⟩, fun b hb b' hb' hne => ?_⟩
    obtain ⟨h3, h4⟩ := hB' b hb
    obtain ⟨h5, h6⟩ := hB' b' hb'
    have h7 : b.1 % 3 = b'.1 % 3 := congrArg Prod.fst (h4.trans h6.symm)
    have h8 : b.2 % 3 = b'.2 % 3 := congrArg Prod.snd (h4.trans h6.symm)
    obtain ⟨p, hp⟩ := (hre b h3 b' h5).exists_walk_length_eq_dist
    have h9 := walk_le (fun x y hxy => (h.edge x y hxy).2.2) p
    rw [hp] at h9
    by_contra h10
    exact hne (Prod.ext (by omega) (by omega))

/-! ## The number of full blocks -/

theorem blk_ncard_le (b : Cell) : (blk b).ncard ≤ 1600 := by
  have h : blk b ⊆ ((Finset.Icc (40 * b.1) (40 * b.1 + 39) ×ˢ Finset.Icc (40 * b.2) (40 * b.2 + 39) :
      Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro p ⟨h1, h2, h3, h4⟩
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  refine (Set.ncard_le_ncard h (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have e1 : (40 * b.1 + 39 + 1 - 40 * b.1).toNat = 40 := by omega
  have e2 : (40 * b.2 + 39 + 1 - 40 * b.2).toNat = 40 := by omega
  rw [e1, e2]

/-- The body has at most five times as many blocks as full blocks. -/
theorem body_blocks {σ : St} (h : Ok σ) : σ.T.Finite ∧ σ.T.ncard ≤ 5 * (Cores σ).ncard := by
  classical
  have hF := cores_finite h
  let U : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
  let I : Finset (ℤ × ℤ) := (hF.toFinset ×ˢ U).image fun x => (x.1.1 + x.2.1, x.1.2 + x.2.2)
  have h1 : σ.T ⊆ (I : Set (ℤ × ℤ)) := by
    intro b hb
    have key : ∀ a ∈ Cores σ, ∀ u ∈ U, b = (a.1 + u.1, a.2 + u.2) → b ∈ (I : Set (ℤ × ℤ)) := by
      intro a ha u hu he
      exact Finset.mem_coe.2 (Finset.mem_image.2
        ⟨(a, u), Finset.mem_product.2 ⟨hF.mem_toFinset.2 ha, hu⟩, he.symm⟩)
    rcases h.part b hb with hf | ⟨a, m, y, j, hl, hf, -⟩
    · exact key b ⟨hb, hf⟩ (0, 0) (by simp [U]) (by simp)
    · obtain ⟨haT, -, hadj⟩ := h.edge _ _ hl.1
      rcases adj_cases hadj with ⟨h2, h3 | h3⟩ | ⟨h2, h3 | h3⟩
      · exact key a ⟨haT, hf⟩ (0, 1) (by simp [U]) (Prod.ext (by simpa using h2) h3)
      · exact key a ⟨haT, hf⟩ (0, -1) (by simp [U]) (Prod.ext (by simpa using h2) h3)
      · exact key a ⟨haT, hf⟩ (1, 0) (by simp [U]) (Prod.ext h3 (by simpa using h2))
      · exact key a ⟨haT, hf⟩ (-1, 0) (by simp [U]) (Prod.ext h3 (by simpa using h2))
  refine ⟨(Finset.finite_toSet I).subset h1, (Set.ncard_le_ncard h1 (Finset.finite_toSet I)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, ← Set.ncard_eq_toFinset_card _ hF, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by decide)

/-- **Many modules that are not alive give many full blocks.** -/
theorem cores_many {σ : St} (h : Ok σ) {k : ℕ} (hm : Mass (8000 * k) σ) : k ≤ (Cores σ).ncard := by
  classical
  obtain ⟨hTf, hT⟩ := body_blocks h
  have hfull : ∀ b, b ∈ σ.hol ∨ b ∈ σ.stay → body b ⊆ σ.al ∪ σ.fil := fun b hb => (h.hole b hb).1
  have hmh : mid '' σ.hol ⊆ σ.al ∪ σ.fil := by
    rintro _ ⟨b, hb, rfl⟩; exact hfull b (Or.inl hb) (mid_mem_body b)
  have hbs : bay '' σ.stay ⊆ σ.al ∪ σ.fil := by
    rintro _ ⟨b, hb, rfl⟩; exact hfull b (Or.inr hb) (bay_mem_body b)
  have hhf : σ.hol.Finite := Set.Finite.of_finite_image (h.fin.subset hmh) fun a _ b _ he => mid_inj he
  have hsf : σ.stay.Finite := Set.Finite.of_finite_image (h.fin.subset hbs) fun a _ b _ he => bay_inj he
  have haf := h.fin.subset (Set.subset_union_left (s := σ.al) (t := σ.fil))
  have hff := h.fin.subset (Set.subset_union_right (s := σ.al) (t := σ.fil))
  -- the holes
  have c1 : σ.shape.ncard + (σ.hol.ncard + σ.stay.ncard) ≤ σ.al.ncard + σ.fil.ncard := by
    have h1 : (mid '' σ.hol ∪ bay '' σ.stay).ncard = σ.hol.ncard + σ.stay.ncard := by
      rw [Set.ncard_union_eq ?_ (hhf.image _) (hsf.image _),
        Set.ncard_image_of_injective _ fun a b he => mid_inj he,
        Set.ncard_image_of_injective _ fun a b he => bay_inj he]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨a, -, rfl⟩ ⟨b, -, he⟩
      exact mid_ne_bay a b he.symm
    have h2 : σ.shape = (σ.al ∪ σ.fil) \ (mid '' σ.hol ∪ bay '' σ.stay) := by
      ext p
      refine and_congr_right fun _ => not_congr (or_congr ?_ ?_)
      · exact ⟨fun ⟨b, hb, he⟩ => ⟨b, hb, he.symm⟩, fun ⟨b, hb, he⟩ => ⟨b, hb, he.symm⟩⟩
      · exact ⟨fun ⟨b, hb, he⟩ => ⟨b, hb, he.symm⟩, fun ⟨b, hb, he⟩ => ⟨b, hb, he.symm⟩⟩
    rw [← h1, h2, Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset hmh hbs) h.fin]
    exact Set.ncard_union_le _ _
  -- the material
  have c2 : σ.fil.ncard ≤ 1600 * σ.T.ncard + σ.hol.ncard + σ.stay.ncard := by
    let A : Finset Cell := hTf.toFinset ∪ (hhf.toFinset ∪ hsf.toFinset)
    have hgf : ∀ b, (σ.fil ∩ blk b).Finite := fun b => hff.subset Set.inter_subset_left
    have h1 : hff.toFinset ⊆ A.biUnion fun b => (hgf b).toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset] at hp
      obtain ⟨b, h1, h2⟩ := h.home p hp
      refine Finset.mem_biUnion.2 ⟨b, ?_, (hgf b).mem_toFinset.2 ⟨hp, h2⟩⟩
      simp only [A, Finset.mem_union, Set.Finite.mem_toFinset]
      exact h1
    have h2 : ∀ b ∈ A, (hgf b).toFinset.card ≤ (if b ∈ hTf.toFinset then 1600 else 0) +
        (if b ∈ hhf.toFinset then 1 else 0) + (if b ∈ hsf.toFinset then 1 else 0) := by
      intro b hb
      rw [← Set.ncard_eq_toFinset_card _ (hgf b)]
      simp only [A, Finset.mem_union, Set.Finite.mem_toFinset] at hb ⊢
      by_cases h3 : b ∈ σ.T
      · have h4 := (Set.ncard_le_ncard (Set.inter_subset_right (s := σ.fil)) (blk_finite b)).trans
          (blk_ncard_le b)
        rw [ite_eq_left h3]
        omega
      · have h4 := hb.resolve_left h3
        rcases ((h.hole b h4).2 h3).2 with h5 | ⟨h5, h6, h7⟩
        · rcases h4 with h4 | h4
          · rw [ite_eq_left h4]; omega
          · rw [ite_eq_left h4]; omega
        · rw [ite_eq_left h5, ite_eq_left h6]
          omega
    have h3 : ∀ (F : Finset Cell) (m : ℕ), ∑ b ∈ A, (if b ∈ F then m else 0) ≤ m * F.card := by
      intro F m
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2)
    have h4 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum h2))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h4
    have h5 := h3 hTf.toFinset 1600
    have h6 := h3 hhf.toFinset 1
    have h7 := h3 hsf.toFinset 1
    rw [Set.ncard_eq_toFinset_card _ hff, Set.ncard_eq_toFinset_card _ hTf, Set.ncard_eq_toFinset_card _ hhf,
      Set.ncard_eq_toFinset_card _ hsf]
    omega
  unfold Mass at hm
  omega

/-! ## The leaf is filled -/

/-- A cell of a full block that is no middle and no second spot holds a module. -/
theorem mem_shape {σ : St} {b p : Cell} (hf : Full σ b) (hp : p ∈ body b) (h1 : ∀ a, p ≠ mid a)
    (h2 : ∀ a, p ≠ bay a) : p ∈ σ.shape := by
  refine ⟨hf hp, ?_⟩
  rintro (⟨a, -, he⟩ | ⟨a, -, he⟩)
  · exact h1 a he
  · exact h2 a he

/-- **The head enters a half emptied block of the body**, if no hole on its way is near and the body is
large. -/
theorem enter_leaf {c : ℕ} (hF : FillAt c) {σ : St} (h : Ok σ) (ht : Tidy σ)
    (hV : 14400 ≤ (Cores σ).ncard) (hc : Clear 4803 σ) {w : Cell} {al' : Set Cell}
    (hs : Step σ.al σ.r al' w) (hw : w ∈ σ.T) (hnf : ¬ Full σ w) :
    ∃ σ' : St, Ok σ' ∧ Tidy σ' ∧ Go (1600 * (c + 152 * (4800 + 1))) σ.shape σ'.shape ∧ σ'.al = al' ∧
      σ'.r = w := by
  have hmiss : miss σ w ≤ 1600 :=
    (Set.ncard_le_ncard Set.sdiff_subset ((blk_finite w).subset fun _ hp => hp.1)).trans (body_ncard_le w)
  obtain ⟨B, hBn, hB, hBd⟩ := pick h hV hmiss
  have hwh : w ∉ σ.hol := fun hr => hnf (h.hole w (Or.inl hr)).1
  have hws : w ∉ σ.stay := fun hr => hnf (h.hole w (Or.inr hr)).1
  have hBh : ∀ b ∈ B, b ∉ σ.hol := fun b hb hr => by
    have h1 := hc b hr (hB b hb).1.1
    have h2 := (hB b hb).2
    omega
  have hwno : ∀ p ∈ body w, ¬ ((∃ b ∈ σ.hol, p = mid b) ∨ ∃ b ∈ σ.stay, p = bay b) := by
    rintro p hp (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact hwh (blk_unique (mid_mem_body b).1 hp.1 ▸ hb)
    · exact hws (blk_unique (bay_mem_body b).1 hp.1 ▸ hb)
  have hth : ∀ b ∈ Cores σ, Thick σ.shape b := by
    intro b hb p hp
    by_contra hsp
    refine hp.2 ⟨hb.2 hp.1, ?_⟩
    rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · obtain rfl := blk_unique (mid_mem_body a).1 hp.1.1
      exact hsp (mid_mem_spots _)
    · obtain rfl := blk_unique (bay_mem_body a).1 hp.1.1
      exact hsp (bay_mem_spots _)
  have hrV : σ.r ∈ Cores σ := ⟨h.root, h.rootFull⟩
  have hrun := fill_all hF (V := Cores σ) (r := σ.r) (w := w) (δ := σ.H.dist σ.r)
    (fun b hb hd => ((h.reach b hb.1).dist_eq_zero_iff.1 hd).symm)
    (fun d b hb hd => by
      obtain ⟨b', h1, h2, h3⟩ := pred_full h hb hd
      exact ⟨b', h1, (h.edge _ _ h2).2.2, h3⟩)
    hrV hs.adj (fun hw' => hnf hw'.2) 4800 B σ.shape hth
    (fun b hb => mem_shape hb.2 (spot_mem_body (tri_mem_spots b)) (fun a he => mid_ne_tri a b he.symm)
      fun a he => by
        have h1 : 40 * b.1 + 12 = 40 * a.1 + 8 := congrArg Prod.fst he
        omega)
    (mem_shape h.rootFull (spot_mem_body (cue_mem_spots _)) (fun a he => mid_ne_cue a σ.r he.symm)
      fun a he => by
        have h1 : 40 * σ.r.1 + 32 = 40 * a.1 + 8 := congrArg Prod.fst he
        omega)
    (fun b hb => ⟨(hB b hb).1, (hB b hb).2, (hB b hb).1.2 (mid_mem_body b), by
      rintro (⟨a, ha, he⟩ | ⟨a, -, he⟩)
      · exact hBh b hb (mid_inj he ▸ ha)
      · exact mid_ne_bay _ _ he⟩)
    (by
      rw [hBn]
      unfold miss
      congr 1
      ext p
      exact and_congr_right fun hp => not_congr ⟨fun h1 => h1.1, fun h1 => ⟨h1, hwno p hp⟩⟩)
  let σ₂ : St := ⟨σ.al, σ.fil ∪ (body w \ σ.al), σ.hol ∪ (B : Set Cell), σ.stay, σ.T, σ.H, σ.r⟩
  have hsh : σ₂.shape = (σ.shape ∪ body w) \ {x | ∃ b ∈ B, x = mid b} := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun ⟨b, hb, he⟩ => h2 (Or.inl ⟨b, Or.inr hb, he⟩)⟩
      by_cases hp : p ∈ body w
      · exact Or.inr hp
      · refine Or.inl ⟨?_, fun h3 => h2 ?_⟩
        · rcases h1 with h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr h1
          · exact absurd h1.1 hp
        · exact h3.imp (fun ⟨b, hb, he⟩ => ⟨b, Or.inl hb, he⟩) id
    · rintro ⟨h1, h2⟩
      have h3 : ¬ ((∃ b ∈ σ.hol, p = mid b) ∨ ∃ b ∈ σ.stay, p = bay b) := by
        rcases h1 with h1 | h1
        · exact h1.2
        · exact hwno p h1
      refine ⟨?_, ?_⟩
      · rcases h1 with h1 | h1
        · exact h1.1.imp id Or.inl
        · by_cases hpa : p ∈ σ.al
          · exact Or.inl hpa
          · exact Or.inr (Or.inr ⟨h1, hpa⟩)
      · rintro (⟨b, hb | hb, he⟩ | h4)
        · exact h3 (Or.inl ⟨b, hb, he⟩)
        · exact h2 ⟨b, hb, he⟩
        · exact h3 (Or.inr h4)
  rw [← hsh] at hrun
  have hpar : ParRun (1600 * (c + 152 * (4800 + 1))) σ.shape σ₂.shape :=
    (hrun.mono (Nat.mul_le_mul_right _ (hBn.le.trans hmiss))).parRun
  have hfull : ∀ b, Full σ b → Full σ₂ b := fun b hb p hp => (hb hp).imp id Or.inl
  have hfw : Full σ₂ w := fun p hp => by
    by_cases hpa : p ∈ σ.al
    · exact Or.inl hpa
    · exact Or.inr (Or.inr ⟨hp, hpa⟩)
  have hfil : ∀ b, b ≠ w → (σ.fil ∪ (body w \ σ.al)) ∩ blk b = σ.fil ∩ blk b := by
    intro b hbw
    ext p
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact absurd (blk_unique h2 h1.1.1) hbw
    · exact fun h1 => ⟨Or.inl h1.1, h1.2⟩
  have hgap : ∀ a ∈ σ.hol, a ∈ σ.T → ∀ b ∈ B, 3 ≤ σ.H.dist b a := by
    intro a ha haT b hb
    have h1 := hc a ha haT
    have h2 := (hB b hb).2
    have hbT := (hB b hb).1.1
    have h3 := dist_tri (h.reach b hbT) ((h.reach b hbT).symm.trans (h.reach a haT))
    omega
  have hok : Ok σ₂ :=
    { fin := by
        refine (h.fin.union ((blk_finite w).subset fun p (hp : p ∈ body w) => hp.1)).subset ?_
        rintro p (h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1.1
      dis := by
        refine Set.disjoint_left.2 ?_
        rintro p h1 (h2 | h2)
        · exact Set.disjoint_left.1 h.dis h1 h2
        · exact h2.2 h1
      conn := (parRun_good hpar h.conn h.shape_finite).2
      alive := h.alive
      home := by
        rintro p (hp | hp)
        · obtain ⟨b, h1, h2⟩ := h.home p hp
          exact ⟨b, h1.imp id (Or.imp Or.inl id), h2⟩
        · exact ⟨w, Or.inl hw, hp.1.1⟩
      root := h.root
      edge := h.edge
      reach := h.reach
      acyc := h.acyc
      rootFull := hfull _ h.rootFull
      part := by
        intro b hb
        by_cases hbw : b = w
        · rw [hbw]; exact Or.inl hfw
        · rcases h.part b hb with h1 | ⟨a, m, y, j, h1, h2, h3, h4, h5⟩
          · exact Or.inl (hfull b h1)
          · refine Or.inr ⟨a, m, y, j, h1, hfull a h2, h3, h4, fun p hp => ?_⟩
            rw [← h5 p hp]
            have h6 := Set.ext_iff.1 (hfil b hbw) p
            exact ⟨fun h7 => (h6.1 ⟨h7, hp⟩).1, fun h7 => Or.inl h7⟩
      hole := by
        intro b hb
        by_cases hbB : b ∈ B
        · exact ⟨hfull b (hB b hbB).1.2, fun h1 => absurd (hB b hbB).1.1 h1⟩
        · have hb' : b ∈ σ.hol ∨ b ∈ σ.stay := hb.imp (fun h1 => h1.resolve_right hbB) id
          obtain ⟨h1, h2⟩ := h.hole b hb'
          refine ⟨hfull b h1, fun h3 => ?_⟩
          have hbw : b ≠ w := fun he => h3 (he ▸ hw)
          change (σ.al ∩ blk b).Nonempty ∧ (((σ.fil ∪ (body w \ σ.al)) ∩ blk b).ncard ≤ 1 ∨
            b ∈ σ.hol ∪ (B : Set Cell) ∧ b ∈ σ.stay ∧ ((σ.fil ∪ (body w \ σ.al)) ∩ blk b).ncard ≤ 2)
          rw [hfil b hbw]
          obtain ⟨h4, h5⟩ := h2 h3
          exact ⟨h4, h5.imp id fun h6 => ⟨Or.inl h6.1, h6.2⟩⟩
      gap := by
        rintro a (ha | ha) b (hb | hb) h1 h2 hne
        · exact h.gap a ha b hb h1 h2 hne
        · change 3 ≤ σ.H.dist a b
          rw [SimpleGraph.dist_comm]
          exact hgap a ha h1 b hb
        · exact hgap b hb h2 a ha
        · exact hBd a ha b hb hne
      att := h.att
      dead := by
        rintro g (hg | hg) hcg
        · exact h.dead g hg hcg
        · obtain ⟨b, h1, h2⟩ := hcg
          obtain rfl := blk_unique h1 hg.1.1
          exact absurd hg.1 h2 }
  obtain ⟨σ₃, a1, a2, a3, a4, a5, a6⟩ := hok.reroot hw hfw hs
  refine ⟨σ₃, a1, fun b hb hT => ht b (a5 ▸ hb) (a6 ▸ hT), ⟨_, 0, a2 ▸ hpar, ?_, by omega⟩, a3, a4⟩
  rw [a2, hsh, Nat.add_zero]
  refine Set.ncard_le_ncard ?_ (h.shape_finite.subset Set.inter_subset_left)
  rintro p ⟨⟨h1 | h1, -⟩, h2⟩
  · exact ⟨h1, h2⟩
  · obtain ⟨b, h3, h4⟩ := h2
    obtain rfl := blk_unique h3 h1.1
    exact absurd h1 h4

/-! ## The other cases -/

/-- `k` macro rounds: no hole on its way is nearer than `k` to the root. -/
theorem flow_many {K : ℕ} (hF : FlowAt K) {σ : St} (h : Ok σ) (hm : Mass 4788 σ) :
    ∀ k : ℕ, ∃ σ' : St, Next (k * K) σ σ' ∧ Clear k σ' := by
  intro k
  induction k with
  | zero => exact ⟨σ, Next.refl _ h, fun _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨σ₁, a1, a2⟩ := ih
    obtain ⟨σ₂, b1, b2, -⟩ := hF σ₁ σ₁.r a1.ok (hm.go h a1.go a1.al.le)
    exact ⟨σ₂, (a1.trans b1).mono (le_of_eq (by ring)), b2 k a2⟩

/-- **The head enters a block that is not in the body** (as in `enter` of TwoPlan.lean). -/
theorem join_enter {K : ℕ} (hF : FlowAt K) {σ : St} (h : Ok σ) (ht : Tidy σ) (hm : Mass 4788 σ)
    (hc : Clear 3 σ) {w : Cell} {al' : Set Cell} (hs : Step σ.al σ.r al' w) (hw : w ∉ σ.T) :
    ∃ σ' : St, Ok σ' ∧ Tidy σ' ∧
      Go (1600 * (K + K + K + 130) + (K + K + K + 152)) σ.shape σ'.shape ∧ σ'.al = al' ∧ σ'.r = w := by
  obtain ⟨σ₂, b1, b2, b3, b4, b5, b6, b7⟩ := joinStmt σ w h hc hs.adj hw
  have hst2 : ∀ b ∈ σ₂.stay, b ∈ σ₂.T → b = w := by
    intro b hb hT
    rw [b6] at hb
    rw [b7] at hT
    exact hT.resolve_right (ht b hb)
  have hm2 : Mass 4788 σ₂ := by
    unfold Mass at *
    rw [b2, b3]
    exact hm
  obtain ⟨σ₃, c1, c5, c6⟩ := fill_block hF w 1600 σ₂ b1 hm2 b5
    ((Set.ncard_le_ncard Set.sdiff_subset ((blk_finite w).subset fun p hp => hp.1)).trans
      (body_ncard_le w))
  obtain ⟨σ₄, d1, d2, d3, d4, d5, d6⟩ := c1.ok.reroot (c1.ok.edge _ _ c5.1).2.1 c6
    (by rw [c1.al, c1.r, b3, b4]; exact hs)
  have hg : Go (1600 * (K + K + K + 130)) σ.shape σ₄.shape := by rw [d2, ← b2]; exact c1.go
  have hst : ∀ b ∈ σ₄.stay, b ∈ σ₄.T → b = w := fun b hb hT =>
    hst2 b (c1.stay (d5 ▸ hb)) (c1.T (d6 ▸ hT))
  have hm4 : Mass 4788 σ₄ := hm.go h hg (by rw [d3]; exact hs.sub)
  obtain ⟨σ₅, e1, e5, -⟩ := flow_three hF w d1 hm4
  by_cases hw5 : w ∈ σ₅.stay
  · have hr5 : σ₅.r = w := e1.r.trans d4
    obtain ⟨σ₆, f1, f2, -, -⟩ := release e1.ok (hr5 ▸ e1.ok.root) hw5
      (fun a ha haT => by have := e5 a ha haT; rwa [hr5] at this)
    refine ⟨σ₆, f1.ok, fun b hb hT => ?_, ((hg.trans e1.go).trans f1.go).mono (by omega),
      by rw [f1.al, e1.al, d3], by rw [f1.r, hr5]⟩
    rw [f2] at hb
    exact hb.2 (hst b (e1.stay hb.1) (e1.T (f1.T hT)))
  · refine ⟨σ₅, e1.ok, fun b hb hT => ?_, (hg.trans e1.go).mono (by omega), by rw [e1.al, d3],
      e1.r.trans d4⟩
    exact hw5 (hst b (e1.stay hb) (e1.T hT) ▸ hb)

end Evt

open Evt

/-- **V**: the head enters a half emptied leaf in `O(1)` steps, if the body is large. -/
theorem eventStmt : EventStmt := by
  rintro ⟨K, hF⟩
  obtain ⟨c, hc⟩ := fillStmt
  have hc := hc c le_rfl
  refine ⟨4803 * K + (1600 * (K + K + K + 130) + (K + K + K + 152)) + 1600 * (c + 152 * (4800 + 1)),
    8000 * 14400, fun σ a w al' h ht hm hs _ _ _ => ?_⟩
  obtain ⟨σ₁, a1, a2⟩ := flow_many hF h (hm.mono (by norm_num)) 4803
  have ht1 := a1.tidy ht
  have hm1 := hm.go h a1.go a1.al.le
  have hs1 : Step σ₁.al σ₁.r al' w := by rw [a1.al, a1.r]; exact hs
  by_cases hw : w ∈ σ₁.T
  · by_cases hf : Full σ₁ w
    · obtain ⟨σ₂, b1, b2, b3, b4, b5, b6⟩ := a1.ok.reroot hw hf hs1
      refine ⟨σ₂, b1, fun b hb hT => ht1 b (b5 ▸ hb) (b6 ▸ hT), ?_, b3, b4⟩
      rw [b2]
      exact a1.go.mono (by omega)
    · obtain ⟨σ₂, b1, b2, b3, b4, b5⟩ := enter_leaf hc a1.ok ht1 (cores_many a1.ok hm1) a2 hs1 hw hf
      exact ⟨σ₂, b1, b2, (a1.go.trans b3).mono (by omega), b4, b5⟩
  · obtain ⟨σ₂, b1, b2, b3, b4, b5⟩ := join_enter hF a1.ok ht1 (hm1.mono (by norm_num))
      (fun b hb hT => le_trans (by norm_num) (a2 b hb hT)) hs1 hw
    exact ⟨σ₂, b1, b2, (a1.go.trans b3).mono (by omega), b4, b5⟩

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
