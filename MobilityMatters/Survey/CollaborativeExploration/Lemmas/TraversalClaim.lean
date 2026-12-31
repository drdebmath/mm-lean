module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.TraversalCertificate
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.TraversalRecurrence
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# A copy of the hard tree beside passive nodes (piece Q2)

Hub task #7528. The hard tree is an ADAPTATION of Bubeck, Coester, Rabani, arXiv 2211.05753v2, Sec. 3.6 (p. 11),
cited by [Cosson2025Asynchronous] v2 Thm 2.2 (p. 5): trees with unit edges in place of layered graphs, and
certificates (`LB`) in place of random inputs.

One level: a fork with two long edges; stage 1, small copies on both branches in turn; stage 2, `m` big copies, each on
a branch chosen by a coin; stage 3, the longer branch is dropped and the other one is filled up to `2m` big copies.

The passive nodes `O` with values `U` satisfy, relative to the copy at `a` with end value `B` and gain `Φ`:
(H1) `B + 2Φ ≤ U o + dist o a`, (H2) `U o ≤ dist o a + B`, (H3) `U o ≤ dist o o' + U o'`. (H2) is the upper bound asked
for in the ruling of 28 Dec: values inside the copy never fall below `B`, and distances from `o` grow below `a`.
`Ctx.descend` supplies (H1)-(H3) in stage 3, `Ctx.passive` in stages 1 and 2, where the other branch is passive too.

| Source | Lean | status |
|---|---|---|
| passive nodes beside a copy (own) | `Ctx` | definition |
| Claim(w): a copy of size `s` is worth `C s D` | `CopyBound` | definition |
| Claim(1), one edge | `copy_one` | PROVED |
| stage 1 | `Ctx.stage1` | PROVED |
| stage 2 and the choice of the branch | `Ctx.stage2` | PROVED |
| stage 3 | `Ctx.stage3` | PROVED |
| Claim(w) gives Claim(w+1) | `copy_succ` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-! ## Values on a layer with passive nodes -/

/-- The values `U` on the passive nodes `O`, and `f` elsewhere. -/
noncomputable def mix (O : Finset Node) (U f : Node → ℝ) (u : Node) : ℝ := if u ∈ O then U u else f u

theorem mix_of_mem {O : Finset Node} {U f : Node → ℝ} {u : Node} (h : u ∈ O) : mix O U f u = U u :=
  ite_eq_left h

theorem mix_of_not_mem {O : Finset Node} {U f : Node → ℝ} {u : Node} (h : u ∉ O) : mix O U f u = f u :=
  ite_eq_right h

/-- **Passive nodes** `O` with values `U` beside a copy at `a` with end value `B` and gain `Φ`; `w` is the width
left for the copy. -/
structure Ctx (W N w : ℕ) (a : Node) (O : Finset Node) (U : Node → ℝ) (B Φ : ℝ) : Prop where
  layO : IsLayer O
  len : ∀ o ∈ O, o.length ≤ N
  nd : ∀ o ∈ O, ¬ a <+: o
  nu : ∀ o ∈ O, ¬ o <+: a
  card : O.card + w ≤ W
  h1 : ∀ o ∈ O, B + 2 * Φ ≤ U o + (ndist o a : ℝ)
  h2 : ∀ o ∈ O, U o ≤ (ndist o a : ℝ) + B
  h3 : ∀ o ∈ O, ∀ o' ∈ O, U o ≤ (ndist o o' : ℝ) + U o'

/-- **Claim(w)** with constants `C`, `D`: a copy of size `s` at `a` has depth `s D` and is worth `C s D`. -/
def CopyBound (W N w : ℕ) (C : ℝ) (D : ℕ) : Prop :=
  ∀ (s : ℕ) (a : Node) (O : Finset Node) (U : Node → ℝ) (B : ℝ), 1 ≤ s →
    Ctx W N w a O U B (C * s * D) → a.length + s * D ≤ N →
    (∀ t : Node, t.length = s * D → LB W N ({a ++ t} ∪ O) (mix O U fun _ => B)) →
    LB W N ({a} ∪ O) (mix O U fun _ => B + C * s * D)

section
variable {W N w : ℕ} {a : Node} {O : Finset Node} {U : Node → ℝ} {B Φ : ℝ}

theorem Ctx.nu_below (h : Ctx W N w a O U B Φ) {u o : Node} (ho : o ∈ O) (hu : a <+: u) : ¬ o <+: u :=
  fun hou => (List.prefix_or_prefix_of_prefix hou hu).elim (h.nu o ho) (h.nd o ho)

theorem Ctx.not_mem (h : Ctx W N w a O U B Φ) {u : Node} (hu : a <+: u) : u ∉ O :=
  fun ho => h.nd u ho hu

theorem Ctx.dist_below (h : Ctx W N w a O U B Φ) {u o : Node} (ho : o ∈ O) (hu : a <+: u) :
    (ndist o a : ℝ) ≤ (ndist o u : ℝ) := by
  obtain ⟨t, rfl⟩ := hu
  rw [ndist_append o a t (h.nd o ho)]
  exact_mod_cast Nat.le_add_right _ _

/-- One step below `a`, the passive nodes staying where they are. -/
theorem Ctx.step (h : Ctx W N w a O U B Φ) (S S' : Finset Node) (f f' : Node → ℝ)
    (hS : ∀ u ∈ S, a <+: u) (hS' : ∀ v ∈ S', a <+: v) (lay' : IsLayer S') (ne : S'.Nonempty)
    (ge : LayerGe S S') (len : ∀ v ∈ S', v.length ≤ N) (card : S'.card + O.card ≤ W)
    (ff : ∀ u ∈ S, ∀ v ∈ S', f u ≤ (ndist u v : ℝ) + f' v)
    (up : ∀ u ∈ S, f u ≤ B + 2 * Φ) (lo : ∀ v ∈ S', B ≤ f' v)
    (next : LB W N (S' ∪ O) (mix O U f')) : LB W N (S ∪ O) (mix O U f) := by
  refine LB.step (S ∪ O) (S' ∪ O) _ _ ((Finset.card_union_le _ _).trans card) ?_ ?_
    (ne.mono Finset.subset_union_left) ?_ ?_ next
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact len v hv
    · exact h.len v hv
  · intro u hu v hv huv
    rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
    · exact lay' u hu v hv huv
    · exact absurd ((hS' u hu).trans huv) (h.nd v hv)
    · exact absurd huv (h.nu_below hu (hS' v hv))
    · exact h.layO u hu v hv huv
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨u, hu, huv⟩ := ge v hv
      exact ⟨u, Finset.mem_union_left _ hu, huv⟩
    · exact ⟨v, Finset.mem_union_right _ hv, List.prefix_rfl⟩
  · intro u hu v hv
    rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
    · rw [mix_of_not_mem (h.not_mem (hS u hu)), mix_of_not_mem (h.not_mem (hS' v hv))]
      exact ff u hu v hv
    · rw [mix_of_not_mem (h.not_mem (hS u hu)), mix_of_mem hv, ndist_comm]
      linarith [up u hu, h.h1 v hv, h.dist_below hv (hS u hu)]
    · rw [mix_of_mem hu, mix_of_not_mem (h.not_mem (hS' v hv))]
      linarith [h.h2 u hu, lo v hv, h.dist_below hu (hS' v hv)]
    · rw [mix_of_mem hu, mix_of_mem hv]
      exact h.h3 u hu v hv

/-- The conditions pass to a copy that starts further down. -/
theorem Ctx.descend {w' : ℕ} (h : Ctx W N w' a O U B Φ) (hw : w ≤ w') (t : Node) {B' Φ' : ℝ}
    (hB : B ≤ B') (hΦ : B' + 2 * Φ' ≤ B + 2 * Φ) : Ctx W N w (a ++ t) O U B' Φ' where
  layO := h.layO
  len := h.len
  nd o ho hp := h.nd o ho ((List.prefix_append a t).trans hp)
  nu o ho := h.nu_below ho (List.prefix_append a t)
  card := by have := h.card; omega
  h1 o ho := by linarith [h.h1 o ho, h.dist_below ho (List.prefix_append a t)]
  h2 o ho := by linarith [h.h2 o ho, h.dist_below ho (List.prefix_append a t)]
  h3 := h.h3

end

theorem isLayer_singleton (b : Node) : IsLayer {b} := by
  intro u hu v hv _
  rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv]

/-- **Claim(1)**: a copy of size `s` is a path of length `s`. -/
theorem copy_one (W N : ℕ) : CopyBound W N 1 1 1 := by
  intro s a O U B _ h hN next
  have hlen : (List.replicate s 0 : Node).length = s := List.length_replicate
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  refine h.step {a} {a ++ List.replicate s 0} _ _ ?_ ?_ (isLayer_singleton _) (Finset.singleton_nonempty _)
    ?_ ?_ ?_ ?_ ?_ ?_ (next _ (by rw [hlen, mul_one]))
  · intro u hu; rw [Finset.mem_singleton.1 hu]
  · intro v hv; rw [Finset.mem_singleton.1 hv]; exact List.prefix_append _ _
  · intro v hv
    exact ⟨a, Finset.mem_singleton_self a, by rw [Finset.mem_singleton.1 hv]; exact List.prefix_append _ _⟩
  · intro v hv
    rw [Finset.mem_singleton.1 hv, List.length_append, hlen]
    omega
  · have := h.card
    rw [Finset.card_singleton]
    omega
  · intro u hu v hv
    rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv, ndist_self_append, hlen]
    push_cast
    linarith
  · intro u _
    push_cast
    linarith
  · intro v _
    exact le_rfl

/-! ## Two branches -/

theorem fork_not_prefix (a p p' : Node) {i j : ℕ} (hij : i ≠ j) : ¬ (a ++ i :: p) <+: (a ++ j :: p') := by
  intro h
  rw [List.prefix_append_right_inj, List.cons_prefix_cons] at h
  exact hij h.1

theorem fork_ne (a p p' : Node) {i j : ℕ} (hij : i ≠ j) : a ++ i :: p ≠ a ++ j :: p' := fun h =>
  fork_not_prefix a p p' hij (h ▸ List.prefix_rfl)

/-- A certificate for the layer `{l, r} ∪ O` with the values `x` at `l` and `y` at `r`. -/
def Two (W N : ℕ) (O : Finset Node) (U : Node → ℝ) (l r : Node) (x y : ℝ) : Prop :=
  LB W N ({l} ∪ insert r O) (mix (insert r O) (mix O U fun _ => y) fun _ => x)

section
variable {W N w : ℕ} {a : Node} {O : Finset Node} {U : Node → ℝ} {B Φ C : ℝ} {D : ℕ}

theorem Two.symm {l r : Node} {x y : ℝ} (hlr : l ≠ r) (hl : l ∉ O) (hr : r ∉ O)
    (H : Two W N O U l r x y) : Two W N O U r l y x := by
  have hL : ({r} ∪ insert l O : Finset Node) = {l} ∪ insert r O := by
    ext u
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  unfold Two at H ⊢
  rw [hL]
  refine H.mono _ fun u hu => le_of_eq ?_
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hu
  rcases hu with hu | hu | hu
  · rw [hu]; simp [mix, hl, hlr]
  · rw [hu]; simp [mix, hr, hlr.symm]
  · simp [mix, hu]

theorem two_const {l r : Node} {v : ℝ} :
    Two W N O U l r v v ↔ LB W N ({l, r} ∪ O) (mix O U fun _ => v) := by
  have hL : ({l} ∪ insert r O : Finset Node) = {l, r} ∪ O := by
    ext u
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hV : (mix (insert r O) (mix O U fun _ => v) fun _ => v) = mix O U fun _ => v := by
    funext u
    unfold mix
    by_cases h1 : u ∈ insert r O
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (Finset.mem_insert_of_mem h2)]
  unfold Two
  rw [hL, hV]

theorem Two.coin {l r : Node} {x y x₁ y₁ x₂ y₂ : ℝ} (hx : x ≤ (x₁ + x₂) / 2) (hy : y ≤ (y₁ + y₂) / 2)
    (H₁ : Two W N O U l r x₁ y₁) (H₂ : Two W N O U l r x₂ y₂) : Two W N O U l r x y := by
  refine LB.coin _ _ _ _ (fun u _ => ?_) H₁ H₂
  simp only [mix]
  split_ifs <;> linarith

/-- The other branch `a ++ j :: p'`, with value `y`, joins the passive nodes. -/
theorem Ctx.passive (h : Ctx W N (w + 1) a O U B Φ) {i j : ℕ} (hij : i ≠ j) (p p' : Node) {y z Φ' : ℝ}
    (hr : (a ++ j :: p').length ≤ N) (hBz : B ≤ z) (hz : z + 2 * Φ' ≤ B + 2 * Φ)
    (hBy : B ≤ y) (hy : y ≤ B + 2 * Φ) (hzy : z + 2 * Φ' ≤ y + (p.length + p'.length + 2))
    (hyz : y ≤ (p.length + p'.length + 2) + z) :
    Ctx W N w (a ++ i :: p) (insert (a ++ j :: p') O) (mix O U fun _ => y) z Φ' := by
  have hal : a <+: a ++ i :: p := List.prefix_append _ _
  have har : a <+: a ++ j :: p' := List.prefix_append _ _
  have hrO : mix O U (fun _ => y) (a ++ j :: p') = y := mix_of_not_mem (h.not_mem har)
  have hd : (ndist (a ++ j :: p') (a ++ i :: p) : ℝ) = p.length + p'.length + 2 := by
    rw [ndist_fork a p' p hij.symm]; push_cast; ring
  constructor
  · intro u hu v hv huv
    rcases Finset.mem_insert.1 hu with hu | hu <;> rcases Finset.mem_insert.1 hv with hv | hv
    · rw [hu, hv]
    · rw [hu] at huv
      exact absurd (har.trans huv) (h.nd v hv)
    · rw [hv] at huv
      exact absurd huv (h.nu_below hu har)
    · exact h.layO u hu v hv huv
  · intro o ho
    rcases Finset.mem_insert.1 ho with ho | ho
    · rw [ho]; exact hr
    · exact h.len o ho
  · intro o ho hp
    rcases Finset.mem_insert.1 ho with ho | ho
    · rw [ho] at hp; exact fork_not_prefix a p p' hij hp
    · exact h.nd o ho (hal.trans hp)
  · intro o ho hp
    rcases Finset.mem_insert.1 ho with ho | ho
    · rw [ho] at hp; exact fork_not_prefix a p' p hij.symm hp
    · exact h.nu_below ho hal hp
  · have h1 := h.card
    have h2 := Finset.card_insert_le (a ++ j :: p') O
    omega
  · intro o ho
    rcases Finset.mem_insert.1 ho with ho | ho
    · rw [ho, hrO, hd]; exact hzy
    · rw [mix_of_mem ho]; linarith [h.h1 o ho, h.dist_below ho hal]
  · intro o ho
    rcases Finset.mem_insert.1 ho with ho | ho
    · rw [ho, hrO, hd]; exact hyz
    · rw [mix_of_mem ho]; linarith [h.h2 o ho, h.dist_below ho hal]
  · intro o ho o' ho'
    rcases Finset.mem_insert.1 ho with ho | ho <;> rcases Finset.mem_insert.1 ho' with ho' | ho'
    · rw [ho, ho', ndist_self, Nat.cast_zero, zero_add]
    · rw [ho, hrO, mix_of_mem ho', ndist_comm]
      linarith [h.h1 o' ho', h.dist_below ho' har]
    · rw [ho', hrO, mix_of_mem ho]
      linarith [h.h2 o ho, h.dist_below ho har]
    · rw [mix_of_mem ho, mix_of_mem ho']; exact h.h3 o ho o' ho'

/-- A copy of size `k` on the first branch. -/
theorem Ctx.copyLeft (h : Ctx W N (w + 1) a O U B Φ) (hc : CopyBound W N w C D) {i j : ℕ} (hij : i ≠ j)
    (p p' : Node) {k : ℕ} (hk : 1 ≤ k) {y z : ℝ}
    (hr : (a ++ j :: p').length ≤ N) (hl : (a ++ i :: p).length + k * D ≤ N) (hBz : B ≤ z)
    (hz : z + 2 * (C * k * D) ≤ B + 2 * Φ) (hBy : B ≤ y) (hy : y ≤ B + 2 * Φ)
    (hzy : z + 2 * (C * k * D) ≤ y + (p.length + p'.length + 2)) (hyz : y ≤ (p.length + p'.length + 2) + z)
    (next : ∀ t : Node, t.length = k * D → Two W N O U (a ++ i :: (p ++ t)) (a ++ j :: p') z y) :
    Two W N O U (a ++ i :: p) (a ++ j :: p') (z + C * k * D) y := by
  refine hc k _ _ _ z hk (h.passive hij p p' hr hBz hz hBy hy hzy hyz) hl fun t ht => ?_
  have h1 := next t ht
  rw [show (a ++ i :: p) ++ t = a ++ i :: (p ++ t) by rw [List.append_assoc, List.cons_append]]
  exact h1

/-- A copy of size `k` on the second branch. -/
theorem Ctx.copyRight (h : Ctx W N (w + 1) a O U B Φ) (hc : CopyBound W N w C D) {i j : ℕ} (hij : i ≠ j)
    (p p' : Node) {k : ℕ} (hk : 1 ≤ k) {y z : ℝ}
    (hl : (a ++ i :: p).length ≤ N) (hr : (a ++ j :: p').length + k * D ≤ N) (hBz : B ≤ z)
    (hz : z + 2 * (C * k * D) ≤ B + 2 * Φ) (hBy : B ≤ y) (hy : y ≤ B + 2 * Φ)
    (hzy : z + 2 * (C * k * D) ≤ y + (p.length + p'.length + 2)) (hyz : y ≤ (p.length + p'.length + 2) + z)
    (next : ∀ t : Node, t.length = k * D → Two W N O U (a ++ i :: p) (a ++ j :: (p' ++ t)) y z) :
    Two W N O U (a ++ i :: p) (a ++ j :: p') y (z + C * k * D) := by
  have hO : ∀ (n : ℕ) (q : Node), a ++ n :: q ∉ O := fun n q => h.not_mem (List.prefix_append _ _)
  refine Two.symm (fork_ne a p' p hij.symm) (hO _ _) (hO _ _) ?_
  refine h.copyLeft hc hij.symm p' p hk hl hr hBz hz hBy hy (by linarith) (by linarith) fun t ht => ?_
  exact Two.symm (fork_ne a p (p' ++ t) hij) (hO _ _) (hO _ _) (next t ht)

/-- **Stage 1**: `k` rounds, each one small copy on both branches. -/
theorem Ctx.stage1 (h : Ctx W N (w + 1) a O U B Φ) (hc : CopyBound W N w C D) {i j : ℕ} (hij : i ≠ j)
    {s : ℕ} (hs : 1 ≤ s) (hg : 0 ≤ C * s * D) {F : ℝ} (hF : B ≤ F) (k : ℕ) :
    ∀ p p' : Node, p'.length = p.length → C * s * D ≤ p.length + 1 →
      a.length + p.length + 1 + k * (s * D) ≤ N → F + (k + 1) * (C * s * D) ≤ B + 2 * Φ →
      (∀ q q' : Node, q.length = p.length + k * (s * D) → q'.length = p.length + k * (s * D) →
        Two W N O U (a ++ i :: q) (a ++ j :: q') F F) →
      Two W N O U (a ++ i :: p) (a ++ j :: p') (F + k * (C * s * D)) (F + k * (C * s * D)) := by
  induction k with
  | zero =>
    intro p p' hpp _ _ _ next
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact next p p' (by omega) (by omega)
  | succ k ih =>
    intro p p' hpp hlong hN hup next
    have hkk : (k + 1) * (s * D) = k * (s * D) + s * D := by ring
    have hpp' : (p'.length : ℝ) = p.length := by rw [hpp]
    have hk0 : 0 ≤ (k : ℝ) * (C * s * D) := mul_nonneg (Nat.cast_nonneg k) hg
    push_cast at hup
    have hup' : F + k * (C * s * D) + 2 * (C * s * D) ≤ B + 2 * Φ := by linarith
    have hval : F + ((k + 1 : ℕ) : ℝ) * (C * s * D) = F + k * (C * s * D) + C * s * D := by
      push_cast; ring
    rw [hval]
    refine h.copyLeft hc hij p p' hs ?_ ?_ (by linarith) hup' (by linarith) (by linarith)
      (by rw [hpp']; linarith) (by rw [hpp']; linarith) fun t ht => ?_
    · simp only [List.length_append, List.length_cons]; omega
    · simp only [List.length_append, List.length_cons]; omega
    have ht0 : (0 : ℝ) ≤ t.length := Nat.cast_nonneg _
    have hpt : ((p ++ t).length : ℝ) = p.length + t.length := by
      rw [List.length_append]; push_cast; ring
    refine h.copyRight hc hij (p ++ t) p' hs ?_ ?_ (by linarith) hup' (by linarith) (by linarith)
      (by rw [hpp', hpt]; linarith) (by rw [hpp', hpt]; linarith) fun t' ht' => ?_
    · simp only [List.length_append, List.length_cons]; omega
    · simp only [List.length_append, List.length_cons]; omega
    refine ih (p ++ t) (p' ++ t') ?_ (by rw [hpt]; linarith) ?_ (by linarith) fun q q' hq hq' => ?_
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
    · simp only [List.length_append] at hq hq'
      exact next q q' (by omega) (by omega)

/-- **Stage 3**: `k` big copies on one branch. -/
theorem Ctx.stage3 (h : Ctx W N (w + 1) a O U B Φ) (hc : CopyBound W N w C D) {K : ℕ} (hK : 1 ≤ K)
    (hg : 0 ≤ C * K * D) {T : ℕ} (hT : a.length + T ≤ N)
    (fin : ∀ t : Node, t.length = T → LB W N ({a ++ t} ∪ O) (mix O U fun _ => B)) (k : ℕ) :
    ∀ q : Node, q.length + k * (K * D) = T → (k + 1) * (C * K * D) ≤ 2 * Φ →
      LB W N ({a ++ q} ∪ O) (mix O U fun _ => B + k * (C * K * D)) := by
  induction k with
  | zero =>
    intro q hq _
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact fin q (by omega)
  | succ k ih =>
    intro q hq hup
    have hkk : (k + 1) * (K * D) = k * (K * D) + K * D := by ring
    have hk0 : 0 ≤ (k : ℝ) * (C * K * D) := mul_nonneg (Nat.cast_nonneg k) hg
    push_cast at hup
    have hval : B + ((k + 1 : ℕ) : ℝ) * (C * K * D) = B + k * (C * K * D) + C * K * D := by
      push_cast; ring
    rw [hval]
    refine hc K (a ++ q) O U (B + k * (C * K * D)) hK
      (h.descend (Nat.le_succ w) q (by linarith) (by linarith)) ?_ fun t ht => ?_
    · rw [List.length_append]; omega
    · rw [List.append_assoc]
      refine ih (q ++ t) ?_ (by linarith)
      rw [List.length_append]; omega

/-- One of the two branches is dropped. -/
theorem Ctx.drop (h : Ctx W N (w + 1) a O U B Φ) {l r b : Node} (hl : a <+: l) (hr : a <+: r)
    (hb : b = l ∨ b = r) {v : ℝ} (hBv : B ≤ v) (hv : v ≤ B + 2 * Φ) (hN : b.length ≤ N)
    (next : LB W N ({b} ∪ O) (mix O U fun _ => v)) : Two W N O U l r v v := by
  have hbm : b ∈ ({l, r} : Finset Node) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; exact hb
  have hS : ∀ u ∈ ({l, r} : Finset Node), a <+: u := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu <;> rw [hu] <;> assumption
  refine two_const.2 (h.step {l, r} {b} _ _ hS ?_ (isLayer_singleton b) (Finset.singleton_nonempty b)
    ?_ ?_ ?_ ?_ (fun _ _ => hv) (fun _ _ => hBv) next)
  · intro u hu; rw [Finset.mem_singleton.1 hu]; exact hS b hbm
  · intro u hu; exact ⟨b, hbm, by rw [Finset.mem_singleton.1 hu]⟩
  · intro u hu; rw [Finset.mem_singleton.1 hu]; exact hN
  · have := h.card
    rw [Finset.card_singleton]; omega
  · intro u _ v' _
    have : (0 : ℝ) ≤ ndist u v' := Nat.cast_nonneg _
    linarith

/-- **Stages 2 and 3**: `c` coins are left, `n₁` and `n₂` big copies are done on the two branches. -/
theorem Ctx.stage2 (h : Ctx W N (w + 1) a O U B Φ) (hc : CopyBound W N w C D) {i j : ℕ} (hij : i ≠ j)
    {K : ℕ} (hK : 1 ≤ K) (hg : 0 ≤ C * K * D) {m ℓ : ℕ} (hm : 1 ≤ m) (hlong : C * K * D ≤ ℓ + 1)
    (hΦ : 3 * m * (C * K * D) ≤ Φ) (hN : a.length + (ℓ + 1 + 2 * m * (K * D)) ≤ N)
    (fin : ∀ t : Node, t.length = ℓ + 1 + 2 * m * (K * D) →
      LB W N ({a ++ t} ∪ O) (mix O U fun _ => B)) (c : ℕ) :
    ∀ (n₁ n₂ : ℕ) (p p' : Node), n₁ + n₂ + c = m → p.length = ℓ + n₁ * (K * D) →
      p'.length = ℓ + n₂ * (K * D) →
      Two W N O U (a ++ i :: p) (a ++ j :: p')
        (B + C * K * D * ((c + 3 * m + eabs c ((n₁ : ℝ) - n₂)) / 2))
        (B + C * K * D * ((c + 3 * m + eabs c ((n₁ : ℝ) - n₂)) / 2)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hGm : C * K * D * 1 ≤ C * K * D * m := mul_le_mul_of_nonneg_left hm' hg
  -- a branch with `n ≤ 2m` big copies stays within the depth
  have hdepth : ∀ n : ℕ, n ≤ 2 * m → n * (K * D) ≤ 2 * m * (K * D) := fun n hn => Nat.mul_le_mul_right _ hn
  induction c with
  | zero =>
    intro n₁ n₂ p p' hn hp hp'
    have hn' : (n₁ : ℝ) + n₂ = m := by exact_mod_cast hn
    have key : ∀ (n n' : ℕ) (b : Node) (x : ℕ), n + n' = m → n ≤ n' → b.length = ℓ + n * (K * D) →
        (a ++ x :: b = a ++ i :: p ∨ a ++ x :: b = a ++ j :: p') →
        Two W N O U (a ++ i :: p) (a ++ j :: p') (B + ((2 * m - n : ℕ) : ℝ) * (C * K * D))
          (B + ((2 * m - n : ℕ) : ℝ) * (C * K * D)) := by
      intro n n' b x hnn _ hb hor
      have hsplit : 2 * m * (K * D) = n * (K * D) + (2 * m - n) * (K * D) := by
        rw [← Nat.add_mul]; congr 1; omega
      have hle : ((2 * m - n : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast Nat.sub_le (2 * m) n
      have h1 : ((2 * m - n : ℕ) : ℝ) * (C * K * D) ≤ 2 * m * (C * K * D) :=
        mul_le_mul_of_nonneg_right hle hg
      have h0 : 0 ≤ ((2 * m - n : ℕ) : ℝ) * (C * K * D) := mul_nonneg (Nat.cast_nonneg _) hg
      refine h.drop (List.prefix_append _ _) (List.prefix_append _ _) hor (by linarith) (by linarith) ?_ ?_
      · simp only [List.length_append, List.length_cons]; omega
      · refine h.stage3 hc hK hg hN fin (2 * m - n) (x :: b) ?_ (by linarith)
        rw [List.length_cons]; omega
    rcases le_total n₁ n₂ with hle | hle
    · have hle' : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast hle
      have hval : B + C * K * D * (((0 : ℕ) + 3 * m + eabs 0 ((n₁ : ℝ) - n₂)) / 2)
          = B + ((2 * m - n₁ : ℕ) : ℝ) * (C * K * D) := by
        rw [eabs_zero, abs_of_nonpos (by linarith), Nat.cast_sub (by omega), ← hn']
        push_cast; rw [← hn']; ring
      rw [hval]
      exact key n₁ n₂ p i (by omega) hle hp (Or.inl rfl)
    · have hle' : (n₂ : ℝ) ≤ n₁ := by exact_mod_cast hle
      have hval : B + C * K * D * (((0 : ℕ) + 3 * m + eabs 0 ((n₁ : ℝ) - n₂)) / 2)
          = B + ((2 * m - n₂ : ℕ) : ℝ) * (C * K * D) := by
        rw [eabs_zero, abs_of_nonneg (by linarith), Nat.cast_sub (by omega), ← hn']
        push_cast; rw [← hn']; ring
      rw [hval]
      exact key n₂ n₁ p' j (by omega) hle hp' (Or.inr rfl)
  | succ c ih =>
    intro n₁ n₂ p p' hn hp hp'
    have hn' : (n₁ : ℝ) + n₂ + (c + 1) = m := by exact_mod_cast hn
    have hn1 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
    have hn2 : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hpl : (ℓ : ℝ) ≤ p.length := by exact_mod_cast (by omega : ℓ ≤ p.length)
    have hpl' : (ℓ : ℝ) ≤ p'.length := by exact_mod_cast (by omega : ℓ ≤ p'.length)
    have hk1 : (n₁ + 1) * (K * D) = n₁ * (K * D) + K * D := by ring
    have hk2 : (n₂ + 1) * (K * D) = n₂ * (K * D) + K * D := by ring
    have hd1 := hdepth (n₁ + 1) (by omega)
    have hd2 := hdepth (n₂ + 1) (by omega)
    -- bounds for the values after the coin
    have bound : ∀ d : ℝ, |d| ≤ n₁ + n₂ + 1 →
        0 ≤ C * K * D * ((c + 3 * m + eabs c d) / 2) ∧
        C * K * D * ((c + 3 * m + eabs c d) / 2) + 2 * (C * K * D) ≤ 2 * Φ := by
      intro d hd
      have e0 := eabs_nonneg c d
      have e1 := eabs_le c d
      have h1 : C * K * D * ((c + 3 * m + eabs c d) / 2) ≤ C * K * D * (5 / 2 * m) :=
        mul_le_mul_of_nonneg_left (by linarith) hg
      exact ⟨mul_nonneg hg (by linarith), by linarith⟩
    have d1 : ((n₁ + 1 : ℕ) : ℝ) - n₂ = (n₁ : ℝ) - n₂ + 1 := by push_cast; ring
    have d2 : (n₁ : ℝ) - ((n₂ + 1 : ℕ) : ℝ) = (n₁ : ℝ) - n₂ - 1 := by push_cast; ring
    obtain ⟨b1, b2⟩ := bound ((n₁ : ℝ) - n₂ + 1) (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain ⟨b3, b4⟩ := bound ((n₁ : ℝ) - n₂ - 1) (abs_le.2 ⟨by linarith, by linarith⟩)
    have next1 := fun t : Node => ih (n₁ + 1) n₂ (p ++ t) p' (by omega)
    have next2 := fun t : Node => ih n₁ (n₂ + 1) p (p' ++ t) (by omega)
    rw [d1] at next1
    rw [d2] at next2
    rw [eabs_succ]
    generalize eabs c ((n₁ : ℝ) - n₂ + 1) = e₁ at *
    generalize eabs c ((n₁ : ℝ) - n₂ - 1) = e₂ at *
    have hpN : (a ++ i :: p).length + K * D ≤ N := by
      simp only [List.length_append, List.length_cons]; omega
    have hpN' : (a ++ j :: p').length + K * D ≤ N := by
      simp only [List.length_append, List.length_cons]; omega
    refine Two.coin (x₁ := B + C * K * D * ((c + 3 * m + e₁) / 2) + C * K * D)
      (y₁ := B + C * K * D * ((c + 3 * m + e₁) / 2))
      (x₂ := B + C * K * D * ((c + 3 * m + e₂) / 2))
      (y₂ := B + C * K * D * ((c + 3 * m + e₂) / 2) + C * K * D)
      (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring)) ?_ ?_
    · refine h.copyLeft hc hij p p' hK (by omega) hpN (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) fun t ht => ?_
      exact next1 t (by rw [List.length_append]; omega) hp'
    · refine h.copyRight hc hij p p' hK (by omega) hpN' (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) fun t ht => ?_
      exact next2 t hp (by rw [List.length_append]; omega)

end

/-! ## One more level -/

/-- **Claim(w) gives Claim(w+1)**, for a branch edge `e ≥ C D` and `m ≥ C`. -/
theorem copy_succ {W N w : ℕ} {C C' : ℝ} {D D' m e : ℕ} (hw : 1 ≤ w) (hc : CopyBound W N w C D)
    (hC : 0 ≤ C) (hm : 1 ≤ m) (hCm : C ≤ m) (he : 1 ≤ e) (hCe : C * D ≤ e)
    (hD' : D' = e + 3 * m * m * D) (hC' : C' * D' = C * D * m * (3 * m + eabs m 0 / 2)) :
    CopyBound W N (w + 1) C' D' := by
  intro s a O U B hs h hN fin
  obtain ⟨E, hE⟩ : ∃ E, e * s = E + 1 :=
    ⟨e * s - 1, by have := Nat.mul_pos he hs; omega⟩
  have hE' : (e : ℝ) * s = E + 1 := by exact_mod_cast hE
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK : 1 ≤ m * s := Nat.mul_pos hm hs
  have hg : 0 ≤ C * s * D := mul_nonneg (mul_nonneg hC hs0) hD0
  have hGg : C * ((m * s : ℕ) : ℝ) * D = m * (C * s * D) := by push_cast; ring
  have hG : 0 ≤ C * ((m * s : ℕ) : ℝ) * D := by rw [hGg]; exact mul_nonneg (by linarith) hg
  have hgG : 1 * (C * s * D) ≤ m * (C * s * D) := mul_le_mul_of_nonneg_right hm' hg
  have hGm : C * ((m * s : ℕ) : ℝ) * D * 1 ≤ C * ((m * s : ℕ) : ℝ) * D * m :=
    mul_le_mul_of_nonneg_left hm' hG
  have h00 : ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by rw [sub_self]
  have hΦeq : C' * s * D' = C * ((m * s : ℕ) : ℝ) * D * (3 * m + eabs m 0 / 2) := by
    calc C' * s * D' = s * (C' * D') := by ring
      _ = _ := by rw [hC']; push_cast; ring
  have he0 : 0 ≤ C * ((m * s : ℕ) : ℝ) * D * eabs m 0 := mul_nonneg hG (eabs_nonneg m 0)
  have hΦ3 : 3 * m * (C * ((m * s : ℕ) : ℝ) * D) ≤ C' * s * D' := by rw [hΦeq]; linarith
  have hsD : s * D' = E + 1 + m * m * (s * D) + 2 * m * (m * s * D) := by
    rw [← hE, hD']; ring
  have hF : B + C' * s * D' = B + C * ((m * s : ℕ) : ℝ) * D *
      ((m + 3 * m + eabs m (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))) / 2) + ((m * m : ℕ) : ℝ) * (C * s * D) := by
    rw [hΦeq, h00]; push_cast; ring
  have hes : C * s * D ≤ (E : ℝ) + 1 := by
    rw [← hE']
    calc C * s * D = C * D * s := by ring
      _ ≤ e * s := mul_le_mul_of_nonneg_right hCe hs0
  have hrep : (List.replicate E 0 : Node).length = E := List.length_replicate
  have h01 : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
  have hbelow : ∀ v ∈ ({a ++ 0 :: List.replicate E 0, a ++ 1 :: List.replicate E 0} : Finset Node),
      a <+: v ∧ v.length = a.length + (E + 1) := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv <;> rw [hv, List.length_append, List.length_cons, hrep] <;>
      exact ⟨List.prefix_append _ _, rfl⟩
  refine h.step {a} {a ++ 0 :: List.replicate E 0, a ++ 1 :: List.replicate E 0} _
    (fun _ => B + C' * s * D') ?_ (fun v hv => (hbelow v hv).1) ?_ (Finset.insert_nonempty _ _) ?_ ?_ ?_ ?_ ?_ ?_
    (two_const.1 ?_)
  · intro u hu; rw [Finset.mem_singleton.1 hu]
  · intro u hu v hv huv
    rw [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv ⊢
    · exact absurd huv (fork_not_prefix a _ _ h01)
    · exact absurd huv (fork_not_prefix a _ _ h01.symm)
  · intro v hv; exact ⟨a, Finset.mem_singleton_self a, (hbelow v hv).1⟩
  · intro v hv; rw [(hbelow v hv).2]; omega
  · have h1 := h.card
    have h2 := Finset.card_insert_le (a ++ 0 :: List.replicate E 0) {a ++ 1 :: List.replicate E 0}
    rw [Finset.card_singleton] at h2
    omega
  · intro u _ v _
    have : (0 : ℝ) ≤ ndist u v := Nat.cast_nonneg _
    linarith
  · intro u _; linarith
  · intro v _; linarith
  · have hval0 : 0 ≤ C * ((m * s : ℕ) : ℝ) * D *
        ((m + 3 * m + eabs m (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))) / 2) :=
      mul_nonneg hG (by rw [h00]; linarith [eabs_nonneg m 0])
    have hup : B + C * ((m * s : ℕ) : ℝ) * D *
        ((m + 3 * m + eabs m (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))) / 2)
        + (((m * m : ℕ) : ℝ) + 1) * (C * s * D) ≤ B + 2 * (C' * s * D') := by linarith
    rw [hF]
    refine h.stage1 hc h01 hs hg (by linarith) (m * m) _ _ rfl (by rw [hrep]; exact hes)
      (by rw [hrep]; omega) hup fun q q' hq hq' => ?_
    rw [hrep] at hq hq'
    refine h.stage2 hc h01 hK hG (ℓ := E + m * m * (s * D)) hm ?_ hΦ3 (by omega)
      (fun t ht => fin t (by omega)) m 0 0 q q' (by omega) (by omega) (by omega)
    have h1 : C * (m * (s * D)) ≤ m * (m * (s * D)) :=
      mul_le_mul_of_nonneg_right hCm (mul_nonneg (by linarith) (mul_nonneg hs0 hD0))
    have h2 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    push_cast
    linarith

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
