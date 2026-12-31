module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourPush

@[expose] public section

/-!
# Two colours and the exact goal: the middle particle follows onto a node that an end has left

Hub task #7412 (continues #7404). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
`Walks P` (`TwoColourExact.lean`): a particle that sees nobody and no boundary expands; `δ` is the local
direction in which it does. A *push*: a particle expands toward a node on which a living particle stands.
`Near u y`: `y` is at most two hops from `u`. `Seen y`: somebody has stood on `y`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: a lone particle must come back before its second new node | `twoColourFollow_lone` | PROVED (CONDITIONAL: the lone particle walks in direction `δ`; `P` solves the two worlds, which are admitted and have both holes at least `R` from the boundary; the same state, with no decision pending, is reached in both; no particle and no boundary within two hops on the way). Every start, every number of colours |
| not in the source: the first expansion of the middle particle, both cases | `twoColourFollow_first` | PROVED (CONDITIONAL: walker with direction `δ`; `P` solves every admitted world; straight start; the ends have opposite frames). Every number of colours |
| not in the source: what is left of the second case | `twoColourFollow_left` | PROVED (CONDITIONAL: as above) |
| not in the source: the ends have made one hop, and the middle particle follows onto a start node | `twoColourFollow_start` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world), for some opposite frames of the ends and every frame of the middle particle: a push, or the ends are next to the origin |
| the case that is left occurs for the decisions of a rule | `twoColourFollow_turner` | PROVED, for a two-colour walker that is not claimed to solve anything |
| not in the source: the first expansion is always a push | - | NOT PROVED and not refuted |
| not in the source: pushes in which the other end acts first, or the pushed end only recolours or pushes back (item (2) of the task) | - | NOT FORMALISED |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that
solves every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as
Theorem 4 would have it.

## A lone particle (`twoColourFollow_lone`)

A particle that sees nobody always decides the same, so it walks straight on. Let the scheduler activate it
alone. If the first node on its way that nobody has visited is the hole, it dies there; if it is the second
such node, it dies there. The two others have not acted, so the survivors are the same in both worlds, and
they name one node only (`twoColourExact_walker_determined`). So a particle that loses sight of the others
must walk toward them, and it meets at most one new node before it sees them again. This holds from every
start and is not restricted to the second case.

## The second case

In `twoColourPush_first` (#7404) the ends may be expanded when the middle particle decides. Here the
scheduler (`sched`) lets both ends act together until they are contracted or push the middle particle, and
only then the middle particle acts. The configuration stays its own image under the half-turn about the
middle particle until this one expands (`settle_round`, `first_expansion`). The ends are then at `p` and
`-p`. If the middle particle goes to a node `x` that is occupied, it pushes. If nobody has stood on `x`, the
hole can be there, a contradiction as in #7404. Otherwise it follows onto `x`. If the ends are not next to
the origin, they are contracted and do not see each other. So an end that does not see `x` is alone after
the step, and its way is `Held` by `twoColourFollow_lone`.

What is left (`twoColourFollow_left`), when somebody has stood on `x` and `x` is free:
1. the ends are next to the origin: everybody sees everybody after the step, and no new node is entered;
2. both ends are two hops from the origin and both see `x`;
3. an end is alone after the step, and its direction leads it back into the range of the others.
If the frames of the ends are chosen such that a lone end walks outward, and the ends have made one hop from
their start nodes, only 1 is left when the middle particle goes to a start node (`twoColourFollow_start`). The
ends have then turned by 60 degrees about the middle particle, as `turner` does.

## The search (a guide, not a proof)

`geo.py` in ownscratch/lane1/7412, under one CPU-second, lists the triples (`p`, `x`, direction of end 0) with
`x` next to the origin and `p`, `-p`, `x` different, without asking whether a run reaches them. Ends one hop from
the origin: all 144 are left. Two hops: of 432, 252 are excluded, 72 are of kind 2 and 108 of kind 3. Three hops:
of 648, 492 are excluded and 156 are of kind 3. No rule tables were searched, and no SAT solver was run
(item (3) of the task).

Import closure: 50 files (budget 60).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush

namespace TwoColourFollow

/-! ## A particle that acts alone -/

/-- `y` is at most two hops from `u`. -/
def Near (u y : Node) : Prop := y = u ∨ InN2 u y

instance (u y : Node) : Decidable (Near u y) := by unfold Near; infer_instance

section Alone
variable {P : Algo} {A : Area} {b : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation} {i : Fin 3}

/-- A contracted particle that decides to expand toward a node without a particle gets there, while the
others do nothing. -/
theorem goes {D : Config (P.extra + 1)} (hr : Reached P ⟨A, b, st⟩ o ⟨D, fun _ => none⟩)
    (ha : D.alive i = true) {q x : Node} (hi : D.shape i = ⟨q, none⟩) (hq : q ≠ b)
    (hd : (decision P A D i (o i)).2 = .toward x)
    (hu : ∀ j, j ≠ i → (D.shape j).head ≠ q ∧ (D.shape j).head ≠ x) :
    ∃ D', Reached P ⟨A, b, st⟩ o ⟨D', fun _ => none⟩ ∧ D'.shape i = ⟨x, none⟩ ∧
      D'.alive i = decide (x ≠ b) ∧
      ∀ j, j ≠ i → D'.shape j = D.shape j ∧ D'.colour j = D.colour j ∧ D'.alive j = D.alive j := by
  obtain ⟨k, hk⟩ : ∃ k, decision P A D i (o i) = (k, .toward x) := ⟨_, Prod.ext rfl hd⟩
  have hx : ∃ d, x = q + dirVec d := by have := toward_next hd; rwa [hi] at this
  have qx : q ≠ x := by
    obtain ⟨d, rfl⟩ := hx
    exact fun h => Fresh.dirVec_ne d (by simpa using h.symm)
  have r2 := reached_turn hr (fun _ => rfl) i
  rw [turn_at ha hk (mv_go hi hx (fun j _ h => by
      by_cases hj : j = i
      · rw [hj, hi] at h; exact nomatch h.2
      · exact (hu j hj).1 h.1) fun j _ h => by
      by_cases hj : j = i
      · rw [hj, hi] at h; exact nomatch h.2
      · exact (hu j hj).2 h.1)] at r2
  have r4 := reached_turn r2 (fun _ => rfl) i
  rw [turn_at (a := (none, .stay)) (T := ⟨x, none⟩) (by simpa using hq) (committed (by simp) _)
    (mv_in (p := q) (by simp) (fun j _ => by
      by_cases hj : j = i
      · rw [hj]; simpa using qx
      · simpa only [Function.update_of_ne hj] using (hu j hj).2) _)] at r4
  refine ⟨_, r4, by simp, by simp, fun j hj => ?_⟩
  simp only [Function.update_of_ne hj, and_self]

/-- One hop of a particle that sees nobody and no boundary. -/
theorem walks_one {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) (ho : CommonChirality o)
    {D : Config (P.extra + 1)} {q : Node} (ht : D.shape i = ⟨q, none⟩) (hc : Clear A q)
    (hu : ∀ j, j ≠ i → ¬ Near q (D.shape j).head) :
    (decision P A D i (o i)).2 = .toward (q + dirVec ((o i).toGlobal δ)) := by
  have hl : look A D i (o i) = seesNobody _ := by
    rw [oriented (ho i)]
    refine look_unseen (fun j _ hj => ?_) (by rw [ht]) (by rw [ht]; exact hc) _
    rw [ht]
    exact fun h => hu j hj (Or.inr h)
  have h1 : A.Has (q + dirVec ((o i).toGlobal δ)) := hc.one _
  unfold decision
  rw [hl, ht]
  simp only [↓reduceIte, hδ, resolve, h1]

/-- **A lone particle walks straight on**, while the others do nothing. -/
theorem walks_many {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) (ho : CommonChirality o)
    {D : Config (P.extra + 1)} (hr : Reached P ⟨A, b, st⟩ o ⟨D, fun _ => none⟩) {p g : Node}
    (hg : g = dirVec ((o i).toGlobal δ)) (hi : D.shape i = ⟨p, none⟩) (h0 : D.alive i = decide (p ≠ b)) (n : ℕ)
    (h : ∀ k < n, p + k • g ≠ b ∧ Clear A (p + k • g) ∧ ∀ j, j ≠ i → ¬ Near (p + k • g) (D.shape j).head) :
    ∃ D', Reached P ⟨A, b, st⟩ o ⟨D', fun _ => none⟩ ∧ D'.shape i = ⟨p + n • g, none⟩ ∧
      D'.alive i = decide (p + n • g ≠ b) ∧
      ∀ j, j ≠ i → D'.shape j = D.shape j ∧ D'.colour j = D.colour j ∧ D'.alive j = D.alive j := by
  induction n with
  | zero =>
    refine ⟨D, hr, ?_, ?_, fun j _ => ⟨rfl, rfl, rfl⟩⟩
    · rw [zero_nsmul, add_zero]; exact hi
    · rw [zero_nsmul, add_zero]; exact h0
  | succ n ih =>
    obtain ⟨D', r1, s1, a1, e1⟩ := ih fun k hk => h k (by omega)
    obtain ⟨h1, h2, h3⟩ := h n (by omega)
    have hs : p + (n + 1) • g = p + n • g + g := by rw [succ_nsmul, add_assoc]
    have hu : ∀ j, j ≠ i → ¬ Near (p + n • g) (D'.shape j).head := fun j hj => by
      rw [(e1 j hj).1]; exact h3 j hj
    have hd := walks_one hδ ho s1 h2 hu
    rw [← hg, ← hs] at hd
    obtain ⟨D'', r2, s2, a2, e2⟩ := goes r1 (by rw [a1]; exact decide_eq_true h1) s1 h1 hd fun j hj => by
      refine ⟨fun he => hu j hj (Or.inl he), fun he => hu j hj (Or.inr ⟨?_, (o i).toGlobal δ, Or.inl ?_⟩)⟩
      · rw [he, hs, hg]; exact fun h => Fresh.dirVec_ne _ (by simpa using h)
      · rw [he, hs, hg]
    refine ⟨D'', r2, s2, a2, fun j hj => ?_⟩
    obtain ⟨x1, x2, x3⟩ := e1 j hj
    obtain ⟨y1, y2, y3⟩ := e2 j hj
    exact ⟨y1.trans x1, y2.trans x2, y3.trans x3⟩

end Alone

theorem unit_coord : ∀ e : ZMod 6, (dirVec e).1 = 1 ∨ (dirVec e).1 = -1 ∨ (dirVec e).2 = 1 ∨ (dirVec e).2 = -1 := by
  decide

theorem mult_fst (n : ℕ) (x : Node) : (n • x).1 = n * x.1 := by rw [Prod.smul_fst, nsmul_eq_mul]

theorem mult_snd (n : ℕ) (x : Node) : (n • x).2 = n * x.2 := by rw [Prod.smul_snd, nsmul_eq_mul]

theorem mult_inj {e : ZMod 6} {k n : ℕ} (h : k • dirVec e = n • dirVec e) : k = n := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [mult_fst, mult_snd] at h1 h2
  rcases unit_coord e with h | h | h | h
  · rw [h] at h1; omega
  · rw [h] at h1; omega
  · rw [h] at h2; omega
  · rw [h] at h2; omega

theorem mult_box (e : ZMod 6) (n : ℕ) : Fresh.Box n (n • dirVec e) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := Fresh.dirVec_le e
  simp only [Fresh.Box, mult_fst, mult_snd]
  have : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

end TwoColourFollow

open TwoColourFollow

/-- **A lone particle must come back before its second new node.** Let `P` be a walker; `δ` is the direction
of its lone particle. In the state `C`, reached in the two worlds that differ only in the hole, all are
alive, no decision is pending, and particle `i` is contracted at `p`. On the way `p + k • g`, `k < n`, it has
nobody within two hops and no boundary. Then `P` does not solve both the world with the hole at `p + m • g`
and the world with the hole at `p + n • g`, `0 < m < n`: the survivors are the same. Every start, every number
of colours; `R` depends on `P` only. -/
theorem twoColourFollow_lone (P : Algo) {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) :
    ∃ R : ℕ, ∀ (A : Area) (st : Fin 3 → Node) (o : Fin 3 → LocalOrientation) (i : Fin 3) (p g : Node) (m n : ℕ)
      (C : Config (P.extra + 1)), CommonChirality o → g = dirVec ((o i).toGlobal δ) → 0 < m → m < n →
      (∀ h, h = p + m • g ∨ h = p + n • g → (⟨A, h, st⟩ : World).Admitted ∧ Solves .exact P ⟨A, h, st⟩ ∧
        (∀ x, Fresh.Box R (x - h) → A.Has x) ∧ Reached P ⟨A, h, st⟩ o ⟨C, fun _ => none⟩) →
      C.alive i = true → C.shape i = ⟨p, none⟩ →
      (∀ k < n, Clear A (p + k • g) ∧ ∀ j, j ≠ i → ¬ Near (p + k • g) (C.shape j).head) → False := by
  obtain ⟨R, key⟩ := twoColourExact_walker_determined P ⟨δ, hδ⟩
  refine ⟨R, ?_⟩
  intro A st o i p g m n C ho hg h0 hmn hw ha hi hu
  obtain ⟨w1, s1, d1, r1⟩ := hw _ (Or.inl rfl)
  obtain ⟨w2, s2, d2, r2⟩ := hw _ (Or.inr rfl)
  have ne : ∀ k l : ℕ, k ≠ l → p + k • g ≠ p + l • g := by
    intro k l hkl h
    rw [hg] at h
    exact hkl (mult_inj (add_left_cancel h))
  have p0 : ∀ l : ℕ, 0 < l → C.alive i = decide (p ≠ p + l • g) := by
    intro l hl
    rw [ha]
    have := ne 0 l (by omega)
    rw [zero_nsmul, add_zero] at this
    exact (decide_eq_true this).symm
  obtain ⟨D, q1, -, a1, e1⟩ := walks_many hδ ho r1 hg hi (p0 m h0) m fun k hk =>
    ⟨ne k m (by omega), hu k (by omega)⟩
  obtain ⟨E, q2, -, a2, e2⟩ := walks_many hδ ho r2 hg hi (p0 n (by omega)) n fun k hk =>
    ⟨ne k n (by omega), hu k hk⟩
  have a1 : D.alive i = false := by rw [a1]; simp
  have a2 : E.alive i = false := by rw [a2]; simp
  obtain ⟨r, t, hr, hor, ht⟩ := (reached_iff ho).1 q1
  obtain ⟨r', t', hr', hor', ht'⟩ := (reached_iff ho).1 q2
  have := key _ _ w1 w2 s1 s2 rfl d1 d2 r r' hr hr' t t' i (by rw [ht]; exact a1) (fun j => by
    rw [ht, ht']
    by_cases hj : j = i
    · rw [hj]; exact a2.trans a1.symm
    · exact (e2 j hj).2.2.trans (e1 j hj).2.2.symm) fun j hj => by
    rw [ht, ht', hor, hor']
    exact ⟨rfl, (e2 j hj).1.trans (e1 j hj).1.symm, (e2 j hj).2.1.trans (e1 j hj).2.1.symm, rfl⟩
  exact ne n m (by omega) this

namespace TwoColourFollow

/-! ## The schedule: the ends act together until they are contracted or push, then the middle particle acts -/

section Schedule
variable (P : Algo) (w : World) (o : Fin 3 → LocalOrientation)

/-- Both ends look, then both move. -/
def ends (s : State (P.extra + 1)) : State (P.extra + 1) :=
  stepS P w o (stepS P w o (stepS P w o (stepS P w o s (.look 0)) (.look 2)) (.move 0)) (.move 2)

/-- The middle particle looks and moves. -/
def mid (s : State (P.extra + 1)) : State (P.extra + 1) := stepS P w o (stepS P w o s (.look 1)) (.move 1)

/-- End 0 is expanded, and not toward the origin. -/
def half {c : ℕ} (s : State c) : Bool := decide ((s.cfg.shape 0).tail.getD 0 ≠ 0)

/-- The ends act together, a second time if they are half-way. -/
def settle (s : State (P.extra + 1)) : State (P.extra + 1) :=
  if half (ends P w o s) = true then ends P w o (ends P w o s) else ends P w o s

/-- The states at the beginning of the rounds. -/
def sig : ℕ → State (P.extra + 1)
  | 0 => initial P w
  | n + 1 => mid P w o (settle P w o (sig n))

/-- The ten events of a round. -/
def slot (b : Bool) : ℕ → Silbot.Event (Fin 3)
  | 0 => .look 0
  | 1 => .look 2
  | 2 => .move 0
  | 3 => .move 2
  | 4 => if b = true then .look 0 else .idle
  | 5 => if b = true then .look 2 else .idle
  | 6 => if b = true then .move 0 else .idle
  | 7 => if b = true then .move 2 else .idle
  | 8 => .look 1
  | _ => .move 1

/-- The schedule. It depends on the algorithm. -/
def sched (n : ℕ) : Silbot.Event (Fin 3) := slot (half (ends P w o (sig P w o (n / 10)))) (n % 10)

variable {P w o}

theorem sched_at (n k : ℕ) (hk : k < 10) :
    sched P w o (10 * n + k) = slot (half (ends P w o (sig P w o n))) k := by
  unfold sched
  rw [show (10 * n + k) / 10 = n by omega, show (10 * n + k) % 10 = k by omega]

/-- The run up to the middle of round `n`. -/
theorem go_four {n : ℕ} (h : go P w o (sched P w o) (initial P w) (10 * n) = sig P w o n) :
    go P w o (sched P w o) (initial P w) (10 * n + 4) = ends P w o (sig P w o n) := by
  have e0 : sched P w o (10 * n) = _ := sched_at n 0 (by omega)
  simp only [go, e0, sched_at n 1 (by omega), sched_at n 2 (by omega), sched_at n 3 (by omega), h]
  rfl

theorem go_eight {n : ℕ} (h : go P w o (sched P w o) (initial P w) (10 * n) = sig P w o n) :
    go P w o (sched P w o) (initial P w) (10 * n + 8) = settle P w o (sig P w o n) := by
  have h4 := go_four h
  change stepS P w o (stepS P w o (stepS P w o (stepS P w o (go P w o _ _ (10 * n + 4)) _) _) _) _ = _
  rw [h4, sched_at n 4 (by omega), sched_at n 5 (by omega), sched_at n 6 (by omega), sched_at n 7 (by omega)]
  unfold settle
  cases half (ends P w o (sig P w o n)) <;> rfl

theorem go_sig (n : ℕ) : go P w o (sched P w o) (initial P w) (10 * n) = sig P w o n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 10 * (n + 1) = 10 * n + 8 + 1 + 1 by omega, go, go, go_eight ih,
      show 10 * n + 8 + 1 = 10 * n + 9 from rfl, sched_at n 8 (by omega), sched_at n 9 (by omega)]
    rfl

/-- No living particle has a pending decision. -/
def Quiet {c : ℕ} (s : State c) : Prop := ∀ x, s.cfg.alive x = true → s.pending x = none

theorem ends_legal {s : State (P.extra + 1)} (h : Quiet s) :
    Legal s (.look 0) ∧ Legal (stepS P w o s (.look 0)) (.look 2) ∧
      Legal (stepS P w o (stepS P w o s (.look 0)) (.look 2)) (.move 0) ∧
      Legal (stepS P w o (stepS P w o (stepS P w o s (.look 0)) (.look 2)) (.move 0)) (.move 2) ∧
      Quiet (ends P w o s) := by
  have p1 : ∀ x, (stepS P w o s (.look 0)).cfg.alive x = true →
      ((stepS P w o s (.look 0)).pending x = none ↔ x ≠ 0) := by
    intro x hx
    rw [phase_step (alive_step hx)]
    have := h x (alive_step hx)
    obtain rfl | rfl | rfl := TwoColourTurn.three x <;> simp [this]
  have p2 : ∀ x, (stepS P w o (stepS P w o s (.look 0)) (.look 2)).cfg.alive x = true →
      ((stepS P w o (stepS P w o s (.look 0)) (.look 2)).pending x = none ↔ x = 1) := by
    intro x hx
    rw [phase_step (alive_step hx), p1 x (alive_step hx)]
    obtain rfl | rfl | rfl := TwoColourTurn.three x <;> simp
  have p3 : ∀ x, (stepS P w o (stepS P w o (stepS P w o s (.look 0)) (.look 2)) (.move 0)).cfg.alive x = true →
      ((stepS P w o (stepS P w o (stepS P w o s (.look 0)) (.look 2)) (.move 0)).pending x = none ↔ x ≠ 2) := by
    intro x hx
    rw [phase_step (alive_step hx), p2 x (alive_step hx)]
    obtain rfl | rfl | rfl := TwoColourTurn.three x <;> simp
  refine ⟨fun x hx => ⟨fun _ => h x hx, nofun⟩, fun x hx => ⟨fun he => ?_, nofun⟩, fun x hx => ⟨nofun, fun he => ?_⟩,
    fun x hx => ⟨nofun, fun he => ?_⟩, fun x hx => ?_⟩
  · obtain rfl := Silbot.Event.look.inj he
    exact (p1 _ hx).2 (by decide)
  · obtain rfl := Silbot.Event.move.inj he
    rw [Ne, p2 _ hx]; decide
  · obtain rfl := Silbot.Event.move.inj he
    rw [Ne, p3 _ hx]; decide
  · unfold ends at hx ⊢
    rw [phase_step (alive_step hx), p3 x (alive_step hx)]
    obtain rfl | rfl | rfl := TwoColourTurn.three x <;> simp

theorem mid_legal {s : State (P.extra + 1)} (h : Quiet s) :
    Legal s (.look 1) ∧ Legal (stepS P w o s (.look 1)) (.move 1) ∧ Quiet (mid P w o s) := by
  have p1 : ∀ x, (stepS P w o s (.look 1)).cfg.alive x = true →
      ((stepS P w o s (.look 1)).pending x = none ↔ x ≠ 1) := by
    intro x hx
    rw [phase_step (alive_step hx)]
    have := h x (alive_step hx)
    obtain rfl | rfl | rfl := TwoColourTurn.three x <;> simp [this]
  refine ⟨fun x hx => ⟨fun _ => h x hx, nofun⟩, fun x hx => ⟨nofun, fun he => ?_⟩, fun x hx => ?_⟩
  · obtain rfl := Silbot.Event.move.inj he
    rw [Ne, p1 _ hx]; decide
  · unfold mid at hx ⊢
    rw [phase_step (alive_step hx), p1 x (alive_step hx)]
    obtain rfl | rfl | rfl := TwoColourTurn.three x <;> simp

theorem settle_quiet {s : State (P.extra + 1)} (h : Quiet s) : Quiet (settle P w o s) := by
  have h1 := (ends_legal (w := w) (o := o) h).2.2.2.2
  unfold settle
  split_ifs
  · exact (ends_legal h1).2.2.2.2
  · exact h1

theorem sig_quiet (n : ℕ) : Quiet (sig P w o n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact (mid_legal (settle_quiet ih)).2.2

/-- The schedule is legal and fair in its own world. -/
theorem sched_plays : Plays P w o (initial P w) (sched P w o) := by
  refine ⟨fun v => ?_, fun x t => ?_⟩
  · obtain ⟨n, k, hk, rfl⟩ : ∃ n k, k < 10 ∧ v = 10 * n + k := ⟨v / 10, v % 10, by omega, by omega⟩
    have h0 := go_sig (P := P) (w := w) (o := o) n
    have h4 := go_four h0
    have h8 := go_eight h0
    have q0 := sig_quiet (P := P) (w := w) (o := o) n
    obtain ⟨l0, l1, l2, l3, q4⟩ := ends_legal (P := P) (w := w) (o := o) q0
    obtain ⟨m0, m1, m2, m3, -⟩ := ends_legal (P := P) (w := w) (o := o) q4
    obtain ⟨n0, n1, -⟩ := mid_legal (P := P) (w := w) (o := o) (settle_quiet (w := w) (o := o) q0)
    have e : ∀ k < 10, sched P w o (10 * n + k) = _ := fun k hk => sched_at n k hk
    have idl : ∀ s : State (P.extra + 1), Legal s .idle := fun _ _ _ => ⟨nofun, nofun⟩
    rw [e k hk]
    have e0 : sched P w o (10 * n) = _ := e 0 (by omega)
    generalize half (ends P w o (sig P w o n)) = b at e e0
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
      k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    · change Legal (go P w o _ _ (10 * n)) _
      rw [h0]; exact l0
    · rw [go, h0, e0]; exact l1
    · rw [go, go, h0, e0, e 1 (by omega)]; exact l2
    · rw [go, go, go, h0, e0, e 1 (by omega), e 2 (by omega)]; exact l3
    · rw [h4]; cases b; exacts [idl _, m0]
    · rw [go, h4, e 4 (by omega)]; cases b; exacts [idl _, m1]
    · rw [go, go, h4, e 4 (by omega), e 5 (by omega)]; cases b; exacts [idl _, m2]
    · rw [go, go, go, h4, e 4 (by omega), e 5 (by omega), e 6 (by omega)]; cases b; exacts [idl _, m3]
    · rw [h8]; exact n0
    · rw [go, h8, e 8 (by omega)]; exact n1
  · have e : ∀ k < 10, sched P w o (10 * t + k) = _ := fun k hk => sched_at t k hk
    obtain rfl | rfl | rfl := TwoColourTurn.three x
    · exact ⟨⟨10 * t + 0, by omega, e 0 (by omega)⟩, 10 * t + 2, by omega, e 2 (by omega)⟩
    · exact ⟨⟨10 * t + 8, by omega, e 8 (by omega)⟩, 10 * t + 9, by omega, e 9 (by omega)⟩
    · exact ⟨⟨10 * t + 1, by omega, e 1 (by omega)⟩, 10 * t + 3, by omega, e 3 (by omega)⟩

/-! ### Where the particles have stood -/

/-- The middle particle is contracted at the origin, and everybody is near it. -/
def Calm {c : ℕ} (s : State c) : Prop := s.cfg.shape 1 = ⟨0, none⟩ ∧ ∀ j, Fresh.Box 3 (s.cfg.shape j).head

theorem kept {s : State (P.extra + 1)} {a : Silbot.Event (Fin 3)} {j : Fin 3} (h : a ≠ .move j) :
    (stepS P w o s a).cfg.shape j = s.cfg.shape j := by
  cases a with
  | idle => rfl
  | look i => simp only [stepS]; split_ifs <;> rfl
  | move i =>
    have hi : j ≠ i := fun he => h (by rw [he])
    simp only [stepS]
    split_ifs
    · cases s.pending i with
      | none => rfl
      | some x => exact Function.update_of_ne hi _ _
    · rfl

theorem Calm.keep {s : State (P.extra + 1)} (h : Calm s) {a : Silbot.Event (Fin 3)} (ha : ∀ j, a ≠ .move j) :
    Calm (stepS P w o s a) := by
  refine ⟨by rw [kept (ha 1)]; exact h.1, fun j => by rw [kept (ha j)]; exact h.2 j⟩

/-- Between two calm states the ends have been at their old or at their new nodes. -/
theorem ends_calm {s : State (P.extra + 1)} (h : Calm s) (h' : Calm (ends P w o s)) :
    Calm (stepS P w o s (.look 0)) ∧ Calm (stepS P w o (stepS P w o s (.look 0)) (.look 2)) ∧
      Calm (stepS P w o (stepS P w o (stepS P w o s (.look 0)) (.look 2)) (.move 0)) := by
  have c1 : Calm (stepS P w o s (.look 0)) := h.keep (by simp)
  have c2 : Calm (stepS P w o (stepS P w o s (.look 0)) (.look 2)) := c1.keep (by simp)
  refine ⟨c1, c2, by rw [kept (by decide)]; exact c2.1, fun j => ?_⟩
  obtain rfl | rfl | rfl := TwoColourTurn.three j
  · have := h'.2 0
    unfold ends at this
    rwa [kept (by decide)] at this
  · rw [kept (by decide)]; exact c2.2 1
  · rw [kept (by decide)]; exact c2.2 2

theorem half_calm {s : State (P.extra + 1)} (h : Calm (ends P w o s)) (h' : Calm (settle P w o s)) :
    Calm (stepS P w o (ends P w o s) (slot (half (ends P w o s)) 4)) ∧
      Calm (stepS P w o (stepS P w o (ends P w o s) (slot (half (ends P w o s)) 4)) (slot (half (ends P w o s)) 5)) ∧
      Calm (stepS P w o (stepS P w o (stepS P w o (ends P w o s) (slot (half (ends P w o s)) 4))
        (slot (half (ends P w o s)) 5)) (slot (half (ends P w o s)) 6)) := by
  unfold settle at h'
  cases hb : half (ends P w o s) with
  | false => exact ⟨h, h, h⟩
  | true =>
    rw [ite_eq_left hb] at h'
    exact ends_calm h h'

end Schedule

/-! ## The ends of a balanced configuration -/

theorem Box_neg {n : ℤ} {p : Node} (h : Fresh.Box n p) : Fresh.Box n (-p) := by
  simp only [Fresh.Box, Prod.fst_neg, Prod.snd_neg] at h ⊢; omega

theorem bal_calm {c : ℕ} {p : Node} (hp : Fresh.Box 3 p) (t : Option Node) (u m : Fin c) :
    Calm (⟨bal p t u m, fun _ => none⟩ : State c) := by
  refine ⟨rfl, fun j => ?_⟩
  obtain rfl | rfl | rfl := TwoColourTurn.three j
  · exact hp
  · change Fresh.Box 3 0; simp [Fresh.Box]
  · exact Box_neg hp

section Ends
variable {P : Algo} {A : Area} {b : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation}

/-- Two expanded ends enter their nodes. -/
theorem ends_in {p z : Node} (hf : Fit p (some z)) (hz : z ≠ 0) (u m : Fin (P.extra + 1)) (h1 : z ≠ b)
    (h2 : -z ≠ b) :
    ends P ⟨A, b, st⟩ o ⟨bal p (some z) u m, fun _ => none⟩ = ⟨bal z none u m, fun _ => none⟩ := by
  obtain ⟨d, hd⟩ := hf.next z rfl
  obtain ⟨q1, q2⟩ := step_ne p d
  rw [← hd] at q1 q2
  have m0 : mvS (bal p (some z) u m) 0 .stay = ⟨z, none⟩ := mv_in rfl (fun j _ => by
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact q2.symm
    · exact Ne.symm hz
    · exact q1.symm) _
  have m2 : ∀ k' : Fin 3 → Fin (P.extra + 1), mvS ⟨![⟨z, none⟩, ⟨0, none⟩, ⟨-p, some (-z)⟩], k', fun _ => true⟩ 2 .stay =
      ⟨-z, none⟩ := fun k' => mv_in rfl (fun j _ => by
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact ne_neg hz
    · exact (neg_ne_zero.2 hz).symm
    · exact fun he => q2 (neg_injective he).symm) _
  have c0 : decision P A (bal p (some z) u m) 0 (o 0) = (none, .stay) := committed (by simp [bal]) _
  have c2 : decision P A (bal p (some z) u m) 2 (o 2) = (none, .stay) := committed (by simp [bal]) _
  unfold ends
  rw [look_at rfl rfl c0, look_at rfl rfl c2,
    move_at (a := (none, .stay)) (T := ⟨z, none⟩) rfl rfl m0]
  have e : (⟨Function.update (bal p (some z) u m).shape 0 ⟨z, none⟩,
      Function.update (bal p (some z) u m).colour 0 ((none : Option (Fin (P.extra + 1))).getD ((bal p (some z) u m).colour 0)),
      Function.update (bal p (some z) u m).alive 0 (decide (z ≠ b))⟩ : Config (P.extra + 1)) =
      ⟨![⟨z, none⟩, ⟨0, none⟩, ⟨-p, some (-z)⟩], ![u, m, u], fun _ => true⟩ := by
    simp only [Config.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;>
      first | rfl | exact decide_eq_true h1
  simp only at e ⊢
  rw [e, move_at (a := (none, .stay)) (T := ⟨-z, none⟩) rfl rfl (m2 _)]
  simp only [State.mk.injEq, bal, Config.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;>
    first | rfl | exact decide_eq_true h2

/-- **The ends act until they are contracted or push the middle particle.** The configuration stays
balanced, and the result does not depend on a hole that is far away. -/
theorem settle_round (hA : ∀ x, A.Has (0 - x) ↔ A.Has x) (ho : CommonChirality o)
    (hopp : (o 2).rot = (o 0).rot + 3) {p : Node} {t : Option Node} (hf : Fit p t) (ht : t = none ∨ t = some 0)
    (hp : Fresh.Box 2 p) (u m : Fin (P.extra + 1)) :
    ∃ p' t' u', Fit p' t' ∧ (t' = none ∨ t' = some 0) ∧ Fresh.Box 3 p' ∧
      ∀ st b, (∀ y, Fresh.Box 3 y → y ≠ b) →
        settle P ⟨A, b, st⟩ o ⟨bal p t u m, fun _ => none⟩ = ⟨bal p' t' u' m, fun _ => none⟩ ∧
        Calm (ends P ⟨A, b, st⟩ o ⟨bal p t u m, fun _ => none⟩) := by
  obtain ⟨p1, t1, u1, f1, h1, hr⟩ := ends_round (P := P) hA ho hopp hf u m
  obtain rfl : p1 = p := by
    refine h1.elim id fun h => ?_
    rcases ht with rfl | rfl
    · exact nomatch h
    · exact absurd (Option.some.inj h).symm f1.ne
  have hp3 : Fresh.Box 3 p1 := hp.mono (by norm_num)
  have e1 : ∀ st b, (∀ y, Fresh.Box 3 y → y ≠ b) →
      ends P ⟨A, b, st⟩ o ⟨bal p1 t u m, fun _ => none⟩ = ⟨bal p1 t1 u1 m, fun _ => none⟩ :=
    fun st b hb => hr st b (hb _ hp3) (hb _ (Box_neg hp3))
  by_cases hh : t1.getD 0 = 0
  · refine ⟨p1, t1, u1, f1, ?_, hp3, fun st b hb => ⟨?_, ?_⟩⟩
    · cases t1 with
      | none => exact Or.inl rfl
      | some z => exact Or.inr (congrArg some hh)
    · unfold settle
      rw [e1 st b hb]
      exact ite_eq_right (by change ¬ decide (t1.getD 0 ≠ 0) = true; simp [hh])
    · rw [e1 st b hb]; exact bal_calm hp3 _ _ _
  · obtain ⟨z, rfl⟩ : ∃ z, t1 = some z := by
      cases t1 with
      | none => exact absurd rfl hh
      | some z => exact ⟨z, rfl⟩
    have hz : z ≠ 0 := hh
    have bz : Fresh.Box 3 z := by
      obtain ⟨e, rfl⟩ := f1.next z rfl
      exact hp.add e
    refine ⟨z, none, u1, ⟨hz, nofun⟩, Or.inl rfl, bz, fun st b hb => ⟨?_, ?_⟩⟩
    · unfold settle
      rw [e1 st b hb, ends_in f1 hz u1 m (hb _ bz) (hb _ (Box_neg bz))]
      exact ite_eq_left (by change decide ((some z).getD 0 ≠ 0) = true; simpa using hz)
    · rw [e1 st b hb]; exact bal_calm hp3 _ _ _

end Ends

/-- The run can be repeated with the hole on any node that nobody has visited. -/
theorem go_reached {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {e : ℕ → Silbot.Event (Fin 3)}
    (he : Plays P w o (initial P w) e) (b : Node) (n : ℕ)
    (hal : ∀ i, (go P w o e (initial P w) n).cfg.alive i = true)
    (hb : ∀ u ≤ n, ∀ j, ((go P w o e (initial P w) u).cfg.shape j).head ≠ b) :
    Reached P ⟨w.area, b, w.start⟩ o (go P w o e (initial P w) n) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    have h0 : ∀ i, (go P w o e (initial P w) n).cfg.alive i = true := fun i => alive_step (hal i)
    have r := (ih h0 fun u hu => hb u (by omega)).step (he.1 n)
    have g1 := go_same b n h0 fun u hu => hb u (by omega)
    have g2 := go_same b (n + 1) hal hb
    rw [go, g1] at g2
    rwa [g2] at r

/-! ## The first expansion of the middle particle -/

section First
variable {P : Algo} {o : Fin 3 → LocalOrientation}

/-- The world with the hole at `(0,5)`, in which the run takes place. -/
def ground (R : ℕ) (d : ZMod 6) : World := ⟨wide R, (0, 5), line d⟩

theorem first_expansion (hW : Walks P) (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) (R : ℕ)
    (d : ZMod 6) (hS : ∀ b, b = (0, 5) ∨ b = (0, 6) → Solves .exact P ⟨wide R, b, line d⟩) :
    ∃ n p t u m x, Fit p t ∧ (t = none ∨ t = some 0) ∧ Fresh.Box 3 p ∧
      go P (ground R d) o (sched P (ground R d) o) (initial P (ground R d)) (10 * n + 8) =
        ⟨bal p t u m, fun _ => none⟩ ∧
      (∀ v ≤ 10 * n + 8, Calm (go P (ground R d) o (sched P (ground R d) o) (initial P (ground R d)) v)) ∧
      (decision P (wide R) (bal p t u m) 1 (o 1)).2 = .toward x := by
  by_contra hcon
  have h0 : Clear (wide R) 0 := wide_clear (by simp [Fresh.Box])
  have far : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → ∀ y, Fresh.Box 3 y → y ≠ b := by
    rintro b hb y hy rfl
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at hy
  have inv : ∀ n, ∃ p t u m, Fit p t ∧ (t = none ∨ t = some 0) ∧ Fresh.Box 2 p ∧
      (∀ b, b = (0, 5) ∨ b = (0, 6) → sig P ⟨wide R, b, line d⟩ o n = ⟨bal p t u m, fun _ => none⟩) ∧
      ∀ v ≤ 10 * n, Calm (go P (ground R d) o (sched P (ground R d) o) (initial P (ground R d)) v) := by
    intro n
    induction n with
    | zero =>
      refine ⟨-dirVec d, none, 0, 0, ⟨neg_ne_zero.2 (Fresh.dirVec_ne d), nofun⟩, Or.inl rfl,
        (line_box d 0).mono (by norm_num), fun b _ => initial_bal P _ b d, fun v hv => ?_⟩
      obtain rfl : v = 0 := by omega
      change Calm (initial P ⟨wide R, (0, 5), line d⟩)
      rw [initial_bal]
      exact bal_calm ((line_box d 0).mono (by norm_num)) _ _ _
    | succ n ih =>
      obtain ⟨p, t, u, m, hf, ht, hp, hgo, hcalm⟩ := ih
      obtain ⟨p', t', u', hf', ht', hp', hr⟩ := settle_round (P := P) (wide_turn R) ho hopp hf ht hp u m
      have s8 : ∀ b, b = (0, 5) ∨ b = (0, 6) → settle P ⟨wide R, b, line d⟩ o (sig P ⟨wide R, b, line d⟩ o n) =
          ⟨bal p' t' u' m, fun _ => none⟩ := fun b hb => by
        rw [hgo b hb]; exact (hr _ b (far b hb)).1
      have c4 : Calm (ends P (ground R d) o (sig P (ground R d) o n)) := by
        unfold ground
        rw [hgo _ (Or.inl rfl)]; exact (hr _ _ (far _ (Or.inl rfl))).2
      have c8 : Calm (settle P (ground R d) o (sig P (ground R d) o n)) := by
        unfold ground
        rw [s8 _ (Or.inl rfl)]; exact bal_calm hp' _ _ _
      have g0 := go_sig (P := P) (w := ground R d) (o := o) n
      have g4 := go_four g0
      have g8 := go_eight g0
      have c0 : Calm (sig P (ground R d) o n) := by rw [← g0]; exact hcalm _ le_rfl
      have e : ∀ k < 10, sched P (ground R d) o (10 * n + k) = _ := fun k hk => sched_at n k hk
      have e0 : sched P (ground R d) o (10 * n) = _ := e 0 (by omega)
      have m8 : ∀ v ≤ 10 * n + 8, Calm (go P (ground R d) o (sched P (ground R d) o) (initial P (ground R d)) v) := by
        intro v hv
        obtain ⟨x1, x2, x3⟩ := ends_calm c0 c4
        obtain ⟨y1, y2, y3⟩ := half_calm c4 c8
        obtain hv | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : v ≤ 10 * n ∨ v = 10 * n + 1 ∨ v = 10 * n + 2 ∨
          v = 10 * n + 3 ∨ v = 10 * n + 4 ∨ v = 10 * n + 5 ∨ v = 10 * n + 6 ∨ v = 10 * n + 7 ∨ v = 10 * n + 8 := by omega
        · exact hcalm v hv
        · rw [go, g0, e0]; exact x1
        · rw [go, go, g0, e0, e 1 (by omega)]; exact x2
        · rw [go, go, go, g0, e0, e 1 (by omega), e 2 (by omega)]; exact x3
        · rw [g4]; exact c4
        · rw [go, g4, e 4 (by omega)]; exact y1
        · rw [go, go, g4, e 4 (by omega), e 5 (by omega)]; exact y2
        · rw [go, go, go, g4, e 4 (by omega), e 5 (by omega), e 6 (by omega)]; exact y3
        · rw [g8]; exact c8
      have hst : (decision P (wide R) (bal p' t' u' m) 1 (o 1)).2 = .stay := by
        cases h : (decision P (wide R) (bal p' t' u' m) 1 (o 1)).2 with
        | stay => rfl
        | toward x =>
          exact absurd ⟨n, p', t', u', m, x, hf', ht', hp', g8.trans (s8 _ (Or.inl rfl)), m8, h⟩ hcon
      obtain ⟨k, hk⟩ : ∃ k, decision P (wide R) (bal p' t' u' m) 1 (o 1) = (k, .stay) := ⟨_, Prod.ext rfl hst⟩
      have s10 : ∀ b, b = (0, 5) ∨ b = (0, 6) →
          sig P ⟨wide R, b, line d⟩ o (n + 1) = ⟨bal p' t' u' (k.getD m), fun _ => none⟩ := by
        intro b hb
        rw [sig, s8 b hb]
        exact mid_round hk (line d) (by rcases hb with rfl | rfl <;> decide)
      have b2 := mid_near hW ho h0 hst
      refine ⟨p', t', u', k.getD m, hf', ht', b2, s10, fun v hv => ?_⟩
      obtain hv | rfl | rfl : v ≤ 10 * n + 8 ∨ v = 10 * n + 8 + 1 ∨ v = 10 * (n + 1) := by omega
      · exact m8 v hv
      · rw [go, e 8 (by omega)]; exact (m8 _ le_rfl).keep (by simp [slot])
      · rw [go_sig]
        unfold ground
        rw [s10 _ (Or.inl rfl)]
        exact bal_calm hp' _ _ _
  have win : ∀ b, b = (0, 5) ∨ b = (0, 6) → ∃ T, ∀ v ≥ T, Named P ⟨wide R, b, line d⟩ o
      (go P ⟨wide R, b, line d⟩ o (sched P ⟨wide R, b, line d⟩ o) (initial P ⟨wide R, b, line d⟩) v) := fun b hb =>
    (Reached.start (P := P) (w := ⟨wide R, b, line d⟩) (o := o)).good (hS b hb) ho _ sched_plays.1 sched_plays.2
  obtain ⟨T, hT⟩ := win _ (Or.inl rfl)
  obtain ⟨T', hT'⟩ := win _ (Or.inr rfl)
  obtain ⟨p, t, u, m, -, -, -, hgo, -⟩ := inv (T + T')
  have n1 := hT (10 * (T + T')) (by omega)
  have n2 := hT' (10 * (T + T')) (by omega)
  rw [go_sig, hgo _ (Or.inl rfl)] at n1
  rw [go_sig, hgo _ (Or.inr rfl)] at n2
  have := (n1.2 0 rfl).symm.trans (n2.2 0 rfl)
  exact absurd (show ((0, 5) : Node) = (0, 6) from Finset.singleton_injective this) (by decide)

end First

/-! ## The second case -/

/-- Somebody has stood on `y`, at time `t` or before. -/
def Seen (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) (t : ℕ) (y : Node) : Prop :=
  ∃ v ≤ t, ∃ j, ((states P w r v).cfg.shape j).head = y

/-- **The way of a lone particle.** A particle at `p` walks in direction `g`; the two others are at `a` and
`b`. As long as they are more than two hops away, it meets at most one node outside `S` (among the first
nine nodes of its way). -/
def Held (S : Node → Prop) (p g a b : Node) : Prop := ∀ m n : ℕ, 0 < m → m < n → n ≤ 9 →
  (∀ k < n, ¬ Near (p + k • g) a ∧ ¬ Near (p + k • g) b) → S (p + m • g) ∨ S (p + n • g)

/-- **The first expansion of the middle particle**, in the run `r` at time `t`, from the straight start along
`d`: the ends are at `p` and `-p`, and the middle particle, still at the origin, decides to go to `x`. -/
structure FirstMove (P : Algo) (d : ZMod 6) (o : Fin 3 → LocalOrientation) (w : World) (r : Silbot.Run (Fin 3))
    (t : ℕ) (p x : Node) : Prop where
  admitted : w.Admitted
  start : w.start = ![-dirVec d, 0, dirVec d]
  admissible : Admissible P w r
  orient : r.orient = o
  looks : r.ev t = .look 1
  all : ∀ i, (states P w r t).cfg.alive i = true ∧ (states P w r t).pending i = none
  still : ∀ v ≤ t, (states P w r v).cfg.shape 1 = ⟨0, none⟩
  box : ∀ y, Seen P w r t y → Fresh.Box 3 y
  end0 : ((states P w r t).cfg.shape 0).head = p
  end2 : ((states P w r t).cfg.shape 2).head = -p
  ne : p ≠ 0
  goes : (decision P w.area (states P w r t).cfg 1 (o 1)).2 = .toward x

theorem FirstMove.next {P : Algo} {d : ZMod 6} {o : Fin 3 → LocalOrientation} {w : World}
    {r : Silbot.Run (Fin 3)} {t : ℕ} {p x : Node} (h : FirstMove P d o w r t p x) : ∃ e, x = dirVec e := by
  obtain ⟨e, he⟩ := toward_next h.goes
  exact ⟨e, by rw [he, h.still t le_rfl, zero_add]⟩

end TwoColourFollow

/-- **The first expansion of the middle particle, both cases.** Let `P` be a walker that solves every
admitted world, with any number of colours, and `δ` the direction in which it walks alone. Take a straight
start along `d` whose ends have opposite frames. In some admissible run the middle particle expands; when it
does so first, the ends are at `p` and `-p`, and it goes to `x`, where
* an end stands on `x` (a push), or
* somebody has stood on `x`, and the ends are next to the middle particle, or both are contracted and the way
  of each of them, if it is alone after the step of the middle particle, is `Held`. -/
theorem twoColourFollow_first (P : Algo) {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) (d : ZMod 6) {o : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) :
    ∃ w r t p x, FirstMove P d o w r t p x ∧ ((x = p ∨ x = -p) ∨ Seen P w r t x ∧ ((∃ e, p = dirVec e) ∨
      (states P w r t).cfg.shape 0 = ⟨p, none⟩ ∧ (states P w r t).cfg.shape 2 = ⟨-p, none⟩ ∧
      Held (Seen P w r t) p (dirVec ((o 0).toGlobal δ)) x (-p) ∧
      Held (Seen P w r t) (-p) (dirVec ((o 2).toGlobal δ)) x p)) := by
  have hW : Walks P := ⟨δ, hδ⟩
  obtain ⟨R0, hR0⟩ := out_bound P
  obtain ⟨R1, lone⟩ := twoColourFollow_lone P hδ
  let R := R0 + R1
  have adm : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → (⟨wide R, b, line d⟩ : World).Admitted := by
    intro b hb
    refine wide_admitted R d (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i he => ?_
    have := line_box d i
    rw [he] at this
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at this
  obtain ⟨n, p, t, u, m, x, hf, ht, hp, hgo, hcalm, hd⟩ := first_expansion hW ho hopp R d fun b hb => hS _ (adm b hb)
  let w : World := ground R d
  let e := sched P w o
  let T := 10 * n + 8
  have hst : ∀ v, states P w ⟨e, o⟩ v = go P w o e (initial P w) v := states_go e
  have hT : states P w ⟨e, o⟩ T = ⟨bal p t u m, fun _ => none⟩ := (hst T).trans hgo
  have F : FirstMove P d o w ⟨e, o⟩ T p x := by
    refine ⟨adm _ (Or.inl rfl), rfl, sched_plays.admissible ho, rfl, sched_at n 8 (by omega), fun i => ?_,
      fun v hv => ?_, ?_, ?_, ?_, hf.ne, ?_⟩
    · rw [hT]; exact ⟨rfl, rfl⟩
    · rw [hst]; exact (hcalm v hv).1
    · rintro y ⟨v, hv, j, rfl⟩
      rw [hst]; exact (hcalm v hv).2 j
    · rw [hT]; rfl
    · rw [hT]; rfl
    · rw [hT]; exact hd
  refine ⟨w, ⟨e, o⟩, T, p, x, F, ?_⟩
  by_cases push : x = p ∨ x = -p
  · exact Or.inl push
  right
  obtain ⟨x1, x2⟩ := not_or.1 push
  obtain ⟨f, hx⟩ := F.next
  have x0 : x ≠ 0 := by rw [hx]; exact Fresh.dirVec_ne f
  have bx : Fresh.Box 1 x := by rw [hx]; exact dirVec_box f
  -- the same state in the world with the hole on a node nobody has visited
  have move : ∀ h, Fresh.Box 12 h → ¬ Seen P w ⟨e, o⟩ T h → (⟨wide R, h, line d⟩ : World).Admitted ∧
      Reached P ⟨wide R, h, line d⟩ o ⟨bal p t u m, fun _ => none⟩ := by
    intro h hb hs
    have no : ∀ v ≤ T, ∀ j, ((go P w o e (initial P w) v).cfg.shape j).head ≠ h := fun v hv j he =>
      hs ⟨v, hv, j, by rw [hst]; exact he⟩
    refine ⟨wide_admitted R d hb fun i => no 0 (by omega) i, ?_⟩
    have := go_reached (P := P) (w := w) (o := o) sched_plays h T (fun i => by
      change (go P (ground R d) o (sched P (ground R d) o) (initial P (ground R d)) (10 * n + 8)).cfg.alive i = _
      rw [hgo]; rfl) no
    change Reached P ⟨wide R, h, line d⟩ o
      (go P (ground R d) o (sched P (ground R d) o) (initial P (ground R d)) (10 * n + 8)) at this
    rwa [hgo] at this
  have off : ∀ j, j ≠ (1 : Fin 3) → ((bal p t u m).shape j).head ≠ 0 ∧ ((bal p t u m).shape j).head ≠ x := by
    intro j hj
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact ⟨hf.ne, Ne.symm x1⟩
    · exact absurd rfl hj
    · exact ⟨neg_ne_zero.2 hf.ne, Ne.symm x2⟩
  have vis : Seen P w ⟨e, o⟩ T x := by
    -- otherwise the hole can be there
    by_contra hs
    obtain ⟨hw, hr⟩ := move x (bx.mono (by norm_num)) hs
    obtain ⟨D, r4, -, a4, e4⟩ := goes hr rfl rfl x0.symm hd off
    have a4 : D.alive 1 = false := by rw [a4]; simp
    obtain ⟨r, T', hr, hor, hT'⟩ := (reached_iff ho).1 r4
    have room : ∀ y, Fresh.Box (R0 + 2 : ℕ) (y - x) → (wide R).Has y := by
      intro y hy
      apply wide_has
      simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hy bx ⊢
      push_cast at hy
      omega
    have key := twin_hole (g := halfTurn 0 0 2) (w := ⟨wide R, x, line d⟩) (w' := ⟨wide R, x, line d⟩) hW hR0
      room room hw.distinct hw.distinct (hS _ hw) (hS _ hw) (wide_turn R) hr hr (t := T') (t' := T') (k := 1)
      (by rw [hT']; exact a4) ?_ ?_
    · change x = 0 - x at key
      rw [zero_sub] at key
      exact ne_neg x0 key
    · rw [hT']
      obtain ⟨s0, c0, l0⟩ := e4 0 (by decide)
      obtain ⟨s2, c2, l2⟩ := e4 2 (by decide)
      refine ⟨fun i => ?_, fun i _ => rfl⟩
      have hb := bal_twin (p := p) (t := t) u m i
      obtain rfl | rfl | rfl := TwoColourTurn.three i
      · change D.alive 2 = D.alive 0 ∧ (_ → D.shape 2 = Motion.sh _ (D.shape 0) ∧ D.colour 2 = D.colour 0)
        rw [s0, c0, l0, s2, c2, l2]
        exact hb
      · exact ⟨rfl, fun h => by change D.alive 1 = true at h; rw [a4] at h; exact nomatch h⟩
      · change D.alive 0 = D.alive 2 ∧ (_ → D.shape 0 = Motion.sh _ (D.shape 2) ∧ D.colour 0 = D.colour 2)
        rw [s0, c0, l0, s2, c2, l2]
        exact hb
    · intro i hi
      rw [hor]
      obtain rfl | rfl | rfl := TwoColourTurn.three i
      · change o 2 = _
        rw [oriented (ho 2), hopp]; rfl
      · exact absurd rfl hi
      · change o 0 = ⟨(o 2).rot + 3, false⟩
        rw [oriented (ho 0), hopp]
        congr 1
        generalize (o 0).rot = z
        revert z; decide
  refine ⟨vis, ?_⟩
  by_cases ring : ∃ e, p = dirVec e
  · exact Or.inl ring
  right
  obtain rfl : t = none := by
    refine ht.elim id fun h => absurd ?_ ring
    obtain ⟨a, ha⟩ := hf.next 0 h
    exact ⟨a + 3, by rw [dirVec_add_three]; exact eq_neg_of_add_eq_zero_left ha.symm⟩
  -- one end is alone and walks
  have way : ∀ (i j : Fin 3) (q : Node), i ≠ 1 → j ≠ 1 → i ≠ j → (∀ l, l = i ∨ l = 1 ∨ l = j) →
      (bal p none u m).shape i = ⟨q, none⟩ → (bal p none u m).shape j = ⟨-q, none⟩ → Fresh.Box 3 q →
      Held (Seen P w ⟨e, o⟩ T) q (dirVec ((o i).toGlobal δ)) x (-q) := by
    intro i j q i1 j1 hij all hi hj hq a b h0 hab hb hk
    by_contra hcon
    obtain ⟨n1, n2⟩ := not_or.1 hcon
    have bb : ∀ k ≤ 9, Fresh.Box 12 (q + k • dirVec ((o i).toGlobal δ)) := by
      intro k hk
      have := mult_box ((o i).toGlobal δ) k
      simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at this hq ⊢
      omega
    -- the state after the step of the middle particle
    obtain ⟨c, hc⟩ : ∃ c, (decision P (wide R) (bal p none u m) 1 (o 1)).1 = c := ⟨_, rfl⟩
    let C : Config (P.extra + 1) := ⟨Function.update (bal p none u m).shape 1 ⟨x, none⟩,
      Function.update (bal p none u m).colour 1 (c.getD m), fun _ => true⟩
    have step : ∀ h, Fresh.Box 12 h → ¬ Seen P w ⟨e, o⟩ T h → (⟨wide R, h, line d⟩ : World).Admitted ∧
        Reached P ⟨wide R, h, line d⟩ o ⟨C, fun _ => none⟩ := by
      intro h bh hs
      obtain ⟨hw, hr⟩ := move h bh hs
      have h0 : (0 : Node) ≠ h := by
        rintro rfl
        exact hs ⟨0, by omega, 1, rfl⟩
      have hxh : x ≠ h := by rintro rfl; exact hs vis
      refine ⟨hw, ?_⟩
      have hk : decision P (wide R) (bal p none u m) 1 (o 1) = (c, .toward x) := Prod.ext hc hd
      have r2 := reached_turn hr (fun _ => rfl) 1
      rw [turn_at (T := ⟨0, some x⟩) rfl hk (mv_go rfl ⟨f, by rw [hx, zero_add]⟩ (fun l _ h => by
          by_cases hl : l = 1
          · rw [hl] at h; exact nomatch h.2
          · exact (off l hl).1 h.1) fun l _ h => by
          by_cases hl : l = 1
          · rw [hl] at h; exact nomatch h.2
          · exact (off l hl).2 h.1)] at r2
      have r4 := reached_turn r2 (fun _ => rfl) 1
      rw [turn_at (a := (none, .stay)) (T := ⟨x, none⟩) (by simpa using h0) (committed (by simp) _)
        (mv_in (p := 0) (by simp) (fun l _ => by
          by_cases hl : l = 1
          · rw [hl]; simpa using x0.symm
          · simpa only [Function.update_of_ne hl] using (off l hl).2) _)] at r4
      convert r4 using 2
      simp only [C, Config.mk.injEq, Function.update_idem, Function.update_self, Option.getD_none, true_and]
      refine ⟨rfl, ?_⟩
      funext l
      by_cases hl : l = 1
      · rw [hl, Function.update_self]; exact (decide_eq_true hxh).symm
      · rw [Function.update_of_ne hl]; rfl
    refine lone (wide R) (line d) o i q _ a b C ho rfl h0 hab (fun h hh => ?_) rfl ?_ fun k hk' => ⟨?_, ?_⟩
    · have hb : Fresh.Box 12 h ∧ ¬ Seen P w ⟨e, o⟩ T h := by
        rcases hh with rfl | rfl
        · exact ⟨bb a (by omega), n1⟩
        · exact ⟨bb b hb, n2⟩
      obtain ⟨hw, hr⟩ := step h hb.1 hb.2
      refine ⟨hw, hS _ hw, fun y hy => wide_has ?_, hr⟩
      have h12 := hb.1
      simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hy h12 ⊢
      omega
    · change Function.update _ _ _ i = _
      rw [Function.update_of_ne i1]; exact hi
    · intro v hv
      have := bb k (by omega)
      apply wide_has
      simp only [Fresh.Box] at this hv ⊢
      rw [Prod.fst_add, Prod.snd_add]
      omega
    · intro l hl
      rcases all l with rfl | rfl | rfl
      · exact absurd rfl hl
      · have hs : C.shape 1 = ⟨x, none⟩ :=
          show Function.update (bal p none u m).shape 1 ⟨x, none⟩ 1 = _ from Function.update_self _ _ _
        rw [hs]; exact (hk k hk').1
      · have hs : C.shape l = ⟨-q, none⟩ := (Function.update_of_ne j1 _ _).trans hj
        rw [hs]; exact (hk k hk').2
  refine ⟨by rw [hT]; rfl, by rw [hT]; rfl, ?_, ?_⟩
  · exact way 0 2 p (by decide) (by decide) (by decide) (by decide) rfl rfl hp
  · have := way 2 0 (-p) (by decide) (by decide) (by decide) (by decide) rfl
      (by rw [neg_neg]; rfl) (Box_neg hp)
    rwa [neg_neg] at this

namespace TwoColourFollow

/-! ## The geometry of the second case -/

theorem small {p : Node} (h : Fresh.Box 3 p) : ∃ a b : Fin 7, p = ((a : ℤ) - 3, (b : ℤ) - 3) := by
  simp only [Fresh.Box] at h
  refine ⟨⟨(p.1 + 3).toNat, by omega⟩, ⟨(p.2 + 3).toNat, by omega⟩, Prod.ext ?_ ?_⟩ <;> simp only <;> omega

/-- The ends see each other only if they are next to the middle node. -/
theorem ends_near {p : Node} (hp : Fresh.Box 3 p) (h0 : p ≠ 0) (h : Near p (-p)) : ∃ e, p = dirVec e := by
  obtain ⟨a, b, rfl⟩ := small hp
  revert a b
  unfold Fresh.Box
  decide +kernel

theorem leaves {p : Node} (hp : Fresh.Box 3 p) (e : ZMod 6) {k : ℕ} (hk : 7 ≤ k) :
    ¬ Fresh.Box 3 (p + k • dirVec e) := by
  intro h
  simp only [Fresh.Box, Prod.fst_add, Prod.snd_add, mult_fst, mult_snd] at hp h
  rcases unit_coord e with h' | h' | h' | h' <;> rw [h'] at h <;> omega

/-- A lone particle whose way is held comes back within seven hops. -/
theorem Held.back {S : Node → Prop} (hS : ∀ y, S y → Fresh.Box 3 y) {p a b : Node} {e : ZMod 6}
    (hp : Fresh.Box 3 p) (h : Held S p (dirVec e) a b) (ha : ¬ Near p a) (hb : ¬ Near p b) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 7 ∧ (Near (p + k • dirVec e) a ∨ Near (p + k • dirVec e) b) := by
  by_contra hcon
  push Not at hcon
  refine (h 7 8 (by omega) (by omega) (by omega) fun k hk => ?_).elim (fun h => leaves hp e le_rfl (hS _ h))
    fun h => leaves hp e (by omega) (hS _ h)
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [zero_nsmul, add_zero]; exact ⟨ha, hb⟩
  · exact hcon k h0 (by omega)

end TwoColourFollow

/-- **What is left of the second case.** As in `twoColourFollow_first`; if the first expansion of the middle
particle is not a push, somebody has stood on `x`, and one of these holds:
* the ends are next to the middle particle;
* both ends are within two hops of `x`, so nobody is alone after the step;
* end 0 is alone after the step, and on its straight way it comes within two hops of another particle;
* the same for end 2. -/
theorem twoColourFollow_left (P : Algo) {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) (d : ZMod 6) {o : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) :
    ∃ w r t p x, FirstMove P d o w r t p x ∧ ((x = p ∨ x = -p) ∨ Seen P w r t x ∧ ((∃ e, p = dirVec e) ∨
      (Near p x ∧ Near (-p) x) ∨
      (¬ Near p x ∧ ∃ k : ℕ, 0 < k ∧ k ≤ 7 ∧ (Near (p + k • dirVec ((o 0).toGlobal δ)) x ∨
        Near (p + k • dirVec ((o 0).toGlobal δ)) (-p))) ∨
      (¬ Near (-p) x ∧ ∃ k : ℕ, 0 < k ∧ k ≤ 7 ∧ (Near (-p + k • dirVec ((o 2).toGlobal δ)) x ∨
        Near (-p + k • dirVec ((o 2).toGlobal δ)) p)))) := by
  obtain ⟨w, r, t, p, x, F, h⟩ := twoColourFollow_first P hδ hS d ho hopp
  refine ⟨w, r, t, p, x, F, h.imp_right fun ⟨hx, h⟩ => ⟨hx, ?_⟩⟩
  by_cases ring : ∃ e, p = dirVec e
  · exact Or.inl ring
  obtain ⟨-, -, h0, h2⟩ := h.resolve_left ring
  have hp : Fresh.Box 3 p := F.box p ⟨t, le_rfl, 0, F.end0⟩
  right
  by_cases n0 : Near p x
  · by_cases n2 : Near (-p) x
    · exact Or.inl ⟨n0, n2⟩
    · refine Or.inr (Or.inr ⟨n2, h2.back F.box (Box_neg hp) n2 fun hn => ring ?_⟩)
      obtain ⟨e, he⟩ := ends_near (Box_neg hp) (neg_ne_zero.2 F.ne) (by rwa [neg_neg])
      exact ⟨e + 3, by rw [dirVec_add_three, ← he, neg_neg]⟩
  · exact Or.inr (Or.inl ⟨n0, h0.back F.box hp n0 fun hn => ring (ends_near hp F.ne hn)⟩)

namespace TwoColourFollow

/-- Outward ways: end 0 next to its start node `-dirVec d`, but not next to the origin, and the middle
particle on a start node. One of the ends is alone and never comes back. -/
theorem outward : ∀ d e : ZMod 6, -dirVec d + dirVec e ≠ 0 → (¬ ∃ f, -dirVec d + dirVec e = dirVec f) →
    (∀ k < 4, ¬ Near (-dirVec d + dirVec e + k • dirVec (d + 3)) (dirVec d) ∧
      ¬ Near (-dirVec d + dirVec e + k • dirVec (d + 3)) (-(-dirVec d + dirVec e))) ∧
    (∀ k < 4, ¬ Near (-(-dirVec d + dirVec e) + k • dirVec d) (-dirVec d) ∧
      ¬ Near (-(-dirVec d + dirVec e) + k • dirVec d) (-dirVec d + dirVec e)) := by
  decide +kernel

theorem outward_box : ∀ d e : ZMod 6, -dirVec d + dirVec e ≠ 0 → (¬ ∃ f, -dirVec d + dirVec e = dirVec f) →
    ∀ k, k = 3 ∨ k = 4 → ¬ Fresh.Box 3 (-dirVec d + dirVec e + k • dirVec (d + 3)) ∧
      ¬ Fresh.Box 3 (-(-dirVec d + dirVec e) + k • dirVec d) := by
  have key : ∀ d e : ZMod 6, -dirVec d + dirVec e ≠ 0 → (¬ ∃ f, -dirVec d + dirVec e = dirVec f) →
      ∀ k : Fin 2, ¬ Fresh.Box 3 (-dirVec d + dirVec e + (3 + k.val) • dirVec (d + 3)) ∧
        ¬ Fresh.Box 3 (-(-dirVec d + dirVec e) + (3 + k.val) • dirVec d) := by
    unfold Fresh.Box
    decide +kernel
  rintro d e h1 h2 k (rfl | rfl)
  · exact key d e h1 h2 0
  · exact key d e h1 h2 1

end TwoColourFollow

/-- **The ends have made one hop, and the middle particle follows onto a start node.** For every walker that
solves every admitted world, every direction `d` and every rotation `ρ` of the middle particle there are
opposite frames of the ends, in which a lone end walks away from the others, with this property: if the first
expansion of the middle particle goes to a start node `dirVec d` or `-dirVec d`, and end 0 stands on a
neighbour `p` of its own start node, then it is a push, or the ends have gone around: they are next to the
origin. So the second case with the ends two hops away from the origin is excluded. -/
theorem twoColourFollow_start (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (d ρ : ZMod 6) :
    ∃ o : Fin 3 → LocalOrientation, CommonChirality o ∧ (o 1).rot = ρ ∧ (o 2).rot = (o 0).rot + 3 ∧
      ∃ w r t p x, FirstMove P d o w r t p x ∧ ((x = p ∨ x = -p) ∨ Seen P w r t x ∧
        ((x = dirVec d ∨ x = -dirVec d) → (∃ e, p = -dirVec d + dirVec e) → ∃ f, p = dirVec f)) := by
  obtain ⟨δ, hδ⟩ := hW
  let o : Fin 3 → LocalOrientation := ![⟨d + 3 - δ, false⟩, ⟨ρ, false⟩, ⟨d + 3 - δ + 3, false⟩]
  have ho : CommonChirality o := fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl
  have g0 : (o 0).toGlobal δ = d + 3 := by change d + 3 - δ + δ = _; ring
  have g2 : (o 2).toGlobal δ = d := by
    change d + 3 - δ + 3 + δ = d
    clear * -
    revert d δ; decide
  refine ⟨o, ho, rfl, rfl, ?_⟩
  obtain ⟨w, r, t, p, x, F, h⟩ := twoColourFollow_first P hδ hS d ho rfl
  refine ⟨w, r, t, p, x, F, h.imp_right fun ⟨hx, h⟩ => ⟨hx, ?_⟩⟩
  rintro hs ⟨e, rfl⟩
  by_contra ring
  obtain ⟨-, -, h0, h2⟩ := h.resolve_left ring
  rw [g0] at h0
  rw [g2] at h2
  obtain ⟨u0, u2⟩ := outward d e F.ne ring
  have bx := outward_box d e F.ne ring
  rcases hs with rfl | rfl
  · exact (h0 3 4 (by omega) (by omega) (by omega) u0).elim (fun h => (bx 3 (Or.inl rfl)).1 (F.box _ h))
      fun h => (bx 4 (Or.inr rfl)).1 (F.box _ h)
  · exact (h2 3 4 (by omega) (by omega) (by omega) u2).elim (fun h => (bx 3 (Or.inl rfl)).2 (F.box _ h))
      fun h => (bx 4 (Or.inr rfl)).2 (F.box _ h)

namespace TwoColourFollow

/-- Two particles that see the middle particle of colour 0 turn around it; the middle particle goes in its
direction 0 when the two others are on its directions 2 and 5. A lone particle walks. -/
def turner : Algo := ⟨1, fun v =>
  if v.near 0 = .contracted 0 ∧ v.near 3 = .contracted 0 then (none, .stay)
  else if v.near 2 = .contracted 0 ∧ v.near 5 = .contracted 0 then (none, .expand 0)
  else match [0, 1, 2, 3, 4, 5].find? fun k => decide (v.near k = .contracted 0) with
    | some k => (none, .expand (k + 1))
    | none => (none, .expand 0), fun _ => ∅⟩

end TwoColourFollow

/-- **The case that is left does occur for the decisions of a rule**, with two colours: from the straight
start along direction 0 the ends decide, in all frames, to go around to `dirVec 2` and `dirVec 5`; from there
the middle particle decides to follow onto the start node `dirVec 0`. `turner` is a walker; it is not claimed
to solve anything. -/
theorem twoColourFollow_turner : turner.colours = 2 ∧ Walks turner ∧
    (∀ ρ : ZMod 6, (decision turner Fresh.field (TwoColourTurn.row (n := 1) 0 0) 0 ⟨ρ, false⟩).2 = .toward (dirVec 2) ∧
      (decision turner Fresh.field (TwoColourTurn.row (n := 1) 0 0) 2 ⟨ρ, false⟩).2 = .toward (dirVec 5)) ∧
    (decision turner Fresh.field (TwoColourTurn.row (n := 1) 0 0) 1 ⟨0, false⟩).2 = .stay ∧
    (decision turner Fresh.field (bal (c := 2) (dirVec 2) none 0 0) 1 ⟨0, false⟩).2 = .toward (dirVec 0) := by
  refine ⟨rfl, ⟨0, rfl⟩, ?_⟩
  decide +kernel

end MobilityMatters.Survey.BlackHoleSearchAmoebots
