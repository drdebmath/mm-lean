module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesGames
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLadders
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesReturn

@[expose] public section

/-!
# Online exploration, variant `estimates`: games with at most `n` nodes stay below `ϑ`, and what they reach as `n` grows

Hub task #7537, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Results.**  This is item (3) of the brief.
1. *A limit for a class.*  One strategy, `nestedRule`, has ratio at most `ϑ - nestedGain n ϑ` on **every** instance with `n` nodes, for every graph,
   all intervals and all `ϑ > 1`, where `nestedGain n ϑ = ((ϑ - 1)/(3 ϑ + 1))^(n - 1)/(2 ϑ)` (`nestedRule_ratio`).  So no game with at most `n`
   nodes gives a lower bound above `ϑ - nestedGain n ϑ` (`nestedValue_le`), and none proves row E2 for `1 < ϑ < 2 + (1/7)^(n-1)/6`
   (`nestedValue_lt_min`).  The nodes inside components count: this holds for games with components after they are put in place.
2. *The limit for growing `n`.*  The best lower bound from games with at most `n` nodes tends to the best lower bound of all, for every `ϑ ≥ 1`
   (`nestedValue_tendsto`).  For `1 < ϑ ≤ 5/3` the limit is `ϑ`, it is never reached, and the bound grows again and again with `n`
   (`nested_growth_low`).  If row E2 holds at a `ϑ ≤ 2`, the same is true there (`nested_growth`).

**Row E2 is not proved here**: it stays open for `5/3 < ϑ < 941/251`, and there is **no new lower bound**.  Row E2 allows an error `ε`, so result 1 does
not refute it; it refutes the form without `ε`: no instance forces the ratio `ϑ` on all strategies (`nestedRule_lt`).

## The idea

* *Exploration.*  Let `q` be the weight of a shortest offline walk for the lower ends.  With `k` nodes visited, the robot looks for a link of weight at
  most `τ k` from a visited node to a new one.  If there is one, it goes there through visited nodes, crosses the link and returns to `s`.  The
  thresholds grow so fast, `τ (k + 1) = (3 ϑ + 1)/(ϑ - 1) · τ k`, that all it has paid so far is at most `(ϑ - 1)/2 · τ k`.
* *The end.*  If no such link is left, all links out of the visited part are known, and dearer than `τ k`.  The robot then follows a walk that is
  shortest for the known weights and the lower ends of the others.  That walk leaves the visited part, and pays the true price there, not `ϑ`
  times the lower end.  This saves `(ϑ - 1) τ k`, twice what the exploration cost.  If all nodes were visited, the robot has paid at most `q`.
* *The limit.*  Suppose that for every `n` some strategy `A n` is below `v` on all instances with at most `n` nodes.  The robot knows `n`, so it can play
  `A n`.  This is one strategy that is below `v` everywhere (`nestedValue_reach`).

## Items (1) and (2) of the brief: the hint of #7532 fails (numerical, not used in the proofs)

The hint: at `ϑ = 2.8` a five-node game with two components, itself used as a component, has debt `0.65` at target `1.772`; chains reach `1.744`.
It was tested for one starting port and one visit.  The same solver with more visits, on the weights of the hint, debt `0.65` inside and outside:

| visits allowed | target reached |
|---|---|
| start at port `0`, one visit (the test of #7532) | `1.7722` |
| start at port `6`, one visit | `1.446` |
| start at port `0`, all visits (the robot may leave at one port and come back at the other) | `1.157` |
| both starts, all visits: what `EstimatesTransfer.TransferPrice` asks for | `1.157` |
| the same after new optimisation (six runs, six or seven numbers) | at most `1.232` |

A weaker demand would be enough for a long *series* of copies of the game: one walk from port to port, or two passes and more with free returns
outside.  (That such a series is a component is not proved here.)  The hint has `1.446` there.  All `19` optimised runs with both starts, with up to
seven numbers, with and without inner components, ended at `1.65 = 1 + 0.65` or below.  That is the value of a plain path, whose debt is `S` for the
target `1 + S`; the best of the four runs with one start only had `1.712`, and chains reach `1.744`.  So no debt below `EstimatesDebt.debtLimit` was found.  This was a local search of about 15 CPU-minutes, so **not a proof** that none exists.

## Status

| source | Lean | status |
|---|---|---|
| (none) the exploration and its cost | `nested_explore`, `nested_plan` | PROVED (hypotheses: `1 < θ`, positive lower ends, a walk from `s` to `t` through all nodes exists, `τ k > 0`, `3 ((θ - 1)/2 τ k) + 2 τ k ≤ (θ - 1)/2 τ (k + 1)`; the first also for a closed walk `l` from `s` and `m` nodes not in it) |
| (none) a plan with ratio `ϑ - nestedGain n ϑ` for every graph | `nested_global` | PROVED (hypothesis: `1 < ϑ`) |
| (none) one strategy for all instances | `nestedRule_ratio` | PROVED (no hypothesis) |
| (none) it is below `ϑ` everywhere | `nestedRule_lt` | PROVED (hypothesis: `1 < ϑ`) |
| (none) no game with at most `n` nodes passes `θ - nestedGain n θ` | `NestedLower.le`, `nestedValue_le` | PROVED (hypotheses: `1 < θ`; `NestedLower n θ v` for the first, `2 ≤ n` for the second) |
| (none) none proves row E2 near `ϑ ≤ 2` | `nestedValue_lt_min` | PROVED (hypotheses: `2 ≤ n`, `1 < θ < 2 + (1/7)^(n-1)/6`) |
| (none) more nodes give no smaller bound | `nestedValue_mono` | PROVED (hypotheses: `2 ≤ m ≤ n`, `1 ≤ θ`) |
| (none) the limit for growing `n` | `nestedValue_reach`, `nestedValue_tendsto` | PROVED (hypothesis: `1 ≤ θ`; for the first also `v < gamesValue θ`) |
| (none) growth without end where row E2 holds | `nested_growth` | PROVED (CONDITIONAL: row E2 at this `θ`, that is `GamesLower θ (min θ 2 - ε)` for all `ε > 0`; also `1 < θ ≤ 2`) |
| (none) the same without this condition | `nested_growth_low` | PROVED (hypothesis: `1 < θ ≤ 5/3`; row E2 comes from `EstimatesReturn.ratio_ge_return`) |
| (none) instances that meet these hypotheses | `nested_nonvacuous` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Items (1) and (2) of the brief: a component that is a finite game with a debt below that of the chains, and a lower bound above
  `EstimatesGames.gamesBound`.  A series of copies of a game as a component is not defined or proved.
* The true size of the gain: `nestedGain` falls exponentially in `n`, and no attempt was made to find the best one.
* An explicit family of games for result 2: the growth is proved, the games and the values `nestedValue n θ` are not given.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesNested

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesGames

/-! ## The cheap part around the start -/

section Explore

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

omit [Fintype V] in
/-- On the visited nodes the known weights are the true ones. -/
theorem nested_seen_walk {l : List V} (lo w : Sym2 V → ℝ) : ∀ r : List V, (∀ x ∈ r, x ∈ l) → walkWeight (chordsSeen l lo w) r = walkWeight w r
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: r, h => by
    have ih := nested_seen_walk lo w (b :: r) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [walkWeight]
    rw [ih, looks_seen (h a (List.mem_cons_self ..)) (Sym2.mem_mk_left a b)]

omit [Fintype V] in
/-- What is known after two walks. -/
theorem nested_seen_glue {l l' : List V} {p : V} (hl : l.getLast? = some p) (hl' : l'.head? = some p) (lo w : Sym2 V → ℝ) :
    chordsSeen (l.dropLast ++ l') lo w = fun E => if ∃ x ∈ l, x ∈ E then chordsSeen l lo w E else chordsSeen l' lo w E := by
  funext E
  by_cases h : ∃ x ∈ l, x ∈ E
  · obtain ⟨x, hx, hE⟩ := h
    rw [ite_eq_left ⟨x, hx, hE⟩, looks_seen hx hE, looks_seen ((looks_glue_mem hl hl' x).2 (Or.inl hx)) hE]
  · rw [ite_eq_right h]
    by_cases h' : ∃ x ∈ l', x ∈ E
    · obtain ⟨x, hx, hE⟩ := h'
      rw [looks_seen hx hE, looks_seen ((looks_glue_mem hl hl' x).2 (Or.inr hx)) hE]
    · unfold chordsSeen
      rw [ite_eq_right h', ite_eq_right]
      rintro ⟨x, hx, hE⟩
      rcases (looks_glue_mem hl hl' x).1 hx with hx | hx
      · exact h ⟨x, hx, hE⟩
      · exact h' ⟨x, hx, hE⟩

/-- The weights lie in the intervals `[lo, θ lo]`. -/
def NestedOk (G : SimpleGraph V) (lo : Sym2 V → ℝ) (θ : ℝ) (w : Sym2 V → ℝ) : Prop :=
  ∀ a b, G.Adj a b → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ θ * lo s(a, b)

/-- **The visited part is cheap**: the walk `l` so far weighs at most `c`, and so does some way from `s` to each visited node inside it. -/
def NestedCheap (G : SimpleGraph V) (s : V) (l : List V) (c : ℝ) (w : Sym2 V → ℝ) : Prop :=
  walkWeight w l ≤ c ∧ ∀ v ∈ l, ∃ r, LooksWay G Finset.univ s v r ∧ (∀ x ∈ r, x ∈ l) ∧ walkWeight w r ≤ c

/-- **The two ends of the exploration**: all nodes were reached over cheap links, or it stopped at `k` nodes, where every way out is dear. -/
def NestedGood (G : SimpleGraph V) (s t : V) (θ : ℝ) (τ : ℕ → ℝ) (w : Sym2 V → ℝ) (L : List V) : Prop :=
  ∀ T, ModesTour G Finset.univ s t T → walkWeight w L ≤ (θ - 1) * τ (Fintype.card V) ∨
    ∃ k, 1 ≤ k ∧ walkWeight w L ≤ θ * walkWeight w T - (θ - 1) / 2 * τ k

/-- **The exploration.**  With `k` nodes visited, the robot goes to a new node if it knows a link of weight at most `τ k` to one, and returns to `s`.
Otherwise it follows a walk that is shortest for the revealed weights and the lower ends of the others. -/
theorem nested_explore {lo : Sym2 V → ℝ} {θ : ℝ} (hθ : 1 < θ) (hlo : ∀ a b, G.Adj a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G Finset.univ s t T)
    {τ : ℕ → ℝ} (h0 : ∀ k, 0 < τ k) (hτ : ∀ k, 3 * ((θ - 1) / 2 * τ k) + 2 * τ k ≤ (θ - 1) / 2 * τ (k + 1)) :
    ∀ (m : ℕ) (l : List V), l.toFinset.card + m = Fintype.card V → LooksWay G Finset.univ s s l → ∀ ν : Sym2 V → ℝ,
      ∃ W, ModesOnline W ∧ (∀ w, LooksWay G Finset.univ s t (W w)) ∧ ∀ w, (∀ v, v ∈ l ∨ v ∈ W w) ∧
        (chordsSeen l lo w = ν → NestedOk G lo θ w → NestedCheap G s l ((θ - 1) / 2 * τ l.toFinset.card) w →
          NestedGood G s t θ τ w (l.dropLast ++ W w)) := by
  classical
  obtain ⟨T₀, hT₀⟩ := hT
  have hU : ∀ {a b}, G.Adj a b → BranchLink G Finset.univ a b := fun h => ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩
  -- an outcome that cannot occur
  have dummy : ∀ (l : List V) (P : (Sym2 V → ℝ) → Prop), (∀ w, ¬ P w) → ∀ Q : (Sym2 V → ℝ) → List V → Prop,
      ∃ W, ModesOnline W ∧ (∀ w, LooksWay G Finset.univ s t (W w)) ∧ ∀ w, (∀ v, v ∈ l ∨ v ∈ W w) ∧ (P w → Q w (W w)) :=
    fun l P hP Q => ⟨fun _ => T₀, fun _ _ => Or.inl rfl, fun _ => looks_way hT₀,
      fun w => ⟨fun v => Or.inr ((hT₀.mem v).2 (Finset.mem_univ v)), fun h => absurd h (hP w)⟩⟩
  intro m
  induction m with
  | zero =>
    intro l hk hl ν
    have hu : l.toFinset = Finset.univ := (Finset.card_eq_iff_eq_univ _).1 (by simpa using hk)
    have hall : ∀ v, v ∈ l := fun v => List.mem_toFinset.1 (hu ▸ Finset.mem_univ v)
    by_cases hr : ∃ r, LooksWay G Finset.univ s t r ∧ walkWeight ν r ≤ (θ - 1) / 2 * τ l.toFinset.card
    · obtain ⟨r, r1, r2⟩ := hr
      refine ⟨fun _ => r, fun _ _ => Or.inl rfl, fun _ => r1, fun w => ⟨fun v => Or.inl (hall v), fun hν _ hc T _ => Or.inl ?_⟩⟩
      rw [looks_glue_weight w hl.last r1.head]
      rw [← hν, nested_seen_walk lo w r fun x _ => hall x] at r2
      have := hc.1
      rw [Nat.add_zero] at hk
      rw [hk] at r2 this
      linarith
    · obtain ⟨W, h1, h2, h3⟩ := dummy l (fun w => chordsSeen l lo w = ν ∧ NestedCheap G s l ((θ - 1) / 2 * τ l.toFinset.card) w) (by
        rintro w ⟨hν, hc⟩
        obtain ⟨r, r1, r2, r3⟩ := hc.2 t (hall t)
        exact hr ⟨r, r1, by rw [← hν, nested_seen_walk lo w r r2]; exact r3⟩) (fun w L => NestedGood G s t θ τ w (l.dropLast ++ L))
      exact ⟨W, h1, h2, fun w => ⟨(h3 w).1, fun a _ b => (h3 w).2 ⟨a, b⟩⟩⟩
  | succ m ih =>
    intro l hk hl ν
    have hsl : s ∈ l := List.mem_of_mem_head? hl.head
    obtain ⟨z, hz⟩ : ∃ z, z ∉ l := by
      by_contra h
      push Not at h
      have : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (h v)
      rw [this, Finset.card_univ] at hk
      omega
    generalize hkk : l.toFinset.card = k at hk ⊢
    have k1 : 1 ≤ k := hkk ▸ Finset.card_pos.2 ⟨s, List.mem_toFinset.2 hsl⟩
    have g0 : 0 < θ - 1 := by linarith
    have e0 := h0 k
    by_cases hb : ∃ a b r, b ∉ l ∧ G.Adj a b ∧ ν s(a, b) ≤ τ k ∧ LooksWay G Finset.univ s a r ∧ (∀ x ∈ r, x ∈ l) ∧
        walkWeight ν r ≤ (θ - 1) / 2 * τ k
    · -- one more node
      obtain ⟨a, b, r, b1, b2, b3, r1, r2, r3⟩ := hb
      have ha : a ∈ l := r2 a (List.mem_of_getLast? r1.last)
      have hop : LooksWay G Finset.univ a b [a, b] := ⟨rfl, rfl, by simpa using hU b2, fun _ _ => Finset.mem_univ _⟩
      obtain ⟨p, hp⟩ : ∃ p, p = r.dropLast ++ [a, b] := ⟨_, rfl⟩
      have p1 : LooksWay G Finset.univ s b p := hp ▸ r1.glue hop
      have pm : ∀ x, x ∈ p ↔ x ∈ r ∨ x = a ∨ x = b := fun x => by rw [hp, looks_glue_mem r1.last hop.head]; simp
      have pw : ∀ w, walkWeight w p = walkWeight w r + w s(a, b) := fun w => by
        rw [hp, looks_glue_weight w r1.last hop.head]; simp [walkWeight]
      have q1 := RowsEstimatesLadders.ladders_reverse p1
      obtain ⟨c, hc⟩ : ∃ c, c = p.dropLast ++ p.reverse := ⟨_, rfl⟩
      have c1 : LooksWay G Finset.univ s s c := hc ▸ p1.glue q1
      have cm : ∀ x, x ∈ c ↔ x ∈ p := fun x => by rw [hc, looks_glue_mem p1.last q1.head, List.mem_reverse, or_self]
      have cw : ∀ w, walkWeight w c = 2 * (walkWeight w r + w s(a, b)) := fun w => by
        rw [hc, looks_glue_weight w p1.last q1.head, looks_reverse, pw]; ring
      have c0 : c ≠ [] := fun h => by have := c1.head; simp [h] at this
      have l1 : LooksWay G Finset.univ s s (l.dropLast ++ c) := hl.glue c1
      have lm : ∀ x, x ∈ l.dropLast ++ c ↔ x ∈ l ∨ x = b := fun x => by
        rw [looks_glue_mem hl.last c1.head, cm, pm]
        constructor
        · rintro (h | h | rfl | h)
          · exact Or.inl h
          · exact Or.inl (r2 x h)
          · exact Or.inl ha
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
      have lc : (l.dropLast ++ c).toFinset.card = k + 1 := by
        have : (l.dropLast ++ c).toFinset = insert b l.toFinset := by
          ext x; rw [List.mem_toFinset, lm, Finset.mem_insert, List.mem_toFinset, or_comm]
        rw [this, Finset.card_insert_of_notMem (fun h => b1 (List.mem_toFinset.1 h)), hkk]
      have ld : (l.dropLast ++ c).dropLast = l.dropLast ++ c.dropLast := List.dropLast_append_of_ne_nil c0
      have ih' := ih (l.dropLast ++ c) (by omega) l1
      rw [lc, ld] at ih'
      refine looks_step (Good := fun w L => (∀ v, v ∈ l ∨ v ∈ L) ∧ (chordsSeen l lo w = ν → NestedOk G lo θ w →
        NestedCheap G s l ((θ - 1) / 2 * τ k) w → NestedGood G s t θ τ w (l.dropLast ++ L))) c1 lo fun ν₂ => ?_
      obtain ⟨W, i1, i2, i3⟩ := ih' fun E => if ∃ x ∈ l, x ∈ E then ν E else ν₂ E
      refine ⟨W, i1, i2, fun w hw => ⟨fun v => ?_, fun hν hok hch => ?_⟩⟩
      · rcases (i3 w).1 v with h | h
        · rcases (looks_glue_mem hl.last c1.head v).1 h with h | h
          · exact Or.inl h
          · exact Or.inr ((looks_glue_mem c1.last (i2 w).head v).2 (Or.inl h))
        · exact Or.inr ((looks_glue_mem c1.last (i2 w).head v).2 (Or.inr h))
      · rw [← List.append_assoc]
        have wr : walkWeight w r ≤ (θ - 1) / 2 * τ k := by rw [← nested_seen_walk lo w r r2, hν]; exact r3
        have wb : w s(a, b) ≤ τ k := by rw [← looks_seen (hi := lo) (w := w) ha (Sym2.mem_mk_left a b), hν]; exact b3
        have st := hτ k
        have e1 := mul_pos (half_pos g0) e0
        refine (i3 w).2 ?_ hok ⟨?_, fun v hv => ?_⟩
        · rw [nested_seen_glue hl.last c1.head, hν, hw]
        · rw [looks_glue_weight w hl.last c1.head, cw]
          linarith [hch.1]
        · rcases (lm v).1 hv with h | rfl
          · obtain ⟨r', t1, t2, t3⟩ := hch.2 v h
            exact ⟨r', t1, fun x hx => (lm x).2 (Or.inl (t2 x hx)), by linarith⟩
          · refine ⟨p, p1, fun x hx => (looks_glue_mem hl.last c1.head x).2 (Or.inr ((cm x).2 hx)), ?_⟩
            rw [pw]; linarith
    · -- every link to a new node is dear
      by_cases hp : ∀ a b, BranchLink G Finset.univ a b → 0 < ν s(a, b)
      · obtain ⟨P, P1, P2⟩ := chords_shortest ⟨T₀, hT₀⟩ hp
        refine ⟨fun _ => P, fun _ _ => Or.inl rfl, fun _ => looks_way P1,
          fun w => ⟨fun v => Or.inr ((P1.mem v).2 (Finset.mem_univ v)), fun hν hok hch T hT => Or.inr ⟨k, k1, ?_⟩⟩⟩
        have hle : ∀ a b, G.Adj a b → 0 ≤ θ * ν s(a, b) - w s(a, b) ∧ ν s(a, b) ≤ w s(a, b) := by
          intro a b hab
          have o := hok a b hab
          have o' := hlo a b hab
          rcases looks_seen_cases l lo w s(a, b) with h | ⟨-, h⟩ <;> rw [hν] at h <;> rw [h]
          · exact ⟨by nlinarith, le_rfl⟩
          · exact ⟨by linarith [o.2], o.1⟩
        obtain ⟨c, d, c1, d1, hcd⟩ := looks_exit (S := fun v => v ∈ l) (l := P) (List.mem_of_mem_head? P1.head) ((P1.mem z).2 (Finset.mem_univ z)) hsl hz
        have hadj : G.Adj c d := (chordsLinks_mk.1 (chordsUsed_sub P P1.chain hcd)).1
        have hv : ν s(c, d) = w s(c, d) := by rw [← hν]; exact looks_seen c1 (Sym2.mem_mk_left c d)
        have hd : τ k < ν s(c, d) := by
          by_contra h
          obtain ⟨r, r1, r2, r3⟩ := hch.2 c c1
          exact hb ⟨c, d, r, d1, hadj, not_lt.1 h, r1, r2, by rw [← hν, nested_seen_walk lo w r r2]; exact r3⟩
        have s1 := chordsUsed_sum (f := fun E => θ * ν E - w E) (fun a b hab => (hle a b hab.1).1) P P1.chain
        have s2 : θ * ν s(c, d) - w s(c, d) ≤ ∑ E ∈ chordsUsed P, (θ * ν E - w E) := by
          refine Finset.single_le_sum (f := fun E => θ * ν E - w E) (fun E hE => ?_) hcd
          have hE' := chordsUsed_sub P P1.chain hE
          induction E using Sym2.ind with
          | _ a b => exact (hle a b (chordsLinks_mk.1 hE').1).1
        rw [chords_weight_lin] at s1
        have s3 := P2 T hT
        have s4 : walkWeight ν T ≤ walkWeight w T := by
          have := walkWeight_le_mul (f := ν) (g := w) (c := 1) (fun a b (hab : BranchLink G Finset.univ a b) => by
            rw [one_mul]; exact (hle a b hab.1).2) T hT.chain
          rwa [one_mul] at this
        have s5 := mul_le_mul_of_nonneg_left (s3.trans s4) (by linarith : (0 : ℝ) ≤ θ)
        have s6 := mul_lt_mul_of_pos_left hd g0
        rw [looks_glue_weight w hl.last P1.head]
        have := hch.1
        rw [← hv] at s2
        linarith
      · obtain ⟨W, h1, h2, h3⟩ := dummy l (fun w => chordsSeen l lo w = ν ∧ NestedOk G lo θ w) (by
          rintro w ⟨hν, hok⟩
          refine hp fun a b hab => ?_
          have o := hlo a b hab.1
          rcases looks_seen_cases l lo w s(a, b) with h | ⟨-, h⟩ <;> rw [hν] at h <;> rw [h]
          · exact o.trans_le (hok a b hab.1).1
          · exact o) (fun w L => NestedGood G s t θ τ w (l.dropLast ++ L))
        exact ⟨W, h1, h2, fun w => ⟨(h3 w).1, fun a b _ => (h3 w).2 ⟨a, b⟩⟩⟩

/-- **The plan for the whole graph.** -/
theorem nested_plan {lo : Sym2 V → ℝ} {θ : ℝ} (hθ : 1 < θ) (hlo : ∀ a b, G.Adj a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G Finset.univ s t T)
    {τ : ℕ → ℝ} (h0 : ∀ k, 0 < τ k) (hτ : ∀ k, 3 * ((θ - 1) / 2 * τ k) + 2 * τ k ≤ (θ - 1) / 2 * τ (k + 1)) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G Finset.univ s t (W w)) ∧ ∀ w, NestedOk G lo θ w → NestedGood G s t θ τ w (W w) := by
  have hs : LooksWay G Finset.univ s s [s] := ⟨rfl, rfl, List.isChain_singleton _, fun _ _ => Finset.mem_univ _⟩
  have hc : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨s⟩
  have hs1 : ([s] : List V).toFinset.card = 1 := by simp
  obtain ⟨W, h1, h2, h3⟩ := looks_step (Good := fun w L => (∀ v, v ∈ [s] ∨ v ∈ L) ∧ (NestedOk G lo θ w → NestedGood G s t θ τ w L)) hs lo fun ν => by
    obtain ⟨W, i1, i2, i3⟩ := nested_explore hθ hlo hT h0 hτ (Fintype.card V - 1) [s] (by omega) hs ν
    refine ⟨W, i1, i2, fun w hw => ⟨(i3 w).1, fun hok => (i3 w).2 hw hok ?_⟩⟩
    have e : (0 : ℝ) ≤ (θ - 1) / 2 * τ ([s] : List V).toFinset.card := (mul_pos (by linarith) (h0 _)).le
    refine ⟨e, fun v hv => ⟨[s], ?_, fun _ h => h, e⟩⟩
    rw [List.mem_singleton.1 hv]; exact hs
  refine ⟨W, h1, fun w => (h2 w).tour fun v _ => ?_, fun w => (h3 w).2⟩
  rcases (h3 w).1 v with h | h
  · rw [List.mem_singleton.1 h]; exact List.mem_of_mem_head? (h2 w).head
  · exact h

end Explore

/-! ## The gain on graphs with `n` nodes -/

/-- **The gain** on all instances with `n` nodes. -/
noncomputable def nestedGain (n : ℕ) (θ : ℝ) : ℝ := ((θ - 1) / (3 * θ + 1)) ^ (n - 1) / (2 * θ)

theorem nested_base {θ : ℝ} (hθ : 1 < θ) : 0 < (θ - 1) / (3 * θ + 1) ∧ (θ - 1) / (3 * θ + 1) < 1 ∧ (θ - 1) / (3 * θ + 1) ≤ θ - 1 := by
  have h : 0 < 3 * θ + 1 := by linarith
  refine ⟨div_pos (by linarith) h, (div_lt_one h).2 (by linarith), ?_⟩
  rw [div_le_iff₀ h]; nlinarith

theorem nestedGain_pos (n : ℕ) {θ : ℝ} (hθ : 1 < θ) : 0 < nestedGain n θ := div_pos (pow_pos (nested_base hθ).1 _) (by linarith)

/-- The gain falls with the number of nodes. -/
theorem nestedGain_anti {m n : ℕ} (h : m ≤ n) {θ : ℝ} (hθ : 1 < θ) : nestedGain n θ ≤ nestedGain m θ := by
  have b := nested_base hθ
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one b.1.le b.2.1.le (by omega)) (by linarith)

theorem nestedGain_one {n : ℕ} (hn : 2 ≤ n) : nestedGain n 1 = 0 := by
  unfold nestedGain
  rw [sub_self, zero_div, zero_pow (by omega), zero_div]

/-- The ratio `θ - nestedGain n θ` is at least `1`. -/
theorem nestedGain_le {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : 1 < θ) : 1 ≤ θ - nestedGain n θ := by
  have b := nested_base hθ
  have h : nestedGain n θ ≤ θ - 1 := by
    unfold nestedGain
    rw [div_le_iff₀ (by linarith)]
    have : ((θ - 1) / (3 * θ + 1)) ^ (n - 1) ≤ (θ - 1) / (3 * θ + 1) := by
      simpa using pow_le_pow_of_le_one b.1.le b.2.1.le (show 1 ≤ n - 1 by omega)
    nlinarith [b.2.2]
  linarith

theorem nested_two_le (K : Known) : 2 ≤ K.n := by
  have h1 := K.s.isLt
  have h2 := K.t.isLt
  have h3 : K.s.val ≠ K.t.val := fun h => K.s_ne_t (Fin.ext h)
  omega

/-- **A plan for every graph**: its ratio is below `ϑ` by a gain that depends only on `ϑ` and the number of nodes. -/
theorem nested_global (K : Known) (hθ : 1 < K.vartheta) : ∃ W, ModesGlobal K (K.vartheta - nestedGain K.n K.vartheta) W := by
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = shortestWalk K := ⟨_, rfl⟩
  have Q1 : IsTour K Q := hQ ▸ shortestWalk_isTour K
  have Q2 : ∀ {T}, IsTour K T → walkWeight K.lo Q ≤ walkWeight K.lo T := fun h => hQ ▸ shortestWalk_le K h
  have hn := nested_two_le K
  generalize hq : walkWeight K.lo Q = q at Q2
  have q0 : 0 < q := by
    rw [← hq]
    obtain ⟨u, v, l, rfl⟩ : ∃ u v l, Q = u :: v :: l := by
      match Q, Q1 with
      | [], h => simpa using h.1
      | [x], h =>
        have h1 := h.1; have h2 := h.2.1
        simp at h1 h2
        exact absurd (h1.symm.trans h2) K.s_ne_t
      | u :: v :: l, _ => exact ⟨u, v, l, rfl⟩
    have c := List.isChain_cons_cons.1 Q1.2.2.1
    have r1 := K.lo_pos s(u, v) c.1
    have r2 := walkWeight_nonneg (f := K.lo) (fun x y h => (K.lo_pos _ h).le) _ c.2
    show 0 < K.lo s(u, v) + walkWeight K.lo (v :: l)
    linarith
  generalize hϑ : K.vartheta = θ at hθ
  obtain ⟨x0, x1, -⟩ := nested_base hθ
  have hx : (θ - 1) / (3 * θ + 1) * (3 * θ + 1) = θ - 1 := div_mul_cancel₀ _ (by linarith)
  have hc := nestedGain_le hn hθ
  have hc0 := nestedGain_pos K.n hθ
  have hc1 : nestedGain K.n θ * (2 * θ) = ((θ - 1) / (3 * θ + 1)) ^ (K.n - 1) := div_mul_cancel₀ _ (by linarith)
  generalize (θ - 1) / (3 * θ + 1) = x at x0 x1 hx hc1
  generalize nestedGain K.n θ = c at hc hc0 hc1 ⊢
  have g0 : 0 < θ - 1 := by linarith
  -- the thresholds
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, ∀ k, (θ - 1) * τ k = q * (x ^ K.n / x ^ k) :=
    ⟨fun k => q * (x ^ K.n / x ^ k) / (θ - 1), fun k => mul_div_cancel₀ _ g0.ne'⟩
  have t0 : ∀ k, 0 < τ k := fun k => by
    have : 0 < (θ - 1) * τ k := by rw [hτ]; positivity
    exact (mul_pos_iff_of_pos_left g0).1 this
  have t1 : ∀ k, τ (k + 1) * x = τ k := fun k => by
    have h : (θ - 1) * (τ (k + 1) * x) = (θ - 1) * τ k := by
      rw [← mul_assoc, hτ, hτ, pow_succ]; field_simp
    exact mul_left_cancel₀ g0.ne' h
  obtain ⟨W, h1, h2, h3⟩ := nested_plan (lo := K.lo) hθ (fun a b h => K.lo_pos _ h) ⟨Q, (hM Q).1 Q1⟩ t0 (fun k => by
    have h : (θ - 1) / 2 * τ (k + 1) = x * (3 * θ + 1) / 2 * τ (k + 1) := by rw [hx]
    rw [← t1 k, h]
    exact le_of_eq (by ring))
  refine ⟨W, h1, fun w => (hM _).2 (h2 w), fun w hw T hT => ?_⟩
  have hok : NestedOk K.G K.lo θ w := fun a b h => ⟨(hw _ h).1, (hw _ h).2.trans (hϑ ▸ hi_le_vartheta_mul K h)⟩
  have low : ∀ {O}, IsTour K O → q ≤ walkWeight w O := fun {O} hO => by
    refine (Q2 hO).trans ?_
    have := walkWeight_le_mul (f := K.lo) (g := w) (c := 1) (fun a b (h : K.G.Adj a b) => by rw [one_mul]; exact (hw _ h).1) O hO.2.2.1
    rwa [one_mul] at this
  have key : ∀ O, IsTour K O → walkWeight w O ≤ θ * q → walkWeight w (W w) ≤ (θ - c) * walkWeight w O := by
    intro O hO hle
    have l1 := low hO
    rcases h3 w hok O ((hM O).1 hO) with h | ⟨k, k1, h⟩
    · rw [Fintype.card_fin, hτ, div_self (pow_pos x0 _).ne', mul_one] at h
      nlinarith
    · have e : (θ - 1) / 2 * τ k = q * (x ^ K.n / x ^ k) / 2 := by rw [← hτ]; ring
      have e1 : x ^ (K.n - 1) ≤ x ^ K.n / x ^ k := by
        rw [le_div_iff₀ (pow_pos x0 _)]
        calc x ^ (K.n - 1) * x ^ k ≤ x ^ (K.n - 1) * x ^ 1 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one x0.le x1.le k1) (pow_pos x0 _).le
          _ = x ^ K.n := by rw [← pow_add]; congr 1; omega
      have e2 := mul_le_mul_of_nonneg_left e1 q0.le
      have e3 := mul_le_mul_of_nonneg_left hle hc0.le
      rw [e] at h
      rw [← hc1] at e2
      nlinarith
  rcases le_total (walkWeight w T) (θ * q) with h | h
  · exact key T hT h
  · have hQw : walkWeight w Q ≤ θ * q := by
      rw [← hq]
      exact walkWeight_le_mul (fun a b (h : K.G.Adj a b) => (hok a b h).2) Q Q1.2.2.1
    exact (key Q Q1 hQw).trans (mul_le_mul_of_nonneg_left (hQw.trans h) (by linarith))

/-! ## One strategy below `ϑ` on every instance -/

open Classical in
/-- **The rule**: follow a plan of `nested_global` if there is one, otherwise `chordsRule`. -/
noncomputable def nestedRule : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (K.vartheta - nestedGain K.n K.vartheta) W then modesFollow K (Classical.choose h) v
    else chordsRule.next K v

/-- **The rule explores every instance, and its ratio is at most `ϑ - nestedGain n ϑ`**, where `n` is the number of nodes. -/
theorem nestedRule_ratio (I : Instance) :
    Solves nestedRule I ∧ ratio nestedRule I ≤ I.known.vartheta - nestedGain I.known.n I.known.vartheta := by
  have hn := nested_two_le I.known
  by_cases h : ∃ W, ModesGlobal I.known (I.known.vartheta - nestedGain I.known.n I.known.vartheta) W
  · have hW := Classical.choose_spec h
    obtain ⟨h1, h2⟩ := modes_follow (A := nestedRule) hW.online (hW.tour I.w) fun v => by
      simp only [nestedRule]; exact dite_eq_left h
    refine ⟨h1, lowTheta_ratio_of_tours ?_ fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩
    rcases (chords_one_le I.known).eq_or_lt with e | e
    · rw [← e, nestedGain_one hn]; norm_num
    · linarith [nestedGain_le hn e]
  · have e : I.known.vartheta = 1 := by
      rcases (chords_one_le I.known).eq_or_lt with e | e
      · exact e.symm
      · exact absurd (nested_global I.known e) h
    have hr : run nestedRule I = run chordsRule I := lowTheta_run_eq fun v => by
      simp only [nestedRule]; exact dite_eq_right h
    refine ⟨(lowTheta_same hr).1.2 (chordsRule_solves I).1, ?_⟩
    rw [(lowTheta_same hr).2, e, nestedGain_one hn, sub_zero]
    exact e ▸ (chordsRule_solves I).2

/-- **No instance forces the ratio `ϑ`**: one strategy is below `ϑ` on every instance with `ϑ > 1`. -/
theorem nestedRule_lt (I : Instance) (h : 1 < I.known.vartheta) : ratio nestedRule I < I.known.vartheta :=
  (nestedRule_ratio I).2.trans_lt (by linarith [nestedGain_pos I.known.n h])

/-! ## Lower bounds from games with at most `n` nodes -/

/-- **A lower bound at `θ` from instances with at most `n` nodes.** -/
def NestedLower (n : ℕ) (θ v : ℝ) : Prop :=
  ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, I.known.vartheta = θ ∧ I.known.n ≤ n ∧ v ≤ ratio A I

/-- **The best lower bound from instances with at most `n` nodes.** -/
noncomputable def nestedValue (n : ℕ) (θ : ℝ) : ℝ := sSup {v | NestedLower n θ v}

theorem NestedLower.games {n : ℕ} {θ v : ℝ} (h : NestedLower n θ v) : GamesLower θ v := fun A hA =>
  (h A hA).imp fun _ hI => ⟨hI.1, hI.2.2⟩

theorem NestedLower.grow {m n : ℕ} {θ v : ℝ} (h : NestedLower m θ v) (hmn : m ≤ n) : NestedLower n θ v := fun A hA =>
  (h A hA).imp fun _ hI => ⟨hI.1, hI.2.1.trans hmn, hI.2.2⟩

/-- **No game with at most `n` nodes passes `θ - nestedGain n θ`.** -/
theorem NestedLower.le {n : ℕ} {θ v : ℝ} (h : NestedLower n θ v) (hθ : 1 < θ) : v ≤ θ - nestedGain n θ := by
  obtain ⟨I, h1, h2, h3⟩ := h nestedRule fun I => (nestedRule_ratio I).1
  have := (nestedRule_ratio I).2
  rw [h1] at this
  linarith [nestedGain_anti h2 hθ]

theorem nested_lower_zero {θ : ℝ} (hθ : 1 ≤ θ) : NestedLower 2 θ 0 := fun _ hA =>
  ⟨pairInstance θ hθ, pairKnown_vartheta θ hθ, le_rfl, div_nonneg (games_travelled_nonneg (hA _)) (games_opt_pos _).le⟩

theorem nested_bdd (n : ℕ) (θ : ℝ) : BddAbove {v | NestedLower n θ v} := (games_bdd θ).mono fun _ h => NestedLower.games h

theorem NestedLower.le_value {n : ℕ} {θ v : ℝ} (h : NestedLower n θ v) : v ≤ nestedValue n θ := le_csSup (nested_bdd n θ) h

/-- More nodes give no smaller bound. -/
theorem nestedValue_mono {m n : ℕ} (hm : 2 ≤ m) (h : m ≤ n) {θ : ℝ} (hθ : 1 ≤ θ) : nestedValue m θ ≤ nestedValue n θ :=
  csSup_le_csSup (nested_bdd n θ) ⟨0, (nested_lower_zero hθ).grow hm⟩ fun _ hv => NestedLower.grow hv h

theorem nestedValue_le_games {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : 1 ≤ θ) : nestedValue n θ ≤ gamesValue θ :=
  csSup_le_csSup (games_bdd θ) ⟨0, (nested_lower_zero hθ).grow hn⟩ fun _ hv => NestedLower.games hv

/-- **The limit of a class**: games with at most `n` nodes stay below `θ` by `nestedGain n θ`, for every `θ > 1`. -/
theorem nestedValue_le {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : 1 < θ) : nestedValue n θ ≤ θ - nestedGain n θ :=
  csSup_le ⟨0, (nested_lower_zero hθ.le).grow hn⟩ fun _ hv => NestedLower.le hv hθ

/-- **No game with at most `n` nodes proves row E2** for `1 < θ < 2 + (1/7)^(n-1)/6`. -/
theorem nestedValue_lt_min {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : 1 < θ) (h2 : θ < 2 + (1 / 7) ^ (n - 1) / 6) : nestedValue n θ < min θ 2 := by
  have h := nestedValue_le hn hθ
  have hg := nestedGain_pos n hθ
  refine lt_min (by linarith) ?_
  rcases lt_or_ge θ 2 with h3 | h3
  · linarith
  have h7 : ((1 : ℝ) / 7) ^ (n - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : ((1 : ℝ) / 7) ^ (n - 1) ≤ ((θ - 1) / (3 * θ + 1)) ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) (by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith) _
  have h5 : ((1 : ℝ) / 7) ^ (n - 1) / 6 ≤ nestedGain n θ :=
    div_le_div₀ (pow_pos (nested_base hθ).1 _).le h4 (by linarith) (by linarith)
  linarith

/-- **The bounds of finite games reach the best lower bound**: if for every `n` some strategy were below `v` on all instances with at most `n` nodes,
one strategy, which reads `n` first, would be below `v` everywhere. -/
theorem nestedValue_reach {θ v : ℝ} (hv : v < gamesValue θ) (hθ : 1 ≤ θ) : ∃ n, 2 ≤ n ∧ v ≤ nestedValue n θ := by
  obtain ⟨u, hu, huv⟩ := exists_lt_of_lt_csSup ⟨0, games_lower_zero hθ⟩ hv
  by_contra hc
  push Not at hc
  have hA : ∀ n, ∃ A : Algorithm, (∀ I : Instance, Solves A I) ∧ ∀ I : Instance, I.known.vartheta = θ → I.known.n ≤ n → ratio A I < v := by
    intro n
    by_contra h
    push Not at h
    have : NestedLower (max n 2) θ v := NestedLower.grow (m := n) (fun A hA => h A hA) (le_max_left _ _)
    exact absurd this.le_value (not_le.2 (hc _ (le_max_right _ _)))
  choose A h1 h2 using hA
  let D : Algorithm := ⟨fun K V => (A K.n).next K V⟩
  have hD : ∀ I : Instance, run D I = run (A I.known.n) I := fun I => lowTheta_run_eq fun _ => rfl
  obtain ⟨I, i1, i2⟩ := hu D fun I => (lowTheta_same (hD I)).1.2 (h1 _ I)
  rw [(lowTheta_same (hD I)).2] at i2
  exact absurd (h2 _ I i1 le_rfl) (not_lt.2 (huv.le.trans i2))

/-- **The limit**: the best bounds of games with at most `n` nodes tend to the best lower bound, for every `θ ≥ 1`. -/
theorem nestedValue_tendsto {θ : ℝ} (hθ : 1 ≤ θ) : Filter.Tendsto (fun n => nestedValue n θ) Filter.atTop (nhds (gamesValue θ)) := by
  refine tendsto_order.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨u, h1, h2⟩ := exists_between hv
    obtain ⟨n, n1, n2⟩ := nestedValue_reach h2 hθ
    exact Filter.eventually_atTop.2 ⟨n, fun m hm => h1.trans_le (n2.trans (nestedValue_mono n1 hm hθ))⟩
  · exact Filter.eventually_atTop.2 ⟨2, fun m hm => (nestedValue_le_games hm hθ).trans_lt hv⟩

/-- **If row E2 holds at a `θ` with `1 < θ ≤ 2`, then only by games that grow**: the bounds of games with at most `n` nodes tend to `θ`, none
reaches it, and after every `n` there is a larger number of nodes with a better bound. -/
theorem nested_growth {θ : ℝ} (hθ : 1 < θ) (h2 : θ ≤ 2) (hrow : ∀ ε > 0, GamesLower θ (min θ 2 - ε)) :
    Filter.Tendsto (fun n => nestedValue n θ) Filter.atTop (nhds θ) ∧ (∀ n, 2 ≤ n → nestedValue n θ < θ) ∧
      ∀ n, 2 ≤ n → ∃ m, n < m ∧ nestedValue n θ < nestedValue m θ := by
  have e : gamesValue θ = θ := by
    refine le_antisymm (gamesValue_le hθ.le) (le_of_forall_pos_le_add fun ε hε => ?_)
    have := (hrow ε hε).le_value
    rw [min_eq_left h2] at this
    linarith
  have ht := nestedValue_tendsto hθ.le
  rw [e] at ht
  have hl : ∀ n, 2 ≤ n → nestedValue n θ < θ := fun n hn => (nestedValue_le hn hθ).trans_lt (by linarith [nestedGain_pos n hθ])
  refine ⟨ht, hl, fun n hn => ?_⟩
  obtain ⟨m, m1, m2⟩ := ((ht.eventually (lt_mem_nhds (hl n hn))).and (Filter.eventually_gt_atTop n)).exists
  exact ⟨m, m2, m1⟩

/-- Row E2 at `θ ≤ 5/3`, from `EstimatesReturn`. -/
theorem nested_row_low {θ : ℝ} (hθ : 1 ≤ θ) (h2 : θ ≤ 5 / 3) : ∀ ε > 0, GamesLower θ (min θ 2 - ε) := fun ε hε A hA => by
  obtain ⟨I, h1, h3⟩ := EstimatesReturn.ratio_ge_return A hA θ hθ ε hε
  refine ⟨I, h1, ?_⟩
  rw [min_eq_left h2] at h3
  rw [min_eq_left (by linarith)]
  exact h3

/-- **The suprema `nestedValue n θ` grow with the number of nodes**, for every fixed `θ` with `1 < θ ≤ 5/3`; the limit is `θ`.  This is a statement about the suprema, not about an explicit family of games. -/
theorem nested_growth_low {θ : ℝ} (hθ : 1 < θ) (h2 : θ ≤ 5 / 3) :
    Filter.Tendsto (fun n => nestedValue n θ) Filter.atTop (nhds θ) ∧ (∀ n, 2 ≤ n → nestedValue n θ < θ) ∧
      ∀ n, 2 ≤ n → ∃ m, n < m ∧ nestedValue n θ < nestedValue m θ :=
  nested_growth hθ (by linarith) (nested_row_low hθ.le h2)

/-- **Instances that meet the hypotheses of the theorems of this file**: the pair of nodes with `ϑ = 2`; games with seven nodes at `ϑ = 2` and just
above `2`; row E2 at `3/2`, which the hypothesis of `nested_growth` asks for; and a bound with `v = 0`. -/
theorem nested_nonvacuous : ratio nestedRule (pairInstance 2 one_le_two) ≤ 2 - 1 / 28 ∧ nestedValue 7 2 ≤ 2 - 1 / 470596 ∧
    nestedValue 7 (2 + 1 / 1000000) < 2 ∧ (∀ ε > 0, GamesLower (3 / 2) (min (3 / 2) 2 - ε)) ∧ NestedLower 2 2 0 ∧
    ∃ m, 7 < m ∧ nestedValue 7 (3 / 2) < nestedValue m (3 / 2) := by
  refine ⟨?_, ?_, ?_, nested_row_low (by norm_num) (by norm_num), nested_lower_zero one_le_two,
    (nested_growth_low (by norm_num) (by norm_num)).2.2 7 (by norm_num)⟩
  · have h := (nestedRule_ratio (pairInstance 2 one_le_two)).2
    have e : (pairInstance 2 one_le_two).known.vartheta = 2 := pairKnown_vartheta 2 one_le_two
    have e' : (pairInstance 2 one_le_two).known.n = 2 := rfl
    rw [e, e'] at h
    norm_num [nestedGain] at h ⊢
    exact h
  · have h := nestedValue_le (n := 7) (by norm_num) (θ := 2) (by norm_num)
    norm_num [nestedGain] at h ⊢
    exact h
  · exact (nestedValue_lt_min (n := 7) (by norm_num) (by norm_num) (by norm_num)).trans_le (min_le_right _ _)

end MobilityMatters.Survey.OnlineExploration.EstimatesNested
