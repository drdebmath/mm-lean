module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Map
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GEOne
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` ([Bouchard2023Almost], Lemma 5.3)

Piece of hub task 1872. Lemma 5.3 (PDF p.18) for a program implementing `GlobalExpansion(l, m)`
(Algorithm 4 with CDFS, LocalExpansion, Prune, Explore: Algorithms 5-8, §4, PDF p.12-16), run from
the source with the map `M = B_f(G, s)`, for `l ≥ 1` and `m` a positive integer or `⊥` (`none`,
then `l = 1`). The returned map is trimmed to the ball the paper guarantees, as line 11 of
`Search` (Algorithm 3) does (`M := B_floor(M, v)`, and `B_k(M, s) = B_k(G, s)` when
`B_k(G, s) ⊆ M ⊆ G`): `B_{f+l}` on `true`, `B_f` on `false`. Costs are counted as moves with
explicit constants (`O(e(f+1))`, `O(e(f) + m)`), plus one. The nodes of the new ball were visited
during the run. Not used here: the first bullet's bound on the distance from `s` (needed only in
§6); it is replaced by the inequality `e(f) + m < e(f + 2l - 1)` of the `false` case, which the
paper states.

The program runs `GlobalExpansion(1, m)` (`exists_geOne`, subtask file `GEOne`) or, for `l ≥ 2`,
`GlobalExpansion(l, m)` (`exists_geTwo`, `GETwo`), then trims the map with `trimMap` at the radius
`Map.radius M` read off the start map (`Trim`: `represents_trim`, `represents_shift`). This file
proves the assembly; the pieces are stated in the imported files (split of hub task 1876:
Trim, Tour, Cdfs, GEOne, GETwo).

| source | Lean | status |
|---|---|---|
| trimming after the expansion (Algorithm 3, line 11) | `geTrim`, `geTrim_run`, `represents_trim_shift` | PROVED (from `Trim`) |
| Lemma 5.3 (PDF p.18) for an implementation of Algorithms 4-8 | `exists_globalExpansion` | PROVED (from the sorry-free pieces `exists_geOne`, `exists_geTwo` (#1892), `represents_trim`, `represents_shift`) |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- Run `x`, then trim its map to `B_{r+k}(M, s)` (`true`) or `B_r(M, s)` (`false`). -/
def geTrim {D : ℕ} (r k : ℕ) (x : Prog D (Bool × Map)) : Prog D (Bool × Map) :=
  Prog.bind x fun y => .ret (y.1, trimMap y.2 (if y.1 then r + k else r))

theorem geTrim_run (w : GraphAgentInstance) (r k : ℕ) (x : Prog w.D (Bool × Map)) (v : Fin w.n) :
    (geTrim r k x).run w v =
      (((x.run w v).1.1, trimMap (x.run w v).1.2 (if (x.run w v).1.1 then r + k else r)),
        (x.run w v).2) := by
  unfold geTrim
  rw [Prog.run_bind]
  simp [Prog.run]

theorem geTrim_endAt (w : GraphAgentInstance) (r k : ℕ) (x : Prog w.D (Bool × Map))
    (v : Fin w.n) : (geTrim r k x).endAt w v = x.endAt w v := by
  unfold Prog.endAt
  rw [geTrim_run]

theorem represents_trim_shift (w : GraphAgentInstance) (M N : Map) (f k : ℕ)
    (hM : Represents w M f) (hs : MapSub w N) (hc : MapContains w N (f + k)) :
    Represents w (trimMap N (M.radius + k)) (f + k) := by
  obtain ⟨hI, hB⟩ := represents_shift w M f hM k
  have hc' : MapContains w N (M.radius + k) :=
    ⟨fun v hv => hc.node v ((hB v).1 hv), fun v p hp => hc.dart v p ((hI v p).1 hp)⟩
  have h := represents_trim w N (M.radius + k) hs hc'
  exact ⟨h.root, fun v hv => h.node_mem v ((hB v).2 hv),
    fun x hx => by obtain ⟨v, hv, rfl⟩ := h.mem_node x hx; exact ⟨v, (hB v).1 hv, rfl⟩,
    fun v p hp => h.dart_mem v p ((hI v p).2 hp),
    fun e he => by obtain ⟨v, p, hp, rfl⟩ := h.mem_dart e he; exact ⟨v, p, (hI v p).1 hp, rfl⟩⟩

/-- **[Bouchard2023Almost], Lemma 5.3**: a program `ge D l m M` (returning the boolean and the new
map) with the properties of `GlobalExpansion(l, m)`, run from the source with `M = B_f(G, s)`. -/
theorem exists_globalExpansion :
    ∃ (ge : (D : ℕ) → Obs → ℕ → Option ℕ → Map → Prog D (Bool × Map)) (c : ℕ),
      ∀ (w : GraphAgentInstance) (f l : ℕ) (m : Option ℕ) (M : Map),
        Represents w M f → 1 ≤ l → (m = none → l = 1) → (∀ m0, m = some m0 → 1 ≤ m0) →
        (ge w.D (obsAt w (src w)) l m M).endAt w (src w) = src w ∧
        (m = none →
          ((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.1 = true ∧
          Represents w ((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.2 (f + 1) ∧
          (M.complete = false → ((ge w.D (obsAt w (src w)) l m M).run w (src w)).2 ≠ []) ∧
          ((ge w.D (obsAt w (src w)) l m M).run w (src w)).2.length ≤ c * (ballEdges w (f + 1) + 1)) ∧
        (∀ m0, m = some m0 →
          ((ge w.D (obsAt w (src w)) l m M).run w (src w)).2.length ≤ c * (ballEdges w f + m0 + 1) ∧
          (((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.1 = true →
            Represents w ((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.2 (f + l)) ∧
          (((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.1 = false →
            Represents w ((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.2 f ∧
            ballEdges w f + m0 < ballEdges w (f + 2 * l - 1))) ∧
        (((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.1 = true → ∀ v, BallNode w (f + l) v →
          BallNode w f v ∨ v ∈ ((ge w.D (obsAt w (src w)) l m M).run w (src w)).2) := by
  obtain ⟨g1, c1, h1⟩ := exists_geOne
  obtain ⟨g2, c2, h2⟩ := exists_geTwo
  refine ⟨fun D o l m M => geTrim M.radius l (match m with
    | none => g1 D o none M
    | some m0 => if l = 1 then g1 D o (some m0) M else g2 D o l m0 M), c1 + c2, ?_⟩
  intro w f l m M hM hl hml hm0
  have hfalse : ∀ N : Map, Represents w (trimMap N (if false = true then M.radius + l else M.radius)) f ↔
      Represents w (trimMap N (M.radius + 0)) (f + 0) := by
    intro N; simp
  cases m with
  | none =>
    have hl1 : l = 1 := hml rfl
    subst hl1
    obtain ⟨hend, hsub, _, hnone, _, htrue⟩ := h1 w f none M hM (by simp)
    obtain ⟨ht, hne, hcost⟩ := hnone rfl
    simp only [geTrim_endAt, geTrim_run]
    refine ⟨hend, fun _ => ⟨ht, ?_, hne, ?_⟩, by simp, ?_⟩
    · rw [ht]; exact represents_trim_shift w M _ f 1 hM hsub (htrue ht).1
    · exact le_trans hcost (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · intro h; exact (htrue h).2
  | some m0 =>
    have hm : 1 ≤ m0 := hm0 m0 rfl
    by_cases hl1 : l = 1
    · subst hl1
      obtain ⟨hend, hsub, hcf, _, hsome, htrue⟩ := h1 w f (some m0) M hM (by simpa using hm0)
      obtain ⟨hcost, hfl⟩ := hsome m0 rfl
      simp only [geTrim_endAt, geTrim_run, ite_true]
      refine ⟨hend, by simp, ?_, ?_⟩
      · intro m1 hm1
        cases hm1
        refine ⟨le_trans hcost (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), ?_, ?_⟩
        · intro h; rw [h]; exact represents_trim_shift w M _ f 1 hM hsub (htrue h).1
        · intro h
          refine ⟨?_, by simpa using hfl h⟩
          rw [h, hfalse]; exact represents_trim_shift w M _ f 0 hM hsub hcf
      · intro h; exact (htrue h).2
    · have hl2 : 2 ≤ l := by omega
      obtain ⟨hend, hsub, hcf, hcost, hfl, htrue⟩ := h2 w f l m0 M hM hl2 hm
      simp only [geTrim_endAt, geTrim_run, hl1, ite_false]
      refine ⟨hend, by simp, ?_, ?_⟩
      · intro m1 hm1
        cases hm1
        refine ⟨le_trans hcost (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), ?_, ?_⟩
        · intro h; rw [h]; exact represents_trim_shift w M _ f l hM hsub (htrue h).1
        · intro h
          refine ⟨?_, hfl h⟩
          rw [h, hfalse]; exact represents_trim_shift w M _ f 0 hM hsub hcf
      · intro h; exact (htrue h).2

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
