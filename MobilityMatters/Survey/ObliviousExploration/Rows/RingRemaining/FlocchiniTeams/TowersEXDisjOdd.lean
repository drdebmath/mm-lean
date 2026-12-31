module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersTargets

@[expose] public section

/-!
# For odd k a nonempty TC selection leaves no remaining move

Hub task 2927 (subtask of 2899).  [Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3 p.15
(Tower-Creation).

Proof.  By `final_blocks` an odd `k` gives a no-towers-final `D` with `k` robots and one block
`f`.  That block has all `k` robots: it ends at a broken link `f + r`, and the next first robot
`(f + r + 1) mod k` is `f` again, so `r + 1 = k` (`tdo_bsize`).  Its size `k` is odd, so every
Tower-Creation pair has the centre of the block as source (`tt_shape`, odd branch;
`tdo_src`).  A nonempty selection is a sublist of these pairs, so it contains the centre as a
source, and `tcRest` drops every pair.

| Source | Lean | Status | `#print axioms` |
|---|---|---|---|
| Flocchini2013Ring §3.3–3.4 | `tde_odd` | PROVED | propext, Classical.choice, Quot.sound |
| every TC pair has one source (odd `k`) | `tdo_src` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- For odd `k` every Tower-Creation pair of a no-towers-final `D` has the same source. -/
theorem tdo_src (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, D z = k) (hD : IsFinal n D)
    (hodd : k % 2 = 1) : ∃ c, ∀ p ∈ tcPlayers n D, p.1 = c := by
  obtain ⟨hKk, hd, -, -, -, hone⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
  obtain ⟨f, hl⟩ : ∃ f, firsts n D = [f] := by
    have h1 := hone hodd
    match h : firsts n D, h1 with
    | [f], _ => exact ⟨f, rfl⟩
  have hf : f ∈ firsts n D := by rw [hl]; simp
  obtain ⟨hfK, -, r, hr, hbs, -, hfalse⟩ := fb_first_data n D hK m0 hm0 f hf
  have hnx : (f + r + 1) % kk n D = f := by
    have := exc_next_first n D (f + r) hK0 hfalse; rw [hl] at this; simpa using this
  have hm1 := exc_mod2 (f + r + 1) (kk n D) (by omega)
  have hbk : bsize n D f = kk n D := by omega
  refine ⟨(blockNodes n D f).getD (bsize n D f / 2) 0, ?_⟩
  intro p hp
  obtain ⟨f', hf', h⟩ := tt_shape n D p hp
  have : f' = f := by rw [hl] at hf'; simpa using hf'
  subst this
  rcases h with ⟨_, h1, _⟩ | ⟨hev, _⟩
  · exact h1
  · omega

/-- For odd `k` (with `17 ≤ k < n`, `gcd n k = 1`), if `done` is a nonempty Tower-Creation selection (`TCFrom n g D done`) from a configuration `D` with `k` robots, then `tcRest n D done = []`: no Tower-Creation pair remains.  Proof: by `tdo_src` all pairs share one source `c`; a nonempty `done` is a sublist of the pairs, so it contains `c` as a source, and `tcRest` filters out every pair. ([Flocchini2013Ring] Sec. 3.3, p. 15.) -/
theorem tde_odd (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hDsum : ∑ x ∈ Finset.range n, D x = k) (hTC : TCFrom n g D done)
    (hodd : k % 2 = 1) (hne : done ≠ []) : tcRest n D done = [] := by
  obtain ⟨hD, ⟨hsub, -⟩, -⟩ := hTC
  obtain ⟨c, hc'⟩ := tdo_src n k hk hkn hc D hDsum hD hodd
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil done hne
  have hqc : q.1 = c := hc' q (hsub.subset hq)
  have hcm : (done.map Prod.fst).contains c = true := by
    rw [List.contains_iff_mem, List.mem_map]  
    exact ⟨q, hq, hqc⟩
  unfold tcRest
  rw [List.filter_eq_nil_iff]
  intro p hp
  rw [hc' p hp, hcm]
  simp

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
