module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules

@[expose] public section

/-!
# The Tower-Creation players read only the nodes `0, …, n - 1`

Shared helper of hub task 6631: one proof of the lemma that `ReadingSetupReflCD.lean`
(`cdR_players_congr`) and `TowersOrigin.lean` (`to_players_congr`) both used.

| Item | Lean | Status |
|---|---|---|
| `tcPlayers` depends only on `g` on `0, …, n - 1` | `dup_tcPlayers_congr` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- The Tower-Creation players read only the nodes `0, …, n - 1`. -/
theorem dup_tcPlayers_congr (n : ℕ) (hn : 0 < n) (g D : ℕ → ℕ) (h : SameOn n g D) :
    tcPlayers n g = tcPlayers n D := by
  have ho : occ n g = occ n D := by
    unfold occ
    apply List.filter_congr
    intro z hz
    rw [h z (List.mem_range.mp hz)]
  have hk : kk n g = kk n D := by simp [kk, ho]
  have hp : pj n g = pj n D := by funext j; simp [pj, ho, hk]
  have hgap : gap n g = gap n D := by funext j; simp [gap, hp]
  have hd : dmin n g = dmin n D := by simp [dmin, hk, hgap]
  have hl : link n g = link n D := by funext j; simp [link, hgap, hd]
  have hf : fwdRun n g = fwdRun n D := by funext j; simp [fwdRun, hk, hl]
  have hb : bwdRun n g = bwdRun n D := by funext j; simp [bwdRun, hk, hl]
  have hs : bsize n g = bsize n D := by funext j; simp [bsize, hb, hf]
  have hfirst : firstOf n g = firstOf n D := by funext j; simp [firstOf, hk, hb]
  have hv : viewAt n g = viewAt n D := by
    have hF (x t : ℕ) : g (fw n x t) = D (fw n x t) := h _ (Nat.mod_lt _ hn)
    have hB (x t : ℕ) : g (bw n x t) = D (bw n x t) := h _ (Nat.mod_lt _ hn)
    funext x
    simp [viewAt, seqF, seqB, hF, hB]
  have hfs : firsts n g = firsts n D := by simp [firsts, robots, hk, hfirst]
  have hbl : blockNodes n g = blockNodes n D := by funext f; simp [blockNodes, hs, hp]
  simp [tcPlayers, hfs, hbl, hv]

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
