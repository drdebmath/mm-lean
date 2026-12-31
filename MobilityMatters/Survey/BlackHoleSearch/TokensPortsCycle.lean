module

public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv
public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsBeta

@[expose] public section

/-!
# Positional invariant of the Dobrev frames: the waiting cycle over β: cyc, bWait (hub #3182 split)

Each frame keeps `TokensPortsInv.AgentInv` and requests moves only through ports below the
degree (`TokensPortsInv.FrameOK`). Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013),
Alg. 3 l. 6–8 (p. 34); protocol `TokensProtocolImplementation.step1` (hub #16 as repaired by #3112).

| source | Lean name | status |
|---|---|---|
| Alg. 3 l. 6–8 (p. 34) | `frameOK_cyc` | PROVED |
| Alg. 3 l. 6–8 (p. 34) | `frameOK_bWait` | PROVED |

A cycle started at the checked position `j` (`k ≤ j < |β|`) after `t` steps stands at
`backPos j t` (backward) or `fwdPos j t` (forward). Backward (`back_step`): for `t < j` it retraces
step `j - t - 1` of the real prefix (`PrefixOK`: the expected entry port is the actual one, so the
reverse port is below the degree and leads back, `revN_lt`, `nbrN_revN`); for `t ≥ j` it walks the
expected suffix backwards from the storeroom (`SuffixOK`; `rwPos 0 = swPos |β| = srN`). After
`|β|` steps it is at `swPos j`, where `bWait` waits. Forward (`fwd_step`): up the suffix from
`swPos j` (`SuffixOK` read forwards with `revN_lt`, `nbrN_revN`) to the storeroom, then the real
prefix (`PrefixOK`, `TokensPortsBeta.rwPos_succ`) to `rwPos j`, where `bGo j` resumes with its
`BetaState`. Index arithmetic: the frame index is `(j + |β| - t) % |β|` backwards and
`(j + t) % |β|` forwards.

Helpers (PROVED): `rwPos_zero`, `swPos_bn`, `add_mod_self_lt`, `back_step`, `fwd_step`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensPortsCycle
open MobilityMatters.Assemble.BlackHole
open TokensProtocolImplementation TokensPortsInv

/-- The real walk of β starts at the storeroom. -/
theorem rwPos_zero (w : GraphInst) (m : Mem) : rwPos w m 0 = some (srN w m) := by
  simp [rwPos, walkPos, walkTo]

/-- The backward expected walk starts at the storeroom. -/
theorem swPos_bn (w : GraphInst) (m : Mem) : swPos w m (bn m) = some (srN w m) := by
  simp [swPos, bn, walkPos, walkTo]

/-- Index arithmetic of the cycle: for `a < n`, `(a + n) % n = a`. Used by `back_step` and
`fwd_step` to reduce the frame indices `(j + |β| - t) % |β|` and `(j + t) % |β|` once the offset
is known to be below `|β|`. -/
theorem add_mod_self_lt {a n : ℕ} (h : a < n) : (a + n) % n = a := by
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt h]

/-- One backward step of a cycle started at `j`, after `t < |β|` steps. -/
theorem back_step (w : GraphInst) (m : Mem) (j t : ℕ) (y : Fin w.n) (hk : m.ex.k ≤ j)
    (hj : j < bn m) (ht : t < bn m) (hpre : PrefixOK w m j) (hsuf : SuffixOK w m)
    (hy : backPos w m j t = some y) :
    (bAt m (((j + bn m - t) % bn m + bn m - 1) % bn m)).2 < w.G.degree y ∧
    backPos w m j (t + 1) =
      some (nbrN w y (bAt m (((j + bn m - t) % bn m + bn m - 1) % bn m)).2) ∧
    ((j + bn m - t) % bn m + bn m - 1) % bn m = (j + bn m - (t + 1)) % bn m := by
  by_cases htj : t < j
  · have e1 : j + bn m - t = (j - t) + bn m := by omega
    have e2 : j - t + bn m - 1 = (j - t - 1) + bn m := by omega
    have e3 : j + bn m - (t + 1) = (j - t - 1) + bn m := by omega
    have hi : ((j + bn m - t) % bn m + bn m - 1) % bn m = j - t - 1 := by
      rw [e1, add_mod_self_lt (by omega : j - t < bn m), e2,
        add_mod_self_lt (by omega : j - t - 1 < bn m)]
    rw [hi, e3, add_mod_self_lt (by omega : j - t - 1 < bn m)]
    obtain ⟨y', hy', hp1, hrev⟩ := hpre.2 (j - t - 1) (by omega)
    have hsucc := TokensPortsBeta.rwPos_succ w m (j - t - 1) y' (by omega) hy' hp1
    have e4 : j - t - 1 + 1 = j - t := by omega
    rw [e4] at hsucc
    unfold backPos at hy
    rw [ite_eq_left htj.le, hsucc] at hy
    obtain rfl := Option.some.inj hy
    refine ⟨?_, ?_, rfl⟩
    · rw [← hrev]
      exact revN_lt w y' _ hp1
    · unfold backPos
      rw [ite_eq_left (by omega : t + 1 ≤ j), ← hrev, nbrN_revN w y' _ hp1,
        show j - (t + 1) = j - t - 1 by omega]
      exact hy'
  · have hs : swPos w m (j + bn m - t) = some y := by
      by_cases htj' : t = j
      · unfold backPos at hy
        rw [ite_eq_left (show t ≤ j by omega), show j - t = 0 by omega, rwPos_zero] at hy
        rw [show j + bn m - t = bn m by omega, swPos_bn]
        exact hy
      · unfold backPos at hy
        rw [ite_eq_right (by omega : ¬ t ≤ j)] at hy
        exact hy
    have hidx : ((j + bn m - t) % bn m + bn m - 1) % bn m = j + bn m - t - 1 := by
      rcases Nat.lt_or_ge (j + bn m - t) (bn m) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt,
          show j + bn m - t + bn m - 1 = (j + bn m - t - 1) + bn m by omega,
          add_mod_self_lt (by omega : j + bn m - t - 1 < bn m)]
      · rw [show j + bn m - t = bn m by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : bn m - 1 < bn m)]
    have e3 : j + bn m - (t + 1) = j + bn m - t - 1 := by omega
    rw [hidx, e3, Nat.mod_eq_of_lt (by omega : j + bn m - t - 1 < bn m)]
    obtain ⟨y', hy', hp2, hsw, -⟩ := hsuf (j + bn m - t - 1) (by omega) (by omega)
    rw [show j + bn m - t - 1 + 1 = j + bn m - t by omega, hs] at hy'
    obtain rfl := Option.some.inj hy'
    refine ⟨hp2, ?_, rfl⟩
    unfold backPos
    rw [ite_eq_right (by omega : ¬ t + 1 ≤ j), e3]
    exact hsw

/-- One forward step of a cycle started at `j`, after `t < |β|` steps. -/
theorem fwd_step (w : GraphInst) (m : Mem) (j t : ℕ) (y : Fin w.n) (hk : m.ex.k ≤ j)
    (hj : j < bn m) (ht : t < bn m) (hpre : PrefixOK w m j) (hsuf : SuffixOK w m)
    (hy : fwdPos w m j t = some y) :
    (bAt m ((j + t) % bn m)).1 < w.G.degree y ∧
    fwdPos w m j (t + 1) = some (nbrN w y (bAt m ((j + t) % bn m)).1) := by
  by_cases hjt : j + t < bn m
  · rw [Nat.mod_eq_of_lt hjt]
    unfold fwdPos at hy
    rw [ite_eq_left hjt] at hy
    obtain ⟨y', hy', hp2, hsw, hrev⟩ := hsuf (j + t) (by omega) hjt
    rw [hy] at hsw
    obtain rfl := Option.some.inj hsw
    refine ⟨?_, ?_⟩
    · rw [← hrev]
      exact revN_lt w y' _ hp2
    · rw [← hrev, nbrN_revN w y' _ hp2]
      unfold fwdPos
      by_cases h1 : j + (t + 1) < bn m
      · rw [ite_eq_left h1, ← Nat.add_assoc]
        exact hy'
      · rw [ite_eq_right h1, show j + (t + 1) - bn m = 0 by omega, rwPos_zero]
        rw [show j + t + 1 = bn m by omega, swPos_bn] at hy'
        exact hy'
  · rw [show j + t = (j + t - bn m) + bn m by omega,
      add_mod_self_lt (by omega : j + t - bn m < bn m)]
    unfold fwdPos at hy
    rw [ite_eq_right hjt] at hy
    obtain ⟨y', hy', hp1, -⟩ := hpre.2 (j + t - bn m) (by omega)
    rw [hy] at hy'
    obtain rfl := Option.some.inj hy'
    refine ⟨hp1, ?_⟩
    unfold fwdPos
    rw [ite_eq_right (by omega : ¬ j + (t + 1) < bn m),
      show j + (t + 1) - bn m = j + t - bn m + 1 by omega]
    exact TokensPortsBeta.rwPos_succ w m _ _ (by omega) hy hp1

/-- **Alg. 3 l. 6–8 (p. 34): the waiting cycle keeps the positional invariant.** The frame
`cyc fwd i left`, run for the checked position `j₀` that `OK` records for it (`k ≤ j₀ < |β|`),
keeps `AgentInv` and moves only through ports below the degree. Backward (`fwd = false`): with
`left = 0` the agent stands at `backPos j₀ |β| = swPos j₀` and control passes to `bWait`;
otherwise it takes one `back_step`. Forward (`fwd = true`): with `left = 0` it stands at
`fwdPos j₀ |β| = rwPos j₀` and `bGo j₀` resumes with its `BetaState`; otherwise it takes one
`fwd_step`. -/
theorem frameOK_cyc (w : GraphInst) (fwd : Bool) (j left : ℕ) : FrameOK w (.cyc fwd j left) := by
  intro b N Δ x ent m T v hb hdeg hent ⟨hxb, hpe, htr, hen, hab, f, hf, hok⟩
  have hok' : OK w f m ⟨some x, some ent, some m.trace⟩ (.cyc fwd j left :: T) :=
    TokensPortsScan.ok_tr w f hok rfl rfl rfl rfl
  have habf := TokensPortsExplore.abort_false_of m (.cyc fwd j left) _ (by simp [StaleFr])
    (fun _ h => by cases h) (fun _ h => by cases h) hab
  have hab' := TokensPortsExplore.abortOK_of_false
  obtain ⟨j0, lp, htm, hk, hjn, hl, ⟨x0, hbs⟩, hif⟩ := hok'
  have hbs' := hbs
  obtain ⟨-, hpre, hrw, -, -, -⟩ := hbs'
  rw [max_eq_left hk] at hpre
  obtain ⟨-, -, -, hkn, -, hsuf, -, -⟩ := htm.2.2
  have hbn : bn m ≠ 0 := by omega
  cases fwd with
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hif
    obtain ⟨hT, hi, y, hy, hpos⟩ := hif
    subst hT hi
    obtain rfl := Option.some.inj hy
    simp only [step1, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h0
    · have hl0 : left = 0 := h0.resolve_right hbn
      subst hl0
      rw [Nat.sub_zero] at hpos
      unfold backPos at hpos
      rw [ite_eq_right (by omega : ¬ bn m ≤ j0), Nat.add_sub_cancel] at hpos
      exact ⟨hxb, hpe, htr, hen, hab' _ habf, f, hf, j0, lp, rfl, rfl, htm, hk, hjn,
        ⟨x0, hbs⟩, x, rfl, hpos⟩
    · obtain ⟨hA, hB, hC⟩ :=
        back_step w m j0 (bn m - left) x hk hjn (by omega) hpre hsuf hpos
      have hnew : OK w f m
          ⟨some (nbrN w x (bAt m (((j0 + bn m - (bn m - left)) % bn m + bn m - 1) % bn m)).2),
            some (some (revN w x
              (bAt m (((j0 + bn m - (bn m - left)) % bn m + bn m - 1) % bn m)).2)), none⟩
          (.cyc false (((j0 + bn m - (bn m - left)) % bn m + bn m - 1) % bn m) (left - 1) ::
            [.bWait (bAt m j0).1, .cyc true j0 (bn m), .bGo j0 lp, .mainLoop]) := by
        refine ⟨j0, lp, htm, hk, hjn, by omega, ⟨x0, hbs⟩, ?_⟩
        rw [ite_eq_right Bool.false_ne_true]
        refine ⟨rfl, ?_, _, rfl, ?_⟩
        · rw [hC]
          congr 1
          omega
        · rw [show bn m - (left - 1) = bn m - left + 1 by omega]
          exact hB
      exact TokensPortsScan.post_go w b x ent none [] _ _ hA hxb htr (hab' _ habf) f hf
        (TokensPortsScan.ok_tr w f hnew rfl rfl rfl rfl)
  | true =>
    rw [ite_eq_left rfl] at hif
    obtain ⟨hT, hi, y, hy, hpos⟩ := hif
    subst hT hi
    obtain rfl := Option.some.inj hy
    simp only [step1, ↓reduceIte]
    split_ifs with h0
    · have hl0 : left = 0 := h0.resolve_right hbn
      subst hl0
      rw [Nat.sub_zero] at hpos
      unfold fwdPos at hpos
      rw [ite_eq_right (by omega : ¬ j0 + bn m < bn m), Nat.add_sub_cancel, hrw] at hpos
      obtain rfl := Option.some.inj hpos
      exact ⟨hxb, hpe, htr, hen, hab' _ habf, f, hf, rfl, htm, _, rfl, hbs⟩
    · obtain ⟨hA, hB⟩ := fwd_step w m j0 (bn m - left) x hk hjn (by omega) hpre hsuf hpos
      have hnew : OK w f m
          ⟨some (nbrN w x (bAt m ((j0 + (bn m - left)) % bn m)).1),
            some (some (revN w x (bAt m ((j0 + (bn m - left)) % bn m)).1)), none⟩
          (.cyc true (((j0 + (bn m - left)) % bn m + 1) % bn m) (left - 1) ::
            [.bGo j0 lp, .mainLoop]) := by
        refine ⟨j0, lp, htm, hk, hjn, by omega, ⟨x0, hbs⟩, ?_⟩
        rw [ite_eq_left rfl]
        refine ⟨rfl, ?_, _, rfl, ?_⟩
        · rw [Nat.mod_add_mod]
          congr 1
          omega
        · rw [show bn m - (left - 1) = bn m - left + 1 by omega]
          exact hB
      exact TokensPortsScan.post_go w b x ent none [] _ _ hA hxb htr (hab' _ habf) f hf
        (TokensPortsScan.ok_tr w f hnew rfl rfl rfl rfl)

/-- **Alg. 3 l. 6–8 (p. 34): the wait between the two halves of the cycle keeps the positional
invariant.** The frame `bWait o` stands at `swPos j₀`, the end of the backward cycle of the
checked position `j₀`, with `o` the checked port of step `j₀`. It requests no move: either it
leaves the memory unchanged, or it pops itself and the forward cycle `cyc true j₀ |β|` starts
at `fwdPos j₀ 0 = swPos j₀`. -/
theorem frameOK_bWait (w : GraphInst) (o : ℕ) : FrameOK w (.bWait o) := by
  intro b N Δ x ent m T v hb hdeg hent hinv
  have hinv' := hinv
  obtain ⟨hxb, hpe, htr, hen, hab, f, hf, hok⟩ := hinv'
  have hok' : OK w f m ⟨some x, some ent, some m.trace⟩ (.bWait o :: T) :=
    TokensPortsScan.ok_tr w f hok rfl rfl rfl rfl
  have habf := TokensPortsExplore.abort_false_of m (.bWait o) _ (by simp [StaleFr])
    (fun _ h => by cases h) (fun _ h => by cases h) hab
  obtain ⟨j0, lp, ho, hT, htm, hk, hjn, ⟨x0, hbs⟩, y, hy, hsw⟩ := hok'
  subst hT
  obtain rfl := Option.some.inj hy
  simp only [step1]
  split_ifs with htk
  · exact hinv
  · refine ⟨hxb, hpe, htr, hen, TokensPortsExplore.abortOK_of_false _ habf, f, hf, ?_⟩
    refine ⟨j0, lp, htm, hk, hjn, le_refl _, ⟨x0, hbs⟩, ?_⟩
    rw [ite_eq_left rfl]
    refine ⟨rfl, ?_, x, rfl, ?_⟩
    · show j0 = (j0 + (bn m - bn m)) % bn m
      rw [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt hjn]
    · show fwdPos w m j0 (bn m - bn m) = some x
      unfold fwdPos
      rw [Nat.sub_self, Nat.add_zero, ite_eq_left hjn]
      exact hsw

end MobilityMatters.Survey.BlackHoleSearch.TokensPortsCycle
