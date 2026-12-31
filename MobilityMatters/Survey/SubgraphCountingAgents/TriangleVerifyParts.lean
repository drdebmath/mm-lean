module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

@[expose] public section

/-!
# the verify phase in two parts: neighbour check, then convergecast and broadcast (hub task #2307 split)

[Chand2026Triangle] §IV: the verify phase of one guess epoch (`TriangleEpochParts.VerifyCert`)
for the size guess `N = 2 ^ j` runs as two fixed-length phases.

* **Check** (`CheckCert`): from the build data `EpData` (satisfying `EpInv`) at dispersed homes,
  every agent with data sweeps all its ports and ends at home with its data and a flag
  (`chkCode`).  A raised flag (`ChkSound`) certifies data of depth `< N` and that every
  neighbouring node hosts an agent with data of the same leader.  Once `n ≤ N` and all agents
  share one leader, every flag is raised.
* **Cast** (`CastCert`): from the data and flags, a convergecast of the flags (AND) by depth
  slots to each root, the root's decision and its broadcast by depth slots; the verdict is
  common (all `none`, or a `SpanTree` with parent ports and child counts), and never `none`
  when every flag is raised.
* `epCode_size_le`: under `EpInv` the build code of an agent has `O(D + log₂ n)` bits (depths
  are `< n` and leaders are labels).

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV (check output) | `chkCode`, `ChkSound` | DEFINED |
| [Chand2026Triangle] §IV (check phase contract) | `CheckCert` | DEFINED |
| [Chand2026Triangle] §IV (convergecast/broadcast contract) | `CastCert` | DEFINED |
| size of the build code under `EpInv` | `epCode_size_le` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

/-- The register after the check phase: the build code paired with the flag bit. -/
def chkCode {D : ℕ} (d : EpData D) (f : Bool) : ℕ := Nat.pair (epCode d) f.toNat

/-- What a raised flag certifies for the guess `N`: data of depth `< N`, and every port of the
home leads to a node whose agent has data with the same leader. -/
def ChkSound (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n) (N : ℕ)
    (dat : Fin k → EpData w.D) (flag : Fin k → Bool) : Prop :=
  ∀ i, flag i = true → ∃ L d p, dat i = some (L, d, p) ∧ d < N ∧
    ∀ q : Fin w.D, q.val < w.G.degree (home i) →
      ∃ i', home i' = w.G.nbr (home i) q ∧ ∃ d' p', dat i' = some (L, d', p')

/-- **The check phase** for the guess `N = 2 ^ j`: exactly `len j` rounds from the build data
at dispersed homes; every agent home at the end with `phaseLight D (chkCode (dat i) (flag i))`;
raised flags are sound (`ChkSound`); all flags raised once `n ≤ 2 ^ j` and all agents share one
leader; registers within `C·(D·(j + log₂ n)) + C` bits. -/
def CheckCert (rule : ℕ → TRule 1) (len : ℕ → ℕ) (C : ℕ) : Prop :=
  (∀ j, len j ≤ C * (2 ^ j * j ^ 2) + C) ∧
  ∀ (j : ℕ) (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun (rule j) w k)
    (dat : Fin k → EpData w.D), 2 ≤ w.n →
    Function.Bijective (R.pos 0) → EpInv w (R.pos 0) R.lab dat →
    (∀ i, R.lt 0 i = phaseLight w.D (epCode (dat i)) (some (R.lab i))) →
    (∀ t ≤ len j, ∀ i, Nat.size (R.lt t i).reg ≤ C * (w.D * (j + Nat.log2 w.n)) + C) ∧
    (∀ i, R.pos (len j) i = R.pos 0 i) ∧
    ∃ flag : Fin k → Bool,
      (∀ i, R.lt (len j) i = phaseLight w.D (chkCode (dat i) (flag i)) (some (R.lab i))) ∧
      ChkSound w (R.pos 0) (2 ^ j) dat flag ∧
      (w.n ≤ 2 ^ j → (∃ L, ∀ i, ∃ d p, dat i = some (L, d, p)) → ∀ i, flag i = true)

/-- **The convergecast/broadcast phase** for the guess `N = 2 ^ j`: exactly `len j` rounds from
the data and sound flags at dispersed homes; every agent home at the end; a common verdict (all
`none`, or a rooted spanning tree on the homes with every verdict its parent port and child
count); never `none` when every flag is raised; registers within `C·(D·(j + log₂ n)) + C`
bits. -/
def CastCert (rule : ℕ → TRule 1) (len : ℕ → ℕ)
    (out : ∀ D, TMem 1 D → Option (Option (Fin D) × ℕ)) (C : ℕ) : Prop :=
  (∀ j, len j ≤ C * (2 ^ j * j ^ 2) + C) ∧
  ∀ (j : ℕ) (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun (rule j) w k)
    (dat : Fin k → EpData w.D) (flag : Fin k → Bool), 2 ≤ w.n →
    Function.Bijective (R.pos 0) → EpInv w (R.pos 0) R.lab dat →
    ChkSound w (R.pos 0) (2 ^ j) dat flag →
    (∀ i, R.lt 0 i = phaseLight w.D (chkCode (dat i) (flag i)) (some (R.lab i))) →
    (∀ t ≤ len j, ∀ i, Nat.size (R.lt t i).reg ≤ C * (w.D * (j + Nat.log2 w.n)) + C) ∧
    (∀ i, R.pos (len j) i = R.pos 0 i) ∧
    ((∀ i, out w.D (R.lt (len j) i) = none) ∨
      ∃ (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ),
        SpanTree w (R.pos 0) par nch ∧ ∀ i, out w.D (R.lt (len j) i) = some (par i, nch i)) ∧
    ((∀ i, flag i = true) → ∀ i, out w.D (R.lt (len j) i) ≠ none)

/-- Walking up parent ports: an agent with data `(L, d, _)` has, for every `m ≤ d`, an agent
with data `(L, d - m, _)`. -/
private theorem vpAncestor (w : GraphAgentInstance) {k : ℕ} {home : Fin k → Fin w.n}
    {lab : Fin k → ℕ} {dat : Fin k → EpData w.D} (hinv : EpInv w home lab dat)
    {i : Fin k} {L d : ℕ} {p : Option (Fin w.D)} (hi : dat i = some (L, d, p)) :
    ∀ m, m ≤ d → ∃ i' p', dat i' = some (L, d - m, p') := by
  intro m
  induction m with
  | zero => intro _; exact ⟨i, p, by simpa using hi⟩
  | succ m ih =>
    intro hm
    obtain ⟨i', p', hi'⟩ := ih (by omega)
    obtain ⟨hroot, -, hpar⟩ := hinv i' L (d - m) p' hi'
    cases p' with
    | none => exact absurd (hroot.mp rfl) (by omega)
    | some q =>
      obtain ⟨-, i'', -, p'', hi''⟩ := hpar q rfl
      exact ⟨i'', p'', by rw [hi'']; congr 3⟩

/-- The build code is below `2 ^ (4P + 1)` once the leader and depth are below `2 ^ P`
and `D ≤ P`. -/
private theorem vpCode_lt {D P L d : ℕ} (p : Option (Fin D)) (hD : D ≤ P) (hL : L < 2 ^ P)
    (hd : d < 2 ^ P) : epCode (some (L, d, p)) < 2 ^ (2 * (2 * P) + 1) := by
  have hL2 : L < 2 ^ (2 * P) := hL.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hD2 : D < 2 ^ P := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hD)
  cases p with
  | none =>
    have hout := pair_lt_two_pow hL2 (pair_lt_two_pow hd (show 0 < 2 ^ P by positivity))
    simp only [epCode]
    rw [pow_succ]
    omega
  | some q =>
    have hout := pair_lt_two_pow hL2 (pair_lt_two_pow hd (show q.val + 1 < 2 ^ P by omega))
    simp only [epCode]
    rw [pow_succ]
    omega

/-- Under `EpInv` (depths are `< k = n`, leaders are labels `< k + k²`, ports `< D`) the build
code of every agent has at most `16·(D + log₂ n) + 16` bits. -/
theorem epCode_size_le (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (lab : Fin k → ℕ) (dat : Fin k → EpData w.D) (hinv : EpInv w home lab dat)
    (hkn : k = w.n) (hlabk : ∀ i, lab i < k + k ^ 2) (i : Fin k) :
    Nat.size (epCode (dat i)) ≤ 16 * (w.D + Nat.log2 w.n) + 16 := by
  rcases hdi : dat i with _ | ⟨L, d, p⟩
  · simp [epCode]
  have hanc := vpAncestor w hinv hdi
  -- depth bound
  have hdk : d < k := by
    have hex : ∀ e : Fin (d + 1), ∃ i' p', dat i' = some (L, e.val, p') := by
      intro e
      obtain ⟨i', p', h⟩ := hanc (d - e.val) (by omega)
      exact ⟨i', p', by rw [h]; congr 3; omega⟩
    choose f pf hf using hex
    have hinj : Function.Injective f := by
      intro a b hab
      have h := (hf a).symm.trans (hab ▸ hf b)
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Fin.ext h.2.1
    have := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at this
    omega
  -- leader bound
  have hLk : L < k + k ^ 2 := by
    obtain ⟨i0, p0, h0⟩ := hanc d le_rfl
    rw [Nat.sub_self] at h0
    obtain ⟨-, hlab, -⟩ := hinv i0 L 0 p0 h0
    rw [hlab rfl]; exact hlabk i0
  subst hkn
  set n := w.n
  set l := Nat.log2 n
  set P := w.D + 2 * l + 3
  have hk1 : 1 ≤ n := by have := i.isLt; omega
  have hnl : n < 2 ^ (l + 1) := Nat.lt_log2_self
  have hpow (s : ℕ) (hs : s ≤ P) : 2 ^ s ≤ (2 : ℕ) ^ P := Nat.pow_le_pow_right (by decide) hs
  have hnP : n < 2 ^ P := hnl.trans_le (hpow _ (by omega))
  have hLP : L < 2 ^ P := by
    have hsq : n ^ 2 < 2 ^ (l + 1) * 2 ^ (l + 1) := by
      rw [sq]; exact Nat.mul_lt_mul'' hnl hnl
    have h2 : n + n ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    have h3 : 2 * (2 ^ (l + 1) * 2 ^ (l + 1)) = 2 ^ (2 * l + 3) := by ring
    calc L < n + n ^ 2 := hLk
      _ ≤ 2 * n ^ 2 := h2
      _ < 2 * (2 ^ (l + 1) * 2 ^ (l + 1)) := by omega
      _ = 2 ^ (2 * l + 3) := h3
      _ ≤ 2 ^ P := hpow _ (by omega)
  have hsz : Nat.size (epCode (some (L, d, p))) ≤ 2 * (2 * P) + 1 :=
    Nat.size_le.mpr (vpCode_lt p (by omega) hLP (hdk.trans hnP))
  exact hsz.trans (by omega)

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts
