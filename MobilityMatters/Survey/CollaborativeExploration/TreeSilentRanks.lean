module

public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentHardTree

@[expose] public section

/-!
# Bounded isolated frontier probes for the count-blind tree adversary

Item 4 of the dependency table of `proof/silent-tree-lower-design.md` (§4.3): for a prefix
`p` of continuations and a label `i`, run the agent of label `i` alone on the frontier dummy
`frontierPorts s p` through the deadline `H = k s · s - 1`, record the first visit of each
frontier child (`dummyFirst`, or `H + 1` if there is none), and rank the slots by the
lexicographic key `(dummyFirst, slot)` (`probeRanks`).  The rank is a permutation even when
the agent never probes some children; `probeRanks_predecessors` says that a child seen by
the deadline with rank at least `q` has at least `q` children visited strictly before it.
-/
namespace MobilityMatters.Survey.CollaborativeExploration.TreeSilentRanks

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentAdversary
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentHardTree

/-- The position of the isolated agent of label `i` on the dummy of the prefix `p`. -/
noncomputable def dummyPos (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) (t : ℕ) : Node s :=
  if hs : 1 ≤ s then
    (localRun (u := u) (frontierPorts s p hs) (root s) i.val t).1.1
  else root s

/-- The slot at the frontier; the fallback is used only for overlong prefixes. -/
def frontier (s : ℕ) (p : List (Choice s)) (c : Choice s) : Node s :=
  if h : p.length < m s then Sum.inr (Sum.inl (⟨p.length, h⟩, c)) else root s

/-- The first round, through the deadline, at which the isolated agent of label `i` is at the
frontier child `c` of the dummy of `p`; `deadline s + 1` if there is none. -/
noncomputable def dummyFirst (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) (c : Choice s) : ℕ := by
  classical
  exact if p.length < m s then
    if h : ∃ t, t ≤ deadline s ∧ dummyPos u s p i t = frontier s p c then
      Nat.find h else deadline s + 1
    else deadline s + 1

/-- If `dummyFirst u s p i c <= deadline s`, so the value is not the `deadline s + 1` fallback, then the isolated agent of label `i` is at the frontier child `frontier s p c` of the dummy of `p` at round `dummyFirst u s p i c`. -/
theorem dummyFirst_spec (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) (c : Choice s) (h : dummyFirst u s p i c ≤ deadline s) :
    dummyPos u s p i (dummyFirst u s p i c) = frontier s p c := by
  classical
  by_cases hlen : p.length < m s
  · by_cases hex : ∃ t, t ≤ deadline s ∧ dummyPos u s p i t = frontier s p c
    · simpa [dummyFirst, hlen, hex] using (Nat.find_spec hex).2
    · simp [dummyFirst, hlen, hex] at h
  · simp [dummyFirst, hlen] at h

/-- If `p.length < m s`, `t <= deadline s`, and `dummyPos u s p i t = frontier s p c`, then the first such round `dummyFirst u s p i c` is no later than `t`. -/
theorem dummyFirst_le_of_visit (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) (c : Choice s) (t : ℕ) (hlen : p.length < m s) (ht : t ≤ deadline s)
    (hv : dummyPos u s p i t = frontier s p c) : dummyFirst u s p i c ≤ t := by
  classical
  have hex : ∃ t, t ≤ deadline s ∧ dummyPos u s p i t = frontier s p c := ⟨t, ht, hv⟩
  simpa [dummyFirst, hlen, hex] using Nat.find_min' hex ⟨ht, hv⟩

/-- The distinct lexicographic first-visit keys. -/
noncomputable def probeKey (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) (c : Choice s) : Lex (ℕ × Choice s) :=
  toLex (dummyFirst u s p i c, c)

/-- For fixed `u`, `s`, `p` and `i`, the lexicographic key `probeKey u s p i` is injective in the frontier child `c`: distinct children receive distinct keys, since the second component of the key recovers `c`. -/
theorem probeKey_injective (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) : Function.Injective (probeKey u s p i) := by
  intro c d h
  exact congrArg (fun x => (ofLex x).2) h

/-- The `Finset` of lexicographic first-visit keys `probeKey u s p i c` as `c` ranges over all frontier children `Choice s`. -/
noncomputable def probeKeys (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) : Finset (Lex (ℕ × Choice s)) :=
  Finset.univ.image (probeKey u s p i)

/-- The finset `probeKeys u s p i` has cardinality `b s`, because `probeKey u s p i` is injective and the image is taken over all of `Choice s`. -/
theorem probeKeys_card (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) : (probeKeys u s p i).card = b s := by
  classical
  rw [probeKeys, Finset.card_image_of_injective _ (probeKey_injective u s p i)]
  simp

/-- An equivalence between frontier children `Choice s` and the finset `probeKeys u s p i`, sending each child `c` to its key `probeKey u s p i c` regarded as an element of that finset. -/
noncomputable def keyEquiv (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) : Choice s ≃ (probeKeys u s p i) := by
  classical
  let f : Choice s → (probeKeys u s p i) := fun c =>
    ⟨probeKey u s p i c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro c d h
    exact probeKey_injective u s p i (congrArg Subtype.val h)
  · intro x
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp x.property
    exact ⟨c, Subtype.ext hc⟩

/-- **The rank of each frontier slot** for the prefix `p` and the label `i`: its position in
the order of the keys `(dummyFirst, slot)`; a permutation of the slots. -/
noncomputable def probeRanks (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) : Equiv.Perm (Choice s) :=
  (keyEquiv u s p i).trans
    (Fintype.orderIsoFinOfCardEq (probeKeys u s p i)
      (by simpa using probeKeys_card u s p i)).symm.toEquiv

/-- If `dummyFirst u s p i c <= deadline s`, then the prefix is not overlong: `p.length < m s`. Otherwise `dummyFirst` would take the fallback value `deadline s + 1`. -/
theorem dummyFirst_length (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) (c : Choice s) (h : dummyFirst u s p i c ≤ deadline s) :
    p.length < m s := by
  classical
  by_contra hlen
  simp [dummyFirst, hlen] at h

/-- When `c` is seen by the deadline (`dummyFirst u s p i c <= deadline s`) and `dummyFirst u s p i c = dummyFirst u s p i d`, then `c = d`: two distinct children cannot share the same first-visit round, as the agent is at only one frontier child at that round. -/
theorem dummyFirst_injective_at_seen (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) (c d : Choice s)
    (hc : dummyFirst u s p i c ≤ deadline s)
    (he : dummyFirst u s p i c = dummyFirst u s p i d) : c = d := by
  have hd : dummyFirst u s p i d ≤ deadline s := by omega
  have hv := dummyFirst_spec u s p i c hc
  have hv' := dummyFirst_spec u s p i d hd
  rw [he] at hv
  have hf : frontier s p c = frontier s p d := hv.symm.trans hv'
  have hlen := dummyFirst_length u s p i c hc
  simpa [frontier, hlen] using hf

/-- The rank comparison `probeRanks u s p i c < probeRanks u s p i d` holds exactly when `c` precedes `d` lexicographically by first visit: either `dummyFirst u s p i c < dummyFirst u s p i d`, or the first-visit rounds are equal and `c < d`. -/
theorem probeRanks_lt (u : GraphUniformProgram) (s : ℕ) (p : List (Choice s))
    (i : Fin (k s)) (c d : Choice s) :
    probeRanks u s p i c < probeRanks u s p i d ↔
      dummyFirst u s p i c < dummyFirst u s p i d ∨
      dummyFirst u s p i c = dummyFirst u s p i d ∧ c < d := by
  classical
  have h := (Fintype.orderIsoFinOfCardEq (probeKeys u s p i)
      (by simpa using probeKeys_card u s p i)).symm.lt_iff_lt
      (x := keyEquiv u s p i c) (y := keyEquiv u s p i d)
  change (probeRanks u s p i c < probeRanks u s p i d ↔
      probeKey u s p i c < probeKey u s p i d) at h
  simpa [probeKey, Prod.Lex.toLex_lt_toLex] using h

/-- If `c` is seen by the deadline and its rank satisfies `q s <= (probeRanks u s p i c).val`, then at least `q s` frontier children `c'` are visited strictly before `c`, i.e. `dummyFirst u s p i c' < dummyFirst u s p i c`. -/
theorem probeRanks_predecessors (u : GraphUniformProgram) (s : ℕ)
    (p : List (Choice s)) (i : Fin (k s)) (c : Choice s)
    (hseen : dummyFirst u s p i c ≤ deadline s)
    (hlate : q s ≤ (probeRanks u s p i c).val) :
    q s ≤ (Finset.univ.filter fun c' : Choice s =>
      dummyFirst u s p i c' < dummyFirst u s p i c).card := by
  classical
  let R := probeRanks u s p i
  let A : Finset (Choice s) := Finset.univ.filter fun c' => R c' < R c
  let B : Finset (Choice s) := Finset.univ.filter fun c' =>
    dummyFirst u s p i c' < dummyFirst u s p i c
  have hcard : A.card = (R c).val := by
    calc
      A.card = (Finset.Iio (R c)).card := by
        apply Finset.card_bij (fun x _ => R x)
        · intro x hx; simpa [A] using hx
        · intro x hx y hy h; exact R.injective h
        · intro y hy
          refine ⟨R.symm y, ?_, by simp⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa using hy
      _ = (R c).val := Fin.card_Iio _
  have hsub : A ⊆ B := by
    intro d hd
    have hd' : R d < R c := by simpa [A] using hd
    have horder := (probeRanks_lt u s p i d c).1 hd'
    have hstrict : dummyFirst u s p i d < dummyFirst u s p i c := by
      rcases horder with h | ⟨he, hlt⟩
      · exact h
      · have heq := dummyFirst_injective_at_seen u s p i c d hseen he.symm
        subst d
        exact False.elim (lt_irrefl _ hlt)
    simpa [B] using hstrict
  have := Finset.card_le_card hsub
  dsimp [R] at hcard
  change q s ≤ B.card
  omega

end MobilityMatters.Survey.CollaborativeExploration.TreeSilentRanks
