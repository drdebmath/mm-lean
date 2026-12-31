module

public import MobilityMatters.Survey.ConsensusAmoebots.MajorityQtmcTree

@[expose] public section

/-!
# The repaired algorithm QTMC: runs of the model and the election trees

Hub task 6819.  Source: [DiLuna2026Consensus] (`DiLuna2026Consensus.pdf`), Lemma 11 (p. 25) and pp. 17-18, for
the REPAIRED rule of `MajorityQtmc.lean` (ours; Theorem 16 is false for the rule as printed).

| Source | Lean name | Status |
|---|---|---|
| Epochs of a run (p. 5): a measure that drops at each change bounds the time | `reaches` | PROVED for every algorithm of the model |
| A configuration of the subtree and leader phases as a configuration on the trees (pp. 17-18) | `abs`, `Fit`, `Pend` | DEFINED |
| The rule on views does what the rules on the trees say (P1; implicit in the source) | `ViewsAreTrees`, `viewsAreTrees` | PROVED for the repaired rule |
| The view in the coordinates of the observer (pp. 4-5) | `localize` | PROVED |
| Lemma 11 (p. 25): the election ends with one leader or three, all `cl,e` | `ElectionEnds` | DEFINED here as a statement; PROVED in `MajorityQtmcElect.lean` (`electionEnds`) |

P1 is proved for all configurations that fit election trees and satisfy the invariant `Geo.Good`, for each
frame with the common chirality.  The proof goes by the kind of the observer: `fine_deep` (father no leader),
`fine_out` and `fine_kid` (child of a leader, expanded or contracted), `fine_root_exp`, `fine_root_le` and
`out_root_con` (leaders).
-/

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open scoped Classical
noncomputable section

/-! ## Runs of any algorithm -/

variable {w : MatterInstance} {K : Kind} {a : Algo}


/-- The configurations of a run. -/
abbrev St (K : Kind) (a : Algo) (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : CState (Fin w.n) a.q :=
  crun a K.lumi w r t

/-- The action that `i` would decide at time `t`. -/
abbrev ch (K : Kind) (a : Algo) (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) (i : Fin w.n) : Act a.q Node :=
  chosen a K.lumi r.orient (St K a w r t) i

variable {r : Silbot.Run (Fin w.n)}

/-- Shape, colour and declaration of `i` do not change in the step from `t`. -/
def Kept (K : Kind) (a : Algo) (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) (i : Fin w.n) : Prop :=
  (St K a w r (t + 1)).shape i = (St K a w r t).shape i ∧
    (St K a w r (t + 1)).colour i = (St K a w r t).colour i ∧ (St K a w r (t + 1)).done i = (St K a w r t).done i

theorem step_cases (hr : Adm K a w r) (t : ℕ) (i : Fin w.n) :
    (r.ev t ≠ .look i ∧ r.ev t ≠ .move i ∧ Kept K a w r t i ∧
      (St K a w r (t + 1)).pending i = (St K a w r t).pending i) ∨
    (r.ev t = .look i ∧ (St K a w r t).pending i = none ∧ Kept K a w r t i ∧
      (St K a w r (t + 1)).pending i = some (ch K a w r t i)) ∨
    (r.ev t = .move i ∧ ∃ p, (St K a w r t).pending i = some p ∧
      (St K a w r (t + 1)).pending i = none ∧
      ((nextShape (St K a w r t).shape i p.mv = none ∧ Kept K a w r t i) ∨
        ∃ x, nextShape (St K a w r t).shape i p.mv = some x ∧ (St K a w r (t + 1)).shape i = x ∧
          (St K a w r (t + 1)).colour i = p.recolour.getD ((St K a w r t).colour i) ∧
          (St K a w r (t + 1)).done i = ((St K a w r t).done i || p.halt))) := by
  have hs : St K a w r (t + 1) = (St K a w r t).step a K.lumi r.orient (r.ev t) := rfl
  have hph := hr.2.2 t
  unfold Kept
  rw [hs]
  cases hev : r.ev t with
  | idle => exact Or.inl ⟨by simp, by simp, ⟨rfl, rfl, rfl⟩, rfl⟩
  | look k =>
    have hp : (St K a w r t).pending k = none := (hph k).1 hev
    have e : CState.step a K.lumi r.orient (St K a w r t) (.look k) =
        ⟨(St K a w r t).shape, (St K a w r t).colour, Function.update (St K a w r t).pending k
          (some (chosen a K.lumi r.orient (St K a w r t) k)), (St K a w r t).done⟩ := by
      simp only [CState.step]
      split
      · rfl
      · next h => exact absurd hp h
    rw [e]
    by_cases hk : i = k
    · subst hk
      exact Or.inr (Or.inl ⟨rfl, hp, ⟨rfl, rfl, rfl⟩, Function.update_self ..⟩)
    · exact Or.inl ⟨fun h => hk (by injection h with h; exact h.symm), by simp, ⟨rfl, rfl, rfl⟩,
        Function.update_of_ne hk ..⟩
  | move k =>
    have hp : (St K a w r t).pending k ≠ none := (hph k).2 hev
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hp
    simp only [CState.step, hp]
    by_cases hk : i = k
    · subst hk
      refine Or.inr (Or.inr ⟨rfl, p, hp, ?_⟩)
      cases hn : nextShape (St K a w r t).shape i p.mv with
      | none => exact ⟨Function.update_self .., Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      | some x =>
        exact ⟨Function.update_self .., Or.inr ⟨x, rfl, Function.update_self ..,
          Function.update_self .., Function.update_self ..⟩⟩
    · refine Or.inl ⟨by simp, fun h => hk (by injection h with h; exact h.symm), ?_⟩
      cases hn : nextShape (St K a w r t).shape k p.mv with
      | none => exact ⟨⟨rfl, rfl, rfl⟩, Function.update_of_ne hk ..⟩
      | some x => exact ⟨⟨Function.update_of_ne hk .., Function.update_of_ne hk ..,
          Function.update_of_ne hk ..⟩, Function.update_of_ne hk ..⟩

/-- A pending action was decided at an earlier Look; the particle itself has not changed since. -/
theorem pend_look (hr : Adm K a w r) {t : ℕ} {i : Fin w.n} {p : Act a.q Node}
    (h : (St K a w r t).pending i = some p) :
    ∃ l < t, r.ev l = .look i ∧ p = ch K a w r l i ∧
      (St K a w r t).shape i = (St K a w r l).shape i ∧ (St K a w r t).colour i = (St K a w r l).colour i := by
  induction t with
  | zero => cases h
  | succ t ih =>
    rcases step_cases hr t i with ⟨-, -, hk, h'⟩ | ⟨hl, -, hk, h'⟩ | ⟨-, _, -, h', -⟩
    · rw [h'] at h
      obtain ⟨l, h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨l, by omega, h2, h3, hk.1.trans h4, hk.2.1.trans h5⟩
    · rw [h'] at h
      cases h
      exact ⟨t, by omega, hl, rfl, hk.1, hk.2.1⟩
    · rw [h'] at h; cases h

theorem pend_persist (hr : Adm K a w r) {i : Fin w.n} {p : Act a.q Node} {u : ℕ}
    (h : (St K a w r u).pending i = some p) (n : ℕ) (hn : ∀ v, u ≤ v → v < u + n → r.ev v ≠ .move i) :
    (St K a w r (u + n)).pending i = some p ∧ (St K a w r (u + n)).shape i = (St K a w r u).shape i ∧
      (St K a w r (u + n)).colour i = (St K a w r u).colour i := by
  induction n with
  | zero => exact ⟨h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun v hv hv' => hn v hv (by omega)
    rcases step_cases hr (u + n) i with ⟨-, -, hk, h'⟩ | ⟨-, h', -⟩ | ⟨h', -⟩
    · exact ⟨h'.trans h1, hk.1.trans h2, hk.2.1.trans h3⟩
    · rw [h1] at h'; cases h'
    · exact absurd h' (hn _ (by omega) (by omega))

/-- The first Move of `i` from `u` on carries out what is pending at `u`. -/
theorem first_move (hr : Adm K a w r) {i : Fin w.n} {p : Act a.q Node} {u m : ℕ}
    (h : (St K a w r u).pending i = some p) (hum : u ≤ m) (hm : r.ev m = .move i) :
    ∃ m', u ≤ m' ∧ m' ≤ m ∧ r.ev m' = .move i ∧ (St K a w r m').pending i = some p ∧
      (St K a w r m').shape i = (St K a w r u).shape i ∧ (St K a w r m').colour i = (St K a w r u).colour i := by
  have hex : ∃ v, u ≤ v ∧ r.ev v = .move i := ⟨m, hum, hm⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h1
  have := pend_persist hr h n fun v hv hv' hev => Nat.find_min hex (by omega) ⟨hv, hev⟩
  rw [← hn] at this
  exact ⟨_, h1, Nat.find_min' hex ⟨hum, hm⟩, h2, this⟩

/-- A complete activation of `i` inside an epoch. -/
theorem activation (hr : Adm K a w r) {x y : ℕ} (he : Epoch r x y) (i : Fin w.n) :
    ∃ l m, x ≤ l ∧ l < m ∧ m < y ∧ r.ev m = .move i ∧
      (St K a w r m).pending i = some (ch K a w r l i) ∧
      (St K a w r m).shape i = (St K a w r l).shape i ∧ (St K a w r m).colour i = (St K a w r l).colour i := by
  obtain ⟨l, hl, m, hlm, hmb, h1, h2⟩ := he.2 i
  rcases step_cases hr l i with ⟨h, -⟩ | ⟨-, -, hk, hp⟩ | ⟨h, -⟩
  · exact absurd h1 h
  · obtain ⟨m', k1, k2, k3, k4, k5, k6⟩ := first_move hr hp hlm h2
    exact ⟨l, m', hl, k1, by omega, k3, k4, k5.trans hk.1, k6.trans hk.2.1⟩
  · rw [h1] at h; cases h

theorem exists_epoch (hf : Fair r) (x : ℕ) : ∃ y, Epoch r x y := by
  have h : ∀ i : Fin w.n, ∃ l ≥ x, ∃ m > l, r.ev l = .look i ∧ r.ev m = .move i := by
    intro i
    obtain ⟨l, hl, h1⟩ := (hf i x).1
    obtain ⟨m, hm, h2⟩ := (hf i (l + 1)).2
    exact ⟨l, hl, m, hm, h1, h2⟩
  choose l hl m hm h1 h2 using h
  refine ⟨Finset.univ.sup m + x + 1, by omega, fun i => ⟨l i, hl i, m i, hm i, ?_, h1 i, h2 i⟩⟩
  have := Finset.le_sup (f := m) (Finset.mem_univ i)
  omega

/-- The observable part of the configuration does not change in the step from `t`. -/
def Same (K : Kind) (a : Algo) (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : Prop :=
  ∀ i, Kept K a w r t i

/-- What the decision `p` of `i` does to the configuration `s`: something. -/
def Effective {n q : ℕ} (s : CState (Fin n) q) (i : Fin n) (p : Act q Node) : Prop :=
  ∃ x, nextShape s.shape i p.mv = some x ∧
    ¬ (x = s.shape i ∧ p.recolour.getD (s.colour i) = s.colour i ∧ (s.done i || p.halt) = s.done i)

/-- **An effective decision is carried out within one epoch**: something changes. -/
theorem changes (hr : Adm K a w r) {x y : ℕ} (he : Epoch r x y) {i : Fin w.n}
    (h : Effective (St K a w r x) i (ch K a w r x i)) : ∃ t, x ≤ t ∧ t < y ∧ ¬ Same K a w r t := by
  by_contra hno
  push Not at hno
  have hc : ∀ n, x + n ≤ y → (St K a w r (x + n)).shape = (St K a w r x).shape ∧
      (St K a w r (x + n)).colour = (St K a w r x).colour ∧ (St K a w r (x + n)).done = (St K a w r x).done := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hs := hno (x + n) (by omega) (by omega)
      exact ⟨(funext fun j => (hs j).1).trans h1, (funext fun j => (hs j).2.1).trans h2,
        (funext fun j => (hs j).2.2).trans h3⟩
  obtain ⟨l, m, h1, h2, h3, h4, h5, -, -⟩ := activation hr he i
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (h1.trans h2.le)
  obtain ⟨a1, a2, a3⟩ := hc u (by omega)
  obtain ⟨b1, b2, b3⟩ := hc v (by omega)
  have hch : ch K a w r (x + u) i = ch K a w r x i := by
    have hv : cview K.lumi (St K a w r (x + u)) i (r.orient i) = cview K.lumi (St K a w r x) i (r.orient i) := by
      unfold cview seenAt
      rw [a1, a2]
    unfold ch chosen
    rw [hv, a1]
  rw [hch] at h5
  obtain ⟨z, hz, hne⟩ := h
  have hs := hno (x + v) (by omega) h3 i
  rcases step_cases hr (x + v) i with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, p, hp, -, ⟨h, -⟩ | ⟨z', h6, h7, h8, h9⟩⟩
  · exact h h4
  · rw [h4] at h; cases h
  · rw [h5] at hp; cases hp
    rw [b1, hz] at h; cases h
  · rw [h5] at hp; cases hp
    rw [b1, hz] at h6; cases h6
    apply hne
    refine ⟨?_, ?_, ?_⟩
    · rw [← h7, hs.1, b1]
    · rw [← b2, ← h8, hs.2.1]
    · rw [← b3, ← h9, hs.2.2]

/-- **Termination by a measure**, from a time `t0` that is at most the end `u0` of epoch `k0` on.  `μ`
decreases whenever something changes before the goal `P`, and before the goal some decision is effective. -/
theorem reaches (hr : Adm K a w r) {P : ℕ → Prop} (μ : ℕ → ℕ) {t0 k0 u0 : ℕ} (h0 : t0 ≤ u0)
    (hu0 : Epochs r k0 u0)
    (hμ : ∀ t, t0 ≤ t → ¬ P t → P (t + 1) ∨ (Same K a w r t ∧ μ (t + 1) ≤ μ t) ∨ μ (t + 1) < μ t)
    (hP : ∀ t, t0 ≤ t → ¬ P t → ∃ i, Effective (St K a w r t) i (ch K a w r t i)) :
    ∃ t, t0 ≤ t ∧ P t ∧ ∃ k ≤ k0 + μ t0 + 1, ∃ u ≥ t, Epochs r k u := by
  -- the ends of the epochs after `u0`
  let β : ℕ → ℕ := fun k => Nat.rec u0 (fun _ a => Nat.find (exists_epoch (r := r) hr.2.1 a)) k
  have hE : ∀ k, Epoch r (β k) (β (k + 1)) := fun k => Nat.find_spec (exists_epoch hr.2.1 (β k))
  have hβ : ∀ k, Epochs r (k0 + k) (β k) := by
    intro k
    induction k with
    | zero => exact hu0
    | succ k ih => exact .next ih (hE k) fun u hu => Nat.find_min (exists_epoch hr.2.1 (β k)) hu
  have hge : ∀ k, t0 ≤ β k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact ih.trans (hE k).1.le
  by_contra hno
  push Not at hno
  have hnP : ∀ t, t0 ≤ t → t ≤ β (μ t0 + 1) → ¬ P t := fun t h1 h2 h =>
    hno t h1 h (k0 + (μ t0 + 1)) (by omega) _ h2 (hβ _)
  have hle : ∀ j k, j ≤ k → β j ≤ β k := by
    intro j k h
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (hE k).1.le
  have mono : ∀ t n, t0 ≤ t → t + n ≤ β (μ t0 + 1) → μ (t + n) ≤ μ t := by
    intro t n ht
    induction n with
    | zero => exact fun _ => le_rfl
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      rcases hμ (t + n) (by omega) (hnP _ (by omega) (by omega)) with h | h | h
      · exact absurd h (hnP _ (by omega) hn)
      · exact h.2.trans h1
      · exact h.le.trans h1
  have key : ∀ k, k ≤ μ t0 + 1 → μ (β k) + k ≤ μ t0 := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (hge 0)
      have := mono t0 n le_rfl (by rw [← hn]; exact hle _ _ (by omega))
      rw [← hn] at this; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hk' := hle (k + 1) _ hk
      obtain ⟨i, hi⟩ := hP _ (hge k) (hnP _ (hge k) (hle k (μ t0 + 1) (by omega)))
      obtain ⟨t, h2, h3, h4⟩ := changes hr (hE k) hi
      have h0t := (hge k).trans h2
      have h5 := ((hμ t h0t (hnP t h0t (by omega))).resolve_left (hnP _ (by omega) (by omega))).resolve_left
        fun h => h4 h.1
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le (show β k + n + 1 ≤ β (k + 1) by omega)
      have h6 := mono (β k) n (hge k) (by omega)
      have h7 := mono (β k + n + 1) n' (by omega) (by omega)
      rw [← hn'] at h7
      omega
  have := key (μ t0 + 1) le_rfl
  omega

end

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## Configurations of the model as configurations on the trees -/

section Abs
variable {n : ℕ} (G : Geo (Fin n)) (σ : CState (Fin n) 23)

/-- The target of an expanded leader. -/
noncomputable def ptrOf (x : Fin n) : Option (Fin n) :=
  if h : G.par x = none ∧ ∃ q, (σ.shape x).tail = some (σ.shape q).head then some h.2.choose else none

/-- The configuration on the trees that the configuration `σ` of the model stands for. -/
noncomputable def abs : SState (Fin n) where
  col v := hueOf (σ.colour v)
  ptr x := ptrOf G σ x
  out v := decide ((∃ f, G.par v = some f ∧ G.par f = none) ∧ (σ.shape v).tail ≠ none)

/-- The action of the model that a decision on the trees stands for. -/
def denote (δ : Dn (Fin n)) : Act 23 Node :=
  ⟨δ.re.map enc, match δ.mv with | .stay => .stay | .back => .back | .go q => .expand (σ.shape q).head, false⟩

/-- **The trees `G` fit the configuration `σ`**: the geometric part of the invariant of the subtree and
leader phases. -/
structure Fit : Prop where
  snd : Sound σ
  /-- a leader is expanded toward a particle -/
  rt : ∀ x y, G.par x = none → (σ.shape x).tail = some y → ∃ q, y = (σ.shape q).head
  /-- the leaders are pairwise adjacent -/
  rr : ∀ x y, G.par x = none → G.par y = none → x ≠ y → lattice.Adj (σ.shape x).head (σ.shape y).head
  /-- a father is adjacent -/
  af : ∀ v f, G.par v = some f → lattice.Adj (σ.shape v).head (σ.shape f).head
  /-- a particle whose father is no leader is expanded toward its father -/
  pf : ∀ v f g, G.par v = some f → G.par f = some g → (σ.shape v).tail = some (σ.shape f).head
  /-- a child of a leader is contracted or still expanded toward a leader -/
  kt : ∀ v f y, G.par v = some f → G.par f = none → (σ.shape v).tail = some y →
    ∃ x, G.par x = none ∧ y = (σ.shape x).head
  /-- the father of a particle next to two leaders (p. 18) -/
  cw : ∀ v f x, G.par v = some f → G.par f = none → G.par x = none → f ≠ x →
    lattice.Adj (σ.shape v).head (σ.shape x).head →
    (dirTo (σ.shape f).head (σ.shape x).head - dirTo (σ.shape f).head (σ.shape v).head).val <
      (dirTo (σ.shape x).head (σ.shape f).head - dirTo (σ.shape x).head (σ.shape v).head).val
  /-- the children are listed clockwise from the father -/
  ord : ∀ v f, G.par v = some f → (G.kids v).map (fun q => (σ.shape q).head) =
    (dirs.map fun k => (σ.shape v).head + dirVec (dirTo (σ.shape v).head (σ.shape f).head - k)).filter
      fun y => decide (∃ q ∈ G.kids v, (σ.shape q).head = y)
  /-- a contracted child of a leader has seen a leader that has left `cl,e` -/
  nle : ∀ v f, G.par v = some f → G.par f = none → (σ.shape v).tail = none →
    ∃ x, G.par x = none ∧ lattice.Adj (σ.shape v).head (σ.shape x).head ∧ (hueOf (σ.colour x)).isLe = false

/-- **The decisions that can be pending** in the subtree and leader phases: a child of a leader contracts
only if the leader toward which it is expanded has left `cl,e`. -/
def Pend (i : Fin n) (p : Act 23 Node) : Prop :=
  ∃ δ, G.Valid (abs G σ) i δ ∧ p = denote σ δ ∧ (δ.mv = .back → G.par i ≠ none →
    ∃ x, G.par x = none ∧ (σ.shape i).tail = some (σ.shape x).head ∧ (hueOf (σ.colour x)).isLe = false)

/-- **The end of the leader election** (Lemma 11, p. 25): one leader, or three pairwise adjacent ones; all
are contracted and coloured `cl,e`; all others are expanded and have their first colour. -/
structure Ready (w : MatterInstance) (G : Geo (Fin w.n)) (σ : CState (Fin w.n) 23) : Prop where
  fit : Fit G σ
  pos : ∀ i, (σ.shape i).head = (w.init i).head
  cont : ∀ x, G.par x = none → (σ.shape x).tail = none
  exp : ∀ v, G.par v ≠ none → (σ.shape v).tail ≠ none
  col : ∀ i, hueOf (σ.colour i) = if G.par i = none then .le (w.colour i) else .c (w.colour i)
  pend : ∀ i p, σ.pending i = some p → Pend G σ i p

end Abs

/-- **P1, stated**: in the subtree and leader phases the repaired rule decides on the view what the rules
on the trees say; where the trees demand an effective decision the rule gives one; and when the leaders can
decide, one of them does. -/
def ViewsAreTrees : Prop :=
  ∀ (n : ℕ) (G : Geo (Fin n)) (σ : CState (Fin n) 23) (o : Fin n → LocalOrientation), CommonChirality o →
    Fit G σ → G.Good (abs G σ) →
      (∀ i, Pend G σ i (chosen (qtmc repaired) true o σ i)) ∧
      (∀ i, G.Must (abs G σ) i → ∃ δ, G.Ok (abs G σ) i δ ∧ chosen (qtmc repaired) true o σ i = denote σ δ) ∧
      ∀ t, G.Final (abs G σ) t → ∃ i, chosen (qtmc repaired) true o σ i = denote σ ⟨some t, .stay⟩

/-- **P2, stated** (Lemma 11, p. 25, for the repaired rule): the leader election ends within `3 n + 1`
epochs, nobody has declared before, and all distances to a leader are at most `n`. -/
def ElectionEnds : Prop :=
  ∀ (w : MatterInstance), CAdmits w → ∀ r : Silbot.Run (Fin w.n), Adm majorityKind (qtmc repaired) w r →
    ∃ t G, Ready w G (crun (qtmc repaired) true w r t) ∧ (∀ v, G.depth v ≤ w.n) ∧
      (∀ s ≤ t, ∀ i, (crun (qtmc repaired) true w r s).done i = false) ∧
      ∃ k ≤ 3 * w.n + 1, ∃ u ≥ t, Epochs r k u

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## Views in coordinates -/

/-- The colour of a particle. -/
abbrev hc {n : ℕ} (σ : CState (Fin n) 23) (i : Fin n) : Hue := hueOf (σ.colour i)

/-- Below an ended father nobody acts. -/
theorem chk_end_rest : ∀ fc ∈ hues, fc.isEnd = true → ∀ b, ∀ s ∈ summs, coreH repaired fc (.E b) s = none := by
  decide +kernel

section View
variable {ι : Type} {σ : CState ι 23} {i j : ι} {o : LocalOrientation}

/-- The view of `i`. -/
noncomputable abbrev view (σ : CState ι 23) (i : ι) (o : LocalOrientation) : LMap := lmap (cview true σ i o)

/-- A particle within two hops is seen. -/
theorem view_at (hs : Sound σ) {z : Node} (hz : z ∈ ball) (h : (σ.shape j).head = (σ.shape i).head + vbPsi o z) :
    view σ i o z = some (cellOf σ i o j) := (lmap_iff hs z _).2 ⟨hz, j, h, rfl⟩

theorem view_self (hs : Sound σ) : view σ i o 0 = some (cellOf σ i o i) :=
  view_at hs (by decide) (by rw [vbPsi_zero, add_zero])

/-- What is seen is a particle. -/
theorem view_some (hs : Sound σ) {z : Node} {c : LCell} (h : view σ i o z = some c) :
    ∃ j, (σ.shape j).head = (σ.shape i).head + vbPsi o z ∧ c = cellOf σ i o j := ((lmap_iff hs z c).1 h).2

/-- A neighbour is seen next to the observer. -/
theorem adj_loc (h : lattice.Adj (σ.shape i).head (σ.shape j).head) (o : LocalOrientation) :
    ∃ d, (σ.shape j).head = (σ.shape i).head + vbPsi o (dirVec d) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, rfl⟩ := vb_toGlobal_surj o e
  exact ⟨d, by rw [he, vbPsi_dirVec]⟩

theorem mem_nb {m : LMap} {y z : Node} : y ∈ nb m z ↔ (∃ d, z + dirVec d = y) ∧ (m y).isSome = true := by
  simp only [nb, List.mem_filter, List.mem_map]
  exact and_congr_left fun _ => ⟨fun ⟨d, _, h⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨d, mem_dirs d, h⟩⟩

/-- The nodes next to the observer are the neighbours. -/
theorem nb_zero (hs : Sound σ) {y : Node} : y ∈ nb (view σ i o) 0 ↔
    ∃ j, lattice.Adj (σ.shape i).head (σ.shape j).head ∧ (σ.shape j).head = (σ.shape i).head + vbPsi o y ∧
      view σ i o y = some (cellOf σ i o j) := by
  rw [mem_nb]
  constructor
  · rintro ⟨⟨d, rfl⟩, h⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨j, h1, rfl⟩ := view_some hs hc
    refine ⟨j, ⟨o.toGlobal d, ?_⟩, h1, hc⟩
    rw [h1, zero_add, vbPsi_dirVec]
  · rintro ⟨j, h1, h2, h3⟩
    obtain ⟨d, hd⟩ := adj_loc h1 o
    exact ⟨⟨d, by rw [zero_add]; exact psi_cancel o _ (hd.symm.trans h2)⟩, by rw [h3]; rfl⟩

theorem con_self (hs : Sound σ) : con (view σ i o) 0 = decide ((σ.shape i).tail = none) := by
  simp only [con, view_self hs, cellOf]
  cases (σ.shape i).tail <;> simp

end View

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter Formalization
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## Decisions on the trees are carried out in the model -/

section Exec
variable {n : ℕ} {G : Geo (Fin n)} {σ σ' : CState (Fin n) 23} {i : Fin n} {δ : Dn (Fin n)}

theorem ptr_iff (hs : Sound σ) {x q : Fin n} :
    (abs G σ).ptr x = some q ↔ G.par x = none ∧ (σ.shape x).tail = some (σ.shape q).head := by
  change ptrOf G σ x = some q ↔ _
  unfold ptrOf
  split
  · next h =>
    have h1 := h.2.choose_spec
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨h.1, h1⟩
    · rintro ⟨-, h2⟩; exact hs.inj _ _ (Option.some.inj (h1.symm.trans h2))
  · next h =>
    constructor
    · intro e; cases e
    · intro e; exact absurd ⟨e.1, q, e.2⟩ h

theorem out_iff {v : Fin n} : (abs G σ).out v = true ↔
    (∃ f, G.par v = some f ∧ G.par f = none) ∧ (σ.shape v).tail ≠ none := by
  simp only [abs, decide_eq_true_eq]

/-- A contracted leader. -/
theorem root_tail (hF : Fit G σ) {x : Fin n} (hr : G.par x = none) (h : (abs G σ).ptr x = none) :
    (σ.shape x).tail = none := by
  cases e : (σ.shape x).tail with
  | none => rfl
  | some y =>
    obtain ⟨q, rfl⟩ := hF.rt x y hr e
    rw [(ptr_iff hF.snd).2 ⟨hr, e⟩] at h; cases h

theorem kid_tail {v f : Fin n} (hv : G.par v = some f) (hf : G.par f = none) (h : (abs G σ).out v = false) :
    (σ.shape v).tail = none := by
  by_contra e
  rw [out_iff.2 ⟨⟨f, hv, hf⟩, e⟩] at h; cases h

/-- Every expansion goes to a particle. -/
theorem tail_occ (hF : Fit G σ) {v : Fin n} {y : Node} (h : (σ.shape v).tail = some y) :
    ∃ q, (σ.shape q).head = y := by
  cases hv : G.par v with
  | none => obtain ⟨q, rfl⟩ := hF.rt v y hv h; exact ⟨q, rfl⟩
  | some f =>
    cases hf : G.par f with
    | none => obtain ⟨x, -, rfl⟩ := hF.kt v f y hv hf h; exact ⟨x, rfl⟩
    | some g => exact ⟨f, Option.some.inj ((hF.pf v f g hv hf).symm.trans h)⟩

theorem next_stay (hF : Fit G σ) (i : Fin n) : nextShape σ.shape i (.stay : Mv Node) = some (σ.shape i) := by
  unfold nextShape
  cases h : (σ.shape i).tail with
  | none => rfl
  | some y => exact congrArg some (ite_eq_left (tail_occ hF h))

theorem next_back (i : Fin n) : nextShape σ.shape i (.back : Mv Node) = some ⟨(σ.shape i).head, none⟩ := by
  unfold nextShape
  cases h : (σ.shape i).tail with
  | none => cases h1 : σ.shape i; rw [h1] at h; cases h; rfl
  | some y => rfl

theorem next_go (hs : Sound σ) {q : Fin n} (hi : (σ.shape i).tail = none) (hq : (σ.shape q).tail = none)
    (ha : lattice.Adj (σ.shape i).head (σ.shape q).head) :
    nextShape σ.shape i (.expand (σ.shape q).head) = some ⟨(σ.shape i).head, some (σ.shape q).head⟩ := by
  unfold nextShape
  rw [hi]
  refine ite_eq_left ⟨ha, ?_⟩
  rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · rw [hs.inj _ _ h1, hi] at h2; cases h2
  · rw [hs.inj _ _ h1, hq] at h2; cases h2

theorem next_void {q : Fin n} (hi : (σ.shape i).tail = none) (hq : (σ.shape q).tail = some (σ.shape i).head) :
    nextShape σ.shape i (.expand (σ.shape q).head) = none := by
  unfold nextShape
  rw [hi]
  exact ite_eq_right fun h => h.2 ⟨q, Or.inr ⟨rfl, hq⟩⟩

/-- The shape after a decision. -/
def after (σ : CState (Fin n) 23) (i : Fin n) : DMv (Fin n) → Amp
  | .stay => σ.shape i
  | .back => ⟨(σ.shape i).head, none⟩
  | .go q => ⟨(σ.shape i).head, some (σ.shape q).head⟩

theorem after_head (m : DMv (Fin n)) : (after σ i m).head = (σ.shape i).head := by cases m <;> rfl

theorem abs_col (v : Fin n) : (abs G σ).col v = hueOf (σ.colour v) := rfl

/-- **An effective decision is carried out.** -/
theorem ok_next (hF : Fit G σ) (h : G.Ok (abs G σ) i δ) :
    nextShape σ.shape i (denote σ δ).mv = some (after σ i δ.mv) := by
  cases h with
  | node a h => exact next_stay hF i
  | root q a b hr hp h => cases b <;> first | exact next_stay hF i | exact next_back i
  | back h hl => exact next_back i
  | up b h hr => exact next_stay hF i
  | ans x a hr hp h => exact next_stay hF i
  | pick q b' a hr hp hi hq ho hc ha =>
    exact next_go hF.snd (root_tail hF hr hp) (kid_tail hq hr ho) (hF.af q i hq).symm
  | reopen q b' a hr hp hi hq ho hc ha =>
    exact next_go hF.snd (root_tail hF hr hp) (kid_tail hq hr ho) (hF.af q i hq).symm
  | pair a b hr hra hau hp hQ hC hc hca hth =>
    exact next_go hF.snd (root_tail hF hr (hp i)) (root_tail hF hra (hp a)) (hF.rr i a hr hra hau.symm)

/-- Only a leader expands. -/
theorem ok_go {q : Fin n} (h : G.Ok (abs G σ) i δ) (hm : δ.mv = .go q) : G.par i = none := by
  cases h <;> first | assumption | cases hm

/-- Only a leader, or a child of a leader, contracts back. -/
theorem ok_back (h : G.Ok (abs G σ) i δ) (hm : δ.mv = .back) : G.par i = none ∨ (abs G σ).out i = true := by
  cases h <;> first | exact Or.inl (by assumption) | exact Or.inr (by assumption) | cases hm

/-- The configuration after the decision `δ` of `i`. -/
structure Done (σ σ' : CState (Fin n) 23) (i : Fin n) (δ : Dn (Fin n)) : Prop where
  shape : ∀ j, σ'.shape j = if j = i then after σ i δ.mv else σ.shape j
  colour : ∀ j, σ'.colour j = if j = i then (δ.re.map enc).getD (σ.colour i) else σ.colour j

theorem Done.head (h : Done σ σ' i δ) (j : Fin n) : (σ'.shape j).head = (σ.shape j).head := by
  rw [h.shape]
  split
  · next e => rw [e, after_head]
  · rfl

/-- The trees make the same step. -/
theorem Done.abs_eq (h : Done σ σ' i δ) (hF : Fit G σ) (hF' : Sound σ') (ho : G.Ok (abs G σ) i δ) :
    abs G σ' = (abs G σ).exec i δ := by
  have e1 : (abs G σ').col = ((abs G σ).exec i δ).col := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [exec_col_self, abs_col, h.colour, ite_eq_left rfl, abs_col]
      cases δ.re with
      | none => rfl
      | some a => exact hueOf_enc a
    · rw [exec_col hj, abs_col, h.colour, ite_eq_right hj]; rfl
  have e2 : (abs G σ').ptr = ((abs G σ).exec i δ).ptr := by
    funext j
    apply Option.ext
    intro q
    rw [ptr_iff hF', h.head, h.shape]
    by_cases hj : j = i
    · subst hj
      rw [exec_ptr_self, ite_eq_left rfl]
      cases hm : δ.mv with
      | stay => exact (ptr_iff hF.snd).symm
      | back => simp [after, DMv.ptr]
      | go q' =>
        simp only [after, DMv.ptr, Option.some.injEq, ok_go ho hm, true_and]
        exact ⟨fun e => hF.snd.inj _ _ e, fun e => by rw [e]⟩
    · rw [exec_ptr hj, ite_eq_right hj]; exact (ptr_iff hF.snd).symm
  have e3 : (abs G σ').out = ((abs G σ).exec i δ).out := by
    funext j
    rw [Bool.eq_iff_iff, out_iff, h.shape]
    by_cases hj : j = i
    · subst hj
      rw [exec_out_self, ite_eq_left rfl, Bool.and_eq_true, out_iff]
      cases hm : δ.mv with
      | stay => simp [after, DMv.keeps]
      | back => simp [after, DMv.keeps]
      | go q' =>
        have := ok_go ho hm
        constructor
        · rintro ⟨⟨f, h1, -⟩, -⟩; rw [this] at h1; cases h1
        · rintro ⟨⟨⟨f, h1, -⟩, -⟩, -⟩; rw [this] at h1; cases h1
    · rw [exec_out hj, ite_eq_right hj, out_iff]
  cases h1 : abs G σ' with
  | mk a b =>
    cases h2 : (abs G σ).exec i δ with
    | mk a' b' =>
      cases a; cases a'
      rw [h1, h2] at e1 e2 e3
      cases e1; cases e2; cases e3; rfl

/-- The trees still fit. -/
theorem Done.fit (h : Done σ σ' i δ) (hF : Fit G σ) (ho : G.Ok (abs G σ) i δ)
    (hb : δ.mv = .back → G.par i ≠ none →
      ∃ x, G.par x = none ∧ (σ.shape i).tail = some (σ.shape x).head ∧ (hueOf (σ.colour x)).isLe = false) :
    Fit G σ' := by
  have hh := h.head
  have htl : ∀ j, (σ'.shape j).tail = (σ.shape j).tail ∨ (j = i ∧ δ.mv = .back ∧ (σ'.shape j).tail = none) ∨
      (G.par j = none ∧ ∃ q, j = i ∧ δ.mv = .go q ∧ (σ'.shape j).tail = some (σ.shape q).head) := by
    intro j
    rw [h.shape]
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl]
      cases hm : δ.mv with
      | stay => exact Or.inl rfl
      | back => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      | go q => exact Or.inr (Or.inr ⟨ok_go ho hm, q, rfl, rfl, rfl⟩)
    · rw [ite_eq_right hj]; exact Or.inl rfl
  have hle : ∀ x, G.par x = none → (hueOf (σ.colour x)).isLe = false → (hueOf (σ'.colour x)).isLe = false := by
    intro x hx hl
    have := le_keep (x := x) ho hx hl
    by_cases hj : x = i
    · subst hj
      rw [exec_col_self] at this
      rw [h.colour, ite_eq_left rfl]
      cases hre : δ.re with
      | none => exact hl
      | some a => rw [hre] at this; rw [show ((some a).map enc).getD (σ.colour x) = enc a from rfl, hueOf_enc]; exact this
    · rw [h.colour, ite_eq_right hj]; exact hl
  have hadj : ∀ q, δ.mv = .go q → lattice.Adj (σ.shape i).head (σ.shape q).head := by
    intro q hm
    cases ho with
    | pick q' b' a hr hp hi hq ho hc ha => cases hm; exact (hF.af _ i hq).symm
    | reopen q' b' a hr hp hi hq ho hc ha => cases hm; exact (hF.af _ i hq).symm
    | pair a b hr hra hau hp hQ hC hc hca hth => cases hm; exact hF.rr i _ hr hra hau.symm
    | root q' a b hr hp h => cases b <;> cases hm
    | _ => cases hm
  refine ⟨⟨fun a b e => hF.snd.inj a b (by rwa [hh, hh] at e), fun j y e => ?_⟩, fun x y hx e => ?_,
    fun x y hx hy hxy => ?_, fun v f hv => ?_, fun v f g hv hf => ?_, fun v f y hv hf e => ?_,
    fun v f x hv hf hx hfx ha => ?_, fun v f hv => ?_, fun v f hv hf e => ?_⟩
  · rw [hh]
    rcases htl j with h1 | ⟨-, -, h1⟩ | ⟨-, q, h0, h1, h2⟩
    · exact hF.snd.adj j y (h1.symm.trans e)
    · rw [h1] at e; cases e
    · subst h0; rw [h2] at e; cases e; exact hadj q h1
  · rcases htl x with h1 | ⟨-, -, h1⟩ | ⟨-, q, h0, h1, h2⟩
    · obtain ⟨q, rfl⟩ := hF.rt x y hx (h1.symm.trans e); exact ⟨q, (hh q).symm⟩
    · rw [h1] at e; cases e
    · rw [h2] at e; cases e; exact ⟨q, (hh q).symm⟩
  · rw [hh, hh]; exact hF.rr x y hx hy hxy
  · rw [hh, hh]; exact hF.af v f hv
  · rw [hh]
    rcases htl v with h1 | ⟨h0, h1, -⟩ | ⟨h0, -⟩
    · exact h1.trans (hF.pf v f g hv hf)
    · subst h0
      rcases ok_back ho h1 with h2 | h2
      · rw [hv] at h2; cases h2
      · obtain ⟨⟨f', h3, h4⟩, -⟩ := out_iff.1 h2
        rw [hv] at h3; cases h3; rw [hf] at h4; cases h4
    · rw [hv] at h0; cases h0
  · rcases htl v with h1 | ⟨-, -, h1⟩ | ⟨h0, -⟩
    · obtain ⟨x, h2, rfl⟩ := hF.kt v f y hv hf (h1.symm.trans e); exact ⟨x, h2, (hh x).symm⟩
    · rw [h1] at e; cases e
    · rw [hv] at h0; cases h0
  · simp only [hh] at ha ⊢; exact hF.cw v f x hv hf hx hfx ha
  · simp only [hh]; exact hF.ord v f hv
  · simp only [hh]
    rcases htl v with h1 | ⟨h0, h1, h2⟩ | ⟨h0, -⟩
    · obtain ⟨x, h3, h4, h5⟩ := hF.nle v f hv hf (h1.symm.trans e)
      exact ⟨x, h3, h4, hle x h3 h5⟩
    · subst h0
      obtain ⟨x, h3, h4, h5⟩ := hb h1 (by rw [hv]; simp)
      obtain ⟨d, hd⟩ := hF.snd.adj _ _ h4
      exact ⟨x, h3, ⟨d, hd⟩, hle x h3 h5⟩
    · rw [hv] at h0; cases h0

/-- What another particle has decided stays good. -/
theorem Done.pend (h : Done σ σ' i δ) (hF : Fit G σ) (hF' : Fit G σ') (hG : G.Good (abs G σ)) (ho : G.Ok (abs G σ) i δ)
    {j : Fin n} (hj : j ≠ i) {p : Act 23 Node} (hp : Pend G σ j p) : Pend G σ' j p := by
  obtain ⟨ε, h1, rfl, h3⟩ := hp
  refine ⟨ε, ?_, ?_, fun hm hr => ?_⟩
  · rw [h.abs_eq hF hF'.snd ho]; exact h1.persist hG ho hj.symm
  · unfold denote; cases ε.mv <;> simp only [h.head]
  · obtain ⟨x, h4, h5, h6⟩ := h3 hm hr
    refine ⟨x, h4, by rw [h.shape, ite_eq_right hj, h.head]; exact h5, ?_⟩
    have := le_keep (x := x) ho h4 h6
    rw [← h.abs_eq hF hF'.snd ho] at this
    exact this

/-- A decision that is no effective one and no verdict does nothing. -/
theorem idle_next (hF : Fit G σ) (hG : G.Good (abs G σ)) (h : G.Valid (abs G σ) i δ) (h1 : ¬ G.Ok (abs G σ) i δ)
    (h2 : ¬ ∃ t, G.par i = none ∧ G.Final (abs G σ) t ∧ δ = ⟨some t, .stay⟩) :
    nextShape σ.shape i (denote σ δ).mv = none ∨ (nextShape σ.shape i (denote σ δ).mv = some (σ.shape i) ∧ δ.re = none) := by
  cases h with
  | nop => exact Or.inr ⟨next_stay hF i, rfl⟩
  | ok h => exact absurd h h1
  | fin t hr h => exact absurd ⟨t, hr, h, rfl⟩ h2
  | void x a b hr hp hx hu =>
    left
    have h3 : (abs G σ).ptr i = none := by
      rcases hG.rp x i hp with ⟨h3, -⟩ | ⟨-, -, h3, -⟩
      · rw [hr] at h3; cases h3
      · exact h3
    exact next_void (root_tail hF hr h3) ((ptr_iff hF.snd).1 hp).2
  | stuck y a b ht hr hy hu =>
    left
    have h3 : (abs G σ).ptr i = none := by
      cases hq : (abs G σ).ptr i with
      | none => rfl
      | some q => have := (hG.rs i q hq).1; rw [hu] at this; cases this
    obtain ⟨⟨f, h4, h5⟩, h6⟩ := out_iff.1 hy
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 h6
    obtain ⟨x, h7, rfl⟩ := hF.kt y f z h4 h5 hz
    have hxi : x = i := by
      have a1 := (G.roots x).1 h7; have a2 := (G.roots i).1 hr
      rw [ht] at a1 a2
      simp only [Bool.false_eq_true, false_and, or_false] at a1 a2
      rw [a1, a2]
    subst hxi
    exact next_void (root_tail hF hr h3) hz

theorem final_unique {s : SState (Fin n)} {t t' : Hue} (h : G.Final s t) (h' : G.Final s t') : t = t' := by
  rcases h.dec with ⟨b, rfl, ⟨x, hx, hb⟩, -⟩ | ⟨rfl, h1⟩ <;> rcases h'.dec with ⟨b', rfl, ⟨x', hx', hb'⟩, h2⟩ | ⟨rfl, h2⟩
  · rcases h2 x hx with h3 | h3 <;> rw [hb] at h3 <;> cases h3; rfl
  · have := h2 x hx; rw [hb] at this; cases this
  · have := h1 x' hx'; rw [hb'] at this; cases this
  · rfl

end Exec

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## The configuration in the coordinates of the observer -/

theorem dirTo_add : ∀ (a : Node) (d : ZMod 6), dirTo a (a + dirVec d) = d := by
  intro a d
  have : (dirs.find? fun e => a + dirVec e == a + dirVec d) = some d :=
    (find_uniq (by
      intro x _ y _ h1 h2
      simp only [beq_iff_eq, add_right_inj] at h1 h2
      exact vb_dirVec_inj _ _ (h1.trans h2.symm))).2 ⟨mem_dirs d, by simp⟩
  unfold dirTo; rw [this]; rfl

theorem dirTo_spec {a b : Node} (h : lattice.Adj a b) : b = a + dirVec (dirTo a b) := by
  obtain ⟨d, rfl⟩ := h; rw [dirTo_add]

theorem adjB_iff {a b : Node} : adjB a b = true ↔ lattice.Adj a b := by
  simp only [adjB, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨d, _, h⟩ => ⟨d, h.symm⟩, fun ⟨d, h⟩ => ⟨d, mem_dirs d, h.symm⟩⟩

theorem psi_surj (o : LocalOrientation) (y : Node) : ∃ z, vbPsi o z = y := by
  obtain ⟨d0, h0⟩ := vb_toGlobal_surj o 0
  obtain ⟨d1, h1⟩ := vb_toGlobal_surj o 1
  let f : Node →+ Node := AddMonoidHom.mk' (vbPsi o) (vbPsi_add o)
  refine ⟨y.1 • dirVec d0 + y.2 • dirVec d1, ?_⟩
  change f _ = y
  rw [map_add, map_zsmul, map_zsmul]
  change y.1 • vbPsi o _ + y.2 • vbPsi o _ = y
  rw [vbPsi_dirVec, vbPsi_dirVec, h0, h1]
  ext <;> simp [dirVec]

/-- What is seen of a particle of colour `h` with expansion `t`. -/
def cellL (h : Hue) (t : Option Node) : LCell := ⟨h, t.map fun y => if y ∈ ball then some y else none⟩

/-- The view `m` of the particle `i` shows the configuration `σ`, given in the coordinates of `i`. -/
structure Loc {n : ℕ} (G : Geo (Fin n)) (σ : CState (Fin n) 23) (i : Fin n) (m : LMap) : Prop where
  fit : Fit G σ
  zero : (σ.shape i).head = 0
  see : ∀ z c, m z = some c ↔ z ∈ ball ∧ ∃ j, (σ.shape j).head = z ∧ c = cellL (hc σ j) (σ.shape j).tail

theorem localize {n : ℕ} {G : Geo (Fin n)} {σ : CState (Fin n) 23} (hF : Fit G σ) (i : Fin n) {o : LocalOrientation}
    (ho : o.flip = false) : ∃ σ' : CState (Fin n) 23, Loc G σ' i (view σ i o) ∧ abs G σ' = abs G σ ∧
      (∀ j, σ'.colour j = σ.colour j) ∧
      (∀ j, (σ.shape j).head = (σ.shape i).head + vbPsi o (σ'.shape j).head) ∧
      ∀ j, (σ.shape j).tail = (σ'.shape j).tail.map fun y => (σ.shape i).head + vbPsi o y := by
  have hs : ∀ y, ∃ z, (σ.shape i).head + vbPsi o z = y := fun y => by
    obtain ⟨z, hz⟩ := psi_surj o (y - (σ.shape i).head); exact ⟨z, by rw [hz]; abel⟩
  choose g hg using hs
  have hinj : ∀ a b, (σ.shape i).head + vbPsi o a = (σ.shape i).head + vbPsi o b → a = b := fun a b => psi_cancel o _
  have hg' : ∀ z, g ((σ.shape i).head + vbPsi o z) = z := fun z => hinj _ _ (hg _)
  have hgi : Function.Injective g := fun a b e => by rw [← hg a, e, hg]
  have hadd : ∀ x d, g (x + dirVec (o.toGlobal d)) = g x + dirVec d := fun x d => by
    refine hinj _ _ ?_
    rw [hg, vbPsi_add, vbPsi_dirVec, ← add_assoc, hg]
  have hadj : ∀ x y, lattice.Adj (g x) (g y) ↔ lattice.Adj x y := by
    intro x y
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨o.toGlobal d, hgi (hd.trans (hadd x d).symm)⟩
    · rintro ⟨e, he⟩
      obtain ⟨d, rfl⟩ := vb_toGlobal_surj o e
      exact ⟨d, by rw [he, hadd]⟩
  have hdir : ∀ x y, lattice.Adj x y → dirTo x y = o.rot + dirTo (g x) (g y) := by
    rintro x y ⟨e, rfl⟩
    obtain ⟨d, rfl⟩ := vb_toGlobal_surj o e
    rw [dirTo_add, hadd, dirTo_add]
    simp [LocalOrientation.toGlobal, ho]
  have hsub : ∀ x y z, lattice.Adj x y → lattice.Adj x z → dirTo (g x) (g y) - dirTo (g x) (g z) = dirTo x y - dirTo x z := by
    intro x y z h1 h2; rw [hdir x y h1, hdir x z h2]; ring
  let σ' : CState (Fin n) 23 := ⟨fun j => ⟨g (σ.shape j).head, (σ.shape j).tail.map g⟩, σ.colour, σ.pending, σ.done⟩
  have htl : ∀ j, (σ.shape j).tail = (σ'.shape j).tail.map fun y => (σ.shape i).head + vbPsi o y := fun j => by
    change _ = ((σ.shape j).tail.map g).map _
    cases (σ.shape j).tail with
    | none => rfl
    | some y => simp [hg]
  have htn : ∀ j, (σ'.shape j).tail = none ↔ (σ.shape j).tail = none := fun j => Option.map_eq_none_iff
  have hts : ∀ j x, (σ'.shape j).tail = some (g x) ↔ (σ.shape j).tail = some x := fun j x => by
    change (σ.shape j).tail.map g = some (g x) ↔ _
    rw [Option.map_eq_some_iff]
    exact ⟨fun ⟨y, h1, h2⟩ => by rw [h1, hgi h2], fun h => ⟨x, h, rfl⟩⟩
  have hS : Sound σ' := by
    refine ⟨fun a b e => hF.snd.inj a b (hgi e), fun a y e => ?_⟩
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 e
    exact (hadj _ _).2 (hF.snd.adj a x h1)
  have hF' : Fit G σ' := by
    refine ⟨hS, fun x y hx e => ?_, fun x y hx hy h => (hadj _ _).2 (hF.rr x y hx hy h), fun v f h => (hadj _ _).2 (hF.af v f h),
      fun v f f' h h' => (hts _ _).2 (hF.pf v f f' h h'), fun v f y h h' e => ?_, fun v f x hv hf hx hfx ha => ?_, fun v f hv => ?_,
      fun v f hv hf e => ?_⟩
    · obtain ⟨z, h1, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨q, rfl⟩ := hF.rt x z hx h1
      exact ⟨q, rfl⟩
    · obtain ⟨z, h1, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨q, h2, rfl⟩ := hF.kt v f z h h' h1
      exact ⟨q, h2, rfl⟩
    · have ha' := (hadj _ _).1 ha
      change (dirTo (g _) (g _) - dirTo (g _) (g _)).val < (dirTo (g _) (g _) - dirTo (g _) (g _)).val
      rw [hsub _ _ _ (hF.rr f x hf hx hfx) (hF.af v f hv).symm, hsub _ _ _ (hF.rr f x hf hx hfx).symm ha'.symm]
      exact hF.cw v f x hv hf hx hfx ha'
    · have h1 := hF.ord v f hv
      have h2 : ∀ k, g ((σ.shape v).head + dirVec (dirTo (σ.shape v).head (σ.shape f).head - k)) =
          g (σ.shape v).head + dirVec (dirTo (g (σ.shape v).head) (g (σ.shape f).head) - k) := by
        intro k
        have : dirTo (σ.shape v).head (σ.shape f).head - k =
            o.toGlobal (dirTo (g (σ.shape v).head) (g (σ.shape f).head) - k) := by
          rw [hdir _ _ (hF.af v f hv)]; simp [LocalOrientation.toGlobal, ho, add_sub_assoc]
        rw [this, hadd]
      have h3 := congrArg (List.map g) h1
      rw [List.map_map] at h3
      refine h3.trans ?_
      rw [show (dirs.map fun k => (σ'.shape v).head + dirVec (dirTo (σ'.shape v).head (σ'.shape f).head - k)) =
        (dirs.map fun k => (σ.shape v).head + dirVec (dirTo (σ.shape v).head (σ.shape f).head - k)).map g by
          rw [List.map_map]; exact List.map_congr_left fun k _ => (h2 k).symm]
      generalize (dirs.map fun k => (σ.shape v).head + dirVec (dirTo (σ.shape v).head (σ.shape f).head - k)) = L
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun y _ => ?_
      simp only [Function.comp, decide_eq_decide]
      exact ⟨fun ⟨q, a, b⟩ => ⟨q, a, congrArg g b⟩, fun ⟨q, a, b⟩ => ⟨q, a, hgi b⟩⟩
    · obtain ⟨x, h1, h2, h3⟩ := hF.nle v f hv hf ((htn v).1 e)
      exact ⟨x, h1, (hadj _ _).2 h2, h3⟩
  refine ⟨σ', ⟨hF', ?_, fun z c => ?_⟩, ?_, fun j => rfl, fun j => (hg _).symm, htl⟩
  · refine hinj _ _ ?_
    rw [vbPsi_zero, add_zero]; exact hg _
  · rw [show view σ i o z = lmap (cview true σ i o) z from rfl, lmap_iff hF.snd]
    refine and_congr_right fun hz => exists_congr fun j => ?_
    have e1 : (σ.shape j).head = (σ.shape i).head + vbPsi o z ↔ (σ'.shape j).head = z :=
      ⟨fun h => by change g _ = z; rw [h, hg'], fun h => by rw [← h]; exact (hg _).symm⟩
    have e2 : cellOf σ i o j = cellL (hc σ' j) (σ'.shape j).tail := by
      unfold cellOf cellL
      congr 1
      change _ = ((σ.shape j).tail.map g).map _
      cases (σ.shape j).tail with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Option.some.injEq]
        split
        · next hy =>
          refine (find_uniq ?_).2 ⟨hy, by simp [hg]⟩
          intro a _ b _ h1 h2
          exact hinj _ _ ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm)
        · next hy =>
          refine List.find?_eq_none.2 fun a ha h1 => hy ?_
          rw [← of_decide_eq_true h1, hg']; exact ha
    rw [e1, e2]
  · have e1 : (abs G σ').ptr = (abs G σ).ptr := by
      funext x
      apply Option.ext
      intro q
      rw [ptr_iff hS, ptr_iff hF.snd]
      exact and_congr_right fun _ => hts _ _
    have e2 : (abs G σ').out = (abs G σ).out := by
      funext v
      rw [Bool.eq_iff_iff, out_iff, out_iff]
      exact and_congr_right fun _ => not_congr (htn v)
    cases h1 : abs G σ' with
    | mk a b =>
      cases h2 : abs G σ with
      | mk a' b' =>
        have e0 : (abs G σ').col = (abs G σ).col := rfl
        cases a; cases a'
        rw [h1, h2] at e0 e1 e2
        cases e0; cases e1; cases e2; rfl

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## What the rule reads in the view -/

section Reads
variable {n : ℕ} {G : Geo (Fin n)} {σ : CState (Fin n) 23} {i : Fin n} {m : LMap}

/-- The node of a particle. -/
abbrev hd (σ : CState (Fin n) 23) (j : Fin n) : Node := (σ.shape j).head
/-- The target of a particle. -/
abbrev tl (σ : CState (Fin n) 23) (j : Fin n) : Option Node := (σ.shape j).tail

theorem ball_adj {z : Node} (h : lattice.Adj 0 z) : z ∈ ball := by
  obtain ⟨d, rfl⟩ := h; rw [zero_add]; exact one_ball d

theorem ball_adj2 {y z : Node} (h : lattice.Adj 0 y) (h' : lattice.Adj y z) : z ∈ ball := by
  obtain ⟨d, rfl⟩ := h; obtain ⟨e, rfl⟩ := h'; rw [zero_add]; exact two_ball d e

theorem zero_ball : (0 : Node) ∈ ball := by decide

namespace Loc
variable (h : Loc G σ i m)
include h

theorem inj {a b : Fin n} (e : hd σ a = hd σ b) : a = b := h.fit.snd.inj a b e

theorem hd_zero {j : Fin n} : hd σ j = 0 ↔ j = i :=
  ⟨fun e => h.inj (e.trans h.zero.symm), fun e => by rw [e]; exact h.zero⟩

theorem at_ {j : Fin n} (hb : hd σ j ∈ ball) : m (hd σ j) = some (cellL (hc σ j) (tl σ j)) :=
  (h.see _ _).2 ⟨hb, j, rfl, rfl⟩

theorem self : m 0 = some (cellL (hc σ i) (tl σ i)) := by
  have := h.at_ (j := i) (by rw [show hd σ i = 0 from h.zero]; exact zero_ball)
  rwa [show hd σ i = 0 from h.zero] at this

theorem some_ {z : Node} (e : (m z).isSome = true) : z ∈ ball ∧ ∃ j, hd σ j = z := by
  obtain ⟨c, hcc⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨h1, j, h2, -⟩ := (h.see z c).1 hcc
  exact ⟨h1, j, h2⟩

theorem nb_iff {y z : Node} : y ∈ nb m z ↔ lattice.Adj z y ∧ y ∈ ball ∧ ∃ j, hd σ j = y := by
  rw [mem_nb]
  constructor
  · rintro ⟨⟨d, rfl⟩, e⟩
    exact ⟨⟨d, rfl⟩, h.some_ e⟩
  · rintro ⟨⟨d, h1⟩, h2, j, rfl⟩
    exact ⟨⟨d, h1.symm⟩, by rw [h.at_ h2]; rfl⟩

theorem vis_iff {y : Node} : y ∈ vis m ↔ y ∈ ball ∧ ∃ j, hd σ j = y := by
  simp only [vis, List.mem_filter]
  exact ⟨fun e => h.some_ e.2, fun ⟨h1, j, h2⟩ => ⟨h1, by rw [← h2, h.at_ (h2 ▸ h1)]; rfl⟩⟩

theorem oth_iff {y : Node} : y ∈ others m ↔ y ∈ ball ∧ ∃ j, j ≠ i ∧ hd σ j = y := by
  simp only [others, List.mem_filter, h.vis_iff, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨h1, j, rfl⟩, h2⟩; exact ⟨h1, j, fun e => h2 (h.hd_zero.2 e), rfl⟩
  · rintro ⟨h1, j, h2, rfl⟩; exact ⟨⟨h1, j, rfl⟩, fun e => h2 (h.hd_zero.1 e)⟩

theorem hueB_ {j : Fin n} (hb : hd σ j ∈ ball) (P : Hue → Bool) : hueB m P (hd σ j) = P (hc σ j) := by
  simp only [hueB, h.at_ hb]; rfl

theorem hue_ {j : Fin n} (hb : hd σ j ∈ ball) : hue m (hd σ j) = some (hc σ j) := by
  simp only [hue, h.at_ hb]; rfl

theorem icAt_ {j : Fin n} (hb : hd σ j ∈ ball) : icAt m (hd σ j) = (hc σ j).ic := by
  simp only [icAt, h.at_ hb]; rfl

theorem con_ {j : Fin n} (hb : hd σ j ∈ ball) : con m (hd σ j) = true ↔ tl σ j = none := by
  simp only [con, h.at_ hb, cellL]; cases tl σ j <;> simp

theorem con_zero : con m 0 = true ↔ tl σ i = none := by
  have := h.con_ (j := i) (by rw [show hd σ i = 0 from h.zero]; exact zero_ball)
  rwa [show hd σ i = 0 from h.zero] at this

theorem tgt_ {j : Fin n} (hb : hd σ j ∈ ball) {y : Node} : tgt m (hd σ j) = some y ↔ tl σ j = some y ∧ y ∈ ball := by
  simp only [tgt, h.at_ hb, cellL, Option.bind_some]
  cases tl σ j with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.join_some, Option.some.injEq]
    split
    · next hx => simp only [Option.some.injEq]; exact ⟨fun e => ⟨e, e ▸ hx⟩, fun e => e.1⟩
    · next hx => simp only [reduceCtorEq, false_iff]; exact fun e => hx (e.1 ▸ e.2)

theorem dist {a b : Fin n} (hab : lattice.Adj (hd σ i) (hd σ a)) (h2 : lattice.Adj (hd σ a) (hd σ b)) : hd σ b ∈ ball := by
  rw [show hd σ i = 0 from h.zero] at hab; exact ball_adj2 hab h2

theorem near {a : Fin n} (hab : lattice.Adj (hd σ i) (hd σ a)) : hd σ a ∈ ball := by
  rw [show hd σ i = 0 from h.zero] at hab; exact ball_adj hab

end Loc

/-! ### Colours and leaders -/

variable (hG : G.Good (abs G σ))
include hG

/-- No particle has a decision colour. -/
theorem no_T (j : Fin n) : (hc σ j).isT = false := by
  cases hp : G.par j with
  | none =>
    rcases hG.rk j hp with h1 | h1 <;> rw [abs_col] at h1 <;> cases hx : hc σ j <;> simp_all [Hue.isLead, Hue.isT]
  | some f =>
    have h1 := hG.leg j f hp
    cases hx : hc σ j with
    | T b => rw [abs_col, show hueOf (σ.colour j) = _ from hx] at h1; exact absurd (h1 rfl) (by cases (abs G σ).col f <;> simp [legal])
    | Tn => rw [abs_col, show hueOf (σ.colour j) = _ from hx] at h1; exact absurd (h1 rfl) (by cases (abs G σ).col f <;> simp [legal])
    | _ => rfl

theorem lead_root {j : Fin n} (hl : (hc σ j).isLead = true) : G.par j = none := by
  cases hp : G.par j with
  | none => rfl
  | some f => have := hG.inv.plain j f hp; rw [abs_col] at this; rw [this] at hl; cases hl

theorem root_not_ord {j : Fin n} (hr : G.par j = none) : (hc σ j).isOrd = false := by
  rcases hG.rk j hr with h1 | h1 <;> rw [abs_col] at h1 <;> cases hx : hc σ j <;> simp_all [Hue.isLead, Hue.isOrd]

/-- Either every expanded leader works with a child, or one leader is expanded toward another and all else is
quiet. -/
theorem norm_or : (∀ x q, (abs G σ).ptr x = some q → G.par q = some x ∧ (abs G σ).out q = false) ∨
    ∃ x q, (abs G σ).ptr x = some q ∧ G.par x = none ∧ G.par q = none ∧ q ≠ x ∧ (∀ y, y ≠ x → (abs G σ).ptr y = none) ∧
      G.Quiet (abs G σ) ∧ pairOk ((abs G σ).col x) ((abs G σ).col q) = true := by
  by_cases h1 : ∀ x q, (abs G σ).ptr x = some q → G.par q = some x ∧ (abs G σ).out q = false
  · exact Or.inl h1
  · right
    push Not at h1
    obtain ⟨x, q, h1, h2⟩ := h1
    rcases hG.rp x q h1 with ⟨h3, h4⟩ | ⟨h3, h4, h5, h6, h7, h8, -⟩
    · exact absurd h4 (h2 h3)
    · refine ⟨x, q, h1, ?_, h3, h4, h6, h7, h8⟩
      cases hx : G.par x with
      | none => rfl
      | some f => rw [hG.nptr x f hx] at h1; cases h1

/-- When every expanded leader works with a child, all leaders have leader colours. -/
theorem norm_lead (hN : ∀ x q, (abs G σ).ptr x = some q → G.par q = some x ∧ (abs G σ).out q = false) {x : Fin n}
    (hr : G.par x = none) : (hc σ x).isLead = true := by
  rcases hG.rk x hr with h1 | h1
  · exact h1
  · obtain ⟨y, hy⟩ := hG.rc x hr h1
    rw [(hN y x hy).1] at hr; cases hr

omit hG in
/-- `z` is a leader in the view: a leader, or a child coloured `cC,c` between two leaders. -/
theorem leader_inv (h : Loc G σ i m) (hG : G.Good (abs G σ)) {z : Node} (hz : z ≠ 0) (hl : leader repaired m z = true) :
    ∃ j, hd σ j = z ∧ (G.par j = none ∨ ((∃ f, G.par j = some f) ∧ tl σ i = none ∧ tl σ j = none ∧ hc σ j = .Cc ∧
      ∃ a b, G.par a = none ∧ G.par b = none ∧ lattice.Adj z (hd σ a) ∧ lattice.Adj z (hd σ b) ∧
        lattice.Adj (hd σ a) (hd σ b) ∧ (tl σ a = some z ∨ tl σ b = some z))) := by
  have hsome : (m z).isSome = true := by
    cases e : m z with
    | none => simp [leader, hueB, e] at hl
    | some c => rfl
  obtain ⟨hb, j, rfl⟩ := h.some_ hsome
  refine ⟨j, rfl, ?_⟩
  cases hp : G.par j with
  | none => exact Or.inl rfl
  | some f =>
    right
    have h0 : (hc σ j).isLead = false := hG.inv.plain j f hp
    unfold leader at hl
    rw [h.hueB_ hb, h0, Bool.false_or, h.hueB_ hb, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨h1, h2⟩ := hl
    rw [ite_eq_left (by simp [repaired, hz]), Bool.and_eq_true, Bool.and_eq_true, h.con_ hb, h.con_zero] at h2
    obtain ⟨⟨h2, h3⟩, h4⟩ := h2
    refine ⟨⟨f, rfl⟩, h3, h2, h1, ?_⟩
    split at h4
    · next x y hxy =>
      have hx : x ∈ (nb m (hd σ j)).filter (hueB m Hue.isLead) := by rw [hxy]; simp
      have hy : y ∈ (nb m (hd σ j)).filter (hueB m Hue.isLead) := by rw [hxy]; simp
      rw [List.mem_filter] at hx hy
      obtain ⟨a1, a2, a, rfl⟩ := h.nb_iff.1 hx.1
      obtain ⟨b1, b2, b, rfl⟩ := h.nb_iff.1 hy.1
      rw [h.hueB_ a2] at hx; rw [h.hueB_ b2] at hy
      rw [Bool.and_eq_true, adjB_iff, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, h.tgt_ a2, h.tgt_ b2] at h4
      exact ⟨a, b, lead_root hG hx.2, lead_root hG hy.2, a1, b1, h4.1, h4.2.imp And.left And.left⟩
    · cases h4

omit hG in
/-- A leader colour is recognized. -/
theorem leader_of (h : Loc G σ i m) {j : Fin n} (hb : hd σ j ∈ ball) (hl : (hc σ j).isLead = true) :
    leader repaired m (hd σ j) = true := by
  unfold leader; rw [h.hueB_ hb, hl]; rfl

omit hG in
/-- An expanded particle recognizes exactly the leader colours. -/
theorem leader_exp (h : Loc G σ i m) (hi : tl σ i ≠ none) {j : Fin n} (hj : j ≠ i) (hb : hd σ j ∈ ball) :
    leader repaired m (hd σ j) = (hc σ j).isLead := by
  unfold leader
  have h0 : con m 0 = false := by
    cases e : con m 0 with
    | false => rfl
    | true => exact absurd (h.con_zero.1 e) hi
  rw [h.hueB_ hb, ite_eq_left (by simp [repaired]; exact fun e => hj (h.hd_zero.1 e)), h0]
  simp

omit hG in
/-- With two leaders there is a third one. -/
theorem third_root {a b : Fin n} (ha : G.par a = none) (hb : G.par b = none) (hab : a ≠ b) :
    G.tri = true ∧ ∃ c, G.par c = none ∧ c ≠ a ∧ c ≠ b := by
  have ht : G.tri = true := by
    by_contra e
    have h1 := (G.roots a).1 ha; have h2 := (G.roots b).1 hb
    simp only [e, false_and, or_false] at h1 h2
    exact hab (h1.trans h2.symm)
  obtain ⟨-, c1, c2, c3⟩ := G.cyc ht
  have r0 := (G.roots G.top).2 (Or.inl rfl)
  have r1 := (G.roots (G.nx G.top)).2 (Or.inr ⟨ht, Or.inl rfl⟩)
  have r2 := (G.roots (G.nx (G.nx G.top))).2 (Or.inr ⟨ht, Or.inr rfl⟩)
  refine ⟨ht, ?_⟩
  rcases root3 ha with rfl | rfl | rfl <;> rcases root3 hb with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact ⟨_, r2, c2, c3⟩
    | exact ⟨_, r2, c3, c2⟩
    | exact ⟨_, r1, c1, c3.symm⟩
    | exact ⟨_, r1, c3.symm, c1⟩
    | exact ⟨_, r0, c1.symm, c2.symm⟩
    | exact ⟨_, r0, c2.symm, c1.symm⟩

omit hG in
theorem vis_nodup : (vis m).Nodup := List.Nodup.filter _ (by decide)

/-- A non-leader does not take itself for a leader. -/
theorem self_nl (h : Loc G σ i m) {f : Fin n} (hp : G.par i = some f) : leader repaired m 0 = false := by
  by_contra hl
  have h0 : (hc σ i).isLead = false := hG.inv.plain i f hp
  have hz : hd σ i = 0 := h.zero
  rw [Bool.not_eq_false] at hl
  unfold leader at hl
  rw [← hz, h.hueB_ (by rw [hz]; exact zero_ball), h0, Bool.false_or, Bool.and_eq_true, hz,
    ite_eq_right (by simp), Bool.and_eq_true] at hl
  obtain ⟨-, -, h4⟩ := hl
  split at h4
  · next x y hxy =>
    have hnd : [x, y].Nodup := by rw [← hxy]; exact List.Nodup.filter _ vis_nodup
    have hmem : ∀ z, z ∈ [x, y] ↔ z ∈ (vis m).filter fun y => y != 0 && hueB m Hue.isLead y && near2 y 0 := fun z => by rw [hxy]
    have inv : ∀ z ∈ [x, y], ∃ a, hd σ a = z ∧ z ∈ ball ∧ G.par a = none := by
      intro z hz'
      have := (hmem z).1 hz'
      rw [List.mem_filter, h.vis_iff, Bool.and_eq_true, Bool.and_eq_true] at this
      obtain ⟨⟨h1, a, rfl⟩, ⟨-, h2⟩, -⟩ := this
      rw [h.hueB_ h1] at h2
      exact ⟨a, rfl, h1, lead_root hG h2⟩
    obtain ⟨a, rfl, a1, a2⟩ := inv x (by simp)
    obtain ⟨b, rfl, b1, b2⟩ := inv y (by simp)
    have hab : a ≠ b := by rintro rfl; simp at hnd
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, h.tgt_ a1, h.tgt_ b1] at h4
    obtain ⟨-, c, c1, c2, c3⟩ := third_root a2 b2 hab
    -- the leader expanded toward `i` is its father
    obtain ⟨e, e1, e2⟩ : ∃ e, G.par e = none ∧ (abs G σ).ptr e = some i := by
      rcases h4 with h4 | h4
      · exact ⟨a, a2, (ptr_iff h.fit.snd).2 ⟨a2, by rw [show (σ.shape i).head = 0 from hz]; exact h4.1⟩⟩
      · exact ⟨b, b2, (ptr_iff h.fit.snd).2 ⟨b2, by rw [show (σ.shape i).head = 0 from hz]; exact h4.1⟩⟩
    have hN := (norm_or hG).resolve_right (by
      rintro ⟨x, q, h5, -, h6, -, h7, -⟩
      by_cases hex : e = x
      · subst hex; rw [e2] at h5; cases h5; rw [hp] at h6; cases h6
      · rw [h7 e hex] at e2; cases e2)
    have hie := h.fit.af i e (hN e i e2).1
    have hcb : hd σ c ∈ ball := by
      by_cases hce : c = e
      · subst hce; exact h.near hie
      · exact h.dist hie (h.fit.rr e c e1 c1 (Ne.symm hce))
    have hc0 : hd σ c ≠ 0 := fun e => by rw [h.hd_zero.1 e, hp] at c1; cases c1
    have := (hmem (hd σ c)).2 (by
      rw [List.mem_filter, h.vis_iff, Bool.and_eq_true, Bool.and_eq_true, h.hueB_ hcb]
      refine ⟨⟨hcb, c, rfl⟩, ⟨by simpa using hc0, norm_lead hG hN c1⟩, ?_⟩
      unfold near2
      rw [List.any_eq_true]
      refine ⟨-hd σ c, ?_, by simp⟩
      exact (by decide : ∀ z ∈ ball, -z ∈ ball) _ hcb)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h5 | h5
    · exact c2 (h.inj h5)
    · exact c3 (h.inj h5)
  · cases h4

/-! ### The outer shell of the rule -/

/-- No verdict is seen. -/
theorem find_T (h : Loc G σ i m) : ((nb m 0).filterMap (hue m)).find? Hue.isT = none := by
  refine List.find?_eq_none.2 fun x hx hT => ?_
  obtain ⟨y, h1, h2⟩ := List.mem_filterMap.1 hx
  obtain ⟨-, h3, j, rfl⟩ := h.nb_iff.1 h1
  rw [h.hue_ h3] at h2; cases h2
  rw [no_T hG j] at hT; cases hT

theorem rule_nl (h : Loc G σ i m) {f : Fin n} (hp : G.par i = some f)
    (hx : (hc σ i).isOrd = true → tl σ i = none → ∃ y ∈ others m, leader repaired m y = true ∧ hueB m Hue.isLe y = false) :
    rule repaired m = nl repaired m (hc σ i) := by
  have h0 := self_nl hG h hp
  have hle : (hc σ i).isLe = false := by
    have := hG.inv.plain i f hp; rw [abs_col] at this
    cases e : hc σ i <;> rw [show hueOf (σ.colour i) = _ from e] at this <;> first | rfl | cases this
  have h1 : ((hc σ i).isOrd && elected m && ((others m).filter (leader repaired m)).all (hueB m Hue.isLe)) = false := by
    by_contra e
    simp only [Bool.not_eq_false, Bool.and_eq_true, elected] at e
    obtain ⟨y, h1, h2, h3⟩ := hx e.1.1 (h.con_zero.1 e.1.2.1)
    have := List.all_eq_true.1 e.2 y (List.mem_filter.2 ⟨h1, h2⟩)
    rw [h3] at this; cases this
  change (match m 0 with | some c => main repaired m c.hue | none => Qtmc.nop) = _
  rw [h.self]
  change main repaired m (hc σ i) = _
  unfold main
  simp only [h1, h0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  unfold main.other
  split
  · next b e => rw [e] at hle; cases hle
  · rw [no_T hG i, ite_eq_right (by simp), find_T hG h, h0]; rfl

theorem rule_root (h : Loc G σ i m) (hp : G.par i = none)
    (hx : (hc σ i).isLe = true → con m 0 = true → ((others m).filter (leader repaired m)).length ≠ 1) :
    rule repaired m = main.other repaired m (hc σ i) ((others m).filter (leader repaired m)) ((others m).filter (con m)) := by
  change (match m 0 with | some c => main repaired m c.hue | none => Qtmc.nop) = _
  rw [h.self]
  change main repaired m (hc σ i) = _
  unfold main
  have h1 : ((hc σ i).isOrd && elected m && ((others m).filter (leader repaired m)).all (hueB m Hue.isLe)) = false := by
    rw [root_not_ord hG hp]; rfl
  have h2 : (con m 0 && leader repaired m 0 && (!repaired.prose5 ||
      (((others m).filter (leader repaired m)).length == 1 && (hc σ i).isLe))) = false := by
    by_contra e
    simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, repaired, Bool.not_true, Bool.false_eq_true,
      false_or] at e
    exact hx e.2.2 e.1.1 e.2.1
  simp only [h1, h2, Bool.false_eq_true, ite_false]

theorem other_ld (h : Loc G σ i m) (h0 : leader repaired m 0 = true) (hle : (hc σ i).isLe = false) (L K : List Node) :
    main.other repaired m (hc σ i) L K = ld repaired m (hc σ i) := by
  unfold main.other
  split
  · next b e => rw [e] at hle; cases hle
  · rw [no_T hG i, ite_eq_right (by simp), find_T hG h, h0]; rfl

end Reads

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc

/-! ## Fathers and children in the view -/

/-! ### Geometry of three pairwise adjacent nodes -/

theorem adj_add {x a b : Node} : lattice.Adj (x + a) (x + b) ↔ lattice.Adj a b := by
  constructor
  · rintro ⟨d, h⟩; exact ⟨d, add_left_cancel (h.trans (add_assoc _ _ _))⟩
  · rintro ⟨d, rfl⟩; exact ⟨d, (add_assoc _ _ _).symm⟩

theorem geo1 : ∀ a b c : ZMod 6, ¬ (adjB (dirVec a) (dirVec b) = true ∧ adjB (dirVec a) (dirVec c) = true ∧
    adjB (dirVec b) (dirVec c) = true) := by decide +kernel

/-- No node is adjacent to three pairwise adjacent nodes. -/
theorem no_three {y a b c : Node} (ha : lattice.Adj y a) (hb : lattice.Adj y b) (hc : lattice.Adj y c)
    (hab : lattice.Adj a b) (hac : lattice.Adj a c) (hbc : lattice.Adj b c) : False := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; obtain ⟨c, rfl⟩ := hc
  exact geo1 a b c ⟨adjB_iff.2 (adj_add.1 hab), adjB_iff.2 (adj_add.1 hac), adjB_iff.2 (adj_add.1 hbc)⟩

/-- Equal or adjacent. -/
def eqAdj (a b : Node) : Bool := a == b || adjB a b

theorem geo2 : ∀ d e p q : ZMod 6, (dirVec e + dirVec p != 0 && dirVec e + dirVec q != 0 && dirVec d != dirVec e &&
    adjB (dirVec e + dirVec p) (dirVec e + dirVec q) && eqAdj (dirVec d) (dirVec e + dirVec p) &&
    eqAdj (dirVec d) (dirVec e + dirVec q)) = true → adjB (dirVec e) (dirVec d) = true := by decide +kernel

/-- `x`, `a`, `b` are pairwise equal or adjacent, `y` is next to `x`, and `z` next to `y`, `a` and `b`: then
`z` is next to `x`. -/
theorem side_adj {y x z a b : Node} (hx : lattice.Adj y x) (hz : lattice.Adj y z) (ha : lattice.Adj z a) (hb : lattice.Adj z b)
    (hab : lattice.Adj a b) (hxa : x = a ∨ lattice.Adj x a) (hxb : x = b ∨ lattice.Adj x b) (hay : a ≠ y) (hby : b ≠ y)
    (hxz : x ≠ z) : lattice.Adj z x := by
  obtain ⟨d, rfl⟩ := hx; obtain ⟨e, rfl⟩ := hz; obtain ⟨p, rfl⟩ := ha; obtain ⟨q, rfl⟩ := hb
  rw [adj_add]
  have tr : ∀ u v : Node, (y + dirVec d = y + u + v ∨ lattice.Adj (y + dirVec d) (y + u + v)) → eqAdj (dirVec d) (u + v) = true := by
    intro u v h
    rw [add_assoc, add_right_inj, adj_add] at h
    unfold eqAdj; rw [Bool.or_eq_true, beq_iff_eq, adjB_iff]; exact h
  refine adjB_iff.1 (geo2 d e p q ?_)
  simp only [Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, tr _ _ hxa⟩, tr _ _ hxb⟩
  · intro h; exact hay (by rw [add_assoc, h, add_zero])
  · intro h; exact hby (by rw [add_assoc, h, add_zero])
  · intro h; exact hxz (by rw [h])
  · rw [add_assoc, add_assoc, adj_add] at hab; exact adjB_iff.2 hab

theorem geo3 : ∀ d p p' e e' : ZMod 6, adjB (dirVec e) (dirVec d) = true → adjB (dirVec e') (dirVec d) = true →
    e ≠ e' → dirVec d + dirVec p ≠ 0 → dirVec d + dirVec p' ≠ 0 → adjB (dirVec e) (dirVec d + dirVec p) = true →
    adjB (dirVec e') (dirVec d + dirVec p') = true → eqAdj (dirVec d + dirVec p) (dirVec d + dirVec p') = false := by
  decide +kernel

/-- Two different nodes `z`, `z'` next to `y` and `x` are not next to a common edge of leaders. -/
theorem side_uniq {y x z z' a a' : Node} (hx : lattice.Adj y x) (hz : lattice.Adj y z) (hz' : lattice.Adj y z')
    (h1 : lattice.Adj z x) (h1' : lattice.Adj z' x) (h2 : lattice.Adj z a) (h2' : lattice.Adj z' a')
    (h3 : lattice.Adj x a) (h3' : lattice.Adj x a') (h4 : a = a' ∨ lattice.Adj a a') (hay : a ≠ y) (hay' : a' ≠ y) : z = z' := by
  obtain ⟨d, rfl⟩ := hx; obtain ⟨e, rfl⟩ := hz; obtain ⟨e', rfl⟩ := hz'; obtain ⟨p, rfl⟩ := h3; obtain ⟨p', rfl⟩ := h3'
  by_contra hne
  rw [add_assoc, add_assoc, add_right_inj, adj_add] at h4
  rw [add_assoc, adj_add] at h2 h2'
  have := geo3 d p p' e e' (adjB_iff.2 (adj_add.1 h1)) (adjB_iff.2 (adj_add.1 h1')) (fun h => hne (by rw [h]))
    (fun h => hay (by rw [add_assoc, h, add_zero])) (fun h => hay' (by rw [add_assoc, h, add_zero])) (adjB_iff.2 h2) (adjB_iff.2 h2')
  unfold eqAdj at this
  rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
  rcases h4 with h4 | h4
  · exact this.1 h4
  · rw [adjB_iff.2 h4] at this; cases this.2

theorem geo4 : ∀ d e : ZMod 6, adjB (dirVec d) (dirVec e) = true → e = d + 1 ∨ e = d - 1 := by decide +kernel

theorem rot1 : ∀ d : ZMod 6, (dirs.map fun k => d + 1 - k) = [d + 1, d, d - 1, d - 2, d - 3, d - 4] := by decide
theorem rot2 : ∀ d : ZMod 6, (dirs.map fun k => d - 1 - k) = [d - 1, d - 2, d - 3, d - 4, d - 5, d] := by decide
theorem rot3 : ∀ d : ZMod 6, d + 1 = d - 5 := by decide

theorem rot : ∀ (S : ZMod 6 → Bool) (d : ZMod 6), S d = false →
    (S (d + 1) = false → (dirs.map fun k => d + 1 - k).filter S = (dirs.map fun k => d - k).filter S) ∧
    (S (d - 1) = false → (dirs.map fun k => d - 1 - k).filter S = (dirs.map fun k => d - k).filter S) := by
  intro S d h0
  have e : (dirs.map fun k => d - k) = [d, d - 1, d - 2, d - 3, d - 4, d - 5] := by simp [dirs]
  have e1 := rot1 d
  have e2 := rot2 d
  have e3 := rot3 d
  constructor
  · intro h1
    rw [e, e1]
    have h1' := e3 ▸ h1
    simp [List.filter_cons, h0, h1, h1']
  · intro h1
    rw [e, e2]
    simp [List.filter_cons, h0, h1]

open scoped Classical

section Kids
variable {n : ℕ} {G : Geo (Fin n)} {σ : CState (Fin n) 23} {i v f : Fin n} {m : LMap}

/-- No father is its own grandchild. -/
theorem no_cycle (hv : G.par v = some f) : G.par f ≠ some v := by
  intro h; have h1 := G.depth_lt _ _ hv; have h2 := G.depth_lt _ _ h; omega

/-- `v` is the observer or next to it. -/
def Close (σ : CState (Fin n) 23) (i v : Fin n) : Prop := v = i ∨ lattice.Adj (hd σ i) (hd σ v)

theorem Close.ball (h : Loc G σ i m) (hv : Close σ i v) : hd σ v ∈ ball := by
  rcases hv with rfl | hv
  · rw [show hd σ v = 0 from h.zero]; exact zero_ball
  · exact h.near hv

theorem Close.ball' (h : Loc G σ i m) (hv : Close σ i v) {q : Fin n} (hq : lattice.Adj (hd σ v) (hd σ q)) : hd σ q ∈ Qtmc.ball := by
  rcases hv with rfl | hv
  · exact h.near hq
  · exact h.dist hv hq

/-- The children of a non-leader in the view. -/
theorem kids_iff (h : Loc G σ i m) (hG : G.Good (abs G σ)) (hv : Close σ i v) (hp : G.par v = some f) {y : Node} :
    y ∈ kids repaired m (hd σ v) ↔ ∃ q ∈ G.kids v, hd σ q = y := by
  simp only [kids, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5, q, rfl⟩ := h.nb_iff.1 h1
    refine ⟨q, ?_, rfl⟩
    have h6 := ((h.tgt_ h5).1 h2).1
    rw [G.mem]
    cases hq : G.par q with
    | none =>
      exfalso
      have hpt := (ptr_iff h.fit.snd).2 ⟨hq, h6⟩
      have hN := (norm_or hG).resolve_right (by
        rintro ⟨x, q', h7, -, h8, -, h9, -⟩
        by_cases hex : q = x
        · subst hex; rw [hpt] at h7; cases h7; rw [hp] at h8; cases h8
        · rw [h9 q hex] at hpt; cases hpt)
      rw [leader_of h h5 (norm_lead hG hN hq)] at h3; cases h3
    | some g =>
      cases hg : G.par g with
      | none =>
        obtain ⟨x, h7, h8⟩ := h.fit.kt q g _ hq hg h6
        rw [h.inj h8, h7] at hp; cases hp
      | some g' =>
        have := (h.fit.pf q g g' hq hg).symm.trans h6
        rw [h.inj (Option.some.inj this)]
  · rintro ⟨q, h1, rfl⟩
    rw [G.mem] at h1
    have h2 := (h.fit.af q v h1).symm
    have h3 := hv.ball' h h2
    have h4 := h.fit.pf q v f h1 hp
    refine ⟨h.nb_iff.2 ⟨h2, h3, q, rfl⟩, (h.tgt_ h3).2 ⟨h4, hv.ball h⟩, ?_⟩
    by_cases hqi : q = i
    · subst hqi; rw [show hd σ q = 0 from h.zero]; exact self_nl hG h h1
    · by_contra hl
      rw [Bool.not_eq_false] at hl
      obtain ⟨j, h5, h6⟩ := leader_inv h hG (fun e => hqi (h.hd_zero.1 e)) hl
      rw [h.inj h5] at h6
      rcases h6 with h6 | ⟨-, -, h6, -⟩
      · rw [h1] at h6; cases h6
      · rw [show tl σ q = _ from h4] at h6; cases h6

/-- The children in the order of the source, from the father or from a leader next to it. -/
theorem order_eq (h : Loc G σ i m) (hG : G.Good (abs G σ)) (hv : Close σ i v) (hp : G.par v = some f) {t : Node}
    (ht : (tl σ v = some t ∧ t ∈ ball) ∨ (tl σ v = none ∧ lfather repaired m (hd σ v) = some t))
    (h1 : lattice.Adj (hd σ v) t) (h2 : t = hd σ f ∨ (lattice.Adj t (hd σ f) ∧ t ∉ kids repaired m (hd σ v))) :
    order repaired m (hd σ v) = (G.kids v).map (hd σ) := by
  have hdir : order repaired m (hd σ v) =
      (dirs.map fun k => hd σ v + dirVec (dirTo (hd σ v) t - k)).filter fun z => decide (z ∈ kids repaired m (hd σ v)) := by
    unfold order
    have hs := h.at_ (hv.ball h)
    rcases ht with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [hs]; simp only [cellL, h3, Option.map_some, ite_eq_left h4]
    · rw [hs]; simp only [cellL, h3, Option.map_none, h4]
  have hK : ∀ y, decide (y ∈ kids repaired m (hd σ v)) = decide (∃ q ∈ G.kids v, hd σ q = y) := fun y =>
    decide_eq_decide.2 (kids_iff h hG hv hp)
  rw [hdir, show (G.kids v).map (hd σ) = _ from h.fit.ord v f hp]
  simp only [hK]
  rcases h2 with rfl | ⟨h2, h3⟩
  · rfl
  obtain ⟨d, hd'⟩ := h.fit.af v f hp
  obtain ⟨e, he⟩ := h1
  have h4 : e = d + 1 ∨ e = d - 1 := by
    refine geo4 d e (adjB_iff.2 ?_)
    rw [he, show hd σ f = _ from hd', adj_add] at h2
    exact h2.symm
  rw [show dirTo (hd σ v) t = e by rw [he, dirTo_add], show dirTo (σ.shape v).head (σ.shape f).head = d by rw [hd', dirTo_add]]
  let S : ZMod 6 → Bool := fun x => decide (∃ q ∈ G.kids v, hd σ q = hd σ v + dirVec x)
  have hSd : S d = false := by
    refine decide_eq_false ?_
    rintro ⟨q, h5, h6⟩
    rw [G.mem] at h5
    rw [h.inj (h6.trans hd'.symm)] at h5
    exact no_cycle hp h5
  have hSe : S e = false := by
    refine decide_eq_false ?_
    rw [kids_iff h hG hv hp, he] at h3; exact h3
  have key : ∀ x : ZMod 6, ((dirs.map fun k => hd σ v + dirVec (x - k)).filter fun y => decide (∃ q ∈ G.kids v, hd σ q = y)) =
      ((dirs.map fun k => x - k).filter S).map fun y => hd σ v + dirVec y := by
    intro x
    have : (dirs.map fun k => hd σ v + dirVec (x - k)) = (dirs.map fun k => x - k).map fun y => hd σ v + dirVec y := by
      rw [List.map_map]; rfl
    rw [this, List.filter_map]; rfl
  refine (key e).trans (Eq.trans ?_ (key d).symm)
  congr 1
  rcases h4 with rfl | rfl
  · exact (rot S d hSd).1 hSe
  · exact (rot S d hSd).2 hSe

/-! ### The father of a child of a leader -/

/-- The leaders next to `v` in the view. -/
abbrev Ls (m : LMap) (y : Node) : List Node := (nb m y).filter (leader repaired m)

theorem nb_nodup (y : Node) : (nb m y).Nodup := by
  refine List.Nodup.filter _ (List.Nodup.map (fun a b e => vb_dirVec_inj a b (add_left_cancel e)) (by decide))

/-- Of two leaders next to `v` the father is chosen. -/
theorem pick_father (h : Loc G σ i m) (hp : G.par v = some f) (hf : G.par f = none) {x : Fin n} (hx : G.par x = none)
    (hfx : f ≠ x) (ha : lattice.Adj (hd σ v) (hd σ x)) {a b : Node}
    (hab : (a = hd σ f ∧ b = hd σ x) ∨ (a = hd σ x ∧ b = hd σ f)) :
    (if adjB a b then if (dirTo a b - dirTo a (hd σ v)).val < (dirTo b a - dirTo b (hd σ v)).val then some a else some b else none) =
      some (hd σ f) := by
  have h1 := h.fit.cw v f x hp hf hx hfx ha
  have h2 := h.fit.rr f x hf hx hfx
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_left (adjB_iff.2 h2), ite_eq_left h1]
  · rw [ite_eq_left (adjB_iff.2 h2.symm), ite_eq_right (not_lt.2 h1.le)]

/-- If only true leaders are recognized next to `v`, the father is found. -/
theorem lf_true (h : Loc G σ i m) (hp : G.par v = some f) (hf : G.par f = none) (hfL : hd σ f ∈ Ls m (hd σ v))
    (hall : ∀ y ∈ Ls m (hd σ v), ∃ x, hd σ x = y ∧ G.par x = none) : lfather repaired m (hd σ v) = some (hd σ f) := by
  have hnd : (Ls m (hd σ v)).Nodup := List.Nodup.filter _ (nb_nodup _)
  have hadj : ∀ y ∈ Ls m (hd σ v), lattice.Adj (hd σ v) y := fun y hy => (h.nb_iff.1 (List.mem_filter.1 hy).1).1
  unfold lfather
  change (match Ls m (hd σ v) with | [x] => some x | [a, b] => _ | _ => none) = _
  generalize Ls m (hd σ v) = L at *
  match L, hfL, hall, hnd, hadj with
  | [], hfL, _, _, _ => cases hfL
  | [x], hfL, _, _, _ => simp only [List.mem_singleton] at hfL; simp only [hfL]
  | [a, b], hfL, hall, hnd, hadj =>
    obtain ⟨x, rfl, hx⟩ := hall a (by simp)
    obtain ⟨y, rfl, hy⟩ := hall b (by simp)
    have hxy : x ≠ y := by rintro rfl; simp at hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfL
    rcases hfL with h1 | h1
    · obtain rfl := h.inj h1
      exact pick_father h hp hf hy hxy (hadj _ (by simp)) (Or.inl ⟨rfl, rfl⟩)
    · obtain rfl := h.inj h1
      exact pick_father h hp hf hx hxy.symm (hadj _ (by simp)) (Or.inr ⟨rfl, rfl⟩)
  | a :: b :: c :: L, _, hall, hnd, hadj =>
    exfalso
    obtain ⟨x, rfl, hx⟩ := hall a (by simp)
    obtain ⟨y, rfl, hy⟩ := hall b (by simp)
    obtain ⟨z, rfl, hz⟩ := hall c (by simp)
    have hxy : x ≠ y := by rintro rfl; simp at hnd
    have hxz : x ≠ z := by rintro rfl; simp at hnd
    have hyz : y ≠ z := by rintro rfl; simp at hnd
    exact no_three (hadj (hd σ x) (by simp)) (hadj (hd σ y) (by simp)) (hadj (hd σ z) (by simp))
      (h.fit.rr x y hx hy hxy) (h.fit.rr x z hx hz hxz) (h.fit.rr y z hy hz hyz)

/-- A leader that is taken for the father is the father. -/
theorem lf_sound (h : Loc G σ i m) (hp : G.par v = some f) (hf : G.par f = none) (hfL : hd σ f ∈ Ls m (hd σ v)) {x : Fin n}
    (hx : G.par x = none) (hl : lfather repaired m (hd σ v) = some (hd σ x)) : f = x := by
  have hadj : ∀ y ∈ Ls m (hd σ v), lattice.Adj (hd σ v) y := fun y hy => (h.nb_iff.1 (List.mem_filter.1 hy).1).1
  unfold lfather at hl
  change (match Ls m (hd σ v) with | [x] => some x | [a, b] => _ | _ => none) = _ at hl
  generalize Ls m (hd σ v) = L at *
  match L, hfL, hadj, hl with
  | [], hfL, _, _ => cases hfL
  | [y], hfL, _, hl => simp only [List.mem_singleton] at hfL; simp only [← hfL, Option.some.injEq] at hl; exact h.inj hl
  | [a, b], hfL, hadj, hl =>
    by_contra hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfL
    simp only at hl
    have hxab : hd σ x = a ∨ hd σ x = b := by
      split at hl
      · split at hl
        · exact Or.inl (Option.some.inj hl).symm
        · exact Or.inr (Option.some.inj hl).symm
      · cases hl
    have hfx : hd σ f ≠ hd σ x := fun e => hne (h.inj e)
    have hab : (a = hd σ f ∧ b = hd σ x) ∨ (a = hd σ x ∧ b = hd σ f) := by
      rcases hfL with h1 | h1 <;> rcases hxab with h2 | h2
      · exact absurd (h1.trans h2.symm) hfx
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
      · exact absurd (h1.trans h2.symm) hfx
    have hax : lattice.Adj (hd σ v) (hd σ x) := by
      rcases hxab with h1 | h1 <;> rw [h1] <;> exact hadj _ (by simp)
    rw [pick_father h hp hf hx hne hax hab] at hl
    exact hfx (Option.some.inj hl)
  | a :: b :: c :: L, _, _, hl => cases hl

end Kids

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## The decision of a non-leader on its view -/

theorem turnOf_map {α β : Type} (O : Opts) (fc : Hue) (gi : Option Bool) (p : α → β) (K : List α) {h : α → Hue} {h' : β → Hue}
    (e : ∀ z ∈ K, h' (p z) = h z) : turnOf O fc gi (K.map p) h' = (turnOf O fc gi K h).map p := by
  have fm : ∀ P : β → Bool, ∀ Q : α → Bool, (∀ z ∈ K, P (p z) = Q z) → (K.map p).find? P = (K.find? Q).map p := by
    intro P Q hPQ
    rw [List.find?_map]
    congr 1
    exact find_congr fun z hz => hPQ z hz
  have ha : ((K.map p).all fun z => (h' z).isEnd) = K.all fun z => (h z).isEnd := by
    rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun z hz => by simp only [Function.comp, e z hz]
  unfold turnOf
  rw [ha, fm _ (fun z => opp gi (h z).ic) fun z hz => by rw [e z hz], fm _ (fun z => !(h z).isEnd) fun z hz => by rw [e z hz],
    fm _ (fun z => !(h z == .En)) fun z hz => by rw [e z hz]]
  split
  · rfl
  · cases K.find? fun z => !(h z).isEnd <;> rfl

theorem turnOf_gi {α : Type} (O : Opts) {fc : Hue} (hc : fc ≠ .C) (gi gi' : Option Bool) (K : List α) (h : α → Hue) :
    turnOf O fc gi K h = turnOf O fc gi' K h := by
  unfold turnOf
  have : (fc == Hue.C) = false := by simpa using hc
  simp only [this, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]

section NonLeader
variable {n : ℕ} {G : Geo (Fin n)} {σ : CState (Fin n) 23} {i f g : Fin n} {m : LMap}

/-- The action in the coordinates of the observer that a decision stands for. -/
def lden (σ : CState (Fin n) 23) (δ : Dn (Fin n)) : LAct :=
  ⟨δ.re, match δ.mv with | .stay => .stay | .back => .back | .go q => .go (hd σ q), false⟩

/-- Every expanded leader works with a child. -/
abbrev Norm (G : Geo (Fin n)) (σ : CState (Fin n) 23) : Prop :=
  ∀ x q, (abs G σ).ptr x = some q → G.par q = some x ∧ (abs G σ).out q = false

/-- What P1 asks of the particle `i`. -/
def Fine (G : Geo (Fin n)) (σ : CState (Fin n) 23) (i : Fin n) (a : LAct) : Prop :=
  ∃ δ, G.Valid (abs G σ) i δ ∧ a = lden σ δ ∧ (δ.mv = .back → G.par i ≠ none →
      ∃ x, G.par x = none ∧ tl σ i = some (hd σ x) ∧ (hc σ x).isLe = false) ∧
    (G.Must (abs G σ) i → G.Ok (abs G σ) i δ)

theorem Fine.nop' (h : ¬ G.Must (abs G σ) i) : Fine G σ i nop :=
  ⟨⟨none, .stay⟩, .nop, rfl, fun e => (by cases e), fun e => absurd e h⟩

/-- The rule for a non-leader below the father `f`, read off the trees. -/
theorem nlCore_eq (h : Loc G σ i m) (hf : hd σ f ∈ ball) (ho : order repaired m 0 = (G.kids i).map (hd σ)) :
    nlCore repaired m (hc σ i) (hd σ f) =
      match coreH repaired (hc σ f) (hc σ i) (summ ((G.kids i).map (abs G σ).col)) with | some a => take a | none => nop := by
  unfold nlCore
  rw [h.hue_ hf]
  simp only
  have : (order repaired m 0).filterMap (hue m) = (G.kids i).map (abs G σ).col := by
    rw [ho, List.filterMap_map, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun q hq => ?_
    have := (h.fit.af q i ((G.mem i q).1 hq)).symm
    exact h.hue_ (h.near this)
  rw [this]
  cases coreH repaired (hc σ f) (hc σ i) (summ ((G.kids i).map (abs G σ).col)) <;> rfl

theorem nlCore_end (h : Loc G σ i m) (hf : hd σ f ∈ ball) (h1 : (hc σ f).isEnd = true) {b : Bool} (h2 : hc σ i = .E b) :
    nlCore repaired m (hc σ i) (hd σ f) = nop := by
  unfold nlCore
  rw [h.hue_ hf, h2]
  simp only
  rw [chk_end_rest _ (mem_hues _) h1 b _ (mem_summs _)]

/-- `dec`, unfolded. -/
theorem dec_eq (hp : G.par i = some f) : G.dec (abs G σ).toTState i =
    if hc σ i ≠ .En ∧ G.turn (abs G σ).toTState f = some i then
      coreH repaired (hc σ f) (hc σ i) (summ ((G.kids i).map (abs G σ).col)) else none := by
  unfold Forest.dec; rw [hp]; rfl

/-- The outcome of `nlCore` when it is the turn of `i`. -/
theorem fine_core (hp : G.par i = some f) (hout : (abs G σ).out i = false) (h1 : hc σ i ≠ .En)
    (h2 : G.turn (abs G σ).toTState f = some i) :
    Fine G σ i (match coreH repaired (hc σ f) (hc σ i) (summ ((G.kids i).map (abs G σ).col)) with
      | some a => take a | none => nop) := by
  have hd' := dec_eq (σ := σ) hp
  rw [ite_eq_left ⟨h1, h2⟩] at hd'
  cases hc' : coreH repaired (hc σ f) (hc σ i) (summ ((G.kids i).map (abs G σ).col)) with
  | none =>
    refine Fine.nop' fun hM => ?_
    rw [hc'] at hd'
    cases hM with
    | node a h => rw [hd'] at h; cases h
    | back h => rw [hout] at h; cases h
    | _ => simp_all
  | some a =>
    rw [hc'] at hd'
    exact ⟨⟨some a, .stay⟩, .ok (.node a hd'), rfl, fun e => (by cases e), fun _ => .node a hd'⟩

/-- Nothing to do when it is not the turn of `i`. -/
theorem fine_nop (hp : G.par i = some f) (hout : (abs G σ).out i = false)
    (h : G.dec (abs G σ).toTState i = none) : Fine G σ i nop := by
  refine Fine.nop' fun hM => ?_
  cases hM with
  | node a h' => rw [h] at h'; cases h'
  | back h => rw [hout] at h; cases h
  | _ => simp_all

variable (hG : G.Good (abs G σ))
include hG

/-- The leaders next to `v` that an expanded particle recognizes are leaders. -/
theorem Ls_exp (h : Loc G σ i m) (hi : tl σ i ≠ none) (hp : G.par i = some f) {w y : Node} (hy : y ∈ Ls m w) :
    ∃ x, hd σ x = y ∧ G.par x = none := by
  rw [List.mem_filter] at hy
  obtain ⟨-, hb, x, rfl⟩ := h.nb_iff.1 hy.1
  refine ⟨x, rfl, ?_⟩
  by_cases hx : x = i
  · subst hx; rw [show hd σ x = 0 from h.zero, self_nl hG h hp] at hy; cases hy.2
  · rw [leader_exp h hi hx hb] at hy; exact lead_root hG hy.2

/-- A non-leader below a non-leader. -/
theorem fine_deep (h : Loc G σ i m) (hp : G.par i = some f) (hf : G.par f = some g) : Fine G σ i (rule repaired m) := by
  have htl : tl σ i = some (hd σ f) := h.fit.pf i f g hp hf
  have hne : tl σ i ≠ none := by rw [htl]; simp
  have hcon : con m 0 = false := by
    cases e : con m 0 with
    | false => rfl
    | true => exact absurd (h.con_zero.1 e) hne
  have hif : lattice.Adj (hd σ i) (hd σ f) := h.fit.af i f hp
  have hfb := h.near hif
  have hfi : f ≠ i := by rintro rfl; exact no_cycle hp hp
  have hout : (abs G σ).out i = false := by
    cases e : (abs G σ).out i with
    | false => rfl
    | true => obtain ⟨⟨f', h1, h2⟩, -⟩ := out_iff.1 e; rw [hp] at h1; cases h1; rw [hf] at h2; cases h2
  rw [rule_nl hG h hp (fun _ e => absurd e hne)]
  have hlf : leader repaired m (hd σ f) = false := by
    rw [leader_exp h hne hfi hfb]; exact hG.inv.plain f g hf
  have hself : (m 0).bind LCell.ext = some (some (hd σ f)) := by
    rw [h.self]; simp [cellL, htl, hfb]
  have hnl : nl repaired m (hc σ i) = if con m (hd σ f) ∧ clique m (hd σ f) ∧ lfather repaired m (hd σ f) = none then nop
      else if hc σ i = .En then nop else if isTurn repaired m (hd σ f) then nlCore repaired m (hc σ i) (hd σ f) else nop := by
    unfold nl
    rw [ite_eq_right (by rw [hcon]; simp), hself]
    simp only [hlf, Bool.false_eq_true, ite_false]
  rw [hnl]
  rcases norm_or hG with hN | ⟨x, q, h1, h2, h3, h4, h5, hQ, h6⟩
  swap
  · -- all have ended
    have hei : (hc σ i).isEnd = true := hQ.fin i f hp
    have hef : (hc σ f).isEnd = true := hQ.fin f g hf
    have hd0 := quiet_dec hG hQ (u := i) fun y _ e => by
      by_cases hyx : y = x
      · subst hyx; rw [h1] at e; cases e; rw [hp] at h3; cases h3
      · rw [h5 y hyx] at e; cases e
    have hall : (if con m (hd σ f) ∧ clique m (hd σ f) ∧ lfather repaired m (hd σ f) = none then nop
      else if hc σ i = .En then nop else if isTurn repaired m (hd σ f) then nlCore repaired m (hc σ i) (hd σ f) else nop) = nop := by
      split
      · rfl
      split
      · rfl
      split
      · next hn _ =>
        obtain ⟨b, hb⟩ : ∃ b, hc σ i = .E b := by cases e : hc σ i <;> simp_all [Hue.isEnd]
        exact nlCore_end h hfb hef hb
      · rfl
    rw [hall]
    exact fine_nop hp hout hd0
  -- the father of the father is found
  have hclose : Close σ i f := Or.inr hif
  have hfg := h.fit.af f g hf
  have hgb := h.dist hif hfg
  have hgi : g ≠ i := fun e => no_cycle hp (by rw [hf, e])
  have hlfa : G.par g = none → lfather repaired m (hd σ f) = some (hd σ g) := fun hg =>
    lf_true h hf hg (List.mem_filter.2 ⟨h.nb_iff.2 ⟨hfg, hgb, g, rfl⟩, leader_of h hgb (norm_lead hG hN hg)⟩)
      fun y hy => Ls_exp hG h hne hp hy
  have hford : order repaired m (hd σ f) = (G.kids f).map (hd σ) := by
    cases hg : G.par g with
    | some g' =>
      exact order_eq h hG hclose hf (Or.inl ⟨h.fit.pf f g g' hf hg, hgb⟩) hfg (Or.inl rfl)
    | none =>
      cases ht : tl σ f with
      | none => exact order_eq h hG hclose hf (Or.inr ⟨ht, hlfa hg⟩) hfg (Or.inl rfl)
      | some y =>
        obtain ⟨x, hx, rfl⟩ := h.fit.kt f g y hf hg ht
        have hfx : lattice.Adj (hd σ f) (hd σ x) := h.fit.snd.adj f _ ht
        refine order_eq h hG hclose hf (Or.inl ⟨ht, h.dist hif hfx⟩) hfx ?_
        by_cases hxg : x = g
        · exact Or.inl (by rw [hxg])
        · refine Or.inr ⟨h.fit.rr x g hx hg hxg, fun hk => ?_⟩
          obtain ⟨q, h1, h2⟩ := (kids_iff h hG hclose hf).1 hk
          rw [G.mem, h.inj h2, hx] at h1; cases h1
  have hturn : isTurn repaired m (hd σ f) = true ↔ G.turn (abs G σ).toTState f = some i := by
    unfold isTurn
    simp only
    generalize hgi' : Option.bind _ (icAt m) = gi
    have hGt : G.turn (abs G σ).toTState f = turnOf repaired (hc σ f) (hc σ g).ic (G.kids f) (abs G σ).col := by
      unfold Forest.turn; rw [hf]; rfl
    have hgg : hc σ f = .C → gi = (hc σ g).ic := by
      intro hC
      rw [← hgi', h.at_ hfb]
      cases hg : G.par g with
      | some g' =>
        have : tl σ f = some (hd σ g) := h.fit.pf f g g' hf hg
        simp only [cellL, this, Option.map_some, ite_eq_left hgb, Option.bind_some]
        exact h.icAt_ hgb
      | none =>
        have hof : (abs G σ).out f = false := by
          cases e : (abs G σ).out f with
          | false => rfl
          | true => have := (hG.ot f e).2; rw [abs_col, show hueOf (σ.colour f) = _ from hC] at this; cases this
        have : tl σ f = none := kid_tail hf hg hof
        simp only [cellL, this, Option.map_none]
        have hpt := (hG.inv.canc f g hf hC).2 hg
        have htg := ((ptr_iff h.fit.snd).1 hpt).2
        have : ((nb m (hd σ f)).find? fun x => leader repaired m x && tgt m x == some (hd σ f)) = some (hd σ g) := by
          refine (find_uniq ?_).2 ⟨h.nb_iff.2 ⟨hfg, hgb, g, rfl⟩, ?_⟩
          · have hu : ∀ a ∈ nb m (hd σ f), (leader repaired m a && tgt m a == some (hd σ f)) = true → a = hd σ g := by
              intro a ha h1
              rw [Bool.and_eq_true, beq_iff_eq] at h1
              obtain ⟨x, rfl, hx⟩ := Ls_exp hG h hne hp (List.mem_filter.2 ⟨ha, h1.1⟩)
              have hxb := (h.nb_iff.1 ha).2.1
              have := (hN x f ((ptr_iff h.fit.snd).2 ⟨hx, ((h.tgt_ hxb).1 h1.2).1⟩)).1
              rw [hf] at this; cases this; rfl
            exact fun a ha b hb h1 h2 => (hu a ha h1).trans (hu b hb h2).symm
          · rw [Bool.and_eq_true, beq_iff_eq]
            exact ⟨leader_of h hgb (norm_lead hG hN hg), (h.tgt_ hgb).2 ⟨htg, hfb⟩⟩
        rw [this]
        exact h.icAt_ hgb
    have hgg' : turnOf repaired (hc σ f) gi (G.kids f) (abs G σ).col = G.turn (abs G σ).toTState f := by
      rw [hGt]
      by_cases hC : hc σ f = .C
      · rw [hgg hC]
      · exact turnOf_gi _ hC _ _ _ _
    rw [hford, show ((hue m (hd σ f)).getD .n) = hc σ f by rw [h.hue_ hfb]; rfl,
      turnOf_map _ _ _ (hd σ) (G.kids f) (h := (abs G σ).col) (fun z hz => by
        rw [h.hue_ (hclose.ball' h (h.fit.af z f ((G.mem f z).1 hz)).symm)]; rfl), hgg', beq_iff_eq, Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, h1, h2⟩; rw [h1, h.hd_zero.1 h2]
    · intro h1; exact ⟨i, h1, h.zero⟩
  rw [ite_eq_right (by
    rintro ⟨h1, -, h2⟩
    cases hg : G.par g with
    | none => rw [hlfa hg] at h2; cases h2
    | some g' => rw [h.con_ hfb, show tl σ f = _ from h.fit.pf f g g' hf hg] at h1; cases h1)]
  by_cases hEn : hc σ i = .En
  · rw [ite_eq_left hEn]
    refine fine_nop hp hout ?_
    rw [dec_eq hp, ite_eq_right fun e => e.1 hEn]
  rw [ite_eq_right hEn]
  by_cases hT : G.turn (abs G σ).toTState f = some i
  · rw [ite_eq_left (hturn.2 hT)]
    have ho : order repaired m 0 = (G.kids i).map (hd σ) := by
      have := order_eq h hG (Or.inl rfl) hp (Or.inl ⟨htl, hfb⟩) hif (Or.inl rfl)
      rwa [show hd σ i = 0 from h.zero] at this
    rw [nlCore_eq h hfb ho]
    exact fine_core hp hout hEn hT
  · rw [ite_eq_right fun e => hT (hturn.1 e)]
    refine fine_nop hp hout ?_
    rw [dec_eq hp, ite_eq_right fun e => hT e.2]

/-- A child of a leader that is still expanded. -/
theorem fine_out (h : Loc G σ i m) (hp : G.par i = some f) (hf : G.par f = none) {y : Node} (hy : tl σ i = some y) :
    Fine G σ i (rule repaired m) := by
  obtain ⟨x, hx, rfl⟩ := h.fit.kt i f y hp hf hy
  have hne : tl σ i ≠ none := by rw [hy]; simp
  have hout : (abs G σ).out i = true := out_iff.2 ⟨⟨f, hp, hf⟩, hne⟩
  have hix : lattice.Adj (hd σ i) (hd σ x) := h.fit.snd.adj i _ hy
  have hxb := h.near hix
  have hxi : x ≠ i := by rintro rfl; rw [hp] at hx; cases hx
  have hN := (norm_or hG).resolve_right (by rintro ⟨x, q, -, -, -, -, -, hQ, -⟩; rw [hQ.out] at hout; cases hout)
  rw [rule_nl hG h hp (fun _ e => absurd e hne)]
  have hself : (m 0).bind LCell.ext = some (some (hd σ x)) := by
    rw [h.self]; simp [cellL, hy, hxb]
  have hcon : con m 0 = false := by
    cases e : con m 0 with
    | false => rfl
    | true => exact absurd (h.con_zero.1 e) hne
  have hnl : nl repaired m (hc σ i) = if hueB m Hue.isLe (hd σ x) then nop else ⟨none, .back, false⟩ := by
    unfold nl
    rw [ite_eq_right (by rw [hcon]; simp), hself]
    simp only [leader_of h hxb (norm_lead hG hN hx), ite_true]
  rw [hnl, h.hueB_ hxb]
  cases hle : (hc σ x).isLe with
  | true =>
    rw [ite_eq_left rfl]
    refine Fine.nop' fun hM => ?_
    cases hM with
    | node a h' => rw [dec_out hG h'] at hout; cases hout
    | back _ hl => have := hl x hx; rw [abs_col] at this; rw [this] at hle; cases hle
    | _ => simp_all
  | false =>
    rw [ite_eq_right (by simp)]
    exact ⟨⟨none, .back⟩, .ok (.back hout ⟨x, hx, hle⟩), rfl, fun _ _ => ⟨x, hx, hy, hle⟩, fun _ => .back hout ⟨x, hx, hle⟩⟩

/-- The father that a contracted child of a leader sees: the father, or a node next to it that is no child. -/
theorem lf_own (h : Loc G σ i m) (hN : Norm G σ) (hp : G.par i = some f) (hf : G.par f = none) :
    ∃ t, lfather repaired m (hd σ i) = some t ∧ lattice.Adj (hd σ i) t ∧
      (t = hd σ f ∨ (lattice.Adj t (hd σ f) ∧ t ∉ kids repaired m (hd σ i))) := by
  have hz : hd σ i = 0 := h.zero
  have hif := h.fit.af i f hp
  have hfL : hd σ f ∈ Ls m (hd σ i) :=
    List.mem_filter.2 ⟨h.nb_iff.2 ⟨hif, h.near hif, f, rfl⟩, leader_of h (h.near hif) (norm_lead hG hN hf)⟩
  by_cases hall : ∀ y ∈ Ls m (hd σ i), ∃ x, hd σ x = y ∧ G.par x = none
  · exact ⟨_, lf_true h hp hf hfL hall, hif, Or.inl rfl⟩
  push Not at hall
  obtain ⟨z, hzL, hzn⟩ := hall
  have hadj : ∀ y ∈ Ls m (hd σ i), lattice.Adj (hd σ i) y := fun y hy => (h.nb_iff.1 (List.mem_filter.1 hy).1).1
  have inv : ∀ y ∈ Ls m (hd σ i), (∃ x, hd σ x = y ∧ G.par x = none) ∨ (∃ x, hd σ x = y ∧ G.par x ≠ none ∧
      ∃ a b, G.par a = none ∧ G.par b = none ∧ lattice.Adj y (hd σ a) ∧ lattice.Adj y (hd σ b) ∧
        lattice.Adj (hd σ a) (hd σ b)) := by
    intro y hy
    have hy0 : y ≠ 0 := by rintro rfl; exact (hadj _ hy).ne hz
    obtain ⟨j, h1, h2 | ⟨⟨f', h2⟩, -, -, -, a, b, h3, h4, h5, h6, h7, -⟩⟩ := leader_inv h hG hy0 (List.mem_filter.1 hy).2
    · exact Or.inl ⟨j, h1, h2⟩
    · exact Or.inr ⟨j, h1, by rw [h2]; simp, a, b, h3, h4, h5, h6, h7⟩
  have hroot : ∀ a b, G.par a = none → G.par b = none → hd σ a = hd σ b ∨ lattice.Adj (hd σ a) (hd σ b) := by
    intro a b ha hb
    by_cases hab : a = b
    · exact Or.inl (by rw [hab])
    · exact Or.inr (h.fit.rr a b ha hb hab)
  have hnr : ∀ a, G.par a = none → hd σ a ≠ hd σ i := fun a ha e => by rw [h.inj e, hp] at ha; cases ha
  -- a false leader is next to each leader that is next to the observer
  have side : ∀ y ∈ Ls m (hd σ i), (¬ ∃ x, hd σ x = y ∧ G.par x = none) → ∀ x, G.par x = none →
      lattice.Adj (hd σ i) (hd σ x) → lattice.Adj y (hd σ x) ∧
        ∃ a, G.par a = none ∧ lattice.Adj y (hd σ a) ∧ lattice.Adj (hd σ x) (hd σ a) := by
    intro y hy hyn x hx hix
    rcases inv y hy with h1 | ⟨j, h1, -, a, b, h2, h3, h4, h5, h6⟩
    · exact absurd h1 hyn
    · refine ⟨side_adj hix (hadj y hy) h4 h5 h6 (hroot x a hx h2) (hroot x b hx h3) (hnr a h2) (hnr b h3)
        fun e => hyn ⟨x, e, hx⟩, ?_⟩
      by_cases hxa : x = a
      · subst hxa; exact ⟨b, h3, h5, h6⟩
      · exact ⟨a, h2, h4, h.fit.rr x a hx h2 hxa⟩
  have hzn' : ¬ ∃ x, hd σ x = z ∧ G.par x = none := fun ⟨x, e1, e2⟩ => hzn x e1 e2
  obtain ⟨hzf, a, ha, hza, hfa⟩ := side z hzL hzn' f hf hif
  have honly : ∀ y ∈ Ls m (hd σ i), y = hd σ f ∨ y = z := by
    intro y hy
    by_cases hyr : ∃ x, hd σ x = y ∧ G.par x = none
    · left
      obtain ⟨x, rfl, hx⟩ := hyr
      by_contra hne
      have hxf : x ≠ f := fun e => hne (by rw [e])
      exact no_three (hadj _ hy) hif (hadj z hzL) (h.fit.rr x f hx hf hxf) (side z hzL hzn' x hx (hadj _ hy)).1.symm hzf.symm
    · right
      obtain ⟨hyf, a', ha', hya, hfa'⟩ := side y hy hyr f hf hif
      exact side_uniq hif (hadj y hy) (hadj z hzL) hyf hzf hya hza hfa' hfa (hroot a' a ha' ha) (hnr a' ha') (hnr a ha)
  have hnd : (Ls m (hd σ i)).Nodup := List.Nodup.filter _ (nb_nodup _)
  have hfz : hd σ f ≠ z := fun e => hzn' ⟨f, e, hf⟩
  have hkid : z ∉ kids repaired m (hd σ i) := by
    intro hk
    have h1 := (List.mem_filter.1 hk).2
    rw [Bool.and_eq_true, (List.mem_filter.1 hzL).2] at h1
    cases h1.2
  have hlist : Ls m (hd σ i) = [hd σ f, z] ∨ Ls m (hd σ i) = [z, hd σ f] := by
    generalize Ls m (hd σ i) = L at *
    match L, hfL, hzL, honly, hnd with
    | [], h1, _, _, _ => cases h1
    | [a], h1, h2, _, _ => simp only [List.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hfz
    | [a, b], h1, h2, _, _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hfz
      · exact Or.inl (by rw [h1, h2])
      · exact Or.inr (by rw [h1, h2])
      · exact absurd (h1.trans h2.symm) hfz
    | a :: b :: c :: L, _, _, h3, h4 =>
      exfalso
      have a1 := h3 a (by simp); have a2 := h3 b (by simp); have a3 := h3 c (by simp)
      simp only [List.nodup_cons, List.mem_cons, not_or] at h4
      obtain ⟨⟨b1, b2, -⟩, ⟨b3, -⟩, -⟩ := h4
      rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases a3 with rfl | rfl <;> simp_all
  have hres : lfather repaired m (hd σ i) = some (hd σ f) ∨ lfather repaired m (hd σ i) = some z := by
    unfold lfather
    change (match Ls m (hd σ i) with | [x] => some x | [a, b] => _ | _ => none) = _ ∨
      (match Ls m (hd σ i) with | [x] => some x | [a, b] => _ | _ => none) = _
    rcases hlist with e | e <;> rw [e] <;> simp only
    · rw [ite_eq_left (adjB_iff.2 hzf.symm)]; split <;> simp
    · rw [ite_eq_left (adjB_iff.2 hzf)]; split <;> simp
  rcases hres with e | e
  · exact ⟨_, e, hif, Or.inl rfl⟩
  · exact ⟨_, e, hadj z hzL, Or.inr ⟨hzf, hkid⟩⟩

/-- A contracted child of a leader. -/
theorem fine_kid (h : Loc G σ i m) (hp : G.par i = some f) (hf : G.par f = none) (hy : tl σ i = none) :
    Fine G σ i (rule repaired m) := by
  have hz : hd σ i = 0 := h.zero
  have hif := h.fit.af i f hp
  have hfb := h.near hif
  have hout : (abs G σ).out i = false := by
    cases e : (abs G σ).out i with
    | false => rfl
    | true => exact absurd hy (out_iff.1 e).2
  have hord : (hc σ i).isOrd = true → Norm G σ := fun e => (norm_or hG).resolve_right (by
    rintro ⟨x, q, -, -, -, -, -, hQ, -⟩
    have := hQ.fin i f hp; rw [abs_col] at this
    cases e' : hc σ i <;> simp_all [Hue.isOrd, Hue.isEnd])
  rw [rule_nl hG h hp (fun e _ => by
    obtain ⟨x, h1, h2, h3⟩ := h.fit.nle i f hp hf hy
    have hxb := h.near h2
    refine ⟨hd σ x, h.oth_iff.2 ⟨hxb, x, ?_, rfl⟩, leader_of h hxb (norm_lead hG (hord e) h1), by rw [h.hueB_ hxb]; exact h3⟩
    rintro rfl; rw [hp] at h1; cases h1)]
  have hself : (m 0).bind LCell.ext = none := by rw [h.self]; simp [cellL, hy]
  have hnl : nl repaired m (hc σ i) = if hc σ i = .En then nop else
      match (nb m 0).find? fun x => leader repaired m x && tgt m x == some 0 with
      | some x => nlCore repaired m (hc σ i) x | none => nop := by
    unfold nl
    rw [ite_eq_right (by
      rintro ⟨h1, -, h2⟩
      refine h2 (List.any_eq_true.2 ⟨hd σ f, ?_, leader_of h hfb (norm_lead hG (hord h1) hf)⟩)
      rw [← hz]; exact h.nb_iff.2 ⟨hif, hfb, f, rfl⟩), hself]
    rfl
  rw [hnl]
  by_cases hEn : hc σ i = .En
  · rw [ite_eq_left hEn]
    refine fine_nop hp hout ?_
    rw [dec_eq hp, ite_eq_right fun e => e.1 hEn]
  rw [ite_eq_right hEn]
  cases hfi : (nb m 0).find? fun x => leader repaired m x && tgt m x == some 0 with
  | none =>
    refine fine_nop hp hout ?_
    rw [dec_eq hp, ite_eq_right]
    rintro ⟨-, h1⟩
    rw [turn_root hf] at h1
    have h2 := ((ptr_iff h.fit.snd).1 h1).2
    have hN := (norm_or hG).resolve_right (by
      rintro ⟨x, q, h3, -, h4, -, h5, -⟩
      by_cases hx : f = x
      · subst hx; rw [h1] at h3; cases h3; rw [hp] at h4; cases h4
      · rw [h5 f hx] at h1; cases h1)
    have := List.find?_eq_none.1 hfi (hd σ f) (by rw [← hz]; exact h.nb_iff.2 ⟨hif, hfb, f, rfl⟩)
    refine this ?_
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨leader_of h hfb (norm_lead hG hN hf), (h.tgt_ hfb).2 ⟨h2.trans (congrArg some hz), zero_ball⟩⟩
  | some x =>
    have h1 := List.mem_of_find?_eq_some hfi
    have h2 := List.find?_some hfi
    rw [Bool.and_eq_true, beq_iff_eq] at h2
    rw [← hz] at h1
    obtain ⟨h3, h4, j, rfl⟩ := h.nb_iff.1 h1
    have h5 := ((h.tgt_ h4).1 h2.2).1
    have hj0 : hd σ j ≠ 0 := by rw [← hz]; exact h3.ne.symm
    obtain ⟨j', h6, h7⟩ := leader_inv h hG hj0 h2.1
    rw [h.inj h6] at h7
    have hjr : G.par j = none := by
      rcases h7 with h7 | ⟨-, -, h7, -⟩
      · exact h7
      · rw [h5] at h7; cases h7
    have hpt := (ptr_iff (q := i) h.fit.snd).2 ⟨hjr, by rw [show (σ.shape i).head = 0 from hz]; exact h5⟩
    have hN := (norm_or hG).resolve_right (by
      rintro ⟨x, q, h3, -, h4, -, h5, -⟩
      by_cases hx : j = x
      · subst hx; rw [hpt] at h3; cases h3; rw [hp] at h4; cases h4
      · rw [h5 j hx] at hpt; cases hpt)
    have hjf := (hN j i hpt).1
    rw [hp] at hjf; cases hjf
    obtain ⟨t, h8, h9, h10⟩ := lf_own hG h hN hp hf
    have ho := order_eq h hG (Or.inl rfl) hp (Or.inr ⟨hy, h8⟩) h9 h10
    rw [hz] at ho
    simp only
    rw [nlCore_eq h hfb ho]
    exact fine_core hp hout hEn (by rw [turn_root hf]; exact hpt)

/-- **P1 for non-leaders.** -/
theorem fine_nonleader (h : Loc G σ i m) (hp : G.par i = some f) : Fine G σ i (rule repaired m) := by
  cases hf : G.par f with
  | some g => exact fine_deep hG h hp hf
  | none =>
    cases hy : tl σ i with
    | none => exact fine_kid hG h hp hf hy
    | some y => exact fine_out hG h hp hf hy

end NonLeader

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## The decision of a leader on its view -/

theorem two_list {α : Type} {L : List α} {a b : α} (hnd : L.Nodup) (h : ∀ z ∈ L, z = a ∨ z = b) (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) : L = [a, b] ∨ L = [b, a] := by
  match L, ha, hb, h, hnd with
  | [], h1, _, _, _ => cases h1
  | [x], h1, h2, _, _ => simp only [List.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hab
  | [x, y], h1, h2, _, _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · exact Or.inl (by rw [h1, h2])
    · exact Or.inr (by rw [h1, h2])
    · exact absurd (h1.trans h2.symm) hab
  | x :: y :: z :: L, _, _, h3, h4 =>
    exfalso
    have a1 := h3 x (by simp); have a2 := h3 y (by simp); have a3 := h3 z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at h4
    obtain ⟨⟨b1, b2, -⟩, ⟨b3, -⟩, -⟩ := h4
    rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases a3 with rfl | rfl <;> simp_all

section Leader
variable {n : ℕ} {G : Geo (Fin n)} {σ : CState (Fin n) 23} {i : Fin n} {m : LMap}

theorem close_root (h : Loc G σ i m) (hp : G.par i = none) {x : Fin n} (hx : G.par x = none) : Close σ i x := by
  by_cases hxi : x = i
  · exact Or.inl hxi
  · exact Or.inr (h.fit.rr i x hp hx (Ne.symm hxi))

/-- All three leaders. -/
theorem roots_of {a b c x : Fin n} (ha : G.par a = none) (hb : G.par b = none) (hc : G.par c = none) (hx : G.par x = none)
    (hab : a ≠ b) (hac : c ≠ a) (hbc : c ≠ b) : x = a ∨ x = b ∨ x = c := by
  by_cases h1 : x = a
  · exact Or.inl h1
  by_cases h2 : x = b
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (third (root3 ha) (root3 hb) (root3 hx) (root3 hc) hab h1 h2 hac hbc))

variable (hG : G.Good (abs G σ))
include hG

/-- The leader `x` coloured `cC,c`: the partner `y` is expanded toward it, and there is a third leader. -/
theorem cc_root {x : Fin n} (hx : G.par x = none) (hc' : hc σ x = .Cc) : ∃ y w, G.par y = none ∧ G.par w = none ∧
    x ≠ y ∧ w ≠ x ∧ w ≠ y ∧ (abs G σ).ptr y = some x ∧ (hc σ y).isLead = true ∧ (hc σ w).isLead = true := by
  obtain ⟨y, hy⟩ := hG.rc x hx hc'
  rcases norm_or hG with hN | ⟨x', q, h1, h2, h3, h4, h5, -, -⟩
  · have := (hN y x hy).1; rw [hx] at this; cases this
  · have hyx : y = x' := by
      by_contra e; rw [h5 y e] at hy; cases hy
    subst hyx
    rw [hy] at h1; cases h1
    obtain ⟨-, w, w1, w2, w3⟩ := third_root hx h2 h4
    refine ⟨y, w, h2, w1, h4, w2, w3, hy, ?_, ?_⟩
    · rcases hG.rk y h2 with h | h
      · exact h
      · exact absurd h (hG.rs y x hy).2
    · rcases hG.rk w w1 with h | h
      · exact h
      · obtain ⟨z, hz⟩ := hG.rc w w1 h
        by_cases hzy : z = y
        · subst hzy; rw [hy] at hz; cases hz; exact absurd rfl w2
        · rw [h5 z hzy] at hz; cases hz

/-- A contracted leader recognizes each other leader. -/
theorem leader_seen (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none) {x : Fin n} (hx : G.par x = none) (hxi : x ≠ i) :
    leader repaired m (hd σ x) = true := by
  have hxb := (close_root h hp hx).ball h
  rcases hG.rk x hx with h1 | h1
  · exact leader_of h hxb h1
  obtain ⟨y, w, hy, hw, hxy, hwx, hwy, hpt, ly, lw⟩ := cc_root hG hx h1
  have hyb := (close_root h hp hy).ball h
  have hwb := (close_root h hp hw).ball h
  have htx : tl σ x = none := by
    cases e : tl σ x with
    | none => rfl
    | some z =>
      obtain ⟨q, rfl⟩ := h.fit.rt x z hx e
      exact absurd h1 (hG.rs x q ((ptr_iff h.fit.snd).2 ⟨hx, e⟩)).2
  have hty := ((ptr_iff h.fit.snd).1 hpt).2
  unfold leader
  rw [h.hueB_ hxb, h.hueB_ hxb, show hc σ x = .Cc from h1]
  rw [ite_eq_left (by simp [repaired]; exact fun e => hxi (h.hd_zero.1 e)), (h.con_ hxb).2 htx, h.con_zero.2 hi]
  have hL := two_list (L := (nb m (hd σ x)).filter (hueB m Hue.isLead)) (a := hd σ y) (b := hd σ w)
    (List.Nodup.filter _ (nb_nodup _)) (fun z hz => by
      rw [List.mem_filter] at hz
      obtain ⟨h2, h3, j, rfl⟩ := h.nb_iff.1 hz.1
      rw [h.hueB_ h3] at hz
      rcases roots_of hx hy hw (lead_root hG hz.2) hxy hwx hwy with rfl | rfl | rfl
      · exact absurd rfl h2.ne
      · exact Or.inl rfl
      · exact Or.inr rfl)
    (List.mem_filter.2 ⟨h.nb_iff.2 ⟨h.fit.rr x y hx hy hxy, hyb, y, rfl⟩, by rw [h.hueB_ hyb]; exact ly⟩)
    (List.mem_filter.2 ⟨h.nb_iff.2 ⟨h.fit.rr x w hx hw hwx.symm, hwb, w, rfl⟩, by rw [h.hueB_ hwb]; exact lw⟩)
    fun e => hwy (h.inj e).symm
  have ht : tgt m (hd σ y) = some (hd σ x) := (h.tgt_ hyb).2 ⟨hty, hxb⟩
  have ha := adjB_iff.2 (h.fit.rr y w hy hw hwy.symm)
  have ha' := adjB_iff.2 (h.fit.rr y w hy hw hwy.symm).symm
  rcases hL with e | e <;> rw [e] <;> simp [ht, ha, ha']

/-- A leader takes itself for one. -/
theorem self_lead (h : Loc G σ i m) (hp : G.par i = none) : leader repaired m 0 = true := by
  have hz : hd σ i = 0 := h.zero
  rcases hG.rk i hp with h1 | h1
  · have := leader_of h (j := i) (by rw [hz]; exact zero_ball) h1
    rwa [hz] at this
  obtain ⟨y, w, hy, hw, hxy, hwx, hwy, hpt, ly, lw⟩ := cc_root hG hp h1
  have hyb := (close_root h hp hy).ball h
  have hwb := (close_root h hp hw).ball h
  have htx : tl σ i = none := by
    cases e : tl σ i with
    | none => rfl
    | some z =>
      obtain ⟨q, rfl⟩ := h.fit.rt i z hp e
      exact absurd h1 (hG.rs i q ((ptr_iff h.fit.snd).2 ⟨hp, e⟩)).2
  have hty := ((ptr_iff h.fit.snd).1 hpt).2
  have hnear : ∀ z ∈ ball, near2 z 0 = true := by decide +kernel
  have hc0 : hueB m (· == .Cc) 0 = true := by
    have := h.hueB_ (j := i) (by rw [hz]; exact zero_ball) (· == .Cc)
    rw [hz] at this; rw [this, show hc σ i = .Cc from h1]; rfl
  have hmem : ∀ x, G.par x = none → x ≠ i → (hc σ x).isLead = true → hd σ x ∈ ball →
      hd σ x ∈ (vis m).filter fun y => y != 0 && hueB m Hue.isLead y && near2 y 0 := by
    intro x _ h2 h3 h4
    rw [List.mem_filter, h.vis_iff, h.hueB_ h4, h3, hnear _ h4]
    exact ⟨⟨h4, x, rfl⟩, by simpa using fun e => h2 (h.hd_zero.1 e)⟩
  have hL := two_list (L := (vis m).filter fun y => y != 0 && hueB m Hue.isLead y && near2 y 0) (a := hd σ y) (b := hd σ w)
    (List.Nodup.filter _ vis_nodup) (fun z hz => by
      rw [List.mem_filter, h.vis_iff, Bool.and_eq_true, Bool.and_eq_true] at hz
      obtain ⟨⟨h3, j, rfl⟩, ⟨h2, h4⟩, -⟩ := hz
      rw [h.hueB_ h3] at h4
      rcases roots_of hp hy hw (lead_root hG h4) hxy hwx hwy with rfl | rfl | rfl
      · simp [show hd σ j = 0 from h.zero] at h2
      · exact Or.inl rfl
      · exact Or.inr rfl)
    (hmem y hy hxy.symm ly hyb) (hmem w hw hwx lw hwb) fun e => hwy (h.inj e).symm
  have ht : tgt m (hd σ y) = some 0 := (h.tgt_ hyb).2 ⟨hty.trans (congrArg some hz), zero_ball⟩
  unfold leader
  rw [hc0, ite_eq_right (by simp), h.con_zero.2 htx]
  rcases hL with e | e <;> rw [e] <;> simp [ht]

/-- A node other than its own that a contracted leader takes for a leader without right needs an expanded leader. -/
theorem no_false (h : Loc G σ i m) (hq : (∀ x, (abs G σ).ptr x = none) ∨ G.tri = false) {z : Node} (hz : z ≠ 0)
    (hl : leader repaired m z = true) : ∃ x, hd σ x = z ∧ G.par x = none := by
  obtain ⟨j, h1, h2 | ⟨-, -, -, -, a, b, h3, h4, h5, h6, h7, h8⟩⟩ := leader_inv h hG hz hl
  · exact ⟨j, h1, h2⟩
  · exfalso
    rcases hq with hq | hq
    · have key : ∀ a, G.par a = none → tl σ a ≠ some z := fun a ha e => by
        have := (ptr_iff (q := j) h.fit.snd).2 ⟨ha, e.trans (congrArg some h1.symm)⟩
        rw [hq] at this; cases this
      exact h8.elim (key a h3) (key b h4)
    · have : a ≠ b := by rintro rfl; exact h7.ne rfl
      rw [(third_root h3 h4 this).1] at hq; cases hq

/-- What is taken for a child of the leader `x` is one. -/
theorem lkids_sound (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none) {x : Fin n} (hx : G.par x = none) {z : Node}
    (hz : z ∈ lkids repaired m (hd σ x)) : ∃ q, hd σ q = z ∧ G.par q = some x ∧ tl σ q = none ∧ hd σ q ∈ ball := by
  have hsee : ∀ y, G.par y = none → leader repaired m (hd σ y) = true := fun y hy => by
    by_cases e : y = i
    · rw [e, show hd σ i = 0 from h.zero]; exact self_lead hG h hp
    · exact leader_seen hG h hp hi hy e
  simp only [lkids, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hz
  obtain ⟨h5, h6, q, rfl⟩ := h.nb_iff.1 h1
  rw [h.con_ h6] at h2
  refine ⟨q, rfl, ?_, h2, h6⟩
  cases hq : G.par q with
  | none => rw [hsee q hq] at h3; cases h3
  | some f =>
    cases hf : G.par f with
    | some g => rw [show tl σ q = _ from h.fit.pf q f g hq hf] at h2; cases h2
    | none =>
      have h7 := h.fit.af q f hq
      rw [lf_sound h hq hf (List.mem_filter.2 ⟨h.nb_iff.2 ⟨h7, (close_root h hp hf).ball h, f, rfl⟩, hsee f hf⟩) hx h4]

/-- Without expanded leaders, all contracted children are found. -/
theorem lkids_complete (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none)
    (hq : (∀ x, (abs G σ).ptr x = none) ∨ G.tri = false) {x q : Fin n} (hx : G.par x = none) (hqx : G.par q = some x)
    (ht : tl σ q = none) : hd σ q ∈ lkids repaired m (hd σ x) := by
  have hq0 : ∀ y, G.par y = some x → hd σ y ≠ 0 := fun y hy e => by rw [h.hd_zero.1 e, hp] at hy; cases hy
  have h1 := h.fit.af q x hqx
  have hqb : hd σ q ∈ ball := (close_root h hp hx).ball' h h1.symm
  have hxb := (close_root h hp hx).ball h
  have hsee : leader repaired m (hd σ x) = true := by
    by_cases e : x = i
    · rw [e, show hd σ i = 0 from h.zero]; exact self_lead hG h hp
    · exact leader_seen hG h hp hi hx e
  simp only [lkids, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  refine ⟨h.nb_iff.2 ⟨h1.symm, hqb, q, rfl⟩, ⟨(h.con_ hqb).2 ht, ?_⟩, ?_⟩
  · by_contra e
    rw [Bool.not_eq_false] at e
    obtain ⟨j, h2, h3⟩ := no_false hG h hq (hq0 q hqx) e
    rw [h.inj h2, hqx] at h3; cases h3
  · refine lf_true h hqx hx (List.mem_filter.2 ⟨h.nb_iff.2 ⟨h1, hxb, x, rfl⟩, hsee⟩) fun y hy => ?_
    by_cases hy0 : y = 0
    · exact ⟨i, by rw [hy0]; exact h.zero, hp⟩
    · exact no_false hG h hq hy0 (List.mem_filter.1 hy).2

/-- A leader whose neighbourhood is at rest is idle. -/
theorem idle_of (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none) (hP : ∀ x, (abs G σ).ptr x = none)
    (hO : ∀ v, (abs G σ).out v = false) {x : Fin n} (hx : G.par x = none)
    (hk : ∀ q, G.par q = some x → (hc σ q).isEnd = true) : idle repaired m (hd σ x) = true := by
  have hxb := (close_root h hp hx).ball h
  unfold idle
  rw [Bool.and_eq_true, Bool.and_eq_true, h.con_ hxb, List.all_eq_true, List.all_eq_true]
  refine ⟨⟨root_tail h.fit hx (hP x), fun z hz => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨h1, h2, j, rfl⟩ := h.nb_iff.1 hz
    rw [bne_iff_ne, ne_eq, h.tgt_ h2]
    rintro ⟨h3, -⟩
    cases hj : G.par j with
    | none => have := (ptr_iff h.fit.snd).2 ⟨hj, h3⟩; rw [hP] at this; cases this
    | some f =>
      cases hf : G.par f with
      | none => rw [show tl σ j = none from kid_tail hj hf (hO j)] at h3; cases h3
      | some g =>
        have := (h.fit.pf j f g hj hf).symm.trans h3
        rw [h.inj (Option.some.inj this), hx] at hf; cases hf
  · obtain ⟨q, rfl, h1, -, h2⟩ := lkids_sound hG h hp hi hx hz
    rw [h.hueB_ h2]; exact hk q h1

theorem open2_of (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none) {x : Fin n} (hx : G.par x = none)
    (hC : G.ClearAt (abs G σ) x) : open2 repaired m (hd σ x) = [] := by
  have hxb := (close_root h hp hx).ball h
  unfold open2
  rw [List.filter_eq_nil_iff]
  intro z hz
  obtain ⟨q, rfl, h1, -, h2⟩ := lkids_sound hG h hp hi hx hz
  obtain ⟨h3, h4⟩ := hC q h1
  rw [h.icAt_ hxb, h.icAt_ h2, h.hueB_ hxb, h.hueB_ h2, show opp (hc σ x).ic (hc σ q).ic = false from h3]
  simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, not_and]
  intro h5; rw [show hc σ q = .En from h4 h5]; simp [Hue.isEndV]

omit hG in
/-- What an idle leader shows. -/
theorem idle_get (h : Loc G σ i m) (hp : G.par i = none) {x : Fin n} (hx : G.par x = none)
    (hI : idle repaired m (hd σ x) = true) : tl σ x = none ∧ (∀ j, lattice.Adj (hd σ x) (hd σ j) → tl σ j ≠ some (hd σ x)) ∧
      ∀ q, hd σ q ∈ lkids repaired m (hd σ x) → (hc σ q).isEnd = true := by
  have hcl := close_root h hp hx
  have hxb := hcl.ball h
  unfold idle at hI
  rw [Bool.and_eq_true, Bool.and_eq_true, h.con_ hxb, List.all_eq_true, List.all_eq_true] at hI
  obtain ⟨⟨h1, h2⟩, h3⟩ := hI
  refine ⟨h1, fun j hj e => ?_, fun q hq => ?_⟩
  · have hjb := hcl.ball' h hj
    have := h2 _ (h.nb_iff.2 ⟨hj, hjb, j, rfl⟩)
    rw [bne_iff_ne, ne_eq, h.tgt_ hjb] at this
    exact this ⟨e, hxb⟩
  · have hqb : hd σ q ∈ ball := (h.nb_iff.1 (List.mem_filter.1 hq).1).2.1
    have := h3 _ hq
    rwa [h.hueB_ hqb] at this

omit hG in
theorem open2_get (h : Loc G σ i m) (hp : G.par i = none) {x : Fin n} (hx : G.par x = none)
    (hO : open2 repaired m (hd σ x) = []) {q : Fin n} (hq : hd σ q ∈ lkids repaired m (hd σ x)) (he : (hc σ q).isEnd = true) :
    opp (hc σ x).ic (hc σ q).ic = false ∧ (hc σ x = .ln → hc σ q = .En) := by
  have hxb := (close_root h hp hx).ball h
  have hqb : hd σ q ∈ ball := (h.nb_iff.1 (List.mem_filter.1 hq).1).2.1
  unfold open2 at hO
  have := List.filter_eq_nil_iff.1 hO _ hq
  rw [h.icAt_ hxb, h.icAt_ hqb, h.hueB_ hxb, h.hueB_ hqb, Bool.or_eq_true, not_or, Bool.not_eq_true] at this
  refine ⟨this.1, fun e => ?_⟩
  have h2 := this.2
  rw [e] at h2
  cases hq' : hc σ q <;> rw [hq'] at he h2 <;> first | rfl | exact absurd rfl h2 | cases he

/-- An expanded leader. -/
theorem fine_root_exp (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i ≠ none) : Fine G σ i (rule repaired m) := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨q, rfl⟩ := h.fit.rt i y hp hy
  have hpt := (ptr_iff h.fit.snd).2 ⟨hp, hy⟩
  have hqb := h.near (h.fit.snd.adj i _ hy)
  have hle := (hG.rs i q hpt).1
  have hcon : con m 0 = false := by
    cases e : con m 0 with
    | false => rfl
    | true => exact absurd (h.con_zero.1 e) hi
  rw [rule_root hG h hp (fun e => by rw [show (hc σ i).isLe = false from hle] at e; cases e),
    other_ld hG h (self_lead hG h hp) hle]
  have hself : (m 0).bind LCell.ext = some (some (hd σ q)) := by rw [h.self]; simp [cellL, hy, hqb]
  have : ld repaired m (hc σ i) = match rootH repaired (hc σ i) (hc σ q) with
      | some (h, back) => ⟨some h, if back then .back else .stay, false⟩ | none => nop := by
    unfold ld
    rw [ite_eq_right (by unfold idle; rw [hcon]; simp), hself]
    simp only [h.hue_ hqb, Option.bind_some]
    cases rootH repaired (hc σ i) (hc σ q) <;> rfl
  rw [this]
  have hM : ∀ {P : Prop}, (∀ x, rootH repaired (hc σ i) (hc σ q) = some x → P) → G.Must (abs G σ) i → P := by
    intro P hP hM
    cases hM with
    | node a h' => obtain ⟨f, hf⟩ := dec_par h'; rw [hp] at hf; cases hf
    | root q' x _ h1 h2 => rw [hpt] at h1; cases h1; exact hP x h2
    | back h1 => rw [out_root hG hp] at h1; cases h1
    | up b h1 => rw [h1] at hle; cases hle
    | ans x a _ h1 =>
      rcases hG.rp x i h1 with ⟨h2, -⟩ | ⟨-, -, h2, -⟩
      · rw [hp] at h2; cases h2
      · rw [hpt] at h2; cases h2
    | work hR => rw [hR.ptr] at hpt; cases hpt
    | reopen hR => rw [hR.ptr] at hpt; cases hpt
    | pair hR => rw [hR.ptr] at hpt; cases hpt
  cases hr : rootH repaired (hc σ i) (hc σ q) with
  | none => exact Fine.nop' fun h' => hM (P := False) (fun x e => by rw [hr] at e; cases e) h'
  | some x =>
    obtain ⟨a, b⟩ := x
    have ho : G.Ok (abs G σ) i ⟨some a, if b then .back else .stay⟩ := .root q a b hp hpt hr
    exact ⟨_, .ok ho, by cases b <;> rfl, fun _ e => absurd hp e, fun _ => ho⟩

end Leader

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## A contracted leader -/

theorem ord_end : ∀ {h : Hue}, h.isOrd = true → h.isEnd = false := by
  intro h e; cases h <;> first | rfl | simp [Hue.isOrd] at e

section Contracted
variable {n : ℕ} {G : Geo (Fin n)} {σ : CState (Fin n) 23} {i : Fin n} {m : LMap}

/-- The other leaders in the view. -/
abbrev Lo (m : LMap) : List Node := (others m).filter (leader repaired m)

theorem Lo_nodup : (Lo m).Nodup := List.Nodup.filter _ (List.Nodup.filter _ vis_nodup)

/-- A decision of the leaders. -/
theorem final_no_must {j : Fin n} {t : Hue} (hG : G.Good (abs G σ)) (hF : G.Final (abs G σ) t) : ¬ G.Must (abs G σ) j := by
  intro hM
  cases hM with
  | node a h => exact final_no_ok hG hF (.node a h)
  | root q x hr hp h => rw [hF.ptr] at hp; cases hp
  | back h => rw [hF.quiet.out] at h; cases h
  | up b h hr => have := hF.quiet.le j hr; rw [h] at this; cases this
  | ans x a hr hp => rw [hF.ptr] at hp; cases hp
  | work hR hr q hq hc =>
    have := hF.quiet.fin q j hq
    rw [ord_end hc] at this; cases this
  | reopen hR hr hq hc => exact hc (hF.clear j hr)
  | pair hR hQ hC hr a b hra hau hc hca hth =>
    exact final_no_ok hG hF (.pair a b hr hra hau hR.ptr hQ hC hc hca hth)

variable (hG : G.Good (abs G σ))
include hG

/-- With one leader no other one is seen. -/
theorem Lo_one (h : Loc G σ i m) (hp : G.par i = none) (ht : G.tri = false) : Lo m = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro z hz
  rw [List.mem_filter, h.oth_iff] at hz
  obtain ⟨⟨-, j, h1, rfl⟩, h2⟩ := hz
  obtain ⟨x, h3, h4⟩ := no_false hG h (Or.inr ht) (fun e => h1 (h.hd_zero.1 e)) h2
  rw [h.inj h3] at h4
  have := (third_root h4 hp h1).1
  rw [ht] at this; cases this

/-- Each other leader is seen. -/
theorem Lo_mem (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none) {x : Fin n} (hx : G.par x = none) (hxi : x ≠ i) :
    hd σ x ∈ Lo m :=
  List.mem_filter.2 ⟨h.oth_iff.2 ⟨(close_root h hp hx).ball h, x, hxi, rfl⟩, leader_seen hG h hp hi hx hxi⟩

/-- Three leaders, none expanded: exactly the two others are seen. -/
theorem Lo_two (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none) (hP : ∀ x, (abs G σ).ptr x = none) {x y : Fin n}
    (hx : G.par x = none) (hy : G.par y = none) (hxi : x ≠ i) (hyi : y ≠ i) (hxy : x ≠ y) :
    Lo m = [hd σ x, hd σ y] ∨ Lo m = [hd σ y, hd σ x] := by
  refine two_list Lo_nodup (fun z hz => ?_) (Lo_mem hG h hp hi hx hxi) (Lo_mem hG h hp hi hy hyi) fun e => hxy (h.inj e)
  rw [List.mem_filter, h.oth_iff] at hz
  obtain ⟨⟨-, j, h1, rfl⟩, h2⟩ := hz
  obtain ⟨w, h3, h4⟩ := no_false hG h (Or.inl hP) (fun e => h1 (h.hd_zero.1 e)) h2
  rw [h.inj h3] at h4
  rcases roots_of hx hy hp h4 hxy hxi.symm hyi.symm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl h1

omit hG in
theorem other_roots (hp : G.par i = none) (ht : G.tri = true) :
    ∃ x y, G.par x = none ∧ G.par y = none ∧ x ≠ i ∧ y ≠ i ∧ x ≠ y := by
  obtain ⟨-, c1, c2, c3⟩ := G.cyc ht
  have r0 := (G.roots G.top).2 (Or.inl rfl)
  have r1 := (G.roots (G.nx G.top)).2 (Or.inr ⟨ht, Or.inl rfl⟩)
  obtain ⟨a, h1, h2⟩ : ∃ a, G.par a = none ∧ a ≠ i := by
    by_cases e : G.top = i
    · exact ⟨_, r1, fun e' => c1 (e'.trans e.symm)⟩
    · exact ⟨_, r0, e⟩
  obtain ⟨-, c, h3, h4, h5⟩ := third_root h1 hp h2
  exact ⟨a, c, h1, h3, h2, h5, h4.symm⟩

/-- A leader coloured `cl,e`. -/
theorem fine_root_le (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none) {b : Bool} (hb : hc σ i = .le b) :
    Fine G σ i (rule repaired m) := by
  have hM : (∀ x, (abs G σ).ptr x = none) ∨ ¬ G.Must (abs G σ) i := by
    by_cases hP : ∀ x, (abs G σ).ptr x = none
    · exact Or.inl hP
    · right
      intro hM
      cases hM with
      | node a h' => obtain ⟨f, hf⟩ := dec_par h'; rw [hp] at hf; cases hf
      | root q x hr hp' h' => exact absurd (((ptr_iff h.fit.snd).1 hp').2.symm.trans hi) (by simp)
      | back h' => rw [out_root hG hp] at h'; cases h'
      | up b _ _ h' => exact hP h'
      | ans x a hr hp' h' =>
        rw [show (abs G σ).col i = .le b from hb] at h'; unfold ansH at h'; split at h' <;> simp_all
      | work hR => exact hP hR.ptr
      | reopen hR => exact hP hR.ptr
      | pair hR => exact hP hR.ptr
  have hlen : (Lo m).length ≠ 1 := by
    cases ht : G.tri with
    | false => rw [Lo_one hG h hp ht]; simp
    | true =>
      obtain ⟨x, y, hx, hy, hxi, hyi, hxy⟩ := other_roots hp ht
      intro hl
      obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 hl
      have h1 := Lo_mem hG h hp hi hx hxi; have h2 := Lo_mem hG h hp hi hy hyi
      rw [hz, List.mem_singleton] at h1 h2
      exact hxy (h.inj (h1.trans h2.symm))
  rw [rule_root hG h hp fun _ _ => hlen]
  have : main.other repaired m (hc σ i) (Lo m) ((others m).filter (con m)) =
      if (Lo m).length = 2 ∨ (Lo m = [] ∧ (others m).filter (con m) = []) then take (.l b) else nop := by
    rw [hb]; rfl
  rw [this]
  have hup : G.Ok (abs G σ) i ⟨some (.l b), .stay⟩ := .up b hb hp
  split
  · exact ⟨_, .ok hup, rfl, fun e => (by cases e), fun _ => hup⟩
  · next hn =>
    refine Fine.nop' fun hM' => hn ?_
    have hP := hM.resolve_right fun e => e hM'
    cases ht : G.tri with
    | true =>
      obtain ⟨x, y, hx, hy, hxi, hyi, hxy⟩ := other_roots hp ht
      rcases Lo_two hG h hp hi hP hx hy hxi hyi hxy with e | e <;> rw [e] <;> exact Or.inl rfl
    | false =>
      refine Or.inr ⟨Lo_one hG h hp ht, ?_⟩
      rw [List.eq_nil_iff_forall_not_mem]
      intro z hz
      rw [List.mem_filter, h.oth_iff] at hz
      obtain ⟨⟨hzb, j, h1, rfl⟩, h2⟩ := hz
      rw [h.con_ hzb] at h2
      have only : ∀ x, G.par x = none → x = i := fun x hx => by
        by_contra e
        have := (third_root hx hp e).1
        rw [ht] at this; cases this
      cases hj : G.par j with
      | none => exact h1 (only j hj)
      | some f =>
        cases hf : G.par f with
        | some g => rw [show tl σ j = _ from h.fit.pf j f g hj hf] at h2; cases h2
        | none =>
          obtain ⟨x, h3, -, h4⟩ := h.fit.nle j f hj hf h2
          rw [only x h3, show hueOf (σ.colour i) = _ from hb] at h4; cases h4

omit hG in
/-- The last lines of the rule for a leader that no longer waits to start. -/
theorem ld_eq (h : Loc G σ i m) (hi : tl σ i = none) (c : Hue) :
    ld repaired m c = if idle repaired m 0 = true then
      match open2 repaired m 0 with
      | q :: _ => ⟨if c.ic = none then none else some .lC, .go q, false⟩
      | [] => match Lo m with
        | [] => match c with | .l b => take (.T b) | .ln => take .Tn | _ => nop
        | [a, b] =>
          if (hueB m Hue.isLe a = true ∨ hueB m Hue.isLe b = true) ∨
              ¬ (idle repaired m a = true ∧ idle repaired m b = true ∧ open2 repaired m a = [] ∧ open2 repaired m b = []) then nop
          else if hue m a = some .ln then three m c b a else three m c a b
        | _ => nop
    else match (nb m 0).find? fun x => leader repaired m x && tgt m x == some 0 with
    | some x =>
      match hue m x, c with
      | some .lC, .l _ => take .Cc
      | some .ln, .Cc => take .ln
      | _, _ => nop
    | none => match (lkids repaired m 0).find? (hueB m Hue.isOrd), c with
      | some q, .ln => ⟨none, .go q, false⟩
      | some q, .l b => ⟨some (if same (some b) (icAt m q) then .lp b else .lC), .go q, false⟩
      | _, _ => nop := by
  have hself : (m 0).bind LCell.ext = none := by rw [h.self]; simp [cellL, show (σ.shape i).tail = none from hi]
  unfold ld
  rw [hself]
  simp only [repaired, true_and]
  rfl

end Contracted

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-- Lines 10-15 of Algorithm 5 as a function of colours; `w` is the free choice of the target. -/
def thr (c ca cb : Hue) (a w : Node) : LAct :=
  if ca = c ∧ cb = c then (match c with | .l x => take (.T x) | .ln => take .Tn | _ => nop)
  else match c.ic with
    | none => nop
    | some x =>
      if cb = .ln ∧ (ca = .ln ∨ ca.ic = some x) then take (.T x)
      else if opp c.ic ca.ic ∧ cb = .ln then ⟨some .lC, .go a, false⟩
      else if opp c.ic ca.ic ∧ ca.ic = cb.ic then ⟨some .lC, .go w, false⟩
      else nop

section Table
variable (b : Bool) (a w : Node)
theorem thr1 : thr .ln .ln .ln a w = take .Tn := rfl
theorem thr2 : thr .ln (.l b) .ln a w = nop := by cases b <;> rfl
theorem thr3 (b' : Bool) : thr .ln (.l b) (.l b') a w = nop := by cases b <;> cases b' <;> rfl
theorem thr4 : thr (.l b) .ln .ln a w = take (.T b) := by cases b <;> rfl
theorem thr5 : thr (.l b) (.l b) .ln a w = take (.T b) := by cases b <;> rfl
theorem thr6 : thr (.l b) (.l !b) .ln a w = ⟨some .lC, .go a, false⟩ := by cases b <;> rfl
theorem thr7 : thr (.l b) (.l b) (.l b) a w = take (.T b) := by cases b <;> rfl
theorem thr8 : thr (.l b) (.l b) (.l !b) a w = nop := by cases b <;> rfl
theorem thr9 : thr (.l b) (.l !b) (.l b) a w = nop := by cases b <;> rfl
theorem thr10 : thr (.l b) (.l !b) (.l !b) a w = ⟨some .lC, .go w, false⟩ := by cases b <;> rfl
end Table

section Calm
variable {n : ℕ} {G : Geo (Fin n)} {σ : CState (Fin n) 23} {i : Fin n} {m : LMap}

/-- What P1 asks of a leader: also the verdict, when the leaders can decide. -/
def Out (G : Geo (Fin n)) (σ : CState (Fin n) 23) (i : Fin n) (a : LAct) : Prop :=
  Fine G σ i a ∧ ∀ t, G.Final (abs G σ) t → ((∃ b, hc σ i = .l b) ∨ t = .Tn) → a = take t

/-- All is quiet, and no leader can operate with an ended child. -/
structure Calm (G : Geo (Fin n)) (σ : CState (Fin n) 23) : Prop where
  rest : G.Rest (abs G σ)
  quiet : G.Quiet (abs G σ)
  clear : G.Clear (abs G σ)

theorem Calm.of_final {t : Hue} (h : G.Final (abs G σ) t) : Calm G σ :=
  ⟨⟨h.ptr, h.quiet.le, h.quiet.out⟩, h.quiet, h.clear⟩

variable (hG : G.Good (abs G σ))
include hG

/-- Colours of the leaders in a calm configuration. -/
theorem Calm.col (hS : Calm G σ) {x : Fin n} (hx : G.par x = none) : hc σ x = .ln ∨ ∃ b, hc σ x = .l b :=
  lead_col hG hS.rest x hx

omit hG in
/-- In a calm configuration a leader must act only toward a leader. -/
theorem Calm.must (hS : Calm G σ) (hp : G.par i = none) (hM : G.Must (abs G σ) i) :
    ∃ a b, G.par a = none ∧ a ≠ i ∧ hc σ i = .l b ∧ hc σ a = .l (!b) ∧
      ∀ y, G.par y = none → y ≠ i → y ≠ a → hc σ y = .ln ∨ hc σ y = .l (!b) := by
  cases hM with
  | node a h => obtain ⟨f, hf⟩ := dec_par h; rw [hp] at hf; cases hf
  | root q x hr hp h => rw [hS.rest.ptr] at hp; cases hp
  | back h => rw [hS.rest.out] at h; cases h
  | up b h hr => have := hS.rest.le i hr; rw [h] at this; cases this
  | ans x a hr hp => rw [hS.rest.ptr] at hp; cases hp
  | work hR hr q hq hc =>
    have := hS.quiet.fin q i hq
    rw [ord_end hc] at this; cases this
  | reopen hR hr hq hc => exact absurd (hS.clear i hr) hc
  | pair hR hQ hC hr a b hra hau hc hca hth => exact ⟨a, b, hra, hau, hc, hca, hth⟩

theorem out_fin {t : Hue} (hp : G.par i = none) (hF : G.Final (abs G σ) t) : Out G σ i (take t) :=
  ⟨⟨⟨some t, .stay⟩, .fin t hp hF, rfl, fun e => (by cases e), fun hM => absurd hM (final_no_must hG hF)⟩,
    fun t' h' _ => by rw [final_unique hF h']⟩

theorem out_pair (hS : Calm G σ) (hp : G.par i = none) {a : Fin n} {b : Bool} (ha : G.par a = none) (hai : a ≠ i)
    (h1 : hc σ i = .l b) (h2 : hc σ a = .l (!b))
    (h3 : ∀ y, G.par y = none → y ≠ i → y ≠ a → hc σ y = .ln ∨ hc σ y = .l (!b)) :
    Out G σ i ⟨some .lC, .go (hd σ a), false⟩ := by
  have ho : G.Ok (abs G σ) i ⟨some .lC, .go a⟩ := .pair a b hp ha hai hS.rest.ptr hS.quiet hS.clear h1 h2 h3
  exact ⟨⟨_, .ok ho, rfl, fun _ e => absurd hp e, fun _ => ho⟩, fun t hF _ => absurd ho (final_no_ok hG hF)⟩

/-- The three leaders in a calm configuration. -/
theorem out_three (h : Loc G σ i m) (hS : Calm G σ) (hp : G.par i = none) {x y : Fin n} (hx : G.par x = none)
    (hy : G.par y = none) (hxi : x ≠ i) (hyi : y ≠ i) (hxy : x ≠ y) :
    Out G σ i (if hue m (hd σ x) = some .ln then three m (hc σ i) (hd σ y) (hd σ x) else three m (hc σ i) (hd σ x) (hd σ y)) := by
  have hxb := (close_root h hp hx).ball h
  have hyb := (close_root h hp hy).ball h
  have all : ∀ z, G.par z = none → z = i ∨ z = x ∨ z = y := fun z hz => by
    rcases roots_of hx hy hp hz hxy hxi.symm hyi.symm with e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
    · exact Or.inl e
  have fT : ∀ b, hc σ i = .l b → (hc σ x = .l b ∨ hc σ x = .ln) → (hc σ y = .l b ∨ hc σ y = .ln) → G.Final (abs G σ) (.T b) :=
    fun b h1 h2 h3 => ⟨hS.quiet, hS.clear, hS.rest.ptr, Or.inl ⟨b, rfl, ⟨i, hp, h1⟩, fun z hz => by
      rcases all z hz with rfl | rfl | rfl
      · exact Or.inl h1
      · exact h2
      · exact h3⟩⟩
  have fN : hc σ i = .ln → hc σ x = .ln → hc σ y = .ln → G.Final (abs G σ) .Tn := fun h1 h2 h3 =>
    ⟨hS.quiet, hS.clear, hS.rest.ptr, Or.inr ⟨rfl, fun z hz => by
      rcases all z hz with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3⟩⟩
  have pX : ∀ b, hc σ i = .l b → hc σ x = .l (!b) → (hc σ y = .ln ∨ hc σ y = .l (!b)) → Out G σ i ⟨some .lC, .go (hd σ x), false⟩ :=
    fun b h1 h2 h3 => out_pair hG hS hp hx hxi h1 h2 fun z hz a1 a2 => by
      rcases all z hz with rfl | rfl | rfl
      · exact absurd rfl a1
      · exact absurd rfl a2
      · exact h3
  have pY : ∀ b, hc σ i = .l b → hc σ y = .l (!b) → (hc σ x = .ln ∨ hc σ x = .l (!b)) → Out G σ i ⟨some .lC, .go (hd σ y), false⟩ :=
    fun b h1 h2 h3 => out_pair hG hS hp hy hyi h1 h2 fun z hz a1 a2 => by
      rcases all z hz with rfl | rfl | rfl
      · exact absurd rfl a1
      · exact h3
      · exact absurd rfl a2
  -- nothing happens when two leaders are against the third one's neighbour, or it has no value
  have nN : hc σ i = .ln → ¬ (hc σ x = .ln ∧ hc σ y = .ln) → Out G σ i nop := by
    intro h1 h2
    refine ⟨Fine.nop' fun hM => ?_, fun t hF hor => ?_⟩
    · obtain ⟨a, b, -, -, h3, -⟩ := hS.must hp hM
      rw [h1] at h3; cases h3
    · rcases hor with ⟨b, h3⟩ | rfl
      · rw [h1] at h3; cases h3
      · rcases hF.dec with ⟨b, h3, -⟩ | ⟨-, h3⟩
        · cases h3
        · exact absurd ⟨h3 x hx, h3 y hy⟩ h2
  have nB : ∀ b, hc σ i = .l b → (hc σ x = .l b ∧ hc σ y = .l (!b) ∨ hc σ x = .l (!b) ∧ hc σ y = .l b) → Out G σ i nop := by
    intro b h1 h2
    have hbb : ∀ {P : Prop}, Hue.l b = Hue.l (!b) → P := fun e => by cases b <;> cases e
    refine ⟨Fine.nop' fun hM => ?_, fun t hF _ => ?_⟩
    · obtain ⟨a, b', ha, hai, h3, h4, h5⟩ := hS.must hp hM
      rw [h1] at h3
      obtain rfl : b = b' := by injection h3
      rcases all a ha with e | e | e
      · exact hai e
      · subst e
        have := h5 y hy hyi hxy.symm
        rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hbb (e1.symm.trans h4)
        · rcases this with e3 | e3
          · rw [e2] at e3; cases e3
          · exact hbb (e2.symm.trans e3)
      · subst e
        have := h5 x hx hxi hxy
        rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rcases this with e3 | e3
          · rw [e1] at e3; cases e3
          · exact hbb (e1.symm.trans e3)
        · exact hbb (e2.symm.trans h4)
    · exfalso
      have key : ∀ b', (hc σ x = .l b' ∨ hc σ x = .ln) → (hc σ y = .l b' ∨ hc σ y = .ln) → False := by
        intro b' a1 a2
        rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at a1 <;> rw [e2] at a2 <;> cases b <;> cases b' <;> simp at a1 a2
      rcases hF.dec with ⟨b', -, -, h3⟩ | ⟨-, h3⟩
      · exact key b' (h3 x hx) (h3 y hy)
      · have := h3 i hp; rw [show (abs G σ).col i = _ from h1] at this; cases this
  have h3 : ∀ a b, hd σ a ∈ ball → hd σ b ∈ ball → three m (hc σ i) (hd σ a) (hd σ b) =
      thr (hc σ i) (hc σ a) (hc σ b) (hd σ a) (if dirTo 0 (hd σ b) - dirTo 0 (hd σ a) = 1 then hd σ a else hd σ b) := by
    intro a b ha hb
    unfold three thr
    simp only [h.hue_ ha, h.hue_ hb, h.icAt_ ha, h.icAt_ hb, Option.some.injEq]
    generalize hc σ i = c
    cases c <;> rfl
  rw [h3 y x hyb hxb, h3 x y hxb hyb, h.hue_ hxb]
  have lt : ∀ {b b' : Bool}, ¬ b' = b → b' = !b := fun {b b'} e => by cases b <;> cases b' <;> simp_all
  rcases hS.col hG hp with ci | ⟨b, ci⟩ <;> rcases hS.col hG hx with cx | ⟨bx, cx⟩ <;> rcases hS.col hG hy with cy | ⟨by', cy⟩ <;>
    rw [ci, cx, cy]
  · rw [ite_eq_left rfl, thr1]; exact out_fin hG hp (fN ci cx cy)
  · rw [ite_eq_left rfl, thr2]; exact nN ci (by rw [cy]; simp)
  · rw [ite_eq_right (by simp), thr2]; exact nN ci (by rw [cx]; simp)
  · rw [ite_eq_right (by simp), thr3]; exact nN ci (by rw [cy]; simp)
  · rw [ite_eq_left rfl, thr4]; exact out_fin hG hp (fT b ci (Or.inr cx) (Or.inr cy))
  · rw [ite_eq_left rfl]
    by_cases e : by' = b
    · subst e; rw [thr5]; exact out_fin hG hp (fT _ ci (Or.inr cx) (Or.inl cy))
    · obtain rfl := lt e
      rw [thr6]; exact pY b ci cy (Or.inl cx)
  · rw [ite_eq_right (by simp)]
    by_cases e : bx = b
    · subst e; rw [thr5]; exact out_fin hG hp (fT _ ci (Or.inl cx) (Or.inr cy))
    · obtain rfl := lt e
      rw [thr6]; exact pX b ci cx (Or.inl cy)
  · rw [ite_eq_right (by simp)]
    by_cases e : bx = b
    · subst e
      by_cases e1 : by' = bx
      · subst e1; rw [thr7]; exact out_fin hG hp (fT _ ci (Or.inl cx) (Or.inl cy))
      · obtain rfl := lt e1
        rw [thr8]; exact nB bx ci (Or.inl ⟨cx, cy⟩)
    · obtain rfl := lt e
      by_cases e1 : by' = b
      · subst e1; rw [thr9]; exact nB _ ci (Or.inr ⟨cx, cy⟩)
      · obtain rfl := lt e1
        rw [thr10]
        split
        · exact pX b ci cx (Or.inr cy)
        · exact pY b ci cy (Or.inr cx)

end Calm

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

theorem tail_adj {n : ℕ} {σ : CState (Fin n) 23} (hs : Sound σ) {j : Fin n} {y : Node} (h : (σ.shape j).tail = some y) :
    lattice.Adj (hd σ j) y := hs.adj j y h

section Whole
variable {n : ℕ} {G : Geo (Fin n)} {σ : CState (Fin n) 23} {i : Fin n} {m : LMap}

/-- An ended child with which a contracted leader can operate. -/
theorem reopen_col : ∀ {c q : Hue}, q.isEnd = true → (c.isLead = true ∨ c = .Cc) → c ≠ .lC → (∀ b, c ≠ .lp b) → c.isLe = false →
    (opp c.ic q.ic = true ∨ (c = .ln ∧ q.isEndV = true)) →
    ∃ b', q = .E b' ∧ reopenH c b' = some (if c.ic = none then none else some .lC) := by
  intro c q h1 h2 h3 h4 h5 h6
  cases q <;> try cases h1
  · rename_i b'
    refine ⟨b', rfl, ?_⟩
    cases c <;> first | rfl | (exfalso; simp [Hue.isLead, Hue.isLe, opp, Hue.ic] at h2 h5 h6 h4; done) | exact absurd rfl h3 | skip
    rename_i b
    rcases h6 with h6 | ⟨h6, -⟩
    · cases b <;> cases b' <;> first | rfl | exact absurd h6 (by simp [opp, Hue.ic])
    · cases h6
  · exfalso
    rcases h6 with h6 | ⟨-, h6⟩
    · cases c <;> simp [opp, Hue.ic] at h6
    · cases h6

variable (hG : G.Good (abs G σ))
include hG

/-- With a quiet neighbourhood of all leaders the configuration is calm. -/
theorem calm_of (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none)
    (hle : ∀ x, G.par x = none → (hc σ x).isLe = false)
    (hI : ∀ x, G.par x = none → idle repaired m (hd σ x) = true ∧ open2 repaired m (hd σ x) = []) : Calm G σ := by
  have hP : ∀ x, (abs G σ).ptr x = none := by
    intro x
    cases e : (abs G σ).ptr x with
    | none => rfl
    | some q =>
      obtain ⟨h1, h2⟩ := (ptr_iff h.fit.snd).1 e
      have := (idle_get h hp h1 (hI x h1).1).1
      rw [show tl σ x = _ from h2] at this; cases this
  have hO : ∀ v, (abs G σ).out v = false := by
    intro v
    cases e : (abs G σ).out v with
    | false => rfl
    | true =>
      obtain ⟨⟨f, h1, h2⟩, h3⟩ := out_iff.1 e
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h3
      obtain ⟨x, h4, rfl⟩ := h.fit.kt v f y h1 h2 hy
      exact absurd hy ((idle_get h hp h4 (hI x h4).1).2.1 v (tail_adj h.fit.snd hy).symm)
  have hkid : ∀ x q, G.par x = none → G.par q = some x → hd σ q ∈ lkids repaired m (hd σ x) := fun x q hx hq =>
    lkids_complete hG h hp hi (Or.inl hP) hx hq (kid_tail hq hx (hO q))
  have hend : ∀ x q, G.par x = none → G.par q = some x → (hc σ q).isEnd = true := fun x q hx hq =>
    (idle_get h hp hx (hI x hx).1).2.2 q (hkid x q hx hq)
  exact ⟨⟨hP, hle, hO⟩, quiet_of hG hle hO hend, fun x hx q hq =>
    open2_get h hp hx (hI x hx).2 (hkid x q hx hq) (hend x q hx hq)⟩

theorem Calm.idle (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none) (hS : Calm G σ) {x : Fin n} (hx : G.par x = none) :
    Qtmc.idle repaired m (hd σ x) = true ∧ open2 repaired m (hd σ x) = [] :=
  ⟨idle_of hG h hp hi hS.rest.ptr hS.rest.out hx fun q hq => hS.quiet.fin q x hq, open2_of hG h hp hi hx (hS.clear x hx)⟩

/-- An idle leader without work among its children must act only in a calm configuration. -/
theorem idle_must (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none) (hle : (hc σ i).isLe = false)
    (h1 : idle repaired m (hd σ i) = true) (h2 : open2 repaired m (hd σ i) = []) (hM : G.Must (abs G σ) i) : Calm G σ := by
  obtain ⟨g1, g2, g3⟩ := idle_get h hp hp h1
  cases hM with
  | node a h' => obtain ⟨f, hf⟩ := dec_par h'; rw [hp] at hf; cases hf
  | root q x hr hp' h' => exact absurd (((ptr_iff h.fit.snd).1 hp').2.symm.trans hi) (by simp)
  | back h' => rw [out_root hG hp] at h'; cases h'
  | up b h' => rw [show (hc σ i).isLe = true from by rw [show hc σ i = _ from h']; rfl] at hle; cases hle
  | ans x a hr hp' h' =>
    have h3 := ((ptr_iff h.fit.snd).1 hp').2
    exact absurd h3 (g2 x (tail_adj h.fit.snd h3).symm)
  | work hR hr q hq hc' =>
    have := g3 q (lkids_complete hG h hp hi (Or.inl hR.ptr) hp hq (kid_tail hq hp (hR.out q)))
    exact absurd ((ord_end hc').symm.trans this) (by simp)
  | reopen hR hr hq hc' =>
    refine absurd (fun q hq' => ?_) hc'
    exact open2_get h hp hp h2 (lkids_complete hG h hp hi (Or.inl hR.ptr) hp hq' (kid_tail hq' hp (hR.out q))) (hq q hq')
  | pair hR hQ hC => exact ⟨hR, hQ, hC⟩

/-- A contracted leader that has left `cl,e`. -/
theorem out_root_con (h : Loc G σ i m) (hp : G.par i = none) (hi : tl σ i = none) (hle : (hc σ i).isLe = false) :
    Out G σ i (rule repaired m) := by
  have hz : hd σ i = 0 := h.zero
  have hib : hd σ i ∈ ball := by rw [hz]; exact zero_ball
  have hpi : (abs G σ).ptr i = none := by
    cases e : (abs G σ).ptr i with
    | none => rfl
    | some q => exact absurd (((ptr_iff h.fit.snd).1 e).2.symm.trans hi) (by simp)
  have hrk := hG.rk i hp
  have hrn := hG.rn i hp hpi
  rw [rule_root hG h hp (fun e => by rw [hle] at e; cases e), other_ld hG h (self_lead hG h hp) hle, ld_eq h hi]
  by_cases hI : idle repaired m 0 = true
  · rw [ite_eq_left hI]
    rw [← hz] at hI ⊢
    obtain ⟨g1, g2, g3⟩ := idle_get h hp hp hI
    have hfree : ∀ x, (abs G σ).ptr x ≠ some i := fun x e => by
      have h3 := ((ptr_iff h.fit.snd).1 e).2
      exact g2 x (tail_adj h.fit.snd h3).symm h3
    cases hO : open2 repaired m (hd σ i) with
    | cons z l =>
      have hz' : z ∈ open2 repaired m (hd σ i) := by rw [hO]; simp
      unfold open2 at hz'
      rw [List.mem_filter] at hz'
      obtain ⟨q, rfl, h1, h2, h3⟩ := lkids_sound hG h hp hi hp hz'.1
      have h4 := hz'.2
      rw [h.icAt_ hib, h.icAt_ h3, h.hueB_ hib, h.hueB_ h3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
      obtain ⟨b', h5, h6⟩ := reopen_col (g3 q hz'.1) hrk hrn.1 hrn.2 hle h4
      have ho : G.Ok (abs G σ) i ⟨if (hc σ i).ic = none then none else some .lC, .go q⟩ :=
        .reopen q b' _ hp hpi hfree h1 (by
          cases e : (abs G σ).out q with
          | false => rfl
          | true => exact absurd h2 (out_iff.1 e).2) h5 h6
      exact ⟨⟨_, .ok ho, rfl, fun _ e => absurd hp e, fun _ => ho⟩, fun t hF _ => absurd ho (final_no_ok hG hF)⟩
    | nil =>
      simp only
      -- a decision that does nothing is right unless the configuration is calm
      have hnop : ¬ Calm G σ → Out G σ i nop := fun hn =>
        ⟨Fine.nop' fun hM => hn (idle_must hG h hp hi hle hI hO hM), fun t hF _ => absurd (Calm.of_final hF) hn⟩
      cases ht : G.tri with
      | false =>
        have only : ∀ x, G.par x = none → x = i := fun x hx => by
          by_contra e
          have := (third_root hx hp e).1
          rw [ht] at this; cases this
        rw [Lo_one hG h hp ht]
        -- the children are known although no assumption on the leaders is made
        have hP : ∀ x, (abs G σ).ptr x = none := fun x => by
          cases e : (abs G σ).ptr x with
          | none => rfl
          | some q => rw [only x ((ptr_iff h.fit.snd).1 e).1, hpi] at e; cases e
        have hS : Calm G σ := calm_of hG h hp hi (fun x hx => by rw [only x hx]; exact hle)
          (fun x hx => by rw [only x hx]; exact ⟨hI, hO⟩)
        rcases hS.col hG hp with ci | ⟨b, ci⟩
        · rw [ci]
          exact out_fin hG hp ⟨hS.quiet, hS.clear, hP, Or.inr ⟨rfl, fun x hx => by rw [only x hx]; exact ci⟩⟩
        · rw [ci]
          exact out_fin hG hp ⟨hS.quiet, hS.clear, hP, Or.inl ⟨b, rfl, ⟨i, hp, ci⟩, fun x hx => by rw [only x hx]; exact Or.inl ci⟩⟩
      | true =>
        obtain ⟨x, y, hx, hy, hxi, hyi, hxy⟩ := other_roots hp ht
        have h1 := Lo_mem hG h hp hi hx hxi; have h2 := Lo_mem hG h hp hi hy hyi
        have hxyn : hd σ x ≠ hd σ y := fun e => hxy (h.inj e)
        -- the case of two seen leaders
        have two : ∀ x y, G.par x = none → G.par y = none → x ≠ i → y ≠ i → x ≠ y → Out G σ i
            (if (hueB m Hue.isLe (hd σ x) = true ∨ hueB m Hue.isLe (hd σ y) = true) ∨
              ¬ (idle repaired m (hd σ x) = true ∧ idle repaired m (hd σ y) = true ∧ open2 repaired m (hd σ x) = [] ∧
                open2 repaired m (hd σ y) = []) then nop
            else if hue m (hd σ x) = some .ln then three m (hc σ i) (hd σ y) (hd σ x) else three m (hc σ i) (hd σ x) (hd σ y)) := by
          intro x y hx hy hxi hyi hxy
          have hxb := (close_root h hp hx).ball h
          have hyb := (close_root h hp hy).ball h
          split
          · next hn =>
            refine hnop fun hS => ?_
            obtain ⟨a1, a2⟩ := hS.idle hG h hp hi hx
            obtain ⟨a3, a4⟩ := hS.idle hG h hp hi hy
            rw [h.hueB_ hxb, h.hueB_ hyb, show (hc σ x).isLe = false from hS.rest.le x hx,
              show (hc σ y).isLe = false from hS.rest.le y hy] at hn
            exact hn.elim (fun e => by simp at e) fun e => e ⟨a1, a3, a2, a4⟩
          · next hn =>
            rw [not_or, not_not, not_or, Bool.not_eq_true, Bool.not_eq_true, h.hueB_ hxb, h.hueB_ hyb] at hn
            obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6⟩ := hn
            refine out_three hG h (calm_of hG h hp hi (fun z hz => ?_) fun z hz => ?_) hp hx hy hxi hyi hxy
            · rcases roots_of hx hy hp hz hxy hxi.symm hyi.symm with rfl | rfl | rfl
              · exact a1
              · exact a2
              · exact hle
            · rcases roots_of hx hy hp hz hxy hxi.symm hyi.symm with rfl | rfl | rfl
              · exact ⟨a3, a5⟩
              · exact ⟨a4, a6⟩
              · exact ⟨hI, hO⟩
        have hL2 : ∀ L, Lo m = L → (∀ a b, L ≠ [a, b]) → ¬ Calm G σ := by
          intro L e hn hS
          rcases Lo_two hG h hp hi hS.rest.ptr hx hy hxi hyi hxy with e' | e' <;> exact hn _ _ (e.symm.trans e')
        generalize hL : Lo m = L at h1 h2 ⊢
        match L, h1, h2, hL with
        | [], h1, _, _ => cases h1
        | [a], h1, h2, _ => simp only [List.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hxyn
        | [a, b], h1, h2, _ =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hxyn
          · subst h1; subst h2; exact two x y hx hy hxi hyi hxy
          · subst h1; subst h2; exact two y x hy hx hyi hxi hxy.symm
          · exact absurd (h1.trans h2.symm) hxyn
        | a :: b :: c :: L, _, _, hL => exact hnop (hL2 _ hL fun _ _ => by simp)
  · rw [ite_eq_right hI]
    rw [← hz] at hI
    have hnc : ¬ Calm G σ := fun hS => hI (hS.idle hG h hp hi hp).1
    have hfin : ∀ {a : LAct} t, G.Final (abs G σ) t → ((∃ b, hc σ i = .l b) ∨ t = .Tn) → a = take t :=
      fun t hF _ => absurd (Calm.of_final hF) hnc
    refine ⟨?_, fun t => hfin t⟩
    have hmust : G.Must (abs G σ) i → (∃ x a, (abs G σ).ptr x = some i ∧ ansH (hc σ x) (hc σ i) = some a) ∨
        ((∀ x, (abs G σ).ptr x = none) ∧ ∃ q, hd σ q ∈ lkids repaired m (hd σ i) ∧ (hc σ q).isOrd = true ∧
          (hc σ i = .ln ∨ ∃ b, hc σ i = .l b)) := by
      intro hM
      cases hM with
      | node a h' => obtain ⟨f, hf⟩ := dec_par h'; rw [hp] at hf; cases hf
      | root q x hr hp' h' => rw [hpi] at hp'; cases hp'
      | back h' => rw [out_root hG hp] at h'; cases h'
      | up b h' => rw [show (hc σ i).isLe = true from by rw [show hc σ i = _ from h']; rfl] at hle; cases hle
      | ans x a hr hp' h' => exact Or.inl ⟨x, a, hp', h'⟩
      | work hR hr q hq hc' =>
        exact Or.inr ⟨hR.ptr, q, lkids_complete hG h hp hi (Or.inl hR.ptr) hp hq (kid_tail hq hp (hR.out q)), hc', lead_col hG hR i hp⟩
      | reopen hR hr hq hc' => exact absurd (idle_of hG h hp hi hR.ptr hR.out hp hq) hI
      | pair hR hQ hC => exact absurd ⟨hR, hQ, hC⟩ hnc
    cases hfi : (nb m 0).find? fun x => leader repaired m x && tgt m x == some 0 with
    | some z =>
      have h1 := List.mem_of_find?_eq_some hfi
      have h2 := List.find?_some hfi
      rw [Bool.and_eq_true, beq_iff_eq] at h2
      rw [← hz] at h1
      obtain ⟨h3, h4, j, rfl⟩ := h.nb_iff.1 h1
      have h5 := ((h.tgt_ h4).1 h2.2).1
      have hj0 : hd σ j ≠ 0 := by rw [← hz]; exact h3.ne.symm
      obtain ⟨j', h6, h7⟩ := leader_inv h hG hj0 h2.1
      rw [h.inj h6] at h7
      have hjr : G.par j = none := by
        rcases h7 with h7 | ⟨-, -, h7, -⟩
        · exact h7
        · rw [h5] at h7; cases h7
      have hpt := (ptr_iff (q := i) h.fit.snd).2 ⟨hjr, by rw [show (σ.shape i).head = 0 from hz]; exact h5⟩
      have hval : (match hue m (hd σ j), hc σ i with
          | some .lC, .l _ => take .Cc | some .ln, .Cc => take .ln | _, _ => nop) =
          match ansH (hc σ j) (hc σ i) with | some a => take a | none => nop := by
        rw [h.hue_ h4]
        cases hc σ j <;> first | rfl | (cases hc σ i <;> rfl)
      refine (congrArg (Fine G σ i) hval).mpr ?_
      have huniq : ∀ x, (abs G σ).ptr x = some i → x = j := fun x hx => by
        by_contra e; rw [ptr_inj hG hp hpt e] at hx; cases hx
      cases ha : ansH (hc σ j) (hc σ i) with
      | none =>
        refine Fine.nop' fun hM => ?_
        rcases hmust hM with ⟨x, a, h8, h9⟩ | ⟨h8, -⟩
        · rw [huniq x h8, ha] at h9; cases h9
        · rw [h8] at hpt; cases hpt
      | some a =>
        have ho : G.Ok (abs G σ) i ⟨some a, .stay⟩ := .ans j a hp hpt ha
        exact ⟨_, .ok ho, rfl, fun e => (by cases e), fun _ => ho⟩
    | none =>
      have hfree : ∀ x, (abs G σ).ptr x ≠ some i := fun x e => by
        obtain ⟨h3, h4⟩ := (ptr_iff h.fit.snd).1 e
        have hxi : x ≠ i := by rintro rfl; rw [hpi] at e; cases e
        have hxb := (close_root h hp h3).ball h
        have := List.find?_eq_none.1 hfi (hd σ x) (by
          rw [← hz]; exact h.nb_iff.2 ⟨h.fit.rr i x hp h3 hxi.symm, hxb, x, rfl⟩)
        refine this ?_
        rw [Bool.and_eq_true, beq_iff_eq]
        exact ⟨leader_seen hG h hp hi h3 hxi, (h.tgt_ hxb).2 ⟨h4.trans (congrArg some hz), zero_ball⟩⟩
      simp only
      cases hk : (lkids repaired m 0).find? (hueB m Hue.isOrd) with
      | none =>
        have : (match (none : Option Node), hc σ i with
            | some q, .ln => (⟨none, .go q, false⟩ : LAct)
            | some q, .l b => ⟨some (if same (some b) (icAt m q) then .lp b else .lC), .go q, false⟩
            | _, _ => nop) = nop := rfl
        refine (congrArg (Fine G σ i) this).mpr (Fine.nop' fun hM => ?_)
        rcases hmust hM with ⟨x, a, h8, -⟩ | ⟨-, q, h8, h9, -⟩
        · exact hfree x h8
        · have hqb : hd σ q ∈ ball := (h.nb_iff.1 (List.mem_filter.1 h8).1).2.1
          rw [hz] at h8
          have := List.find?_eq_none.1 hk _ h8
          rw [h.hueB_ hqb, h9] at this; exact this rfl
      | some z =>
        have h1 := List.mem_of_find?_eq_some hk
        rw [← hz] at h1
        obtain ⟨q, rfl, h3, h4, h5⟩ := lkids_sound hG h hp hi hp h1
        have h6 := List.find?_some hk
        rw [h.hueB_ h5] at h6
        obtain ⟨b', hb'⟩ := ord_eq h6
        have hout : (abs G σ).out q = false := by
          cases e : (abs G σ).out q with
          | false => rfl
          | true => exact absurd h4 (out_iff.1 e).2
        have hpick : ∀ a, pickH (hc σ i) b' = some a → G.Ok (abs G σ) i ⟨a, .go q⟩ := fun a ha =>
          .pick q b' a hp hpi hfree h3 hout hb' ha
        have hic : icAt m (hd σ q) = some b' := by rw [h.icAt_ h5, hb']; rfl
        cases hci : hc σ i with
        | ln =>
          have ho := hpick none (by rw [hci]; rfl)
          exact ⟨_, .ok ho, rfl, fun _ e => absurd hp e, fun _ => ho⟩
        | l b =>
          have ho := hpick (some (if b = b' then .lp b else .lC)) (by rw [hci]; rfl)
          refine ⟨_, .ok ho, ?_, fun _ e => absurd hp e, fun _ => ho⟩
          simp only [hic, lden, same, beq_iff_eq]
        | _ =>
          refine Fine.nop' fun hM => ?_
          rcases hmust hM with ⟨x, a, h8, -⟩ | ⟨-, -, -, -, h8 | ⟨b, h8⟩⟩
          · exact hfree x h8
          · rw [hci] at h8; cases h8
          · rw [hci] at h8; cases h8

/-- **P1 in the coordinates of the observer.** -/
theorem fine_all (h : Loc G σ i m) : Fine G σ i (rule repaired m) := by
  cases hp : G.par i with
  | some f => exact fine_nonleader hG h hp
  | none =>
    cases hi : tl σ i with
    | some y => exact fine_root_exp hG h hp (by rw [hi]; simp)
    | none =>
      cases hle : (hc σ i).isLe with
      | false => exact (out_root_con hG h hp hi hle).1
      | true =>
        obtain ⟨b, hb⟩ : ∃ b, hc σ i = .le b := by cases e : hc σ i <;> rw [e] at hle <;> first | exact ⟨_, rfl⟩ | cases hle
        exact fine_root_le hG h hp hi hb

end Whole

/-- **P1**: on configurations that fit election trees the repaired rule decides what the rules on the trees say. -/
theorem viewsAreTrees : ViewsAreTrees := by
  intro n G σ o ho hF hG
  -- the action in the observer's coordinates, and in the model
  have key : ∀ i, ∃ σ' : CState (Fin n) 23, Loc G σ' i (view σ i (o i)) ∧ abs G σ' = abs G σ ∧ (∀ j, σ'.colour j = σ.colour j) ∧
      (∀ j, tl σ' j = none ↔ tl σ j = none) ∧ (∀ x, tl σ' i = some (hd σ' x) → tl σ i = some (hd σ x)) ∧
      ∀ δ, (∀ q, δ.mv = .go q → lattice.Adj (hd σ i) (hd σ q)) → rule repaired (view σ i (o i)) = lden σ' δ →
        chosen (qtmc repaired) true o σ i = denote σ δ := by
    intro i
    obtain ⟨σ', h1, h2, h3, h4, h5⟩ := localize hF i (ho i)
    refine ⟨σ', h1, h2, h3, fun j => ?_, fun x e => ?_, fun δ hq e => ?_⟩
    · change _ ↔ (σ.shape j).tail = none
      rw [h5, Option.map_eq_none_iff]
    · change (σ.shape i).tail = _
      rw [h5, show (σ'.shape i).tail = _ from e]
      exact congrArg some (h4 x).symm
    · have : chosen (qtmc repaired) true o σ i = ⟨(lden σ' δ).re.map enc, resolveMv (σ.shape i) (o i) (toAct (lden σ' δ)).mv, false⟩ := by
        rw [← e]
        have hh : (rule repaired (view σ i (o i))).halt = false := by rw [e]; rfl
        rw [← hh]; rfl
      rw [this]
      unfold denote lden toAct
      cases hm : δ.mv with
      | stay => rfl
      | back => rfl
      | go q =>
        simp only [resolveMv]
        congr 2
        obtain ⟨d, hd'⟩ := adj_loc (hq q hm) (o i)
        have h6 : hd σ' q = 0 + dirVec d := by
          rw [zero_add]; exact psi_cancel (o i) _ ((h4 q).symm.trans hd')
        rw [h6, dirTo_add, hd']
        exact congrArg _ (vbPsi_dirVec _ _).symm
  have hadj : ∀ i δ, G.Valid (abs G σ) i δ → ∀ q, δ.mv = .go q → lattice.Adj (hd σ i) (hd σ q) := by
    intro i δ hV q hm
    cases hV with
    | nop => cases hm
    | fin => cases hm
    | void x a b hr hp hx hu => cases hm; exact (tail_adj hF.snd ((ptr_iff hF.snd).1 hp).2).symm
    | stuck y a b ht hr hy hu =>
      cases hm
      obtain ⟨⟨f, h1, h2⟩, -⟩ := out_iff.1 hy
      have : f = i := by
        by_contra e
        have := (third_root h2 hr e).1
        rw [ht] at this; cases this
      rw [← this]; exact (hF.af _ _ h1).symm
    | ok h =>
      cases h with
      | root q' a b hr hp h => cases b <;> cases hm
      | pick q' b' a hr hp hi hq ho hc ha => cases hm; exact (hF.af _ _ hq).symm
      | reopen q' b' a hr hp hi hq ho hc ha => cases hm; exact (hF.af _ _ hq).symm
      | pair a b hr hra hau => cases hm; exact hF.rr _ _ hr hra hau.symm
      | _ => cases hm
  refine ⟨fun i => ?_, fun i hM => ?_, fun t hFi => ?_⟩
  · obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := key i
    obtain ⟨δ, a1, a2, a3, -⟩ := fine_all (by rw [h2]; exact hG) h1
    rw [h2] at a1
    refine ⟨δ, a1, h6 δ (hadj i δ a1) a2, fun e1 e2 => ?_⟩
    obtain ⟨x, b1, b2, b3⟩ := a3 e1 e2
    exact ⟨x, b1, h5 x b2, by rw [← h3]; exact b3⟩
  · obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := key i
    obtain ⟨δ, a1, a2, -, a4⟩ := fine_all (by rw [h2]; exact hG) h1
    rw [h2] at a1 a4
    exact ⟨δ, a4 hM, h6 δ (hadj i δ a1) a2⟩
  · obtain ⟨i, hp, hcol⟩ : ∃ i, G.par i = none ∧ ((∃ b, hc σ i = .l b) ∨ t = .Tn) := by
      rcases hFi.dec with ⟨b, -, ⟨x, h1, h2⟩, -⟩ | ⟨h1, -⟩
      · exact ⟨x, h1, Or.inl ⟨b, h2⟩⟩
      · exact ⟨G.top, (G.roots _).2 (Or.inl rfl), Or.inr h1⟩
    obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := key i
    have hcc : hc σ' i = hc σ i := congrArg hueOf (h3 i)
    have := (out_root_con (by rw [h2]; exact hG) h1 hp ((h4 i).2 (root_tail hF hp (hFi.ptr i)))
      (by rw [hcc]; exact hFi.quiet.le i hp)).2 t (by rw [h2]; exact hFi) (by rw [hcc]; exact hcol)
    exact ⟨i, h6 ⟨some t, .stay⟩ (fun q e => by cases e) this⟩

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

