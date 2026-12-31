module

public import MobilityMatters.Survey.MapConstruction.Capture.Explore

@[expose] public section

/-!
# Explore-and-Capture: the invariant of the phases

Hub task 6810.  Phases of different agents overlap, so nothing is fixed in advance: the invariant
speaks about all phases at once.  `Glob` is about the marks, the symbols and the territories of all
agents in all phases; `Own` and `SInv` are about one agent.

| [Das2007Map] | Lean | status |
|---|---|---|
| Observation 6.1, p.46: the territories of a phase are disjoint | `Glob.disj` | PROVED (as part of the invariant, `inv_run` in `Moves.lean`) |
| p.46: "agent B was defeated by agent A" | `ACfg.br`, `Beat` | DEFINED |
| Lemma 6.1, p.46: the neighbours of an agent in STEP 3 have reached its phase | `Glob.bdry` (far ends carry a mark of the phase or of a higher one) | PROVED (as part of the invariant) |
-/

namespace MobilityMatters.Survey.MapConstruction.Capture

open MergeTree

variable {n k : ℕ}

/-- The Token of a list with names. -/
def cnt (g : List (GItem n k)) : ℕ × ℕ := ((nodesOf g).length, (homsOf g).length)

theorem cntI_proj (G : MapGraph n) (g : List (GItem n k)) : cntI (g.map (proj G)) = cnt g := by
  unfold cntI cnt; rw [nodeCount_proj, homeCount_proj]

theorem ltTok_irrefl (a : ℕ × ℕ) : ¬ ltTok a a := by unfold ltTok; omega

theorem ltTok_asymm {a b : ℕ × ℕ} (h : ltTok a b) : ¬ ltTok b a := by unfold ltTok at *; omega

/-! ## What is on the boards -/

/-- The Token `x` of phase `r` is on the node `v`. -/
def Tk (a : ACfg n k) (v : Fin n) (r : ℕ) (x : ℕ × ℕ) : Prop := CSym.tok r x.1 x.2 ∈ (a.bd v).sy

/-- `DEFEATED[r]` is on the node `v`. -/
def Df (a : ACfg n k) (v : Fin n) (r : ℕ) : Prop := CSym.df r ∈ (a.bd v).sy

/-- `ADD-ME[r]` is on the node `v`. -/
def Ad (a : ACfg n k) (v : Fin n) (r : ℕ) : Prop := CSym.add r ∈ (a.bd v).sy

/-- Some node has a mark of a phase after `r`. -/
def Hi (a : ACfg n k) (r : ℕ) : Prop := ∃ w, r < (a.bd w).mark

/-- The node `v` is in the territory of `j` in phase `r`. -/
def In (a : ACfg n k) (j : Fin k) (r : ℕ) (v : Fin n) : Prop := Key.node v ∈ keys (a.gh j r)

/-- What an agent with the Token `t` knows of an edge `d` out of its tree that it has compared, if
`W` says that it has won: the Token there is not larger, and if it is smaller, the agent there has
been defeated, through this edge only if `W` holds. -/
def Pr (G : MapGraph n) (a : ACfg n k) (r : ℕ) (t : ℕ × ℕ) (W : Prop) (d : Fin n × ℕ) : Prop :=
  ∃ x, Tk a (opp G d).1 r x ∧ ¬ ltTok t x ∧ (ltTok x t → Df a (opp G d).1 r ∧
    (W ∨ Hi a r ∨ ∃ j d', In a j r (opp G d).1 ∧ a.br j r = some d' ∧ d' ≠ opp G d))

/-- The agent `j` has written its Token of phase `r`, and is not the leader. -/
structure Mid (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) (j : Fin k) (r : ℕ) :
    Prop where
  expl : Expl G home (home j) (a.gh j r)
  ne : (nodesOf (a.gh j r)).length ≠ n
  tok : ∀ v, In a j r v → Tk a v r (cnt (a.gh j r))

/-- The agent `j` has done with phase `r`: DEFEATED is on its territory, or it has compared all
edges out of its tree. -/
structure Old (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) (j : Fin k) (r : ℕ)
    (W : Prop) : Prop where
  mid : Mid G home a j r
  res : (∀ v, In a j r v → Df a v r) ∨
    ∀ d, (false, Key.dart d) ∈ a.gh j r → Pr G a r (cnt (a.gh j r)) W d

/-- The agent `j` has defeated an agent in phase `r`. -/
def Beat (G : MapGraph n) (a : ACfg n k) (j : Fin k) (r : ℕ) : Prop :=
  ∃ i d, a.br i r = some d ∧ In a j r (opp G d).1

/-- `a'` comes after `a`: marks, symbols, territories and bridges are kept. -/
structure Ext (a a' : ACfg n k) : Prop where
  mark : ∀ v, (a.bd v).mark ≤ (a'.bd v).mark
  sy : ∀ v s, s ∈ (a.bd v).sy → s ∈ (a'.bd v).sy
  gh : ∀ j r κ, κ ∈ keys (a.gh j r) → κ ∈ keys (a'.gh j r)
  br : ∀ j r d, a.br j r = some d → a'.br j r = some d

section mono

variable {G : MapGraph n} {home : Fin k → Fin n} {a a' : ACfg n k} {j : Fin k} {r : ℕ}

theorem Hi.mono (hE : Ext a a') (h : Hi a r) : Hi a' r :=
  h.imp fun w hw => lt_of_lt_of_le hw (hE.mark w)

theorem Pr.mono (hE : Ext a a') {t : ℕ × ℕ} {W W' : Prop} {d : Fin n × ℕ} (hW : W → W' ∨ Hi a' r)
    (h : Pr G a r t W d) : Pr G a' r t W' d := by
  obtain ⟨x, h1, h2, h3⟩ := h
  refine ⟨x, hE.sy _ _ h1, h2, fun h4 => ⟨hE.sy _ _ (h3 h4).1, ?_⟩⟩
  rcases (h3 h4).2 with h5 | h5 | ⟨j, d', h5, h6, h7⟩
  · exact (hW h5).imp id Or.inl
  · exact Or.inr (Or.inl (h5.mono hE))
  · exact Or.inr (Or.inr ⟨j, d', hE.gh _ _ _ h5, hE.br _ _ _ h6, h7⟩)

theorem Mid.mono (hE : Ext a a') (hg : a'.gh j r = a.gh j r) (h : Mid G home a j r) :
    Mid G home a' j r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rwa [hg], by rwa [hg], fun v hv => ?_⟩
  unfold In at hv
  rw [hg] at hv ⊢
  exact hE.sy _ _ (h3 v hv)

theorem Old.mono (hE : Ext a a') (hg : a'.gh j r = a.gh j r) {W W' : Prop}
    (hW : W → W' ∨ Hi a' r) (h : Old G home a j r W) : Old G home a' j r W' := by
  refine ⟨h.mid.mono hE hg, h.res.imp (fun h v hv => ?_) fun h d hd => ?_⟩
  · unfold In at hv; rw [hg] at hv; exact hE.sy _ _ (h v hv)
  · rw [hg] at hd ⊢; exact (h d hd).mono hE hW

theorem Beat.mono (hE : Ext a a') (h : Beat G a j r) : Beat G a' j r := by
  obtain ⟨i, d, h1, h2⟩ := h
  exact ⟨i, d, hE.br _ _ _ h1, hE.gh _ _ _ h2⟩

end mono

/-! ## The boards and all territories -/

/-- **The global part of the invariant.** -/
structure Glob (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) : Prop where
  /-- a node of a territory of phase `r` has at least the mark `r` -/
  pos : ∀ j r v, In a j r v → 1 ≤ r ∧ r ≤ a.ph j ∧ r ≤ (a.bd v).mark
  /-- the territories of a phase are disjoint -/
  disj : ∀ r v i j, In a i r v → In a j r v → i = j
  /-- the mark of a node is from the territory of some agent -/
  own : ∀ v, 1 ≤ (a.bd v).mark → ∃ j, In a j (a.bd v).mark v
  /-- the far ends of the ports of a territory are marked in the phase, or later -/
  bdry : ∀ j r d, Key.dart d ∈ keys (a.gh j r) → r ≤ (a.bd (opp G d).1).mark
  /-- a Token is the Token of the agent that owns the node in the phase -/
  tok : ∀ v r x, Tk a v r x → ∃ j, In a j r v ∧ Full G (a.gh j r) ∧ x = cnt (a.gh j r)
  /-- ADD-ME is at the far end of a bridge -/
  add : ∀ v r, Ad a v r → ∃ j d, a.br j r = some d ∧ (opp G d).1 = v
  /-- DEFEATED is written by an agent with a bridge, or by one that saw a higher mark -/
  df : ∀ v r, Df a v r → ∃ j, In a j r v ∧ ((∃ d, a.br j r = some d) ∨ Hi a r)
  /-- the homebases are known -/
  home : ∀ v, (a.bd v).isHome = true ↔ ∃ j, home j = v

/-- What a new symbol needs. -/
def SymOK (G : MapGraph n) (a : ACfg n k) (v : Fin n) : CSym → Prop
  | .tok r N H => ∃ j, In a j r v ∧ Full G (a.gh j r) ∧ (N, H) = cnt (a.gh j r)
  | .add r => ∃ j d, a.br j r = some d ∧ (opp G d).1 = v
  | .df r => ∃ j, In a j r v ∧ ((∃ d, a.br j r = some d) ∨ Hi a r)

/-- Events that change no mark and no territory. -/
theorem Glob.sym {G : MapGraph n} {home : Fin k → Fin n} {a a' : ACfg n k} (h : Glob G home a)
    (hE : Ext a a') (hg : a'.gh = a.gh) (hp : a'.ph = a.ph)
    (hm : ∀ v, (a'.bd v).mark = (a.bd v).mark) (hh : ∀ v, (a'.bd v).isHome = (a.bd v).isHome)
    (hs : ∀ v s, s ∈ (a'.bd v).sy → s ∈ (a.bd v).sy ∨ SymOK G a' v s) : Glob G home a' where
  pos j r v hv := by rw [hp, hm]; unfold In at hv; rw [hg] at hv; exact h.pos j r v hv
  disj r v i j h1 h2 := by unfold In at h1 h2; rw [hg] at h1 h2; exact h.disj r v i j h1 h2
  own v hv := by rw [hm] at hv ⊢; unfold In; rw [hg]; exact h.own v hv
  bdry j r d hd := by rw [hm]; rw [hg] at hd; exact h.bdry j r d hd
  tok v r x hx := by
    rcases hs _ _ hx with h1 | h1
    · unfold In; rw [hg]; exact h.tok v r x h1
    · exact h1
  add v r hv := by
    rcases hs _ _ hv with h1 | h1
    · obtain ⟨j, d, h2, h3⟩ := h.add v r h1; exact ⟨j, d, hE.br _ _ _ h2, h3⟩
    · exact h1
  df v r hv := by
    rcases hs _ _ hv with h1 | h1
    · obtain ⟨j, h2, h3⟩ := h.df v r h1
      exact ⟨j, hE.gh _ _ _ h2, h3.imp (fun ⟨d, h⟩ => ⟨d, hE.br _ _ _ h⟩) (Hi.mono hE)⟩
    · exact h1
  home v := by rw [hh]; exact h.home v

/-- Events of EXPLORE: the territory of the agent `i` in the phase `p` grows. -/
theorem Glob.grow {G : MapGraph n} {home : Fin k → Fin n} {a a' : ACfg n k} (h : Glob G home a)
    (hE : Ext a a') (i : Fin k) (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ a'.ph i)
    (hph : ∀ j, a.ph j ≤ a'.ph j) (hbr : a'.br = a.br)
    (hg : ∀ j r, j ≠ i ∨ r ≠ p → a'.gh j r = a.gh j r)
    (hm : ∀ v, (a'.bd v).mark ≠ (a.bd v).mark → In a' i p v ∧ (a'.bd v).mark = p)
    (hh : ∀ v, (a'.bd v).isHome = (a.bd v).isHome) (hs : ∀ v, (a'.bd v).sy = (a.bd v).sy)
    (hnew : ∀ v, In a' i p v → In a i p v ∨ (a.bd v).mark < p ∧ (a'.bd v).mark = p)
    (hd : ∀ d, Key.dart d ∈ keys (a'.gh i p) →
      Key.dart d ∈ keys (a.gh i p) ∨ p ≤ (a'.bd (opp G d).1).mark)
    (hf : ∀ v, In a i p v → ¬ Full G (a.gh i p)) : Glob G home a' where
  pos j r v hv := by
    by_cases hc : j ≠ i ∨ r ≠ p
    · unfold In at hv; rw [hg j r hc] at hv
      obtain ⟨h1, h2, h3⟩ := h.pos j r v hv
      exact ⟨h1, h2.trans (hph j), h3.trans (hE.mark v)⟩
    · push Not at hc
      obtain ⟨rfl, rfl⟩ := hc
      rcases hnew v hv with h1 | h1
      · exact ⟨hp1, hp2, (h.pos _ _ _ h1).2.2.trans (hE.mark v)⟩
      · exact ⟨hp1, hp2, h1.2.ge⟩
  disj r v j j' h1 h2 := by
    have key : ∀ j, j ≠ i → In a' j r v → In a' i r v → False := by
      intro j hj h3 h4
      unfold In at h3
      rw [hg j r (Or.inl hj)] at h3
      by_cases hr : r = p
      · subst hr
        rcases hnew v h4 with h5 | h5
        · exact hj (h.disj r v j i h3 h5)
        · have := (h.pos j r v h3).2.2; omega
      · unfold In at h4
        rw [hg i r (Or.inr hr)] at h4
        exact hj (h.disj r v j i h3 h4)
    by_cases e1 : j = i <;> by_cases e2 : j' = i
    · rw [e1, e2]
    · subst e1; exact (key j' e2 h2 h1).elim
    · subst e2; exact (key j e1 h1 h2).elim
    · unfold In at h1 h2
      rw [hg j r (Or.inl e1)] at h1; rw [hg j' r (Or.inl e2)] at h2
      exact h.disj r v j j' h1 h2
  own v hv := by
    by_cases hc : (a'.bd v).mark = (a.bd v).mark
    · rw [hc] at hv ⊢
      obtain ⟨j, hj⟩ := h.own v hv
      exact ⟨j, hE.gh _ _ _ hj⟩
    · obtain ⟨h1, h2⟩ := hm v hc
      rw [h2]; exact ⟨i, h1⟩
  bdry j r d hv := by
    by_cases hc : j ≠ i ∨ r ≠ p
    · rw [hg j r hc] at hv; exact (h.bdry j r d hv).trans (hE.mark _)
    · push Not at hc
      obtain ⟨rfl, rfl⟩ := hc
      rcases hd d hv with h1 | h1
      · exact (h.bdry _ _ d h1).trans (hE.mark _)
      · exact h1
  tok v r x hx := by
    unfold Tk at hx; rw [hs] at hx
    obtain ⟨j, h1, h2, h3⟩ := h.tok v r x hx
    have hc : j ≠ i ∨ r ≠ p := by
      by_contra hc
      push Not at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact hf v h1 h2
    unfold In; exact ⟨j, by rw [hg j r hc]; exact ⟨h1, h2, h3⟩⟩
  add v r hv := by
    unfold Ad at hv; rw [hs] at hv; rw [hbr]; exact h.add v r hv
  df v r hv := by
    unfold Df at hv; rw [hs] at hv
    obtain ⟨j, h2, h3⟩ := h.df v r hv
    exact ⟨j, hE.gh _ _ _ h2, h3.imp (fun ⟨d, h⟩ => ⟨d, hE.br _ _ _ h⟩) (Hi.mono hE)⟩
  home v := by rw [hh]; exact h.home v

/-! ## One agent -/

/-- The ports named by the territories of `j` in the phases before `q`. -/
def bud (a : ACfg n k) (j : Fin k) (q : ℕ) : ℕ := ∑ r ∈ Finset.range q, dl (a.gh j r)

theorem bud_succ (a : ACfg n k) (j : Fin k) (q : ℕ) :
    bud a j (q + 1) = bud a j q + dl (a.gh j q) := Finset.sum_range_succ _ _

/-- **What holds of one agent in every state**: its past phases are done and won, a bridge is of
its last phase and leads to a larger Token. -/
structure Own (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) (j : Fin k) : Prop where
  one : 1 ≤ a.ph j
  past : ∀ r, 1 ≤ r → r < a.ph j → Old G home a j r True ∧ Beat G a j r
  bridge : ∀ r d, a.br j r = some d → r = a.ph j ∧ (false, Key.dart d) ∈ a.gh j r ∧
    (∃ x, Tk a (opp G d).1 r x ∧ ltTok (cnt (a.gh j r)) x) ∧ Ad a (opp G d).1 r
  nil : ∀ r, r = 0 ∨ a.ph j < r → a.gh j r = []

/-- **The invariant of the states**; `p` is the last phase, `g` the territory in it.  The bounds
on the number `m` of moves are the count of [Das2007Map] Theorem 6.2: `7` for every port. -/
def SInv (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) (j : Fin k) (s : St) (v : Fin n)
    (e : Option ℕ) (m : ℕ) : Prop :=
  match s with
  | .start r => r = a.ph j + 1 ∧ v = home j ∧ Old G home a j (a.ph j) True ∧
      Beat G a j (a.ph j) ∧ a.br j (a.ph j) = none ∧ m ≤ 7 * bud a j (a.ph j + 1)
  | .look r st c acc => r = a.ph j ∧ a.br j (a.ph j) = none ∧
      Look G home (home j) st c acc v (a.gh j (a.ph j)) ∧
      m ≤ 7 * bud a j (a.ph j) + 2 * dl (a.gh j (a.ph j))
  | .try r st c acc => r = a.ph j ∧ a.br j (a.ph j) = none ∧
      ∃ u, Look G home (home j) st c acc u (a.gh j (a.ph j)) ∧ c < G.deg u ∧
        st.head?.map Prod.fst ≠ some c ∧ v = (opp G (u, c)).1 ∧ e = some (opp G (u, c)).2 ∧
        m ≤ 7 * bud a j (a.ph j) + 2 * dl (a.gh j (a.ph j)) + 1
  | .tokw r L l => r = a.ph j ∧ a.br j (a.ph j) = none ∧
      Expl G home (home j) (a.gh j (a.ph j)) ∧ (nodesOf (a.gh j (a.ph j))).length ≠ n ∧
      L = (a.gh j (a.ph j)).map (proj G) ∧
      ∃ g₁ g₂, a.gh j (a.ph j) = g₁ ++ g₂ ∧ l = g₂.map (proj G) ∧ Tour G home v g₂ (home j) ∧
        (∀ x ∈ g₁, Tk a (src home x.2) (a.ph j) (cnt (a.gh j (a.ph j)))) ∧
        m + dl g₂ + 4 * dl (a.gh j (a.ph j)) ≤ 7 * bud a j (a.ph j + 1)
  | .cmp r L pre l w => r = a.ph j ∧ a.br j (a.ph j) = none ∧ Mid G home a j (a.ph j) ∧
      L = (a.gh j (a.ph j)).map (proj G) ∧ (w = true → Beat G a j (a.ph j)) ∧
      ∃ g₁ g₂, a.gh j (a.ph j) = g₁ ++ g₂ ∧ pre = g₁.map (proj G) ∧ l = g₂.map (proj G) ∧
        Tour G home v g₂ (home j) ∧
        (∀ d, (false, Key.dart d) ∈ g₁ →
          Pr G a (a.ph j) (cnt (a.gh j (a.ph j))) (w = true) d) ∧
        m + 2 * dl g₂ + 2 * dl (a.gh j (a.ph j)) ≤ 7 * bud a j (a.ph j + 1)
  | .far r L pre p q l w => r = a.ph j ∧ a.br j (a.ph j) = none ∧ Mid G home a j (a.ph j) ∧
      L = (a.gh j (a.ph j)).map (proj G) ∧ (w = true → Beat G a j (a.ph j)) ∧
      ∃ g₁ d g₂, a.gh j (a.ph j) = g₁ ++ (false, Key.dart d) :: g₂ ∧ pre = g₁.map (proj G) ∧
        l = g₂.map (proj G) ∧ p = d.2 ∧ q = (opp G d).2 ∧ v = (opp G d).1 ∧
        Tour G home d.1 g₂ (home j) ∧
        (∀ d, (false, Key.dart d) ∈ g₁ →
          Pr G a (a.ph j) (cnt (a.gh j (a.ph j))) (w = true) d) ∧
        m + 1 + 2 * dl g₂ + 2 * dl (a.gh j (a.ph j)) ≤ 7 * bud a j (a.ph j + 1)
  | .ret r L pre p q l w => r = a.ph j ∧ a.br j (a.ph j) = none ∧ Mid G home a j (a.ph j) ∧
      L = (a.gh j (a.ph j)).map (proj G) ∧ (w = true → Beat G a j (a.ph j)) ∧
      ∃ g₁ d g₂, a.gh j (a.ph j) = g₁ ++ (false, Key.dart d) :: g₂ ∧ pre = g₁.map (proj G) ∧
        l = g₂.map (proj G) ∧ p = d.2 ∧ q = (opp G d).2 ∧ v = d.1 ∧
        Tour G home d.1 g₂ (home j) ∧
        (∀ d, (false, Key.dart d) ∈ g₁ →
          Pr G a (a.ph j) (cnt (a.gh j (a.ph j))) (w = true) d) ∧
        (∃ x, Tk a (opp G d).1 (a.ph j) x ∧ ¬ ltTok (cnt (a.gh j (a.ph j))) x ∧
          (ltTok x (cnt (a.gh j (a.ph j))) → Df a (opp G d).1 (a.ph j))) ∧
        m + 2 * dl g₂ + 2 * dl (a.gh j (a.ph j)) ≤ 7 * bud a j (a.ph j + 1)
  | .dfw r t l => r = a.ph j ∧ Mid G home a j (a.ph j) ∧
      ((∃ d, a.br j (a.ph j) = some d) ∨ Hi a (a.ph j)) ∧
      ∃ g₁ g₂ w, t = g₁.map (proj G) ∧ l = g₂.map (proj G) ∧ Tour G home v g₁ w ∧
        Tour G home w g₂ (home j) ∧ In a j (a.ph j) w ∧
        (∀ x ∈ g₁, x ∈ a.gh j (a.ph j)) ∧ (∀ x ∈ g₂, x ∈ a.gh j (a.ph j)) ∧
        (∀ u, In a j (a.ph j) u → Df a u (a.ph j) ∨ u = w ∨ ∃ x ∈ g₁, src home x.2 = u) ∧
        m + dl g₁ + dl g₂ ≤ 7 * bud a j (a.ph j + 1)
  | .home l => Old G home a j (a.ph j) (Hi a (a.ph j)) ∧
      ∃ g₂, l = g₂.map (proj G) ∧ Tour G home v g₂ (home j) ∧ (∀ x ∈ g₂, VK G x.2) ∧
        m + dl g₂ ≤ 7 * bud a j (a.ph j + 1)
  | .post _ => Old G home a j (a.ph j) (Hi a (a.ph j)) ∨
      (Expl G home (home j) (a.gh j (a.ph j)) ∧ (nodesOf (a.gh j (a.ph j))).length = n)

section keep

variable {G : MapGraph n} {home : Fin k → Fin n} {a a' : ACfg n k} {j : Fin k}

theorem bud_congr (hg : a'.gh j = a.gh j) (q : ℕ) : bud a' j q = bud a j q := by
  unfold bud; rw [hg]

theorem Own.mono (hE : Ext a a') (hg : a'.gh j = a.gh j) (hb : a'.br j = a.br j)
    (hp : a'.ph j = a.ph j) (h : Own G home a j) : Own G home a' j where
  one := by rw [hp]; exact h.one
  past r h1 h2 := by
    rw [hp] at h2
    obtain ⟨h3, h4⟩ := h.past r h1 h2
    exact ⟨h3.mono hE (by rw [hg]) Or.inl, h4.mono hE⟩
  bridge r d hd := by
    rw [hb] at hd
    obtain ⟨h1, h2, ⟨x, h3, h4⟩, h5⟩ := h.bridge r d hd
    rw [hp, hg]
    exact ⟨h1, h2, ⟨x, hE.sy _ _ h3, h4⟩, hE.sy _ _ h5⟩
  nil r hr := by rw [hp] at hr; rw [hg]; exact h.nil r hr

/-- What holds of an agent is not disturbed by the others. -/
theorem SInv.mono (hE : Ext a a') (hg : a'.gh j = a.gh j) (hb : a'.br j = a.br j)
    (hp : a'.ph j = a.ph j) {s : St} {v : Fin n} {e : Option ℕ} {m : ℕ}
    (h : SInv G home a j s v e m) : SInv G home a' j s v e m := by
  have hg' : ∀ r, a'.gh j r = a.gh j r := fun r => by rw [hg]
  have hO : ∀ {W W' : Prop}, (W → W' ∨ Hi a' (a.ph j)) → Old G home a j (a.ph j) W →
      Old G home a' j (a.ph j) W' := fun hW h => h.mono hE (hg' _) hW
  have hM : Mid G home a j (a.ph j) → Mid G home a' j (a.ph j) := fun h => h.mono hE (hg' _)
  have hP : ∀ {t W d}, Pr G a (a.ph j) t W d → Pr G a' (a.ph j) t W d := fun h => h.mono hE Or.inl
  cases s with
  | start r =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp only [SInv, hp, hb, bud_congr hg]
    exact ⟨h1, h2, hO Or.inl h3, h4.mono hE, h5, h6⟩
  | look r st c acc => simpa only [SInv, hp, hb, hg, bud_congr hg] using h
  | «try» r st c acc => simpa only [SInv, hp, hb, hg, bud_congr hg] using h
  | tokw r L l =>
    obtain ⟨h1, h2, h3, h4, h5, g₁, g₂, h6, h7, h8, h9, h10⟩ := h
    simp only [SInv, hp, hb, hg, bud_congr hg]
    exact ⟨h1, h2, h3, h4, h5, g₁, g₂, h6, h7, h8, fun x hx => hE.sy _ _ (h9 x hx), h10⟩
  | cmp r L pre l w =>
    obtain ⟨h1, h2, h3, h4, h5, g₁, g₂, h6, h7, h8, h9, h10, h11⟩ := h
    simp only [SInv, hp, hb, hg, bud_congr hg]
    exact ⟨h1, h2, hM h3, h4, fun hw => (h5 hw).mono hE, g₁, g₂, h6, h7, h8, h9,
      fun d hd => hP (h10 d hd), h11⟩
  | far r L pre p q l w =>
    obtain ⟨h1, h2, h3, h4, h5, g₁, d, g₂, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
    simp only [SInv, hp, hb, hg, bud_congr hg]
    exact ⟨h1, h2, hM h3, h4, fun hw => (h5 hw).mono hE, g₁, d, g₂, h6, h7, h8, h9, h10, h11, h12,
      fun d hd => hP (h13 d hd), h14⟩
  | ret r L pre p q l w =>
    obtain ⟨h1, h2, h3, h4, h5, g₁, d, g₂, h6, h7, h8, h9, h10, h11, h12, h13, ⟨x, h14, h15, h16⟩,
      h17⟩ := h
    simp only [SInv, hp, hb, hg, bud_congr hg]
    exact ⟨h1, h2, hM h3, h4, fun hw => (h5 hw).mono hE, g₁, d, g₂, h6, h7, h8, h9, h10, h11, h12,
      fun d hd => hP (h13 d hd), ⟨x, hE.sy _ _ h14, h15, fun h => hE.sy _ _ (h16 h)⟩, h17⟩
  | dfw r t l =>
    obtain ⟨h1, h3, h4, g₁, g₂, w, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
    simp only [SInv, hp, hb, hg, bud_congr hg, In]
    exact ⟨h1, hM h3, h4.imp id (Hi.mono hE), g₁, g₂, w, h6, h7, h8, h9, h10, h11, h12,
      fun u hu => (h13 u hu).imp (hE.sy _ _) id, h14⟩
  | home l =>
    obtain ⟨h1, h2⟩ := h
    simp only [SInv, hp, bud_congr hg]
    exact ⟨hO (fun h => Or.inl (h.mono hE)) h1, h2⟩
  | post P =>
    simp only [SInv, hp, hg]
    exact h.imp (hO fun h => Or.inl (h.mono hE)) id

end keep

/-- **The invariant** of EXPLORE and of the three steps of a phase. -/
structure Inv (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) : Prop where
  glob : Glob G home a
  own : ∀ j, Own G home a j
  st : ∀ j, SInv G home a j (a.st j) (a.loc j) (a.ent j) (a.mv j)

/-- The invariant after an event of the agent `i` follows from what it did itself. -/
theorem Inv.upd {G : MapGraph n} {home : Fin k → Fin n} {a : ACfg n k} (h : Inv G home a)
    (i : Fin k) (hE : Ext a (astep G home a i)) (hG : Glob G home (astep G home a i))
    (hO : Own G home (astep G home a i) i)
    (hS : SInv G home (astep G home a i) i ((astep G home a i).st i) ((astep G home a i).loc i)
      ((astep G home a i).ent i) ((astep G home a i).mv i)) : Inv G home (astep G home a i) := by
  refine ⟨hG, fun j => ?_, fun j => ?_⟩ <;> by_cases hj : j = i
  · subst hj; exact hO
  · obtain ⟨-, -, -, -, h5, h6, h7⟩ := astep_ne G home a hj
    exact (h.own j).mono hE h5 h6 h7
  · subst hj; exact hS
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := astep_ne G home a hj
    rw [h1, h2, h3, h4]
    exact (h.st j).mono hE h5 h6 h7

end MobilityMatters.Survey.MapConstruction.Capture
