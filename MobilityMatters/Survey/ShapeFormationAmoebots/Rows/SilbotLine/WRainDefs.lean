module

public import MobilityMatters.Assemble.Matter.Silbot
public import MobilityMatters.Survey.ShapeFormationAmoebots.Goal

@[expose] public section

/-!
# Algorithm WRain over the SILBOT engine: definitions and run geometry

Hub task #951 (shape-formation-amoebots / silbot-line), split piece 1.

[Navarra2023Line], Algorithm 1 WRain (PDF p. 6), Definition 6 (p. 5) with the enumeration of the
2-hop neighbourhood of Figure 2c (p. 4): in the particle's local frame `0 = E, 1 = NE, 2 = NW,
3 = W, 4 = SW, 5 = SE`, the positions `1, 2, 4, 5, 6` (the area `Upper`) are the nodes
`NW+NW, NW+NE, NW+W, NW, NE` (`far 2 2, far 2 1, far 2 3, near 2, near 1`), the positions
`13, 14, 15, 17, 18` (`Lower`) are `SW, SE, SE+E, SE+SW, SE+SE`
(`near 4, near 5, far 5 0, far 5 4, far 5 5`).  A node is *occupied* when a head is on it
(`Silbot.cell` reads `contracted` or `expanded`).  `Pointed` holds when an edge at the particle is
used (for a contracted particle: a neighbour is expanded toward it), `Near` when an empty
neighbour is pointed (an edge at it is used).

WRain: `if ¬Near then (if Pointed then expand E else if ¬Upper ∧ Lower then expand SE)`, else
stay.

The common frame of a run (`Framed r o`): every particle's local labels map to the global
directions as `o`'s do (`FullOrientation`, Navarra2023Line p. 4).

| statement | status |
|---|---|
| `wrain_cases` | PROVED |
| `run_geometry` | PROVED (`good_move`, `step_good`, `good_inv`) |
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-- A cell read as **occupied**: a head (contracted or expanded particle) is on it. -/
def Occ (c : Silbot.Cell) : Prop := c = .contracted ∨ c = .expanded

/-- `Near(v)`: an empty neighbour `u` of `v` is pointed (some edge at `u` is used). -/
def NearV (v : Silbot.View) : Prop := ∃ d, v.near d = .empty ∧ ∃ e, v.farEdge d e = true

/-- `Pointed(v)`: an edge at `v` is used (a neighbour is expanded toward `v`). -/
def PointedV (v : Silbot.View) : Prop := ∃ d, v.nearEdge d = true

/-- `Upper(v)`: positions `1, 2, 4, 5, 6` of Figure 2c. -/
def UpperV (v : Silbot.View) : Prop :=
  Occ (v.far 2 2) ∨ Occ (v.far 2 1) ∨ Occ (v.far 2 3) ∨ Occ (v.near 2) ∨ Occ (v.near 1)

/-- `Lower(v)`: positions `13, 14, 15, 17, 18` of Figure 2c. -/
def LowerV (v : Silbot.View) : Prop :=
  Occ (v.far 5 5) ∨ Occ (v.far 5 4) ∨ Occ (v.far 5 0) ∨ Occ (v.near 5) ∨ Occ (v.near 4)

/-- **Algorithm WRain** ([Navarra2023Line], Algorithm 1, p. 6) as a SILBOT program. -/
def wrain : Silbot.Program := fun v =>
  if NearV v then .stay
  else if PointedV v then .expand 0
  else if ¬ UpperV v ∧ LowerV v then .expand 5
  else .stay

/-- The admitted starts of `model_silbot_line` (`Silbot.model`'s `admits` with `lineReading`). -/
def Start (w : MatterInstance) : Prop :=
  0 < w.n ∧ ConnectedShape w.occupied ∧ Silbot.Valid w.init ∧
    Survey.LeaderElectionAmoebots.InitiallyContracted w.init

/-- The state of the run `r` of WRain on `w` at step `t`. -/
abbrev st (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : Silbot.State (Fin w.n) :=
  r.state wrain Silbot.lineReading.sensing w.init t

/-- The shapes of the run `r` of WRain on `w`. -/
abbrev shapes (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : Fin w.n → Silbot.Shape :=
  (st w r t).shape

/-- The run has the **common frame** `o`. -/
def Framed {n : ℕ} (r : Silbot.Run (Fin n)) (o : LocalOrientation) : Prop :=
  ∀ i, (r.orient i).toGlobal = o.toGlobal

/-- The frame's East. -/
def eDir (o : LocalOrientation) : Node := dirVec (o.toGlobal 0)

/-- The frame's South-East. -/
def seDir (o : LocalOrientation) : Node := dirVec (o.toGlobal 5)

/-- An expanded particle points to the frame's East or South-East. -/
def GoodDir (o : LocalOrientation) (s : Silbot.Shape) : Prop :=
  s.tail = none ∨ s.tail = some (s.head + eDir o) ∨ s.tail = some (s.head + seDir o)

/-- A pending decision is to stay or to go to the frame's East or South-East. -/
def GoodPending (o : LocalOrientation) (s : Silbot.Shape) : Option Silbot.Decision → Prop
  | none => True
  | some .stay => True
  | some (.toward x) => x = s.head + eDir o ∨ x = s.head + seDir o

/-- The extended adjacency: lattice neighbours, or the offset `±(E + SE)` of the frame
(position 15 of Figure 2c and its opposite). -/
def Rel21 (o : LocalOrientation) (x y : Node) : Prop :=
  lattice.Adj x y ∨ y = x + eDir o + seDir o ∨ x = y + eDir o + seDir o

/-- `S` is connected under `Rel21` (through nodes of `S`). -/
def Conn21 (o : LocalOrientation) (S : Set Node) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Rel21 o a b) x y

/-- **Quiescent**: every particle is contracted and WRain tells each to stay. -/
def Quiet {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape) : Prop :=
  (∀ i, (c i).contracted) ∧ ∀ i, wrain (Silbot.look Silbot.lineReading.sensing c i o) = .stay

/-- WRain only stays or expands toward its local East (`0`) or South-East (`5`). -/
theorem wrain_cases (v : Silbot.View) :
    wrain v = .stay ∨ wrain v = .expand 0 ∨ wrain v = .expand 5 := by
  unfold wrain
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-- A decision taken by WRain in a frame with the same global directions is good. -/
theorem good_resolve (o : LocalOrientation) (s : Silbot.Shape) (o' : LocalOrientation)
    (h : o'.toGlobal = o.toGlobal) (v : Silbot.View) :
    GoodPending o s (some (Silbot.resolve s o' (wrain v))) := by
  rcases wrain_cases v with h1 | h1 | h1 <;> rw [h1]
  · trivial
  · show s.neighbour o' 0 = s.head + eDir o ∨ s.neighbour o' 0 = s.head + seDir o
    left
    unfold Amp.neighbour eDir
    rw [h]
  · show s.neighbour o' 5 = s.head + eDir o ∨ s.neighbour o' 5 = s.head + seDir o
    right
    unfold Amp.neighbour seDir
    rw [h]

/-- A move keeps a good shape good and moves its head by nothing, East or South-East. -/
theorem good_move {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape) (j : Fin n)
    (a : Silbot.Decision) (hd : GoodDir o (c j)) (hp : GoodPending o (c j) (some a)) :
    GoodDir o (Silbot.moveShape c j a) ∧
      ((Silbot.moveShape c j a).head = (c j).head ∨
        (Silbot.moveShape c j a).head = (c j).head + eDir o ∨
        (Silbot.moveShape c j a).head = (c j).head + seDir o) := by
  rcases hd with ht | ht | ht
  · cases a with
    | stay =>
      have hm : Silbot.moveShape c j .stay = c j := by simp only [Silbot.moveShape, ht]
      rw [hm]
      exact ⟨Or.inl ht, Or.inl rfl⟩
    | toward x =>
      by_cases he : lattice.Adj (c j).head x ∧ ¬ Silbot.edgeOccupied c (c j).head x
      · rw [Silbot.expand_on_free_edge c j x ht he.1 he.2]
        rcases hp with hx | hx
        · subst hx
          exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        · subst hx
          exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
      · have hm : Silbot.moveShape c j (.toward x) = c j := by
          unfold Silbot.moveShape
          rw [ht]
          exact ite_eq_right he
        rw [hm]
        exact ⟨Or.inl ht, Or.inl rfl⟩
  · by_cases hb : Silbot.occupiedAt c ((c j).head + eDir o)
    · rw [Silbot.contract_blocked c j _ a ht hb]
      exact ⟨Or.inr (Or.inl ht), Or.inl rfl⟩
    · rw [Silbot.contract_forced c j _ a ht hb]
      exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · by_cases hb : Silbot.occupiedAt c ((c j).head + seDir o)
    · rw [Silbot.contract_blocked c j _ a ht hb]
      exact ⟨Or.inr (Or.inr ht), Or.inl rfl⟩
    · rw [Silbot.contract_forced c j _ a ht hb]
      exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩

/-- One step of WRain keeps every shape and decision good and moves heads by nothing, East or
South-East. -/
theorem step_good {n : ℕ} (o : LocalOrientation) (ors : Fin n → LocalOrientation)
    (hor : ∀ i, (ors i).toGlobal = o.toGlobal) (s : Silbot.State (Fin n))
    (e : Silbot.Event (Fin n))
    (h : ∀ i, GoodDir o (s.shape i) ∧ GoodPending o (s.shape i) (s.pending i)) (i : Fin n) :
    (GoodDir o ((s.step wrain Silbot.lineReading.sensing ors e).shape i) ∧
      GoodPending o ((s.step wrain Silbot.lineReading.sensing ors e).shape i)
        ((s.step wrain Silbot.lineReading.sensing ors e).pending i)) ∧
    (((s.step wrain Silbot.lineReading.sensing ors e).shape i).head = (s.shape i).head ∨
      ((s.step wrain Silbot.lineReading.sensing ors e).shape i).head = (s.shape i).head + eDir o ∨
      ((s.step wrain Silbot.lineReading.sensing ors e).shape i).head =
        (s.shape i).head + seDir o) := by
  cases e with
  | idle => exact ⟨h i, Or.inl rfl⟩
  | look j =>
    by_cases hp : s.pending j = none
    · simp only [Silbot.State.step]
      rw [ite_eq_left hp]
      dsimp only
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        exact ⟨⟨(h i).1, good_resolve o _ _ (hor i) _⟩, Or.inl rfl⟩
      · rw [Function.update_of_ne hij]
        exact ⟨h i, Or.inl rfl⟩
    · simp only [Silbot.State.step]
      rw [ite_eq_right hp]
      exact ⟨h i, Or.inl rfl⟩
  | move j =>
    rcases hpj : s.pending j with _ | a
    · simp only [Silbot.State.step, hpj]
      exact ⟨h i, by first | exact Or.inl rfl | exact Or.inl trivial⟩
    · simp only [Silbot.State.step, hpj]
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        obtain ⟨g1, g2⟩ := good_move o s.shape i a (h i).1 (by rw [← hpj]; exact (h i).2)
        exact ⟨⟨g1, trivial⟩, g2⟩
      · simp only [Function.update_of_ne hij]
        exact ⟨h i, by first | exact Or.inl rfl | exact Or.inl trivial⟩

/-- The good-shape invariant along a run of WRain from a contracted start. -/
theorem good_inv (w : MatterInstance)
    (hw : Survey.LeaderElectionAmoebots.InitiallyContracted w.init)
    (r : Silbot.Run (Fin w.n)) (o : LocalOrientation) (ho : Framed r o) (t : ℕ) :
    ∀ i, GoodDir o (shapes w r t i) ∧ GoodPending o (shapes w r t i) ((st w r t).pending i) := by
  induction t with
  | zero => exact fun i => ⟨Or.inl (hw i), trivial⟩
  | succ t ih => exact fun i => (step_good o r.orient ho (st w r t) (r.ev t) ih i).1

/-- **Run geometry**: in a run of WRain from a contracted start with a common frame, every
expanded particle points to the frame's East or South-East, every pending decision stays or goes
there, and a head moves in one step by nothing, the frame's East or its South-East. -/
theorem run_geometry (w : MatterInstance)
    (hw : Survey.LeaderElectionAmoebots.InitiallyContracted w.init)
    (r : Silbot.Run (Fin w.n)) (o : LocalOrientation) (ho : Framed r o) (t : ℕ) (i : Fin w.n) :
    GoodDir o (shapes w r t i) ∧ GoodPending o (shapes w r t i) ((st w r t).pending i) ∧
      ((shapes w r (t + 1) i).head = (shapes w r t i).head ∨
        (shapes w r (t + 1) i).head = (shapes w r t i).head + eDir o ∨
        (shapes w r (t + 1) i).head = (shapes w r t i).head + seDir o) :=
  ⟨(good_inv w hw r o ho t i).1, (good_inv w hw r o ho t i).2,
    (step_good o r.orient ho (st w r t) (r.ev t) (good_inv w hw r o ho t) i).2⟩

end

end MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain
