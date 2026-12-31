module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurnFrames

@[expose] public section

/-!
# Two colours and the exact goal: what the particles do before anybody leaves the start nodes

Hub task #7430 (continues #7421). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
`Walks P` (`TwoColourExact.lean`): a particle that sees nobody and no boundary expands. A *push*: a particle
expands toward a node on which a living particle stands. `Shy` (`TwoColourTurnAbout.lean`): a reached state, with
the particles that have not looked yet and the nodes on which nobody has stood. `AtHome P d σ ρ t u m`: some run
from the straight start along `d`, with rotations `σ`, `σ + 3` of the ends and `ρ` of the middle particle, leads to
ends of colour `u` and a middle particle of colour `m`, and nobody has left the start nodes. `endSees`, `midSees`:
the decisions of end 0 and of the middle particle there. "Solver" below: `P` solves every admitted world.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; not treated here |
| not in the source: while all are alive, somebody's next activation changes something | `twoColourTurnHome_frozen` | PROVED (CONDITIONAL: `P` is a solver; `Shy`; no decision pending). Every start, every number of colours; `P` need not be a walker |
| not in the source: at home the ends never both push | `twoColourTurnHome_never` | PROVED (CONDITIONAL: `Walks P`; solver; straight start; opposite frames of the ends). Every number of colours |
| not in the source: at home an end stays or goes to a free node; it never pushes | `twoColourTurnHome_end` | PROVED (CONDITIONAL: `Walks P`; solver; `AtHome`). For equal frames of end 0 and the middle particle it goes only if the colours differ |
| not in the source: at its first look at a straight start an end stays, in every frame | `twoColourTurnHome_first` | PROVED (CONDITIONAL: `Walks P`; solver). Every number of colours |
| not in the source: at home the middle particle stays or pushes | `twoColourTurnHome_mid` | PROVED (CONDITIONAL: `Walks P`; solver; `AtHome`) |
| not in the source: at home the ends and the middle particle are not all idle | `twoColourTurnHome_acts` | PROVED (CONDITIONAL: solver; `AtHome`) |
| not in the source: after a first recolouring by the middle particle, an end that goes to a free node goes to the same node in every frame | `twoColourTurnHome_target` | PROVED (CONDITIONAL: `Walks P`; solver; the first look of the middle particle in the frame `ρ` is to stay with colour `m`). Every number of colours |
| not in the source: item (1) of the task, case (a), split on the first look of the middle particle | `twoColourTurnHome_split` | PROVED (CONDITIONAL: `Walks P`; solver; `P.colours = 2`; the middle particle goes to a free node when it sees contracted ends of colour `u` on the row). *Idle* is excluded. *Recolour* is left only with one free node to which the ends go in every frame. *Push* is left |
| not in the source: items (1) and (2), what is left of case (1) of `twoColourFollow_left` | `twoColourTurnHome_turn` | PROVED (CONDITIONAL: `Walks P`; solver; `P.colours = 2`; straight start; the ends have opposite frames) |
| not in the source: item (1), the splits *recolour* and *push* are impossible | - | NOT PROVED and not refuted |
| not in the source: item (2), case (b), ends expanded toward the middle particle, is impossible | - | NOT PROVED and not refuted; `Pushed` lists what is known |
| not in the source: item (3), a walker that solves every admitted world never turns, in an arbitrary run | - | NOT PROVED and not refuted: it needs both cases |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that
solves every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as
Theorem 4 would have it.

## The argument

*Nothing happens.* If no activation changes a shape or a colour, the configuration is final. Nobody has seen the
hole, so it can be on two far nodes, and the output is the same.

*The ends push at home.* Both ends are then expanded toward the middle particle and have no say until it leaves. It
does not go to a free node (`twoColourTurnFrames_home`), and its own push fails because the edge is taken. Its view
does not show its own colour, so it recolours at most once. Then nothing happens. So an end never pushes at home, and
with `twoColourTurnFrames_start` its first look is to stay.

*Case (a).* The middle particle would go to a free node if it saw both ends with colour `u`, so this never occurs at
home. With two colours `u` is the only other colour, so no end recolours at its first look: the ends are idle, and
the middle particle must act. If it recolours, the ends may not be idle, may not take `u` and stay, and may not
push. So they go to a free node in every frame. The hole can be on it while the other end has not looked, so the
survivors are the same for all frames of the end that dies, and so is the node.

*Case (b).* The last look of the ends before the push was at the same row, contracted, with colours `v` and `m`
(`first_look`). No run at home leads to these colours, because the ends would push at home.

## The search (a guide, not a proof)

`fr.cpp` of #7421 with the decisions fixed by `gen.py` (ownscratch/lane3/7430), about 6 CPU-minutes, straight starts
in all frames, single activations. *First look of an end is a push*: contradictory. *Idle* split: contradictory for
both free targets up to a half-turn. *Push* split (4 cases) and *recolour* split (2 cases), with idle ends: neither a
table nor a contradiction within 60 seconds each.

Import closure: 53 files (budget 60).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout TwoColourTurnFrames

namespace TwoColourTurnHome

/-! ## A configuration in which nothing happens -/

/-- An activation of particle `i` changes neither its shape nor its colour. It stays, or its expansion fails. -/
def Motionless (P : Algo) (A : Area) (D : Config (P.extra + 1)) (i : Fin 3) (o : LocalOrientation) : Prop :=
  mvS D i (decision P A D i o).2 = D.shape i ∧ (decision P A D i o).1.getD (D.colour i) = D.colour i

section Frozen
variable {P : Algo} {A : Area} {b : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation}
  {D : Config (P.extra + 1)}

/-- If every particle is still, the configuration never changes. -/
theorem still_go (al : ∀ i, D.alive i = true) (hb : ∀ i, (D.shape i).head ≠ b)
    (h : ∀ i, Motionless P A D i (o i)) (e : ℕ → Silbot.Event (Fin 3)) (n : ℕ) :
    (go P ⟨A, b, st⟩ o e ⟨D, fun _ => none⟩ n).cfg = D := by
  suffices H : ∃ q : Fin 3 → Option (Decided (P.extra + 1)), go P ⟨A, b, st⟩ o e ⟨D, fun _ => none⟩ n = ⟨D, q⟩ ∧
      ∀ i, q i = none ∨ q i = some (decision P A D i (o i)) by
    obtain ⟨q, hq, -⟩ := H
    rw [hq]
  induction n with
  | zero => exact ⟨_, rfl, fun _ => Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨q, hq, hp⟩ := ih
    rw [go, hq]
    cases e n with
    | idle => exact ⟨q, rfl, hp⟩
    | look i =>
      rcases hp i with h0 | h0
      · refine ⟨_, look_at (al i) h0 rfl, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; exact Or.inr (Function.update_self _ _ _)
        · rw [Function.update_of_ne hj]; exact hp j
      · refine ⟨q, ?_, hp⟩
        simp only [stepS, h0]
        exact ite_eq_right fun h => nomatch h.2
    | move i =>
      rcases hp i with h0 | h0
      · refine ⟨q, ?_, hp⟩
        simp only [stepS, h0, ite_self]
      · refine ⟨Function.update q i none, ?_, fun j => ?_⟩
        · rw [move_at (al i) h0 (h i).1, (h i).2, decide_eq_true (hb i), ← al i]
          simp only [Function.update_eq_self]
        · by_cases hj : j = i
          · subst hj; exact Or.inl (Function.update_self _ _ _)
          · rw [Function.update_of_ne hj]; exact hp j

theorem mv_still {i : Fin 3} {p x : Node} (hi : D.shape i = ⟨p, none⟩) (h : Used D p x) :
    mvS D i (.toward x) = ⟨p, none⟩ := by
  unfold mvS
  rw [hi]
  exact ite_eq_right fun hc => hc.2 h

end Frozen

section Runs
variable {P : Algo} {A : Area} {b : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation} {J J' : Fin 3 → Prop}
  {F : Node → Prop} {D : Config (P.extra + 1)} {d : ZMod 6}

theorem shy_mono {w : World} {s : State (P.extra + 1)} (h : Shy P w o J F s) (hJ : ∀ i, J' i → J i) :
    Shy P w o J' F s := by
  induction h with
  | start h => exact .start h
  | step _ hl ha hc ih => exact ih.step hl (fun i hi => ha i (hJ i hi)) hc

/-- A particle looks and moves at once. -/
theorem shy_turn (h : Shy P ⟨A, b, st⟩ o J F ⟨D, fun _ => none⟩) {i : Fin 3} (hi : ¬ J i) (ha : D.alive i = true)
    {a : Decided (P.extra + 1)} (hd : decision P A D i (o i) = a) {T : Silbot.Shape} (hT : mvS D i a.2 = T)
    (hc : Clear A T.head ∧ ¬ F T.head) :
    Shy P ⟨A, b, st⟩ o J F ⟨⟨Function.update D.shape i T, Function.update D.colour i (a.1.getD (D.colour i)),
      Function.update D.alive i (decide (T.head ≠ b))⟩, fun _ => none⟩ := by
  have e := turn_at (P := P) (A := A) (b := b) (st := st) (o := o) ha hd hT
  have h1 : Shy P ⟨A, b, st⟩ o J F (stepS P ⟨A, b, st⟩ o ⟨D, fun _ => none⟩ (.look i)) := by
    refine h.step (fun _ _ => ⟨fun _ => rfl, nofun⟩) (fun j hj he => hi (by cases he; exact hj)) fun j => ?_
    rw [kept (by simp)]; exact h.clear j
  have h2 := h1.step (a := .move i) (fun x _ => ⟨nofun, fun he => by
      cases he
      rw [look_at ha rfl hd]
      simp⟩) (fun _ _ => nofun) fun j => by
    rw [e]
    by_cases hj : j = i
    · subst hj; simpa using hc
    · simpa only [Function.update_of_ne hj] using h.clear j
  rwa [e] at h2

/-- The middle particle acts and does not expand. -/
theorem shy_mid (hb : (0 : Node) ≠ b) {p : Node} {t : Option Node} {u m : Fin (P.extra + 1)}
    (h : Shy P ⟨A, b, st⟩ o J F ⟨bal p t u m, fun _ => none⟩) (hJ : ¬ J 1)
    (hm : mvS (bal p t u m) 1 (decision P A (bal p t u m) 1 (o 1)).2 = ⟨0, none⟩) :
    Shy P ⟨A, b, st⟩ o J F ⟨bal p t u ((decision P A (bal p t u m) 1 (o 1)).1.getD m), fun _ => none⟩ := by
  have := shy_turn h hJ rfl rfl hm (h.clear 1)
  convert this using 2
  simp only [bal, Config.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;>
    first | rfl | exact (decide_eq_true hb).symm

/-- The rotations `σ` and `σ + 3` of the ends, and `ρ` of the middle particle. -/
def frames (σ ρ : ZMod 6) : Fin 3 → LocalOrientation := ![⟨σ, false⟩, ⟨ρ, false⟩, ⟨σ + 3, false⟩]

theorem frames_ok (σ ρ : ZMod 6) : CommonChirality (frames σ ρ) := fun i => by
  obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl

theorem fit_home (d : ZMod 6) {t : Option Node} (ht : t = none ∨ t = some 0) : Fit (-dirVec d) t :=
  ⟨neg_ne_zero.2 (Fresh.dirVec_ne d), fun y hy => by
    rcases ht with rfl | rfl
    · exact nomatch hy
    · obtain rfl := Option.some.inj hy
      exact ⟨d, by simp⟩⟩

/-- The ends act together and do not leave their nodes. -/
theorem shy_ends (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) (j0 : ¬ J 0) (j2 : ¬ J 2)
    {u m : Fin (P.extra + 1)} (h : Shy P (ground 0 d) o J (Out d) ⟨bal (-dirVec d) none u m, fun _ => none⟩)
    {t : Option Node} (ht : t = none ∨ t = some 0)
    (hm : (decision P (wide 0) (bal (-dirVec d) none u m) 0 (o 0)).2 = t.elim .stay .toward) :
    Shy P (ground 0 d) o J (Out d) ⟨bal (-dirVec d) t
      ((decision P (wide 0) (bal (-dirVec d) none u m) 0 (o 0)).1.getD u) m, fun _ => none⟩ := by
  obtain ⟨p1, t1, u1, -, e1, hr⟩ := ends_round (P := P) (wide_turn 0) ho hopp (fit_home d (Or.inl rfl)) u m
  obtain rfl : p1 = -dirVec d := e1.elim id fun h => nomatch h
  have he : ends P (ground 0 d) o ⟨bal (-dirVec d) none u m, fun _ => none⟩ =
      ⟨bal (-dirVec d) t1 u1 m, fun _ => none⟩ := hr (line d) (0, 5) (line_ne d _ rfl).1 (line_ne d _ rfl).2
  have e2 : (⟨-dirVec d, t1⟩ : Silbot.Shape) = mvS (bal (-dirVec d) none u m) 0
      (decision P (wide 0) (bal (-dirVec d) none u m) 0 (o 0)).2 := by
    rw [← ends_zero (P := P) (o := o) (A := wide 0) (b := (0, 5)) (st := line d)]
    exact (congrArg (fun s : State (P.extra + 1) => s.cfg.shape 0) he).symm
  have e3 : u1 = (decision P (wide 0) (bal (-dirVec d) none u m) 0 (o 0)).1.getD u := by
    rw [← ends_colour (P := P) (o := o) (A := wide 0) (b := (0, 5)) (st := line d)]
    exact (congrArg (fun s : State (P.extra + 1) => s.cfg.colour 0) he).symm
  obtain rfl : t1 = t := by
    rw [hm] at e2
    rcases ht with rfl | rfl
    · exact congrArg (fun S : Silbot.Shape => S.tail) (e2.trans (mv_stay (p := -dirVec d) rfl))
    · refine congrArg (fun S : Silbot.Shape => S.tail) (e2.trans (mv_go (p := -dirVec d) rfl ⟨d, by simp⟩ ?_ ?_)) <;>
      · intro j _ h
        obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2
  rw [← e3, ← he]
  have c0 : Home d (⟨bal (-dirVec d) none u m, fun _ => none⟩ : State (P.extra + 1)) := bal_home _ _ _ _
  have c4 : Home d (ends P (ground 0 d) o ⟨bal (-dirVec d) none u m, fun _ => none⟩) := by
    rw [he]; exact bal_home _ _ _ _
  obtain ⟨c1, c2, c3⟩ := ends_home c0 c4
  have safe : ∀ {s : State (P.extra + 1)}, Home d s → ∀ i, Clear (ground 0 d).area (s.cfg.shape i).head ∧
      ¬ Out d (s.cfg.shape i).head := fun h i => by
    rw [h i]; exact ⟨wide_clear ((line_box d i).mono (by norm_num)), fun h => h i rfl⟩
  obtain ⟨l1, l2, l3, l4, -⟩ := ends_legal (P := P) (w := ground 0 d) (o := o)
    (s := ⟨bal (-dirVec d) none u m, fun _ => none⟩) fun _ _ => rfl
  exact (((h.step (a := .look 0) l1 (fun i hi he => j0 (by cases he; exact hi)) (safe c1)).step (a := .look 2) l2
    (fun i hi he => j2 (by cases he; exact hi)) (safe c2)).step (a := .move 0) l3 (by simp) (safe c3)).step
    (a := .move 2) l4 (by simp) (safe c4)

end Runs

/-! ## What the particles do while everybody is at home -/

/-- What end 0 decides in the frame `σ`, when all are contracted on the start nodes of the row along `d`, the other
end has colour `u` and the middle particle has colour `m`. No boundary is in range. -/
def endSees (P : Algo) (d σ : ZMod 6) (u m : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P Fresh.field (bal (-dirVec d) none u m) 0 ⟨σ, false⟩

/-- What the middle particle decides in the frame `ρ`, when it sees two contracted ends of colour `u` on the start
nodes of the row along `d`. No boundary is in range. It does not know its own colour, which is taken to be `0`. -/
def midSees (P : Algo) (d ρ : ZMod 6) (u : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P Fresh.field (bal (-dirVec d) none u 0) 1 ⟨ρ, false⟩

/-- **At home.** Some run from the straight start along `d`, with rotations `σ`, `σ + 3` of the ends and `ρ` of the
middle particle, leads to this: nobody has ever left the start nodes, the ends have colour `u` and the middle
particle has colour `m`, no decision is pending; all are contracted (`t = none`), or both ends are expanded toward
the middle particle (`t = some 0`). -/
def AtHome (P : Algo) (d σ ρ : ZMod 6) (t : Option Node) (u m : Fin (P.extra + 1)) : Prop :=
  Shy P (ground 0 d) (frames σ ρ) (fun _ => False) (Out d) ⟨bal (-dirVec d) t u m, fun _ => none⟩

section Sees
variable {P : Algo} {d σ ρ : ZMod 6} {t : Option Node} {u m : Fin (P.extra + 1)}

theorem field_near {x : Node} (h : Fresh.Box 1 x) : Clear Fresh.field x := by
  intro v hv
  simp only [Fresh.Box] at h hv
  simp only [Area.Has, Fresh.field, Prod.fst_add, Prod.snd_add]
  omega

theorem home_clear (d : ZMod 6) (i : Fin 3) : Clear (wide 0) (line d i) :=
  wide_clear ((line_box d i).mono (by norm_num))

theorem end_eq (P : Algo) (d σ : ZMod 6) (u m : Fin (P.extra + 1)) :
    decision P (wide 0) (bal (-dirVec d) none u m) 0 ⟨σ, false⟩ = endSees P d σ u m :=
  decision_clear P (home_clear d 0) (field_near (line_box d 0)) _

theorem mid_eq (P : Algo) (d ρ : ZMod 6) (u m : Fin (P.extra + 1)) :
    decision P (wide 0) (bal (-dirVec d) none u m) 1 ⟨ρ, false⟩ = midSees P d ρ u :=
  (mid_own P _ _ _ _ m 0 _).trans (decision_clear P (home_clear d 1) (field_near (line_box d 1)) _)

theorem ground_ok (d : ZMod 6) : (ground 0 d).Admitted := by
  refine wide_admitted 0 d (by norm_num [Fresh.Box]) fun i he => ?_
  have := line_box d i
  rw [he] at this
  norm_num [Fresh.Box] at this

theorem AtHome.start (P : Algo) (d σ ρ : ZMod 6) : AtHome P d σ ρ none 0 0 := by
  unfold AtHome
  rw [← initial_bal P (wide 0) (0, 5) d]
  exact .start fun i => ⟨home_clear d i, fun h => h i rfl⟩

/-- The middle particle acts at home and stays contracted. -/
theorem AtHome.mid (h : AtHome P d σ ρ none u m) (hd : (midSees P d ρ u).2 = .stay) :
    AtHome P d σ ρ none u ((midSees P d ρ u).1.getD m) := by
  have := shy_mid (show (0 : Node) ≠ (0, 5) by decide) h (fun h => h)
    (by rw [show frames σ ρ 1 = ⟨ρ, false⟩ from rfl, mid_eq, hd]; exact mv_stay rfl)
  rwa [show frames σ ρ 1 = ⟨ρ, false⟩ from rfl, mid_eq] at this

/-- The ends act at home; they stay contracted or expand toward the middle particle. -/
theorem AtHome.ends (h : AtHome P d σ ρ none u m) (ht : t = none ∨ t = some 0)
    (hd : (endSees P d σ u m).2 = t.elim .stay .toward) :
    AtHome P d σ ρ t ((endSees P d σ u m).1.getD u) m := by
  have := shy_ends (frames_ok σ ρ) rfl (fun h => h) (fun h => h) h ht
    (by rw [show frames σ ρ 0 = ⟨σ, false⟩ from rfl, end_eq]; exact hd)
  rwa [show frames σ ρ 0 = ⟨σ, false⟩ from rfl, end_eq] at this

end Sees

end TwoColourTurnHome

open TwoColourTurnHome

/-- **Somebody acts.** Let `P` solve every admitted world, with any number of colours; it need not be a walker. In
every run from every start, whenever all are alive, no decision is pending and nobody has seen the boundary, there
is a particle whose next activation changes its shape or its colour. Otherwise nothing would ever change, and the
hole could be on two nodes that nobody has visited. -/
theorem twoColourTurnHome_frozen (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {J : Fin 3 → Prop}
    {F : Node → Prop} {s : State (P.extra + 1)} (h : Shy P w o J F s) (al : ∀ i, s.cfg.alive i = true)
    (pe : ∀ i, s.pending i = none) : ∃ i, ¬ Motionless P w.area s.cfg i (o i) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, n1, n2, hm⟩ := h.moves
  obtain ⟨A, hA, -, big⟩ := room 0 (N + (N + 2) + 0 + 2)
  have hs : s = ⟨s.cfg, fun _ => none⟩ := by rw [← funext pe]
  have key : ∀ k : ℕ, 0 < k → k ≤ 2 → candidates P A s.cfg 0 (o 0) = {(((N + k : ℕ) : ℤ), (0 : ℤ))} := by
    intro k h0 h2
    have out : ∀ x : Node, Fresh.Box N x → x ≠ (((N + k : ℕ) : ℤ), (0 : ℤ)) := by
      rintro x hx rfl
      simp only [Fresh.Box] at hx
      push_cast at hx
      omega
    have hb : Fresh.Box (N + 2 : ℕ) (((N + k : ℕ) : ℤ), (0 : ℤ)) := by
      simp only [Fresh.Box]; push_cast; omega
    obtain ⟨a1, -, a3⟩ := world_ok (R := 0) hw hA hb n2 (fun i => out _ (n2 i)) big
    have hr := hm A _ o (fun _ _ => rfl) a3 (Or.inr ⟨al, Or.inr fun h => out _ h rfl⟩)
    obtain ⟨e, he⟩ := plays_exists (P := P) (w := ⟨A, (((N + k : ℕ) : ℤ), (0 : ℤ)), w.start⟩) (o := o) s
    obtain ⟨T, hT⟩ := hr.good (hS _ a1) ho e he.1 he.2
    have still : ∀ i, Motionless P A s.cfg i (o i) := fun i => by
      have := hcon i
      unfold Motionless at this ⊢
      rwa [decision_clear P (a3 _ (n1 i)) (h.clear i).1]
    have c := still_go (P := P) (A := A) (st := w.start) al (fun i => out _ (n1 i)) still e T
    rw [← hs] at c
    have := (hT T le_rfl).2 0 (by rw [c]; exact al 0)
    rwa [c] at this
  have := Finset.singleton_injective ((key 1 (by omega) (by omega)).symm.trans (key 2 (by omega) le_rfl))
  have := congrArg Prod.fst this
  simp only at this
  omega

/-- **At home the ends never both push.** Let `P` be a walker that solves every admitted world, with any number of
colours. In no run from the straight start along `d` with opposite frames of the ends are both ends expanded toward
the middle particle while nobody has left the start nodes. The middle particle could not go to a free node
(`twoColourTurnFrames_home`), its push would fail because the edge is taken, and so nothing would change. -/
theorem twoColourTurnHome_never (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d : ZMod 6} {w : World} (hw : w.Admitted) (hst : w.start = line d) {o : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) {J : Fin 3 → Prop} {u m : Fin (P.extra + 1)} :
    ¬ Shy P w o J (Out d) ⟨bal (-dirVec d) (some 0) u m, fun _ => none⟩ := by
  intro h
  obtain ⟨A, b, st⟩ := w
  obtain rfl : st = line d := hst
  have h := shy_mono (J' := fun _ => False) h (fun _ h => h.elim)
  have clr : Clear A 0 := (h.clear 1).1
  -- the middle particle stays where it is
  have stay : ∀ m', mvS (bal (-dirVec d) (some 0) u m') 1
      (decision P A (bal (-dirVec d) (some 0) u m') 1 (o 1)).2 = ⟨0, none⟩ := by
    intro m'
    cases hd : (decision P A (bal (-dirVec d) (some 0) u m') 1 (o 1)).2 with
    | stay => exact mv_stay rfl
    | toward x =>
      rw [oriented (ho 1)] at hd
      refine mv_still rfl ?_
      rcases twoColourTurnFrames_home P hW hS rfl ho hopp h (Or.inr rfl) (Or.inr rfl) clr hd with rfl | rfl
      · exact ⟨0, rfl, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨2, rfl, Or.inr ⟨neg_neg _, ?_⟩⟩
        change some (-(0 : Node)) = some 0
        rw [neg_zero]
  have h1 := shy_mid (hw.start_safe 1) h (fun h => h) (stay m)
  obtain ⟨i, hi⟩ := twoColourTurnHome_frozen P hS hw ho h1 (fun _ => rfl) (fun _ => rfl)
  apply hi
  generalize hm1 : (decision P A (bal (-dirVec d) (some 0) u m) 1 (o 1)).1.getD m = m1
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · refine ⟨mv_block (j := 1) rfl rfl rfl _, ?_⟩
    rw [committed (by simp [bal])]; rfl
  · refine ⟨stay m1, ?_⟩
    change (decision P A (bal (-dirVec d) (some 0) u m1) 1 (o 1)).1.getD m1 = m1
    rw [mid_own P _ _ _ _ m1 m, ← hm1]
    cases (decision P A (bal (-dirVec d) (some 0) u m) 1 (o 1)).1 <;> rfl
  · refine ⟨mv_block (j := 1) rfl rfl (neg_zero.symm) _, ?_⟩
    rw [committed (by simp [bal])]; rfl

/-- **The ends at home.** Let `P` be a walker that solves every admitted world, with any number of colours. As long
as nobody has left the start nodes, an end stays, or it goes to a free node outside the row; it never pushes the
middle particle. If the middle particle has the frame of this end, it goes only when the colours differ. -/
theorem twoColourTurnHome_end (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d σ ρ : ZMod 6} {u m : Fin (P.extra + 1)} (h : AtHome P d σ ρ none u m) :
    (endSees P d σ u m).2 = .stay ∨ ∃ y, (endSees P d σ u m).2 = .toward y ∧ Out d y ∧ (ρ = σ → m ≠ u) := by
  cases hd : (endSees P d σ u m).2 with
  | stay => exact Or.inl rfl
  | toward y =>
    refine Or.inr ⟨y, rfl, ?_⟩
    have y0 : y ≠ 0 := by
      rintro rfl
      exact twoColourTurnHome_never P hW hS (ground_ok d) rfl (frames_ok σ ρ) rfl (h.ends (Or.inr rfl) hd)
    obtain ⟨e, he⟩ : ∃ e, y = -dirVec d + dirVec e := toward_next hd
    rw [he] at y0
    obtain ⟨h1, h2⟩ := hop_new d e y0
    rw [← he] at h1 h2
    refine ⟨h1, ?_⟩
    rintro rfl
    exact (twoColourTurnAbout_hop P hW hS (ground_ok d) (frames_ok ρ ρ) h (i := 1) (j := 2) (k := 0) (by decide)
      (by decide) (by decide) (Or.inr rfl) (fun h => h) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
      ((congrArg Prod.snd (end_eq P d ρ u m)).trans hd) h1).resolve_right h2

/-- **The first look of an end.** Let `P` be a walker that solves every admitted world, with any number of colours.
At a straight start, in every frame, an end stays at its first look. It may recolour; it neither pushes the middle
particle nor goes to a free node. -/
theorem twoColourTurnHome_first (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (d σ : ZMod 6) : (endSees P d σ 0 0).2 = .stay :=
  (twoColourTurnHome_end P hW hS (AtHome.start P d σ σ)).resolve_right fun ⟨_, _, _, h⟩ => h rfl rfl

/-- **The middle particle at home** stays or pushes an end. -/
theorem twoColourTurnHome_mid (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d σ ρ : ZMod 6} {u m : Fin (P.extra + 1)} (h : AtHome P d σ ρ none u m) :
    (midSees P d ρ u).2 = .stay ∨ ∃ y, (midSees P d ρ u).2 = .toward y ∧ (y = -dirVec d ∨ y = dirVec d) := by
  cases hd : (midSees P d ρ u).2 with
  | stay => exact Or.inl rfl
  | toward y => exact Or.inr ⟨y, rfl, twoColourTurnFrames_home P hW hS rfl (frames_ok σ ρ) rfl h (Or.inl rfl)
      (Or.inr rfl) (field_near (line_box d 1)) hd⟩

/-- **At home somebody acts.** The ends and the middle particle are not both idle. -/
theorem twoColourTurnHome_acts (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d σ ρ : ZMod 6} {u m : Fin (P.extra + 1)} (h : AtHome P d σ ρ none u m) :
    ¬ (((endSees P d σ u m).2 = .stay ∧ (endSees P d σ u m).1.getD u = u) ∧
      (midSees P d ρ u).2 = .stay ∧ (midSees P d ρ u).1.getD m = m) := by
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  obtain ⟨i, hi⟩ := twoColourTurnHome_frozen P hS (ground_ok d) (frames_ok σ ρ) h (fun _ => rfl) (fun _ => rfl)
  apply hi
  have z0 := end_eq P d σ u m
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · change mvS _ 0 (decision P (wide 0) (bal (-dirVec d) none u m) 0 ⟨σ, false⟩).2 = _ ∧
      (decision P (wide 0) (bal (-dirVec d) none u m) 0 ⟨σ, false⟩).1.getD u = u
    rw [z0]
    exact ⟨by rw [h1]; exact mv_stay rfl, h2⟩
  · change mvS _ 1 (decision P (wide 0) (bal (-dirVec d) none u m) 1 ⟨ρ, false⟩).2 = _ ∧
      (decision P (wide 0) (bal (-dirVec d) none u m) 1 ⟨ρ, false⟩).1.getD m = m
    rw [mid_eq]
    exact ⟨by rw [h3]; exact mv_stay rfl, h4⟩
  · -- the other end is the image of this one
    have hf := bal_sound (fit_home d (Or.inl rfl)) u m
    have z2 := decision_twin (P := P) (g := halfTurn 0 0 2) (wide_turn 0) hf hf (bal_twin u m) (i := 0) rfl σ
    change mvS _ 2 (decision P (wide 0) (bal (-dirVec d) none u m) 2 ⟨σ + 3, false⟩).2 = _ ∧
      (decision P (wide 0) (bal (-dirVec d) none u m) 2 ⟨σ + 3, false⟩).1.getD u = u
    have e : decision P (wide 0) (bal (-dirVec d) none u m) 2 ⟨σ + 3, false⟩ =
      ((endSees P d σ u m).1, (halfTurn 0 0 2).de (endSees P d σ u m).2) := by rw [← z0]; exact z2
    rw [e, h1]
    exact ⟨mv_stay rfl, h2⟩

/-! ## The middle particle recolours first -/

/-- **All first hops lead to one node.** Let `P` be a walker that solves every admitted world, with any number of
colours. At its first look, in the frame `ρ`, the middle particle stays and takes the colour `m`. If an end then
goes to a free node, this node is the same for every frame of the end. The other end has not looked, so the
survivors are the same (`twoColourTurnAbout_same`). -/
theorem twoColourTurnHome_target (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d ρ : ZMod 6} {m : Fin (P.extra + 1)} (hm : (midSees P d ρ 0).2 = .stay)
    (hc : (midSees P d ρ 0).1.getD 0 = m) {σ σ' : ZMod 6} {y y' : Node}
    (hy : (endSees P d σ 0 m).2 = .toward y) (hy' : (endSees P d σ' 0 m).2 = .toward y') : y = y' := by
  have run : ∀ {σ y}, (endSees P d σ 0 m).2 = .toward y → (⟨wide 0, y, line d⟩ : World).Admitted ∧
      ∃ k, Shy P ⟨wide 0, y, line d⟩ (frames σ ρ) (fun i => i = 2) (fun _ => False)
        ⟨⟨![⟨y, none⟩, ⟨0, none⟩, ⟨- -dirVec d, none⟩], ![k, m, 0], ![false, true, true]⟩, fun _ => none⟩ := by
    intro σ y hy
    have off : Out d y := by
      have h := (AtHome.start P d σ ρ).mid hm
      rw [hc] at h
      rcases twoColourTurnHome_end P hW hS h with h | ⟨z, hz, hz', -⟩
      · rw [h] at hy; exact nomatch hy
      · rw [hz] at hy; cases hy; exact hz'
    obtain ⟨e, he⟩ : ∃ e, y = -dirVec d + dirVec e := toward_next hy
    have by2 : Fresh.Box 2 y := by
      rw [he]; exact (line_box d 0).add e
    refine ⟨wide_admitted 0 d (by2.mono (by norm_num)) off, ?_⟩
    have s0 : Shy P ⟨wide 0, y, line d⟩ (frames σ ρ) (fun i => i = 2) (fun _ => False)
        ⟨bal (-dirVec d) none 0 0, fun _ => none⟩ := by
      rw [← initial_bal P (wide 0) y d]
      exact .start fun i => ⟨home_clear d i, fun h => h⟩
    have s1 := shy_mid (off 1) s0 (by decide)
      (by rw [show frames σ ρ 1 = ⟨ρ, false⟩ from rfl, mid_eq, hm]; exact mv_stay rfl)
    rw [show frames σ ρ 1 = ⟨ρ, false⟩ from rfl, mid_eq, hc] at s1
    have hd : decision P (wide 0) (bal (-dirVec d) none 0 m) 0 (frames σ ρ 0) =
        ((endSees P d σ 0 m).1, .toward y) := (end_eq P d σ 0 m).trans (Prod.ext rfl hy)
    have s2 := shy_turn s1 (i := 0) (by decide) rfl hd (T := ⟨-dirVec d, some y⟩)
      (mv_go rfl ⟨e, he⟩ (fun j _ h => by
        obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) fun j _ h => by
        obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (s1.clear 0)
    have s3 := shy_turn s2 (i := 0) (by decide) (by simpa using show -dirVec d ≠ y from off 0) (a := (none, .stay)) (committed (by simp) _)
      (T := ⟨y, none⟩) (mv_in (p := -dirVec d) (by simp) (fun j _ => by
        obtain rfl | rfl | rfl := TwoColourTurn.three j
        · simpa using show -dirVec d ≠ y from off 0
        · exact off 1
        · change - -dirVec d ≠ y
          rw [neg_neg]; exact off 2) _) ⟨wide_clear by2, fun h => h⟩
    refine ⟨(endSees P d σ 0 m).1.getD 0, ?_⟩
    convert s3 using 2
    simp only [Config.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;> simp [bal]
  obtain ⟨w1, k, r1⟩ := run hy
  obtain ⟨w2, k', r2⟩ := run hy'
  exact (twoColourTurnAbout_same P hW hS w1 w2 (frames_ok σ ρ) (frames_ok σ' ρ) r1 r2 (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl).symm

namespace TwoColourTurnHome

/-- What a rule must do at the straight start along `d`, if its middle particle, in the frame `ρ`, goes to a free
node when it sees contracted ends of colour `u` on this row. -/
structure Turned (P : Algo) (d ρ : ZMod 6) (u : Fin (P.extra + 1)) : Prop where
  /-- Both ends have been recoloured. -/
  colour : u ≠ 0
  /-- At its first look an end is idle, in every frame. -/
  ends : ∀ σ, (endSees P d σ 0 0).2 = .stay ∧ (endSees P d σ 0 0).1.getD 0 = 0
  /-- At its first look the middle particle, in every frame, pushes an end or takes the colour `u` and stays. -/
  mid : ∀ ρ', (∃ y, (midSees P d ρ' 0).2 = .toward y ∧ (y = -dirVec d ∨ y = dirVec d)) ∨
    (midSees P d ρ' 0).2 = .stay ∧ (midSees P d ρ' 0).1.getD 0 = u
  /-- If it recolours in the frame `ρ`, the ends next go to a free node, the same for all their frames. -/
  hop : (midSees P d ρ 0).2 = .stay → ∃ y, Out d y ∧ ∀ σ, (endSees P d σ 0 u).2 = .toward y

/-- What the ends must do if they push from the row along `d`, with colour `u`, before the middle particle, of colour
`m`, leaves: `σ` is the frame of end 0, and `v` was the colour of the ends. -/
structure Pushed (P : Algo) (d σ : ZMod 6) (v m u : Fin (P.extra + 1)) : Prop where
  look : (endSees P d σ v m).2 = .toward 0 ∧ (endSees P d σ v m).1.getD v = u
  /-- No run in which nobody has left the start nodes of this row leads to these colours. -/
  away : ∀ ρ, ¬ AtHome P d σ ρ none v m
  /-- Somebody has been recoloured before the push. -/
  colour : v ≠ 0 ∨ m ≠ 0
  /-- If it was the middle particle, it never takes this colour and stays at its first look on this row. -/
  mid : v = 0 → ∀ ρ, ¬ ((midSees P d ρ 0).2 = .stay ∧ (midSees P d ρ 0).1.getD 0 = m)
  /-- If it was the ends, end 0 does not take this colour at its first look on this row. -/
  ends : m = 0 → (endSees P d σ 0 0).1.getD 0 ≠ v

theorem two_colours {P : Algo} (h2 : P.colours = 2) {x y : Fin (P.extra + 1)} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  have two : ∀ n : ℕ, n + 1 = 2 → ∀ x y : Fin (n + 1), x ≠ 0 → y ≠ 0 → x = y := by
    intro n hn x y hx hy
    have := Fin.val_ne_of_ne hx
    have := Fin.val_ne_of_ne hy
    simp only [Fin.val_zero] at *
    exact Fin.ext (by omega)
  exact two _ h2 _ _ hx hy

theorem pushed_from (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {d σ : ZMod 6}
    {v m u : Fin (P.extra + 1)} (h : (endSees P d σ v m).2 = .toward 0) (hu : (endSees P d σ v m).1.getD v = u) :
    Pushed P d σ v m u := by
  have away : ∀ ρ, ¬ AtHome P d σ ρ none v m := fun ρ hh =>
    twoColourTurnHome_never P hW hS (ground_ok d) rfl (frames_ok σ ρ) rfl (hh.ends (Or.inr rfl) h)
  refine ⟨⟨h, hu⟩, away, ?_, ?_, ?_⟩
  · by_contra hc
    obtain ⟨rfl, rfl⟩ : v = 0 ∧ m = 0 := by simpa only [not_or, not_not] using hc
    exact away 0 (AtHome.start P d σ 0)
  · rintro rfl ρ ⟨h1, h2⟩
    have := (AtHome.start P d σ ρ).mid h1
    rw [h2] at this
    exact away ρ this
  · rintro rfl hv
    have := (AtHome.start P d σ 0).ends (Or.inl rfl) (twoColourTurnHome_first P hW hS d σ)
    rw [hv] at this
    exact away 0 this

end TwoColourTurnHome

/-- **Case (a): the split on the first look of the middle particle, two colours.** Let `P` be a two-colour walker
that solves every admitted world. If the middle particle, in the frame `ρ`, goes to a free node when it sees
contracted ends of colour `u` on `-dirVec d` and `dirVec d`, then `Turned P d ρ u`: at the straight start along `d`
the middle particle is never idle at its first look. It pushes, or it recolours, and then (in the frame `ρ`) the ends
in all their frames go to one free node. -/
theorem twoColourTurnHome_split (P : Algo) (h2 : P.colours = 2) (hW : Walks P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {d ρ : ZMod 6} {u : Fin (P.extra + 1)} {x : Node}
    (hd : (midSees P d ρ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d) : Turned P d ρ u := by
  have no : ∀ {σ m}, ¬ AtHome P d σ ρ none u m := fun h => by
    rcases twoColourTurnHome_mid P hW hS h with h | ⟨y, h, h'⟩
    · rw [h] at hd; exact nomatch hd
    · rw [h] at hd; cases hd; exact h'.elim x1 x2
  have hu : u ≠ 0 := by rintro rfl; exact no (AtHome.start P d 0 ρ)
  have he : ∀ σ, (endSees P d σ 0 0).2 = .stay ∧ (endSees P d σ 0 0).1.getD 0 = 0 := fun σ => by
    have h1 := twoColourTurnHome_first P hW hS d σ
    refine ⟨h1, ?_⟩
    by_contra hc
    have := (AtHome.start P d σ ρ).ends (Or.inl rfl) h1
    rw [two_colours h2 hc hu] at this
    exact no this
  have hm : ∀ ρ', (∃ y, (midSees P d ρ' 0).2 = .toward y ∧ (y = -dirVec d ∨ y = dirVec d)) ∨
      (midSees P d ρ' 0).2 = .stay ∧ (midSees P d ρ' 0).1.getD 0 = u := fun ρ' => by
    rcases twoColourTurnHome_mid P hW hS (AtHome.start P d 0 ρ') with h | h
    · refine Or.inr ⟨h, two_colours h2 (fun hc => ?_) hu⟩
      exact twoColourTurnHome_acts P hS (AtHome.start P d 0 ρ') ⟨he 0, h, hc⟩
    · exact Or.inl h
  refine ⟨hu, he, hm, fun hs => ?_⟩
  have hc : (midSees P d ρ 0).1.getD 0 = u := by
    rcases hm ρ with ⟨y, h, -⟩ | h
    · rw [hs] at h; exact nomatch h
    · exact h.2
  have go : ∀ σ, ∃ y, (endSees P d σ 0 u).2 = .toward y ∧ Out d y := fun σ => by
    have hh := (AtHome.start P d σ ρ).mid hs
    rw [hc] at hh
    rcases twoColourTurnHome_end P hW hS hh with h | ⟨y, h, h', -⟩
    · exfalso
      by_cases h0 : (endSees P d σ 0 u).1.getD 0 = 0
      · refine twoColourTurnHome_acts P hS hh ⟨⟨h, h0⟩, hs, ?_⟩
        cases hk : (midSees P d ρ 0).1 with
        | none => rfl
        | some k => rw [hk] at hc; exact hc
      · have := hh.ends (Or.inl rfl) h
        rw [two_colours h2 h0 hu] at this
        exact no this
    · exact ⟨y, h, h'⟩
  obtain ⟨y, hy, hy'⟩ := go 0
  refine ⟨y, hy', fun σ => ?_⟩
  obtain ⟨z, hz, -⟩ := go σ
  rw [hz, twoColourTurnHome_target P hW hS hs hc hz hy]

/-! ## The first expansion of the middle particle, with the last look of the ends -/

namespace TwoColourTurnHome

section First
variable {P : Algo} {o : Fin 3 → LocalOrientation}

/-- `TwoColourFollow.first_expansion`, and if the ends push then, their last look was at the same row. -/
theorem first_look (hW : Walks P) (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3)
    (d : ZMod 6) (hS : ∀ b, b = (0, 5) ∨ b = (0, 6) → Solves .exact P ⟨wide 0, b, line d⟩) :
    ∃ n p t u m x, Fit p t ∧ (t = none ∨ t = some 0) ∧ play P o 0 d (10 * n + 8) = ⟨bal p t u m, fun _ => none⟩ ∧
      (∀ v ≤ 10 * n + 8, Calm (play P o 0 d v)) ∧ (decision P (wide 0) (bal p t u m) 1 (o 1)).2 = .toward x ∧
      (t = some 0 → ∃ v, (decision P (wide 0) (bal p none v m) 0 (o 0)).2 = .toward 0 ∧
        (decision P (wide 0) (bal p none v m) 0 (o 0)).1.getD v = u) := by
  classical
  obtain ⟨n0, p0, t0, u0, m0, x0, -, -, -, hgo, hcalm, hd⟩ := first_expansion hW ho hopp 0 d hS
  have ex : ∃ n, ∃ x, (decision P (wide 0) (settle P (ground 0 d) o (sig P (ground 0 d) o n)).cfg 1 (o 1)).2 =
      .toward x := by
    refine ⟨n0, x0, ?_⟩
    rw [← go_eight (go_sig (P := P) (w := ground 0 d) (o := o) n0), hgo]; exact hd
  obtain ⟨n, ⟨x, hx⟩, hmin⟩ : ∃ n, (∃ x, (decision P (wide 0) (settle P (ground 0 d) o (sig P (ground 0 d) o n)).cfg 1
      (o 1)).2 = .toward x) ∧ ∀ k < n, ¬ ∃ x, (decision P (wide 0) (settle P (ground 0 d) o
        (sig P (ground 0 d) o k)).cfg 1 (o 1)).2 = .toward x :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have hn : n ≤ n0 := by
    by_contra hc
    refine hmin n0 (by omega) ⟨x0, ?_⟩
    rw [← go_eight (go_sig (P := P) (w := ground 0 d) (o := o) n0), hgo]; exact hd
  have h0 : Clear (wide 0) 0 := wide_clear (by simp [Fresh.Box])
  have far : ∀ y, Fresh.Box 3 y → y ≠ ((0, 5) : Node) := by
    rintro y hy rfl
    norm_num [Fresh.Box] at hy
  have inv : ∀ k ≤ n, ∃ p t u m, Fit p t ∧ (t = none ∨ t = some 0) ∧ Fresh.Box 2 p ∧
      sig P (ground 0 d) o k = ⟨bal p t u m, fun _ => none⟩ ∧
      (t = some 0 → (decision P (wide 0) (bal p t u m) 1 (o 1)).2 = .stay) := by
    intro k
    induction k with
    | zero =>
      exact fun _ => ⟨-dirVec d, none, 0, 0, fit_home d (Or.inl rfl), Or.inl rfl,
        (line_box d 0).mono (by norm_num), initial_bal P _ _ d, nofun⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, t, u, m, hf, ht, hp, hs, -⟩ := ih (by omega)
      obtain ⟨p', t', u', hf', ht', -, hr⟩ := settle_round (P := P) (wide_turn 0) ho hopp hf ht hp u m
      have s8 : settle P (ground 0 d) o (sig P (ground 0 d) o k) = ⟨bal p' t' u' m, fun _ => none⟩ := by
        rw [hs]; exact (hr (line d) (0, 5) far).1
      have hst : (decision P (wide 0) (bal p' t' u' m) 1 (o 1)).2 = .stay := by
        have := hmin k (by omega)
        rw [s8] at this
        cases h : (decision P (wide 0) (bal p' t' u' m) 1 (o 1)).2 with
        | stay => rfl
        | toward x => exact absurd ⟨x, h⟩ this
      obtain ⟨c, hc⟩ : ∃ c, decision P (wide 0) (bal p' t' u' m) 1 (o 1) = (c, .stay) := ⟨_, Prod.ext rfl hst⟩
      refine ⟨p', t', u', c.getD m, hf', ht', mid_near hW ho h0 hst, ?_, fun _ => ?_⟩
      · rw [sig, s8]; exact mid_round hc (line d) (by decide)
      · rw [mid_own P _ _ _ _ _ m]; exact hst
  obtain ⟨p, t, u, m, hf, ht, hp, hs, hstay⟩ := inv n le_rfl
  obtain ⟨p', t', u', hf', ht', -, hr⟩ := settle_round (P := P) (wide_turn 0) ho hopp hf ht hp u m
  have s8 : settle P (ground 0 d) o ⟨bal p t u m, fun _ => none⟩ = ⟨bal p' t' u' m, fun _ => none⟩ :=
    (hr (line d) (0, 5) far).1
  rw [hs, s8] at hx
  refine ⟨n, p', t', u', m, x, hf', ht', ?_, fun v hv => hcalm v (by omega), hx, ?_⟩
  · rw [play, go_eight (go_sig n), hs, s8]
  rintro rfl
  -- the round of the ends
  obtain ⟨p1, t1, u1, f1, e1, hq⟩ := ends_round (P := P) (wide_turn 0) ho hopp hf u m
  obtain rfl : p1 = p := by
    refine e1.elim id fun h => ?_
    rcases ht with rfl | rfl
    · exact nomatch h
    · exact absurd (Option.some.inj h).symm f1.ne
  have hp3 : Fresh.Box 3 p1 := hp.mono (by norm_num)
  have he : ends P (ground 0 d) o ⟨bal p1 t u m, fun _ => none⟩ = ⟨bal p1 t1 u1 m, fun _ => none⟩ :=
    hq (line d) (0, 5) (far _ hp3) (far _ (Box_neg hp3))
  have e2 : (⟨p1, t1⟩ : Silbot.Shape) = mvS (bal p1 t u m) 0 (decision P (wide 0) (bal p1 t u m) 0 (o 0)).2 := by
    rw [← ends_zero (P := P) (o := o) (A := wide 0) (b := (0, 5)) (st := line d)]
    exact (congrArg (fun s : State (P.extra + 1) => s.cfg.shape 0) he).symm
  have e3 : u1 = (decision P (wide 0) (bal p1 t u m) 0 (o 0)).1.getD u := by
    rw [← ends_colour (P := P) (o := o) (A := wide 0) (b := (0, 5)) (st := line d)]
    exact (congrArg (fun s : State (P.extra + 1) => s.cfg.colour 0) he).symm
  have same : ∀ {a b : Node} {r s : Option Node} {i j : Fin (P.extra + 1)},
      (⟨bal a r i m, fun _ => none⟩ : State (P.extra + 1)) = ⟨bal b s j m, fun _ => none⟩ → a = b ∧ r = s ∧ i = j := by
    intro a b r s i j h
    have h1 := congrArg (fun s : State (P.extra + 1) => s.cfg.shape 0) h
    have h2 := congrArg (fun s : State (P.extra + 1) => s.cfg.colour 0) h
    exact ⟨congrArg (fun S : Silbot.Shape => S.head) h1, congrArg (fun S : Silbot.Shape => S.tail) h1, h2⟩
  by_cases hh : t1.getD 0 = 0
  swap
  · -- half-way: the ends are contracted after the second round
    exfalso
    obtain ⟨z, rfl⟩ : ∃ z, t1 = some z := by
      cases t1 with
      | none => exact absurd rfl hh
      | some z => exact ⟨z, rfl⟩
    have bz : Fresh.Box 3 z := by
      obtain ⟨e, rfl⟩ := f1.next z rfl
      exact hp.add e
    unfold settle at s8
    rw [he, ite_eq_left (by change decide ((some z).getD 0 ≠ 0) = true; simpa using hh)] at s8
    have := (ends_in (P := P) (A := wide 0) (b := (0, 5)) (st := line d) (o := o) f1 hh u1 m (far _ bz)
      (far _ (Box_neg bz))).symm.trans s8
    exact nomatch (same this).2.1
  unfold settle at s8
  rw [he, ite_eq_right (by change ¬ decide (t1.getD 0 ≠ 0) = true; simp [hh])] at s8
  obtain ⟨rfl, rfl, rfl⟩ := same s8
  rcases ht with rfl | rfl
  · refine ⟨u, ?_, e3.symm⟩
    cases hd : (decision P (wide 0) (bal p1 none u m) 0 (o 0)).2 with
    | stay =>
      rw [hd, mv_stay (p := p1) rfl] at e2
      exact nomatch congrArg (fun S : Silbot.Shape => S.tail) e2
    | toward y =>
      rw [hd] at e2
      rcases go_tail (C := bal p1 none u m) (i := 0) (p := p1) (x := y) rfl with h | h
      · rw [← e2] at h; rw [← Option.some.inj h]
      · rw [← e2] at h; exact nomatch h
  · -- they pushed before: the middle particle has seen this and stayed
    exfalso
    rw [committed (by simp [bal])] at e3
    obtain rfl : u1 = u := e3
    rw [hstay rfl] at hx
    exact nomatch hx

end First

end TwoColourTurnHome

/-- **What is left of the 60 degree turn, two colours.** Let `P` be a two-colour walker that solves every admitted
world. Take a straight start along `d` whose ends have opposite frames. In some admissible run the middle particle
expands; when it does so first, the ends are at `p` and `-p`, both of colour `u`, contracted (`q = none`) or expanded
toward it (`q = some 0`), it goes to `x`, and one of these holds:
* it is a push;
* the ends are not next to the middle particle;
* the ends are contracted on `-dirVec e` and `dirVec e`, and `Turned P e ρ u` for the frame `ρ` of the middle particle;
* the ends push from there, and `Pushed P e σ v m u` for the frame `σ` of end 0 and the colour `v` that the ends had
  before. -/
theorem twoColourTurnHome_turn (P : Algo) (h2 : P.colours = 2) (hW : Walks P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) (d : ZMod 6) {o : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) :
    ∃ w r t p x q u m, FirstMove P d o w r t p x ∧ states P w r t = ⟨bal p q u m, fun _ => none⟩ ∧
      ((x = p ∨ x = -p) ∨ (¬ ∃ e, p = dirVec e) ∨
        ∃ e, p = -dirVec e ∧ (q = none ∧ Turned P e (o 1).rot u ∨
          q = some 0 ∧ ∃ v, Pushed P e (o 0).rot v m u)) := by
  have adm : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → (⟨wide 0, b, line d⟩ : World).Admitted := by
    intro b hb
    refine wide_admitted 0 d (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i he => ?_
    have := line_box d i
    rw [he] at this
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at this
  obtain ⟨n, p, t, u, m, x, hf, ht, hgo, hcalm, hd, hl⟩ := first_look hW ho hopp d fun b hb => hS _ (adm b hb)
  have hst : ∀ v, states P (ground 0 d) ⟨sched P (ground 0 d) o, o⟩ v = play P o 0 d v := states_go _
  have hT := (hst (10 * n + 8)).trans hgo
  have F : FirstMove P d o (ground 0 d) ⟨sched P (ground 0 d) o, o⟩ (10 * n + 8) p x := by
    refine ⟨adm _ (Or.inl rfl), rfl, sched_plays.admissible ho, rfl, sched_at n 8 (by omega), fun i => ?_,
      fun v hv => ?_, ?_, ?_, ?_, hf.ne, ?_⟩
    · rw [hT]; exact ⟨rfl, rfl⟩
    · rw [hst]; exact (hcalm v hv).1
    · rintro y ⟨v, hv, j, rfl⟩
      rw [hst]; exact (hcalm v hv).2 j
    · rw [hT]; rfl
    · rw [hT]; rfl
    · rw [hT]; exact hd
  refine ⟨_, _, _, p, x, t, u, m, F, hT, ?_⟩
  by_cases push : x = p ∨ x = -p
  · exact Or.inl push
  by_cases ring : ∃ e, p = dirVec e
  swap
  · exact Or.inr (Or.inl ring)
  obtain ⟨e', he'⟩ := ring
  obtain ⟨e, rfl⟩ : ∃ e, p = -dirVec e := ⟨e' + 3, by rw [dirVec_add_three, neg_neg]; exact he'⟩
  obtain ⟨x1, x2⟩ := not_or.1 push
  rw [neg_neg] at x2
  refine Or.inr (Or.inr ⟨e, rfl, ?_⟩)
  rcases ht with rfl | rfl
  · rw [oriented (ho 1), mid_eq] at hd
    exact Or.inl ⟨rfl, twoColourTurnHome_split P h2 hW hS hd x1 x2⟩
  · obtain ⟨v, h1, h3⟩ := hl rfl
    rw [oriented (ho 0), end_eq] at h1 h3
    exact Or.inr ⟨rfl, v, pushed_from P hW hS h1 h3⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
