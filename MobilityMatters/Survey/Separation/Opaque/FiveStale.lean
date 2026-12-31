module

public import MobilityMatters.Survey.Separation.Opaque.RevisedFive

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: outdated codes of the leaders do not last (`StaleEnds5`)

Hub task #7095, for [Pyati2026Separation], Lemma 5, p. 21, a part of Theorem 1, pp. 17-23 (arXiv version 2510.22434; the
journal version was not read).  **The rule is our revised program, fifth revision (`RevisedFive.rule5By`, #7046).  It is not
the algorithm as printed.**  No survey row is booked.

`StaleEnds5 c` is the second of the three statements into which `FourStates` cuts Lemma 5: from the grid points, with ends of
one colour, within `c n` epochs the goal of Lemma 5 is reached, or a leader can be trusted (`Led5`), or there is no leader
(`Unled5`).  **It is true, with `c = 5`.**

| source | Lean name | status |
|---|---|---|
| Lemma 5, p. 21, second part, for our fifth revision | `staleEnds5`, `exists_staleEnds5` | PROVED: `StaleEnds5 5`, no hypothesis besides those inside: `Chooser χ` (not used), a run (`Stages.Run`, which contains distinct positions, a fair SSYNC schedule and every colour on two robots), and the start `Grid5` |
| the same for any rule | `staleEnds_circle` | PROVED, hypothesis: `OnCircle3 St` (on full semicircles the step is that of the third revision) |
| a stronger form: no leader, or no leader with a quiet code | `Loud5`, `loud_or_unled` | DEFINED; PROVED, hypothesis: `OnCircle3 St` |
| one robot, from the chart to the plane | `dest_chart` | PROVED for `revisedThree`, hypotheses: a palette, `Diam`, distinct robots, all on the semicircle, sign `1` or `-1`, a robot between the ends |
| one round | `round_next`, `grid_next` | PROVED for `revStep3`, hypotheses: the grid, ends of one colour, two colours, every colour twice, distinct robots, a leader (`round_next`) or a quiet leader (`grid_next`) |
| a robot that sees a leader | `follow_go`, `low_marks` | PROVED for `act3`, hypotheses: `Wd`, a frame `Fr`, ends of one colour; for `low_marks` one quiet leader, all sorted, a lowest robot, general position |
| the leaders, pp. 12-15 | `lead_cmd`, `lead_keep`, `lead_two`, `lead_one` | PROVED for `act3`, hypotheses: `Wd`, `Fr`, ends of one colour, and the case that each names |
| one quiet leader does not stay for three epochs | `Hist.one_false` | PROVED, hypotheses: `Hist`, no second leader |
| two leaders do not stay for `2 n + 7` epochs while one is quiet | `Hist.two_false` | PROVED, hypotheses: `Hist`, both are leaders all the time |
| both together | `Hist.false_of` | PROVED, hypothesis: `Hist` for `2 n + 10` epochs |
| the first and the third part of Lemma 5 | `LedEnds5`, `UnledDrops5` | not treated here (#7094, #7096) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

Suppose that in a stretch of `2 n + 10` epochs there is always a leader with a quiet code (`Hist`).  Then the state stays on the grid,
nobody becomes a leader, and everybody sees everybody.
* **One leader.**  Its code is quiet, so nobody obeys a command.  If somebody were not sorted, the next move of the leader
  would show a command or nothing.  So all are sorted.  Then a lowest robot is on a marked slot after one epoch, and this lasts,
  since a marked slot is below all plain ones of its sector.  So the leader leaves in the next epoch.
* **Two leaders.**  After one epoch both show only right commands (`Fit`).  After one more epoch all are sorted: otherwise both
  leaders have acted while somebody was not sorted, and neither is quiet.  Both facts last.  After a third epoch commands name only
  robots on marked slots (`OnMark`).  From then on a quiet leader stays quiet, and one that is not quiet clears one
  marked slot of its half in every two epochs (`two_drop`, `two_quiet`).  When both are quiet, each tells the other its number within an
  epoch, and in the next epoch one of them leaves.

**The three gaps of #7038** (other robots that move in the round of a wrong dive; the diver as the only marked robot; from a
dive in a run to the state `FourSectors.After`): **none is needed here**, since nobody dives while a leader is in sight
(`FourStates.jump_legit`, `act_lead_cases`).  Neither the choice `χ` nor the library's choice `chooseTwo` is used.

## Search before the proof (`ownscratch/lane2/t7095`; no proof)

* On the grid with ends of one colour a state is a list of halves, indices and codes, so the search is in **exact integers**.  For
  each start the whole graph over all fair schedules, up to the first state `Led5` or `Unled5`; starts with one or two leaders, with
  quiet, empty, right, wrong and outdated codes.  Most epochs: 3, 8, 10, 12 for 5, 6, 7, 8 robots (358371, 163274, 101349, 64303
  starts outside the goal); no cycle.  For the stronger goal of `loud_or_unled`: 7, 9, 11 for 5, 6, 7 robots.
* The moves agree with those of the program in the plane (1500 bits, not exact) in 42678 cases.
* Controls: two planted faults (a leader that waits for the marks of its half; lowest robots that do not mark) give cycles in 3640
  and 5350 starts.  The livelock of #7000 is found again for `rule3`, and not for `rule5`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveStale

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised (View)
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl refl_refl Diam unitOf ownSide_pm)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_refl)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour (OnCircle3)
open MobilityMatters.Survey.Separation.Opaque.FourStates (Goal5 Grid5 IsLead Honest5 Led5 Unled5 StaleEnds)

noncomputable section

open Classical

/-! ## One round, read in the chart -/

section Chart

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i : Fin n} {s : ℝ}

/-- **The numbers that all robots of a full semicircle read**: how many robots and colours there are, and the number of each
colour if the ends have one colour. -/
structure Nums (R : View m) (col : Fin n → Fin m) (a b : Fin n) : Prop where
  n : R.n = n
  k : R.k = (Finset.univ.image col).card
  rk : col a = col b → ∀ c, R.rank c = Codes.number col (col a) c

/-- The view of any robot is a frame of the common places. -/
theorem fr_sign {w : Fin n → ℝ × ℝ} (W : SemiWorld w col a b) {R : View m} (hR : Nums R col a b) {a' b' : Fin n}
    (hf : InFr s a b a' b') (hi : i ∈ body a b) : Fr R w col (body a b) a b (rv w col s i) s i := by
  have hs : s = 1 ∨ s = -1 := by rcases hf with h | h; exacts [Or.inl h.1, Or.inr h.1]
  exact ⟨hs, ⟨a', b', hf, rv_reads W hf hi⟩, (rv_n W hs i).trans hR.n.symm,
    (world_k W.toUnitWorld s i).trans hR.k.symm, fun hab c =>
    (Codes.rank_eq W.toUnitWorld hab hs (mem_body.1 hi).1 (mem_body.1 hi).2 c).trans (hR.rk hab c).symm⟩

/-- Such numbers exist: those of the view of any robot between the ends. -/
theorem nums_of {w : Fin n → ℝ × ℝ} (W : SemiWorld w col a b) (hi : i ∈ body a b) : Nums (rv w col 1 i) col a b :=
  ⟨rv_n W (Or.inl rfl) i, world_k W.toUnitWorld 1 i, fun hab c =>
    Codes.rank_eq W.toUnitWorld hab (Or.inl rfl) (mem_body.1 hi).1 (mem_body.1 hi).2 c⟩

theorem target_lower {u : ℝ × ℝ} (h : Target u) : ThreeGrid.Low u := by
  obtain ⟨e, he, r, h0, h1, rfl⟩ := h; exact polar_low he h0 h1


/-- **The destination of a robot between the ends** on a full semicircle, for both signs of the frame. -/
theorem dest_chart (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p) (W : SemiWorld (pl m p a b) col a b)
    (hC : ∀ i, OnC (unitOf p a b i)) (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b) : ∃ a' b', InFr s a b a' b' ∧
      ∃ g : Prop, g ∧ (act3 (rv (pl m p a b) col s i) g = .stay → Revised.destOf revisedThree col s p i = p i) ∧
        ∀ u, act3 (rv (pl m p a b) col s i) g = .go u → ThreeGrid.Low u ∧
          cp (numV n m) (p a) (p b) (Revised.destOf revisedThree col s p i) = refl s u := by
  have hsee : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j hij => Circle.sees ⟨a, b, H, hC⟩ hp hij
  obtain ⟨ia, ib⟩ := mem_body.1 hi
  obtain ⟨a', b', hf, H', hu, hch⟩ := frame (col := col) hm H hp hs
  have ia' : i ≠ a' := by rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> assumption
  have ib' : i ≠ b' := by rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> assumption
  have hq : Function.Injective fun j => Program.flip s (p j) := (Distinct.flip_injective hs).comp hp
  have hC' : ∀ j, OnC (unitOf (fun j => Program.flip s (p j)) a' b' j) := fun j => by
    rw [hu j]; exact (onC_frame hs _).2 (hC j)
  have e : Revised.destOf revisedThree col s p i = Program.flip s (rule3 (Program.flip s (p i))
      (InnerPoint.allOthers (fun j => Program.flip s (p j)) col i)) := by
    rw [← view_all hsee hs]; unfold Revised.destOf; rw [view_flip hs]; rfl
  have h' := rule3_circle (col := col) H' hC' ia' ib'
  rw [hch i] at h'
  rw [e, h']
  refine ⟨a', b', hf, Apart3 (Revised.viewIn (fun j => Program.flip s (p j)) a' b' col i), ?_, fun h => ?_, fun u h => ?_⟩
  · intro z hz hz'
    exfalso
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hz' (hC' i)
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ho
      exact hz' (hC' j)
  · rw [h]; exact flip_flip hs _
  have hR := rv_reads (s := s) W hf hi
  have hBc : (body a b).card < (rv (pl m p a b) col s i).I := by
    have h1 := (body a b).card_le_univ
    rw [Fintype.card_fin] at h1
    have h2 := rv_n W hs i
    have h3 : 0 < n := i.pos
    unfold View.I; rw [h2]
    nlinarith
  have hlow : ThreeGrid.Low u := by
    rcases hR.act_prot hm (fun j hj => W.below j (mem_body.1 hj).1 (mem_body.1 hj).2) hBc h with e | ⟨hT, -⟩
    · rw [e]; exact ⟨(onC_frame hs _).2 (W.onC i), W.below i ia ib⟩
    · exact target_lower hT
  refine ⟨hlow, ?_⟩
  rw [h]
  set D := Revised.viewIn (fun j => Program.flip s (p j)) a' b' col i with hD
  set x := perform3 D (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s (p i))
    ((InnerPoint.allOthers (fun j => Program.flip s (p j)) col i).image Prod.fst) (.go u) with hx
  have h1 : cp (numV n m) (Program.flip s (p a')) (Program.flip s (p b')) x = u := by
    rw [← cp_num (D := D) (by rw [hD, vin_n H' hq i, numV_n i.pos hm])]
    show bend (unwarp D) (Program.unit (Program.flip s (p a')) (Program.flip s (p b')) !₂[_, _]) = u
    rw [ThreeGrid.unit_put H'.radius_pos.ne']
    exact (ThreeGrid.low_warp hm hlow).2
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [Distinct.flip_id] at h1 ⊢
    rw [h1]; exact (InnerPoint.refl_one u).symm
  · have h2 := cp_flip (numV n m) (a := Program.flip (-1) (p b')) (b := Program.flip (-1) (p a'))
      (by simpa [Program.flip] using H.level) x
    rw [h1] at h2
    simpa only [flip_flip (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)] using h2

end Chart

/-! ## One round, in places only -/

section Round

variable {n m : ℕ} {R : View m} {w w' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b : Fin n}
  {σ : Set (Fin n)} {E : View m} {s : ℝ} {g : Prop} {i j l l' : Fin n} {u : ℝ × ℝ}

/-- **A round of the protocol** from the places `w` to the places `w'`: each active robot does what `act3` says in a frame of
its own.  A dive and a shift do not occur, since a leader is in sight. -/
def Rnd (R : View m) (w w' : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (a b : Fin n) (σ : Set (Fin n)) :
    Prop :=
  ∀ j ∈ B, (j ∉ σ → w' j = w j) ∧ (j ∈ σ → ∃ E s, ∃ g : Prop, Fr R w col B a b E s j ∧ g ∧
    ((act3 E g = .stay ∧ w' j = w j) ∨ ∃ u, act3 E g = .go u ∧ w' j = refl s u))

/-- With a leader on the grid, the protocol lets a robot stay or go to a place. -/
theorem act_lead_cases (W : Wd R w col B a b) (F : Fr R w col B a b E s i) (hl : l ∈ B) (hlA : R.Arc (w l)) (g : Prop) :
    act3 E g = .stay ∨ ∃ u, act3 E g = .go u := by
  rw [act3_grid W.hm (F.hk ▸ W.two) (F.gridOK W)]
  by_cases h1 : E.Arc E.me
  · rw [ite_eq_left h1]
    unfold lead3 leadTwo3 leadOne3
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩
  · have hli : l ≠ i := fun e => h1 (by rw [F.me, ← e]; exact F.arc.2 hlA)
    rw [ite_eq_right h1, ite_eq_left (F.arcs_ne.2 ⟨l, hl, hli, hlA⟩)]
    unfold follow3
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

/-- All robots of the semicircle that are no leaders are sorted. -/
def AllS (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) : Prop :=
  ∀ x ∈ B, ¬ R.Arc (w x) → R.Sorted (w x, col x)

/-- Robot `x` is no leader and is on a marked slot. -/
def Mk (R : View m) (w : Fin n → ℝ × ℝ) (x : Fin n) : Prop := ¬ R.Arc (w x) ∧ 0 < R.mark (R.idx (w x))

/-- Robot `j` obeys: it goes to the free grid point `t` of its half that a leader names. -/
def Told (R : View m) (w : Fin n → ℝ × ℝ) (B : Finset (Fin n)) (j : Fin n) (v : ℝ × ℝ) : Prop :=
  ∃ l ∈ B, R.Arc (w l) ∧ side (w l) = side (w j) ∧ ∃ t < R.M, R.code (w l) = R.mv (R.idx (w j)) t ∧ 1 ≤ t ∧ t < R.I ∧
    (∀ x ∈ B, x ≠ j → R.grid (side (w j)) t ≠ w x) ∧ v = R.grid (side (w j)) t

/-- Robot `j` is a lowest one and marks its slot with the number of the only leader. -/
def Marks (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (j : Fin n) (v : ℝ × ℝ) : Prop :=
  ∃ l ∈ B, R.Arc (w l) ∧ (∀ x ∈ B, R.Arc (w x) → x = l) ∧ R.Quiet (R.code (w l)) ∧ R.Slot (R.idx (w j)) ∧
    (∀ x ∈ B, x ≠ j → ¬ R.Arc (w x) → R.Sorted (w x, col x)) ∧ (∀ x ∈ B, ¬ R.Arc (w x) → (w j).2 ≤ (w x).2) ∧
    v = R.grid (side (w j)) (R.markSlot (R.sect (R.idx (w j))) (R.rank (col l)))

/-- The place that a view calls `grid (side ·) t`, in the common places. -/
theorem back_grid (F : Fr R w col B a b E s i) (j : Fin n) (t : ℕ) :
    refl s (E.grid (side (refl s (w j))) t) = R.grid (side (w j)) t := by
  rw [grid_num F.hn, side_refl F.hs, refl_grid, ← mul_assoc]
  have : s * s = 1 := by rcases F.hs with rfl | rfl <;> norm_num
  rw [this, one_mul]

/-- **What a robot does that sees a leader and is none.** -/
theorem follow_go (W : Wd R w col B a b) (hab : col a = col b) (F : Fr R w col B a b E s i)
    (hiA : ¬ R.Arc (w i)) (hl : l ∈ B) (hlA : R.Arc (w l)) (h : act3 E g = .go u) :
    Told R w B i (refl s u) ∨ Marks R w col B i (refl s u) := by
  have hli : l ≠ i := fun e => hiA (e ▸ hlA)
  have hA' : ¬ E.Arc E.me := by rw [F.me]; exact fun h => hiA (F.arc.1 h)
  have hne := F.arcs_ne.2 ⟨l, hl, hli, hlA⟩
  obtain ⟨a', b', -, H⟩ := F.rd
  rw [act3_grid W.hm (F.hk ▸ W.two) (F.gridOK W), ite_eq_right hA', ite_eq_left hne] at h
  have hS := F.ends.2 hab
  unfold follow3 at h
  split_ifs at h with c1 c2 c3 c4 c5 c6
  · obtain ⟨-, -, -, h1 | h1⟩ := Nat.find_spec c1
    · omega
    · exact absurd hS h1.1
  · obtain ⟨-, -, -, h1 | h1⟩ := Nat.find_spec c1
    · omega
    · exact absurd hS h1.1
  · injection h with h
    obtain ⟨-, ht, ⟨o, ho, o1, o2⟩, h1 | h1⟩ := Nat.find_spec c1
    swap
    · exact absurd hS h1.1
    obtain ⟨-, t1, t2, t3⟩ := h1
    obtain ⟨x, x1, x2, x3, rfl⟩ := F.arcs.1 ho
    rw [F.me] at o1 o2 t3 h
    rw [F.code, F.idx, mv_num F.hn] at o2
    refine Or.inl ⟨x, x1, x3, (F.side_eq x i).1 o1, _, M_num F.hn ▸ ht, o2, t1, I_num F.hn ▸ t2, fun y y1 y2 e => ?_, ?_⟩
    · exact t3 _ ((H.mem _).2 ⟨y, y1, y2, rfl⟩) ((F.grid_eq (j := i) (w y) _).2 e).symm
    · rw [← h]; exact back_grid F i _
  · injection h with h
    obtain ⟨o, ho, hv⟩ := Nat.find_spec c5
    obtain ⟨x, x1, x2, x3, rfl⟩ := F.arcs.1 ho
    obtain ⟨⟨hO, hMe, -, hL⟩, hc, hlow⟩ := c4
    rw [ite_eq_left (Or.inr ⟨_, ho⟩)] at hL
    have hq := hL.2.2.1 _ ho
    dsimp only at hq hv
    rw [F.code] at hq
    rw [F.me, ← hv, F.idx, F.sect, F.rk hab] at h
    refine Or.inr ⟨x, x1, x3, fun y y1 y2 => ?_, hq, ?_, fun y y1 y2 y3 => (F.othersOK W hab).1 hO y y1 y2 y3,
      fun y y1 y2 => ?_, ?_⟩
    · have h1 := F.arcs.2 ⟨y, y1, fun e : y = i => hiA (e ▸ y2), y2, rfl⟩
      exact H.inj y y1 x x1 (congrArg Prod.fst (Finset.card_le_one.1 hc.le _ h1 _ ho))
    · rcases hMe with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
      · exact absurd h1 hA'
      · rwa [F.me, F.idx, F.slot] at h1
      · exact absurd hL.2.1 h1
    · by_cases e : y = i
      · rw [e]
      · have := hlow _ (F.onW.2 ⟨y, y1, e, y2, rfl⟩); rwa [F.me] at this
    · rw [← h, back_grid F i]; unfold View.markSlot; rw [F.hn]

/-! ### The leaders, ends of one colour -/

/-- The first free slot of a sector is a plain slot of it. -/
theorem free_plain (hm : 0 < m) (hn : 2 ≤ E.n) (e : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) :
    E.Plain (E.freeSlot e j) ∧ E.sect (E.freeSlot e j) = j := by
  obtain ⟨t, t1, t2, t3, -⟩ := free_spec (E := E) hm hj hj' e
  obtain ⟨s1, s2, s3⟩ := slot_facts (E := E) hj hj' (t := t + 1) (by omega) (by omega)
  obtain ⟨r1, -, r3⟩ := slot_facts (E := E) hj hj' t1 (by omega)
  rw [t3]
  refine ⟨⟨r1, by omega, by rw [r3]; exact t2⟩, ?_⟩
  unfold View.sect
  have : ((j - 1) * (2 * E.n) + t - 1) / (2 * E.n) = j - 1 := by
    rw [show (j - 1) * (2 * E.n) + t - 1 = (t - 1) + (j - 1) * (2 * E.n) by omega, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega), zero_add]
  rw [this]; omega

/-- **What a command says**, ends of one colour. -/
theorem can_spec {v : Fin n → ℝ × ℝ} (H : Reads E v col B a b i) (hm : 0 < m) (hn : 2 ≤ E.n) (hS : E.SameEnds) {two : Prop}
    {e : ℝ} {k : ℕ} (h : CanCmd2 E two e k) : ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (v j) ∧ side (v j) = e ∧ E.idx (v j) = k ∧
      E.colAt (E.grid e k) = some (col j) ∧ ((∀ o ∈ E.onW, E.Sorted o) → ¬ E.Plain k) ∧
      ∃ t < E.M, task2 E e k = E.mv k t ∧ E.Plain t ∧ E.sect t = E.rank (col j) ∧ ∀ o ∈ E.rest, o.1 ≠ E.grid e t := by
  obtain ⟨k1, k2, he, -, h4⟩ := h
  obtain ⟨c, hc, ht⟩ := task2_same hS h4
  obtain ⟨j, j1, j2, j3, j4, rfl⟩ := H.colAt_some hc
  have hseen : (v j, col j) ∈ E.seen := rest_seen (H.mem_rest.2 ⟨j, j1, j2, j3, rfl⟩)
  have hr := rank_bounds hseen
  have hx : E.idx (v j) = k := by rw [j4]; exact idx_grid _ k1 k2
  obtain ⟨f1, f2⟩ := free_plain hm hn e hr.1 (hr.2.trans (k_le E))
  obtain ⟨-, -, -, -, f3⟩ := free_spec (E := E) hm hr.1 (hr.2.trans (k_le E)) e
  refine ⟨j, j1, j2, j3, by rw [j4]; exact side_grid he k2, hx, hc, fun hO hP => ?_, _,
    Reads.slot_lt_M hm hseen _, ht, f1, f2, f3⟩
  have h5 := (hO _ (H.mem_onW.2 ⟨j, j1, j2, j3, rfl⟩)).2
  dsimp only at h5; rw [hx] at h5
  unfold task2 at h4; rw [hc] at h4; simp only at h4
  rw [ite_eq_left ⟨hS, hO⟩, ite_eq_left ⟨hP, h5⟩] at h4
  exact lt_irrefl _ h4

/-- The code that `v` shows is a right command for robot `j`: a free plain slot `t` of its sector. -/
def Valid (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (v : ℝ × ℝ) (j : Fin n) (t : ℕ) :
    Prop :=
  ¬ R.Arc (w j) ∧ side (w j) = side v ∧ t < R.M ∧ R.code v = R.mv (R.idx (w j)) t ∧ R.Plain t ∧
    R.sect t = R.rank (col j) ∧ ∀ x ∈ B, R.grid (side (w j)) t ≠ w x

/-- What the signalling procedure shows: a right command, for a robot on a marked slot if all are sorted; or nothing, if
somebody is not sorted; or that all are sorted, and then it has no robot on a marked slot to command. -/
def CmdOut (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (l : Fin n) (v : ℝ × ℝ) : Prop :=
  R.Arc v ∧ ((∃ x ∈ B, x ≠ l ∧ R.Arc (w x)) → side v = side (w l)) ∧
    ((∃ j ∈ B, ∃ t, Valid R w col B v j t ∧ (AllS R w col B → ¬ R.Plain (R.idx (w j)))) ∨
      (R.code v = 0 ∧ ¬ AllS R w col B) ∨
      (R.code v = 1 ∧ AllS R w col B ∧ ∀ j ∈ B, Mk R w j →
        ¬ ((∃ x ∈ B, x ≠ l ∧ R.Arc (w x)) → side (w j) = side (w l))))

theorem cmd_same {v : Fin n → ℝ × ℝ} (H : Reads E v col B a b i) (hm : 0 < m) (hn : 2 ≤ E.n) (hS : E.SameEnds)
    (hA : E.Arc (v i)) (two : Prop) : E.Arc (cmd2 E two) ∧ (two → side (cmd2 E two) = ownSide (v i)) ∧
    ((∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (v j) ∧ side (v j) = side (cmd2 E two) ∧ ((∀ o ∈ E.onW, E.Sorted o) → ¬ E.Plain (E.idx (v j))) ∧
        ∃ t < E.M, E.code (cmd2 E two) = E.mv (E.idx (v j)) t ∧ E.Plain t ∧ E.sect t = E.rank (col j) ∧
          ∀ o ∈ E.rest, o.1 ≠ E.grid (side (v j)) t) ∨
      (E.code (cmd2 E two) = 0 ∧ ∃ o ∈ E.onW, ¬ E.Sorted o) ∨
      (E.code (cmd2 E two) = 1 ∧ (∀ o ∈ E.onW, E.Sorted o) ∧ ¬ ∃ k e, CanCmd2 E two e k)) := by
  have key : ∀ e k, CanCmd2 E two e k → E.Arc (E.codePt e (task2 E e k)) ∧ (two → side (E.codePt e (task2 E e k)) = ownSide (v i)) ∧
      ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (v j) ∧ side (v j) = side (E.codePt e (task2 E e k)) ∧
        ((∀ o ∈ E.onW, E.Sorted o) → ¬ E.Plain (E.idx (v j))) ∧
        ∃ t < E.M, E.code (E.codePt e (task2 E e k)) = E.mv (E.idx (v j)) t ∧ E.Plain t ∧ E.sect t = E.rank (col j) ∧
          ∀ o ∈ E.rest, o.1 ≠ E.grid (side (v j)) t := by
    intro e k h
    obtain ⟨j, j1, j2, j3, j4, j5, -, j7, t, t1, t2, t3, t4, t5⟩ := can_spec H hm hn hS h
    obtain ⟨-, k2, he, h3, -⟩ := h
    obtain ⟨c1, -, c3, c4⟩ := Reads.codePt_spec (E := E) hm he (g := task2 E e k) (by rw [t2]; exact mv_lt k2 t1)
    exact ⟨c1, fun h => by rw [c3, h3 h, H.me], j, j1, j2, j3, by rw [c3, j4], by rw [j5]; exact j7, t, t1,
      by rw [c4, t2, j5], t3, t4, by rw [j4]; exact t5⟩
  unfold cmd2
  split_ifs with h1 h2 h3 h4
  · obtain ⟨-, k, t, t1, hcode, hcan, hor⟩ := h1
    obtain ⟨j, j1, j2, j3, j4, j5, j6, j7, t', t1', t2, t3, t4, t5⟩ := can_spec H hm hn hS hcan
    rw [H.me] at *
    refine ⟨hA, fun h => (hcan.2.2.2.1 h).trans (by rw [H.me]), Or.inl ⟨j, j1, j2, j3, j4, by rw [j5]; exact j7, t, t1, by rw [j5]; exact hcode, ?_⟩⟩
    rw [j4]
    rcases hor with h | ⟨-, c, hc, h⟩
    · obtain ⟨-, rfl⟩ := mv_inj t1 t1' (hcode.symm.trans (h.trans t2))
      exact ⟨t3, t4, t5⟩
    · rw [j6] at hc; injection hc with hc; rw [hc]; exact h
  · obtain ⟨c1, c2, c3⟩ := key _ _ h3
    exact ⟨c1, c2, Or.inl c3⟩
  · obtain ⟨e, he⟩ := Nat.find_spec h2
    have e' : e = -ownSide E.me := by
      have h5 : e ≠ ownSide E.me := fun h => h3 (h ▸ he)
      rcases he.2.2.1 with h | h <;> rcases ownSide_pm E.me with h' | h' <;>
        first | exact absurd (h.trans h'.symm) h5 | (rw [h, h']; norm_num) | rw [h, h']
    rw [e'] at he
    obtain ⟨c1, c2, c3⟩ := key _ _ he
    exact ⟨c1, c2, Or.inl c3⟩
  · have h5 : E.Arc (E.nothing (ownSide E.me)) ∧ side (E.nothing (ownSide E.me)) = ownSide (v i) ∧
        E.code (E.nothing (ownSide E.me)) = 0 := by
      unfold View.nothing
      split_ifs with c1 c2
      · exact ⟨c1.1, by rw [c1.2.1, H.me], c1.2.2⟩
      all_goals
        obtain ⟨q1, q2, q3⟩ := lowPt_spec (D := E) hm (ownSide_pm E.me) _
        exact ⟨q1, by rw [q2, H.me], q3⟩
    exact ⟨h5.1, fun _ => h5.2.1, Or.inr (Or.inl ⟨h5.2.2, h4.resolve_left (not_not.2 hS)⟩)⟩
  · obtain ⟨c1, -, c3, c4⟩ := Reads.codePt_spec (E := E) hm (ownSide_pm E.me) (Reads.small_lt_G (E := E) (g := 1) (by omega))
    refine ⟨c1, fun _ => by rw [c3, H.me], Or.inr (Or.inr ⟨c4, fun o ho => ?_, h2⟩)⟩
    by_contra h; exact h4 (Or.inr ⟨o, ho, h⟩)

theorem plain_iff (F : Fr R w col B a b E s i) (x : ℕ) : E.Plain x ↔ R.Plain x := by
  unfold View.Plain View.off; rw [I_num F.hn, F.hn]

theorem mark_not_plain {x : ℕ} (h : 0 < R.mark x) : ¬ R.Plain x := fun h' => by
  unfold View.mark at h
  split_ifs at h with c
  · exact absurd h'.2.2 (not_le.2 c.2.2.1)
  · exact lt_irrefl _ h

theorem allS_iff (W : Wd R w col B a b) (hab : col a = col b) (F : Fr R w col B a b E s l) (hlA : R.Arc (w l)) :
    E.OthersOK ↔ AllS R w col B := by
  rw [F.othersOK W hab]
  exact ⟨fun h x x1 x2 => h x x1 (fun e => x2 (e ▸ hlA)) x2, fun h x x1 _ x2 => h x x1 x2⟩

theorem arc_side_pm (W : Wd R w col B a b) (hl : l ∈ B) (hlA : R.Arc (w l)) (h : ∃ x ∈ B, x ≠ l ∧ R.Arc (w x)) :
    side (w l) = 1 ∨ side (w l) = -1 := by
  obtain ⟨x, x1, x2, x3⟩ := h
  have h1 := W.grid.1 l hl x x1 x2.symm hlA x3
  exact InnerPoint.side_pm fun h0 => by
    have : side (w l) = 0 := by unfold side; rw [h0]; simp
    rw [this, zero_mul] at h1; norm_num at h1

theorem side_back (F : Fr R w col B a b E s i) (u : ℝ × ℝ) (z : ℝ × ℝ) : side u = side (refl s z) ↔ side (refl s u) = side z := by
  rw [side_refl F.hs, side_refl F.hs]
  rcases F.hs with rfl | rfl <;> constructor <;> intro h <;> linarith

theorem arc_back (F : Fr R w col B a b E s i) (u : ℝ × ℝ) : E.Arc u ↔ R.Arc (refl s u) := by
  rw [arc_refl F.hs, arc_num F.hn]

theorem code_back (F : Fr R w col B a b E s i) (u : ℝ × ℝ) : E.code u = R.code (refl s u) := by
  rw [code_refl F.hs, code_num F.hn]

/-- **A leader commands**, if somebody is not sorted, or if it is not quiet and somebody is on a marked slot. -/
theorem lead_cmd (W : Wd R w col B a b) (hn : 2 ≤ R.n) (hab : col a = col b) (F : Fr R w col B a b E s l)
    (hl : l ∈ B) (hlA : R.Arc (w l)) (h : ¬ AllS R w col B ∨ (¬ R.Quiet (R.code (w l)) ∧ ∃ x ∈ B, Mk R w x)) (g : Prop) :
    act3 E g = .go (cmd2 E E.arcs.Nonempty) ∧ CmdOut R w col B l (refl s (cmd2 E E.arcs.Nonempty)) := by
  have hS := F.ends.2 hab
  have hO := allS_iff W hab F hlA
  obtain ⟨a', b', -, H⟩ := F.rd
  have hon : (∀ o ∈ E.onW, E.Sorted o) ↔ AllS R w col B :=
    ⟨fun h => hO.1 ⟨F.gridOK W, hS, h, fun o ho => by rw [F.inner] at ho; exact absurd ho (Finset.notMem_empty _)⟩,
      fun h => (hO.2 h).2.2.1⟩
  constructor
  · rw [F.act_lead W hlA]
    unfold lead3
    rcases h with h | ⟨h1, x, hx, hxA, h2⟩
    · rw [ite_eq_right fun h' => h (hO.1 h'.2.2.1), ite_eq_right fun h' => h'.2 hS, ite_eq_right fun h' => h (hO.1 h')]
    · by_cases h : AllS R w col B
      · rw [ite_eq_left ⟨hS, by rw [F.me, F.code]; exact h1, hO.2 h, _,
          F.onW.2 ⟨x, hx, fun e => hxA (e ▸ hlA), hxA, rfl⟩, by rw [F.idx, F.mark]; exact h2⟩]
      · rw [ite_eq_right fun h' => h (hO.1 h'.2.2.1), ite_eq_right fun h' => h'.2 hS, ite_eq_right fun h' => h (hO.1 h')]
  obtain ⟨c1, c2, c3⟩ := cmd_same H W.hm (F.hn ▸ hn) hS (F.arc.2 hlA) E.arcs.Nonempty
  refine ⟨(arc_back F _).1 c1, fun h2 => ?_, ?_⟩
  · have h3 := arc_side_pm W hl hlA h2
    rw [← side_back F, c2 (F.arcs_ne.2 h2)]
    refine side_own ?_
    rw [side_refl F.hs]; rcases F.hs with rfl | rfl <;> rcases h3 with h | h <;> rw [h] <;> norm_num
  have hpl : ∀ {x : ℕ}, R.Plain x → 1 ≤ x ∧ x < R.I := fun h => ⟨h.1, by have := h.2.1; omega⟩
  rcases c3 with ⟨j, j1, j2, j3, j4, j5, t, t1, t2, t3, t4, t5⟩ | ⟨c3, o, ho, h4⟩ | ⟨c3, h4, h5⟩
  · have hP := (plain_iff F t).1 t3
    refine Or.inl ⟨j, j1, t, ⟨fun h => j3 (F.arc.2 h), ((side_back F _ (w j)).1 j4.symm).symm, M_num F.hn ▸ t1, ?_, hP, ?_,
      fun x hx e => ?_⟩, fun h h' => j5 (hon.2 h) ((plain_iff F _).2 (by rw [F.idx]; exact h'))⟩
    · rw [← code_back F, t2, F.idx, mv_num F.hn]
    · rw [← F.sect, t4, F.rk hab]
    · by_cases hxA : R.Arc (w x)
      · exact grid_ne_arc hxA (hpl hP).1 (hpl hP).2 e
      · exact t5 _ (H.mem_rest.2 ⟨x, hx, fun e' => hxA (e' ▸ hlA), fun h => hxA (F.arc.1 h), rfl⟩)
          ((F.grid_eq (w x) t).2 e).symm
  · exact Or.inr (Or.inl ⟨by rw [← code_back F]; exact c3, fun h => h4 (hon.2 h o ho)⟩)
  · refine Or.inr (Or.inr ⟨by rw [← code_back F]; exact c3, hon.1 h4, fun j hj hM hsd => h5 ?_⟩)
    have hx : 0 < R.idx (w j) := (W.grid.2 j hj).resolve_left hM.1
    have hjl : j ≠ l := fun e => hM.1 (e ▸ hlA)
    refine can_cmd H hj (by rw [F.idx]; exact hx) (fun h2 => ?_) (task2_marked H hj hjl (fun h => hM.1 (F.arc.1 h))
      (by rw [F.idx]; exact hx) (by rw [F.idx, plain_iff F]; exact mark_not_plain hM.2) hS h4)
    have h2 := F.arcs_ne.1 h2
    have h3 := arc_side_pm W hl hlA h2
    rw [(F.side_eq j l).2 (hsd h2)]
    refine (side_own ?_).symm
    rw [side_refl F.hs]; rcases F.hs with rfl | rfl <;> rcases h3 with h | h <;> rw [h] <;> norm_num

/-- **A leader keeps a right command** for a robot on a marked slot, if all are sorted. -/
theorem lead_keep (W : Wd R w col B a b) (hab : col a = col b) (F : Fr R w col B a b E s l)
    (hl : l ∈ B) (hlA : R.Arc (w l)) (hA : AllS R w col B) (h2 : ∃ x ∈ B, x ≠ l ∧ R.Arc (w x)) (hj : j ∈ B)
    (hM : Mk R w j) {t : ℕ} (hV : Valid R w col B (w l) j t) : refl s (cmd2 E E.arcs.Nonempty) = w l := by
  have hS := F.ends.2 hab
  have hO := (allS_iff W hab F hlA).2 hA
  obtain ⟨a', b', -, H⟩ := F.rd
  obtain ⟨-, v2, v3, v4, v5, v6, v7⟩ := hV
  have hx : 0 < R.idx (w j) := (W.grid.2 j hj).resolve_left hM.1
  have hjl : j ≠ l := fun e => hM.1 (e ▸ hlA)
  have hjA : ¬ E.Arc (refl s (w j)) := fun h => hM.1 (F.arc.1 h)
  have h3 := arc_side_pm W hl hlA h2
  have h4 : side (refl s (w l)) = 1 ∨ side (refl s (w l)) = -1 := by
    rw [side_refl F.hs]; rcases F.hs with rfl | rfl <;> rcases h3 with h | h <;> rw [h] <;> norm_num
  have hjs : side (refl s (w j)) = side (refl s (w l)) := (F.side_eq j l).2 v2
  have hpl := (H.place hj (by rw [F.idx]; exact hx)).2
  rw [F.idx, hjs] at hpl
  have hK : Keep2 E E.arcs.Nonempty := by
    refine ⟨by rw [F.me]; exact F.arc.2 hlA, R.idx (w j), t, M_num F.hn ▸ v3, by rw [F.me, F.code, v4, mv_num F.hn],
      ⟨hx, I_num F.hn ▸ (idx_spec hx).1, by rw [F.me]; exact h4, fun _ => by rw [F.me, side_own h4], ?_⟩,
      Or.inr ⟨hS, col j, ?_, (plain_iff F t).2 v5, by rw [F.sect, v6, F.rk hab], fun o ho => ?_⟩⟩
    · have := task2_marked H hj hjl hjA (by rw [F.idx]; exact hx) (by rw [F.idx, plain_iff F]; exact mark_not_plain hM.2)
        hS hO.2.2.1
      rw [F.idx, hjs] at this; rw [F.me]; exact this
    · rw [F.me, ← hpl]; exact H.colAt_eq hj hjl hjA
    · obtain ⟨x, x1, x2, x3, rfl⟩ := H.mem_rest.1 ho
      rw [F.me, ← hjs]
      exact fun e => v7 x x1 ((F.grid_eq (w x) t).1 e.symm)
  unfold cmd2
  rw [ite_eq_left hK, F.me, refl_refl F.hs]

/-- **One of two leaders, all others sorted**, if it is quiet or nobody is on a marked slot: it leaves for its sector if each
has told the other its number; otherwise it tells the number of the other. -/
theorem lead_two (W : Wd R w col B a b) (hab : col a = col b) (F : Fr R w col B a b E s l)
    (hl : l ∈ B) (hlA : R.Arc (w l)) (hl' : l' ∈ B) (hne : l' ≠ l) (hlA' : R.Arc (w l'))
    (hA : AllS R w col B) (hq : R.Quiet (R.code (w l)) ∨ ¬ ∃ x ∈ B, Mk R w x) (g : Prop) :
    ∃ u, act3 E g = .go u ∧ 1 ≤ R.rank (col l') ∧ R.rank (col l') ≤ R.k ∧
      ((∃ f, 1 ≤ f ∧ f < R.I ∧ refl s u = R.grid (side (w l)) f) ∨
        (¬ (2 ≤ R.code (w l') ∧ R.code (w l') ≤ 1 + R.k ∧ R.code (w l) = 1 + R.rank (col l')) ∧
          R.Arc (refl s u) ∧ side (refl s u) = side (w l) ∧ R.code (refl s u) = 1 + R.rank (col l'))) := by
  have hS := F.ends.2 hab
  have hO := (allS_iff W hab F hlA).2 hA
  have h3 := arc_side_pm W hl hlA ⟨l', hl', hne, hlA'⟩
  have hu : ∀ x ∈ B, x ≠ l → R.Arc (w x) → x = l' := fun z hz hzx hzA => by
    by_contra hzy
    exact no_three (W.grid.1 l hl l' hl' hne.symm hlA hlA') (W.grid.1 l hl z hz (Ne.symm hzx) hlA hzA)
      (W.grid.1 l' hl' z hz (Ne.symm hzy) hlA' hzA)
  have hne' : E.arcs.Nonempty := F.arcs_ne.2 ⟨l', hl', hne, hlA'⟩
  have hr := F.rank_le hl' hne
  have hkm := k_le E
  have hkn := k_lt_n (E := E)
  obtain ⟨a', b', -, H⟩ := F.rd
  have hex : ∃ o, o ∈ E.arcs := hne'
  have he : hex.choose = (refl s (w l'), col l') := by
    obtain ⟨x, x1, x2, x3, e⟩ := F.arcs.1 hex.choose_spec
    rw [e, hu x x1 x2 x3]
  have hsd : side (refl s (w l)) = 1 ∨ side (refl s (w l)) = -1 := by
    rw [side_refl F.hs]; rcases F.hs with rfl | rfl <;> rcases h3 with h | h <;> rw [h] <;> norm_num
  have hact : act3 E g = leadTwo3 E := by
    rw [F.act_lead W hlA]; unfold lead3
    rw [ite_eq_right, ite_eq_right fun h => h.2 hS, ite_eq_left hO, ite_eq_left hne']
    rintro ⟨-, c1, -, o, ho, c2⟩
    rw [F.me, F.code] at c1
    obtain ⟨x, x1, -, x3, rfl⟩ := F.onW.1 ho
    rw [F.idx, F.mark] at c2
    exact hq.elim c1 fun h => h ⟨x, x1, x3, c2⟩
  rw [hact]
  unfold leadTwo3
  rw [dite_eq_left hex, he, F.me]
  simp only [F.code]
  rw [← F.rk hab, ← F.hk]
  by_cases d : 2 ≤ R.code (w l') ∧ R.code (w l') ≤ 1 + E.k ∧ R.code (w l) = 1 + E.rank (col l')
  · rw [ite_eq_left d]
    refine ⟨_, rfl, hr.1, hr.2, Or.inl ?_⟩
    unfold View.leaveTo
    rw [F.me]
    split_ifs with d3
    · obtain ⟨f1, f2, -⟩ := H.free_target W.hm (side (refl s (w l))) (j := R.code (w l') - 1) (by omega) (by omega)
      exact ⟨_, f1, I_num F.hn ▸ f2, back_grid F l _⟩
    · obtain ⟨f1, f2, -⟩ := slot_facts (E := E) (j := R.code (w l') - 1) (t := E.n + E.rank (col l'))
        (by omega) (by omega) (by omega) (by omega)
      rw [← add_assoc] at f1 f2
      exact ⟨_, f1, I_num F.hn ▸ f2, back_grid F l _⟩
  · rw [ite_eq_right d]
    obtain ⟨c1, -, c3, c4⟩ := Reads.codePt_spec (E := E) W.hm hsd (Reads.small_lt_G (E := E) (g := 1 + E.rank (col l')) (by omega))
    exact ⟨_, rfl, hr.1, hr.2, Or.inr ⟨d, (arc_back F _).1 c1, (side_back F _ _).1 c3, by rw [← code_back F]; exact c4⟩⟩

/-- **The only leader, quiet, all others sorted**: it leaves if a lowest robot is on a marked slot, and stays otherwise. -/
theorem lead_one (W : Wd R w col B a b) (hab : col a = col b) (F : Fr R w col B a b E s l)
    (hlA : R.Arc (w l)) (hu : ∀ x ∈ B, R.Arc (w x) → x = l)
    (hA : AllS R w col B) (hq : R.Quiet (R.code (w l))) (g : Prop) :
    (∃ u, act3 E g = .go u ∧ ∃ f, 1 ≤ f ∧ f < R.I ∧ (refl s u).2 = (R.grid 1 f).2) ∨
      (act3 E g = .stay ∧ ¬ ∃ x ∈ B, Mk R w x ∧ ∀ y ∈ B, ¬ R.Arc (w y) → (w x).2 ≤ (w y).2) := by
  have hS := F.ends.2 hab
  have hO := (allS_iff W hab F hlA).2 hA
  have hne : ¬ E.arcs.Nonempty := fun h => by
    obtain ⟨x, x1, x2, x3⟩ := F.arcs_ne.1 h; exact x2 (hu x x1 x3)
  obtain ⟨j0, j1, j2⟩ := W.same hab l
  have hWne : E.onW.Nonempty := ⟨_, F.onW.2 ⟨j0, j1, j2, fun h => j2 (hu j0 j1 h), rfl⟩⟩
  have hq' : E.Quiet (E.code E.me) := by rw [F.me, F.code]; exact hq
  have hact : act3 E g = leadOne3 E := by
    rw [F.act_lead W hlA]; unfold lead3
    rw [ite_eq_right fun h => h.2.1 hq', ite_eq_right fun h => h.2 hS, ite_eq_left hO, ite_eq_right hne]
  rw [hact]
  unfold leadOne3
  rw [ite_eq_left ⟨hWne, hq'⟩]
  by_cases hv : ∃ v, Mark3 E v
  · rw [dite_eq_left hv]
    obtain ⟨v0, o, ho, -, hv'⟩ := Nat.find_spec hv
    have hmk := mark_bounds (E := E) (x := E.idx o.1) (by rw [hv']; exact v0)
    have hk := k_le E
    obtain ⟨a', b', -, H⟩ := F.rd
    obtain ⟨f1, f2, -⟩ := H.free_target W.hm (side E.me) (j := Nat.find hv) v0 (by omega)
    exact Or.inl ⟨_, rfl, _, f1, I_num F.hn ▸ f2, by
      simp only [InnerPoint.refl]; rw [grid_num F.hn, grid_snd, grid_snd]⟩
  · rw [dite_eq_right hv]
    refine Or.inr ⟨rfl, fun ⟨x, x1, x2, x3⟩ => hv ?_⟩
    refine ⟨_, by rw [F.idx, F.mark]; exact x2.2, _, F.onW.2 ⟨x, x1, fun e => x2.1 (e ▸ hlA), x2.1, rfl⟩, fun o ho => ?_, rfl⟩
    obtain ⟨y, y1, -, y3, rfl⟩ := F.onW.1 ho
    exact x3 y y1 y3

/-- **A lowest robot marks its slot** for the only leader, if this is quiet and all are sorted; if it stays, it is on a
marked slot already. -/
theorem low_marks (W : Wd R w col B a b) (hab : col a = col b) (F : Fr R w col B a b E s i) (hi : i ∈ B)
    (hiA : ¬ R.Arc (w i)) (hl : l ∈ B) (hlA : R.Arc (w l)) (hu : ∀ x ∈ B, R.Arc (w x) → x = l)
    (hA : AllS R w col B) (hq : R.Quiet (R.code (w l))) (hlow : ∀ y ∈ B, ¬ R.Arc (w y) → (w i).2 ≤ (w y).2)
    (hg : g) (h : act3 E g = .stay) : Mk R w i := by
  obtain ⟨a'', b'', -, H'⟩ := F.rd
  have hxl : i ≠ l := fun e => hiA (e ▸ hlA)
  have hx0 := (W.grid.2 i hi).resolve_left hiA
  have hsx := hA i hi hiA
  have hxA' : ¬ E.Arc E.me := by rw [F.me]; exact fun h => hiA (F.arc.1 h)
  have hla : (refl s (w l), col l) ∈ E.arcs := F.arcs.2 ⟨l, hl, hxl.symm, hlA, rfl⟩
  have harcs : ∀ o ∈ E.arcs, o = (refl s (w l), col l) := fun o ho => by
    obtain ⟨y, y1, -, y3, rfl⟩ := F.arcs.1 ho; rw [hu y y1 y3]
  rw [act3_grid W.hm (F.hk ▸ W.two) (F.gridOK W), ite_eq_right hxA', ite_eq_left ⟨_, hla⟩] at h
  have hT : ¬ ∃ t, E.Told2 t := by
    rintro ⟨t, -, -, ⟨o, ho, -, h2⟩, -⟩
    rw [harcs o ho, F.code] at h2
    have h3 := mv_ge (E := E) (E.idx E.me) t
    have h4 := hq.2
    omega
  have hon : ∀ o ∈ E.onW, E.me.2 ≤ o.1.2 := fun o ho => by
    obtain ⟨y, y1, -, y3, rfl⟩ := F.onW.1 ho
    rw [F.me]; exact hlow y y1 y3
  have hC : OnC E.me := by rw [F.me]; exact H'.onC i hi
  have hL : Legit3 E g := by
    refine ⟨(F.othersOK W hab).2 fun y y1 _ y3 => hA y y1 y3, Or.inr (Or.inl ⟨hC, ?_⟩), hg, ?_⟩
    · rw [F.me, F.idx, F.slot]; exact hsx.1
    · rw [ite_eq_left (Or.inr ⟨_, hla⟩)]
      refine ⟨F.inner, hC, fun o ho => ?_, Or.inr (Or.inr (Or.inr ⟨hC, hxA'⟩))⟩
      rw [harcs o ho, F.code]; exact hq
  have hv : ∃ v, ∃ o ∈ E.arcs, E.rank o.2 = v := ⟨_, _, hla, rfl⟩
  have hvv : Nat.find hv = E.rank (col l) := by
    obtain ⟨o, ho, h⟩ := Nat.find_spec hv; rw [← h, harcs o ho]
  have hr := F.rank_le hl hxl.symm
  unfold follow3 at h
  rw [dite_eq_right hT, ite_eq_left ⟨hL, Finset.card_eq_one.2 ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨hla, harcs⟩⟩,
    hon⟩, dite_eq_left hv, hvv] at h
  have hkn := k_lt_n (E := E)
  have hx1 : 0 < E.idx E.me := by rw [F.me, F.idx]; exact hx0
  obtain ⟨b1, b2⟩ := sect_bounds (idx_spec hx1).1
  obtain ⟨-, f2, f3⟩ := slot_facts (E := E) (t := E.n + E.rank (col l)) b1 b2 (by omega) (by omega)
  rw [← add_assoc] at f2 f3
  change E.markSlot (E.sect (E.idx E.me)) (E.rank (col l)) < _ at f2
  change E.off (E.markSlot (E.sect (E.idx E.me)) (E.rank (col l))) = _ at f3
  have hge : E.markSlot (E.sect (E.idx E.me)) (E.rank (col l)) ≤ E.idx E.me := by
    by_contra hlt
    split_ifs at h with c
    rcases c with c | ⟨o, ho, c⟩
    · exact hlt c.le
    · have h1 := hon o ho
      have h2 := grid_lt (D := E) W.hm (side E.me) (side E.me) (not_le.1 hlt) f2.le
      have h3 : E.me = E.grid (side E.me) (E.idx E.me) := by
        have := (H'.place hi (by rw [F.idx]; exact hx0)).2
        rw [← F.me] at this; exact this
      rw [← h3, ← c] at h2
      linarith
  have e1 : E.idx E.me = R.idx (w i) := by rw [F.me, F.idx]
  rw [e1] at hge
  have hoff : R.n < R.off (R.idx (w i)) := by
    unfold View.markSlot at hge
    rw [F.sect, F.hn] at hge
    unfold View.sect at hge
    unfold View.off
    have h5 := Nat.div_add_mod (R.idx (w i) - 1) (2 * R.n)
    rw [Nat.add_sub_cancel, mul_comm] at hge
    omega
  refine ⟨hiA, ?_⟩
  rcases hsx.1 with h | h
  · exact absurd h.2.2 (not_le.2 hoff)
  · exact h

/-! ### Slots, heights and marks -/

/-- Lower or equal heights are greater or equal indices, for robots that are no leaders. -/
theorem idx_le (W : Wd R w col B a b) {x y : Fin n} (hx : x ∈ B) (hxA : ¬ R.Arc (w x)) (hy : y ∈ B) (hyA : ¬ R.Arc (w y)) :
    (w x).2 ≤ (w y).2 ↔ R.idx (w y) ≤ R.idx (w x) := by
  obtain ⟨x1, x2⟩ := idx_spec ((W.grid.2 x hx).resolve_left hxA)
  obtain ⟨y1, y2⟩ := idx_spec ((W.grid.2 y hy).resolve_left hyA)
  rw [← grid_snd 1] at x2 y2
  constructor
  · intro h
    by_contra h'
    have := grid_lt (D := R) W.hm 1 1 (not_le.1 h') y1.le
    rw [← x2, ← y2] at this; linarith
  · intro h
    rcases h.lt_or_eq with h | h
    · have := grid_lt (D := R) W.hm 1 1 h x1.le
      rw [← x2, ← y2] at this; exact this.le
    · rw [x2, y2, h]

theorem sect_le {x y : ℕ} (h : x ≤ y) : R.sect x ≤ R.sect y :=
  Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right h 1))

/-- A place on the semicircle is given by its half and its index. -/
theorem same_slot (W : Wd R w col B a b) {x y : Fin n} (hx : x ∈ B) (hxA : ¬ R.Arc (w x)) (hy : y ∈ B)
    (hyA : ¬ R.Arc (w y)) (hs : side (w x) = side (w y)) (he : R.idx (w x) = R.idx (w y)) : x = y :=
  W.inj x hx y hy (place_eq (W.onC x hx) (W.onC y hy) hs
    (le_antisymm ((idx_le W hx hxA hy hyA).2 he.ge) ((idx_le W hy hyA hx hxA).2 he.le)))

/-- A robot that is no leader is on the grid point of its half and its index. -/
theorem at_grid (W : Wd R w col B a b) {x : Fin n} (hx : x ∈ B) (hxA : ¬ R.Arc (w x)) :
    w x = R.grid (side (w x)) (R.idx (w x)) := by
  have h1 := (W.grid.2 x hx).resolve_left hxA
  obtain ⟨h2, h3⟩ := idx_spec h1
  exact place_eq (W.onC x hx) (grid_onC (W.side_pm hx hxA) _) (side_grid (W.side_pm hx hxA) h2).symm
    (by rw [grid_snd]; exact h3)

/-- **Somebody marked is in the last sector that is used** if and only if a lowest robot is marked, all being sorted. -/
theorem low_marked_iff (W : Wd R w col B a b) (hA : AllS R w col B) :
    (∃ x ∈ B, Mk R w x ∧ ∀ y ∈ B, ¬ R.Arc (w y) → (w x).2 ≤ (w y).2) ↔
      ∃ x ∈ B, Mk R w x ∧ ∀ y ∈ B, ¬ R.Arc (w y) → R.rank (col y) ≤ R.rank (col x) := by
  constructor
  · rintro ⟨x, hx, hM, h⟩
    refine ⟨x, hx, hM, fun y hy hyA => ?_⟩
    rw [← (hA y hy hyA).2, ← (hA x hx hM.1).2]
    exact sect_le ((idx_le W hx hM.1 hy hyA).1 (h y hy hyA))
  · rintro ⟨x, hx, hM, h⟩
    obtain ⟨z, hz, hlow⟩ := Finset.exists_min_image (B.filter fun j => ¬ R.Arc (w j)) (fun j => (w j).2)
      ⟨x, Finset.mem_filter.2 ⟨hx, hM.1⟩⟩
    obtain ⟨hz, hzA⟩ := Finset.mem_filter.1 hz
    have hlow' : ∀ y ∈ B, ¬ R.Arc (w y) → (w z).2 ≤ (w y).2 := fun y h1 h2 => hlow y (Finset.mem_filter.2 ⟨h1, h2⟩)
    refine ⟨z, hz, ⟨hzA, ?_⟩, hlow'⟩
    have h1 := (idx_le W hz hzA hx hM.1).1 (hlow' x hx hM.1)
    have h2 := h z hz hzA
    rw [← (hA z hz hzA).2, ← (hA x hx hM.1).2] at h2
    have h3 : R.sect (R.idx (w x)) = R.sect (R.idx (w z)) := le_antisymm (sect_le h1) h2
    have h4 : R.n < R.off (R.idx (w x)) := by
      have := hM.2; unfold View.mark at this
      split_ifs at this with c
      · exact c.2.2.1
      · exact absurd this (lt_irrefl _)
    rcases (hA z hz hzA).1 with h5 | h5
    · exfalso
      have h6 := h5.2.2
      have h7 := Nat.div_add_mod (R.idx (w x) - 1) (2 * R.n)
      have h8 := Nat.div_add_mod (R.idx (w z) - 1) (2 * R.n)
      unfold View.sect at h3
      unfold View.off at h4 h6
      rw [Nat.succ_injective h3] at h7
      dsimp only at h6
      omega
    · exact h5

/-- The numbers that all share: at least two more robots than colours, and the numbers of the colours. -/
structure Few (R : View m) (col : Fin n → Fin m) (B : Finset (Fin n)) : Prop where
  few : R.k + 2 ≤ R.n
  rk : ∀ j ∈ B, 1 ≤ R.rank (col j) ∧ R.rank (col j) ≤ R.k

/-- Where a robot is that marked its slot. -/
theorem marks_spec (W : Wd R w col B a b) (hN : Few R col B) (hj : j ∈ B) (hjA : ¬ R.Arc (w j)) {v : ℝ × ℝ}
    (h : Marks R w col B j v) : ∃ f, 1 ≤ f ∧ f < R.I ∧ v = R.grid (side (w j)) f ∧ R.sect f = R.sect (R.idx (w j)) ∧
      0 < R.mark f := by
  obtain ⟨l, hl, -, -, -, -, -, -, hv⟩ := h
  have hr := hN.rk l hl
  have hf := hN.few
  obtain ⟨b1, b2⟩ := sect_bounds (idx_spec ((W.grid.2 j hj).resolve_left hjA)).1
  obtain ⟨f1, f2, f3⟩ := slot_facts (E := R) (t := R.n + R.rank (col l)) b1 b2 (by omega) (by omega)
  obtain ⟨-, g2, -⟩ := slot_facts (E := R) (t := R.n + R.rank (col l) + 1) b1 b2 (by omega) (by omega)
  refine ⟨_, by unfold View.markSlot; omega, by unfold View.markSlot; omega, hv, ?_, ?_⟩
  · unfold View.markSlot
    show (_ - 1) / (2 * R.n) + 1 = _
    rw [show (R.sect (R.idx (w j)) - 1) * (2 * R.n) + R.n + R.rank (col l) - 1 =
      (R.n + R.rank (col l) - 1) + (R.sect (R.idx (w j)) - 1) * (2 * R.n) by omega, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega)]
    omega
  · rw [← add_assoc] at f1 f2 f3
    unfold View.mark View.markSlot
    rw [f3, ite_eq_left ⟨f1, by omega, by omega, by omega⟩]; omega

/-- A lowest robot is on a marked slot. -/
def LowM (R : View m) (w : Fin n → ℝ × ℝ) (B : Finset (Fin n)) : Prop :=
  ∃ x ∈ B, Mk R w x ∧ ∀ y ∈ B, ¬ R.Arc (w y) → (w x).2 ≤ (w y).2

/-- **What the command of `l` names**: if it names a robot `j` of its half, at the index `x`, to go to `f`, then `P j x f`. -/
def Named (R : View m) (w : Fin n → ℝ × ℝ) (B : Finset (Fin n)) (l : Fin n) (P : Fin n → ℕ → ℕ → Prop) : Prop :=
  ∀ j ∈ B, ∀ f, ¬ R.Arc (w j) → side (w l) = side (w j) → f < R.M → R.code (w l) = R.mv (R.idx (w j)) f →
    P j (R.idx (w j)) f

/-- The command is right: it names a plain slot of the sector of the robot. -/
def Fit (R : View m) (col : Fin n → Fin m) (j : Fin n) (_ f : ℕ) : Prop := R.Plain f ∧ R.sect f = R.rank (col j)

/-- The robots on marked slots in the half of `l`. -/
def cnt (R : View m) (w : Fin n → ℝ × ℝ) (B : Finset (Fin n)) (l : Fin n) : ℕ :=
  (B.filter fun j => Mk R w j ∧ side (w j) = side (w l)).card

end Round

/-! ## The epochs -/

section Time

variable {n m : ℕ} {R : View m} {w : ℕ → Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b : Fin n}
  {σ : RoundSchedule (Fin n)} {t T r r0 r1 r2 r3 u v : ℕ} {i j l l' : Fin n}

/-- **A stretch of time in which a leader shows a quiet code in every configuration**, all robots being on the grid, ends of one
colour. -/
structure Hist (R : View m) (w : ℕ → Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (a b : Fin n)
    (σ : RoundSchedule (Fin n)) (t T : ℕ) : Prop where
  hab : col a = col b
  num : Few R col B
  wd : ∀ r, t ≤ r → r ≤ T → Wd R (w r) col B a b
  rnd : ∀ r, t ≤ r → r < T → Rnd R (w r) (w (r + 1)) col B a b (σ r)
  quiet : ∀ r, t ≤ r → r ≤ T → ∃ l ∈ B, R.Arc (w r l) ∧ R.Quiet (R.code (w r l))

namespace Hist

variable (h : Hist R w col B a b σ t T)
include h

/-- What a robot does that is no leader. -/
theorem follow (h1 : t ≤ r) (h2 : r < T) (hj : j ∈ B) (hjA : ¬ R.Arc (w r j)) : w (r + 1) j = w r j ∨
    (j ∈ σ r ∧ (Told R (w r) B j (w (r + 1) j) ∨ Marks R (w r) col B j (w (r + 1) j))) := by
  obtain ⟨l, hl, hlA, -⟩ := h.quiet r h1 h2.le
  obtain ⟨k1, k2⟩ := h.rnd r h1 h2 j hj
  by_cases hs : j ∈ σ r
  · obtain ⟨E, s, g, F, -, ⟨-, h3⟩ | ⟨u, h3, h4⟩⟩ := k2 hs
    · exact Or.inl h3
    · rw [h4]; exact Or.inr ⟨hs, follow_go (h.wd r h1 h2.le) h.hab F hjA hl hlA h3⟩
  · exact Or.inl (k1 hs)

/-- No leader is new, and every robot that is none keeps its half. -/
theorem no_new (h1 : t ≤ r) (h2 : r < T) (hj : j ∈ B) (hjA : ¬ R.Arc (w r j)) :
    ¬ R.Arc (w (r + 1) j) ∧ side (w (r + 1) j) = side (w r j) := by
  have W := h.wd r h1 h2.le
  have hsd := W.side_pm hj hjA
  have key : ∀ f, 1 ≤ f → f < R.I → w (r + 1) j = R.grid (side (w r j)) f →
      ¬ R.Arc (w (r + 1) j) ∧ side (w (r + 1) j) = side (w r j) := fun f f1 f2 e =>
    ⟨not_arc_grid f1 f2 (by rw [e, grid_snd, grid_snd]), by rw [e]; exact side_grid hsd f2⟩
  rcases h.follow h1 h2 hj hjA with e | ⟨-, ⟨-, -, -, -, f, -, -, f1, f2, -, e⟩ | hM⟩
  · rw [e]; exact ⟨hjA, rfl⟩
  · exact key f f1 f2 e
  · obtain ⟨f, f1, f2, e, -⟩ := marks_spec W h.num hj hjA hM
    exact key f f1 f2 e

theorem arc_back (h1 : t ≤ r) (h2 : r ≤ u) (h3 : u ≤ T) (hj : j ∈ B) (hA : R.Arc (w u j)) : R.Arc (w r j) := by
  induction u, h2 using Nat.le_induction with
  | base => exact hA
  | succ u hu ih => exact ih (by omega) (by_contra fun h4 => (h.no_new (h1.trans hu) (by omega) hj h4).1 hA)

/-! ### One leader -/

section One

variable (h0 : t ≤ r0) (hl : l ∈ B) (hu : ∀ x ∈ B, R.Arc (w r0 x) → x = l)
include h0 hl hu

theorem one_arc (h1 : r0 ≤ r) (h2 : r ≤ T) :
    R.Arc (w r l) ∧ R.Quiet (R.code (w r l)) ∧ ∀ x ∈ B, R.Arc (w r x) → x = l := by
  have hu' : ∀ x ∈ B, R.Arc (w r x) → x = l := fun x hx hA => hu x hx (h.arc_back h0 h1 h2 hx hA)
  obtain ⟨x, x1, x2, x3⟩ := h.quiet r (h0.trans h1) h2
  obtain rfl := hu' x x1 x2
  exact ⟨x2, x3, hu'⟩

/-- With one quiet leader nobody obeys. -/
theorem one_follow (h1 : r0 ≤ r) (h2 : r < T) (hj : j ∈ B) (hjl : j ≠ l) :
    w (r + 1) j = w r j ∨ Marks R (w r) col B j (w (r + 1) j) := by
  obtain ⟨k1, k2, k3⟩ := h.one_arc h0 hl hu h1 h2.le
  rcases h.follow (h0.trans h1) h2 hj fun hA => hjl (k3 j hj hA) with e | ⟨-, ⟨x, x1, x2, -, f, -, e, -⟩ | hM⟩
  · exact Or.inl e
  · rw [k3 x x1 x2] at e
    have := mv_ge (E := R) (R.idx (w r j)) f
    have := k2.2; omega
  · exact Or.inr hM

theorem one_sorted_back (h1 : r0 ≤ r) (h2 : r < T) (hA : AllS R (w (r + 1)) col B) : AllS R (w r) col B := by
  intro j hj hjA
  obtain ⟨k1, k2, k3⟩ := h.one_arc h0 hl hu h1 h2.le
  have h3 := hA j hj (h.no_new (h0.trans h1) h2 hj hjA).1
  rcases h.one_follow h0 hl hu h1 h2 hj fun e => hjA (e ▸ k1) with e | hM
  · rwa [e] at h3
  · obtain ⟨f, f1, f2, e, f3, -⟩ := marks_spec (h.wd r (h0.trans h1) h2.le) h.num hj hjA hM
    obtain ⟨-, -, -, -, -, h4, -⟩ := hM
    have h5 := h3.2
    dsimp only at h5
    rw [e, idx_grid _ f1 f2, f3] at h5
    exact ⟨h4, h5⟩

/-- All robots are sorted, if the leader acts once more. -/
theorem one_sorted (h1 : r0 ≤ r) (h2 : r ≤ u) (h3 : RoundEpoch σ u v) (h4 : v ≤ T) : AllS R (w r) col B := by
  obtain ⟨x, x1, x2, x3⟩ := h3.2 l
  have key : AllS R (w x) col B := by
    by_contra hA
    obtain ⟨E, s, g, F, -, h5⟩ := (h.rnd x (by omega) (by omega) l hl).2 x3
    obtain ⟨k1, -, -⟩ := h.one_arc h0 hl hu (r := x) (by omega) (by omega)
    obtain ⟨-, k2, -⟩ := h.one_arc h0 hl hu (r := x + 1) (by omega) (by omega)
    obtain ⟨h6, -, -, h7⟩ := lead_cmd (h.wd x (by omega) (by omega)) (by have := h.num.few; omega) h.hab F hl k1 (Or.inl hA) g
    rcases h5 with ⟨h5, -⟩ | ⟨z, h5, e⟩
    · rw [h6] at h5; cases h5
    · rw [h6] at h5; injection h5 with h5; subst h5
      rw [← e] at h7
      rcases h7 with ⟨j, -, f, ⟨-, -, -, h7, -⟩, -⟩ | ⟨h7, -⟩ | ⟨-, h7, -⟩
      · rw [h7] at k2; have := k2.2; have := mv_ge (E := R) (R.idx (w x j)) f; omega
      · rw [h7] at k2; exact absurd k2.1 (by norm_num)
      · exact hA h7
  have h5 : r ≤ x := h2.trans x1
  clear x1 x3
  induction x, h5 using Nat.le_induction with
  | base => exact key
  | succ x hx ih => exact ih (by omega) (h.one_sorted_back h0 hl hu (by omega) (by omega) key)

/-- Once a lowest robot is marked, this lasts; and it is so after a robot has marked its slot. -/
theorem one_low (h1 : r0 ≤ r) (h2 : r < T) (hA : AllS R (w r) col B) (hA' : AllS R (w (r + 1)) col B)
    (hM : LowM R (w r) B ∨ ∃ j ∈ B, j ≠ l ∧ Marks R (w r) col B j (w (r + 1) j)) : LowM R (w (r + 1)) B := by
  have W := h.wd r (h0.trans h1) h2.le
  obtain ⟨k1, k2, k3⟩ := h.one_arc h0 hl hu h1 h2.le
  obtain ⟨k1', -, -⟩ := h.one_arc h0 hl hu (r := r + 1) (by omega) (by omega)
  have back : ∀ y ∈ B, ¬ R.Arc (w (r + 1) y) → ¬ R.Arc (w r y) := fun y y1 y2 y3 => y2 (k3 y y1 y3 ▸ k1')
  have new : ∀ j ∈ B, ¬ R.Arc (w r j) → Marks R (w r) col B j (w (r + 1) j) → Mk R (w (r + 1)) j := fun j hj hjA hM => by
    obtain ⟨f, f1, f2, e, -, f3⟩ := marks_spec W h.num hj hjA hM
    exact ⟨(h.no_new (h0.trans h1) h2 hj hjA).1, by rw [e, idx_grid _ f1 f2]; exact f3⟩
  refine (low_marked_iff (h.wd (r + 1) (by omega) (by omega)) hA').2 ?_
  rcases hM with hM | ⟨j, hj, hjl, hM⟩
  · obtain ⟨x, hx, hxM, hmax⟩ := (low_marked_iff W hA).1 hM
    refine ⟨x, hx, ?_, fun y y1 y2 => hmax y y1 (back y y1 y2)⟩
    rcases h.one_follow h0 hl hu h1 h2 hx fun e => hxM.1 (e ▸ k1) with e | hM
    · unfold Mk; rw [e]; exact hxM
    · exact new x hx hxM.1 hM
  · have hjA : ¬ R.Arc (w r j) := fun h => hjl (k3 j hj h)
    refine ⟨j, hj, new j hj hjA hM, fun y y1 y2 => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, hlow, -⟩ := hM
    have h3 := back y y1 y2
    rw [← (hA y y1 h3).2, ← (hA j hj hjA).2]
    exact sect_le ((idx_le W hj hjA y1 h3).1 (hlow y y1 h3))

/-- **One leader cannot stay a leader with a quiet code for three epochs.** -/
theorem one_false (e1 : RoundEpoch σ r0 r1) (e2 : RoundEpoch σ r1 r2) (e3 : RoundEpoch σ r2 r3) (h3 : r3 ≤ T) : False := by
  have l1 := e1.1
  have l2 := e2.1
  have l3 := e3.1
  have hA : ∀ r, r0 ≤ r → r ≤ r2 → AllS R (w r) col B := fun r k1 k2 => h.one_sorted h0 hl hu k1 k2 e3 h3
  -- the leader does not act while a lowest robot is marked
  have hlead : ∀ r, r0 ≤ r → r < r2 → l ∈ σ r → ¬ LowM R (w r) B := by
    intro r k1 k2 k3 hM
    obtain ⟨c1, c2, c3⟩ := h.one_arc h0 hl hu k1 (by omega : r ≤ T)
    obtain ⟨c1', -, -⟩ := h.one_arc h0 hl hu (r := r + 1) (by omega) (by omega)
    obtain ⟨E, s, g, F, -, h5⟩ := (h.rnd r (by omega) (by omega) l hl).2 k3
    rcases lead_one (h.wd r (by omega) (by omega)) h.hab F c1 c3 (hA r k1 k2.le) c2 g with ⟨z, h6, f, f1, f2, h7⟩ | ⟨-, h6⟩
    · rcases h5 with ⟨h5, -⟩ | ⟨z', h5, e⟩
      · rw [h6] at h5; cases h5
      · rw [h6] at h5; injection h5 with h5; subst h5
        exact not_arc_grid f1 f2 (by rw [e]; exact h7) c1'
    · exact h6 hM
  have hkeep : ∀ r u, r0 ≤ r → r ≤ u → u ≤ r2 → LowM R (w r) B → LowM R (w u) B := by
    intro r u k1 k2 k3 hM
    induction u, k2 using Nat.le_induction with
    | base => exact hM
    | succ u hu' ih =>
      exact h.one_low h0 hl hu (by omega) (by omega) (hA u (by omega) (by omega)) (hA _ (by omega) k3) (Or.inl (ih (by omega)))
  have hlow : LowM R (w r1) B := by
    by_contra hno
    have hno' : ∀ r, r0 ≤ r → r ≤ r1 → ¬ LowM R (w r) B := fun r k1 k2 hM => hno (hkeep r r1 k1 k2 l2 hM)
    have hst : ∀ r, r0 ≤ r → r < r1 → ∀ j ∈ B, j ≠ l → w (r + 1) j = w r j := fun r k1 k2 j hj hjl =>
      (h.one_follow h0 hl hu k1 (by omega) hj hjl).resolve_right fun hM => hno' (r + 1) (by omega) (by omega)
        (h.one_low h0 hl hu k1 (by omega) (hA r k1 (by omega)) (hA _ (by omega) (by omega)) (Or.inr ⟨j, hj, hjl, hM⟩))
    have hsame : ∀ r, r0 ≤ r → r ≤ r1 → ∀ j ∈ B, j ≠ l → w r j = w r0 j := fun r k1 => by
      induction r, k1 using Nat.le_induction with
      | base => exact fun _ _ _ _ => rfl
      | succ r k1 ih => exact fun k2 j hj hjl => (hst r k1 (by omega) j hj hjl).trans (ih (by omega) j hj hjl)
    have W0 := h.wd r0 h0 (by omega)
    obtain ⟨c1, -, c3⟩ := h.one_arc h0 hl hu le_rfl (by omega : r0 ≤ T)
    obtain ⟨j0, j1, j2⟩ := W0.same h.hab l
    obtain ⟨x, hx, hxlow⟩ := Finset.exists_min_image (B.filter fun j => ¬ R.Arc (w r0 j)) (fun j => (w r0 j).2)
      ⟨j0, Finset.mem_filter.2 ⟨j1, fun h => j2 (c3 j0 j1 h)⟩⟩
    obtain ⟨hx, hxA⟩ := Finset.mem_filter.1 hx
    have hxl : x ≠ l := fun e => hxA (e ▸ c1)
    obtain ⟨z, z1, z2, z3⟩ := e1.2 x
    obtain ⟨d1, d2, d3⟩ := h.one_arc h0 hl hu z1 (by omega : z ≤ T)
    have hxA' : ¬ R.Arc (w z x) := fun h => hxl (d3 x hx h)
    have hlow' : ∀ y ∈ B, ¬ R.Arc (w z y) → (w z x).2 ≤ (w z y).2 := fun y y1 y2 => by
      have hyl : y ≠ l := fun e => y2 (e ▸ d1)
      have e := hsame z z1 z2.le y y1 hyl
      rw [hsame z z1 z2.le x hx hxl, e]
      exact hxlow y (Finset.mem_filter.2 ⟨y1, by rwa [e] at y2⟩)
    have hAz := hA z z1 (by omega)
    obtain ⟨E, s, g, F, hg, ⟨h5, -⟩ | ⟨u, h5, e⟩⟩ := (h.rnd z (by omega) (by omega) x hx).2 z3
    · exact hno' z z1 z2.le ⟨x, hx, low_marks (h.wd z (by omega) (by omega)) h.hab F hx hxA' hl d1 d3 hAz d2 hlow' hg h5, hlow'⟩
    · rcases follow_go (h.wd z (by omega) (by omega)) h.hab F hxA' hl d1 h5 with ⟨y, y1, y2, -, f, -, e', -⟩ | hM
      · rw [d3 y y1 y2] at e'
        have := mv_ge (E := R) (R.idx (w z x)) f
        have := d2.2; omega
      · rw [← e] at hM
        exact hno' (z + 1) (by omega) (by omega) (h.one_low h0 hl hu z1 (by omega) hAz (hA _ (by omega) (by omega))
          (Or.inr ⟨x, hx, hxl, hM⟩))
  obtain ⟨z, z1, z2, z3⟩ := e2.2 l
  exact hlead z (by omega) z2 z3 (hkeep r1 z l1 z1 z2.le hlow)

end One

/-! ### Two leaders -/

section Two

variable (h0 : t ≤ r0) (hl : l ∈ B) (hl' : l' ∈ B) (hne : l' ≠ l)
  (hL : ∀ r, r0 ≤ r → r ≤ T → R.Arc (w r l) ∧ R.Arc (w r l'))
include h0 hl hl' hne hL

theorem two_only (h1 : r0 ≤ r) (h2 : r ≤ T) (hj : j ∈ B) (hA : R.Arc (w r j)) : j = l ∨ j = l' := by
  by_contra hc
  obtain ⟨c1, c2⟩ := not_or.1 hc
  have W := h.wd r (h0.trans h1) h2
  obtain ⟨a1, a2⟩ := hL r h1 h2
  exact no_three (W.grid.1 l hl l' hl' hne.symm a1 a2) (W.grid.1 l hl j hj (Ne.symm c1) a1 hA)
    (W.grid.1 l' hl' j hj (Ne.symm c2) a2 hA)

theorem two_back (h1 : r0 ≤ r) (h2 : r < T) (hj : j ∈ B) (hA : ¬ R.Arc (w (r + 1) j)) : ¬ R.Arc (w r j) := fun h3 => by
  obtain ⟨a1, a2⟩ := hL (r + 1) (by omega) (by omega)
  rcases h.two_only h0 hl hl' hne hL h1 h2.le hj h3 with rfl | rfl
  · exact hA a1
  · exact hA a2

/-- With two leaders a robot stays, or obeys the leader of its half. -/
theorem two_follow (h1 : r0 ≤ r) (h2 : r < T) (hj : j ∈ B) (hjA : ¬ R.Arc (w r j)) :
    w (r + 1) j = w r j ∨ Told R (w r) B j (w (r + 1) j) := by
  rcases h.follow (h0.trans h1) h2 hj hjA with e | ⟨-, hT | ⟨x, -, -, hx, -⟩⟩
  · exact Or.inl e
  · exact Or.inr hT
  · obtain ⟨a1, a2⟩ := hL r h1 h2.le
    exact absurd ((hx l' hl' a2).trans (hx l hl a1).symm) hne

/-- **What one of two leaders does.** -/
theorem two_lead (h1 : r0 ≤ r) (h2 : r < T) (hs : l ∈ σ r) : side (w (r + 1) l) = side (w r l) ∧
    (((¬ AllS R (w r) col B ∨ (¬ R.Quiet (R.code (w r l)) ∧ ∃ x ∈ B, Mk R (w r) x)) ∧
        CmdOut R (w r) col B l (w (r + 1) l)) ∨
      (AllS R (w r) col B ∧ R.code (w (r + 1) l) = 1 + R.rank (col l') ∧
        ¬ (R.code (w r l) = 1 + R.rank (col l') ∧ R.code (w r l') = 1 + R.rank (col l)))) := by
  have W := h.wd r (h0.trans h1) h2.le
  obtain ⟨a1, a2⟩ := hL r h1 h2.le
  obtain ⟨a1', -⟩ := hL (r + 1) (by omega) (by omega)
  have hfew := h.num.few
  obtain ⟨E, s, g, F, -, h5⟩ := (h.rnd r (by omega) h2 l hl).2 hs
  by_cases hc : ¬ AllS R (w r) col B ∨ (¬ R.Quiet (R.code (w r l)) ∧ ∃ x ∈ B, Mk R (w r) x)
  · obtain ⟨h6, h7⟩ := lead_cmd W (by omega) h.hab F hl a1 hc g
    rcases h5 with ⟨h5, -⟩ | ⟨z, h5, e⟩
    · rw [h6] at h5; cases h5
    · rw [h6] at h5; injection h5 with h5; subst h5
      rw [← e] at h7
      exact ⟨h7.2.1 ⟨l', hl', hne, a2⟩, Or.inl ⟨hc, h7⟩⟩
  · obtain ⟨c1, c2⟩ := not_or.1 hc
    have c1 := not_not.1 c1
    obtain ⟨z, h6, r1, r2, h7⟩ := lead_two W h.hab F hl a1 hl' hne a2 c1 (by
      by_cases hq : R.Quiet (R.code (w r l))
      · exact Or.inl hq
      · exact Or.inr fun h => c2 ⟨hq, h⟩) g
    rcases h5 with ⟨h5, -⟩ | ⟨z', h5, e⟩
    · rw [h6] at h5; cases h5
    · rw [h6] at h5; injection h5 with h5; subst h5
      rw [← e] at h7
      rcases h7 with ⟨f, f1, f2, h7⟩ | ⟨h7, -, h8, h9⟩
      · exact absurd a1' (not_arc_grid f1 f2 (by rw [h7, grid_snd, grid_snd]))
      · refine ⟨h8, Or.inr ⟨c1, h9, fun h' => h7 ⟨?_, ?_, h'.1⟩⟩⟩
        all_goals have := h.num.rk l hl; omega

theorem two_side (h1 : r0 ≤ r) (h2 : r < T) : side (w (r + 1) l) = side (w r l) := by
  by_cases hs : l ∈ σ r
  · exact (h.two_lead h0 hl hl' hne hL h1 h2 hs).1
  · rw [((h.rnd r (by omega) h2 l hl).1 hs)]

/-- The robot at the index `x` of a half is the same after the round, if there was one before. -/
theorem two_at (h1 : r0 ≤ r) (h2 : r < T) (hi : i ∈ B) (hj : j ∈ B) (hiA : ¬ R.Arc (w r i)) (hjA : ¬ R.Arc (w r j))
    (hs : side (w r i) = side (w r j)) (hx : R.idx (w (r + 1) i) = R.idx (w r j)) : i = j := by
  have W := h.wd r (h0.trans h1) h2.le
  rcases h.two_follow h0 hl hl' hne hL h1 h2 hi hiA with e | ⟨-, -, -, -, f, -, -, f1, f2, hf, e⟩
  · rw [e] at hx; exact same_slot W hi hiA hj hjA hs hx
  · by_contra hij
    rw [e, idx_grid _ f1 f2] at hx
    refine hf j hj (Ne.symm hij) ?_
    rw [hs, hx]; exact (at_grid W hj hjA).symm

variable {P : Fin n → ℕ → ℕ → Prop}

/-- What a new command names. -/
theorem named_new (h1 : r0 ≤ r) (h2 : r < T) (hs : l ∈ σ r)
    (hP : ∀ j ∈ B, ∀ f, Valid R (w r) col B (w (r + 1) l) j f → (AllS R (w r) col B → ¬ R.Plain (R.idx (w r j))) →
      P j (R.idx (w r j)) f) : Named R (w (r + 1)) B l P := by
  intro i hi f hiA hsd hf hc
  have hiA' := h.two_back h0 hl hl' hne hL h1 h2 hi hiA
  have big := mv_ge (E := R) (R.idx (w (r + 1) i)) f
  have hk := k_le R
  have hr := h.num.rk l' hl'
  obtain ⟨-, ⟨-, -, -, h3⟩ | ⟨-, h3, -⟩⟩ := h.two_lead h0 hl hl' hne hL h1 h2 hs
  · rcases h3 with ⟨j, hj, f', hV, hN⟩ | ⟨h3, -⟩ | ⟨h3, -⟩
    · obtain ⟨hx, rfl⟩ := mv_inj hf hV.2.2.1 (hc.symm.trans hV.2.2.2.1)
      have hij := h.two_at h0 hl hl' hne hL h1 h2 hi hj hiA' hV.1
        (((h.no_new (h0.trans h1) h2 hi hiA').2.symm.trans hsd.symm).trans hV.2.1.symm) hx
      subst hij
      rw [hx]; exact hP i hi f hV hN
    · omega
    · omega
  · omega

/-- A command that stays names the same. -/
theorem named_keep (h1 : r0 ≤ r) (h2 : r < T) (hs : l ∉ σ r) (hP : Named R (w r) B l P) : Named R (w (r + 1)) B l P := by
  intro i hi f hiA hsd hf hc
  have W := h.wd r (h0.trans h1) h2.le
  obtain ⟨a1, a2⟩ := hL r h1 h2.le
  have hiA' := h.two_back h0 hl hl' hne hL h1 h2 hi hiA
  rw [(h.rnd r (h0.trans h1) h2 l hl).1 hs] at hsd hc
  rw [(h.no_new (h0.trans h1) h2 hi hiA').2] at hsd
  rcases h.two_follow h0 hl hl' hne hL h1 h2 hi hiA' with e | ⟨x, x1, x2, x3, f', f0, hc', -⟩
  · rw [e] at hc ⊢; exact hP i hi f hiA' hsd hf hc
  · obtain rfl := Reads.arc_side W.grid x1 hl x2 a1 (x3.trans hsd.symm)
    obtain ⟨hx, rfl⟩ := mv_inj hf f0 (hc.symm.trans hc')
    rw [hx]; exact hP i hi f hiA' hsd hf hc'

/-- **After one epoch the command of a leader names what a new one names.** -/
theorem named (h1 : r0 ≤ u) (e : RoundEpoch σ u v)
    (hP : ∀ r, u ≤ r → r < T → ∀ j ∈ B, ∀ f, Valid R (w r) col B (w (r + 1) l) j f →
      (AllS R (w r) col B → ¬ R.Plain (R.idx (w r j))) → P j (R.idx (w r j)) f) (h2 : v ≤ r) (h3 : r ≤ T) :
    Named R (w r) B l P := by
  obtain ⟨z, z1, z2, z3⟩ := e.2 l
  have key : ∀ q, z + 1 ≤ q → q ≤ r → Named R (w q) B l P := by
    intro q q1
    induction q, q1 using Nat.le_induction with
    | base => exact fun _ => h.named_new h0 hl hl' hne hL (by omega) (by omega) z3 (hP z z1 (by omega))
    | succ q q1 ih =>
      intro q2
      by_cases hs : l ∈ σ q
      · exact h.named_new h0 hl hl' hne hL (by omega) (by omega) hs (hP q (by omega) (by omega))
      · exact h.named_keep h0 hl hl' hne hL (by omega) (by omega) hs (ih (by omega))
  exact key r (by omega) le_rfl

/-- A robot that obeys a right command is on a plain slot of its sector afterwards. -/
theorem told_fit (h1 : r0 ≤ r) (h2 : r < T) (hF : Named R (w r) B l (Fit R col)) (hF' : Named R (w r) B l' (Fit R col))
    (hj : j ∈ B) (hjA : ¬ R.Arc (w r j)) (hT : Told R (w r) B j (w (r + 1) j)) :
    R.Plain (R.idx (w (r + 1) j)) ∧ R.sect (R.idx (w (r + 1) j)) = R.rank (col j) := by
  obtain ⟨x, x1, x2, x3, f, f0, hc, f1, f2, -, e⟩ := hT
  rw [e, idx_grid _ f1 f2]
  rcases h.two_only h0 hl hl' hne hL h1 h2.le x1 x2 with rfl | rfl
  · exact hF j hj f hjA x3 f0 hc
  · exact hF' j hj f hjA x3 f0 hc

theorem sorted_keep (h1 : r0 ≤ r) (h2 : r < T) (hF : Named R (w r) B l (Fit R col)) (hF' : Named R (w r) B l' (Fit R col))
    (hA : AllS R (w r) col B) : AllS R (w (r + 1)) col B := fun j hj hjA => by
  have hjA' := h.two_back h0 hl hl' hne hL h1 h2 hj hjA
  rcases h.two_follow h0 hl hl' hne hL h1 h2 hj hjA' with e | hT
  · rw [e]; exact hA j hj hjA'
  · obtain ⟨k1, k2⟩ := h.told_fit h0 hl hl' hne hL h1 h2 hF hF' hj hjA' hT
    exact ⟨Or.inl k1, k2⟩

/-- A leader that acts while somebody is not sorted is not quiet afterwards. -/
theorem act_unquiet (h1 : r0 ≤ r) (h2 : r < T) (hs : l ∈ σ r) (hA : ¬ AllS R (w r) col B) :
    ¬ R.Quiet (R.code (w (r + 1) l)) := by
  obtain ⟨-, ⟨-, -, -, h3⟩ | ⟨h3, -⟩⟩ := h.two_lead h0 hl hl' hne hL h1 h2 hs
  · rintro ⟨q1, q2⟩
    rcases h3 with ⟨j, hj, f', hV, hN⟩ | ⟨h3, -⟩ | ⟨-, h3, -⟩
    · have := mv_ge (E := R) (R.idx (w r j)) f'
      have := hV.2.2.2.1; omega
    · omega
    · exact hA h3
  · exact absurd h3 hA

theorem unquiet (h1 : r0 ≤ u) (e : RoundEpoch σ u v) (h2 : v ≤ T) (hA : ∀ r, u ≤ r → r ≤ v → ¬ AllS R (w r) col B) :
    ¬ R.Quiet (R.code (w v l)) := by
  obtain ⟨z, z1, z2, z3⟩ := e.2 l
  have key : ∀ q, z + 1 ≤ q → q ≤ v → ¬ R.Quiet (R.code (w q l)) := by
    intro q q1
    induction q, q1 using Nat.le_induction with
    | base => exact fun _ => h.act_unquiet h0 hl hl' hne hL (by omega) (by omega) z3 (hA z z1 z2.le)
    | succ q q1 ih =>
      intro q2
      by_cases hs : l ∈ σ q
      · exact h.act_unquiet h0 hl hl' hne hL (by omega) (by omega) hs (hA q (by omega) (by omega))
      · rw [(h.rnd q (by omega) (by omega) l hl).1 hs]; exact ih (by omega)
  exact key v z2 le_rfl

/-- If all are sorted, a quiet leader that acts tells the number of the other. -/
theorem quiet_act (h1 : r0 ≤ r) (h2 : r < T) (hA : AllS R (w r) col B) (hs : l ∈ σ r) (hq : R.Quiet (R.code (w r l))) :
    R.code (w (r + 1) l) = 1 + R.rank (col l') ∧
      ¬ (R.code (w r l) = 1 + R.rank (col l') ∧ R.code (w r l') = 1 + R.rank (col l)) := by
  obtain ⟨-, ⟨h3 | h3, -⟩ | ⟨-, h3⟩⟩ := h.two_lead h0 hl hl' hne hL h1 h2 hs
  · exact absurd hA h3
  · exact absurd hq h3.1
  · exact h3

theorem quiet_keep (h1 : r0 ≤ r) (h2 : r < T) (hA : AllS R (w r) col B) (hq : R.Quiet (R.code (w r l))) :
    R.Quiet (R.code (w (r + 1) l)) := by
  by_cases hs : l ∈ σ r
  · rw [(h.quiet_act h0 hl hl' hne hL h1 h2 hA hs hq).1]
    have := h.num.rk l' hl'
    have := k_le R
    exact ⟨by omega, by omega⟩
  · rw [(h.rnd r (by omega) h2 l hl).1 hs]; exact hq

/-- The number of robots on marked slots in the half of `l` does not grow, and drops if one of them moves. -/
theorem cnt_step (h1 : r0 ≤ r) (h2 : r < T) (hF : Named R (w r) B l (Fit R col)) (hF' : Named R (w r) B l' (Fit R col)) :
    cnt R (w (r + 1)) B l ≤ cnt R (w r) B l ∧ ∀ j ∈ B, Mk R (w r) j → side (w r j) = side (w r l) →
      w (r + 1) j ≠ w r j → cnt R (w (r + 1)) B l < cnt R (w r) B l := by
  have hsub : (B.filter fun j => Mk R (w (r + 1)) j ∧ side (w (r + 1) j) = side (w (r + 1) l)) ⊆
      B.filter fun j => Mk R (w r) j ∧ side (w r j) = side (w r l) := by
    intro j hj
    obtain ⟨hj, hM, hs⟩ := Finset.mem_filter.1 hj
    have hjA := h.two_back h0 hl hl' hne hL h1 h2 hj hM.1
    rw [(h.no_new (h0.trans h1) h2 hj hjA).2, h.two_side h0 hl hl' hne hL h1 h2] at hs
    refine Finset.mem_filter.2 ⟨hj, ?_, hs⟩
    rcases h.two_follow h0 hl hl' hne hL h1 h2 hj hjA with e | hT
    · unfold Mk at hM ⊢; rwa [e] at hM
    · exact absurd (h.told_fit h0 hl hl' hne hL h1 h2 hF hF' hj hjA hT).1 (mark_not_plain hM.2)
  refine ⟨Finset.card_le_card hsub, fun j hj hM hs hm => Finset.card_lt_card ⟨hsub, fun h3 => ?_⟩⟩
  obtain ⟨-, hM', -⟩ := Finset.mem_filter.1 (h3 (Finset.mem_filter.2 ⟨hj, hM, hs⟩))
  have hT := (h.two_follow h0 hl hl' hne hL h1 h2 hj hM.1).resolve_left hm
  exact mark_not_plain hM'.2 (h.told_fit h0 hl hl' hne hL h1 h2 hF hF' hj hM.1 hT).1

/-- A leader keeps a right command for a robot on a marked slot. -/
theorem two_keep (h1 : r0 ≤ r) (h2 : r < T) (hA : AllS R (w r) col B) (hj : j ∈ B) (hM : Mk R (w r) j) {f : ℕ}
    (hV : Valid R (w r) col B (w r l) j f) : w (r + 1) l = w r l := by
  by_cases hs : l ∈ σ r
  · have W := h.wd r (h0.trans h1) h2.le
    obtain ⟨a1, a2⟩ := hL r h1 h2.le
    have hfew := h.num.few
    obtain ⟨E, s, g, F, -, h5⟩ := (h.rnd r (by omega) h2 l hl).2 hs
    obtain ⟨h6, -⟩ := lead_cmd W (by omega) h.hab F hl a1 (Or.inr ⟨fun hq => by
      have := mv_ge (E := R) (R.idx (w r j)) f
      have := hV.2.2.2.1; have := hq.2; omega, j, hj, hM⟩) g
    rcases h5 with ⟨h5, -⟩ | ⟨z, h5, e⟩
    · rw [h6] at h5; cases h5
    · rw [h6] at h5; injection h5 with h5; subst h5
      rw [e]; exact lead_keep W h.hab F hl a1 hA ⟨l', hl', hne, a2⟩ hj hM hV
  · exact (h.rnd r (by omega) h2 l hl).1 hs

omit hl' hne in
/-- A robot with a right command that it can obey moves when it is active. -/
theorem valid_moves (h1 : r0 ≤ r) (h2 : r < T) (hj : j ∈ B) (hs : j ∈ σ r) {f : ℕ}
    (hV : Valid R (w r) col B (w r l) j f) : w (r + 1) j ≠ w r j := by
  intro e
  have W := h.wd r (h0.trans h1) h2.le
  obtain ⟨a1, -⟩ := hL r h1 h2.le
  obtain ⟨v1, v2, v3, v4, v5, -, v7⟩ := hV
  obtain ⟨E, s, g, F, -, h5⟩ := (h.rnd r (by omega) h2 j hj).2 hs
  obtain ⟨a', b', -, H⟩ := F.rd
  have hi : act3 E g = .stay ∨ act3 E g = .go (refl s (w r j)) := by
    rcases h5 with ⟨h5, -⟩ | ⟨z, h5, e'⟩
    · exact Or.inl h5
    · right; rw [h5, ← e, e', refl_refl F.hs]
  refine told_moves H W.hm (F.gridB.2 W.grid) (F.hk ▸ W.two) ?_ hl ?_ ?_ (t := f) ?_ ?_ ?_ hi <;>
    simp only [ne_eq, F.arc, F.idx, F.code, F.side_eq, F.grid_eq, F.ends, I_num F.hn, M_num F.hn, mv_num F.hn]
  · exact v1
  · exact a1
  · exact v2.symm
  · exact v3
  · exact v4
  · exact Or.inl ⟨h.hab, v5.1, by have := v5.2.1; omega, v7⟩

/-- A right command stays one if nobody of the half moves. -/
theorem valid_next (h1 : r0 ≤ r) (h2 : r < T) (hj : j ∈ B) {f : ℕ} (hV : Valid R (w r) col B (w (r + 1) l) j f)
    (hst : ∀ x ∈ B, ¬ R.Arc (w r x) → side (w r x) = side (w r l) → w (r + 1) x = w r x) :
    Valid R (w (r + 1)) col B (w (r + 1) l) j f := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := hV
  have hsd : side (w r j) = side (w r l) := v2.trans (h.two_side h0 hl hl' hne hL h1 h2)
  have e := hst j hj v1 hsd
  have hf : 1 ≤ f ∧ f < R.I := ⟨v5.1, by have := v5.2.1; omega⟩
  have W := h.wd r (h0.trans h1) h2.le
  unfold Valid
  rw [e]
  refine ⟨v1, v2, v3, v4, v5, v6, fun x hx e' => ?_⟩
  have hxA : ¬ R.Arc (w (r + 1) x) := fun hA => grid_ne_arc hA hf.1 hf.2 e'
  have hxA' := h.two_back h0 hl hl' hne hL h1 h2 hx hxA
  have hxs : side (w r x) = side (w r l) := by
    rw [← (h.no_new (h0.trans h1) h2 hx hxA').2, ← e', side_grid (W.side_pm hj v1) hf.2, hsd]
  rw [hst x hx hxA' hxs] at e'
  exact v7 x hx e'

/-- The command names a robot on a marked slot. -/
def OnMark (R : View m) (_ : Fin n) (x _ : ℕ) : Prop := 0 < R.mark x

/-- **Two epochs clear one marked slot** in the half of a leader that is not quiet, if all are sorted and all commands are right. -/
theorem two_drop (h1 : r0 ≤ r1) (hA : ∀ r, r1 ≤ r → r ≤ T → AllS R (w r) col B)
    (hF : ∀ r, r1 ≤ r → r ≤ T → Named R (w r) B l (Fit R col)) (hF' : ∀ r, r1 ≤ r → r ≤ T → Named R (w r) B l' (Fit R col))
    (hM : ∀ r, r1 ≤ r → r ≤ T → Named R (w r) B l (OnMark R)) (e1 : RoundEpoch σ r1 r2) (e2 : RoundEpoch σ r2 r3)
    (h2 : r3 ≤ T) (hq : ∀ r, r1 ≤ r → r ≤ r3 → ¬ R.Quiet (R.code (w r l))) : cnt R (w r3) B l < cnt R (w r1) B l := by
  have l1 := e1.1
  have l2 := e2.1
  have mono : ∀ r u, r1 ≤ r → r ≤ u → u ≤ r3 → cnt R (w u) B l ≤ cnt R (w r) B l := by
    intro r u k1 k2
    induction u, k2 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ u k2 ih => exact fun k3 => ((h.cnt_step h0 hl hl' hne hL (by omega) (by omega) (hF u (by omega) (by omega))
        (hF' u (by omega) (by omega))).1).trans (ih (by omega))
  by_contra hc
  -- nobody of the half moves
  have hst : ∀ r, r1 ≤ r → r < r3 → ∀ x ∈ B, ¬ R.Arc (w r x) → side (w r x) = side (w r l) → w (r + 1) x = w r x := by
    intro r k1 k2 x hx hxA hxs
    by_contra hm
    obtain ⟨y, y1, y2, y3, f, f0, hcode, -⟩ := (h.two_follow h0 hl hl' hne hL (by omega) (by omega) hx hxA).resolve_left hm
    obtain ⟨a1, -⟩ := hL r (by omega) (by omega)
    obtain rfl := Reads.arc_side (h.wd r (by omega) (by omega)).grid y1 hl y2 a1 (y3.trans hxs)
    have h3 := (h.cnt_step h0 hl hl' hne hL (r := r) (by omega) (by omega) (hF r k1 (by omega)) (hF' r k1 (by omega))).2 x hx
      ⟨hxA, hM r k1 (by omega) x hx f hxA hxs.symm f0 hcode⟩ hxs hm
    have := mono r1 r le_rfl k1 k2.le
    have := mono (r + 1) r3 (by omega) k2 le_rfl
    omega
  -- the leader gives a command
  obtain ⟨z, z1, z2, z3⟩ := e1.2 l
  obtain ⟨-, ⟨-, -, -, h3⟩ | ⟨-, h3, -⟩⟩ := h.two_lead h0 hl hl' hne hL (r := z) (by omega) (by omega) z3
  swap
  · refine hq (z + 1) (by omega) (by omega) ?_
    rw [h3]
    have := h.num.rk l' hl'
    have := k_le R
    exact ⟨by omega, by omega⟩
  have hAz := hA z z1 (by omega)
  rcases h3 with ⟨j, hj, f, hV, hN⟩ | ⟨-, h3⟩ | ⟨h3, -⟩
  · have hMj : Mk R (w z) j := ⟨hV.1, (hAz j hj hV.1).1.resolve_left (hN hAz)⟩
    have key : ∀ r, z + 1 ≤ r → r ≤ r3 → Mk R (w r) j ∧ Valid R (w r) col B (w r l) j f := by
      intro r k1
      induction r, k1 using Nat.le_induction with
      | base =>
        intro k2
        have e := hst z z1 (by omega) j hj hV.1 (hV.2.1.trans (h.two_side h0 hl hl' hne hL (by omega) (by omega)))
        exact ⟨by unfold Mk; rw [e]; exact hMj, h.valid_next h0 hl hl' hne hL (by omega) (by omega) hj hV (hst z z1 (by omega))⟩
      | succ r k1 ih =>
        intro k2
        obtain ⟨c1, c2⟩ := ih (by omega)
        have e := hst r (by omega) (by omega) j hj c2.1 c2.2.1
        refine ⟨by unfold Mk; rw [e]; exact c1, h.valid_next h0 hl hl' hne hL (by omega) (by omega) hj ?_
          (hst r (by omega) (by omega))⟩
        rw [h.two_keep h0 hl hl' hne hL (by omega) (by omega) (hA r (by omega) (by omega)) hj c1 c2]; exact c2
    obtain ⟨y, y1, y2, y3⟩ := e2.2 j
    obtain ⟨-, c2⟩ := key y (by omega) y2.le
    exact h.valid_moves h0 hl hL (r := y) (by omega) (by omega) hj y3 c2 (hst y (by omega) y2 j hj c2.1 c2.2.1)
  · exact h3 hAz
  · refine hq (z + 1) (by omega) (by omega) ?_
    rw [h3]; exact ⟨le_rfl, by omega⟩

/-- A leader is quiet after two epochs for each marked slot of its half, and two more. -/
theorem two_quiet (h1 : r0 ≤ r1) (hA : ∀ r, r1 ≤ r → r ≤ T → AllS R (w r) col B)
    (hF : ∀ r, r1 ≤ r → r ≤ T → Named R (w r) B l (Fit R col)) (hF' : ∀ r, r1 ≤ r → r ≤ T → Named R (w r) B l' (Fit R col))
    (hM : ∀ r, r1 ≤ r → r ≤ T → Named R (w r) B l (OnMark R)) : ∀ N s v, r1 ≤ s → cnt R (w s) B l ≤ N →
      EpochsBetween σ (2 * (N + 1)) s v → v ≤ T → ∀ r, v ≤ r → r ≤ T → R.Quiet (R.code (w r l)) := by
  have keep : ∀ s r, r1 ≤ s → s ≤ r → r ≤ T → R.Quiet (R.code (w s l)) → R.Quiet (R.code (w r l)) := by
    intro s r k1 k2 k3 hq
    induction r, k2 using Nat.le_induction with
    | base => exact hq
    | succ r k2 ih => exact h.quiet_keep h0 hl hl' hne hL (by omega) (by omega) (hA r (by omega) (by omega)) (ih (by omega))
  intro N
  induction N with
  | zero =>
    intro s v k1 k2 hE k3 r k4 k5
    obtain ⟨x, e1, y, e2, hy⟩ := hE
    have hy : y ≤ v := hy
    have l1 := e1.1
    have l2 := e2.1
    by_contra hq
    have := h.two_drop h0 hl hl' hne hL (by omega) (fun r _ => hA r (by omega)) (fun r _ => hF r (by omega))
      (fun r _ => hF' r (by omega)) (fun r _ => hM r (by omega)) e1 e2 (by omega)
      fun q q1 q2 hq' => hq (keep q r (by omega) (by omega) k5 hq')
    omega
  | succ N ih =>
    intro s v k1 k2 hE k3 r k4 k5
    rw [show 2 * (N + 1 + 1) = 2 + 2 * (N + 1) by ring] at hE
    obtain ⟨y, ⟨x, e1, y', e2, hy⟩, hE⟩ := Counting.epochsBetween_split hE
    have hy : y' ≤ y := hy
    have l1 := e1.1
    have l2 := e2.1
    have l3 := hE.le
    by_contra hq
    have := h.two_drop h0 hl hl' hne hL (by omega) (fun r _ => hA r (by omega)) (fun r _ => hF r (by omega))
      (fun r _ => hF' r (by omega)) (fun r _ => hM r (by omega)) e1 e2 (by omega)
      fun q q1 q2 hq' => hq (keep q r (by omega) (by omega) k5 hq')
    exact hq (ih y' v (by omega) (by omega) (epochsBetween_start hy hE) k3 r k4 k5)

/-- When both leaders are quiet and all are sorted, each tells the number of the other after one epoch. -/
theorem two_tell (h1 : r0 ≤ u) (hA : ∀ r, u ≤ r → r ≤ T → AllS R (w r) col B)
    (hq : ∀ r, u ≤ r → r ≤ T → R.Quiet (R.code (w r l))) (e : RoundEpoch σ u v) (h2 : v ≤ r) (h3 : r ≤ T) :
    R.code (w r l) = 1 + R.rank (col l') := by
  obtain ⟨z, z1, z2, z3⟩ := e.2 l
  have key : ∀ q, z + 1 ≤ q → q ≤ r → R.code (w q l) = 1 + R.rank (col l') := by
    intro q q1
    induction q, q1 using Nat.le_induction with
    | base => exact fun _ => (h.quiet_act h0 hl hl' hne hL (by omega) (by omega) (hA z z1 (by omega)) z3 (hq z z1 (by omega))).1
    | succ q q1 ih =>
      intro q2
      by_cases hs : l ∈ σ q
      · exact (h.quiet_act h0 hl hl' hne hL (by omega) (by omega) (hA q (by omega) (by omega)) hs (hq q (by omega) (by omega))).1
      · rw [(h.rnd q (by omega) (by omega) l hl).1 hs]; exact ih (by omega)
  exact key r (by omega) le_rfl

/-- **Two leaders cannot both stay for `2 n + 7` epochs** while one of them is quiet all the time. -/
theorem two_false (hE : EpochsBetween σ (2 * n + 7) r0 T) : False := by
  have hL' : ∀ r, r0 ≤ r → r ≤ T → R.Arc (w r l') ∧ R.Arc (w r l) := fun r k1 k2 => (hL r k1 k2).symm
  rw [show 2 * n + 7 = (2 * (n + 1) + 2) + 1 + 1 + 1 by ring] at hE
  obtain ⟨s1, e1, s2, e2, s3, e3, hE⟩ := hE
  obtain ⟨s4, hE4, s5, e5, s6, e6, hs6⟩ := Counting.epochsBetween_split hE
  have hs6 : s6 ≤ T := hs6
  have l1 := e1.1
  have l2 := e2.1
  have l3 := e3.1
  have l4 := hE4.le
  have l5 := e5.1
  have l6 := e6.1
  have F : ∀ r, s1 ≤ r → r ≤ T → Named R (w r) B l (Fit R col) := fun r => h.named h0 hl hl' hne hL le_rfl e1
    fun _ _ _ j _ f hV _ => ⟨hV.2.2.2.2.1, hV.2.2.2.2.2.1⟩
  have F' : ∀ r, s1 ≤ r → r ≤ T → Named R (w r) B l' (Fit R col) := fun r => h.named h0 hl' hl hne.symm hL' le_rfl e1
    fun _ _ _ j _ f hV _ => ⟨hV.2.2.2.2.1, hV.2.2.2.2.2.1⟩
  have hkeep : ∀ r u, s1 ≤ r → r ≤ u → u ≤ T → AllS R (w r) col B → AllS R (w u) col B := by
    intro r u k1 k2 k3 hA
    induction u, k2 using Nat.le_induction with
    | base => exact hA
    | succ u k2 ih =>
      have f1 := F u (by omega) (by omega)
      have f2 := F' u (by omega) (by omega)
      exact h.sorted_keep h0 hl hl' hne hL (by omega) (by omega) f1 f2 (ih (by omega))
  have hA2 : AllS R (w s2) col B := by
    by_contra hA
    have hno : ∀ r, s1 ≤ r → r ≤ s2 → ¬ AllS R (w r) col B := fun r k1 k2 h' => hA (hkeep r s2 k1 k2 (by omega) h')
    have q1 := h.unquiet h0 hl hl' hne hL (by omega) e2 (by omega) hno
    have q2 := h.unquiet h0 hl' hl hne.symm hL' (by omega) e2 (by omega) hno
    obtain ⟨x, x1, x2, x3⟩ := h.quiet s2 (by omega) (by omega)
    rcases h.two_only h0 hl hl' hne hL (by omega) (by omega) x1 x2 with rfl | rfl
    · exact q1 x3
    · exact q2 x3
  have hA : ∀ r, s2 ≤ r → r ≤ T → AllS R (w r) col B := fun r k1 k2 => hkeep s2 r l2 k1 k2 hA2
  have hP : ∀ (l : Fin n) (r : ℕ), s2 ≤ r → r < T → ∀ j ∈ B, ∀ f, Valid R (w r) col B (w (r + 1) l) j f →
      (AllS R (w r) col B → ¬ R.Plain (R.idx (w r j))) → OnMark R j (R.idx (w r j)) f := fun l r k1 k2 j hj f hV hN =>
    (hA r k1 k2.le j hj hV.1).1.resolve_left (hN (hA r k1 k2.le))
  have M : ∀ r, s3 ≤ r → r ≤ T → Named R (w r) B l (OnMark R) := fun r => h.named h0 hl hl' hne hL (by omega) e3 (hP l)
  have M' : ∀ r, s3 ≤ r → r ≤ T → Named R (w r) B l' (OnMark R) := fun r =>
    h.named h0 hl' hl hne.symm hL' (by omega) e3 (hP l')
  have hc : ∀ l, cnt R (w s3) B l ≤ n := fun l => by
    refine (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have Q := h.two_quiet h0 hl hl' hne hL (r1 := s3) (by omega) (fun r _ => hA r (by omega)) (fun r _ => F r (by omega))
    (fun r _ => F' r (by omega)) M n s3 s4 le_rfl (hc l) hE4 (by omega)
  have Q' := h.two_quiet h0 hl' hl hne.symm hL' (r1 := s3) (by omega) (fun r _ => hA r (by omega)) (fun r _ => F' r (by omega))
    (fun r _ => F r (by omega)) M' n s3 s4 le_rfl (hc l') hE4 (by omega)
  obtain ⟨z, z1, z2, z3⟩ := e6.2 l
  have c := h.two_tell h0 hl hl' hne hL (by omega) (fun r _ => hA r (by omega)) Q e5 z1 (by omega)
  have c' := h.two_tell h0 hl' hl hne.symm hL' (by omega) (fun r _ => hA r (by omega)) Q' e5 z1 (by omega)
  exact (h.quiet_act h0 hl hl' hne hL (by omega) (by omega) (hA z (by omega) (by omega)) z3 (Q z (by omega) (by omega))).2 ⟨c, c'⟩

end Two

omit h in
/-- **There is no such stretch of `2 n + 10` epochs.** -/
theorem false_of (h : Hist R w col B a b σ t T) (hE : EpochsBetween σ (2 * n + 10) t T) : False := by
  rw [show 2 * n + 10 = (2 * n + 7) + 3 by ring] at hE
  obtain ⟨s, hE, s1, e1, s2, e2, s3, e3, hs⟩ := Counting.epochsBetween_split hE
  have hs : s3 ≤ T := hs
  have l0 := hE.le
  have l1 := e1.1
  have l2 := e2.1
  have l3 := e3.1
  obtain ⟨l, hl, hlA, -⟩ := h.quiet s l0 (by omega)
  by_cases hu : ∀ x ∈ B, R.Arc (w s x) → x = l
  · exact h.one_false l0 hl hu e1 e2 e3 hs
  push Not at hu
  obtain ⟨l', hl', hlA', hne⟩ := hu
  have h' : Hist R w col B a b σ t s := ⟨h.hab, h.num, fun r k1 k2 => h.wd r k1 (by omega),
    fun r k1 k2 => h.rnd r k1 (by omega), fun r k1 k2 => h.quiet r k1 (by omega)⟩
  exact h'.two_false le_rfl hl hl' hne (fun r k1 k2 => ⟨h'.arc_back k1 k2 le_rfl hl hlA, h'.arc_back k1 k2 le_rfl hl' hlA'⟩) hE

end Hist

end Time

/-! ## From the run to the stretch of time -/

section Run

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i j l : Fin n} {R : View m} {σ : Set (Fin n)}
  {w w' : Fin n → ℝ × ℝ} {B : Finset (Fin n)}

/-- **The grid test holds after a round** in which a quiet leader is in sight. -/
theorem grid_next (W : Wd R w col B a b) (hab : col a = col b) (hN : Few R col B) (H : Rnd R w w' col B a b σ)
    (hl : l ∈ B) (hlA : R.Arc (w l)) (hq : R.Quiet (R.code (w l))) : GridB R w' B := by
  have hfew := hN.few
  -- each robot: a grid point, or a leader before and after, on the same side if there are two
  have key : ∀ j ∈ B, (¬ R.Arc (w' j) ∧ 0 < R.idx (w' j)) ∨ (R.Arc (w' j) ∧ R.Arc (w j) ∧
      ((∃ x ∈ B, x ≠ j ∧ R.Arc (w x)) → side (w' j) = side (w j))) := by
    intro j hj
    have slot : ∀ f, 1 ≤ f → f < R.I → (w' j).2 = (R.grid 1 f).2 → ¬ R.Arc (w' j) ∧ 0 < R.idx (w' j) := fun f f1 f2 e =>
      ⟨not_arc_grid f1 f2 e, by rw [idx_eq f1 f2 (by rw [e, grid_snd])]; exact f1⟩
    have same : w' j = w j → (¬ R.Arc (w' j) ∧ 0 < R.idx (w' j)) ∨ (R.Arc (w' j) ∧ R.Arc (w j) ∧
        ((∃ x ∈ B, x ≠ j ∧ R.Arc (w x)) → side (w' j) = side (w j))) := fun e => by
      rw [e]
      by_cases hA : R.Arc (w j)
      · exact Or.inr ⟨hA, hA, fun _ => rfl⟩
      · exact Or.inl ⟨hA, (W.grid.2 j hj).resolve_left hA⟩
    by_cases hs : j ∈ σ
    swap
    · exact same ((H j hj).1 hs)
    obtain ⟨E, s, g, F, -, ⟨-, h5⟩ | ⟨u, h5, e⟩⟩ := (H j hj).2 hs
    · exact same h5
    by_cases hA : R.Arc (w j)
    swap
    · rcases follow_go W hab F hA hl hlA h5 with ⟨-, -, -, -, f, -, -, f1, f2, -, h6⟩ | hM
      · exact Or.inl (slot f f1 f2 (by rw [e, h6, grid_snd, grid_snd]))
      · obtain ⟨f, f1, f2, h6, -⟩ := marks_spec W hN hj hA hM
        exact Or.inl (slot f f1 f2 (by rw [e, h6, grid_snd, grid_snd]))
    by_cases hc : ¬ AllS R w col B ∨ (¬ R.Quiet (R.code (w j)) ∧ ∃ x ∈ B, Mk R w x)
    · obtain ⟨h6, h7⟩ := lead_cmd W (by omega) hab F hj hA hc g
      rw [h6] at h5; injection h5 with h5; subst h5
      rw [← e] at h7
      exact Or.inr ⟨h7.1, hA, h7.2.1⟩
    obtain ⟨c1, c2⟩ := not_or.1 hc
    have c1 := not_not.1 c1
    by_cases h2 : ∃ x ∈ B, x ≠ j ∧ R.Arc (w x)
    · obtain ⟨x, x1, x2, x3⟩ := h2
      obtain ⟨z, h6, -, -, h7⟩ := lead_two W hab F hj hA x1 x2 x3 c1 (by
        by_cases hq : R.Quiet (R.code (w j))
        · exact Or.inl hq
        · exact Or.inr fun h => c2 ⟨hq, h⟩) g
      rw [h6] at h5; injection h5 with h5; subst h5
      rw [← e] at h7
      rcases h7 with ⟨f, f1, f2, h7⟩ | ⟨-, h7, h8, -⟩
      · exact Or.inl (slot f f1 f2 (by rw [h7, grid_snd, grid_snd]))
      · exact Or.inr ⟨h7, hA, fun _ => h8⟩
    · have hu : ∀ x ∈ B, R.Arc (w x) → x = j := fun x x1 x2 => by_contra fun h => h2 ⟨x, x1, h, x2⟩
      obtain rfl := hu l hl hlA
      rcases lead_one W hab F hA hu c1 hq g with ⟨z, h6, f, f1, f2, h7⟩ | ⟨h6, -⟩
      · rw [h6] at h5; injection h5 with h5; subst h5
        exact Or.inl (slot f f1 f2 (by rw [e]; exact h7))
      · rw [h6] at h5; cases h5
  refine ⟨fun j hj j' hj' hne h1 h2 => ?_, fun j hj => (key j hj).elim (fun h => Or.inr h.2) fun h => Or.inl h.1⟩
  obtain ⟨-, a1, s1⟩ := (key j hj).resolve_left fun h => h.1 h1
  obtain ⟨-, a2, s2⟩ := (key j' hj').resolve_left fun h => h.1 h2
  rw [s1 ⟨j', hj', hne.symm, a2⟩, s2 ⟨j, hj, hne, a1⟩]
  exact W.grid.1 j hj j' hj' hne a1 a2

/-- There are at least twice as many robots as colours. -/
theorem two_colours_le (htw : Twice col) : 2 * (Finset.univ.image col).card ≤ n := by
  have h := Finset.mul_card_image_le_card (s := Finset.univ) (f := col) (n := 2) fun c hc => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨y, y1, y2⟩ := htw x
    exact Finset.one_lt_card.2 ⟨x, by simp, y, by simp [y2], y1.symm⟩
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem few_of (htw : Twice col) (h2 : TwoColours col) (hab : col a = col b) (hR : Nums R col a b) (B : Finset (Fin n)) :
    Few R col B := by
  have h1 := two_colours_le htw
  have h3 := two_card h2
  refine ⟨by rw [hR.n, hR.k]; omega, fun j _ => ?_⟩
  rw [hR.rk hab, hR.k]; exact Codes.number_le _ _

theorem gridB_iff (hR : R.n = n) (hn : 0 < n) (hm : 0 < m) : GridB R w (body a b) ↔ GW (numV n m) w a b := by
  have e : R.n = (numV n m).n := by rw [hR, numV_n hn hm]
  unfold GridB GW
  rw [arc_num e, idx_num e]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j j' a1 a2 a3 a4 => h1 j (mem_body.2 ⟨a1, a2⟩) j' (mem_body.2 ⟨a3, a4⟩),
      fun j a1 a2 => h2 j (mem_body.2 ⟨a1, a2⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun j hj j' hj' => h1 j j' (mem_body.1 hj).1 (mem_body.1 hj).2 (mem_body.1 hj').1 (mem_body.1 hj').2,
      fun j hj => h2 j (mem_body.1 hj).1 (mem_body.1 hj).2⟩

theorem hat_pl (H : Diam p a b) : unitOf (ThreeGrid.hat m p a b) a b = pl m p a b := funext fun i => ThreeGrid.unit_hat H i

/-- The places in the chart are as `ThreeWaiting.Wd` asks. -/
theorem wd_of (htw : Twice col) (h2 : TwoColours col) (hab : col a = col b) (hR : Nums R col a b)
    (h : Ring p a b) (hp : Function.Injective p) (hG : GW (numV n m) (pl m p a b) a b) :
    Wd R (pl m p a b) col (body a b) a b := by
  have hm : 0 < m := (col a).pos
  have W : SemiWorld (pl m p a b) col a b := hat_pl (m := m) h.diam ▸ ThreeGrid.hat_world h hp htw
  refine ⟨hm, fun j _ => W.onC j, fun j _ j' _ e => W.inj e, (gridB_iff hR.n a.pos hm).2 hG, by rw [hR.k]; exact two_card h2,
    fun h => absurd hab h, fun _ l => ?_, fun _ => ?_⟩
  · obtain ⟨j, j1, j2, -⟩ := other_mid htw h2 hab l; exact ⟨j, j1, j2⟩
  · obtain ⟨j, j1, -, j3⟩ := other_mid htw h2 hab a
    exact ⟨j, j1, by rw [hR.rk hab, hR.k]; exact number_low j3⟩

/-- **A round of the third revision, read in the chart**, if a leader is in sight. -/
theorem round_next {s : Fin n → ℝ} (htw : Twice col) (h2 : TwoColours col) (hab : col a = col b) (hR : Nums R col a b)
    (h : Ring p a b) (hp : Function.Injective p) (hG : GW (numV n m) (pl m p a b) a b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = revStep3 n m col σ s p) (hl : l ∈ body a b) (hlA : R.Arc (pl m p a b l)) :
    Ring q a b ∧ Rnd R (pl m p a b) (pl m q a b) col (body a b) a b σ := by
  have hm : 0 < m := (col a).pos
  have W := wd_of htw h2 hab hR h hp hG
  have S : SemiWorld (pl m p a b) col a b := hat_pl (m := m) h.diam ▸ ThreeGrid.hat_world h hp htw
  obtain ⟨hqa, hqb⟩ := ThreeGrid.ends_stay htw h2 hs hp h (by rw [hat_pl h.diam]; exact TwoGrid.noH_of_gw hm hG) hq
  have e : ∀ j, pl m q a b j = cp (numV n m) (p a) (p b) (q j) := fun j => by unfold pl; rw [hqa, hqb]
  have hout : ∀ j, j ∉ σ → q j = p j := fun j hj => by rw [hq]; exact ite_eq_right hj
  have hin : ∀ j, j ∈ σ → q j = Revised.destOf revisedThree col (s j) p j := fun j hj => by rw [hq]; exact ite_eq_left hj
  have hstay : ∀ j, q j = p j → pl m q a b j = pl m p a b j := fun j hj => by rw [e, hj]; rfl
  have low : ∀ j ∈ body a b, ThreeGrid.Low (pl m p a b j) := fun j hj =>
    ⟨S.onC j, S.below j (mem_body.1 hj).1 (mem_body.1 hj).2⟩
  have key : ∀ j ∈ body a b, j ∈ σ → ThreeGrid.Low (pl m q a b j) ∧ ∃ E s, ∃ g : Prop,
      Fr R (pl m p a b) col (body a b) a b E s j ∧ g ∧
        ((act3 E g = .stay ∧ pl m q a b j = pl m p a b j) ∨ ∃ u, act3 E g = .go u ∧ pl m q a b j = refl s u) := by
    intro j hj hjs
    obtain ⟨a', b', hf, g, hg, k1, k2⟩ := dest_chart hm h.diam hp S h.onC (hs j) hj
    have F := fr_sign S hR hf hj
    rw [← hin j hjs, ← e j] at k2
    rw [← hin j hjs] at k1
    rcases act_lead_cases W F hl hlA g with h3 | ⟨u, h3⟩
    · have h4 := hstay j (k1 h3)
      exact ⟨h4 ▸ low j hj, _, _, g, F, hg, Or.inl ⟨h3, h4⟩⟩
    · obtain ⟨h4, h5⟩ := k2 u h3
      exact ⟨h5 ▸ ThreeGrid.low_refl (hs j) h4, _, _, g, F, hg, Or.inr ⟨u, h3, h5⟩⟩
  refine ⟨ring_next h hqa hqb fun j ha hb => ThreeGrid.low_of_cp (D := numV n m) hm h.diam.left h.diam.radius_pos.ne' ?_,
    fun j hj => ⟨fun hjs => hstay j (hout j hjs), fun hjs => (key j hj hjs).2⟩⟩
  rw [← e j]
  by_cases hjs : j ∈ σ
  · exact (key j (mem_body.2 ⟨ha, hb⟩) hjs).1
  · rw [hstay j (hout j hjs)]; exact low j (mem_body.2 ⟨ha, hb⟩)

/-- A grid state in which no leader shows a quiet code. -/
def Loud5 : Stage := fun n m col p => Grid5 n m col p ∧ ∃ a b, Diam p a b ∧ (∃ i, i ≠ a ∧ i ≠ b ∧ IsLead col p i) ∧
  ∀ i, i ≠ a → i ≠ b → IsLead col p i → ¬ (chartOf col p i).Quiet ((chartOf col p i).code (chartOf col p i).me)

/-- **The second part of Lemma 5 in a stronger form**, for every rule that is the third revision on a full semicircle: from the
grid points, with ends of one colour, within `5 n` epochs no leader is left, or no leader shows a quiet code. -/
theorem loud_or_unled {St : StepRule} (hSt : OnCircle3 St) :
    LeadsTo St 5 Grid5 fun n m col p => Loud5 n m col p ∨ Unled5 n m col p := by
  rintro n m col σ p hr t T ⟨h2, hG0, hE0⟩ hT
  obtain ⟨a, b, hD, hC, -⟩ := id hG0
  have h0 : Ring (p t) a b := ⟨hD, hC⟩
  have hm : 0 < m := (col a).pos
  have hab := (sameExt_iff hD).1 hE0.1
  have htw := hr.twice
  obtain ⟨i0, hi0, -⟩ := other_mid htw h2 hab a
  have S0 : SemiWorld (pl m (p t) a b) col a b := hat_pl (m := m) hD ▸ ThreeGrid.hat_world h0 (hr.inj t) htw
  have hR := nums_of S0 hi0
  set R := rv (pl m (p t) a b) col 1 i0 with hRdef
  have hN := few_of htw h2 hab hR (body a b)
  have hn4 : 4 ≤ n := by have := two_colours_le htw; have := two_card h2; omega
  by_contra hno
  have hno : ∀ u, t ≤ u → u ≤ T → ¬ (Loud5 n m col (p u) ∨ Unled5 n m col (p u)) := fun u h3 h4 h5 => hno ⟨u, h3, h4, h5⟩
  -- a quiet leader is in sight as long as the grid is kept
  have quiet : ∀ u, t ≤ u → u ≤ T → Ring (p u) a b → GW (numV n m) (pl m (p u) a b) a b →
      ∃ l ∈ body a b, R.Arc (pl m (p u) a b l) ∧ R.Quiet (R.code (pl m (p u) a b l)) := by
    intro u h3 h4 h hG
    have hG' : GW (numV n m) (unitOf (ThreeGrid.hat m (p u) a b) a b) a b := by rw [hat_pl h.diam]; exact hG
    have g5 : Grid5 n m col (p u) := ⟨h2, (ThreeGrid.grid3_iff h (hr.inj u) htw).2 hG', (ThreeGrid.gw_sameExt3 h hG' hab).1⟩
    have S : SemiWorld (pl m (p u) a b) col a b := hat_pl (m := m) h.diam ▸ ThreeGrid.hat_world h (hr.inj u) htw
    have hv : ∀ i, i ≠ a → i ≠ b → (IsLead col (p u) i ↔ R.Arc (pl m (p u) a b i)) ∧
        (chartOf col (p u) i).code (chartOf col (p u) i).me = R.code (pl m (p u) a b i) := by
      intro i ha hb
      have F := fr_sign (s := 1) S hR (Or.inl ⟨rfl, rfl, rfl⟩) (mem_body.2 ⟨ha, hb⟩)
      unfold IsLead
      rw [ThreeGrid.chartOf_rv h (hr.inj u) htw ha hb, hat_pl h.diam, F.me]
      exact ⟨F.arc, F.code⟩
    by_contra hq
    refine hno u h3 h4 ?_
    by_cases hl : ∃ i, i ≠ a ∧ i ≠ b ∧ IsLead col (p u) i
    · refine Or.inl ⟨g5, a, b, h.diam, hl, fun i ha hb hi hq' => hq ⟨i, mem_body.2 ⟨ha, hb⟩, (hv i ha hb).1.1 hi, ?_⟩⟩
      rw [(hv i ha hb).2] at hq'; exact hq'
    · exact Or.inr ⟨g5, a, b, h.diam, fun i ha hb hi => hl ⟨i, ha, hb, hi⟩⟩
  have step : ∀ u, t ≤ u → u < T → Ring (p u) a b → GW (numV n m) (pl m (p u) a b) a b → Ring (p (u + 1)) a b ∧
      GW (numV n m) (pl m (p (u + 1)) a b) a b ∧ Rnd R (pl m (p u) a b) (pl m (p (u + 1)) a b) col (body a b) a b (σ u) := by
    intro u h3 h4 h hG
    obtain ⟨l, hl, hlA, hq⟩ := quiet u h3 h4.le h hG
    obtain ⟨s, hs, e⟩ := hSt.step hr h
    obtain ⟨k1, k2⟩ := round_next htw h2 hab hR h (hr.inj u) hG hs e hl hlA
    exact ⟨k1, (gridB_iff hR.n a.pos hm).1 (grid_next (wd_of htw h2 hab hR h (hr.inj u) hG) hab hN k2 hl hlA hq), k2⟩
  have inv : ∀ u, t ≤ u → u ≤ T → Ring (p u) a b ∧ GW (numV n m) (pl m (p u) a b) a b := by
    intro u h3
    induction u, h3 using Nat.le_induction with
    | base =>
      refine fun _ => ⟨h0, ?_⟩
      have := (ThreeGrid.grid3_iff h0 (hr.inj t) htw).1 hG0
      rwa [hat_pl hD] at this
    | succ u h3 ih =>
      intro h4
      obtain ⟨k1, k2⟩ := ih (by omega)
      obtain ⟨k3, k4, -⟩ := step u h3 (by omega) k1 k2
      exact ⟨k3, k4⟩
  have H : Hist R (fun u => pl m (p u) a b) col (body a b) a b σ t T :=
    ⟨hab, hN, fun u h3 h4 => wd_of htw h2 hab hR (inv u h3 h4).1 (hr.inj u) (inv u h3 h4).2,
      fun u h3 h4 => (step u h3 h4 (inv u h3 h4.le).1 (inv u h3 h4.le).2).2.2,
      fun u h3 h4 => quiet u h3 h4 (inv u h3 h4).1 (inv u h3 h4).2⟩
  exact H.false_of (hT.mono (by omega))

/-- **`FourStates.StaleEnds` for every rule that is the third revision on a full semicircle**, with the constant `5`. -/
theorem staleEnds_circle {St : StepRule} (hSt : OnCircle3 St) : StaleEnds St 5 :=
  (loud_or_unled hSt).imp (fun _ _ _ _ h => h) fun _ _ _ _ h =>
    h.elim (fun ⟨h1, a, b, h2, h3, h4⟩ => Or.inr (Or.inl ⟨h1, a, b, h2, h3, Or.inl h4⟩)) fun h => Or.inr (Or.inr h)

/-- **`StaleEnds5`**, the second part of Lemma 5 (p. 21) for the fifth revision, for every choice. -/
theorem staleEnds5 : RevisedFive.StaleEnds5 5 := fun χ _ => staleEnds_circle (RevisedFive.onCircle_step5 χ)

theorem exists_staleEnds5 : ∃ c, RevisedFive.StaleEnds5 c := ⟨5, staleEnds5⟩

end Run

end

end MobilityMatters.Survey.Separation.Opaque.FiveStale
