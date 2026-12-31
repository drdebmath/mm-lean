module

public import MobilityMatters.Survey.Separation.Async.RevisedFive
public import MobilityMatters.Survey.Separation.Shared.DupStepUnits
public import MobilityMatters.Survey.Separation.Shared.RuleCases

@[expose] public section

/-!
# Fifth revision for `separation/async`: every event keeps a clean state clean

Hub task 7045.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own fifth revision** (`Async/RevisedFive.lean`), never
the printed one: nothing here says anything about the printed program.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| our statement on pp. 187-189: every event keeps a clean state clean | `clean_keeps : CleanKeeps` | PROVED, no hypothesis |
| ours: a clean state with five robots and two colours | `clean_witness` | PROVED, no hypothesis |
| ours: a clean state is an orderly one | `clean_iff` | PROVED (CONDITIONAL: `5 ≤ n`, two colours, every colour twice) |
| p. 188, the places of a service or a final phase are sound | `orderly_sound` | PROVED (CONDITIONAL: `Team`, `Orderly`) |
| ours: also wherever the pending moves are stopped | `orderly_stop` | PROVED (CONDITIONAL: `Team`, `Orderly`) |
| ours: there the third and the fifth revision have the same grid step | `look_same` | PROVED (CONDITIONAL: `Team`, `Orderly`, own height `0`) |
| p. 187, the grid rules of a run in folded units, for the fifth revision (ours) | `step_units` | PROVED (CONDITIONAL: `5 ≤ n`, two colours, `Framed`, no uneven row, no complete break) |

`Team` is the hypothesis that every robot is in its cell, that there are two colours and that every colour is there twice.

## The idea

A state that is clean for the third revision says of a leader only that it is on the ray to the signal point of *one*
follower.  `Sound` asks more: the followers of its half that are nearer to the base are on their rows (`Reach`).  So the
invariant is `Orderly`: a final phase, or a service in which this holds for the place and for the target of every leader
(`Ord`).

1. An orderly state is sound (`orderly_sound`), and stays orderly when robots move along their segments (`orderly_move`,
   `orderly_stop`).
2. Conversely the clause on all stops in `Clean` gives `Ord` (`ord_of_stops`): stop the leader at its place or at its
   target and all others at their places.  The `Ξ` that `Sound` gives there is the `Ξ` of the service, because the leader
   serves two followers.
3. A *Look* keeps the order (`orderly_look`), since a leader that starts from `(b, Ξ)` takes the first follower that is
   not on its row (`Three.leader_signal`).  The rule is that of the third revision, by `gridStep_same`.

No search was run for this task.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-- **In a service a leader waits or follows the rule SIGNAL** under the `Ξ` of the service (third revision). -/
theorem leader_signal {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ σ b : ℝ}
    {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) (hl : Leads x b i)
    (ht : LeaderStep σ n (palette col) Q b (x i).1 t) :
    t = x i ∨ SignalStep σ n (palette col) Q b (x i).1 Ξ t := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hR := hQ.all h0
  have hv := serving h hS hR todo
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have hin : ∀ q ∈ Q, q ∈ insert ((((x i).1, 0) : ℝ × ℝ), col i) Q := fun q hq => Finset.mem_insert_of_mem hq
  have hb := hl.1
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  have hd : ∀ {b l}, Leads x b l → (x l).2 ≤ Ξ ∧ |(x l).1 - b| ^ 2 + ((x l).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧
      ((x l).1 = b → (x l).2 = Ξ) := fun {b l} hl => hv.disc _ ((hR _).2 ⟨l, rfl⟩) b hl.1 (h.lead_near hl)
  unfold LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, rfl⟩ | ⟨hl0, ⟨⟨-, hB⟩, -⟩ | ⟨-, ht⟩⟩
  · exact .inl e0
  · exfalso
    rcases hB with hB | ⟨q, hq, b', hb', -, hw, hB⟩
    · exact serve_inside h hS hl hB
    · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      exact serve_inside h hS ⟨hb', hw⟩ hB
  -- no follower obeys this leader
  have idle : ∀ {b l}, Leads x b l → (¬ ∃ Ξ, Two.Live n (palette col) Q b (x l) Ξ) → ∀ f, Foll n (x f).1 →
      Own b (x f).1 → Good (palette col) Ξ (x f, col f) := by
    intro b l hl hno f hf ho
    by_contra hg
    obtain ⟨b', hb', ho', q, hq, hqn, hs, -⟩ := hv.transit ((hR _).2 ⟨f, rfl⟩) hf hg
    obtain rfl := own_unique hl.1 hb' (h.onCol hf) ho ho'
    obtain ⟨l', rfl⟩ := (hR q).1 hq
    obtain rfl := h.lead_one hl (j' := l') ⟨hb', wide_of_near hqn⟩
    obtain ⟨g1, g2, -⟩ := (hv.place _ ((hR _).2 ⟨f, rfl⟩) hf).resolve_left hg
    exact hno ⟨Ξ, _, hQ.mem (fne hf), _, ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      fun r hr => hs.2.2.2.2.2 r (hin r hr)⟩, g1, g2.le⟩
  have hl0' : ¬ ∃ Ξ, Two.Live n (palette col) Q b (x i) Ξ := by rw [← e0]; exact hl0
  have good0 := idle hl hl0'
  have side0 : SideOK n (palette col) Q b ((x i).1, 0) Ξ := by
    refine ⟨fun q hq hqf hqo => ?_, ?_⟩
    · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      exact good0 g hqf hqo
    · rw [e0]; exact hd hl
  rcases ht with ⟨-, ⟨-, Ξ₁, hJ, ht⟩ | ⟨-, rfl⟩⟩ | ⟨hno, ht⟩
  · obtain ⟨r, hr, hro, -⟩ := h.served_ne hb i
    obtain rfl : Ξ = Ξ₁ := sideOK_unique (hQ.mem (fne hr)) (mem_palette col r) hr hro side0 hJ.2
    exact .inr ht
  · exact .inl e0
  -- all followers are good
  have goodL : ∀ {b' l}, Leads x b' l → ∀ f, Foll n (x f).1 → Own b' (x f).1 →
      Good (palette col) Ξ (x f, col f) := by
    intro b' l hl'
    by_cases hbb : b' = b
    · subst hbb; exact good0
    · refine idle hl' fun ⟨Ξ', hL⟩ => hno ⟨Ξ', b', hl'.1, hbb, _, hQ.mem fun e' => ?_, h.lead_near hl', hL⟩
      subst e'
      exact hbb (h.lead_base hl' hl)
  have good : ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ q := by
    intro q hq hqf
    obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
    by_contra hg
    obtain ⟨b', hb', ho', -⟩ := hv.transit ((hR _).2 ⟨f, rfl⟩) hqf hg
    obtain ⟨l, hl'⟩ := h.lead_ex hb'
    exact hg (goodL hl' f hqf ho')
  have hsv : Servable n (palette col) Q Ξ := by
    obtain ⟨f, hf, hr⟩ := todo
    exact ⟨good, _, hQ.mem (fne hf), hf, hr⟩
  -- two colours of followers: there is no reading
  have flat : ∀ Ξ', ¬ OnePattern n (palette col) Q Ξ' := by
    intro Ξ' hP
    rcases pattern_of_good good hP.1 with ⟨-, hall⟩ | ⟨r, -, hr⟩
    · obtain ⟨q, hq, hqf, hq'⟩ := hsv.2
      exact hq' (hall q hq hqf)
    · obtain ⟨f, f', hf, hf', hc⟩ := hS.two
      exact hc (rk_inj (mem_palette col f) (mem_palette col f')
        ((hr _ (hQ.mem (fne hf)) hf).2.trans (hr _ (hQ.mem (fne hf')) hf').2.symm))
  rcases ht with ⟨⟨Ξ', hR', -⟩, -⟩ | ⟨-, ⟨-, Ξ₂, hs₂, ht⟩ | ⟨hn, -⟩⟩
  · exact absurd hR'.1 (flat Ξ')
  · obtain rfl := servable_unique hsv hs₂
    rcases ht with ⟨-, ht⟩ | ⟨hnr, -⟩
    · exact .inr ht
    · refine absurd ?_ hnr
      unfold Ready
      rw [hT]
      refine ⟨side0, fun b' hb' _ q hq hw => ?_⟩
      obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      exact ⟨fun q hq hqf _ => good q hq hqf, hd ⟨hb', hw⟩⟩
  · exact absurd ⟨fun ⟨Ξ', hR'⟩ => flat Ξ' hR'.1, Ξ, hsv⟩ hn

end

end MobilityMatters.Survey.Separation.Async.Revised.Three

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

section grid

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Ξ β σ : ℝ}

/-! ## The order in a service -/

/-- All followers of the half of `b` that are nearer to `b` than `f` are on their rows. -/
def Clear (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b Ξ : ℝ) (f : Fin n) : Prop :=
  ∀ f', Foll n (x f').1 → Own b (x f').1 → |(x f').1 - b| < |(x f).1 - b| → (x f').2 = rowOf col Ξ f'

/-- A leader with base `b` at `z` keeps the order: if `z` is on the ray to the signal point for `f`, the nearer followers
are on their rows. -/
def OrdAt (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b Ξ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ f, Foll n (x f).1 → Own b (x f).1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
    z = onWay b Ξ (signalFor col x b Ξ f) s → Clear col x b Ξ f

/-- **The order of the service**: the places and the targets of all leaders keep it. -/
def Ord (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop :=
  ∀ b l, Leads x b l → OrdAt col x b Ξ (x l) ∧ OrdAt col x b Ξ (y l)

/-- **An orderly state**: a service in order, or a final phase. -/
def Orderly (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop :=
  (Serve col x y Ξ ∧ Ord col x y Ξ) ∨ Finish col x y Ξ

/-- Two rays to signal points meet only in the base. -/
theorem ray_one (h : Team x col e) (hb : Base n b) {f g : Fin n} (hf : Foll n (x f).1) (ho : Own b (x f).1)
    (hg : Foll n (x g).1) (hog : Own b (x g).1) {s s' : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (h0' : 0 ≤ s') (h1' : s' ≤ 1)
    (he : onWay b Ξ (signalFor col x b Ξ f) s = onWay b Ξ (signalFor col x b Ξ g) s') : s = s' ∧ f = g := by
  obtain ⟨-, -, -, -, c, -, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hb hf ho h0.le h1
  obtain ⟨-, -, -, -, c', -, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hb hg hog h0' h1'
  rw [he, c'] at c
  have es : s = s' := by
    have : (s' - s) * (s' + s) = 0 := by linear_combination 9 * c
    rcases mul_eq_zero.1 this with k | k <;> linarith
  subst es
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  simp only [onWay] at e1 e2
  have e3 : signalFor col x b Ξ f = signalFor col x b Ξ g :=
    Prod.ext (mul_left_cancel₀ h0.ne' (by linarith)) (mul_left_cancel₀ h0.ne' (by linarith))
  exact ⟨rfl, (h.signal_inj hb hf ho hg hog zero_le_one le_rfl (by rw [onWay_one]; exact e3)).2⟩

theorem ordAt_ray (h : Team x col e) (hb : Base n b) {f : Fin n} (hf : Foll n (x f).1) (ho : Own b (x f).1) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (hc : 0 < s → Clear col x b Ξ f) :
    OrdAt col x b Ξ (onWay b Ξ (signalFor col x b Ξ f) s) := by
  intro g hg hog s' a a' he
  obtain ⟨es, rfl⟩ := ray_one h hb hg hog hf ho a a' h0 h1 he.symm
  exact hc (es ▸ a)

theorem ordAt_base (h : Team x col e) (hb : Base n b) : OrdAt col x b Ξ (b, Ξ) := by
  intro f hf ho s a a' he
  obtain ⟨-, -, -, -, -, zb, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hb hf ho a.le a'
  exact absurd (zb (by rw [← he])) a.ne'

/-! ## Moves keep the order -/

theorem ord_move {i : Fin n} (h : Team x col e) (h' : Team x' col e) (hS : Serve col x y Ξ) (hO : Ord col x y Ξ)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) :
    Ord col x' y Ξ := by
  have clear : ∀ b f, Foll n (x f).1 → Clear col x b Ξ f → Clear col x' b Ξ f := by
    intro b f hf hc f' hf' ho' hlt
    have hf1 := (h.same_foll h').1 hf'
    rw [h.same_abs h' hf1] at ho' hlt
    rw [h.same_abs h' hf] at hlt
    have hr := hc f' hf1 ho' hlt
    by_cases hj : f' = i
    · subst hj
      rw [hi]
      show (x f').2 + β * ((y f').2 - (x f').2) = _
      have ey : (y f').2 = (x f').2 := by
        rcases (hS.foll f' hf1).2 with ⟨ey, -⟩ | ⟨c1, c2, -⟩
        · rw [ey]
        · linarith
      rw [ey, sub_self, mul_zero, add_zero]; exact hr
    · rw [hne f' hj]; exact hr
  have at' : ∀ b z, OrdAt col x b Ξ z → OrdAt col x' b Ξ z := by
    intro b z hz f hf' ho s a a' he
    have hf := (h.same_foll h').1 hf'
    rw [h.same_signal h' hf] at he
    rw [h.same_abs h' hf] at ho
    exact clear b f hf (hz f hf ho s a a' he)
  intro b l hl'
  have hl := (h.same_lead h').1 hl'
  refine ⟨?_, at' b _ (hO b l hl).2⟩
  by_cases hli : l = i
  swap
  · rw [hne l hli]; exact at' b _ (hO b l hl).1
  subst hli
  obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, ey, -, -⟩ := hS.lead b l hl
  apply at'
  have ep : partWay (x l) (y l) β = onWay b Ξ (signalFor col x b Ξ f) (s + β * (s' - s)) := by
    rw [← mix_onWay, ← ex, ← ey]
  rw [hi, ep]
  refine ordAt_ray h hl.1 hf ho (by nlinarith) (by nlinarith) fun hp => ?_
  rcases s0.eq_or_lt with e1 | hs
  · rcases s0'.eq_or_lt with e2 | hs'
    · rw [← e1, ← e2] at hp; simp at hp
    · exact (hO b l hl).2 f hf ho s' hs' s1' ey
  · exact (hO b l hl).1 f hf ho s hs s1 ex

/-- **A move along the segment keeps an orderly state orderly.** -/
theorem orderly_move {i : Fin n} (h : Team x col e) (hC : Orderly col x y Ξ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) :
    Team x' col e ∧ Orderly col x' y Ξ := by
  have h' := h.moved (hC.imp And.left id) h0 h1 hi hne
  exact ⟨h', hC.imp (fun a => ⟨serve_move h h' a.1 h0 h1 hi hne, ord_move h h' a.1 a.2 h0 h1 hi hne⟩)
    (fun a => finish_move h h' a h0 h1 hi hne)⟩

/-- **Wherever the pending moves are stopped, the state is orderly.** -/
theorem orderly_stop (h : Team x col e) (hC : Orderly col x y Ξ) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    Team (fun j => partWay (x j) (y j) (s j)) col e ∧ Orderly col (fun j => partWay (x j) (y j) (s j)) y Ξ := by
  have key : ∀ T : Finset (Fin n), Team (fun j => if j ∈ T then partWay (x j) (y j) (s j) else x j) col e ∧
      Orderly col (fun j => if j ∈ T then partWay (x j) (y j) (s j) else x j) y Ξ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e1 : (fun j => if j ∈ (∅ : Finset (Fin n)) then partWay (x j) (y j) (s j) else x j) = x := by
        funext j; simp
      rw [e1]; exact ⟨h, hC⟩
    | insert i T hi ih =>
      exact orderly_move (i := i) ih.1 ih.2 (hs i).1 (hs i).2 (by simp [hi]) (fun j hj => by simp [hj])
  have e1 : (fun j => if j ∈ (Finset.univ : Finset (Fin n)) then partWay (x j) (y j) (s j) else x j) =
      fun j => partWay (x j) (y j) (s j) := by
    funext j; simp
  have := key Finset.univ
  rwa [e1] at this

/-- The heights may be counted from any level. -/
theorem ord_shift (v : ℝ) (hO : Ord col x y Ξ) : Ord col (lower v x) (lower v y) (Ξ - v) := by
  have at' : ∀ b (z : ℝ × ℝ), OrdAt col x b Ξ z → OrdAt col (lower v x) b (Ξ - v) (z.1, z.2 - v) := by
    intro b z hz f hf ho s a a' he f' hf' ho' hlt
    have ez : z = onWay b Ξ (signalFor col x b Ξ f) s := by
      have e1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      unfold onWay signalFor sig lower at e1 e2
      unfold onWay signalFor sig
      dsimp only at e1 e2
      refine Prod.ext ?_ ?_
      · dsimp only; linarith
      · dsimp only; linarith
    show (x f').2 - v = _
    rw [rowOf_shift, hz f hf ho s a a' ez f' hf' ho' hlt]
  exact fun b l hl => ⟨at' b _ (hO b l hl).1, at' b _ (hO b l hl).2⟩

theorem orderly_shift (v : ℝ) (hC : Orderly col x y Ξ) : Orderly col (lower v x) (lower v y) (Ξ - v) :=
  hC.imp (fun a => ⟨serve_shift v a.1, ord_shift v a.2⟩) (finish_shift v)

/-! ## Orderly states are sound -/

theorem orderly_inService (hS : Serve col x y Ξ) (hO : Ord col x y Ξ) :
    InService n (palette col) (Finset.univ.image fun j => (x j, col j)) Ξ := by
  have mem : ∀ j, (x j, col j) ∈ Finset.univ.image fun j => (x j, col j) := fun j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨?_, fun q hq hqf => ?_, fun b hb q hq hw => ?_⟩
  · obtain ⟨f, f', hf, hf', hc⟩ := hS.two
    exact ⟨_, mem f, _, mem f', hf, hf', hc⟩
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
    rcases (hS.foll f hqf).2 with ⟨-, a⟩ | ⟨c1, c2, c3, b, l, hl, ho, d1, -⟩
    · exact .inl a
    by_cases a : (x f).2 = Ξ
    · exact .inl (.inl a)
    by_cases a' : (x f).2 = rowOf col Ξ f
    · exact .inl (.inr a')
    exact .inr ⟨b, hl.1, ho, ⟨lt_of_le_of_ne (c1.trans c2) (Ne.symm a'), lt_of_le_of_ne c3 a⟩, _, mem l, hl.2, d1⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b l ⟨hb, hw⟩
    rcases s0.eq_or_lt with e1 | hs
    · rw [← e1, onWay_zero] at ex; exact .inl ex
    refine .inr ⟨_, mem f, hf, ho, ⟨s, s0, s1, ?_, ?_⟩, fun q' hq' hf' ho' hlt => ?_⟩
    · show (x l).1 - b = s * ((signalFor col x b Ξ f).1 - b)
      rw [ex]; unfold onWay; simp only; ring
    · show (x l).2 - Ξ = s * ((signalFor col x b Ξ f).2 - Ξ)
      rw [ex]; unfold onWay; simp only; ring
    · obtain ⟨f', -, rfl⟩ := Finset.mem_image.1 hq'
      exact (hO b l ⟨hb, hw⟩).1 f hf ho s hs s1 ex f' hf' ho' hlt

theorem orderly_inFinal (hF : Finish col x y Ξ) :
    InFinal n (palette col) (Finset.univ.image fun j => (x j, col j)) Ξ := by
  have mem : ∀ j, (x j, col j) ∈ Finset.univ.image fun j => (x j, col j) := fun j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have done : ∀ {b l}, LeadDone col x y Ξ b l →
      Placed n (palette col) (Finset.univ.image fun j => (x j, col j)) b Ξ (x l, col l) := by
    rintro b l ⟨⟨f, hf, hc⟩, e1, -⟩
    exact ⟨⟨_, mem f, hf, hc⟩, congrArg Prod.fst e1, congrArg Prod.snd e1⟩
  have close : ∀ {b l f}, Caller col x b l f →
      Closest n (Finset.univ.image fun j => (x j, col j)) (x f, col f) b := by
    rintro b l f ⟨-, hc, hmin⟩ q hq hqf hqc
    obtain ⟨f', -, rfl⟩ := Finset.mem_image.1 hq
    exact hmin f' hqf (Eq.trans hqc hc)
  refine ⟨fun q hq hqf => ?_, fun b hb q hq hw => ?_⟩
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨(hF.foll f hqf).2.1, fun hoff => ?_⟩
    have hoff : gap col x Ξ f ≠ 0 := hoff
    obtain ⟨o1, o2⟩ := hF.order f hqf (.inl hoff)
    refine ⟨fun q' hq' hf' h' => ?_, ?_, fun b hb q' hq' hw => ⟨fun hp ho hc hcl => ?_, fun hc => ?_, fun hc => ?_⟩⟩
    · obtain ⟨f', -, rfl⟩ := Finset.mem_image.1 hq'
      exact o1 f' hf' (.inl h')
    · obtain ⟨b, l, hl, hcal, ht, -⟩ := hF.back f hqf hoff
      exact ⟨b, _, mem l, hl.2, hcal.2.1.symm, hl.1, close hcal, ht⟩
    all_goals obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq'
    · have hc : col l = col f := hc
      exact done (hF.own f hqf (.inl hp) b l ⟨hb, hw⟩ ho
        ⟨hqf, hc.symm, fun f' hf' hc' => hcl _ (mem f') hf' (hc'.trans hc)⟩)
    · exact done ((o2 b l ⟨hb, hw⟩).1 hc)
    · exact ((o2 b l ⟨hb, hw⟩).2 hc).symm.imp done And.left
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    rcases hF.lead b l ⟨hb, hw⟩ with hd | hd | ⟨e1, -, c1, c2, c3, f, hcal, -, hg, ht⟩ | ⟨rest, hd⟩
    · exact .inl (done hd)
    · exact .inr (.inl hd.1)
    · exact .inr (.inr (.inl ⟨e1, c1.trans c2, c3, _, mem f, hcal.1, hcal.2.1, ⟨hb, close hcal, ht⟩, hg⟩))
    · have hall : ∀ q ∈ Finset.univ.image fun j => (x j, col j), Foll n q.1.1 → Right (palette col) Ξ q := by
        intro q hq hqf
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
        exact (rest f hqf).1
      refine .inr (.inr (.inr ⟨hall, ?_⟩))
      rcases hd with ⟨f, hf, ho, s, s', h0, h1, h3, ex, -⟩ | ⟨hno, e1, -, c1, c2⟩
      · refine .inl (.inr ⟨_, mem f, hf, ho, ⟨s, h0.trans h1, h3, ?_, ?_⟩, fun q' hq' hf' _ _ => hall q' hq' hf'⟩)
        · show (x l).1 - b = s * ((signalFor col x b Ξ f).1 - b)
          rw [ex]; unfold onWay; simp only; ring
        · show (x l).2 - Ξ = s * ((signalFor col x b Ξ f).2 - Ξ)
          rw [ex]; unfold onWay; simp only; ring
      · refine .inr ⟨fun q hq hqf => ?_, e1, c1.trans c2⟩
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
        exact hno f hqf

/-- **The places of an orderly state are sound.** -/
theorem orderly_sound (h : Team x col e) (hC : Orderly col x y Ξ) :
    Sound n (palette col) (Finset.univ.image fun j => (x j, col j)) := by
  refine ⟨fun b hb q hq hw => ?_, Ξ, hC.imp (fun a => orderly_inService a.1 a.2) orderly_inFinal⟩
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
  exact ⟨h.lead_near ⟨hb, hw⟩, hC.elim (fun a => serve_inside h a.1 ⟨hb, hw⟩) (fun a => finish_inside h a ⟨hb, hw⟩)⟩

/-! ## Sound places in a service are in order -/

/-- **The `Ξ` that a sound service shows is unique**, so the leaders keep the order. -/
theorem ord_of_sound (h : Team x col e) (hS : Serve col x y Ξ)
    (hs : Sound n (palette col) (Finset.univ.image fun j => (x j, col j))) {l : Fin n} (hl : Leads x b l) :
    OrdAt col x b Ξ (x l) := by
  intro f hf ho τ t0 t1 ex
  have mem : ∀ j, (x j, col j) ∈ Finset.univ.image fun j => (x j, col j) := fun j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨-, -, z1, z2, -, zb, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hf ho t0.le t1
  rw [← ex] at z1 z2 zb
  have hb0 : (x l).1 ≠ b := fun e' => t0.ne' (zb e')
  have own1 : ∀ r, Foll n (x r).1 → Own b (x r).1 →
      (x r).2 = Ξ ∨ (x r).2 = rowOf col Ξ r ∨ x l = signalFor col x b Ξ r := by
    intro r hr hro
    rcases (hS.foll r hr).2 with ⟨-, a | a⟩ | ⟨-, -, -, b', l', hl', ho', d1, -⟩
    · exact .inl a
    · exact .inr (.inl a)
    · obtain rfl := own_unique hl.1 hl'.1 (h.onCol hr) hro ho'
      obtain rfl := h.lead_one hl hl'
      exact .inr (.inr d1)
  obtain ⟨Ξ', own2, g, hg, hgo, s, s0, s1, ex', hcl⟩ : ∃ Ξ', (∀ r, Foll n (x r).1 → Own b (x r).1 →
      (x r).2 = Ξ' ∨ (x r).2 = rowOf col Ξ' r ∨ x l = signalFor col x b Ξ' r) ∧
      ∃ g, Foll n (x g).1 ∧ Own b (x g).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        x l = onWay b Ξ' (signalFor col x b Ξ' g) s ∧ Clear col x b Ξ' g := by
    have reach : ∀ Ξ', Reach n (palette col) (Finset.univ.image fun j => (x j, col j)) b Ξ' (x l) →
        ∃ g, Foll n (x g).1 ∧ Own b (x g).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
          x l = onWay b Ξ' (signalFor col x b Ξ' g) s ∧ Clear col x b Ξ' g := by
      rintro Ξ' (e' | ⟨q, hq, hqf, hqo, ⟨s, s0, s1, r1, r2⟩, hn⟩)
      · exact absurd (congrArg Prod.fst e') hb0
      · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hq
        refine ⟨g, hqf, hqo, s, s0, s1, Prod.ext ?_ ?_, fun f' a a' hlt => hn _ (mem f') a a' hlt⟩
        · have r1 : (x l).1 - b = s * ((signalFor col x b Ξ' g).1 - b) := r1
          show (x l).1 = b + s * ((signalFor col x b Ξ' g).1 - b)
          linarith
        · have r2 : (x l).2 - Ξ' = s * ((signalFor col x b Ξ' g).2 - Ξ') := r2
          show (x l).2 = Ξ' + s * ((signalFor col x b Ξ' g).2 - Ξ')
          linarith
    obtain ⟨-, Ξ', ⟨-, hfo, hle⟩ | ⟨-, hle⟩⟩ := hs
    · refine ⟨Ξ', fun r hr hro => ?_, reach Ξ' (hle b hl.1 _ (mem l) hl.2)⟩
      rcases hfo _ (mem r) hr with (a | a) | ⟨b', hb', ho', -, q, hq, hw, hqs⟩
      · exact .inl a
      · exact .inr (.inl a)
      · obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hq
        obtain rfl := own_unique hl.1 hb' (h.onCol hr) hro ho'
        obtain rfl := h.lead_one hl (j' := l') ⟨hb', hw⟩
        exact .inr (.inr hqs)
    · rcases hle b hl.1 _ (mem l) hl.2 with ⟨-, a, -⟩ | a | ⟨a, -⟩ | ⟨hall, a | ⟨-, a, -⟩⟩
      · exact absurd a hb0
      · exact absurd (congrArg Prod.fst a) hb0
      · exact absurd a hb0
      · exact ⟨Ξ', fun r hr _ => .inr (.inl (hall _ (mem r) hr)), reach Ξ' a⟩
      · exact absurd a hb0
  obtain ⟨-, -, w1, w2, -, -, -⟩ := h.way_facts (col := col) (Ξ := Ξ') hl.1 hg hgo s0 s1
  rw [← ex'] at w1 w2
  -- one point is at distance `1/3` from only one base on the column, above it
  have sgn : ∀ r r', Foll n (x r).1 → Own b (x r).1 → Foll n (x r').1 → Own b (x r').1 →
      x l = signalFor col x b Ξ r → x l = signalFor col x b Ξ' r' → Ξ = Ξ' := by
    intro r r' hr hro hr' hro' a a'
    obtain ⟨-, -, -, -, c, -, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hr hro zero_le_one le_rfl
    obtain ⟨-, -, -, -, c', -, -⟩ := h.way_facts (col := col) (Ξ := Ξ') hl.1 hr' hro' zero_le_one le_rfl
    rw [onWay_one, ← a] at c
    rw [onWay_one, ← a'] at c'
    have : (Ξ' - Ξ) * (2 * (x l).2 - Ξ - Ξ') = 0 := by linear_combination c - c'
    rcases mul_eq_zero.1 this with k | k <;> linarith
  have same : Ξ = Ξ' := by
    have alt : ∀ r, Foll n (x r).1 → Own b (x r).1 →
        Ξ = Ξ' ∨ x l = signalFor col x b Ξ r ∨ x l = signalFor col x b Ξ' r := by
      intro r hr hro
      have k := rowOf_le col Ξ r
      have k' := rowOf_le col Ξ' r
      rcases own1 r hr hro with a | a | a
      · rcases own2 r hr hro with a' | a' | a'
        · exact .inl (a.symm.trans a')
        · exfalso; linarith
        · exact .inr (.inr a')
      · rcases own2 r hr hro with a' | a' | a'
        · exfalso; linarith
        · have := a.symm.trans a'
          unfold rowOf row at this
          exact .inl (by linarith)
        · exact .inr (.inr a')
      · exact .inr (.inl a)
    obtain ⟨r, hr, hro, -⟩ := h.served_ne hl.1 l
    obtain ⟨r', hr', hro', hne⟩ := h.served_ne hl.1 r
    have two : ∀ Ξ₀, x l = signalFor col x b Ξ₀ r → x l = signalFor col x b Ξ₀ r' → False := fun Ξ₀ a a' =>
      hne (h.signal_inj (col := col) (Ξ := Ξ₀) hl.1 hr' hro' hr hro zero_le_one le_rfl
        (by rw [onWay_one]; exact a'.symm.trans a)).2
    rcases alt r hr hro with a | a | a
    · exact a
    · rcases alt r' hr' hro' with a' | a' | a'
      · exact a'
      · exact (two _ a a').elim
      · exact sgn r r' hr hro hr' hro' a a'
    · rcases alt r' hr' hro' with a' | a' | a'
      · exact a'
      · exact sgn r' r hr' hro' hr hro a' a
      · exact (two _ a a').elim
  subst same
  obtain ⟨-, rfl⟩ := ray_one h hl.1 hf ho hg hgo t0 t1 s0 s1 (ex.symm.trans ex')
  exact hcl

/-- **A service that is sound at every stop is in order.** -/
theorem ord_of_stops (h : Team x col e) (hS : Serve col x y Ξ)
    (hs : ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) →
      Sound n (palette col) (Finset.univ.image fun i => (partWay (x i) (y i) (s i), col i))) : Ord col x y Ξ := by
  intro b l hl
  constructor
  · refine ord_of_sound h hS ?_ hl
    have e1 : (fun i => (x i, col i)) = fun i => (partWay (x i) (y i) 0, col i) := by
      funext i; unfold partWay; simp
    rw [e1]
    exact hs (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  · obtain ⟨z, hz, hne⟩ : ∃ z : Fin n → ℝ × ℝ, z l = y l ∧ ∀ j, j ≠ l → z j = x j :=
      ⟨Function.update x l (y l), Function.update_self .., fun j hj => Function.update_of_ne hj ..⟩
    have hi : z l = partWay (x l) (y l) 1 := by rw [hz]; unfold partWay; simp
    have hT := h.moved (.inl hS) zero_le_one le_rfl hi hne
    have hSz := serve_move h hT hS zero_le_one le_rfl hi hne
    have h1 : Sound n (palette col) (Finset.univ.image fun i => (z i, col i)) := by
      have e1 : (fun i => (z i, col i)) = fun i => (partWay (x i) (y i) (if i = l then 1 else 0), col i) := by
        funext i
        by_cases hil : i = l
        · subst hil; rw [hi, ite_eq_left rfl]
        · rw [hne i hil, ite_eq_right hil]; unfold partWay; simp
      rw [e1]
      exact hs (fun i => if i = l then 1 else 0) (fun i => by split_ifs <;> norm_num)
    have hord := ord_of_sound hT hSz h1 ((h.same_lead hT).2 hl)
    intro f hf ho s a a' he f' hf' ho' hlt
    have := hord f ((h.same_foll hT).2 hf) (by rw [h.same_abs hT hf]; exact ho) s a a'
      (by rw [h.same_signal hT hf, hz]; exact he) f' ((h.same_foll hT).2 hf') (by rw [h.same_abs hT hf']; exact ho')
      (by rw [h.same_abs hT hf, h.same_abs hT hf']; exact hlt)
    rwa [hne f' (fun e' => h.not_foll hl (e' ▸ hf'))] at this

/-! ## One *Look* -/

theorem ord_look {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) (hO : Ord col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) (hl : Leads x b i)
    (ht : Three.LeaderStep σ n (palette col) Q b (x i).1 t) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hi : y' i = partWay (x i) t β) (hne : ∀ j, j ≠ i → y' j = y j) : Ord col x y' Ξ := by
  intro b' l hl'
  refine ⟨(hO b' l hl').1, ?_⟩
  by_cases hli : l = i
  swap
  · rw [hne l hli]; exact (hO b' l hl').2
  subst hli
  obtain rfl := h.lead_base hl hl'
  rw [hi]
  rcases serve_lead_dest h hS hQ h0 todo hl ht with
    e1 | ⟨-, f, hf, ho, s, s', s0, s1, s0', s1', ex, et, -, -⟩
  · rw [e1, mix_self]; exact (hO b l hl).1
  have ep : partWay (x l) t β = onWay b Ξ (signalFor col x b Ξ f) (s + β * (s' - s)) := by
    rw [← mix_onWay, ← ex, ← et]
  rw [ep]
  refine ordAt_ray h hl.1 hf ho (by nlinarith) (by nlinarith) fun hp => ?_
  rcases s0.eq_or_lt with e1 | hs
  swap
  · exact (hO b l hl).1 f hf ho s hs s1 ex
  subst e1
  have hs' : 0 < s' := by
    rcases s0'.eq_or_lt with e1 | p
    · rw [← e1] at hp; simp at hp
    · exact p
  rw [onWay_zero] at ex
  have hx0 : (x l).1 = b ∧ 0 = Ξ := ⟨congrArg Prod.fst ex, h0.symm.trans (congrArg Prod.snd ex)⟩
  have hbad : t = x l → Clear col x b Ξ f := by
    intro e1
    obtain ⟨-, -, -, -, -, zb, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hf ho s0' s1'
    exact absurd (zb (by rw [← et, e1, ex])) hs'.ne'
  rcases Three.leader_signal h hS hQ h0 todo hl ht with
    e1 | ⟨-, ⟨-, q, hq, hqt, hfirst, e1⟩ | ⟨-, e1⟩⟩ | ⟨hnb, -⟩
  · exact hbad e1
  · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
    have e2 : t = signalFor col x b Ξ g := e1
    obtain ⟨-, rfl⟩ := h.signal_inj hl.1 hf ho hqt.1 hqt.2.1 s0' s1' (et.symm.trans e2)
    intro f' hf' ho' hlt
    by_contra hr
    rcases hfirst _ (hQ.mem (fun e' => h.not_foll hl (e' ▸ hf'))) ⟨hf', ho', hr⟩ with k | ⟨k, -⟩
    · exact lt_asymm hlt k
    · exact hlt.ne' k
  · exact hbad (e1.trans (Prod.ext rfl h0.symm))
  · exact absurd hx0 hnb

/-- **In an orderly state the third and the fifth revision have the same grid step.** -/
theorem look_same {i : Fin n} {Q : GridView m} {t : ℝ × ℝ} (h : Team x col e) (hC : Orderly col x y Ξ)
    (hQ : Sight x col i Q) (h0 : (x i).2 = 0) :
    GridStep σ n (palette col) Q (x i).1 t ↔ Three.GridStep σ n (palette col) Q (x i).1 t := by
  refine gridStep_same (mem_palette col i) ?_
  have e1 : insert ((((x i).1, 0) : ℝ × ℝ), col i) Q = Finset.univ.image fun j => (x j, col j) := by
    ext q
    rw [hQ.all h0, Finset.mem_image]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ _, rfl⟩
    · rintro ⟨j, -, rfl⟩; exact ⟨j, rfl⟩
  rw [e1]
  exact orderly_sound h hC

/-- **One *Look* under the grid rules of the fifth revision keeps an orderly state orderly.** -/
theorem orderly_look {i : Fin n} {Q : GridView m} {t : ℝ × ℝ} (h : Team x col e) (hC : Orderly col x y Ξ)
    (hQ : Sight x col i Q) (h0 : (x i).2 = 0) (ht : GridStep σ n (palette col) Q (x i).1 t) (hy : y i = x i)
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : y' i = partWay (x i) t β) (hne : ∀ j, j ≠ i → y' j = y j) :
    Orderly col x y' Ξ := by
  have ht := (look_same h hC hQ h0).1 ht
  have hC' : ((Serve col x y Ξ ∧ Ord col x y Ξ) ∧ ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) ∨
      Finish col x y Ξ := by
    rcases hC with hS | hF
    · by_cases todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f
      · exact .inl ⟨hS, todo⟩
      · exact .inr (serve_finish hS.1 todo)
    · exact .inr hF
  rcases ht with ⟨hu, ht⟩ | ⟨-, b, hb, hw, ht⟩
  · rcases hC' with ⟨⟨hS, hO⟩, todo⟩ | hF
    · refine .inl ⟨serve_foll h hS hQ h0 todo hu.foll ht hy b0 b1 hi hne, fun b l hl => ⟨(hO b l hl).1, ?_⟩⟩
      rw [hne l (fun e' => h.not_foll hl (by rw [e']; exact hu.foll))]
      exact (hO b l hl).2
    · exact .inr (finish_foll h hF hQ h0 hu.foll ht hy b0 b1 hi hne)
  · rcases hC' with ⟨⟨hS, hO⟩, todo⟩ | hF
    · exact .inl ⟨serve_lead h hS hQ h0 todo ⟨hb, hw⟩ ht hy b0 b1 hi hne,
        ord_look h hS hO hQ h0 todo ⟨hb, hw⟩ ht b0 b1 hi hne⟩
    · exact .inr (finish_lead h hF hQ h0 ⟨hb, hw⟩ ht hy b0 b1 hi hne)

/-! ## Clean states are the orderly ones -/

/-- **A clean state is an orderly state of a frame with every leader near its base.** -/
theorem clean_iff {α c : ℝ} {p g : Fin n → P} (hn : 5 ≤ n) (h2 : ∃ i j, col i ≠ col j)
    (hc : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : Clean α c p g col ↔
      Framed α c p g ∧ (∀ b l, Leads (shape n α c p) b l → Near (shape n α c p l).1 b) ∧
        ∃ Ξ, Orderly col (shape n α c p) (shape n α c g) Ξ := by
  constructor
  · rintro ⟨⟨hF, hN, Ξ, hC⟩, hs⟩
    obtain ⟨hα, e, he⟩ := id hF
    have hT := team_of (col := col) hn h2 hc (fun i => (he i).1) hN
    exact ⟨hF, hN, Ξ, hC.imp (fun a => ⟨a, ord_of_stops hT a hs⟩) id⟩
  · rintro ⟨hF, hN, Ξ, hC⟩
    obtain ⟨hα, e, he⟩ := id hF
    have hT := team_of (col := col) hn h2 hc (fun i => (he i).1) hN
    refine ⟨⟨hF, hN, Ξ, hC.imp And.left id⟩, fun s hs => ?_⟩
    obtain ⟨h1, h2⟩ := orderly_stop hT hC hs
    exact orderly_sound h1 h2

end grid

/-! ## A clean state -/

/-- **There is a clean state** with five robots and two colours: all robots wait on their columns on one level. -/
theorem clean_witness : ∃ (p : Fin 5 → P) (col : Fin 5 → Fin 2), (∃ i j, col i ≠ col j) ∧
    (∀ i, ∃ j, j ≠ i ∧ col j = col i) ∧ Clean 1 0 p p col := by
  have hodd : Odd 5 := by decide
  have hh : half 5 = 2 := by unfold half; norm_num
  have h2 : ∃ i j, (![0, 1, 0, 1, 0] : Fin 5 → Fin 2) i ≠ ![0, 1, 0, 1, 0] j := ⟨0, 1, by decide⟩
  have hc : ∀ i, ∃ j, j ≠ i ∧ (![0, 1, 0, 1, 0] : Fin 5 → Fin 2) j = ![0, 1, 0, 1, 0] i := by decide
  obtain ⟨p, p0, p1⟩ : ∃ p : Fin 5 → P, (∀ i, p i 0 = ((i : ℕ) : ℝ) - 2) ∧ ∀ i, p i 1 = 0 :=
    ⟨fun i => !₂[((i : ℕ) : ℝ) - 2, 0], fun i => by simp, fun i => by simp⟩
  refine ⟨p, _, h2, hc, (clean_iff le_rfl h2 hc).2 ?_⟩
  have hfo : ∀ i, fold 5 ((p i 0 - 0) / 1) = ((i : ℕ) : ℝ) - half 5 := fun i => by
    rw [fold_odd hodd, hh, p0]; ring
  have sh : ∀ i, shape 5 1 0 p i = (((i : ℕ) : ℝ) - half 5, 0) := fun i =>
    Prod.ext (hfo i) (by show (p i 1 - 0) / 1 = 0; rw [p1]; norm_num)
  have cell : ∀ i : Fin 5, FCol 5 i (fold 5 ((p i 0 - 0) / 1)) := fun i => by
    rw [hfo]
    by_cases hb : Base 5 (((i : ℕ) : ℝ) - half 5)
    · exact .inl ⟨hb, Two.wide_self _⟩
    · exact .inr ⟨hb, rfl⟩
  have hN : ∀ b l, Leads (shape 5 1 0 p) b l → Near (shape 5 1 0 p l).1 b := by
    rintro b l ⟨hb, hw⟩
    obtain ⟨k, -, rfl, hk⟩ := fcol_of_wide le_rfl hb hw
    have e1 : (l : ℕ) = k := (cell l).index le_rfl hk
    rw [sh, ← e1]
    unfold Near; simp
  have hT := team_of (e := Equiv.refl _) le_rfl h2 hc cell hN
  have hF : ∀ i : Fin 5, i ≠ 2 → Foll 5 (shape 5 1 0 p i).1 := by
    intro i hi
    refine hT.foll_iff.2 fun hb => hi ?_
    have h4 : ((i : ℕ) : ℝ) - half 5 = 0 := (base_odd hodd).1 hb
    rw [hh] at h4
    have h5 : ((i : ℕ) : ℝ) = (2 : ℕ) := by push_cast; linarith
    exact Fin.ext (by exact_mod_cast h5)
  have hL : ∀ b l, Leads (shape 5 1 0 p) b l → shape 5 1 0 p l = (b, 0) := by
    intro b l hl
    have e1 : b = ((l : ℕ) : ℝ) - half 5 := (hT.lead_iff.1 hl).2
    rw [sh, e1]
  refine ⟨⟨one_pos, Equiv.refl _, fun i => ⟨cell i, cell i⟩⟩, hN, 0, .inl ⟨⟨?_, fun f _ => ?_, fun b l hl => ?_⟩,
    fun b l hl => ?_⟩⟩
  · exact ⟨0, 1, hF 0 (by decide), hF 1 (by decide), by decide⟩
  · exact ⟨rfl, .inl ⟨rfl, .inl (by rw [sh])⟩⟩
  · exact ⟨0, hF 0 (by decide), Team.not_own_odd hodd hl.1 _, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one,
      by rw [onWay_zero]; exact hL b l hl, by rw [onWay_zero]; exact hL b l hl, fun hc => absurd hc (lt_irrefl _),
      fun hc => absurd hc (lt_irrefl _)⟩
  · rw [hL b l hl]; exact ⟨ordAt_base hT hl.1, ordAt_base hT hl.1⟩

/-! ## One event of a run of the fifth revision -/

/-- With distinct abscissae, two colours and at least five robots, one of three rules applies. -/
theorem rule_cases {n m : ℕ} (hn : 5 ≤ n) {p : Fin n → P} {col : Fin n → Fin m} {i : Fin n} {O : Seen m}
    (hv : Two.ViewOf p col i O) (h2 : ∃ i j, col i ≠ col j) (hx : Function.Injective fun i => p i 0)
    {σ : ℝ} {D : P} (h : Step σ (p i) O D) :
    (Two.Uneven n p ∧ Line (p i) O D) ∨ (¬ Two.Uneven n p ∧
      ((∃ α c, InFrame n α c (Finset.univ.image p)) ∧ OnFrame σ (p i) O D ∨
        (¬ ∃ α c, InFrame n α c (Finset.univ.image p)) ∧ Rise (p i) O D)) :=
  MobilityMatters.Survey.Separation.Shared.rule_cases_of hn hv h2 hx h (fun {_ _ _ _} => Iff.rfl)

/-- **The grid rules in folded units, heights from `0`**, for the fifth revision. -/
theorem step_units {w : SepWorld}
    (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ} {p g : Fin w.1.n → P}
    (hFr : Framed α c p g) {e : Fin w.1.n ≃ Fin w.1.n}
    (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α)))
    {i : Fin w.1.n} {σ : ℝ} {D : P} {O : Seen w.1.m} (hv : Two.ViewOf p w.1.col i O)
    (hσ : σ = 1 ∨ σ = -1) (hun : ¬ Two.Uneven w.1.n p) (hB : ¬ Broken w.1.n α c (Finset.univ.image p))
    (hD : Step σ (p i) O D) : ∃ Q s, Sight (lower (shape w.1.n α c p i).2 (shape w.1.n α c p)) w.1.col i Q ∧
      GridStep σ w.1.n (palette w.1.col) Q (shape w.1.n α c p i).1 s ∧
      spot w.1.n α c (p i 1) D = s ∧ FCol w.1.n (e i) (fold w.1.n ((D 0 - c) / α)) := by
  exact step_units_of (w := w) Step GridStep (by
    intro p col i O hv h2 hx σ D hD
    rcases rule_cases hn hv h2 hx hD with ⟨hu, hL⟩ | ⟨-, ⟨-, hG⟩ | ⟨hno, hR⟩⟩
    · exact .inl ⟨hu, hL⟩
    · obtain ⟨α', c', hin', z, hz, hu⟩ := hG
      exact .inr (.inl ⟨α', c', hin', z, hz, hu⟩)
    · exact .inr (.inr ⟨hno, hR⟩)) gridStep_cell hn h2 hFr he hv hσ hun hB hD

section events

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **What a robot aims at after a *Look***: a point between its place and the destination `D` of the rules. -/
theorem stop_dest {adv : PlaneAdv w.1.n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {p : Fin w.1.n → P} (hp : Function.Injective p) (i : Fin w.1.n) :
    ∃ (σ : ℝ) (D : P) (β : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 ≤ β ∧ β ≤ 1 ∧
      (∀ k, Two.stopBy program δ adv (fun j => (p j, w.1.col j)) i k = p i k + β * (D k - p i k)) ∧
      Step σ (p i) (othersOf (fun j => (p j, w.1.col j)) i) D := by
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (p j, w.1.col j) with hcfg
  have hmv : NonRigidMove δ (p i) (worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i))
      (Two.stopBy program δ adv cfg i) := by
    have h := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl adv cfg i (program.dest w.1.m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look adv cfg i)))
    rw [program_look δ adv cfg i hF] at h
    exact h
  have hσ : (adv.frames i).R 0 0 = 1 ∨ (adv.frames i).R 0 0 = -1 :=
    (AxisMap.ofFrame (adv.frames i) (hF i)).hε
  obtain ⟨β, h0, h1, hb⟩ := Two.Pre.seg hmv.1
  exact ⟨_, _, β, hσ, h0, h1, hb, worldDest_spec hσ (scene_of_world w.2 hp i)⟩

/-- **One event of an admitted run**: nothing changes, one robot advances towards its target, or a waiting
robot looks and gets a target between its place and the destination of the rules. -/
theorem run_event (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hp : Function.Injective (r.posAt t)) :
    (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
      (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
        r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
      ∃ i z, ∃ (σ : ℝ) (D : P) (β : ℝ) (O : Seen w.1.m), aimAt r t i = r.posAt t i ∧
        r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = Function.update (aimAt r t) i z ∧
        Two.ViewOf (r.posAt t) w.1.col i O ∧ Scene (r.posAt t i) (w.1.col i) O ∧ (σ = 1 ∨ σ = -1) ∧
        0 ≤ β ∧ β ≤ 1 ∧ (∀ k, z k = r.posAt t i k + β * (D k - r.posAt t i k)) ∧
        Step σ (r.posAt t i) O D := by
  have hc := coloured_at hr t
  obtain ⟨-, hcase⟩ := Two.run_casesBy program w.junk (r.state t) hc (r.adv t) (r.ev t)
    (r.state (t + 1)) rfl
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧
      aimAt r (t + 1) = Function.update (aimAt r t) i
        (Two.stopBy program δ (r.adv t) (r.state t).seen i)) at hcase
  rcases hcase with h | h | ⟨i, hph, hpos, hg⟩
  · exact .inl h
  · exact .inr (.inl h)
  have hidle : aimAt r t i = r.posAt t i := by
    show Two.aimBy program (r.state t) i = _
    unfold Two.aimBy; rw [hph]; rfl
  have e : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
    funext j
    exact Prod.ext rfl (hc j).1
  rw [e] at hg
  obtain ⟨σ, D, β, hσ, h0, h1, hz, hD⟩ := stop_dest (hr.2.2.left t) hp i
  exact .inr (.inr ⟨i, _, σ, D, β, _, hidle, hpos, hg, Two.viewOf hp w.2.2.2 i,
    scene_of_world w.2 hp i, hσ, h0, h1, hz, hD⟩)

/-- **One event keeps the frame invariant**, with the same `α` and `c`. -/
theorem framed_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {t : ℕ} {α c : ℝ} (h : Framed α c (r.posAt t) (aimAt r t)) :
    Framed α c (r.posAt (t + 1)) (aimAt r (t + 1)) := by
  have hF := h.isFrame
  have hx := h.inj hn
  obtain ⟨hα, e, he⟩ := h
  rcases run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e)) with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
  · rw [hp, hg]; exact ⟨hα, e, he⟩
  · rw [hp, hg]
    refine ⟨hα, e, fun j => ⟨?_, (he j).2⟩⟩
    by_cases hj : j = i
    · subst hj
      obtain ⟨β, h0, h1, eq⟩ := Two.Pre.seg hq
      rw [Function.update_self, eq 0]
      exact plane_between hn hα (he j).1 (he j).2 (on_way h0 h1)
    · rw [Function.update_of_ne hj]; exact (he j).1
  · rw [hp, hg]
    refine ⟨hα, e, fun j => ⟨(he j).1, ?_⟩⟩
    by_cases hj : j = i
    swap
    · rw [Function.update_of_ne hj]; exact (he j).2
    subst hj
    rw [Function.update_self, hz 0]
    refine plane_between hn hα (he j).1 ?_ (on_way h0 h1)
    rcases rule_cases hn hv h2 hx hD with ⟨hu, hL⟩ | ⟨-, ⟨-, hG⟩ | ⟨-, hR⟩⟩
    · -- rule C: the centre of the cell, or no move
      obtain ⟨L, R, k, hk⟩ := Two.OnRow.start hn hx hu.1
      obtain ⟨-, a, ha, b, hb, hab, s, hs, hD0⟩ := hL
      rw [hv.pos_eq] at ha hb hab hs
      obtain rfl := hk.spot hn hab ha hb hs
      rcases hD0 with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e']
      · exact (he j).1
      · exact row_places hn hα (fun i => (he i).1) hk j
    · -- the grid rules
      have hw : worldDest σ (r.posAt t j) O = D := step_unique hσ hsc (worldDest_spec hσ hsc) hD
      have := worldDest_cell hσ hsc (by rw [hv.card]; exact hn) (α := α) (c := c)
        (by rw [hv.card, hv.pos_eq]; exact hF) (by rw [hw]; exact hG) (i := e j)
        (by rw [hv.card]; exact (e j).isLt) (by rw [hv.card]; exact (he j).1)
      rwa [hv.card, hw] at this
    · -- rule B
      rw [hR.1]; exact (he j).1

end events

/-- **Every event keeps a clean state clean**, for the fifth revision. -/
theorem clean_keeps : CleanKeeps := by
  intro δ _ w r hr hn h2 α c t hC
  obtain ⟨hFr, hN, Ξ, hC⟩ := (clean_iff hn h2 w.2.2.2).1 hC
  refine (clean_iff hn h2 w.2.2.2).2 ⟨framed_succ hr hn h2 hFr, ?_⟩
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  have hT := team_of (col := w.1.col) hn h2 w.2.2.2 (fun i => (he i).1) hN
  rcases run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e)) with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hD⟩
  · rw [hp, hg]; exact ⟨hN, Ξ, hC⟩
  · -- one robot advances
    obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
    have hmix : shape w.1.n α c (r.posAt (t + 1)) i =
        partWay (shape w.1.n α c (r.posAt t) i) (shape w.1.n α c (aimAt r t) i) β := by
      unfold shape
      rw [hp, Function.update_self]
      exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
    have hne : ∀ j, j ≠ i → shape w.1.n α c (r.posAt (t + 1)) j = shape w.1.n α c (r.posAt t) j := fun j hj => by
      unfold shape; rw [hp, Function.update_of_ne hj]
    obtain ⟨hT', hC'⟩ := orderly_move hT hC b0 b1 hmix hne
    exact ⟨fun b l hl => hT'.lead_near hl, Ξ, by rw [hg]; exact hC'⟩
  · -- one robot looks
    refine ⟨by rw [hp]; exact hN, ?_⟩
    have hC3 := hC.imp And.left id
    -- rule C does not apply
    have hun : ¬ Two.Uneven w.1.n (r.posAt t) := by
      rintro ⟨hlev, hno⟩
      refine hno ⟨α, c, equi_of_cells hα hn (fun i => (he i).1) fun j => ?_⟩
      have hlev' : ∀ a b, (shape w.1.n α c (r.posAt t) a).2 = (shape w.1.n α c (r.posAt t) b).2 := fun a b => by
        unfold shape spot; simp only; rw [hlev a b]
      rcases hT.foll_or j with hf | ⟨b, hl⟩
      · exact hT.abs_foll hf
      · exact (level_home hT hC3 hlev' hl).trans (hT.lead_iff.1 hl).2
    -- the break is not complete
    have hB : ¬ Broken w.1.n α c (Finset.univ.image (r.posAt t)) := by
      intro hB
      obtain ⟨b, hb⟩ := Team.base_ex w.1.n
      obtain ⟨l, hl⟩ := hT.lead_ex hb
      have h1 := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hb hl.2).1
      have h3 := hT.lead_near hl
      unfold Near at h3
      have h1 : |(shape w.1.n α c (r.posAt t) l).1 - b| = 1 / 2 := h1
      rw [h1] at h3; norm_num at h3
    obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hun hB hD
    -- heights from the robot that looks
    obtain ⟨v, hvdef⟩ : ∃ v, v = (shape w.1.n α c (r.posAt t) i).2 := ⟨_, rfl⟩
    rw [← hvdef] at hQ
    have low : ∀ (p : Fin w.1.n → P) j, lower v (shape w.1.n α c p) j = spot w.1.n α c (r.posAt t i 1) (p j) := by
      intro p j
      rw [hvdef]
      unfold lower shape spot
      refine Prod.ext rfl ?_
      simp only; ring
    have hTl : Team (lower v (shape w.1.n α c (r.posAt t))) w.1.col e := ⟨hn, hT.cell, h2, w.2.2.2⟩
    have hlook := orderly_look (y' := lower v (shape w.1.n α c (aimAt r (t + 1)))) (σ := σ) (t := s) (β := β) hTl
      (orderly_shift v hC) hQ (by show (shape w.1.n α c (r.posAt t) i).2 - v = 0; rw [hvdef]; ring) hs
      (by rw [low, low, hi]) b0 b1
      (by
        rw [low, low, hg, Function.update_self, ← eD]
        exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz)
      (fun j hj => by rw [low, low, hg, Function.update_of_ne hj])
    refine ⟨Ξ - v - -v, ?_⟩
    rw [hp]
    have := orderly_shift (-v) hlook
    rwa [lower_lower, lower_lower] at this

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five
