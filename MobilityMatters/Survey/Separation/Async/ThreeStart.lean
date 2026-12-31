module

public import MobilityMatters.Survey.Separation.Async.ThreeClean
public import MobilityMatters.Survey.Separation.Async.ThreeKeep
public import MobilityMatters.Survey.Separation.Shared.DupStepUnits

@[expose] public section

/-!
# Third revision for `separation/async`: from a start that is a frame

Hub task: a piece of #6969.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own third revision**
(`Async/RevisedThree.lean`, task 6925), never the printed one, and the statements are ours about it.  No survey row is
booked.

The start can hold signals and rows that belong together only in part.

| source | Lean | status |
|---|---|---|
| p. 188, the entry of the service: leaders on their way to `(b, Ξ)` inside the half discs (ours) | `Attend`, `Entry` | DEFINED |
| p. 188, what a robot sees in the entry satisfies `Serving` (ours) | `Attend.serving` | PROVED |
| p. 187, a *Look* of a follower, of a leader, in the entry (ours) | `Attend.foll_dest`, `Attend.lead_dest` | PROVED |
| p. 187, the grid rules of a run in folded units, for any frame (ours) | `step_units` | PROVED |
| p. 188, every event keeps the entry until it is the service (ours) | `entry_succ` | PROVED |
| p. 188, from the entry to a clean state in `N + 1` epochs, `α/3 ≤ N δ` (ours) | `entry_clean` | PROVED |

The statements marked PROVED assume an admitted run (or one view of a frame), `5 ≤ n` and two colours; `entry_clean`
assumes the state `Entry` at its first moment.

**`StartLeads` (`Async/ThreeClean.lean`) is NOT PROVED**, here or elsewhere, and it is not refuted.  Missing is that a
start that is a frame comes to `Entry`, to the final phase, to a level row or to a break in `O(epochs)` epochs.  The
work on it stopped because `P5_settle`, for which it was meant, is false (`not_P5_settle` in
`Async/ThreeBreakRefuted.lean`).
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

/-! ## The entry of the service -/

/-- The leader `l` is on the ray of one follower, as in `Serve`. -/
def Rides {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l : Fin n) : Prop :=
  ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ,
    0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ x l = onWay b Ξ (signalFor col x b Ξ f) s ∧
      y l = onWay b Ξ (signalFor col x b Ξ f) s' ∧
      (s < s' → (x f).2 ≠ rowOf col Ξ f) ∧ (s' < s → (x f).2 = rowOf col Ξ f)

/-- The leader `l` is strictly inside the lower half disc about `(b, Ξ)`, off its base column but not outside its
base, and it stays or goes straight to `(b, Ξ)`. -/
def Homeward {n : ℕ} (x y : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l : Fin n) : Prop :=
  (x l).2 < Ξ ∧ ((x l).1 - b) ^ 2 + ((x l).2 - Ξ) ^ 2 < 1 / 9 ∧ (x l).1 ≠ b ∧
    ¬ Outside b (x l).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ y l = onWay b Ξ (x l) s

/-- **The entry of the service**: as `Serve`, but a leader may still be on its way to `(b, Ξ)` from any point
inside its half disc. -/
structure Attend {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop where
  two : ∃ f f', Foll n (x f).1 ∧ Foll n (x f').1 ∧ col f ≠ col f'
  foll : ∀ f, Foll n (x f).1 → (y f).1 = (x f).1 ∧
    ((y f = x f ∧ ((x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f)) ∨
      (rowOf col Ξ f ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ Ξ ∧
        ∃ b l, Leads x b l ∧ Own b (x f).1 ∧ x l = signalFor col x b Ξ f ∧ y l = x l))
  lead : ∀ b l, Leads x b l → Rides col x y Ξ b l ∨ Homeward x y Ξ b l

/-- If every leader is on a ray, the entry is over. -/
theorem Attend.serve {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ : ℝ}
    (hA : Attend col x y Ξ) (h : ∀ b l, Leads x b l → Rides col x y Ξ b l) :
    Serve col x y Ξ := ⟨hA.two, hA.foll, h⟩

/-- A leader at `(b, Ξ)` that stays there is on every ray. -/
theorem rides_home {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) {l : Fin n} (hl : Leads x b l) (h1 : x l = (b, Ξ)) (h2 : y l = (b, Ξ)) :
    Rides col x y Ξ b l := by
  obtain ⟨f, hf, ho, -⟩ := h.served_ne hl.1 l
  exact ⟨f, hf, ho, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero, h1],
    by rw [onWay_zero, h2], fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

theorem Attend.disc {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) {l : Fin n} (hl : Leads x b l) :
    (x l).2 ≤ Ξ ∧ |(x l).1 - b| ^ 2 + ((x l).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧ ((x l).1 = b → (x l).2 = Ξ) := by
  rcases hA.lead b l hl with ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ | ⟨a1, a2, a3, -⟩
  · obtain ⟨-, -, a1, -, a2, a3, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hf ho s0 s1
    rw [ex]
    refine ⟨a1, by rw [a2]; nlinarith, fun e' => ?_⟩
    rw [a3 e', onWay_zero]
  · refine ⟨a1.le, ?_, fun h => absurd h a3⟩
    rw [sq_abs]; linarith

/-- A leader strictly inside the half disc is at no signal point under `Ξ`. -/
theorem Homeward.not_sig {n : ℕ} {x y : Fin n → ℝ × ℝ} {Ξ b : ℝ}
    {l : Fin n} (hH : Homeward x y Ξ b l) (hb : Base n b) {v : ℝ}
    (hv : OnCol n v) (ho : Own b v) (hf : Foll n v) {κ k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ κ) :
    x l ≠ sig n κ b Ξ v k := by
  intro hs
  obtain ⟨-, a2, -⟩ := hH
  obtain ⟨σ', a, d, hσ, -, -, hc, -, e'⟩ := sig_form hb hv ho hf k1 k2
  rw [hs, e' Ξ] at a2
  have hσ2 : σ' ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have : (b + σ' * a - b) ^ 2 + (Ξ - d - Ξ) ^ 2 = σ' ^ 2 * a ^ 2 + d ^ 2 := by ring
  simp only at a2
  rw [this, hσ2, one_mul, hc] at a2
  exact lt_irrefl _ a2

/-- A leader of the entry that stands at a signal point under `Ξ` is on a ray, at its end, and the signal is
right. -/
theorem Attend.decode {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) {l g : Fin n} (hl : Leads x b l)
    (hg : Foll n (x g).1) (hog : Own b (x g).1) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hs : x l = sig n (palette col).card b Ξ (x g).1 k) : k = rk (palette col) (col g) ∧
      x l = signalFor col x b Ξ g ∧ ∃ s', 0 ≤ s' ∧ s' ≤ 1 ∧ y l = onWay b Ξ (signalFor col x b Ξ g) s' ∧
        (s' < 1 → (x g).2 = rowOf col Ξ g) := by
  rcases hA.lead b l hl with ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, ey, -, c2⟩ | hH
  · obtain ⟨rfl, rfl, ek⟩ := h.way_decode hl.1 hf ho hg hog s0 s1 k1 k2 (ex.symm.trans hs)
    exact ⟨ek, by rw [ex, onWay_one], s', s0', s1', ey, c2⟩
  · exact absurd hs (hH.not_sig hl.1 (h.onCol hg) hog hg k1 k2)

theorem Attend.inside {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) {l : Fin n} (hl : Leads x b l) :
    ¬ Outside b (x l).1 := by
  rcases hA.lead b l hl with ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ | ⟨-, -, -, a, -⟩
  · rw [ex]; exact (h.way_facts hl.1 hf ho s0 s1).2.1
  · exact a

/-- What a robot sees in the entry of the service satisfies `Serving`. -/
theorem Attend.serving {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) {R : GridView m}
    (hR : ∀ q, q ∈ R ↔ ∃ j, q = (x j, col j)) (todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) :
    Serving n (palette col) R Ξ := by
  have mem : ∀ j, (x j, col j) ∈ R := fun j => (hR _).2 ⟨j, rfl⟩
  refine ⟨h.n5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨j, rfl⟩ := (hR q).1 hq
    exact ⟨e j, (e j).isLt, h.cell j⟩
  · intro k hk
    refine ⟨_, mem (e.symm ⟨k, hk⟩), ?_⟩
    have := h.cell (e.symm ⟨k, hk⟩)
    rwa [Equiv.apply_symm_apply] at this
  · intro q hq q' hq' k hk hk'
    obtain ⟨j, rfl⟩ := (hR q).1 hq
    obtain ⟨j', rfl⟩ := (hR q').1 hq'
    have a := (h.cell j).index hk.near
    have a' := (h.cell j').index hk'.near
    rw [e.injective (Fin.ext (a.trans a'.symm))]
  · ext c
    constructor
    · intro hc
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨j, rfl⟩ := (hR q).1 hq
      exact mem_palette col j
    · intro hc
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_image.2 ⟨_, mem j, rfl⟩
  · obtain ⟨a, a', haa⟩ := h.two
    exact Finset.one_lt_card.2 ⟨_, mem_palette col a, _, mem_palette col a', haa⟩
  · intro q hq
    obtain ⟨j, rfl⟩ := (hR q).1 hq
    obtain ⟨j', hne, hc⟩ := h.twice j
    refine ⟨_, mem j', fun e' => hne ?_, hc⟩
    have e1 : (x j').1 = (x j).1 := congrArg (fun q : (ℝ × ℝ) × Fin m => q.1.1) e'
    have a := h.cell j'
    rw [e1] at a
    exact e.injective (Fin.ext (a.index (h.cell j).near))
  · intro q hq b hb hn
    obtain ⟨l, rfl⟩ := (hR q).1 hq
    exact hA.disc h ⟨hb, wide_of_near hn⟩
  · intro q hq hf
    obtain ⟨f, rfl⟩ := (hR q).1 hq
    obtain ⟨-, ⟨-, hg⟩ | ⟨c1, c2, c3, b, l, hl, ho, ex, -⟩⟩ := hA.foll f hf
    · exact .inl hg
    by_cases hg : Good (palette col) Ξ (x f, col f)
    · exact .inl hg
    unfold Good at hg
    push Not at hg
    refine .inr ⟨lt_of_le_of_ne (c1.trans c2) (Ne.symm hg.2), lt_of_le_of_ne c3 hg.1, b, hl.1, _, mem l,
      h.lead_near hl, ex, rk_pos (mem_palette col f), rk_le _ _, ho, hf, fun q hq hqf hqo hne => ?_⟩
    obtain ⟨g, rfl⟩ := (hR q).1 hq
    by_contra hgg
    unfold Good at hgg
    push Not at hgg
    obtain ⟨-, ⟨-, hg'⟩ | ⟨-, -, -, b', l', hl', ho', ex', -⟩⟩ := hA.foll g hqf
    · exact hg'.elim hgg.1 hgg.2
    obtain rfl := own_unique hl.1 hl'.1 (h.onCol hqf) hqo ho'
    obtain rfl := h.lead_one hl hl'
    rw [ex, ← onWay_one b Ξ (signalFor col x b Ξ f)] at ex'
    exact hne (by rw [(h.signal_inj hl.1 hf ho hqf hqo zero_le_one le_rfl ex').2])
  · intro q hq b hb hn q' hq' k hs
    obtain ⟨l, rfl⟩ := (hR q).1 hq
    obtain ⟨g, rfl⟩ := (hR q').1 hq'
    obtain ⟨hs1, k1, k2, hog, hg, -⟩ := hs
    exact (hA.decode h ⟨hb, wide_of_near hn⟩ hg hog k1 k2 hs1).1
  · obtain ⟨f, hf, hr⟩ := todo
    exact ⟨_, mem f, hf, hr⟩

/-- The signals of the entry are those under `Ξ`, also when all followers are on their rows. -/
theorem Attend.signal {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) (rest : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f)
    {Q : GridView m} {l g : Fin n} (hl : Leads x b l) {Ξ' : ℝ} {k : ℕ}
    (hs : Signals n (palette col) Q b (x l) Ξ' (x g) k)
    (hin : ∀ r, Foll n (x r).1 → r ≠ g → (x r, col r) ∈ Q) :
    Ξ' = Ξ ∧ k = rk (palette col) (col g) := by
  obtain ⟨hs1, k1, k2, hog, hg, hgood⟩ := hs
  obtain ⟨σ', a, d, hσ, ha, hd, hc, -, e'⟩ := sig_form hl.1 (h.onCol hg) hog hg k1 k2
  obtain ⟨a1, a2, -⟩ := hA.disc h hl
  obtain ⟨r, hr, hro, hrg⟩ := h.served_ne hl.1 g
  have a3 : (x l).2 = Ξ' - d := by rw [hs1, e' Ξ']
  have a4 : |(x l).1 - b| ^ 2 = a ^ 2 := by
    rw [hs1, e' Ξ', sq_abs]
    have hσ2 : σ' ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have : (b + σ' * a - b) ^ 2 = σ' ^ 2 * a ^ 2 := by ring
    simp only
    rw [this, hσ2, one_mul]
  have a5 : (Ξ - (x l).2) ^ 2 ≤ d ^ 2 := by rw [a4] at a2; nlinarith
  have a6 : Ξ - (x l).2 ≤ d := by nlinarith
  have hd' : d < 1 / 3 := by nlinarith
  obtain rfl : Ξ' = Ξ := good_unique (mem_palette col r)
    (hgood _ (hin r hr hrg) hr hro fun e2 => hrg (h.foll_inj hr hg (congrArg Prod.fst e2)))
    (.inr (rest r hr)) (abs_lt.2 ⟨by linarith, by linarith⟩)
  exact ⟨rfl, (hA.decode h hl hg hog k1 k2 hs1).1⟩

/-- The *Look* of a follower in the entry, while one is not on its row. -/
theorem Attend.foll_dest {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ}
    {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (away : ∃ b l, Leads x b l ∧ (x l).1 ≠ b) (hf : Foll n (x i).1)
    (ht : FollowerStep n (palette col) Q (x i).1 t) : t = x i ∨ t = ((x i).1, rowOf col Ξ i) ∧
      ((x i).2 = rowOf col Ξ i ∨ ∃ b l, Leads x b l ∧ Own b (x i).1 ∧ x l = signalFor col x b Ξ i) := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hR := hQ.all h0
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have hin : ∀ q ∈ Q, q ∈ insert ((((x i).1, 0) : ℝ × ℝ), col i) Q := fun q hq => Finset.mem_insert_of_mem hq
  unfold FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨ha, -⟩⟩
  · obtain ⟨b, hb, q, hq, hn, Ξ', k, hs, -, -, rfl⟩ := ht
    obtain ⟨l, hli, rfl⟩ := (hQ q).1 hq
    have hl : Leads x b l := ⟨hb, wide_of_near hn⟩
    by_cases todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f
    · have hv := hA.serving h hR todo
      obtain rfl : Ξ' = Ξ := hv.signal_height hb (hin _ hq) hn (T := ((x i).1, 0)) (h.onCol hf)
        (fun q hq hne => (Finset.mem_insert.1 hq).resolve_left fun e => hne (by rw [e])) hs
      obtain ⟨hs1, k1, k2, hog, -, -⟩ := hs
      obtain ⟨rfl, d2, -⟩ := hA.decode h hl hf hog k1 k2 hs1
      exact .inr ⟨rfl, .inr ⟨b, l, hl, hog, d2⟩⟩
    · push Not at todo
      rw [e0] at hs
      obtain ⟨rfl, rfl⟩ := hA.signal h todo hl hs fun r _ hr => hQ.mem hr
      exact .inr ⟨rfl, .inl (todo i hf)⟩
  · exact .inl e0
  · exact .inl e0
  · obtain ⟨b, l, hl, hne⟩ := away
    exact absurd ⟨b, hl.1, _, hQ.mem fun e' => h.not_foll hl (by rw [e']; exact hf), hl.2, hne⟩ ha

/-- A signal of the entry that a leader reads as live, its own or that of the other leader, is a signal under `Ξ`
of a leader on a ray to a follower that is not on its row. -/
theorem Attend.live {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    {i l : Fin n} {Q : GridView m} {b' : ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (hi : Leads x b i) (hl : Leads x b' l) {Ξ' : ℝ} (hL : Two.Live n (palette col) Q b' (x l) Ξ') :
    Ξ' = Ξ ∧ Rides col x y Ξ b' l ∧ ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f := by
  obtain ⟨q, hq, k, hs, c1, c2⟩ := hL
  obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
  have hg := hs.2.2.2.2.1
  have hg' : Foll n (x g).1 := hg
  have hR := hQ.all h0
  have hgi : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hi (e' ▸ hf)
  by_cases todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f
  · have hv := hA.serving h hR todo
    have hs' : Signals n (palette col) (insert ((((x i).1, 0) : ℝ × ℝ), col i) Q) b' (x l) Ξ' (x g) k := by
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun q hq hqf hqo hne => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd hqf (h.not_foll hi)
      · exact hs.2.2.2.2.2 q hq hqf hqo hne
    obtain rfl : Ξ' = Ξ := hv.signal_height hl.1 ((hR _).2 ⟨l, rfl⟩) (h.lead_near hl) (T := x g) (h.onCol hg')
      (fun q hq _ => hq) hs'
    refine ⟨rfl, ?_, todo⟩
    exact (hA.lead b' l hl).resolve_right fun hH =>
      hH.not_sig hl.1 (h.onCol hg') hs.2.2.2.1 hg' hs.2.1 hs.2.2.1 hs.1
  · exfalso
    push Not at todo
    obtain ⟨rfl, rfl⟩ := hA.signal h todo hl hs fun r hr _ => hQ.mem (hgi hr)
    exact c1.ne' (todo g hg')

/-- **The *Look* of a leader in the entry.**  A leader on a ray stays, or goes on along a ray as in `Serve`; a
leader inside the half disc goes to `(b, Ξ)`, or it is on a ray to a follower that is not served yet. -/
theorem Attend.lead_dest {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    {σ : ℝ} {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0) (hl : Leads x b i)
    (ht : LeaderStep σ n (palette col) Q b (x i).1 t) : (t = x i ∧ Rides col x y Ξ b i) ∨
      (∀ f, Foll n (x f).1 → Own b (x f).1 → x i = signalFor col x b Ξ f → rowOf col Ξ f < (x f).2 →
        (x f).2 ≤ Ξ → False) ∧
      ((∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧
        x i = onWay b Ξ (signalFor col x b Ξ f) s ∧ t = onWay b Ξ (signalFor col x b Ξ f) s' ∧
        (s < s' → (x f).2 ≠ rowOf col Ξ f) ∧ (s' < s → (x f).2 = rowOf col Ξ f)) ∨
        (¬ Rides col x y Ξ b i ∧ Homeward x y Ξ b i ∧ t = (b, Ξ))) := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hR := hQ.all h0
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have hb := hl.1
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  have hd : ∀ {b l}, Leads x b l → (x l).2 ≤ Ξ ∧ |(x l).1 - b| ^ 2 + ((x l).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧
      ((x l).1 = b → (x l).2 = Ξ) := fun hl => hA.disc h hl
  have good_or : ∀ f, Foll n (x f).1 → Good (palette col) Ξ (x f, col f) ∨ (rowOf col Ξ f < (x f).2 ∧ (x f).2 ≤ Ξ ∧
      ∃ b l, Leads x b l ∧ Own b (x f).1 ∧ x l = signalFor col x b Ξ f) := by
    intro f hf
    rcases (hA.foll f hf).2 with ⟨-, hg⟩ | ⟨c1, c2, c3, b, l, hl, ho, ex, -⟩
    · exact .inl hg
    · rcases (c1.trans c2).eq_or_lt with e1 | e1
      · exact .inl (.inr e1.symm)
      · exact .inr ⟨e1, c3, b, l, hl, ho, ex⟩
  -- the followers of a leader without a live signal are good
  have idle : ∀ {b l}, Leads x b l → (¬ ∃ Ξ, Two.Live n (palette col) Q b (x l) Ξ) → ∀ f, Foll n (x f).1 →
      Own b (x f).1 → Good (palette col) Ξ (x f, col f) := by
    intro b l hl hno f hf ho
    refine (good_or f hf).resolve_right ?_
    rintro ⟨g1, g2, b', l', hl', ho', ex⟩
    obtain rfl := own_unique hl.1 hl'.1 (h.onCol hf) ho ho'
    obtain rfl := h.lead_one hl hl'
    refine hno ⟨Ξ, _, hQ.mem (fne hf), _, ⟨ex, rk_pos (mem_palette col f), rk_le _ _, ho, hf,
      fun q hq hqf hqo hne => ?_⟩, g1, g2⟩
    obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
    refine (good_or g hqf).resolve_right ?_
    rintro ⟨-, -, b', l', hl', ho', ex'⟩
    obtain rfl := own_unique hl.1 hl'.1 (h.onCol hqf) hqo ho'
    obtain rfl := h.lead_one hl hl'
    rw [ex, ← onWay_one b Ξ (signalFor col x b Ξ f)] at ex'
    exact hne (by rw [(h.signal_inj hl.1 hf ho hqf hqo zero_le_one le_rfl ex').2])
  unfold LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨Ξ', hL⟩, rfl⟩ | ⟨hl0, ⟨⟨-, hB⟩, -⟩ | ⟨-, ht⟩⟩
  · rw [e0] at hL
    exact .inl ⟨e0, (hA.live h hQ h0 hl hl hL).2.1⟩
  · exfalso
    rcases hB with hB | ⟨q, hq, b', hb', -, hw, hB⟩
    · exact hA.inside h hl hB
    · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      exact hA.inside h ⟨hb', hw⟩ hB
  have hl0' : ¬ ∃ Ξ, Two.Live n (palette col) Q b (x i) Ξ := by rw [← e0]; exact hl0
  have good0 := idle hl hl0'
  have nolive : ∀ f, Foll n (x f).1 → Own b (x f).1 → x i = signalFor col x b Ξ f → rowOf col Ξ f < (x f).2 →
      (x f).2 ≤ Ξ → False := by
    intro f hf ho ex c1 c2
    refine hl0' ⟨Ξ, _, hQ.mem (fne hf), rk (palette col) (col f), ⟨ex, rk_pos (mem_palette col f), rk_le _ _,
      ho, hf, fun q hq hqf hqo _ => ?_⟩, c1, c2⟩
    obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
    exact good0 g hqf hqo
  have side0 : SideOK n (palette col) Q b ((x i).1, 0) Ξ := by
    refine ⟨fun q hq hqf hqo => ?_, ?_⟩
    · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      exact good0 g hqf hqo
    · rw [e0]; exact hd hl
  refine .inr ⟨nolive, ?_⟩
  -- home, if no ray to a follower that is not served leads through the place
  have back : (∀ q ∈ Q, Todo n (palette col) b Ξ q → ¬ OnRay n (palette col) b (x i).1 Ξ q) →
      (∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧
        x i = onWay b Ξ (signalFor col x b Ξ f) s ∧ (b, Ξ) = onWay b Ξ (signalFor col x b Ξ f) s' ∧
        (s < s' → (x f).2 ≠ rowOf col Ξ f) ∧ (s' < s → (x f).2 = rowOf col Ξ f)) ∨
        (¬ Rides col x y Ξ b i ∧ Homeward x y Ξ b i ∧ ((b, Ξ) : ℝ × ℝ) = (b, Ξ)) := by
    intro hno
    by_cases hrd : Rides col x y Ξ b i
    · obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hrd
      refine .inl ⟨f, hf, ho, s, 0, s0, s1, le_rfl, zero_le_one, ex, (onWay_zero _ _ _).symm,
        fun hc => absurd hc (not_lt.2 s0), fun hs => ?_⟩
      by_contra hr
      refine hno _ (hQ.mem (fne hf)) ⟨hf, ho, hr⟩ ⟨s, hs, ?_, ?_⟩
      · show (x i).1 - b = s * ((signalFor col x b Ξ f).1 - b)
        rw [ex]; unfold onWay; simp only; ring
      · show 0 - Ξ = s * ((signalFor col x b Ξ f).2 - Ξ)
        rw [← h0, ex]; unfold onWay; simp only; ring
    · exact .inr ⟨hrd, (hA.lead b i hl).resolve_left hrd, rfl⟩
  have rest0 : (x i).1 = b → (x i).2 = Ξ → ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      0 ≤ s' ∧ s' ≤ 1 ∧ x i = onWay b Ξ (signalFor col x b Ξ f) s ∧
        (((x i).1, 0) : ℝ × ℝ) = onWay b Ξ (signalFor col x b Ξ f) s' ∧
        (s < s' → (x f).2 ≠ rowOf col Ξ f) ∧ (s' < s → (x f).2 = rowOf col Ξ f) := by
    intro h1 h3
    obtain ⟨f, hf, ho, -⟩ := h.served_ne hb i
    exact ⟨f, hf, ho, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact Prod.ext h1 h3,
      by rw [onWay_zero, e0]; exact Prod.ext h1 h3, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  -- the rule SIGNAL
  have sg : SignalStep σ n (palette col) Q b (x i).1 Ξ t →
      (∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧
        x i = onWay b Ξ (signalFor col x b Ξ f) s ∧ t = onWay b Ξ (signalFor col x b Ξ f) s' ∧
        (s < s' → (x f).2 ≠ rowOf col Ξ f) ∧ (s' < s → (x f).2 = rowOf col Ξ f)) ∨
        (¬ Rides col x y Ξ b i ∧ Homeward x y Ξ b i ∧ t = (b, Ξ)) := by
    rintro (⟨⟨u0, v0⟩, ⟨-, q, hq, hqt, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨hnb, ⟨-, q, hq, hqt, ⟨s, s0, r1, r2⟩, rfl⟩ | ⟨hno, rfl⟩⟩)
    · obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
      refine .inl ⟨f, hqt.1, hqt.2.1, 0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, ?_, ?_, fun _ => hqt.2.2,
        fun hc => absurd hc (by norm_num)⟩
      · rw [onWay_zero]; exact Prod.ext u0 (h0.trans v0)
      · rw [onWay_one]; rfl
    · exact .inl (rest0 u0 (h0.trans v0))
    · obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
      have ex : x i = onWay b Ξ (signalFor col x b Ξ f) s := by
        refine Prod.ext ?_ ?_
        · show (x i).1 = b + s * _
          have : (x i).1 - b = s * ((signalFor col x b Ξ f).1 - b) := r1
          linarith
        · show (x i).2 = Ξ + s * _
          have : 0 - Ξ = s * ((signalFor col x b Ξ f).2 - Ξ) := r2
          linarith
      have s1 : s ≤ 1 := by
        obtain ⟨σ', a, d, hσ, -, -, hc, -, e'⟩ := h.signal_form (col := col) hb hqt.1 hqt.2.1
        have h2 := (hd hl).2.1
        have hσ2 : σ' ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rw [ex, e' Ξ, sq_abs] at h2
        have : ((onWay b Ξ (b + σ' * a, Ξ - d) s).1 - b) ^ 2 + ((onWay b Ξ (b + σ' * a, Ξ - d) s).2 - Ξ) ^ 2 =
            s ^ 2 * (σ' ^ 2 * a ^ 2 + d ^ 2) := by unfold onWay; simp only; ring
        rw [this, hσ2, one_mul, hc] at h2
        nlinarith
      exact .inl ⟨f, hqt.1, hqt.2.1, s, 1, s0.le, s1, zero_le_one, le_rfl, ex, by rw [onWay_one]; rfl,
        fun _ => hqt.2.2, fun hc => absurd hc (not_lt.2 s1)⟩
    · exact back fun q hq hqt hr => hno ⟨q, hq, hqt, hr⟩
  -- the other leader shows a signal
  rcases ht with ⟨⟨Ξ₀, b', hb', hbb, q, hq, hqn, hL⟩, ht⟩ | ⟨hno, ht⟩
  · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨rfl, -, -⟩ := hA.live h hQ h0 hl ⟨hb', wide_of_near hqn⟩ hL
    rcases ht with ⟨-, Ξ₁, hJ, ht⟩ | ⟨hnj, -⟩
    · obtain ⟨r, hr, hro, -⟩ := h.served_ne hb i
      obtain rfl := sideOK_unique (hQ.mem (fne hr)) (mem_palette col r) hr hro side0 hJ.2
      exact sg ht
    · exact absurd ⟨_, ⟨b', hb', hbb, _, hq, hqn, hL⟩, side0⟩ hnj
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
    refine (good_or f hqf).elim id ?_
    rintro ⟨-, -, b', l, hl', ho', -⟩
    exact goodL hl' f hqf ho'
  -- two colours of followers: a reading is `Ξ`, and all followers are on their rows
  have flat : ∀ Ξ', OnePattern n (palette col) Q Ξ' → Ξ' = Ξ ∧ ∀ q ∈ Q, Foll n q.1.1 → Right (palette col) Ξ q := by
    intro Ξ' hP
    rcases pattern_of_good good hP.1 with h' | ⟨r, -, hr⟩
    · exact h'
    · obtain ⟨f, f', hf, hf', hc⟩ := hA.two
      exact absurd (rk_inj (mem_palette col f) (mem_palette col f')
        ((hr _ (hQ.mem (fne hf)) hf).2.trans (hr _ (hQ.mem (fne hf')) hf').2.symm)) hc
  by_cases todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f
  · have hsv : Servable n (palette col) Q Ξ := by
      obtain ⟨f, hf, hr⟩ := todo
      exact ⟨good, _, hQ.mem (fne hf), hf, hr⟩
    have noP : ∀ Ξ', ¬ OnePattern n (palette col) Q Ξ' := fun Ξ' hP => by
      obtain ⟨q, hq, hqf, hq'⟩ := hsv.2
      exact hq' ((flat Ξ' hP).2 q hq hqf)
    rcases ht with ⟨⟨Ξ', hR', -⟩, -⟩ | ⟨-, ⟨-, Ξ₂, hs₂, ht⟩ | ⟨hn, -⟩⟩
    · exact absurd hR'.1 (noP Ξ')
    · obtain rfl := servable_unique hsv hs₂
      rcases ht with ⟨-, ht⟩ | ⟨hnr, -⟩
      · exact sg ht
      · refine absurd ?_ hnr
        unfold Ready
        rw [hT]
        refine ⟨side0, fun b' hb' _ q hq hw => ?_⟩
        obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
        exact ⟨fun q hq hqf hqo => good q hq hqf, hd ⟨hb', hw⟩⟩
    · exact absurd ⟨fun ⟨Ξ', hR'⟩ => noP Ξ' hR'.1, Ξ, hsv⟩ hn
  -- all followers are on their rows
  push Not at todo
  have right : ∀ q ∈ Q, Foll n q.1.1 → off (palette col) Ξ q = 0 := by
    intro q hq hqf
    obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
    exact sub_eq_zero.2 (todo f hqf)
  have nocall : ∀ q ∈ Q, Foll n q.1.1 → ∀ b, ¬ Calls n (palette col) Q Ξ q b := by
    rintro q hq hqf b ⟨-, -, ⟨a, -⟩ | ⟨a, -⟩⟩ <;> rw [right q hq hqf] at a <;> exact lt_irrefl _ a
  have hP : OnePattern n (palette col) Q Ξ := by
    obtain ⟨f, -, hf, -⟩ := hA.two
    refine ⟨⟨⟨_, hQ.mem (fne hf), hf, todo f hf⟩, fun q hq hqf => ⟨?_, fun h => absurd (right q hq hqf) h⟩,
      fun q hq _ _ hqf _ b hc => absurd hc (nocall q hq hqf b)⟩, fun q hq _ _ hqf _ h => absurd (right q hq hqf) h⟩
    rw [right q hq hqf, abs_zero]; norm_num
  have hLg : Legit n (palette col) Q Ξ := fun q hq hqf b hc => absurd hc (nocall q hq hqf b)
  have hRd : Reading n (palette col) Q Ξ := ⟨hP, .inl hLg, fun Ξ' hP' _ => (flat Ξ' hP').1.le⟩
  rcases ht with ⟨-, Ξ', ⟨hR', -⟩, ht⟩ | ⟨hn, -⟩
  swap
  · exact absurd ⟨Ξ, hRd, hLg⟩ hn
  obtain rfl := (flat Ξ' hR'.1).1
  have none : ∀ k, ¬ Called n (palette col) Q b Ξ' k := by
    rintro k ⟨q, hq, hqf, -, ⟨-, a⟩ | ⟨-, a⟩⟩ <;> rw [right q hq hqf] at a <;> norm_num at a
  have toHome : (∀ q ∈ Q, Todo n (palette col) b Ξ' q → ¬ OnRay n (palette col) b (x i).1 Ξ' q) := by
    intro q hq hqt
    exact absurd (sub_eq_zero.1 (right q hq hqt.1)) hqt.2.2
  rcases ht with ⟨-, rfl⟩ | ⟨hu, ⟨⟨k, hk, -⟩, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩
  · exact back toHome
  · exact absurd hk (none k)
  · exact back toHome
  · push Not at hu
    exact .inl (rest0 hu.1 ((hd hl).2.2 hu.1))

/-- A leader inside the half disc, after a part of the way home. -/
theorem Homeward.onward {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) {x' y' : Fin n → ℝ × ℝ} {l : Fin n} (hl : Leads x b l)
    (h' : Team x' col e) (hH : Homeward x y Ξ b l) {σ s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ σ) (h1 : σ ≤ 1)
    (hx : x' l = onWay b Ξ (x l) σ) (hy : y' l = onWay b Ξ (x l) s) :
    Rides col x' y' Ξ b l ∨ Homeward x' y' Ξ b l := by
  obtain ⟨a1, a2, a3, a4, -⟩ := hH
  rcases (h0.trans hs).eq_or_lt with e0 | hσ
  · obtain rfl : s = 0 := le_antisymm (by rw [e0]; exact hs) h0
    exact .inl (rides_home h' ((h.same_lead h').2 hl) (by rw [hx, ← e0, onWay_zero]) (by rw [hy, onWay_zero]))
  right
  have e1 : (x' l).1 = b + σ * ((x l).1 - b) := by rw [hx]; rfl
  have e2 : (x' l).2 = Ξ + σ * ((x l).2 - Ξ) := by rw [hx]; rfl
  refine ⟨?_, ?_, ?_, ?_, s / σ, by positivity, (div_le_one hσ).2 hs, ?_⟩
  · rw [e2]; nlinarith
  · have : ((x' l).1 - b) ^ 2 + ((x' l).2 - Ξ) ^ 2 = σ ^ 2 * (((x l).1 - b) ^ 2 + ((x l).2 - Ξ) ^ 2) := by
      rw [e1, e2]; ring
    rw [this]
    have : σ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ((x l).1 - b), sq_nonneg ((x l).2 - Ξ)]
  · rw [e1]; intro hc
    have : σ * ((x l).1 - b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hσ.ne' h
    · exact a3 (by linarith)
  · unfold Outside at a4 ⊢
    rw [e1]
    split_ifs at a4 ⊢ with hb
    · subst hb
      intro hc; apply a4
      rw [zero_add, sub_zero, abs_mul, abs_of_pos hσ] at hc
      nlinarith [abs_nonneg (x l).1]
    · intro hc; apply a4
      have : Real.sign b * (b + σ * ((x l).1 - b) - b) = σ * (Real.sign b * ((x l).1 - b)) := by ring
      rw [this] at hc
      exact (mul_pos_iff_of_pos_left hσ).1 hc
  · rw [hy]
    unfold onWay
    rw [e1, e2]
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

theorem Attend.aim_near {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) {l : Fin n} (hl : Leads x b l) :
    Near (y l).1 b := by
  rcases hA.lead b l hl with ⟨f, hf, ho, s, s', -, -, h0, h1, -, e', -⟩ | ⟨-, -, -, -, s, s0, s1, e'⟩
  · rw [e']; exact (h.way_facts hl.1 hf ho h0 h1).1
  · have a := abs_lt.1 (h.lead_near hl)
    rw [e']; unfold Near onWay
    rw [abs_lt]; simp only
    constructor <;> nlinarith

/-- A move along the segment keeps the cells. -/
theorem Attend.moved {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) {x' : Fin n → ℝ × ℝ} {i : Fin n} {β : ℝ}
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) :
    Team x' col e := by
  refine ⟨h.n5, fun j => ?_, h.two, h.twice⟩
  by_cases hj : j = i
  swap
  · rw [hne j hj]; exact h.cell j
  subst hj
  rw [hi]
  rcases h.foll_or j with hf | ⟨b, hl⟩
  · have : (partWay (x j) (y j) β).1 = (x j).1 := by
      unfold partWay; simp only; rw [(hA.foll j hf).1]; ring
    rw [this]; exact h.cell j
  · have a := abs_lt.1 (h.lead_near hl)
    have a' := abs_lt.1 (hA.aim_near h hl)
    obtain ⟨hb, rfl⟩ := h.lead_iff.1 hl
    refine .inl ⟨hb, ?_⟩
    unfold Near partWay
    rw [abs_lt]
    simp only
    rcases h0.eq_or_lt with rfl | h0
    · constructor <;> linarith
    constructor <;> nlinarith [mul_pos h0 (sub_pos.2 a.1), mul_pos h0 (sub_pos.2 a.2), mul_pos h0 (sub_pos.2 a'.1), mul_pos h0 (sub_pos.2 a'.2),
      mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 a.1).le, mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 a.2).le]

/-- **A move keeps the entry of the service**, and a leader on a ray stays on it. -/
theorem Attend.move {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) {x' : Fin n → ℝ × ℝ} (h' : Team x' col e)
    {i : Fin n} {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β)
    (hne : ∀ j, j ≠ i → x' j = x j) : Attend col x' y Ξ ∧
      ∀ b l, Leads x b l → Rides col x y Ξ b l → Rides col x' y Ξ b l := by
  by_cases hy : y i = x i
  · rw [hy, mix_self] at hi
    rw [show x' = x from funext fun j => by by_cases hj : j = i
                                            · rw [hj, hi]
                                            · exact hne j hj]
    exact ⟨hA, fun _ _ _ h => h⟩
  have F := fun j => h.same_foll h' (j := j)
  have still : ∀ f, Foll n (x f).1 → ∀ b, Leads x b i → f ≠ i := fun f hf b hl e' =>
    h.not_foll hl (e' ▸ hf)
  have ride : ∀ b l, Leads x b l → Rides col x y Ξ b l → Rides col x' y Ξ b l := by
    rintro b l hl ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, ey, c1, c2⟩
    by_cases hli : l = i
    · subst hli
      have hfl := still f hf b hl
      refine ⟨f, (F f).2 hf, by rw [h.same_abs h' hf]; exact ho, s + β * (s' - s), s', by nlinarith,
        by nlinarith, s0', s1', ?_, ?_, ?_, ?_⟩
      · rw [hi, h.same_signal h' hf, ex, ey, mix_onWay]
      · rw [h.same_signal h' hf]; exact ey
      · rw [hne f hfl]; intro hlt; exact c1 (by by_contra hc; push Not at hc; nlinarith)
      · rw [hne f hfl]; intro hlt; exact c2 (by by_contra hc; push Not at hc; nlinarith)
    · by_cases hfi : f = i
      · subst hfi
        obtain ⟨-, -, -, b', l', hl2, ho', d1, d2⟩ := (hA.foll f hf).2.resolve_left fun hc => hy hc.1
        obtain rfl := own_unique hl.1 hl2.1 (h.onCol hf) ho ho'
        obtain rfl := h.lead_one hl hl2
        obtain ⟨rfl, -⟩ := h.signal_inj hl.1 hf ho hf ho s0 s1 (ex.symm.trans d1)
        obtain ⟨rfl, -⟩ := h.signal_inj hl.1 hf ho hf ho s0' s1' (ey.symm.trans (d2.trans d1))
        exact ⟨f, (F f).2 hf, by rw [h.same_abs h' hf]; exact ho, 1, 1, s0, s1, s0', s1',
          by rw [hne l hli, h.same_signal h' hf]; exact ex, by rw [h.same_signal h' hf]; exact ey,
          fun hc => absurd hc (lt_irrefl _), fun hc => absurd hc (lt_irrefl _)⟩
      · exact ⟨f, (F f).2 hf, by rw [h.same_abs h' hf]; exact ho, s, s', s0, s1, s0', s1',
          by rw [hne l hli, h.same_signal h' hf]; exact ex, by rw [h.same_signal h' hf]; exact ey,
          by rw [hne f hfi]; exact c1, by rw [hne f hfi]; exact c2⟩
  refine ⟨⟨?_, fun f hf' => ?_, fun b l hl' => ?_⟩, ride⟩
  · obtain ⟨f, f', hf, hf', hc⟩ := hA.two
    exact ⟨f, f', (F f).2 hf, (F f').2 hf', hc⟩
  · have hf := (F f).1 hf'
    obtain ⟨a, hc⟩ := hA.foll f hf
    refine ⟨a.trans (h.same_abs h' hf).symm, ?_⟩
    by_cases hfi : f = i
    · subst hfi
      obtain ⟨c1, c2, c3, b, l, hl, ho, d1, d2⟩ := hc.resolve_left fun hc => hy hc.1
      have hlf : l ≠ f := fun e' => h.not_foll hl (e' ▸ hf)
      refine .inr ⟨c1, ?_, ?_, b, l, (h.same_lead h').2 hl, ?_, ?_, ?_⟩
      · rw [hi]; show _ ≤ (x f).2 + β * ((y f).2 - (x f).2); nlinarith
      · rw [hi]; show (x f).2 + β * ((y f).2 - (x f).2) ≤ Ξ; nlinarith
      · rw [h.same_abs h' hf]; exact ho
      · rw [hne l hlf, h.same_signal h' hf]; exact d1
      · rw [hne l hlf]; exact d2
    · rw [hne f hfi]
      refine hc.imp_right fun ⟨c1, c2, c3, b, l, hl, ho, d1, d2⟩ => ?_
      have hli : l ≠ i := fun e' => hy (e' ▸ d2)
      refine ⟨c1, c2, c3, b, l, (h.same_lead h').2 hl, ho, ?_, ?_⟩
      · rw [hne l hli, h.same_signal h' hf]; exact d1
      · rw [hne l hli]; exact d2
  · have hl := (h.same_lead h').1 hl'
    rcases hA.lead b l hl with hr | hH
    · exact .inl (ride b l hl hr)
    · obtain ⟨-, -, -, -, s, s0, s1, ey⟩ := id hH
      by_cases hli : l = i
      · subst hli
        refine hH.onward h hl h' (σ := 1 + β * (s - 1)) s0 ?_ ?_ ?_ ey
        · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 s1)]
        · nlinarith
        · rw [hi, ey]; unfold partWay onWay
          refine Prod.ext ?_ ?_ <;> simp only <;> ring
      · refine .inr ?_
        unfold Homeward
        rw [hne l hli]; exact hH

/-- **A *Look* keeps the entry of the service**, and a leader on a ray stays on one, as long as a leader is off its
base column. -/
theorem Attend.look {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ}
    {σ β : ℝ} {i : Fin n} {Q : GridView m} {t : ℝ × ℝ} {y' : Fin n → ℝ × ℝ}
    (h : Team x col e) (hA : Attend col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (away : ∃ b l, Leads x b l ∧ (x l).1 ≠ b) (ht : GridStep σ n (palette col) Q (x i).1 t) (hy : y i = x i)
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : y' i = partWay (x i) t β) (hne : ∀ j, j ≠ i → y' j = y j) :
    Attend col x y' Ξ ∧ ∀ b l, Leads x b l → Rides col x y Ξ b l → Rides col x y' Ξ b l := by
  have same : y' i = x i → Attend col x y' Ξ ∧ ∀ b l, Leads x b l → Rides col x y Ξ b l → Rides col x y' Ξ b l :=
    fun h1 => by
      rw [show y' = y from funext fun j => by by_cases hj : j = i
                                              · rw [hj, h1, hy]
                                              · exact hne j hj]
      exact ⟨hA, fun _ _ _ h => h⟩
  have others : ∀ b l, l ≠ i → Rides col x y Ξ b l → Rides col x y' Ξ b l := by
    intro b l hli hr
    unfold Rides; rw [hne l hli]; exact hr
  have others' : ∀ b l, l ≠ i → Homeward x y Ξ b l → Homeward x y' Ξ b l := by
    intro b l hli hr
    unfold Homeward; rw [hne l hli]; exact hr
  rcases ht with ⟨hin, ht⟩ | ⟨-, b, hb, hw, ht⟩
  · -- a follower
    have hf := hin.foll
    have lne : ∀ {b l}, Leads x b l → l ≠ i := fun hl e' => h.not_foll hl (e' ▸ hf)
    by_cases hr : (x i).2 = rowOf col Ξ i
    · refine same ?_
      rcases hA.foll_dest h hQ h0 away hf ht with rfl | ⟨rfl, -⟩
      · rw [hi, mix_self]
      · rw [hi, ← hr]; exact mix_self _ _
    rcases hA.foll_dest h hQ h0 away hf ht with rfl | ⟨rfl, hc⟩
    · exact same (by rw [hi, mix_self])
    obtain ⟨b, l, hl, ho, ex⟩ := hc.resolve_left hr
    have hle : rowOf col Ξ i ≤ (x i).2 ∧ (x i).2 ≤ Ξ := by
      have := rowOf_le col Ξ i
      rcases (hA.foll i hf).2 with ⟨-, e1 | e1⟩ | ⟨c1, c2, c3, -⟩
      · rw [e1]; constructor <;> linarith
      · exact absurd e1 hr
      · exact ⟨c1.trans c2, c3⟩
    have ey : y l = x l := by
      obtain ⟨-, -, s', -, s1', e2, c2⟩ := hA.decode h hl hf ho (rk_pos (mem_palette col i)) (rk_le _ _) ex
      have : s' = 1 := by
        by_contra hs
        exact hr (c2 (lt_of_le_of_ne s1' hs))
      rw [e2, this, onWay_one, ex]
    refine ⟨⟨hA.two, fun g hg => ?_, fun b l hl => ?_⟩, fun b l hl => others b l (lne hl)⟩
    · by_cases hgi : g = i
      · subst hgi
        rw [hi]
        refine ⟨by unfold partWay; simp, .inr ⟨?_, ?_, hle.2, b, l, hl, ho, ex, by rw [hne l (lne hl)]; exact ey⟩⟩
        · unfold partWay; simp only; nlinarith [hle.1]
        · unfold partWay; simp only; nlinarith [hle.1]
      · rw [hne g hgi]
        obtain ⟨a, hc⟩ := hA.foll g hg
        refine ⟨a, hc.imp_right fun ⟨c1, c2, c3, b, l, hl, ho, d1, d2⟩ =>
          ⟨c1, c2, c3, b, l, hl, ho, d1, by rw [hne l (lne hl)]; exact d2⟩⟩
    · exact (hA.lead b l hl).imp (others b l (lne hl)) (others' b l (lne hl))
  · -- a leader
    have hl : Leads x b i := ⟨hb, hw⟩
    rcases hA.lead_dest h hQ h0 hl ht with ⟨rfl, -⟩ | ⟨nolive, hd⟩
    · exact same (by rw [hi, mix_self])
    have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
    have own_ : (Rides col x y' Ξ b i ∨ Homeward x y' Ξ b i) ∧
        (Rides col x y Ξ b i → Rides col x y' Ξ b i) := by
      rcases hd with ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, et, c1, c2⟩ | ⟨hrd, hH, rfl⟩
      · have : Rides col x y' Ξ b i := by
          refine ⟨f, hf, ho, s, s + β * (s' - s), s0, s1, by nlinarith, by nlinarith, ex, ?_, fun hc => c1 ?_,
            fun hc => c2 ?_⟩
          · rw [hi, ← mix_onWay, ← ex, ← et]
          · by_contra hx; push Not at hx; nlinarith
          · by_contra hx; push Not at hx; nlinarith
        exact ⟨.inl this, fun _ => this⟩
      · have ey : y' i = onWay b Ξ (x i) (1 - β) := by
          rw [hi]; unfold partWay onWay
          refine Prod.ext ?_ ?_ <;> simp only <;> ring
        exact ⟨.inr ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, 1 - β, by linarith, by linarith, ey⟩, fun h => absurd h hrd⟩
    refine ⟨⟨hA.two, fun g hg => ?_, fun b' l hl' => ?_⟩, fun b' l hl' => ?_⟩
    · rw [hne g (fne hg)]
      obtain ⟨a, hc | ⟨d1, d2, d3, b', l, hl', ho', d4, d5⟩⟩ := hA.foll g hg
      · exact ⟨a, .inl hc⟩
      refine ⟨a, ?_⟩
      by_cases hli : l = i
      · subst hli
        obtain rfl := h.lead_base hl' hl
        rcases (d1.trans d2).eq_or_lt with e1 | e1
        · exact .inl ⟨Prod.ext a (by linarith), .inr e1.symm⟩
        · exact (nolive g hg ho' d4 e1 d3).elim
      · exact .inr ⟨d1, d2, d3, b', l, hl', ho', d4, by rw [hne l hli]; exact d5⟩
    · by_cases hli : l = i
      · subst hli
        obtain rfl := h.lead_base hl' hl
        exact own_.1
      · exact (hA.lead b' l hl').imp (others b' l hli) (others' b' l hli)
    · by_cases hli : l = i
      · subst hli
        obtain rfl := h.lead_base hl' hl
        exact own_.2
      · exact others b' l hli

theorem Attend.shift {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ : ℝ}
    (v : ℝ) (hA : Attend col x y Ξ) : Attend col (lower v x) (lower v y) (Ξ - v) := by
  refine ⟨hA.two, fun f hf => ?_, fun b l hl => ?_⟩
  · obtain ⟨a, h1⟩ := hA.foll f hf
    refine ⟨a, ?_⟩
    rw [rowOf_shift]
    rcases h1 with ⟨e1, h1⟩ | ⟨c1, c2, c3, b, l, hl, ho, e1, e2⟩
    · refine .inl ⟨lower_eq e1, ?_⟩
      unfold lower; simp only
      exact h1.imp (fun h => by rw [h]) (fun h => by rw [h])
    · refine .inr ⟨sub_le_sub_right c1 v, sub_le_sub_right c2 v, sub_le_sub_right c3 v, b, l, hl, ho, ?_,
        lower_eq e2⟩
      rw [← onWay_one b Ξ (signalFor col x b Ξ f)] at e1
      rw [way_shift e1, onWay_one]
  · rcases hA.lead b l hl with ⟨f, hf, ho, s, s', a1, a2, a3, a4, e1, e2, c1, c2⟩ | ⟨a1, a2, a3, a4, s, s0, s1, e1⟩
    · refine .inl ⟨f, hf, ho, s, s', a1, a2, a3, a4, way_shift e1, way_shift e2, fun h => ?_, fun h => ?_⟩
      · rw [rowOf_shift]; exact fun e' => c1 h (sub_left_injective e')
      · rw [rowOf_shift]; exact congrArg (· - v) (c2 h)
    · refine .inr ⟨sub_lt_sub_right a1 v, ?_, a3, a4, s, s0, s1, ?_⟩
      · unfold lower; simp only; rw [show (x l).2 - v - (Ξ - v) = (x l).2 - Ξ by ring]; exact a2
      · unfold lower; rw [e1]; unfold onWay
        refine Prod.ext rfl ?_
        simp only; ring

theorem Rides.shift {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ b : ℝ}
    (v : ℝ) {l : Fin n} (hr : Rides col x y Ξ b l) :
    Rides col (lower v x) (lower v y) (Ξ - v) b l := by
  obtain ⟨f, hf, ho, s, s', a1, a2, a3, a4, e1, e2, c1, c2⟩ := hr
  refine ⟨f, hf, ho, s, s', a1, a2, a3, a4, way_shift e1, way_shift e2, fun h => ?_, fun h => ?_⟩
  · rw [rowOf_shift]; exact fun e' => c1 h (sub_left_injective e')
  · rw [rowOf_shift]; exact congrArg (· - v) (c2 h)

/-- On a level row all leaders of the entry are on their base columns. -/
theorem Attend.level_home {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b :
    ℝ} (h : Team x col e) (hA : Attend col x y Ξ) (hlev : ∀ i j, (x i).2 = (x j).2)
    {l : Fin n} (hl : Leads x b l) : (x l).1 = b := by
  have own_ : ∀ g, Foll n (x g).1 → Own b (x g).1 → (x l).2 = Ξ ∨ (x l).2 ≤ Ξ - 3 / 2 ∨
      x l = signalFor col x b Ξ g := by
    intro g hg hog
    have hr := rowOf_le col Ξ g
    rcases (hA.foll g hg).2 with ⟨-, e1 | e1⟩ | ⟨-, -, -, b', l', hl', ho', d1, -⟩
    · exact .inl ((hlev l g).trans e1)
    · exact .inr (.inl (by rw [hlev l g, e1]; exact hr))
    · obtain rfl := own_unique hl.1 hl'.1 (h.onCol hg) hog ho'
      obtain rfl := h.lead_one hl hl'
      exact .inr (.inr d1)
  obtain ⟨d1, d2, d3⟩ := hA.disc h hl
  have low : Ξ - 1 / 3 ≤ (x l).2 := by nlinarith [sq_nonneg |(x l).1 - b|]
  obtain ⟨f, g, hf, hg, hof, hog, hlt⟩ := h.served_two hl.1
  rcases hA.lead b l hl with ⟨f', hf', ho', s, -, s0, s1, -, -, ex, -⟩ | hH
  · by_cases hX : (x l).2 = Ξ
    · rw [ex, (h.way_facts (col := col) (Ξ := Ξ) hl.1 hf' ho' s0 s1).2.2.2.2.2.2 (by rw [← ex]; exact hX),
        onWay_zero]
    exfalso
    have a := ((own_ f hf hof).resolve_left hX).resolve_left (by intro hc; linarith)
    have a' := ((own_ g hg hog).resolve_left hX).resolve_left (by intro hc; linarith)
    rw [a, ← onWay_one b Ξ (signalFor col x b Ξ f)] at a'
    rw [(h.signal_inj hl.1 hf hof hg hog zero_le_one le_rfl a').2] at hlt
    exact lt_irrefl _ hlt
  · exfalso
    rcases own_ f hf hof with a | a | a
    · exact hH.1.ne a
    · linarith
    · exact hH.not_sig hl.1 (h.onCol hf) hof hf (rk_pos (mem_palette col f)) (rk_le _ _) a

/-! ## One event in folded units -/

/-- Folded units are an isometry inside a cell. -/
theorem fold_iso {n : ℕ} (hn : 5 ≤ n) {i : ℕ} (hi : i < n) {u v : ℝ} (hu : FCol n i (fold n u))
    (hv : FCol n i (fold n v)) : fold n v - fold n u = v - u := by
  by_cases ho : Odd n
  · rw [fold_odd ho, fold_odd ho]
  have neg : ∀ {w : ℝ}, -1 ≤ w → w < -(1 / 6) → fold n w = w - (n / 2 - 1) := by
    intro w h1 h2
    unfold fold
    rw [ite_eq_right ho, ite_eq_left (abs_le.2 ⟨h1, by linarith⟩), Real.sign_of_neg (by linarith)]; ring
  have pos : ∀ {w : ℝ}, 1 / 6 < w → w ≤ 1 → fold n w = w + (n / 2 - 1) := by
    intro w h1 h2
    unfold fold
    rw [ite_eq_right ho, ite_eq_left (abs_le.2 ⟨by linarith, h2⟩), Real.sign_of_pos (by linarith)]; ring
  rcases fcol_even hn ho hi hu with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ <;>
    rcases fcol_even hn ho hi hv with ⟨c, c1, c2⟩ | ⟨c, c1, c2⟩ | ⟨c, c1, c2⟩ | ⟨c, c1, c2⟩ <;>
    first
      | (exfalso; omega)
      | (rw [a2, c2]; ring)
      | skip
  · rw [neg a1 a2, neg c1 c2]; ring
  · rw [pos a1 a2, pos c1 c2]; ring

/-- **The grid rules in folded units, heights from `0`.**  In a frame that is no level row before rule C has ended
and no complete break, the destination of robot `i` is the grid step for the view of the others. -/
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

/-- The entry of the service in a run: the frame invariant and `Attend` for some `Ξ`, with every leader near its
base. -/
def Entry (α c Ξ : ℝ) {n m : ℕ} (p g : Fin n → P) (col : Fin n → Fin m) : Prop :=
  Framed α c p g ∧ (∀ b l, Leads (shape n α c p) b l → Near (shape n α c p l).1 b) ∧
    Attend col (shape n α c p) (shape n α c g) Ξ

theorem Entry.team {w : SepWorld}
    {α c Ξ : ℝ} {p g : Fin w.1.n → P} (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h : Entry α c Ξ p g w.1.col) : ∃ e : Fin w.1.n ≃ Fin w.1.n, Team (shape w.1.n α c p) w.1.col e ∧
      ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α)) ∧ FCol w.1.n (e i) (fold w.1.n ((g i 0 - c) / α)) := by
  obtain ⟨⟨hα, e, he⟩, hN, -⟩ := h
  exact ⟨e, team_of hn h2 w.2.2.2 (fun i => (he i).1) hN, he⟩

/-- In the entry rule C does not apply. -/
theorem Entry.even {w : SepWorld}
    {α c Ξ : ℝ} {p g : Fin w.1.n → P} (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h : Entry α c Ξ p g w.1.col) : ¬ Two.Uneven w.1.n p := by
  obtain ⟨e, hT, he⟩ := h.team hn h2
  obtain ⟨⟨hα, -⟩, hN, hA⟩ := h
  rintro ⟨hlev, hno⟩
  refine hno ⟨α, c, equi_of_cells hα hn (fun i => (he i).1) fun j => ?_⟩
  have hlev' : ∀ a b, (shape w.1.n α c p a).2 = (shape w.1.n α c p b).2 := fun a b => by
    unfold shape spot; simp only; rw [hlev a b]
  rcases hT.foll_or j with hf | ⟨b, hl⟩
  · exact hT.abs_foll hf
  · exact (hA.level_home hT hlev' hl).trans (hT.lead_iff.1 hl).2

/-- In the entry no break is complete. -/
theorem Entry.not_broken {w : SepWorld}
    {α c Ξ : ℝ} {p g : Fin w.1.n → P} (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h : Entry α c Ξ p g w.1.col) : ¬ Broken w.1.n α c (Finset.univ.image p) := by
  obtain ⟨e, hT, -⟩ := h.team hn h2
  intro hB
  obtain ⟨b, hb⟩ := Team.base_ex w.1.n
  obtain ⟨l, hl⟩ := hT.lead_ex hb
  have h1 : |(shape w.1.n α c p l).1 - b| = 1 / 2 :=
    (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hb hl.2).1
  have h3 := hT.lead_near hl
  unfold Near at h3
  rw [h1] at h3; norm_num at h3

/-- If a leader is on no ray, it is off its base column. -/
theorem Attend.away {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ : ℝ} (hA : Attend col x y Ξ)
    (hS : ¬ Serve col x y Ξ) : ∃ b l, Leads x b l ∧ (x l).1 ≠ b := by
  by_contra hno
  push Not at hno
  exact hS (hA.serve fun b l hl => (hA.lead b l hl).resolve_right fun hH => hH.2.2.1 (hno b l hl))

/-- **One event keeps the entry of the service**, as long as it is not `Serve`; a leader on a ray stays on one. -/
theorem entry_succ {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted
    (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {t : ℕ} {α c Ξ : ℝ} (h : Entry α c Ξ (r.posAt t) (aimAt r t) w.1.col)
    (hS : ¬ Serve w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) Ξ) :
    Entry α c Ξ (r.posAt (t + 1)) (aimAt r (t + 1)) w.1.col ∧
      (∀ b l, Leads (shape w.1.n α c (r.posAt (t + 1))) b l ↔ Leads (shape w.1.n α c (r.posAt t)) b l) ∧
      ∀ b l, Leads (shape w.1.n α c (r.posAt t)) b l →
        Rides w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) Ξ b l →
          Rides w.1.col (shape w.1.n α c (r.posAt (t + 1))) (shape w.1.n α c (aimAt r (t + 1))) Ξ b l := by
  obtain ⟨e, hT, he⟩ := h.team hn h2
  have hun := h.even hn h2
  have hbr := h.not_broken hn h2
  obtain ⟨hFr, hN, hA⟩ := h
  have hFr' := framed_succ hr hn h2 hFr
  have hx := hFr.inj hn
  have hα := hFr.1
  rcases run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e)) with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hD⟩
  · rw [hp, hg]; exact ⟨⟨hFr, hN, hA⟩, fun _ _ => Iff.rfl, fun _ _ _ h => h⟩
  · -- one robot advances
    obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
    have hmix : shape w.1.n α c (r.posAt (t + 1)) i =
        partWay (shape w.1.n α c (r.posAt t) i) (shape w.1.n α c (aimAt r t) i) β := by
      unfold shape
      rw [hp, Function.update_self]
      exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
    have hne : ∀ j, j ≠ i → shape w.1.n α c (r.posAt (t + 1)) j = shape w.1.n α c (r.posAt t) j := fun j hj => by
      unfold shape; rw [hp, Function.update_of_ne hj]
    have hT' := hA.moved hT b0 b1 hmix hne
    obtain ⟨a1, a2⟩ := hA.move hT hT' b0 b1 hmix hne
    rw [hg] at hFr' ⊢
    exact ⟨⟨hFr', fun b l hl => hT'.lead_near hl, a1⟩, fun b l => hT.same_lead hT', a2⟩
  · -- one robot looks
    obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hun hbr hD
    set v := (shape w.1.n α c (r.posAt t) i).2 with hvdef
    have low : ∀ (p : Fin w.1.n → P) j, lower v (shape w.1.n α c p) j = spot w.1.n α c (r.posAt t i 1) (p j) := by
      intro p j
      rw [hvdef]
      unfold lower shape spot
      refine Prod.ext rfl ?_
      simp only; ring
    have hTl : Team (lower v (shape w.1.n α c (r.posAt t))) w.1.col e := ⟨hn, hT.cell, h2, w.2.2.2⟩
    obtain ⟨a1, a2⟩ := (hA.shift v).look (y' := lower v (shape w.1.n α c (aimAt r (t + 1)))) (σ := σ) (t := s)
      (β := β) hTl hQ (by show v - v = 0; ring) (hA.away hS) hs (by rw [low, low, hi]) b0 b1
      (by
        rw [low, low, hg, Function.update_self, ← eD]
        exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz)
      (fun j hj => by rw [low, low, hg, Function.update_of_ne hj])
    have back := a1.shift (-v)
    rw [lower_lower, lower_lower, show Ξ - v - -v = Ξ by ring] at back
    rw [hp] at hFr' ⊢
    refine ⟨⟨hFr', hN, back⟩, fun _ _ => Iff.rfl, fun b l hl hR => ?_⟩
    have := (a2 b l hl (hR.shift v)).shift (-v)
    rwa [lower_lower, lower_lower, show Ξ - v - -v = Ξ by ring] at this

/-- The target after a *Look*, with the minimum move and the right of the robot. -/
theorem look_min {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt
    δ) w.1 r) {t : ℕ} {i : Fin w.1.n} (hp : Function.Injective (r.posAt t)) (hl : r.Looks t i) :
    ∃ (σ : ℝ) (D : P) (O : Seen w.1.m), (σ = 1 ∨ σ = -1) ∧
      NonRigidMove δ (r.posAt t i) D (aimAt r (t + 1) i) ∧
      Two.ViewOf (r.posAt t) w.1.col i O ∧ Step σ (r.posAt t i) O D := by
  have hF := hr.2.2.left t
  have e : aimAt r (t + 1) i = Two.stopBy program δ (r.adv t) (r.state t).seen i := by
    show Two.aimBy program ((r.state t).run _ _ (r.adv t) (r.ev t)) i = _
    rw [hl.1]
    simp [EState.run, hl.2, Two.aimBy]
  rw [show (r.state t).seen = fun j => (r.posAt t j, w.1.col j) from
    funext fun j => Prod.ext rfl (coloured_at hr t j).1] at e
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (r.posAt t j, w.1.col j)
  have hmv := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl (r.adv t) cfg i
    (program.dest w.1.m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look (r.adv t) cfg i)))
  rw [program_look δ (r.adv t) cfg i hF] at hmv
  refine ⟨_, _, _, (AxisMap.ofFrame ((r.adv t).frames i) (hF i)).hε, ?_, Two.viewOf hp w.2.2.2 i,
    worldDest_spec (AxisMap.ofFrame ((r.adv t).frames i) (hF i)).hε (scene_of_world w.2 hp i)⟩
  rw [e]; exact hmv

/-! ## The time of the entry -/

/-- The distance of a point from `(b, Ξ)` in folded units. -/
def toHome (b Ξ : ℝ) (q : ℝ × ℝ) : ℝ := √((q.1 - b) ^ 2 + (q.2 - Ξ) ^ 2)

theorem toHome_onWay {b Ξ s : ℝ} (h0 : 0 ≤ s) (q : ℝ × ℝ) : toHome b Ξ (onWay b Ξ q s) = s * toHome b Ξ q := by
  unfold toHome onWay
  simp only
  rw [show (b + s * (q.1 - b) - b) ^ 2 + (Ξ + s * (q.2 - Ξ) - Ξ) ^ 2 =
    s ^ 2 * ((q.1 - b) ^ 2 + (q.2 - Ξ) ^ 2) by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq h0]

theorem toHome_nonneg {b Ξ : ℝ} (q : ℝ × ℝ) : 0 ≤ toHome b Ξ q := Real.sqrt_nonneg _

theorem toHome_zero {b Ξ : ℝ} {q : ℝ × ℝ} (h : toHome b Ξ q = 0) : q = (b, Ξ) := by
  unfold toHome at h
  rw [Real.sqrt_eq_zero (by positivity)] at h
  have h1 : (q.1 - b) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 - b), sq_nonneg (q.2 - Ξ)]
  have h2 : (q.2 - Ξ) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 - b), sq_nonneg (q.2 - Ξ)]
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)) (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- **The *Look* of a leader in the entry, in the plane**: its aim `z` is on a ray, or `z` is on the way to
`(b, Ξ)`, by the fraction `β`. -/
theorem entry_look {w : SepWorld}
    {α c Ξ b β σ : ℝ} {p g : Fin w.1.n → P} (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h : Entry α c Ξ p g w.1.col) {i : Fin w.1.n} (hl : Leads (shape w.1.n α c p) b i)
    {D z : P} {O : Seen w.1.m} (hv : Two.ViewOf p w.1.col i O) (hσ : σ = 1 ∨ σ = -1)
    (hD : Step σ (p i) O D) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hz : ∀ k, z k = p i k + β * (D k - p i k))
    {g' : Fin w.1.n → P} (hg : g' i = z) :
    Rides w.1.col (shape w.1.n α c p) (shape w.1.n α c g') Ξ b i ∨
      (shape w.1.n α c g' i = onWay b Ξ (shape w.1.n α c p i) (1 - β) ∧ (z = D → shape w.1.n α c g' i = (b, Ξ)) ∧
        dist (p i) z = α * (β * toHome b Ξ (shape w.1.n α c p i))) := by
  obtain ⟨e, hT, he⟩ := h.team hn h2
  have hun := h.even hn h2
  have hbr := h.not_broken hn h2
  obtain ⟨hFr, hN, hA⟩ := h
  have hα := hFr.1
  obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hun hbr hD
  set v := (shape w.1.n α c p i).2 with hvdef
  have hTl : Team (lower v (shape w.1.n α c p)) w.1.col e := ⟨hn, hT.cell, h2, w.2.2.2⟩
  -- the destination, heights from the fixed level
  have eD' : spot w.1.n α c 0 D = (s.1, s.2 + v) := by
    rw [← eD, hvdef]; unfold spot shape spot
    refine Prod.ext rfl ?_
    simp only; ring
  have eg : shape w.1.n α c g' i = partWay (shape w.1.n α c p i) (s.1, s.2 + v) β := by
    rw [← eD']
    show spot w.1.n α c 0 (g' i) = _
    rw [hg]
    exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz
  have hLs : LeaderStep σ w.1.n (palette w.1.col) Q b (shape w.1.n α c p i).1 s := by
    rcases hs with ⟨hin, -⟩ | ⟨-, b', hb', hw, ht⟩
    · exact absurd hl.2 (hin b hl.1)
    · obtain rfl := hT.lead_base (j := i) ⟨hb', hw⟩ hl
      exact ht
  have ride : ∀ {f : Fin w.1.n} {a a' : ℝ}, Foll w.1.n (shape w.1.n α c p f).1 → Own b (shape w.1.n α c p f).1 →
      0 ≤ a → a ≤ 1 → 0 ≤ a' → a' ≤ 1 →
      shape w.1.n α c p i = onWay b Ξ (signalFor w.1.col (shape w.1.n α c p) b Ξ f) a →
      ((s.1, s.2 + v) : ℝ × ℝ) = onWay b Ξ (signalFor w.1.col (shape w.1.n α c p) b Ξ f) a' →
      (a < a' → (shape w.1.n α c p f).2 ≠ rowOf w.1.col Ξ f) →
      (a' < a → (shape w.1.n α c p f).2 = rowOf w.1.col Ξ f) →
      Rides w.1.col (shape w.1.n α c p) (shape w.1.n α c g') Ξ b i := by
    intro f a a' hf ho s0 s1 s0' s1' ex et c1 c2
    refine ⟨f, hf, ho, a, a + β * (a' - a), s0, s1, by nlinarith, by nlinarith, ex, ?_, fun hc => c1 ?_,
      fun hc => c2 ?_⟩
    · rw [eg, ← mix_onWay, ← ex, ← et]
    · by_contra hx; push Not at hx; nlinarith
    · by_contra hx; push Not at hx; nlinarith
  have up : ∀ {q : ℝ × ℝ} {f : Fin w.1.n} {a : ℝ},
      q = onWay b (Ξ - v) (signalFor w.1.col (lower v (shape w.1.n α c p)) b (Ξ - v) f) a →
      ((q.1, q.2 + v) : ℝ × ℝ) = onWay b Ξ (signalFor w.1.col (shape w.1.n α c p) b Ξ f) a := by
    rintro q f a rfl
    unfold onWay signalFor sig lower
    refine Prod.ext rfl ?_
    simp only; ring
  have ex0 : ∀ j, (((lower v (shape w.1.n α c p) j).1, (lower v (shape w.1.n α c p) j).2 + v) : ℝ × ℝ) =
      shape w.1.n α c p j := fun j => Prod.ext rfl (by unfold lower; simp only; ring)
  rcases (hA.shift v).lead_dest hTl hQ (by show v - v = 0; ring) hl hLs with
    ⟨hs', ⟨f, hf, ho, a, a', s0, s1, s0', s1', ex, ey, c1, c2⟩⟩ |
      ⟨-, ⟨f, hf, ho, a, a', s0, s1, s0', s1', ex, et, c1, c2⟩ | ⟨-, -, hs'⟩⟩
  · left
    have ex' := (ex0 i).symm.trans (up ex)
    refine ride hf ho s0 s1 s0 s1 ex' ?_ (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
    rw [hs', ex0]; exact ex'
  · left
    refine ride hf ho s0 s1 s0' s1' ((ex0 i).symm.trans (up ex)) (up et) (fun h => ?_) (fun h => ?_)
    · intro e'; apply c1 h; rw [rowOf_shift, ← e']; rfl
    · have := c2 h
      rw [rowOf_shift] at this
      have this : (shape w.1.n α c p f).2 - v = rowOf w.1.col Ξ f - v := this
      linarith
  · right
    have e1 : ((s.1, s.2 + v) : ℝ × ℝ) = (b, Ξ) := by
      rw [hs']; refine Prod.ext rfl ?_
      show Ξ - v + v = Ξ; ring
    rw [e1] at eg eD'
    refine ⟨?_, fun hzD => ?_, ?_⟩
    · rw [eg]; unfold partWay onWay
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
    · show spot w.1.n α c 0 (g' i) = _
      rw [hg, hzD, eD']
    · have d0 := fold_iso hn (e i).isLt (he i).1 hcD
      have f0 : fold w.1.n ((D 0 - c) / α) = b := congrArg Prod.fst eD'
      have f1 : (D 1 - 0) / α = Ξ := congrArg Prod.snd eD'
      have g0 : p i 0 - D 0 = α * ((shape w.1.n α c p i).1 - b) := by
        show _ = α * (fold w.1.n ((p i 0 - c) / α) - b)
        rw [f0] at d0
        have : fold w.1.n ((p i 0 - c) / α) - b = (p i 0 - c) / α - (D 0 - c) / α := by linarith
        rw [this]; field_simp; ring
      have g1 : p i 1 - D 1 = α * ((shape w.1.n α c p i).2 - Ξ) := by
        show _ = α * ((p i 1 - 0) / α - Ξ)
        rw [← f1]; field_simp; ring
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, hz 0, hz 1]
      have : (p i 0 - (p i 0 + β * (D 0 - p i 0))) ^ 2 + (p i 1 - (p i 1 + β * (D 1 - p i 1))) ^ 2 =
          (α * β) ^ 2 * (((shape w.1.n α c p i).1 - b) ^ 2 + ((shape w.1.n α c p i).2 - Ξ) ^ 2) := by
        have a0 : p i 0 - (p i 0 + β * (D 0 - p i 0)) = β * (p i 0 - D 0) := by ring
        have a1 : p i 1 - (p i 1 + β * (D 1 - p i 1)) = β * (p i 1 - D 1) := by ring
        rw [a0, a1, g0, g1]; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      unfold toHome; ring

/-- What a leader of the entry still has to do: nothing on a ray, else the distance of its aim from `(b, Ξ)`. -/
def togo (α c Ξ b : ℝ) {n m : ℕ} (col : Fin n → Fin m) (p g : Fin n → P) (l : Fin n) : ℝ :=
  if Rides col (shape n α c p) (shape n α c g) Ξ b l then 0 else toHome b Ξ (shape n α c g l)

theorem togo_nonneg {α c Ξ b : ℝ} {n m : ℕ} {col : Fin n → Fin m} {p g : Fin n → P} {l : Fin n} :
    0 ≤ togo α c Ξ b col p g l := by
  unfold togo; split_ifs
  · exact le_rfl
  · exact toHome_nonneg _

/-- The way that is left never grows, and a *Look* shortens it by the minimum move or ends it. -/
theorem togo_succ {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt
    δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {t : ℕ} {α c Ξ b : ℝ} (h : Entry α c Ξ (r.posAt t) (aimAt r t) w.1.col)
    (hS : ¬ Serve w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) Ξ) {l : Fin w.1.n}
    (hl : Leads (shape w.1.n α c (r.posAt t)) b l) :
    togo α c Ξ b w.1.col (r.posAt (t + 1)) (aimAt r (t + 1)) l ≤ togo α c Ξ b w.1.col (r.posAt t) (aimAt r t) l ∧
      (r.Looks t l → togo α c Ξ b w.1.col (r.posAt (t + 1)) (aimAt r (t + 1)) l = 0 ∨
        togo α c Ξ b w.1.col (r.posAt (t + 1)) (aimAt r (t + 1)) l ≤
          togo α c Ξ b w.1.col (r.posAt t) (aimAt r t) l - δ / α) := by
  obtain ⟨-, -, keep⟩ := entry_succ hr hn h2 h hS
  have hα := h.1.1
  have hinj : Function.Injective (r.posAt t) := fun a b e => h.1.inj hn (congrArg (fun q : P => q 0) e)
  by_cases hR : Rides w.1.col (shape w.1.n α c (r.posAt (t + 1))) (shape w.1.n α c (aimAt r (t + 1))) Ξ b l
  · have : togo α c Ξ b w.1.col (r.posAt (t + 1)) (aimAt r (t + 1)) l = 0 := by unfold togo; rw [ite_eq_left hR]
    rw [this]; exact ⟨togo_nonneg, fun _ => .inl rfl⟩
  have hR0 : ¬ Rides w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) Ξ b l :=
    fun h => hR (keep b l hl h)
  have e0 : togo α c Ξ b w.1.col (r.posAt t) (aimAt r t) l = toHome b Ξ (shape w.1.n α c (aimAt r t) l) := by
    unfold togo; rw [ite_eq_right hR0]
  have e1 : togo α c Ξ b w.1.col (r.posAt (t + 1)) (aimAt r (t + 1)) l =
      toHome b Ξ (shape w.1.n α c (aimAt r (t + 1)) l) := by unfold togo; rw [ite_eq_right hR]
  rw [e0, e1]
  constructor
  · rcases run_event hr hinj with ⟨-, hg⟩ | ⟨-, -, -, -, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, -, hσ, b0, b1, hz, hD⟩
    · rw [hg]
    · rw [hg]
    · by_cases hil : l = i
      · subst hil
        rcases entry_look hn h2 h hl hv hσ hD b0 b1 hz (g' := aimAt r (t + 1))
          (by rw [hg, Function.update_self]) with h' | ⟨h', -⟩
        · rw [hp] at hR; exact absurd h' hR
        · rw [h', toHome_onWay (by linarith), show shape w.1.n α c (aimAt r t) l = shape w.1.n α c (r.posAt t) l by
            unfold shape; rw [hi]]
          nlinarith [toHome_nonneg (b := b) (Ξ := Ξ) (shape w.1.n α c (r.posAt t) l)]
      · have : shape w.1.n α c (aimAt r (t + 1)) l = shape w.1.n α c (aimAt r t) l := by
          unfold shape; rw [hg, Function.update_of_ne hil]
        rw [this]
  · intro hlk
    obtain ⟨σ, D, O, hσ, hmv, hv, hD⟩ := look_min hr hinj hlk
    have hi : aimAt r t l = r.posAt t l := by
      show Two.aimBy program (r.state t) l = _
      unfold Two.aimBy; rw [hlk.2]; rfl
    have hp : r.posAt (t + 1) = r.posAt t := by
      rcases run_event hr hinj with ⟨hp, -⟩ | ⟨i, q, hq, hp, -⟩ | ⟨-, -, -, -, -, -, -, hp, -⟩
      · exact hp
      · by_cases hil : i = l
        · subst hil
          rw [hi, segment_same] at hq
          rw [hp, Set.mem_singleton_iff.1 hq, Function.update_eq_self]
        · -- no other robot moves at the time of a *Look*
          funext j
          show (((r.state t).run _ _ (r.adv t) (r.ev t)).conf j).1.1 = _
          rw [hlk.1]
          simp [EState.run, hlk.2]
          rfl
      · exact hp
    obtain ⟨β, b0, b1, hz⟩ := Two.Pre.seg hmv.1
    rcases entry_look hn h2 h hl hv hσ hD b0 b1 hz (g' := aimAt r (t + 1)) rfl with h' | ⟨h', h3, h4⟩
    · rw [hp] at hR; exact absurd h' hR
    rcases hmv.2 with e | hd
    · left; rw [h3 e]; unfold toHome; simp
    · right
      rw [h4] at hd
      rw [h', toHome_onWay (by linarith), show shape w.1.n α c (aimAt r t) l = shape w.1.n α c (r.posAt t) l by
        unfold shape; rw [hi]]
      have : δ / α ≤ β * toHome b Ξ (shape w.1.n α c (r.posAt t) l) := by
        rw [div_le_iff₀ hα]; linarith
      linarith

/-- **From the entry of the service to a clean state**: `N + 1` epochs are enough if `N δ` is at least a third of the
spacing. -/
theorem entry_clean {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted
    (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {s T N : ℕ} {α c Ξ : ℝ} (h : Entry α c Ξ (r.posAt s) (aimAt r s) w.1.col)
    (hN : α / 3 ≤ N * δ) (hE : r.EpochsBetween (N + 1) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col := by
  have hsT := epochs_le hE
  have hα := h.1.1
  by_contra hno
  have all : ∀ t, s ≤ t → t ≤ T → Entry α c Ξ (r.posAt t) (aimAt r t) w.1.col ∧
      (¬ Serve w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) Ξ) ∧
      ∀ b l, Leads (shape w.1.n α c (r.posAt t)) b l ↔ Leads (shape w.1.n α c (r.posAt s)) b l := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base =>
      intro h3
      exact ⟨h, fun hS => hno ⟨s, le_rfl, h3, h.1, h.2.1, Ξ, .inl hS⟩, fun _ _ => Iff.rfl⟩
    | succ t h1 ih =>
      intro h3
      obtain ⟨a1, a2, a3⟩ := ih (by omega)
      obtain ⟨b1, b2, -⟩ := entry_succ hr hn h2 a1 a2
      exact ⟨b1, fun hS => hno ⟨t + 1, by omega, h3, b1.1, b1.2.1, Ξ, .inl hS⟩, fun b l => (b2 b l).trans (a3 b l)⟩
  refine (all T hsT le_rfl).2.1 ((all T hsT le_rfl).1.2.2.serve fun b l hl => ?_)
  have hl : Leads (shape w.1.n α c (r.posAt s)) b l := ((all T hsT le_rfl).2.2 b l).1 hl
  set μ : ℕ → ℝ := fun t => togo α c Ξ b w.1.col (r.posAt t) (aimAt r t) l with hμ
  have step : ∀ t, s ≤ t → t < T → μ (t + 1) ≤ μ t ∧ (r.Looks t l → μ (t + 1) = 0 ∨ μ (t + 1) ≤ μ t - δ / α) :=
    fun t h1 h3 => togo_succ hr hn h2 (all t h1 h3.le).1 (all t h1 h3.le).2.1 (((all t h1 h3.le).2.2 b l).2 hl)
  have nn : ∀ t, 0 ≤ μ t := fun t => togo_nonneg
  have mono : ∀ a b, s ≤ a → a ≤ b → b ≤ T → μ b ≤ μ a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b hb ih => exact fun hT => ((step b (by omega) (by omega)).1).trans (ih (by omega))
  have drop : ∀ m a b (B : ℝ), s ≤ a → b ≤ T → μ a ≤ B → r.EpochsBetween m a b → μ b ≤ max 0 (B - m * (δ / α)) := by
    intro m
    induction m with
    | zero =>
      intro a b B ha hb hB hE
      refine ((mono a b ha hE hb).trans hB).trans ?_
      rw [Nat.cast_zero, zero_mul, sub_zero]; exact le_max_right _ _
    | succ m ih =>
      rintro a b B ha hb hB ⟨u, he, hE⟩
      have hub := epochs_le hE
      have one : μ u ≤ max 0 (B - δ / α) := by
        obtain ⟨y, z, a1, a2, a3, a4, -⟩ := he.2 l
        refine (mono (y + 1) u (by omega) (by omega) (by omega)).trans ?_
        have hy := (mono a y ha a1 (by omega)).trans hB
        rcases (step y (by omega) (by omega)).2 a4 with e | e
        · rw [e]; exact le_max_left _ _
        · exact (e.trans (by linarith)).trans (le_max_right _ _)
      refine (ih u b _ (ha.trans he.1) hb one hE).trans ?_
      push_cast
      rcases le_total 0 (B - δ / α) with hB' | hB'
      · rw [max_eq_right hB']
        exact max_le_max le_rfl (by linarith)
      · rw [max_eq_left hB']
        by_cases hd : 0 ≤ δ / α
        · refine max_le (le_max_left _ _) ((?_ : _ ≤ (0 : ℝ)).trans (le_max_left _ _))
          have : (0 : ℝ) ≤ m * (δ / α) := mul_nonneg (Nat.cast_nonneg _) hd
          linarith
        · have := (nn a).trans hB
          exfalso; linarith
  obtain ⟨v, hv, ⟨u, he, huT⟩⟩ := epochs_add N hE
  have huT : u ≤ T := huT
  have hsv := epochs_le hv
  have hvu := he.1
  have start : μ s ≤ 1 / 3 := by
    show togo _ _ _ _ _ _ _ _ ≤ _
    unfold togo
    split_ifs with hR
    · norm_num
    · obtain ⟨-, a2, -, -, σ, s0, s1, ey⟩ := (h.2.2.lead b l hl).resolve_left hR
      rw [ey, toHome_onWay s0]
      have : toHome b Ξ (shape w.1.n α c (r.posAt s) l) ≤ 1 / 3 := by
        unfold toHome
        rw [Real.sqrt_le_left (by norm_num)]
        linarith
      nlinarith [toHome_nonneg (b := b) (Ξ := Ξ) (shape w.1.n α c (r.posAt s) l)]
  have zero : ∀ t, v ≤ t → t ≤ T → μ t = 0 := by
    intro t h1 h3
    have a := (mono v t hsv h1 h3).trans (drop N s v _ le_rfl (by omega) start hv)
    have : (1 : ℝ) / 3 ≤ N * (δ / α) := by
      rw [show (N : ℝ) * (δ / α) = N * δ / α by ring, le_div_iff₀ hα]; linarith
    rw [max_eq_left (by linarith)] at a
    exact le_antisymm a (nn t)
  -- the end of the next cycle is at `(b, Ξ)`
  obtain ⟨y, z, a1, a2, a3, -, a5⟩ := he.2 l
  have hz : Rides w.1.col (shape w.1.n α c (r.posAt (z + 1))) (shape w.1.n α c (aimAt r (z + 1))) Ξ b l := by
    by_contra hR
    obtain ⟨b1, -, keep⟩ := entry_succ hr hn h2 (all z (by omega) (by omega)).1 (all z (by omega) (by omega)).2.1
    have hlz := ((all z (by omega) (by omega)).2.2 b l).2 hl
    have hlz' := ((all (z + 1) (by omega) (by omega)).2.2 b l).2 hl
    have hR0 := fun h => hR (keep b l hlz h)
    have e0 := zero z (by omega) (by omega)
    have e0 : togo α c Ξ b w.1.col (r.posAt z) (aimAt r z) l = 0 := e0
    unfold togo at e0
    rw [ite_eq_right hR0] at e0
    have e1 := toHome_zero e0
    have e2 : shape w.1.n α c (r.posAt (z + 1)) l = (b, Ξ) := by
      rw [← e1]; unfold shape; rw [completes_aim a5]
    exact ((b1.2.2.lead b l hlz').resolve_left hR).2.2.1 (by rw [e2])
  have key : ∀ t ≥ z + 1, t ≤ T →
      Rides w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) Ξ b l := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hz
    | succ t ht ih =>
      intro hT
      have a := all t (by omega) (by omega)
      exact (entry_succ hr hn h2 a.1 a.2.1).2.2 b l ((a.2.2 b l).2 hl) (ih (by omega))
  exact key T (by omega) le_rfl

end

end MobilityMatters.Survey.Separation.Async.Revised.Three
