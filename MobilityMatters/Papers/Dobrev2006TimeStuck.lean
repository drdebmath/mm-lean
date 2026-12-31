module

public import MobilityMatters.Papers.Dobrev2006TimeWitness

@[expose] public section

/-!
# A phase that never ends (`proof/bhs-time-lower-bound.md`, §4, Case 1): the bookkeeping

The region of a phase (`Reg`: `KO`, the open hub, the node behind the closed boundary) is
explored after the flip; along the play the regions grow.  If the game never ends, the phase is
constant from the time `t₀` of its last flip, the decisions from some `t₁`; no agent is ever blocked
at the hub's spine neighbour (the flip would have happened); the decided nodes of the open cell are
a prefix.
-/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {M d : ℕ}

/-- The region of a phase: where agents and the ends of their links are. -/
def Reg (ph : Ph) (x : Nd M d) : Prop := KO ph x ∨ x = openHub ph ∨ x = closedTgt ph

section RegFlip

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

lemma reg_flip (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) {x : Nd M d} (hx : Reg ph x) :
    KO ph.flip x := by
  have hjo := jo_lt hM hd ph hb; have hjc := jc_lt hM hd ph hb
  rcases hx with h | rfl | rfl
  · exact Or.inl (KO_flip hM hd h)
  · exact Or.inl (openHub_flip hM hd ph (by omega))
  · exact Or.inr (closedTgt_flip hM hd ph (by omega)).1

lemma KO_reg {ph : Ph} {x : Nd M d} (h : KO ph x) : Reg ph x := Or.inl h

end RegFlip

section Along

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)
  (hF : F + 4 ≤ 2 * M) (hF1 : 1 ≤ F)
include hF hF1

/-- **The regions grow along the play**: a later phase contains the region of an earlier,
different phase in its `KO`. -/
lemma reg_mono (hS : ∀ t, ¬ Ended F (vrun hcF P F hk t).ph) {t t' : ℕ} (htt : t ≤ t') :
    (vrun hcF P F hk t').ph = (vrun hcF P F hk t).ph ∨
      ∀ x : Nd M d, Reg (vrun hcF P F hk t).ph x → KO (vrun hcF P F hk t').ph x := by
  have hM := hcF.hM; have hd := hcF.hd
  induction t', htt using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ t' htt ih =>
    have hI := inv_vrun hcF P F hk hF hF1 t'
    have hb := bounds_of F _ hI.shape (hS t') hF
    rcases vstep_ph hcF P F hk t' (vrun hcF P F hk t') with h | ⟨h, -⟩
    · change (vstep hcF P F hk t' _).ph = _ ∨ ∀ x, _ → KO (vstep hcF P F hk t' _).ph x
      rw [h]; exact ih
    · change (vstep hcF P F hk t' _).ph = _ ∨ ∀ x, _ → KO (vstep hcF P F hk t' _).ph x
      rw [h]
      right
      rcases ih with ih | ih
      · intro x hx; rw [← ih] at hx; exact reg_flip hM hd _ hb hx
      · intro x hx; exact reg_flip hM hd _ hb (KO_reg hM hd (ih x hx))

/-- The positions and the ends of the links of the agents are in the region of the phase. -/
lemma pos_reg (hS : ∀ t, ¬ Ended F (vrun hcF P F hk t).ph) (t : ℕ) (i : Fin k) :
    KO (vrun hcF P F hk t).ph ((vrun hcF P F hk t).cfg.pos i) := by
  exact ((inv_vrun hcF P F hk hF hF1 t).game (hS t)).pos i

lemma tgt_reg (hS : ∀ t, ¬ Ended F (vrun hcF P F hk t).ph) (t : ℕ) (i : Fin k) (p : Fin d)
    (hp : (vrun hcF P F hk t).cfg.status i = .transit p) :
    Reg (vrun hcF P F hk t).ph ((vnet hcF (vrun hcF P F hk t).dec).nbr
      ((vrun hcF P F hk t).cfg.pos i) p) := by
  obtain ⟨-, hdr⟩ := ((inv_vrun hcF P F hk hF hF1 t).game (hS t)).tr i p hp
  rcases hdr with ⟨-, -, h⟩ | ⟨-, -, h⟩ | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h.1

open Classical in
/-- The number of decided bits. -/
noncomputable def ndec (dec : Nd M d → Option Bool) : ℕ :=
  (Finset.univ.filter (fun x => dec x ≠ none)).card

omit hF hF1 in
lemma ndec_mono : Monotone (fun t => ndec (vrun hcF P F hk t).dec) := by
  intro t t' htt
  classical
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [dec_stable hcF P F hk htt x hx]; exact hx

omit hF hF1 in
/-- **The decisions are eventually constant.** -/
lemma dec_const : ∃ t₁, ∀ t, t₁ ≤ t → (vrun hcF P F hk t).dec = (vrun hcF P F hk t₁).dec := by
  classical
  obtain ⟨t₁, ht₁⟩ := eventually_const _ (ndec_mono hcF P F hk) (Fintype.card (Nd M d))
    (fun t => (Finset.card_le_univ _))
  refine ⟨t₁, fun t htt => funext fun x => ?_⟩
  have hsub : Finset.univ.filter (fun x => (vrun hcF P F hk t₁).dec x ≠ none) ⊆
      Finset.univ.filter (fun x => (vrun hcF P F hk t).dec x ≠ none) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [dec_stable hcF P F hk htt y hy]; exact hy
  have heq := Finset.eq_of_subset_of_card_le hsub (by have := ht₁ t htt; simp only [ndec] at this; omega)
  by_cases hx : (vrun hcF P F hk t₁).dec x = none
  · have : x ∉ Finset.univ.filter (fun x => (vrun hcF P F hk t).dec x ≠ none) := by
      rw [← heq]; simp [hx]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
    rw [this, hx]
  · exact dec_stable hcF P F hk htt x hx

/-- **The phase is eventually constant**, from the time of the last flip. -/
lemma ph_const (hS : ∀ t, ¬ Ended F (vrun hcF P F hk t).ph) :
    ∃ t₀, (∀ t, t₀ ≤ t → (vrun hcF P F hk t).ph = (vrun hcF P F hk t₀).ph) ∧
      (0 < t₀ → (vrun hcF P F hk (t₀ - 1)).ph ≠ (vrun hcF P F hk t₀).ph) := by
  classical
  have hex : ∃ t₀, ∀ t, t₀ ≤ t → (vrun hcF P F hk t).ph = (vrun hcF P F hk t₀).ph := by
    obtain ⟨t₀, ht₀⟩ := eventually_const _ (nflips_mono hcF P F hk) F (fun t => by
      have := hS t; unfold Ended at this; unfold nflips; omega)
    exact ⟨t₀, fun t htt => ph_eq_of_nflips (inv_vrun hcF P F hk hF hF1 t).shape
      (inv_vrun hcF P F hk hF hF1 t₀).shape (ht₀ t htt)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun hpos he => ?_⟩
  have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  apply this
  intro t htt
  rcases Nat.eq_or_lt_of_le htt with h | h
  · rw [h]
  · rw [Nat.find_spec hex t (by omega), he]

end Along

/-! ### No step without a flip leaves `d - 1` agents blocked at the open hub -/

section NoFlip

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)

lemma flip_ne (ph : Ph) : ph.flip ≠ ph := by
  intro h
  have := congrArg (fun p : Ph => p.a + p.c) h
  simp only [Ph.flip_sum] at this; omega

/-- A step that does not flip keeps the decisions of the departure and leaves fewer than `d - 1`
agents blocked at the open hub. -/
lemma vstep_noflip (t : ℕ) (st : VSt S W M d k) (hE : ¬ Ended F st.ph)
    (h : (vstep hcF P F hk t st).ph = st.ph) :
    (vstep hcF P F hk t st).dec = departDec hcF P F st.ph st.dec st.cfg (ev F hk t st) ∧
      openCount st.ph (vstep hcF P F hk t st).dec (vstep hcF P F hk t st).cfg < d - 1 := by
  rcases vstep_ph hcF P F hk t st with h1 | ⟨h1, -, -⟩
  · unfold vstep at h ⊢
    simp only at h ⊢
    split_ifs at h ⊢ with h2
    · exact absurd h (flip_ne _)
    · exact absurd h (flip_ne _)
    · push Not at h2
      exact ⟨rfl, h2 hE⟩
  · rw [h] at h1; exact absurd h1.symm (flip_ne _)

end NoFlip

/-! ### The decided nodes of the open cell form a prefix; no agent is blocked at the hub's spine
neighbour -/

section Excl

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ}

/-- A decided node of the open cell has its predecessor decided. -/
lemma dec_down (ph : Ph) (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k)
    (hg : GameInv hcF ph dec c) (hjo : ph.jo < M) {o : ℕ} (ho : o + 3 ≤ d) (h0 : 0 < o)
    (h : dec (nd ph.lft ph.jo o) ≠ none) : dec (nd ph.lft ph.jo (o - 1)) ≠ none := by
  have hx : openP ph (nd ph.lft ph.jo o : Nd M d) := (openP_nd hjo (by omega)).mpr ⟨rfl, rfl, by omega⟩
  have hxc : ChordP (nd ph.lft ph.jo o : Nd M d) := by
    rw [nd_eq _ hjo (by omega)]; simp only [ChordP]; omega
  obtain ⟨j, p, -, hjx, -⟩ := hg.wit _ hx hxc h
  have := hg.frontP j (by rw [hjx]; exact hx) (by rw [hjx, nd_eq _ hjo (by omega)]; simpa [off])
  rw [hjx] at this
  have he : inNd (nd ph.lft ph.jo o : Nd M d) = nd ph.lft ph.jo (o - 1) := by
    rw [nd_eq _ hjo (by omega)]; simp [inNd, inN, h0]
  rwa [he] at this

lemma dec_down_all (ph : Ph) (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k)
    (hg : GameInv hcF ph dec c) (hjo : ph.jo < M) {o₀ : ℕ} (ho : o₀ + 3 ≤ d)
    (h : dec (nd ph.lft ph.jo o₀) ≠ none) : ∀ o, o ≤ o₀ → dec (nd ph.lft ph.jo o) ≠ none := by
  intro o hle
  induction hn : o₀ - o generalizing o with
  | zero => have : o = o₀ := by omega
            rw [this]; exact h
  | succ n ih =>
    have := ih (o + 1) (by omega) (by omega)
    have := dec_down hcF ph dec c hg hjo (o := o + 1) (by omega) (by omega) this
    simpa using this

/-- **The prefix of decided nodes.** -/
lemma prefix_exists (ph : Ph) (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k)
    (hg : GameInv hcF ph dec c) (hjo : ph.jo < M) :
    ∃ m, m + 2 ≤ d ∧ (∀ o, o < m → dec (nd ph.lft ph.jo o) ≠ none) ∧
      (∀ o, m ≤ o → o + 2 < d → dec (nd ph.lft ph.jo o) = none) := by
  classical
  have hd := hcF.hd
  have hex : ∃ o, o + 2 = d ∨ dec (nd ph.lft ph.jo o) = none := ⟨d - 2, Or.inl (by omega)⟩
  refine ⟨Nat.find hex, ?_, fun o ho => ?_, fun o ho ho2 => ?_⟩
  · have := Nat.find_min' hex (show d - 2 + 2 = d ∨ _ from Or.inl (by omega)); omega
  · have := Nat.find_min hex ho; push Not at this; exact this.2
  · by_contra hc
    have hall := dec_down_all hcF ph dec c hg hjo (o₀ := o) (by omega) hc (Nat.find hex) ho
    rcases Nat.find_spec hex with h1 | h1
    · omega
    · exact hall h1

/-- **No agent is blocked at the hub's spine neighbour** while fewer than `d - 1` agents are
blocked at the open hub: it would have the whole prefix of the cell decided, each decided node
with its own blocked agent. -/
lemma blockedY_chord (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) (dec : Nd M d → Option Bool)
    (c : Config (Nd M d) S W d k) (hg : GameInv hcF ph dec c) (hcnt : openCount ph dec c < d - 1)
    (i : Fin k) (hi : BlockedY ph dec c i) : ChordP (c.pos i) := by
  classical
  have hM := hcF.hM; have hd := hcF.hd
  have hjo : ph.jo < M := by have := jo_lt hM hd ph hb; omega
  by_contra hnc
  obtain ⟨p, hp, hio, hpl⟩ := hi
  obtain ⟨j₀, o₀, hx, hj₀, ho₀⟩ := openP_cell hio
  have ho₀' : o₀.val = d - 2 := by
    rw [hx] at hnc; simp only [ChordP] at hnc; omega
  have hxe : c.pos i = nd ph.lft ph.jo (d - 2) := by
    rw [hx, nd_eq _ (by omega) (by omega)]; congr 1
    · exact Fin.ext hj₀
    · exact Fin.ext ho₀'
  have h0 : 0 < off (c.pos i) := by rw [hx]; simp [off]; omega
  have hdec := hg.frontP i hio h0
  have he : inNd (c.pos i) = nd ph.lft ph.jo (d - 3) := by
    rw [hxe, nd_eq _ hjo (by omega)]; simp [inNd, inN, show 0 < d - 2 by omega]
    congr 1
  rw [he] at hdec
  have hall := dec_down_all hcF ph dec c hg hjo (o₀ := d - 3) (by omega) hdec
  have hw : ∀ o : Fin (d - 2), ∃ j, BlockedY ph dec c j ∧ c.pos j = nd ph.lft ph.jo o.val := by
    intro o
    have ho := o.isLt
    have hopen : openP ph (nd ph.lft ph.jo o.val : Nd M d) :=
      (openP_nd hjo (by omega)).mpr ⟨rfl, rfl, by omega⟩
    have hch : ChordP (nd ph.lft ph.jo o.val : Nd M d) := by
      rw [nd_eq _ hjo (by omega)]; simp only [ChordP]; omega
    obtain ⟨j, q, hq, hjx, hql⟩ := hg.wit _ hopen hch (hall o.val (by omega))
    exact ⟨j, ⟨q, hq, by rw [hjx]; exact hopen, by rw [hjx]; exact hql⟩, hjx⟩
  choose f hf using hw
  let g : Fin (d - 1) → Fin k := fun o => if h : o.val < d - 2 then f ⟨o.val, h⟩ else i
  have hgpos : ∀ o : Fin (d - 1), c.pos (g o) = nd ph.lft ph.jo o.val := by
    intro o; simp only [g]; split_ifs with h
    · exact (hf _).2
    · rw [hxe]; congr 1; omega
  have hgbl : ∀ o : Fin (d - 1), BlockedY ph dec c (g o) := by
    intro o; simp only [g]; split_ifs with h
    · exact (hf _).1
    · exact ⟨p, hp, hio, hpl⟩
  have hinj : Function.Injective g := by
    intro o o' h
    have h1 := hgpos o; rw [h, hgpos o'] at h1
    exact Fin.ext (nd_inj hM hd hjo (by have := o.isLt; omega) hjo (by have := o'.isLt; omega)
      h1.symm).2.2
  have : d - 1 ≤ openCount ph dec c := by
    unfold openCount
    have himg : Finset.univ.image g ⊆ Finset.univ.filter (fun j => BlockedY ph dec c j) := by
      intro j hj
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
      obtain ⟨o, rfl⟩ := hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hgbl o
    calc d - 1 = (Finset.univ.image g).card := by
          rw [Finset.card_image_of_injective _ hinj]; simp
      _ ≤ _ := by convert Finset.card_le_card himg
  omega

end Excl

end MobilityMatters.Papers.Dobrev2006TimeLower
