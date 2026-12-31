module

public import MobilityMatters.Papers.Dobrev2006TimePhases

@[expose] public section

/-!
# The witness graph of a phase that never ends (`proof/bhs-time-lower-bound.md`, §4, Case 1)

For a phase `ph` and `m ≤ d - 2`: the same nodes as the final graph; `bh` moved into the closed
boundary; the chords of the first `m` nodes of the open cell go to `bh` (`cW ph m`).  Its list at
every node of `KO ph` is the final graph's list with the blocked links redirected to `bh`
(`nb_cW`).
-/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {M d : ℕ}

/-- **The witness configuration.** -/
def cW (ph : Ph) (m : ℕ) : Cfg M d :=
  ⟨if ph.lft then closedEnd ph else closedTgt ph, some (ph.lft, ph.jo), m⟩

/-- The nodes whose chord goes to `bh`. -/
def RedN (ph : Ph) (m : ℕ) (y : Nd M d) : Prop := ∃ o : ℕ, o < m ∧ y = nd ph.lft ph.jo o

open Classical in
/-- The redirection of the blocked links. -/
noncomputable def repl (ph : Ph) (m : ℕ) (y w : Nd M d) : Nd M d :=
  if (RedN ph m y ∧ w = openHub ph) ∨ (y = closedEnd ph ∧ w = closedTgt ph) then .bh else w

section W

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

lemma bsucc_closedEnd (ph : Ph) (hl : ph.lft = true) (hjc : ph.jc < M) :
    bsucc (closedEnd ph : Nd M d) = closedTgt ph := by
  unfold closedEnd closedTgt
  rw [hl]
  simp only [Bool.not_true]
  split_ifs with h0
  · rw [h0]; simp [bsucc]
  · rw [nd_eq false (by omega) (by omega), nd_eq false hjc (by omega)]
    simp only [bsucc]
    split_ifs with h1 h2 <;> simp_all [Fin.ext_iff] <;> omega

lemma bsucc_closedTgt (ph : Ph) (hl : ph.lft = false) (hjc : ph.jc < M) :
    bsucc (closedTgt ph : Nd M d) = closedEnd ph := by
  unfold closedEnd closedTgt
  rw [hl]
  simp only [Bool.not_false]
  rw [nd_eq true hjc (by omega)]
  simp only [bsucc]
  split_ifs with h0 h1 h2 h2 <;> simp_all [Fin.ext_iff, nd] <;> omega

lemma cW_gv (ph : Ph) (m : ℕ) (hjc : ph.jc < M) :
    (cW ph m : Cfg M d).gv = if ph.lft then closedTgt ph else closedEnd ph := by
  unfold Cfg.gv cW
  cases hl : ph.lft
  · simp only [Bool.false_eq_true, ite_false]; exact bsucc_closedTgt hM hd ph hl hjc
  · simp only [ite_true]; exact bsucc_closedEnd hM hd ph hl hjc

lemma cW_ok (ph : Ph) (m : ℕ) (hjc : ph.jc < M) (hjo : ph.jo < M) (hm : m + 2 ≤ d) :
    (cW ph m : Cfg M d).Ok := by
  refine ⟨hM, hd, ?_, hm, ?_, ?_⟩
  · unfold cW closedEnd closedTgt
    cases hl : ph.lft
    · right; right
      exact ⟨⟨ph.jc, hjc⟩, ⟨0, by omega⟩, by simp [nd_eq true hjc (show 0 < d by omega)], rfl⟩
    · simp only [ite_true]
      split_ifs with h0
      · left; rfl
      · right; left
        exact ⟨⟨ph.jc - 1, by omega⟩, ⟨d - 1, by omega⟩, nd_eq false (by omega) (by omega),
          by simp; omega⟩
  · intro s j h; simp only [cW, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hjo
  · intro s j o h
    simp only [cW, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hj⟩ := h
    have hce : ∀ y : Nd M d, (y = closedEnd ph ∨ y = closedTgt ph) → y ≠ .cell ph.lft j o := by
      rintro y (rfl | rfl)
      · unfold closedEnd; split_ifs
        · simp
        · rw [nd_eq _ (by omega) (by omega)]; simp
      · unfold closedTgt; rw [nd_eq _ hjc (by omega)]; simp
    rw [cW_gv hM hd ph m hjc]
    simp only [cW]
    split_ifs
    · exact ⟨hce _ (Or.inl rfl), hce _ (Or.inr rfl)⟩
    · exact ⟨hce _ (Or.inr rfl), hce _ (Or.inl rfl)⟩

end W

/-! ## The witness lists are the final lists with the blocked links redirected -/

section Lists

variable (hM : 1 ≤ M) (hd : 4 ≤ d) (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) (m : ℕ)
  (hm : m + 2 ≤ d)
include hM hd hb

lemma jo_lt : ph.jo + 1 < M := by unfold Ph.jo; split_ifs <;> omega
lemma jc_lt : ph.jc + 1 < M := by unfold Ph.jc; split_ifs <;> omega

/-- The nodes of `KO` are none of the special nodes. -/
lemma KO_ne {x : Nd M d} (hx : KO ph x) :
    x ≠ .bh ∧ x ≠ closedTgt ph ∧ x ≠ openHub ph ∧ x ≠ (cF M d).gu ∧ x ≠ (cF M d).gv := by
  have h1 := jo_lt hM hd ph hb; have h2 := jc_lt hM hd ph hb
  have hside : ∀ s, ph.side s + 1 < M := by intro s; unfold Ph.side; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; rcases hx with h | h <;> cases h
  · rintro rfl
    unfold closedTgt at hx; rcases hx with h | h
    · rw [inK_nd (by omega) (by omega), side_not_lft] at h; omega
    · rw [openP_nd (by omega) (by omega)] at h; obtain ⟨h, -⟩ := h; cases hl : ph.lft <;> simp_all
  · rintro rfl
    unfold openHub at hx; rcases hx with h | h
    · rw [inK_nd (by omega) (by omega), side_lft] at h; omega
    · rw [openP_nd (by omega) (by omega)] at h; omega
  · rintro rfl
    rw [cF_gu hM hd] at hx; rcases hx with h | h
    · have := hside false; simp only [inK] at h; omega
    · simp only [openP] at h; omega
  · rintro rfl
    rw [cF_gv hM hd] at hx; rcases hx with h | h
    · have := hside true; simp only [inK] at h; omega
    · simp only [openP] at h; omega

lemma succ_cF_KO {x : Nd M d} (hx : KO ph x) : succ (cF M d) x = bsucc x := by
  obtain ⟨h1, -, -, h4, -⟩ := KO_ne hM hd ph hb hx
  simp [succ, h1, h4]

lemma pred_cF_KO {x : Nd M d} (hx : KO ph x) : pred (cF M d) x = bpred x := by
  obtain ⟨h1, -, -, -, h5⟩ := KO_ne hM hd ph hb hx
  simp [pred, h1, h5]

omit hb in
lemma redN_cell {x : Nd M d} (hx : RedN ph m x) (hm : m + 2 ≤ d) (hjo : ph.jo < M) :
    ∃ o : Fin d, x = .cell ph.lft ⟨ph.jo, hjo⟩ o ∧ o.val + 2 < d ∧ o.val < m := by
  obtain ⟨o, ho, rfl⟩ := hx
  exact ⟨⟨o, by omega⟩, nd_eq _ hjo (by omega), by simp; omega, ho⟩

/-- A red node's spine neighbours are not the open hub. -/
lemma redN_spine {x : Nd M d} (hx : RedN ph m x) (hm : m + 2 ≤ d) :
    bsucc x ≠ openHub ph ∧ bpred x ≠ openHub ph := by
  have hjo := jo_lt hM hd ph hb
  obtain ⟨o, rfl, ho, -⟩ := redN_cell hM hd ph m hx hm (by omega)
  unfold openHub
  rw [nd_eq _ (by omega) (show d - 1 < d by omega)]
  exact bsucc_cell_ne _ _ o _ (by simp; omega) (by simp; omega)

lemma closedEnd_spine :
    (ph.lft = true → bsucc (closedEnd ph : Nd M d) = closedTgt ph ∧
      bpred (closedEnd ph : Nd M d) ≠ closedTgt ph) ∧
    (ph.lft = false → bpred (closedEnd ph : Nd M d) = closedTgt ph ∧
      bsucc (closedEnd ph : Nd M d) ≠ closedTgt ph) := by
  have hjc := jc_lt hM hd ph hb
  have hce : (closedEnd ph : Nd M d) ≠ .bh := by
    unfold closedEnd; split_ifs
    · simp
    · rw [nd_eq _ (by omega) (by omega)]; simp
  have hct : (closedTgt ph : Nd M d) ≠ .bh := by
    unfold closedTgt; rw [nd_eq _ (by omega) (by omega)]; simp
  constructor
  · intro hl
    have h1 := bsucc_closedEnd hM hd ph hl (by omega)
    refine ⟨h1, fun h2 => ?_⟩
    have := bsucc_bsucc_ne hM hd (closedEnd ph : Nd M d) hce
    rw [h1, ← h2, bsucc_bpred hM (by omega)] at this
    exact this rfl
  · intro hl
    have h1 := bsucc_closedTgt hM hd ph hl (by omega)
    refine ⟨by rw [← h1, bpred_bsucc hM (by omega)], fun h2 => ?_⟩
    have := bsucc_bsucc_ne hM hd (closedTgt ph : Nd M d) hct
    rw [h1, h2] at this
    exact this rfl

lemma repl_of_not {y w : Nd M d} (h1 : ¬ (RedN ph m y ∧ w = openHub ph))
    (h2 : ¬ (y = closedEnd ph ∧ w = closedTgt ph)) : repl ph m y w = w := by
  unfold repl; rw [if_neg (not_or.mpr ⟨h1, h2⟩)]

lemma repl_of_KO {y w : Nd M d} (hw : KO ph w) : repl ph m y w = w := by
  obtain ⟨-, h2, h3, -, -⟩ := KO_ne hM hd ph hb hw
  exact repl_of_not hM hd ph hb m (fun h => h3 h.2) (fun h => h2 h.2)

lemma succ_cW {x : Nd M d} (hx : KO ph x) (hm : m + 2 ≤ d) :
    succ (cW ph m) x = repl ph m x (succ (cF M d) x) := by
  rw [succ_cF_KO hM hd ph hb hx]
  obtain ⟨hxb, hxt, -, -, -⟩ := KO_ne hM hd ph hb hx
  have hsp := closedEnd_spine hM hd ph hb
  have hred : ∀ y : Nd M d, RedN ph m y → bsucc y ≠ openHub ph :=
    fun y h => (redN_spine hM hd ph hb m h hm).1
  unfold succ cW
  simp only
  by_cases hl : ph.lft = true
  · simp only [hl, ite_true]
    by_cases hce : x = closedEnd ph
    · rw [if_pos hce]; unfold repl; rw [if_pos (Or.inr ⟨hce, by rw [hce]; exact (hsp.1 hl).1⟩)]
    · rw [if_neg hce, if_neg hxb]
      exact (repl_of_not hM hd ph hb m (fun h => hred x h.1 h.2) (fun h => hce h.1)).symm
  · have hl' : ph.lft = false := by simpa using hl
    simp only [hl', Bool.false_eq_true, ite_false]
    rw [if_neg hxt, if_neg hxb]
    refine (repl_of_not hM hd ph hb m (fun h => hred x h.1 h.2) (fun h => ?_)).symm
    exact (hsp.2 hl').2 (h.1 ▸ h.2)

lemma pred_cW {x : Nd M d} (hx : KO ph x) (hm : m + 2 ≤ d) :
    pred (cW ph m) x = repl ph m x (pred (cF M d) x) := by
  rw [pred_cF_KO hM hd ph hb hx]
  obtain ⟨hxb, hxt, -, -, -⟩ := KO_ne hM hd ph hb hx
  have hsp := closedEnd_spine hM hd ph hb
  have hred : ∀ y : Nd M d, RedN ph m y → bpred y ≠ openHub ph :=
    fun y h => (redN_spine hM hd ph hb m h hm).2
  have hjc := jc_lt hM hd ph hb
  unfold pred
  rw [cW_gv hM hd ph m (by omega)]
  simp only [cW]
  by_cases hl : ph.lft = true
  · simp only [hl, ite_true]
    rw [if_neg hxt, if_neg hxb]
    refine (repl_of_not hM hd ph hb m (fun h => hred x h.1 h.2) (fun h => ?_)).symm
    exact (hsp.1 hl).2 (h.1 ▸ h.2)
  · have hl' : ph.lft = false := by simpa using hl
    simp only [hl', Bool.false_eq_true, ite_false]
    by_cases hce : x = closedEnd ph
    · rw [if_pos hce]; unfold repl; rw [if_pos (Or.inr ⟨hce, by rw [hce]; exact (hsp.2 hl').1⟩)]
    · rw [if_neg hce, if_neg hxb]
      exact (repl_of_not hM hd ph hb m (fun h => hred x h.1 h.2) (fun h => hce h.1)).symm

lemma inw_cW {x : Nd M d} (hx : KO ph x) (hm : m + 2 ≤ d) (s : Bool) :
    inw (cW ph m) x s = repl ph m x (inw (cF M d) x s) := by
  cases s
  · exact pred_cW hM hd ph hb m hx hm
  · exact succ_cW hM hd ph hb m hx hm

lemma outw_cW {x : Nd M d} (hx : KO ph x) (hm : m + 2 ≤ d) (s : Bool) :
    outw (cW ph m) x s = repl ph m x (outw (cF M d) x s) := by
  cases s
  · exact succ_cW hM hd ph hb m hx hm
  · exact pred_cW hM hd ph hb m hx hm

omit hM hd hb in
lemma redB_cW (s : Bool) (j o : ℕ) :
    redB (cW ph m : Cfg M d) s j o = true ↔ s = ph.lft ∧ j = ph.jo ∧ o < m := by
  rw [redB_true]
  simp only [cW, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1.symm, h2.symm, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1.symm, h2.symm⟩, h3⟩

lemma closedEnd_off (s : Bool) (j : Fin M) (o : Fin d) (ho : o.val + 2 < d) :
    (Nd.cell s j o : Nd M d) ≠ closedEnd ph := by
  have hjc := jc_lt hM hd ph hb
  unfold closedEnd; split_ifs
  · simp
  · rw [nd_eq _ (by omega) (by omega)]; simp only [ne_eq, Nd.cell.injEq, not_and]
    intro _ _ h; have := congrArg Fin.val h; simp at this; omega

lemma chordT_cW (s : Bool) (j : Fin M) (o : Fin d) (ho : o.val + 2 < d) (hm : m + 2 ≤ d) :
    chordT (cW ph m) s j.val o.val = repl ph m (.cell s j o) (chordT (cF M d) s j.val o.val) := by
  have hjo := jo_lt hM hd ph hb
  rw [cF_chordT hM hd]
  unfold chordT
  by_cases hr : redB (cW ph m : Cfg M d) s j.val o.val = true
  · rw [if_pos hr]
    obtain ⟨rfl, hj, hom⟩ := (redB_cW ph m s j o).mp hr
    unfold repl
    rw [if_pos (Or.inl ⟨⟨o.val, hom, by rw [nd_eq _ (by omega) o.isLt]; congr 1; exact Fin.ext hj⟩,
      by unfold openHub; rw [hj]⟩)]
  · rw [if_neg hr]
    refine (repl_of_not hM hd ph hb m (fun h => hr ?_) (fun h => closedEnd_off hM hd ph hb s j o ho h.1)).symm
    obtain ⟨⟨o', ho', he⟩, -⟩ := h
    rw [nd_eq _ (by omega) (by omega)] at he
    simp only [Nd.cell.injEq] at he
    have hj := congrArg Fin.val he.2.1; have ho2 := congrArg Fin.val he.2.2
    simp only at hj ho2
    exact (redB_cW ph m _ _ _).mpr ⟨he.1, hj, by omega⟩

lemma chordsInto_cW (s : Bool) (j : Fin M) (o : Fin d) (hK : inK ph (.cell s j o)) :
    chordsInto (cW ph m) s j.val = (chordsInto (cF M d) s j.val).map (repl ph m (.cell s j o)) := by
  have hjc := jc_lt hM hd ph hb
  have hnot : ¬ (s = ph.lft ∧ j.val = ph.jo) := by
    rintro ⟨rfl, hj⟩; simp only [inK, side_lft] at hK; omega
  have h1 : chordsInto (cW ph m) s j.val = chordsInto (cF M d) s j.val := by
    unfold chordsInto
    congr 1
    apply List.filter_congr
    intro o' _
    have : redB (cW ph m : Cfg M d) s j.val o' = false := by
      by_contra h; simp only [Bool.not_eq_false] at h
      exact hnot ⟨((redB_cW ph m _ _ _).mp h).1, ((redB_cW ph m _ _ _).mp h).2.1⟩
    have h2 : redB (cF M d) s j.val o' = false := by simp [redB, cF]
    rw [this, h2]
  have key : ∀ w ∈ chordsInto (cF M d) s j.val, repl ph m (.cell s j o) w = id w := by
    intro w hw
    obtain ⟨o', ho', -, rfl⟩ := (mem_chordsInto j.isLt w).mp hw
    apply repl_of_not hM hd ph hb m
    · rintro ⟨-, he⟩
      unfold openHub at he
      rw [nd_eq _ (by have := jo_lt hM hd ph hb; omega) (by omega)] at he
      simp only [Nd.cell.injEq] at he
      have h3 := congrArg Fin.val he.2.2; simp at h3; omega
    · rintro ⟨hxe, he⟩
      unfold closedTgt at he
      rw [nd_eq _ (by omega) (by omega)] at he
      simp only [Nd.cell.injEq] at he
      have h3 := congrArg Fin.val he.2.1; simp at h3
      unfold closedEnd at hxe
      split_ifs at hxe with h0
      rw [nd_eq _ (by omega) (by omega)] at hxe
      simp only [Nd.cell.injEq] at hxe
      have h4 := congrArg Fin.val hxe.2.1; simp at h4; omega
  rw [h1, List.map_congr_left key, List.map_id]

/-- **The witness lists**: at every node of `KO`, the final list with the blocked links
redirected to `bh`. -/
lemma nb_cW (hub : Nd M d → Bool) {x : Nd M d} (hx : KO ph x) (hm : m + 2 ≤ d) :
    nb (cW ph m) hub x = (nb (cF M d) hub x).map (repl ph m x) := by
  cases x with
  | bh => exact absurd rfl (KO_ne hM hd ph hb hx).1
  | home =>
    simp only [nb, List.map_cons, List.map_nil, succ_cW hM hd ph hb m hx hm,
      pred_cW hM hd ph hb m hx hm]
  | cell s j o =>
    simp only [nb]
    by_cases h1 : o.val + 2 < d
    · rw [if_pos h1, if_pos h1]
      cases hub (.cell s j o) <;>
        simp [inw_cW hM hd ph hb m hx hm, outw_cW hM hd ph hb m hx hm,
          chordT_cW hM hd ph hb m s j o h1 hm]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : o.val + 2 = d
      · rw [if_pos h2, if_pos h2]
        simp [inw_cW hM hd ph hb m hx hm, outw_cW hM hd ph hb m hx hm]
      · rw [if_neg h2, if_neg h2]
        have hK : inK ph (.cell s j o) := by
          rcases hx with h | h
          · exact h
          · simp only [openP] at h; omega
        simp [inw_cW hM hd ph hb m hx hm, outw_cW hM hd ph hb m hx hm,
          chordsInto_cW hM hd ph hb m s j o hK]

end Lists

end MobilityMatters.Papers.Dobrev2006TimeLower
