module

public import MobilityMatters.Survey.MutualVisibility.Shared.DupOuterSight
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpSight
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1Rule

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertNoEntryTopB2 (piece of #3796, `no_entry_s1`)

[Bhagat2024Fat] Lemma 3.1 (two entrants), case S1, pp. 87–88: case S1 before the first ready time, an inner `off` robot of the topmost start line never sees branch 2 of MarkEntry (it is not a corner).
Consumer: `PhaseCertNoEntry.no_entry_s1` (hub task #3796), which supplies every hypothesis:
the certificate `hP` on the prefix up to the *Look* time `m`, the idle *Look* of `l ∉ {a, b}`
showing `off`, and the entering rule output `hin` (`EntryRuleS1.entry_rule_s1` reduces it to
MarkEntry or EntryRule.Branch4 of the global view).

Plan: on each side of l, if the end of that side is still at its start, l's nearest start line-mate on that side is at its start and seen; if the end left its start, it did so by a `cand` Compute of `candRule` whose Look saw every seen line-mate `cand`/`mid`, in particular its nearest line-mate n (seen, adjacent); `mid` is kept before the ready time (selectRule keeps a non-`off` colour, interRule needs TwoPiv, excluded by `g_no_two`), so n ≠ l (l is `off`) and n, or l's nearest line-mate between, stays at its start and is seen by l. Ends never come back over the line between (XA clause / outward moves).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, §3.2–3.4 (case S1) | `pre_top_b2` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryTopB2

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- Horizontal sight; the proof is shared with `PivotsS1UpLeft.ul_sight` (`Shared.DupOuterSight`). -/
theorem outer_sight {k : ℕ} (c : Fin k → P) (hsep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (l n : Fin k) (_hln : l ≠ n) (Y : ℝ) (hl : c l 1 = Y) (hn : c n 1 = Y)
    (hbetw : ∀ m, m ≠ l → m ≠ n → c m 1 = Y →
      ¬ (min (c l 0) (c n 0) < c m 0 ∧ c m 0 < max (c l 0) (c n 0)))
    (hoff : ∀ m, m ≠ l → m ≠ n → c m 1 ≤ Y ∨ Y + 2 < c m 1 ∨
      max (c l 0) (c n 0) + 2 ≤ c m 0 ∨ c m 0 + 2 ≤ min (c l 0) (c n 0)) :
    SeesFatBoundary c l n :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupOuterSight.dup_outer_sight c hsep l n _hln Y hl hn hbetw hoff

/-- Two separated points of one horizontal line are at least 2 apart in `x`. -/
theorem start_gap {x y : P} (hsep : 2 ≤ dist x y) (h1 : x 1 = y 1) (h0 : x 0 ≤ y 0) :
    x 0 + 2 ≤ y 0 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupOuterSight.dup_start_gap hsep h1 h0

/-- A high observer sees every robot on the highest remaining line via their top points. -/
theorem high_view {k : ℕ} (c : Fin k → P) (i j : Fin k) (Y : ℝ)
    (sep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (hi : Y < c i 1) (hj : c j 1 = Y) (low : ∀ w, w ≠ i → c w 1 ≤ Y) :
    SeesFatBoundary c i j := by
  let p : P := !₂[c i 0, c i 1 + 1]
  let q : P := !₂[c j 0, Y + 1]
  refine ⟨p, Metric.mem_sphere.2 (PivotsS1UpSight.us_top _ _ rfl),
    q, Metric.mem_sphere.2 (PivotsS1UpSight.us_top _ _ hj), ?_⟩
  intro w hwi hwj
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz,hb⟩
  rw [segment_eq_image'] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  rw [Metric.mem_closedBall] at hb
  have h := (pc_vertical hb).1
  simp [p,q] at h
  have hw := low w hwi
  have he : u = 1 := by nlinarith [hu.2]
  subst u
  simp only [one_smul, add_sub_cancel] at hb
  have hs := (pc_unit_sq _ _).mp hb
  simp [q] at hs
  have hg := pc_sep_sq (sep w j hwj)
  rw [hj] at hg
  nlinarith

/-- All members of a prefix with an off inner robot at the end still show it off. -/
theorem off_before {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {Y : ℝ} {a b : Fin k} {m : ℕ} (top : ∀ i, inst.start i 1 ≤ Y)
    (hg : ∀ s ≤ m, G inst r Y a b s) (hn : ∀ s ≤ m, ¬ ReadyS1 r s)
    (l : Fin k) (la : l ≠ a) (lb : l ≠ b) (ho : colAt r m l = cOff) :
    ∀ s ≤ m, colAt r s l = cOff := by
  intro s hs
  induction hs using Nat.decreasingInduction with
  | self => exact ho
  | of_succ s hs ih =>
    by_contra h
    obtain ⟨u,hu,_,_,he,σ,_,hc⟩ := EntryLook.entry_look inst r d hadm s l (by rw [ih]; exact Ne.symm h)
    have hm := (((hg s hs.le l).1 la lb).1.resolve_left h)
    rw [he,hm,ih] at hc
    have ht := g_no_two (hg u (by omega)) top (hn u (by omega)) l σ
    change cOff = (gRule σ (r.posAt u l) cMid (viewAt r u l)).1 at hc
    simp [gRule,bRule,offRule,ht,selectRule, show cMid ≠ cOff by decide] at hc
    exact (by decide : cOff ≠ cMid) hc

def Ground (z : Col) : Prop := z = cOff ∨ z = cCand

theorem ground_pos {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {Y : ℝ} {t : ℕ} {c : Fin k} (en : EN inst r Y t c) (h : Ground (colAt r t c)) :
    r.posAt t c = inst.start c := by
  rcases en with ⟨_,hp,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩
  · exact hp
  · rw [hc] at h; exact absurd h (by unfold Ground; decide)
  · rcases hc with hc|hc|hc <;> rw [hc] at h <;> exact absurd h (by unfold Ground; decide)

theorem mark_only (p : P) (O : Finset (P × Col)) (hl : (lineS p O).Nonempty)
    (np : ∀ x ∈ O, x.2 ∉ pivFam) :
    (bRule p cOff O).1 = cOff ∨ (bRule p cOff O).1 = cCand ∨ (bRule p cOff O).1 = cMid := by
  have hp : pivs O = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
    np x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have nt : ¬ TwoPiv O := by simp [TwoPiv,hp]
  simp only [bRule, true_or, ite_true, offRule, nt, false_and, and_false, ite_false, selectRule,
    ne_eq, not_true_eq_false, hl.ne_empty, hp, Finset.card_empty, Nat.zero_ne_one, markCol]
  split_ifs <;> simp

theorem high_wait (p : P) (O : Finset (P × Col)) (Y : ℝ) (high : Y < p 1)
    (low : ∀ x ∈ oth p O, x.1 1 ≤ Y)
    (mid : ∃ x ∈ oth p O, x.2 = cMid)
    (off : ∃ x ∈ oth p O, x.1 1 = Y ∧ x.2 = cOff) :
    (bRule p cHmove O).1 = cHmove := by
  obtain ⟨x,hx,hy,hc⟩ := off
  have hb : x ∈ belowS p O := Finset.mem_filter.mpr ⟨hx,hy ▸ high⟩
  have hne : (belowS p O).Nonempty := ⟨x,hb⟩
  have hY : hl2Y p O = Y := by
    unfold hl2Y; rw [dite_eq_left hne]
    exact le_antisymm (Finset.sup'_le _ _ (fun z hz => low z (Finset.mem_filter.mp hz).1))
      (hy ▸ Finset.le_sup' (fun z : P × Col => z.1 1) hb)
  have guard : ∃ z ∈ hl2S p O, z.2 = cOff := ⟨x, Finset.mem_filter.mpr ⟨hb,hy.trans hY.symm⟩,hc⟩
  have hno : ¬ ((oth p O).filter (fun z => z.2 ∈ moverS1 ∧ p 1 < z.1 1)).Nonempty := by
    rintro ⟨z,hz⟩
    obtain ⟨ho,_,hz⟩ := Finset.mem_filter.mp hz
    exact (not_lt_of_ge (low z ho)) (high.trans hz)
  change (hmoveRule p O).1 = cHmove
  unfold hmoveRule
  rw [dite_eq_right hno]
  split
  · rfl
  · rw [ite_eq_left (And.intro mid guard)]

def Adj {k : ℕ} (inst : PlaneInstance k) (Y : ℝ) (l n : Fin k) : Prop :=
  inst.start l 1 = Y ∧ inst.start n 1 = Y ∧ l ≠ n ∧
  ∀ j, inst.start j 1 = Y → ¬ (min (inst.start l 0) (inst.start n 0) < inst.start j 0 ∧
    inst.start j 0 < max (inst.start l 0) (inst.start n 0))

theorem adj_seen {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {Y : ℝ} {a b : Fin k} {s : ℕ} (cfg : S1Config inst Y a b)
    (hg : G inst r Y a b s) (xa : XA r (-1) a s) (xb : XA r 1 b s)
    (sep0 : ∀ x y, x ≠ y → 2 ≤ dist (inst.start x) (inst.start y))
    (sep : ∀ x y, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    {l n : Fin k} (adj : Adj inst Y l n)
    (pl : r.posAt s l = inst.start l) (pn : r.posAt s n = inst.start n) :
    (r.posAt s n,colAt r s n) ∈ lineS (r.posAt s l) (viewAt r s l) := by
  obtain ⟨top,_,ha,hb,ext⟩ := cfg
  obtain ⟨hl,hn,ne,bet⟩ := adj
  have hly := congrArg (fun p : P => p 1) pl |>.trans hl
  have hny := congrArg (fun p : P => p 1) pn |>.trans hn
  refine Finset.mem_filter.mpr ⟨PhaseCertificate.view_oth r s l n ne.symm ?_ (sep n l ne.symm),
    hny.trans hly.symm⟩
  refine outer_sight _ sep _ _ ne Y hly hny ?_ ?_
  · intro j _ _ hj
    have he := (g_hpos hg j).resolve_right (not_lt.mpr hj.le)
    rw [pl,pn,he]
    exact bet j (by rw [← he]; exact hj)
  · intro j jl jn
    rw [pl,pn]
    by_cases ja : j = a
    · subst j
      have h1 := start_gap (sep0 a l jl) (ha.trans hl.symm) (ext l hl).1
      have h2 := start_gap (sep0 a n jn) (ha.trans hn.symm) (ext n hn).1
      exact .inr (.inr (.inr (le_min (by linarith [xa.1]) (by linarith [xa.1]))))
    by_cases jb : j = b
    · subst j
      have h1 := start_gap (sep0 l b jl.symm) (hl.trans hb.symm) (ext l hl).2
      have h2 := start_gap (sep0 n b jn.symm) (hn.trans hb.symm) (ext n hn).2
      exact .inr (.inr (.inl (by rw [← max_add_add_right]; exact max_le (by linarith [xb.1]) (by linarith [xb.1]))))
    left; rw [g_unmoved hg j ja jb]; exact top j

theorem near_side {k : ℕ} {inst : PlaneInstance k} {Y : ℝ} {l w : Fin k}
    (hl : inst.start l 1 = Y) (hw : inst.start w 1 = Y) (e : ℝ)
    (he : e = 1 ∨ e = -1) (h : 0 < e * (inst.start w 0 - inst.start l 0)) :
    ∃ n, Adj inst Y l n ∧ 0 < e * (inst.start n 0 - inst.start l 0) ∧
        e * (inst.start n 0 - inst.start l 0) ≤ e * (inst.start w 0 - inst.start l 0) := by
  classical
  let S := Finset.univ.filter (fun j : Fin k => inst.start j 1 = Y ∧
    0 < e * (inst.start j 0 - inst.start l 0))
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,h⟩
  obtain ⟨n,hs,hm⟩ := Finset.exists_min_image S (fun j => e * (inst.start j 0 - inst.start l 0)) ⟨w,hwS⟩
  obtain ⟨_,hn,hp⟩ := Finset.mem_filter.mp hs
  refine ⟨n,⟨hl,hn,by rintro rfl; simp at hp,?_⟩,hp,hm w hwS⟩
  intro j hj hb
  rcases he with rfl|rfl
  · rw [min_eq_left (by linarith),max_eq_right (by linarith)] at hb
    have := hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,by linarith [hb.1]⟩)
    linarith [hb.2]
  · rw [min_eq_right (by linarith),max_eq_left (by linarith)] at hb
    have := hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,by linarith [hb.2]⟩)
    linarith [hb.1]

theorem mid_wait {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {Y : ℝ} {s : ℕ} {i l n : Fin k}
    (sep : ∀ x y, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (hi : Y < r.posAt s i 1) (low : ∀ w, w ≠ i → r.posAt s w 1 ≤ Y)
    (hl : r.posAt s l 1 = Y) (hn : r.posAt s n 1 = Y)
    (ho : colAt r s l = cOff) (hm : colAt r s n = cMid)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    (gRule σ (r.posAt s i) cHmove (viewAt r s i)).1 = cHmove := by
  have seen (j : Fin k) (hj : r.posAt s j 1 = Y) :
      (flipX σ (r.posAt s j),colAt r s j) ∈ oth (flipX σ (r.posAt s i)) (flipO σ (viewAt r s i)) := by
    have ne : j ≠ i := by rintro rfl; linarith
    exact oth_flip' hs (PhaseCertificate.view_oth r s i j ne
      (high_view _ i j Y sep hi hj low) (sep j i ne))
  refine high_wait _ (flipO σ (viewAt r s i)) Y (by simpa [flipX]) ?_
    ⟨_,seen n hn,hm⟩ ⟨_,seen l hl,by simpa [flipX],ho⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := oth_flip hs hx
  obtain ⟨j,hj,rfl⟩ := PhaseCertificate.oth_view hz
  simpa [flipX] using low j hj

def Guard (z w : Col) : Prop := Ground z ∨ ((z = cVmove ∨ z = cHmove) ∧ w = cMid)

theorem guard_np {z w : Col} (h : Guard z w) : z ∉ pivFam := by
  rcases h with (h|h) | ⟨h|h,_⟩ <;> rw [h] <;> decide

theorem guard_rule (p : P) (O : Finset (P × Col)) (z w : Col)
    (g : Guard z w) (np : ∀ x ∈ O, x.2 ∉ pivFam)
    (line : Ground z → ∃ x ∈ lineS p O, x.2 = w)
    (hw : w = cOff ∨ w = cMid)
    (waits : z = cHmove → w = cMid → (bRule p z O).1 = cHmove)
    (nem : (bRule p z O).1 ≠ cMid) : Guard (bRule p z O).1 w := by
  rcases g with (rfl|rfl) | ⟨rfl|rfl,hm⟩
  · obtain ⟨x,hx,_⟩ := line (.inl rfl)
    exact .inl ((mark_only p O ⟨x,hx⟩ np).imp_right (fun h => h.resolve_right nem))
  · obtain ⟨x,hx,hc⟩ := line (.inr rfl)
    change Guard (candRule p O).1 w
    unfold candRule
    split
    · rename_i hall
      refine .inr ⟨.inl rfl,?_⟩
      have h := hall x hx
      rw [hc] at h
      exact h.resolve_left (by rintro rfl; rcases hw with h|h <;> exact absurd h (by decide))
    · exact .inl (.inr rfl)
  · exact .inr ⟨.inr rfl,hm⟩
  · rw [waits rfl hm]; exact .inr ⟨.inr rfl,hm⟩

theorem guard_next {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {Y : ℝ} {a b : Fin k} {m : ℕ} (top : ∀ i, inst.start i 1 ≤ Y)
    (hg : ∀ s ≤ m, G inst r Y a b s) (hn : ∀ s ≤ m, ¬ ReadyS1 r s)
    {i n : Fin k} (ei : i = a ∨ i = b) (na : n ≠ a) (nb : n ≠ b)
    {t : ℕ} (ht : t < m)
    (prev : ∀ s ≤ t, Guard (colAt r s i) (colAt r s n))
    (np : ∀ s ≤ t, ∀ j, colAt r s j ∉ pivFam)
    (line : ∀ s ≤ t, Ground (colAt r s i) →
      (r.posAt s n,colAt r s n) ∈ lineS (r.posAt s i) (viewAt r s i))
    (waits : ∀ s ≤ t, colAt r s i = cHmove → colAt r s n = cMid →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (gRule σ (r.posAt s i) cHmove (viewAt r s i)).1 = cHmove) :
    Guard (colAt r (t+1) i) (colAt r (t+1) n) := by
  have carry (s : ℕ) (hs : s ≤ t) (g : Guard (colAt r (t+1) i) (colAt r s n)) :
      Guard (colAt r (t+1) i) (colAt r (t+1) n) := by
    rcases g with g|⟨h,hmid⟩
    · exact .inl g
    refine .inr ⟨h,?_⟩
    rcases ((hg _ ht n).1 na nb).1 with ho|hm
    · have h := off_before d hadm top (fun u hu => hg u (hu.trans ht))
        (fun u hu => hn u (hu.trans ht)) n na nb ho s (by omega)
      exact absurd (h.symm.trans hmid) (by decide)
    · exact hm
  by_cases he : colAt r (t+1) i = colAt r t i
  · apply carry t le_rfl; rw [he]; exact prev t le_rfl
  obtain ⟨s,hs,_,_,_,σ,hσ,hc⟩ := EntryLook.entry_look inst r d hadm t i he
  change colAt r (t+1) i = (bRule (flipX σ (r.posAt s i)) (colAt r s i) (flipO σ (viewAt r s i))).1 at hc
  apply carry s hs
  rw [hc]
  refine guard_rule _ _ _ _ (prev s hs) ?_ ?_ ((hg s (by omega) n).1 na nb).1 ?_ ?_
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hz
    exact np s hs j
  · intro h
    unfold flipO
    rw [EntryRule.er_line hσ]
    exact ⟨_,Finset.mem_image_of_mem _ (line s hs h),rfl⟩
  · intro hi hm; rw [hi]; exact waits s hs hi hm σ hσ
  · rw [← hc]
    rcases (hg _ ht i).2 ei with ⟨h|h,_⟩ | ⟨h,_⟩ | ⟨h|h|h,_⟩ <;> rw [h] <;> decide

theorem adjacent_ground {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {Y : ℝ} {a b : Fin k} {m : ℕ} (cfg : S1Config inst Y a b)
    (hg : ∀ s ≤ m, G inst r Y a b s) (hn : ∀ s ≤ m, ¬ ReadyS1 r s)
    (sep : ∀ s ≤ m, ∀ x y, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (sight : ∀ s ≤ m, ∀ i j, Adj inst Y i j → r.posAt s i = inst.start i →
      r.posAt s j = inst.start j → (r.posAt s j,colAt r s j) ∈ lineS (r.posAt s i) (viewAt r s i))
    {c o l n : Fin k} (ec : c = a ∨ c = b) (eo : o = a ∨ o = b)
    (ends : ∀ j, j = a ∨ j = b → j = c ∨ j = o)
    (la : l ≠ a) (lb : l ≠ b) (na : n ≠ a) (nb : n ≠ b)
    (cl : Adj inst Y c l) (on' : Adj inst Y o n) (ho : colAt r m l = cOff) :
    Ground (colAt r m c) := by
  have off := off_before d hadm cfg.1 hg hn l la lb ho
  suffices H : ∀ t ≤ m, Ground (colAt r t c) ∧ Guard (colAt r t o) (colAt r t n) from (H m le_rfl).1
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    cases t with
    | zero =>
      rw [col_zero inst r d hadm c,col_zero inst r d hadm o]
      exact ⟨.inl rfl,.inl (.inl rfl)⟩
    | succ t =>
      have prev (s : ℕ) (hs : s ≤ t) := ih s (by omega) (by omega)
      have np (s : ℕ) (hs : s ≤ t) (j : Fin k) : colAt r s j ∉ pivFam := by
        by_cases he : j = a ∨ j = b
        · rcases ends j he with rfl|rfl
          · exact guard_np (w := cOff) (.inl (prev s hs).1)
          · exact guard_np (prev s hs).2
        push Not at he
        rcases ((hg s (by omega) j).1 he.1 he.2).1 with h|h <;> rw [h] <;> decide
      constructor
      · have g := guard_next d hadm cfg.1 hg hn ec la lb ht (fun s hs => .inl (prev s hs).1) np
          (fun s hs h => sight s (by omega) c l cl (ground_pos ((hg s (by omega) c).2 ec) h)
            (g_unmoved (hg s (by omega)) l la lb))
          (fun s hs _ hm => False.elim (absurd ((off s (by omega)).symm.trans hm) (by decide)))
        exact g.resolve_right (fun h => absurd ((off _ ht).symm.trans h.2) (by decide))
      · refine guard_next d hadm cfg.1 hg hn eo na nb ht (fun s hs => (prev s hs).2) np
          (fun s hs h => sight s (by omega) o n on' (ground_pos ((hg s (by omega) o).2 eo) h)
            (g_unmoved (hg s (by omega)) n na nb)) ?_
        intro s hs hh hm σ hσ
        have gs := hg s (by omega)
        have high : Y < r.posAt s o 1 := by
          rcases (gs o).2 eo with ⟨h|h,_⟩|⟨h,_⟩|⟨_,h,_⟩
          all_goals first | (rw [hh] at h; exact absurd h (by decide)) | linarith
        refine mid_wait (l := l) (n := n) (sep s (by omega)) high ?_
          (by rw [g_unmoved gs l la lb,cl.2.1]) (by rw [g_unmoved gs n na nb,on'.2.1])
          (off s (by omega)) hm hσ
        intro w hw
        by_cases he : w = a ∨ w = b
        · rw [(ends w he).resolve_right hw, ground_pos ((gs c).2 ec) (prev s hs).1]
          exact cfg.1 c
        push Not at he
        rw [g_unmoved gs w he.1 he.2]
        exact cfg.1 w

/-- Case S1 before the first ready time, an inner `off` robot of the topmost start line never sees branch 2 of MarkEntry (it is not a corner). -/
theorem pre_top_b2
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (m : ℕ)
    (hP : ∀ s ≤ m, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (l : Fin k) (hla : l ≠ a) (hlb : l ≠ b) (hev : r.ev m = .look l)
    (hidle : (r.state m).phase l = .idle) (hoff : colAt r m l = cOff)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hin : (gRule σ (r.posAt m l) cOff (viewAt r m l)).1 ∈ candFam ∪ pivFam)
    (hG : ∀ s ≤ m, G inst r Y a b s) (hnr : ∀ s ≤ m, ¬ ReadyS1 r s)
    (htop : inst.start l 1 = Y) :
    ¬ ((aboveS (r.posAt m l) (viewAt r m l)).Nonempty ∧
      (∀ x ∈ aboveS (r.posAt m l) (viewAt r m l), x.2 ∈ moverS1) ∧
      (∃ x ∈ lineS (r.posAt m l) (viewAt r m l), x.2 = cCand ∨ x.2 = cMid) ∧
      IsCorner (r.posAt m l) (viewAt r m l)) := by
  rintro ⟨_,_,_,hcorner⟩
  obtain ⟨top,hab,hYa,hYb,hext⟩ := hS
  have cfg : S1Config inst Y a b := ⟨top,hab,hYa,hYb,hext⟩
  have hExa : Ext inst Y (-1) a := ⟨hYa, fun l hl hla => by
    have h1 := (hext l hl).1
    have hne : inst.start l 0 ≠ inst.start a 0 :=
      fun he => hla (hinj (PhaseCertificate.point_ext he (hl.trans hYa.symm)))
    have := lt_of_le_of_ne h1 (Ne.symm hne)
    linarith⟩
  have hExb : Ext inst Y 1 b := ⟨hYb, fun l hl hlb => by
    have h1 := (hext l hl).2
    have hne : inst.start l 0 ≠ inst.start b 0 :=
      fun he => hlb (hinj (PhaseCertificate.point_ext he (hl.trans hYb.symm)))
    have := lt_of_le_of_ne h1 hne
    linarith⟩
  have sep := sep_prefix r _ m hP
  have xi := xi_all inst r d hadm Y top a b hab hExa hExb m
    (fun s hs => ⟨(hP s hs).1,hG s hs⟩) (fun s hs => hnr s hs.le) m le_rfl
  have sight (s : ℕ) (hs : s ≤ m) (i j : Fin k) (adj : Adj inst Y i j) :=
    adj_seen cfg (hG s hs) (xi s hs).1.1 (xi s hs).2.1 hfat (sep s hs) adj
  have al := hExa.2 l htop hla
  have bl := hExb.2 l htop hlb
  obtain ⟨u,lu,hu,_⟩ := near_side (inst := inst) (l := l) (w := a) htop hYa (-1) (.inr rfl) (by linarith)
  obtain ⟨v,lv,hv,_⟩ := near_side (inst := inst) (l := l) (w := b) htop hYb 1 (.inl rfl) (by linarith)
  obtain ⟨i,ai,hi,hi'⟩ := near_side (inst := inst) (l := a) (w := l) hYa htop 1 (.inl rfl) (by linarith)
  obtain ⟨j,bj,hj,hj'⟩ := near_side (inst := inst) (l := b) (w := l) hYb htop (-1) (.inr rfl) (by linarith)
  have rev (n : Fin k) (h : Adj inst Y l n) : Adj inst Y n l := by
    refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
    intro z hz
    rw [min_comm,max_comm]
    exact h.2.2.2 z hz
  have pu : r.posAt m u = inst.start u := by
    by_cases h : u = a
    · subst u
      apply ground_pos ((hG m le_rfl a).2 (.inl rfl))
      exact adjacent_ground d hadm cfg hG hnr sep sight (.inl rfl) (.inr rfl)
        (fun _ h => h) hla hlb (by intro he; rw [he] at hj'; linarith) bj.2.2.1.symm (rev a lu) bj hoff
    exact g_unmoved (hG m le_rfl) u h (by intro he; rw [he] at hu; linarith)
  have pv : r.posAt m v = inst.start v := by
    by_cases h : v = b
    · subst v
      apply ground_pos ((hG m le_rfl b).2 (.inr rfl))
      exact adjacent_ground d hadm cfg hG hnr sep sight (.inr rfl) (.inl rfl)
        (fun _ h => h.symm) hla hlb ai.2.2.1.symm (by intro he; rw [he] at hi'; linarith) (rev b lv) ai hoff
    exact g_unmoved (hG m le_rfl) v (by intro he; rw [he] at hv; linarith) h
  have pl := g_unmoved (hG m le_rfl) l hla hlb
  exact hcorner ⟨⟨_,sight m le_rfl l u lu pl pu,by simp only; rw [pu,pl]; linarith⟩,
    ⟨_,sight m le_rfl l v lv pl pv,by simp only; rw [pv,pl]; linarith⟩⟩


end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryTopB2
