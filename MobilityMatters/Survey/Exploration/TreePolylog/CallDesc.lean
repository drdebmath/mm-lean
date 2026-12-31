module

public import MobilityMatters.Survey.Exploration.TreePolylog.CallPush

@[expose] public section

/-!
# The call lemma: the descent loop

A frame of level `j + 1` arrives at a node `w` of its descent (`DInv`): it scans the ports `≠ a`,
decides, and either switches to return mode with the right result (`DOut`), or asks for the value
of the parent side, pushes an entry if needed, and goes down through the unique FAIL port.  The
loop ends because the count `N` grows and stays below `2^(j+1)` (`descent`).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- Case split on `InBr G u c v`: `v` is the neighbour `G.nbr u c` itself, or it lies in the branch
of one of the other ports `q ∈ oports G (G.nbr u c) (G.rev u c)` of that neighbour.  Used by
`inBr_back`. -/
theorem inBr_cases {u : V} {c : Fin D} {v : V} (h : InBr G u c v) :
    v = G.nbr u c ∨ ∃ q ∈ oports G (G.nbr u c) (G.rev u c), InBr G (G.nbr u c) q v := by
  cases h with
  | here => left; rfl
  | there _ _ q _ hq hin => right; exact ⟨q, hq, hin⟩

/-- The branch that ends at `w` through `e`'s reverse: `w`, then the branches of the other ports. -/
theorem inBr_back (w : V) (e : Fin D) (he : e.val < G.degree w) (v : V)
    (h : InBr G (G.nbr w e) (G.rev w e) v) : v = w ∨ ∃ q ∈ oports G w e, InBr G w q v := by
  have hs := G.rev_spec w e he
  have hr := ChooseNextTree.rev_rev G he
  rcases inBr_cases h with h1 | ⟨q, hq, hin⟩
  · left; rw [h1, hs]
  · right; rw [hs, hr] at hq; rw [hs] at hin; exact ⟨q, hq, hin⟩

/-- A frame whose fields are known. -/
theorem frame_eta (A : Frame) (c : Ctl) (l d N a h : ℕ) (r : Option ℕ) (e : List (ℕ × ℕ))
    (hl : A.lvl = l) (hd : A.d = d) (hN : A.N = N) (ha : A.a = a) (hh : A.h = h)
    (hr : A.res = r) (he : A.ent = e) :
    ({ A with ctl := c } : Frame) =
      { A with ctl := c, lvl := l, d := d, N := N, a := a, h := h, res := r, ent := e } := by
  cases A
  subst hl hd hN ha hh hr he
  rfl

/-- The capacity bound at level `j + 1` is one below the power of two: `cap (j + 1) + 1 = 2 ^ (j + 1)`.
Used in `descent` to compare the count `N` with `cap (j + 1)` and with `2 ^ (j + 1)`. -/
theorem cap_succ_eq (j : ℕ) : cap (j + 1) + 1 = 2 ^ (j + 1) := by
  unfold cap; have := Nat.one_le_two_pow (n := j + 1); omega

section desc

variable (j : ℕ) (x : V) (p : Fin D) (ob : ℕ)

/-- **The descent invariant**, at the arrival at `w`. -/
def DInv (w : V) (f : Frame) : Prop :=
  f.lvl = j + 1 ∧ f.ctl = .arrive ∧ 1 ≤ f.d ∧
  ∃ hav : f.a < G.degree w,
    RetOK G j x f.d w (pt G w f.a hav) f.ent ∧ (∀ e ∈ f.ent, e.1 < f.d) ∧
    sz (G := G) x p = f.N + sz (G := G) (G.nbr w (pt G w f.a hav)) (G.rev w (pt G w f.a hav)) ∧
    f.N < 2 ^ (j + 1) ∧
    ∃ obP : ℕ, (obP : ℕ∞) ≤ sz (G := G) w (pt G w f.a hav) ∧
      2 ^ f.ent.length * (ob + 1) ≤ obP + 1 ∧
      (1 ≤ f.ent.length → 2 ^ f.ent.length * (ob + 1) ≤ 2 ^ (j + 1))

/-- **The end of the descent**: return mode, with the right result. -/
def DOut (w' : V) (f' : Frame) : Prop :=
  f'.ctl = .retMove ∧ f'.lvl = j + 1 ∧ f'.res = val (G := G) (j + 1) x p ∧
  ∃ hav : f'.a < G.degree w', RetOK G j x f'.d w' (pt G w' f'.a hav) f'.ent ∧
    f'.ent.length ≤ Bm (j + 1) ob

variable {j x p ob} (ih : CallSpec G j) (o : Outer) (K : List Frame)

include ih in
/-- **The descent lemma.** -/
theorem descent : ∀ (n : ℕ) (w : V) (f : Frame), 2 ^ (j + 1) - f.N = n → DInv (G := G) j x p ob w f →
    ∃ (w' : V) (f' : Frame) (T : Set V),
      Seg G (CallP (j + 1) ob o K) T (w, (o, f :: K)) (w', (o, f' :: K)) ∧
      DOut (G := G) j x p ob w' f' ∧
      ((val (G := G) (j + 1) x p).isSome → ∀ hav : f.a < G.degree w,
        BrSet G (G.nbr w (pt G w f.a hav)) (G.rev w (pt G w f.a hav)) ⊆ T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro w f hn hI
  obtain ⟨hl, hc, hd1, hav, hR, hent, hsz, hN, obP, hobP, hm1, hm2⟩ := hI
  set aF := pt G w f.a hav with haF
  set r := f.ent.length with hr
  have hrB : r ≤ Bm (j + 1) ob := le_Bm_of _ _ _ hm2
  have hP0 : CallP (j + 1) ob o K (w, (o, f :: K)) := CallP.top hrB
  -- arrival
  set g0 : Frame := { f with ctl := .scan false 0, N := f.N + 1, S := 0, F := 0, fp := 0,
                             mx := 0, mp := 0 } with hg0
  have h1 : Fs G (w, (o, f :: K)) = (w, (o, g0 :: K)) := Fs_arrive (G := G) w o f K hc
  -- the descent scan
  have hobs : ∀ q (hq : q < G.degree w), q ≠ f.a →
      ((obP + 1 : ℕ) : ℕ∞) ≤ sz (G := G) (G.nbr w (pt G w q hq)) (G.rev w (pt G w q hq)) := by
    intro q hq hqa
    have hne : aF ≠ pt G w q hq := fun h => hqa (congrArg Fin.val h).symm
    have := sz_back_ge w (pt G w q hq) aF hq hav hne
    calc ((obP + 1 : ℕ) : ℕ∞) = 1 + (obP : ℕ∞) := by push_cast; ring
      _ ≤ 1 + sz (G := G) w aF := by gcongr
      _ ≤ _ := this
  have hscan := scan_run ih ob o K w false f.a (obP + 1) hobs (G.degree w - 0) 0 g0 rfl rfl
    (by rw [hg0]; exact hl) (by rw [hg0]; rfl) (by rw [hg0]; exact Bm_tele j r ob obP hm1 hm2)
  set A := accAll g0 (valN G j w) (scanList (G.degree w) f.a 0) with hA
  have hoth := accAll_other g0 (valN G j w) (scanList (G.degree w) f.a 0)
  rw [← hA] at hoth
  have hAS : A.S = ∑ q ∈ Ls G w f.a, (valN G j w q).getD 0 := accAll_S_zero j w f.a g0 rfl
  have hAF : A.F = (failSet G j w f.a).card := accAll_F_zero j w f.a g0 rfl
  have hAmx : A.mx = (accAll (zacc (newFrame 0 0)) (valN G j w) (scanList (G.degree w) f.a 0)).mx :=
    (accAll_acc g0 (zacc (newFrame 0 0)) _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩).2.2.2.1
  have htail : sz (G := G) (G.nbr w aF) (G.rev w aF) =
      1 + ((∑ q ∈ Ls G w f.a, (valN G j w q).getD 0 : ℕ) : ℕ∞) + ∑ q ∈ failSet G j w f.a, szN G w q :=
    tail_split (G := G) j w aF hav
  have hAl : A.lvl = j + 1 := hoth.1.trans hl
  have hAd : A.d = f.d := hoth.2.2.1
  have hAN : A.N = f.N + 1 := hoth.2.2.2.1
  have hAa : A.a = f.a := hoth.2.2.2.2.1
  have hAh : A.h = f.h := hoth.2.2.2.2.2.1
  have hAres : A.res = f.res := hoth.2.2.2.2.2.2.1
  have hAent : A.ent = f.ent := hoth.2.2.2.2.2.2.2
  set g1 : Frame := { A with ctl := .decide, lvl := j + 1, d := f.d, N := f.N + 1, a := f.a,
                             h := f.h, res := f.res, ent := f.ent } with hg1
  have hg1eq : ({ A with ctl := if false then .recDecide else .decide } : Frame) = g1 :=
    frame_eta A _ _ _ _ _ _ _ _ hAl hAd hAN hAa hAh hAres hAent
  rw [hg1eq] at hscan
  have hP1 : CallP (j + 1) ob o K (w, (o, g1 :: K)) := CallP.top hrB
  have h2 := Fs_decide (G := G) w o g1 K rfl
  have hsz' : sz (G := G) x p = ((f.N + 1 + A.S : ℕ) : ℕ∞) +
      ∑ q ∈ failSet G j w f.a, szN G w q := by
    rw [hsz, htail, hAS]; push_cast; ring
  -- a frame of return mode at `w` meets `DOut`
  have hexit : ∀ fr : Frame, fr.ctl = .retMove → fr.lvl = j + 1 →
      fr.res = val (G := G) (j + 1) x p → fr.a = f.a → fr.d = f.d → fr.ent = f.ent →
      DOut (G := G) j x p ob w fr := by
    intro fr h1 h2 h3 h4 h5 h6
    refine ⟨h1, h2, h3, h4 ▸ hav, ?_, by rw [h6]; exact hrB⟩
    have : pt G w fr.a (h4 ▸ hav) = aF := Fin.ext h4
    rw [this, h5, h6]; exact hR
  -- the common start of every case
  have hstart := (Seg.step hP0 h1).trans hscan
  by_cases hc1 : cap (j + 1) < f.N + 1 + A.S
  · -- too many walks: FAIL
    rw [if_pos (show cap g1.lvl < g1.N + g1.S from hc1)] at h2
    have hval : val (G := G) (j + 1) x p = none := by
      rw [val_none_iff, hsz']
      calc (2 ^ (j + 1) : ℕ∞) = ((cap (j + 1) + 1 : ℕ) : ℕ∞) := by rw [cap_succ_eq]; push_cast; rfl
        _ ≤ ((f.N + 1 + A.S : ℕ) : ℕ∞) := by exact_mod_cast hc1
        _ ≤ _ := le_self_add
    refine ⟨w, _, _, hstart.trans (Seg.step hP1 h2),
      hexit _ rfl rfl hval.symm rfl rfl rfl, ?_⟩
    intro hs; rw [hval] at hs; exact absurd hs (by simp)
  rw [if_neg (show ¬ cap g1.lvl < g1.N + g1.S from hc1)] at h2
  have hNS : f.N + 1 + A.S < 2 ^ (j + 1) := by have := cap_succ_eq j; omega
  by_cases hc2 : A.F = 0
  · -- every branch is OK: SUCCESS
    rw [if_pos (show g1.F = 0 from hc2)] at h2
    have hfs : failSet G j w f.a = ∅ := Finset.card_eq_zero.1 (hAF ▸ hc2)
    have hval : val (G := G) (j + 1) x p = some (f.N + 1 + A.S) := by
      rw [val_some_iff]
      exact ⟨by rw [hsz', hfs, Finset.sum_empty, add_zero], hNS⟩
    refine ⟨w, _, _, hstart.trans (Seg.step hP1 h2),
      hexit _ rfl rfl (by show some (f.N + 1 + A.S) = _; rw [hval]) rfl rfl rfl, ?_⟩
    intro _ hav' v hv
    have hpt : pt G w f.a hav' = aF := rfl
    rw [hpt] at hv
    rcases inBr_back w aF hav v hv with rfl | ⟨q, hq, hin⟩
    · left; left; left; rfl
    · left; right
      simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨q.val, hq.1, mem_scanList.2 ⟨Nat.zero_le _, hq.1, fun h => hq.2 (Fin.ext h)⟩, ?_, ?_⟩
      · rcases hvq : valN G j w q.val with _ | v'
        · exfalso
          have : q.val ∈ failSet G j w f.a := by
            rw [failSet, Finset.mem_filter, mem_Ls]
            exact ⟨⟨hq.1, fun h => hq.2 (Fin.ext h)⟩, hvq⟩
          rw [hfs] at this; exact absurd this (Finset.notMem_empty _)
        · rfl
      · rw [pt_val]; exact hin
  rw [if_neg (show ¬ g1.F = 0 from hc2)] at h2
  by_cases hc3 : 2 ≤ A.F
  · -- two FAIL branches: FAIL
    rw [if_pos (show 2 ≤ g1.F from hc3)] at h2
    have hval : val (G := G) (j + 1) x p = none := by
      rw [val_none_iff, hsz']
      obtain ⟨q1, hq1, q2, hq2, hne⟩ := Finset.one_lt_card.1 (by rw [← hAF]; omega)
      have hsub : ({q1, q2} : Finset ℕ) ⊆ failSet G j w f.a := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      have h12 := Finset.sum_le_sum_of_subset (f := fun q => szN G w q) hsub
      rw [Finset.sum_pair hne] at h12
      have hb : ∀ q ∈ failSet G j w f.a, (2 ^ j : ℕ∞) ≤ szN G w q := by
        intro q hq
        rw [failSet, Finset.mem_filter, mem_Ls] at hq
        exact szN_of_none hq.1.1 hq.2
      calc (2 ^ (j + 1) : ℕ∞) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
        _ ≤ szN G w q1 + szN G w q2 := add_le_add (hb q1 hq1) (hb q2 hq2)
        _ ≤ _ := h12
        _ ≤ _ := le_add_self
    refine ⟨w, _, _, hstart.trans (Seg.step hP1 h2),
      hexit _ rfl rfl hval.symm rfl rfl rfl, ?_⟩
    intro hs; rw [hval] at hs; exact absurd hs (by simp)
  rw [if_neg (show ¬ 2 ≤ g1.F from hc3)] at h2
  -- exactly one FAIL port: go down
  have hF1 : (failSet G j w f.a).card = 1 := by omega
  obtain ⟨hq, hfs⟩ := Finset.card_eq_one.1 hF1
  have hqmem : hq ∈ failSet G j w f.a := by rw [hfs]; simp
  rw [failSet, Finset.mem_filter, mem_Ls] at hqmem
  obtain ⟨⟨hqd, hqa⟩, hqnone⟩ := hqmem
  set hF := pt G w hq hqd with hhF
  have hfail : failSet G j w aF.val = {hF.val} := hfs
  have hAfp : A.fp = hq := accAll_fp_zero j w f.a g0 hq hfs
  have hsF : (2 ^ j : ℕ∞) ≤ sz (G := G) w hF := by
    rw [← szN_pt w hq hqd]; exact szN_of_none hqd hqnone
  have hFa : hF ≠ aF := hF_ne_aF j w aF hF hfail
  have hvF : val (G := G) j w hF = none := by rw [← valN_pt j w hq hqd]; exact hqnone
  -- the value of the parent side
  set gv : Frame := { g1 with N := g1.N + g1.S, h := g1.fp, ctl := .vawait } with hgv
  have h2' : Fs G (w, (o, g1 :: K)) = (w, (o, newFrame j aF.val :: gv :: K)) := by
    rw [h2]; rfl
  have hob2 : ((2 ^ j + 1 : ℕ) : ℕ∞) ≤ sz (G := G) (G.nbr w aF) (G.rev w aF) := by
    have := sz_back_ge w aF hF hav hqd hFa
    calc ((2 ^ j + 1 : ℕ) : ℕ∞) = 1 + (2 ^ j : ℕ∞) := by push_cast; ring
      _ ≤ 1 + sz (G := G) w hF := by gcongr
      _ ≤ _ := this
  have hgvent : gv.ent = f.ent := rfl
  have hsub := ih w aF hav (2 ^ j + 1) hob2 o (gv :: K)
  have hlift : ∀ c : V × St, CallP j (2 ^ j + 1) o (gv :: K) c → CallP (j + 1) ob o K c :=
    CallP.lift (by rw [Bm_big, hgvent]; exact hrB)
  have hrecv : recv (val (G := G) j w aF) (o, gv :: K) =
      (o, { gv with ctl := .descend, ent := pushEnt gv (val (G := G) j w aF) } :: K) := by
    simp [recv, hgv]
  rw [hrecv] at hsub
  -- the entries after the push decision, and their bookkeeping
  have hAmx' : gv.mx = (accAll (zacc (newFrame 0 0)) (valN G j w)
      (scanList (G.degree w) f.a 0)).mx := hAmx
  obtain ⟨obP'', hobP'', hm1'', hm2'', hch, hentd⟩ : ∃ obP'' : ℕ,
      (obP'' : ℕ∞) ≤ sz (G := G) (G.nbr w hF) (G.rev w hF) ∧
      2 ^ (pushEnt gv (val (G := G) j w aF)).length * (ob + 1) ≤ obP'' + 1 ∧
      (1 ≤ (pushEnt gv (val (G := G) j w aF)).length →
        2 ^ (pushEnt gv (val (G := G) j w aF)).length * (ob + 1) ≤ 2 ^ (j + 1)) ∧
      RecChoice G j w hF.val f.d (pushEnt gv (val (G := G) j w aF)) aF.val f.ent ∧
      (∀ e ∈ pushEnt gv (val (G := G) j w aF), e.1 < f.d + 1) := by
    have hnopush : ∀ E : List (ℕ × ℕ), E = f.ent →
        recPortN G j w hF.val = aF.val → RecChoice G j w hF.val f.d E aF.val f.ent := by
      intro E hE hrp
      subst hE
      unfold RecChoice
      rcases hfe : f.ent with _ | ⟨⟨dd, pp⟩, rest⟩
      · exact ⟨hrp.symm, by trivial⟩
      · have : dd < f.d := hent (dd, pp) (by rw [hfe]; simp)
        simp only
        rw [if_neg (show dd ≠ f.d by omega)]
        exact ⟨hrp.symm, by trivial⟩
    have hsback : ((obP + 1 : ℕ) : ℕ∞) ≤ sz (G := G) (G.nbr w hF) (G.rev w hF) := by
      have := sz_back_ge w hF aF hqd hav hFa.symm
      calc ((obP + 1 : ℕ) : ℕ∞) = 1 + (obP : ℕ∞) := by push_cast; ring
        _ ≤ 1 + sz (G := G) w aF := by gcongr
        _ ≤ _ := this
    unfold pushEnt
    rcases hva : val (G := G) j w aF with _ | v
    · -- the parent side FAILs: nothing pushed
      refine ⟨obP + 1, hsback, by rw [hgvent]; exact hm1.trans (Nat.le_succ _), by rw [hgvent]; exact hm2,
        hnopush _ hgvent ?_, by rw [hgvent]; intro e he; have := hent e he; omega⟩
      exact recover_ok j w aF hF hav hfail _ rfl (fun v hv => by rw [hva] at hv; cases hv)
    · simp only
      by_cases hle : v ≤ gv.mx
      · -- a push: the parent side has `v` walks and a light child at least `v`
        rw [if_pos hle]
        have hv2 : v < 2 ^ j := val_some_lt hva
        have hobv : obP ≤ v := by
          have h1 := hobP
          rw [(val_some_iff.1 hva).1] at h1
          exact_mod_cast h1
        refine ⟨1 + 2 * v, push_double j w aF hF hav hqd hfail _ rfl v hva (hAmx' ▸ hle), ?_, ?_,
          ?_, ?_⟩
        · simp only [List.length_cons, pow_succ]; rw [hgvent]
          calc 2 ^ r * 2 * (ob + 1) = 2 * (2 ^ r * (ob + 1)) := by ring
            _ ≤ 2 * (obP + 1) := by omega
            _ ≤ 1 + 2 * v + 1 := by omega
        · intro _
          simp only [List.length_cons, pow_succ]; rw [hgvent]
          calc 2 ^ r * 2 * (ob + 1) = 2 * (2 ^ r * (ob + 1)) := by ring
            _ ≤ 2 * (obP + 1) := by omega
            _ ≤ 2 * 2 ^ j := by omega
            _ = 2 ^ (j + 1) := by ring
        · unfold RecChoice
          show (if f.d = f.d then aF.val = f.a ∧ f.ent = f.ent else _)
          rw [if_pos rfl]
          exact ⟨rfl, rfl⟩
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · show f.d < f.d + 1; omega
          · rw [hgvent] at he; have := hent e he; omega
      · -- the parent side is the strict maximum: nothing pushed
        rw [if_neg hle]
        refine ⟨obP + 1, hsback, by rw [hgvent]; exact hm1.trans (Nat.le_succ _), by rw [hgvent]; exact hm2,
          hnopush _ hgvent ?_, by rw [hgvent]; intro e he; have := hent e he; omega⟩
        refine recover_ok j w aF hF hav hfail
          (accAll (zacc (newFrame 0 0)) (valN G j w) (scanList (G.degree w) f.a 0)) rfl ?_
        intro v' hv'
        rw [hva] at hv'
        cases hv'
        rw [← hAmx']
        omega
  -- going down
  set ent'' := pushEnt gv (val (G := G) j w aF) with hent''
  set gd : Frame := { gv with ctl := .descend, ent := ent'' } with hgd
  have hPd : CallP (j + 1) ob o K (w, (o, gd :: K)) := CallP.top (le_Bm_of _ _ _ hm2'')
  have hgdh : gd.h = hq := hAfp
  set w3 := G.nbr w hF with hw3
  set f3 : Frame := { gd with ctl := .arrive, d := gd.d + 1, a := (G.rev w hF).val } with hf3
  have h4 : Fs G (w, (o, gd :: K)) = (w3, (o, f3 :: K)) := by
    rw [Fs_descend (G := G) w o gd K rfl (hgdh ▸ hqd)]
    have : pt G w gd.h (hgdh ▸ hqd) = hF := Fin.ext hgdh
    rw [this]
  -- the invariant at the next node
  have hav3 : f3.a < G.degree w3 := G.rev_valid w hF hqd
  have hpt3 : pt G w3 f3.a hav3 = G.rev w hF := Fin.ext rfl
  have hn3 : G.nbr w3 (G.rev w hF) = w := G.rev_spec w hF hqd
  have hr3 : G.rev w3 (G.rev w hF) = hF := ChooseNextTree.rev_rev G hqd
  have hf3d : f3.d = (f.d - 1) + 2 := by show f.d + 1 = _; omega
  have hD3 : DInv (G := G) j x p ob w3 f3 := by
    refine ⟨rfl, rfl, by rw [hf3d]; omega, hav3, ?_, ?_, ?_, ?_, obP'', ?_, hm1'', hm2''⟩
    · rw [hpt3, hf3d]
      refine ⟨G.rev_valid w hF hqd, ?_, aF, f.ent, ?_, ?_, ?_⟩
      · rw [hn3, hr3]; exact hvF
      · rw [hn3]; exact hav
      · rw [hn3, hr3, show f.d - 1 + 1 = f.d by omega]; exact hch
      · rw [hn3, show f.d - 1 + 1 = f.d by omega]; exact hR
    · intro e he; have := hentd e he; rw [hf3d]; omega
    · rw [hpt3, hn3, hr3, hsz']
      show _ = ((f.N + 1 + A.S : ℕ) : ℕ∞) + _
      rw [hfs, Finset.sum_singleton, szN_pt w hq hqd]
    · exact hNS
    · rw [hpt3]; exact hobP''
  have hlt : 2 ^ (j + 1) - f3.N < n := by
    show 2 ^ (j + 1) - (f.N + 1 + A.S) < n
    omega
  obtain ⟨w', f', T', hseg', hout', hcov'⟩ := ihn _ hlt w3 f3 rfl hD3
  refine ⟨w', f', _, (((hstart.trans (Seg.step hP1 h2')).trans (hsub.mono hlift subset_rfl)).trans
    (Seg.step hPd h4)).trans hseg', hout', ?_⟩
  intro hs hav' v hv
  have hpt : pt G w f.a hav' = aF := rfl
  rw [hpt] at hv
  rcases inBr_back w aF hav v hv with rfl | ⟨q, hq', hin⟩
  · left; left; left; left; left; left; rfl
  · simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    by_cases hqh : q = hF
    · right
      apply hcov' hs hav3
      rw [hpt3, hn3, hr3, ← hqh]
      exact hin
    · left; left; left; left; right
      refine ⟨q.val, hq'.1, mem_scanList.2 ⟨Nat.zero_le _, hq'.1, fun h => hq'.2 (Fin.ext h)⟩, ?_, ?_⟩
      · rcases hvq : valN G j w q.val with _ | v'
        · exfalso
          have : q.val ∈ failSet G j w f.a := by
            rw [failSet, Finset.mem_filter, mem_Ls]
            exact ⟨⟨hq'.1, fun h => hq'.2 (Fin.ext h)⟩, hvq⟩
          rw [hfs, Finset.mem_singleton] at this
          exact hqh (Fin.ext this)
        · rfl
      · rw [pt_val]; exact hin

end desc

end MobilityMatters.Survey.Exploration.TreePolylog
