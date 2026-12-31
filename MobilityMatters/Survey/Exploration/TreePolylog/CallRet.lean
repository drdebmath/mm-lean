module

public import MobilityMatters.Survey.Exploration.TreePolylog.CallScan

@[expose] public section

/-!
# The call lemma: the return phase

From depth `i`, a frame in return mode climbs back to its base: at each node it moves through
the parent port, re-scans the ports other than the one it came from, and chooses the next parent
port by the entries or by the scan (`RetOK`).  The re-scans have outsides of more than `2^j`
walks (they contain the heavy branch), so they store no entries.
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- The recovery decision, given what it chooses. -/
theorem recDec_eq (f : Frame) (rp a' : ℕ) (E' : List (ℕ × ℕ)) (hrp : recPort f = rp)
    (hch : match f.ent with
      | (dd, pp) :: rest => if dd = f.d then a' = pp ∧ E' = rest else a' = rp ∧ E' = f.ent
      | [] => a' = rp ∧ E' = []) :
    recDec f = { f with a := a', ent := E', ctl := .retMove } := by
  unfold recDec
  rcases hE : f.ent with _ | ⟨⟨dd, pp⟩, rest⟩
  · rw [hE] at hch
    obtain ⟨rfl, rfl⟩ := hch
    simp only [hrp]
  · rw [hE] at hch
    simp only at hch ⊢
    split_ifs at hch ⊢ with hdd
    · obtain ⟨rfl, rfl⟩ := hch; rfl
    · obtain ⟨rfl, rfl⟩ := hch; rw [hrp]

theorem recChoice_len {j : ℕ} {u : V} {h d : ℕ} {E : List (ℕ × ℕ)} {a' : ℕ} {E' : List (ℕ × ℕ)}
    (hc : RecChoice G j u h d E a' E') : E'.length ≤ E.length := by
  unfold RecChoice at hc
  rcases E with _ | ⟨⟨dd, pp⟩, rest⟩
  · rw [hc.2]
  · simp only at hc
    split_ifs at hc
    · rw [hc.2]; simp
    · rw [hc.2]

section ret

variable {j : ℕ} (ih : CallSpec G j) (x : V) (ob : ℕ) (o : Outer) (K : List Frame)

include ih in
/-- **The return lemma.** -/
theorem ret_run : ∀ (i : ℕ) (w : V) (a : Fin D) (E : List (ℕ × ℕ)) (f : Frame),
    f.ctl = .retMove → f.lvl = j + 1 → f.d = i → f.a = a.val → f.ent = E →
    E.length ≤ Bm (j + 1) ob → RetOK G j x i w a E →
    Seg G (CallP (j + 1) ob o K) ∅ (w, (o, f :: K)) (x, recv f.res (o, K)) := by
  intro i
  induction i with
  | zero => intro w a E f _ _ _ _ _ _ hR; exact absurd hR (by simp [RetOK])
  | succ i ihi =>
    intro w a E f hc hl hd ha hE hm hR
    have hP : CallP (j + 1) ob o K (w, (o, f :: K)) := CallP.top (by rw [hE]; exact hm)
    rcases i with _ | i
    · -- depth 1: back to the base
      obtain ⟨hav, hx, hE0⟩ := hR
      have ha' : f.a < G.degree w := by rw [ha]; exact hav
      have hpt : pt G w f.a ha' = a := Fin.ext ha
      have h1 := Fs_retMove_last w o f K hc (by omega) ha'
      rw [hpt, hx] at h1
      set f1 : Frame := { f with ctl := .fin, d := 0 }
      have hP1 : CallP (j + 1) ob o K (x, (o, f1 :: K)) := CallP.top (by simp [f1, hE]; exact hm)
      have h2 := Fs_fin (G := G) x o f1 K rfl
      exact ((Seg.step hP h1).trans (Seg.step hP1 h2)).mono_set (Set.empty_subset _)
    · -- depth `i + 2`: up, re-scan, choose
      obtain ⟨hav, hheavy, a', E', ha'v, hch, hR'⟩ := hR
      have ha' : f.a < G.degree w := by rw [ha]; exact hav
      have hpt : pt G w f.a ha' = a := Fin.ext ha
      have h1 := Fs_retMove w o f K hc (by omega) ha'
      rw [hpt] at h1
      set u := G.nbr w a with hu
      set ex := (G.rev w a).val with hex
      set g : Frame := { f with ctl := .scan true 0, d := f.d - 1, h := ex, S := 0, F := 0, fp := 0,
                                mx := 0, mp := 0 } with hg
      have hexv : ex < G.degree u := G.rev_valid w a hav
      have hobs : ∀ q (hq : q < G.degree u), q ≠ ex →
          ((2 ^ j + 1 : ℕ) : ℕ∞) ≤ sz (G := G) (G.nbr u (pt G u q hq)) (G.rev u (pt G u q hq)) := by
        intro q hq hqe
        have hne : G.rev w a ≠ pt G u q hq := by
          intro h; apply hqe; rw [hex, h]; rfl
        have h1 := sz_back_ge u (pt G u q hq) (G.rev w a) hq hexv hne
        have h2 := (val_none_iff (G := G)).1 hheavy
        calc ((2 ^ j + 1 : ℕ) : ℕ∞) = 1 + (2 ^ j : ℕ∞) := by push_cast; ring
          _ ≤ 1 + sz (G := G) u (G.rev w a) := by gcongr
          _ ≤ _ := h1
      have hscan := scan_run ih ob o K u true ex (2 ^ j + 1) hobs (G.degree u - 0) 0 g rfl rfl
        (by rw [hg]; exact hl) (by rw [hg]; rfl)
        (by rw [Bm_big]; simp [hg, hE]; exact hm)
      set g2 : Frame := { accAll g (valN G j u) (scanList (G.degree u) ex 0) with
                            ctl := if true then .recDecide else .decide } with hg2
      have hP2 : CallP (j + 1) ob o K (u, (o, g2 :: K)) := by
        apply CallP.top
        rw [hg2]; simp only
        rw [(accAll_other g _ _).2.2.2.2.2.2.2]
        simp [hg, hE]; exact hm
      have h3 := Fs_recDecide (G := G) u o g2 K (by rw [hg2]; rfl)
      -- the recovery decision
      have hoth := accAll_other g (valN G j u) (scanList (G.degree u) ex 0)
      have hrp : recPort g2 = recPortN G j u ex := by
        have hacc := accAll_acc g (zacc (newFrame 0 0)) (valN G j u) (scanList (G.degree u) ex 0)
          ⟨rfl, rfl, rfl, rfl, rfl⟩
        unfold recPortN recPort
        rw [hg2]
        simp only
        rw [hacc.2.1, hacc.2.2.1, hacc.2.2.2.2]
      have hg2ent : g2.ent = E := by rw [hg2]; simp only; rw [hoth.2.2.2.2.2.2.2]; simp [hg, hE]
      have hg2d : g2.d = i + 1 := by rw [hg2]; simp only; rw [hoth.2.2.1]; simp [hg, hd]
      have hdec : recDec g2 = { g2 with a := a'.val, ent := E', ctl := .retMove } := by
        apply recDec_eq g2 _ a'.val E' hrp
        rw [hg2ent, hg2d]
        unfold RecChoice at hch
        exact hch
      rw [hdec] at h3
      have hrest := ihi u a' E' { g2 with a := a'.val, ent := E', ctl := .retMove } rfl
        (by simp only; rw [hg2]; simp only; rw [hoth.1]; simp [hg, hl])
        (by simp only; exact hg2d) rfl rfl
        ((recChoice_len hch).trans hm) hR'
      have hres : ({ g2 with a := a'.val, ent := E', ctl := .retMove } : Frame).res = f.res := by
        simp only; rw [hg2]; simp only; rw [hoth.2.2.2.2.2.2.1]
      have hrest' := hrest.of_end (by rw [hres])
      exact ((Seg.step hP h1).trans (hscan.trans ((Seg.step hP2 h3).trans hrest'))).mono_set
        (Set.empty_subset _)

end ret

end MobilityMatters.Survey.Exploration.TreePolylog
