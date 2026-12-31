module

public import MobilityMatters.Survey.Exploration.TreePolylog.CallBasic

@[expose] public section

/-!
# The call lemma: the scan and the return phase

Assuming the call lemma at level `j` (`CallSpec G j`), a frame of level `j + 1`:

* runs a **scan** of the ports of its node to the end, with the accumulators of `accAll`
  (`scan_run`), visiting the branches whose value is OK;
* runs its **return phase** from any depth `i` back to its base (`ret_run`), as long as the
  recoveries on the way choose the right ports (`RetOK`).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- Accumulating the value `r` of port `q` commutes with resetting the control field: `accum`
changes only the accumulators, so setting `ctl := c` before or after gives the same frame.
Used in `accAll_ctl` and in the sub-call case of `scan_run`. -/
theorem accum_ctl (f : Frame) (c : Ctl) (q : ℕ) (r : Option ℕ) :
    accum { f with ctl := c } q r = { accum f q r with ctl := c } := by
  cases r <;> rfl

/-- A whole scan commutes with resetting the control field: running `accAll` over the ports `l`
with values `vals` from `{ f with ctl := c }` equals running it from `f` and then setting
`ctl := c` (by induction on `l`, using `accum_ctl`). Used in both cases of `scan_run`. -/
theorem accAll_ctl (f : Frame) (c : Ctl) (vals : ℕ → Option ℕ) (l : List ℕ) :
    accAll { f with ctl := c } vals l = { accAll f vals l with ctl := c } := by
  induction l generalizing f with
  | nil => rfl
  | cons q l ih => rw [accAll_cons, accAll_cons, accum_ctl, ih]

/-- The accumulators of a scan depend only on the initial accumulators. -/
theorem accAll_acc (f f' : Frame) (vals : ℕ → Option ℕ) (l : List ℕ)
    (h : f.S = f'.S ∧ f.F = f'.F ∧ f.fp = f'.fp ∧ f.mx = f'.mx ∧ f.mp = f'.mp) :
    (accAll f vals l).S = (accAll f' vals l).S ∧ (accAll f vals l).F = (accAll f' vals l).F ∧
      (accAll f vals l).fp = (accAll f' vals l).fp ∧ (accAll f vals l).mx = (accAll f' vals l).mx ∧
      (accAll f vals l).mp = (accAll f' vals l).mp := by
  induction l generalizing f f' with
  | nil => exact h
  | cons q l ih =>
    rw [accAll_cons, accAll_cons]
    apply ih
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    unfold accum
    cases vals q <;> simp [h1, h2, h3, h4, h5]

/-- The nodes visited by a scan from port `i`: the branches whose value is OK. -/
def scanSet (G : PortGraph V D) (j : ℕ) (w : V) (ex i : ℕ) : Set V :=
  {v | ∃ q, ∃ hq : q < G.degree w, q ∈ scanList (G.degree w) ex i ∧
    (valN G j w q).isSome ∧ InBr G w (pt G w q hq) v}

/-- On a valid port number `q < G.degree w`, the value `valN G j w q` of the branch through `q`
is the value `val j w (pt G w q hq)` of the branch through the port `pt G w q hq`. Used in
`scan_run` and in `CallPush`, `CallDesc` and `CallSem`. -/
theorem valN_pt (j : ℕ) (w : V) (q : ℕ) (hq : q < G.degree w) :
    valN G j w q = val (G := G) j w (pt G w q hq) := by
  simp [valN, hq]

/-- **The back branch**: from the neighbour through `q`, back through `q`'s reverse, the walks
are the first node `u` and the branches of the other ports of `u`. -/
theorem sz_back (u : V) (q : Fin D) (hq : q.val < G.degree u) :
    sz (G := G) (G.nbr u q) (G.rev u q) = 1 + ∑ c ∈ oports G u q, sz (G := G) u c := by
  rw [sz_rec, G.rev_spec u q hq, ChooseNextTree.rev_rev G hq]

/-- The outside of a branch through a port other than `h` contains the branch through `h`. -/
theorem sz_back_ge (u : V) (q h : Fin D) (hq : q.val < G.degree u) (hh : h.val < G.degree u)
    (hne : h ≠ q) : 1 + sz (G := G) u h ≤ sz (G := G) (G.nbr u q) (G.rev u q) := by
  rw [sz_back u q hq]
  gcongr
  exact Finset.single_le_sum (f := fun c => sz (G := G) u c) (fun _ _ => bot_le)
    (by simp [oports, hh, hne])

section scan

variable {j : ℕ} (ih : CallSpec G j) (ob : ℕ) (o : Outer) (K : List Frame) (w : V) (b : Bool)
  (ex : ℕ) (obs : ℕ)
  (hobs : ∀ q (hq : q < G.degree w), q ≠ ex →
    (obs : ℕ∞) ≤ sz (G := G) (G.nbr w (pt G w q hq)) (G.rev w (pt G w q hq)))

include ih hobs in
/-- **The scan lemma.** -/
theorem scan_run : ∀ (n i : ℕ) (g : Frame), G.degree w - i = n → g.ctl = .scan b i →
    g.lvl = j + 1 → (if b then g.h else g.a) = ex → g.ent.length + Bm j obs ≤ Bm (j + 1) ob →
    Seg G (CallP (j + 1) ob o K) (scanSet G j w ex i) (w, (o, g :: K))
      (w, (o, { accAll g (valN G j w) (scanList (G.degree w) ex i) with
                  ctl := if b then .recDecide else .decide } :: K)) := by
  intro n
  induction n with
  | zero =>
    intro i g hn hc hl hex hm
    have hi : G.degree w ≤ i := by omega
    have hP : CallP (j + 1) ob o K (w, (o, g :: K)) := CallP.top (by omega)
    rw [scanList_of_le hi, accAll_nil]
    refine (Seg.step hP (Fs_scan_end w o g K b i hc hi)).mono_set ?_
    rintro v ⟨q, hq, hmem, -⟩
    rw [mem_scanList] at hmem
    omega
  | succ n ihn =>
    intro i g hn hc hl hex hm
    have hi : i < G.degree w := by omega
    have hP : CallP (j + 1) ob o K (w, (o, g :: K)) := CallP.top (by omega)
    by_cases hie : i = ex
    · -- the excluded port is skipped
      have hstep := Fs_scan_skip w o g K b i hc hi (hie.trans hex.symm)
      have hrest := ihn (i + 1) { g with ctl := .scan b (i + 1) } (by omega) rfl hl hex hm
      have hl' : scanList (G.degree w) ex i = scanList (G.degree w) ex (i + 1) := by
        rw [scanList_of_lt hi]; simp [hie]
      rw [accAll_ctl] at hrest
      rw [hl']
      refine ((Seg.step hP hstep).trans hrest).mono_set ?_
      intro v hv
      refine Or.inr ?_
      obtain ⟨q, hq, hmem, h2⟩ := hv
      exact ⟨q, hq, hl' ▸ hmem, h2⟩
    · -- a sub-call on port `i`
      set gw : Frame := { g with ctl := .wait b i } with hgw
      have hstep : Fs G (w, (o, g :: K)) = (w, (o, newFrame j i :: gw :: K)) := by
        rw [Fs_scan_call w o g K b i hc hi (fun h => hie (h.trans hex)),
          show g.lvl - 1 = j by omega]
      have hsub := ih w (pt G w i hi) hi obs (hobs i hi hie) o (gw :: K)
      have hlift : ∀ c : V × St, CallP j obs o (gw :: K) c → CallP (j + 1) ob o K c :=
        CallP.lift (by simpa [hgw] using hm)
      have hrecv : recv (val (G := G) j w (pt G w i hi)) (o, gw :: K) =
          (o, { accum gw i (val (G := G) j w (pt G w i hi)) with ctl := .scan b (i + 1) } :: K) := by
        simp [recv, hgw]
      rw [hrecv] at hsub
      set g'' : Frame := { accum gw i (val (G := G) j w (pt G w i hi)) with ctl := .scan b (i + 1) }
        with hg''
      have hacc := accum_other gw i (val (G := G) j w (pt G w i hi))
      have hrest := ihn (i + 1) g'' (by omega) rfl
        (by rw [hg'']; exact hacc.1.trans hl)
        (by rw [hg'']; simp only; rw [hacc.2.2.2.2.1, hacc.2.2.2.2.2.1]; exact hex)
        (by rw [hg'']; simp only; rw [hacc.2.2.2.2.2.2.2]; exact hm)
      have hfin : { accAll g'' (valN G j w) (scanList (G.degree w) ex (i + 1)) with
            ctl := if b then Ctl.recDecide else Ctl.decide } =
          { accAll g (valN G j w) (scanList (G.degree w) ex i) with
            ctl := if b then Ctl.recDecide else Ctl.decide } := by
        rw [scanList_of_lt hi]
        simp only [ne_eq, hie, not_false_eq_true, ite_true, List.singleton_append]
        rw [accAll_cons, hg'', accAll_ctl, hgw, accum_ctl, accAll_ctl, ← valN_pt j w i hi]
      rw [hfin] at hrest
      refine ((Seg.step hP hstep).trans ((hsub.mono hlift subset_rfl).trans hrest)).mono_set ?_
      rintro v ⟨q, hq, hmem, hsome, hin⟩
      rw [mem_scanList] at hmem
      by_cases hqi : q = i
      · subst hqi
        refine Or.inr (Or.inl ?_)
        rw [valN_pt j w q hq] at hsome
        rw [if_pos hsome]
        exact hin
      · refine Or.inr (Or.inr ?_)
        exact ⟨q, hq, mem_scanList.2 ⟨by omega, hmem.2.1, hmem.2.2⟩, hsome, hin⟩

end scan

end MobilityMatters.Survey.Exploration.TreePolylog
