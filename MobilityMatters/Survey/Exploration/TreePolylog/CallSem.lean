module

public import MobilityMatters.Survey.Exploration.TreePolylog.CallRet

@[expose] public section

/-!
# The call lemma: the semantics of a descent scan

What the accumulators of the descent scan at a node `w` (ports `≠ a`) say about the branch
`Br(prev, ·)` that ends at `w` (`tail_split`): it is `w`, the OK branches (their sum is `S`), and
the FAIL branches (each with at least `2^j` walks).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- The port number `q` read back from the port it defines: `pt G w q hq` has value `q`. -/
theorem pt_val (w : V) (c : Fin D) (hc : c.val < G.degree w) : pt G w c.val hc = c := Fin.ext rfl

/-- The sum over the valid ports other than `e`, as a sum over the scanned port numbers. -/
theorem sum_oports_scan (w : V) (e : Fin D) (φ : Fin D → ℕ∞) :
    ∑ c ∈ oports G w e, φ c = ∑ q ∈ (scanList (G.degree w) e.val 0).toFinset,
      (if h : q < G.degree w then φ (pt G w q h) else 0) := by
  have hset : (oports G w e).map Fin.valEmbedding = (scanList (G.degree w) e.val 0).toFinset := by
    ext q
    simp only [Finset.mem_map, oports, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, List.mem_toFinset, mem_scanList]
    constructor
    · rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩
      exact ⟨Nat.zero_le _, hc1, fun h => hc2 (Fin.ext h)⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨⟨q, lt_of_lt_of_le h1 (G.degree_le w)⟩, ⟨h1, fun h => h2 (by rw [← h])⟩, rfl⟩
  rw [← hset, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  simp only [Fin.valEmbedding_apply, hc.1, dif_pos, pt_val]

/-- For a valid port number `q`, the size of the branch through `q` is the size of the branch
through the port `pt G w q hq` (`sz`). -/
theorem szN_pt (w : V) (q : ℕ) (hq : q < G.degree w) : szN G w q = sz (G := G) w (pt G w q hq) := by
  simp [szN, hq]

/-- If the branch through port number `q` returns `some v` at level `j`, its size is `v`
(`val_some_iff`); no validity hypothesis on `q` is needed. -/
theorem szN_of_some {j : ℕ} {w : V} {q v : ℕ} (h : valN G j w q = some v) : szN G w q = v := by
  unfold valN at h
  split_ifs at h with hq
  rw [szN_pt w q hq]
  exact (val_some_iff.1 h).1

/-- If the branch through the valid port number `q` fails at level `j`, its size is at least
`2^j` (`val_none_iff`). -/
theorem szN_of_none {j : ℕ} {w : V} {q : ℕ} (hq : q < G.degree w) (h : valN G j w q = none) :
    (2 ^ j : ℕ∞) ≤ szN G w q := by
  rw [valN_pt j w q hq] at h
  rw [szN_pt w q hq]
  exact val_none_iff.1 h

/-- The scanned ports, as a finite set. -/
def Ls (G : PortGraph V D) (w : V) (e : ℕ) : Finset ℕ := (scanList (G.degree w) e 0).toFinset

/-- A port number belongs to `Ls G w e` exactly when it is below `degree w` and differs from `e`:
the ports of `w` scanned from zero, skipping the excluded port number `e` (`mem_scanList`). -/
theorem mem_Ls {w : V} {e q : ℕ} : q ∈ Ls G w e ↔ q < G.degree w ∧ q ≠ e := by
  simp [Ls, mem_scanList]

/-- **The branch ending at `w`**: `w`, the OK branches and the FAIL branches. -/
theorem tail_split (j : ℕ) (w : V) (e : Fin D) (he : e.val < G.degree w) :
    sz (G := G) (G.nbr w e) (G.rev w e) =
      1 + ((∑ q ∈ Ls G w e.val, (valN G j w q).getD 0 : ℕ) : ℕ∞) +
        ∑ q ∈ (Ls G w e.val).filter (fun q => valN G j w q = none), szN G w q := by
  rw [sz_back w e he, sum_oports_scan w e, add_assoc]
  congr 1
  have hpt : ∀ q ∈ Ls G w e.val, (if h : q < G.degree w then sz (G := G) w (pt G w q h) else 0) =
      (((valN G j w q).getD 0 : ℕ) : ℕ∞) + (if valN G j w q = none then szN G w q else 0) := by
    intro q hq
    have hq' := (mem_Ls.1 hq).1
    rw [dif_pos hq', ← szN_pt w q hq']
    rcases hv : valN G j w q with _ | v
    · simp
    · simp [szN_of_some hv]
  rw [show (scanList (G.degree w) e.val 0).toFinset = Ls G w e.val from rfl,
    Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Nat.cast_sum, Finset.sum_filter]

/-! ## The accumulators of a scan from zero -/

/-- Scanning from zero: if the OK sum `S` of the frame starts at `0`, the sum left after scanning
the ports of `Ls G w e` is the sum of their OK values `(valN G j w q).getD 0` (`accAll_S`). -/
theorem accAll_S_zero (j : ℕ) (w : V) (e : ℕ) (g : Frame) (hg : g.S = 0) :
    (accAll g (valN G j w) (scanList (G.degree w) e 0)).S =
      ∑ q ∈ Ls G w e, (valN G j w q).getD 0 := by
  rw [accAll_S, hg, zero_add, Ls, List.sum_toFinset _ (scanList_nodup _ _ _)]

/-- Scanning from zero: if the FAIL counter `F` of the frame starts at `0`, the count left after
scanning the ports of `Ls G w e` is the number of ports whose value is `none` (`accAll_F`). -/
theorem accAll_F_zero (j : ℕ) (w : V) (e : ℕ) (g : Frame) (hg : g.F = 0) :
    (accAll g (valN G j w) (scanList (G.degree w) e 0)).F =
      ((Ls G w e).filter (fun q => valN G j w q = none)).card := by
  rw [accAll_F, hg, zero_add, Ls, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((scanList_nodup _ _ _).filter _)]
  congr 1
  ext q
  simp [List.mem_filter]

/-- With a unique FAIL, the FAIL port is recorded. -/
theorem accAll_fp_zero (j : ℕ) (w : V) (e : ℕ) (g : Frame) (q₀ : ℕ)
    (hfail : (Ls G w e).filter (fun q => valN G j w q = none) = {q₀}) :
    (accAll g (valN G j w) (scanList (G.degree w) e 0)).fp = q₀ := by
  have hq₀ : q₀ ∈ (Ls G w e).filter (fun q => valN G j w q = none) := by rw [hfail]; simp
  rw [Finset.mem_filter] at hq₀
  apply accAll_fp_unique g _ _ q₀ (List.mem_toFinset.1 hq₀.1) hq₀.2
  intro q hq hn
  have : q ∈ (Ls G w e).filter (fun q => valN G j w q = none) :=
    Finset.mem_filter.2 ⟨List.mem_toFinset.2 hq, hn⟩
  rw [hfail] at this
  simpa using this

end MobilityMatters.Survey.Exploration.TreePolylog
