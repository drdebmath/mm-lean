module

public import MobilityMatters.Survey.Exploration.TreePolylog.Run
public import MobilityMatters.Survey.Exploration.TreePolylog.CallBasic
public import MobilityMatters.Survey.Exploration.TreePolylog.Encode

@[expose] public section

/-!
# The size of the register

A state with the field bounds `WFs Δ`, outer level at most `K` and at most `2K` entries has a
flattened code of at most `21 + 20K` numbers, each at most `(Δ + 2) 2^K + 2K + 10`
(`stCode_bound`); hence its register has `O(K (K + log Δ))` bits (`size_regOf_le`).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

/-- The chain of levels is at most `k + 1` long, and every level is at most `k`. -/
theorem chain_bound (k : ℕ) : ∀ (f : Frame) (L : List Frame), Chain k (f :: L) →
    L.length + f.lvl ≤ k ∧ ∀ g ∈ f :: L, g.lvl ≤ k := by
  intro f L
  induction L generalizing f with
  | nil => intro h; exact ⟨by simp [Chain] at h ⊢; omega, by simp [Chain] at h ⊢; omega⟩
  | cons g L ih =>
    intro h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih g h2
    refine ⟨by simp; omega, ?_⟩
    intro g' hg'
    simp only [List.mem_cons] at hg'
    rcases hg' with rfl | rfl | hg'
    · have := ih2 g (by simp); omega
    · exact ih2 g' (by simp)
    · exact ih2 g' (by simp [hg'])

/-- A `Chain k L` of frames has at most `k + 1` frames, and every frame `g ∈ L` has `g.lvl ≤ k`.
It is `chain_bound` restated for a list that may be empty; `stCode_bound` uses it to bound the
number of frames in the stack. -/
theorem chain_len (k : ℕ) (L : List Frame) (h : Chain k L) :
    L.length ≤ k + 1 ∧ ∀ g ∈ L, g.lvl ≤ k := by
  cases L with
  | nil => simp
  | cons f L =>
    obtain ⟨h1, h2⟩ := chain_bound k f L h
    exact ⟨by simp; omega, h2⟩

/-- If the control state `c` satisfies `ctlOK Δ c`, its index `ctlIdx Δ c` is at most `Δ`.
Used in `frame_nums` to bound `g.S`. -/
theorem ctlIdx_le {Δ : ℕ} {c : Ctl} (h : ctlOK Δ c) : ctlIdx Δ c ≤ Δ := by
  cases c <;> simp_all [ctlIdx, ctlOK] <;> omega

/-- The bound on every number of the code. -/
def Mbnd (Δ K : ℕ) : ℕ := (Δ + 2) * 2 ^ K + 2 * K + 10

/-- Every number in the code `frameCode g` of a frame `g` with `FrameOK Δ g`, `g.lvl ≤ K` and
`g.ent.length ≤ 2 * K` is at most `Mbnd Δ K`. Used in `stCode_bound` for the frames of the stack. -/
theorem frame_nums (Δ K : ℕ) (g : Frame) (hg : FrameOK Δ g) (hl : g.lvl ≤ K)
    (he : g.ent.length ≤ 2 * K) : ∀ x ∈ frameCode g, x ≤ Mbnd Δ K := by
  have hp : 2 ^ g.lvl ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hl
  have h2 : (Δ + 2) * 2 ^ g.lvl ≤ (Δ + 2) * 2 ^ K := Nat.mul_le_mul_left _ hp
  have hΔ : Δ ≤ (Δ + 2) * 2 ^ K := by
    have := Nat.one_le_two_pow (n := K)
    nlinarith
  have hpK : 2 ^ K ≤ (Δ + 2) * 2 ^ K := Nat.le_mul_of_pos_left _ (by omega)
  have hidx := ctlIdx_le hg.ctl_ok
  have hS : g.S ≤ (Δ + 2) * 2 ^ K := by
    calc g.S ≤ ctlIdx Δ g.ctl * 2 ^ g.lvl := hg.S_le
      _ ≤ (Δ + 2) * 2 ^ g.lvl := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := h2
  have hN := hg.N_le
  have hd := hg.d_le
  have hcap := cap_le_pow g.lvl
  unfold Mbnd
  intro x hx
  simp only [frameCode, frameHdr, List.cons_append, List.mem_cons, List.nil_append] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | hx
  · omega
  · cases g.ctl <;> simp [ctlT]
  · cases g.ctl <;> simp [ctlT, b2n] <;> split_ifs <;> omega
  · have hok := hg.ctl_ok
    cases hc : g.ctl <;> rw [hc] at hok <;> simp [ctlT, ctlOK] at hok ⊢ <;> omega
  · omega
  · omega
  · have := hg.a_le; omega
  · have := hg.h_le; omega
  · omega
  · have := hg.F_le; omega
  · have := hg.fp_le; omega
  · have := hg.mx_le; omega
  · have := hg.mp_le; omega
  · cases hr : g.res <;> simp [resT]
  · cases hr : g.res <;> simp [resT]
    have := hg.res_le _ hr; omega
  · omega
  · -- the entries
    unfold entCode at hx
    simp only [List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨e, he, rfl | rfl⟩ := hx
    · have := (hg.ent_le e he).1; omega
    · have := (hg.ent_le e he).2; omega

/-- The code `frameCode g` of a frame has exactly `16 + 2 * g.ent.length` numbers: a header of 16
and two per entry. Used in `sum_frameCode_length`. -/
theorem frameCode_length (g : Frame) : (frameCode g).length = 16 + 2 * g.ent.length := by
  simp [frameCode, frameHdr, entCode_length]; omega

/-- The total length of the codes of the frames in `L` is `16 * L.length + 2 * entries L`.
Used in `stCode_bound` for the length bound `21 + 20 * K`. -/
theorem sum_frameCode_length (L : List Frame) :
    (L.map (fun g => (frameCode g).length)).sum = 16 * L.length + 2 * entries L := by
  induction L with
  | nil => simp [entries]
  | cons g L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, frameCode_length, entries_cons]; ring

/-- **The code of a state.** -/
theorem stCode_bound (Δ K : ℕ) (st : St) (hwf : WFs Δ st) (hk : st.1.k ≤ K)
    (he : entries st.2 ≤ 2 * K) :
    (∀ x ∈ stCode st, x ≤ Mbnd Δ K) ∧ (stCode st).length ≤ 21 + 20 * K := by
  obtain ⟨o, L⟩ := st
  obtain ⟨h0, h1, hch, hok⟩ := hwf
  simp only at hk he hch hok h0 h1
  obtain ⟨hlen, hlvl⟩ := chain_len o.k L hch
  have hΔ : Δ ≤ Mbnd Δ K := by
    unfold Mbnd; have := Nat.one_le_two_pow (n := K); nlinarith
  have hentL : ∀ g ∈ L, g.ent.length ≤ entries L := by
    intro g hg
    unfold entries
    exact List.le_sum_of_mem (List.mem_map.2 ⟨g, hg, rfl⟩)
  constructor
  · intro x hx
    simp only [stCode, List.cons_append, List.mem_cons, List.nil_append, List.mem_flatMap] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | ⟨g, hg, hx⟩
    · unfold Mbnd; omega
    · by_cases hL : L = []
      · have := h0 hL; omega
      · have := h1 hL; omega
    · unfold b2n Mbnd; split_ifs <;> omega
    · unfold b2n Mbnd; split_ifs <;> omega
    · unfold Mbnd; omega
    · exact frame_nums Δ K g (hok g hg) ((hlvl g hg).trans hk) ((hentL g hg).trans he) x hx
  · simp only [stCode, List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
    rw [sum_frameCode_length]
    omega

/-- **The size of the register.** -/
theorem size_regOf_le (Δ K : ℕ) (st : St) (hwf : WFs Δ st) (hk : st.1.k ≤ K)
    (he : entries st.2 ≤ 2 * K) :
    Nat.size (regOf st) ≤
      2 * ((21 + 20 * K + Nat.size (Mbnd Δ K) + 1) * (21 + 20 * K)) +
        4 * ((21 + 20 * K + Nat.size (Mbnd Δ K) + 1) + (21 + 20 * K)) + 8 := by
  obtain ⟨hx, hm⟩ := stCode_bound Δ K st hwf hk he
  have hw := wd_le (stCode st) (Mbnd Δ K) hx
  have hsm : Nat.size (stCode st).length ≤ (stCode st).length := size_le_self _
  have hW : wd (stCode st) ≤ 21 + 20 * K + Nat.size (Mbnd Δ K) + 1 := by omega
  have := size_pack_le (stCode st)
  unfold regOf
  calc Nat.size (pack (stCode st)) ≤ 2 * (wd (stCode st) * (stCode st).length) +
        4 * (wd (stCode st) + (stCode st).length) + 8 := this
    _ ≤ _ := by gcongr

end MobilityMatters.Survey.Exploration.TreePolylog
