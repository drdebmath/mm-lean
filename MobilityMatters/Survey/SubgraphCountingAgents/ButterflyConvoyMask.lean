module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyRule

@[expose] public section

/-!
# The convoy: child-port masks in rounds 0..5 (hub task #2427 split)

Rounds `0..4` of `convoyRule` from the input codes at the dispersed homes: every agent ends at home with the state `startS` (its child-port mask `∑ c ∈ childPorts, 2^c`), with bounded registers.

The run is computed explicitly: `st1 .. st4` are the states after rounds `0..3` and
`ps1`, `ps3` the positions after rounds `0` and `2` (everyone is home after rounds `1`, `3`, `4`).
A parent reads the arrival ports of its visiting children (`child_sum`: exactly its children, at
distinct ports).

| source | Lean name | status |
|---|---|---|
| The convoy: child-port masks in rounds 0..5 | `mask_phase` | PROVED |
| decoders of the input code | `sideOfCode_codeF`, `parOfCode_codeF` | PROVED |
| the visitors of a parent are its children | `child_sum` | PROVED |
| register sizes | `code_size`, `state_size` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyMask

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyRule

/-! ## Decoders of the input code -/

/-- Decoding the side bit of the input code `codeF ... i` returns `side i`. -/
theorem sideOfCode_codeF (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (lab : Fin k → ℕ) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (i : Fin k) :
    sideOfCode (codeF w home lab par side i) = side i := by
  simp only [sideOfCode, codeF, Nat.unpair_pair, ButterflyDiscovery.sideOf_sideCode]

/-- Decoding the parent port of the input code `codeF ... i` returns the parent port `par i` as an optional natural number (`none` at a root). -/
theorem parOfCode_codeF (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (lab : Fin k → ℕ) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (i : Fin k) :
    parOfCode (codeF w home lab par side i) = (par i).map Fin.val := by
  unfold parOfCode codeF sideCode
  rw [Nat.unpair_pair, Nat.unpair_pair]
  rcases par i with _ | q <;> rfl

/-! ## The explicit run -/

/-- The return port of agent `i`: the port of its parent back to its home. -/
def bk (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (i : Fin k) : ℕ :=
  match par i with
  | some q => (w.G.rev (e i) q).val
  | none => 0

/-- The home of the parent of agent `i` (its own home at the root). -/
def away (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (i : Fin k) : Fin w.n :=
  match par i with
  | some q => w.G.nbr (e i) q
  | none => e i

/-- The child-port mask of the home of agent `i`. -/
def cmask (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (i : Fin k) : ℕ :=
  ∑ c ∈ childPorts w e par (e i), 2 ^ c

/-- The state after round `0`. -/
def st1 (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (code : Fin k → ℕ) (i : Fin k) : CS :=
  ⟨1, code i, 0, if side i then bk w e par i else 0, if par i = none then 2 else 0,
    0, 0, 0, 0, 0⟩

/-- The state after round `1`. -/
def st2 (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (code : Fin k → ℕ) (i : Fin k) : CS :=
  ⟨2, code i, if side i then 0 else cmask w e par i, if side i then bk w e par i else 0,
    if par i = none then 2 else 0, 0, 0, 0, 0, 0⟩

/-- The state after round `2`. -/
def st3 (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (code : Fin k → ℕ) (i : Fin k) : CS :=
  ⟨3, code i, if side i then 0 else cmask w e par i, bk w e par i,
    if par i = none then 2 else 0, 0, 0, 0, 0, 0⟩

/-- The state after round `3`. -/
def st4 (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (code : Fin k → ℕ) (i : Fin k) : CS :=
  ⟨4, code i, cmask w e par i, bk w e par i, if par i = none then 2 else 0, 0, 0, 0, 0, 0⟩

/-- The position after round `0`: odd agents at their parents. -/
def ps1 (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (i : Fin k) : Fin w.n :=
  if side i then away w e par i else e i

/-- The position after round `2`: even agents at their parents. -/
def ps3 (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (i : Fin k) : Fin w.n :=
  if side i then e i else away w e par i

/-- The state of the initial light `phaseLight D c l` is the zero state with stage `0` and code `c`, all other registers `0`. -/
theorem stOf_phaseLight (D c : ℕ) (l : Option ℕ) :
    stOf (phaseLight D c l) = ⟨0, c, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

/-- Overwriting the label of `mkC hD l s` with `l` changes nothing: the light already carries label `l`. -/
theorem mkC_label {D : ℕ} (hD : 0 < D) (l : Option ℕ) (s : CS) :
    ({ mkC hD l s with label := l } : TMem 1 D) = mkC hD l s := rfl

/-- The visit mask over the co-located lights, as a finite sum. -/
theorem visitMask_eq {n k D : ℕ} (P : Fin k → Fin n) (L : Fin k → TMem 1 D) (st : Fin k → CS)
    (hL : ∀ a, stOf (L a) = st a) (sd : Bool) (i : Fin k) :
    visitMask sd (tCoLights P L i) =
      ∑ a ∈ Finset.univ.filter (fun a => a ≠ i ∧ P a = P i),
        (if sideOfCode (st a).code = sd then 2 ^ (st a).back else 0) := by
  unfold visitMask tCoLights
  rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp only [Function.comp_apply, hL]

/-- The tree facts of a side tree, for a fixed depth function. -/
abbrev DepthOk (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (depth : Fin k → ℕ) : Prop :=
  ∀ i, side i = decide (depth i % 2 = 1) ∧ (par i = none ↔ depth i = 0) ∧
    ∀ q, par i = some q → q.val < w.G.degree (e i) ∧
      ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1

/-- **The visitors of a parent are its children**, at distinct ports: the mask read from the
co-located lights of the other side is the child-port mask. -/
theorem child_sum (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (depth : Fin k → ℕ)
    (hdep : DepthOk w e par side depth)
    (sd : Bool) (P : Fin k → Fin w.n) (hP : ∀ a, side a = sd → P a = away w e par a)
    (sf : Fin k → Bool) (hsf : ∀ a, sf a = side a)
    (b : Fin k → ℕ) (hb : ∀ a, side a = sd → b a = bk w e par a)
    (i : Fin k) (hi : side i = !sd) (hPi : P i = e i) :
    ∑ a ∈ Finset.univ.filter (fun a => a ≠ i ∧ P a = P i),
      (if sf a = sd then 2 ^ b a else 0) = cmask w e par i := by
  rw [hPi]
  rw [Finset.sum_congr rfl (g := fun a => if side a = sd then 2 ^ bk w e par a else 0)
    (fun a _ => by
      rw [hsf]
      split_ifs with h
      · rw [hb a h]
      · rfl)]
  rw [← Finset.sum_filter, Finset.filter_filter]
  have hT : (Finset.univ.filter fun a => (a ≠ i ∧ P a = e i) ∧ side a = sd) =
      Finset.univ.filter (fun a => ∃ q, par a = some q ∧ w.G.nbr (e a) q = e i) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hne, hPa⟩, hs⟩
      rw [hP a hs] at hPa
      unfold away at hPa
      rcases hpa : par a with _ | q
      · rw [hpa] at hPa; exact absurd (e.injective hPa) hne
      · rw [hpa] at hPa; exact ⟨q, rfl, hPa⟩
    · rintro ⟨q, hq, hnb⟩
      obtain ⟨-, j, hj, hdj⟩ := (hdep a).2.2 q hq
      have hji : j = i := e.injective (hj.trans hnb)
      rw [hji] at hdj
      have hs : side a = sd := by
        have h1 := (hdep a).1
        have h2 := (hdep i).1
        rw [h2] at hi
        rw [h1, hdj]
        cases sd
        · simp only [Bool.not_false, decide_eq_true_eq] at hi
          simp only [decide_eq_false_iff_not]
          omega
        · simp only [Bool.not_true, decide_eq_false_iff_not] at hi
          simp only [decide_eq_true_eq]
          omega
      refine ⟨⟨fun h => by rw [h] at hdj; omega, ?_⟩, hs⟩
      rw [hP a hs]
      unfold away
      rw [hq]
      exact hnb
  rw [hT]
  have hCP : childPorts w e par (e i) =
      (Finset.univ.filter (fun a => ∃ q, par a = some q ∧ w.G.nbr (e a) q = e i)).image
        (bk w e par) := by
    ext c
    simp only [childPorts, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨j, hj⟩
      rcases hpj : par j with _ | q
      · rw [hpj] at hj; simp at hj
      · rw [hpj] at hj
        simp only at hj
        split_ifs at hj with hnb
        · rw [Finset.mem_singleton] at hj
          exact ⟨j, ⟨q, hpj, hnb⟩, by unfold bk; rw [hpj]; exact hj.symm⟩
        · simp at hj
    · rintro ⟨a, ⟨q, hq, hnb⟩, rfl⟩
      refine ⟨a, ?_⟩
      unfold bk
      rw [hq]
      simp only [hnb, ite_true, Finset.mem_singleton]
  unfold cmask
  rw [hCP, Finset.sum_image]
  intro a ha b' hb' hab
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
  obtain ⟨qa, hqa, hna⟩ := ha
  obtain ⟨qb, hqb, hnb⟩ := hb'
  simp only [bk, hqa, hqb] at hab
  have hra := w.G.rev_spec (e a) qa ((hdep a).2.2 qa hqa).1
  have hrb := w.G.rev_spec (e b') qb ((hdep b').2.2 qb hqb).1
  rw [hna] at hra
  rw [hnb] at hrb
  have hrr : w.G.rev (e a) qa = w.G.rev (e b') qb := Fin.ext hab
  rw [hrr, hrb] at hra
  exact e.injective hra.symm

/-! ## Register sizes -/

/-- If `a` and `b` both have binary size at most `L`, then `Nat.pair a b` has binary size at most `2 * L`. -/
theorem pair_size {a b L : ℕ} (ha : Nat.size a ≤ L) (hb : Nat.size b ≤ L) :
    Nat.size (Nat.pair a b) ≤ 2 * L := by
  rw [Nat.size_le] at *
  have hm := max_lt ha hb
  calc
    Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
    _ ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]

/-- If each of the ten registers of the state `s` has binary size at most `L`, then its encoding `enc s` has binary size at most `512 * L`. -/
theorem enc_size (s : CS) (L : ℕ) (h1 : Nat.size s.stage ≤ L) (h2 : Nat.size s.code ≤ L)
    (h3 : Nat.size s.mask ≤ L) (h4 : Nat.size s.back ≤ L) (h5 : Nat.size s.role ≤ L)
    (h6 : Nat.size s.first ≤ L) (h7 : Nat.size s.cnt ≤ L) (h8 : Nat.size s.pend ≤ L)
    (h9 : Nat.size s.lo ≤ L) (h10 : Nat.size s.res ≤ L) :
    Nat.size (enc s) ≤ 512 * L := by
  unfold enc
  have m : ∀ {x a b : ℕ}, Nat.size x ≤ a → a ≤ b → Nat.size x ≤ b := fun h hab => h.trans hab
  have p9 := pair_size h9 h10
  have p8 := pair_size (m h8 (by omega : L ≤ 2 * L)) p9
  have p7 := pair_size (m h7 (by omega : L ≤ 2 * (2 * L))) p8
  have p6 := pair_size (m h6 (by omega : L ≤ 2 * (2 * (2 * L)))) p7
  have p5 := pair_size (m h5 (by omega : L ≤ 2 * (2 * (2 * (2 * L))))) p6
  have p4 := pair_size (m h4 (by omega : L ≤ 2 * (2 * (2 * (2 * (2 * L)))))) p5
  have p3 := pair_size (m h3 (by omega : L ≤ 2 * (2 * (2 * (2 * (2 * (2 * L))))))) p4
  have p2 := pair_size (m h2 (by omega : L ≤ 2 * (2 * (2 * (2 * (2 * (2 * (2 * L)))))))) p3
  have p1 := pair_size (m h1
    (by omega : L ≤ 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * L))))))))) p2
  omega

theorem state_size (s : CS) (K D : ℕ) (hst : s.stage ≤ 5) (hc : Nat.size s.code ≤ K)
    (hm : s.mask < 2 ^ D) (hb : s.back < 2 ^ D) (hr : s.role ≤ 2) (hf : s.first = 0)
    (hcnt : s.cnt = 0) (hp : s.pend = 0) (hlo : s.lo = 0) (hres : s.res = 0) :
    Nat.size (enc s) ≤ 512 * (K + D + 3) := by
  apply enc_size
  · have : Nat.size s.stage ≤ 3 := Nat.size_le.mpr (by omega)
    omega
  · omega
  · have := Nat.size_le.mpr hm; omega
  · have := Nat.size_le.mpr hb; omega
  · have : Nat.size s.role ≤ 2 := Nat.size_le.mpr (by omega)
    omega
  all_goals simp [hf, hcnt, hp, hlo, hres]

theorem code_size (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (hn : 2 ≤ w.n)
    (hlabn : ∀ j, lab j < w.n + w.n ^ 2) (i : Fin k) :
    Nat.size (codeF w e lab par side i) ≤ 32 * (w.D * Nat.log2 w.n) + 16 := by
  have hlog : 1 ≤ Nat.log2 w.n := by
    have h := (Nat.lt_log2_self (n := w.n))
    rcases Nat.eq_zero_or_pos (Nat.log2 w.n) with h0 | h0
    · rw [h0] at h; omega
    · exact h0
  have hDL : w.D ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_right _ hlog
  have hLD : Nat.log2 w.n ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_left _ hD
  have hW : labWidth (neighbourLabels w e lab i) ≤ 2 * Nat.log2 w.n + 4 := by
    unfold labWidth
    apply Nat.succ_le_succ
    apply Finset.sup_le
    intro x hx
    simp only [neighbourLabels, Finset.mem_image] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact ButterflyDiscovery.size_lab (hlabn j)
  have hcard : (neighbourLabels w e lab i).card ≤ w.D := by
    calc (neighbourLabels w e lab i).card
        ≤ ((Finset.univ : Finset (Fin w.D)).image
            fun p => lab (e.symm (w.G.nbr (e i) p))).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [neighbourLabels, homeNeighbours, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hx
          obtain ⟨j, hadj, rfl⟩ := hx
          obtain ⟨p, -, hp⟩ := (w.compat _ _).1 hadj
          exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, by rw [hp, Equiv.symm_apply_apply]⟩
      _ ≤ (Finset.univ : Finset (Fin w.D)).card := Finset.card_image_le
      _ = w.D := by simp
  have hsc := ButterflyDiscovery.sideCode_lt (par i) (side i)
  unfold codeF
  generalize neighbourLabels w e lab i = s at hW hcard
  have hexp : (2 * Nat.log2 w.n + 4) * (w.D + 1) =
      2 * (w.D * Nat.log2 w.n) + 2 * Nat.log2 w.n + 4 * w.D + 4 := by ring
  generalize hWdef : 2 * Nat.log2 w.n + 4 = W at hW hexp
  have hW4 : 4 ≤ W := by omega
  have hup : ∀ {x m m' : ℕ}, x < 2 ^ m → m ≤ m' → x < 2 ^ m' :=
    fun hx hm => lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hm)
  have hWD : W ≤ W * (w.D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h4D : 4 * (w.D + 1) ≤ W * (w.D + 1) := Nat.mul_le_mul_right _ hW4
  have hpk : labWidth s * (s.card + 1) ≤ W * (w.D + 1) := Nat.mul_le_mul hW (by omega)
  have hpack : packLabels (labWidth s) s < 2 ^ (W * (w.D + 1)) :=
    hup (TriangleDiscovery.pack_lt (labWidth_pos s) s (fun x hx => lt_two_pow_labWidth hx))
      hpk
  have hwid : labWidth s < 2 ^ (W * (w.D + 1)) :=
    hup (lt_of_le_of_lt hW Nat.lt_two_pow_self) hWD
  have hcode : nbrCode s < 2 ^ (2 * (W * (w.D + 1))) := by
    unfold nbrCode; exact pair_lt_two_pow hwid hpack
  have h2 := pair_lt_two_pow
    (hup hsc (by omega : 2 * (w.D + 1) ≤ 2 * (W * (w.D + 1)))) hcode
  have := Nat.size_le.mpr h2
  omega

theorem cmask_lt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (i : Fin k) : cmask w e par i < 2 ^ w.D := by
  unfold cmask
  apply Nat.geomSum_lt (le_refl 2)
  intro c hc
  simp only [childPorts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hc
  obtain ⟨j, hj⟩ := hc
  rcases hpj : par j with _ | q
  · rw [hpj] at hj; simp at hj
  · rw [hpj] at hj
    simp only at hj
    split_ifs at hj
    · rw [Finset.mem_singleton] at hj; rw [hj]; exact Fin.isLt _
    · simp at hj

theorem bk_lt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (i : Fin k) : bk w e par i < 2 ^ w.D := by
  have : bk w e par i < w.D := by
    unfold bk
    rcases par i with _ | q
    · exact hD
    · exact Fin.isLt _
  exact lt_trans this Nat.lt_two_pow_self

/-! ## The phase -/

theorem mask_phase : ∃ C : ℕ, ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun convoyRule w k)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (e : Fin k ≃ Fin w.n) (hD : 0 < w.D),
    2 ≤ w.n → (∀ i, R.pos 0 i = e i) → SideTree w e par side →
    (∀ i, R.lt 0 i = phaseLight w.D (codeF w e R.lab par side i) (some (R.lab i))) →
    (∀ t ≤ 5, ∀ i, Nat.size (R.lt t i).reg ≤ C * (w.D * Nat.log2 w.n) + C) ∧
    ∀ i, R.pos 5 i = e i ∧
      R.lt 5 i = mkC hD (some (R.lab i)) (startS w e par (codeF w e R.lab par side) i) := by
  refine ⟨16896, ?_⟩
  intro w k R par side e hD hn h0 hst hlt0
  obtain ⟨⟨depth, hdep⟩, -⟩ := hst
  have hdep' : DepthOk w e par side depth := hdep
  have hside : ∀ i, sideOfCode (codeF w e R.lab par side i) = side i :=
    fun i => sideOfCode_codeF w e R.lab par side i
  have hpar : ∀ i, parOfCode (codeF w e R.lab par side i) = (par i).map Fin.val :=
    fun i => parOfCode_codeF w e R.lab par side i
  have hback : ∀ i q, par i = some q → w.G.nbr (w.G.nbr (e i) q) (pt hD (w.G.rev (e i) q).val)
      = e i := by
    intro i q hq
    rw [pt_val]
    exact w.G.rev_spec _ _ ((hdep' i).2.2 q hq).1
  -- round 0
  have hP0 : R.pos 0 = fun i => e i := funext h0
  have hL0 : R.lt 0 = fun i => phaseLight w.D (codeF w e R.lab par side i) (some (R.lab i)) :=
    funext hlt0
  have r1 : ∀ i, R.pos 1 i = ps1 w e par side i ∧
      R.lt 1 i = mkC hD (some (R.lab i)) (st1 w e par side (codeF w e R.lab par side) i) := by
    intro i
    obtain ⟨hp, hl⟩ := R.hstep 0 i
    rw [hp, hl, hP0, hL0]
    simp only [convoyRule, hD, ↓reduceDIte, stOf_phaseLight, convoyStep, ite_true, hside, hpar]
    rcases hs : side i <;> rcases hq : par i with _ | q <;>
      simp [hs, hq, ps1, st1, away, bk, tStepTo, pt_val, phaseLight, mkC]
  -- round 1
  have hP1 : R.pos 1 = ps1 w e par side := funext fun i => (r1 i).1
  have hL1 : R.lt 1 = fun i => mkC hD (some (R.lab i))
      (st1 w e par side (codeF w e R.lab par side) i) := funext fun i => (r1 i).2
  have r2 : ∀ i, R.pos 2 i = e i ∧
      R.lt 2 i = mkC hD (some (R.lab i)) (st2 w e par side (codeF w e R.lab par side) i) := by
    intro i
    obtain ⟨hp, hl⟩ := R.hstep 1 i
    rw [hp, hl, hP1, hL1]
    have hvm := visitMask_eq (ps1 w e par side)
      (fun i => mkC hD (some (R.lab i)) (st1 w e par side (codeF w e R.lab par side) i))
      (st1 w e par side (codeF w e R.lab par side)) (fun a => stOf_mkC hD _ _) true i
    simp only [convoyRule, hD, ↓reduceDIte, stOf_mkC, convoyStep]
    rcases hs : side i
    · have hcs := child_sum w e par side depth hdep' true (ps1 w e par side)
        (fun a ha => by simp [ps1, ha])
        (fun a => sideOfCode (codeF w e R.lab par side a)) hside
        (fun a => if side a = true then bk w e par a else 0) (fun a ha => by simp [ha])
        i (by simp [hs]) (by simp [ps1, hs])
      have hvm' : visitMask true (tCoLights (ps1 w e par side)
          (fun i => mkC hD (some (R.lab i)) (st1 w e par side (codeF w e R.lab par side) i)) i)
          = cmask w e par i := by rw [hvm]; exact hcs
      rw [hvm']
      simp [hs, hside, st1, st2, tStepTo, ps1, mkC]
    · rcases hq : par i with _ | q
      · simp [hs, hside, hpar, hq, st1, st2, tStepTo, ps1, away, mkC]
      · have hb := hback i q hq
        simp [hs, hside, hpar, hq, st1, st2, tStepTo, ps1, away, bk, mkC, hb]
  -- round 2
  have hP2 : R.pos 2 = fun i => e i := funext fun i => (r2 i).1
  have hL2 : R.lt 2 = fun i => mkC hD (some (R.lab i))
      (st2 w e par side (codeF w e R.lab par side) i) := funext fun i => (r2 i).2
  have r3 : ∀ i, R.pos 3 i = ps3 w e par side i ∧
      R.lt 3 i = mkC hD (some (R.lab i)) (st3 w e par side (codeF w e R.lab par side) i) := by
    intro i
    obtain ⟨hp, hl⟩ := R.hstep 2 i
    rw [hp, hl, hP2, hL2]
    simp only [convoyRule, hD, ↓reduceDIte, stOf_mkC, convoyStep, st2]
    rcases hs : side i <;> rcases hq : par i with _ | q <;>
      simp [hs, hside, hpar, hq, st3, tStepTo, ps3, away, bk, mkC, pt_val]
  -- round 3
  have hP3 : R.pos 3 = ps3 w e par side := funext fun i => (r3 i).1
  have hL3 : R.lt 3 = fun i => mkC hD (some (R.lab i))
      (st3 w e par side (codeF w e R.lab par side) i) := funext fun i => (r3 i).2
  have r4 : ∀ i, R.pos 4 i = e i ∧
      R.lt 4 i = mkC hD (some (R.lab i)) (st4 w e par (codeF w e R.lab par side) i) := by
    intro i
    obtain ⟨hp, hl⟩ := R.hstep 3 i
    rw [hp, hl, hP3, hL3]
    have hvm := visitMask_eq (ps3 w e par side)
      (fun i => mkC hD (some (R.lab i)) (st3 w e par side (codeF w e R.lab par side) i))
      (st3 w e par side (codeF w e R.lab par side)) (fun a => stOf_mkC hD _ _) false i
    simp only [convoyRule, hD, ↓reduceDIte, stOf_mkC, convoyStep]
    rcases hs : side i
    · rcases hq : par i with _ | q
      · simp [hs, hside, hpar, hq, st3, st4, tStepTo, ps3, away, mkC]
      · have hb := hback i q hq
        simp [hs, hside, hpar, hq, st3, st4, tStepTo, ps3, away, bk, mkC, hb]
    · have hcs := child_sum w e par side depth hdep' false (ps3 w e par side)
        (fun a ha => by simp [ps3, ha])
        (fun a => sideOfCode (codeF w e R.lab par side a)) hside
        (fun a => bk w e par a) (fun a _ => rfl)
        i (by simp [hs]) (by simp [ps3, hs])
      have hvm' : visitMask false (tCoLights (ps3 w e par side)
          (fun i => mkC hD (some (R.lab i)) (st3 w e par side (codeF w e R.lab par side) i)) i)
          = cmask w e par i := by rw [hvm]; exact hcs
      rw [hvm']
      simp [hs, hside, st3, st4, tStepTo, ps3, mkC]
  -- round 4
  have hP4 : R.pos 4 = fun i => e i := funext fun i => (r4 i).1
  have hL4 : R.lt 4 = fun i => mkC hD (some (R.lab i))
      (st4 w e par (codeF w e R.lab par side) i) := funext fun i => (r4 i).2
  have r5 : ∀ i, R.pos 5 i = e i ∧
      R.lt 5 i = mkC hD (some (R.lab i)) (startS w e par (codeF w e R.lab par side) i) := by
    intro i
    obtain ⟨hp, hl⟩ := R.hstep 4 i
    rw [hp, hl, hP4, hL4]
    simp only [convoyRule, hD, ↓reduceDIte, stOf_mkC, st4]
    simp [convoyStep, startS, cmask, tStepTo, mkC_label]
    rfl
  -- registers
  have hlabn : ∀ j, R.lab j < w.n + w.n ^ 2 := fun j =>
    calc R.lab j < k + k ^ 2 := R.hlabk j
      _ = w.n + w.n ^ 2 := by rw [R.hkn]
  have hcs := code_size w e R.lab par side hD hn hlabn
  have hlog : 1 ≤ Nat.log2 w.n := by
    have h := (Nat.lt_log2_self (n := w.n))
    rcases Nat.eq_zero_or_pos (Nat.log2 w.n) with h0 | h0
    · rw [h0] at h; omega
    · exact h0
  have hDL : w.D ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_right _ hlog
  have hgen : ∀ (i : Fin k) (s : CS), s.stage ≤ 5 → s.code = codeF w e R.lab par side i →
      s.mask < 2 ^ w.D → s.back < 2 ^ w.D → s.role ≤ 2 → s.first = 0 → s.cnt = 0 →
      s.pend = 0 → s.lo = 0 → s.res = 0 →
      Nat.size (mkC hD (some (R.lab i)) s).reg ≤ 16896 * (w.D * Nat.log2 w.n) + 16896 := by
    intro i s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have := state_size s (32 * (w.D * Nat.log2 w.n) + 16) w.D h1 (by rw [h2]; exact hcs i)
      h3 h4 h5 h6 h7 h8 h9 h10
    show Nat.size (enc s) ≤ _
    omega
  have hcm := cmask_lt w e par
  have hbk := bk_lt w e par hD
  have h2D : 0 < 2 ^ w.D := Nat.two_pow_pos w.D
  have hrole : ∀ i, (if par i = none then 2 else 0) ≤ 2 := fun i => by split_ifs <;> omega
  refine ⟨?_, r5⟩
  intro t ht i
  interval_cases t
  · rw [hlt0]
    show Nat.size (codeF w e R.lab par side i) ≤ _
    have := hcs i
    omega
  · rw [(r1 i).2]
    apply hgen i _ (by simp [st1]) rfl (by simp [st1, h2D])
      (by simp only [st1]; split_ifs <;> simp [hbk, h2D]) (hrole i) rfl rfl rfl rfl rfl
  · rw [(r2 i).2]
    apply hgen i _ (by simp [st2]) rfl (by simp only [st2]; split_ifs <;> simp [hcm, h2D])
      (by simp only [st2]; split_ifs <;> simp [hbk, h2D]) (hrole i) rfl rfl rfl rfl rfl
  · rw [(r3 i).2]
    apply hgen i _ (by simp [st3]) rfl (by simp only [st3]; split_ifs <;> simp [hcm, h2D])
      (hbk i) (hrole i) rfl rfl rfl rfl rfl
  · rw [(r4 i).2]
    exact hgen i _ (by simp [st4]) rfl (hcm i) (hbk i) (hrole i) rfl rfl rfl rfl rfl
  · rw [(r5 i).2]
    exact hgen i _ (by simp [startS]) rfl (hcm i) h2D (by simp only [startS]; exact hrole i)
      rfl rfl rfl rfl rfl

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyMask
