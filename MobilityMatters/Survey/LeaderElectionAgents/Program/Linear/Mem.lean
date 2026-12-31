module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.Linear.Flood

@[expose] public section

/-!
# Time and register size of the election program (hub task 445)

For a synchronous run `LRun` of the rule with `k = n` agents: from some round `O(n)` on exactly the
agent with the largest label has the flag, and every register has `O(log n)` bits in every round.
**Our own algorithm, not the printed one of either source.**

| source | Lean name | status |
|---|---|---|
| the blocks up to `J` have `O(2 ^ J)` steps | `blockLen_le`, `tb_le` | PROVED |
| **one leader from round `O(n)` on** (stabilisation, not termination) | `LRun.elect` | PROVED |
| bounded fields, kept by the rule | `Bd`, `rule_bd` | DEFINED, PROVED |
| bounded fields in every round | `LRun.bd` | PROVED |
| **every register has `O(log n)` bits** | `LRun.reg_le` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Linear

open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule (encT size_encT_le b2n)
open MobilityMatters.Survey.Dispersion.IDDFSCode (lEnc size_lEnc_le)

/-! ## Time -/

theorem sq_le_two_pow : ∀ s : ℕ, s * s ≤ 2 * 2 ^ s ∧ 2 * s + 1 ≤ 2 * 2 ^ s
  | 0 => ⟨by decide, by decide⟩
  | s + 1 => by
    obtain ⟨h1, h2⟩ := sq_le_two_pow s
    have e1 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    have e2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    have e3 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    constructor <;> omega

/-- A block has `O(2 ^ j)` steps. -/
theorem blockLen_le (j : ℕ) : blockLen j ≤ 13761 * 2 ^ j := by
  obtain ⟨h1, h2⟩ := sq_le_two_pow j
  have h3 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h4 : setupLen j = 8 * (j * j) + 36 * j + 40 := by
    unfold setupLen iterLen bitsOf; ring
  have h5 : j < 2 ^ j := Nat.lt_two_pow_self
  unfold blockLen setupAt idleLen wakeLen floodLen
  omega

theorem tb_le : ∀ j, tb j ≤ 13761 * 2 ^ j
  | 0 => Nat.zero_le _
  | j + 1 => by
    have h1 := tb_le j
    have h2 := blockLen_le j
    have h3 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    show tb j + blockLen j ≤ _
    omega

namespace LRun

variable {n k : ℕ} (R : LRun n k)

/-- **One leader**: from some round `O(n)` on exactly one agent, always the same, has the flag. -/
theorem elect (hn : 1 ≤ n) : ∃ z : Fin k, ∃ T ≤ 440352 * n, ∀ t, T ≤ t → ∀ i,
    ((R.rc t i).lead = true ↔ i = z) := by
  have hk := R.hkn
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨z, hz⟩ := Finite.exists_max R.lab
  -- it is enough that all have heard the largest label
  have reduce : ∀ N, 1 ≤ N → (∀ τ, N ≤ τ → ∀ i, R.lab z ≤ (R.toMRun.S τ i).mx) → ∀ t, 8 * N ≤ t →
      ∀ i, ((R.rc t i).lead = true ↔ i = z) := by
    intro N hN h t ht i
    have key : ∀ τ, N ≤ τ → ((R.S τ i).lead = true ↔ i = z) := by
      intro τ hτ
      obtain ⟨τ, rfl⟩ : ∃ σ, τ = σ + 1 := ⟨τ - 1, by omega⟩
      have h1 := MRun.lead_succ (R := R.toMRun) τ i
      have h2 : (R.toMRun.S (τ + 1) i).mx = R.lab z :=
        le_antisymm (MRun.mx_le (R := R.toMRun) hz _ i) (h _ hτ i)
      rw [h2] at h1
      show (R.toMRun.S (τ + 1) i).lead = true ↔ _
      rw [h1, decide_eq_true_iff]
      exact ⟨fun e => (R.hlab e).symm, fun e => by rw [e]; rfl⟩
    rcases R.lead_eq t i with e | e
    · rw [e]; exact key _ (by omega)
    · rw [e]; exact key _ (by omega)
  by_cases h2 : 2 ≤ n
  · have hzn : n ≤ R.lab z + 1 := by
      have := Fintype.card_le_of_injective (fun i : Fin k => (⟨R.lab i, by
        have := hz i; omega⟩ : Fin (R.lab z + 1))) fun i j h => R.hlab (congrArg Fin.val h)
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨hom, hinj, hP⟩ := R.homes
    let H : Home R.toMRun := ⟨hom, hinj, 6752 * n + 6752, hP⟩
    have h3 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    have h4 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have h5 : 2 ^ (Nat.log2 n + 1) = 2 * 2 ^ Nat.log2 n := by ring
    have h6 := tb_le (Nat.log2 n + 1 + 1)
    have h7 : 2 ^ (Nat.log2 n + 1 + 1) = 4 * 2 ^ Nat.log2 n := by ring
    generalize Nat.log2 n + 1 = J at h4 h5 h6 h7
    have hT : H.T0 ≤ tb J + idleLen J := by
      show 6752 * n + 6752 ≤ tb J + 13504 * 2 ^ J
      omega
    have hb : idleLen J < blockLen J := by unfold blockLen setupAt; omega
    have hzw : (R.toMRun.S (tb J + idleLen J) z).stop = false :=
      MRun.big_awake (J := J) (by show 2 ^ J ≤ 4 * (R.lab z + 1); omega) _
        (by rw [clockAt_tb J _ hb])
    have C : Crit H J := ⟨h2, h4.le, hT, fun T a b v => H.all_awake h4.le hT hzw a b v⟩
    refine ⟨z, 8 * (tb J + blockLen J), ?_, reduce _ (by have := blockLen_pos J; omega)
      fun τ hτ i => C.elected z hτ i⟩
    have : tb (J + 1) = tb J + blockLen J := rfl
    omega
  · refine ⟨z, 8 * 1, by omega, reduce 1 le_rfl fun τ hτ i => ?_⟩
    obtain ⟨τ, rfl⟩ : ∃ σ, τ = σ + 1 := ⟨τ - 1, by omega⟩
    have : i = z := Fin.ext (by have := i.isLt; have := z.isLt; omega)
    rw [this]
    exact MRun.lab_le_mx (R := R.toMRun) τ z

end LRun

/-! ## Bounded fields -/

/-- The bound of all fields but the register of `slRule`. -/
def bnd (n : ℕ) : ℕ := 55044 * (n + n ^ 2 + 1)

theorem bnd_eq (n : ℕ) : bnd n = 55044 * (n + n ^ 2 + 1) := rfl

attribute [local irreducible] bnd MobilityMatters.Survey.Dispersion.SyncLinearDesign.core
  MobilityMatters.Survey.Dispersion.SyncLinearDesign.encode

theorem le_bnd {n x : ℕ} (h : x ≤ 55044 * (n + n ^ 2 + 1)) : x ≤ bnd n := h.trans (bnd_eq n).ge

/-- **Bounded fields** for labels below `n + n²`. -/
structure Bd (n : ℕ) (o : St) : Prop where
  mx : o.mx ≤ n + n ^ 2
  j : 2 ^ o.j ≤ 4 * (n + n ^ 2 + 1)
  T : o.T ≤ bnd n
  r : o.r ≤ 7
  hd : o.hd ≤ bnd n
  c : o.c ≤ bnd n
  got : o.got ≤ bnd n
  sibP : o.sibP ≤ bnd n
  sibD : o.sibD ≤ bnd n
  lvP : o.lvP ≤ bnd n
  lvD : o.lvD ≤ bnd n
  len : o.path.length + o.back.length ≤ 3
  path : ∀ p ∈ o.path, p ≤ bnd n
  back : ∀ p ∈ o.back, p ≤ bnd n

theorem Bd.empty (n : ℕ) : Bd n {} := by
  constructor <;> simp
  omega

theorem cv_le : ∀ f c d, cv f c d ≤ 2 * f + 1
  | 0, c, d => by unfold cv; omega
  | f + 1, c, d => by
    have := cv_le f (c / 2) (d / 2)
    unfold cv
    split_ifs <;> omega

section bd

variable {n lab : ℕ} {o : St} {co : Multiset (ℕ × St)}

theorem headD_le {l : List ℕ} {B : ℕ} (h : ∀ p ∈ l, p ≤ B) : l.headD 0 ≤ B := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l => exact h a (by simp)

theorem tick_bd (h : Bd n o) : Bd n (tick o) := by
  unfold tick
  split_ifs with h1 h2
  · refine { h with T := ?_ }
    have h3 := blockLen_le o.j
    have h4 := h.j
    refine le_bnd (show o.T + 1 ≤ _ from ?_)
    omega
  · refine { h with j := ?_, T := Nat.zero_le _ }
    have := h.mx
    show 2 ^ (o.j + 1) ≤ _
    omega
  · exact { h with }

theorem act_bd (hl : lab < n + n ^ 2) (h : Bd n o) (hco : ∀ x ∈ co, Bd n x.2) :
    Bd n (act lab o co) := by
  have hf : ∀ (p : ℕ × St → Prop) [DecidablePred p] (g : ℕ × St → ℕ),
      (∀ x ∈ co, g x ≤ bnd n) → top (co.filter p) g ≤ bnd n :=
    fun p _ g hg => top_le fun x hx => hg x (Multiset.mem_of_mem_filter hx)
  have hj : o.j < 2 ^ o.j := Nat.lt_two_pow_self
  have hj2 := h.j
  unfold act
  split
  · refine { h with c := ?_ }
    refine le_bnd (show lab ≤ _ from ?_)
    omega
  · unfold allStep
    split_ifs
    · exact { h with sibP := Nat.zero_le _, sibD := Nat.zero_le _, lvP := Nat.zero_le _,
                     lvD := Nat.zero_le _ }
    · exact { h with
        got := hf _ _ fun x hx => (hco x hx).c
        sibP := hf _ _ fun x hx => headD_le (hco x hx).back
        sibD := hf _ _ fun x hx => (hco x hx).hd
        lvP := Nat.zero_le _
        lvD := Nat.zero_le _ }
  · unfold sweepStep
    split_ifs
    · exact h
    · exact { h with
        lvP := top_le fun x hx => headD_le (hco x hx).back
        lvD := top_le fun x hx => (hco x hx).hd }
    · exact { h with got := top_le fun x hx => (hco x hx).c }
  · refine { h with c := (cv_le _ _ _).trans ?_ }
    refine le_bnd ?_
    unfold bitsOf
    omega
  · exact h

theorem look_bd (hl : lab < n + n ^ 2) (h : Bd n o) (hco : ∀ x ∈ co, Bd n x.2) :
    Bd n (lookStep lab o co) := by
  have hm : newMx lab o co ≤ n + n ^ 2 :=
    max_le (max_le h.mx hl.le) (top_le fun x hx => (hco x hx).mx)
  have h' : Bd n { o with mx := newMx lab o co, lead := decide (newMx lab o co = lab) } :=
    { h with mx := hm }
  cases hs : o.stop
  · rw [look_awake hs]
    exact tick_bd (act_bd hl h' hco)
  · by_cases ha : (awake co).card = 0
    · rw [look_sleep hs ha]; exact h'
    · rw [look_wake hs ha]
      have hc : ∀ x ∈ awake co, Bd n x.2 := fun x hx => hco x (Multiset.mem_of_mem_filter hx)
      refine tick_bd { h' with j := ?_, T := top_le fun x hx => (hc x hx).T }
      have hx := sup_mem ((awake co).map (·.2.j)) (by simpa using ha)
      obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 hx
      show 2 ^ ((awake co).map (·.2.j)).sup ≤ _
      rw [← e]
      exact (hc x hx).j

theorem plan_bd (h : Bd n o) : ∀ p ∈ plan lab o, p ≤ bnd n := by
  have hT := h.T
  have hw : ∀ s d, s ≤ o.T → s % d ≤ bnd n := fun s d hs => (Nat.mod_le s d).trans (hs.trans hT)
  unfold plan
  split_ifs
  · simp
  · split
    · rename_i s hp
      intro p hp'
      rw [List.mem_singleton.1 hp']
      refine hw _ _ ?_
      unfold phase iterPhase at hp
      dsimp only at hp
      split_ifs at hp
      cases hp
      omega
    · intro p hp'
      rw [List.mem_singleton.1 hp']; exact Nat.zero_le _
    · split_ifs
      · intro p hp'
        rw [List.mem_singleton.1 hp']; exact Nat.zero_le _
      · simp
    · rename_i s col job hp
      have hs : s ≤ o.T := by
        unfold phase iterPhase at hp
        dsimp only at hp
        split_ifs at hp
        cases hp
        omega
      have h1 := h.sibP
      have h2 := h.lvP
      split_ifs
      · rcases job with _ | _ | _ | _ | _ <;> simp only [jobPlan] <;> (try split_ifs) <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, IsEmpty.forall_iff, implies_true,
            forall_eq_or_imp, forall_eq, Nat.zero_le, true_and, h1, h2, hw _ _ hs]
      · simp
    · simp

variable {deg : ℕ} {rv : ℕ → ℕ}

theorem outStep_bd (hrv : ∀ p < deg, rv p ≤ bnd n) (h : Bd n o) : Bd n (outStep deg rv o).1 := by
  have hl := h.len
  have hp := h.path
  unfold outStep
  split
  · exact h
  · rename_i p ps e
    rw [e] at hl hp
    split_ifs with hpd
    · exact { h with
        len := by simp only [List.length_cons] at hl ⊢; omega
        path := fun x hx => hp x (List.mem_cons_of_mem _ hx)
        back := fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hrv _ hpd
          · exact h.back x hx }
    · exact { h with
        len := by simp only [List.length_cons, List.length_nil] at hl ⊢; omega
        path := by simp }

theorem backStep_bd (h : Bd n o) : Bd n (backStep o).1 := by
  have hl := h.len
  have hp := h.back
  unfold backStep
  split
  · exact h
  · rename_i p ps e
    rw [e] at hl hp
    exact { h with
      len := by simp only [List.length_cons] at hl ⊢; omega
      back := fun x hx => hp x (List.mem_cons_of_mem _ hx) }

theorem setOut_bd (hd : deg ≤ bnd n) (h : Bd n o) : Bd n (setOut deg lab o) := by
  have h' : Bd n { o with hd := deg } := { h with hd := hd }
  exact { h' with
    len := plan_length lab { o with hd := deg }
    path := plan_bd h'
    back := fun p hp => by cases hp }

theorem dispStep_bd (h : Bd n o) : Bd n (dispStep deg rv lab o co).1 := by
  unfold dispStep
  exact { h with }

/-- **The rule keeps the fields bounded.** -/
theorem rule_bd (hl : lab < n + n ^ 2) (hd : deg ≤ n) (hrv : ∀ p < deg, rv p ≤ n) (h : Bd n o)
    (hco : ∀ x ∈ co, Bd n x.2) : Bd n (rule deg rv (lab, o) co).1 := by
  have hnb : n ≤ bnd n := by rw [bnd_eq]; omega
  have hrv' : ∀ p < deg, rv p ≤ bnd n := fun p hp => (hrv p hp).trans hnb
  have key : Bd n (body deg rv lab o co).1 := by
    unfold body
    by_cases h0 : o.r = 0
    · rw [ite_eq_left h0]; exact dispStep_bd h
    rw [ite_eq_right h0]
    by_cases h1 : o.r = 1
    · rw [ite_eq_left h1]; exact outStep_bd hrv' (setOut_bd (hd.trans hnb) h)
    rw [ite_eq_right h1]
    by_cases h3 : o.r ≤ 3
    · rw [ite_eq_left h3]; exact outStep_bd hrv' h
    rw [ite_eq_right h3]
    by_cases h4 : o.r = 4
    · rw [ite_eq_left h4]; exact look_bd hl h hco
    · rw [ite_eq_right h4]; exact backStep_bd h
  refine { key with r := ?_ }
  show (o.r + 1) % 8 ≤ 7
  omega

end bd

/-- `n < 2 ^ (log₂ n + 1)`, squared. -/
theorem sq_lt_pow (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (2 * Nat.log2 n + 2) := by
  have h : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  calc (n + 1) ^ 2 ≤ (2 ^ (Nat.log2 n + 1)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- The code of a record with bounded fields. -/
theorem size_enc {n : ℕ} {o : St} (h : Bd n o)
    (hd : Nat.size o.dr ≤ 1792 * Nat.log2 (n + n ^ 2 + n) + 1792) :
    Nat.size (enc o) ≤ 172032 * Nat.log2 n + 172032 := by
  have hq := sq_lt_pow n
  have e : (n + 1) ^ 2 = n + n ^ 2 + n + 1 := by ring
  have h1 : Nat.log2 (n + n ^ 2 + n) ≤ 2 * Nat.log2 n + 2 := by
    by_cases h0 : n + n ^ 2 + n = 0
    · rw [h0, Nat.log2_zero]; exact Nat.zero_le _
    · exact ((Nat.log2_lt h0).2 (by omega)).le
  have h2 : Nat.size (bnd n + 2) ≤ 2 * Nat.log2 n + 18 := by
    apply Nat.size_le.2
    have : 2 ^ (2 * Nat.log2 n + 18) = 65536 * 2 ^ (2 * Nat.log2 n + 2) := by
      rw [show 2 * Nat.log2 n + 18 = (2 * Nat.log2 n + 2) + 16 by ring, pow_add]; ring
    rw [bnd_eq]
    omega
  have small : ∀ x, x ≤ bnd n → Nat.size x ≤ 3584 * Nat.log2 n + 5376 := fun x hx =>
    (Nat.size_le_size (show x ≤ bnd n + 2 by omega)).trans (by omega)
  have list : ∀ l : List ℕ, l.length ≤ 3 → (∀ p ∈ l, p ≤ bnd n) →
      Nat.size (lEnc l) ≤ 3584 * Nat.log2 n + 5376 := by
    intro l hl hp
    refine (size_lEnc_le l (bnd n) hp).trans ?_
    have := Nat.mul_le_mul (show l.length + 1 ≤ 4 by omega)
      (Nat.add_le_add_right h2 1)
    omega
  have bool : ∀ b : Bool, b2n b ≤ bnd n := fun b => by
    rw [bnd_eq]; cases b <;> simp only [b2n, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hj : o.j ≤ bnd n := by
    have h3 : o.j < 2 ^ o.j := Nat.lt_two_pow_self
    have := h.j
    rw [bnd_eq]; omega
  have hmx : o.mx ≤ bnd n := h.mx.trans (by rw [bnd_eq]; omega)
  have hr : o.r ≤ bnd n := h.r.trans (by rw [bnd_eq]; omega)
  have hlen := h.len
  have key := size_encT_le 5 (flds o ++ List.replicate 15 0) (3584 * Nat.log2 n + 5376) (by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · simp only [flds, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · omega
      · exact small _ (bool _)
      · exact small _ hj
      · exact small _ h.T
      · exact small _ hr
      · exact list _ (by omega) h.path
      · exact list _ (by omega) h.back
      · exact small _ h.hd
      · exact small _ hmx
      · exact small _ (bool _)
      · exact small _ h.c
      · exact small _ h.got
      · exact small _ (bool _)
      · exact small _ h.sibP
      · exact small _ h.sibD
      · exact small _ h.lvP
      · exact small _ h.lvD
    · rw [List.eq_of_mem_replicate hx]
      exact small 0 (Nat.zero_le _))
  refine key.trans ?_
  rw [show 2 ^ 5 = 32 from by norm_num]
  omega

namespace LRun

variable {n k : ℕ} (R : LRun n k)

/-- **Bounded fields in every round.** -/
theorem bd : ∀ t i, Bd n (R.rc t i)
  | 0, i => by rw [R.hinit i]; exact Bd.empty n
  | t + 1, i => by
    rw [R.hrc t i]
    refine rule_bd (R.hlabn i) (R.G.deg_le _)
      (fun p hp => ((R.G.rv_lt _ p hp).trans_le (R.G.deg_le _)).le) (bd t i) ?_
    intro x hx
    obtain ⟨a, -, rfl⟩ := mem_obs.1 hx
    exact bd t a

/-- The register of `slRule` in a round is that at the beginning or at the end of its step. -/
theorem dr_eq (t : ℕ) (i : Fin k) :
    (R.rc t i).dr = (R.S (t / 8) i).dr ∨ (R.rc t i).dr = (R.S (t / 8 + 1) i).dr := by
  have h := R.ready (t / 8)
  have ht : t = 8 * (t / 8) + t % 8 := (Nat.div_add_mod t 8).symm
  have h8 : t % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize t / 8 = τ at h ht ⊢
  generalize t % 8 = m at ht h8
  subst ht
  have hd : (R.S (τ + 1) i).dr = R.d τ i := by
    rw [(block h i).1]
    exact (lookStep_keep _ _ _).2.2.1
  by_cases h0 : m = 0
  · subst h0; exact Or.inl rfl
  right
  rw [hd]
  by_cases h1 : m = 1
  · subst h1; rfl
  by_cases h4 : m ≤ 4
  · obtain ⟨ps, bk, b1, -⟩ := out h i (m - 1) (by omega) (by omega)
    rw [show 8 * τ + 1 + (m - 1) = 8 * τ + m by omega] at b1
    rw [b1]; rfl
  · obtain ⟨bk, b1, -⟩ := back h i (m - 5) (by omega)
    rw [show 8 * τ + 5 + (m - 5) = 8 * τ + m by omega] at b1
    rw [b1]
    exact (lookStep_keep _ _ _).2.2.1

/-- **Every register has `O(log n)` bits**, in every round. -/
theorem reg_le (t : ℕ) (i : Fin k) :
    Nat.size (enc (R.rc t i)) ≤ 172032 * Nat.log2 n + 172032 := by
  refine size_enc (R.bd t i) ?_
  rcases R.dr_eq t i with e | e <;> rw [e] <;> exact R.dr_size _ i

end LRun

end MobilityMatters.Survey.LeaderElectionAgents.Linear
