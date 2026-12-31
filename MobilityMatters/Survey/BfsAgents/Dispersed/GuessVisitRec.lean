module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessBridge

@[expose] public section

/-!
# bfs-agents / dispersed: record sizes of gvProg (GuessVisitRec.lean, gv_rec) (subtask of hub task 3073)

Proves `GvRec`: every record of `gvProg` up to macro round `B / 2` has `O(log n + L + log B)` bits.

| source | Lean name | status |
|---|---|---|
| state size, §4.3 | `gv_rec` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The field bounds of a state: guess and budget at most `L`, `B`, every other field (and the
codes of the optional ports and weights) at most `M` (`M + 1`). -/
def gvBnd (L B M : ℕ) (x : GvState) : Prop :=
  x.L ≤ L ∧ x.B ≤ B ∧ x.clk ≤ M ∧ optCode x.par ≤ M + 1 ∧ x.fid ≤ M ∧ x.fst ≤ M ∧ x.dep ≤ M ∧
  wtCode x.lbest ≤ M + 1 ∧ x.lport ≤ M ∧ wtCode x.aw ≤ M + 1 ∧ wtCode x.aport ≤ M + 1 ∧
  x.cnt ≤ M ∧ x.sdeg ≤ M ∧ x.mdeg ≤ M ∧ x.mlab ≤ M ∧ x.dec ≤ M ∧ x.dw ≤ M ∧ x.dst ≤ M

/-- The observations are bounded: arrival codes at most `M + 1`, states bounded. -/
def gvObsOk (L B M : ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) : Prop :=
  ∀ o ∈ obs, optCode o.2.2 ≤ M + 1 ∧ gvBnd L B M (gvView o.2.1)

/-- A good record: bounded view, and either the start record or the code of its view. -/
def gvRecOk (L B M r : ℕ) : Prop :=
  gvBnd L B M (gvView r) ∧ (r = encGuess L B ∨ r = gvCode (gvView r))

/-- The base of the bound. -/
def gvBase (L B n : ℕ) : ℕ := 2 ^ L * 2 ^ L + 2 ^ L + B * B + B + L + n

/-- The code of the top element `⊤` of `WithTop ℕ` (an absent weight) is `0`; used to bound the weight fields of `gvBnd`. -/
theorem gvr_wt_top : wtCode ⊤ = 0 := by simp [wtCode]

/-- The code of a finite weight `some a` is `a + 1`, so finite weights are shifted above the code `0` of `⊤`. -/
theorem gvr_wt_some (a : ℕ) : wtCode (WithTop.some a) = a + 1 := by
  unfold wtCode
  split
  · exact absurd ‹_› WithTop.coe_ne_top
  · rfl

/-- Coercion form of `gvr_wt_some`: the code of `(a : WithTop ℕ)` is `a + 1`; convenient for `simp` after stages that build weights from naturals. -/
theorem gvr_wt_coe (a : ℕ) : wtCode (a : WithTop ℕ) = a + 1 := gvr_wt_some a

/-- The code of an absent optional port `none` is `0` (by definition); used when the stage lemmas reset a port field. -/
theorem gvr_opt_none : optCode none = 0 := rfl

/-- The code of an optional port `some q` is `q + 1` (by definition); used with `gvr_opt_none` to bound the parent-port field in `gvr_S6`. -/
theorem gvr_opt_some (q : ℕ) : optCode (some q) = q + 1 := rfl

/-- If the code of `a : WithTop ℕ` is at most `K + 1`, then its defaulted value `WithTop.untopD 0 a` is at most `K`: the top case has code `0` and default `0`, and a finite value `a` has code `a + 1`. -/
theorem gvr_untop {a : WithTop ℕ} {K : ℕ} (h : wtCode a ≤ K + 1) : WithTop.untopD 0 a ≤ K := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a => rw [gvr_wt_some] at h; show a ≤ K; omega

/-- The code of the meet `a ⊓ b` of two weights is at most `K` when both `wtCode a` and `wtCode b` are at most `K`, since the meet is one of the two weights. -/
theorem gvr_wt_min {a b : WithTop ℕ} {K : ℕ} (ha : wtCode a ≤ K) (hb : wtCode b ≤ K) :
    wtCode (a ⊓ b) ≤ K := by
  rcases le_total a b with h | h
  · rw [inf_of_le_left h]; exact ha
  · rw [inf_of_le_right h]; exact hb

/-- The code of the infimum `s.inf` of a multiset of weights is at most `K` when every element `y` of `s` satisfies `wtCode y ≤ K`; the empty infimum is `⊤`, whose code is `0`. -/
theorem gvr_wt_inf {s : Multiset (WithTop ℕ)} {K : ℕ} (h : ∀ y ∈ s, wtCode y ≤ K) :
    wtCode s.inf ≤ K := by
  induction s using Multiset.induction_on with
  | empty => simp [gvr_wt_top]
  | cons a s ih =>
    rw [Multiset.inf_cons]
    exact gvr_wt_min (h a (by simp)) (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

/-- The weight obtained from an optional port `q` by `q.elim ⊤ fun q => (q : WithTop ℕ)` has code `optCode q`: `none` gives `⊤` with code `0`, and `some q` gives the finite weight `q` with code `q + 1`. -/
theorem gvr_wt_elim (q : Option ℕ) : wtCode (q.elim ⊤ fun q => (q : WithTop ℕ)) = optCode q := by
  cases q
  · exact gvr_wt_top
  · exact gvr_wt_some _

/-- If `a` and `b` are both below `2 ^ t`, then their Cantor pairing `Nat.pair a b` is below `2 ^ (2 * t)`, since it is below `(max a b + 1) ^ 2` and `max a b + 1 ≤ 2 ^ t`. -/
theorem gvr_pair_lt {a b t : ℕ} (ha : a < 2 ^ t) (hb : b < 2 ^ t) : Nat.pair a b < 2 ^ (2 * t) := by
  have h1 := Nat.pair_lt_max_add_one_sq a b
  have hm : max a b + 1 ≤ 2 ^ t := by omega
  calc Nat.pair a b < (max a b + 1) ^ 2 := h1
    _ ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left hm 2
    _ = 2 ^ (2 * t) := by rw [← pow_mul, mul_comm]

/-- A bound `a < 2 ^ s` lifts to `a < 2 ^ t` when `s ≤ t`, by monotonicity of `2 ^ ·`. -/
theorem gvr_lift {a s t : ℕ} (h : a < 2 ^ s) (hst : s ≤ t) : a < 2 ^ t :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hst)

/-- If `a`, `b`, `c` and `d` are all below `2 ^ t`, then `p4 a b c d` is below `2 ^ (2 * (2 * t))`, by pairing the first two and the last two with `gvr_pair_lt` and pairing the results. -/
theorem gvr_p4 {a b c d t : ℕ} (ha : a < 2 ^ t) (hb : b < 2 ^ t) (hc : c < 2 ^ t)
    (hd : d < 2 ^ t) : p4 a b c d < 2 ^ (2 * (2 * t)) :=
  gvr_pair_lt (gvr_pair_lt ha hb) (gvr_pair_lt hc hd)

/-- If `l` and `a` are both below `2 ^ L'`, with `L' ≤ L` and `2 ^ L * 2 ^ L ≤ M`, then `Nat.pair (min l a) (max l a) ≤ M`: both components are below `2 ^ L`, so the pairing is below `(max (min l a) (max l a) + 1) ^ 2 ≤ 2 ^ L * 2 ^ L ≤ M`. -/
theorem gvr_wpair {L' L l a M : ℕ} (hl : l < 2 ^ L') (ha : a < 2 ^ L') (hLL : L' ≤ L)
    (hW : 2 ^ L * 2 ^ L ≤ M) : Nat.pair (min l a) (max l a) ≤ M := by
  have h2 : 2 ^ L' ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hLL
  have h1 := Nat.pair_lt_max_add_one_sq (min l a) (max l a)
  have hm : max (min l a) (max l a) + 1 ≤ 2 ^ L := by omega
  have h3 : (max (min l a) (max l a) + 1) ^ 2 ≤ 2 ^ L * 2 ^ L := by
    rw [sq]; exact Nat.mul_le_mul hm hm
  omega

/-- For a state `x` satisfying `gvBnd L B M x`, with `L ≤ M`, `B ≤ M` and `M + 2 ≤ 2 ^ T`, the code `gvCode x` is below `2 ^ (2 * (2 * (2 * (2 * (2 * (2 * T))))))`: every field or field code occurring in `gvCode` is at most `M + 1`, hence below `2 ^ T`, and the six `p4` groups are paired up with `gvr_pair_lt`. -/
theorem gvr_code_lt {L B M T : ℕ} {x : GvState} (hx : gvBnd L B M x) (hLM : L ≤ M) (hBM : B ≤ M)
    (hT : M + 2 ≤ 2 ^ T) : gvCode x < 2 ^ (2 * (2 * (2 * (2 * (2 * (2 * T)))))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hx
  have e : ∀ v, v ≤ M + 1 → v < 2 ^ T := fun v hv => by omega
  have hb : ∀ b : Bool, bCode b ≤ M + 1 := fun b => by cases b <;> simp [bCode]
  unfold gvCode
  have g1 : p4 x.L x.B x.clk (optCode x.par) < 2 ^ (2 * (2 * T)) :=
    gvr_p4 (e _ (by omega)) (e _ (by omega)) (e _ (by omega)) (e _ h4)
  have g2 : p4 x.fid x.fst x.dep (wtCode x.lbest) < 2 ^ (2 * (2 * T)) :=
    gvr_p4 (e _ (by omega)) (e _ (by omega)) (e _ (by omega)) (e _ h8)
  have g3 : p4 x.lport (bCode x.lopen) (wtCode x.aw) (wtCode x.aport) < 2 ^ (2 * (2 * T)) :=
    gvr_p4 (e _ (by omega)) (e _ (hb _)) (e _ h10) (e _ h11)
  have g4 : p4 (bCode x.aopen) (bCode x.done) x.cnt x.sdeg < 2 ^ (2 * (2 * T)) :=
    gvr_p4 (e _ (hb _)) (e _ (hb _)) (e _ (by omega)) (e _ (by omega))
  have g5 : p4 x.mdeg x.mlab x.dec x.dw < 2 ^ (2 * (2 * T)) :=
    gvr_p4 (e _ (by omega)) (e _ (by omega)) (e _ (by omega)) (e _ (by omega))
  have g6 : p4 x.dst (bCode x.mtl) (bCode x.ok) 0 < 2 ^ (2 * (2 * T)) :=
    gvr_p4 (e _ (by omega)) (e _ (hb _)) (e _ (hb _)) (e _ (by omega))
  have y1 := gvr_lift (gvr_pair_lt g1 g2) (show 2 * (2 * (2 * T)) ≤ 2 * (2 * (2 * (2 * T))) by omega)
  have y2 := gvr_pair_lt (gvr_pair_lt g3 g4) (gvr_pair_lt g5 g6)
  have y := gvr_pair_lt y1 y2
  have z : (0 : ℕ) < 2 ^ (2 * (2 * (2 * (2 * (2 * T))))) := by positivity
  exact gvr_pair_lt z y

/-- The bound `gvBnd L B M x` is monotone in the bound `M`: if `M ≤ M'`, then `gvBnd L B M' x` holds for the same `L`, `B` and `x`. -/
theorem gvr_mono {L B M M' : ℕ} {x : GvState} (h : gvBnd L B M x) (hM : M ≤ M') :
    gvBnd L B M' x := by
  simp only [gvBnd] at *; omega

/-- Replacing the clock field of a state `y` satisfying `gvBnd L B K y` by a value `c ≤ K` preserves the bound: `gvBnd L B K { y with clk := c }` holds, since only the `clk ≤ K` clause changes. -/
theorem gvr_clk {L B K c : ℕ} {y : GvState} (h : gvBnd L B K y) (hc : c ≤ K) :
    gvBnd L B K { y with clk := c } := by
  simp only [gvBnd] at *; omega

/-- The initial state `gvInit L B` satisfies `gvBnd L B M` for every `M`: its guess and budget fields are `L` and `B`, and its remaining fields are `0`, `none` or `⊤`. -/
theorem gvr_init {L B M : ℕ} : gvBnd L B M (gvInit L B) := by
  simp [gvBnd, gvInit, gvr_wt_top, optCode]

theorem gvr_host {L' L B M : ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)} {h : ℕ × GvState}
    (hobs : gvObsOk L B M obs) (hh : gvHostSt L' obs = some h) : gvBnd L B M h.2 := by
  unfold gvHostSt at hh
  cases hg : gvHost obs with
  | none => rw [hg] at hh; cases hh
  | some g =>
    rw [hg] at hh
    dsimp only [Option.bind] at hh
    split at hh
    · cases hh
      unfold gvHost at hg
      have hm := List.mem_of_mem_head? hg
      rw [Multiset.mem_toList, Multiset.mem_map] at hm
      obtain ⟨o, ho, rfl⟩ := hm
      exact (hobs o (Multiset.mem_of_mem_filter ho)).2
    · cases hh

theorem gvr_kids {L' L B M st : ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (hobs : gvObsOk L B M obs) :
    ∀ k ∈ gvKids L' st obs, wtCode k.1 ≤ M + 1 ∧ gvBnd L B M k.2 := by
  intro k hk
  unfold gvKids at hk
  simp only [Multiset.mem_filter, Multiset.mem_map] at hk
  obtain ⟨⟨o, ⟨ho, _⟩, rfl⟩, _⟩ := hk
  have := hobs o ho
  exact ⟨by rw [gvr_wt_elim]; exact this.1, this.2⟩

theorem gvr_S1 {L B M d l st : ℕ} {x : GvState} {me : Option ℕ}
    {obs : Multiset (ℕ × ℕ × Option ℕ)} (hx : gvBnd L B M x) (hl : l ≤ M) (hst : st ≤ M + 1)
    (hobs : gvObsOk L B M obs) : gvBnd L B (M + 1) (gvS1 d l x st me obs) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hx
  unfold gvS1
  dsimp only
  repeat' split
  all_goals
    try (have hh := gvr_host hobs ‹gvHostSt x.L obs = some _›; simp only [gvBnd] at hh)
    simp only [gvBnd, gvr_wt_top]
    omega

theorem gvr_S2 {L B M d l st p : ℕ} {x : GvState} {me : Option ℕ}
    {obs : Multiset (ℕ × ℕ × Option ℕ)} (hx : gvBnd L B M x) (hlx : l < 2 ^ x.L)
    (hp : p ≤ M) (hW : 2 ^ L * 2 ^ L ≤ M) :
    gvBnd L B (M + 1) (gvS2 d l x st p me obs) := by
  have hLL := hx.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hx
  unfold gvS2
  dsimp only
  repeat' split
  all_goals
    try (have hw := gvr_wpair hlx ‹Prod.fst _ < 2 ^ x.L› hLL hW)
    simp only [gvBnd, gvr_wt_coe]
    omega

theorem gvr_S3 {L B M d l : ℕ} {x : GvState} {kids : Multiset (WithTop ℕ × GvState)}
    (hx : gvBnd L B M x) (hl : l ≤ M) (hd : d ≤ M) (hB : B ≤ M) (hBB : B * B ≤ M)
    (hk : ∀ k ∈ kids, wtCode k.1 ≤ M + 1 ∧ gvBnd L B M k.2) :
    gvBnd L B (M + 1) (gvS3 d l x kids) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hx
  unfold gvS3
  split
  · rename_i hall
    have haw : wtCode ((kids.map fun k => k.2.aw).inf ⊓ x.lbest) ≤ M + 1 + 1 :=
      gvr_wt_min (gvr_wt_inf (by
        intro y hy
        obtain ⟨k, hk', rfl⟩ := Multiset.mem_map.1 hy
        have := (hk k hk').2
        simp only [gvBnd] at this
        omega)) (by omega)
    dsimp only [gvBnd]
    refine ⟨h1, h2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, haw,
      ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega⟩
    · split_ifs
      · simp [gvr_wt_top]
      · apply gvr_wt_inf
        intro y hy
        simp only [Multiset.mem_map, Multiset.mem_filter] at hy
        obtain ⟨k, ⟨hk', _⟩, rfl⟩ := hy
        have := (hk k hk').1
        omega
    · exact le_trans (min_le_left _ _) (by omega)
    · exact le_trans (min_le_left _ _) (le_trans (Nat.mul_le_mul h2 h2) (by omega))
    · refine max_le (by omega) (Multiset.sup_le.2 ?_)
      intro b hb
      obtain ⟨k, hk', rfl⟩ := Multiset.mem_map.1 hb
      have := (hk k hk').2
      simp only [gvBnd] at this
      omega
    · refine max_le (by omega) (Multiset.sup_le.2 ?_)
      intro b hb
      obtain ⟨k, hk', rfl⟩ := Multiset.mem_map.1 hb
      have := (hk k hk').2
      simp only [gvBnd] at this
      omega
  · simp only [gvBnd]
    omega

theorem gvr_S4 {L B M st : ℕ} {x : GvState} {me : Option ℕ}
    {obs : Multiset (ℕ × ℕ × Option ℕ)} (hx : gvBnd L B M x) (_hst : st ≤ M + 1)
    (hobs : gvObsOk L B M obs) : gvBnd L B (M + 1) (gvS4 x st me obs) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hx
  have hu := gvr_untop h10
  unfold gvS4
  repeat' split
  all_goals
    try (have hh := gvr_host hobs ‹gvHostSt x.L obs = some _›; simp only [gvBnd] at hh)
    simp only [gvBnd]
    omega

theorem gvr_S5 {L B M st : ℕ} {x : GvState} {me : Option ℕ}
    {obs : Multiset (ℕ × ℕ × Option ℕ)} (hx : gvBnd L B M x) :
    gvBnd L B (M + 1) (gvS5 x st me obs) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hx
  unfold gvS5
  repeat' split
  all_goals
    simp only [gvBnd]
    omega

theorem gvr_S6 {L B M l st : ℕ} {x : GvState} (hx : gvBnd L B M x) :
    gvBnd L B (M + 1) (gvS6 l x st) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hx
  have hu := gvr_untop h11
  unfold gvS6
  repeat' split
  all_goals
    simp only [gvBnd, gvr_opt_none, gvr_opt_some]
    omega

theorem gvr_stage {L B M d l : ℕ} {x : GvState} {me : Option ℕ}
    {obs : Multiset (ℕ × ℕ × Option ℕ)} (hx : gvBnd L B M x) (hlx : l < 2 ^ x.L) (hd : d ≤ M)
    (hobs : gvObsOk L B M obs) (hW : 2 ^ L * 2 ^ L ≤ M) (hA : 2 ^ L ≤ M) (hB : B ≤ M) (hBB : B * B ≤ M) :
    gvBnd L B (M + 1) (gvStage d l x me obs) := by
  have hc := hx.2.2.1
  have hl : l ≤ M := by
    have : 2 ^ x.L ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hx.1
    omega
  have hst : x.clk / gvPhi x.B + 1 ≤ M + 1 := by
    have := Nat.div_le_self x.clk (gvPhi x.B); omega
  have hp : (x.clk % gvPhi x.B - gvT x.B) / (2 * x.L) ≤ M :=
    le_trans (Nat.div_le_self _ _) (by have := Nat.mod_le x.clk (gvPhi x.B); omega)
  unfold gvStage
  split_ifs
  all_goals first
    | exact gvr_S1 hx hl hst hobs
    | exact gvr_S2 hx hlx hp hW
    | exact gvr_S3 hx hl hd hB hBB (gvr_kids hobs)
    | exact gvr_S4 hx hst hobs
    | exact gvr_S5 hx
    | exact gvr_S6 hx
    | exact gvr_mono hx (by omega)

theorem gvr_upd {L B M d l s : ℕ} {me : Option ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (hs : gvRecOk L B M s) (hd : d ≤ M) (hobs : gvObsOk L B M obs)
    (hW : 2 ^ L * 2 ^ L ≤ M) (hA : 2 ^ L ≤ M) (hB : B ≤ M) (hBB : B * B ≤ M) :
    gvRecOk L B (M + 1) (gvUpd d l s me obs) := by
  have hc := hs.1.2.2.1
  unfold gvUpd
  split_ifs with h1 h2
  · refine ⟨?_, Or.inr (by rw [gvView_gvCode])⟩
    rw [gvView_gvCode]
    exact gvr_clk (gvr_stage hs.1 h1.1 hd hobs hW hA hB hBB) (by omega)
  · refine ⟨?_, Or.inr (by rw [gvView_gvCode])⟩
    rw [gvView_gvCode]
    exact gvr_clk (gvr_mono hs.1 (by omega)) (by omega)
  · exact ⟨gvr_mono hs.1 (by omega), hs.2⟩

theorem gvr_run (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) :
    ∀ k i, gvRecOk L B (k + gvBase L B w.n) (gvRun w L B k i) := by
  intro k
  induction k with
  | zero =>
    intro i
    show gvRecOk L B _ (encGuess L B)
    exact ⟨by rw [gvView_encGuess B hL]; exact gvr_init, Or.inl rfl⟩
  | succ k ih =>
    intro i
    have e : gvRun w L B (k + 1) i = gvUpd (w.G.degree (w.start i)) (w.labels i)
        (gvRun w L B k i) (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) :=
      rfl
    rw [e, show k + 1 + gvBase L B w.n = (k + gvBase L B w.n) + 1 by omega]
    have hdeg := gb_degree_le_n w (w.start i)
    have hW : 2 ^ L * 2 ^ L ≤ k + gvBase L B w.n := by unfold gvBase; generalize 2 ^ L = A; omega
    have hA : 2 ^ L ≤ k + gvBase L B w.n := by unfold gvBase; generalize 2 ^ L = A; omega
    have hB : B ≤ k + gvBase L B w.n := by unfold gvBase; generalize 2 ^ L = A; omega
    have hBB : B * B ≤ k + gvBase L B w.n := by unfold gvBase; generalize 2 ^ L = A; omega
    have hn : w.n ≤ k + gvBase L B w.n := by unfold gvBase; generalize 2 ^ L = A; omega
    refine gvr_upd (ih i) (by omega) ?_ hW hA hB hBB
    intro o ho
    unfold vObs at ho
    rw [Multiset.mem_map] at ho
    obtain ⟨j, _, rfl⟩ := ho
    exact ⟨by have := gb_arr_le gvProg w (gvRun w L B k) j; dsimp only; omega, (ih j).1⟩

/-- Records of `O(log n + L + log B)` bits. -/
theorem gv_rec : GvRec := by
  refine ⟨400, ?_⟩
  intro w _ L B hL k hk i
  obtain ⟨hb, hr⟩ := gvr_run w L B hL k i
  have hlog : Nat.size w.n ≤ Nat.log2 w.n + 1 := gb_size_le_log2 le_rfl
  rcases hr with h | h
  · rw [h]
    unfold encGuess
    have := gb_size_pair_le L B
    have := gb_size_le_self L
    omega
  · rw [h]
    have hB := Nat.lt_size_self B
    have hn := Nat.lt_size_self w.n
    have hL2 := Nat.lt_two_pow_self (n := L)
    have hkB : k ≤ B := le_trans hk (Nat.div_le_self _ _)
    have ha1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have hb1 : 1 ≤ 2 ^ Nat.size B := Nat.one_le_two_pow
    have hc1 : 1 ≤ 2 ^ Nat.size w.n := Nat.one_le_two_pow
    have hE : 2 ^ (2 * L + 2 * Nat.size B + Nat.size w.n) =
        2 ^ L * 2 ^ L * (2 ^ Nat.size B * 2 ^ Nat.size B) * 2 ^ Nat.size w.n := by
      rw [pow_add, pow_add, two_mul, two_mul, pow_add, pow_add]
    have hT : k + gvBase L B w.n + 2 ≤ 2 ^ (2 * L + 2 * Nat.size B + Nat.size w.n + 4) := by
      rw [pow_add, hE]; unfold gvBase
      generalize 2 ^ L = a at *
      generalize 2 ^ Nat.size B = b at *
      generalize 2 ^ Nat.size w.n = c at *
      have hX : 1 ≤ a * a := Nat.mul_le_mul ha1 ha1
      have hY : 1 ≤ b * b := Nat.mul_le_mul hb1 hb1
      have pX : a * a ≤ a * a * (b * b) * c := by
        simpa using Nat.mul_le_mul (Nat.mul_le_mul (le_refl (a * a)) hY) hc1
      have pY : b * b ≤ a * a * (b * b) * c := by
        simpa using Nat.mul_le_mul (Nat.mul_le_mul hX (le_refl (b * b))) hc1
      have pZ : c ≤ a * a * (b * b) * c := by
        simpa using Nat.mul_le_mul (Nat.mul_le_mul hX hY) (le_refl c)
      have qa : a ≤ a * a := by simpa using Nat.mul_le_mul (le_refl a) ha1
      have qb : b ≤ b * b := by simpa using Nat.mul_le_mul (le_refl b) hb1
      have qB : B * B ≤ b * b := Nat.mul_le_mul hB.le hB.le
      omega
    have hc := gvr_code_lt hb (by unfold gvBase; generalize 2 ^ L = A; omega) (by unfold gvBase; generalize 2 ^ L = A; omega) hT
    have hs : Nat.size (gvCode (gvView (gvRun w L B k i))) ≤
        2 * (2 * (2 * (2 * (2 * (2 * (2 * L + 2 * Nat.size B + Nat.size w.n + 4)))))) :=
      Nat.size_le.mpr hc
    omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
