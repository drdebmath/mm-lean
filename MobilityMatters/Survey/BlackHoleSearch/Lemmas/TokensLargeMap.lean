module

public import MobilityMatters.Survey.BlackHoleSearch.Models.Tokens
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Encodable.Basic

@[expose] public section

/-!
# Black hole search, `tokens`, large graphs: digits, maps, the lone explorer

A lemma file of the family (hub task 6155): it proves no generated row. Digits of a token count owned by one agent each; the port map kept by an agent and its depth-first tour; the protocol of the lone explorer and the run logic of one agent.

The protocol is **not** the one of [Balamohan2016Tokens] Thm 4 (p. 179), whose agents know `m`; it is
our own, with `d + 2` agents (a secretary at the home node and `d + 1` workers). Nothing here says that
`d + 1` agents are insufficient.

| source | Lean name | status |
|---|---|---|
| (own) a protocol with one digit per agent runs unchanged in the token game | `run_tokenize_digits` | PROVED |
| (own) a map with all safe nodes has a covering tour | `coversSafe_of_sz` | PROVED |
| (own) an incomplete map has an unresolved safe port | `exists_unres_safe_edge` | PROVED |
| (own) from a run statement to every fair schedule | `detReaches_to_run` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs

open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-! ## Part 1: Uniform-radix digit layer and `tokenize` simulation -/

/-- Encode a vector of `k` digits (each `< R`) as a base-`R` natural number. -/
def encodeDigits {k : ℕ} (R : ℕ) (f : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, f i * R ^ i.val

/-- Extract digit `i` from a base-`R` natural number. -/
def getDigit (R i n : ℕ) : ℕ := (n / R ^ i) % R

/-- A base-`R` digit vector is strictly below `R ^ k`.

For `f : Fin k → ℕ`, the hypothesis `hf` says every digit satisfies `f i < R`.
The conclusion bounds `encodeDigits R f`, namely `∑ i : Fin k, f i * R ^ i.val`,
by `R ^ k`. No hypothesis on `R` itself is needed: for `k = 0` the sum is empty. -/
lemma sum_lt_pow {k R : ℕ} (f : Fin k → ℕ) (hf : ∀ i, f i < R) :
    ∑ i : Fin k, f i * R ^ i.val < R ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin k, f i.castSucc * R ^ i.val < R ^ k :=
      ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 : f (Fin.last k) + 1 ≤ R := hf (Fin.last k)
    calc ∑ i : Fin k, f i.castSucc * R ^ i.val + f (Fin.last k) * R ^ k
        < R ^ k + f (Fin.last k) * R ^ k := Nat.add_lt_add_right h1 _
      _ = (f (Fin.last k) + 1) * R ^ k := by ring
      _ ≤ R * R ^ k := Nat.mul_le_mul_right _ h2
      _ = R ^ (k + 1) := by rw [pow_succ']

/-- `getDigit` recovers the `i`-th digit of a base-`R` encoding.

The hypothesis `hf` says every digit satisfies `f j < R`. The conclusion says
that `getDigit R i.val (encodeDigits R f) = f i`: extracting digit `i` from the
number `encodeDigits R f` returns the digit `f i` that was encoded there. -/
lemma getDigit_encodeDigits {k R : ℕ} (f : Fin k → ℕ) (hf : ∀ j, f j < R) (i : Fin k) :
    getDigit R i.val (encodeDigits R f) = f i := by
  have hR : 0 < R := Nat.pos_of_ne_zero (by intro h; subst h; exact Nat.not_lt_zero _ (hf i))
  unfold getDigit encodeDigits
  have hsplit : ∑ j : Fin k, f j * R ^ j.val =
      (∑ j : Fin k with j.val < i.val, f j * R ^ j.val) +
      f i * R ^ i.val +
      (∑ j : Fin k with i.val < j.val, f j * R ^ j.val) := by
    have h1 : (Finset.univ : Finset (Fin k)) =
        (Finset.univ.filter (fun j : Fin k => j.val < i.val)) ∪
        {i} ∪
        (Finset.univ.filter (fun j : Fin k => i.val < j.val)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy j.val i.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    have hd1 : Disjoint (Finset.univ.filter (fun j : Fin k => j.val < i.val)) {i} := by
      rw [Finset.disjoint_singleton_right]; simp
    have hd2 : Disjoint ((Finset.univ.filter (fun j : Fin k => j.val < i.val)) ∪ {i})
        (Finset.univ.filter (fun j : Fin k => i.val < j.val)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ,
        true_and] at hj1 hj2
      rcases hj1 with h | rfl <;> omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hlo : ∑ j : Fin k with j.val < i.val, f j * R ^ j.val < R ^ i.val := by
    have hbi : ∑ j : Fin k with j.val < i.val, f j * R ^ j.val =
        ∑ j : Fin i.val, f ⟨j.val, lt_trans j.isLt i.isLt⟩ * R ^ j.val := by
      refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro b _
        refine ⟨⟨b.val, lt_trans b.isLt i.isLt⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩
      · intro a _; rfl
    rw [hbi]
    exact sum_lt_pow _ (fun j => hf _)
  have hhi : ∃ q, ∑ j : Fin k with i.val < j.val, f j * R ^ j.val = q * R * R ^ i.val := by
    refine ⟨∑ j : Fin k with i.val < j.val, f j * R ^ (j.val - i.val - 1), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hexp : j.val = (j.val - i.val - 1) + 1 + i.val := by omega
    conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
    ring
  obtain ⟨q, hq⟩ := hhi
  rw [hsplit, hq]
  have hpow : 0 < R ^ i.val := pow_pos hR _
  have hdiv : ((∑ j : Fin k with j.val < i.val, f j * R ^ j.val) +
      f i * R ^ i.val + q * R * R ^ i.val) / R ^ i.val = f i + q * R := by
    have hrew : (∑ j : Fin k with j.val < i.val, f j * R ^ j.val) +
        f i * R ^ i.val + q * R * R ^ i.val =
        (∑ j : Fin k with j.val < i.val, f j * R ^ j.val) + (f i + q * R) * R ^ i.val := by ring
    rw [hrew, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hlo, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf i)]

/-- Compile a digit-vector protocol into a `Protocol ℕ ℕ D` using base-`R` board encoding and
state coding `encode`/`decode`. -/
def compileDigits {S : Type*} {k D : ℕ} (R : ℕ) (encode : S → ℕ) (decode : ℕ → S)
    (Q : Protocol S (Fin k → ℕ) D) : Protocol ℕ ℕ D where
  init i := encode (Q.init i)
  board0 := 0
  act s v :=
    let r := Q.act (decode s) ⟨v.deg, fun j => getDigit R j.val v.board, v.entry⟩
    (encode r.1, encodeDigits R r.2.1, r.2.2)

/-- The image of a digit-vector configuration in the token game. -/
def toTokenCfg {V S : Type*} [Fintype V] {D k : ℕ} (R τ : ℕ) (encode : S → ℕ)
    (c : Config V S (Fin k → ℕ) D k) : Config V ℕ ℕ D k where
  pos := c.pos
  status := c.status
  entry := c.entry
  state i := Nat.pair (τ - ∑ x : V, c.board x i * R ^ i.val) (encode (c.state i))
  board x := encodeDigits R (c.board x)

/-- Exact simulation of an agent-owned digit protocol by `tokenize .async τ`. -/
theorem run_tokenize_digits {V S : Type*} [Fintype V] {D k : ℕ}
    (R τ : ℕ) (hR : 0 < R) (encode : S → ℕ) (decode : ℕ → S) (hdec : ∀ s, decode (encode s) = s)
    (Q : Protocol S (Fin k → ℕ) D) (hQ0 : Q.board0 = fun _ => 0)
    (owner : S → Fin k)
    (hown_init : ∀ i : Fin k, owner (Q.init i.val) = i)
    (hown_act : ∀ s v, owner (Q.act s v).1 = owner s)
    (hown_board : ∀ s v, (∀ j ≠ owner s, (Q.act s v).2.1 j = v.board j) ∧
      (Q.act s v).2.1 (owner s) < R)
    (N : Net V D) (b h : V) (σ : ℕ → Fin k × Bool)
    (hbudget : ∀ t (i : Fin k), ∑ x : V, (run N b h Q σ t).board x i * R ^ i.val ≤ τ) :
    ∀ t, run N b h (tokenize .async τ (compileDigits R encode decode Q)) σ t =
      toTokenCfg R τ encode (run N b h Q σ t) := by
  classical
  have hinv : ∀ t,
      (∀ i : Fin k, owner ((run N b h Q σ t).state i) = i) ∧
      (∀ x (j : Fin k), (run N b h Q σ t).board x j < R) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun i => hown_init i, fun x j => ?_⟩
      simp [run, Papers.BlackHoleModel.init, hQ0, hR]
    | succ t ih =>
      obtain ⟨hio, hib⟩ := ih
      change (∀ i : Fin k, owner ((step N b Q (run N b h Q σ t) (σ t)).state i) = i) ∧
        (∀ x (j : Fin k), (step N b Q (run N b h Q σ t) (σ t)).board x j < R)
      set c := run N b h Q σ t
      rcases σ t with ⟨i, fl⟩
      cases fl with
      | false => exact ⟨hio, hib⟩
      | true =>
        cases hs : c.status i with
        | here =>
          simp only [step, ↓reduceIte, hs, actStep]
          refine ⟨fun j => ?_, fun x j => ?_⟩
          · by_cases hj : j = i
            · subst hj; rw [Function.update_self, hown_act, hio]
            · rw [Function.update_of_ne hj]; exact hio j
          · by_cases hx : x = c.pos i
            · subst hx; rw [Function.update_self]
              by_cases hj : j = i
              · subst hj
                have := (hown_board (c.state j) (viewOf N c j)).2
                rwa [hio j] at this
              · have := (hown_board (c.state i) (viewOf N c i)).1 j (by rw [hio i]; exact hj)
                rw [this]; exact hib (c.pos i) j
            · rw [Function.update_of_ne hx]; exact hib x j
        | transit p =>
          simp only [step, ↓reduceIte, hs, arriveStep]
          split_ifs <;> exact ⟨hio, hib⟩
        | dead => simp only [step, ↓reduceIte, hs]; exact ⟨hio, hib⟩
        | done _ => simp only [step, ↓reduceIte, hs]; exact ⟨hio, hib⟩
  intro t
  induction t with
  | zero =>
    simp only [run, Papers.BlackHoleModel.init, tokenize, compileDigits, toTokenCfg, hQ0]
    congr 1
    · funext i; simp
    · funext x; simp [encodeDigits]
  | succ t ih =>
    set c := run N b h Q σ t
    obtain ⟨hio, hib⟩ := hinv t
    have hbud_t := hbudget t
    have hbud_s := hbudget (t + 1)
    change step N b (tokenize .async τ (compileDigits R encode decode Q))
      (run N b h (tokenize .async τ (compileDigits R encode decode Q)) σ t) (σ t) =
      toTokenCfg R τ encode (step N b Q c (σ t))
    rw [ih]
    rcases hσ : σ t with ⟨i, fl⟩
    cases fl with
    | false => rfl
    | true =>
      cases hs : c.status i with
      | here =>
        have hst : (toTokenCfg R τ encode c).status i = .here := hs
        simp only [step, ↓reduceIte, hs, hst, actStep]
        have hbd_eq : (fun j : Fin k => getDigit R j.val (encodeDigits R (c.board (c.pos i)))) =
            c.board (c.pos i) := funext fun j => getDigit_encodeDigits _ (hib (c.pos i)) j
        set r := Q.act (c.state i) (viewOf N c i)
        have hact_eq : (compileDigits R encode decode Q).act (encode (c.state i))
            (viewOf N (toTokenCfg R τ encode c) i) = (encode r.1, encodeDigits R r.2.1, r.2.2) := by
          simp only [compileDigits, viewOf, toTokenCfg, hdec, hbd_eq]
          rfl
        have hother : ∀ j ≠ i, r.2.1 j = c.board (c.pos i) j := fun j hj => by
          have := (hown_board (c.state i) (viewOf N c i)).1 j (by rw [hio i]; exact hj)
          exact this
        have hdiff_eq : encodeDigits R r.2.1 + c.board (c.pos i) i * R ^ i.val =
            encodeDigits R (c.board (c.pos i)) + r.2.1 i * R ^ i.val := by
          unfold encodeDigits
          have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
            (fun j => r.2.1 j * R ^ j.val) (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
            (fun j => c.board (c.pos i) j * R ^ j.val) (Finset.mem_univ i)
          have h3 : ∑ j ∈ Finset.univ.erase i, r.2.1 j * R ^ j.val =
              ∑ j ∈ Finset.univ.erase i, c.board (c.pos i) j * R ^ j.val :=
            Finset.sum_congr rfl fun j hj => by rw [hother j (Finset.ne_of_mem_erase hj)]
          omega
        have hsum_step : ∑ x : V, (Function.update c.board (c.pos i) r.2.1) x i * R ^ i.val +
            c.board (c.pos i) i * R ^ i.val =
            (∑ x : V, c.board x i * R ^ i.val) + r.2.1 i * R ^ i.val := by
          have h1 := Finset.add_sum_erase (Finset.univ : Finset V)
            (fun x => (Function.update c.board (c.pos i) r.2.1) x i * R ^ i.val)
            (Finset.mem_univ (c.pos i))
          have h2 := Finset.add_sum_erase (Finset.univ : Finset V)
            (fun x => c.board x i * R ^ i.val) (Finset.mem_univ (c.pos i))
          have h3 : ∑ x ∈ Finset.univ.erase (c.pos i),
              (Function.update c.board (c.pos i) r.2.1) x i * R ^ i.val =
              ∑ x ∈ Finset.univ.erase (c.pos i), c.board x i * R ^ i.val :=
            Finset.sum_congr rfl fun x hx => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [Function.update_self] at h1
          omega
        have hbud_i : ∑ x : V, (Function.update c.board (c.pos i) r.2.1) x i * R ^ i.val ≤ τ := by
          have := hbud_s i
          change ∑ x : V, (step N b Q c (σ t)).board x i * R ^ i.val ≤ τ at this
          simpa [hσ, step, hs, actStep, r] using this
        have hbud_ti : ∑ x : V, c.board x i * R ^ i.val ≤ τ := hbud_t i
        have htc : tokenCount (encodeDigits R (c.board (c.pos i))) (encodeDigits R r.2.1)
            (τ - ∑ x : V, c.board x i * R ^ i.val) = encodeDigits R r.2.1 := by
          unfold tokenCount
          split_ifs <;> omega
        have htcarry : tokenCarry (encodeDigits R (c.board (c.pos i))) (encodeDigits R r.2.1)
            (τ - ∑ x : V, c.board x i * R ^ i.val) =
            τ - ∑ x : V, (Function.update c.board (c.pos i) r.2.1) x i * R ^ i.val := by
          unfold tokenCarry
          rw [htc]
          omega
        simp only [tokenize, toTokenCfg, Nat.unpair_pair, viewOf]
        have hact_eq' : (compileDigits R encode decode Q).act (encode (c.state i))
            { deg := N.degree (c.pos i), board := encodeDigits R (c.board (c.pos i)), entry := c.entry i } =
            (encode r.1, encodeDigits R r.2.1, r.2.2) := hact_eq
        simp only [hact_eq']
        congr 1
        · funext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, htcarry]
          · simp only [Function.update_of_ne hj]
            congr 1
            have hsum_j : ∑ x : V, (Function.update c.board (c.pos i) r.2.1) x j * R ^ j.val =
                ∑ x : V, c.board x j * R ^ j.val :=
              Finset.sum_congr rfl fun x _ => by
                by_cases hx : x = c.pos i
                · subst hx; rw [Function.update_self, hother j hj]
                · rw [Function.update_of_ne hx]
            rw [hsum_j]
        · funext x
          by_cases hx : x = c.pos i
          · subst hx; simp only [Function.update_self]; exact htc
          · simp only [Function.update_of_ne hx]
      | transit p =>
        have hst : (toTokenCfg R τ encode c).status i = .transit p := hs
        simp only [step, ↓reduceIte, hs, arriveStep, toTokenCfg]
        by_cases hb : N.nbr (c.pos i) p = b <;> simp [hb]
      | dead =>
        have hst : (toTokenCfg R τ encode c).status i = .dead := hs
        simp only [step, ↓reduceIte, hs, hst]
      | done o =>
        have hst : (toTokenCfg R τ encode c).status i = .done o := hs
        simp only [step, ↓reduceIte, hs, hst]

/-! ## Part 2: Safe graph map (`GMap`), tree paths, DFS tour, and `CoversSafe` -/

/-- Information stored for a known safe node in `GMap`. -/
structure NodeInfo (D : ℕ) where
  deg : ℕ
  par : Option (ℕ × Fin D × Fin D)
  deriving DecidableEq

/-- An agent's internal map of known safe nodes and resolved directed ports. -/
structure GMap (D : ℕ) where
  nodes : List (NodeInfo D)
  res : List ((ℕ × Fin D) × (ℕ × Fin D))
  deriving DecidableEq

namespace GMap

/-- The initial map: only the home node `0` is known.

`init d₀` has a single entry in `nodes`, `⟨d₀, none⟩`, recording that node `0`
has degree `d₀` and no parent, and an empty list `res` of resolved ports.
It therefore has size `1` and no resolved directed port. -/
def init {D : ℕ} (d₀ : ℕ) : GMap D := ⟨[⟨d₀, none⟩], []⟩

/-- The number of nodes recorded in `M`: the length of `M.nodes`.

Node indices `u` with `u < M.sz` are exactly the positions looked up by
`degOf` and by the parent field of `NodeInfo`; `add` appends the new node at
index `M.sz`. -/
def sz {D : ℕ} (M : GMap D) : ℕ := M.nodes.length

/-- The degree recorded for node `u` in `M`.

`degOf M u` is the `deg` field of `M.nodes[u]?` when `u` is in range, and
defaults to `0` when `u` has no entry in `M.nodes`. It is a lookup only: it
does not check that the recorded degree is the degree of the embedded node. -/
def degOf {D : ℕ} (M : GMap D) (u : ℕ) : ℕ :=
  (M.nodes[u]?.map NodeInfo.deg).getD 0

/-- Whether the directed port `(u, p)` is resolved in `M`.

`isRes M u p` is `true` exactly when some entry `e` of `M.res` has
`e.1 = (u, p)`. Only the first component of the entry is tested, so the
symmetric entry `((v, q), (u, p))` is not required for the result to be `true`. -/
def isRes {D : ℕ} (M : GMap D) (u : ℕ) (p : Fin D) : Bool :=
  M.res.any (fun e => decide (e.1 = (u, p)))

/-- Resolve an already-known edge between two known nodes, in both directions.

`M.link u p v q` leaves `M.nodes` unchanged and prepends both
`((u, p), (v, q))` and `((v, q), (u, p))` to `M.res`. It records only that port
`p` of `u` leads to `v` and that port `q` of `v` leads back to `u`; it checks
no validity of `u`, `v`, `p` or `q`. -/
def link {D : ℕ} (M : GMap D) (u : ℕ) (p : Fin D) (v : ℕ) (q : Fin D) : GMap D :=
  { M with res := ((u, p), (v, q)) :: ((v, q), (u, p)) :: M.res }

/-- Discover a new node `v` reached from node `u` through port `p`.

`M.add u p deg_v q` returns the pair `(M', v)` with `v = M.sz`, the next free
index. The new map `M'` appends `⟨deg_v, some (u, p, q)⟩` to `M.nodes`, so the
new node records degree `deg_v` and parent `u`, entered through port `p` and
left through return port `q`; it also prepends both `((u, p), (v, q))` and
`((v, q), (u, p))` to `M.res`. The earlier entries of `M.nodes` are unchanged.
It checks no validity of `u`, `p`, `deg_v` or `q`. -/
def add {D : ℕ} (M : GMap D) (u : ℕ) (p : Fin D) (deg_v : ℕ) (q : Fin D) : GMap D × ℕ :=
  let v := M.sz
  ({ nodes := M.nodes ++ [⟨deg_v, some (u, p, q)⟩]
     res := ((u, p), (v, q)) :: ((v, q), (u, p)) :: M.res }, v)

/-- Path from `0` to `u`, using fuel `fuel`. -/
def pathAux {D : ℕ} (M : GMap D) : ℕ → ℕ → List (Fin D)
  | 0, _ => []
  | fuel + 1, u =>
    match M.nodes[u]?.bind NodeInfo.par with
    | none => []
    | some (par, p_down, _) => pathAux M fuel par ++ [p_down]

/-- Path from `0` to `u`, following parent pointers.

`M.path u` is `pathAux M u u`, using `u` as the fuel. At each step `pathAux`
reads the parent `(par, p_down, _)` of the current node from `M.nodes`,
recurses to `par`, and appends `p_down`, so the resulting list of ports goes
from `0` toward `u`. The computation stops at a node with no parent, or when
the fuel runs out. -/
def path {D : ℕ} (M : GMap D) (u : ℕ) : List (Fin D) := pathAux M u u

/-- Path from `u` back to `0`, using fuel `fuel`. -/
def backAux {D : ℕ} (M : GMap D) : ℕ → ℕ → List (Fin D)
  | 0, _ => []
  | fuel + 1, u =>
    match M.nodes[u]?.bind NodeInfo.par with
    | none => []
    | some (par, _, q_up) => q_up :: backAux M fuel par

/-- Path from `u` back to `0`, following parent pointers.

`M.back u` is `backAux M u u`, using `u` as the fuel. At each step `backAux`
reads the parent `(par, _, q_up)` of the current node from `M.nodes`, prepends
the return port `q_up`, and recurses to `par`, so the resulting list of ports
goes from `u` back toward `0`. The computation stops at a node with no parent,
or when the fuel runs out. -/
def back {D : ℕ} (M : GMap D) (u : ℕ) : List (Fin D) := backAux M u u

/-- Children of node `u` in `M` (nodes `v` with `u < v < M.sz` whose parent is `u`). -/
def children {D : ℕ} (M : GMap D) (u : ℕ) : List (ℕ × Fin D × Fin D) :=
  (List.range M.sz).filterMap fun v =>
    match M.nodes[v]?.bind NodeInfo.par with
    | some (par, p_down, q_up) => if par = u ∧ u < v then some (v, p_down, q_up) else none
    | none => none

/-- DFS closed tour of the subtree rooted at `u`, with fuel `fuel`. -/
def dfsTourAux {D : ℕ} (M : GMap D) : ℕ → ℕ → List (Fin D × ℕ)
  | 0, _ => []
  | fuel + 1, u =>
    (M.children u).flatMap fun (v, p_down, q_up) =>
      (p_down, v) :: dfsTourAux M fuel v ++ [(q_up, u)]

/-- The closed depth-first tour of the whole map, rooted at `0`.

`M.tour` is `M.dfsTourAux M.sz 0`, using `M.sz` as the fuel. It is a list of
`(port, destination)` pairs: for each child `v` of the current node, with
down port `p_down` and return port `q_up`, it emits `(p_down, v)`, recurses
into the subtree of `v`, then emits `(q_up, u)` to return to the parent `u`.
Correctness of the walk (starting and ending at `emb 0`, avoiding the black
hole) is proved separately, under `MapCorrect`, in `dfsTourAux_spec`. -/
def tour {D : ℕ} (M : GMap D) : List (Fin D × ℕ) := M.dfsTourAux M.sz 0

/-- Just the ports of `M.tour`, in order.

`M.tourPorts` is `M.tour.map Prod.fst`: each `(port, destination)` pair of
the tour is replaced by its port, discarding the destination node index. It is
the port sequence a walker follows along the tour. -/
def tourPorts {D : ℕ} (M : GMap D) : List (Fin D) := M.tour.map Prod.fst

/-- All unresolved ports `(u, p)` of `M`. -/
def unres {D : ℕ} (M : GMap D) : List (ℕ × Fin D) :=
  (List.range M.sz).flatMap fun u =>
    ((List.finRange D).filter fun p => decide (p.val < M.degOf u) && !M.isRes u p).map (u, ·)

end GMap

/-- Correctness invariant for `M : GMap D` embedded into `G` via `emb : ℕ → V`. -/
structure MapCorrect {V : Type*} {D : ℕ} (G : PortGraph V D) (h b : V)
    (M : GMap D) (emb : ℕ → V) : Prop where
  sz_pos : 0 < M.sz
  emb_zero : emb 0 = h
  emb_ne_b : ∀ u < M.sz, emb u ≠ b
  emb_inj : ∀ u < M.sz, ∀ v < M.sz, emb u = emb v → u = v
  deg_eq : ∀ u < M.sz, M.degOf u = G.degree (emb u)
  par_zero : M.nodes[0]?.bind NodeInfo.par = none
  par_spec : ∀ v < M.sz, 0 < v →
    ∃ u p q, M.nodes[v]?.bind NodeInfo.par = some (u, p, q) ∧
      u < v ∧ p.val < G.degree (emb u) ∧ G.nbr (emb u) p = emb v ∧ G.rev (emb u) p = q
  res_spec : ∀ e ∈ M.res,
    e.1.1 < M.sz ∧ e.2.1 < M.sz ∧
    e.1.2.val < G.degree (emb e.1.1) ∧
    G.nbr (emb e.1.1) e.1.2 = emb e.2.1 ∧
    G.rev (emb e.1.1) e.1.2 = e.2.2
  res_sym : ∀ u p v q, ((u, p), (v, q)) ∈ M.res → ((v, q), (u, p)) ∈ M.res

/-- The one-node map `GMap.init (G.degree h)` is correct for `h ≠ b`, with the constant embedding sending every index to `h`.
Only index `0` lies below `M.sz`, so injectivity, degree agreement and the parent conditions hold vacuously or by the initial value, and `res` is empty. -/
lemma mapCorrect_init {V : Type*} {D : ℕ} (G : PortGraph V D) (h b : V) (hhb : h ≠ b) :
    MapCorrect G h b (GMap.init (G.degree h)) (fun _ => h) where
  sz_pos := by simp [GMap.init, GMap.sz]
  emb_zero := rfl
  emb_ne_b := fun _ _ => hhb
  emb_inj := fun u hu v hv _ => by simp [GMap.init, GMap.sz] at hu hv; omega
  deg_eq := fun u hu => by
    simp [GMap.init, GMap.sz] at hu; subst hu; simp [GMap.init, GMap.degOf]
  par_zero := rfl
  par_spec := fun v hv hv0 => by simp [GMap.init, GMap.sz] at hv; omega
  res_spec := fun _ he => by simp [GMap.init] at he
  res_sym := fun _ _ _ _ he => by simp [GMap.init] at he

/-- Recording an already known edge by `M.link u p v q` preserves `MapCorrect G h b M emb`.
The hypotheses say `u` and `v` are mapped indices, `p` is a valid port at `emb u`, `G.nbr (emb u) p = emb v`, and `q` is the reverse port, so the new resolved entry satisfies `res_spec` and symmetry. -/
lemma mapCorrect_link {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb)
    {u v : ℕ} {p q : Fin D} (hu : u < M.sz) (hv : v < M.sz)
    (hp : p.val < G.degree (emb u)) (hnbr : G.nbr (emb u) p = emb v)
    (hrev : G.rev (emb u) p = q) :
    MapCorrect G h b (M.link u p v q) emb where
  sz_pos := hc.sz_pos
  emb_zero := hc.emb_zero
  emb_ne_b := hc.emb_ne_b
  emb_inj := hc.emb_inj
  deg_eq := hc.deg_eq
  par_zero := hc.par_zero
  par_spec := hc.par_spec
  res_spec := by
    intro e he
    simp only [GMap.link, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact ⟨hu, hv, hp, hnbr, hrev⟩
    · have hq : q.val < G.degree (emb v) := by rw [← hrev, ← hnbr]; exact G.rev_valid _ _ hp
      have hnbr2 : G.nbr (emb v) q = emb u := by rw [← hrev, ← hnbr]; exact G.rev_spec _ _ hp
      have hrev2 : G.rev (emb v) q = p := by
        have h1 := G.rev_spec (emb v) q hq
        rw [hnbr2] at h1
        have h2 := G.rev_valid (emb v) q hq
        rw [hnbr2] at h2
        by_contra hne
        exact G.nbr_inj (emb u) _ p h2 hp hne (h1.trans hnbr.symm)
      exact ⟨hv, hu, hq, hnbr2, hrev2⟩
    · exact hc.res_spec e he
  res_sym := by
    intro u' p' v' q' he
    simp only [GMap.link, List.mem_cons] at he ⊢
    rcases he with h1 | h2 | h3
    · right; left; exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h1).1
    · left; exact Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1
    · right; right; exact hc.res_sym _ _ _ _ h3

/-- Adding a new neighbour by `M.add` preserves correctness, extending the embedding by sending the new index `M.sz` to `G.nbr (emb u) p`.
The hypotheses give `u < M.sz`, a valid port `p`, that the neighbour is not the black hole `b`, that it is not already embedded, and that `q` is its reverse port; the degree of the new index is `G.degree` of the neighbour. -/
lemma mapCorrect_add {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb)
    {u : ℕ} {p q : Fin D} (hu : u < M.sz) (hp : p.val < G.degree (emb u))
    (hnb : G.nbr (emb u) p ≠ b) (hnew : ∀ w < M.sz, emb w ≠ G.nbr (emb u) p)
    (hrev : G.rev (emb u) p = q) :
    MapCorrect G h b (M.add u p (G.degree (G.nbr (emb u) p)) q).1
      (fun k => if k = M.sz then G.nbr (emb u) p else emb k) := by
  set y := G.nbr (emb u) p
  set emb' : ℕ → V := fun k => if k = M.sz then y else emb k
  have hsz : (M.add u p (G.degree y) q).1.sz = M.sz + 1 := by
    simp [GMap.add, GMap.sz]
  have hget_lt : ∀ k < M.sz, (M.add u p (G.degree y) q).1.nodes[k]? = M.nodes[k]? := by
    intro k hk
    simp only [GMap.add]
    exact List.getElem?_append_left hk
  have hget_eq : (M.add u p (G.degree y) q).1.nodes[M.sz]? = some ⟨G.degree y, some (u, p, q)⟩ := by
    simp [GMap.add, GMap.sz]
  have hemb_lt : ∀ k < M.sz, emb' k = emb k := fun k hk => by simp [emb', show k ≠ M.sz by omega]
  have hemb_eq : emb' M.sz = y := by simp [emb']
  refine
    { sz_pos := by rw [hsz]; omega
      emb_zero := by rw [hemb_lt 0 hc.sz_pos, hc.emb_zero]
      emb_ne_b := fun k hk => by
        rw [hsz] at hk
        by_cases hkm : k = M.sz
        · subst hkm; rw [hemb_eq]; exact hnb
        · rw [hemb_lt k (by omega)]; exact hc.emb_ne_b k (by omega)
      emb_inj := fun k hk l hl heq => by
        rw [hsz] at hk hl
        by_cases hkm : k = M.sz <;> by_cases hlm : l = M.sz
        · omega
        · subst hkm; rw [hemb_eq, hemb_lt l (by omega)] at heq
          exact absurd heq.symm (hnew l (by omega))
        · subst hlm; rw [hemb_lt k (by omega), hemb_eq] at heq
          exact absurd heq (hnew k (by omega))
        · rw [hemb_lt k (by omega), hemb_lt l (by omega)] at heq
          exact hc.emb_inj k (by omega) l (by omega) heq
      deg_eq := fun k hk => by
        rw [hsz] at hk
        by_cases hkm : k = M.sz
        · subst hkm; simp [GMap.degOf, hget_eq, hemb_eq]
        · simp only [GMap.degOf, hget_lt k (by omega), hemb_lt k (by omega)]
          exact hc.deg_eq k (by omega)
      par_zero := by rw [hget_lt 0 hc.sz_pos]; exact hc.par_zero
      par_spec := fun v hv hv0 => by
        rw [hsz] at hv
        by_cases hvm : v = M.sz
        · subst hvm
          refine ⟨u, p, q, by simp [hget_eq], hu, ?_, ?_, ?_⟩
          · rw [hemb_lt u hu]; exact hp
          · rw [hemb_lt u hu, hemb_eq]
          · rw [hemb_lt u hu]; exact hrev
        · rw [hget_lt v (by omega)]
          obtain ⟨u', p', q', hpar, huv, hp', hnbr', hrev'⟩ := hc.par_spec v (by omega) hv0
          refine ⟨u', p', q', hpar, huv, ?_, ?_, ?_⟩
          · rw [hemb_lt u' (by omega)]; exact hp'
          · rw [hemb_lt u' (by omega), hemb_lt v (by omega)]; exact hnbr'
          · rw [hemb_lt u' (by omega)]; exact hrev'
      res_spec := fun e he => by
        simp only [GMap.add, List.mem_cons] at he
        rcases he with rfl | rfl | he
        · refine ⟨by rw [hsz]; dsimp; omega, by rw [hsz]; dsimp; omega, ?_, ?_, ?_⟩
          · rw [hemb_lt u hu]; exact hp
          · rw [hemb_lt u hu, hemb_eq]
          · rw [hemb_lt u hu]; exact hrev
        · have hq : q.val < G.degree y := by rw [← hrev]; exact G.rev_valid _ _ hp
          have hnbr2 : G.nbr y q = emb u := by rw [← hrev]; exact G.rev_spec _ _ hp
          have hrev2 : G.rev y q = p := by
            have h1 := G.rev_spec y q hq
            rw [hnbr2] at h1
            have h2 := G.rev_valid y q hq
            rw [hnbr2] at h2
            by_contra hne
            exact G.nbr_inj (emb u) _ p h2 hp hne (h1.trans rfl)
          refine ⟨by rw [hsz]; dsimp; omega, by rw [hsz]; dsimp; omega, ?_, ?_, ?_⟩
          · rw [hemb_eq]; exact hq
          · rw [hemb_eq, hemb_lt u hu]; exact hnbr2
          · rw [hemb_eq]; exact hrev2
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hc.res_spec e he
          refine ⟨by rw [hsz]; omega, by rw [hsz]; omega, ?_, ?_, ?_⟩
          · rw [hemb_lt _ h1]; exact h3
          · rw [hemb_lt _ h1, hemb_lt _ h2]; exact h4
          · rw [hemb_lt _ h1]; exact h5
      res_sym := fun u' p' v' q' he => by
        simp only [GMap.add, List.mem_cons] at he ⊢
        rcases he with h1 | h2 | h3
        · right; left; exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h1).1
        · left; exact Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1
        · right; right; exact hc.res_sym _ _ _ _ h3 }

/-- Trace of an appended walk. -/
lemma trace_append {V : Type*} {D : ℕ} (N : Net V D) (x : V) (ps qs : List (Fin D))
    {w₁ w₂ : List V} {y : V}
    (h₁ : trace N x ps = some w₁) (hlast : w₁.getLast? = some y)
    (h₂ : trace N y qs = some w₂) :
    trace N x (ps ++ qs) = some (w₁ ++ w₂.tail) ∧
    (w₁ ++ w₂.tail).getLast? = w₂.getLast? ∧
    (∀ z, z ∈ w₁ ++ w₂.tail ↔ z ∈ w₁ ∨ z ∈ w₂) := by
  induction ps generalizing x w₁ with
  | nil =>
    simp only [trace, Option.some.injEq] at h₁
    subst h₁
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    cases qs with
    | nil =>
      simp only [trace, Option.some.injEq] at h₂
      subst h₂
      simp [trace]
    | cons q qs' =>
      simp only [List.nil_append, h₂, List.singleton_append]
      cases hq : decide (q.val < N.degree x)
      · simp only [decide_eq_false_iff_not] at hq
        simp [trace, hq] at h₂
      · simp only [decide_eq_true_eq] at hq
        simp only [trace, hq, ↓reduceIte, Option.map_eq_some_iff] at h₂
        obtain ⟨w', hw', rfl⟩ := h₂
        simp
  | cons p ps' ih =>
    simp only [trace] at h₁
    split_ifs at h₁ with hp
    · simp only [Option.map_eq_some_iff] at h₁
      obtain ⟨w₁', hw₁', rfl⟩ := h₁
      have hne : w₁' ≠ [] := by
        intro hemp; subst hemp
        cases ps' with
        | nil => simp [trace] at hw₁'
        | cons _ _ => simp [trace] at hw₁'
      have hlast' : w₁'.getLast? = some y := by
        rw [List.getLast?_cons_of_ne_nil hne] at hlast; exact hlast
      obtain ⟨htr, hl, hmem⟩ := ih (N.nbr x p) hw₁' hlast'
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.cons_append, trace, hp, ↓reduceIte, htr, Option.map_some]
      · simp only [List.cons_append]
        rw [List.getLast?_cons_of_ne_nil (by simp [hne])]
        exact hl
      · intro z
        simp only [List.cons_append, List.mem_cons]
        rw [hmem z]
        tauto

/-- `v` is in the subtree of `u` in `M` (reflexive-transitive closure of parent links). -/
inductive InSubtree {D : ℕ} (M : GMap D) : ℕ → ℕ → Prop where
  | refl (u : ℕ) : InSubtree M u u
  | step {u v w : ℕ} {p q : Fin D} :
      M.nodes[v]?.bind NodeInfo.par = some (u, p, q) → u < v → InSubtree M v w → InSubtree M u w

/-- In a correct map, every mapped index `v < M.sz` lies in the subtree of the root `0`.
This follows from `hc.par_spec`: each positive index has a parent of smaller index, and induction on `v` reaches `0`. -/
lemma inSubtree_zero {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) :
    ∀ v < M.sz, InSubtree M 0 v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    cases v with
    | zero => exact .refl 0
    | succ v' =>
      obtain ⟨u, p, q, hpar, huv, -, -, -⟩ := hc.par_spec (v' + 1) hv (Nat.succ_pos _)
      have h0u := ih u huv (lt_trans huv hv)
      -- append step at the bottom
      have htrans : ∀ a c d, InSubtree M a c → InSubtree M c d → InSubtree M a d := by
        intro a c d hac hcd
        induction hac with
        | refl => exact hcd
        | step hp hlt _ ih' => exact .step hp hlt (ih' hcd)
      exact htrans 0 u (v' + 1) h0u (.step hpar huv (.refl _))

/-- `dfsTourAux` walks a subtree, starting and ending at `emb u`, avoiding `b`, and visiting
every node in the subtree. -/
lemma dfsTourAux_spec {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) :
    ∀ fuel u, u < M.sz → M.sz - u ≤ fuel →
      ∃ w, trace (net G) (emb u) ((M.dfsTourAux fuel u).map Prod.fst) = some w ∧
        w.getLast? = some (emb u) ∧ b ∉ w ∧
        ∀ v, InSubtree M u v → v < M.sz → emb v ∈ w := by
  intro fuel
  induction fuel with
  | zero => intro u hu hle; omega
  | succ fuel ih =>
    intro u hu hle
    simp only [GMap.dfsTourAux]
    have hfold : ∀ cs : List (ℕ × Fin D × Fin D),
        (∀ c ∈ cs, c ∈ M.children u) →
        ∃ w, trace (net G) (emb u)
          ((cs.flatMap fun (v, p_down, q_up) =>
            (p_down, v) :: M.dfsTourAux fuel v ++ [(q_up, u)]).map Prod.fst) = some w ∧
          w.getLast? = some (emb u) ∧ b ∉ w ∧ emb u ∈ w ∧
          ∀ c ∈ cs, ∀ z, InSubtree M c.1 z → z < M.sz → emb z ∈ w := by
      intro cs hcs
      induction cs with
      | nil =>
        refine ⟨[emb u], by simp [trace], by simp, by simp [(hc.emb_ne_b u hu).symm], by simp, by simp⟩
      | cons c cs' ihc =>
        obtain ⟨v, p_down, q_up⟩ := c
        have hmem_c : (v, p_down, q_up) ∈ M.children u := hcs _ (List.mem_cons_self ..)
        simp only [GMap.children, List.mem_filterMap, List.mem_range] at hmem_c
        obtain ⟨v', hv', hmatch⟩ := hmem_c
        cases hpar : M.nodes[v']?.bind NodeInfo.par with
        | none => simp [hpar] at hmatch
        | some t =>
          obtain ⟨par, pd, qu⟩ := t
          simp only [hpar] at hmatch
          split_ifs at hmatch with hpu
          · simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
            obtain ⟨rfl, rfl, rfl⟩ := hmatch
            obtain ⟨hpar_eq, huv⟩ := hpu
            subst hpar_eq
            obtain ⟨u0, p0, q0, hpar0, _, hp0, hnbr0, hrev0⟩ := hc.par_spec v' hv' (by omega)
            rw [hpar] at hpar0
            simp only [Option.some.injEq, Prod.mk.injEq] at hpar0
            obtain ⟨hu0, hp0_eq, hq0_eq⟩ := hpar0
            subst hu0; subst hp0_eq; subst hq0_eq
            obtain ⟨wv, htrv, hlv, hbv, hsubv⟩ := ih v' hv' (by omega)
            obtain ⟨wrest, htrr, hlr, hbr, hmr, hcr⟩ := ihc (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
            have hq0 : qu.val < G.degree (emb v') := by
              rw [← hrev0, ← hnbr0]; exact G.rev_valid _ _ hp0
            have hnbr_back : G.nbr (emb v') qu = emb par := by
              rw [← hrev0, ← hnbr0]; exact G.rev_spec _ _ hp0
            have hback : trace (net G) (emb v') [qu] = some [emb v', emb par] := by
              simp [trace, net, hq0, hnbr_back]
            obtain ⟨htr1, hl1, hmem1⟩ := trace_append (net G) (emb v') _ [qu] htrv hlv hback
            set w1 := wv ++ [emb v', emb par].tail
            have hstep1 : trace (net G) (emb par)
                (pd :: (M.dfsTourAux fuel v').map Prod.fst ++ [qu]) = some (emb par :: w1) := by
              simp only [List.cons_append, trace, net, hp0, ↓reduceIte, hnbr0]
              change Option.map (List.cons (emb par)) (trace (net G) (emb v') _) = _
              rw [htr1]; rfl
            have hlast1 : (emb par :: w1).getLast? = some (emb par) := by
              have hne1 : w1 ≠ [] := by intro he; rw [he] at hl1; simp at hl1
              rw [List.getLast?_cons_of_ne_nil hne1, hl1]; rfl
            obtain ⟨htrf, hlf, hmemf⟩ := trace_append (net G) (emb par) _ _ hstep1 hlast1 htrr
            set wfin := (emb par :: w1) ++ wrest.tail
            refine ⟨wfin, ?_, ?_, ?_, ?_, ?_⟩
            · simpa [List.flatMap_cons, List.map_append] using htrf
            · rw [hlf]; exact hlr
            · intro hb
              rw [hmemf] at hb
              rcases hb with hb | hb
              · simp only [List.mem_cons] at hb
                rcases hb with hb | hb
                · exact hc.emb_ne_b par hu hb.symm
                · rw [hmem1] at hb
                  rcases hb with hb | hb
                  · exact hbv hb
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                    rcases hb with hb | hb
                    · exact hc.emb_ne_b v' hv' hb.symm
                    · exact hc.emb_ne_b par hu hb.symm
              · exact hbr hb
            · rw [hmemf]; exact Or.inl (List.mem_cons_self ..)
            · intro x hx z hsubz hz
              rcases List.mem_cons.mp hx with rfl | hx
              · rw [hmemf]; exact Or.inl (List.mem_cons_of_mem _ ((hmem1 _).mpr (Or.inl (hsubv z hsubz hz))))
              · rw [hmemf]; exact Or.inr (hcr x hx z hsubz hz)
    obtain ⟨w, htr, hl, hb, hmu, hch⟩ := hfold (M.children u) (fun _ h => h)
    refine ⟨w, htr, hl, hb, fun z hsub hz => ?_⟩
    cases hsub with
    | refl => exact hmu
    | @step _ v _ p q hpar huv hsubv =>
      have hv : v < M.sz := by
        by_contra hge
        have hnone : M.nodes[v]? = none := List.getElem?_eq_none (by simp [GMap.sz] at hge ⊢; omega)
        simp [hnone] at hpar
      have hmem : (v, p, q) ∈ M.children u := by
        simp only [GMap.children, List.mem_filterMap, List.mem_range]
        exact ⟨v, hv, by simp [hpar, huv]⟩
      exact hch (v, p, q) hmem z hsubv hz

/-- When `M.sz = |V| - 1`, `M.tourPorts` is a `CoversSafe` walk from `h`. -/
theorem coversSafe_of_sz {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    {G : PortGraph V D} {h b : V} {M : GMap D} {emb : ℕ → V}
    (hc : MapCorrect G h b M emb) (hsz : M.sz = Fintype.card V - 1) :
    CoversSafe (net G) b h M.tourPorts := by
  obtain ⟨w, htr, -, hb, hsub⟩ := dfsTourAux_spec hc M.sz 0 hc.sz_pos (by omega)
  rw [hc.emb_zero] at htr
  refine ⟨w, htr, hb, fun y hy => ?_⟩
  -- `emb` maps `Fin M.sz` injectively into `Finset.univ.erase b`, which has cardinality `|V| - 1 = M.sz`.
  let S : Finset V := (Finset.univ : Finset (Fin M.sz)).image (fun i => emb i.val)
  have hSsub : S ⊆ Finset.univ.erase b := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Finset.mem_erase.mpr ⟨hc.emb_ne_b i.val i.isLt, Finset.mem_univ _⟩
  have hScard : S.card = M.sz := by
    rw [Finset.card_image_of_injective _ (fun i j hij => Fin.ext (hc.emb_inj i.val i.isLt j.val j.isLt hij)),
      Finset.card_fin]
  have herase : (Finset.univ.erase b : Finset V).card = M.sz := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, hsz]
  have hSeq : S = Finset.univ.erase b := Finset.eq_of_subset_of_card_le hSsub (by omega)
  have hyS : y ∈ S := by rw [hSeq]; exact Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hyS
  obtain ⟨i, rfl⟩ := hyS
  exact hsub i.val (inSubtree_zero hc i.val i.isLt) i.isLt

/-- In a 2-connected graph, if `M.sz < |V| - 1`, there is an unresolved port of `M` leading to a
safe node outside `M`. -/
theorem exists_unres_safe_edge {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    {G : PortGraph V D} {h b : V} {M : GMap D} {emb : ℕ → V}
    (hc : MapCorrect G h b M emb) (h2 : TwoConnected G) (hsz : M.sz < Fintype.card V - 1) :
    ∃ u p, (u, p) ∈ M.unres ∧ G.nbr (emb u) p ≠ b ∧ ∀ v < M.sz, emb v ≠ G.nbr (emb u) p := by
  let S : Finset V := (Finset.univ : Finset (Fin M.sz)).image (fun i => emb i.val)
  have hScard : S.card ≤ M.sz := (Finset.card_image_le).trans (by simp)
  have herase : M.sz < (Finset.univ.erase b : Finset V).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]; exact hsz
  have hne : ((Finset.univ.erase b : Finset V) \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ.erase b ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨y, hy⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_erase] at hy
  obtain ⟨⟨hyb, -⟩, hyS⟩ := hy
  have hpath := h2.2 b h y (by rw [← hc.emb_zero]; exact hc.emb_ne_b 0 hc.sz_pos) hyb
  have hhS : h ∈ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨0, hc.sz_pos⟩, hc.emb_zero⟩
  -- Walk along the path in G \ {b} to find the first edge leaving S
  have hcross : ∀ x z, Relation.ReflTransGen (fun a c => a ≠ b ∧ c ≠ b ∧ Adj G a c) x z →
      x ∈ S → z ∉ S → ∃ a c, a ∈ S ∧ c ∉ S ∧ c ≠ b ∧ Adj G a c := by
    intro x z hp
    induction hp with
    | refl => intro hx hnx; exact absurd hx hnx
    | @tail m z' _ hstep ih =>
      intro hx hnz
      by_cases hm : m ∈ S
      · exact ⟨m, z', hm, hnz, hstep.2.1, hstep.2.2⟩
      · exact ih hx hm
  obtain ⟨a, c, haS, hcS, hcb, ⟨p, hp, hnbr⟩⟩ := hcross h y hpath hhS hyS
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at haS
  obtain ⟨⟨u, hu⟩, rfl⟩ := haS
  have hnot_in : ∀ v < M.sz, emb v ≠ G.nbr (emb u) p := by
    intro v hv heq
    rw [hnbr] at heq
    apply hcS
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨v, hv⟩, heq⟩
  have hnot_res : M.isRes u p = false := by
    rw [Bool.eq_false_iff]
    intro hres
    simp only [GMap.isRes, List.any_eq_true, decide_eq_true_eq] at hres
    obtain ⟨e, he, he1⟩ := hres
    obtain ⟨-, hv, -, hnbr', -⟩ := hc.res_spec e he
    rw [he1] at hnbr'
    exact hnot_in e.2.1 hv hnbr'.symm
  refine ⟨u, p, ?_, by rw [hnbr]; exact hcb, hnot_in⟩
  simp only [GMap.unres, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact ⟨u, hu, p, ⟨by rw [hc.deg_eq u hu]; exact hp, hnot_res⟩, rfl⟩

/-- Length of `dfsTourAux`: `2 * (number of strict descendants)`. In particular, `M.tour.length = 2 * (M.sz - 1)`. -/
lemma tour_length {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) :
    M.tour.length = 2 * (M.sz - 1) := by
  classical
  -- Every node v ∈ {1, ..., M.sz - 1} appears in `M.children u` for a unique u < v.
  have haux : ∀ fuel u, u < M.sz → M.sz - u ≤ fuel →
      (M.dfsTourAux fuel u).length =
        2 * ((Finset.range M.sz).filter (fun v => u < v ∧ InSubtree M u v)).card := by
    intro fuel
    induction fuel with
    | zero => intro u hu hle; omega
    | succ fuel ih =>
      intro u hu hle
      simp only [GMap.dfsTourAux, List.length_flatMap]
      -- Each child c = (v, _, _) contributes 2 + (dfsTourAux fuel v).length = 2 * (1 + |subtree(v) \ {v}|)
      have hch_nodup : (M.children u).Nodup := by
        unfold GMap.children
        refine List.Nodup.filterMap ?_ (List.nodup_range)
        intro a b c ha hb
        cases hpa : M.nodes[a]?.bind NodeInfo.par <;> simp [hpa] at ha
        cases hpb : M.nodes[b]?.bind NodeInfo.par <;> simp [hpb] at hb
        obtain ⟨-, ha'⟩ := ha
        obtain ⟨-, hb'⟩ := hb
        rw [← ha'] at hb'
        exact (Prod.mk.inj hb').1.symm
      -- Partition `S u = {v < M.sz | u < v ∧ InSubtree M u v}` by immediate child of u
      let childSet (v : ℕ) : Finset ℕ := (Finset.range M.sz).filter (fun w => InSubtree M v w)
      have hterm : ∀ c ∈ M.children u,
          ((c.2.1, c.1) :: M.dfsTourAux fuel c.1 ++ [(c.2.2, u)]).length =
            2 * (childSet c.1).card := by
        intro ⟨v, pd, qu⟩ hmem
        simp only [GMap.children, List.mem_filterMap, List.mem_range] at hmem
        obtain ⟨v', hv', hmatch⟩ := hmem
        cases hpar : M.nodes[v']?.bind NodeInfo.par with
        | none => simp [hpar] at hmatch
        | some t =>
          simp only [hpar] at hmatch
          split_ifs at hmatch with hpu
          · simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
            obtain ⟨rfl, rfl, rfl⟩ := hmatch
            have hlen := ih v' hv' (by omega)
            have hsplit : childSet v' = insert v' ((Finset.range M.sz).filter (fun w => v' < w ∧ InSubtree M v' w)) := by
              ext w
              simp only [childSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
              constructor
              · intro ⟨hw, hsub⟩
                cases hsub with
                | refl => exact Or.inl rfl
                | @step _ c _ _ _ _ hvc hsubc =>
                  right
                  have hle_sub : ∀ a b, InSubtree M a b → a ≤ b := by
                    intro a b hab
                    induction hab with
                    | refl => exact le_rfl
                    | step _ hlt _ ih' => omega
                  exact ⟨hw, lt_of_lt_of_le hvc (hle_sub _ _ hsubc), .step ‹_› hvc hsubc⟩
              · rintro (rfl | ⟨hw, _, hsub⟩)
                · exact ⟨hv', .refl _⟩
                · exact ⟨hw, hsub⟩
            have hnotmem : v' ∉ (Finset.range M.sz).filter (fun w => v' < w ∧ InSubtree M v' w) := by
              simp
            rw [hsplit, Finset.card_insert_of_notMem hnotmem]
            simp only [List.length_cons, List.length_append, List.length_nil, hlen]
            omega
      -- Sum over M.children u
      have hsum : ((M.children u).map fun (v, p_down, q_up) =>
          ((p_down, v) :: M.dfsTourAux fuel v ++ [(q_up, u)]).length).sum =
          ∑ c ∈ (M.children u).toFinset, 2 * (childSet c.1).card := by
        have hmap : ((M.children u).map fun (v, p_down, q_up) =>
            ((p_down, v) :: M.dfsTourAux fuel v ++ [(q_up, u)]).length) =
            (M.children u).map (fun c => 2 * (childSet c.1).card) :=
          List.map_congr_left fun c hc => by rcases c with ⟨v, pd, qu⟩; exact hterm (v, pd, qu) hc
        rw [hmap, List.sum_toFinset _ hch_nodup]
      rw [hsum, ← Finset.mul_sum]
      congr 1
      -- BiUnion of childSet c.1 over c ∈ M.children u equals {v < M.sz | u < v ∧ InSubtree M u v}
      have hdisj : ((M.children u).toFinset : Set (ℕ × Fin D × Fin D)).PairwiseDisjoint (fun c => childSet c.1) := by
        intro c₁ hc₁ c₂ hc₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [childSet, Finset.mem_filter, Finset.mem_range] at hw₁ hw₂
        -- Uniqueness of ancestor path in tree!
        -- Each node has one parent, so `w` is not below two distinct children of `u`.
        have huniq : ∀ x y₁ y₂ p₁ q₁ p₂ q₂,
            M.nodes[y₁]?.bind NodeInfo.par = some (u, p₁, q₁) → u < y₁ → InSubtree M y₁ x →
            M.nodes[y₂]?.bind NodeInfo.par = some (u, p₂, q₂) → u < y₂ → InSubtree M y₂ x →
            y₁ = y₂ := by
          intro x
          induction x using Nat.strong_induction_on with
          | h x ihx =>
            intro y₁ y₂ p₁ q₁ p₂ q₂ hp₁ hlt₁ hs₁ hp₂ hlt₂ hs₂
            cases hs₁ with
            | refl =>
              cases hs₂ with
              | refl => rfl
              | @step _ z _ pz qz hpz hltz hsz =>
                -- y₁ has parent u, and also z ≤ x = y₁ with parent y₂ > u!
                have hle_sub : ∀ a b, InSubtree M a b → a ≤ b := by
                  intro a b hab; induction hab with | refl => exact le_rfl | step _ h _ ih' => omega
                -- If x = z, then x has parent y₂ ≠ u; if z < x, x has parent ≥ z > y₂ > u, contradicting parent u!
                have hpar_gt : ∀ a b, InSubtree M a b → a < b →
                    ∃ pa qa pr, M.nodes[b]?.bind NodeInfo.par = some (pr, pa, qa) ∧ a ≤ pr := by
                  intro a b hab
                  induction hab with
                  | refl => intro h; omega
                  | @step a' c' b' pa' qa' hpc hlt' hcb ih' =>
                    intro _
                    cases hcb with
                    | refl => exact ⟨pa', qa', a', hpc, le_rfl⟩
                    | @step _ d' _ pd' qd' hpd hltd hdb =>
                      obtain ⟨pa, qa, pr, hpr, hge⟩ := ih' (lt_of_lt_of_le hltd (hle_sub _ _ hdb))
                      exact ⟨pa, qa, pr, hpr, by omega⟩
                obtain ⟨pa, qa, pr, hpr, hge⟩ := hpar_gt y₂ x (.step hpz hltz hsz) (lt_of_lt_of_le hltz (hle_sub _ _ hsz))
                rw [hp₁] at hpr; simp at hpr; omega
            | @step _ z₁ _ pz₁ qz₁ hpz₁ hltz₁ hsz₁ =>
              cases hs₂ with
              | refl =>
                have hle_sub : ∀ a b, InSubtree M a b → a ≤ b := by
                  intro a b hab; induction hab with | refl => exact le_rfl | step _ h _ ih' => omega
                have hpar_gt : ∀ a b, InSubtree M a b → a < b →
                    ∃ pa qa pr, M.nodes[b]?.bind NodeInfo.par = some (pr, pa, qa) ∧ a ≤ pr := by
                  intro a b hab
                  induction hab with
                  | refl => intro h; omega
                  | @step a' c' b' pa' qa' hpc hlt' hcb ih' =>
                    intro _
                    cases hcb with
                    | refl => exact ⟨pa', qa', a', hpc, le_rfl⟩
                    | @step _ d' _ pd' qd' hpd hltd hdb =>
                      obtain ⟨pa, qa, pr, hpr, hge⟩ := ih' (lt_of_lt_of_le hltd (hle_sub _ _ hdb))
                      exact ⟨pa, qa, pr, hpr, by omega⟩
                obtain ⟨pa, qa, pr, hpr, hge⟩ := hpar_gt y₁ x (.step hpz₁ hltz₁ hsz₁) (lt_of_lt_of_le hltz₁ (hle_sub _ _ hsz₁))
                rw [hp₂] at hpr; simp at hpr; omega
              | @step _ z₂ _ pz₂ qz₂ hpz₂ hltz₂ hsz₂ =>
                -- Both y₁ < x and y₂ < x; step to parent of x!
                have hle_sub : ∀ a b, InSubtree M a b → a ≤ b := by
                  intro a b hab; induction hab with | refl => exact le_rfl | step _ h _ ih' => omega
                have hpar_step : ∀ a b, InSubtree M a b → a < b →
                    ∃ pr pa qa, M.nodes[b]?.bind NodeInfo.par = some (pr, pa, qa) ∧ pr < b ∧ InSubtree M a pr := by
                  intro a b hab
                  induction hab with
                  | refl => intro h; omega
                  | @step a' c' b' pa' qa' hpc hlt' hcb ih' =>
                    intro _
                    cases hcb with
                    | refl => exact ⟨a', pa', qa', hpc, hlt', .refl a'⟩
                    | @step _ d' _ pd' qd' hpd hltd hdb =>
                      obtain ⟨pr, pa, qa, hpr, hltb, hsub⟩ := ih' (lt_of_lt_of_le hltd (hle_sub _ _ hdb))
                      exact ⟨pr, pa, qa, hpr, hltb, .step hpc hlt' hsub⟩
                obtain ⟨pr₁, pa₁, qa₁, hpr₁, hlt₁', hsub₁'⟩ :=
                  hpar_step y₁ x (.step hpz₁ hltz₁ hsz₁) (lt_of_lt_of_le hltz₁ (hle_sub _ _ hsz₁))
                obtain ⟨pr₂, pa₂, qa₂, hpr₂, _, hsub₂'⟩ :=
                  hpar_step y₂ x (.step hpz₂ hltz₂ hsz₂) (lt_of_lt_of_le hltz₂ (hle_sub _ _ hsz₂))
                rw [hpr₁] at hpr₂; simp only [Option.some.injEq, Prod.mk.injEq] at hpr₂
                obtain ⟨rfl, -, -⟩ := hpr₂
                exact ihx pr₁ hlt₁' y₁ y₂ p₁ q₁ p₂ q₂ hp₁ hlt₁ hsub₁' hp₂ hlt₂ hsub₂'
        have hm₁ := List.mem_toFinset.mp hc₁
        have hm₂ := List.mem_toFinset.mp hc₂
        simp only [GMap.children, List.mem_filterMap, List.mem_range] at hm₁ hm₂
        obtain ⟨v₁, -, h1⟩ := hm₁
        obtain ⟨v₂, -, h2⟩ := hm₂
        cases hp₁ : M.nodes[v₁]?.bind NodeInfo.par with
        | none => simp [hp₁] at h1
        | some t₁ =>
          rcases t₁ with ⟨par₁, p₁, q₁⟩
          simp [hp₁] at h1
          cases hp₂ : M.nodes[v₂]?.bind NodeInfo.par with
          | none => simp [hp₂] at h2
          | some t₂ =>
            rcases t₂ with ⟨par₂, p₂, q₂⟩
            simp [hp₂] at h2
            obtain ⟨⟨rfl, hlt₁⟩, hc₁_eq⟩ := h1
            obtain ⟨⟨rfl, hlt₂⟩, hc₂_eq⟩ := h2
            subst hc₁_eq; subst hc₂_eq
            have heq := huniq w v₁ v₂ p₁ q₁ p₂ q₂ hp₁ hlt₁ hw₁.2 hp₂ hlt₂ hw₂.2
            subst heq
            rw [hp₁] at hp₂; simp only [Option.some.injEq, Prod.mk.injEq] at hp₂
            obtain ⟨-, rfl, rfl⟩ := hp₂
            exact hne rfl
      rw [← Finset.card_biUnion hdisj]
      congr 1
      ext w
      simp only [Finset.mem_biUnion, List.mem_toFinset, childSet, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨v, p, q⟩, hch, hw, hsub⟩
        simp only [GMap.children, List.mem_filterMap, List.mem_range] at hch
        obtain ⟨v', -, hmatch⟩ := hch
        cases hp : M.nodes[v']?.bind NodeInfo.par with
        | none => simp [hp] at hmatch
        | some t =>
          rcases t with ⟨par, pd, qu⟩
          simp only [hp] at hmatch
          split_ifs at hmatch with hpu
          · simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
            obtain ⟨rfl, rfl, rfl⟩ := hmatch
            obtain ⟨rfl, hlt⟩ := hpu
            have hle_sub : ∀ a b, InSubtree M a b → a ≤ b := by
              intro a b hab; induction hab with | refl => exact le_rfl | step _ h _ ih' => omega
            exact ⟨hw, lt_of_lt_of_le hlt (hle_sub _ _ hsub), .step hp hlt hsub⟩
      · rintro ⟨hw, hlt, hsub⟩
        cases hsub with
        | refl => omega
        | @step _ v _ p q hpar huv hsubv =>
          have hv : v < M.sz := by
            by_contra hge
            have hnone : M.nodes[v]? = none := List.getElem?_eq_none (by simp [GMap.sz] at hge ⊢; omega)
            simp [hnone] at hpar
          refine ⟨(v, p, q), ?_, hw, hsubv⟩
          simp only [GMap.children, List.mem_filterMap, List.mem_range]
          exact ⟨v, hv, by simp [hpar, huv]⟩
  have h0 := haux M.sz 0 hc.sz_pos (by omega)
  unfold GMap.tour
  rw [h0]
  congr 1
  have hfilt : (Finset.range M.sz).filter (fun v => 0 < v ∧ InSubtree M 0 v) =
      (Finset.range M.sz).erase 0 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hv, hpos, -⟩; exact ⟨by omega, hv⟩
    · rintro ⟨hne, hv⟩; exact ⟨hv, by omega, inSubtree_zero hc v hv⟩
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_range.mpr hc.sz_pos), Finset.card_range]

/-- Every node in a 2-connected simple graph has degree at least 2, so `n ≤ edges`. -/
lemma size_le_edges (w : GraphInst) : w.n ≤ edges .arbitrary w := by
  have hdeg : ∀ x : Fin w.n, 2 ≤ w.G.degree x := by
    intro x
    have h3 : 3 ≤ w.n := by simpa using w.twoConnected.1
    -- Pick two distinct nodes y, z ≠ x
    have hcard : 2 ≤ (Finset.univ.erase x : Finset (Fin w.n)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase x : Finset (Fin w.n)).card)
    rw [Finset.mem_erase] at hy hz
    -- In G \ {y}, x connects to z, so x has some neighbour a ≠ y
    have hp1 := w.twoConnected.2 y x z (Ne.symm hy.1) (Ne.symm hyz)
    have hnbr1 : ∃ p₁ : Fin w.D, p₁.val < w.G.degree x ∧ w.G.nbr x p₁ ≠ y := by
      rcases Relation.ReflTransGen.cases_head hp1 with rfl | ⟨a, hstep, -⟩
      · exact absurd rfl hz.1.symm
      · obtain ⟨-, ha, p₁, hp₁, hna⟩ := hstep
        exact ⟨p₁, hp₁, by rw [hna]; exact ha⟩
    obtain ⟨p₁, hp₁, hne₁⟩ := hnbr1
    have hp2 := w.twoConnected.2 (w.G.nbr x p₁) x y
      (Ne.symm (w.noLoops x p₁ hp₁)) (Ne.symm hne₁)
    have hnbr2 : ∃ p₂ : Fin w.D, p₂.val < w.G.degree x ∧ w.G.nbr x p₂ ≠ w.G.nbr x p₁ := by
      rcases Relation.ReflTransGen.cases_head hp2 with rfl | ⟨a, hstep, -⟩
      · exact absurd rfl hy.1.symm
      · obtain ⟨-, ha, p₂, hp₂, hna⟩ := hstep
        exact ⟨p₂, hp₂, by rw [hna]; exact ha⟩
    obtain ⟨p₂, hp₂, hne₂⟩ := hnbr2
    have hpne : p₁ ≠ p₂ := fun heq => hne₂ (by rw [heq])
    have : p₁.val ≠ p₂.val := fun h => hpne (Fin.ext h)
    omega
  change w.n ≤ (∑ x : Fin w.n, w.G.degree x) / 2
  have hsum : 2 * w.n ≤ ∑ x : Fin w.n, w.G.degree x := by
    calc 2 * w.n = ∑ _x : Fin w.n, 2 := by simp [mul_comm]
      _ ≤ ∑ x : Fin w.n, w.G.degree x := Finset.sum_le_sum fun x _ => hdeg x
  omega

/-! ## Part 2b: `TourValid`, `resSet`, and deterministic 1-agent runs -/

/-- Step-by-step validity of a tour `ts` from `cur` to `target` in `M`. -/
def TourValidTo {V : Type*} {D : ℕ} (G : PortGraph V D) (M : GMap D) (emb : ℕ → V) :
    ℕ → ℕ → List (Fin D × ℕ) → Prop
  | cur, target, [] => cur = target
  | cur, target, (p, v) :: rest =>
      cur < M.sz ∧ v < M.sz ∧ p.val < G.degree (emb cur) ∧
      G.nbr (emb cur) p = emb v ∧ TourValidTo G M emb v target rest

/-- A valid tour from `a` to `b` followed by a valid tour from `b` to `c` is a valid tour from `a` to `c`.
`h₁` and `h₂` are `TourValidTo` witnesses for `ts₁` and `ts₂`; the conclusion is `TourValidTo G M emb a c (ts₁ ++ ts₂)`. -/
lemma tourValidTo_append {V : Type*} {D : ℕ} {G : PortGraph V D} {M : GMap D} {emb : ℕ → V}
    {a b c : ℕ} {ts₁ ts₂ : List (Fin D × ℕ)}
    (h₁ : TourValidTo G M emb a b ts₁) (h₂ : TourValidTo G M emb b c ts₂) :
    TourValidTo G M emb a c (ts₁ ++ ts₂) := by
  induction ts₁ generalizing a with
  | nil => simp only [TourValidTo] at h₁; subst h₁; exact h₂
  | cons x rest ih =>
    rcases x with ⟨p, v⟩
    obtain ⟨ha, hv, hp, hnbr, hrest⟩ := h₁
    exact ⟨ha, hv, hp, hnbr, ih hrest⟩

/-- With enough fuel, `M.dfsTourAux fuel u` is a valid round tour from `u` back to `u`, and it visits every mapped index in the subtree of `u`.
The hypotheses are `hc : MapCorrect G h b M emb`, `u < M.sz` and `M.sz - u ≤ fuel`; the second conclusion gives, for each `v` with `InSubtree M u v` and `v < M.sz`, either `v = u` or some port `p` with `(p, v)` occurring in the tour. -/
lemma dfsTourAux_valid {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) :
    ∀ fuel u, u < M.sz → M.sz - u ≤ fuel →
      TourValidTo G M emb u u (M.dfsTourAux fuel u) ∧
      ∀ v, InSubtree M u v → v < M.sz → v = u ∨ ∃ p, (p, v) ∈ M.dfsTourAux fuel u := by
  intro fuel
  induction fuel with
  | zero => intro u hu hle; omega
  | succ fuel ih =>
    intro u hu hle
    simp only [GMap.dfsTourAux]
    have hfold : ∀ cs : List (ℕ × Fin D × Fin D),
        (∀ c ∈ cs, c ∈ M.children u) →
        TourValidTo G M emb u u (cs.flatMap fun (v, p_down, q_up) =>
          (p_down, v) :: M.dfsTourAux fuel v ++ [(q_up, u)]) ∧
        ∀ c ∈ cs, ∀ z, InSubtree M c.1 z → z < M.sz →
          ∃ p, (p, z) ∈ (cs.flatMap fun (v, p_down, q_up) =>
            (p_down, v) :: M.dfsTourAux fuel v ++ [(q_up, u)]) := by
      intro cs hcs
      induction cs with
      | nil => exact ⟨rfl, by simp⟩
      | cons c cs' ihc =>
        obtain ⟨v, p_down, q_up⟩ := c
        have hmem_c : (v, p_down, q_up) ∈ M.children u := hcs _ (List.mem_cons_self ..)
        simp only [GMap.children, List.mem_filterMap, List.mem_range] at hmem_c
        obtain ⟨v', hv', hmatch⟩ := hmem_c
        cases hpar : M.nodes[v']?.bind NodeInfo.par with
        | none => simp [hpar] at hmatch
        | some t =>
          rcases t with ⟨par, pd, qu⟩
          simp only [hpar] at hmatch
          split_ifs at hmatch with hpu
          · simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
            obtain ⟨rfl, rfl, rfl⟩ := hmatch
            obtain ⟨rfl, huv⟩ := hpu
            obtain ⟨u0, p0, q0, hpar0, _, hp0, hnbr0, hrev0⟩ := hc.par_spec v' hv' (by omega)
            rw [hpar] at hpar0
            simp only [Option.some.injEq, Prod.mk.injEq] at hpar0
            obtain ⟨rfl, rfl, rfl⟩ := hpar0
            obtain ⟨hval_v, hvis_v⟩ := ih v' hv' (by omega)
            obtain ⟨hval_r, hvis_r⟩ := ihc (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
            have hq0 : qu.val < G.degree (emb v') := by
              rw [← hrev0, ← hnbr0]; exact G.rev_valid _ _ hp0
            have hnbr_back : G.nbr (emb v') qu = emb par := by
              rw [← hrev0, ← hnbr0]; exact G.rev_spec _ _ hp0
            have hback : TourValidTo G M emb v' par [(qu, par)] := ⟨hv', hu, hq0, hnbr_back, rfl⟩
            have hseg : TourValidTo G M emb par par ((pd, v') :: M.dfsTourAux fuel v' ++ [(qu, par)]) :=
              ⟨hu, hv', hp0, hnbr0, tourValidTo_append hval_v hback⟩
            refine ⟨?_, ?_⟩
            · simpa [List.flatMap_cons] using tourValidTo_append hseg hval_r
            · intro x hx z hsubz hz
              rcases List.mem_cons.mp hx with rfl | hx
              · rcases hvis_v z hsubz hz with rfl | ⟨p, hp⟩
                · exact ⟨pd, by rw [List.flatMap_cons]; exact List.mem_append_left _ (List.mem_cons_self ..)⟩
                · exact ⟨p, by rw [List.flatMap_cons]; exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp))⟩
              · obtain ⟨p, hp⟩ := hvis_r x hx z hsubz hz
                exact ⟨p, by rw [List.flatMap_cons]; exact List.mem_append_right _ hp⟩
    obtain ⟨hval, hvis⟩ := hfold (M.children u) (fun _ h => h)
    refine ⟨hval, fun z hsub hz => ?_⟩
    cases hsub with
    | refl => exact Or.inl rfl
    | @step _ v _ p q hpar huv hsubv =>
      have hv : v < M.sz := by
        by_contra hge
        have hnone : M.nodes[v]? = none := List.getElem?_eq_none (by simp [GMap.sz] at hge ⊢; omega)
        simp [hnone] at hpar
      have hmem : (v, p, q) ∈ M.children u := by
        simp only [GMap.children, List.mem_filterMap, List.mem_range]
        exact ⟨v, hv, by simp [hpar, huv]⟩
      exact Or.inr (hvis (v, p, q) hmem z hsubv hz)

/-- The full tour `M.tour` is a valid round tour from the root `0` back to `0` in a correct map.
This is the validity half of `dfsTourAux_valid`, instantiated with fuel `M.sz`. -/
lemma tour_valid {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) :
    TourValidTo G M emb 0 0 M.tour :=
  (dfsTourAux_valid hc M.sz 0 hc.sz_pos (by omega)).1

/-- The full tour `M.tour` visits every mapped index `u < M.sz` in a correct map.
The conclusion is `u = 0` or some port `p` with `(p, u) ∈ M.tour`; the non-root case uses `inSubtree_zero` and the visiting half of `dfsTourAux_valid`. -/
lemma tour_visits {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) :
    ∀ u < M.sz, u = 0 ∨ ∃ p, (p, u) ∈ M.tour :=
  fun u hu => (dfsTourAux_valid hc M.sz 0 hc.sz_pos (by omega)).2 u (inSubtree_zero hc u hu) hu

/-- The finset of resolved directed ports `(u, p)` of `M`. -/
def resSet {D : ℕ} (M : GMap D) : Finset (ℕ × Fin D) :=
  (M.res.map Prod.fst).toFinset

/-- Membership in the resolved-port finset `resSet M` is exactly the `isRes` test.
`(u, p) ∈ resSet M` holds if and only if `M.isRes u p = true`. -/
lemma mem_resSet_iff {D : ℕ} (M : GMap D) (u : ℕ) (p : Fin D) :
    (u, p) ∈ resSet M ↔ M.isRes u p = true := by
  simp [resSet, GMap.isRes]

/-- In a correct map, the number of resolved directed ports is at most the total degree in the underlying graph.
`resSet M` injects via `emb` into the valid directed ports of `G`, and `hc.res_spec` bounds each resolved port by `G.degree` of its source, giving `(resSet M).card ≤ ∑ x : V, G.degree x`. -/
lemma resSet_card_le {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    {G : PortGraph V D} {h b : V} {M : GMap D} {emb : ℕ → V}
    (hc : MapCorrect G h b M emb) :
    (resSet M).card ≤ ∑ x : V, G.degree x := by
  let f : ℕ × Fin D → V × Fin D := fun e => (emb e.1, e.2)
  have hinj : Set.InjOn f (resSet M : Set (ℕ × Fin D)) := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_coe, resSet, List.mem_toFinset, List.mem_map] at he₁ he₂
    obtain ⟨r₁, hr₁, rfl⟩ := he₁
    obtain ⟨r₂, hr₂, rfl⟩ := he₂
    have h1 := (hc.res_spec r₁ hr₁).1
    have h2 := (hc.res_spec r₂ hr₂).1
    obtain ⟨hveq, hpeq⟩ := Prod.mk.inj heq
    exact Prod.ext (hc.emb_inj _ h1 _ h2 hveq) hpeq
  let T : Finset (V × Fin D) :=
    Finset.univ.biUnion fun x : V =>
      (Finset.univ.filter (fun p : Fin D => p.val < G.degree x)).image (x, ·)
  have hsub : (resSet M).image f ⊆ T := by
    intro y hy
    simp only [Finset.mem_image, resSet, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hy
    obtain ⟨-, -, hp, -, -⟩ := hc.res_spec r hr
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter]
    exact ⟨emb r.1.1, r.1.2, hp, rfl⟩
  have hTcard : T.card ≤ ∑ x : V, G.degree x := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (Finset.card_image_le).trans ?_
    have hle : (Finset.univ.filter (fun p : Fin D => p.val < G.degree x)).card ≤
        (Finset.range (G.degree x)).card := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
      · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hp)
      · intro a _ b _ hab; exact Fin.ext hab
    simpa using hle
  calc (resSet M).card = ((resSet M).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ x : V, G.degree x := hTcard

/-- Deterministic 1-agent step and run (ignoring `false` schedule events). -/
noncomputable def detStep {V S W : Type*} {D : ℕ} (N : Net V D) (b : V) (Q : Protocol S W D)
    (c : Config V S W D 1) : Config V S W D 1 :=
  step N b Q c (0, true)

/-- The deterministic one-agent run of `Q` in network `N` with black hole `b`, starting from `h`.
At time `0` it is `Papers.BlackHoleModel.init Q h`; each later step applies `detStep`, i.e. one activation of agent `0` with a `true` schedule event. -/
noncomputable def detRun {V S W : Type*} {D : ℕ} (N : Net V D) (b h : V) (Q : Protocol S W D) :
    ℕ → Config V S W D 1
  | 0 => Papers.BlackHoleModel.init Q h
  | t + 1 => detStep N b Q (detRun N b h Q t)

/-- The number of moves made by `detRun N b h Q` during the first `T` steps.
It counts the times `t < T` at which the configuration changes by a move of agent `0`, as tested by `IsMove`. -/
noncomputable def detMoves {V S W : Type*} {D : ℕ} (N : Net V D) (b h : V) (Q : Protocol S W D)
    (T : ℕ) : ℕ := by
  classical
  exact ((Finset.range T).filter (fun t =>
    IsMove (detRun N b h Q t) (detRun N b h Q (t + 1)) 0)).card

def activeCount (σ : ℕ → Fin 1 × Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => activeCount σ t + if (σ t).2 then 1 else 0

lemma run_eq_detRun {V S W : Type*} {D : ℕ} (N : Net V D) (b h : V) (Q : Protocol S W D)
    (σ : ℕ → Fin 1 × Bool) :
    ∀ T, run N b h Q σ T = detRun N b h Q (activeCount σ T) ∧
      movesBefore N b h Q σ T = detMoves N b h Q (activeCount σ T) := by
  classical
  intro T
  induction T with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [movesBefore, detMoves, activeCount, Finset.range_zero, Finset.filter_empty,
      Finset.card_empty]
  | succ T ih =>
    obtain ⟨hr, hm⟩ := ih
    have hfin0 : (σ T).1 = 0 := Subsingleton.elim _ _
    cases hfl : (σ T).2 with
    | false =>
      have hact : activeCount σ (T + 1) = activeCount σ T := by simp [activeCount, hfl]
      have hst : run N b h Q σ (T + 1) = run N b h Q σ T := by
        change step N b Q (run N b h Q σ T) (σ T) = _
        simp [step, hfl]
      refine ⟨by rw [hst, hact, hr], ?_⟩
      rw [hact, ← hm]
      unfold movesBefore
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnot : ¬ IsMove (run N b h Q σ T) (run N b h Q σ (T + 1)) (σ T).1 := by
        rw [hst]; rintro ⟨h1, p, h2⟩; rw [h1] at h2; cases h2
      simp [hnot]
    | true =>
      have hact : activeCount σ (T + 1) = activeCount σ T + 1 := by simp [activeCount, hfl]
      have hst : run N b h Q σ (T + 1) = detRun N b h Q (activeCount σ T + 1) := by
        change step N b Q (run N b h Q σ T) (σ T) = detStep N b Q (detRun N b h Q (activeCount σ T))
        rw [hr, detStep]
        have hσeq : σ T = (0, true) := Prod.ext hfin0 hfl
        rw [hσeq]
      refine ⟨by rw [hst, hact], ?_⟩
      rw [hact]
      unfold movesBefore detMoves
      rw [Finset.range_add_one, Finset.filter_insert, Finset.range_add_one, Finset.filter_insert]
      have hiff : IsMove (run N b h Q σ T) (run N b h Q σ (T + 1)) (σ T).1 ↔
          IsMove (detRun N b h Q (activeCount σ T)) (detRun N b h Q (activeCount σ T + 1)) 0 := by
        rw [hr, hst, hfin0]
      by_cases hmv : IsMove (detRun N b h Q (activeCount σ T)) (detRun N b h Q (activeCount σ T + 1)) 0
      · have hmv' : IsMove (run N b h Q σ T) (run N b h Q σ (T + 1)) (σ T).1 := hiff.mpr hmv
        have hnm1 : T ∉ (Finset.range T).filter (fun t =>
            IsMove (run N b h Q σ t) (run N b h Q σ (t + 1)) (σ t).1) := by simp
        have hnm2 : activeCount σ T ∉ (Finset.range (activeCount σ T)).filter (fun t =>
            IsMove (detRun N b h Q t) (detRun N b h Q (t + 1)) 0) := by simp
        simp only [hmv, hmv', ↓reduceIte, Finset.card_insert_of_notMem hnm1,
          Finset.card_insert_of_notMem hnm2]
        have : ((Finset.range T).filter (fun t =>
            IsMove (run N b h Q σ t) (run N b h Q σ (t + 1)) (σ t).1)).card =
            ((Finset.range (activeCount σ T)).filter (fun t =>
            IsMove (detRun N b h Q t) (detRun N b h Q (t + 1)) 0)).card := hm
        omega
      · have hmv' : ¬ IsMove (run N b h Q σ T) (run N b h Q σ (T + 1)) (σ T).1 := fun h => hmv (hiff.mp h)
        simp only [hmv, hmv', ↓reduceIte]
        exact hm

lemma activeCount_unbounded (σ : ℕ → Fin 1 × Bool) (hσ : Fair σ) :
    ∀ K, ∃ T, K ≤ activeCount σ T := by
  intro K
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hTT', hact⟩ := hσ 0 T
    have hmono : ∀ a b, a ≤ b → activeCount σ a ≤ activeCount σ b := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ih' => simp only [activeCount]; omega
    refine ⟨T' + 1, ?_⟩
    have h1 := hmono T T' hTT'
    have h2 : (σ T').2 = true := by rw [hact]
    simp only [activeCount, h2, ↓reduceIte]
    omega

/-! ## Part 3: Phase 2 (Lone explorer with `B` labels) -/

/-- Apply the results of a shallow round (`dg`, `tgt`, `atMap`) to update `M`. -/
def applyShallow {D : ℕ} (M : GMap D) (dg : List (ℕ × ℕ))
    (tgt : List ((ℕ × Fin D) × ℕ × Fin D)) (atMap : List (ℕ × ℕ)) : GMap D :=
  (tgt.foldl (fun (acc : GMap D × List (ℕ × ℕ)) entry =>
    let ((u, r), (c, q)) := entry
    let (M, am) := acc
    if M.isRes u r then (M, am)
    else match am.lookup c with
      | some v => (M.link u r v q, am)
      | none =>
        let (M', v) := M.add u r ((dg.lookup c).getD 0) q
        (M', (c, v) :: am)) (M, atMap)).1

/-- States of the Phase 2 lone explorer (`loneProto n B D`). -/
inductive LoneState (D : ℕ) where
  | init
  | roundStart (M : GMap D)
  | shWalk (M : GMap D) (remTour : List (Fin D × ℕ)) (curU : ℕ)
      (batchLeft : List (ℕ × Fin D)) (portsHere : List (Fin D))
      (nextLab : ℕ) (dg : List (ℕ × ℕ)) (tgt : List ((ℕ × Fin D) × ℕ × Fin D))
  | shAtTarget (M : GMap D) (remTour : List (Fin D × ℕ)) (curU : ℕ)
      (batchLeft : List (ℕ × Fin D)) (curPort : Fin D) (portsRest : List (Fin D))
      (nextLab : ℕ) (dg : List (ℕ × ℕ)) (tgt : List ((ℕ × Fin D) × ℕ × Fin D))
  | shScan (M : GMap D) (remTour : List (Fin D × ℕ)) (curU : ℕ)
      (dg : List (ℕ × ℕ)) (tgt : List ((ℕ × Fin D) × ℕ × Fin D)) (atMap : List (ℕ × ℕ))
  | dpLabel (M : GMap D) (remTour : List (Fin D × ℕ)) (curU : ℕ)
      (X : List ℕ) (nextLab : ℕ) (labMap : List (ℕ × ℕ))
  | dpWalk (M : GMap D) (remTour : List (Fin D × ℕ)) (curU : ℕ)
      (X : List ℕ) (doneX : List ℕ) (nextLab : ℕ) (labMap : List (ℕ × ℕ)) (newCnt : ℕ)
  | dpDFS (M : GMap D) (remTour : List (Fin D × ℕ)) (rootU : ℕ)
      (X : List ℕ) (doneX : List ℕ) (nextLab : ℕ) (labMap : List (ℕ × ℕ)) (newCnt : ℕ)
      (stk : List (ℕ × List (Fin D) × Option (Fin D)))
  | dpAtTarget (M : GMap D) (remTour : List (Fin D × ℕ)) (rootU : ℕ)
      (X : List ℕ) (doneX : List ℕ) (nextLab : ℕ) (labMap : List (ℕ × ℕ)) (newCnt : ℕ)
      (u : ℕ) (p : Fin D) (psRest : List (Fin D)) (ret : Option (Fin D))
      (stkRest : List (ℕ × List (Fin D) × Option (Fin D)))
  | cleanup (M : GMap D) (remTour : List (Fin D × ℕ))
  deriving DecidableEq

/-- Transition function of the Phase 2 lone explorer. -/
def loneAct (n B D : ℕ) : LoneState D → View ℕ D → LoneState D × ℕ × Action D
  | .init, v => (.roundStart (GMap.init v.deg), v.board, .wait)
  | .roundStart M, v =>
    if n - 1 ≤ M.sz then
      (.roundStart M, v.board, .stop M.tourPorts)
    else
      let un := M.unres
      let X := (un.map Prod.fst).dedup
      if B < X.length then
        let batch := un.take B
        let ports0 := (batch.filter (fun e => decide (e.1 = 0))).map Prod.snd
        let batchRest := batch.filter (fun e => !decide (e.1 = 0))
        (.shWalk M M.tour 0 batchRest ports0 0 [] [], v.board, .wait)
      else
        (.dpLabel M M.tour 0 X 0 [], v.board, .wait)
  | .shWalk M remTour curU batchLeft portsHere nextLab dg tgt, v =>
    match portsHere with
    | r :: rs =>
      if r.val < v.deg then
        (.shAtTarget M remTour curU batchLeft r rs nextLab dg tgt, v.board, .go r)
      else
        (.shWalk M remTour curU batchLeft rs nextLab dg tgt, v.board, .wait)
    | [] =>
      match remTour with
      | (p, u') :: rest =>
        let ports' := (batchLeft.filter (fun e => decide (e.1 = u'))).map Prod.snd
        let batch' := batchLeft.filter (fun e => !decide (e.1 = u'))
        (.shWalk M rest u' batch' ports' nextLab dg tgt, v.board, .go p)
      | [] =>
        (.shScan M M.tour 0 dg tgt [], v.board, .wait)
  | .shAtTarget M remTour curU batchLeft r rs nextLab dg tgt, v =>
    let q := v.entry.getD r
    if v.board = 0 then
      let c := nextLab + 1
      (.shWalk M remTour curU batchLeft rs c ((c, v.deg) :: dg) (((curU, r), (c, q)) :: tgt),
        c, .go q)
    else
      (.shWalk M remTour curU batchLeft rs nextLab dg (((curU, r), (v.board, q)) :: tgt),
        v.board, .go q)
  | .shScan M remTour curU dg tgt atMap, v =>
    let at' := if v.board ≠ 0 then (v.board, curU) :: atMap else atMap
    match remTour with
    | (p, u') :: rest =>
      (.shScan M rest u' dg tgt at', v.board, .go p)
    | [] =>
      let M' := applyShallow M dg tgt at'
      (.cleanup M' M'.tour, 0, .wait)
  | .dpLabel M remTour curU X nextLab labMap, v =>
    let (bd', nextLab', labMap') :=
      if curU ∈ X ∧ v.board = 0 then
        let c := nextLab + 1
        (c, c, (c, curU) :: labMap)
      else
        (v.board, nextLab, labMap)
    match remTour with
    | (p, u') :: rest =>
      (.dpLabel M rest u' X nextLab' labMap', bd', .go p)
    | [] =>
      (.dpWalk M M.tour 0 X [] nextLab' labMap' 0, bd', .wait)
  | .dpWalk M remTour curU X doneX nextLab labMap newCnt, v =>
    if curU ∈ X ∧ curU ∉ doneX ∧ M.sz < n - 1 ∧ newCnt < B then
      let ps := (List.finRange D).filter (fun p => decide (p.val < M.degOf curU))
      (.dpDFS M remTour curU X (curU :: doneX) nextLab labMap newCnt [(curU, ps, none)],
        v.board, .wait)
    else
      match remTour with
      | (p, u') :: rest =>
        (.dpWalk M rest u' X doneX nextLab labMap newCnt, v.board, .go p)
      | [] =>
        (.cleanup M M.tour, 0, .wait)
  | .dpDFS M remTour rootU X doneX nextLab labMap newCnt stk, v =>
    match stk with
    | [] =>
      (.dpWalk M remTour rootU X doneX nextLab labMap newCnt, v.board, .wait)
    | (u, ps, ret) :: rest =>
      if n - 1 ≤ M.sz ∨ B ≤ newCnt then
        match ret with
        | none => (.dpWalk M remTour rootU X doneX nextLab labMap newCnt, v.board, .wait)
        | some q => (.dpDFS M remTour rootU X doneX nextLab labMap newCnt rest, v.board, .go q)
      else
        match ps.dropWhile (fun p => M.isRes u p) with
        | [] =>
          match ret with
          | none => (.dpWalk M remTour rootU X doneX nextLab labMap newCnt, v.board, .wait)
          | some q => (.dpDFS M remTour rootU X doneX nextLab labMap newCnt rest, v.board, .go q)
        | p :: ps'' =>
          if p.val < v.deg then
            (.dpAtTarget M remTour rootU X doneX nextLab labMap newCnt u p ps'' ret rest,
              v.board, .go p)
          else
            (.dpDFS M remTour rootU X doneX nextLab labMap newCnt ((u, ps'', ret) :: rest),
              v.board, .wait)
  | .dpAtTarget M remTour rootU X doneX nextLab labMap newCnt u p ps'' ret rest, v =>
    let q := v.entry.getD p
    if v.board ≠ 0 then
      let vIdx := (labMap.lookup v.board).getD 0
      let M' := M.link u p vIdx q
      (.dpDFS M' remTour rootU X doneX nextLab labMap newCnt ((u, ps'', ret) :: rest),
        v.board, .go q)
    else
      let c := nextLab + 1
      let r := M.add u p v.deg q
      let psX := (List.finRange D).filter (fun r' => decide (r'.val < v.deg))
      (.dpDFS r.1 remTour rootU X doneX c ((c, r.2) :: labMap) (newCnt + 1)
          ((r.2, psX, some q) :: (u, ps'', ret) :: rest),
        c, .wait)
  | .cleanup M remTour, _ =>
    match remTour with
    | (p, _) :: rest => (.cleanup M rest, 0, .go p)
    | [] => (.roundStart M, 0, .wait)

/-- The Phase 2 lone explorer protocol. -/
def loneProto (n B D : ℕ) : Protocol (LoneState D) ℕ D where
  init _ := .init
  board0 := 0
  act := loneAct n B D

/-! ### Compositional Hoare logic (`DetReaches`) for deterministic 1-agent runs -/

section DetHoare
open Classical

noncomputable def detIter {V S W : Type*} {D : ℕ} (N : Net V D) (b : V) (Q : Protocol S W D)
    (c : Config V S W D 1) : ℕ → Config V S W D 1
  | 0 => c
  | t + 1 => detStep N b Q (detIter N b Q c t)

noncomputable def detIterMoves {V S W : Type*} {D : ℕ} (N : Net V D) (b : V) (Q : Protocol S W D)
    (c : Config V S W D 1) (T : ℕ) : ℕ :=
  ((Finset.range T).filter (fun t =>
    IsMove (detIter N b Q c t) (detIter N b Q c (t + 1)) 0)).card

lemma detIter_add {V S W : Type*} {D : ℕ} (N : Net V D) (b : V) (Q : Protocol S W D)
    (c : Config V S W D 1) (a k : ℕ) :
    detIter N b Q c (a + k) = detIter N b Q (detIter N b Q c a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change detStep N b Q (detIter N b Q c (a + k)) = detStep N b Q (detIter N b Q (detIter N b Q c a) k)
    rw [ih]

lemma detIterMoves_add {V S W : Type*} {D : ℕ} (N : Net V D) (b : V) (Q : Protocol S W D)
    (c : Config V S W D 1) (a k : ℕ) :
    detIterMoves N b Q c (a + k) =
      detIterMoves N b Q c a + detIterMoves N b Q (detIter N b Q c a) k := by
  classical
  induction k with
  | zero => simp [detIterMoves]
  | succ k ih =>
    unfold detIterMoves at ih ⊢
    rw [Nat.add_succ, Finset.range_add_one, Finset.filter_insert,
      Finset.range_add_one, Finset.filter_insert]
    have heq : detIter N b Q c (a + k) = detIter N b Q (detIter N b Q c a) k := detIter_add ..
    have heq1 : detIter N b Q c (a + k + 1) = detIter N b Q (detIter N b Q c a) (k + 1) :=
      detIter_add N b Q c a (k + 1)
    by_cases hmv : IsMove (detIter N b Q (detIter N b Q c a) k)
        (detIter N b Q (detIter N b Q c a) (k + 1)) 0
    · have hmv' : IsMove (detIter N b Q c (a + k)) (detIter N b Q c (a + k + 1)) 0 := by
        rw [heq, heq1]; exact hmv
      have hnm1 : a + k ∉ (Finset.range (a + k)).filter (fun t =>
          IsMove (detIter N b Q c t) (detIter N b Q c (t + 1)) 0) := by simp
      have hnm2 : k ∉ (Finset.range k).filter (fun t =>
          IsMove (detIter N b Q (detIter N b Q c a) t)
            (detIter N b Q (detIter N b Q c a) (t + 1)) 0) := by simp
      simp only [hmv, hmv', ↓reduceIte, Finset.card_insert_of_notMem hnm1,
        Finset.card_insert_of_notMem hnm2]
      omega
    · have hmv' : ¬ IsMove (detIter N b Q c (a + k)) (detIter N b Q c (a + k + 1)) 0 := by
        rw [heq, heq1]; exact hmv
      simp only [hmv, hmv', ↓reduceIte]
      exact ih

/-- Every node's label is `≤ bnd` and at most `bnd` nodes have a nonzero label. -/
def BoardOk {V : Type*} [Fintype V] (bd : V → ℕ) (bnd : ℕ) : Prop := by
  classical
  exact (∀ x, bd x ≤ bnd) ∧ (Finset.univ.filter (fun x => bd x ≠ 0)).card ≤ bnd

lemma boardOk_update_zero {V : Type*} [Fintype V] {bd : V → ℕ} {bnd : ℕ}
    (h : BoardOk bd bnd) (x : V) :
    BoardOk (Function.update bd x 0) bnd := by
  classical
  refine ⟨fun y => ?_, ?_⟩
  · by_cases hy : y = x
    · subst hy; simp
    · rw [Function.update_of_ne hy]; exact h.1 y
  · refine (Finset.card_le_card ?_).trans h.2
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    by_cases hyx : y = x
    · subst hyx; simp at hy
    · rwa [Function.update_of_ne hyx] at hy

def DetReaches {V S : Type*} [Fintype V] {D : ℕ} (N : Net V D) (b : V) (Q : Protocol S ℕ D)
    (bnd : ℕ) (c₀ : Config V S ℕ D 1) (P : Config V S ℕ D 1 → ℕ → Prop) : Prop :=
  ∃ k, (∀ j ≤ k, BoardOk (detIter N b Q c₀ j).board bnd) ∧
    P (detIter N b Q c₀ k) (detIterMoves N b Q c₀ k)

lemma detReaches_refl {V S : Type*} [Fintype V] {D : ℕ} {N : Net V D} {b : V} {Q : Protocol S ℕ D}
    {bnd : ℕ} {c₀ : Config V S ℕ D 1} {P : Config V S ℕ D 1 → ℕ → Prop}
    (hb : BoardOk c₀.board bnd) (hp : P c₀ 0) : DetReaches N b Q bnd c₀ P :=
  ⟨0, fun j hj => by obtain rfl : j = 0 := Nat.le_zero.mp hj; exact hb, by
    have h0 : detIterMoves N b Q c₀ 0 = 0 := by simp [detIterMoves]
    rw [h0]; exact hp⟩

lemma detReaches_weaken {V S : Type*} [Fintype V] {D : ℕ} {N : Net V D} {b : V} {Q : Protocol S ℕ D}
    {bnd : ℕ} {c₀ : Config V S ℕ D 1} {P₁ P₂ : Config V S ℕ D 1 → ℕ → Prop}
    (h : DetReaches N b Q bnd c₀ P₁) (himp : ∀ c mv, P₁ c mv → P₂ c mv) :
    DetReaches N b Q bnd c₀ P₂ := by
  obtain ⟨k, hb, hp⟩ := h
  exact ⟨k, hb, himp _ _ hp⟩

lemma detReaches_trans {V S : Type*} [Fintype V] {D : ℕ} {N : Net V D} {b : V} {Q : Protocol S ℕ D}
    {bnd : ℕ} {c₀ : Config V S ℕ D 1} {P₁ P₂ : Config V S ℕ D 1 → ℕ → Prop}
    (h₁ : DetReaches N b Q bnd c₀ P₁)
    (h₂ : ∀ c₁ mv₁, P₁ c₁ mv₁ → DetReaches N b Q bnd c₁ (fun c₂ mv₂ => P₂ c₂ (mv₁ + mv₂))) :
    DetReaches N b Q bnd c₀ P₂ := by
  obtain ⟨k₁, hb₁, hp₁⟩ := h₁
  obtain ⟨k₂, hb₂, hp₂⟩ := h₂ _ _ hp₁
  refine ⟨k₁ + k₂, fun j hj => ?_, ?_⟩
  · by_cases hjk : j ≤ k₁
    · exact hb₁ j hjk
    · have hj' : j = k₁ + (j - k₁) := by omega
      rw [hj', detIter_add]
      exact hb₂ (j - k₁) (by omega)
  · rw [detIter_add, detIterMoves_add]
    exact hp₂

lemma detReaches_wait {V S : Type*} [Fintype V] {D : ℕ} {N : Net V D} {b : V} {Q : Protocol S ℕ D}
    {bnd : ℕ} {c₀ : Config V S ℕ D 1} {s' : S} {w' : ℕ}
    (hst : c₀.status 0 = .here)
    (hact : Q.act (c₀.state 0) (viewOf N c₀ 0) = (s', w', .wait))
    (hb₀ : BoardOk c₀.board bnd)
    (hb₁ : BoardOk (Function.update c₀.board (c₀.pos 0) w') bnd) :
    DetReaches N b Q bnd c₀ (fun c mv =>
      c.pos 0 = c₀.pos 0 ∧ c.status 0 = .here ∧ c.entry 0 = c₀.entry 0 ∧
      c.state 0 = s' ∧ c.board = Function.update c₀.board (c₀.pos 0) w' ∧ mv = 0) := by
  classical
  have h1 : detStep N b Q c₀ =
      { c₀ with
        state := Function.update c₀.state 0 s'
        board := Function.update c₀.board (c₀.pos 0) w'
        status := Function.update c₀.status 0 .here } := by
    simp [detStep, step, hst, actStep, hact, afterAct]
  have hnmv : ¬ IsMove c₀ (detStep N b Q c₀) 0 := by
    rw [h1]; rintro ⟨-, p, hp⟩; simp at hp
  refine ⟨1, fun j hj => ?_, ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact hb₀
    · simp only [detIter, h1]; exact hb₁
  · refine ⟨by simp [detIter, h1], by simp [detIter, h1], by simp [detIter, h1],
      by simp [detIter, h1], by simp [detIter, h1], ?_⟩
    simp only [detIterMoves, Finset.range_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_singleton]
    rintro _ rfl; exact hnmv

lemma detReaches_stop {V S : Type*} [Fintype V] {D : ℕ} {N : Net V D} {b : V} {Q : Protocol S ℕ D}
    {bnd : ℕ} {c₀ : Config V S ℕ D 1} {s' : S} {w' : ℕ} {out : List (Fin D)}
    (hst : c₀.status 0 = .here)
    (hact : Q.act (c₀.state 0) (viewOf N c₀ 0) = (s', w', .stop out))
    (hb₀ : BoardOk c₀.board bnd)
    (hb₁ : BoardOk (Function.update c₀.board (c₀.pos 0) w') bnd) :
    DetReaches N b Q bnd c₀ (fun c mv =>
      c.pos 0 = c₀.pos 0 ∧ c.status 0 = .done out ∧ mv = 0) := by
  classical
  have h1 : detStep N b Q c₀ =
      { c₀ with
        state := Function.update c₀.state 0 s'
        board := Function.update c₀.board (c₀.pos 0) w'
        status := Function.update c₀.status 0 (.done out) } := by
    simp [detStep, step, hst, actStep, hact, afterAct]
  have hnmv : ¬ IsMove c₀ (detStep N b Q c₀) 0 := by
    rw [h1]; rintro ⟨-, p, hp⟩; simp at hp
  refine ⟨1, fun j hj => ?_, ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact hb₀
    · simp only [detIter, h1]; exact hb₁
  · refine ⟨by simp [detIter, h1], by simp [detIter, h1], ?_⟩
    simp only [detIterMoves, Finset.range_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_singleton]
    rintro _ rfl; exact hnmv

lemma detReaches_go {V S : Type*} [Fintype V] {D : ℕ} {N : Net V D} {b : V} {Q : Protocol S ℕ D}
    {bnd : ℕ} {c₀ : Config V S ℕ D 1} {s' : S} {w' : ℕ} {p : Fin D}
    (hst : c₀.status 0 = .here)
    (hp : p.val < N.degree (c₀.pos 0))
    (hact : Q.act (c₀.state 0) (viewOf N c₀ 0) = (s', w', .go p))
    (hb₀ : BoardOk c₀.board bnd)
    (hb₁ : BoardOk (Function.update c₀.board (c₀.pos 0) w') bnd) :
    DetReaches N b Q bnd c₀ (fun c mv =>
      mv = 1 ∧ c.board = Function.update c₀.board (c₀.pos 0) w' ∧
      ((N.nbr (c₀.pos 0) p = b ∧ c.status 0 = .dead) ∨
       (N.nbr (c₀.pos 0) p ≠ b ∧ c.pos 0 = N.nbr (c₀.pos 0) p ∧
        c.status 0 = .here ∧ c.entry 0 = some (N.rev (c₀.pos 0) p) ∧ c.state 0 = s'))) := by
  classical
  have h1 : detStep N b Q c₀ =
      { c₀ with
        state := Function.update c₀.state 0 s'
        board := Function.update c₀.board (c₀.pos 0) w'
        status := Function.update c₀.status 0 (.transit p) } := by
    simp [detStep, step, hst, actStep, hact, afterAct, hp]
  have hmv0 : IsMove c₀ (detStep N b Q c₀) 0 := by
    refine ⟨hst, p, ?_⟩; rw [h1]; simp
  have hnmv1 : ¬ IsMove (detStep N b Q c₀) (detStep N b Q (detStep N b Q c₀)) 0 := by
    rintro ⟨h, -⟩; rw [h1] at h; simp at h
  have hmv_card : detIterMoves N b Q c₀ 2 = 1 := by
    unfold detIterMoves
    have h2 : Finset.range 2 = {0, 1} := by decide
    rw [h2, Finset.filter_insert, Finset.filter_singleton]
    have ha : IsMove (detIter N b Q c₀ 0) (detIter N b Q c₀ 1) 0 := hmv0
    have hb : ¬ IsMove (detIter N b Q c₀ 1) (detIter N b Q c₀ 2) 0 := hnmv1
    simp [ha, hb]
  by_cases hnb : N.nbr (c₀.pos 0) p = b
  · have h2 : detStep N b Q (detStep N b Q c₀) =
        { detStep N b Q c₀ with status := Function.update (detStep N b Q c₀).status 0 .dead } := by
      rw [h1]; simp [detStep, step, arriveStep, hnb]
    refine ⟨2, fun j hj => ?_, hmv_card, ?_, Or.inl ⟨hnb, ?_⟩⟩
    · interval_cases j
      · exact hb₀
      · simp only [detIter, h1]; exact hb₁
      · change BoardOk (detStep N b Q (detStep N b Q c₀)).board bnd; rw [h2, h1]; exact hb₁
    · change (detStep N b Q (detStep N b Q c₀)).board = _; rw [h2, h1]
    · change (detStep N b Q (detStep N b Q c₀)).status 0 = _; rw [h2]; simp
  · have h2 : detStep N b Q (detStep N b Q c₀) =
        { detStep N b Q c₀ with
          pos := Function.update (detStep N b Q c₀).pos 0 (N.nbr (c₀.pos 0) p)
          entry := Function.update (detStep N b Q c₀).entry 0 (some (N.rev (c₀.pos 0) p))
          status := Function.update (detStep N b Q c₀).status 0 .here } := by
      rw [h1]; simp [detStep, step, arriveStep, hnb]
    refine ⟨2, fun j hj => ?_, hmv_card, ?_, Or.inr ⟨hnb, ?_, ?_, ?_, ?_⟩⟩
    · interval_cases j
      · exact hb₀
      · simp only [detIter, h1]; exact hb₁
      · change BoardOk (detStep N b Q (detStep N b Q c₀)).board bnd; rw [h2, h1]; exact hb₁
    · change (detStep N b Q (detStep N b Q c₀)).board = _; rw [h2, h1]
    · change (detStep N b Q (detStep N b Q c₀)).pos 0 = _; rw [h2]; simp
    · change (detStep N b Q (detStep N b Q c₀)).status 0 = _; rw [h2]; simp
    · change (detStep N b Q (detStep N b Q c₀)).entry 0 = _; rw [h2]; simp
    · change (detStep N b Q (detStep N b Q c₀)).state 0 = _; rw [h2, h1]; simp

lemma detStep_terminal {V S W : Type*} {D : ℕ} (N : Net V D) (b : V) (Q : Protocol S W D)
    (c : Config V S W D 1) (hterm : c.status 0 = .dead ∨ ∃ out, c.status 0 = .done out) :
    detStep N b Q c = c := by
  rcases hterm with h | ⟨out, h⟩ <;> simp [detStep, step, h]

lemma detIter_terminal {V S W : Type*} {D : ℕ} (N : Net V D) (b : V) (Q : Protocol S W D)
    (c : Config V S W D 1) (hterm : c.status 0 = .dead ∨ ∃ out, c.status 0 = .done out) :
    ∀ j, detIter N b Q c j = c ∧ detIterMoves N b Q c j = 0 := by
  classical
  intro j
  induction j with
  | zero => exact ⟨rfl, by simp only [detIterMoves, Finset.range_zero, Finset.filter_empty, Finset.card_empty]⟩
  | succ j ih =>
    obtain ⟨hi, hm⟩ := ih
    have hst : detIter N b Q c (j + 1) = c := by
      change detStep N b Q (detIter N b Q c j) = c
      rw [hi]; exact detStep_terminal N b Q c hterm
    refine ⟨hst, ?_⟩
    unfold detIterMoves at hm ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnm : ¬ IsMove (detIter N b Q c j) (detIter N b Q c (j + 1)) 0 := by
      rw [hi, hst]; rintro ⟨h1, p, h2⟩; rw [h1] at h2; cases h2
    simp [hnm, hm]

/-- Lift a `DetReaches` terminal theorem to ALL times of `run N b h Q σ` for any `σ` (and `Fair σ`). -/
theorem detReaches_to_run {V S : Type*} [Fintype V] {D : ℕ} {N : Net V D} {b h : V}
    {Q : Protocol S ℕ D} {bnd Mv : ℕ}
    (hreach : DetReaches N b Q bnd (Papers.BlackHoleModel.init Q h) (fun c mv =>
      (c.status 0 = .dead ∨ ∃ out, c.status 0 = .done out ∧ CoversSafe N b (c.pos 0) out) ∧
      mv ≤ Mv)) :
    (∀ (σ : ℕ → Fin 1 × Bool) T, BoardOk (run N b h Q σ T).board bnd ∧ movesBefore N b h Q σ T ≤ Mv) ∧
    (∀ (σ : ℕ → Fin 1 × Bool), Fair σ → ∃ T,
      (run N b h Q σ T).status (0 : Fin 1) = .dead ∨
      ∃ out, (run N b h Q σ T).status (0 : Fin 1) = .done out ∧
        CoversSafe N b ((run N b h Q σ T).pos (0 : Fin 1)) out) := by
  obtain ⟨k, hbk, hterm, hmvk⟩ := hreach
  have hterm' : (detIter N b Q (Papers.BlackHoleModel.init Q h) k).status 0 = .dead ∨
      ∃ out, (detIter N b Q (Papers.BlackHoleModel.init Q h) k).status 0 = .done out := by
    rcases hterm with h | ⟨out, h, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨out, h⟩
  have hdet_eq : ∀ t, detRun N b h Q t = detIter N b Q (Papers.BlackHoleModel.init Q h) t := by
    intro t; induction t with | zero => rfl | succ t ih => simp [detRun, detIter, ih]
  have hmv_eq : ∀ t, detMoves N b h Q t = detIterMoves N b Q (Papers.BlackHoleModel.init Q h) t := by
    intro t; unfold detMoves detIterMoves; congr 1; ext j; simp [hdet_eq]
  constructor
  · intro σ T
    obtain ⟨hr, hm⟩ := run_eq_detRun N b h Q σ T
    rw [hr, hm, hdet_eq, hmv_eq]
    set a := activeCount σ T
    by_cases hak : a ≤ k
    · refine ⟨hbk a hak, ?_⟩
      have hmono : detIterMoves N b Q (Papers.BlackHoleModel.init Q h) a ≤
          detIterMoves N b Q (Papers.BlackHoleModel.init Q h) k := by
        have : k = a + (k - a) := by omega
        rw [this, detIterMoves_add]; omega
      exact hmono.trans hmvk
    · have ha : a = k + (a - k) := by omega
      rw [ha, detIter_add, detIterMoves_add]
      obtain ⟨heq, hm0⟩ := detIter_terminal N b Q _ hterm' (a - k)
      rw [heq, hm0, add_zero]
      exact ⟨hbk k le_rfl, hmvk⟩
  · intro σ hσ
    obtain ⟨T, hT⟩ := activeCount_unbounded σ hσ k
    refine ⟨T, ?_⟩
    obtain ⟨hr, -⟩ := run_eq_detRun N b h Q σ T
    rw [hr, hdet_eq]
    have ha : activeCount σ T = k + (activeCount σ T - k) := by omega
    rw [ha, detIter_add]
    rw [(detIter_terminal N b Q _ hterm' (activeCount σ T - k)).1]
    exact hterm

end DetHoare

end MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs
