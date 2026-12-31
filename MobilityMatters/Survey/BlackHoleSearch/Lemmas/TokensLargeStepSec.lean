module

public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.TokensLargeTeam

@[expose] public section

/-!
# Black hole search, `tokens`, large graphs: the invariant and the steps of the secretary

A lemma file of the family (hub task 6155): it proves no generated row. The global invariant of the team, its initial case, and its preservation by a step of the secretary.

The protocol is **not** the one of [Balamohan2016Tokens] Thm 4 (p. 179), whose agents know `m`; it is
our own, with `d + 2` agents (a secretary at the home node and `d + 1` workers). Nothing here says that
`d + 1` agents are insufficient.

| source | Lean name | status |
|---|---|---|
| (own) the invariant holds at the start | `teamInv_init` | PROVED |
| (own) a step of the secretary keeps it | `teamInv_step_sec` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs

open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

section TeamProof
open Classical

/-! ### Phase 1 global invariant (`TeamInv`) and step preservation -/

/-- If the round-robin search `findRR nextJ P` returns `some j`, then the predicate holds at the found worker: `P j = true`. The hypothesis `h` is exactly that return value. -/
lemma findRR_some {d : ℕ} (nextJ : Fin (d + 1)) (P : Fin (d + 1) → Bool) (j : Fin (d + 1))
    (h : findRR nextJ P = some j) : P j = true := by
  unfold findRR at h
  rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨l₁, t, l₂, -, ht, -⟩
  dsimp only at ht
  split_ifs at ht with hp
  · cases ht; exact hp

/-- If the round-robin search `findRR nextJ P` returns `none`, then no worker satisfies `P`: for every `j : Fin (d + 1)`, `P j = false`. The hypothesis `h` is exactly that return value, and `j` is arbitrary. -/
lemma findRR_none {d : ℕ} (nextJ : Fin (d + 1)) (P : Fin (d + 1) → Bool)
    (h : findRR nextJ P = none) (j : Fin (d + 1)) : P j = false := by
  unfold findRR at h
  rw [List.findSome?_eq_none_iff] at h
  let t : ℕ := (j.val + (d + 1) - nextJ.val) % (d + 1)
  have ht_lt : t < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
  have ht_mem : t ∈ List.range (d + 1) := List.mem_range.mpr ht_lt
  have hspec := h t ht_mem
  have hmod : (nextJ.val + t) % (d + 1) = j.val := by
    have hj := j.isLt
    have hnj := nextJ.isLt
    dsimp only [t]
    rw [Nat.add_mod_mod]
    have heq : nextJ.val + (j.val + (d + 1) - nextJ.val) = j.val + (d + 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hfin : (⟨(nextJ.val + t) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d + 1)) = j :=
    Fin.ext hmod
  dsimp only at hspec
  rw [hfin] at hspec
  cases hp : P j
  · rfl
  · simp [hp] at hspec

/-- Linking `u` through port `p` to `v` through port `q` resolves the directed port `(u, p)` in the resulting map: `(M.link u p v q).isRes u p = true`, since `link` prepends `((u, p), (v, q))` to `M.res`. -/
lemma isRes_link_self {D : ℕ} (M : GMap D) (u : ℕ) (p : Fin D) (v : ℕ) (q : Fin D) :
    (M.link u p v q).isRes u p = true := by
  simp [GMap.isRes, GMap.link]

/-- Linking a new edge preserves resolutions already present: if `M.isRes u' p' = true`, then `(M.link u p v q).isRes u' p' = true`, because `link` only prepends entries to `M.res`. -/
lemma isRes_link_mono {D : ℕ} (M : GMap D) (u : ℕ) (p : Fin D) (v : ℕ) (q : Fin D)
    (u' : ℕ) (p' : Fin D) (h : M.isRes u' p' = true) : (M.link u p v q).isRes u' p' = true := by
  simp [GMap.isRes, GMap.link] at h ⊢
  exact Or.inr (Or.inr h)

/-- Adding a new node from `u` through port `p` resolves the directed port `(u, p)` in the resulting map: `(M.add u p dg q).1.isRes u p = true`, since `add` prepends `((u, p), (M.sz, q))` to the `res` list of its first component. -/
lemma isRes_add_self {D : ℕ} (M : GMap D) (u : ℕ) (p : Fin D) (dg : ℕ) (q : Fin D) :
    (M.add u p dg q).1.isRes u p = true := by
  simp [GMap.isRes, GMap.add]

/-- Adding a new node preserves resolutions already present: if `M.isRes u' p' = true`, then `(M.add u p dg q).1.isRes u' p' = true`, because `add` only prepends entries to `M.res`. -/
lemma isRes_add_mono {D : ℕ} (M : GMap D) (u : ℕ) (p : Fin D) (dg : ℕ) (q : Fin D)
    (u' : ℕ) (p' : Fin D) (h : M.isRes u' p' = true) : (M.add u p dg q).1.isRes u' p' = true := by
  simp [GMap.isRes, GMap.add] at h ⊢
  exact Or.inr (Or.inr h)

/-- A duplicate-free list `out` of directed ports, each with first component below `M.sz` and second component below the degree of the embedded node, has length at most the sum of all degrees: `out.length ≤ ∑ x : V, G.degree x`. The hypothesis `hc` supplies injectivity of `emb` below `M.sz` via `MapCorrect.emb_inj`; `hnodup` and `hvalid` give the counting bound. -/
lemma out_length_le_deg_sum {V : Type*} [Fintype V] {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb)
    (out : List (ℕ × Fin D)) (hnodup : out.Nodup)
    (hvalid : ∀ e ∈ out, e.1 < M.sz ∧ e.2.val < G.degree (emb e.1)) :
    out.length ≤ ∑ x : V, G.degree x := by
  let S : Finset (Σ x : V, Fin D) :=
    Finset.univ.sigma fun x : V => Finset.univ.filter (fun p : Fin D => p.val < G.degree x)
  have hle : out.toFinset.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun e : ℕ × Fin D => (⟨emb e.1, e.2⟩ : Σ x : V, Fin D)) ?_ ?_
    · intro e he
      have hm : e ∈ out := List.mem_toFinset.mp (Finset.mem_coe.mp he)
      obtain ⟨hu, hp⟩ := hvalid e hm
      simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact hp
    · intro e₁ he₁ e₂ he₂ heq
      have hm₁ : e₁ ∈ out := List.mem_toFinset.mp (Finset.mem_coe.mp he₁)
      have hm₂ : e₂ ∈ out := List.mem_toFinset.mp (Finset.mem_coe.mp he₂)
      have h1 : emb e₁.1 = emb e₂.1 := congrArg Sigma.fst heq
      have h2 : e₁.2 = e₂.2 := by
        cases e₁; cases e₂; dsimp only at heq h1
        have := Sigma.mk.inj heq
        exact eq_of_heq this.2
      have hu : e₁.1 = e₂.1 := hc.emb_inj e₁.1 (hvalid e₁ hm₁).1 e₂.1 (hvalid e₂ hm₂).1 h1
      exact Prod.ext hu h2
  have hS : S.card ≤ ∑ x : V, G.degree x := by
    rw [Finset.card_sigma]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : (Finset.univ.filter (fun p : Fin D => p.val < G.degree x)).card ≤
        (Finset.range (G.degree x)).card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun q hq => Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2))
        (fun _ _ _ _ h => Fin.ext h)
    simpa using h1
  rw [List.toFinset_card_of_nodup hnodup] at hle
  exact hle.trans hS

/-- Potential (remaining Phase 1 move credit) of a worker state. -/
def wrkCredit {D : ℕ} (n : ℕ) (st : WrkState D) (hasAssign : Bool) : ℕ :=
  match st with
  | .sendReq _ .wantTry => 0
  | .recvRep _ .wantTry => if hasAssign then 6 * n else 0
  | .goOut _ _ pa ba rem => rem.length + 1 + 1 + ba.length + 2 * n + pa.length + 1 + 1 + ba.length
  | .atTarget _ _ pa ba => 1 + ba.length + 2 * n + pa.length + 1 + 1 + ba.length
  | .goBack _ _ _ _ pa ba rem => rem.length + 2 * n + pa.length + 1 + 1 + ba.length
  | .sendReq _ (.wantLock _ _ _ _ pa ba) => 2 * n + pa.length + 1 + 1 + ba.length
  | .recvRep _ (.wantLock _ _ _ _ pa ba) => 2 * n + pa.length + 1 + 1 + ba.length
  | .doTour _ _ _ _ pa ba _ remTour _ => remTour.length + pa.length + 1 + 1 + ba.length
  | .clearOut _ _ _ _ _ ba _ rem => rem.length + 1 + 1 + ba.length
  | .clearAt _ _ _ _ _ ba _ => 1 + ba.length
  | .clearBack _ _ _ _ _ rem => rem.length
  | .sendReq _ .wantAck => 0
  | .recvRep _ .wantAck => 0
  | .phase2 _ => 0

/-- A try request for node `u` through port `p`, with outward path `pa` and return path `ba`, is valid for the map `M` and embedding `emb` when `u < M.sz`, `p.val < G.degree (emb u)`, both paths have length at most `u`, `pa` is a walk from the home `h` to `emb u` that avoids the black hole `b`, and `ba` is a walk from `emb u` back to `h` that avoids `b`. -/
def TryValid {V : Type*} {D : ℕ} (G : PortGraph V D) (h b : V) (M : GMap D) (emb : ℕ → V)
    (u : ℕ) (p : Fin D) (pa ba : List (Fin D)) : Prop :=
  u < M.sz ∧ p.val < G.degree (emb u) ∧ pa.length ≤ u ∧ ba.length ≤ u ∧
  WalkValid G b h (emb u) pa ∧ WalkValid G b (emb u) h ba

/-- A result for node `u` through port `p`, reporting return port `q`, degree `dg`, and found index `fd`, is valid when `u < M.sz`, `p.val < G.degree (emb u)`, the neighbour `G.nbr (emb u) p` is not the black hole `b`, `q` and `dg` are respectively the reverse port and the degree of that neighbour, and `fd` is consistent with `emb`: a `some vIdx` gives `vIdx < M.sz` with `emb vIdx` equal to the neighbour, while `none` asserts that no `w < M.sz` embeds to the neighbour. -/
def ResValid {V : Type*} {D : ℕ} (G : PortGraph V D) (b : V) (M : GMap D) (emb : ℕ → V)
    (u : ℕ) (p q : Fin D) (dg : ℕ) (fd : Option ℕ) : Prop :=
  u < M.sz ∧ p.val < G.degree (emb u) ∧ G.nbr (emb u) p ≠ b ∧
  q = G.rev (emb u) p ∧ dg = G.degree (G.nbr (emb u) p) ∧
  (∀ vIdx, fd = some vIdx → vIdx < M.sz ∧ emb vIdx = G.nbr (emb u) p) ∧
  (fd = none → ∀ w < M.sz, emb w ≠ G.nbr (emb u) p)

/-- Compatibility between a worker request `req`, its next requested action `after`, the secretary assignment `asgn`, and the lock `lk` for worker `j`: either idle with `after = .wantTry`, `asgn = none` and `lk ≠ some j`; or a lock request `.lock` with `after = .wantLock u p q dg pa ba`, `asgn = some (u, p)` and `lk ≠ some j`; or a result `.res u p q dg fd` with `after = .wantAck`, `asgn = some (u, p)`, `lk = some j`, and `ResValid G b M emb u p q dg fd`. -/
def ReqCompat {V : Type*} {d D : ℕ} (G : PortGraph V D) (b : V) (M : GMap D) (emb : ℕ → V)
    (lk : Option (Fin (d + 1))) (j : Fin (d + 1)) (asgn : Option (ℕ × Fin D))
    (req : Req D) (after : WrkAfter D) : Prop :=
  (req = .idle ∧ after = .wantTry ∧ asgn = none ∧ lk ≠ some j) ∨
  (∃ u p q dg pa ba, req = .lock ∧ after = .wantLock u p q dg pa ba ∧ asgn = some (u, p) ∧ lk ≠ some j) ∨
  (∃ u p q dg fd, req = .res u p q dg fd ∧ after = .wantAck ∧ asgn = some (u, p) ∧ lk = some j ∧
    ResValid G b M emb u p q dg fd)

/-- Compatibility between a secretary reply `rep`, the worker next action `after`, the assignment `asgn`, and the lock `lk` for worker `j`: either `.tryPort u p pa ba` with `after = .wantTry`, `asgn = some (u, p)`, `lk ≠ some j` and `TryValid G h b M emb u p pa ba`; or `.tourMap tour` with `after = .wantLock u p q dg pa ba`, `asgn = some (u, p)`, `lk = some j`, a valid tour from `0` to `0` of length at most `2 * n` covering every `w < M.sz` as `0` or a member of `tour`; or `.ack` with `after = .wantAck`, `asgn = none` and `lk ≠ some j`. -/
def RepCompat {V : Type*} {d D : ℕ} (G : PortGraph V D) (h b : V) (M : GMap D) (emb : ℕ → V)
    (n : ℕ) (lk : Option (Fin (d + 1))) (j : Fin (d + 1)) (asgn : Option (ℕ × Fin D))
    (rep : Rep D) (after : WrkAfter D) : Prop :=
  (∃ u p pa ba, rep = .tryPort u p pa ba ∧ after = .wantTry ∧ asgn = some (u, p) ∧ lk ≠ some j ∧
    TryValid G h b M emb u p pa ba) ∨
  (∃ u p q dg pa ba tour, rep = .tourMap tour ∧ after = .wantLock u p q dg pa ba ∧
    asgn = some (u, p) ∧ lk = some j ∧ TourValidTo G M emb 0 0 tour ∧ tour.length ≤ 2 * n ∧
    (∀ w < M.sz, w = 0 ∨ ∃ r, (r, w) ∈ tour)) ∨
  (rep = .ack ∧ after = .wantAck ∧ asgn = none ∧ lk ≠ some j)

/-- Per-worker Phase 1 walk and token invariant at a given `(pos, ent, bd)`. -/
def WrkWalkInvHere {V : Type*} {d D : ℕ} (G : PortGraph V D) (h b : V) (M : GMap D) (emb : ℕ → V)
    (j : Fin (d + 1)) (pos : V) (ent : Option (Fin D)) (bd : V → Fin (d + 2) → ℕ)
    (wst : WrkState D) (asgn : Option (ℕ × Fin D)) (lk : Option (Fin (d + 1))) : Prop :=
  match wst with
  | .sendReq _ .wantTry =>
    pos = h ∧ asgn = none ∧ lk ≠ some j ∧ ∀ x, getTok (bd x j.succ) = 0
  | .recvRep _ .wantTry =>
    pos = h ∧ lk ≠ some j ∧ ∀ x, getTok (bd x j.succ) = 0
  | .goOut u p pa ba rem =>
    asgn = some (u, p) ∧ lk ≠ some j ∧ TryValid G h b M emb u p pa ba ∧
    WalkValid G b pos (emb u) rem ∧ ∀ x, getTok (bd x j.succ) = 0
  | .atTarget u p pa ba =>
    asgn = some (u, p) ∧ lk ≠ some j ∧ TryValid G h b M emb u p pa ba ∧
    pos = G.nbr (emb u) p ∧ pos ≠ b ∧
    ent = some (G.rev (emb u) p) ∧ ∀ x, getTok (bd x j.succ) = 0
  | .goBack u p q dg pa ba rem =>
    asgn = some (u, p) ∧ lk ≠ some j ∧ TryValid G h b M emb u p pa ba ∧
    G.nbr (emb u) p ≠ b ∧ q = G.rev (emb u) p ∧ dg = G.degree (G.nbr (emb u) p) ∧
    WalkValid G b pos h rem ∧
    ∀ x, getTok (bd x j.succ) = if x = G.nbr (emb u) p then 1 else 0
  | .sendReq _ (.wantLock u p q dg pa ba) =>
    pos = h ∧ asgn = some (u, p) ∧ lk ≠ some j ∧ TryValid G h b M emb u p pa ba ∧
    G.nbr (emb u) p ≠ b ∧ q = G.rev (emb u) p ∧ dg = G.degree (G.nbr (emb u) p) ∧
    ∀ x, getTok (bd x j.succ) = if x = G.nbr (emb u) p then 1 else 0
  | .recvRep _ (.wantLock u p q dg pa ba) =>
    pos = h ∧ asgn = some (u, p) ∧ TryValid G h b M emb u p pa ba ∧
    G.nbr (emb u) p ≠ b ∧ q = G.rev (emb u) p ∧ dg = G.degree (G.nbr (emb u) p) ∧
    ∀ x, getTok (bd x j.succ) = if x = G.nbr (emb u) p then 1 else 0
  | .doTour u p q dg pa ba curU remTour fd =>
    asgn = some (u, p) ∧ lk = some j ∧ TryValid G h b M emb u p pa ba ∧
    G.nbr (emb u) p ≠ b ∧ q = G.rev (emb u) p ∧ dg = G.degree (G.nbr (emb u) p) ∧
    curU < M.sz ∧ pos = emb curU ∧ TourValidTo G M emb curU 0 remTour ∧
    (∀ w < M.sz, emb w = G.nbr (emb u) p → fd = some w ∨ w = curU ∨ ∃ r, (r, w) ∈ remTour) ∧
    (∀ vIdx, fd = some vIdx → vIdx < M.sz ∧ emb vIdx = G.nbr (emb u) p) ∧
    ∀ x, getTok (bd x j.succ) = if x = G.nbr (emb u) p then 1 else 0
  | .clearOut u p q dg pa ba fd rem =>
    asgn = some (u, p) ∧ lk = some j ∧ TryValid G h b M emb u p pa ba ∧
    ResValid G b M emb u p q dg fd ∧ WalkValid G b pos (emb u) rem ∧
    ∀ x, getTok (bd x j.succ) = if x = G.nbr (emb u) p then 1 else 0
  | .clearAt u p q dg pa ba fd =>
    asgn = some (u, p) ∧ lk = some j ∧ TryValid G h b M emb u p pa ba ∧
    ResValid G b M emb u p q dg fd ∧ pos = G.nbr (emb u) p ∧
    ent = some (G.rev (emb u) p) ∧
    ∀ x, getTok (bd x j.succ) = if x = G.nbr (emb u) p then 1 else 0
  | .clearBack u p q dg fd rem =>
    asgn = some (u, p) ∧ lk = some j ∧ ResValid G b M emb u p q dg fd ∧
    WalkValid G b pos h rem ∧ ∀ x, getTok (bd x j.succ) = 0
  | .sendReq _ .wantAck =>
    pos = h ∧ ∀ x, getTok (bd x j.succ) = 0
  | .recvRep _ .wantAck =>
    pos = h ∧ ∀ x, getTok (bd x j.succ) = 0
  | .phase2 _ => True

/-- Per-worker Phase 1 walk and token invariant (holds both before and after `getOver = true`). -/
def WrkWalkInv {V : Type*} {d D : ℕ} (G : PortGraph V D) (h b : V) (M : GMap D) (emb : ℕ → V)
    (j : Fin (d + 1)) (c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2))
    (wst : WrkState D) (asgn : Option (ℕ × Fin D)) (lk : Option (Fin (d + 1))) : Prop :=
  match c.status j.succ with
  | .done _ => isPhase2 wst = true
  | .dead =>
    isPhase2 wst = true ∨
      (∃ u p, asgn = some (u, p) ∧ lk ≠ some j ∧ u < M.sz ∧ p.val < G.degree (emb u) ∧
        G.nbr (emb u) p = b ∧ ∀ x, getTok (c.board x j.succ) = 0)
  | .here =>
    WrkWalkInvHere G h b M emb j (c.pos j.succ) (c.entry j.succ) c.board wst asgn lk
  | .transit q =>
    isPhase2 wst = true ∨
      (q.val < G.degree (c.pos j.succ) ∧
        (∀ snd after, wst ≠ .sendReq snd after) ∧ (∀ rcv after, wst ≠ .recvRep rcv after) ∧
        ((G.nbr (c.pos j.succ) q = b ∧
          ∃ u p, asgn = some (u, p) ∧ lk ≠ some j ∧ u < M.sz ∧ p.val < G.degree (emb u) ∧
            G.nbr (emb u) p = b ∧ ∀ x, getTok (c.board x j.succ) = 0) ∨
         (G.nbr (c.pos j.succ) q ≠ b ∧
          WrkWalkInvHere G h b M emb j (G.nbr (c.pos j.succ) q) (some (G.rev (c.pos j.succ) q))
            c.board wst asgn lk)))

/-- Per-worker handshake channel invariant (holds whenever `getOver (c.board h 0) = false`). -/
def WrkHsInv {V : Type*} {d D : ℕ} (G : PortGraph V D) (h b : V) (M : GMap D) (emb : ℕ → V)
    (n : ℕ) (secSt : SecState D d) (j : Fin (d + 1))
    (c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2))
    (wst : WrkState D) (asgn : Option (ℕ × Fin D)) : Prop :=
  isPhase2 wst = false ∧
  ( (c.status j.succ = .here ∧ ∃ req after sndOpt,
      ((∃ snd, wst = .sendReq snd after ∧ sndOpt = some snd) ∨
       (wst = .recvRep (.recving [] false) after ∧ sndOpt = none ∧
        secRcvOf j secSt = some (.closing (encReqBits D req)))) ∧
      HsPhase (encReqBits D req) (getWDat (c.board h j.succ)) (getSAck (c.board h 0) j)
        sndOpt (secRcvOf j secSt) ∧
      getSDat (c.board h 0) j = 0 ∧ getWAck (c.board h j.succ) = 0 ∧
      secSndOf j secSt = none ∧ secPend secSt j = none ∧
      ReqCompat G b M emb (secLock secSt) j asgn req after) ∨
    (c.status j.succ = .here ∧ ∃ req after,
      wst = .recvRep (.recving [] false) after ∧
      secPend secSt j = some req ∧ secRcvOf j secSt = none ∧ secSndOf j secSt = none ∧
      getWDat (c.board h j.succ) = 0 ∧ getSAck (c.board h 0) j = 0 ∧
      getSDat (c.board h 0) j = 0 ∧ getWAck (c.board h j.succ) = 0 ∧
      ((req = .idle ∧ after = .wantTry ∧ asgn = none ∧ secLock secSt ≠ some j) ∨
       (∃ u p q dg pa ba, req = .lock ∧ after = .wantLock u p q dg pa ba ∧
        asgn = some (u, p) ∧ secLock secSt ≠ some j))) ∨
    (c.status j.succ = .here ∧ ∃ rep after rcv,
      wst = .recvRep rcv after ∧
      secPend secSt j = none ∧ secRcvOf j secSt = none ∧
      getWDat (c.board h j.succ) = 0 ∧ getSAck (c.board h 0) j = 0 ∧
      HsPhase (encRepBits D rep) (getSDat (c.board h 0) j) (getWAck (c.board h j.succ))
        (secSndOf j secSt) (some rcv) ∧
      RepCompat G h b M emb n (secLock secSt) j asgn rep after) ∨
    (secRcvOf j secSt = none ∧ secSndOf j secSt = none ∧ secPend secSt j = none ∧
      getWDat (c.board h j.succ) = 0 ∧ getSAck (c.board h 0) j = 0 ∧
      getSDat (c.board h 0) j = 0 ∧ getWAck (c.board h j.succ) = 0 ∧
      (c.status j.succ ≠ .here ∨
       ((∀ snd after, wst ≠ .sendReq snd after) ∧ (∀ rcv after, wst ≠ .recvRep rcv after)))) )

/-- Active Phase 1 move credit for a worker given its status, state, and assignment flag. -/
def effCredit {D : ℕ} (n : ℕ) (st : Status D) (wst : WrkState D) (hasAssign : Bool) : ℕ :=
  match st with
  | .here | .transit _ => wrkCredit n wst hasAssign
  | .dead | .done _ => 0

/-- Global invariant data for `teamProto n d D` at time `t`. -/
structure TeamInvData {V : Type*} [Fintype V] {d D : ℕ} (G : PortGraph V D) (h b : V)
    (σ : ℕ → Fin (d + 2) × Bool) (t : ℕ) where
  secSt : SecState D d
  wst : Fin (d + 1) → WrkState D
  emb : ℕ → V
  assigned : Fin (d + 1) → Option (ℕ × Fin D)
  reported : Finset (ℕ × Fin D)
  hsec_st : (run (net G) b h (teamProto (Fintype.card V) d D) σ t).state 0 = .sec secSt
  hwrk_st : ∀ j, (run (net G) b h (teamProto (Fintype.card V) d D) σ t).state j.succ = .wrk j (wst j)
  hsec_pos : (run (net G) b h (teamProto (Fintype.card V) d D) σ t).pos 0 = h
  hsec_stat :
    (getOver ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).board h 0) = false ∧
     (run (net G) b h (teamProto (Fintype.card V) d D) σ t).status 0 = .here) ∨
    (getOver ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).board h 0) = true ∧
     ∃ W, (run (net G) b h (teamProto (Fintype.card V) d D) σ t).status 0 = .done W ∧
       CoversSafe (net G) b h W)
  hbd_lt : ∀ x i, (run (net G) b h (teamProto (Fintype.card V) d D) σ t).board x i < teamRadix d
  hsec_off : ∀ x, x ≠ h → (run (net G) b h (teamProto (Fintype.card V) d D) σ t).board x 0 = 0
  hwrk_ch_off : ∀ (j : Fin (d + 1)) (x : V), x ≠ h →
    getWDat ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).board x j.succ) = 0 ∧
    getWAck ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).board x j.succ) = 0
  hwrk_tok_card : ∀ j : Fin (d + 1),
    (Finset.univ.filter (fun x : V =>
      getTok ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).board x j.succ) ≠ 0)).card ≤ 1
  hwrk_lab_zero : ∀ j : Fin (d + 1), isPhase2 (wst j) = false →
    ∀ x, getLab ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).board x j.succ) = 0
  hwrk_p2 : ∀ j : Fin (d + 1), isPhase2 (wst j) = true →
    ∃ t₀ ≤ t,
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).pos j.succ = h ∧
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).status j.succ = .here ∧
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).state j.succ = .wrk j (.phase2 .init) ∧
      (∀ x, getLab ((run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).board x j.succ) = 0)
  hmap : MapCorrect G h b (secMap (G.degree h) secSt) emb
  hout_nodup : (secOut secSt).Nodup
  hout_valid : ∀ e ∈ secOut secSt, e.1 < (secMap (G.degree h) secSt).sz ∧ e.2.val < G.degree (emb e.1)
  hrep_sub : ∀ e ∈ reported, e ∈ secOut secSt ∧ (secMap (G.degree h) secSt).isRes e.1 e.2 = true
  hasgn_in : ∀ j e, assigned j = some e → e ∈ secOut secSt ∧ e ∉ reported
  hout_cov : ∀ e ∈ secOut secSt, e ∈ reported ∨ ∃ j, assigned j = some e
  hasgn_inj : ∀ j₁ j₂ e, assigned j₁ = some e → assigned j₂ = some e → j₁ = j₂
  hwalk : ∀ j, WrkWalkInv G h b (secMap (G.degree h) secSt) emb j
    (run (net G) b h (teamProto (Fintype.card V) d D) σ t) (wst j) (assigned j) (secLock secSt)
  hhs : getOver ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).board h 0) = false →
    ∀ j, WrkHsInv G h b (secMap (G.degree h) secSt) emb (Fintype.card V) secSt j
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t) (wst j) (assigned j)
  hcredit : p1MovesBefore (net G) b h (Fintype.card V) σ t +
    ∑ j : Fin (d + 1), effCredit (Fintype.card V)
      ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).status j.succ) (wst j) (assigned j).isSome ≤
    6 * Fintype.card V * (secOut secSt).length

/-- Global invariant for `teamProto n d D` at time `t` (Prop-valued wrapper). -/
def TeamInv {V : Type*} [Fintype V] {d D : ℕ} (G : PortGraph V D) (h b : V)
    (σ : ℕ → Fin (d + 2) × Bool) (t : ℕ) : Prop :=
  Nonempty (TeamInvData G h b σ t)

/-- Validity of a try request is preserved when the map grows: if `M.sz ≤ M'.sz` and `emb'` agrees with `emb` below `M.sz`, then `TryValid G h b M emb u p pa ba` implies `TryValid G h b M' emb' u p pa ba`. The degree and walk conditions transfer because `emb' u = emb u` for `u < M.sz`. -/
lemma tryValid_mono {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M M' : GMap D} {emb emb' : ℕ → V} {u : ℕ} {p : Fin D} {pa ba : List (Fin D)}
    (hsz : M.sz ≤ M'.sz) (hemb : ∀ w < M.sz, emb' w = emb w)
    (htv : TryValid G h b M emb u p pa ba) : TryValid G h b M' emb' u p pa ba := by
  rcases htv with ⟨hu, hp, hpa, hba, hw1, hw2⟩
  refine ⟨lt_of_lt_of_le hu hsz, ?_, hpa, hba, ?_, ?_⟩ <;> rw [hemb u hu] <;> assumption

lemma wrkWalkInvHere_mono_map {V : Type*} {d D : ℕ} {G : PortGraph V D} {h b : V}
    {M M' : GMap D} {emb emb' : ℕ → V} {j : Fin (d + 1)}
    {pos : V} {ent : Option (Fin D)} {bd : V → Fin (d + 2) → ℕ}
    {wst : WrkState D} {asgn : Option (ℕ × Fin D)} {lk lk' : Option (Fin (d + 1))}
    (hsz : M.sz ≤ M'.sz) (hemb : ∀ w < M.sz, emb' w = emb w)
    (hlk : lk ≠ some j) (hlk' : lk' ≠ some j)
    (hw : WrkWalkInvHere G h b M emb j pos ent bd wst asgn lk) :
    WrkWalkInvHere G h b M' emb' j pos ent bd wst asgn lk' := by
  unfold WrkWalkInvHere at hw ⊢
  cases wst with
  | sendReq _ after =>
    cases after with
    | wantTry => exact ⟨hw.1, hw.2.1, hlk', hw.2.2.2⟩
    | wantLock u p q dg pa ba =>
      rcases hw with ⟨hpos, has, -, htv, hnb, hq, hdg, htok⟩
      have heq := hemb u htv.1
      refine ⟨hpos, has, hlk', tryValid_mono hsz hemb htv, ?_, ?_, ?_, ?_⟩ <;> rw [heq] <;> assumption
    | wantAck => exact hw
  | recvRep _ after =>
    cases after with
    | wantTry => exact ⟨hw.1, hlk', hw.2.2⟩
    | wantLock u p q dg pa ba =>
      rcases hw with ⟨hpos, has, htv, hnb, hq, hdg, htok⟩
      have heq := hemb u htv.1
      refine ⟨hpos, has, tryValid_mono hsz hemb htv, ?_, ?_, ?_, ?_⟩ <;> rw [heq] <;> assumption
    | wantAck => exact hw
  | goOut u p pa ba rem =>
    rcases hw with ⟨has, -, htv, hwv, htok⟩
    have heq := hemb u htv.1
    exact ⟨has, hlk', tryValid_mono hsz hemb htv, by rw [heq]; exact hwv, htok⟩
  | atTarget u p pa ba =>
    rcases hw with ⟨has, -, htv, hpos, hnb, hent, htok⟩
    have heq := hemb u htv.1
    refine ⟨has, hlk', tryValid_mono hsz hemb htv, ?_, hnb, ?_, htok⟩ <;> rw [heq] <;> assumption
  | goBack u p q dg pa ba rem =>
    rcases hw with ⟨has, -, htv, hnb, hq, hdg, hwv, htok⟩
    have heq := hemb u htv.1
    refine ⟨has, hlk', tryValid_mono hsz hemb htv, ?_, ?_, ?_, hwv, ?_⟩ <;> rw [heq] <;> assumption
  | doTour _ _ _ _ _ _ _ _ _ => exact absurd hw.2.1 hlk
  | clearOut _ _ _ _ _ _ _ _ => exact absurd hw.2.1 hlk
  | clearAt _ _ _ _ _ _ _ => exact absurd hw.2.1 hlk
  | clearBack _ _ _ _ _ _ => exact absurd hw.2.1 hlk
  | phase2 _ => trivial

lemma wrkWalkInv_mono_map {V : Type*} {d D : ℕ} {G : PortGraph V D} {h b : V}
    {M M' : GMap D} {emb emb' : ℕ → V} {j : Fin (d + 1)}
    {c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)}
    {wst : WrkState D} {asgn : Option (ℕ × Fin D)} {lk lk' : Option (Fin (d + 1))}
    (hsz : M.sz ≤ M'.sz) (hemb : ∀ w < M.sz, emb' w = emb w)
    (hlk : lk ≠ some j) (hlk' : lk' ≠ some j)
    (hw : WrkWalkInv G h b M emb j c wst asgn lk) :
    WrkWalkInv G h b M' emb' j c wst asgn lk' := by
  unfold WrkWalkInv at hw ⊢
  cases hst : c.status j.succ <;> rw [hst] at hw
  · exact wrkWalkInvHere_mono_map hsz hemb hlk hlk' hw
  · rcases hw with hp2 | ⟨hq, hns, hnr, ⟨hnb, u, p, has, -, hu, hp, hnb', htok⟩ | ⟨hnb, hwh⟩⟩
    · exact Or.inl hp2
    · exact Or.inr ⟨hq, hns, hnr, Or.inl ⟨hnb, u, p, has, hlk', lt_of_lt_of_le hu hsz,
        by rw [hemb u hu]; exact hp, by rw [hemb u hu]; exact hnb', htok⟩⟩
    · exact Or.inr ⟨hq, hns, hnr, Or.inr ⟨hnb, wrkWalkInvHere_mono_map hsz hemb hlk hlk' hwh⟩⟩
  · rcases hw with hp2 | ⟨u, p, has, -, hu, hp, hnb, htok⟩
    · exact Or.inl hp2
    · exact Or.inr ⟨u, p, has, hlk', lt_of_lt_of_le hu hsz,
        by rw [hemb u hu]; exact hp, by rw [hemb u hu]; exact hnb, htok⟩
  · exact hw

lemma wrkWalkInvHere_board_congr {V : Type*} {d D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} {j : Fin (d + 1)}
    {pos : V} {ent : Option (Fin D)} {bd bd' : V → Fin (d + 2) → ℕ}
    {wst : WrkState D} {asgn : Option (ℕ × Fin D)} {lk : Option (Fin (d + 1))}
    (htok : ∀ x, getTok (bd' x j.succ) = getTok (bd x j.succ))
    (hw : WrkWalkInvHere G h b M emb j pos ent bd wst asgn lk) :
    WrkWalkInvHere G h b M emb j pos ent bd' wst asgn lk := by
  unfold WrkWalkInvHere at hw ⊢
  cases wst with
  | sendReq _ after => cases after <;> simp only [htok] <;> exact hw
  | recvRep _ after => cases after <;> simp only [htok] <;> exact hw
  | goOut _ _ _ _ _ => simp only [htok]; exact hw
  | atTarget _ _ _ _ => simp only [htok]; exact hw
  | goBack _ _ _ _ _ _ _ => simp only [htok]; exact hw
  | doTour _ _ _ _ _ _ _ _ _ => simp only [htok]; exact hw
  | clearOut _ _ _ _ _ _ _ _ => simp only [htok]; exact hw
  | clearAt _ _ _ _ _ _ _ => simp only [htok]; exact hw
  | clearBack _ _ _ _ _ _ => simp only [htok]; exact hw
  | phase2 _ => trivial

lemma wrkWalkInv_board_congr {V : Type*} {d D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} {j : Fin (d + 1)}
    {c c' : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)}
    {wst : WrkState D} {asgn : Option (ℕ × Fin D)} {lk : Option (Fin (d + 1))}
    (hstat : c'.status j.succ = c.status j.succ)
    (hpos : c'.pos j.succ = c.pos j.succ)
    (hent : c'.entry j.succ = c.entry j.succ)
    (htok : ∀ x, getTok (c'.board x j.succ) = getTok (c.board x j.succ))
    (hw : WrkWalkInv G h b M emb j c wst asgn lk) :
    WrkWalkInv G h b M emb j c' wst asgn lk := by
  unfold WrkWalkInv at hw ⊢
  rw [hstat]; cases hst : c.status j.succ <;> rw [hst] at hw
  · rw [hpos, hent]; exact wrkWalkInvHere_board_congr htok hw
  · rw [hpos]
    rcases hw with hp2 | ⟨hq, hns, hnr, ⟨hnb, u, p, h1, h2, h3, h4, h5, h6⟩ | ⟨hnb, hwh⟩⟩
    · exact Or.inl hp2
    · exact Or.inr ⟨hq, hns, hnr, Or.inl ⟨hnb, u, p, h1, h2, h3, h4, h5, fun x => by rw [htok x]; exact h6 x⟩⟩
    · exact Or.inr ⟨hq, hns, hnr, Or.inr ⟨hnb, wrkWalkInvHere_board_congr htok hwh⟩⟩
  · rcases hw with hp2 | ⟨u, p, h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl hp2
    · exact Or.inr ⟨u, p, h1, h2, h3, h4, h5, fun x => by rw [htok x]; exact h6 x⟩
  · exact hw

lemma teamInv_init {V : Type*} [Fintype V] {d D : ℕ} (G : PortGraph V D) (h b : V)
    (hhb : h ≠ b) (σ : ℕ → Fin (d + 2) × Bool) :
    TeamInv G h b σ 0 :=
  ⟨{ secSt := .init
     wst := fun _ => .sendReq ⟨encReqBits D .idle, false⟩ .wantTry
     emb := fun _ => h
     assigned := fun _ => none
     reported := ∅
     hsec_st := rfl
     hwrk_st := fun j => by
       rcases j with ⟨jv, hj⟩
       change (teamProto (Fintype.card V) d D).init (jv + 1) = _
       dsimp only [teamProto]; simp [hj]
     hsec_pos := rfl
     hsec_stat := Or.inl ⟨by simp [run, MobilityMatters.Papers.BlackHoleModel.init, teamProto, getOver], rfl⟩
     hbd_lt := fun _ _ => teamRadix_pos d
     hsec_off := fun _ _ => rfl
     hwrk_ch_off := fun _ _ _ => ⟨by simp [run, MobilityMatters.Papers.BlackHoleModel.init, teamProto, getWDat], by simp [run, MobilityMatters.Papers.BlackHoleModel.init, teamProto, getWAck]⟩
     hwrk_tok_card := fun _ => by simp [run, MobilityMatters.Papers.BlackHoleModel.init, teamProto, getTok]
     hwrk_lab_zero := fun _ _ _ => by simp [run, MobilityMatters.Papers.BlackHoleModel.init, teamProto, getLab]
     hwrk_p2 := fun _ hp2 => by cases hp2
     hmap := mapCorrect_init G h b hhb
     hout_nodup := List.nodup_nil
     hout_valid := fun _ he => by cases he
     hrep_sub := fun _ he => by simp at he
     hasgn_in := fun _ _ h => by cases h
     hout_cov := fun _ he => by cases he
     hasgn_inj := fun _ _ _ h => by cases h
     hwalk := fun j => by
       change h = h ∧ none = none ∧ (none : Option (Fin (d + 1))) ≠ some j ∧ ∀ _ : V, getTok 0 = 0
       exact ⟨rfl, rfl, by simp, fun _ => by decide⟩
     hhs := fun _ j => by
       refine ⟨rfl, Or.inl ⟨rfl, (Req.idle : Req D), (WrkAfter.wantTry : WrkAfter D),
         some ⟨encReqBits D .idle, false⟩, Or.inl ⟨_, rfl, rfl⟩, ?_, ?_, ?_, rfl, rfl,
         Or.inl ⟨rfl, rfl, rfl, by simp [secLock]⟩⟩⟩
       · have hwd : getWDat ((run (net G) b h (teamProto (Fintype.card V) d D) σ 0).board h j.succ) = 0 := by
           change getWDat 0 = 0; decide
         have hsa : getSAck ((run (net G) b h (teamProto (Fintype.card V) d D) σ 0).board h 0) j = 0 := by
           change getSAck 0 j = 0; simp [getSAck, getDigit]
         rw [hwd, hsa]; exact HsPhase.idle
       · change getSDat 0 j = 0; simp [getSDat, getDigit]
       · change getWAck 0 = 0; decide
     hcredit := by
       have h0 : p1MovesBefore (net G) b h (Fintype.card V) σ 0 = 0 := by
         simp [p1MovesBefore]
       have h2 : ∑ j : Fin (d + 1), effCredit (Fintype.card V)
           ((run (net G) b h (teamProto (Fintype.card V) d D) σ 0).status j.succ)
           (.sendReq ⟨encReqBits D .idle, false⟩ .wantTry) (none : Option (ℕ × Fin D)).isSome = 0 :=
         Finset.sum_eq_zero fun _ _ => rfl
       rw [h0, h2]; simp [secOut] }⟩

lemma mapCorrect_sz_le {V : Type*} [Fintype V] {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) :
    M.sz ≤ Fintype.card V - 1 := by
  let S : Finset V := (Finset.univ : Finset (Fin M.sz)).image (fun i => emb i.val)
  have hSsub : S ⊆ Finset.univ.erase b := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Finset.mem_erase.mpr ⟨hc.emb_ne_b i.val i.isLt, Finset.mem_univ _⟩
  have hcard : S.card = M.sz := by
    rw [Finset.card_image_of_injective _ fun i j hij => Fin.ext (hc.emb_inj i.val i.isLt j.val j.isLt hij)]
    simp
  have hle := Finset.card_le_card hSsub
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ] at hle
  exact hle

lemma p1MovesBefore_succ_eq_self {V : Type*} {D d : ℕ} (N : Net V D) (b h : V)
    (n : ℕ) (σ : ℕ → Fin (d + 2) × Bool) (t : ℕ)
    (hnot : ¬ IsP1Move (run N b h (teamProto n d D) σ t) (run N b h (teamProto n d D) σ (t + 1)) (σ t).1) :
    p1MovesBefore N b h n σ (t + 1) = p1MovesBefore N b h n σ t := by
  unfold p1MovesBefore
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hnot]

lemma p1MovesBefore_succ_eq_add_one {V : Type*} {D d : ℕ} (N : Net V D) (b h : V)
    (n : ℕ) (σ : ℕ → Fin (d + 2) × Bool) (t : ℕ)
    (hyes : IsP1Move (run N b h (teamProto n d D) σ t) (run N b h (teamProto n d D) σ (t + 1)) (σ t).1) :
    p1MovesBefore N b h n σ (t + 1) = p1MovesBefore N b h n σ t + 1 := by
  unfold p1MovesBefore
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hyes, Finset.card_insert_of_notMem]
  simp

/-- Congruence / monotonicity for `WrkHsInv` when worker `j` is not the active handshake peer
and `M`/`emb` only grow (when `lk ≠ some j`). -/
lemma wrkHsInv_mono {V : Type*} {d D : ℕ} {G : PortGraph V D} {h b : V}
    {M M' : GMap D} {emb emb' : ℕ → V} {n : ℕ} {secSt secSt' : SecState D d}
    {j : Fin (d + 1)} {c c' : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)}
    {wst : WrkState D} {asgn : Option (ℕ × Fin D)}
    (hh : WrkHsInv G h b M emb n secSt j c wst asgn)
    (hstat : c'.status j.succ = c.status j.succ)
    (hwdat : getWDat (c'.board h j.succ) = getWDat (c.board h j.succ))
    (hwack : getWAck (c'.board h j.succ) = getWAck (c.board h j.succ))
    (hsack : getSAck (c'.board h 0) j = getSAck (c.board h 0) j)
    (hsdat : getSDat (c'.board h 0) j = getSDat (c.board h 0) j)
    (hrcv : secRcvOf j secSt' = secRcvOf j secSt)
    (hsnd : secSndOf j secSt' = secSndOf j secSt)
    (hpend : secPend secSt' j = secPend secSt j)
    (hmap_eq : (M' = M ∧ emb' = emb ∧ secLock secSt' = secLock secSt) ∨
      (M.sz ≤ M'.sz ∧ (∀ w < M.sz, emb' w = emb w) ∧ secLock secSt ≠ some j ∧ secLock secSt' ≠ some j)) :
    WrkHsInv G h b M' emb' n secSt' j c' wst asgn := by
  refine ⟨hh.1, ?_⟩
  rcases hh.2 with h1 | h2 | h3 | h4
  · rcases h1 with ⟨hst, req, after, sndOpt, hopt, hph, hsd, hwa, hsn, hpe, hrc⟩
    refine Or.inl ⟨by rw [hstat]; exact hst, req, after, sndOpt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hopt with hopt1 | ⟨hw1, hw2, hw3⟩
      · exact Or.inl hopt1
      · exact Or.inr ⟨hw1, hw2, by rw [hrcv]; exact hw3⟩
    · rw [hwdat, hsack, hrcv]; exact hph
    · rw [hsdat]; exact hsd
    · rw [hwack]; exact hwa
    · rw [hsnd]; exact hsn
    · rw [hpend]; exact hpe
    · rcases hmap_eq with ⟨rfl, rfl, hlk⟩ | ⟨-, -, hlk1, hlk2⟩
      · rw [hlk]; exact hrc
      · rcases hrc with ⟨r1, r2, r3, -⟩ | ⟨u, p, q, dg, pa, ba, r1, r2, r3, -⟩ | ⟨u, p, q, dg, fd, -, -, -, hlkj, -⟩
        · exact Or.inl ⟨r1, r2, r3, hlk2⟩
        · exact Or.inr (Or.inl ⟨u, p, q, dg, pa, ba, r1, r2, r3, hlk2⟩)
        · exact absurd hlkj hlk1
  · rcases h2 with ⟨hst, req, after, hwst, hpe, hrc, hsn, hwd, hsa, hsd, hwa, hcomp⟩
    refine Or.inr (Or.inl ⟨by rw [hstat]; exact hst, req, after, hwst,
      by rw [hpend]; exact hpe, by rw [hrcv]; exact hrc, by rw [hsnd]; exact hsn,
      by rw [hwdat]; exact hwd, by rw [hsack]; exact hsa, by rw [hsdat]; exact hsd,
      by rw [hwack]; exact hwa, ?_⟩)
    rcases hmap_eq with ⟨rfl, rfl, hlk⟩ | ⟨-, -, -, hlk2⟩
    · rw [hlk]; exact hcomp
    · rcases hcomp with ⟨r1, r2, r3, -⟩ | ⟨u, p, q, dg, pa, ba, r1, r2, r3, -⟩
      · exact Or.inl ⟨r1, r2, r3, hlk2⟩
      · exact Or.inr ⟨u, p, q, dg, pa, ba, r1, r2, r3, hlk2⟩
  · rcases h3 with ⟨hst, rep, after, rcv, hwst, hpe, hrc, hwd, hsa, hph, hcomp⟩
    refine Or.inr (Or.inr (Or.inl ⟨by rw [hstat]; exact hst, rep, after, rcv, hwst,
      by rw [hpend]; exact hpe, by rw [hrcv]; exact hrc,
      by rw [hwdat]; exact hwd, by rw [hsack]; exact hsa,
      by rw [hsdat, hwack, hsnd]; exact hph, ?_⟩))
    rcases hmap_eq with ⟨rfl, rfl, hlk⟩ | ⟨hsz, hemb, hlk1, hlk2⟩
    · rw [hlk]; exact hcomp
    · rcases hcomp with ⟨u, p, pa, ba, r1, r2, r3, -, htv⟩ | ⟨u, p, q, dg, pa, ba, tour, -, -, -, hlkj, -⟩ | ⟨r1, r2, r3, -⟩
      · exact Or.inl ⟨u, p, pa, ba, r1, r2, r3, hlk2, tryValid_mono hsz hemb htv⟩
      · exact absurd hlkj hlk1
      · exact Or.inr (Or.inr ⟨r1, r2, r3, hlk2⟩)
  · rcases h4 with ⟨hrc, hsn, hpe, hwd, hsa, hsd, hwa, hst⟩
    refine Or.inr (Or.inr (Or.inr ⟨by rw [hrcv]; exact hrc, by rw [hsnd]; exact hsn,
      by rw [hpend]; exact hpe, by rw [hwdat]; exact hwd, by rw [hsack]; exact hsa,
      by rw [hsdat]; exact hsd, by rw [hwack]; exact hwa, ?_⟩))
    rw [hstat]; exact hst

/-- Helper: in `TeamInv`, a step that is a no-op (`run ... (t + 1) = run ... t`) preserves `TeamInv`. -/
lemma teamInv_noop {V : Type*} [Fintype V] {d D : ℕ} {G : PortGraph V D} {h b : V}
    {σ : ℕ → Fin (d + 2) × Bool} {t : ℕ}
    (hinv : TeamInv G h b σ t)
    (heq : run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1) =
           run (net G) b h (teamProto (Fintype.card V) d D) σ t) :
    TeamInv G h b σ (t + 1) := by
  rcases hinv with ⟨hinv⟩
  exact ⟨{
    secSt := hinv.secSt
    wst := hinv.wst
    emb := hinv.emb
    assigned := hinv.assigned
    reported := hinv.reported
    hsec_st := by rw [heq]; exact hinv.hsec_st
    hwrk_st := fun j => by rw [heq]; exact hinv.hwrk_st j
    hsec_pos := by rw [heq]; exact hinv.hsec_pos
    hsec_stat := by rw [heq]; exact hinv.hsec_stat
    hbd_lt := fun x i => by rw [heq]; exact hinv.hbd_lt x i
    hsec_off := fun x hx => by rw [heq]; exact hinv.hsec_off x hx
    hwrk_ch_off := fun j x hx => by rw [heq]; exact hinv.hwrk_ch_off j x hx
    hwrk_tok_card := fun j => by rw [heq]; exact hinv.hwrk_tok_card j
    hwrk_lab_zero := fun j hp x => by rw [heq]; exact hinv.hwrk_lab_zero j hp x
    hwrk_p2 := fun j hp => by
      obtain ⟨t₀, ht₀, h1, h2, h3, h4⟩ := hinv.hwrk_p2 j hp
      exact ⟨t₀, Nat.le_succ_of_le ht₀, h1, h2, h3, h4⟩
    hmap := hinv.hmap
    hout_nodup := hinv.hout_nodup
    hout_valid := hinv.hout_valid
    hrep_sub := hinv.hrep_sub
    hasgn_in := hinv.hasgn_in
    hout_cov := hinv.hout_cov
    hasgn_inj := hinv.hasgn_inj
    hwalk := fun j => by rw [heq]; exact hinv.hwalk j
    hhs := fun hover j => by rw [heq] at hover ⊢; exact hinv.hhs hover j
    hcredit := by
      have hnot : ¬ IsP1Move (run (net G) b h (teamProto (Fintype.card V) d D) σ t)
          (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)) (σ t).1 := by
        intro ⟨⟨h1, p, h2⟩, _⟩; rw [heq, h1] at h2; cases h2
      rw [p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot, heq]
      exact hinv.hcredit }⟩

lemma hsPhase_none_ack {bs : List Bool} {dat ack : ℕ} {sndOpt : Option SndState}
    (h : HsPhase bs dat ack sndOpt none) : ack = 0 := by
  cases h <;> rfl

lemma hsPhase_none_dat {bs : List Bool} {dat ack : ℕ} {rcvOpt : Option RcvState}
    (h : HsPhase bs dat ack none rcvOpt) : dat = 0 := by
  cases h; rfl

/-- Secretary step (`(σ t) = (0, true)`) preserves `TeamInv`. -/
lemma teamInv_step_sec {V : Type*} [Fintype V] {d D : ℕ} {G : PortGraph V D} {h b : V}
    {σ : ℕ → Fin (d + 2) × Bool} {t : ℕ}
    (hinv : TeamInv G h b σ t) (hσ : σ t = (0, true)) :
    TeamInv G h b σ (t + 1) := by
  rcases hinv with ⟨hinv⟩
  set n := Fintype.card V
  set P := teamProto n d D
  set c := run (net G) b h P σ t
  have hc' : run (net G) b h P σ (t + 1) = step (net G) b P c (0, true) := by
    change step (net G) b P c (σ t) = _; rw [hσ]
  rcases hinv.hsec_stat with ⟨hover0, hstat0⟩ | ⟨hover0, W0, hstat0, hcov0⟩
  swap
  · -- Secretary already `.done W0`, so step is a no-op
    have hstat0' : c.status 0 = .done W0 := hstat0
    exact teamInv_noop ⟨hinv⟩ (by rw [hc']; simp [step, hstat0']; rfl)
  · -- Secretary is `.here` with `getOver = false`
    have hhs0 := hinv.hhs hover0
    have hstat0' : c.status 0 = .here := hstat0
    have hstep_eq : run (net G) b h P σ (t + 1) = actStep (net G) P c 0 := by
      rw [hc']; simp [step, hstat0']
    have hact_eq : P.act (c.state 0) (viewOf (net G) c 0) =
        let r := secAct n d D hinv.secSt (viewOf (net G) c 0)
        (.sec r.1, r.2.1, r.2.2) := by
      rw [hinv.hsec_st]; rfl
    have hbd_own := teamProto_own_board n d D (c.state 0) (viewOf (net G) c 0)
    have hown0 : teamOwner (c.state 0) = 0 := by rw [hinv.hsec_st]; rfl
    rw [hown0] at hbd_own
    have hcurA : ∀ j : Fin (d + 1), getSAck (c.board h 0) j < 3 := fun j => getSAck_lt _ j
    have hcurD : ∀ j : Fin (d + 1), getSDat (c.board h 0) j % 7 < 7 := fun j => Nat.mod_lt _ (by decide)
    -- Also `getSDat (c.board h 0) j < 7` since `getDigit 21 < 21`
    have hgetSDat_mod : ∀ j : Fin (d + 1), getSDat (c.board h 0) j % 7 = getSDat (c.board h 0) j := by
      intro j
      have hlt : getSDat (c.board h 0) j < 7 := by
        unfold getSDat getDigit
        exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by decide))
      exact Nat.mod_eq_of_lt hlt
    -- General helper to construct `TeamInv (t + 1)` when `secAct` does `.wait` and only `secSt`,
    -- `bd h 0`, and optionally `(emb, assigned, reported)` change.
    have hsec_pos_eq : c.pos 0 = h := hinv.hsec_pos
    have hstep_pos : (run (net G) b h P σ (t + 1)).pos = c.pos := by rw [hstep_eq]; rfl
    have hstep_ent : (run (net G) b h P σ (t + 1)).entry = c.entry := by rw [hstep_eq]; rfl
    have hstep_wrk_st : ∀ j : Fin (d + 1), (run (net G) b h P σ (t + 1)).state j.succ = .wrk j (hinv.wst j) := by
      intro j; rw [hstep_eq]; simp [actStep]
      exact hinv.hwrk_st j
    have hstep_wrk_stat : ∀ j : Fin (d + 1), (run (net G) b h P σ (t + 1)).status j.succ = c.status j.succ := by
      intro j; rw [hstep_eq]; simp [actStep]
    have hstep_wrk_bd : ∀ (x : V) (j : Fin (d + 1)),
        (run (net G) b h P σ (t + 1)).board x j.succ = c.board x j.succ := by
      intro x j; rw [hstep_eq]; simp only [actStep]
      by_cases hxh : x = h
      · subst hxh; rw [hsec_pos_eq, Function.update_self]
        have h1 := hbd_own.1 j.succ (Fin.succ_ne_zero j)
        simpa [viewOf, hsec_pos_eq] using h1
      · rw [Function.update_of_ne (by rw [hsec_pos_eq]; exact hxh)]
    have hstep_bd_lt : ∀ x i, (run (net G) b h P σ (t + 1)).board x i < teamRadix d := by
      intro x i; rw [hstep_eq]; simp only [actStep]
      by_cases hxh : x = c.pos 0
      · rw [hxh, Function.update_self]
        by_cases hi : i = 0
        · subst hi; exact hbd_own.2
        · have h1 := hbd_own.1 i hi
          change (P.act (c.state 0) (viewOf (net G) c 0)).2.1 i = c.board (c.pos 0) i at h1
          rw [h1]; exact hinv.hbd_lt (c.pos 0) i
      · have hupd : Function.update c.board (c.pos 0) (P.act (c.state 0) (viewOf (net G) c 0)).2.1 x = c.board x :=
          Function.update_of_ne hxh _ c.board
        rw [hupd]; exact hinv.hbd_lt x i
    have hstep_sec_off : ∀ x, x ≠ h → (run (net G) b h P σ (t + 1)).board x 0 = 0 := by
      intro x hxh
      have hne : x ≠ c.pos 0 := by rw [hsec_pos_eq]; exact hxh
      rw [hstep_eq]; simp only [actStep]
      have hupd : Function.update c.board (c.pos 0) (P.act (c.state 0) (viewOf (net G) c 0)).2.1 x = c.board x :=
        Function.update_of_ne hne _ c.board
      rw [hupd]; exact hinv.hsec_off x hxh
    have hstep_ch_off : ∀ (j : Fin (d + 1)) (x : V), x ≠ h →
        getWDat ((run (net G) b h P σ (t + 1)).board x j.succ) = 0 ∧
        getWAck ((run (net G) b h P σ (t + 1)).board x j.succ) = 0 := by
      intro j x hxh; rw [hstep_wrk_bd x j]; exact hinv.hwrk_ch_off j x hxh
    have hstep_tok : ∀ j : Fin (d + 1),
        (Finset.univ.filter (fun x : V =>
          getTok ((run (net G) b h P σ (t + 1)).board x j.succ) ≠ 0)).card ≤ 1 := by
      intro j; simp only [hstep_wrk_bd]; exact hinv.hwrk_tok_card j
    have hstep_lab : ∀ j : Fin (d + 1), isPhase2 (hinv.wst j) = false →
        ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j.succ) = 0 := by
      intro j hp x; rw [hstep_wrk_bd x j]; exact hinv.hwrk_lab_zero j hp x
    have hstep_p2 : ∀ j : Fin (d + 1), isPhase2 (hinv.wst j) = true →
        ∃ t₀ ≤ t + 1,
          (run (net G) b h P σ t₀).pos j.succ = h ∧
          (run (net G) b h P σ t₀).status j.succ = .here ∧
          (run (net G) b h P σ t₀).state j.succ = .wrk j (.phase2 .init) ∧
          (∀ x, getLab ((run (net G) b h P σ t₀).board x j.succ) = 0) := by
      intro j hp
      obtain ⟨t₀, ht₀, h1, h2, h3, h4⟩ := hinv.hwrk_p2 j hp
      exact ⟨t₀, Nat.le_succ_of_le ht₀, h1, h2, h3, h4⟩
    have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
      rw [hσ]; dsimp only
      intro ⟨⟨_, p, hp⟩, _⟩
      rw [hstep_eq] at hp; simp only [actStep, Function.update_self, hact_eq] at hp
      -- `secAct` only returns `.wait` or `.stop _`, never `.go _`
      have hact_ne_go : ∀ st v, ∀ q, (secAct n d D st v).2.2 ≠ .go q := by
        intro st v q; cases st with
        | init => simp [secAct]
        | main M out lk pend nextJ =>
          unfold secAct; dsimp only; split_ifs
          · simp
          · cases findRR nextJ (fun j => decide (getWDat (v.board j.succ) ≠ 0))
            · cases lk
              · cases findRR nextJ (fun j => decide (pend j = some .lock))
                · cases findRR nextJ (fun j => decide (pend j = some .idle)) <;>
                  cases M.unres.filter (fun e => decide (e ∉ out)) <;> simp
                · simp
              · cases findRR nextJ (fun j => decide (pend j = some .idle)) <;>
                cases M.unres.filter (fun e => decide (e ∉ out)) <;> simp
            · simp
        | recving M out lk pend j rcv =>
          unfold secAct; dsimp only
          cases hrc : rcvStep rcv (getWDat (v.board j.succ)) with
          | mk a' res =>
            cases res with
            | inl _ => simp
            | inr bs => cases hdec : decReqBits D bs <;> simp [hdec]
        | sending M out lk pend nextJ j snd =>
          unfold secAct; dsimp only
          cases hsn : sndStep snd (getWAck (v.board j.succ)) with
          | mk s' res =>
            cases res <;> simp
      cases ha : (secAct n d D hinv.secSt (viewOf (net G) c 0)).2.2 with
      | wait => simp [ha, afterAct] at hp
      | stop out => simp [ha, afterAct] at hp
      | go q => exact hact_ne_go _ _ q ha
    have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t :=
      p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
    have hst0_eq : (run (net G) b h P σ (t + 1)).state 0 =
        .sec (secAct n d D hinv.secSt (viewOf (net G) c 0)).1 := by
      rw [hstep_eq]; simp [actStep, hact_eq]
    have hbd0_eq : (run (net G) b h P σ (t + 1)).board h 0 =
        (secAct n d D hinv.secSt (viewOf (net G) c 0)).2.1 0 := by
      rw [hstep_eq]; simp [actStep, hsec_pos_eq, hact_eq]
    have hstat0_eq : (run (net G) b h P σ (t + 1)).status 0 =
        afterAct (net G) h (secAct n d D hinv.secSt (viewOf (net G) c 0)).2.2 := by
      rw [hstep_eq]; simp [actStep, hsec_pos_eq, hact_eq]
    -- Now case split on `hinv.secSt`
    cases hsst : hinv.secSt with
    | init =>
      have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 =
          .sec (.main (GMap.init (G.degree h)) [] none (fun _ => none) ⟨0, Nat.succ_pos d⟩) := by
        rw [hst0_eq, hsst]; simp [ secAct, viewOf, hsec_pos_eq, net]
      have hbd0' : (run (net G) b h P σ (t + 1)).board h 0 =
          packSec (d := d) false (fun _ => 0) (fun _ => 0) := by
        rw [hbd0_eq, hsst]; simp [secAct]
      have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .here := by
        rw [hstat0_eq, hsst]; simp [ secAct, afterAct]
      have hgetO' : getOver ((run (net G) b h P σ (t + 1)).board h 0) = false := by
        rw [hbd0']; exact getOver_packSec (d := d) _ _ _
      have hgetA' : ∀ j : Fin (d + 1), getSAck ((run (net G) b h P σ (t + 1)).board h 0) j = getSAck (c.board h 0) j := by
        intro j
        have h0 : getSAck (c.board h 0) j = 0 := by
          rcases (hhs0 j).2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨-, req, after, sndOpt, -, hph, -, -, -, -, -⟩
            rw [hsst] at hph; simp only [secRcvOf] at hph
            exact hsPhase_none_ack hph
          · rcases h2 with ⟨-, -, -, -, -, -, -, -, hsa, -⟩; exact hsa
          · rcases h3 with ⟨-, -, -, -, -, -, -, -, hsa, -⟩; exact hsa
          · rcases h4 with ⟨-, -, -, -, hsa, -⟩; exact hsa
        rw [hbd0', getSAck_packSec _ _ _ (fun _ => by decide) (fun _ => by decide), h0]
      have hgetD' : ∀ j : Fin (d + 1), getSDat ((run (net G) b h P σ (t + 1)).board h 0) j = getSDat (c.board h 0) j := by
        intro j
        have h0 : getSDat (c.board h 0) j = 0 := by
          rcases (hhs0 j).2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨-, -, -, -, -, -, hsd, -⟩; exact hsd
          · rcases h2 with ⟨-, -, -, -, -, -, -, -, -, hsd, -⟩; exact hsd
          · rcases h3 with ⟨_, _, _, _, _, _, _, _, _, hph, _⟩
            rw [hsst] at hph; simp only [secSndOf] at hph
            exact hsPhase_none_dat hph
          · rcases h4 with ⟨-, -, -, -, -, hsd, -⟩; exact hsd
        rw [hbd0', getSDat_packSec _ _ _ (fun _ => by decide) (fun _ => by decide), h0]
      exact Nonempty.intro
        { secSt := .main (GMap.init (G.degree h)) [] none (fun _ => none) ⟨0, Nat.succ_pos d⟩
          wst := hinv.wst
          emb := hinv.emb
          assigned := hinv.assigned
          reported := hinv.reported
          hsec_st := hsec_st'
          hwrk_st := hstep_wrk_st
          hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
          hsec_stat := Or.inl ⟨hgetO', hstat0'⟩
          hbd_lt := hstep_bd_lt
          hsec_off := hstep_sec_off
          hwrk_ch_off := hstep_ch_off
          hwrk_tok_card := hstep_tok
          hwrk_lab_zero := hstep_lab
          hwrk_p2 := hstep_p2
          hmap := by simpa [secMap, hsst] using hinv.hmap
          hout_nodup := by simp [secOut]
          hout_valid := by simp [secMap, secOut]
          hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
          hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
          hout_cov := by simp [secOut]
          hasgn_inj := hinv.hasgn_inj
          hwalk := fun j => by
            have hw := hinv.hwalk j
            rw [hsst] at hw
            exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
              (fun x => by rw [hstep_wrk_bd x j]) hw
          hhs := fun _ j => by
            have hh := hhs0 j
            rw [hsst] at hh; simp only [secMap] at hh
            exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
              (hgetA' j) (hgetD' j) rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
          hcredit := by
            have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr
            change p1MovesBefore (net G) b h n σ (t + 1) +
              ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * 0
            rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }
    | main M out lk pend nextJ =>
      by_cases hdone : n - 1 ≤ M.sz
      · -- Secretary finishes and broadcasts `getOver = true`
        have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 = .sec (.main M out lk pend nextJ) := by
          rw [hst0_eq, hsst]; simp [ secAct, hdone]
        have hbd0' : (run (net G) b h P σ (t + 1)).board h 0 =
            packSec (d := d) true (fun _ => 0) (fun _ => 0) := by
          rw [hbd0_eq, hsst]; simp [secAct, hdone]
        have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .done M.tourPorts := by
          rw [hstat0_eq, hsst]; simp [ secAct, hdone, afterAct]
        have hgetO' : getOver ((run (net G) b h P σ (t + 1)).board h 0) = true := by
          rw [hbd0']; exact getOver_packSec _ _ _
        have hmapM : MapCorrect G h b M hinv.emb := by simpa [secMap, hsst] using hinv.hmap
        have hsz_eq : M.sz = n - 1 := Nat.le_antisymm (mapCorrect_sz_le hmapM) hdone
        have hcov : CoversSafe (net G) b h M.tourPorts := coversSafe_of_sz hmapM hsz_eq
        exact Nonempty.intro
          { secSt := .main M out lk pend nextJ
            wst := hinv.wst
            emb := hinv.emb
            assigned := hinv.assigned
            reported := hinv.reported
            hsec_st := hsec_st'
            hwrk_st := hstep_wrk_st
            hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
            hsec_stat := Or.inr ⟨hgetO', M.tourPorts, hstat0', hcov⟩
            hbd_lt := hstep_bd_lt
            hsec_off := hstep_sec_off
            hwrk_ch_off := hstep_ch_off
            hwrk_tok_card := hstep_tok
            hwrk_lab_zero := hstep_lab
            hwrk_p2 := hstep_p2
            hmap := hmapM
            hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
            hout_valid := by simpa [secMap, secOut, hsst] using hinv.hout_valid
            hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
            hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
            hout_cov := by simpa [secOut, hsst] using hinv.hout_cov
            hasgn_inj := hinv.hasgn_inj
            hwalk := fun j => by
              have hw := hinv.hwalk j; rw [hsst] at hw
              exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                (fun x => by rw [hstep_wrk_bd x j]) hw
            hhs := fun hover => by rw [hgetO'] at hover; cases hover
            hcredit := by
              have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr; change p1MovesBefore (net G) b h n σ (t + 1) + ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * out.length; rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }
      · -- `¬ (n - 1 ≤ M.sz)`: check incoming request / pending lock / pending idle / stay main
        have hmapM : MapCorrect G h b M hinv.emb := by simpa [secMap, hsst] using hinv.hmap
        have hbd_keep : packSec (d := d) false (fun i => getSAck (c.board h 0) i)
            (fun i => getSDat (c.board h 0) i % 7) =
            packSec (d := d) false (fun i => getSAck (c.board h 0) i)
            (fun i => getSDat (c.board h 0) i % 7) := rfl
        have hgetO_keep : getOver (packSec (d := d) false (fun i => getSAck (c.board h 0) i)
            (fun i => getSDat (c.board h 0) i % 7)) = false :=
          getOver_packSec _ _ _
        have hgetA_keep : ∀ j, getSAck (packSec (d := d) false (fun i => getSAck (c.board h 0) i)
            (fun i => getSDat (c.board h 0) i % 7)) j = getSAck (c.board h 0) j := fun j =>
          getSAck_packSec _ _ _ hcurA hcurD j
        have hgetD_keep : ∀ j, getSDat (packSec (d := d) false (fun i => getSAck (c.board h 0) i)
            (fun i => getSDat (c.board h 0) i % 7)) j = getSDat (c.board h 0) j := fun j => by
          rw [getSDat_packSec _ _ _ hcurA hcurD j, hgetSDat_mod j]
        cases hfindW : findRR nextJ (fun j => decide (getWDat (c.board h j.succ) ≠ 0)) with
        | some j₀ =>
          have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 =
              .sec (.recving M out lk pend j₀ (.recving [] false)) := by
            rw [hst0_eq, hsst]; simp only [secAct, viewOf, hsec_pos_eq, hdone, ↓reduceIte, hfindW]
          have hbd0' : (run (net G) b h P σ (t + 1)).board h 0 =
              packSec (d := d) false (fun i => getSAck (c.board h 0) i)
                (fun i => getSDat (c.board h 0) i % 7) := by
            rw [hbd0_eq, hsst]; simp only [secAct, viewOf, hsec_pos_eq, hdone, ↓reduceIte, hfindW, Function.update_self]
          have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .here := by
            rw [hstat0_eq, hsst]; simp only [secAct, viewOf, hsec_pos_eq, hdone, ↓reduceIte, hfindW, afterAct]
          have hwdat_nz : getWDat (c.board h j₀.succ) ≠ 0 :=
            of_decide_eq_true (findRR_some nextJ _ j₀ hfindW)
          exact Nonempty.intro
            { secSt := .recving M out lk pend j₀ (.recving [] false)
              wst := hinv.wst
              emb := hinv.emb
              assigned := hinv.assigned
              reported := hinv.reported
              hsec_st := hsec_st'
              hwrk_st := hstep_wrk_st
              hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
              hsec_stat := Or.inl ⟨by rw [hbd0']; exact hgetO_keep, hstat0'⟩
              hbd_lt := hstep_bd_lt
              hsec_off := hstep_sec_off
              hwrk_ch_off := hstep_ch_off
              hwrk_tok_card := hstep_tok
              hwrk_lab_zero := hstep_lab
              hwrk_p2 := hstep_p2
              hmap := hmapM
              hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
              hout_valid := by simpa [secMap, secOut, hsst] using hinv.hout_valid
              hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
              hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
              hout_cov := by simpa [secOut, hsst] using hinv.hout_cov
              hasgn_inj := hinv.hasgn_inj
              hwalk := fun j => by
                have hw := hinv.hwalk j; rw [hsst] at hw
                exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                  (fun x => by rw [hstep_wrk_bd x j]) hw
              hhs := fun _ j => by
                by_cases hj : j = j₀
                · subst hj
                  have hh := hhs0 j; rw [hsst] at hh
                  refine ⟨hh.1, ?_⟩
                  rcases hh.2 with h1 | h2 | h3 | h4
                  · rcases h1 with ⟨hst, req, after, sndOpt, hopt, hph, hsd, hwa, hsn, hpe, hrc⟩
                    simp only [secRcvOf] at hph
                    generalize hwd_eq : getWDat (c.board h j.succ) = wd at hph
                    generalize hsa_eq : getSAck (c.board h 0) j = sa at hph
                    cases hph with
                    | idle => exact absurd hwd_eq hwdat_nz
                    | started =>
                      have hopt1 : ∃ snd, hinv.wst j = .sendReq snd after ∧
                          (some ⟨encReqBits D req, false⟩ : Option SndState) = some snd := by
                        rcases hopt with h1 | ⟨-, hc, -⟩
                        · exact h1
                        · cases hc
                      refine Or.inl ⟨by rw [hstep_wrk_stat]; exact hst, req, after,
                        some ⟨encReqBits D req, false⟩, Or.inl hopt1, ?_,
                        by rw [hbd0', hgetD_keep]; exact hsd,
                        by rw [hstep_wrk_bd]; exact hwa, rfl, hpe, hrc⟩
                      rw [hstep_wrk_bd, hbd0', hgetA_keep, hwd_eq, hsa_eq]
                      simpa [secRcvOf] using HsPhase.mid (bs := encReqBits D req) [] (encReqBits D req)
                        false 0 (by simp) (by simp) (Or.inl ⟨rfl, rfl⟩)
                  · rcases h2 with ⟨-, -, -, -, -, -, -, hwd, -⟩; exact absurd hwd hwdat_nz
                  · rcases h3 with ⟨-, -, -, -, -, -, -, hwd, -⟩; exact absurd hwd hwdat_nz
                  · rcases h4 with ⟨-, -, -, hwd, -⟩; exact absurd hwd hwdat_nz
                · have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                  exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                    (by rw [hbd0']; exact hgetA_keep j) (by rw [hbd0']; exact hgetD_keep j)
                    (by simp [secRcvOf, Ne.symm hj]) rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
              hcredit := by
                have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr; change p1MovesBefore (net G) b h n σ (t + 1) + ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * out.length; rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }

        | none =>
          -- No incoming request. Check `lk = none` and pending `.lock`, else pending `.idle` + unres edge
          by_cases hlock_go : lk = none ∧ (findRR nextJ (fun j => decide (pend j = some .lock))).isSome
          · rcases hlock_go with ⟨hlk_none, hfindL_some⟩
            subst hlk_none
            rcases Option.isSome_iff_exists.mp hfindL_some with ⟨j₀, hfindL⟩
            have hpend_j₀ : pend j₀ = some .lock := of_decide_eq_true (findRR_some nextJ _ j₀ hfindL)
            have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 =
                .sec (.sending M out (some j₀) (Function.update pend j₀ none) nextJ j₀
                  ⟨encRepBits D (.tourMap M.tour), false⟩) := by
              rw [hst0_eq, hsst]; simp only [secAct, viewOf, hsec_pos_eq, hdone, ↓reduceIte, hfindW, hfindL]
            have hbd0' : (run (net G) b h P σ (t + 1)).board h 0 =
                packSec (d := d) false (fun i => getSAck (c.board h 0) i)
                  (fun i => getSDat (c.board h 0) i % 7) := by
              rw [hbd0_eq, hsst]; simp only [secAct, viewOf, hsec_pos_eq, hdone, ↓reduceIte, hfindW, hfindL, Function.update_self]
            have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .here := by
              rw [hstat0_eq, hsst]; simp only [secAct, viewOf, hsec_pos_eq, hdone, ↓reduceIte, hfindW, hfindL, afterAct]
            -- Extract j₀'s pending `.lock` state from `hhs0 j₀`
            have hhj₀ := hhs0 j₀; rw [hsst] at hhj₀
            have hj₀_case2 : c.status j₀.succ = .here ∧ ∃ u p q dg pa ba,
                hinv.wst j₀ = .recvRep (.recving [] false) (.wantLock u p q dg pa ba) ∧
                hinv.assigned j₀ = some (u, p) ∧
                getWDat (c.board h j₀.succ) = 0 ∧ getSAck (c.board h 0) j₀ = 0 ∧
                getSDat (c.board h 0) j₀ = 0 ∧ getWAck (c.board h j₀.succ) = 0 := by
              rcases hhj₀.2 with h1 | h2 | h3 | h4
              · rcases h1 with ⟨-, -, -, -, -, -, -, -, -, hpe, -⟩
                simp only [secPend] at hpe; rw [hpend_j₀] at hpe; cases hpe
              · rcases h2 with ⟨hst, req, after, hwst, hpe, -, -, hwd, hsa, hsd, hwa, hcomp⟩
                simp only [secPend] at hpe; rw [hpend_j₀] at hpe; cases hpe
                rcases hcomp with ⟨hc, -⟩ | ⟨u, p, q, dg, pa, ba, -, hafter, hasgn, -⟩
                · cases hc
                · subst hafter; exact ⟨hst, u, p, q, dg, pa, ba, hwst, hasgn, hwd, hsa, hsd, hwa⟩
              · rcases h3 with ⟨-, -, -, -, -, hpe, -⟩
                simp only [secPend] at hpe; rw [hpend_j₀] at hpe; cases hpe
              · rcases h4 with ⟨-, -, hpe, -⟩
                simp only [secPend] at hpe; rw [hpend_j₀] at hpe; cases hpe
            rcases hj₀_case2 with ⟨hst_j₀, u, p, q, dg, pa, ba, hwst_j₀, hasgn_j₀, hwd_j₀, hsa_j₀, hsd_j₀, hwa_j₀⟩
            exact Nonempty.intro
              { secSt := .sending M out (some j₀) (Function.update pend j₀ none) nextJ j₀
                  ⟨encRepBits D (.tourMap M.tour), false⟩
                wst := hinv.wst
                emb := hinv.emb
                assigned := hinv.assigned
                reported := hinv.reported
                hsec_st := hsec_st'
                hwrk_st := hstep_wrk_st
                hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
                hsec_stat := Or.inl ⟨by rw [hbd0']; exact hgetO_keep, hstat0'⟩
                hbd_lt := hstep_bd_lt
                hsec_off := hstep_sec_off
                hwrk_ch_off := hstep_ch_off
                hwrk_tok_card := hstep_tok
                hwrk_lab_zero := hstep_lab
                hwrk_p2 := hstep_p2
                hmap := hmapM
                hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
                hout_valid := by simpa [secMap, secOut, hsst] using hinv.hout_valid
                hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
                hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
                hout_cov := by simpa [secOut, hsst] using hinv.hout_cov
                hasgn_inj := hinv.hasgn_inj
                hwalk := fun j => by
                  have hw := hinv.hwalk j; rw [hsst] at hw
                  by_cases hj : j = j₀
                  · subst hj
                    have hw' := wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                      (fun x => by rw [hstep_wrk_bd x j]) hw
                    change WrkWalkInv G h b M hinv.emb j (run (net G) b h P σ (t + 1)) (hinv.wst j)
                      (hinv.assigned j) (some j)
                    simp only [WrkWalkInv, secMap, hstep_wrk_stat, hst_j₀, WrkWalkInvHere, hwst_j₀] at hw' ⊢
                    exact hw'
                  · have hw' := wrkWalkInv_mono_map (le_refl M.sz) (fun _ _ => rfl)
                      (by simp [secLock]) (show (some j₀ : Option (Fin (d + 1))) ≠ some j by simp [Ne.symm hj]) hw
                    exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                      (fun x => by rw [hstep_wrk_bd x j]) hw'
                hhs := fun _ j => by
                  by_cases hj : j = j₀
                  · subst hj
                    refine ⟨hhj₀.1, Or.inr (Or.inr (Or.inl ⟨by rw [hstep_wrk_stat]; exact hst_j₀,
                      .tourMap M.tour, .wantLock u p q dg pa ba, .recving [] false, hwst_j₀,
                      by simp [secPend], rfl, by rw [hstep_wrk_bd]; exact hwd_j₀,
                      by rw [hbd0', hgetA_keep]; exact hsa_j₀, ?_, ?_⟩))⟩
                    · rw [hbd0', hgetD_keep, hstep_wrk_bd, hsd_j₀, hwa_j₀]
                      simpa [secSndOf] using HsPhase.idleRcv (bs := encRepBits D (.tourMap M.tour))
                    · refine Or.inr (Or.inl ⟨u, p, q, dg, pa, ba, M.tour, rfl, rfl, hasgn_j₀, rfl,
                        tour_valid hmapM, ?_, tour_visits hmapM⟩)
                      have hlen := tour_length hmapM
                      have hsz_le := mapCorrect_sz_le hmapM
                      omega
                  · have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                    exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                      (by rw [hbd0']; exact hgetA_keep j) (by rw [hbd0']; exact hgetD_keep j)
                      rfl (by simp [secSndOf, Ne.symm hj]) (by simp [secPend, Function.update_of_ne hj])
                      (Or.inr ⟨le_refl _, fun _ _ => rfl, by simp [secLock], by simp [secLock, Ne.symm hj]⟩)
                hcredit := by
                  have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr; change p1MovesBefore (net G) b h n σ (t + 1) + ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * out.length; rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }
          · -- Not granting lock: check pending `.idle` + available unresolved edge
            have hnot_lock : ∀ j, lk = none → findRR nextJ (fun j => decide (pend j = some .lock)) ≠ some j := by
              intro j hlk hfl; exact hlock_go ⟨hlk, by simp [hfl]⟩
            have hbranch_eq : (secAct n d D (.main M out lk pend nextJ) (viewOf (net G) c 0)) =
                match findRR nextJ (fun j => decide (pend j = some .idle)),
                      M.unres.filter (fun e => decide (e ∉ out)) with
                | some j, e :: _ =>
                  (.sending M (e :: out) lk (Function.update pend j none) nextJ j
                    ⟨encRepBits D (.tryPort e.1 e.2 (M.path e.1) (M.back e.1)), false⟩,
                    Function.update (c.board h) 0 (packSec (d := d) false (fun i => getSAck (c.board h 0) i)
                      (fun i => getSDat (c.board h 0) i % 7)), .wait)
                | _, _ =>
                  (.main M out lk pend nextJ,
                    Function.update (c.board h) 0 (packSec (d := d) false (fun i => getSAck (c.board h 0) i)
                      (fun i => getSDat (c.board h 0) i % 7)), .wait) := by
              unfold secAct; simp only [hdone, ↓reduceIte, viewOf, hsec_pos_eq, hfindW]
              cases hlk : lk with
              | none =>
                cases hfl : findRR nextJ (fun j => decide (pend j = some .lock)) with
                | none => rfl
                | some j => exact absurd hfl (hnot_lock j hlk)
              | some _ => rfl
            cases hfindI : findRR nextJ (fun j => decide (pend j = some .idle)) with
            | none =>
              have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 = .sec (.main M out lk pend nextJ) := by
                rw [hst0_eq, hsst]; simp [ hbranch_eq, hfindI]
              have hbd0' : (run (net G) b h P σ (t + 1)).board h 0 =
                  packSec (d := d) false (fun i => getSAck (c.board h 0) i)
                    (fun i => getSDat (c.board h 0) i % 7) := by
                rw [hbd0_eq, hsst]; simp only [hbranch_eq, hfindI, Function.update_self]
              have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .here := by
                rw [hstat0_eq, hsst]; simp [ hbranch_eq, hfindI, afterAct]
              exact Nonempty.intro
                { secSt := .main M out lk pend nextJ
                  wst := hinv.wst
                  emb := hinv.emb
                  assigned := hinv.assigned
                  reported := hinv.reported
                  hsec_st := hsec_st'
                  hwrk_st := hstep_wrk_st
                  hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
                  hsec_stat := Or.inl ⟨by rw [hbd0']; exact hgetO_keep, hstat0'⟩
                  hbd_lt := hstep_bd_lt
                  hsec_off := hstep_sec_off
                  hwrk_ch_off := hstep_ch_off
                  hwrk_tok_card := hstep_tok
                  hwrk_lab_zero := hstep_lab
                  hwrk_p2 := hstep_p2
                  hmap := hmapM
                  hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
                  hout_valid := by simpa [secMap, secOut, hsst] using hinv.hout_valid
                  hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
                  hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
                  hout_cov := by simpa [secOut, hsst] using hinv.hout_cov
                  hasgn_inj := hinv.hasgn_inj
                  hwalk := fun j => by
                    have hw := hinv.hwalk j; rw [hsst] at hw
                    exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                      (fun x => by rw [hstep_wrk_bd x j]) hw
                  hhs := fun _ j => by
                    have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                    exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                      (by rw [hbd0']; exact hgetA_keep j) (by rw [hbd0']; exact hgetD_keep j)
                      rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
                  hcredit := by
                    have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr; change p1MovesBefore (net G) b h n σ (t + 1) + ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * out.length; rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }
            | some j₀ =>
              cases hunres : M.unres.filter (fun e => decide (e ∉ out)) with
              | nil =>
                have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 = .sec (.main M out lk pend nextJ) := by
                  rw [hst0_eq, hsst]; simp only [hbranch_eq, hfindI, hunres]
                have hbd0' : (run (net G) b h P σ (t + 1)).board h 0 =
                    packSec (d := d) false (fun i => getSAck (c.board h 0) i)
                      (fun i => getSDat (c.board h 0) i % 7) := by
                  rw [hbd0_eq, hsst]; simp only [hbranch_eq, hfindI, hunres, Function.update_self]
                have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .here := by
                  rw [hstat0_eq, hsst]; simp only [hbranch_eq, hfindI, hunres, afterAct]
                exact Nonempty.intro
                  { secSt := .main M out lk pend nextJ
                    wst := hinv.wst
                    emb := hinv.emb
                    assigned := hinv.assigned
                    reported := hinv.reported
                    hsec_st := hsec_st'
                    hwrk_st := hstep_wrk_st
                    hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
                    hsec_stat := Or.inl ⟨by rw [hbd0']; exact hgetO_keep, hstat0'⟩
                    hbd_lt := hstep_bd_lt
                    hsec_off := hstep_sec_off
                    hwrk_ch_off := hstep_ch_off
                    hwrk_tok_card := hstep_tok
                    hwrk_lab_zero := hstep_lab
                    hwrk_p2 := hstep_p2
                    hmap := hmapM
                    hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
                    hout_valid := by simpa [secMap, secOut, hsst] using hinv.hout_valid
                    hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
                    hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
                    hout_cov := by simpa [secOut, hsst] using hinv.hout_cov
                    hasgn_inj := hinv.hasgn_inj
                    hwalk := fun j => by
                      have hw := hinv.hwalk j; rw [hsst] at hw
                      exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                        (fun x => by rw [hstep_wrk_bd x j]) hw
                    hhs := fun _ j => by
                      have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                      exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                        (by rw [hbd0']; exact hgetA_keep j) (by rw [hbd0']; exact hgetD_keep j)
                        rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
                    hcredit := by
                      have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr; change p1MovesBefore (net G) b h n σ (t + 1) + ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * out.length; rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }
              | cons e rest =>
                -- Assigning edge `e` to idle worker `j₀`!
                have hpend_j₀ : pend j₀ = some .idle := of_decide_eq_true (findRR_some nextJ _ j₀ hfindI)
                have he_mem : e ∈ M.unres.filter (fun e => decide (e ∉ out)) := by rw [hunres]; simp
                rw [List.mem_filter] at he_mem
                have he_unres : e ∈ M.unres := he_mem.1
                have he_not_out : e ∉ out := of_decide_eq_true he_mem.2
                have he_valid : e.1 < M.sz ∧ e.2.val < G.degree (hinv.emb e.1) := by
                  simp only [GMap.unres, List.mem_flatMap, List.mem_range, List.mem_map,
                    List.mem_filter, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq] at he_unres
                  rcases he_unres with ⟨u, hu, p, ⟨-, hp, -⟩, rfl⟩
                  exact ⟨hu, by rw [← hmapM.deg_eq u hu]; exact hp⟩
                have he_not_rep : e ∉ hinv.reported := fun hr =>
                  he_not_out (by simpa [secOut, hsst] using (hinv.hrep_sub e hr).1)
                have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 =
                    .sec (.sending M (e :: out) lk (Function.update pend j₀ none) nextJ j₀
                      ⟨encRepBits D (.tryPort e.1 e.2 (M.path e.1) (M.back e.1)), false⟩) := by
                  rw [hst0_eq, hsst]; simp only [hbranch_eq, hfindI, hunres]
                have hbd0' : (run (net G) b h P σ (t + 1)).board h 0 =
                    packSec (d := d) false (fun i => getSAck (c.board h 0) i)
                      (fun i => getSDat (c.board h 0) i % 7) := by
                  rw [hbd0_eq, hsst]; simp only [hbranch_eq, hfindI, hunres, Function.update_self]
                have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .here := by
                  rw [hstat0_eq, hsst]; simp only [hbranch_eq, hfindI, hunres, afterAct]
                have hhj₀ := hhs0 j₀; rw [hsst] at hhj₀
                have hj₀_idle : c.status j₀.succ = .here ∧
                    hinv.wst j₀ = .recvRep (.recving [] false) .wantTry ∧
                    hinv.assigned j₀ = none ∧ lk ≠ some j₀ ∧
                    getWDat (c.board h j₀.succ) = 0 ∧ getSAck (c.board h 0) j₀ = 0 ∧
                    getSDat (c.board h 0) j₀ = 0 ∧ getWAck (c.board h j₀.succ) = 0 := by
                  rcases hhj₀.2 with h1 | h2 | h3 | h4
                  · rcases h1 with ⟨-, -, -, -, -, -, -, -, -, hpe, -⟩
                    simp only [secPend] at hpe; rw [hpend_j₀] at hpe; cases hpe
                  · rcases h2 with ⟨hst, req, after, hwst, hpe, -, -, hwd, hsa, hsd, hwa, hcomp⟩
                    simp only [secPend] at hpe; rw [hpend_j₀] at hpe; cases hpe
                    rcases hcomp with ⟨-, hafter, hasgn, hlk⟩ | ⟨-, -, -, -, -, -, hc, -⟩
                    · subst hafter; exact ⟨hst, hwst, hasgn, hlk, hwd, hsa, hsd, hwa⟩
                    · cases hc
                  · rcases h3 with ⟨-, -, -, -, -, hpe, -⟩
                    simp only [secPend] at hpe; rw [hpend_j₀] at hpe; cases hpe
                  · rcases h4 with ⟨-, -, hpe, -⟩
                    simp only [secPend] at hpe; rw [hpend_j₀] at hpe; cases hpe
                rcases hj₀_idle with ⟨hst_j₀, hwst_j₀, hasgn_j₀, hlk_j₀, hwd_j₀, hsa_j₀, hsd_j₀, hwa_j₀⟩
                exact Nonempty.intro
                  { secSt := .sending M (e :: out) lk (Function.update pend j₀ none) nextJ j₀
                      ⟨encRepBits D (.tryPort e.1 e.2 (M.path e.1) (M.back e.1)), false⟩
                    wst := hinv.wst
                    emb := hinv.emb
                    assigned := Function.update hinv.assigned j₀ (some e)
                    reported := hinv.reported
                    hsec_st := hsec_st'
                    hwrk_st := hstep_wrk_st
                    hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
                    hsec_stat := Or.inl ⟨by rw [hbd0']; exact hgetO_keep, hstat0'⟩
                    hbd_lt := hstep_bd_lt
                    hsec_off := hstep_sec_off
                    hwrk_ch_off := hstep_ch_off
                    hwrk_tok_card := hstep_tok
                    hwrk_lab_zero := hstep_lab
                    hwrk_p2 := hstep_p2
                    hmap := hmapM
                    hout_nodup := List.nodup_cons.mpr ⟨he_not_out, by simpa [secOut, hsst] using hinv.hout_nodup⟩
                    hout_valid := fun e' he' => by
                      rcases List.mem_cons.mp he' with rfl | hmem
                      · exact he_valid
                      · have hv := hinv.hout_valid e' (by simpa [secOut, hsst] using hmem)
                        simp only [secMap, hsst] at hv; exact hv
                    hrep_sub := fun e' hr => by
                      have hsub := hinv.hrep_sub e' hr; simp only [secMap, secOut, hsst] at hsub
                      exact ⟨List.mem_cons_of_mem e hsub.1, hsub.2⟩
                    hasgn_in := fun j e' hj => by
                      by_cases hjj : j = j₀
                      · subst hjj; rw [Function.update_self] at hj; cases hj
                        exact ⟨List.mem_cons_self, he_not_rep⟩
                      · rw [Function.update_of_ne hjj] at hj
                        have hin := hinv.hasgn_in j e' hj; simp only [secOut, hsst] at hin
                        exact ⟨List.mem_cons_of_mem e hin.1, hin.2⟩
                    hout_cov := fun e' he' => by
                      rcases List.mem_cons.mp he' with rfl | hmem
                      · exact Or.inr ⟨j₀, by simp⟩
                      · have hcv := hinv.hout_cov e' (by simpa [secOut, hsst] using hmem)
                        rcases hcv with hr | ⟨j, hj⟩
                        · exact Or.inl hr
                        · have hne : j ≠ j₀ := fun heq => by subst heq; rw [hasgn_j₀] at hj; cases hj
                          exact Or.inr ⟨j, by rw [Function.update_of_ne hne]; exact hj⟩
                    hasgn_inj := fun j₁ j₂ e' h1 h2 => by
                      by_cases hj1 : j₁ = j₀ <;> by_cases hj2 : j₂ = j₀
                      · rw [hj1, hj2]
                      · subst hj1; rw [Function.update_self] at h1; cases h1
                        rw [Function.update_of_ne hj2] at h2
                        exact absurd (by simpa [secOut, hsst] using (hinv.hasgn_in j₂ e h2).1) he_not_out
                      · subst hj2; rw [Function.update_self] at h2; cases h2
                        rw [Function.update_of_ne hj1] at h1
                        exact absurd (by simpa [secOut, hsst] using (hinv.hasgn_in j₁ e h1).1) he_not_out
                      · rw [Function.update_of_ne hj1] at h1; rw [Function.update_of_ne hj2] at h2
                        exact hinv.hasgn_inj j₁ j₂ e' h1 h2
                    hwalk := fun j => by
                      have hw := hinv.hwalk j; rw [hsst] at hw
                      by_cases hj : j = j₀
                      · subst hj
                        have hw' := wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                          (fun x => by rw [hstep_wrk_bd x j]) hw
                        unfold WrkWalkInv at hw' ⊢
                        rw [hstep_wrk_stat, hst_j₀] at hw' ⊢
                        rw [hwst_j₀] at hw' ⊢
                        exact hw'
                      · rw [Function.update_of_ne hj]
                        exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                          (fun x => by rw [hstep_wrk_bd x j]) hw
                    hhs := fun _ j => by
                      by_cases hj : j = j₀
                      · subst hj
                        refine ⟨hhj₀.1, Or.inr (Or.inr (Or.inl ⟨by rw [hstep_wrk_stat]; exact hst_j₀,
                          .tryPort e.1 e.2 (M.path e.1) (M.back e.1), .wantTry, .recving [] false, hwst_j₀,
                          by simp [secPend], rfl, by rw [hstep_wrk_bd]; exact hwd_j₀,
                          by rw [hbd0', hgetA_keep]; exact hsa_j₀, ?_, ?_⟩))⟩
                        · rw [hbd0', hgetD_keep, hstep_wrk_bd, hsd_j₀, hwa_j₀]
                          simpa [secSndOf] using HsPhase.idleRcv (bs := encRepBits D (.tryPort e.1 e.2 (M.path e.1) (M.back e.1)))
                        · refine Or.inl ⟨e.1, e.2, M.path e.1, M.back e.1, rfl, rfl,
                            by rw [Function.update_self], hlk_j₀, ?_⟩
                          have hpv := path_valid hmapM he_valid.1
                          have hbv := back_valid hmapM he_valid.1
                          exact ⟨he_valid.1, he_valid.2, hpv.2, hbv.2, hpv.1, hbv.1⟩
                      · rw [Function.update_of_ne hj]
                        have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                        exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                          (by rw [hbd0']; exact hgetA_keep j) (by rw [hbd0']; exact hgetD_keep j)
                          rfl (by simp [secSndOf, Ne.symm hj]) (by simp [secPend, Function.update_of_ne hj])
                          (Or.inl ⟨rfl, rfl, rfl⟩)
                    hcredit := by
                      have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr
                      change p1MovesBefore (net G) b h n σ (t + 1) +
                        ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ)
                          (hinv.wst j) (Function.update hinv.assigned j₀ (some e) j).isSome ≤
                        6 * n * (e :: out).length
                      rw [hp1_eq]; simp only [hstep_wrk_stat, List.length_cons]
                      have hsum_diff :
                          ∑ j : Fin (d + 1), effCredit n (c.status j.succ) (hinv.wst j)
                              (Function.update hinv.assigned j₀ (some e) j).isSome =
                          (∑ j : Fin (d + 1), effCredit n (c.status j.succ) (hinv.wst j)
                              (hinv.assigned j).isSome) + 6 * n := by
                        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                            ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
                        have hrest :
                            ∑ j ∈ Finset.univ.erase j₀, effCredit n (c.status j.succ) (hinv.wst j)
                                (Function.update hinv.assigned j₀ (some e) j).isSome =
                            ∑ j ∈ Finset.univ.erase j₀, effCredit n (c.status j.succ) (hinv.wst j)
                                (hinv.assigned j).isSome := by
                          refine Finset.sum_congr rfl fun j hj => ?_
                          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                        rw [hrest, Function.update_self, hst_j₀, hwst_j₀, hasgn_j₀]
                        simp only [effCredit, wrkCredit, Option.isSome_some, Option.isSome_none,
                          ↓reduceIte, Bool.false_eq_true]
                        omega
                      rw [hsum_diff]
                      rw [Nat.mul_add, Nat.mul_one]
                      change p1MovesBefore (net G) b h n σ t +
                        ∑ j : Fin (d + 1), effCredit n (c.status j.succ) (hinv.wst j)
                          (hinv.assigned j).isSome ≤ 6 * n * out.length at hcr
                      clear * - hcr; omega }
    | recving M out lk pend j₀ rcv =>
      have hmapM : MapCorrect G h b M hinv.emb := by simpa [secMap, hsst] using hinv.hmap
      have hhj₀ := hhs0 j₀; rw [hsst] at hhj₀
      have hj₀_case1 : c.status j₀.succ = .here ∧ ∃ req after sndOpt,
          ((∃ snd, hinv.wst j₀ = .sendReq snd after ∧ sndOpt = some snd) ∨
           (hinv.wst j₀ = .recvRep (.recving [] false) after ∧ sndOpt = none ∧
            rcv = .closing (encReqBits D req))) ∧
          HsPhase (encReqBits D req) (getWDat (c.board h j₀.succ)) (getSAck (c.board h 0) j₀)
            sndOpt (some rcv) ∧
          getSDat (c.board h 0) j₀ = 0 ∧ getWAck (c.board h j₀.succ) = 0 ∧
          pend j₀ = none ∧ ReqCompat G b M hinv.emb lk j₀ (hinv.assigned j₀) req after := by
        rcases hhj₀.2 with h1 | h2 | h3 | h4
        · rcases h1 with ⟨hst, req, after, sndOpt, hopt, hph, hsd, hwa, -, hpe, hrc⟩
          simp only [secRcvOf, ↓reduceIte, secPend, secLock] at hopt hph hpe hrc
          refine ⟨hst, req, after, sndOpt, ?_, hph, hsd, hwa, hpe, hrc⟩
          rcases hopt with hopt1 | ⟨hw1, hw2, hw3⟩
          · exact Or.inl hopt1
          · cases hw3; exact Or.inr ⟨hw1, hw2, rfl⟩
        · simp [secRcvOf] at h2
        · simp [secRcvOf] at h3
        · simp [secRcvOf] at h4
      rcases hj₀_case1 with ⟨hst_j₀, req, after, sndOpt, hopt, hph, hsd_j₀, hwa_j₀, hpe_j₀, hrc_j₀⟩
      have hstep_hs := hsPhase_rcv_step hph
      rcases hrc_step : rcvStep rcv (getWDat (c.board h j₀.succ)) with ⟨a', res⟩
      rw [hrc_step] at hstep_hs
      have ha'_lt : a' < 3 := by have := rcvStep_lt rcv (getWDat (c.board h j₀.succ)); rw [hrc_step] at this; exact this
      have ha'_all : ∀ i : Fin (d + 1), Function.update (fun i => getSAck (c.board h 0) i) j₀ a' i < 3 := by
        intro i; by_cases hi : i = j₀
        · subst hi; rw [Function.update_self]; exact ha'_lt
        · rw [Function.update_of_ne hi]; exact hcurA i
      have hbd0' : (run (net G) b h P σ (t + 1)).board h 0 =
          packSec (d := d) false (Function.update (fun i => getSAck (c.board h 0) i) j₀ a')
            (fun i => getSDat (c.board h 0) i % 7) := by
        rw [hbd0_eq, hsst]; dsimp only [secAct, viewOf]; rw [hsec_pos_eq, hrc_step]
        cases res with
        | inl _ => simp
        | inr bs => cases hdec : decReqBits D bs <;> simp [hdec]
      have hgetO' : getOver ((run (net G) b h P σ (t + 1)).board h 0) = false := by
        rw [hbd0']; exact getOver_packSec (d := d) _ _ _
      have hgetA' : ∀ j, getSAck ((run (net G) b h P σ (t + 1)).board h 0) j =
          Function.update (fun i => getSAck (c.board h 0) i) j₀ a' j := fun j => by
        rw [hbd0']; exact getSAck_packSec _ _ _ ha'_all hcurD j
      have hgetD' : ∀ j, getSDat ((run (net G) b h P σ (t + 1)).board h 0) j = getSDat (c.board h 0) j := fun j => by
        rw [hbd0', getSDat_packSec _ _ _ ha'_all hcurD j, hgetSDat_mod j]
      cases res with
      | inl rcv' =>
        have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 = .sec (.recving M out lk pend j₀ rcv') := by
          rw [hst0_eq, hsst]; simp [ secAct, viewOf, hsec_pos_eq, hrc_step]
        have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .here := by
          rw [hstat0_eq, hsst]; simp [ secAct, viewOf, hsec_pos_eq, hrc_step, afterAct]
        exact Nonempty.intro
          { secSt := .recving M out lk pend j₀ rcv'
            wst := hinv.wst
            emb := hinv.emb
            assigned := hinv.assigned
            reported := hinv.reported
            hsec_st := hsec_st'
            hwrk_st := hstep_wrk_st
            hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
            hsec_stat := Or.inl ⟨hgetO', hstat0'⟩
            hbd_lt := hstep_bd_lt
            hsec_off := hstep_sec_off
            hwrk_ch_off := hstep_ch_off
            hwrk_tok_card := hstep_tok
            hwrk_lab_zero := hstep_lab
            hwrk_p2 := hstep_p2
            hmap := hmapM
            hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
            hout_valid := by simpa [secMap, secOut, hsst] using hinv.hout_valid
            hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
            hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
            hout_cov := by simpa [secOut, hsst] using hinv.hout_cov
            hasgn_inj := hinv.hasgn_inj
            hwalk := fun j => by
              have hw := hinv.hwalk j; rw [hsst] at hw
              exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                (fun x => by rw [hstep_wrk_bd x j]) hw
            hhs := fun _ j => by
              by_cases hj : j = j₀
              · subst hj
                refine ⟨hhj₀.1, Or.inl ⟨by rw [hstep_wrk_stat]; exact hst_j₀, req, after, sndOpt, ?_, ?_,
                  by rw [hgetD']; exact hsd_j₀, by rw [hstep_wrk_bd]; exact hwa_j₀, rfl, hpe_j₀, hrc_j₀⟩⟩
                · rcases hopt with hopt1 | ⟨hw1, hw2, hrcl⟩
                  · exact Or.inl hopt1
                  · subst hw2; subst hrcl
                    have hwd0 : getWDat (c.board h j.succ) = 0 := hsPhase_none_dat hph
                    simp [rcvStep, hwd0] at hrc_step
                · rw [hstep_wrk_bd, hgetA', Function.update_self]; simpa [secRcvOf] using hstep_hs
              · have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                  (by rw [hgetA', Function.update_of_ne hj]) (hgetD' j)
                  (by simp [secRcvOf, Ne.symm hj]) rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
            hcredit := by
              have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr; change p1MovesBefore (net G) b h n σ (t + 1) + ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * out.length; rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }
      | inr bs =>
        rcases hstep_hs with ⟨ha'0, hwdat_j₀, hsnd_none, hbs_eq⟩
        subst ha'0; subst hbs_eq; rw [hsnd_none] at hopt hph
        have hdec : decReqBits D (encReqBits D req) = req := decReqBits_encReqBits D req
        have hwst_j₀ : hinv.wst j₀ = .recvRep (.recving [] false) after := by
          rcases hopt with ⟨snd, -, hc⟩ | ⟨hw1, -, -⟩
          · exact absurd hc (by simp)
          · exact hw1
        have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .here := by
          rw [hstat0_eq, hsst]; simp only [secAct, viewOf, hsec_pos_eq, hrc_step, hdec]
          cases req <;> rfl
        rcases hrc_j₀ with ⟨rfl, rfl, hasgn_none, hlk_ne⟩ | ⟨u, p, q, dg, pa, ba, rfl, rfl, hasgn_some, hlk_ne⟩ |
            ⟨u, p, q, dg, fd, rfl, rfl, hasgn_some, hlk_eq, hresv⟩
        · -- `req = .idle`: move `j₀` to `pend j₀ = some .idle`
          have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 =
              .sec (.main M out lk (Function.update pend j₀ (some .idle)) (nextRR j₀)) := by
            rw [hst0_eq, hsst]; simp [ secAct, viewOf, hsec_pos_eq, hrc_step, hdec]
          exact Nonempty.intro
            { secSt := .main M out lk (Function.update pend j₀ (some .idle)) (nextRR j₀)
              wst := hinv.wst
              emb := hinv.emb
              assigned := hinv.assigned
              reported := hinv.reported
              hsec_st := hsec_st'
              hwrk_st := hstep_wrk_st
              hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
              hsec_stat := Or.inl ⟨hgetO', hstat0'⟩
              hbd_lt := hstep_bd_lt
              hsec_off := hstep_sec_off
              hwrk_ch_off := hstep_ch_off
              hwrk_tok_card := hstep_tok
              hwrk_lab_zero := hstep_lab
              hwrk_p2 := hstep_p2
              hmap := hmapM
              hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
              hout_valid := by simpa [secMap, secOut, hsst] using hinv.hout_valid
              hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
              hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
              hout_cov := by simpa [secOut, hsst] using hinv.hout_cov
              hasgn_inj := hinv.hasgn_inj
              hwalk := fun j => by
                have hw := hinv.hwalk j; rw [hsst] at hw
                exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                  (fun x => by rw [hstep_wrk_bd x j]) hw
              hhs := fun _ j => by
                by_cases hj : j = j₀
                · subst hj
                  refine ⟨hhj₀.1, Or.inr (Or.inl ⟨by rw [hstep_wrk_stat]; exact hst_j₀,
                    .idle, .wantTry, hwst_j₀, by simp [secPend], rfl, rfl,
                    by rw [hstep_wrk_bd]; exact hwdat_j₀, by rw [hgetA', Function.update_self],
                    by rw [hgetD']; exact hsd_j₀, by rw [hstep_wrk_bd]; exact hwa_j₀,
                    Or.inl ⟨rfl, rfl, hasgn_none, hlk_ne⟩⟩)⟩
                · have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                  exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                    (by rw [hgetA', Function.update_of_ne hj]) (hgetD' j)
                    (by simp [secRcvOf, Ne.symm hj]) rfl (by simp [secPend, Function.update_of_ne hj])
                    (Or.inl ⟨rfl, rfl, rfl⟩)
              hcredit := by
                have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr; change p1MovesBefore (net G) b h n σ (t + 1) + ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * out.length; rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }

        · -- `req = .lock`: move `j₀` to `pend j₀ = some .lock`
          have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 =
              .sec (.main M out lk (Function.update pend j₀ (some .lock)) (nextRR j₀)) := by
            rw [hst0_eq, hsst]; simp [ secAct, viewOf, hsec_pos_eq, hrc_step, hdec]
          exact Nonempty.intro
            { secSt := .main M out lk (Function.update pend j₀ (some .lock)) (nextRR j₀)
              wst := hinv.wst
              emb := hinv.emb
              assigned := hinv.assigned
              reported := hinv.reported
              hsec_st := hsec_st'
              hwrk_st := hstep_wrk_st
              hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
              hsec_stat := Or.inl ⟨hgetO', hstat0'⟩
              hbd_lt := hstep_bd_lt
              hsec_off := hstep_sec_off
              hwrk_ch_off := hstep_ch_off
              hwrk_tok_card := hstep_tok
              hwrk_lab_zero := hstep_lab
              hwrk_p2 := hstep_p2
              hmap := hmapM
              hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
              hout_valid := by simpa [secMap, secOut, hsst] using hinv.hout_valid
              hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
              hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
              hout_cov := by simpa [secOut, hsst] using hinv.hout_cov
              hasgn_inj := hinv.hasgn_inj
              hwalk := fun j => by
                have hw := hinv.hwalk j; rw [hsst] at hw
                exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                  (fun x => by rw [hstep_wrk_bd x j]) hw
              hhs := fun _ j => by
                by_cases hj : j = j₀
                · subst hj
                  refine ⟨hhj₀.1, Or.inr (Or.inl ⟨by rw [hstep_wrk_stat]; exact hst_j₀,
                    .lock, .wantLock u p q dg pa ba, hwst_j₀, by simp [secPend], rfl, rfl,
                    by rw [hstep_wrk_bd]; exact hwdat_j₀, by rw [hgetA', Function.update_self],
                    by rw [hgetD']; exact hsd_j₀, by rw [hstep_wrk_bd]; exact hwa_j₀,
                    Or.inr ⟨u, p, q, dg, pa, ba, rfl, rfl, hasgn_some, hlk_ne⟩⟩)⟩
                · have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                  exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                    (by rw [hgetA', Function.update_of_ne hj]) (hgetD' j)
                    (by simp [secRcvOf, Ne.symm hj]) rfl (by simp [secPend, Function.update_of_ne hj])
                    (Or.inl ⟨rfl, rfl, rfl⟩)
              hcredit := by
                have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr; change p1MovesBefore (net G) b h n σ (t + 1) + ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * out.length; rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }

        · -- `req = .res u p q dg fd`: update `M → M'`, release lock, insert `(u, p)` into `reported`, send `.ack`!
          rcases hresv with ⟨hu, hp, hnb, hq, hdg, hfd_some, hfd_none⟩
          let M' : GMap D := if M.isRes u p then M
            else match (generalizing := false) fd with | some vIdx => M.link u p vIdx q | none => (M.add u p dg q).1
          let emb' : ℕ → V := if M.isRes u p then hinv.emb
            else match (generalizing := false) fd with
              | some _ => hinv.emb
              | none => fun k => if k = M.sz then G.nbr (hinv.emb u) p else hinv.emb k
          have hM'_prop : MapCorrect G h b M' emb' ∧ M.sz ≤ M'.sz ∧
              (∀ w < M.sz, emb' w = hinv.emb w) ∧ M'.isRes u p = true ∧
              (∀ u' p', M.isRes u' p' = true → M'.isRes u' p' = true) := by
            by_cases hres : M.isRes u p = true
            · have hM' : M' = M := ite_eq_left hres
              have hemb' : emb' = hinv.emb := ite_eq_left hres
              rw [hM', hemb']
              exact ⟨hmapM, le_refl _, fun _ _ => rfl, hres, fun _ _ h => h⟩
            · have hresf : M.isRes u p = false := Bool.eq_false_iff.mpr hres
              cases hfd : fd with
              | some vIdx =>
                have hM' : M' = M.link u p vIdx q := by dsimp only [M']; rw [ite_eq_right hres]; simp [hfd]
                have hemb' : emb' = hinv.emb := by dsimp only [emb']; rw [ite_eq_right hres]; simp [hfd]
                rw [hM', hemb']
                obtain ⟨hv, hev⟩ := hfd_some vIdx hfd
                exact ⟨mapCorrect_link hmapM hu hv hp hev.symm hq.symm, le_refl _,
                  fun _ _ => rfl, isRes_link_self M u p vIdx q,
                  fun u' p' h => isRes_link_mono M u p vIdx q u' p' h⟩
              | none =>
                have hM' : M' = (M.add u p dg q).1 := by dsimp only [M']; rw [ite_eq_right hres]; simp [hfd]
                have hemb' : emb' = fun k => if k = M.sz then G.nbr (hinv.emb u) p else hinv.emb k := by
                  dsimp only [emb']; rw [ite_eq_right hres]; simp [hfd]
                rw [hM', hemb']
                have hnew := hfd_none hfd
                have hmc : MapCorrect G h b (M.add u p dg q).1
                    (fun k => if k = M.sz then G.nbr (hinv.emb u) p else hinv.emb k) := by
                  rw [hdg]; exact mapCorrect_add hmapM hu hp hnb hnew hq.symm
                exact ⟨hmc, by simp [GMap.add, GMap.sz],
                  fun w hw => ite_eq_right (Nat.ne_of_lt hw), isRes_add_self M u p dg q,
                  fun u' p' h => isRes_add_mono M u p dg q u' p' h⟩
          rcases hM'_prop with ⟨hmap', hsz_le, hemb_ag, hres_self, hres_mono⟩
          have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 =
              .sec (.sending M' out none pend (nextRR j₀) j₀ ⟨encRepBits D .ack, false⟩) := by
            rw [hst0_eq, hsst]; simp only [secAct, viewOf, hsec_pos_eq, hrc_step, hdec]; rfl
          have hup_in_out : (u, p) ∈ out := by
            simpa [secOut, hsst] using (hinv.hasgn_in j₀ (u, p) hasgn_some).1
          exact Nonempty.intro
            { secSt := .sending M' out none pend (nextRR j₀) j₀ ⟨encRepBits D .ack, false⟩
              wst := hinv.wst
              emb := emb'
              assigned := Function.update hinv.assigned j₀ none
              reported := insert (u, p) hinv.reported
              hsec_st := hsec_st'
              hwrk_st := hstep_wrk_st
              hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
              hsec_stat := Or.inl ⟨hgetO', hstat0'⟩
              hbd_lt := hstep_bd_lt
              hsec_off := hstep_sec_off
              hwrk_ch_off := hstep_ch_off
              hwrk_tok_card := hstep_tok
              hwrk_lab_zero := hstep_lab
              hwrk_p2 := hstep_p2
              hmap := hmap'
              hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
              hout_valid := fun e' he' => by
                have hv := hinv.hout_valid e' (by simpa [secOut, hsst] using he')
                simp only [secMap, hsst] at hv
                exact ⟨lt_of_lt_of_le hv.1 hsz_le, by rw [hemb_ag e'.1 hv.1]; exact hv.2⟩
              hrep_sub := fun e' he' => by
                rcases Finset.mem_insert.mp he' with rfl | hmem
                · exact ⟨hup_in_out, hres_self⟩
                · have hsub := hinv.hrep_sub e' hmem
                  simp only [secMap, secOut, hsst] at hsub
                  exact ⟨hsub.1, hres_mono e'.1 e'.2 hsub.2⟩
              hasgn_in := fun j e' hj => by
                by_cases hjj : j = j₀
                · subst hjj; rw [Function.update_self] at hj; cases hj
                · rw [Function.update_of_ne hjj] at hj
                  have hin := hinv.hasgn_in j e' hj
                  simp only [secOut, hsst] at hin
                  refine ⟨hin.1, fun hmem => ?_⟩
                  rcases Finset.mem_insert.mp hmem with rfl | hmem'
                  · exact hjj (hinv.hasgn_inj j j₀ (u, p) hj hasgn_some)
                  · exact hin.2 hmem'
              hout_cov := fun e' he' => by
                have hcv := hinv.hout_cov e' (by simpa [secOut, hsst] using he')
                rcases hcv with hr | ⟨j, hj⟩
                · exact Or.inl (Finset.mem_insert_of_mem hr)
                · by_cases hjj : j = j₀
                  · subst hjj; rw [hasgn_some] at hj; cases hj
                    exact Or.inl (Finset.mem_insert_self _ _)
                  · exact Or.inr ⟨j, by rw [Function.update_of_ne hjj]; exact hj⟩
              hasgn_inj := fun j₁ j₂ e' h1 h2 => by
                by_cases hj1 : j₁ = j₀
                · subst hj1; rw [Function.update_self] at h1; cases h1
                · by_cases hj2 : j₂ = j₀
                  · subst hj2; rw [Function.update_self] at h2; cases h2
                  · rw [Function.update_of_ne hj1] at h1; rw [Function.update_of_ne hj2] at h2
                    exact hinv.hasgn_inj j₁ j₂ e' h1 h2
              hwalk := fun j => by
                have hw := hinv.hwalk j; rw [hsst] at hw
                by_cases hj : j = j₀
                · subst hj
                  have hw' := wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                    (fun x => by rw [hstep_wrk_bd x j]) hw
                  unfold WrkWalkInv at hw' ⊢
                  rw [hstep_wrk_stat, hst_j₀] at hw' ⊢
                  unfold WrkWalkInvHere at hw' ⊢
                  rw [hwst_j₀] at hw' ⊢
                  exact hw'
                · rw [Function.update_of_ne hj]
                  have hw' := wrkWalkInv_mono_map (j := j) hsz_le hemb_ag
                    (lk := lk) (lk' := none) (by rw [hlk_eq]; simp [Ne.symm hj]) (by simp) (by simpa [secMap, secLock] using hw)
                  exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                    (fun x => by rw [hstep_wrk_bd x j]) hw'
              hhs := fun _ j => by
                by_cases hj : j = j₀
                · subst hj
                  refine ⟨hhj₀.1, Or.inr (Or.inr (Or.inl ⟨by rw [hstep_wrk_stat]; exact hst_j₀,
                    .ack, .wantAck, .recving [] false, hwst_j₀,
                    hpe_j₀, rfl, by rw [hstep_wrk_bd]; exact hwdat_j₀,
                    by rw [hgetA', Function.update_self], ?_,
                    Or.inr (Or.inr ⟨rfl, rfl, by rw [Function.update_self], by simp [secLock]⟩)⟩))⟩
                  rw [hgetD', hstep_wrk_bd, hsd_j₀, hwa_j₀]
                  simpa [secSndOf] using HsPhase.idleRcv (bs := encRepBits D .ack)
                · rw [Function.update_of_ne hj]
                  have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                  exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                    (by rw [hgetA', Function.update_of_ne hj]) (hgetD' j)
                    (by simp [secRcvOf, Ne.symm hj]) (by simp [secSndOf, Ne.symm hj]) rfl
                    (Or.inr ⟨hsz_le, hemb_ag, by simp [secLock, hlk_eq, Ne.symm hj], by simp [secLock]⟩)
              hcredit := by
                have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr
                change p1MovesBefore (net G) b h n σ (t + 1) +
                  ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ)
                    (hinv.wst j) (Function.update hinv.assigned j₀ none j).isSome ≤ 6 * n * out.length
                rw [hp1_eq]; simp only [hstep_wrk_stat]
                have hsum_eq :
                    ∑ j : Fin (d + 1), effCredit n (c.status j.succ) (hinv.wst j)
                        (Function.update hinv.assigned j₀ none j).isSome =
                    ∑ j : Fin (d + 1), effCredit n (c.status j.succ) (hinv.wst j)
                        (hinv.assigned j).isSome := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases hj : j = j₀
                  · subst hj; simp [hwst_j₀, hst_j₀, effCredit, wrkCredit]
                  · rw [Function.update_of_ne hj]
                rw [hsum_eq]; exact hcr }
    | sending M out lk pend nextJ j₀ snd =>
      have hmapM : MapCorrect G h b M hinv.emb := by simpa [secMap, hsst] using hinv.hmap
      have hhj₀ := hhs0 j₀; rw [hsst] at hhj₀
      have hj₀_case3 : c.status j₀.succ = .here ∧ ∃ rep after rcv,
          hinv.wst j₀ = .recvRep rcv after ∧ pend j₀ = none ∧
          getWDat (c.board h j₀.succ) = 0 ∧ getSAck (c.board h 0) j₀ = 0 ∧
          HsPhase (encRepBits D rep) (getSDat (c.board h 0) j₀) (getWAck (c.board h j₀.succ))
            (some snd) (some rcv) ∧
          RepCompat G h b M hinv.emb n lk j₀ (hinv.assigned j₀) rep after := by
        rcases hhj₀.2 with h1 | h2 | h3 | h4
        · simp [secSndOf] at h1
        · simp [secSndOf] at h2
        · rcases h3 with ⟨hst, rep, after, rcv, hwst, hpe, -, hwd, hsa, hph, hcomp⟩
          simp only [secSndOf, ↓reduceIte, secPend, secLock] at hpe hph hcomp
          exact ⟨hst, rep, after, rcv, hwst, hpe, hwd, hsa, hph, hcomp⟩
        · simp [secSndOf] at h4
      rcases hj₀_case3 with ⟨hst_j₀, rep, after, rcv, hwst_j₀, hpe_j₀, hwd_j₀, hsa_j₀, hph, hcomp⟩
      have hstep_hs := hsPhase_snd_step hph
      rcases hsn_step : sndStep snd (getWAck (c.board h j₀.succ)) with ⟨s', res⟩
      rw [hsn_step] at hstep_hs
      have hs'_lt : s' < 7 := by have := sndStep_lt snd (getWAck (c.board h j₀.succ)); rw [hsn_step] at this; exact this
      have hd'_all : ∀ i : Fin (d + 1), Function.update (fun i => getSDat (c.board h 0) i % 7) j₀ s' i < 7 := by
        intro i; by_cases hi : i = j₀
        · subst hi; rw [Function.update_self]; exact hs'_lt
        · rw [Function.update_of_ne hi]; exact hcurD i
      have hbd0' : (run (net G) b h P σ (t + 1)).board h 0 =
          packSec (d := d) false (fun i => getSAck (c.board h 0) i)
            (Function.update (fun i => getSDat (c.board h 0) i % 7) j₀ s') := by
        rw [hbd0_eq, hsst]; simp [secAct, viewOf, hsec_pos_eq, hsn_step]
        cases res <;> simp
      have hgetO' : getOver ((run (net G) b h P σ (t + 1)).board h 0) = false := by
        rw [hbd0']; exact getOver_packSec (d := d) _ _ _
      have hgetA' : ∀ j, getSAck ((run (net G) b h P σ (t + 1)).board h 0) j = getSAck (c.board h 0) j := fun j => by
        rw [hbd0']; exact getSAck_packSec _ _ _ hcurA hd'_all j
      have hgetD' : ∀ j, getSDat ((run (net G) b h P σ (t + 1)).board h 0) j =
          Function.update (fun i => getSDat (c.board h 0) i) j₀ s' j := fun j => by
        rw [hbd0', getSDat_packSec _ _ _ hcurA hd'_all j]
        by_cases hj : j = j₀
        · subst hj; simp
        · rw [Function.update_of_ne hj, Function.update_of_ne hj, hgetSDat_mod j]
      cases res with
      | inl snd' =>
        have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 =
            .sec (.sending M out lk pend nextJ j₀ snd') := by
          rw [hst0_eq, hsst]; simp [ secAct, viewOf, hsec_pos_eq, hsn_step]
        have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .here := by
          rw [hstat0_eq, hsst]; simp [ secAct, viewOf, hsec_pos_eq, hsn_step, afterAct]
        exact Nonempty.intro
          { secSt := .sending M out lk pend nextJ j₀ snd'
            wst := hinv.wst
            emb := hinv.emb
            assigned := hinv.assigned
            reported := hinv.reported
            hsec_st := hsec_st'
            hwrk_st := hstep_wrk_st
            hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
            hsec_stat := Or.inl ⟨hgetO', hstat0'⟩
            hbd_lt := hstep_bd_lt
            hsec_off := hstep_sec_off
            hwrk_ch_off := hstep_ch_off
            hwrk_tok_card := hstep_tok
            hwrk_lab_zero := hstep_lab
            hwrk_p2 := hstep_p2
            hmap := hmapM
            hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
            hout_valid := by simpa [secMap, secOut, hsst] using hinv.hout_valid
            hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
            hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
            hout_cov := by simpa [secOut, hsst] using hinv.hout_cov
            hasgn_inj := hinv.hasgn_inj
            hwalk := fun j => by
              have hw := hinv.hwalk j; rw [hsst] at hw
              exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                (fun x => by rw [hstep_wrk_bd x j]) hw
            hhs := fun _ j => by
              by_cases hj : j = j₀
              · subst hj
                refine ⟨hhj₀.1, Or.inr (Or.inr (Or.inl ⟨by rw [hstep_wrk_stat]; exact hst_j₀,
                  rep, after, rcv, hwst_j₀, hpe_j₀, rfl, by rw [hstep_wrk_bd]; exact hwd_j₀,
                  by rw [hgetA']; exact hsa_j₀, ?_, hcomp⟩))⟩
                rw [hgetD', Function.update_self, hstep_wrk_bd]; simpa [secSndOf] using hstep_hs
              · have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                  (hgetA' j) (by rw [hgetD', Function.update_of_ne hj])
                  rfl (by simp [secSndOf, Ne.symm hj]) rfl (Or.inl ⟨rfl, rfl, rfl⟩)
            hcredit := by
              have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr; change p1MovesBefore (net G) b h n σ (t + 1) + ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * out.length; rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }
      | inr u0 =>
        rcases hstep_hs with ⟨hs'0, hph'⟩
        subst hs'0
        have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 = .sec (.main M out lk pend nextJ) := by
          rw [hst0_eq, hsst]; simp [ secAct, viewOf, hsec_pos_eq, hsn_step]
        have hstat0' : (run (net G) b h P σ (t + 1)).status 0 = .here := by
          rw [hstat0_eq, hsst]; simp [ secAct, viewOf, hsec_pos_eq, hsn_step, afterAct]
        exact Nonempty.intro
          { secSt := .main M out lk pend nextJ
            wst := hinv.wst
            emb := hinv.emb
            assigned := hinv.assigned
            reported := hinv.reported
            hsec_st := hsec_st'
            hwrk_st := hstep_wrk_st
            hsec_pos := by rw [hstep_pos]; exact hsec_pos_eq
            hsec_stat := Or.inl ⟨hgetO', hstat0'⟩
            hbd_lt := hstep_bd_lt
            hsec_off := hstep_sec_off
            hwrk_ch_off := hstep_ch_off
            hwrk_tok_card := hstep_tok
            hwrk_lab_zero := hstep_lab
            hwrk_p2 := hstep_p2
            hmap := hmapM
            hout_nodup := by simpa [secOut, hsst] using hinv.hout_nodup
            hout_valid := by simpa [secMap, secOut, hsst] using hinv.hout_valid
            hrep_sub := by simpa [secMap, secOut, hsst] using hinv.hrep_sub
            hasgn_in := by simpa [secOut, hsst] using hinv.hasgn_in
            hout_cov := by simpa [secOut, hsst] using hinv.hout_cov
            hasgn_inj := hinv.hasgn_inj
            hwalk := fun j => by
              have hw := hinv.hwalk j; rw [hsst] at hw
              exact wrkWalkInv_board_congr (hstep_wrk_stat j) (by rw [hstep_pos]) (by rw [hstep_ent])
                (fun x => by rw [hstep_wrk_bd x j]) hw
            hhs := fun _ j => by
              by_cases hj : j = j₀
              · subst hj
                refine ⟨hhj₀.1, Or.inr (Or.inr (Or.inl ⟨by rw [hstep_wrk_stat]; exact hst_j₀,
                  rep, after, rcv, hwst_j₀, hpe_j₀, rfl, by rw [hstep_wrk_bd]; exact hwd_j₀,
                  by rw [hgetA']; exact hsa_j₀, ?_, hcomp⟩))⟩
                rw [hgetD', Function.update_self, hstep_wrk_bd]; simpa [secSndOf] using hph'
              · have hh := hhs0 j; rw [hsst] at hh; simp only [secMap] at hh
                exact wrkHsInv_mono hh (hstep_wrk_stat j) (by rw [hstep_wrk_bd h j]) (by rw [hstep_wrk_bd h j])
                  (hgetA' j) (by rw [hgetD', Function.update_of_ne hj])
                  rfl (by simp [secSndOf, Ne.symm hj]) rfl (Or.inl ⟨rfl, rfl, rfl⟩)
            hcredit := by
              have hcr := hinv.hcredit; simp only [secOut, hsst] at hcr; change p1MovesBefore (net G) b h n σ (t + 1) + ∑ j : Fin (d + 1), effCredit n ((run (net G) b h P σ (t + 1)).status j.succ) _ _ ≤ 6 * n * out.length; rw [hp1_eq]; simp only [hstep_wrk_stat]; exact hcr }

end TeamProof

end MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs
