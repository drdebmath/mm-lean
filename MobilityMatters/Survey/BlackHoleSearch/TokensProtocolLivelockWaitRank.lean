module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolPortTokenStays

@[expose] public section

/-!
# A port take exits the returning cautious frame

Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013), Lemma 14, p. 43.

| source | Lean name | status |
|---|---|---|
| Lemma 14, p. 43 | `exec_port_take_lowers_rank` | PROVED |
| (helper) a stack without `cs1`/`cs2` frames has rank 1 | `rewaitRank_noC` | PROVED |
| (helper) `exec` on a stack without `cs1`/`cs2` frames takes no port token | `exec_noC_no_port_take` | PROVED |

Proof: by `TokensProtocolPortTokenStays.reachable_inv` the stack below the top frame has no
`cs1`/`cs2` frame. A stack without such frames never yields a port take (`exec_exOK`); a `cs1` on
top yields no operation (`exec_cs1`); so the top frame is `cs2` (rank 2), and `exec_cs2` leaves a
stack without `cs1`/`cs2` frames (rank 1). The rank is read from the memory `exec` returns, before
`decorate` may erase an out-of-range port, so the statement holds whatever `decorate` does later.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolLivelockWaitRank
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation

/-- The returning cautious frame can produce one extra activation if its port take is erased. -/
noncomputable def rewaitRank (s : ℕ) : ℕ :=
  (match (Encodable.decode (α := Mem) s).map (fun m => m.stk.head?) with
   | some (some (.cs2 _ _)) => 1
   | _ => 0) + 1

/-- A memory whose stack has no `cs1`/`cs2` frame has rank 1. -/
theorem rewaitRank_noC (m : Mem) (h : TokensProtocolPortTokenStays.NoC m.stk) :
    rewaitRank (Encodable.encode m) = 1 := by
  unfold rewaitRank
  rw [TokensProtocolPortTokenStays.decode_encode]
  rcases hs : m.stk with _ | ⟨f, t⟩
  · simp [hs]
  · rw [hs] at h
    unfold TokensProtocolPortTokenStays.NoC at h
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases f <;> simp_all [TokensProtocolPortTokenStays.isC]

/-- `exec` on a prepared memory whose stack has no `cs1`/`cs2` frame takes no port token. -/
theorem exec_noC_no_port_take (N Δ : ℕ) (u : NView) (m0 : Mem)
    (hn : TokensProtocolPortTokenStays.NoC m0.stk) {o : Option (Bool × Option ℕ)} {a : GAct}
    {wf : List (Option ℕ)} {m' : Mem} (l : ℕ)
    (h : exec N Δ u 256 (r4auto u (arrive u m0)) = .act o a wf m') :
    o ≠ some (false, some l) := by
  have hE := TokensProtocolPortTokenStays.exec_exOK N Δ u 256 _
    (TokensProtocolPortTokenStays.prep_noC u m0 hn)
  rw [h] at hE
  rcases hE with ⟨_, ho⟩ | ⟨l', ini, rest, ho, -⟩
  · exact ho l
  · rw [ho]; simp

/-- Dobrev et al., Lemma 14, p. 43. In a configuration `c` reachable from `b` under `dobrevProtocol w`, suppose agent `i` has a decodable memory `m0` and its `exec` run (on the prepared memory `r4auto (arrive m0)`) ends in `.act (some (false, some l)) .wait wf m'`, i.e. it takes the token at port `l` and waits with returned memory `m'`. Then the rank `rewaitRank` of the encoded `m'` is strictly smaller than the rank of the agent's current state `c.agents.state i`. The reachability invariant `reachable_inv` shows the stack below the top frame has no `cs1`/`cs2` frame; hence a port take can only come from a top `cs2` frame (rank 2), after which the stack has no such frame (rank 1). -/
theorem exec_port_take_lowers_rank (w : GraphInst) (b : Fin w.n)
    {c : Configuration w (delta w + 1)} (hc : Reachable b (dobrevProtocol w) c)
    (i : Fin (delta w + 1)) {m0 m' : Mem} {l : ℕ} {wf : List (Option ℕ)}
    (hd : Encodable.decode (α := Mem) (c.agents.state i) = some m0)
    (h : exec w.n (delta w) (forget (localView c i)) 256
        (r4auto (forget (localView c i)) (arrive (forget (localView c i)) m0)) =
        .act (some (false, some l)) .wait wf m') :
    rewaitRank (Encodable.encode m') < rewaitRank (c.agents.state i) := by
  have htail := (TokensProtocolPortTokenStays.reachable_inv b hc i m0 hd).1
  rcases hst : m0.stk with _ | ⟨fr, rest⟩
  · exact absurd rfl (exec_noC_no_port_take w.n (delta w) _ m0
      (by rw [hst]; simp [TokensProtocolPortTokenStays.NoC]) l h)
  · rw [hst] at htail
    have hr : TokensProtocolPortTokenStays.NoC rest := htail
    cases hfr : TokensProtocolPortTokenStays.isC fr
    · exact absurd rfl (exec_noC_no_port_take w.n (delta w) _ m0 (by
        rw [hst]; unfold TokensProtocolPortTokenStays.NoC at hr ⊢
        simp only [List.all_cons, Bool.and_eq_true]; exact ⟨by simp [hfr], hr⟩) l h)
    · cases fr <;> simp [TokensProtocolPortTokenStays.isC] at hfr
      case cs1 l1 ini =>
        have hp := TokensProtocolPortTokenStays.prep_top (forget (localView c i)) m0
          (.cs1 l1 ini) rest rfl hst
        rw [TokensProtocolPortTokenStays.exec_cs1 _ _ _ _ l1 ini rest hp] at h
        simp at h
      case cs2 l2 ini =>
        have hp := TokensProtocolPortTokenStays.prep_top (forget (localView c i)) m0
          (.cs2 l2 ini) rest rfl hst
        obtain ⟨m'', hx, hn⟩ :=
          TokensProtocolPortTokenStays.exec_cs2 w.n (delta w) _ _ l2 ini rest hp hr
        rw [hx] at h
        simp only [Res.act.injEq] at h
        obtain ⟨-, -, -, rfl⟩ := h
        rw [rewaitRank_noC m'' hn]
        unfold rewaitRank
        rw [hd]
        simp [hst]

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolLivelockWaitRank
