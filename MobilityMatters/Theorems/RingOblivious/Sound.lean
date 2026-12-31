module

public import MobilityMatters.Theorems.RingOblivious.Check

@[expose] public section

/-!
# What a checked certificate guarantees

`checkTree` checks leaves against *partial* tables. Here we show that a full table that
agrees with the decisions on the path picks a leaf whose certificate passes `certOK` with
the full table, and we unpack what `certOK` says.
-/

namespace MobilityMatters.Theorems.RingOblivious

/-- A full table `T` agrees with a partial table `π`. -/
def Agree (π : PTable) (T : Fin 7 → ℕ) : Prop := ∀ v d, π v = some d → T v = d

/-- The full table as a partial table. -/
def total (T : Fin 7 → ℕ) : PTable := fun v => some (T v)

lemma moveOK_mono {π π' : PTable} (h : ∀ v d, π v = some d → π' v = some d)
    {q : Fin 3 → ℤ} {i : Fin 3} {e : ℤ} (hm : moveOK π q i e = true) : moveOK π' q i e = true := by
  unfold moveOK at *
  split at hm
  · exact absurd hm (by simp)
  · rename_i v _
    split at hm
    · exact absurd hm (by simp)
    · rename_i d hd
      simp only [h v d hd]
      exact hm

lemma stepOK_mono {π π' : PTable} (h : ∀ v d, π v = some d → π' v = some d)
    {p δ δ' : T3 ℤ} {S : T3 Bool} (hs : stepOK π p δ S δ' = true) :
    stepOK π' p δ S δ' = true := by
  unfold stepOK at *
  simp only [Bool.and_eq_true, List.all_eq_true] at *
  refine ⟨hs.1, fun i hi => ?_⟩
  have := hs.2 i hi
  split at this
  · rename_i hS; simp only [hS, ite_true]; exact moveOK_mono h this
  · rename_i hS; simp only [hS]; exact this

lemma certOK_mono {π π' : PTable} (h : ∀ v d, π v = some d → π' v = some d)
    {p : T3 ℤ} {c : Cert} (hc : certOK π p c = true) : certOK π' p c = true := by
  unfold certOK at *
  simp only [Bool.and_eq_true, List.all_eq_true] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  exact ⟨⟨h1, fun k hk => stepOK_mono h (h2 k hk)⟩, h3⟩

lemma agree_upd {π : PTable} {T : Fin 7 → ℕ} (h : Agree π T) (v : Fin 7) (hv : T v = 0 ∨ True)
    (d : ℕ) (hd : T v = d) : Agree (upd π v d) T := by
  intro w e hw
  unfold upd at hw
  split at hw
  · subst_vars; simp_all
  · exact h w e hw

/-- The leaf picked by a full table passes the check with that table. -/
theorem lookup_ok {T : Fin 7 → ℕ} (hT : ∀ v, isSym v = true → T v ≤ 1) (hT2 : ∀ v, T v ≤ 2)
    {p : T3 ℤ} : ∀ (t : Tree) {π : PTable}, Agree π T → checkTree π p t = true →
      certOK (total T) p (lookup T t) = true
  | .leaf c, π, ha, hc => by
    simp only [checkTree, lookup] at *
    exact certOK_mono (fun v d hv => by simp [total, ha v d hv]) hc
  | .node2 v k0 k1, π, ha, hc => by
    simp only [checkTree, lookup, Bool.and_eq_true] at *
    obtain ⟨⟨hs, h0⟩, h1⟩ := hc
    split
    · exact lookup_ok hT hT2 k0 (agree_upd ha v (Or.inr trivial) 0 (by assumption)) h0
    · have := hT v hs
      exact lookup_ok hT hT2 k1 (agree_upd ha v (Or.inr trivial) 1 (by omega)) h1
  | .node3 v k0 k1 k2, π, ha, hc => by
    simp only [checkTree, lookup, Bool.and_eq_true] at *
    obtain ⟨⟨h0, h1⟩, h2⟩ := hc
    split
    · exact lookup_ok hT hT2 k0 (agree_upd ha v (Or.inr trivial) 0 (by assumption)) h0
    · split
      · exact lookup_ok hT hT2 k1 (agree_upd ha v (Or.inr trivial) 1 (by assumption)) h1
      · have := hT2 v
        exact lookup_ok hT hT2 k2 (agree_upd ha v (Or.inr trivial) 2 (by omega)) h2

/-- `vidx` finds the view with these numbers. -/
lemma vidx_spec {o a b : ℕ} {v : Fin 7} (h : vidx o a b = some v) : viewOf v = (o, a, b) := by
  unfold vidx at h
  have := List.find?_some h
  simpa using this

end MobilityMatters.Theorems.RingOblivious
