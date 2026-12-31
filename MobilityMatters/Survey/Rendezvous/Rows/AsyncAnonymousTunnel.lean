module

public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousRouteDefs

@[expose] public section

/-!
# Crossing (tunnel) and chase lemmas

Piece of hub task #2390 ([Guilbault2011Asynchronous] Thm 1 sufficiency at
`model_async_anonymous`). Statements fixed by the stub of hub task #3159.

The discrete forms of the tunnel argument of [Guilbault2011Asynchronous] §3: pure `ℕ`
arithmetic over move counters (`Steps`), no graph.

| Source | Lean name | Status |
|---|---|---|
| [Guilbault2011Asynchronous] §3, crossing in a tunnel (agents meet at a node or swap) | `meet_of_reverse` | PROVED |
| [Guilbault2011Asynchronous] §3, one agent catching up with the other on a common walk | `meet_of_follow` | PROVED |
| helper: a move counter is monotone | `steps_monotone` | PROVED |
| helpers: offsets on the stretch give a node meeting / a swap | `eq_of_offsets_reverse`, `swap_of_offsets_reverse`, `eq_of_offsets_follow` | PROVED |

Proof of `meet_of_reverse`: `s(t) = (f t - i₀) + (g t - j₀)` is monotone and grows by at most `2`
per round; take the first round `t ≥ t₁` with `s(t) ≥ m` (`Nat.find`): either `s = m` (node
meeting, offsets `k` and `m - k`), or `s` jumps from `m - 1` to `m + 1` and both agents swap.
Proof of `meet_of_follow`: the first round `t ≥ t₁` at which the first agent is not behind has
equal offsets `k ≤ g t₂ - j₀ ≤ m`, since each offset grows by at most one per round.
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes

variable {V : Type*}

/-- A move counter is monotone. -/
theorem steps_monotone {f : ℕ → ℕ} (hf : Steps f) : Monotone f :=
  monotone_nat_of_le_succ (fun n => by rcases hf n with h | h <;> omega)

/-- Offsets `k` and `m - k` on a reversed stretch: the agents are at the same node. -/
theorem eq_of_offsets_reverse {α β : ℕ → V} {f g : ℕ → ℕ} {i₀ j₀ m t : ℕ}
    (hseg : ∀ k ≤ m, α (i₀ + k) = β (j₀ + (m - k)))
    (hA : i₀ ≤ f t) (hB : j₀ ≤ g t) (hs : f t - i₀ + (g t - j₀) = m) :
    α (f t) = β (g t) := by
  have h := hseg (f t - i₀) (by omega)
  have e1 : i₀ + (f t - i₀) = f t := by omega
  have e2 : j₀ + (m - (f t - i₀)) = g t := by omega
  rwa [e1, e2] at h

/-- Offsets summing to `m - 1` on a reversed stretch, and both agents move: they swap. -/
theorem swap_of_offsets_reverse {α β : ℕ → V} {f g : ℕ → ℕ} {i₀ j₀ m t : ℕ}
    (hseg : ∀ k ≤ m, α (i₀ + k) = β (j₀ + (m - k)))
    (hA : i₀ ≤ f t) (hB : j₀ ≤ g t) (hf1 : f (t + 1) = f t + 1) (hg1 : g (t + 1) = g t + 1)
    (hs : f t - i₀ + (g t - j₀) + 1 = m) :
    α (f t) = β (g (t + 1)) ∧ β (g t) = α (f (t + 1)) := by
  have h1 := hseg (f t - i₀) (by omega)
  have e1 : i₀ + (f t - i₀) = f t := by omega
  have e2 : j₀ + (m - (f t - i₀)) = g (t + 1) := by omega
  rw [e1, e2] at h1
  have h2 := hseg (f t - i₀ + 1) (by omega)
  have e3 : i₀ + (f t - i₀ + 1) = f (t + 1) := by omega
  have e4 : j₀ + (m - (f t - i₀ + 1)) = g t := by omega
  rw [e3, e4] at h2
  exact ⟨h1, h2.symm⟩

/-- Equal offsets `k ≤ m` on a common stretch: the agents are at the same node. -/
theorem eq_of_offsets_follow {α β : ℕ → V} {f g : ℕ → ℕ} {i₀ j₀ m t : ℕ}
    (hseg : ∀ k ≤ m, α (i₀ + k) = β (j₀ + k))
    (hA : i₀ ≤ f t) (hB : j₀ ≤ g t) (he : f t - i₀ = g t - j₀) (hm : g t - j₀ ≤ m) :
    α (f t) = β (g t) := by
  have h := hseg (f t - i₀) (by omega)
  have e1 : i₀ + (f t - i₀) = f t := by omega
  have e2 : j₀ + (f t - i₀) = g t := by omega
  rwa [e1, e2] at h

/-- **Crossing (tunnel) lemma.** On a stretch of `m` moves the first agent walks the nodes of the
second in reverse order.  If at round `t₁` both agents are on their stretch and have made at most
`m` moves of it together, and at some round `t₂` at least `m`, the agents meet (at a node, or by a
swap). -/
theorem meet_of_reverse {α β : ℕ → V} {f g : ℕ → ℕ} (hf : Steps f) (hg : Steps g)
    {i₀ j₀ m t₁ t₂ : ℕ} (hseg : ∀ k ≤ m, α (i₀ + k) = β (j₀ + (m - k)))
    (hA : i₀ ≤ f t₁) (hB : j₀ ≤ g t₁) (hsum : f t₁ - i₀ + (g t₁ - j₀) ≤ m)
    (hlate : m ≤ f t₂ - i₀ + (g t₂ - j₀)) : ∃ t, MeetAt α β f g t := by
  have mf := steps_monotone hf
  have mg := steps_monotone hg
  have hex : ∃ n, m ≤ f (t₁ + n) - i₀ + (g (t₁ + n) - j₀) := by
    rcases le_or_gt t₁ t₂ with h | h
    · exact ⟨t₂ - t₁, by rw [Nat.add_sub_of_le h]; exact hlate⟩
    · refine ⟨0, ?_⟩
      have h1 := mf h.le
      have h2 := mg h.le
      rw [Nat.add_zero]
      omega
  obtain ⟨n, hn, hmin⟩ : ∃ n, m ≤ f (t₁ + n) - i₀ + (g (t₁ + n) - j₀) ∧
      ∀ n' < n, ¬ m ≤ f (t₁ + n') - i₀ + (g (t₁ + n') - j₀) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  cases n with
  | zero =>
    rw [Nat.add_zero] at hn
    exact ⟨t₁, Or.inl (eq_of_offsets_reverse hseg hA hB (by omega))⟩
  | succ n =>
    have hlt := hmin n (Nat.lt_succ_self n)
    have hn' : m ≤ f (t₁ + n + 1) - i₀ + (g (t₁ + n + 1) - j₀) := by
      simpa only [Nat.add_assoc] using hn
    have hA' : i₀ ≤ f (t₁ + n) := le_trans hA (mf (Nat.le_add_right _ _))
    have hB' : j₀ ≤ g (t₁ + n) := le_trans hB (mg (Nat.le_add_right _ _))
    have hA'' : i₀ ≤ f (t₁ + n + 1) := le_trans hA' (mf (Nat.le_succ _))
    have hB'' : j₀ ≤ g (t₁ + n + 1) := le_trans hB' (mg (Nat.le_succ _))
    by_cases hle : f (t₁ + n + 1) - i₀ + (g (t₁ + n + 1) - j₀) ≤ m
    · exact ⟨t₁ + n + 1, Or.inl (eq_of_offsets_reverse hseg hA'' hB'' (by omega))⟩
    · have hf1 : f (t₁ + n + 1) = f (t₁ + n) + 1 := by
        rcases hf (t₁ + n) with h | h <;> rcases hg (t₁ + n) with h' | h' <;> omega
      have hg1 : g (t₁ + n + 1) = g (t₁ + n) + 1 := by
        rcases hf (t₁ + n) with h | h <;> rcases hg (t₁ + n) with h' | h' <;> omega
      exact ⟨t₁ + n, Or.inr (swap_of_offsets_reverse hseg hA' hB' hf1 hg1 (by omega))⟩

/-- **Chase lemma.** On a stretch of `m` moves the first agent walks the nodes of the second in the
same order.  If at round `t₁` both are on the stretch with the first not ahead, and at round
`t₂ ≥ t₁` the first is not behind while the second is still on the stretch, they meet at a node. -/
theorem meet_of_follow {α β : ℕ → V} {f g : ℕ → ℕ} (hf : Steps f) (hg : Steps g)
    {i₀ j₀ m t₁ t₂ : ℕ} (hseg : ∀ k ≤ m, α (i₀ + k) = β (j₀ + k)) (h12 : t₁ ≤ t₂)
    (hA : i₀ ≤ f t₁) (hB : j₀ ≤ g t₁) (h₁ : f t₁ - i₀ ≤ g t₁ - j₀)
    (h₂ : g t₂ - j₀ ≤ f t₂ - i₀) (hm : g t₂ - j₀ ≤ m) : ∃ t, α (f t) = β (g t) := by
  have mf := steps_monotone hf
  have mg := steps_monotone hg
  have hx : g (t₁ + (t₂ - t₁)) - j₀ ≤ f (t₁ + (t₂ - t₁)) - i₀ := by
    rw [Nat.add_sub_of_le h12]; exact h₂
  have hex : ∃ n, g (t₁ + n) - j₀ ≤ f (t₁ + n) - i₀ := ⟨t₂ - t₁, hx⟩
  obtain ⟨n, hn, hmin, hle⟩ : ∃ n, g (t₁ + n) - j₀ ≤ f (t₁ + n) - i₀ ∧
      (∀ n' < n, ¬ g (t₁ + n') - j₀ ≤ f (t₁ + n') - i₀) ∧ n ≤ t₂ - t₁ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h, Nat.find_min' hex hx⟩
  cases n with
  | zero =>
    rw [Nat.add_zero] at hn
    have hg2 := mg h12
    exact ⟨t₁, eq_of_offsets_follow hseg hA hB (by omega) (by omega)⟩
  | succ n =>
    have hlt := hmin n (Nat.lt_succ_self n)
    have hn' : g (t₁ + n + 1) - j₀ ≤ f (t₁ + n + 1) - i₀ := by
      simpa only [Nat.add_assoc] using hn
    have hA' : i₀ ≤ f (t₁ + n) := le_trans hA (mf (Nat.le_add_right _ _))
    have hB' : j₀ ≤ g (t₁ + n) := le_trans hB (mg (Nat.le_add_right _ _))
    have hA'' : i₀ ≤ f (t₁ + n + 1) := le_trans hA' (mf (Nat.le_succ _))
    have hB'' : j₀ ≤ g (t₁ + n + 1) := le_trans hB' (mg (Nat.le_succ _))
    have hg2 : g (t₁ + n + 1) ≤ g t₂ := mg (by omega)
    have he : f (t₁ + n + 1) - i₀ = g (t₁ + n + 1) - j₀ := by
      rcases hf (t₁ + n) with h | h <;> rcases hg (t₁ + n) with h' | h' <;> omega
    exact ⟨t₁ + n + 1, eq_of_offsets_follow hseg hA'' hB'' he (by omega)⟩

end MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes
