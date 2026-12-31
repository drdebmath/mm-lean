module

public import MobilityMatters.Basic

@[expose] public section

/-!
# A finite universal word for reversible finite transition systems

For every finite action alphabet and every finite state space, there is one finite word of
actions that visits every state reachable from the starting state, simultaneously for every
reversible deterministic transition function on those types.  The word is existential: it is
obtained by extending a word over the finite list of transition-function/start/target triples.
This gives a genuine nonvacuity witness for finite known-size graph exploration models.
-/

namespace MobilityMatters.Common.UniversalCoverWord

/-- Apply a finite action word to a deterministic transition system. -/
def eval {V A : Type*} (step : V → A → V) (x : V) : List A → V
  | [] => x
  | a :: rest => eval step (step x a) rest

/-- Reachability by a finite action word. -/
def Reaches {V A : Type*} (step : V → A → V) (x y : V) : Prop :=
  ∃ word, eval step x word = y

/-- Every one-step transition can be reversed by some finite action word. -/
def Reversible {V A : Type*} (step : V → A → V) : Prop :=
  ∀ x a, Reaches step (step x a) x

/-- The run visits `y` if some prefix of the word ends at `y`. -/
def Visits {V A : Type*} (step : V → A → V) (word : List A) (x y : V) : Prop :=
  ∃ pfx sfx, word = pfx ++ sfx ∧ eval step x pfx = y

theorem eval_append {V A : Type*} (step : V → A → V) (x : V) (u v : List A) :
    eval step x (u ++ v) = eval step (eval step x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (step x a)

/-- Evaluate the prefix immediately after its `k`th action. -/
theorem eval_take_succ {V A : Type*} (step : V → A → V) (x : V)
    (word : List A) (k : ℕ) (hk : k < word.length) :
    eval step x (word.take (k + 1)) =
      step (eval step x (word.take k)) (word.get ⟨k, hk⟩) := by
  induction k generalizing word x with
  | zero =>
      cases word with
      | nil => simp at hk
      | cons a rest => simp [eval]
  | succ k ih =>
      cases word with
      | nil => simp at hk
      | cons a rest =>
          have hk' : k < rest.length := by simpa using hk
          simpa [eval] using ih (step x a) rest hk'

/-- Taking at least the whole word does not change the resulting state. -/
theorem eval_take_of_length_le {V A : Type*} (step : V → A → V) (x : V)
    (word : List A) (k : ℕ) (hk : word.length ≤ k) :
    eval step x (word.take k) = eval step x word := by
  rw [List.take_of_length_le hk]

theorem reaches_trans {V A : Type*} {step : V → A → V} {x y z : V}
    (hxy : Reaches step x y) (hyz : Reaches step y z) : Reaches step x z := by
  obtain ⟨u, hu⟩ := hxy
  obtain ⟨v, hv⟩ := hyz
  refine ⟨u ++ v, ?_⟩
  rw [eval_append, hu, hv]

theorem reaches_symm_of_reversible {V A : Type*} {step : V → A → V}
    (hr : Reversible step) {x y : V} (h : Reaches step x y) : Reaches step y x := by
  obtain ⟨word, hw⟩ := h
  induction word generalizing x y with
  | nil =>
      simp [eval] at hw
      subst y
      exact ⟨[], rfl⟩
  | cons a rest ih =>
      exact reaches_trans (ih hw) (hr x a)

theorem visits_mono {V A : Type*} {step : V → A → V} {x y : V}
    {word extra : List A} (h : Visits step word x y) : Visits step (word ++ extra) x y := by
  obtain ⟨pfx, sfx, rfl, hp⟩ := h
  exact ⟨pfx, sfx ++ extra, by simp [List.append_assoc], hp⟩

/-- Extend a word to meet finitely many transition-function/start/target requirements.
At each extension, reversibility gives a route back to the chosen starting node, after
which a route to the target can be appended.  Appending preserves all earlier visits. -/
theorem exists_word_for_list {V A : Type*}
    (triples : List ((V → A → V) × V × V)) :
    ∃ word : List A, ∀ t ∈ triples,
      Reversible t.1 → Reaches t.1 t.2.1 t.2.2 → Visits t.1 word t.2.1 t.2.2 := by
  classical
  induction triples with
  | nil => exact ⟨[], by simp⟩
  | cons triple rest ih =>
      obtain ⟨word, hw⟩ := ih
      rcases triple with ⟨step, x, y⟩
      by_cases h : Reversible step ∧ Reaches step x y
      · have back : Reaches step (eval step x word) x :=
          reaches_symm_of_reversible h.1 ⟨word, rfl⟩
        obtain ⟨extra, he⟩ := reaches_trans back h.2
        refine ⟨word ++ extra, ?_⟩
        intro t ht hr hxy
        rcases List.mem_cons.mp ht with rfl | ht
        · refine ⟨word ++ extra, [], by simp, ?_⟩
          simpa [eval_append] using he
        · exact visits_mono (hw t ht hr hxy)
      · refine ⟨word, ?_⟩
        intro t ht hr hxy
        rcases List.mem_cons.mp ht with rfl | ht
        · exact (h ⟨hr, hxy⟩).elim
        · exact hw t ht hr hxy

/-- A single finite word visits every reachable node in every reversible transition
system on these finite types, from every starting node.  Empty types are included. -/
theorem exists_universal_word {V A : Type*} [Finite V] [Finite A] :
    ∃ word : List A, ∀ step : V → A → V, Reversible step →
      ∀ x y, Reaches step x y → Visits step word x y := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨word, hw⟩ := exists_word_for_list
    (Finset.univ.toList : List ((V → A → V) × V × V))
  refine ⟨word, ?_⟩
  intro step hr x y hxy
  exact hw (step, x, y) (by simp) hr hxy

end MobilityMatters.Common.UniversalCoverWord
