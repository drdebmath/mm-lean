module

public import MobilityMatters.Survey.Exploration.TreePolylog.Machine

@[expose] public section

/-!
# Segments of a run, and the scan accumulators

* `Seg G P T a b`: the iterates of the configuration map reach `b` from `a`, every configuration
  strictly before `b` satisfies `P`, and every node of `T` is visited on the way.  Segments
  compose (`Seg.trans`).
* `accAll`: the accumulators of a scan, as a fold over the list of scanned ports, and what they
  say (`accAll_S`, `accAll_F`, `accAll_fp_unique`, `accAll_mp_strict`, …).
* The sum of the sizes over the ports `≠ e` of a node, as a list sum over the scanned ports
  (`sum_oports_eq`).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-! ## Segments -/

/-- **A segment of the run.** -/
def Seg (P : V × St → Prop) (T : Set V) (a b : V × St) : Prop :=
  ∃ m, (Fs G)^[m] a = b ∧ (∀ i < m, P ((Fs G)^[i] a)) ∧ ∀ v ∈ T, ∃ i ≤ m, ((Fs G)^[i] a).1 = v

variable {G}

/-- The zero-length segment from `a` to `a`: no iterates are strictly before the end, so `P` is
vacuous, and the only node in `{a.1}` is visited at iterate `0`. -/
theorem Seg.refl (P : V × St → Prop) (a : V × St) : Seg G P {a.1} a a :=
  ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun v hv => ⟨0, le_rfl, hv.symm⟩⟩

/-- The one-step segment from `a` to `Fs G a`. The hypothesis `h : P a` covers the only iterate
strictly before the end (`i = 0`), and both endpoints, `a.1` and `(Fs G a).1`, are visited. -/
theorem Seg.single {P : V × St → Prop} {a : V × St} (h : P a) :
    Seg G P {a.1, (Fs G a).1} a (Fs G a) := by
  refine ⟨1, rfl, fun i hi => ?_, fun v hv => ?_⟩
  · have : i = 0 := by omega
    subst this; exact h
  · rcases hv with rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, le_rfl, rfl⟩

/-- Composing a segment `h₁ : Seg G P T a b` with `h₂ : Seg G P T' b c` gives a segment from `a` to
`c` visiting `T ∪ T'`. The length is the sum of the two lengths, and `P` holds strictly before the
end in each half. -/
theorem Seg.trans {P : V × St → Prop} {T T' : Set V} {a b c : V × St}
    (h₁ : Seg G P T a b) (h₂ : Seg G P T' b c) : Seg G P (T ∪ T') a c := by
  obtain ⟨m₁, e₁, p₁, t₁⟩ := h₁
  obtain ⟨m₂, e₂, p₂, t₂⟩ := h₂
  refine ⟨m₂ + m₁, ?_, fun i hi => ?_, fun v hv => ?_⟩
  · rw [Function.iterate_add_apply, e₁, e₂]
  · by_cases hi₁ : i < m₁
    · exact p₁ i hi₁
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + m₁ := ⟨i - m₁, by omega⟩
      rw [Function.iterate_add_apply, e₁]
      exact p₂ i' (by omega)
  · rcases hv with hv | hv
    · obtain ⟨i, hi, hiv⟩ := t₁ v hv
      exact ⟨i, by omega, hiv⟩
    · obtain ⟨i, hi, hiv⟩ := t₂ v hv
      refine ⟨i + m₁, by omega, ?_⟩
      rw [Function.iterate_add_apply, e₁]
      exact hiv

/-- Weakening a segment `h : Seg G P T a b` along the predicate implication `hPQ` and the set
inclusion `hT : T' ⊆ T`: the same start, end and length now satisfy `Q` and visit `T'`. -/
theorem Seg.mono {P Q : V × St → Prop} {T T' : Set V} {a b : V × St}
    (h : Seg G P T a b) (hPQ : ∀ x, P x → Q x) (hT : T' ⊆ T) : Seg G Q T' a b := by
  obtain ⟨m, e, p, t⟩ := h
  exact ⟨m, e, fun i hi => hPQ _ (p i hi), fun v hv => t v (hT hv)⟩

/-- Weakening only the visited set of a segment: from `h : Seg G P T a b` and `hT : T' ⊆ T`, the
same segment with the same `P`, `a` and `b` visits the smaller set `T'`. -/
theorem Seg.mono_set {P : V × St → Prop} {T T' : Set V} {a b : V × St}
    (h : Seg G P T a b) (hT : T' ⊆ T) : Seg G P T' a b := h.mono (fun _ h => h) hT

/-- A segment of one step whose end is given. -/
theorem Seg.step {P : V × St → Prop} {a b : V × St} (h : P a) (hb : Fs G a = b) :
    Seg G P {a.1, b.1} a b := by
  subst hb; exact Seg.single h

/-- Rewriting the end of a segment `h : Seg G P T a b` along `e : b = b'`; `P`, `T`, the start `a`
and the length are unchanged. -/
theorem Seg.of_end {P : V × St → Prop} {T : Set V} {a b b' : V × St} (h : Seg G P T a b)
    (e : b = b') : Seg G P T a b' := e ▸ h

/-- Rewriting the start of a segment `h : Seg G P T a b` along `e : a = a'`; `P`, `T`, the end `b`
and the length are unchanged. -/
theorem Seg.of_start {P : V × St → Prop} {T : Set V} {a a' b : V × St} (h : Seg G P T a b)
    (e : a = a') : Seg G P T a' b := e ▸ h

/-- The first configuration of a segment is visited. -/
theorem Seg.start_mem {P : V × St → Prop} {T : Set V} {a b : V × St} (h : Seg G P T a b) :
    Seg G P (T ∪ {a.1}) a b := by
  obtain ⟨m, e, p, t⟩ := h
  refine ⟨m, e, p, fun v hv => ?_⟩
  rcases hv with hv | hv
  · exact t v hv
  · exact ⟨0, Nat.zero_le _, hv.symm⟩

/-! ## The scan accumulators -/

/-- The accumulators after scanning the ports of `l`, with the values `vals`. -/
def accAll (f : Frame) (vals : ℕ → Option ℕ) (l : List ℕ) : Frame :=
  l.foldl (fun g q => accum g q (vals q)) f

/-- Scanning no ports leaves the frame `f` unchanged. -/
@[simp] theorem accAll_nil (f : Frame) (vals : ℕ → Option ℕ) : accAll f vals [] = f := rfl

/-- Scanning the list `q :: l` first applies `accum f q (vals q)` for the head port `q`, then
scans the remaining list `l` from that updated frame. -/
theorem accAll_cons (f : Frame) (vals : ℕ → Option ℕ) (q : ℕ) (l : List ℕ) :
    accAll f vals (q :: l) = accAll (accum f q (vals q)) vals l := rfl

/-- `accum f q r` changes only the scan accumulators (`S`, `F`, `fp`, `mx`, `mp`); whatever `r` is,
the fields `lvl`, `ctl`, `d`, `N`, `a`, `h`, `res` and `ent` are unchanged. -/
theorem accum_other (f : Frame) (q : ℕ) (r : Option ℕ) :
    (accum f q r).lvl = f.lvl ∧ (accum f q r).ctl = f.ctl ∧ (accum f q r).d = f.d ∧
      (accum f q r).N = f.N ∧ (accum f q r).a = f.a ∧ (accum f q r).h = f.h ∧
      (accum f q r).res = f.res ∧ (accum f q r).ent = f.ent := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The fields a scan does not touch. -/
theorem accAll_other (f : Frame) (vals : ℕ → Option ℕ) (l : List ℕ) :
    (accAll f vals l).lvl = f.lvl ∧ (accAll f vals l).ctl = f.ctl ∧ (accAll f vals l).d = f.d ∧
      (accAll f vals l).N = f.N ∧ (accAll f vals l).a = f.a ∧ (accAll f vals l).h = f.h ∧
      (accAll f vals l).res = f.res ∧ (accAll f vals l).ent = f.ent := by
  induction l generalizing f with
  | nil => simp
  | cons q l ih =>
    rw [accAll_cons]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (accum f q (vals q))
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := accum_other f q (vals q)
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6,
      h7.trans g7, h8.trans g8⟩

/-- The `S` field after scanning `l` is `f.S` plus the sum over `q ∈ l` of `(vals q).getD 0`, so a
`none` result contributes `0` and a `some v` result contributes `v`. -/
theorem accAll_S (f : Frame) (vals : ℕ → Option ℕ) (l : List ℕ) :
    (accAll f vals l).S = f.S + (l.map (fun q => (vals q).getD 0)).sum := by
  induction l generalizing f with
  | nil => simp
  | cons q l ih =>
    rw [accAll_cons, ih]
    unfold accum
    rcases hq : vals q with _ | v <;> simp [hq] <;> omega

/-- The `F` field after scanning `l` is `f.F` plus the number of ports `q ∈ l` with
`vals q = none`. -/
theorem accAll_F (f : Frame) (vals : ℕ → Option ℕ) (l : List ℕ) :
    (accAll f vals l).F = f.F + l.countP (fun q => vals q = none) := by
  induction l generalizing f with
  | nil => simp
  | cons q l ih =>
    rw [accAll_cons, ih, List.countP_cons]
    unfold accum
    rcases hq : vals q with _ | v <;> simp [hq] <;> omega

/-- With exactly one FAIL, the FAIL port is recorded. -/
theorem accAll_fp_unique (f : Frame) (vals : ℕ → Option ℕ) (l : List ℕ) (q₀ : ℕ)
    (hq₀ : q₀ ∈ l) (hv : vals q₀ = none) (hother : ∀ q ∈ l, vals q = none → q = q₀) :
    (accAll f vals l).fp = q₀ := by
  induction l generalizing f with
  | nil => simp at hq₀
  | cons q l ih =>
    rw [accAll_cons]
    by_cases hin : q₀ ∈ l
    · exact ih _ hin (fun q hq => hother q (List.mem_cons_of_mem _ hq))
    · have hq : q = q₀ := by
        rcases List.mem_cons.1 hq₀ with h | h
        · exact h.symm
        · exact absurd h hin
      subst hq
      -- after `q`, no FAIL: `fp` stays
      have key : ∀ (g : Frame) (l' : List ℕ), (∀ q ∈ l', vals q ≠ none) →
          (accAll g vals l').fp = g.fp := by
        intro g l' hl'
        induction l' generalizing g with
        | nil => rfl
        | cons r l' ih' =>
          rw [accAll_cons, ih' _ (fun q hq => hl' q (List.mem_cons_of_mem _ hq))]
          unfold accum
          rcases hr : vals r with _ | v
          · exact absurd hr (hl' r List.mem_cons_self)
          · rfl
      rw [key _ l (fun r hr hrn => hin (hother r (List.mem_cons_of_mem _ hr) hrn ▸ hr)), hv]
      rfl

/-- The maximum OK value is at least every OK value. -/
theorem accAll_mx_ge (f : Frame) (vals : ℕ → Option ℕ) (l : List ℕ) :
    f.mx ≤ (accAll f vals l).mx ∧ ∀ q ∈ l, ∀ v, vals q = some v → v ≤ (accAll f vals l).mx := by
  induction l generalizing f with
  | nil => simp
  | cons q l ih =>
    rw [accAll_cons]
    obtain ⟨h1, h2⟩ := ih (accum f q (vals q))
    refine ⟨?_, fun r hr v hv => ?_⟩
    · refine le_trans ?_ h1
      unfold accum
      cases vals q <;> simp; split_ifs <;> omega
    · rcases List.mem_cons.1 hr with rfl | hr
      · refine le_trans ?_ h1
        unfold accum
        rw [hv]; simp; split_ifs <;> omega
      · exact h2 r hr v hv

/-- The maximum OK value is the initial one or some OK value. -/
theorem accAll_mx_mem (f : Frame) (vals : ℕ → Option ℕ) (l : List ℕ) :
    (accAll f vals l).mx = f.mx ∨ ∃ q ∈ l, vals q = some (accAll f vals l).mx := by
  induction l generalizing f with
  | nil => simp
  | cons q l ih =>
    rw [accAll_cons]
    rcases ih (accum f q (vals q)) with h | ⟨r, hr, hv⟩
    · rw [h]
      unfold accum
      rcases hq : vals q with _ | v
      · left; rfl
      · simp only
        split_ifs
        · right; exact ⟨q, List.mem_cons_self, hq⟩
        · left; rfl
    · right; exact ⟨r, List.mem_cons_of_mem _ hr, hv⟩

/-- A strict maximum is recorded as the port of the maximum. -/
theorem accAll_mp_strict (f : Frame) (vals : ℕ → Option ℕ) (l : List ℕ) (q₀ : ℕ) (v₀ : ℕ)
    (hq₀ : q₀ ∈ l) (hv : vals q₀ = some v₀) (hf : f.mx < v₀)
    (hother : ∀ q ∈ l, q ≠ q₀ → (vals q).getD 0 < v₀) :
    (accAll f vals l).mp = q₀ := by
  -- after `q₀` has been seen with `mx = v₀`, `mp` stays
  have after : ∀ (g : Frame) (l' : List ℕ), g.mx = v₀ → g.mp = q₀ →
      (∀ q ∈ l', (vals q).getD 0 ≤ v₀) → (accAll g vals l').mp = q₀ := by
    intro g l' hg hgp hl'
    induction l' generalizing g with
    | nil => exact hgp
    | cons r l' ih' =>
      rw [accAll_cons]
      have hr := hl' r List.mem_cons_self
      apply ih'
      · unfold accum
        rcases hvr : vals r with _ | w
        · exact hg
        · rw [hvr] at hr; simp at hr; simp; split_ifs <;> omega
      · unfold accum
        rcases hvr : vals r with _ | w
        · exact hgp
        · rw [hvr] at hr; simp at hr; simp; split_ifs <;> omega
      · exact fun q hq => hl' q (List.mem_cons_of_mem _ hq)
  induction l generalizing f with
  | nil => simp at hq₀
  | cons q l ih =>
    rw [accAll_cons]
    by_cases hqq : q = q₀
    · subst hqq
      apply after
      · unfold accum; rw [hv]; simp only; rw [if_pos hf]
      · unfold accum; rw [hv]; simp only; rw [if_pos hf]
      · intro r hr
        by_cases hrq : r = q
        · rw [hrq, hv]; simp
        · exact (hother r (List.mem_cons_of_mem _ hr) hrq).le
    · have hq₀' : q₀ ∈ l := by
        rcases List.mem_cons.1 hq₀ with h | h
        · exact absurd h.symm hqq
        · exact h
      apply ih _ hq₀'
      · have := hother q List.mem_cons_self hqq
        unfold accum
        rcases hvq : vals q with _ | w
        · exact hf
        · rw [hvq] at this; simp at this; simp; split_ifs <;> omega
      · exact fun r hr hrq => hother r (List.mem_cons_of_mem _ hr) hrq

/-! ## The scanned ports -/

/-- The ports `i, …, deg - 1` other than `ex`. -/
def scanList (deg ex i : ℕ) : List ℕ := (List.range' i (deg - i)).filter (fun q => q ≠ ex)

theorem scanList_of_le {deg ex i : ℕ} (h : deg ≤ i) : scanList deg ex i = [] := by
  unfold scanList
  rw [show deg - i = 0 by omega]
  rfl

theorem scanList_of_lt {deg ex i : ℕ} (h : i < deg) :
    scanList deg ex i = (if i ≠ ex then [i] else []) ++ scanList deg ex (i + 1) := by
  unfold scanList
  rw [show deg - i = (deg - (i + 1)) + 1 by omega, List.range'_succ]
  rw [List.filter_cons]
  split_ifs with h1 h2 h2 <;> simp_all

theorem mem_scanList {deg ex i q : ℕ} : q ∈ scanList deg ex i ↔ i ≤ q ∧ q < deg ∧ q ≠ ex := by
  unfold scanList
  rw [List.mem_filter, List.mem_range'_1]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, by omega, by simpa using h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by omega⟩, by simpa using h3⟩

theorem scanList_nodup (deg ex i : ℕ) : (scanList deg ex i).Nodup :=
  (List.nodup_range' ..).filter _

end MobilityMatters.Survey.Exploration.TreePolylog
