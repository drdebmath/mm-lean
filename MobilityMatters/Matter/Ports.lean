module

public import MobilityMatters.Matter.LCM

@[expose] public section

/-!
# Geometric boundary ports of an amoebot

A slot records a head/tail endpoint and a direction in the particle's persistent
local orientation. Only boundary slots are ports. This geometric representation
precedes the source-specific cyclic port-label adapters; no global coordinates
are passed to an anonymous program by this module.
-/

namespace MobilityMatters.Matter.Ports

/-- `false` selects the head, `true` selects the tail. Directions are local. -/
abbrev Slot := Bool × ZMod 6

/-- A slot's occupied endpoint; a contracted particle has no tail slots. -/
def origin (a : Amp) (s : Slot) : Option Node :=
  if s.1 then a.tail else some a.head

/-- The other endpoint of the slot's lattice edge. -/
def target (a : Amp) (o : LocalOrientation) (s : Slot) : Option Node :=
  (origin a s).map (fun x => x + dirVec (o.toGlobal s.2))

/-- A boundary port leaves an occupied endpoint for a node outside the particle.
An internal head-tail edge is excluded. -/
def Valid (a : Amp) (o : LocalOrientation) (s : Slot) : Prop :=
  ∃ x, origin a s = some x ∧ x + dirVec (o.toGlobal s.2) ∉ a.occupied

/-- The finite set of boundary ports; invalid slots carry no physical port. -/
noncomputable def boundary (a : Amp) (o : LocalOrientation) : Finset Slot :=
  open Classical in Finset.univ.filter (Valid a o)

@[simp] theorem origin_mem_occupied (a : Amp) (s : Slot) (x : Node)
    (h : origin a s = some x) : x ∈ a.occupied := by
  rcases s with ⟨b, d⟩
  cases b with
  | false =>
    have hx : a.head = x := by simpa [origin] using h
    rw [← hx]
    exact Amp.mem_occupied_head a
  | true =>
    have ht : a.tail = some x := by simpa [origin] using h
    exact Amp.mem_occupied_tail a x ht

theorem valid_iff (a : Amp) (o : LocalOrientation) (s : Slot) :
    Valid a o s ↔ ∃ x, origin a s = some x ∧ x ∈ a.occupied ∧
      x + dirVec (o.toGlobal s.2) ∉ a.occupied := by
  constructor
  · rintro ⟨x, hx, hout⟩
    exact ⟨x, hx, origin_mem_occupied a s x hx, hout⟩
  · rintro ⟨x, hx, _, hout⟩
    exact ⟨x, hx, hout⟩

theorem valid_origin_occupied (a : Amp) (o : LocalOrientation) (s : Slot)
    (h : Valid a o s) : ∃ x, origin a s = some x ∧ x ∈ a.occupied := by
  obtain ⟨x, hx, _⟩ := h
  exact ⟨x, hx, origin_mem_occupied a s x hx⟩

theorem valid_target_unoccupied (a : Amp) (o : LocalOrientation) (s : Slot)
    (h : Valid a o s) (x : Node) (hx : origin a s = some x) :
    x + dirVec (o.toGlobal s.2) ∉ a.occupied := by
  obtain ⟨y, hy, hout⟩ := h
  have hxy : y = x := Option.some.inj (hy.symm.trans hx)
  simpa [hxy] using hout

/-! ## Direction and endpoint uniqueness

The only finite checks below are the six lattice vectors and their 36 pairs.
Local orientations and particle positions are handled by cancellation.
-/

theorem dirVec_ne_zero (d : ZMod 6) : dirVec d ≠ 0 := by
  exact (by decide : ∀ e : ZMod 6, dirVec e ≠ 0) d

theorem dirVec_injective : Function.Injective dirVec := by
  exact (by decide : ∀ d e : ZMod 6, dirVec d = dirVec e → d = e)

theorem toGlobal_injective (o : LocalOrientation) : Function.Injective o.toGlobal := by
  rcases o with ⟨r, b⟩
  cases b with
  | false =>
    intro d e h
    change r + d = r + e at h
    exact add_left_cancel h
  | true =>
    intro d e h
    change r - d = r - e at h
    have hn : -d = -e := add_left_cancel (by
      simpa only [sub_eq_add_neg] using h)
    exact neg_injective hn

theorem toGlobal_surjective (o : LocalOrientation) : Function.Surjective o.toGlobal := by
  rcases o with ⟨r, b⟩
  cases b with
  | false =>
    intro d
    refine ⟨d - r, ?_⟩
    change r + (d - r) = d
    abel
  | true =>
    intro d
    refine ⟨r - d, ?_⟩
    change r - (r - d) = d
    abel

theorem neighbour_ne_self (x : Node) (o : LocalOrientation) (d : ZMod 6) :
    x + dirVec (o.toGlobal d) ≠ x := by
  intro h
  have h' : x + dirVec (o.toGlobal d) = x + 0 := by simpa using h
  have hz : dirVec (o.toGlobal d) = 0 := add_left_cancel h'
  exact dirVec_ne_zero _ hz

theorem neighbour_eq_iff (x : Node) (o : LocalOrientation) (d e : ZMod 6) :
    x + dirVec (o.toGlobal d) = x + dirVec (o.toGlobal e) ↔ d = e := by
  constructor
  · intro h
    exact toGlobal_injective o (dirVec_injective (add_left_cancel h))
  · rintro rfl
    rfl

/-- For a well-formed particle, a present origin and its target identify a slot.
The presence hypotheses exclude the unused tail slots of a contracted particle. -/
theorem slot_eq_of_endpoints (a : Amp) (o : LocalOrientation) (ha : a.WellFormed)
    {s t : Slot} (hs : ∃ x, origin a s = some x)
    (ht : ∃ x, origin a t = some x)
    (hOrigin : origin a s = origin a t)
    (hTarget : target a o s = target a o t) : s = t := by
  rcases s with ⟨b, d⟩
  rcases t with ⟨c, e⟩
  have hbc : b = c := by
    cases b <;> cases c
    · rfl
    · cases htail : a.tail with
      | none => simp [origin, htail] at hOrigin
      | some y =>
        have hadj : lattice.Adj a.head y := by
          simpa [Amp.WellFormed, htail] using ha
        have heq : a.head = y := by simpa [origin, htail] using hOrigin
        exact (lattice.ne_of_adj hadj heq).elim
    · cases htail : a.tail with
      | none => simp [origin, htail] at hOrigin
      | some y =>
        have hadj : lattice.Adj a.head y := by
          simpa [Amp.WellFormed, htail] using ha
        have heq : y = a.head := by simpa [origin, htail] using hOrigin
        exact (lattice.ne_of_adj hadj heq.symm).elim
    · rfl
  obtain ⟨x, hx⟩ := hs
  have hy : origin a (c, e) = some x := hOrigin.symm.trans hx
  have hneigh : x + dirVec (o.toGlobal d) = x + dirVec (o.toGlobal e) := by
    simpa [target, hx, hy] using hTarget
  exact Prod.ext hbc ((neighbour_eq_iff x o d e).mp hneigh)

/-- Boundary slots in particular are identified by their two endpoints. -/
theorem valid_slot_eq_of_endpoints (a : Amp) (o : LocalOrientation)
    (ha : a.WellFormed) {s t : Slot} (hs : Valid a o s) (ht : Valid a o t)
    (hOrigin : origin a s = origin a t)
    (hTarget : target a o s = target a o t) : s = t := by
  exact slot_eq_of_endpoints a o ha
    (by obtain ⟨x, hx, _⟩ := hs; exact ⟨x, hx⟩)
    (by obtain ⟨x, hx, _⟩ := ht; exact ⟨x, hx⟩) hOrigin hTarget

/-! ## Boundary cardinalities -/

theorem valid_head_iff (a : Amp) (o : LocalOrientation) (d : ZMod 6) :
    Valid a o (false, d) ↔ a.head + dirVec (o.toGlobal d) ∉ a.occupied := by
  simp [Valid, origin]

theorem valid_tail_iff (a : Amp) (o : LocalOrientation) (d : ZMod 6)
    (t : Node) (ht : a.tail = some t) :
    Valid a o (true, d) ↔ t + dirVec (o.toGlobal d) ∉ a.occupied := by
  simp [Valid, origin, ht]

/-- A contracted particle has its six head ports, for every local orientation. -/
theorem boundary_card_contracted (a : Amp) (o : LocalOrientation) (ha : a.contracted) :
    (boundary a o).card = 6 := by
  classical
  have htail : a.tail = none := ha
  have hb : boundary a o =
      (Finset.univ : Finset (ZMod 6)).image (fun d => (false, d)) := by
    ext s
    rcases s with ⟨b, d⟩
    cases b <;>
      simp [boundary, Valid, origin, Amp.occupied, htail, dirVec_ne_zero]
  rw [hb, Finset.card_image_of_injective _ (by
    intro d e h
    exact congrArg Prod.snd h)]
  simp [ZMod.card]

/-- In an expanded particle precisely two slots are internal: one in each
direction along the head-tail edge. -/
theorem boundary_eq_sdiff_internal (a : Amp) (o : LocalOrientation)
    (ha : a.WellFormed) (hex : a.expanded) :
    ∃ u v : ZMod 6, boundary a o = Finset.univ \ {(false, u), (true, v)} := by
  classical
  obtain ⟨t, htail⟩ := hex
  have hadj : lattice.Adj a.head t := by
    simpa [Amp.WellFormed, htail] using ha
  obtain ⟨d, hd⟩ := hadj
  obtain ⟨u, hu⟩ := toGlobal_surjective o d
  obtain ⟨v, hv⟩ := toGlobal_surjective o (d + 3)
  have hforward : a.head + dirVec (o.toGlobal u) = t := by
    rw [hu]
    exact hd.symm
  have hbackward : t + dirVec (o.toGlobal v) = a.head := by
    rw [hv, dirVec_add_three, hd]
    abel
  have hhead (e : ZMod 6) : Valid a o (false, e) ↔ e ≠ u := by
    have hhit : a.head + dirVec (o.toGlobal e) = t ↔ e = u := by
      rw [← hforward]
      exact neighbour_eq_iff a.head o e u
    rw [valid_head_iff]
    simp [Amp.occupied, htail, hhit, dirVec_ne_zero]
  have htailPort (e : ZMod 6) : Valid a o (true, e) ↔ e ≠ v := by
    have hhit : t + dirVec (o.toGlobal e) = a.head ↔ e = v := by
      rw [← hbackward]
      exact neighbour_eq_iff t o e v
    rw [valid_tail_iff a o e t htail]
    simp [Amp.occupied, htail, hhit, dirVec_ne_zero]
  refine ⟨u, v, ?_⟩
  ext s
  rcases s with ⟨b, e⟩
  cases b <;> simp [boundary, hhead, htailPort]

/-- A well-formed expanded particle has ten boundary ports, for every rotation
or reflection of its local orientation. -/
theorem boundary_card_expanded (a : Amp) (o : LocalOrientation)
    (ha : a.WellFormed) (hex : a.expanded) : (boundary a o).card = 10 := by
  classical
  obtain ⟨u, v, hb⟩ := boundary_eq_sdiff_internal a o ha hex
  rw [hb, Finset.card_univ_sdiff]
  simp [Slot, Fintype.card_prod, ZMod.card]

end MobilityMatters.Matter.Ports
