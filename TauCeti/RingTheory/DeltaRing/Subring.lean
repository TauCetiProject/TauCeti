/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic

/-!
# `δ`-subrings

A subring `S` of a `δ`-ring `A` that is closed under `δ` inherits a `δ`-structure, for which the
inclusion `S → A` is a `δ`-map; it is the only such `δ`-structure, since the inclusion is
injective.

## Main definitions

* `TauCeti.DeltaRing.subring`: the `δ`-structure on a subring closed under `δ`.

## Main results

* `TauCeti.DeltaRing.coe_delta_subring`: `δ` on `S` is the restriction of `δ` on `A`.
* `TauCeti.DeltaRing.isDeltaMap_subtype_subring`: the inclusion is a `δ`-map.
* `TauCeti.DeltaRing.IsDeltaMap.codRestrict`: a `δ`-map landing in a `δ`-stable subring is a
  `δ`-map into it.
* `TauCeti.DeltaRing.IsDeltaMap.exists_comp_eq_of_forall_mem_range`: a `δ`-map with values in the
  range of an injective `δ`-map factors through it by a `δ`-map.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} {A : Type*} [CommRing A] [DeltaRing p A] (S : Subring A)
  (hS : ∀ x ∈ S, delta p x ∈ S)

/-- The `δ`-structure on a subring of a `δ`-ring closed under `δ`, restricting that of the
ambient ring. -/
@[instance_reducible]
def subring : DeltaRing p S where
  delta x := ⟨delta p (x : A), hS x x.property⟩
  delta_zero := Subtype.ext delta_zero
  delta_one := Subtype.ext delta_one
  delta_add x y := Subtype.ext <| by
    have h := map_addCorrection (p := p) S.subtype x y
    rw [Subring.coe_subtype] at h
    simpa [h] using delta_add (p := p) (x : A) (y : A)
  delta_mul x y := Subtype.ext (by simp [delta_mul])

/-- `δ` on a `δ`-stable subring is the restriction of `δ` on the ambient ring. -/
@[simp]
theorem coe_delta_subring (x : S) : ((subring S hS).delta x : A) = delta p (x : A) :=
  (rfl)

/-- The inclusion of a `δ`-stable subring is a `δ`-map. -/
theorem isDeltaMap_subtype_subring :
    letI := subring S hS
    IsDeltaMap p S.subtype :=
  letI := subring S hS
  ⟨fun _ ↦ rfl⟩

/-- A `δ`-map landing in a `δ`-stable subring, with its codomain restricted to that subring, is a
`δ`-map. -/
theorem IsDeltaMap.codRestrict {C : Type*} [CommRing C] [DeltaRing p C] {f : C →+* A}
    (hf : IsDeltaMap p f) (h : ∀ x, f x ∈ S) :
    letI := subring S hS
    IsDeltaMap p (f.codRestrict S h) :=
  letI := subring S hS
  ⟨fun x ↦ Subtype.ext (hf.map_delta x)⟩

/-- A `δ`-map `g` with values in the range of an injective `δ`-map `i` factors through `i` by a
`δ`-map. -/
theorem IsDeltaMap.exists_comp_eq_of_forall_mem_range {B C : Type*} [CommRing B] [CommRing C]
    [DeltaRing p B] [DeltaRing p C] {i : B →+* A} (hi : IsDeltaMap p i)
    (hinj : Function.Injective i) {g : C →+* A} (hg : IsDeltaMap p g) (h : ∀ x, g x ∈ i.range) :
    ∃ g₀ : C →+* B, IsDeltaMap p g₀ ∧ i.comp g₀ = g := by
  let e : B ≃+* i.range := .ofBijective i.rangeRestrict
    ⟨fun _ _ hxy ↦ hinj (congrArg Subtype.val hxy), i.rangeRestrict_surjective⟩
  let g₀ : C →+* B := e.symm.toRingHom.comp (g.codRestrict i.range h)
  have hg₀ (x : C) : i (g₀ x) = g x := congrArg Subtype.val (e.apply_symm_apply ⟨g x, h x⟩)
  exact ⟨g₀, ⟨fun x ↦ hinj (by rw [hg₀, hg.map_delta, hi.map_delta, hg₀])⟩, RingHom.ext hg₀⟩

end TauCeti.DeltaRing
