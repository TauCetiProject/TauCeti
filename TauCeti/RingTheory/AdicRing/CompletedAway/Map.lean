/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicRing.CompletedAway

/-!
# Completed localisations along continuous homomorphisms

A continuous homomorphism `φ : A → B` of adic rings of finite ideal type induces, for every
`f ∈ A`, a continuous homomorphism `A_{f} → B_{φ f}` of completed localisations
(`TauCeti.AdicRing.CompletedAway.map`), the unique continuous ring homomorphism extending `φ`.
These are the maps on sections over basic open sets of the morphism of formal spectra
`Spf B → Spf A` induced by `φ`.

## Main definitions

* `TauCeti.AdicRing.CompletedAway.map`: the continuous homomorphism `A_{f} → B_{φ f}` induced by a
  continuous homomorphism `φ : A → B`.

## Main results

* `TauCeti.AdicRing.CompletedAway.map_algebraMap`: `map φ` extends `φ`.
* `TauCeti.AdicRing.CompletedAway.map_unique`: `map φ` is the only ring homomorphism extending `φ`.
* `TauCeti.AdicRing.CompletedAway.map_id`, `TauCeti.AdicRing.CompletedAway.map_comp`:
  functoriality of `map`.
* `TauCeti.AdicRing.CompletedAway.map_restrict`: `map φ` commutes with the restriction maps.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, §7.6, and
  Ch. I, §10.2.
-/

public section

namespace TauCeti.AdicRing.CompletedAway

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]

section Map

variable (φ : A →+* B) (hφ : Continuous φ) (f : A)

/-- The continuous homomorphism `A_{f} → B_{φ f}` of completed localisations induced by a
continuous homomorphism `φ : A → B` of adic rings: the unique continuous extension of `φ`
(`TauCeti.AdicRing.CompletedAway.map_algebraMap`). -/
noncomputable def map : CompletedAway A f →+* CompletedAway B (φ f) :=
  lift ((algebraMap B (CompletedAway B (φ f))).comp φ) ((continuous_algebraMap B _).comp hφ)
    (by simpa using isUnit_algebraMap_self B (φ f))

/-- The map `A_{f} → B_{φ f}` induced by `φ` is continuous. -/
theorem continuous_map : Continuous (map φ hφ f) :=
  continuous_lift _ _ _

/-- The map `A_{f} → B_{φ f}` induced by `φ` extends `φ`. -/
@[simp]
theorem map_algebraMap (a : A) :
    map φ hφ f (algebraMap A (CompletedAway A f) a) = algebraMap B (CompletedAway B (φ f)) (φ a) :=
  lift_algebraMap _ _ _ a

/-- The map `A_{f} → B_{φ f}` induced by `φ` extends `φ`, as an equation of ring
homomorphisms. -/
theorem map_comp_algebraMap :
    (map φ hφ f).comp (algebraMap A (CompletedAway A f)) =
      (algebraMap B (CompletedAway B (φ f))).comp φ :=
  lift_comp_algebraMap _ _ _

variable {φ hφ f} in
/-- A ring homomorphism `A_{f} → B_{φ f}` extending `φ` is `map φ`. It is automatically
continuous: it carries the ideal of definition `I A_{f}` into the radical of that of `B_{φ f}`. -/
theorem map_unique {g : CompletedAway A f →+* CompletedAway B (φ f)}
    (h : g.comp (algebraMap A (CompletedAway A f)) =
      (algebraMap B (CompletedAway B (φ f))).comp φ) :
    g = map φ hφ f := by
  refine ringHom_ext A f ?_ (continuous_map φ hφ f) (h.trans (map_comp_algebraMap φ hφ f).symm)
  refine IsAdic.continuous_of_map_le_radical (isAdic A f) (isAdic B (φ f))
    ((IsAdicRing.ideal_spec A).1.map _) ?_
  rw [Ideal.map_map, h, ← Ideal.map_map]
  exact (Ideal.map_mono ((IsAdicRing.ideal_spec A).2.1.map_le_radical_of_continuous
    (IsAdicRing.ideal_spec B).2.1 hφ)).trans (Ideal.map_radical_le _)

/-- The identity homomorphism induces the identity of `A_{f}`. -/
@[simp]
theorem map_id : map (RingHom.id A) continuous_id f = RingHom.id (CompletedAway A f) :=
  (map_unique (RingHom.id_comp _)).symm

variable {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C]

/-- The map of completed localisations induced by a composite is the composite of the maps. -/
theorem map_comp (ψ : B →+* C) (hψ : Continuous ψ) :
    map (ψ.comp φ) (hψ.comp hφ) f = (map ψ hψ (φ f)).comp (map φ hφ f) :=
  (map_unique (RingHom.ext fun a ↦ by simp)).symm

variable {f} {g : A}

include hφ in
/-- A continuous homomorphism `φ` carries the inclusion `D(g) ⊆ D(f)` of basic open sets of
`Spf A` to the inclusion `D(φ g) ⊆ D(φ f)` of basic open sets of `Spf B`. -/
theorem map_mem_radical (h : g ∈ (Ideal.span {f} ⊔ IsAdicRing.ideal A).radical) :
    φ g ∈ (Ideal.span {φ f} ⊔ IsAdicRing.ideal B).radical := by
  have hI := (IsAdicRing.ideal_spec A).2.1.map_le_radical_of_continuous
    (IsAdicRing.ideal_spec B).2.1 hφ
  refine (?_ : ((Ideal.span {f} ⊔ IsAdicRing.ideal A).map φ).radical ≤ _)
    (Ideal.map_radical_le φ (Ideal.mem_map_of_mem φ h))
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  calc (Ideal.span {φ f} ⊔ (IsAdicRing.ideal A).map φ).radical
      ≤ (Ideal.span {φ f} ⊔ (IsAdicRing.ideal B).radical).radical :=
        Ideal.radical_mono (sup_le_sup_left hI _)
    _ = (Ideal.span {φ f} ⊔ IsAdicRing.ideal B).radical := by
      rw [Ideal.radical_sup, Ideal.radical_idem, ← Ideal.radical_sup]

/-- The maps of completed localisations induced by `φ` commute with the restriction maps. -/
theorem map_restrict (h : g ∈ (Ideal.span {f} ⊔ IsAdicRing.ideal A).radical)
    (x : CompletedAway A f) :
    map φ hφ g (restrict h x) = restrict (map_mem_radical φ hφ h) (map φ hφ f x) := by
  have := ringHom_ext A f (g₁ := (map φ hφ g).comp (restrict h).toRingHom)
    (g₂ := (restrict (map_mem_radical φ hφ h)).toRingHom.comp (map φ hφ f))
    ((continuous_map φ hφ g).comp (continuous_restrict h))
    ((continuous_restrict (map_mem_radical φ hφ h)).comp (continuous_map φ hφ f))
    (RingHom.ext fun a ↦ by simp)
  exact congr($this x)

end Map

end TauCeti.AdicRing.CompletedAway
