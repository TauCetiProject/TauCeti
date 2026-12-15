/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Cocycle.Basic

/-!
# Inflation isomorphism for period-trivialized cocycles and their quotient

Let `ρ : Representation F G V` be a representation of a monoid `G` on an `F`-module `V`, `B` a
commutative `F`-algebra with a `G`-action by `F`-algebra automorphisms, and `φ : G' →* G` a
surjective monoid homomorphism compatible with a `G'`-action on `B` (`g' • b = φ g' • b`).

Building on `Representation.mem_periodCocycles_comp_iff_exists_comp_of_tmul_injective` in
`TauCeti.RepresentationTheory.PeriodRing.Cocycle.Basic`, when `v ↦ (1 : B) ⊗ₜ[F] v` is injective
(in particular whenever `V` is flat over `F` and `F` acts faithfully on `B`, covering both
`ℤ_p`-lattices and `ℚ_p`-vector spaces), pullback `c ↦ c ∘ φ` defines an `F`-linear equivalence
between `ρ.periodCocycles B` and `periodCocycles B (ρ.comp φ)`
(`Representation.periodCocyclesCompEquivOfTmulInjective`, `Representation.periodCocyclesCompEquiv`).

Because `c ∘ φ` is a coboundary for `ρ.comp φ` if and only if `c` is a coboundary for `ρ`
(`Representation.comp_mem_range_coboundary_iff`), this cocycle-level equivalence identifies the
coboundary submodules and descends to an `F`-linear equivalence on the quotients by coboundaries
`ρ.periodCocyclesQuot B ≃ₗ[F] periodCocyclesQuot B (ρ.comp φ)`
(`Representation.periodCocyclesQuotCompEquivOfTmulInjective`,
`Representation.periodCocyclesQuotCompEquiv`). Under the injectivity hypothesis, these quotients
are the abstract (non-continuous) `B`-trivialized first cohomology modules `H¹_B` (for `B = B_cris`,
the abstract-cocycle analogue of Bloch–Kato's `H¹_f`; no continuity is imposed).

## Main definitions

* `Representation.periodCocyclesCompLinearMap`: the pullback `F`-linear map
  `ρ.periodCocycles B →ₗ[F] periodCocycles B (ρ.comp φ)`, `c ↦ c ∘ φ`.
* `Representation.periodCocyclesCompEquivOfTmulInjective`,
  `Representation.periodCocyclesCompEquiv`: the cocycle-level `F`-linear equivalence
  `ρ.periodCocycles B ≃ₗ[F] periodCocycles B (ρ.comp φ)`.
* `Representation.periodCocyclesQuotCompEquivOfTmulInjective`,
  `Representation.periodCocyclesQuotCompEquiv`: the quotient-level inflation `F`-linear equivalence
  `ρ.periodCocyclesQuot B ≃ₗ[F] periodCocyclesQuot B (ρ.comp φ)`.

## Main results

* `Representation.comp_periodCocyclesCompEquivOfTmulInjective_symm_apply`,
  `Representation.comp_periodCocyclesCompEquiv_symm_apply`: inverse characteristic lemmas for the
  cocycle-level inflation equivalences.
* `Representation.map_comap_range_coboundary_periodCocyclesCompEquivOfTmulInjective`: the
  cocycle-level inflation equivalence maps the coboundary submodule onto the coboundary submodule.
* `Representation.periodCocyclesQuotCompEquivOfTmulInjective_mk`,
  `Representation.periodCocyclesQuotCompEquiv_mk`,
  `Representation.periodCocyclesQuotCompEquivOfTmulInjective_symm_mk`,
  `Representation.periodCocyclesQuotCompEquiv_symm_mk`: evaluation of the quotient-level inflation
  isomorphism and its inverse on cocycle classes.

## Provenance

Original formalization written directly in Tau Ceti's `Representation.periodCocycles` framework.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. **86** (1990), 333–400.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section Inflation

variable {F G G' B V : Type*} [CommRing F] [Monoid G] [Monoid G']
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [MulSemiringAction G' B] [SMulCommClass G' F B] [AddCommGroup V] [Module F V]

/-- The `F`-linear pullback map `c ↦ c ∘ φ` on `B`-trivialized cocycles along a compatible
monoid homomorphism `φ : G' →* G`. -/
def periodCocyclesCompLinearMap (B : Type*) [CommRing B] [Algebra F B]
    [MulSemiringAction G B] [SMulCommClass G F B] [MulSemiringAction G' B] [SMulCommClass G' F B]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) :
    ρ.periodCocycles B →ₗ[F] periodCocycles B (ρ.comp φ) where
  toFun c := ⟨c.val ∘ φ, mem_periodCocycles_comp_of_mem φ hφ c.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying function of `periodCocyclesCompLinearMap`. -/
@[simp]
theorem coe_periodCocyclesCompLinearMap_apply (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (c : ρ.periodCocycles B) :
    (periodCocyclesCompLinearMap B ρ φ hφ c : G' → V) = c.val ∘ φ := by
  rfl

/-- Cocycle-level inflation isomorphism `ρ.periodCocycles B ≃ₗ[F] periodCocycles B (ρ.comp φ)`
along a surjective compatible monoid homomorphism `φ : G' →* G`, when `v ↦ 1 ⊗ v` is injective. -/
noncomputable def periodCocyclesCompEquivOfTmulInjective (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (hφ_surj : Function.Surjective φ)
    (hinj : Function.Injective fun v : V ↦ (1 : B) ⊗ₜ[F] v) :
    ρ.periodCocycles B ≃ₗ[F] periodCocycles B (ρ.comp φ) :=
  LinearEquiv.ofBijective (periodCocyclesCompLinearMap B ρ φ hφ)
    ⟨fun c₁ c₂ h ↦ Subtype.ext <| funext fun g ↦ by
        obtain ⟨g', rfl⟩ := hφ_surj g
        exact congrFun (congrArg Subtype.val h) g',
     fun c' ↦ by
        obtain ⟨c, hc, hcc'⟩ :=
          (mem_periodCocycles_comp_iff_exists_comp_of_tmul_injective φ hφ hφ_surj hinj).mp c'.prop
        exact ⟨⟨c, hc⟩, Subtype.ext hcc'⟩⟩

/-- Underlying function of `periodCocyclesCompEquivOfTmulInjective`. -/
@[simp]
theorem coe_periodCocyclesCompEquivOfTmulInjective_apply (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (hφ_surj : Function.Surjective φ)
    (hinj : Function.Injective fun v : V ↦ (1 : B) ⊗ₜ[F] v) (c : ρ.periodCocycles B) :
    (periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj c : G' → V) = c.val ∘ φ := by
  rfl

/-- Pullback of the inverse of `periodCocyclesCompEquivOfTmulInjective` recovers the input
cocycle. -/
@[simp]
theorem comp_periodCocyclesCompEquivOfTmulInjective_symm_apply (ρ : Representation F G V)
    (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) (hinj : Function.Injective fun v : V ↦ (1 : B) ⊗ₜ[F] v)
    (c' : periodCocycles B (ρ.comp φ)) :
    ((periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj).symm c' : G → V) ∘ φ =
      (c' : G' → V) := by
  simpa only [coe_periodCocyclesCompEquivOfTmulInjective_apply] using
    congrArg Subtype.val
      ((periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj).apply_symm_apply c')

/-- Cocycle-level inflation isomorphism for a flat `F`-module `V` and faithful `F`-algebra `B`. -/
noncomputable def periodCocyclesCompEquiv [Module.Flat F V] [FaithfulSMul F B]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) :
    ρ.periodCocycles B ≃ₗ[F] periodCocycles B (ρ.comp φ) :=
  periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj
    (Module.Flat.tensorProduct_mk_injective F V B)

/-- Underlying function of `periodCocyclesCompEquiv`. -/
@[simp]
theorem coe_periodCocyclesCompEquiv_apply [Module.Flat F V] [FaithfulSMul F B]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) (c : ρ.periodCocycles B) :
    (periodCocyclesCompEquiv ρ φ hφ hφ_surj c : G' → V) = c.val ∘ φ := by
  rfl

/-- Pullback of the inverse of `periodCocyclesCompEquiv` recovers the input cocycle. -/
@[simp]
theorem comp_periodCocyclesCompEquiv_symm_apply [Module.Flat F V] [FaithfulSMul F B]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) (c' : periodCocycles B (ρ.comp φ)) :
    ((periodCocyclesCompEquiv ρ φ hφ hφ_surj).symm c' : G → V) ∘ φ = (c' : G' → V) :=
  comp_periodCocyclesCompEquivOfTmulInjective_symm_apply ρ φ hφ hφ_surj _ c'

/-- The cocycle-level inflation equivalence maps the coboundary submodule of `ρ` onto the
coboundary submodule of `ρ.comp φ`. -/
theorem map_comap_range_coboundary_periodCocyclesCompEquivOfTmulInjective
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) (hinj : Function.Injective fun v : V ↦ (1 : B) ⊗ₜ[F] v) :
    Submodule.map
        (periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj).toLinearMap
        ((LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype) =
      (LinearMap.range (Representation.coboundary (ρ.comp φ))).comap
        (periodCocycles B (ρ.comp φ)).subtype := by
  ext c'
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (comp_mem_range_coboundary_iff ρ hφ_surj).mpr hc
  · intro hc'
    obtain ⟨c, rfl⟩ := (periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj).surjective c'
    exact ⟨c, (comp_mem_range_coboundary_iff ρ hφ_surj).mp hc', rfl⟩

/-- **Inflation isomorphism on `periodCocyclesQuot`.** Along a surjective compatible monoid
homomorphism `φ : G' →* G`, pullback of cocycles induces an `F`-linear equivalence
`ρ.periodCocyclesQuot B ≃ₗ[F] periodCocyclesQuot B (ρ.comp φ)` on the abstract (non-continuous)
`B`-trivialized first cohomology quotients, assuming `v ↦ 1 ⊗ v` is injective. -/
noncomputable def periodCocyclesQuotCompEquivOfTmulInjective (ρ : Representation F G V)
    (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) (hinj : Function.Injective fun v : V ↦ (1 : B) ⊗ₜ[F] v) :
    ρ.periodCocyclesQuot B ≃ₗ[F] periodCocyclesQuot B (ρ.comp φ) :=
  Submodule.Quotient.equiv _ _
    (periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj)
    (map_comap_range_coboundary_periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj)

/-- Evaluation of `periodCocyclesQuotCompEquivOfTmulInjective` on a cocycle class. -/
@[simp]
theorem periodCocyclesQuotCompEquivOfTmulInjective_mk (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (hφ_surj : Function.Surjective φ)
    (hinj : Function.Injective fun v : V ↦ (1 : B) ⊗ₜ[F] v) (c : ρ.periodCocycles B) :
    periodCocyclesQuotCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj c) := by
  simp [periodCocyclesQuotCompEquivOfTmulInjective, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply]

/-- Evaluation of the inverse of `periodCocyclesQuotCompEquivOfTmulInjective` on a cocycle class. -/
@[simp]
theorem periodCocyclesQuotCompEquivOfTmulInjective_symm_mk (ρ : Representation F G V)
    (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) (hinj : Function.Injective fun v : V ↦ (1 : B) ⊗ₜ[F] v)
    (c' : periodCocycles B (ρ.comp φ)) :
    (periodCocyclesQuotCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj).symm
        (Submodule.Quotient.mk c') =
      Submodule.Quotient.mk
        ((periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj).symm c') := by
  apply (periodCocyclesQuotCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj).injective
  simp

/-- **Inflation isomorphism on `periodCocyclesQuot` for flat modules.** For a flat `F`-module `V`
(such as a free `ℤ_p`-lattice or a `ℚ_p`-vector space) and faithful `F`-algebra `B`, inflation
along a surjective compatible homomorphism `φ : G' →* G` is an `F`-linear equivalence
`ρ.periodCocyclesQuot B ≃ₗ[F] periodCocyclesQuot B (ρ.comp φ)` on the abstract (non-continuous)
`B`-trivialized first cohomology quotients. -/
noncomputable def periodCocyclesQuotCompEquiv [Module.Flat F V] [FaithfulSMul F B]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) :
    ρ.periodCocyclesQuot B ≃ₗ[F] periodCocyclesQuot B (ρ.comp φ) :=
  periodCocyclesQuotCompEquivOfTmulInjective ρ φ hφ hφ_surj
    (Module.Flat.tensorProduct_mk_injective F V B)

/-- Evaluation of `periodCocyclesQuotCompEquiv` on a cocycle class. -/
@[simp]
theorem periodCocyclesQuotCompEquiv_mk [Module.Flat F V] [FaithfulSMul F B]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) (c : ρ.periodCocycles B) :
    periodCocyclesQuotCompEquiv ρ φ hφ hφ_surj (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (periodCocyclesCompEquiv ρ φ hφ hφ_surj c) :=
  periodCocyclesQuotCompEquivOfTmulInjective_mk ρ φ hφ hφ_surj _ c

/-- Evaluation of the inverse of `periodCocyclesQuotCompEquiv` on a cocycle class. -/
@[simp]
theorem periodCocyclesQuotCompEquiv_symm_mk [Module.Flat F V] [FaithfulSMul F B]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) (c' : periodCocycles B (ρ.comp φ)) :
    (periodCocyclesQuotCompEquiv ρ φ hφ hφ_surj).symm (Submodule.Quotient.mk c') =
      Submodule.Quotient.mk ((periodCocyclesCompEquiv ρ φ hφ hφ_surj).symm c') :=
  periodCocyclesQuotCompEquivOfTmulInjective_symm_mk ρ φ hφ hφ_surj _ c'

end Inflation

end Representation
