/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Cocycle.Basic

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Inflation isomorphism for period-trivialized cocycles and `H¹_f`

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
coboundary submodules and descends to the cohomology-level inflation isomorphism on the finite
first cohomology quotients
`ρ.periodCocycles B ⧸ B¹(G, V) ≃ₗ[F] periodCocycles B (ρ.comp φ) ⧸ B¹(G', V)`
(`Representation.periodH1CompEquivOfTmulInjective`, `Representation.periodH1CompEquiv`).

## Main definitions

* `Representation.periodCocyclesCompLinearMap`: the pullback `F`-linear map
  `ρ.periodCocycles B →ₗ[F] periodCocycles B (ρ.comp φ)`, `c ↦ c ∘ φ`.
* `Representation.periodCocyclesCompEquivOfTmulInjective`,
  `Representation.periodCocyclesCompEquiv`: the cocycle-level `F`-linear equivalence
  `ρ.periodCocycles B ≃ₗ[F] periodCocycles B (ρ.comp φ)`.
* `Representation.periodH1CompEquivOfTmulInjective`, `Representation.periodH1CompEquiv`: the
  cohomology-level inflation `F`-linear equivalence on `periodCocycles / coboundaries`.

## Main results

* `Representation.comp_mem_range_coboundary_iff`: pullback along a surjective `φ` preserves and
  reflects coboundaries.
* `Representation.map_comap_range_coboundary_periodCocyclesCompEquivOfTmulInjective`: the
  cocycle-level inflation equivalence maps the coboundary submodule onto the coboundary submodule.
* `Representation.periodH1CompEquivOfTmulInjective_mk`, `Representation.periodH1CompEquiv_mk`:
  evaluation of the cohomology-level inflation isomorphism on cocycle classes.
* `Representation.rank_periodH1_comp_eq`: equality of `F`-ranks of the finite cohomology
  quotients under inflation along `φ`.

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

universe u

section Coboundary

variable {F G G' V : Type*} [CommRing F] [Monoid G] [Monoid G']
  [AddCommGroup V] [Module F V]

/-- Coboundaries for `ρ.comp φ` are the pullbacks of coboundaries for `ρ`. -/
@[simp]
theorem coboundary_comp_apply (ρ : Representation F G V) (φ : G' →* G) (v : V) (g' : G') :
    Representation.coboundary (ρ.comp φ) v g' = ρ.coboundary v (φ g') := by
  simp [coboundary_apply]

/-- Pullback along a surjective monoid homomorphism `φ : G' →* G` preserves and reflects
coboundaries. -/
theorem comp_mem_range_coboundary_iff (ρ : Representation F G V) {φ : G' →* G}
    (hφ_surj : Function.Surjective φ) {c : G → V} :
    c ∘ φ ∈ LinearMap.range (Representation.coboundary (ρ.comp φ)) ↔
      c ∈ LinearMap.range ρ.coboundary := by
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, funext fun g ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, funext fun g' ↦ ?_⟩⟩
  · obtain ⟨g', rfl⟩ := hφ_surj g
    simpa only [coboundary_comp_apply, Function.comp_apply] using congrFun hv g'
  · simpa only [coboundary_comp_apply, Function.comp_apply] using congrFun hv (φ g')

end Coboundary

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
    refine ⟨(periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj).symm c', ?_,
      LinearEquiv.apply_symm_apply _ _⟩
    refine (comp_mem_range_coboundary_iff ρ hφ_surj).mp ?_
    have hval : ((periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj).symm c').val ∘ φ =
        c'.val := by
      simpa only [coe_periodCocyclesCompEquivOfTmulInjective_apply] using
        congrArg Subtype.val (LinearEquiv.apply_symm_apply
          (periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj) c')
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, hval] using hc'

/-- **Inflation isomorphism on `H¹_f`.** Along a surjective compatible monoid homomorphism
`φ : G' →* G`, pullback of cocycles induces an `F`-linear equivalence on the finite first
cohomology quotients `periodCocycles / coboundaries`, assuming `v ↦ 1 ⊗ v` is injective. -/
noncomputable def periodH1CompEquivOfTmulInjective (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (hφ_surj : Function.Surjective φ)
    (hinj : Function.Injective fun v : V ↦ (1 : B) ⊗ₜ[F] v) :
    (ρ.periodCocycles B ⧸
        (LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype) ≃ₗ[F]
      (periodCocycles B (ρ.comp φ) ⧸
        (LinearMap.range (Representation.coboundary (ρ.comp φ))).comap
          (periodCocycles B (ρ.comp φ)).subtype) := by
  let e := periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj
  have hmap := map_comap_range_coboundary_periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj
  refine LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ e.toLinearMap (Submodule.map_le_iff_le_comap.mp hmap.le))
    (Submodule.mapQ _ _ e.symm.toLinearMap ?_) ?_ ?_
  · rw [← hmap]
    rintro _ ⟨c, hc, rfl⟩
    simpa only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, e,
      LinearEquiv.symm_apply_apply] using Submodule.mem_comap.mp hc
  · ext c'
    simp [Submodule.mapQ_apply, e]
  · ext c
    simp [Submodule.mapQ_apply, e]

/-- Evaluation of `periodH1CompEquivOfTmulInjective` on a cocycle class. -/
@[simp]
theorem periodH1CompEquivOfTmulInjective_mk (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (hφ_surj : Function.Surjective φ)
    (hinj : Function.Injective fun v : V ↦ (1 : B) ⊗ₜ[F] v) (c : ρ.periodCocycles B) :
    periodH1CompEquivOfTmulInjective ρ φ hφ hφ_surj hinj (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (periodCocyclesCompEquivOfTmulInjective ρ φ hφ hφ_surj hinj c) := by
  simp [periodH1CompEquivOfTmulInjective, Submodule.mapQ_apply]

/-- **Inflation isomorphism on `H¹_f` for flat modules.** For a flat `F`-module `V` (such as a
free `ℤ_p`-lattice or a `ℚ_p`-vector space) and faithful `F`-algebra `B`, inflation along a
surjective compatible homomorphism `φ : G' →* G` is an `F`-linear equivalence on
`periodCocycles / coboundaries`. -/
noncomputable def periodH1CompEquiv [Module.Flat F V] [FaithfulSMul F B]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) :
    (ρ.periodCocycles B ⧸
        (LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype) ≃ₗ[F]
      (periodCocycles B (ρ.comp φ) ⧸
        (LinearMap.range (Representation.coboundary (ρ.comp φ))).comap
          (periodCocycles B (ρ.comp φ)).subtype) :=
  periodH1CompEquivOfTmulInjective ρ φ hφ hφ_surj (Module.Flat.tensorProduct_mk_injective F V B)

/-- Evaluation of `periodH1CompEquiv` on a cocycle class. -/
@[simp]
theorem periodH1CompEquiv_mk [Module.Flat F V] [FaithfulSMul F B]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) (c : ρ.periodCocycles B) :
    periodH1CompEquiv ρ φ hφ hφ_surj (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (periodCocyclesCompEquiv ρ φ hφ hφ_surj c) := by
  exact periodH1CompEquivOfTmulInjective_mk ρ φ hφ hφ_surj _ c

end Inflation

section Rank

variable {F B V : Type*} {G G' : Type u} [CommRing F] [Monoid G] [Monoid G']
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [MulSemiringAction G' B] [SMulCommClass G' F B] [AddCommGroup V] [Module F V]

/-- Inflation along a surjective compatible homomorphism preserves the `F`-rank of `H¹_f`. -/
theorem rank_periodH1_comp_eq [Module.Flat F V] [FaithfulSMul F B]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hφ_surj : Function.Surjective φ) :
    Module.rank F (periodCocycles B (ρ.comp φ) ⧸
        (LinearMap.range (Representation.coboundary (ρ.comp φ))).comap
          (periodCocycles B (ρ.comp φ)).subtype) =
      Module.rank F (ρ.periodCocycles B ⧸
        (LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype) :=
  (periodH1CompEquiv ρ φ hφ hφ_surj).symm.rank_eq

end Rank

end Representation
