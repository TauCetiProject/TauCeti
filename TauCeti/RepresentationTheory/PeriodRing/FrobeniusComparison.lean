/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing

import Mathlib.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.Semilinear

/-!
# Semilinear comparison of period invariants between period rings

Let `B` and `B'` be commutative `F`-algebras with `G`-actions and a common field `E` of
`G`-invariant scalars, linked by `G`-equivariant `F`-algebra homomorphisms `ι : B →ₐ[F] B'`
(`E`-linear) and `ψ : B' →ₐ[F] B` (`σ`-semilinear for a surjective ring endomorphism
`σ : E →+* E`)—modeling the inclusion `B_cris ↪ B_max` and the Frobenius map
`φ : B_max → B_cris` with `φ(B_max) ⊆ ι(B_cris)`.

This file proves the comparison of period invariants and admissibility for such pairs:

* when `ι` and `ψ` are injective and `D_B(ρ)` is finite-dimensional over `E`, the induced map
  `periodInvariantsMap` along `ι` is bijective
  (`Representation.periodInvariantsMap_bijective_of_injectiveₛₗ`), so `D_{B'}(ρ)` is also
  finite-dimensional over `E` with the same `E`-dimension
  (`Representation.finrank_periodInvariants_eq_of_injectiveₛₗ`);
* `periodInvariantsMap` along `ι` intertwines the comparison maps `periodComparison` on `B` and
  `B'` (`Representation.rTensor_comp_periodComparison_eq`);
* when `B` is a regular period ring and `V` is finite-dimensional over `F`, surjectivity of
  `ρ.periodComparison B' E` is equivalent to
  `Module.finrank E (ρ.periodInvariants B E) = Module.finrank F V`
  (`Representation.periodComparison_surjective_iff_finrank_eq_of_algHom`).

## References

* X. Caruso, *An introduction to p-adic period rings*, arXiv:1908.08424, Theorem 4.3.6.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section SemilinearComparison

variable {F G B B' V E : Type*} [Field F] [CommRing B] [Algebra F B]
  [CommRing B'] [Algebra F B'] [AddCommGroup V] [Module F V] [Monoid G]
  [MulSemiringAction G B] [SMulCommClass G F B] [MulSemiringAction G B'] [SMulCommClass G F B']
  [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [Algebra E B'] [SMulCommClass F E B'] [SMulCommClass G E B']

/-- For injective `G`-equivariant maps `ι : B →ₐ[F] B'` (`E`-linear) and `ψ : B' →ₐ[F] B`
(`σ`-semilinear for a surjective ring endomorphism `σ : E →+* E`), if `D_B(ρ)` is finite over `E`,
then `periodInvariantsMap` along `ι` is bijective. -/
theorem periodInvariantsMap_bijective_of_injectiveₛₗ
    (ρ : Representation F G V) {ι : B →ₐ[F] B'}
    (hι : ∀ (g : G) (b : B), g • ι b = ι (g • b)) (hι_inj : Function.Injective ι)
    (hιE : ∀ e : E, ι (algebraMap E B e) = algebraMap E B' e)
    {ψ : B' →ₐ[F] B} (hψ : ∀ (g : G) (b' : B'), g • ψ b' = ψ (g • b'))
    (hψ_inj : Function.Injective ψ) {σ : E →+* E} [RingHomSurjective σ]
    (hψσ : ∀ e : E, ψ (algebraMap E B' e) = algebraMap E B (σ e))
    [Module.Finite E (ρ.periodInvariants B E)] :
    Function.Bijective (periodInvariantsMap ρ ι hι (RingHom.id E) hιE) := by
  let f : ρ.periodInvariants B E →ₗ[E] ρ.periodInvariants B' E :=
    { toFun := periodInvariantsMap ρ ι hι (RingHom.id E) hιE
      map_add' := map_add _
      map_smul' := fun e x ↦ map_smul _ e x }
  let g : ρ.periodInvariants B' E →ₛₗ[σ] ρ.periodInvariants B E :=
    { toFun := periodInvariantsMap ρ ψ hψ σ hψσ
      map_add' := map_add _
      map_smul' := fun e x ↦ map_smulₛₗ _ e x }
  exact LinearMap.bijective_of_injective_of_injectiveₛₗ f
    (fun _ _ h ↦ periodInvariantsMap_injective ρ ι hι (RingHom.id E) hιE hι_inj h) g
    (fun _ _ h ↦ periodInvariantsMap_injective ρ ψ hψ σ hψσ hψ_inj h)

/-- Under the hypotheses of `periodInvariantsMap_bijective_of_injectiveₛₗ`, `D_{B'}(ρ)` has the
same `E`-dimension as `D_B(ρ)`. -/
theorem finrank_periodInvariants_eq_of_injectiveₛₗ
    (ρ : Representation F G V) {ι : B →ₐ[F] B'}
    (hι : ∀ (g : G) (b : B), g • ι b = ι (g • b)) (hι_inj : Function.Injective ι)
    (hιE : ∀ e : E, ι (algebraMap E B e) = algebraMap E B' e)
    {ψ : B' →ₐ[F] B} (hψ : ∀ (g : G) (b' : B'), g • ψ b' = ψ (g • b'))
    (hψ_inj : Function.Injective ψ) {σ : E →+* E} [RingHomSurjective σ]
    (hψσ : ∀ e : E, ψ (algebraMap E B' e) = algebraMap E B (σ e))
    [Module.Finite E (ρ.periodInvariants B E)] :
    finrank E (ρ.periodInvariants B' E) = finrank E (ρ.periodInvariants B E) :=
  (LinearEquiv.ofBijective (periodInvariantsMap ρ ι hι (RingHom.id E) hιE)
    (periodInvariantsMap_bijective_of_injectiveₛₗ ρ hι hι_inj hιE hψ hψ_inj hψσ)).finrank_eq.symm

/-- Compatibility of `periodInvariantsMap` along an `E`-linear `G`-equivariant map `ι : B →ₐ[F] B'`
with Fontaine's comparison maps `periodComparison`. -/
theorem rTensor_comp_periodComparison_eq (ρ : Representation F G V) {ι : B →ₐ[F] B'}
    (hι : ∀ (g : G) (b : B), g • ι b = ι (g • b))
    (hιE : ∀ e : E, ι (algebraMap E B e) = algebraMap E B' e)
    (b : B) (d : ρ.periodInvariants B E) :
    ι.toLinearMap.rTensor V (ρ.periodComparison B E (b ⊗ₜ[E] d)) =
      ρ.periodComparison B' E
        (ι b ⊗ₜ[E] periodInvariantsMap ρ ι hι (RingHom.id E) hιE d) := by
  simp only [periodComparison_tmul, coe_periodInvariantsMap]
  refine TensorProduct.inductionOn d.val (fun b₁ v ↦ ?_) fun _ _ h₁ h₂ ↦ by
    simp only [smul_add, map_add, h₁, h₂]
  simp only [smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_mul]

end SemilinearComparison

section RegularFinrank

variable {F G B B' V E : Type*} [Field F] [CommRing B] [Algebra F B]
  [CommRing B'] [Algebra F B'] [AddCommGroup V] [Module F V] [Group G]
  [MulSemiringAction G B] [SMulCommClass G F B] [MulSemiringAction G B'] [SMulCommClass G F B']
  [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [Algebra E B'] [SMulCommClass F E B'] [SMulCommClass G E B']

/-- For a regular period ring `B` and a finite-dimensional representation `ρ` over `F`, if `B` and
`B'` are linked by `G`-equivariant `F`-algebra maps in both directions, then
`ρ.periodComparison B' E` is surjective if and only if
`Module.finrank E (ρ.periodInvariants B E) = Module.finrank F V`. -/
theorem periodComparison_surjective_iff_finrank_eq_of_algHom [FiniteDimensional F V]
    (ρ : Representation F G V) (h₀ : TauCeti.IsRegularPeriodRing F E G B)
    {ι : B →ₐ[F] B'} (hι : ∀ (g : G) (b : B), g • ι b = ι (g • b))
    {ψ : B' →ₐ[F] B} (hψ : ∀ (g : G) (b' : B'), g • ψ b' = ψ (g • b')) :
    Function.Surjective (ρ.periodComparison B' E) ↔
      finrank E (ρ.periodInvariants B E) = finrank F V := by
  rw [← periodComparison_bijective_iff_surjective_of_algHom ρ ι hι E h₀ ψ hψ]
  exact ρ.periodComparison_bijective_iff h₀

end RegularFinrank

end Representation
