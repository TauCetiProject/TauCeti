/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import TauCeti.NumberTheory.LocalField.ParabolicQuotient
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg.BigCell
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.BigCell
import TauCeti.NumberTheory.LocalField.Haar.UnipotentRadical

/-!
# The torus action on the coinvariants of the Steinberg representation of `GL₂`

Let `F` be a nonarchimedean local field, let `B = T N` be the upper triangular subgroup of `GL₂(F)`
with its unipotent radical `N` and the diagonal torus `T`, and let `w` be the Weyl element. The
Steinberg representation `St` with coefficients in an `R`-module `M` is the space of locally
constant functions on the projective line `GL₂(F) ⧸ B` modulo the constant functions. For a Haar
measure `μ` on `N`, the linear map

`λ(f) = ∫_N (f(n w⁻¹ B) - f(B)) dμ(n)`

of `TauCeti.TitsSystem.steinbergIntegral` identifies the `N`-coinvariants of `St` with `M`, if `μ`
takes an invertible value on a compact open subgroup. This file shows that `T` acts on them by the
modulus character: `λ(t v) = δ_B(t) λ(v)`.

## Main results

* `TauCeti.GL2.steinbergIntegral_generalizedSteinberg_apply`: `λ(t v) = δ_B(t) λ(v)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §8.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

open Matrix ValuativeRel

namespace TauCeti.GL2

/-- **The torus acts on the coinvariants of the Steinberg representation of `GL₂(F)` by the modulus
character**: `λ(t v) = δ_B(t) λ(v)` for a diagonal matrix `t`. Here `q` is the order of the residue
field, a unit of `R`. -/
theorem steinbergIntegral_generalizedSteinberg_apply {R F M : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CommRing R] [AddCommGroup M] [Module R M]
    (μ : HaarMeasureWithValues R (unitriangularSubgroup (id : Fin 2 → Fin 2) F)) {q : Rˣ}
    (hq : (q : R) = Nat.card 𝓀[F]) (t : leviSubgroup (id : Fin 2 → Fin 2) F) (v) :
    TitsSystem.steinbergIntegral hasOpenBigCell_glTitsSystem_one_standardParabolic_empty M μ
        ((glTitsSystem F 1).generalizedSteinberg R M ∅ t v) =
      (blockModulusChar F id q (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t) : R) •
        TitsSystem.steinbergIntegral hasOpenBigCell_glTitsSystem_one_standardParabolic_empty M μ
          v := by
  -- `N` has a compact open subgroup of invertible pro-order, so the modulus has values in `R`.
  obtain ⟨ν, U, hU, hν⟩ :=
    HaarMeasureWithValues.exists_unitriangularSubgroup_apply_eq_one (F := F) (id : Fin 2 → _)
      (hq ▸ q.isUnit)
  have h := ν.hasUnitProOrder_of_isUnit U hU (hν ▸ isUnit_one)
  have hw : GL2WeylElement F * t * (GL2WeylElement F)⁻¹ ∈ (glTitsSystem F 1).standardParabolic ∅ :=
    coe_gl2WeylConj_apply t ▸ mem_glTitsSystem_one_standardParabolic_empty_iff.2
      ((mem_leviSubgroup _).1 (gl2WeylConj F t).property 1 0 one_ne_zero)
  rw [Units.blockModulusChar_def, ← HaarMeasureWithValues.conjModulus_eq_modulusChar _ hU h _ _ hq,
    HaarMeasureWithValues.conjModulus_apply]
  -- Both inclusions of subgroups keep the underlying matrix `t`, by definition.
  exact TitsSystem.steinbergIntegral_generalizedSteinberg_apply _ μ hU h
    (t := Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
      (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t)) hw v

end TauCeti.GL2
