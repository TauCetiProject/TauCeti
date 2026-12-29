/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset

/-!
# Changing the coefficients of Hecke functions

A homomorphism `φ : A →+* A'` of commutative semirings sends a Hecke function `f : G → A` to the
Hecke function `φ ∘ f`. This is a ring homomorphism
`Subgroup.HeckeFunctionAlgebra.mapRingHom : 𝓗(G, K; A) →+* 𝓗(G, K; A')`, which sends the indicator
of a double coset to the indicator of the same double coset.
-/

public section

noncomputable section

open scoped Pointwise

namespace Subgroup

variable {G A A' : Type*} [Group G] [CommSemiring A] [CommSemiring A'] {K : Subgroup G}

/-- Applying a map which preserves zero to the values of a Hecke function gives a Hecke function. -/
theorem IsHeckeFunction.comp_left {f : G → A} (hf : K.IsHeckeFunction f) {φ : A → A'}
    (hφ : φ 0 = 0) : K.IsHeckeFunction (φ ∘ f) := by
  refine isHeckeFunction_iff.mpr ⟨hf.finite_support.subset fun q hq h ↦ hq ?_, fun g k hk ↦
    ⟨congrArg φ (hf.mul_left g hk), congrArg φ (hf.mul_right g hk)⟩⟩
  rw [Function.comp_apply, h, hφ]

namespace HeckeFunctionAlgebra

variable (K) in
/-- Extension of scalars on Hecke functions: `f` goes to `φ ∘ f`. -/
def mapRingHom (φ : A →+* A') : K.HeckeFunctionAlgebra A →+* K.HeckeFunctionAlgebra A' where
  toFun f := ⟨φ ∘ f, f.isHeckeFunction.comp_left (map_zero φ)⟩
  map_zero' := ext fun x ↦ by simp
  map_add' f f' := ext fun x ↦ by simp
  map_one' := ext fun x ↦ by
    by_cases hx : x ∈ K <;> simp [hx]
  map_mul' f f' := ext fun x ↦ by
    have hfin : (Function.support fun q : G ⧸ K ↦ f q.out * f' (q.out⁻¹ * x)).Finite :=
      f.isHeckeFunction.finite_support.subset fun q hq ↦ left_ne_zero_of_mul hq
    simp only [coe_mk, Function.comp_apply, mul_apply]
    exact (map_finsum φ hfin).trans (finsum_congr fun q ↦ map_mul φ _ _)

@[simp]
theorem mapRingHom_apply (φ : A →+* A') (f : K.HeckeFunctionAlgebra A) (x : G) :
    mapRingHom K φ f x = φ (f x) :=
  (rfl)

/-- Extension of scalars is compatible with the structure maps of the algebras. -/
@[simp]
theorem mapRingHom_algebraMap (φ : A →+* A') (a : A) :
    mapRingHom K φ (algebraMap A _ a) = algebraMap A' _ (φ a) := by
  ext x
  by_cases hx : x ∈ K <;> simp [coe_algebraMap, hx]

@[simp]
theorem mapRingHom_id : mapRingHom K (RingHom.id A) = RingHom.id _ :=
  RingHom.ext fun _ ↦ ext fun _ ↦ mapRingHom_apply _ _ _

theorem mapRingHom_comp {A'' : Type*} [CommSemiring A''] (ψ : A' →+* A'') (φ : A →+* A') :
    mapRingHom K (ψ.comp φ) = (mapRingHom K ψ).comp (mapRingHom K φ) :=
  RingHom.ext fun _ ↦ ext fun _ ↦ by simp

/-- Extension of scalars sends the indicator of a double coset to its indicator. -/
@[simp]
theorem mapRingHom_indicatorDoubleCoset (φ : A →+* A') (g : G)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    mapRingHom K φ (indicatorDoubleCoset K A g) = indicatorDoubleCoset K A' g := by
  ext x
  rw [mapRingHom_apply, coe_indicatorDoubleCoset, coe_indicatorDoubleCoset]
  by_cases hx : x ∈ DoubleCoset.doubleCoset g K K <;> simp [hx]

end HeckeFunctionAlgebra

end Subgroup
