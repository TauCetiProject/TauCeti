/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Injectivity of tensor product maps of algebra homomorphisms

For a flat algebra `H`, the functors `- ⊗[R] H` and `H ⊗[R] -` preserve injective algebra maps. In
the same way, a commutative ring `R` without additive torsion is flat over `ℤ`, so it embeds into
the `ℚ`-algebra `R ⊗[ℤ] ℚ` (`TauCeti.exists_algHom_injective_of_hasUniqueDiv`).

Conversely, without any flatness, if `f ⊗ g : A ⊗ A → B ⊗ C` is injective, then so is `f : A → B`
(`Algebra.TensorProduct.injective_left_of_injective_map`).
-/

public section

open scoped TensorProduct

universe u

namespace Algebra.TensorProduct

variable {R H S A : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Module.Flat R H]
  [Semiring S] [Algebra R S] [Semiring A] [Algebra R A]

/-- For a flat `R`-algebra `H` and an injective algebra map `i : S → A`, the map
`S ⊗[R] H → A ⊗[R] H` is injective. -/
theorem map_id_injective (i : S →ₐ[R] A) (hi : Function.Injective i) :
    Function.Injective (Algebra.TensorProduct.map i (AlgHom.id R H)) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := H) i.toLinearMap hi

/-- For a flat `R`-algebra `H` and an injective algebra map `i : S → A`, the map
`H ⊗[R] S → H ⊗[R] A` is injective. -/
theorem map_id_left_injective (i : S →ₐ[R] A) (hi : Function.Injective i) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id R H) i) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := H) i.toLinearMap hi
  rwa [funext (AlgHom.lTensor_toLinearMap_apply H i)] at h

/-- If `f ⊗ g : A ⊗ A → B ⊗ C` is injective for algebra homomorphisms `f : A → B` and `g : A → C`,
then `f` is injective. No flatness is needed. -/
theorem injective_left_of_injective_map {R A B C : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    {f : A →ₐ[R] B} {g : A →ₐ[R] C}
    (h : Function.Injective (Algebra.TensorProduct.map f g)) : Function.Injective f :=
  fun x y hxy ↦ by
    have hone : x ⊗ₜ[R] (1 : A) = y ⊗ₜ[R] 1 := h (by simp [hxy])
    simpa using congrArg (LinearMap.mul' R A) hone

end Algebra.TensorProduct

/-- **A commutative algebra without additive torsion embeds into a commutative `ℚ`-algebra**, over
any base `k`. -/
theorem TauCeti.exists_algHom_injective_of_hasUniqueDiv (k : Type*) (R : Type u) [CommSemiring k]
    [CommRing R] [Algebra k R] [HasUniqueDiv R] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra ℚ S) (f : R →ₐ[k] S),
      Function.Injective f :=
  ⟨R ⊗[ℤ] ℚ, inferInstance, inferInstance, Algebra.TensorProduct.rightAlgebra,
    Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeLeft_injective (algebraMap ℤ ℚ).injective_int⟩
